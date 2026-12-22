import OMAStatements.S_mo_155531
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Init
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Find

/-
MO155531. Partition perfect matchings into alignment-balanced triples.

Sam Hopkins posed the question. Ingrid Zhang's 2014 RSI report, Sections
4–5, gives finite results for n≤14 and the insertion argument:
https://math.mit.edu/documents/rsi/2014ZhangI.pdf#page=9
The decreasing-marginal coupling uses Luke Pebody's Theorem 4. The
registered Lean statement, credited to Sudhansan Rajendiran, is imported
unchanged.

We combine weighted path switching, a reserved integer correction, and
finite certificates checked by kernel reduction. No priority is claimed.
-/

section OMA155531Flat_0001
open scoped BigOperators
namespace MO155531Bridge
variable {α : Type*} [DecidableEq α]
private def tri (f : α → α) (x : α) : Finset α := {x, f x, f (f x)}
private theorem tri_next (f : α → α)
    (h3 : ∀ x, f (f (f x)) = x) (x : α) : tri f (f x) = tri f x := by
  ext z
  simp [tri, h3, or_left_comm, or_comm]
private theorem tri_eq_of_mem (f : α → α)
    (h3 : ∀ x, f (f (f x)) = x) {x y : α} (h : y ∈ tri f x) :
    tri f y = tri f x := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · simp only [h]
  · rw [h, tri_next f h3]
  · rw [h, tri_next f h3, tri_next f h3]
theorem partition_of_tricycle [Fintype α] (f : α → α) (w : α → ℕ) (c : ℕ)
    (h3 : ∀ x, f (f (f x)) = x) (hfix : ∀ x, f x ≠ x)
    (hw : ∀ x, w x + w (f x) + w (f (f x)) = c) :
    ∃ P : Finpartition (Finset.univ : Finset α),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ x ∈ O, w x = c := by
  let parts := (Finset.univ : Finset α).image (tri f)
  have hcover : ∀ x ∈ (Finset.univ : Finset α),
      ∃! O : Finset α, O ∈ parts ∧ x ∈ O := by
    intro x _
    refine ⟨tri f x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, ?_⟩, ?_⟩
    · simp [tri]
    · intro O h
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h.1
      exact (tri_eq_of_mem f h3 h.2).symm
  have hne : (∅ : Finset α) ∉ parts := by
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    have hmem : x ∈ tri f x := by simp [tri]
    rw [hx] at hmem
    exact Finset.notMem_empty x hmem
  let P := Finpartition.ofExistsUnique parts (fun _ _ => Finset.subset_univ _) hcover hne
  refine ⟨P, ?_⟩
  intro O h
  change O ∈ parts at h
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h
  have h02 : x ≠ f (f x) := by
    intro he
    apply hfix x
    calc
      f x = f (f (f x)) := congrArg f he
      _ = x := h3 x
  have h01 : x ≠ f x := Ne.symm (hfix x)
  have h12 : f x ≠ f (f x) := Ne.symm (hfix (f x))
  have h0 : x ∉ ({f x, f (f x)} : Finset α) := by simp [h01, h02]
  have h1 : f x ∉ ({f (f x)} : Finset α) := by simp [h12]
  constructor
  · simp only [tri, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_singleton]
  · simp only [tri, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
    simpa only [Nat.add_assoc] using hw x
end MO155531Bridge
namespace MO155531Bridge
private def next (i : Fin 3) : Fin 3 := i + 1
private theorem next_3 : ∀ i : Fin 3, next (next (next i)) = i := by decide
private theorem next_fixed : ∀ i : Fin 3, next i ≠ i := by decide
theorem partition_of_frequency {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] (w : α → ℕ) (t : ι → Fin 3 → ℕ) (c : ℕ)
    (hrow : ∀ i, t i 0 + t i 1 + t i 2 = c)
    (hfreq : ∀ k : ℕ, Fintype.card {a : α // w a = k} =
              Fintype.card {b : ι × Fin 3 // t b.1 b.2 = k}) :
    ∃ P : Finpartition (Finset.univ : Finset α),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ a ∈ O, w a = c := by
  classical
  let fib (k : ℕ) : {a : α // w a = k} ≃ {b : ι × Fin 3 // t b.1 b.2 = k} :=
    Fintype.equivOfCardEq (hfreq k)
  let e : α ≃ ι × Fin 3 := Equiv.ofFiberEquiv fib
  have he (x : α) : t (e x).1 (e x).2 = w x := Equiv.ofFiberEquiv_map fib x
  let f (x : α) : α := e.symm ((e x).1, next (e x).2)
  have hf (x : α) : e (f x) = ((e x).1, next (e x).2) := e.apply_symm_apply _
  apply partition_of_tricycle f w c
  · intro x
    apply e.injective
    rw [hf, hf, hf, next_3]
  · intro x h
    have h' := congrArg e h
    rw [hf] at h'
    exact next_fixed _ (congrArg Prod.snd h')
  · intro x
    rw [← he x, ← he (f x), ← he (f (f x))]
    simp only [hf]
    generalize (e x).1 = i
    generalize (e x).2 = j
    fin_cases j
    · exact hrow i
    · calc
        _ = t i 0 + t i 1 + t i 2 := by
          change t i 1 + t i 2 + t i 0 = _
          ac_rfl
        _ = c := hrow i
    · calc
        _ = t i 0 + t i 1 + t i 2 := by
          change t i 2 + t i 0 + t i 1 = _
          ac_rfl
        _ = c := hrow i
end MO155531Bridge
namespace MO155531Bridge
theorem slots_card_eq {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (m : ρ → ℕ) (t : ρ → Fin 3 → ℕ) (k : ℕ) :
    Fintype.card {b : (Σ r : ρ, Fin (m r)) × Fin 3 // t b.1.1 b.2 = k} =
      ∑ r, m r * Fintype.card {j : Fin 3 // t r j = k} := by
  let e : {b : (Σ r : ρ, Fin (m r)) × Fin 3 // t b.1.1 b.2 = k} ≃
      Σ r : ρ, Fin (m r) × {j : Fin 3 // t r j = k} :=
    { toFun := fun b => ⟨b.1.1.1, b.1.1.2, ⟨b.1.2, b.2⟩⟩
      invFun := fun b => ⟨(⟨b.1, b.2.1⟩, b.2.2.1), b.2.2.2⟩
      left_inv := by rintro ⟨⟨⟨r, p⟩, j⟩, hj⟩; rfl
      right_inv := by rintro ⟨r, p, ⟨j, hj⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin]
theorem partition_of_sparse {α ρ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ρ] [DecidableEq ρ] (w : α → ℕ) (m : ρ → ℕ)
    (t : ρ → Fin 3 → ℕ) (c : ℕ)
    (hrow : ∀ r, t r 0 + t r 1 + t r 2 = c)
    (hfreq : ∀ k : ℕ, Fintype.card {a : α // w a = k} =
       ∑ r, m r * Fintype.card {j : Fin 3 // t r j = k}) :
    ∃ P : Finpartition (Finset.univ : Finset α),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ a ∈ O, w a = c := by
  apply partition_of_frequency w (fun b : Σ r : ρ, Fin (m r) => t b.1) c
  · intro b
    exact hrow b.1
  · intro k
    rw [slots_card_eq m t]
    exact hfreq k
end MO155531Bridge
namespace OMA.S_mo_155531
theorem private_sparse_bridge (n : ℕ) {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (m : ρ → ℕ) (t : ρ → Fin 3 → ℕ)
    (hrow : ∀ r, t r 0 + t r 1 + t r 2 = n.choose 2)
    (hfreq : ∀ k : ℕ, Fintype.card {a : Matching n // al a = k} =
       ∑ r, m r * Fintype.card {j : Fin 3 // t r j = k}) :
    ∃ P : Finpartition (Finset.univ : Finset (Matching n)), ∀ O ∈ P.parts,
      O.card = 3 ∧ ∑ M ∈ O, al M = n.choose 2 :=
  MO155531Bridge.partition_of_sparse al m t (n.choose 2) hrow hfreq
end OMA.S_mo_155531
namespace OMA.S_mo_155531
def closedBefore {n : ℕ} (M : Matching n) (p : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n))).filter
    fun i : Fin (2 * n) => i.val < p ∧ M.1 i < i).card
theorem al_scan_identity {n : ℕ} (M : Matching n) :
    al M = ∑ j : Fin (2 * n), if j < M.1 j then closedBefore M j else 0 := by
  let e : {p : Fin (2 * n) × Fin (2 * n) //
        p.1 < M.1 p.1 ∧ M.1 p.1 < p.2 ∧ p.2 < M.1 p.2} ≃
      Σ j : Fin (2 * n), {k : Fin (2 * n) // k < j ∧ M.1 k < k ∧ j < M.1 j} :=
    { toFun := fun p => ⟨p.1.2, M.1 p.1.1, p.2.2.1,
        (M.2 p.1.1).1.symm ▸ p.2.1, p.2.2.2⟩
      invFun := fun q => ⟨(M.1 q.2.1, q.1), (M.2 q.2.1).1.symm ▸ q.2.2.2.1,
        (M.2 q.2.1).1.symm ▸ q.2.2.1, q.2.2.2.2⟩
      left_inv := by rintro ⟨⟨i, j⟩, h⟩; apply Subtype.ext; simp only [(M.2 i).1]
      right_inv := by
        rintro ⟨j, k, h⟩
        apply Sigma.subtype_ext
        · rfl
        · exact (M.2 k).1 }
  rw [al, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_subtype]
  by_cases h : j < M.1 j
  · simp [h, closedBefore]
  · simp [h]
theorem closedBefore_step {n : ℕ} (M : Matching n) (j : Fin (2 * n)) :
    closedBefore M ((j : ℕ) + 1) =
      closedBefore M j + if M.1 j < j then 1 else 0 := by
  unfold closedBefore
  by_cases hj : M.1 j < j
  · have h : ((Finset.univ : Finset (Fin (2 * n))).filter
          (fun i : Fin (2 * n) => i.val < (j : ℕ) + 1 ∧ M.1 i < i)) =
        insert j ((Finset.univ : Finset (Fin (2 * n))).filter
          (fun i : Fin (2 * n) => i.val < (j : ℕ) ∧ M.1 i < i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        by_cases he : i = j
        · exact Or.inl he
        · exact Or.inr ⟨by
            have he' : (i : ℕ) ≠ (j : ℕ) := fun h => he (Fin.ext h)
            omega, hi.2⟩
      · rintro (rfl | hi)
        · exact ⟨by omega, hj⟩
        · exact ⟨by omega, hi.2⟩
    rw [h, Finset.card_insert_of_notMem]
    · simp [hj]
    · simp
  · have h : ((Finset.univ : Finset (Fin (2 * n))).filter
          (fun i : Fin (2 * n) => i.val < (j : ℕ) + 1 ∧ M.1 i < i)) =
        ((Finset.univ : Finset (Fin (2 * n))).filter
          (fun i : Fin (2 * n) => i.val < (j : ℕ) ∧ M.1 i < i)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have he : i ≠ j := fun h => hj (h ▸ hi.2)
        have he' : (i : ℕ) ≠ (j : ℕ) := fun h => he (Fin.ext h)
        exact ⟨by omega, hi.2⟩
      · intro hi
        exact ⟨by omega, hi.2⟩
    rw [h]
    simp [hj]
end OMA.S_mo_155531
namespace OMA.S_mo_155531
def opens {n : ℕ} (M : Matching n) (p : ℕ) : Finset (Fin (2*n)) :=
  Finset.univ.filter fun i : Fin (2*n) => i.val < p ∧ i < M.1 i
def active {n : ℕ} (M : Matching n) (p : ℕ) : Finset (Fin (2*n)) :=
  Finset.univ.filter fun i : Fin (2*n) => i.val < p ∧ p ≤ (M.1 i).val
theorem closes_eq_matched_opens {n : ℕ} (M : Matching n) (p : ℕ) :
    closedBefore M p =
      ((opens M p).filter fun i : Fin (2*n) => (M.1 i).val < p).card := by
  let e : {i : Fin (2*n) // i.val < p ∧ M.1 i < i} ≃
      {i : Fin (2*n) // (i.val < p ∧ i < M.1 i) ∧ (M.1 i).val < p} :=
    { toFun := fun i =>
        ⟨M.1 i.1, ⟨by exact lt_trans i.2.2 i.2.1,
          (M.2 i.1).1.symm ▸ i.2.2⟩, (M.2 i.1).1.symm ▸ i.2.1⟩
      invFun := fun i => ⟨M.1 i.1, i.2.2, (M.2 i.1).1.symm ▸ i.2.1.2⟩
      left_inv := fun i => Subtype.ext (M.2 i.1).1
      right_inv := fun i => Subtype.ext (M.2 i.1).1 }
  rw [closedBefore, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype]
  rw [opens, Finset.filter_filter]
theorem active_card_add_closed {n : ℕ} (M : Matching n) (p : ℕ) :
    (active M p).card + closedBefore M p = (opens M p).card := by
  rw [closes_eq_matched_opens]
  have h : (opens M p).filter (fun i : Fin (2*n) => ¬(M.1 i).val < p) = active M p := by
    ext i
    simp only [opens, active, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · exact fun hi => ⟨hi.1.1, hi.2⟩
    · intro hi
      have hlt : i.val < (M.1 i).val := Nat.lt_of_lt_of_le hi.1 hi.2
      exact ⟨⟨hi.1, hlt⟩, hi.2⟩
  rw [← h, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not _
theorem partner_mem_active_at_close {n : ℕ} (M : Matching n) (j : Fin (2*n))
    (hj : M.1 j < j) : M.1 j ∈ active M j := by
  simp [active, (M.2 j).1, hj]
end OMA.S_mo_155531
namespace MO155531ScanDP
def PureMatch (α : Type*) :=
  {f : α → α // Function.Involutive f ∧ ∀ x, f x ≠ x}
def permEquiv_pure {α : Type*} :
    {σ : Equiv.Perm α // ∀ i, σ (σ i) = i ∧ σ i ≠ i} ≃ PureMatch α where
  toFun σ := ⟨σ.1, fun x => (σ.2 x).1, fun x => (σ.2 x).2⟩
  invFun f := ⟨⟨f.1, f.1, f.2.1, f.2.1⟩, fun x => ⟨f.2.1 x, f.2.2 x⟩⟩
  left_inv := by intro σ; apply Subtype.ext; ext x; rfl
  right_inv := by intro f; apply Subtype.ext; rfl
abbrev Complement (u v : α) := {x : α // x ≠ u ∧ x ≠ v}
theorem restrict_mem {α : Type*} (u v : α) (f : PureMatch α) (h : f.1 u = v)
    (x : Complement u v) : f.1 x.1 ≠ u ∧ f.1 x.1 ≠ v := by
  have hv : f.1 v = u := h ▸ f.2.1 u
  constructor
  · intro hx
    apply x.2.2
    calc
      x.1 = f.1 (f.1 x.1) := (f.2.1 _).symm
      _ = f.1 u := congrArg f.1 hx
      _ = v := h
  · intro hx
    apply x.2.1
    calc
      x.1 = f.1 (f.1 x.1) := (f.2.1 _).symm
      _ = f.1 v := congrArg f.1 hx
      _ = u := hv
def restrict {α : Type*} (u v : α) (f : PureMatch α) (h : f.1 u = v) :
    PureMatch (Complement u v) :=
  ⟨fun x => ⟨f.1 x.1, restrict_mem u v f h x⟩,
    fun x => Subtype.ext (f.2.1 x.1),
    fun x hx => f.2.2 x.1 (congrArg Subtype.val hx)⟩
def extendFun {α : Type*} [DecidableEq α] (u v : α) (f : PureMatch (Complement u v)) (x : α) :
    α := if hu : x = u then v else if hv : x = v then u else (f.1 ⟨x, hu, hv⟩).1
theorem extendFun_u {α : Type*} [DecidableEq α] (u v : α) (f : PureMatch (Complement u v)) :
    extendFun u v f u = v := by simp [extendFun]
theorem extendFun_v {α : Type*} [DecidableEq α] (u v : α) (h : u ≠ v)
    (f : PureMatch (Complement u v)) : extendFun u v f v = u := by
  simp [extendFun, Ne.symm h]
theorem extendFun_comp {α : Type*} [DecidableEq α] (u v : α)
    (f : PureMatch (Complement u v)) (x : Complement u v) :
    extendFun u v f x.1 = (f.1 x).1 := by
  simp [extendFun, x.2.1, x.2.2]
def extend {α : Type*} [DecidableEq α] (u v : α) (h : u ≠ v)
    (f : PureMatch (Complement u v)) : PureMatch α :=
  ⟨extendFun u v f,
    by
      intro x
      by_cases hu : x = u
      · subst x
        rw [extendFun_u, extendFun_v _ _ h]
      by_cases hv : x = v
      · subst x
        rw [extendFun_v _ _ h, extendFun_u]
      let y : Complement u v := ⟨x, hu, hv⟩
      change extendFun u v f (extendFun u v f y.1) = y.1
      rw [extendFun_comp, extendFun_comp, f.2.1],
    by
      intro x
      by_cases hu : x = u
      · subst x
        rw [extendFun_u]
        exact Ne.symm h
      by_cases hv : x = v
      · subst x
        rw [extendFun_v _ _ h]
        exact h
      let y : Complement u v := ⟨x, hu, hv⟩
      change extendFun u v f y.1 ≠ y.1
      rw [extendFun_comp]
      intro h
      exact f.2.2 y (Subtype.ext h)⟩
def deletePairEquiv {α : Type*} [DecidableEq α] (u v : α) (h : u ≠ v) :
    {f : PureMatch α // f.1 u = v} ≃ PureMatch (Complement u v) where
  toFun f := restrict u v f.1 f.2
  invFun f := ⟨extend u v h f, extendFun_u u v f⟩
  left_inv := by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change extendFun u v (restrict u v f.1 f.2) x = f.1.1 x
    by_cases hu : x = u
    · subst x
      exact (extendFun_u u v _).trans f.2.symm
    by_cases hv : x = v
    · subst x
      rw [extendFun_v _ _ h]
      exact (f.2 ▸ f.1.2.1 u).symm
    · simp [extendFun, restrict, hu, hv]
  right_inv := by
    intro f
    apply Subtype.ext
    funext x
    apply Subtype.ext
    exact extendFun_comp u v f x
end MO155531ScanDP
namespace MO155531ScanDP
def StubMatch {α : Type*} (S : α → Prop) :=
  {f : PureMatch α // ∀ x, S x → ¬ S (f.1 x)}
def closeStubEquiv {α : Type*} [DecidableEq α] (S : α → Prop) (p i : α)
    (hp : ¬ S p) (hi : S i) :
    {f : StubMatch S // f.1.1 p = i} ≃
      StubMatch (fun x : Complement p i => S x.1) where
  toFun f := ⟨restrict p i f.1.1 f.2, fun x hx => f.1.2 x.1 hx⟩
  invFun f := by
    have hp_i : p ≠ i := fun h => hp (h.symm ▸ hi)
    refine ⟨⟨extend p i hp_i f.1, ?_⟩, extendFun_u p i f.1⟩
    intro x hx
    by_cases hp' : x = p
    · exact False.elim (hp (hp' ▸ hx))
    by_cases hi' : x = i
    · subst x
      change ¬ S (extendFun p i f.1 i)
      rwa [extendFun_v _ _ hp_i]
    let y : Complement p i := ⟨x, hp', hi'⟩
    change ¬ S (extendFun p i f.1 y.1)
    rw [extendFun_comp]
    exact f.2 y hx
  left_inv := by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    change extend p i (fun h => hp (h.symm ▸ hi)) (restrict p i f.1.1 f.2) = f.1.1
    have heq := (deletePairEquiv p i (fun h => hp (h.symm ▸ hi))).left_inv ⟨f.1.1, f.2⟩
    exact congrArg (fun g : {f : PureMatch α // f.1 p = i} => g.1) heq
  right_inv := by
    intro f
    apply Subtype.ext
    exact (deletePairEquiv p i (fun h => hp (h.symm ▸ hi))).right_inv f.1
def openStubEquiv {α : Type*} (S : α → Prop) (p : α) :
    {f : StubMatch S // ¬ S (f.1.1 p)} ≃ StubMatch (fun x => S x ∨ x = p) where
  toFun f := by
    refine ⟨f.1.1, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · rintro (hf | hfp)
      · exact f.1.2 x hx hf
      · have hpx : f.1.1.1 p = x := by
          calc
            f.1.1.1 p = f.1.1.1 (f.1.1.1 x) := congrArg f.1.1.1 hfp.symm
            _ = x := f.1.1.2.1 x
        exact f.2 (hpx.symm ▸ hx)
    · subst x
      exact fun h => h.elim f.2 (f.1.1.2.2 p)
  invFun f := ⟨⟨f.1, fun x hx hy => f.2 x (Or.inl hx) (Or.inl hy)⟩,
      fun hx => f.2 p (Or.inr rfl) (Or.inl hx)⟩
  left_inv := by intro f; apply Subtype.ext; apply Subtype.ext; rfl
  right_inv := by intro f; apply Subtype.ext; rfl
end MO155531ScanDP
open scoped BigOperators
namespace MO155531ScanDP
def weight {α : Type*} [LinearOrder α] (u c : Finset α) (d : ℕ) : ℕ :=
  d * u.card + ∑ j ∈ u, (c.filter (· < j)).card
theorem weight_insert_open {α : Type*} [LinearOrder α]
    (u c : Finset α) (d : ℕ) (p : α) (hp : p ∉ u)
    (hmin : ∀ z ∈ c, p ≤ z) : weight (insert p u) c d = d + weight u c d := by
  have hc : c.filter (· < p) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z h
    have hz := Finset.mem_filter.mp h
    exact (not_lt_of_ge (hmin z hz.1)) hz.2
  unfold weight
  rw [Finset.card_insert_of_notMem hp, Finset.sum_insert hp, hc, Finset.card_empty, zero_add]
  rw [Nat.mul_add, Nat.mul_one]
  omega
theorem weight_insert_close {α : Type*} [LinearOrder α]
    (u c : Finset α) (d : ℕ) (p : α) (hp : p ∉ c)
    (hmin : ∀ j ∈ u, p < j) : weight u (insert p c) d = weight u c (d+1) := by
  have hh : ∀ j ∈ u, ((insert p c).filter (· < j)).card =
      (c.filter (· < j)).card + 1 := by
    intro j hj
    have hnot : p ∉ c.filter (· < j) := fun h => hp (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, if_pos (hmin j hj), Finset.card_insert_of_notMem hnot]
  unfold weight
  rw [Finset.sum_congr rfl hh, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.mul_one, Nat.add_mul, Nat.one_mul]
  simp only [Nat.cast_id]
  ac_rfl
end MO155531ScanDP
namespace MO155531ScanDP
noncomputable def eventOpens {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (f : PureMatch α) : Finset α := by
  classical
  exact Finset.univ.filter fun j => ¬ S j ∧ ¬ S (f.1 j) ∧ j < f.1 j
noncomputable def eventCloses {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (f : PureMatch α) : Finset α := by
  classical
  exact Finset.univ.filter fun j => ¬ S j ∧ (S (f.1 j) ∨ f.1 j < j)
noncomputable def stateScore {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (f : PureMatch α) (d : ℕ) : ℕ :=
  weight (eventOpens S f) (eventCloses S f) d
theorem open_weight_transport {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p : α) (hp : ¬ S p)
    (hmin : ∀ x, ¬ S x → p ≤ x) (f : PureMatch α) (hfp : ¬ S (f.1 p))
    (d : ℕ) :
    stateScore S f d = d + stateScore (fun x => S x ∨ x = p) f d := by
  classical
  let S' := fun x => S x ∨ x = p
  have hOpen : eventOpens S f = insert p (eventOpens S' f) := by
    ext j
    simp only [eventOpens, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      S', not_or]
    constructor
    · rintro ⟨hj, hfj, hjf⟩
      by_cases h : j = p
      · exact Or.inl h
      · refine Or.inr ⟨⟨hj, h⟩, ⟨hfj, ?_⟩, hjf⟩
        intro h'
        have := hmin j hj
        rw [h'] at hjf
        exact (not_lt_of_ge this) hjf
    · rintro (h | ⟨hj, hfj, hjf⟩)
      · subst j
        exact ⟨hp, hfp, lt_of_le_of_ne (hmin _ hfp) (Ne.symm (f.2.2 p))⟩
      · exact ⟨hj.1, hfj.1, hjf⟩
  have hClose : eventCloses S f = eventCloses S' f := by
    ext j
    simp only [eventCloses, Finset.mem_filter, Finset.mem_univ, true_and, S', not_or]
    constructor
    · rintro ⟨hj, hfj | hjlt⟩
      · refine ⟨⟨hj, ?_⟩, Or.inl (Or.inl hfj)⟩
        intro h
        exact hfp (h ▸ hfj)
      · refine ⟨⟨hj, ?_⟩, Or.inr hjlt⟩
        intro h
        subst j
        exact (not_lt_of_ge (hmin _ hfp)) hjlt
    · rintro ⟨hj, (hfj | hfj) | hjlt⟩
      · exact ⟨hj.1, Or.inl hfj⟩
      · exact ⟨hj.1, Or.inr (hfj.symm ▸ lt_of_le_of_ne (hmin _ hj.1) (Ne.symm hj.2))⟩
      · exact ⟨hj.1, Or.inr hjlt⟩
  have hp' : p ∉ eventOpens S' f := by simp [eventOpens, S']
  have hm : ∀ z ∈ eventCloses S' f, p ≤ z := by
    intro z hz
    simp only [eventCloses, Finset.mem_filter, Finset.mem_univ, true_and, S', not_or] at hz
    exact hmin z hz.1.1
  unfold stateScore
  rw [hOpen, hClose]
  exact weight_insert_open _ _ _ _ hp' hm
end MO155531ScanDP
namespace MO155531ScanDP
theorem weight_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (u c : Finset α) (d : ℕ) :
    weight (u.map e.toEmbedding) (c.map e.toEmbedding) d = weight u c d := by
  unfold weight
  rw [Finset.card_map, Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he : (c.map e.toEmbedding).filter (· < e j) =
      (c.filter (· < j)).map e.toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      exact ⟨x, ⟨hx, e.lt_iff_lt.mp hlt⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, e.lt_iff_lt.mpr hlt⟩
  change ((c.map e.toEmbedding).filter (· < e j)).card = _
  rw [he, Finset.card_map]
theorem close_weight_transport {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p i : α) (hp : ¬ S p)
    (hmin : ∀ x, ¬ S x → p ≤ x) (hi : S i)
    (f : PureMatch α) (hfi : f.1 p = i) (d : ℕ) :
    stateScore S f d = stateScore (fun x : Complement p i => S x.1)
      (restrict p i f hfi) (d+1) := by
  classical
  let e : Complement p i ↪o α :=
    { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
  let S' := fun x : Complement p i => S x.1
  let f' := restrict p i f hfi
  have hOpen : eventOpens S f = (eventOpens S' f').map e.toEmbedding := by
    ext j
    simp only [eventOpens, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, RelEmbedding.coe_toEmbedding, S']
    constructor
    · intro hj
      have hjp : j ≠ p := by
        intro h
        subst j
        exact hj.2.1 (hfi.symm ▸ hi)
      have hji : j ≠ i := fun h => hj.1 (h.symm ▸ hi)
      exact ⟨⟨j, hjp, hji⟩, hj, rfl⟩
    · rintro ⟨x, hx, h⟩
      change x.1 = j at h
      subst j
      exact hx
  have hClose : eventCloses S f = insert p ((eventCloses S' f').map e.toEmbedding) := by
    ext j
    simp only [eventCloses, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, RelEmbedding.coe_toEmbedding, S']
    constructor
    · intro hj
      by_cases hjp : j = p
      · exact Or.inl hjp
      · have hji : j ≠ i := fun h => hj.1 (h.symm ▸ hi)
        exact Or.inr ⟨⟨j, hjp, hji⟩, hj, rfl⟩
    · rintro (h | ⟨x, hx, h⟩)
      · subst j
        exact ⟨hp, Or.inl (hfi.symm ▸ hi)⟩
      · change x.1 = j at h
        subst j
        exact hx
  have hnot : p ∉ (eventCloses S' f').map e.toEmbedding := by
    intro hh
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hh
    exact x.2.1 hx
  have hcmp : ∀ j ∈ (eventOpens S' f').map e.toEmbedding, p < j := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hj
    simp only [eventOpens, Finset.mem_filter, Finset.mem_univ, true_and, S'] at hx
    exact lt_of_le_of_ne (hmin _ hx.1) (Ne.symm x.2.1)
  unfold stateScore
  rw [hOpen, hClose, weight_insert_close _ _ _ _ hnot hcmp, weight_map]
end MO155531ScanDP
namespace MO155531ScanDP
abbrev ScoreMatches {α : Type*} [LinearOrder α] [Fintype α] (S : α → Prop) (d k : ℕ) :=
  {f : StubMatch S // stateScore S f.1 d = k}
noncomputable def scoredOpen {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (d k : ℕ) (hk : d ≤ k) :
    {f : ScoreMatches S d k // ¬ S (f.1.1.1 p)} ≃
      ScoreMatches (fun x => S x ∨ x = p) d (k-d) where
  toFun f := by
    refine ⟨openStubEquiv S p ⟨f.1.1, f.2⟩, ?_⟩
    have h₁ := open_weight_transport S p hp hmin f.1.1.1 f.2 d
    have h₂ := f.1.2
    change stateScore (fun x => S x ∨ x = p) f.1.1.1 d = k - d
    omega
  invFun f := by
    let g := (openStubEquiv S p).symm f.1
    refine ⟨⟨g.1, ?_⟩, g.2⟩
    have h₁ := open_weight_transport S p hp hmin g.1.1 g.2 d
    have h₂ := f.2
    change stateScore S f.1.1 d = k
    change stateScore S f.1.1 d =
      d + stateScore (fun x => S x ∨ x = p) f.1.1 d at h₁
    omega
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun f : {g : StubMatch S // ¬ S (g.1.1 p)} => f.1)
      ((openStubEquiv S p).left_inv ⟨x.1.1, x.2⟩)
  right_inv := by
    intro x
    apply Subtype.ext
    exact (openStubEquiv S p).right_inv x.1
noncomputable def scoredClose {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p i : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x) (hi : S i)
    (d k : ℕ) :
    {f : ScoreMatches S d k // f.1.1.1 p = i} ≃
      ScoreMatches (fun x : Complement p i => S x.1) (d+1) k where
  toFun f := by
    refine ⟨closeStubEquiv S p i hp hi ⟨f.1.1, f.2⟩, ?_⟩
    have hw := close_weight_transport S p i hp hmin hi f.1.1.1 f.2 d
    exact hw.symm.trans f.1.2
  invFun f := by
    let g := (closeStubEquiv S p i hp hi).symm f.1
    refine ⟨⟨g.1, ?_⟩, g.2⟩
    have hw := close_weight_transport S p i hp hmin hi g.1.1 g.2 d
    have hrest :
        restrict p i g.1.1 g.2 = f.1.1 :=
      congrArg (fun z : StubMatch (fun x : Complement p i => S x.1) => z.1)
        ((closeStubEquiv S p i hp hi).right_inv f.1)
    rw [hrest] at hw
    exact hw.trans f.2
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun f : {g : StubMatch S // g.1.1 p = i} => f.1)
      ((closeStubEquiv S p i hp hi).left_inv ⟨x.1.1, x.2⟩)
  right_inv := by
    intro x
    apply Subtype.ext
    exact (closeStubEquiv S p i hp hi).right_inv x.1
end MO155531ScanDP
namespace MO155531ScanDP
noncomputable instance pureFintype {α : Type*} [Fintype α] [DecidableEq α] :
    Fintype (PureMatch α) := by
  classical
  unfold PureMatch
  infer_instance
noncomputable instance stubFintype {α : Type*} [Fintype α] [DecidableEq α] (S : α → Prop) :
    Fintype (StubMatch S) := by
  classical
  unfold StubMatch
  infer_instance
noncomputable instance scoreFintype {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (d k : ℕ) : Fintype (ScoreMatches S d k) := by
  classical
  unfold ScoreMatches
  infer_instance
section
open scoped Classical
set_option maxHeartbeats 450000 in
theorem stubCard_step {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p : α) (hp : ¬ S p)
    (hmin : ∀ x, ¬ S x → p ≤ x) (d k : ℕ) :
    Fintype.card (ScoreMatches S d k) =
      (if d ≤ k then Fintype.card (ScoreMatches (fun x => S x ∨ x = p) d (k-d)) else 0) +
      ∑ i : {i : α // S i},
        Fintype.card (ScoreMatches (fun x : Complement p i.1 => S x.1) (d+1) k) := by
  let L := {f : ScoreMatches S d k // ¬ S (f.1.1.1 p)}
  let R := {f : ScoreMatches S d k // S (f.1.1.1 p)}
  have hsplit : Fintype.card (ScoreMatches S d k) = Fintype.card L + Fintype.card R := by
    calc
      _ = Fintype.card (R ⊕ L) :=
        Fintype.card_congr (Equiv.sumCompl (fun f : ScoreMatches S d k => S (f.1.1.1 p))).symm
      _ = _ := by rw [Fintype.card_sum, Nat.add_comm]
  rw [hsplit]
  have hL : Fintype.card L =
      if d ≤ k then Fintype.card (ScoreMatches (fun x => S x ∨ x = p) d (k-d)) else 0 := by
    by_cases hh : d ≤ k
    · rw [if_pos hh]
      exact Fintype.card_congr (scoredOpen S p hp hmin d k hh)
    · rw [if_neg hh]
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun f => ?_⟩
      have h₁ := open_weight_transport S p hp hmin f.1.1.1 f.2 d
      have h₂ := f.1.2
      omega
  rw [hL]
  apply congrArg (fun z : ℕ =>
    (if d ≤ k then Fintype.card (ScoreMatches (fun x => S x ∨ x = p) d (k-d)) else 0) + z)
  let partner (f : R) : {i : α // S i} := ⟨f.1.1.1.1 p, f.2⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv partner).symm, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  let e : {f : R // partner f = i} ≃
      {f : ScoreMatches S d k // f.1.1.1 p = i.1} :=
    { toFun := fun f => ⟨f.1.1, congrArg Subtype.val f.2⟩
      invFun := fun f => ⟨⟨f.1, f.2.symm ▸ i.2⟩, Subtype.ext f.2⟩
      left_inv := by intro f; apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := by intro f; apply Subtype.ext; rfl }
  exact Fintype.card_congr (e.trans (scoredClose S p i.1 hp hmin i.2 d k))
end
end MO155531ScanDP
namespace MO155531ScanDP
open scoped Classical
noncomputable def activeCard {α : Type*} [Fintype α] (S : α → Prop) : ℕ :=
  Fintype.card {x : α // S x}
noncomputable def futureCard {α : Type*} [Fintype α] (S : α → Prop) : ℕ :=
  Fintype.card {x : α // ¬ S x}
theorem open_counts {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p : α) (hp : ¬ S p) :
    activeCard (fun x => S x ∨ x = p) = activeCard S + 1 ∧
    futureCard (fun x => S x ∨ x = p) + 1 = futureCard S := by
  constructor
  · have hm : (Finset.univ.filter (fun x : α => S x ∨ x = p)) =
        insert p (Finset.univ.filter S) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, or_comm]
    unfold activeCard
    rw [Fintype.card_subtype, Fintype.card_subtype, hm, Finset.card_insert_of_notMem]
    simp [hp]
  · have hm : (Finset.univ.filter (fun x : α => ¬ S x)) =
        insert p (Finset.univ.filter (fun x : α => ¬ (S x ∨ x = p))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
      by_cases h : x = p
      · subst x
        simp [hp]
      · simp [h]
    unfold futureCard
    rw [Fintype.card_subtype, Fintype.card_subtype, hm, Finset.card_insert_of_notMem]
    simp
theorem close_counts {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p i : α) (hp : ¬ S p) (hi : S i) :
    activeCard (fun x : Complement p i => S x.1) + 1 = activeCard S ∧
    futureCard (fun x : Complement p i => S x.1) + 1 = futureCard S := by
  let e : Complement p i ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hm (T : α → Prop) (q r : α) (hrs : ∀ x, T x → x ≠ r)
      (hqr : ∀ x : α, (x ≠ p ∧ x ≠ i) ↔ (x ≠ q ∧ x ≠ r)) :
      ((Finset.univ.filter (fun x : Complement p i => T x.1)).map e) =
        (Finset.univ.filter T).erase q := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨y, ht, he⟩
      change y.1 = x at he
      subst x
      exact ⟨((hqr y.1).mp y.2).1, ht⟩
    · rintro ⟨hne, ht⟩
      refine ⟨⟨x, (hqr x).mpr ⟨hne, hrs x ht⟩⟩, ht, rfl⟩
  constructor
  · unfold activeCard
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_map e,
      hm S i p (fun x hx h => hp (h ▸ hx)) (fun x => and_comm)]
    exact Finset.card_erase_add_one (by simp [hi])
  · let y : {x : α // ¬ S x} := ⟨p, hp⟩
    let ef : {x : Complement p i // ¬ S x.1} ≃ {x : {x : α // ¬ S x} // x ≠ y} :=
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, fun h => x.1.2.1 (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h),
          fun h => x.1.2 (h.symm ▸ hi)⟩, x.1.2⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun x => Subtype.ext (Subtype.ext rfl) }
    unfold futureCard
    rw [Fintype.card_congr ef]
    have q := Fintype.card_congr (Equiv.sumCompl (fun x : {x : α // ¬ S x} => x = y))
    rw [Fintype.card_sum, Fintype.card_subtype_eq] at q
    rw [Nat.add_comm]
    exact q
end MO155531ScanDP
namespace MO155531ScanDP
def count : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, _, k => if a = 0 ∧ k = 0 then 1 else 0
  | s+1, a, d, k =>
      (if d ≤ k then count s (a+1) d (k-d) else 0) +
      a * count s (a-1) (d+1) k
end MO155531ScanDP
namespace MO155531ScanDP
open scoped Classical
private theorem all_active_of_future_zero {α : Type*} [Fintype α]
    (S : α → Prop) (h : futureCard S = 0) : ∀ x, S x := by
  intro x
  by_contra hx
  have he : IsEmpty {x : α // ¬ S x} := Fintype.card_eq_zero_iff.mp h
  exact he.false ⟨x, hx⟩
private theorem stub_hist_base {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (d k : ℕ) (hs : futureCard S = 0) :
    Fintype.card (ScoreMatches S d k) = count 0 (activeCard S) d k := by
  have hall := all_active_of_future_zero S hs
  have hscore (f : PureMatch α) : stateScore S f d = 0 := by
    have hzero : eventOpens S f = ∅ := by
      ext x
      simp [eventOpens, hall]
    simp [stateScore, weight, hzero]
  by_cases ha : activeCard S = 0
  · by_cases hk : k = 0
    · subst k
      have emptyS : IsEmpty {x : α // S x} := Fintype.card_eq_zero_iff.mp ha
      have hE : IsEmpty α := ⟨fun x => emptyS.false ⟨x, hall x⟩⟩
      let f0 : PureMatch α := ⟨id, fun _ => rfl, fun x => False.elim (hE.false x)⟩
      let g0 : StubMatch S := ⟨f0, fun x => False.elim (hE.false x)⟩
      let r0 : ScoreMatches S d 0 := ⟨g0, hscore f0⟩
      let e : ScoreMatches S d 0 ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => r0
          left_inv := by
            intro r
            apply Subtype.ext
            apply Subtype.ext
            apply Subtype.ext
            funext x
            exact False.elim (hE.false x)
          right_inv := by intro z; cases z; rfl }
      rw [Fintype.card_congr e]
      simp [count, ha]
    · have he : IsEmpty (ScoreMatches S d k) :=
        ⟨fun f => hk (f.2.symm.trans (hscore f.1.1))⟩
      rw [Fintype.card_eq_zero_iff.mpr he]
      simp [count, ha, hk]
  · have hne : Nonempty {x : α // S x} :=
      Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero ha)
    obtain ⟨x⟩ := hne
    have he : IsEmpty (ScoreMatches S d k) :=
      ⟨fun f => f.1.2 x.1 x.2 (hall (f.1.1.1 x.1))⟩
    rw [Fintype.card_eq_zero_iff.mpr he]
    simp [count, ha]
universe u
set_option maxHeartbeats 650000 in
theorem stub_histogram (s : ℕ) :
    ∀ (α : Type u) [LinearOrder α] [Fintype α], ∀ (S : α → Prop) (d k : ℕ),
    futureCard S = s →
    Fintype.card (ScoreMatches S d k) = count s (activeCard S) d k := by
  induction s with
  | zero =>
      intro α _ _ S d k hs
      exact stub_hist_base S d k hs
  | succ s ih =>
      intro α _ _ S d k hs
      let F : Finset α := Finset.univ.filter (fun x => ¬ S x)
      have hF : F.card = s+1 := (Fintype.card_subtype (fun x : α => ¬ S x)).symm.trans hs
      have hn : F.Nonempty := Finset.card_pos.mp (by omega)
      let p := F.min' hn
      have hp : ¬ S p := (Finset.mem_filter.mp (Finset.min'_mem F hn)).2
      have hmin : ∀ x, ¬ S x → p ≤ x := by
        intro x hx
        exact F.min'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      have hOC := open_counts S p hp
      have ho : Fintype.card (ScoreMatches (fun x => S x ∨ x = p) d (k-d)) =
          count s (activeCard S+1) d (k-d) := by
        have hlen : futureCard (fun x => S x ∨ x = p) = s := by omega
        rw [ih α _ d (k-d) hlen, hOC.1]
      have hc (i : {i : α // S i}) :
          Fintype.card (ScoreMatches (fun x : Complement p i.1 => S x.1) (d+1) k) =
          count s (activeCard S-1) (d+1) k := by
        have hCC := close_counts S p i.1 hp i.2
        have hlen : futureCard (fun x : Complement p i.1 => S x.1) = s := by omega
        have ha : activeCard (fun x : Complement p i.1 => S x.1) = activeCard S-1 := by omega
        rw [ih (Complement p i.1) _ (d+1) k hlen, ha]
      rw [stubCard_step S p hp hmin, ho, Finset.sum_congr rfl (fun i _ => hc i)]
      simp [count, activeCard]
end MO155531ScanDP
namespace OMA.S_mo_155531
open scoped Classical
private theorem initial_score {n : ℕ} (M : Matching n) :
    MO155531ScanDP.stateScore (fun _ : Fin (2*n) => False)
      (MO155531ScanDP.permEquiv_pure M) 0 = al M := by
  rw [al_scan_identity]
  unfold MO155531ScanDP.stateScore MO155531ScanDP.weight
  rw [zero_mul, zero_add, MO155531ScanDP.eventOpens, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [not_false_eq_true, true_and]
  change (if j < M.1 j then ((MO155531ScanDP.eventCloses (fun _ : Fin (2*n) => False)
      (MO155531ScanDP.permEquiv_pure M)).filter (· < j)).card else 0) =
    (if j < M.1 j then closedBefore M j else 0)
  by_cases hj : j < M.1 j
  · have hf : ((MO155531ScanDP.eventCloses (fun _ : Fin (2*n) => False)
        (MO155531ScanDP.permEquiv_pure M)).filter (· < j)) =
        (Finset.univ.filter (fun i : Fin (2*n) => i.val < j.val ∧ M.1 i < i)) := by
      ext i
      simp only [MO155531ScanDP.eventCloses, Finset.mem_filter, Finset.mem_univ, true_and,
        not_false_eq_true, false_or, MO155531ScanDP.permEquiv_pure]
      exact and_comm
    simp only [hj, if_true, hf, closedBefore]
  · simp only [hj, if_false]
theorem matching_histogram (n k : ℕ) :
    Fintype.card {M : Matching n // al M = k} = MO155531ScanDP.count (2*n) 0 0 k := by
  let S := fun _ : Fin (2*n) => False
  let base : Matching n ≃ MO155531ScanDP.StubMatch S :=
    MO155531ScanDP.permEquiv_pure.trans
      { toFun := fun f => ⟨f, fun _ h => False.elim h⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext rfl }
  let e : {M : Matching n // al M = k} ≃ MO155531ScanDP.ScoreMatches S 0 k :=
    Equiv.subtypeEquiv base (fun M => by
      change (al M = k) ↔ MO155531ScanDP.stateScore S (MO155531ScanDP.permEquiv_pure M) 0 = k
      rw [initial_score])
  have ha : MO155531ScanDP.activeCard S = 0 := by
    unfold MO155531ScanDP.activeCard
    simp [S]
  have hf : MO155531ScanDP.futureCard S = 2*n := by
    unfold MO155531ScanDP.futureCard
    simp [S]
  rw [Fintype.card_congr e, MO155531ScanDP.stub_histogram (2*n) (Fin (2*n)) S 0 k hf, ha]
end OMA.S_mo_155531
namespace MO155531ScanDP
theorem count_zero_of_horizon_lt (r a d k : ℕ) (h : r < a) :
    count r a d k = 0 := by
  induction r generalizing a d k with
  | zero =>
      simp only [count]
      rw [if_neg (fun hh => by omega)]
  | succ r ih =>
      simp only [count]
      rw [ih (a+1) d (k-d) (by omega), ih (a-1) (d+1) k (by omega)]
      simp
end MO155531ScanDP
namespace MO155531ScanDP
theorem count_score_bound (r : ℕ) :
    ∀ a d o k : ℕ, r = a + 2*o → count r a d k ≠ 0 →
      k ≤ o * (d+a) + o.choose 2 := by
  induction r with
  | zero =>
      intro a d o k hh h
      have ha : a = 0 := by omega
      have ho : o = 0 := by omega
      subst a
      subst o
      by_cases hk : k = 0
      · simp [hk]
      · exact False.elim (h (by simp [count, hk]))
  | succ r ih =>
      intro a d o k hh h
      have hne : (if d ≤ k then count r (a+1) d (k-d) else 0) +
          a * count r (a-1) (d+1) k ≠ 0 := h
      by_cases hOpen : (if d ≤ k then count r (a+1) d (k-d) else 0) ≠ 0
      · have hk : d ≤ k := by
          by_contra hkd
          exact hOpen (if_neg hkd)
        rw [if_pos hk] at hOpen
        cases o with
        | zero =>
            exact False.elim (hOpen (count_zero_of_horizon_lt _ _ _ _ (by omega)))
        | succ o =>
            have hLower := ih (a+1) d o (k-d) (by omega) hOpen
            have hchoose : (o+1).choose 2 = o.choose 2 + o := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
            rw [hchoose, Nat.add_mul, Nat.one_mul]
            simp only [Nat.mul_add] at hLower
            simp only [Nat.mul_add]
            omega
      · have hOpen' : (if d ≤ k then count r (a+1) d (k-d) else 0) = 0 := by
          by_contra h'; exact hOpen h'
        rw [hOpen', zero_add] at hne
        have ha : a ≠ 0 := by
          intro hz
          subst a
          exact hne (Nat.zero_mul _)
        have hc : count r (a-1) (d+1) k ≠ 0 := by
          intro hz
          exact hne (by rw [hz, Nat.mul_zero])
        have hLower := ih (a-1) (d+1) o k (by omega) hc
        have hda : d+1+(a-1) = d+a := by omega
        rwa [hda] at hLower
theorem no_scores_above (n k : ℕ) (hk : n.choose 2 < k) : count (2*n) 0 0 k = 0 := by
  by_contra h
  have hb := count_score_bound (2*n) 0 0 n k (by omega) h
  simp at hb
  omega
end MO155531ScanDP
namespace MO155531ScanDP
structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  m : ℕ
def Row.slot (r : Row) (j : Fin 3) : ℕ :=
  (Fin.cases r.a (fun i => (Fin.cases r.b (fun _ => r.c) i)) j)
def Row.freq (r : Row) (k : ℕ) : ℕ :=
  (if r.a = k then 1 else 0) + (if r.b = k then 1 else 0) + (if r.c = k then 1 else 0)
def rowFrequency (rows : List Row) (k : ℕ) : ℕ :=
  (rows.map (fun r => r.m * r.freq k)).sum
theorem row_card (r : Row) (k : ℕ) :
    Fintype.card {j : Fin 3 // r.slot j = k} = r.freq k := by
  rw [Fintype.card_subtype, Finset.card_filter]
  rw [Fin.sum_univ_three]
  rfl
theorem rowFrequency_eq_sum (rows : List Row) (k : ℕ) :
    rowFrequency rows k = ∑ i : Fin rows.length, rows[i].m *
      Fintype.card {j : Fin 3 // rows[i].slot j = k} := by
  simp_rw [row_card]
  unfold rowFrequency
  conv_lhs => rw [← List.ofFn_getElem (xs := rows)]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl
end MO155531ScanDP
end OMA155531Flat_0001

section OMA155531Flat_0002
namespace MO155531ScanDP
theorem count_earlier_shift (r : ℕ) :
    ∀ a o d e k : ℕ, r=a+2*o →
      count r a (d+e) k =
        if e*o ≤ k then count r a d (k-e*o) else 0 := by
  induction r with
  | zero =>
      intro a o d e k h
      have ha : a=0 := by omega
      have ho : o=0 := by omega
      subst a
      subst o
      simp [count]
  | succ r ih =>
      intro a o d e k h
      have hOp :
          (if d+e ≤ k then count r (a+1) (d+e) (k-(d+e)) else 0) =
          (if e*o ≤ k then
            (if d ≤ k-e*o then count r (a+1) d (k-e*o-d) else 0)
            else 0) := by
        cases o with
        | zero =>
            have hz : r<a+1 := by omega
            simp [count_zero_of_horizon_lt _ _ _ _ hz]
        | succ o =>
            rw [ih (a+1) o d e (k-(d+e)) (by omega)]
            simp only [Nat.mul_succ]
            split_ifs <;> try omega
            congr 1
            omega
      have hCl :
          a*count r (a-1) (d+e+1) k =
            if e*o ≤ k then a*count r (a-1) (d+1) (k-e*o) else 0 := by
        by_cases ha : a=0
        · subst a
          simp
        · rw [show d+e+1=d+1+e by omega,ih (a-1) o (d+1) e k (by omega)]
          split_ifs <;> simp
      simp only [count]
      rw [hOp,hCl]
      split_ifs <;> simp_all
end MO155531ScanDP
namespace MO155531Finite
open MO155531ScanDP
def fwd : (u d k : ℕ) → ℕ
  | 0, 0, k => if k = 0 then 1 else 0
  | 0, _+1, _ => 0
  | u+1, 0, k => fwd u 0 k
  | u+1, d+1, k =>
      if d≤u then
        (if d+1≤k then fwd u (d+1) (k-(d+1)) else 0) +
          (u+1-d)*fwd (u+1) d k else 0
termination_by u d _ => u+d
theorem fwd_invalid (u d k : ℕ) (h : u<d) : fwd u d k = 0 := by
  cases u with
  | zero =>
      cases d with
      | zero => omega
      | succ d => rw [fwd]
  | succ u =>
      cases d with
      | zero => omega
      | succ d => rw [fwd,if_neg (by omega)]
theorem fwd_zero_closes (u k : ℕ) : fwd u 0 k = if k=0 then 1 else 0 := by
  induction u with
  | zero => rw [fwd]
  | succ u ih => rw [fwd,ih]
theorem fwd_suffix (t : ℕ) :
    ∀ u d k : ℕ, u+d=t → d≤u →
      count (u+d) (u-d) 0 k = (u-d).factorial*fwd u d k := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro u d k hut hdu
      cases u with
      | zero =>
          have hd : d=0 := by omega
          subst d
          simp [count,fwd]
      | succ u =>
          cases d with
          | zero =>
              simp only [Nat.sub_zero,count,fwd]
              have hz : count u (u+1+1) 0 k = 0 := count_zero_of_horizon_lt _ _ _ _ (by omega)
              have hShift := count_earlier_shift u u 0 0 1 k (by omega)
              simp only [Nat.zero_add,Nat.mul_zero,Nat.zero_le,if_true,Nat.sub_zero] at hShift
              have hi := ih u (by omega) u 0 k (by omega) (by omega)
              simp only [Nat.add_zero,Nat.sub_zero] at hi
              rw [show u+1-1=u by omega,hz,hShift,hi,Nat.factorial_succ]
              simp [mul_assoc]
          | succ d =>
              have hdu' : d≤u := by omega
              let a := u-d
              have ha : u+1-(d+1) = a := by dsimp [a]; omega
              have hO : count (u+1+d) (a+1) 0 k = (a+1).factorial*fwd (u+1) d k := by
                have hi := ih (u+1+d) (by omega) (u+1) d k rfl (by omega)
                have hea : u+1-d=a+1 := by dsimp [a]; omega
                rwa [hea] at hi
              have hC : a*count (u+1+d) (a-1) 1 k =
                  a.factorial*(if d+1≤k then fwd u (d+1) (k-(d+1)) else 0) := by
                by_cases haz : a=0
                · have hu : u<d+1 := by dsimp [a] at haz; omega
                  rw [fwd_invalid _ _ _ hu,haz]
                  split_ifs <;> simp
                · have hp : d+1≤u := by dsimp [a] at haz; omega
                  have hShift := count_earlier_shift (u+1+d) (a-1) (d+1) 0 1 k
                    (by dsimp [a]; omega)
                  have hea : u-(d+1)=a-1 := by dsimp [a]; omega
                  have hi := ih (u+d+1) (by omega) u (d+1) (k-(d+1)) (by omega) hp
                  rw [hea,show u+(d+1)=u+1+d by omega] at hi
                  simp only [Nat.zero_add,Nat.one_mul] at hShift
                  rw [hShift,hi]
                  have hFact : a*(a-1).factorial = a.factorial := by
                    have hA : a-1+1=a := by omega
                    rw [←hA,Nat.factorial_succ]
                    congr 2
                  split_ifs
                  · rw [←mul_assoc,hFact]
                  · simp
              rw [show u+1+(d+1) = (u+1+d)+1 by omega,ha]
              simp only [count,Nat.zero_le,if_true,Nat.sub_zero,Nat.zero_add]
              rw [hO,hC,fwd,if_pos hdu',Nat.factorial_succ]
              have hea : u+1-d=a+1 := by dsimp [a]; omega
              rw [hea]
              ring
theorem fwd_count (n k : ℕ) : fwd n n k = count (2*n) 0 0 k := by
  have h := fwd_suffix (2*n) n n k (by omega) (by omega)
  simpa only [show n+n=2*n by omega,Nat.sub_self,Nat.factorial_zero,Nat.one_mul] using h.symm
end MO155531Finite
namespace MO155531Finite
open Finset Polynomial
open scoped Polynomial
noncomputable def forwardPoly : (u d : ℕ) → Polynomial ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | u+1, 0 => forwardPoly u 0
  | u+1, d+1 =>
      if d≤u then X^(d+1)*forwardPoly u (d+1) +
        C (u+1-d)*forwardPoly (u+1) d else 0
termination_by u d => u+d
theorem forwardPoly_invalid (u d : ℕ) (h : u<d) : forwardPoly u d = 0 := by
  cases u <;> cases d
  · omega
  · rw [forwardPoly]
  · omega
  · rw [forwardPoly,if_neg (by omega)]
theorem forwardPoly_zero (u : ℕ) : forwardPoly u 0 = 1 := by
  induction u with
  | zero => rw [forwardPoly]
  | succ u ih => rw [forwardPoly,ih]
theorem forwardPoly_coeff (t : ℕ) :
    ∀ u d k : ℕ, u+d=t → (forwardPoly u d).coeff k = fwd u d k := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro u d k ht
      cases u <;> cases d
      · rw [forwardPoly,fwd]
        simp [coeff_one]
      · rw [forwardPoly,fwd,coeff_zero]
      · rw [forwardPoly,fwd]
        exact ih _ (by omega) _ _ _ rfl
      case succ.succ u d =>
        rw [forwardPoly,fwd]
        by_cases h : d ≤ u
        · simp only [if_pos h,coeff_add,coeff_X_pow_mul',coeff_C_mul,
            ih (u+(d+1)) (by omega),ih ((u+1)+d) (by omega)]
        · simp only [if_neg h,coeff_zero]
theorem forwardPoly_eval_next (B u d : ℕ) (h : d≤u) :
    (forwardPoly (u+1) (d+1)).eval B =
      (forwardPoly u (d+1)).eval B * B^(d+1) +
        (u+1-d)*(forwardPoly (u+1) d).eval B := by
  rw [forwardPoly,if_pos h]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C]
  rw [mul_comm (B^(d+1))]
theorem coeff_le_eval_one (p : Polynomial ℕ) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases h : p.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt h]
    omega
  · rw [eval_eq_sum_range]
    simp only [one_pow,mul_one]
    apply Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
private theorem ofDigits_coeffs (B K : ℕ) (p : Polynomial ℕ) (hp : p.natDegree < K) :
    Nat.ofDigits B (List.ofFn (fun i : Fin K => p.coeff i.val)) = p.eval B := by
  rw [Nat.ofDigits_eq_sum_mapIdx,List.mapIdx_eq_ofFn,eval_eq_sum_range' hp]
  simp only [List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i*B^i) K
theorem packed_poly_injective (B : ℕ) (hB : 1<B) (p q : Polynomial ℕ)
    (hp : p.eval 1 < B) (hq : q.eval 1 < B) (he : p.eval B = q.eval B) :
    p=q := by
  classical
  let K := max p.natDegree q.natDegree+1
  have hpK : p.natDegree < K := by dsimp [K]; omega
  have hqK : q.natDegree < K := by dsimp [K]; omega
  let lp := List.ofFn (fun i : Fin K => p.coeff i.val)
  let lq := List.ofFn (fun i : Fin K => q.coeff i.val)
  have hlen : lp.length=lq.length := by simp [lp,lq]
  have hP : ∀ x∈lp, x<B := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i,rfl⟩
    exact (coeff_le_eval_one p i.val).trans_lt hp
  have hQ : ∀ x∈lq, x<B := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i,rfl⟩
    exact (coeff_le_eval_one q i.val).trans_lt hq
  have hEq : Nat.ofDigits B lp = Nat.ofDigits B lq := by
    dsimp only [lp,lq]
    rw [ofDigits_coeffs B K p hpK,ofDigits_coeffs B K q hqK,he]
  have hl := Nat.ofDigits_inj_of_len_eq hB hlen hP hQ hEq
  apply Polynomial.ext
  intro i
  by_cases hi : i<K
  · have hc := congrArg (fun l : List ℕ => l[i]?) hl
    change (List.ofFn (fun i : Fin K => p.coeff i.val))[i]? =
      (List.ofFn (fun i : Fin K => q.coeff i.val))[i]? at hc
    simp only [List.getElem?_ofFn,hi,dif_pos] at hc
    exact Option.some.inj hc
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i)]
end MO155531Finite
namespace MO155531Finite
open Finset Polynomial
def at0 (a : Array ℕ) (i : ℕ) : ℕ := (a[i]?).getD 0
def powers (B : ℕ) : ℕ → Array ℕ
  | 0 => #[1]
  | t+1 =>
      let prev := powers B t
      prev.push (B*at0 prev t)
@[simp] theorem powers_size (B t : ℕ) : (powers B t).size=t+1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [powers,ih]
theorem powers_get (B t i : ℕ) (h : i≤t) : at0 (powers B t) i=B^i := by
  induction t generalizing i with
  | zero =>
      have he : i=0 := by omega
      subst i
      rfl
  | succ t ih =>
      by_cases hl : i≤t
      · simp only [at0,powers,Array.getElem?_push,powers_size,if_neg (by omega : i≠t+1)]
        exact ih i hl
      · have he : i=t+1 := by omega
        subst i
        unfold at0
        rw [powers,Array.getElem?_push,powers_size,if_pos rfl,Option.getD_some,ih t (by omega)]
        rw [pow_succ,mul_comm]
def partialRow (pw old : Array ℕ) (u : ℕ) : ℕ → Array ℕ
  | 0 => #[1]
  | d+1 =>
      let q := partialRow pw old u d
      q.push (at0 old (d+1)*at0 pw (d+1)+(u-d)*at0 q d)
def packedRow (pw : Array ℕ) : ℕ → Array ℕ
  | 0 => #[1]
  | u+1 => partialRow pw (packedRow pw u) (u+1) (u+1)
theorem packedRow_step (pw : Array ℕ) (u : ℕ) (q : Array ℕ)
    (hq : packedRow pw u=q) :
    packedRow pw (u+1)=partialRow pw q (u+1) (u+1) := by
  rw [packedRow,hq]
@[simp] theorem partialRow_size (pw old : Array ℕ) (u d : ℕ) :
    (partialRow pw old u d).size=d+1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [partialRow,ih]
@[simp] theorem packedRow_size (pw : Array ℕ) (u : ℕ) :
    (packedRow pw u).size=u+1 := by cases u <;> simp [packedRow]
theorem partialRow_get (B : ℕ) (pw old : Array ℕ) (u d : ℕ)
    (hP : ∀ i≤u+1, at0 pw i=B^i)
    (hOld : ∀ i, at0 old i=(forwardPoly u i).eval B)
    (hd : d≤u+1) :
    ∀ i≤d, at0 (partialRow pw old (u+1) d) i = (forwardPoly (u+1) i).eval B := by
  induction d with
  | zero =>
      intro i hi
      have he : i=0 := by omega
      subst i
      simp [partialRow,at0,forwardPoly_zero]
  | succ d ih =>
      intro i hi
      by_cases hl : i≤d
      · simp only [at0,partialRow,Array.getElem?_push,partialRow_size,if_neg (by omega : i≠d+1)]
        exact ih (by omega) i hl
      · have he : i=d+1 := by omega
        subst i
        unfold at0
        rw [partialRow,Array.getElem?_push,partialRow_size,if_pos rfl,Option.getD_some]
        rw [hP _ (by omega),hOld,ih (by omega) d (by omega)]
        exact (forwardPoly_eval_next B u d (by omega)).symm
theorem packedRow_eval (B : ℕ) (pw : Array ℕ) (N : ℕ)
    (hP : ∀ i≤N, at0 pw i=B^i) (u : ℕ) (hu : u≤N) (i : ℕ) :
    at0 (packedRow pw u) i=(forwardPoly u i).eval B := by
  induction u generalizing i with
  | zero =>
      cases i with
      | zero => simp [packedRow,at0,forwardPoly]
      | succ i => simp [packedRow,at0,forwardPoly]
  | succ u ih =>
      by_cases hi : i≤u+1
      · rw [packedRow]
        exact partialRow_get B pw _ u (u+1) (fun i hi => hP i (by omega))
          (fun i => ih (by omega) i) (by omega) i hi
      · have ho : (packedRow pw (u+1)).size ≤ i := by simp; omega
        rw [at0,Array.getElem?_eq_none ho,Option.getD_none,
          forwardPoly_invalid _ _ (by omega),eval_zero]
end MO155531Finite
namespace MO155531Finite
open Finset Polynomial MO155531ScanDP
open scoped Polynomial
def bucketInsert (a : Array ℕ) (r : Row) : Array ℕ :=
  ((a.modify r.a (·+r.m)).modify r.b (·+r.m)).modify r.c (·+r.m)
def buckets (K : ℕ) (rows : List Row) : Array ℕ :=
  rows.foldl bucketInsert (Array.replicate (K+1) 0)
private theorem at0_add_bucket (ar : Array ℕ) (i k m : ℕ) (hk : k<ar.size) :
    at0 (ar.modify i (·+m)) k = at0 ar k+(if i=k then m else 0) := by
  unfold at0
  rw [Array.getElem?_modify]
  by_cases h : i=k
  · subst i
    rw [if_pos rfl,if_pos rfl,Array.getElem?_eq_getElem hk]
    rfl
  · rw [if_neg h,if_neg h,Nat.add_zero]
private theorem bucketInsert_get (ar : Array ℕ) (r : Row) (k : ℕ) (hk : k<ar.size) :
    at0 (bucketInsert ar r) k = at0 ar k+r.m*r.freq k := by
  unfold bucketInsert
  rw [at0_add_bucket _ _ _ _ (by simpa),at0_add_bucket _ _ _ _ (by simpa),at0_add_bucket _ _ _ _ hk]
  unfold Row.freq
  split_ifs <;> simp [Nat.mul_succ,Nat.add_assoc,Nat.add_comm]
private theorem fold_bucket (rows : List Row) (ar : Array ℕ) (k : ℕ) (hk : k<ar.size) :
    at0 (rows.foldl bucketInsert ar) k = at0 ar k+rowFrequency rows k := by
  induction rows generalizing ar with
  | nil => simp [rowFrequency]
  | cons r rs ih =>
      rw [List.foldl_cons,ih _ (by simpa only [bucketInsert,Array.size_modify]),bucketInsert_get _ _ _ hk]
      simp [rowFrequency,Nat.add_assoc]
theorem buckets_get (K k : ℕ) (rows : List Row) (hk : k≤K) :
    at0 (buckets K rows) k=rowFrequency rows k := by
  rw [buckets,fold_bucket _ _ _ (by simpa using Nat.lt_succ_of_le hk)]
  simp [at0,hk]
@[simp] theorem buckets_size (K : ℕ) (rows : List Row) : (buckets K rows).size=K+1 := by
  have H (l : List Row) (a : Array ℕ) : (l.foldl bucketInsert a).size=a.size := by
    induction l generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons,ih]; simp [bucketInsert]
  rw [buckets,H,Array.size_replicate]
def powSquare (B : ℕ) : ℕ → ℕ
  | 0 => B
  | d+1 => let p := powSquare B d; p*p
theorem powSquare_spec (B d : ℕ) : powSquare B d=B^(2^d) := by
  induction d with
  | zero => simp [powSquare]
  | succ d ih => simp [powSquare,ih,pow_succ,pow_mul]
def packDyadic (B : ℕ) (A : Array ℕ) : ℕ → ℕ → ℕ
  | 0, o => at0 A o
  | d+1, o => packDyadic B A d o + powSquare B d*packDyadic B A d (o+2^d)
theorem packDyadic_eval (B : ℕ) (A : Array ℕ) (d o : ℕ) :
    packDyadic B A d o=∑ j∈range (2^d), at0 A (o+j)*B^j := by
  induction d generalizing o with
  | zero => simp [packDyadic]
  | succ d ih =>
      rw [packDyadic,powSquare_spec,ih o,ih (o+2^d)]
      rw [show (2 : ℕ)^(d+1)=2^d+2^d by rw [pow_succ]; omega]
      rw [Finset.sum_range_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add,←Nat.add_assoc]
      ring
noncomputable def rowPoly : List Row → Polynomial ℕ
  | [] => 0
  | r::rs => monomial r.a r.m + monomial r.b r.m + monomial r.c r.m + rowPoly rs
theorem rowPoly_coeff (rows : List Row) (k : ℕ) : (rowPoly rows).coeff k = rowFrequency rows k := by
  induction rows with
  | nil => simp [rowPoly,rowFrequency]
  | cons r rs ih =>
      simp only [rowPoly,coeff_add,coeff_monomial,ih,rowFrequency,List.map_cons,List.sum_cons,Row.freq]
      split_ifs <;> simp [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem rowPoly_eval_one (rows : List Row) : (rowPoly rows).eval 1 = 3*(rows.map Row.m).sum := by
  induction rows with
  | nil => simp [rowPoly]
  | cons r rs ih =>
      simp only [rowPoly,eval_add,eval_monomial,one_pow,mul_one,ih,List.map_cons,List.sum_cons]
      omega
theorem rowPoly_degree (K : ℕ) (rows : List Row) (hrows : ∀ r∈rows, r.a+r.b+r.c=K) :
    (rowPoly rows).natDegree≤K := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [rowPoly_coeff]
  unfold rowFrequency
  apply List.sum_eq_zero_iff.mpr
  intro n hn
  rcases List.mem_map.mp hn with ⟨r,hr,rfl⟩
  have ht := hrows r hr
  have hA : r.a≠i := by omega
  have hB : r.b≠i := by omega
  have hC : r.c≠i := by omega
  simp [Row.freq,hA,hB,hC]
theorem buckets_pack_eq (B K d : ℕ) (rows : List Row) (hK : K < 2^d)
    (hrows : ∀ r∈rows, r.a+r.b+r.c=K) :
    packDyadic B (buckets K rows) d 0=(rowPoly rows).eval B := by
  have hdeg := rowPoly_degree K rows hrows
  have hd : (rowPoly rows).natDegree < 2^d := hdeg.trans_lt hK
  rw [packDyadic_eval,eval_eq_sum_range' hd]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.zero_add]
  by_cases hk : j≤K
  · rw [buckets_get _ _ _ hk,rowPoly_coeff]
  · rw [at0,Array.getElem?_eq_none (by rw [buckets_size]; omega),Option.getD_none,
      coeff_eq_zero_of_natDegree_lt (by omega)]
theorem packed_certificate_sound (B limit n d : ℕ) (rows : List Row)
    (hb : 1<B) (hn : n≤limit) (hd : n.choose 2<2^d)
    (hvalid : rows.all (fun r => decide (r.a+r.b+r.c=n.choose 2)) = true)
    (hsize : 3*(rows.map Row.m).sum < B)
    (hcount : at0 (packedRow (powers 1 limit) n) n < B)
    (hpack : packDyadic B (buckets (n.choose 2) rows) d 0 =
      at0 (packedRow (powers B limit) n) n) :
    ∃ P : Finpartition (Finset.univ : Finset (OMA.S_mo_155531.Matching n)),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ M ∈ O, OMA.S_mo_155531.al M = n.choose 2 := by
  have hv : ∀ r∈rows, r.a+r.b+r.c=n.choose 2 :=
    fun r hr => of_decide_eq_true (List.all_eq_true.mp hvalid r hr)
  rw [buckets_pack_eq _ _ _ _ hd hv,packedRow_eval B _ limit (powers_get B limit) n hn] at hpack
  rw [←rowPoly_eval_one] at hsize
  rw [packedRow_eval 1 _ limit (powers_get 1 limit) n hn] at hcount
  have h := packed_poly_injective B hb _ _ hsize hcount hpack
  apply OMA.S_mo_155531.private_sparse_bridge n
    (fun i : Fin rows.length => rows[i].m) (fun i => rows[i].slot)
  · intro i
    exact hv rows[i] (List.getElem_mem i.isLt)
  · intro k
    rw [← rowFrequency_eq_sum rows k, OMA.S_mo_155531.matching_histogram, ← fwd_count,
      ← forwardPoly_coeff (n+n) n n k rfl, ← h, rowPoly_coeff]
end MO155531Finite
end OMA155531Flat_0002

section OMA155531Flat_0003
namespace MO155531Finite
open MO155531ScanDP
namespace Greedy
def base : ℕ := 6277101735386680763835789423207666416102355444464034512896
def payload : Array (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := #[(1,0,0x7,0x2,0x1,0x2),
(2,0,0xb,0x6,0x1,0x6),
(6,0,0x48bb,0xa4,0x2,0x1c),
(10,0,0x222a93,0x1ac,0x2a,0x38),
(15,1,0x155aa3,0x12be,0x1ab2,0x10),
(22,0,0x56e9aaaa3,0x1bb7a8,0xbe,0xf0),
(28,0,0x185943,0x53c9823e,0x1ca,0x1b0),
(36,0,0x122885c43,0xa4eaca3e,0x73262a,0x160),
(45,0,0x14c83,0x28aada3e,0x14cb2cb6,0x3a0),
(55,0,0x1783,0x4d38aab143e,0x53ecb262e,0x620),
(66,0,0x122984e17a783,0xaa4d4e5c7846443e,0x12ce6e2c4a,0x1c0),
(78,0,0x578563183,0x1492430b9ae2e743e,0x14ea62e2c98994,0x7c0),
(91,0,0xe1388b03,0x33cee2309c118483e,0x28cccb88c2618,0xe40),
(105,0,0x5532918af03,0x4fbeaca4f08c138a83e,0x1a4eb9ea4f0b88c2638,0x1540),
(120,1,0x122a4cdd03,0xcf2ded4309c270ac139283e,0x1edbbdd470b88c2704648,0x1cc0),
(136,14,0x18992ca58a92781555755d75d57abbba583,0x1522c9e8b91f11712545c4a13111a7c6911674a1d649649c44449d1e54768b22496592596591a0,0x1cb26754c5795571911869679d1384452713162a533e1,0x980),
(153,0,0x154ca8430ef03,0x13c23a20c2b08609c10c0503e,0x133299d8bd2c2309c2f09c11830,0x1a80),
(171,0,0x14216c8570f103,0x532e924314f118230a8609c10c1503e,0x693ecccbc2f04f0988e09c2b0b11870,0x2c80),
(237,6,0x5f81d2749d2749d27549d2749d2749d2749d2749d2749d2749d2749d27498e02269a69f148697857041f874874561a4a13c188744c54697c1d10695c1085c4107e1d549dd645c7d7b42e03,0x1782fdd659e7931317171b1b1f1f118461384e158560632672cb6bdc7918461782709e0bc13c10c2903e,0x110dc95e69e750ac225908461a7742124611171a59e46c62198747c4a138646c2d45c2aaaaaaaaaaa,0x4200542acb74bccc5c342440409b3813f39abb8519ffa6c0d032a72c853f5b3368888680a1b462559b306580dbe1e008a6512cc0e7d17ccdd466c0340fe722ba1bcf372b528b01759387cd8a56f543f9f1a00c80),
(210,0,0x155a894d2a148410925603,0x4918b9e6de6bcc309604382b85c21825812c11c3d03e,0xab58b6ccea1813c2e4608609e0b2e270ac13950,0x5380),
(231,0,0x5222916a12a42905a9a03,0xcf43098a1609c2db8e1d82382782e13c10c5103e,0x2b32935061cb67f2ee2b82f0960ac2f0431f0,0x6880),
(260,0,0x13822755461a7447911e49df4216854e8563ae203,0x1cbf32236a1878b6caa4582b08e0a6086041811c6903e,0x2eaf772a628cce93c4e10c08e0ae0860960b84b04e060,0x893d6bea5b8ac7e527c5e0fd5e033694d56a67c841a56ea895581f380),
(280,0,0x4475461a7611e562816f85632e03,0xbdab799cba91c139382302241c1782b0b608e09e04f04b00203e,0x1b2236cdae13266a4582f82382709e0bc13c10c1a0,0x2359e67ab62e8d9ac9f8f8495d8149cc97bae3aaaf01d4cbb605b801700),
(300,0,0x5309888ec03,0x1ce4672ed4e2382a9360a498262b0b608e09e04f04b03203e,0x498d375249812c11e08702582d8298230bc13c10c2a0,0x5b00),
(325,0,0x85a70265509262617ce03,0x6aad6132ae6e90e04b8784ea4184f0262782f825829810604f06a03e,0x14da62ab3c610e1d82679ab8c27820c0b609c21825812c11c3e0,0x8d00),
(351,0,0x48b9484e9221626846222a610c3c80403,0xaba67c493a491e1e119e2c98b2ca44c1b822c12c0a60ab609609e04c4b09a03e,0x14eaa99aa478778231782cba4b824c08608702582d823827813c12c560,0xc100),
(378,0,0x14504e1244e84a24d32f08ec03,0x124e62e93d8abeaf84e0b9e2cb2ca4d84e09302b821c0be045811604f0da03e,0x14a62ecab92b8c27866199d9d8aa45c08c2982f08302582b827813c12c6a0,0xf700),
(406,0,0x846321084d094244309a403,0x6af58ab2cbfa4fa6118298262ade6cb291f07e097021822c0a60be045811604f11203e,0x1ac659b2ad2a22c29373247826c0ae08f029820c09e0ae04e13c12c7a0,0x12f00),
(435,1,0x1596c545a4f852713c2224ab0403,0x1becb96132c235260465c10e192a40c09f02382d823c0ae083011e047810615203e,0x4fcc64c138b318c93c760bb930b7524f827c0b6093021829820c09e049810604f02c0,0x16900),
(471,0,0x12749d24e124475e25d9717a6131108a153b30a9c16eb1403,0xbeadf6b7967e28890e08e14308c2e4cb2903067047025826c0b2d822c083011e047810619203e,0xbb24f930aaabaddb35930bfe0b71988c5898b2cba702f826c08e0ae08b020c09e049810604f05c0,0x2c585572f04c259352de4fba8ce0ece2fd8180a1fb7e4c8aaad083c925ae774575548da09008d9100),
(498,14,0x1d3197524634924a24a84a229055b8c301755d575d5755d575d7555f55d755d75d575d755d75d755d75d575d755d75d575d755d75d575d575d755d755d755d755d74babbabbbabbbbba4ee92492cf103,0x752275a75d551e546971516545c421b1d1719131285911f1282b10417854421987e876443069685615c87561e875e1a85761041287c761041d8745c4507e1d148761041a4705a1387a111f1184d046164c447d21249249249916492444d04f0493419859141d84106e15c85e15887c74825f128231f452644259795092da2492c892496492592496492592496492592592496496496496496592596496596496596596445964444444c5cc0,0x1fda62e2d2f191b1279e746c4c421b12461c21df1686c7e6c557c450561184107c547c5e1644542310855b07911b154125e124c7966610879e5c69e59a546955a1181,0x1e700),
(535,0,0x46127549d18492575e72753132505c25442e16a2a4d7403,0x72fc4aeb8462e118b2a9372ed87b1f043c14c09e0b91b059a43c0af027828c083025c0be041c0498126043803403e,0x2eab39c8c2af286690e04d82d86de2d62cb290b02bc09c20c09f023824c0ae087029812e04381060c40,0x3c53f5ebfb3a774ea01a70d883223654f4260911808ac7a06e09047fa65c4cf5fe3c2812002b4874002200),
(563,0,0x55725c4549535e9230444f05a24b8bc16da403,0x12ace78b3170ab4c7318b498138b6ce266e0988c5c138aaa43c1dc08f02ac09609f020c093013604f811e04580c403e,0x6ecde2caa4b09c7e938e08702b1918988c2e6cb7b7022c0ab02309609b02d823c0ae083011e04781060fc0,0x80d64872062431c29d6e3e82081b8843d01c944bc00b200),
(660,8,0x45c05749d2749d2749d2749d2749d2749d2749d2749d2749d27447549d25749d52749d2749d2749d2744c0747991a7c521a5e1c869f8490693c1641a69a6f0621a450557b0450546707086c45047078869a4f0645c49e86956c15d5d755f5d7d75d7d7c9a2601795755d5755d755d75d5755d75d57d5755d75d755d75d575d75d575d755d75d755d75d575d755d75d575d755d75d575d575d755d755d755d755d755d755d7babbabbabbbbbbbbbba4e92492c923e03,0x4381555555555555555555255495555555550e0495555555555555492595259511291187a167c621985a171282d8410561915184505998610570621e85615171598721e544e1da84507e1986905911586616869985507965e1287c62171d92748492492492492492645926505b04925506e1e4d0430546a1d857a1f1286615a85618824bc4a0b69f1285c74271d1499108c6459109249910924b22492592496492496492592496492592496492592592496496496496496496496592596496592596596596596596445911111131111080,0x83ffdd5d485c645e15117191d1b8495171279d111d51d8695d126e15e87c779d141384a1384a1f82a7c5507c561e875e171a8646c4e134111dc1b416c1841dc18416796492c16869f1f148561d1d6795dd191a69255555555555555555f81,0x2419f3a1d08838ca8450d94fb276579e373eb4b4f50370c7d836bfdbfe7937004065ebecf595b1d0c4ed0deabb19f6e41726b9e23b00b38c2a5b4776cff2db173e0658c731d095458b24b37a23b01065c204dd154602a1f1e51d4907e83f8330dff792fdb8546e031ff9457b47e708e2acea800af8d8602edda717c9d808227471298a4b5b40d71489bc2a75ed2a7c40f32b672016a681b13be398bac27912a87c71411ae3974c766e026c40e2ccc7d9857736b6de643791e3777ea6f213c9ee9b80feb73eb112ffbe50455e861648a57fe8b84fbfe39008b62850028e4827e102e1558f721752d022295d1c80d4c9177baf61a9be1e6908ee8b474c5a2ae6dbd7b946203b5057a35fb01f45e473b912a92fc89e9943e58ce402a992145944d352c18bb08aa7d37537f9843fadf984eec3b2f9a13500950cb7acd09178b3fce3ccbb35af5f312b126553701129c03600),
(633,0,0x759a75c946aaaae240aaaaaaabaeaabaaaed6a81b93ae4ea4eb93ae4ae4eb93ae4eb93ae4eb93ae4eb92b93ae6c03,0x4aa6772e382187c7c2b1717130b9658b792f06b069c18c19f066c15c19304f062c11c18307e1b61b86985e1961386187c6b1718c7999daa300,0x6dca4187c7c2b1717130b9659cac9c18c19f05b065c14c18f04b061c18307e1b61b86985e1961386187c6b1718c7999b7fc0,0x19764144344126c46bb0d4e35f627615db90734e990401d600),
(668,0,0x155c97255cee849512c221723a817a0b803,0x4a919cb2ee62b1898aa40c10c04dace290c262a304cb6ef845816c081809702dc09302ac08f027c04f042c04b812e045828403e,0x1bdaebded4e1359f2b18bd06086087011f06302ed99ab0180930270b3022c0a7021c09b021823c04b8136045810e1a40,0x20483509675c768aeeb540ae4d1543386e3bf7bfd192c025600),
(709,0,0x4e15d274c695c45df49558b22124e093088cc2a214c22d803,0x1ca4f6b2919709971aab77f2dc491e09e0b90e0493618c0ac2939b690305f0216026c0bf02dc09302ac08f011b021c042c04e126047832403e,0x6aaf6984e4c6c2a31b9d966b1e04e4e0bc2182181160ac11c7c271a62e6dca40c0bc2f82fc08f02cc08b029c09f020c093013604f82981310e1dc0,0x395476e119db70fc3fc0d1f293cca07d0a84bb3647bdc5d00a2b3eb4bd4390678e5fc2bd16652a7e7716abe3b29b4d6c02d600),
(743,14,0x1d669d765a544aac224965ab133b4d1716caac175e3b04cd7016d55755d755d575f555d755d57d575d575d575d755d75d755d75d575d75d575d75d575d75d575d75d575d755d75d755d75d575d755d75d575d755d755d75d575d575d755d755d755d755d755d755d755d7bababbabbbabbbbbbbbbbba4ee92492492cb2c203,0x1d5259251629131551e4991b1515d1f12248661485c5a1b1ca1d1f874442131084211c1a545a1b84d0575e1679a25416c1541a4704d04e111b1c87c6e11188746456167a1a64418194178545a15c167a869b86d0761a721bc18411869111c18869685f078869c85707649c4421249249249249249249249a84e1249117417c1249641b8545212c14411c191a87e15041f12857987215f1282586209911486148249c7424991171d096564424926442492c8924964924964924964924964925924925924964925924964925925924964964925925925925925925925925964964965925965925965965965965965911659111111111131313180,0x7f2d95dcb315ff4c5951f1915d612554661d1e6c64790829844258591191d185a1b1785895a11c17413c1885706105931f86a1b8410661f849066171287e10a059187955dc1112410c158721d15bc1c8430721e4c561087966c496594844492443781,0xcc5c5c881486060c2a51a5d4da37f86e7e5784b70c57184039600)]
def zeroCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => if x%2=1 then 0 else 1+zeroCount k (x/2)
def header (x : ℕ) : ℕ × ℕ :=
  let k := zeroCount 16 x
  let b := 1 <<< k
  ((x >>> (k+1))%b+b-1, x >>> (2*k+1))
def nextToken (wide : Bool) : ℕ × ℕ → ℕ × (ℕ × ℕ)
  | (n+1, w) => (0,n,w)
  | (0,w) =>
    let (v,w) := header w
    if wide then
      let b := 1 <<< v
      (b+w%b,header (w >>> v))
    else (v+1,header w)
def offsetBy (b x : ℕ) : ℕ :=
  if x%2=0 then b+x/2 else b-(x/2+1)
def pivot (K rank lowTie : ℕ) : ℕ :=
  let front := (K+2)/3
  if rank<front then K-rank else
    let d := rank-front
    if (d%2==0) == ((K%3 != 0) || (lowTie != 0)) then d/2 else K-front-d/2
structure Replay where
  rank : ℕ
  ranks : ℕ × ℕ
  high : ℕ × ℕ
  low : ℕ × ℕ
  amounts : ℕ × ℕ
  prevHigh : Option ℕ
  prevLow : Option ℕ
  residual : ℕ
  ok : Bool
  mass : ℕ
def decode (K flags : ℕ) (s : Replay) : Replay × Row :=
    let (v,ranks) := nextToken false s.ranks
    let rank := offsetBy (s.rank+1) v
    let p := pivot K rank (flags%2)
    let low := 3*p < K
    let (w,coords) := nextToken false (if low then s.low else s.high)
    let mid := (K-p)/2
    let prev := (if low then s.prevLow else s.prevHigh).getD mid
    let mode := (flags/(if low then 6 else 2))%3
    let t := offsetBy (if mode=0 then mid else prev+(mode-1)) w
    let u := K-p-t
    let avail := fun i j k : ℕ =>
      ((s.residual >>> (192*i)) &&& (base-1)) /
        (1+(if i=j then 1 else 0)+(if i=k then 1 else 0))
    let cap := min (avail p t u) (min (avail t p u) (avail u p t))
    let (z,amounts) := nextToken true s.amounts
    let m := if z=0 then cap else if z%2=1 then z/2 else cap+1-z/2
    ⟨⟨rank,ranks,(if low then s.high else coords),(if low then coords else s.low),
      amounts,(if low then s.prevHigh else some t),(if low then some t else s.prevLow),
      s.residual,s.ok,s.mass⟩,⟨p,t,u,m⟩⟩
def spent (r : Row) : ℕ :=
  (r.m <<< (192*r.a))+(r.m <<< (192*r.b))+(r.m <<< (192*r.c))
def total (r : Row) : ℕ := r.a+r.b+r.c
def step (K flags : ℕ) (s : Replay) : Replay × Row :=
  let p := decode K flags s
  let r := p.2
  let t := p.1
  ⟨⟨t.rank,t.ranks,t.high,t.low,t.amounts,t.prevHigh,t.prevLow,
    s.residual - spent r,s.ok && decide (total r=K ∧ spent r ≤ s.residual),s.mass+r.m⟩,r⟩
def run (K flags : ℕ) : ℕ → Replay → Replay
  | 0,s => s
  | k+1,s => run K flags k (step K flags s).1
def records (K flags : ℕ) : ℕ → Replay → List Row
  | 0,_ => []
  | k+1,s => (step K flags s).2 :: records K flags k (step K flags s).1
private theorem shift_eq (m k : ℕ) : m <<< (192*k) = m*base^k := by
  rw [Nat.shiftLeft_eq, pow_mul]
  have h : (2 : ℕ)^192=base := by decide
  rw [h]
private theorem spent_eval (r : Row) (rows : List Row) :
    (rowPoly (r::rows)).eval base = spent r+(rowPoly rows).eval base := by
  simp only [rowPoly, Polynomial.eval_add, Polynomial.eval_monomial, spent, shift_eq]
private theorem step_ok (K flags : ℕ) (s : Replay)
    (good : (step K flags s).1.ok=true) :
    s.ok=true ∧ total (step K flags s).2=K ∧
    (step K flags s).1.mass = s.mass+(step K flags s).2.m ∧
    (step K flags s).1.residual+spent (step K flags s).2=s.residual := by
  let r := (decode K flags s).2
  change (s.ok && decide (total r=K ∧ spent r ≤ s.residual)) = true at good
  obtain ⟨hs,hall⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨hr, hsp⟩ := of_decide_eq_true hall
  exact ⟨hs,hr,rfl,Nat.sub_add_cancel hsp⟩
theorem run_certificate (K flags count : ℕ) (s : Replay)
    (good : (run K flags count s).ok=true) :
    s.ok=true ∧ (∀ r ∈ records K flags count s, total r=K) ∧
    (run K flags count s).mass=s.mass+((records K flags count s).map Row.m).sum ∧
    (run K flags count s).residual+(rowPoly (records K flags count s)).eval base=s.residual := by
  induction count generalizing s with
  | zero => simpa [run, records, rowPoly] using good
  | succ count ih =>
    let d := step K flags s
    have g : (run K flags count d.1).ok = true := good
    obtain ⟨hd,hrows,hm,hv⟩ := ih d.1 g
    obtain ⟨hs,hr,hms,hvs⟩ := step_ok K flags s hd
    refine ⟨hs,?_,?_,?_⟩
    · intro r h
      change r∈d.2::records K flags count d.1 at h
      rcases List.mem_cons.mp h with rfl|h
      · exact hr
      · exact hrows r h
    · change (run K flags count d.1).mass=s.mass+
        ((d.2::records K flags count d.1).map Row.m).sum
      rw [hm,hms]
      simp [Nat.add_assoc]
      rfl
    · change (run K flags count d.1).residual+
        (rowPoly (d.2::records K flags count d.1)).eval base = s.residual
      rw [spent_eval]
      calc
        _ = ((run K flags count d.1).residual+
          (rowPoly (records K flags count d.1)).eval base)+spent d.2 := by
            omega
        _ = _ := by rw [hv]; exact hvs
structure Config where
  count : ℕ
  flags : ℕ
  seed : Replay
def config (n : ℕ) : Config :=
  let p := (payload[n-2]?).getD (0,0,0,0,0,0)
  ⟨p.1,p.2.1,⟨0,header p.2.2.1,header p.2.2.2.1,header p.2.2.2.2.1,
    header p.2.2.2.2.2,none,none,at0 (packedRow (powers base n) n) n,true,0⟩⟩
def checkedWith (n : ℕ) (c : Config) : Bool :=
  let z := run (n.choose 2) c.flags c.count c.seed
  z.ok && (decide (z.residual=0) &&
    decide (1<base ∧ 3*z.mass<base ∧ at0 (packedRow (powers 1 n) n) n<base))
def checked (n : ℕ) : Bool := checkedWith n (config n)
theorem sound (n : ℕ) (h : checked n = true) :
    ∃ P : Finpartition (Finset.univ : Finset (OMA.S_mo_155531.Matching n)),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ M ∈ O, OMA.S_mo_155531.al M = n.choose 2 := by
  let c := config n
  let z := run (n.choose 2) c.flags c.count c.seed
  let rs := records (n.choose 2) c.flags c.count c.seed
  change (z.ok && (decide (z.residual=0) &&
    decide (1<base ∧ 3*z.mass<base ∧ at0 (packedRow (powers 1 n) n) n<base))) = true at h
  obtain ⟨hgood,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hz,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb,hm,hcount⟩ := of_decide_eq_true h
  obtain ⟨_,hr,hMass,hq⟩ := run_certificate (n.choose 2) c.flags c.count c.seed hgood
  change z.residual+(rowPoly rs).eval base = at0 (packedRow (powers base n) n) n at hq
  rw [of_decide_eq_true hz,Nat.zero_add,packedRow_eval base _ n (powers_get base n) n le_rfl] at hq
  change z.mass=0+(rs.map Row.m).sum at hMass
  rw [hMass,Nat.zero_add,←rowPoly_eval_one] at hm
  rw [packedRow_eval 1 _ n (powers_get 1 n) n le_rfl] at hcount
  have hEq := packed_poly_injective base hb _ _ hm hcount hq
  apply OMA.S_mo_155531.private_sparse_bridge n
    (fun i : Fin rs.length => rs[i].m) (fun i => rs[i].slot)
  · intro i
    exact hr rs[i] (List.getElem_mem i.isLt)
  · intro k
    rw [← rowFrequency_eq_sum rs k, OMA.S_mo_155531.matching_histogram, ←fwd_count,
      ← forwardPoly_coeff (n+n) n n k rfl, ←hEq, rowPoly_coeff]
end Greedy
end MO155531Finite
end OMA155531Flat_0003

section OMA155531Flat_0004
namespace MO155531Finite.Greedy
def withResidual (c : Config) (w : ℕ) : Config :=
  let s := c.seed
  ⟨c.count,c.flags,⟨s.rank,s.ranks,s.high,s.low,s.amounts,s.prevHigh,s.prevLow,w,s.ok,s.mass⟩⟩
theorem withResidual_same (c : Config) : withResidual c c.seed.residual = c := by
  rcases c with ⟨count,flags,seed⟩
  cases seed
  rfl
theorem checked_of_seed (n w : ℕ) (hw : (config n).seed.residual = w)
    (h : checkedWith n (withResidual (config n) w) = true) : checked n = true := by
  rw [← hw, withResidual_same] at h
  exact h
end MO155531Finite.Greedy
namespace MO155531Finite
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked2 (n : ℕ) (ha : 2 ≤ n) (hb : n ≤ 10) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked11 (n : ℕ) (ha : 11 ≤ n) (hb : n ≤ 16) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked17 (n : ℕ) (ha : 17 ≤ n) (hb : n ≤ 21) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked22 (n : ℕ) (ha : 22 ≤ n) (hb : n ≤ 25) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked26 (n : ℕ) (ha : 26 ≤ n) (hb : n ≤ 28) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked29 (n : ℕ) (ha : 29 ≤ n) (hb : n ≤ 31) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked32 (n : ℕ) (ha : 32 ≤ n) (hb : n ≤ 33) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked34 (n : ℕ) (ha : 34 ≤ n) (hb : n ≤ 35) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked36 (n : ℕ) (ha : 36 ≤ n) (hb : n ≤ 37) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked38 (n : ℕ) (ha : 38 ≤ n) (hb : n ≤ 38) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked39 (n : ℕ) (ha : 39 ≤ n) (hb : n ≤ 39) : Greedy.checked n = true := by
  interval_cases n <;> (
    apply Greedy.checked_of_seed
    · conv => lhs; cbv
    · decide +kernel)
theorem exact_finite_2_to_39 (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 39) :
    ∃ P : Finpartition (Finset.univ : Finset (OMA.S_mo_155531.Matching n)),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ M ∈ O, OMA.S_mo_155531.al M = n.choose 2 := by
  apply Greedy.sound
  by_cases h2 : n ≤ 10
  · exact checked2 n (by omega) h2
  by_cases h11 : n ≤ 16
  · exact checked11 n (by omega) h11
  by_cases h17 : n ≤ 21
  · exact checked17 n (by omega) h17
  by_cases h22 : n ≤ 25
  · exact checked22 n (by omega) h22
  by_cases h26 : n ≤ 28
  · exact checked26 n (by omega) h26
  by_cases h29 : n ≤ 31
  · exact checked29 n (by omega) h29
  by_cases h32 : n ≤ 33
  · exact checked32 n (by omega) h32
  by_cases h34 : n ≤ 35
  · exact checked34 n (by omega) h34
  by_cases h36 : n ≤ 37
  · exact checked36 n (by omega) h36
  by_cases h38 : n ≤ 38
  · exact checked38 n (by omega) h38
  exact checked39 n (by omega) hN
end MO155531Finite
end OMA155531Flat_0004

section OMA155531Flat_0005
namespace MO155531.Pebody
open Finset
variable {J : Type*} [Fintype J] [DecidableEq J]
def active (w : J → ℚ) := univ.filter (fun i => 0 < w i)
def constraintVec (v : J → Fin 4 → ℚ) (w : J → ℚ) : Fin 4 → ℚ :=
  ∑ i, w i • v i
private theorem null_direction (v : J → Fin 4 → ℚ) (w : J → ℚ)
    (hfirst : ∀ i, v i 0 = 1) (hlarge : 4 < (active w).card) :
    ∃ d : J → ℚ, constraintVec v d = 0 ∧
      (∀ i, i ∉ active w → d i = 0) ∧ (∃ i, 0 < d i) ∧ (∃ i, d i < 0) := by
  classical
  let s := active w
  have hdep : ¬LinearIndepOn ℚ v s := by
    intro h
    have hdim := h.fintype_card_le_finrank
    simp [Module.finrank_fintype_fun_eq_card, s] at hdim
    omega
  obtain ⟨g,hg,i,hi,hgi⟩ := not_linearIndepOn_finset_iff.mp hdep
  let d : J → ℚ := fun j => if j ∈ s then g j else 0
  have hd : constraintVec v d = 0 := by
    unfold constraintVec
    simpa [d, ite_smul, Finset.sum_ite_mem] using hg
  have hsum : ∑ j, d j = 0 := by
    have h := congrFun hd 0
    simpa [constraintVec, Finset.sum_apply, Pi.smul_apply, hfirst] using h
  have hne : d i ≠ 0 := by simpa [d,hi] using hgi
  refine ⟨d, hd, fun j hj => if_neg hj, ?_, ?_⟩
  · by_contra! H
    have neg := Finset.sum_neg' (s := univ) (fun j _ => H j)
      ⟨i, mem_univ i, lt_of_le_of_ne (H i) hne⟩
    linarith
  · by_contra! H
    have pos := Finset.sum_pos' (s := univ) (fun j _ => H j)
      ⟨i, mem_univ i, lt_of_le_of_ne (H i) hne.symm⟩
    linarith
private theorem pivot_one (w d : J → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, i ∉ active w → d i = 0) (hp : ∃ i, 0 < d i) :
    ∃ t : ℚ, 0 < t ∧ (∀ i, 0 ≤ w i - t*d i) ∧
      (active (fun i => w i-t*d i)).card < (active w).card := by
  classical
  let P := univ.filter (fun i => 0 < d i)
  obtain ⟨j,hj⟩ := hp
  obtain ⟨i, hi, hmin⟩ := P.exists_min_image (fun j => w j / d j)
    ⟨j, by simpa [P] using hj⟩
  have hdi : 0 < d i := by simpa [P] using hi
  have hiw : i ∈ active w := by
    by_contra h
    exact (ne_of_gt hdi) (hz i h)
  have hwi : 0 < w i := by simpa [active] using hiw
  let t := w i/d i
  have ht : 0 < t := div_pos hwi hdi
  refine ⟨t,ht,?_,?_⟩
  · intro k
    by_cases hk : 0 < d k
    · have h := hmin k (by simpa [P] using hk)
      exact sub_nonneg.mpr ((le_div_iff₀ hk).mp h)
    · have hn := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hk)
      linarith [hw k]
  · apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (show active (fun i => _) ⊆ active w from ?_)).2
    · refine ⟨i, hiw, ?_⟩
      simp [active, t, div_mul_cancel₀ _ hdi.ne']
    · intro k hk
      by_contra h
      have hk' : 0 < w k-t*d k := by simpa [active] using hk
      rw [hz k h] at hk'
      simp [show ¬0 < w k from fun hh => h (by simpa [active] using hh)] at hk'
omit [DecidableEq J] in
private theorem constraint_pivot (v : J → Fin 4 → ℚ) (w d : J → ℚ) (t : ℚ)
    (hd : constraintVec v d = 0) :
    constraintVec v (fun i => w i - t*d i) = constraintVec v w := by
  simp only [constraintVec, sub_smul, mul_smul, sum_sub_distrib, ← Finset.smul_sum] at *
  rw [hd, smul_zero, sub_zero]
theorem four_constraint_reduction (v : J → Fin 4 → ℚ) (q : Fin 4 → ℚ)
    (hfirst : ∀ i, v i 0 = 1) (Good : (J → ℚ) → Prop)
    (hmix : ∀ u v', Good u → Good v' → ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
      Good (fun i => t*u i+(1-t)*v' i))
    (hsparse : ∀ w, (∀ i, 0 ≤ w i) → constraintVec v w = q →
      (active w).card ≤ 4 → Good w)
    (w : J → ℚ) (hw : ∀ i, 0 ≤ w i) (heq : constraintVec v w = q) : Good w := by
  classical
  suffices H : ∀ n, ∀ x : J → ℚ, (active x).card = n → (∀ i, 0 ≤ x i) →
      constraintVec v x = q → Good x by exact H _ w rfl hw heq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hcard hx hxq
    by_cases hsmall : (active x).card ≤ 4
    · exact hsparse _ hx hxq hsmall
    obtain ⟨d, hd, hz, hp, hn⟩ := null_direction v x hfirst (by omega)
    obtain ⟨t, ht, hA, hAc⟩ := pivot_one x d hx hz hp
    let e : J → ℚ := fun i => -d i
    have he : constraintVec v e = 0 := by
      simpa [constraintVec, e, Finset.sum_neg_distrib] using congrArg Neg.neg hd
    obtain ⟨s, hs, hB, hBc⟩ := pivot_one x e hx
      (fun i hi => by simp [e,hz i hi]) (by obtain ⟨i,hi⟩ := hn; exact ⟨i,neg_pos.mpr hi⟩)
    have A := ih _ (by omega : (active (fun i => x i-t*d i)).card < n) _ rfl hA
      ((constraint_pivot v x d t hd).trans hxq)
    have B := ih _ (by omega : (active (fun i => x i-s*e i)).card < n) _ rfl hB
      ((constraint_pivot v x e s he).trans hxq)
    have hst : 0 < s+t := by linarith
    have mix := hmix _ _ A B (s/(s+t)) (div_nonneg hs.le hst.le)
      ((div_le_one hst).mpr (by linarith))
    convert mix using 1
    funext i
    dsimp [e]
    field_simp [hst.ne']
    ring
end MO155531.Pebody
end OMA155531Flat_0005

section OMA155531Flat_0006
namespace MO155531.Pebody
open Finset
abbrev Row := ℕ → ℚ
def mass (n : ℕ) (p : Row) := ∑ i ∈ range n, p i
def moment (n : ℕ) (p : Row) := ∑ i ∈ range n, (i : ℚ) * p i
def overlap (n : ℕ) (b c : Row) := ∑ i ∈ range n, min (b i) (c (n-1-i))
private def capped (n : ℕ) (p : Row) (i : ℕ) := ∑ j ∈ range n, p (max i j)
private theorem capped_bounds (n : ℕ) (p : Row) (hp : Antitone p) (i : ℕ) :
    capped n p i ≤ mass n p ∧ capped n p i ≤ (n : ℚ)*p i := by
  constructor
  · exact sum_le_sum fun j _ => hp (le_max_right i j)
  · simpa [capped] using (sum_le_sum (s:=range n) fun j _ => hp (le_max_left i j))
private theorem capped_sum (n : ℕ) (p : Row) :
    (∑ i ∈ range n, capped n p i) = mass n p + 2*moment n p := by
  induction n with
  | zero => simp [mass,moment]
  | succ n ih =>
    have extend (i) (hi : i ≤ n) : capped (n+1) p i = capped n p i+p n := by
      simp [capped,sum_range_succ,max_eq_right hi]
    have last : capped n p n = (n : ℚ)*p n := by
      unfold capped
      calc
        _ = ∑ j ∈ range n, p n := sum_congr rfl fun j hj => by rw [max_eq_left (mem_range.mp hj).le]
        _ = _ := by simp
    rw [sum_range_succ,extend n le_rfl,last]
    rw [sum_congr rfl (fun i hi => extend i (mem_range.mp hi).le),sum_add_distrib,ih]
    simp [mass,moment,sum_range_succ]; ring
theorem endpoint_capacity (M : ℕ) (a b c : Row)
    (ha : Antitone a) (hb : Antitone b) (hc : Antitone c)
    (ma : mass (M+1) a = 1) (mb : mass (M+1) b = 1) (mc : mass (M+1) c = 1)
    (hmean : moment (M+1) a + moment (M+1) b + moment (M+1) c = M) :
    a 0 ≤ overlap (M+1) b c := by
  let n := M+1
  have row (i) : capped n b i+capped n c (M-i)-1 ≤ (n : ℚ)*min (b i) (c (M-i)) := by
    obtain ⟨u,v⟩ := capped_bounds n b hb i
    obtain ⟨x,y⟩ := capped_bounds n c hc (M-i)
    rw [mb] at u; rw [mc] at x
    rcases le_total (b i) (c (M-i)) with H|H
    · rw [min_eq_left H]; linarith
    · rw [min_eq_right H]; linarith
  have ov := sum_le_sum (s:=range n) (fun i _ => row i)
  have ref := sum_range_reflect (capped n c) n
  change (∑ i ∈ range n, capped n c (M-i)) = _ at ref
  simp only [sum_sub_distrib,sum_add_distrib,ref,capped_sum,← mul_sum] at ov
  have slack (i) : 0 ≤ (n : ℚ)*a i-capped n a i :=
    sub_nonneg.mpr (capped_bounds n a ha i).2
  have S := single_le_sum (s:=range n) (fun i _ => slack i)
    (show 0 ∈ range n by simp [n])
  have base : capped n a 0 = mass n a := by simp [capped,mass]
  rw [base,sum_sub_distrib,← mul_sum,capped_sum] at S
  change a 0 ≤ overlap n b c
  change _ ≤ (n : ℚ)*overlap n b c at ov
  have sa : (∑ i ∈ range (M+1), a i)=1 := ma
  simp [n,ma,mb,mc,sa] at S ov
  exact le_of_mul_le_mul_left (by linarith only [S,ov,hmean] :
    ((M : ℚ)+1)*a 0 ≤ ((M : ℚ)+1)*overlap (M+1) b c) (by positivity)
def uniformRow (h k : ℕ) : ℚ := if k ≤ h then ((h : ℚ)+1)⁻¹ else 0
def intervalWeight (p : Row) (h : ℕ) : ℚ := ((h : ℚ)+1)*(p h-p (h+1))
private theorem mixPartial (n k : ℕ) (p : Row) :
    (∑ h ∈ range n, intervalWeight p h * uniformRow h k) =
      if k < n then p k-p n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : k < n
    · simp [uniformRow, intervalWeight, h, h.le, show k < n+1 by omega]
      field_simp
      ring
    · by_cases eq : k = n
      · subst k
        simp [uniformRow, intervalWeight]
        field_simp
      · simp [uniformRow, h, show ¬k ≤ n by omega, show ¬k < n+1 by omega]
theorem mixture_row (M : ℕ) (p : Row) (hs : ∀ k, M < k → p k = 0) (k : ℕ) :
    (∑ h ∈ range (M+1), intervalWeight p h * uniformRow h k) = p k := by
  rw [mixPartial]
  split_ifs with h
  · simp [hs (M+1) (by omega)]
  · exact (hs k (by omega)).symm
theorem mixture_nonnegative (p : Row) (hp : Antitone p) (h : ℕ) :
    0 ≤ intervalWeight p h := by
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (hp (by omega)))
private theorem residual_decreasing {u v x y t : ℚ}
    (hu : v ≤ u) (hx : x ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    v-t*min v y ≤ u-t*min u x := by
  have bound : min u x - min v y ≤ u-v := by
    simp only [min_def]; split_ifs <;> linarith
  nlinarith only [mul_le_mul_of_nonneg_left bound ht0,
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht1)]
theorem overlap_peel (M : ℕ) (b c : Row)
    (hb : Antitone b) (hc : Antitone c)
    (hb0 : ∀ k, 0 ≤ b k) (hc0 : ∀ k, 0 ≤ c k)
    (z : ℚ) (hz : 0 ≤ z) (hcap : z ≤ overlap (M+1) b c) :
    ∃ g : Row, mass (M+1) g = z ∧
      (∀ i ≤ M, 0 ≤ g i ∧ g i ≤ b i ∧ g i ≤ c (M-i)) ∧
      (∀ i j, i ≤ j → j ≤ M → b j-g j ≤ b i-g i) ∧
      (∀ i j, i ≤ j → j ≤ M → c j-g (M-j) ≤ c i-g (M-i)) := by
  let t := if overlap (M+1) b c = 0 then 0 else z / overlap (M+1) b c
  have h0 : 0 ≤ t := by
    dsimp [t]
    split_ifs <;> first | positivity | exact div_nonneg hz (hz.trans hcap)
  have h1 : t ≤ 1 := by
    dsimp [t]
    split_ifs with h
    · norm_num
    · exact (div_le_one (lt_of_le_of_ne (hz.trans hcap) (Ne.symm h))).2 hcap
  let g : Row := fun i => t*min (b i) (c (M-i))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · change (∑ i ∈ range (M+1), t*min (b i) (c (M-i))) = z
    rw [← Finset.mul_sum]
    change t*overlap (M+1) b c = z
    dsimp only [t]
    split_ifs with h
    · linarith
    · field_simp
  · intro i hi
    have h := le_min (hb0 i) (hc0 (M-i))
    have u := mul_le_of_le_one_left h h1
    exact ⟨mul_nonneg h0 h, u.trans (min_le_left ..), u.trans (min_le_right ..)⟩
  · intro i j hij _
    exact residual_decreasing (hb hij) (hc (by omega)) h0 h1
  · intro i j hij hj
    dsimp [g]
    rw [show M-(M-j)=j by omega, show M-(M-i)=i by omega,
      min_comm (b (M-j)), min_comm (b (M-i))]
    exact residual_decreasing (hc hij) (hb (by omega)) h0 h1
end MO155531.Pebody
end OMA155531Flat_0006

section OMA155531Flat_0007
namespace MO155531.Pebody
open Finset
def atom (j : ℕ) : Row := fun k => if k=j then 1 else 0
inductive Coupled (M : ℕ) : Row → Row → Row → Prop where
  | zero : Coupled M 0 0 0
  | single (i j k : ℕ) (h : i+j+k=M) : Coupled M (atom i) (atom j) (atom k)
  | add {a b c d e f} : Coupled M a b c → Coupled M d e f → Coupled M (a+d) (b+e) (c+f)
  | scale {a b c} (t : ℚ) (ht : 0 ≤ t) :
      Coupled M a b c → Coupled M (t • a) (t • b) (t • c)
theorem Coupled.swap12 {M a b c} (h : Coupled M a b c) : Coupled M b a c := by
  induction h with
  | zero => exact .zero
  | single i j k h => exact .single _ _ _ (by omega)
  | add _ _ ih jh => exact .add ih jh
  | scale t ht _ ih => exact .scale t ht ih
theorem Coupled.swap23 {M a b c} (h : Coupled M a b c) : Coupled M a c b := by
  induction h with
  | zero => exact .zero
  | single i j k h => exact .single _ _ _ (by omega)
  | add _ _ ih jh => exact .add ih jh
  | scale t ht _ ih => exact .scale t ht ih
def shift (d : ℕ) (p : Row) : Row := fun i => if d ≤ i then p (i-d) else 0
@[simp] theorem shift_zero_arg (d : ℕ) : shift d 0 = 0 := by ext i; simp [shift]
@[simp] theorem shift_zero (p : Row) : shift 0 p = p := by ext i; simp [shift]
theorem shift_atom (d j : ℕ) : shift d (atom j) = atom (d+j) := by
  ext i
  simp only [shift,atom]
  split_ifs <;> first | rfl | omega
theorem shift_add (d : ℕ) (a b : Row) : shift d (a+b) = shift d a + shift d b := by
  ext i
  simp only [shift,Pi.add_apply]
  split_ifs <;> simp
theorem shift_scale (d : ℕ) (a : Row) (t : ℚ) : shift d (t • a) = t • shift d a := by
  ext i
  simp only [shift,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp
theorem Coupled.shift3 {M a b c} (h : Coupled M a b c) (i j k : ℕ) :
    Coupled (M+i+j+k) (shift i a) (shift j b) (shift k c) := by
  induction h with
  | zero => simpa using (Coupled.zero : Coupled (M+i+j+k) 0 0 0)
  | single x y z h => simp only [shift_atom]; exact .single _ _ _ (by omega)
  | add _ _ ih jh => simpa only [shift_add] using ih.add jh
  | scale t ht _ ih => simpa only [shift_scale] using ih.scale t ht
theorem Coupled.finsum {J : Type*} {M} (S : Finset J) (a b c : J → Row)
    (h : ∀ i ∈ S, Coupled M (a i) (b i) (c i)) :
    Coupled M (∑ i ∈ S, a i) (∑ i ∈ S, b i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Coupled.zero : Coupled M 0 0 0)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
def trunc (M : ℕ) (p : Row) : Row := fun k => if k ≤ M then p k else 0
theorem antidiagonal (M : ℕ) (g : Row) (hg : ∀ k ≤ M, 0 ≤ g k) :
    Coupled M (mass (M+1) g • atom 0) (trunc M g) (trunc M (fun j => g (M-j))) := by
  have h := Coupled.finsum (range (M+1)) (fun j => g j • atom 0)
    (fun j => g j • atom j) (fun j => g j • atom (M-j)) (fun j hj =>
      (Coupled.single (M:=M) 0 j (M-j) (by have := mem_range.mp hj; omega)).scale (g j)
        (hg j (by have := mem_range.mp hj; omega)))
  convert h using 1
  · simp [mass, Finset.sum_smul]
  · ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom,trunc,mul_ite,mul_one,mul_zero]
    simp [Finset.sum_ite_eq, mem_range]
  · ext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom,trunc,mul_ite,mul_one,mul_zero]
    by_cases hi : i ≤ M
    · rw [if_pos hi, Finset.sum_eq_single_of_mem (M-i) (by simp)]
      · simp [show M-(M-i)=i by omega]
      · intro b hb hbi
        have := mem_range.mp hb
        simp [show i ≠ M-b by omega]
    · rw [if_neg hi, Finset.sum_eq_zero]
      intro b _; simp [show i ≠ M-b by omega]
@[simp] theorem uniform_zero : uniformRow 0 = atom 0 := by
  ext i; simp [uniformRow,atom]
theorem marker_zero (s : ℕ) : Coupled s (uniformRow 0) (uniformRow s) (uniformRow s) := by
  have h := antidiagonal s (uniformRow s) (fun _ _ => by simp [uniformRow]; split_ifs <;> positivity)
  have m : mass (s+1) (uniformRow s) = 1 := by
    unfold mass
    calc
      _ = ∑ j ∈ range (s+1), ((s : ℚ)+1)⁻¹ := by
        apply Finset.sum_congr rfl; intro j hj; simp [uniformRow,show j ≤ s by have := mem_range.mp hj; omega]
      _ = 1 := by simp; field_simp
  rw [m,one_smul] at h
  convert h using 1
  · exact uniform_zero
  · ext i; by_cases hi : i ≤ s <;> simp [trunc,uniformRow,hi]
  · ext i; by_cases hi : i ≤ s <;> simp [trunc,uniformRow,hi]
theorem interval_branches (i j h : ℕ)
    (A : Coupled (i+j) (uniformRow i) (uniformRow j) (uniformRow (i+j)))
    (B : Coupled (i+h) (uniformRow i) (uniformRow h) (uniformRow (i+h))) :
    Coupled (i+j+h+1) (uniformRow i) (uniformRow (i+j+h+1))
      (((i : ℚ)/(i+h+1 : ℕ)) • uniformRow j +
       (1-(i : ℚ)/(i+h+1 : ℕ)) • uniformRow (i+j+h+1)) := by
  let M := i+j+h+1
  let p : ℚ := ((i+j+1 : ℕ) : ℚ)/((M : ℚ)+1)
  let q : ℚ := ((h+1 : ℕ) : ℚ)/((M : ℚ)+1)
  have hA := (A.swap23.shift3 0 (h+1) 0).scale p (by dsimp [p]; positivity)
  have hB := (B.shift3 0 0 (j+1)).scale q (by dsimp [q]; positivity)
  simp only [shift_zero, Nat.add_zero] at hA hB
  rw [show i+j+(h+1)=M by dsimp [M]; omega] at hA
  rw [show i+h+(j+1)=M by dsimp [M]; omega] at hB
  have hpq : p+q=1 := by dsimp [p,q,M]; push_cast <;> field_simp <;> ring
  have AB := hA.add hB
  change Coupled M _ _ _
  convert AB using 1
  · rw [← add_smul,hpq,one_smul]
  all_goals
    ext k
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,uniformRow,shift,p,q,M]
    push_cast
    split_ifs <;> first | omega | (field_simp <;> ring)
end MO155531.Pebody
end OMA155531Flat_0007

section OMA155531Flat_0008
namespace MO155531.Pebody
open Finset
structure IsRow (M : ℕ) (p : Row) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  decr : Antitone p
  outside : ∀ i, M < i → p i = 0
structure Balanced (M : ℕ) (a b c : Row) : Prop where
  ra : IsRow M a
  rb : IsRow M b
  rc : IsRow M c
  ab : mass (M+1) a = mass (M+1) b
  ac : mass (M+1) a = mass (M+1) c
  mean : moment (M+1) a + moment (M+1) b + moment (M+1) c = M*mass (M+1) a
theorem Balanced.swap12 {M a b c} (h : Balanced M a b c) : Balanced M b a c :=
  ⟨h.rb,h.ra,h.rc,h.ab.symm,h.ab.symm.trans h.ac,by rw [← h.ab,← h.mean]; ring⟩
theorem Balanced.swap23 {M a b c} (h : Balanced M a b c) : Balanced M a c b :=
  ⟨h.ra,h.rc,h.rb,h.ac,h.ab,by rw [← h.mean]; ring⟩
theorem IsRow.scale {M p} (h : IsRow M p) (t : ℚ) (ht : 0 ≤ t) : IsRow M (t • p) :=
  ⟨fun i => mul_nonneg ht (h.nonneg i),fun _ _ hij => mul_le_mul_of_nonneg_left (h.decr hij) ht,
   fun i hi => by simp [Pi.smul_apply,h.outside i hi]⟩
theorem mass_scale (n : ℕ) (t : ℚ) (p : Row) : mass n (t • p) = t*mass n p := by
  simp [mass,Finset.mul_sum]
theorem moment_scale (n : ℕ) (t : ℚ) (p : Row) : moment n (t • p) = t*moment n p := by
  simp [moment, Finset.mul_sum, mul_left_comm]
theorem mass_add (n : ℕ) (p q : Row) : mass n (p+q) = mass n p+mass n q := by
  simp [mass,Finset.sum_add_distrib]
theorem moment_add (n : ℕ) (p q : Row) : moment n (p+q) = moment n p+moment n q := by
  simp [moment,mul_add,Finset.sum_add_distrib]
theorem Balanced.scale {M a b c} (h : Balanced M a b c) (t : ℚ) (ht : 0 ≤ t) :
    Balanced M (t • a) (t • b) (t • c) := by
  refine ⟨h.ra.scale t ht,h.rb.scale t ht,h.rc.scale t ht,?_,?_,?_⟩
  · simp only [mass_scale,h.ab]
  · simp only [mass_scale,h.ac]
  · simp only [moment_scale,mass_scale]
    linarith only [congrArg (fun z : ℚ => t*z) h.mean]
theorem IsRow.zero_of_mass {M p} (h : IsRow M p) (h0 : mass (M+1) p = 0) : p = 0 := by
  ext i
  by_cases hi : i ≤ M
  · have H := Finset.single_le_sum (s:=range (M+1)) (f:=p) (fun k _ => h.nonneg k)
      (show i ∈ range (M+1) by simpa using hi)
    exact le_antisymm (H.trans h0.le) (h.nonneg i)
  · exact h.outside i (by omega)
theorem normalize_to_balanced (M : ℕ)
    (H : ∀ a b c, Balanced M a b c → mass (M+1) a = 1 → Coupled M a b c)
    (a b c : Row) (h : Balanced M a b c) : Coupled M a b c := by
  let m := mass (M+1) a
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => h.ra.nonneg i
  by_cases hz : m = 0
  · rw [h.ra.zero_of_mass hz,h.rb.zero_of_mass (h.ab.symm.trans hz),
      h.rc.zero_of_mass (h.ac.symm.trans hz)]
    exact .zero
  have E := H _ _ _ (h.scale m⁻¹ (inv_nonneg.mpr hm))
    (by rw [mass_scale]; exact inv_mul_cancel₀ hz)
  simpa [smul_smul,mul_inv_cancel₀ hz] using E.scale m hm
private theorem trunc_row (m : ℕ) (f : Row) (h0 : ∀ i ≤ m, 0 ≤ f i)
    (hd : ∀ i j, i ≤ j → j ≤ m → f j ≤ f i) : IsRow m (trunc m f) := by
  refine ⟨fun i => ?_,fun i j hij => ?_,fun i hi => by simp [trunc,show ¬i ≤ m by omega]⟩
  · by_cases hi : i ≤ m <;> simp [trunc,hi] <;> grind
  · by_cases hj : j ≤ m
    · simpa [trunc,hj,hij.trans hj] using hd i j hij hj
    · by_cases hi : i ≤ m <;> simp [trunc,hj,hi] <;> grind
private theorem trim_mass {m : ℕ} {p} (h : IsRow m p) :
    mass (m+1+1) p = mass (m+1) p := by
  simp [mass,sum_range_succ,h.outside (m+1) (by omega)]
private theorem trim_moment {m : ℕ} {p} (h : IsRow m p) :
    moment (m+1+1) p = moment (m+1) p := by
  simp [moment,sum_range_succ,h.outside (m+1) (by omega)]
private theorem shift_mass (n : ℕ) (p : Row) : mass (n+1) (shift 1 p) = mass n p := by
  simp [mass,Finset.sum_range_succ',shift]
private theorem shift_moment (n : ℕ) (p : Row) :
    moment (n+1) (shift 1 p) = moment n p+mass n p := by
  simp [moment,mass,Finset.sum_range_succ',shift,add_mul,Finset.sum_add_distrib]
private theorem single_mass {m j : ℕ} (hj : j ≤ m) : mass (m+1) (atom j) = 1 := by
  simp [mass,atom, Finset.sum_ite_eq', hj]
private theorem single_moment {m j : ℕ} (hj : j ≤ m) : moment (m+1) (atom j) = j := by
  simp [moment,atom, mul_ite, Finset.sum_ite_eq', hj]
theorem Coupled.invariants {M a b c} (h : Coupled M a b c) :
    mass (M+1) a = mass (M+1) b ∧ mass (M+1) a = mass (M+1) c ∧
    moment (M+1) a + moment (M+1) b + moment (M+1) c = M*mass (M+1) a := by
  induction h with
  | zero => simp [mass,moment]
  | single i j k he =>
    rw [single_mass (show i ≤ M by omega),single_mass (show j ≤ M by omega),
      single_mass (show k ≤ M by omega),single_moment (show i ≤ M by omega),
      single_moment (show j ≤ M by omega),single_moment (show k ≤ M by omega)]
    refine ⟨rfl,rfl,?_⟩
    rw [mul_one]; exact_mod_cast he
  | add _ _ ih jh =>
    simp only [mass_add,moment_add]
    obtain ⟨a,b,c⟩ := ih; obtain ⟨d,e,f⟩ := jh
    exact ⟨by linarith,by linarith,by linarith⟩
  | scale t ht _ ih =>
    simp only [mass_scale,moment_scale]
    obtain ⟨a,b,c⟩ := ih
    exact ⟨by rw [a],by rw [b],by linarith only [congrArg (fun z : ℚ => t*z) c]⟩
private theorem split_last {m} (p d : Row) (hp : IsRow (m+1) p)
    (last : p (m+1)=0) (dlast : d (m+1)=0) :
    p = trunc (m+1) d + trunc m (p-d) := by
  ext i
  rcases lt_trichotomy i (m+1) with lo | eq | hi
  · simp [trunc,lo.le,show i ≤ m by omega]
  · subst i; simp [trunc,last,dlast]
  · simp [trunc,not_le.mpr hi,show ¬i ≤ m by omega,hp.outside i hi]
theorem endpoint_induction (m : ℕ) (a b c : Row) (h : Balanced (m+1) a b c)
    (hm : mass (m+2) a = 1) (hb : b (m+1) = 0) (hc : c (m+1) = 0)
    (IH : ∀ x y z, Balanced m x y z → Coupled m x y z) : Coupled (m+1) a b c := by
  let M := m+1
  have hcap := endpoint_capacity M a b c h.ra.decr h.rb.decr h.rc.decr hm
    (h.ab.symm.trans hm) (h.ac.symm.trans hm) (by simpa [M,hm] using h.mean)
  obtain ⟨g,hg,hle,hbdec,hcdec⟩ := overlap_peel M b c h.rb.decr h.rc.decr
    h.rb.nonneg h.rc.nonneg (a 0) (h.ra.nonneg 0) hcap
  let A : Row := fun i => a (i+1)
  let B := trunc m (fun i => b i-g i)
  let C := trunc m (fun i => c i-g (M-i))
  have hA : IsRow m A := ⟨fun i => h.ra.nonneg _,fun _ _ hi => h.ra.decr (by omega),
    fun i hi => h.ra.outside _ (by omega)⟩
  have hB : IsRow m B := trunc_row _ _ (fun i hi => sub_nonneg.mpr (hle i (by dsimp [M]; omega)).2.1)
    (fun _ _ h1 h2 => hbdec _ _ h1 (by dsimp [M]; omega))
  have cg (i : ℕ) (hi : i ≤ M) : g (M-i) ≤ c i := by
    simpa [Nat.sub_sub_self hi] using (hle (M-i) (Nat.sub_le ..)).2.2
  have hC : IsRow m C := trunc_row _ _ (fun i hi => sub_nonneg.mpr (cg i (by dsimp [M]; omega)))
    (fun _ _ h1 h2 => hcdec _ _ h1 (by dsimp [M]; omega))
  let u := mass (M+1) g • atom 0
  let v := trunc M g
  let w := trunc M (fun i => g (M-i))
  have P : Coupled M u v w := antidiagonal M g (fun i hi => (hle i hi).1)
  have ea : a = u + shift 1 A := by
    ext i; cases i with
    | zero => simp [u,hg,atom,shift]
    | succ i => simp [u,A,atom,shift]
  have eb : b = v+B := split_last b g h.rb hb (by
    change b M=0 at hb
    exact le_antisymm ((hle M le_rfl).2.1.trans hb.le) (hle M le_rfl).1)
  have ec : c = w+C := split_last c (fun i => g (M-i)) h.rc hc (by
    exact le_antisymm ((cg M le_rfl).trans hc.le) (hle (M-M) (Nat.sub_le ..)).1)
  obtain ⟨ab,ac,mean⟩ := P.invariants
  have ab' := h.ab; have ac' := h.ac; have mean' := h.mean
  rw [ea,eb,mass_add,mass_add,shift_mass,trim_mass hB] at ab'
  rw [ea,ec,mass_add,mass_add,shift_mass,trim_mass hC] at ac'
  rw [ea,eb,ec,moment_add,moment_add,moment_add,shift_moment,trim_moment hB,
    trim_moment hC,mass_add,shift_mass] at mean'
  have rest : Balanced m A B C := ⟨hA,hB,hC,by linarith,by linarith,by
    dsimp only [M] at mean ab ac
    push_cast at mean
    push_cast at mean'
    linarith⟩
  have Q := (IH _ _ _ rest).shift3 1 0 0
  simp only [Nat.add_zero,shift_zero] at Q
  rw [ea,eb,ec]
  exact P.add Q
end MO155531.Pebody
end OMA155531Flat_0008

section OMA155531Flat_0009
namespace MO155531.Pebody
open Finset
abbrev Widths (M : ℕ) := Fin (M+1) → ℚ
def blend {M : ℕ} (w : Widths M) : Row := ∑ i, w i • uniformRow i
def total {M : ℕ} (w : Widths M) := ∑ i, w i
def width {M : ℕ} (w : Widths M) := ∑ i, (i.val : ℚ)*w i
private theorem sum_indices (n : ℕ) :
    2*(∑ j ∈ range n, (j : ℚ)) = (n : ℚ)*((n : ℚ)-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; linarith
theorem uniform_isRow {M : ℕ} (j : Fin (M+1)) : IsRow M (uniformRow j) := by
  refine ⟨fun i => ?_,fun i k hik => ?_,fun i hi => ?_⟩
  · simp only [uniformRow]; split_ifs <;> positivity
  · simp only [uniformRow]; split_ifs <;> first | omega | positivity | rfl
  · simp [uniformRow,show ¬i ≤ j.val by have := j.isLt; omega]
private theorem uniform_sums {M : ℕ} (j : Fin (M+1)) :
    mass (M+1) (uniformRow j) = 1 ∧ 2*moment (M+1) (uniformRow j) = j.val := by
  have hs : range (j.val+1) ⊆ range (M+1) := range_subset_range.mpr (by have := j.isLt; omega)
  have ex (f : ℕ → ℚ) : (∑ i ∈ range (M+1), f i * uniformRow j i) =
      (∑ i ∈ range (j.val+1), f i) * ((j.val : ℚ)+1)⁻¹ := by
    rw [Finset.sum_mul]
    calc
      _ = ∑ i ∈ range (j.val+1), f i*uniformRow j i := by
        symm; apply Finset.sum_subset hs; intro k _ hk
        simp [uniformRow,show ¬k ≤ j.val by simpa using hk]
      _ = _ := Finset.sum_congr rfl fun i hi => by simp [uniformRow,show i ≤ j.val by simpa using hi]
  constructor
  · have h := ex (fun _ => 1)
    simpa [mass,mul_inv_cancel₀ (by positivity : (j.val : ℚ)+1 ≠ 0)] using h
  · unfold moment
    rw [ex,← mul_assoc,sum_indices]
    push_cast
    field_simp
    ring
theorem marker_balanced (i j : ℕ) :
    Balanced (i+j) (uniformRow i) (uniformRow j) (uniformRow (i+j)) := by
  let a : Fin (i+j+1) := ⟨i,by omega⟩
  let b : Fin (i+j+1) := ⟨j,by omega⟩
  let c := Fin.last (i+j)
  obtain ⟨am,aw⟩ := uniform_sums a
  obtain ⟨bm,bw⟩ := uniform_sums b
  obtain ⟨cm,cw⟩ := uniform_sums c
  refine ⟨uniform_isRow a,uniform_isRow b,uniform_isRow c,am.trans bm.symm,am.trans cm.symm,?_⟩
  dsimp [a,b,c] at am aw bw cw; rw [am,mul_one]; push_cast at cw ⊢; linarith
theorem blend_isRow {M} (w : Widths M) (hw : ∀ i, 0 ≤ w i) : IsRow M (blend w) := by
  refine ⟨fun i => ?_,fun i j hij => ?_,fun i hi => ?_⟩
  · simp only [blend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) ((uniform_isRow j).nonneg i))
  · simp only [blend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left ((uniform_isRow j).decr hij) (hw j))
  · simp [blend,Finset.sum_apply,fun j => (uniform_isRow j).outside i hi]
theorem blend_mass_width {M} (w : Widths M) :
    mass (M+1) (blend w) = total w ∧ 2*moment (M+1) (blend w) = width w := by
  constructor
  · unfold mass blend total
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    change w j * mass (M+1) (uniformRow j) = _
    rw [(uniform_sums j).1,mul_one]
  · unfold moment blend width
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have A := (uniform_sums j).2
    calc
      _ = w j * (2*moment (M+1) (uniformRow j)) := by
        simp only [moment,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [A]; ring
def rowWidths (M : ℕ) (p : Row) : Widths M := fun j => intervalWeight p j
theorem expand_row {M p} (h : IsRow M p) : blend (rowWidths M p) = p := by
  ext k
  simpa [blend,rowWidths,Finset.sum_apply,Finset.sum_range,Pi.smul_apply] using
    mixture_row M p h.outside k
theorem blend_last_zero {M} (w : Widths M) (h : w (Fin.last M) = 0) :
    blend w M = 0 := by
  simp only [blend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i=Fin.last M
  · simp [hi,h]
  · have hlt : i.val < M := by
      have := i.isLt
      by_contra! hd
      exact hi (Fin.ext (by simp; omega))
    simp [uniformRow,not_le.mpr hlt]
theorem active_pos {M} (w : Widths M) (ht : total w = 1) : 0 < (active w).card := by
  apply Finset.card_pos.mpr
  by_contra H
  have H' : ∀ i, w i ≤ 0 := fun i => le_of_not_gt fun hi => H ⟨i,by simpa [active] using hi⟩
  have hx := Finset.sum_nonpos (s:=univ) (fun i _ => H' i)
  unfold total at ht
  linarith
private theorem support_sums {M} (w : Widths M) (hw : ∀ i, 0 ≤ w i) :
    total w = ∑ i ∈ active w, w i ∧
    width w = ∑ i ∈ active w, (i.val : ℚ)*w i ∧
    blend w = ∑ i ∈ active w, w i • uniformRow i := by
  have zero (i) (hi : i ∉ active w) : w i=0 := by
    simp [active] at hi
    exact le_antisymm hi (hw i)
  refine ⟨?_,?_,?_⟩ <;> symm <;> apply Finset.sum_subset (Finset.subset_univ _) <;>
    intro i _ hi <;> simp [zero i hi]
theorem single_width {M} (w : Widths M) (hw : ∀ i, 0 ≤ w i)
    (ht : total w = 1) (hs : (active w).card ≤ 1) :
    ∃ i : Fin (M+1), blend w = uniformRow i ∧ width w = i.val := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (by have := active_pos w ht; omega : (active w).card=1)
  obtain ⟨a,b,c⟩ := support_sums w hw
  simp only [hi,sum_singleton] at a b c
  have h : w i=1 := a.symm.trans ht
  exact ⟨i,by simpa [h] using c,by simpa [h] using b⟩
theorem two_or_one_width {M} (w : Widths M) (hw : ∀ i, 0 ≤ w i)
    (ht : total w = 1) (hs : (active w).card ≤ 2) (hM : 0 < w (Fin.last M)) :
    (blend w = uniformRow M ∧ width w = M) ∨
    ∃ j : Fin (M+1), ∃ α : ℚ, j.val < M ∧ 0 < α ∧ α < 1 ∧
      blend w = α • uniformRow j + (1-α) • uniformRow M ∧
      width w = α*j.val+(1-α)*M := by
  let k := Fin.last M
  have hk : k ∈ active w := by simpa [active,k] using hM
  obtain ⟨a,b,c⟩ := support_sums w hw
  have q := Finset.insert_erase hk
  by_cases small : ((active w).erase k).card = 0
  · rw [Finset.card_eq_zero.mp small] at q
    simp [← q] at a b c
    have h : w k=1 := a.symm.trans ht
    exact Or.inl ⟨by simpa [h,k] using c,by simpa [h,k] using b⟩
  · have one : ((active w).erase k).card=1 := by
      have := Finset.card_erase_of_mem hk
      omega
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp one
    have mem : j ∈ (active w).erase k := by simp [hj]
    obtain ⟨ne,positive⟩ := Finset.mem_erase.mp mem
    have low : j.val < M := by
      by_contra! out
      exact ne (Fin.ext (by dsimp [k]; have := j.isLt; omega))
    rw [hj] at q
    simp [← q,Ne.symm ne] at a b c
    have wk : w k=1-w j := by linarith
    have hpos : 0 < w j := by simpa [active] using positive
    refine Or.inr ⟨j,w j,low,hpos,by change 0 < w k at hM; linarith,?_,?_⟩
    · simpa [wk,k,add_comm] using c
    · change width w = w j * (j.val : ℚ) + (1-w j)*(M : ℚ)
      rw [b,wk]; dsimp [k]; ring
end MO155531.Pebody
end OMA155531Flat_0009

section OMA155531Flat_0010
namespace MO155531.Pebody
open Finset
def PeelAt (M : ℕ) : Prop := ∀ a b c, Balanced M a b c → mass (M+1) a = 1 →
  b M = 0 → c M = 0 → Coupled M a b c
abbrev SmallerMarkers (M : ℕ) := ∀ i j, i+j < M →
  Coupled (i+j) (uniformRow i) (uniformRow j) (uniformRow (i+j))
private theorem zero_width {M} (w : Widths M) (hw : ∀ i, 0 ≤ w i)
    (ht : total w = 1) (Hz : width w=0) : blend w = uniformRow 0 := by
  let k : Fin (M+1) := 0
  have van (j : Fin (M+1)) (hj : j ≠ k) : w j = 0 := by
    have hpos : 0 < j.val := by by_contra! H; exact hj (Fin.ext (by dsimp [k]; omega))
    have hi := Finset.single_le_sum (s:=univ) (f:=fun i : Fin (M+1) => (i.val : ℚ)*w i)
      (fun i _ => mul_nonneg (by positivity) (hw i)) (mem_univ j)
    change _ ≤ width w at hi
    rw [Hz] at hi
    exact le_antisymm (nonpos_of_mul_nonpos_right hi (by exact_mod_cast hpos)) (hw j)
  unfold total at ht
  rw [Finset.sum_eq_single_of_mem k (mem_univ k) (fun j _ hj => van j hj)] at ht
  unfold blend
  rw [Finset.sum_eq_single_of_mem k (mem_univ k) (fun j _ hj => by simp [van j hj]),ht,one_smul]
  rfl
private theorem pure_full {M} (P : PeelAt M) (L : SmallerMarkers M) (i : Fin (M+1)) (w : Widths M)
    (hw : ∀ j, 0 ≤ w j) (ht : total w = 1) (hs : (active w).card ≤ 2)
    (h : Balanced M (uniformRow i) (uniformRow M) (blend w))
    (hm : mass (M+1) (uniformRow i) = 1) (he : (i.val : ℚ)+width w=M) :
    Coupled M (uniformRow i) (uniformRow M) (blend w) := by
  by_cases hEq : i.val=M
  · have w0 : width w = 0 := by rw [hEq] at he; linarith
    rw [zero_width w hw ht w0,hEq]
    exact (marker_zero M).swap12.swap23
  have hi : i.val < M := by have := i.isLt; omega
  by_cases hk : w (Fin.last M)=0
  · exact (P _ _ _ h.swap12 (h.ab.symm.trans hm) (by simp [uniformRow,not_le.mpr hi])
      (blend_last_zero w hk)).swap12
  obtain hSingle | ⟨j,α,hj,hα,Hα,hblend,hwidth⟩ := two_or_one_width w hw ht hs
    (lt_of_le_of_ne (hw _) (Ne.symm hk))
  · have i0 : i.val=0 := by
      rw [hSingle.2] at he
      exact_mod_cast (show (i.val : ℚ)=0 by linarith)
    rw [i0,hSingle.1]
    exact marker_zero M
  · have gap : (0 : ℚ) < (M : ℚ)-j.val := by exact_mod_cast (sub_pos.mpr (show (j.val : ℚ)<M by exact_mod_cast hj))
    have eq : (i.val : ℚ) = α*((M : ℚ)-j.val) := by rw [hwidth] at he; linarith
    have hlt : i.val+j.val < M := by
      exact_mod_cast (show (i.val : ℚ)+j.val < M by nlinarith [mul_pos (sub_pos.mpr Hα) gap])
    let k := M-i.val-j.val-1
    have hM : i.val+j.val+k+1=M := by dsimp [k]; omega
    have den : ((i.val+k+1 : ℕ) : ℚ) = (M : ℚ)-j.val := by
      have hu : i.val+k+1+j.val=M := by omega
      have : ((i.val+k+1 : ℕ) : ℚ) + (j.val : ℚ)=M := by exact_mod_cast hu
      linarith
    have coef : (i.val : ℚ)/((i.val+k+1 : ℕ):ℚ)=α := by rw [den]; exact (div_eq_iff gap.ne').mpr eq
    have U := interval_branches i.val j.val k (L _ _ hlt) (L _ _ (by omega))
    rw [hM,coef] at U
    rwa [hblend]
private theorem two_pure {M} (P : PeelAt M) (L : SmallerMarkers M) (i j : Fin (M+1)) (w : Widths M)
    (hw : ∀ k, 0 ≤ w k) (ht : total w = 1) (hs : (active w).card ≤ 2)
    (h : Balanced M (uniformRow i) (uniformRow j) (blend w))
    (hm : mass (M+1) (uniformRow i)=1)
    (he : (i.val : ℚ)+j.val+width w=2*M) :
    Coupled M (uniformRow i) (uniformRow j) (blend w) := by
  by_cases hj : j.val=M
  · rw [hj] at h he ⊢
    exact pure_full P L i w hw ht hs h hm (by linarith)
  by_cases hi : i.val=M
  · have h' := h.swap12
    have hb := h.ab.symm.trans hm
    rw [hi] at h' he ⊢
    exact (pure_full P L j w hw ht hs h' hb (by linarith)).swap12
  have a0 : uniformRow i M = 0 := by simp [uniformRow,show ¬M ≤ i.val by have := i.isLt; omega]
  have b0 : uniformRow j M = 0 := by simp [uniformRow,show ¬M ≤ j.val by have := j.isLt; omega]
  exact (P _ _ _ h.swap23.swap12 (h.ac.symm.trans hm) a0 b0).swap12.swap23
private theorem first_two_small {M} (P : PeelAt M) (L : SmallerMarkers M) (a b c : Widths M)
    (hc : ∀ k, 0 ≤ c k) (tc : total c=1) (sc : (active c).card ≤ 2)
    (ha : ∀ k, 0 ≤ a k) (ta : total a=1) (sa : (active a).card ≤ 1)
    (hb : ∀ k, 0 ≤ b k) (tb : total b=1) (sb : (active b).card ≤ 1)
    (h : Balanced M (blend a) (blend b) (blend c))
    (hm : mass (M+1) (blend a)=1) (he : width a+width b+width c=2*M) :
    Coupled M (blend a) (blend b) (blend c) := by
  obtain ⟨i,ai,aw⟩ := single_width a ha ta sa
  obtain ⟨j,bj,bw⟩ := single_width b hb tb sb
  rw [ai,bj] at h ⊢
  rw [ai] at hm
  rw [aw,bw] at he
  exact two_pure P L i j c hc tc sc h hm he
theorem sparse_below {M} (P : PeelAt M) (L : SmallerMarkers M) (a b c : Widths M)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (ta : total a=1) (tb : total b=1) (tc : total c=1)
    (he : width a+width b+width c=2*M)
    (hs : (active a).card+(active b).card+(active c).card ≤ 4) :
    Coupled M (blend a) (blend b) (blend c) := by
  obtain ⟨a1,a2⟩ := blend_mass_width a
  obtain ⟨b1,b2⟩ := blend_mass_width b
  obtain ⟨c1,c2⟩ := blend_mass_width c
  have ma := a1.trans ta; have mb := b1.trans tb; have mc := c1.trans tc
  have h : Balanced M (blend a) (blend b) (blend c) := ⟨blend_isRow a ha,
    blend_isRow b hb,blend_isRow c hc,ma.trans mb.symm,ma.trans mc.symm,by rw [ma,mul_one]; linarith⟩
  have pa := active_pos a ta; have pb := active_pos b tb; have pc := active_pos c tc
  by_cases sa : (active a).card ≤ 1
  · by_cases sb : (active b).card ≤ 1
    · exact first_two_small P L a b c hc tc (by omega) ha ta sa hb tb sb h ma he
    · exact (first_two_small P L a c b hb tb (by omega) ha ta sa hc tc (by omega)
        h.swap23 ma (by linarith)).swap23
  · exact (first_two_small P L b c a ha ta (by omega) hb tb (by omega) hc tc (by omega)
      h.swap12.swap23 mb (by linarith)).swap23.swap12
end MO155531.Pebody
end OMA155531Flat_0010

section OMA155531Flat_0011
namespace MO155531.Pebody
open Finset
abbrev Entry (M : ℕ) := Fin 3 × Fin (M+1)
private def slice {M} (w : Entry M → ℚ) (r : Fin 3) : Widths M := fun j => w (r,j)
private def columns (M : ℕ) (u : Entry M) : Fin 4 → ℚ :=
  ![1, if u.1=0 then 1 else 0, if u.1=1 then 1 else 0, u.2.val]
private theorem columns_eval {M} (w : Entry M → ℚ) :
    constraintVec (columns M) w =
      ![total (slice w 0)+total (slice w 1)+total (slice w 2),
        total (slice w 0), total (slice w 1),
        width (slice w 0)+width (slice w 1)+width (slice w 2)] := by
  ext i; fin_cases i <;>
    simp [constraintVec,columns,Finset.sum_apply,Fintype.sum_prod_type,
      Fin.sum_univ_three,total,width,slice,mul_comm]
private theorem count_active {M} (w : Entry M → ℚ) :
    (active w).card = (active (slice w 0)).card +
      (active (slice w 1)).card+(active (slice w 2)).card := by
  simp only [active,Finset.card_filter,Fintype.sum_prod_type,Fin.sum_univ_three,slice]
  simp only [Finset.sum_boole, Nat.cast_id]
  congr 2
private theorem blend_linear {M} (a b : Widths M) (t : ℚ) :
    blend (fun i => t*a i+(1-t)*b i) = t • blend a+(1-t) • blend b := by
  simp only [blend,Finset.smul_sum,add_smul,mul_smul,Finset.sum_add_distrib]
private theorem lift_widths {M} (P : PeelAt M) (L : SmallerMarkers M) (a b c : Widths M)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (ta : total a=1) (tb : total b=1) (tc : total c=1)
    (he : width a+width b+width c=2*M) : Coupled M (blend a) (blend b) (blend c) := by
  let w : Entry M → ℚ := fun u => (![a,b,c] : Fin 3 → Widths M) u.1 u.2
  let q : Fin 4 → ℚ := ![3,1,1,2*M]
  let G (v : Entry M → ℚ) := Coupled M (blend (slice v 0)) (blend (slice v 1)) (blend (slice v 2))
  have h0 : ∀ u, 0 ≤ w u := by
    rintro ⟨u,i⟩; fin_cases u
    · exact ha i
    · exact hb i
    · exact hc i
  have hq : constraintVec (columns M) w=q := by
    rw [columns_eval]
    change ![total a+total b+total c,total a,total b,width a+width b+width c] = _
    rw [ta,tb,tc,he]; norm_num [q]
  apply four_constraint_reduction (columns M) q (fun _ => rfl) G _ _ w h0 hq
  · intro u v hu hv t ht0 ht1
    exact (show G _ from by
      change Coupled M (blend (fun i => t*slice u 0 i+(1-t)*slice v 0 i))
        (blend (fun i => t*slice u 1 i+(1-t)*slice v 1 i))
        (blend (fun i => t*slice u 2 i+(1-t)*slice v 2 i))
      rw [blend_linear,blend_linear,blend_linear]
      exact (Coupled.scale t ht0 hu).add (Coupled.scale (1-t) (sub_nonneg.mpr ht1) hv))
  · intro v hn hV hcount
    rw [columns_eval] at hV
    have hmass := congrFun hV 0
    have ha' := congrFun hV 1
    have hb' := congrFun hV 2
    have hwidth := congrFun hV 3
    change total (slice v 0)+total (slice v 1)+total (slice v 2)=3 at hmass
    change total (slice v 0)=1 at ha'
    change total (slice v 1)=1 at hb'
    change width (slice v 0)+width (slice v 1)+width (slice v 2)=2*M at hwidth
    rw [count_active] at hcount
    exact sparse_below P L _ _ _ (fun i => hn (0,i)) (fun i => hn (1,i)) (fun i => hn (2,i))
      ha' hb' (by linarith) hwidth hcount
private theorem normalized_step {M} (P : PeelAt M) (L : SmallerMarkers M) (a b c : Row)
    (h : Balanced M a b c) (hm : mass (M+1) a = 1) : Coupled M a b c := by
  have D (p : Row) (hp : IsRow M p) : total (rowWidths M p)=mass (M+1) p ∧
      width (rowWidths M p)=2*moment (M+1) p := by
    obtain ⟨u,v⟩ := blend_mass_width (rowWidths M p)
    rw [expand_row hp] at u v
    exact ⟨u.symm,v.symm⟩
  have da := D a h.ra; have db := D b h.rb; have dc := D c h.rc
  have U := lift_widths P L (rowWidths M a) (rowWidths M b) (rowWidths M c)
    (fun i => mixture_nonnegative _ h.ra.decr i)
    (fun i => mixture_nonnegative _ h.rb.decr i)
    (fun i => mixture_nonnegative _ h.rc.decr i)
    (da.1.trans hm) (db.1.trans (h.ab.symm.trans hm)) (dc.1.trans (h.ac.symm.trans hm))
    (by rw [da.2,db.2,dc.2]; have E := h.mean; rw [hm,mul_one] at E; linarith)
  rwa [expand_row h.ra,expand_row h.rb,expand_row h.rc] at U
private theorem at_zero (a b c : Row) (h : Balanced 0 a b c) : Coupled 0 a b c := by
  have D (p : Row) (hp : IsRow 0 p) : p=mass 1 p • atom 0 := by
    ext k
    cases k with
    | zero => simp [mass,atom]
    | succ k => simp [atom,hp.outside (k+1) (by omega)]
  have A := D a h.ra; have B := D b h.rb; have C := D c h.rc
  rw [← h.ab] at B
  rw [← h.ac] at C
  have Q := (Coupled.single (M:=0) 0 0 0 rfl).scale (mass 1 a)
    (Finset.sum_nonneg (fun i _ => h.ra.nonneg i))
  convert Q using 1
theorem three_decreasing_marginals (M : ℕ) (a b c : Row) (h : Balanced M a b c) :
    Coupled M a b c := by
  induction M using Nat.strong_induction_on generalizing a b c with
  | h M ih =>
    cases M with
    | zero => exact at_zero _ _ _ h
    | succ m =>
      apply normalize_to_balanced _ _ a b c h
      intro x y z H hm
      exact normalized_step
        (fun x y z H hm hb hc => endpoint_induction m x y z H hm hb hc (ih m (by omega)))
        (fun i j small => ih (i+j) small _ _ _ (marker_balanced i j)) _ _ _ H hm
end MO155531.Pebody
end OMA155531Flat_0011

section OMA155531Flat_0012
namespace MO155531.TaggedAdvance
open Finset
open MO155531.Pebody
abbrev CouplingTheorem := ∀ m a b c, Balanced m a b c → Coupled m a b c
structure HistogramCoupled (K : ℕ) (p : Row) : Prop where
  witness : ∃ a b c, Coupled K a b c ∧ p = a+b+c
theorem HistogramCoupled.zero (K : ℕ) : HistogramCoupled K 0 :=
  ⟨0,0,0,.zero,by simp⟩
theorem HistogramCoupled.add {K p q} (hp : HistogramCoupled K p) (hq : HistogramCoupled K q) :
    HistogramCoupled K (p+q) := by
  obtain ⟨a,b,c,h,hp⟩ := hp.witness
  obtain ⟨x,y,z,g,hq⟩ := hq.witness
  exact ⟨a+x,b+y,c+z,h.add g,by rw [hp,hq]; abel⟩
theorem HistogramCoupled.scale {K p} (hp : HistogramCoupled K p) (d : ℚ) (hd : 0 ≤ d) :
    HistogramCoupled K (d • p) := by
  obtain ⟨a,b,c,h,hp⟩ := hp.witness
  exact ⟨d • a,d • b,d • c,h.scale d hd,by rw [hp]; simp only [smul_add]⟩
theorem HistogramCoupled.finsum {I : Type*} (K : ℕ) (S : Finset I) (f : I → Row)
    (h : ∀ i ∈ S, HistogramCoupled K (f i)) :
    HistogramCoupled K (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using HistogramCoupled.zero K
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
def tri (i j k : ℕ) : Row := atom i + atom j + atom k
theorem histogram_atom {i j k K : ℕ} (h : i+j+k=K) : HistogramCoupled K (tri i j k) :=
  ⟨atom i,atom j,atom k,.single i j k h,rfl⟩
def advance (K : ℕ) (F : ℕ → Row) (p : Row) : Row :=
  ∑ i ∈ range (K+1), p i • shift i (F i)
@[simp] theorem advance_zero (K : ℕ) (F : ℕ → Row) :
    advance K F 0 = 0 := by simp [advance]
theorem advance_add (K : ℕ) (F : ℕ → Row) (p q : Row) :
    advance K F (p+q) = advance K F p + advance K F q := by
  simp only [advance, Pi.add_apply, add_smul, sum_add_distrib]
theorem advance_scale (K : ℕ) (F : ℕ → Row) (p : Row) (t : ℚ) :
    advance K F (t • p) = t • advance K F p := by
  simp only [advance, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
theorem advance_atom (K : ℕ) (F : ℕ → Row) (a : ℕ) (ha : a ≤ K) :
    advance K F (atom a) = shift a (F a) := by
  unfold advance
  rw [sum_eq_single_of_mem a (by simpa using ha)]
  · simp [atom]
  · intro i _ hi
    simp [atom,hi]
theorem advance_finsum {I : Type*} (K : ℕ) (F : ℕ → Row) (S : Finset I) (p : I → Row) :
    advance K F (∑ i ∈ S, p i) = ∑ i ∈ S, advance K F (p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp only [sum_insert hi, advance_add, ih]
theorem coupled_advance {K m a b c} (H : CouplingTheorem) (F : ℕ → Row)
    (hK : ∀ i j k, i+j+k=K → Balanced m (F i) (F j) (F k))
    (h : Coupled K a b c) : Coupled (K+m) (advance K F a) (advance K F b) (advance K F c) := by
  induction h with
  | zero => simpa only [advance_zero] using (Coupled.zero : Coupled (K+m) 0 0 0)
  | single i j k h =>
    rw [advance_atom K F i (by omega), advance_atom K F j (by omega), advance_atom K F k (by omega)]
    simpa only [show m+i+j+k=K+m by omega] using (H _ _ _ _ (hK i j k h)).shift3 i j k
  | add _ _ ih jh => simpa only [advance_add] using ih.add jh
  | scale t ht _ ih => simpa only [advance_scale] using ih.scale t ht
theorem HistogramCoupled.advance {K m p} (H : CouplingTheorem) (F : ℕ → Row)
    (hK : ∀ i j k, i+j+k=K → Balanced m (F i) (F j) (F k))
    (h : HistogramCoupled K p) : HistogramCoupled (K+m) (advance K F p) := by
  obtain ⟨a,b,c,h,hp⟩ := h.witness
  exact ⟨_,_,_,coupled_advance H F hK h,by rw [hp,advance_add,advance_add]⟩
def aMark (m : ℕ) (d : ℚ) : Row := (((m : ℚ)+1)*d) • atom 0
def uMark (m : ℕ) (d : ℚ) : Row := trunc m fun _ => d
theorem marked_coupling (m : ℕ) (d : ℚ) (hd : 0 ≤ d) :
    Coupled m (aMark m d) (uMark m d) (uMark m d) := by
  simpa [aMark,uMark,mass] using antidiagonal m (fun _ => d) (fun _ _ => hd)
private theorem remove_uniform_isRow {m p} (hp : IsRow m p) (d : ℚ)
    (hmin : ∀ i ≤ m, d ≤ p i) : IsRow m (p-uMark m d) := by
  have hp0 : ∀ i ≤ m, (p-uMark m d) i = p i-d := by simp +contextual [uMark,trunc]
  have hp1 : ∀ i > m, (p-uMark m d) i = 0 := by
    intro i hi
    simp [uMark,trunc,not_le.mpr hi,hp.outside i hi]
  refine ⟨fun i => ?_,fun i j hij => ?_,hp1⟩
  · by_cases hi : i ≤ m
    · rw [hp0 i hi]; exact sub_nonneg.mpr (hmin i hi)
    · rw [hp1 i (by omega)]
  · by_cases hj : j ≤ m
    · rw [hp0 i (hij.trans hj),hp0 j hj]
      linarith only [hp.decr hij]
    · rw [hp1 j (by omega)]
      by_cases hi : i ≤ m
      · rw [hp0 i hi]; exact sub_nonneg.mpr (hmin i hi)
      · rw [hp1 i (by omega)]
private theorem remove_anchor_isRow {m p} (hp : IsRow m p) (d : ℚ)
    (hgap : ((m : ℚ)+1)*d ≤ p 0-p 1) : IsRow m (p-aMark m d) := by
  have hpos : 0 ≤ p 0-((m : ℚ)+1)*d := by linarith only [hgap,hp.nonneg 1]
  refine ⟨fun i => ?_,fun i j hij => ?_,fun i hi => ?_⟩
  · cases i <;> simp [aMark,atom,hpos,hp.nonneg]
  · by_cases hi : i=0
    · subst i
      cases j with
      | zero => exact le_rfl
      | succ j =>
        have hh := hp.decr (show 1 ≤ j+1 by omega)
        simp only [aMark, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, atom, Nat.succ_ne_zero,
          if_false, mul_zero, sub_zero, if_true, mul_one]
        linarith only [hh,hgap]
    · have hj : j ≠ 0 := by omega
      simpa [aMark,atom,hi,hj] using hp.decr hij
  · simp [aMark,atom,show i ≠ 0 by omega,hp.outside i hi]
theorem marked_residual_coupled (H : CouplingTheorem) {m a b c} (h : Balanced m a b c) (d : ℚ)
    (hd : 0 ≤ d) (hg : ((m : ℚ)+1)*d ≤ a 0 - a 1)
    (hb : ∀ j ≤ m, d ≤ b j) (hc : ∀ j ≤ m, d ≤ c j) :
    Coupled m (a-aMark m d) (b-uMark m d) (c-uMark m d) := by
  let x := a-aMark m d
  let y := b-uMark m d
  let z := c-uMark m d
  have ha' : a = x+aMark m d := by dsimp [x]; abel
  have hb' : b = y+uMark m d := by dsimp [y]; abel
  have hc' : c = z+uMark m d := by dsimp [z]; abel
  obtain ⟨hm1,hm2,ht⟩ := (marked_coupling m d hd).invariants
  have hh1 := h.ab; have hh2 := h.ac; have hh3 := h.mean
  rw [ha',hb',mass_add,mass_add] at hh1
  rw [ha',hc',mass_add,mass_add] at hh2
  rw [ha',hb',hc',mass_add,moment_add,moment_add,moment_add] at hh3
  exact H m x y z ⟨remove_anchor_isRow h.ra d hg,
    remove_uniform_isRow h.rb d hb,remove_uniform_isRow h.rc d hc,
    by linarith,by linarith,by linarith⟩
def markedChildren (m a b c : ℕ) (d : ℚ) : Row :=
  ∑ j ∈ range (m+1), d • tri a (b+j) (c+(m-j))
private theorem children_eq (m a b c : ℕ) (d : ℚ) :
    markedChildren m a b c d =
      shift a (aMark m d) + shift b (uMark m d) + shift c (uMark m d) := by
  have shiftSum (s : Finset ℕ) (p : ℕ → Row) (n : ℕ) :
      shift n (∑ i ∈ s, p i) = ∑ i ∈ s, shift n (p i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp only [sum_insert hi, shift_add, ih]
  have hA : (∑ _j ∈ range (m+1), d • atom 0) = aMark m d := by
    rw [← sum_smul]; simp [aMark]
  have hB : (∑ j ∈ range (m+1), d • atom j) = uMark m d := by
    ext k
    simp [uMark,trunc,atom,Finset.sum_apply,mul_ite]
  have hC : (∑ j ∈ range (m+1), d • atom (m-j)) = uMark m d := by
    simpa only [Nat.add_sub_cancel] using
      (sum_range_reflect (fun j => d • atom j) (m+1)).trans hB
  rw [← hA]
  nth_rw 1 [← hB]
  rw [← hC]
  rw [shiftSum,shiftSum,shiftSum,← sum_add_distrib,← sum_add_distrib]
  simp only [markedChildren,tri,smul_add,shift_scale,shift_atom,Nat.add_zero]
theorem atomic_advance_with_mark (H : CouplingTheorem) (K m a b c : ℕ)
    (hK : a+b+c=K) (F : ℕ → Row) (h : Balanced m (F a) (F b) (F c)) (d : ℚ)
    (hd : 0 ≤ d) (hg : ((m : ℚ)+1)*d ≤ F a 0 - F a 1)
    (hb : ∀ j ≤ m, d ≤ F b j) (hc : ∀ j ≤ m, d ≤ F c j) :
    HistogramCoupled (K+m) (advance K F (tri a b c) - markedChildren m a b c d) := by
  have C := (marked_residual_coupled H h d hd hg hb hc).shift3 a b c
  rw [show m+a+b+c=K+m by omega] at C
  have shiftSub (i : ℕ) (p q : Row) : shift i (p-q) = shift i p-shift i q := by
    ext k
    simp only [shift,Pi.sub_apply]
    split_ifs <;> simp
  simp only [shiftSub] at C
  refine ⟨_,_,_,C,?_⟩
  rw [children_eq]
  simp only [tri,advance_add,advance_atom K F a (by omega),advance_atom K F b (by omega),
    advance_atom K F c (by omega)]
  abel
end MO155531.TaggedAdvance
end OMA155531Flat_0012

section OMA155531Flat_0013
namespace MO155531.TaggedGrowth
open Finset
open MO155531.Pebody MO155531.TaggedAdvance
def K (n : ℕ) := n.choose 2
theorem K_succ (n : ℕ) : K (n+1) = K n+n := by simp [K, Nat.choose_succ_succ', add_comm]
structure Cell (K : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  valid : a+b+c=K
def Cell.row {K : ℕ} (s : Cell K) : Row := tri s.a s.b s.c
def Cell.child (m : ℕ) {K : ℕ} (s : Cell K) (j : Fin (m+1)) : Cell (K+m) :=
  ⟨s.a,s.b+j.val,s.c+(m-j.val),by have := s.valid; have := j.isLt; omega⟩
def delta (m a : ℕ) : ℚ := ((m-2*a : ℕ) : ℚ)/((m : ℚ)+1)
theorem delta_nonneg (m a : ℕ) : 0 ≤ delta m a := by unfold delta; positivity
theorem delta_le_one (m a : ℕ) : delta m a ≤ 1 := by
  unfold delta
  have h : (((m-2*a : ℕ) : ℚ)) ≤ (m : ℚ) := by exact_mod_cast Nat.sub_le _ _
  apply (div_le_iff₀ (by positivity)).2
  linarith only [h]
theorem delta_mul (m a : ℕ) : ((m : ℚ)+1)*delta m a = ((m-2*a : ℕ) : ℚ) := by
  unfold delta
  field_simp
structure Step (n : ℕ) where
  f : ℕ → Row
  balanced : ∀ a b c, a+b+c=K n → Balanced n (f a) (f b) (f c)
  baseline : ∀ a ≤ K n, ∀ j ≤ n, 1 ≤ f a j
  anchor : ∀ a ≤ K n, ((n-2*a : ℕ) : ℚ) ≤ f a 0-f a 1
def tags {k : ℕ} {I : Type*} (S : Finset I) (s : I → Cell k) (w : I → ℚ) : Row :=
  ∑ i ∈ S, w i • (s i).row
theorem tags_coupled {k : ℕ} {I : Type*} (S : Finset I) (s : I → Cell k) (w : I → ℚ)
    (hw : ∀ i ∈ S, 0 ≤ w i) : HistogramCoupled k (tags S s w) :=
  HistogramCoupled.finsum k S _ fun i hi => (histogram_atom (s i).valid).scale _ (hw i hi)
theorem tags_advance {k : ℕ} {I : Type*} (F : ℕ → Row) (S : Finset I) (s : I → Cell k) (w : I → ℚ) :
    advance k F (tags S s w) = ∑ i ∈ S, w i • advance k F (s i).row := by
  simp only [tags, advance_finsum, advance_scale]
private theorem advance_sub (k : ℕ) (F : ℕ → Row) (a b : Row) :
    advance k F (a-b) = advance k F a - advance k F b := by
  have := advance_add k F (a-b) b
  rw [sub_add_cancel] at this
  rw [this,add_sub_cancel_right]
theorem step_full (H : CouplingTheorem) (n : ℕ) (G : Step n)
    {I : Type*} (S : Finset I) (s : I → Cell (K n)) (w : I → ℚ) (p : Row)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hp : HistogramCoupled (K n) (p - tags S s w)) :
    HistogramCoupled (K n+n)
      (advance (K n) G.f p -
        ∑ i ∈ S, w i • markedChildren n (s i).a (s i).b (s i).c (delta n (s i).a)) := by
  let M : I → Row := fun i => markedChildren n (s i).a (s i).b (s i).c (delta n (s i).a)
  let A : I → Row := fun i => advance (K n) G.f (s i).row
  obtain r := hp.advance H G.f G.balanced
  have hcouple : ∀ i ∈ S, HistogramCoupled (K n+n) (w i • (A i - M i)) := by
    intro i hi
    have hv := (s i).valid
    apply HistogramCoupled.scale _ _ (hw i hi)
    apply atomic_advance_with_mark H _ _ _ _ _ hv G.f (G.balanced _ _ _ hv)
      _ (delta_nonneg _ _)
    · rw [delta_mul]; exact G.anchor _ (by omega)
    · intro j hj; exact (delta_le_one _ _).trans (G.baseline _ (by omega) _ hj)
    · intro j hj; exact (delta_le_one _ _).trans (G.baseline _ (by omega) _ hj)
  have z := r.add (HistogramCoupled.finsum _ S _ hcouple)
  convert z using 1
  rw [advance_sub, tags_advance]
  simp only [smul_sub, sum_sub_distrib, A, M]
  abel
private theorem marked_fin (n : ℕ) {k : ℕ} (s : Cell k) (d : ℚ) :
    markedChildren n s.a s.b s.c d = ∑ j : Fin (n+1), d • (s.child n j).row := by
  unfold markedChildren
  change _ = ∑ j : Fin (n+1), d • tri s.a (s.b+j.val) (s.c+(n-j.val))
  exact (Fin.sum_univ_eq_sum_range (fun j => d • tri s.a (s.b+j) (s.c+(n-j))) (n+1)).symm
def childTags (n : ℕ) {I : Type*} (S : Finset I) (P : Finset (Fin (n+1)))
    (s : I → Cell (K n)) (w : I → ℚ) : Row :=
  tags (S ×ˢ P) (fun ij => (s ij.1).child n ij.2)
    (fun ij => w ij.1*delta n (s ij.1).a)
theorem step_subset (H : CouplingTheorem) (n : ℕ) (G : Step n)
    {I : Type*} (S : Finset I) (P : Finset (Fin (n+1)))
    (s : I → Cell (K n)) (w : I → ℚ) (p : Row)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hp : HistogramCoupled (K n) (p-tags S s w)) :
    HistogramCoupled (K n+n) (advance (K n) G.f p-childTags n S P s w) := by
  classical
  let C := fun P => childTags n S P s w
  have h := step_full H n G S s w p hw hp
  have hh : (∑ i ∈ S, w i • markedChildren n (s i).a (s i).b (s i).c (delta n (s i).a)) = C univ := by
    simp only [C, childTags, tags, sum_product, marked_fin, smul_sum, smul_smul]
  have hu : C univ = C P + C (univ \ P) := by
    simp only [C,childTags,tags,sum_product]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    let u : Fin (n+1) → Row := fun j => (w i*delta n (s i).a) • ((s i).child n j).row
    change ∑ x, u x = (∑ x ∈ P, u x) + ∑ x ∈ univ \ P, u x
    calc
      _ = (∑ x ∈ univ \ P, u x) + ∑ x ∈ P, u x :=
        (sum_sdiff (f:=u) (subset_univ P)).symm
      _ = _ := add_comm _ _
  have hrest : HistogramCoupled (K n+n) (C (univ \ P)) := by
    apply tags_coupled
    intro ij hij
    exact mul_nonneg (hw _ (mem_product.mp hij).1) (delta_nonneg _ _)
  rw [hh, hu] at h
  have z := h.add hrest
  convert z using 1
  change advance _ _ _ - C P = _
  abel
end MO155531.TaggedGrowth
end OMA155531Flat_0013

section OMA155531Flat_0014
namespace MO155531.TaggedPaths
open Finset
open MO155531.Pebody MO155531.TaggedAdvance MO155531.TaggedGrowth
def Path (q : ℕ) : ℕ → Type
  | 0 => Unit
  | t+1 => Path q t × Fin (q+t+1)
instance pathDecidableEq (q : ℕ) : (t : ℕ) → DecidableEq (Path q t)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | t+1 => by
    letI := pathDecidableEq q t
    exact inferInstanceAs (DecidableEq ((Path q t) × Fin (q+t+1)))
def pathFinset (q : ℕ) (P : ∀ n, Finset (Fin (n+1))) : (t : ℕ) → Finset (Path q t)
  | 0 => ({()} : Finset Unit)
  | t+1 => pathFinset q P t ×ˢ P (q+t)
def pathValue (q : ℕ) : (t : ℕ) → Path q t → ℕ
  | 0, _ => 0
  | t+1, (p,j) => pathValue q t p + j.val
def factor (q a : ℕ) : ℕ → ℚ
  | 0 => 1
  | t+1 => factor q a t * delta (q+t) a
theorem factor_nonneg (q a t : ℕ) : 0 ≤ factor q a t := by
  induction t with
  | zero => simp [factor]
  | succ t ih => exact mul_nonneg ih (delta_nonneg _ _)
def transport {k k' : ℕ} (h : k=k') (s : Cell k) : Cell k' :=
  ⟨s.a,s.b,s.c,s.valid.trans h⟩
theorem stepTotal (q t : ℕ) : K (q+t)+(q+t) = K (q+(t+1)) := by
  rw [show q+(t+1)=q+t+1 by omega, K_succ]
def pathCell (q : ℕ) (s : Cell (K q)) : (t : ℕ) → Path q t → Cell (K (q+t))
  | 0, _ => transport (by rw [Nat.add_zero]) s
  | t+1, (p,j) => transport (stepTotal q t) ((pathCell q s t p).child (q+t) j)
theorem pathCell_a (q : ℕ) (s : Cell (K q)) (t : ℕ) (p : Path q t) :
    (pathCell q s t p).a = s.a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases p with ⟨p,j⟩
    exact ih p
theorem pathCell_b (q : ℕ) (s : Cell (K q)) (t : ℕ) (p : Path q t) :
    (pathCell q s t p).b = s.b+pathValue q t p := by
  induction t with
  | zero => simp [pathCell, transport, pathValue]
  | succ t ih =>
    rcases p with ⟨p,j⟩
    change (pathCell q s t p).b+j.val = s.b+(pathValue q t p+j.val)
    rw [ih p, add_assoc]
def stageTags (q : ℕ) (P : ∀ n, Finset (Fin (n+1))) {I : Type*}
    (S : Finset I) (b : I → Cell (K q)) (w : I → ℚ) (t : ℕ) : Row :=
  tags (S ×ˢ pathFinset q P t) (fun ip => pathCell q (b ip.1) t ip.2)
    (fun ip => w ip.1*factor q (b ip.1).a t)
theorem stageTags_zero (q : ℕ) (P : ∀ n, Finset (Fin (n+1))) {I : Type*}
    (S : Finset I) (b : I → Cell (K q)) (w : I → ℚ) :
    stageTags q P S b w 0 = tags S b w := by
  unfold stageTags tags
  change (∑ i ∈ S ×ˢ ({()} : Finset Unit), (w i.1*factor q (b i.1).a 0) •
    (pathCell q (b i.1) 0 i.2).row) = _
  rw [sum_product]
  simp [pathCell, transport, factor, Cell.row]
private theorem stageTags_succ (q t : ℕ) (P : ∀ n, Finset (Fin (n+1))) {I : Type*}
    (S : Finset I) (b : I → Cell (K q)) (w : I → ℚ) :
    stageTags q P S b w (t+1) =
      childTags (q+t) (S ×ˢ pathFinset q P t) (P (q+t))
        (fun ip => pathCell q (b ip.1) t ip.2) (fun ip => w ip.1*factor q (b ip.1).a t) := by
  unfold stageTags childTags tags
  change (∑ i ∈ S ×ˢ (pathFinset q P t ×ˢ P (q+t)),
    (w i.1*factor q (b i.1).a (t+1)) • (pathCell q (b i.1) (t+1) i.2).row) = _
  simp only [sum_product, factor, pathCell_a]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc]
  rfl
theorem propagate (H : CouplingTheorem) (q : ℕ) (G : ∀ n, Step n)
    (P : ∀ n, Finset (Fin (n+1))) {I : Type*}
    (S : Finset I) (b : I → Cell (K q)) (w : I → ℚ) (hist : ℕ → Row)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (h0 : HistogramCoupled (K q) (hist q-tags S b w))
    (heq : ∀ n, q ≤ n → hist (n+1) = advance (K n) (G n).f (hist n)) :
    ∀ t, HistogramCoupled (K (q+t)) (hist (q+t)-stageTags q P S b w t) := by
  intro t
  induction t with
  | zero => simpa only [Nat.add_zero,stageTags_zero] using h0
  | succ t ih =>
    rw [stageTags_succ, show q+(t+1)=q+t+1 by omega, heq (q+t) (by omega), K_succ]
    exact step_subset H (q+t) (G (q+t)) _ _ _ _ _ (fun ip hip =>
      mul_nonneg (hw _ (mem_product.mp hip).1) (factor_nonneg _ _ _)) ih
theorem factor_lower_start (s a t : ℕ) (ha : 2*a+1 ≤ s) :
    factor s a t = ((s.choose (2*a+1) : ℚ)) /
      (((s+t).choose (2*a+1) : ℚ)) := by
  let k := 2*a+1
  induction t with
  | zero =>
    dsimp [factor]
    have h : (0 : ℚ) < (s.choose k : ℚ) := by exact_mod_cast Nat.choose_pos ha
    simpa [k] using (div_self (ne_of_gt h)).symm
  | succ t ih =>
    change factor s a t * delta (s+t) a = _
    rw [ih]
    have h : (s+t).choose k*(s+t+1)=((s+t+1).choose k)*(s+t-2*a) := by
      have h₀ := Nat.choose_mul_succ_eq (s+t) k
      have eq : s+t+1-k=s+t-2*a := by dsimp [k]; omega
      simpa only [eq] using h₀
    have hq : ((s+t).choose k : ℚ)*((s+t+1 : ℕ) : ℚ) =
        ((s+t+1).choose k : ℚ)*((s+t-2*a : ℕ) : ℚ) := by exact_mod_cast h
    have hp : (0 : ℚ) < ((s+t).choose k : ℚ) := by exact_mod_cast Nat.choose_pos (show k ≤ s+t by omega)
    have hp' : (0 : ℚ) < ((s+t+1).choose k : ℚ) := by exact_mod_cast Nat.choose_pos (show k ≤ s+t+1 by omega)
    simp only [delta, Nat.cast_add, Nat.cast_one] at hq ⊢
    change (s.choose k : ℚ)/((s+t).choose k : ℚ) * (((s+t-2*a : ℕ) : ℚ)/((s : ℚ)+(t : ℚ)+1)) =
      (s.choose k : ℚ)/((s+t+1).choose k : ℚ)
    field_simp [ne_of_gt hp,ne_of_gt hp',show (s : ℚ)+(t : ℚ)+1 ≠ 0 by positivity]
    linear_combination -(s.choose k : ℚ)*hq
end MO155531.TaggedPaths
end OMA155531Flat_0014

section OMA155531Flat_0015
namespace MO155531.TaggedCounts
open Finset
open MO155531.Pebody MO155531.TaggedAdvance MO155531.TaggedGrowth MO155531.TaggedPaths
def count (q : ℕ) (P : ∀ n, Finset (Fin (n+1))) (t b : ℕ) : ℕ :=
  ((pathFinset q P t).filter fun p => pathValue q t p=b).card
theorem count_indicator (q : ℕ) (P : ∀ n, Finset (Fin (n+1))) (t b : ℕ) :
    count q P t b = ∑ p ∈ pathFinset q P t, if pathValue q t p=b then 1 else 0 := by
  simp only [count, card_eq_sum_ones, sum_filter]
@[simp] theorem count_zero (q : ℕ) (P : ∀ n, Finset (Fin (n+1))) (b : ℕ) :
    count q P 0 b = if b=0 then 1 else 0 := by
  rw [count_indicator]
  change (∑ p ∈ ({()} : Finset Unit), if pathValue q 0 p = b then 1 else 0) = _
  simp [pathValue, eq_comm]
theorem count_succ (q : ℕ) (P : ∀ n, Finset (Fin (n+1))) (t b : ℕ) :
    count q P (t+1) b =
      ∑ j ∈ P (q+t), if j.val ≤ b then count q P t (b-j.val) else 0 := by
  rw [count_indicator]
  change (∑ p ∈ pathFinset q P t ×ˢ P (q+t), if pathValue q t p.1+p.2.val=b then 1 else 0) = _
  rw [sum_product,sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val ≤ b
  · rw [if_pos h,count_indicator]
    apply sum_congr rfl
    intro p _
    dsimp only [Prod.fst, Prod.snd]
    split_ifs <;> omega
  · rw [if_neg h]
    apply sum_eq_zero
    intro p _
    dsimp only [Prod.fst, Prod.snd]
    rw [if_neg (by omega)]
def binary (n : ℕ) : Finset (Fin (n+1)) := univ.filter fun j => j.val ≤ 1
private theorem binary_pair (n : ℕ) (hn : 1 ≤ n) :
    binary n = {(0 : Fin (n+1)), ⟨1,by omega⟩} := by
  ext j
  simp only [binary,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro hj
    by_cases h : j.val = 1
    · right; exact Fin.ext h
    · left; exact Fin.ext (by change j.val=0; omega)
  · rintro (rfl|rfl) <;> simp
theorem binary_count (q t b : ℕ) (hq : 1 ≤ q) : count q binary t b = t.choose b := by
  induction t generalizing b with
  | zero => cases b <;> simp
  | succ t ih =>
    rw [count_succ,binary_pair (q+t) (by omega)]
    have h01 : (0 : Fin (q+t+1)) ≠ ⟨1,by omega⟩ := by
      intro h; have h := congrArg Fin.val h; simp at h
    rw [sum_insert (notMem_singleton.mpr h01),sum_singleton]
    cases b with
    | zero => simp [ih]
    | succ b =>
      simp only [Fin.val_zero,zero_le,if_true,Nat.sub_zero,Nat.le_add_left,
        Nat.add_sub_cancel] at *
      simp only [ih,Nat.choose_succ_succ',Nat.add_comm]
theorem path_value_bound (q t : ℕ) (p : TaggedPaths.Path q t) :
    pathValue q t p ≤ K (q+t)-K q := by
  have hk : ∀ u, K q ≤ K (q+u) := fun u => Nat.choose_le_choose 2 (by omega)
  induction t with
  | zero => simp [pathValue]
  | succ t ih =>
    rcases p with ⟨p,j⟩
    have h := ih p
    have hj := j.isLt
    have hs := stepTotal q t
    have hh := hk t
    change pathValue q t p+j.val ≤ _
    omega
def basis (q : ℕ) (s : Cell (K q)) (t b : ℕ) : Row :=
  tri s.a (s.b+b) (K (q+t)-s.a-(s.b+b))
theorem path_row (q : ℕ) (s : Cell (K q)) (t : ℕ) (p : TaggedPaths.Path q t) :
    (pathCell q s t p).row = basis q s t (pathValue q t p) := by
  unfold Cell.row basis
  rw [pathCell_a,pathCell_b]
  have h := (pathCell q s t p).valid
  rw [pathCell_a,pathCell_b] at h
  rw [show (pathCell q s t p).c = K (q+t)-s.a-(s.b+pathValue q t p) by omega]
theorem group_paths (q t : ℕ) (P : ∀ n, Finset (Fin (n+1))) (V : Finset ℕ)
    (s : Cell (K q)) (d : ℚ) :
    (∑ p ∈ (pathFinset q P t).filter (fun p => pathValue q t p ∈ V),
       d • (pathCell q s t p).row) =
      ∑ b ∈ V, ((count q P t b : ℚ)*d) • basis q s t b := by
  rw [← sum_fiberwise_eq_sum_filter (pathFinset q P t) V (pathValue q t)
    (fun p => d • (pathCell q s t p).row)]
  apply sum_congr rfl
  intro b _
  rw [show (∑ p ∈ (pathFinset q P t).filter (fun p => pathValue q t p = b),
      d • (pathCell q s t p).row) =
      ∑ _p ∈ (pathFinset q P t).filter (fun p => pathValue q t p = b), d • basis q s t b by
    apply sum_congr rfl
    intro p hp
    rw [path_row,(mem_filter.mp hp).2]]
  ext z
  simp [count, nsmul_eq_mul, mul_assoc, Pi.smul_apply]
theorem group_all_paths (q t : ℕ) (P : ∀ n, Finset (Fin (n+1))) (s : Cell (K q)) (d : ℚ) :
    (∑ p ∈ pathFinset q P t, d • (pathCell q s t p).row) =
      ∑ b ∈ range (K (q+t)-K q+1), ((count q P t b : ℚ)*d) • basis q s t b := by
  rw [← group_paths]
  congr 1
  symm
  apply filter_true_of_mem
  intro p _
  exact mem_range.mpr (Nat.lt_succ_of_le (path_value_bound q t p))
end MO155531.TaggedCounts
end OMA155531Flat_0015

section OMA155531Flat_0016
namespace MO155531.TaggedRetag
open Finset
open MO155531.Pebody MO155531.TaggedAdvance MO155531.TaggedGrowth
open MO155531.TaggedPaths MO155531.TaggedCounts
def seed2 : Cell (K 2) := ⟨0,0,1,by decide⟩
def seed18 (ell : ℕ) : Cell (K 18) :=
  ⟨min ell 8,0,K 18-min ell 8,by
    have he : K 18=153 := by decide
    omega⟩
def seedWeight (ell : ℕ) : ℚ := ((16 : ℕ).choose ell : ℚ)/9
private theorem initialFactor : factor 2 0 16 = 1/9 := by
  rw [factor_lower_start 2 0 16 (by decide)]
  norm_num
private theorem retagBasis (ell : ℕ) (he : ell < 9) :
    basis 2 seed2 16 ell = (seed18 ell).row := by
  have hm : min ell 8=ell := min_eq_left (by omega)
  unfold basis Cell.row seed2 seed18 tri
  simp only [hm,Nat.zero_add,Nat.sub_zero]
  abel
theorem retag18 (H : CouplingTheorem) (G : ∀ n, Step n) (hist : ℕ → Row)
    (hb : hist 2 = seed2.row)
    (heq : ∀ n, 2 ≤ n → hist (n+1) = advance (K n) (G n).f (hist n)) :
    HistogramCoupled (K 18) (hist 18 - tags (range 9) seed18 seedWeight) := by
  have h0 : HistogramCoupled (K 2)
      (hist 2-tags ({()} : Finset Unit) (fun _ => seed2) (fun _ => (1 : ℚ))) := by
    rw [hb]
    simpa [tags] using HistogramCoupled.zero (K 2)
  have h := propagate H 2 G binary ({()} : Finset Unit) (fun _ => seed2) (fun _ => (1 : ℚ))
    hist (fun _ _ => by norm_num) h0 heq 16
  let P := pathFinset 2 binary 16
  let f : TaggedPaths.Path 2 16 → Row := fun p => (1/9 : ℚ) • (pathCell 2 seed2 16 p).row
  let Q := P.filter (fun p => pathValue 2 16 p ∈ range 9)
  have htags : stageTags 2 binary ({()} : Finset Unit) (fun _ => seed2) (fun _ => (1 : ℚ)) 16 =
      ∑ p ∈ P, f p := by
    rw [stageTags,tags,sum_product,sum_singleton]
    change (∑ p ∈ P, (1*factor 2 0 16) • (pathCell 2 seed2 16 p).row) = _
    rw [initialFactor,one_mul]
  change HistogramCoupled (K 18) (hist 18 - _) at h
  rw [htags] at h
  have unused : HistogramCoupled (K 18) (∑ p ∈ P \ Q, f p) := by
    apply HistogramCoupled.finsum
    intro p _
    exact (histogram_atom (pathCell 2 seed2 16 p).valid).scale _ (by norm_num)
  have hs : (∑ p ∈ Q, f p) = tags (range 9) seed18 seedWeight := by
    change (∑ p ∈ (pathFinset 2 binary 16).filter (fun p => pathValue 2 16 p ∈ range 9),
      (1/9 : ℚ) • (pathCell 2 seed2 16 p).row) = _
    rw [group_paths]
    simp only [tags]
    apply sum_congr rfl
    intro ell he
    rw [binary_count 2 16 ell (by decide),retagBasis ell (mem_range.mp he)]
    simp [seedWeight,div_eq_mul_inv]
  have htotal : (∑ p ∈ P, f p) = (∑ p ∈ Q, f p)+(∑ p ∈ P \ Q, f p) := by
    rw [add_comm,sum_sdiff (f:=f) (filter_subset _ _)]
  rw [htotal,hs] at h
  convert h.add unused using 1
  abel
def allIncrements (n : ℕ) : Finset (Fin (n+1)) := univ
def coeff (n b : ℕ) : ℕ := count 18 allIncrements (n-18) b
def exactTag (n ell b : ℕ) : ℚ :=
  ((16 : ℕ).choose ell : ℚ) / 9 *
    ((18 : ℕ).choose (2*ell+1) : ℚ) / (n.choose (2*ell+1) : ℚ) *
    (coeff n b : ℚ)
def exactTags (n : ℕ) : Row :=
  ∑ ell ∈ range 9, ∑ b ∈ range (K n-K 18+1),
    exactTag n ell b • tri ell b (K n-ell-b)
theorem abundance (H : CouplingTheorem) (G : ∀ n, Step n) (hist : ℕ → Row)
    (hb : hist 2 = seed2.row)
    (heq : ∀ n, 2 ≤ n → hist (n+1) = advance (K n) (G n).f (hist n))
    (n : ℕ) (hn : 18 ≤ n) :
    HistogramCoupled (K n) (hist n-exactTags n) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := propagate H 18 G allIncrements (range 9) seed18 seedWeight hist
    (fun _ _ => by unfold seedWeight; positivity) (retag18 H G hist hb heq)
    (fun m hm => heq m (by omega)) t
  convert h using 1
  congr 1
  unfold exactTags stageTags tags
  rw [sum_product]
  apply sum_congr rfl
  intro ell he
  change _ = ∑ y ∈ pathFinset 18 allIncrements t, (seedWeight ell*factor 18 (seed18 ell).a t) •
    (pathCell 18 (seed18 ell) t y).row
  rw [group_all_paths]
  apply sum_congr rfl
  intro b _
  have hm : min ell 8=ell := min_eq_left (by have := mem_range.mp he; omega)
  have ht : 18+t-18=t := by omega
  have ha : (seed18 ell).a=ell := hm
  rw [ha,factor_lower_start 18 ell t (by have := mem_range.mp he; omega)]
  unfold basis exactTag seed18 seedWeight coeff
  simp only [ht,hm,Nat.zero_add]
  congr 1
  ring
end MO155531.TaggedRetag
end OMA155531Flat_0016

section OMA155531Flat_0017
namespace MO155531.TaggedCoefficients
open Finset
open MO155531.TaggedGrowth MO155531.TaggedCounts
def term (f : ℕ → ℕ) (j b : ℕ) := if j ≤ b then f (b-j) else 0
def slide (m : ℕ) (f : ℕ → ℕ) (b : ℕ) := ∑ j ∈ range (m+1), term f j b
structure Centered (W : ℕ) (f : ℕ → ℕ) : Prop where
  support : ∀ b, W < b → f b=0
  reflect : ∀ b ≤ W, f (W-b)=f b
  mono : ∀ a b, a≤b → a+b≤W → f a≤f b
private theorem left_mono {W : ℕ} {f : ℕ → ℕ}
    (adj : ∀ b, 2*(b+1)≤W → f b≤f (b+1)) {a b : ℕ}
    (hab : a≤b) (hb : 2*b≤W) : f a≤f b := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b h ih => exact (ih (by omega)).trans (adj b hb)
private theorem reflect_mono {W : ℕ} {f : ℕ → ℕ}
    (rev : ∀ b≤W, f (W-b)=f b) (adj : ∀ b, 2*(b+1)≤W → f b≤f (b+1)) :
    ∀ a b, a≤b → a+b≤W → f a≤f b := by
  intro a b hab hsum
  by_cases hb : 2*b≤W
  · exact left_mono adj hab hb
  · rw [← rev b (by omega)]
    exact left_mono adj (by omega) (by omega)
private theorem slide_difference (m : ℕ) (f : ℕ → ℕ) (b : ℕ) :
    slide m f (b+1)+term f m b = slide m f b+f (b+1) := by
  unfold slide
  rw [sum_range_succ' (fun j => term f j (b+1)) m, sum_range_succ (fun j => term f j b)]
  simp [term,Nat.add_comm,Nat.add_left_comm]
theorem slide_centered {W m : ℕ} {f : ℕ → ℕ} (h : Centered W f) :
    Centered (W+m) (slide m f) := by
  have hs : ∀ b, W+m < b → slide m f b=0 := by
    intro b hb
    apply sum_eq_zero
    intro j hj
    have hj := mem_range.mp hj
    rw [term,if_pos (by omega)]
    exact h.support (b-j) (by omega)
  have hr : ∀ b ≤ W+m, slide m f (W+m-b)=slide m f b := by
    intro b hb
    unfold slide
    rw [← sum_range_reflect (fun j => term f j (W+m-b)) (m+1)]
    simp only [Nat.add_sub_cancel]
    apply sum_congr rfl
    intro j hj
    have hj := mem_range.mp hj
    unfold term
    split_ifs with h1 h2 h2
    · have hh : b-j≤W := by omega
      rw [← h.reflect (b-j) hh]
      congr 1
      omega
    · exact h.support _ (by omega)
    · exact (h.support (b-j) (by omega)).symm
    · rfl
  refine ⟨hs,hr,reflect_mono hr ?_⟩
  intro b hb
  have hd := slide_difference m f b
  have hlt : term f m b ≤ f (b+1) := by
    unfold term
    split_ifs with hm
    · exact h.mono _ _ (by omega) (by omega)
    · exact Nat.zero_le _
  omega
def width (cap : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => width cap t + cap t
def series (cap : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun b => if b=0 then 1 else 0
  | t+1 => slide (cap t) (series cap t)
theorem series_centered (cap : ℕ → ℕ) (t : ℕ) : Centered (width cap t) (series cap t) := by
  induction t with
  | zero =>
    constructor
    · intro b hb; change (if b=0 then 1 else 0)=0
      rw [if_neg (by change 0<b at hb; omega)]
    · intro b hb
      have hb0 : b=0 := by change b≤0 at hb; omega
      subst b
      rfl
    · intro a b _ hb
      change a+b≤0 at hb
      have h : a=b := by omega
      subst b
      rfl
  | succ t ih => exact slide_centered ih
theorem series_mono_cap {cap cap' : ℕ → ℕ} (hc : ∀ t, cap t ≤ cap' t) (t b : ℕ) :
    series cap t b ≤ series cap' t b := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih =>
    unfold series slide
    calc
      _ ≤ ∑ j ∈ range (cap t+1), term (series cap' t) j b := by
        apply sum_le_sum
        intro j _
        unfold term
        split_ifs <;> first | apply ih | rfl
      _ ≤ _ := sum_le_sum_of_subset (range_mono (by have := hc t; omega))
theorem full_count_series (q t b : ℕ) :
    count q (fun _n => univ) t b = series (fun j => q+j) t b := by
  induction t generalizing b with
  | zero => simp [series]
  | succ t ih =>
    rw [count_succ]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ b then count q (fun _n => univ) t (b-j) else 0)]
    simp only [series,slide,term,ih]
theorem full_width (q t : ℕ) : width (fun j => q+j) t = K (q+t)-K q := by
  induction t with
  | zero => simp [width]
  | succ t ih =>
    have hs := MO155531.TaggedPaths.stepTotal q t
    have h := Nat.choose_le_choose 2 (show q≤q+t by omega)
    change K q≤K (q+t) at h
    rw [show width (fun j => q+j) (t+1) = width (fun j => q+j) t+(q+t) from rfl,ih]
    omega
private theorem slide_mass (W m : ℕ) (f : ℕ → ℕ) (hf : ∀ b, W<b → f b=0) :
    (∑ b ∈ range (W+m+1), slide m f b) = (m+1)*(∑ b ∈ range (W+1), f b) := by
  unfold slide
  rw [sum_comm]
  have h : ∀ j ∈ range (m+1),
      (∑ b ∈ range (W+m+1), term f j b) = ∑ b ∈ range (W+1), f b := by
    intro j hj
    have hj := mem_range.mp hj
    have ht : j+(W+m+1-j)=W+m+1 := by omega
    rw [← ht,sum_range_add (term f j)]
    have hz : (∑ b ∈ range j, term f j b) = 0 := by
      apply sum_eq_zero; intro b hb
      simp [term,show ¬j≤b by have := mem_range.mp hb; omega]
    rw [hz,zero_add]
    have ht' : (W+1)+(m-j) = W+m+1-j := by omega
    have hp : ∀ i, term f j (j+i)=f i := by simp [term]
    simp only [hp]
    rw [← ht',sum_range_add f]
    have hx : (∑ b ∈ range (m-j), f (W+1+b))=0 := by
      apply sum_eq_zero
      intro b _
      exact hf _ (by omega)
    rw [hx,add_zero]
  rw [sum_congr rfl h]
  simp
theorem const_width (m t : ℕ) : width (fun _ => m) t=m*t := by
  induction t with
  | zero => simp [width]
  | succ t ih => simp [width,ih,mul_add]
theorem const_mass (m t : ℕ) :
    (∑ b ∈ range (m*t+1), series (fun _ => m) t b) = (m+1)^t := by
  induction t with
  | zero => simp [series]
  | succ t ih =>
    have h := (series_centered (fun _ => m) t).support
    rw [const_width] at h
    rw [show m*(t+1)+1=m*t+m+1 by ring,show series (fun _ => m) (t+1) =
      slide m (series (fun _ => m) t) from rfl,slide_mass _ _ _ h,ih,pow_succ,mul_comm]
theorem midpoint_bound (t : ℕ) :
    19^t ≤ (18*t+1)*series (fun _ => 18) t (9*t) := by
  have h := series_centered (fun _ => 18) t
  rw [const_width] at h
  rw [← const_mass 18 t]
  calc
    _ ≤ ∑ _b ∈ range (18*t+1), series (fun _ => 18) t (9*t) := by
      apply sum_le_sum
      intro b hb
      have hb := mem_range.mp hb
      by_cases hsmall : b≤9*t
      · exact h.mono b (9*t) hsmall (by omega)
      · rw [← h.reflect b (by omega)]
        exact h.mono _ _ (by omega) (by omega)
    _ = _ := by simp
end MO155531.TaggedCoefficients
end OMA155531Flat_0017

section OMA155531Flat_0018
namespace MO155531.Reserve
def K (n : ℕ) : ℕ := n.choose 2
def budget (n : ℕ) : ℕ := 32 * (3 * (K n + 1) + 40)
def far (n ell : ℕ) : ℚ :=
  ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose (2*ell+1) : ℚ) *
    ((n-11).choose 8 : ℚ) / (9 * (n.choose (2*ell+1) : ℚ))
def near (n : ℕ) : ℚ :=
  2 * 19^(n-18) / (((n.choose 17 : ℕ) : ℚ) * (18 * (n-18 : ℕ) + 1))
private theorem kstep (n : ℕ) (hn : 40 ≤ n) :
    (K (n+1) : ℚ) * (n-1 : ℕ) = (K n : ℚ)*(n+1 : ℕ) := by
  have h := Nat.choose_mul_succ_eq n 2
  have hsub : n+1-2 = n-1 := by omega
  rw [hsub] at h
  exact_mod_cast h.symm
private theorem rat_le_cross {a b p q : ℚ} (hp : 0 < p) (hq : 0 < q)
    (h : a*q ≤ b*p) : a/p ≤ b/q := (div_le_div_iff₀ hp hq).2 h
private theorem budget_step (n : ℕ) (hn : 40 ≤ n) :
    (budget (n+1) : ℚ) * (n-1 : ℕ) ≤ (budget n : ℚ) * (n+1 : ℕ) := by
  have h := kstep n hn
  have hs : ((n-1 : ℕ) : ℚ) ≤ ((n+1 : ℕ) : ℚ) := by exact_mod_cast (show n-1 ≤ n+1 by omega)
  unfold budget
  push_cast
  push_cast at h hs
  nlinarith only [h, hs]
private theorem farStep (n ell : ℕ) (hn : 40 ≤ n) (he : ell ≤ 1) :
    far n ell * ((n+1 : ℕ) : ℚ) ≤ far (n+1) ell * ((n-1 : ℕ) : ℚ) := by
  let k := 2*ell+1
  have hk : k ≤ 3 := by dsimp [k]; omega
  have h1 : (n+1-11) = (n-11)+1 := by omega
  have h2 : (n-11)+1-8 = n-18 := by omega
  have a0 : (0 : ℚ) < (n.choose k : ℚ) := by exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
  have a1 : (0 : ℚ) < ((n+1 : ℕ).choose k : ℚ) := by exact_mod_cast Nat.choose_pos (show k ≤ n+1 by omega)
  have b0 : (0 : ℚ) ≤ ((n-11).choose 8 : ℚ) := by positivity
  have C0 : (0 : ℚ) ≤ ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose k : ℚ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have eqA : (n.choose k : ℚ) * (n+1 : ℕ) =
        ((n+1 : ℕ).choose k : ℚ) * (n+1-k : ℕ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n k
  have eqB : ((n-11).choose 8 : ℚ) * (n-10 : ℕ) =
        ((n+1-11 : ℕ).choose 8 : ℚ) * (n-18 : ℕ) := by
    have e := Nat.choose_mul_succ_eq (n-11) 8
    rw [h2] at e
    rw [h1]
    have : n-11+1 = n-10 := by omega
    exact_mod_cast (show (n-11).choose 8 * (n-10) = ((n-11)+1).choose 8 * (n-18) by
      convert e using 2; omega)
  have hX : (0 : ℚ) < (n+1-k : ℕ) := by exact_mod_cast (show 0 < n+1-k by omega)
  have hY : (0 : ℚ) < (n-18 : ℕ) := by exact_mod_cast (show 0 < n-18 by omega)
  have hmetric : ((n+1 : ℕ) : ℚ)^2 * (n-18 : ℕ) ≤
      ((n-1 : ℕ) : ℚ) * (n-10 : ℕ) * (n+1-k : ℕ) := by
    have hx : ((n-2 : ℕ) : ℚ) ≤ ((n+1-k : ℕ) : ℚ) := by exact_mod_cast (show n-2 ≤ n+1-k by omega)
    calc
      _ ≤ ((n-1 : ℕ) : ℚ) * (n-10 : ℕ) * (n-2 : ℕ) := by
        have hN : (40 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        rw [Nat.cast_sub (by omega : 18 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_sub (by omega : 10 ≤ n), Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_add]
        norm_num only [Nat.cast_one, Nat.cast_ofNat]
        suffices h : 0 ≤ 3*((n : ℚ)-40)^2 + 307*((n : ℚ)-40) + 7478 by
          nlinarith only [h]
        have := sub_nonneg.mpr hN
        positivity
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hmetric (mul_nonneg C0 (mul_nonneg b0 (le_of_lt a0)))
  have hcross : ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose k : ℚ) *
      ((n-11).choose 8 : ℚ) * (n+1 : ℕ) * (9 * (((n+1 : ℕ).choose k : ℕ) : ℚ)) ≤
      ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose k : ℚ) *
      ((n+1-11 : ℕ).choose 8 : ℚ) * (n-1 : ℕ) * (9 * (n.choose k : ℚ)) := by
    apply (mul_le_mul_iff_left₀ (mul_pos hX hY)).mp
    calc
      _ = ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose k : ℚ) *
          ((n-11).choose 8 : ℚ) * (n.choose k : ℚ) *
          (9 * (((n+1 : ℕ) : ℚ)^2 * (n-18 : ℕ))) := by
            linear_combination 9 * ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose k : ℚ) *
              ((n-11).choose 8 : ℚ) * (n+1 : ℕ) * (n-18 : ℕ) * (-eqA)
      _ ≤ ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose k : ℚ) *
          ((n-11).choose 8 : ℚ) * (n.choose k : ℚ) *
          (9 * (((n-1 : ℕ) : ℚ) * (n-10 : ℕ) * (n+1-k : ℕ))) := by
            nlinarith only [hscaled]
      _ = _ := by
            linear_combination 9 * ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose k : ℚ) *
              (n.choose k : ℚ) * (n-1 : ℕ) * (n+1-k : ℕ) * eqB
  unfold far
  dsimp [k] at a0 a1 hcross
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact rat_le_cross (by positivity) (by positivity) hcross
private theorem nearStep (n : ℕ) (hn : 40 ≤ n) :
    near n * ((n+1 : ℕ) : ℚ) ≤ near (n+1) * ((n-1 : ℕ) : ℚ) := by
  have h1 : n+1-18 = (n-18)+1 := by omega
  have h2 : n+1-17 = n-16 := by omega
  have eqA : (n.choose 17 : ℚ) * (n+1 : ℕ) =
        ((n+1 : ℕ).choose 17 : ℚ) * (n-16 : ℕ) := by
    rw [← h2]
    exact_mod_cast Nat.choose_mul_succ_eq n 17
  have a0 : (0 : ℚ) < (n.choose 17 : ℚ) := by exact_mod_cast Nat.choose_pos (show 17 ≤ n by omega)
  have a1 : (0 : ℚ) < ((n+1 : ℕ).choose 17 : ℚ) := by exact_mod_cast Nat.choose_pos (show 17 ≤ n+1 by omega)
  have hX : (0 : ℚ) < (n-16 : ℕ) := by exact_mod_cast (show 0 < n-16 by omega)
  have hmetric : ((n+1 : ℕ) : ℚ)^2 * (18 * (n+1-18 : ℕ) + 1) ≤
      19 * (n-1 : ℕ) * (n-16 : ℕ) * (18 * (n-18 : ℕ) + 1) := by
    have hN : (40 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    simp only [h1, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 18 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 16 ≤ n)]
    norm_num only [Nat.cast_ofNat]
    suffices h : 0 ≤ 324*((n : ℚ)-40)^3 + 27198*((n : ℚ)-40)^2 +
        731033*((n : ℚ)-40) + 6362633 by nlinarith only [h]
    have := sub_nonneg.mpr hN
    positivity
  have hscaled := mul_le_mul_of_nonneg_left hmetric
    (show (0 : ℚ) ≤ 2 * 19^(n-18) * (n.choose 17 : ℚ) by positivity)
  unfold near
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply rat_le_cross (by positivity) (by positivity)
  apply (mul_le_mul_iff_left₀ hX).mp
  have hh : (19 : ℚ)^(n+1-18) = 19^(n-18)*19 := by rw [h1, pow_succ]
  rw [hh]
  linear_combination hscaled - 2 * 19^(n-18) * (n+1 : ℕ) *
    (18 * (n+1-18 : ℕ) + 1) * eqA
private theorem propagated (f : ℕ → ℚ) (hbase : (budget 40 : ℚ) ≤ f 40)
    (hstep : ∀ n, 40 ≤ n → f n * ((n+1 : ℕ) : ℚ) ≤ f (n+1) * ((n-1 : ℕ) : ℚ)) :
    ∀ n, 40 ≤ n → (budget n : ℚ) ≤ f n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have hp : (0 : ℚ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
    apply (mul_le_mul_iff_left₀ hp).mp
    exact (budget_step n hn).trans ((mul_le_mul_of_nonneg_right ih (by positivity)).trans (hstep n hn))
theorem far_budget (n ell : ℕ) (hn : 40 ≤ n) (he : ell ≤ 1) :
    (budget n : ℚ) ≤ far n ell := by
  apply propagated (fun n => far n ell) _ (fun m hm => farStep m ell hm he) n hn
  interval_cases ell <;> norm_num [far, budget, K, Nat.choose_eq_factorial_div_factorial (by omega : 8 ≤ 29), Nat.choose_eq_factorial_div_factorial (by omega : 2 ≤ 40), Nat.choose_eq_factorial_div_factorial (by omega : 3 ≤ 40), Nat.choose_eq_factorial_div_factorial (by omega : 3 ≤ 18), Nat.factorial]
theorem near_budget (n : ℕ) (hn : 40 ≤ n) : (budget n : ℚ) ≤ near n :=
  propagated near (by norm_num [near, budget, K, Nat.choose_eq_factorial_div_factorial (by omega : 2 ≤ 40), Nat.choose_eq_factorial_div_factorial (by omega : 17 ≤ 40), Nat.factorial]) nearStep n hn
theorem K_ge (n : ℕ) (hn : 40 ≤ n) : 780 ≤ K n :=
  (show 780 = K 40 by norm_num [K, Nat.choose_two_right]) ▸ Nat.choose_mono 2 hn
theorem near_center_window (n : ℕ) (hn : 40 ≤ n) :
    9*(n-18)+154 ≤ K n/2 := by
  unfold K
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 40+x-18 = x+22 by omega, show 40+x-1 = x+39 by omega]
  nlinarith [Nat.zero_le (x*x)]
private theorem coeff_choose_mono (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n/2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb' ih =>
    exact (ih (by omega)).trans <| Nat.choose_le_succ_of_lt_half_left (by omega)
private theorem coeff_18 (k : ℕ) (h0 : 1 ≤ k) (h1 : k ≤ 17) : 18 ≤ (18 : ℕ).choose k := by
  by_cases h : k ≤ 9
  · simpa only [Nat.choose_one_right] using coeff_choose_mono 18 1 k h0 (by omega)
  · rw [← Nat.choose_symm (by omega : k ≤ 18)]
    simpa only [Nat.choose_one_right] using
      coeff_choose_mono 18 1 (18-k) (by omega) (by omega)
theorem factor_bound (n ell : ℕ) (hn : 40 ≤ n) (he : ell ≤ 8) :
    (2 : ℚ)/(n.choose 17 : ℚ) ≤
      ((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose (2*ell+1) : ℚ) /
        (9 * (n.choose (2*ell+1) : ℚ)) := by
  have h0 : (1 : ℚ) ≤ ((16 : ℕ).choose ell : ℚ) := by
    exact_mod_cast Nat.choose_pos (show ell ≤ 16 by omega)
  have h1 : (18 : ℚ) ≤ ((18 : ℕ).choose (2*ell+1) : ℚ) := by
    exact_mod_cast coeff_18 (2*ell+1) (by omega) (by omega)
  have h2 : (n.choose (2*ell+1) : ℚ) ≤ (n.choose 17 : ℚ) := by
    exact_mod_cast coeff_choose_mono n (2*ell+1) 17 (by omega) (by omega)
  have hpos : (0 : ℚ) < (n.choose (2*ell+1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show 2*ell+1 ≤ n by omega)
  have hpos' : (0 : ℚ) < (n.choose 17 : ℚ) := by
    exact_mod_cast Nat.choose_pos (show 17 ≤ n by omega)
  apply rat_le_cross hpos' (mul_pos (by decide) hpos)
  calc
    _ ≤ 18 * (n.choose 17 : ℚ) := by linarith only [h2]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hpos'.le
      calc
        (18 : ℚ) = 1*18 := by norm_num
        _ ≤ _ := mul_le_mul h0 h1 (by decide) (by linarith only [h0])
theorem far_cells_coefficient_domain (K i : ℕ) (hK : 780 ≤ K)
    (hi : 8 ≤ i) (hi' : i < K-8) :
    let b := min i (K-i-1)
    let b' := min (i+1) (K-i-1)
    8 ≤ b ∧ b+8 ≤ K-153 ∧ 8 ≤ b' ∧ b'+8 ≤ K-153 := by
  dsimp
  rw [min_def, min_def]
  split_ifs <;> omega
theorem near_cells_coefficient_domain (n i : ℕ) (hn : 40 ≤ n)
    (hi : 1 ≤ i) (hi' : i < 8) :
    let j := (K n-9)/2
    let M := K n-153
    j+1 ≤ K n-i-j-1 ∧
    9*(n-18) ≤ j ∧ j+1+9*(n-18) ≤ M := by
  have hk := K_ge n hn
  have hc := near_center_window n hn
  dsimp
  omega
end MO155531.Reserve
end OMA155531Flat_0018

section OMA155531Flat_0019
namespace MO155531.TaggedLower
open Finset
open MO155531.TaggedGrowth MO155531.TaggedRetag MO155531.TaggedCoefficients
private theorem hockey (t b : ℕ) :
    (∑ a ∈ range (b+1), (t+a).choose a) = (t+b+1).choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,ih]
    have h := (Nat.choose_succ_succ (t+b+1) b).symm
    simpa [Nat.succ_eq_add_one, Nat.add_assoc] using h
theorem small_coeff (c : ℕ → ℕ) (hc : ∀ t, 8 ≤ c t) (t b : ℕ) (hb : b ≤ 8) :
    series c (t+1) b=(t+b).choose b := by
  induction t generalizing b with
  | zero =>
    simp only [Nat.zero_add,Nat.choose_self]
    change (∑ j ∈ range (c 0+1), term (fun b => if b=0 then 1 else 0) j b) = 1
    have h : ∀ j, term (fun b => if b=0 then 1 else 0) j b = if b=j then 1 else 0 := by
      intro j
      unfold term
      by_cases hj : j≤b
      · simp [hj,show b-j=0 ↔ b=j by omega]
      · simp [hj,show b≠j by omega]
    simp [h,show b<c 0+1 by have := hc 0; omega]
  | succ t ih =>
    change (∑ j ∈ range (c (t+1)+1), term (series c (t+1)) j b) = _
    have he : (∑ j ∈ range (c (t+1)+1), term (series c (t+1)) j b) =
      ∑ j ∈ range (b+1), term (series c (t+1)) j b := by
      symm
      apply sum_subset (range_mono (by have := hc (t+1); omega))
      intro j _ hj
      unfold term
      rw [if_neg (by simpa only [mem_range, Nat.lt_succ_iff] using hj)]
    rw [he]
    calc
      _ = ∑ j ∈ range (b+1), (t+(b-j)).choose (b-j) := by
        apply sum_congr rfl; intro j hj
        have hj := mem_range.mp hj
        rw [term,if_pos (by omega),ih _ (by omega)]
      _ = ∑ j ∈ range (b+1), (t+j).choose j := by
        simpa only [Nat.add_sub_cancel] using
          (sum_range_reflect (fun j => (t+j).choose j) (b+1))
      _ = _ := by rw [hockey,show t+b+1=t+1+b by omega]
theorem coeff_as_series (n b : ℕ) :
    coeff n b=series (fun j => 18+j) (n-18) b :=
  full_count_series 18 (n-18) b
theorem far_coeff (n b : ℕ) (hn : 40 ≤ n) (hb : 8 ≤ b) (hW : b+8 ≤ K n-K 18) :
    (n-11).choose 8 ≤ coeff n b := by
  have h := series_centered (fun j => 18+j) (n-18)
  rw [full_width 18 (n-18), show 18+(n-18)=n by omega] at h
  have hmon := h.mono 8 b hb (by omega)
  have h8 := small_coeff (fun j => 18+j) (by omega) (n-19) 8 (by decide)
  rw [show n-19+1=n-18 by omega, show n-19+8=n-11 by omega] at h8
  rw [coeff_as_series, ← h8]
  exact hmon
theorem near_coeff (n b : ℕ) (hn : 40 ≤ n) (hb : 9*(n-18) ≤ b)
    (hW : b+9*(n-18) ≤ K n-K 18) :
    19^(n-18) ≤ (18*(n-18)+1)*coeff n b := by
  let t := n-18
  have hh := series_centered (fun j => 18+j) t
  rw [full_width 18 t,show 18+t=n by dsimp [t]; omega] at hh
  have h₁ := hh.mono (9*t) b hb (by omega)
  have h₂ := series_mono_cap (show ∀ j, (fun _ => 18) j ≤ (fun j => 18+j) j from by simp)
    t (9*t)
  have h₃ := midpoint_bound t
  rw [coeff_as_series]
  exact h₃.trans (Nat.mul_le_mul_left _ (h₂.trans h₁))
private theorem exactTag_factor (n ell b : ℕ) :
    exactTag n ell b =
    (((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose (2*ell+1) : ℚ) /
      (9*(n.choose (2*ell+1) : ℚ))) * (coeff n b : ℚ) := by
  unfold exactTag
  ring
theorem far_abundance (n ell b : ℕ) (hn : 40 ≤ n) (he : ell≤1)
    (hb : 8≤b) (hW : b+8 ≤ K n-K 18) : (Reserve.budget n : ℚ) ≤ exactTag n ell b := by
  have hc : ((n-11).choose 8 : ℚ) ≤ (coeff n b : ℚ) := by exact_mod_cast far_coeff n b hn hb hW
  apply (Reserve.far_budget n ell hn he).trans
  rw [exactTag_factor]
  unfold Reserve.far
  have hd : (0 : ℚ) ≤ 9*(n.choose (2*ell+1) : ℚ) := mul_nonneg (by decide) (Nat.cast_nonneg _)
  calc
    _ = (((16 : ℕ).choose ell : ℚ) * ((18 : ℕ).choose (2*ell+1) : ℚ) /
      (9*(n.choose (2*ell+1) : ℚ))) * ((n-11).choose 8 : ℚ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hd)
theorem near_abundance (n ell b : ℕ) (hn : 40 ≤ n) (he : ell≤8)
    (hb : 9*(n-18)≤b) (hW : b+9*(n-18) ≤ K n-K 18) :
    (Reserve.budget n : ℚ) ≤ exactTag n ell b := by
  have hc₀ := near_coeff n b hn hb hW
  have hc₁ : (19 : ℚ)^(n-18) ≤ (18*((n-18 : ℕ) : ℚ)+1)*(coeff n b : ℚ) := by exact_mod_cast hc₀
  have hp : (0 : ℚ) < 18*((n-18 : ℕ) : ℚ)+1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by decide) (Nat.cast_nonneg _)) (by decide)
  have hc : (19 : ℚ)^(n-18)/(18*((n-18 : ℕ) : ℚ)+1) ≤ (coeff n b : ℚ) := by
    apply (div_le_iff₀ hp).2
    rw [mul_comm]
    exact hc₁
  apply (Reserve.near_budget n hn).trans
  rw [exactTag_factor]
  unfold Reserve.near
  calc
    _ = ((2 : ℚ)/(n.choose 17 : ℚ)) * ((19 : ℚ)^(n-18)/(18*((n-18 : ℕ) : ℚ)+1)) := by
      symm
      rw [div_mul_div_comm]
    _ ≤ _ := mul_le_mul (Reserve.factor_bound n ell hn he) hc
      (div_nonneg (pow_nonneg (by decide) _) hp.le)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (by decide) (Nat.cast_nonneg _)))
end MO155531.TaggedLower
end OMA155531Flat_0019

section OMA155531Flat_0020
namespace MO155531Repair
open Finset
def atom (i k : ℕ) : ℤ := if i = k then 1 else 0
def prefixWeight (z : ℕ → ℤ) (j : ℕ) : ℤ := ∑ i ∈ range j, z i
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
def total (t : Triple) : ℕ := t.a + t.b + t.c
def bounded (t : Triple) (W : ℕ) : Prop := t.a ≤ W ∧ t.b ≤ W ∧ t.c ≤ W
def inc (t : Triple) (k : ℕ) : ℤ := atom t.a k + atom t.b k + atom t.c k
private theorem prefix_succ (z : ℕ → ℤ) (i : ℕ) :
    prefixWeight z (i+1) = prefixWeight z i + z i := Finset.sum_range_succ _ _
private theorem prefix_zero (z : ℕ → ℤ) : prefixWeight z 0 = 0 := by
  simp [prefixWeight]
theorem sum_prefix_moment (z : ℕ → ℤ) (W : ℕ) :
    (∑ i ∈ range W, prefixWeight z (i+1)) =
      (W : ℤ) * prefixWeight z (W+1) - ∑ i ∈ range (W+1), (i : ℤ) * z i := by
  induction W with
  | zero => simp
  | succ W ih =>
      rw [Finset.sum_range_succ, ih, prefix_succ z (W+1),
          Finset.sum_range_succ (f := fun i : ℕ => (i : ℤ) * z i) (W+1)]
      push_cast
      ring
private theorem sum_mul_atom (f : ℕ → ℤ) (m k : ℕ) :
    (∑ i ∈ range m, f i * atom i k) = if k < m then f k else 0 := by
  simp [atom, mul_ite]
theorem centered_telescoping (z : ℕ → ℤ) (W k : ℕ)
    (hs : prefixWeight z (W+1) = 0) (hk : k ≤ W) :
    (∑ i ∈ range W, prefixWeight z (i+1) * (atom i k - atom (i+1) k)) = z k := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h₁ : (∑ i ∈ range W, prefixWeight z (i+1) * atom i k) = prefixWeight z (k+1) := by
    rw [sum_mul_atom]
    split_ifs with h
    · rfl
    · have he : k = W := by omega
      rw [he, hs]
  have h₂ : (∑ i ∈ range W, prefixWeight z (i+1) * atom (i+1) k) = prefixWeight z k := by
    have h := sum_mul_atom (prefixWeight z) (W+1) k
    rw [if_pos (by omega), Finset.sum_range_succ', prefix_zero, zero_mul, add_zero] at h
    exact h
  rw [h₁, h₂, prefix_succ]
  ring
theorem inc_nonneg (t : Triple) (k : ℕ) : 0 ≤ inc t k := by
  unfold inc atom
  split_ifs <;> omega
theorem inc_sum (t : Triple) (W : ℕ) (ht : bounded t W) :
    (∑ k ∈ range (W+1), inc t k) = 3 := by
  obtain ⟨ha,hb,hc⟩ := ht
  unfold inc
  simp only [Finset.sum_add_distrib, atom, Finset.sum_ite_eq, mem_range,
    Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb, Nat.lt_succ_of_le hc, if_true]
  norm_num
theorem inc_moment (t : Triple) (W : ℕ) (ht : bounded t W) :
    (∑ k ∈ range (W+1), (k : ℤ) * inc t k) = (total t : ℤ) := by
  obtain ⟨ha,hb,hc⟩ := ht
  unfold inc total
  simp only [mul_add, Finset.sum_add_distrib, atom, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_range, Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb,
    Nat.lt_succ_of_le hc, if_true, Nat.cast_add]
end MO155531Repair
end OMA155531Flat_0020

section OMA155531Flat_0021
namespace MO155531.IntegerRepair
open Finset MO155531Repair
theorem roundRow {I : Type*} (s : Finset I) (f : I → ℚ) (N : ℤ)
    (hpos : ∀ i ∈ s, 0 ≤ f i) (hsum : ∑ i ∈ s, f i = (N : ℚ)) :
    ∃ g : I → ℤ, (∀ i ∈ s, 0 ≤ g i) ∧ (∑ i ∈ s, g i) = N ∧
      ∀ i ∈ s, |(g i : ℚ) - f i| < 1 := by
  classical
  let a : I → ℤ := fun i => ⌊f i⌋
  let r : I → ℚ := fun i => f i - a i
  let P := s.filter (fun i => 0 < r i)
  let u : ℤ := N - ∑ i ∈ s, a i
  have ha : ∀ i ∈ s, 0 ≤ a i := fun i hi => Int.floor_nonneg.mpr (hpos i hi)
  have hr : ∀ i, 0 ≤ r i ∧ r i < 1 := by
    intro i
    dsimp [r, a]
    constructor
    · exact sub_nonneg.mpr (Int.floor_le _)
    · exact Int.fract_lt_one _
  have hu : (u : ℚ) = ∑ i ∈ s, r i := by
    simp [u, r, sum_sub_distrib, hsum]
  have huh : 0 ≤ u := by
    exact_mod_cast hu ▸ (Finset.sum_nonneg fun i _ => (hr i).1)
  have hcard : u.toNat ≤ P.card := by
    have hQ : (u : ℚ) ≤ (P.card : ℚ) := calc
      _ = ∑ i ∈ s, r i := hu
      _ = ∑ i ∈ P, r i := by
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        split_ifs with hi
        · rfl
        · exact le_antisymm (le_of_not_gt hi) (hr i).1
      _ ≤ ∑ _i ∈ P, (1 : ℚ) := sum_le_sum fun i _ => (hr i).2.le
      _ = _ := by simp
    have h : ((u.toNat : ℤ) : ℚ) = (u : ℚ) := by rw [Int.toNat_of_nonneg huh]
    exact_mod_cast h ▸ hQ
  obtain ⟨T, hTP, hT⟩ := exists_subset_card_eq hcard
  have hTs : T ⊆ s := hTP.trans (filter_subset _ _)
  let g : I → ℤ := fun i => a i + if i ∈ T then 1 else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi
    have hai := ha i hi
    unfold g
    split_ifs <;> omega
  · have hTsum : (∑ i ∈ s, if i ∈ T then (1 : ℤ) else 0) = (T.card : ℤ) := by
      rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTs]
      simp
    unfold g
    rw [sum_add_distrib, hTsum, hT, Int.toNat_of_nonneg huh]
    simp [u]
  · intro i hi
    have hri := hr i
    simp only [g, Int.cast_add, abs_lt]
    split_ifs with hmem
    · have hP := (mem_filter.mp (hTP hmem)).2
      push_cast
      dsimp [r] at hP hri
      constructor <;> linarith
    · push_cast
      dsimp [r] at hri
      constructor <;> linarith
def parent (j i : ℕ) : ℕ := if i < 8 then j else 0
def delta (i k : ℕ) : ℤ := atom i k - atom (i+1) k
def edges (W : ℕ) : Finset ℕ := (range W).erase 0
def small : Finset ℕ := Ico 1 8
def left (K j i : ℕ) : Triple := ⟨i,parent j i+1,K-i-parent j i-1⟩
def right (K j i : ℕ) : Triple := ⟨i+1,parent j i,K-i-parent j i-1⟩
theorem exchange_delta (K j i k : ℕ) :
    inc (left K j i) k - inc (right K j i) k = delta i k - delta (parent j i) k := by
  unfold inc left right delta
  ring
theorem valid_designated (K i : ℕ) (hK : 780 ≤ K) (hi : i ∈ edges (K-8)) :
    bounded (left K ((K-9)/2) i) (K-8) ∧ total (left K ((K-9)/2) i) = K ∧
    bounded (right K ((K-9)/2) i) (K-8) ∧ total (right K ((K-9)/2) i) = K := by
  have hi' := mem_erase.mp hi
  have hiW := mem_range.mp hi'.2
  unfold left right total bounded parent
  split_ifs <;> dsimp <;> omega
def treeCoefficient (z : ℕ → ℤ) (j i : ℕ) : ℤ :=
  prefixWeight z (i+1) + if i = j then ∑ a ∈ small, prefixWeight z (a+1) else 0
private theorem tree_linear (W j : ℕ) (c D : ℕ → ℤ) (hj : 8 ≤ j) (hjW : j < W) :
    (∑ i ∈ edges W, (c i + if i = j then ∑ a ∈ small, c a else 0) *
       (D i - D (parent j i))) = ∑ i ∈ edges W, c i * (D i - D 0) := by
  classical
  have hjJ : j ∈ edges W := mem_erase.mpr ⟨by omega, mem_range.mpr hjW⟩
  have hsmall : (edges W).filter (fun i => i < 8) = small := by
    ext i
    simp only [mem_filter, edges, mem_erase, mem_range, small, mem_Ico]
    omega
  calc
    _ = (∑ i ∈ edges W, c i * (D i - D (parent j i))) +
        (∑ a ∈ small, c a) * (D j - D 0) := by
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', hjJ, if_true, parent, if_neg (not_lt.mpr hj)]
    _ = (∑ i ∈ edges W, (c i * (D i - D 0) +
            if i < 8 then c i * (D 0 - D j) else 0)) +
        (∑ a ∈ small, c a) * (D j - D 0) := by
      congr 1
      apply sum_congr rfl
      intro i _
      unfold parent
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, hsmall, ← sum_mul]
      ring
theorem tree_repair_identity (z : ℕ → ℤ) (K W j k : ℕ)
    (hj : 8 ≤ j) (hjW : j < W) (hk : k ≤ W)
    (hs : prefixWeight z (W+1) = 0)
    (hm : ∑ i ∈ range (W+1), (i : ℤ)*z i = 0) :
    (∑ i ∈ edges W, treeCoefficient z j i *
        (inc (left K j i) k - inc (right K j i) k)) = z k := by
  simp only [treeCoefficient, exchange_delta]
  rw [tree_linear W j (fun i => prefixWeight z (i+1)) (fun i => delta i k) hj hjW]
  have hb : (∑ i ∈ range W, prefixWeight z (i+1)) = 0 := by
    rw [sum_prefix_moment, hs, hm]
    simp
  have ht := centered_telescoping z W k hs hk
  have h0 : 0 ∈ range W := mem_range.mpr (by omega)
  calc
    _ = ∑ i ∈ range W, prefixWeight z (i+1) * (delta i k - delta 0 k) := by
      unfold edges
      rw [← sum_erase_add _ _ h0, sub_self, mul_zero, add_zero]
    _ = _ := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hb, zero_mul, sub_zero]
      exact ht
theorem tree_repair_bound (z : ℕ → ℤ) (W j : ℕ) (B : ℤ) (hjW : 8 ≤ W)
    (_hB : 0 ≤ B) (hc : ∀ i < W, -B ≤ prefixWeight z (i+1) ∧ prefixWeight z (i+1) ≤ B)
    {i : ℕ} (hi : i ∈ edges W) :
    -(8*B) ≤ treeCoefficient z j i ∧ treeCoefficient z j i ≤ 8*B := by
  have hci := hc i (mem_range.mp (mem_erase.mp hi).2)
  have ha : ∀ a ∈ small, a < W := fun a ha => by
    have hh := (mem_Ico.mp ha).2
    omega
  have hlow := sum_le_sum (s := small) fun a ha' => (hc a (ha a ha')).1
  have hhigh := sum_le_sum (s := small) fun a ha' => (hc a (ha a ha')).2
  have hcard : small.card = 7 := by decide
  simp only [sum_const, hcard, nsmul_eq_mul] at hlow hhigh
  unfold treeCoefficient
  split_ifs <;> constructor <;> omega
def reserveHistogram (K W j : ℕ) (p m : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ edges W, ((p i : ℤ) * inc (left K j i) k + (m i : ℤ) * inc (right K j i) k)
theorem tree_repair (z : ℕ → ℤ) (K W j B : ℕ) (hj : 8 ≤ j) (hjW : j < W)
    (hs : prefixWeight z (W+1) = 0) (hm : ∑ i ∈ range (W+1), (i : ℤ)*z i = 0)
    (hc : ∀ i < W, -(B : ℤ) ≤ prefixWeight z (i+1) ∧ prefixWeight z (i+1) ≤ B) :
    ∃ p m : ℕ → ℕ, ∀ k ≤ W,
      reserveHistogram K W j p m k =
      reserveHistogram K W j (fun _ => 8*B) (fun _ => 8*B) k + z k := by
  let a : ℕ → ℤ := treeCoefficient z j
  let R : ℤ := 8*(B : ℤ)
  let p : ℕ → ℕ := fun i => (R+a i).toNat
  let m : ℕ → ℕ := fun i => (R-a i).toNat
  refine ⟨p,m,fun k hk => ?_⟩
  rw [← tree_repair_identity z K W j k hj hjW hk hs hm]
  unfold reserveHistogram
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hb := tree_repair_bound z W j B (by omega) (by positivity) hc hi
  have hp : (p i : ℤ) = R+a i := Int.toNat_of_nonneg (by dsimp [R,a]; omega)
  have hm' : (m i : ℤ) = R-a i := Int.toNat_of_nonneg (by dsimp [R,a]; omega)
  rw [hp, hm']
  dsimp [R,a]
  ring
theorem sparseConic {I L : Type*} [Fintype L] (s : Finset I)
    (v : I → L → ℚ) (f : I → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∃ T : Finset (L → ℚ), ↑T ⊆ Set.range v ∧ T.card ≤ Fintype.card L + 1 ∧
      ∃ g : (L → ℚ) → ℚ, (∀ x ∈ T, 0 ≤ g x) ∧
        ∑ x ∈ T, g x • x = ∑ i ∈ s, f i • v i := by
  classical
  let a : ℚ := ∑ i ∈ s, f i
  have ha : 0 ≤ a := sum_nonneg hf
  rcases ha.eq_or_lt with ha₀ | hapos
  · refine ⟨∅, by simp, by simp, fun _ => 0, by simp, ?_⟩
    rw [show (∑ i ∈ s, f i • v i) = 0 by
      apply sum_eq_zero
      have hh : ∑ i ∈ s, f i = 0 := ha₀.symm
      intro i hi
      have hfi := single_le_sum hf hi
      rw [hh] at hfi
      rw [le_antisymm hfi (hf i hi), zero_smul]]
    simp
  · let x : L → ℚ := s.centerMass f v
    have hx : x ∈ convexHull ℚ (Set.range v) :=
      s.centerMass_mem_convexHull hf hapos (fun i _ => Set.mem_range_self i)
    let T := Caratheodory.minCardFinsetOfMemConvexHull hx
    have hT : ↑T ⊆ Set.range v := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
    have hTi := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
    have hTc : T.card ≤ Fintype.card L+1 := by
      have h := hTi.card_le_finrank_succ
      apply (show T.card ≤ Module.finrank ℚ (vectorSpan ℚ (Set.range ((↑) : T → L → ℚ))) + 1 by
        simpa only [Fintype.card_coe] using h).trans
      apply Nat.add_le_add_right
      simpa only [Module.finrank_pi, Module.finrank_self] using
        (Submodule.finrank_le (vectorSpan ℚ (Set.range ((↑) : T → L → ℚ))))
    have hxT : x ∈ convexHull ℚ (↑T : Set (L → ℚ)) :=
      Caratheodory.mem_minCardFinsetOfMemConvexHull hx
    simp only [T.convexHull_eq, Set.mem_ofPred_eq] at hxT
    obtain ⟨q, hq, hqsum, hqcenter⟩ := hxT
    refine ⟨T,hT,hTc,fun y => a*q y,fun y hy => mul_nonneg ha (hq y hy),?_⟩
    have hqsum' : (∑ y ∈ T, q y • y) = x := by
      simpa [Finset.centerMass, hqsum] using hqcenter
    calc
      _ = a • ∑ y ∈ T, q y • y := by simp [Finset.smul_sum, mul_smul]
      _ = a • x := by rw [hqsum']
      _ = _ := by
        change a • (a⁻¹ • ∑ i ∈ s, f i • v i) = _
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hapos), one_smul]
theorem roundGroups {I J : Type*} [DecidableEq J] (s : Finset I) (group : I → J) (f : I → ℚ) (N : J → ℤ)
    (hpos : ∀ i ∈ s, 0 ≤ f i) (hsum : ∀ j, ∑ i ∈ s with group i = j, f i = (N j : ℚ)) :
    ∃ g : I → ℤ, (∀ i ∈ s, 0 ≤ g i) ∧
      (∀ j, ∑ i ∈ s with group i = j, g i = N j) ∧
      ∀ i ∈ s, |(g i : ℚ) - f i| < 1 := by
  classical
  have hall : ∀ j, ∃ g : I → ℤ,
      (∀ i ∈ s.filter (fun i => group i = j), 0 ≤ g i) ∧
      (∑ i ∈ s.filter (fun i => group i = j), g i) = N j ∧
      ∀ i ∈ s.filter (fun i => group i = j), |(g i : ℚ)-f i| < 1 :=
    fun j => roundRow _ f (N j) (fun i hi => hpos i (mem_filter.mp hi).1) (hsum j)
  choose g₀ hg₀ htot hnear using hall
  let g : I → ℤ := fun i => g₀ (group i) i
  refine ⟨g, fun i hi => hg₀ (group i) i (mem_filter.mpr ⟨hi,rfl⟩), ?_,
    fun i hi => hnear (group i) i (mem_filter.mpr ⟨hi,rfl⟩)⟩
  intro j
  rw [← htot j]
  apply sum_congr rfl
  intro i hi
  simp only [g, (mem_filter.mp hi).2]
theorem prefix_bound_of_errors (W : ℕ) (z : ℕ → ℤ) (a r e : ℕ → ℚ) (L E : ℕ)
    (hpos_a : ∀ i ≤ W, 0 ≤ a i) (hpos_r : ∀ i ≤ W, 0 ≤ r i)
    (ha : ∑ i ∈ range (W+1), a i ≤ (L : ℚ))
    (hr : ∑ i ∈ range (W+1), r i ≤ (L : ℚ))
    (he : ∑ i ∈ range (W+1), |e i| ≤ (E : ℚ))
    (hz : ∀ i ≤ W, (z i : ℚ) = r i-a i+e i)
    (j : ℕ) (hj : j ≤ W+1) :
    -((L+E : ℕ) : ℤ) ≤ prefixWeight z j ∧ prefixWeight z j ≤ ((L+E : ℕ) : ℤ) := by
  have hm (f : ℕ → ℚ) (hp : ∀ i ≤ W, 0 ≤ f i) :
      0 ≤ ∑ i ∈ range j, f i ∧ (∑ i ∈ range j, f i) ≤ ∑ i ∈ range (W+1), f i := by
    constructor
    · exact sum_nonneg fun i hi => hp i (by have := mem_range.mp hi; omega)
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hj)
        (fun i hi _ => hp i (by have := mem_range.mp hi; omega))
  have ha' := hm a hpos_a
  have hr' := hm r hpos_r
  have he' := (hm (fun i => |e i|) (fun i _ => abs_nonneg _)).2.trans he
  have he'' : |∑ i ∈ range j, e i| ≤ (E : ℚ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans he'
  have hc : (prefixWeight z j : ℚ) =
        (∑ i ∈ range j, r i) - (∑ i ∈ range j, a i) + ∑ i ∈ range j, e i := by
    simp only [prefixWeight, Int.cast_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => hz i (by have := mem_range.mp hi; omega)
  have hn : -((L+E : ℕ) : ℚ) ≤ (prefixWeight z j : ℚ) := by
    have hh := (abs_le.mp he'').1
    push_cast
    linarith only [hh,hc,hr'.1,ha'.2,ha]
  have hp : (prefixWeight z j : ℚ) ≤ ((L+E : ℕ) : ℚ) := by
    have hh := (abs_le.mp he'').2
    push_cast
    linarith only [hh,hc,ha'.1,hr'.2,hr]
  exact ⟨by exact_mod_cast hn, by exact_mod_cast hp⟩
theorem repair_from_bounded_errors (W K j L E : ℕ) (z : ℕ → ℤ)
    (a r e : ℕ → ℚ) (hj : 8 ≤ j) (hjW : j < W)
    (hs : prefixWeight z (W+1) = 0)
    (hm : ∑ i ∈ range (W+1), (i : ℤ)*z i = 0)
    (hpos_a : ∀ i ≤ W, 0 ≤ a i) (hpos_r : ∀ i ≤ W, 0 ≤ r i)
    (ha : ∑ i ∈ range (W+1), a i ≤ (L : ℚ))
    (hr : ∑ i ∈ range (W+1), r i ≤ (L : ℚ))
    (he : ∑ i ∈ range (W+1), |e i| ≤ (E : ℚ))
    (hz : ∀ i ≤ W, (z i : ℚ) = r i-a i+e i) :
    ∃ p m : ℕ → ℕ, ∀ k ≤ W,
      reserveHistogram K W j p m k = reserveHistogram K W j
        (fun _ => 8*(L+E)) (fun _ => 8*(L+E)) k + z k :=
  tree_repair z K W j (L+E) hj hjW hs hm fun i hi =>
    prefix_bound_of_errors W z a r e L E hpos_a hpos_r ha hr he hz _ (by omega)
abbrev HCell := Fin 8 × Fin 4
def highSupport : Finset HCell := univ.filter (fun h => 2*h.2.val ≤ h.1.val)
def highCell (K : ℕ) (h : HCell) : Triple := ⟨h.2.val,h.1.val-h.2.val,K-h.1.val⟩
def lowInc (h : HCell) (k : ℕ) : ℚ :=
  (atom h.2.val k : ℚ) + (atom (h.1.val-h.2.val) k : ℚ)
theorem count_high : highSupport.card = 20 := by decide
theorem high_classification (K : ℕ) (hK : 780 ≤ K) (t : Triple)
    (hsorted : t.a ≤ t.b ∧ t.b ≤ t.c) (hvalid : total t = K)
    (hhigh : K-8 < t.c) :
    ∃ h ∈ highSupport, highCell K h = t := by
  unfold total at hvalid
  have hS : K-t.c < 8 := by omega
  have hA : t.a < 4 := by omega
  refine ⟨(⟨K-t.c,hS⟩,⟨t.a,hA⟩), ?_, ?_⟩
  · simp only [highSupport, mem_filter, mem_univ, true_and]
    omega
  · rcases t with ⟨a,b,c⟩
    simp only [highCell, Triple.mk.injEq]
    constructor
    · trivial
    · dsimp at *
      omega
private theorem lowInc_mass (K : ℕ) (hK : 780 ≤ K) (h : HCell) :
    (∑ k ∈ range (K-8+1), lowInc h k) = 2 := by
  have ha : h.2.val < K-8+1 := by have := h.2.isLt; omega
  have hb : h.1.val-h.2.val < K-8+1 := by have := h.1.isLt; omega
  simp only [lowInc, sum_add_distrib, atom, Int.cast_ite, Int.cast_one, Int.cast_zero,
    sum_ite_eq, mem_range, ha, hb, if_true]
  norm_num
private theorem lowInc_moment (K : ℕ) (hK : 780 ≤ K) (h : HCell) (hh : h ∈ highSupport) :
    (∑ k ∈ range (K-8+1), (k : ℚ)*lowInc h k) = (h.1.val : ℚ) := by
  have ha : h.2.val < K-8+1 := by have := h.2.isLt; omega
  have hb : h.1.val-h.2.val < K-8+1 := by have := h.1.isLt; omega
  have hab : h.2.val ≤ h.1.val := by
    have hm := (mem_filter.mp hh).2
    omega
  simp only [lowInc, mul_add, sum_add_distrib, atom, Int.cast_ite, Int.cast_one, Int.cast_zero,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, ha, hb, if_true]
  exact_mod_cast (show h.2.val+(h.1.val-h.2.val)=h.1.val by omega)
theorem round_high (K : ℕ) (hK : 780 ≤ K) (f : HCell → ℚ) (N : Fin 8 → ℤ)
    (hf : ∀ h ∈ highSupport, 0 ≤ f h)
    (hs : ∀ s, ∑ h ∈ highSupport with h.1=s, f h = (N s : ℚ)) :
    ∃ g : HCell → ℤ, (∀ h ∈ highSupport, 0 ≤ g h) ∧
      (∀ s, ∑ h ∈ highSupport with h.1=s, g h = N s) ∧
      let e := fun k => ∑ h ∈ highSupport, (f h - (g h : ℚ))*lowInc h k
      (∑ k ∈ range (K-8+1), e k) = 0 ∧
      (∑ k ∈ range (K-8+1), (k : ℚ)*e k) = 0 ∧
      (∑ k ∈ range (K-8+1), |e k|) ≤ 40 := by
  obtain ⟨g,hg,hgs,hge⟩ := roundGroups highSupport Prod.fst f N hf hs
  refine ⟨g,hg,hgs,?_⟩
  let d : HCell → ℚ := fun h => f h - (g h : ℚ)
  have hrow : ∀ s : Fin 8, (∑ h ∈ highSupport with h.1=s, d h) = 0 := by
    intro s
    simp only [d, sum_sub_distrib, ← Int.cast_sum, hgs, hs, sub_self]
  change (∑ k ∈ range (K-8+1), ∑ h ∈ highSupport, d h * lowInc h k) = 0 ∧
    (∑ k ∈ range (K-8+1), (k : ℚ)*(∑ h ∈ highSupport, d h * lowInc h k)) = 0 ∧
    (∑ k ∈ range (K-8+1), |∑ h ∈ highSupport, d h * lowInc h k|) ≤ 40
  refine ⟨?_,?_,?_⟩
  · rw [sum_comm]
    simp only [← mul_sum, lowInc_mass K hK, ← sum_mul]
    rw [← sum_fiberwise highSupport Prod.fst d]
    simp [hrow]
  · simp only [mul_sum]
    rw [sum_comm]
    have halg : ∀ h ∈ highSupport,
          (∑ k ∈ range (K-8+1), (k : ℚ)*(d h * lowInc h k)) = (h.1.val : ℚ)*d h := by
      intro h hh
      calc
        _ = ∑ k ∈ range (K-8+1), d h *((k : ℚ)*lowInc h k) := by
          apply sum_congr rfl
          intro k _
          ring
        _ = _ := by rw [← mul_sum, lowInc_moment K hK h hh, mul_comm]
    rw [sum_congr rfl halg, ← sum_fiberwise highSupport Prod.fst (fun h => (h.1.val : ℚ)*d h)]
    apply sum_eq_zero
    intro s _
    have hall : (∑ h ∈ highSupport with h.1=s, (h.1.val : ℚ)*d h) =
        ∑ h ∈ highSupport with h.1=s, (s.val : ℚ)*d h :=
      sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]
    rw [hall, ← mul_sum, hrow, mul_zero]
  · calc
      _ ≤ ∑ k ∈ range (K-8+1), ∑ h ∈ highSupport, |d h * lowInc h k| :=
        sum_le_sum fun k _ => abs_sum_le_sum_abs _ _
      _ = ∑ h ∈ highSupport, |d h| * 2 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro h _
        simp only [abs_mul]
        have hn : ∀ k, |lowInc h k| = lowInc h k := by
          intro k
          apply abs_of_nonneg
          unfold lowInc atom
          split_ifs <;> positivity
        rw [show (∑ k ∈ range (K-8+1), |d h| * |lowInc h k|) =
              ∑ k ∈ range (K-8+1), |d h| * lowInc h k by simp only [hn],
            ← mul_sum, lowInc_mass K hK]
      _ ≤ ∑ _h ∈ highSupport, (2 : ℚ) := by
        apply sum_le_sum
        intro h hh
        have hd : |d h| < 1 := by
          dsimp [d]
          rw [abs_sub_comm]
          exact hge h hh
        linarith only [hd]
      _ = _ := by norm_num [count_high]
def balanced (K : ℕ) : Triple := ⟨K/3,(K+1)/3,(K+2)/3⟩
theorem balanced_valid (K : ℕ) (hK : 780 ≤ K) :
    bounded (balanced K) (K-8) ∧ total (balanced K) = K := by
  simp only [balanced, bounded, total]
  omega
theorem finish_integer_lift {I : Type*} (K : ℕ) (hK : 780 ≤ K)
    (t : I → Triple) (T : Finset I) (f : I → ℚ) (w : ℕ → ℤ) (e : ℕ → ℚ)
    (ht : ∀ i ∈ T, bounded (t i) (K-8) ∧ total (t i) = K)
    (hT : T.card ≤ K+1)
    (hdiv : 3 ∣ prefixWeight w (K-8+1))
    (he0 : ∑ k ∈ range (K-8+1), e k = 0)
    (he1 : ∑ k ∈ range (K-8+1), (k : ℚ)*e k = 0)
    (heb : ∑ k ∈ range (K-8+1), |e k| ≤ 40)
    (hw : ∀ k ≤ K-8, (w k : ℚ) =
      (∑ i ∈ T, Int.fract (f i) * (inc (t i) k : ℚ)) + e k) :
    ∃ q : ℕ, ∃ p m : ℕ → ℕ, ∀ k ≤ K-8,
      reserveHistogram K (K-8) ((K-9)/2) p m k + (q : ℤ)*inc (balanced K) k =
      reserveHistogram K (K-8) ((K-9)/2)
        (fun _ => 8*(3*(K+1)+40)) (fun _ => 8*(3*(K+1)+40)) k + w k := by
  let W := K-8
  let j := (K-9)/2
  let r : ℕ → ℚ := fun k => ∑ i ∈ T, Int.fract (f i) * (inc (t i) k : ℚ)
  let Q : ℚ := ∑ i ∈ T, Int.fract (f i)
  have hC0 (i : I) (hi : i ∈ T) : (∑ k ∈ range (W+1), (inc (t i) k : ℚ)) = 3 := by
    exact_mod_cast inc_sum (t i) W (ht i hi).1
  have hC1 (i : I) (hi : i ∈ T) :
      (∑ k ∈ range (W+1), (k : ℚ)*(inc (t i) k : ℚ)) = (K : ℚ) := by
    exact_mod_cast (inc_moment (t i) W (ht i hi).1).trans (by rw [(ht i hi).2])
  have hr0 : ∑ k ∈ range (W+1), r k = 3*Q := by
    dsimp [r,Q]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_congr rfl (fun i hi => by rw [hC0 i hi]), ← sum_mul, mul_comm]
  have hr1 : ∑ k ∈ range (W+1), (k : ℚ)*r k = (K : ℚ)*Q := by
    dsimp [r,Q]
    simp only [mul_sum]
    rw [sum_comm]
    have hh : ∀ i ∈ T, (∑ k ∈ range (W+1), (k : ℚ)*(Int.fract (f i)*(inc (t i) k : ℚ))) =
         Int.fract (f i)*(K : ℚ) := by
      intro i hi
      calc
        _ = ∑ k ∈ range (W+1), Int.fract (f i)*((k : ℚ)*(inc (t i) k : ℚ)) := by
          apply sum_congr rfl
          intro k _
          ring
        _ = _ := by rw [← mul_sum, hC1 i hi]
    rw [sum_congr rfl hh, ← sum_mul, ← mul_sum]
    ring
  have hQpos : 0 ≤ Q := sum_nonneg (fun i _ => Int.fract_nonneg _)
  have hQle : Q ≤ (K+1 : ℕ) := calc
    Q ≤ ∑ _i ∈ T, (1 : ℚ) := sum_le_sum fun i _ => (Int.fract_lt_one (f i)).le
    _ ≤ _ := by simpa using (show (T.card : ℚ) ≤ ((K+1 : ℕ) : ℚ) by exact_mod_cast hT)
  obtain ⟨qz,hqz⟩ := hdiv
  have hQr : (qz : ℚ) = Q := by
    have hcast : (prefixWeight w (W+1) : ℚ) = 3*(qz : ℚ) := by exact_mod_cast hqz
    have hcast' : (prefixWeight w (W+1) : ℚ) = 3*Q := by
      simp only [prefixWeight, Int.cast_sum]
      rw [sum_congr rfl (fun k hk => hw k (by have := mem_range.mp hk; omega)),
        sum_add_distrib, hr0, he0, add_zero]
    linarith only [hcast, hcast']
  have hqzpos : 0 ≤ qz := by exact_mod_cast (show 0 ≤ (qz : ℚ) by rw [hQr]; exact hQpos)
  let q : ℕ := qz.toNat
  have hq_int : (q : ℤ) = qz := Int.toNat_of_nonneg hqzpos
  have hq_Q : (q : ℚ) = Q := by exact_mod_cast (show ((q : ℤ) : ℚ) = Q by rw [hq_int,hQr])
  have hb := balanced_valid K hK
  let a : ℕ → ℚ := fun k => (q : ℚ)*(inc (balanced K) k : ℚ)
  let z : ℕ → ℤ := fun k => w k - (q : ℤ)*inc (balanced K) k
  have hapos : ∀ k ≤ W, 0 ≤ a k := fun k _ =>
    mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast inc_nonneg (balanced K) k)
  have hrpos : ∀ k ≤ W, 0 ≤ r k := fun k _ =>
    sum_nonneg (fun i _ => mul_nonneg (Int.fract_nonneg _) (by exact_mod_cast inc_nonneg (t i) k))
  have hAmass : ∑ k ∈ range (W+1), a k = 3*Q := by
    have hA : (∑ k ∈ range (W+1), (inc (balanced K) k : ℚ)) = 3 := by
      exact_mod_cast inc_sum (balanced K) W hb.1
    dsimp [a]
    rw [← mul_sum, hA, hq_Q, mul_comm]
  have hAmom : ∑ k ∈ range (W+1), (k : ℚ)*a k = (K : ℚ)*Q := by
    have hA : (∑ k ∈ range (W+1), (k : ℚ)*(inc (balanced K) k : ℚ)) = (K : ℚ) := by
      exact_mod_cast (inc_moment (balanced K) W hb.1).trans (by rw [hb.2])
    calc
      _ = ∑ k ∈ range (W+1), (q : ℚ)*((k : ℚ)*(inc (balanced K) k : ℚ)) := by
        apply sum_congr rfl
        intro k _
        dsimp [a]
        ring
      _ = _ := by rw [← mul_sum, hA, hq_Q]; ring
  have hz : ∀ k ≤ W, (z k : ℚ) = r k-a k+e k := by
    intro k hk
    simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, a]
    rw [hw k hk]
    dsimp [r]
    ring
  have h0Q : (prefixWeight z (W+1) : ℚ) = 0 := by
    simp only [prefixWeight, Int.cast_sum]
    rw [sum_congr rfl (fun k hk => hz k (by have := mem_range.mp hk; omega)),
      sum_add_distrib, sum_sub_distrib, hr0, hAmass, he0, sub_self, add_zero]
  have h1Q : (∑ k ∈ range (W+1), (k : ℚ)*(z k : ℚ)) = 0 := by
    calc
      _ = ∑ k ∈ range (W+1), (k : ℚ)*(r k-a k+e k) := by
        apply sum_congr rfl
        intro k hk
        rw [hz k (by have := mem_range.mp hk; omega)]
      _ = _ := by
        simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
        rw [hr1, hAmom, he1, sub_self, add_zero]
  have h0 : prefixWeight z (W+1) = 0 := by exact_mod_cast h0Q
  have h1 : (∑ k ∈ range (W+1), (k : ℤ)*z k) = 0 := by exact_mod_cast h1Q
  have hlim : 3*Q ≤ ((3*(K+1) : ℕ) : ℚ) := by push_cast at hQle ⊢; linarith only [hQle]
  obtain ⟨p,m,hpm⟩ := repair_from_bounded_errors W K j (3*(K+1)) 40 z a r e
    (by dsimp [j]; omega) (by dsimp [j,W]; omega) h0 h1 hapos hrpos
    (by rw [hAmass]; exact hlim) (by rw [hr0]; exact hlim) heb hz
  refine ⟨q,p,m,fun k hk => ?_⟩
  rw [hpm k hk]
  unfold z
  ring
abbrev Tag := ℕ × Fin 2
def tagged (K j : ℕ) (h : Tag) : Triple :=
  ⟨h.1+h.2.val, parent j h.1+(1-h.2.val), K-h.1-parent j h.1-1⟩
theorem tagged_zero (K j i : ℕ) : tagged K j (i,0) = left K j i := by
  simp [tagged, left]
theorem tagged_one (K j i : ℕ) : tagged K j (i,1) = right K j i := by
  simp [tagged, right]
def bag (t : Triple) : Multiset ℕ := t.a ::ₘ t.b ::ₘ {t.c}
def tagCode (K : ℕ) (h : Tag) : ℕ :=
  if h.1 < 8 then 2+h.2.val else if h.1+h.2.val ≤ K-h.1-1 then 0 else 1
private theorem bagMem (k : ℕ) (t : Triple) :
    k ∈ bag t ↔ k=t.a ∨ k=t.b ∨ k=t.c := by simp only [bag, Multiset.mem_cons, Multiset.mem_singleton]
theorem designated_multiplicity (K : ℕ) (hK : 780 ≤ K) (C : Multiset ℕ) :
    (((edges (K-8)) ×ˢ (univ : Finset (Fin 2))).filter
      (fun h => bag (tagged K ((K-9)/2) h) = C)).card ≤ 4 := by
  let j := (K-9)/2
  let tags : Finset Tag := ((edges (K-8)) ×ˢ (univ : Finset (Fin 2))).filter
      (fun h => bag (tagged K j h) = C)
  change tags.card ≤ 4
  rw [← card_range 4]
  apply card_le_card_of_injOn (tagCode K)
  · intro h _
    apply mem_range.mpr
    have hs := h.2.isLt
    unfold tagCode
    split_ifs <;> omega
  · rintro ⟨i,s⟩ hi ⟨i',s'⟩ hi' hc
    have hA := mem_filter.mp (show (i,s) ∈ tags from hi)
    have hA' := mem_filter.mp (show (i',s') ∈ tags from hi')
    have hBag := hA.2.trans hA'.2.symm
    have hI := mem_erase.mp (mem_product.mp hA.1).1
    have hI' := mem_erase.mp (mem_product.mp hA'.1).1
    have hu := mem_range.mp hI.2
    have hu' := mem_range.mp hI'.2
    have h0 := hI.1
    have h0' := hI'.1
    have hs := s.isLt
    have hs' := s'.isLt
    have hfirst : i+s.val ∈ bag (tagged K j (i',s')) := by
      rw [← hBag, bagMem]
      left
      rfl
    have hsecond : parent j i+(1-s.val) ∈ bag (tagged K j (i',s')) := by
      rw [← hBag, bagMem]
      right; left
      rfl
    rw [bagMem] at hfirst hsecond
    unfold tagged at hfirst hsecond
    dsimp only [Prod.fst, Prod.snd, Triple.a, Triple.b, Triple.c] at hfirst hsecond
    have hj : 8 < j := by dsimp [j]; omega
    change tagCode K (i,s) = tagCode K (i',s') at hc
    by_cases hnear : i < 8 <;> by_cases hnear' : i' < 8
    · simp only [tagCode, hnear, hnear', if_true] at hc
      simp only [parent, hnear', if_true] at hfirst
      have hside : s.val = s'.val := by omega
      apply Prod.ext
      · dsimp [j] at hfirst hj
        omega
      · exact Fin.ext hside
    · simp only [tagCode, hnear, hnear', if_true, if_false] at hc
      split_ifs at hc <;> omega
    · simp only [tagCode, hnear, hnear', if_true, if_false] at hc
      split_ifs at hc <;> omega
    · simp only [tagCode, hnear, hnear', if_false] at hc
      simp only [parent, hnear, hnear', if_false, zero_add, Nat.sub_zero] at hfirst hsecond
      have hside : s.val = s'.val := by omega
      apply Prod.ext
      · split_ifs at hc <;> omega
      · exact Fin.ext hside
end MO155531.IntegerRepair
end OMA155531Flat_0021

section OMA155531Flat_0022
namespace MO155531.TaggedReserve
open Finset
open MO155531.Pebody MO155531.TaggedAdvance MO155531.TaggedGrowth
open MO155531.TaggedRetag MO155531.TaggedLower
open MO155531.IntegerRepair
def R (n : ℕ) := 8*(3*(K n+1)+40)
def TagSet (n : ℕ) : Finset Tag := edges (K n-8) ×ˢ univ
def targetCell (n : ℕ) (h : Tag) : MO155531Repair.Triple :=
  tagged (K n) ((K n-9)/2) h
def grid (n : ℕ) : Finset (ℕ × ℕ) := range 9 ×ˢ range (K n-K 18+1)
def tagKey (n : ℕ) (h : Tag) : ℕ × ℕ :=
  if h.1<8 then (h.1+h.2.val,(K n-9)/2+(1-h.2.val))
  else (1-h.2.val,min (h.1+h.2.val) (K n-h.1-1))
def rowT (t : MO155531Repair.Triple) : Row := tri t.a t.b t.c
def gridTriple (n : ℕ) (p : ℕ × ℕ) : MO155531Repair.Triple :=
  ⟨p.1,p.2,K n-p.1-p.2⟩
def reserveRow (n : ℕ) : Row :=
  ∑ h ∈ TagSet n, (R n : ℚ) • rowT (targetCell n h)
private theorem K18 : K 18 = 153 := by decide
private theorem key_geometry (n : ℕ) (hn : 40 ≤ n) (h : Tag) (hh : h ∈ TagSet n) :
    tagKey n h ∈ grid n ∧
    ((Reserve.budget n : ℚ) ≤ exactTag n (tagKey n h).1 (tagKey n h).2) := by
  rcases h with ⟨i,s⟩
  have hu := mem_erase.mp (mem_product.mp hh).1
  have hi := mem_range.mp hu.2
  have hs := s.isLt
  have hK : 780 ≤ K n := Reserve.K_ge n hn
  by_cases hnear : i < 8
  · have h := Reserve.near_cells_coefficient_domain n i hn (by have := hu.1; omega) hnear
    change (K n-9)/2+1 ≤ K n-i-(K n-9)/2-1 ∧
      9*(n-18) ≤ (K n-9)/2 ∧ (K n-9)/2+1+9*(n-18) ≤ K n-153 at h
    have h1 : i+s.val ≤ 8 := by omega
    have h2 : 9*(n-18) ≤ (K n-9)/2+(1-s.val) := by omega
    have h3 : (K n-9)/2+(1-s.val)+9*(n-18) ≤ K n-K 18 := by rw [K18]; omega
    have h4 : (K n-9)/2+(1-s.val) < K n-K 18+1 := by omega
    simp only [tagKey,hnear,if_true,grid,mem_product,mem_range]
    exact ⟨⟨by omega,h4⟩,near_abundance n _ _ hn h1 h2 h3⟩
  · have h := Reserve.far_cells_coefficient_domain (K n) i hK (by omega) hi
    dsimp at h
    have hx : 8 ≤ min (i+s.val) (K n-i-1) ∧ min (i+s.val) (K n-i-1)+8 ≤ K n-K 18 := by
      rw [K18]
      have hss : s.val=0 ∨ s.val=1 := by omega
      rcases hss with hss|hss
      · rw [hss,Nat.add_zero]
        exact ⟨h.1,h.2.1⟩
      · rw [hss]
        exact h.2.2
    have h1 : 1-s.val ≤ 1 := by omega
    simp only [tagKey,hnear,if_false,grid,mem_product,mem_range]
    exact ⟨⟨by omega, by have := hx.2; omega⟩,far_abundance n _ _ hn h1 hx.1 hx.2⟩
private theorem key_agrees (n : ℕ) (hn : 40 ≤ n) (h : Tag) (hh : h ∈ TagSet n) :
    rowT (targetCell n h) = rowT (gridTriple n (tagKey n h)) ∧
    bag (targetCell n h) = bag (gridTriple n (tagKey n h)) := by
  rcases h with ⟨i,s⟩
  have hu := mem_erase.mp (mem_product.mp hh).1
  have hi := mem_range.mp hu.2
  have hs := s.isLt
  have hK : 780 ≤ K n := Reserve.K_ge n hn
  let j := (K n-9)/2
  have hcode : s.val=0 ∨ s.val=1 := by omega
  by_cases hnear : i < 8
  · have hc : K n-(i+s.val)-(j+(1-s.val)) = K n-i-j-1 := by omega
    unfold targetCell tagged tagKey gridTriple
    simp only [hnear,if_true,parent]
    change rowT ⟨i+s.val,j+(1-s.val),K n-i-j-1⟩ =
        rowT ⟨i+s.val,j+(1-s.val),K n-(i+s.val)-(j+(1-s.val))⟩ ∧ _
    rw [hc]
    exact ⟨rfl,rfl⟩
  · unfold targetCell tagged tagKey gridTriple
    simp only [hnear,if_false,parent,Nat.zero_add,Nat.sub_zero]
    by_cases hp : i+s.val ≤ K n-i-1
    · rw [min_eq_left hp]
      have hc : K n-(1-s.val)-(i+s.val) = K n-i-1 := by omega
      rw [hc]
      constructor
      · unfold rowT tri
        dsimp
        abel
      · simp only [bag]
        exact Multiset.cons_swap _ _ _
    · rw [min_eq_right (by omega)]
      have hc : K n-(1-s.val)-(K n-i-1) = i+s.val := by omega
      rw [hc]
      constructor
      · unfold rowT tri
        dsimp
        abel
      · let a := i+s.val
        let b := 1-s.val
        let c := K n-i-1
        change a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ℕ) = b ::ₘ c ::ₘ a ::ₘ (0 : Multiset ℕ)
        rw [Multiset.cons_swap a b, Multiset.cons_swap a c]
private theorem key_collision (n : ℕ) (hn : 40 ≤ n) (p : ℕ × ℕ) :
    ((TagSet n).filter (fun h => tagKey n h=p)).card ≤ 4 := by
  have h := designated_multiplicity (K n) (Reserve.K_ge n hn) (bag (gridTriple n p))
  apply Nat.le_trans _ h
  apply card_le_card
  intro h hh
  have hh' := mem_filter.mp hh
  apply mem_filter.mpr
  refine ⟨hh'.1,?_⟩
  change bag (targetCell n h) = bag (gridTriple n p)
  simpa only [hh'.2] using (key_agrees n hn h hh'.1).2
private theorem tag_nonneg (n ell b : ℕ) : 0 ≤ exactTag n ell b := by
  unfold exactTag
  exact mul_nonneg (div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by decide))
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
private theorem grid_valid (n : ℕ) (hn : 40 ≤ n) (p : ℕ × ℕ) (hp : p ∈ grid n) :
    (gridTriple n p).a+(gridTriple n p).b+(gridTriple n p).c=K n := by
  have h := mem_product.mp hp
  have h1 := mem_range.mp h.1
  have h2 := mem_range.mp h.2
  rw [K18] at h2
  have hK : 780 ≤ K n := Reserve.K_ge n hn
  unfold gridTriple
  dsimp
  omega
theorem complete_reserve (H : CouplingTheorem) (G : ∀ n, Step n) (hist : ℕ → Row)
    (hb : hist 2 = seed2.row)
    (heq : ∀ n, 2 ≤ n → hist (n+1) = advance (K n) (G n).f (hist n))
    (n : ℕ) (hn : 40 ≤ n) : HistogramCoupled (K n) (hist n-reserveRow n) := by
  have ha := abundance H G hist hb heq n (by omega)
  let F : ℕ × ℕ → Finset Tag := fun p => (TagSet n).filter (fun h => tagKey n h=p)
  let w : ℕ × ℕ → ℚ := fun p => exactTag n p.1 p.2 - (R n : ℚ)*(F p).card
  have hw : ∀ p ∈ grid n, 0 ≤ w p := by
    intro p _
    by_cases h : (F p).Nonempty
    · obtain ⟨i,hi⟩ := h
      have hh := mem_filter.mp hi
      have hkey := (key_geometry n hn i hh.1).2
      rw [hh.2] at hkey
      have hcard : ((F p).card : ℚ) ≤ 4 := by exact_mod_cast key_collision n hn p
      have hR : (0 : ℚ) ≤ (R n : ℚ) := by positivity
      have ht : (Reserve.budget n : ℚ) = (R n : ℚ)*4 := by
        unfold Reserve.budget R
        change ((32*(3*(K n+1)+40) : ℕ) : ℚ) =
          ((8*(3*(K n+1)+40) : ℕ) : ℚ)*4
        push_cast
        ring
      apply sub_nonneg.mpr
      exact (mul_le_mul_of_nonneg_left hcard hR).trans (ht ▸ hkey)
    · have hz : F p = ∅ := not_nonempty_iff_eq_empty.mp h
      simp only [w,hz,card_empty,Nat.cast_zero,mul_zero,sub_zero]
      exact tag_nonneg _ _ _
  have hrest : HistogramCoupled (K n) (∑ p ∈ grid n, w p • rowT (gridTriple n p)) :=
    HistogramCoupled.finsum _ _ _ fun p hp => (histogram_atom (grid_valid n hn p hp)).scale _ (hw p hp)
  have hreserve : reserveRow n = ∑ p ∈ grid n, ((R n : ℚ)*(F p).card) • rowT (gridTriple n p) := by
    unfold reserveRow
    rw [← sum_fiberwise_of_maps_to (fun i hi => (key_geometry n hn i hi).1)]
    apply sum_congr rfl
    intro p _
    change (∑ i ∈ F p, (R n : ℚ) • rowT (targetCell n i)) = _
    rw [show (∑ i ∈ F p, (R n : ℚ) • rowT (targetCell n i)) =
        ∑ _i ∈ F p, (R n : ℚ) • rowT (gridTriple n p) by
      apply sum_congr rfl
      intro i hi
      have hh := mem_filter.mp hi
      rw [(key_agrees n hn i hh.1).1,hh.2]]
    ext k
    simp [nsmul_eq_mul,Pi.smul_apply]
    ring
  have hmark : exactTags n = ∑ p ∈ grid n, exactTag n p.1 p.2 • rowT (gridTriple n p) := by
    simp [exactTags,grid,sum_product,rowT,gridTriple]
  have hcorr : ∑ p ∈ grid n, w p • rowT (gridTriple n p) = exactTags n-reserveRow n := by
    rw [hmark,hreserve]
    simp only [w,sub_smul,sum_sub_distrib]
  rw [hcorr] at hrest
  convert ha.add hrest using 1
  abel
theorem reserveRow_inc (n k : ℕ) :
    reserveRow n k =
      (reserveHistogram (K n) (K n-8) ((K n-9)/2)
        (fun _ => R n) (fun _ => R n) k : ℚ) := by
  unfold reserveRow TagSet reserveHistogram
  rw [sum_product]
  simp only [Finset.sum_apply, Fin.sum_univ_two, targetCell,tagged_zero,tagged_one,
    Int.cast_sum,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  apply sum_congr rfl
  intro i hi
  have eq (t : MO155531Repair.Triple) : rowT t k = (MO155531Repair.inc t k : ℚ) := by
    simp only [rowT,tri,Pi.add_apply,MO155531Repair.inc,Int.cast_add,MO155531Repair.atom,atom,
      Int.cast_ite,Int.cast_one,Int.cast_zero,eq_comm]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq]
end MO155531.TaggedReserve
end OMA155531Flat_0022

section OMA155531Flat_0023
namespace MO155531.TaggedPresentation
open Finset
open MO155531.Pebody MO155531.TaggedAdvance MO155531.TaggedGrowth
def sortCell {k} (s : Cell k) : Cell k :=
  if s.a ≤ s.b then
    if s.b ≤ s.c then s
    else if s.a ≤ s.c then ⟨s.a,s.c,s.b,by have := s.valid; omega⟩
    else ⟨s.c,s.a,s.b,by have := s.valid; omega⟩
  else
    if s.a ≤ s.c then ⟨s.b,s.a,s.c,by have := s.valid; omega⟩
    else if s.b ≤ s.c then ⟨s.b,s.c,s.a,by have := s.valid; omega⟩
    else ⟨s.c,s.b,s.a,by have := s.valid; omega⟩
theorem sortCell_sorted {k} (s : Cell k) :
    (sortCell s).a ≤ (sortCell s).b ∧ (sortCell s).b ≤ (sortCell s).c := by
  unfold sortCell
  split_ifs <;> (try dsimp) <;> omega
theorem sortCell_row {k} (s : Cell k) : (sortCell s).row = s.row := by
  unfold sortCell
  split_ifs <;> simp only [Cell.row,tri] <;> abel
def Present (K : ℕ) (p : Row) : Prop :=
  ∃ (I : Type) (fI : Fintype I) (s : I → Cell K) (w : I → ℚ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, (s i).a ≤ (s i).b ∧ (s i).b ≤ (s i).c) ∧
    p = ∑ i ∈ @univ I fI, w i • (s i).row
theorem Present.zero (K : ℕ) : Present K 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,by intro i; exact i.elim,
    by intro i; exact i.elim,by simp⟩
theorem Present.atom {K} (s : Cell K) : Present K s.row :=
  ⟨Unit,inferInstance,fun _ => sortCell s,fun _ => 1,by simp,
    fun _ => sortCell_sorted s,by simp [sortCell_row]⟩
theorem Present.add {K} {p q : Row} (hp : Present K p) (hq : Present K q) :
    Present K (p+q) := by
  obtain ⟨I,fI,s,w,hw,hs,hp⟩ := hp
  obtain ⟨J,fJ,t,z,hz,ht,hq⟩ := hq
  let := fI; let := fJ
  refine ⟨I ⊕ J,inferInstance,Sum.elim s t,Sum.elim w z,?_,?_,?_⟩
  · intro i; cases i with
    | inl i => exact hw i
    | inr j => exact hz j
  · intro i; cases i with
    | inl i => exact hs i
    | inr j => exact ht j
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,hp,hq]
theorem Present.scale {K} {p : Row} (hp : Present K p) (t : ℚ) (ht : 0 ≤ t) :
    Present K (t • p) := by
  obtain ⟨I,fI,s,w,hw,hs,hp⟩ := hp
  refine ⟨I,fI,s,fun i => t*w i,fun i => mul_nonneg ht (hw i),hs,?_⟩
  rw [hp, smul_sum]
  simp only [smul_smul]
theorem coupled_present {K a b c} (h : Coupled K a b c) : Present K (a+b+c) := by
  induction h with
  | zero => simpa using Present.zero K
  | single i j k h =>
    exact Present.atom (⟨i,j,k,h⟩ : Cell K)
  | add _ _ ih jh =>
    convert ih.add jh using 1
    abel
  | scale t ht _ ih =>
    simpa only [smul_add] using ih.scale t ht
theorem histogram_present {K p} (h : HistogramCoupled K p) : Present K p := by
  obtain ⟨a,b,c,h,hp⟩ := h.witness
  rw [hp]
  exact coupled_present h
def asTriple {K} (s : Cell K) : MO155531Repair.Triple := ⟨s.a,s.b,s.c⟩
theorem row_inc {K} (s : Cell K) (k : ℕ) :
    s.row k = (MO155531Repair.inc (asTriple s) k : ℚ) := by
  simp only [Cell.row,tri,asTriple, MO155531Repair.inc, Pi.add_apply, Int.cast_add, atom,
    MO155531Repair.atom, Int.cast_ite, Int.cast_one, Int.cast_zero, eq_comm]
end MO155531.TaggedPresentation
end OMA155531Flat_0023

section OMA155531Flat_0024
namespace MO155531.TransferTwo
noncomputable section
open Finset Polynomial
abbrev Poly := Polynomial ℚ
abbrev Kernel := ℕ → ℕ → Poly
def NonnegCoeff (p : Poly) : Prop := ∀ n, 0 ≤ p.coeff n
theorem zero_nonnegCoeff : NonnegCoeff 0 := by
  intro n
  simp
theorem one_nonnegCoeff : NonnegCoeff 1 := by
  intro n
  rw [Polynomial.coeff_one]
  split <;> positivity
theorem mul_nonnegCoeff {p q : Poly} (hp : NonnegCoeff p) (hq : NonnegCoeff q) :
    NonnegCoeff (p * q) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)
theorem sum_nonnegCoeff {ι : Type*} (s : Finset ι) (f : ι → Poly)
    (hf : ∀ i ∈ s, NonnegCoeff (f i)) : NonnegCoeff (∑ i ∈ s, f i) := by
  intro n
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi => hf i hi n
def transfer (w : ℕ → Poly) (a c : ℕ) : Poly :=
  if a ≤ c + 1 then w c else 0
def matchingWeight (c : ℕ) : Poly := Polynomial.monomial c ((c : ℚ) + 1)
theorem matchingWeight_nonnegCoeff (c : ℕ) : NonnegCoeff (matchingWeight c) := by
  intro n
  rw [matchingWeight, Polynomial.coeff_monomial]
  split <;> positivity
def minor (T : Kernel) (a b c d : ℕ) : Poly :=
  T a c * T b d - T a d * T b c
theorem transfer_minor (w : ℕ → Poly) {a b c d : ℕ} (hab : a < b) (hcd : c < d) :
    minor (transfer w) a b c d =
      if a ≤ c + 1 ∧ c + 1 < b ∧ b ≤ d + 1 then w c * w d else 0 := by
  by_cases ha : a ≤ c + 1
  · have had : a ≤ d + 1 := by omega
    by_cases hbc : b ≤ c + 1
    · have hbd : b ≤ d + 1 := by omega
      have hc : ¬ c + 1 < b := by omega
      simp [minor, transfer, ha, had, hbc, hbd, hc, mul_comm]
    · have hc : c + 1 < b := by omega
      by_cases hbd : b ≤ d + 1 <;>
        simp [minor, transfer, ha, had, hbc, hbd, hc]
  · have hbc : ¬ b ≤ c + 1 := by omega
    simp [minor, transfer, ha, hbc]
theorem transfer_minor_nonnegCoeff {w : ℕ → Poly} (hw : ∀ h, NonnegCoeff (w h))
    {a b c d : ℕ} (hab : a < b) (hcd : c < d) :
    NonnegCoeff (minor (transfer w) a b c d) := by
  rw [transfer_minor w hab hcd]
  split
  · exact mul_nonnegCoeff (hw _) (hw _)
  · exact zero_nonnegCoeff
def applyColumn (N : ℕ) (T : Kernel) (f : ℕ → Poly) (a : ℕ) : Poly :=
  ∑ c ∈ Finset.range N, T a c * f c
def wedge (f g : ℕ → Poly) (a b : ℕ) : Poly := f a * g b - f b * g a
def applyTwo (N : ℕ) (T V : Kernel) (a b : ℕ) : Poly :=
  ∑ d ∈ Finset.range N, ∑ c ∈ Finset.range d, minor T a b c d * V c d
theorem wedge_applyColumn (N : ℕ) (T : Kernel) (f g : ℕ → Poly) (a b : ℕ) :
    wedge (applyColumn N T f) (applyColumn N T g) a b =
      applyTwo N T (wedge f g) a b := by
  induction N with
  | zero => simp [wedge, applyColumn, applyTwo]
  | succ n ih =>
    have cross :
        applyColumn n T f a * (T b n * g n) + (T a n * f n) * applyColumn n T g b -
          (applyColumn n T f b * (T a n * g n) + (T b n * f n) * applyColumn n T g a) =
        ∑ i ∈ Finset.range n, minor T a b i n * wedge f g i n := by
      simp only [applyColumn, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold minor wedge
      ring
    calc
      _ = wedge (applyColumn n T f) (applyColumn n T g) a b +
          (applyColumn n T f a * (T b n * g n) + (T a n * f n) * applyColumn n T g b -
          (applyColumn n T f b * (T a n * g n) + (T b n * f n) * applyColumn n T g a)) := by
            simp only [wedge, applyColumn, Finset.sum_range_succ]
            ring
      _ = _ := by rw [ih, cross]; simp only [applyTwo, Finset.sum_range_succ]
def PositivePairs (V : Kernel) : Prop := ∀ a b, a < b → NonnegCoeff (V a b)
theorem applyTwo_nonnegCoeff {w : ℕ → Poly} (hw : ∀ h, NonnegCoeff (w h))
    {V : Kernel} (hV : PositivePairs V) (N : ℕ) :
    PositivePairs (applyTwo N (transfer w) V) := by
  intro a b hab
  apply sum_nonnegCoeff
  intro d _
  apply sum_nonnegCoeff
  intro c hc
  have hcd := Finset.mem_range.mp hc
  exact mul_nonnegCoeff (transfer_minor_nonnegCoeff hw hab hcd) (hV c d hcd)
def iterColumn (N : ℕ) (T : Kernel) (f : ℕ → Poly) : ℕ → ℕ → Poly
  | 0 => f
  | t + 1 => applyColumn N T (iterColumn N T f t)
def iterTwo (N : ℕ) (T V : Kernel) : ℕ → Kernel
  | 0 => V
  | t + 1 => applyTwo N T (iterTwo N T V t)
theorem wedge_iterColumn (N : ℕ) (T : Kernel) (f g : ℕ → Poly) (t : ℕ) :
    wedge (iterColumn N T f t) (iterColumn N T g t) = iterTwo N T (wedge f g) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext a b
    simp only [iterColumn, iterTwo, wedge_applyColumn, ih]
theorem iterTwo_nonnegCoeff {w : ℕ → Poly} (hw : ∀ h, NonnegCoeff (w h))
    {V : Kernel} (hV : PositivePairs V) (N t : ℕ) :
    PositivePairs (iterTwo N (transfer w) V t) := by
  induction t with
  | zero => exact hV
  | succ t ih => exact applyTwo_nonnegCoeff hw ih N
def terminalPair (a b : ℕ) : Poly := if a = 0 ∧ b = 1 then 1 else 0
theorem terminalPair_positive : PositivePairs terminalPair := by
  intro a b _
  unfold terminalPair
  split
  · exact one_nonnegCoeff
  · exact zero_nonnegCoeff
theorem matching_contraction_nonneg (N t : ℕ) (K : Kernel) (hK : PositivePairs K) :
    NonnegCoeff (∑ b ∈ Finset.range N, ∑ a ∈ Finset.range b,
      K a b * iterTwo N (transfer matchingWeight) terminalPair t a b) := by
  apply sum_nonnegCoeff
  intro b _
  apply sum_nonnegCoeff
  intro a ha
  have hab := Finset.mem_range.mp ha
  exact mul_nonnegCoeff (hK a b hab)
    (iterTwo_nonnegCoeff matchingWeight_nonnegCoeff terminalPair_positive N t a b hab)
end
end MO155531.TransferTwo
end OMA155531Flat_0024

section OMA155531Flat_0025
namespace MO155531.TransferBoundary
open MO155531.TransferTwo
open Finset Polynomial
noncomputable section
def basisColumn (i a : ℕ) : Poly := if a = i then 1 else 0
theorem first_column {N : ℕ} (hN : 0 < N) (a : ℕ) :
    applyColumn N (transfer matchingWeight) (basisColumn 0) a =
      basisColumn 0 a + basisColumn 1 a := by
  unfold applyColumn
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)
    (fun c _ hc => by simp [basisColumn, hc])]
  have hw : matchingWeight 0 = 1 := by
    simp [matchingWeight, Polynomial.monomial_zero_one]
  by_cases h0 : a = 0
  · subst a
    simp [transfer, basisColumn, hw]
  by_cases h1 : a = 1
  · subst a
    simp [transfer, basisColumn, hw]
  have hgt : ¬ a ≤ 0 + 1 := by omega
  simp [transfer, basisColumn, h0, h1, hgt]
theorem first_wedge {N a b : ℕ} (hN : 0 < N) (hab : a < b) :
    wedge (basisColumn 0) (applyColumn N (transfer matchingWeight) (basisColumn 0)) a b =
      terminalPair a b := by
  rw [wedge, first_column hN a, first_column hN b]
  have hb : b ≠ 0 := by omega
  by_cases ha : a = 0 <;> by_cases h1 : b = 1 <;>
    simp [basisColumn, terminalPair, ha, hb, h1]
theorem iterTwo_congr_on_pairs (N : ℕ) (T V W : Kernel)
    (h : ∀ a b, a < b → V a b = W a b) (t : ℕ) :
    ∀ a b, a < b → iterTwo N T V t a b = iterTwo N T W t a b := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro a b _
    change applyTwo N T (iterTwo N T V t) a b = applyTwo N T (iterTwo N T W t) a b
    unfold applyTwo
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro c hc
    rw [ih c d (Finset.mem_range.mp hc)]
theorem shift_initial_column (N : ℕ) (T : Kernel) (f : ℕ → Poly) (t : ℕ) :
    iterColumn N T (applyColumn N T f) t = iterColumn N T f (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change applyColumn N T (iterColumn N T (applyColumn N T f) t) =
      applyColumn N T (iterColumn N T f (t + 1))
    rw [ih]
theorem propagated_wedge {N : ℕ} (hN : 0 < N) (t : ℕ) {a b : ℕ} (hab : a < b) :
    wedge (iterColumn N (transfer matchingWeight) (basisColumn 0) t)
        (iterColumn N (transfer matchingWeight) (basisColumn 0) (t + 1)) a b =
      iterTwo N (transfer matchingWeight) terminalPair t a b := by
  rw [← shift_initial_column N (transfer matchingWeight) (basisColumn 0) t,
    wedge_iterColumn]
  exact iterTwo_congr_on_pairs N (transfer matchingWeight) _ _
    (fun _ _ h => first_wedge hN h) t a b hab
theorem column_support (N t : ℕ) :
    ∀ a, t < a → iterColumn N (transfer matchingWeight) (basisColumn 0) t a = 0 := by
  induction t with
  | zero =>
    intro a ha
    change basisColumn 0 a = 0
    simp [basisColumn, show a ≠ 0 by omega]
  | succ t ih =>
    intro a ha
    change (∑ c ∈ Finset.range N, transfer matchingWeight a c *
      iterColumn N (transfer matchingWeight) (basisColumn 0) t c) = 0
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : t < c
    · rw [ih c hc, mul_zero]
    · simp [transfer, show ¬ a ≤ c + 1 by omega]
theorem column_cutoff {N M : ℕ} (hNM : N ≤ M) (t : ℕ) :
    t ≤ N → iterColumn N (transfer matchingWeight) (basisColumn 0) t =
      iterColumn M (transfer matchingWeight) (basisColumn 0) t := by
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    funext a
    change applyColumn N (transfer matchingWeight)
        (iterColumn N (transfer matchingWeight) (basisColumn 0) t) a =
      applyColumn M (transfer matchingWeight)
        (iterColumn M (transfer matchingWeight) (basisColumn 0) t) a
    rw [ih (by omega)]
    unfold applyColumn
    apply Finset.sum_subset (Finset.range_mono hNM)
    intro c _ hc
    have hcn : ¬ c < N := fun h => hc (Finset.mem_range.mpr h)
    rw [column_support M t c (by omega), mul_zero]
theorem pair_support {N : ℕ} (hN : 0 < N) (t : ℕ) {a b : ℕ} (hab : a < b)
    (hb : t + 1 < b) : iterTwo N (transfer matchingWeight) terminalPair t a b = 0 := by
  rw [← propagated_wedge hN t hab, wedge, column_support N (t + 1) b hb,
    column_support N t b (by omega)]
  ring
theorem pair_cutoff {N M t : ℕ} (hNM : N ≤ M) (ht : t + 1 ≤ N) {a b : ℕ} (hab : a < b) :
    iterTwo N (transfer matchingWeight) terminalPair t a b =
      iterTwo M (transfer matchingWeight) terminalPair t a b := by
  rw [← propagated_wedge (N := N) (by omega) t hab,
    ← propagated_wedge (N := M) (by omega) t hab,
    column_cutoff hNM t (by omega), column_cutoff hNM (t + 1) ht]
end
end MO155531.TransferBoundary
end OMA155531Flat_0025

section OMA155531Flat_0026
namespace MO155531.Curvature
open Finset
open MO155531.TransferTwo MO155531.TransferBoundary
noncomputable section
def dot (N : ℕ) (x f : ℕ → Poly) : Poly :=
  ∑ i ∈ range N, x i * f i
def rowStep (N : ℕ) (T : Kernel) (x : ℕ → Poly) (b : ℕ) : Poly :=
  ∑ a ∈ range N, x a * T a b
theorem rowStep_dot (N : ℕ) (T : Kernel) (x f : ℕ → Poly) :
    dot N (rowStep N T x) f = dot N x (applyColumn N T f) := by
  unfold dot rowStep applyColumn
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
def contract (N : ℕ) (A B : Kernel) : Poly :=
  ∑ b ∈ range N, ∑ a ∈ range b, A a b * B a b
theorem contract_wedges (N : ℕ) (x y f g : ℕ → Poly) :
    contract N (wedge x y) (wedge f g) =
      dot N x f * dot N y g - dot N x g * dot N y f := by
  let T : Kernel := fun i b => if i = 0 then x b else y b
  have h := (wedge_applyColumn N T f g 0 1).symm
  simpa [T, contract, dot, wedge, applyColumn, applyTwo, minor, mul_comm] using h
theorem contract_add (N : ℕ) (A B V : Kernel) :
    contract N (fun i k => A i k + B i k) V = contract N A V + contract N B V := by
  simp only [contract, add_mul, Finset.sum_add_distrib]
theorem contract_sub (N : ℕ) (A B V : Kernel) :
    contract N (fun i k => A i k - B i k) V = contract N A V - contract N B V := by
  simp only [contract, sub_mul, Finset.sum_sub_distrib]
theorem contract_mul (N : ℕ) (w : Poly) (A V : Kernel) :
    contract N (fun i k => w * A i k) V = w * contract N A V := by
  simp only [contract, mul_assoc, Finset.mul_sum]
theorem contract_weighted_sum (N : ℕ) (s : Finset ℕ) (w : ℕ → Poly)
    (A : ℕ → Kernel) (V : Kernel) :
    contract N (fun i k => ∑ h ∈ s, w h * A h i k) V =
      ∑ h ∈ s, w h * contract N (A h) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contract]
  | @insert h s hs ih =>
    simp only [Finset.sum_insert hs]
    rw [contract_add, contract_mul, ih]
def rowCurvature (N : ℕ) (T : Kernel) (x y : ℕ → Poly) : Kernel :=
  fun i k => wedge (rowStep N T x) y i k - wedge x (rowStep N T y) i k
theorem scalar_curvature (xf xg xTg yf yg yTg : Poly) :
    (xg * yg - xTg * yf) - (xf * yTg - xg * yg) =
      2 * xg * yg - xTg * yf - xf * yTg := by
  ring
theorem row_curvature_pairing (N : ℕ) (T : Kernel) (x y f : ℕ → Poly) :
    contract N (rowCurvature N T x y) (wedge f (applyColumn N T f)) =
      2 * dot N x (applyColumn N T f) * dot N y (applyColumn N T f) -
        dot N x (applyColumn N T (applyColumn N T f)) * dot N y f -
        dot N x f * dot N y (applyColumn N T (applyColumn N T f)) := by
  unfold rowCurvature
  rw [contract_sub, contract_wedges, contract_wedges]
  simp only [rowStep_dot]
  exact scalar_curvature _ _ _ _ _ _
def heightKernel (N : ℕ) (T X Y : Kernel) : Kernel :=
  fun i k => ∑ h ∈ range N, (h : Poly) * rowCurvature N T (X h) (Y h) i k
def heightCurvature (N : ℕ) (l₀ l₁ l₂ r₀ r₁ r₂ : ℕ → Poly) : Poly :=
  ∑ h ∈ range N, (h : Poly) *
    (2 * l₁ h * r₁ h - l₂ h * r₀ h - l₀ h * r₂ h)
theorem weighted_curvature_pairing (N : ℕ) (T X Y : Kernel) (f : ℕ → Poly) :
    contract N (heightKernel N T X Y) (wedge f (applyColumn N T f)) =
      heightCurvature N
        (applyColumn N X f) (applyColumn N X (applyColumn N T f))
        (applyColumn N X (applyColumn N T (applyColumn N T f)))
        (applyColumn N Y f) (applyColumn N Y (applyColumn N T f))
        (applyColumn N Y (applyColumn N T (applyColumn N T f))) := by
  unfold heightKernel heightCurvature
  rw [contract_weighted_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [row_curvature_pairing] <;> rfl
abbrev matchingColumn (N t : ℕ) :=
  iterColumn N (transfer matchingWeight) (basisColumn 0) t
theorem matching_height_factorization (N t : ℕ) (hN : 0 < N) (X Y : Kernel) :
    contract N (heightKernel N (transfer matchingWeight) X Y)
        (iterTwo N (transfer matchingWeight) terminalPair t) =
      heightCurvature N
        (applyColumn N X (matchingColumn N t))
        (applyColumn N X (matchingColumn N (t + 1)))
        (applyColumn N X (matchingColumn N (t + 2)))
        (applyColumn N Y (matchingColumn N t))
        (applyColumn N Y (matchingColumn N (t + 1)))
        (applyColumn N Y (matchingColumn N (t + 2))) := by
  calc
    _ = contract N (heightKernel N (transfer matchingWeight) X Y)
          (wedge (matchingColumn N t) (matchingColumn N (t + 1))) := by
            unfold contract
            apply Finset.sum_congr rfl
            intro b _
            apply Finset.sum_congr rfl
            intro a ha
            rw [← propagated_wedge hN t (Finset.mem_range.mp ha)]
    _ = _ := weighted_curvature_pairing N (transfer matchingWeight) X Y (matchingColumn N t)
def seed (N : ℕ) (T X Y : Kernel) (i k : ℕ) : Poly :=
  ∑ h ∈ range N, (h : Poly) *
    (rowStep N T (X h) i * Y h k - X h i * rowStep N T (Y h) k)
theorem heightKernel_eq_antisym (N : ℕ) (T X Y : Kernel) (i k : ℕ) :
    heightKernel N T X Y i k = seed N T X Y i k - seed N T X Y k i := by
  unfold heightKernel seed
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  unfold rowCurvature wedge
  ring
theorem seed_of_symmetric_rows (N : ℕ) (T S Y : Kernel) (i k : ℕ)
    (hS : ∀ h ∈ range N, S h i = S i h)
    (hST : ∀ h ∈ range N, rowStep N T (S h) i = rowStep N T (S i) h) :
    seed N T S Y i k = ∑ h ∈ range N, (h : Poly) *
      (rowStep N T (S i) h * Y h k - S i h * rowStep N T (Y h) k) := by
  unfold seed
  apply Finset.sum_congr rfl
  intro h hh
  rw [hS h hh, hST h hh]
def advanceRows (N : ℕ) (T S : Kernel) : ℕ → Kernel
  | 0 => S
  | d + 1 => fun h => rowStep N T (advanceRows N T S d h)
theorem advanceRows_eval (N : ℕ) (T S : Kernel) (d : ℕ) (f : ℕ → Poly) :
    applyColumn N (advanceRows N T S d) f =
      applyColumn N S (iterColumn N T f d) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    funext h
    calc
      _ = dot N (advanceRows N T S d h) (applyColumn N T f) :=
        rowStep_dot N T (advanceRows N T S d h) f
      _ = applyColumn N S (iterColumn N T (applyColumn N T f) d) h :=
        congrFun (ih (applyColumn N T f)) h
      _ = _ := by rw [shift_initial_column]
theorem iter_matchingColumn (N r d : ℕ) :
    iterColumn N (transfer matchingWeight) (matchingColumn N r) d =
      matchingColumn N (r + d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change applyColumn N (transfer matchingWeight)
      (iterColumn N (transfer matchingWeight) (matchingColumn N r) d) =
      applyColumn N (transfer matchingWeight) (matchingColumn N (r + d))
    rw [ih]
theorem advanceRows_matching (N r d : ℕ) (S : Kernel) :
    applyColumn N (advanceRows N (transfer matchingWeight) S d) (matchingColumn N r) =
      applyColumn N S (matchingColumn N (r + d)) := by
  rw [advanceRows_eval, iter_matchingColumn]
def basisRows : Kernel := fun h => basisColumn h
theorem basisRows_eval (N : ℕ) (f : ℕ → Poly) {h : ℕ} (hh : h ∈ range N) :
    applyColumn N basisRows f h = f h := by
  unfold applyColumn basisRows
  rw [Finset.sum_eq_single_of_mem h hh
    (fun a _ ha => by simp [basisColumn, ha])] <;> simp [basisColumn]
abbrev leftMatchingColumn (N t : ℕ) :=
  iterColumn N (fun i k => transfer matchingWeight k i) (basisColumn 0) t
theorem matching_factor_of_eval (N t : ℕ) (hN : 0 < N) (X Y L V : Kernel)
    (hX : ∀ k < 3, ∀ h ∈ range N,
      applyColumn N X (matchingColumn N (t + k)) h = L k h)
    (hY : ∀ k < 3, ∀ h ∈ range N,
      applyColumn N Y (matchingColumn N (t + k)) h = V k h) :
    contract N (heightKernel N (transfer matchingWeight) X Y)
        (iterTwo N (transfer matchingWeight) terminalPair t) =
      heightCurvature N (L 0) (L 1) (L 2) (V 0) (V 1) (V 2) := by
  rw [matching_height_factorization N t hN]
  unfold heightCurvature
  apply Finset.sum_congr rfl
  intro h hh
  have x0 := hX 0 (by decide) h hh
  have y0 := hY 0 (by decide) h hh
  simp only [Nat.add_zero] at x0 y0
  rw [x0, hX 1 (by decide) h hh, hX 2 (by decide) h hh, y0,
    hY 1 (by decide) h hh, hY 2 (by decide) h hh]
theorem conjugated_right (N r d : ℕ) (hN : 0 < N) (S : Kernel)
    (hS : ∀ t ≤ r + d + 2, ∀ h ∈ range N,
      applyColumn N S (matchingColumn N t) h = leftMatchingColumn N t h) :
    contract N
        (heightKernel N (transfer matchingWeight)
          (advanceRows N (transfer matchingWeight) S d) basisRows)
        (iterTwo N (transfer matchingWeight) terminalPair r) =
      heightCurvature N
        (leftMatchingColumn N (r + d)) (leftMatchingColumn N (r + d + 1))
        (leftMatchingColumn N (r + d + 2)) (matchingColumn N r)
        (matchingColumn N (r + 1)) (matchingColumn N (r + 2)) := by
  refine matching_factor_of_eval N r hN _ _
    (fun k => leftMatchingColumn N (r + d + k))
    (fun k => matchingColumn N (r + k)) ?_ ?_
  · intro k hk h hh
    rw [advanceRows_matching]
    have he : r + k + d = r + d + k := by omega
    rw [he]
    exact hS _ (by omega) h hh
  · intro k _ h hh
    exact basisRows_eval N _ hh
theorem conjugated_left (N j d : ℕ) (hN : 0 < N) (S : Kernel)
    (hS : ∀ t ≤ j + 2, ∀ h ∈ range N,
      applyColumn N S (matchingColumn N t) h = leftMatchingColumn N t h) :
    contract N
        (heightKernel N (transfer matchingWeight) S
          (advanceRows N (transfer matchingWeight) basisRows d))
        (iterTwo N (transfer matchingWeight) terminalPair j) =
      heightCurvature N
        (leftMatchingColumn N j) (leftMatchingColumn N (j + 1)) (leftMatchingColumn N (j + 2))
        (matchingColumn N (j + d)) (matchingColumn N (j + d + 1))
        (matchingColumn N (j + d + 2)) := by
  refine matching_factor_of_eval N j hN _ _
    (fun k => leftMatchingColumn N (j + k))
    (fun k => matchingColumn N (j + d + k)) ?_ ?_
  · intro k hk h hh
    exact hS _ (by omega) h hh
  · intro k _ h hh
    rw [advanceRows_matching, basisRows_eval N _ hh]
    have he : j + k + d = j + d + k := by omega
    rw [he]
end
end MO155531.Curvature
end OMA155531Flat_0026

section OMA155531Flat_0027
namespace MO155531.Symmetrizer
open Finset
noncomputable section
variable {F : Type*} [Field F]
abbrev Row (F : Type*) := ℕ → F
def delta (i b : ℕ) : F := if b = i then 1 else 0
def rowT (w x : Row F) (b : ℕ) : F :=
  w b * ∑ a ∈ range (b + 2), x a
def rowIter (w x : Row F) : ℕ → Row F
  | 0 => x
  | t + 1 => rowT w (rowIter w x t)
def denom (w : Row F) : ℕ → F
  | 0 => 1
  | i + 1 => denom w i * w i
theorem denom_ne_zero (w : Row F) (hw : ∀ i, w i ≠ 0) (i : ℕ) :
    denom w i ≠ 0 := by
  induction i with
  | zero => simp [denom]
  | succ i ih => exact mul_ne_zero ih (hw i)
theorem rowT_delta (w : Row F) (i b : ℕ) :
    rowT w (delta i) b = if i ≤ b + 1 then w b else 0 := by
  by_cases h : i ≤ b + 1
  · have hi : i < b + 2 := by omega
    simp [rowT, delta, Finset.sum_ite_eq', h, hi]
  · have hi : ¬ i < b + 2 := by omega
    simp [rowT, delta, Finset.sum_ite_eq', h, hi]
theorem adjacent_delta (w : Row F) (i b : ℕ) :
    rowT w (delta (i + 1)) b =
      rowT w (delta (i + 2)) b + w i * delta i b := by
  rcases lt_trichotomy b i with h | h | h
  · simp [rowT_delta, delta, h.ne, show ¬ i + 1 ≤ b + 1 by omega,
      show ¬ i + 2 ≤ b + 1 by omega]
  · subst b
    simp [rowT_delta, delta, show ¬ i + 2 ≤ i + 1 by omega]
  · simp [rowT_delta, delta, h.ne', show i + 1 ≤ b + 1 by omega,
      show i + 2 ≤ b + 1 by omega]
theorem rowIter_shift (w x : Row F) (t : ℕ) :
    rowIter w (rowT w x) t = rowIter w x (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change rowT w (rowIter w (rowT w x) t) = rowT w (rowIter w x (t + 1))
    rw [ih]
theorem rowIter_linear_relation (w x y z : Row F) (c : F)
    (h : ∀ b, x b = y b + c * z b) (t : ℕ) :
    ∀ b, rowIter w x t b = rowIter w y t b + c * rowIter w z t b := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro b
    simp only [rowIter, rowT]
    simp_rw [ih]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
theorem rowIter_delta_support (w : Row F) (i t : ℕ) :
    ∀ b, b + t < i → rowIter w (delta i) t b = 0 := by
  induction t with
  | zero =>
    intro b hb
    simp [rowIter, delta, show b ≠ i by omega]
  | succ t ih =>
    intro b hb
    change w b * (∑ a ∈ range (b + 2), rowIter w (delta i) t a) = 0
    rw [Finset.sum_eq_zero (fun a ha => ih a (by
      have := Finset.mem_range.mp ha
      omega)), mul_zero]
def rRow (w : Row F) (i b : ℕ) : F :=
  rowIter w (delta i) i b / denom w i
def sRow (w : Row F) : ℕ → Row F
  | 0 => delta 0
  | i + 1 => fun b => rowIter w (delta (i + 2)) (i + 1) b / denom w (i + 1)
theorem sRow_zero_column (w : Row F) (i : ℕ) : sRow w i 0 = delta 0 i := by
  cases i with
  | zero => rfl
  | succ i =>
    change rowIter w (delta (i + 2)) (i + 1) 0 / denom w (i + 1) = delta 0 (i + 1)
    rw [rowIter_delta_support w (i + 2) (i + 1) 0 (by omega)]
    simp [delta]
theorem rRow_succ (w : Row F) (hw : ∀ i, w i ≠ 0) (i b : ℕ) :
    rRow w (i + 1) b = rRow w i b + sRow w (i + 1) b := by
  have h := rowIter_linear_relation w (rowT w (delta (i + 1)))
    (rowT w (delta (i + 2))) (delta i) (w i) (adjacent_delta w i) i b
  rw [rowIter_shift, rowIter_shift] at h
  change rowIter w (delta (i + 1)) (i + 1) b / (denom w i * w i) =
    rowIter w (delta i) i b / denom w i +
      rowIter w (delta (i + 2)) (i + 1) b / (denom w i * w i)
  rw [h]
  field_simp [denom_ne_zero w hw i, hw i] <;> ring
theorem rRow_prefix (w : Row F) (hw : ∀ i, w i ≠ 0) (i b : ℕ) :
    rRow w i b = ∑ h ∈ range (i + 1), sRow w h b := by
  induction i with
  | zero => simp [rRow, rowIter, denom, sRow]
  | succ i ih =>
    rw [rRow_succ w hw, Finset.sum_range_succ, ih]
theorem rowT_div (w x : Row F) (c : F) (b : ℕ) :
    rowT w (fun a => x a / c) b = rowT w x b / c := by
  simp only [rowT, div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]
theorem sRow_step (w : Row F) (hw : ∀ i, w i ≠ 0) (i b : ℕ) :
    rowT w (sRow w i) b = w i * rRow w (i + 1) b := by
  cases i with
  | zero =>
    simp [sRow, rRow, rowIter, rowT_delta, denom, hw 0, Nat.one_le_iff_ne_zero]
    field_simp [hw 0] <;> ring
  | succ i =>
    change rowT w (fun a => rowIter w (delta (i + 2)) (i + 1) a /
        denom w (i + 1)) b =
      w (i + 1) * (rowT w (rowIter w (delta (i + 2)) (i + 1)) b /
        (denom w (i + 1) * w (i + 1)))
    rw [rowT_div]
    field_simp [denom_ne_zero w hw (i + 1), hw (i + 1)] <;> ring
theorem local_intertwining (w : Row F) (hw : ∀ i, w i ≠ 0) (i b : ℕ) :
    w b * (∑ a ∈ range (b + 2), sRow w i a) =
      w i * (∑ a ∈ range (i + 2), sRow w a b) := by
  change rowT w (sRow w i) b = _
  rw [sRow_step w hw, rRow_prefix w hw]
theorem sRow_symmetric (w : Row F) (hw : ∀ i, w i ≠ 0) (j : ℕ) :
    ∀ i, sRow w i j = sRow w j i := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact fun i => sRow_zero_column w i
    | succ k =>
      intro i
      have hk : ∀ a, sRow w a k = sRow w k a := ih k (by omega)
      have hs : (∑ a ∈ range (k + 2), sRow w i a) =
          ∑ a ∈ range (k + 2), sRow w a i := by
        apply mul_left_cancel₀ (hw k)
        calc
          _ = w i * ∑ a ∈ range (i + 2), sRow w a k := local_intertwining w hw i k
          _ = w i * ∑ a ∈ range (i + 2), sRow w k a := by simp_rw [hk]
          _ = _ := local_intertwining w hw k i
      have hp : (∑ a ∈ range (k + 1), sRow w i a) =
          ∑ a ∈ range (k + 1), sRow w a i := by
        apply Finset.sum_congr rfl
        intro a ha
        exact ih a (by have := Finset.mem_range.mp ha; omega) i
      rw [Finset.sum_range_succ (fun a => sRow w i a) (k + 1),
        Finset.sum_range_succ (fun a => sRow w a i) (k + 1), hp] at hs
      exact add_left_cancel hs
def rightStep (w : Row F) (length : ℕ) (f : Row F) (a : ℕ) : F :=
  ∑ b ∈ range length, (if a ≤ b + 1 then w b else 0) * f b
def rightPower (w : Row F) : ℕ → Row F
  | 0 => delta 0
  | t + 1 => rightStep w (t + 1) (rightPower w t)
theorem rightPower_support (w : Row F) (t a : ℕ) (ha : t < a) :
    rightPower w t a = 0 := by
  cases t with
  | zero => simp [rightPower, delta, Nat.ne_of_gt ha]
  | succ t =>
    change (∑ b ∈ range (t + 1), (if a ≤ b + 1 then w b else 0) * rightPower w t b) = 0
    apply Finset.sum_eq_zero
    intro b hb
    have := Finset.mem_range.mp hb
    simp [show ¬ a ≤ b + 1 by omega]
theorem finite_adjoint (w x f : Row F) (l : ℕ) :
    (∑ a ∈ range (l + 1), x a * rightStep w l f a) =
      ∑ b ∈ range l, rowT w x b * f b := by
  simp only [rightStep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' := Finset.mem_range.mp hb
  have htrim :
      (∑ a ∈ range (l + 1), x a * ((if a ≤ b + 1 then w b else 0) * f b)) =
      ∑ a ∈ range (b + 2), x a * ((if a ≤ b + 1 then w b else 0) * f b) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro a ha hnot
    have hgt : ¬ a ≤ b + 1 := by
      intro h
      exact hnot (Finset.mem_range.mpr (by omega))
    simp [hgt]
  rw [htrim]
  simp only [rowT, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have := Finset.mem_range.mp ha
  rw [if_pos (show a ≤ b + 1 by omega)]
  ring
theorem sRow_rightPower (w : Row F) (hw : ∀ i, w i ≠ 0) (t : ℕ) :
    ∀ i, (∑ a ∈ range (t + 1), sRow w i a * rightPower w t a) =
      rowIter w (delta 0) t i := by
  induction t with
  | zero =>
    intro i
    simpa [rightPower, rowIter, delta] using sRow_zero_column w i
  | succ t ih =>
    intro i
    change (∑ a ∈ range ((t + 1) + 1), sRow w i a *
        rightStep w (t + 1) (rightPower w t) a) = rowT w (rowIter w (delta 0) t) i
    rw [finite_adjoint]
    calc
      (∑ b ∈ range (t + 1), rowT w (sRow w i) b * rightPower w t b) =
          ∑ b ∈ range (t + 1), ∑ h ∈ range (i + 2),
            w i * (sRow w h b * rightPower w t b) := by
        apply Finset.sum_congr rfl
        intro b _
        change (w b * ∑ a ∈ range (b + 2), sRow w i a) * _ = _
        rw [local_intertwining w hw i b]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ h ∈ range (i + 2), ∑ b ∈ range (t + 1),
            w i * (sRow w h b * rightPower w t b) := Finset.sum_comm
      _ = rowT w (rowIter w (delta 0) t) i := by
        unfold rowT
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [← Finset.mul_sum, ih h]
theorem sRow_power_intertwining (w : Row F) (hw : ∀ i, w i ≠ 0) (t : ℕ) :
    ∀ i b, rowT w (rowIter w (sRow w i) t) b =
      w i * ∑ h ∈ range (i + 2), rowIter w (sRow w h) t b := by
  induction t with
  | zero => exact local_intertwining w hw
  | succ t ih =>
    intro i b
    change w b * (∑ k ∈ range (b + 2), rowT w (rowIter w (sRow w i) t) k) =
      w i * (∑ h ∈ range (i + 2), w b * ∑ k ∈ range (b + 2),
        rowIter w (sRow w h) t k)
    calc
      _ = w b * (∑ k ∈ range (b + 2), w i * ∑ h ∈ range (i + 2),
            rowIter w (sRow w h) t k) := by simp_rw [ih i]
      _ = w b * (w i * ∑ k ∈ range (b + 2), ∑ h ∈ range (i + 2),
            rowIter w (sRow w h) t k) := by
        congr 1
        exact (Finset.mul_sum _ _ _).symm
      _ = w i * (w b * ∑ h ∈ range (i + 2), ∑ k ∈ range (b + 2),
            rowIter w (sRow w h) t k) := by
        rw [Finset.sum_comm (s := range (b + 2)) (t := range (i + 2))]
        ring
      _ = _ := by rw [Finset.mul_sum (range (i + 2))]
theorem sRow_power_symmetric (w : Row F) (hw : ∀ i, w i ≠ 0) (t : ℕ) :
    ∀ i b, rowIter w (sRow w i) t b = rowIter w (sRow w b) t i := by
  induction t with
  | zero => exact fun i b => sRow_symmetric w hw b i
  | succ t ih =>
    intro i b
    change rowT w (rowIter w (sRow w i) t) b = rowT w (rowIter w (sRow w b) t) i
    rw [sRow_power_intertwining w hw t i b]
    unfold rowT
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    exact ih h b
end
end MO155531.Symmetrizer
end OMA155531Flat_0027

section OMA155531Flat_0028
namespace MO155531.MatchingField
open Finset Polynomial
open MO155531.Symmetrizer MO155531.TransferTwo MO155531.TransferBoundary
noncomputable section
abbrev F := FractionRing Poly
abbrev ι : Poly →+* F := algebraMap Poly F
def w (i : ℕ) : F := ι (matchingWeight i)
theorem embedding_injective : Function.Injective ι := IsFractionRing.injective Poly F
theorem w_ne (i : ℕ) : w i ≠ 0 := by
  intro h
  have hm : matchingWeight i = 0 := embedding_injective (by simpa only [w, map_zero] using h)
  have hc := congrArg (fun p : Poly => p.coeff i) hm
  simp [matchingWeight] at hc
  have hn : (0 : ℚ) ≤ i := by positivity
  linarith
theorem matching_field_symmetry (t a b : ℕ) :
    rowIter w (sRow w a) t b = rowIter w (sRow w b) t a :=
  sRow_power_symmetric w w_ne t a b
theorem matching_field_column (t N : ℕ) (ht : t ≤ N) (a : ℕ) :
    ι (iterColumn N (transfer matchingWeight) (basisColumn 0) t a) =
    rightPower w t a := by
  induction t generalizing N a with
  | zero =>
    simp only [iterColumn, basisColumn, rightPower, delta]
    split <;> simp
  | succ t ih =>
    rw [← column_cutoff (N := t+1) (M := N) ht (t+1) (Nat.le_refl _)]
    change ι (∑ b ∈ range (t+1), transfer matchingWeight a b *
      iterColumn (t+1) (transfer matchingWeight) (basisColumn 0) t b) =
      ∑ b ∈ range (t+1), (if a ≤ b+1 then w b else 0) * rightPower w t b
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_mul, ih (t+1) (by omega) b]
    by_cases ha : a ≤ b+1 <;> simp [transfer,ha,w]
theorem matching_field_conjugated (t N : ℕ) (ht : t ≤ N) (a : ℕ) :
    (∑ b ∈ range (t+1), sRow w a b *
      ι (iterColumn N (transfer matchingWeight) (basisColumn 0) t b)) =
      rowIter w (delta 0) t a := by
  simp_rw [matching_field_column t N ht]
  exact sRow_rightPower w w_ne t a
end
end MO155531.MatchingField
end OMA155531Flat_0028

section OMA155531Flat_0029
namespace MO155531.PolynomialRows
open Finset Polynomial MO155531.TransferTwo MO155531.Symmetrizer MO155531.MatchingField
noncomputable section
def ratio (z b : ℕ) : Poly := monomial (b-z) (((b : ℚ)+1) / ((z : ℚ)+1))
theorem ratio_nonnegative (z b : ℕ) : NonnegCoeff (ratio z b) := by
  intro k
  rw [ratio, coeff_monomial]
  split <;> positivity
theorem weight_ratio {z b : ℕ} (h : z ≤ b) :
    matchingWeight z * ratio z b = matchingWeight b := by
  rw [matchingWeight, ratio, monomial_mul_monomial, Nat.add_sub_of_le h]
  unfold matchingWeight
  congr 1
  field_simp
def normalized (i : ℕ) : ℕ → ℕ → Poly
  | 0,b => if b = i+1 then 1 else 0
  | t+1,b => if i-1-t ≤ b then
      ratio (i-1-t) b * ∑ a ∈ range (b+2), normalized i t a else 0
theorem normalized_nonnegative (i t b : ℕ) : NonnegCoeff (normalized i t b) := by
  induction t generalizing b with
  | zero => simp only [normalized]; split <;> first | exact one_nonnegCoeff | exact zero_nonnegCoeff
  | succ t ih =>
    rw [normalized]
    split
    · exact mul_nonnegCoeff (ratio_nonnegative _ _) (sum_nonnegCoeff _ _ (fun a _ => ih a))
    · exact zero_nonnegCoeff
def removed (i t : ℕ) : F := ∏ a ∈ range t, w (i-1-a)
theorem removed_full (i : ℕ) : removed i i = denom w i := by
  unfold removed
  rw [Finset.prod_range_reflect]
  induction i with
  | zero => simp [denom]
  | succ i ih => rw [Finset.prod_range_succ, ih, denom]
theorem normalized_spec (i t b : ℕ) :
    removed i t * ι (normalized i t b) = rowIter w (delta (i+1)) t b := by
  induction t generalizing b with
  | zero =>
    simp only [removed, Finset.prod_range_zero, one_mul, normalized, rowIter, delta]
    split <;> simp
  | succ t ih =>
    by_cases h : i-1-t ≤ b
    · rw [normalized, if_pos h, map_mul, map_sum]
      have hr : w (i-1-t) * ι (ratio (i-1-t) b) = w b := by
        simpa only [w, map_mul] using congrArg ι (weight_ratio h)
      change (∏ a ∈ range (t+1), w (i-1-a)) * _ =
        w b * ∑ a ∈ range (b+2), rowIter w (delta (i+1)) t a
      rw [Finset.prod_range_succ]
      change (removed i t * w (i-1-t)) * _ = _
      calc
        _ = (w (i-1-t) * ι (ratio (i-1-t) b)) *
          (removed i t * ∑ a ∈ range (b+2), ι (normalized i t a)) := by ring
        _ = _ := by simp only [hr, Finset.mul_sum, ih]
    · rw [normalized, if_neg h, map_zero, mul_zero,
        rowIter_delta_support w (i+1) (t+1) b (by omega)]
def sym : ℕ → ℕ → Poly
  | 0,b => if b=0 then 1 else 0
  | i+1,b => normalized (i+1) (i+1) b
theorem sym_nonnegative (i b : ℕ) : NonnegCoeff (sym i b) := by
  cases i with
  | zero => simp only [sym]; split <;> first | exact one_nonnegCoeff | exact zero_nonnegCoeff
  | succ i => exact normalized_nonnegative _ _ _
theorem embed_sym (i b : ℕ) : ι (sym i b) = sRow w i b := by
  cases i with
  | zero => simp only [sym,sRow,delta]; split <;> simp
  | succ i =>
    change ι (normalized (i+1) (i+1) b) = _ / denom w (i+1)
    rw [eq_div_iff (denom_ne_zero w w_ne _), mul_comm]
    simpa only [removed_full] using normalized_spec (i+1) (i+1) b
def rowPower (x : ℕ → Poly) : ℕ → ℕ → Poly
  | 0 => x
  | t+1 => fun b => matchingWeight b * ∑ a ∈ range (b+2), rowPower x t a
theorem rowPower_map (x : ℕ → Poly) (t b : ℕ) :
    ι (rowPower x t b) = rowIter w (fun a => ι (x a)) t b := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih => simp only [rowPower,rowIter,rowT,map_mul,map_sum,ih,w]
def L (t a b : ℕ) : Poly := rowPower (sym a) t b
theorem embed_L (t a b : ℕ) : ι (L t a b) = rowIter w (sRow w a) t b := by
  simp only [L, rowPower_map, embed_sym]
theorem L_symmetric (t a b : ℕ) : L t a b = L t b a := by
  apply embedding_injective
  simp only [embed_L]
  exact matching_field_symmetry t a b
theorem L_nonnegative (t a b : ℕ) : NonnegCoeff (L t a b) := by
  induction t generalizing b with
  | zero => exact sym_nonnegative a b
  | succ t ih => exact mul_nonnegCoeff (matchingWeight_nonnegCoeff _) (sum_nonnegCoeff _ _ (fun k _ => ih k))
end
end MO155531.PolynomialRows
end OMA155531Flat_0029

section OMA155531Flat_0030
namespace MO155531.MarkedHeight
noncomputable section
open Finset Polynomial
abbrev Poly := Polynomial ℚ
def gap (h : ℕ → ℕ) (j : ℕ) : ℕ := h (j + 1) + 1 - h j
theorem cast_gap (h : ℕ → ℕ) (j : ℕ) (hj : h j ≤ h (j + 1) + 1) :
    (gap h j : ℚ) = (h (j + 1) : ℚ) + 1 - (h j : ℚ) := by
  unfold gap
  rw [Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
theorem adjacent_gap_difference (h : ℕ → ℕ) (j : ℕ)
    (hj : h j ≤ h (j + 1) + 1) (hj' : h (j + 1) ≤ h (j + 2) + 1) :
    (gap h j : ℚ) - (gap h (j + 1) : ℚ) =
      2 * (h (j + 1) : ℚ) - (h j : ℚ) - (h (j + 2) : ℚ) := by
  rw [cast_gap h j hj, cast_gap h (j + 1) hj']
  ring
def pathDefect (h : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, h (i + 1)
def pathMultiplicity (h : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ range n, (h (i + 1) + 1)
def closingWeight (h : ℕ → ℕ) (n : ℕ) : Poly :=
  ∏ i ∈ range n, Polynomial.monomial (h (i + 1)) ((h (i + 1) : ℚ) + 1)
theorem closingWeight_eq (h : ℕ → ℕ) (n : ℕ) :
    closingWeight h n =
      Polynomial.monomial (pathDefect h n) (pathMultiplicity h n : ℚ) := by
  induction n with
  | zero =>
    simp [closingWeight, pathDefect, pathMultiplicity, Polynomial.monomial_zero_one]
  | succ n ih =>
    have hw : closingWeight h (n + 1) = closingWeight h n *
        Polynomial.monomial (h (n + 1)) ((h (n + 1) : ℚ) + 1) := by
      simp only [closingWeight, Finset.prod_range_succ]
    have hd : pathDefect h (n + 1) = pathDefect h n + h (n + 1) := by
      simp only [pathDefect, Finset.sum_range_succ]
    have hm : pathMultiplicity h (n + 1) =
        pathMultiplicity h n * (h (n + 1) + 1) := by
      simp only [pathMultiplicity, Finset.prod_range_succ]
    rw [hw, ih, Polynomial.monomial_mul_monomial, hd, hm, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
variable {α : Type*}
def moment (paths : Finset α) (defect mult : α → ℕ) (mark : α → ℚ) : Poly :=
  ∑ p ∈ paths, Polynomial.monomial (defect p) ((mult p : ℚ) * mark p)
theorem moment_add (paths : Finset α) (defect mult : α → ℕ) (f g : α → ℚ) :
    moment paths defect mult (fun p => f p + g p) =
      moment paths defect mult f + moment paths defect mult g := by
  simp only [moment, mul_add, map_add, Finset.sum_add_distrib]
theorem moment_sub (paths : Finset α) (defect mult : α → ℕ) (f g : α → ℚ) :
    moment paths defect mult (fun p => f p - g p) =
      moment paths defect mult f - moment paths defect mult g := by
  simp only [moment, mul_sub, map_sub, Finset.sum_sub_distrib]
def heightMoment (paths : Finset α) (defect mult : α → ℕ)
    (height : α → ℕ → ℕ) (j : ℕ) : Poly :=
  moment paths defect mult (fun p => (height p j : ℚ))
def openerMoment (paths : Finset α) (defect mult : α → ℕ)
    (height : α → ℕ → ℕ) (j : ℕ) : Poly :=
  moment paths defect mult (fun p => (gap (height p) j : ℚ))
def curvatureMoment (paths : Finset α) (defect mult : α → ℕ)
    (height : α → ℕ → ℕ) (j : ℕ) : Poly :=
  moment paths defect mult (fun p =>
    2 * (height p (j + 1) : ℚ) - (height p j : ℚ) - (height p (j + 2) : ℚ))
theorem heightMoment_as_closing_product (paths : Finset α)
    (height : α → ℕ → ℕ) (n j : ℕ) :
    heightMoment paths (fun p => pathDefect (height p) n)
        (fun p => pathMultiplicity (height p) n) height j =
      ∑ p ∈ paths, Polynomial.C (height p j : ℚ) * closingWeight (height p) n := by
  unfold heightMoment moment
  apply Finset.sum_congr rfl
  intro p _
  rw [closingWeight_eq, Polynomial.C_mul_monomial, mul_comm (height p j : ℚ)]
theorem opener_sub_eq_curvature (paths : Finset α) (defect mult : α → ℕ)
    (height : α → ℕ → ℕ) (j : ℕ)
    (steps : ∀ p ∈ paths, height p j ≤ height p (j + 1) + 1 ∧
      height p (j + 1) ≤ height p (j + 2) + 1) :
    openerMoment paths defect mult height j - openerMoment paths defect mult height (j + 1) =
      curvatureMoment paths defect mult height j := by
  unfold openerMoment curvatureMoment
  rw [← moment_sub]
  unfold moment
  apply Finset.sum_congr rfl
  intro p hp
  exact congrArg (fun c : ℚ => Polynomial.monomial (defect p) ((mult p : ℚ) * c))
    (adjacent_gap_difference (height p) j (steps p hp).1 (steps p hp).2)
theorem curvature_eq_heightMoments (paths : Finset α) (defect mult : α → ℕ)
    (height : α → ℕ → ℕ) (j : ℕ) :
    curvatureMoment paths defect mult height j =
      2 * heightMoment paths defect mult height (j + 1) -
        heightMoment paths defect mult height j - heightMoment paths defect mult height (j + 2) := by
  simp only [curvatureMoment, heightMoment, two_mul, ← moment_add, ← moment_sub]
theorem openerMoment_sub (paths : Finset α) (defect mult : α → ℕ)
    (height : α → ℕ → ℕ) (j : ℕ)
    (steps : ∀ p ∈ paths, height p j ≤ height p (j + 1) + 1 ∧
      height p (j + 1) ≤ height p (j + 2) + 1) :
    openerMoment paths defect mult height j - openerMoment paths defect mult height (j + 1) =
      2 * heightMoment paths defect mult height (j + 1) -
        heightMoment paths defect mult height j - heightMoment paths defect mult height (j + 2) :=
  (opener_sub_eq_curvature paths defect mult height j steps).trans
    (curvature_eq_heightMoments paths defect mult height j)
def openerMass (paths : Finset α) (score mult : α → ℕ)
    (height : α → ℕ → ℕ) (a j : ℕ) : ℕ :=
  ∑ p ∈ paths.filter (fun p => score p = a), mult p * gap (height p) j
theorem openerMoment_coeff (paths : Finset α) (defect score mult : α → ℕ)
    (height : α → ℕ → ℕ) (K a j : ℕ) (ha : a ≤ K)
    (balance : ∀ p ∈ paths, defect p + score p = K) :
    (openerMoment paths defect mult height j).coeff (K - a) =
      (openerMass paths score mult height a j : ℚ) := by
  classical
  unfold openerMoment moment openerMass
  rw [Polynomial.finsetSum_coeff]
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_filter, Polynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum := balance p hp
  have hiff : defect p = K - a ↔ score p = a := by omega
  by_cases hpa : score p = a
  · simp [hpa, hiff.mpr hpa]
  · have hd : defect p ≠ K - a := fun he => hpa (hiff.mp he)
    simp [hpa, hd]
theorem curvature_coeff_eq_sub_counts (paths : Finset α) (defect score mult : α → ℕ)
    (height : α → ℕ → ℕ) (K a j : ℕ) (ha : a ≤ K)
    (balance : ∀ p ∈ paths, defect p + score p = K)
    (steps : ∀ p ∈ paths, height p j ≤ height p (j + 1) + 1 ∧
      height p (j + 1) ≤ height p (j + 2) + 1) :
    (curvatureMoment paths defect mult height j).coeff (K - a) =
      (openerMass paths score mult height a j : ℚ) -
      (openerMass paths score mult height a (j + 1) : ℚ) := by
  rw [← opener_sub_eq_curvature paths defect mult height j steps, Polynomial.coeff_sub,
    openerMoment_coeff paths defect score mult height K a j ha balance,
    openerMoment_coeff paths defect score mult height K a (j + 1) ha balance]
theorem openerMass_mono_of_transfer (paths : Finset α) (defect score mult : α → ℕ)
    (height : α → ℕ → ℕ) (K a j : ℕ) (ha : a ≤ K)
    (balance : ∀ p ∈ paths, defect p + score p = K)
    (steps : ∀ p ∈ paths, height p j ≤ height p (j + 1) + 1 ∧
      height p (j + 1) ≤ height p (j + 2) + 1)
    (P : Poly) (rep : P = 2 * heightMoment paths defect mult height (j + 1) -
      heightMoment paths defect mult height j - heightMoment paths defect mult height (j + 2))
    (hnonneg : 0 ≤ P.coeff (K - a)) :
    openerMass paths score mult height a (j + 1) ≤ openerMass paths score mult height a j := by
  rw [rep, ← curvature_eq_heightMoments paths defect mult height j,
    curvature_coeff_eq_sub_counts paths defect score mult height K a j ha balance steps] at hnonneg
  exact_mod_cast (sub_nonneg.mp hnonneg)
end
end MO155531.MarkedHeight
end OMA155531Flat_0030

section OMA155531Flat_0031
namespace MO155531.PathTransfer
open Finset Polynomial
open MO155531.TransferTwo MO155531.TransferBoundary
noncomputable section
abbrev Profile (N t : ℕ) := Fin t → Fin N
def height {N t : ℕ} (start : ℕ) (p : Profile N t) : ℕ → ℕ
  | 0 => start
  | i + 1 => if h : i < t then (p ⟨i, h⟩).val else 0
@[simp] theorem height_zero {N t : ℕ} (start : ℕ) (p : Profile N t) :
    height start p 0 = start := rfl
@[simp] theorem height_cons_succ {N t : ℕ} (start : ℕ) (c : Fin N)
    (p : Profile N t) (i : ℕ) :
    height start (Fin.cons c p) (i + 1) = height c.val p i := by
  cases i with
  | zero => simp [height]
  | succ i =>
    by_cases hi : i < t
    · have hi' : i + 1 < t + 1 := by omega
      simp only [height, dif_pos hi, dif_pos hi']
      change (Fin.cons (α := fun _ : Fin (t + 1) => Fin N) c p
        ((⟨i, hi⟩ : Fin t).succ)).val = (p ⟨i, hi⟩).val
      rw [Fin.cons_succ]
    · have hi' : ¬ i + 1 < t + 1 := by omega
      simp [height, hi, hi']
def walkWeight {N t : ℕ} (T : Kernel) (start : ℕ) (p : Profile N t) : Poly :=
  ∏ i ∈ Finset.range t, T (height start p i) (height start p (i + 1))
@[simp] theorem walkWeight_cons {N t : ℕ} (T : Kernel) (start : ℕ) (c : Fin N)
    (p : Profile N t) :
    walkWeight T start (Fin.cons c p) = T start c.val * walkWeight T c.val p := by
  unfold walkWeight
  rw [Finset.prod_range_succ']
  simp only [height_cons_succ, height_zero]
  exact mul_comm _ _
theorem sumProfiles_succ {N t : ℕ} (F : Profile N (t + 1) → Poly) :
    ∑ p, F p = ∑ c : Fin N, ∑ p : Profile N t, F (Fin.cons c p) := by
  classical
  calc
    _ = ∑ z : Fin N × Profile N t, F ((Fin.consEquiv (fun _ : Fin (t+1) => Fin N)) z) :=
      ((Fin.consEquiv (fun _ : Fin (t+1) => Fin N)).sum_comp F).symm
    _ = _ := by rw [Fintype.sum_prod_type] <;> rfl
theorem walkSum (N t : ℕ) (T : Kernel) (f : ℕ → Poly) (start : ℕ) :
    (∑ p : Profile N t, walkWeight T start p * f (height start p t)) =
      iterColumn N T f t start := by
  classical
  induction t generalizing start with
  | zero => simp [walkWeight, height, iterColumn, Profile, Fintype.card_fun]
  | succ t ih =>
    rw [sumProfiles_succ]
    simp only [walkWeight_cons, height_cons_succ, mul_assoc, ← Finset.mul_sum]
    simp_rw [ih]
    exact Fin.sum_univ_eq_sum_range (fun c => T start c * iterColumn N T f t c) N
theorem markedWalkSum (N l r : ℕ) (T : Kernel) (mark f : ℕ → Poly) (start : ℕ) :
    (∑ p : Profile N (l + r), walkWeight T start p *
        (mark (height start p l) * f (height start p (l+r)))) =
      iterColumn N T (fun h => mark h * iterColumn N T f r h) l start := by
  classical
  induction l generalizing start with
  | zero =>
    have base (k : ℕ) :
        (∑ p : Profile N k, walkWeight T start p *
          (mark (height start p 0) * f (height start p k))) =
        mark start * iterColumn N T f k start := by
      simp only [height_zero]
      rw [← walkSum N k T f start, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    calc
      _ = mark start * iterColumn N T f (0 + r) start := base (0 + r)
      _ = _ := by rw [Nat.zero_add] <;> rfl
  | succ l ih =>
    rw [Nat.succ_add, sumProfiles_succ]
    simp only [walkWeight_cons, height_cons_succ, mul_assoc, ← Finset.mul_sum]
    simp_rw [ih]
    exact Fin.sum_univ_eq_sum_range
      (fun c => T start c * iterColumn N T (fun h => mark h * iterColumn N T f r h) l c) N
theorem expand_terminal (N l : ℕ) (T : Kernel) (f : ℕ → Poly) {start : ℕ}
    (hstart : start < N) :
    iterColumn N T f l start =
      ∑ h ∈ Finset.range N, iterColumn N T (basisColumn h) l start * f h := by
  induction l generalizing start with
  | zero =>
    simp only [iterColumn]
    rw [Finset.sum_eq_single_of_mem start (Finset.mem_range.mpr hstart)
      (fun b _ hb => by simp [basisColumn, Ne.symm hb])]
    simp [basisColumn]
  | succ l ih =>
    change (∑ b ∈ Finset.range N, T start b * iterColumn N T f l b) =
      ∑ h ∈ Finset.range N,
        (∑ b ∈ Finset.range N, T start b * iterColumn N T (basisColumn h) l b) * f h
    calc
      _ = ∑ b ∈ Finset.range N, T start b *
            (∑ h ∈ Finset.range N, iterColumn N T (basisColumn h) l b * f h) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [← ih (start := b) (Finset.mem_range.mp hb)]
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
def Admissible {N t : ℕ} (start : ℕ) (p : Profile N t) : Prop :=
  ∀ i < t, height start p i ≤ height start p (i + 1) + 1
def closedProfiles (N t start finish : ℕ) : Finset (Profile N t) := by
  classical
  exact Finset.univ.filter (fun p => Admissible start p ∧ height start p t = finish)
theorem weight_of_admissible {N t start : ℕ} {p : Profile N t} (hp : Admissible start p) :
    walkWeight (transfer matchingWeight) start p =
      MO155531.MarkedHeight.closingWeight (height start p) t := by
  unfold walkWeight MO155531.MarkedHeight.closingWeight
  apply Finset.prod_congr rfl
  intro i hi
  simp [transfer, matchingWeight, hp i (Finset.mem_range.mp hi)]
theorem weight_of_inadmissible {N t start : ℕ} {p : Profile N t} (hp : ¬ Admissible start p) :
    walkWeight (transfer matchingWeight) start p = 0 := by
  classical
  unfold Admissible at hp
  push_neg at hp
  obtain ⟨i, hi, hbad⟩ := hp
  unfold walkWeight
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
  simp [transfer, show ¬ height start p i ≤ height start p (i + 1) + 1 by omega]
theorem markedMatchingProfiles (N l r start finish : ℕ) (hstart : start < N) :
    (∑ p ∈ closedProfiles N (l+r) start finish,
        (height start p l : Poly) * MO155531.MarkedHeight.closingWeight (height start p) (l+r)) =
      ∑ h ∈ Finset.range N, (h : Poly) *
        iterColumn N (transfer matchingWeight) (basisColumn h) l start *
        iterColumn N (transfer matchingWeight) (basisColumn finish) r h := by
  classical
  let T := transfer matchingWeight
  calc
    _ = ∑ p : Profile N (l+r), walkWeight T start p *
        ((height start p l : Poly) * basisColumn finish (height start p (l+r))) := by
      unfold closedProfiles
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : Admissible start p
      · by_cases he : height start p (l+r) = finish
        · simp [T, hp, he, basisColumn, weight_of_admissible hp, mul_comm]
        · simp [T, hp, he, basisColumn]
      · simp [T, hp, weight_of_inadmissible hp]
    _ = iterColumn N T (fun h => (h : Poly) * iterColumn N T (basisColumn finish) r h)
          l start := markedWalkSum N l r T (fun h => (h : Poly)) (basisColumn finish) start
    _ = _ := by
      rw [expand_terminal N l T _ hstart]
      apply Finset.sum_congr rfl
      intro h _
      dsimp [T]
      ring
end
end MO155531.PathTransfer
end OMA155531Flat_0031

section OMA155531Flat_0032
namespace MO155531.LastStep
open Finset
open MO155531.TransferTwo MO155531.TransferBoundary MO155531.PathTransfer
noncomputable section
theorem apply_basis (N : ℕ) (T : Kernel) (a b : ℕ) (hb : b < N) :
    applyColumn N T (basisColumn b) a = T a b := by
  unfold applyColumn
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.mpr hb)
    (fun c _ hc => by simp [basisColumn, hc])]
  simp [basisColumn]
theorem last_step (w : ℕ → Poly) (N t a b : ℕ) (ha : a < N) (hb : b + 2 ≤ N) :
    iterColumn N (transfer w) (basisColumn b) (t + 1) a =
      w b * ∑ h ∈ range (b + 2), iterColumn N (transfer w) (basisColumn h) t a := by
  calc
    _ = iterColumn N (transfer w) (applyColumn N (transfer w) (basisColumn b)) t a :=
      congrFun (shift_initial_column N (transfer w) (basisColumn b) t).symm a
    _ = ∑ h ∈ range N, iterColumn N (transfer w) (basisColumn h) t a *
          applyColumn N (transfer w) (basisColumn b) h :=
      expand_terminal N t (transfer w) _ ha
    _ = ∑ h ∈ range N, iterColumn N (transfer w) (basisColumn h) t a *
          transfer w h b := by
      apply Finset.sum_congr rfl
      intro h _
      rw [apply_basis N (transfer w) h b (by omega)]
    _ = ∑ h ∈ range (b + 2), iterColumn N (transfer w) (basisColumn h) t a *
          transfer w h b := by
      symm
      apply Finset.sum_subset (Finset.range_mono hb)
      intro h _ hnot
      have hout : ¬ h ≤ b + 1 := by
        intro hle
        exact hnot (Finset.mem_range.mpr (by omega))
      simp [transfer, hout]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h hh
      have := Finset.mem_range.mp hh
      simp only [transfer, if_pos (show h ≤ b + 1 by omega), mul_comm]
theorem map_entry_eq_rowIter {F : Type*} [Field F] (φ : Poly →+* F)
    (w : ℕ → Poly) (N a : ℕ) (ha : a < N) (t : ℕ) :
    ∀ b, b + t < N →
      φ (iterColumn N (transfer w) (basisColumn b) t a) =
        Symmetrizer.rowIter (fun h => φ (w h)) (Symmetrizer.delta a) t b := by
  induction t with
  | zero =>
    intro b _
    by_cases hab : a = b
    · subst b
      simp [iterColumn, basisColumn, Symmetrizer.rowIter, Symmetrizer.delta]
    · simp [iterColumn, basisColumn, Symmetrizer.rowIter, Symmetrizer.delta, hab, Ne.symm hab]
  | succ t ih =>
    intro b hb
    rw [last_step w N t a b ha (by omega), map_mul, map_sum]
    change φ (w b) * _ =
      φ (w b) * ∑ h ∈ range (b + 2),
        Symmetrizer.rowIter (fun k => φ (w k)) (Symmetrizer.delta a) t h
    apply congrArg (fun z : F => φ (w b) * z)
    apply Finset.sum_congr rfl
    intro h hh
    exact ih h (by have := Finset.mem_range.mp hh; omega)
end
end MO155531.LastStep
end OMA155531Flat_0032

section OMA155531Flat_0033
namespace MO155531.ProfileCurvature
open Finset Polynomial
open MO155531.TransferTwo MO155531.TransferBoundary MO155531.PathTransfer
noncomputable section
theorem closedGapDifference (n j : ℕ) (hj : j + 2 ≤ n) :
    let H : ℕ → Poly := fun k =>
      ∑ h ∈ Finset.range (n + 1), (h : Poly) *
        iterColumn (n+1) (transfer matchingWeight) (basisColumn h) k 0 *
        iterColumn (n+1) (transfer matchingWeight) (basisColumn 0) (n-k) h
    (∑ p ∈ closedProfiles (n+1) n 0 0,
      ((MO155531.MarkedHeight.gap (height 0 p) j : Poly) -
       (MO155531.MarkedHeight.gap (height 0 p) (j+1) : Poly)) *
        MO155531.MarkedHeight.closingWeight (height 0 p) n) =
      2 * H (j+1) - H j - H (j+2) := by
  classical
  let H (k : ℕ) : Poly :=
    ∑ h ∈ Finset.range (n + 1), (h : Poly) *
      iterColumn (n+1) (transfer matchingWeight) (basisColumn h) k 0 *
      iterColumn (n+1) (transfer matchingWeight) (basisColumn 0) (n-k) h
  change _ = 2 * H (j+1) - H j - H (j+2)
  let M (k len : ℕ) : Poly :=
    ∑ p ∈ closedProfiles (n+1) len 0 0,
      (height 0 p k : Poly) * MO155531.MarkedHeight.closingWeight (height 0 p) len
  have hmark (k : ℕ) (hk : k ≤ n) : M k n = H k := by
    have hlen : k + (n-k) = n := by omega
    have hm : M k (k + (n-k)) = H k :=
      markedMatchingProfiles (n+1) k (n-k) 0 0 (by omega)
    exact (congrArg (M k) hlen).symm.trans hm
  calc
    _ = ∑ p ∈ closedProfiles (n+1) n 0 0,
          (2 * (height 0 p (j+1) : Poly) - (height 0 p j : Poly) -
            (height 0 p (j+2) : Poly)) * MO155531.MarkedHeight.closingWeight (height 0 p) n := by
      apply Finset.sum_congr rfl
      intro p hp
      have hmem : p ∈ Finset.univ.filter
          (fun q : Profile (n+1) n => Admissible 0 q ∧ height 0 q n = 0) := hp
      have hadm := (Finset.mem_filter.mp hmem).2.1
      have h₁ := hadm j (by omega)
      have h₂ := hadm (j+1) (by omega)
      simp only [MO155531.MarkedHeight.gap, Nat.cast_sub h₁, Nat.cast_sub h₂,
        Nat.cast_add, Nat.cast_one]
      ring
    _ = 2 * M (j+1) n - M j n - M (j+2) n := by
      simp only [M, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
    _ = _ := by rw [hmark (j+1) (by omega), hmark j (by omega), hmark (j+2) hj]
end
end MO155531.ProfileCurvature
end OMA155531Flat_0033

section OMA155531Flat_0034
namespace MO155531.ActualConjugation
open Finset
open MO155531.TransferTwo MO155531.TransferBoundary MO155531.Curvature
open MO155531.PolynomialRows MO155531.MatchingField MO155531.Symmetrizer
open MO155531.PathTransfer
noncomputable section
abbrev leftRow (t : ℕ) := rowPower (basisColumn 0) t
theorem embed_leftRow (t h : ℕ) : ι (leftRow t h) = rowIter w (delta 0) t h := by
  have he : (fun a => ι (basisColumn 0 a)) = (delta 0 : ℕ → F) := by
    funext a
    by_cases ha : a = 0 <;> simp [basisColumn, delta, ha]
  rw [leftRow, rowPower_map, he]
theorem sym_matchingColumn (N t h : ℕ) (ht : t < N) :
    applyColumn N sym (matchingColumn N t) h = leftRow t h := by
  apply embedding_injective
  rw [embed_leftRow]
  unfold applyColumn
  rw [map_sum]
  simp only [map_mul, embed_sym]
  calc
    _ = ∑ b ∈ range (t + 1), sRow w h b * ι (matchingColumn N t b) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro b _ hb
      have htb : t < b := by
        by_contra! hle
        exact hb (Finset.mem_range.mpr (by omega))
      have hz : matchingColumn N t b = 0 := column_support N t b htb
      rw [hz, map_zero, mul_zero]
    _ = _ := matching_field_conjugated t N (by omega) h
theorem entry_eq_leftRow (N t h : ℕ) (hh : h + t < N) :
    iterColumn N (transfer matchingWeight) (basisColumn h) t 0 = leftRow t h := by
  apply embedding_injective
  rw [embed_leftRow]
  exact LastStep.map_entry_eq_rowIter ι matchingWeight N 0 (by omega) t h hh
def H (n t : ℕ) : Poly :=
  ∑ h ∈ range (n + 1), (h : Poly) *
    iterColumn (n + 1) (transfer matchingWeight) (basisColumn h) t 0 *
    matchingColumn (n + 1) (n - t) h
theorem mixed_height (n t s : ℕ) (ht : t + s = n) :
    (∑ h ∈ range (n + 1), (h : Poly) * leftRow t h * matchingColumn (n + 1) s h) =
      H n t := by
  unfold H
  rw [show n - t = s by omega]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : h ≤ s
  · rw [entry_eq_leftRow (n + 1) t h (by omega)]
  · have hz : matchingColumn (n + 1) s h = 0 := column_support _ _ _ (by omega)
    rw [hz, mul_zero, mul_zero]
theorem height_profile (n j r : ℕ) (hn : n = j + r + 2) :
    heightCurvature (n + 1) (leftRow j) (leftRow (j + 1)) (leftRow (j + 2))
        (matchingColumn (n + 1) r) (matchingColumn (n + 1) (r + 1))
        (matchingColumn (n + 1) (r + 2)) =
      2 * H n (j + 1) - H n j - H n (j + 2) := by
  unfold heightCurvature
  calc
    _ = 2 * (∑ h ∈ range (n + 1), (h : Poly) *
            leftRow (j + 1) h * matchingColumn (n + 1) (r + 1) h) -
          (∑ h ∈ range (n + 1), (h : Poly) * leftRow j h *
            matchingColumn (n + 1) (r + 2) h) -
          (∑ h ∈ range (n + 1), (h : Poly) * leftRow (j + 2) h *
            matchingColumn (n + 1) r h) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ = _ := by
      rw [mixed_height n (j + 1) (r + 1) (by omega),
        mixed_height n j (r + 2) (by omega), mixed_height n (j + 2) r (by omega)]
theorem factor_right (n j r d : ℕ) (hn : n = j + r + 2) (hd : j = r + d) :
    contract (n + 1)
        (heightKernel (n + 1) (transfer matchingWeight)
          (advanceRows (n + 1) (transfer matchingWeight) sym d) basisRows)
        (iterTwo (n + 1) (transfer matchingWeight) terminalPair r) =
      2 * H n (j + 1) - H n j - H n (j + 2) := by
  rw [← height_profile n j r hn]
  refine matching_factor_of_eval (n + 1) r (by omega) _ _
    (fun k => leftRow (j + k)) (fun k => matchingColumn (n + 1) (r + k)) ?_ ?_
  · intro k hk h _
    rw [advanceRows_matching, show r + k + d = j + k by omega]
    exact sym_matchingColumn _ _ _ (by omega)
  · intro k _ h hh
    exact basisRows_eval _ _ hh
theorem factor_left (n j r d : ℕ) (hn : n = j + r + 2) (hd : r = j + d) :
    contract (n + 1)
        (heightKernel (n + 1) (transfer matchingWeight) sym
          (advanceRows (n + 1) (transfer matchingWeight) basisRows d))
        (iterTwo (n + 1) (transfer matchingWeight) terminalPair j) =
      2 * H n (j + 1) - H n j - H n (j + 2) := by
  rw [← height_profile n j r hn]
  refine matching_factor_of_eval (n + 1) j (by omega) _ _
    (fun k => leftRow (j + k)) (fun k => matchingColumn (n + 1) (r + k)) ?_ ?_
  · intro k hk h _
    exact sym_matchingColumn _ _ _ (by omega)
  · intro k _ h hh
    rw [advanceRows_matching, basisRows_eval _ _ hh, show j + k + d = r + k by omega]
def gapChange (n j : ℕ) : Poly :=
  ∑ p ∈ closedProfiles (n + 1) n 0 0,
    ((MarkedHeight.gap (height 0 p) j : Poly) -
     (MarkedHeight.gap (height 0 p) (j + 1) : Poly)) *
      MarkedHeight.closingWeight (height 0 p) n
theorem gapChange_eq_curvature (n j : ℕ) (hj : j + 2 ≤ n) :
    gapChange n j = 2 * H n (j + 1) - H n j - H n (j + 2) :=
  ProfileCurvature.closedGapDifference n j hj
theorem gapChange_factorization (n j : ℕ) (hj : j + 2 ≤ n) :
    let N := n + 1
    let r := n - j - 2
    let T := transfer matchingWeight
    gapChange n j =
      if j ≤ r then
        contract N (heightKernel N T sym (advanceRows N T basisRows (r - j)))
          (iterTwo N T terminalPair j)
      else
        contract N (heightKernel N T (advanceRows N T sym (j - r)) basisRows)
          (iterTwo N T terminalPair r) := by
  dsimp only
  rw [gapChange_eq_curvature n j hj]
  split
  · exact (factor_left n j (n - j - 2) (n - j - 2 - j) (by omega) (by omega)).symm
  · exact (factor_right n j (n - j - 2) (j - (n - j - 2)) (by omega) (by omega)).symm
end
end MO155531.ActualConjugation
end OMA155531Flat_0034

section OMA155531Flat_0035
namespace MO155531.DeleteColumns
open scoped BigOperators
abbrev Partition := ℕ → ℕ
structure Fit (D U d : ℕ) (p : Partition) : Prop where
  endRows : ∀ r, D ≤ r → p r = 0
  down : ∀ r, p (r+1) ≤ p r
  cap : ∀ r, p r ≤ U
  stair : ∀ r, d - (r+1) ≤ p r
def prior (U : ℕ) (p : Partition) : ℕ → ℕ
  | 0 => U
  | s+1 => p s
def colGap (U d : ℕ) (p : Partition) : ℕ := prior U p d - p d
def eraseCols (d t : ℕ) (p : Partition) : Partition :=
  fun r => if r < d then p r - t else p r
def addCols (d t : ℕ) (p : Partition) : Partition :=
  fun r => if r < d then p r + t else p r
private theorem down_le {D U d : ℕ} {p : Partition} (v : Fit D U d p)
    {a b : ℕ} (hab : a ≤ b) : p b ≤ p a := by
  induction b, hab using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => exact Nat.le_trans (v.down b) ih
private theorem gap_room {D U d t : ℕ} {p : Partition} (v : Fit D U d p)
    (mark : t ≤ colGap U d p) : p d + t ≤ prior U p d := by
  have hv : p d ≤ prior U p d := by
    cases d with
    | zero => exact v.cap 0
    | succ k => exact v.down k
  unfold colGap at mark
  omega
private theorem top_room {D U d t : ℕ} {p : Partition} (v : Fit D U d p)
    (mark : t ≤ colGap U d p) {r : ℕ} (hr : r < d) : p d + t ≤ p r := by
  have room := gap_room v mark
  cases d with
  | zero => omega
  | succ k =>
    change p (k+1) + t ≤ p k at room
    exact Nat.le_trans room (down_le v (by omega : r ≤ k))
theorem eraseCols_fit {D U d t : ℕ} {p : Partition} (v : Fit D U d p)
    (mark : t ≤ colGap U d p) : Fit D (U-t) (d-t) (eraseCols d t p) := by
  have priorCap : prior U p d ≤ U := by
    cases d with
    | zero => exact Nat.le_refl _
    | succ k => exact v.cap k
  have room := gap_room v mark
  constructor
  · intro r hr
    have hz := v.endRows r hr
    by_cases h : r < d <;> simp [eraseCols,h,hz]
  · intro r
    have hd := v.down r
    by_cases h : r+1 < d
    · have h' : r < d := by omega
      simpa [eraseCols,h,h'] using Nat.sub_le_sub_right hd t
    · by_cases h' : r < d
      · have eq : r+1 = d := by omega
        have hw := top_room v mark h'
        simp only [eraseCols, if_neg h, if_pos h']
        rw [eq]
        exact Nat.le_sub_of_add_le hw
      · simpa [eraseCols,h,h'] using hd
  · intro r
    by_cases h : r < d
    · simpa [eraseCols,h] using Nat.sub_le_sub_right (v.cap r) t
    · have hv := down_le v (by omega : d ≤ r)
      simp only [eraseCols,if_neg h]
      omega
  · intro r
    have hv := v.stair r
    by_cases h : r < d
    · simp only [eraseCols, if_pos h]
      omega
    · simp only [eraseCols, if_neg h]
      omega
theorem addCols_fit {D U d t : ℕ} {p : Partition} (hd : d ≤ D) (ht : t ≤ U)
    (v : Fit D (U-t) (d-t) p) : Fit D U d (addCols d t p) := by
  constructor
  · intro r hr
    have h : ¬ r < d := by omega
    simpa [addCols,h] using v.endRows r hr
  · intro r
    have hv := v.down r
    by_cases h : r+1 < d
    · have h' : r < d := by omega
      simpa [addCols,h,h'] using Nat.add_le_add_right hv t
    · by_cases h' : r < d
      · simp only [addCols,if_neg h,if_pos h']
        omega
      · simpa [addCols,h,h'] using hv
  · intro r
    have hv := v.cap r
    by_cases h : r < d <;> simp [addCols,h] <;> omega
  · intro r
    have hv := v.stair r
    by_cases h : r < d <;> simp [addCols,h] <;> omega
theorem addCols_gap {D U d t : ℕ} {p : Partition} (ht : t ≤ U)
    (v : Fit D (U-t) (d-t) p) : t ≤ colGap U d (addCols d t p) := by
  cases d with
  | zero =>
    have hv := v.cap 0
    simpa [colGap,prior,addCols] using (show t ≤ U - p 0 by omega)
  | succ r =>
    have hv := v.down r
    simpa [colGap,prior,addCols] using (show t ≤ p r + t - p (r+1) by omega)
theorem erase_add (d t : ℕ) (p : Partition) : eraseCols d t (addCols d t p) = p := by
  funext r
  by_cases h : r < d <;> simp [eraseCols,addCols,h]
theorem add_erase {D U d t : ℕ} {p : Partition} (v : Fit D U d p)
    (mark : t ≤ colGap U d p) : addCols d t (eraseCols d t p) = p := by
  funext r
  by_cases h : r < d
  · have hw := top_room v mark h
    simp only [addCols,eraseCols,if_pos h]
    exact Nat.sub_add_cancel (by omega)
  · simp [addCols,eraseCols,h]
theorem colGap_le_width {D U d : ℕ} {p : Partition} (v : Fit D U d p) :
    colGap U d p ≤ U := by
  have h : prior U p d ≤ U := by
    cases d with
    | zero => exact Nat.le_refl _
    | succ k => exact v.cap k
  unfold colGap
  omega
abbrev Marked (D U d t : ℕ) := {p : Partition // Fit D U d p ∧ t ≤ colGap U d p}
abbrev Reduced (D U d t : ℕ) := {p : Partition // Fit D (U-t) (d-t) p}
def deletionEquiv (D U d t : ℕ) (hd : d ≤ D) (ht : t ≤ U) :
    Marked D U d t ≃ Reduced D U d t where
  toFun p := ⟨eraseCols d t p.val, eraseCols_fit p.property.1 p.property.2⟩
  invFun q := ⟨addCols d t q.val, addCols_fit hd ht q.property, addCols_gap ht q.property⟩
  left_inv p := Subtype.ext (add_erase p.property.1 p.property.2)
  right_inv q := Subtype.ext (erase_add d t q.val)
def area (D : ℕ) (p : Partition) : ℕ := ∑ r ∈ Finset.range D, p r
private theorem bandArea (D d t : ℕ) (hd : d ≤ D) :
    (∑ r ∈ Finset.range D, if r < d then t else 0) = d*t := by
  have hset : (Finset.range D).filter (fun r => r < d) = Finset.range d := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  calc
    _ = ∑ _r ∈ (Finset.range D).filter (fun r => r < d), t :=
      (Finset.sum_filter (s := Finset.range D) (fun r => r < d) (fun _ => t)).symm
    _ = _ := by simp [hset]
theorem area_add (D d t : ℕ) (hd : d ≤ D) (p : Partition) :
    area D (addCols d t p) = area D p + d*t := by
  calc
    _ = ∑ r ∈ Finset.range D, (p r + (if r < d then t else 0)) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : r < d <;> simp [addCols,h]
    _ = _ := by simp only [Finset.sum_add_distrib, bandArea D d t hd, area]
theorem area_erase {D U d t : ℕ} {p : Partition} (hd : d ≤ D) (v : Fit D U d p)
    (mark : t ≤ colGap U d p) : area D (eraseCols d t p) + d*t = area D p := by
  calc
    _ = area D (addCols d t (eraseCols d t p)) := (area_add D d t hd _).symm
    _ = _ := congrArg (area D) (add_erase v mark)
end MO155531.DeleteColumns
end OMA155531Flat_0035

section OMA155531Flat_0036
namespace MO155531.RectangleWord
open MO155531.DeleteColumns
def upPrefix (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => upPrefix b k + b k
theorem upPrefix_mono (b : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    upPrefix b i ≤ upPrefix b j := by
  induction j, hij using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih =>
    change upPrefix b i ≤ upPrefix b j + b j
    omega
structure WordFit (D U start : ℕ) (b : ℕ → ℕ) : Prop where
  endRuns : ∀ k, D < k → b k = 0
  ups : upPrefix b (D + 1) = U
  survives : ∀ k, k < D → k + 1 ≤ start + upPrefix b (k + 1)
def toRows (D : ℕ) (b : ℕ → ℕ) : Partition :=
  fun r => upPrefix b (D - r)
theorem toRows_fit {D U start : ℕ} {b : ℕ → ℕ} (w : WordFit D U start b) :
    Fit D U (D + 1 - start) (toRows D b) := by
  constructor
  · intro r hr
    simp [toRows, Nat.sub_eq_zero_of_le hr, upPrefix]
  · intro r
    exact upPrefix_mono b (by omega : D - (r + 1) ≤ D - r)
  · intro r
    exact (upPrefix_mono b (by omega : D - r ≤ D + 1)).trans (le_of_eq w.ups)
  · intro r
    change D + 1 - start - (r + 1) ≤ upPrefix b (D - r)
    by_cases hr : r < D
    · have hk := w.survives (D - (r + 1)) (by omega)
      rw [show D - (r + 1) + 1 = D - r by omega] at hk
      omega
    · have hz : D + 1 - start - (r + 1) = 0 := by omega
      rw [hz]
      exact Nat.zero_le _
def cut (D U : ℕ) (p : Partition) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k ≤ D then p (D - k) else U
def fromRows (D U : ℕ) (p : Partition) : ℕ → ℕ :=
  fun k => cut D U p (k + 1) - cut D U p k
theorem cut_step {D U d : ℕ} {p : Partition} (v : Fit D U d p) (k : ℕ) :
    cut D U p k ≤ cut D U p (k + 1) := by
  by_cases hk : k = 0
  · subst k
    simp [cut]
  · by_cases hs : k + 1 ≤ D
    · have hD : k ≤ D := by omega
      have hindex : D - k = D - (k + 1) + 1 := by omega
      simpa [cut, hk, hD, hs, hindex] using v.down (D - (k + 1))
    · by_cases hD : k ≤ D
      · simpa [cut, hk, hD, hs] using v.cap (D - k)
      · simp [cut, hk, hD, hs]
theorem upPrefix_fromRows {D U d : ℕ} {p : Partition} (v : Fit D U d p) (k : ℕ) :
    upPrefix (fromRows D U p) k = cut D U p k := by
  induction k with
  | zero => simp [upPrefix, cut]
  | succ k ih =>
    change upPrefix (fromRows D U p) k + (cut D U p (k + 1) - cut D U p k) =
      cut D U p (k + 1)
    rw [ih]
    have h := cut_step v k
    omega
theorem fromRows_fit {D U start : ℕ} {p : Partition}
    (v : Fit D U (D + 1 - start) p) : WordFit D U start (fromRows D U p) := by
  constructor
  · intro k hk
    have h0 : k ≠ 0 := by omega
    have hD : ¬ k ≤ D := by omega
    have hs : ¬ k + 1 ≤ D := by omega
    simp [fromRows, cut, h0, hD, hs]
  · rw [upPrefix_fromRows v]
    simp [cut]
  · intro k hk
    rw [upPrefix_fromRows v]
    have hs : k + 1 ≤ D := by omega
    simp only [cut, Nat.add_one_ne_zero, if_false, if_pos hs]
    have hstair := v.stair (D - (k + 1))
    omega
theorem toRows_fromRows {D U d : ℕ} {p : Partition} (v : Fit D U d p) :
    toRows D (fromRows D U p) = p := by
  funext r
  by_cases hr : r < D
  · have h0 : D - r ≠ 0 := by omega
    have hD : D - r ≤ D := by omega
    have hr' : D - (D - r) = r := by omega
    rw [toRows, upPrefix_fromRows v]
    simp [cut, h0, hD, hr']
  · have hD : D ≤ r := by omega
    simp [toRows, Nat.sub_eq_zero_of_le hD, upPrefix, v.endRows r hD]
theorem cut_toRows {D U start : ℕ} {b : ℕ → ℕ} (w : WordFit D U start b)
    {k : ℕ} (hk : k ≤ D + 1) : cut D U (toRows D b) k = upPrefix b k := by
  by_cases h0 : k = 0
  · subst k
    simp [cut, upPrefix]
  · by_cases hD : k ≤ D
    · have hr : D - (D - k) = k := by omega
      simp [cut, h0, hD, toRows, hr]
    · have he : k = D + 1 := by omega
      subst k
      have hs : ¬ D + 1 ≤ D := by omega
      simpa only [cut, Nat.add_one_ne_zero, if_false, if_neg hs] using w.ups.symm
theorem fromRows_toRows {D U start : ℕ} {b : ℕ → ℕ} (w : WordFit D U start b) :
    fromRows D U (toRows D b) = b := by
  funext k
  by_cases hk : k ≤ D
  · rw [fromRows, cut_toRows w (by omega : k + 1 ≤ D + 1),
      cut_toRows w (by omega : k ≤ D + 1)]
    change upPrefix b k + b k - upPrefix b k = b k
    omega
  · have h : D < k := by omega
    exact ((fromRows_fit (toRows_fit w)).endRuns k h).trans (w.endRuns k h).symm
def wordEquiv (D U start : ℕ) :
    {b : ℕ → ℕ // WordFit D U start b} ≃ {p : Partition // Fit D U (D + 1 - start) p} where
  toFun b := ⟨toRows D b.1, toRows_fit b.2⟩
  invFun p := ⟨fromRows D U p.1, fromRows_fit p.2⟩
  left_inv b := Subtype.ext (fromRows_toRows b.2)
  right_inv p := Subtype.ext (toRows_fromRows p.2)
def closingBlocks (b : ℕ → ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => closingBlocks b k ++ List.replicate (b k) true ++ [false]
def middleWord (D : ℕ) (b : ℕ → ℕ) : List Bool :=
  closingBlocks b D ++ List.replicate (b D) true
theorem closingBlocks_ups (b : ℕ → ℕ) (k : ℕ) :
    (closingBlocks b k).count true = upPrefix b k := by
  induction k with
  | zero => simp [closingBlocks, upPrefix]
  | succ k ih => simp [closingBlocks, upPrefix, ih, List.count_replicate]
theorem closingBlocks_downs (b : ℕ → ℕ) (k : ℕ) :
    (closingBlocks b k).count false = k := by
  induction k with
  | zero => simp [closingBlocks]
  | succ k ih => simp [closingBlocks, ih, List.count_replicate]
theorem middleWord_counts {D U start : ℕ} {b : ℕ → ℕ} (w : WordFit D U start b) :
    (middleWord D b).count true = U ∧ (middleWord D b).count false = D := by
  constructor
  · simpa [middleWord, closingBlocks_ups, List.count_replicate, upPrefix] using w.ups
  · simp [middleWord, closingBlocks_downs, List.count_replicate]
def downHeight (start : ℕ) (b : ℕ → ℕ) (k : ℕ) : ℕ :=
  start + upPrefix b (k + 1) - (k + 1)
theorem downHeight_at_row {D r : ℕ} (hr : r < D) (start : ℕ) (b : ℕ → ℕ) :
    downHeight start b (D - (r + 1)) = start + toRows D b r + r - D := by
  unfold downHeight toRows
  rw [show D - (r + 1) + 1 = D - r by omega]
  omega
theorem restored_downHeight {D d start r : ℕ} (hr : r < D) (hsize : D + 1 = start + d)
    (b : ℕ → ℕ) :
    downHeight start b (D - (r + 1)) = r + 1 + toRows D b r - d := by
  rw [downHeight_at_row hr]
  omega
theorem run_at_row {D r : ℕ} (hr : r < D) (b : ℕ → ℕ) :
    b (D - (r + 1)) = toRows D b r - toRows D b (r + 1) := by
  unfold toRows
  rw [show D - r = (D - (r + 1)) + 1 by omega]
  change b (D - (r + 1)) =
    upPrefix b (D - (r + 1)) + b (D - (r + 1)) - upPrefix b (D - (r + 1))
  omega
theorem trailing_run {D U start : ℕ} {b : ℕ → ℕ} (w : WordFit D U start b) :
    b D = U - toRows D b 0 := by
  have h := w.ups
  change upPrefix b D + b D = U at h
  simp only [toRows, Nat.sub_zero]
  omega
end MO155531.RectangleWord
end OMA155531Flat_0036

section OMA155531Flat_0037
namespace MO155531.WordPath
open MO155531.RectangleWord MO155531.PathTransfer
noncomputable section
theorem mem_closed {N t H finish : ℕ} {p : Profile N t} :
    p ∈ closedProfiles N t H finish ↔ Admissible H p ∧ height H p t = finish := by
  classical
  simp [closedProfiles]
def runsOfProfile {N D : ℕ} (H : ℕ) (p : Profile N (D + 1)) (k : ℕ) : ℕ :=
  if k ≤ D then MarkedHeight.gap (height H p) k else 0
theorem prefix_balance {N D H : ℕ} {p : Profile N (D + 1)} (ad : Admissible H p) :
    ∀ k, k ≤ D + 1 →
      H + upPrefix (runsOfProfile H p) k = k + height H p k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [upPrefix]
  | succ k ih =>
    intro hk
    have hi : k ≤ D := by omega
    have h0 := ih (by omega)
    have ha := ad k (by omega)
    change H + (upPrefix (runsOfProfile H p) k + runsOfProfile H p k) =
      (k + 1) + height H p (k + 1)
    rw [show runsOfProfile H p k = height H p (k + 1) + 1 - height H p k by
      simp [runsOfProfile, hi, MarkedHeight.gap]]
    omega
theorem runs_fit {N D H finish U : ℕ} {p : Profile N (D + 1)}
    (ad : Admissible H p) (he : height H p (D + 1) = finish)
    (balance : H + U = D + finish + 1) : WordFit D U H (runsOfProfile H p) := by
  constructor
  · intro k hk
    simp [runsOfProfile, show ¬ k ≤ D by omega]
  · have h := prefix_balance ad (D + 1) le_rfl
    rw [he] at h
    omega
  · intro k hk
    have h := prefix_balance ad (k + 1) (by omega)
    omega
theorem prefix_room {D U H finish : ℕ} {r : ℕ → ℕ} (w : WordFit D U H r)
    (balance : H + U = D + finish + 1) {k : ℕ} (hk : k ≤ D + 1) :
    k ≤ H + upPrefix r k := by
  by_cases he : k = D + 1
  · rw [he, w.ups]
    omega
  · cases k with
    | zero => exact Nat.zero_le _
    | succ j => exact w.survives j (by omega)
def profileOfRuns {D U H finish N : ℕ} {r : ℕ → ℕ} (w : WordFit D U H r)
    (balance : H + U = D + finish + 1) (cutoff : finish + D + 1 < N) :
    Profile N (D + 1) :=
  fun i => ⟨H + upPrefix r (i.val + 1) - (i.val + 1), by
    have hi := i.isLt
    have hp := upPrefix_mono r (by omega : i.val + 1 ≤ D + 1)
    have hu := w.ups
    omega⟩
theorem height_profileOfRuns {D U H finish N : ℕ} {r : ℕ → ℕ}
    (w : WordFit D U H r) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) {k : ℕ} (hk : k ≤ D + 1) :
    height H (profileOfRuns w balance cutoff) k = H + upPrefix r k - k := by
  cases k with
  | zero => simp [upPrefix]
  | succ k =>
    have hi : k < D + 1 := by omega
    simp [height, hi, profileOfRuns]
theorem step_profileOfRuns {D U H finish N : ℕ} {r : ℕ → ℕ}
    (w : WordFit D U H r) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) {k : ℕ} (hk : k ≤ D) :
    height H (profileOfRuns w balance cutoff) (k + 1) + 1 =
      height H (profileOfRuns w balance cutoff) k + r k := by
  rw [height_profileOfRuns w balance cutoff (by omega : k + 1 ≤ D + 1),
      height_profileOfRuns w balance cutoff (by omega : k ≤ D + 1)]
  have h0 := prefix_room w balance (by omega : k ≤ D + 1)
  have h1 := prefix_room w balance (by omega : k + 1 ≤ D + 1)
  change k + 1 ≤ H + (upPrefix r k + r k) at h1
  change H + (upPrefix r k + r k) - (k + 1) + 1 = H + upPrefix r k - k + r k
  omega
theorem profileOfRuns_mem {D U H finish N : ℕ} {r : ℕ → ℕ}
    (w : WordFit D U H r) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) :
    profileOfRuns w balance cutoff ∈ closedProfiles N (D + 1) H finish := by
  apply mem_closed.mpr
  constructor
  · intro k hk
    have hs := step_profileOfRuns w balance cutoff (by omega : k ≤ D)
    omega
  · rw [height_profileOfRuns w balance cutoff (le_rfl : D + 1 ≤ D + 1), w.ups]
    omega
theorem runsOf_profileOf {D U H finish N : ℕ} {r : ℕ → ℕ}
    (w : WordFit D U H r) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) :
    runsOfProfile H (profileOfRuns w balance cutoff) = r := by
  funext k
  by_cases hk : k ≤ D
  · simp only [runsOfProfile, if_pos hk, MarkedHeight.gap]
    have hs := step_profileOfRuns w balance cutoff hk
    omega
  · simp [runsOfProfile, hk, w.endRuns k (by omega)]
theorem profileOf_runsOf {D U H finish N : ℕ} {p : Profile N (D + 1)}
    (ad : Admissible H p) (he : height H p (D + 1) = finish)
    (balance : H + U = D + finish + 1) (cutoff : finish + D + 1 < N) :
    profileOfRuns (runs_fit ad he balance) balance cutoff = p := by
  funext i
  apply Fin.ext
  change H + upPrefix (runsOfProfile H p) (i.val + 1) - (i.val + 1) = (p i).val
  have hi := i.isLt
  have hb := prefix_balance ad (i.val + 1) (by omega)
  have hv : height H p (i.val + 1) = (p i).val := by simp [height, hi]
  rw [hv] at hb
  omega
def wordPathEquiv (D U H finish N : ℕ) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) :
    {r : ℕ → ℕ // WordFit D U H r} ≃
      {p : Profile N (D + 1) // p ∈ closedProfiles N (D + 1) H finish} where
  toFun r := ⟨profileOfRuns r.2 balance cutoff, profileOfRuns_mem r.2 balance cutoff⟩
  invFun p := ⟨runsOfProfile H p.1, runs_fit (mem_closed.mp p.2).1 (mem_closed.mp p.2).2 balance⟩
  left_inv r := Subtype.ext (runsOf_profileOf r.2 balance cutoff)
  right_inv p := Subtype.ext (profileOf_runsOf (mem_closed.mp p.2).1
    (mem_closed.mp p.2).2 balance cutoff)
def closedRectangleEquiv (D U H finish N : ℕ) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) :
    {p : Profile N (D + 1) // p ∈ closedProfiles N (D + 1) H finish} ≃
      {ν : DeleteColumns.Partition // DeleteColumns.Fit D U (D + 1 - H) ν} :=
  (wordPathEquiv D U H finish N balance cutoff).symm.trans (wordEquiv D U H)
theorem closingWeight_last {N D H finish : ℕ} {p : Profile N (D + 1)}
    (hp : p ∈ closedProfiles N (D + 1) H finish) :
    MarkedHeight.closingWeight (height H p) (D + 1) =
      MarkedHeight.closingWeight (height H p) D * TransferTwo.matchingWeight finish := by
  have he := (mem_closed.mp hp).2
  simp only [MarkedHeight.closingWeight, Finset.prod_range_succ, he, TransferTwo.matchingWeight]
theorem middleWeight {D U H finish N : ℕ} {r : ℕ → ℕ}
    (w : WordFit D U H r) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) :
    MarkedHeight.closingWeight (height H (profileOfRuns w balance cutoff)) D =
      ∏ i ∈ Finset.range D, TransferTwo.matchingWeight (downHeight H r i) := by
  unfold MarkedHeight.closingWeight
  apply Finset.prod_congr rfl
  intro i hi
  have hi' : i < D := Finset.mem_range.mp hi
  rw [height_profileOfRuns w balance cutoff (by omega : i + 1 ≤ D + 1)]
  rfl
theorem closingWeight_split {D U H finish N : ℕ} {r : ℕ → ℕ}
    (w : WordFit D U H r) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) :
    MarkedHeight.closingWeight (height H (profileOfRuns w balance cutoff)) (D + 1) =
      (∏ i ∈ Finset.range D, TransferTwo.matchingWeight (downHeight H r i)) *
        TransferTwo.matchingWeight finish := by
  rw [closingWeight_last (profileOfRuns_mem w balance cutoff), middleWeight w balance cutoff]
end
end MO155531.WordPath
end OMA155531Flat_0037

section OMA155531Flat_0038
namespace MO155531.SwitchWeight
open Finset
def rowProd (f : ℕ → ℚ) (lo len : ℕ) : ℚ :=
  ∏ j ∈ Finset.range len, f (lo + j + 1)
theorem rowProd_nonneg (f : ℕ → ℚ) (lo len : ℕ) (hf : ∀ z, 0 ≤ f z) :
    0 ≤ rowProd f lo len := by
  exact Finset.prod_nonneg fun _ _ => hf _
theorem rowProd_append (f : ℕ → ℚ) (lo a b : ℕ) :
    rowProd f lo (a + b) = rowProd f lo a * rowProd f (lo + a) b := by
  unfold rowProd
  rw [Finset.prod_range_add]
  simp only [Nat.add_assoc]
theorem rowProd_shift_le (arm leg : ℕ → ℚ) (x c len : ℕ)
    (hleg : ∀ z, 0 ≤ leg z)
    (hcell : ∀ z, x < z → z ≤ x + len → leg (z + c) ≤ arm z) :
    rowProd leg (x + c) len ≤ rowProd arm x len := by
  unfold rowProd
  apply Finset.prod_le_prod (fun _ _ => hleg _)
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show x + c + j + 1 = x + j + 1 + c by omega]
  exact hcell _ (by omega) (by omega)
theorem switchedRow_le (arm leg : ℕ → ℚ) (γ x y c : ℕ)
    (hγ : γ ≤ x) (hxy : x + c ≤ y)
    (ha : ∀ z, 0 ≤ arm z) (hl : ∀ z, 0 ≤ leg z)
    (hcell : ∀ z, x < z → z ≤ y - c → leg (z + c) ≤ arm z) :
    rowProd arm γ (x - γ) * rowProd leg γ (y - γ) ≤
      rowProd arm γ (y - c - γ) * rowProd leg γ (x + c - γ) := by
  let len := y - (x + c)
  have h₁ : y - γ = (x + c - γ) + len := by dsimp [len]; omega
  have h₂ : y - c - γ = (x - γ) + len := by dsimp [len]; omega
  have h₃ : γ + (x + c - γ) = x + c := by omega
  have h₄ : γ + (x - γ) = x := by omega
  have hblock : rowProd leg (x + c) len ≤ rowProd arm x len :=
    rowProd_shift_le arm leg x c len hl (fun z hz hz' =>
      hcell z hz (by dsimp [len] at hz'; omega))
  calc
    rowProd arm γ (x - γ) * rowProd leg γ (y - γ) =
        (rowProd arm γ (x - γ) * rowProd leg γ (x + c - γ)) *
          rowProd leg (x + c) len := by
            rw [h₁, rowProd_append, h₃]
            ring
    _ ≤ (rowProd arm γ (x - γ) * rowProd leg γ (x + c - γ)) *
          rowProd arm x len :=
      mul_le_mul_of_nonneg_left hblock
        (mul_nonneg (rowProd_nonneg _ _ _ ha) (rowProd_nonneg _ _ _ hl))
    _ = rowProd arm γ (y - c - γ) * rowProd leg γ (x + c - γ) := by
          rw [h₂, rowProd_append, h₄]
          ring
def cellG (d s : ℕ) : ℚ :=
  ((↑(s - d) : ℚ) + 1) / (↑(s - d) : ℚ)
theorem cellG_nonneg (d s : ℕ) : 0 ≤ cellG d s := by
  unfold cellG
  positivity
theorem cellG_eq {d s : ℕ} (h : d < s) :
    cellG d s = ((s : ℚ) + 1 - (d : ℚ)) / ((s : ℚ) - (d : ℚ)) := by
  rw [cellG, Nat.cast_sub h.le]
  congr 1 <;> ring
theorem cellG_den_pos {d s : ℕ} (h : d < s) : (0 : ℚ) < (s : ℚ) - (d : ℚ) := by
  have hh : (d : ℚ) < (s : ℚ) := by exact_mod_cast h
  exact sub_pos.mpr hh
theorem cellG_pos {d s : ℕ} (h : d < s) : 0 < cellG d s := by
  rw [cellG_eq h]
  have hd := cellG_den_pos h
  exact div_pos (by linarith) hd
theorem cellG_antitone {d s v : ℕ} (hs : d < s) (hsv : s ≤ v) :
    cellG d v ≤ cellG d s := by
  have hv : d < v := lt_of_lt_of_le hs hsv
  have hrat : (s : ℚ) ≤ (v : ℚ) := by exact_mod_cast hsv
  rw [cellG_eq hv, cellG_eq hs, div_le_div_iff₀ (cellG_den_pos hv) (cellG_den_pos hs)]
  nlinarith only [hrat]
def armArg (d p u z t : ℕ) : ℕ :=
  u + p + z + (if u ≤ d then t else 0)
def legArg (d p u z t : ℕ) : ℕ :=
  u + p + z + (if p + z ≤ d then t else 0)
theorem armArg_le_legArg (d p u z t : ℕ) :
    armArg d p u z t ≤ legArg d p u (z + t) t := by
  unfold armArg legArg
  split <;> split <;> omega
theorem armArg_valid {d p u z t : ℕ} (hout : d - t < u + p + z) :
    d < armArg d p u z t := by
  unfold armArg
  split <;> omega
theorem oppositeHalf_cell {d p u z t : ℕ} (hout : d - t < u + p + z) :
    cellG d (legArg d p u (z + t) t) ≤ cellG d (armArg d p u z t) :=
  cellG_antitone (armArg_valid hout) (armArg_le_legArg d p u z t)
theorem oppositeHalf_row (d p u γ x y t : ℕ) (hγ : γ ≤ x) (hxy : x + t ≤ y)
    (hout : d - t < u + p + (x + 1)) :
    rowProd (fun z => cellG d (armArg d p u z t)) γ (x - γ) *
      rowProd (fun z => cellG d (legArg d p u z t)) γ (y - γ) ≤
    rowProd (fun z => cellG d (armArg d p u z t)) γ (y - t - γ) *
      rowProd (fun z => cellG d (legArg d p u z t)) γ (x + t - γ) := by
  apply switchedRow_le _ _ γ x y t hγ hxy
    (fun _ => cellG_nonneg _ _) (fun _ => cellG_nonneg _ _)
  intro z hz _
  exact oppositeHalf_cell (by omega)
theorem plain_row (d p u γ x y c : ℕ) (hγ : γ ≤ x) (hxy : x + c ≤ y)
    (hout : d < u + p + (x + 1)) :
    rowProd (fun z => cellG d (u + p + z)) γ (x - γ) *
      rowProd (fun z => cellG d (u + p + z)) γ (y - γ) ≤
    rowProd (fun z => cellG d (u + p + z)) γ (y - c - γ) *
      rowProd (fun z => cellG d (u + p + z)) γ (x + c - γ) := by
  apply switchedRow_le _ _ γ x y c hγ hxy
    (fun _ => cellG_nonneg _ _) (fun _ => cellG_nonneg _ _)
  intro z hz _
  exact cellG_antitone (by omega) (by omega)
theorem weightAt_le_of_inj {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → β) (inj : Set.InjOn f (s : Set α))
    (maps : ∀ x ∈ s, f x ∈ t) (a : α → ℕ) (b : β → ℕ)
    (area : ∀ x ∈ s, b (f x) = a x)
    (v : α → ℚ) (w : β → ℚ) (hweight : ∀ x ∈ s, v x ≤ w (f x))
    (hw : ∀ y ∈ t, 0 ≤ w y) (k : ℕ) :
    (∑ x ∈ s.filter (fun x => a x = k), v x) ≤
      ∑ y ∈ t.filter (fun y => b y = k), w y := by
  classical
  let sk := s.filter (fun x => a x = k)
  let tk := t.filter (fun y => b y = k)
  have subImage : sk.image f ⊆ tk := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxs, hxk⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨maps x hxs, (area x hxs).trans hxk⟩
  change (∑ x ∈ sk, v x) ≤ ∑ y ∈ tk, w y
  calc
    (∑ x ∈ sk, v x) ≤ ∑ x ∈ sk, w (f x) :=
      Finset.sum_le_sum fun x hx => hweight x (Finset.mem_filter.mp hx).1
    _ = ∑ y ∈ sk.image f, w y := by
      symm
      apply Finset.sum_image
      intro x hx y hy h
      exact inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 h
    _ ≤ ∑ y ∈ tk, w y :=
      Finset.sum_le_sum_of_subset_of_nonneg subImage
        (fun y hy _ => hw y (Finset.mem_filter.mp hy).1)
end MO155531.SwitchWeight
end OMA155531Flat_0038

section OMA155531Flat_0039
namespace MO155531.RectWeight
open Finset MO155531.SwitchWeight
def closing (d r b : ℕ) : ℚ := (r : ℚ) + b + 1 - d
theorem closing_pos {d r b : ℕ} (h : d ≤ r+b) : 0 < closing d r b := by
  unfold closing
  have hp : (d : ℚ) < (r : ℚ) + b + 1 := by exact_mod_cast (show d < r + b + 1 by omega)
  linarith
theorem closing_succ {d r b : ℕ} (h : d ≤ r+b) :
    closing d r b * cellG d (r+b+1) = closing d r (b+1) := by
  have hpos := closing_pos h
  rw [cellG_eq (by omega)]
  unfold closing at *
  push_cast
  field_simp <;> ring
theorem closing_times_rowProd (d r b t : ℕ) (h : d ≤ r+b) :
    closing d r b * rowProd (fun z => cellG d (r+z)) b t = closing d r (b+t) := by
  induction t with
  | zero => simp [rowProd]
  | succ t ih =>
    rw [rowProd_append _ b t 1]
    rw [← mul_assoc, ih]
    simp only [rowProd, Finset.prod_range_one, Nat.add_zero]
    simpa only [Nat.add_assoc] using
      (closing_succ (d := d) (r := r) (b := b+t) (by omega))
theorem restored_row_product (d r b t s : ℕ)
    (h : d ≤ r + (b + if r ≤ d then s else 0)) :
    closing d r (b + if r ≤ d then s else 0) *
      rowProd (fun z => cellG d (r + z + if r ≤ d then s else 0)) b t =
    closing d r (b + t + if r ≤ d then s else 0) := by
  let offset := if r ≤ d then s else 0
  have ident : rowProd (fun z => cellG d (r+z+offset)) b t =
      rowProd (fun z => cellG d (r+z)) (b+offset) t := by
    unfold rowProd
    apply Finset.prod_congr rfl
    intro i _
    change cellG d (r + (b+i+1) + offset) = cellG d (r + (b+offset+i+1))
    apply congrArg (cellG d)
    omega
  change closing d r (b+offset) * rowProd (fun z => cellG d (r+z+offset)) b t =
    closing d r (b+t+offset)
  rw [ident, closing_times_rowProd _ _ _ _ h]
  congr 1
  omega
def innerRow (d r : ℕ) : ℕ := d - r
theorem rectangle_closings (d R : ℕ) (v : ℕ → ℕ)
    (hv : ∀ i < R, innerRow d (i+1) ≤ v i) :
    (∏ i ∈ range R, closing d (i+1) (innerRow d (i+1))) *
      (∏ i ∈ range R, rowProd (fun z => cellG d ((i+1)+z)) (innerRow d (i+1))
        (v i - innerRow d (i+1))) =
    ∏ i ∈ range R, ((↑((i+1) + v i - d) : ℚ) + 1) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have h := hv i (mem_range.mp hi)
  have hbase : d ≤ (i+1) + innerRow d (i+1) := by unfold innerRow; omega
  have hfinal : d ≤ (i+1) + v i := by omega
  rw [closing_times_rowProd _ _ _ _ hbase, Nat.add_sub_of_le h]
  unfold closing
  rw [Nat.cast_sub hfinal]
  push_cast
  ring
theorem rectangle_heights (d R : ℕ) (v : ℕ → ℕ)
    (hv : ∀ i < R, innerRow d (i+1) ≤ v i) :
    (∑ i ∈ range R, ((i+1) + innerRow d (i+1) - d)) +
      (∑ i ∈ range R, (v i - innerRow d (i+1))) =
    ∑ i ∈ range R, ((i+1) + v i - d) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := hv i (mem_range.mp hi)
  unfold innerRow at *
  omega
end MO155531.RectWeight
end OMA155531Flat_0039

section OMA155531Flat_0040
namespace MO155531.DeletionWeight
open Finset MO155531.SwitchWeight MO155531.DeleteColumns
noncomputable section
theorem translate_row (f : ℕ → ℚ) (b t c : ℕ) :
    rowProd f (b+c) t = rowProd (fun z => f (z+c)) b t := by
  unfold rowProd
  apply Finset.prod_congr rfl
  intro i _
  change f (b+c+i+1) = f (b+i+1+c)
  apply congrArg f
  omega
theorem split_restored_row (f : ℕ → ℚ) (lo b x shift : ℕ)
    (hlo : lo ≤ b+shift) (hb : b ≤ x) :
    rowProd f lo (x+shift-lo) =
      rowProd f lo (b+shift-lo) * rowProd (fun z => f (z+shift)) b (x-b) := by
  have h : x+shift-lo = (b+shift-lo)+(x-b) := by omega
  rw [h, rowProd_append, show lo+(b+shift-lo) = b+shift by omega, translate_row]
def shifted (d R s : ℕ) (v : Partition) : ℚ := ∏ i ∈ range R,
  rowProd (fun z => cellG d ((i+1)+z+(if i < d then s else 0)))
    (d-s-(i+1)) (v i - (d-s-(i+1)))
def minimum (d s : ℕ) : Partition := fun i => d-s-(i+1)
theorem restore_weight (d R s : ℕ) (v : Partition)
    (hv : ∀ i < R, minimum d s i ≤ v i) :
    shifted d R 0 (addCols d s v) =
    shifted d R 0 (addCols d s (minimum d s)) * shifted d R s v := by
  unfold shifted
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have h := hv i (mem_range.mp hi)
  unfold minimum at *
  simp only [Nat.sub_zero, ite_self, Nat.add_zero]
  by_cases htop : i < d
  · simp only [addCols, if_pos htop]
    simpa only [Nat.add_assoc] using (split_restored_row (fun z => cellG d ((i+1)+z)) (d-(i+1)) (d-s-(i+1)) (v i) s (by omega) h)
  · simp only [addCols, if_neg htop, Nat.add_zero]
    have h1 : d - (i+1) = 0 := by omega
    have h2 : d - s - (i+1) = 0 := by omega
    simp [h1, h2, rowProd]
theorem baseline_stable (d s : ℕ) :
    ∀ R, d ≤ R → shifted d R 0 (addCols d s (minimum d s)) =
      shifted d d 0 (addCols d s (minimum d s)) := by
  intro R hR
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hR
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show d + (k+1) = (d+k)+1 by omega]
    unfold shifted at *
    rw [Finset.prod_range_succ, ih (by omega)]
    have htop : ¬ d+k < d := by omega
    have h1 : d-(d+k+1) = 0 := by omega
    have h2 : d-s-(d+k+1) = 0 := by omega
    simp [minimum, addCols, htop, h1, h2, rowProd]
end
end MO155531.DeletionWeight
end OMA155531Flat_0040

section OMA155531Flat_0041
namespace MO155531.Normalization
open Finset Polynomial MO155531.RectWeight MO155531.TransferTwo MO155531.DeletionWeight
noncomputable section
def heights (d : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ := (i+1) + v i - d
def lower (d i : ℕ) : ℕ := innerRow d (i+1)
def excess (d R : ℕ) (v : ℕ → ℕ) : ℕ := ∑ i ∈ range R, (v i - lower d i)
def product (R : ℕ) (h : ℕ → ℕ) : Poly := ∏ i ∈ range R, matchingWeight (h i)
theorem product_monomial (R : ℕ) (h : ℕ → ℕ) :
    product R h = monomial (∑ i ∈ range R, h i) (∏ i ∈ range R, ((h i : ℚ) + 1)) := by
  induction R with
  | zero => simp [product]
  | succ R ih =>
    unfold product at *
    rw [Finset.prod_range_succ, ih, matchingWeight, Polynomial.monomial_mul_monomial]
    simp only [Finset.sum_range_succ, Finset.prod_range_succ]
theorem lower_height (d i : ℕ) : heights d (lower d) i = (i+1)-d := by
  unfold heights lower innerRow
  omega
theorem baseline_small (d R : ℕ) (h : R ≤ d) : product R (heights d (lower d)) = 1 := by
  unfold product
  apply Finset.prod_eq_one
  intro i hi
  have hu := Finset.mem_range.mp hi
  rw [lower_height, show i+1-d = 0 by omega]
  simp [matchingWeight]
theorem baseline (d a : ℕ) : product (d+a) (heights d (lower d)) =
    ∏ j ∈ range (a+1), matchingWeight j := by
  induction a with
  | zero => simp [baseline_small, matchingWeight]
  | succ a ih =>
    change product ((d+a)+1) _ = _
    unfold product at *
    rw [Finset.prod_range_succ, ih, lower_height,
      show d+a+1-d = a+1 by omega]
    rw [Finset.prod_range_succ (fun j => matchingWeight j) (a+1)]
theorem lower_closing (d i : ℕ) : closing d (i+1) (lower d i) =
    ((heights d (lower d) i : ℕ) : ℚ) + 1 := by
  have h : d ≤ (i+1) + lower d i := by unfold lower innerRow; omega
  unfold closing heights
  rw [Nat.cast_sub h]; push_cast; ring
theorem matching_rectangle (d R : ℕ) (v : ℕ → ℕ) (hv : ∀ i < R, lower d i ≤ v i) :
    product R (heights d v) = product R (heights d (lower d)) *
      monomial (excess d R v) (shifted d R 0 v) := by
  rw [product_monomial, product_monomial, Polynomial.monomial_mul_monomial]
  have hd := rectangle_heights d R v hv
  have hc := rectangle_closings d R v hv
  change (∑ i ∈ range R, heights d (lower d) i) + excess d R v =
      ∑ i ∈ range R, heights d v i at hd
  have hb : (∏ i ∈ range R, ((heights d (lower d) i : ℚ) + 1)) =
      ∏ i ∈ range R, closing d (i+1) (lower d i) := by
    apply Finset.prod_congr rfl
    intro i _
    exact (lower_closing d i).symm
  rw [hd, hb]
  have hs : shifted d R 0 v =
     ∏ i ∈ range R, MO155531.SwitchWeight.rowProd
        (fun z => MO155531.SwitchWeight.cellG d ((i+1)+z)) (innerRow d (i+1))
         (v i - innerRow d (i+1)) := by
    simp [shifted, innerRow]
  rw [hs]
  exact congrArg (fun c : ℚ => (monomial (∑ i ∈ range R, heights d v i) c : Poly)) hc.symm
end
end MO155531.Normalization
end OMA155531Flat_0041

section OMA155531Flat_0042
namespace MO155531.DurfeeSwitch
open scoped BigOperators
abbrev Profile := (ℕ → ℕ) × (ℕ → ℕ)
structure Fits (e : ℕ) (floor : ℕ → ℕ) (a b : ℕ) (p : Profile) : Prop where
  endA : ∀ r, e ≤ r → p.1 r = 0
  endB : ∀ r, e ≤ r → p.2 r = 0
  downA : ∀ r, p.1 (r + 1) ≤ p.1 r
  downB : ∀ r, p.2 (r + 1) ≤ p.2 r
  topA : ∀ r, p.1 r ≤ a
  topB : ∀ r, p.2 r ≤ b
  lowA : ∀ r, r < e → floor r ≤ p.1 r
  lowB : ∀ r, r < e → floor r ≤ p.2 r
private theorem stopExists (e : ℕ) (P : ℕ → Prop) :
    ∃ r, e ≤ r + 1 ∨ P r := ⟨e, Or.inl (by omega)⟩
private noncomputable def first (e : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact Nat.find (stopExists e P)
private theorem firstSpec (e : ℕ) (P : ℕ → Prop) :
    e ≤ first e P + 1 ∨ P (first e P) := by
  classical
  exact Nat.find_spec (stopExists e P)
private theorem beforeFirst (e : ℕ) (P : ℕ → Prop) {r : ℕ} (hr : r < first e P) :
    ¬ (e ≤ r + 1 ∨ P r) := by
  classical
  exact Nat.find_min (stopExists e P) hr
private theorem firstEq (e : ℕ) (P : ℕ → Prop) (h : ℕ)
    (stop : e ≤ h + 1 ∨ P h)
    (before : ∀ r, r < h → ¬ (e ≤ r + 1 ∨ P r)) : first e P = h := by
  classical
  apply Nat.le_antisymm
  · exact Nat.find_min' (stopExists e P) stop
  · by_contra hn
    exact before (first e P) (by omega) (firstSpec e P)
private theorem firstLt {e : ℕ} (he : 0 < e) (P : ℕ → Prop) : first e P < e := by
  classical
  have h : first e P ≤ e - 1 :=
    Nat.find_min' (stopExists e P) (m := e - 1) (Or.inl (by omega))
  omega
noncomputable def forwardCut (e t : ℕ) (p : Profile) : ℕ :=
  first e (fun r => p.2 (r + 1) ≤ p.1 r + t)
noncomputable def reverseCut (e t : ℕ) (p : Profile) : ℕ :=
  first e (fun r => p.1 (r + 1) + t ≤ p.2 r)
def exchange (t h : ℕ) (p : Profile) : Profile :=
  (fun r => if r ≤ h then p.2 r - t else p.1 r,
   fun r => if r ≤ h then p.1 r + t else p.2 r)
noncomputable def switch (e small t : ℕ) (p : Profile) : Profile :=
  if p.2 0 ≤ small + t then p else exchange t (forwardCut e t p) p
noncomputable def recover (e small t : ℕ) (p : Profile) : Profile :=
  if p.1 0 ≤ small then p else exchange t (reverseCut e t p) p
private theorem leHead {v : ℕ → ℕ} (hv : ∀ r, v (r + 1) ≤ v r) (r : ℕ) :
    v r ≤ v 0 := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih => exact Nat.le_trans (hv r) ih
private theorem cutEarly {e t : ℕ} {p : Profile} {r : ℕ}
    (hr : r < forwardCut e t p) : e > r + 1 ∧ p.1 r + t < p.2 (r + 1) := by
  have h := beforeFirst e (fun i => p.2 (i + 1) ≤ p.1 i + t) hr
  change ¬ (e ≤ r + 1 ∨ p.2 (r + 1) ≤ p.1 r + t) at h
  omega
private theorem cutLast {e t : ℕ} {p : Profile} (endB : ∀ r, e ≤ r → p.2 r = 0) :
    p.2 (forwardCut e t p + 1) ≤ p.1 (forwardCut e t p) + t := by
  rcases firstSpec e (fun i => p.2 (i + 1) ≤ p.1 i + t) with h | h
  · change e ≤ forwardCut e t p + 1 at h
    rw [endB _ h]
    exact Nat.zero_le _
  · exact h
private theorem separated {e small large t : ℕ} {floor : ℕ → ℕ} {p : Profile}
    (v : Fits e floor small (large + t) p) (wide : small + t < p.2 0) :
    ∀ r, r ≤ forwardCut e t p → p.1 r + t < p.2 r := by
  intro r hr
  cases r with
  | zero =>
    have := v.topA 0
    omega
  | succ r =>
    have he := (cutEarly (p := p) (e := e) (t := t) (r := r) (by omega)).2
    have hd := v.downA r
    omega
private theorem reverseForward {e small large t : ℕ} {floor : ℕ → ℕ} {p : Profile}
    (v : Fits e floor small (large + t) p) (wide : small + t < p.2 0) :
    reverseCut e t (exchange t (forwardCut e t p) p) = forwardCut e t p := by
  let h := forwardCut e t p
  change first e (fun r =>
    (exchange t h p).1 (r + 1) + t ≤ (exchange t h p).2 r) = h
  apply firstEq
  · right
    have hn : ¬ h + 1 ≤ h := by omega
    simpa [exchange, hn] using Nat.add_le_add_right (v.downA h) t
  · intro r hr hs
    rcases hs with last | cross
    · have he := (cutEarly (p := p) (e := e) (t := t) hr).1
      omega
    · have hsuc : r + 1 ≤ h := by omega
      have hcur : r ≤ h := by omega
      simp only [exchange, if_pos hsuc, if_pos hcur] at cross
      have hpre := (cutEarly (p := p) (e := e) (t := t) hr).2
      omega
private theorem exchangeTwice (t h : ℕ) (p : Profile)
    (hv : ∀ r, r ≤ h → t ≤ p.2 r) : exchange t h (exchange t h p) = p := by
  apply Prod.ext
  · funext r
    by_cases hr : r ≤ h <;> simp [exchange, hr]
  · funext r
    by_cases hr : r ≤ h
    · simp only [exchange, if_pos hr]
      exact Nat.sub_add_cancel (hv r hr)
    · simp [exchange, hr]
theorem switch_row {e small large t : ℕ} {floor : ℕ → ℕ} {p : Profile}
    (v : Fits e floor small (large + t) p) (r : ℕ) :
    ((switch e small t p).1 r = p.1 r ∧ (switch e small t p).2 r = p.2 r) ∨
    (p.1 r + t < p.2 r ∧ (switch e small t p).1 r = p.2 r - t ∧
      (switch e small t p).2 r = p.1 r + t) := by
  by_cases h : p.2 0 ≤ small + t
  · exact Or.inl (by simp [switch, h])
  · by_cases hr : r ≤ forwardCut e t p
    · exact Or.inr ⟨separated v (by omega) r hr, by simp [switch, h, exchange, hr]⟩
    · exact Or.inl (by simp [switch, h, exchange, hr])
theorem switch_fits {e small large t : ℕ} {floor : ℕ → ℕ} {p : Profile}
    (v : Fits e floor small (large + t) p) (hc : small ≤ large) :
    Fits e floor large (small + t) (switch e small t p) := by
  by_cases idBranch : p.2 0 ≤ small + t
  · rw [switch, if_pos idBranch]
    exact ⟨v.endA, v.endB, v.downA, v.downB, fun r => Nat.le_trans (v.topA r) hc,
      fun r => Nat.le_trans (leHead v.downB r) idBranch, v.lowA, v.lowB⟩
  · rw [switch, if_neg idBranch]
    let h := forwardCut e t p
    change Fits e floor large (small + t) (exchange t h p)
    have he : 0 < e := by
      by_contra hn
      have z := v.endB 0 (by omega)
      omega
    have hlen : h < e := firstLt he _
    have sep : ∀ r, r ≤ h → p.1 r + t < p.2 r := separated v (by omega)
    have join : p.2 (h + 1) ≤ p.1 h + t := cutLast v.endB
    constructor
    · intro r hr
      have hn : ¬ r ≤ h := by omega
      simpa [exchange, hn] using v.endA r hr
    · intro r hr
      have hn : ¬ r ≤ h := by omega
      simpa [exchange, hn] using v.endB r hr
    · intro r
      by_cases hs : r + 1 ≤ h
      · have hr : r ≤ h := by omega
        simp only [exchange, if_pos hs, if_pos hr]
        exact Nat.sub_le_sub_right (v.downB r) t
      · by_cases hr : r ≤ h
        · simp only [exchange, if_neg hs, if_pos hr]
          have hd := v.downA r
          have hw := sep r hr
          omega
        · simpa [exchange, hs, hr] using v.downA r
    · intro r
      by_cases hs : r + 1 ≤ h
      · have hr : r ≤ h := by omega
        simp only [exchange, if_pos hs, if_pos hr]
        exact Nat.add_le_add_right (v.downA r) t
      · by_cases hr : r ≤ h
        · have eq : r = h := by omega
          simp only [exchange, if_neg hs, if_pos hr]
          simpa only [eq] using join
        · simpa [exchange, hs, hr] using v.downB r
    · intro r
      by_cases hr : r ≤ h
      · simp only [exchange, if_pos hr]
        have hb := v.topB r
        omega
      · simpa [exchange, hr] using Nat.le_trans (v.topA r) hc
    · intro r
      by_cases hr : r ≤ h
      · simp only [exchange, if_pos hr]
        exact Nat.add_le_add_right (v.topA r) t
      · simp only [exchange, if_neg hr]
        have hle : h + 1 ≤ r := by omega
        have tail : ∀ j : ℕ, h + 1 ≤ j → p.2 j ≤ p.2 (h + 1) := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => exact Nat.le_refl _
          | succ j _ ih => exact Nat.le_trans (v.downB j) ih
        have hcap := v.topA h
        have hd := tail r hle
        omega
    · intro r hr
      by_cases hs : r ≤ h
      · simp only [exchange, if_pos hs]
        have hl := v.lowA r hr
        have hw := sep r hs
        omega
      · simpa [exchange, hs] using v.lowA r hr
    · intro r hr
      by_cases hs : r ≤ h
      · simp only [exchange, if_pos hs]
        have hl := v.lowA r hr
        omega
      · simpa [exchange, hs] using v.lowB r hr
theorem switch_rectangle {e D U t : ℕ} {floor : ℕ → ℕ} {p : Profile}
    (he : e + t ≤ D) (hDU : D ≤ U)
    (v : Fits e floor (D - t - e) (U - e) p) :
    Fits e floor (U - t - e) (D - e) (switch e (D - t - e) t p) := by
  have hu : U - t - e + t = U - e := by omega
  have hd : D - t - e + t = D - e := by omega
  have v' : Fits e floor (D - t - e) (U - t - e + t) p := by
    simpa only [hu] using v
  simpa only [hd] using
    (switch_fits v' (show D - t - e ≤ U - t - e by omega))
theorem recover_switch {e small large t : ℕ} {floor : ℕ → ℕ} {p : Profile}
    (v : Fits e floor small (large + t) p) : recover e small t (switch e small t p) = p := by
  by_cases idBranch : p.2 0 ≤ small + t
  · have h := v.topA 0
    simp [switch, recover, idBranch, h]
  · have hs : small < (exchange t (forwardCut e t p) p).1 0 := by
      simp only [exchange, if_pos (Nat.zero_le _)]
      omega
    rw [switch, if_neg idBranch, recover, if_neg (Nat.not_le_of_gt hs), reverseForward v (by omega)]
    apply exchangeTwice
    intro r hr
    have hh := separated v (by omega) r hr
    omega
theorem switch_injective_on {e small large t : ℕ} {floor : ℕ → ℕ} {p q : Profile}
    (vp : Fits e floor small (large + t) p) (vq : Fits e floor small (large + t) q)
    (h : switch e small t p = switch e small t q) : p = q := by
  have hr := congrArg (recover e small t) h
  simpa only [recover_switch vp, recover_switch vq] using hr
theorem switch_area {e small large t : ℕ} {floor : ℕ → ℕ} {p : Profile}
    (v : Fits e floor small (large + t) p) :
    (∑ r ∈ Finset.range e, ((switch e small t p).1 r + (switch e small t p).2 r)) =
    ∑ r ∈ Finset.range e, (p.1 r + p.2 r) := by
  apply Finset.sum_congr rfl
  intro r _
  rcases switch_row v r with ⟨ha,hb⟩ | ⟨hw,ha,hb⟩ <;> rw [ha,hb] <;> omega
end MO155531.DurfeeSwitch
end OMA155531Flat_0042

section OMA155531Flat_0043
namespace MO155531.SwitchProduct
open DurfeeSwitch SwitchWeight
open scoped BigOperators
private abbrev BoundedRows (e a b : ℕ) :=
  (Fin e → Fin (a + 1)) × (Fin e → Fin (b + 1))
private def pad {e cap : ℕ} (v : Fin e → Fin (cap + 1)) (r : ℕ) : ℕ :=
  if h : r < e then (v ⟨r,h⟩).val else 0
private def padded {e a b : ℕ} (u : BoundedRows e a b) : Profile :=
  (pad u.1, pad u.2)
noncomputable def profiles (e : ℕ) (γ : ℕ → ℕ) (a b : ℕ) : Finset Profile := by
  classical
  exact ((Finset.univ : Finset (BoundedRows e a b)).image padded).filter (Fits e γ a b)
@[simp] theorem mem_profiles {e a b : ℕ} {γ : ℕ → ℕ} {p : Profile} :
    p ∈ profiles e γ a b ↔ Fits e γ a b p := by
  classical
  unfold profiles
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · intro hp
    let u : Fin e → Fin (a+1) := fun r => ⟨p.1 r.val, Nat.lt_succ_of_le (hp.topA _)⟩
    let v : Fin e → Fin (b+1) := fun r => ⟨p.2 r.val, Nat.lt_succ_of_le (hp.topB _)⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u,v), Finset.mem_univ _, ?_⟩, hp⟩
    apply Prod.ext
    · funext r
      by_cases h : r < e
      · simp [padded, pad, h, u]
      · have hz := hp.endA r (by omega)
        simp [padded, pad, h, hz]
    · funext r
      by_cases h : r < e
      · simp [padded, pad, h, v]
      · have hz := hp.endB r (by omega)
        simp [padded, pad, h, hz]
def rowWeight (γ : ℕ → ℕ) (arm leg : ℕ → ℕ → ℚ) (p : Profile) (r : ℕ) : ℚ :=
  rowProd (arm r) (γ r) (p.1 r - γ r) * rowProd (leg r) (γ r) (p.2 r - γ r)
def profileWeight (sq : ℚ) (e : ℕ) (γ : ℕ → ℕ) (arm leg : ℕ → ℕ → ℚ)
    (p : Profile) : ℚ :=
  sq * ∏ r ∈ Finset.range e, rowWeight γ arm leg p r
def profileArea (e base : ℕ) (p : Profile) : ℕ :=
  (e * e + ∑ r ∈ Finset.range e, (p.1 r + p.2 r)) - base
theorem rowWeight_nonneg (γ : ℕ → ℕ) (arm leg : ℕ → ℕ → ℚ) (p : Profile) (r : ℕ)
    (ha : ∀ z, 0 ≤ arm r z) (hl : ∀ z, 0 ≤ leg r z) :
    0 ≤ rowWeight γ arm leg p r :=
  mul_nonneg (rowProd_nonneg _ _ _ ha) (rowProd_nonneg _ _ _ hl)
theorem profileWeight_nonneg (sq : ℚ) (e : ℕ) (γ : ℕ → ℕ)
    (arm leg : ℕ → ℕ → ℚ) (p : Profile) (hsq : 0 ≤ sq)
    (ha : ∀ r z, 0 ≤ arm r z) (hl : ∀ r z, 0 ≤ leg r z) :
    0 ≤ profileWeight sq e γ arm leg p :=
  mul_nonneg hsq (Finset.prod_nonneg (fun r _ => rowWeight_nonneg _ _ _ _ r (ha r) (hl r)))
theorem profileWeight_le_switch {e small large t : ℕ} {γ : ℕ → ℕ} {p : Profile}
    (v : Fits e γ small (large+t) p) (sq : ℚ) (arm leg : ℕ → ℕ → ℚ)
    (hsq : 0 ≤ sq) (ha : ∀ r z, 0 ≤ arm r z) (hl : ∀ r z, 0 ≤ leg r z)
    (hcell : ∀ r, r < e → ∀ z, γ r < z → leg r (z+t) ≤ arm r z) :
    profileWeight sq e γ arm leg p ≤ profileWeight sq e γ arm leg (switch e small t p) := by
  unfold profileWeight
  apply mul_le_mul_of_nonneg_left _ hsq
  apply Finset.prod_le_prod
  · intro r _
    exact rowWeight_nonneg _ _ _ p r (ha r) (hl r)
  · intro r hr
    have he := Finset.mem_range.mp hr
    rcases switch_row v r with ⟨h₁,h₂⟩ | ⟨hw,h₁,h₂⟩
    · simpa only [rowWeight,h₁,h₂] using (le_refl (rowWeight γ arm leg p r))
    · unfold rowWeight
      rw [h₁,h₂]
      apply switchedRow_le _ _ _ _ _ t (v.lowA r he) hw.le (ha r) (hl r)
      intro z hz _
      exact hcell r he z (lt_of_le_of_lt (v.lowA r he) hz)
theorem profile_sum_le (e small large t base k : ℕ) (γ : ℕ → ℕ) (sq : ℚ)
    (arm leg : ℕ → ℕ → ℚ) (hc : small ≤ large) (hsq : 0 ≤ sq)
    (ha : ∀ r z, 0 ≤ arm r z) (hl : ∀ r z, 0 ≤ leg r z)
    (hcell : ∀ r, r < e → ∀ z, γ r < z → leg r (z+t) ≤ arm r z) :
    (∑ p ∈ (profiles e γ small (large+t)).filter (fun p => profileArea e base p = k),
      profileWeight sq e γ arm leg p) ≤
    ∑ p ∈ (profiles e γ large (small+t)).filter (fun p => profileArea e base p = k),
      profileWeight sq e γ arm leg p := by
  classical
  apply weightAt_le_of_inj (profiles e γ small (large+t)) (profiles e γ large (small+t))
    (switch e small t) _ _ (profileArea e base) (profileArea e base) _
    (profileWeight sq e γ arm leg) (profileWeight sq e γ arm leg) _ _ k
  · intro p hp q hq h
    exact switch_injective_on (mem_profiles.mp hp) (mem_profiles.mp hq) h
  · intro p hp
    exact mem_profiles.mpr (switch_fits (mem_profiles.mp hp) hc)
  · intro p hp
    unfold profileArea
    rw [switch_area (mem_profiles.mp hp)]
  · intro p hp
    exact profileWeight_le_switch (mem_profiles.mp hp) sq arm leg hsq ha hl hcell
  · intro p _
    exact profileWeight_nonneg sq e γ arm leg p hsq ha hl
def innerFloor (d e s r : ℕ) : ℕ := d - s - ((r+1) + e)
def armCell (d e s r z : ℕ) : ℚ := cellG d (armArg d e (r+1) z s)
def legCell (d e s r z : ℕ) : ℚ := cellG d (legArg d e (r+1) z s)
def squareWeight (d e s : ℕ) : ℚ :=
  ∏ r ∈ Finset.range e, ∏ c ∈ Finset.range e,
    if (r+1)+(c+1) ≤ d-s then 1
    else cellG d ((r+1)+(c+1)+(if r+1 ≤ d then s else 0))
theorem squareWeight_nonneg (d e s : ℕ) : 0 ≤ squareWeight d e s := by
  unfold squareWeight
  apply Finset.prod_nonneg
  intro r _
  apply Finset.prod_nonneg
  intro c _
  split
  · exact zero_le_one
  · exact cellG_nonneg _ _
noncomputable def coefficient (d e s a b base k : ℕ) : ℚ :=
  ∑ p ∈ (profiles e (innerFloor d e s) a b).filter (fun p => profileArea e base p = k),
    profileWeight (squareWeight d e s) e (innerFloor d e s) (armCell d e s) (legCell d e s) p
theorem coefficient_le (d e s small large t base k : ℕ)
    (hc : small ≤ large) (hst : s ≤ t) :
    coefficient d e s small (large+t) base k ≤ coefficient d e s large (small+t) base k := by
  unfold coefficient
  apply profile_sum_le _ _ _ _ _ _ _ _ _ _ hc (squareWeight_nonneg _ _ _)
    (fun _ _ => cellG_nonneg _ _) (fun _ _ => cellG_nonneg _ _)
  intro r _ z hz
  have hvalid : d-s < (r+1)+e+z := by
    unfold innerFloor at hz
    omega
  change cellG d (legArg d e (r+1) (z+t) s) ≤ cellG d (armArg d e (r+1) z s)
  apply cellG_antitone (armArg_valid hvalid)
  unfold armArg legArg
  split <;> split <;> omega
theorem plain_coefficient_le (d e small large t base k : ℕ) (hc : small ≤ large) :
    coefficient d e 0 small (large+t) base k ≤ coefficient d e 0 large (small+t) base k :=
  coefficient_le d e 0 small large t base k hc (Nat.zero_le _)
theorem opposite_coefficient_le (d e D U t base k : ℕ)
    (he : e+t ≤ D) (hDU : D ≤ U) :
    coefficient d e t (D-t-e) (U-e) base k ≤ coefficient d e t (U-t-e) (D-e) base k := by
  have hu : U-t-e+t = U-e := by omega
  have hd : D-t-e+t = D-e := by omega
  simpa only [hu,hd] using
    (coefficient_le d e t (D-t-e) (U-t-e) t base k (by omega) (Nat.le_refl _))
end MO155531.SwitchProduct
end OMA155531Flat_0043

section OMA155531Flat_0044
namespace MO155531.DurfeeDiagram
open DeleteColumns DurfeeSwitch SwitchProduct
open scoped BigOperators
structure AtRank (D U h e : ℕ) (p : Partition) : Prop where
  fit : Fit D U h p
  square : ∀ r, r < e → e ≤ p r
  corner : p e ≤ e
private theorem downLE {p : ℕ → ℕ} (v : ∀ r, p (r+1) ≤ p r)
    {a b : ℕ} (h : a ≤ b) : p b ≤ p a := by
  induction b, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => exact Nat.le_trans (v b) ih
private theorem natExt {a b : ℕ} (h : ∀ k, k < a ↔ k < b) : a = b := by
  apply Nat.le_antisymm
  · by_contra hn
    exact Nat.lt_irrefl b ((h b).mp (by omega))
  · by_contra hn
    exact Nat.lt_irrefl a ((h a).mpr (by omega))
private theorem stop (D : ℕ) (p : Partition) (c : ℕ) : ∃ r, D ≤ r ∨ p r ≤ c :=
  ⟨D, Or.inl (Nat.le_refl _)⟩
noncomputable def height (D : ℕ) (p : Partition) (c : ℕ) : ℕ :=
  Nat.find (stop D p c)
theorem height_le (D : ℕ) (p : Partition) (c : ℕ) : height D p c ≤ D :=
  Nat.find_min' (stop D p c) (m := D) (Or.inl (Nat.le_refl _))
theorem lt_height_iff {D : ℕ} {p : Partition} (v : ∀ i, p (i+1) ≤ p i)
    (endP : ∀ i, D ≤ i → p i = 0) (r c : ℕ) :
    r < height D p c ↔ c < p r := by
  constructor
  · intro hr
    have hs := Nat.find_min (stop D p c) hr
    change ¬ (D ≤ r ∨ p r ≤ c) at hs
    omega
  · intro hc
    by_contra hn
    have hd := downLE v (by omega : height D p c ≤ r)
    have hs : D ≤ height D p c ∨ p (height D p c) ≤ c := Nat.find_spec (stop D p c)
    rcases hs with h | h
    · have hz := endP (height D p c) h
      omega
    · omega
theorem height_down {D : ℕ} {p : Partition} (v : ∀ i, p (i+1) ≤ p i)
    (endP : ∀ i, D ≤ i → p i = 0) (c : ℕ) : height D p (c+1) ≤ height D p c := by
  by_contra hn
  have hv := (lt_height_iff v endP (height D p c) (c+1)).mp (by omega)
  exact Nat.lt_irrefl _ ((lt_height_iff v endP (height D p c) c).mpr (by omega))
theorem height_zero {D U : ℕ} {p : Partition} (cap : ∀ r, p r ≤ U) {c : ℕ}
    (hc : U ≤ c) : height D p c = 0 := by
  have h : height D p c ≤ 0 := Nat.find_min' (stop D p c)
    (m := 0) (Or.inr (Nat.le_trans (cap 0) hc))
  omega
theorem height_stair {D U h : ℕ} {p : Partition} (v : Fit D U h p) (c : ℕ) :
    h - (c+1) ≤ height D p c := by
  by_contra hn
  have hs := v.stair (height D p c)
  have hc : c < p (height D p c) := by omega
  exact Nat.lt_irrefl _ ((lt_height_iff v.down v.endRows _ c).mpr hc)
theorem rank_admissible {D U h e : ℕ} {p : Partition} (v : AtRank D U h e p) :
    h ≤ e+e+1 := by
  have hs := v.fit.stair e
  have hc := v.corner
  omega
theorem rank_le_sides {D U h e : ℕ} {p : Partition} (v : AtRank D U h e p) :
    e ≤ D ∧ e ≤ U := by
  constructor
  · by_contra hn
    have hz := v.fit.endRows D (Nat.le_refl _)
    have hs := v.square D (by omega)
    omega
  · by_contra hn
    have hc := v.fit.cap U
    have hs := v.square U (by omega)
    omega
noncomputable def toProfile (D e : ℕ) (p : Partition) : Profile :=
  (fun r => if r < e then p r - e else 0,
   fun c => if c < e then height D p c - e else 0)
noncomputable def fromProfile (e : ℕ) (q : Profile) : Partition :=
  fun r => if r < e then e + q.1 r else height e q.2 (r-e)
theorem toProfile_fits {D U d s e : ℕ} {p : Partition} (v : AtRank D U (d-s) e p) :
    Fits e (innerFloor d e s) (U-e) (D-e) (toProfile D e p) := by
  constructor
  · intro r hr
    simp [toProfile, show ¬r<e by omega]
  · intro r hr
    simp [toProfile, show ¬r<e by omega]
  · intro r
    by_cases hr : r+1 < e
    · have h : r < e := by omega
      simpa [toProfile,hr,h] using Nat.sub_le_sub_right (v.fit.down r) e
    · simp [toProfile,hr]
  · intro r
    by_cases hr : r+1 < e
    · have h : r < e := by omega
      simpa [toProfile,hr,h] using Nat.sub_le_sub_right
        (height_down v.fit.down v.fit.endRows r) e
    · simp [toProfile,hr]
  · intro r
    by_cases hr : r < e
    · simpa [toProfile,hr] using Nat.sub_le_sub_right (v.fit.cap r) e
    · simp [toProfile,hr]
  · intro r
    by_cases hr : r < e
    · simpa [toProfile,hr] using Nat.sub_le_sub_right (height_le D p r) e
    · simp [toProfile,hr]
  · intro r hr
    have h := v.fit.stair r
    simp only [innerFloor,toProfile,if_pos hr]
    omega
  · intro c hc
    have h := height_stair v.fit c
    simp only [innerFloor,toProfile,if_pos hc]
    omega
theorem lower_cell {e a b : ℕ} {γ : ℕ → ℕ} {q : Profile} (w : Fits e γ a b q)
    {r : ℕ} (hr : e ≤ r) (c : ℕ) : c < fromProfile e q r ↔ r-e < q.2 c := by
  simpa only [fromProfile,if_neg (show ¬r<e by omega)] using
    lt_height_iff w.downB w.endB c (r-e)
theorem fromProfile_atRank {D U d s e : ℕ} {q : Profile} (heD : e ≤ D) (heU : e ≤ U)
    (hadm : d-s ≤ e+e+1) (w : Fits e (innerFloor d e s) (U-e) (D-e) q) :
    AtRank D U (d-s) e (fromProfile e q) := by
  have hf : Fit D U (d-s) (fromProfile e q) := by
    constructor
    · intro r hr
      have h : ¬r<e := by omega
      simp only [fromProfile,if_neg h]
      exact height_zero w.topB (by omega)
    · intro r
      by_cases h : r+1 < e
      · have h' : r < e := by omega
        simpa only [fromProfile,if_pos h,if_pos h'] using Nat.add_le_add_left (w.downA r) e
      · by_cases h' : r < e
        · simp only [fromProfile,if_neg h,if_pos h']
          have hb := height_le e q.2 (r+1-e)
          omega
        · simp only [fromProfile,if_neg h,if_neg h']
          rw [show r+1-e = (r-e)+1 by omega]
          exact height_down w.downB w.endB _
    · intro r
      by_cases h : r < e
      · simp only [fromProfile,if_pos h]
        have hc := w.topA r
        omega
      · simp only [fromProfile,if_neg h]
        exact Nat.le_trans (height_le _ _ _) heU
    · intro r
      by_cases h : r < e
      · simp only [fromProfile,if_pos h]
        have hl := w.lowA r h
        unfold innerFloor at hl
        omega
      · by_contra! hn
        let c := fromProfile e q r
        have hc : c < d-s-(r+1) := hn
        have hc' : c < e := by omega
        have hl := w.lowB c hc'
        unfold innerFloor at hl
        have hh := (lower_cell w (show e ≤ r by omega) c).mpr (by omega)
        exact Nat.lt_irrefl c hh
  refine ⟨hf, ?_, ?_⟩
  · intro r hr
    simp [fromProfile,hr]
  · simpa [fromProfile] using height_le e q.2 0
theorem toProfile_lower_cell {D U h e : ℕ} {p : Partition} (v : AtRank D U h e p)
    {r : ℕ} (hr : e ≤ r) (c : ℕ) : r-e < (toProfile D e p).2 c ↔ c < p r := by
  by_cases hc : c < e
  · simp only [toProfile,if_pos hc]
    rw [← lt_height_iff v.fit.down v.fit.endRows r c]
    omega
  · have hpr := Nat.le_trans (downLE v.fit.down hr) v.corner
    simp only [toProfile,if_neg hc]
    omega
theorem from_to {D U d s e : ℕ} {p : Partition} (v : AtRank D U (d-s) e p) :
    fromProfile e (toProfile D e p) = p := by
  funext r
  by_cases hr : r < e
  · have hs := v.square r hr
    simp only [fromProfile,toProfile,if_pos hr]
    omega
  · apply natExt
    intro c
    have h : e ≤ r := by omega
    exact (lower_cell (toProfile_fits v) h c).trans (toProfile_lower_cell v h c)
theorem to_from {D U d s e : ℕ} {q : Profile} (heD : e ≤ D) (heU : e ≤ U)
    (hadm : d-s ≤ e+e+1) (w : Fits e (innerFloor d e s) (U-e) (D-e) q) :
    toProfile D e (fromProfile e q) = q := by
  have v := fromProfile_atRank heD heU hadm w
  apply Prod.ext
  · funext r
    by_cases hr : r < e
    · simp [toProfile,fromProfile,hr]
    · simpa [toProfile,hr] using (w.endA r (by omega)).symm
  · funext c
    by_cases hc : c < e
    · have hcol : height D (fromProfile e q) c = e + q.2 c := by
        apply natExt
        intro r
        rw [lt_height_iff v.fit.down v.fit.endRows r c]
        by_cases hr : r < e
        · simp only [fromProfile,if_pos hr]
          omega
        · have he : e ≤ r := by omega
          rw [lower_cell w he c]
          omega
      simp [toProfile,hc,hcol]
    · simpa [toProfile,hc] using (w.endB c (by omega)).symm
noncomputable def diagramEquiv (D U d s e : ℕ) (heD : e ≤ D) (heU : e ≤ U)
    (hadm : d-s ≤ e+e+1) :
    {p : Partition // AtRank D U (d-s) e p} ≃
      {q : Profile // Fits e (innerFloor d e s) (U-e) (D-e) q} where
  toFun p := ⟨toProfile D e p.val, toProfile_fits p.property⟩
  invFun q := ⟨fromProfile e q.val, fromProfile_atRank heD heU hadm q.property⟩
  left_inv p := Subtype.ext (from_to p.property)
  right_inv q := Subtype.ext (to_from heD heU hadm q.property)
private theorem prefixOnes (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.range n, if i < k then (1 : ℕ) else 0) = k := by
  have hset : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc
    _ = ∑ _i ∈ (Finset.range n).filter (fun i => i < k), (1 : ℕ) :=
      (Finset.sum_filter (s := Finset.range n) (fun i => i < k) (fun _ => (1 : ℕ))).symm
    _ = _ := by simp [hset]
theorem conjugate_area {D U : ℕ} {p : Partition} (down : ∀ r, p (r+1) ≤ p r)
    (endP : ∀ r, D ≤ r → p r = 0) (cap : ∀ r, p r ≤ U) :
    (∑ c ∈ Finset.range U, height D p c) = area D p := by
  calc
    _ = ∑ c ∈ Finset.range U, ∑ r ∈ Finset.range D, if c < p r then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      calc
        height D p c = ∑ r ∈ Finset.range D, if r < height D p c then (1 : ℕ) else 0 :=
          (prefixOnes D _ (height_le D p c)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro r _
          simp only [lt_height_iff down endP r c]
    _ = ∑ r ∈ Finset.range D, ∑ c ∈ Finset.range U, if c < p r then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = area D p := by
      apply Finset.sum_congr rfl
      intro r _
      exact prefixOnes U (p r) (cap r)
theorem fromProfile_area {D U d s e : ℕ} {q : Profile} (heD : e ≤ D)
    (w : Fits e (innerFloor d e s) (U-e) (D-e) q) :
    area D (fromProfile e q) =
      e*e + ∑ r ∈ Finset.range e, (q.1 r + q.2 r) := by
  have ht : (∑ r ∈ Finset.range e, fromProfile e q r) =
      e*e + ∑ r ∈ Finset.range e, q.1 r := by
    calc
      _ = ∑ r ∈ Finset.range e, (e + q.1 r) := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [fromProfile,Finset.mem_range.mp hr]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hb : (∑ r ∈ Finset.range (D-e), fromProfile e q (e+r)) =
      ∑ r ∈ Finset.range e, q.2 r := by
    calc
      _ = ∑ k ∈ Finset.range (D-e), height e q.2 k := by
        apply Finset.sum_congr rfl
        intro k _
        have hn : ¬ e+k < e := by omega
        simp [fromProfile,hn]
      _ = _ := conjugate_area w.downB w.endB w.topB
  have split : area D (fromProfile e q) =
      (∑ r ∈ Finset.range e, fromProfile e q r) +
        ∑ r ∈ Finset.range (D-e), fromProfile e q (e+r) := by
    unfold area
    nth_rewrite 1 [show D = e+(D-e) by omega]
    exact Finset.sum_range_add _ _ _
  rw [split,ht,hb,Finset.sum_add_distrib]
  omega
theorem toProfile_area {D U d s e : ℕ} {p : Partition}
    (v : AtRank D U (d-s) e p) (base : ℕ) :
    profileArea e base (toProfile D e p) = area D p - base := by
  have heD := (rank_le_sides v).1
  have ha := fromProfile_area heD (toProfile_fits v)
  rw [from_to v] at ha
  unfold profileArea
  rw [← ha]
end MO155531.DurfeeDiagram
end OMA155531Flat_0044

section OMA155531Flat_0045
namespace MO155531.DiagramWeight
open Finset DeleteColumns DeletionWeight DurfeeDiagram DurfeeSwitch SwitchProduct SwitchWeight
noncomputable section
private theorem splitProd (g : ℕ → ℚ) (a n : ℕ) (ha : a ≤ n) :
    (∏ i ∈ range n, g i) =
      (∏ i ∈ range a, g i) * ∏ i ∈ range (n-a), g (a+i) := by
  calc
    _ = ∏ i ∈ range (a+(n-a)), g i :=
      congrArg (fun k => ∏ i ∈ range k, g i) (by omega)
    _ = _ := Finset.prod_range_add _ _ _
private theorem intervalProd (f : ℕ → ℚ) (lo hi n : ℕ) (hl : lo ≤ hi) (hh : hi ≤ n) :
    (∏ i ∈ range n, if lo ≤ i ∧ i < hi then f (i+1) else 1) =
      rowProd f lo (hi-lo) := by
  let g : ℕ → ℚ := fun i => if lo ≤ i ∧ i < hi then f (i+1) else 1
  have hp : (∏ i ∈ range lo, g i) = 1 := by
    apply Finset.prod_eq_one
    intro i hi'
    have hi'' := mem_range.mp hi'
    have h : ¬ (lo ≤ i ∧ i < hi) := by omega
    simp only [g,if_neg h]
  have ht : (∏ i ∈ range (n-hi), g (hi+i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have h : ¬ (lo ≤ hi+i ∧ hi+i < hi) := by omega
    simp only [g,if_neg h]
  change (∏ i ∈ range n, g i) = _
  rw [splitProd g hi n hh,splitProd g lo hi hl,hp,ht,one_mul,mul_one]
  unfold rowProd
  apply Finset.prod_congr rfl
  intro i hi'
  have hi'' := mem_range.mp hi'
  have h : lo ≤ lo+i ∧ lo+i < hi := by omega
  simp only [g,if_pos h]
private def mask (d s : ℕ) (p : Partition) (r c : ℕ) : ℚ :=
  if d-s-(r+1) ≤ c ∧ c < p r then
    cellG d ((r+1)+(c+1)+(if r < d then s else 0)) else 1
private def rowAt (d s : ℕ) (p : Partition) (r : ℕ) : ℚ :=
  rowProd (fun z => cellG d ((r+1)+z+(if r < d then s else 0)))
    (d-s-(r+1)) (p r - (d-s-(r+1)))
private theorem rowAt_mask {D U d s e : ℕ} {p : Partition} (v : AtRank D U (d-s) e p)
    (r n : ℕ) (hp : p r ≤ n) :
    rowAt d s p r = ∏ c ∈ range n, mask d s p r c :=
  (intervalProd _ _ _ _ (v.fit.stair r) hp).symm
private theorem square_cell {D U d s e : ℕ} {p : Partition} (v : AtRank D U (d-s) e p)
    {r c : ℕ} (hr : r < e) (hc : c < e) :
    mask d s p r c =
      if (r+1)+(c+1) ≤ d-s then 1
      else cellG d ((r+1)+(c+1)+(if r+1 ≤ d then s else 0)) := by
  have hs := v.square r hr
  have hshift : (if r < d then s else 0) = (if r+1 ≤ d then s else 0) := by
    have h : r < d ↔ r+1 ≤ d := by omega
    simp only [h]
  by_cases h : (r+1)+(c+1) ≤ d-s
  · have h' : ¬ (d-s-(r+1) ≤ c ∧ c < p r) := by omega
    simp only [mask,if_pos h,if_neg h']
  · have h' : d-s-(r+1) ≤ c ∧ c < p r := by omega
    simp only [mask,if_neg h,if_pos h',hshift]
private theorem right_cell {D U d s e : ℕ} {p : Partition} (v : AtRank D U (d-s) e p)
    {r : ℕ} (hr : r < e) (j : ℕ) :
    mask d s p r (e+j) =
      if innerFloor d e s r ≤ j ∧ j < (toProfile D e p).1 r then
        armCell d e s r (j+1) else 1 := by
  have hs := v.square r hr
  have h : d-s-(r+1) ≤ e+j ∧ e+j < p r ↔
      innerFloor d e s r ≤ j ∧ j < (toProfile D e p).1 r := by
    simp only [innerFloor,toProfile,if_pos hr]
    omega
  have ha : (r+1)+(e+j+1)+(if r<d then s else 0) = armArg d e (r+1) (j+1) s := by
    unfold armArg
    split <;> split <;> omega
  simp only [mask,h,armCell,ha]
private theorem lower_mask {D U d s e : ℕ} {p : Partition} (v : AtRank D U (d-s) e p)
    (i c : ℕ) : mask d s p (e+i) c =
      if innerFloor d e s c ≤ i ∧ i < (toProfile D e p).2 c then
        legCell d e s c (i+1) else 1 := by
  have hm : c < p (e+i) ↔ i < (toProfile D e p).2 c := by
    simpa using (toProfile_lower_cell v (r := e+i) (by omega) c).symm
  have hf : d-s-(e+i+1) ≤ c ↔ innerFloor d e s c ≤ i := by
    unfold innerFloor
    omega
  have ha : (e+i+1)+(c+1)+(if e+i<d then s else 0) = legArg d e (c+1) (i+1) s := by
    unfold legArg
    split <;> split <;> omega
  simp only [mask,hm,hf,legCell,ha]
theorem shifted_eq_profileWeight {D U d s e : ℕ} {p : Partition}
    (v : AtRank D U (d-s) e p) :
    shifted d D s p =
      profileWeight (squareWeight d e s) e (innerFloor d e s)
        (armCell d e s) (legCell d e s) (toProfile D e p) := by
  let q := toProfile D e p
  let sq : ℕ → ℚ := fun r => ∏ c ∈ range e,
    if (r+1)+(c+1) ≤ d-s then 1
    else cellG d ((r+1)+(c+1)+(if r+1 ≤ d then s else 0))
  let arm : ℕ → ℚ := fun r =>
    rowProd (armCell d e s r) (innerFloor d e s r) (q.1 r - innerFloor d e s r)
  let leg : ℕ → ℚ := fun c =>
    rowProd (legCell d e s c) (innerFloor d e s c) (q.2 c - innerFloor d e s c)
  have w := toProfile_fits v
  obtain ⟨heD,heU⟩ := rank_le_sides v
  have top : (∏ r ∈ range e, rowAt d s p r) =
      (∏ r ∈ range e, sq r) * ∏ r ∈ range e, arm r := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr'
    have hr := mem_range.mp hr'
    rw [rowAt_mask v r U (v.fit.cap r),splitProd (mask d s p r) e U heU]
    have hsq : (∏ c ∈ range e, mask d s p r c) = sq r := by
      apply Finset.prod_congr rfl
      intro c hc
      exact square_cell v hr (mem_range.mp hc)
    have ha : (∏ j ∈ range (U-e), mask d s p r (e+j)) = arm r := by
      calc
        _ = ∏ j ∈ range (U-e), if innerFloor d e s r ≤ j ∧ j < q.1 r then
            armCell d e s r (j+1) else 1 := by
          apply Finset.prod_congr rfl
          intro j _
          exact right_cell v hr j
        _ = _ := intervalProd _ _ _ _ (w.lowA r hr) (w.topA r)
    rw [hsq,ha]
  have bottom : (∏ i ∈ range (D-e), rowAt d s p (e+i)) =
      ∏ c ∈ range e, leg c := by
    calc
      _ = ∏ i ∈ range (D-e), ∏ c ∈ range e, mask d s p (e+i) c := by
        apply Finset.prod_congr rfl
        intro i _
        have hp : p (e+i) ≤ e := by
          have hd := (antitone_nat_of_succ_le v.fit.down) (show e ≤ e+i by omega)
          exact hd.trans v.corner
        exact rowAt_mask v (e+i) e hp
      _ = ∏ c ∈ range e, ∏ i ∈ range (D-e), mask d s p (e+i) c := Finset.prod_comm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro c hc'
        have hc := mem_range.mp hc'
        calc
          _ = ∏ i ∈ range (D-e), if innerFloor d e s c ≤ i ∧ i < q.2 c then
              legCell d e s c (i+1) else 1 := by
            apply Finset.prod_congr rfl
            intro i _
            exact lower_mask v i c
          _ = _ := intervalProd _ _ _ _ (w.lowB c hc) (w.topB c)
  change (∏ r ∈ range D, rowAt d s p r) =
    (∏ r ∈ range e, sq r) * ∏ r ∈ range e, (arm r * leg r)
  rw [splitProd (rowAt d s p) e D heD,top,bottom,Finset.prod_mul_distrib,mul_assoc]
end
end MO155531.DiagramWeight
end OMA155531Flat_0045

section OMA155531Flat_0046
namespace MO155531.RightBoundary
open Finset MO155531.TransferTwo
noncomputable section
def rowPrefix (f : ℕ → Poly) (n : ℕ) : Poly := ∑ h ∈ range n, f h
def moment (f : ℕ → Poly) (k : ℕ) : Poly :=
  ∑ h ∈ range (k + 2), ((k : Poly) - (h : Poly)) * f h
def threshold (w : ℕ → Poly) (L : Kernel) (a k t : ℕ) : Poly :=
  if t ≤ k then w k * rowPrefix (L a) (k - t + 1) else 0
def boundary (w : ℕ → Poly) (L : Kernel) (i k : ℕ) : Poly :=
  w k * moment (L i) k - w i * moment (L k) i
def TransferRow (w : ℕ → Poly) (L Lnext : Kernel) : Prop :=
  ∀ a b, w b * rowPrefix (L a) (b + 2) = Lnext a b
def NextSymmetric (Lnext : Kernel) : Prop := ∀ a b, Lnext a b = Lnext b a
def NormalizedRow (w : ℕ → Poly) (L F : Kernel) : Prop :=
  ∀ a b, rowPrefix (L a) (b + 2) = w a * F (a + 1) (b + 1)
def RectangleBalancing (depth : ℕ) (F : Kernel) : Prop :=
  ∀ a b c d : ℕ, (0 < depth ∨ (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d)) →
    a + b = c + d → max c d ≤ max a b → NonnegCoeff (F c d - F a b)
def PositiveEdge (w : ℕ → Poly) (L F : Kernel) : Prop :=
  ∀ k, L k 0 = w k * F 0 (k + 1)
def ZeroEdge (L : Kernel) : Prop := ∀ k, 0 < k → L k 0 = 0
private theorem triangular_prefix (f : ℕ → Poly) (r : ℕ) :
    (∑ h ∈ range r, ((r : Poly) - (h : Poly)) * f h) =
      ∑ u ∈ range r, rowPrefix f (u + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = (∑ h ∈ range r, (((r : Poly) - (h : Poly)) * f h + f h)) + f r := by
        rw [Finset.sum_range_succ]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intro h _
          push_cast
          ring
        · push_cast
          ring
      _ = (∑ u ∈ range r, rowPrefix f (u + 1)) + rowPrefix f (r + 1) := by
        rw [Finset.sum_add_distrib, ih]
        simp only [rowPrefix, Finset.sum_range_succ f r]
        ring
      _ = _ := (Finset.sum_range_succ _ _).symm
theorem threshold_expansion (w : ℕ → Poly) (L : Kernel) (a k : ℕ) :
    w k * moment (L a) k =
      (∑ t ∈ range (k + 1), threshold w L a k t) - w k * rowPrefix (L a) (k + 2) := by
  have hmoment : moment (L a) k =
      (∑ h ∈ range (k + 1), (((k + 1 : ℕ) : Poly) - (h : Poly)) * L a h) -
        rowPrefix (L a) (k + 2) := by
    have htrim : (∑ h ∈ range (k + 2), (((k + 1 : ℕ) : Poly) - (h : Poly)) * L a h) =
        ∑ h ∈ range (k + 1), (((k + 1 : ℕ) : Poly) - (h : Poly)) * L a h := by
      rw [Finset.sum_range_succ]
      simp
    rw [← htrim, rowPrefix, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h _
    push_cast
    ring
  rw [hmoment, triangular_prefix, mul_sub, Finset.mul_sum]
  apply congrArg (fun p : Poly => p - w k * rowPrefix (L a) (k + 2))
  have href := Finset.sum_range_reflect (fun u => w k * rowPrefix (L a) (u + 1)) (k + 1)
  rw [← href]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t ≤ k := by have := Finset.mem_range.mp ht; omega
  simp [threshold, ht']
private theorem positive_threshold (w : ℕ → Poly) (L : Kernel)
    (hw : ∀ a, NonnegCoeff (w a)) (hL : ∀ a b, NonnegCoeff (L a b))
    (a k t : ℕ) : NonnegCoeff (threshold w L a k t) := by
  unfold threshold
  split_ifs
  · exact mul_nonnegCoeff (hw k) (sum_nonnegCoeff _ _ (fun h _ => hL a h))
  · exact zero_nonnegCoeff
private theorem normalized_threshold (w : ℕ → Poly) (L F : Kernel)
    (hN : NormalizedRow w L F) (a k t : ℕ) (ht : t < k) :
    threshold w L a k t = w k * (w a * F (a + 1) (k - t)) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, k - t = b + 1 := ⟨k - t - 1, by omega⟩
  simp only [threshold, if_pos (Nat.le_of_lt ht), hb]
  exact congrArg (fun p : Poly => w k * p) (hN a b)
theorem threshold_difference (w : ℕ → Poly) (L F : Kernel) (d : ℕ)
    (hw : ∀ a, NonnegCoeff (w a)) (hL : ∀ a b, NonnegCoeff (L a b))
    (hN : NormalizedRow w L F) (hB : RectangleBalancing d F)
    (hE : 0 < d → PositiveEdge w L F) (hZ : d = 0 → ZeroEdge L)
    {i k : ℕ} (hik : i < k) (t : ℕ) :
    NonnegCoeff (threshold w L i k t - threshold w L k i t) := by
  have hprod := mul_nonnegCoeff (hw i) (hw k)
  rcases lt_trichotomy t i with hti | hti | hit
  · rw [normalized_threshold w L F hN i k t (by omega),
        normalized_threshold w L F hN k i t hti]
    have hmax : max (i + 1) (k - t) ≤ k + 1 := max_le (by omega) (by omega)
    have hb := hB (k + 1) (i - t) (i + 1) (k - t)
      (Or.inr ⟨by omega, by omega, by omega, by omega⟩) (by omega)
      (hmax.trans (le_max_left _ _))
    rw [show w k * (w i * F (i + 1) (k - t)) - w i * (w k * F (k + 1) (i - t)) =
        (w i * w k) * (F (i + 1) (k - t) - F (k + 1) (i - t)) by ring]
    exact mul_nonnegCoeff hprod hb
  · subst t
    have hlast : threshold w L k i i = w i * L k 0 := by
      simp [threshold, rowPrefix]
    rw [hlast]
    by_cases hd : d = 0
    · rw [hZ hd k (by omega), mul_zero, sub_zero]
      exact positive_threshold w L hw hL i k i
    · rw [normalized_threshold w L F hN i k i hik, hE (by omega) k]
      have hmax : max (i + 1) (k - i) ≤ k + 1 := max_le (by omega) (by omega)
      have hb := hB 0 (k + 1) (i + 1) (k - i) (Or.inl (by omega)) (by omega)
        (hmax.trans (le_max_right _ _))
      rw [show w k * (w i * F (i + 1) (k - i)) - w i * (w k * F 0 (k + 1)) =
          (w i * w k) * (F (i + 1) (k - i) - F 0 (k + 1)) by ring]
      exact mul_nonnegCoeff hprod hb
  · rw [show threshold w L k i t = 0 by simp [threshold, Nat.not_le.mpr hit], sub_zero]
    exact positive_threshold w L hw hL i k t
theorem boundary_nonnegative (w : ℕ → Poly) (L Lnext F : Kernel) (d : ℕ)
    (hw : ∀ a, NonnegCoeff (w a)) (hL : ∀ a b, NonnegCoeff (L a b))
    (hT : TransferRow w L Lnext) (hS : NextSymmetric Lnext)
    (hN : NormalizedRow w L F) (hB : RectangleBalancing d F)
    (hE : 0 < d → PositiveEdge w L F) (hZ : d = 0 → ZeroEdge L) :
    PositivePairs (boundary w L) := by
  intro i k hik
  have hpad : (∑ t ∈ range (i + 1), threshold w L k i t) =
      (∑ t ∈ range (k + 1), threshold w L k i t) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t _ ht
    have hl : ¬ t ≤ i := by
      intro h
      exact ht (Finset.mem_range.mpr (by omega))
    simp [threshold, hl]
  have heq : boundary w L i k =
      ∑ t ∈ range (k + 1), (threshold w L i k t - threshold w L k i t) := by
    unfold boundary
    rw [threshold_expansion, threshold_expansion, hT i k, hT k i, hS i k,
      hpad, Finset.sum_sub_distrib]
    ring
  rw [heq]
  exact sum_nonnegCoeff _ _ (fun t _ => threshold_difference w L F d hw hL hN hB hE hZ hik t)
end
end MO155531.RightBoundary
end OMA155531Flat_0046

section OMA155531Flat_0047
namespace MO155531.RectangleBalance
open Finset Polynomial DeleteColumns DeletionWeight DurfeeDiagram DurfeeSwitch
  DiagramWeight SwitchProduct SwitchWeight TransferTwo
noncomputable section
private def pad {D U : ℕ} (v : Fin D → Fin (U+1)) (r : ℕ) : ℕ :=
  if h : r < D then (v ⟨r,h⟩).val else 0
def diagrams (D U h : ℕ) : Finset Partition := by
  classical
  exact ((univ : Finset (Fin D → Fin (U+1))).image pad).filter (Fit D U h)
@[simp] theorem mem_diagrams {D U h : ℕ} {p : Partition} :
    p ∈ diagrams D U h ↔ Fit D U h p := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro v
    let a : Fin D → Fin (U+1) := fun r => ⟨p r.val,Nat.lt_succ_of_le (v.cap _)⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_univ _,?_⟩,v⟩
    funext r
    by_cases hr : r < D
    · simp [pad,hr,a]
    · simp [pad,hr,v.endRows r (by omega)]
private theorem rankStop (D : ℕ) (p : Partition) : ∃ i, D ≤ i ∨ p i ≤ i :=
  ⟨D,Or.inl (Nat.le_refl _)⟩
def rank (D : ℕ) (p : Partition) : ℕ := Nat.find (rankStop D p)
theorem atRank_rank {D U h : ℕ} {p : Partition} (v : Fit D U h p) :
    AtRank D U h (rank D p) p := by
  constructor
  · exact v
  · intro r hr
    have hp : rank D p - 1 < p (rank D p - 1) := by
      have hh := Nat.find_min (rankStop D p) (m := rank D p - 1)
        (show rank D p - 1 < rank D p by omega)
      change ¬ (D ≤ rank D p - 1 ∨ p (rank D p - 1) ≤ rank D p - 1) at hh
      omega
    have hd := (antitone_nat_of_succ_le v.down) (show r ≤ rank D p - 1 by omega)
    omega
  · have hh : D ≤ rank D p ∨ p (rank D p) ≤ rank D p := Nat.find_spec (rankStop D p)
    rcases hh with hh | hh
    · rw [v.endRows _ hh]
      exact Nat.zero_le _
    · exact hh
theorem rank_unique {D U h e : ℕ} {p : Partition} (v : AtRank D U h e p) :
    rank D p = e := by
  have w := atRank_rank v.fit
  rcases lt_trichotomy (rank D p) e with l | eq | g
  · have h₁ := v.square _ l
    have h₂ := w.corner
    omega
  · exact eq
  · have h₁ := w.square _ g
    have h₂ := v.corner
    omega
def areaSet (D U h base k : ℕ) : Finset Partition :=
  (diagrams D U h).filter (fun p => area D p - base = k)
def rankSet (D U h base k e : ℕ) : Finset Partition :=
  (areaSet D U h base k).filter (fun p => rank D p = e)
theorem mem_rankSet {D U h base k e : ℕ} {p : Partition} :
    p ∈ rankSet D U h base k e ↔ AtRank D U h e p ∧ area D p - base = k := by
  simp only [rankSet,areaSet,mem_filter,mem_diagrams]
  constructor
  · rintro ⟨⟨v,ha⟩,he⟩
    exact ⟨he ▸ atRank_rank v,ha⟩
  · rintro ⟨v,ha⟩
    exact ⟨⟨v.fit,ha⟩,rank_unique v⟩
def mass (d s D U base k : ℕ) : ℚ :=
  ∑ p ∈ areaSet D U (d-s) base k, shifted d D s p
def rankMass (d s D U base k e : ℕ) : ℚ :=
  ∑ p ∈ rankSet D U (d-s) base k e, shifted d D s p
theorem mass_eq_rankSum (d s D U base k N : ℕ) (hN : min D U ≤ N) :
    mass d s D U base k = ∑ e ∈ range (N+1), rankMass d s D U base k e := by
  classical
  unfold mass rankMass rankSet
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have v := mem_diagrams.mp (mem_filter.mp hp).1
  have hb := rank_le_sides (atRank_rank v)
  have hm : rank D p ∈ range (N+1) := mem_range.mpr (by omega)
  symm
  rw [Finset.sum_eq_single (rank D p)]
  · simp
  · intro b _ hb'
    simp [Ne.symm hb']
  · intro hn
    exact False.elim (hn hm)
theorem rankMass_eq_coefficient {d s D U base k e : ℕ}
    (hD : e ≤ D) (hU : e ≤ U) (hadm : d-s ≤ e+e+1) :
    rankMass d s D U base k e = coefficient d e s (U-e) (D-e) base k := by
  classical
  let S := rankSet D U (d-s) base k e
  let T := (profiles e (innerFloor d e s) (U-e) (D-e)).filter (fun q => profileArea e base q = k)
  let W := profileWeight (squareWeight d e s) e (innerFloor d e s) (armCell d e s) (legCell d e s)
  have him : S.image (toProfile D e) = T := by
    ext q
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨v,ha⟩ := mem_rankSet.mp hp
      exact mem_filter.mpr ⟨mem_profiles.mpr (toProfile_fits v),(toProfile_area v base).trans ha⟩
    · intro h
      obtain ⟨hw,ha⟩ := mem_filter.mp h
      have w := mem_profiles.mp hw
      have v := fromProfile_atRank hD hU hadm w
      have hi := to_from hD hU hadm w
      refine mem_image.mpr ⟨fromProfile e q,mem_rankSet.mpr ⟨v,?_⟩,hi⟩
      rw [← toProfile_area v base,hi]
      exact ha
  have hinj : Set.InjOn (toProfile D e) (S : Set Partition) := by
    intro p hp p' hp' heq
    have v := (mem_rankSet.mp hp).1
    have v' := (mem_rankSet.mp hp').1
    calc
      p = fromProfile e (toProfile D e p) := (from_to v).symm
      _ = fromProfile e (toProfile D e p') := congrArg (fromProfile e) heq
      _ = p' := from_to v'
  change (∑ p ∈ S, shifted d D s p) = ∑ q ∈ T, W q
  rw [← him,Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro p hp
  exact shifted_eq_profileWeight (mem_rankSet.mp hp).1
theorem rankMass_zero {d s D U base k e : ℕ}
    (h : ¬ (e ≤ D ∧ e ≤ U ∧ d-s ≤ e+e+1)) : rankMass d s D U base k e = 0 := by
  have he : rankSet D U (d-s) base k e = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have v := (mem_rankSet.mp hp).1
    have hs := rank_le_sides v
    exact h ⟨hs.1,hs.2,rank_admissible v⟩
  simp [rankMass,he]
theorem shifted_nonneg (d D s : ℕ) (p : Partition) : 0 ≤ shifted d D s p := by
  unfold shifted
  apply Finset.prod_nonneg
  intro r _
  exact rowProd_nonneg _ _ _ (fun _ => cellG_nonneg _ _)
theorem rankMass_nonneg (d s D U base k e : ℕ) : 0 ≤ rankMass d s D U base k e :=
  Finset.sum_nonneg (fun p _ => shifted_nonneg d D s p)
theorem mass_le (d s a b t base k : ℕ) (hab : a ≤ b) (hst : s ≤ t) :
    mass d s (b+t) a base k ≤ mass d s (a+t) b base k := by
  let N := a+b+t
  rw [mass_eq_rankSum d s (b+t) a base k N (by dsimp [N]; omega),
    mass_eq_rankSum d s (a+t) b base k N (by dsimp [N]; omega)]
  apply Finset.sum_le_sum
  intro e _
  by_cases h : e ≤ b+t ∧ e ≤ a ∧ d-s ≤ e+e+1
  · rw [rankMass_eq_coefficient h.1 h.2.1 h.2.2,
      rankMass_eq_coefficient (show e ≤ a+t by omega) (show e ≤ b by omega) h.2.2]
    have ha : a+t-e = (a-e)+t := by omega
    have hb : b+t-e = (b-e)+t := by omega
    rw [ha,hb]
    exact coefficient_le d e s (a-e) (b-e) t base k (by omega) hst
  · rw [rankMass_zero h]
    exact rankMass_nonneg _ _ _ _ _ _ _
theorem marked_residual_le (d D U t base k : ℕ) (hDU : D ≤ U) (ht : t ≤ D) :
    mass d t U (D-t) base k ≤ mass d t D (U-t) base k := by
  simpa only [Nat.sub_add_cancel ht,Nat.sub_add_cancel (ht.trans hDU)] using
    mass_le d t (D-t) (U-t) t base k (by omega) (Nat.le_refl _)
private theorem swapFits {e a b : ℕ} {g : ℕ → ℕ} {p : Profile} (h : Fits e g a b p) :
    Fits e g b a p.swap :=
  ⟨h.endB,h.endA,h.downB,h.downA,h.topB,h.topA,h.lowB,h.lowA⟩
private theorem area_swap (e base : ℕ) (p : Profile) :
    profileArea e base p.swap = profileArea e base p := by
  rcases p with ⟨a,b⟩
  simp [profileArea,Nat.add_comm]
private theorem plainWeight_swap (d e : ℕ) (p : Profile) :
    profileWeight (squareWeight d e 0) e (innerFloor d e 0) (armCell d e 0) (legCell d e 0)
        p.swap =
      profileWeight (squareWeight d e 0) e (innerFloor d e 0) (armCell d e 0) (legCell d e 0)
        p := by
  have hl : legCell d e 0 = armCell d e 0 := by
    funext r z
    simp [legCell,armCell,legArg,armArg]
  unfold profileWeight
  rw [hl]
  apply congrArg (fun x : ℚ => squareWeight d e 0 * x)
  apply Finset.prod_congr rfl
  intro r _
  rcases p with ⟨a,b⟩
  exact mul_comm _ _
private theorem plain_coeff_le_swap (d e a b base k : ℕ) :
    coefficient d e 0 a b base k ≤ coefficient d e 0 b a base k := by
  unfold coefficient
  apply weightAt_le_of_inj _ _ (fun p : Profile => p.swap) _ _ _ _ _ _ _ _ _ k
  · intro x _ y _ h
    exact Prod.swap_injective h
  · intro x hx
    exact mem_profiles.mpr (swapFits (mem_profiles.mp hx))
  · intro x _
    exact area_swap e base x
  · intro x _
    exact (plainWeight_swap d e x).symm.le
  · intro x _
    exact profileWeight_nonneg _ _ _ _ _ x (squareWeight_nonneg _ _ _)
      (fun _ _ => cellG_nonneg _ _) (fun _ _ => cellG_nonneg _ _)
theorem plain_mass_swap (d D U base k : ℕ) : mass d 0 D U base k = mass d 0 U D base k := by
  rw [mass_eq_rankSum d 0 D U base k (D+U) (by omega),
    mass_eq_rankSum d 0 U D base k (D+U) (by omega)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e ≤ D ∧ e ≤ U ∧ d-0 ≤ e+e+1
  · rw [rankMass_eq_coefficient h.1 h.2.1 h.2.2,rankMass_eq_coefficient h.2.1 h.1 h.2.2]
    exact le_antisymm (plain_coeff_le_swap _ _ _ _ _ _) (plain_coeff_le_swap _ _ _ _ _ _)
  · rw [rankMass_zero h,rankMass_zero (show ¬ (e ≤ U ∧ e ≤ D ∧ d-0 ≤ e+e+1) by tauto)]
theorem plain_mass_balancing (d A B C E base k : ℕ)
    (hs : A+B = C+E) (hmax : max C E ≤ max A B) :
    mass d 0 A B base k ≤ mass d 0 C E base k := by
  have sort (x y : ℕ) : mass d 0 x y base k =
      mass d 0 (min x y) (max x y) base k := by
    rcases le_total x y with h | h
    · simp only [min_eq_left h,max_eq_right h]
    · simpa only [min_eq_right h,max_eq_left h] using plain_mass_swap d x y base k
  let a := min A B
  let b := max C E
  let t := min C E - a
  have hs' : min A B + max A B = min C E + max C E := by omega
  have h₁ : b+t = max A B := by dsimp [b,t,a]; omega
  have h₂ : a+t = min C E := by dsimp [b,t,a]; omega
  have hab : a ≤ b := by dsimp [a,b]; omega
  calc
    _ = mass d 0 a (max A B) base k := sort A B
    _ = mass d 0 (b+t) a base k := by rw [h₁,plain_mass_swap d a (max A B) base k]
    _ ≤ mass d 0 (a+t) b base k := mass_le _ _ _ _ _ _ _ hab (Nat.zero_le _)
    _ = mass d 0 (min C E) (max C E) base k := by rw [h₂]
    _ = _ := (sort C E).symm
def rectanglePoly (d s D U base : ℕ) : Poly :=
  ∑ p ∈ diagrams D U (d-s), Polynomial.monomial (area D p - base) (shifted d D s p)
theorem rectanglePoly_coeff (d s D U base k : ℕ) :
    (rectanglePoly d s D U base).coeff k = mass d s D U base k := by
  simp only [rectanglePoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,
    mass,areaSet,Finset.sum_filter]
theorem plain_rectangle_balancing (d A B C E base : ℕ)
    (hs : A+B = C+E) (hmax : max C E ≤ max A B) :
    NonnegCoeff (rectanglePoly d 0 C E base - rectanglePoly d 0 A B base) := by
  intro k
  rw [Polynomial.coeff_sub,rectanglePoly_coeff,rectanglePoly_coeff]
  exact sub_nonneg.mpr (plain_mass_balancing _ _ _ _ _ _ _ hs hmax)
theorem marked_residual_rectangle (d D U t base : ℕ) (hDU : D ≤ U) (ht : t ≤ D) :
    NonnegCoeff (rectanglePoly d t D (U-t) base - rectanglePoly d t U (D-t) base) := by
  intro k
  rw [Polynomial.coeff_sub,rectanglePoly_coeff,rectanglePoly_coeff]
  exact sub_nonneg.mpr (marked_residual_le _ _ _ _ _ _ hDU ht)
def diagramKernel (d base : ℕ) : Kernel :=
  fun x y => rectanglePoly d 0 (d+x-1) (d+y-1) base
theorem rightBoundary_rectangleBalancing (d base : ℕ) :
    RightBoundary.RectangleBalancing d (diagramKernel d base) := by
  intro a b c f hpos hs hm
  apply plain_rectangle_balancing
  · rcases hpos with h | ⟨h₁,h₂,h₃,h₄⟩ <;> omega
  · omega
end
end MO155531.RectangleBalance
end OMA155531Flat_0047

section OMA155531Flat_0048
namespace MO155531.RectEntry
open Finset TransferTwo TransferBoundary PathTransfer WordPath
open RectangleWord RectangleBalance DeleteColumns
noncomputable section
theorem entry_eq_closed_sum (N t H finish : ℕ) :
    iterColumn N (transfer matchingWeight) (basisColumn finish) t H =
      ∑ p ∈ closedProfiles N t H finish, MarkedHeight.closingWeight (height H p) t := by
  classical
  rw [← walkSum N t (transfer matchingWeight) (basisColumn finish) H]
  unfold closedProfiles
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases ha : Admissible H p
  · by_cases he : height H p t = finish
    · simp [ha, he, basisColumn, weight_of_admissible ha]
    · simp [ha, he, basisColumn]
  · simp [ha, weight_of_inadmissible ha]
theorem sum_rows (D U H finish N : ℕ) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) (F : Partition → Poly) :
    (∑ p ∈ closedProfiles N (D+1) H finish, F (toRows D (runsOfProfile H p))) =
      ∑ ν ∈ diagrams D U (D+1-H), F ν := by
  classical
  let E := closedRectangleEquiv D U H finish N balance cutoff
  refine Finset.sum_bij (fun p hp => (E ⟨p, hp⟩).val) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_diagrams.mpr (E ⟨p, hp⟩).property
  · intro p hp p' hp' h
    have hx : (⟨p, hp⟩ : {q : Profile N (D+1) // q ∈ closedProfiles N (D+1) H finish}) =
        ⟨p', hp'⟩ := E.injective (Subtype.ext h)
    exact congrArg Subtype.val hx
  · intro ν hν
    let x : {v : Partition // Fit D U (D+1-H) v} := ⟨ν, mem_diagrams.mp hν⟩
    exact ⟨(E.symm x).val, (E.symm x).property, congrArg Subtype.val (E.apply_symm_apply x)⟩
  · intro p hp
    rfl
theorem reverse_closings (D H : ℕ) (r : ℕ → ℕ) :
    (∏ i ∈ range D, matchingWeight (downHeight H r i)) =
      Normalization.product D (fun j => H + toRows D r j + j - D) := by
  calc
    _ = ∏ j ∈ range D, matchingWeight (downHeight H r (D - 1 - j)) :=
      (Finset.prod_range_reflect (fun i => matchingWeight (downHeight H r i)) D).symm
    _ = _ := by
      unfold Normalization.product
      apply Finset.prod_congr rfl
      intro j hj
      rw [show D - 1 - j = D - (j+1) by omega,
        downHeight_at_row (Finset.mem_range.mp hj) H r]
theorem profile_rows_weight {D U H finish N : ℕ} {p : Profile N (D+1)}
    (hp : p ∈ closedProfiles N (D+1) H finish) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) :
    MarkedHeight.closingWeight (height H p) (D+1) = matchingWeight finish *
      Normalization.product D (fun j => H + toRows D (runsOfProfile H p) j + j - D) := by
  have ha := (mem_closed.mp hp).1
  have he := (mem_closed.mp hp).2
  have hw := closingWeight_split (runs_fit ha he balance) balance cutoff
  rw [profileOf_runsOf ha he balance cutoff, reverse_closings, mul_comm] at hw
  exact hw
theorem entry_rows (D U H finish N : ℕ) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) :
    iterColumn N (transfer matchingWeight) (basisColumn finish) (D+1) H =
      matchingWeight finish * ∑ ν ∈ diagrams D U (D+1-H),
        Normalization.product D (fun j => H + ν j + j - D) := by
  rw [entry_eq_closed_sum]
  calc
    _ = ∑ p ∈ closedProfiles N (D+1) H finish,
        matchingWeight finish * Normalization.product D
          (fun j => H + toRows D (runsOfProfile H p) j + j - D) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact profile_rows_weight hp balance cutoff
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg (fun z : Poly => matchingWeight finish * z)
        (sum_rows D U H finish N balance cutoff
          (fun ν => Normalization.product D (fun j => H + ν j + j - D)))
theorem normalized_entry (D U H finish N d : ℕ) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) (staircase : D + 1 = H + d) :
    iterColumn N (transfer matchingWeight) (basisColumn finish) (D+1) H =
      matchingWeight finish * Normalization.product D (Normalization.heights d (Normalization.lower d)) *
        ∑ ν ∈ diagrams D U d,
          Polynomial.monomial (Normalization.excess d D ν) (DeletionWeight.shifted d D 0 ν) := by
  have hd : D+1-H = d := by omega
  rw [entry_rows D U H finish N balance cutoff, hd, mul_assoc]
  apply congrArg (fun z : Poly => matchingWeight finish * z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν hν
  have eqh : (fun j => H + ν j + j - D) = Normalization.heights d ν := by
    funext j
    unfold Normalization.heights
    omega
  rw [eqh]
  exact Normalization.matching_rectangle d D ν (fun j _ => (mem_diagrams.mp hν).stair j)
theorem excess_eq_area_sub {D U d : ℕ} {ν : Partition} (v : Fit D U d ν) :
    Normalization.excess d D ν = area D ν - area D (Normalization.lower d) := by
  unfold Normalization.excess area
  exact Finset.sum_tsub_distrib (range D) (fun j _ => v.stair j)
theorem entry_rectanglePoly (D U H finish N d : ℕ) (balance : H + U = D + finish + 1)
    (cutoff : finish + D + 1 < N) (staircase : D + 1 = H + d) :
    iterColumn N (transfer matchingWeight) (basisColumn finish) (D+1) H =
      matchingWeight finish * Normalization.product D (Normalization.heights d (Normalization.lower d)) *
        rectanglePoly d 0 D U (area D (Normalization.lower d)) := by
  rw [normalized_entry D U H finish N d balance cutoff staircase]
  apply congrArg (fun z : Poly =>
    matchingWeight finish * Normalization.product D (Normalization.heights d (Normalization.lower d)) * z)
  unfold rectanglePoly
  simp only [Nat.sub_zero]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [excess_eq_area_sub (mem_diagrams.mp hν)]
end
end MO155531.RectEntry
end OMA155531Flat_0048

section OMA155531Flat_0049
namespace MO155531.ActualRight
open Finset
open MO155531.TransferTwo MO155531.TransferBoundary MO155531.PolynomialRows
open MO155531.MatchingField MO155531.Symmetrizer MO155531.RectangleBalance
open MO155531.DeleteColumns MO155531.RightBoundary
noncomputable section
def base (d : ℕ) : ℕ := area d (Normalization.lower d)
private theorem padded_area (d R : ℕ) (h : d ≤ R + 1) :
    area R (Normalization.lower d) = base d := by
  unfold base area
  have hz (r : ℕ) (hr : d ≤ r + 1) : Normalization.lower d r = 0 := by
    unfold Normalization.lower RectWeight.innerRow
    omega
  by_cases hRd : R ≤ d
  · apply Finset.sum_subset (Finset.range_mono hRd)
    intro r _ hr
    have hn : ¬ r < R := fun z => hr (Finset.mem_range.mpr z)
    exact hz r (by omega)
  · symm
    apply Finset.sum_subset (Finset.range_mono (show d ≤ R by omega))
    intro r _ hr
    have hn : ¬ r < d := fun z => hr (Finset.mem_range.mpr z)
    exact hz r (by omega)
private theorem raw_rectangle (D U H k d : ℕ) (balance : H + U = D + k + 1)
    (stair : D + 1 = H + d) :
    rowIter w (delta H) (D+1) k =
      w k * ι (Normalization.product D (Normalization.heights d (Normalization.lower d))) *
        ι (rectanglePoly d 0 D U (area D (Normalization.lower d))) := by
  let N := H + k + D + 3
  have hH : H < N := by dsimp [N]; omega
  have hc : k + D + 1 < N := by dsimp [N]; omega
  have hmap := LastStep.map_entry_eq_rowIter ι matchingWeight N H hH (D+1) k (by omega)
  calc
    _ = ι (iterColumn N (transfer matchingWeight) (basisColumn k) (D+1) H) := hmap.symm
    _ = _ := by
      rw [RectEntry.entry_rectanglePoly D U H k N d balance hc stair]
      simp only [map_mul, w]
private theorem scaled_positive_row (i : ℕ) (hi : 0 < i) (t b : ℕ) :
    denom w i * rowIter w (sRow w i) t b = rowIter w (delta (i+1)) (i+t) b := by
  induction t generalizing b with
  | zero =>
    cases i with
    | zero => omega
    | succ p =>
      change denom w (p+1) * (rowIter w (delta (p+2)) (p+1) b / denom w (p+1)) =
        rowIter w (delta (p+2)) (p+1) b
      rw [mul_comm, div_mul_cancel₀ _ (denom_ne_zero w w_ne _)]
  | succ t ih =>
    change denom w i * (w b * ∑ h ∈ range (b+2), rowIter w (sRow w i) t h) =
      w b * ∑ h ∈ range (b+2), rowIter w (delta (i+1)) (i+t) h
    calc
      _ = w b * ∑ h ∈ range (b+2), denom w i * rowIter w (sRow w i) t h := by
        rw [← Finset.mul_sum]
        ring
      _ = _ := by simp_rw [ih]
private theorem scaled_L (d i k : ℕ) :
    denom w i * ι (L (d+1) i k) = rowIter w (delta (i+1)) ((d+i)+1) k := by
  rw [embed_L]
  cases i with
  | zero =>
    change 1 * rowIter w (delta 0) (d+1) k = rowIter w (delta 1) (d+1) k
    have e : rowT w (delta 0) = rowT w (delta 1) := by
      funext b
      simp [rowT_delta]
    rw [one_mul, ← rowIter_shift w (delta 0) d, ← rowIter_shift w (delta 1) d, e]
  | succ p =>
    rw [← show (p+1)+(d+1) = (d+(p+1))+1 by omega]
    exact scaled_positive_row (p+1) (by omega) (d+1) k
private theorem embedded_baseline (d i : ℕ) :
    ι (Normalization.product (d+i) (Normalization.heights d (Normalization.lower d))) =
      denom w i * w i := by
  rw [Normalization.baseline, map_prod]
  have hprod (m : ℕ) : (∏ j ∈ range m, ι (matchingWeight j)) = denom w m := by
    induction m with
    | zero => simp [denom]
    | succ m ih => rw [Finset.prod_range_succ, ih]; rfl
  exact hprod (i+1)
private theorem diagram_succ (d i k : ℕ) :
    diagramKernel d (base d) (i+1) (k+1) = rectanglePoly d 0 (d+i) (d+k) (base d) := by
  unfold diagramKernel
  rw [show d+(i+1)-1=d+i by omega, show d+(k+1)-1=d+k by omega]
theorem L_rectangle (d i k : ℕ) :
    L (d+1) i k = matchingWeight i * matchingWeight k *
      diagramKernel d (base d) (i+1) (k+1) := by
  apply embedding_injective
  apply mul_left_cancel₀ (denom_ne_zero w w_ne i)
  have hr := raw_rectangle (d+i) (d+k) (i+1) k d (by omega) (by omega)
  rw [embedded_baseline, padded_area d (d+i) (by omega)] at hr
  rw [scaled_L, hr, diagram_succ]
  simp only [map_mul, w]
  ring
theorem normalizedRow (d : ℕ) :
    NormalizedRow matchingWeight (L d) (diagramKernel d (base d)) := by
  intro i k
  have hk : matchingWeight k ≠ 0 := by
    intro h
    apply w_ne k
    simp [w, h]
  apply mul_left_cancel₀ hk
  calc
    _ = L (d+1) i k := rfl
    _ = _ := by rw [L_rectangle]; ring
theorem positiveEdge (d : ℕ) (hd : 0 < d) :
    PositiveEdge matchingWeight (L d) (diagramKernel d (base d)) := by
  intro k
  cases d with
  | zero => omega
  | succ p =>
    apply embedding_injective
    have hr := raw_rectangle p ((p+1)+k) 0 k (p+1) (by omega) (by omega)
    rw [Normalization.baseline_small (p+1) p (by omega), map_one, mul_one,
      padded_area (p+1) p (by omega)] at hr
    have hk : diagramKernel (p+1) (base (p+1)) 0 (k+1) =
        rectanglePoly (p+1) 0 p ((p+1)+k) (base (p+1)) := by
      unfold diagramKernel
      rw [show p+1+0-1=p by omega, show (p+1)+(k+1)-1=(p+1)+k by omega]
    calc
      _ = ι (L (p+1) 0 k) := congrArg ι (L_symmetric (p+1) k 0)
      _ = rowIter w (delta 0) (p+1) k := embed_L (p+1) 0 k
      _ = _ := by rw [hk, map_mul]; exact hr
theorem zeroEdge : ZeroEdge (L 0) := by
  intro k hk
  apply embedding_injective
  rw [embed_L, map_zero]
  change sRow w k 0 = 0
  rw [sRow_zero_column]
  simp [delta, show k ≠ 0 by omega]
theorem boundary_positive (d : ℕ) :
    PositivePairs (RightBoundary.boundary matchingWeight (L d)) := by
  apply boundary_nonnegative matchingWeight (L d) (L (d+1))
    (diagramKernel d (base d)) d
  · exact matchingWeight_nonnegCoeff
  · exact L_nonnegative d
  · intro i k; rfl
  · exact L_symmetric (d+1)
  · exact normalizedRow d
  · exact rightBoundary_rectangleBalancing d (base d)
  · exact positiveEdge d
  · intro h; subst d; exact zeroEdge
end
end MO155531.ActualRight
end OMA155531Flat_0049

section OMA155531Flat_0050
namespace MO155531.LeftBoundary
open Finset Polynomial MO155531.TransferTwo
noncomputable section
def fibre {α : Type*} (s : Finset α) (area : α → ℕ) (e : ℕ) : Finset α :=
  s.filter (fun x => area x = e)
def eventSet {α : Type*} (s : Finset α) (gap : α → ℕ) (t : ℕ) : Finset α :=
  s.filter (fun x => t ≤ gap x)
def ThresholdInjection {α : Type*} (s : Finset α) (w : α → ℚ)
    (cols rows : α → ℕ) (t : ℕ) : Prop :=
  ∃ f : α → α, Set.InjOn f (eventSet s rows t : Set α) ∧
    (∀ x ∈ eventSet s rows t, f x ∈ eventSet s cols t) ∧
    ∀ x ∈ eventSet s rows t, w x ≤ w (f x)
theorem event_mass_le {α : Type*} (s : Finset α) (w : α → ℚ)
    (c r : α → ℕ) (t : ℕ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hm : ThresholdInjection s w c r t) :
    (∑ x ∈ eventSet s r t, w x) ≤ ∑ x ∈ eventSet s c t, w x := by
  obtain ⟨f, hj, hf, hle⟩ := hm
  have h := MO155531.SwitchWeight.weightAt_le_of_inj (eventSet s r t) (eventSet s c t)
    f hj hf (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) w w hle
    (fun y hy => hw y (Finset.mem_filter.mp hy).1) 0
  simpa using h
theorem sum_gap {α : Type*} (s : Finset α) (w : α → ℚ) (g : α → ℕ)
    (N : ℕ) (hb : ∀ x ∈ s, g x ≤ N) :
    (∑ x ∈ s, w x * (g x : ℚ)) =
      ∑ u ∈ range N, ∑ x ∈ eventSet s g (u+1), w x := by
  classical
  calc
    _ = ∑ x ∈ s, ∑ u ∈ range N, if u+1 ≤ g x then w x else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hfilter : (range N).filter (fun u => u+1 ≤ g x) = range (g x) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range]
        have h := hb x hx
        omega
      rw [← Finset.sum_filter, hfilter]
      simp [nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      simp only [eventSet, Finset.sum_filter]
def markPoly {α : Type*} (s : Finset α) (area : α → ℕ) (w mark : α → ℚ) : Poly :=
  ∑ x ∈ s, Polynomial.monomial (area x) (w x * mark x)
theorem coeff_markPoly {α : Type*} (s : Finset α) (area : α → ℕ)
    (w mark : α → ℚ) (e : ℕ) :
    (markPoly s area w mark).coeff e = ∑ x ∈ fibre s area e, w x * mark x := by
  simp only [markPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    fibre, Finset.sum_filter]
def endpoint (i : ℕ) : ℚ := if i = 0 then 1 else 0
def markedIncrement (i g : ℕ) : ℚ := (g : ℚ) - 1 + endpoint i
theorem marked_increment_difference {i k : ℕ} (hik : i < k) (c r : ℕ) :
    markedIncrement i c - markedIncrement k r = (c : ℚ) - r + endpoint i := by
  have hk : k ≠ 0 := by omega
  simp only [markedIncrement, endpoint, if_neg hk]
  ring
theorem transpose_antisymmetry {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : Finset β) (tr : α → β) (hinj : Set.InjOn tr (s : Set α)) (him : s.image tr = t)
    (area : α → ℕ) (areaT : β → ℕ) (w : α → ℚ) (wT : β → ℚ)
    (ha : ∀ x ∈ s, areaT (tr x) = area x) (hw : ∀ x ∈ s, wT (tr x) = w x)
    (c : α → ℕ) (revGap : β → ℕ) {i k : ℕ} (hik : i < k) :
    markPoly s area w (fun x => markedIncrement i (c x)) -
      markPoly t areaT wT (fun y => markedIncrement k (revGap y)) =
    markPoly s area w (fun x => (c x : ℚ) - revGap (tr x) + endpoint i) := by
  classical
  have heq : markPoly t areaT wT (fun y => markedIncrement k (revGap y)) =
      markPoly s area w (fun x => markedIncrement k (revGap (tr x))) := by
    unfold markPoly
    rw [← him, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro x hx
    rw [ha x hx, hw x hx]
  rw [heq]
  unfold markPoly
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Polynomial.monomial_sub, ← mul_sub, marked_increment_difference hik]
theorem gap_nonnegative {α : Type*} (s : Finset α) (area : α → ℕ) (w : α → ℚ)
    (c r : α → ℕ) (C R i : ℕ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hc : ∀ x ∈ s, c x ≤ C) (hr : ∀ x ∈ s, r x ≤ R)
    (hinj : ∀ e t, 0 < t → t ≤ R → ThresholdInjection (fibre s area e) w c r t) :
    NonnegCoeff (markPoly s area w (fun x => (c x : ℚ) - r x + endpoint i)) := by
  classical
  intro e
  rw [coeff_markPoly]
  let a := fibre s area e
  have ha : ∀ x ∈ a, x ∈ s := fun x hx => (Finset.mem_filter.mp hx).1
  have hwa : ∀ x ∈ a, 0 ≤ w x := fun x hx => hw x (ha x hx)
  have hgap : (∑ x ∈ a, w x * (r x : ℚ)) ≤ ∑ x ∈ a, w x * (c x : ℚ) := by
    rw [sum_gap a w r (max C R) (fun x hx => (hr x (ha x hx)).trans (le_max_right _ _)),
      sum_gap a w c (max C R) (fun x hx => (hc x (ha x hx)).trans (le_max_left _ _))]
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : u+1 ≤ R
    · exact event_mass_le a w c r _ hwa (hinj e (u+1) (by omega) hu)
    · have hempty : eventSet a r (u+1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxa, hux⟩ := Finset.mem_filter.mp hx
        have h := hr x (ha x hxa)
        omega
      rw [hempty, Finset.sum_empty]
      exact Finset.sum_nonneg fun x hx => hwa x (Finset.mem_filter.mp hx).1
  have hdelta : 0 ≤ endpoint i := by unfold endpoint; split <;> norm_num
  have hplus : 0 ≤ ∑ x ∈ a, w x * endpoint i :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hwa x hx) hdelta
  change 0 ≤ ∑ x ∈ a, w x * ((c x : ℚ) - r x + endpoint i)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  exact add_nonneg (sub_nonneg.mpr hgap) hplus
theorem partition_nonnegative (s : Finset MO155531.DeleteColumns.Partition)
    (tr : MO155531.DeleteColumns.Partition → MO155531.DeleteColumns.Partition)
    (area : MO155531.DeleteColumns.Partition → ℕ) (w : MO155531.DeleteColumns.Partition → ℚ)
    (H U d i : ℕ) (hw : ∀ p ∈ s, 0 ≤ w p)
    (hfit : ∀ p ∈ s, MO155531.DeleteColumns.Fit H U d p)
    (htr : ∀ p ∈ s, MO155531.DeleteColumns.Fit U H d (tr p))
    (hinj : ∀ e t, 0 < t → t ≤ H → ThresholdInjection (fibre s area e) w
      (MO155531.DeleteColumns.colGap U d) (fun p => MO155531.DeleteColumns.colGap H d (tr p)) t) :
    NonnegCoeff (markPoly s area w (fun p => (MO155531.DeleteColumns.colGap U d p : ℚ) -
      MO155531.DeleteColumns.colGap H d (tr p) + endpoint i)) :=
  gap_nonnegative s area w _ _ U H i hw
    (fun p hp => MO155531.DeleteColumns.colGap_le_width (hfit p hp))
    (fun p hp => MO155531.DeleteColumns.colGap_le_width (htr p hp)) hinj
end
end MO155531.LeftBoundary
end OMA155531Flat_0050

section OMA155531Flat_0051
namespace MO155531.MarkedRectangle
open Finset Polynomial DeleteColumns DeletionWeight RectangleBalance LeftBoundary TransferTwo
noncomputable section
def baseArea (d : ℕ) : ℕ := area d (minimum d 0)
abbrev rawSet (D U d A : ℕ) := areaSet D U d 0 A
private theorem mem_raw {D U d A : ℕ} {p : Partition} :
    p ∈ rawSet D U d A ↔ Fit D U d p ∧ area D p = A := by
  simp only [rawSet, areaSet, mem_filter, mem_diagrams, Nat.sub_zero]
private theorem base_stable {D d : ℕ} (hd : d ≤ D) :
    baseArea d = area D (minimum d 0) := by
  unfold baseArea area
  apply Finset.sum_subset (Finset.range_mono hd)
  intro r _ hr
  have h : d ≤ r := by
    by_contra! h
    exact hr (Finset.mem_range.mpr h)
  simp only [minimum, Nat.sub_zero]
  omega
theorem area_split {d D U : ℕ} (hd : d ≤ D) {p : Partition} (v : Fit D U d p) :
    Normalization.excess d D p + baseArea d = area D p := by
  rw [base_stable hd]
  unfold Normalization.excess area
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hs := v.stair r
  simp only [Normalization.lower, RectWeight.innerRow, minimum, Nat.sub_zero]
  omega
private theorem fibre_excess {d D U : ℕ} (hd : d ≤ D) (e : ℕ) :
    fibre (diagrams D U d) (Normalization.excess d D) e =
      rawSet D U d (e + baseArea d) := by
  classical
  ext p
  simp only [fibre, mem_filter, mem_diagrams, mem_raw]
  constructor
  · rintro ⟨v, he⟩
    exact ⟨v, by have h := area_split hd v; omega⟩
  · rintro ⟨v, he⟩
    exact ⟨v, by have h := area_split hd v; omega⟩
def eventMass (d D U A t : ℕ) : ℚ :=
  ∑ p ∈ eventSet (rawSet D U d A) (colGap U d) t, shifted d D 0 p
def baseline (d t : ℕ) : ℚ := shifted d d 0 (addCols d t (minimum d t))
private theorem mem_mark {D U d A t : ℕ} {p : Partition} :
    p ∈ eventSet (rawSet D U d A) (colGap U d) t ↔
      (Fit D U d p ∧ area D p = A) ∧ t ≤ colGap U d p := by
  simp only [eventSet, mem_filter, mem_raw]
theorem event_eq_restored (d D U A t : ℕ) (hd : d ≤ D) (ht : t ≤ U) (ha : d*t ≤ A) :
    eventMass d D U A t = baseline d t * mass d t D (U-t) 0 (A-d*t) := by
  classical
  let reduced := rawSet D (U-t) (d-t) (A-d*t)
  let marked := eventSet (rawSet D U d A) (colGap U d) t
  have image_eq : reduced.image (addCols d t) = marked := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v,hA⟩ := mem_raw.mp hq
      have vp := ((deletionEquiv D U d t hd ht).symm ⟨q,v⟩).property
      change Fit D U d (addCols d t q) ∧ t ≤ colGap U d (addCols d t q) at vp
      exact mem_mark.mpr ⟨⟨vp.1, by rw [area_add D d t hd q, hA]; omega⟩,vp.2⟩
    · intro hp
      obtain ⟨⟨v,hA⟩,hgap⟩ := mem_mark.mp hp
      refine Finset.mem_image.mpr ⟨eraseCols d t p, ?_, add_erase v hgap⟩
      refine mem_raw.mpr ⟨eraseCols_fit v hgap, ?_⟩
      have h := area_erase hd v hgap
      omega
  have hinj : Set.InjOn (addCols d t) (reduced : Set Partition) := by
    intro p _ q _ h
    have e := congrArg (eraseCols d t) h
    simpa only [erase_add] using e
  change (∑ p ∈ marked, shifted d D 0 p) = baseline d t * ∑ q ∈ reduced, shifted d D t q
  rw [← image_eq, Finset.sum_image hinj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have v := (mem_raw.mp hq).1
  calc
    _ = shifted d D 0 (addCols d t (minimum d t)) * shifted d D t q :=
      restore_weight d D t q (fun r _ => v.stair r)
    _ = _ := congrArg (fun z : ℚ => z * shifted d D t q) (baseline_stable d t D hd)
private theorem event_zero_small (d D U A t : ℕ) (hd : d ≤ D) (ha : A < d*t) :
    eventMass d D U A t = 0 := by
  unfold eventMass
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨⟨v,hA⟩,hg⟩ := mem_mark.mp hp
  have h := area_erase hd v hg
  omega
theorem threshold_le (d D U A t : ℕ) (hd : d ≤ D) (hDU : D ≤ U) :
    eventMass d U D A t ≤ eventMass d D U A t := by
  by_cases ht : t ≤ D
  · by_cases ha : d*t ≤ A
    · rw [event_eq_restored d U D A t (hd.trans hDU) ht ha,
        event_eq_restored d D U A t hd (ht.trans hDU) ha]
      have h := marked_residual_rectangle d D U t 0 hDU ht (A-d*t)
      rw [Polynomial.coeff_sub, rectanglePoly_coeff, rectanglePoly_coeff] at h
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (shifted_nonneg d d 0 _)
    · simp only [event_zero_small d U D A t (hd.trans hDU) (by omega),
        event_zero_small d D U A t hd (by omega), le_refl]
  · have hz : eventMass d U D A t = 0 := by
      unfold eventMass
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨⟨v,_⟩,hg⟩ := mem_mark.mp hp
      have h := colGap_le_width v
      omega
    rw [hz]
    exact Finset.sum_nonneg (fun p _ => shifted_nonneg d D 0 p)
def gapMass (d D U A : ℕ) : ℚ :=
  ∑ p ∈ rawSet D U d A, shifted d D 0 p * (colGap U d p : ℚ)
theorem gapMass_le (d D U A : ℕ) (hd : d ≤ D) (hDU : D ≤ U) :
    gapMass d U D A ≤ gapMass d D U A := by
  unfold gapMass
  rw [sum_gap (rawSet U D d A) (shifted d U 0) (colGap D d) U
    (fun _ hp => (colGap_le_width (mem_raw.mp hp).1).trans hDU),
    sum_gap (rawSet D U d A) (shifted d D 0) (colGap U d) U
    (fun _ hp => colGap_le_width (mem_raw.mp hp).1)]
  exact Finset.sum_le_sum fun u _ => threshold_le d D U A (u+1) hd hDU
def oriented (d D U i : ℕ) : Poly :=
  markPoly (diagrams D U d) (Normalization.excess d D) (shifted d D 0)
    (fun p => markedIncrement i (colGap U d p))
theorem oriented_coeff (d D U i e : ℕ) (hd : d ≤ D) :
    (oriented d D U i).coeff e =
      gapMass d D U (e + baseArea d) - mass d 0 D U 0 (e + baseArea d) +
        mass d 0 D U 0 (e + baseArea d) * endpoint i := by
  rw [oriented, coeff_markPoly, fibre_excess hd]
  simp only [markedIncrement, mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, gapMass, mass, Nat.sub_zero, rawSet]
theorem left_rectangle_nonnegative (d i k : ℕ) (hik : i < k) :
    NonnegCoeff (oriented d (d+i) (d+k) i - oriented d (d+k) (d+i) k) := by
  intro e
  have hD : d ≤ d+i := by omega
  have hU : d ≤ d+k := by omega
  have hDU : d+i ≤ d+k := by omega
  have hk : k ≠ 0 := by omega
  rw [Polynomial.coeff_sub, oriented_coeff d (d+i) (d+k) i e hD,
      oriented_coeff d (d+k) (d+i) k e hU, ← plain_mass_swap d (d+i) (d+k) 0 (e+baseArea d)]
  have hgap := gapMass_le d (d+i) (d+k) (e+baseArea d) hD hDU
  have hm : 0 ≤ mass d 0 (d+i) (d+k) 0 (e+baseArea d) :=
    Finset.sum_nonneg (fun p _ => shifted_nonneg d (d+i) 0 p)
  have hi : 0 ≤ endpoint i := by unfold endpoint; split <;> norm_num
  have hz : endpoint k = 0 := by simp [endpoint, hk]
  rw [hz, mul_zero, add_zero]
  linarith only [hgap, mul_nonneg hm hi]
end
end MO155531.MarkedRectangle
end OMA155531Flat_0051

section OMA155531Flat_0052
namespace MO155531.LocalPositive
open Finset Polynomial
open MO155531.TransferTwo MO155531.TransferBoundary MO155531.Curvature
noncomputable section
theorem contract_local (N t : ℕ) (hN : 0 < N) (A : Kernel)
    (ha : ∀ i k, i < k → k < N → k ≤ t+1 → NonnegCoeff (A i k)) :
    NonnegCoeff (contract N A (iterTwo N (transfer matchingWeight) terminalPair t)) := by
  unfold MO155531.Curvature.contract
  apply sum_nonnegCoeff
  intro k hk
  apply sum_nonnegCoeff
  intro i hi
  have hik := mem_range.mp hi
  by_cases hb : k ≤ t+1
  · exact mul_nonnegCoeff (ha i k hik (mem_range.mp hk) hb)
      (iterTwo_nonnegCoeff matchingWeight_nonnegCoeff terminalPair_positive N t i k hik)
  · rw [pair_support hN t hik (by omega), mul_zero]
    exact zero_nonnegCoeff
theorem contract_from_local_boundary (n t d : ℕ) (hn : n=2*t+d+2) (A B : Kernel)
    (hmatch : ∀ i k, i<k → k+d+2 ≤ n+1 → A i k = B i k)
    (hB : PositivePairs B) :
    NonnegCoeff (contract (n+1) A (iterTwo (n+1) (transfer matchingWeight) terminalPair t)) := by
  apply contract_local _ _ (by omega)
  intro i k hik hk ht
  rw [hmatch i k hik (by omega)]
  exact hB i k hik
def leftActual (d i k : ℕ) : Poly :=
  (matchingWeight i * matchingWeight k) *
  (MO155531.MarkedRectangle.oriented d (d+i) (d+k) i -
   MO155531.MarkedRectangle.oriented d (d+k) (d+i) k)
theorem leftActual_positive (d : ℕ) : PositivePairs (leftActual d) := by
  intro i k hik
  exact mul_nonnegCoeff (mul_nonnegCoeff (matchingWeight_nonnegCoeff _) (matchingWeight_nonnegCoeff _))
    (MO155531.MarkedRectangle.left_rectangle_nonnegative d i k hik)
end
end MO155531.LocalPositive
end OMA155531Flat_0052

section OMA155531Flat_0053
namespace MO155531.Assembly
open MO155531.TransferTwo MO155531.Curvature MO155531.PolynomialRows
open MO155531.ActualConjugation MO155531.LocalPositive
noncomputable section
abbrev positiveBoundary (d : ℕ) := RightBoundary.boundary matchingWeight (L d)
abbrev finiteRight (N d : ℕ) :=
  heightKernel N (transfer matchingWeight)
    (advanceRows N (transfer matchingWeight) sym d) basisRows
abbrev finiteLeft (N d : ℕ) :=
  heightKernel N (transfer matchingWeight) sym
    (advanceRows N (transfer matchingWeight) basisRows d)
theorem from_right (n j r d : ℕ) (hn : n = j+r+2) (hd : j=r+d)
    (hentry : ∀ i k, i<k → k+d+2 ≤ n+1 →
      finiteRight (n+1) d i k = positiveBoundary d i k) :
    NonnegCoeff (gapChange n j) := by
  rw [gapChange_eq_curvature n j (by omega), ← factor_right n j r d hn hd]
  exact contract_from_local_boundary n r d (by omega) _ _ hentry (ActualRight.boundary_positive d)
theorem from_left (n j r d : ℕ) (hn : n = j+r+2) (hd : r=j+d)
    (hentry : ∀ i k, i<k → k+d+2 ≤ n+1 →
      finiteLeft (n+1) d i k = leftActual d i k) :
    NonnegCoeff (gapChange n j) := by
  rw [gapChange_eq_curvature n j (by omega), ← factor_left n j r d hn hd]
  exact contract_from_local_boundary n j d (by omega) _ _ hentry (leftActual_positive d)
end
end MO155531.Assembly
end OMA155531Flat_0053

section OMA155531Flat_0054
namespace MO155531.RightKernel
open Finset TransferTwo TransferBoundary Curvature
noncomputable section
theorem rowStep_local (w : ℕ → Poly) (N : ℕ) (x : ℕ → Poly) (b : ℕ) (hb : b+2 ≤ N) :
    rowStep N (transfer w) x b = w b * ∑ a ∈ range (b+2), x a := by
  unfold rowStep
  calc
    _ = ∑ a ∈ range (b+2), x a * transfer w a b := by
      symm
      apply Finset.sum_subset (Finset.range_mono hb)
      intro a _ ha
      have hout : ¬ a ≤ b+1 := fun h => ha (Finset.mem_range.mpr (by omega))
      simp [transfer, hout]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have h := Finset.mem_range.mp ha
      simp [transfer, show a ≤ b+1 by omega, mul_comm]
theorem advanceRows_local (w : ℕ → Poly) (N : ℕ) (S : Kernel) (P : ℕ → Kernel)
    (hzero : ∀ a b, P 0 a b = S a b)
    (hstep : ∀ t a b, P (t+1) a b = w b * ∑ h ∈ range (b+2), P t a h)
    (t a b : ℕ) (hb : b+t < N) :
    advanceRows N (transfer w) S t a b = P t a b := by
  induction t generalizing b with
  | zero => exact (hzero a b).symm
  | succ t ih =>
    change rowStep N (transfer w) (advanceRows N (transfer w) S t a) b = P (t+1) a b
    rw [rowStep_local w N _ b (by omega), hstep]
    apply congrArg (fun z : Poly => w b * z)
    apply Finset.sum_congr rfl
    intro h hh
    exact ih h (by have := Finset.mem_range.mp hh; omega)
theorem advanceRows_rowPower (N : ℕ) (S : Kernel) (t a b : ℕ) (hb : b+t < N) :
    advanceRows N (transfer matchingWeight) S t a b =
      PolynomialRows.rowPower (S a) t b :=
  advanceRows_local matchingWeight N S (fun j i => PolynomialRows.rowPower (S i) j)
    (fun _ _ => rfl) (fun _ _ _ => rfl) t a b hb
theorem basisRows_support (w : ℕ → Poly) (N t a b : ℕ) (hout : b+t < a) :
    advanceRows N (transfer w) basisRows t a b = 0 := by
  induction t generalizing b with
  | zero =>
    change basisColumn a b = 0
    simp [basisColumn, show b ≠ a by omega]
  | succ t ih =>
    change (∑ h ∈ range N, advanceRows N (transfer w) basisRows t a h * transfer w h b) = 0
    apply Finset.sum_eq_zero
    intro h _
    by_cases hh : h ≤ b+1
    · rw [ih h (by omega), zero_mul]
    · simp [transfer, hh]
theorem rowStep_basis (N : ℕ) (T : Kernel) (h b : ℕ) (hh : h < N) :
    rowStep N T (basisRows h) b = T h b := by
  unfold rowStep
  rw [Finset.sum_eq_single_of_mem h (Finset.mem_range.mpr hh)
    (fun a _ ha => by simp [basisRows, basisColumn, ha])]
  simp [basisRows, basisColumn]
private theorem sum_basis_right (N : ℕ) (f : ℕ → Poly) (k : ℕ) (hk : k < N) :
    (∑ h ∈ range N, f h * basisRows h k) = f k := by
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)
    (fun h _ hh => by simp [basisRows, basisColumn, Ne.symm hh])]
  simp [basisRows, basisColumn]
theorem seed_basis (N : ℕ) (T X : Kernel) (i k : ℕ) (hk : k < N) :
    seed N T X basisRows i k =
      (k : Poly) * rowStep N T (X k) i -
      rowStep N T (fun h => (h : Poly) * X h i) k := by
  unfold seed
  calc
    _ = ∑ h ∈ range N,
        (((h : Poly) * rowStep N T (X h) i) * basisRows h k -
         ((h : Poly) * X h i) * T h k) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [rowStep_basis N T h k (Finset.mem_range.mp hh)]
      ring
    _ = _ := by
      change _ = (k : Poly) * rowStep N T (X k) i -
        ∑ h ∈ range N, ((h : Poly) * X h i) * T h k
      rw [Finset.sum_sub_distrib,
        sum_basis_right N (fun h => (h : Poly) * rowStep N T (X h) i) k hk]
private theorem moment_eq (f : ℕ → Poly) (k : ℕ) :
    RightBoundary.moment f k =
      (k : Poly) * (∑ h ∈ range (k+2), f h) - ∑ h ∈ range (k+2), (h : Poly) * f h := by
  simp only [RightBoundary.moment, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
theorem seed_eq_moment (N d i k : ℕ) (hi : i+(d+1) < N) (hk : k+2 ≤ N) :
    seed N (transfer matchingWeight)
        (advanceRows N (transfer matchingWeight) PolynomialRows.sym d) basisRows i k =
      matchingWeight k * RightBoundary.moment (PolynomialRows.L d i) k := by
  let T := transfer matchingWeight
  let X := advanceRows N T PolynomialRows.sym d
  change seed N T X basisRows i k = _
  have hn : rowStep N T (X k) i = PolynomialRows.L (d+1) k i :=
    advanceRows_rowPower N PolynomialRows.sym (d+1) k i hi
  have hx (h : ℕ) : X h i = PolynomialRows.L d i h :=
    (advanceRows_rowPower N PolynomialRows.sym d h i (by omega)).trans
      (PolynomialRows.L_symmetric d h i)
  have hs : PolynomialRows.L (d+1) i k =
      matchingWeight k * ∑ h ∈ range (k+2), PolynomialRows.L d i h := rfl
  rw [seed_basis N T X i k (by omega), hn, PolynomialRows.L_symmetric (d+1) k i, hs,
    rowStep_local matchingWeight N (fun h => (h : Poly) * X h i) k hk, moment_eq]
  simp_rw [hx]
  ring
theorem heightKernel_eq_boundary (N d i k : ℕ) (hik : i < k) (hN : k+d+2 ≤ N) :
    heightKernel N (transfer matchingWeight)
        (advanceRows N (transfer matchingWeight) PolynomialRows.sym d) basisRows i k =
      RightBoundary.boundary matchingWeight (PolynomialRows.L d) i k := by
  unfold RightBoundary.boundary
  rw [heightKernel_eq_antisym, seed_eq_moment N d i k (by omega) (by omega),
    seed_eq_moment N d k i (by omega) (by omega)]
end
end MO155531.RightKernel
end OMA155531Flat_0054

section OMA155531Flat_0055
namespace MO155531.ScaledRows
open Finset
open MO155531.TransferTwo MO155531.TransferBoundary
open MO155531.Symmetrizer MO155531.MatchingField
noncomputable section
def scale (N : ℕ) : Poly := ∏ z ∈ range N, matchingWeight z
def tail (i N : ℕ) : Poly := ∏ z ∈ Ico i N, matchingWeight z
theorem scale_mul_tail {i N : ℕ} (hi : i ≤ N) : scale i * tail i N = scale N :=
  Finset.prod_range_mul_prod_Ico matchingWeight hi
theorem scale_succ (i : ℕ) : scale (i + 1) = scale i * matchingWeight i :=
  Finset.prod_range_succ _ _
theorem embed_scale (i : ℕ) : ι (scale i) = denom w i := by
  induction i with
  | zero => simp [scale, denom]
  | succ i ih =>
    rw [scale_succ, map_mul, ih]
    rfl
theorem scale_ne_zero (i : ℕ) : scale i ≠ 0 := by
  intro hz
  have h := congrArg ι hz
  rw [embed_scale, map_zero] at h
  exact denom_ne_zero w w_ne i h
theorem weight_product_nonnegative (s : Finset ℕ) :
    NonnegCoeff (∏ z ∈ s, matchingWeight z) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_nonnegCoeff
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact mul_nonnegCoeff (matchingWeight_nonnegCoeff i) ih
def polyIter (x : ℕ → Poly) : ℕ → ℕ → Poly
  | 0 => x
  | t + 1 => fun b => matchingWeight b * ∑ a ∈ range (b + 2), polyIter x t a
theorem polyIter_nonnegative (x : ℕ → Poly) (hx : ∀ h, NonnegCoeff (x h)) (t : ℕ) :
    ∀ b, NonnegCoeff (polyIter x t b) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    intro b
    exact mul_nonnegCoeff (matchingWeight_nonnegCoeff b) (sum_nonnegCoeff _ _ (fun a _ => ih a))
theorem embed_basis (i b : ℕ) : ι (basisColumn i b) = delta i b := by
  by_cases hb : b = i <;> simp [basisColumn, delta, hb]
theorem basis_nonnegative (i b : ℕ) : NonnegCoeff (basisColumn i b) := by
  by_cases h : b = i
  · simpa [basisColumn, h] using one_nonnegCoeff
  · simpa [basisColumn, h] using zero_nonnegCoeff
theorem embed_polyIter_mul (x : ℕ → Poly) (y : Row F) (c : F)
    (hx : ∀ b, ι (x b) = c * y b) (t : ℕ) :
    ∀ b, ι (polyIter x t b) = c * rowIter w y t b := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    intro b
    change ι (matchingWeight b * ∑ a ∈ range (b + 2), polyIter x t a) =
      c * (w b * ∑ a ∈ range (b + 2), rowIter w y t a)
    rw [map_mul, map_sum]
    simp_rw [ih]
    rw [← Finset.mul_sum]
    change w b * (c * _) = c * (w b * _)
    ring
theorem embed_basis_iter (i t b : ℕ) :
    ι (polyIter (basisColumn i) t b) = rowIter w (delta i) t b := by
  simpa only [one_mul] using
    embed_polyIter_mul (basisColumn i) (delta i) 1
      (fun b => by rw [one_mul, embed_basis]) t b
def scaledS (N : ℕ) : Kernel
  | 0, b => scale N * basisColumn 0 b
  | i + 1, b => tail (i + 1) N * polyIter (basisColumn (i + 2)) (i + 1) b
theorem scaledS_nonnegative (N i b : ℕ) : NonnegCoeff (scaledS N i b) := by
  cases i with
  | zero =>
    exact mul_nonnegCoeff (weight_product_nonnegative (range N)) (basis_nonnegative 0 b)
  | succ i =>
    exact mul_nonnegCoeff (weight_product_nonnegative (Ico (i + 1) N))
      (polyIter_nonnegative _ (basis_nonnegative (i + 2)) (i + 1) b)
theorem embed_scaledS (N i : ℕ) (hi : i ≤ N) (b : ℕ) :
    ι (scaledS N i b) = ι (scale N) * sRow w i b := by
  cases i with
  | zero =>
    change ι (scale N * basisColumn 0 b) = ι (scale N) * delta 0 b
    rw [map_mul, embed_basis]
  | succ i =>
    change ι (tail (i + 1) N * polyIter (basisColumn (i + 2)) (i + 1) b) =
      ι (scale N) * (rowIter w (delta (i + 2)) (i + 1) b / denom w (i + 1))
    rw [map_mul, embed_basis_iter, ← scale_mul_tail hi, map_mul, embed_scale]
    field_simp [denom_ne_zero w w_ne (i + 1)] <;> ring
def advance (N t : ℕ) : Kernel := fun i b => polyIter (scaledS N i) t b
theorem advance_nonnegative (N t i b : ℕ) : NonnegCoeff (advance N t i b) :=
  polyIter_nonnegative _ (scaledS_nonnegative N i) t b
theorem advance_step (N t i b : ℕ) :
    matchingWeight b * (∑ a ∈ range (b + 2), advance N t i a) = advance N (t + 1) i b :=
  rfl
theorem embed_advance (N t i : ℕ) (hi : i ≤ N) (b : ℕ) :
    ι (advance N t i b) = ι (scale N) * rowIter w (sRow w i) t b :=
  embed_polyIter_mul _ _ _ (embed_scaledS N i hi) t b
theorem advance_symmetric (N t i b : ℕ) (hi : i ≤ N) (hb : b ≤ N) :
    advance N t i b = advance N t b i := by
  apply embedding_injective
  rw [embed_advance N t i hi b, embed_advance N t b hb i, matching_field_symmetry t i b]
end
end MO155531.ScaledRows
end OMA155531Flat_0055

section OMA155531Flat_0056
namespace MO155531.ActualLeftEntry
open Finset TransferTwo TransferBoundary PathTransfer WordPath RectangleWord DeleteColumns
open RectangleBalance LeftBoundary RectEntry
noncomputable section
abbrev entry (N t H k : ℕ) := iterColumn N (transfer matchingWeight) (basisColumn k) t H
theorem run_eq_colGap {d i k : ℕ} {r : ℕ → ℕ} (w : WordFit (d+i) (d+k) (i+1) r) :
    r i = colGap (d+k) d (toRows (d+i) r) := by
  cases d with
  | zero =>
    simpa only [Nat.zero_add, colGap, prior] using trailing_run w
  | succ a =>
    have hh := run_at_row (D := (a+1)+i) (r := a) (by omega) r
    rw [show (a+1)+i-(a+1)=i by omega] at hh
    exact hh
def pathMark {N t : ℕ} (i : ℕ) (p : Profile N t) : Poly :=
  (height (i+1) p (i+1) : Poly) - (height (i+1) p i : Poly) + Polynomial.C (endpoint i)
theorem pathMark_eq {N d i k : ℕ} {p : Profile N ((d+i)+1)}
    (hp : p ∈ closedProfiles N ((d+i)+1) (i+1) k) :
    pathMark i p = Polynomial.C (markedIncrement i
      (colGap (d+k) d (toRows (d+i) (runsOfProfile (i+1) p)))) := by
  have ad := (mem_closed.mp hp).1
  have he := (mem_closed.mp hp).2
  have bal : i+1+(d+k) = (d+i)+k+1 := by omega
  have hg := run_eq_colGap (runs_fit ad he bal)
  have hi : i ≤ d+i := by omega
  simp only [runsOfProfile, if_pos hi, MarkedHeight.gap] at hg
  have ha := ad i (by omega)
  let g := colGap (d+k) d (toRows (d+i) (runsOfProfile (i+1) p))
  have eqn : height (i+1) p (i+1) + 1 = height (i+1) p i + g := by
    change height (i+1) p (i+1) + 1 - height (i+1) p i = g at hg
    omega
  have ratEq : (height (i+1) p (i+1) : ℚ) + 1 = (height (i+1) p i : ℚ) + (g : ℚ) := by
    exact_mod_cast eqn
  have hm : (height (i+1) p (i+1) : ℚ) - (height (i+1) p i : ℚ) + endpoint i =
      markedIncrement i g := by
    unfold markedIncrement
    linarith only [ratEq]
  simpa only [pathMark, map_add, map_sub, map_natCast] using
    congrArg (fun x : ℚ => (Polynomial.C x : Poly)) hm
def markedPaths (N d i k : ℕ) : Poly :=
  ∑ p ∈ closedProfiles N ((d+i)+1) (i+1) k,
    pathMark i p * MarkedHeight.closingWeight (height (i+1) p) ((d+i)+1)
theorem markedPaths_rectangle (N d i k : ℕ) (hn : k+(d+i)+1 < N) :
    markedPaths N d i k = matchingWeight k * ScaledRows.scale (i+1) *
      MarkedRectangle.oriented d (d+i) (d+k) i := by
  let B := ScaledRows.scale (i+1)
  let v (p : Profile N ((d+i)+1)) := toRows (d+i) (runsOfProfile (i+1) p)
  let term (ν : Partition) : Poly := Polynomial.monomial (Normalization.excess d (d+i) ν)
    (DeletionWeight.shifted d (d+i) 0 ν * markedIncrement i (colGap (d+k) d ν))
  have bal : i+1+(d+k) = (d+i)+k+1 := by omega
  have hs : (d+i)+1-(i+1)=d := by omega
  have oneTerm (p : Profile N ((d+i)+1)) (hp : p ∈ closedProfiles N ((d+i)+1) (i+1) k) :
      pathMark i p * MarkedHeight.closingWeight (height (i+1) p) ((d+i)+1) =
        (matchingWeight k * B) * term (v p) := by
    have fit : Fit (d+i) (d+k) d (v p) := by
      simpa only [hs, v] using toRows_fit (runs_fit (mem_closed.mp hp).1 (mem_closed.mp hp).2 bal)
    have hrow : (fun j => (i+1) + v p j + j - (d+i)) = Normalization.heights d (v p) := by
      funext j
      unfold Normalization.heights
      omega
    rw [pathMark_eq hp, profile_rows_weight hp bal hn]
    change Polynomial.C (markedIncrement i (colGap (d+k) d (v p))) *
      (matchingWeight k * Normalization.product (d+i) (fun j => (i+1) + v p j + j - (d+i))) = _
    rw [hrow, Normalization.matching_rectangle d (d+i) (v p) (fun j _ => fit.stair j),
      Normalization.baseline d i]
    let M := markedIncrement i (colGap (d+k) d (v p))
    let A := Normalization.excess d (d+i) (v p)
    let W := DeletionWeight.shifted d (d+i) 0 (v p)
    change Polynomial.C M * (matchingWeight k * (B * Polynomial.monomial A W)) =
      (matchingWeight k * B) * Polynomial.monomial A (W*M)
    rw [mul_comm W M, ← Polynomial.C_mul_monomial]
    ring
  unfold markedPaths
  calc
    _ = ∑ p ∈ closedProfiles N ((d+i)+1) (i+1) k, (matchingWeight k * B) * term (v p) :=
      Finset.sum_congr rfl oneTerm
    _ = _ := by
      rw [← Finset.mul_sum]
      have h := sum_rows (d+i) (d+k) (i+1) k N bal hn term
      rw [hs] at h
      exact congrArg (fun z : Poly => (matchingWeight k * B)*z) h
def moment (N l r H k : ℕ) : Poly :=
  ∑ h ∈ range N, (h : Poly) * entry N l H h * entry N r h k
theorem moment_closed (N l r H k : ℕ) (hH : H < N) :
    moment N l r H k = ∑ p ∈ closedProfiles N (l+r) H k,
      (height H p l : Poly) * MarkedHeight.closingWeight (height H p) (l+r) :=
  (markedMatchingProfiles N l r H k hH).symm
def corrected (N d i k : ℕ) : Poly :=
  moment N (i+1) d (i+1) k - moment N i (d+1) (i+1) k +
    Polynomial.C (endpoint i) * entry N ((d+i)+1) (i+1) k
theorem corrected_paths (N d i k : ℕ) (hH : i+1 < N) :
    corrected N d i k = markedPaths N d i k := by
  unfold corrected markedPaths
  rw [moment_closed N (i+1) d (i+1) k hH, moment_closed N i (d+1) (i+1) k hH,
    show i+1+d=(d+i)+1 by omega, show i+(d+1)=(d+i)+1 by omega,
    show entry N ((d+i)+1) (i+1) k =
      ∑ p ∈ closedProfiles N ((d+i)+1) (i+1) k,
        MarkedHeight.closingWeight (height (i+1) p) ((d+i)+1) from
      entry_eq_closed_sum N ((d+i)+1) (i+1) k]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold pathMark
  ring
def leftMoment (N l r i k : ℕ) : Poly :=
  ∑ h ∈ range N, (h : Poly) * PolynomialRows.L l i h * entry N r h k
def actual (N d i k : ℕ) : Poly :=
  leftMoment N 1 d i k - leftMoment N 0 (d+1) i k
theorem actual_sum (N d i k : ℕ) :
    actual N d i k = ∑ h ∈ range N, (h : Poly) *
      (PolynomialRows.L 1 i h * entry N d h k - PolynomialRows.L 0 i h * entry N (d+1) h k) := by
  unfold actual leftMoment
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  ring
theorem entry_support (N k r h : ℕ) (hout : k+r < h) : entry N r h k = 0 := by
  induction r generalizing h with
  | zero => simp [entry, iterColumn, basisColumn, show h ≠ k by omega]
  | succ r ih =>
    change (∑ a ∈ range N, transfer matchingWeight h a * entry N r a k) = 0
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : k+r < a
    · rw [ih a ha, mul_zero]
    · simp [transfer, show ¬ h ≤ a+1 by omega]
theorem positive_prefix (N i : ℕ) (hi : 0 < i) (hstart : i+1 < N)
    (l h : ℕ) (hn : h+(i+l) < N) :
    ScaledRows.scale i * PolynomialRows.L l i h = entry N (i+l) (i+1) h := by
  induction l generalizing h with
  | zero =>
    apply MatchingField.embedding_injective
    rw [map_mul, ScaledRows.embed_scale, PolynomialRows.embed_L,
      LastStep.map_entry_eq_rowIter MatchingField.ι matchingWeight N (i+1) hstart (i+0) h hn]
    cases i with
    | zero => omega
    | succ j =>
      change Symmetrizer.denom MatchingField.w (j+1) *
        (Symmetrizer.rowIter MatchingField.w (Symmetrizer.delta (j+2)) (j+1) h /
          Symmetrizer.denom MatchingField.w (j+1)) =
        Symmetrizer.rowIter MatchingField.w (Symmetrizer.delta (j+2)) (j+1) h
      field_simp [Symmetrizer.denom_ne_zero MatchingField.w MatchingField.w_ne (j+1)] <;> ring
  | succ l ih =>
    have last : entry N (i+(l+1)) (i+1) h =
        matchingWeight h * ∑ a ∈ range (h+2), entry N (i+l) (i+1) a :=
      LastStep.last_step matchingWeight N (i+l) (i+1) h hstart (by omega)
    rw [last]
    change ScaledRows.scale i * (matchingWeight h * ∑ a ∈ range (h+2), PolynomialRows.L l i a) = _
    calc
      _ = matchingWeight h * ∑ a ∈ range (h+2), ScaledRows.scale i * PolynomialRows.L l i a := by
        rw [← Finset.mul_sum]
        ring
      _ = _ := by
        apply congrArg (fun z : Poly => matchingWeight h*z)
        apply Finset.sum_congr rfl
        intro a ha
        exact ih a (by have := Finset.mem_range.mp ha; omega)
theorem scaled_leftMoment (N l r i k : ℕ) (hi : 0 < i) (hstart : i+1 < N)
    (hn : k+r+(i+l) < N) :
    ScaledRows.scale i * leftMoment N l r i k = moment N (i+l) r (i+1) k := by
  unfold leftMoment moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : h ≤ k+r
  · have hp := positive_prefix N i hi hstart l h (by omega)
    rw [← hp]
    ring
  · simp [entry_support N k r h (by omega)]
private theorem zero_prefix_one (N h : ℕ) (hh : h<N) :
    PolynomialRows.L 1 0 h = entry N 1 1 h := by
  change matchingWeight h * (∑ a ∈ range (h+2), if a=0 then (1 : Poly) else 0) =
    applyColumn N (transfer matchingWeight) (basisColumn h) 1
  rw [LastStep.apply_basis N (transfer matchingWeight) 1 h hh]
  simp [transfer, Finset.sum_ite_eq']
private theorem zero_left_zero (N r k : ℕ) : leftMoment N 0 r 0 k = 0 := by
  unfold leftMoment
  apply Finset.sum_eq_zero
  intro h _
  by_cases e : h=0
  · simp [e]
  · simp [PolynomialRows.L, PolynomialRows.rowPower, PolynomialRows.sym, e]
private theorem zero_left_one (N d k : ℕ) : leftMoment N 1 d 0 k = moment N 1 d 1 k := by
  unfold leftMoment moment
  apply Finset.sum_congr rfl
  intro h hh
  rw [zero_prefix_one N h (Finset.mem_range.mp hh)]
private theorem artificial_before (N d k : ℕ) (hn : 1<N) :
    moment N 0 (d+1) 1 k = entry N (d+1) 1 k := by
  unfold moment
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hn)]
  · simp [entry, iterColumn, basisColumn]
  · intro h _ hh
    simp [entry, iterColumn, basisColumn, Ne.symm hh]
theorem scaled_actual (N d i k : ℕ) (hn : k+d+i+2 < N) :
    ScaledRows.scale i * actual N d i k = corrected N d i k := by
  by_cases hi : i=0
  · subst i
    simp only [actual, corrected, Nat.zero_add, Nat.add_zero, zero_left_zero,
      zero_left_one, artificial_before N d k (by omega), sub_zero]
    simp [ScaledRows.scale, endpoint]
  · unfold actual corrected
    rw [mul_sub, scaled_leftMoment N 1 d i k (by omega) (by omega) (by omega),
      scaled_leftMoment N 0 (d+1) i k (by omega) (by omega) (by omega)]
    simp [endpoint, hi]
theorem actual_oriented (N d i k : ℕ) (hn : k+d+i+2 < N) :
    actual N d i k = matchingWeight i * matchingWeight k *
      MarkedRectangle.oriented d (d+i) (d+k) i := by
  apply mul_left_cancel₀ (ScaledRows.scale_ne_zero i)
  rw [scaled_actual N d i k hn, corrected_paths N d i k (by omega),
    markedPaths_rectangle N d i k (by omega), ScaledRows.scale_succ]
  ring
theorem actual_antisym_nonnegative (N d i k : ℕ) (hik : i < k) (hn : k+d+i+2 < N) :
    NonnegCoeff (actual N d i k - actual N d k i) := by
  rw [actual_oriented N d i k hn, actual_oriented N d k i (by omega),
    mul_comm (matchingWeight k) (matchingWeight i), ← mul_sub]
  exact mul_nonnegCoeff
    (mul_nonnegCoeff (matchingWeight_nonnegCoeff i) (matchingWeight_nonnegCoeff k))
    (MarkedRectangle.left_rectangle_nonnegative d i k hik)
end
end MO155531.ActualLeftEntry
end OMA155531Flat_0056

section OMA155531Flat_0057
namespace MO155531.LeftKernel
open Finset TransferTwo TransferBoundary Curvature PolynomialRows ActualLeftEntry
noncomputable section
theorem rowStep_local (N b : ℕ) (x : ℕ → Poly) (hb : b+2 ≤ N) :
    rowStep N (transfer matchingWeight) x b = matchingWeight b * ∑ a ∈ range (b+2), x a := by
  unfold rowStep
  calc
    _ = ∑ a ∈ range (b+2), x a * (transfer matchingWeight) a b := by
      symm
      apply Finset.sum_subset (Finset.range_mono hb)
      intro a _ ha
      have hn : ¬ a ≤ b+1 := fun h => ha (mem_range.mpr (by omega))
      simp [transfer,hn]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have hh := mem_range.mp ha
      simp only [transfer,if_pos (show a ≤ b+1 by omega),mul_comm]
theorem rowStep_sym_local (N i h : ℕ) (hh : h+2 ≤ N) :
    rowStep N (transfer matchingWeight) (sym i) h = L 1 i h := rowStep_local N h (sym i) hh
theorem basis_entry (N d h k : ℕ) (hh : h < N) (hk : k < N) :
    advanceRows N (transfer matchingWeight) basisRows d h k = entry N d h k := by
  calc
    _ = applyColumn N (advanceRows N (transfer matchingWeight) basisRows d) (basisColumn k) h :=
      (LastStep.apply_basis N _ h k hk).symm
    _ = applyColumn N basisRows (iterColumn N (transfer matchingWeight) (basisColumn k) d) h :=
      congrFun (advanceRows_eval N (transfer matchingWeight) basisRows d (basisColumn k)) h
    _ = _ := basisRows_eval N _ (mem_range.mpr hh)
theorem seed_eq_actual (N d i k : ℕ) (hi : i+2 ≤ N) (hk : k < N) :
    seed N (transfer matchingWeight) sym (advanceRows N (transfer matchingWeight) basisRows d) i k = actual N d i k := by
  rw [actual_sum]
  unfold seed
  apply Finset.sum_congr rfl
  intro h hh
  have hN := mem_range.mp hh
  have hs : sym h i = L 0 i h := L_symmetric 0 h i
  have he : rowStep N (transfer matchingWeight) (advanceRows N (transfer matchingWeight) basisRows d h) k = entry N (d+1) h k :=
    basis_entry N (d+1) h k hN hk
  rw [rowStep_sym_local N h i hi,L_symmetric 1 h i,basis_entry N d h k hN hk,hs,he]
def signedStep (A : Kernel) (a b : ℕ) : Poly := ((b : Poly) - (a : Poly)) * A a b
private theorem insert_algebra (N : ℕ) (A : Kernel) (x y : ℕ → Poly) :
    (∑ h ∈ range N, (h : Poly) * (rowStep N A x h * y h - x h * applyColumn N A y h)) =
      dot N x (applyColumn N (signedStep A) y) := by
  have post : (∑ h ∈ range N, (h : Poly) * (rowStep N A x h * y h)) =
      ∑ a ∈ range N, ∑ h ∈ range N, x a * ((h : Poly) * A a h * y h) := by
    calc
      _ = ∑ h ∈ range N, ∑ a ∈ range N, x a * ((h : Poly) * A a h * y h) := by
        apply Finset.sum_congr rfl
        intro h _
        simp only [rowStep,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := Finset.sum_comm
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [post,← Finset.sum_sub_distrib]
  unfold dot
  apply Finset.sum_congr rfl
  intro a _
  simp only [applyColumn,signedStep,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  ring
theorem actual_eq_inserted (N d i k : ℕ) (hk : k+d+2 ≤ N) :
    actual N d i k = applyColumn N sym (applyColumn N (signedStep (transfer matchingWeight))
      (iterColumn N (transfer matchingWeight) (basisColumn k) d)) i := by
  rw [actual_sum]
  calc
    _ = ∑ h ∈ range N, (h : Poly) * (rowStep N (transfer matchingWeight) (sym i) h * entry N d h k -
        sym i h * applyColumn N (transfer matchingWeight) (iterColumn N (transfer matchingWeight) (basisColumn k) d) h) := by
      apply Finset.sum_congr rfl
      intro h _
      change (h : Poly) * (L 1 i h * entry N d h k - sym i h * entry N (d+1) h k) =
        (h : Poly) * (rowStep N (transfer matchingWeight) (sym i) h * entry N d h k - sym i h * entry N (d+1) h k)
      by_cases hc : h ≤ k+d
      · rw [rowStep_sym_local N i h (by omega)]
      · rw [entry_support N k d h (by omega),mul_zero,mul_zero]
    _ = _ := insert_algebra N (transfer matchingWeight) (sym i) (iterColumn N (transfer matchingWeight) (basisColumn k) d)
theorem seed_eq_inserted (N d i k : ℕ) (hi : i+2 ≤ N) (hk : k+d+2 ≤ N) :
    seed N (transfer matchingWeight) sym (advanceRows N (transfer matchingWeight) basisRows d) i k =
      applyColumn N sym (applyColumn N (signedStep (transfer matchingWeight)) (iterColumn N (transfer matchingWeight) (basisColumn k) d)) i := by
  rw [seed_eq_actual N d i k hi (by omega),actual_eq_inserted N d i k hk]
private theorem local_entry_cutoff {N M h k t : ℕ} (hNM : N ≤ M) (hh : h < N)
    (hk : k+t < N) : entry N t h k = entry M t h k := by
  apply MatchingField.embedding_injective
  rw [LastStep.map_entry_eq_rowIter MatchingField.ι matchingWeight N h hh t k hk,
    LastStep.map_entry_eq_rowIter MatchingField.ι matchingWeight M h (by omega) t k (by omega)]
theorem actual_cutoff {N M : ℕ} (hNM : N ≤ M) (d i k : ℕ) (hk : k+d+2 ≤ N) :
    actual N d i k = actual M d i k := by
  rw [actual_sum,actual_sum]
  calc
    _ = ∑ h ∈ range N, (h : Poly) *
        (L 1 i h * entry M d h k - L 0 i h * entry M (d+1) h k) := by
      apply Finset.sum_congr rfl
      intro h hh
      have hN := mem_range.mp hh
      rw [local_entry_cutoff (k := k) (t := d) hNM hN (by omega),
        local_entry_cutoff (k := k) (t := d+1) hNM hN (by omega)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hNM)
      intro h _ hh
      have hN : N ≤ h := by
        by_contra! hn
        exact hh (mem_range.mpr hn)
      rw [entry_support M k d h (by omega),entry_support M k (d+1) h (by omega)]
      ring
theorem actual_oriented_local (N d i k : ℕ) (hk : k+d+2 ≤ N) :
    actual N d i k = matchingWeight i * matchingWeight k *
      MarkedRectangle.oriented d (d+i) (d+k) i := by
  let M := N+k+d+i+3
  rw [actual_cutoff (M := M) (by dsimp [M]; omega) d i k hk]
  exact actual_oriented M d i k (by dsimp [M]; omega)
theorem heightKernel_nonnegative (N d i k : ℕ) (hik : i < k) (hk : k+d+2 ≤ N) :
    NonnegCoeff (heightKernel N (transfer matchingWeight) sym (advanceRows N (transfer matchingWeight) basisRows d) i k) := by
  rw [heightKernel_eq_antisym,seed_eq_actual N d i k (by omega) (by omega),
    seed_eq_actual N d k i (by omega) (by omega)]
  let M := N+k+d+i+3
  have hNM : N ≤ M := by dsimp [M]; omega
  rw [actual_cutoff hNM d i k hk,actual_cutoff hNM d k i (by omega)]
  exact actual_antisym_nonnegative M d i k hik (by dsimp [M]; omega)
end
end MO155531.LeftKernel
end OMA155531Flat_0057

section OMA155531Flat_0058
namespace MO155531.ProfileMonotonicity
open MO155531.TransferTwo MO155531.ActualConjugation MO155531.Assembly
noncomputable section
theorem right_half (n j : ℕ) (hj : j + 2 ≤ n) (hr : n-j-2 ≤ j) :
    NonnegCoeff (gapChange n j) := by
  let r := n-j-2
  let d := j-r
  have hn : n = j+r+2 := by dsimp [r]; omega
  have hd : j = r+d := by dsimp [d,r]; omega
  apply from_right n j r d hn hd
  intro i k hik hN
  exact RightKernel.heightKernel_eq_boundary (n+1) d i k hik hN
theorem nonnegative (n j : ℕ) (hj : j + 2 ≤ n) :
    NonnegCoeff (gapChange n j) := by
  by_cases hr : n-j-2 ≤ j
  · exact right_half n j hj hr
  · let r := n-j-2
    let d := r-j
    have hn : n = j+r+2 := by dsimp [r]; omega
    have hd : r = j+d := by dsimp [d,r]; omega
    rw [gapChange_eq_curvature n j hj, ← factor_left n j r d hn hd]
    apply LocalPositive.contract_local _ _ (by omega)
    intro i k hik hk ht
    exact LeftKernel.heightKernel_nonnegative (n+1) d i k hik (by omega)
end
end MO155531.ProfileMonotonicity
end OMA155531Flat_0058

section OMA155531Flat_0059
namespace OMA.S_mo_155531
namespace Marked
open scoped BigOperators Classical
open MO155531ScanDP
noncomputable section
abbrev Gap (n : ℕ) := Fin (2*n+1)
private def movePure {α β : Type*} (e : α ≃ β) : PureMatch α ≃ PureMatch β where
  toFun f := ⟨fun y => e (f.1 (e.symm y)), by
    constructor
    · intro y; simp only [Equiv.symm_apply_apply]
      exact (congrArg e (f.2.1 _)).trans (e.apply_symm_apply _)
    · intro y h
      exact f.2.2 (e.symm y) (e.injective (h.trans (e.apply_symm_apply y).symm))⟩
  invFun f := ⟨fun x => e.symm (f.1 (e x)), by
    constructor
    · intro x; simp only [Equiv.apply_symm_apply]
      exact (congrArg e.symm (f.2.1 _)).trans (e.symm_apply_apply _)
    · intro x h
      exact f.2.2 (e x) (e.symm.injective (h.trans (e.symm_apply_apply x).symm))⟩
  left_inv f := Subtype.ext (funext (fun x => by simp))
  right_inv f := Subtype.ext (funext (fun y => by simp))
private def childCast (n : ℕ) : Fin (2*n+1+1) ≃o Fin (2*(n+1)) :=
  Fin.castOrderIso (by omega)
def lastVertex (n : ℕ) : Fin (2*(n+1)) :=
  childCast n (Fin.last (2*n+1))
def gapVertex {n : ℕ} (g : Gap n) : Fin (2*(n+1)) :=
  childCast n g.castSucc
def oldVertex {n : ℕ} (g : Gap n) (i : Fin (2*n)) : Fin (2*(n+1)) :=
  gapVertex (g.succAbove i)
theorem gapVertex_lt_last {n : ℕ} (g : Gap n) : gapVertex g < lastVertex n :=
  (childCast n).lt_iff_lt.mpr (Fin.castSucc_lt_last g)
theorem oldVertex_lt_last {n : ℕ} (g : Gap n) (i : Fin (2*n)) :
    oldVertex g i < lastVertex n := gapVertex_lt_last _
theorem oldVertex_ne_gap {n : ℕ} (g : Gap n) (i : Fin (2*n)) :
    oldVertex g i ≠ gapVertex g := by
  intro h
  exact Fin.succAbove_ne g i (Fin.castSucc_inj.mp ((childCast n).injective h))
theorem oldVertex_lt_gap {n : ℕ} (g : Gap n) (i : Fin (2*n)) :
    oldVertex g i < gapVertex g ↔ i.val < g.val := by
  unfold oldVertex gapVertex
  rw [(childCast n).lt_iff_lt, Fin.castSucc_lt_castSucc_iff,
    Fin.succAbove_lt_iff_castSucc_lt]
  rfl
theorem oldVertex_lt_oldVertex {n : ℕ} (g : Gap n) (i j : Fin (2*n)) :
    oldVertex g i < oldVertex g j ↔ i < j := by
  unfold oldVertex gapVertex
  rw [(childCast n).lt_iff_lt, Fin.castSucc_lt_castSucc_iff]
  exact (Fin.succAboveOrderEmb g).lt_iff_lt
private theorem oldVertex_inj {n : ℕ} (g : Gap n) : Function.Injective (oldVertex g) := by
  intro i j h
  exact Fin.succAbove_right_injective
    (Fin.castSucc_inj.mp ((childCast n).injective h))
private def oldEquiv {n : ℕ} (g : Gap n) :
    Fin (2*n) ≃ Complement (lastVertex n) (gapVertex g) :=
  Equiv.ofBijective
    (fun i => ⟨oldVertex g i, ne_of_lt (oldVertex_lt_last g i), oldVertex_ne_gap g i⟩)
    (by
      constructor
      · intro i j h
        exact oldVertex_inj g (congrArg Subtype.val h)
      · intro x
        let y := (childCast n).symm x.1
        have hy : y ≠ Fin.last (2*n+1) := by
          intro h
          apply x.2.1
          exact ((childCast n).apply_symm_apply x.1).symm.trans (congrArg (childCast n) h)
        let z := y.castPred hy
        have hz : z.castSucc = y := Fin.castSucc_castPred y hy
        have hzg : z ≠ g := by
          intro h
          apply x.2.2
          have hb : g.castSucc = y := (congrArg Fin.castSucc h).symm.trans hz
          exact ((childCast n).apply_symm_apply x.1).symm.trans
            (congrArg (childCast n) hb.symm)
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hzg
        refine ⟨i, Subtype.ext ?_⟩
        change childCast n (g.succAbove i).castSucc = x.1
        rw [hi, hz, OrderIso.apply_symm_apply])
private def gapOf {n : ℕ} (N : Matching (n+1)) : Gap n :=
  let y := (childCast n).symm (N.1 (lastVertex n))
  y.castPred (fun h => (N.2 (lastVertex n)).2
     (((childCast n).apply_symm_apply (N.1 (lastVertex n))).symm.trans
       (congrArg (childCast n) h)))
private theorem gapOf_iff {n : ℕ} (N : Matching (n+1)) (g : Gap n) :
    gapOf N = g ↔ N.1 (lastVertex n) = gapVertex g := by
  have h : gapVertex (gapOf N) = N.1 (lastVertex n) := by
    unfold gapVertex gapOf
    dsimp only
    rw [Fin.castSucc_castPred, OrderIso.apply_symm_apply]
  constructor
  · intro hh
    rwa [hh, eq_comm] at h
  · intro hh
    exact Fin.castSucc_inj.mp ((childCast n).injective (h.trans hh))
private def pairFiber {n : ℕ} (g : Gap n) :
    {N : Matching (n+1) // gapOf N = g} ≃
      {f : PureMatch (Fin (2*(n+1))) // f.1 (lastVertex n) = gapVertex g} :=
  Equiv.subtypeEquiv permEquiv_pure (fun N => gapOf_iff N g)
private def atGap {n : ℕ} (g : Gap n) :
    Matching n ≃ {N : Matching (n+1) // gapOf N = g} :=
  permEquiv_pure.trans ((movePure (oldEquiv g)).trans
    ((deletePairEquiv (lastVertex n) (gapVertex g) (ne_of_gt (gapVertex_lt_last g))).symm.trans
      (pairFiber g).symm))
def insertEquiv (n : ℕ) : (Σ _ : Gap n, Matching n) ≃ Matching (n+1) :=
  (Equiv.sigmaCongrRight atGap).trans (Equiv.sigmaFiberEquiv gapOf)
def insertAt {n : ℕ} (g : Gap n) (M : Matching n) : Matching (n+1) :=
  insertEquiv n ⟨g,M⟩
theorem insertAt_last {n : ℕ} (g : Gap n) (M : Matching n) :
    (insertAt g M).1 (lastVertex n) = gapVertex g :=
  (gapOf_iff _ _).mp (atGap g M).2
theorem insertAt_gap {n : ℕ} (g : Gap n) (M : Matching n) :
    (insertAt g M).1 (gapVertex g) = lastVertex n := by
  have h := (insertAt g M).2 (lastVertex n)
  rw [insertAt_last] at h
  exact h.1
theorem insertAt_old {n : ℕ} (g : Gap n) (M : Matching n) (i : Fin (2*n)) :
    (insertAt g M).1 (oldVertex g i) = oldVertex g (M.1 i) := by
  let e := oldEquiv g
  let f := movePure e (permEquiv_pure M)
  change extendFun (lastVertex n) (gapVertex g) f (e i).1 = (e (M.1 i)).1
  rw [extendFun_comp]
  change (e (M.1 (e.symm (e i)))).1 = (e (M.1 i)).1
  rw [Equiv.symm_apply_apply]
end
end Marked
end OMA.S_mo_155531
namespace OMA.S_mo_155531.Marked
open scoped BigOperators Classical
noncomputable section
theorem sum_vertices {n : ℕ} (g : Gap n) {R : Type*} [AddCommMonoid R]
    (f : Fin (2*(n+1)) → R) :
    ∑ i, f i = f (gapVertex g) + (∑ i : Fin (2*n), f (oldVertex g i)) + f (lastVertex n) := by
  calc
    _ = ∑ i : Fin (2*n+1+1), f (childCast n i) :=
      (Fintype.sum_equiv (childCast n).toEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      rw [Fin.sum_univ_succAbove (fun i : Gap n => f (childCast n i.castSucc)) g]
      rfl
def increment {n : ℕ} (M : Matching n) (g : Gap n) : ℕ := closedBefore M g.val
private theorem closedBefore_sum {n : ℕ} (M : Matching n) (p : ℕ) :
    closedBefore M p = ∑ i : Fin (2*n), if i.val < p ∧ M.1 i < i then 1 else 0 := by
  exact Finset.card_filter _ _
private theorem closedBefore_insert {n : ℕ} (M : Matching n) (g : Gap n)
    (p : Fin (2*(n+1))) (hp : p ≤ lastVertex n) :
    closedBefore (insertAt g M) p.val =
      ∑ i : Fin (2*n), if (oldVertex g i).val < p.val ∧ M.1 i < i then 1 else 0 := by
  rw [closedBefore_sum, sum_vertices g]
  have hL : ¬(lastVertex n).val < p.val := not_lt.mpr hp
  have hg : ¬ lastVertex n < gapVertex g := not_lt.mpr (gapVertex_lt_last g).le
  simp only [hL, false_and, if_false, insertAt_gap, hg, and_false, zero_add, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [insertAt_old, oldVertex_lt_oldVertex]
theorem closedBefore_insert_old {n : ℕ} (M : Matching n) (g : Gap n) (i : Fin (2*n)) :
    closedBefore (insertAt g M) (oldVertex g i).val = closedBefore M i.val := by
  rw [closedBefore_insert M g _ (oldVertex_lt_last g i).le, closedBefore_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (if oldVertex g j < oldVertex g i ∧ M.1 j < j then 1 else 0) =
    (if j < i ∧ M.1 j < j then 1 else 0)
  simp only [oldVertex_lt_oldVertex]
theorem closedBefore_insert_gap {n : ℕ} (M : Matching n) (g : Gap n) :
    closedBefore (insertAt g M) (gapVertex g).val = increment M g := by
  rw [closedBefore_insert M g _ (gapVertex_lt_last g).le, increment, closedBefore_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (if oldVertex g j < gapVertex g ∧ M.1 j < j then 1 else 0) =
    (if j.val < g.val ∧ M.1 j < j then 1 else 0)
  simp only [oldVertex_lt_gap]
theorem al_insertAt {n : ℕ} (M : Matching n) (g : Gap n) :
    al (insertAt g M) = al M + increment M g := by
  rw [al_scan_identity (insertAt g M), sum_vertices g, insertAt_last, insertAt_gap]
  simp only [gapVertex_lt_last, if_true, not_lt.mpr (gapVertex_lt_last g).le, if_false, add_zero,
    closedBefore_insert_gap]
  rw [add_comm, al_scan_identity M]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [insertAt_old, oldVertex_lt_oldVertex, closedBefore_insert_old]
end
end OMA.S_mo_155531.Marked
namespace OMA.S_mo_155531.Marked
open scoped BigOperators Classical
noncomputable section
def closerSet {n : ℕ} (M : Matching n) : Finset (Fin (2*n)) :=
  Finset.univ.filter fun i => M.1 i < i
def openerSet {n : ℕ} (M : Matching n) : Finset (Fin (2*n)) :=
  Finset.univ.filter fun i => i < M.1 i
theorem opener_of_not_closer {n : ℕ} (M : Matching n) (i : Fin (2*n)) :
    ¬ M.1 i < i ↔ i < M.1 i := by
  rw [not_lt]
  exact ⟨fun h => lt_of_le_of_ne h (Ne.symm (M.2 i).2), le_of_lt⟩
theorem closer_card {n : ℕ} (M : Matching n) : (closerSet M).card = n := by
  have hmaps : (openerSet M).map M.1.toEmbedding = closerSet M := by
    ext i
    simp only [Finset.mem_map, closerSet, openerSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [(M.2 x).1]
    · intro h
      exact ⟨M.1 i, by simpa only [(M.2 i).1], (M.2 i).1⟩
  have heq : (openerSet M).card = (closerSet M).card := by rw [← hmaps, Finset.card_map]
  have hadd := Finset.card_filter_add_card_filter_not
     (s := (Finset.univ : Finset (Fin (2*n)))) (p := fun i => M.1 i < i)
  simp only [opener_of_not_closer, Finset.card_univ, Fintype.card_fin] at hadd
  change (closerSet M).card + (openerSet M).card = 2*n at hadd
  omega
theorem opener_card {n : ℕ} (M : Matching n) : (openerSet M).card = n := by
  have h := Finset.card_filter_add_card_filter_not
     (s := (Finset.univ : Finset (Fin (2*n)))) (p := fun i => M.1 i < i)
  simp only [opener_of_not_closer, Finset.card_univ, Fintype.card_fin] at h
  change (closerSet M).card + (openerSet M).card = 2*n at h
  rw [closer_card] at h
  omega
theorem closedBefore_filter {n : ℕ} (M : Matching n) (p : ℕ) :
    closedBefore M p = ((closerSet M).filter fun c => c.val < p).card := by
  simp only [closedBefore, closerSet, Finset.filter_filter, and_comm]
theorem closedBefore_le {n : ℕ} (M : Matching n) (p : ℕ) : closedBefore M p ≤ n := by
  rw [closedBefore_filter]
  exact (Finset.card_filter_le _ _).trans (closer_card M).le
theorem closedBefore_last {n : ℕ} (M : Matching n) : closedBefore M (2*n) = n := by
  rw [closedBefore_filter]
  convert closer_card M using 2
  exact Finset.filter_true_of_mem (fun c _ => c.isLt)
theorem closedBefore_lt_of_opener {n : ℕ} (M : Matching n) (i : Fin (2*n))
    (hi : i < M.1 i) : closedBefore M i.val < n := by
  rw [closedBefore_filter]
  apply lt_of_lt_of_eq _ (closer_card M)
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have hc : M.1 i ∈ closerSet M := by simp [closerSet, (M.2 i).1, hi]
  rw [← h] at hc
  exact (not_lt_of_ge hi.le) (Finset.mem_filter.mp hc).2
def closerIndex {n : ℕ} (M : Matching n) : Fin n ≃o ↥(closerSet M) :=
  (closerSet M).orderIsoOfFin (closer_card M)
theorem closer_rank {n : ℕ} (M : Matching n) (i : Fin n) :
    closedBefore M (closerIndex M i).val.val = i.val := by
  rw [closedBefore_filter, ← Fintype.card_coe]
  let e := closerIndex M
  have he : {j : Fin n // j < i} ≃
      ↥((closerSet M).filter (fun c => c.val < (e i).val.val)) :=
    (Equiv.subtypeEquiv (q := fun c : ↥(closerSet M) => c.val.val < (e i).val.val) e.toEquiv (fun j => by
      change j < i ↔ e j < e i
      exact e.lt_iff_lt.symm)).trans
      { toFun := fun j => ⟨j.val.val, Finset.mem_filter.mpr ⟨j.val.prop, j.prop⟩⟩
        invFun := fun j => ⟨⟨j.val, (Finset.mem_filter.mp j.prop).1⟩,
          (Finset.mem_filter.mp j.prop).2⟩
        left_inv := fun j => Subtype.ext rfl
        right_inv := fun j => Subtype.ext rfl }
  rw [← Fintype.card_congr he]
  have h : {j : Fin n // j < i} ≃ ↥(Finset.Iio i) :=
    { toFun := fun j => ⟨j.val, Finset.mem_Iio.mpr j.prop⟩
      invFun := fun j => ⟨j.val, Finset.mem_Iio.mp j.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr h, Fintype.card_coe, Fin.card_Iio]
def openerCount {n : ℕ} (M : Matching n) (j : ℕ) : ℕ :=
  ((openerSet M).filter fun i => closedBefore M i.val = j).card
def gapCount {n : ℕ} (M : Matching n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Gap n => increment M g = j).card
theorem openerCount_sum {n : ℕ} (M : Matching n) (j : ℕ) :
    openerCount M j = ∑ i ∈ openerSet M, if closedBefore M i.val = j then 1 else 0 := by
  exact Finset.card_filter _ _
theorem gapCount_eq {n : ℕ} (M : Matching n) (j : ℕ) :
    gapCount M j = (if j ≤ n then 1 else 0) + openerCount M j := by
  rw [gapCount, Finset.card_filter, Fin.sum_univ_castSucc, openerCount_sum]
  change (∑ i : Fin (2*n), if closedBefore M i.val = j then 1 else 0) +
    (if closedBefore M (2*n) = j then 1 else 0) = _
  rw [closedBefore_last]
  have hs := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (2*n))))
    (p := fun i => M.1 i < i) (f := fun i => if closedBefore M i.val = j then 1 else 0)
  simp only [opener_of_not_closer] at hs
  change (∑ i ∈ closerSet M, if closedBefore M i.val = j then 1 else 0) +
    (∑ i ∈ openerSet M, if closedBefore M i.val = j then 1 else 0) = _ at hs
  rw [← hs]
  have hclose : (∑ i ∈ closerSet M, if closedBefore M i.val = j then 1 else 0) =
      if j < n then 1 else 0 := by
    rw [← Finset.sum_coe_sort]
    calc
      _ = ∑ i : Fin n, if i.val = j then 1 else 0 :=
        (Fintype.sum_equiv (closerIndex M).toEquiv _ _ (fun i => by
          change (if i.val = j then 1 else 0) = (if closedBefore M (closerIndex M i).val.val = j then 1 else 0)
          simp only [closer_rank])).symm
      _ = _ := by
        by_cases hj : j < n
        · have h (i : Fin n) : i.val = j ↔ i = (⟨j,hj⟩ : Fin n) :=
            ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
          simp only [h, hj, if_true, Finset.sum_ite_eq', Finset.mem_univ]
        · have h (i : Fin n) : i.val ≠ j := fun he => hj (he ▸ i.isLt)
          simp [h, hj]
  rw [hclose]
  by_cases h : j < n
  · have hne : n ≠ j := by omega
    simp [h, hne, h.le]
  · by_cases hh : j = n
    · simp [hh, add_comm]
    · have h1 : ¬ j ≤ n := by omega
      simp [h, h1, Ne.symm hh]
theorem openerCount_zero {n : ℕ} (M : Matching n) (j : ℕ) (hj : n ≤ j) :
    openerCount M j = 0 := by
  unfold openerCount
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi hc
  have hi' : i < M.1 i := (Finset.mem_filter.mp hi).2
  have := closedBefore_lt_of_opener M i hi'
  omega
end
end OMA.S_mo_155531.Marked
namespace OMA.S_mo_155531.Marked
open scoped BigOperators Classical
noncomputable section
theorem sum_openerCount_mul {n : ℕ} (M : Matching n) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (n+1), openerCount M j * f j =
      ∑ i ∈ openerSet M, f (closedBefore M i.val) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := openerSet M)
    (t := Finset.range (n+1)) (g := fun i => closedBefore M i.val)
    (fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (closedBefore_le M i.val)))]
  apply Finset.sum_congr rfl
  intro j _
  have hconst : ∑ i ∈ (openerSet M).filter (fun i => closedBefore M i.val = j),
      f (closedBefore M i.val) =
      ∑ _i ∈ (openerSet M).filter (fun i => closedBefore M i.val = j), f j := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, openerCount]
  rfl
theorem sum_gapCount_mul {n : ℕ} (M : Matching n) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (n+1), gapCount M j * f j = ∑ g : Gap n, f (increment M g) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Gap n)))
    (t := Finset.range (n+1)) (g := increment M)
    (fun g _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (closedBefore_le M g.val)))]
  apply Finset.sum_congr rfl
  intro j _
  have hconst : ∑ g ∈ Finset.univ.filter (fun g => increment M g = j),
      f (increment M g) =
      ∑ _g ∈ Finset.univ.filter (fun g => increment M g = j), f j := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [(Finset.mem_filter.mp hg).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, gapCount]
  rfl
theorem sum_openerCount {n : ℕ} (M : Matching n) :
    ∑ j ∈ Finset.range (n+1), openerCount M j = n := by
  simpa [opener_card] using sum_openerCount_mul M (fun _ => 1)
theorem al_sum_openers {n : ℕ} (M : Matching n) :
    al M = ∑ i ∈ openerSet M, closedBefore M i.val := by
  rw [al_scan_identity, openerSet, Finset.sum_filter]
theorem sum_openerCount_moment {n : ℕ} (M : Matching n) :
    ∑ j ∈ Finset.range (n+1), openerCount M j * j = al M := by
  rw [al_sum_openers]
  exact sum_openerCount_mul M (fun j => j)
theorem sum_gapCount {n : ℕ} (M : Matching n) :
    ∑ j ∈ Finset.range (n+1), gapCount M j = 2*n+1 := by
  simpa using sum_gapCount_mul M (fun _ => 1)
private theorem sum_range_indices (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), j = (n+1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Nat.choose_succ_succ' (n+1) 1, Nat.choose_one_right, add_comm]
theorem sum_gapCount_moment {n : ℕ} (M : Matching n) :
    ∑ j ∈ Finset.range (n+1), gapCount M j * j = (n+1).choose 2 + al M := by
  calc
    _ = ∑ j ∈ Finset.range (n+1), (1 + openerCount M j) * j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [gapCount_eq]
      simp [Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
    _ = (n+1).choose 2 + al M := by
      simp only [add_mul, one_mul, Finset.sum_add_distrib, sum_range_indices, sum_openerCount_moment]
theorem openerCount_at_one_le_al {n : ℕ} (M : Matching n) : openerCount M 1 ≤ al M := by
  rw [openerCount_sum, al_sum_openers]
  apply Finset.sum_le_sum
  intro i _
  split <;> omega
theorem openerCount_zero_add_al {n : ℕ} (M : Matching n) :
    n ≤ openerCount M 0 + al M := by
  rw [openerCount_sum, al_sum_openers, ← Finset.sum_add_distrib]
  calc
    n = ∑ _i ∈ openerSet M, 1 := by simp [opener_card]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split <;> omega
theorem openerCount_anchor {n : ℕ} (M : Matching n) (ha : 2 * al M ≤ n) :
    openerCount M 1 + (n - 2 * al M) ≤ openerCount M 0 := by
  have h0 := openerCount_zero_add_al M
  have h1 := openerCount_at_one_le_al M
  omega
end
end OMA.S_mo_155531.Marked
namespace OMA.S_mo_155531.Marked
open scoped BigOperators Classical
noncomputable section
def scoreFiber (n a : ℕ) : Finset (Matching n) :=
  Finset.univ.filter (fun M => al M = a)
def scoreCount (n a : ℕ) : ℕ := (scoreFiber n a).card
def openerMass (n a j : ℕ) : ℕ := ∑ M ∈ scoreFiber n a, openerCount M j
def incrementMass (n a j : ℕ) : ℕ := ∑ M ∈ scoreFiber n a, gapCount M j
theorem scoreCount_eq_histogram (n a : ℕ) :
    scoreCount n a = MO155531ScanDP.count (2*n) 0 0 a := by
  unfold scoreCount scoreFiber
  rw [← Fintype.card_subtype, matching_histogram]
theorem al_le {n : ℕ} (M : Matching n) : al M ≤ n.choose 2 := by
  by_contra! h
  have hz : scoreCount n (al M) = 0 := by
    rw [scoreCount_eq_histogram, MO155531ScanDP.no_scores_above _ _ h]
  have hm : M ∈ scoreFiber n (al M) := by simp [scoreFiber]
  have hp : 0 < scoreCount n (al M) := Finset.card_pos.mpr ⟨M,hm⟩
  omega
theorem incrementMass_eq (n a j : ℕ) :
    incrementMass n a j = (if j ≤ n then scoreCount n a else 0) + openerMass n a j := by
  simp only [incrementMass, openerMass, gapCount_eq, Finset.sum_add_distrib]
  by_cases h : j ≤ n <;> simp [h, scoreCount]
theorem openerMass_zero (n a j : ℕ) (h : n ≤ j) : openerMass n a j = 0 := by
  simp [openerMass, openerCount_zero _ _ h]
theorem incrementMass_zero (n a j : ℕ) (h : n < j) : incrementMass n a j = 0 := by
  simp [incrementMass_eq, not_le.mpr h, openerMass_zero _ _ _ h.le]
theorem zero_score_incrementMass (n a j : ℕ) (h : scoreCount n a = 0) :
    incrementMass n a j = 0 := by
  have he : scoreFiber n a = ∅ := Finset.card_eq_zero.mp h
  simp [incrementMass, he]
theorem sum_incrementMass (n a : ℕ) :
    ∑ j ∈ Finset.range (n+1), incrementMass n a j = scoreCount n a * (2*n+1) := by
  simp only [incrementMass]
  rw [Finset.sum_comm]
  simp only [sum_gapCount, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, scoreCount]
theorem sum_incrementMass_moment (n a : ℕ) :
    ∑ j ∈ Finset.range (n+1), incrementMass n a j * j =
      scoreCount n a * ((n+1).choose 2 + a) := by
  simp only [incrementMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [sum_gapCount_moment]
  unfold scoreCount
  calc
    _ = ∑ _M ∈ scoreFiber n a, ((n+1).choose 2 + a) := by
      apply Finset.sum_congr rfl
      intro M hM
      rw [(Finset.mem_filter.mp hM).2]
    _ = _ := by simp
theorem openerMass_anchor (n a : ℕ) (ha : 2*a ≤ n) :
    openerMass n a 1 + scoreCount n a * (n-2*a) ≤ openerMass n a 0 := by
  unfold openerMass scoreCount
  have hc : (∑ _M ∈ scoreFiber n a, (n-2*a)) = (scoreFiber n a).card * (n-2*a) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  calc
    _ = ∑ M ∈ scoreFiber n a, (openerCount M 1 + (n-2*a)) := by
      simp only [Finset.sum_add_distrib, hc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro M hM
      have hm : al M = a := (Finset.mem_filter.mp hM).2
      simpa only [hm] using openerCount_anchor M (hm.symm ▸ ha)
theorem child_frequency (n k : ℕ) :
    scoreCount (n+1) k = ∑ a ∈ Finset.range (n.choose 2+1), ∑ j ∈ Finset.range (n+1),
      if a+j = k then incrementMass n a j else 0 := by
  calc
    _ = ∑ N : Matching (n+1), if al N = k then 1 else 0 :=
      Finset.card_filter _ _
    _ = ∑ z : (Σ _ : Gap n, Matching n), if al (insertEquiv n z) = k then 1 else 0 :=
      (Fintype.sum_equiv (insertEquiv n) _ _ (fun _ => rfl)).symm
    _ = ∑ g : Gap n, ∑ M : Matching n, if al M + increment M g = k then 1 else 0 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro M _
      change (if al (insertAt g M) = k then 1 else 0) = _
      simp only [al_insertAt]
    _ = ∑ M : Matching n, ∑ j ∈ Finset.range (n+1),
        if al M + j = k then gapCount M j else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro M _
      simpa [mul_ite] using (sum_gapCount_mul M (fun j => if al M + j = k then 1 else 0)).symm
    _ = ∑ a ∈ Finset.range (n.choose 2+1), ∑ M ∈ scoreFiber n a,
        ∑ j ∈ Finset.range (n+1), if al M + j = k then gapCount M j else 0 :=
      (Finset.sum_fiberwise_of_maps_to
        (fun M _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (al_le M))) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hx : ∀ M ∈ scoreFiber n a, (if al M+j = k then gapCount M j else 0) =
          if a+j = k then gapCount M j else 0 := by
        intro M hM
        simp only [(Finset.mem_filter.mp hM).2]
      rw [Finset.sum_congr rfl hx]
      by_cases h : a+j = k <;> simp [h, incrementMass]
end
end OMA.S_mo_155531.Marked
namespace OMA.S_mo_155531.Marked
open scoped BigOperators Classical
noncomputable section
def gapLaw (n a j : ℕ) : ℚ :=
  (incrementMass n a j : ℚ) / ((scoreCount n a : ℚ) * (2*(n : ℚ)+1))
theorem gapLaw_nonneg (n a j : ℕ) : 0 ≤ gapLaw n a j := by
  unfold gapLaw
  positivity
theorem gapLaw_zero (n a j : ℕ) (h : n < j) : gapLaw n a j = 0 := by
  simp [gapLaw, incrementMass_zero _ _ _ h]
theorem sum_gapLaw (n a : ℕ) (h : 0 < scoreCount n a) :
    ∑ j ∈ Finset.range (n+1), gapLaw n a j = 1 := by
  have hD : (0 : ℚ) < (scoreCount n a : ℚ) * (2*(n : ℚ)+1) := by positivity
  have hM : (∑ j ∈ Finset.range (n+1), (incrementMass n a j : ℚ)) =
      (scoreCount n a : ℚ) * (2*(n : ℚ)+1) := by
    exact_mod_cast sum_incrementMass n a
  simp only [gapLaw, ← Finset.sum_div, hM, div_self hD.ne']
theorem gapLaw_moment (n a : ℕ) (h : 0 < scoreCount n a) :
    ∑ j ∈ Finset.range (n+1), gapLaw n a j * (j : ℚ) =
      (((n+1).choose 2 : ℚ) + (a : ℚ)) / (2*(n : ℚ)+1) := by
  have hD : (0 : ℚ) < (scoreCount n a : ℚ) := by positivity
  have hE : (0 : ℚ) < 2*(n : ℚ)+1 := by positivity
  have hM : (∑ j ∈ Finset.range (n+1), (incrementMass n a j : ℚ) * (j : ℚ)) =
      (scoreCount n a : ℚ) * (((n+1).choose 2 : ℚ) + (a : ℚ)) := by
    exact_mod_cast sum_incrementMass_moment n a
  simp only [gapLaw, div_mul_eq_mul_div, ← Finset.sum_div, hM]
  field_simp
theorem gapLaw_moment_balance (n a b c : ℕ)
    (ha : 0 < scoreCount n a) (hb : 0 < scoreCount n b) (hc : 0 < scoreCount n c)
    (h : a+b+c = n.choose 2) :
    (∑ j ∈ Finset.range (n+1), gapLaw n a j * (j : ℚ)) +
    (∑ j ∈ Finset.range (n+1), gapLaw n b j * (j : ℚ)) +
    (∑ j ∈ Finset.range (n+1), gapLaw n c j * (j : ℚ)) = n := by
  rw [gapLaw_moment n a ha, gapLaw_moment n b hb, gapLaw_moment n c hc]
  have h' : (a : ℚ) + (b : ℚ) + (c : ℚ) = (n.choose 2 : ℚ) := by exact_mod_cast h
  have hD : (0 : ℚ) < 2*(n : ℚ)+1 := by positivity
  rw [← add_div, ← add_div, div_eq_iff hD.ne']
  have hh := Nat.cast_choose_two ℚ n
  have hn : ((n+1).choose 2 : ℚ) = ((n : ℚ)+1) * (n : ℚ)/2 := by
    rw [Nat.cast_choose_two ℚ]
    push_cast
    ring
  rw [hn]
  nlinarith only [hh, h']
theorem gapLaw_decreases (n a : ℕ)
    (h : ∀ j < n, openerMass n a (j+1) ≤ openerMass n a j) :
    ∀ j < n, gapLaw n a (j+1) ≤ gapLaw n a j := by
  intro j hj
  unfold gapLaw
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn : incrementMass n a (j+1) ≤ incrementMass n a j := by
    simp only [incrementMass_eq, if_pos (Nat.succ_le_of_lt hj), if_pos hj.le,
      Nat.add_le_add_iff_left]
    exact h j hj
  exact_mod_cast hn
theorem gapLaw_baseline (n a j : ℕ) (ha : 0 < scoreCount n a) (hj : j ≤ n) :
    1 / (2*(n : ℚ)+1) ≤ gapLaw n a j := by
  have hd : (0 : ℚ) < (scoreCount n a : ℚ) := by positivity
  have he : (0 : ℚ) < 2*(n : ℚ)+1 := by positivity
  have hx : (scoreCount n a : ℚ) ≤ (incrementMass n a j : ℚ) := by
    exact_mod_cast (show scoreCount n a ≤ incrementMass n a j by simp [incrementMass_eq,hj])
  unfold gapLaw
  apply (div_le_div_iff₀ he (mul_pos hd he)).2
  simpa using mul_le_mul_of_nonneg_right hx he.le
theorem gapLaw_anchor (n a : ℕ) (hn : 1 ≤ n) (ha : 2*a ≤ n)
    (h : 0 < scoreCount n a) :
    gapLaw n a 1 + ((n-2*a : ℕ) : ℚ) / (2*(n : ℚ)+1) ≤ gapLaw n a 0 := by
  have hd : (0 : ℚ) < (scoreCount n a : ℚ) := by positivity
  have he : (0 : ℚ) < 2*(n : ℚ)+1 := by positivity
  have hx : incrementMass n a 1 + scoreCount n a * (n-2*a) ≤ incrementMass n a 0 := by
    simp only [incrementMass_eq, if_pos hn, if_pos (Nat.zero_le _), add_assoc,
      Nat.add_le_add_iff_left]
    exact openerMass_anchor n a ha
  have hq : (incrementMass n a 1 : ℚ) + (scoreCount n a : ℚ) * ((n-2*a : ℕ) : ℚ) ≤
      (incrementMass n a 0 : ℚ) := by exact_mod_cast hx
  have hc : ((n-2*a : ℕ) : ℚ) / (2*(n : ℚ)+1) =
      (scoreCount n a : ℚ) * ((n-2*a : ℕ) : ℚ) /
        ((scoreCount n a : ℚ) * (2*(n : ℚ)+1)) := by field_simp
  rw [gapLaw, gapLaw, hc, ← add_div]
  exact div_le_div_of_nonneg_right hq (mul_pos hd he).le
theorem scale_gapLaw (n a j : ℕ) :
    (2*(n : ℚ)+1) * ((scoreCount n a : ℚ) * gapLaw n a j) =
      (incrementMass n a j : ℚ) := by
  by_cases h : scoreCount n a = 0
  · simp [h, zero_score_incrementMass _ _ _ h]
  have hd : (0 : ℚ) < (scoreCount n a : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero h
  have he : (0 : ℚ) < 2*(n : ℚ)+1 := by positivity
  unfold gapLaw
  field_simp
theorem child_frequency_law (n k : ℕ) :
    (scoreCount (n+1) k : ℚ) = (2*(n : ℚ)+1) *
      ∑ a ∈ Finset.range (n.choose 2+1), ∑ j ∈ Finset.range (n+1),
        if a+j = k then (scoreCount n a : ℚ) * gapLaw n a j else 0 := by
  simp only [Finset.mul_sum, mul_ite, mul_zero, scale_gapLaw]
  have hz := congrArg (fun t : ℕ => (t : ℚ)) (child_frequency n k)
  push_cast [apply_ite] at hz
  exact hz
end
end OMA.S_mo_155531.Marked
end OMA155531Flat_0059

section OMA155531Flat_0060
namespace OMA.S_mo_155531.Marked
open scoped BigOperators Classical
noncomputable section
def prefixOpen {n : ℕ} (M : Matching n) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, openerCount M j
theorem prefixOpen_filter {n : ℕ} (M : Matching n) (r : ℕ) :
    prefixOpen M r = ((openerSet M).filter fun i => closedBefore M i.val < r).card := by
  have h := Finset.sum_fiberwise_eq_sum_filter (openerSet M) (Finset.range r)
      (fun i => closedBefore M i.val) (fun _ => (1 : ℕ))
  simpa only [prefixOpen, openerCount, Finset.mem_range, Finset.sum_const, nsmul_one, Nat.cast_id] using h
theorem closedBefore_mono {n : ℕ} (M : Matching n) : Monotone (closedBefore M) := by
  intro p q hpq
  rw [closedBefore_filter, closedBefore_filter]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hpq⟩
theorem closedBefore_at_closer_succ {n : ℕ} (M : Matching n) (r : Fin n) :
    closedBefore M ((closerIndex M r).val.val+1) = r.val+1 := by
  have h := (Finset.mem_filter.mp (closerIndex M r).prop).2
  rw [closedBefore_step]
  simp only [h, if_true, closer_rank]
theorem prefixOpen_eq {n : ℕ} (M : Matching n) (r : Fin n) :
    prefixOpen M (r.val+1) = (opens M ((closerIndex M r).val.val+1)).card := by
  rw [prefixOpen_filter]
  congr 1
  let c := (closerIndex M r).val
  have hc : M.1 c < c := (Finset.mem_filter.mp (closerIndex M r).prop).2
  have hr : closedBefore M c.val = r.val := closer_rank M r
  have hr' : closedBefore M (c.val+1) = r.val+1 := closedBefore_at_closer_succ M r
  ext i
  have h : i < M.1 i → (closedBefore M i.val < r.val+1 ↔ i.val < c.val+1) := by
    intro hi
    constructor
    · intro H
      by_contra! H'
      have hh := closedBefore_mono M H'
      omega
    · intro H
      have hh : i.val ≤ c.val := by omega
      have hm := closedBefore_mono M hh
      omega
  change i ∈ (openerSet M).filter (fun i => closedBefore M i.val < r.val+1) ↔
    i ∈ opens M (c.val+1)
  simp only [openerSet, opens, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, hi'⟩
    exact ⟨(h hi).mp hi', hi⟩
  · rintro ⟨hi', hi⟩
    exact ⟨hi, (h hi).mpr hi'⟩
def heightAfter {n : ℕ} (M : Matching n) (r : ℕ) : ℕ := prefixOpen M r - r
theorem heightAfter_zero {n : ℕ} (M : Matching n) : heightAfter M 0 = 0 := by
  simp [heightAfter, prefixOpen]
theorem heightAfter_eq_active {n : ℕ} (M : Matching n) (r : Fin n) :
    heightAfter M (r.val+1) = (active M ((closerIndex M r).val.val+1)).card := by
  have h := active_card_add_closed M ((closerIndex M r).val.val+1)
  rw [closedBefore_at_closer_succ, ← prefixOpen_eq] at h
  unfold heightAfter
  omega
theorem heightAfter_add {n : ℕ} (M : Matching n) (r : ℕ) (hr : r ≤ n) :
    heightAfter M r + r = prefixOpen M r := by
  cases r with
  | zero => simp [heightAfter]
  | succ i =>
    let j : Fin n := ⟨i, by omega⟩
    change heightAfter M (j.val+1) + (j.val+1) = prefixOpen M (j.val+1)
    rw [heightAfter_eq_active, prefixOpen_eq, ← closedBefore_at_closer_succ M j]
    exact active_card_add_closed _ _
theorem heightAfter_last {n : ℕ} (M : Matching n) : heightAfter M n = 0 := by
  have h := sum_openerCount M
  rw [Finset.sum_range_succ, openerCount_zero M n (le_refl _), add_zero] at h
  simp [heightAfter, prefixOpen, h]
theorem openerCount_height {n : ℕ} (M : Matching n) (r : ℕ) (hr : r < n) :
    openerCount M r + heightAfter M r = heightAfter M (r+1) + 1 := by
  have h := heightAfter_add M r hr.le
  have h' := heightAfter_add M (r+1) (Nat.succ_le_of_lt hr)
  have he : prefixOpen M (r+1) = prefixOpen M r + openerCount M r :=
    Finset.sum_range_succ _ _
  omega
private theorem prefix_total (B : ℕ → ℕ) (n : ℕ) :
    (∑ r ∈ Finset.range n, ∑ j ∈ Finset.range (r+1), B j) +
    (∑ j ∈ Finset.range n, B j * j) = n * ∑ j ∈ Finset.range n, B j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun r => ∑ j ∈ Finset.range (r+1), B j),
      Finset.sum_range_succ (fun j => B j * j), Finset.sum_range_succ B]
    rw [Nat.add_mul, Nat.mul_add, ← ih]
    ring
private theorem sum_succ_range (n : ℕ) :
    ∑ r ∈ Finset.range n, (r+1) = (n+1).choose 2 := by
  rw [← sum_range_indices]
  rw [Finset.sum_range_succ']
  simp
private theorem choose_sum_sq (n : ℕ) :
    n.choose 2 + (n+1).choose 2 = n*n := by
  have h0 := Nat.cast_choose_two ℚ n
  have h1 := Nat.cast_choose_two ℚ (n+1)
  push_cast at h1
  have h2 : (n.choose 2 : ℚ) + ((n+1).choose 2 : ℚ) = (n : ℚ)*(n : ℚ) := by
    nlinarith only [h0,h1]
  exact_mod_cast h2
theorem al_add_sum_heights {n : ℕ} (M : Matching n) :
    al M + (∑ r ∈ Finset.range n, heightAfter M (r+1)) = n.choose 2 := by
  have h := prefix_total (openerCount M) n
  have hm := sum_openerCount_moment M
  have hs := sum_openerCount M
  rw [Finset.sum_range_succ (fun j => openerCount M j * j),
    openerCount_zero M n (le_refl _), zero_mul, add_zero] at hm
  rw [Finset.sum_range_succ, openerCount_zero M n (le_refl _), add_zero] at hs
  rw [hm, hs] at h
  have he : (∑ r ∈ Finset.range n, prefixOpen M (r+1)) =
      ∑ r ∈ Finset.range n, (heightAfter M (r+1) + (r+1)) := by
    apply Finset.sum_congr rfl
    intro r hr
    exact (heightAfter_add M (r+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hr))).symm
  rw [Finset.sum_add_distrib, sum_succ_range] at he
  change (∑ r ∈ Finset.range n, prefixOpen M (r+1)) + al M = n*n at h
  rw [he, ← choose_sum_sq] at h
  omega
end
end OMA.S_mo_155531.Marked
end OMA155531Flat_0060

section OMA155531Flat_0061
namespace MO155531ScanDP
open scoped BigOperators Classical
noncomputable section
def profile {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (f : PureMatch α) (j : ℕ) : ℕ :=
  ((eventOpens S f).filter fun i => ((eventCloses S f).filter (· < i)).card = j).card
private def complementEmb {α : Type*} [LinearOrder α] (p i : α) : Complement p i ↪o α :=
    { toFun := Subtype.val, inj' := Subtype.val_injective, map_rel_iff' := Iff.rfl }
private theorem open_event_sets {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (f : PureMatch α) (hfp : ¬ S (f.1 p)) :
    eventOpens S f = insert p (eventOpens (fun x => S x ∨ x = p) f) ∧
      eventCloses S f = eventCloses (fun x => S x ∨ x = p) f := by
  classical
  let S' := fun x => S x ∨ x = p
  have hOpen : eventOpens S f = insert p (eventOpens S' f) := by
    ext j
    simp only [eventOpens, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      S', not_or]
    constructor
    · rintro ⟨hj, hfj, hjf⟩
      by_cases h : j = p
      · exact Or.inl h
      · refine Or.inr ⟨⟨hj, h⟩, ⟨hfj, ?_⟩, hjf⟩
        intro h'
        have := hmin j hj
        rw [h'] at hjf
        exact (not_lt_of_ge this) hjf
    · rintro (h | ⟨hj, hfj, hjf⟩)
      · subst j
        exact ⟨hp, hfp, lt_of_le_of_ne (hmin _ hfp) (Ne.symm (f.2.2 p))⟩
      · exact ⟨hj.1, hfj.1, hjf⟩
  have hClose : eventCloses S f = eventCloses S' f := by
    ext j
    simp only [eventCloses, Finset.mem_filter, Finset.mem_univ, true_and, S', not_or]
    constructor
    · rintro ⟨hj, hfj | hjlt⟩
      · refine ⟨⟨hj, ?_⟩, Or.inl (Or.inl hfj)⟩
        intro h
        exact hfp (h ▸ hfj)
      · refine ⟨⟨hj, ?_⟩, Or.inr hjlt⟩
        intro h
        subst j
        exact (not_lt_of_ge (hmin _ hfp)) hjlt
    · rintro ⟨hj, (hfj | hfj) | hjlt⟩
      · exact ⟨hj.1, Or.inl hfj⟩
      · exact ⟨hj.1, Or.inr (hfj.symm ▸ lt_of_le_of_ne (hmin _ hj.1) (Ne.symm hj.2))⟩
      · exact ⟨hj.1, Or.inr hjlt⟩
  exact ⟨hOpen,hClose⟩
private theorem close_event_sets {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p i : α) (hp : ¬ S p) (hi : S i)
    (f : PureMatch α) (hfi : f.1 p = i) :
    eventOpens S f =
      (eventOpens (fun x : Complement p i => S x.1) (restrict p i f hfi)).map (complementEmb p i).toEmbedding ∧
    eventCloses S f = insert p
      ((eventCloses (fun x : Complement p i => S x.1) (restrict p i f hfi)).map
        (complementEmb p i).toEmbedding) := by
  classical
  let e := complementEmb p i
  let S' := fun x : Complement p i => S x.1
  let f' := restrict p i f hfi
  have hOpen : eventOpens S f = (eventOpens S' f').map e.toEmbedding := by
    ext j
    simp only [eventOpens, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, RelEmbedding.coe_toEmbedding, S']
    constructor
    · intro hj
      have hjp : j ≠ p := by
        intro h
        subst j
        exact hj.2.1 (hfi.symm ▸ hi)
      have hji : j ≠ i := fun h => hj.1 (h.symm ▸ hi)
      exact ⟨⟨j, hjp, hji⟩, hj, rfl⟩
    · rintro ⟨x, hx, h⟩
      change x.1 = j at h
      subst j
      exact hx
  have hClose : eventCloses S f = insert p ((eventCloses S' f').map e.toEmbedding) := by
    ext j
    simp only [eventCloses, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, RelEmbedding.coe_toEmbedding, S']
    constructor
    · intro hj
      by_cases hjp : j = p
      · exact Or.inl hjp
      · have hji : j ≠ i := fun h => hj.1 (h.symm ▸ hi)
        exact Or.inr ⟨⟨j, hjp, hji⟩, hj, rfl⟩
    · rintro (h | ⟨x, hx, h⟩)
      · subst j
        exact ⟨hp, Or.inl (hfi.symm ▸ hi)⟩
      · change x.1 = j at h
        subst j
        exact hx
  exact ⟨hOpen,hClose⟩
theorem profile_open {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (f : PureMatch α) (hfp : ¬ S (f.1 p)) (j : ℕ) :
    profile S f j = profile (fun x => S x ∨ x = p) f j + (if j = 0 then 1 else 0) := by
  obtain ⟨hO,hC⟩ := open_event_sets S p hp hmin f hfp
  let S' := fun x => S x ∨ x = p
  change eventOpens S f = insert p (eventOpens S' f) at hO
  change eventCloses S f = eventCloses S' f at hC
  have hnot : p ∉ eventOpens S' f := by simp [eventOpens, S']
  have hzero : ((eventCloses S' f).filter (· < p)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i hi hi'
    simp only [eventCloses, S', Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact not_lt_of_ge (hmin i hi.1.1) hi'
  unfold profile
  rw [hO,hC,Finset.filter_insert]
  by_cases hj : j = 0
  · have hh : ((eventCloses S' f).filter (· < p)).card = j := hzero.trans hj.symm
    rw [if_pos hh, if_pos hj, Finset.card_insert_of_notMem]
    exact fun h => hnot (Finset.mem_filter.mp h).1
  · have hh : ((eventCloses S' f).filter (· < p)).card ≠ j := fun h => hj (h.symm.trans hzero)
    rw [if_neg hh, if_neg hj, Nat.add_zero]
private theorem filter_map_lift {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) (c : Finset α) (a : α) :
    ((c.map e.toEmbedding).filter (· < e a)).card = (c.filter (· < a)).card := by
  have he : (c.map e.toEmbedding).filter (· < e a) =
      (c.filter (· < a)).map e.toEmbedding := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      exact ⟨x, ⟨hx, e.lt_iff_lt.mp hlt⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, e.lt_iff_lt.mpr hlt⟩
  rw [he, Finset.card_map]
private theorem profile_close_all {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p i : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (hi : S i) (f : PureMatch α) (hfi : f.1 p = i) (j : ℕ) :
    profile S f j =
      ((eventOpens (fun x : Complement p i => S x.1) (restrict p i f hfi)).filter fun x =>
        ((eventCloses (fun x : Complement p i => S x.1) (restrict p i f hfi)).filter
          (· < x)).card + 1 = j).card := by
  obtain ⟨hO,hC⟩ := close_event_sets S p i hp hi f hfi
  let e := complementEmb p i
  let S' := fun x : Complement p i => S x.1
  let f' := restrict p i f hfi
  change eventOpens S f = (eventOpens S' f').map e.toEmbedding at hO
  change eventCloses S f = insert p ((eventCloses S' f').map e.toEmbedding) at hC
  have hnot : p ∉ (eventCloses S' f').map e.toEmbedding := by
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
    exact x.2.1 hx
  have hcmp : ∀ x ∈ eventOpens S' f', p < e x := by
    intro x hx
    have hh : ¬ S x.1 := (Finset.mem_filter.mp hx).2.1
    exact lt_of_le_of_ne (hmin x.1 hh) (Ne.symm x.2.1)
  unfold profile
  rw [hO,hC,Finset.filter_map,Finset.card_map]
  congr 1
  apply Finset.filter_congr
  intro x hx
  have hn := hcmp x hx
  have he : ((insert p ((eventCloses S' f').map e.toEmbedding)).filter (· < e x)).card =
      ((eventCloses S' f').filter (· < x)).card + 1 := by
    rw [Finset.filter_insert, if_pos hn, Finset.card_insert_of_notMem, filter_map_lift]
    exact fun h => hnot (Finset.mem_filter.mp h).1
  change (((insert p ((eventCloses S' f').map e.toEmbedding)).filter (· < e x)).card = j) ↔ _
  rw [he]
theorem profile_close_zero {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p i : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (hi : S i) (f : PureMatch α) (hfi : f.1 p = i) :
    profile S f 0 = 0 := by
  rw [profile_close_all S p i hp hmin hi f hfi]
  simp
theorem profile_close_succ {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p i : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (hi : S i) (f : PureMatch α) (hfi : f.1 p = i) (j : ℕ) :
    profile S f (j+1) = profile (fun x : Complement p i => S x.1) (restrict p i f hfi) j := by
  rw [profile_close_all S p i hp hmin hi f hfi]
  simp only [Nat.add_right_cancel_iff, profile]
end
end MO155531ScanDP
namespace MO155531ScanDP
open scoped BigOperators Classical
noncomputable section
abbrev ProfileMatches {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (b : ℕ → ℕ) :=
  {f : StubMatch S // profile S f.1 = b}
noncomputable instance profileFintype {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (b : ℕ → ℕ) : Fintype (ProfileMatches S b) := by
  classical
  unfold ProfileMatches
  infer_instance
def dropOpen (b : ℕ → ℕ) (j : ℕ) : ℕ := b j - (if j = 0 then 1 else 0)
def dropClose (b : ℕ → ℕ) (j : ℕ) : ℕ := b (j+1)
private def profiledOpen {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (b : ℕ → ℕ) (hb : 0 < b 0) :
    {f : ProfileMatches S b // ¬ S (f.1.1.1 p)} ≃
      ProfileMatches (fun x => S x ∨ x = p) (dropOpen b) :=
  let e : {f : StubMatch S // ¬ S (f.1.1 p)} ≃ StubMatch (fun x => S x ∨ x = p) :=
    openStubEquiv S p
  let lob : {f : ProfileMatches S b // ¬ S (f.1.1.1 p)} ≃
      {f : {g : StubMatch S // ¬ S (g.1.1 p)} // profile S f.1.1 = b} :=
    { toFun := fun f => ⟨⟨f.1.1,f.2⟩,f.1.2⟩
      invFun := fun f => ⟨⟨f.1.1,f.2⟩,f.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  lob.trans (Equiv.subtypeEquiv e (fun f => by
    change profile S f.1.1 = b ↔ profile (fun x => S x ∨ x = p) f.1.1 = dropOpen b
    constructor
    · intro h
      funext j
      have hh := profile_open S p hp hmin f.1.1 f.2 j
      rw [h] at hh
      simp only [dropOpen]
      omega
    · intro h
      funext j
      have hh := profile_open S p hp hmin f.1.1 f.2 j
      rw [h] at hh
      by_cases hj : j = 0
      · subst j
        simp only [dropOpen, if_true] at hh
        omega
      · simp [dropOpen, hj] at hh
        exact hh))
private def profiledClose {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p i : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (hi : S i) (b : ℕ → ℕ) (hb : b 0 = 0) :
    {f : ProfileMatches S b // f.1.1.1 p = i} ≃
      ProfileMatches (fun x : Complement p i => S x.1) (dropClose b) :=
  let e := closeStubEquiv S p i hp hi
  let cob : {f : ProfileMatches S b // f.1.1.1 p = i} ≃
      {f : {g : StubMatch S // g.1.1 p = i} // profile S f.1.1 = b} :=
    { toFun := fun f => ⟨⟨f.1.1,f.2⟩,f.1.2⟩
      invFun := fun f => ⟨⟨f.1.1,f.2⟩,f.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  cob.trans (Equiv.subtypeEquiv e (fun f => by
    change profile S f.1.1 = b ↔
      profile (fun x : Complement p i => S x.1) (restrict p i f.1.1 f.2) = dropClose b
    constructor
    · intro h
      funext j
      exact (profile_close_succ S p i hp hmin hi f.1.1 f.2 j).symm.trans
        (congrFun h (j+1))
    · intro h
      funext j
      cases j with
      | zero => exact (profile_close_zero S p i hp hmin hi f.1.1 f.2).trans hb.symm
      | succ j =>
        exact (profile_close_succ S p i hp hmin hi f.1.1 f.2 j).trans (congrFun h j)))
private theorem profileCard_step {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (p : α) (hp : ¬ S p) (hmin : ∀ x, ¬ S x → p ≤ x)
    (b : ℕ → ℕ) :
    Fintype.card (ProfileMatches S b) =
      if 0 < b 0 then Fintype.card (ProfileMatches (fun x => S x ∨ x = p) (dropOpen b))
      else ∑ i : {i : α // S i},
          Fintype.card (ProfileMatches (fun x : Complement p i.1 => S x.1) (dropClose b)) := by
  classical
  let L := {f : ProfileMatches S b // ¬ S (f.1.1.1 p)}
  let R := {f : ProfileMatches S b // S (f.1.1.1 p)}
  have hsplit : Fintype.card (ProfileMatches S b) = Fintype.card L + Fintype.card R := by
    calc
      _ = Fintype.card (R ⊕ L) :=
        Fintype.card_congr (Equiv.sumCompl (fun f : ProfileMatches S b => S (f.1.1.1 p))).symm
      _ = _ := by rw [Fintype.card_sum, Nat.add_comm]
  rw [hsplit]
  by_cases hb : 0 < b 0
  · rw [if_pos hb]
    have hr : IsEmpty R := ⟨fun f => by
      have h := profile_close_zero S p _ hp hmin f.2 f.1.1.1 rfl
      exact (Nat.ne_of_gt hb) ((congrFun f.1.2 0).symm.trans h)⟩
    rw [Fintype.card_eq_zero_iff.mpr hr, add_zero]
    exact Fintype.card_congr (profiledOpen S p hp hmin b hb)
  · rw [if_neg hb]
    have hb0 : b 0 = 0 := by omega
    have hl : IsEmpty L := ⟨fun f => by
      have h := profile_open S p hp hmin f.1.1.1 f.2 0
      have he := congrFun f.1.2 0
      rw [hb0] at he
      simp only [if_true] at h
      omega⟩
    rw [Fintype.card_eq_zero_iff.mpr hl, zero_add]
    let partner (f : R) : {i : α // S i} := ⟨f.1.1.1.1 p, f.2⟩
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv partner).symm, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    let e : {f : R // partner f = i} ≃
        {f : ProfileMatches S b // f.1.1.1 p = i.1} :=
      { toFun := fun f => ⟨f.1.1, congrArg Subtype.val f.2⟩
        invFun := fun f => ⟨⟨f.1, f.2.symm ▸ i.2⟩, Subtype.ext f.2⟩
        left_inv := by intro f; apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := by intro f; apply Subtype.ext; rfl }
    exact Fintype.card_congr (e.trans (profiledClose S p _ hp hmin i.2 b hb0))
def profileWeight : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, a, b => if a = 0 ∧ b = 0 then 1 else 0
  | s+1, a, b =>
      if 0 < b 0 then profileWeight s (a+1) (dropOpen b)
      else a * profileWeight s (a-1) (dropClose b)
private theorem profileCard_base {α : Type*} [LinearOrder α] [Fintype α]
    (S : α → Prop) (b : ℕ → ℕ) (hs : futureCard S = 0) :
    Fintype.card (ProfileMatches S b) = profileWeight 0 (activeCard S) b := by
  have hall := all_active_of_future_zero S hs
  have ho (f : PureMatch α) : eventOpens S f = ∅ := by ext i; simp [eventOpens, hall]
  have hprofile (f : PureMatch α) : profile S f = 0 := by funext j; simp [profile,ho]
  have hscore (f : PureMatch α) : stateScore S f 0 = 0 := by simp [stateScore,weight,ho]
  by_cases hb : b = 0
  · subst b
    let e : ProfileMatches S 0 ≃ ScoreMatches S 0 0 :=
      Equiv.subtypeEquivRight (fun f => by rw [hprofile, hscore]; exact iff_of_true rfl rfl)
    rw [Fintype.card_congr e, stub_hist_base S 0 0 hs]
    simp [count,profileWeight]
  · have he : IsEmpty (ProfileMatches S b) :=
      ⟨fun f => hb (f.2.symm.trans (hprofile f.1.1))⟩
    rw [Fintype.card_eq_zero_iff.mpr he]
    simp [profileWeight,hb]
universe u
set_option maxHeartbeats 650000 in
theorem profile_histogram (s : ℕ) :
    ∀ (α : Type u) [LinearOrder α] [Fintype α], ∀ (S : α → Prop) (b : ℕ → ℕ),
    futureCard S = s →
    Fintype.card (ProfileMatches S b) = profileWeight s (activeCard S) b := by
  induction s with
  | zero =>
      intro α _ _ S b hs
      exact profileCard_base S b hs
  | succ s ih =>
      intro α _ _ S b hs
      let F : Finset α := Finset.univ.filter (fun x => ¬ S x)
      have hF : F.card = s+1 := (Fintype.card_subtype (fun x : α => ¬ S x)).symm.trans hs
      have hn : F.Nonempty := Finset.card_pos.mp (by omega)
      let p := F.min' hn
      have hp : ¬ S p := (Finset.mem_filter.mp (Finset.min'_mem F hn)).2
      have hmin : ∀ x, ¬ S x → p ≤ x := by
        intro x hx
        exact F.min'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
      have hOC := open_counts S p hp
      have ho : Fintype.card (ProfileMatches (fun x => S x ∨ x = p) (dropOpen b)) =
          profileWeight s (activeCard S+1) (dropOpen b) := by
        have hlen : futureCard (fun x => S x ∨ x = p) = s := by omega
        rw [ih α _ _ hlen, hOC.1]
      have hc (i : {i : α // S i}) :
          Fintype.card (ProfileMatches (fun x : Complement p i.1 => S x.1) (dropClose b)) =
          profileWeight s (activeCard S-1) (dropClose b) := by
        have hCC := close_counts S p i.1 hp i.2
        have hlen : futureCard (fun x : Complement p i.1 => S x.1) = s := by omega
        have ha : activeCard (fun x : Complement p i.1 => S x.1) = activeCard S-1 := by omega
        have hh := ih (Complement p i.1) (fun x => S x.1) (dropClose b) hlen
        rw [ha] at hh
        exact hh
      rw [profileCard_step S p hp hmin, ho, Finset.sum_congr rfl (fun i _ => hc i)]
      simp [profileWeight, activeCard]
end
end MO155531ScanDP
namespace MO155531ScanDP
open scoped BigOperators Classical
noncomputable section
theorem profileWeight_openBlock (s a : ℕ) (b : ℕ → ℕ) :
    profileWeight (s+b 0+1) a b =
      (a+b 0) * profileWeight s (a+b 0-1) (dropClose b) := by
  generalize hb : b 0 = k
  induction k generalizing a b with
  | zero =>
    have hh : ¬ 0 < b 0 := by omega
    simp only [Nat.add_zero, profileWeight, if_neg hh]
  | succ k ih =>
    have hk : 0 < b 0 := by omega
    have h0 : dropOpen b 0 = k := by simp [dropOpen, hb]
    have hD : dropClose (dropOpen b) = dropClose b := by
      funext j
      simp [dropClose,dropOpen]
    have he : s+(k+1) = s+k+1 := by omega
    change profileWeight (s+(k+1)+1) a b =
      (a+(k+1)) * profileWeight s (a+(k+1)-1) (dropClose b)
    rw [profileWeight, if_pos hk, he, ih (a := a+1) (b := dropOpen b) h0, hD]
    have hh : a+1+k = a+(k+1) := by omega
    rw [hh]
def trackProfile (n : ℕ) (h : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < n then h (j+1) + 1 - h j else 0
private theorem height_head_le (n : ℕ) (h : ℕ → ℕ) (hN : h n = 0)
    (hstep : ∀ j < n, h j ≤ h (j+1)+1) : h 0 ≤ n := by
  induction n generalizing h with
  | zero => omega
  | succ n ih =>
    have hh : h (0+1) ≤ n :=
      ih (fun j => h (j+1)) hN (fun j hj => hstep (j+1) (by omega))
    have he := hstep 0 (Nat.succ_pos n)
    omega
theorem profileWeight_height (n : ℕ) (h : ℕ → ℕ) (hN : h n = 0)
    (hstep : ∀ j < n, h j ≤ h (j+1)+1) :
    profileWeight (2*n-h 0) (h 0) (trackProfile n h) =
      ∏ j ∈ Finset.range n, (h (j+1)+1) := by
  induction n generalizing h with
  | zero =>
    have hh : trackProfile 0 h = 0 := by funext j; simp [trackProfile]
    simp [hN, hh, profileWeight]
  | succ n ih =>
    let h' := fun j => h (j+1)
    let b := trackProfile (n+1) h
    have hN' : h' n = 0 := hN
    have hstep' : ∀ j < n, h' j ≤ h' (j+1)+1 := fun j hj => hstep (j+1) (by omega)
    have hhead : h 1 ≤ n := height_head_le n h' hN' hstep'
    have hf : h 0 ≤ h 1+1 := by simpa using hstep 0 (Nat.succ_pos n)
    have hb : b 0 = h 1+1-h 0 := by simp [b,trackProfile]
    have hd : dropClose b = trackProfile n h' := by
      funext j
      by_cases hj : j < n
      · simp [dropClose, b, trackProfile, h', hj, Nat.succ_lt_succ hj]
      · have hk : ¬ j + 1 < n + 1 := by omega
        simp [dropClose, b, trackProfile, hj, hk]
    have he : 2*(n+1)-h 0 = (2*n-h 1)+b 0+1 := by omega
    have hs : h 0+b 0=h 1+1 := by omega
    change profileWeight (2*(n+1)-h 0) (h 0) b = _
    rw [he, profileWeight_openBlock, hs, Nat.add_sub_cancel, hd,
      ih h' hN' hstep', Finset.prod_range_succ']
    simp [h', mul_comm]
end
end MO155531ScanDP
namespace OMA.S_mo_155531.Marked
open scoped BigOperators Classical
open MO155531ScanDP
noncomputable section
theorem profile_eq_openerCount {n : ℕ} (M : Matching n) :
    MO155531ScanDP.profile (fun _ : Fin (2*n) => False) (permEquiv_pure M) = openerCount M := by
  funext j
  have ho : eventOpens (fun _ : Fin (2*n) => False) (permEquiv_pure M) = openerSet M := by
    ext i
    simp [eventOpens, openerSet, permEquiv_pure]
    rfl
  have hc : eventCloses (fun _ : Fin (2*n) => False) (permEquiv_pure M) = closerSet M := by
    ext i
    simp [eventCloses, closerSet, permEquiv_pure]
    rfl
  unfold profile openerCount
  rw [ho,hc]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [closedBefore_filter]
  rfl
theorem matching_profile_histogram (n : ℕ) (b : ℕ → ℕ) :
    Fintype.card {M : Matching n // openerCount M = b} = profileWeight (2*n) 0 b := by
  let S := fun _ : Fin (2*n) => False
  let base : Matching n ≃ StubMatch S :=
    permEquiv_pure.trans
      { toFun := fun f => ⟨f, fun _ h => False.elim h⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext rfl }
  let e : {M : Matching n // openerCount M = b} ≃ ProfileMatches S b :=
    Equiv.subtypeEquiv base (fun M => by
      change (openerCount M = b) ↔ MO155531ScanDP.profile S (permEquiv_pure M) = b
      rw [profile_eq_openerCount])
  have ha : activeCard S = 0 := by simp [activeCard,S]
  have hf : futureCard S = 2*n := by simp [futureCard,S]
  rw [Fintype.card_congr e, profile_histogram (2*n) (Fin (2*n)) S b hf, ha]
theorem openerCount_eq_track_iff {n : ℕ} (M : Matching n) (h : ℕ → ℕ) (h0 : h 0 = 0)
    (hstep : ∀ j < n, h j ≤ h (j+1)+1) :
    openerCount M = trackProfile n h ↔ ∀ j ≤ n, heightAfter M j = h j := by
  constructor
  · intro he j hj
    induction j with
    | zero => rw [heightAfter_zero,h0]
    | succ j ih =>
      have hj' : j < n := by omega
      have hh := congrFun he j
      rw [trackProfile, if_pos hj'] at hh
      have hs := openerCount_height M j hj'
      have hi := ih hj'.le
      have hz := hstep j hj'
      omega
  · intro he
    funext j
    by_cases hj : j < n
    · rw [trackProfile, if_pos hj]
      have hs := openerCount_height M j hj
      rw [he j hj.le, he (j+1) (Nat.succ_le_of_lt hj)] at hs
      omega
    · rw [trackProfile, if_neg hj, openerCount_zero M j (Nat.le_of_not_gt hj)]
theorem matching_height_histogram (n : ℕ) (h : ℕ → ℕ) (h0 : h 0 = 0) (hN : h n = 0)
    (hstep : ∀ j < n, h j ≤ h (j+1)+1) :
    Fintype.card {M : Matching n // ∀ j ≤ n, heightAfter M j = h j} =
      ∏ j ∈ Finset.range n, (h (j+1)+1) := by
  let e : {M : Matching n // ∀ j ≤ n, heightAfter M j = h j} ≃
      {M : Matching n // openerCount M = trackProfile n h} :=
    Equiv.subtypeEquivRight (fun M => (openerCount_eq_track_iff M h h0 hstep).symm)
  rw [Fintype.card_congr e, matching_profile_histogram]
  have ht := profileWeight_height n h hN hstep
  simpa [h0] using ht
end
end OMA.S_mo_155531.Marked
namespace OMA.S_mo_155531.Marked
open scoped BigOperators Classical
noncomputable section
theorem heightAfter_le {n : ℕ} (M : Matching n) (r : ℕ) : heightAfter M r ≤ n := by
  unfold heightAfter
  apply Nat.le_trans (Nat.sub_le _ _)
  rw [prefixOpen_filter]
  exact (Finset.card_filter_le _ _).trans (opener_card M).le
def HeightPath (n : ℕ) :=
  {h : Fin (n+1) → Fin (n+1) // h 0 = 0 ∧ h (Fin.last n) = 0 ∧
    ∀ j : Fin n, (h j.castSucc).val ≤ (h j.succ).val+1}
noncomputable instance heightPathFintype (n : ℕ) : Fintype (HeightPath n) := by
  unfold HeightPath
  infer_instance
def heightAt {n : ℕ} (P : HeightPath n) (r : ℕ) : ℕ :=
  if hr : r ≤ n then (P.1 ⟨r,Nat.lt_succ_of_le hr⟩).val else 0
def heightTrace {n : ℕ} (M : Matching n) : HeightPath n :=
  ⟨fun r => ⟨heightAfter M r.val, Nat.lt_succ_of_le (heightAfter_le M r.val)⟩,
    by
      constructor
      · apply Fin.ext
        exact heightAfter_zero M
      constructor
      · apply Fin.ext
        exact heightAfter_last M
      · intro j
        have hh := openerCount_height M j.val j.isLt
        change heightAfter M j.val ≤ heightAfter M (j.val+1)+1
        omega⟩
theorem height_at_trace {n : ℕ} (M : Matching n) (r : ℕ) (hr : r ≤ n) :
    heightAt (heightTrace M) r = heightAfter M r := by simp [heightAt,heightTrace,hr]
theorem height_at_zero {n : ℕ} (P : HeightPath n) : heightAt P 0 = 0 := by
  have h := congrArg Fin.val P.2.1
  simp [heightAt, h]
theorem height_at_last {n : ℕ} (P : HeightPath n) : heightAt P n = 0 := by
  have h := congrArg Fin.val P.2.2.1
  simpa [heightAt,Fin.last] using h
theorem height_at_step {n : ℕ} (P : HeightPath n) (j : ℕ) (hj : j < n) :
    heightAt P j ≤ heightAt P (j+1) + 1 := by
  simpa [heightAt, hj.le, Nat.succ_le_of_lt hj] using P.2.2.2 ⟨j, hj⟩
def pathWeight {n : ℕ} (P : HeightPath n) : ℕ :=
  ∏ j ∈ Finset.range n, (heightAt P (j+1)+1)
theorem trace_card {n : ℕ} (P : HeightPath n) :
    Fintype.card {M : Matching n // heightTrace M = P} = pathWeight P := by
  let e : {M : Matching n // heightTrace M = P} ≃
      {M : Matching n // ∀ j ≤ n, heightAfter M j = heightAt P j} :=
    Equiv.subtypeEquivRight (fun M => by
      constructor
      · intro h r hr
        rw [← height_at_trace M r hr, h]
      · intro hh
        apply Subtype.ext
        funext j
        apply Fin.ext
        have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
        have he := hh j.val hj
        simpa [heightAt,heightTrace,hj] using he)
  exact (Fintype.card_congr e).trans
    (matching_height_histogram n (heightAt P) (height_at_zero P) (height_at_last P) (height_at_step P))
theorem sum_matching_trace {n : ℕ} {R : Type*} [AddCommMonoid R] (f : HeightPath n → R) :
    (∑ M : Matching n, f (heightTrace M)) = ∑ P : HeightPath n, (pathWeight P) • f P := by
  calc
    _ = ∑ z : (Σ P : HeightPath n, {M : Matching n // heightTrace M = P}), f (heightTrace z.2.val) :=
      (Fintype.sum_equiv (Equiv.sigmaFiberEquiv heightTrace) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro P _
      have hs : ∑ M : {M : Matching n // heightTrace M = P}, f (heightTrace M.val) =
          ∑ _M : {M : Matching n // heightTrace M = P}, f P := by
        apply Finset.sum_congr rfl
        intro M _
        rw [M.prop]
      rw [hs, Finset.sum_const, Finset.card_univ, trace_card]
def pathHeightSum {n : ℕ} (P : HeightPath n) : ℕ := ∑ r ∈ Finset.range n, heightAt P (r+1)
theorem al_add_pathHeightSum {n : ℕ} (M : Matching n) :
    al M + pathHeightSum (heightTrace M) = n.choose 2 := by
  rw [pathHeightSum, ← al_add_sum_heights M]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  exact height_at_trace M (r+1) (Finset.mem_range.mp hr)
def pathMark {n : ℕ} (P : HeightPath n) (j : ℕ) : ℚ :=
  2*(heightAt P (j+1) : ℚ) - (heightAt P j : ℚ) - (heightAt P (j+2) : ℚ)
theorem openerDiff_eq_pathMark {n : ℕ} (M : Matching n) (j : ℕ) (hj : j+1 < n) :
    (openerCount M j : ℚ) - (openerCount M (j+1) : ℚ) = pathMark (heightTrace M) j := by
  have h0 : (openerCount M j : ℚ) + (heightAfter M j : ℚ) = (heightAfter M (j+1) : ℚ)+1 := by
    exact_mod_cast openerCount_height M j (by omega)
  have h1 : (openerCount M (j+1) : ℚ) + (heightAfter M (j+1) : ℚ) =
      (heightAfter M (j+2) : ℚ)+1 := by exact_mod_cast openerCount_height M (j+1) hj
  simp only [pathMark, height_at_trace M j (by omega), height_at_trace M (j+1) hj.le,
    height_at_trace M (j+2) (by omega)]
  linarith
def markerPoly (n j : ℕ) : Polynomial ℚ :=
  ∑ P : HeightPath n, Polynomial.monomial (pathHeightSum P) ((pathWeight P : ℚ)*pathMark P j)
theorem markerPoly_coeff (n j a : ℕ) (hj : j+1 < n) (ha : a ≤ n.choose 2) :
    (markerPoly n j).coeff (n.choose 2-a) =
      (openerMass n a j : ℚ) - (openerMass n a (j+1) : ℚ) := by
  let D := n.choose 2-a
  let F : HeightPath n → ℚ := fun P => if pathHeightSum P = D then pathMark P j else 0
  calc
    _ = ∑ P : HeightPath n, pathWeight P • F P := by
      simp only [markerPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, F, D,
        nsmul_eq_mul, mul_ite, mul_zero]
    _ = ∑ M : Matching n, F (heightTrace M) := (sum_matching_trace F).symm
    _ = ∑ M ∈ scoreFiber n a, ((openerCount M j : ℚ) - (openerCount M (j+1) : ℚ)) := by
      rw [scoreFiber, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro M _
      have hh := al_add_pathHeightSum M
      have he : pathHeightSum (heightTrace M) = D ↔ al M = a := by dsimp [D]; omega
      simp only [F, he, openerDiff_eq_pathMark M j hj]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, openerMass, Nat.cast_sum]
theorem openerMass_decreases_of_marker_nonneg (n a : ℕ)
    (H : ∀ j, j+1<n → ∀ k, 0 ≤ (markerPoly n j).coeff k) :
    ∀ j < n, openerMass n a (j+1) ≤ openerMass n a j := by
  intro j hj
  by_cases h : j+1<n
  · by_cases ha : a ≤ n.choose 2
    · have hm := H j h (n.choose 2-a)
      rw [markerPoly_coeff n j a h ha, sub_nonneg] at hm
      exact_mod_cast hm
    · have he : scoreCount n a = 0 := by
        rw [scoreCount_eq_histogram, MO155531ScanDP.no_scores_above _ _ (by omega)]
      have hε : scoreFiber n a = ∅ := Finset.card_eq_zero.mp he
      simp [openerMass, hε]
  · have he : n ≤ j+1 := by omega
    simp [openerMass_zero n a (j+1) he]
theorem gapLaw_decreases_of_marker_nonneg (n a : ℕ)
    (H : ∀ j, j+1<n → ∀ k, 0 ≤ (markerPoly n j).coeff k) :
    ∀ j<n, gapLaw n a (j+1) ≤ gapLaw n a j :=
  gapLaw_decreases n a (openerMass_decreases_of_marker_nonneg n a H)
end
end OMA.S_mo_155531.Marked
end OMA155531Flat_0061

section OMA155531Flat_0062
namespace OMA.S_mo_155531.Assembly
open scoped BigOperators Classical
open Finset Marked
open MO155531.PathTransfer MO155531.MarkedHeight
noncomputable section
private abbrev Closed (n : ℕ) := ↥(closedProfiles (n+1) n 0 0)
private def withoutStart {n : ℕ} (P : HeightPath n) : Profile (n+1) n :=
  fun r => P.val r.succ
private theorem height_withoutStart {n : ℕ} (P : HeightPath n) (r : ℕ) :
    height 0 (withoutStart P) r = heightAt P r := by
  cases r with
  | zero => simp [height_at_zero]
  | succ j =>
    by_cases hj : j < n
    · have h : j+1 ≤ n := Nat.succ_le_of_lt hj
      simp only [height,dif_pos hj,heightAt,dif_pos h,withoutStart]
      rfl
    · have h : ¬j+1 ≤ n := by omega
      simp only [height,dif_neg hj,heightAt,dif_neg h]
private def toClosed {n : ℕ} (P : HeightPath n) : Closed n :=
  ⟨withoutStart P,by
    simp only [closedProfiles,mem_filter,mem_univ,true_and]
    exact ⟨fun j hj => by
      simp only [height_withoutStart]
      exact height_at_step P j hj,
      (height_withoutStart P n).trans (height_at_last P)⟩⟩
private def withStart {n : ℕ} (p : Profile (n+1) n) : Fin (n+1) → Fin (n+1) :=
  Fin.cons (α := fun _ : Fin (n+1) => Fin (n+1)) 0 p
private theorem val_withStart {n : ℕ} (p : Profile (n+1) n) (r : Fin (n+1)) :
    (withStart p r).val = height 0 p r.val := by
  refine Fin.cases ?_ (fun j => ?_) r
  · rfl
  · simp [withStart,height,j.isLt]
private def fromClosed {n : ℕ} (p : Closed n) : HeightPath n :=
  ⟨withStart p.val,by
    have hp := p.prop
    simp only [closedProfiles,mem_filter,mem_univ,true_and] at hp
    refine ⟨rfl,?_,?_⟩
    · apply Fin.ext
      rw [val_withStart]
      exact hp.2
    · intro j
      simp only [val_withStart]
      exact hp.1 j.val j.isLt⟩
def heightPathEquiv (n : ℕ) : HeightPath n ≃ Closed n where
  toFun := toClosed
  invFun := fromClosed
  left_inv P := by
    apply Subtype.ext
    funext r
    refine Fin.cases ?_ (fun j => ?_) r
    · exact P.prop.1.symm
    · change withStart (withoutStart P) j.succ = P.val j.succ
      simp [withStart,withoutStart]
  right_inv p := by
    apply Subtype.ext
    funext r
    change withStart p.val r.succ = p.val r
    simp [withStart]
theorem height_heightPathEquiv {n : ℕ} (P : HeightPath n) (r : ℕ) :
    height 0 ((heightPathEquiv n) P).val r = heightAt P r :=
  height_withoutStart P r
theorem markerPoly_eq_closedProfiles (n j : ℕ) (hj : j+2 ≤ n) :
    markerPoly n j = ∑ p ∈ closedProfiles (n+1) n 0 0,
      ((gap (height 0 p) j : Poly) - (gap (height 0 p) (j+1) : Poly)) *
        closingWeight (height 0 p) n := by
  let F : Profile (n+1) n → Poly := fun p =>
      ((gap (height 0 p) j : Poly) - (gap (height 0 p) (j+1) : Poly)) * closingWeight (height 0 p) n
  unfold markerPoly
  calc
    _ = ∑ p : Closed n, F p.val := by
      apply Fintype.sum_equiv (heightPathEquiv n)
      intro P
      let p := (heightPathEquiv n P).val
      have hp : height 0 p = heightAt P := funext (height_heightPathEquiv P)
      let h := heightAt P
      have h₀ : h j ≤ h (j+1)+1 := height_at_step P j (by omega)
      have h₁ : h (j+1) ≤ h (j+2)+1 := height_at_step P (j+1) (by omega)
      have hg : (gap h j : ℚ) - (gap h (j+1) : ℚ) = pathMark P j :=
        adjacent_gap_difference h j h₀ h₁
      have hc : (gap h j : Poly) - (gap h (j+1) : Poly) = Polynomial.C (pathMark P j) := by
        rw [← hg, map_sub]
        simp
      change _ = F p
      simp only [F,hp]
      change _ = ((gap h j : Poly) - (gap h (j+1) : Poly)) * closingWeight h n
      rw [hc,closingWeight_eq,Polynomial.C_mul_monomial]
      simp [pathHeightSum,pathWeight,pathDefect,pathMultiplicity,h,mul_comm]
    _ = _ := sum_coe_sort _ F
def transferMoment (n k : ℕ) : Poly :=
  ∑ h ∈ range (n+1), (h : Poly) *
    MO155531.TransferTwo.iterColumn (n+1)
      (MO155531.TransferTwo.transfer MO155531.TransferTwo.matchingWeight)
      (MO155531.TransferBoundary.basisColumn h) k 0 *
    MO155531.TransferTwo.iterColumn (n+1)
      (MO155531.TransferTwo.transfer MO155531.TransferTwo.matchingWeight)
      (MO155531.TransferBoundary.basisColumn 0) (n-k) h
theorem markerPoly_eq_transferMoment (n j : ℕ) (hj : j+2 ≤ n) :
    markerPoly n j = 2*transferMoment n (j+1) - transferMoment n j -
      transferMoment n (j+2) := by
  rw [markerPoly_eq_closedProfiles n j hj]
  exact MO155531.ProfileCurvature.closedGapDifference n j hj
end
end OMA.S_mo_155531.Assembly
end OMA155531Flat_0062

section OMA155531Flat_0063
namespace MO155531.IntegerRepair
open Finset MO155531Repair
open scoped Classical BigOperators
noncomputable section
def IntCells (K : ℕ) (p : ℕ → ℤ) : Prop :=
  ∃ (I : Type) (S : Finset I) (t : I → Triple) (m : I → ℕ),
    (∀ i ∈ S, total (t i) = K) ∧ ∀ k, p k = ∑ i ∈ S, (m i : ℤ)*inc (t i) k
def cellHistogram {I : Type} (S : Finset I) (t : I → Triple) (m : I → ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ S, (m i : ℤ)*inc (t i) k
theorem IntCells.of_finset {I : Type} {K : ℕ} (S : Finset I) (t : I → Triple) (m : I → ℕ)
    (ht : ∀ i ∈ S, total (t i) = K) : IntCells K (cellHistogram S t m) :=
  ⟨I,S,t,m,ht,fun _ => rfl⟩
theorem IntCells.single {K : ℕ} (t : Triple) (m : ℕ) (ht : total t=K) :
    IntCells K (fun k => (m : ℤ)*inc t k) :=
  ⟨Unit,univ,fun _=>t,fun _=>m,fun _ _=>ht,fun k=>by simp⟩
theorem IntCells.add {K : ℕ} {p q : ℕ → ℤ} (hp : IntCells K p) (hq : IntCells K q) :
    IntCells K (p+q) := by
  obtain ⟨I,S,t,m,ht,hm⟩ := hp
  obtain ⟨J,T,u,f,hu,hf⟩ := hq
  let I₁ : I ↪ I ⊕ J := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let I₂ : J ↪ I ⊕ J := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
  have hd : Disjoint (S.map I₁) (T.map I₂) := by
    refine disjoint_left.mpr ?_
    intro b hb hc
    obtain ⟨_,_,rfl⟩ := mem_map.mp hb
    obtain ⟨_,_,h⟩ := mem_map.mp hc
    change Sum.inr _ = Sum.inl _ at h
    cases h
  refine ⟨I ⊕ J,(S.map I₁)∪(T.map I₂), Sum.elim t u, Sum.elim m f, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs | hs
    · obtain ⟨a,ha,haa⟩ := mem_map.mp hs
      rw [← haa]
      exact ht a ha
    · obtain ⟨a,ha,haa⟩ := mem_map.mp hs
      rw [← haa]
      exact hu a ha
  · intro k
    rw [sum_union hd, sum_map, sum_map]
    exact congrArg₂ (·+·) (hm k) (hf k)
private theorem valid_bounded (t : Triple) (K : ℕ) (ht : total t = K) : bounded t K := by
  unfold bounded total at *
  omega
theorem inc_zero_gt {W k : ℕ} {t : Triple} (ht : bounded t W) (hk : W < k) : inc t k = 0 := by
  obtain ⟨ha,hb,hc⟩ := ht
  unfold inc atom
  simp [show t.a ≠ k by omega,show t.b ≠ k by omega,show t.c ≠ k by omega]
theorem IntCells.mass_div {K : ℕ} {p : ℕ → ℤ} (hp : IntCells K p) :
    (3 : ℤ) ∣ ∑ k ∈ range (K+1), p k := by
  obtain ⟨I,S,t,m,ht,he⟩ := hp
  use ∑ i ∈ S, (m i : ℤ)
  calc
    _ = ∑ k ∈ range (K+1), ∑ i ∈ S, (m i : ℤ)*inc (t i) k :=
      sum_congr rfl fun k _ => he k
    _ = _ := by
      rw [sum_comm]
      have hc (i : I) (hi : i ∈ S) :
          (∑ k ∈ range (K+1), (m i : ℤ)*inc (t i) k) = (m i : ℤ)*3 := by
        rw [← mul_sum, inc_sum _ _ (valid_bounded _ _ (ht i hi))]
      rw [sum_congr rfl hc, ← sum_mul, mul_comm]
private theorem designated_valid_pair {K i : ℕ} (hK : 780 ≤ K) (hi : i ∈ edges (K-8)) :
    (bounded (left K ((K-9)/2) i) (K-8) ∧ total (left K ((K-9)/2) i)=K) ∧
    (bounded (right K ((K-9)/2) i) (K-8) ∧ total (right K ((K-9)/2) i)=K) := by
  have h := valid_designated K i hK hi
  tauto
theorem reserve_intCells (K : ℕ) (hK : 780 ≤ K) (p m : ℕ → ℕ) :
    IntCells K (reserveHistogram K (K-8) ((K-9)/2) p m) := by
  let j := (K-9)/2
  let S := edges (K-8)
  have hp := IntCells.of_finset S (left K j) p (fun i hi => (designated_valid_pair hK hi).1.2)
  have hm := IntCells.of_finset S (right K j) m (fun i hi => (designated_valid_pair hK hi).2.2)
  have he : reserveHistogram K (K-8) j p m =
      cellHistogram S (left K j) p + cellHistogram S (right K j) m := by
    funext k
    simp only [reserveHistogram,cellHistogram,Pi.add_apply,sum_add_distrib,S]
  rw [he]
  exact hp.add hm
theorem reserve_zero_gt (K : ℕ) (hK : 780 ≤ K) (p m : ℕ → ℕ) {k : ℕ} (hk : K-8 < k) :
    reserveHistogram K (K-8) ((K-9)/2) p m k = 0 := by
  unfold reserveHistogram
  apply sum_eq_zero
  intro i hi
  have h := designated_valid_pair hK hi
  simp [inc_zero_gt h.1.1 hk,inc_zero_gt h.2.1 hk]
def R (K : ℕ) : ℕ := 8*(3*(K+1)+40)
def frozenReserve (K : ℕ) : ℕ → ℤ :=
  reserveHistogram K (K-8) ((K-9)/2) (fun _=>R K) (fun _=>R K)
theorem highCell_valid (K : ℕ) (hK : 780 ≤ K) (h : HCell) (hh : h ∈ highSupport) :
    total (highCell K h) = K := by
  have hlow := (mem_filter.mp hh).2
  have hr := h.1.isLt
  simp only [highCell,total]
  omega
theorem highInc_hi (K : ℕ) (hK : 780 ≤ K) (h : HCell) (s : Fin 8) :
    inc (highCell K h) (K-s.val) = if h.1=s then 1 else 0 := by
  have ha := h.1.isLt
  have hb := h.2.isLt
  have hs := s.isLt
  have he : K-h.1.val=K-s.val ↔ h.1=s := by
    constructor
    · intro he
      apply Fin.ext
      omega
    · intro he
      rw [he]
  simp only [highCell,inc,atom,he,show h.2.val ≠ K-s.val by omega,
    show h.1.val-h.2.val ≠ K-s.val by omega,if_false,zero_add]
theorem highInc_lo (K : ℕ) (hK : 780 ≤ K) (h : HCell) {k : ℕ} (hk : k ≤ K-8) :
    (inc (highCell K h) k : ℚ) = lowInc h k := by
  have ha := h.1.isLt
  have hthird : K-h.1.val ≠ k := by omega
  by_cases h₁ : h.2.val = k <;> by_cases h₂ : h.1.val-h.2.val = k <;>
    simp [inc,highCell,lowInc,atom,hthird,h₁,h₂]
structure SplitReal (K : ℕ) (p : ℕ → ℚ) : Prop where
  present : ∃ (I : Type) (S : Finset I) (t : I → Triple) (f : I → ℚ) (F : HCell → ℚ),
    (∀ i ∈ S,bounded (t i) (K-8) ∧ total (t i)=K) ∧
    (∀ i ∈ S,0 ≤ f i) ∧ (∀ h ∈ highSupport,0 ≤ F h) ∧
    ∀ k, p k = (∑ i ∈ S, f i * (inc (t i) k : ℚ)) +
      ∑ h ∈ highSupport, F h * (inc (highCell K h) k : ℚ)
private theorem sum_low_only (K W : ℕ) (h : W ≤ K) (v : ℕ → ℤ)
    (hv : ∀ k,W < k → k ≤ K → v k = 0) :
    ∑ k ∈ range (W+1), v k = ∑ k ∈ range (K+1), v k := by
  refine sum_subset (range_mono (by omega)) ?_
  intro k hk hkw
  simp only [mem_range] at hk hkw
  exact hv k (by omega) (by omega)
private theorem low_compress {I : Type} (K : ℕ) (hK : 780 ≤ K)
    (S : Finset I) (t : I → Triple) (f : I → ℚ) (hf : ∀ i ∈ S,0≤f i)
    (ht : ∀ i ∈ S,bounded (t i) (K-8) ∧ total (t i)=K) :
    ∃ (T : Finset (Fin (K-8+1) → ℚ)) (u : (Fin (K-8+1) → ℚ) → Triple)
      (g : (Fin (K-8+1) → ℚ) → ℚ),
    (∀ x ∈ T,bounded (u x) (K-8) ∧ total (u x)=K) ∧
    (∀ x ∈ T,0≤g x) ∧ T.card ≤ K+1 ∧
    ∀ k ≤ K-8, (∑ x ∈ T, g x * (inc (u x) k : ℚ)) =
                ∑ i ∈ S, f i * (inc (t i) k : ℚ) := by
  let v : ↥S → Fin (K-8+1) → ℚ := fun i k => (inc (t i.val) k.val : ℚ)
  obtain ⟨T,hT,hcard,g,hg,he⟩ := sparseConic (univ : Finset ↥S) v (fun i=>f i.val)
    (fun i _=>hf i.val i.prop)
  let idx (x : Fin (K-8+1) → ℚ) (hx : x∈T) : ↥S :=
    (hT (show x∈(↑T : Set (Fin (K-8+1)→ℚ)) from hx)).choose
  have hidx (x : Fin (K-8+1) → ℚ) (hx:x∈T) : v (idx x hx)=x :=
    (hT (show x∈(↑T : Set (Fin (K-8+1)→ℚ)) from hx)).choose_spec
  let u (x : Fin (K-8+1) → ℚ) : Triple :=
    if hx:x∈T then t (idx x hx).val else balanced K
  have hu (x : Fin (K-8+1) → ℚ) (hx:x∈T) : u x=t (idx x hx).val := dif_pos hx
  refine ⟨T,u,g,fun x hx => hu x hx ▸ ht (idx x hx).val (idx x hx).prop,hg,?_ ,?_⟩
  · rw [Fintype.card_fin] at hcard
    omega
  · intro k hk
    let j : Fin (K-8+1) := ⟨k,by omega⟩
    have hh := congrFun he j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v] at hh
    have hcoe := sum_coe_sort S (fun i : I => f i*(inc (t i) k : ℚ))
    change (∑ x ∈ T, g x*x j) = ∑ i : ↥S, (fun i : I => f i*(inc (t i) k : ℚ)) i.val at hh
    rw [hcoe] at hh
    rw [← hh]
    apply sum_congr rfl
    intro x hx
    have hw := congrFun (hidx x hx) j
    rw [hu x hx]
    exact congrArg (fun c : ℚ=>g x*c) hw
end
end MO155531.IntegerRepair
namespace MO155531.IntegerRepair
open Finset MO155531Repair
open scoped Classical BigOperators
noncomputable section
private theorem cellHistogram_zero {I : Type} {S : Finset I} {t : I → Triple} (m : I → ℕ)
    (W : ℕ) (ht : ∀ i ∈ S,bounded (t i) W) {k : ℕ} (hk : W < k) :
    cellHistogram S t m k = 0 := by
  unfold cellHistogram
  apply sum_eq_zero
  intro i hi
  rw [inc_zero_gt (ht i hi) hk,mul_zero]
theorem splitReal_to_intCells (K : ℕ) (hK : 780 ≤ K) (p : ℕ → ℕ)
    (hp : ∀ k > K, p k = 0) (hdiv : 3 ∣ ∑ k ∈ range (K+1), p k)
    (h : SplitReal K (fun k => (p k : ℚ) - (frozenReserve K k : ℚ))) :
    IntCells K (fun k => (p k : ℤ)) := by
  obtain ⟨I,S,t,f,F,ht,hf,hF,hEq⟩ := h.present
  let W := K-8
  have hN (s : Fin 8) :
      ∑ h ∈ highSupport with h.1=s, F h = ((p (K-s.val) : ℤ) : ℚ) := by
    have hs := s.isLt
    have hk : K-8 < K-s.val := by omega
    have hL : (∑ i ∈ S, f i * (inc (t i) (K-s.val) : ℚ)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [inc_zero_gt (ht i hi).1 hk, Int.cast_zero, mul_zero]
    have he := hEq (K-s.val)
    simp only [frozenReserve, reserve_zero_gt K hK _ _ hk, Int.cast_zero, sub_zero,
      hL, zero_add, highInc_hi K hK, Int.cast_ite, Int.cast_one, mul_ite,
      mul_one,mul_zero, ← sum_filter] at he
    exact he.symm
  obtain ⟨G,hG,hGS,hE⟩ := round_high K hK F (fun s => (p (K-s.val):ℤ)) hF hN
  let e : ℕ → ℚ := fun k => ∑ h ∈ highSupport, (F h - (G h : ℚ))*lowInc h k
  change (∑ k ∈ range (W+1), e k) = 0 ∧
    (∑ k ∈ range (W+1), (k : ℚ)*e k) = 0 ∧
    (∑ k ∈ range (W+1), |e k|) ≤ 40 at hE
  obtain ⟨T,u,g,hu,hg,hTc,hComp⟩ := low_compress K hK S t f hf ht
  let mL : (Fin (W+1)→ℚ) → ℕ := fun x => (⌊g x⌋ : ℤ).toNat
  let mH : HCell → ℕ := fun h => (G h).toNat
  let L := cellHistogram T u mL
  let H := cellHistogram highSupport (highCell K) mH
  let w : ℕ → ℤ := fun k => (p k : ℤ) - frozenReserve K k - L k - H k
  have hLI : IntCells K L := IntCells.of_finset T u mL (fun i hi=>(hu i hi).2)
  have hHI : IntCells K H := IntCells.of_finset highSupport (highCell K) mH (highCell_valid K hK)
  have hR : IntCells K (frozenReserve K) := reserve_intCells K hK _ _
  have hHHi (s : Fin 8) : H (K-s.val) = (p (K-s.val) : ℤ) := by
    calc
      _ = ∑ h ∈ highSupport, G h * (if h.1=s then 1 else 0) := by
        dsimp [H,cellHistogram,mH]
        apply sum_congr rfl
        intro h hh
        rw [Int.toNat_of_nonneg (hG h hh), highInc_hi K hK]
      _ = _ := by simpa only [mul_ite,mul_one,mul_zero,← sum_filter] using hGS s
  have hW (k : ℕ) (hk : W < k) : w k = 0 := by
    have hL : L k = 0 := cellHistogram_zero mL W (fun i hi => (hu i hi).1) hk
    have hRk : frozenReserve K k=0 := reserve_zero_gt K hK _ _ hk
    have hH : H k = (p k : ℤ) := by
      by_cases hKk : k ≤ K
      · let s : Fin 8 := ⟨K-k,by dsimp [W] at hk; omega⟩
        have hs : K-s.val=k := by dsimp [s]; omega
        simpa only [hs] using hHHi s
      · have hh : H k = 0 := cellHistogram_zero mH K
          (fun i hi => valid_bounded _ _ (highCell_valid K hK i hi)) (by omega)
        simp only [hh,hp k (by omega),Nat.cast_zero]
    simp [w,hL,hRk,hH]
  have hwDiv : (3 : ℤ) ∣ prefixWeight w (W+1) := by
    unfold prefixWeight
    rw [sum_low_only K W (by dsimp [W]; omega) w (fun k hi _=>hW k hi)]
    have hh : (3 : ℤ) ∣ ∑ k ∈ range (K+1), (p k : ℤ) := by exact_mod_cast hdiv
    simp only [w,sum_sub_distrib]
    exact dvd_sub (dvd_sub (dvd_sub hh hR.mass_div) hLI.mass_div) hHI.mass_div
  have hwEq (k : ℕ) (hk : k ≤ W) : (w k : ℚ) =
      (∑ x ∈ T, Int.fract (g x) * (inc (u x) k : ℚ)) + e k := by
    have hLR : (L k : ℚ) + (∑ x ∈ T, Int.fract (g x) * (inc (u x) k : ℚ)) =
        ∑ x ∈ T, g x * (inc (u x) k : ℚ) := by
      simp only [L,cellHistogram,Int.cast_sum,Int.cast_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      have he : (mL x : ℤ) = ⌊g x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hg x hx))
      rw [he,← add_mul,Int.floor_add_fract]
    have hHR : (H k : ℚ) + e k = ∑ h ∈ highSupport,F h*(inc (highCell K h) k : ℚ) := by
      simp only [H,cellHistogram,e,Int.cast_sum,Int.cast_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro h hh
      have he : (mH h : ℤ) = G h := Int.toNat_of_nonneg (hG h hh)
      rw [he,highInc_lo K hK h hk]
      ring
    simp only [w,Int.cast_sub,Int.cast_natCast]
    linarith only [hEq k,hComp k hk,hLR,hHR]
  obtain ⟨q,P,M,hfix⟩ := finish_integer_lift K hK u T g w e hu hTc hwDiv
    hE.1 hE.2.1 hE.2.2 hwEq
  let RH := reserveHistogram K W ((K-9)/2) P M
  let B : ℕ → ℤ := fun k => (q : ℤ)*inc (balanced K) k
  have hRI : IntCells K RH := reserve_intCells K hK P M
  have hBI : IntCells K B := IntCells.single _ _ (balanced_valid K hK).2
  have hFinal : (fun k => (p k : ℤ)) = ((RH+B)+L)+H := by
    funext k
    change (p k : ℤ) = (RH k + B k) + L k + H k
    by_cases hk : k ≤ W
    · have h1 := hfix k hk
      change RH k + B k = frozenReserve K k + w k at h1
      rw [h1]
      dsimp [w]
      ring
    · have hR0 : RH k = 0 := reserve_zero_gt K hK P M (by omega)
      have hB0 : B k = 0 := by simp [B,inc_zero_gt (balanced_valid K hK).1 (by omega : K-8 < k)]
      have hR0' : frozenReserve K k=0 := reserve_zero_gt K hK _ _ (by omega)
      have h0 := hW k (by omega)
      simp only [hR0,hB0,zero_add]
      simp only [w,hR0',sub_zero] at h0
      omega
  rw [hFinal]
  exact ((hRI.add hBI).add hLI).add hHI
end
end MO155531.IntegerRepair
namespace MO155531.IntegerRepair
open Finset MO155531Repair MO155531.Pebody MO155531.TaggedAdvance
open MO155531.TaggedGrowth MO155531.TaggedPresentation
open scoped Classical BigOperators
noncomputable section
theorem splitReal_of_present (K : ℕ) (hK : 780 ≤ K) (p : Row)
    (h : Present K p) : SplitReal K p := by
  obtain ⟨I,fI,s,w,hw,hsorted,hp⟩ := h
  let := fI
  let L := (univ : Finset I).filter fun i => (s i).c ≤ K-8
  let U := (univ : Finset I).filter fun i => K-8 < (s i).c
  let t : I → Triple := fun i => asTriple (s i)
  have ht (i : I) : total (t i)=K := (s i).valid
  have hc (i : I) (hi : K-8 < (s i).c) :
      ∃ y ∈ highSupport, highCell K y = t i :=
    high_classification K hK (t i) (hsorted i) (ht i) hi
  let classify (i : I) : HCell :=
    if hi : K-8 < (s i).c then (hc i hi).choose else (0,0)
  have hcl (i : I) (hi : i∈U) : classify i ∈ highSupport ∧ highCell K (classify i) = t i := by
    have hh : K-8 < (s i).c := (mem_filter.mp hi).2
    simp only [classify,dif_pos hh]
    exact (hc i hh).choose_spec
  let F (y : HCell) : ℚ := ∑ i ∈ U with classify i=y, w i
  refine ⟨I,L,t,w,F,?_,fun i _=>hw i,fun y _=>sum_nonneg (fun i _=>hw i),?_⟩
  · intro i hi
    have hhi : (s i).c ≤ K-8 := (mem_filter.mp hi).2
    have hsort := hsorted i
    exact ⟨⟨hsort.1.trans (hsort.2.trans hhi),hsort.2.trans hhi,hhi⟩,ht i⟩
  · intro k
    have he := congrFun hp k
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,row_inc] at he
    have hsplit : (∑ i ∈ L,w i*(inc (t i) k : ℚ)) +
        (∑ i ∈ U,w i*(inc (t i) k : ℚ)) = ∑ i : I,w i*(inc (t i) k : ℚ) := by
      have hz := sum_filter_add_sum_filter_not (s := (univ : Finset I))
        (p := fun i => (s i).c ≤ K-8) (f := fun i => w i*(inc (t i) k : ℚ))
      simpa only [not_le] using hz
    change p k = ∑ i : I,w i*(inc (t i) k : ℚ) at he
    rw [he,← hsplit]
    congr 1
    calc
      _ = ∑ y ∈ highSupport, ∑ i ∈ U with classify i=y, w i*(inc (t i) k : ℚ) :=
        (sum_fiberwise_of_maps_to (fun i hi => (hcl i hi).1) _).symm
      _ = _ := by
        apply sum_congr rfl
        intro y hy
        simp only [F,sum_mul]
        apply sum_congr rfl
        intro i hi
        obtain ⟨hiU,hiy⟩ := mem_filter.mp hi
        have ha := (hcl i hiU).2
        rw [hiy] at ha
        rw [ha]
theorem splitReal_of_coupled (K : ℕ) (hK : 780 ≤ K) (p : Row)
    (h : HistogramCoupled K p) : SplitReal K p :=
  splitReal_of_present K hK p (histogram_present h)
end
end MO155531.IntegerRepair
end OMA155531Flat_0063

section OMA155531Flat_0064
namespace OMA.S_mo_155531.Assembly
open scoped BigOperators Classical
open Marked MO155531.Pebody MO155531.TaggedAdvance MO155531.TaggedGrowth
open Finset
noncomputable section
def stockHistogram (n : ℕ) : Row := fun a => (scoreCount n a : ℚ)
def stockRaw (n a : ℕ) : Row := fun j => (2*(n : ℚ)+1)*gapLaw n a j
def TransferNonnegative : Prop :=
  ∀ n j, j+1<n → ∀ k, 0 ≤ (markerPoly n j).coeff k
theorem every_score_attained (n a : ℕ) (ha : a ≤ n.choose 2) : 0 < scoreCount n a := by
  induction n generalizing a with
  | zero =>
    have h0 : a = 0 := by simpa using ha
    rw [h0, scoreCount_eq_histogram]
    decide
  | succ n ih =>
    let b := min a (n.choose 2)
    let j := a - b
    have hb : b ≤ n.choose 2 := min_le_right ..
    have hba : b ≤ a := min_le_left ..
    have hj : j ≤ n := by
      have h := K_succ n
      change (n+1).choose 2 = n.choose 2+n at h
      rcases le_total a (n.choose 2) with H | H
      · simp [j,b,min_eq_left H]
      · simp only [j,b,min_eq_right H]
        omega
    have hbj : b+j = a := Nat.add_sub_of_le hba
    have hin : 0 < incrementMass n b j := by
      rw [incrementMass_eq, if_pos hj]
      exact Nat.lt_add_right _ (ih b hb)
    have hb' : b ∈ range (n.choose 2+1) := mem_range.mpr (Nat.succ_le_succ hb)
    have hj' : j ∈ range (n+1) := mem_range.mpr (Nat.succ_le_succ hj)
    rw [child_frequency]
    apply lt_of_lt_of_le hin
    have ih1 : incrementMass n b j ≤ ∑ d ∈ range (n+1),
        if b+d = a then incrementMass n b d else 0 := by
      simpa only [hbj, if_true] using
        (single_le_sum (f := fun d => if b+d = a then incrementMass n b d else 0)
          (fun _ _ => Nat.zero_le _) hj')
    exact ih1.trans
      (single_le_sum (f := fun e => ∑ d ∈ range (n+1),
        if e+d = a then incrementMass n e d else 0) (fun _ _ => Nat.zero_le _) hb')
theorem stockRaw_isRow (H : TransferNonnegative) (n a : ℕ) : IsRow n (stockRaw n a) := by
  have h0 (j : ℕ) : 0 ≤ stockRaw n a j :=
    mul_nonneg (by positivity) (gapLaw_nonneg n a j)
  have he (j : ℕ) (hj : n < j) : stockRaw n a j = 0 := by
    simp [stockRaw, gapLaw_zero _ _ _ hj]
  refine ⟨h0, antitone_nat_of_succ_le ?_, he⟩
  intro j
  by_cases hj : j < n
  · exact mul_le_mul_of_nonneg_left (gapLaw_decreases_of_marker_nonneg n a (H n) j hj) (by positivity)
  · rw [he (j+1) (by omega)]
    exact h0 j
theorem stockRaw_mass (n a : ℕ) (ha : a ≤ n.choose 2) :
    mass (n+1) (stockRaw n a) = 2*(n : ℚ)+1 := by
  simp only [mass, stockRaw, ← mul_sum, sum_gapLaw n a (every_score_attained n a ha), mul_one]
theorem stockRaw_moment (n a : ℕ) (ha : a ≤ n.choose 2) :
    moment (n+1) (stockRaw n a) = ((n+1).choose 2 : ℚ) + a := by
  have hp : (0 : ℚ) < 2*(n : ℚ)+1 := by positivity
  calc
    _ = (2*(n : ℚ)+1)*(∑ j ∈ range (n+1), gapLaw n a j * (j : ℚ)) := by
      rw [moment, mul_sum]
      apply sum_congr rfl
      intro j _
      unfold stockRaw
      ring
    _ = _ := by
      rw [gapLaw_moment n a (every_score_attained n a ha)]
      field_simp
theorem stockRaw_balanced (H : TransferNonnegative) (n a b c : ℕ) (h : a+b+c=K n) :
    Balanced n (stockRaw n a) (stockRaw n b) (stockRaw n c) := by
  change a+b+c=n.choose 2 at h
  have ha : a ≤ n.choose 2 := by omega
  have hb : b ≤ n.choose 2 := by omega
  have hc : c ≤ n.choose 2 := by omega
  refine ⟨stockRaw_isRow H n a, stockRaw_isRow H n b, stockRaw_isRow H n c,
    (stockRaw_mass n a ha).trans (stockRaw_mass n b hb).symm,
    (stockRaw_mass n a ha).trans (stockRaw_mass n c hc).symm, ?_⟩
  rw [stockRaw_moment n a ha, stockRaw_moment n b hb, stockRaw_moment n c hc, stockRaw_mass n a ha]
  have hs : (a : ℚ)+(b : ℚ)+(c : ℚ) = (n.choose 2 : ℚ) := by exact_mod_cast h
  have hk := Nat.cast_choose_two ℚ n
  have hk' := Nat.cast_choose_two ℚ (n+1)
  push_cast at hk'
  nlinarith only [hs, hk, hk']
theorem stockRaw_baseline (n a j : ℕ) (ha : a ≤ n.choose 2) (hj : j ≤ n) :
    1 ≤ stockRaw n a j := by
  have he : (0 : ℚ) < 2*(n : ℚ)+1 := by positivity
  have hh := gapLaw_baseline n a j (every_score_attained n a ha) hj
  have ht := mul_le_mul_of_nonneg_left hh he.le
  have ho : (2*(n : ℚ)+1)*(1/(2*(n : ℚ)+1)) = 1 := by field_simp
  rwa [ho] at ht
theorem stockRaw_anchor (H : TransferNonnegative) (n a : ℕ) (ha : a ≤ n.choose 2) :
    ((n-2*a : ℕ) : ℚ) ≤ stockRaw n a 0 - stockRaw n a 1 := by
  have he : (0 : ℚ) < 2*(n : ℚ)+1 := by positivity
  by_cases ht : 2*a ≤ n
  · by_cases hn : 1 ≤ n
    · have h := gapLaw_anchor n a hn ht (every_score_attained n a ha)
      have hh := mul_le_mul_of_nonneg_left h he.le
      have h' : (2*(n : ℚ)+1)*(((n-2*a : ℕ) : ℚ)/(2*(n : ℚ)+1)) = ((n-2*a : ℕ) : ℚ) := by field_simp
      rw [mul_add,h'] at hh
      dsimp [stockRaw]
      linarith only [hh]
    · have hn0 : n-2*a=0 := by omega
      rw [hn0, Nat.cast_zero, sub_nonneg]
      exact (stockRaw_isRow H n a).decr (by decide : (0 : ℕ) ≤ 1)
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ 2*a), Nat.cast_zero, sub_nonneg]
    exact (stockRaw_isRow H n a).decr (by decide : (0 : ℕ) ≤ 1)
def stockStep (H : TransferNonnegative) (n : ℕ) : Step n :=
  ⟨stockRaw n, stockRaw_balanced H n, fun a ha j hj => stockRaw_baseline n a j ha hj, stockRaw_anchor H n⟩
private theorem sum_raw_hit (n a k : ℕ) :
    (∑ j ∈ range (n+1), if a+j=k then stockRaw n a j else 0) = shift a (stockRaw n a) k := by
  unfold shift
  by_cases hk : a ≤ k
  · rw [if_pos hk]
    let j := k-a
    by_cases hJ : j ≤ n
    · rw [sum_eq_single_of_mem j (by exact mem_range.mpr (Nat.succ_le_succ hJ))]
      · rw [if_pos (by dsimp [j]; omega)]
      · intro r _ hr
        have hv : a+r ≠ k := by intro H; apply hr; dsimp [j]; omega
        rw [if_neg hv]
    · have hj : n < k-a := by dsimp [j] at hJ; omega
      simp only [stockRaw, gapLaw_zero n a (k-a) hj, mul_zero]
      apply sum_eq_zero
      intro r hr
      have hr' := mem_range.mp hr
      have hv : a+r ≠ k := by omega
      rw [if_neg hv]
  · rw [if_neg hk]
    apply sum_eq_zero
    intro r _
    have hv : a+r ≠ k := by omega
    rw [if_neg hv]
theorem stock_advance (n : ℕ) :
    advance (K n) (stockRaw n) (stockHistogram n) = stockHistogram (n+1) := by
  funext k
  simp only [stockHistogram, advance, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, K]
  rw [child_frequency_law n k, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← sum_raw_hit, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : a+j=k <;> simp [hj, stockRaw] <;> ring
theorem stock_seed : stockHistogram 2 = tri 0 0 1 := by
  funext a
  unfold stockHistogram
  rw [scoreCount_eq_histogram]
  by_cases h0 : a=0
  · subst a
    norm_num [tri, MO155531.Pebody.atom, MO155531ScanDP.count]
  · by_cases h1 : a=1
    · subst a
      norm_num [tri, MO155531.Pebody.atom, MO155531ScanDP.count]
    · have hz : (2 : ℕ).choose 2 < a := by norm_num; omega
      rw [MO155531ScanDP.no_scores_above 2 a hz]
      simp [tri, MO155531.Pebody.atom, h0,h1]
end
end OMA.S_mo_155531.Assembly
namespace OMA.S_mo_155531.Assembly
open scoped BigOperators Classical
open Marked MO155531.Pebody MO155531.TaggedAdvance MO155531.TaggedGrowth
open Finset
noncomputable section
def GoalAt (n : ℕ) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset (Matching n)),
    ∀ O ∈ P.parts, O.card = 3 ∧ ∑ M ∈ O, al M = n.choose 2
def FiniteBranch : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 39 → GoalAt n
theorem scoreCount_card (n a : ℕ) : scoreCount n a = Fintype.card {M : Matching n // al M = a} := by
  rw [scoreCount_eq_histogram, matching_histogram]
theorem sum_scoreCount (n : ℕ) :
    ∑ a ∈ range (n.choose 2+1), scoreCount n a = Fintype.card (Matching n) := by
  have h := sum_fiberwise_of_maps_to
     (s := (univ : Finset (Matching n))) (t := range (n.choose 2+1))
     (g := fun M => al M) (fun M _ => mem_range.mpr (Nat.succ_le_succ (al_le M)))
     (fun _ => (1 : ℕ))
  simpa only [sum_const,nsmul_one,Nat.cast_id,card_univ,scoreCount,scoreFiber] using h
theorem matching_card_succ (n : ℕ) :
    Fintype.card (Matching (n+1)) = (2*n+1)*Fintype.card (Matching n) := by
  rw [Fintype.card_congr (insertEquiv n).symm, Fintype.card_sigma]
  simp
theorem three_dvd_matching_card (n : ℕ) (hn : 2 ≤ n) : 3 ∣ Fintype.card (Matching n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · obtain ⟨t,ht⟩ := ih h
      use (2*n+1)*t
      rw [matching_card_succ, ht]
      ring
    · have he : n+1 = 2 := by omega
      rw [he]
      rw [← sum_scoreCount]
      have htwo : (2 : ℕ).choose 2+1 = 2 := by decide
      rw [htwo]
      rw [sum_range_succ, sum_range_succ, sum_range_zero]
      simp only [zero_add, scoreCount_eq_histogram]
      decide
theorem three_dvd_score_mass (n : ℕ) (hn : 2 ≤ n) :
    3 ∣ ∑ a ∈ range (n.choose 2+1), scoreCount n a := by
  rw [sum_scoreCount]
  exact three_dvd_matching_card n hn
def cellSlots {K : ℕ} (c : Cell K) (i : Fin 3) : ℕ :=
  if i = 0 then c.a else if i = 1 then c.b else c.c
theorem cell_row_card {K : ℕ} (c : Cell K) (k : ℕ) :
    c.row k = (Fintype.card {i : Fin 3 // cellSlots c i = k} : ℚ) := by
  rw [Fintype.card_subtype, card_filter, Fin.sum_univ_three]
  unfold Cell.row tri
  simp only [Pi.add_apply, MO155531.Pebody.atom, cellSlots, if_true]
  push_cast [apply_ite]
  simp only [eq_comm]
  by_cases hc : k = c.c <;> by_cases hb : k = c.b <;> by_cases ha : k = c.a <;>
    simp [hc,hb,ha]
theorem partition_of_integer_cells {I : Type*} (n : ℕ)
    (S : Finset I) (c : I → Cell (K n)) (m : I → ℕ)
    (h : stockHistogram n = ∑ i ∈ S, (m i : ℚ) • (c i).row) : GoalAt n := by
  unfold GoalAt
  apply private_sparse_bridge n (fun i : ↥S => m i.val) (fun i j => cellSlots (c i.val) j)
  · intro i
    have hi := (c i.val).valid
    simp only [cellSlots, if_true, if_false, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    exact hi
  · intro k
    rw [← scoreCount_card]
    have hh := congrFun h k
    simp only [stockHistogram, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cell_row_card] at hh
    rw [← sum_coe_sort] at hh
    exact_mod_cast hh
def IntegralHistogram (K : ℕ) (p : Row) : Prop :=
  ∃ (S : Finset (Cell K)) (m : Cell K → ℕ), p = ∑ i ∈ S, (m i : ℚ) • i.row
theorem partition_of_integral_histogram (n : ℕ)
    (h : IntegralHistogram (K n) (stockHistogram n)) : GoalAt n := by
  obtain ⟨S,m,hm⟩ := h
  exact partition_of_integer_cells n S id m hm
end
end OMA.S_mo_155531.Assembly
namespace OMA.S_mo_155531.Assembly
open scoped BigOperators Classical
open Marked MO155531.Pebody MO155531.TaggedAdvance MO155531.TaggedGrowth
open MO155531.IntegerRepair MO155531.TaggedPresentation
open Finset
noncomputable section
theorem partition_of_intCells (n : ℕ)
    (h : IntCells (K n) (fun a => (scoreCount n a : ℤ))) : GoalAt n := by
  obtain ⟨I,S,t,m,ht,hEq⟩ := h
  let c (i : I) : Cell (K n) :=
    if hi : i ∈ S then ⟨(t i).a,(t i).b,(t i).c,ht i hi⟩
    else ⟨0,0,K n,by simp⟩
  apply partition_of_integer_cells n S c m
  funext k
  simp only [stockHistogram,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have he := congrArg (fun d : ℤ => (d : ℚ)) (hEq k)
  push_cast at he
  rw [he]
  apply sum_congr rfl
  intro i hi
  rw [row_inc]
  have hh : asTriple (c i) = t i := by
    simp only [c,dif_pos hi,asTriple]
  rw [hh]
theorem stock_partition_large (H : TransferNonnegative) (C : CouplingTheorem)
    (n : ℕ) (hn : 40 ≤ n) : GoalAt n := by
  have hK : 780 ≤ K n := MO155531.Reserve.K_ge n hn
  have hseed : stockHistogram 2 = MO155531.TaggedRetag.seed2.row := stock_seed
  have hr := MO155531.TaggedReserve.complete_reserve C (stockStep H) stockHistogram hseed
    (fun m _ => (stock_advance m).symm) n hn
  have hE : stockHistogram n - MO155531.TaggedReserve.reserveRow n =
      fun k => (scoreCount n k : ℚ) - (frozenReserve (K n) k : ℚ) := by
    funext k
    simp only [Pi.sub_apply, stockHistogram, MO155531.TaggedReserve.reserveRow_inc,
      frozenReserve, R, MO155531.TaggedReserve.R]
  rw [hE] at hr
  have h := splitReal_of_coupled (K n) hK _ hr
  apply partition_of_intCells n
  apply splitReal_to_intCells (K n) hK (scoreCount n) _ (three_dvd_score_mass n (by omega)) h
  intro k hk
  rw [scoreCount_eq_histogram, MO155531ScanDP.no_scores_above _ _ hk]
theorem registered_conditional (F : FiniteBranch) (H : TransferNonnegative)
    (C : CouplingTheorem) :
    ∀ n : ℕ, 2 ≤ n → ∃ P : Finpartition (Finset.univ : Finset (Matching n)),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ M ∈ O, al M = n.choose 2 := by
  intro n hn
  by_cases h : n ≤ 39
  · exact F n hn h
  · exact stock_partition_large H C n (by omega)
end
end OMA.S_mo_155531.Assembly
end OMA155531Flat_0064

section OMA155531Flat_0065
namespace OMA.S_mo_155531.Assembly
open scoped BigOperators
open MO155531.TransferTwo MO155531.ActualConjugation
theorem markerPoly_eq_gapChange (n j : ℕ) (hj : j+2 ≤ n) :
    Marked.markerPoly n j = gapChange n j :=
  markerPoly_eq_closedProfiles n j hj
def LeftHalfNonnegative : Prop :=
  ∀ n j, j+2 ≤ n → j < n-j-2 → NonnegCoeff (gapChange n j)
theorem transferNonnegative_of_left (L : LeftHalfNonnegative) : TransferNonnegative := by
  intro n j hj k
  have h : j+2 ≤ n := by omega
  rw [markerPoly_eq_gapChange n j h]
  by_cases hr : n-j-2 ≤ j
  · exact MO155531.ProfileMonotonicity.right_half n j h hr k
  · exact L n j h (by omega) k
theorem registered_from_left (F : FiniteBranch) (L : LeftHalfNonnegative) :
    ∀ n : ℕ, 2 ≤ n → ∃ P : Finpartition (Finset.univ : Finset (Matching n)),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ M ∈ O, al M = n.choose 2 :=
  registered_conditional F (transferNonnegative_of_left L) MO155531.Pebody.three_decreasing_marginals
end OMA.S_mo_155531.Assembly
end OMA155531Flat_0065

section OMA155531Flat_0066
namespace OMA.S_mo_155531.Assembly
open MO155531.TransferTwo MO155531.ActualConjugation
theorem strictLeft (n j : ℕ) (hj : j+2 ≤ n) (hleft : j < n-j-2) :
    NonnegCoeff (gapChange n j) := by
  let r := n-j-2
  let d := r-j
  have hn : n = j+r+2 := by dsimp [r]; omega
  have hd : r = j+d := by dsimp [d]; omega
  rw [gapChange_eq_curvature n j hj, ← factor_left n j r d hn hd]
  apply MO155531.LocalPositive.contract_local (n+1) j (by omega)
  intro i k hik hkn hk
  exact MO155531.LeftKernel.heightKernel_nonnegative (n+1) d i k hik (by omega)
end OMA.S_mo_155531.Assembly
end OMA155531Flat_0066

section OMA155531Flat_0067
theorem OMA.solution : type_of% @OMA.S_mo_155531.main :=
  OMA.S_mo_155531.Assembly.registered_from_left
    MO155531Finite.exact_finite_2_to_39
    OMA.S_mo_155531.Assembly.strictLeft
end OMA155531Flat_0067

