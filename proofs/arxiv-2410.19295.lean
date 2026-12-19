import OMAStatements.S_arxiv_2410_19295
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Problem: arxiv-2410.19295
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Route: council construction, mechanically combined and independently verified by this seat.
open OMA.S_arxiv_2410_19295
open scoped BigOperators

namespace GridDisproof

abbrev Bit := ZMod 2

theorem bit_add_self (x : Bit) : x + x = 0 := by
  rw [← two_mul]
  have h : (2 : Bit) = 0 := rfl
  rw [h, zero_mul]

theorem bit_add_eq_zero {x y : Bit} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + (y + y) := by rw [bit_add_self, add_zero]
      _ = y := by rw [← add_assoc, h, zero_add]
  · rintro rfl
    exact bit_add_self _

theorem bit_cancel {a b c d : Bit} (h : a + b + c + d = 0) :
    d = a + b + c := by
  exact ((bit_add_eq_zero).mp h).symm

def atVertex {V : Type} [DecidableEq V] (v w : V) (x : Bit) : Bit :=
  if v = w then x else 0

def bd {E V : Type} [Fintype E] [DecidableEq V] (a b : E → V)
    (z : E → Bit) (v : V) : Bit :=
  ∑ e, (atVertex (a e) v (z e) + atVertex (b e) v (z e))

theorem bd_add {E V : Type} [Fintype E] [DecidableEq V] (a b : E → V)
    (z w : E → Bit) (v : V) :
    bd a b (z + w) v = bd a b z v + bd a b w v := by
  classical
  rw [bd, bd, bd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply, atVertex]
  split_ifs <;> abel

theorem bd_zero {E V : Type} [Fintype E] [DecidableEq V] (a b : E → V) (v : V) :
    bd a b 0 v = 0 := by
  simp [bd, atVertex]

theorem bd_single {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (a b : E → V) (e : E) (x : Bit) (v : V) :
    bd a b (fun f => if f = e then x else 0) v =
      atVertex (a e) v x + atVertex (b e) v x := by
  rw [bd]
  trans ∑ f, if f = e then atVertex (a f) v x + atVertex (b f) v x else 0
  · apply Finset.sum_congr rfl
    intro f _
    by_cases h : f = e <;> simp [h, atVertex]
  · simp

abbrev Vert (m : ℕ) := Fin (m+1) × Fin (m+1)
abbrev Hor (m : ℕ) := Fin m × Fin (m+1)
abbrev Ver (m : ℕ) := Fin (m+1) × Fin m
abbrev Edge (m : ℕ) := Hor m ⊕ Ver m
abbrev Face (m : ℕ) := Option (Fin m × Fin m)

def lo {m : ℕ} : Edge m → Vert m
  | .inl (i, j) => (i.castSucc, j)
  | .inr (i, j) => (i, j.castSucc)

def hi {m : ℕ} : Edge m → Vert m
  | .inl (i, j) => (i.succ, j)
  | .inr (i, j) => (i, j.succ)

theorem grid_adj_values {m : ℕ} (u v : Fin m × Fin m) :
    (squareGrid m).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  simp only [squareGrid, SimpleGraph.fromRel_adj]
  constructor
  · tauto
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      omega
    · tauto

theorem grid_edges {m : ℕ} {u v : Vert m} (h : (squareGrid (m+1)).Adj u v) :
    ∃ e : Edge m, (lo e = u ∧ hi e = v) ∨ (lo e = v ∧ hi e = u) := by
  rcases (grid_adj_values u v).1 h with ⟨he, h|h⟩ | ⟨he, h|h⟩
  · have hb := v.2.isLt
    let i : Fin m := ⟨u.2.val, by omega⟩
    exact ⟨.inr (u.1, i), Or.inl ⟨rfl, Prod.ext he (Fin.ext h)⟩⟩
  · have hb := u.2.isLt
    let i : Fin m := ⟨v.2.val, by omega⟩
    exact ⟨.inr (v.1, i), Or.inr ⟨rfl, Prod.ext he.symm (Fin.ext h)⟩⟩
  · have hb := v.1.isLt
    let i : Fin m := ⟨u.1.val, by omega⟩
    exact ⟨.inl (i, u.2), Or.inl ⟨rfl, Prod.ext (Fin.ext h) he⟩⟩
  · have hb := u.1.isLt
    let i : Fin m := ⟨v.1.val, by omega⟩
    exact ⟨.inl (i, v.2), Or.inr ⟨rfl, Prod.ext (Fin.ext h) he.symm⟩⟩

def hExt {m : ℕ} (z : Edge m → Bit) (i j : ℕ) : Bit :=
  if h : i - 1 < m ∧ 0 < i ∧ j < m+1 then z (.inl (⟨i - 1, h.1⟩, ⟨j, h.2.2⟩)) else 0

def vExt {m : ℕ} (z : Edge m → Bit) (i j : ℕ) : Bit :=
  if h : i < m+1 ∧ j - 1 < m ∧ 0 < j then z (.inr (⟨i, h.1⟩, ⟨j - 1, h.2.1⟩)) else 0

theorem bd_grid {m : ℕ} (z : Edge m → Bit) (v : Vert m) :
    bd lo hi z v =
      hExt z v.1.val v.2.val + hExt z (v.1.val+1) v.2.val +
      vExt z v.1.val v.2.val + vExt z v.1.val (v.2.val+1) := by
  classical
  rw [bd, Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ e : Hor m, atVertex (lo (.inl e)) v (z (.inl e))) =
      hExt z (v.1.val+1) v.2.val := by
    by_cases hv : v.1.val < m
    · let e₀ : Hor m := (⟨v.1.val, hv⟩, v.2)
      have eqv (e : Hor m) : lo (Sum.inl e) = v ↔ e = e₀ := by
        simp only [lo, Prod.ext_iff]
        exact and_congr_left' (by simp [e₀, Fin.ext_iff])
      simp [atVertex, eqv, e₀, hExt, hv, v.2.isLt]
    · have ne (e : Hor m) : lo (Sum.inl e) ≠ v := by
        intro he
        have := congrArg (fun a : Vert m => a.1.val) he
        change e.1.val = v.1.val at this
        exact hv (this ▸ e.1.isLt)
      simp [atVertex, ne, hExt, hv]
  have h2 : (∑ e : Hor m, atVertex (hi (.inl e)) v (z (.inl e))) =
      hExt z v.1.val v.2.val := by
    by_cases hv : 0 < v.1.val
    · have hv' : v.1.val - 1 < m := by have := v.1.isLt; omega
      let e₀ : Hor m := (⟨v.1.val - 1, hv'⟩, v.2)
      have eqv (e : Hor m) : hi (Sum.inl e) = v ↔ e = e₀ := by
        simp only [hi, Prod.ext_iff]
        apply and_congr_left'
        simp only [Fin.ext_iff, Fin.val_succ, e₀]
        omega
      simp [atVertex, eqv, e₀, hExt, hv, hv', v.2.isLt]
    · have ne (e : Hor m) : hi (Sum.inl e) ≠ v := by
        intro he
        have := congrArg (fun a : Vert m => a.1.val) he
        change e.1.val + 1 = v.1.val at this
        omega
      simp [atVertex, ne, hExt, hv]
  have h3 : (∑ e : Ver m, atVertex (lo (.inr e)) v (z (.inr e))) =
      vExt z v.1.val (v.2.val+1) := by
    by_cases hv : v.2.val < m
    · let e₀ : Ver m := (v.1, ⟨v.2.val, hv⟩)
      have eqv (e : Ver m) : lo (Sum.inr e) = v ↔ e = e₀ := by
        simp [lo, e₀, Prod.ext_iff, Fin.ext_iff]
      simp [atVertex, eqv, e₀, vExt, hv, v.1.isLt]
    · have ne (e : Ver m) : lo (Sum.inr e) ≠ v := by
        intro he
        have := congrArg (fun a : Vert m => a.2.val) he
        change e.2.val = v.2.val at this
        exact hv (this ▸ e.2.isLt)
      simp [atVertex, ne, vExt, hv]
  have h4 : (∑ e : Ver m, atVertex (hi (.inr e)) v (z (.inr e))) =
      vExt z v.1.val v.2.val := by
    by_cases hv : 0 < v.2.val
    · have hv' : v.2.val - 1 < m := by have := v.2.isLt; omega
      let e₀ : Ver m := (v.1, ⟨v.2.val - 1, hv'⟩)
      have eqv (e : Ver m) : hi (Sum.inr e) = v ↔ e = e₀ := by
        simp only [hi, Prod.ext_iff]
        apply and_congr_right'
        simp only [Fin.ext_iff, Fin.val_succ, e₀]
        omega
      simp [atVertex, eqv, e₀, vExt, hv, hv', v.1.isLt]
    · have ne (e : Ver m) : hi (Sum.inr e) ≠ v := by
        intro he
        have := congrArg (fun a : Vert m => a.2.val) he
        change e.2.val + 1 = v.2.val at this
        omega
      simp [atVertex, ne, vExt, hv]
  rw [h1, h2, h3, h4]
  abel

def faceAt (m i j : ℕ) : Face m :=
  if h : i - 1 < m ∧ j - 1 < m ∧ 0 < i ∧ 0 < j then
    some (⟨i-1, h.1⟩, ⟨j-1, h.2.1⟩)
  else none

def side₀ {m : ℕ} : Edge m → Face m
  | .inl (i, j) => faceAt m (i.val+1) j.val
  | .inr (i, j) => faceAt m i.val (j.val+1)

def side₁ {m : ℕ} : Edge m → Face m
  | .inl (i, j) => faceAt m (i.val+1) (j.val+1)
  | .inr (i, j) => faceAt m (i.val+1) (j.val+1)

def curl {m : ℕ} (p : Face m → Bit) (e : Edge m) : Bit :=
  p (side₀ e) + p (side₁ e)

theorem curl_hExt {m : ℕ} (p : Face m → Bit) (hp : p none = 0) (i j : ℕ) :
    hExt (curl p) i j = p (faceAt m i j) + p (faceAt m i (j+1)) := by
  unfold hExt
  split
  · rename_i h
    have he : i - 1 + 1 = i := by omega
    simp [curl, side₀, side₁, he]
  · rename_i h
    have h0 : faceAt m i j = none := by
      unfold faceAt
      split
      · exfalso
        omega
      · rfl
    have h1 : faceAt m i (j+1) = none := by
      unfold faceAt
      split
      · exfalso
        omega
      · rfl
    simp [h0, h1, hp]

theorem curl_vExt {m : ℕ} (p : Face m → Bit) (hp : p none = 0) (i j : ℕ) :
    vExt (curl p) i j = p (faceAt m i j) + p (faceAt m (i+1) j) := by
  unfold vExt
  split
  · rename_i h
    have he : j - 1 + 1 = j := by omega
    simp [curl, side₀, side₁, he]
  · rename_i h
    have h0 : faceAt m i j = none := by
      unfold faceAt
      split
      · exfalso
        omega
      · rfl
    have h1 : faceAt m (i+1) j = none := by
      unfold faceAt
      split
      · exfalso
        omega
      · rfl
    simp [h0, h1, hp]

theorem bd_curl {m : ℕ} (p : Face m → Bit) (hp : p none = 0) (v : Vert m) :
    bd lo hi (curl p) v = 0 := by
  rw [bd_grid, curl_hExt _ hp, curl_hExt _ hp, curl_vExt _ hp, curl_vExt _ hp]
  generalize p (faceAt m v.1.val v.2.val) = a
  generalize p (faceAt m v.1.val (v.2.val + 1)) = b
  generalize p (faceAt m (v.1.val + 1) v.2.val) = c
  generalize p (faceAt m (v.1.val + 1) (v.2.val + 1)) = d
  calc
    _ = (a+a) + (b+b) + (c+c) + (d+d) := by abel
    _ = 0 := by simp [bit_add_self]

/-- Every even grid edge pattern is the boundary of a mod-two face potential.
Prefix sums across the rows construct the potential; evenness forces zero on the exterior. -/
theorem exists_curl {m : ℕ} (z : Edge m → Bit) (hz : ∀ v, bd lo hi z v = 0) :
    ∃ p : Face m → Bit, p none = 0 ∧ curl p = z := by
  let P (i j : ℕ) := ∑ b ∈ Finset.range j, hExt z i b
  have hP (i j : ℕ) : P i (j+1) = P i j + hExt z i j := by
    simp [P, Finset.sum_range_succ]
  have hx0 (j : ℕ) : P 0 j = 0 := by simp [P, hExt]
  have heven (i j : ℕ) :
      hExt z i j + hExt z (i+1) j + vExt z i j + vExt z i (j+1) = 0 := by
    by_cases hb : i < m+1 ∧ j < m+1
    · simpa only [bd_grid] using hz (⟨i, hb.1⟩, ⟨j, hb.2⟩)
    · have h₁ : ¬(i - 1 < m ∧ 0 < i ∧ j < m+1) := by omega
      have h₂ : ¬(i + 1 - 1 < m ∧ 0 < i+1 ∧ j < m+1) := by omega
      have h₃ : ¬(i < m+1 ∧ j-1 < m ∧ 0 < j) := by omega
      have h₄ : ¬(i < m+1 ∧ j+1-1 < m ∧ 0 < j+1) := by omega
      simp only [hExt, vExt, dif_neg h₁, dif_neg h₂, dif_neg h₃, dif_neg h₄, add_zero]
  have hV (i j : ℕ) : vExt z i j = P i j + P (i+1) j := by
    induction j with
    | zero => simp [vExt, P]
    | succ j ih =>
      rw [hP, hP, bit_cancel (heven i j), ih]
      abel
  have hy_out (j : ℕ) (hj : m < j) (i : ℕ) : P i j = 0 := by
    induction i with
    | zero => exact hx0 j
    | succ i ih =>
      have hv : vExt z i j = 0 := by
        unfold vExt
        split
        · exfalso
          omega
        · rfl
      rw [hV, ih, zero_add] at hv
      exact hv
  let p : Face m → Bit := fun f => f.elim 0 (fun ij => P (ij.1.val+1) (ij.2.val+1))
  have hp (i j : ℕ) : p (faceAt m i j) = P i j := by
    unfold faceAt
    split
    · rename_i h
      have hi : i-1+1=i := by omega
      have hj : j-1+1=j := by omega
      simp [p, hi, hj]
    · rename_i h
      change 0 = P i j
      symm
      by_cases hi : i = 0
      · subst i
        exact hx0 _
      by_cases hj : j = 0
      · subst j
        simp [P]
      by_cases hj' : m < j
      · exact hy_out j hj' i
      have hi' : ¬i - 1 < m := by omega
      simp [P, hExt, hi']
  refine ⟨p, rfl, ?_⟩
  funext e
  cases e with
  | inl e =>
    rcases e with ⟨i,j⟩
    have hh : hExt z (i.val+1) j.val = z (.inl (i,j)) := by
      simp [hExt, i.isLt, j.isLt]
    rw [← hh, curl, side₀, side₁, hp, hp, hP, ← add_assoc, bit_add_self, zero_add]
  | inr e =>
    rcases e with ⟨i,j⟩
    have hv : vExt z i.val (j.val+1) = z (.inr (i,j)) := by
      simp [vExt, i.isLt, j.isLt]
    rw [← hv, curl, side₀, side₁, hp, hp, hV]

end GridDisproof

open OMA.S_arxiv_2410_19295
open scoped BigOperators

namespace GridDisproof

section Network

variable {E V L R : Type} [Fintype E] [Fintype V] [DecidableEq V]
  [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def used (a b : E → V) (f : V → L ⊕ R) (rep : L × R → E) (e : E) : Prop :=
  f (a e) = f (b e) ∨ e ∈ Set.range rep

omit [Fintype L] [Fintype R] in
theorem bd_push (a b : E → V) (f : V → L ⊕ R) (z : E → Bit) (w : L ⊕ R) :
    bd (f ∘ a) (f ∘ b) z w = ∑ v, if f v = w then bd a b z v else 0 := by
  classical
  unfold bd
  simp_rw [Finset.ite_sum_zero, Finset.sum_comm (s := (Finset.univ : Finset V))]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Function.comp_apply, atVertex]
  have h (p : V) : (∑ v : V, if f v = w then (if p = v then z e else 0) else 0) =
      if f p = w then z e else 0 := by
    trans ∑ v : V, if v = p then (if f v = w then z e else 0) else 0
    · apply Finset.sum_congr rfl
      intro v _
      by_cases he : v = p
      · subst v; simp
      · simp [he, Ne.symm he]
    · simp
  calc
    _ = (∑ v : V, if f v = w then (if a e = v then z e else 0) else 0) +
        (∑ v : V, if f v = w then (if b e = v then z e else 0) else 0) := by rw [h, h]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp

theorem projection_even (a b : E → V) (f : V → L ⊕ R) (rep : L × R ↪ E)
    (hr : ∀ p, (f (a (rep p)) = .inl p.1 ∧ f (b (rep p)) = .inr p.2) ∨
               (f (b (rep p)) = .inl p.1 ∧ f (a (rep p)) = .inr p.2))
    (z : E → Bit) (hz : ∀ v, bd a b z v = 0)
    (hs : ∀ e, ¬used a b f rep e → z e = 0) :
    (∀ i, ∑ j, z (rep (i,j)) = 0) ∧ (∀ j, ∑ i, z (rep (i,j)) = 0) := by
  classical
  have hb (w : L ⊕ R) :
      (∑ p : L × R, (atVertex (Sum.inl p.1) w (z (rep p)) +
        atVertex (Sum.inr p.2) w (z (rep p)))) = 0 := by
    have he : bd (f ∘ a) (f ∘ b) z w = 0 := by rw [bd_push]; simp [hz]
    unfold bd at he
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map rep))] at he
    · rw [Finset.sum_map] at he
      rw [← he]
      apply Finset.sum_congr rfl
      intro p _
      rcases hr p with h|h <;> simp [Function.comp_apply, h.1, h.2, add_comm]
    · intro e _ hn
      have hn' : e ∉ Set.range rep := by simpa using hn
      by_cases h : f (a e) = f (b e)
      · simp [Function.comp_apply, h, bit_add_self]
      · have h0 := hs e (by simp [used, h, hn'])
        simp [atVertex, h0]
  constructor
  · intro i
    have hi := hb (.inl i)
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hi
    simpa [atVertex] using hi
  · intro j
    simpa [Fintype.sum_prod_type, atVertex] using hb (.inr j)

end Network

section WalkLift

variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
variable (a b : E → V) {G : SimpleGraph V}
variable (cover : ∀ u v, G.Adj u v → ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))

include cover in
theorem route_flow {B : Set V} {u v : B} (p : (G.induce B).Walk u v) (x : Bit) :
    ∃ z : E → Bit, (∀ w, bd a b z w = atVertex u.val w x + atVertex v.val w x) ∧
      (∀ e, a e ∉ B ∨ b e ∉ B → z e = 0) := by
  induction p with
  | nil =>
    exact ⟨0, fun w => by rw [bd_zero, bit_add_self], fun _ _ => rfl⟩
  | @cons u v w adj _ ih =>
    obtain ⟨e, he⟩ := cover u.val v.val adj
    obtain ⟨z, hz, hs⟩ := ih
    refine ⟨(fun q => if q = e then x else 0) + z, ?_, ?_⟩
    · intro y
      rw [bd_add, bd_single, hz]
      have ha : atVertex (a e) y x + atVertex (b e) y x =
          atVertex u.val y x + atVertex v.val y x := by
        rcases he with he|he <;> simp [he.1, he.2, add_comm]
      rw [ha]
      calc
        _ = atVertex u.val y x + (atVertex v.val y x + atVertex v.val y x) +
            atVertex w.val y x := by abel
        _ = _ := by rw [bit_add_self, add_zero]
    · intro q hq
      have hne : q ≠ e := by
        intro h
        subst q
        rcases he with he|he <;> simp [he.1, he.2, u.property, v.property] at hq
      simp [hne, hs q hq]

end WalkLift

section Assignment

variable {E V L R : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
  [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  (a b : E → V) {G : SimpleGraph V}
  (cover : ∀ u v, G.Adj u v → ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))

omit [DecidableEq E] in
theorem bd_sum {P : Type} [Fintype P] (z : P → E → Bit) (w : V) :
    bd a b (fun e => ∑ p, z p e) w = ∑ p, bd a b (z p) w := by
  unfold bd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [atVertex]
  split_ifs <;> simp [Finset.sum_add_distrib]

include cover in
/-- Lift a matrix with even rows and columns through one edge per pair of branch sets.
Paths within each branch carry the boundary of its incident edges to one common vertex. -/
theorem lift_matrix (B : L ⊕ R → Set V) (hc : ∀ u, (G.induce (B u)).Connected)
    (f : V → L ⊕ R) (hf : ∀ u v, v ∈ B u → f v = u)
    (rep : L × R ↪ E)
    (hr : ∀ p, (a (rep p) ∈ B (.inl p.1) ∧ b (rep p) ∈ B (.inr p.2)) ∨
               (b (rep p) ∈ B (.inl p.1) ∧ a (rep p) ∈ B (.inr p.2)))
    (x : L → R → Bit) (hl : ∀ i, ∑ j, x i j = 0) (hr' : ∀ j, ∑ i, x i j = 0) :
    ∃ z : E → Bit, (∀ v, bd a b z v = 0) ∧
      (∀ e, ¬used a b f rep e → z e = 0) ∧ (∀ i j, z (rep (i,j)) = x i j) := by
  classical
  let root (u : L ⊕ R) : B u := Classical.choice (hc u).nonempty
  have hroute (p : L × R) (u : L ⊕ R) (y : V) (hy : y ∈ B u) :
      ∃ z : E → Bit, (∀ w, bd a b z w =
        atVertex (root u).val w (x p.1 p.2) + atVertex y w (x p.1 p.2)) ∧
      (∀ e, f (a e) ≠ f (b e) → z e = 0) := by
    obtain ⟨walk⟩ := (hc u) (root u) ⟨y,hy⟩
    obtain ⟨z, hz, hs⟩ := route_flow a b cover walk (x p.1 p.2)
    refine ⟨z, hz, fun e he => hs e ?_⟩
    by_contra! hn
    exact he ((hf u _ hn.1).trans (hf u _ hn.2).symm)
  have unit (p : L × R) : ∃ z : E → Bit,
      (∀ w, bd a b z w =
        atVertex (root (.inl p.1)).val w (x p.1 p.2) +
        atVertex (root (.inr p.2)).val w (x p.1 p.2)) ∧
      (∀ e, ¬used a b f rep e → z e = 0) ∧
      (∀ q, z (rep q) = if q = p then x p.1 p.2 else 0) := by
    have hRep (q : L × R) : f (a (rep q)) ≠ f (b (rep q)) := by
      rcases hr q with h|h <;> simp [hf _ _ h.1, hf _ _ h.2]
    have combine (u v : V) (hu : u ∈ B (.inl p.1)) (hv : v ∈ B (.inr p.2))
        (he : (a (rep p) = u ∧ b (rep p) = v) ∨
              (a (rep p) = v ∧ b (rep p) = u)) : ∃ z : E → Bit,
        (∀ w, bd a b z w =
          atVertex (root (.inl p.1)).val w (x p.1 p.2) +
          atVertex (root (.inr p.2)).val w (x p.1 p.2)) ∧
        (∀ e, ¬used a b f rep e → z e = 0) ∧
        (∀ q, z (rep q) = if q = p then x p.1 p.2 else 0) := by
      obtain ⟨zl, hzl, hsl⟩ := hroute p (.inl p.1) u hu
      obtain ⟨zr, hzr, hsr⟩ := hroute p (.inr p.2) v hv
      refine ⟨(fun e => if e = rep p then x p.1 p.2 else 0) + zl + zr, ?_, ?_, ?_⟩
      · intro w
        rw [bd_add, bd_add, bd_single, hzl, hzr]
        have he' : atVertex (a (rep p)) w (x p.1 p.2) + atVertex (b (rep p)) w (x p.1 p.2) =
            atVertex u w (x p.1 p.2) + atVertex v w (x p.1 p.2) := by
          rcases he with he|he <;> simp [he.1, he.2, add_comm]
        rw [he']
        calc
          _ = atVertex (root (.inl p.1)).val w (x p.1 p.2) +
              atVertex (root (.inr p.2)).val w (x p.1 p.2) +
              (atVertex u w (x p.1 p.2) + atVertex u w (x p.1 p.2)) +
              (atVertex v w (x p.1 p.2) + atVertex v w (x p.1 p.2)) := by abel
          _ = _ := by simp [bit_add_self]
      · intro e h
        have hn : e ≠ rep p := fun he => h (Or.inr ⟨p, he.symm⟩)
        have hh : f (a e) ≠ f (b e) := fun h' => h (Or.inl h')
        simp [hn, hsl e hh, hsr e hh]
      · intro q
        simp [rep.injective.eq_iff, hsl _ (hRep q), hsr _ (hRep q)]
    rcases hr p with h|h
    · exact combine _ _ h.1 h.2 (Or.inl ⟨rfl,rfl⟩)
    · exact combine _ _ h.1 h.2 (Or.inr ⟨rfl,rfl⟩)
  choose z hbd hsup hrep using unit
  refine ⟨fun e => ∑ p, z p e, ?_, ?_, ?_⟩
  · intro v
    rw [bd_sum]
    simp only [hbd, Finset.sum_add_distrib]
    have hlo : ∑ p : L × R, atVertex (root (.inl p.1)).val v (x p.1 p.2) = 0 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : (root (.inl i)).val = v <;> simp [atVertex, hi, hl]
    have hhi : ∑ p : L × R, atVertex (root (.inr p.2)).val v (x p.1 p.2) = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : (root (.inr j)).val = v <;> simp [atVertex, hj, hr']
    rw [hlo, hhi, add_zero]
  · intro e he
    simp [hsup, he]
  · intro i j
    simp [hrep]

end Assignment

def fillMatrix {s : ℕ} (x : Fin s → Fin s → Bit) : Fin (s+1) → Fin (s+1) → Bit :=
  Fin.cases (Fin.cases (∑ i, ∑ j, x i j) (fun j => ∑ i, x i j))
    (fun i => Fin.cases (∑ j, x i j) (x i))

theorem fill_left {s : ℕ} (x : Fin s → Fin s → Bit) (i : Fin (s+1)) :
    ∑ j, fillMatrix x i j = 0 := by
  cases i using Fin.cases with
  | zero => simp only [fillMatrix, Fin.cases_zero, Fin.sum_univ_succ, Fin.cases_succ]
            rw [Finset.sum_comm (f := x), bit_add_self]
  | succ i => simp [fillMatrix, Fin.sum_univ_succ, bit_add_self]

theorem fill_right {s : ℕ} (x : Fin s → Fin s → Bit) (j : Fin (s+1)) :
    ∑ i, fillMatrix x i j = 0 := by
  cases j using Fin.cases with
  | zero => simp [fillMatrix, Fin.sum_univ_succ, bit_add_self]
  | succ j => simp [fillMatrix, Fin.sum_univ_succ, bit_add_self]

end GridDisproof

open OMA.S_arxiv_2410_19295

namespace GridDisproof

theorem walk_constant {V I : Type} {G : SimpleGraph V} (l : V → I)
    (h : ∀ ⦃v w⦄, G.Adj v w → l v = l w) {v w : V} (p : G.Walk v w) : l v = l w := by
  induction p with
  | nil => rfl
  | cons h' _ ih => exact (h h').trans ih

theorem fin_constant {I : Type} {n : ℕ} (f : Fin n → I)
    (h : ∀ i j, i.val + 1 = j.val → f i = f j) (i j : Fin n) : f i = f j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hf (i : Fin (n+1)) : f i = f 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact (h i.castSucc i.succ rfl).symm.trans ih
    exact (hf i).trans (hf j).symm

def checker {k : ℕ} (u : Fin k × Fin k) : Fin 2 :=
  ⟨(u.1.val + u.2.val) % 2, by omega⟩

theorem checker_ne {k : ℕ} {u v : Fin k × Fin k} (h : (squareGrid k).Adj u v) :
    checker u ≠ checker v := by
  intro he
  have h' := congrArg Fin.val he
  change (u.1.val + u.2.val) % 2 = (v.1.val + v.2.val) % 2 at h'
  rcases (grid_adj_values u v).1 h with ⟨h, e|e⟩ | ⟨h, e|e⟩ <;> rw [h] at h' <;> omega

/-- An induced grid has at most two branch sets per separator clique. All clean rows
meet a common clean column, so their branch sets must fit in one strip. -/
theorem induced_strip_bound {V I J : Type} [Fintype V] [Fintype J]
    {G : SimpleGraph V} (k cap : ℕ) (label : V → I) (group : V → Option J)
    (cl : ∀ v w j, group v = some j → group w = some j → v ≠ w → G.Adj v w)
    (sep : ∀ v w, group v = none → group w = none → G.Adj v w → label v = label w)
    (small : ∀ i, Nat.card {v : V // label v = i} ≤ cap)
    (hk : 2 * Fintype.card J < k) (h : HasMinorModel (squareGrid k) G true) :
    k * (k - 2 * Fintype.card J) ≤ cap := by
  classical
  obtain ⟨B, hconn, hdisj, hforward, hback⟩ := h
  let bad : Finset (Fin k × Fin k) := Finset.univ.filter fun u =>
    ∃ v ∈ B u, group v ≠ none
  have hbchar (u : Fin k × Fin k) : u ∈ bad ↔ ∃ v ∈ B u, group v ≠ none := by simp [bad]
  have badChosen (u : bad) : ∃ j : J, ∃ v ∈ B u.val, group v = some j := by
    obtain ⟨v, hv, hne⟩ := (hbchar u.val).1 u.property
    cases he : group v with
    | none => exact (hne he).elim
    | some j => exact ⟨j,v,hv,he⟩
  choose g witness hm hw using badChosen
  have hbad : bad.card ≤ 2 * Fintype.card J := by
    have inj : Function.Injective (fun u : bad => (g u, checker u.val)) := by
      intro u v he
      by_contra huv
      have hne : u.val ≠ v.val := fun e => huv (Subtype.ext e)
      have hn : witness u ≠ witness v := by
        intro e
        exact Set.disjoint_left.1 (hdisj u.val v.val hne) (hm u) (e ▸ hm v)
      have hg : g u = g v := congrArg Prod.fst he
      have h' := cl _ _ (g u) (hw u) (hg.symm ▸ hw v) hn
      exact checker_ne (hback rfl _ _ hne ⟨_, hm u, _, hm v, h'⟩) (congrArg Prod.snd he)
    simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective _ inj
  let rows : Finset (Fin k) := Finset.univ \ bad.image Prod.fst
  let cols : Finset (Fin k) := Finset.univ \ bad.image Prod.snd
  have rowCard : k - 2 * Fintype.card J ≤ rows.card := by
    have hle : (bad.image Prod.fst).card ≤ bad.card := Finset.card_image_le
    simp only [rows, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have colCard : k - 2 * Fintype.card J ≤ cols.card := by
    have hle : (bad.image Prod.snd).card ≤ bad.card := Finset.card_image_le
    simp only [cols, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (show 0 < rows.card by omega)
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (show 0 < cols.card by omega)
  have goodRow (i : rows) (j : Fin k) : (i.val, j) ∉ bad := by
    intro h
    exact (Finset.mem_sdiff.1 i.property).2 (Finset.mem_image_of_mem Prod.fst h)
  have goodCol (i : Fin k) (j : cols) : (i, j.val) ∉ bad := by
    intro h
    exact (Finset.mem_sdiff.1 j.property).2 (Finset.mem_image_of_mem Prod.snd h)
  let point (u : Fin k × Fin k) : B u := Classical.choice (hconn u).nonempty
  let shade (u : Fin k × Fin k) := label (point u).val
  have mono (u : Fin k × Fin k) (hu : u ∉ bad) (v : B u) : label v.val = shade u := by
    obtain ⟨p⟩ := (hconn u) v (point u)
    apply walk_constant (label ∘ Subtype.val) _ p
    intro x y hxy
    apply sep x.val y.val _ _ hxy
    · by_contra hx
      exact hu ((hbchar u).2 ⟨x.val,x.property,hx⟩)
    · by_contra hy
      exact hu ((hbchar u).2 ⟨y.val,y.property,hy⟩)
  have step (u v : Fin k × Fin k) (hu : u ∉ bad) (hv : v ∉ bad)
      (ha : (squareGrid k).Adj u v) : shade u = shade v := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hforward u v ha
    have he : label x = label y := by
      apply sep x y _ _ hxy
      · by_contra hx'
        exact hu ((hbchar u).2 ⟨x,hx,hx'⟩)
      · by_contra hy'
        exact hv ((hbchar v).2 ⟨y,hy,hy'⟩)
    exact (mono u hu ⟨x,hx⟩).symm.trans (he.trans (mono v hv ⟨y,hy⟩))
  have rowSame (i : rows) (x y : Fin k) : shade (i.val,x) = shade (i.val,y) := by
    apply fin_constant (fun j => shade (i.val,j)) _ x y
    exact fun a b hab => step _ _ (goodRow i a) (goodRow i b)
      ((grid_adj_values _ _).2 (Or.inl ⟨rfl, Or.inl hab⟩))
  have colSame (j : cols) (x y : Fin k) : shade (x,j.val) = shade (y,j.val) := by
    apply fin_constant (fun i => shade (i,j.val)) _ x y
    exact fun a b hab => step _ _ (goodCol a j) (goodCol b j)
      ((grid_adj_values _ _).2 (Or.inr ⟨rfl, Or.inl hab⟩))
  let get (p : rows × Fin k) : {v : V // label v = shade (i₀,j₀)} :=
    ⟨(point (p.1.val,p.2)).val, (rowSame p.1 p.2 j₀).trans (colSame ⟨j₀,hj₀⟩ p.1.val i₀)⟩
  have hinj : Function.Injective get := by
    intro u v he
    have eqp : (u.1.val,u.2) = (v.1.val,v.2) := by
      by_contra hn
      apply Set.disjoint_left.1 (hdisj _ _ hn) (point (u.1.val,u.2)).property
      exact (congrArg Subtype.val he).symm ▸ (point (v.1.val,v.2)).property
    exact Prod.ext (Subtype.ext (congrArg (fun z : Fin k × Fin k => z.1) eqp))
      (congrArg (fun z : Fin k × Fin k => z.2) eqp)
  have hcap := (Nat.card_le_card_of_injective get hinj).trans (small (shade (i₀,j₀)))
  have hF : rows.card * k ≤ cap := by simpa [Nat.card_eq_fintype_card] using hcap
  exact (Nat.mul_le_mul_left k rowCard).trans (by simpa [Nat.mul_comm] using hF)

end GridDisproof

open OMA.S_arxiv_2410_19295
open scoped BigOperators

namespace GridDisproof

theorem another_nonzero {P : Type} [Fintype P] (w : P → Bit)
    (h : ∑ i, w i = 0) (p : P) (hp : w p ≠ 0) : ∃ q, q ≠ p ∧ w q ≠ 0 := by
  classical
  by_contra! hn
  apply hp
  calc
    w p = ∑ i, (if i = p then w i else (0 : Bit)) := by simp
    _ = ∑ i, w i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = p <;> simp [hi, hn]
    _ = 0 := h

theorem three_entries {L R : Type} [Fintype L] [Fintype R] (w : L × R → Bit)
    (hl : ∀ i, ∑ j, w (i,j) = 0) (hr : ∀ j, ∑ i, w (i,j) = 0)
    (h : ∃ p, w p ≠ 0) :
    Nonempty (Fin 3 ↪ {p : L × R // w p ≠ 0}) := by
  obtain ⟨⟨i,j⟩, hp⟩ := h
  obtain ⟨j', hj', hp'⟩ := another_nonzero (fun j => w (i,j)) (hl i) j hp
  obtain ⟨i', hi', hp''⟩ := another_nonzero (fun i => w (i,j)) (hr j) i hp
  let f : Fin 3 → {p : L × R // w p ≠ 0} :=
    Fin.cases ⟨(i,j),hp⟩ (Fin.cases ⟨(i,j'),hp'⟩ (fun _ => ⟨(i',j),hp''⟩))
  refine ⟨⟨f, ?_⟩⟩
  intro a b he
  have he' : (f a).val = (f b).val := congrArg Subtype.val he
  have f₀ : (f 0).val = (i,j) := rfl
  have f₁ : (f 1).val = (i,j') := rfl
  have f₂ : (f 2).val = (i',j) := rfl
  fin_cases a <;> fin_cases b <;>
    first | rfl | exfalso; simp [f₀, f₁, f₂, hi', Ne.symm hi', hj', Ne.symm hj'] at he'

def dual {m : ℕ} (S : Edge m → Prop) : SimpleGraph (Face m) :=
  SimpleGraph.fromRel fun u v => ∃ e, ¬S e ∧ side₀ e = u ∧ side₁ e = v

theorem same_face {m : ℕ} {S : Edge m → Prop} {e : Edge m} (h : ¬S e) :
    (dual S).connectedComponentMk (side₀ e) = (dual S).connectedComponentMk (side₁ e) := by
  by_cases he : side₀ e = side₁ e
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      ⟨he, Or.inl ⟨e,h,rfl,rfl⟩⟩

theorem factor_faces {m : ℕ} (S : Edge m → Prop) (p : Face m → Bit)
    (hp : ∀ e, ¬S e → curl p e = 0) :
    ∃ P : (dual S).ConnectedComponent → Bit, ∀ x, P ((dual S).connectedComponentMk x) = p x := by
  refine ⟨Quot.lift p ?_, fun _ => rfl⟩
  intro u v h
  obtain ⟨walk⟩ := h
  refine walk_constant p ?_ walk
  intro x y hxy
  rcases hxy.2 with ⟨e,he,rfl,rfl⟩ | ⟨e,he,rfl,rfl⟩
  · exact bit_add_eq_zero.1 (hp e he)
  · exact (bit_add_eq_zero.1 (hp e he)).symm

section Count

variable {m s : ℕ} {X : Type} [Fintype X]
  (aₓ bₓ : X → Vert m)

def leftEnd : Edge m ⊕ X → Vert m := Sum.elim lo aₓ

def rightEnd : Edge m ⊕ X → Vert m := Sum.elim hi bₓ

theorem bd_extend (z : Edge m ⊕ X → Bit) (hz : ∀ e, z (.inr e) = 0) (v : Vert m) :
    bd (leftEnd aₓ) (rightEnd bₓ) z v = bd lo hi (fun e => z (.inl e)) v := by
  simp [bd, Fintype.sum_sum_type, hz, atVertex, leftEnd, rightEnd]; rfl

abbrev Side (s : ℕ) := Fin (s+1)
abbrev Pair (s : ℕ) := Side s × Side s

/-- Encode the free entries of the projected flow by its added edges and its active
face components. An active component has three distinct nonzero entries, and each
entry is incident to at most two components. -/
theorem network_bound (f : Vert m → Side s ⊕ Side s) (rep : Pair s ↪ Edge m ⊕ X)
    (hr : ∀ p, (f (leftEnd aₓ (rep p)) = .inl p.1 ∧ f (rightEnd bₓ (rep p)) = .inr p.2) ∨
               (f (rightEnd bₓ (rep p)) = .inl p.1 ∧ f (leftEnd aₓ (rep p)) = .inr p.2))
    (hlift : ∀ x : Fin s → Fin s → Bit, ∃ z : Edge m ⊕ X → Bit,
      (∀ v, bd (leftEnd aₓ) (rightEnd bₓ) z v = 0) ∧
      (∀ e, ¬used (leftEnd aₓ) (rightEnd bₓ) f rep e → z e = 0) ∧
      (∀ i j, z (rep (i.succ,j.succ)) = x i j)) :
    3 * (s*s) ≤ 3 * Fintype.card X + 2 * ((s+1)*(s+1)) := by
  classical
  let A : Edge m ⊕ X → Prop := used (leftEnd aₓ) (rightEnd bₓ) f rep
  let S : Edge m → Prop := fun e => A (.inl e)
  let Q := (dual S).ConnectedComponent
  let q : Face m → Q := (dual S).connectedComponentMk
  let q₀ := q none
  let sideClass (p : Pair s) (j : Fin 2) : Q :=
    match rep p with
    | .inr _ => q₀
    | .inl e => if j = 0 then q (side₀ e) else q (side₁ e)
  let indicator (c : Q) : Face m → Bit := fun x => if q x = c then 1 else 0
  let zc (c : Q) : Edge m ⊕ X → Bit := Sum.elim (curl (indicator c)) (fun _ => 0)
  let entry (c : Q) (p : Pair s) := zc c (rep p)
  let Active := {c : Q // c ≠ q₀ ∧ ∃ p, entry c p ≠ 0}
  let : Fintype Active := Fintype.ofFinite _
  have active_bound : 3 * Fintype.card Active ≤ 2 * ((s+1)*(s+1)) := by
    have balance (c : Active) :
        (∀ i, ∑ j, entry c.val (i,j) = 0) ∧ (∀ j, ∑ i, entry c.val (i,j) = 0) := by
      refine projection_even _ _ f rep hr (zc c.val) ?_ ?_
      · intro v
        rw [bd_extend aₓ bₓ _ (fun _ => rfl)]
        exact bd_curl _ (if_neg c.property.1.symm) v
      · intro e he
        cases e with
        | inr x => rfl
        | inl e =>
          change curl (indicator c.val) e = 0
          have heq := same_face (S := S) (e := e) he
          simp only [curl, indicator]
          rw [show q (side₀ e) = q (side₁ e) from heq, bit_add_self]
    have hside (c : Q) (p : Pair s) (hp : entry c p ≠ 0) :
        ∃ j, sideClass p j = c := by
      cases he : rep p with
      | inr x => simp [entry, zc, he] at hp
      | inl e =>
        by_cases h₀ : q (side₀ e) = c
        · exact ⟨0, by simp [sideClass, he, h₀]⟩
        · have h₁ : q (side₁ e) = c := by
            by_contra hn
            simp [entry, zc, he, curl, indicator, h₀, hn] at hp
          exact ⟨1, by simp [sideClass, he, h₁]⟩
    have hthree (c : Active) := three_entries (entry c.val) (balance c).1 (balance c).2 c.property.2
    let pick (c : Active) : Fin 3 ↪ {p : Pair s // entry c.val p ≠ 0} :=
      Classical.choice (hthree c)
    let code (x : Active × Fin 3) : Pair s × Fin 2 :=
      let p := pick x.1 x.2
      (p.val, Classical.choose (hside x.1.val p.val p.property))
    have recovers (x : Active × Fin 3) : sideClass (code x).1 (code x).2 = x.1.val :=
      Classical.choose_spec (hside x.1.val (pick x.1 x.2).val (pick x.1 x.2).property)
    have inj : Function.Injective code := by
      rintro ⟨c,i⟩ ⟨d,j⟩ he
      have hd : c = d := by
        apply Subtype.ext
        rw [← recovers (c,i), ← recovers (d,j), he]
      subst d
      have hp : (pick c i).val = (pick c j).val := congrArg Prod.fst he
      have hij := (pick c).injective (Subtype.ext hp)
      exact Prod.ext rfl hij
    simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective code inj
  choose lift hbd hs hrep using hlift
  let input := Fin s → Fin s → Bit
  let sig (x : input) (e : X) := lift x (.inr e)
  let base (x : input) := Function.invFun sig (sig x)
  have hbase (x : input) : sig (base x) = sig x := Function.invFun_eq ⟨x,rfl⟩
  let diff (x : input) := lift x + lift (base x)
  have diffeq (x : input) (e : X) : diff x (.inr e) = 0 := by
    change sig x e + sig (base x) e = 0
    rw [hbase, bit_add_self]
  have dcoh (x : input) : ∃ P : Q → Bit, P q₀ = 0 ∧
      ∀ e : Edge m, diff x (.inl e) = P (q (side₀ e)) + P (q (side₁ e)) := by
    have heven (v : Vert m) : bd lo hi (fun e => diff x (.inl e)) v = 0 := by
      rw [← bd_extend aₓ bₓ _ (diffeq x), bd_add, hbd, hbd, add_zero]
    obtain ⟨p, hp₀, hp⟩ := exists_curl _ heven
    obtain ⟨P, hP⟩ := factor_faces S p (by
      intro e he
      rw [hp]
      simp [diff, hs x (.inl e) he, hs (base x) (.inl e) he])
    refine ⟨P, (hP none).trans hp₀, ?_⟩
    intro e
    rw [hP, hP]
    exact (congrFun hp e).symm
  choose P hP₀ hP using dcoh
  let code (x : input) : (X → Bit) × (Active → Bit) := (sig x, fun c => P x c.val)
  have inj : Function.Injective code := by
    intro x y he
    have hsig : sig x = sig y := congrArg Prod.fst he
    have hbas : base x = base y := congrArg (Function.invFun sig) hsig
    have hcoeff (c : Active) : P x c.val = P y c.val := congrFun (congrArg Prod.snd he) c
    have same (p : Pair s) : diff x (rep p) = diff y (rep p) := by
      cases he' : rep p with
      | inr u => rw [diffeq x, diffeq y]
      | inl e =>
        rw [hP, hP]
        by_cases hsame : q (side₀ e) = q (side₁ e)
        · rw [hsame, bit_add_self, bit_add_self]
        · have each (c : Q) (hc : c = q (side₀ e) ∨ c = q (side₁ e)) : P x c = P y c := by
            by_cases h0 : c = q₀
            · rw [h0, hP₀, hP₀]
            · have hn : entry c p ≠ 0 := by
                rcases hc with h|h
                · subst c
                  simp [entry, zc, he', curl, indicator, Ne.symm hsame]
                · subst c
                  simp [entry, zc, he', curl, indicator, hsame]
              exact hcoeff ⟨c,h0,p,hn⟩
          rw [each _ (Or.inl rfl), each _ (Or.inr rfl)]
    funext i j
    have hh := same (i.succ,j.succ)
    change lift x (rep _) + lift (base x) (rep _) = lift y (rep _) + lift (base y) (rep _) at hh
    rw [hbas, hrep, hrep, hrep] at hh
    exact add_right_cancel hh
  have hcard := Fintype.card_le_of_injective code inj
  have hpowers : 2 ^ (s*s) ≤ 2 ^ (Fintype.card X + Fintype.card Active) := by
    simpa [input, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul,
      pow_add, Nat.mul_comm] using hcard
  have hcount := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).1 hpowers
  omega

theorem clique_bound {G : SimpleGraph (Vert m)}
    (cover : ∀ u v, G.Adj u v → ∃ e : Edge m ⊕ X,
      (leftEnd aₓ e = u ∧ rightEnd bₓ e = v) ∨ (leftEnd aₓ e = v ∧ rightEnd bₓ e = u))
    (h : HasMinorModel (⊤ : SimpleGraph (Fin (2*(s+1)))) G false) :
    3 * (s*s) ≤ 3 * Fintype.card X + 2 * ((s+1)*(s+1)) := by
  classical
  obtain ⟨B₀, hc₀, hd₀, hf₀, -⟩ := h
  let index : Side s ⊕ Side s ≃ Fin (2*(s+1)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, two_mul])
  let B (u : Side s ⊕ Side s) := B₀ (index u)
  let label (v : Vert m) : Side s ⊕ Side s :=
    if h : ∃ u, v ∈ B u then Classical.choose h else .inl 0
  have hl (u : Side s ⊕ Side s) (v : Vert m) (hv : v ∈ B u) : label v = u := by
    have h : ∃ u, v ∈ B u := ⟨u,hv⟩
    simp only [label, dif_pos h]
    by_contra hn
    exact Set.disjoint_left.1 (hd₀ _ _ (fun he => hn (index.injective he)))
      (Classical.choose_spec h) hv
  have endpoints (p : Pair s) : ∃ e : Edge m ⊕ X,
      (leftEnd aₓ e ∈ B (.inl p.1) ∧ rightEnd bₓ e ∈ B (.inr p.2)) ∨
      (rightEnd bₓ e ∈ B (.inl p.1) ∧ leftEnd aₓ e ∈ B (.inr p.2)) := by
    have hne : index (.inl p.1) ≠ index (.inr p.2) := fun he =>
      Sum.inl_ne_inr (index.injective he)
    obtain ⟨u,hu,v,hv,ha⟩ := hf₀ _ _ ((SimpleGraph.top_adj _ _).2 hne)
    obtain ⟨e,he|he⟩ := cover u v ha
    · exact ⟨e, Or.inl ⟨he.1.symm ▸ hu, he.2.symm ▸ hv⟩⟩
    · exact ⟨e, Or.inr ⟨he.2.symm ▸ hu, he.1.symm ▸ hv⟩⟩
  choose r hr using endpoints
  have hlabel (p : Pair s) :
      (label (leftEnd aₓ (r p)) = .inl p.1 ∧ label (rightEnd bₓ (r p)) = .inr p.2) ∨
      (label (rightEnd bₓ (r p)) = .inl p.1 ∧ label (leftEnd aₓ (r p)) = .inr p.2) := by
    rcases hr p with h|h
    · exact Or.inl ⟨hl _ _ h.1, hl _ _ h.2⟩
    · exact Or.inr ⟨hl _ _ h.1, hl _ _ h.2⟩
  let decode (e : Edge m ⊕ X) : Option (Pair s) :=
    match label (leftEnd aₓ e), label (rightEnd bₓ e) with
    | .inl i, .inr j => some (i,j)
    | .inr j, .inl i => some (i,j)
    | _, _ => none
  have dec (p : Pair s) : decode (r p) = some p := by
    rcases hlabel p with h|h <;> simp [decode, h.1, h.2]
  let rep : Pair s ↪ Edge m ⊕ X :=
    ⟨r, by
      intro p q h
      exact Option.some.inj ((dec p).symm.trans ((congrArg decode h).trans (dec q)))⟩
  apply network_bound aₓ bₓ label rep hlabel
  intro x
  obtain ⟨z,hz,hs,hrz⟩ := lift_matrix (leftEnd aₓ) (rightEnd bₓ) cover B
    (fun u => hc₀ (index u)) label hl rep hr (fillMatrix x) (fill_left x) (fill_right x)
  exact ⟨z,hz,hs,fun i j => hrz i.succ j.succ⟩

end Count

end GridDisproof

open OMA.S_arxiv_2410_19295

namespace GridDisproof

theorem minor_transport {U V W : Type} {H : SimpleGraph U} {G : SimpleGraph V}
    {G' : SimpleGraph W} {induced : Bool} (e : G ≃g G') (h : HasMinorModel H G induced) :
    HasMinorModel H G' induced := by
  obtain ⟨B,hc,hd,hf,hb⟩ := h
  refine ⟨fun u => e '' B u, ?_, ?_, ?_, ?_⟩
  · intro u
    exact (e.induce e.toEquiv.bijOn_image).connected_iff.1 (hc u)
  · intro u v he
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.1 (hd _ _ ‹u ≠ v›) hx (e.injective he ▸ hy)
  · intro u v ha
    obtain ⟨x,hx,y,hy,he⟩ := hf u v ha
    exact ⟨e x, ⟨x,hx,rfl⟩, e y, ⟨y,hy,rfl⟩, e.map_adj_iff.2 he⟩
  · rintro hi u v he ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,ha⟩
    exact hb hi u v he ⟨x,hx,y,hy,e.map_adj_iff.1 ha⟩

theorem grid_crop {s m : ℕ} (h : s ≤ m+1) {G : SimpleGraph (Vert m)}
    (hg : squareGrid (m+1) ≤ G) : HasMinorModel (squareGrid s) G false := by
  let f (x : Fin s × Fin s) : Vert m := (x.1.castLE h, x.2.castLE h)
  have hfi : Function.Injective f := by
    intro u v he
    apply Prod.ext
    · exact Fin.ext (congrArg (fun p : Vert m => p.1.val) he)
    · exact Fin.ext (congrArg (fun p : Vert m => p.2.val) he)
  refine ⟨fun u => {f u}, ?_, ?_, ?_, by simp⟩
  · intro u
    let : Nonempty ({f u} : Set (Vert m)) := ⟨⟨f u,rfl⟩⟩
    exact SimpleGraph.Connected.of_subsingleton
  · intro u v he
    simpa using (show f u ≠ f v from fun h' => he (hfi h'))
  · intro u v ha
    refine ⟨f u, rfl, f v, rfl, hg ((grid_adj_values _ _).2 ?_)⟩
    have he := (grid_adj_values _ _).1 ha
    simpa [f, Fin.ext_iff] using he

section Strips

variable {m b r q : ℕ} (rb : m+1 = b*r) (qb : m+1 = q*q)

def stripLabel (r : ℕ) (v : Vert m) : ℕ := v.1.val / r

def group (v : Vert m) : Option (Fin b × Fin q) :=
  if v.1.val % r = 0 then
    some (⟨v.1.val / r, Nat.div_lt_of_lt_mul (by simpa [rb, Nat.mul_comm] using v.1.isLt)⟩,
      ⟨v.2.val / q, Nat.div_lt_of_lt_mul (by simpa [qb] using v.2.isLt)⟩)
  else none

def striped : SimpleGraph (Vert m) :=
  squareGrid (m+1) ⊔ SimpleGraph.fromRel fun v w =>
    ∃ j, group rb qb v = some j ∧ group rb qb w = some j

theorem strip_clique (v w : Vert m) (j : Fin b × Fin q)
    (hv : group rb qb v = some j) (hw : group rb qb w = some j) (hne : v ≠ w) :
    (striped rb qb).Adj v w :=
  Or.inr ⟨hne, Or.inl ⟨j,hv,hw⟩⟩

include rb in
theorem strip_pos : 0 < r := by
  by_contra! h
  have hz : r = 0 := by omega
  simp [hz] at rb

include qb in
theorem width_pos : 0 < q := by
  by_contra! h
  have hz : q = 0 := by omega
  simp [hz] at qb

theorem strip_sep (v w : Vert m) (hv : group rb qb v = none) (hw : group rb qb w = none)
    (h : (striped rb qb).Adj v w) : stripLabel r v = stripLabel r w := by
  have hv' : v.1.val % r ≠ 0 := by
    intro h
    simp [group, h] at hv
  have hw' : w.1.val % r ≠ 0 := by
    intro h
    simp [group, h] at hw
  have step (a : ℕ) (h : (a+1) % r ≠ 0) : a / r = (a+1) / r := by
    apply le_antisymm (Nat.div_le_div_right (by omega))
    apply (Nat.le_div_iff_mul_le (strip_pos rb)).2
    have he := Nat.div_add_mod (a+1) r
    rw [Nat.mul_comm]
    omega
  change (squareGrid (m+1)).Adj v w ∨ _ at h
  rcases h with ha | ⟨_, ⟨j,h1,h2⟩ | ⟨j,h2,h1⟩⟩
  · rcases (grid_adj_values _ _).1 ha with ⟨he,_⟩ | ⟨_,he|he⟩
    · simp [stripLabel, he]
    · change v.1.val / r = w.1.val / r
      rw [← he] at hw' ⊢
      exact step _ hw'
    · change v.1.val / r = w.1.val / r
      rw [← he] at hv' ⊢
      exact (step _ hv').symm
  · simp [hv] at h1
  · simp [hv] at h1

theorem strip_card (rb : m+1 = b*r) (j : ℕ) :
    Nat.card {v : Vert m // stripLabel r v = j} ≤ r*(m+1) := by
  let f (v : {v : Vert m // stripLabel r v = j}) : Fin r × Fin (m+1) :=
    (⟨v.val.1.val % r, Nat.mod_lt _ (strip_pos rb)⟩, v.val.2)
  have hinj : Function.Injective f := by
    intro u v he
    have hmod : u.val.1.val % r = v.val.1.val % r := congrArg (fun p : Fin r × Fin (m+1) => p.1.val) he
    have hdiv : u.val.1.val / r = v.val.1.val / r := u.property.trans v.property.symm
    apply Subtype.ext
    have hsecond : u.val.2 = v.val.2 := congrArg (fun p : Fin r × Fin (m+1) => p.2) he
    refine Prod.ext ?_ hsecond
    apply Fin.ext
    rw [← Nat.div_add_mod u.val.1.val r, ← Nat.div_add_mod v.val.1.val r, hdiv, hmod]
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod] using Nat.card_le_card_of_injective f hinj

abbrev Added (b q : ℕ) := Fin b × Fin q × Fin q × Fin q

def extraPoint (i : Fin b) (j z : Fin q) : Vert m :=
  (⟨i.val * r, by rw [rb]; exact Nat.mul_lt_mul_of_pos_right i.isLt (strip_pos rb)⟩,
    ⟨j.val * q + z.val, by
      rw [qb]
      calc
        j.val*q + z.val < j.val*q + q := Nat.add_lt_add_left z.isLt _
        _ = (j.val+1)*q := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ q*q := Nat.mul_le_mul_right q (by have := j.isLt; omega)⟩)

def extraLeft (e : Added b q) : Vert m := extraPoint rb qb e.1 e.2.1 e.2.2.1
def extraRight (e : Added b q) : Vert m := extraPoint rb qb e.1 e.2.1 e.2.2.2

theorem group_coords (v : Vert m) (j : Fin b × Fin q) (h : group rb qb v = some j) :
    v.1.val = j.1.val*r ∧ v.2.val = j.2.val*q + v.2.val%q := by
  unfold group at h
  split at h
  · rename_i hz
    have he := Option.some.inj h
    have h₁ : v.1.val / r = j.1.val := congrArg (fun p : Fin b × Fin q => p.1.val) he
    have h₂ : v.2.val / q = j.2.val := congrArg (fun p : Fin b × Fin q => p.2.val) he
    constructor
    · simpa [hz, h₁, Nat.mul_comm] using (Nat.div_add_mod v.1.val r).symm
    · simpa [h₂, Nat.mul_comm] using (Nat.div_add_mod v.2.val q).symm
  · cases h

theorem strip_cover (u v : Vert m) (h : (striped rb qb).Adj u v) :
    ∃ e : Edge m ⊕ Added b q,
      (leftEnd (extraLeft rb qb) e = u ∧ rightEnd (extraRight rb qb) e = v) ∨
      (leftEnd (extraLeft rb qb) e = v ∧ rightEnd (extraRight rb qb) e = u) := by
  have extra (j : Fin b × Fin q) (hu : group rb qb u = some j) (hv : group rb qb v = some j) :
      ∃ e : Added b q, extraLeft rb qb e = u ∧ extraRight rb qb e = v := by
    let p : Fin q := ⟨u.2.val%q,Nat.mod_lt _ (width_pos qb)⟩
    let z : Fin q := ⟨v.2.val%q,Nat.mod_lt _ (width_pos qb)⟩
    obtain ⟨h₁,h₂⟩ := group_coords rb qb u j hu
    obtain ⟨h₃,h₄⟩ := group_coords rb qb v j hv
    exact ⟨(j.1,j.2,p,z),Prod.ext (Fin.ext h₁.symm) (Fin.ext h₂.symm),
      Prod.ext (Fin.ext h₃.symm) (Fin.ext h₄.symm)⟩
  change (squareGrid (m+1)).Adj u v ∨ _ at h
  rcases h with ha | ⟨_, ⟨j,hu,hv⟩ | ⟨j,hv,hu⟩⟩
  · obtain ⟨e,he⟩ := grid_edges ha
    exact ⟨.inl e, he⟩
  · obtain ⟨e,he⟩ := extra j hu hv
    exact ⟨.inr e, Or.inl he⟩
  · obtain ⟨e,he⟩ := extra j hu hv
    exact ⟨.inr e, Or.inl he⟩

end Strips

/-- Complete consecutive blocks in each marked row to cliques. For side p^8,
the strips and the added edge budget have size at most p^14, while there are
p^6 separator cliques. Both forbidden minor orders can therefore be O(p^7). -/
theorem counterexample (C : ℕ) (hC : 0 < C) :
    ∃ k t n : ℕ, ∃ G : SimpleGraph (Fin n), 0 < k ∧ 0 < t ∧
      HasMinorModel (squareGrid (C*(k+t))) G false ∧
      ¬HasMinorModel (squareGrid k) G true ∧
      ¬HasMinorModel (⊤ : SimpleGraph (Fin t)) G false := by
  let p := 16*C
  let b := p^2
  let q := p^4
  let r := p^6
  let m := p^8 - 1
  let d := p^7
  let s := 4*d
  let k := 4*d
  let t := 2*(s+1)
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hp' : 0 < p := by omega
  have hd : 2 ≤ d := by
    change 2 ≤ p^7
    exact hp.trans (Nat.le_self_pow (by decide) _)
  have hs : m+1 = p^8 := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega)))
  have hrb : m+1 = b*r := by rw [hs]; dsimp [b,r]; ring
  have hqb : m+1 = q*q := by rw [hs]; dsimp [q]; ring
  have hsize : C*(k+t) ≤ m+1 := by
    rw [hs]
    calc
      C*(k+t) ≤ C*(16*d) := Nat.mul_le_mul_left _ (by dsimp [t,s,k]; omega)
      _ = p^8 := by
        change C*(16*p^7) = p^8
        rw [show p^8 = p^7*p from pow_succ p 7]
        rw [show p = 16*C from rfl]
        ring
  have hG : squareGrid (m+1) ≤ striped hrb hqb := le_sup_left
  have hcap : r*(m+1) = d*d := by rw [hs]; dsimp [r,d]; ring
  have hgroups : Fintype.card (Fin b × Fin q) ≤ d := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have he : b*q = p^6 := by dsimp [b,q]; ring
    rw [he]
    change p^6 ≤ p^7
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hnInd : ¬HasMinorModel (squareGrid k) (striped hrb hqb) true := by
    intro h
    have hk : 2*Fintype.card (Fin b × Fin q) < k := by dsimp [k]; omega
    have hle := induced_strip_bound k (r*(m+1)) (stripLabel r) (group hrb hqb)
      (strip_clique hrb hqb) (strip_sep hrb hqb) (strip_card hrb) hk h
    have ha : 2*d ≤ k - 2*Fintype.card (Fin b × Fin q) := by dsimp [k]; omega
    have hb := (Nat.mul_le_mul_left k ha).trans (hle.trans_eq hcap)
    change 4*d*(2*d) ≤ d*d at hb
    nlinarith [Nat.mul_pos (by omega : 0 < d) (by omega : 0 < d)]
  have hnClique : ¬HasMinorModel (⊤ : SimpleGraph (Fin t)) (striped hrb hqb) false := by
    intro h
    have hb := clique_bound (extraLeft hrb hqb) (extraRight hrb hqb) (strip_cover hrb hqb) h
    have hc : Fintype.card (Added b q) = d*d := by
      simp only [Added, Fintype.card_prod, Fintype.card_fin]
      dsimp [b,q,d]
      ring
    rw [hc] at hb
    change 3*(4*d*(4*d)) ≤ 3*(d*d) + 2*((4*d+1)*(4*d+1)) at hb
    nlinarith [Nat.mul_le_mul_left d hd]
  let G := striped hrb hqb
  let n := Fintype.card (Vert m)
  let e := G.overFinIso (n := n) rfl
  refine ⟨k,t,n,G.overFin rfl,?_,?_,minor_transport e (grid_crop hsize hG),?_,?_⟩
  · dsimp [k]; omega
  · dsimp [t]; omega
  · exact fun h => hnInd (minor_transport e.symm h)
  · exact fun h => hnClique (minor_transport e.symm h)

end GridDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_19295.main) := by
  rintro ⟨C,hC,h⟩
  obtain ⟨k,t,n,G,hk,ht,hgrid,hi,hc⟩ := GridDisproof.counterexample C hC
  exact (h k t n G hk ht hgrid).elim hi hc
