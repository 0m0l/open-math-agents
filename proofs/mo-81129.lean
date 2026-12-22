import OMAStatements.S_mo_81129
import Mathlib

namespace OMA.MO81129

open OMA.S_mo_81129

open OMA.S_mo_81129

theorem isf_eq : ∀ {n : Nat} (f : Fin n → Int), intSumFin f = ∑ i, f i := by
  intro n
  induction n with
  | zero =>
    intro f
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  | succ m ih =>
    intro f
    rw [Fin.sum_univ_succ, ← ih]
    rfl

theorem cd_eq {n : Nat} (M : IntMatrix n) (Z : Cycle n) (i : Fin n) :
    cycleDot M Z i = ∑ j, (Z j : Int) * M.entry j i := isf_eq _

theorem od_eq {n : Nat} (M : IntMatrix n) (i : Fin n) :
    offDiagSum M i = ∑ j, (if j = i then 0 else M.entry j i) := isf_eq _

theorem self_eq {n : Nat} (M : IntMatrix n) (Z : Cycle n) :
    cycleSelfInt M Z = ∑ i, (Z i : Int) * cycleDot M Z i := isf_eq _

def Conn {n : Nat} (M : IntMatrix n) (u v : Fin n) : Prop := ∃ k : Nat, ReachableIn M k u v

theorem conn_refl {n : Nat} (M : IntMatrix n) (u : Fin n) : Conn M u u := ⟨0, rfl⟩

theorem conn_step {n : Nat} (M : IntMatrix n) {u w v : Fin n} (h : Conn M u w) (ha : Adj M w v) :
    Conn M u v := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, Or.inr ⟨w, hk, ha⟩⟩

theorem reach_trans {n : Nat} (M : IntMatrix n) {u w : Fin n} {k : Nat} (h1 : ReachableIn M k u w) :
    ∀ (l : Nat) (v : Fin n), ReachableIn M l w v → Conn M u v := by
  intro l
  induction l with
  | zero =>
    intro v h2
    have h3 : w = v := h2
    rw [← h3]
    exact ⟨k, h1⟩
  | succ l ih =>
    intro v h2
    have h' : ReachableIn M l w v ∨ ∃ x : Fin n, ReachableIn M l w x ∧ Adj M x v := h2
    rcases h' with h3 | ⟨x, h3, ha⟩
    · exact ih v h3
    · exact conn_step M (ih x h3) ha

theorem conn_trans {n : Nat} (M : IntMatrix n) {u w v : Fin n} (h1 : Conn M u w) (h2 : Conn M w v) :
    Conn M u v := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact reach_trans M hk l v hl

theorem adj_symm {n : Nat} (M : IntMatrix n) {i j : Fin n} (h : Adj M i j) : Adj M j i :=
  ⟨fun e => h.1 e.symm, by rw [M.symm j i]; exact h.2⟩

theorem conn_symm {n : Nat} (M : IntMatrix n) :
    ∀ (k : Nat) (u v : Fin n), ReachableIn M k u v → Conn M v u := by
  intro k
  induction k with
  | zero =>
    intro u v h
    have h3 : u = v := h
    rw [h3]
    exact conn_refl M v
  | succ k ih =>
    intro u v h
    have h' : ReachableIn M k u v ∨ ∃ x : Fin n, ReachableIn M k u x ∧ Adj M x v := h
    rcases h' with h2 | ⟨x, h2, ha⟩
    · exact ih u v h2
    · exact conn_trans M (conn_step M (conn_refl M v) (adj_symm M ha)) (ih u x h2)

theorem conn_of_root {n : Nat} (M : IntMatrix n) (r : Fin n) (h : ∀ v, Conn M r v) :
    IsConnected M := by
  intro u v
  obtain ⟨k, hk⟩ := h u
  exact conn_trans M (conn_symm M k r u hk) (h v)

theorem zero_spread {n : Nat} (M : IntMatrix n) (Z : Cycle n) (hanti : IsAntinef M Z) {i j : Fin n}
    (hi : Z i = 0) (ha : Adj M i j) : Z j = 0 := by
  have h1 := hanti i
  rw [cd_eq] at h1
  have hnn : ∀ x ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (Z x : Int) * M.entry x i := by
    intro x _
    by_cases hx : x = i
    · have h0 : (Z x : Int) * M.entry x i = 0 := by rw [hx, hi, Nat.cast_zero, zero_mul]
      exact le_of_eq h0.symm
    · exact mul_nonneg (Int.natCast_nonneg _) (M.off_nonneg x i hx)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm h1 (Finset.sum_nonneg hnn)) j (Finset.mem_univ j)
  have h3 : 1 ≤ M.entry j i := by
    rw [M.symm j i]
    exact ha.2
  have h4 : (Z j : Int) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · omega
  exact_mod_cast h4

theorem all_pos {n : Nat} (M : IntMatrix n) (hc : IsConnected M) (Z : Cycle n) (hp : IsPosCycle Z)
    (hanti : IsAntinef M Z) (i : Fin n) : 1 ≤ Z i := by
  by_contra hlt
  have hi : Z i = 0 := by omega
  have hsp : ∀ (k : Nat) (v : Fin n), ReachableIn M k i v → Z v = 0 := by
    intro k
    induction k with
    | zero =>
      intro v h
      have h3 : i = v := h
      rw [← h3]
      exact hi
    | succ k ih =>
      intro v h
      have h' : ReachableIn M k i v ∨ ∃ x : Fin n, ReachableIn M k i x ∧ Adj M x v := h
      rcases h' with h2 | ⟨x, h2, ha⟩
      · exact ih v h2
      · exact zero_spread M Z hanti (ih x h2) ha
  obtain ⟨i0, h0⟩ := hp
  obtain ⟨k, hk⟩ := hc i i0
  have h5 := hsp k i0 hk
  omega

theorem sum_ind {n : Nat} (a : Fin n) (c : Int) :
    ∑ j : Fin n, (if j = a then c else 0) = c := by
  rw [Finset.sum_eq_single a]
  · exact if_pos rfl
  · intro j _ hj
    exact if_neg hj
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem dot_ones {n : Nat} (M : IntMatrix n) (i : Fin n) :
    cycleDot M (onesCycle n) i = offDiagSum M i + M.entry i i := by
  rw [cd_eq, od_eq]
  have h : ∀ j : Fin n, ((onesCycle n j : Nat) : Int) * M.entry j i =
      (if j = i then 0 else M.entry j i) + (if j = i then M.entry i i else 0) := by
    intro j
    show ((1 : Nat) : Int) * M.entry j i = _
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj, hj, Nat.cast_one, one_mul, zero_add]
    · rw [if_neg hj, if_neg hj, Nat.cast_one, one_mul, add_zero]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, sum_ind]

theorem ones_fund_iff (n : Nat) (hn : 1 ≤ n) (M : IntMatrix n) (hc : IsConnected M) :
    (IsFundamentalCycle M (onesCycle n) ↔ ∀ i : Fin n, offDiagSum M i ≤ -M.entry i i) := by
  constructor
  · intro h i
    have h1 := h.2.1 i
    rw [dot_ones] at h1
    omega
  · intro h
    refine ⟨⟨⟨0, by omega⟩, le_refl 1⟩, ?_, ?_⟩
    · intro i
      rw [dot_ones]
      have h1 := h i
      omega
    · intro W hp ha i
      exact all_pos M hc W hp ha i

theorem part1 : Part1ArtinFundamentalCycleCriterion := by
  refine ⟨fun n M hc Z hp ha i => all_pos M hc Z hp ha i, ?_, ones_fund_iff, ?_⟩
  · intro n M Z1 Z2 h1 h2 i
    exact Nat.le_antisymm (h1.2.2 Z2 h2.1 h2.2.1 i) (h2.2.2 Z1 h1.1 h1.2.1 i)
  · intro n hn M hc hcr
    rw [ones_fund_iff n hn M hc]
    constructor
    · intro h i
      have h1 := h i
      rw [hcr.1 i] at h1
      omega
    · intro h i
      rw [hcr.1 i]
      have h1 := h i
      omega

theorem sum_ne_one {n : Nat} (a : Fin n) :
    ∑ j : Fin n, (if j = a then (0 : Int) else 1) = (n : Int) - 1 := by
  have h2 : ∑ j : Fin n, ((if j = a then (0 : Int) else 1) + (if j = a then (1 : Int) else 0)) =
      (n : Int) := by
    have h3 : ∀ j : Fin n,
        ((if j = a then (0 : Int) else 1) + (if j = a then (1 : Int) else 0)) = 1 := by
      intro j
      by_cases hj : j = a
      · rw [if_pos hj, if_pos hj, zero_add]
      · rw [if_neg hj, if_neg hj, add_zero]
    rw [Finset.sum_congr rfl (fun j _ => h3 j)]
    simp
  rw [Finset.sum_add_distrib, sum_ind] at h2
  linarith

theorem star_entry (d k : Nat) (hk : 2 ≤ k) (i j : Fin (d + 1)) : (matStar d k hk).entry i j =
    if i = j then (if i.1 = 0 then -(k : Int) else -2) else if i.1 = 0 ∨ j.1 = 0 then 1 else 0 :=
  rfl

theorem star_od0 (d k : Nat) (hk : 2 ≤ k) :
    offDiagSum (matStar d k hk) ⟨0, by omega⟩ = (d : Int) := by
  rw [od_eq]
  have h : ∀ j : Fin (d + 1), (if j = (⟨0, by omega⟩ : Fin (d + 1)) then (0 : Int)
      else (matStar d k hk).entry j ⟨0, by omega⟩) = if j = ⟨0, by omega⟩ then 0 else 1 := by
    intro j
    by_cases hj : j = ⟨0, by omega⟩
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, star_entry, if_neg hj, if_pos (Or.inr rfl)]
  rw [Finset.sum_congr rfl (fun j _ => h j), sum_ne_one]
  push_cast
  ring

theorem star_od_leaf (d k : Nat) (hk : 2 ≤ k) (i : Fin (d + 1)) (hi : i.val ≠ 0) :
    offDiagSum (matStar d k hk) i = 1 := by
  have hne : (⟨0, by omega⟩ : Fin (d + 1)) ≠ i := fun e => hi (by rw [← e])
  rw [od_eq, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d + 1))]
  · rw [if_neg hne, star_entry, if_neg hne, if_pos (Or.inl rfl)]
  · intro j _ hj
    by_cases hji : j = i
    · exact if_pos hji
    · rw [if_neg hji, star_entry, if_neg hji, if_neg]
      intro h
      rcases h with h | h
      · exact hj (Fin.ext h)
      · exact hi h
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem part4 : Part4StarGraphThreshold := by
  intro d k hk
  have hconn : IsConnected (matStar d k hk) := by
    apply conn_of_root _ ⟨0, by omega⟩
    intro v
    by_cases hv : v.val = 0
    · have e : v = ⟨0, by omega⟩ := Fin.ext hv
      rw [e]
      exact conn_refl _ _
    · have hne : (⟨0, by omega⟩ : Fin (d + 1)) ≠ v := fun e => hv (by rw [← e])
      have e1 : (matStar d k hk).entry ⟨0, by omega⟩ v = 1 := by
        rw [star_entry, if_neg hne, if_pos (Or.inl rfl)]
      exact conn_step _ (conn_refl _ _) ⟨hne, le_of_eq e1.symm⟩
  refine ⟨hconn, ?_⟩
  rw [ones_fund_iff (d + 1) (by omega) (matStar d k hk) hconn]
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩
    rw [star_od0, star_entry, if_pos rfl, if_pos rfl] at h0
    omega
  · intro h i
    by_cases hi : i.val = 0
    · have e : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [e, star_od0, star_entry, if_pos rfl, if_pos rfl]
      omega
    · rw [star_od_leaf d k hk i hi, star_entry, if_pos rfl, if_neg hi]
      omega

noncomputable def toP : IntPoly → Polynomial Int
  | [] => 0
  | a :: ps => Polynomial.C a + Polynomial.X * toP ps

theorem coeff_toP : ∀ (p : IntPoly) (k : Nat), (toP p).coeff k = polyCoeff p k := by
  intro p
  induction p with
  | nil =>
    intro k
    show (0 : Polynomial Int).coeff k = 0
    exact Polynomial.coeff_zero k
  | cons a ps ih =>
    intro k
    cases k with
    | zero =>
      show (Polynomial.C a + Polynomial.X * toP ps).coeff 0 = a
      rw [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero]
    | succ k =>
      show (Polynomial.C a + Polynomial.X * toP ps).coeff (k + 1) = polyCoeff ps k
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add, ih]

theorem toP_eq_iff (p q : IntPoly) : toP p = toP q ↔ polyEq p q := by
  rw [Polynomial.ext_iff]
  constructor
  · intro h k
    rw [← coeff_toP, ← coeff_toP]
    exact h k
  · intro h k
    rw [coeff_toP, coeff_toP]
    exact h k

theorem toP_add : ∀ p q : IntPoly, toP (polyAdd p q) = toP p + toP q := by
  intro p
  induction p with
  | nil =>
    intro q
    show toP q = 0 + toP q
    rw [zero_add]
  | cons a ps ih =>
    intro q
    cases q with
    | nil =>
      show toP (a :: ps) = toP (a :: ps) + 0
      rw [add_zero]
    | cons b qs =>
      show Polynomial.C (a + b) + Polynomial.X * toP (polyAdd ps qs) =
        (Polynomial.C a + Polynomial.X * toP ps) + (Polynomial.C b + Polynomial.X * toP qs)
      rw [ih qs, Polynomial.C_add]
      ring

theorem toP_scale (c : Int) : ∀ p : IntPoly, toP (polyScale c p) = Polynomial.C c * toP p := by
  intro p
  induction p with
  | nil =>
    show (0 : Polynomial Int) = Polynomial.C c * 0
    rw [mul_zero]
  | cons a ps ih =>
    show Polynomial.C (c * a) + Polynomial.X * toP (polyScale c ps) =
      Polynomial.C c * (Polynomial.C a + Polynomial.X * toP ps)
    rw [ih, Polynomial.C_mul]
    ring

theorem toP_mul : ∀ p q : IntPoly, toP (polyMul p q) = toP p * toP q := by
  intro p
  induction p with
  | nil =>
    intro q
    show (0 : Polynomial Int) = 0 * toP q
    rw [zero_mul]
  | cons a ps ih =>
    intro q
    show toP (polyAdd (polyScale a q) (0 :: polyMul ps q)) =
      (Polynomial.C a + Polynomial.X * toP ps) * toP q
    rw [toP_add, toP_scale]
    show Polynomial.C a * toP q + (Polynomial.C 0 + Polynomial.X * toP (polyMul ps q)) = _
    rw [ih, Polynomial.C_0]
    ring

theorem part3 : Part3ExplicitBlowupRings := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    constructor
    · apply (toP_eq_iff _ _).mp
      show toP (polyMul a.1 b.1) = toP (polyMul b.1 a.1)
      rw [toP_mul, toP_mul, mul_comm]
    · apply (toP_eq_iff _ _).mp
      show toP (polyAdd (polyMul a.1 b.2) (polyMul a.2 b.1)) =
        toP (polyAdd (polyMul b.1 a.2) (polyMul b.2 a.1))
      simp only [toP_add, toP_mul]
      ring
  · intro a b c
    constructor
    · apply (toP_eq_iff _ _).mp
      show toP (polyMul (polyMul a.1 b.1) c.1) = toP (polyMul a.1 (polyMul b.1 c.1))
      simp only [toP_mul]
      ring
    · apply (toP_eq_iff _ _).mp
      show toP (polyAdd (polyMul (polyMul a.1 b.1) c.2)
          (polyMul (polyAdd (polyMul a.1 b.2) (polyMul a.2 b.1)) c.1)) =
        toP (polyAdd (polyMul a.1 (polyAdd (polyMul b.1 c.2) (polyMul b.2 c.1)))
          (polyMul a.2 (polyMul b.1 c.1)))
      simp only [toP_add, toP_mul]
      ring
  · intro h
    exact absurd (h.2 0) (by decide)
  · constructor
    · intro k
      rfl
    · intro k
      cases k with
      | zero => rfl
      | succ k => rfl
  · intro p q h
    have h1 : toP p * toP q = 0 := by
      rw [← toP_mul]
      exact (toP_eq_iff _ _).mpr h
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl ((toP_eq_iff p []).mp h2)
    · exact Or.inr ((toP_eq_iff q []).mp h2)
  · intro p h
    have h1 : toP p * toP p = 0 := by
      rw [← toP_mul]
      exact (toP_eq_iff _ _).mpr h
    exact (toP_eq_iff p []).mp (mul_self_eq_zero.mp h1)

theorem dot_exact {n : Nat} (M : IntMatrix n) (W : Cycle n) (i : Fin n) (T : Finset (Fin n))
    (hi : i ∉ T) (h0 : ∀ j : Fin n, j ≠ i → j ∉ T → M.entry j i = 0) :
    cycleDot M W i = (W i : Int) * M.entry i i + ∑ j ∈ T, (W j : Int) * M.entry j i := by
  have e := Finset.sum_insert (f := fun j => (W j : Int) * M.entry j i) hi
  have h2 : ∑ j ∈ insert i T, (W j : Int) * M.entry j i = ∑ j, (W j : Int) * M.entry j i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [h0 j (fun e1 => hj (by rw [e1]; exact Finset.mem_insert_self i T))
      (fun hm => hj (Finset.mem_insert_of_mem hm)), mul_zero]
  rw [cd_eq]
  exact h2.symm.trans e

theorem dotv0 {n : Nat} (M : IntMatrix n) (W : Cycle n) (y : Nat) (hy : y < n)
    (h0 : ∀ (j : Nat) (hj : j < n), j ≠ y → M.entry ⟨j, hj⟩ ⟨y, hy⟩ = 0) :
    cycleDot M W ⟨y, hy⟩ = (W ⟨y, hy⟩ : Int) * M.entry ⟨y, hy⟩ ⟨y, hy⟩ := by
  rw [dot_exact M W ⟨y, hy⟩ ∅ (by simp)
    (fun j hji _ => h0 j.val j.isLt (fun e => hji (Fin.ext e))), Finset.sum_empty, add_zero]

theorem dotv1 {n : Nat} (M : IntMatrix n) (W : Cycle n) (y x : Nat) (hy : y < n) (hx : x < n)
    (hxy : x ≠ y)
    (h0 : ∀ (j : Nat) (hj : j < n), j ≠ y → j ≠ x → M.entry ⟨j, hj⟩ ⟨y, hy⟩ = 0) :
    cycleDot M W ⟨y, hy⟩ = (W ⟨y, hy⟩ : Int) * M.entry ⟨y, hy⟩ ⟨y, hy⟩ +
      (W ⟨x, hx⟩ : Int) * M.entry ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hi : (⟨y, hy⟩ : Fin n) ∉ ({⟨x, hx⟩} : Finset (Fin n)) := by
    rw [Finset.mem_singleton]
    intro e
    exact hxy (Fin.val_eq_of_eq e).symm
  rw [dot_exact M W ⟨y, hy⟩ {⟨x, hx⟩} hi
    (fun j hji hjT => h0 j.val j.isLt (fun e => hji (Fin.ext e))
      (fun e => hjT (Finset.mem_singleton.mpr (Fin.ext e)))), Finset.sum_singleton]

theorem dotv2 {n : Nat} (M : IntMatrix n) (W : Cycle n) (y x1 x2 : Nat) (hy : y < n)
    (h1 : x1 < n) (h2 : x2 < n) (n1 : x1 ≠ y) (n2 : x2 ≠ y) (n12 : x1 ≠ x2)
    (h0 : ∀ (j : Nat) (hj : j < n), j ≠ y → j ≠ x1 → j ≠ x2 → M.entry ⟨j, hj⟩ ⟨y, hy⟩ = 0) :
    cycleDot M W ⟨y, hy⟩ = (W ⟨y, hy⟩ : Int) * M.entry ⟨y, hy⟩ ⟨y, hy⟩ +
      ((W ⟨x1, h1⟩ : Int) * M.entry ⟨x1, h1⟩ ⟨y, hy⟩ +
        (W ⟨x2, h2⟩ : Int) * M.entry ⟨x2, h2⟩ ⟨y, hy⟩) := by
  have hi : (⟨y, hy⟩ : Fin n) ∉ ({⟨x1, h1⟩, ⟨x2, h2⟩} : Finset (Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · exact n1 (Fin.val_eq_of_eq e).symm
    · exact n2 (Fin.val_eq_of_eq e).symm
  have h12 : (⟨x1, h1⟩ : Fin n) ≠ ⟨x2, h2⟩ := fun e => n12 (Fin.val_eq_of_eq e)
  rw [dot_exact M W ⟨y, hy⟩ {⟨x1, h1⟩, ⟨x2, h2⟩} hi
    (fun j hji hjT => h0 j.val j.isLt (fun e => hji (Fin.ext e))
      (fun e => hjT (Finset.mem_insert.mpr (Or.inl (Fin.ext e))))
      (fun e => hjT (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext e)))))),
    Finset.sum_pair h12]

theorem dotv3 {n : Nat} (M : IntMatrix n) (W : Cycle n) (y x1 x2 x3 : Nat) (hy : y < n)
    (h1 : x1 < n) (h2 : x2 < n) (h3 : x3 < n) (n1 : x1 ≠ y) (n2 : x2 ≠ y) (n3 : x3 ≠ y)
    (n12 : x1 ≠ x2) (n13 : x1 ≠ x3) (n23 : x2 ≠ x3)
    (h0 : ∀ (j : Nat) (hj : j < n), j ≠ y → j ≠ x1 → j ≠ x2 → j ≠ x3 →
      M.entry ⟨j, hj⟩ ⟨y, hy⟩ = 0) :
    cycleDot M W ⟨y, hy⟩ = (W ⟨y, hy⟩ : Int) * M.entry ⟨y, hy⟩ ⟨y, hy⟩ +
      ((W ⟨x1, h1⟩ : Int) * M.entry ⟨x1, h1⟩ ⟨y, hy⟩ +
        ((W ⟨x2, h2⟩ : Int) * M.entry ⟨x2, h2⟩ ⟨y, hy⟩ +
          (W ⟨x3, h3⟩ : Int) * M.entry ⟨x3, h3⟩ ⟨y, hy⟩)) := by
  have hi : (⟨y, hy⟩ : Fin n) ∉ ({⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩} : Finset (Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact n1 (Fin.val_eq_of_eq e).symm
    · exact n2 (Fin.val_eq_of_eq e).symm
    · exact n3 (Fin.val_eq_of_eq e).symm
  have ha : (⟨x1, h1⟩ : Fin n) ∉ ({⟨x2, h2⟩, ⟨x3, h3⟩} : Finset (Fin n)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · exact n12 (Fin.val_eq_of_eq e)
    · exact n13 (Fin.val_eq_of_eq e)
  have h23 : (⟨x2, h2⟩ : Fin n) ≠ ⟨x3, h3⟩ := fun e => n23 (Fin.val_eq_of_eq e)
  rw [dot_exact M W ⟨y, hy⟩ {⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩} hi
    (fun j hji hjT => h0 j.val j.isLt (fun e => hji (Fin.ext e))
      (fun e => hjT (Finset.mem_insert.mpr (Or.inl (Fin.ext e))))
      (fun e => hjT (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl (Fin.ext e))))))
      (fun e => hjT (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (Fin.ext e)))))))),
    Finset.sum_insert ha, Finset.sum_pair h23]

theorem adj_of {n : Nat} (M : IntMatrix n) (x y : Nat) (hx : x < n) (hy : y < n) (hne : x ≠ y)
    (he : M.entry ⟨x, hx⟩ ⟨y, hy⟩ = 1) : Adj M ⟨x, hx⟩ ⟨y, hy⟩ :=
  ⟨fun e => hne (Fin.val_eq_of_eq e), le_of_eq he.symm⟩

theorem sum_ind_val {n : Nat} (x : Nat) (hx : x < n) (c : Int) :
    ∑ j : Fin n, (if j.val = x then c else 0) = c := by
  rw [Finset.sum_eq_single (⟨x, hx⟩ : Fin n)]
  · exact if_pos rfl
  · intro j _ hj
    exact if_neg (fun e => hj (Fin.ext e))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ones_val (n : Nat) (x : Fin n) : onesCycle n x = 1 := rfl

theorem matA_diag (n x : Nat) (hx : x < n) : (matA n).entry ⟨x, hx⟩ ⟨x, hx⟩ = -2 := by
  show (if (⟨x, hx⟩ : Fin n) = ⟨x, hx⟩ then (-2 : Int) else _) = -2
  exact if_pos rfl

theorem matA_e1 (n x y : Nat) (hx : x < n) (hy : y < n) (hne : x ≠ y)
    (hc : x + 1 = y ∨ y + 1 = x) : (matA n).entry ⟨x, hx⟩ ⟨y, hy⟩ = 1 := by
  show (if (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩ then (-2 : Int)
    else if x + 1 = y ∨ y + 1 = x then 1 else 0) = 1
  rw [if_neg (fun e => hne (Fin.val_eq_of_eq e)), if_pos hc]

theorem matA_e0 (n x y : Nat) (hx : x < n) (hy : y < n) (hne : x ≠ y)
    (hc : ¬ (x + 1 = y ∨ y + 1 = x)) : (matA n).entry ⟨x, hx⟩ ⟨y, hy⟩ = 0 := by
  show (if (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩ then (-2 : Int)
    else if x + 1 = y ∨ y + 1 = x then 1 else 0) = 0
  rw [if_neg (fun e => hne (Fin.val_eq_of_eq e)), if_neg hc]

theorem A_dot0 (n : Nat) (W : Cycle n) (hn : n = 1) (h0 : 0 < n) :
    cycleDot (matA n) W ⟨0, h0⟩ = -2 * (W ⟨0, h0⟩ : Int) := by
  rw [dotv0 (matA n) W 0 h0 (fun j hj h => absurd h (by omega)), matA_diag]
  ring

theorem A_dotL (n : Nat) (W : Cycle n) (h0 : 0 < n) (h1 : 1 < n) :
    cycleDot (matA n) W ⟨0, h0⟩ = -2 * (W ⟨0, h0⟩ : Int) + (W ⟨1, h1⟩ : Int) := by
  rw [dotv1 (matA n) W 0 1 h0 h1 (by omega)
    (fun j hj a b => matA_e0 n j 0 hj h0 a (by omega)), matA_diag,
    matA_e1 n 1 0 h1 h0 (by omega) (by omega)]
  ring

theorem A_dotR (n : Nat) (W : Cycle n) (y : Nat) (hy : y < n) (hm : y - 1 < n) (h1 : 1 ≤ y)
    (h2 : y + 1 = n) :
    cycleDot (matA n) W ⟨y, hy⟩ = -2 * (W ⟨y, hy⟩ : Int) + (W ⟨y - 1, hm⟩ : Int) := by
  rw [dotv1 (matA n) W y (y - 1) hy hm (by omega)
    (fun j hj a b => matA_e0 n j y hj hy a (by omega)), matA_diag,
    matA_e1 n (y - 1) y hm hy (by omega) (by omega)]
  ring

theorem A_dotM (n : Nat) (W : Cycle n) (y : Nat) (hy : y < n) (hm : y - 1 < n) (hp : y + 1 < n)
    (h1 : 1 ≤ y) :
    cycleDot (matA n) W ⟨y, hy⟩ =
      -2 * (W ⟨y, hy⟩ : Int) + (W ⟨y - 1, hm⟩ : Int) + (W ⟨y + 1, hp⟩ : Int) := by
  rw [dotv2 (matA n) W y (y - 1) (y + 1) hy hm hp (by omega) (by omega) (by omega)
    (fun j hj a b c => matA_e0 n j y hj hy a (by omega)), matA_diag,
    matA_e1 n (y - 1) y hm hy (by omega) (by omega),
    matA_e1 n (y + 1) y hp hy (by omega) (by omega)]
  ring

theorem A_dot_ones (n : Nat) (hn : 1 ≤ n) (y : Nat) (hy : y < n) :
    cycleDot (matA n) (onesCycle n) ⟨y, hy⟩ =
      (if y = 0 then -1 else 0) + (if y = n - 1 then -1 else 0) := by
  by_cases h0 : y = 0
  · subst h0
    by_cases h1 : n = 1
    · rw [A_dot0 n _ h1 hy, if_pos rfl, if_pos (by omega)]
      simp only [ones_val]
      norm_num
    · rw [A_dotL n _ hy (by omega), if_pos rfl, if_neg (by omega)]
      simp only [ones_val]
      norm_num
  · by_cases h1 : y = n - 1
    · rw [A_dotR n _ y hy (by omega) (by omega) (by omega), if_neg h0, if_pos h1]
      simp only [ones_val]
      norm_num
    · rw [A_dotM n _ y hy (by omega) (by omega) (by omega), if_neg h0, if_neg h1]
      simp only [ones_val]
      norm_num

theorem A_conn (n : Nat) (hn : 1 ≤ n) : IsConnected (matA n) := by
  have h0 : 0 < n := by omega
  apply conn_of_root _ ⟨0, h0⟩
  have h : ∀ (y : Nat) (hy : y < n), Conn (matA n) ⟨0, h0⟩ ⟨y, hy⟩ := by
    intro y
    induction y with
    | zero =>
      intro hy
      exact conn_refl _ _
    | succ y ih =>
      intro hy
      exact conn_step _ (ih (by omega)) (adj_of (matA n) y (y + 1) (by omega) hy (by omega)
        (matA_e1 n y (y + 1) (by omega) hy (by omega) (by omega)))
  intro v
  exact h v.val v.isLt

theorem partA (n : Nat) (hn : 1 ≤ n) : IsConnected (matA n) ∧ IsCrepant (matA n) ∧
    IsFundamentalCycle (matA n) (onesCycle n) ∧ cycleSelfInt (matA n) (onesCycle n) = -2 := by
  have hc := A_conn n hn
  have h0 : 0 < n := by omega
  refine ⟨hc, ⟨?_, ?_⟩, ⟨⟨⟨0, h0⟩, le_refl 1⟩, ?_, fun W hp ha i => all_pos _ hc W hp ha i⟩, ?_⟩
  · intro i
    show (if i = i then (-2 : Int) else _) = -2
    exact if_pos rfl
  · intro i j hij
    have e : (matA n).entry i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := if_neg hij
    rw [e]
    split_ifs
    · right
      rfl
    · left
      rfl
  · intro i
    have h2 : cycleDot (matA n) (onesCycle n) i =
        (if i.val = 0 then -1 else 0) + (if i.val = n - 1 then -1 else 0) :=
      A_dot_ones n hn i.val i.isLt
    rw [h2]
    split_ifs <;> norm_num
  · have h : ∀ i : Fin n, ((onesCycle n i : Nat) : Int) * cycleDot (matA n) (onesCycle n) i =
        (if i.val = 0 then -1 else 0) + (if i.val = n - 1 then -1 else 0) := by
      intro i
      have h1 := A_dot_ones n hn i.val i.isLt
      rw [ones_val, Nat.cast_one, one_mul]
      exact h1
    have e : cycleSelfInt (matA n) (onesCycle n) = -1 + -1 := by
      rw [self_eq, Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib,
        sum_ind_val 0 h0, sum_ind_val (n - 1) (by omega)]
    exact e.trans (by norm_num)

theorem matD_diag (n x : Nat) (hx : x < n) : (matD n).entry ⟨x, hx⟩ ⟨x, hx⟩ = -2 := by
  show (if (⟨x, hx⟩ : Fin n) = ⟨x, hx⟩ then (-2 : Int) else _) = -2
  exact if_pos rfl

theorem matD_e1 (n x y : Nat) (hx : x < n) (hy : y < n) (hne : x ≠ y)
    (hc : (x + 1 = y ∧ y < n - 1) ∨ (y + 1 = x ∧ x < n - 1) ∨
      (x = n - 3 ∧ y = n - 1) ∨ (y = n - 3 ∧ x = n - 1)) :
    (matD n).entry ⟨x, hx⟩ ⟨y, hy⟩ = 1 := by
  show (if (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩ then (-2 : Int)
    else if (x + 1 = y ∧ y < n - 1) ∨ (y + 1 = x ∧ x < n - 1) ∨
      (x = n - 3 ∧ y = n - 1) ∨ (y = n - 3 ∧ x = n - 1) then 1 else 0) = 1
  rw [if_neg (fun e => hne (Fin.val_eq_of_eq e)), if_pos hc]

theorem matD_e0 (n x y : Nat) (hx : x < n) (hy : y < n) (hne : x ≠ y)
    (hc : ¬ ((x + 1 = y ∧ y < n - 1) ∨ (y + 1 = x ∧ x < n - 1) ∨
      (x = n - 3 ∧ y = n - 1) ∨ (y = n - 3 ∧ x = n - 1))) :
    (matD n).entry ⟨x, hx⟩ ⟨y, hy⟩ = 0 := by
  show (if (⟨x, hx⟩ : Fin n) = ⟨y, hy⟩ then (-2 : Int)
    else if (x + 1 = y ∧ y < n - 1) ∨ (y + 1 = x ∧ x < n - 1) ∨
      (x = n - 3 ∧ y = n - 1) ∨ (y = n - 3 ∧ x = n - 1) then 1 else 0) = 0
  rw [if_neg (fun e => hne (Fin.val_eq_of_eq e)), if_neg hc]

theorem D_dot0 (n : Nat) (hn : 4 ≤ n) (W : Cycle n) (h0 : 0 < n) (h1 : 1 < n) :
    cycleDot (matD n) W ⟨0, h0⟩ = -2 * (W ⟨0, h0⟩ : Int) + (W ⟨1, h1⟩ : Int) := by
  rw [dotv1 (matD n) W 0 1 h0 h1 (by omega)
    (fun j hj a b => matD_e0 n j 0 hj h0 a (by omega)), matD_diag,
    matD_e1 n 1 0 h1 h0 (by omega) (by omega)]
  ring

theorem D_dotM (n : Nat) (hn : 4 ≤ n) (W : Cycle n) (y : Nat) (hy : y < n) (hm : y - 1 < n)
    (hp : y + 1 < n) (h1 : 1 ≤ y) (h2 : y + 4 ≤ n) :
    cycleDot (matD n) W ⟨y, hy⟩ =
      -2 * (W ⟨y, hy⟩ : Int) + (W ⟨y - 1, hm⟩ : Int) + (W ⟨y + 1, hp⟩ : Int) := by
  rw [dotv2 (matD n) W y (y - 1) (y + 1) hy hm hp (by omega) (by omega) (by omega)
    (fun j hj a b c => matD_e0 n j y hj hy a (by omega)), matD_diag,
    matD_e1 n (y - 1) y hm hy (by omega) (by omega),
    matD_e1 n (y + 1) y hp hy (by omega) (by omega)]
  ring

theorem D_dotB (n : Nat) (hn : 4 ≤ n) (W : Cycle n) (y : Nat) (hy : y < n) (hm : y - 1 < n)
    (hp : y + 1 < n) (hpp : y + 2 < n) (hyb : y + 3 = n) :
    cycleDot (matD n) W ⟨y, hy⟩ = -2 * (W ⟨y, hy⟩ : Int) + (W ⟨y - 1, hm⟩ : Int) +
      (W ⟨y + 1, hp⟩ : Int) + (W ⟨y + 2, hpp⟩ : Int) := by
  rw [dotv3 (matD n) W y (y - 1) (y + 1) (y + 2) hy hm hp hpp (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (fun j hj a b c d => matD_e0 n j y hj hy a (by omega)), matD_diag,
    matD_e1 n (y - 1) y hm hy (by omega) (by omega),
    matD_e1 n (y + 1) y hp hy (by omega) (by omega),
    matD_e1 n (y + 2) y hpp hy (by omega) (by omega)]
  ring

theorem D_dotP (n : Nat) (hn : 4 ≤ n) (W : Cycle n) (y : Nat) (hy : y < n) (hm : y - 1 < n)
    (h2 : y + 2 = n) :
    cycleDot (matD n) W ⟨y, hy⟩ = -2 * (W ⟨y, hy⟩ : Int) + (W ⟨y - 1, hm⟩ : Int) := by
  rw [dotv1 (matD n) W y (y - 1) hy hm (by omega)
    (fun j hj a b => matD_e0 n j y hj hy a (by omega)), matD_diag,
    matD_e1 n (y - 1) y hm hy (by omega) (by omega)]
  ring

theorem D_dotQ (n : Nat) (hn : 4 ≤ n) (W : Cycle n) (y : Nat) (hy : y < n) (hmm : y - 2 < n)
    (h2 : y + 1 = n) :
    cycleDot (matD n) W ⟨y, hy⟩ = -2 * (W ⟨y, hy⟩ : Int) + (W ⟨y - 2, hmm⟩ : Int) := by
  rw [dotv1 (matD n) W y (y - 2) hy hmm (by omega)
    (fun j hj a b => matD_e0 n j y hj hy a (by omega)), matD_diag,
    matD_e1 n (y - 2) y hmm hy (by omega) (by omega)]
  ring

theorem zD (n x : Nat) (hx : x < n) :
    zFundD n ⟨x, hx⟩ = if x = 0 ∨ x = n - 2 ∨ x = n - 1 then 1 else 2 := rfl

theorem D_dotz (n : Nat) (hn : 4 ≤ n) (y : Nat) (hy : y < n) :
    cycleDot (matD n) (zFundD n) ⟨y, hy⟩ = if y = 1 then -1 else 0 := by
  have z1 : ∀ (x : Nat) (hx : x < n), (x = 0 ∨ x = n - 2 ∨ x = n - 1) →
      zFundD n ⟨x, hx⟩ = 1 := fun x hx h => (zD n x hx).trans (if_pos h)
  have z2 : ∀ (x : Nat) (hx : x < n), ¬ (x = 0 ∨ x = n - 2 ∨ x = n - 1) →
      zFundD n ⟨x, hx⟩ = 2 := fun x hx h => (zD n x hx).trans (if_neg h)
  by_cases c0 : y = 0
  · subst c0
    rw [D_dot0 n hn _ hy (by omega), z1 0 hy (by omega), z2 1 _ (by omega), if_neg (by omega)]
    norm_num
  · by_cases c1 : y + 4 ≤ n
    · rw [D_dotM n hn _ y hy (by omega) (by omega) (by omega) c1, z2 y hy (by omega),
        z2 (y + 1) _ (by omega)]
      by_cases c5 : y = 1
      · rw [z1 (y - 1) _ (by omega), if_pos c5]
        norm_num
      · rw [z2 (y - 1) _ (by omega), if_neg c5]
        norm_num
    · by_cases c2 : y + 3 = n
      · rw [D_dotB n hn _ y hy (by omega) (by omega) (by omega) c2, z2 y hy (by omega),
          z1 (y + 1) _ (by omega), z1 (y + 2) _ (by omega)]
        by_cases c5 : y = 1
        · rw [z1 (y - 1) _ (by omega), if_pos c5]
          norm_num
        · rw [z2 (y - 1) _ (by omega), if_neg c5]
          norm_num
      · by_cases c3 : y + 2 = n
        · rw [D_dotP n hn _ y hy (by omega) c3, z1 y hy (by omega), z2 (y - 1) _ (by omega),
            if_neg (by omega)]
          norm_num
        · rw [D_dotQ n hn _ y hy (by omega) (by omega), z1 y hy (by omega),
            z2 (y - 2) _ (by omega), if_neg (by omega)]
          norm_num

theorem D_conn (n : Nat) (hn : 4 ≤ n) : IsConnected (matD n) := by
  have h0 : 0 < n := by omega
  apply conn_of_root _ ⟨0, h0⟩
  have h : ∀ (y : Nat) (hy : y < n), y + 2 ≤ n → Conn (matD n) ⟨0, h0⟩ ⟨y, hy⟩ := by
    intro y
    induction y with
    | zero =>
      intro hy _
      exact conn_refl _ _
    | succ y ih =>
      intro hy h2
      exact conn_step _ (ih (by omega) (by omega))
        (adj_of (matD n) y (y + 1) (by omega) hy (by omega)
          (matD_e1 n y (y + 1) (by omega) hy (by omega) (by omega)))
  intro v
  have hv0 := v.isLt
  by_cases hv : v.val + 2 ≤ n
  · exact h v.val v.isLt hv
  · have q1 : n - 1 < n := by omega
    have e : v = ⟨n - 1, q1⟩ := Fin.ext (by show v.val = n - 1; omega)
    rw [e]
    exact conn_step _ (h (n - 3) (by omega) (by omega))
      (adj_of (matD n) (n - 3) (n - 1) (by omega) q1 (by omega)
        (matD_e1 n (n - 3) (n - 1) (by omega) q1 (by omega) (by omega)))

theorem D_min (n : Nat) (hn : 4 ≤ n) (W : Cycle n) (hp : IsPosCycle W)
    (ha : IsAntinef (matD n) W) : ∀ i : Fin n, zFundD n i ≤ W i := by
  have h1 : ∀ i : Fin n, 1 ≤ W i := all_pos _ (D_conn n hn) W hp ha
  have q0 : n - 3 < n := by omega
  have q1 : n - 3 - 1 < n := by omega
  have q2 : n - 3 + 1 < n := by omega
  have q3 : n - 3 + 2 < n := by omega
  have hb : 2 ≤ W ⟨n - 3, q0⟩ := by
    have h := ha ⟨n - 3, q0⟩
    rw [D_dotB n hn W (n - 3) q0 q1 q2 q3 (by omega)] at h
    have a1 := h1 ⟨n - 3 - 1, q1⟩
    have a2 := h1 ⟨n - 3 + 1, q2⟩
    have a3 := h1 ⟨n - 3 + 2, q3⟩
    omega
  have hch : ∀ (t y : Nat) (hy : y < n), y + t + 3 = n → 1 ≤ y → 2 ≤ W ⟨y, hy⟩ := by
    intro t
    induction t with
    | zero =>
      intro y hy e _
      have e2 : (⟨y, hy⟩ : Fin n) = ⟨n - 3, q0⟩ := Fin.ext (by show y = n - 3; omega)
      rw [e2]
      exact hb
    | succ t ih =>
      intro y hy e hy1
      have hm : y - 1 < n := by omega
      have hpl : y + 1 < n := by omega
      have h := ha ⟨y, hy⟩
      rw [D_dotM n hn W y hy hm hpl hy1 (by omega)] at h
      have a1 := h1 ⟨y - 1, hm⟩
      have a2 := ih (y + 1) hpl (by omega) (by omega)
      omega
  intro i
  obtain ⟨y, hy⟩ := i
  rw [zD]
  by_cases hc : y = 0 ∨ y = n - 2 ∨ y = n - 1
  · rw [if_pos hc]
    exact h1 _
  · rw [if_neg hc]
    exact hch (n - 3 - y) y hy (by omega) (by omega)

theorem partD (n : Nat) (hn : 4 ≤ n) : IsConnected (matD n) ∧ IsCrepant (matD n) ∧
    IsFundamentalCycle (matD n) (zFundD n) ∧ cycleSelfInt (matD n) (zFundD n) = -2 ∧
    ¬ IsFundamentalCycle (matD n) (onesCycle n) := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have q0 : n - 3 < n := by omega
  have q1 : n - 3 - 1 < n := by omega
  have q2 : n - 3 + 1 < n := by omega
  have q3 : n - 3 + 2 < n := by omega
  have hanti : IsAntinef (matD n) (zFundD n) := by
    intro i
    have h2 : cycleDot (matD n) (zFundD n) i = if i.val = 1 then -1 else 0 :=
      D_dotz n hn i.val i.isLt
    rw [h2]
    split_ifs <;> norm_num
  refine ⟨D_conn n hn, ⟨?_, ?_⟩, ⟨⟨⟨0, h0⟩, le_of_eq ((zD n 0 h0).trans
    (if_pos (Or.inl rfl))).symm⟩, hanti, D_min n hn⟩, ?_, ?_⟩
  · intro i
    show (if i = i then (-2 : Int) else _) = -2
    exact if_pos rfl
  · intro i j hij
    have e : (matD n).entry i j = if (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨
        (j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 = n - 3 ∧ j.1 = n - 1) ∨
        (j.1 = n - 3 ∧ i.1 = n - 1) then 1 else 0 := if_neg hij
    rw [e]
    split_ifs
    · right
      rfl
    · left
      rfl
  · rw [self_eq, Finset.sum_eq_single (⟨1, h1⟩ : Fin n)]
    · rw [D_dotz n hn 1 h1, if_pos rfl, zD, if_neg (by omega)]
      norm_num
    · intro j _ hj
      have h2 : cycleDot (matD n) (zFundD n) j = if j.val = 1 then -1 else 0 :=
        D_dotz n hn j.val j.isLt
      rw [h2, if_neg (fun e => hj (Fin.ext e)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro h
    have h3 := h.2.1 ⟨n - 3, q0⟩
    rw [D_dotB n hn (onesCycle n) (n - 3) q0 q1 q2 q3 (by omega)] at h3
    have h4 : -2 * ((1 : Nat) : Int) + ((1 : Nat) : Int) + ((1 : Nat) : Int) +
        ((1 : Nat) : Int) ≤ 0 := h3
    norm_num at h4

theorem adj_mk {n : Nat} (M : IntMatrix n) (i j : Fin n) (h : i ≠ j ∧ 1 ≤ M.entry i j) :
    Adj M i j := h

theorem E6_conn : IsConnected matE6 := by
  apply conn_of_root _ (0 : Fin 6)
  have c0 : Conn matE6 0 0 := conn_refl _ _
  have c1 : Conn matE6 0 1 := conn_step _ c0 (adj_mk _ _ _ (by decide))
  have c2 : Conn matE6 0 2 := conn_step _ c1 (adj_mk _ _ _ (by decide))
  have c3 : Conn matE6 0 3 := conn_step _ c2 (adj_mk _ _ _ (by decide))
  have c5 : Conn matE6 0 5 := conn_step _ c2 (adj_mk _ _ _ (by decide))
  have c4 : Conn matE6 0 4 := conn_step _ c3 (adj_mk _ _ _ (by decide))
  intro v
  obtain ⟨k, hk⟩ := v
  interval_cases k
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5

theorem E6_min (W : Cycle 6) (hp : IsPosCycle W) (ha : IsAntinef matE6 W) :
    ∀ i : Fin 6, zFundE6 i ≤ W i := by
  have p := all_pos _ E6_conn W hp ha
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have a0 : (W 0 : Int) * (-2) + ((W 1 : Int) * (1) + ((W 2 : Int) * (0) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + 0))))) ≤ 0 := ha 0
  have a1 : (W 0 : Int) * (1) + ((W 1 : Int) * (-2) + ((W 2 : Int) * (1) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + 0))))) ≤ 0 := ha 1
  have a2 : (W 0 : Int) * (0) + ((W 1 : Int) * (1) + ((W 2 : Int) * (-2) + ((W 3 : Int) * (1) + ((W 4 : Int) * (0) + ((W 5 : Int) * (1) + 0))))) ≤ 0 := ha 2
  have a3 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (1) + ((W 3 : Int) * (-2) + ((W 4 : Int) * (1) + ((W 5 : Int) * (0) + 0))))) ≤ 0 := ha 3
  have a4 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (0) + ((W 3 : Int) * (1) + ((W 4 : Int) * (-2) + ((W 5 : Int) * (0) + 0))))) ≤ 0 := ha 4
  have a5 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (1) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (-2) + 0))))) ≤ 0 := ha 5
  have b1 : 2 ≤ W 2 := by omega
  have b2 : 2 ≤ W 1 := by omega
  have b3 : 2 ≤ W 3 := by omega
  have b4 : 3 ≤ W 2 := by omega
  have b5 : 2 ≤ W 5 := by omega
  intro i
  obtain ⟨k, hk⟩ := i
  interval_cases k
  · exact p0
  · exact b2
  · exact b4
  · exact b3
  · exact p4
  · exact b5

theorem partE6 : IsConnected matE6 ∧ IsCrepant matE6 ∧
    IsFundamentalCycle matE6 zFundE6 ∧ cycleSelfInt matE6 zFundE6 = -2 ∧
    zFundE6 ⟨2, by omega⟩ = 3 ∧ ¬ IsFundamentalCycle matE6 (onesCycle 6) := by
  have hanti : IsAntinef matE6 zFundE6 := by
    show ∀ i : Fin 6, cycleDot matE6 zFundE6 i ≤ 0
    decide
  refine ⟨E6_conn, ⟨by decide, by decide⟩, ⟨⟨0, by decide⟩, hanti, E6_min⟩, by decide, rfl, ?_⟩
  intro h
  exact absurd (h.2.1 (2 : Fin 6)) (by decide)

theorem E7_conn : IsConnected matE7 := by
  apply conn_of_root _ (0 : Fin 7)
  have c0 : Conn matE7 0 0 := conn_refl _ _
  have c1 : Conn matE7 0 1 := conn_step _ c0 (adj_mk _ _ _ (by decide))
  have c2 : Conn matE7 0 2 := conn_step _ c1 (adj_mk _ _ _ (by decide))
  have c3 : Conn matE7 0 3 := conn_step _ c2 (adj_mk _ _ _ (by decide))
  have c4 : Conn matE7 0 4 := conn_step _ c3 (adj_mk _ _ _ (by decide))
  have c6 : Conn matE7 0 6 := conn_step _ c3 (adj_mk _ _ _ (by decide))
  have c5 : Conn matE7 0 5 := conn_step _ c4 (adj_mk _ _ _ (by decide))
  intro v
  obtain ⟨k, hk⟩ := v
  interval_cases k
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6

theorem E7_min (W : Cycle 7) (hp : IsPosCycle W) (ha : IsAntinef matE7 W) :
    ∀ i : Fin 7, zFundE7 i ≤ W i := by
  have p := all_pos _ E7_conn W hp ha
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have a0 : (W 0 : Int) * (-2) + ((W 1 : Int) * (1) + ((W 2 : Int) * (0) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + ((W 6 : Int) * (0) + 0)))))) ≤ 0 := ha 0
  have a1 : (W 0 : Int) * (1) + ((W 1 : Int) * (-2) + ((W 2 : Int) * (1) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + ((W 6 : Int) * (0) + 0)))))) ≤ 0 := ha 1
  have a2 : (W 0 : Int) * (0) + ((W 1 : Int) * (1) + ((W 2 : Int) * (-2) + ((W 3 : Int) * (1) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + ((W 6 : Int) * (0) + 0)))))) ≤ 0 := ha 2
  have a3 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (1) + ((W 3 : Int) * (-2) + ((W 4 : Int) * (1) + ((W 5 : Int) * (0) + ((W 6 : Int) * (1) + 0)))))) ≤ 0 := ha 3
  have a4 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (0) + ((W 3 : Int) * (1) + ((W 4 : Int) * (-2) + ((W 5 : Int) * (1) + ((W 6 : Int) * (0) + 0)))))) ≤ 0 := ha 4
  have a5 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (0) + ((W 3 : Int) * (0) + ((W 4 : Int) * (1) + ((W 5 : Int) * (-2) + ((W 6 : Int) * (0) + 0)))))) ≤ 0 := ha 5
  have a6 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (0) + ((W 3 : Int) * (1) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + ((W 6 : Int) * (-2) + 0)))))) ≤ 0 := ha 6
  have b1 : 2 ≤ W 3 := by omega
  have b2 : 2 ≤ W 2 := by omega
  have b3 : 2 ≤ W 1 := by omega
  have b4 : 2 ≤ W 4 := by omega
  have b5 : 3 ≤ W 3 := by omega
  have b6 : 3 ≤ W 2 := by omega
  have b7 : 2 ≤ W 6 := by omega
  have b8 : 4 ≤ W 3 := by omega
  have b9 : 3 ≤ W 4 := by omega
  have b10 : 2 ≤ W 5 := by omega
  intro i
  obtain ⟨k, hk⟩ := i
  interval_cases k
  · exact p0
  · exact b3
  · exact b6
  · exact b8
  · exact b9
  · exact b10
  · exact b7

theorem partE7 : IsConnected matE7 ∧ IsCrepant matE7 ∧
    IsFundamentalCycle matE7 zFundE7 ∧ cycleSelfInt matE7 zFundE7 = -2 ∧
    zFundE7 ⟨3, by omega⟩ = 4 ∧ ¬ IsFundamentalCycle matE7 (onesCycle 7) := by
  have hanti : IsAntinef matE7 zFundE7 := by
    show ∀ i : Fin 7, cycleDot matE7 zFundE7 i ≤ 0
    decide
  refine ⟨E7_conn, ⟨by decide, by decide⟩, ⟨⟨0, by decide⟩, hanti, E7_min⟩, by decide, rfl, ?_⟩
  intro h
  exact absurd (h.2.1 (3 : Fin 7)) (by decide)

theorem E8_conn : IsConnected matE8 := by
  apply conn_of_root _ (0 : Fin 8)
  have c0 : Conn matE8 0 0 := conn_refl _ _
  have c1 : Conn matE8 0 1 := conn_step _ c0 (adj_mk _ _ _ (by decide))
  have c2 : Conn matE8 0 2 := conn_step _ c1 (adj_mk _ _ _ (by decide))
  have c3 : Conn matE8 0 3 := conn_step _ c2 (adj_mk _ _ _ (by decide))
  have c7 : Conn matE8 0 7 := conn_step _ c2 (adj_mk _ _ _ (by decide))
  have c4 : Conn matE8 0 4 := conn_step _ c3 (adj_mk _ _ _ (by decide))
  have c5 : Conn matE8 0 5 := conn_step _ c4 (adj_mk _ _ _ (by decide))
  have c6 : Conn matE8 0 6 := conn_step _ c5 (adj_mk _ _ _ (by decide))
  intro v
  obtain ⟨k, hk⟩ := v
  interval_cases k
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7

theorem E8_min (W : Cycle 8) (hp : IsPosCycle W) (ha : IsAntinef matE8 W) :
    ∀ i : Fin 8, zFundE8 i ≤ W i := by
  have p := all_pos _ E8_conn W hp ha
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p7 := p 7
  have a0 : (W 0 : Int) * (-2) + ((W 1 : Int) * (1) + ((W 2 : Int) * (0) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + ((W 6 : Int) * (0) + ((W 7 : Int) * (0) + 0))))))) ≤ 0 := ha 0
  have a1 : (W 0 : Int) * (1) + ((W 1 : Int) * (-2) + ((W 2 : Int) * (1) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + ((W 6 : Int) * (0) + ((W 7 : Int) * (0) + 0))))))) ≤ 0 := ha 1
  have a2 : (W 0 : Int) * (0) + ((W 1 : Int) * (1) + ((W 2 : Int) * (-2) + ((W 3 : Int) * (1) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + ((W 6 : Int) * (0) + ((W 7 : Int) * (1) + 0))))))) ≤ 0 := ha 2
  have a3 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (1) + ((W 3 : Int) * (-2) + ((W 4 : Int) * (1) + ((W 5 : Int) * (0) + ((W 6 : Int) * (0) + ((W 7 : Int) * (0) + 0))))))) ≤ 0 := ha 3
  have a4 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (0) + ((W 3 : Int) * (1) + ((W 4 : Int) * (-2) + ((W 5 : Int) * (1) + ((W 6 : Int) * (0) + ((W 7 : Int) * (0) + 0))))))) ≤ 0 := ha 4
  have a5 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (0) + ((W 3 : Int) * (0) + ((W 4 : Int) * (1) + ((W 5 : Int) * (-2) + ((W 6 : Int) * (1) + ((W 7 : Int) * (0) + 0))))))) ≤ 0 := ha 5
  have a6 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (0) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (1) + ((W 6 : Int) * (-2) + ((W 7 : Int) * (0) + 0))))))) ≤ 0 := ha 6
  have a7 : (W 0 : Int) * (0) + ((W 1 : Int) * (0) + ((W 2 : Int) * (1) + ((W 3 : Int) * (0) + ((W 4 : Int) * (0) + ((W 5 : Int) * (0) + ((W 6 : Int) * (0) + ((W 7 : Int) * (-2) + 0))))))) ≤ 0 := ha 7
  have b1 : 2 ≤ W 2 := by omega
  have b2 : 2 ≤ W 1 := by omega
  have b3 : 2 ≤ W 3 := by omega
  have b4 : 3 ≤ W 2 := by omega
  have b5 : 2 ≤ W 4 := by omega
  have b6 : 3 ≤ W 3 := by omega
  have b7 : 2 ≤ W 5 := by omega
  have b8 : 3 ≤ W 4 := by omega
  have b9 : 2 ≤ W 7 := by omega
  have b10 : 4 ≤ W 2 := by omega
  have b11 : 3 ≤ W 1 := by omega
  have b12 : 2 ≤ W 0 := by omega
  have b13 : 4 ≤ W 3 := by omega
  have b14 : 5 ≤ W 2 := by omega
  have b15 : 4 ≤ W 1 := by omega
  have b16 : 3 ≤ W 7 := by omega
  have b17 : 6 ≤ W 2 := by omega
  have b18 : 5 ≤ W 3 := by omega
  have b19 : 4 ≤ W 4 := by omega
  have b20 : 3 ≤ W 5 := by omega
  have b21 : 2 ≤ W 6 := by omega
  intro i
  obtain ⟨k, hk⟩ := i
  interval_cases k
  · exact b12
  · exact b15
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b16

theorem partE8 : IsConnected matE8 ∧ IsCrepant matE8 ∧
    IsFundamentalCycle matE8 zFundE8 ∧ cycleSelfInt matE8 zFundE8 = -2 ∧
    zFundE8 ⟨2, by omega⟩ = 6 ∧ ¬ IsFundamentalCycle matE8 (onesCycle 8) := by
  have hanti : IsAntinef matE8 zFundE8 := by
    show ∀ i : Fin 8, cycleDot matE8 zFundE8 i ≤ 0
    decide
  refine ⟨E8_conn, ⟨by decide, by decide⟩, ⟨⟨0, by decide⟩, hanti, E8_min⟩, by decide, rfl, ?_⟩
  intro h
  exact absurd (h.2.1 (2 : Fin 8)) (by decide)

theorem part2 : Part2ADECrepantClassification :=
  ⟨partA, partD, partE6, partE7, partE8⟩

theorem main' : 
    Part1ArtinFundamentalCycleCriterion ∧
    Part2ADECrepantClassification ∧
    Part3ExplicitBlowupRings ∧
    Part4StarGraphThreshold
    := by
  exact ⟨part1, part2, part3, part4⟩

end OMA.MO81129

theorem OMA.solution : type_of% @OMA.S_mo_81129.main := by
  exact OMA.MO81129.main'
