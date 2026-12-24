import OMAStatements.S_oeis_a259781

import Mathlib

namespace OMA.A259781

open scoped BigOperators
open Polynomial PowerSeries

abbrev MaskF := Finset (Fin 8)
abbrev StateF := MaskF × MaskF

/-- Single-bit transition predicate for `u` (unmatched rows/cols in window `[t-8, t-1]`)
    at rotating slot `r = t % 8`, given output flag `y` (`true` iff the new partner stays unmatched). -/
def T_opt (r : Fin 8) (u u0 : MaskF) (y : Bool) : Bool :=
  if r ∈ u then (!y) && decide (u0 = u.erase r)
  else if y then decide (u0 = u)
  else decide (∃ i ∈ u, u0 = u.erase i)

/-- Rotating-bit transfer matrix entry `M_rot r s t ∈ {0, 1}`. -/
def M_rot (r : Fin 8) (s t : StateF) : ℕ :=
  if T_opt r s.1 (t.1.erase r) (decide (r ∈ t.2)) &&
     T_opt r s.2 (t.2.erase r) (decide (r ∈ t.1))
  then 1 else 0

lemma T_opt_card (r : Fin 8) (u u0 : MaskF) (y : Bool) (h : T_opt r u u0 y = true) :
    u0.card + (if y then 0 else 1) = u.card := by
  unfold T_opt at h
  split_ifs at h with hru hy
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨hyf, rfl⟩
    simp [hyf, Finset.card_erase_of_mem hru, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hru⟩)]
  · simp only [decide_eq_true_eq] at h
    subst h; simp [hy]
  · simp only [decide_eq_true_eq] at h
    rcases h with ⟨i, hi, rfl⟩
    simp [hy, Finset.card_erase_of_mem hi, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)]

lemma M_rot_preserves_card (r : Fin 8) (s t : StateF) (h : M_rot r s t = 1)
    (hs : s.1.card = s.2.card) : t.1.card = t.2.card := by
  unfold M_rot at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true] at hc
    have h1 := T_opt_card r s.1 (t.1.erase r) (decide (r ∈ t.2)) hc.1
    have h2 := T_opt_card r s.2 (t.2.erase r) (decide (r ∈ t.1)) hc.2
    by_cases hr1 : r ∈ t.1 <;> by_cases hr2 : r ∈ t.2
    · have c1 := Finset.card_erase_of_mem hr1
      have c2 := Finset.card_erase_of_mem hr2
      have p1 := Finset.card_pos.mpr ⟨r, hr1⟩
      have p2 := Finset.card_pos.mpr ⟨r, hr2⟩
      simp [hr1, hr2] at h1 h2; omega
    · have c1 := Finset.card_erase_of_mem hr1
      have c2 := Finset.erase_eq_of_notMem hr2
      have p1 := Finset.card_pos.mpr ⟨r, hr1⟩
      simp [hr1, hr2] at h1 h2; omega
    · have c1 := Finset.erase_eq_of_notMem hr1
      have c2 := Finset.card_erase_of_mem hr2
      have p2 := Finset.card_pos.mpr ⟨r, hr2⟩
      simp [hr1, hr2] at h1 h2; omega
    · have c1 := Finset.erase_eq_of_notMem hr1
      have c2 := Finset.erase_eq_of_notMem hr2
      simp [hr1, hr2] at h1 h2; omega

lemma M_rot_symm (r : Fin 8) (s t : StateF) :
    M_rot r (s.2, s.1) (t.2, t.1) = M_rot r s t := by
  unfold M_rot
  by_cases h1 : T_opt r s.1 (t.1.erase r) (decide (r ∈ t.2)) = true <;>
  by_cases h2 : T_opt r s.2 (t.2.erase r) (decide (r ∈ t.1)) = true <;>
  simp [h1, h2]

/-- Bit-permutation mapping canonical index `b ∈ {0..7}` (representing `t - 1 - b`)
    to rotating index `(r - 1 - b) mod 8`. -/
def rotIdx (r b : Fin 8) : Fin 8 :=
  ⟨(r.val + 7 - b.val) % 8, Nat.mod_lt _ (by omega)⟩

lemma rotIdx_invol (r b : Fin 8) : rotIdx r (rotIdx r b) = b := by
  apply Fin.ext
  have hr := r.isLt; have hb := b.isLt
  simp [rotIdx]; omega

def rotEquiv (r : Fin 8) : Equiv.Perm (Fin 8) where
  toFun := rotIdx r
  invFun := rotIdx r
  left_inv := rotIdx_invol r
  right_inv := rotIdx_invol r

def rotMask (r : Fin 8) (u : MaskF) : MaskF := u.map (rotEquiv r).toEmbedding

def rotState (r : Fin 8) (s : StateF) : StateF := (rotMask r s.1, rotMask r s.2)

@[simp] lemma rotMask_empty (r : Fin 8) : rotMask r ∅ = ∅ := by simp [rotMask]
@[simp] lemma rotState_empty (r : Fin 8) : rotState r (∅, ∅) = (∅, ∅) := by simp [rotState]

lemma rotMask_card (r : Fin 8) (u : MaskF) : (rotMask r u).card = u.card :=
  Finset.card_map _

lemma rotMask_invol (r : Fin 8) (u : MaskF) : rotMask r (rotMask r u) = u := by
  ext x; simp [rotMask, rotEquiv, rotIdx_invol]

lemma rotState_invol (r : Fin 8) (s : StateF) : rotState r (rotState r s) = s := by
  cases s; simp [rotState, rotMask_invol]

def rotStateEquiv (r : Fin 8) : Equiv.Perm StateF where
  toFun := rotState r
  invFun := rotState r
  left_inv := rotState_invol r
  right_inv := rotState_invol r

/-- Time-homogeneous canonical transfer matrix `M_canon`. -/
def M_canon (s t : StateF) : ℕ := M_rot 0 (rotState 0 s) (rotState 1 t)

lemma M_canon_preserves_card (s t : StateF) (h : M_canon s t = 1)
    (hs : s.1.card = s.2.card) : t.1.card = t.2.card := by
  have h1 := M_rot_preserves_card 0 (rotState 0 s) (rotState 1 t) h (by simpa [rotState, rotMask_card] using hs)
  simpa [rotState, rotMask_card] using h1

lemma M_canon_symm (s t : StateF) : M_canon (s.2, s.1) (t.2, t.1) = M_canon s t := by
  unfold M_canon rotState
  exact M_rot_symm 0 (rotMask 0 s.1, rotMask 0 s.2) (rotMask 1 t.1, rotMask 1 t.2)

lemma T_opt_rot_eq (r : Fin 8) (u u0 : MaskF) (y : Bool) :
    T_opt r (rotMask r u) (rotMask r u0) y = T_opt 0 (rotMask 0 u) (rotMask 0 u0) y := by
  have hmem : ∀ (q : Fin 8) (w : MaskF) (a : Fin 8), rotEquiv q a ∈ rotMask q w ↔ a ∈ w := by
    intro q w a; simp [rotMask]
  have h7q : ∀ (q : Fin 8), q = rotEquiv q 7 := fun q => by
    apply Fin.ext; have hq := q.isLt; simp [rotEquiv, rotIdx]; omega
  have her : ∀ (q : Fin 8) (a : Fin 8),
      rotMask q (u.erase a) = (rotMask q u).erase (rotEquiv q a) := by
    intro q a; ext x; simp only [rotMask, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_erase]
    constructor
    · rintro ⟨b, ⟨hba, hb⟩, rfl⟩
      exact ⟨fun hx => hba ((rotEquiv q).injective hx), b, hb, rfl⟩
    · rintro ⟨hxa, b, hb, rfl⟩
      exact ⟨b, ⟨fun hba => hxa (by rw [hba]), hb⟩, rfl⟩
  have heq : ∀ (q : Fin 8) (w1 w2 : MaskF), rotMask q w1 = rotMask q w2 ↔ w1 = w2 := by
    intro q w1 w2
    constructor
    · intro h; ext x; have := congrArg (rotEquiv q x ∈ ·) h; simpa [rotMask] using this
    · intro h; rw [h]
  unfold T_opt
  have h7r : (r ∈ rotMask r u) ↔ (7 : Fin 8) ∈ u := by
    calc (r ∈ rotMask r u) ↔ (rotEquiv r 7 ∈ rotMask r u) := by rw [← h7q r]
      _ ↔ (7 : Fin 8) ∈ u := hmem r u 7
  have h70 : ((0 : Fin 8) ∈ rotMask 0 u) ↔ (7 : Fin 8) ∈ u := by
    calc ((0 : Fin 8) ∈ rotMask 0 u) ↔ (rotEquiv 0 7 ∈ rotMask 0 u) := by rw [← h7q 0]
      _ ↔ (7 : Fin 8) ∈ u := hmem 0 u 7
  simp only [h7r, h70]
  split_ifs with h7 hy
  · have e1 : (rotMask r u0 = (rotMask r u).erase r) ↔ u0 = u.erase 7 := by
      have : (rotMask r u).erase r = rotMask r (u.erase 7) := by
        rw [her r 7, ← h7q r]
      rw [this, heq]
    have e2 : (rotMask 0 u0 = (rotMask 0 u).erase 0) ↔ u0 = u.erase 7 := by
      have : (rotMask 0 u).erase 0 = rotMask 0 (u.erase 7) := by
        rw [her 0 7, ← h7q 0]
      rw [this, heq]
    simp [e1, e2]
  · simp [heq]
  · have hx : ∀ (q : Fin 8),
        (∃ i ∈ rotMask q u, rotMask q u0 = (rotMask q u).erase i) ↔
        ∃ a ∈ u, u0 = u.erase a := by
      intro q; constructor
      · rintro ⟨i, hi, he⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hi
        change rotMask q u0 = (rotMask q u).erase (rotEquiv q a) at he
        rw [← her q a, heq] at he
        exact ⟨a, ha, he⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨rotEquiv q a, Finset.mem_map_of_mem _ ha, her q a⟩
    simp [hx]

lemma M_rot_conj (r : Fin 8) (s t : StateF) :
    M_rot r (rotState r s) (rotState ⟨(r.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ t) =
    M_canon s t := by
  let r' : Fin 8 := ⟨(r.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
  have hmem_next : ∀ (u : MaskF), (r ∈ rotMask r' u) ↔ ((0 : Fin 8) ∈ rotMask 1 u) := by
    intro u
    have h1 : r = rotEquiv r' 0 := by
      apply Fin.ext; have hr := r.isLt; simp [r', rotEquiv, rotIdx]; omega
    have h2 : (0 : Fin 8) = rotEquiv 1 0 := by
      apply Fin.ext; simp [rotEquiv, rotIdx]
    have h3 : (rotEquiv r' 0 ∈ rotMask r' u) ↔ (0 : Fin 8) ∈ u := by simp [rotMask]
    have h4 : (rotEquiv 1 0 ∈ rotMask 1 u) ↔ (0 : Fin 8) ∈ u := by simp [rotMask]
    calc (r ∈ rotMask r' u) ↔ (rotEquiv r' 0 ∈ rotMask r' u) := by rw [← h1]
      _ ↔ (0 : Fin 8) ∈ u := h3
      _ ↔ (rotEquiv 1 0 ∈ rotMask 1 u) := h4.symm
      _ ↔ (0 : Fin 8) ∈ rotMask 1 u := by rw [← h2]
  have her_next : ∀ (q : Fin 8) (u : MaskF),
      (rotMask ⟨(q.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ u).erase q =
      rotMask q ((u.erase 0).image fun b => ⟨b.val - 1, by omega⟩) := by
    intro q u; ext x
    simp only [Finset.mem_erase, rotMask, Finset.mem_map, Equiv.coe_toEmbedding,
      Finset.mem_image]
    constructor
    · rintro ⟨hxq, b, hb, rfl⟩
      have hb0 : b ≠ 0 := by
        intro h0; apply hxq; subst h0
        apply Fin.ext; have hq := q.isLt; simp [rotEquiv, rotIdx]; omega
      have hbne : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
      refine ⟨⟨b.val - 1, by omega⟩, ⟨b, ⟨hb0, hb⟩, rfl⟩, ?_⟩
      apply Fin.ext; have hq := q.isLt; have hbv := b.isLt
      simp [rotEquiv, rotIdx]; omega
    · rintro ⟨c, ⟨b, ⟨hb0, hb⟩, rfl⟩, rfl⟩
      have hbne : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
      refine ⟨?_, b, hb, ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        have hq := q.isLt; have hbv := b.isLt
        simp [rotEquiv, rotIdx] at hv; omega
      · apply Fin.ext; have hq := q.isLt; have hbv := b.isLt
        simp [rotEquiv, rotIdx]; omega
  unfold M_canon M_rot rotState
  dsimp only [r'] at hmem_next
  simp only [her_next r, hmem_next]
  rw [show (rotMask 1 t.1).erase 0 = rotMask 0 ((t.1.erase 0).image fun b => ⟨b.val - 1, by omega⟩) from her_next 0 t.1,
      show (rotMask 1 t.2).erase 0 = rotMask 0 ((t.2.erase 0).image fun b => ⟨b.val - 1, by omega⟩) from her_next 0 t.2]
  rw [T_opt_rot_eq r s.1 _ _, T_opt_rot_eq r s.2 _ _]

/-- Rotating-bit state vector `vecRot n : StateF → ℕ` after `n` steps. -/
def vecRot : ℕ → StateF → ℕ
  | 0, s => if s = (∅, ∅) then 1 else 0
  | n + 1, t => ∑ s : StateF, vecRot n s * M_rot ⟨n % 8, Nat.mod_lt _ (by omega)⟩ s t

/-- Canonical state vector `vecCanon n : StateF → ℕ` after `n` steps. -/
def vecCanon : ℕ → StateF → ℕ
  | 0, s => if s = (∅, ∅) then 1 else 0
  | n + 1, t => ∑ s : StateF, vecCanon n s * M_canon s t

lemma vecRot_eq_vecCanon (n : ℕ) (s : StateF) :
    vecRot n (rotState ⟨n % 8, Nat.mod_lt _ (by omega)⟩ s) = vecCanon n s := by
  induction n generalizing s with
  | zero =>
    simp only [vecRot, vecCanon]
    have hiff : rotState 0 s = (∅, ∅) ↔ s = (∅, ∅) := by
      constructor
      · intro h
        have := congrArg (rotState 0) h
        simpa [rotState_invol, rotState_empty] using this
      · rintro rfl; exact rotState_empty 0
    simp [hiff]
  | succ n ih =>
    let rn : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by omega)⟩
    let rn' : Fin 8 := ⟨(n + 1) % 8, Nat.mod_lt _ (by omega)⟩
    have hrn' : rn' = ⟨(rn.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; simp [rn, rn', Nat.add_mod]
    simp only [vecRot, vecCanon]
    rw [← Equiv.sum_comp (rotStateEquiv rn)]
    refine Finset.sum_congr rfl fun u _ => ?_
    change vecRot n (rotState rn u) * M_rot rn (rotState rn u) (rotState rn' s) =
      vecCanon n u * M_canon u s
    rw [ih u, hrn', M_rot_conj rn u s]

lemma vecRot_empty_eq_vecCanon (n : ℕ) : vecRot n (∅, ∅) = vecCanon n (∅, ∅) := by
  have h := vecRot_eq_vecCanon n (∅, ∅)
  simpa [rotState_empty] using h

lemma vecCanon_card_zero (n : ℕ) (s : StateF) (h : s.1.card ≠ s.2.card) :
    vecCanon n s = 0 := by
  induction n generalizing s with
  | zero =>
    simp [vecCanon]; intro hs; subst hs; simp at h
  | succ n ih =>
    simp only [vecCanon]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u.1.card = u.2.card
    · by_cases hm : M_canon u s = 1
      · exact absurd (M_canon_preserves_card u s hm hu) h
      · have : M_canon u s = 0 := by unfold M_canon M_rot at hm ⊢; split_ifs at hm ⊢ <;> omega
        simp [this]
    · simp [ih u hu]

lemma vecCanon_symm (n : ℕ) (s : StateF) : vecCanon n (s.2, s.1) = vecCanon n s := by
  induction n generalizing s with
  | zero =>
    cases s; simp [vecCanon, and_comm]
  | succ n ih =>
    simp only [vecCanon]
    let sw : Equiv.Perm StateF := Equiv.prodComm MaskF MaskF
    rw [← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl fun u _ => ?_
    change vecCanon n (u.2, u.1) * M_canon (u.2, u.1) (s.2, s.1) = vecCanon n u * M_canon u s
    rw [ih u, M_canon_symm]

/-! ### Part 2: Exact Bijection `sequence n = vecRot n (∅, ∅)` -/

/-- Valid partial matching on `{0..t-1}` with unmatched rows `u` and unmatched cols `v`
    in the active window `[t-8, t-1]` (indexed modulo 8). -/
def isPartialMatch (t : ℕ) (u v : MaskF) (f : Fin t → Option (Fin t)) : Prop :=
  (∀ k ∈ u, ∃ i : Fin t, t ≤ i.val + 8 ∧ i.val % 8 = k.val) ∧
  (∀ k ∈ v, ∃ j : Fin t, t ≤ j.val + 8 ∧ j.val % 8 = k.val) ∧
  (∀ i : Fin t, f i = none ↔ t ≤ i.val + 8 ∧ (⟨i.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ u) ∧
  (∀ j : Fin t, (∀ i : Fin t, f i ≠ some j) ↔ t ≤ j.val + 8 ∧ (⟨j.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ v) ∧
  (∀ i₁ i₂ : Fin t, ∀ j : Fin t, f i₁ = some j → f i₂ = some j → i₁ = i₂) ∧
  (∀ i j : Fin t, f i = some j → i ≠ j ∧ Nat.dist i.val j.val ≤ 8)

instance (t : ℕ) (u v : MaskF) (f : Fin t → Option (Fin t)) : Decidable (isPartialMatch t u v f) := by
  unfold isPartialMatch; infer_instance

/-- Count of valid partial matchings at step `t` with state `s = (u, v)`. -/
def pmCount (t : ℕ) (s : StateF) : ℕ :=
  ((Finset.univ : Finset (Fin t → Option (Fin t))).filter (isPartialMatch t s.1 s.2)).card

lemma pmCount_zero (s : StateF) : pmCount 0 s = if s = (∅, ∅) then 1 else 0 := by
  unfold pmCount
  by_cases hs : s = (∅, ∅)
  · subst hs
    have : ∀ f : Fin 0 → Option (Fin 0), isPartialMatch 0 ∅ ∅ f := fun f =>
      ⟨by simp, by simp, fun i => Fin.elim0 i, fun j => Fin.elim0 j,
       fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [this]
  · simp only [hs, ite_false]
    have hempty : ¬ ∃ f : Fin 0 → Option (Fin 0), isPartialMatch 0 s.1 s.2 f := by
      rintro ⟨f, h1, h2, -⟩
      apply hs
      apply Prod.ext
      · ext k; simp only [Finset.notMem_empty, iff_false]
        intro hk; obtain ⟨i, -⟩ := h1 k hk; exact Fin.elim0 i
      · ext k; simp only [Finset.notMem_empty, iff_false]
        intro hk; obtain ⟨j, -⟩ := h2 k hk; exact Fin.elim0 j
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f _ hf => hempty ⟨f, hf⟩)

/-- At `t = n` and `(u, v) = (∅, ∅)`, `pmCount n (∅, ∅) = OMA.S_oeis_a259781.sequence n`. -/
lemma pmCount_empty_eq_sequence (n : ℕ) : pmCount n (∅, ∅) = OMA.S_oeis_a259781.sequence n := by
  classical
  unfold pmCount OMA.S_oeis_a259781.sequence
  let toPerm (f : Fin n → Option (Fin n)) (hf : f ∈ (Finset.univ : Finset (Fin n → Option (Fin n))).filter (isPartialMatch n ∅ ∅)) :
      Equiv.Perm (Fin n) :=
    let hpm := (Finset.mem_filter.mp hf).2
    have htot : ∀ i : Fin n, ∃ j : Fin n, f i = some j := by
      intro i
      cases hfi : f i with
      | none => have := (hpm.2.2.1 i).mp hfi; simp at this
      | some j => exact ⟨j, rfl⟩
    let g : Fin n → Fin n := fun i => (htot i).choose
    have hg_inj : Function.Injective g := fun i₁ i₂ h =>
      hpm.2.2.2.2.1 i₁ i₂ (g i₂) (by rw [← h]; exact (htot i₁).choose_spec) (htot i₂).choose_spec
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have htoPerm_spec : ∀ f hf i, f i = some (toPerm f hf i) := fun f hf i => by
    have htot : ∀ k : Fin n, ∃ j : Fin n, f k = some j := by
      intro k
      cases hfk : f k with
      | none => have := ((Finset.mem_filter.mp hf).2.2.2.1 k).mp hfk; simp at this
      | some j => exact ⟨j, rfl⟩
    change f i = some (htot i).choose
    exact (htot i).choose_spec
  refine Finset.card_bij toPerm ?hi ?i_inj ?i_surj
  · intro f hf
    have hpm := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    have hd := hpm.2.2.2.2.2 i (toPerm f hf i) (htoPerm_spec f hf i)
    exact ⟨Ne.symm hd.1, by rw [Nat.dist_comm]; exact hd.2⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    funext i
    rw [htoPerm_spec f₁ hf₁ i, htoPerm_spec f₂ hf₂ i, heq]
  · intro σ hσ
    have hok := (Finset.mem_filter.mp hσ).2
    have hmem : (fun i => some (σ i)) ∈ (Finset.univ : Finset (Fin n → Option (Fin n))).filter (isPartialMatch n ∅ ∅) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp, ?_, ?_, ?_, ?_⟩
      · intro i; simp
      · intro j; simp only [Finset.notMem_empty, and_false, iff_false, not_forall, not_not]
        exact ⟨σ.symm j, by simp⟩
      · intro i₁ i₂ j h1 h2
        exact σ.injective (Option.some.inj (h1.trans h2.symm))
      · intro i j h
        have hj : j = σ i := (Option.some.inj h).symm
        subst hj
        exact ⟨(hok i).1.symm, by rw [Nat.dist_comm]; exact (hok i).2⟩
    refine ⟨fun i => some (σ i), hmem, ?_⟩
    ext i
    have hsp := htoPerm_spec (fun i => some (σ i)) hmem i
    exact congrArg Fin.val (Option.some.inj hsp).symm

set_option maxRecDepth 4096 in
/-- Inductive step: `pmCount (t + 1) s' = ∑ s, pmCount t s * M_rot (t % 8) s s'`. -/
lemma pmCount_succ (t : ℕ) (s' : StateF) :
    pmCount (t + 1) s' =
      ∑ s : StateF, pmCount t s * M_rot ⟨t % 8, Nat.mod_lt _ (by omega)⟩ s s' := by
  classical
  let r : Fin 8 := ⟨t % 8, Nat.mod_lt _ (by omega)⟩
  -- Express RHS as cardinality of disjoint union of filtered sets over s : StateF
  have hdisj_sum : ∀ (S : Finset StateF),
      ∑ s ∈ S, pmCount t s * M_rot r s s' =
      ((S.filter fun s => M_rot r s s' = 1).sigma fun s =>
        (Finset.univ : Finset (Fin t → Option (Fin t))).filter (isPartialMatch t s.1 s.2)).card := by
    intro S
    rw [Finset.card_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold M_rot pmCount
    by_cases h : (T_opt r s.1 (s'.1.erase r) (decide (r ∈ s'.2)) &&
                  T_opt r s.2 (s'.2.erase r) (decide (r ∈ s'.1))) = true
    · simp [h]
    · simp [h]
  rw [hdisj_sum Finset.univ]
  unfold pmCount
  -- Unique predecessor state (u, v) for any partial matching f at step t + 1:
  let predU (f : Fin (t + 1) → Option (Fin (t + 1))) : MaskF :=
    Finset.univ.filter fun k : Fin 8 =>
      ∃ i : Fin t, t ≤ i.val + 8 ∧ i.val % 8 = k.val ∧
        (f i.castSucc = none ∨ f i.castSucc = some (Fin.last t))
  let predV (f : Fin (t + 1) → Option (Fin (t + 1))) : MaskF :=
    Finset.univ.filter fun k : Fin 8 =>
      ∃ j : Fin t, t ≤ j.val + 8 ∧ j.val % 8 = k.val ∧
        ((∀ i : Fin t, f i.castSucc ≠ some j.castSucc) ∨ f (Fin.last t) = some j.castSucc)
  let restrictF (f : Fin (t + 1) → Option (Fin (t + 1))) : Fin t → Option (Fin t) :=
    fun i => match f i.castSucc with
      | none => none
      | some j => if hj : j.val < t then some ⟨j.val, hj⟩ else none
  -- Map f ↦ ⟨(predU f, predV f), restrictF f⟩
  refine Finset.card_bij
    (fun (f : Fin (t + 1) → Option (Fin (t + 1))) _ => ⟨(predU f, predV f), restrictF f⟩)
    ?hi ?i_inj ?i_surj
  · intro f hf
    have hpm := (Finset.mem_filter.mp hf).2
    rcases hpm with ⟨hureal, hvreal, hf_none, hf_unhit, hf_inj, hf_dist⟩
    -- Helper: unique window index from mod 8
    have hwin_inj : ∀ a b : ℕ, a < t → b < t → t ≤ a + 8 → t ≤ b + 8 → a % 8 = b % 8 → a = b := by
      intro a b ha hb ha8 hb8 hm; omega
    have hlast_val : (Fin.last t).val = t := rfl
    have hres_pm : isPartialMatch t (predU f) (predV f) (restrictF f) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with ⟨i, hi8, hmod, _⟩; exact ⟨i, hi8, hmod⟩
      · intro k hk
        simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with ⟨j, hj8, hmod, _⟩; exact ⟨j, hj8, hmod⟩
      · intro i
        constructor
        · intro hr
          have hc : f i.castSucc = none ∨ f i.castSucc = some (Fin.last t) := by
            unfold restrictF at hr
            cases hfi : f i.castSucc with
            | none => left; rfl
            | some j =>
              rw [hfi] at hr; dsimp only at hr
              split_ifs at hr with hj
              have : j = Fin.last t := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
              right; rw [this]
          have hi8 : t ≤ i.val + 8 := by
            rcases hc with hn | ht
            · have := (hf_none i.castSucc).mp hn; simp at this; omega
            · have hd := (hf_dist i.castSucc (Fin.last t) ht).2
              simp [Nat.dist] at hd; omega
          refine ⟨hi8, ?_⟩
          simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, hi8, rfl, hc⟩
        · rintro ⟨_, hk⟩
          simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases hk with ⟨i', hi'8, hmod, hc⟩
          have hii' : i' = i := Fin.ext (hwin_inj i'.val i.val i'.isLt i.isLt hi'8 (by omega) hmod)
          subst hii'
          unfold restrictF
          rcases hc with hn | ht
          · simp [hn]
          · simp [ht]
      · intro j
        constructor
        · intro hun
          have hc : (∀ i : Fin t, f i.castSucc ≠ some j.castSucc) ∨ f (Fin.last t) = some j.castSucc := by
            by_cases hall : ∀ i : Fin (t + 1), f i ≠ some j.castSucc
            · left; intro i; exact hall i.castSucc
            · push_neg at hall
              obtain ⟨i, hi⟩ := hall
              by_cases hilt : i.val < t
              · exfalso
                have : restrictF f ⟨i.val, hilt⟩ = some j := by
                  unfold restrictF
                  have hieq : (⟨i.val, hilt⟩ : Fin t).castSucc = i := Fin.ext rfl
                  simp [hieq, hi, j.isLt]
                exact hun ⟨i.val, hilt⟩ this
              · right
                have : i = Fin.last t := Fin.ext (by have := i.isLt; omega)
                rwa [← this]
          have hj8 : t ≤ j.val + 8 := by
            rcases hc with h1 | h2
            · by_cases hl : f (Fin.last t) = some j.castSucc
              · have hd := (hf_dist (Fin.last t) j.castSucc hl).2
                simp [Nat.dist] at hd; omega
              · have hall : ∀ i : Fin (t + 1), f i ≠ some j.castSucc := by
                  intro i; refine Fin.lastCases hl (fun k => h1 k) i
                have := (hf_unhit j.castSucc).mp hall; simp at this; omega
            · have hd := (hf_dist (Fin.last t) j.castSucc h2).2
              simp [Nat.dist] at hd; omega
          refine ⟨hj8, ?_⟩
          simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨j, hj8, rfl, hc⟩
        · rintro ⟨_, hk⟩
          simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases hk with ⟨j', hj'8, hmod, hc⟩
          have hjj' : j' = j := Fin.ext (hwin_inj j'.val j.val j'.isLt j.isLt hj'8 (by omega) hmod)
          subst hjj'
          intro i hi
          unfold restrictF at hi
          cases hfi : f i.castSucc with
          | none => simp [hfi] at hi
          | some q =>
            simp only [hfi] at hi
            split_ifs at hi with hq
            have hqj : q = j'.castSucc := Fin.ext (congrArg (fun x : Fin t => x.val) (Option.some.inj hi))
            rcases hc with h1 | h2
            · exact h1 i (by rwa [← hqj])
            · have := hf_inj i.castSucc (Fin.last t) j'.castSucc (by rwa [← hqj]) h2
              have := congrArg Fin.val this; simp at this; omega
      · intro i₁ i₂ j h1 h2
        unfold restrictF at h1 h2
        cases hf1 : f i₁.castSucc with
        | none => simp [hf1] at h1
        | some q₁ =>
          cases hf2 : f i₂.castSucc with
          | none => simp [hf2] at h2
          | some q₂ =>
            simp only [hf1] at h1; simp only [hf2] at h2
            split_ifs at h1 with hq1
            split_ifs at h2 with hq2
            have he1 : q₁ = j.castSucc := Fin.ext (congrArg (fun x : Fin t => x.val) (Option.some.inj h1))
            have he2 : q₂ = j.castSucc := Fin.ext (congrArg (fun x : Fin t => x.val) (Option.some.inj h2))
            have hinj := hf_inj i₁.castSucc i₂.castSucc j.castSucc (by rwa [← he1]) (by rwa [← he2])
            exact Fin.ext (congrArg (fun x : Fin (t + 1) => x.val) hinj)
      · intro i j h
        unfold restrictF at h
        cases hfi : f i.castSucc with
        | none => simp [hfi] at h
        | some q =>
          simp only [hfi] at h
          split_ifs at h with hq
          have he : q = j.castSucc := Fin.ext (congrArg (fun x : Fin t => x.val) (Option.some.inj h))
          have hd := hf_dist i.castSucc j.castSucc (by rwa [← he])
          exact ⟨fun hij => hd.1 (by simp [hij]), hd.2⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres_pm⟩⟩
    -- Prove M_rot r (predU f, predV f) s' = 1
    -- Both T_opt conditions follow directly from hf_none and hf_unhit at t - 8 and t!
    have hT1 : T_opt r (predU f) (s'.1.erase r) (decide (r ∈ s'.2)) = true := by
      have hru_iff : r ∈ predU f ↔ (∃ i : Fin t, t = i.val + 8 ∧ (f i.castSucc = none ∨ f i.castSucc = some (Fin.last t))) := by
        simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi8, hmod, hc⟩
          exact ⟨i, by change i.val % 8 = t % 8 at hmod; omega, hc⟩
        · rintro ⟨i, hi8, hc⟩
          exact ⟨i, by omega, by change i.val % 8 = t % 8; omega, hc⟩
      -- Every element k ∈ s'.1 \ {r} is realized by some i < t with t + 1 ≤ i + 8
      have hmem_s1 : ∀ k : Fin 8, k ≠ r → (k ∈ s'.1 ↔ k ∈ predU f ∧ ¬ (∃ i : Fin t, t ≤ i.val + 8 ∧ i.val % 8 = k.val ∧ f i.castSucc = some (Fin.last t))) := by
        intro k hkr
        constructor
        · intro hk
          obtain ⟨i0, hi0_8, hi0_mod⟩ := hureal k hk
          have hi0_lt : i0.val < t := by
            have := i0.isLt; by_contra hge
            have : i0.val = t := by omega
            apply hkr; apply Fin.ext; simp [r, ← hi0_mod, this]
          let i : Fin t := ⟨i0.val, hi0_lt⟩
          have hi_none : f i.castSucc = none := by
            exact (hf_none i0).mpr ⟨hi0_8, by convert hk using 1; apply Fin.ext; exact hi0_mod⟩
          refine ⟨?_, ?_⟩
          · simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨i, by change t + 1 ≤ i0.val + 8 at hi0_8; change t ≤ i0.val + 8; omega, hi0_mod, Or.inl hi_none⟩
          · rintro ⟨i', hi'8, hi'_mod, hi'_last⟩
            have hii' : i' = i := Fin.ext (hwin_inj i'.val i.val i'.isLt i.isLt hi'8 (by change t + 1 ≤ i0.val + 8 at hi0_8; change t ≤ i0.val + 8; omega) (hi'_mod.trans hi0_mod.symm))
            subst hii'; rw [hi_none] at hi'_last; simp at hi'_last
        · rintro ⟨hk, hnot⟩
          simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases hk with ⟨i, hi8, hmod, hc⟩
          have hfn : f i.castSucc = none := hc.resolve_right fun h => hnot ⟨i, hi8, hmod, h⟩
          have := (hf_none i.castSucc).mp hfn
          convert this.2 using 1; apply Fin.ext; exact hmod.symm
      unfold T_opt
      by_cases hru : r ∈ predU f
      · rw [if_pos hru]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        obtain ⟨i8, hi8_eq, hi8_c⟩ := hru_iff.mp hru
        have hi8_last : f i8.castSucc = some (Fin.last t) := by
          refine hi8_c.resolve_left fun hn => ?_
          have := (hf_none i8.castSucc).mp hn; simp at this; omega
        constructor
        · intro hr2
          have hall : ∀ i : Fin (t + 1), f i ≠ some (Fin.last t) :=
            (hf_unhit (Fin.last t)).mpr ⟨by simp [Fin.last], by simpa [r, Fin.last] using hr2⟩
          exact hall i8.castSucc hi8_last
        · ext k
          simp only [Finset.mem_erase]
          by_cases hkr : k = r
          · subst hkr; simp
          · simp only [hkr, not_false_eq_true, true_and, hmem_s1 k hkr]
            constructor
            · exact fun ⟨hne, h⟩ => ⟨hne, h.1⟩
            · rintro ⟨hne, hk⟩; refine ⟨hne, hk, ?_⟩
              rintro ⟨i', hi'8, hi'_mod, hi'_last⟩
              have heq := hf_inj i'.castSucc i8.castSucc (Fin.last t) hi'_last hi8_last
              have : i'.val = i8.val := congrArg (fun x : Fin (t + 1) => x.val) heq
              apply hkr; apply Fin.ext; change k.val = t % 8; omega
      · rw [if_neg hru]
        by_cases hr2 : r ∈ s'.2
        · simp only [decide_eq_true_eq.mpr hr2, ite_true, decide_eq_true_eq]
          have hall : ∀ i : Fin (t + 1), f i ≠ some (Fin.last t) :=
            (hf_unhit (Fin.last t)).mpr ⟨by simp [Fin.last], by simpa [r, Fin.last] using hr2⟩
          ext k; simp only [Finset.mem_erase]
          by_cases hkr : k = r
          · subst hkr; simp [hru]
          · simp only [hkr, not_false_eq_true, true_and, hmem_s1 k hkr]
            exact ⟨fun ⟨_, h⟩ => h.1, fun hk => ⟨hkr, hk, fun ⟨i', _, _, h⟩ => hall i'.castSucc h⟩⟩
        · simp only [decide_eq_false_iff_not.mpr hr2, Bool.false_eq_true, ite_false, decide_eq_true_eq]
          have hnotall : ¬ ∀ i : Fin (t + 1), f i ≠ some (Fin.last t) := fun h =>
            hr2 (by have := (hf_unhit (Fin.last t)).mp h; simpa [r, Fin.last] using this.2)
          push_neg at hnotall
          obtain ⟨i0, hi0_last⟩ := hnotall
          have hi0_lt : i0.val < t := by
            have := i0.isLt; by_contra hge
            have : i0 = Fin.last t := Fin.ext (by simp [Fin.last]; omega)
            subst this
            exact (hf_dist (Fin.last t) (Fin.last t) hi0_last).1 rfl
          let i1 : Fin t := ⟨i0.val, hi0_lt⟩
          have hi1_8 : t ≤ i1.val + 8 := by
            have hd := (hf_dist i0 (Fin.last t) hi0_last).2
            change Nat.dist i0.val t ≤ 8 at hd; unfold Nat.dist at hd; change t ≤ i0.val + 8; omega
          let k1 : Fin 8 := ⟨i1.val % 8, Nat.mod_lt _ (by omega)⟩
          have hk1_mem : k1 ∈ predU f := by
            simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨i1, hi1_8, rfl, Or.inr hi0_last⟩
          refine ⟨k1, hk1_mem, ?_⟩
          ext k; simp only [Finset.mem_erase]
          by_cases hkr : k = r
          · subst hkr; simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_and]
            intro _ hk; exact hru hk
          · simp only [hkr, not_false_eq_true, true_and, hmem_s1 k hkr]
            constructor
            · rintro ⟨_, hk, hnot⟩
              refine ⟨fun hk1 => hnot ⟨i1, hi1_8, congrArg Fin.val hk1.symm, hi0_last⟩, hk⟩
            · rintro ⟨hkne, hk⟩
              refine ⟨hkr, hk, ?_⟩
              rintro ⟨i', hi'8, hi'_mod, hi'_last⟩
              have heq := hf_inj i'.castSucc i0 (Fin.last t) hi'_last hi0_last
              have : i'.val = i1.val := congrArg (fun x : Fin (t + 1) => x.val) heq
              apply hkne; apply Fin.ext; change k.val = i1.val % 8; omega
    -- Symmetric proof for T_opt r (predV f) (s'.2.erase r) (decide (r ∈ s'.1))
    have hT2 : T_opt r (predV f) (s'.2.erase r) (decide (r ∈ s'.1)) = true := by
      have hrv_iff : r ∈ predV f ↔ (∃ j : Fin t, t = j.val + 8 ∧ ((∀ i : Fin t, f i.castSucc ≠ some j.castSucc) ∨ f (Fin.last t) = some j.castSucc)) := by
        simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj8, hmod, hc⟩
          exact ⟨j, by change j.val % 8 = t % 8 at hmod; omega, hc⟩
        · rintro ⟨j, hj8, hc⟩
          exact ⟨j, by omega, by change j.val % 8 = t % 8; omega, hc⟩
      have hmem_s2 : ∀ k : Fin 8, k ≠ r → (k ∈ s'.2 ↔ k ∈ predV f ∧ ¬ (∃ j : Fin t, t ≤ j.val + 8 ∧ j.val % 8 = k.val ∧ f (Fin.last t) = some j.castSucc)) := by
        intro k hkr
        constructor
        · intro hk
          obtain ⟨j0, hj0_8, hj0_mod⟩ := hvreal k hk
          have hj0_lt : j0.val < t := by
            have := j0.isLt; by_contra hge
            have : j0.val = t := by omega
            apply hkr; apply Fin.ext; simp [r, ← hj0_mod, this]
          let j : Fin t := ⟨j0.val, hj0_lt⟩
          have hj_unhit : ∀ i : Fin (t + 1), f i ≠ some j0 :=
            (hf_unhit j0).mpr ⟨hj0_8, by convert hk using 1; apply Fin.ext; exact hj0_mod⟩
          refine ⟨?_, ?_⟩
          · simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨j, by change t + 1 ≤ j0.val + 8 at hj0_8; change t ≤ j0.val + 8; omega, hj0_mod, Or.inl fun i => hj_unhit i.castSucc⟩
          · rintro ⟨j', hj'8, hj'_mod, hj'_last⟩
            have hjj' : j' = j := Fin.ext (hwin_inj j'.val j.val j'.isLt j.isLt hj'8 (by change t + 1 ≤ j0.val + 8 at hj0_8; change t ≤ j0.val + 8; omega) (hj'_mod.trans hj0_mod.symm))
            subst hjj'; exact hj_unhit (Fin.last t) hj'_last
        · rintro ⟨hk, hnot⟩
          simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases hk with ⟨j, hj8, hmod, hc⟩
          have hun : ∀ i : Fin t, f i.castSucc ≠ some j.castSucc :=
            hc.resolve_right fun h => hnot ⟨j, hj8, hmod, h⟩
          have hfl : f (Fin.last t) ≠ some j.castSucc := fun h => hnot ⟨j, hj8, hmod, h⟩
          have hall : ∀ i : Fin (t + 1), f i ≠ some j.castSucc :=
            fun i => Fin.lastCases hfl (fun a => hun a) i
          have := (hf_unhit j.castSucc).mp hall
          convert this.2 using 1; apply Fin.ext; exact hmod.symm
      unfold T_opt
      by_cases hrv : r ∈ predV f
      · rw [if_pos hrv]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        obtain ⟨j8, hj8_eq, hj8_c⟩ := hrv_iff.mp hrv
        have hj8_last : f (Fin.last t) = some j8.castSucc := by
          by_contra hfl
          rcases hj8_c with hun | hl
          · have hall : ∀ i : Fin (t + 1), f i ≠ some j8.castSucc :=
              fun i => Fin.lastCases hfl (fun a => hun a) i
            have := (hf_unhit j8.castSucc).mp hall; simp at this; omega
          · exact hfl hl
        constructor
        · intro hr1
          have := (hf_none (Fin.last t)).mpr ⟨by simp [Fin.last], by simpa [r, Fin.last] using hr1⟩
          rw [hj8_last] at this; simp at this
        · ext k; simp only [Finset.mem_erase]
          by_cases hkr : k = r
          · subst hkr; simp
          · simp only [hkr, not_false_eq_true, true_and, hmem_s2 k hkr]
            constructor
            · exact fun ⟨hne, h⟩ => ⟨hne, h.1⟩
            · rintro ⟨hne, hk⟩; refine ⟨hne, hk, ?_⟩
              rintro ⟨j', hj'8, hj'_mod, hj'_last⟩
              rw [hj8_last] at hj'_last
              have : j'.val = j8.val := congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj hj'_last.symm)
              apply hkr; apply Fin.ext; change k.val = t % 8; omega
      · rw [if_neg hrv]
        by_cases hr1 : r ∈ s'.1
        · simp only [decide_eq_true_eq.mpr hr1, ite_true, decide_eq_true_eq]
          have hfl : f (Fin.last t) = none :=
            (hf_none (Fin.last t)).mpr ⟨by simp [Fin.last], by simpa [r, Fin.last] using hr1⟩
          ext k; simp only [Finset.mem_erase]
          by_cases hkr : k = r
          · subst hkr; simp [hrv]
          · simp only [hkr, not_false_eq_true, true_and, hmem_s2 k hkr]
            exact ⟨fun ⟨_, h⟩ => h.1, fun hk => ⟨hkr, hk, fun ⟨j', _, _, h⟩ => by rw [hfl] at h; simp at h⟩⟩
        · simp only [decide_eq_false_iff_not.mpr hr1, Bool.false_eq_true, ite_false, decide_eq_true_eq]
          have hfl_ne : f (Fin.last t) ≠ none := fun hn =>
            hr1 (by have := (hf_none (Fin.last t)).mp hn; simpa [r, Fin.last] using this.2)
          cases hfl : f (Fin.last t) with
          | none => exact absurd hfl hfl_ne
          | some j0 =>
            have hj0_lt : j0.val < t := by
              have := j0.isLt; by_contra hge
              have : j0 = Fin.last t := Fin.ext (by simp [Fin.last]; omega)
              subst this
              exact (hf_dist (Fin.last t) (Fin.last t) hfl).1 rfl
            let j1 : Fin t := ⟨j0.val, hj0_lt⟩
            have hj1_8 : t ≤ j1.val + 8 := by
              have hd := (hf_dist (Fin.last t) j0 hfl).2
              change Nat.dist t j0.val ≤ 8 at hd; unfold Nat.dist at hd; change t ≤ j0.val + 8; omega
            let k1 : Fin 8 := ⟨j1.val % 8, Nat.mod_lt _ (by omega)⟩
            have hk1_mem : k1 ∈ predV f := by
              simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨j1, hj1_8, rfl, Or.inr hfl⟩
            refine ⟨k1, hk1_mem, ?_⟩
            ext k; simp only [Finset.mem_erase]
            by_cases hkr : k = r
            · subst hkr; simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_and]
              intro _ hk; exact hrv hk
            · simp only [hkr, not_false_eq_true, true_and, hmem_s2 k hkr]
              constructor
              · rintro ⟨_, hk, hnot⟩
                refine ⟨fun hk1 => hnot ⟨j1, hj1_8, congrArg Fin.val hk1.symm, hfl⟩, hk⟩
              · rintro ⟨hkne, hk⟩
                refine ⟨hkr, hk, ?_⟩
                rintro ⟨j', hj'8, hj'_mod, hj'_last⟩
                rw [hfl] at hj'_last
                have : j'.val = j1.val := congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj hj'_last.symm)
                apply hkne; apply Fin.ext; change k.val = j1.val % 8; omega
    unfold M_rot
    rw [if_pos (by simp [hT1, hT2])]
  · -- Injectivity: f is uniquely determined by (predU f, predV f, restrictF f) and s'!
    intro f₁ hf₁ f₂ hf₂ heq
    have hpm1 := (Finset.mem_filter.mp hf₁).2
    have hpm2 := (Finset.mem_filter.mp hf₂).2
    have hU : predU f₁ = predU f₂ := congrArg (fun p => p.1.1) heq
    have hV : predV f₁ = predV f₂ := congrArg (fun p => p.1.2) heq
    have hR : restrictF f₁ = restrictF f₂ := eq_of_heq (Sigma.mk.inj heq).2
    have hwin_inj : ∀ a b : ℕ, a < t → b < t → t ≤ a + 8 → t ≤ b + 8 → a % 8 = b % 8 → a = b := by
      intro a b ha hb ha8 hb8 hm; omega
    -- Key lemma: if f₁ (Fin.last t) = some j₁ (with j₁ < t), then either
    -- (a) j₁.val + 8 = t (forced, so f₂ (Fin.last t) = some j₁ too!), or
    -- (b) k₁ ∉ s'.2, so in f₂, j₁ must also be matched to Fin.last t!
    have hlast_eq_sub : ∀ (g₁ g₂ : Fin (t + 1) → Option (Fin (t + 1))),
        isPartialMatch (t + 1) s'.1 s'.2 g₁ → isPartialMatch (t + 1) s'.1 s'.2 g₂ →
        predV g₁ = predV g₂ → restrictF g₁ = restrictF g₂ →
        ∀ j₁ : Fin (t + 1), g₁ (Fin.last t) = some j₁ → g₂ (Fin.last t) = some j₁ := by
      intro g₁ g₂ hg1 hg2 hVg hRg j₁ hj1
      have hj1_lt : j₁.val < t := by
        have := j₁.isLt; by_contra hge
        have : j₁ = Fin.last t := Fin.ext (by simp [Fin.last]; omega)
        subst this; exact (hg1.2.2.2.2.2 _ _ hj1).1 rfl
      have hj1_8 : t ≤ j₁.val + 8 := by
        have hd := (hg1.2.2.2.2.2 _ _ hj1).2; simp [Nat.dist] at hd; omega
      let j1' : Fin t := ⟨j₁.val, hj1_lt⟩
      let k₁ : Fin 8 := ⟨j₁.val % 8, Nat.mod_lt _ (by omega)⟩
      have hk1_in1 : k₁ ∈ predV g₁ := by
        simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨j1', hj1_8, rfl, Or.inr hj1⟩
      have hk1_in2 : k₁ ∈ predV g₂ := hVg ▸ hk1_in1
      simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and] at hk1_in2
      rcases hk1_in2 with ⟨j2', hj2_8, hj2_mod, hj2_c⟩
      have hjeq : j2' = j1' := Fin.ext (hwin_inj j2'.val j1'.val j2'.isLt j1'.isLt hj2_8 hj1_8 hj2_mod)
      subst hjeq
      have hj1_cs : j1'.castSucc = j₁ := Fin.ext rfl
      rw [hj1_cs] at hj2_c
      cases hj2_c with
      | inr h => exact h
      | inl hun2 =>
        by_cases hlast2 : g₂ (Fin.last t) = some j₁
        · exact hlast2
        · exfalso
          have hall2 : ∀ i : Fin (t + 1), g₂ i ≠ some j₁ := fun i =>
            Fin.lastCases hlast2 (fun a => hun2 a) i
          have h2_mem := (hg2.2.2.2.1 j₁).mp hall2
          have h1_hall : ∀ i : Fin (t + 1), g₁ i ≠ some j₁ := (hg1.2.2.2.1 j₁).mpr h2_mem
          exact h1_hall (Fin.last t) hj1
    have hlast_eq : f₁ (Fin.last t) = f₂ (Fin.last t) := by
      cases h1 : f₁ (Fin.last t) with
      | some j₁ => exact (hlast_eq_sub f₁ f₂ hpm1 hpm2 hV hR j₁ h1).symm
      | none =>
        cases h2 : f₂ (Fin.last t) with
        | none => rfl
        | some j₂ =>
          have := hlast_eq_sub f₂ f₁ hpm2 hpm1 hV.symm hR.symm j₂ h2
          rw [h1] at this; exact absurd this (by simp)
    -- Similarly for i < t: if g₁ i.castSucc = some (Fin.last t), then g₂ i.castSucc = some (Fin.last t)!
    have hrow_last_sub : ∀ (g₁ g₂ : Fin (t + 1) → Option (Fin (t + 1))),
        isPartialMatch (t + 1) s'.1 s'.2 g₁ → isPartialMatch (t + 1) s'.1 s'.2 g₂ →
        predU g₁ = predU g₂ →
        ∀ i₀ : Fin t, g₁ i₀.castSucc = some (Fin.last t) → g₂ i₀.castSucc = some (Fin.last t) := by
      intro g₁ g₂ hg1 hg2 hUg i₀ hi0
      have hi0_8 : t ≤ i₀.val + 8 := by
        have hd := (hg1.2.2.2.2.2 _ _ hi0).2; simp [Nat.dist] at hd; omega
      let k₀ : Fin 8 := ⟨i₀.val % 8, Nat.mod_lt _ (by omega)⟩
      have hk0_in1 : k₀ ∈ predU g₁ := by
        simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i₀, hi0_8, rfl, Or.inr hi0⟩
      have hk0_in2 : k₀ ∈ predU g₂ := hUg ▸ hk0_in1
      simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and] at hk0_in2
      rcases hk0_in2 with ⟨i2', hi2_8, hi2_mod, hi2_c⟩
      have hieq : i2' = i₀ := Fin.ext (hwin_inj i2'.val i₀.val i2'.isLt i₀.isLt hi2_8 hi0_8 hi2_mod)
      subst hieq
      refine hi2_c.resolve_left fun hn2 => ?_
      have h2_mem := (hg2.2.2.1 i2'.castSucc).mp hn2
      have h1_n := (hg1.2.2.1 i2'.castSucc).mpr h2_mem
      rw [hi0] at h1_n; simp at h1_n
    funext i
    refine Fin.lastCases hlast_eq (fun i₀ => ?_) i
    have hRi := congrFun hR i₀
    unfold restrictF at hRi
    cases h1 : f₁ i₀.castSucc with
    | some j₁ =>
      by_cases hj1 : j₁.val < t
      · simp only [h1, dif_pos hj1] at hRi
        cases h2 : f₂ i₀.castSucc with
        | none => simp [h2] at hRi
        | some j₂ =>
          simp only [h2] at hRi
          split_ifs at hRi with hj2
          have hje : j₁.val = j₂.val := congrArg (fun x : Fin t => x.val) (Option.some.inj hRi)
          exact congrArg some (Fin.ext hje)
      · have hj1_last : j₁ = Fin.last t := Fin.ext (by have := j₁.isLt; simp [Fin.last]; omega)
        subst hj1_last
        exact (hrow_last_sub f₁ f₂ hpm1 hpm2 hU i₀ h1).symm
    | none =>
      cases h2 : f₂ i₀.castSucc with
      | none => rfl
      | some j₂ =>
        by_cases hj2 : j₂.val < t
        · simp [h1, h2, dif_pos hj2] at hRi
        · have hj2_last : j₂ = Fin.last t := Fin.ext (by have := j₂.isLt; simp [Fin.last]; omega)
          subst hj2_last
          have := hrow_last_sub f₂ f₁ hpm2 hpm1 hU.symm i₀ h2
          rw [h1] at this; simp at this
  · -- Surjectivity: given (s, f₀) with M_rot r s s' = 1 and isPartialMatch t s.1 s.2 f₀,
    -- construct the unique extension f at step t + 1!
    intro p hp
    rcases p with ⟨s, f₀⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hM, hpm0⟩
    rcases hpm0 with ⟨hureal, hvreal, hf0_none, hf0_unhit, hf0_inj, hf0_dist⟩
    unfold M_rot at hM
    split_ifs at hM with hcond
    simp only [Bool.and_eq_true] at hcond
    rcases hcond with ⟨hT1, hT2⟩
    have hwin_inj : ∀ a b : ℕ, a < t → b < t → t ≤ a + 8 → t ≤ b + 8 → a % 8 = b % 8 → a = b := by
      intro a b ha hb ha8 hb8 hm; omega
    -- Extract the unique row i_to_last (if r ∉ s'.2) and unique col j_from_last (if r ∉ s'.1)
    have h_i_spec : (r ∈ s'.2 → r ∉ s.1) ∧
        (r ∉ s'.2 → ∃ i₀ : Fin t, t ≤ i₀.val + 8 ∧ f₀ i₀ = none ∧
          (∀ k : Fin 8, k ≠ r → (k ∈ s'.1 ↔ k ∈ s.1 ∧ k.val ≠ i₀.val % 8)) ∧
          (∀ i : Fin t, f₀ i = none → t = i.val + 8 → i = i₀)) := by
      unfold T_opt at hT1
      by_cases hru : r ∈ s.1
      · rw [if_pos hru] at hT1
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hT1
        rcases hT1 with ⟨hr2_not, her⟩
        refine ⟨fun hr2 => absurd hr2 hr2_not, fun _ => ?_⟩
        obtain ⟨i₀, hi0_8, hi0_mod⟩ := hureal r hru
        have hi0_none : f₀ i₀ = none := (hf0_none i₀).mpr ⟨hi0_8, by convert hru using 1; apply Fin.ext; exact hi0_mod⟩
        refine ⟨i₀, hi0_8, hi0_none, ?_, ?_⟩
        · intro k hkr
          have hmem := congrArg (k ∈ ·) her
          simp only [Finset.mem_erase, hkr, not_false_eq_true, true_and] at hmem
          have hmem' : k ∈ s'.1 ↔ k ∈ s.1 := by simpa [hkr] using hmem
          rw [hmem']
          constructor
          · intro hk; exact ⟨hk, fun h => hkr (by apply Fin.ext; exact h.trans hi0_mod)⟩
          · exact fun h => h.1
        · intro i _ hi8
          exact Fin.ext (hwin_inj i.val i₀.val i.isLt i₀.isLt (by omega) hi0_8 (by rw [hi0_mod]; simp [r]; omega))
      · rw [if_neg hru] at hT1
        by_cases hr2 : r ∈ s'.2
        · simp only [decide_eq_true_eq.mpr hr2, ite_true, decide_eq_true_eq] at hT1
          exact ⟨fun _ => hru, fun h => absurd hr2 h⟩
        · simp only [decide_eq_false_iff_not.mpr hr2, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hT1
          obtain ⟨k₀, hk0_mem, hk0_eq⟩ := hT1
          obtain ⟨i₀, hi0_8, hi0_mod⟩ := hureal k₀ hk0_mem
          have hi0_none : f₀ i₀ = none := (hf0_none i₀).mpr ⟨hi0_8, by convert hk0_mem using 1; apply Fin.ext; exact hi0_mod⟩
          refine ⟨fun h => absurd h hr2, fun _ => ⟨i₀, hi0_8, hi0_none, ?_, ?_⟩⟩
          · intro k hkr
            have hmem := congrArg (k ∈ ·) hk0_eq
            have hmem' : k ∈ s'.1 ↔ k ≠ k₀ ∧ k ∈ s.1 := by
              have := hmem; simpa [Finset.mem_erase, hkr] using this
            rw [hmem']
            constructor
            · rintro ⟨hkne, hk⟩; exact ⟨hk, fun h => hkne (by apply Fin.ext; exact h.trans hi0_mod)⟩
            · rintro ⟨hk, hne⟩; exact ⟨fun hk0 => hne (by rw [hk0, hi0_mod]), hk⟩
          · intro i hi_n hi8
            exfalso; apply hru
            have := (hf0_none i).mp hi_n
            convert this.2 using 1; apply Fin.ext; simp [r]; omega
    have h_j_spec : (r ∈ s'.1 → r ∉ s.2) ∧
        (r ∉ s'.1 → ∃ j₀ : Fin t, t ≤ j₀.val + 8 ∧ (∀ i : Fin t, f₀ i ≠ some j₀) ∧
          (∀ k : Fin 8, k ≠ r → (k ∈ s'.2 ↔ k ∈ s.2 ∧ k.val ≠ j₀.val % 8)) ∧
          (∀ j : Fin t, (∀ i : Fin t, f₀ i ≠ some j) → t = j.val + 8 → j = j₀)) := by
      unfold T_opt at hT2
      by_cases hrv : r ∈ s.2
      · rw [if_pos hrv] at hT2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hT2
        rcases hT2 with ⟨hr1_not, her⟩
        refine ⟨fun hr1 => absurd hr1 hr1_not, fun _ => ?_⟩
        obtain ⟨j₀, hj0_8, hj0_mod⟩ := hvreal r hrv
        have hj0_un : ∀ i : Fin t, f₀ i ≠ some j₀ := (hf0_unhit j₀).mpr ⟨hj0_8, by convert hrv using 1; apply Fin.ext; exact hj0_mod⟩
        refine ⟨j₀, hj0_8, hj0_un, ?_, ?_⟩
        · intro k hkr
          have hmem := congrArg (k ∈ ·) her
          have hmem' : k ∈ s'.2 ↔ k ∈ s.2 := by simpa [Finset.mem_erase, hkr] using hmem
          rw [hmem']
          constructor
          · intro hk; exact ⟨hk, fun h => hkr (by apply Fin.ext; exact h.trans hj0_mod)⟩
          · exact fun h => h.1
        · intro j _ hj8
          exact Fin.ext (hwin_inj j.val j₀.val j.isLt j₀.isLt (by omega) hj0_8 (by rw [hj0_mod]; simp [r]; omega))
      · rw [if_neg hrv] at hT2
        by_cases hr1 : r ∈ s'.1
        · simp only [decide_eq_true_eq.mpr hr1, ite_true, decide_eq_true_eq] at hT2
          exact ⟨fun _ => hrv, fun h => absurd hr1 h⟩
        · simp only [decide_eq_false_iff_not.mpr hr1, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hT2
          obtain ⟨k₀, hk0_mem, hk0_eq⟩ := hT2
          obtain ⟨j₀, hj0_8, hj0_mod⟩ := hvreal k₀ hk0_mem
          have hj0_un : ∀ i : Fin t, f₀ i ≠ some j₀ := (hf0_unhit j₀).mpr ⟨hj0_8, by convert hk0_mem using 1; apply Fin.ext; exact hj0_mod⟩
          refine ⟨fun h => absurd h hr1, fun _ => ⟨j₀, hj0_8, hj0_un, ?_, ?_⟩⟩
          · intro k hkr
            have hmem := congrArg (k ∈ ·) hk0_eq
            have hmem' : k ∈ s'.2 ↔ k ≠ k₀ ∧ k ∈ s.2 := by
              have := hmem; simpa [Finset.mem_erase, hkr] using this
            rw [hmem']
            constructor
            · rintro ⟨hkne, hk⟩; exact ⟨hk, fun h => hkne (by apply Fin.ext; exact h.trans hj0_mod)⟩
            · rintro ⟨hk, hne⟩; exact ⟨fun hk0 => hne (by rw [hk0, hj0_mod]), hk⟩
          · intro j hj_u hj8
            exfalso; apply hrv
            have := (hf0_unhit j).mp hj_u
            convert this.2 using 1; apply Fin.ext; simp [r]; omega
    -- Also for the `r ∈ s'.2` branch, record `s'.1.erase r = s.1`
    have h_er1 : r ∈ s'.2 → ∀ k : Fin 8, k ≠ r → (k ∈ s'.1 ↔ k ∈ s.1) := by
      intro hr2 k hkr
      unfold T_opt at hT1
      rw [if_neg (h_i_spec.1 hr2), if_pos (by simp [hr2])] at hT1
      simp only [decide_eq_true_eq] at hT1
      have hmem := congrArg (k ∈ ·) hT1
      simpa [Finset.mem_erase, hkr] using hmem
    have h_er2 : r ∈ s'.1 → ∀ k : Fin 8, k ≠ r → (k ∈ s'.2 ↔ k ∈ s.2) := by
      intro hr1 k hkr
      unfold T_opt at hT2
      rw [if_neg (h_j_spec.1 hr1), if_pos (by simp [hr1])] at hT2
      simp only [decide_eq_true_eq] at hT2
      have hmem := congrArg (k ∈ ·) hT2
      simpa [Finset.mem_erase, hkr] using hmem
    -- Build f : Fin (t + 1) → Option (Fin (t + 1))
    let f : Fin (t + 1) → Option (Fin (t + 1)) := fun i =>
      if hi : i.val < t then
        let i' : Fin t := ⟨i.val, hi⟩
        match f₀ i' with
        | some j' => some j'.castSucc
        | none =>
          if hr2 : r ∈ s'.2 then none
          else if i' = (h_i_spec.2 hr2).choose then some (Fin.last t)
          else none
      else
        if hr1 : r ∈ s'.1 then none
        else some (h_j_spec.2 hr1).choose.castSucc
    have hf_cs : ∀ i : Fin t, f i.castSucc =
        match f₀ i with
        | some j' => some j'.castSucc
        | none =>
          if hr2 : r ∈ s'.2 then none
          else if i = (h_i_spec.2 hr2).choose then some (Fin.last t)
          else none := fun i => by simp [f, i.isLt]
    have hf_last : f (Fin.last t) =
        if hr1 : r ∈ s'.1 then none
        else some (h_j_spec.2 hr1).choose.castSucc := by simp [f]
    -- Verify restrictF f = f₀
    have hres_eq : restrictF f = f₀ := by
      funext i
      unfold restrictF
      rw [hf_cs i]
      cases hfi : f₀ i with
      | some j' => simp [j'.isLt]
      | none => split_ifs <;> simp
    -- Verify isPartialMatch (t + 1) s'.1 s'.2 f
    have hpm_f : isPartialMatch (t + 1) s'.1 s'.2 f := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        by_cases hkr : k = r
        · subst hkr; exact ⟨Fin.last t, by simp, rfl⟩
        · have hks : k ∈ s.1 := by
            by_cases hr2 : r ∈ s'.2
            · exact (h_er1 hr2 k hkr).mp hk
            · exact ((h_i_spec.2 hr2).choose_spec.2.2.1 k hkr).mp hk |>.1
          obtain ⟨i, hi8, himod⟩ := hureal k hks
          refine ⟨i.castSucc, ?_, himod⟩
          simp; by_contra hlt
          have hi_eq : t = i.val + 8 := by omega
          apply hkr; apply Fin.ext; simp [r, ← himod]; omega
      · intro k hk
        by_cases hkr : k = r
        · subst hkr; exact ⟨Fin.last t, by simp, rfl⟩
        · have hks : k ∈ s.2 := by
            by_cases hr1 : r ∈ s'.1
            · exact (h_er2 hr1 k hkr).mp hk
            · exact ((h_j_spec.2 hr1).choose_spec.2.2.1 k hkr).mp hk |>.1
          obtain ⟨j, hj8, hjmod⟩ := hvreal k hks
          refine ⟨j.castSucc, ?_, hjmod⟩
          simp; by_contra hlt
          have hj_eq : t = j.val + 8 := by omega
          apply hkr; apply Fin.ext; simp [r, ← hjmod]; omega
      · intro i
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · rw [hf_last]; split_ifs with hr1 <;> simp [r, hr1]
        · rw [hf_cs i₀]
          cases hfi : f₀ i₀ with
          | some j' =>
            simp only [reduceCtorEq, false_iff, not_and]
            intro hi8 hmem
            have hkr : (⟨i₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ≠ r := by
              intro h; have hval : i₀.val % 8 = t % 8 := congrArg Fin.val h
              change t + 1 ≤ i₀.val + 8 at hi8; omega
            have hks : (⟨i₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ s.1 := by
              by_cases hr2 : r ∈ s'.2
              · exact (h_er1 hr2 _ hkr).mp hmem
              · exact ((h_i_spec.2 hr2).choose_spec.2.2.1 _ hkr).mp hmem |>.1
            have := (hf0_none i₀).mpr ⟨by simp at hi8; omega, hks⟩
            rw [hfi] at this; simp at this
          | none =>
            have h0 := (hf0_none i₀).mp hfi
            by_cases hr2 : r ∈ s'.2
            · simp only [dif_pos hr2, true_iff]
              have hkr : (⟨i₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ≠ r := by
                intro h; exact h_i_spec.1 hr2 (by rw [← h]; exact h0.2)
              exact ⟨by by_contra h; have h1 : ¬ t + 1 ≤ i₀.val + 8 := h; exfalso; apply hkr; exact Fin.ext (by change i₀.val % 8 = t % 8; omega),
                     (h_er1 hr2 _ hkr).mpr h0.2⟩
            · simp only [dif_neg hr2]
              set iStar := (h_i_spec.2 hr2).choose
              have hspec := (h_i_spec.2 hr2).choose_spec
              by_cases heq : i₀ = iStar
              · simp only [if_pos heq, reduceCtorEq, false_iff, not_and]
                intro hi8 hmem
                have hkr : (⟨i₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ≠ r := by
                  intro h; have hval : i₀.val % 8 = t % 8 := congrArg Fin.val h
                  change t + 1 ≤ i₀.val + 8 at hi8; omega
                exact ((hspec.2.2.1 _ hkr).mp hmem).2 (by rw [heq])
              · simp only [if_neg heq, true_iff]
                have hne_8 : t ≠ i₀.val + 8 := fun h => heq (hspec.2.2.2 i₀ hfi h)
                have hkr : (⟨i₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ≠ r := by
                  intro h; have hval : i₀.val % 8 = t % 8 := congrArg Fin.val h; omega
                have hmod_ne : i₀.val % 8 ≠ iStar.val % 8 := fun h =>
                  heq (Fin.ext (hwin_inj i₀.val iStar.val i₀.isLt iStar.isLt h0.1 hspec.1 h))
                exact ⟨by change t + 1 ≤ i₀.val + 8; omega, (hspec.2.2.1 _ hkr).mpr ⟨h0.2, hmod_ne⟩⟩
      · intro j
        refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · constructor
          · intro hall
            by_cases hr2 : r ∈ s'.2
            · exact ⟨by change t + 1 ≤ t + 8; omega, by simpa [r] using hr2⟩
            · exfalso
              set iStar := (h_i_spec.2 hr2).choose
              have hspec := (h_i_spec.2 hr2).choose_spec
              have : f iStar.castSucc = some (Fin.last t) := by
                rw [hf_cs iStar, hspec.2.1]; simp [hr2, iStar]
              exact hall iStar.castSucc this
          · rintro ⟨_, hr2'⟩ i hi
            have hr2 : r ∈ s'.2 := by simpa [r] using hr2'
            refine Fin.lastCases (fun h => by rw [hf_last] at h; split_ifs at h <;> simp at h) (fun i₀ h => ?_) i hi
            rw [hf_cs i₀] at h
            cases hf0 : f₀ i₀ with
            | none => rw [hf0] at h; simp [hr2] at h
            | some j' =>
              rw [hf0] at h; dsimp only at h
              have := congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj h)
              simp [Fin.last] at this; have := j'.isLt; omega
        · constructor
          · intro hall
            have h0_un : ∀ i : Fin t, f₀ i ≠ some j₀ := fun i hi =>
              hall i.castSucc (by rw [hf_cs i, hi])
            have h0 := (hf0_unhit j₀).mp h0_un
            by_cases hr1 : r ∈ s'.1
            · have hkr : (⟨j₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ≠ r := by
                intro h; exact h_j_spec.1 hr1 (by rw [← h]; exact h0.2)
              exact ⟨by by_contra h; have h1 : ¬ t + 1 ≤ j₀.val + 8 := h; exfalso; apply hkr; exact Fin.ext (by change j₀.val % 8 = t % 8; omega),
                     (h_er2 hr1 _ hkr).mpr h0.2⟩
            · set jStar := (h_j_spec.2 hr1).choose
              have hspec := (h_j_spec.2 hr1).choose_spec
              have hjne : j₀ ≠ jStar := by
                intro heq; apply hall (Fin.last t)
                rw [hf_last]; simp [hr1, heq, jStar]
              have hne_8 : t ≠ j₀.val + 8 := fun h => hjne (hspec.2.2.2 j₀ h0_un h)
              have hkr : (⟨j₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ≠ r := by
                intro h; have hval : j₀.val % 8 = t % 8 := congrArg Fin.val h; omega
              have hmod_ne : j₀.val % 8 ≠ jStar.val % 8 := fun h =>
                hjne (Fin.ext (hwin_inj j₀.val jStar.val j₀.isLt jStar.isLt h0.1 hspec.1 h))
              exact ⟨by change t + 1 ≤ j₀.val + 8; omega, (hspec.2.2.1 _ hkr).mpr ⟨h0.2, hmod_ne⟩⟩
          · rintro ⟨hj8, hmem⟩ i hi
            have hkr : (⟨j₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ≠ r := by
              intro h; have hval : j₀.val % 8 = t % 8 := congrArg Fin.val h
              change t + 1 ≤ j₀.val + 8 at hj8; omega
            refine Fin.lastCases ?_ (fun i₀ => ?_) i hi
            · rw [hf_last]
              split_ifs with hr1
              · simp
              · intro heq
                have hj_eq : (h_j_spec.2 hr1).choose = j₀ := Fin.ext (congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj heq))
                exact ((h_j_spec.2 hr1).choose_spec.2.2.1 _ hkr).mp hmem |>.2 (by rw [hj_eq])
            · rw [hf_cs i₀]
              cases hfi : f₀ i₀ with
              | none =>
                dsimp only; split_ifs <;> intro heq
                · simp at heq
                · have := congrArg Fin.val (Option.some.inj heq); simp [Fin.last] at this; omega
                · simp at heq
              | some j' =>
                dsimp only; intro heq
                have hjeq : j' = j₀ := Fin.ext (congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj heq))
                have hks : (⟨j₀.val % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) ∈ s.2 := by
                  by_cases hr1 : r ∈ s'.1
                  · exact (h_er2 hr1 _ hkr).mp hmem
                  · exact ((h_j_spec.2 hr1).choose_spec.2.2.1 _ hkr).mp hmem |>.1
                exact (hf0_unhit j₀).mpr ⟨by change t + 1 ≤ j₀.val + 8 at hj8; omega, hks⟩ i₀ (by rw [hfi, hjeq])
      · intro i₁ i₂ j h1 h2
        refine Fin.lastCases (fun h1 => ?_) (fun a₁ h1 => ?_) i₁ h1
        · refine Fin.lastCases (fun _ => rfl) (fun a₂ h2 => ?_) i₂ h2
          rw [hf_last] at h1; rw [hf_cs a₂] at h2
          split_ifs at h1 with hr1
          cases hfa : f₀ a₂ with
          | none =>
            rw [hfa] at h2; dsimp only at h2
            split_ifs at h2
            have := congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj (h2.trans h1.symm))
            simp [Fin.last] at this; have := (h_j_spec.2 hr1).choose.isLt; omega
          | some j' =>
            rw [hfa] at h2; dsimp only at h2
            have heq : j' = (h_j_spec.2 hr1).choose := Fin.ext (congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj (h2.trans h1.symm)))
            subst heq
            exact absurd hfa ((h_j_spec.2 hr1).choose_spec.2.1 a₂)
        · refine Fin.lastCases (fun h2 => ?_) (fun a₂ h2 => ?_) i₂ h2
          · rw [hf_cs a₁] at h1; rw [hf_last] at h2
            split_ifs at h2 with hr1
            cases hfa : f₀ a₁ with
            | none =>
              rw [hfa] at h1; dsimp only at h1
              split_ifs at h1
              have := congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj (h1.trans h2.symm))
              simp [Fin.last] at this; have := (h_j_spec.2 hr1).choose.isLt; omega
            | some j' =>
              rw [hfa] at h1; dsimp only at h1
              have heq : j' = (h_j_spec.2 hr1).choose := Fin.ext (congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj (h1.trans h2.symm)))
              subst heq
              exact absurd hfa ((h_j_spec.2 hr1).choose_spec.2.1 a₁)
          · rw [hf_cs a₁] at h1; rw [hf_cs a₂] at h2
            cases hfa1 : f₀ a₁ with
            | none =>
              rw [hfa1] at h1; dsimp only at h1
              split_ifs at h1 with hr2 heq1
              cases hfa2 : f₀ a₂ with
              | none =>
                rw [hfa2] at h2; dsimp only at h2
                split_ifs at h2 with _ heq2
                exact congrArg Fin.castSucc (heq1.trans (by exact Eq.symm (by assumption)))
              | some j' =>
                rw [hfa2] at h2; dsimp only at h2
                have := congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj (h2.trans h1.symm))
                simp [Fin.last] at this; have := j'.isLt; omega
            | some j₁ =>
              rw [hfa1] at h1; dsimp only at h1
              cases hfa2 : f₀ a₂ with
              | none =>
                rw [hfa2] at h2; dsimp only at h2
                split_ifs at h2 with hr2 heq2
                have := congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj (h1.trans h2.symm))
                simp [Fin.last] at this; have := j₁.isLt; omega
              | some j₂ =>
                rw [hfa2] at h2; dsimp only at h2
                have hjeq : j₁ = j₂ := Fin.ext (congrArg (fun x : Fin (t + 1) => x.val) (Option.some.inj (h1.trans h2.symm)))
                subst hjeq
                exact congrArg Fin.castSucc (hf0_inj a₁ a₂ j₁ hfa1 hfa2)
      · intro i j h
        refine Fin.lastCases ?_ (fun a => ?_) i h
        · rw [hf_last]
          split_ifs with hr1
          · simp
          · intro heq
            have hj : j = (h_j_spec.2 hr1).choose.castSucc := (Option.some.inj heq).symm
            subst hj
            have hspec := (h_j_spec.2 hr1).choose_spec
            exact ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
                   by simp [Nat.dist]; omega⟩
        · rw [hf_cs a]
          cases hfa : f₀ a with
          | none =>
            split_ifs with hr2 heq
            · simp
            · intro heq'
              have hj : j = Fin.last t := (Option.some.inj heq').symm
              subst hj; subst heq
              have hspec := (h_i_spec.2 hr2).choose_spec
              exact ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
                     by simp [Nat.dist]; omega⟩
            · simp
          | some j' =>
            intro heq
            have hj : j = j'.castSucc := (Option.some.inj heq).symm
            subst hj
            have hd := hf0_dist a j' hfa
            exact ⟨fun h => hd.1 (Fin.ext (by simpa using congrArg Fin.val h)), hd.2⟩
    -- Verify predU f = s.1 and predV f = s.2
    have hpredU_eq : predU f = s.1 := by
      ext k; simp only [predU, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi8, himod, hc⟩
        have hfn : f₀ i = none := by
          rcases hc with hn | hl
          · have : restrictF f i = none := by unfold restrictF; simp [hn]
            rwa [hres_eq] at this
          · have : restrictF f i = none := by unfold restrictF; simp [hl]
            rwa [hres_eq] at this
        have := (hf0_none i).mp hfn
        convert this.2 using 1; apply Fin.ext; exact himod.symm
      · intro hk
        obtain ⟨i, hi8, himod⟩ := hureal k hk
        have hfn : f₀ i = none := (hf0_none i).mpr ⟨hi8, by convert hk using 1; apply Fin.ext; exact himod⟩
        refine ⟨i, hi8, himod, ?_⟩
        rw [hf_cs i, hfn]; split_ifs <;> simp
    have hpredV_eq : predV f = s.2 := by
      ext k; simp only [predV, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj8, hjmod, hc⟩
        have hjun : ∀ i : Fin t, f₀ i ≠ some j := by
          intro i hi
          have hfi : f i.castSucc = some j.castSucc := by rw [hf_cs i, hi]
          rcases hc with hun | hl
          · exact hun i hfi
          · have := hpm_f.2.2.2.2.1 i.castSucc (Fin.last t) j.castSucc hfi hl
            have := congrArg Fin.val this; simp at this; omega
        have := (hf0_unhit j).mp hjun
        convert this.2 using 1; apply Fin.ext; exact hjmod.symm
      · intro hk
        obtain ⟨j, hj8, hjmod⟩ := hvreal k hk
        have hjun : ∀ i : Fin t, f₀ i ≠ some j := (hf0_unhit j).mpr ⟨hj8, by convert hk using 1; apply Fin.ext; exact hjmod⟩
        refine ⟨j, hj8, hjmod, ?_⟩
        by_cases hfl : f (Fin.last t) = some j.castSucc
        · exact Or.inr hfl
        · left; intro i hfi
          have : restrictF f i = some j := by unfold restrictF; simp [hfi, j.isLt]
          rw [hres_eq] at this; exact hjun i this
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm_f⟩, ?_⟩
    exact Sigma.ext (Prod.ext hpredU_eq hpredV_eq) (heq_of_eq hres_eq)

/-- Exact identity: `sequence n = vecCanon n (∅, ∅)` for all `n : ℕ`. -/
theorem sequence_eq_vecCanon (n : ℕ) : OMA.S_oeis_a259781.sequence n = vecCanon n (∅, ∅) := by
  rw [← pmCount_empty_eq_sequence, ← vecRot_empty_eq_vecCanon]
  suffices h : ∀ t s, pmCount t s = vecRot t s from h n (∅, ∅)
  intro t; induction t with
  | zero => intro s; simp [pmCount_zero, vecRot]
  | succ t ih =>
    intro s; rw [pmCount_succ]; simp only [vecRot, ih]

/-! ### Part 3: Symmetric Quotient `M_sym` (`6563 × 6563`) and Upper Bound -/

/-- Subtype of symmetric state representatives: `(u, v)` with `|u| = |v|` and `code u ≤ code v`. -/
def maskCode (u : MaskF) : ℕ := ∑ i ∈ u, 2 ^ i.val

def isSymRep (s : StateF) : Bool :=
  decide (s.1.card = s.2.card ∧ maskCode s.1 ≤ maskCode s.2)

abbrev SymState := { s : StateF // isSymRep s = true }

lemma maskCode_testBit (w : MaskF) (k : Fin 8) : (maskCode w).testBit k.val = decide (k ∈ w) := by
  unfold maskCode
  have hsum_bits : ∀ (S : Finset (Fin 8)) (b : ℕ),
      (∑ i ∈ S, 2 ^ i.val).testBit b = decide (∃ i ∈ S, i.val = b) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro b; simp
    | cons a S ha ih =>
      intro b
      rw [Finset.sum_cons]
      have hdisj : ∀ c : ℕ, ((2 ^ a.val).testBit c && (∑ i ∈ S, 2 ^ i.val).testBit c) = false := by
        intro c
        rw [Nat.testBit_two_pow, ih c]
        by_cases hc : a.val = c
        · subst hc
          have hno : ¬ ∃ i ∈ S, i.val = a.val := by
            rintro ⟨i, hi, heq⟩; exact ha (Fin.ext heq ▸ hi)
          simp [hno]
        · simp [hc]
      have hadd_eq_or : ∀ (x y : ℕ), (∀ c, (x.testBit c && y.testBit c) = false) → x + y = x ||| y := by
        intro x
        induction x using Nat.binaryRec with
        | zero => intro y _; simp
        | bit bx x ih =>
          intro y hd
          have hbit : ∀ c, ((Nat.bit bx x).testBit c && y.testBit c) = false := hd
          have hy_b : (bx && y.testBit 0) = false := by
            have := hbit 0; simpa [Nat.testBit_bit_zero] using this
          have hrest : ∀ c, (x.testBit c && (y / 2).testBit c) = false := by
            intro c
            have := hbit (c + 1)
            simpa [Nat.testBit_bit_succ, Nat.testBit_succ] using this
          have ih' := ih (y / 2) hrest
          have hbits : (bx && y.bodd) = false := by
            have h0 : y.testBit 0 = y.bodd := by simp [Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod, Nat.bodd]
            rwa [← h0]
          have hy_eq : y = Nat.bit y.bodd (y / 2) := by
            have := Nat.bit_bodd_div2 y; simpa [Nat.div2_val] using this.symm
          have hor : Nat.bit bx x ||| Nat.bit y.bodd (y / 2) = Nat.bit (bx || y.bodd) (x ||| y / 2) := by
            apply Nat.eq_of_testBit_eq; intro c
            cases c with
            | zero => simp [Nat.testBit_or, Nat.testBit_bit_zero]
            | succ c => simp [Nat.testBit_or, Nat.testBit_bit_succ]
          rw [hy_eq, hor, Nat.bit_val, Nat.bit_val, Nat.bit_val]
          have hbool : (bx || y.bodd).toNat = bx.toNat + y.bodd.toNat := by
            cases bx <;> cases h : y.bodd <;> simp [h] at hy_b hbits ⊢
          omega
      rw [hadd_eq_or _ _ hdisj, Nat.testBit_or, Nat.testBit_two_pow, ih b]
      by_cases hb : a.val = b
      · simp [hb]
      · simp [hb]
  rw [hsum_bits w k.val]
  congr 1; apply propext
  constructor
  · rintro ⟨i, hi, heq⟩; exact Fin.ext heq ▸ hi
  · intro hk; exact ⟨k, hk, rfl⟩

lemma maskCode_injective : Function.Injective maskCode := by
  intro u v h
  ext k
  have hk := congrArg (fun x => Nat.testBit x k.val) h
  simpa [maskCode_testBit] using hk

lemma maskCode_lt (w : MaskF) : maskCode w < 256 := by
  unfold maskCode
  calc ∑ i ∈ w, 2 ^ i.val
      ≤ ∑ i : Fin 8, 2 ^ i.val := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ < 256 := by decide

def pop8 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 8)).filter fun i => n.testBit i.val = true).card

lemma maskCode_pop8 (w : MaskF) : pop8 (maskCode w) = w.card := by
  unfold pop8; congr 1; ext i; simp [maskCode_testBit]

set_option maxRecDepth 4096 in
lemma card_SymState : Fintype.card SymState = 6563 := by
  let toFin : SymState → (Fin 256 × Fin 256) := fun s =>
    (⟨maskCode s.1.1, maskCode_lt s.1.1⟩, ⟨maskCode s.1.2, maskCode_lt s.1.2⟩)
  let fromFin : Fin 256 → MaskF := fun x =>
    Finset.univ.filter fun i : Fin 8 => x.val.testBit i.val = true
  have hleft : ∀ w : MaskF, fromFin ⟨maskCode w, maskCode_lt w⟩ = w := fun w => by
    ext i; simp [fromFin, maskCode_testBit]
  have hright : ∀ x : Fin 256, maskCode (fromFin x) = x.val := fun x => by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 8
    · have := maskCode_testBit (fromFin x) ⟨b, hb⟩
      simpa [fromFin] using this
    · have hlt : maskCode (fromFin x) < 2 ^ b :=
        lt_of_lt_of_le (maskCode_lt _) (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ b))
      have hlt2 : x.val < 2 ^ b :=
        lt_of_lt_of_le x.isLt (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ b))
      rw [Nat.testBit_lt_two_pow hlt, Nat.testBit_lt_two_pow hlt2]
  -- Count `{(x, y) : Fin 256 × Fin 256 | pop8 x = pop8 y ∧ x ≤ y}` directly!
  let S : Finset (Fin 256 × Fin 256) :=
    Finset.univ.filter fun p => pop8 p.1.val = pop8 p.2.val ∧ p.1.val ≤ p.2.val
  have hS_card : S.card = 6563 := by
    have hsum : S.card = ∑ c ∈ Finset.range 9,
        let n := ((Finset.univ : Finset (Fin 256)).filter fun x => pop8 x.val = c).card
        n * (n + 1) / 2 := by
      have hpart : S = (Finset.range 9).biUnion fun c =>
          let C := (Finset.univ : Finset (Fin 256)).filter fun x => pop8 x.val = c
          (C ×ˢ C).filter fun p => p.1.val ≤ p.2.val := by
        ext ⟨x, y⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_product]
        constructor
        · rintro ⟨hpop, hle⟩
          have hpc : pop8 x.val < 9 := by
            calc pop8 x.val ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_filter_le _ _
              _ < 9 := by decide
          exact ⟨pop8 x.val, hpc, ⟨rfl, hpop.symm⟩, hle⟩
        · rintro ⟨c, _, ⟨hx, hy⟩, hle⟩; exact ⟨hx.trans hy.symm, hle⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        -- Card of {(x, y) ∈ C × C | x ≤ y} = C.card * (C.card + 1) / 2
        set C := (Finset.univ : Finset (Fin 256)).filter fun x => pop8 x.val = c
        have hdiag : ((C ×ˢ C).filter fun p => p.1 = p.2).card = C.card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          · intro p₁ hp₁ p₂ hp₂ heq
            have e1 := (Finset.mem_filter.mp hp₁).2
            have e2 := (Finset.mem_filter.mp hp₂).2
            ext <;> simp_all
          · intro x hx; exact ⟨(x, x), by simp [hx], rfl⟩
        have hlt_eq : ((C ×ˢ C).filter fun p => p.1.val < p.2.val).card =
            ((C ×ˢ C).filter fun p => p.2.val < p.1.val).card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
          · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro p hp; refine ⟨(p.2, p.1), ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        have htot : ((C ×ˢ C).filter fun p => p.1.val ≤ p.2.val).card +
            ((C ×ˢ C).filter fun p => p.2.val < p.1.val).card = C.card * C.card := by
          rw [← Finset.card_union_of_disjoint, ← Finset.card_product]
          · exact congrArg Finset.card (Finset.ext fun p => by
              simp only [Finset.mem_union, Finset.mem_filter]
              exact ⟨fun h => h.elim And.left And.left, fun h => by
                by_cases hle : p.1.val ≤ p.2.val
                · exact Or.inl ⟨h, hle⟩
                · exact Or.inr ⟨h, by omega⟩⟩)
          · rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
        have hsplit : ((C ×ˢ C).filter fun p => p.1.val ≤ p.2.val).card =
            ((C ×ˢ C).filter fun p => p.1.val < p.2.val).card + ((C ×ˢ C).filter fun p => p.1 = p.2).card := by
          rw [← Finset.card_union_of_disjoint]
          · exact congrArg Finset.card (Finset.ext fun p => by
              simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro ⟨hp, hle⟩
                by_cases heq : p.1 = p.2
                · exact Or.inr ⟨hp, heq⟩
                · exact Or.inl ⟨hp, lt_of_le_of_ne hle (fun h => heq (Fin.ext h))⟩
              · rintro (⟨hp, hlt⟩ | ⟨hp, heq⟩)
                · exact ⟨hp, le_of_lt hlt⟩
                · exact ⟨hp, by rw [heq]⟩)
          · rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h2] at h1; omega
        have hmul2 : 2 * ((C ×ˢ C).filter fun p => p.1.val ≤ p.2.val).card = C.card * (C.card + 1) := by
          nlinarith [hdiag, hlt_eq, htot, hsplit]
        dsimp only; rw [← hmul2, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.1.1.symm.trans h2.1.1)
    rw [hsum]
    have hbin : ((Finset.range 9).sum fun c =>
        let n := ((Finset.univ : Finset (Fin 256)).filter fun x => pop8 x.val = c).card
        n * (n + 1) / 2) = 6563 := by
      have hcard : ∀ c ∈ Finset.range 9,
          ((Finset.univ : Finset (Fin 256)).filter fun x => pop8 x.val = c).card = Nat.choose 8 c := by
        intro c _
        have hch : Nat.choose 8 c = ((Finset.univ : Finset (Fin 8)).powersetCard c).card := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hch]
        refine Finset.card_bij (fun x _ => fromFin x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
          rw [← maskCode_pop8, hright x, hx]
        · intro x₁ _ x₂ _ heq
          apply Fin.ext; rw [← hright x₁, ← hright x₂, heq]
        · intro w hw
          have hwcard : w.card = c := (Finset.mem_powersetCard.mp hw).2
          refine ⟨⟨maskCode w, maskCode_lt w⟩, ?_, hleft w⟩
          simp [maskCode_pop8, hwcard]
      have hsum_eq : ((Finset.range 9).sum fun c =>
          let n := ((Finset.univ : Finset (Fin 256)).filter fun x => pop8 x.val = c).card
          n * (n + 1) / 2) =
          (Finset.range 9).sum fun c => Nat.choose 8 c * (Nat.choose 8 c + 1) / 2 :=
        Finset.sum_congr rfl fun c hc => by dsimp only; rw [hcard c hc]
      rw [hsum_eq]
      rfl
    exact hbin
  rw [← hS_card]
  refine Fintype.card_of_bijective (f := fun s : SymState => (⟨toFin s, by
    have hs := s.2; simp only [isSymRep, decide_eq_true_eq] at hs
    simp only [S, toFin, Finset.mem_filter, Finset.mem_univ, true_and, maskCode_pop8]
    exact hs⟩ : { p // p ∈ S })) ?_ |>.trans (Fintype.card_coe S)
  constructor
  · intro s₁ s₂ heq
    have := congrArg Subtype.val heq
    apply Subtype.ext; apply Prod.ext
    · exact maskCode_injective (congrArg (fun p => p.1.val) this)
    · exact maskCode_injective (congrArg (fun p => p.2.val) this)
  · rintro ⟨⟨x, y⟩, hxy⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    refine ⟨⟨(fromFin x, fromFin y), ?_⟩, ?_⟩
    · simp only [isSymRep, decide_eq_true_eq, hright]
      have hx : (fromFin x).card = pop8 x.val := by rw [← maskCode_pop8, hright]
      have hy : (fromFin y).card = pop8 y.val := by rw [← maskCode_pop8, hright]
      exact ⟨hx.trans (hxy.1.trans hy.symm), hxy.2⟩
    · apply Subtype.ext; apply Prod.ext <;> (apply Fin.ext; exact hright _)

/-- Quotient transfer matrix `M_sym : Matrix SymState SymState ℚ`. -/
def M_sym (s t : SymState) : ℚ :=
  ((M_canon s.1 t.1 + if s.1.1 = s.1.2 then 0 else M_canon (s.1.2, s.1.1) t.1 : ℕ) : ℚ)

def M_sym_mat : Matrix SymState SymState ℚ := M_sym

def initSym : SymState := ⟨(∅, ∅), by simp [isSymRep, maskCode]⟩

set_option maxRecDepth 2048 in
lemma M_sym_pow_eq (n : ℕ) (s : SymState) :
    (M_sym_mat ^ n) initSym s = (vecCanon n s.1 : ℚ) := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, vecCanon]
    by_cases h : initSym = s
    · subst h; simp [initSym]
    · have hne : s.1 ≠ (∅, ∅) := fun heq => h (Subtype.ext heq.symm)
      simp [h, hne]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [vecCanon, Nat.cast_sum, Nat.cast_mul]
    let validS : Finset StateF := Finset.univ.filter fun u : StateF => u.1.card = u.2.card
    have hrestrict : ∑ u : StateF, (vecCanon n u : ℚ) * (M_canon u s.1 : ℚ) =
        ∑ u ∈ validS, (vecCanon n u : ℚ) * (M_canon u s.1 : ℚ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      simp only [validS, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp [vecCanon_card_zero n u hu]
    rw [hrestrict]
    -- Partition `validS` into symmetric orbits indexed by `u : SymState`
    have hsym_eq : ∀ u : SymState, (M_sym_mat ^ n) initSym u * M_sym_mat u s =
        (vecCanon n u.1 : ℚ) * (M_canon u.1 s.1 : ℚ) +
        (if u.1.1 = u.1.2 then 0 else (vecCanon n (u.1.2, u.1.1) : ℚ) * (M_canon (u.1.2, u.1.1) s.1 : ℚ)) := by
      intro u
      rw [ih u]; simp only [M_sym_mat, M_sym, Nat.cast_add, mul_add]
      refine congrArg ((vecCanon n u.1 : ℚ) * (M_canon u.1 s.1 : ℚ) + ·) ?_
      by_cases h : u.1.1 = u.1.2
      · rw [if_pos h, if_pos h, Nat.cast_zero, mul_zero]
      · rw [if_neg h, if_neg h]
        have hvs := vecCanon_symm n u.1
        rw [hvs]
    rw [Finset.sum_congr rfl fun u _ => hsym_eq u]
    -- Now rewrite LHS as ∑_{t ∈ validS} by biUnion over orbits {u, swap u}
    have hpart : validS = Finset.univ.biUnion fun u : SymState =>
        ({u.1, (u.1.2, u.1.1)} : Finset StateF) := by
      ext ⟨a, b⟩
      simp only [validS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hcard
        by_cases hle : maskCode a ≤ maskCode b
        · exact ⟨⟨(a, b), by simp [isSymRep, hcard, hle]⟩, Or.inl rfl⟩
        · exact ⟨⟨(b, a), by simp [isSymRep, hcard.symm]; omega⟩, Or.inr rfl⟩
      · rintro ⟨u, hu | hu⟩
        · have h1 := (decide_eq_true_eq.mp u.2).1
          rcases Prod.mk.inj hu with ⟨rfl, rfl⟩; exact h1
        · have h1 := (decide_eq_true_eq.mp u.2).1
          rcases Prod.mk.inj hu with ⟨rfl, rfl⟩; exact h1.symm
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : u.1.1 = u.1.2
      · have heq : (u.1.2, u.1.1) = u.1 := Prod.ext h.symm h
        rw [heq, Finset.pair_eq_singleton]; simp [h]
      · have hne : u.1 ≠ (u.1.2, u.1.1) := fun heq => h (congrArg Prod.fst heq)
        simp [h, Finset.sum_pair hne]
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      apply hne; apply Subtype.ext
      have hc1 := (decide_eq_true_eq.mp u₁.2).2
      have hc2 := (decide_eq_true_eq.mp u₂.2).2
      rcases hp1 with rfl | rfl <;> rcases hp2 with heq | heq
      · exact heq
      · have h1 : maskCode u₁.1.1 = maskCode u₂.1.2 := congrArg (fun x => maskCode x.1) heq
        have h2 : maskCode u₁.1.2 = maskCode u₂.1.1 := congrArg (fun x => maskCode x.2) heq
        have ha : maskCode u₁.1.1 = maskCode u₂.1.1 := by omega
        have hb : maskCode u₁.1.2 = maskCode u₂.1.2 := by omega
        exact Prod.ext (maskCode_injective ha) (maskCode_injective hb)
      · have h1 : maskCode u₁.1.2 = maskCode u₂.1.1 := congrArg (fun x => maskCode x.1) heq
        have h2 : maskCode u₁.1.1 = maskCode u₂.1.2 := congrArg (fun x => maskCode x.2) heq
        have ha : maskCode u₁.1.1 = maskCode u₂.1.1 := by omega
        have hb : maskCode u₁.1.2 = maskCode u₂.1.2 := by omega
        exact Prod.ext (maskCode_injective ha) (maskCode_injective hb)
      · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)

/-- Upper bound: `HasRecurrence 6563 0` via Cayley-Hamilton on `M_sym_mat`! -/
theorem hasRecurrence_6563 : OMA.S_oeis_a259781.HasRecurrence 6563 0 := by
  let p : Polynomial ℚ := M_sym_mat.charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic M_sym_mat
  have hp_deg : p.natDegree = 6563 := by
    rw [Matrix.charpoly_natDegree_eq_dim, card_SymState]
  have hp_aeval : Polynomial.aeval M_sym_mat p = 0 := Matrix.aeval_self_charpoly M_sym_mat
  -- Write p = X^6563 + ∑_{j < 6563} C (p.coeff j) * X^j
  have hpow : M_sym_mat ^ 6563 = ∑ j : Fin 6563, (-p.coeff j.val) • M_sym_mat ^ j.val := by
    have hsum : p = Polynomial.X ^ 6563 + ∑ j : Fin 6563, Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val := by
      ext k
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finset_sum_coeff,
        Polynomial.coeff_C_mul]
      by_cases hk : k < 6563
      · rw [if_neg (Nat.ne_of_lt hk), zero_add, Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hne
          have : k ≠ j.val := fun h => hne (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases heq : k = 6563
        · subst heq
          have : p.coeff 6563 = 1 := by
            rw [← hp_deg]; exact hp_monic.leadingCoeff
          simp [this]
          refine Finset.sum_eq_zero fun j _ => ?_
          have : 6563 ≠ j.val := by omega
          simp [this]
        · have hgt : p.natDegree < k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, if_neg heq, zero_add]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have : k ≠ j.val := by omega
          simp [this]
    have ha := congrArg (Polynomial.aeval M_sym_mat) hsum
    rw [hp_aeval, map_add, map_pow, Polynomial.aeval_X, map_sum] at ha
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.smul_def, neg_smul] at ha ⊢
    rw [eq_comm, add_eq_zero_iff_eq_neg] at ha
    rw [ha, ← Finset.sum_neg_distrib]
    simp [Algebra.smul_def]
  refine ⟨fun j => -p.coeff j.val, fun n _ => ?_⟩
  have hmul : M_sym_mat ^ (n + 6563) = ∑ j : Fin 6563, (-p.coeff j.val) • M_sym_mat ^ (n + j.val) := by
    rw [pow_add, hpow, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, ← pow_add]
  have hentry := congrArg (fun M : Matrix SymState SymState ℚ => M initSym initSym) hmul
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  have hseq : ∀ m : ℕ, (OMA.S_oeis_a259781.sequence m : ℚ) = (M_sym_mat ^ m) initSym initSym := by
    intro m; rw [M_sym_pow_eq, sequence_eq_vecCanon]; rfl
  simp only [hseq]
  exact hentry

/-! ### Part 4: Algebraic Lower Bound from a `ZMod 3` Bézout + Annihilator Certificate -/

/-- Exact Bézout + rational generating function lower bound in `ZMod 3`:
    If `S_3(X) = ∑_{n ≥ 0} (seq n : ZMod 3) X^n` satisfies `Q * S_3 = P`
    and `A * P + B * Q = 1` in `(ZMod 3)[X]` with `Q.natDegree = D`,
    then every monic rational recurrence of order `d` valid from any `N` satisfies `D ≤ d`. -/
theorem recurrence_order_lower_bound
    (seq : ℕ → ℕ) (D : ℕ)
    (Q P A B : Polynomial (ZMod 3))
    (hQdeg : Q.natDegree = D)
    (hQS : (Q : PowerSeries (ZMod 3)) * PowerSeries.mk (fun n => (seq n : ZMod 3)) =
           (P : PowerSeries (ZMod 3)))
    (hBez : A * P + B * Q = 1)
    (order N : ℕ)
    (hrec : ∃ c : Fin order → ℚ, ∀ n : ℕ, N ≤ n →
      (seq (n + order) : ℚ) = ∑ j : Fin order, c j * (seq (n + j.val) : ℚ)) :
    D ≤ order := by
  rcases hrec with ⟨c, hc⟩
  -- 1. Build reciprocal polynomial R(X) = 1 - ∑_{j < order} C (c j) * X^(order - j) ∈ ℚ[X]
  let R : Polynomial ℚ := 1 - ∑ j : Fin order, Polynomial.C (c j) * Polynomial.X ^ (order - j.val)
  have hR_deg : R.natDegree ≤ order := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    refine max_le (by simp) ?_
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    calc (Polynomial.C (c j) * Polynomial.X ^ (order - j.val)).natDegree
        ≤ (Polynomial.C (c j)).natDegree + (Polynomial.X ^ (order - j.val)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (order - j.val) := by
          gcongr; simp; exact Polynomial.natDegree_X_pow_le _
      _ ≤ order := by omega
  have hR0 : R.coeff 0 = 1 := by
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff]
    have : ∑ j : Fin order, (Polynomial.C (c j) * Polynomial.X ^ (order - j.val)).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : 0 ≠ order - j.val := by omega
      simp [hj]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this ⊢
    linarith
  have hR_coeff : ∀ i : ℕ, R.coeff i =
      (if i = 0 then (1 : ℚ) else 0) -
      ∑ j : Fin order, if i = order - j.val then c j else 0 := by
    intro i
    simp [R, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  -- 2. Clear denominators of R by K := ∏ j, (c j).den > 0
  let K : ℕ := ∏ j : Fin order, (c j).den
  have hK_pos : 0 < K := Finset.prod_pos fun j _ => (c j).pos
  have hK_dvd : ∀ j : Fin order, ((c j).den : ℕ) ∣ K :=
    fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  let cInt : Fin order → ℤ := fun j => (c j).num * ((K / (c j).den : ℕ) : ℤ)
  have hcInt_cast : ∀ j : Fin order, (cInt j : ℚ) = (K : ℚ) * c j := by
    intro j
    have hd := hK_dvd j
    have hdiv : ((K / (c j).den : ℕ) : ℚ) * (c j).den = (K : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    have hden_ne : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).pos.ne'
    have hmul_c : (c j) * ((c j).den : ℚ) = ((c j).num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den (c j)]
      exact div_mul_cancel₀ _ hden_ne
    calc (cInt j : ℚ) = ((c j).num : ℚ) * ((K / (c j).den : ℕ) : ℚ) := by
          simp only [cInt, Int.cast_mul, Int.cast_natCast]
      _ = ((c j) * ((c j).den : ℚ)) * ((K / (c j).den : ℕ) : ℚ) := by rw [hmul_c]
      _ = (c j) * (((K / (c j).den : ℕ) : ℚ) * ((c j).den : ℚ)) := by ring
      _ = (c j) * (K : ℚ) := by rw [hdiv]
      _ = (K : ℚ) * c j := mul_comm _ _
  let W : Polynomial ℤ :=
    Polynomial.C (K : ℤ) - ∑ j : Fin order, Polynomial.C (cInt j) * Polynomial.X ^ (order - j.val)
  have hW_deg : W.natDegree ≤ order := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    refine max_le (by simp) ?_
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    calc (Polynomial.C (cInt j) * Polynomial.X ^ (order - j.val)).natDegree
        ≤ (Polynomial.C (cInt j)).natDegree + (Polynomial.X ^ (order - j.val)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + (order - j.val) := by gcongr; simp; exact Polynomial.natDegree_X_pow_le _
      _ ≤ order := by omega
  have hW0 : W.coeff 0 = (K : ℤ) := by
    simp only [W, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff]
    have : ∑ j : Fin order, (Polynomial.C (cInt j) * Polynomial.X ^ (order - j.val)).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : 0 ≠ order - j.val := by omega
      simp [hj]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this ⊢
    linarith
  -- 3. Show (W * S_Z).coeff n = 0 for all n ≥ N + order
  let S_Z : PowerSeries ℤ := PowerSeries.mk fun n => (seq n : ℤ)
  have hWS_zero : ∀ n : ℕ, N + order ≤ n → ((W : PowerSeries ℤ) * S_Z).coeff n = 0 := by
    intro n hn
    have hcoeff_q : (((W : PowerSeries ℤ) * S_Z).coeff n : ℚ) = 0 := by
      rw [PowerSeries.coeff_mul]
      simp only [Int.cast_sum, Int.cast_mul, Polynomial.coeff_coe, S_Z, PowerSeries.coeff_mk]
      have hsplit : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (W.coeff p.1 : ℚ) * ((seq p.2 : ℤ) : ℚ) =
          (if p.1 = 0 then (K : ℚ) * (seq n : ℚ) else 0) -
          ∑ j : Fin order, if p.1 = order - j.val then (K : ℚ) * c j * (seq (n - (order - j.val)) : ℚ) else 0 := by
        intro p hp
        have hp_sum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hWc : (W.coeff p.1 : ℚ) =
            (if p.1 = 0 then (K : ℚ) else 0) -
            ∑ j : Fin order, if p.1 = order - j.val then (K : ℚ) * c j else 0 := by
          simp [W, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hcInt_cast]
        rw [Int.cast_natCast, hWc, sub_mul, Finset.sum_mul]
        congr 1
        · split_ifs with h0
          · have hp2 : p.2 = n := by omega
            simp [hp2]
          · simp
        · refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h1
          · have hp2 : p.2 = n - (order - j.val) := by omega
            simp [hp2]
          · simp
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_comm]
      have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (if p.1 = 0 then (K : ℚ) * (seq n : ℚ) else 0) =
          (K : ℚ) * (seq n : ℚ) := by
        have hmem : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n := by
          simp [Finset.HasAntidiagonal.mem_antidiagonal]
        rw [Finset.sum_eq_single (0, n)]
        · simp
        · intro p hp hne
          split_ifs with h0
          · exfalso; apply hne
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            ext <;> omega
          · rfl
        · intro h; exact absurd hmem h
      have h2 : ∑ j : Fin order, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            (if p.1 = order - j.val then (K : ℚ) * c j * (seq (n - (order - j.val)) : ℚ) else 0) =
          (K : ℚ) * ∑ j : Fin order, c j * (seq (n - order + j.val) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hle : order - j.val ≤ n := by omega
        have hmem : (order - j.val, n - (order - j.val)) ∈ Finset.HasAntidiagonal.antidiagonal n := by
          simp [Finset.HasAntidiagonal.mem_antidiagonal]; omega
        rw [Finset.sum_eq_single (order - j.val, n - (order - j.val))]
        · have heq : n - (order - j.val) = n - order + j.val := by omega
          simp [heq]; ring
        · intro p hp hne
          split_ifs with h0
          · exfalso; apply hne
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            ext <;> omega
          · rfl
        · intro h; exact absurd hmem h
      rw [h1, h2, ← mul_sub]
      have hn' : n = (n - order) + order := by omega
      have hrec_n := hc (n - order) (by omega)
      rw [← hn'] at hrec_n
      simp [hrec_n]
    exact_mod_cast hcoeff_q
  -- 4. Divide W by its integer content g := gcd of all |coeff i|
  let g : ℕ := W.support.gcd fun i => (W.coeff i).natAbs
  have h0_mem : 0 ∈ W.support := by
    simp [Polynomial.mem_support_iff, hW0]; omega
  have hg_pos : 0 < g := by
    have hd : g ∣ (W.coeff 0).natAbs := Finset.gcd_dvd h0_mem
    rw [hW0, Int.natAbs_natCast] at hd
    exact Nat.pos_of_dvd_of_pos hd hK_pos
  have hg_dvd_coeff : ∀ i : ℕ, (g : ℤ) ∣ W.coeff i := by
    intro i
    by_cases hi : i ∈ W.support
    · exact Int.natCast_dvd.mpr (Finset.gcd_dvd hi)
    · have : W.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [this]
  -- W0 has coeffs W.coeff i / g
  let W0 : Polynomial ℤ := ∑ i ∈ W.support, Polynomial.C (W.coeff i / (g : ℤ)) * Polynomial.X ^ i
  have hW0_coeff : ∀ i : ℕ, W0.coeff i = W.coeff i / (g : ℤ) := by
    intro i
    simp only [W0, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i ∈ W.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [Ne.symm hbi]
      · intro h; exact absurd hi h
    · have hw0 : W.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [hw0, Int.zero_ediv]
      refine Finset.sum_eq_zero fun b hb => ?_
      have : i ≠ b := fun h => hi (h ▸ hb)
      simp [this]
  have hW_eq_gW0 : W = Polynomial.C (g : ℤ) * W0 := by
    ext i
    rw [Polynomial.coeff_C_mul, hW0_coeff]
    exact (Int.mul_ediv_cancel' (hg_dvd_coeff i)).symm
  have hW0_deg : W0.natDegree ≤ order := by
    by_cases hW0z : W0 = 0
    · simp [hW0z]
    · have h1 : W.natDegree = (Polynomial.C (g : ℤ) * W0).natDegree := congrArg Polynomial.natDegree hW_eq_gW0
      rw [Polynomial.natDegree_C_mul (by exact_mod_cast hg_pos.ne')] at h1
      omega
  have hW0S_zero : ∀ n : ℕ, N + order ≤ n → ((W0 : PowerSeries ℤ) * S_Z).coeff n = 0 := by
    intro n hn
    have hmul : (g : ℤ) * ((W0 : PowerSeries ℤ) * S_Z).coeff n = 0 := by
      have h := hWS_zero n hn
      rw [hW_eq_gW0] at h
      have hc : (((Polynomial.C (g : ℤ) * W0 : Polynomial ℤ) : PowerSeries ℤ) * S_Z).coeff n =
          (g : ℤ) * ((W0 : PowerSeries ℤ) * S_Z).coeff n := by
        rw [Polynomial.coe_mul, mul_assoc, Polynomial.coe_C, PowerSeries.coeff_C_mul]
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by exact_mod_cast hg_pos.ne')
  -- 5. Reduce W0 mod 3: since g = content(W), 3 cannot divide every coeff of W0!
  let wBar : Polynomial (ZMod 3) := W0.map (Int.castRingHom (ZMod 3))
  have hwBar_ne : wBar ≠ 0 := by
    intro hz
    have hd3 : ∀ i ∈ W.support, 3 ∣ (W.coeff i).natAbs / g := by
      intro i _
      have hci : wBar.coeff i = 0 := by simp [hz]
      simp only [wBar, Polynomial.coeff_map, Int.coe_castRingHom, hW0_coeff] at hci
      have hdvd : (3 : ℤ) ∣ W.coeff i / (g : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hci
      have habs : (W.coeff i / (g : ℤ)).natAbs = (W.coeff i).natAbs / g := by
        have hd_i : (g : ℤ) ∣ W.coeff i := hg_dvd_coeff i
        rcases hd_i with ⟨q, hq⟩
        rw [hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hg_pos.ne'),
          Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hg_pos]
      rw [← habs]
      exact Int.natCast_dvd_natCast.mp (by rwa [Int.dvd_natAbs])
    have h3g_dvd : ∀ i ∈ W.support, 3 * g ∣ (W.coeff i).natAbs := by
      intro i hi
      have h1 : g ∣ (W.coeff i).natAbs := Finset.gcd_dvd hi
      have h2 := hd3 i hi
      rcases h2 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc (W.coeff i).natAbs = g * ((W.coeff i).natAbs / g) := (Nat.mul_div_cancel' h1).symm
        _ = g * (3 * q) := by rw [hq]
        _ = 3 * g * q := by ring
    have h3g_le : 3 * g ∣ g := Finset.dvd_gcd h3g_dvd
    have : 3 * g ≤ g := Nat.le_of_dvd hg_pos h3g_le
    omega
  have hwBar_deg : wBar.natDegree ≤ order :=
    Polynomial.natDegree_map_le.trans hW0_deg
  -- 6. Show wBar * S_3 = vBar for a polynomial vBar ∈ (ZMod 3)[X]
  let S_3 : PowerSeries (ZMod 3) := PowerSeries.mk fun n => (seq n : ZMod 3)
  have hmap_S : PowerSeries.map (Int.castRingHom (ZMod 3)) S_Z = S_3 := by
    ext n; simp [S_Z, S_3, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  have hmap_W0 : PowerSeries.map (Int.castRingHom (ZMod 3)) (W0 : PowerSeries ℤ) =
      (wBar : PowerSeries (ZMod 3)) := by
    ext n; simp [wBar, PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_map]
  have hwS_zero : ∀ n : ℕ, N + order ≤ n → ((wBar : PowerSeries (ZMod 3)) * S_3).coeff n = 0 := by
    intro n hn
    have h := congrArg (Int.castRingHom (ZMod 3)) (hW0S_zero n hn)
    rw [← PowerSeries.coeff_map, map_mul, hmap_W0, hmap_S, map_zero] at h
    exact h
  let vBar : Polynomial (ZMod 3) :=
    ∑ n ∈ Finset.range (N + order),
      Polynomial.C (((wBar : PowerSeries (ZMod 3)) * S_3).coeff n) * Polynomial.X ^ n
  have hvBar_eq : (wBar : PowerSeries (ZMod 3)) * S_3 = (vBar : PowerSeries (ZMod 3)) := by
    ext n
    by_cases hn : n < N + order
    · simp only [vBar, Polynomial.coeff_coe, Polynomial.finset_sum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [Ne.symm hbn]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · push_neg at hn
      rw [hwS_zero n hn]
      symm
      simp only [vBar, Polynomial.coeff_coe, Polynomial.finset_sum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb' := Finset.mem_range.mp hb
      have : n ≠ b := by omega
      simp [this]
  -- 7. Deduce wBar * P = Q * vBar, then Q ∣ wBar via Bézout A * P + B * Q = 1!
  have hwP_eq_Qv_ps : ((wBar * P : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)) =
      ((Q * vBar : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)) := by
    calc ((wBar * P : Polynomial (ZMod 3)) : PowerSeries (ZMod 3))
        = (wBar : PowerSeries (ZMod 3)) * (P : PowerSeries (ZMod 3)) := by rw [Polynomial.coe_mul]
      _ = (wBar : PowerSeries (ZMod 3)) * ((Q : PowerSeries (ZMod 3)) * S_3) := by rw [hQS]
      _ = (Q : PowerSeries (ZMod 3)) * ((wBar : PowerSeries (ZMod 3)) * S_3) := by ring
      _ = (Q : PowerSeries (ZMod 3)) * (vBar : PowerSeries (ZMod 3)) := by rw [hvBar_eq]
      _ = ((Q * vBar : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)) := by rw [Polynomial.coe_mul]
  have hwP_eq_Qv : wBar * P = Q * vBar := by
    ext n
    have := congrArg (PowerSeries.coeff (R := ZMod 3) n) hwP_eq_Qv_ps
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe] at this
    exact this
  have hQ_dvd : Q ∣ wBar := by
    refine ⟨A * vBar + B * wBar, ?_⟩
    calc wBar = wBar * 1 := by ring
      _ = wBar * (A * P + B * Q) := by rw [hBez]
      _ = A * (wBar * P) + B * Q * wBar := by ring
      _ = A * (Q * vBar) + B * Q * wBar := by rw [hwP_eq_Qv]
      _ = Q * (A * vBar + B * wBar) := by ring
  have hD_le : Q.natDegree ≤ wBar.natDegree := Polynomial.natDegree_le_of_dvd hQ_dvd hwBar_ne
  omega

end OMA.A259781


namespace OMA.A259781.Chunks

def qRevPacked : Nat := 0x644554046024286a0a892a5a25119014a415890aa15228150a8168a2aa8a29464868a4a69608540994428a9a8a45250202861922901104105a492986a82124012099086a6466a009a811056a00452808614a58456808188122650168190a9991491a10950255849a50244a4811215009294288904509569044a96a5aa019218196429a98426a85580059a04615524099208144a6a4a62684849112161901049225a2a9a55a1288a50928aa882564189482649262990a9225415168510656224228551656286a9428414556896262908645409540892a545a466102011258890056a81982282225a56a49592916669962809a108092289091925561a965881a212a441846116a5aa60085502594a18294951a0486a820a24259a45a8448a18a1284486041461896aa464a4626a0561548066590408016a9124516a8858065a9862842a8215528a11541a16a60a9811642a256006410aa888a14822959500422a00052946600a016981a51aa56a0258204409645858888189829a480115581809800a25600696810604521aa464899956942068a548416528414888096a4205a0808a9262a551016229a95646a9951554256a26485225a2854854506409a1188156991145a141059509859149905526806619551296a8140184a2464159aa8a68a41265a910411a60a1559425461a60a52a942601a492a0429645250a0a489229549a428222685822998554a26a2916010aa081a4055a0a694829828a06a10a61a5124a860122a2a8511a969a6511164a556552058806668258aa2652410a05aa101626082886525190051642054264a0696416140124008889192a5150a9482158964189119500542585458414188a0960559422518a86a0612942a4a44a665922a5201260819426a516522aa25262522826400125689a6842a16120220525004505a200104611a4064916826a65aa1a445821529159554112a968a9a686a858a0694951182255682498a2240951a26959968480455a0144500010040154855859996a44094824a210089026510245419519a2221129216a9aa95a49644420106a22205584a86510951694082618a4a42064850089514122a21a0822620a20a582a64402115a594a61005645aa9298a980855028188912a46a6410606550861258a49a9228642aa8216869982610146506a2a825269984285669681901842aa88610418885980246946a194585a699618a528415668a0aa5159220061646842929269290511988015a9a20591168084860105251856625824a8161961985986188900954a6556889221108555111921852a2518a0625546045198150994a1648a94044aaaa19695901051012a6640a069a194a506910986506aa65a48825505661451404a0566699822009509258418299a99940a9845a912aa9418601999609a161548a1952a8141aa0418084061a965659960659a05661aa9196601905410496a81016845840aa529042284048050186562464260185156668491211a9958060a42851a2442156295a28051414a816286500429228594a61a09202a9660849888a08880059225158026108152a1419999915489024411908a1a995452a566090a94a91aa16908aa9610a1a928219609985500996115480a956909668209505984a1a282459660850581588a119628a5a665a06952652989a42084821061648858921681a8524a90619808511969a866a4112546500aa24809565542a4115856604408591a2a28456a54640a9644905a18a5829a490400412812806508a61568661126615851484008888211201145a8465a41a1989596846656452002a9215505100a80404258852856141a056486a192584496295a448969a498986006551696806405660481a6a54200849902918119201a50aa52a416840498249a96a88925a48449266491618022805a40aa169258860a922616411941a864591255a9894242960659a59840405412a4046904a46a956091a026645519941a28548540656166a146822549a8a440862112415556a592661651904911a98514061860624445a1884485916aa056a52884488218465212459554064994aa60a60662509a856a826098114aa086a519165411a44a11491aa24862926598a91644284554084a44060201901120a9496a56a86900648858960415a061251481a611a99216606a640aa9188896a5aa62025262a20aaa5a0521900450546581182a12a815a86111a40a0590840a4812a8498a91214052996284a685a1019a468252255a452695828a221615a421409496
def sPackedExp : Nat := 0x215250aaa2688899251a50804902514a888a59a22406562a965054541060962155159189090088a69821222258a8aa1181201964000062821454a8190269222448661a620a9944aa48296581a229551854584914541462a4062861045a468aaa9196a822906545a49202405469968a0940028a9a92685142914662995a29859111204569a29aa849169506888169a498a108440aa90a44994aaa9a4249a41926951811669a6a40a18895a60612a8459a0a048628a6241506844055a128a02154565a662a1520069225a4082662242502806a6150005510205951886694658295655aa585948641a261046501290552812268969599a96aa10186561192a924068a411a6545250206222245422a89102196581a965040085a68022659105045644926118848482016698558048659a09a06196609826040852008584285981994955006221a4a45a80a6461250a5661524198998896616498188444a2811805400044a24899858222044948186a5419a81500854a56162aa52989612a116025049aaa488a6998aa012096104649a0505548a556801128954426669108a4524946aaa648596a084119211642455906a8169955a58464019012429a2495524a84a49151a6a26946664908a20025942aa1a50a0a4595854a1098a2696aa8691261261506552099816182a98a65246199549955150506a60aa512a10015825a952200590544490560a1698246400116696aa4255156a808a491006a50990110a025019559095605594491a854a1904219895540854811aa6aaa808aa400069a1148622a694401068966412a4a64181156a2561295654214496626000040084a5a5a5452066a25599552522405a48a8590984aa28a86a49220900a1880652855115665a0280090154629a6121651a06659a064494441942519451409465296a5a69a105624880aa49955a2125a02154926501a4a8445100206191856a98952455a446129a889aa6a926009290619096498460510548916865544645800488229128251165551628040a0004520a8949964885a8100145196426259225a128428621565a4885825a1451a65604245608a6810121a95850845180a6640a482180a024844629602191801a060268a2a95a2821902665598a02a09056819060905126844119824224490a981200295a9a501459528001910191889680854aa5045696254846262a52012918680a9140a2a4504026a104211a65905262492681105514a92800608200892958119848a115925a121a9955409610540024aa2854615a2889a5449859920912a2a29500455252126559a6a6915892061481a12925644a912889844a6141aa22a550140099980622915a1a09a58451250a5925529519228265996556a09a58292a255489895699950416826a4a60940a5860240a068886a149aa2881628855420264a92a922821524590a98114560928414809941a240658650190a1465222869845655946a115244a08a1018086904861515652212619aa4a50a8a2569a400a4950a5259aa44599059261944441a0a2095195120099980aa1a1a0a44a490192082182816541a8512a2616188525904621486a2926481a144a455150650a158aaa4440459019a0a0056a02456841445646422a190695505240a6a42aa28226849222211a6528809580642a6851548842a40469040252906804a29509429998440940019855262649452a52184a1268198219421404561545504a9265814a1954204280aa8a1294a419118459a25a8a88892820216458a5a28265946a8010a91569520602621419451a2908626508aa28195a112044800a21826148115262405448522905a1a9244a9aaa9a84046aa252a50404402889459a92890415aa5a9069465918292015102200aa689a2084a1058904806a6000801184611121a81264054095996865a960a8929994a195169254126054429009640a4296548a5499a519a859a585401994a05a50126000088658514a92914a8261a024660602251498204446402880a12291aa864a5151828010665401069819a54981926515a484a258a6580a2122a900289a95608961205962512298925944588a6012268a1210888980a869011904681668024458286586108625866952292608a54554856a58911a459a09a602252992225420296055a09a46a05614192a40482081992a090226aa00aa89668812689a49589440542564608a1585685a1661508854259018a086a4a0898190851a6a622166806a68216a0a1a88a061a6a248980112690149aaa80a5191891

def mkRep (w pat : Nat) : Nat → Nat
  | 0 => pat
  | k + 1 => let a := mkRep w pat k; a ||| (a <<< (w <<< k))

def mkMU (i : Nat) : Nat :=
  let blk := 256 <<< i
  mkRep (blk <<< 1) (((1 <<< blk) - 1) <<< blk) (7 - i)

def mkMV (j : Nat) : Nat :=
  let blk := 1 <<< j
  mkRep (blk <<< 1) (((1 <<< blk) - 1) <<< blk) (15 - j)

def all1 : Nat := (1 <<< 65536) - 1

def u0 := mkMU 0
def u1 := mkMU 1
def u2 := mkMU 2
def u3 := mkMU 3
def u4 := mkMU 4
def u5 := mkMU 5
def u6 := mkMU 6
def u7 := mkMU 7
def v0 := mkMV 0
def v1 := mkMV 1
def v2 := mkMV 2
def v3 := mkMV 3
def v4 := mkMV 4
def v5 := mkMV 5
def v6 := mkMV 6
def v7 := mkMV 7

def addM3 (a0 a1 b0 b1 : Nat) : Nat × Nat :=
  let z0 := a0 &&& b0
  let z1 := a1 &&& b1
  let p := (a0 &&& b1) ||| (a1 &&& b0)
  ((a0 ||| b0 ||| z1) ^^^ (z0 ||| p), (a1 ||| b1 ||| z0) ^^^ (z1 ||| p))

def add8M3 (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1 : Nat) : Nat × Nat :=
  let (s0, s1) := addM3 a0 a1 b0 b1
  let (t0, t1) := addM3 c0 c1 d0 d1
  let (u0, u1) := addM3 e0 e1 f0 f1
  let (v0, v1) := addM3 g0 g1 h0 h1
  let (p0, p1) := addM3 s0 s1 t0 t1
  let (q0, q1) := addM3 u0 u1 v0 v1
  addM3 p0 p1 q0 q1

def nu0 := all1 ^^^ u0
def nv0 := all1 ^^^ v0
def m01_0 := nu0 &&& v0
def m10_0 := u0 &&& nv0
def mk_0 := all1 ^^^ (m01_0 ||| m10_0)

def step0 (x0 x1 : Nat) : Nat × Nat :=
  let p0 := x0 &&& nu0
  let p1 := x1 &&& nu0
  let (r0, r1) := add8M3 ((x0 &&& u0) >>> 256) ((x1 &&& u0) >>> 256) ((p0 &&& u1) >>> 512) ((p1 &&& u1) >>> 512) ((p0 &&& u2) >>> 1024) ((p1 &&& u2) >>> 1024) ((p0 &&& u3) >>> 2048) ((p1 &&& u3) >>> 2048) ((p0 &&& u4) >>> 4096) ((p1 &&& u4) >>> 4096) ((p0 &&& u5) >>> 8192) ((p1 &&& u5) >>> 8192) ((p0 &&& u6) >>> 16384) ((p1 &&& u6) >>> 16384) ((p0 &&& u7) >>> 32768) ((p1 &&& u7) >>> 32768)
  let z0 := r0 ||| (p0 <<< 256)
  let z1 := r1 ||| (p1 <<< 256)
  let q0 := z0 &&& nv0
  let q1 := z1 &&& nv0
  let (t0, t1) := add8M3 ((z0 &&& v0) >>> 1) ((z1 &&& v0) >>> 1) ((q0 &&& v1) >>> 2) ((q1 &&& v1) >>> 2) ((q0 &&& v2) >>> 4) ((q1 &&& v2) >>> 4) ((q0 &&& v3) >>> 8) ((q1 &&& v3) >>> 8) ((q0 &&& v4) >>> 16) ((q1 &&& v4) >>> 16) ((q0 &&& v5) >>> 32) ((q1 &&& v5) >>> 32) ((q0 &&& v6) >>> 64) ((q1 &&& v6) >>> 64) ((q0 &&& v7) >>> 128) ((q1 &&& v7) >>> 128)
  let w0 := t0 ||| (q0 <<< 1)
  let w1 := t1 ||| (q1 <<< 1)
  ((w0 &&& mk_0) ||| ((w0 &&& m01_0) <<< 255) ||| ((w0 &&& m10_0) >>> 255),
   (w1 &&& mk_0) ||| ((w1 &&& m01_0) <<< 255) ||| ((w1 &&& m10_0) >>> 255))

def nu1 := all1 ^^^ u1
def nv1 := all1 ^^^ v1
def m01_1 := nu1 &&& v1
def m10_1 := u1 &&& nv1
def mk_1 := all1 ^^^ (m01_1 ||| m10_1)

def step1 (x0 x1 : Nat) : Nat × Nat :=
  let p0 := x0 &&& nu1
  let p1 := x1 &&& nu1
  let (r0, r1) := add8M3 ((x0 &&& u1) >>> 512) ((x1 &&& u1) >>> 512) ((p0 &&& u0) >>> 256) ((p1 &&& u0) >>> 256) ((p0 &&& u2) >>> 1024) ((p1 &&& u2) >>> 1024) ((p0 &&& u3) >>> 2048) ((p1 &&& u3) >>> 2048) ((p0 &&& u4) >>> 4096) ((p1 &&& u4) >>> 4096) ((p0 &&& u5) >>> 8192) ((p1 &&& u5) >>> 8192) ((p0 &&& u6) >>> 16384) ((p1 &&& u6) >>> 16384) ((p0 &&& u7) >>> 32768) ((p1 &&& u7) >>> 32768)
  let z0 := r0 ||| (p0 <<< 512)
  let z1 := r1 ||| (p1 <<< 512)
  let q0 := z0 &&& nv1
  let q1 := z1 &&& nv1
  let (t0, t1) := add8M3 ((z0 &&& v1) >>> 2) ((z1 &&& v1) >>> 2) ((q0 &&& v0) >>> 1) ((q1 &&& v0) >>> 1) ((q0 &&& v2) >>> 4) ((q1 &&& v2) >>> 4) ((q0 &&& v3) >>> 8) ((q1 &&& v3) >>> 8) ((q0 &&& v4) >>> 16) ((q1 &&& v4) >>> 16) ((q0 &&& v5) >>> 32) ((q1 &&& v5) >>> 32) ((q0 &&& v6) >>> 64) ((q1 &&& v6) >>> 64) ((q0 &&& v7) >>> 128) ((q1 &&& v7) >>> 128)
  let w0 := t0 ||| (q0 <<< 2)
  let w1 := t1 ||| (q1 <<< 2)
  ((w0 &&& mk_1) ||| ((w0 &&& m01_1) <<< 510) ||| ((w0 &&& m10_1) >>> 510),
   (w1 &&& mk_1) ||| ((w1 &&& m01_1) <<< 510) ||| ((w1 &&& m10_1) >>> 510))

def nu2 := all1 ^^^ u2
def nv2 := all1 ^^^ v2
def m01_2 := nu2 &&& v2
def m10_2 := u2 &&& nv2
def mk_2 := all1 ^^^ (m01_2 ||| m10_2)

def step2 (x0 x1 : Nat) : Nat × Nat :=
  let p0 := x0 &&& nu2
  let p1 := x1 &&& nu2
  let (r0, r1) := add8M3 ((x0 &&& u2) >>> 1024) ((x1 &&& u2) >>> 1024) ((p0 &&& u0) >>> 256) ((p1 &&& u0) >>> 256) ((p0 &&& u1) >>> 512) ((p1 &&& u1) >>> 512) ((p0 &&& u3) >>> 2048) ((p1 &&& u3) >>> 2048) ((p0 &&& u4) >>> 4096) ((p1 &&& u4) >>> 4096) ((p0 &&& u5) >>> 8192) ((p1 &&& u5) >>> 8192) ((p0 &&& u6) >>> 16384) ((p1 &&& u6) >>> 16384) ((p0 &&& u7) >>> 32768) ((p1 &&& u7) >>> 32768)
  let z0 := r0 ||| (p0 <<< 1024)
  let z1 := r1 ||| (p1 <<< 1024)
  let q0 := z0 &&& nv2
  let q1 := z1 &&& nv2
  let (t0, t1) := add8M3 ((z0 &&& v2) >>> 4) ((z1 &&& v2) >>> 4) ((q0 &&& v0) >>> 1) ((q1 &&& v0) >>> 1) ((q0 &&& v1) >>> 2) ((q1 &&& v1) >>> 2) ((q0 &&& v3) >>> 8) ((q1 &&& v3) >>> 8) ((q0 &&& v4) >>> 16) ((q1 &&& v4) >>> 16) ((q0 &&& v5) >>> 32) ((q1 &&& v5) >>> 32) ((q0 &&& v6) >>> 64) ((q1 &&& v6) >>> 64) ((q0 &&& v7) >>> 128) ((q1 &&& v7) >>> 128)
  let w0 := t0 ||| (q0 <<< 4)
  let w1 := t1 ||| (q1 <<< 4)
  ((w0 &&& mk_2) ||| ((w0 &&& m01_2) <<< 1020) ||| ((w0 &&& m10_2) >>> 1020),
   (w1 &&& mk_2) ||| ((w1 &&& m01_2) <<< 1020) ||| ((w1 &&& m10_2) >>> 1020))

def nu3 := all1 ^^^ u3
def nv3 := all1 ^^^ v3
def m01_3 := nu3 &&& v3
def m10_3 := u3 &&& nv3
def mk_3 := all1 ^^^ (m01_3 ||| m10_3)

def step3 (x0 x1 : Nat) : Nat × Nat :=
  let p0 := x0 &&& nu3
  let p1 := x1 &&& nu3
  let (r0, r1) := add8M3 ((x0 &&& u3) >>> 2048) ((x1 &&& u3) >>> 2048) ((p0 &&& u0) >>> 256) ((p1 &&& u0) >>> 256) ((p0 &&& u1) >>> 512) ((p1 &&& u1) >>> 512) ((p0 &&& u2) >>> 1024) ((p1 &&& u2) >>> 1024) ((p0 &&& u4) >>> 4096) ((p1 &&& u4) >>> 4096) ((p0 &&& u5) >>> 8192) ((p1 &&& u5) >>> 8192) ((p0 &&& u6) >>> 16384) ((p1 &&& u6) >>> 16384) ((p0 &&& u7) >>> 32768) ((p1 &&& u7) >>> 32768)
  let z0 := r0 ||| (p0 <<< 2048)
  let z1 := r1 ||| (p1 <<< 2048)
  let q0 := z0 &&& nv3
  let q1 := z1 &&& nv3
  let (t0, t1) := add8M3 ((z0 &&& v3) >>> 8) ((z1 &&& v3) >>> 8) ((q0 &&& v0) >>> 1) ((q1 &&& v0) >>> 1) ((q0 &&& v1) >>> 2) ((q1 &&& v1) >>> 2) ((q0 &&& v2) >>> 4) ((q1 &&& v2) >>> 4) ((q0 &&& v4) >>> 16) ((q1 &&& v4) >>> 16) ((q0 &&& v5) >>> 32) ((q1 &&& v5) >>> 32) ((q0 &&& v6) >>> 64) ((q1 &&& v6) >>> 64) ((q0 &&& v7) >>> 128) ((q1 &&& v7) >>> 128)
  let w0 := t0 ||| (q0 <<< 8)
  let w1 := t1 ||| (q1 <<< 8)
  ((w0 &&& mk_3) ||| ((w0 &&& m01_3) <<< 2040) ||| ((w0 &&& m10_3) >>> 2040),
   (w1 &&& mk_3) ||| ((w1 &&& m01_3) <<< 2040) ||| ((w1 &&& m10_3) >>> 2040))

def nu4 := all1 ^^^ u4
def nv4 := all1 ^^^ v4
def m01_4 := nu4 &&& v4
def m10_4 := u4 &&& nv4
def mk_4 := all1 ^^^ (m01_4 ||| m10_4)

def step4 (x0 x1 : Nat) : Nat × Nat :=
  let p0 := x0 &&& nu4
  let p1 := x1 &&& nu4
  let (r0, r1) := add8M3 ((x0 &&& u4) >>> 4096) ((x1 &&& u4) >>> 4096) ((p0 &&& u0) >>> 256) ((p1 &&& u0) >>> 256) ((p0 &&& u1) >>> 512) ((p1 &&& u1) >>> 512) ((p0 &&& u2) >>> 1024) ((p1 &&& u2) >>> 1024) ((p0 &&& u3) >>> 2048) ((p1 &&& u3) >>> 2048) ((p0 &&& u5) >>> 8192) ((p1 &&& u5) >>> 8192) ((p0 &&& u6) >>> 16384) ((p1 &&& u6) >>> 16384) ((p0 &&& u7) >>> 32768) ((p1 &&& u7) >>> 32768)
  let z0 := r0 ||| (p0 <<< 4096)
  let z1 := r1 ||| (p1 <<< 4096)
  let q0 := z0 &&& nv4
  let q1 := z1 &&& nv4
  let (t0, t1) := add8M3 ((z0 &&& v4) >>> 16) ((z1 &&& v4) >>> 16) ((q0 &&& v0) >>> 1) ((q1 &&& v0) >>> 1) ((q0 &&& v1) >>> 2) ((q1 &&& v1) >>> 2) ((q0 &&& v2) >>> 4) ((q1 &&& v2) >>> 4) ((q0 &&& v3) >>> 8) ((q1 &&& v3) >>> 8) ((q0 &&& v5) >>> 32) ((q1 &&& v5) >>> 32) ((q0 &&& v6) >>> 64) ((q1 &&& v6) >>> 64) ((q0 &&& v7) >>> 128) ((q1 &&& v7) >>> 128)
  let w0 := t0 ||| (q0 <<< 16)
  let w1 := t1 ||| (q1 <<< 16)
  ((w0 &&& mk_4) ||| ((w0 &&& m01_4) <<< 4080) ||| ((w0 &&& m10_4) >>> 4080),
   (w1 &&& mk_4) ||| ((w1 &&& m01_4) <<< 4080) ||| ((w1 &&& m10_4) >>> 4080))

def nu5 := all1 ^^^ u5
def nv5 := all1 ^^^ v5
def m01_5 := nu5 &&& v5
def m10_5 := u5 &&& nv5
def mk_5 := all1 ^^^ (m01_5 ||| m10_5)

def step5 (x0 x1 : Nat) : Nat × Nat :=
  let p0 := x0 &&& nu5
  let p1 := x1 &&& nu5
  let (r0, r1) := add8M3 ((x0 &&& u5) >>> 8192) ((x1 &&& u5) >>> 8192) ((p0 &&& u0) >>> 256) ((p1 &&& u0) >>> 256) ((p0 &&& u1) >>> 512) ((p1 &&& u1) >>> 512) ((p0 &&& u2) >>> 1024) ((p1 &&& u2) >>> 1024) ((p0 &&& u3) >>> 2048) ((p1 &&& u3) >>> 2048) ((p0 &&& u4) >>> 4096) ((p1 &&& u4) >>> 4096) ((p0 &&& u6) >>> 16384) ((p1 &&& u6) >>> 16384) ((p0 &&& u7) >>> 32768) ((p1 &&& u7) >>> 32768)
  let z0 := r0 ||| (p0 <<< 8192)
  let z1 := r1 ||| (p1 <<< 8192)
  let q0 := z0 &&& nv5
  let q1 := z1 &&& nv5
  let (t0, t1) := add8M3 ((z0 &&& v5) >>> 32) ((z1 &&& v5) >>> 32) ((q0 &&& v0) >>> 1) ((q1 &&& v0) >>> 1) ((q0 &&& v1) >>> 2) ((q1 &&& v1) >>> 2) ((q0 &&& v2) >>> 4) ((q1 &&& v2) >>> 4) ((q0 &&& v3) >>> 8) ((q1 &&& v3) >>> 8) ((q0 &&& v4) >>> 16) ((q1 &&& v4) >>> 16) ((q0 &&& v6) >>> 64) ((q1 &&& v6) >>> 64) ((q0 &&& v7) >>> 128) ((q1 &&& v7) >>> 128)
  let w0 := t0 ||| (q0 <<< 32)
  let w1 := t1 ||| (q1 <<< 32)
  ((w0 &&& mk_5) ||| ((w0 &&& m01_5) <<< 8160) ||| ((w0 &&& m10_5) >>> 8160),
   (w1 &&& mk_5) ||| ((w1 &&& m01_5) <<< 8160) ||| ((w1 &&& m10_5) >>> 8160))

def nu6 := all1 ^^^ u6
def nv6 := all1 ^^^ v6
def m01_6 := nu6 &&& v6
def m10_6 := u6 &&& nv6
def mk_6 := all1 ^^^ (m01_6 ||| m10_6)

def step6 (x0 x1 : Nat) : Nat × Nat :=
  let p0 := x0 &&& nu6
  let p1 := x1 &&& nu6
  let (r0, r1) := add8M3 ((x0 &&& u6) >>> 16384) ((x1 &&& u6) >>> 16384) ((p0 &&& u0) >>> 256) ((p1 &&& u0) >>> 256) ((p0 &&& u1) >>> 512) ((p1 &&& u1) >>> 512) ((p0 &&& u2) >>> 1024) ((p1 &&& u2) >>> 1024) ((p0 &&& u3) >>> 2048) ((p1 &&& u3) >>> 2048) ((p0 &&& u4) >>> 4096) ((p1 &&& u4) >>> 4096) ((p0 &&& u5) >>> 8192) ((p1 &&& u5) >>> 8192) ((p0 &&& u7) >>> 32768) ((p1 &&& u7) >>> 32768)
  let z0 := r0 ||| (p0 <<< 16384)
  let z1 := r1 ||| (p1 <<< 16384)
  let q0 := z0 &&& nv6
  let q1 := z1 &&& nv6
  let (t0, t1) := add8M3 ((z0 &&& v6) >>> 64) ((z1 &&& v6) >>> 64) ((q0 &&& v0) >>> 1) ((q1 &&& v0) >>> 1) ((q0 &&& v1) >>> 2) ((q1 &&& v1) >>> 2) ((q0 &&& v2) >>> 4) ((q1 &&& v2) >>> 4) ((q0 &&& v3) >>> 8) ((q1 &&& v3) >>> 8) ((q0 &&& v4) >>> 16) ((q1 &&& v4) >>> 16) ((q0 &&& v5) >>> 32) ((q1 &&& v5) >>> 32) ((q0 &&& v7) >>> 128) ((q1 &&& v7) >>> 128)
  let w0 := t0 ||| (q0 <<< 64)
  let w1 := t1 ||| (q1 <<< 64)
  ((w0 &&& mk_6) ||| ((w0 &&& m01_6) <<< 16320) ||| ((w0 &&& m10_6) >>> 16320),
   (w1 &&& mk_6) ||| ((w1 &&& m01_6) <<< 16320) ||| ((w1 &&& m10_6) >>> 16320))

def nu7 := all1 ^^^ u7
def nv7 := all1 ^^^ v7
def m01_7 := nu7 &&& v7
def m10_7 := u7 &&& nv7
def mk_7 := all1 ^^^ (m01_7 ||| m10_7)

def step7 (x0 x1 : Nat) : Nat × Nat :=
  let p0 := x0 &&& nu7
  let p1 := x1 &&& nu7
  let (r0, r1) := add8M3 ((x0 &&& u7) >>> 32768) ((x1 &&& u7) >>> 32768) ((p0 &&& u0) >>> 256) ((p1 &&& u0) >>> 256) ((p0 &&& u1) >>> 512) ((p1 &&& u1) >>> 512) ((p0 &&& u2) >>> 1024) ((p1 &&& u2) >>> 1024) ((p0 &&& u3) >>> 2048) ((p1 &&& u3) >>> 2048) ((p0 &&& u4) >>> 4096) ((p1 &&& u4) >>> 4096) ((p0 &&& u5) >>> 8192) ((p1 &&& u5) >>> 8192) ((p0 &&& u6) >>> 16384) ((p1 &&& u6) >>> 16384)
  let z0 := r0 ||| (p0 <<< 32768)
  let z1 := r1 ||| (p1 <<< 32768)
  let q0 := z0 &&& nv7
  let q1 := z1 &&& nv7
  let (t0, t1) := add8M3 ((z0 &&& v7) >>> 128) ((z1 &&& v7) >>> 128) ((q0 &&& v0) >>> 1) ((q1 &&& v0) >>> 1) ((q0 &&& v1) >>> 2) ((q1 &&& v1) >>> 2) ((q0 &&& v2) >>> 4) ((q1 &&& v2) >>> 4) ((q0 &&& v3) >>> 8) ((q1 &&& v3) >>> 8) ((q0 &&& v4) >>> 16) ((q1 &&& v4) >>> 16) ((q0 &&& v5) >>> 32) ((q1 &&& v5) >>> 32) ((q0 &&& v6) >>> 64) ((q1 &&& v6) >>> 64)
  let w0 := t0 ||| (q0 <<< 128)
  let w1 := t1 ||| (q1 <<< 128)
  ((w0 &&& mk_7) ||| ((w0 &&& m01_7) <<< 32640) ||| ((w0 &&& m10_7) >>> 32640),
   (w1 &&& mk_7) ||| ((w1 &&& m01_7) <<< 32640) ||| ((w1 &&& m10_7) >>> 32640))

def getU (i : Nat) : Nat :=
  match i with
  | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 | 5 => u5 | 6 => u6 | _ => u7

def getV (i : Nat) : Nat :=
  match i with
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7

def swapU (a b x : Nat) : Nat :=
  let ma := getU a; let mb := getU b
  let diff := (256 <<< b) - (256 <<< a)
  let m01 := (all1 ^^^ ma) &&& mb
  let m10 := ma &&& (all1 ^^^ mb)
  (x &&& (all1 ^^^ (m01 ||| m10))) ||| ((x &&& m01) >>> diff) ||| ((x &&& m10) <<< diff)

def swapV (a b x : Nat) : Nat :=
  let ma := getV a; let mb := getV b
  let diff := (1 <<< b) - (1 <<< a)
  let m01 := (all1 ^^^ ma) &&& mb
  let m10 := ma &&& (all1 ^^^ mb)
  (x &&& (all1 ^^^ (m01 ||| m10))) ||| ((x &&& m01) >>> diff) ||| ((x &&& m10) <<< diff)

def rotR1 (x : Nat) : Nat :=
  let x := swapU 6 7 (swapU 5 6 (swapU 4 5 (swapU 3 4 (swapU 2 3 (swapU 1 2 (swapU 0 1 x))))))
  swapV 6 7 (swapV 5 6 (swapV 4 5 (swapV 3 4 (swapV 2 3 (swapV 1 2 (swapV 0 1 x))))))

def rotRN : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => rotRN k (rotR1 x)

def rowOffNat : Nat := 0x19a219a1199f199e199b1999199619951991198d198819861980197d197919781973196c1964195f1956195019491947193d1935192c1929191f191b19161915190f190418f818ed18e018d418c718c118b318a51896188f187f1877186e186c185d184c183a1830181d18121806180317ef17e217d417d017c117bc17b617b517ae179e178d17781766175017391729171616fe16e516d416ba16a81695168e167a165f1643162f161215fd15e715df15c115aa1592158915701566155b155915441525150514eb14ca14af1493148714651448142a141d13fe13f013e113de13bb139b137a136a134813371325132112fe12eb12d712d212bd12b712b012af12a71291127a1256123e121911f311cf11b6118f11671142111910f310cc10b6109c10721047101f0ff30fca0fa00f890f5c0f310f050eed0ec00ea70e8d0e850e6a0e3c0e0d0ddf0daf0d800d500d350d040cd30ca10c850c520c350c170c0e0bdc0ba80b730b540b1e0afe0add0ad30a9c0a7a0a570a4c0a280a1c0a0f0a0d09f109be098a0952091d08e408aa0885084f081407d807b20775074e0726071806e106a30664063b05fb05d105a605970556052a04fd04ed04bf04ae049c04990461041f03dc03ad03690339030802f502b0027e024b0237020301ee01d801d4018e01590123010c00d500bd00a4009f0067004d0032002c0010000900010000

def vList : Nat → List Nat
  | 0 => [0]
  | 1 => [1, 2, 4, 8, 16, 32, 64, 128]
  | 2 => [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192]
  | 3 => [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131, 133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 224]
  | 4 => [15, 23, 27, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71, 75, 77, 78, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 113, 114, 116, 120, 135, 139, 141, 142, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202, 204, 209, 210, 212, 216, 225, 226, 228, 232, 240]
  | 5 => [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 143, 151, 155, 157, 158, 167, 171, 173, 174, 179, 181, 182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227, 229, 230, 233, 234, 236, 241, 242, 244, 248]
  | 6 => [63, 95, 111, 119, 123, 125, 126, 159, 175, 183, 187, 189, 190, 207, 215, 219, 221, 222, 231, 235, 237, 238, 243, 245, 246, 249, 250, 252]
  | 7 => [127, 191, 223, 239, 247, 251, 253, 254]
  | 8 => [255]
  | _ => []

def pop8 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1) +
  ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1) + ((x >>> 6) &&& 1) + ((x >>> 7) &&& 1)

def buildRowList1 (u : Nat) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | v :: vs, p, acc =>
    if u ≤ v then
      buildRowList1 u vs (p >>> 1) (acc ||| ((p &&& 1) <<< v))
    else buildRowList1 u vs p acc

def buildRow1 (u p : Nat) : Nat :=
  let off := (rowOffNat >>> (16 * u)) &&& 0xFFFF
  buildRowList1 u (vList (pop8 u)) ((p >>> off) &&& ((1 <<< 70) - 1)) 0

def buildUpperTree1 (p : Nat) : Nat → Nat → Nat
  | 0, u => buildRow1 u p
  | k + 1, u =>
    let h := 1 <<< k
    buildUpperTree1 p k u ||| (buildUpperTree1 p k (u + h) <<< (256 * h))

def swapUV (i x : Nat) : Nat :=
  let mu := getU i; let mv := getV i
  let diff := (256 <<< i) - (1 <<< i)
  let m01 := (all1 ^^^ mu) &&& mv
  let m10 := mu &&& (all1 ^^^ mv)
  (x &&& (all1 ^^^ (m01 ||| m10))) ||| ((x &&& m01) <<< diff) ||| ((x &&& m10) >>> diff)

def transpose256 (x : Nat) : Nat :=
  swapUV 7 (swapUV 6 (swapUV 5 (swapUV 4 (swapUV 3 (swapUV 2 (swapUV 1 (swapUV 0 x)))))))

def diagMaskTree : Nat → Nat → Nat
  | 0, u => 1 <<< (u * 256 + u)
  | k + 1, u =>
    let h := 1 <<< k
    diagMaskTree k u ||| diagMaskTree k (u + h)

def diagMask : Nat := diagMaskTree 8 0
def ndiagMask : Nat := all1 ^^^ diagMask

def symToGrid1 (p : Nat) : Nat :=
  let up := buildUpperTree1 p 8 0
  up ||| transpose256 (up &&& ndiagMask)

def accUpd (q a0 a1 x0 x1 : Nat) : Nat × Nat :=
  match q &&& 3 with
  | 0 => (a0, a1)
  | 1 => addM3 a0 a1 x0 x1
  | _ => addM3 a0 a1 x1 x0

structure State8B where
  x0 : Nat
  x1 : Nat
  s : Nat
  a00 : Nat
  a01 : Nat
  a10 : Nat
  a11 : Nat
  a20 : Nat
  a21 : Nat
  a30 : Nat
  a31 : Nat
  a40 : Nat
  a41 : Nat
  a50 : Nat
  a51 : Nat
  a60 : Nat
  a61 : Nat
  a70 : Nat
  a71 : Nat

def step8B (st : State8B) (j q : Nat) : State8B :=
  let x0 := st.x0; let x1 := st.x1; let s := st.s
  let (a00, a01) := accUpd q st.a00 st.a01 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * j))
  let (x0, x1) := step0 x0 x1
  let (a10, a11) := accUpd (q >>> 2) st.a10 st.a11 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 1)))
  let (x0, x1) := step1 x0 x1
  let (a20, a21) := accUpd (q >>> 4) st.a20 st.a21 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 2)))
  let (x0, x1) := step2 x0 x1
  let (a30, a31) := accUpd (q >>> 6) st.a30 st.a31 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 3)))
  let (x0, x1) := step3 x0 x1
  let (a40, a41) := accUpd (q >>> 8) st.a40 st.a41 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 4)))
  let (x0, x1) := step4 x0 x1
  let (a50, a51) := accUpd (q >>> 10) st.a50 st.a51 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 5)))
  let (x0, x1) := step5 x0 x1
  let (a60, a61) := accUpd (q >>> 12) st.a60 st.a61 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 6)))
  let (x0, x1) := step6 x0 x1
  let (a70, a71) := accUpd (q >>> 14) st.a70 st.a71 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 7)))
  let (x0, x1) := step7 x0 x1
  { x0, x1, s, a00, a01, a10, a11, a20, a21, a30, a31, a40, a41, a50, a51, a60, a61, a70, a71 }

def runBlocksB : Nat → Nat → Nat → State8B → State8B
  | 0, j, q, st => step8B st j q
  | k + 1, j, q, st =>
    let h := 1 <<< k
    let st1 := runBlocksB k j q st
    runBlocksB k (j + 8 * h) (q >>> (16 * h)) st1

def checkChunk13 (c xIn0 xIn1 xOut0 xOut1 ts0 ts1 : Nat) : Bool :=
  let st0 : State8B := { x0 := symToGrid1 xIn0, x1 := symToGrid1 xIn1, s := 0, a00 := 0, a01 := 0, a10 := 0, a11 := 0, a20 := 0, a21 := 0, a30 := 0, a31 := 0, a40 := 0, a41 := 0, a50 := 0, a51 := 0, a60 := 0, a61 := 0, a70 := 0, a71 := 0 }
  let j0 := 512 * c
  let st := runBlocksB 6 0 (qRevPacked >>> (2 * j0)) st0
  let sExp := (sPackedExp >>> (2 * j0)) &&& ((1 <<< (2 * 512)) - 1)
  if st.s == sExp then
    if (st.x0 == symToGrid1 xOut0) && (st.x1 == symToGrid1 xOut1) then
      let (sum0, sum1) := add8M3 st.a00 st.a01 (rotRN 1 st.a10) (rotRN 1 st.a11)
        (rotRN 2 st.a20) (rotRN 2 st.a21) (rotRN 3 st.a30) (rotRN 3 st.a31)
        (rotRN 4 st.a40) (rotRN 4 st.a41) (rotRN 5 st.a50) (rotRN 5 st.a51)
        (rotRN 6 st.a60) (rotRN 6 st.a61) (rotRN 7 st.a70) (rotRN 7 st.a71)
      (sum0 == symToGrid1 ts0) && (sum1 == symToGrid1 ts1)
    else false
  else false

def checkLastChunk13 (xIn0 xIn1 ts0 ts1 : Nat) : Bool :=
  let st0 : State8B := { x0 := symToGrid1 xIn0, x1 := symToGrid1 xIn1, s := 0, a00 := 0, a01 := 0, a10 := 0, a11 := 0, a20 := 0, a21 := 0, a30 := 0, a31 := 0, a40 := 0, a41 := 0, a50 := 0, a51 := 0, a60 := 0, a61 := 0, a70 := 0, a71 := 0 }
  let j0 := 512 * 12
  let q0 := qRevPacked >>> (2 * j0)
  let s1 := runBlocksB 5 0 q0 st0
  let s2 := runBlocksB 4 256 (q0 >>> 512) s1
  let s3 := runBlocksB 2 384 (q0 >>> 768) s2
  let x0 := s3.x0; let x1 := s3.x1; let s := s3.s
  let qTail := q0 >>> 832
  let j := 416
  let (a00, a01) := accUpd qTail s3.a00 s3.a01 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * j))
  let (x0, x1) := step0 x0 x1
  let (a10, a11) := accUpd (qTail >>> 2) s3.a10 s3.a11 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 1)))
  let (x0, x1) := step1 x0 x1
  let (a20, a21) := accUpd (qTail >>> 4) s3.a20 s3.a21 x0 x1
  let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 2)))
  let (x0, x1) := step2 x0 x1
  let (a30, a31) := accUpd (qTail >>> 6) s3.a30 s3.a31 x0 x1
  let sExp := sPackedExp >>> (2 * j0)
  if s == sExp then
    let (sum0, sum1) := add8M3 a00 a01 (rotRN 1 a10) (rotRN 1 a11)
      (rotRN 2 a20) (rotRN 2 a21) (rotRN 3 a30) (rotRN 3 a31)
      (rotRN 4 s3.a40) (rotRN 4 s3.a41) (rotRN 5 s3.a50) (rotRN 5 s3.a51)
      (rotRN 6 s3.a60) (rotRN 6 s3.a61) (rotRN 7 s3.a70) (rotRN 7 s3.a71)
    (sum0 == symToGrid1 ts0) && (sum1 == symToGrid1 ts1)
  else false

def cx0l : Nat := 0x1
def cx0h : Nat := 0x0
def cx1l : Nat := 0xc58344c3130fc811831946e06ce05990004b000414c4a4006bc899a79285110b617071d6103221682a42c82ce4112547a0011b4a5cca75184040104051a28386d1a963d250600680c0125903a1a922c8184c205c00008149024a2821c23838122521d087125422810102c22c8023036581133521104808900b9120a2486a1a141b25e24105094d896950b1a41a219883409889582ccd2500f100805321a4ef80e05c21540554434a0a8ac585c06810823c23904082041e9c840034600084001202500600da01cc459863420e00094087600cca24874c4005156280248b1902e041a98080b9011c1c90222654670e90a008092144084980249d4c0aa7aa83b93e442b5ee0a01408ec99ec819000010c29c10880046091acc083028a8c40b5d54826010c2001e8c804280108723399e7c4d840833080854bca98a2084161184a0884d6604906bc24823a39044001080f4062a29b9048828e35a01f04621e2b8c0c280271893c2692300c674020a5ee21c8ae20086927110d90440430b8b6a54100c397260000147cc9022ac4392f2988914c048b614a501255d121d3832f2a5803020c62234f33556810c5560a200101f120585e6163c2403aa1c52826b0e190304e0224680241121a41de77ba70c8809c8401690224503850a60720bdf6c0510844826691060312d50a160959044224031a411b25a021837c842400609d35b14842a01c2c1001e2ae44070e0cc70510140c11cc4141c86404211062481019c14051800646413090615a0680a46a02009190885c08f246a1205284a4d534d1ce47a416c006d68922f1844800142201062821d28336831400c381804899b9001130eab9b044644b9e4a301b52f108f463a4b592f3d6640c074510dc26c3001179e4220b20910848842a396282818885230c028356484a003d0905320e068628b87102820882af28420270a103a6f1c4170ac8d823a05d08454a52546a5c4abb85568c292413256138232b41201c05011016c0000801045830bd10090593626d923290f4d10010085420d8a0e82812e70694900a67d2a50cf114090e1221609782020a217194806016e04509b4814c89b5a094a1dcb0c30c0aa21a5003b88299b0d5097002124c221e85a2050e8820c5410c263a5a20
def cx1h : Nat := 0x11224a000249037ac28e6081081078667e014d370c309122b9405221001386cd4868808080d489c07c414024011e4ca8049ba60a0002582e2b4b8021b8c0068392e028429a2034847334520c458140520651357200cc33296a1300600310200a500c202180801c4061a5c11812954988a64c8c0444e209342040487589190400b6008041a2884100616874a5b2012470c2d030680900048d3007a3ba84000106a1882d6a2788a0cb444541a623b962e0883d86b1005f0806272a282835a6935ccb128d94a042a1030230c0531f030bc4807b01011088023e048804a5234c63407b4106614040280e24c1191a080606517f3d6c6bab7b060db0231c4185068440118c4a00b5e00751326021e43db08f1c030201f5b9a08511758994572820022a00116414b2c003753c7b681094c260000251e1c0b0d609021045130ae14a09425030880062843c170c1c4f22dd8d4e01d9d0c6446035901c203c02985a1545033c3e50c70c08845c1329837dc5a108a31005687969846504ea8794f4440482e23380810163aa083167c00338000004124b021508a358da9aa2c800c345005a6d4fc41851c200c0a95ac3208e5cdc89e00142781068c0d34855e3814580016080780e5130638106ce4b800004182141102196400104ba7822d0050994200322ce7ba0c9106e9d4882a7409e0a6d8a550f8c10c445a5a8814815950b89d628804118d07e0406b101040a24081d0386a2923338e31a8be3700999e0d9902c9221091ae1b9921840b671625f03d1391e0f9422f26a09209b10c578d0b580841040110402119d80814cc0e1124cd499dfca082c005544840abac04702934004046888214424f92899001850f208d0c3500945a000804090980f0926700c93863848401d960010e75a36b9480906932011a9c4139480823254142c60040f19861124002dd5947050016a068025a4c010618a0340407944a8206b8a42d0a9401a14470a1000491e0501686c0501414a0f04aaa4124caa1cac1024d00c00200248180058c420304ee27d70955221f0015080089430c84082802410028a670e114956875bd31580a284d15681db0f241008362001f2b54224010c230504006880204464b22a08c08693151c0184d8a50269d0a3293c1412552
def cx2l : Nat := 0x506262f04015b4828241143186a212dcb070348a6c7144f804c08bc2b4004843a00d917042aa02484d05a0020d4097c30508e6cb045c3308311c18b6891a494e12a0a4401844b80a482198514806e207216d143444380090a7918953c409208c48306408044e62000137e0a0b8190e8c05450160a715401098620a0398b844453242250c01c8070b0a08762c610d040848c408203989788cc9f11ed0e1010121830d501522012c66d3b081203062b850bec0b0b23b6c4211b085b215b40e411004906061344c301384029a11101060a2382048e361880e66492992644521060184410205a30123b11014032e407804c10a30301f14029551dc009e0321054142440e3585808004980c456108c6360b800c460814686008210e5c810ad03080980000588450a8883ccd20c0118902ae1826480b15cc4481a82306e000242224ba300d00543090034a9253a1e83c08484ce02200620c242930460146e568c2982100d0a6f541100777a38c4f8c810051df152c08421ece10f46182e00022755a1a00280052851386080805232043819871145001892187c171a80e4801cdb819234cc0536520129a89a026cd40040e0811c0040c005326de52c9ed89090002101420ac305080a7021087c689080003d040002518a68ca18cfe08e4a0c073020880908780947439406f005e02849e004333402158809858f00c4848822200e404118881c5cc136109848d82052c1709074d2000232140b07412880408d4c52298b42b554c8ad80c641028e3e129819143410f49acb02360414f4010a3cc22492313015228224e2c4e4d05b02208e97000a9aa24fb007e1920410c315d284a888a08924ea340c8d2008fd372aaf52050741828224150620a854749c0e1d50680820c4154021417600da27022bdc0121a0878f45001c00960481826aa643184171b5404051be0181b020b0fec0098a0046d6d048144516a020a28fd3980628e2c2260a065a421088697f8291a221a25c028894224809835c09c866762300803a0200e2e12cc0c080090e58c624b206e4111022818185c182c28134516177c5405528119088f581003e030e480e90d608a55bb21b60e091220ce60aa142620498d758a206b2e2184c85109b2c0202d510418ae246c1d74
def cx2h : Nat := 0x7ad100506abea414d159848c018406d024c020810908a0206a13f4025091d17b011b06284b4444507a24a1ce572af002050e001005a0100210e8264082281a080a14f4395220a04712186630030210cf0861263433ac3584e1062602c23644251a5c309406a0109290a80115306202120a0b8be9940ca1b0f2500406c22078b92809042a3580418a025f08982920271a692232615c4148761000401081e4ece1260c2a062188e03100c4d42d103010188402b430c801120ea094a406843403c0b326a960a8333400848c524e648ac1f10025031080c33c101b4d02d109896e9e658bc50b840688c4429ebe8d02080a80c910e4e00e2542a08237661701850902cb291ca52534a2025e23a1cb00049e016009085228183e24e90007e50274010424f67271801425643100d29aa500941c45993540232033040401908874ac58a418c727b000c43c8b54da05c058076048301c4191d73d0c043a1c62112171906183104190a1206e8881073107226902c200801771c6130a909844d1a50540220e57950ed28106400e7b22a588a88106588c0023402d2483008128180f61200664c13368c109fe860744990128fb810b66606cbb2b8888801201600408037604b69140280a43310d8c5701952310388081ceb92014001566001500a153d04a4925f01786e0a8082b2109d20456361f3100424c8a16266200f83378459543001e3e0207e321024005613205d9a10209668901d94cc98ab4889406189250930140203d02800540562024783041046684a08800020000dd003903027041032d18408207e88164520133010b24610d204849e04518300c70024cb9e814aa281b14565362d31448c312dd0202c0c1502d3218844c681188408507a983236140a705839230a2845c0c806404c83dd4213cd60710002a4ae01109494c3510003cc026864037bc8600681002c94e0031e64083b92122038820a8561554502c017985151c184021a0858f06840070460d0054a0640700c5920074231417880990493e80945c1900411f3958b2f122091b0d481a604a9c264e0838091d688a2a1e883a220214e461540a3cd800a86126112929c640004de40c014819b008e40ab999b042202204204c05223012cd04805c2500aba2400db918003
def cx3l : Nat := 0x49140020a082287485081833ce149259ea5c240c2086300427220524d1a5a404210398aaec3b764640231e11202059cc00216058bc8060006237c15048804e94d81cfa819009502104512c1493d4b18488820443e4a34ca8f02ab093a2000855e18a29881e2914480008f755520a272a06d2002a80125a49456e4c41c01b04a94901c40d4c0800a75230d302002400e225a87d85b61a008068693284614d805939865d46e0789000d411c0200405009052542c30c0218a41046bf82658c000511e1ae6536eed0015218848783c9e6485849d9041f281a72100f29c094604170236001aac410c43006da4454006b3c0402706bad0871010a3a385c0d0fc0d98112ce091c750203832460702030900e2e08e7451c3a818ea414293541171905a7006b6450700107092176253f545013863013007610f1486c8109a248006647c744049144c9b140cd300f00b02c28c01c4eec8148820443c31ec7102219106ce0534dd3114c81c86224e480290130815220a2ea40405000a58c58a6800851020f307021c426c54dda00210247e08487f01e6c2a002082209595cd5302a1d29598c21c01068001a084074708245b35cb8808fc412037908e9d21690244aa0514e203810461a106982440530880faa2b611ada10c84813c400d051903c00d2381c040781120c644834d1520b0295a0c0819180a1c7891000964115520c004681302573541c0c0b088fca069443900008303060d22c24b8130202642a85b06048734b104130828b2080524101901f112308b1820010050808a11828343b14001a00a3a2400f080ba212825498009045000590c847061758408a404f421ab058448654084010c14b87904504e908aa090310ca1254b270040715c01003d32cc0345305d0a0aac79030b6d2428049120b0c2ad8580200a0a702904268738c7085b1100680b80283b7601200b4e15004902d0884000c0b877d88c044053692a469110de9000ba0c10a8d484c11c800b91c00a384b024a1004d8c3f120c843a1424105b06095a102a42c0329d3d6040e3d25220160209406e913270083202ba01ba2912e817127b0e06c844a800c611f83521021000235029901ac098ca1bb10c08e9284018544925002824901f9180452430900093992404c
def cx3h : Nat := 0x6e382cd0769c70262a4c3841041612410820ba006494eb158dc701a0c5a53a8948c051500c000913cd8816ad55f8230e74289a443488e379c8828a62252314927c2016c0970a9d28082c2e3482b400b672cd1ac081020440cd04d0811b321aa1e01d06261920332a150082aa1211845e1051750364ca5b60890b29633e44300829232d2b3e3dc18a0420870b698b7101a41021a08643a391384402b0c125706447180390e044cc22126384c1330da66858381c925425190081003518135b184c0a40924100243ca8634a08640610848722065b00c5e0858a6004194313808d5403ba55026d0bc8e80190813d14c3a9d58090006286a6d405000132a015027c890100818a190858909a09c5094231c1b3188860c01c2110e9464a2a0020da40441012a701e458209a004840a28b2431484827806d0603830a340db03d10900038882283200e301282400a0151c703c111130836097b342460006f042048821ea88000aaa126119c5a033512408e2c20d25d14bd93030d101306186182ac4400080b98311908b205f90a38381761480a0180d1cb8a2111220a0000f400244a0429236e3039d01e03f8a8321984c0201085008e8140632162dc028038048022147c0eea060c71671a11209501040000204204b2505441ae32b264341e40dc18248481e45811aa4420ea84439685c1d1a067d183816a59269ba02811079b160ca0288ab0232f0735001596b046181c70241190d824306a0f5fd130562061d8004940cb6c07900881fa99eb862204884074600ab6578346050a11302408be301730400220042840de101a840790990ec20212328608805b664318090010aa13908ab558da01600400498f104d405964ca825c48000006be86016a52c0880204008e22c101118448e0024005630ec90e08002234cd54108216fa41088430d1a08a02057011c284889e0074018067160d0b16927a1f07882032c8970090159106ab006a8545c22b1302092a2117204406e4c5b085b58720030406c6351800298ae249026242801a406c442021e231005214e81786237014a8805a301c9454241926c11486984114927b24754010e02cad4600459cc8a800e64006135240ca237061325a62994586e54c22d006a753a138c49c100224b291
def cx4l : Nat := 0x360ec3a730624d006224c18009781e3a59871261102a020a020100280008da8750c47d4803b5c272908c1a81d08bd012090e009604f4cac02106d2a46c5bd29312d05694512328028c9a0a08012a0ea6200119a461180f041e23113040540a08122ba2980018454318420ea15c2a2500d335730291b2a709803d45a3813420042c040e31246b4d0251280c8a02b8ea12c219f08285090078246481d8818a2640a449645e01320152804ed101900424881c1421342f148040115d04081b28a58082c20805209a001090a04a4060149836328003381c02e0c092858281810004a60e0951ec0408cba0102cc23a80b80390ca0a5a18cd184046260018124089859509492b74d0423061c488cf9005110184084623580348d00a81ec03a90122815321200182d3e023154801000626c2a1badc92a045acc8036c1027522348a430609131e7144e8bd40898d50287cb27d8c260f6c512104236d8424058c5c0224230da288738089992ad80301000235b2c82b20505f2b841ca6422410cd2c7ca080c1a0c020c294282c256408804f215c0e4a88cf407b74902837668245c6a425421a06175c804872800cf24121373861a07143c216090509d1c02b1884f92ac300d729a28a4052c5cc28891e334a140834a81f01013782c41fe00d14f264c4a60480144c0302900005de020e38b0118874b606200f4aa4898100e7413400a506000644000e14122040c8828110d1c0724005d510550052134018961a44890e20844002280601c0de409202732535062e1070b142c195107120810c464c58b0dd036fee84d838d514e713000288421a52688180839400338107e82820022c14f18100961c42c4308809141064031911474457217089a21814e9612bca033d84002104b3591140411c661041408820e8036242850424218552516601f69c0315082800421a1008d28669121c521e22955107b111c010a301038f24a9b1507ca288208413662100a287c36258a54085154e468022a12b5229a25870ec22411a4034690d00760693c688680008905284e924344241390251c284032889521817257450b4b8399e1a51330ac8470ec328618021c1192241d0146b34800468a212ae180ca616e0222e33a091e51e4fb4023351c84abc813660
def cx4h : Nat := 0xc018088198b238911b2c7fe002418584084594299485207d6880c72ec721288d030284c402340c6d53407622602f240421c5088208112b46e9214983a4046c68228041a40053c1130161728c81b0511442265b040350f16108c44831ab051689145807b526aa8480bda0402250c8a828428455000d40622d8230043a499830d3d2a1061a9012a1024452153d460189104209040856e60481036e25640441ad5b02822062050ca0272000642121524480ab4249c0633a340880d822a003527d7410c002cb0147a9611a91b49c2b06004131f446c33d0108285825503c28f21150b0880249e33009e8521d851d05344414b004c42246a239411486643356280af6a454012821c40a1227102990028032a4008ca18880093160124c562a041684de96943420030ca205da4c2918205a00216842a04325d093e480855c17120094408800ca81042192662050581058263c8b0800e800a980023c0e06220154a80e0440404143404d0267c3409f1c24c0154dc8400d452634030c9e300d2001f69320636821c2ac003081a3335009282018011303f000802840889181a091ac80d40e8a8220bb6847ee0050a4640048a598e980c20d600b6002950457a048138fd20965911baac30318624c108a041d04017a03c78482423e01aa24b000a3941eb2be1b25cfc201a70207941c407e8210208d1cb80a05126762d003883371880fbb0898fb080084483264d202a283b80957a2021081f2da8af272124b200b11723b98517a144250121605c8880089980a705469d1448a7849d18529010030c022c900169044700ca184069f43604e004023e4804687d045a501701dee5424b0268db48411c2301017422e69b78a2ce809988960f3245210b148c50244c02603702724ca204082c83906fa42a67de01d009bc5a820304082888985001603c22334087ac218fc20001064d23ac61c00822d848e41ec918ba946099440e81825c05c8104818c0ad18582495235033726881112dd84ec40c9650a080015800000b4a04826c01c12c110391411144203b12124ab016407c0c2573e8930401e1e0d08928030542004588483016103028d78a10881ac248260e4384c974219110a04086f211081f191004562a18c08048a5c8a430a5411ac99e
def cx5l : Nat := 0x65ece405966d0ca28186d620ccb0a4684a20530402208810453490b04212611005a101ae82791acb01083060ca18c6a0025116681e861c4720858d1f1222980a000404354b868019cd184778004216e41226387255902060298cc488e879394930c815ca6a52245c9b2211ca0363040d3694899ca49011ddeae80260111d20dcb0808aa0202409cc04fa8e04732974412d30a8c92a01170147033e401086701002148740013918e240207821006da020006cc0c26141543bda00008a8940002510288028910225069a0b826041e4a433909300401dc20202bad830d7312843c8b342722ab204e001d199b25c13c200043205882c420c925d950110033042892c26230011c1b870c040019c20891ea21802088b6811608385c2c244138605b8a5600424022dd2df308083a6922933005104200da145512d0aa049a3b0498c900d60233d0e63508923342011280402000490c112aee840d1d60c21099c202a1898f228940d1519c80ada08d2485140324ecf961c2407083150dc7bf281158fd60086821f0808103860321c888064010206802c4ce662a84233709218450824aa545940080da56e0313225006a378d41199c1a464010805c6a31603740850042597130f8c08021ef0a517060432879551b48193099c926018a52218f0b0fd3ccd1969c425c802148fca912a4de02168d05330c6086418f5c0c467c448484163b0b88d2008cd821062028d988840111a92f519f3005a0ad28e405c8da01998c20a602ac906223a06902824a042a1237814a6b4201c0a2a0dd6082042b2e80a629484b002a0cb8431a528235002a5266a0c16fa3a0e1d01614250029005c186cc412246020a47618050061088664000014106b0a45084c0492205e400c09008a8ee41d7d4da5e05330a380900749d00b14663920041d9e3f1040284410c60d63635880081608006420948b12580c89480120022602d5265183a8b524092594d0030c08062941101651006720ba641a8424180a031500588d3c211078677e1166b084a501554454c26230d0072c0215a28201a2c03cf25100b6a6e800de80c418020a9873436208160240708374008108c4032bc06080833cea489444a1e5b14218318dc11748808514090821410f804a41000649028660
def cx5h : Nat := 0x20311d8200240454069085202005b969092842ae188710830094442b4e1962c200c7a406402001416d640993164290f3d2c888420388190064a306068096055dbc89040903975c43007280747a1481321c186052021dc8414010127148444b646334a11952d482120886421c80048000149722010038020151770942a42c120497301571c1bb220e304619b84d60188d24e0324d4ce20de300c01bd0121894028a90894f6c6a711ba97861aab10431f8e130d399e86a980246d6d4042b330c0425357802ea5c0786544188b3a0b1a0849681f81221959380505c90888819c334811050404c91c642c664100c808091800a2125001432422224ec0784935124198d431601045850a12ca0188166154e230477013ae99544221388a8c61da41501dc09bac0008008f1258586c940c90222acad056982202f016a64c40b0130f001f9042b014ac700c8a1c8251cb5882b24e3c49001590242821828621de504624015162404224159101260593aa030880000003993872842300040878ea70203f584080552641c0144da211629b645c310dd11018184439c00d28a0a2875844ab862b44605a818c801d82f80486092e463a019b7674e2111880c0821221801a00840012158521055868690ac9300a82020044100009158440c8850146020300849210d006008830250605100a10122200cf39471922082a0b1823a692ba8007012280b3121cec193c604407116c24450aa4080284e105612ea12044644314c010d020519944786504535900480400e0110392a0e4c4220162c8a901005105291049c85624530a52534c0d7d509981c2a804c461803802242eb94d9030293084c12069912896638d688176098bec7422210f4b833008a2c8e219000364820310042808202010405001a0a301608308b91828b51c021404a0943220e20121894210e5141d68913146370e404915411ce947450202888ac4c16025904d24b06c8431491801a2c292eda185b4513e11298c63460c2392310c00e6e0600018888032802f8a038031c0487017000fcc8546cfc1801c30908a549010035015923e20d342084bc81e0c83d1a0c28812b0ea20ae8502d832b04c100242a8a560204204746202e88925e40425007863c1064b530ab38b0bd499e
def cx6l : Nat := 0x2104a054068035c880c538c18855206805b40b9af571092408a880071a401b40307c81a816534e4f0104626094214894ec82d385405b8a00819208d94121110049a209232982e20801b1a154e871c0804d155e020a110ac34101606aa0238d6d48c15601144395ef41226b6a66712900c69825882064dbf8d0cb8e2c119401b00b2dd302a0480d4216e108402522b511260a86a1042c0304e60407107162002064706106c4a00b7493293b30193044489a4f2880800599604017d1444461890a663ae048110909404871c0ad21d491114354c6904e20162110278a084945541216843c82984eb100790c00aa25298c0d4068f980454ed080d001204a18d2098c182c0c323910242010a1c11044a00833e670084c0e06122d1c35e78ccb118100033ec500c255641872c08d001e822005b01067048a09263083284c2a6520a281211549b1430c023e520cb37217d4508f5a1b2540002222184c042afde3f0213c11220458313804a5c148870694674a21d5106295a02341406b4e93409424e20000dd043362291f267025000a0050976010419202c03542320c7010c10045475a0e34078007e41ab34504b0f26d30c641915364e5148d6200013217413d2e4460884a3534e31204a0204200896d0ac10090ac020454c940806cdc2a804c118a902258cb0a51d240190190b900086e0562c46c000c60000000a90aa809992da5483e84800c312ed0e04c421d86489590682d8a5006020533918678832c097a36b23849b00311c4520255409eb4edf817be4037a40a625402e9d8ecf134ac20d780030d408051d00510a01621009c383a4e05d0302416406685082ba054820808005f100200c082778748322098090402a1580209151c0059128804430d20509a42011a0a2a020c410594822205d11102166289115e239a044282a522245600526810a00540fc68080b14e62347810e0911ad24c4712202a18041a10188170a5fcb42ebc4456408421614740f64215a0004418f4a009349412952a70a140c40a6ba14025ca811a1425d0830110010a60046508482649122c00004889620828ea422f0980401084208002480a6e102c19018208a2d046dc0865421c064a5401004946c4084d88741e002041202041e6b826c5816212b
def cx6h : Nat := 0x684d1142be07402105938470663884b11200844610a06c2d0b3407f70a40da09b8c0220436124a19022a308922b1ab46211610440ae8011031825f22090c8c8619019c440506409b630045803100c2c7a82ea01345546900c88f6830448d032128002290829844200b0488084980e865f286052709581040200044153464b3c45f4d224c103a7e285e816053f5851480289c0010059934c3808d2c8258489f4d61a019a5930448009004644cd80cfaa336430d22628ca600a1d602603210e32858980191726e0c28735883610d22342021420014f11c8600aa44874d484b20a0449694100061002f882230341429671d01187003c088102790ace9f91032834006192930586ec9bd4024a0e468a52e144180b77810089c8d06280182100022aa9bc0030c53c8891c4000f208ca049dac0092d081a75d0094d441200d4125805744042220e0893a5412d230884a828034080a488b15208982291e31002100b58c14440b12640059200189148f86b80a0ca0a6614201f4c2ea200802839630209f0962212409044a001040af77448a4289d4886002134421c8cf20aca00db00888590cb98261009014c90f80301024d310c2c808800ea400129208188a00010aa896404c8411c44011b0229934492a4321c464218518a3683489001d07e22e811255d8214e424081382c4630427e490d09c230158e019c8bb80542514d446c01033407350b2c4900704b20d8028b342010692348848dcb28c2e00850450d0850904063048906e3b25d8800f4048000000409f880b2014a16112221002c8025b2810f800a3742a0402a941e05e57218780209a234a4209bd904296004a813963749d2061f4db3e750060b1081b230602404484d5202ac1fc262937839812c20e6401b865f184fd5032ea2821cd50222c4028145666214825722d5d501cdba1b38c02e505828a001621e0c31054885a71666242ca208e15dd1424a20a8221e8918020a80420ba89e4b9c1480b709156a5dd299010a53b2cb60ed4a4481082b3255844e2698117620c0d02c2c62e962640fa002c0b1d00088c1ff29a4248cf345051400942d3364591e6a7102e091ef53463625705d22182095982c41e8b40b86c932083380b0718a41d79a1e5c143c110588304814250
def cx7l : Nat := 0x9093a24228415af204c04280c035d0d46008054bc24483589c930e0c5c4101827010004ec8880699928431101045560d304826106b9c0c240d8130748d1c9285cd445e145cc70b14a448ba53285044998846e001113c20c308098b002e0401820303424235001da3886b8011c2f0194062081202048093621a34e44005120e903384819604121010460c80003a00a10348a3d842c12a040c19b410a90368b9082c32326088185984456942a00a195f59004120003e11d2e6010da19038276cae1f304f1007234010030204000710209533025e810024cf3009291020a010084e070842d8f06204844600a983a320121d3e1d50104405404653912a214000304201980822445ac9a98a440aa119d300234542016722ab00336c5eb361a4dd4902a2088c7b554841194026c010d7a28820d502b3050617532a02104f0091084c0051ba528c0288d04eb0340662d08065012a14b000c2928d0551209350167a78c1807280400940102450606d62052610886b4222d691588a01151c95acc223b94a0c32038054095307b21a3116822c1b2181d06521218164132a250561a716a8748e20689c15c4086a45052852a42000205c9ca066c17318252406206787404332204730900118bc077182213c127aaf285ad0285c00684573ca105da15c94140329e0080b6402b00840ca5100028985200c064908898ac50b0b0600b88a21060638d325252802420a88198040a9202a08c8056276dd45750fc2912cc0909826820048064d39b243d0480240a7481a820e2a0001306c08142ca506881c8428100a6004185c0218111d0530001d11604e41a619a0405150cc1180862141f322bc1860281a84a02160919700002921c10f9120450208900001008fb8250eb55083d969009c5cf35a05ea203a86b5aa020de03ce2080210213c91da4a324445251cafc31813fab9861108934067581010052ef64311aa81b0423c539866fa06a80061462b836ea0c650808422f2a9e5060d2152a9854f500225508214c5900e0108010521a83b246c4902030144d940486180a040090092804005480400e1018c86f08028018844a15a00084e20230e8015256250184900508c000a850a4218ce45042442ac90c5a08910c00b69000112618c5801a7e7
def cx7h : Nat := 0x24a68400d9636810db204301925822a0a98d0ea00113358816328818183bec63c07aa2d112420c806284b4e0023282142cf05c1e90043531aa254cb0850e1446a208a20c8a028b4ab098445a8c10d024425301a14ac434708042234c2c1505a0d50bca18dc82a8204671054ac140e2420996725c4f06a449460420225d06cc109c4630649880466ecb8637530005004983018023128d0e8b2e441a9400c0242b112c0cd8b308100382a86a10c85e2a002429616a0014a0c116ed00c4a8088811180ca0029708836e820e19b7b282108224cc9215432101045c2164908092814a190a52107091cd34aa8b9540c58806c2081e288e73008b4b9282e119e271fc388206127452105324220a8a110a4246a9c1a85e288d804f60012a14c9a110086dc54046200a293326433d907272804018a20f1000a488880512446a0a222e122548a058850e02406100e80500423539ab2c4eb078b01481238821b6c0a68850512108c6625f22569c2219280858240677614a40029268600e2e0034851055840347009c01982c208f801c142a0698104400c2a0858161c18a05588220a4049540a508607200a3ab6158a6283801b0dacc2200158883880c59ad081de004823a08849084c01b8a502c00808ca02e9851090800287a0d612aa0c354222080328ab70561eb150023c02873814a0f45d020a00521130a15664385430b10504354698c08520d818131db52552e02d911053d08705d2818000b88ab0392a53176d07d04da52320b286400027b1ac845037a51c9191a38a0701f240125a8066c25911af100b7b4383c9c70e4012473360ce9f318e08c651b4a00631847939842e001841c21810e1585a148e2a08e0da56de30d002c40a3c6209da464320409aa04820342692fc62810084c00002c50940455c201d031da57d4352c14c2481c82ba89ac05010436805061100f46c1590a208427a900914ce410043348120230904b945591291106c8140180076208c044200a962cc09547a90a548d28e6522302410c465ba50c24784c09134dd98f6a8042eb608261facd01844063b5024731f1abe3330007242c256b90600b73221cc9cd069c84a0c220514c50b108d6000310c8201aacb01b1126e001640281a4416519c041c4307f41018
def cx8l : Nat := 0x302474002913c740b89245408c588920518251041606b404d12406a0c024443a8f2844b0314008249b25b6a414064815683c28389a1c111666508b4e12686801cc550029401b4e04460b04b45c1928624c19b141a521c8811982550f40d0884d52550dabaa040d6904d0415a4612a01a3831847d3c60093c824008831a8349316610ca8893a1220aae8b281411a0bad000828a3000548ad1a090a223b1012854c40213718100507208b450ec1f94d3641a06240018eadc20b0848046912114e2e8441ae8c28002b182041100e17237efa94022381551886b02810243003050a7c552894a2c0012e248016a424fc203074fb5acc4063481c0174060192830132c061984063955b80415d329131a54a9b19c28b9d812c0c2823861301425d0080a331a26c5035b01c075c8c391ad4916161c99309b00a58701a109713cec2207f25280321217007a085d5153009109a58880e9eb12628b003088a2801a69c3082711274090385a2164189d028493653111a1a86cc2332670e80002042900ed1182084002103f542a004e08432883389c641801724061104308b4e62404d428cd07808744787c0152c800c298c1c221a0f10822dc9e0b2c90286b14e85700c73180230e72268ea449c013084004ad404a0504919782e9152122c268a2081c14183044e82630618705e6980254a225188f00a44e4462600758a246466026c175728191426024b0288f4c552c14983a667b7010057e384710b921080990311108b022060da29001e550c128c52792860600c6404200a0b010839110cc0601b9504b85190e1401614244210c91008001ad0924cb24040210290a3ac988013664285060016f246c3005758344c0883c0801bd5334090660a26e2c028c1845114e063004040a80a42e06134720c00071831884b043403db4320297b30604230080ec14e8a4862201780bea81107043b14d27d010a8845e45040004804f8b0318e30006159005080a08209a478031e500291d46c0cd88e0ae29e0c55b1114a407214292782be401544cc51d41afb0860921011d91425290a1ea26410a12b0240022301160323280071c91d1281151b15324b008b6245a070b21904595a1a2c2714c1c4218268411aa6464b2262acd21a0c78423618fe404800
def cx8h : Nat := 0x7d2082496c8081c056c10810286464d8a20ac42099001480cdbe90c1e8991c520d6284e08a27093644a081bcb61164210030505640082e0900a04206d8516f4138a28c49fa4b08098106003a3c6951da042461652162616864c2220100471b0298ac20400082206f30c0c00014808e0c30a10024294d60351378258c540368e91013503604040354014804ba2540420b06545cf440a110a05695cdc0a7cc7211a7c8482245e0d8106438a136042208804b8887b0000034f41200a380c94890c06132016392c9d42315240f9108c0010460a8845682a75804830ed043588204808806000d1f9e500102e0021300ca4e0b0405131710b6632088a87460386e0d1e8e05229c4a8012ae80404048403524402d60606041a092c821606c2d82de6c58ca4912af024583788051440021069408104c160cf08405608e204c2010ce0008848c1a1a03e80b5a0ac2c4f4c321812400410651d708b0233090e841204b4d860d8bd2207a4041ba3604c58041a0a024006122c48800a157a31a382e502c20c879805cb408100df8197a05668c12200c36c8528848920f4491040e90b0320d80468390281e48936d9092716290c5802655d2020e4132087000904208e204a2990d10590115136086446bf1842079420a94e60551440944d1d004d4182ea854f2b16d1c112202a1044b8a9441887404c03a1821582a8031180a917580800003806100ed200862022209083054489848cabd201841041021a83d223042ef10804e8b2140a64102b220322880509f0ca21ac28af084eae3866420018b602a9147064b1c21296ada25c600e78216652c00930da485d604260052404584911c58b0074105292cd508230213750c052c64088c2c4a9921480d01c51a292c21158caaa32f07c48d0d0e090432d6b8e2c43510f90bdc249cdc5284ca0ba1ced5a1181131910dd7401040522000a800820c00e86437880a83a3cb23f0040dcc3105cc9a2293af20516082030498c00888082802902200541c2042224e6c848a01ea528864012b22802126012400858a6985ae248bc2d450400c89a442c4941464001ca944981010880622c1608a64c2c920ac3085a248004c407886240490482200395c08019ca501292480040221c591050940e300ae0132
def cx9l : Nat := 0x624689041a0592304017989c30180c0021140e40a810c14114244240443384a22a0a40418388596b931465a504c902841580f801304509640621dc8e640810109b46c5d810a028426625021025510584119604c301012333841800ab62d2888052f9409043a4480108810788a0213a41bc1029000c288888ac56133201a0481643a18892234a2056b62100e0c0c1a404044468664098888a281e02528064b26a9b702981900e13716ac420454f82048910c26182585608520384034aaeaa031e0150900023c0558a0f0059929a05201a21a2c0221d44d2081c0502481502e0600c580c928222517092000b05a96e03402d54a100c1238a9862420020664e5ad00a210a03600d11cda06294d40a400032a0446988a2620f1ab808b89821820e33242210465802a32ba4673a40ab82048a454806cad8500660a8001de76299a20be248280a45850046804c10d09516100f0008202d90a32401ae5c27378103498c08078c01c4d1a8a34b40fe00c25a0200d468c684958250060fe5110c0be4809808e669292e572b629007a2c2ca0c748c6110080108030f317d0002420008462490140031203ac3c70a03cd008d0e8a0c6062982100387c89c10435b03c392a88a4b2808d601a00c40005a8021a0709070720d83063688ea0c1ea6fea8c302dc8d4a0255ac88ba343d380329a009b10a0358c012924094c809402b12a45798a6812054b80504b00191581faca56109dbf1020520918008e0b0a3d458400d008c4666342510c340552b9a4a041df6ab9c910b419212748e4220230b484452301001840da10d36022124c22503d049034898f40c05584218e478704c7003102c0010031b6891c5a2024b11214220260950d000441b21482213922892421e402424560014c049a00c6c2c1d40185f0625c1d84092124625ed40d5e048851640004a4490841cb25a421c47103492881b184574c0d8050004221223672102939b0c89d8c00284d8c0424d1f0c94db3101a8c08015b8056bcf1942888442a49e18304a045acc4005112a0004160aa7447a8c028251b0c1c91000a284840a28880801430115664d9bc820411543182c8082600d09712319888110f12061d2695e03d46221b000131488396c126400800806f02a921d2c8121
def cx9h : Nat := 0x1c30163ae192458a88c0020086c3e23150ea602946c52e02c28a013730405b4580a524843065249040498a5082343c390a1b04f048b2609a4100021113452ae160393a00ec5187b999da54ec082098310e293b34780c08c4538762100400347580062303b44a1748222e9850155a04b2018082f343d0666340208cc5dc159261144e310c04809d0948569807010a595b99b012988f667365c400408808830d80448ec24a0700808690100c92b0056a16c3101671a729a5217c3b303111119801968e6e090c05824160fa84410060856456183d0582280153c392013740540f95d0a3710039d528852179f4925200dc3240a8163d00c045020809150719010009601464209a7084120f15082a41a9b08017290242488970a503a506014a21704c9948a0a187f810004180010a002cc36508b6e02026a9c99047836200884405941c37c7a01810e6991eb286080aa1cbc0441253506654490a4123884022082223d7f041dc092e5750100901400984442b2a8038592835a9f9400a84f1f4120360300002120180149c2648513131d2095014c031e43274600e80bf993d2997191225e214020d850c0831f0121660d171931d1060d257c182303a030848c04405575005713012205e30a0e2078120083490485020841013015d1e14100002c25016020290a514701400285641659e4464064830d84241c2226420544e0512824105001a9040a700fd24c86a002101442200049481d2a02d21c4d4c02a7b662765288110a18671c38a8006411eba209546026140824010b703d875410b1820ccdcd3e380018c208d590411950740ba4b4b54002d382031c2211008e218dece7d3478d2c80146c201ca8248c10bc8559e22e0798a24014b70824450661bd609953d2801a2a140418b312114287418038980e003b41e580c012bf2010a31aa0a1a0a11a4158210c0111a0180c8a206300a192021906c819db4ca1c40882a168247060221b152802139c90c0e30224045c030f6020072214102215672384500081850082a520b53068053c0b89d4180100638d2ca6052020c85d000902001662b42c08aea001a20400d998029c2681577d12d0248a808667662c0a0e962414806029904843b62c82204402259a0d09e5390ec04100d000c4
def cx10l : Nat := 0x104b1e0262bf2604aa27b2058010421830310d1603ce1281401409992a208853d4c340d1038df201c299ba29908a39080823291842aa900d84060112379940f0fa001910018480a69618c152460070e18848808047cc1666441f448fc1825a809c2011b85484000008cd13406c0534065840aaed4a044c93a4209e5202a4007002212d6000304729415d334b44547434517826812026b96e5a0a8163602628056211132e09430104a864e04d18eb6004c01000214446308141026b62a11488a1d6429452120b80008380cadc020002008283902a880284988a0c8b5c820c19009504a3e04a602200450058a2c6e41a39120928086c9ac089485047ae8000a28f430a0d7c92010390d22ae32081148156c04a468201067400408c441248224a2c68220191a010901004210f31c266068532306a22045000a198408a84e2000341a5280003d3830044725211340b4484b83c0c1f61b84e0f4e1800203402646801422434009c20d018009c1aa0361a684c90565202960ecc6a824f7a41001300291c908d80b5904bb0124820c036810ca16003162406481e17d611552c8230bba00f0a24d953e41654aeb8a8784114780605723a0290c80a184e7169d782a516b07a050f0e7012624842b80a168136aa040199710b496140ef6b50a32b84002a180084908145901284321c81a81d0005890023460eb72a22213282821601892206a82f0832a2a01789038508703b80400a134922241471b4320b608316118051ad30645340b6004d4d28180181212268c953840914043608128309083034cc0e017230b21ee098a250808a10464a30b8900511c0202c9c146d9c59c16705200297a80981324e020a452e548a090871e4a2d5f0843472101009a90a0cc8920569c00010200c956b007001c4001916511e4809043256230c14803023414a100c470d6065b37d0809898068001c5cb83258b009022e9080d606304162b45200106310000860c82a42a270d04843180ac4216a803800ba21a0a24e0150a10c0189800813f6070149a3f45a0909510367108270125814239009a8a0408284029080915b9a4404c1244019402a62a99c752971e06c102004da8009c0a500b042cc370632886888a421c9406488a30cf402028028b23140410
def cx10h : Nat := 0x213461fd9440416a011040f832a2b544468280091c11c8409a8bf22210da2004033c0000b84209940120010661250040f284d6a5891064b220206601c02035010068e4ef9260264969261aa939d2800e218056653003c198ab0011200475207f43018c0001194d477112c01511508859a29e4010a159022c115c4100e8085f8df0d4900926c790560aa2cc84802a03cb8c80093c48984400207556888f489412898c0c902224cc4010931810c714168807822f940bb8c2120e0990955803505c29942a81c9d43ba8087f1122817f35b1444048c4434c72214531642045e2a6046091440a941c14ec0a82a449300ba1c04ce4568010653b403621084036d10400386190024c74700628410c55744a000034258831de9802d39d40032014153093838dc80e478e2c46991a50463c998940c14594d41ba3b4464611041b09d858b642d68194282c5c03052d440310a872068261c08e068170b0452e4cc104091156ad80c2a700800862f522c01bc98410220409a84541b03280648085023b406e0600017017404bb0452580ca2f8846934c8bc400486133402808ae2a812107401fc0d15206a40128a111061304bce107f91a8984454203448411860228414ae004803ab0e184ad8407880680806e88103052208cd4821a8210148f00c04056d1e629186b76084f09284d621c0040c37a64c88031a048851ddac84c5c209e3695311410c009040ec8325470e004c4113461e4a005190a06428cb013280866478c02ca10048508f79212d083a2468c5491100010302a898184a8443647024b01a1b2888d48e11d0741036d052d90b4cf00646ac00fd95003aa9061a6261852535520011264cd0098f58a40aa00c2c3861801220369800c244b844025a0020d62000806e49c714290b08b262893e2688e0191a64904885890cb1b4e9834856e5118f08912000240340020010b02a0444c86450444c1203e01918c8c804924300d88875a67070140ad598008b73ca1640a0e951241304400095920d88f0273643414f20801c8ce840c022072e402b000c35488248423104ec656181a503819045c0a844129923e0934c2ae5118526388d0840d80e69e722022602c427545b512c02945538217514e3425093200e103dca57395458a09bec
def cx11l : Nat := 0x69fe81b811ea11e071603b65e8858200290ac280a3a5401a4da407c087c39620468c7a18ab12d005615301900114a414c12c272b46b0480d004a448849202e1986062695046a6a0042492580229a010ec18142006933cc3815022841099e64928964e8486709112005a1830d07a41ca02cb242a8909ed42b9895951a5093e8482e59089282480be6860d24520f146806158601e9000417be5f2530200830cb66af408386008220000c12d23880e890ce7006063c046106e2201513e40211200ae0a180a9ec240100301140d40184084440800030320747131502932a040085709540590921ba01864a4d440181802840d3184070260a4d2ea8008004c2d0847070648a1dd049c22162b4814272140080e021805d50443820edc4402d45d94f8986405629410886544e204ac14c9c0d27002390012ad3e29c506409220f691ce29c48d678080609a846620989d04002904021020162660e1420e1d0c8181829d14384d83a0944d06b1f8aa4a031200700b41060402152ad0244b6962020c5654a403ac01400ec0919026c910004d921bd4a859888008803111b06900001404042410882ae14012280b2405130ea41090001c948702d74505300ac1d2008a0c1d904c0823a9090a02a39470c08182692d6351211160026489f2f810314001132a235a080670441008100524120a13aa066003106446723285108020a10801d85011f004860e0c00bc58688810c88144829514120b090000721a407b18a515223b9100c040520702a0a0757c48870e02486d909e648102383f4385106242cb28c43ac3cb2259be64b10209a306950209490228280764541002b20e0849aa84c1404a840500403401a1c429c03f412235d4a106320a08100901018830b92083561041a0041b402cac50e41308d000682a3000a004045e80b9a541a8223f818210a8a006406245e8d1c016a13d4818170a0e8400110e516200015b482179498811410c1002d26896d459c01641a006830a41048aa0648706c0b90d3840494244b046eec410250c113d86754304888409a00021196a00809d183c142d660db102824a5258bf859ea1437bdaca083f962a022260a15792dc090d0e30834903200360542429b44a044084691a400ca1c3308448154c1cf7e1
def cx11h : Nat := 0x160024470a00440d0c9f040a11526857d064217b0c5abf842052400b681c68da290005a754cc21d002840022e84a50230c021044110c81c20e109025904411c44039184a2104015304b2423c4064c0c02c4881a5828c3246e025c0b410011a4940911415808088c2ca5c0442281a831d9305b1430f012150034a02e08d680125d0a2850d5c015011497013ac00288091e238bc14664108402000860931093400101e5c38776dc6cf23a004c3080344300b415803980af909c54ac41b28a297b40b1c500402c910f4c7483003886096aa1903818400e8a02068d06c0108097081083126565440186814a0816a602d00120041138f49d5009045a12fd81826188f8a1b45602b14195295082c190caafa610fdc4b2201b1c108022084428a04301248afa854048650aa115c25301000625856d40c1ec5080423a988b61050904000002201046448e410209df0662f89782c2ac021a48508a009c9000c32e30284242021254086990f144064534e4013a0700a82802b1c241240304168120f208830024501424f1064c464114e5a3b029440b1126532f7777002e4696cfa0ab6321038041d11c00ed14248b7a40104b466d06612038e408a0180a00302cde4190a20001930844e0c1655020030c787082801c8a5c0097880a560004e0402cb22015802107990e1860f2e2aa99e0810441c10d3406123805404a85199c4ae7b8022ec205f15891d37040218261a9235abb05228bcc10c693f30045300400186a8c444cb93e070d303857168083b030f11d248009009b38a8c7003800a88c9d24d00b410c245484011808bdd44811483d948640c383880a82e7a404c1a220514200bba1197046a288da1800c41e00209d40081810850496464268de438844893c80ed08054a2415d312a112a44502548541c4a40478faa0550210844094800208ce4404f82a1c00030a2b81144010a20840903958e6108c100c3680968a8600358ab01268740000480b000480361c3958f40451144c084870164642c1bd32951945991129801230c000788294d23702304c454c8290734e42a1c1aad001f04a0c6584a822401a204608842400a5804055b8089c50204d2236d2c0c62426981a489503d0840395191c3990e496304e0c8d6b818211a0000a
def cx12l : Nat := 0x12864ac00526e084134560004c1040026534e68500733a21201d780f0024001880a482a016808316ae9602445442243c0d55125400302913700bd8026fc0a1a24aa343fe44a4c000039d0128c31939024a31ca68ecc000808300878021cd88400cc54bc32082872c5099d875201400385200ff0188134c01498271080658aab6054004bb2890c501040824090d2c12214a1a600c8a98cd226498c08ce44c2c2c91100246809221118024150c288201015558100c292a3190a440154d548514c00a208222fb2d70265d12d11f4682620ca97924f9d24b45eba910cde01452440a37502e50a0968422c08003888de41c1008c04a03225328409700ad29060b94b2021202a98a91244066305d801a003806e0b3f26238544312800e1008005430953f1a6064000b2ac8c4241c8e4b5088013dc54246028b14501061124108a5032800119c260010b712b108800f00466160300c04066601001d2286c65a4887a180012e61a04b8c01a01a91820909d5962ac28190a58e5a4228040a4249004190c140002820660546f00207554425819c26fa78508c8e63890312019853242109cfc1a24240e018829252d80056000786c00348aa0318e9040e0c861a9248805c3134506000012d431922582814108999b0cca01e1cca8caf4400b850416235e1558006aa68c86f13202a2a150095c189e08614280b711d010392680c0e5b081440eea75eab400603274226e3f173240187404a04400850b0a5003824887204435d20a7864c2489604151081083b43664202c9c0a0c0981f80901404048180889986592159e0067107081214c47a840e036beb6036270301a21e685a5c014062cc02701a445410220110d04d026808021888846b858b2b08f0604b102550d8d0d209832033a13ac26a80020470164d62151aad81223246444fdbcbc540808104a2c05057e015594403ab007e988096a0b400806151c99082815d6c1800102a0756a3468c0870b029108b6130c375838870020208468f30018cd253268407880a1021d81648834426a34354010ac4cd0040481024088430cc1745cbe54092c44003136099e2220088620122c357021e1c040b9c3803340344899d3dc90053d02014004a03a5c0ba424241d044889146882961a5680294
def cx12h : Nat := 0x78041b22d91c4b48a286c8320302c91888015ac80801c2dd6205b0b85297210f49445b282e20290000bc1bab300ac37282cc2ab703942c8b6006fd103d480cb010ac011a1206015840da8334028061b0ca0090021e5a2c08c4602ddc1056a832382020d43d08800f02040209c3cf038dc900347604a126a2588ea3e8210140f015ea445222201e4a4613f2d282848614a48a3274421254984015611ab081916862b52912254c0a3218c0d0470028ae2026c732d2d10c42489a2a2000122a11e5d050c004d00d1102600a80a00919e040040b022894821410c602008a293310c82f91874f295088332e58327018838d3517b420548c16b428e612862094214c6cedb5026102823d1147a24ec47647500a4800814529b82c1fd0a6e774a0462200018d118df404211b92a331102b4560402215b99004a102459a81a6e2080492a7e8229861c748c444222d701b199e1440311989804c93c255213805b20014209a80800d3033804780601c6466200101384a66507125b942f210ad10752c043eb8a7130a90f2b106b8982830ca7e02c805022d310010524848bc608441167220321195ba11834d482805cba9a230012c04255458c610daa08278c5211734a00c832594f5d6c288e6c48290e806340240004300613123501182462d2888ca12801ae8541236000c448590e00122280401782bd4a08602602c418743612042801e0050a0501948188008000c0e8c894838a0249221912d441a3305437305ebb822d65049b1027612102af3c9044a48105cd103d561f63202e228250217e67746001864a201689080042ac4218855b90c010101ac0c8cc665d2117a40298829931810641bb08671986ed23223c80f70802017a8070008492059d806f020e240a04a2088b444e4104052a84eb09e012016a25121804400919b000003aa86a3e7b540d02001ec2a6a24c141781055120430bf504940c020d717a828327528750e82904b17335830714a154848e088a38470cccb9e4005009e0020c881072c030d08c820060b15402190c3082946129025f0124a5c3a6704a03a0382008ba68001fd488850615844a001180491ca845212073b023c568438c2b66604006878c0398681c05b0420e408999980a3357443074c6180083592b
def ct0l : Nat := 0x66110d012f40b40e0111487a0d2380024400d2915022c261b110444af0508826a18302c8410218011824036019964a4aece81d176111ad08620970281110d202da05c25a2c810689f08011431162e4014ce440a84089934c0899c1a8f044233ca300034b602705b61688ec790430806a40cd001286b7c006f5202f2880021453110f3462201cc40c16e591a6900ba2058acf0bd622446930420315460a063223d120848024aa92b4d0230160d81082884a513de60a40430713a0f0704883436fa821108118a7428042b1d18120c4163289deae2dc1f3c20004232a5fc6210c53f259ea031b882892f05860024e01000050071f544d0c8432041e005074080b0093a600d075a00cf1b06005bf393435a0ce1803052d1338520a040b142c49a08168484ca2000891013511016816d90ebf8304c50706660a108a80285a05520041804a5cc1e9f0008300c4f40e421712c8009d4cd183ac300e45824e56502b679186f0521630830e604500016098098841c491c04608010c098114052060240da45c2c1248a40a1d1500322329020a620c42724022a440a791011ad910110712a6091613e15c160509c0614407100400fd14659f82c80200111e4f0206d49ca8324a1cc0580120203c1841ca2ee673602b4183212c62c203081e0111404b280919d802348e90448920020d30c08b88011230f8945ae4889060ce0cc80ec0c22ac82309282bb351854022851d48214270500890491350a5b124e064a6b145a769332140083172304a20370b0a5c0613d084040f1a804086c26c07251c8880202c48105083018c27e8a151035c6261303ca0c08223c2d88c444f22604882d4514ac63041880262521602c0093006063a15c24318327101f0800750479fc24c3d3932194b8cca68320a1534519401800605e8886140ee585340809220200811a9303214e312853a98042300590a4d00c010080e829224a40ca4644c114041032cc53285c986fd820a81a28114651620683d50506044831da6390911540a2110540062321305000e007f306216505028921216415003ccc08a49942e8c2910090b20469e1141450c6aed1422ee1d6ed11009c217884340ed8045c2842e429894416480009ae02a04c9ce4910124907844d4152243888240
def ct0h : Nat := 0x82c4042508748f0942495014090322131d0010227980c9e0c2b12b1040c2649547cb1330ac9274cc7095c9ce408b405131440c89ae612d690508593264128ec043838a4906858760f7c68b0aa1d0a188013a104b6360800d7063e45092b48821487f0a00558ba49695612846a48240030229cc07048095908dbd0863331a9ac88e04b9505e32ab0810a6e000ea011ca6100f40990121246b4b42a10c46944d40a9763759b042c0b0348869027c5455115a042013122a0b0085705818420a8804196411683102945b40e000a091ac000742001d01600196ab8cc0420215ee2ac098000f4a467d0080da196248050a35b8540c00092c03888f2a125230827205e64106b08004c63064a0f124042488a4720e6c4ca508cc1013571640992a01e789026b000e0f02ab6ca24a404a126d0407cd81260010991486432c72402a402aa20a0020e1404e2242d3309a1bd600433f020902e5c4282c0a2251009a8508808680e8501874051993891aa850592513828682329418af3f06689ba1c969ae051a103e4a11b34c0e844c8408224818c03a000a8c10bbf08485ea500c744c8a41072e8a0020001d8861f1a28f0ab829e000b0a000401e0e686e02024300a41108c952101859c9c1c83e1822180090c04442a4852c11120dc1260dcce211045502404618011658126d7653245120003124c820242241854029d31c130002d24c4048c90d5440ca81892515a62a7cc148508c062a2602f5804831c08594ca01892c0ceb22488014580ca488075a051a80b3b2940c15d0c582092a890e0313945d191068b50be2190174c0e60039108c242120a65540927739bb00c1d8528022eb130853a44618d2869210e744ba8c140082430c349844a007e188d0040280280c048c6a43021910dd1ea01a6412c58592a053716040126040b56488b4d06a8160941e310606081003b48da26f122ee0029b4c0714dca50f05380226401b2cc933a0d3a24700005d4224536aa90a19e12c2ae8a011a64c24086e444abd592eb026e1d05e04837d12000421809078fc225c5603ea0301135252601104142ec16805c19010e360a219512e3dc1082000a220020000794ac1032800d73d1b52068ae9b7fd3211341c310008629c0060878b092281b876142e
def ct1l : Nat := 0x3402200853400011482a0d723905053139001058c509043049007820248111103030a0506c8f5241ea83082488e048109a83085c4212ce51570445d239241a8d017804204f5008292f44a891914230841b08341433ce04cf059330ed84b0a054924021808085208815015aa20a01c1c9c285404aa20ae0444c4a046eb08a091528c548966193e7c2410048234e0c046103f7c240848494163b23660841292408a4369604a117a2a4083e1822c73e002d4268120333cb31140418e064bfa82320e00dd540d99301b2bc0441931408000a100048e2829b0d1277020a38220c0b200a86c4313812cc001384e81c91070f41c2135ac800ec040500f1640a5876c155960380110a3c39401407d21d4643455b22a2044001409921031124820203dc34882a0c099a502e423164c4003461a4113044b2140d1a8c611c8c81022117040c401032504d0e8a524896309225dcd06072a04b881c8887584146422f0904231164e6490120813221e88501211f2408e21030311214ba1808002bb0cc210d306550529b0e2100ca0038125132c4b16a18528c130064cc100a04e8030a2b01b9040420288040948097c80b840ec6b460778130391a1060c28a81314591045588760c101e10641b81a2310c320882602a645b8d0020083a30da009cc08a08a33f0c94040418da8c0214c2d924090c1065914691082040044c584001841448c1281a453662015480916000e1c2707261342006f8c000408a0180084a01a489874491f82106621d7a9474ad081032802204a0f9344808060a7811862490d00a65402d0508d02a004ce383422094cc002054947b23092800360a992e0213b2424a0a1209a0288f5a3a26393979016e0ad221390a606c4923729bac18020006c014812a038589900ea73ac89894109060a91a45946820700b2110092867004b109a00d02021ee1c402090226110d10200207b64d840253a8a0c4b64c4040459a418f83d185141b0a031044e05404317c03b205310edea002a36047a41580000581706c1b2009101ca02009855649c490aec470c304a210151906e8cc15a0504022486a0321a010476850401110016091021e20da74052360a9bf0602cac04b0d1100012c3c18408682444c804812aaab05c5760ac729811
def ct1h : Nat := 0x40a4d0d66883e9ea891c5520880caaa004660c82338b6f94316cb859c813e446e024101a3027080a605746319660a128b255853233da830042829000406d88010fc80a15b20a195145033116c6cb5c25104b7086b0031c8302a6c0b126b4d430a0089507546604b7382cca004b1a42a00147a3a910d040722a211d1000f3076e8401211001a48001c1afaa01400e040067808099c43206aa1c00c81200a1059f3194141db54605408820047d138c03ed0a5170134c420caabe88310134002981a046220b60048504403808008e233d3f4cb1b85057c448088003cc0010891a0d6b5311a8ac68923de285005002870701c3100a5371e127360020e98b526012aa860a044442042469a4a6809e098ac20a45d400a99168e264ef4c28b296d6821c24784a04624a1112c48933b8e0a040b22c391080972442180426232cd4868cac3914f84a332a110212260492008232093040394430312188630808010f463986a10091258c770888c14627e4420d2740ccacb0c0c4941c232aac40532de50c510240800a0c84214ddc7a18c8c190610248550e84d81008bc581055410d40800885b43156b932915403084125019000c006a0a4480ec9b04445e08a00c79880001f0e740071b402e4cc283cc751c05041b0032b056e3c00705b3401745a010408168c108422473544a3804d932302100020002e1069f102181aa904be3273e002180c98d442867660a44183105808c8082690129569f74003c24908c0852780348024cd090e28020084210a8854cdcb213068ab45600d103cc70924628609824d290460b91a01200380d1c4b335f95a12284dc640541810146c19128480c35510d30188740a505d942c0803e9045081e80b08781a60804441345bdeb892b6858005028062d5048c015444ae4070e0680a80b94588610148862921090a042244408449000229ccb404118e12ae479d18481073d82810032001019a9b0804a400602e68a24074c8869114238b4082304c0a8c510150a10c8480518214ff804e0580a08426e32209d862780006380f500a8a385040652246090630000a8131c18680280402422015a82a8a8878012c9d0048218082008f460080fc340c142048d8bad3018430205d01900437a04400f2188865189054c
def ct2l : Nat := 0xc10602714c9083427097465c47a8140086008726c00b0492d0d28a056a4831b8860e04d2621184201280110418a406c2f8dc3700b495098cc8b7c22322525027659e518038721aa08028a650b52884b058004585a18602803c9c1c0e409c1829c2602a3230ca311eae85070be162006b582201a038d66288ac60200606a865a62ad30186ce4a0041661a2805db8450108d1e9252002984048785000868512949402910009014380214c05e02e460b2062a13205c88185b952114244128020927040b80410546414822051611ac539725493a01869006baaf2039e2e023004210141d408114105200910701a6f56983ea70400074cac564840c0c391d223cae9d00098900a066e28002a1348ddc00ab13d40c23204b58c03941440b3f0200190126e20c184482308027240a81b90e08522104804013a004122d40122000079d0040250a10750a402516c4127e31d1d07b109901470bac0a55a4c04c35a500e26210039b09201362219cb404ee04598105890ac50388100a4c8b513804807b0012b486ea9c632345b3020105d002080001861029467232064a50298505480a1040d040010242be84062500318916423504c4c768300c85163b0f809ba0408e504282cd0803007870668005d398e6c630b45c390ab703a8c6829470024515044d801cfa907413cae08028126523d001950a2aa500244a01a60625b43c122ac40c2b902828a2354b004a800406b844e2c41b2d4202404156a38c3820865866e01a2ca1388314d8849012128308794bcc310c803305086dcb806441508002020488169002c03190300239f00d804e8411226d0683a248780d558800e416034128800e221444cf48121240e1e07a016d84163842918818821080950200394540110255cae88410ea41280510c602844209f1e4440508462132c06249022091048c70a0c2b4ed3021017d0da44c462154201843894201815a0f40e92564023d0c1a29805d426316a0110c31480c815280001591a629011ca43860e08c081d9c42601a14500e5ad042406d9552652269b316948e0001c091600085141854191864c700422b5401ac34052908218222a3f801104a2182640da2224b411ec11c10404668659856aa77e00250aa48278d879016422803104109
def ct2h : Nat := 0x53e080584304b70a108489880304060f409fa301129b422650c09453a11b6024168d1282919060b422074e8428419082901220084020846313248295c4d290b880a402c2d41048453145358054885794ea528327a0250155083028350b72282c03015c5c08a148ae1100270b41e15bb9405c18416c20998510388444171171a5150203659212134329124c0002023a5e640e124099d52322858022a30172c00328d106ca2202a8279e128a0cd18000d084108480274c280009429829ac78d66c8baf0059c48a19a25d57848aa4088204084c4ac102ae040101640151f88388d472362a156ea6fa8212ab8ae410a0224058f2e39002500822832820000140150002c6434111e1105726c500a50005744ac00d14c81a48731c69ab20400f82b822c000532810a24843f084930160271f60d147150bf285c5269028ce8489680421cb10854cc8a61821a2122a180c60c2a802666f4b0941001a8502b838a5a5401906878202606409c0c01419111c8227aea30252a10224a6093148cc2d017846869091911628494ba0080f6e028c9b4ddd600eb5009050d5110005462c21785893209256c3d300178d042fe0432888408e2182897cf604ac140103d44401241803429208534040480017f4004241008824203c6a40894042941298529a020aaa051e300428ac8351f07c56c0a8000824a51c4005348911a19484848c2a4051b01d0299696558a14fab43cca7846b0191280c0bc193cb6800073831078241801a581084004090778672504447584b0304ed06544ea7082343f189e2731d1b4a244a122993bcc62c47d460972411060025d9251641936842020664808e0b82a0133500c430310318da4b70a07807c804069442d6c252014c8400a445f4430a0205002350028c1059cc2800029b1331c300a09b81a66910e440804b0d8860c78338f5f14491281ca80827202b198568993a528001910282150a314980155c283e54014023c14c15ecae2840790102c2d8c682c10468c035a071e0603a68003208be4a3a851802899351022a180c9860c0163217502106a9cc1388845a9a2821100ba9840837443037240011e3c4d4401f2461416441bf21508a4aa612ee24595a1971262284100085c0a11b3585078410090c2602fa0b6
def ct3l : Nat := 0x11938213ac3621b06dc188114220950994012ed002151214f2b943601213f70180910813b21120428009b40aa3b0268c04ce8680a0680c42e099dd7410880a08444064a566943425dad8f0cd5415c4424f01d45d3081622930d00000108993253552526f4d205101e093c69101b0350e490024168518a40788485d8b09e8a0441a232900d140242c00e10087203e422b820c160794302a8110e48081e0d0462810df4040a84c2832a19ad00d911d832a0412483ca12c01663305203c04005c114b181480922e114659a613c4c5924956eaca500c180d4b1616d94f1702495228846b640380b031840a8330b7d998f2617180c55811482819348cbff2dc689d1205a2f8140a58af292852952e01b87f024c4ec024194156050b46c60006dfd18af9d80810c045863a10042d8a0ec404c4e2008ec8000610c1d6821090785800498462222382d5624e3cce0161b4c12d0092f817137e064dc10044108e088006830580362049064282c2191a053a0d29a44f168063827fa364498730b893a4648808e30943800248068f8ba099609182299e60e4a4e508aeb8a802e015023cca24b00881f8ad19003505361ada8048730049104ccb2317388185804595acbb889e48062042a0a467977a5a984114c95350c2262c8a315201bbd50a798ce1c092a105298e1530a88e1403ce248112aa0a50004c00a2040b808b18a0048048205f049c103cc20e1baaee093702200e483240b10041c240b084c0cd4420034c044572510028b28828ad7ac2100e417021441440908a49042a04025011292c0b10024535f43d044004943360d099ea0c001404a45c9565c002080a499c84058094012078a4c2e43848ccc189661800fa202364383000ba281610105a430b4832a10889146440a5420ac02a6e617d461b90920bea003908624710801160250b144b1908b920c22a331429408120040026a408a2052592309080046ba2c164a63600459948244140c308c06d888e15b1ce18044746445a06735602690595500420d79116000fa955088095520a0a02c00bc8114bec7812880a0124825c1db8fcc985850c422942842b200e8cd824f168044908432188b63054465060629014104041c00a27156d6e234206032502298a90051020849591259
def ct3h : Nat := 0x464868844080dc43803250823c4920e26320502ae5e2e5820d04a0874480081e350a644c0cecde34636243e050468962b011683a5814f23807240202ad21b092819318088921091a00220c1221803b15b0f0022245221cc0c4008f2e2a60048208a4859022930e6a020c010cba0288718263d2405a8459382034a220021119b821d4d6e3083c99405704de00888015546560e0d04ac610422d18792c130bb9d687209c885783120848042e900a6220d1834804800c41229908428f439a12220e3007ca1044014a898240e41a0a4510010030a113e2f0202081003028840609d5711001d44d05864010300440224605148e522aa7e60401660862400c20822228e849034280a250d6d3800ad1ee00807520100dc2c2a00940f431214fe92028540004826f3f3a6101ad4892205118590b11f8111776504732213166228685e386128091c868081c80c011e49a4b3690ad440700e48191302afe93a62187490818501841dcb61800450422e0420030144930a0181808801c1a36404a4760500b700514963c657086a9300004601d62614421111b4002a6400517590040ad80119207416c0510068cc2e00844047d930c1b96a2821094a8033a206e802001045640826982011f0210208101072a4200a0231c90537008ad1e442a940640140765506ad4004a08572128a431c10c0001250376131d05e144164080032b0322d520b80300423050a05100c4c0fc9ec186cd2e06a78a099a4c5b1d32219ccc239a1289a6b7c70575814080290ea0b203441181b8213186c9d0122184c494c110e0489242010009a08220801e002600b331c1a90b832a1211c05414b00201725362961804403c0247a7121c40118341044b8c894148fb0557a04eaca420e410c90ae774e808b91a3c250cc090148029e00d2da4150d84f48d10c2382e8ac0b00034e2050006344480abd02462856aafc84ab611aa90498b23774214043290000192302225598e283c153b127330400a208000b838b805c088a89080a2282382520864c00f4000001654020981d544335034c6141101242605b6d3510160470200222aa29594a840d401a02204c30607489246a48a3340cca9a9a419000848e3159415e580480081d88430140205923461d841cf692a0e4a2
def ct4l : Nat := 0x3004480601661501263426129c3040c89089201502ab913f0a8c010040a0dc618032e8004d199b098143c2089d80d012645002432828023d08e3414060394729cb868803193e4280412a0046ca5117c600400948680457e1c02112201c040029cd20040300b585155074120a384320a0514413601a9219733d0a1a1d3846f51b8010541a7122a00c0600750069788ad620448e049624358c6423043114692006aa9a08860db3161a501a208c011202210001e3ce18d04c10440829d10a82042684145660e0483420b60108398a810109f6d15086c8d2d05d21cf2024802817c1662a40418fade9c0202b48004224d9a2033010f229108e8a8cae28c18589069cf00500c8811508083200aac3218864c8af93c404e8091a400a113811a010026147a248101c600a2181d400114b0d14637080022c31c004688957011210680810e813ce12082300aa84052d982c254182002abfa41400464348642c8ac08a44a0107e4680c47a258ac1b3001cbd130ab1057280c42888954171808000c005a1213803c21857c5891fca504a205420f105094921036832040f9939010221631502c05390498e71b18481e6089523008a40040730c56151098a4c168028a506241da24041280a00009805c665a85065c0971820000c4250c6000000a16f19ca24ca04252538010602461693614644c3e19e41baadc81021020c04240013bc87807e09638c068367a221ca016ae7e4b0ba2403a89f04009224892a7984c02caa5938010a416c103060c289a4a800688012e009828c9109186044861e80630f218a1052ac2131104f82202c7120b30390830004647f22301d0380449420c41a1d2445628c7e09083d191f8623400c10161281802dda01c80488002cce3108c6b91e180a0d19b368609648618c9d184ada4362184b000563806c6640b06848a15d02c02a071d05c210128710004ae84e099130485d2c381554c1091021461a522e588508029218a30805918ce48820418a0a52e468a2e540165a8b941190a0282281af800832114c8212400e83158f5a60343224100264c153a20286800805e903483610047f0524a44ba5083b0309002c40551c204451d0f028511a42170e081c800c021021031a4208000a8e26e04e4ca810410710135
def ct4h : Nat := 0x4ba102605089aa1a5189906d010d1c0628268168941040c065008015bf1602903cc4065ba00004344a040490403628e80985dd1042c644c015088a2401c29010205920cc6481a145a050a021308480204a895694867b201e175ec00d03bb6516329243d03908586a028ae4d4419c05038612a08d6521408482a100e046900a006bc280a1084514f288318091140444088e83403a09da4a3193cc28884a92cf3154607648204c41c08744df702260615a801e0c21e229000531f5062c512da3817b418812042100524146868205569c96012e8629142820829400c5006197881a9895843e7012160f150084acb941020ca0864105066d21200050941c7006202201a066241442e14004740430d6610902502c2a8b10504010a004838c1fe26186b041a5eb831a85162229144624c043108e6bad804601d01726a8e604e394630b136801cd71543f1503605060d2ca9830c011001b4015810c379150453040305ee080092d19051064244c0282028c700ef2817e19841268ae826b357c0b5a06ca044c2862882034a020003183005f0e1a66b0cca0840191b04480ce889c80227d2a2c2382218c424b6200b70200a3649979300c1a84240430320808845a9181a25cbf1e52f5ec21658a09825680020928879b11230984080a27405810c0319925715888045a487900a1441ea099341c409a4152024d9615834102436441501781528023b02400548a15be01181a09044ac446403a3328923080867325c11524457e30a290ae0b02384042414e856f6806661d304a90a10d1859c10c80809425a00d530600e790115680828b042c6814513293804c81604420a3235f1b01e04102044200f2c18282e050542c700928c0300680244a15613398d32006d5384240e3a5b28408168d40151e1042e02120000846b059589c658001a64f87825480152b9088e0321149e428cb47951530b0000081a250058a2b1cd246d03905a080037016dc646654c32a28431a2584344095ac00804102b9a9852462ea6d5c17142a00041741a4120849b0d0402840a0974ac843a5a99800044d91496d442802c811c8abb0000842489002a480b4d275009c00e3d62106200697a6a4080030f46312331460862c65b9f7e9d531401d902256efb238c3800
def ct5l : Nat := 0x68b51572846f440802e2851a8040133003601bb5a905588003037cd802100800030889c0863cc9c4816d46690811500492462501484b98295d8e6d40d6494b0641980c468508254220400998a886d13029b680c32a4487870100c8c204514e5dac04a8188b11d0861240b8a3b99dcce672218210005850502db2080105642090d0b61800080886309ed890530601dc04cc678e2924802462400e0222d13800164b14a294a305608c16b1cd0063122b47c86180018a98498648e007501101222f195010ab1ebe51282c6055cf571848223001cd784129113db035cb9024ab614288d18c1105441318b095402252d000a2a3ff9001200020849091a105053088c160ac0922a8b5a0205720921011a825167628da09b120301064424009a60ed5b839cccae8cc008038704301c4124126011f081246010cd008b3f81614000e722b82ca4952b00c1661811a71004a4031e32703f122533183c493271f3289d6d3512888cca89690a0e48c8881181219580e478ae0090f04538081106c464520b2e036a010314428079a0132b820439a80580527c167287451a58a0063418214106e0880000bc4b3a07d096698a580060584340098bb408c7f664cc2010a107344d629203905f712aa61164a20006b1105c1328ac210fc52205589ab4162288b42013400a08a5a90141687542252d5287490051402040c385065b470333000428010178000c21060013643476b052100b4a03015f980a684a818788c483d4606c63820100a1013d24c2008e04022025b93d1ac21820a13060f35e475260050362327220142b496c1121414012721062221274ab095c2e884e21260ba4c0e800024ca0a0e802132059218b4c285a63020a904183604995780c3045c692102041904c3f6032fc17e04f09709d80aa09a07d000a004218b03e6012810002c69b963ea02cb86b1940042ac030150c92821274085104302670a44500201817020098b271e20204b076df225cf01886a1a128ec1503602c808f0304ce04004310242e991228db87630808039009000d334f400864014c0bea4453802126f54dcb6000bf04029d4a798000b03b2040a42c48490565192381334a507090259a93943a01b1dc5a65e1110ec53e14f0ea21a10a004070ac8d40005
def ct5h : Nat := 0x50508c08d02109a46c00442e510ade4c8cc890008148801016ca803202cacf29754c43434518022137c00a916c0ee07916910dae0a2202750a02110b2213424a9886433885221c0a5cc9402474159280f1409772011305868eaf80201590e8182038954a7048604606d09431c0000000885de39e846a40b861248e084d21a18012c490501d3c3180a20046ca8e1f021b011980082933f808116e0bd5d0682a0c09080500818328972c90c10ad8844d4a81210373044221451361a680a6af6c98042832804e101ac918180a220888184c18fbc0201a84686420c80002251441ca5232c6322e013c8e242080ed4282c0a0050006340c04f8c19446c56bac84a22000603d64d0042591a085c6c0b8c02c0a18917046402c2c16b9221a9f611402844c2131511125520478d30202229be5148605349397c620d300401490846908dc41535b4ad06f0201200410a1c20afc61c48e40480ac0e4c1a6cc020480208048643650340410c41097201422441c6a660b8340c12b038a845740f13013a5a4814814e0046a1126024b0890246882441204088269054832408203e142070232d01b5783e7012040700a28861586ea990030bc9230033438008133cec818880b829d61cc43a0088111ac991c84c946afa348d7008c501ad56204410169944542944c0af0204a1016908488a8cac0053036a084aa593434788820b8e40c5619468eca0749c356f955448081014f852f702094e2a0676007a45678762b602801100469f8de14ee80513dd100db9551d042406538e38044051b040138851fb8c0044c884ea88014914684361acd09259894a40250e0a39111900e41104829158fad221a1e04cd201d80401082d6200829a50da4448e862086f102081040e5199c4c11009cc503a810b0320522191074460292008ba5a70b008a652863b1182020401ed1418444bb2b1517c76881003da883b700f1068186000a52da83886d762709821091fa080100c8210ba2590004c6126a9c9e9043006cd120a94a9c6b481126c11304589cc060000636e5100800b3b59aea917414b32059049102201017c3006b1c421006134749401a915ac283a4f8086450004c80a48a009a6404680016002025080826813a00a20c04cc1011ab170243203c558
def ct6l : Nat := 0x3179885c977494eb20005d110073be8495840067be2a42c03423c0c58fa100820248619305c620008258c430600a291940c009653d00026892125111a1e404a498480063042180804bb2013a20a1cc74d120180d90d12b89020967018cd2592cd002536285a4822804ca06970e75350a64004a1591d330f10900d4143f4602485030788ffd0063118412503a10100a0a3049ce878603f08b01120c606a11803a00c58394b21a323f02a2101c858470021808b2021902a8630c415101295e2f162784c5910c038c181820d1000214c811a13b0d311205cb884007b84031c0802b090a01062f19530800c028f10500a4b08279204d011c9a131851eb040b0065e0a5462c08b01a123c0129c32768908110c41590694b102802808e4441616cb901084081d11ba88192684b50be200eec2471248004256491b8861122188101f4c00c14008142334b42818441a01000e1b840a808c043e530713b211248a2c05908502014a5cb48410460c0801c5cd85b05a234049002e181c822190cd00e0012a31020e6471388480249f4886180d344865a1200464a223c8010ce838e79896242f8192a0ecc40c81c088080841a94180817b00870503a8889c209450f020221064a01160b2429440183b1c0e140b328925101240c10c22f20748000ec3038d048020220002e51041e2d010246058075e27113e802148821c32b049130020a156ecde4ab2071aa7aaa002d7000402528f3b2af0999513218aa714580468864c40d022295e9658222dc0089bb418760171b235d41d181ba802040c0c544124c402806d4e4121411b888ec43090c05c41547481025b16a4450c0404c503b1c78251394401725d8005b838d00c01a21055426231360410228f41c08420859d04023a1a188da6293a700e02866b846244d600b48a3044029449e242b3491c0a1e7810a08705c50008ec08d205502168c41c2c1f12c8a1705a012a6011e50f75c6214f52c090135d022964010900c842028d01342418103002ebc43c16882117ca0071c02b1471808002504f6e13587184439e0434323489000c040a088442140854870c159b42b19900401221807820c8b0482d08c204caacb62812c64e0247cd9358c2511ca6488f88014310a5818a88182c4c2b168
def ct6h : Nat := 0x66842820581680b6210104a224e7c0000532a2902900180ad20480c1e223046304151a08220fa111ba92483124b872190209737120a422d50172089aec642112b1007260184a08a787910057880960c030b2a4e66a0602ec03639e29006210186512c9104986a0330827930f120a08202159a3124880024cd0e809c2103403825b7a30806200294180240c5a7014e2300a482a40018217006347e44c09f144c1041fd003862052404008d5423e22a7b8cf5641105cce49c040ce12228f490004029d0781866d2c070a747180063754112c85884300a60600013937806a44a1d52d06025ac49c0648c90d7195408706e19012884d00048e1602800ae0049c09382114881d3e642a1adc39ec60c18874374c701a8241234cec06558311b2e008244b2430556042001220105b0a6019170125288993d72108a484450e641674c560113f180ce04ad8c90a45063be1668be1e45291331070c1a0000c01868270938a21021db0b50102534f18a2b2583810124ba59484b2b1c121600d484c308a074a550ef9709b02c70107c020b64946a28b020858d2e00010400440c3158110272083d02a015a111b603019351480bc460c3c0a844f6880100074200e620909130ce9831b260048a8499707c0e1e0a3b40c76c86c40be2cc09509f8b1d2f00c142229791a9124a00a80381925eec29c22182110e800548a2571c3884602c01cdc0a2803013101384558014c3000ad2b45a000c4d1062628408814184085b3117113b92615568101015cc22590004a8701988845082a62a304048c4282d223149003052302b10e9eb6a4736121420431a130aa00464180a042aa003a01127c0228058e8682468ca04d4003412dc1be09a0889c880889208b55108a38494d2a0022c0440164220892850a01001990621ca929f50a050920792a8604310c10621020048c0c3840320ba5114109300fca120023d3606031160aa1a4d416a218f000111c30a10001802214848942b647328de870b8895867abc6cd0403812075468001a68c1f9449803e667d2e001140a20c390c202042090320a812ca9462721dc156a178620a04904444730decda79818922099282230cb8155348d605110054b83020032988c1513530536c982a48182127a3d182c4c11
def ct7l : Nat := 0x2bbd9284ca6494503083421030381640506463e8c380806a213a589107a2618be300088e00988a0458d35a941330255402b2952310ab024909e8d3bad1a8f8142c364012576890689400c5200201d01288a9559190dc08051411148c6cf452b25bd999483af5578c859e690190f0100cc439820da201815467eb0106c8c03000a2a1a02882d1cc4b24160588d682190c4601212fb0872424200002040bf862b121105950c20586c453042400008a6a8b503400c2499208103415c014596f400e1344e00134627e34bca894c0a02220ac5c3211132c4941d15400c7d5c82531862a45389012026d92086bc39658053a0839bac26100449409153c8ce1eb40008ea83d4a890209140203c04410c42026af60e384819c618151884380944538928d882c8d158006182be0200e1082364184928ef57e064004d85c16c406210330b030b84ca320821c70c3888201020017018a8b484a8f609010cd6ac194352dc90c00249c843034848063b0cec182108c3c076082a0c5854a0d9d0a284800087a0c823a81475a493fbbc0d296d908400b8ca841440839b1ca812440000ca3164158728a2463200109ac0f152790075d05a083a66d114270012b44a96dd83a124060c089a1468b483c8988498c20658101130b09a8b80c4b8020140218d62dc452820013a29108711c0911de637d0656c6983bbb4708185f32249ad530105f0940b3214339be849218454a829300d38aaa28510e84665010e89dc091402a30a4e80943a82a42709605120b078446b4624099024a402f8144a222018180405b8022805680a641112081019a45b5640cca0c9bb0f08a0a950722088ae7c02ebc2d0180c0588864da00c46b817226bb48242225b6cc02a28701580422d0850e576b53506c0b4f015a93614a98f1cd291801f9014ca0fc3710d40b001c00ae301d40037d0bca59348d1802180e701b2800021680184371e04105e819939acf7a00ee6b009109cc4244a84400e0c45c17cada1a610d3375f0486e60459000c2c81893b8a23268094ec9201841808491246b8053c027880031162744039e8298905668001541180a48a76ccf1a2138726c811050c636014a6a0886001a5280800eb2e5e0bc2680270a68006153000510001c80580019e82e889
def ct7h : Nat := 0x14400c1b05816b2ec21c1c840402890d02009c1208093c059684844878180c700849a501bb6260a901082003808800a0a9480298c550c400701328052417062813499785081267130955208614a009894552202c2c22451a03cc6113920a0c08a422028245008043506110fc6b050bd322406cf0554e58a3980090a821334f9d4c021485510c3390d3a188160958e052b114c2504f700313008f411af0021d441a21a2a5256a180b0cd0da2ebd1191508209b23d2629462c488a026aa2102701201b0ac8821500cb0106430049809a02a288200082b026062a49302a139a0a4015a2c52d48c9822585801c08a070054482412802d1234200a80033161005f17050403452c836c93c102890af0805c100911c203863165a84479c49021006081206d3420a1898e1c00a9f11ed2c88b64b6c510a8149ac12048221119990a8400f4c428110cd0d400e2056254c29c688523010938000870a0822053e6b0a503041f79b405b42c85b2b10011122404e5103988a3859123014d2620016917eb084f024045c30a416404411252024960cc042441429f5c240303e40adb18110a1be068000401cdda854038048100f0800a20f644190209d0dae4480100203800c848f304416b904a00150041603c5881470c8e0a05404638053cf89442200920329011d840c66040a82d448000400692019674400a8476400c010000a056320c2294050bcc4002364621881444811245400932e514818086d13421f66ae54035813b2340390198440604080d008b049803106e5a483c0569b4480040a2722a471515ca85b41b4269a68a264984a8a3101d0440a0255b4609815c1341014804290802701a6178221f923102489d140a05081580931715c382a21da402000108094ac20927020e621280434020230c4002a00c2b20a01c0490294e242d0408fe032b0825411804820833d07608fc01394b4897f22140416801801a44c0110044f1010454c403009201410a3192223601121640a3044000d0781132208a03117e440060dcd15962130caa48e7d336451107a203bd014eac8218083bc213d2321011015a22e8594951882304058840c105e8b0a0101b025140271ba80ac7a6f104c020101990ed88405960a20b252887f005b019d260510076
def ct8l : Nat := 0x102da142d09a00082d2873e3260450126612b08b12c00b19014a4481894640c41442366492c0051000424403120a0c000727ec647230b2c44a11840c8230154b30488c0d8200412b52836728002b6195388f808a231519948002112051dace802410001046300a0112c00123011502368e5d290060385a8202007442e2c04a8803e0416a4222e39117464824a010e1209085816817494d52a3432ca7848329e58126074808166a00e9548a211012d22c30302b407340814273dc0001b012204aac140c37010a0ce90004492c320459c58a209a42e81040382a040840201089aa18688a915e4021b0100d0a603b8c51051a11554180c1067421106843114f0473005f5fb410b49ac12205844c165506c0eb9a901142a2a328152cc53000e9101232329168005f819311920a8cc1464189c000064f9019e0422108141adb8b618020388e7ba05204a412440d80804846c012585407b8118c8c4c4d000810192531c620b208056419a4d1a6c5cf2a214a70187ca1a58280a2920305666f6ccaa3c44a00e590002028a20acf09b2e10216bc048dd2a28528d45c840149a540003008391100c929467a51c50a808641887d5648521030d9020762100029437a090206e0100236c8925801515021d09d70d860d0013000418682054624315ca02ada207704806889962c38535d4a22d22618324142c0d088062a2c69030a902257031202ea48264428841020a02b2602a378e8804140c507471f19491e8434f717a5c0340a0bc5280d450f8988d0022850944983396c1b9206c08123414204175313a022b9246d44a0809420a950e04b81029a000084128000b2080010845a54a081d01e08e20311197540b1821458c000448930ed2b40404d40440000c8b26b840abb1d081008f9100001193c06530917c94833001cca9d240282a485c6a52901a591b04a818200204820eca0128c090056e0c5d0442b2160113f00134f63ca0f40e14b206d418227a4e0970121048e80c08d2201670436845c86814000a407161bb8210214900a0850003005517a416a243097b092180100702685341624c0809004508701418e27b09d440eac081a060049d3102c4082ab36456b218f21b6200202941e41e01a8000a3603ba0201a44180c7011b1e1f
def ct8h : Nat := 0x25404490200079f492c50814893b2140112d04504539100080302a547401981b229808992c253aeb792d80f82814a1c858c8038284c4453331242a03654422b4c68531104d731a008104185325c006228110776440c8c6086985c6958a25300c93aa94ce084014aee90d12cc26487c00600016f71c860119399300841d0734016c11329009511026e880a2515b260843454818000092b0a04c28d208314492025c40e0a743a1144006a220c8eb2d28004285500788b34a918c02a57204c50b3511ca3300020460045bb0060145282432558340a1118c8ec700f9379cd60162150512006201025c430c30211b0420ac380162a09c1d2ad1815eea9188ccb0b88c4220004b8108243a488a28312980501d0421298c18114881c0d1088281148a4d05040a9028005664842594402ca0102618db30b028c01088cc554b2404349226870500005389d910651142092c21211acd25a21000ca52502222d301a0808842015d40714290c6580e011a308444040b4500440040285d25e0ca111000011c3135ae0007d0158351601022001ce9e902ca00044c5096080212e6a402b5f548f1824c0b108209042210511139144202a193a1c68822d4b015c14e562c84402d311e6f8cc9270820668603860a2207071e0f10c77ea42168ba184a0c830c84205b0810560522219344842225850499e748be803c0c24e0950106c4910d5400f04cb510a65031c03b651954c0999808831619162100b8b0c080b0a1238208401219892050205612025074162c2d410e49821882124445103c26c8b8a440600cec09dd005a82b3196a62405200060034f825d671512c51de0d5146e45a002943162361630d88c8e408a84a1dcb812f36915281121491bda2aeb9ceb200440452340480d726a4002a18ce04428084d4e014104cc5800142123c7d5920000ad00c5a644031303005882743101f8903c0d7281e30263bc40a1b84801128008c21708f0a0405903e5108501608404651703c29300d9880c941628139582b735148a9044240f0000d54f40abe8400a28580814209280b4c0434c78c49320be84b1467058a012092222098492013d11100c50933940809c1a64110809a808e500e0011e8282b802c0cc44920408b0001ce60a0058106aa08000
def ct9l : Nat := 0x90e751626801c87401244c88027e99a8044d481caa02a804a404dae6090836b3309081990047019d809b31b1ca8001c23a0a0174c80316364088638c9021199188014797231004410202403470c40a0c4f1ca1b34420d81a2383882602c5861ab028729902d05e88abc88950ab4440090242884f481b158689c04040108091704062a021b8507084897363000a823d40881121088c134325ee108984081310183125044d8023223fc8c0289524083a81401343200000083a70803b2d18ade160001044c1208282c0229b882a857b12b421034504c0c44310454c4ba24410784006082f30092e22150075323100b101b09c4342850282aa00282fd8bdc1304314dc22a11880fc5ee47d998300d509010e25b0410e3642294074cc084221a2012602708082486b2483886ec040245116f810410b8222046008086086053492248d0201515900f1a552532a52265a43901b9065367538b6080214d018e01a6541104560081f93184010173670005d9f9a89111902bac08114d410c083a44010c562216490410604f30074d6302104614029cc950282dc90dc0288202a1e04c30a15d68242e830d0450190000564083663189214290083211f25d048040dd02ce28948408c08a01b4aee0d8302407108b0794d0c80b4154214504f48080850829985880c04164f880bc8173a2f187020ad1908e20003067b616dce121a266770807b4486448470b4c172c82d438001215e77c8563080a57400002904a806a14d88e40dd40c4891842884c44f91a80ca502c43e2190d12e3cac0444e68113051fa8a65080424d3858e09ca60b603c92696c58440081024a84128668a2627a0899c0531048300806a03900920e84dc5a46908434509e0c0012c060084852ad00718eb0c281c2000a4591293a49c0108569600670fe807aa4504983c5834f0a902271436508001409c121812cc0019ea0209e2930a31411000c615140e880db2a2b08101600b64a2b20008218c7511b0282be433023851484870084b957c204cc1142a688111b08a6150b5a1cdba22a03141084337251a9dd843990e0958a000af845420de1432100d040250c04ac826254410288d896562623031414d78647d574dd10e891009802802c2083018354469d994b66859204
def ct9h : Nat := 0x764082c1996083182f25bb177e401465499121521154416d949602409b680c040470954224f38e2206900c2461071b2014164a000074c21819e4598322956a002634210484002f0243411b94b86199111a0220000284122e4d0744399192860c043428106382f00675010308214ab9c34ad2c23a020c40278760a16b46713640b0f955d80458c0d28140814c34018c210324cc6b20084180a00001403b64487010eda5330384cd900112b966ad114817c0cc80c52f9e3c5c00361c4d02240181882edb9320e504c05900070853804ac4998641a223c2b8466aa32145c8b89813f5102d080301199809400c4421244400062a82c42d1791085048006001006380902dd5ac07603011a824474c20a3240100203ae304810120d0b315385161546192c8a264c85008b7412111c18138c6002cd9a9004c0c88f5183152952cb499a50f54c06a2c70218ac84d02dc1a43441e00d824008030820fca10b851ae088aaad9884c0c040e1baa8e0488f3fa04040102a40d1443d7a2a0b64141008930630914c8b271ce1b300ab80098c02821a2f12012aed1821210065434300002328e182096125118420b8c6660c1818354888c70d43964b440860920da6483006121906229733720be49511b02844968845030292b36348a8b92b07800196a7a15c26783753aa60a042342500c050e1811812466509dc78a00412122140c401980e41040b38103304082c8004d09c2b2cd2808804204a4b020aa93416a3045912805709402a02b30c62111b1b802c46c2124801801c69029041425100117eecc2205201095688b207270f63198005834d1482a73bf2624cb128a1081740148431620da48f904dd5204944dc6d714201a4382572012b4002d6c0180ac501ad10ee885008342a013f85182c920504064f60928ca08d0070855b20a00c3000a09101980cb000225149a606064ad0125041198c20048754aa28397398060b035904c44424a7e80201b50451155d8218a8e40c2d40980acc70a95040b63a06a8198212ecb9096784c06508a070a0a1204d8568222620480c0c12020ac462110054da340312b4d206285a962f188a42bb514d950994a05025290000c4b842420840800a0a22691206a227e97452d53c3070031160648499100c5a
def ct10l : Nat := 0x69618449b8a021e62402004d98424180e4a68de80408ca003896558825d80959053a0091002a7c890b09050115813ed2dda383949444d5d512e268b1004a00501260148c00e0ca6862210c08213c8cce0813128d215979881448c3381190caa8e7c8c88941b2d1a04c46042401c244184e108200a149830234622241e014029804115180084a8261029912800ca54d0860d0d4301a002d0806479c65820e06532c4c48e08029821a09ad4ad4a8490fc2501ecc8004480b40240b9c41b0c5b40c390c02821250a7c1350138d0324130025429010c36891002008007a9ce2908908b16712524162c080614587401d0b04e538a0514b0628e5d9490000a8578019004b9a0e0634058217642d910a910372571ab2160a6281d145dc18b981728a4e6000d0803733000182573a15104424720105701a605803c58223100060056ddd952b18a72906357c2908487249d1146388e5788434a07db223a101c104068007050afb3048b220541c248164a140c9e21c84fcd0109b79041012d8691a098250b09c04b009a6036451404184242b0906268196810a05c872122134a4bda71882d02820388a140b1904110a880d9140390f203c84a4c91084a14080006c48ce40604767090004c0a8308880b207a5946a8eaa1c30e610ba12079832343d196a2200005f44064e4644cab032108862884008a6812509290565064a281003e0024211c4c41a920430631203408c014800407203806f49406a9449500b048908a5c830074b5e36fc4011294523c02080299226403424225e5196060088ca1c48c6420c48248181621400a0961e0502c08d10219403056f01b34c4d061a801174040210e52d9088461f050004aa02a0841e0031801085ba300118b889b0214005ac55420005f80010003c5d5081510dca809a443868013a058bbaa18896aab218d5b8e22206008518d114b30035220239100340104011b42e193e488a725760620000b002c5403022045510d44993bb86019844d22a06ad90124d04120588a2841002001523072639101194bc400a8ba41ac4f2269eea11901114412a5719208684d0622406a0a507911102c47211582c85091a2250982e99a1881400708d4f230022efa500c04d4000800080540e1aa513908a83210620
def ct10h : Nat := 0x1206001200091a11581c1f902281320d0251501429a604b182002a520a031220f0000424cb840360d0b0925ac270000d204c502862200a0aa11914049e80bb85ed850140800a1105984ac3d348c1612163c4a962cea6862761102c010661215708063250aa0c0006a208335b0008b12790806d1e4632607c8a10511c068bf0248bceac7531b15d18c4008046c04a20501a0a200960a9d0646980218878a19124d0000404711460c47610a02300921028a541111aa9b6940b48a043024632488200f3cc4ce08548020a424502843ec745ab1096028842a1b19b6f10142012556c70080c5818c8d3c7e8a204035a034fa10860c2220d8540a0286209517a82ca26990446078435851480a420a606e880528a50821400048049800c702228454010e7c293280c077825c0884e0008a408992ba80a01ca1ac382848afb48162102242842558020902801677300db0284198540802188244824cd4589806bb6021e800910006b008d4218040781b1226300820610303280006f1830c030024c2342e484089044441f89b2c2a2e625194d2d8c1020822a07a0084e042c1404258c361080001c230a0d0e02aca2023704006c4509c834b4b022b2a548b482410850129822800b0f9792a13cf363140c8504981604062cb10270480e0228183c2800108cd19808088902983154b01a4019461a8e6190aca3490b280d800d5e5e014a12daa3300052c1004180c540e323411da0b81401110a0ad9162220df018045500144cb8b00181009c8692185c25d455d2049131cb815881aa4991011100413718b881a51a105e8049d2194021da8917408d9e6a447800c800338031a01d8c022b686a1a504d078040c02ed351e10b39e19ecc7e0f3045800e250350015810501202846a0805d5ab748282a748a4e0014e4121c5134444a240410467284401a12a4010dc98201ac422624832408dec064cd0226c0e0648404000b344088092896a180aa5302b40d8b2a22900b06040086666800d5541402b048079051847187aca65910a84e81184a3e048008b852401c51b080140054600e2ebb044a8405e1832271d4251501008282645188520a6034892245c0c66d1401470886708322014185110126810200e3556964b2940a14a8408442858a8d4
def ct11l : Nat := 0x42b430460a8c0004ad7238017061a00836a80ecc6711f722560be2688186720865f6000db81901124808061230b303fc897209fc107e80e41230414fe2e55506a296042743e54b2c088802f1e9c04118d0e32810102a60525430944011605a0245ee9890e0c04098b041000004ea807ec3a38000655108980b00714988ce82415000836b77c3d31ac2a050819139801a62286113db108ec424085266126684041ea264100a8071c4311110823058c53e88a6118050f2bc08c26006b100c0c2c8130470102103409009030020886291881498c8070500c042060064309200200182c534a89a000132159ac1044b020f00c5d235c264c01869dce036485804586ba2110688c898163603382d218d550c804e42b2a120c7846d239901024b7052504419909202a65802238610115040146aa7e0c132d0361784f8a0502c0390a298dc5214003030954940028080440607e38284036229919114c1b5301404f444982bf0cea699b95091c7020d52c1550266041e80030083e20089aa2e4d4486b02a02c3688c2e1e38f04341c2710afb94c2074050f800630c0364c4d9cb7073911b43280a404200807a34b931c8181d330108c0410212008c0ce8089c9102208d40e81d222618e30220e1008110035a339092690490112b20050e2030287648a024901207c008947300041e1276100908c42ae600102b5f09668023624d908a932a2431a35538818001858609e22600851c25b88cb17502d32c88da3c4c0210a128004e080402c08803052ca1006219d09005863176d0675c1f202b404608371862c49a1f592020d009ac0040a434324b1b90481a1612ca2082984b0c02806d090031bb308cd7301c169281a89ca4d0da401311b2b9016855d38dc01e10236025171824a46114f8407098139369a21a89a190a5dc2b1d40d0030a00ca2400094848ce901c2f704a00249c08034ad85c0c21868e298e831210e9018c000490422800460840662200408080330285a02402020ae0a83fd80074638f1b3425b0e20049760920032e190a934a75403cc022038ad268a80518a0a01bef209644900622c48086734703b9053f100283c8c0404400631941043db0294e550230268c49414002116d805565d98c05000023b468652038e506602
def ct11h : Nat := 0x214acdb9a441b7085208c0c8051a07a6c85210110884084ca9501417522800e68208e2a207e4f8ac2322380d4640bc02428974032d0063038cc112001812a02905486bd8bc1810901043850c041120622a1454018d851f00aa8a48274e8f2060380001450b090e464496c3a801011181000032640822942590668ea262201c1c0f841890003828c0185b09002c863fc411920aec044920308ad52c99a4093a79811019e9714a8820ce2c6a6400a112413541084b2b0043f030045040ea0e20032ce2028f16d0376c52006f89468104660a061070524a2d81914e83832455c56044324113205f128c200506f910c86000182102258b24c794211d88850408820000ae7003206429405c0180c2408a436420b54c16cf382b129424c8c1a407a404a924640cf04800009c19460626b4a21440070a4824c9a069040aae43b80005060188a9be4ec26a04a11c346d9390b8046d3b2c14062244032640824bd2093020d009010820040b0818ac22080c089d11faa00aec903011506215503019794444381c0171d001860b809e2d0830000a3810100f015e08b02c0928060002000a6494054191085d498142464800c3a0087a9137be90ad3b63d00110606c39d94213114281d1630c0c581002402baca4044b0194d3668a5009bad0ce89c508a65e910ce9600d256a042489e080012c84130a50115aab00803489618400b24240401503cc1c2a437e7b0e38197214007f72e342062346002c2851570042807d0a1c928f813128ad0751d002135ca185022a2ef2014a88099820e09ad42398f6c8c61c33614000021a09f4004d074349c090a0459384892c31553163b481106f8276de8c04083020ca82a9281e5761582d04110cc20d0012900a24521740c1cc8d08a8c1415b1e6301a88826442410590176444d1a0094e2372164416d205369520694116f631001311940234004b40183f3c86951d04110e86910022394720789c41381332899109b29442584c8200fcb617da51543c007608b1050a4c202400de20281e45e9480664568a50a8ec123c8a0312c17427a27055240108d498a0170dc204f000cb86000080069e04824372f883a84803e190247001000d9c5c01216baa35524901280082633084eddc84205808e021830148
def ct12l : Nat := 0x4a02c2412018a0011620396d143e12170541d234128202318802700580000d429402d1c61a120a282022f044e0022b08432850264d432044050e51c400020e144a2a20c0c4d7f48c522631e0b5b08c6180499206824c4d4270b42a0114dd992365304080800dd3d6091e640c15801b30ccc68a004244c174474a08b06106242664026f0a804c120400178486751dc006f249110810b18842c30722249829928a6a4600000882341203873101448335040401410081090a690a2d400083a1e419c10888240cc2859400b976401a728591028544038c00bcac4c0126e409221105802a9d4f4042168479085c6a220008c38e6302008243022029481818040011850854e30c927214023918068e01f27048a046832188028caf1c039952082408c0410a6e013a0125429492a05894229919088ac0706e004ca100a413265a6821168e809500690068c55ce090329211012a0980f001545c2aa80531d88c99b6850524b6e18da4a20793640c3096334401050058a50830c800008a50340f1190641b08546404ca20a118084004f0ac70400a0d4d0313418840c888ad1e0821081e12480045e8ff81f94ac30411e0a05804003ed0086504702dc62cf400c0000708f12849010d445136ed335dc04823c23ece19984019052c89080b0404c00888ae2e0808042085085c96fb209222d420f1ca803a203005880c0020454880ced2ca0200aa88157683b411f491140d34962904453cb44109108873954a5262e10213100607852fdc7d3930a210e140860c828119e8f61078889a2479422450a2c789202084662151a008029f100004809c20e00ca86c235a520a44cda0bc43214c28c44810a44b8180300100a01085192011aa01197e80740808e8dc360005cc0050be28a02010235850221600bb571a1cc032c52e88047e0280071084da050801c8524248cd1e9030822cec66a40b4e10a10806460425c8a9b358c18daa82a23021088be1d51c263062b8a489866bccea22410210c8404553e930b650a1c421821583ec4832490220280649d884b8144ce00820323028460c0050e640160c0241805ef08400cc039412c3025491512820a09d152ae216053c050f84c06bcb2d63c71d1305631092170e8802eb1188588381b0616002824
def ct12h : Nat := 0x155c113c55c3128461dc4200e181840868022403442429c81444028a73b62288615d0a29056c75864c9d0d030ec554c2149086188288930a3ad08e09080c21e2a5504b0a390000202011c4180a0402166e8665893c80223d864990cc2b222400908a880408e20c0882a18b43484cc040203815c324390c8138b1f20d12a9510088bd90d0412108f19c201a698260358009a0a810e246053938c050c344d00d1511a11aa8066c4289a060cefca814c8b9387490644a96d00495928695404810042ec271dbb12910031e068886450948221468985c01ca01513118081162950cfa719520302994685382c1a38540a6c10401103c194ca029d6542121a21057a442c38810d16089cb7586221011c2098d26512878d832d40310e0d006044402a42f98c0817a809e581562410381085062e2b300070a11e42150ef138c012111c660314a486d945d903001122c0d21aa7c01e20c00f00182d40188c2217064091a38d8490810481d982c8bb0ce08841b3eba2b2548c14921c4dd54a8008006290a80d428916015425c23f11fab03408183405080f080b014a601650200b14251c10831d09210000a048534882c070e20f0ae8104079ab10d90398003a70b2d20200691004ca21aae40028c221b26c0218001262694a0c8c032c3d4c3b839c5464180a6910a113aa00309009664410ad90001494188ccb231a08f85302018312831b4155506c001344b6a09284342490802a110834a38d0a5400c4a9588011e35680558e048500102420b18c108bc30e12400e20009a503526000049490041520149f1d7100d2a652378800cb2448756203104354014c000141a9121f01a40082023a934008006e704f94d30f8a0200c046045ae2011008d6831203c0094811cb0200074454c6c423a8d9e8f04028c4c23f451ad147b181986f984a4121d80292172c2c20328163895dd102101bc030ef165090899280334244030c60501459811ef7240c20a3910e0406097219041211910608023281a80c14c7000d1622ce24e0681011cd9439d3449196056041ca9005f614888fc0b1019c2219abc0b3253e6d0106219c02cc686804b0882c2a950c4c2002041d61f2408a0021220014d21c00206cf0804360a8b0135504065082385e0b1412c0090

end OMA.A259781.Chunks


namespace OMA.A259781.PolyCert

open scoped BigOperators
open Polynomial

/-- Extract 2-bit digit `i` of `p` as a natural number in `{0, 1, 2, 3}`. -/
def digit2 (p i : ℕ) : ℕ := (p >>> (2 * i)) &&& 3

/-- Extract 16-bit lane `i` of `p`. -/
def lane16 (p i : ℕ) : ℕ := (p >>> (16 * i)) &&& 0xFFFF

/-- Spread `2^k` 2-bit digits into 16-bit lanes. -/
def spread16 : ℕ → ℕ → ℕ
  | 0, x => x &&& 3
  | k + 1, x =>
    let half := 1 <<< k
    let lo := x &&& ((1 <<< (2 * half)) - 1)
    let hi := x >>> (2 * half)
    spread16 k lo ||| (spread16 k hi <<< (16 * half))

/-- Check that 16-bit lanes `0..2^k - 1` of `a` agree mod 3 with 2-bit digits of `b`. -/
def checkEqMod3Tree : ℕ → ℕ → ℕ → Bool
  | 0, a, b => ((a &&& 0xFFFF) % 3) == (b &&& 3)
  | k + 1, a, b =>
    let h := 1 <<< k
    checkEqMod3Tree k a b && checkEqMod3Tree k (a >>> (16 * h)) (b >>> (2 * h))

/-- Check that 16-bit lanes `0..n - 1` (`n ≤ 2^k`) of `a` agree mod 3 with 2-bit digits of `b`. -/
def checkEqMod3Prefix : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, a, b => if n == 0 then true else ((a &&& 0xFFFF) % 3) == (b &&& 3)
  | k + 1, n, a, b =>
    if n == 0 then true else
    let h := 1 <<< k
    if n ≤ h then checkEqMod3Prefix k n a b
    else checkEqMod3Tree k a b && checkEqMod3Prefix k (n - h) (a >>> (16 * h)) (b >>> (2 * h))

/-- Polynomial over `ZMod 3` encoded by the first `d` 2-bit digits of `p`. -/
noncomputable def polyOf2 (d p : ℕ) : Polynomial (ZMod 3) :=
  ∑ i ∈ Finset.range d, Polynomial.C (digit2 p i : ZMod 3) * Polynomial.X ^ i

lemma polyOf2_coeff (d p m : ℕ) :
    (polyOf2 d p).coeff m = if m < d then (digit2 p m : ZMod 3) else 0 := by
  simp only [polyOf2, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm : m < d
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [Ne.symm hbm]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun b hb => ?_
    have : m ≠ b := by have := Finset.mem_range.mp hb; omega
    simp [this]

lemma land_pow2_sub_one (x n : ℕ) : x &&& (2 ^ n - 1) = x % 2 ^ n :=
  Nat.and_two_pow_sub_one_eq_mod x n

lemma shiftRight_mul_pow2_eq_div (x n : ℕ) : x >>> n = x / 2 ^ n :=
  Nat.shiftRight_eq_div_pow x n

lemma shiftLeft_eq_mul_pow2 (x n : ℕ) : x <<< n = x * 2 ^ n :=
  Nat.shiftLeft_eq x n

lemma digit2_lt_4 (p i : ℕ) : digit2 p i < 4 := by
  unfold digit2
  rw [show (3 : ℕ) = 2 ^ 2 - 1 from rfl, land_pow2_sub_one]
  exact Nat.mod_lt _ (by omega)

lemma lane16_lt (p i : ℕ) : lane16 p i < 2 ^ 16 := by
  unfold lane16
  rw [show (0xFFFF : ℕ) = 2 ^ 16 - 1 from rfl, land_pow2_sub_one]
  exact Nat.mod_lt _ (by omega)

lemma checkEqMod3Tree_sound : ∀ (k a b : ℕ), checkEqMod3Tree k a b = true →
    ∀ m < 2 ^ k, lane16 a m % 3 = digit2 b m
  | 0, a, b, h, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [checkEqMod3Tree, beq_iff_eq] at h
    simpa [lane16, digit2] using h
  | k + 1, a, b, h, m, hm => by
    simp only [checkEqMod3Tree, Bool.and_eq_true] at h
    have hh : (1 <<< k) = 2 ^ k := by simp [shiftLeft_eq_mul_pow2]
    rw [hh] at h
    by_cases hlt : m < 2 ^ k
    · exact checkEqMod3Tree_sound k a b h.1 m hlt
    · have hm' : m - 2 ^ k < 2 ^ k := by have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
                                         omega
      have hres := checkEqMod3Tree_sound k (a >>> (16 * 2 ^ k)) (b >>> (2 * 2 ^ k)) h.2 (m - 2 ^ k) hm'
      have ha : lane16 (a >>> (16 * 2 ^ k)) (m - 2 ^ k) = lane16 a m := by
        simp only [lane16, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 2; congr 1; omega
      have hb : digit2 (b >>> (2 * 2 ^ k)) (m - 2 ^ k) = digit2 b m := by
        simp only [digit2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 2; congr 1; omega
      rwa [ha, hb] at hres

lemma checkEqMod3Prefix_sound : ∀ (k n a b : ℕ), n ≤ 2 ^ k → checkEqMod3Prefix k n a b = true →
    ∀ m < n, lane16 a m % 3 = digit2 b m
  | 0, n, a, b, hle, h, m, hm => by
    have hn : n = 1 := by simp at hle; omega
    have hm0 : m = 0 := by omega
    subst hn hm0
    simp only [checkEqMod3Prefix, beq_iff_eq] at h
    simpa [lane16, digit2] using h
  | k + 1, n, a, b, hle, h, m, hm => by
    have hn : n ≠ 0 := by omega
    simp only [checkEqMod3Prefix, show (n == 0) = false by simp [hn],
      Bool.false_eq_true, ↓reduceIte] at h
    have hh : (1 <<< k) = 2 ^ k := by simp [shiftLeft_eq_mul_pow2]
    rw [hh] at h
    split_ifs at h with hle'
    · exact checkEqMod3Prefix_sound k n a b hle' h m hm
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : m < 2 ^ k
      · exact checkEqMod3Tree_sound k a b h.1 m hlt
      · have hm' : m - 2 ^ k < n - 2 ^ k := by omega
        have hle2 : n - 2 ^ k ≤ 2 ^ k := by have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
                                            omega
        have hres := checkEqMod3Prefix_sound k (n - 2 ^ k) (a >>> (16 * 2 ^ k)) (b >>> (2 * 2 ^ k)) hle2 h.2 (m - 2 ^ k) hm'
        have ha : lane16 (a >>> (16 * 2 ^ k)) (m - 2 ^ k) = lane16 a m := by
          simp only [lane16, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
          congr 2; congr 1; omega
        have hb : digit2 (b >>> (2 * 2 ^ k)) (m - 2 ^ k) = digit2 b m := by
          simp only [digit2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
          congr 2; congr 1; omega
        rwa [ha, hb] at hres

lemma spread16_eq_sum : ∀ (k x : ℕ),
    spread16 k x = ∑ i ∈ Finset.range (2 ^ k), digit2 x i * 2 ^ (16 * i)
  | 0, x => by simp [spread16, digit2]
  | k + 1, x => by
    simp only [spread16]
    have hh : (1 <<< k) = 2 ^ k := by simp [shiftLeft_eq_mul_pow2]
    rw [hh, shiftLeft_eq_mul_pow2, shiftRight_mul_pow2_eq_div, one_mul, land_pow2_sub_one]
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hor_eq_add : spread16 k (x % 2 ^ (2 * 2 ^ k)) ||| (spread16 k (x / 2 ^ (2 * 2 ^ k)) * 2 ^ (16 * 2 ^ k)) =
        spread16 k (x % 2 ^ (2 * 2 ^ k)) + spread16 k (x / 2 ^ (2 * 2 ^ k)) * 2 ^ (16 * 2 ^ k) := by
      have hlt : spread16 k (x % 2 ^ (2 * 2 ^ k)) < 2 ^ (16 * 2 ^ k) := by
        rw [spread16_eq_sum k]
        calc ∑ i ∈ Finset.range (2 ^ k), digit2 (x % 2 ^ (2 * 2 ^ k)) i * 2 ^ (16 * i)
            ≤ ∑ i ∈ Finset.range (2 ^ k), 3 * 2 ^ (16 * i) :=
              Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (digit2_lt_4 _ _))
          _ < 2 ^ (16 * 2 ^ k) := by
              have hgeo : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 ^ 16 - 1) * (2 ^ 16) ^ i < (2 ^ 16) ^ n := by
                intro n; induction n with
                | zero => simp
                | succ n ih =>
                  rw [Finset.sum_range_succ, pow_succ (2 ^ 16) n]
                  omega
              calc ∑ i ∈ Finset.range (2 ^ k), 3 * 2 ^ (16 * i)
                  ≤ ∑ i ∈ Finset.range (2 ^ k), (2 ^ 16 - 1) * (2 ^ 16) ^ i := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    rw [← pow_mul]; exact Nat.mul_le_mul_right _ (by omega)
                _ < (2 ^ 16) ^ (2 ^ k) := hgeo (2 ^ k)
                _ = 2 ^ (16 * 2 ^ k) := by rw [← pow_mul]
      have hadd_or : ∀ (m a b : ℕ), a < 2 ^ m → a ||| (b * 2 ^ m) = a + b * 2 ^ m := by
        intro m
        induction m with
        | zero => intro a b ha; have h0 : a = 0 := by omega
                  rw [h0]; simp
        | succ m ih =>
          intro a b ha
          have ha' : a / 2 < 2 ^ m := by rw [pow_succ] at ha; omega
          have h1 := ih (a / 2) b ha'
          have hor : (a ||| b * 2 ^ (m + 1)) = 2 * ((a / 2) ||| (b * 2 ^ m)) + a % 2 := by
            apply Nat.eq_of_testBit_eq; intro c
            cases c with
            | zero =>
              have hmod : (b * 2 ^ (m + 1)) % 2 = 0 := by rw [pow_succ, ← mul_assoc]; simp
              simp [Nat.testBit_or, Nat.testBit_zero, hmod]
            | succ c =>
              have hdiv : (b * 2 ^ (m + 1)) / 2 = b * 2 ^ m := by
                rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by omega : 0 < 2)]
              have htest_add : ∀ x y : ℕ, y < 2 → (2 * x + y).testBit (c + 1) = x.testBit c := by
                intro x y hy
                rw [Nat.testBit_succ]; congr 1; omega
              rw [Nat.testBit_or, htest_add _ _ (Nat.mod_lt a (by omega)), Nat.testBit_or,
                  Nat.testBit_succ, Nat.testBit_succ, hdiv]
          rw [hor, h1, pow_succ]; ring_nf; omega
      exact hadd_or (16 * 2 ^ k) _ _ hlt
    rw [shiftLeft_eq_mul_pow2, hor_eq_add, hsplit, Finset.sum_range_add]
    rw [spread16_eq_sum k (x % 2 ^ (2 * 2 ^ k)), spread16_eq_sum k (x / 2 ^ (2 * 2 ^ k)),
      Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < 2 ^ k := Finset.mem_range.mp hi
      congr 1
      apply Nat.eq_of_testBit_eq; intro b
      simp only [digit2, Nat.shiftRight_eq_div_pow, show (3 : ℕ) = 2 ^ 2 - 1 from rfl, land_pow2_sub_one,
        Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases hb : b < 2
      · simp [hb]; intro _; omega
      · simp [hb]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [digit2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      rw [mul_assoc, ← pow_add]
      congr 1
      · congr 2; congr 1; ring
      · congr 1; ring

/-- Check that every 2-bit digit `i < 2^k` of `p` is strictly less than 3. -/
def checkLt3Tree : ℕ → ℕ → Bool
  | 0, p => (p &&& 3) < 3
  | k + 1, p =>
    let h := 1 <<< k
    checkLt3Tree k p && checkLt3Tree k (p >>> (2 * h))

lemma checkLt3Tree_sound : ∀ (k p : ℕ), checkLt3Tree k p = true →
    ∀ i < 2 ^ k, digit2 p i < 3
  | 0, p, h, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [checkLt3Tree, decide_eq_true_eq] at h
    simpa [digit2] using h
  | k + 1, p, h, i, hi => by
    simp only [checkLt3Tree, Bool.and_eq_true] at h
    have hh : (1 <<< k) = 2 ^ k := by simp [shiftLeft_eq_mul_pow2]
    rw [hh] at h
    by_cases hlt : i < 2 ^ k
    · exact checkLt3Tree_sound k p h.1 i hlt
    · have hi' : i - 2 ^ k < 2 ^ k := by have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
                                         omega
      have hres := checkLt3Tree_sound k (p >>> (2 * 2 ^ k)) h.2 (i - 2 ^ k) hi'
      have heq : digit2 (p >>> (2 * 2 ^ k)) (i - 2 ^ k) = digit2 p i := by
        simp only [digit2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 2; congr 1; omega
      rwa [heq] at hres

/-- Check that a natural number encodes at most `d` nonzero 2-bit digits (`p < 2^(2*d)`). -/
lemma digit2_eq_zero_of_lt_pow (d p i : ℕ) (hp : p < 2 ^ (2 * d)) (hi : d ≤ i) :
    digit2 p i = 0 := by
  unfold digit2
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (by omega)))]
  simp

/-- Kronecker lane extraction: no-overflow base-`2^16` sum has `lane16` equal to its `m`-th term. -/
lemma lane16_of_sum (M : ℕ) (f : ℕ → ℕ) (hf : ∀ m, f m < 2 ^ 16) :
    ∀ m < M, lane16 (∑ i ∈ Finset.range M, f i * 2 ^ (16 * i)) m = f m := by
  intro m hm
  have hlo : ∑ i ∈ Finset.range m, f i * 2 ^ (16 * i) < 2 ^ (16 * m) := by
    calc ∑ i ∈ Finset.range m, f i * 2 ^ (16 * i)
        ≤ ∑ i ∈ Finset.range m, (2 ^ 16 - 1) * (2 ^ 16) ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hf i))
      _ < (2 ^ 16) ^ m := by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, pow_succ (2 ^ 16) m]; omega
      _ = 2 ^ (16 * m) := by rw [← pow_mul]
  have hsplit : ∑ i ∈ Finset.range M, f i * 2 ^ (16 * i) =
      (∑ i ∈ Finset.range m, f i * 2 ^ (16 * i)) +
      f m * 2 ^ (16 * m) +
      (∑ i ∈ Finset.range (M - (m + 1)), f (m + 1 + i) * 2 ^ (16 * i)) * 2 ^ (16 * (m + 1)) := by
    let g : ℕ → ℕ := fun i => f i * 2 ^ (16 * i)
    have h1 : M = (m + 1) + (M - (m + 1)) := by omega
    have h2 : ∑ i ∈ Finset.range M, g i =
        (∑ i ∈ Finset.range m, g i) + g m + ∑ i ∈ Finset.range (M - (m + 1)), g (m + 1 + i) := by
      have := Finset.sum_range_add g (m + 1) (M - (m + 1))
      rw [← h1, Finset.sum_range_succ g m] at this
      exact this
    change ∑ i ∈ Finset.range M, g i = _
    rw [h2, Finset.sum_mul]
    refine congrArg ((∑ i ∈ Finset.range m, f i * 2 ^ (16 * i)) + f m * 2 ^ (16 * m) + ·) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]
    rw [mul_assoc, ← pow_add, show 16 * i + 16 * (m + 1) = 16 * (m + 1 + i) by ring]
  have hdiv : (∑ i ∈ Finset.range M, f i * 2 ^ (16 * i)) / 2 ^ (16 * m) =
      f m + (∑ i ∈ Finset.range (M - (m + 1)), f (m + 1 + i) * 2 ^ (16 * i)) * 2 ^ 16 := by
    rw [hsplit]
    have hpow : 2 ^ (16 * (m + 1)) = 2 ^ 16 * 2 ^ (16 * m) := by rw [← pow_add]; congr 1; ring
    rw [hpow, ← mul_assoc]
    have heq : (∑ i ∈ Finset.range m, f i * 2 ^ (16 * i)) + f m * 2 ^ (16 * m) +
        ((∑ i ∈ Finset.range (M - (m + 1)), f (m + 1 + i) * 2 ^ (16 * i)) * 2 ^ 16) * 2 ^ (16 * m) =
        (∑ i ∈ Finset.range m, f i * 2 ^ (16 * i)) +
        (f m + (∑ i ∈ Finset.range (M - (m + 1)), f (m + 1 + i) * 2 ^ (16 * i)) * 2 ^ 16) * 2 ^ (16 * m) := by ring
    rw [heq, Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ (16 * m)), Nat.div_eq_of_lt hlo, zero_add]
  unfold lane16
  rw [Nat.shiftRight_eq_div_pow, show (0xFFFF : ℕ) = 2 ^ 16 - 1 from rfl, land_pow2_sub_one, hdiv,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf m)]

/-- Exact base-`2^16` expansion of `spread16 k a * spread16 k b`. -/
lemma spread16_mul_eq_sum (k a b : ℕ) :
    spread16 k a * spread16 k b =
      ∑ m ∈ Finset.range (2 ^ (k + 1)),
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (if p.1 < 2 ^ k then digit2 a p.1 else 0) * (if p.2 < 2 ^ k then digit2 b p.2 else 0)) * 2 ^ (16 * m) := by
  rw [spread16_eq_sum k a, spread16_eq_sum k b, Finset.sum_mul_sum]
  have hL : ∑ i ∈ Finset.range (2 ^ k), ∑ j ∈ Finset.range (2 ^ k),
      digit2 a i * 2 ^ (16 * i) * (digit2 b j * 2 ^ (16 * j)) =
      ∑ ij ∈ Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k),
        (digit2 a ij.1 * digit2 b ij.2) * 2 ^ (16 * (ij.1 + ij.2)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_add, pow_add]; ring
  rw [hL]
  symm
  rw [Finset.sum_congr rfl fun m _ => Finset.sum_mul _ _ _]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.2) ?_ ?_ ?_ ?_
  · intro ⟨m, ⟨i, j⟩⟩ hx hne
    have hi : i < 2 ^ k := by
      by_contra h; simp [h] at hne
    have hj : j < 2 ^ k := by
      by_contra h; simp [h] at hne
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩
  · intro ⟨m₁, ⟨i₁, j₁⟩⟩ hx₁ _ ⟨m₂, ⟨i₂, j₂⟩⟩ hx₂ _ heq
    have hm1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx₁).2
    have hm2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx₂).2
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hm_eq : m₁ = m₂ := hm1.symm.trans hm2
    subst hm_eq; rfl
  · intro ⟨i, j⟩ hij hne
    have hi : i < 2 ^ k := Finset.mem_range.mp (Finset.mem_product.mp hij).1
    have hj : j < 2 ^ k := Finset.mem_range.mp (Finset.mem_product.mp hij).2
    have hm : i + j < 2 ^ (k + 1) := by have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
                                        omega
    refine ⟨⟨i + j, (i, j)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hm,
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩, ?_, rfl⟩
    simpa [hi, hj] using hne
  · intro ⟨m, ⟨i, j⟩⟩ hx hne
    have hi : i < 2 ^ k := by by_contra h; simp [h] at hne
    have hj : j < 2 ^ k := by by_contra h; simp [h] at hne
    have hm := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2
    simp [hi, hj, hm]

/-- Natural-number convolution coefficient for `polyOf2` products. -/
def conv2 (k a b m : ℕ) : ℕ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
    (if p.1 < 2 ^ k then digit2 a p.1 else 0) * (if p.2 < 2 ^ k then digit2 b p.2 else 0)

lemma conv2_lt_of_lt3 (k a b : ℕ) (ha : ∀ i < 2 ^ k, digit2 a i < 3) (hb : ∀ i < 2 ^ k, digit2 b i < 3) (m : ℕ) :
    conv2 k a b m ≤ 2 ^ k * 4 := by
  unfold conv2
  calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (if p.1 < 2 ^ k then digit2 a p.1 else 0) * (if p.2 < 2 ^ k then digit2 b p.2 else 0)
      ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, (if p.1 < 2 ^ k then 2 else 0) * 2 := by
        refine Finset.sum_le_sum fun p _ => Nat.mul_le_mul ?_ ?_
        · split_ifs with h; exact Nat.le_of_lt_succ (ha p.1 h); exact le_rfl
        · split_ifs with h; exact Nat.le_of_lt_succ (hb p.2 h); exact Nat.zero_le 2
    _ = ((Finset.HasAntidiagonal.antidiagonal m).filter fun p => p.1 < 2 ^ k).card * 4 := by
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ k * 4 := by
        apply Nat.mul_le_mul_right
        calc ((Finset.HasAntidiagonal.antidiagonal m).filter fun p => p.1 < 2 ^ k).card
            ≤ (Finset.range (2 ^ k)).card := by
              refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
              · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
              · intro p₁ hp₁ p₂ hp₂ heq
                have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₁).1
                have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₂).1
                ext <;> omega
          _ = 2 ^ k := Finset.card_range _

lemma conv2_cast_eq_coeff (k a b m : ℕ) :
    (conv2 k a b m : ZMod 3) = (polyOf2 (2 ^ k) a * polyOf2 (2 ^ k) b).coeff m := by
  rw [Polynomial.coeff_mul]
  simp only [conv2, Nat.cast_sum, Nat.cast_mul, polyOf2_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1 <;> (split_ifs <;> simp)

lemma spread16_mul_lane16 (k a b m : ℕ) (hk : k ≤ 13)
    (ha : checkLt3Tree k a = true) (hb : checkLt3Tree k b = true)
    (hm : m < 2 ^ (k + 1)) :
    lane16 (spread16 k a * spread16 k b) m = conv2 k a b m := by
  rw [spread16_mul_eq_sum k a b]
  refine lane16_of_sum (2 ^ (k + 1)) (conv2 k a b) (fun i => ?_) m hm
  have hle := conv2_lt_of_lt3 k a b (checkLt3Tree_sound k a ha) (checkLt3Tree_sound k b hb) i
  have hpow : 2 ^ k ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) hk
  omega

lemma spread16_mul_add_lane16 (k a b c d m : ℕ) (hbd : ∀ i, conv2 k a b i + conv2 k c d i < 2 ^ 16)
    (hm : m < 2 ^ (k + 1)) :
    lane16 (spread16 k a * spread16 k b + spread16 k c * spread16 k d) m = conv2 k a b m + conv2 k c d m := by
  have h1 : spread16 k a * spread16 k b = ∑ i ∈ Finset.range (2 ^ (k + 1)), conv2 k a b i * 2 ^ (16 * i) :=
    spread16_mul_eq_sum k a b
  have h2 : spread16 k c * spread16 k d = ∑ i ∈ Finset.range (2 ^ (k + 1)), conv2 k c d i * 2 ^ (16 * i) :=
    spread16_mul_eq_sum k c d
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hcomb : ∀ i, conv2 k a b i * 2 ^ (16 * i) + conv2 k c d i * 2 ^ (16 * i) =
      (conv2 k a b i + conv2 k c d i) * 2 ^ (16 * i) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => hcomb i]
  exact lane16_of_sum (2 ^ (k + 1)) (fun i => conv2 k a b i + conv2 k c d i) hbd m hm

/-- Soundness for the `Q * S ≡ P (mod X^6563)` polynomial check. -/
theorem poly_mul_prefix_sound (qP sP pP : ℕ)
    (hq : checkLt3Tree 13 qP = true) (hs : checkLt3Tree 13 sP = true)
    (hok : checkEqMod3Prefix 13 6563 (spread16 13 qP * spread16 13 sP) pP = true) :
    ∀ m < 6563, (polyOf2 (2 ^ 13) qP * polyOf2 (2 ^ 13) sP).coeff m = (polyOf2 (2 ^ 13) pP).coeff m := by
  intro m hm
  have hlane := checkEqMod3Prefix_sound 13 6563 _ pP (by norm_num) hok m hm
  rw [spread16_mul_lane16 13 qP sP m le_rfl hq hs (by norm_num; omega)] at hlane
  rw [← conv2_cast_eq_coeff, polyOf2_coeff, if_pos (by norm_num; omega)]
  have := congrArg (fun n : ℕ => (n : ZMod 3)) hlane
  simpa [ZMod.natCast_mod] using this

/-- Soundness for the `A * P + B * Q = 1` Bézout certificate in `(ZMod 3)[X]`. -/
theorem poly_bezout_sound (aP pP bP qP : ℕ)
    (ha : checkLt3Tree 13 aP = true) (hp : checkLt3Tree 13 pP = true)
    (hb : checkLt3Tree 13 bP = true) (hq : checkLt3Tree 13 qP = true)
    (hpa : aP < 2 ^ (2 * 6563)) (hpp : pP < 2 ^ (2 * 6548))
    (hpb : bP < 2 ^ (2 * 6547)) (hpq : qP < 2 ^ (2 * 6564))
    (hok : checkEqMod3Tree 14 (spread16 13 aP * spread16 13 pP + spread16 13 bP * spread16 13 qP) 1 = true) :
    polyOf2 6563 aP * polyOf2 6548 pP + polyOf2 6547 bP * polyOf2 6564 qP = 1 := by
  have heq_a : polyOf2 6563 aP = polyOf2 (2 ^ 13) aP := by
    ext i; simp only [polyOf2_coeff]
    by_cases h1 : i < 6563
    · rw [if_pos h1, if_pos (by norm_num; omega)]
    · rw [if_neg h1, digit2_eq_zero_of_lt_pow 6563 aP i hpa (by omega)]; simp
  have heq_p : polyOf2 6548 pP = polyOf2 (2 ^ 13) pP := by
    ext i; simp only [polyOf2_coeff]
    by_cases h1 : i < 6548
    · rw [if_pos h1, if_pos (by norm_num; omega)]
    · rw [if_neg h1, digit2_eq_zero_of_lt_pow 6548 pP i hpp (by omega)]; simp
  have heq_b : polyOf2 6547 bP = polyOf2 (2 ^ 13) bP := by
    ext i; simp only [polyOf2_coeff]
    by_cases h1 : i < 6547
    · rw [if_pos h1, if_pos (by norm_num; omega)]
    · rw [if_neg h1, digit2_eq_zero_of_lt_pow 6547 bP i hpb (by omega)]; simp
  have heq_q : polyOf2 6564 qP = polyOf2 (2 ^ 13) qP := by
    ext i; simp only [polyOf2_coeff]
    by_cases h1 : i < 6564
    · rw [if_pos h1, if_pos (by norm_num; omega)]
    · rw [if_neg h1, digit2_eq_zero_of_lt_pow 6564 qP i hpq (by omega)]; simp
  have hbd : ∀ i, conv2 13 aP pP i + conv2 13 bP qP i < 2 ^ 16 := by
    intro i
    have h1 : conv2 13 aP pP i ≤ 6563 * 4 := by
      unfold conv2
      calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
            (if p.1 < 2 ^ 13 then digit2 aP p.1 else 0) * (if p.2 < 2 ^ 13 then digit2 pP p.2 else 0)
          ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, (if p.1 < 6563 then 2 else 0) * 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases hlt : p.1 < 6563
            · rw [if_pos hlt]; apply Nat.mul_le_mul
              · rw [if_pos (by norm_num; omega)]; exact Nat.le_of_lt_succ (checkLt3Tree_sound 13 aP ha p.1 (by norm_num; omega))
              · split_ifs with h2; exact Nat.le_of_lt_succ (checkLt3Tree_sound 13 pP hp p.2 h2); exact Nat.zero_le 2
            · rw [if_neg hlt, zero_mul]
              have : digit2 aP p.1 = 0 := digit2_eq_zero_of_lt_pow 6563 aP p.1 hpa (by omega)
              simp [this]
        _ = ((Finset.HasAntidiagonal.antidiagonal i).filter fun p => p.1 < 6563).card * 4 := by
            simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ 6563 * 4 := by
            apply Nat.mul_le_mul_right
            calc ((Finset.HasAntidiagonal.antidiagonal i).filter fun p => p.1 < 6563).card
                ≤ (Finset.range 6563).card := by
                  refine Finset.card_le_card_of_injOn Prod.fst
                    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
                    (fun p₁ hp₁ p₂ hp₂ heq => by
                      have a1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₁).1
                      have a2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₂).1
                      ext <;> omega)
              _ = 6563 := Finset.card_range _
    have h2 : conv2 13 bP qP i ≤ 6547 * 4 := by
      unfold conv2
      calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
            (if p.1 < 2 ^ 13 then digit2 bP p.1 else 0) * (if p.2 < 2 ^ 13 then digit2 qP p.2 else 0)
          ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, (if p.1 < 6547 then 2 else 0) * 2 := by
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases hlt : p.1 < 6547
            · rw [if_pos hlt]; apply Nat.mul_le_mul
              · rw [if_pos (by norm_num; omega)]; exact Nat.le_of_lt_succ (checkLt3Tree_sound 13 bP hb p.1 (by norm_num; omega))
              · split_ifs with h2'; exact Nat.le_of_lt_succ (checkLt3Tree_sound 13 qP hq p.2 h2'); exact Nat.zero_le 2
            · rw [if_neg hlt, zero_mul]
              have : digit2 bP p.1 = 0 := digit2_eq_zero_of_lt_pow 6547 bP p.1 hpb (by omega)
              simp [this]
        _ = ((Finset.HasAntidiagonal.antidiagonal i).filter fun p => p.1 < 6547).card * 4 := by
            simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ 6547 * 4 := by
            apply Nat.mul_le_mul_right
            calc ((Finset.HasAntidiagonal.antidiagonal i).filter fun p => p.1 < 6547).card
                ≤ (Finset.range 6547).card := by
                  refine Finset.card_le_card_of_injOn Prod.fst
                    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
                    (fun p₁ hp₁ p₂ hp₂ heq => by
                      have a1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₁).1
                      have a2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp₂).1
                      ext <;> omega)
              _ = 6547 := Finset.card_range _
    omega
  ext m
  by_cases hm : m < 2 ^ 14
  · rw [heq_a, heq_p, heq_b, heq_q, Polynomial.coeff_add, ← conv2_cast_eq_coeff, ← conv2_cast_eq_coeff]
    have hlane := checkEqMod3Tree_sound 14 _ 1 hok m hm
    rw [spread16_mul_add_lane16 13 aP pP bP qP m hbd hm] at hlane
    have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) hlane
    simp only [Nat.cast_add, ZMod.natCast_mod] at hcast
    rw [hcast, Polynomial.coeff_one]
    cases m with
    | zero => simp [digit2]
    | succ m =>
      have : digit2 1 (m + 1) = 0 := digit2_eq_zero_of_lt_pow 1 1 (m + 1) (by norm_num) (by omega)
      simp [this]
  · have hdeg1 : (polyOf2 6563 aP * polyOf2 6548 pP).natDegree < m := by
      calc (polyOf2 6563 aP * polyOf2 6548 pP).natDegree
          ≤ (polyOf2 6563 aP).natDegree + (polyOf2 6548 pP).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 6562 + 6547 := Nat.add_le_add
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [polyOf2_coeff, if_neg (by omega)])
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [polyOf2_coeff, if_neg (by omega)])
        _ < m := by omega
    have hdeg2 : (polyOf2 6547 bP * polyOf2 6564 qP).natDegree < m := by
      calc (polyOf2 6547 bP * polyOf2 6564 qP).natDegree
          ≤ (polyOf2 6547 bP).natDegree + (polyOf2 6564 qP).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 6546 + 6563 := Nat.add_le_add
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [polyOf2_coeff, if_neg (by omega)])
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [polyOf2_coeff, if_neg (by omega)])
        _ < m := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2, add_zero, Polynomial.coeff_one,
        if_neg (by omega)]




def qP : Nat := 0x961601481a549488a282569851a558858291a6404a529a12896685014846a2612a8421a0120650a01a44492a542a84a8244259150510064850a5aaa08a89858089aa5a9622246aa019a90994866a449a421458490a54109625221900692a95a9616a08440640809011a12015512811946a26598689218aa46144a11a441594645a920aa144260982a952a60589909a09aa16619015565184859124822112285a950aa9465211224a51118909249014526a446106459499865a955541844892011a2a615882914a99495901521528a416645519980a460956a91a1069101a84150101265a6590968181626a558465192a416441949886a092258694aa01a50288024946199861121a58622a96a618261012941a85aa05a40864424680661200815a9a421099501902969455900926261a696211a568961125864a921950a41495285225810102a0045055486a8008519599129656264a41a5912a51440844822220012145254998449929549a205902842841001061a6825a24a5061196a01915a95128a8a4652011099525441a81559560218aa0059158441a992a69644520264906a1852a42948625221949048212081a62685985690a599a5a289644a225425052099651828a4a126505608299606956a021544966005526609648286a4a0496aa20694aa46a16a060995a851566a4a2064411806215466666414a85420498025458865002220a2226120996a80860a49a165288681005928942a14145028a5689548118a45281a0902566a448461299954524098191895924050210128810685aa01251294042a9610415064099646aa49950a659096659596a4901202410aa4142a8564a215494a6096664092416aa846a5126a01666a6682412586056008826699950a10145149950558221a59aa905926046905a164a690a0199a84045040656964aaaa11016a2194a1660542645109155890a2458a8524864445552044886229559a1560062249265264964942a18258995245850409212029446508a6a5402264450686986868129194900886545aa0a299541285a249669a525164a91691802652224104922aa812406429699528126698582a8a9059140498266929482aa8192886a61a2584920559090419a91a846224280552026a2686aa51950049a165a54480119a825a08a0898820a48a88414562005219081a1a24982016945604592a12550888a90408111961a56aa6a9486844888a645641518045980620048a18216011a9666525521540100400051140a55102129665698a4560188a2618295588244561690a252a929a6a296a844155654685482511a4aa59a9829461901a449104008a50510058508808494a8129a62958400198288589858aa885945a9816420984085a886599a11a1a8168490a92a2458816550960a2241412515258150056446241962548216a0545a8646222001840149419690a198150819450064585922820989404aa50a0418598aa258299902250855955a1944459a696a4452a8a884092a1845a49a04a90a282682169a0a5501a420aa0409468a98a155266882529888281a615688621a0a0585196810a861a409816a85a09a4915816554a09a441046a59841a29a2aa6541918a1240142a968455649902985506614652605650414a5144669542244a6019051521528a58852198a9581554566a91956a688940455a8986a2020a5081a960222141285941215a290816956662191aa48510904296900958a002602425544021a6826242222525196011082580a95aa45a426940a00991685000a88100565688214a222aa041900958a8194426a09a94a41544a2855482a8128926a5902522a9451846a9402010659902154950a9891a191aa9624914109211284a24a2112a51a65818a082a9210a45616824a16580552009aa5a944912411a848a422596a495586460628860204a60289669994686561a95a58882882642a950062258440804991a515a8620156015192068989629551412816a9289594552881889590452945415886a066898619821624195822aa28605a2284a55a6a8a58861040649484461212989a1a9a11420866018554910a65002552a98126a681964248640aa5a96a1106956051062281686005484421a11805a61255805604a4614666a06429405988422420295125a14920285100a950442a600a9919a92066084018482a926861a50410440688649280805851a2a6a28116601520969a1a29219168a2aa8a2942a05428854aa062541a14064458a5a862a0a928180910155119
def pP : Nat := 0x6141a58a49a1011612125495105a9229180428856a116265a565812541aa8269a215492a90245488a8490199418a22a59118168059911a668212a9942294962a0961a6064a19818161994a821610a6258892941146650010199510a1288a026a068a915294a444518908940911a0aa1485558140406204515a52222069241486564886528254022120a85025602658a286942a5a24001095011528a610989194618855a8200a996958805955a5469985926818168152066846086444168140806489021a0441415521561502199a6965a6a95556924a5295251896805862624108088921456981a81906a0488a28804258a54a2569824468988450858902251aa49a56a860616912148a822260a00096a4900495518a01190a8652956406500a922a190285926a96a6569141642a6a960a1510202885014a1981564aa5208a196855549221a9542884a464881a54809591a98906a894a442855811a0120aa648524564a409a16248a1226510aa62100625a025262010509221408898661198121159999461a2542a1548506640990516669a889251a61a05262219a2806825289945120225988259591481142259a1955060a1a82629642844a808820901141aa4818922a22640565960a8a8a951202096a1a12aa92554a26118858904598810a098a59461614a42a241a69519299414a9a0400480459225006248510669904916845662600246a99468101299028a25a459484a11aa6829600520950a94a592016614190146565118a085a8498901a10aa96a62aa0aaa55a9a9996618a8a019a64a25281559a44264964a8015115625a5528209100249590a1102212a2696aa514219aa0a912a9124a461292aa4aa14984a554991422190884569265a5124024a290285120444995a145012a16a69065854084a960a6190a2806202099a114a9598088066244605889112009a9180a410845495aa15948a562590955185824a4a80921414454a101061166a64585a05220808a9646126a450056042609a0160216484a4586a9045464216569a9080465088928684515a6a29510861989a81951aa51a401a9a024a252669866856a9250928281a100964a8292586516945900a80a20a00a8921912068588a8402408250a128125428464a50485685a895091500521049a1025aa21866541695924928409952108a224518265286062a68928a5861604114208981654548a5a524596609992a9850260848161991a4a14a982a612086115951148886a0115094445a2091268691914251416058091019155146450908a09a91922106092259510a2a0810a180209a2aaa08a216252285288421988268285a425a195629219aa8990088142585020890a8880854a50625601a52968a8082160a52a855a2a494844a48a901965a41068a98295a80822980229049681119209128445a61200a49089440620466a08289151288158192010029010202166522801094165618092908a24159062122929a4811440a8011449825002654a9859a4a19a954161a168400455412416aa54898022428812112569a51a104910a804060a82266a420125611a59548a866406a098441a8a49a804022422854962104600a16154aa8a91199068450291228a822069009500221865948110918aaaa9a269448665160484204a816895a4256a02282299626212664609428464a9060225916186a495a699161990490a0a6a259881124098905665164886012649842615aa5552851a1055506168029998200452044aa8062960a04459a229a86042a6504a90040a668508860a68145499502248596a021180558542911464a1645920655584262096121654480844611511a668805a6250946a406998a559402a121a14801882a92694846a152602212265a249a922484190a0059190a469884006460486240285a8a69a18286421018a559988a542096a9485265a568012a86051a6164091489118a224a5a91aa0990069246a5a240422182841050a9000202aaa0418048465068841204a6aa054a80a42262429926964651024a46a512188101550a598120a24a956502aa291215965a2554a4505296a082a451016982405a89556152a9a25156a616189925808a5865a6681026888a9048aa8949a4281a12649898808995696198a95561505a0a626859964020888a1a0a904162666a2a1688999a10a1a241a06542092594a609825656126692a95515a6890442206496994481412006495185064a802008a108596104860598a54a95954085248124694012a64255469
def aP : Nat := 0x2991119566a548898620052188418816986062124625990992588686511a46059024a02229041604229a14560054158456982160a80894944850a14169450620a25aa9a6281a802a68889500660524494800004489611252946108948a5464955111856262610119a066a09280168aa469896188089a2122669048104058a944596901219544956262106518a406855180809414522480080220224141591660988281994a62220a448499866649828455998a980522816a004204aa4a45420082959454400459092501101228a6086855856990916224541a0a51a28a01855024a1a10919a580999a169aa08089985a618196a298a20900952040615880895404a8649185888292084151aa5a4886626081a422a599a2825124096426699a55984024a0a6a4aaa611a08522121448a5245112226554aaa9845251105aaa11528a6909a501162862104964a00124255019294a8a5982148466164852980595125aa4920616562001969220455a981654128a5189aa659a24981a29498084690a1a08896400a08602949a2452482559a619a1996608065108105115a8825168a9a01622a5a06a452a59a06545649814aa46901059a14a40584a58195a594028048480596886628282a8981421a0a20959098288a54a4a00a8044a416499518841561498a8609952896444019000558926921a86022048496a46199406296011482542a4501920085016a49954a62229051514051580a5668149490514184689681895aa845084484a608a029960a991265541a291208506848a29055281604985090145a6844660992a450a05a62240a04252892910a681615a5a85660050412a62546a4218205a1144684822a64508a664056196a04405824a2498451185a8a908440aa485680a218414a55a946989a08604528a1482569841944595296621aa0a999480886905926215884120aa0618a016810845115110811504a19896a484aa125841a0a828296021254265a60a26595a41982a02501aa0969042a10268104041042402a99916956a40829940099a64454161651256460526a041a2525484115904555586105521982a40151841449a625956885aa2451966604499aaaa41296061599a0286255504a90615529222222252188549816550228192188405268042491100606012aa0a48804a68654266a62118555a58aa91486a852646a991a849a20184150166521a042195864224914a690480999a662a298190816565295008929992604569815616819aa2a812908699422050469940250222a4962551584898aa805a46505aa94a451590641466526998aa98aa648a65159458584a046a195151612a6989a9206a9aa9516242091169a2482a281a2084888254a11298451085192296466044100516691a61940a652a224896a814085528895692460610045845aa096a800695459024a626895594848494480005444249111655a40661988044420942899a120610a4459686890a402aa1908411a16122a40180a951060105482aa22961599621606858684926692250280a986264928251622019996294126aa510614206954410140a909a169460aa62155592505020290024199259696a8655950085054a0860942805a2a15a44508958a1260629060525112166969169555a8621582461012225452924091819958452465299a01565a240608a4498054602549850866a6a2a480816415520861606591980206820a090065aa09a84a18560819892aa99658a24056988650a56558a190294aa98a682a0992419a9621916a94511aaa9a66006a448009a52642405094149158140a4522901a060180906a25880658896811459a0954aa988818699248800191499a699926a69025a091969266860201a588a5254681606a45952260a0624595856a642a2400081984aa5a991582069a501848a02809a8455421a9554061a825089488112112954a41a480051819891066896a09261289440241490846241916112045698296959a615a598668026a511202681412881190a929459005041626544a196689059a80a95085689804a60019410551554802a5116969541a492256219509416546848148499a68229095a88a416200a2a15a465a85865aaa644695966a1200112126954298000968019289405665926062411a104626965552906a62052952561652444aa2a09480292995150a40424058a9a4614896404455a45a0629a65a889a4a1420166145682946a81202164026450a56a56a98a89148521a9224441846555a40a94aa991569680a5a
def bP : Nat := 0x281a5558a18181514261a8628282590a05a40859500569150a105292909990285684582141129a6822a516969111216452006a0944185592490805544566a41096154461164a1948126a4009619a06691155a0666055809528090a58506221262126401595618860aa6a9028622626446922588695015488215a994a25511120925022991422549622a085422615488420119841016821454aa45186168424a96a0842a462156924a02a8852652084829242448a516a6a418240925589a20aa6aa48428a60562961949a46140a428a95915985985006824018498a144a940a008421609a21520a080425004255142656a51a0a0928091666a804280a6026aa951119a6085884886981a2122866915a801665845046a21506a58554aa6492424626294408a95499a51566a625840116a44515a45226241520a5895949a991881444415214aa9908924604225245aa21652a26889109860568991250501989606829420509460524882296aa100a91915902589844a061a504859a65490a5414582856455849861208a0500a2986905821106a815608508a1205099a5268552685020495861429a0942804468584590699045a90215a41155460a092a08a0042182814102a5852884a448649a258521268495990641a5144a211881a598802120096a8a2628165626992405a05aa2560488aaa209049899119698510124059695818914142859852604696645a5a6644aaa4506165944001515146106a0148aa26a40524a6446648912896a9960121598542a4245291482192145595646244a0a852201291552612845256560550054108a90824041192250a9089a1a2484962588468144185a8589505299426016458a0214112919219406299168159a688845a866085440a1262929210880a4a49158892a591a990aa21642a629925684a108a956092905564a8806881259116822a629850545452aa268250955a59002825995926a856602a68a048a8945910241481400206055559a002a6922882a2a0a66595aaa494248052682420292a9006554951285a496a68a555286481212a62458482915955899a9445089844569828942569264918862694282509a0516a10a9a6a242a401a511525188a5150996441806210a84a01a920921586811919a5110a16409aa664122aa641a849458a5940241595261a2094698a60606898a44286a461a95a164181528a62a060011219046482281656162aa9465660814a65815009984095a565506559499925495902588aa6558101421a025998a14589889416914849a111a1045800a908915a54122980a61420654145682264a805aa260159289aa66608046111a42a0655596025961625619522511116858500921525645a5098499489849952019aa88215004411888499529a8a9021a1515090145949056010440526016a00695a4a6688505685140991104906495819956029989486a59952514864956640516046a694421a90942185a1a488290415640a6040895565128480665841429a660649924215159195809a4115a8964469a6108591422950945895aa020098a52922a0aa89944196a6542580858a08aa5269486a980096848a18948162a0086048684510046141584a110a514a4a8422248058a9a08150a656614159952251189254024082a1929169894519a9521a28569694464a5250265a45aa01044959864144a62552a5921a04a92121904556146194924181112909968821290259a09201a22181a542142015a9640854a1018858629101482606a920a429a99459854090068214094224221415492616962a852124200468511602285120a2a9442810aa62924641850951228984a16042829a528590421429aa5a600884a919000928582a6626092211254256019912215565662806a056aa8124a968a90aa150490106664629845a04a441a888288a989106894a4a661528282988111961152106689228524008954a409a104568512a16201944405a6965aa6914266a081a425146648a061419869011861129a189092a2a2954a291816950a184819aaa561a6654251454912149a054418861a968815069984aa804518026095a804a2116220a22504890a6a98aa94598096644688a6a6600401598065a146600a12814810a69a941666401144066a4091248a882051426096198a45a2612612902a666924aa654546888949251a014016424a550661909109a24195851690194aa59aaa482252a4851681856a444a08260908a46029592a02aa69a014008aa814241245944a
def sP : Nat := 0x215250aaa2688899251a50804902514a888a59a22406562a965054541060962155159189090088a69821222258a8aa1181201964000062821454a8190269222448661a620a9944aa48296581a229551854584914541462a4062861045a468aaa9196a822906545a49202405469968a0940028a9a92685142914662995a29859111204569a29aa849169506888169a498a108440aa90a44994aaa9a4249a41926951811669a6a40a18895a60612a8459a0a048628a6241506844055a128a02154565a662a1520069225a4082662242502806a6150005510205951886694658295655aa585948641a261046501290552812268969599a96aa10186561192a924068a411a6545250206222245422a89102196581a965040085a68022659105045644926118848482016698558048659a09a06196609826040852008584285981994955006221a4a45a80a6461250a5661524198998896616498188444a2811805400044a24899858222044948186a5419a81500854a56162aa52989612a116025049aaa488a6998aa012096104649a0505548a556801128954426669108a4524946aaa648596a084119211642455906a8169955a58464019012429a2495524a84a49151a6a26946664908a20025942aa1a50a0a4595854a1098a2696aa8691261261506552099816182a98a65246199549955150506a60aa512a10015825a952200590544490560a1698246400116696aa4255156a808a491006a50990110a025019559095605594491a854a1904219895540854811aa6aaa808aa400069a1148622a694401068966412a4a64181156a2561295654214496626000040084a5a5a5452066a25599552522405a48a8590984aa28a86a49220900a1880652855115665a0280090154629a6121651a06659a064494441942519451409465296a5a69a105624880aa49955a2125a02154926501a4a8445100206191856a98952455a446129a889aa6a926009290619096498460510548916865544645800488229128251165551628040a0004520a8949964885a8100145196426259225a128428621565a4885825a1451a65604245608a6810121a95850845180a6640a482180a024844629602191801a060268a2a95a2821902665598a02a09056819060905126844119824224490a981200295a9a501459528001910191889680854aa5045696254846262a52012918680a9140a2a4504026a104211a65905262492681105514a92800608200892958119848a115925a121a9955409610540024aa2854615a2889a5449859920912a2a29500455252126559a6a6915892061481a12925644a912889844a6141aa22a550140099980622915a1a09a58451250a5925529519228265996556a09a58292a255489895699950416826a4a60940a5860240a068886a149aa2881628855420264a92a922821524590a98114560928414809941a240658650190a1465222869845655946a115244a08a1018086904861515652212619aa4a50a8a2569a400a4950a5259aa44599059261944441a0a2095195120099980aa1a1a0a44a490192082182816541a8512a2616188525904621486a2926481a144a455150650a158aaa4440459019a0a0056a02456841445646422a190695505240a6a42aa28226849222211a6528809580642a6851548842a40469040252906804a29509429998440940019855262649452a52184a1268198219421404561545504a9265814a1954204280aa8a1294a419118459a25a8a88892820216458a5a28265946a8010a91569520602621419451a2908626508aa28195a112044800a21826148115262405448522905a1a9244a9aaa9a84046aa252a50404402889459a92890415aa5a9069465918292015102200aa689a2084a1058904806a6000801184611121a81264054095996865a960a8929994a195169254126054429009640a4296548a5499a519a859a585401994a05a50126000088658514a92914a8261a024660602251498204446402880a12291aa864a5151828010665401069819a54981926515a484a258a6580a2122a900289a95608961205962512298925944588a6012268a1210888980a869011904681668024458286586108625866952292608a54554856a58911a459a09a602252992225420296055a09a46a05614192a40482081992a090226aa00aa89668812689a49589440542564608a1585685a1661508854259018a086a4a0898190851a6a622166806a68216a0a1a88a061a6a248980112690149aaa80a5191891

def checkRev2Tree : Nat → Nat → Nat → Nat → Bool
  | 0, n, x, y => if n == 0 then (x &&& 3) == (y &&& 3) else true
  | k + 1, n, x, y =>
    let h := 1 <<< k
    if n < h then checkRev2Tree k n x y
    else checkRev2Tree k (h - 1) x (y >>> (2 * (n + 1 - h))) &&
         checkRev2Tree k (n - h) (x >>> (2 * h)) y

def checkRev2 (n x y : Nat) : Bool := checkRev2Tree 13 n x y

set_option maxRecDepth 4096 in
private def ok1_d : PLift (checkEqMod3Prefix 13 6563 (spread16 13 qP * spread16 13 sP) pP = true) := ⟨rfl⟩
set_option maxRecDepth 4096 in
private def ok2_d : PLift (checkEqMod3Tree 14 (spread16 13 aP * spread16 13 pP + spread16 13 bP * spread16 13 qP) 1 = true) := let _ := ok1_d; ⟨rfl⟩
private def ok3_d : PLift (((qP >>> (2 * 6563)) &&& 3) = 2) := let _ := ok2_d; ⟨rfl⟩
def ok_lt3_q : PLift (checkLt3Tree 13 qP = true) := let _ := ok3_d; ⟨rfl⟩
private def ok_lt3_p : PLift (checkLt3Tree 13 pP = true) := let _ := ok_lt3_q; ⟨rfl⟩
private def ok_lt3_a : PLift (checkLt3Tree 13 aP = true) := let _ := ok_lt3_p; ⟨rfl⟩
private def ok_lt3_b : PLift (checkLt3Tree 13 bP = true) := let _ := ok_lt3_a; ⟨rfl⟩
private def ok_lt3_s : PLift (checkLt3Tree 13 sP = true) := let _ := ok_lt3_b; ⟨rfl⟩
private def ok_bda : PLift ((aP >>> (2 * 6563)) = 0) := let _ := ok_lt3_s; ⟨rfl⟩
def ok_bdp : PLift ((pP >>> (2 * 6548)) = 0) := let _ := ok_bda; ⟨rfl⟩
private def ok_bdb : PLift ((bP >>> (2 * 6547)) = 0) := let _ := ok_bdp; ⟨rfl⟩
def ok_bdq : PLift ((qP >>> (2 * 6564)) = 0) := let _ := ok_bdb; ⟨rfl⟩
private def ok_bds : PLift ((sP >>> (2 * 6563)) = 0) := let _ := ok_bdq; ⟨rfl⟩
def ok_rev : PLift (checkRev2 6563 qP OMA.A259781.Chunks.qRevPacked = true) := let _ := ok_bds; ⟨rfl⟩
def ok_s_eq : PLift (OMA.A259781.Chunks.sPackedExp = sP) := let _ := ok_rev; ⟨rfl⟩
def ok_bdqrev : PLift ((OMA.A259781.Chunks.qRevPacked >>> (2 * 6564)) = 0) := let _ := ok_s_eq; ⟨rfl⟩


theorem cert_Q_mul_S_eq_P : ∀ m < 6563,
    (polyOf2 (2 ^ 13) qP * polyOf2 (2 ^ 13) sP).coeff m = (polyOf2 (2 ^ 13) pP).coeff m :=
  poly_mul_prefix_sound qP sP pP ok_lt3_q.down ok_lt3_s.down ok1_d.down

theorem cert_bezout :
    polyOf2 6563 aP * polyOf2 6548 pP + polyOf2 6547 bP * polyOf2 6564 qP = 1 := by
  have hba : aP < 2 ^ (2 * 6563) := (Nat.div_eq_zero_iff_lt (by positivity)).mp (by simpa [Nat.shiftRight_eq_div_pow] using ok_bda.down)
  have hbp : pP < 2 ^ (2 * 6548) := (Nat.div_eq_zero_iff_lt (by positivity)).mp (by simpa [Nat.shiftRight_eq_div_pow] using ok_bdp.down)
  have hbb : bP < 2 ^ (2 * 6547) := (Nat.div_eq_zero_iff_lt (by positivity)).mp (by simpa [Nat.shiftRight_eq_div_pow] using ok_bdb.down)
  have hbq : qP < 2 ^ (2 * 6564) := (Nat.div_eq_zero_iff_lt (by positivity)).mp (by simpa [Nat.shiftRight_eq_div_pow] using ok_bdq.down)
  exact poly_bezout_sound aP pP bP qP ok_lt3_a.down ok_lt3_p.down ok_lt3_b.down ok_lt3_q.down
    hba hbp hbb hbq ok2_d.down

theorem cert_Q_natDegree : (polyOf2 6564 qP).natDegree = 6563 := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [polyOf2_coeff, if_neg (by omega)]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [polyOf2_coeff, if_pos (by omega)]
    unfold digit2
    rw [ok3_d.down]
    decide


end OMA.A259781.PolyCert

/-!
Soundness proofs connecting the bit-sliced `ZMod 3` transfer-matrix verifier
(`checkChunk13`, `checkLastChunk13`, `sumTSOk`) and reversal checker (`checkRev2`)
to the canonical transfer matrix `OMA.A259781.M_canon` / `vecRot` / `vecCanon`
and the sequence `OMA.S_oeis_a259781.sequence`.
-/

namespace OMA.A259781.OptBSound

open scoped BigOperators
open OMA.A259781
open OMA.A259781.Chunks
open OMA.A259781.PolyCert

/-! ### Part 1: 2-bit-sliced `ZMod 3` encoding and `addM3` / `add8M3` soundness -/

/-- Valid 2-bit-sliced 65,536-bit encoding invariant. -/
def Valid2B (x0 x1 : ℕ) : Prop :=
  x0 < 2 ^ 65536 ∧ x1 < 2 ^ 65536 ∧ x0 &&& x1 = 0

/-- Interpret bit `idx` of `(x0, x1)` as an element of `ZMod 3`. -/
def valBit (x0 x1 idx : ℕ) : ZMod 3 :=
  (if x0.testBit idx then 1 else 0) + (if x1.testBit idx then 2 else 0)

/-- Flat 16-bit grid index for `s = (u, v) : StateF`. -/
def codeOf (s : StateF) : ℕ := 256 * maskCode s.1 + maskCode s.2

lemma codeOf_lt (s : StateF) : codeOf s < 65536 := by
  have h1 := maskCode_lt s.1
  have h2 := maskCode_lt s.2
  unfold codeOf; omega

lemma valid2B_zero : Valid2B 0 0 := ⟨by positivity, by positivity, by simp⟩

lemma valid2B_one_zero : Valid2B 1 0 :=
  ⟨by exact Nat.one_lt_pow (by omega) (by omega), by positivity, by simp⟩

lemma valid2B_swap {a0 a1 : ℕ} (ha : Valid2B a0 a1) : Valid2B a1 a0 :=
  ⟨ha.2.1, ha.1, by rw [Nat.and_comm, ha.2.2]⟩

lemma valBit_zero (idx : ℕ) : valBit 0 0 idx = 0 := by simp [valBit]

lemma valBit_one_zero (idx : ℕ) : valBit 1 0 idx = if idx = 0 then 1 else 0 := by
  unfold valBit
  by_cases h : idx = 0
  · subst h; simp
  · simp [Nat.testBit_one_eq_true_iff_self_eq_zero, h]

lemma valBit_swap {a0 a1 idx : ℕ} (ha : Valid2B a0 a1) :
    valBit a1 a0 idx = 2 * valBit a0 a1 idx := by
  have hd : a0.testBit idx = false ∨ a1.testBit idx = false := by
    have := congrArg (fun n => n.testBit idx) ha.2.2
    rw [Nat.testBit_and, Nat.zero_testBit] at this
    cases h0 : a0.testBit idx <;> cases h1 : a1.testBit idx <;> simp_all
  unfold valBit
  cases h0 : a0.testBit idx <;> cases h1 : a1.testBit idx <;> simp_all <;> decide

lemma valBit_pack_eq_val {x0 x1 : ℕ} (ha : Valid2B x0 x1) :
    ((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) = (valBit x0 x1 0).val := by
  have hd : x0.testBit 0 = false ∨ x1.testBit 0 = false := by
    have := congrArg (fun n => n.testBit 0) ha.2.2
    rw [Nat.testBit_and, Nat.zero_testBit] at this
    cases h0 : x0.testBit 0 <;> cases h1 : x1.testBit 0 <;> simp_all
  have h0 : x0 &&& 1 = if x0.testBit 0 then 1 else 0 := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    by_cases h : x0 % 2 = 1 <;> simp [h] <;> omega
  have h1 : x1 &&& 1 = if x1.testBit 0 then 1 else 0 := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    by_cases h : x1 % 2 = 1 <;> simp [h] <;> omega
  rw [h0, h1, valBit]
  cases hb0 : x0.testBit 0 <;> cases hb1 : x1.testBit 0 <;> simp_all <;> decide

private lemma lt_two_pow_of_testBit_ge_false {x n : ℕ} (h : ∀ i ≥ n, x.testBit i = false) :
    x < 2 ^ n := by
  by_contra hge; push Not at hge
  have hne : x ≠ 0 := by have hpos : 0 < 2 ^ n := Nat.two_pow_pos n; omega
  have hlog : n ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by omega) hge
  have hle : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hne
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by omega) x
  have hq : x / 2 ^ Nat.log 2 x = 1 := by
    have h1 : 1 ≤ x / 2 ^ Nat.log 2 x := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    have h2 : x / 2 ^ Nat.log 2 x < 2 := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at hlt; linarith)
    omega
  have ht : x.testBit (Nat.log 2 x) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hq]; simp
  rw [h _ hlog] at ht
  exact Bool.false_ne_true ht

private lemma bit_lt_pow2_or (a b m : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) : a ||| b < 2 ^ m :=
  Nat.or_lt_two_pow ha hb

private lemma bit_lt_pow2_xor (a b m : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) : a ^^^ b < 2 ^ m :=
  Nat.xor_lt_two_pow ha hb

private lemma bit_lt_pow2_and_left (a b m : ℕ) (ha : a < 2 ^ m) : a &&& b < 2 ^ m :=
  lt_of_le_of_lt Nat.and_le_left ha

private lemma addM3_bool_disj (a0 a1 b0 b1 : Bool) :
    (!(a0 && a1)) = true → (!(b0 && b1)) = true →
    let z0 := a0 && b0
    let z1 := a1 && b1
    let p := (a0 && b1) || (a1 && b0)
    ((xor (a0 || b0 || z1) (z0 || p)) && (xor (a1 || b1 || z0) (z1 || p))) = false := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

private lemma addM3_bool_val (a0 a1 b0 b1 : Bool) :
    (!(a0 && a1)) = true → (!(b0 && b1)) = true →
    let z0 := a0 && b0
    let z1 := a1 && b1
    let p := (a0 && b1) || (a1 && b0)
    ((if xor (a0 || b0 || z1) (z0 || p) then (1 : ZMod 3) else 0) +
     (if xor (a1 || b1 || z0) (z1 || p) then 2 else 0)) =
    ((if a0 then 1 else 0) + (if a1 then 2 else 0)) +
    ((if b0 then 1 else 0) + (if b1 then 2 else 0)) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

private lemma and_eq_zero_testBit_not_and {a b k : ℕ} (h : a &&& b = 0) :
    (!(a.testBit k && b.testBit k)) = true := by
  have hk := congrArg (fun n => n.testBit k) h
  rw [Nat.testBit_and, Nat.zero_testBit] at hk
  rw [hk]; rfl

lemma addM3_valid (a0 a1 b0 b1 : ℕ) (ha : Valid2B a0 a1) (hb : Valid2B b0 b1) :
    Valid2B (addM3 a0 a1 b0 b1).1 (addM3 a0 a1 b0 b1).2 := by
  rcases ha with ⟨ha0, ha1, hda⟩
  rcases hb with ⟨hb0, hb1, hdb⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [addM3]
    exact bit_lt_pow2_xor _ _ _
      (bit_lt_pow2_or _ _ _ (bit_lt_pow2_or _ _ _ ha0 hb0) (bit_lt_pow2_and_left _ _ _ ha1))
      (bit_lt_pow2_or _ _ _ (bit_lt_pow2_and_left _ _ _ ha0)
        (bit_lt_pow2_or _ _ _ (bit_lt_pow2_and_left _ _ _ ha0) (bit_lt_pow2_and_left _ _ _ ha1)))
  · dsimp only [addM3]
    exact bit_lt_pow2_xor _ _ _
      (bit_lt_pow2_or _ _ _ (bit_lt_pow2_or _ _ _ ha1 hb1) (bit_lt_pow2_and_left _ _ _ ha0))
      (bit_lt_pow2_or _ _ _ (bit_lt_pow2_and_left _ _ _ ha1)
        (bit_lt_pow2_or _ _ _ (bit_lt_pow2_and_left _ _ _ ha0) (bit_lt_pow2_and_left _ _ _ ha1)))
  · apply Nat.eq_of_testBit_eq; intro k
    simp only [addM3, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.zero_testBit]
    exact addM3_bool_disj _ _ _ _
      (and_eq_zero_testBit_not_and hda) (and_eq_zero_testBit_not_and hdb)

lemma addM3_valBit (a0 a1 b0 b1 idx : ℕ) (ha : Valid2B a0 a1) (hb : Valid2B b0 b1) :
    valBit (addM3 a0 a1 b0 b1).1 (addM3 a0 a1 b0 b1).2 idx =
    valBit a0 a1 idx + valBit b0 b1 idx := by
  simp only [valBit, addM3, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
  exact addM3_bool_val _ _ _ _
    (and_eq_zero_testBit_not_and ha.2.2) (and_eq_zero_testBit_not_and hb.2.2)

lemma add8M3_valid (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1 : ℕ)
    (ha : Valid2B a0 a1) (hb : Valid2B b0 b1) (hc : Valid2B c0 c1) (hd : Valid2B d0 d1)
    (he : Valid2B e0 e1) (hf : Valid2B f0 f1) (hg : Valid2B g0 g1) (hh : Valid2B h0 h1) :
    Valid2B (add8M3 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1).1
            (add8M3 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1).2 := by
  dsimp only [add8M3]
  exact addM3_valid _ _ _ _
    (addM3_valid _ _ _ _ (addM3_valid _ _ _ _ ha hb) (addM3_valid _ _ _ _ hc hd))
    (addM3_valid _ _ _ _ (addM3_valid _ _ _ _ he hf) (addM3_valid _ _ _ _ hg hh))

lemma add8M3_valBit (a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1 idx : ℕ)
    (ha : Valid2B a0 a1) (hb : Valid2B b0 b1) (hc : Valid2B c0 c1) (hd : Valid2B d0 d1)
    (he : Valid2B e0 e1) (hf : Valid2B f0 f1) (hg : Valid2B g0 g1) (hh : Valid2B h0 h1) :
    valBit (add8M3 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1).1
           (add8M3 a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 f0 f1 g0 g1 h0 h1).2 idx =
    valBit a0 a1 idx + valBit b0 b1 idx + valBit c0 c1 idx + valBit d0 d1 idx +
    valBit e0 e1 idx + valBit f0 f1 idx + valBit g0 g1 idx + valBit h0 h1 idx := by
  have hs := addM3_valid _ _ _ _ ha hb
  have ht := addM3_valid _ _ _ _ hc hd
  have hu := addM3_valid _ _ _ _ he hf
  have hv := addM3_valid _ _ _ _ hg hh
  have hp := addM3_valid _ _ _ _ hs ht
  have hq := addM3_valid _ _ _ _ hu hv
  dsimp only [add8M3]
  rw [addM3_valBit _ _ _ _ _ hp hq, addM3_valBit _ _ _ _ _ hs ht, addM3_valBit _ _ _ _ _ hu hv,
      addM3_valBit _ _ _ _ _ ha hb, addM3_valBit _ _ _ _ _ hc hd,
      addM3_valBit _ _ _ _ _ he hf, addM3_valBit _ _ _ _ _ hg hh]
  ring

/-! ### Part 2: Bit-sliced mask lemmas -/

private lemma mkRep_lt_bound (w pat m : ℕ) (hpat : pat < 2 ^ w) :
    mkRep w pat m < 2 ^ (w * 2 ^ m) := by
  induction m with
  | zero => simp [mkRep, hpat]
  | succ m ih =>
    simp only [mkRep, Nat.shiftLeft_eq]
    have hexp : w * 2 ^ (m + 1) = w * 2 ^ m + w * 2 ^ m := by rw [pow_succ]; ring
    have h1 : mkRep w pat m < 2 ^ (w * 2 ^ (m + 1)) :=
      lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : mkRep w pat m * 2 ^ (w * 2 ^ m) < 2 ^ (w * 2 ^ (m + 1)) := by
      calc mkRep w pat m * 2 ^ (w * 2 ^ m)
          < 2 ^ (w * 2 ^ m) * 2 ^ (w * 2 ^ m) := Nat.mul_lt_mul_of_pos_right ih (by positivity)
        _ = 2 ^ (w * 2 ^ (m + 1)) := by rw [← pow_add, hexp]
    exact Nat.or_lt_two_pow h1 h2

lemma mkRep_testBit (w pat k idx : ℕ) (hpat : pat < 2 ^ w) (hidx : idx < w * 2 ^ k) :
    (mkRep w pat k).testBit idx = pat.testBit (idx % w) := by
  induction k generalizing idx with
  | zero =>
    simp only [mkRep, pow_zero, mul_one] at hidx ⊢
    rw [Nat.mod_eq_of_lt hidx]
  | succ k ih =>
    simp only [mkRep, Nat.testBit_or, Nat.shiftLeft_eq]
    by_cases h : idx < w * 2 ^ k
    · have hnot : ¬ (w * 2 ^ k ≤ idx) := by omega
      rw [Nat.testBit_mul_two_pow]
      simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
      exact ih idx h
    · have hle : w * 2 ^ k ≤ idx := by omega
      have hge : (mkRep w pat k).testBit idx = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (mkRep_lt_bound w pat k hpat)
          (Nat.pow_le_pow_right (by omega) hle))
      have hsub : idx - w * 2 ^ k < w * 2 ^ k := by
        have : w * 2 ^ (k + 1) = w * 2 ^ k + w * 2 ^ k := by rw [pow_succ]; ring
        omega
      rw [hge, Bool.false_or, Nat.testBit_mul_two_pow]
      simp only [hle, decide_true, Bool.true_and, ih _ hsub]
      congr 1
      have hadd : idx = (idx - w * 2 ^ k) + w * 2 ^ k := by omega
      conv_rhs => rw [hadd]
      rw [Nat.add_mul_mod_self_left]

lemma mkMU_lt (k : ℕ) (hk : k < 8) : mkMU k < 2 ^ 65536 := by
  unfold mkMU; dsimp only
  have hblk : 256 <<< k = 256 * 2 ^ k := by rw [Nat.shiftLeft_eq]
  rw [hblk, show (256 * 2 ^ k) <<< 1 = 256 * 2 ^ k * 2 by simp [Nat.shiftLeft_eq]]
  have hpat : ((1 <<< (256 * 2 ^ k)) - 1) <<< (256 * 2 ^ k) < 2 ^ (256 * 2 ^ k * 2) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ (256 * 2 ^ k) - 1 < 2 ^ (256 * 2 ^ k) := Nat.sub_lt (by positivity) (by omega)
    calc (2 ^ (256 * 2 ^ k) - 1) * 2 ^ (256 * 2 ^ k)
        < 2 ^ (256 * 2 ^ k) * 2 ^ (256 * 2 ^ k) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (256 * 2 ^ k * 2) := by rw [← pow_add]; congr 1; ring
  have hlt2 := mkRep_lt_bound _ _ (7 - k) hpat
  have heq : 256 * 2 ^ k * 2 * 2 ^ (7 - k) = 65536 := by
    have : 2 ^ k * 2 * 2 ^ (7 - k) = 2 ^ 8 := by
      calc 2 ^ k * 2 * 2 ^ (7 - k) = 2 ^ (k + 1 + (7 - k)) := by rw [pow_add, pow_add, pow_one]
        _ = 2 ^ 8 := by congr 1; omega
    linarith
  rwa [heq] at hlt2

lemma mkMV_lt (k : ℕ) (hk : k < 8) : mkMV k < 2 ^ 65536 := by
  unfold mkMV; dsimp only
  have hblk : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  rw [hblk, show (2 ^ k) <<< 1 = 2 ^ k * 2 by simp [Nat.shiftLeft_eq]]
  have hpat : ((1 <<< (2 ^ k)) - 1) <<< (2 ^ k) < 2 ^ (2 ^ k * 2) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ (2 ^ k) - 1 < 2 ^ (2 ^ k) := Nat.sub_lt (by positivity) (by omega)
    calc (2 ^ (2 ^ k) - 1) * 2 ^ (2 ^ k)
        < 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (2 ^ k * 2) := by rw [← pow_add]; congr 1; ring
  have hlt2 := mkRep_lt_bound _ _ (15 - k) hpat
  have heq : 2 ^ k * 2 * 2 ^ (15 - k) = 65536 := by
    calc 2 ^ k * 2 * 2 ^ (15 - k) = 2 ^ (k + 1 + (15 - k)) := by rw [pow_add, pow_add, pow_one]
      _ = 2 ^ 16 := by congr 1; omega
      _ = 65536 := by norm_num
  rwa [heq] at hlt2

private lemma testBit_block_pat (B m : ℕ) (hB : 0 < B) (hm : m < B * 2) :
    ((2 ^ B - 1) * 2 ^ B).testBit m = decide (B ≤ m) := by
  rw [Nat.testBit_mul_two_pow]
  by_cases hc : B ≤ m
  · have hlt : m - B < B := by omega
    simp [hc, Nat.testBit_two_pow_sub_one, hlt]
  · simp [hc]

lemma mkMU_testBit (i idx : ℕ) (hi : i < 8) (hidx : idx < 65536) :
    (mkMU i).testBit idx = (idx / 256).testBit i := by
  unfold mkMU; dsimp only
  have hblk : 256 <<< i = 256 * 2 ^ i := by rw [Nat.shiftLeft_eq]
  rw [hblk, show (256 * 2 ^ i) <<< 1 = 256 * 2 ^ i * 2 by simp [Nat.shiftLeft_eq]]
  set B := 256 * 2 ^ i
  have hBpos : 0 < B := by positivity
  have hpat_lt : ((1 <<< B) - 1) <<< B < 2 ^ (B * 2) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ B - 1 < 2 ^ B := Nat.sub_lt (by positivity) (by omega)
    calc (2 ^ B - 1) * 2 ^ B < 2 ^ B * 2 ^ B := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (B * 2) := by rw [← pow_add]; congr 1; ring
  have hbound : idx < (B * 2) * 2 ^ (7 - i) := by
    have : B * 2 * 2 ^ (7 - i) = 65536 := by
      have : 2 ^ i * 2 * 2 ^ (7 - i) = 2 ^ 8 := by
        calc 2 ^ i * 2 * 2 ^ (7 - i) = 2 ^ (i + 1 + (7 - i)) := by rw [pow_add, pow_add, pow_one]
          _ = 2 ^ 8 := by congr 1; omega
      change 256 * 2 ^ i * 2 * 2 ^ (7 - i) = 65536; linarith
    omega
  rw [mkRep_testBit _ _ _ _ hpat_lt hbound]
  simp only [Nat.shiftLeft_eq, one_mul]
  have hm : idx % (B * 2) < B * 2 := Nat.mod_lt _ (by omega)
  rw [testBit_block_pat B (idx % (B * 2)) hBpos hm]
  have hdiv_mod : idx % (B * 2) / B = (idx / B) % 2 := Nat.mod_mul_right_div_self idx B 2
  have hdiv_eq : (idx / 256) / 2 ^ i = idx / B := Nat.div_div_eq_div_mul idx 256 (2 ^ i)
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
  by_cases hc : B ≤ idx % (B * 2)
  · have h1 : 1 ≤ idx % (B * 2) / B := (Nat.le_div_iff_mul_le hBpos).mpr (by omega)
    have h2 : idx % (B * 2) / B < 2 := Nat.div_lt_of_lt_mul (by omega)
    simp [hc, show (idx / B) % 2 = 1 by omega]
  · have hq : idx % (B * 2) / B = 0 := Nat.div_eq_of_lt (by omega)
    simp [hc, show (idx / B) % 2 = 0 by omega]

lemma mkMV_testBit (j idx : ℕ) (hj : j < 8) (hidx : idx < 65536) :
    (mkMV j).testBit idx = (idx % 256).testBit j := by
  unfold mkMV; dsimp only
  have hblk : 1 <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
  rw [hblk, show (2 ^ j) <<< 1 = 2 ^ j * 2 by simp [Nat.shiftLeft_eq]]
  set B := 2 ^ j
  have hBpos : 0 < B := by positivity
  have hpat_lt : ((1 <<< B) - 1) <<< B < 2 ^ (B * 2) := by
    simp only [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ B - 1 < 2 ^ B := Nat.sub_lt (by positivity) (by omega)
    calc (2 ^ B - 1) * 2 ^ B < 2 ^ B * 2 ^ B := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (B * 2) := by rw [← pow_add]; congr 1; ring
  have hbound : idx < (B * 2) * 2 ^ (15 - j) := by
    have : B * 2 * 2 ^ (15 - j) = 65536 := by
      change 2 ^ j * 2 * 2 ^ (15 - j) = 65536
      calc 2 ^ j * 2 * 2 ^ (15 - j) = 2 ^ (j + 1 + (15 - j)) := by rw [pow_add, pow_add, pow_one]
        _ = 2 ^ 16 := by congr 1; omega
        _ = 65536 := by norm_num
    omega
  rw [mkRep_testBit _ _ _ _ hpat_lt hbound]
  simp only [Nat.shiftLeft_eq, one_mul]
  have hm : idx % (B * 2) < B * 2 := Nat.mod_lt _ (by omega)
  rw [testBit_block_pat B (idx % (B * 2)) hBpos hm]
  have hdvd : B * 2 ∣ 256 := by
    have : (256 : ℕ) = 2 ^ 8 := by norm_num
    rw [this]; change 2 ^ j * 2 ∣ 2 ^ 8; rw [← pow_succ]; exact Nat.pow_dvd_pow 2 (by omega)
  have hmod_eq : (idx % 256) % (B * 2) = idx % (B * 2) := Nat.mod_mod_of_dvd idx hdvd
  have hdiv_mod : idx % (B * 2) / B = (idx % 256 / B) % 2 := by
    rw [← hmod_eq]; exact Nat.mod_mul_right_div_self (idx % 256) B 2
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hc : B ≤ idx % (B * 2)
  · have h1 : 1 ≤ idx % (B * 2) / B := (Nat.le_div_iff_mul_le hBpos).mpr (by omega)
    have h2 : idx % (B * 2) / B < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hmod2 : idx % 256 / 2 ^ j % 2 = 1 := by change idx % 256 / B % 2 = 1; omega
    simp [hc, hmod2]
  · have hq : idx % (B * 2) / B = 0 := Nat.div_eq_of_lt (by omega)
    have hmod2 : idx % 256 / 2 ^ j % 2 = 0 := by change idx % 256 / B % 2 = 0; omega
    simp [hc, hmod2]

lemma getU_eq (i : ℕ) (hi : i < 8) : getU i = mkMU i := by
  interval_cases i <;> rfl

lemma getV_eq (i : ℕ) (hi : i < 8) : getV i = mkMV i := by
  interval_cases i <;> rfl

lemma all1_lt : all1 < 2 ^ 65536 := by
  unfold all1; rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.sub_lt (by positivity) (by omega)

lemma all1_testBit (idx : ℕ) (hidx : idx < 65536) : all1.testBit idx = true := by
  unfold all1; simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hidx]

lemma testBit_and_not (x m idx : ℕ) (hidx : idx < 65536) :
    (x &&& (all1 ^^^ m)).testBit idx = (x.testBit idx && !m.testBit idx) := by
  rw [Nat.testBit_and, Nat.testBit_xor, all1_testBit idx hidx]
  cases x.testBit idx <;> cases m.testBit idx <;> rfl

private lemma testBit_pow2_add_false (x r : ℕ) (hx : x.testBit r = false) :
    (x + 2 ^ r).testBit r = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at hx ⊢
  rw [Nat.add_div_right x (by positivity)]; simp at hx ⊢; omega

private lemma testBit_pow2_add_true (x r : ℕ) (hx : x.testBit r = true) :
    (x + 2 ^ r).testBit r = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at hx ⊢
  rw [Nat.add_div_right x (by positivity)]; simp at hx ⊢; omega

private lemma bit_ge_of_testBit_true {y r : ℕ} (hy : y.testBit r = true) : 2 ^ r ≤ y := by
  by_contra hlt; push Not at hlt
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt] at hy; simp at hy

private lemma testBit_pow2_sub_true {x r : ℕ} (hx : x.testBit r = true) :
    (x - 2 ^ r).testBit r = false := by
  have hge := bit_ge_of_testBit_true hx
  rw [Nat.testBit_eq_decide_div_mod_eq] at hx ⊢
  have := Nat.add_div_right (x - 2 ^ r) (by positivity : 0 < 2 ^ r)
  rw [Nat.sub_add_cancel hge] at this; simp at hx ⊢; omega

private lemma testBit_add_pow2_lt_256 (x k : ℕ) (hx : x < 256) (hk : k < 8)
    (hb : x.testBit k = false) : x + 2 ^ k < 256 := by
  by_contra hge; push Not at hge
  have h2k : 2 ^ k ∣ 256 := by
    have : (256 : ℕ) = 2 ^ 8 := by norm_num
    rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
  have hq : 2 ^ k * (256 / 2 ^ k) = 256 := Nat.mul_div_cancel' h2k
  have hq_val : 256 / 2 ^ k = 2 ^ (8 - k) := by
    have : (256 : ℕ) = 2 ^ 8 := by norm_num
    rw [this, Nat.pow_div (by omega) (by omega)]
  have hpos : 0 < 256 / 2 ^ k := by rw [hq_val]; positivity
  have hd : x / 2 ^ k = 256 / 2 ^ k - 1 := by
    have hlt1 : x / 2 ^ k < 256 / 2 ^ k := Nat.div_lt_of_lt_mul (by linarith)
    have hle1 : 256 / 2 ^ k - 1 ≤ x / 2 ^ k := by
      refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
      have : (256 / 2 ^ k - 1) * 2 ^ k = 256 - 2 ^ k := by
        rw [Nat.sub_mul, one_mul, mul_comm, hq]
      omega
    omega
  have heven : (256 / 2 ^ k) % 2 = 0 := by
    rw [hq_val, show 2 ^ (8 - k) = 2 * 2 ^ (7 - k) by rw [← pow_succ']; congr 1; omega]
    simp
  rw [Nat.testBit_eq_decide_div_mod_eq, hd] at hb
  simp at hb; omega

lemma testBit_shiftU (x k u v : ℕ) (hk : k < 8) (hu : u < 256) (hv : v < 256) :
    (((x &&& mkMU k) >>> (256 <<< k)).testBit (256 * u + v)) =
    (if u.testBit k then false else x.testBit (256 * (u + 2 ^ k) + v)) := by
  rw [Nat.shiftLeft_eq, Nat.testBit_shiftRight, Nat.testBit_and]
  have hidx : 256 * 2 ^ k + (256 * u + v) = 256 * (u + 2 ^ k) + v := by ring
  rw [hidx]
  by_cases hb : u.testBit k
  · simp only [hb, ite_true]
    by_cases hlt : u + 2 ^ k < 256
    · rw [mkMU_testBit k _ hk (by omega), show (256 * (u + 2 ^ k) + v) / 256 = u + 2 ^ k by omega,
          testBit_pow2_add_true u k hb, Bool.and_false]
    · have hf : (mkMU k).testBit (256 * (u + 2 ^ k) + v) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (mkMU_lt k hk)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hf, Bool.and_false]
  · simp only [hb, Bool.false_eq_true, ite_false]
    have hlt : u + 2 ^ k < 256 := testBit_add_pow2_lt_256 u k hu hk (Bool.eq_false_iff.mpr hb)
    rw [mkMU_testBit k _ hk (by omega), show (256 * (u + 2 ^ k) + v) / 256 = u + 2 ^ k by omega,
        testBit_pow2_add_false u k (Bool.eq_false_iff.mpr hb), Bool.and_true]

lemma testBit_shiftV (x k u v : ℕ) (hk : k < 8) (hu : u < 256) (hv : v < 256) :
    (((x &&& mkMV k) >>> (1 <<< k)).testBit (256 * u + v)) =
    (if v.testBit k then false else x.testBit (256 * u + (v + 2 ^ k))) := by
  rw [show 1 <<< k = 2 ^ k by simp [Nat.shiftLeft_eq], Nat.testBit_shiftRight, Nat.testBit_and]
  have hidx : 2 ^ k + (256 * u + v) = 256 * u + (v + 2 ^ k) := by ring
  rw [hidx]
  by_cases hb : v.testBit k
  · simp only [hb, ite_true]
    by_cases hlt : v + 2 ^ k < 256
    · have hmod : (256 * u + (v + 2 ^ k)) % 256 = v + 2 ^ k := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [mkMV_testBit k _ hk (by omega), hmod, testBit_pow2_add_true v k hb, Bool.and_false]
    · by_cases hbd : 256 * u + (v + 2 ^ k) < 65536
      · have h2k : 2 ^ k ≤ 128 := by
          have : (128 : ℕ) = 2 ^ 7 := by norm_num
          rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have hlt2 : v + 2 ^ k - 256 < 256 := by omega
        have hmod : (256 * u + (v + 2 ^ k)) % 256 = v + 2 ^ k - 256 := by
          rw [show 256 * u + (v + 2 ^ k) = 256 * (u + 1) + (v + 2 ^ k - 256) by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
        have hf : (v + 2 ^ k - 256).testBit k = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]
          exact decide_eq_false (by omega)
        rw [mkMV_testBit k _ hk hbd, hmod, hf, Bool.and_false]
      · have hf : (mkMV k).testBit (256 * u + (v + 2 ^ k)) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (mkMV_lt k hk)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hf, Bool.and_false]
  · simp only [hb, Bool.false_eq_true, ite_false]
    have hlt : v + 2 ^ k < 256 := testBit_add_pow2_lt_256 v k hv hk (Bool.eq_false_iff.mpr hb)
    have hmod : (256 * u + (v + 2 ^ k)) % 256 = v + 2 ^ k := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [mkMV_testBit k _ hk (by omega), hmod,
        testBit_pow2_add_false v k (Bool.eq_false_iff.mpr hb), Bool.and_true]

private lemma testBit_pow2_sub_eq_of_ne {x r k : ℕ} (hge : 2 ^ r ≤ x) (hx : x.testBit r = true)
    (hk : k ≠ r) : (x - 2 ^ r).testBit k = x.testBit k := by
  have h1 : x = (x - 2 ^ r) + 2 ^ r := (Nat.sub_add_cancel hge).symm
  have hsub : (x - 2 ^ r).testBit r = false := testBit_pow2_sub_true hx
  have hxor : (x - 2 ^ r) ^^^ 2 ^ r = (x - 2 ^ r) + 2 ^ r := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hj : j = r
    · subst hj; simp [hsub, testBit_pow2_add_false _ _ hsub]
    · simp only [hj, Ne.symm hj, decide_false, Bool.xor_false]
      by_cases hlt : j < r
      · have hd : 2 ^ r = 2 ^ j * 2 ^ (r - j) := by rw [← pow_add]; congr 1; omega
        have : ((x - 2 ^ r) + 2 ^ r) / 2 ^ j = (x - 2 ^ r) / 2 ^ j + 2 ^ (r - j) := by
          rw [hd, Nat.add_mul_div_left _ _ (by positivity)]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, this]
        have hev : 2 ^ (r - j) % 2 = 0 := by
          rw [show 2 ^ (r - j) = 2 * 2 ^ (r - j - 1) by rw [← pow_succ']; congr 1; omega]; simp
        simp [Nat.add_mod, hev]
      · have hgt : r < j := by omega
        have hlt_r : (x - 2 ^ r) % 2 ^ j + 2 ^ r < 2 ^ j := by
          have hmod_r : ((x - 2 ^ r) / 2 ^ r) % 2 = 0 := by
            rw [Nat.testBit_eq_decide_div_mod_eq] at hsub; simpa using hsub
          have h2j : 2 ^ j = 2 ^ r * 2 * 2 ^ (j - r - 1) := by
            calc 2 ^ j = 2 ^ (r + 1 + (j - r - 1)) := by congr 1; omega
              _ = 2 ^ r * 2 * 2 ^ (j - r - 1) := by rw [pow_add, pow_add, pow_one]
          have hq : ((x - 2 ^ r) % 2 ^ j) / 2 ^ r < 2 ^ (j - r) := by
            have : (x - 2 ^ r) % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
            exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; convert this using 2; omega)
          have hqb : (((x - 2 ^ r) % 2 ^ j) / 2 ^ r) % 2 = 0 := by
            have hd2 : 2 ^ r * 2 ∣ 2 ^ j := ⟨2 ^ (j - r - 1), h2j⟩
            have h1' : (((x - 2 ^ r) % 2 ^ j) / 2 ^ r) % 2 = (((x - 2 ^ r) % 2 ^ j) % (2 ^ r * 2)) / 2 ^ r :=
              (Nat.mod_mul_right_div_self _ _ _).symm
            rw [h1', Nat.mod_mod_of_dvd _ hd2, Nat.mod_mul_right_div_self, hmod_r]
          have hmul := Nat.div_add_mod ((x - 2 ^ r) % 2 ^ j) (2 ^ r)
          have hrem := Nat.mod_lt ((x - 2 ^ r) % 2 ^ j) (by positivity : 0 < 2 ^ r)
          have h2r_le : 2 ^ r * (((x - 2 ^ r) % 2 ^ j) / 2 ^ r + 2) ≤ 2 ^ j := by
            have hev_j : 2 ^ (j - r) % 2 = 0 := by
              rw [show 2 ^ (j - r) = 2 * 2 ^ (j - r - 1) by rw [← pow_succ']; congr 1; omega]; simp
            have hstep : ((x - 2 ^ r) % 2 ^ j) / 2 ^ r + 2 ≤ 2 ^ (j - r) := by omega
            calc 2 ^ r * (((x - 2 ^ r) % 2 ^ j) / 2 ^ r + 2)
                ≤ 2 ^ r * 2 ^ (j - r) := Nat.mul_le_mul_left _ hstep
              _ = 2 ^ j := by rw [← pow_add]; congr 1; omega
          rw [mul_add, mul_two] at h2r_le; omega
        have : ((x - 2 ^ r) + 2 ^ r) / 2 ^ j = (x - 2 ^ r) / 2 ^ j := by
          have hm := Nat.div_add_mod (x - 2 ^ r) (2 ^ j)
          rw [show (x - 2 ^ r) + 2 ^ r = 2 ^ j * ((x - 2 ^ r) / 2 ^ j) + ((x - 2 ^ r) % 2 ^ j + 2 ^ r) by linarith]
          rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_r, add_zero]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, this]
  have hx' : x = (x - 2 ^ r) ^^^ 2 ^ r := h1.trans hxor.symm
  conv_rhs => rw [hx']
  rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (Ne.symm hk), Bool.xor_false]

private lemma testBit_add_pow2_eq_of_ne {x r k : ℕ} (hx : x.testBit r = false) (hk : k ≠ r) :
    (x + 2 ^ r).testBit k = x.testBit k := by
  have hge : 2 ^ r ≤ x + 2 ^ r := by omega
  have ht : (x + 2 ^ r).testBit r = true := testBit_pow2_add_false x r hx
  simpa using (testBit_pow2_sub_eq_of_ne hge ht hk).symm

/-! ### Part 3: Generic bit-pair swap lemmas -/

lemma testBit_swapBit_pair (x ma mb d idx : ℕ)
    (ha_lt : ma < 2 ^ 65536) (hb_lt : mb < 2 ^ 65536) (hidx : idx < 65536)
    (hstep01 : ∀ i < 65536, ma.testBit i = false → mb.testBit i = true →
      i + d < 65536 ∧ ma.testBit (i + d) = true ∧ mb.testBit (i + d) = false)
    (hstep10 : ∀ i < 65536, ma.testBit i = true → mb.testBit i = false →
      d ≤ i ∧ ma.testBit (i - d) = false ∧ mb.testBit (i - d) = true)
    (hrev01 : ∀ i < 65536, d ≤ i → ma.testBit (i - d) = false → mb.testBit (i - d) = true →
      ma.testBit i = true ∧ mb.testBit i = false)
    (hrev10 : ∀ i < 65536, i + d < 65536 → ma.testBit (i + d) = true → mb.testBit (i + d) = false →
      ma.testBit i = false ∧ mb.testBit i = true) :
    let m01 := (all1 ^^^ ma) &&& mb
    let m10 := ma &&& (all1 ^^^ mb)
    let mk := all1 ^^^ (m01 ||| m10)
    ((x &&& mk) ||| ((x &&& m01) <<< d) ||| ((x &&& m10) >>> d)).testBit idx =
    if ma.testBit idx = mb.testBit idx then x.testBit idx
    else if ma.testBit idx = true then x.testBit (idx - d)
    else x.testBit (idx + d) := by
  intro m01 m10 mk
  have hm01_lt : m01 < 2 ^ 65536 := lt_of_le_of_lt Nat.and_le_right hb_lt
  have hm10_lt : m10 < 2 ^ 65536 := lt_of_le_of_lt Nat.and_le_left ha_lt
  have hm01_tb : ∀ i < 65536, m01.testBit i = (!ma.testBit i && mb.testBit i) := fun i hi => by
    simp only [m01, Nat.testBit_and, Nat.testBit_xor, all1_testBit i hi]
    cases ma.testBit i <;> cases mb.testBit i <;> rfl
  have hm10_tb : ∀ i < 65536, m10.testBit i = (ma.testBit i && !mb.testBit i) := fun i hi => by
    simp only [m10, Nat.testBit_and, Nat.testBit_xor, all1_testBit i hi]
    cases ma.testBit i <;> cases mb.testBit i <;> rfl
  have hmk_tb : mk.testBit idx = (ma.testBit idx == mb.testBit idx) := by
    simp only [mk, Nat.testBit_xor, all1_testBit idx hidx, Nat.testBit_or, hm01_tb idx hidx, hm10_tb idx hidx]
    cases ma.testBit idx <;> cases mb.testBit idx <;> rfl
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and (x := x) (y := mk), hmk_tb,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm d idx,
      Nat.testBit_and (x := x) (y := m01), Nat.testBit_and (x := x) (y := m10)]
  have hrev01_f : (ma.testBit idx = false ∨ mb.testBit idx = true) →
      (¬ (d ≤ idx) ∨ m01.testBit (idx - d) = false) := fun h => by
    by_cases hle : d ≤ idx
    · right; rw [hm01_tb _ (by omega)]
      cases hma : ma.testBit (idx - d) <;> cases hmb : mb.testBit (idx - d)
      · rfl
      · exfalso; have := hrev01 idx hidx hle hma hmb; rcases h with h | h <;> simp_all
      · rfl
      · rfl
    · left; exact hle
  have hrev10_f : (ma.testBit idx = true ∨ mb.testBit idx = false) →
      m10.testBit (idx + d) = false := fun h => by
    by_cases hlt : idx + d < 65536
    · rw [hm10_tb _ hlt]
      cases hma : ma.testBit (idx + d) <;> cases hmb : mb.testBit (idx + d)
      · rfl
      · rfl
      · exfalso; have := hrev10 idx hidx hlt hma hmb; rcases h with h | h <;> simp_all
      · rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm10_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  cases ha : ma.testBit idx <;> cases hb : mb.testBit idx
  · rcases hrev01_f (Or.inl ha) with h1 | h1 <;> simp [h1, hrev10_f (Or.inr hb)]
  · have hsp := hstep01 idx hidx ha hb
    have h2 : m10.testBit (idx + d) = true := by rw [hm10_tb _ hsp.1, hsp.2.1, hsp.2.2]; rfl
    rcases hrev01_f (Or.inl ha) with h1 | h1 <;> simp [h1, h2]
  · have hsp := hstep10 idx hidx ha hb
    have h1 : m01.testBit (idx - d) = true := by rw [hm01_tb _ (by omega), hsp.2.1, hsp.2.2]; rfl
    simp [hsp.1, h1, hrev10_f (Or.inl ha)]
  · rcases hrev01_f (Or.inr hb) with h1 | h1 <;> simp [h1, hrev10_f (Or.inl ha)]

private lemma swapBit_lt_pow2 (x ma mb d : ℕ)
    (hx : x < 2 ^ 65536) (ha_lt : ma < 2 ^ 65536) (hb_lt : mb < 2 ^ 65536)
    (hstep01 : ∀ i < 65536, ma.testBit i = false → mb.testBit i = true →
      i + d < 65536 ∧ ma.testBit (i + d) = true ∧ mb.testBit (i + d) = false) :
    let m01 := (all1 ^^^ ma) &&& mb
    let m10 := ma &&& (all1 ^^^ mb)
    let mk := all1 ^^^ (m01 ||| m10)
    ((x &&& mk) ||| ((x &&& m01) <<< d) ||| ((x &&& m10) >>> d)) < 2 ^ 65536 := by
  intro m01 m10 mk
  refine lt_two_pow_of_testBit_ge_false fun i hi => ?_
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and (x := x) (y := mk),
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm d i,
      Nat.testBit_and (x := x) (y := m01), Nat.testBit_and (x := x) (y := m10)]
  have hx_f : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))
  have hx_r : x.testBit (i + d) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  have hm01_f : ¬ (d ≤ i) ∨ m01.testBit (i - d) = false := by
    by_cases hle : d ≤ i
    · right
      by_cases hlt : i - d < 65536
      · simp only [m01, Nat.testBit_and, Nat.testBit_xor, all1_testBit _ hlt]
        cases hma : ma.testBit (i - d) <;> cases hmb : mb.testBit (i - d)
        · rfl
        · exfalso; have := hstep01 (i - d) hlt hma hmb; omega
        · rfl
        · rfl
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt Nat.and_le_right hb_lt)
          (Nat.pow_le_pow_right (by omega) (by omega)))
    · left; exact hle
  rcases hm01_f with h | h <;> simp [hx_f, hx_r, h]

private lemma swapBit_pair_and_comm (x ma mb d : ℕ) :
    ((x &&& (all1 ^^^ ((all1 ^^^ mb) &&& ma ||| mb &&& (all1 ^^^ ma)))) |||
      ((x &&& ((all1 ^^^ mb) &&& ma)) >>> d) |||
      ((x &&& (mb &&& (all1 ^^^ ma))) <<< d)) =
    ((x &&& (all1 ^^^ ((all1 ^^^ ma) &&& mb ||| ma &&& (all1 ^^^ mb)))) |||
      ((x &&& ((all1 ^^^ ma) &&& mb)) <<< d) |||
      ((x &&& (ma &&& (all1 ^^^ mb))) >>> d)) := by
  have h1 : (all1 ^^^ mb) &&& ma = ma &&& (all1 ^^^ mb) := Nat.and_comm _ _
  have h2 : mb &&& (all1 ^^^ ma) = (all1 ^^^ ma) &&& mb := Nat.and_comm _ _
  rw [h1, h2, Nat.or_comm (ma &&& (all1 ^^^ mb)) ((all1 ^^^ ma) &&& mb)]
  rw [Nat.or_assoc, Nat.or_assoc]
  congr 1; exact Nat.or_comm _ _

private lemma maskPair_step01_UV (r : ℕ) (hr : r < 8) :
    let d := 256 * 2 ^ r - 2 ^ r
    ∀ i < 65536, (mkMU r).testBit i = false → (mkMV r).testBit i = true →
      i + d < 65536 ∧ (mkMU r).testBit (i + d) = true ∧ (mkMV r).testBit (i + d) = false := by
  intro d i hi ha hb
  set u := i / 256; set v := i % 256
  have hu : u < 256 := by omega
  have hv : v < 256 := by omega
  have ha' : u.testBit r = false := by rwa [mkMU_testBit r i hr hi] at ha
  have hb' : v.testBit r = true := by rwa [mkMV_testBit r i hr hi] at hb
  have hgv : 2 ^ r ≤ v := bit_ge_of_testBit_true hb'
  have hlu : u + 2 ^ r < 256 := testBit_add_pow2_lt_256 u r hu hr ha'
  have hsum : i + d = 256 * (u + 2 ^ r) + (v - 2 ^ r) := by
    have h1 : 2 ^ r ≤ 256 * 2 ^ r := Nat.le_mul_of_pos_left _ (by omega)
    have hi_eq : i = 256 * u + v := (Nat.div_add_mod i 256).symm
    change i + (256 * 2 ^ r - 2 ^ r) = _; zify [h1, hgv]; linarith
  have hbd : i + d < 65536 := by
    have hv2 : v - 2 ^ r < 256 := by omega
    omega
  refine ⟨hbd, ?_, ?_⟩
  · rw [mkMU_testBit r _ hr hbd, hsum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    exact testBit_pow2_add_false u r ha'
  · rw [mkMV_testBit r _ hr hbd, hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact testBit_pow2_sub_true hb'

private lemma maskPair_step10_UV (r : ℕ) (hr : r < 8) :
    let d := 256 * 2 ^ r - 2 ^ r
    ∀ i < 65536, (mkMU r).testBit i = true → (mkMV r).testBit i = false →
      d ≤ i ∧ (mkMU r).testBit (i - d) = false ∧ (mkMV r).testBit (i - d) = true := by
  intro d i hi ha hb
  set u := i / 256; set v := i % 256
  have hu : u < 256 := by omega
  have hv : v < 256 := by omega
  have ha' : u.testBit r = true := by rwa [mkMU_testBit r i hr hi] at ha
  have hb' : v.testBit r = false := by rwa [mkMV_testBit r i hr hi] at hb
  have hgu : 2 ^ r ≤ u := bit_ge_of_testBit_true ha'
  have hlv : v + 2 ^ r < 256 := testBit_add_pow2_lt_256 v r hv hr hb'
  have hi_eq : i = 256 * u + v := (Nat.div_add_mod i 256).symm
  have hle : d ≤ i := by
    have : 256 * 2 ^ r ≤ 256 * u := Nat.mul_le_mul_left 256 hgu
    change 256 * 2 ^ r - 2 ^ r ≤ i; omega
  have hsub : i - d = 256 * (u - 2 ^ r) + (v + 2 ^ r) := by
    have h1 : 2 ^ r ≤ 256 * 2 ^ r := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 256 * 2 ^ r - 2 ^ r ≤ i := hle
    change i - (256 * 2 ^ r - 2 ^ r) = _; zify [h2, hgu, h1]; ring_nf; linarith
  have hbd : i - d < 65536 := by omega
  refine ⟨hle, ?_, ?_⟩
  · rw [mkMU_testBit r _ hr hbd, hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlv, add_zero]
    exact testBit_pow2_sub_true ha'
  · rw [mkMV_testBit r _ hr hbd, hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlv]
    exact testBit_pow2_add_false v r hb'

lemma swapBit_r_lt (x r : ℕ) (hr : r < 8) (hx : x < 2 ^ 65536) :
    let mu := mkMU r; let mv := mkMV r
    let m01 := (all1 ^^^ mu) &&& mv; let m10 := mu &&& (all1 ^^^ mv)
    let mk := all1 ^^^ (m01 ||| m10); let d := 255 * 2 ^ r
    ((x &&& mk) ||| ((x &&& m01) <<< d) ||| ((x &&& m10) >>> d)) < 2 ^ 65536 := by
  have hd : 255 * 2 ^ r = 256 * 2 ^ r - 2 ^ r := by omega
  rw [hd]
  exact swapBit_lt_pow2 x (mkMU r) (mkMV r) _ hx (mkMU_lt r hr) (mkMV_lt r hr) (maskPair_step01_UV r hr)

lemma testBit_swapBit_r (x r u v : ℕ) (hr : r < 8) (hu : u < 256) (hv : v < 256) :
    let mu := mkMU r; let mv := mkMV r
    let m01 := (all1 ^^^ mu) &&& mv; let m10 := mu &&& (all1 ^^^ mv)
    let mk := all1 ^^^ (m01 ||| m10); let d := 255 * 2 ^ r
    ((x &&& mk) ||| ((x &&& m01) <<< d) ||| ((x &&& m10) >>> d)).testBit (256 * u + v) =
    if u.testBit r = v.testBit r then x.testBit (256 * u + v)
    else if u.testBit r = true then x.testBit (256 * (u - 2 ^ r) + (v + 2 ^ r))
    else x.testBit (256 * (u + 2 ^ r) + (v - 2 ^ r)) := by
  intro mu mv m01 m10 mk d
  have hd_eq : d = 256 * 2 ^ r - 2 ^ r := by omega
  have hstep := testBit_swapBit_pair x mu mv d (256 * u + v) (mkMU_lt r hr) (mkMV_lt r hr) (by omega)
    (by simpa [← hd_eq] using maskPair_step01_UV r hr)
    (by simpa [← hd_eq] using maskPair_step10_UV r hr)
    (fun i hi hle ha hb => by
      have hi' : i - d < 65536 := by omega
      have hsp := maskPair_step01_UV r hr (i - d) hi' ha hb
      rw [← hd_eq, Nat.sub_add_cancel hle] at hsp; exact ⟨hsp.2.1, hsp.2.2⟩)
    (fun i hi hlt ha hb => by
      have hsp := maskPair_step10_UV r hr (i + d) hlt ha hb
      rw [← hd_eq, Nat.add_sub_cancel] at hsp; exact ⟨hsp.2.1, hsp.2.2⟩)
  have hdiv : (256 * u + v) / 256 = u := by omega
  have hmod : (256 * u + v) % 256 = v := by omega
  rw [mkMU_testBit r _ hr (by omega), mkMV_testBit r _ hr (by omega), hdiv, hmod] at hstep
  rw [hstep]
  by_cases heq : u.testBit r = v.testBit r
  · simp [heq]
  · by_cases hu_r : u.testBit r = true
    · have hv_r : v.testBit r = false := by cases h : v.testBit r <;> simp_all
      have hgu : 2 ^ r ≤ u := bit_ge_of_testBit_true hu_r
      have hsub : 256 * u + v - d = 256 * (u - 2 ^ r) + (v + 2 ^ r) := by
        have h1 : 255 * 2 ^ r ≤ 256 * u + v := by
          have := Nat.mul_le_mul_left 256 hgu; omega
        change 256 * u + v - 255 * 2 ^ r = _; zify [h1, hgu]; ring
      simp [hu_r, hv_r, hsub]
    · have hu_f : u.testBit r = false := Bool.eq_false_iff.mpr hu_r
      have hv_r : v.testBit r = true := by cases h : v.testBit r <;> simp_all
      have hgv : 2 ^ r ≤ v := bit_ge_of_testBit_true hv_r
      have hadd : 256 * u + v + d = 256 * (u + 2 ^ r) + (v - 2 ^ r) := by
        change 256 * u + v + 255 * 2 ^ r = _; zify [hgv]; ring
      simp [hu_f, hv_r, hadd]

private lemma pow2_lt_256 {k : ℕ} (hk : k < 8) : 2 ^ k < 256 := by
  have h1 : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma maskPair_step01_U (a b : ℕ) (ha : a < b) (hb : b < 8) :
    let d := 256 * (2 ^ b - 2 ^ a)
    ∀ i < 65536, (mkMU b).testBit i = false → (mkMU a).testBit i = true →
      i + d < 65536 ∧ (mkMU b).testBit (i + d) = true ∧ (mkMU a).testBit (i + d) = false := by
  intro d i hi hbb hba
  set u := i / 256; set v := i % 256
  have hu : u < 256 := by omega
  have hv : v < 256 := by omega
  have hlt_p : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) ha
  have hb' : u.testBit b = false := by rwa [mkMU_testBit b i hb hi] at hbb
  have ha' : u.testBit a = true := by rwa [mkMU_testBit a i (by omega) hi] at hba
  have hga : 2 ^ a ≤ u := bit_ge_of_testBit_true ha'
  have hlb : u + 2 ^ b < 256 := testBit_add_pow2_lt_256 u b hu hb hb'
  have hsum : i + d = 256 * (u - 2 ^ a + 2 ^ b) + v := by
    have hi_eq : i = 256 * u + v := (Nat.div_add_mod i 256).symm
    change i + 256 * (2 ^ b - 2 ^ a) = _; zify [hga, hlt_p.le]; linarith
  have hbd : i + d < 65536 := by
    have h1 : u - 2 ^ a + 2 ^ b < 256 := by have := Nat.sub_le u (2 ^ a); omega
    rw [hsum]; omega
  have hsub_a : (u - 2 ^ a).testBit a = false := testBit_pow2_sub_true ha'
  have hsub_b : (u - 2 ^ a).testBit b = false := by
    rw [testBit_pow2_sub_eq_of_ne hga ha' (by omega)]; exact hb'
  refine ⟨hbd, ?_, ?_⟩
  · rw [mkMU_testBit b _ hb hbd, hsum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero]
    exact testBit_pow2_add_false _ b hsub_b
  · rw [mkMU_testBit a _ (by omega) hbd, hsum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero,
        testBit_add_pow2_eq_of_ne hsub_b (by omega), hsub_a]

private lemma maskPair_step10_U (a b : ℕ) (ha : a < b) (hb : b < 8) :
    let d := 256 * (2 ^ b - 2 ^ a)
    ∀ i < 65536, (mkMU b).testBit i = true → (mkMU a).testBit i = false →
      d ≤ i ∧ (mkMU b).testBit (i - d) = false ∧ (mkMU a).testBit (i - d) = true := by
  intro d i hi hbb hba
  set u := i / 256; set v := i % 256
  have hu : u < 256 := by omega
  have hv : v < 256 := by omega
  have hlt_p : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) ha
  have hb' : u.testBit b = true := by rwa [mkMU_testBit b i hb hi] at hbb
  have ha' : u.testBit a = false := by rwa [mkMU_testBit a i (by omega) hi] at hba
  have hgb : 2 ^ b ≤ u := bit_ge_of_testBit_true hb'
  have hi_eq : i = 256 * u + v := (Nat.div_add_mod i 256).symm
  have hle : d ≤ i := by
    have h1 : 2 ^ b - 2 ^ a ≤ u := by have := Nat.sub_le (2 ^ b) (2 ^ a); omega
    have h2 : 256 * (2 ^ b - 2 ^ a) ≤ 256 * u := Nat.mul_le_mul_left 256 h1
    change 256 * (2 ^ b - 2 ^ a) ≤ i; omega
  have hsub : i - d = 256 * (u - 2 ^ b + 2 ^ a) + v := by
    have h2 : 256 * (2 ^ b - 2 ^ a) ≤ i := hle
    change i - 256 * (2 ^ b - 2 ^ a) = _; zify [h2, hgb, hlt_p.le]; ring_nf; linarith
  have hbd : i - d < 65536 := by omega
  have hsub_a : (u - 2 ^ b).testBit a = false := by
    rw [testBit_pow2_sub_eq_of_ne hgb hb' (by omega)]; exact ha'
  have hsub_b : (u - 2 ^ b).testBit b = false := testBit_pow2_sub_true hb'
  refine ⟨hle, ?_, ?_⟩
  · rw [mkMU_testBit b _ hb hbd, hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero,
        testBit_add_pow2_eq_of_ne hsub_a (by omega), hsub_b]
  · rw [mkMU_testBit a _ (by omega) hbd, hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, add_zero,
        testBit_pow2_add_false _ a hsub_a]

private lemma maskPair_step01_V (a b : ℕ) (ha : a < b) (hb : b < 8) :
    let d := 2 ^ b - 2 ^ a
    ∀ i < 65536, (mkMV b).testBit i = false → (mkMV a).testBit i = true →
      i + d < 65536 ∧ (mkMV b).testBit (i + d) = true ∧ (mkMV a).testBit (i + d) = false := by
  intro d i hi hbb hba
  set u := i / 256; set v := i % 256
  have hu : u < 256 := by omega
  have hv : v < 256 := by omega
  have hlt_p : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) ha
  have hb' : v.testBit b = false := by rwa [mkMV_testBit b i hb hi] at hbb
  have ha' : v.testBit a = true := by rwa [mkMV_testBit a i (by omega) hi] at hba
  have hga : 2 ^ a ≤ v := bit_ge_of_testBit_true ha'
  have hlb : v + 2 ^ b < 256 := testBit_add_pow2_lt_256 v b hv hb hb'
  have hi_eq : i = 256 * u + v := (Nat.div_add_mod i 256).symm
  have hsum : i + d = 256 * u + (v - 2 ^ a + 2 ^ b) := by
    change i + (2 ^ b - 2 ^ a) = _; zify [hga, hlt_p.le]; linarith
  have hlv : v - 2 ^ a + 2 ^ b < 256 := by have := Nat.sub_le v (2 ^ a); omega
  have hbd : i + d < 65536 := by
    rw [hsum]; omega
  have hsub_a : (v - 2 ^ a).testBit a = false := testBit_pow2_sub_true ha'
  have hsub_b : (v - 2 ^ a).testBit b = false := by
    rw [testBit_pow2_sub_eq_of_ne hga ha' (by omega)]; exact hb'
  refine ⟨hbd, ?_, ?_⟩
  · rw [mkMV_testBit b _ hb hbd, hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlv]
    exact testBit_pow2_add_false _ b hsub_b
  · rw [mkMV_testBit a _ (by omega) hbd, hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlv,
        testBit_add_pow2_eq_of_ne hsub_b (by omega), hsub_a]

private lemma maskPair_step10_V (a b : ℕ) (ha : a < b) (hb : b < 8) :
    let d := 2 ^ b - 2 ^ a
    ∀ i < 65536, (mkMV b).testBit i = true → (mkMV a).testBit i = false →
      d ≤ i ∧ (mkMV b).testBit (i - d) = false ∧ (mkMV a).testBit (i - d) = true := by
  intro d i hi hbb hba
  set u := i / 256; set v := i % 256
  have hu : u < 256 := by omega
  have hv : v < 256 := by omega
  have hlt_p : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) ha
  have hb' : v.testBit b = true := by rwa [mkMV_testBit b i hb hi] at hbb
  have ha' : v.testBit a = false := by rwa [mkMV_testBit a i (by omega) hi] at hba
  have hgb : 2 ^ b ≤ v := bit_ge_of_testBit_true hb'
  have hi_eq : i = 256 * u + v := (Nat.div_add_mod i 256).symm
  have hle : d ≤ i := by
    have h1 : 2 ^ b - 2 ^ a ≤ v := by have := Nat.sub_le (2 ^ b) (2 ^ a); omega
    change 2 ^ b - 2 ^ a ≤ i; omega
  have hsub : i - d = 256 * u + (v - 2 ^ b + 2 ^ a) := by
    have h2 : 2 ^ b - 2 ^ a ≤ i := hle
    change i - (2 ^ b - 2 ^ a) = _; zify [h2, hgb, hlt_p.le]; ring_nf; linarith
  have hbd : i - d < 65536 := by omega
  have hsub_a : (v - 2 ^ b).testBit a = false := by
    rw [testBit_pow2_sub_eq_of_ne hgb hb' (by omega)]; exact ha'
  have hsub_b : (v - 2 ^ b).testBit b = false := testBit_pow2_sub_true hb'
  refine ⟨hle, ?_, ?_⟩
  · rw [mkMV_testBit b _ hb hbd, hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
        testBit_add_pow2_eq_of_ne hsub_a (by omega), hsub_b]
  · rw [mkMV_testBit a _ (by omega) hbd, hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
        testBit_pow2_add_false _ a hsub_a]

/-- Swap two bits `a, b : Fin 8` inside a `MaskF`. -/
def swapMask (a b : Fin 8) (u : MaskF) : MaskF := u.map (Equiv.swap a b).toEmbedding

lemma maskCode_insert {i : Fin 8} {u : MaskF} (hi : i ∉ u) :
    maskCode (insert i u) = maskCode u + 2 ^ i.val := by
  unfold maskCode; rw [Finset.sum_insert hi, add_comm]

lemma maskCode_erase {i : Fin 8} {u : MaskF} (hi : i ∈ u) :
    maskCode (u.erase i) = maskCode u - 2 ^ i.val := by
  have := Finset.add_sum_erase u (fun j : Fin 8 => 2 ^ j.val) hi
  change 2 ^ i.val + maskCode (u.erase i) = maskCode u at this
  omega

lemma maskCode_swapMask_of_eq {a b : Fin 8} {u : MaskF} (h : (a ∈ u) ↔ (b ∈ u)) :
    swapMask a b u = u := by
  ext x; simp only [swapMask, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hya : y = a
    · subst hya; simpa using h.mp hy
    · by_cases hyb : y = b
      · subst hyb; simpa using h.mpr hy
      · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
  · intro hx
    refine ⟨Equiv.swap a b x, ?_, Equiv.swap_apply_self a b x⟩
    by_cases hxa : x = a
    · subst hxa; simpa using h.mp hx
    · by_cases hxb : x = b
      · subst hxb; simpa using h.mpr hx
      · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma maskCode_swapMask_ab {a b : Fin 8} {u : MaskF} (hne : a ≠ b) (ha : a ∈ u) (hb : b ∉ u) :
    maskCode (swapMask a b u) = maskCode u - 2 ^ a.val + 2 ^ b.val := by
  have heq : swapMask a b u = insert b (u.erase a) := by
    ext x; simp only [swapMask, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hya : y = a
      · subst hya; left; simp
      · right; refine ⟨?_, ?_⟩
        · intro heq; simp only [Equiv.swap_apply_def] at heq; split_ifs at heq <;> simp_all
        · by_cases hyb : y = b
          · subst hyb; exact absurd hy hb
          · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
    · rintro (rfl | ⟨hxa, hxu⟩)
      · exact ⟨a, ha, Equiv.swap_apply_left a x⟩
      · have hxb : x ≠ b := fun heq => by subst heq; exact hb hxu
        exact ⟨x, hxu, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
  rw [heq, maskCode_insert (by simp [hne.symm, hb]), maskCode_erase ha]

lemma swapU_lt (a b x : ℕ) (ha : a < b) (hb : b < 8) (hx : x < 2 ^ 65536) :
    swapU a b x < 2 ^ 65536 := by
  have hd_eq : (256 <<< b) - (256 <<< a) = 256 * (2 ^ b - 2 ^ a) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  unfold swapU; dsimp only
  rw [getU_eq a (by omega), getU_eq b hb, hd_eq, swapBit_pair_and_comm]
  exact swapBit_lt_pow2 x (mkMU b) (mkMU a) _ hx (mkMU_lt b hb) (mkMU_lt a (by omega))
    (maskPair_step01_U a b ha hb)

lemma swapV_lt (a b x : ℕ) (ha : a < b) (hb : b < 8) (hx : x < 2 ^ 65536) :
    swapV a b x < 2 ^ 65536 := by
  have hd_eq : (1 <<< b) - (1 <<< a) = 2 ^ b - 2 ^ a := by
    simp [Nat.shiftLeft_eq]
  unfold swapV; dsimp only
  rw [getV_eq a (by omega), getV_eq b hb, hd_eq, swapBit_pair_and_comm]
  exact swapBit_lt_pow2 x (mkMV b) (mkMV a) _ hx (mkMV_lt b hb) (mkMV_lt a (by omega))
    (maskPair_step01_V a b ha hb)

lemma swapU_testBit (x : ℕ) (a b : Fin 8) (hab : a.val < b.val) (u v : MaskF) :
    (swapU a.val b.val x).testBit (codeOf (u, v)) =
    x.testBit (codeOf (swapMask a b u, v)) := by
  have hlt_p : 2 ^ a.val < 2 ^ b.val := Nat.pow_lt_pow_right (by omega) hab
  have hd_eq : (256 <<< b.val) - (256 <<< a.val) = 256 * (2 ^ b.val - 2 ^ a.val) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  unfold swapU codeOf; dsimp only
  rw [getU_eq a.val (by omega), getU_eq b.val b.isLt, hd_eq, swapBit_pair_and_comm]
  set ma := mkMU b.val; set mb := mkMU a.val; set d := 256 * (2 ^ b.val - 2 ^ a.val)
  have hres := testBit_swapBit_pair x ma mb d (256 * maskCode u + maskCode v)
    (mkMU_lt b.val b.isLt) (mkMU_lt a.val (by omega))
    (by have := maskCode_lt u; have := maskCode_lt v; omega)
    (maskPair_step01_U a.val b.val hab b.isLt)
    (maskPair_step10_U a.val b.val hab b.isLt)
    (fun i hi hle ha' hb' => by
      have hi' : i - d < 65536 := by omega
      have hsp := maskPair_step01_U a.val b.val hab b.isLt (i - d) hi' ha' hb'
      rw [Nat.sub_add_cancel hle] at hsp; exact ⟨hsp.2.1, hsp.2.2⟩)
    (fun i hi hlt ha' hb' => by
      have hsp := maskPair_step10_U a.val b.val hab b.isLt (i + d) hlt ha' hb'
      rw [Nat.add_sub_cancel] at hsp; exact ⟨hsp.2.1, hsp.2.2⟩)
  have hdiv : (256 * maskCode u + maskCode v) / 256 = maskCode u := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (maskCode_lt v), add_zero]
  have hbd : 256 * maskCode u + maskCode v < 65536 := by
    have := maskCode_lt u; have := maskCode_lt v; omega
  rw [mkMU_testBit b.val _ b.isLt hbd, mkMU_testBit a.val _ a.isLt hbd, hdiv,
      maskCode_testBit u b, maskCode_testBit u a] at hres
  rw [hres]
  by_cases ha_m : a ∈ u <;> by_cases hb_m : b ∈ u
  · simp [ha_m, hb_m, maskCode_swapMask_of_eq (iff_of_true ha_m hb_m)]
  · have hge_a : 2 ^ a.val ≤ maskCode u := bit_ge_of_testBit_true (by simpa [maskCode_testBit] using ha_m)
    have hsw : maskCode (swapMask a b u) = maskCode u - 2 ^ a.val + 2 ^ b.val :=
      maskCode_swapMask_ab (fun h => hab.ne (congrArg Fin.val h)) ha_m hb_m
    have hadd : 256 * maskCode u + maskCode v + d = 256 * maskCode (swapMask a b u) + maskCode v := by
      rw [hsw]; change _ + 256 * (2 ^ b.val - 2 ^ a.val) = _; zify [hge_a, hlt_p.le]; ring
    simp [ha_m, hb_m, hadd]
  · have hge_b : 2 ^ b.val ≤ maskCode u := bit_ge_of_testBit_true (by simpa [maskCode_testBit] using hb_m)
    have hsw : maskCode (swapMask a b u) = maskCode u - 2 ^ b.val + 2 ^ a.val := by
      have : swapMask a b u = swapMask b a u := by simp [swapMask, Equiv.swap_comm]
      rw [this]; exact maskCode_swapMask_ab (fun h => hab.ne' (congrArg Fin.val h)) hb_m ha_m
    have hsub : 256 * maskCode u + maskCode v - d = 256 * maskCode (swapMask a b u) + maskCode v := by
      have hle : d ≤ 256 * maskCode u + maskCode v := by
        have : 256 * (2 ^ b.val - 2 ^ a.val) ≤ 256 * maskCode u := Nat.mul_le_mul_left 256 (by omega)
        change 256 * (2 ^ b.val - 2 ^ a.val) ≤ _; omega
      rw [hsw]; change _ - 256 * (2 ^ b.val - 2 ^ a.val) = _
      have hd_sub : 2 ^ b.val - 2 ^ a.val ≤ maskCode u := by have := Nat.sub_le (2 ^ b.val) (2 ^ a.val); omega
      rw [show 256 * maskCode u + maskCode v - 256 * (2 ^ b.val - 2 ^ a.val) =
              256 * (maskCode u - (2 ^ b.val - 2 ^ a.val)) + maskCode v by
            have := Nat.mul_sub_left_distrib 256 (maskCode u) (2 ^ b.val - 2 ^ a.val); omega]
      congr 2; omega
    simp only [ha_m, hb_m, decide_true, decide_false, ite_true, hsub]
    simp
  · simp [ha_m, hb_m, maskCode_swapMask_of_eq (iff_of_false ha_m hb_m)]

lemma swapV_testBit (x : ℕ) (a b : Fin 8) (hab : a.val < b.val) (u v : MaskF) :
    (swapV a.val b.val x).testBit (codeOf (u, v)) =
    x.testBit (codeOf (u, swapMask a b v)) := by
  have hlt_p : 2 ^ a.val < 2 ^ b.val := Nat.pow_lt_pow_right (by omega) hab
  have hd_eq : (1 <<< b.val) - (1 <<< a.val) = 2 ^ b.val - 2 ^ a.val := by
    simp [Nat.shiftLeft_eq]
  unfold swapV codeOf; dsimp only
  rw [getV_eq a.val (by omega), getV_eq b.val b.isLt, hd_eq, swapBit_pair_and_comm]
  set ma := mkMV b.val; set mb := mkMV a.val; set d := 2 ^ b.val - 2 ^ a.val
  have hres := testBit_swapBit_pair x ma mb d (256 * maskCode u + maskCode v)
    (mkMV_lt b.val b.isLt) (mkMV_lt a.val (by omega))
    (by have := maskCode_lt u; have := maskCode_lt v; omega)
    (maskPair_step01_V a.val b.val hab b.isLt)
    (maskPair_step10_V a.val b.val hab b.isLt)
    (fun i hi hle ha' hb' => by
      have hi' : i - d < 65536 := by omega
      have hsp := maskPair_step01_V a.val b.val hab b.isLt (i - d) hi' ha' hb'
      rw [Nat.sub_add_cancel hle] at hsp; exact ⟨hsp.2.1, hsp.2.2⟩)
    (fun i hi hlt ha' hb' => by
      have hsp := maskPair_step10_V a.val b.val hab b.isLt (i + d) hlt ha' hb'
      rw [Nat.add_sub_cancel] at hsp; exact ⟨hsp.2.1, hsp.2.2⟩)
  have hmod : (256 * maskCode u + maskCode v) % 256 = maskCode v := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (maskCode_lt v)]
  have hbd : 256 * maskCode u + maskCode v < 65536 := by
    have := maskCode_lt u; have := maskCode_lt v; omega
  rw [mkMV_testBit b.val _ b.isLt hbd, mkMV_testBit a.val _ a.isLt hbd, hmod,
      maskCode_testBit v b, maskCode_testBit v a] at hres
  rw [hres]
  by_cases ha_m : a ∈ v <;> by_cases hb_m : b ∈ v
  · simp [ha_m, hb_m, maskCode_swapMask_of_eq (iff_of_true ha_m hb_m)]
  · have hge_a : 2 ^ a.val ≤ maskCode v := bit_ge_of_testBit_true (by simpa [maskCode_testBit] using ha_m)
    have hsw : maskCode (swapMask a b v) = maskCode v - 2 ^ a.val + 2 ^ b.val :=
      maskCode_swapMask_ab (fun h => hab.ne (congrArg Fin.val h)) ha_m hb_m
    have hadd : 256 * maskCode u + maskCode v + d = 256 * maskCode u + maskCode (swapMask a b v) := by
      rw [hsw]; change _ + (2 ^ b.val - 2 ^ a.val) = _; zify [hge_a, hlt_p.le]; ring
    simp [ha_m, hb_m, hadd]
  · have hge_b : 2 ^ b.val ≤ maskCode v := bit_ge_of_testBit_true (by simpa [maskCode_testBit] using hb_m)
    have hsw : maskCode (swapMask a b v) = maskCode v - 2 ^ b.val + 2 ^ a.val := by
      have : swapMask a b v = swapMask b a v := by simp [swapMask, Equiv.swap_comm]
      rw [this]; exact maskCode_swapMask_ab (fun h => hab.ne' (congrArg Fin.val h)) hb_m ha_m
    have hsub : 256 * maskCode u + maskCode v - d = 256 * maskCode u + maskCode (swapMask a b v) := by
      have hle : d ≤ 256 * maskCode u + maskCode v := by change 2 ^ b.val - 2 ^ a.val ≤ _; omega
      rw [hsw]; change _ - (2 ^ b.val - 2 ^ a.val) = _
      have hd_sub : 2 ^ b.val - 2 ^ a.val ≤ maskCode v := by have := Nat.sub_le (2 ^ b.val) (2 ^ a.val); omega
      omega
    simp [ha_m, hb_m, hsub]
  · simp [ha_m, hb_m, maskCode_swapMask_of_eq (iff_of_false ha_m hb_m)]

/-- Cyclic shift permutation `i ↦ (i + 1) % 8` on `Fin 8`. -/
def shift1Equiv : Equiv.Perm (Fin 8) where
  toFun i := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by omega)⟩
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

private lemma shift1_chain (u : MaskF) :
    swapMask 0 1 (swapMask 1 2 (swapMask 2 3 (swapMask 3 4 (swapMask 4 5 (swapMask 5 6 (swapMask 6 7 u)))))) =
    u.map shift1Equiv.toEmbedding := by
  have heq : ∀ a : Fin 8,
      Equiv.swap (0 : Fin 8) 1 (Equiv.swap 1 2 (Equiv.swap 2 3 (Equiv.swap 3 4
        (Equiv.swap 4 5 (Equiv.swap 5 6 (Equiv.swap 6 7 a)))))) = shift1Equiv a := by
    intro a; fin_cases a <;> decide
  unfold swapMask
  simp only [Finset.map_map]
  congr 1; apply Function.Embedding.ext; intro a; simpa using heq a

lemma rotR1_lt (x : ℕ) (hx : x < 2 ^ 65536) : rotR1 x < 2 ^ 65536 := by
  unfold rotR1
  have h1 := swapU_lt 0 1 x (by omega) (by omega) hx
  have h2 := swapU_lt 1 2 _ (by omega) (by omega) h1
  have h3 := swapU_lt 2 3 _ (by omega) (by omega) h2
  have h4 := swapU_lt 3 4 _ (by omega) (by omega) h3
  have h5 := swapU_lt 4 5 _ (by omega) (by omega) h4
  have h6 := swapU_lt 5 6 _ (by omega) (by omega) h5
  have h7 := swapU_lt 6 7 _ (by omega) (by omega) h6
  have h8 := swapV_lt 0 1 _ (by omega) (by omega) h7
  have h9 := swapV_lt 1 2 _ (by omega) (by omega) h8
  have h10 := swapV_lt 2 3 _ (by omega) (by omega) h9
  have h11 := swapV_lt 3 4 _ (by omega) (by omega) h10
  have h12 := swapV_lt 4 5 _ (by omega) (by omega) h11
  have h13 := swapV_lt 5 6 _ (by omega) (by omega) h12
  exact swapV_lt 6 7 _ (by omega) (by omega) h13

lemma rotRN_lt (k x : ℕ) (hx : x < 2 ^ 65536) : rotRN k x < 2 ^ 65536 := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih _ (rotR1_lt x hx)

lemma rotR1_testBit (x : ℕ) (s : StateF) :
    (rotR1 x).testBit (codeOf s) =
    x.testBit (codeOf (s.1.map shift1Equiv.toEmbedding, s.2.map shift1Equiv.toEmbedding)) := by
  rcases s with ⟨u, v⟩
  unfold rotR1; dsimp only
  change (swapV (6 : Fin 8).val (7 : Fin 8).val
          (swapV (5 : Fin 8).val (6 : Fin 8).val
            (swapV (4 : Fin 8).val (5 : Fin 8).val
              (swapV (3 : Fin 8).val (4 : Fin 8).val
                (swapV (2 : Fin 8).val (3 : Fin 8).val
                  (swapV (1 : Fin 8).val (2 : Fin 8).val
                    (swapV (0 : Fin 8).val (1 : Fin 8).val
                      (swapU (6 : Fin 8).val (7 : Fin 8).val
                        (swapU (5 : Fin 8).val (6 : Fin 8).val
                          (swapU (4 : Fin 8).val (5 : Fin 8).val
                            (swapU (3 : Fin 8).val (4 : Fin 8).val
                              (swapU (2 : Fin 8).val (3 : Fin 8).val
                                (swapU (1 : Fin 8).val (2 : Fin 8).val
                                  (swapU (0 : Fin 8).val (1 : Fin 8).val x)))))))))))))).testBit (codeOf (u, v)) = _
  rw [swapV_testBit _ (6 : Fin 8) 7 (by decide), swapV_testBit _ (5 : Fin 8) 6 (by decide),
      swapV_testBit _ (4 : Fin 8) 5 (by decide), swapV_testBit _ (3 : Fin 8) 4 (by decide),
      swapV_testBit _ (2 : Fin 8) 3 (by decide), swapV_testBit _ (1 : Fin 8) 2 (by decide),
      swapV_testBit _ (0 : Fin 8) 1 (by decide),
      swapU_testBit _ (6 : Fin 8) 7 (by decide), swapU_testBit _ (5 : Fin 8) 6 (by decide),
      swapU_testBit _ (4 : Fin 8) 5 (by decide), swapU_testBit _ (3 : Fin 8) 4 (by decide),
      swapU_testBit _ (2 : Fin 8) 3 (by decide), swapU_testBit _ (1 : Fin 8) 2 (by decide),
      swapU_testBit _ (0 : Fin 8) 1 (by decide),
      shift1_chain u, shift1_chain v]

lemma rotRN_testBit_pow (m x : ℕ) (t : StateF) :
    (rotRN m x).testBit (codeOf t) =
    x.testBit (codeOf (t.1.map (shift1Equiv ^ m).toEmbedding, t.2.map (shift1Equiv ^ m).toEmbedding)) := by
  induction m generalizing x with
  | zero => simp [rotRN, Equiv.Perm.one_def]
  | succ m ih =>
    rw [rotRN, ih (rotR1 x), rotR1_testBit]
    have hcomp : ∀ w : MaskF,
        (w.map (shift1Equiv ^ m).toEmbedding).map shift1Equiv.toEmbedding =
        w.map (shift1Equiv ^ (m + 1)).toEmbedding := fun w => by
      rw [Finset.map_map]; congr 1; ext a; simp [pow_succ', Equiv.Perm.mul_apply]
    rw [hcomp t.1, hcomp t.2]

lemma rotRN_testBit (k : Fin 8) (x : ℕ) (s : StateF) :
    (rotRN k.val x).testBit (codeOf s) =
    x.testBit (codeOf (rotState k (rotState 0 s))) := by
  rw [rotRN_testBit_pow k.val x s]
  have heq : ∀ i : Fin 8, (shift1Equiv ^ k.val) i = rotEquiv k (rotEquiv 0 i) := by
    intro i; fin_cases k <;> fin_cases i <;> decide
  have hm : ∀ w : MaskF, w.map (shift1Equiv ^ k.val).toEmbedding = rotMask k (rotMask 0 w) := by
    intro w; simp only [rotMask, Finset.map_map]; congr 1; apply Function.Embedding.ext; intro a; simpa using heq a
  rw [show rotState k (rotState 0 s) = (rotMask k (rotMask 0 s.1), rotMask k (rotMask 0 s.2)) from rfl,
      hm s.1, hm s.2]

lemma codeOf_surj {i : ℕ} (hi : i < 65536) : ∃ s : StateF, codeOf s = i := by
  have hu : i / 256 < 256 := by omega
  have hv : i % 256 < 256 := by omega
  let u : MaskF := Finset.univ.filter fun k : Fin 8 => (i / 256).testBit k.val = true
  let v : MaskF := Finset.univ.filter fun k : Fin 8 => (i % 256).testBit k.val = true
  have hcu : maskCode u = i / 256 := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < 8
    · rw [maskCode_testBit u ⟨j, hj⟩]; simp [u]
    · have h8 : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (maskCode_lt u) (by omega)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (by omega))]
  have hcv : maskCode v = i % 256 := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < 8
    · rw [maskCode_testBit v ⟨j, hj⟩]; simp [v]
    · have h8 : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (maskCode_lt v) (by omega)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (by omega))]
  exact ⟨(u, v), by unfold codeOf; rw [hcu, hcv]; omega⟩

lemma rotRN_valid (k : ℕ) (x0 x1 : ℕ) (hx : Valid2B x0 x1) :
    Valid2B (rotRN k x0) (rotRN k x1) := by
  refine ⟨rotRN_lt k x0 hx.1, rotRN_lt k x1 hx.2.1, ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < 65536
  · rcases codeOf_surj hi with ⟨s, rfl⟩
    rw [rotRN_testBit_pow k x0 s, rotRN_testBit_pow k x1 s]
    have := congrArg (fun n => n.testBit (codeOf (s.1.map (shift1Equiv ^ k).toEmbedding,
      s.2.map (shift1Equiv ^ k).toEmbedding))) hx.2.2
    simpa [Nat.testBit_and] using this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (rotRN_lt k x0 hx.1)
      (Nat.pow_le_pow_right (by omega) (by omega))), Bool.false_and]

lemma rotRN_valBit (k : Fin 8) (x0 x1 : ℕ) (s : StateF) :
    valBit (rotRN k.val x0) (rotRN k.val x1) (codeOf s) =
    valBit x0 x1 (codeOf (rotState k (rotState 0 s))) := by
  simp only [valBit, rotRN_testBit k _ s]

/-! ### Part 4: `symToGrid1` is a pure bitwise gather map (hence commutes with `addM3`) -/

/-- `x : ℕ → ℕ` copies each output bit `i < B` from either `false` or a single input bit `k`
    (independent of the input `p`). -/
def Gather (x : ℕ → ℕ) (B : ℕ) : Prop :=
  ∃ f : ℕ → Option ℕ, (∀ i, B ≤ i → f i = none) ∧
    ∀ p i, (x p).testBit i = match f i with | none => false | some k => p.testBit k

private lemma gather_lt {x : ℕ → ℕ} {B : ℕ} (hg : Gather x B) (p : ℕ) : x p < 2 ^ B := by
  rcases hg with ⟨f, hbd, htb⟩
  exact lt_two_pow_of_testBit_ge_false fun i hi => by rw [htb, hbd i hi]

private lemma gather_or_disj {x y : ℕ → ℕ} {B : ℕ} (hx : Gather x B) (hy : Gather y B)
    (hdisj : ∀ i, ∀ p, (x p).testBit i = false ∨ (y p).testBit i = false) :
    Gather (fun p => x p ||| y p) B := by
  rcases hx with ⟨fx, hbx, htx⟩
  rcases hy with ⟨fy, hby, hty⟩
  have hxy : ∀ i, fx i = none ∨ fy i = none := fun i => by
    cases hfx : fx i with
    | none => left; rfl
    | some kx =>
      cases hfy : fy i with
      | none => right; rfl
      | some ky =>
        exfalso
        have := hdisj i ((1 <<< kx) ||| (1 <<< ky))
        rw [htx, hty, hfx, hfy] at this
        simp [Nat.testBit_or, Nat.shiftLeft_eq] at this
  refine ⟨fun i => match fx i with | some k => some k | none => fy i, ?_, ?_⟩
  · intro i hi; simp [hbx i hi, hby i hi]
  · intro p i; rw [Nat.testBit_or, htx, hty]
    rcases hxy i with h | h
    · cases hfy : fy i <;> simp [h, hfy]
    · cases hfx : fx i <;> simp [h, hfx]

private lemma gather_buildRowList1 (u : ℕ) (vs : List ℕ) (hnd : vs.Nodup)
    (hlt : ∀ v ∈ vs, v < 256) (q : ℕ → ℕ) (hq : Gather q 256) (acc : ℕ → ℕ)
    (hacc : Gather acc 256) (hacc_sup : ∀ p i, (acc p).testBit i = true → u ≤ i)
    (hdisj : ∀ p v, v ∈ vs → (acc p).testBit v = false) :
    ∃ g : ℕ → ℕ, (∀ p, buildRowList1 u vs (q p) (acc p) = g p) ∧
      Gather g 256 ∧ (∀ p i, (g p).testBit i = true → u ≤ i) := by
  induction vs generalizing q acc with
  | nil => exact ⟨acc, fun _ => rfl, hacc, hacc_sup⟩
  | cons v vs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hv_not, hvs_nd⟩
    have hv_lt : v < 256 := hlt v List.mem_cons_self
    have hvs_lt : ∀ w ∈ vs, w < 256 := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
    by_cases huv : u ≤ v
    · let q' : ℕ → ℕ := fun p => q p >>> 1
      let bit : ℕ → ℕ := fun p => ((q p &&& 1) <<< v)
      let acc' : ℕ → ℕ := fun p => acc p ||| bit p
      have hq' : Gather q' 256 := by
        rcases hq with ⟨fq, hbq, htq⟩
        refine ⟨fun i => fq (i + 1), fun i hi => hbq _ (by omega), fun p i => ?_⟩
        simp only [q', Nat.testBit_shiftRight, Nat.add_comm 1 i, htq]
      have hbit : Gather bit 256 := by
        rcases hq with ⟨fq, _, htq⟩
        refine ⟨fun i => if i = v then fq 0 else none, fun i hi => if_neg (by omega), fun p i => ?_⟩
        simp only [bit, Nat.testBit_shiftLeft]
        by_cases hi : i = v
        · subst hi
          simp only [ite_true, Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self,
            Nat.testBit_zero, Nat.and_one_is_mod, Nat.mod_mod]
          rw [← Nat.testBit_zero, htq p 0]
        · by_cases hle : v ≤ i
          · simp only [hi, ite_false, hle, decide_true, Bool.true_and]
            have hbd : q p &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hbd (by
              have : 2 ^ 1 ≤ 2 ^ (i - v) := Nat.pow_le_pow_right (by omega) (by omega); simpa using this))
          · simp [hi, hle]
      have hacc' : Gather acc' 256 := gather_or_disj hacc hbit fun i p => by
        by_cases hi : i = v
        · subst hi; left; exact hdisj p i List.mem_cons_self
        · right
          simp only [bit, Nat.testBit_shiftLeft]
          by_cases hle : v ≤ i
          · have hbd : q p &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
            have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hbd (by
              have : 2 ^ 1 ≤ 2 ^ (i - v) := Nat.pow_le_pow_right (by omega) (by omega); simpa using this))
            rw [Nat.and_one_is_mod] at hf
            simp [hle, hf]
          · simp [hle]
      have hacc'_sup : ∀ p i, (acc' p).testBit i = true → u ≤ i := fun p i hi => by
        rw [Nat.testBit_or, Bool.or_eq_true] at hi
        rcases hi with h1 | h2
        · exact hacc_sup p i h1
        · simp only [bit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
          by_cases heq : i = v
          · omega
          · exfalso
            have hbd : q p &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
            have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hbd (by
              have : 2 ^ 1 ≤ 2 ^ (i - v) := Nat.pow_le_pow_right (by omega) (by omega); simpa using this))
            rw [hf] at h2; exact Bool.false_ne_true h2.2
      have hdisj' : ∀ p w, w ∈ vs → (acc' p).testBit w = false := fun p w hw => by
        have hne : w ≠ v := fun heq => by subst heq; exact hv_not hw
        rw [Nat.testBit_or, hdisj p w (List.mem_cons_of_mem _ hw), Bool.false_or]
        simp only [bit, Nat.testBit_shiftLeft]
        by_cases hle : v ≤ w
        · simp only [hle, decide_true, Bool.true_and]
          have hbd : q p &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hbd (by
            have : 2 ^ 1 ≤ 2 ^ (w - v) := Nat.pow_le_pow_right (by omega) (by omega); simpa using this))
        · simp [hle]
      rcases ih hvs_nd hvs_lt q' hq' acc' hacc' hacc'_sup hdisj' with ⟨g, heq, hg, hsup⟩
      exact ⟨g, fun p => by dsimp only [buildRowList1]; rw [if_pos huv]; exact heq p, hg, hsup⟩
    · rcases ih hvs_nd hvs_lt q hq acc hacc hacc_sup
        (fun p w hw => hdisj p w (List.mem_cons_of_mem _ hw)) with ⟨g, heq, hg, hsup⟩
      exact ⟨g, fun p => by dsimp only [buildRowList1]; rw [if_neg huv]; exact heq p, hg, hsup⟩

private lemma vList_nodup_lt (m : ℕ) (hm : m < 9) :
    (vList m).Nodup ∧ ∀ v ∈ vList m, v < 256 := by
  interval_cases m <;> decide

private lemma pop8_lt_9 (u : ℕ) : Chunks.pop8 u < 9 := by
  unfold Chunks.pop8
  have h : ∀ n, n &&& 1 ≤ 1 := fun n => by rw [Nat.and_one_is_mod]; omega
  have h0 := h u; have h1 := h (u >>> 1); have h2 := h (u >>> 2); have h3 := h (u >>> 3)
  have h4 := h (u >>> 4); have h5 := h (u >>> 5); have h6 := h (u >>> 6); have h7 := h (u >>> 7)
  have hsum : (u &&& 1) + ((u >>> 1) &&& 1) + ((u >>> 2) &&& 1) + ((u >>> 3) &&& 1) +
         ((u >>> 4) &&& 1) + ((u >>> 5) &&& 1) + ((u >>> 6) &&& 1) + ((u >>> 7) &&& 1) < 9 := by omega
  exact hsum

private lemma gather_buildRow1 (u : ℕ) :
    Gather (fun p => buildRow1 u p) 256 ∧
    ∀ p i, (buildRow1 u p).testBit i = true → u ≤ i := by
  unfold buildRow1
  set off := (rowOffNat >>> (16 * u)) &&& 0xFFFF
  have hq : Gather (fun p => (p >>> off) &&& ((1 <<< 70) - 1)) 256 := by
    refine ⟨fun i => if i < 70 then some (off + i) else none, fun i hi => if_neg (by omega), fun p i => ?_⟩
    rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    by_cases h : i < 70 <;> simp [h]
  have hzero : Gather (fun _ => 0) 256 := ⟨fun _ => none, fun _ _ => rfl, fun _ _ => Nat.zero_testBit _⟩
  rcases vList_nodup_lt (Chunks.pop8 u) (pop8_lt_9 u) with ⟨hnd, hlt⟩
  rcases gather_buildRowList1 u (vList (Chunks.pop8 u)) hnd hlt _ hq _ hzero
    (fun _ _ h => absurd h (by simp)) (fun _ _ _ => Nat.zero_testBit _) with ⟨g, heq, hg, hsup⟩
  refine ⟨?_, ?_⟩
  · rcases hg with ⟨f, hbd, htb⟩; exact ⟨f, hbd, fun p i => by dsimp only; rw [heq p, htb]⟩
  · intro p i hi; dsimp only at hi; rw [heq p] at hi; exact hsup p i hi

private lemma gather_buildUpperTree1 (k u : ℕ) (hbd : u + 2 ^ k ≤ 256) :
    Gather (fun p => buildUpperTree1 p k u) (256 * 2 ^ k) ∧
    ∀ p i, (buildUpperTree1 p k u).testBit i = true → u + i / 256 ≤ i % 256 := by
  induction k generalizing u with
  | zero =>
    rcases gather_buildRow1 u with ⟨hg, hsup⟩
    refine ⟨by simpa [buildUpperTree1] using hg, fun p i hi => ?_⟩
    have hlt : i < 256 := by
      by_contra hge; push Not at hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (gather_lt hg p) (Nat.pow_le_pow_right (by omega) hge))
      simp [buildUpperTree1, this] at hi
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, add_zero]
    exact hsup p i (by simpa [buildUpperTree1] using hi)
  | succ k ih =>
    have hhalf : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    have hbdL : u + 2 ^ k ≤ 256 := by rw [pow_succ] at hbd; omega
    have hbdR : (u + 2 ^ k) + 2 ^ k ≤ 256 := by rw [pow_succ] at hbd; omega
    rcases ih u hbdL with ⟨hgL, hsupL⟩
    rcases ih (u + 2 ^ k) hbdR with ⟨hgR, hsupR⟩
    have hlt_exp : 256 * 2 ^ (k + 1) = 256 * 2 ^ k + 256 * 2 ^ k := by rw [pow_succ]; ring
    have hgL' : Gather (fun p => buildUpperTree1 p k u) (256 * 2 ^ (k + 1)) := by
      rcases hgL with ⟨f, hb, ht⟩; exact ⟨f, fun i hi => hb i (by omega), ht⟩
    have hgR' : Gather (fun p => buildUpperTree1 p k (u + 2 ^ k) <<< (256 * 2 ^ k)) (256 * 2 ^ (k + 1)) := by
      rcases hgR with ⟨f, hb, ht⟩
      refine ⟨fun i => if 256 * 2 ^ k ≤ i then f (i - 256 * 2 ^ k) else none,
        fun i hi => by simp only [show 256 * 2 ^ k ≤ i by omega, ite_true]; exact hb _ (by omega),
        fun p i => ?_⟩
      rw [Nat.testBit_shiftLeft]
      by_cases hle : 256 * 2 ^ k ≤ i
      · simp [hle, ht]
      · simp [hle]
    refine ⟨?_, ?_⟩
    · have hg := gather_or_disj hgL' hgR' fun i p => by
        by_cases hlt : i < 256 * 2 ^ k
        · right; rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
        · left; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (gather_lt hgL p)
            (Nat.pow_le_pow_right (by omega) (by omega)))
      rcases hg with ⟨f, hb, ht⟩
      exact ⟨f, hb, fun p i => by simp only [buildUpperTree1, hhalf]; exact ht p i⟩
    · intro p i hi
      simp only [buildUpperTree1, hhalf, Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hL | hR
      · exact hsupL p i hL
      · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hR
        have hs := hsupR p (i - 256 * 2 ^ k) hR.2
        have hdiv : (i - 256 * 2 ^ k) / 256 = i / 256 - 2 ^ k := by
          have : i = (i - 256 * 2 ^ k) + 256 * 2 ^ k := by omega
          conv_rhs => rw [this]
          rw [Nat.add_mul_div_left _ _ (by omega)]; omega
        have hmod : (i - 256 * 2 ^ k) % 256 = i % 256 := by
          have : i = (i - 256 * 2 ^ k) + 256 * 2 ^ k := by omega
          conv_rhs => rw [this]
          rw [Nat.add_mul_mod_self_left]
        rw [hdiv, hmod] at hs
        have hge : 2 ^ k ≤ i / 256 := by omega
        omega

private lemma gather_swapUV_step (r : ℕ) (hr : r < 8) (x : ℕ → ℕ) (hx : Gather x 65536) :
    Gather (fun p => swapUV r (x p)) 65536 := by
  rcases hx with ⟨f, hbf, htf⟩
  have hd : (256 <<< r) - (1 <<< r) = 256 * 2 ^ r - 2 ^ r := by
    simp [Nat.shiftLeft_eq]
  let g : ℕ → Option ℕ := fun i =>
    if i < 65536 then
      let u := i / 256; let v := i % 256
      if u.testBit r = v.testBit r then f i
      else if u.testBit r = true then f (256 * (u - 2 ^ r) + (v + 2 ^ r))
      else f (256 * (u + 2 ^ r) + (v - 2 ^ r))
    else none
  refine ⟨g, fun i hi => by simp [g, show ¬(i < 65536) by omega], fun p i => ?_⟩
  by_cases hi : i < 65536
  · have hu : i / 256 < 256 := by omega
    have hv : i % 256 < 256 := by omega
    have hi_eq : i = 256 * (i / 256) + i % 256 := by omega
    unfold swapUV; dsimp only
    rw [getU_eq r hr, getV_eq r hr, hd]
    have hsw : 256 * 2 ^ r - 2 ^ r = 255 * 2 ^ r := by omega
    have htb := testBit_swapBit_r (x p) r (i / 256) (i % 256) hr hu hv
    rw [← hi_eq] at htb
    rw [hsw, htb]
    simp only [g, hi, ite_true]
    split_ifs <;> simp only [htf, ← hi_eq]
  · simp only [g, hi, ite_false]
    unfold swapUV; dsimp only
    rw [getU_eq r hr, getV_eq r hr, hd, show 256 * 2 ^ r - 2 ^ r = 255 * 2 ^ r by omega]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (swapBit_r_lt (x p) r hr (gather_lt ⟨f, hbf, htf⟩ p))
      (Nat.pow_le_pow_right (by omega) (by omega)))

private lemma swapUV_testBit_lt_diag (r : ℕ) (hr : r < 8) (x : ℕ) (u v : ℕ) (hu : u < 256) (hv : v < 256) :
    (swapUV r x).testBit (256 * u + v) =
    if u.testBit r = v.testBit r then x.testBit (256 * u + v)
    else if u.testBit r = true then x.testBit (256 * (u - 2 ^ r) + (v + 2 ^ r))
    else x.testBit (256 * (u + 2 ^ r) + (v - 2 ^ r)) := by
  unfold swapUV; dsimp only
  rw [getU_eq r hr, getV_eq r hr, show (256 <<< r) - (1 <<< r) = 255 * 2 ^ r by simp [Nat.shiftLeft_eq]; omega]
  exact testBit_swapBit_r x r u v hr hu hv

private lemma transpose256_testBit (x : ℕ) (u v : MaskF) :
    (transpose256 x).testBit (codeOf (u, v)) = x.testBit (codeOf (v, u)) := by
  have hstep : ∀ (r : Fin 8) (y : ℕ) (a b : MaskF),
      (swapUV r.val y).testBit (codeOf (a, b)) =
      y.testBit (codeOf (if r ∈ b then insert r (a.erase r) else a.erase r,
                         if r ∈ a then insert r (b.erase r) else b.erase r)) := by
    intro r y a b
    unfold codeOf
    rw [swapUV_testBit_lt_diag r.val r.isLt y _ _ (maskCode_lt a) (maskCode_lt b),
        maskCode_testBit a r, maskCode_testBit b r]
    by_cases ha : r ∈ a <;> by_cases hb : r ∈ b
    · simp [ha, hb, Finset.insert_erase ha, Finset.insert_erase hb]
    · have hge : 2 ^ r.val ≤ maskCode a := bit_ge_of_testBit_true (by simpa [maskCode_testBit] using ha)
      have hc1 : maskCode (a.erase r) = maskCode a - 2 ^ r.val := maskCode_erase ha
      have hc2 : maskCode (insert r (b.erase r)) = maskCode b + 2 ^ r.val := by
        rw [Finset.erase_eq_of_notMem hb, maskCode_insert hb]
      simp only [ha, hb, ite_true, ite_false, hc1, hc2, decide_true, decide_false, Bool.true_eq_false]
    · have hge : 2 ^ r.val ≤ maskCode b := bit_ge_of_testBit_true (by simpa [maskCode_testBit] using hb)
      have hc1 : maskCode (insert r (a.erase r)) = maskCode a + 2 ^ r.val := by
        rw [Finset.erase_eq_of_notMem ha, maskCode_insert ha]
      have hc2 : maskCode (b.erase r) = maskCode b - 2 ^ r.val := maskCode_erase hb
      simp only [ha, hb, ite_true, ite_false, hc1, hc2, decide_true, decide_false, Bool.false_eq_true]
    · simp [ha, hb, Finset.erase_eq_of_notMem ha, Finset.erase_eq_of_notMem hb]
  have hmem : ∀ (r : Fin 8) (a b : MaskF) (i : Fin 8),
      (i ∈ if r ∈ b then insert r (a.erase r) else a.erase r) ↔
      (if i = r then r ∈ b else i ∈ a) := fun r a b i => by
    by_cases h : i = r <;> by_cases hb : r ∈ b <;> simp [h, hb]
  have hsw : ∀ (r : Fin 8) (y : ℕ) (a b : MaskF),
      (swapUV r.val y).testBit (codeOf (a, b)) =
      y.testBit (codeOf (Finset.univ.filter fun i : Fin 8 => if i = r then i ∈ b else i ∈ a,
                         Finset.univ.filter fun i : Fin 8 => if i = r then i ∈ a else i ∈ b)) := by
    intro r y a b
    rw [hstep r y a b]
    refine congrArg y.testBit (congrArg codeOf (Prod.ext ?_ ?_))
    · ext i; rw [hmem, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      by_cases h : i = r <;> simp [h]
    · ext i; rw [hmem, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
      by_cases h : i = r <;> simp [h]
  unfold transpose256
  change (swapUV (7 : Fin 8).val (swapUV (6 : Fin 8).val (swapUV (5 : Fin 8).val
    (swapUV (4 : Fin 8).val (swapUV (3 : Fin 8).val (swapUV (2 : Fin 8).val
      (swapUV (1 : Fin 8).val (swapUV (0 : Fin 8).val x)))))))).testBit (codeOf (u, v)) = _
  rw [hsw (7 : Fin 8), hsw (6 : Fin 8), hsw (5 : Fin 8), hsw (4 : Fin 8),
      hsw (3 : Fin 8), hsw (2 : Fin 8), hsw (1 : Fin 8), hsw (0 : Fin 8)]
  refine congrArg x.testBit (congrArg codeOf (Prod.ext ?_ ?_))
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

private lemma diagMaskTree_testBit (k u idx : ℕ) (hbd : u + 2 ^ k ≤ 256) :
    (diagMaskTree k u).testBit idx = true ↔
    ∃ j, u ≤ j ∧ j < u + 2 ^ k ∧ idx = j * 256 + j := by
  induction k generalizing u with
  | zero =>
    simp only [diagMaskTree, pow_zero, Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨u, le_rfl, by omega, by omega⟩
    · rintro ⟨j, h1, h2, h3⟩
      have hju : j = u := Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
      rw [h3, hju]; exact ⟨le_rfl, Nat.sub_self _⟩
  | succ k ih =>
    have hhalf : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    simp only [diagMaskTree, hhalf, Nat.testBit_or, Bool.or_eq_true,
      ih u (by rw [pow_succ] at hbd; omega),
      ih (u + 2 ^ k) (by rw [pow_succ] at hbd; omega)]
    rw [pow_succ]
    constructor
    · rintro (⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩) <;> exact ⟨j, by omega, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      by_cases hlt : j < u + 2 ^ k
      · left; exact ⟨j, h1, hlt, h3⟩
      · right; exact ⟨j, by omega, by omega, h3⟩

lemma diagMask_testBit (idx : ℕ) (hidx : idx < 65536) :
    diagMask.testBit idx = decide (idx / 256 = idx % 256) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold diagMask
  rw [diagMaskTree_testBit 8 0 idx (by norm_num)]
  simp only [Nat.zero_le, zero_add, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨idx / 256, by omega, by omega⟩

lemma gather_symToGrid1 : Gather symToGrid1 65536 := by
  rcases gather_buildUpperTree1 8 0 (by norm_num) with ⟨hg_up, hsup_up⟩
  have hg_up' : Gather (fun p => buildUpperTree1 p 8 0) 65536 := by
    simpa using hg_up
  have hg_nd : Gather (fun p => buildUpperTree1 p 8 0 &&& ndiagMask) 65536 := by
    rcases hg_up' with ⟨f, hb, ht⟩
    refine ⟨fun i => if i < 65536 ∧ i / 256 ≠ i % 256 then f i else none,
      fun i hi => by simp [show ¬(i < 65536) by omega], fun p i => ?_⟩
    rw [Nat.testBit_and, ht]
    by_cases hi : i < 65536
    · rw [ndiagMask, Nat.testBit_xor, all1_testBit i hi, diagMask_testBit i hi]
      by_cases hne : i / 256 = i % 256 <;> simp [hi, hne]
    · simp [hi, hb i (by omega)]
  have hg_tr : Gather (fun p => transpose256 (buildUpperTree1 p 8 0 &&& ndiagMask)) 65536 := by
    unfold transpose256
    exact gather_swapUV_step 7 (by omega) _
      (gather_swapUV_step 6 (by omega) _
      (gather_swapUV_step 5 (by omega) _
      (gather_swapUV_step 4 (by omega) _
      (gather_swapUV_step 3 (by omega) _
      (gather_swapUV_step 2 (by omega) _
      (gather_swapUV_step 1 (by omega) _
      (gather_swapUV_step 0 (by omega) _ hg_nd)))))))
  refine gather_or_disj hg_up' hg_tr fun i p => ?_
  by_cases hi : i < 65536
  · rcases codeOf_surj hi with ⟨⟨u, v⟩, rfl⟩
    by_cases hle : maskCode u ≤ maskCode v
    · right
      rw [transpose256_testBit, Nat.testBit_and]
      by_cases heq : maskCode v = maskCode u
      · have hbd := codeOf_lt (v, u)
        rw [ndiagMask, Nat.testBit_xor, all1_testBit _ hbd, diagMask_testBit _ hbd]
        have hdiv : codeOf (v, u) / 256 = maskCode v := by
          unfold codeOf; rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (maskCode_lt u), add_zero]
        have hmod : codeOf (v, u) % 256 = maskCode u := by
          unfold codeOf; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (maskCode_lt u)]
        rw [hdiv, hmod, heq]; simp
      · have hlt : maskCode u < maskCode v := lt_of_le_of_ne hle (Ne.symm heq)
        have hf : (buildUpperTree1 p 8 0).testBit (codeOf (v, u)) = false := by
          by_contra hn
          have ht : (buildUpperTree1 p 8 0).testBit (codeOf (v, u)) = true := by
            cases h : (buildUpperTree1 p 8 0).testBit (codeOf (v, u)) <;> simp_all
          have hs := hsup_up p (codeOf (v, u)) ht
          unfold codeOf at hs
          have hdiv : (256 * maskCode v + maskCode u) / 256 = maskCode v := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (maskCode_lt u), add_zero]
          have hmod : (256 * maskCode v + maskCode u) % 256 = maskCode u := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (maskCode_lt u)]
          rw [hdiv, hmod] at hs; omega
        rw [hf, Bool.false_and]
    · left
      by_contra hn
      have ht : (buildUpperTree1 p 8 0).testBit (codeOf (u, v)) = true := by
        cases h : (buildUpperTree1 p 8 0).testBit (codeOf (u, v)) <;> simp_all
      have hs := hsup_up p (codeOf (u, v)) ht
      unfold codeOf at hs
      have hdiv : (256 * maskCode u + maskCode v) / 256 = maskCode u := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (maskCode_lt v), add_zero]
      have hmod : (256 * maskCode u + maskCode v) % 256 = maskCode v := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (maskCode_lt v)]
      rw [hdiv, hmod] at hs; omega
  · left
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (gather_lt hg_up' p)
      (Nat.pow_le_pow_right (by omega) (by omega)))

lemma symToGrid1_lt (p : ℕ) : symToGrid1 p < 2 ^ 65536 := gather_lt gather_symToGrid1 p

lemma symToGrid1_zero : symToGrid1 0 = 0 := by
  rcases gather_symToGrid1 with ⟨f, _, ht⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [ht 0 i, Nat.zero_testBit]; cases f i <;> simp

lemma symToGrid1_addM3_eq (a0 a1 b0 b1 : ℕ) :
    symToGrid1 (addM3 a0 a1 b0 b1).1 = (addM3 (symToGrid1 a0) (symToGrid1 a1) (symToGrid1 b0) (symToGrid1 b1)).1 ∧
    symToGrid1 (addM3 a0 a1 b0 b1).2 = (addM3 (symToGrid1 a0) (symToGrid1 a1) (symToGrid1 b0) (symToGrid1 b1)).2 := by
  rcases gather_symToGrid1 with ⟨f, _, ht⟩
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [ht _ i]; dsimp only [addM3]
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, ht _ i]
    cases f i <;> simp
  · apply Nat.eq_of_testBit_eq; intro i
    rw [ht _ i]; dsimp only [addM3]
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, ht _ i]
    cases f i <;> simp

private lemma buildRowList1_zero (u : ℕ) : ∀ (vs : List ℕ) (acc : ℕ), buildRowList1 u vs 0 acc = acc
  | [], acc => rfl
  | _ :: vs, acc => by
    unfold buildRowList1; split_ifs <;> simp [buildRowList1_zero]

private def checkRowOffPos : ℕ → ℕ → Bool
  | 0, u => (u == 0) || decide (1 ≤ (rowOffNat >>> (16 * u)) &&& 0xFFFF)
  | k + 1, u => checkRowOffPos k u && checkRowOffPos k (u + (1 <<< k))

private lemma checkRowOffPos_sound : ∀ (k u : ℕ), checkRowOffPos k u = true →
    ∀ j, u ≤ j → j < u + 2 ^ k → j ≠ 0 → 1 ≤ (rowOffNat >>> (16 * j)) &&& 0xFFFF
  | 0, u, h, j, hle, hlt, hne => by
    have hju : j = u := by omega
    subst hju
    unfold checkRowOffPos at h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h.resolve_left hne
  | k + 1, u, h, j, hle, hlt, hne => by
    unfold checkRowOffPos at h
    simp only [Bool.and_eq_true] at h
    rw [pow_succ] at hlt
    by_cases hj : j < u + 2 ^ k
    · exact checkRowOffPos_sound k u h.1 j hle hj hne
    · exact checkRowOffPos_sound k (u + (1 <<< k)) h.2 j
        (by rw [Nat.shiftLeft_eq, one_mul]; omega)
        (by rw [Nat.shiftLeft_eq, one_mul]; omega) hne

private lemma checkRowOffPos_ok : checkRowOffPos 8 0 = true := rfl

private lemma buildRow1_one (u : ℕ) (hu : u < 256) :
    buildRow1 u 1 = if u = 0 then 1 else 0 := by
  by_cases h0 : u = 0
  · subst h0; rfl
  · rw [if_neg h0]
    unfold buildRow1
    have hpos : 1 ≤ (rowOffNat >>> (16 * u)) &&& 0xFFFF :=
      checkRowOffPos_sound 8 0 checkRowOffPos_ok u (Nat.zero_le u) (by omega) h0
    have hshr : (1 : ℕ) >>> ((rowOffNat >>> (16 * u)) &&& 0xFFFF) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (by
        have : 2 ^ 1 ≤ 2 ^ ((rowOffNat >>> (16 * u)) &&& 0xFFFF) :=
          Nat.pow_le_pow_right (by omega) hpos
        omega)
    simp [hshr, buildRowList1_zero]

private lemma buildUpperTree1_one : ∀ (k u : ℕ), u + 2 ^ k ≤ 256 →
    buildUpperTree1 1 k u = if u = 0 then 1 else 0
  | 0, u, hbd => by
    unfold buildUpperTree1; exact buildRow1_one u (by omega)
  | k + 1, u, hbd => by
    unfold buildUpperTree1; dsimp only
    rw [buildUpperTree1_one k u (by rw [pow_succ] at hbd; omega),
        buildUpperTree1_one k (u + (1 <<< k)) (by rw [Nat.shiftLeft_eq, one_mul]; rw [pow_succ] at hbd; omega)]
    simp only [Nat.shiftLeft_eq, one_mul, Nat.add_eq_zero_iff, Nat.pow_eq_zero,
      OfNat.ofNat_ne_zero, false_and, and_false, if_false, Nat.zero_mul, Nat.or_zero]

lemma symToGrid1_one : symToGrid1 1 = 1 := by
  unfold symToGrid1; dsimp only
  rw [buildUpperTree1_one 8 0 (by norm_num), if_pos rfl]
  have hand : 1 &&& ndiagMask = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i = 0
    · subst hi
      rw [show (1 : ℕ).testBit 0 = true from rfl, Bool.true_and]
      unfold ndiagMask
      rw [Nat.testBit_xor, all1_testBit 0 (by norm_num), diagMask_testBit 0 (by norm_num)]
      decide
    · have : (1 : ℕ).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  have htr : transpose256 0 = 0 := by
    have hsw : ∀ i, swapUV i 0 = 0 := fun i => by unfold swapUV; simp
    unfold transpose256; simp only [hsw]
  rw [hand, htr, Nat.or_zero]

/-! ### Part 5: `stepR`, `step0..step7`, and `accUpd` soundness -/

/-- Uniform single-step transfer operator on 2-bit-sliced 65,536-bit vectors,
    parameterized by an arbitrary addition permutation `σ : Equiv.Perm (Fin 8)`. -/
def stepRPerm (r : Fin 8) (σ : Equiv.Perm (Fin 8)) (x0 x1 : ℕ) : ℕ × ℕ :=
  let ur := mkMU r.val; let vr := mkMV r.val
  let nur := all1 ^^^ ur; let nvr := all1 ^^^ vr
  let m01 := nur &&& vr; let m10 := ur &&& nvr
  let mk := all1 ^^^ (m01 ||| m10)
  let d := 255 * 2 ^ r.val
  let p0 := x0 &&& nur; let p1 := x1 &&& nur
  let f0 := fun (i : ℕ) => ((if i = r.val then x0 else p0) &&& mkMU i) >>> (256 <<< i)
  let f1 := fun (i : ℕ) => ((if i = r.val then x1 else p1) &&& mkMU i) >>> (256 <<< i)
  let (r0, r1) := add8M3 (f0 (σ 0).val) (f1 (σ 0).val) (f0 (σ 1).val) (f1 (σ 1).val)
                         (f0 (σ 2).val) (f1 (σ 2).val) (f0 (σ 3).val) (f1 (σ 3).val)
                         (f0 (σ 4).val) (f1 (σ 4).val) (f0 (σ 5).val) (f1 (σ 5).val)
                         (f0 (σ 6).val) (f1 (σ 6).val) (f0 (σ 7).val) (f1 (σ 7).val)
  let z0 := r0 ||| (p0 <<< (256 <<< r.val))
  let z1 := r1 ||| (p1 <<< (256 <<< r.val))
  let q0 := z0 &&& nvr; let q1 := z1 &&& nvr
  let g0 := fun (i : ℕ) => ((if i = r.val then z0 else q0) &&& mkMV i) >>> (1 <<< i)
  let g1 := fun (i : ℕ) => ((if i = r.val then z1 else q1) &&& mkMV i) >>> (1 <<< i)
  let (t0, t1) := add8M3 (g0 (σ 0).val) (g1 (σ 0).val) (g0 (σ 1).val) (g1 (σ 1).val)
                         (g0 (σ 2).val) (g1 (σ 2).val) (g0 (σ 3).val) (g1 (σ 3).val)
                         (g0 (σ 4).val) (g1 (σ 4).val) (g0 (σ 5).val) (g1 (σ 5).val)
                         (g0 (σ 6).val) (g1 (σ 6).val) (g0 (σ 7).val) (g1 (σ 7).val)
  let w0 := t0 ||| (q0 <<< (1 <<< r.val))
  let w1 := t1 ||| (q1 <<< (1 <<< r.val))
  ((w0 &&& mk) ||| ((w0 &&& m01) <<< d) ||| ((w0 &&& m10) >>> d),
   (w1 &&& mk) ||| ((w1 &&& m01) <<< d) ||| ((w1 &&& m10) >>> d))

private lemma valid2B_and {a0 a1 m : ℕ} (ha : Valid2B a0 a1) : Valid2B (a0 &&& m) (a1 &&& m) :=
  ⟨lt_of_le_of_lt Nat.and_le_left ha.1, lt_of_le_of_lt Nat.and_le_left ha.2.1,
    by apply Nat.eq_of_testBit_eq; intro k
       have hd := and_eq_zero_testBit_not_and (k := k) ha.2.2
       simp only [Nat.testBit_and, Nat.zero_testBit]
       cases h0 : a0.testBit k <;> cases h1 : a1.testBit k <;> cases hm : m.testBit k <;> simp_all⟩

private lemma valid2B_shr {a0 a1 s : ℕ} (ha : Valid2B a0 a1) : Valid2B (a0 >>> s) (a1 >>> s) :=
  ⟨by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ha.1,
   by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ha.2.1,
    by apply Nat.eq_of_testBit_eq; intro k
       have := congrArg (fun n => n.testBit (s + k)) ha.2.2
       simpa [Nat.testBit_and, Nat.testBit_shiftRight] using this⟩

private lemma valid2B_shl_and_not_U {a0 a1 : ℕ} (r : Fin 8) (ha : Valid2B a0 a1) :
    let p0 := a0 &&& (all1 ^^^ mkMU r.val)
    let p1 := a1 &&& (all1 ^^^ mkMU r.val)
    Valid2B (p0 <<< (256 <<< r.val)) (p1 <<< (256 <<< r.val)) := by
  intro p0 p1
  have hlt : ∀ x, x < 2 ^ 65536 → (x &&& (all1 ^^^ mkMU r.val)) <<< (256 <<< r.val) < 2 ^ 65536 := by
    intro x hx
    refine lt_two_pow_of_testBit_ge_false fun i hi => ?_
    rw [Nat.testBit_shiftLeft]
    by_cases hle : 256 <<< r.val ≤ i
    · simp only [hle, decide_true, Bool.true_and]
      have hge : 65536 ≤ i := hi
      by_cases hlt' : i - (256 <<< r.val) < 65536
      · rw [testBit_and_not _ _ _ hlt', mkMU_testBit r.val _ r.isLt hlt']
        have : 256 <<< r.val = 256 * 2 ^ r.val := Nat.shiftLeft_eq _ _
        have hsub : (i - 256 * 2 ^ r.val) / 256 + 2 ^ r.val ≥ 256 := by omega
        have hb : ((i - 256 * 2 ^ r.val) / 256).testBit r.val = true := by
          by_contra hn
          have := testBit_add_pow2_lt_256 ((i - 256 * 2 ^ r.val) / 256) r.val (by omega) r.isLt
            (Bool.eq_false_iff.mpr hn)
          omega
        simp [this, hb]
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt Nat.and_le_left hx)
          (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hle]
  refine ⟨hlt a0 ha.1, hlt a1 ha.2.1, ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hle : 256 <<< r.val ≤ i
  · simp only [hle, decide_true, Bool.true_and]
    have := congrArg (fun n => n.testBit (i - (256 <<< r.val))) (valid2B_and (m := all1 ^^^ mkMU r.val) ha).2.2
    rw [Nat.testBit_and, Nat.zero_testBit] at this; exact this
  · simp [hle]

private lemma valid2B_shl_and_not_V {a0 a1 : ℕ} (r : Fin 8) (ha : Valid2B a0 a1) :
    let q0 := a0 &&& (all1 ^^^ mkMV r.val)
    let q1 := a1 &&& (all1 ^^^ mkMV r.val)
    Valid2B (q0 <<< (1 <<< r.val)) (q1 <<< (1 <<< r.val)) := by
  intro q0 q1
  have hlt : ∀ x, x < 2 ^ 65536 → (x &&& (all1 ^^^ mkMV r.val)) <<< (1 <<< r.val) < 2 ^ 65536 := by
    intro x hx
    refine lt_two_pow_of_testBit_ge_false fun i hi => ?_
    rw [Nat.testBit_shiftLeft]
    by_cases hle : 1 <<< r.val ≤ i
    · simp only [hle, decide_true, Bool.true_and]
      have hsh : 1 <<< r.val = 2 ^ r.val := by simp [Nat.shiftLeft_eq]
      by_cases hlt' : i - (1 <<< r.val) < 65536
      · rw [testBit_and_not _ _ _ hlt', mkMV_testBit r.val _ r.isLt hlt']
        have hsub : (i - 2 ^ r.val) % 256 + 2 ^ r.val ≥ 256 := by
          have : i - 2 ^ r.val < 65536 := by omega
          have h1 : 256 * ((i - 2 ^ r.val) / 256) + (i - 2 ^ r.val) % 256 = i - 2 ^ r.val := by omega
          have h2 : (i - 2 ^ r.val) / 256 ≤ 255 := by omega
          omega
        have hb : ((i - 2 ^ r.val) % 256).testBit r.val = true := by
          by_contra hn
          have := testBit_add_pow2_lt_256 ((i - 2 ^ r.val) % 256) r.val (by omega) r.isLt
            (Bool.eq_false_iff.mpr hn)
          omega
        simp [hsh, hb]
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_of_le_of_lt Nat.and_le_left hx)
          (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hle]
  refine ⟨hlt a0 ha.1, hlt a1 ha.2.1, ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hle : 1 <<< r.val ≤ i
  · simp only [hle, decide_true, Bool.true_and]
    have := congrArg (fun n => n.testBit (i - (1 <<< r.val))) (valid2B_and (m := all1 ^^^ mkMV r.val) ha).2.2
    rw [Nat.testBit_and, Nat.zero_testBit] at this; exact this
  · simp [hle]

private lemma valid2B_or_disj_bit {a0 a1 b0 b1 : ℕ} (ha : Valid2B a0 a1) (hb : Valid2B b0 b1)
    (hdisj : ∀ i, (a0.testBit i = false ∧ a1.testBit i = false) ∨
                  (b0.testBit i = false ∧ b1.testBit i = false)) :
    Valid2B (a0 ||| b0) (a1 ||| b1) := by
  refine ⟨Nat.or_lt_two_pow ha.1 hb.1, Nat.or_lt_two_pow ha.2.1 hb.2.1, ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.zero_testBit]
  rcases hdisj i with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have := congrArg (fun n => n.testBit i) hb.2.2; simpa [h0, h1, Nat.testBit_and] using this
  · have := congrArg (fun n => n.testBit i) ha.2.2; simpa [h0, h1, Nat.testBit_and] using this

private lemma testBit_shl_U_mask (x : ℕ) (r : Fin 8) (u v : ℕ) (hu : u < 256) (hv : v < 256) :
    (((x &&& (all1 ^^^ mkMU r.val)) <<< (256 <<< r.val)).testBit (256 * u + v)) =
    (if u.testBit r.val then x.testBit (256 * (u - 2 ^ r.val) + v) else false) := by
  rw [Nat.shiftLeft_eq (a := 256), Nat.testBit_shiftLeft]
  by_cases hb : u.testBit r.val = true
  · have hgu : 2 ^ r.val ≤ u := bit_ge_of_testBit_true hb
    have hle : 256 * 2 ^ r.val ≤ 256 * u + v := by
      have := Nat.mul_le_mul_left 256 hgu; omega
    have hsub : 256 * u + v - 256 * 2 ^ r.val = 256 * (u - 2 ^ r.val) + v := by have : 256 * 2 ^ r.val ≤ 256 * u := Nat.mul_le_mul_left 256 hgu; zify [hgu, show 256 * 2 ^ r.val ≤ 256 * u + v by omega]; ring
    have hbd : 256 * (u - 2 ^ r.val) + v < 65536 := by omega
    rw [decide_eq_true hle, Bool.true_and, hsub, testBit_and_not _ _ _ hbd,
        mkMU_testBit r.val _ r.isLt hbd, show (256 * (u - 2 ^ r.val) + v) / 256 = u - 2 ^ r.val by omega,
        testBit_pow2_sub_true hb]
    simp [hb]
  · have hbf : u.testBit r.val = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ite_false]
    by_cases hle : 256 * 2 ^ r.val ≤ 256 * u + v
    · have hgu : 2 ^ r.val ≤ u := by omega
      have hsub : 256 * u + v - 256 * 2 ^ r.val = 256 * (u - 2 ^ r.val) + v := by have : 256 * 2 ^ r.val ≤ 256 * u := Nat.mul_le_mul_left 256 hgu; zify [hgu, show 256 * 2 ^ r.val ≤ 256 * u + v by omega]; ring
      have hbd : 256 * (u - 2 ^ r.val) + v < 65536 := by omega
      rw [decide_eq_true hle, Bool.true_and, hsub, testBit_and_not _ _ _ hbd,
          mkMU_testBit r.val _ r.isLt hbd, show (256 * (u - 2 ^ r.val) + v) / 256 = u - 2 ^ r.val by omega]
      have ht : (u - 2 ^ r.val).testBit r.val = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at hbf ⊢
        have := Nat.add_div_right (u - 2 ^ r.val) (by positivity : 0 < 2 ^ r.val)
        rw [Nat.sub_add_cancel hgu] at this; simp at hbf ⊢; omega
      simp [ht]
    · simp [hle]

private lemma testBit_shl_V_mask (x : ℕ) (r : Fin 8) (u v : ℕ) (hu : u < 256) (hv : v < 256) :
    (((x &&& (all1 ^^^ mkMV r.val)) <<< (1 <<< r.val)).testBit (256 * u + v)) =
    (if v.testBit r.val then x.testBit (256 * u + (v - 2 ^ r.val)) else false) := by
  rw [show 1 <<< r.val = 2 ^ r.val by simp [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
  by_cases hb : v.testBit r.val = true
  · have hgv : 2 ^ r.val ≤ v := bit_ge_of_testBit_true hb
    have hle : 2 ^ r.val ≤ 256 * u + v := by omega
    have hsub : 256 * u + v - 2 ^ r.val = 256 * u + (v - 2 ^ r.val) := by omega
    have hv2 : v - 2 ^ r.val < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hv
    have hbd : 256 * u + (v - 2 ^ r.val) < 65536 := by omega
    have hmod : (256 * u + (v - 2 ^ r.val)) % 256 = v - 2 ^ r.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv2]
    rw [decide_eq_true hle, Bool.true_and, hsub, testBit_and_not _ _ _ hbd,
        mkMV_testBit r.val _ r.isLt hbd, hmod, testBit_pow2_sub_true hb]
    simp [hb]
  · have hbf : v.testBit r.val = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ite_false]
    by_cases hle : 2 ^ r.val ≤ 256 * u + v
    · rw [decide_eq_true hle, Bool.true_and]
      have h2r_le : 2 ^ r.val ≤ 128 := by
        have : (128 : ℕ) = 2 ^ 7 := by norm_num
        rw [this]; exact Nat.pow_le_pow_right (by omega) (by omega)
      have hbd : 256 * u + v - 2 ^ r.val < 65536 := lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
      rw [testBit_and_not _ _ _ hbd, mkMV_testBit r.val _ r.isLt hbd]
      have ht : ((256 * u + v - 2 ^ r.val) % 256).testBit r.val = true := by
        by_cases hgv : 2 ^ r.val ≤ v
        · have hv2 : v - 2 ^ r.val < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hv
          have hmod : (256 * u + v - 2 ^ r.val) % 256 = v - 2 ^ r.val := by
            rw [show 256 * u + v - 2 ^ r.val = 256 * u + (v - 2 ^ r.val) by omega,
                Nat.mul_add_mod, Nat.mod_eq_of_lt hv2]
          rw [hmod, Nat.testBit_eq_decide_div_mod_eq]
          rw [Nat.testBit_eq_decide_div_mod_eq] at hbf
          have := Nat.add_div_right (v - 2 ^ r.val) (by positivity : 0 < 2 ^ r.val)
          rw [Nat.sub_add_cancel hgv] at this; simp at hbf ⊢; omega
        · have hu1 : 1 ≤ u := by omega
          have hlt_m : 256 + v - 2 ^ r.val < 256 := by omega
          have hmod : (256 * u + v - 2 ^ r.val) % 256 = 256 + v - 2 ^ r.val := by
            have heq : 256 * u + v - 2 ^ r.val = 256 * (u - 1) + (256 + v - 2 ^ r.val) := by
              have h256 : 2 ^ r.val ≤ 256 := by omega
              have h256' : 2 ^ r.val ≤ 256 + v := by omega
              zify [hu1, hle, h256']; ring
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_m]
          rw [hmod, Nat.testBit_eq_decide_div_mod_eq]
          have h2r : 2 ^ r.val ∣ 256 := by
            have : (256 : ℕ) = 2 ^ 8 := by norm_num
            rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
          have hq : 2 ^ r.val * (256 / 2 ^ r.val) = 256 := Nat.mul_div_cancel' h2r
          have hq_val : 256 / 2 ^ r.val = 2 ^ (8 - r.val) := by
            have : (256 : ℕ) = 2 ^ 8 := by norm_num
            rw [this, Nat.pow_div (by omega) (by omega)]
          have hpos : 0 < 256 / 2 ^ r.val := by rw [hq_val]; positivity
          have hdiv : (256 + v - 2 ^ r.val) / 2 ^ r.val = 256 / 2 ^ r.val - 1 := by
            have h256_ge : 2 ^ r.val ≤ 256 := by omega
            have heq : 256 + v - 2 ^ r.val = 2 ^ r.val * (256 / 2 ^ r.val - 1) + v := by
              rw [Nat.mul_sub_left_distrib, mul_one, hq]; omega
            rw [heq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Nat.lt_of_not_ge hgv), add_zero]
          rw [hdiv]
          have hev : (256 / 2 ^ r.val) % 2 = 0 := by
            rw [hq_val, show 2 ^ (8 - r.val) = 2 * 2 ^ (7 - r.val) by rw [← pow_succ']; congr 1; omega]; simp
          exact decide_eq_true (by omega)
      simp [ht]
    · simp [hle]

private lemma sum_T_opt_eq (r : Fin 8) (f : MaskF → ZMod 3) (u : MaskF) :
    (∑ u_s : MaskF, if T_opt r u_s (u.erase r) (decide (r ∈ u)) then f u_s else 0) =
    if r ∈ u then f (u.erase r)
    else ∑ i : Fin 8, if i ∈ u then 0 else f (insert i u) := by
  by_cases hru : r ∈ u
  · simp only [hru, decide_true, ite_true]
    rw [Finset.sum_eq_single (u.erase r)]
    · simp [T_opt]
    · intro b _ hb; simp only [T_opt]
      by_cases hbr : r ∈ b
      · simp [hbr]
      · simp [hbr, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hru, decide_false, ite_false, Finset.erase_eq_of_notMem hru]
    have hlhs : ∀ u_s : MaskF,
        T_opt r u_s u false = decide (∃ i : Fin 8, i ∉ u ∧ u_s = insert i u) := by
      intro u_s; unfold T_opt
      by_cases hrs : r ∈ u_s
      · simp only [hrs, ite_true, Bool.not_false, Bool.true_and, decide_eq_decide]
        constructor
        · intro heq; exact ⟨r, hru, by rw [heq, Finset.insert_erase hrs]⟩
        · rintro ⟨i, hi, rfl⟩
          have : i = r := by
            by_contra hne
            have : r ∈ u := by rwa [Finset.mem_insert, or_iff_right (Ne.symm hne)] at hrs
            exact hru this
          subst this; exact (Finset.erase_insert hru).symm
      · simp only [hrs, ite_false, Bool.false_eq_true, decide_eq_decide]
        constructor
        · rintro ⟨i, hi, heq⟩
          have hiu : i ∉ u := by rw [heq]; exact Finset.notMem_erase i u_s
          exact ⟨i, hiu, by rw [heq, Finset.insert_erase hi]⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, Finset.mem_insert_self i u, (Finset.erase_insert hi).symm⟩
    simp_rw [hlhs]
    rw [show (∑ u_s : MaskF, if decide (∃ i : Fin 8, i ∉ u ∧ u_s = insert i u) = true then f u_s else 0) =
        ∑ u_s ∈ Finset.univ.filter (fun u_s => ∃ i : Fin 8, i ∉ u ∧ u_s = insert i u), f u_s by
      simp [Finset.sum_filter]]
    symm
    rw [show (∑ i : Fin 8, if i ∈ u then (0 : ZMod 3) else f (insert i u)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i ∉ u), f (insert i u) by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ u <;> simp [h]]
    refine Finset.sum_nbij (fun i => insert i u) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨i, hi, rfl⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      dsimp only at heq; have hm : i₁ ∈ insert i₂ u := by rw [← heq]; exact Finset.mem_insert_self i₁ u
      rcases Finset.mem_insert.mp hm with rfl | h
      · rfl
      · exact absurd h hi₁
    · intro u_s hu_s
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu_s
      rcases hu_s with ⟨i, hi, rfl⟩
      exact ⟨i, by simp [hi], rfl⟩
    · intro i _; rfl

lemma stepRPerm_valid_and_valBit (r : Fin 8) (σ : Equiv.Perm (Fin 8)) (x0 x1 : ℕ) (hx : Valid2B x0 x1) :
    Valid2B (stepRPerm r σ x0 x1).1 (stepRPerm r σ x0 x1).2 ∧
    ∀ t : StateF,
      valBit (stepRPerm r σ x0 x1).1 (stepRPerm r σ x0 x1).2 (codeOf t) =
      ∑ s : StateF, valBit x0 x1 (codeOf s) * (M_rot r s t : ZMod 3) := by
  unfold stepRPerm; dsimp only
  set p0 := x0 &&& (all1 ^^^ mkMU r.val)
  set p1 := x1 &&& (all1 ^^^ mkMU r.val)
  have hp : Valid2B p0 p1 := valid2B_and hx
  let f0 := fun (i : ℕ) => ((if i = r.val then x0 else p0) &&& mkMU i) >>> (256 <<< i)
  let f1 := fun (i : ℕ) => ((if i = r.val then x1 else p1) &&& mkMU i) >>> (256 <<< i)
  have hf_v : ∀ i, Valid2B (f0 i) (f1 i) := fun i => by
    by_cases h : i = r.val <;> exact valid2B_shr (valid2B_and (by simp only [h, ite_true, ite_false]; assumption))
  set rpair := add8M3 (f0 (σ 0).val) (f1 (σ 0).val) (f0 (σ 1).val) (f1 (σ 1).val)
                      (f0 (σ 2).val) (f1 (σ 2).val) (f0 (σ 3).val) (f1 (σ 3).val)
                      (f0 (σ 4).val) (f1 (σ 4).val) (f0 (σ 5).val) (f1 (σ 5).val)
                      (f0 (σ 6).val) (f1 (σ 6).val) (f0 (σ 7).val) (f1 (σ 7).val)
  have hr_v : Valid2B rpair.1 rpair.2 :=
    add8M3_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hf_v _) (hf_v _) (hf_v _) (hf_v _) (hf_v _) (hf_v _) (hf_v _) (hf_v _)
  have hf_zero_fin : ∀ (i : Fin 8) u v, u < 256 → v < 256 → u.testBit r.val = true →
      (f0 i.val).testBit (256 * u + v) = false ∧ (f1 i.val).testBit (256 * u + v) = false := by
    intro i u v hu hv hbu
    by_cases heq : i.val = r.val
    · simp only [f0, f1, heq, ite_true, testBit_shiftU _ r.val u v r.isLt hu hv, hbu, and_self]
    · simp only [f0, f1, heq, ite_false, testBit_shiftU _ i.val u v i.isLt hu hv]
      by_cases hbi : u.testBit i.val
      · simp [hbi]
      · have hlt : u + 2 ^ i.val < 256 := testBit_add_pow2_lt_256 u i.val hu i.isLt (Bool.eq_false_iff.mpr hbi)
        have hbd : 256 * (u + 2 ^ i.val) + v < 65536 := by omega
        have hbt : (u + 2 ^ i.val).testBit r.val = true := by
          rw [testBit_add_pow2_eq_of_ne (Bool.eq_false_iff.mpr hbi) (Ne.symm heq)]; exact hbu
        simp [hbi, p0, p1, testBit_and_not _ _ _ hbd, mkMU_testBit r.val _ r.isLt hbd,
          show (256 * (u + 2 ^ i.val) + v) / 256 = u + 2 ^ i.val by omega, hbt]
  have hr_zero : ∀ u v, u < 256 → v < 256 → u.testBit r.val = true →
      rpair.1.testBit (256 * u + v) = false ∧ rpair.2.testBit (256 * u + v) = false := by
    intro u v hu hv hbu
    have hadd_z : ∀ a0 a1 b0 b1 idx,
        a0.testBit idx = false → a1.testBit idx = false →
        b0.testBit idx = false → b1.testBit idx = false →
        (addM3 a0 a1 b0 b1).1.testBit idx = false ∧ (addM3 a0 a1 b0 b1).2.testBit idx = false := by
      intro a0 a1 b0 b1 idx ha0 ha1 hb0 hb1
      simp [addM3, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, ha0, ha1, hb0, hb1]
    have h0 := hf_zero_fin (σ 0) u v hu hv hbu; have h1 := hf_zero_fin (σ 1) u v hu hv hbu
    have h2 := hf_zero_fin (σ 2) u v hu hv hbu; have h3 := hf_zero_fin (σ 3) u v hu hv hbu
    have h4 := hf_zero_fin (σ 4) u v hu hv hbu; have h5 := hf_zero_fin (σ 5) u v hu hv hbu
    have h6 := hf_zero_fin (σ 6) u v hu hv hbu; have h7 := hf_zero_fin (σ 7) u v hu hv hbu
    have hs := hadd_z _ _ _ _ _ h0.1 h0.2 h1.1 h1.2
    have ht := hadd_z _ _ _ _ _ h2.1 h2.2 h3.1 h3.2
    have hu' := hadd_z _ _ _ _ _ h4.1 h4.2 h5.1 h5.2
    have hv' := hadd_z _ _ _ _ _ h6.1 h6.2 h7.1 h7.2
    have hp' := hadd_z _ _ _ _ _ hs.1 hs.2 ht.1 ht.2
    have hq' := hadd_z _ _ _ _ _ hu'.1 hu'.2 hv'.1 hv'.2
    exact hadd_z _ _ _ _ _ hp'.1 hp'.2 hq'.1 hq'.2
  set z0 := rpair.1 ||| (p0 <<< (256 <<< r.val))
  set z1 := rpair.2 ||| (p1 <<< (256 <<< r.val))
  have hz_v : Valid2B z0 z1 := valid2B_or_disj_bit hr_v (valid2B_shl_and_not_U r hx) fun idx => by
    by_cases hidx : idx < 65536
    · have hi_eq : idx = 256 * (idx / 256) + idx % 256 := by omega
      rw [hi_eq]
      by_cases hb : (idx / 256).testBit r.val = true
      · left; exact hr_zero _ _ (by omega) (by omega) hb
      · right; rw [testBit_shl_U_mask _ r _ _ (by omega) (by omega), testBit_shl_U_mask _ r _ _ (by omega) (by omega)]; simp [hb]
    · left; exact ⟨Nat.testBit_lt_two_pow (lt_of_lt_of_le hr_v.1 (Nat.pow_le_pow_right (by omega) (by omega))),
                   Nat.testBit_lt_two_pow (lt_of_lt_of_le hr_v.2.1 (Nat.pow_le_pow_right (by omega) (by omega)))⟩
  have hz_val : ∀ u v : MaskF,
      valBit z0 z1 (codeOf (u, v)) =
      ∑ u_s : MaskF, if T_opt r u_s (u.erase r) (decide (r ∈ u))
                     then valBit x0 x1 (codeOf (u_s, v)) else 0 := by
    intro u v
    rw [sum_T_opt_eq r (fun u_s => valBit x0 x1 (codeOf (u_s, v))) u]
    have hu_lt := maskCode_lt u; have hv_lt := maskCode_lt v
    by_cases hru : r ∈ u
    · have hbt : (maskCode u).testBit r.val = true := by simpa [maskCode_testBit] using hru
      have hrz := hr_zero (maskCode u) (maskCode v) hu_lt hv_lt hbt
      simp only [hru, ite_true, z0, z1, codeOf, valBit, Nat.testBit_or, hrz.1, hrz.2, Bool.false_or]
      rw [testBit_shl_U_mask x0 r _ _ hu_lt hv_lt, testBit_shl_U_mask x1 r _ _ hu_lt hv_lt]
      simp only [hbt, ite_true]
      have hbd : 256 * (maskCode u - 2 ^ r.val) + maskCode v < 65536 := by
        have := Nat.sub_le (maskCode u) (2 ^ r.val); omega
      have hsub_f : (maskCode u - 2 ^ r.val).testBit r.val = false := testBit_pow2_sub_true hbt
      simp only [p0, p1, testBit_and_not _ _ _ hbd, mkMU_testBit r.val _ r.isLt hbd,
        show (256 * (maskCode u - 2 ^ r.val) + maskCode v) / 256 = maskCode u - 2 ^ r.val by omega,
        hsub_f, Bool.not_false, Bool.and_true, maskCode_erase hru]
    · have hbf : (maskCode u).testBit r.val = false := by simpa [maskCode_testBit] using hru
      simp only [hru, ite_false, z0, z1, codeOf, valBit, Nat.testBit_or]
      rw [testBit_shl_U_mask x0 r _ _ hu_lt hv_lt, testBit_shl_U_mask x1 r _ _ hu_lt hv_lt]
      simp only [hbf, Bool.false_eq_true, ite_false, Bool.or_false]
      rw [show ((if rpair.1.testBit (256 * maskCode u + maskCode v) = true then (1 : ZMod 3) else 0) +
                (if rpair.2.testBit (256 * maskCode u + maskCode v) = true then 2 else 0)) =
                valBit rpair.1 rpair.2 (256 * maskCode u + maskCode v) from rfl]
      rw [add8M3_valBit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hf_v _) (hf_v _) (hf_v _) (hf_v _) (hf_v _) (hf_v _) (hf_v _) (hf_v _)]
      have hterm : ∀ i : Fin 8,
          valBit (f0 i.val) (f1 i.val) (256 * maskCode u + maskCode v) =
          if i ∈ u then 0 else valBit x0 x1 (256 * maskCode (insert i u) + maskCode v) := by
        intro i
        simp only [f0, f1, valBit, testBit_shiftU _ i.val _ _ i.isLt hu_lt hv_lt, maskCode_testBit u i]
        by_cases hiu : i ∈ u
        · simp [hiu]
        · have hif : (maskCode u).testBit i.val = false := by simpa [maskCode_testBit] using hiu
          have hlt : maskCode u + 2 ^ i.val < 256 := testBit_add_pow2_lt_256 _ i.val hu_lt i.isLt hif
          have hbd : 256 * (maskCode u + 2 ^ i.val) + maskCode v < 65536 := by omega
          by_cases heq : i.val = r.val
          · simp [hiu, heq, maskCode_insert hiu]
          · have hrf : (maskCode u + 2 ^ i.val).testBit r.val = false := by
              rw [testBit_add_pow2_eq_of_ne hif (Ne.symm heq)]; exact hbf
            simp [hiu, heq, p0, p1, testBit_and_not _ _ _ hbd, mkMU_testBit r.val _ r.isLt hbd,
              show (256 * (maskCode u + 2 ^ i.val) + maskCode v) / 256 = maskCode u + 2 ^ i.val by omega,
              hrf, maskCode_insert hiu]
      rw [← Fin.sum_univ_eight (fun i => valBit (f0 (σ i).val) (f1 (σ i).val) (256 * maskCode u + maskCode v))]
      simp_rw [hterm]
      rw [Equiv.sum_comp σ (fun i : Fin 8 => if i ∈ u then (0 : ZMod 3) else valBit x0 x1 (256 * maskCode (insert i u) + maskCode v))]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ u <;> simp only [hi, ite_true, ite_false, valBit, codeOf]
      congr 1 <;> convert rfl
  -- Mirror step on v
  set q0 := z0 &&& (all1 ^^^ mkMV r.val)
  set q1 := z1 &&& (all1 ^^^ mkMV r.val)
  have hq : Valid2B q0 q1 := valid2B_and hz_v
  let g0 := fun (i : ℕ) => ((if i = r.val then z0 else q0) &&& mkMV i) >>> (1 <<< i)
  let g1 := fun (i : ℕ) => ((if i = r.val then z1 else q1) &&& mkMV i) >>> (1 <<< i)
  have hg_v : ∀ i, Valid2B (g0 i) (g1 i) := fun i => by
    by_cases h : i = r.val <;> exact valid2B_shr (valid2B_and (by simp only [h, ite_true, ite_false]; assumption))
  set tpair := add8M3 (g0 (σ 0).val) (g1 (σ 0).val) (g0 (σ 1).val) (g1 (σ 1).val)
                      (g0 (σ 2).val) (g1 (σ 2).val) (g0 (σ 3).val) (g1 (σ 3).val)
                      (g0 (σ 4).val) (g1 (σ 4).val) (g0 (σ 5).val) (g1 (σ 5).val)
                      (g0 (σ 6).val) (g1 (σ 6).val) (g0 (σ 7).val) (g1 (σ 7).val)
  have ht_v : Valid2B tpair.1 tpair.2 :=
    add8M3_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hg_v _) (hg_v _) (hg_v _) (hg_v _) (hg_v _) (hg_v _) (hg_v _) (hg_v _)
  have hg_zero_fin : ∀ (i : Fin 8) u v, u < 256 → v < 256 → v.testBit r.val = true →
      (g0 i.val).testBit (256 * u + v) = false ∧ (g1 i.val).testBit (256 * u + v) = false := by
    intro i u v hu hv hbv
    by_cases heq : i.val = r.val
    · simp only [g0, g1, heq, ite_true, testBit_shiftV _ r.val u v r.isLt hu hv, hbv, and_self]
    · simp only [g0, g1, heq, ite_false, testBit_shiftV _ i.val u v i.isLt hu hv]
      by_cases hbi : v.testBit i.val
      · simp [hbi]
      · have hlt : v + 2 ^ i.val < 256 := testBit_add_pow2_lt_256 v i.val hv i.isLt (Bool.eq_false_iff.mpr hbi)
        have hbd : 256 * u + (v + 2 ^ i.val) < 65536 := by omega
        have hbt : (v + 2 ^ i.val).testBit r.val = true := by
          rw [testBit_add_pow2_eq_of_ne (Bool.eq_false_iff.mpr hbi) (Ne.symm heq)]; exact hbv
        have hmod : (256 * u + (v + 2 ^ i.val)) % 256 = v + 2 ^ i.val := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        simp [hbi, q0, q1, testBit_and_not _ _ _ hbd, mkMV_testBit r.val _ r.isLt hbd, hmod, hbt]
  have ht_zero : ∀ u v, u < 256 → v < 256 → v.testBit r.val = true →
      tpair.1.testBit (256 * u + v) = false ∧ tpair.2.testBit (256 * u + v) = false := by
    intro u v hu hv hbv
    have hadd_z : ∀ a0 a1 b0 b1 idx,
        a0.testBit idx = false → a1.testBit idx = false →
        b0.testBit idx = false → b1.testBit idx = false →
        (addM3 a0 a1 b0 b1).1.testBit idx = false ∧ (addM3 a0 a1 b0 b1).2.testBit idx = false := by
      intro a0 a1 b0 b1 idx ha0 ha1 hb0 hb1
      simp [addM3, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, ha0, ha1, hb0, hb1]
    have h0 := hg_zero_fin (σ 0) u v hu hv hbv; have h1 := hg_zero_fin (σ 1) u v hu hv hbv
    have h2 := hg_zero_fin (σ 2) u v hu hv hbv; have h3 := hg_zero_fin (σ 3) u v hu hv hbv
    have h4 := hg_zero_fin (σ 4) u v hu hv hbv; have h5 := hg_zero_fin (σ 5) u v hu hv hbv
    have h6 := hg_zero_fin (σ 6) u v hu hv hbv; have h7 := hg_zero_fin (σ 7) u v hu hv hbv
    have hs := hadd_z _ _ _ _ _ h0.1 h0.2 h1.1 h1.2
    have ht := hadd_z _ _ _ _ _ h2.1 h2.2 h3.1 h3.2
    have hu' := hadd_z _ _ _ _ _ h4.1 h4.2 h5.1 h5.2
    have hv' := hadd_z _ _ _ _ _ h6.1 h6.2 h7.1 h7.2
    have hp' := hadd_z _ _ _ _ _ hs.1 hs.2 ht.1 ht.2
    have hq' := hadd_z _ _ _ _ _ hu'.1 hu'.2 hv'.1 hv'.2
    exact hadd_z _ _ _ _ _ hp'.1 hp'.2 hq'.1 hq'.2
  set w0 := tpair.1 ||| (q0 <<< (1 <<< r.val))
  set w1 := tpair.2 ||| (q1 <<< (1 <<< r.val))
  have hw_v : Valid2B w0 w1 := valid2B_or_disj_bit ht_v (valid2B_shl_and_not_V r hz_v) fun idx => by
    by_cases hidx : idx < 65536
    · have hi_eq : idx = 256 * (idx / 256) + idx % 256 := by omega
      rw [hi_eq]
      by_cases hb : (idx % 256).testBit r.val = true
      · left; exact ht_zero _ _ (by omega) (by omega) hb
      · right; rw [testBit_shl_V_mask _ r _ _ (by omega) (by omega), testBit_shl_V_mask _ r _ _ (by omega) (by omega)]; simp [hb]
    · left; exact ⟨Nat.testBit_lt_two_pow (lt_of_lt_of_le ht_v.1 (Nat.pow_le_pow_right (by omega) (by omega))),
                   Nat.testBit_lt_two_pow (lt_of_lt_of_le ht_v.2.1 (Nat.pow_le_pow_right (by omega) (by omega)))⟩
  have hw_val : ∀ u v : MaskF,
      valBit w0 w1 (codeOf (u, v)) =
      ∑ v_s : MaskF, if T_opt r v_s (v.erase r) (decide (r ∈ v))
                     then valBit z0 z1 (codeOf (u, v_s)) else 0 := by
    intro u v
    rw [sum_T_opt_eq r (fun v_s => valBit z0 z1 (codeOf (u, v_s))) v]
    have hu_lt := maskCode_lt u; have hv_lt := maskCode_lt v
    by_cases hrv : r ∈ v
    · have hbt : (maskCode v).testBit r.val = true := by simpa [maskCode_testBit] using hrv
      have htz := ht_zero (maskCode u) (maskCode v) hu_lt hv_lt hbt
      simp only [hrv, ite_true, w0, w1, codeOf, valBit, Nat.testBit_or, htz.1, htz.2, Bool.false_or]
      rw [testBit_shl_V_mask z0 r _ _ hu_lt hv_lt, testBit_shl_V_mask z1 r _ _ hu_lt hv_lt]
      simp only [hbt, ite_true]
      have hsub_lt : maskCode v - 2 ^ r.val < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hv_lt
      have hbd : 256 * maskCode u + (maskCode v - 2 ^ r.val) < 65536 := by omega
      have hsub_f : (maskCode v - 2 ^ r.val).testBit r.val = false := testBit_pow2_sub_true hbt
      have hmod : (256 * maskCode u + (maskCode v - 2 ^ r.val)) % 256 = maskCode v - 2 ^ r.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
      simp only [q0, q1, testBit_and_not _ _ _ hbd, mkMV_testBit r.val _ r.isLt hbd, hmod,
        hsub_f, Bool.not_false, Bool.and_true, maskCode_erase hrv]
    · have hbf : (maskCode v).testBit r.val = false := by simpa [maskCode_testBit] using hrv
      simp only [hrv, ite_false, w0, w1, codeOf, valBit, Nat.testBit_or]
      rw [testBit_shl_V_mask z0 r _ _ hu_lt hv_lt, testBit_shl_V_mask z1 r _ _ hu_lt hv_lt]
      simp only [hbf, Bool.false_eq_true, ite_false, Bool.or_false]
      rw [show ((if tpair.1.testBit (256 * maskCode u + maskCode v) = true then (1 : ZMod 3) else 0) +
                (if tpair.2.testBit (256 * maskCode u + maskCode v) = true then 2 else 0)) =
                valBit tpair.1 tpair.2 (256 * maskCode u + maskCode v) from rfl]
      rw [add8M3_valBit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hg_v _) (hg_v _) (hg_v _) (hg_v _) (hg_v _) (hg_v _) (hg_v _) (hg_v _)]
      have hterm : ∀ i : Fin 8,
          valBit (g0 i.val) (g1 i.val) (256 * maskCode u + maskCode v) =
          if i ∈ v then 0 else valBit z0 z1 (256 * maskCode u + maskCode (insert i v)) := by
        intro i
        simp only [g0, g1, valBit, testBit_shiftV _ i.val _ _ i.isLt hu_lt hv_lt, maskCode_testBit v i]
        by_cases hiv : i ∈ v
        · simp [hiv]
        · have hif : (maskCode v).testBit i.val = false := by simpa [maskCode_testBit] using hiv
          have hlt : maskCode v + 2 ^ i.val < 256 := testBit_add_pow2_lt_256 _ i.val hv_lt i.isLt hif
          have hbd : 256 * maskCode u + (maskCode v + 2 ^ i.val) < 65536 := by omega
          have hmod : (256 * maskCode u + (maskCode v + 2 ^ i.val)) % 256 = maskCode v + 2 ^ i.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          by_cases heq : i.val = r.val
          · simp [hiv, heq, maskCode_insert hiv]
          · have hrf : (maskCode v + 2 ^ i.val).testBit r.val = false := by
              rw [testBit_add_pow2_eq_of_ne hif (Ne.symm heq)]; exact hbf
            simp [hiv, heq, q0, q1, testBit_and_not _ _ _ hbd, mkMV_testBit r.val _ r.isLt hbd,
              hmod, hrf, maskCode_insert hiv]
      rw [← Fin.sum_univ_eight (fun i => valBit (g0 (σ i).val) (g1 (σ i).val) (256 * maskCode u + maskCode v))]
      simp_rw [hterm]
      rw [Equiv.sum_comp σ (fun i : Fin 8 => if i ∈ v then (0 : ZMod 3) else valBit z0 z1 (256 * maskCode u + maskCode (insert i v)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ v <;> simp only [hi, ite_true, ite_false, valBit, codeOf]
      congr 1 <;> convert rfl
  -- Bit-r swap between u and v
  refine ⟨⟨swapBit_r_lt w0 r.val r.isLt hw_v.1, swapBit_r_lt w1 r.val r.isLt hw_v.2.1, ?_⟩, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 65536
    · have hi_eq : i = 256 * (i / 256) + i % 256 := by omega
      rw [hi_eq, testBit_swapBit_r w0 r.val _ _ r.isLt (by omega) (by omega),
          testBit_swapBit_r w1 r.val _ _ r.isLt (by omega) (by omega)]
      split_ifs
      · simpa [Nat.testBit_and] using congrArg (fun n => n.testBit (256 * (i / 256) + i % 256)) hw_v.2.2
      · simpa [Nat.testBit_and] using congrArg (fun n => n.testBit (256 * (i / 256 - 2 ^ r.val) + (i % 256 + 2 ^ r.val))) hw_v.2.2
      · simpa [Nat.testBit_and] using congrArg (fun n => n.testBit (256 * (i / 256 + 2 ^ r.val) + (i % 256 - 2 ^ r.val))) hw_v.2.2
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (swapBit_r_lt w0 r.val r.isLt hw_v.1)
        (Nat.pow_le_pow_right (by omega) (by omega))), Bool.false_and]
  · rintro ⟨tu, tv⟩
    let tu' : MaskF := if r ∈ tv then insert r (tu.erase r) else tu.erase r
    let tv' : MaskF := if r ∈ tu then insert r (tv.erase r) else tv.erase r
    have hsw_val : valBit
        ((w0 &&& (all1 ^^^ ((all1 ^^^ mkMU r.val) &&& mkMV r.val ||| mkMU r.val &&& (all1 ^^^ mkMV r.val)))) |||
         ((w0 &&& ((all1 ^^^ mkMU r.val) &&& mkMV r.val)) <<< (255 * 2 ^ r.val)) |||
         ((w0 &&& (mkMU r.val &&& (all1 ^^^ mkMV r.val))) >>> (255 * 2 ^ r.val)))
        ((w1 &&& (all1 ^^^ ((all1 ^^^ mkMU r.val) &&& mkMV r.val ||| mkMU r.val &&& (all1 ^^^ mkMV r.val)))) |||
         ((w1 &&& ((all1 ^^^ mkMU r.val) &&& mkMV r.val)) <<< (255 * 2 ^ r.val)) |||
         ((w1 &&& (mkMU r.val &&& (all1 ^^^ mkMV r.val))) >>> (255 * 2 ^ r.val)))
        (codeOf (tu, tv)) = valBit w0 w1 (codeOf (tu', tv')) := by
      unfold valBit codeOf
      rw [testBit_swapBit_r w0 r.val _ _ r.isLt (maskCode_lt tu) (maskCode_lt tv),
          testBit_swapBit_r w1 r.val _ _ r.isLt (maskCode_lt tu) (maskCode_lt tv),
          maskCode_testBit tu r, maskCode_testBit tv r]
      by_cases h1 : r ∈ tu <;> by_cases h2 : r ∈ tv
      · simp [h1, h2, tu', tv', Finset.insert_erase h1, Finset.insert_erase h2]
      · simp [h1, h2, tu', tv', maskCode_erase h1, Finset.erase_eq_of_notMem h2, maskCode_insert h2]
      · simp [h1, h2, tu', tv', Finset.erase_eq_of_notMem h1, maskCode_insert h1, maskCode_erase h2]
      · simp [h1, h2, tu', tv', Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2]
    rw [hsw_val, hw_val tu' tv']
    simp_rw [hz_val]
    have htu'_e : tu'.erase r = tu.erase r := by
      by_cases h : r ∈ tv <;> simp [tu', h]
    have htv'_e : tv'.erase r = tv.erase r := by
      by_cases h : r ∈ tu <;> simp [tv', h]
    have htu'_m : (r ∈ tu') ↔ (r ∈ tv) := by
      by_cases h : r ∈ tv <;> simp [tu', h]
    have htv'_m : (r ∈ tv') ↔ (r ∈ tu) := by
      by_cases h : r ∈ tu <;> simp [tv', h]
    rw [htu'_e, htv'_e, Fintype.sum_prod_type]
    simp only [decide_eq_decide.mpr htu'_m, decide_eq_decide.mpr htv'_m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun su _ => ?_
    by_cases h1 : T_opt r su (tv.erase r) (decide (r ∈ tu)) = true
    · simp only [h1, ite_true]
      refine Finset.sum_congr rfl fun sv _ => ?_
      by_cases h2 : T_opt r sv (tu.erase r) (decide (r ∈ tv)) = true <;> simp [M_rot, h1, h2]
    · simp only [h1, Bool.false_eq_true, ite_false, M_rot, Bool.and_false, Nat.cast_zero, mul_zero,
        Finset.sum_const_zero]

/-- Slot-first permutation: maps `0 ↦ r` and `1..7` to the remaining slots in order. -/
def slotPerm (r : Fin 8) : Equiv.Perm (Fin 8) where
  toFun i :=
    if i.val = 0 then r
    else if i.val ≤ r.val then ⟨i.val - 1, by omega⟩
    else i
  invFun i :=
    if i = r then 0
    else if h : i.val < r.val then ⟨i.val + 1, by omega⟩
    else i
  left_inv i := by fin_cases r <;> fin_cases i <;> decide
  right_inv i := by fin_cases r <;> fin_cases i <;> decide

lemma step0_eq (x0 x1 : ℕ) : step0 x0 x1 = stepRPerm 0 (slotPerm 0) x0 x1 := by
  dsimp only [step0, stepRPerm, slotPerm, Equiv.coe_fn_mk,
    nu0, nv0, m01_0, m10_0, mk_0,
    u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk,
    Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    reduceIte, Nat.reduceEqDiff,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rfl
lemma step1_eq (x0 x1 : ℕ) : step1 x0 x1 = stepRPerm 1 (slotPerm 1) x0 x1 := by
  dsimp only [step1, stepRPerm, slotPerm, Equiv.coe_fn_mk,
    nu1, nv1, m01_1, m10_1, mk_1,
    u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk,
    Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    reduceIte, Nat.reduceEqDiff,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rfl
lemma step2_eq (x0 x1 : ℕ) : step2 x0 x1 = stepRPerm 2 (slotPerm 2) x0 x1 := by
  dsimp only [step2, stepRPerm, slotPerm, Equiv.coe_fn_mk,
    nu2, nv2, m01_2, m10_2, mk_2,
    u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk,
    Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    reduceIte, Nat.reduceEqDiff,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rfl
lemma step3_eq (x0 x1 : ℕ) : step3 x0 x1 = stepRPerm 3 (slotPerm 3) x0 x1 := by
  dsimp only [step3, stepRPerm, slotPerm, Equiv.coe_fn_mk,
    nu3, nv3, m01_3, m10_3, mk_3,
    u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk,
    Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    reduceIte, Nat.reduceEqDiff,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rfl
lemma step4_eq (x0 x1 : ℕ) : step4 x0 x1 = stepRPerm 4 (slotPerm 4) x0 x1 := by
  dsimp only [step4, stepRPerm, slotPerm, Equiv.coe_fn_mk,
    nu4, nv4, m01_4, m10_4, mk_4,
    u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk,
    Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    reduceIte, Nat.reduceEqDiff,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rfl
lemma step5_eq (x0 x1 : ℕ) : step5 x0 x1 = stepRPerm 5 (slotPerm 5) x0 x1 := by
  dsimp only [step5, stepRPerm, slotPerm, Equiv.coe_fn_mk,
    nu5, nv5, m01_5, m10_5, mk_5,
    u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk,
    Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    reduceIte, Nat.reduceEqDiff,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rfl
lemma step6_eq (x0 x1 : ℕ) : step6 x0 x1 = stepRPerm 6 (slotPerm 6) x0 x1 := by
  dsimp only [step6, stepRPerm, slotPerm, Equiv.coe_fn_mk,
    nu6, nv6, m01_6, m10_6, mk_6,
    u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk,
    Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    reduceIte, Nat.reduceEqDiff,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rfl
lemma step7_eq (x0 x1 : ℕ) : step7 x0 x1 = stepRPerm 7 (slotPerm 7) x0 x1 := by
  dsimp only [step7, stepRPerm, slotPerm, Equiv.coe_fn_mk,
    nu7, nv7, m01_7, m10_7, mk_7,
    u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2, v3, v4, v5, v6, v7]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_mk,
    Nat.reduceShiftLeft, Nat.reducePow, Nat.reduceMul, Nat.reduceSub,
    reduceIte, Nat.reduceEqDiff,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  rfl

lemma stepK_sound (r : Fin 8) (x0 x1 : ℕ) (hx : Valid2B x0 x1) :
    let stepFn := match r.val with
      | 0 => step0 | 1 => step1 | 2 => step2 | 3 => step3
      | 4 => step4 | 5 => step5 | 6 => step6 | _ => step7
    Valid2B (stepFn x0 x1).1 (stepFn x0 x1).2 ∧
    ∀ t : StateF,
      valBit (stepFn x0 x1).1 (stepFn x0 x1).2 (codeOf t) =
      ∑ s : StateF, valBit x0 x1 (codeOf s) * (M_rot r s t : ZMod 3) := by
  fin_cases r <;> simpa [step0_eq, step1_eq, step2_eq, step3_eq, step4_eq, step5_eq, step6_eq, step7_eq]
    using stepRPerm_valid_and_valBit _ (slotPerm _) x0 x1 hx

/-! ### Part 6: `accUpd`, `step8B`, `runBlocksB`, `checkChunk13`, `checkLastChunk13` soundness -/

lemma accUpd_valid_and_valBit (q a0 a1 x0 x1 : ℕ) (hq : q &&& 3 < 3)
    (ha : Valid2B a0 a1) (hx : Valid2B x0 x1) :
    Valid2B (accUpd q a0 a1 x0 x1).1 (accUpd q a0 a1 x0 x1).2 ∧
    ∀ idx, valBit (accUpd q a0 a1 x0 x1).1 (accUpd q a0 a1 x0 x1).2 idx =
      valBit a0 a1 idx + ((q &&& 3 : ℕ) : ZMod 3) * valBit x0 x1 idx := by
  unfold accUpd
  have hcases : q &&& 3 = 0 ∨ q &&& 3 = 1 ∨ q &&& 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h]
  · refine ⟨ha, fun idx => by simp⟩
  · refine ⟨addM3_valid _ _ _ _ ha hx, fun idx => ?_⟩
    change valBit (addM3 a0 a1 x0 x1).1 (addM3 a0 a1 x0 x1).2 idx = _
    rw [addM3_valBit _ _ _ _ _ ha hx]; simp
  · refine ⟨addM3_valid _ _ _ _ ha (valid2B_swap hx), fun idx => ?_⟩
    change valBit (addM3 a0 a1 x1 x0).1 (addM3 a0 a1 x1 x0).2 idx = _
    rw [addM3_valBit _ _ _ _ _ ha (valid2B_swap hx), valBit_swap hx]; norm_num

/-- Soundness of `checkRev2Tree`. -/
lemma checkRev2Tree_sound : ∀ (k n x y : ℕ), n < 2 ^ k →
    checkRev2Tree k n x y = true →
    ∀ i ≤ n, digit2 x i = digit2 y (n - i)
  | 0, n, x, y, hn, hc, i, hi => by
    have hn0 : n = 0 := by simp at hn; omega
    have hi0 : i = 0 := by omega
    subst hn0; subst hi0
    simp only [checkRev2Tree, ite_true, beq_iff_eq] at hc
    simpa [digit2] using hc
  | k + 1, n, x, y, hn, hc, i, hi => by
    simp only [checkRev2Tree, Nat.shiftLeft_eq, one_mul] at hc
    by_cases hlt : n < 2 ^ k
    · simp only [hlt, ite_true] at hc
      exact checkRev2Tree_sound k n x y hlt hc i hi
    · simp only [hlt, ite_false, Bool.and_eq_true] at hc
      rcases hc with ⟨hcL, hcR⟩
      by_cases hil : i < 2 ^ k
      · have ih := checkRev2Tree_sound k (2 ^ k - 1) x (y >>> (2 * (n + 1 - 2 ^ k)))
          (Nat.sub_lt (by positivity) (by omega)) hcL i (by omega)
        rw [ih]; unfold digit2
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← pow_add]
        congr 3; omega
      · have ih := checkRev2Tree_sound k (n - 2 ^ k) (x >>> (2 * 2 ^ k)) y
          (by rw [pow_succ] at hn; omega) hcR (i - 2 ^ k) (by omega)
        have hlhs : digit2 (x >>> (2 * 2 ^ k)) (i - 2 ^ k) = digit2 x i := by
          unfold digit2
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              Nat.div_div_eq_div_mul, ← pow_add]
          congr 3; omega
        rw [← hlhs, ih]; congr 1; omega

/-- If `Q_rev(X)` annihilates `vecCanon k t` for all `t : StateF`,
    then shifting by any `m : ℕ` still annihilates `vecCanon (k + m) t`. -/
lemma annihilate_shift (c : ℕ → ZMod 3) (D : ℕ)
    (h0 : ∀ t : StateF, ∑ k ∈ Finset.range (D + 1), c k * (vecCanon k t : ZMod 3) = 0) :
    ∀ m (t : StateF), ∑ k ∈ Finset.range (D + 1), c k * (vecCanon (k + m) t : ZMod 3) = 0 := by
  intro m; induction m with
  | zero => intro t; simpa using h0 t
  | succ m ih =>
    intro t
    have hstep : ∀ k, (vecCanon (k + (m + 1)) t : ZMod 3) =
        ∑ s : StateF, (vecCanon (k + m) s : ZMod 3) * (M_canon s t : ZMod 3) := fun k => by
      rw [show k + (m + 1) = (k + m) + 1 by omega, vecCanon]
      push_cast; rfl
    simp_rw [hstep, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.sum_mul, ih s, zero_mul]

/-! ### Part 7: `step8B`, `runBlocksB`, `checkChunk13`, `checkLastChunk13` soundness -/

private lemma sum_range_eight_mul (M : ℕ) (f : ℕ → ZMod 3) :
    ∑ i ∈ Finset.range (8 * M), f i =
    (∑ m ∈ Finset.range M, f (8 * m + 0)) + (∑ m ∈ Finset.range M, f (8 * m + 1)) +
    (∑ m ∈ Finset.range M, f (8 * m + 2)) + (∑ m ∈ Finset.range M, f (8 * m + 3)) +
    (∑ m ∈ Finset.range M, f (8 * m + 4)) + (∑ m ∈ Finset.range M, f (8 * m + 5)) +
    (∑ m ∈ Finset.range M, f (8 * m + 6)) + (∑ m ∈ Finset.range M, f (8 * m + 7)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 8 * (M + 1) = 8 * M + 8 by ring]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ]
    ring

private lemma digit2_or_shift_eq (s val j m : ℕ) (hval : val < 3)
    (hhi : ∀ i, j ≤ i → digit2 s i = 0) :
    digit2 (s ||| (val <<< (2 * j))) m = if m = j then val else digit2 s m := by
  unfold digit2
  have hsh : val <<< (2 * j) = val * 2 ^ (2 * j) := Nat.shiftLeft_eq _ _
  have hbd_val : val < 4 := by omega
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, hsh, Nat.testBit_mul_two_pow]
  by_cases hm : m = j
  · subst hm
    have hs0 := hhi m le_rfl; unfold digit2 at hs0
    have hsb : ∀ c < 2, s.testBit (2 * m + c) = false := fun c hc => by
      have := congrArg (fun n => n.testBit c) hs0
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at this
      have h3 : (3 : ℕ).testBit c = true := by interval_cases c <;> decide
      simpa [h3] using this
    by_cases hb : b < 2
    · rw [hsb b hb, Bool.false_or]
      have h3 : (3 : ℕ).testBit b = true := by interval_cases b <;> decide
      simp [h3, show 2 * m ≤ 2 * m + b by omega, show 2 * m + b - 2 * m = b by omega]
    · have h3 : (3 : ℕ).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have hv_f : val.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : val < 2 ^ 2)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h3, hv_f]
  · simp only [hm, ite_false]
    by_cases hb : b < 2
    · have h3 : (3 : ℕ).testBit b = true := by interval_cases b <;> decide
      have hv_f : (decide (2 * j ≤ 2 * m + b) && val.testBit (2 * m + b - 2 * j)) = false := by
        by_cases hle : 2 * j ≤ 2 * m + b
        · simp only [hle, decide_true, Bool.true_and]
          have hge : 2 ≤ 2 * m + b - 2 * j := by omega
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hbd_val
            (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge))
        · simp [hle]
      rw [hv_f, Bool.or_false, Nat.testBit_and, Nat.testBit_shiftRight, h3]
    · have h3 : (3 : ℕ).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 3 < 2 ^ 2)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [Nat.testBit_and, h3]

private lemma digit2_shr (q a b : ℕ) : digit2 (q >>> (2 * a)) b = digit2 q (a + b) := by
  unfold digit2
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add, show 2 * a + 2 * b = 2 * (a + b) by ring]

private lemma codeOf_empty : codeOf (∅, ∅) = 0 := by simp [codeOf, maskCode]

private lemma vecRot_succ_mod3 (n : ℕ) (t : StateF) :
    (vecRot (n + 1) t : ZMod 3) =
    ∑ s : StateF, (vecRot n s : ZMod 3) * (M_rot ⟨n % 8, Nat.mod_lt _ (by omega)⟩ s t : ZMod 3) := by
  rw [vecRot]; push_cast; rfl

/-- Loop invariant for `step8B` and `runBlocksB`. -/
def Inv8B (j0 : ℕ) (st : State8B) (j : ℕ) : Prop :=
  j0 % 8 = 0 ∧ j % 8 = 0 ∧
  Valid2B st.x0 st.x1 ∧
  (∀ t : StateF, valBit st.x0 st.x1 (codeOf t) = (vecRot (j0 + j) t : ZMod 3)) ∧
  (∀ m : ℕ, digit2 st.s m = if m < j then (vecRot (j0 + m) (∅, ∅) : ZMod 3).val else 0) ∧
  Valid2B st.a00 st.a01 ∧ Valid2B st.a10 st.a11 ∧ Valid2B st.a20 st.a21 ∧ Valid2B st.a30 st.a31 ∧
  Valid2B st.a40 st.a41 ∧ Valid2B st.a50 st.a51 ∧ Valid2B st.a60 st.a61 ∧ Valid2B st.a70 st.a71 ∧
  (∀ t : StateF, valBit st.a00 st.a01 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + 0) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + 0) t : ZMod 3)) ∧
  (∀ t : StateF, valBit st.a10 st.a11 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + 1) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + 1) t : ZMod 3)) ∧
  (∀ t : StateF, valBit st.a20 st.a21 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + 2) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + 2) t : ZMod 3)) ∧
  (∀ t : StateF, valBit st.a30 st.a31 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + 3) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + 3) t : ZMod 3)) ∧
  (∀ t : StateF, valBit st.a40 st.a41 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + 4) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + 4) t : ZMod 3)) ∧
  (∀ t : StateF, valBit st.a50 st.a51 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + 5) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + 5) t : ZMod 3)) ∧
  (∀ t : StateF, valBit st.a60 st.a61 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + 6) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + 6) t : ZMod 3)) ∧
  (∀ t : StateF, valBit st.a70 st.a71 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + 7) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + 7) t : ZMod 3))

lemma step8B_sound (j0 j : ℕ) (st : State8B)
    (hq_lt : ∀ i, digit2 qRevPacked i < 3)
    (hinv : Inv8B j0 st j) :
    Inv8B j0 (step8B st j (qRevPacked >>> (2 * (j0 + j)))) (j + 8) := by
  rcases hinv with ⟨hj0, hj, hx0_v, hx0_val, hs_inv,
    ha0v, ha1v, ha2v, ha3v, ha4v, ha5v, ha6v, ha7v,
    ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  have hmod : ∀ (k : ℕ) (hk : k < 8), (⟨(j0 + (j + k)) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨k, hk⟩ :=
    fun k hk => Fin.ext (show (j0 + (j + k)) % 8 = k by omega)
  have hs_k : ∀ (k : ℕ) (s x0 x1 : ℕ), Valid2B x0 x1 →
      (∀ t : StateF, valBit x0 x1 (codeOf t) = (vecRot (j0 + (j + k)) t : ZMod 3)) →
      (∀ m : ℕ, digit2 s m = if m < j + k then (vecRot (j0 + m) (∅, ∅) : ZMod 3).val else 0) →
      ∀ m : ℕ, digit2 (s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + k)))) m =
        if m < j + (k + 1) then (vecRot (j0 + m) (∅, ∅) : ZMod 3).val else 0 := by
    intro k s x0 x1 hxv hxf hsinv m
    have hpk : ((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) = (vecRot (j0 + (j + k)) (∅, ∅) : ZMod 3).val := by
      rw [valBit_pack_eq_val hxv, ← codeOf_empty, hxf (∅, ∅)]
    rw [hpk, digit2_or_shift_eq s _ (j + k) m (ZMod.val_lt _) (fun i hi => by rw [hsinv]; simp [show ¬(i < j + k) by omega])]
    by_cases hm : m = j + k
    · subst hm; simp [show j + k < j + (k + 1) by omega, Nat.add_assoc]
    · rw [if_neg hm, hsinv]
      by_cases hlt : m < j + k
      · simp [hlt, show m < j + (k + 1) by omega]
      · simp [hlt, show ¬(m < j + (k + 1)) by omega]
  have hacc_k : ∀ (k : ℕ) (a0 a1 x0 x1 : ℕ), Valid2B a0 a1 → Valid2B x0 x1 →
      (∀ t : StateF, valBit a0 a1 (codeOf t) = ∑ m ∈ Finset.range (j / 8), ((digit2 qRevPacked (j0 + 8 * m + k) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + k) t : ZMod 3)) →
      (∀ t : StateF, valBit x0 x1 (codeOf t) = (vecRot (j0 + (j + k)) t : ZMod 3)) →
      Valid2B (accUpd ((qRevPacked >>> (2 * (j0 + j))) >>> (2 * k)) a0 a1 x0 x1).1
              (accUpd ((qRevPacked >>> (2 * (j0 + j))) >>> (2 * k)) a0 a1 x0 x1).2 ∧
      (∀ t : StateF, valBit (accUpd ((qRevPacked >>> (2 * (j0 + j))) >>> (2 * k)) a0 a1 x0 x1).1
                            (accUpd ((qRevPacked >>> (2 * (j0 + j))) >>> (2 * k)) a0 a1 x0 x1).2 (codeOf t) =
        ∑ m ∈ Finset.range ((j + 8) / 8), ((digit2 qRevPacked (j0 + 8 * m + k) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + k) t : ZMod 3)) := by
    intro k a0 a1 x0 x1 hav hxv haf hxf
    have hqeq : ((qRevPacked >>> (2 * (j0 + j))) >>> (2 * k)) &&& 3 = digit2 qRevPacked (j0 + j + k) := by
      change digit2 ((qRevPacked >>> (2 * (j0 + j))) >>> (2 * k)) 0 = _
      rw [digit2_shr, digit2_shr]; simp [Nat.add_assoc]
    have hqb : ((qRevPacked >>> (2 * (j0 + j))) >>> (2 * k)) &&& 3 < 3 := by rw [hqeq]; exact hq_lt _
    have hau := accUpd_valid_and_valBit _ a0 a1 x0 x1 hqb hav hxv
    refine ⟨hau.1, fun t => ?_⟩
    rw [hau.2, haf t, hxf t, hqeq, show (j + 8) / 8 = j / 8 + 1 by omega, Finset.sum_range_succ]
    have hidx_eq : j0 + 8 * (j / 8) + k = j0 + j + k := by omega
    rw [hidx_eq, show j0 + (j + k) = j0 + j + k by omega]
  have hst_k : ∀ (k : Fin 8) (x0 x1 : ℕ), Valid2B x0 x1 →
      (∀ t : StateF, valBit x0 x1 (codeOf t) = (vecRot (j0 + (j + k.val)) t : ZMod 3)) →
      let stp := match k.val with
        | 0 => step0 | 1 => step1 | 2 => step2 | 3 => step3
        | 4 => step4 | 5 => step5 | 6 => step6 | _ => step7
      Valid2B (stp x0 x1).1 (stp x0 x1).2 ∧
      (∀ t : StateF, valBit (stp x0 x1).1 (stp x0 x1).2 (codeOf t) = (vecRot (j0 + (j + (k.val + 1))) t : ZMod 3)) := by
    intro k x0 x1 hxv hxf
    have hs := stepK_sound k x0 x1 hxv
    refine ⟨hs.1, fun t => ?_⟩
    rw [hs.2 t, show j0 + (j + (k.val + 1)) = (j0 + (j + k.val)) + 1 by omega, vecRot_succ_mod3, hmod k.val k.isLt]
    refine Finset.sum_congr rfl fun s _ => by rw [hxf s]
  -- Abstract every intermediate pair so step0..step7 are NEVER unfolded during defeq checks!
  set q := qRevPacked >>> (2 * (j0 + j))
  unfold step8B
  dsimp only
  rcases hA0 : accUpd q st.a00 st.a01 st.x0 st.x1 with ⟨a00, a01⟩
  rcases hX1 : step0 st.x0 st.x1 with ⟨x10, x11⟩
  rcases hA1 : accUpd (q >>> 2) st.a10 st.a11 x10 x11 with ⟨a10, a11⟩
  rcases hX2 : step1 x10 x11 with ⟨x20, x21⟩
  rcases hA2 : accUpd (q >>> 4) st.a20 st.a21 x20 x21 with ⟨a20, a21⟩
  rcases hX3 : step2 x20 x21 with ⟨x30, x31⟩
  rcases hA3 : accUpd (q >>> 6) st.a30 st.a31 x30 x31 with ⟨a30, a31⟩
  rcases hX4 : step3 x30 x31 with ⟨x40, x41⟩
  rcases hA4 : accUpd (q >>> 8) st.a40 st.a41 x40 x41 with ⟨a40, a41⟩
  rcases hX5 : step4 x40 x41 with ⟨x50, x51⟩
  rcases hA5 : accUpd (q >>> 10) st.a50 st.a51 x50 x51 with ⟨a50, a51⟩
  rcases hX6 : step5 x50 x51 with ⟨x60, x61⟩
  rcases hA6 : accUpd (q >>> 12) st.a60 st.a61 x60 x61 with ⟨a60, a61⟩
  rcases hX7 : step6 x60 x61 with ⟨x70, x71⟩
  rcases hA7 : accUpd (q >>> 14) st.a70 st.a71 x70 x71 with ⟨a70, a71⟩
  rcases hX8 : step7 x70 x71 with ⟨x80, x81⟩
  dsimp only
  have hx0_val' : ∀ t, valBit st.x0 st.x1 (codeOf t) = (vecRot (j0 + (j + 0)) t : ZMod 3) := by simpa using hx0_val
  have hs_inv' : ∀ m, digit2 st.s m = if m < j + 0 then (vecRot (j0 + m) (∅, ∅) : ZMod 3).val else 0 := by simpa using hs_inv
  have pA0 := hacc_k 0 st.a00 st.a01 st.x0 st.x1 ha0v hx0_v ha0 hx0_val'
  rw [Nat.shiftRight_zero, hA0] at pA0
  have pS0 := hs_k 0 st.s st.x0 st.x1 hx0_v hx0_val' hs_inv'
  have pX1 := hst_k 0 st.x0 st.x1 hx0_v hx0_val'; change Valid2B (step0 st.x0 st.x1).1 (step0 st.x0 st.x1).2 ∧ (∀ t : StateF, valBit (step0 st.x0 st.x1).1 (step0 st.x0 st.x1).2 (codeOf t) = (vecRot (j0 + (j + 1)) t : ZMod 3)) at pX1; rw [hX1] at pX1
  have pA1 := hacc_k 1 st.a10 st.a11 x10 x11 ha1v pX1.1 ha1 pX1.2; rw [hA1] at pA1
  have pS1 := hs_k 1 _ x10 x11 pX1.1 pX1.2 pS0
  have pX2 := hst_k 1 x10 x11 pX1.1 pX1.2; change Valid2B (step1 x10 x11).1 (step1 x10 x11).2 ∧ (∀ t : StateF, valBit (step1 x10 x11).1 (step1 x10 x11).2 (codeOf t) = (vecRot (j0 + (j + 2)) t : ZMod 3)) at pX2; rw [hX2] at pX2
  have pA2 := hacc_k 2 st.a20 st.a21 x20 x21 ha2v pX2.1 ha2 pX2.2; rw [hA2] at pA2
  have pS2 := hs_k 2 _ x20 x21 pX2.1 pX2.2 pS1
  have pX3 := hst_k 2 x20 x21 pX2.1 pX2.2; change Valid2B (step2 x20 x21).1 (step2 x20 x21).2 ∧ (∀ t : StateF, valBit (step2 x20 x21).1 (step2 x20 x21).2 (codeOf t) = (vecRot (j0 + (j + 3)) t : ZMod 3)) at pX3; rw [hX3] at pX3
  have pA3 := hacc_k 3 st.a30 st.a31 x30 x31 ha3v pX3.1 ha3 pX3.2; rw [hA3] at pA3
  have pS3 := hs_k 3 _ x30 x31 pX3.1 pX3.2 pS2
  have pX4 := hst_k 3 x30 x31 pX3.1 pX3.2; change Valid2B (step3 x30 x31).1 (step3 x30 x31).2 ∧ (∀ t : StateF, valBit (step3 x30 x31).1 (step3 x30 x31).2 (codeOf t) = (vecRot (j0 + (j + 4)) t : ZMod 3)) at pX4; rw [hX4] at pX4
  have pA4 := hacc_k 4 st.a40 st.a41 x40 x41 ha4v pX4.1 ha4 pX4.2; rw [hA4] at pA4
  have pS4 := hs_k 4 _ x40 x41 pX4.1 pX4.2 pS3
  have pX5 := hst_k 4 x40 x41 pX4.1 pX4.2; change Valid2B (step4 x40 x41).1 (step4 x40 x41).2 ∧ (∀ t : StateF, valBit (step4 x40 x41).1 (step4 x40 x41).2 (codeOf t) = (vecRot (j0 + (j + 5)) t : ZMod 3)) at pX5; rw [hX5] at pX5
  have pA5 := hacc_k 5 st.a50 st.a51 x50 x51 ha5v pX5.1 ha5 pX5.2; rw [hA5] at pA5
  have pS5 := hs_k 5 _ x50 x51 pX5.1 pX5.2 pS4
  have pX6 := hst_k 5 x50 x51 pX5.1 pX5.2; change Valid2B (step5 x50 x51).1 (step5 x50 x51).2 ∧ (∀ t : StateF, valBit (step5 x50 x51).1 (step5 x50 x51).2 (codeOf t) = (vecRot (j0 + (j + 6)) t : ZMod 3)) at pX6; rw [hX6] at pX6
  have pA6 := hacc_k 6 st.a60 st.a61 x60 x61 ha6v pX6.1 ha6 pX6.2; rw [hA6] at pA6
  have pS6 := hs_k 6 _ x60 x61 pX6.1 pX6.2 pS5
  have pX7 := hst_k 6 x60 x61 pX6.1 pX6.2; change Valid2B (step6 x60 x61).1 (step6 x60 x61).2 ∧ (∀ t : StateF, valBit (step6 x60 x61).1 (step6 x60 x61).2 (codeOf t) = (vecRot (j0 + (j + 7)) t : ZMod 3)) at pX7; rw [hX7] at pX7
  have pA7 := hacc_k 7 st.a70 st.a71 x70 x71 ha7v pX7.1 ha7 pX7.2; rw [hA7] at pA7
  have pS7 := hs_k 7 _ x70 x71 pX7.1 pX7.2 pS6
  have pX8 := hst_k 7 x70 x71 pX7.1 pX7.2; change Valid2B (step7 x70 x71).1 (step7 x70 x71).2 ∧ (∀ t : StateF, valBit (step7 x70 x71).1 (step7 x70 x71).2 (codeOf t) = (vecRot (j0 + (j + 8)) t : ZMod 3)) at pX8; rw [hX8] at pX8
  exact ⟨hj0, by omega, pX8.1, pX8.2, pS7,
    pA0.1, pA1.1, pA2.1, pA3.1, pA4.1, pA5.1, pA6.1, pA7.1,
    pA0.2, pA1.2, pA2.2, pA3.2, pA4.2, pA5.2, pA6.2, pA7.2⟩

lemma runBlocksB_sound (j0 : ℕ) (hq_lt : ∀ i, digit2 qRevPacked i < 3) :
    ∀ (k j : ℕ) (st : State8B), Inv8B j0 st j →
      Inv8B j0 (runBlocksB k j (qRevPacked >>> (2 * (j0 + j))) st) (j + 8 * 2 ^ k)
  | 0, j, st, hinv => by
    simpa [runBlocksB] using step8B_sound j0 j st hq_lt hinv
  | k + 1, j, st, hinv => by
    simp only [runBlocksB, Nat.shiftLeft_eq, one_mul]
    have h1 := runBlocksB_sound j0 hq_lt k j st hinv
    have hqeq : (qRevPacked >>> (2 * (j0 + j))) >>> (16 * 2 ^ k) =
        qRevPacked >>> (2 * (j0 + (j + 8 * 2 ^ k))) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; ring
    rw [hqeq]
    have h2 := runBlocksB_sound j0 hq_lt k (j + 8 * 2 ^ k) _ h1
    have hidx : j + 8 * 2 ^ k + 8 * 2 ^ k = j + 8 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    rwa [hidx] at h2

lemma checkChunk13_sound (c xIn0 xIn1 xOut0 xOut1 ts0 ts1 : ℕ)
    (hq_lt : ∀ i, digit2 qRevPacked i < 3)
    (hIn_v : Valid2B (symToGrid1 xIn0) (symToGrid1 xIn1))
    (hIn_val : ∀ t : StateF, valBit (symToGrid1 xIn0) (symToGrid1 xIn1) (codeOf t) = (vecRot (512 * c) t : ZMod 3))
    (hc : checkChunk13 c xIn0 xIn1 xOut0 xOut1 ts0 ts1 = true) :
    Valid2B (symToGrid1 xOut0) (symToGrid1 xOut1) ∧
    (∀ t : StateF, valBit (symToGrid1 xOut0) (symToGrid1 xOut1) (codeOf t) = (vecRot (512 * (c + 1)) t : ZMod 3)) ∧
    (∀ m < 512, digit2 sPackedExp (512 * c + m) = (vecRot (512 * c + m) (∅, ∅) : ZMod 3).val) ∧
    Valid2B (symToGrid1 ts0) (symToGrid1 ts1) ∧
    (∀ s : StateF, valBit (symToGrid1 ts0) (symToGrid1 ts1) (codeOf s) =
      ∑ i ∈ Finset.range 512, ((digit2 qRevPacked (512 * c + i) : ℕ) : ZMod 3) * (vecCanon (512 * c + i) (rotState 0 s) : ZMod 3)) := by
  unfold checkChunk13 at hc; dsimp only at hc
  set j0 := 512 * c
  have hj0 : j0 % 8 = 0 := by omega
  let st0 : State8B := State8B.mk (symToGrid1 xIn0) (symToGrid1 xIn1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  have hinv0 : Inv8B j0 st0 0 :=
    ⟨hj0, rfl, hIn_v, fun t => hIn_val t, fun m => by change digit2 0 m = _; simp [digit2],
      valid2B_zero, valid2B_zero, valid2B_zero, valid2B_zero,
      valid2B_zero, valid2B_zero, valid2B_zero, valid2B_zero,
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty]⟩
  have hinv := runBlocksB_sound j0 hq_lt 6 0 st0 hinv0
  simp only [Nat.add_zero, show 8 * 2 ^ 6 = 512 by norm_num] at hinv
  split_ifs at hc with hs_eq hx_eq
  · simp only [beq_iff_eq, Bool.and_eq_true] at hs_eq hx_eq hc
    rcases hx_eq with ⟨hx0e, hx1e⟩
    rcases hc with ⟨ht0e, ht1e⟩
    rcases hinv with ⟨_, _, hxv, hxval, hsinv, ha0v, ha1v, ha2v, ha3v, ha4v, ha5v, ha6v, ha7v,
      ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hx0e, ← hx1e]; exact hxv
    · intro t; rw [← hx0e, ← hx1e, hxval t]; congr 2
    · intro m hm
      have hm_d := hsinv m; rw [if_pos hm, hs_eq] at hm_d
      have hmask : digit2 ((sPackedExp >>> (2 * j0)) &&& ((1 <<< (2 * 512)) - 1)) m = digit2 sPackedExp (j0 + m) := by
        unfold digit2
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
            Nat.testBit_mod_two_pow]
        by_cases hb : b < 2
        · have hlt : 2 * m + b < 2 * 512 := by omega
          have h3 : (3 : ℕ).testBit b = true := by interval_cases b <;> decide
          simp only [h3, Nat.testBit_div_two_pow, Bool.true_and, show b + 2 * m < 1024 by omega, decide_true, show b + 2 * m + 2 * j0 = b + 2 * (j0 + m) by omega]
        · have h3 : (3 : ℕ).testBit b = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 3 < 2 ^ 2)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [h3]
      rw [← hmask, hm_d]
    · rw [← ht0e, ← ht1e]
      exact add8M3_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        ha0v (rotRN_valid 1 _ _ ha1v) (rotRN_valid 2 _ _ ha2v) (rotRN_valid 3 _ _ ha3v)
        (rotRN_valid 4 _ _ ha4v) (rotRN_valid 5 _ _ ha5v) (rotRN_valid 6 _ _ ha6v) (rotRN_valid 7 _ _ ha7v)
    · intro s
      rw [← ht0e, ← ht1e, add8M3_valBit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        ha0v (rotRN_valid 1 _ _ ha1v) (rotRN_valid 2 _ _ ha2v) (rotRN_valid 3 _ _ ha3v)
        (rotRN_valid 4 _ _ ha4v) (rotRN_valid 5 _ _ ha5v) (rotRN_valid 6 _ _ ha6v) (rotRN_valid 7 _ _ ha7v)]
      have hrot_k : ∀ (k : Fin 8) (a0 a1 : ℕ),
          (∀ t : StateF, valBit a0 a1 (codeOf t) = ∑ m ∈ Finset.range 64, ((digit2 qRevPacked (j0 + 8 * m + k.val) : ℕ) : ZMod 3) * (vecRot (j0 + 8 * m + k.val) t : ZMod 3)) →
          valBit (rotRN k.val a0) (rotRN k.val a1) (codeOf s) =
          ∑ m ∈ Finset.range 64, ((digit2 qRevPacked (j0 + 8 * m + k.val) : ℕ) : ZMod 3) * (vecCanon (j0 + 8 * m + k.val) (rotState 0 s) : ZMod 3) := by
        intro k a0 a1 ha
        rw [rotRN_valBit k a0 a1 s, ha]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1; congr 1
        have hmod : (⟨(j0 + 8 * m + k.val) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = k := Fin.ext (by dsimp only; omega)
        have hvr := vecRot_eq_vecCanon (j0 + 8 * m + k.val) (rotState 0 s)
        simpa [hmod] using hvr
      have hr0 := hrot_k 0 _ _ ha0
      have hr1 := hrot_k 1 _ _ ha1; have hr2 := hrot_k 2 _ _ ha2; have hr3 := hrot_k 3 _ _ ha3
      have hr4 := hrot_k 4 _ _ ha4; have hr5 := hrot_k 5 _ _ ha5; have hr6 := hrot_k 6 _ _ ha6
      have hr7 := hrot_k 7 _ _ ha7
      change valBit (rotRN (0 : Fin 8).val _) (rotRN (0 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (1 : Fin 8).val _) (rotRN (1 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (2 : Fin 8).val _) (rotRN (2 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (3 : Fin 8).val _) (rotRN (3 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (4 : Fin 8).val _) (rotRN (4 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (5 : Fin 8).val _) (rotRN (5 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (6 : Fin 8).val _) (rotRN (6 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (7 : Fin 8).val _) (rotRN (7 : Fin 8).val _) (codeOf s) = _
      rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
      symm
      rw [show (512 : ℕ) = 8 * 64 by norm_num,
          sum_range_eight_mul 64 (fun i => ((digit2 qRevPacked (j0 + i) : ℕ) : ZMod 3) * (vecCanon (j0 + i) (rotState 0 s) : ZMod 3))]
      simp only [Nat.add_assoc, show ∀ m : ℕ, m * 8 = 8 * m from fun m => Nat.mul_comm m 8,
        show (0 : Fin 8).val = 0 from rfl, show (1 : Fin 8).val = 1 from rfl,
        show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
        show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
        show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl]

private lemma checkLastChunk13_tail_sound (st416 : State8B) (qt ts0 ts1 : ℕ)
    (hq_lt : ∀ i, digit2 qRevPacked i < 3)
    (hqtail : ∀ k : ℕ, (qt >>> (2 * k)) &&& 3 = digit2 qRevPacked (6144 + 416 + k))
    (hinv : Inv8B 6144 st416 416)
    (hc : (let x0 := st416.x0; let x1 := st416.x1; let s := st416.s
      let j := 416
      let (a00, a01) := accUpd qt st416.a00 st416.a01 x0 x1
      let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * j))
      let (x0, x1) := step0 x0 x1
      let (a10, a11) := accUpd (qt >>> 2) st416.a10 st416.a11 x0 x1
      let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 1)))
      let (x0, x1) := step1 x0 x1
      let (a20, a21) := accUpd (qt >>> 4) st416.a20 st416.a21 x0 x1
      let s := s ||| (((x0 &&& 1) ||| ((x1 &&& 1) <<< 1)) <<< (2 * (j + 2)))
      let (x0, x1) := step2 x0 x1
      let (a30, a31) := accUpd (qt >>> 6) st416.a30 st416.a31 x0 x1
      let sExp := sPackedExp >>> 12288
      if s == sExp then
        let (sum0, sum1) := add8M3 a00 a01 (rotRN 1 a10) (rotRN 1 a11)
          (rotRN 2 a20) (rotRN 2 a21) (rotRN 3 a30) (rotRN 3 a31)
          (rotRN 4 st416.a40) (rotRN 4 st416.a41) (rotRN 5 st416.a50) (rotRN 5 st416.a51)
          (rotRN 6 st416.a60) (rotRN 6 st416.a61) (rotRN 7 st416.a70) (rotRN 7 st416.a71)
        (sum0 == symToGrid1 ts0) && (sum1 == symToGrid1 ts1)
      else false) = true) :
    (∀ m < 419, digit2 sPackedExp (6144 + m) = (vecRot (6144 + m) (∅, ∅) : ZMod 3).val) ∧
    Valid2B (symToGrid1 ts0) (symToGrid1 ts1) ∧
    (∀ s : StateF, valBit (symToGrid1 ts0) (symToGrid1 ts1) (codeOf s) =
      ∑ i ∈ Finset.range 420, ((digit2 qRevPacked (6144 + i) : ℕ) : ZMod 3) * (vecCanon (6144 + i) (rotState 0 s) : ZMod 3)) := by
  dsimp only at hc
  rcases hinv with ⟨_, _, hx0_v, hx0_val, hs_inv,
    ha0v, ha1v, ha2v, ha3v, ha4v, ha5v, ha6v, ha7v,
    ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  have hqtail0 : qt &&& 3 = digit2 qRevPacked (6144 + 416 + 0) := by simpa using hqtail 0
  rcases hA0 : accUpd qt st416.a00 st416.a01 st416.x0 st416.x1 with ⟨a00, a01⟩
  have ha0' := accUpd_valid_and_valBit qt st416.a00 st416.a01 st416.x0 st416.x1 (by rw [hqtail0]; exact hq_lt _) ha0v hx0_v
  rw [hA0] at ha0'
  set s0 := st416.s ||| (((st416.x0 &&& 1) ||| ((st416.x1 &&& 1) <<< 1)) <<< (2 * 416))
  have hs0 : ∀ m : ℕ, digit2 s0 m = if m < 417 then (vecRot (6144 + m) (∅, ∅) : ZMod 3).val else 0 := by
    intro m
    have hpk : ((st416.x0 &&& 1) ||| ((st416.x1 &&& 1) <<< 1)) = (vecRot (6144 + 416) (∅, ∅) : ZMod 3).val := by
      rw [valBit_pack_eq_val hx0_v, ← codeOf_empty, hx0_val (∅, ∅)]
    change digit2 (st416.s ||| (((st416.x0 &&& 1) ||| ((st416.x1 &&& 1) <<< 1)) <<< (2 * 416))) m = _
    rw [hpk, digit2_or_shift_eq st416.s _ 416 m (ZMod.val_lt _) (fun i hi => by rw [hs_inv, if_neg (by omega)])]
    by_cases hm : m = 416
    · subst hm; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg hm, hs_inv]; by_cases hlt : m < 416
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  rcases hX1 : step0 st416.x0 st416.x1 with ⟨x10, x11⟩
  have hx1 := stepK_sound 0 st416.x0 st416.x1 hx0_v
  change Valid2B (step0 st416.x0 st416.x1).1 (step0 st416.x0 st416.x1).2 ∧
    (∀ t : StateF, valBit (step0 st416.x0 st416.x1).1 (step0 st416.x0 st416.x1).2 (codeOf t) =
      ∑ s : StateF, valBit st416.x0 st416.x1 (codeOf s) * (M_rot 0 s t : ZMod 3)) at hx1
  rw [hX1] at hx1
  have hx1_val : ∀ t : StateF, valBit x10 x11 (codeOf t) = (vecRot (6144 + 417) t : ZMod 3) := fun t => by
    rw [hx1.2 t, show 6144 + 417 = (6144 + 416) + 1 by omega, vecRot_succ_mod3,
        show (⟨(6144 + 416) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 0 from Fin.ext (by dsimp only; omega)]
    refine Finset.sum_congr rfl fun s _ => by rw [hx0_val s]
  rcases hA1 : accUpd (qt >>> 2) st416.a10 st416.a11 x10 x11 with ⟨a10, a11⟩
  have ha1' := accUpd_valid_and_valBit (qt >>> 2) st416.a10 st416.a11 x10 x11 (by rw [hqtail 1]; exact hq_lt _) ha1v hx1.1
  rw [hA1] at ha1'
  set s1 := s0 ||| (((x10 &&& 1) ||| ((x11 &&& 1) <<< 1)) <<< (2 * 417))
  have hs1 : ∀ m : ℕ, digit2 s1 m = if m < 418 then (vecRot (6144 + m) (∅, ∅) : ZMod 3).val else 0 := by
    intro m
    have hpk : ((x10 &&& 1) ||| ((x11 &&& 1) <<< 1)) = (vecRot (6144 + 417) (∅, ∅) : ZMod 3).val := by
      rw [valBit_pack_eq_val hx1.1, ← codeOf_empty, hx1_val (∅, ∅)]
    change digit2 (s0 ||| (((x10 &&& 1) ||| ((x11 &&& 1) <<< 1)) <<< (2 * 417))) m = _
    rw [hpk, digit2_or_shift_eq s0 _ 417 m (ZMod.val_lt _) (fun i hi => by rw [hs0]; rw [if_neg (by omega)])]
    by_cases hm : m = 417
    · subst hm; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg hm, hs0]; by_cases hlt : m < 417
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  rcases hX2 : step1 x10 x11 with ⟨x20, x21⟩
  have hx2 := stepK_sound 1 x10 x11 hx1.1
  change Valid2B (step1 x10 x11).1 (step1 x10 x11).2 ∧
    (∀ t : StateF, valBit (step1 x10 x11).1 (step1 x10 x11).2 (codeOf t) =
      ∑ s : StateF, valBit x10 x11 (codeOf s) * (M_rot 1 s t : ZMod 3)) at hx2
  rw [hX2] at hx2
  have hx2_val : ∀ t : StateF, valBit x20 x21 (codeOf t) = (vecRot (6144 + 418) t : ZMod 3) := fun t => by
    rw [hx2.2 t, show 6144 + 418 = (6144 + 417) + 1 by omega, vecRot_succ_mod3,
        show (⟨(6144 + 417) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 1 from Fin.ext (by dsimp only; omega)]
    refine Finset.sum_congr rfl fun s _ => by rw [hx1_val s]
  rcases hA2 : accUpd (qt >>> 4) st416.a20 st416.a21 x20 x21 with ⟨a20, a21⟩
  have ha2' := accUpd_valid_and_valBit (qt >>> 4) st416.a20 st416.a21 x20 x21 (by rw [hqtail 2]; exact hq_lt _) ha2v hx2.1
  rw [hA2] at ha2'
  set s2 := s1 ||| (((x20 &&& 1) ||| ((x21 &&& 1) <<< 1)) <<< (2 * 418))
  have hs2 : ∀ m : ℕ, digit2 s2 m = if m < 419 then (vecRot (6144 + m) (∅, ∅) : ZMod 3).val else 0 := by
    intro m
    have hpk : ((x20 &&& 1) ||| ((x21 &&& 1) <<< 1)) = (vecRot (6144 + 418) (∅, ∅) : ZMod 3).val := by
      rw [valBit_pack_eq_val hx2.1, ← codeOf_empty, hx2_val (∅, ∅)]
    change digit2 (s1 ||| (((x20 &&& 1) ||| ((x21 &&& 1) <<< 1)) <<< (2 * 418))) m = _
    rw [hpk, digit2_or_shift_eq s1 _ 418 m (ZMod.val_lt _) (fun i hi => by rw [hs1]; rw [if_neg (by omega)])]
    by_cases hm : m = 418
    · subst hm; rw [if_pos rfl, if_pos (by omega)]
    · rw [if_neg hm, hs1]; by_cases hlt : m < 418
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  rcases hX3 : step2 x20 x21 with ⟨x30, x31⟩
  have hx3 := stepK_sound 2 x20 x21 hx2.1
  change Valid2B (step2 x20 x21).1 (step2 x20 x21).2 ∧
    (∀ t : StateF, valBit (step2 x20 x21).1 (step2 x20 x21).2 (codeOf t) =
      ∑ s : StateF, valBit x20 x21 (codeOf s) * (M_rot 2 s t : ZMod 3)) at hx3
  rw [hX3] at hx3
  have hx3_val : ∀ t : StateF, valBit x30 x31 (codeOf t) = (vecRot (6144 + 419) t : ZMod 3) := fun t => by
    rw [hx3.2 t, show 6144 + 419 = (6144 + 418) + 1 by omega, vecRot_succ_mod3,
        show (⟨(6144 + 418) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = 2 from Fin.ext (by dsimp only; omega)]
    refine Finset.sum_congr rfl fun s _ => by rw [hx2_val s]
  rcases hA3 : accUpd (qt >>> 6) st416.a30 st416.a31 x30 x31 with ⟨a30, a31⟩
  have ha3' := accUpd_valid_and_valBit (qt >>> 6) st416.a30 st416.a31 x30 x31 (by rw [hqtail 3]; exact hq_lt _) ha3v hx3.1
  rw [hA3] at ha3'
  rw [hA0, hX1, hA1, hX2, hA2, hX3, hA3] at hc
  dsimp only at hc
  split_ifs at hc with hs_eq
  · simp only [beq_iff_eq, Bool.and_eq_true] at hs_eq hc
    rcases hc with ⟨ht0e, ht1e⟩
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      have hm_d := hs2 m
      rw [if_pos hm] at hm_d
      rw [show s2 = sPackedExp >>> 12288 from hs_eq] at hm_d
      rw [show digit2 (sPackedExp >>> 12288) m = digit2 sPackedExp (6144 + m) from by
        rw [show (12288 : ℕ) = 2 * 6144 from rfl]; exact digit2_shr _ 6144 m] at hm_d
      exact hm_d
    · rw [← ht0e, ← ht1e]
      exact add8M3_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        ha0'.1 (rotRN_valid 1 _ _ ha1'.1) (rotRN_valid 2 _ _ ha2'.1) (rotRN_valid 3 _ _ ha3'.1)
        (rotRN_valid 4 _ _ ha4v) (rotRN_valid 5 _ _ ha5v) (rotRN_valid 6 _ _ ha6v) (rotRN_valid 7 _ _ ha7v)
    · intro s
      rw [← ht0e, ← ht1e, add8M3_valBit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        ha0'.1 (rotRN_valid 1 _ _ ha1'.1) (rotRN_valid 2 _ _ ha2'.1) (rotRN_valid 3 _ _ ha3'.1)
        (rotRN_valid 4 _ _ ha4v) (rotRN_valid 5 _ _ ha5v) (rotRN_valid 6 _ _ ha6v) (rotRN_valid 7 _ _ ha7v)]
      have hcanon : ∀ (k : Fin 8) (n : ℕ), n % 8 = k.val →
          (vecRot n (rotState k (rotState 0 s)) : ZMod 3) = (vecCanon n (rotState 0 s) : ZMod 3) := by
        intro k n hn
        have hmod : (⟨n % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = k := Fin.ext hn
        have hvr := vecRot_eq_vecCanon n (rotState 0 s)
        simpa [hmod] using congrArg (fun x : ℕ => (x : ZMod 3)) hvr
      change valBit (rotRN (0 : Fin 8).val a00) (rotRN (0 : Fin 8).val a01) (codeOf s) +
        valBit (rotRN (1 : Fin 8).val _) (rotRN (1 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (2 : Fin 8).val _) (rotRN (2 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (3 : Fin 8).val _) (rotRN (3 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (4 : Fin 8).val _) (rotRN (4 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (5 : Fin 8).val _) (rotRN (5 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (6 : Fin 8).val _) (rotRN (6 : Fin 8).val _) (codeOf s) +
        valBit (rotRN (7 : Fin 8).val _) (rotRN (7 : Fin 8).val _) (codeOf s) = _
      rw [rotRN_valBit 0, rotRN_valBit 1, rotRN_valBit 2, rotRN_valBit 3,
          rotRN_valBit 4, rotRN_valBit 5, rotRN_valBit 6, rotRN_valBit 7,
          ha0'.2, ha1'.2, ha2'.2, ha3'.2, ha4, ha5, ha6, ha7,
          ha0, ha1, ha2, ha3, hx0_val, hx1_val, hx2_val, hx3_val,
          hqtail0, hqtail 1, hqtail 2, hqtail 3]
      have hc0 : ∀ m : ℕ, (vecRot (6144 + 8 * m + 0) (rotState 0 (rotState 0 s)) : ZMod 3) =
          (vecCanon (6144 + 8 * m + 0) (rotState 0 s) : ZMod 3) := fun m => hcanon 0 _ (by omega)
      have hc1 : ∀ m : ℕ, (vecRot (6144 + 8 * m + 1) (rotState 1 (rotState 0 s)) : ZMod 3) =
          (vecCanon (6144 + 8 * m + 1) (rotState 0 s) : ZMod 3) := fun m => hcanon 1 _ (by omega)
      have hc2 : ∀ m : ℕ, (vecRot (6144 + 8 * m + 2) (rotState 2 (rotState 0 s)) : ZMod 3) =
          (vecCanon (6144 + 8 * m + 2) (rotState 0 s) : ZMod 3) := fun m => hcanon 2 _ (by omega)
      have hc3 : ∀ m : ℕ, (vecRot (6144 + 8 * m + 3) (rotState 3 (rotState 0 s)) : ZMod 3) =
          (vecCanon (6144 + 8 * m + 3) (rotState 0 s) : ZMod 3) := fun m => hcanon 3 _ (by omega)
      have hc4 : ∀ m : ℕ, (vecRot (6144 + 8 * m + 4) (rotState 4 (rotState 0 s)) : ZMod 3) =
          (vecCanon (6144 + 8 * m + 4) (rotState 0 s) : ZMod 3) := fun m => hcanon 4 _ (by omega)
      have hc5 : ∀ m : ℕ, (vecRot (6144 + 8 * m + 5) (rotState 5 (rotState 0 s)) : ZMod 3) =
          (vecCanon (6144 + 8 * m + 5) (rotState 0 s) : ZMod 3) := fun m => hcanon 5 _ (by omega)
      have hc6 : ∀ m : ℕ, (vecRot (6144 + 8 * m + 6) (rotState 6 (rotState 0 s)) : ZMod 3) =
          (vecCanon (6144 + 8 * m + 6) (rotState 0 s) : ZMod 3) := fun m => hcanon 6 _ (by omega)
      have hc7 : ∀ m : ℕ, (vecRot (6144 + 8 * m + 7) (rotState 7 (rotState 0 s)) : ZMod 3) =
          (vecCanon (6144 + 8 * m + 7) (rotState 0 s) : ZMod 3) := fun m => hcanon 7 _ (by omega)
      simp_rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
      rw [hcanon 0 (6144 + 416) (by omega), hcanon 1 (6144 + 417) (by omega),
          hcanon 2 (6144 + 418) (by omega), hcanon 3 (6144 + 419) (by omega)]
      simp only [show (416 : ℕ) / 8 = 52 by norm_num]
      symm
      rw [show (420 : ℕ) = 8 * 52 + 4 by norm_num,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          sum_range_eight_mul 52]
      simp only [Nat.add_assoc, show ∀ m : ℕ, m * 8 = 8 * m from fun m => Nat.mul_comm m 8,
        show (0 : Fin 8).val = 0 from rfl, show (1 : Fin 8).val = 1 from rfl,
        show (2 : Fin 8).val = 2 from rfl, show (3 : Fin 8).val = 3 from rfl,
        show (4 : Fin 8).val = 4 from rfl, show (5 : Fin 8).val = 5 from rfl,
        show (6 : Fin 8).val = 6 from rfl, show (7 : Fin 8).val = 7 from rfl]
      ring

lemma checkLastChunk13_sound (xIn0 xIn1 ts0 ts1 : ℕ)
    (hq_lt : ∀ i, digit2 qRevPacked i < 3)
    (hIn_v : Valid2B (symToGrid1 xIn0) (symToGrid1 xIn1))
    (hIn_val : ∀ t : StateF, valBit (symToGrid1 xIn0) (symToGrid1 xIn1) (codeOf t) = (vecRot 6144 t : ZMod 3))
    (hc : checkLastChunk13 xIn0 xIn1 ts0 ts1 = true) :
    (∀ m < 419, digit2 sPackedExp (6144 + m) = (vecRot (6144 + m) (∅, ∅) : ZMod 3).val) ∧
    Valid2B (symToGrid1 ts0) (symToGrid1 ts1) ∧
    (∀ s : StateF, valBit (symToGrid1 ts0) (symToGrid1 ts1) (codeOf s) =
      ∑ i ∈ Finset.range 420, ((digit2 qRevPacked (6144 + i) : ℕ) : ZMod 3) * (vecCanon (6144 + i) (rotState 0 s) : ZMod 3)) := by
  let st0 : State8B := State8B.mk (symToGrid1 xIn0) (symToGrid1 xIn1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  have hinv0 : Inv8B 6144 st0 0 :=
    ⟨by omega, rfl, hIn_v, hIn_val, fun m => by change digit2 0 m = _; simp [digit2],
      valid2B_zero, valid2B_zero, valid2B_zero, valid2B_zero,
      valid2B_zero, valid2B_zero, valid2B_zero, valid2B_zero,
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty],
      fun _ => by change valBit 0 0 _ = ∑ _ ∈ Finset.range 0, _; rw [valBit_zero, Finset.range_zero, Finset.sum_empty]⟩
  have h1 := runBlocksB_sound 6144 hq_lt 5 0 st0 hinv0
  simp only [Nat.add_zero, show 8 * 2 ^ 5 = 256 by norm_num] at h1
  have h2 := runBlocksB_sound 6144 hq_lt 4 256 _ h1
  simp only [show 256 + 8 * 2 ^ 4 = 384 by norm_num] at h2
  have h3 := runBlocksB_sound 6144 hq_lt 2 384 _ h2
  simp only [show 384 + 8 * 2 ^ 2 = 416 by norm_num] at h3
  have hq2 : (qRevPacked >>> 12288) >>> 512 = qRevPacked >>> (2 * (6144 + 256)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add]
  have hq3 : (qRevPacked >>> 12288) >>> 768 = qRevPacked >>> (2 * (6144 + 384)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add]
  rw [← hq2, ← hq3] at h3
  have hqtail : ∀ k : ℕ, (((qRevPacked >>> 12288) >>> 832) >>> (2 * k)) &&& 3 =
      digit2 qRevPacked (6144 + 416 + k) := fun k => by
    change digit2 (((qRevPacked >>> 12288) >>> 832) >>> (2 * k)) 0 = _
    rw [show (832 : ℕ) = 2 * 416 from rfl, show (12288 : ℕ) = 2 * 6144 from rfl,
        digit2_shr, digit2_shr, digit2_shr]; congr 1; omega
  exact checkLastChunk13_tail_sound _ ((qRevPacked >>> 12288) >>> 832) ts0 ts1 hq_lt hqtail h3 hc

end OMA.A259781.OptBSound




namespace OMA.A259781.Chunks
set_option maxRecDepth 4096 in
def d0 : PLift (checkChunk13 0 cx0l cx0h cx1l cx1h ct0l ct0h = true) := let _ := OMA.A259781.PolyCert.ok_bdqrev; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d1 : PLift (checkChunk13 1 cx1l cx1h cx2l cx2h ct1l ct1h = true) := let _ := d0; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d2 : PLift (checkChunk13 2 cx2l cx2h cx3l cx3h ct2l ct2h = true) := let _ := d1; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d3 : PLift (checkChunk13 3 cx3l cx3h cx4l cx4h ct3l ct3h = true) := let _ := d2; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d4 : PLift (checkChunk13 4 cx4l cx4h cx5l cx5h ct4l ct4h = true) := let _ := d3; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d5 : PLift (checkChunk13 5 cx5l cx5h cx6l cx6h ct5l ct5h = true) := let _ := d4; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d6 : PLift (checkChunk13 6 cx6l cx6h cx7l cx7h ct6l ct6h = true) := let _ := d5; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d7 : PLift (checkChunk13 7 cx7l cx7h cx8l cx8h ct7l ct7h = true) := let _ := d6; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d8 : PLift (checkChunk13 8 cx8l cx8h cx9l cx9h ct8l ct8h = true) := let _ := d7; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d9 : PLift (checkChunk13 9 cx9l cx9h cx10l cx10h ct9l ct9h = true) := let _ := d8; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d10 : PLift (checkChunk13 10 cx10l cx10h cx11l cx11h ct10l ct10h = true) := let _ := d9; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d11 : PLift (checkChunk13 11 cx11l cx11h cx12l cx12h ct11l ct11h = true) := let _ := d10; ⟨rfl⟩
set_option maxRecDepth 4096 in
def d12 : PLift (checkLastChunk13 cx12l cx12h ct12l ct12h = true) := let _ := d11; ⟨rfl⟩

def sumTSOk : Bool :=
  let (a0, a1) := (ct0l, ct0h)
  let (a0, a1) := addM3 a0 a1 ct1l ct1h
  let (a0, a1) := addM3 a0 a1 ct2l ct2h
  let (a0, a1) := addM3 a0 a1 ct3l ct3h
  let (a0, a1) := addM3 a0 a1 ct4l ct4h
  let (a0, a1) := addM3 a0 a1 ct5l ct5h
  let (a0, a1) := addM3 a0 a1 ct6l ct6h
  let (a0, a1) := addM3 a0 a1 ct7l ct7h
  let (a0, a1) := addM3 a0 a1 ct8l ct8h
  let (a0, a1) := addM3 a0 a1 ct9l ct9h
  let (a0, a1) := addM3 a0 a1 ct10l ct10h
  let (a0, a1) := addM3 a0 a1 ct11l ct11h
  let (a0, a1) := addM3 a0 a1 ct12l ct12h
  (a0 == 0) && (a1 == 0)
def dSumTS : PLift (sumTSOk = true) := let _ := d12; ⟨rfl⟩
end OMA.A259781.Chunks


/-! ### Final Assembly: Combining all 4 pillars into `OMA.solution` -/

section FinalGlue

open OMA.A259781
open OMA.A259781.Chunks
open OMA.A259781.PolyCert
open OMA.A259781.OptBSound
open scoped BigOperators

private lemma addM3_sym_step {a0 a1 b0 b1 : ℕ} {fa fb : StateF → ZMod 3}
    (haV : Valid2B (symToGrid1 a0) (symToGrid1 a1))
    (haF : ∀ s, valBit (symToGrid1 a0) (symToGrid1 a1) (codeOf s) = fa s)
    (hbV : Valid2B (symToGrid1 b0) (symToGrid1 b1))
    (hbF : ∀ s, valBit (symToGrid1 b0) (symToGrid1 b1) (codeOf s) = fb s) :
    Valid2B (symToGrid1 (addM3 a0 a1 b0 b1).1) (symToGrid1 (addM3 a0 a1 b0 b1).2) ∧
    ∀ s, valBit (symToGrid1 (addM3 a0 a1 b0 b1).1) (symToGrid1 (addM3 a0 a1 b0 b1).2) (codeOf s) =
         fa s + fb s := by
  have h := symToGrid1_addM3_eq a0 a1 b0 b1
  rw [h.1, h.2]
  exact ⟨addM3_valid _ _ _ _ haV hbV, fun s => by rw [addM3_valBit _ _ _ _ _ haV hbV, haF s, hbF s]⟩

private lemma sum_range_6564_split (f : ℕ → ZMod 3) :
    ∑ i ∈ Finset.range 6564, f i =
    (∑ i ∈ Finset.range 512, f (512 * 0 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 1 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 2 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 3 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 4 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 5 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 6 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 7 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 8 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 9 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 10 + i)) +
    (∑ i ∈ Finset.range 512, f (512 * 11 + i)) +
    (∑ i ∈ Finset.range 420, f (6144 + i)) := by
  have hstep : ∀ a b, ∑ i ∈ Finset.range (a + b), f i =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range b, f (a + i) :=
    fun a b => Finset.sum_range_add f a b
  rw [show (6564 : ℕ) = 6144 + 420 by norm_num, hstep,
      show (6144 : ℕ) = 5632 + 512 by norm_num, hstep,
      show (5632 : ℕ) = 5120 + 512 by norm_num, hstep,
      show (5120 : ℕ) = 4608 + 512 by norm_num, hstep,
      show (4608 : ℕ) = 4096 + 512 by norm_num, hstep,
      show (4096 : ℕ) = 3584 + 512 by norm_num, hstep,
      show (3584 : ℕ) = 3072 + 512 by norm_num, hstep,
      show (3072 : ℕ) = 2560 + 512 by norm_num, hstep,
      show (2560 : ℕ) = 2048 + 512 by norm_num, hstep,
      show (2048 : ℕ) = 1536 + 512 by norm_num, hstep,
      show (1536 : ℕ) = 1024 + 512 by norm_num, hstep,
      show (1024 : ℕ) = 512 + 512 by norm_num, hstep,
      show (512 * 0 : ℕ) = 0 by norm_num, show (512 * 1 : ℕ) = 512 by norm_num,
      show (512 * 2 : ℕ) = 1024 by norm_num, show (512 * 3 : ℕ) = 1536 by norm_num,
      show (512 * 4 : ℕ) = 2048 by norm_num, show (512 * 5 : ℕ) = 2560 by norm_num,
      show (512 * 6 : ℕ) = 3072 by norm_num, show (512 * 7 : ℕ) = 3584 by norm_num,
      show (512 * 8 : ℕ) = 4096 by norm_num, show (512 * 9 : ℕ) = 4608 by norm_num,
      show (512 * 10 : ℕ) = 5120 by norm_num, show (512 * 11 : ℕ) = 5632 by norm_num]
  simp only [Nat.zero_add]

private lemma chunks_s_and_sum_sound :
    (∀ m < 6563, digit2 sPackedExp m = (OMA.S_oeis_a259781.sequence m : ZMod 3).val) ∧
    (∀ t : StateF, ∑ k ∈ Finset.range 6564,
      ((polyOf2 6564 qP).coeff (6563 - k)) * (vecCanon k t : ZMod 3) = 0) := by
  -- Bounds on qP and qRevPacked digits
  have hrev := checkRev2Tree_sound 13 6563 qP qRevPacked (by norm_num) ok_rev.down
  have hq_lt3 : ∀ i ≤ 6563, digit2 qP i < 3 := fun i hi =>
    checkLt3Tree_sound 13 qP ok_lt3_q.down i (by norm_num; omega)
  have hq_lt : ∀ i, digit2 qRevPacked i < 3 := fun i => by
    by_cases hi : i ≤ 6563
    · have := hrev (6563 - i) (by omega)
      rw [show 6563 - (6563 - i) = i by omega] at this
      rw [← this]; exact hq_lt3 _ (by omega)
    · have hbd : qRevPacked / 2 ^ (2 * 6564) = 0 := by
        simpa [Nat.shiftRight_eq_div_pow] using ok_bdqrev.down
      have hlt : qRevPacked < 2 ^ (2 * 6564) := (Nat.div_eq_zero_iff_lt (by positivity)).mp hbd
      have hz := digit2_eq_zero_of_lt_pow 6564 qRevPacked i hlt (by omega)
      omega
  have hx0_v : Valid2B (symToGrid1 cx0l) (symToGrid1 cx0h) := by
    change Valid2B (symToGrid1 1) (symToGrid1 0)
    rw [symToGrid1_one, symToGrid1_zero]; exact valid2B_one_zero
  have hx0_val : ∀ t : StateF, valBit (symToGrid1 cx0l) (symToGrid1 cx0h) (codeOf t) = (vecRot 0 t : ZMod 3) := by
    intro t
    change valBit (symToGrid1 1) (symToGrid1 0) (codeOf t) = _
    rw [symToGrid1_one, symToGrid1_zero, valBit_one_zero, vecRot]
    by_cases h : t = (∅, ∅)
    · subst h; simp [codeOf, maskCode]
    · have hne : codeOf t ≠ 0 := by
        intro hc
        rcases t with ⟨u, v⟩; unfold codeOf at hc; dsimp only at hc
        have hu0 : maskCode u = 0 := by omega
        have hv0 : maskCode v = 0 := by omega
        exact h (Prod.ext (maskCode_injective (by simpa [maskCode] using hu0))
                          (maskCode_injective (by simpa [maskCode] using hv0)))
      simp [h, hne]
  have c0 := checkChunk13_sound 0 cx0l cx0h cx1l cx1h ct0l ct0h hq_lt hx0_v hx0_val d0.down
  have c1 := checkChunk13_sound 1 cx1l cx1h cx2l cx2h ct1l ct1h hq_lt c0.1 c0.2.1 d1.down
  have c2 := checkChunk13_sound 2 cx2l cx2h cx3l cx3h ct2l ct2h hq_lt c1.1 c1.2.1 d2.down
  have c3 := checkChunk13_sound 3 cx3l cx3h cx4l cx4h ct3l ct3h hq_lt c2.1 c2.2.1 d3.down
  have c4 := checkChunk13_sound 4 cx4l cx4h cx5l cx5h ct4l ct4h hq_lt c3.1 c3.2.1 d4.down
  have c5 := checkChunk13_sound 5 cx5l cx5h cx6l cx6h ct5l ct5h hq_lt c4.1 c4.2.1 d5.down
  have c6 := checkChunk13_sound 6 cx6l cx6h cx7l cx7h ct6l ct6h hq_lt c5.1 c5.2.1 d6.down
  have c7 := checkChunk13_sound 7 cx7l cx7h cx8l cx8h ct7l ct7h hq_lt c6.1 c6.2.1 d7.down
  have c8 := checkChunk13_sound 8 cx8l cx8h cx9l cx9h ct8l ct8h hq_lt c7.1 c7.2.1 d8.down
  have c9 := checkChunk13_sound 9 cx9l cx9h cx10l cx10h ct9l ct9h hq_lt c8.1 c8.2.1 d9.down
  have c10 := checkChunk13_sound 10 cx10l cx10h cx11l cx11h ct10l ct10h hq_lt c9.1 c9.2.1 d10.down
  have c11 := checkChunk13_sound 11 cx11l cx11h cx12l cx12h ct11l ct11h hq_lt c10.1 c10.2.1 d11.down
  have c12 := checkLastChunk13_sound cx12l cx12h ct12l ct12h hq_lt c11.1 c11.2.1 d12.down
  constructor
  · intro m hm
    rw [sequence_eq_vecCanon, ← vecRot_empty_eq_vecCanon]
    by_cases h0 : m < 512; · simpa using c0.2.2.1 m h0
    by_cases h1 : m < 1024; · simpa [show 512 + (m - 512) = m by omega] using c1.2.2.1 (m - 512) (by omega)
    by_cases h2 : m < 1536; · simpa [show 1024 + (m - 1024) = m by omega] using c2.2.2.1 (m - 1024) (by omega)
    by_cases h3 : m < 2048; · simpa [show 1536 + (m - 1536) = m by omega] using c3.2.2.1 (m - 1536) (by omega)
    by_cases h4 : m < 2560; · simpa [show 2048 + (m - 2048) = m by omega] using c4.2.2.1 (m - 2048) (by omega)
    by_cases h5 : m < 3072; · simpa [show 2560 + (m - 2560) = m by omega] using c5.2.2.1 (m - 2560) (by omega)
    by_cases h6 : m < 3584; · simpa [show 3072 + (m - 3072) = m by omega] using c6.2.2.1 (m - 3072) (by omega)
    by_cases h7 : m < 4096; · simpa [show 3584 + (m - 3584) = m by omega] using c7.2.2.1 (m - 3584) (by omega)
    by_cases h8 : m < 4608; · simpa [show 4096 + (m - 4096) = m by omega] using c8.2.2.1 (m - 4096) (by omega)
    by_cases h9 : m < 5120; · simpa [show 4608 + (m - 4608) = m by omega] using c9.2.2.1 (m - 4608) (by omega)
    by_cases h10 : m < 5632; · simpa [show 5120 + (m - 5120) = m by omega] using c10.2.2.1 (m - 5120) (by omega)
    by_cases h11 : m < 6144; · simpa [show 5632 + (m - 5632) = m by omega] using c11.2.2.1 (m - 5632) (by omega)
    simpa [show 6144 + (m - 6144) = m by omega] using c12.1 (m - 6144) (by omega)
  · intro t
    have hsum := dSumTS.down
    unfold sumTSOk at hsum; dsimp only at hsum
    simp only [Bool.and_eq_true, beq_iff_eq] at hsum
    rcases hsum with ⟨hs0, hs1⟩
    have p1 := addM3_sym_step c0.2.2.2.1 c0.2.2.2.2 c1.2.2.2.1 c1.2.2.2.2
    have p2 := addM3_sym_step p1.1 p1.2 c2.2.2.2.1 c2.2.2.2.2
    have p3 := addM3_sym_step p2.1 p2.2 c3.2.2.2.1 c3.2.2.2.2
    have p4 := addM3_sym_step p3.1 p3.2 c4.2.2.2.1 c4.2.2.2.2
    have p5 := addM3_sym_step p4.1 p4.2 c5.2.2.2.1 c5.2.2.2.2
    have p6 := addM3_sym_step p5.1 p5.2 c6.2.2.2.1 c6.2.2.2.2
    have p7 := addM3_sym_step p6.1 p6.2 c7.2.2.2.1 c7.2.2.2.2
    have p8 := addM3_sym_step p7.1 p7.2 c8.2.2.2.1 c8.2.2.2.2
    have p9 := addM3_sym_step p8.1 p8.2 c9.2.2.2.1 c9.2.2.2.2
    have p10 := addM3_sym_step p9.1 p9.2 c10.2.2.2.1 c10.2.2.2.2
    have p11 := addM3_sym_step p10.1 p10.2 c11.2.2.2.1 c11.2.2.2.2
    have p12 := addM3_sym_step p11.1 p11.2 c12.2.1 c12.2.2
    let s := (rotStateEquiv 0).symm t
    have hrs : rotState 0 s = t := Equiv.apply_symm_apply (rotStateEquiv 0) t
    have hz := p12.2 s
    rw [hs0, hs1, symToGrid1_zero, valBit_zero, hrs] at hz
    have hsum6564 : ∑ i ∈ Finset.range 6564,
        ((digit2 qRevPacked i : ℕ) : ZMod 3) * (vecCanon i t : ZMod 3) = 0 :=
      (sum_range_6564_split (fun i => ((digit2 qRevPacked i : ℕ) : ZMod 3) * (vecCanon i t : ZMod 3))).trans hz.symm
    rw [← hsum6564]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 6563 := by have := Finset.mem_range.mp hk; omega
    rw [polyOf2_coeff, if_pos (by omega)]
    have hdk := hrev (6563 - k) (by omega)
    rw [show 6563 - (6563 - k) = k by omega] at hdk
    rw [hdk]

private lemma cert_Q_mul_S_eq_P_ps :
    ((polyOf2 6564 qP : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)) *
      PowerSeries.mk (fun n => (OMA.S_oeis_a259781.sequence n : ZMod 3)) =
    ((polyOf2 6548 pP : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)) := by
  rcases chunks_s_and_sum_sound with ⟨hs_eq, hann⟩
  have hbp : pP < 2 ^ (2 * 6548) :=
    (Nat.div_eq_zero_iff_lt (by positivity)).mp (by simpa [Nat.shiftRight_eq_div_pow] using ok_bdp.down)
  have hbq : qP < 2 ^ (2 * 6564) :=
    (Nat.div_eq_zero_iff_lt (by positivity)).mp (by simpa [Nat.shiftRight_eq_div_pow] using ok_bdq.down)
  have hseq_s : ∀ j < 6563,
      (OMA.S_oeis_a259781.sequence j : ZMod 3) = (polyOf2 (2 ^ 13) sP).coeff j := fun j hj => by
    rw [polyOf2_coeff, if_pos (by norm_num; omega), ← ok_s_eq.down, hs_eq j hj, ZMod.natCast_zmod_val]
  have hq_ext : ∀ i < 2 ^ 13,
      (polyOf2 6564 qP).coeff i = (polyOf2 (2 ^ 13) qP).coeff i := fun i hi => by
    rw [polyOf2_coeff, polyOf2_coeff, if_pos hi]
    by_cases hlt : i < 6564
    · rw [if_pos hlt]
    · rw [if_neg hlt, digit2_eq_zero_of_lt_pow 6564 qP i hbq (by omega), Nat.cast_zero]
  have hp_ext : ∀ n, (polyOf2 (2 ^ 13) pP).coeff n = (polyOf2 6548 pP).coeff n := fun n => by
    rw [polyOf2_coeff, polyOf2_coeff]
    by_cases h1 : n < 6548
    · rw [if_pos h1, if_pos (by norm_num; omega)]
    · rw [if_neg h1]
      split_ifs with h2
      · rw [digit2_eq_zero_of_lt_pow 6548 pP n hbp (by omega), Nat.cast_zero]
      · rfl
  ext n
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe]
  by_cases hn : n < 6563
  · rw [← hp_ext n, ← cert_Q_mul_S_eq_P n hn, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, hq_ext ij.1 (by norm_num; omega),
        hseq_s ij.2 (by omega)]
  · have hrhs : (polyOf2 6548 pP).coeff n = 0 := by rw [polyOf2_coeff, if_neg (by omega)]
    rw [hrhs]
    have hshift := annihilate_shift (fun k => (polyOf2 6564 qP).coeff (6563 - k)) 6563 hann
      (n - 6563) (∅, ∅)
    rw [← hshift]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((polyOf2 6564 qP : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)).coeff i *
        (PowerSeries.mk (fun n => (OMA.S_oeis_a259781.sequence n : ZMod 3))).coeff j) n]
    have htrunc : ∑ i ∈ Finset.range (n + 1),
        ((polyOf2 6564 qP : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)).coeff i *
          (PowerSeries.mk (fun n => (OMA.S_oeis_a259781.sequence n : ZMod 3))).coeff (n - i) =
        ∑ i ∈ Finset.range 6564,
        (polyOf2 6564 qP).coeff i * (vecCanon (n - i) (∅, ∅) : ZMod 3) := by
      have hsub := Finset.sum_subset (Finset.range_mono (by omega : 6564 ≤ n + 1))
        (f := fun i => (polyOf2 6564 qP).coeff i * (vecCanon (n - i) (∅, ∅) : ZMod 3))
        fun i hi hnot => by
          have hge : 6564 ≤ i := by rw [Finset.mem_range] at hnot; omega
          rw [polyOf2_coeff, if_neg (by omega), zero_mul]
      calc ∑ i ∈ Finset.range (n + 1),
            ((polyOf2 6564 qP : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)).coeff i *
              (PowerSeries.mk (fun n => (OMA.S_oeis_a259781.sequence n : ZMod 3))).coeff (n - i)
          = ∑ i ∈ Finset.range (n + 1),
              (polyOf2 6564 qP).coeff i * (vecCanon (n - i) (∅, ∅) : ZMod 3) :=
            Finset.sum_congr rfl fun i _ => by
              rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, sequence_eq_vecCanon]
        _ = ∑ i ∈ Finset.range 6564,
              (polyOf2 6564 qP).coeff i * (vecCanon (n - i) (∅, ∅) : ZMod 3) := hsub.symm
    rw [htrunc]
    have hrefl := Finset.sum_range_reflect
      (fun i => (polyOf2 6564 qP).coeff i * (vecCanon (n - i) (∅, ∅) : ZMod 3)) 6564
    rw [← hrefl]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have heq1 : 6564 - 1 - k = 6563 - k := by omega
    have heq2 : n - (6563 - k) = k + (n - 6563) := by omega
    rw [heq1, heq2]

end FinalGlue

theorem OMA.solution : type_of% @OMA.S_oeis_a259781.main := by
  refine ⟨OMA.A259781.hasRecurrence_6563, fun order N hrec => ?_⟩
  exact OMA.A259781.recurrence_order_lower_bound
    OMA.S_oeis_a259781.sequence 6563
    (OMA.A259781.PolyCert.polyOf2 6564 OMA.A259781.PolyCert.qP)
    (OMA.A259781.PolyCert.polyOf2 6548 OMA.A259781.PolyCert.pP)
    (OMA.A259781.PolyCert.polyOf2 6563 OMA.A259781.PolyCert.aP)
    (OMA.A259781.PolyCert.polyOf2 6547 OMA.A259781.PolyCert.bP)
    OMA.A259781.PolyCert.cert_Q_natDegree
    cert_Q_mul_S_eq_P_ps
    OMA.A259781.PolyCert.cert_bezout
    order N hrec

