import OMAStatements.S_mo_420416

namespace OMA.S_mo_420416

/-! ### Helper lemmas for `evalWtChain`, `AltEq`, and `IsWeylAlt` -/

private theorem evalWtChain_nil {n : Nat} (F : Wt n → Int) :
    evalWtChain F [] = 0 := rfl

private theorem evalWtChain_cons {n : Nat} (F : Wt n → Int) (c : Int) (u : Wt n) (xs : WtChain n) :
    evalWtChain F ((c, u) :: xs) = c * F u + evalWtChain F xs := rfl

private theorem evalWtChain_append {n : Nat} (F : Wt n → Int) (c1 c2 : WtChain n) :
    evalWtChain F (c1 ++ c2) = evalWtChain F c1 + evalWtChain F c2 := by
  induction c1 with
  | nil => simp [evalWtChain]
  | cons x xs ih =>
    cases x with
    | mk a u =>
      simp only [List.cons_append, evalWtChain, ih]
      omega

private theorem wtAdd_comm {n : Nat} (u v : Wt n) : wtAdd u v = wtAdd v u := by
  funext i; simp only [wtAdd]; omega

private theorem wtAdd_assoc {n : Nat} (u v w : Wt n) :
    wtAdd (wtAdd u v) w = wtAdd u (wtAdd v w) := by
  funext i; simp only [wtAdd]; omega

private theorem wtAdd_zero_left {n : Nat} (u : Wt n) : wtAdd (wtZero n) u = u := by
  funext i; simp only [wtAdd, wtZero]; omega

private theorem shiftChain_nil {n : Nat} (v : Wt n) : shiftChain v [] = [] := rfl

private theorem shiftChain_cons {n : Nat} (v : Wt n) (c : Int) (u : Wt n) (xs : WtChain n) :
    shiftChain v ((c, u) :: xs) = (c, wtAdd u v) :: shiftChain v xs := rfl

private theorem shiftChain_append {n : Nat} (v : Wt n) (c1 c2 : WtChain n) :
    shiftChain v (c1 ++ c2) = shiftChain v c1 ++ shiftChain v c2 := by
  simp [shiftChain, List.map_append]

private theorem shiftChain_shiftChain {n : Nat} (v w : Wt n) (c : WtChain n) :
    shiftChain v (shiftChain w c) = shiftChain (wtAdd w v) c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a u =>
      simp only [shiftChain_cons, wtAdd_assoc, ih]

private theorem shiftChain_comm {n : Nat} (v w : Wt n) (c : WtChain n) :
    shiftChain v (shiftChain w c) = shiftChain w (shiftChain v c) := by
  rw [shiftChain_shiftChain, shiftChain_shiftChain, wtAdd_comm]

private theorem shiftChain_spinStep {n : Nat} (v : Wt n) (r : Fin n) (c : WtChain n) :
    shiftChain v (spinStep r c) = spinStep r (shiftChain v c) := by
  simp only [spinStep, shiftChain_append, shiftChain_comm]

private theorem evalWtChain_shiftChain {n : Nat} (F : Wt n → Int) (v : Wt n) (c : WtChain n) :
    evalWtChain F (shiftChain v c) = evalWtChain (fun u => F (wtAdd u v)) c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a u =>
      simp only [shiftChain_cons, evalWtChain_cons, ih]

/-- Alternating on the first `m` coordinates (under adjacent transpositions `s_k` with `k + 1 < m`). -/
private def IsAltHead (n m : Nat) (F : Wt n → Int) : Prop :=
  ∀ (k : Nat) (hk : k + 1 < m) (hkn : k + 1 < n) (u : Wt n), F (swapAdj k hkn u) = -F u

/-- Alternating on the last coordinates starting at `s` (under `s_k` for `s ≤ k` and `negLast`). -/
private def IsAltTail (n s : Nat) (F : Wt n → Int) : Prop :=
  (∀ (k : Nat) (hk : s ≤ k) (hkn : k + 1 < n) (u : Wt n), F (swapAdj k hkn u) = -F u) ∧
  (0 < n → s < n → ∀ u : Wt n, F (negLast u) = -F u)

private theorem isWeylAlt_to_head {n m : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F) :
    IsAltHead n m F :=
  fun k _ hkn u => hF.1 k hkn u

private theorem isWeylAlt_to_tail {n s : Nat} {F : Wt n → Int} (hF : IsWeylAlt n F) :
    IsAltTail n s F :=
  ⟨fun k _ hkn u => hF.1 k hkn u, fun hn _ u => hF.2 hn u⟩

private theorem isAltHead_eq_adj {n m : Nat} {F : Wt n → Int} (hF : IsAltHead n m F)
    (k : Nat) (hk : k + 1 < m) (hkn : k + 1 < n) (u : Wt n)
    (heq : u ⟨k, Nat.lt_of_succ_lt hkn⟩ = u ⟨k + 1, hkn⟩) : F u = 0 := by
  have hswap : swapAdj k hkn u = u := by
    funext i
    simp only [swapAdj]
    split
    · rename_i h1
      have : i = ⟨k, Nat.lt_of_succ_lt hkn⟩ := Fin.ext h1
      rw [this, heq]
    · split
      · rename_i h1 h2
        have : i = ⟨k + 1, hkn⟩ := Fin.ext h2
        rw [this, heq]
      · rfl
  have h := hF k hk hkn u
  rw [hswap] at h
  omega

private theorem isAltTail_eq_adj {n s : Nat} {F : Wt n → Int} (hF : IsAltTail n s F)
    (k : Nat) (hk : s ≤ k) (hkn : k + 1 < n) (u : Wt n)
    (heq : u ⟨k, Nat.lt_of_succ_lt hkn⟩ = u ⟨k + 1, hkn⟩) : F u = 0 := by
  have hswap : swapAdj k hkn u = u := by
    funext i
    simp only [swapAdj]
    split
    · rename_i h1
      have : i = ⟨k, Nat.lt_of_succ_lt hkn⟩ := Fin.ext h1
      rw [this, heq]
    · split
      · rename_i h1 h2
        have : i = ⟨k + 1, hkn⟩ := Fin.ext h2
        rw [this, heq]
      · rfl
  have h := hF.1 k hk hkn u
  rw [hswap] at h
  omega

private theorem isAltTail_last_zero {n s : Nat} {F : Wt n → Int} (hF : IsAltTail n s F)
    (hn : 0 < n) (hs : s < n) (u : Wt n)
    (hz : u ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ = 0) : F u = 0 := by
  have hneg : negLast u = u := by
    funext i
    simp only [negLast]
    split
    · rename_i h1
      have : i = ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ := Fin.ext (by dsimp; omega)
      rw [this, hz]; omega
    · rfl
  have h := hF.2 hn hs u
  rw [hneg] at h
  omega

private theorem swapAdj_wtAdd_basis_ne {n : Nat} (k : Nat) (hkn : k + 1 < n) (r : Fin n)
    (hr1 : r.val ≠ k) (hr2 : r.val ≠ k + 1) (c : Int) (u : Wt n) :
    wtAdd (swapAdj k hkn u) (wtBasis r c) = swapAdj k hkn (wtAdd u (wtBasis r c)) := by
  funext i
  simp only [wtAdd, swapAdj, wtBasis]
  have hfk : (⟨k, Nat.lt_of_succ_lt hkn⟩ : Fin n) ≠ r := fun h => hr1 (congrArg Fin.val h).symm
  have hfk1 : (⟨k + 1, hkn⟩ : Fin n) ≠ r := fun h => hr2 (congrArg Fin.val h).symm
  split
  · rename_i hi
    have hir : i ≠ r := fun h => hr1 (h ▸ hi)
    simp [hir, hfk1]
  · split
    · rename_i hi1 hi2
      have hir : i ≠ r := fun h => hr2 (h ▸ hi2)
      simp [hir, hfk]
    · rfl

private theorem isAltHead_shift_ge {n m : Nat} {F : Wt n → Int} (hF : IsAltHead n (m + 1) F)
    (r : Fin n) (hr : m ≤ r.val) (c : Int) :
    IsAltHead n m (fun u => F (wtAdd u (wtBasis r c))) := by
  intro k hk hkn u
  dsimp only
  rw [swapAdj_wtAdd_basis_ne k hkn r (by omega) (by omega) c u]
  exact hF k (Nat.lt_succ_of_lt hk) hkn (wtAdd u (wtBasis r c))

private theorem isAltTail_shift_lt {n s : Nat} {F : Wt n → Int} (hF : IsAltTail n s F)
    (r : Fin n) (hr : r.val < s) (c : Int) :
    IsAltTail n s (fun u => F (wtAdd u (wtBasis r c))) := by
  constructor
  · intro k hk hkn u
    dsimp only
    rw [swapAdj_wtAdd_basis_ne k hkn r (by omega) (by omega) c u]
    exact hF.1 k hk hkn (wtAdd u (wtBasis r c))
  · intro hn hs u
    dsimp only
    have hneg : wtAdd (negLast u) (wtBasis r c) = negLast (wtAdd u (wtBasis r c)) := by
      funext i
      simp only [wtAdd, negLast, wtBasis]
      split
      · rename_i hi
        have hir : i ≠ r := by
          intro h; rw [h] at hi; omega
        simp [hir]
      · rfl
    rw [hneg]
    exact hF.2 hn hs (wtAdd u (wtBasis r c))

/-! ### Part 1: Linear independence of dominant Weyl numerators -/

private def paritySign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

private theorem paritySign_succ (k : Nat) : paritySign (k + 1) = -paritySign k := by
  simp only [paritySign]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

private def negCount {n : Nat} (u : Wt n) : Nat :=
  ((List.finRange n).filter (fun i => decide (u i < 0))).length

private def invCount {n : Nat} (u : Wt n) : Nat :=
  ((List.finRange n).flatMap (fun i =>
    (List.finRange n).filter (fun j =>
      decide (i.val < j.val ∧ (u i).natAbs < (u j).natAbs)))).length

private def isPermOf {n : Nat} (target u : Wt n) : Bool :=
  (List.finRange n).all (fun i =>
    (List.finRange n).any (fun j => decide ((u i).natAbs = (target j).natAbs))) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j => decide (i = j ∨ (u i).natAbs ≠ (u j).natAbs)))

private def domFunc {n : Nat} (lam : Wt n) (u : Wt n) : Int :=
  if isPermOf (wtAdd lam (rho2 n)) u then
    paritySign (negCount u + invCount u)
  else 0

private theorem list_filter_length_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih] <;> omega

private theorem list_map_sum_ext {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem list_map_sum_single_diff {α : Type} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (a : α) (ha : a ∈ l) (f g : α → Nat)
    (hother : ∀ x ∈ l, x ≠ a → f x = g x) :
    (l.map f).sum + g a = (l.map g).sum + f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      have hrest : (xs.map f).sum = (xs.map g).sum :=
        list_map_sum_ext xs f g (fun y hy => hother y (List.mem_cons_of_mem x hy) (fun h => hnd_cons.1 (h ▸ hy)))
      omega
    · have ha' : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hxa
        | tail _ h => exact h
      have hfx : f x = g x := hother x List.mem_cons_self hxa
      have hrec := ih hnd_cons.2 ha' (fun y hy hya => hother y (List.mem_cons_of_mem x hy) hya)
      omega

private theorem list_map_sum_swap {α : Type} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    (f g : α → Nat)
    (hfa : f a = g b) (hfb : f b = g a)
    (hother : ∀ x ∈ l, x ≠ a → x ≠ b → f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a
    · subst hxa
      have hb' : b ∈ xs := by
        cases hb with
        | head => exact absurd rfl hab
        | tail _ h => exact h
      have hrec := list_map_sum_single_diff xs hnd_cons.2 b hb' f g
        (fun y hy hyb => hother y (List.mem_cons_of_mem x hy) (fun h => hnd_cons.1 (h ▸ hy)) hyb)
      omega
    · by_cases hxb : x = b
      · subst hxb
        have ha' : a ∈ xs := by
          cases ha with
          | head => exact absurd rfl hxa
          | tail _ h => exact h
        have hrec := list_map_sum_single_diff xs hnd_cons.2 a ha' f g
          (fun y hy hya => hother y (List.mem_cons_of_mem x hy) hya (fun h => hnd_cons.1 (h ▸ hy)))
        omega
      · have ha' : a ∈ xs := by
          cases ha with
          | head => exact absurd rfl hxa
          | tail _ h => exact h
        have hb' : b ∈ xs := by
          cases hb with
          | head => exact absurd rfl hxb
          | tail _ h => exact h
        have hfx : f x = g x := hother x List.mem_cons_self hxa hxb
        have hrec := ih hnd_cons.2 ha' hb' (fun y hy hya hyb => hother y (List.mem_cons_of_mem x hy) hya hyb)
        omega

private theorem list_flatMap_length {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

private def swapFin {n : Nat} (k : Nat) (hk : k + 1 < n) (i : Fin n) : Fin n :=
  if i.val = k then ⟨k + 1, hk⟩
  else if i.val = k + 1 then ⟨k, Nat.lt_of_succ_lt hk⟩
  else i

private theorem swapFin_invol {n : Nat} (k : Nat) (hk : k + 1 < n) (i : Fin n) :
    swapFin k hk (swapFin k hk i) = i := by
  simp only [swapFin]
  split
  · rename_i h1
    have h2 : ¬ (k + 1 = k) := by omega
    simp only [h2, ↓reduceIte]
    exact Fin.ext h1.symm
  · split
    · rename_i h1 h2
      simp only [↓reduceIte]
      exact Fin.ext h2.symm
    · rename_i h1 h2
      simp [h1, h2]

private theorem swapAdj_eq_comp {n : Nat} (k : Nat) (hk : k + 1 < n) (u : Wt n) (i : Fin n) :
    swapAdj k hk u i = u (swapFin k hk i) := by
  simp only [swapAdj, swapFin]
  split
  · rfl
  · split <;> rfl

private theorem isPermOf_negLast {n : Nat} (target u : Wt n) :
    isPermOf target (negLast u) = isPermOf target u := by
  have habs : ∀ i : Fin n, (negLast u i).natAbs = (u i).natAbs := by
    intro i
    simp only [negLast]
    split
    · exact Int.natAbs_neg (u i)
    · rfl
  simp only [isPermOf, habs]

private theorem invCount_negLast {n : Nat} (u : Wt n) :
    invCount (negLast u) = invCount u := by
  have habs : ∀ i : Fin n, (negLast u i).natAbs = (u i).natAbs := by
    intro i
    simp only [negLast]
    split
    · exact Int.natAbs_neg (u i)
    · rfl
  simp only [invCount, habs]

private theorem isPermOf_swapAdj {n : Nat} (target u : Wt n) (k : Nat) (hk : k + 1 < n) :
    isPermOf target (swapAdj k hk u) = isPermOf target u := by
  apply Bool.eq_iff_iff.mpr
  simp only [isPermOf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq, swapAdj_eq_comp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have := h1 (swapFin k hk i)
      rw [swapFin_invol] at this
      exact this
    · have := h2 (swapFin k hk i) (swapFin k hk j)
      rw [swapFin_invol, swapFin_invol] at this
      cases this with
      | inl heq =>
        left
        have := congrArg (swapFin k hk) heq
        rw [swapFin_invol, swapFin_invol] at this
        exact this
      | inr hne => exact Or.inr hne
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => h1 (swapFin k hk i), fun i j => ?_⟩
    cases h2 (swapFin k hk i) (swapFin k hk j) with
    | inl heq =>
      left
      have := congrArg (swapFin k hk) heq
      rw [swapFin_invol, swapFin_invol] at this
      exact this
    | inr hne => exact Or.inr hne

private theorem negCount_swapAdj {n : Nat} (u : Wt n) (k : Nat) (hk : k + 1 < n) :
    negCount (swapAdj k hk u) = negCount u := by
  simp only [negCount, list_filter_length_eq_sum]
  let fk : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let fk1 : Fin n := ⟨k + 1, hk⟩
  have hne : fk ≠ fk1 := by intro h; have := congrArg Fin.val h; dsimp [fk, fk1] at this; omega
  apply list_map_sum_swap (List.finRange n) (List.nodup_finRange n) fk fk1
    (List.mem_finRange fk) (List.mem_finRange fk1) hne
  · simp [swapAdj, fk, fk1]
  · simp [swapAdj, fk, fk1]
  · intro x _ hx1 hx2
    have h1 : x.val ≠ k := fun h => hx1 (Fin.ext h)
    have h2 : x.val ≠ k + 1 := fun h => hx2 (Fin.ext h)
    simp [swapAdj, h1, h2]

private theorem invCount_swapAdj_diff {n : Nat} (u : Wt n) (k : Nat) (hk : k + 1 < n) :
    invCount (swapAdj k hk u) + (if (u ⟨k, Nat.lt_of_succ_lt hk⟩).natAbs < (u ⟨k + 1, hk⟩).natAbs then 1 else 0) =
    invCount u + (if (u ⟨k + 1, hk⟩).natAbs < (u ⟨k, Nat.lt_of_succ_lt hk⟩).natAbs then 1 else 0) := by
  let fk : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let fk1 : Fin n := ⟨k + 1, hk⟩
  have hne : fk ≠ fk1 := by intro h; have := congrArg Fin.val h; dsimp [fk, fk1] at this; omega
  let g (v : Wt n) (i j : Fin n) : Nat :=
    if decide (i.val < j.val ∧ (v i).natAbs < (v j).natAbs) then 1 else 0
  have hinv (v : Wt n) : invCount v = ((List.finRange n).map (fun i => ((List.finRange n).map (g v i)).sum)).sum := by
    simp only [invCount, list_flatMap_length, list_filter_length_eq_sum, g]
  rw [hinv (swapAdj k hk u), hinv u]
  have hrow_other : ∀ i : Fin n, i ≠ fk → i ≠ fk1 →
      ((List.finRange n).map (g (swapAdj k hk u) i)).sum = ((List.finRange n).map (g u i)).sum := by
    intro i hi1 hi2
    have hiv1 : i.val ≠ k := fun h => hi1 (Fin.ext h)
    have hiv2 : i.val ≠ k + 1 := fun h => hi2 (Fin.ext h)
    apply list_map_sum_swap (List.finRange n) (List.nodup_finRange n) fk fk1
      (List.mem_finRange fk) (List.mem_finRange fk1) hne
    · simp only [g, swapAdj, hiv1, hiv2, fk, fk1, ↓reduceIte]
      have hlt : (i.val < k) ↔ (i.val < k + 1) := by omega
      simp [hlt]
    · simp only [g, swapAdj, hiv1, hiv2, fk, fk1, ↓reduceIte]
      have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
      have hne_k : ¬ (k + 1 = k) := by omega
      simp [hlt, hne_k]
    · intro j _ hj1 hj2
      have hjv1 : j.val ≠ k := fun h => hj1 (Fin.ext h)
      have hjv2 : j.val ≠ k + 1 := fun h => hj2 (Fin.ext h)
      simp [g, swapAdj, hiv1, hiv2, hjv1, hjv2]
  have hrow_fk : ((List.finRange n).map (g (swapAdj k hk u) fk)).sum =
      ((List.finRange n).map (g u fk1)).sum +
      (if (u fk1).natAbs < (u fk).natAbs then 1 else 0) := by
    have h1 := list_map_sum_single_diff (List.finRange n) (List.nodup_finRange n) fk1
      (List.mem_finRange fk1) (g (swapAdj k hk u) fk) (g u fk1) (by
        intro j _ hj1
        have hjv1 : j.val ≠ k + 1 := fun h => hj1 (Fin.ext h)
        by_cases hjk : j = fk
        · subst hjk
          have hnot : ¬ (k + 1 < k) := by omega
          simp [g, fk, fk1, hnot]
        · have hjv0 : j.val ≠ k := fun h => hjk (Fin.ext h)
          simp only [g, swapAdj, fk, fk1, hjv0, hjv1, ↓reduceIte]
          have hlt : (k < j.val) ↔ (k + 1 < j.val) := by omega
          simp [hlt])
    have h2 : g u fk1 fk1 = 0 := by simp [g, fk1]
    have h3 : g (swapAdj k hk u) fk fk1 = if (u fk1).natAbs < (u fk).natAbs then 1 else 0 := by
      have hne_k : ¬ (k + 1 = k) := by omega
      simp [g, swapAdj, fk, fk1, hne_k]
    omega
  have hrow_fk1 : ((List.finRange n).map (g (swapAdj k hk u) fk1)).sum +
      (if (u fk).natAbs < (u fk1).natAbs then 1 else 0) =
      ((List.finRange n).map (g u fk)).sum := by
    have h1 := list_map_sum_single_diff (List.finRange n) (List.nodup_finRange n) fk1
      (List.mem_finRange fk1) (g (swapAdj k hk u) fk1) (g u fk) (by
        intro j _ hj1
        have hjv1 : j.val ≠ k + 1 := fun h => hj1 (Fin.ext h)
        by_cases hjk : j = fk
        · subst hjk
          have hnot : ¬ (k + 1 < k) := by omega
          simp [g, fk, fk1, hnot]
        · have hjv0 : j.val ≠ k := fun h => hjk (Fin.ext h)
          have hne_k : ¬ (k + 1 = k) := by omega
          simp only [g, swapAdj, fk, fk1, hjv0, hjv1, hne_k, ↓reduceIte]
          have hlt : (k + 1 < j.val) ↔ (k < j.val) := by omega
          simp [hlt])
    have h2 : g (swapAdj k hk u) fk1 fk1 = 0 := by simp [g, fk1]
    have h3 : g u fk fk1 = if (u fk).natAbs < (u fk1).natAbs then 1 else 0 := by
      simp [g, fk, fk1]
    omega
  let rowS (i : Fin n) : Nat := ((List.finRange n).map (g (swapAdj k hk u) i)).sum
  let rowU (i : Fin n) : Nat := ((List.finRange n).map (g u i)).sum
  let rowU' (i : Fin n) : Nat :=
    if i = fk then rowU fk - (if (u fk).natAbs < (u fk1).natAbs then 1 else 0)
    else if i = fk1 then rowU fk1 + (if (u fk1).natAbs < (u fk).natAbs then 1 else 0)
    else rowU i
  have hsum_eq : ((List.finRange n).map rowS).sum = ((List.finRange n).map rowU').sum := by
    apply list_map_sum_swap (List.finRange n) (List.nodup_finRange n) fk fk1
      (List.mem_finRange fk) (List.mem_finRange fk1) hne
    · simp only [rowU', hne.symm, ↓reduceIte, rowS, rowU]
      exact hrow_fk
    · simp only [rowU', ↓reduceIte, rowS, rowU]
      omega
    · intro x _ hx1 hx2
      simp only [rowU', hx1, hx2, ↓reduceIte, rowS, rowU]
      exact hrow_other x hx1 hx2
  let rowU'' (i : Fin n) : Nat :=
    if i = fk then rowU fk - (if (u fk).natAbs < (u fk1).natAbs then 1 else 0)
    else rowU i
  have hstep1 := list_map_sum_single_diff (List.finRange n) (List.nodup_finRange n) fk1
    (List.mem_finRange fk1) rowU' rowU'' (fun x _ hx1 => by simp [rowU', rowU'', hx1])
  have hstep2 := list_map_sum_single_diff (List.finRange n) (List.nodup_finRange n) fk
    (List.mem_finRange fk) rowU'' rowU (fun x _ hx1 => by simp [rowU'', hx1])
  have hle_fk : (if (u fk).natAbs < (u fk1).natAbs then 1 else 0) ≤ rowU fk := by
    dsimp only [rowU]; omega
  have hstep1' := hstep1
  have hstep2' : ((List.finRange n).map rowU'').sum + rowU fk =
      ((List.finRange n).map (fun i => ((List.finRange n).map (g u i)).sum)).sum + rowU'' fk := hstep2
  have hsum_eq' : ((List.finRange n).map (fun i => ((List.finRange n).map (g (swapAdj k hk u) i)).sum)).sum =
      ((List.finRange n).map rowU').sum := hsum_eq
  have hrfk : rowU'' fk = rowU fk - (if (u fk).natAbs < (u fk1).natAbs then 1 else 0) := if_pos rfl
  have hrfk1 : rowU'' fk1 = rowU fk1 := if_neg hne.symm
  have hrfk1' : rowU' fk1 = rowU fk1 + (if (u fk1).natAbs < (u fk).natAbs then 1 else 0) := by
    simp [rowU', hne.symm]
  rw [hrfk1, hrfk1'] at hstep1'
  rw [hrfk] at hstep2'
  have hle_fk' : (if (u fk).natAbs < (u fk1).natAbs then 1 else 0) ≤ rowU fk := hle_fk
  have h1 : (if (u fk).natAbs < (u fk1).natAbs then 1 else 0) =
      (if (u ⟨k, Nat.lt_of_succ_lt hk⟩).natAbs < (u ⟨k + 1, hk⟩).natAbs then 1 else 0) := rfl
  have h2 : (if (u fk1).natAbs < (u fk).natAbs then 1 else 0) =
      (if (u ⟨k + 1, hk⟩).natAbs < (u ⟨k, Nat.lt_of_succ_lt hk⟩).natAbs then 1 else 0) := rfl
  omega

private theorem domWt_add_rho2_pos {n : Nat} {lam : Wt n} (hlam : IsDomWt lam) (i : Fin n) :
    0 < wtAdd lam (rho2 n) i := by
  have h1 := hlam.1 i
  have hi : i.val < n := i.isLt
  simp only [wtAdd, rho2, Int.ofNat_eq_natCast]
  omega

private theorem domWt_add_rho2_strict {n : Nat} {lam : Wt n} (hlam : IsDomWt lam)
    {i j : Fin n} (hij : i.val < j.val) :
    wtAdd lam (rho2 n) j < wtAdd lam (rho2 n) i := by
  have h1 := hlam.2 i j hij
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  simp only [wtAdd, rho2, Int.ofNat_eq_natCast]
  omega

private theorem domFunc_isWeylAlt {n : Nat} (lam : Wt n) (hlam : IsDomWt lam) :
    IsWeylAlt n (domFunc lam) := by
  constructor
  · intro k hk u
    simp only [domFunc, isPermOf_swapAdj]
    cases hp : isPermOf (wtAdd lam (rho2 n)) u
    · simp
    · simp only [↓reduceIte, negCount_swapAdj]
      have hne_abs : (u ⟨k, Nat.lt_of_succ_lt hk⟩).natAbs ≠ (u ⟨k + 1, hk⟩).natAbs := by
        simp only [isPermOf, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          true_implies, decide_eq_true_eq] at hp
        have h := hp.2 ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
        cases h with
        | inl heq =>
          have := congrArg Fin.val heq
          dsimp at this
          omega
        | inr hne => exact hne
      have hdiff := invCount_swapAdj_diff u k hk
      by_cases hlt : (u ⟨k, Nat.lt_of_succ_lt hk⟩).natAbs < (u ⟨k + 1, hk⟩).natAbs
      · have hgt : ¬ ((u ⟨k + 1, hk⟩).natAbs < (u ⟨k, Nat.lt_of_succ_lt hk⟩).natAbs) := by omega
        simp only [hlt, hgt, ↓reduceIte] at hdiff
        have heq : negCount u + invCount u = (negCount u + invCount (swapAdj k hk u)) + 1 := by omega
        rw [heq, paritySign_succ]
        omega
      · have hgt : (u ⟨k + 1, hk⟩).natAbs < (u ⟨k, Nat.lt_of_succ_lt hk⟩).natAbs := by omega
        simp only [hlt, hgt, ↓reduceIte] at hdiff
        have heq : negCount u + invCount (swapAdj k hk u) = (negCount u + invCount u) + 1 := by omega
        rw [heq, paritySign_succ]
  · intro hn u
    simp only [domFunc, isPermOf_negLast]
    cases hp : isPermOf (wtAdd lam (rho2 n)) u
    · simp
    · simp only [↓reduceIte, invCount_negLast]
      let flast : Fin n := ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩
      have hnz : u flast ≠ 0 := by
        simp only [isPermOf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
          List.mem_finRange, true_implies, decide_eq_true_eq] at hp
        rcases hp.1 flast with ⟨j, hj⟩
        have hpos := domWt_add_rho2_pos hlam j
        intro hz
        rw [hz] at hj
        omega
      have hdiff : negCount (negLast u) + (if u flast < 0 then 1 else 0) =
          negCount u + (if -u flast < 0 then 1 else 0) := by
        simp only [negCount, list_filter_length_eq_sum]
        have h := list_map_sum_single_diff (List.finRange n) (List.nodup_finRange n) flast
          (List.mem_finRange flast)
          (fun i => if decide (negLast u i < 0) then 1 else 0)
          (fun i => if decide (u i < 0) then 1 else 0)
          (fun x _ hx => by
            have hxv : x.val + 1 ≠ n := by
              intro h1
              exact hx (Fin.ext (by dsimp [flast]; omega))
            simp [negLast, hxv])
        have hflast : negLast u flast = -u flast := by
          simp only [negLast, flast]
          have : n - 1 + 1 = n := by omega
          simp [this]
        rw [hflast] at h
        simpa using h
      by_cases hneg : u flast < 0
      · have hpos : ¬ (-u flast < 0) := by omega
        simp only [hneg, hpos, ↓reduceIte] at hdiff
        have heq : negCount u + invCount u = (negCount (negLast u) + invCount u) + 1 := by omega
        rw [heq, paritySign_succ]
        omega
      · have hpos : -u flast < 0 := by omega
        simp only [hneg, hpos, ↓reduceIte] at hdiff
        have heq : negCount (negLast u) + invCount u = (negCount u + invCount u) + 1 := by omega
        rw [heq, paritySign_succ]

private theorem domFunc_self {n : Nat} (lam : Wt n) (hlam : IsDomWt lam) :
    domFunc lam (wtAdd lam (rho2 n)) = 1 := by
  have hp : isPermOf (wtAdd lam (rho2 n)) (wtAdd lam (rho2 n)) = true := by
    simp only [isPermOf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_finRange, true_implies, true_and, decide_eq_true_eq]
    refine ⟨fun i => ⟨i, rfl⟩, fun i j => ?_⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have hpos_i := domWt_add_rho2_pos hlam i
      have hpos_j := domWt_add_rho2_pos hlam j
      by_cases hlt : i.val < j.val
      · have := domWt_add_rho2_strict hlam hlt; omega
      · have hgt : j.val < i.val := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          omega
        have := domWt_add_rho2_strict hlam hgt; omega
  have hneg : negCount (wtAdd lam (rho2 n)) = 0 := by
    simp only [negCount, list_filter_length_eq_sum]
    have h0 : ((List.finRange n).map (fun i => if decide (wtAdd lam (rho2 n) i < 0) then 1 else 0)).sum =
        ((List.finRange n).map (fun _ => 0)).sum := by
      apply list_map_sum_ext
      intro i _
      have hpos := domWt_add_rho2_pos hlam i
      have : ¬ (wtAdd lam (rho2 n) i < 0) := by omega
      simp [this]
    rw [h0]
    have hzero : ∀ (l : List (Fin n)), (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
    exact hzero (List.finRange n)
  have hinv : invCount (wtAdd lam (rho2 n)) = 0 := by
    simp only [invCount, list_flatMap_length, list_filter_length_eq_sum]
    have hzero_nat : ∀ (l : List (Fin n)), (l.map (fun _ => 0)).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
    have houter : ((List.finRange n).map (fun i =>
        ((List.finRange n).map (fun j =>
          if decide (i.val < j.val ∧ (wtAdd lam (rho2 n) i).natAbs < (wtAdd lam (rho2 n) j).natAbs)
          then 1 else 0)).sum)).sum = ((List.finRange n).map (fun _ => 0)).sum := by
      apply list_map_sum_ext
      intro i _
      have hinner : ((List.finRange n).map (fun j =>
          if decide (i.val < j.val ∧ (wtAdd lam (rho2 n) i).natAbs < (wtAdd lam (rho2 n) j).natAbs)
          then 1 else 0)).sum = ((List.finRange n).map (fun _ => 0)).sum := by
        apply list_map_sum_ext
        intro j _
        by_cases hlt : i.val < j.val
        · have h1 := domWt_add_rho2_strict hlam hlt
          have h2 := domWt_add_rho2_pos hlam i
          have h3 := domWt_add_rho2_pos hlam j
          have : ¬ ((wtAdd lam (rho2 n) i).natAbs < (wtAdd lam (rho2 n) j).natAbs) := by omega
          simp [hlt, this]
        · simp [hlt]
      rw [hinner, hzero_nat]
    rw [houter, hzero_nat]
  simp [domFunc, hp, hneg, hinv, paritySign]

private theorem strict_decr_map_eq {n : Nat} (f g : Fin n → Nat)
    (hf : ∀ i j : Fin n, i.val < j.val → f j < f i)
    (hg : ∀ i j : Fin n, i.val < j.val → g j < g i)
    (himg : ∀ i : Fin n, ∃ j : Fin n, f i = g j) : f = g := by
  have hge : ∀ (k : Nat) (hk : k < n), ∀ j : Fin n, f ⟨k, hk⟩ = g j → k ≤ j.val := by
    intro k
    induction k with
    | zero => intro _ _ _; omega
    | succ k ih =>
      intro hk j hj
      rcases himg ⟨k, Nat.lt_of_succ_lt hk⟩ with ⟨j0, hj0⟩
      have hj0_ge := ih (Nat.lt_of_succ_lt hk) j0 hj0
      have hflt : f ⟨k + 1, hk⟩ < f ⟨k, Nat.lt_of_succ_lt hk⟩ := hf ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ (by dsimp; omega)
      rw [hj, hj0] at hflt
      have hj0_lt_j : j0.val < j.val := by
        by_cases h : j0.val < j.val
        · exact h
        · by_cases heq : j0.val = j.val
          · have : j0 = j := Fin.ext heq
            rw [this] at hflt; omega
          · have : j.val < j0.val := by omega
            have := hg j j0 this; omega
      omega
  have hle : ∀ (d : Nat) (hd : d < n), ∀ j : Fin n, f ⟨n - 1 - d, by omega⟩ = g j → j.val ≤ n - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd j _
      have := j.isLt
      omega
    | succ d ih =>
      intro hd j hj
      rcases himg ⟨n - 1 - d, by omega⟩ with ⟨j0, hj0⟩
      have hj0_le := ih (by omega) j0 hj0
      have hflt : f ⟨n - 1 - d, by omega⟩ < f ⟨n - 1 - (d + 1), by omega⟩ :=
        hf ⟨n - 1 - (d + 1), by omega⟩ ⟨n - 1 - d, by omega⟩ (by dsimp; omega)
      rw [hj, hj0] at hflt
      have hj_lt_j0 : j.val < j0.val := by
        by_cases h : j.val < j0.val
        · exact h
        · by_cases heq : j.val = j0.val
          · have : j = j0 := Fin.ext heq
            rw [this] at hflt; omega
          · have : j0.val < j.val := by omega
            have := hg j0 j this; omega
      omega
  funext i
  rcases himg i with ⟨j, hj⟩
  have h1 := hge i.val i.isLt j hj
  have h2 := hle (n - 1 - i.val) (by omega) j (by
    have heq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [heq]; exact hj)
  have hij : j = i := Fin.ext (by omega)
  rw [hij] at hj
  exact hj

private theorem domFunc_other {n : Nat} (lam mu : Wt n) (hlam : IsDomWt lam) (hmu : IsDomWt mu)
    (hne : mu ≠ lam) : domFunc lam (wtAdd mu (rho2 n)) = 0 := by
  simp only [domFunc]
  cases hp : isPermOf (wtAdd lam (rho2 n)) (wtAdd mu (rho2 n))
  · rfl
  · exfalso
    simp only [isPermOf, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      List.mem_finRange, true_implies, true_and, decide_eq_true_eq] at hp
    have heq_abs : (fun i => (wtAdd mu (rho2 n) i).natAbs) = (fun i => (wtAdd lam (rho2 n) i).natAbs) := by
      apply strict_decr_map_eq
      · intro i j hij
        have h1 := domWt_add_rho2_strict hmu hij
        have h2 := domWt_add_rho2_pos hmu i
        have h3 := domWt_add_rho2_pos hmu j
        omega
      · intro i j hij
        have h1 := domWt_add_rho2_strict hlam hij
        have h2 := domWt_add_rho2_pos hlam i
        have h3 := domWt_add_rho2_pos hlam j
        omega
      · exact hp.1
    apply hne
    funext i
    have h1 := congrFun heq_abs i
    have h2 := domWt_add_rho2_pos hmu i
    have h3 := domWt_add_rho2_pos hlam i
    simp only [wtAdd] at h1 h2 h3
    omega

private theorem part1 (n : Nat) (lam : Wt n) (hlam : IsDomWt lam) :
    ∃ F : Wt n → Int,
      IsWeylAlt n F ∧
      F (wtAdd lam (rho2 n)) = 1 ∧
      (∀ mu : Wt n, IsDomWt mu → mu ≠ lam → F (wtAdd mu (rho2 n)) = 0) :=
  ⟨domFunc lam, domFunc_isWeylAlt lam hlam, domFunc_self lam hlam,
   fun mu hmu hne => domFunc_other lam mu hlam hmu hne⟩

/-! ### Part 2: Spin x Spin -/

private def spinSpinMid (n m k : Nat) : Wt n :=
  fun r =>
    if r.val < k then 2 * Int.ofNat (n - r.val) + 1
    else if r.val < m then 2 * Int.ofNat (n - r.val) - 1
    else 2 * Int.ofNat (n - r.val)

private def spinSpinMidChain (n m : Nat) : Nat → WtChain n
  | 0 => [(1, spinSpinMid n m 0)]
  | k + 1 => spinSpinMidChain n m k ++ [(1, spinSpinMid n m (k + 1))]

private theorem spinSpinMid_shift_neg {n m k : Nat} (hm : m < n) (hk : k ≤ m) :
    wtAdd (spinSpinMid n m k) (wtBasis ⟨m, hm⟩ (-1)) = spinSpinMid n (m + 1) k := by
  funext r
  simp only [wtAdd, spinSpinMid, wtBasis]
  by_cases hr : r = ⟨m, hm⟩
  · subst hr
    have h1 : ¬ (m < k) := by omega
    have h2 : ¬ (m < m) := by omega
    have h3 : m < m + 1 := by omega
    simp [h1, h2, h3]
    omega
  · have hrv : r.val ≠ m := fun h => hr (Fin.ext h)
    have hlt : (r.val < m + 1) ↔ (r.val < m) := by omega
    simp [hr, hlt]

private theorem spinSpinMid_shift_pos_top {n m : Nat} (hm : m < n) :
    wtAdd (spinSpinMid n m m) (wtBasis ⟨m, hm⟩ 1) = spinSpinMid n (m + 1) (m + 1) := by
  funext r
  simp only [wtAdd, spinSpinMid, wtBasis]
  by_cases hr : r = ⟨m, hm⟩
  · subst hr
    have h1 : ¬ (m < m) := by omega
    have h2 : m < m + 1 := by omega
    simp [h1, h2]
  · have hrv : r.val ≠ m := fun h => hr (Fin.ext h)
    have hlt : (r.val < m + 1) ↔ (r.val < m) := by omega
    simp [hr, hlt]

private theorem spinSpinMid_shift_pos_vanish {n m k : Nat} (hm : m < n) (hk : k < m)
    (F : Wt n → Int) (hF : IsAltHead n (m + 1) F) :
    F (wtAdd (spinSpinMid n m k) (wtBasis ⟨m, hm⟩ 1)) = 0 := by
  apply isAltHead_eq_adj hF (m - 1) (by omega) (by omega)
  simp only [wtAdd, spinSpinMid, wtBasis, Int.ofNat_eq_natCast]
  have h1 : ¬ (m - 1 < k) := by omega
  have h2 : m - 1 < m := by omega
  have h3 : (⟨m - 1, by omega⟩ : Fin n) ≠ ⟨m, hm⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h4 : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
  have h5 : ¬ (m - 1 + 1 < k) := by omega
  have h6 : ¬ (m - 1 + 1 < m) := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  omega

private theorem spinSpinMidChain_shift_neg {n m : Nat} (hm : m < n) :
    ∀ k, k ≤ m →
      shiftChain (wtBasis ⟨m, hm⟩ (-1)) (spinSpinMidChain n m k) = spinSpinMidChain n (m + 1) k
  | 0, _ => by
    simp only [spinSpinMidChain, shiftChain_cons, shiftChain_nil, spinSpinMid_shift_neg hm (Nat.zero_le m)]
  | k + 1, hk => by
    simp only [spinSpinMidChain, shiftChain_append, shiftChain_cons, shiftChain_nil,
      spinSpinMidChain_shift_neg hm k (Nat.le_of_lt hk), spinSpinMid_shift_neg hm hk]

private theorem spinSpinMidChain_shift_pos {n m : Nat} (hm : m < n) :
    ∀ k, k < m → ∀ (F : Wt n → Int), IsAltHead n (m + 1) F →
      evalWtChain F (shiftChain (wtBasis ⟨m, hm⟩ 1) (spinSpinMidChain n m k)) = 0
  | 0, hk, F, hF => by
    simp only [spinSpinMidChain, shiftChain_cons, shiftChain_nil, evalWtChain]
    rw [spinSpinMid_shift_pos_vanish hm hk F hF]
    omega
  | k + 1, hk, F, hF => by
    simp only [spinSpinMidChain, shiftChain_append, shiftChain_cons, shiftChain_nil,
      evalWtChain_append, evalWtChain]
    rw [spinSpinMidChain_shift_pos hm k (Nat.lt_of_succ_lt hk) F hF,
        spinSpinMid_shift_pos_vanish hm hk F hF]
    omega

private theorem spinSpinMidChain_step {n m : Nat} (hm : m < n) (F : Wt n → Int)
    (hF : IsAltHead n (m + 1) F) :
    evalWtChain F (spinStep ⟨m, hm⟩ (spinSpinMidChain n m m)) =
    evalWtChain F (spinSpinMidChain n (m + 1) (m + 1)) := by
  simp only [spinStep, evalWtChain_append, spinSpinMidChain_shift_neg hm m (Nat.le_refl m)]
  cases m with
  | zero =>
    simp only [spinSpinMidChain, shiftChain_cons, shiftChain_nil, evalWtChain_append, evalWtChain,
      spinSpinMid_shift_pos_top hm]
    omega
  | succ m' =>
    simp only [spinSpinMidChain, shiftChain_append, shiftChain_cons, shiftChain_nil,
      evalWtChain_append, evalWtChain, spinSpinMid_shift_pos_top hm]
    have hv := spinSpinMidChain_shift_pos hm m' (Nat.lt_succ_self m') F hF
    rw [hv]
    omega

private theorem spinCharAux_spinSpin (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n) (F : Wt n → Int), IsAltHead n m F →
      evalWtChain F (shiftChain (wtAdd (spinWt n) (rho2 n)) (spinCharAux n m hm)) =
      evalWtChain F (spinSpinMidChain n m m)
  | 0, _, F, _ => by
    have h0 : wtAdd (wtZero n) (wtAdd (spinWt n) (rho2 n)) = spinSpinMid n 0 0 := by
      funext r
      have hr : r.val < n := r.isLt
      simp only [wtAdd, wtZero, spinWt, rho2, spinSpinMid]
      have hlt : ¬ (r.val < 0) := by omega
      simp [hlt]
      omega
    simp [spinCharAux, spinSpinMidChain, shiftChain_cons, shiftChain_nil, h0]
  | m + 1, hm, F, hF => by
    change evalWtChain F (shiftChain (wtAdd (spinWt n) (rho2 n)) (spinStep ⟨m, hm⟩ (spinCharAux n m (Nat.le_of_lt hm)))) = _
    rw [shiftChain_spinStep, spinStep, evalWtChain_append]
    have hF1 := isAltHead_shift_ge hF ⟨m, hm⟩ (Nat.le_refl m) 1
    have hF2 := isAltHead_shift_ge hF ⟨m, hm⟩ (Nat.le_refl m) (-1)
    have hL1 := spinCharAux_spinSpin n m (Nat.le_of_lt hm) _ hF1
    have hL2 := spinCharAux_spinSpin n m (Nat.le_of_lt hm) _ hF2
    rw [← evalWtChain_shiftChain, ← evalWtChain_shiftChain] at hL1 hL2
    rw [hL1, hL2]
    exact (evalWtChain_append F _ _).symm.trans (spinSpinMidChain_step hm F hF)

private theorem spinSpinMidChain_eq_rhs (n : Nat) :
    ∀ k, spinSpinMidChain n n k = spinSpinRHSAux n k
  | 0 => by
    have h0 : spinSpinMid n n 0 = wtAdd (extWt n 0) (rho2 n) := by
      funext r
      have hr : r.val < n := r.isLt
      simp only [spinSpinMid, wtAdd, extWt, rho2]
      have hlt : ¬ (r.val < 0) := by omega
      simp [hlt, hr]
    simp [spinSpinMidChain, spinSpinRHSAux, h0]
  | k + 1 => by
    have hk : spinSpinMid n n (k + 1) = wtAdd (extWt n (k + 1)) (rho2 n) := by
      funext r
      have hr : r.val < n := r.isLt
      simp only [spinSpinMid, wtAdd, extWt, rho2]
      by_cases h : r.val < k + 1
      · simp [h]; omega
      · simp [h, hr]
    simp [spinSpinMidChain, spinSpinRHSAux, spinSpinMidChain_eq_rhs n k, hk]

private theorem part2 (n : Nat) (_hn : 1 ≤ n) :
    AltEq n (shiftChain (wtAdd (spinWt n) (rho2 n)) (spinChar n)) (spinSpinRHS n) := by
  intro F hF
  simp only [spinChar, spinSpinRHS, ← spinSpinMidChain_eq_rhs n n]
  exact spinCharAux_spinSpin n n (Nat.le_refl n) F (isWeylAlt_to_head hF)

/-! ### Part 3: Exterior x Spin -/

private def extSpinMid1 (n i m k : Nat) : Wt n :=
  fun r =>
    if r.val < k then 2 * Int.ofNat (n - r.val) + 2
    else if r.val < m then 2 * Int.ofNat (n - r.val)
    else if r.val < i then 2 * Int.ofNat (n - r.val) + 1
    else 2 * Int.ofNat (n - r.val) - 1

private def extSpinMid1Chain (n i m : Nat) : Nat → WtChain n
  | 0 => [(1, extSpinMid1 n i m 0)]
  | k + 1 => extSpinMid1Chain n i m k ++ [(1, extSpinMid1 n i m (k + 1))]

private theorem extSpinMid1_shift_neg {n i m k : Nat} (hm : m < i) (hmn : m < n) (hk : k ≤ m) :
    wtAdd (extSpinMid1 n i m k) (wtBasis ⟨m, hmn⟩ (-1)) = extSpinMid1 n i (m + 1) k := by
  funext r
  simp only [wtAdd, extSpinMid1, wtBasis]
  by_cases hr : r = ⟨m, hmn⟩
  · subst hr
    have h1 : ¬ (m < k) := by omega
    have h2 : ¬ (m < m) := by omega
    have h3 : m < m + 1 := by omega
    simp [h1, h2, h3, hm]
    omega
  · have hrv : r.val ≠ m := fun h => hr (Fin.ext h)
    have hlt : (r.val < m + 1) ↔ (r.val < m) := by omega
    simp [hr, hlt]

private theorem extSpinMid1_shift_pos_top {n i m : Nat} (hm : m < i) (hmn : m < n) :
    wtAdd (extSpinMid1 n i m m) (wtBasis ⟨m, hmn⟩ 1) = extSpinMid1 n i (m + 1) (m + 1) := by
  funext r
  simp only [wtAdd, extSpinMid1, wtBasis]
  by_cases hr : r = ⟨m, hmn⟩
  · subst hr
    have h1 : ¬ (m < m) := by omega
    have h2 : m < m + 1 := by omega
    simp [h1, h2, hm]
    omega
  · have hrv : r.val ≠ m := fun h => hr (Fin.ext h)
    have hlt : (r.val < m + 1) ↔ (r.val < m) := by omega
    simp [hr, hlt]

private theorem extSpinMid1_shift_pos_vanish {n i m k : Nat} (hm : m < i) (hmn : m < n) (hk : k < m)
    (F : Wt n → Int) (hF : IsAltHead n (m + 1) F) :
    F (wtAdd (extSpinMid1 n i m k) (wtBasis ⟨m, hmn⟩ 1)) = 0 := by
  apply isAltHead_eq_adj hF (m - 1) (by omega) (by omega)
  simp only [wtAdd, extSpinMid1, wtBasis, Int.ofNat_eq_natCast]
  have h1 : ¬ (m - 1 < k) := by omega
  have h2 : m - 1 < m := by omega
  have h3 : (⟨m - 1, by omega⟩ : Fin n) ≠ ⟨m, hmn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h4 : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, hmn⟩ := Fin.ext (by dsimp; omega)
  have h5 : ¬ (m - 1 + 1 < k) := by omega
  have h6 : ¬ (m - 1 + 1 < m) := by omega
  have h7 : m - 1 + 1 < i := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
  omega

private theorem extSpinMid1Chain_shift_neg {n i m : Nat} (hm : m < i) (hmn : m < n) :
    ∀ k, k ≤ m →
      shiftChain (wtBasis ⟨m, hmn⟩ (-1)) (extSpinMid1Chain n i m k) = extSpinMid1Chain n i (m + 1) k
  | 0, _ => by
    simp only [extSpinMid1Chain, shiftChain_cons, shiftChain_nil, extSpinMid1_shift_neg hm hmn (Nat.zero_le m)]
  | k + 1, hk => by
    simp only [extSpinMid1Chain, shiftChain_append, shiftChain_cons, shiftChain_nil,
      extSpinMid1Chain_shift_neg hm hmn k (Nat.le_of_lt hk), extSpinMid1_shift_neg hm hmn hk]

private theorem extSpinMid1Chain_shift_pos {n i m : Nat} (hm : m < i) (hmn : m < n) :
    ∀ k, k < m → ∀ (F : Wt n → Int), IsAltHead n (m + 1) F →
      evalWtChain F (shiftChain (wtBasis ⟨m, hmn⟩ 1) (extSpinMid1Chain n i m k)) = 0
  | 0, hk, F, hF => by
    simp only [extSpinMid1Chain, shiftChain_cons, shiftChain_nil, evalWtChain]
    rw [extSpinMid1_shift_pos_vanish hm hmn hk F hF]
    omega
  | k + 1, hk, F, hF => by
    simp only [extSpinMid1Chain, shiftChain_append, shiftChain_cons, shiftChain_nil,
      evalWtChain_append, evalWtChain]
    rw [extSpinMid1Chain_shift_pos hm hmn k (Nat.lt_of_succ_lt hk) F hF,
        extSpinMid1_shift_pos_vanish hm hmn hk F hF]
    omega

private theorem extSpinMid1Chain_step {n i m : Nat} (hm : m < i) (hmn : m < n) (F : Wt n → Int)
    (hF : IsAltHead n (m + 1) F) :
    evalWtChain F (spinStep ⟨m, hmn⟩ (extSpinMid1Chain n i m m)) =
    evalWtChain F (extSpinMid1Chain n i (m + 1) (m + 1)) := by
  simp only [spinStep, evalWtChain_append, extSpinMid1Chain_shift_neg hm hmn m (Nat.le_refl m)]
  cases m with
  | zero =>
    simp only [extSpinMid1Chain, shiftChain_cons, shiftChain_nil, evalWtChain_append, evalWtChain,
      extSpinMid1_shift_pos_top hm hmn]
    omega
  | succ m' =>
    simp only [extSpinMid1Chain, shiftChain_append, shiftChain_cons, shiftChain_nil,
      evalWtChain_append, evalWtChain, extSpinMid1_shift_pos_top hm hmn]
    have hv := extSpinMid1Chain_shift_pos hm hmn m' (Nat.lt_succ_self m') F hF
    rw [hv]
    omega

private theorem spinCharAux_extSpin1 (n i : Nat) (hi : i ≤ n) :
    ∀ (m : Nat) (hm : m ≤ i) (F : Wt n → Int), IsAltHead n m F →
      evalWtChain F (shiftChain (wtAdd (extWt n i) (rho2 n)) (spinCharAux n m (Nat.le_trans hm hi))) =
      evalWtChain F (extSpinMid1Chain n i m m)
  | 0, _, F, _ => by
    have h0 : wtAdd (wtZero n) (wtAdd (extWt n i) (rho2 n)) = extSpinMid1 n i 0 0 := by
      funext r
      have hr : r.val < n := r.isLt
      simp only [wtAdd, wtZero, extWt, rho2, extSpinMid1]
      have hlt : ¬ (r.val < 0) := by omega
      by_cases hri : r.val < i
      · simp [hlt, hri]; omega
      · simp [hlt, hri]
    simp [spinCharAux, extSpinMid1Chain, shiftChain_cons, shiftChain_nil, h0]
  | m + 1, hm, F, hF => by
    have hmn : m < n := Nat.lt_of_lt_of_le hm hi
    change evalWtChain F (shiftChain (wtAdd (extWt n i) (rho2 n)) (spinStep ⟨m, hmn⟩ (spinCharAux n m (Nat.le_of_lt hmn)))) = _
    rw [shiftChain_spinStep, spinStep, evalWtChain_append]
    have hF1 := isAltHead_shift_ge hF ⟨m, hmn⟩ (Nat.le_refl m) 1
    have hF2 := isAltHead_shift_ge hF ⟨m, hmn⟩ (Nat.le_refl m) (-1)
    have hL1 := spinCharAux_extSpin1 n i hi m (Nat.le_of_lt hm) _ hF1
    have hL2 := spinCharAux_extSpin1 n i hi m (Nat.le_of_lt hm) _ hF2
    rw [← evalWtChain_shiftChain, ← evalWtChain_shiftChain] at hL1 hL2
    rw [hL1, hL2]
    exact (evalWtChain_append F _ _).symm.trans (extSpinMid1Chain_step hm hmn F hF)

/-- Apply `spinStep` for `r = m, m + 1, ..., n - 1` to a chain `c`. -/
private def applySpinTail (n : Nat) : (m : Nat) → m ≤ n → WtChain n → WtChain n
  | m, hm, c =>
    if h : m < n then
      applySpinTail n (m + 1) h (spinStep ⟨m, h⟩ c)
    else c
termination_by m => n - m

private theorem applySpinTail_eq_n (n : Nat) (c : WtChain n) :
    applySpinTail n n (Nat.le_refl n) c = c := by
  rw [applySpinTail]; simp

private theorem applySpinTail_step (n m : Nat) (hm : m < n) (c : WtChain n) :
    applySpinTail n m (Nat.le_of_lt hm) c = applySpinTail n (m + 1) hm (spinStep ⟨m, hm⟩ c) := by
  rw [applySpinTail]; simp [hm]

private theorem evalWtChain_applySpinTail_append (n : Nat) :
    ∀ (d m : Nat) (hdm : n - m = d) (hm : m ≤ n) (F : Wt n → Int) (c1 c2 : WtChain n),
      evalWtChain F (applySpinTail n m hm (c1 ++ c2)) =
      evalWtChain F (applySpinTail n m hm c1) + evalWtChain F (applySpinTail n m hm c2)
  | 0, m, hdm, hm, F, c1, c2 => by
    have heq : m = n := by omega
    subst heq
    simp [applySpinTail_eq_n, evalWtChain_append]
  | d + 1, m, hdm, hm, F, c1, c2 => by
    have hlt : m < n := by omega
    rw [applySpinTail_step n m hlt, applySpinTail_step n m hlt, applySpinTail_step n m hlt]
    have ih := fun a b => evalWtChain_applySpinTail_append n d (m + 1) (by omega) hlt F a b
    simp only [spinStep, shiftChain_append]
    rw [ih, ih, ih, ih, ih]
    omega

private theorem evalWtChain_applySpinTail_linear (n : Nat) :
    ∀ (d m : Nat) (hdm : n - m = d) (hm : m ≤ n) (F : Wt n → Int) (c : WtChain n),
      evalWtChain F (applySpinTail n m hm c) =
      evalWtChain (fun u => evalWtChain F (applySpinTail n m hm [(1, u)])) c
  | d, m, hdm, hm, F, [] => by
    -- applySpinTail on [] is 0
    induction d generalizing m with
    | zero =>
      have heq : m = n := by omega
      subst heq
      rw [applySpinTail_eq_n]; rfl
    | succ d ih =>
      have hlt : m < n := by omega
      rw [applySpinTail_step n m hlt]
      simp only [spinStep, shiftChain_nil, List.append_nil]
      exact ih (m + 1) (by omega) hlt
  | d, m, hdm, hm, F, (a, u) :: xs => by
    have hcons : (a, u) :: xs = [(a, u)] ++ xs := rfl
    rw [hcons, evalWtChain_applySpinTail_append n d m hdm hm F [(a, u)] xs]
    rw [evalWtChain_applySpinTail_linear n d m hdm hm F xs]
    have hscale : ∀ (d' m' : Nat) (hdm' : n - m' = d') (hm' : m' ≤ n) (w : Wt n),
        evalWtChain F (applySpinTail n m' hm' [(a, w)]) =
        a * evalWtChain F (applySpinTail n m' hm' [(1, w)]) := by
      intro d'
      induction d' with
      | zero =>
        intro m' hdm' hm' w
        have heq : m' = n := by omega
        subst m'
        rw [applySpinTail_eq_n, applySpinTail_eq_n]
        simp only [evalWtChain, Int.one_mul, Int.add_zero]
      | succ d' ih' =>
        intro m' hdm' hm' w
        have hlt : m' < n := by omega
        rw [applySpinTail_step n m' hlt, applySpinTail_step n m' hlt]
        simp only [spinStep, shiftChain_cons, shiftChain_nil]
        rw [evalWtChain_applySpinTail_append n d' (m' + 1) (by omega) hlt,
            evalWtChain_applySpinTail_append n d' (m' + 1) (by omega) hlt,
            ih' (m' + 1) (by omega) hlt, ih' (m' + 1) (by omega) hlt]
        rw [Int.mul_add]
    rw [hscale d m hdm hm u, evalWtChain_append]
    simp only [evalWtChain, Int.add_zero]

private theorem spinCharAux_from_mid (n : Nat) :
    ∀ (d m : Nat) (hdm : n - m = d) (hm : m ≤ n) (u : Wt n),
      shiftChain u (spinChar n) =
      applySpinTail n m hm (shiftChain u (spinCharAux n m hm))
  | 0, m, hdm, hm, u => by
    have heq : m = n := by omega
    subst heq
    simp [spinChar, applySpinTail_eq_n]
  | d + 1, m, hdm, hm, u => by
    have hlt : m < n := by omega
    rw [applySpinTail_step n m hlt, ← shiftChain_spinStep]
    exact spinCharAux_from_mid n d (m + 1) (by omega) hlt u

private theorem evalWtChain_applySpinTail_isAltHead (n : Nat) :
    ∀ (d m : Nat) (hdm : n - m = d) (hm : m ≤ n) (F : Wt n → Int) (hF : IsWeylAlt n F),
      IsAltHead n m (fun u => evalWtChain F (applySpinTail n m hm [(1, u)]))
  | 0, m, hdm, hm, F, hF => by
    have heq : m = n := by omega
    subst heq
    intro k hk hkn u
    simp only [applySpinTail_eq_n, evalWtChain, Int.one_mul, Int.add_zero]
    exact hF.1 k hkn u
  | d + 1, m, hdm, hm, F, hF => by
    have hlt : m < n := by omega
    intro k hk hkn u
    dsimp only
    rw [applySpinTail_step n m hlt, applySpinTail_step n m hlt]
    simp only [spinStep, shiftChain_cons, shiftChain_nil]
    rw [evalWtChain_applySpinTail_append n d (m + 1) (by omega) hlt,
        evalWtChain_applySpinTail_append n d (m + 1) (by omega) hlt]
    have hne1 : (⟨m, hlt⟩ : Fin n).val ≠ k := by dsimp; omega
    have hne2 : (⟨m, hlt⟩ : Fin n).val ≠ k + 1 := by dsimp; omega
    rw [swapAdj_wtAdd_basis_ne k hkn ⟨m, hlt⟩ hne1 hne2 1 u,
        swapAdj_wtAdd_basis_ne k hkn ⟨m, hlt⟩ hne1 hne2 (-1) u]
    have ih := evalWtChain_applySpinTail_isAltHead n d (m + 1) (by omega) hlt F hF
    have ih1 := ih k (Nat.lt_succ_of_lt hk) hkn (wtAdd u (wtBasis ⟨m, hlt⟩ 1))
    have ih2 := ih k (Nat.lt_succ_of_lt hk) hkn (wtAdd u (wtBasis ⟨m, hlt⟩ (-1)))
    dsimp only at ih1 ih2 ⊢
    rw [ih1, ih2]
    omega

private theorem applySpinTail_vanish (n : Nat) (hn : 1 ≤ n) :
    ∀ (d m : Nat) (hdm : n - m = d) (hm : m ≤ n) (hm0 : 0 < m)
      (F : Wt n → Int) (hF : IsWeylAlt n F) (v : Wt n)
      (hv_tail : ∀ r : Fin n, m ≤ r.val → v r = 2 * Int.ofNat (n - r.val) - 1)
      (hv_prev : v ⟨m - 1, by omega⟩ = 2 * Int.ofNat (n - m)),
      evalWtChain F (applySpinTail n m hm [(1, v)]) = 0
  | 0, m, hdm, hm, hm0, F, hF, v, _, hv_prev => by
    have heq : m = n := by omega
    subst heq
    simp only [applySpinTail_eq_n, evalWtChain, Int.one_mul, Int.add_zero]
    apply isAltTail_last_zero (isWeylAlt_to_tail (s := 0) hF) (by omega) (by omega)
    rw [hv_prev]; simp [Int.ofNat_eq_natCast]
  | d + 1, m, hdm, hm, hm0, F, hF, v, hv_tail, hv_prev => by
    have hlt : m < n := by omega
    rw [applySpinTail_step n m hlt]
    simp only [spinStep, shiftChain_cons, shiftChain_nil]
    rw [evalWtChain_applySpinTail_append n d (m + 1) (by omega) hlt]
    -- +1 branch has v(m-1) = v(m), so it vanishes under IsAltHead n (m+1)
    have hpos : evalWtChain F (applySpinTail n (m + 1) hlt [(1, wtAdd v (wtBasis ⟨m, hlt⟩ 1))]) = 0 := by
      have hhead := evalWtChain_applySpinTail_isAltHead n d (m + 1) (by omega) hlt F hF
      apply isAltHead_eq_adj hhead (m - 1) (by omega) (by omega)
      simp only [wtAdd, wtBasis]
      have h1 : (⟨m - 1, by omega⟩ : Fin n) ≠ ⟨m, hlt⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, hlt⟩ := Fin.ext (by dsimp; omega)
      simp only [h1, h2, ↓reduceIte, hv_prev, hv_tail ⟨m, hlt⟩ (Nat.le_refl m), Int.ofNat_eq_natCast]
      omega
    -- -1 branch satisfies IH for m + 1
    have hneg : evalWtChain F (applySpinTail n (m + 1) hlt [(1, wtAdd v (wtBasis ⟨m, hlt⟩ (-1)))]) = 0 := by
      apply applySpinTail_vanish n hn d (m + 1) (by omega) hlt (by omega) F hF
      · intro r hr
        have hne : r ≠ ⟨m, hlt⟩ := fun h => Nat.not_lt_of_ge hr (by rw [h]; exact Nat.lt_succ_self m)
        simp only [wtAdd, wtBasis, hne, ↓reduceIte, Int.add_zero]
        exact hv_tail r (by omega)
      · have heq : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, hlt⟩ := Fin.ext rfl
        simp only [wtAdd, wtBasis, heq, ↓reduceIte, hv_tail ⟨m, hlt⟩ (Nat.le_refl m), Int.ofNat_eq_natCast]
        omega
    rw [hpos, hneg]
    omega

private theorem applySpinTail_add_ones (n : Nat) (hn : 1 ≤ n) :
    ∀ (d m : Nat) (hdm : n - m = d) (hm : m ≤ n)
      (F : Wt n → Int) (hF : IsWeylAlt n F) (v : Wt n)
      (hv_tail : ∀ r : Fin n, m ≤ r.val → v r = 2 * Int.ofNat (n - r.val) - 1),
      evalWtChain F (applySpinTail n m hm [(1, v)]) =
      F (fun r => if m ≤ r.val then 2 * Int.ofNat (n - r.val) else v r)
  | 0, m, hdm, hm, F, _, v, _ => by
    have heq : m = n := by omega
    subst m
    simp only [applySpinTail_eq_n, evalWtChain, Int.one_mul, Int.add_zero]
    congr 1
    funext r
    have hr : ¬ (n ≤ r.val) := by have := r.isLt; omega
    simp [hr]
  | d + 1, m, hdm, hm, F, hF, v, hv_tail => by
    have hlt : m < n := by omega
    rw [applySpinTail_step n m hlt]
    simp only [spinStep, shiftChain_cons, shiftChain_nil]
    rw [evalWtChain_applySpinTail_append n d (m + 1) (by omega) hlt]
    have hneg : evalWtChain F (applySpinTail n (m + 1) hlt [(1, wtAdd v (wtBasis ⟨m, hlt⟩ (-1)))]) = 0 := by
      apply applySpinTail_vanish n hn d (m + 1) (by omega) hlt (by omega) F hF
      · intro r hr
        have hne : r ≠ ⟨m, hlt⟩ := fun h => Nat.not_lt_of_ge hr (by rw [h]; exact Nat.lt_succ_self m)
        simp only [wtAdd, wtBasis, hne, ↓reduceIte, Int.add_zero]
        exact hv_tail r (by omega)
      · have heq : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, hlt⟩ := Fin.ext rfl
        simp only [wtAdd, wtBasis, heq, ↓reduceIte, hv_tail ⟨m, hlt⟩ (Nat.le_refl m), Int.ofNat_eq_natCast]
        omega
    rw [hneg, Int.add_zero]
    rw [applySpinTail_add_ones n hn d (m + 1) (by omega) hlt F hF (wtAdd v (wtBasis ⟨m, hlt⟩ 1)) (by
      intro r hr
      have hne : r ≠ ⟨m, hlt⟩ := by intro h; subst h; dsimp at hr; omega
      simp only [wtAdd, wtBasis, hne, ↓reduceIte, Int.add_zero]
      exact hv_tail r (by omega))]
    congr 1
    funext r
    by_cases hrm : r = ⟨m, hlt⟩
    · subst hrm
      have h1 : ¬ (m + 1 ≤ m) := by omega
      have h2 : m ≤ m := Nat.le_refl m
      simp only [h1, h2, ↓reduceIte, wtAdd, wtBasis, hv_tail ⟨m, hlt⟩ (Nat.le_refl m)]
      omega
    · have hrv : r.val ≠ m := fun h => hrm (Fin.ext h)
      have hle : (m + 1 ≤ r.val) ↔ (m ≤ r.val) := by omega
      simp [hle, wtAdd, wtBasis, hrm]

private theorem part3 (n i : Nat) (hn : 1 ≤ n) (hi : i ≤ n) :
    AltEq n (shiftChain (wtAdd (extWt n i) (rho2 n)) (spinChar n)) (extSpinRHS n i) := by
  intro F hF
  rw [spinCharAux_from_mid n (n - i) i rfl hi]
  rw [evalWtChain_applySpinTail_linear n (n - i) i rfl hi]
  rw [spinCharAux_extSpin1 n i hi i (Nat.le_refl i) _
      (evalWtChain_applySpinTail_isAltHead n (n - i) i rfl hi F hF)]
  -- Now evaluate extSpinMid1Chain n i i i under (fun u => evalWtChain F (applySpinTail n i hi [(1, u)]))
  suffices h : ∀ k, k ≤ i →
      evalWtChain (fun u => evalWtChain F (applySpinTail n i hi [(1, u)])) (extSpinMid1Chain n i i k) =
      evalWtChain F (extSpinRHSAux n k) from h i (Nat.le_refl i)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [extSpinMid1Chain, extSpinRHSAux, evalWtChain, Int.one_mul, Int.add_zero]
    rw [applySpinTail_add_ones n hn (n - i) i rfl hi F hF _ (by
      intro r hr
      simp only [extSpinMid1]
      have h1 : ¬ (r.val < 0) := by omega
      have h2 : ¬ (r.val < i) := by omega
      simp [h1, h2])]
    congr 1
    funext r
    have hr : r.val < n := r.isLt
    simp only [extSpinMid1, wtAdd, extWt, spinWt, rho2]
    by_cases hri : i ≤ r.val
    · have h1 : ¬ (r.val < 0) := by omega
      simp [hri, h1]; omega
    · have h1 : ¬ (r.val < 0) := by omega
      have h2 : r.val < i := by omega
      simp [hri, h1, h2]; omega
  | succ k ih =>
    intro hk
    simp only [extSpinMid1Chain, extSpinRHSAux, evalWtChain_append, ih (Nat.le_of_lt hk),
      evalWtChain, Int.one_mul, Int.add_zero]
    congr 1
    rw [applySpinTail_add_ones n hn (n - i) i rfl hi F hF _ (by
      intro r hr
      simp only [extSpinMid1]
      have h1 : ¬ (r.val < k + 1) := by omega
      have h2 : ¬ (r.val < i) := by omega
      simp [h1, h2])]
    congr 1
    funext r
    have hr : r.val < n := r.isLt
    simp only [extSpinMid1, wtAdd, extWt, spinWt, rho2]
    by_cases hri : i ≤ r.val
    · have h1 : ¬ (r.val < k + 1) := by omega
      simp [hri, h1]; omega
    · have h2 : r.val < i := by omega
      by_cases hrk : r.val < k + 1
      · simp [hri, h2, hrk]; omega
      · simp [hri, h2, hrk]; omega

/-! ### Part 5: Non-fundamental summands -/

private theorem part5 :
    (∀ n : Nat, 1 ≤ n →
        wtAdd (spinWt n) (spinWt n) = extWt n n ∧
        wtAdd (spinWt n) (spinWt n) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (spinWt n) (spinWt n) ≠ fundWt n k)) ∧
    (∀ (n i : Nat), 2 ≤ n → 1 ≤ i → i < n →
        wtAdd (fundWt n i) (fundWt n n) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (fundWt n i) (fundWt n n) ≠ fundWt n k)) ∧
    (∀ n : Nat, 2 ≤ n →
        wtAdd (fundWt n 1) (fundWt n 1) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (fundWt n 1) (fundWt n 1) ≠ fundWt n k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_⟩
    · funext r
      have hr : r.val < n := r.isLt
      simp [wtAdd, spinWt, extWt, hr]
    · intro h
      have h0 := congrFun h ⟨0, by omega⟩
      simp [wtAdd, spinWt, wtZero] at h0
    · intro k hk1 hkn h
      by_cases hkn_eq : k = n
      · subst hkn_eq
        have h0 := congrFun h ⟨0, by omega⟩
        simp [wtAdd, spinWt, fundWt] at h0
      · have hlast := congrFun h ⟨n - 1, by omega⟩
        have hlt : ¬ (n - 1 < k) := by omega
        simp [wtAdd, spinWt, fundWt, hkn_eq, extWt, hlt] at hlast
  · intro n i hn hi1 hin
    refine ⟨?_, ?_⟩
    · intro h
      have h0 := congrFun h ⟨0, by omega⟩
      have hine : i ≠ n := by omega
      have h0i : 0 < i := by omega
      simp [wtAdd, fundWt, hine, spinWt, extWt, h0i, wtZero] at h0
    · intro k hk1 hkn h
      have h0 := congrFun h ⟨0, by omega⟩
      have hine : i ≠ n := by omega
      have h0i : 0 < i := by omega
      have h0k : 0 < k := by omega
      by_cases hkn_eq : k = n
      · subst hkn_eq
        simp [wtAdd, fundWt, hine, spinWt, extWt, h0i] at h0
      · simp [wtAdd, fundWt, hine, spinWt, extWt, h0i, h0k, hkn_eq] at h0
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro h
      have h0 := congrFun h ⟨0, by omega⟩
      have h1ne : (1 : Nat) ≠ n := by omega
      simp [wtAdd, fundWt, h1ne, extWt, wtZero] at h0
    · intro k hk1 hkn h
      have h0 := congrFun h ⟨0, by omega⟩
      have h1ne : (1 : Nat) ≠ n := by omega
      have h0k : 0 < k := by omega
      by_cases hkn_eq : k = n
      · subst hkn_eq
        simp [wtAdd, fundWt, h1ne, extWt, spinWt] at h0
      · simp [wtAdd, fundWt, h1ne, extWt, h0k, hkn_eq] at h0

/-! ### Part 4: Exterior x Exterior (dominance and injectivity first) -/

private theorem part4_dom (n i j : Nat) (_hn : 1 ≤ n) (_hij : i ≤ j) (_hjn : j ≤ n)
    (p t : Nat) (_hp : p ≤ i) (_ht : t ≤ i - p) : IsDomWt (extExtWt n i j p t) := by
  constructor
  · intro r
    simp only [extExtWt, wtAdd, extWt]
    split <;> split <;> omega
  · intro r1 r2 hr
    simp only [extExtWt, wtAdd, extWt]
    by_cases h1 : r1.val < p <;> by_cases h2 : r2.val < p <;>
    by_cases h3 : r1.val < foldIdx n (j - i + p + 2 * t) <;>
    by_cases h4 : r2.val < foldIdx n (j - i + p + 2 * t) <;>
    simp [h1, h2, h3, h4] <;> omega

private theorem extExtWt_eval_sum (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n)
    (h : wtAdd (extWt n a) (extWt n b) = wtAdd (extWt n a') (extWt n b'))
    (ha' : a' ≤ n) (hb' : b' ≤ n) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  -- Compare min(a, b) and max(a, b) by evaluating at coordinates
  have hmin : min a b = min a' b' := by
    apply Classical.byContradiction
    intro hne
    by_cases hlt : min a b < min a' b'
    · have hm : min a b < n := by omega
      have hv := congrFun h ⟨min a b, hm⟩
      simp only [wtAdd, extWt] at hv
      have h1 : min a b < a' := by omega
      have h2 : min a b < b' := by omega
      have h3 : ¬ (min a b < a ∧ min a b < b) := by omega
      by_cases ha1 : min a b < a <;> by_cases hb1 : min a b < b <;> simp [h1, h2, ha1, hb1] at hv <;> omega
    · have hgt : min a' b' < min a b := by omega
      have hm : min a' b' < n := by omega
      have hv := congrFun h ⟨min a' b', hm⟩
      simp only [wtAdd, extWt] at hv
      have h1 : min a' b' < a := by omega
      have h2 : min a' b' < b := by omega
      by_cases ha1 : min a' b' < a' <;> by_cases hb1 : min a' b' < b' <;> simp [h1, h2, ha1, hb1] at hv <;> omega
  have hmax : max a b = max a' b' := by
    apply Classical.byContradiction
    intro hne
    by_cases hlt : max a b < max a' b'
    · have hm : max a b < n := by omega
      have hv := congrFun h ⟨max a b, hm⟩
      simp only [wtAdd, extWt] at hv
      have h1 : ¬ (max a b < a) := by omega
      have h2 : ¬ (max a b < b) := by omega
      by_cases ha1 : max a b < a' <;> by_cases hb1 : max a b < b' <;> simp [h1, h2, ha1, hb1] at hv <;> omega
    · have hgt : max a' b' < max a b := by omega
      have hm : max a' b' < n := by omega
      have hv := congrFun h ⟨max a' b', hm⟩
      simp only [wtAdd, extWt] at hv
      have h1 : ¬ (max a' b' < a') := by omega
      have h2 : ¬ (max a' b' < b') := by omega
      by_cases ha1 : max a' b' < a <;> by_cases hb1 : max a' b' < b <;> simp [h1, h2, ha1, hb1] at hv <;> omega
  omega

private theorem part4_inj (n i j : Nat) (_hn : 1 ≤ n) (hij : i ≤ j) (hjn : j ≤ n)
    (p1 t1 p2 t2 : Nat)
    (hp1 : p1 ≤ i) (ht1 : t1 ≤ i - p1) (hp2 : p2 ≤ i) (ht2 : t2 ≤ i - p2)
    (heq : extExtWt n i j p1 t1 = extExtWt n i j p2 t2) : p1 = p2 ∧ t1 = t2 := by
  let q1 := foldIdx n (j - i + p1 + 2 * t1)
  let q2 := foldIdx n (j - i + p2 + 2 * t2)
  have hq1_le : q1 ≤ n := by simp only [q1, foldIdx]; split <;> omega
  have hq2_le : q2 ≤ n := by simp only [q2, foldIdx]; split <;> omega
  have hp1_le_q1 : p1 ≤ q1 := by simp only [q1, foldIdx]; split <;> omega
  have hp2_le_q2 : p2 ≤ q2 := by simp only [q2, foldIdx]; split <;> omega
  have hpair := extExtWt_eval_sum n p1 q1 (by omega) hq1_le heq (by omega) hq2_le
  have hp_eq : p1 = p2 := by omega
  have hq_eq : q1 = q2 := by omega
  subst hp_eq
  refine ⟨rfl, ?_⟩
  simp only [q1, q2, foldIdx] at hq_eq
  -- Parity of j - i + p1 + 2*t1 is same as j - i + p1 + 2*t2, while 2n + 1 - x has opposite parity!
  split at hq_eq <;> split at hq_eq <;> omega

/-! ### Part 4: Exterior x Exterior (`AltEq`) -/

private def wPair (n p q : Nat) : Wt n :=
  wtAdd (wtAdd (extWt n p) (extWt n q)) (rho2 n)

private def singlePoly {n : Nat} (u : Wt n) : PolyChain n :=
  fun d => if d = 0 then [(1, u)] else []

private def shiftPoly {n : Nat} (v : Wt n) (P : PolyChain n) : PolyChain n :=
  fun d => shiftChain v (P d)

private theorem shiftPoly_posPolyStep {n : Nat} (v : Wt n) (r : Fin n) (P : PolyChain n) (d : Nat) :
    shiftPoly v (posPolyStep r P) d = posPolyStep r (shiftPoly v P) d := by
  cases d with
  | zero => rfl
  | succ d => simp only [shiftPoly, posPolyStep, shiftChain_append, shiftChain_comm]

private theorem shiftPoly_negPolyStep {n : Nat} (v : Wt n) (r : Fin n) (P : PolyChain n) (d : Nat) :
    shiftPoly v (negPolyStep r P) d = negPolyStep r (shiftPoly v P) d := by
  cases d with
  | zero => rfl
  | succ d => simp only [shiftPoly, negPolyStep, shiftChain_append, shiftChain_comm]

private theorem shiftPoly_onePlusTPoly {n : Nat} (v : Wt n) (P : PolyChain n) (d : Nat) :
    shiftPoly v (onePlusTPoly P) d = onePlusTPoly (shiftPoly v P) d := by
  cases d with
  | zero => rfl
  | succ d => simp only [shiftPoly, onePlusTPoly, shiftChain_append]

private theorem shiftPoly_applyPosSteps {n : Nat} (v : Wt n) (P : PolyChain n) :
    ∀ (m : Nat) (hm : m ≤ n), shiftPoly v (applyPosSteps n P m hm) = applyPosSteps n (shiftPoly v P) m hm
  | 0, _ => rfl
  | m + 1, hm => by
    funext d
    simp only [applyPosSteps, shiftPoly_posPolyStep, shiftPoly_applyPosSteps v P m (Nat.le_of_lt hm)]

private theorem shiftPoly_applyNegSteps {n : Nat} (v : Wt n) (P : PolyChain n) :
    ∀ (m : Nat) (hm : m ≤ n), shiftPoly v (applyNegSteps n P m hm) = applyNegSteps n (shiftPoly v P) m hm
  | 0, _ => rfl
  | m + 1, hm => by
    funext d
    simp only [applyNegSteps, shiftPoly_negPolyStep, shiftPoly_applyNegSteps v P m (Nat.le_of_lt hm)]

private theorem shiftChain_extChar {n : Nat} (u : Wt n) (i : Nat) :
    shiftChain u (extChar n i) =
    onePlusTPoly (applyNegSteps n (applyPosSteps n (singlePoly u) n (Nat.le_refl n)) n (Nat.le_refl n)) i := by
  have h0 : shiftPoly u (fun d => if d = 0 then [(1, wtZero n)] else []) = singlePoly u := by
    funext d
    cases d with
    | zero => simp [shiftPoly, singlePoly, shiftChain_cons, shiftChain_nil, wtAdd_zero_left]
    | succ d => simp [shiftPoly, singlePoly, shiftChain_nil]
  change shiftPoly u (extPoly n) i = _
  simp only [extPoly, shiftPoly_onePlusTPoly, shiftPoly_applyNegSteps, shiftPoly_applyPosSteps, h0]

/-! #### Stage 1: `applyPosSteps` on `singlePoly (wtAdd (extWt n j) (rho2 n))` -/

private def posHeadPoly (n j m : Nat) : PolyChain n :=
  fun d => if d ≤ m then [(1, wPair n d j)] else []

private theorem wPair_add_pos_first {n j m : Nat} (hm : m < j) (hmn : m < n) :
    wtAdd (wPair n m j) (wtBasis ⟨m, hmn⟩ 2) = wPair n (m + 1) j := by
  funext r
  simp only [wtAdd, wPair, extWt, wtBasis]
  by_cases hr : r = ⟨m, hmn⟩
  · subst hr
    have h1 : ¬ (m < m) := by omega
    have h2 : m < m + 1 := by omega
    simp [h1, h2]; omega
  · have hrv : r.val ≠ m := fun h => hr (Fin.ext h)
    have hlt : (r.val < m + 1) ↔ (r.val < m) := by omega
    simp [hr, hlt]

private theorem wPair_add_pos_first_vanish {n j m d : Nat} (hm : m < j) (hmn : m < n) (hd : d < m)
    (F : Wt n → Int) (hF : IsAltHead n (m + 1) F) :
    F (wtAdd (wPair n d j) (wtBasis ⟨m, hmn⟩ 2)) = 0 := by
  apply isAltHead_eq_adj hF (m - 1) (by omega) (by omega)
  simp only [wtAdd, wPair, extWt, rho2, wtBasis, Int.ofNat_eq_natCast]
  have h1 : ¬ (m - 1 < d) := by omega
  have h2 : m - 1 < j := by omega
  have h3 : (⟨m - 1, by omega⟩ : Fin n) ≠ ⟨m, hmn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h4 : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, hmn⟩ := Fin.ext (by dsimp; omega)
  have h5 : ¬ (m - 1 + 1 < d) := by omega
  have h6 : m - 1 + 1 < j := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  omega

private theorem applyPosSteps_head (n j : Nat) (hj : j ≤ n) :
    ∀ (m : Nat) (hm : m ≤ j) (d : Nat) (F : Wt n → Int), IsAltHead n m F →
      evalWtChain F (applyPosSteps n (singlePoly (wtAdd (extWt n j) (rho2 n))) m (Nat.le_trans hm hj) d) =
      evalWtChain F (posHeadPoly n j m d)
  | 0, _, d, F, _ => by
    cases d with
    | zero =>
      have h0 : wtAdd (extWt n j) (rho2 n) = wPair n 0 j := by
        funext r
        simp only [wPair, wtAdd, extWt]
        have : ¬ (r.val < 0) := by omega
        simp [this]
      simp [applyPosSteps, singlePoly, posHeadPoly, h0]
    | succ d => simp [applyPosSteps, singlePoly, posHeadPoly]
  | m + 1, hm, d, F, hF => by
    have hmn : m < n := Nat.lt_of_lt_of_le hm hj
    cases d with
    | zero =>
      simp only [applyPosSteps, posPolyStep]
      have hF' : IsAltHead n m F := fun k hk hkn u => hF k (Nat.lt_succ_of_lt hk) hkn u
      rw [applyPosSteps_head n j hj m (Nat.le_of_lt hm) 0 F hF']
      simp [posHeadPoly]
    | succ d =>
      simp only [applyPosSteps, posPolyStep, evalWtChain_append, evalWtChain_shiftChain]
      have hF1 : IsAltHead n m F := fun k hk hkn u => hF k (Nat.lt_succ_of_lt hk) hkn u
      have hF2 := isAltHead_shift_ge hF ⟨m, hmn⟩ (Nat.le_refl m) 2
      rw [applyPosSteps_head n j hj m (Nat.le_of_lt hm) (d + 1) F hF1,
          applyPosSteps_head n j hj m (Nat.le_of_lt hm) d _ hF2]
      simp only [posHeadPoly]
      by_cases hdm : d + 1 ≤ m
      · have hdm' : d < m := by omega
        have hdm1 : d + 1 ≤ m + 1 := by omega
        have hdle : d ≤ m := by omega
        simp only [hdm, hdm1, hdle, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero]
        rw [wPair_add_pos_first_vanish hm hmn hdm' F hF]
        omega
      · by_cases hdeq : d = m
        · subst d
          have h1 : ¬ (m + 1 ≤ m) := by omega
          have h2 : m ≤ m := Nat.le_refl m
          have h3 : m + 1 ≤ m + 1 := Nat.le_refl (m + 1)
          rw [if_neg h1, if_pos h2, if_pos h3]
          simp only [evalWtChain, Int.one_mul, Int.add_zero, Int.zero_add, wPair_add_pos_first hm hmn]
        · have h1 : ¬ (d + 1 ≤ m) := by omega
          have h2 : ¬ (d ≤ m) := by omega
          have h3 : ¬ (d + 1 ≤ m + 1) := by omega
          rw [if_neg h1, if_neg h2, if_neg h3]; rfl

private def posFullPolyAux (n j m d : Nat) : Nat → WtChain n
  | 0 => if d ≤ m - j then [(1, wPair n 0 (j + d))] else []
  | p + 1 =>
    posFullPolyAux n j m d p ++
    (if p + 1 ≤ d ∧ d - (p + 1) ≤ m - j then [(1, wPair n (p + 1) (j + (d - (p + 1))))] else [])

private def posFullPoly (n j m : Nat) : PolyChain n :=
  fun d => posFullPolyAux n j m d j

private theorem posFullPoly_eq_head (n j : Nat) (d : Nat) (F : Wt n → Int) :
    evalWtChain F (posFullPoly n j j d) = evalWtChain F (posHeadPoly n j j d) := by
  suffices h : ∀ k, k ≤ j →
      evalWtChain F (posFullPolyAux n j j d k) =
      if d ≤ k then F (wPair n d j) else 0 by
    have h1 := h j (Nat.le_refl j)
    simp only [posFullPoly, posHeadPoly, h1]
    split <;> simp [evalWtChain]
  intro k
  induction k with
  | zero =>
    intro _
    simp only [posFullPolyAux, Nat.sub_self]
    by_cases hd : d = 0
    · subst hd; simp [evalWtChain]
    · have : ¬ (d ≤ 0) := by omega
      simp [this, evalWtChain]
  | succ k ih =>
    intro hk
    simp only [posFullPolyAux, evalWtChain_append, ih (Nat.le_of_lt hk), Nat.sub_self]
    by_cases hdk : d ≤ k
    · have h1 : ¬ (k + 1 ≤ d) := by omega
      have h2 : d ≤ k + 1 := by omega
      simp [hdk, h1, h2, evalWtChain]
    · by_cases hdeq : d = k + 1
      · subst hdeq
        have h1 : k + 1 ≤ k + 1 ∧ (k + 1) - (k + 1) ≤ 0 := by omega
        have h2 : k + 1 ≤ k + 1 := Nat.le_refl (k + 1)
        simp [hdk, h1, h2, evalWtChain]
      · have h1 : ¬ (k + 1 ≤ d ∧ d - (k + 1) ≤ 0) := by omega
        have h2 : ¬ (d ≤ k + 1) := by omega
        rw [if_neg hdk, if_neg h1, if_neg h2]; simp [evalWtChain]

private theorem wPair_add_pos_second {n p m : Nat} (hp : p ≤ m) (hmn : m < n) :
    wtAdd (wPair n p m) (wtBasis ⟨m, hmn⟩ 2) = wPair n p (m + 1) := by
  funext r
  simp only [wtAdd, wPair, extWt, wtBasis]
  by_cases hr : r = ⟨m, hmn⟩
  · subst hr
    have h1 : ¬ (m < m) := by omega
    have h2 : m < m + 1 := by omega
    simp [h1, h2]; omega
  · have hrv : r.val ≠ m := fun h => hr (Fin.ext h)
    have hlt : (r.val < m + 1) ↔ (r.val < m) := by omega
    simp [hr, hlt]

private theorem wPair_add_pos_second_vanish {n p q m : Nat} (hp : p ≤ q) (hq : q < m) (hmn : m < n)
    (F : Wt n → Int) (hF : IsAltHead n (m + 1) F) :
    F (wtAdd (wPair n p q) (wtBasis ⟨m, hmn⟩ 2)) = 0 := by
  apply isAltHead_eq_adj hF (m - 1) (by omega) (by omega)
  simp only [wtAdd, wPair, extWt, rho2, wtBasis, Int.ofNat_eq_natCast]
  have h1 : ¬ (m - 1 < p) := by omega
  have h2 : ¬ (m - 1 < q) := by omega
  have h3 : (⟨m - 1, by omega⟩ : Fin n) ≠ ⟨m, hmn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h4 : (⟨m - 1 + 1, by omega⟩ : Fin n) = ⟨m, hmn⟩ := Fin.ext (by dsimp; omega)
  have h5 : ¬ (m - 1 + 1 < p) := by omega
  have h6 : ¬ (m - 1 + 1 < q) := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  omega

private theorem posFullPoly_step (n j m : Nat) (hjm : j ≤ m) (hmn : m < n) (d : Nat)
    (F : Wt n → Int) (hF : IsAltHead n (m + 1) F) :
    evalWtChain F (posPolyStep ⟨m, hmn⟩ (posFullPoly n j m) d) =
    evalWtChain F (posFullPoly n j (m + 1) d) := by
  cases d with
  | zero =>
    simp only [posPolyStep, posFullPoly]
    suffices h : ∀ k, evalWtChain F (posFullPolyAux n j m 0 k) = evalWtChain F (posFullPolyAux n j (m + 1) 0 k) from h j
    intro k
    induction k with
    | zero => simp [posFullPolyAux]
    | succ k ih => simp [posFullPolyAux, evalWtChain_append, ih]
  | succ d =>
    simp only [posPolyStep, posFullPoly, evalWtChain_append, evalWtChain_shiftChain]
    suffices h : ∀ k, k ≤ j →
        evalWtChain F (posFullPolyAux n j m (d + 1) k) +
        evalWtChain (fun u => F (wtAdd u (wtBasis ⟨m, hmn⟩ 2))) (posFullPolyAux n j m d k) =
        evalWtChain F (posFullPolyAux n j (m + 1) (d + 1) k) from h j (Nat.le_refl j)
    intro k
    induction k with
    | zero =>
      intro _
      simp only [posFullPolyAux]
      by_cases h1 : d + 1 ≤ m - j
      · have h2 : d < m - j := by omega
        have h3 : d ≤ m - j := by omega
        have h4 : d + 1 ≤ m + 1 - j := by omega
        simp only [h1, h3, h4, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero]
        rw [wPair_add_pos_second_vanish (Nat.zero_le (j + d)) (by omega) hmn F hF]
        omega
      · by_cases h2 : d = m - j
        · have h3 : d ≤ m - j := by omega
          have h4 : d + 1 ≤ m + 1 - j := by omega
          have h5 : j + d = m := by omega
          have h6 : j + (d + 1) = m + 1 := by omega
          simp only [h1, h3, h4, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero, Int.zero_add,
            h5, h6, wPair_add_pos_second (Nat.zero_le m) hmn]
        · have h3 : ¬ (d ≤ m - j) := by omega
          have h4 : ¬ (d + 1 ≤ m + 1 - j) := by omega
          simp [h1, h3, h4, evalWtChain]
    | succ k ih =>
      intro hk
      simp only [posFullPolyAux, evalWtChain_append]
      have hrec := ih (Nat.le_of_lt hk)
      -- Compare the (k + 1) term
      have hterm :
          evalWtChain F (if k + 1 ≤ d + 1 ∧ d + 1 - (k + 1) ≤ m - j then [(1, wPair n (k + 1) (j + (d + 1 - (k + 1))))] else []) +
          evalWtChain (fun u => F (wtAdd u (wtBasis ⟨m, hmn⟩ 2)))
            (if k + 1 ≤ d ∧ d - (k + 1) ≤ m - j then [(1, wPair n (k + 1) (j + (d - (k + 1))))] else []) =
          evalWtChain F (if k + 1 ≤ d + 1 ∧ d + 1 - (k + 1) ≤ m + 1 - j then [(1, wPair n (k + 1) (j + (d + 1 - (k + 1))))] else []) := by
        by_cases h1 : k + 1 ≤ d + 1 ∧ d + 1 - (k + 1) ≤ m - j
        · have h4 : k + 1 ≤ d + 1 ∧ d + 1 - (k + 1) ≤ m + 1 - j := by omega
          by_cases h2 : k + 1 ≤ d ∧ d - (k + 1) ≤ m - j
          · rw [if_pos h1, if_pos h2, if_pos h4]
            simp only [evalWtChain, Int.one_mul, Int.add_zero]
            rw [wPair_add_pos_second_vanish (by omega) (by omega) hmn F hF]
            omega
          · rw [if_pos h1, if_neg h2, if_pos h4]
            simp only [evalWtChain]; omega
        · by_cases h2 : k + 1 ≤ d ∧ d - (k + 1) ≤ m - j
          · have h4 : k + 1 ≤ d + 1 ∧ d + 1 - (k + 1) ≤ m + 1 - j := by omega
            have h5 : j + (d - (k + 1)) = m := by omega
            have h6 : j + (d + 1 - (k + 1)) = m + 1 := by omega
            rw [if_neg h1, if_pos h2, if_pos h4]
            simp only [evalWtChain, Int.one_mul, Int.add_zero, Int.zero_add, h5, h6]
            rw [wPair_add_pos_second (by omega) hmn]
          · have h4 : ¬ (k + 1 ≤ d + 1 ∧ d + 1 - (k + 1) ≤ m + 1 - j) := by omega
            rw [if_neg h1, if_neg h2, if_neg h4]; simp [evalWtChain]
      omega

private theorem applyPosSteps_full (n j : Nat) (hj : j ≤ n) :
    ∀ (m : Nat) (hjm : j ≤ m) (hmn : m ≤ n) (d : Nat) (F : Wt n → Int), IsAltHead n m F →
      evalWtChain F (applyPosSteps n (singlePoly (wtAdd (extWt n j) (rho2 n))) m hmn d) =
      evalWtChain F (posFullPoly n j m d)
  | m, hjm, hmn, d, F, hF => by
    by_cases heq : m = j
    · subst m
      rw [applyPosSteps_head n j hj j (Nat.le_refl j) d F hF, ← posFullPoly_eq_head n j d F]
    · have hgt : j < m := by omega
      cases m with
      | zero => omega
      | succ m' =>
        have hjm' : j ≤ m' := by omega
        have hm'n : m' < n := by omega
        cases d with
        | zero =>
          simp only [applyPosSteps, posPolyStep]
          have hF' : IsAltHead n m' F := fun k hk hkn u => hF k (Nat.lt_succ_of_lt hk) hkn u
          rw [applyPosSteps_full n j hj m' hjm' (Nat.le_of_lt hm'n) 0 F hF']
          exact posFullPoly_step n j m' hjm' hm'n 0 F hF
        | succ d =>
          simp only [applyPosSteps, posPolyStep, evalWtChain_append, evalWtChain_shiftChain]
          have hF1 : IsAltHead n m' F := fun k hk hkn u => hF k (Nat.lt_succ_of_lt hk) hkn u
          have hF2 := isAltHead_shift_ge hF ⟨m', hm'n⟩ (Nat.le_refl m') 2
          rw [applyPosSteps_full n j hj m' hjm' (Nat.le_of_lt hm'n) (d + 1) F hF1,
              applyPosSteps_full n j hj m' hjm' (Nat.le_of_lt hm'n) d _ hF2,
              ← evalWtChain_shiftChain, ← evalWtChain_append]
          exact posFullPoly_step n j m' hjm' hm'n (d + 1) F hF

/-! #### Stage 2: Linearity and `IsAltHead n n` invariance of `applyNegSteps` -/

private def sumNat (k : Nat) (f : Nat → Int) : Int :=
  match k with
  | 0 => f 0
  | k + 1 => sumNat k f + f (k + 1)

private theorem sumNat_ext {k : Nat} {f g : Nat → Int} (h : ∀ i, i ≤ k → f i = g i) :
    sumNat k f = sumNat k g := by
  induction k with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumNat, ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (k + 1) (Nat.le_refl (k + 1))]

private theorem sumNat_add {k : Nat} (f g : Nat → Int) :
    sumNat k (fun i => f i + g i) = sumNat k f + sumNat k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

private theorem sumNat_zero {k : Nat} : sumNat k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumNat, ih]

private theorem sumNat_mul_left {k : Nat} (a : Int) (f : Nat → Int) :
    sumNat k (fun i => a * f i) = a * sumNat k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih, Int.mul_add]

private theorem sumNat_swap {k1 k2 : Nat} (f : Nat → Nat → Int) :
    sumNat k1 (fun i => sumNat k2 (fun j => f i j)) =
    sumNat k2 (fun j => sumNat k1 (fun i => f i j)) := by
  induction k1 with
  | zero => rfl
  | succ k1 ih =>
    simp only [sumNat, ih, ← sumNat_add]

private theorem evalWtChain_applyNegSteps_linear (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n) (P : PolyChain n) (d : Nat) (F : Wt n → Int),
      evalWtChain F (applyNegSteps n P m hm d) =
      sumNat d (fun d1 =>
        evalWtChain (fun u => evalWtChain F (applyNegSteps n (singlePoly u) m hm (d - d1))) (P d1))
  | 0, _, P, d, F => by
    simp only [applyNegSteps]
    suffices h : ∀ k, k ≤ d →
        sumNat k (fun d1 => evalWtChain (fun u => evalWtChain F (singlePoly u (d - d1))) (P d1)) =
        if k = d then evalWtChain F (P d) else 0 by
      have h1 := h d (Nat.le_refl d)
      simp at h1
      exact h1.symm
    intro k
    induction k with
    | zero =>
      intro _
      simp only [sumNat, Nat.sub_zero]
      by_cases hd : 0 = d
      · subst hd
        simp only [singlePoly, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero]
      · have hd' : d ≠ 0 := fun h => hd h.symm
        simp only [singlePoly, hd', ↓reduceIte, evalWtChain, hd]
        clear hd hd'
        induction (P 0) with
        | nil => rfl
        | cons x xs ih => cases x with | mk a u => simp [evalWtChain, ih]
    | succ k ih =>
      intro hk
      simp only [sumNat, ih (Nat.le_of_lt hk)]
      have hne : k ≠ d := by omega
      simp only [hne, ↓reduceIte, Int.zero_add]
      by_cases hkd : k + 1 = d
      · subst hkd
        simp only [Nat.sub_self, singlePoly, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero]
      · have hsub : d - (k + 1) ≠ 0 := by omega
        simp only [singlePoly, hsub, ↓reduceIte, evalWtChain, hkd]
        clear hne hkd hsub hk
        induction (P (k + 1)) with
        | nil => rfl
        | cons x xs ih2 => cases x with | mk a u => simp [evalWtChain, ih2]
  | m + 1, hm, P, d, F => by
    let r : Fin n := ⟨n - (m + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩
    cases d with
    | zero =>
      simp only [applyNegSteps, negPolyStep, sumNat, Nat.sub_zero]
      have h1 := evalWtChain_applyNegSteps_linear n m (Nat.le_of_lt hm) P 0 F
      simp only [sumNat, Nat.sub_zero] at h1
      exact h1
    | succ d =>
      simp only [applyNegSteps, negPolyStep, evalWtChain_append, evalWtChain_shiftChain]
      rw [evalWtChain_applyNegSteps_linear n m (Nat.le_of_lt hm) P (d + 1) F,
          evalWtChain_applyNegSteps_linear n m (Nat.le_of_lt hm) P d (fun u => F (wtAdd u (wtBasis r (-2))))]
      simp only [sumNat, Nat.sub_self]
      have hadd : sumNat d (fun d1 =>
          evalWtChain (fun u => evalWtChain F (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) (d + 1 - d1))) (P d1)) +
          sumNat d (fun d1 =>
          evalWtChain (fun u => evalWtChain (fun v => F (wtAdd v (wtBasis r (-2)))) (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) (d - d1))) (P d1)) =
          sumNat d (fun d1 =>
          evalWtChain (fun u =>
            evalWtChain F (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) (d + 1 - d1)) +
            evalWtChain (fun v => F (wtAdd v (wtBasis r (-2)))) (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) (d - d1))) (P d1)) := by
        rw [← sumNat_add]
        apply sumNat_ext
        intro d1 _
        induction (P d1) with
        | nil => simp [evalWtChain]
        | cons x xs ih =>
          cases x with
          | mk a u =>
            simp only [evalWtChain, ih, Int.mul_add]
            omega
      have hstep : sumNat d (fun d1 =>
          evalWtChain (fun u =>
            evalWtChain F (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) (d + 1 - d1)) +
            evalWtChain (fun v => F (wtAdd v (wtBasis r (-2)))) (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) (d - d1))) (P d1)) =
          sumNat d (fun d1 =>
          evalWtChain (fun u =>
            evalWtChain F (negPolyStep r (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm)) (d + 1 - d1))) (P d1)) := by
        apply sumNat_ext
        intro d1 hd1
        have hsub : d + 1 - d1 = (d - d1) + 1 := by omega
        simp only [hsub, negPolyStep, evalWtChain_append, evalWtChain_shiftChain]
      have hcomb : sumNat d (fun d1 =>
          evalWtChain (fun u => evalWtChain F (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) (d + 1 - d1))) (P d1)) +
          evalWtChain (fun u => evalWtChain F (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) 0)) (P (d + 1)) +
          sumNat d (fun d1 =>
          evalWtChain (fun u => evalWtChain (fun v => F (wtAdd v (wtBasis r (-2)))) (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) (d - d1))) (P d1)) =
          sumNat d (fun d1 =>
          evalWtChain (fun u => evalWtChain F (negPolyStep r (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm)) (d + 1 - d1))) (P d1)) +
          evalWtChain (fun u => evalWtChain F (applyNegSteps n (singlePoly u) m (Nat.le_of_lt hm) 0)) (P (d + 1)) := by
        rw [Int.add_right_comm, hadd, hstep]
      exact hcomb

private def swapChain {n : Nat} (k : Nat) (hkn : k + 1 < n) (c : WtChain n) : WtChain n :=
  c.map (fun t => (t.1, swapAdj k hkn t.2))

private def swapPoly {n : Nat} (k : Nat) (hkn : k + 1 < n) (P : PolyChain n) : PolyChain n :=
  fun d => swapChain k hkn (P d)

private theorem evalWtChain_swapChain {n : Nat} (k : Nat) (hkn : k + 1 < n) (F : Wt n → Int)
    (hF : ∀ u, F (swapAdj k hkn u) = -F u) (c : WtChain n) :
    evalWtChain F (swapChain k hkn c) = -evalWtChain F c := by
  induction c with
  | nil => simp [swapChain, evalWtChain]
  | cons x xs ih =>
    cases x with
    | mk a u =>
      change a * F (swapAdj k hkn u) + evalWtChain F (swapChain k hkn xs) = -(a * F u + evalWtChain F xs)
      rw [hF u, ih, Int.mul_neg]
      omega

private theorem swapChain_append {n : Nat} (k : Nat) (hkn : k + 1 < n) (c1 c2 : WtChain n) :
    swapChain k hkn (c1 ++ c2) = swapChain k hkn c1 ++ swapChain k hkn c2 := by
  simp [swapChain, List.map_append]

private theorem swapChain_shift_ne {n : Nat} (k : Nat) (hkn : k + 1 < n) (r : Fin n)
    (hr1 : r.val ≠ k) (hr2 : r.val ≠ k + 1) (c : Int) (ch : WtChain n) :
    swapChain k hkn (shiftChain (wtBasis r c) ch) = shiftChain (wtBasis r c) (swapChain k hkn ch) := by
  induction ch with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a u =>
      simp only [swapChain, shiftChain, List.map_cons]
      rw [← swapAdj_wtAdd_basis_ne k hkn r hr1 hr2 c u]
      exact congrArg (List.cons (a, wtAdd (swapAdj k hkn u) (wtBasis r c))) ih

private theorem swapAdj_wtAdd_basis_k {n : Nat} (k : Nat) (hkn : k + 1 < n) (c : Int) (u : Wt n) :
    swapAdj k hkn (wtAdd u (wtBasis ⟨k, Nat.lt_of_succ_lt hkn⟩ c)) =
    wtAdd (swapAdj k hkn u) (wtBasis ⟨k + 1, hkn⟩ c) := by
  funext i
  simp only [swapAdj, wtAdd, wtBasis]
  have h1 : (⟨k + 1, hkn⟩ : Fin n) ≠ ⟨k, Nat.lt_of_succ_lt hkn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  split
  · rename_i hi
    have h2 : i ≠ ⟨k + 1, hkn⟩ := by intro h; rw [h] at hi; dsimp at hi; omega
    simp [h1, h2]
  · split
    · rename_i hi1 hi2
      have h2 : i = ⟨k + 1, hkn⟩ := Fin.ext hi2
      simp [h2]
    · rename_i hi1 hi2
      have h2 : i ≠ ⟨k, Nat.lt_of_succ_lt hkn⟩ := fun h => hi1 (congrArg Fin.val h)
      have h3 : i ≠ ⟨k + 1, hkn⟩ := fun h => hi2 (congrArg Fin.val h)
      simp [h2, h3]

private theorem swapAdj_wtAdd_basis_k1 {n : Nat} (k : Nat) (hkn : k + 1 < n) (c : Int) (u : Wt n) :
    swapAdj k hkn (wtAdd u (wtBasis ⟨k + 1, hkn⟩ c)) =
    wtAdd (swapAdj k hkn u) (wtBasis ⟨k, Nat.lt_of_succ_lt hkn⟩ c) := by
  funext i
  simp only [swapAdj, wtAdd, wtBasis]
  have h1 : (⟨k, Nat.lt_of_succ_lt hkn⟩ : Fin n) ≠ ⟨k + 1, hkn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  split
  · rename_i hi
    have h2 : i = ⟨k, Nat.lt_of_succ_lt hkn⟩ := Fin.ext hi
    simp [h2]
  · split
    · rename_i hi1 hi2
      have h2 : i ≠ ⟨k, Nat.lt_of_succ_lt hkn⟩ := by intro h; rw [h] at hi2; dsimp at hi2; omega
      simp [h1, h2]
    · rename_i hi1 hi2
      have h2 : i ≠ ⟨k, Nat.lt_of_succ_lt hkn⟩ := fun h => hi1 (congrArg Fin.val h)
      have h3 : i ≠ ⟨k + 1, hkn⟩ := fun h => hi2 (congrArg Fin.val h)
      simp [h2, h3]

private theorem swapChain_shift_k {n : Nat} (k : Nat) (hkn : k + 1 < n) (c : Int) (ch : WtChain n) :
    swapChain k hkn (shiftChain (wtBasis ⟨k, Nat.lt_of_succ_lt hkn⟩ c) ch) =
    shiftChain (wtBasis ⟨k + 1, hkn⟩ c) (swapChain k hkn ch) := by
  induction ch with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a u =>
      simp only [swapChain, shiftChain, List.map_cons]
      rw [swapAdj_wtAdd_basis_k]
      exact congrArg (List.cons (a, wtAdd (swapAdj k hkn u) (wtBasis ⟨k + 1, hkn⟩ c))) ih

private theorem swapChain_shift_k1 {n : Nat} (k : Nat) (hkn : k + 1 < n) (c : Int) (ch : WtChain n) :
    swapChain k hkn (shiftChain (wtBasis ⟨k + 1, hkn⟩ c) ch) =
    shiftChain (wtBasis ⟨k, Nat.lt_of_succ_lt hkn⟩ c) (swapChain k hkn ch) := by
  induction ch with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk a u =>
      simp only [swapChain, shiftChain, List.map_cons]
      rw [swapAdj_wtAdd_basis_k1]
      exact congrArg (List.cons (a, wtAdd (swapAdj k hkn u) (wtBasis ⟨k, Nat.lt_of_succ_lt hkn⟩ c))) ih

private theorem evalWtChain_negPolyStep_swap_pair {n : Nat} (k : Nat) (hkn : k + 1 < n)
    (P : PolyChain n) (d : Nat) (F : Wt n → Int) :
    evalWtChain F (swapPoly k hkn (negPolyStep ⟨k, Nat.lt_of_succ_lt hkn⟩ (negPolyStep ⟨k + 1, hkn⟩ P)) d) =
    evalWtChain F (negPolyStep ⟨k, Nat.lt_of_succ_lt hkn⟩ (negPolyStep ⟨k + 1, hkn⟩ (swapPoly k hkn P)) d) := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero =>
      simp only [swapPoly, negPolyStep, swapChain_append, swapChain_shift_k, swapChain_shift_k1,
        evalWtChain_append]
      omega
    | succ d =>
      simp only [swapPoly, negPolyStep, swapChain_append, swapChain_shift_k, swapChain_shift_k1,
        shiftChain_append, evalWtChain_append, shiftChain_comm]
      omega

private theorem evalWtChain_applyNegSteps_swap {n : Nat} (k : Nat) (hkn : k + 1 < n)
    (P : PolyChain n) (F : Wt n → Int) :
    ∀ (m : Nat) (hm : m ≤ n), (n - m ≤ k ∨ k + 1 < n - m) → ∀ d,
      evalWtChain F (swapPoly k hkn (applyNegSteps n P m hm) d) =
      evalWtChain F (applyNegSteps n (swapPoly k hkn P) m hm d)
  | 0, _, _, d => rfl
  | m + 1, hm, hcond, d => by
    let r : Fin n := ⟨n - (m + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩
    by_cases hgt : k + 1 < n - (m + 1)
    · -- r.val > k + 1
      have hih := evalWtChain_applyNegSteps_swap k hkn P F m (Nat.le_of_lt hm) (Or.inr (by omega))
      cases d with
      | zero => exact hih 0
      | succ d =>
        simp only [swapPoly, applyNegSteps, negPolyStep, swapChain_append, evalWtChain_append]
        have hr1 : r.val ≠ k := by dsimp [r]; omega
        have hr2 : r.val ≠ k + 1 := by dsimp [r]; omega
        rw [swapChain_shift_ne k hkn r hr1 hr2, evalWtChain_shiftChain, evalWtChain_shiftChain]
        have hih2 := evalWtChain_applyNegSteps_swap k hkn P (fun u => F (wtAdd u (wtBasis r (-2)))) m (Nat.le_of_lt hm) (Or.inr (by omega)) d
        simp only [swapPoly] at hih hih2
        rw [hih (d + 1), hih2]
    · by_cases hlt : n - (m + 1) < k
      · -- r.val < k
        have hih := evalWtChain_applyNegSteps_swap k hkn P F m (Nat.le_of_lt hm) (Or.inl (by omega))
        cases d with
        | zero => exact hih 0
        | succ d =>
          simp only [swapPoly, applyNegSteps, negPolyStep, swapChain_append, evalWtChain_append]
          have hr1 : r.val ≠ k := by dsimp [r]; omega
          have hr2 : r.val ≠ k + 1 := by dsimp [r]; omega
          rw [swapChain_shift_ne k hkn r hr1 hr2, evalWtChain_shiftChain, evalWtChain_shiftChain]
          have hih2 := evalWtChain_applyNegSteps_swap k hkn P (fun u => F (wtAdd u (wtBasis r (-2)))) m (Nat.le_of_lt hm) (Or.inl (by omega)) d
          simp only [swapPoly] at hih hih2
          rw [hih (d + 1), hih2]
      · -- n - (m + 1) = k! So m ≥ 1 and n - m = k + 1, n - (m - 1) = k + 2 > k + 1
        have heq_k : n - (m + 1) = k := by omega
        cases m with
        | zero => omega
        | succ m' =>
          have heq_k1 : n - (m' + 1) = k + 1 := by omega
          have hr1 : (⟨n - (m' + 1 + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le (m' + 1)) hm) (Nat.succ_pos (m' + 1))⟩ : Fin n) =
              ⟨k, Nat.lt_of_succ_lt hkn⟩ := Fin.ext heq_k
          have hr2 : (⟨n - (m' + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m') (Nat.le_of_lt hm)) (Nat.succ_pos m')⟩ : Fin n) =
              ⟨k + 1, hkn⟩ := Fin.ext heq_k1
          simp only [applyNegSteps, hr1, hr2]
          rw [evalWtChain_negPolyStep_swap_pair k hkn]
          -- Now apply IH on m' (where n - m' = k + 2 > k + 1)
          have hih := fun G d' => evalWtChain_applyNegSteps_swap k hkn P G m' (Nat.le_of_lt (Nat.le_of_lt hm)) (Or.inr (by omega)) d'
          cases d with
          | zero => exact hih F 0
          | succ d =>
            cases d with
            | zero =>
              simp only [negPolyStep, evalWtChain_append, evalWtChain_shiftChain]
              rw [hih F 1, hih _ 0, hih _ 0]
            | succ d =>
              simp only [negPolyStep, evalWtChain_append, evalWtChain_shiftChain, shiftChain_append]
              rw [hih F (d + 2), hih _ (d + 1), hih _ (d + 1), hih _ d]

private theorem applyNegSteps_isAltHead (n : Nat) (F : Wt n → Int) (hF : IsWeylAlt n F) (d : Nat) :
    IsAltHead n n (fun u => evalWtChain F (applyNegSteps n (singlePoly u) n (Nat.le_refl n) d)) := by
  intro k _ hkn u
  have hswap_single : singlePoly (swapAdj k hkn u) = swapPoly k hkn (singlePoly u) := by
    funext d'
    cases d' with
    | zero => simp [singlePoly, swapPoly, swapChain]
    | succ d' => simp [singlePoly, swapPoly, swapChain]
  dsimp only
  rw [hswap_single]
  have h1 := evalWtChain_applyNegSteps_swap k hkn (singlePoly u) F n (Nat.le_refl n) (Or.inl (by omega)) d
  rw [← h1]
  exact evalWtChain_swapChain k hkn F (hF.1 k hkn) _

/-! #### Stage 3: `applyNegSteps` on `singlePoly (wPair n p q)` for `0 ≤ p ≤ q ≤ n` -/

private def negMidPoly (n p q s d : Nat) : WtChain n :=
  if s < p then
    -- sum over b ≤ q - p, c ≤ p - s with b + c = d of wPair n (p - c) (q - b)
    (List.range (q - p + 1)).flatMap (fun b =>
      if b ≤ d ∧ d - b ≤ p - s then [(1, wPair n (p - (d - b)) (q - b))] else [])
  else if s < q then
    if d ≤ q - s then [(1, wPair n p (q - d))] else []
  else
    if d = 0 then [(1, wPair n p q)] else []

private theorem evalWtChain_flatMap {n : Nat} {α : Type} (F : Wt n → Int) (l : List α) (f : α → WtChain n) :
    evalWtChain F (l.flatMap f) = (l.map (fun x => evalWtChain F (f x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, evalWtChain_append, List.map_cons, List.sum_cons, ih]

private theorem list_sum_int_ext {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem list_sum_int_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem wPair_sub_neg_q {n p q : Nat} (hp : p < q) (hqn : q ≤ n) :
    wtAdd (wPair n p q) (wtBasis ⟨q - 1, by omega⟩ (-2)) = wPair n p (q - 1) := by
  funext r
  simp only [wtAdd, wPair, extWt, wtBasis]
  by_cases hr : r = ⟨q - 1, by omega⟩
  · subst hr
    have h1 : q - 1 < q := by omega
    have h2 : ¬ (q - 1 < q - 1) := by omega
    simp [h1, h2]; omega
  · have hrv : r.val ≠ q - 1 := fun h => hr (Fin.ext h)
    have hlt : (r.val < q - 1) ↔ (r.val < q) := by omega
    simp [hr, hlt]

private theorem wPair_sub_neg_p {n p q : Nat} (hp0 : 0 < p) (hpq : p ≤ q) (hqn : q ≤ n) :
    wtAdd (wPair n p q) (wtBasis ⟨p - 1, by omega⟩ (-2)) = wPair n (p - 1) q := by
  funext r
  simp only [wtAdd, wPair, extWt, wtBasis]
  by_cases hr : r = ⟨p - 1, by omega⟩
  · subst hr
    have h1 : p - 1 < p := by omega
    have h2 : ¬ (p - 1 < p - 1) := by omega
    simp [h1, h2]; omega
  · have hrv : r.val ≠ p - 1 := fun h => hr (Fin.ext h)
    have hlt : (r.val < p - 1) ↔ (r.val < p) := by omega
    simp [hr, hlt]

private theorem wPair_sub_neg_vanish {n p q r s : Nat} (hpq : p ≤ q) (hqn : q ≤ n)
    (hsr : s ≤ r) (hrn : r + 1 < n)
    (hne1 : r + 1 ≠ q) (hne2 : r + 1 ≠ p)
    (F : Wt n → Int) (hF : IsAltTail n s F) :
    F (wtAdd (wPair n p q) (wtBasis ⟨r, Nat.lt_of_succ_lt hrn⟩ (-2))) = 0 := by
  apply isAltTail_eq_adj hF r hsr hrn
  simp only [wtAdd, wPair, extWt, rho2, wtBasis, Int.ofNat_eq_natCast]
  have h1 : (⟨r + 1, hrn⟩ : Fin n) ≠ ⟨r, Nat.lt_of_succ_lt hrn⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hp_iff : (r < p) ↔ (r + 1 < p) := by omega
  have hq_iff : (r < q) ↔ (r + 1 < q) := by omega
  simp only [↓reduceIte, h1, hp_iff, hq_iff]
  split <;> split <;> omega

private theorem wPair_sub_neg_last {n p q : Nat} (hn : 1 ≤ n) (hpq : p ≤ q) (hqn : q < n)
    (F : Wt n → Int) (hF : IsAltTail n (n - 1) F) :
    F (wtAdd (wPair n p q) (wtBasis ⟨n - 1, by omega⟩ (-2))) = -F (wPair n p q) := by
  have hneg : negLast (wPair n p q) = wtAdd (wPair n p q) (wtBasis ⟨n - 1, by omega⟩ (-2)) := by
    funext i
    simp only [negLast, wtAdd, wPair, extWt, rho2, wtBasis, Int.ofNat_eq_natCast]
    by_cases hi : i.val + 1 = n
    · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h1 : ¬ (i.val < p) := by omega
      have h2 : ¬ (i.val < q) := by omega
      simp only [hi, hieq, h1, h2, ↓reduceIte]
      omega
    · have hine : i ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hi, hine]
  rw [← hneg]
  exact hF.2 (by omega) (by omega) (wPair n p q)

private theorem negMidPoly_step (n p q s : Nat) (hpq : p ≤ q) (hqn : q ≤ n) (hsn : s < n)
    (hfirst : s + 1 < n ∨ q = n) (d : Nat) (F : Wt n → Int) (hF : IsAltTail n s F) :
    evalWtChain F (negPolyStep ⟨s, hsn⟩ (negMidPoly n p q (s + 1)) d) =
    evalWtChain F (negMidPoly n p q s d) := by
  cases d with
  | zero =>
    simp only [negPolyStep, negMidPoly]
    by_cases hsp : s < p
    · by_cases hsp1 : s + 1 < p
      · simp [hsp, hsp1]
      · have hseq : s + 1 = p := by omega
        have hsum_zero : ∀ k : Nat,
            ((List.range (k + 1)).map (fun x =>
              evalWtChain F (if x = 0 then [(1, wPair n p (q - x))] else []))).sum = F (wPair n p q) := by
          intro k
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons]
          simp only [↓reduceIte, Nat.sub_zero, evalWtChain, Int.one_mul, Int.add_zero]
          have hrest : ∀ (l : List Nat),
              ((l.map (· + 1)).map (fun x =>
                evalWtChain F (if x = 0 then [(1, wPair n p (q - x))] else []))).sum = 0 := by
            intro l
            induction l with
            | nil => rfl
            | cons y ys ih =>
              simp only [List.map_cons, List.sum_cons, Nat.succ_ne_zero, ↓reduceIte, evalWtChain, Int.zero_add, ih]
          rw [hrest, Int.add_zero]
        by_cases hsq1 : s + 1 < q
        · simp only [hsp, hsp1, hsq1, ↓reduceIte, evalWtChain_flatMap, Nat.zero_sub, Nat.zero_le,
            Nat.le_zero, and_true, Nat.sub_zero, evalWtChain, Int.one_mul, Int.add_zero]
          exact (hsum_zero (q - p)).symm
        · have hpeq : p = q := by omega
          subst hpeq
          simp only [hsp, hsp1, hsq1, ↓reduceIte, evalWtChain_flatMap, Nat.zero_sub, Nat.zero_le,
            Nat.le_zero, and_true, Nat.sub_zero, Nat.sub_self, evalWtChain, Int.one_mul, Int.add_zero]
          exact (hsum_zero 0).symm
    · by_cases hsq : s < q
      · have hsp1 : ¬ (s + 1 < p) := by omega
        by_cases hsq1 : s + 1 < q
        · simp [hsp, hsp1, hsq, hsq1]
        · simp [hsp, hsp1, hsq, hsq1]
      · have hsp1 : ¬ (s + 1 < p) := by omega
        have hsq1 : ¬ (s + 1 < q) := by omega
        simp [hsp, hsq, hsp1, hsq1]
  | succ d =>
    simp only [negPolyStep, evalWtChain_append, evalWtChain_shiftChain]
    by_cases hsq : q ≤ s
    · -- s ≥ q, so s + 1 > q, and by hfirst we have s + 1 < n (since q ≤ s < n → q < n)
      have hs1n : s + 1 < n := by omega
      have h1 : ¬ (s + 1 < p) := by omega
      have h2 : ¬ (s + 1 < q) := by omega
      have h3 : ¬ (s < p) := by omega
      have h4 : ¬ (s < q) := by omega
      simp only [negMidPoly, h1, h2, h3, h4, ↓reduceIte]
      cases d with
      | zero =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero, Int.zero_add]
        exact wPair_sub_neg_vanish hpq hqn (Nat.le_refl s) hs1n (by omega) (by omega) F hF
      | succ d => simp [evalWtChain]
    · by_cases hsp : p ≤ s
      · -- p ≤ s < q
        have h1 : ¬ (s + 1 < p) := by omega
        have h3 : ¬ (s < p) := by omega
        have h4 : s < q := by omega
        simp only [negMidPoly, h1, h3, h4, ↓reduceIte]
        by_cases hsq1 : s + 1 < q
        · simp only [hsq1, ↓reduceIte]
          by_cases hd1 : d + 1 ≤ q - (s + 1)
          · have hd2 : d ≤ q - (s + 1) := by omega
            have hd3 : d + 1 ≤ q - s := by omega
            simp only [hd1, hd2, hd3, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero]
            have hvan : F (wtAdd (wPair n p (q - d)) (wtBasis ⟨s, hsn⟩ (-2))) = 0 :=
              wPair_sub_neg_vanish (by omega) (by omega) (Nat.le_refl s) (by omega) (by omega) (by omega) F hF
            rw [hvan, Int.add_zero]
          · by_cases hdeq : d = q - (s + 1)
            · have hd2 : d ≤ q - (s + 1) := by omega
              have hd3 : d + 1 ≤ q - s := by omega
              have hqsub : q - d = s + 1 := by omega
              have hqsub1 : q - (d + 1) = s := by omega
              simp only [hd1, hd2, hd3, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero, Int.zero_add,
                hqsub, hqsub1]
              have hsub := wPair_sub_neg_q (n := n) (p := p) (q := s + 1) (by omega) (by omega)
              simpa using congrArg F hsub
            · have hd2 : ¬ (d ≤ q - (s + 1)) := by omega
              have hd3 : ¬ (d + 1 ≤ q - s) := by omega
              simp [hd1, hd2, hd3, evalWtChain]
        · -- s + 1 = q
          have hseq : s + 1 = q := by omega
          simp only [hsq1, ↓reduceIte]
          cases d with
          | zero =>
            have hle : 1 ≤ q - s := by omega
            have hqsub : q - 1 = s := by omega
            simp only [Nat.succ_ne_zero, ↓reduceIte, hle, hqsub, evalWtChain, Int.one_mul, Int.add_zero, Int.zero_add]
            have hsub := wPair_sub_neg_q (n := n) (p := p) (q := q) (by omega) hqn
            have hfin : (⟨q - 1, by omega⟩ : Fin n) = ⟨s, hsn⟩ := Fin.ext (by dsimp; omega)
            rw [hfin] at hsub
            simpa [hqsub] using congrArg F hsub
          | succ d =>
            have hle : ¬ (d + 1 + 1 ≤ q - s) := by omega
            simp [hle, evalWtChain]
      · -- s < p
        have hsp_lt : s < p := by omega
        simp only [negMidPoly, hsp_lt, ↓reduceIte, evalWtChain_flatMap]
        by_cases hsp1 : s + 1 < p
        · simp only [hsp1, ↓reduceIte, evalWtChain_flatMap, ← list_sum_int_add]
          apply list_sum_int_ext
          intro b hb
          have hble : b ≤ q - p := by
            have := List.mem_range.mp hb; omega
          by_cases h1 : b ≤ d + 1 ∧ d + 1 - b ≤ p - (s + 1)
          · have h3 : b ≤ d + 1 ∧ d + 1 - b ≤ p - s := by omega
            by_cases h2 : b ≤ d ∧ d - b ≤ p - (s + 1)
            · simp only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, and_self, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero]
              have hvan : F (wtAdd (wPair n (p - (d - b)) (q - b)) (wtBasis ⟨s, hsn⟩ (-2))) = 0 :=
                wPair_sub_neg_vanish (by omega) (by omega) (Nat.le_refl s) (by omega) (by omega) (by omega) F hF
              rw [hvan, Int.add_zero]
            · rw [if_pos h1, if_neg h2, if_pos h3]
              simp only [evalWtChain]; omega
          · by_cases h2 : b ≤ d ∧ d - b ≤ p - (s + 1)
            · have h3 : b ≤ d + 1 ∧ d + 1 - b ≤ p - s := by omega
              have hpeq : p - (d - b) = s + 1 := by omega
              have hpeq1 : p - (d + 1 - b) = s := by omega
              rw [if_neg h1, if_pos h2, if_pos h3]
              simp only [evalWtChain, Int.one_mul, Int.add_zero, Int.zero_add, hpeq, hpeq1]
              have hsub := wPair_sub_neg_p (n := n) (p := s + 1) (q := q - b) (by omega) (by omega) (by omega)
              simpa using congrArg F hsub
            · have h3 : ¬ (b ≤ d + 1 ∧ d + 1 - b ≤ p - s) := by omega
              rw [if_neg h1, if_neg h2, if_neg h3]
              simp only [evalWtChain]; omega
        · -- s + 1 = p
          have hseq : s + 1 = p := by omega
          simp only [hsp1, ↓reduceIte]
          -- Right side: p - s = 1, so for each b in 0..q-p, we get b = d+1 (c=0) or b = d (c=1)
          have hrhs : ((List.range (q - p + 1)).map (fun b =>
              evalWtChain F (if b ≤ d + 1 ∧ d + 1 - b ≤ p - s then [(1, wPair n (p - (d + 1 - b)) (q - b))] else []))).sum =
              (if d + 1 ≤ q - p then F (wPair n p (q - (d + 1))) else 0) +
              (if d ≤ q - p then F (wPair n (p - 1) (q - d)) else 0) := by
            have hps1 : p - s = 1 := by omega
            rw [hps1]
            have hsplit : ((List.range (q - p + 1)).map (fun b =>
                evalWtChain F (if b ≤ d + 1 ∧ d + 1 - b ≤ 1 then [(1, wPair n (p - (d + 1 - b)) (q - b))] else []))).sum =
                ((List.range (q - p + 1)).map (fun b =>
                  (if b = d + 1 then F (wPair n p (q - (d + 1))) else 0) +
                  (if b = d then F (wPair n (p - 1) (q - d)) else 0))).sum := by
              apply list_sum_int_ext
              intro b _
              by_cases hb1 : b = d + 1
              · subst hb1; simp [evalWtChain]
              · by_cases hb2 : b = d
                · subst b
                  have hsub : d + 1 - d = 1 := by omega
                  have hle1 : d ≤ d + 1 ∧ d + 1 - d ≤ 1 := by omega
                  rw [if_pos hle1, if_neg hb1, if_pos rfl]
                  simp only [hsub, evalWtChain, Int.one_mul, Int.add_zero, Int.zero_add]
                · have hno : ¬ (b ≤ d + 1 ∧ d + 1 - b ≤ 1) := by omega
                  rw [if_neg hno, if_neg hb1, if_neg hb2]; rfl
            rw [hsplit, list_sum_int_add]
            have hsingle : ∀ (N t : Nat) (val : Int),
                ((List.range (N + 1)).map (fun b => if b = t then val else 0)).sum =
                if t ≤ N then val else 0 := by
              intro N t val
              induction N with
              | zero =>
                simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
                by_cases ht : t = 0
                · subst ht; simp
                · have h1 : ¬ (0 = t) := fun h => ht h.symm
                  have h2 : ¬ (t ≤ 0) := by omega
                  simp [h1, h2]
              | succ N ih =>
                rw [List.range_succ, List.map_append, List.sum_append, ih]
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
                by_cases ht : t ≤ N
                · have h1 : ¬ (N + 1 = t) := by omega
                  have h2 : t ≤ N + 1 := by omega
                  simp [ht, h1, h2]
                · by_cases hteq : t = N + 1
                  · subst hteq; simp [ht]
                  · have h1 : ¬ (N + 1 = t) := fun h => hteq h.symm
                    have h2 : ¬ (t ≤ N + 1) := by omega
                    simp [ht, h1, h2]
            rw [hsingle (q - p) (d + 1), hsingle (q - p) d]
          rw [hrhs]
          by_cases hsq1 : s + 1 < q
          · rw [if_pos hsq1, if_pos hsq1]
            simp only [hseq]
            have hterm2 : evalWtChain (fun u => F (wtAdd u (wtBasis ⟨s, hsn⟩ (-2))))
                (if d ≤ q - p then [(1, wPair n p (q - d))] else []) =
                if d ≤ q - p then F (wPair n (p - 1) (q - d)) else 0 := by
              by_cases hd : d ≤ q - p
              · simp only [hd, ↓reduceIte, evalWtChain, Int.one_mul, Int.add_zero]
                have hsub := wPair_sub_neg_p (n := n) (p := p) (q := q - d) (by omega) (by omega) (by omega)
                have hfin : (⟨p - 1, by omega⟩ : Fin n) = ⟨s, hsn⟩ := Fin.ext (by dsimp; omega)
                rw [hfin] at hsub
                simpa using congrArg F hsub
              · simp [hd, evalWtChain]
            rw [hterm2]
            by_cases hd1 : d + 1 ≤ q - p <;> simp [hd1, evalWtChain]
          · have hpeq : p = q := by omega
            subst hpeq
            simp only [hsq1, ↓reduceIte, Nat.sub_self]
            cases d with
            | zero =>
              have h1 : ¬ (1 ≤ 0) := by omega
              simp only [Nat.succ_ne_zero, h1, ↓reduceIte, Nat.le_refl, Nat.sub_zero, evalWtChain, Int.one_mul,
                Int.add_zero, Int.zero_add]
              have hsub := wPair_sub_neg_p (n := n) (p := p) (q := p) (by omega) (Nat.le_refl p) hqn
              have hfin : (⟨p - 1, by omega⟩ : Fin n) = ⟨s, hsn⟩ := Fin.ext (by dsimp; omega)
              rw [hfin] at hsub
              simpa using congrArg F hsub
            | succ d =>
              have h1 : ¬ (d + 1 + 1 ≤ 0) := by omega
              have h2 : ¬ (d + 1 ≤ 0) := by omega
              simp [h1, h2, evalWtChain]

private theorem applyNegSteps_on_wPair_eq_n (n p : Nat) (hp : p ≤ n) :
    ∀ (m : Nat) (hm : m ≤ n) (d : Nat) (F : Wt n → Int), IsAltTail n (n - m) F →
      evalWtChain F (applyNegSteps n (singlePoly (wPair n p n)) m hm d) =
      evalWtChain F (negMidPoly n p n (n - m) d)
  | 0, _, d, F, _ => by
    simp only [applyNegSteps, singlePoly, negMidPoly, Nat.sub_zero]
    have h1 : ¬ (n < p) := by omega
    have h2 : ¬ (n < n) := by omega
    simp [h1, h2]
  | m + 1, hm, d, F, hF => by
    let s := n - (m + 1)
    have hsn : s < n := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)
    have hs1 : n - m = s + 1 := by omega
    cases d with
    | zero =>
      simp only [applyNegSteps, negPolyStep]
      have hF' : IsAltTail n (n - m) F :=
        ⟨fun k hk hkn u => hF.1 k (by omega) hkn u, fun hn hs u => hF.2 hn (by omega) u⟩
      rw [applyNegSteps_on_wPair_eq_n n p hp m (Nat.le_of_lt hm) 0 F hF', hs1]
      exact negMidPoly_step n p n s hp (Nat.le_refl n) hsn (Or.inr rfl) 0 F hF
    | succ d =>
      simp only [applyNegSteps, negPolyStep, evalWtChain_append, evalWtChain_shiftChain]
      have hF1 : IsAltTail n (n - m) F :=
        ⟨fun k hk hkn u => hF.1 k (by omega) hkn u, fun hn hs u => hF.2 hn (by omega) u⟩
      have hF2 : IsAltTail n (n - m) (fun u => F (wtAdd u (wtBasis ⟨s, hsn⟩ (-2)))) :=
        isAltTail_shift_lt hF1 ⟨s, hsn⟩ (by dsimp; omega) (-2)
      rw [applyNegSteps_on_wPair_eq_n n p hp m (Nat.le_of_lt hm) (d + 1) F hF1,
          applyNegSteps_on_wPair_eq_n n p hp m (Nat.le_of_lt hm) d _ hF2, hs1,
          ← evalWtChain_shiftChain, ← evalWtChain_append]
      exact negMidPoly_step n p n s hp (Nat.le_refl n) hsn (Or.inr rfl) (d + 1) F hF

private theorem applyNegSteps_on_wPair_lt_n (n p q : Nat) (hn : 1 ≤ n) (hpq : p ≤ q) (hqn : q < n) :
    ∀ (m : Nat) (hm1 : 1 ≤ m) (hm : m ≤ n) (d : Nat) (F : Wt n → Int), IsAltTail n (n - m) F →
      evalWtChain F (applyNegSteps n (singlePoly (wPair n p q)) m hm d) =
      evalWtChain F (negMidPoly n p q (n - m) d) -
      (if d = 0 then 0 else evalWtChain F (negMidPoly n p q (n - m) (d - 1)))
  | 0, hm1, _, _, _, _ => by omega
  | 1, _, hm, d, F, hF => by
    have hsn : n - 1 < n := by omega
    have h1 : ¬ (n - 1 < p) := by omega
    have h2 : ¬ (n - 1 < q) := by omega
    cases d with
    | zero =>
      simp [applyNegSteps, negPolyStep, singlePoly, negMidPoly, h1, h2]
    | succ d =>
      cases d with
      | zero =>
        simp only [applyNegSteps, negPolyStep, singlePoly, negMidPoly, h1, h2, ↓reduceIte,
          evalWtChain_append, evalWtChain_shiftChain, evalWtChain, Int.one_mul, Int.add_zero,
          Int.zero_add, Nat.add_sub_cancel]
        rw [wPair_sub_neg_last hn hpq hqn F hF]
        omega
      | succ d =>
        simp [applyNegSteps, negPolyStep, singlePoly, negMidPoly, h1, h2, evalWtChain, shiftChain_nil]
  | m + 2, _, hm, d, F, hF => by
    let s := n - (m + 2)
    have hsn : s < n := Nat.sub_lt (by omega) (Nat.succ_pos (m + 1))
    have hs1 : n - (m + 1) = s + 1 := by omega
    have hs1n : s + 1 < n := by omega
    have hF1 : IsAltTail n (n - (m + 1)) F :=
      ⟨fun k hk hkn u => hF.1 k (by omega) hkn u, fun hn' hs u => hF.2 hn' (by omega) u⟩
    have hF2 : IsAltTail n (n - (m + 1)) (fun u => F (wtAdd u (wtBasis ⟨s, hsn⟩ (-2)))) :=
      isAltTail_shift_lt hF1 ⟨s, hsn⟩ (by dsimp; omega) (-2)
    cases d with
    | zero =>
      rw [applyNegSteps]
      simp only [negPolyStep]
      rw [applyNegSteps_on_wPair_lt_n n p q hn hpq hqn (m + 1) (by omega) (Nat.le_of_lt hm) 0 F hF1, hs1]
      simp only [↓reduceIte, Int.sub_zero]
      exact negMidPoly_step n p q s hpq (Nat.le_of_lt hqn) hsn (Or.inl hs1n) 0 F hF
    | succ d =>
      rw [applyNegSteps]
      simp only [negPolyStep, evalWtChain_append, evalWtChain_shiftChain]
      rw [applyNegSteps_on_wPair_lt_n n p q hn hpq hqn (m + 1) (by omega) (Nat.le_of_lt hm) (d + 1) F hF1,
          applyNegSteps_on_wPair_lt_n n p q hn hpq hqn (m + 1) (by omega) (Nat.le_of_lt hm) d _ hF2, hs1]
      have hstep1 := negMidPoly_step n p q s hpq (Nat.le_of_lt hqn) hsn (Or.inl hs1n) (d + 1) F hF
      simp only [negPolyStep, evalWtChain_append, evalWtChain_shiftChain] at hstep1
      cases d with
      | zero =>
        have hstep0 := negMidPoly_step n p q s hpq (Nat.le_of_lt hqn) hsn (Or.inl hs1n) 0 F hF
        simp only [negPolyStep] at hstep0
        simp only [Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte, Int.sub_zero]
        change _ = evalWtChain F (negMidPoly n p q s 1) - evalWtChain F (negMidPoly n p q s 0)
        rw [← hstep1, ← hstep0]
        omega
      | succ d =>
        have hstep0 := negMidPoly_step n p q s hpq (Nat.le_of_lt hqn) hsn (Or.inl hs1n) (d + 1) F hF
        simp only [negPolyStep, evalWtChain_append, evalWtChain_shiftChain] at hstep0
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
        change _ = evalWtChain F (negMidPoly n p q s (d + 2)) - evalWtChain F (negMidPoly n p q s (d + 1))
        rw [← hstep1, ← hstep0]
        omega

/-! #### Stage 4: Telescoping and matching `extExtRHS n i j` -/

private theorem sumNat_single (N t : Nat) (val : Int) :
    sumNat N (fun k => if k = t then val else 0) = if t ≤ N then val else 0 := by
  induction N with
  | zero =>
    simp only [sumNat]
    by_cases ht : t = 0
    · subst ht; simp
    · have h1 : ¬ (0 = t) := fun h => ht h.symm
      have h2 : ¬ (t ≤ 0) := by omega
      simp [h1, h2]
  | succ N ih =>
    simp only [sumNat, ih]
    by_cases ht : t ≤ N
    · have h1 : ¬ (N + 1 = t) := by omega
      have h2 : t ≤ N + 1 := by omega
      simp [ht, h1, h2]
    · by_cases hteq : t = N + 1
      · subst hteq; simp [ht]
      · have h1 : ¬ (N + 1 = t) := fun h => hteq h.symm
        have h2 : ¬ (t ≤ N + 1) := by omega
        simp [ht, h1, h2]

private theorem sumNat_sub_rev (q p : Nat) (hpq : p ≤ q) (f : Nat → Int) :
    sumNat (q - p) (fun b => f (q - b)) = sumNat q (fun q' => if p ≤ q' then f q' else 0) := by
  suffices h : ∀ d, p + d ≤ q →
      sumNat d (fun b => f (p + d - b)) = sumNat (p + d) (fun q' => if p ≤ q' then f q' else 0) by
    have h1 := h (q - p) (by omega)
    have heq : p + (q - p) = q := by omega
    rw [heq] at h1
    exact h1
  intro d
  induction d with
  | zero =>
    intro _
    simp only [Nat.add_zero, sumNat, Nat.sub_zero]
    have h1 : sumNat p (fun q' => if p ≤ q' then f q' else 0) =
        sumNat p (fun q' => if q' = p then f p else 0) := by
      apply sumNat_ext
      intro q' hq'
      by_cases heq : q' = p
      · subst heq; simp
      · have : ¬ (p ≤ q') := by omega
        simp [heq, this]
    rw [h1, sumNat_single]
    simp
  | succ d ih =>
    intro hd
    -- sumNat (d+1) (fun b => f (p + d + 1 - b))
    -- Split off b = 0: f (p + d + 1) + sumNat d (fun b => f (p + d - b))
    have hshift : ∀ k (g : Nat → Int), sumNat (k + 1) g = g 0 + sumNat k (fun b => g (b + 1)) := by
      intro k g
      induction k with
      | zero => simp [sumNat]
      | succ k ihk => rw [sumNat, ihk, sumNat]; omega
    rw [hshift]
    have hsub : ∀ b, p + (d + 1) - (b + 1) = p + d - b := fun b => by omega
    simp only [Nat.sub_zero, hsub]
    rw [ih (by omega)]
    have hadd : p + (d + 1) = (p + d) + 1 := by omega
    rw [hadd, sumNat]
    have hle : p ≤ p + d + 1 := by omega
    simp [hle]
    omega

private theorem eval_negMidPoly_zero (n p q d : Nat) (hpq : p ≤ q) (hqn : q ≤ n) (F : Wt n → Int) :
    evalWtChain F (negMidPoly n p q 0 d) =
    sumNat n (fun p' => sumNat n (fun q' =>
      if p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ (q - q') + (p - p') = d then F (wPair n p' q') else 0)) := by
  have hlhs : evalWtChain F (negMidPoly n p q 0 d) =
      sumNat (q - p) (fun b =>
        if b ≤ d ∧ d - b ≤ p then F (wPair n (p - (d - b)) (q - b)) else 0) := by
    have hrange_sum : ∀ (k : Nat) (f : Nat → Int),
        ((List.range (k + 1)).map f).sum = sumNat k f := by
      intro k f
      induction k with
      | zero => simp [sumNat]
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp [sumNat]
    simp only [negMidPoly]
    by_cases hp0 : 0 < p
    · simp only [hp0, ↓reduceIte, evalWtChain_flatMap, Nat.sub_zero, hrange_sum]
      apply sumNat_ext
      intro b _
      split <;> simp [evalWtChain]
    · have hpz : p = 0 := by omega
      subst hpz
      simp only [hp0, ↓reduceIte, Nat.sub_zero]
      by_cases hq0 : 0 < q
      · simp only [hq0, ↓reduceIte, Nat.sub_zero]
        have hsingle : ∀ (k : Nat),
            sumNat k (fun b => if b ≤ d ∧ d - b ≤ 0 then F (wPair n 0 (q - b)) else 0) =
            if d ≤ k then F (wPair n 0 (q - d)) else 0 := by
          intro k
          induction k with
          | zero =>
            simp only [sumNat]
            by_cases hd : d = 0
            · subst hd; simp
            · have h1 : ¬ (0 ≤ d ∧ d - 0 ≤ 0) := by omega
              have h2 : ¬ (d ≤ 0) := by omega
              simp [h1, h2]
          | succ k ih =>
            simp only [sumNat, ih]
            by_cases hdk : d ≤ k
            · have h1 : ¬ (k + 1 ≤ d) := by omega
              have h2 : d ≤ k + 1 := by omega
              simp [hdk, h1, h2]
            · by_cases hdeq : d = k + 1
              · subst hdeq; simp [hdk]
              · have h1 : ¬ (k + 1 ≤ d ∧ d - (k + 1) ≤ 0) := by omega
                have h2 : ¬ (d ≤ k + 1) := by omega
                simp [hdk, h1, h2]
                omega
        simp only [Nat.zero_sub]
        rw [hsingle q]
        split <;> simp [evalWtChain]
      · have hqz : q = 0 := by omega
        subst hqz
        simp only [hq0, ↓reduceIte, sumNat]
        by_cases hd : d = 0
        · subst hd; simp [evalWtChain]
        · have h1 : ¬ (0 ≤ d ∧ d - 0 ≤ 0) := by omega
          simp [hd, h1, evalWtChain]
  rw [hlhs, sumNat_swap]
  -- Simplify RHS inner sum over p' for each q'
  have hinner : ∀ q', q' ≤ n →
      sumNat n (fun p' =>
        if p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ (q - q') + (p - p') = d then F (wPair n p' q') else 0) =
      if p ≤ q' ∧ q' ≤ q ∧ (q - q') ≤ d ∧ d - (q - q') ≤ p then
        F (wPair n (p - (d - (q - q'))) q') else 0 := by
    intro q' _
    by_cases hq : p ≤ q' ∧ q' ≤ q ∧ (q - q') ≤ d ∧ d - (q - q') ≤ p
    · have h1 : sumNat n (fun p' =>
          if p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ (q - q') + (p - p') = d then F (wPair n p' q') else 0) =
          sumNat n (fun p' => if p' = p - (d - (q - q')) then F (wPair n (p - (d - (q - q'))) q') else 0) := by
        apply sumNat_ext
        intro p' _
        by_cases heq : p' = p - (d - (q - q'))
        · subst heq
          have hcond : p - (d - (q - q')) ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ (q - q') + (p - (p - (d - (q - q')))) = d := by omega
          simp [hcond]
        · have hcond : ¬ (p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ (q - q') + (p - p') = d) := by omega
          simp [heq, hcond]
      rw [h1, sumNat_single]
      have hle : p - (d - (q - q')) ≤ n := by omega
      simp [hq, hle]
    · have h1 : sumNat n (fun p' =>
          if p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ (q - q') + (p - p') = d then F (wPair n p' q') else 0) =
          sumNat n (fun _ => 0) := by
        apply sumNat_ext
        intro p' _
        have hcond : ¬ (p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ (q - q') + (p - p') = d) := by omega
        simp [hcond]
      rw [h1, sumNat_zero, if_neg hq]
  rw [sumNat_ext hinner]
  -- Truncate sumNat n to sumNat q
  have htrunc : ∀ (N : Nat) (hN : q ≤ N) (g : Nat → Int),
      sumNat N (fun q' => if q' ≤ q then g q' else 0) = sumNat q g := by
    intro N
    induction N with
    | zero =>
      intro hN g
      have hqz : q = 0 := by omega
      subst hqz; simp [sumNat]
    | succ N ih =>
      intro hN g
      by_cases hqN : q ≤ N
      · simp only [sumNat, ih hqN]
        have : ¬ (N + 1 ≤ q) := by omega
        simp [this]
      · have hqeq : q = N + 1 := by omega
        subst hqeq
        apply sumNat_ext
        intro q' hq'
        simp [hq']
  have hrew : sumNat n (fun q' =>
      if p ≤ q' ∧ q' ≤ q ∧ q - q' ≤ d ∧ d - (q - q') ≤ p then F (wPair n (p - (d - (q - q'))) q') else 0) =
      sumNat n (fun q' => if q' ≤ q then
        (if p ≤ q' then (if q - q' ≤ d ∧ d - (q - q') ≤ p then F (wPair n (p - (d - (q - q'))) q') else 0) else 0)
      else 0) := by
    apply sumNat_ext
    intro q' _
    by_cases h1 : q' ≤ q <;> by_cases h2 : p ≤ q' <;> simp [h1, h2]
  rw [hrew, htrunc n hqn]
  rw [← sumNat_sub_rev q p hpq (fun q' => if q - q' ≤ d ∧ d - (q - q') ≤ p then F (wPair n (p - (d - (q - q'))) q') else 0)]
  apply sumNat_ext
  intro b hb
  have hsub : q - (q - b) = b := by omega
  simp [hsub]

private theorem telescope_q (n q0 : Nat) (hq0 : q0 ≤ n) (f : Nat → Int) :
    sumNat n (fun q =>
      if q0 ≤ q then
        (if q < n then f (2 * q) - f (2 * q + 2) else f (2 * n) + f (2 * n + 1))
      else 0) =
    f (2 * q0) + f (2 * n + 1) := by
  -- Prove by induction on n - q0 using a split at n
  have hsplit : ∀ (m : Nat) (hm : q0 ≤ m) (hmn : m ≤ n),
      sumNat m (fun q => if q0 ≤ q ∧ q < n then f (2 * q) - f (2 * q + 2) else 0) =
      if m < n then f (2 * q0) - f (2 * m + 2) else f (2 * q0) - f (2 * n) := by
    intro m
    induction m with
    | zero =>
      intro hm hmn
      have hqz : q0 = 0 := by omega
      subst hqz
      simp only [sumNat, Nat.le_refl, true_and]
      by_cases h0n : 0 < n
      · simp [h0n]
      · have hn0 : n = 0 := by omega
        subst hn0; simp
    | succ m ih =>
      intro hm hmn
      by_cases hqm : q0 ≤ m
      · simp only [sumNat, ih hqm (by omega)]
        have hmlt : m < n := by omega
        by_cases hm1 : m + 1 < n
        · have hcond : q0 ≤ m + 1 ∧ m + 1 < n := by omega
          rw [if_pos hmlt, if_pos hm1, if_pos hcond]
          have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [h2]; omega
        · have heq : 2 * m + 2 = 2 * n := by omega
          simp only [hmlt, hm1, and_false, ↓reduceIte, Int.add_zero, heq]
      · have hqeq : q0 = m + 1 := by omega
        subst hqeq
        have hzero : sumNat m (fun q => if m + 1 ≤ q ∧ q < n then f (2 * q) - f (2 * q + 2) else 0) = 0 := by
          rw [sumNat_ext (g := fun _ => 0) (fun q hq => by
            have : ¬ (m + 1 ≤ q ∧ q < n) := by omega
            simp [this]), sumNat_zero]
        simp only [sumNat, hzero, Int.zero_add]
        by_cases hm1 : m + 1 < n
        · simp [hm1]
        · have heq : m + 1 = n := by omega
          simp [hm1, heq]
  have h1 : sumNat n (fun q =>
      if q0 ≤ q then (if q < n then f (2 * q) - f (2 * q + 2) else f (2 * n) + f (2 * n + 1)) else 0) =
      sumNat n (fun q => if q0 ≤ q ∧ q < n then f (2 * q) - f (2 * q + 2) else 0) +
      sumNat n (fun q => if q = n then f (2 * n) + f (2 * n + 1) else 0) := by
    rw [← sumNat_add]
    apply sumNat_ext
    intro q hq
    by_cases hle : q0 ≤ q
    · by_cases hlt : q < n
      · have hne : q ≠ n := by omega
        simp [hle, hlt, hne]
      · have heq : q = n := by omega
        subst heq; simp [hle]
    · have hne : q ≠ n := by omega
      simp [hle, hne]
  rw [h1, hsplit n hq0 (Nat.le_refl n), sumNat_single]
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.le_refl]
  omega

private theorem eval_posFullPoly_sum (n j d : Nat) (hjn : j ≤ n) (F : Wt n → Int) :
    evalWtChain F (posFullPoly n j n d) =
    sumNat n (fun p => sumNat n (fun q =>
      if p ≤ j ∧ j ≤ q ∧ p + (q - j) = d then F (wPair n p q) else 0)) := by
  -- First show posFullPolyAux n j n d k = sumNat k ...
  have haux : ∀ k, k ≤ j →
      evalWtChain F (posFullPolyAux n j n d k) =
      sumNat k (fun p => if p ≤ d ∧ d - p ≤ n - j then F (wPair n p (j + (d - p))) else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [posFullPolyAux, sumNat, Nat.zero_le, Nat.sub_zero, true_and]
      split <;> simp [evalWtChain]
    | succ k ih =>
      intro hk
      simp only [posFullPolyAux, evalWtChain_append, ih (Nat.le_of_lt hk), sumNat]
      split <;> simp [evalWtChain]
  rw [posFullPoly, haux j (Nat.le_refl j)]
  -- Match with RHS by evaluating inner sum over q
  have hinner : ∀ p, p ≤ n →
      sumNat n (fun q => if p ≤ j ∧ j ≤ q ∧ p + (q - j) = d then F (wPair n p q) else 0) =
      if p ≤ j ∧ p ≤ d ∧ d - p ≤ n - j then F (wPair n p (j + (d - p))) else 0 := by
    intro p _
    by_cases hp : p ≤ j ∧ p ≤ d ∧ d - p ≤ n - j
    · have h1 : sumNat n (fun q => if p ≤ j ∧ j ≤ q ∧ p + (q - j) = d then F (wPair n p q) else 0) =
          sumNat n (fun q => if q = j + (d - p) then F (wPair n p (j + (d - p))) else 0) := by
        apply sumNat_ext
        intro q _
        by_cases heq : q = j + (d - p)
        · subst heq
          have hc : p ≤ j ∧ j ≤ j + (d - p) ∧ p + (j + (d - p) - j) = d := by omega
          rw [if_pos hc, if_pos rfl]
        · have hc : ¬ (p ≤ j ∧ j ≤ q ∧ p + (q - j) = d) := by omega
          simp [heq, hc]
      rw [h1, sumNat_single]
      have hle : j + (d - p) ≤ n := by omega
      simp [hp, hle]
    · have h1 : sumNat n (fun q => if p ≤ j ∧ j ≤ q ∧ p + (q - j) = d then F (wPair n p q) else 0) =
          sumNat n (fun _ => 0) := by
        apply sumNat_ext
        intro q _
        have hc : ¬ (p ≤ j ∧ j ≤ q ∧ p + (q - j) = d) := by omega
        simp [hc]
      rw [h1, sumNat_zero, if_neg hp]
  rw [sumNat_ext hinner]
  -- Truncate sumNat n to sumNat j
  have htrunc : ∀ (N : Nat) (hN : j ≤ N) (g : Nat → Int),
      sumNat N (fun p => if p ≤ j then g p else 0) = sumNat j g := by
    intro N
    induction N with
    | zero =>
      intro hN g
      have hjz : j = 0 := by omega
      subst hjz; simp [sumNat]
    | succ N ih =>
      intro hN g
      by_cases hjN : j ≤ N
      · simp only [sumNat, ih hjN]
        have : ¬ (N + 1 ≤ j) := by omega
        simp [this]
      · have hjeq : j = N + 1 := by omega
        subst hjeq
        apply sumNat_ext
        intro p hp
        simp [hp]
  have hrew : sumNat n (fun p => if p ≤ j ∧ p ≤ d ∧ d - p ≤ n - j then F (wPair n p (j + (d - p))) else 0) =
      sumNat n (fun p => if p ≤ j then (if p ≤ d ∧ d - p ≤ n - j then F (wPair n p (j + (d - p))) else 0) else 0) := by
    apply sumNat_ext
    intro p _
    by_cases h1 : p ≤ j <;> simp [h1]
  rw [hrew, htrunc n hjn]

private theorem eval_extExtRHS_sum (n i j : Nat) (hij : i ≤ j) (hjn : j ≤ n) (F : Wt n → Int) :
    evalWtChain F (extExtRHS n i j) =
    sumNat n (fun p' => sumNat n (fun q' =>
      if p' ≤ q' ∧
         ((p' ≤ i ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0) ∨
          (p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0))
      then F (wPair n p' q') else 0)) := by
  -- First express extExtRHS as sum over p ≤ i, t ≤ i - p of F (wPair n p (foldIdx n (j - i + p + 2 * t)))
  have hrow : ∀ p m, evalWtChain F (extExtRow n i j p m) =
      sumNat m (fun t => F (wPair n p (foldIdx n (j - i + p + 2 * t)))) := by
    intro p m
    induction m with
    | zero => simp [extExtRow, extExtWt, wPair, evalWtChain, sumNat]
    | succ m ih => simp [extExtRow, extExtWt, wPair, evalWtChain_append, evalWtChain, sumNat, ih]
  have haux : ∀ m, evalWtChain F (extExtRHSAux n i j m) =
      sumNat m (fun p => sumNat (i - p) (fun t => F (wPair n p (foldIdx n (j - i + p + 2 * t))))) := by
    intro m
    induction m with
    | zero => simp [extExtRHSAux, hrow, sumNat]
    | succ m ih => simp [extExtRHSAux, evalWtChain_append, ih, hrow, sumNat]
  rw [extExtRHS, haux i]
  -- Now compare with RHS: for each p' ≤ n, show the inner sum over q' matches!
  have htrunc_i : ∀ (N : Nat) (hN : i ≤ N) (g : Nat → Int),
      sumNat N (fun p => if p ≤ i then g p else 0) = sumNat i g := by
    intro N
    induction N with
    | zero =>
      intro hN g
      have hiz : i = 0 := by omega
      subst hiz
      simp [sumNat]
    | succ N ih =>
      intro hN g
      by_cases hiN : i ≤ N
      · simp only [sumNat, ih hiN]
        have : ¬ (N + 1 ≤ i) := by omega
        simp [this]
      · have hieq : i = N + 1 := by omega
        subst hieq
        apply sumNat_ext
        intro p hp
        simp [hp]
  rw [← htrunc_i n (by omega)]
  apply sumNat_ext
  intro p' _
  by_cases hp' : p' ≤ i
  · simp only [hp', ↓reduceIte, true_and]
    -- Show sumNat (i - p') (fun t => F (wPair n p' (foldIdx n (j - i + p' + 2 * t)))) =
    --      sumNat n (fun q' => if ... then F (wPair n p' q') else 0)
    -- Rewrite LHS as sum over q' of sum over t with foldIdx n (j - i + p' + 2 * t) = q'
    have h1 : sumNat (i - p') (fun t => F (wPair n p' (foldIdx n (j - i + p' + 2 * t)))) =
        sumNat (i - p') (fun t => sumNat n (fun q' =>
          if q' = foldIdx n (j - i + p' + 2 * t) then F (wPair n p' q') else 0)) := by
      apply sumNat_ext
      intro t ht
      have hle : foldIdx n (j - i + p' + 2 * t) ≤ n := by simp only [foldIdx]; split <;> omega
      have hrew : sumNat n (fun q' => if q' = foldIdx n (j - i + p' + 2 * t) then F (wPair n p' q') else 0) =
          sumNat n (fun q' => if q' = foldIdx n (j - i + p' + 2 * t) then F (wPair n p' (foldIdx n (j - i + p' + 2 * t))) else 0) := by
        apply sumNat_ext
        intro q' _
        by_cases hq : q' = foldIdx n (j - i + p' + 2 * t)
        · subst hq; simp
        · simp [hq]
      rw [hrew, sumNat_single]
      simp [hle]
    rw [h1, sumNat_swap]
    apply sumNat_ext
    intro q' hq'
    -- For fixed p' ≤ i and q' ≤ n, how many t ≤ i - p' satisfy q' = foldIdx n (j - i + p' + 2 * t)?
    by_cases hcase1 : p' ≤ q' ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0
    · let t0 := (q' - (j - i + p')) / 2
      have ht0_le : t0 ≤ i - p' := by omega
      have hsum : sumNat (i - p') (fun t => if q' = foldIdx n (j - i + p' + 2 * t) then F (wPair n p' q') else 0) =
          sumNat (i - p') (fun t => if t = t0 then F (wPair n p' q') else 0) := by
        apply sumNat_ext
        intro t ht
        by_cases heq : t = t0
        · subst heq
          have hf : foldIdx n (j - i + p' + 2 * t0) = q' := by simp only [foldIdx]; split <;> omega
          simp [hf]
        · have hf : q' ≠ foldIdx n (j - i + p' + 2 * t) := by simp only [foldIdx]; split <;> omega
          simp [heq, hf]
      have hcond : p' ≤ q' ∧
          ((j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0) ∨
           (2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0)) :=
        ⟨hcase1.1, Or.inl hcase1.2⟩
      rw [hsum, sumNat_single, if_pos ht0_le, if_pos hcond]
    · by_cases hcase2 : p' ≤ q' ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0
      · let t0 := (2 * n + 1 - q' - (j - i + p')) / 2
        have ht0_le : t0 ≤ i - p' := by omega
        have hsum : sumNat (i - p') (fun t => if q' = foldIdx n (j - i + p' + 2 * t) then F (wPair n p' q') else 0) =
            sumNat (i - p') (fun t => if t = t0 then F (wPair n p' q') else 0) := by
          apply sumNat_ext
          intro t ht
          by_cases heq : t = t0
          · subst heq
            have hf : foldIdx n (j - i + p' + 2 * t0) = q' := by simp only [foldIdx]; split <;> omega
            simp [hf]
          · have hf : q' ≠ foldIdx n (j - i + p' + 2 * t) := by simp only [foldIdx]; split <;> omega
            simp [heq, hf]
        have hcond : p' ≤ q' ∧
            ((j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0) ∨
             (2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0)) :=
          ⟨hcase2.1, Or.inr hcase2.2⟩
        rw [hsum, sumNat_single, if_pos ht0_le, if_pos hcond]
      · have hsum : sumNat (i - p') (fun t => if q' = foldIdx n (j - i + p' + 2 * t) then F (wPair n p' q') else 0) =
            sumNat (i - p') (fun _ => 0) := by
          apply sumNat_ext
          intro t ht
          have hf : q' ≠ foldIdx n (j - i + p' + 2 * t) := by
            simp only [foldIdx]; split <;> omega
          simp [hf]
        have hcond : ¬ (p' ≤ q' ∧
            ((j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0) ∨
             (2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0))) := by
          intro h
          rcases h with ⟨h1, h2 | h2⟩
          · exact hcase1 ⟨h1, h2⟩
          · exact hcase2 ⟨h1, h2⟩
        rw [hsum, sumNat_zero, if_neg hcond]
  · simp only [hp', ↓reduceIte]
    rw [sumNat_ext (g := fun _ => 0) (fun q' _ => by
      have : ¬ (p' ≤ q' ∧
          ((p' ≤ i ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0) ∨
           (p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0))) := by
        intro h; rcases h with ⟨_, h | h⟩ <;> exact hp' h.1
      simp [this]), sumNat_zero]

private theorem part4_altEq (n i j : Nat) (hn : 1 ≤ n) (hij : i ≤ j) (hjn : j ≤ n) :
    AltEq n (shiftChain (wtAdd (extWt n j) (rho2 n)) (extChar n i)) (extExtRHS n i j) := by
  intro F hF
  rw [shiftChain_extChar]
  -- Evaluate onePlusTPoly (applyNegSteps ... (applyPosSteps ...)) i
  have hone : ∀ (P : PolyChain n),
      evalWtChain F (onePlusTPoly (applyNegSteps n P n (Nat.le_refl n)) i) =
      sumNat i (fun d1 =>
        evalWtChain (fun u => evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly u) n (Nat.le_refl n)) (i - d1))) (P d1)) := by
    intro P
    cases i with
    | zero =>
      simp only [onePlusTPoly, sumNat, Nat.sub_zero]
      have h := evalWtChain_applyNegSteps_linear n n (Nat.le_refl n) P 0 F
      simp only [sumNat, Nat.sub_zero] at h
      exact h
    | succ i' =>
      simp only [onePlusTPoly, evalWtChain_append]
      rw [evalWtChain_applyNegSteps_linear n n (Nat.le_refl n) P (i' + 1) F,
          evalWtChain_applyNegSteps_linear n n (Nat.le_refl n) P i' F]
      simp only [sumNat, Nat.sub_self]
      have hadd : sumNat i' (fun d1 =>
          evalWtChain (fun u => evalWtChain F (applyNegSteps n (singlePoly u) n (Nat.le_refl n) (i' + 1 - d1))) (P d1)) +
          sumNat i' (fun d1 =>
          evalWtChain (fun u => evalWtChain F (applyNegSteps n (singlePoly u) n (Nat.le_refl n) (i' - d1))) (P d1)) =
          sumNat i' (fun d1 =>
          evalWtChain (fun u => evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly u) n (Nat.le_refl n)) (i' + 1 - d1))) (P d1)) := by
        rw [← sumNat_add]
        apply sumNat_ext
        intro d1 hd1
        have hsub : i' + 1 - d1 = (i' - d1) + 1 := by omega
        simp only [hsub, onePlusTPoly, evalWtChain_append]
        induction (P d1) with
        | nil => simp [evalWtChain]
        | cons x xs ih =>
          cases x with
          | mk a u =>
            simp only [evalWtChain, ih, Int.mul_add]
            omega
      change _ = sumNat i' (fun d1 => evalWtChain (fun u => evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly u) n (Nat.le_refl n)) (i' + 1 - d1))) (P d1)) +
          evalWtChain (fun u => evalWtChain F (applyNegSteps n (singlePoly u) n (Nat.le_refl n) 0)) (P (i' + 1))
      omega
  rw [hone]
  -- Replace applyPosSteps with posFullPoly n j n using applyNegSteps_isAltHead!
  have hrep : sumNat i (fun d1 =>
      evalWtChain (fun u => evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly u) n (Nat.le_refl n)) (i - d1)))
        (applyPosSteps n (singlePoly (wtAdd (extWt n j) (rho2 n))) n (Nat.le_refl n) d1)) =
      sumNat i (fun d1 =>
      evalWtChain (fun u => evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly u) n (Nat.le_refl n)) (i - d1)))
        (posFullPoly n j n d1)) := by
    apply sumNat_ext
    intro d1 _
    apply applyPosSteps_full n j hjn n hjn (Nat.le_refl n) d1
    intro k hk hkn u
    cases hsub : i - d1 with
    | zero =>
      simp only [onePlusTPoly]
      exact applyNegSteps_isAltHead n F hF 0 k hk hkn u
    | succ d2 =>
      simp only [onePlusTPoly, evalWtChain_append]
      have h1 := applyNegSteps_isAltHead n F hF (d2 + 1) k hk hkn u
      have h2 := applyNegSteps_isAltHead n F hF d2 k hk hkn u
      dsimp only at h1 h2
      rw [h1, h2]
      omega
  rw [hrep]
  -- Now expand posFullPoly n j n d1 using eval_posFullPoly_sum!
  have hexp : sumNat i (fun d1 =>
      evalWtChain (fun u => evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly u) n (Nat.le_refl n)) (i - d1)))
        (posFullPoly n j n d1)) =
      sumNat n (fun p => sumNat n (fun q =>
        if p ≤ j ∧ j ≤ q ∧ p + (q - j) ≤ i then
          evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly (wPair n p q)) n (Nat.le_refl n)) (i - (p + (q - j))))
        else 0)) := by
    have h1 : ∀ d1, d1 ≤ i →
        evalWtChain (fun u => evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly u) n (Nat.le_refl n)) (i - d1)))
          (posFullPoly n j n d1) =
        sumNat n (fun p => sumNat n (fun q =>
          if p ≤ j ∧ j ≤ q ∧ p + (q - j) = d1 then
            evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly (wPair n p q)) n (Nat.le_refl n)) (i - d1))
          else 0)) := fun d1 _ => eval_posFullPoly_sum n j d1 hjn _
    rw [sumNat_ext h1, sumNat_swap]
    apply sumNat_ext
    intro p _
    rw [sumNat_swap]
    apply sumNat_ext
    intro q _
    by_cases hc : p ≤ j ∧ j ≤ q ∧ p + (q - j) ≤ i
    · have h2 : sumNat i (fun d1 =>
          if p ≤ j ∧ j ≤ q ∧ p + (q - j) = d1 then
            evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly (wPair n p q)) n (Nat.le_refl n)) (i - d1))
          else 0) =
          sumNat i (fun d1 =>
          if d1 = p + (q - j) then
            evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly (wPair n p q)) n (Nat.le_refl n)) (i - (p + (q - j))))
          else 0) := by
        apply sumNat_ext
        intro d1 _
        by_cases heq : d1 = p + (q - j)
        · subst heq; simp [hc]
        · have : ¬ (p ≤ j ∧ j ≤ q ∧ p + (q - j) = d1) := by omega
          simp [heq, this]
      rw [h2, sumNat_single]
      simp [hc]
    · have h2 : sumNat i (fun d1 =>
          if p ≤ j ∧ j ≤ q ∧ p + (q - j) = d1 then
            evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly (wPair n p q)) n (Nat.le_refl n)) (i - d1))
          else 0) = sumNat i (fun _ => 0) := by
        apply sumNat_ext
        intro d1 hd1
        have : ¬ (p ≤ j ∧ j ≤ q ∧ p + (q - j) = d1) := by omega
        simp [this]
      rw [h2, sumNat_zero]
      simp [hc]
  rw [hexp]
  -- Now evaluate onePlusTPoly (applyNegSteps n (singlePoly (wPair n p q)) n _) d for each p ≤ j ≤ q ≤ n!
  have hneg_eval : ∀ p q, p ≤ n → q ≤ n →
      (if p ≤ j ∧ j ≤ q ∧ p + (q - j) ≤ i then
        evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly (wPair n p q)) n (Nat.le_refl n)) (i - (p + (q - j))))
      else 0) =
      sumNat n (fun p' => sumNat n (fun q' =>
        if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ j ≤ q ∧ q' ≤ q then
          (if q < n then
            (if 2 * p + 2 * q = i + j + p' + q' then F (wPair n p' q') else 0) -
            (if 2 * p + 2 * q + 2 = i + j + p' + q' then F (wPair n p' q') else 0)
          else
            (if 2 * p + 2 * n = i + j + p' + q' then F (wPair n p' q') else 0) +
            (if 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0))
        else 0)) := by
    intro p q hpn hqn
    by_cases hcond : p ≤ j ∧ j ≤ q
    · have hpq : p ≤ q := by omega
      by_cases hle : p + (q - j) ≤ i
      · simp only [hcond, hle, and_self, ↓reduceIte]
        let d := i - (p + (q - j))
        by_cases hqlt : q < n
        · -- (1 + t)(1 - t) = 1 - t^2 on negMidPoly n p q 0
          have h1 : evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly (wPair n p q)) n (Nat.le_refl n)) d) =
              evalWtChain F (negMidPoly n p q 0 d) -
              (if d < 2 then 0 else evalWtChain F (negMidPoly n p q 0 (d - 2))) := by
            cases d with
            | zero =>
              simp only [onePlusTPoly]
              have ha := applyNegSteps_on_wPair_lt_n n p q hn hpq hqlt n hn (Nat.le_refl n) 0 F (isWeylAlt_to_tail hF)
              simp only [Nat.sub_self, ↓reduceIte, Int.sub_zero] at ha
              rw [ha]; simp
            | succ d' =>
              cases d' with
              | zero =>
                simp only [onePlusTPoly, evalWtChain_append]
                have ha1 := applyNegSteps_on_wPair_lt_n n p q hn hpq hqlt n hn (Nat.le_refl n) 1 F (isWeylAlt_to_tail hF)
                have ha0 := applyNegSteps_on_wPair_lt_n n p q hn hpq hqlt n hn (Nat.le_refl n) 0 F (isWeylAlt_to_tail hF)
                simp only [Nat.sub_self, Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte, Int.sub_zero] at ha1 ha0
                rw [ha1, ha0]; simp
              | succ d'' =>
                simp only [onePlusTPoly, evalWtChain_append]
                have ha2 := applyNegSteps_on_wPair_lt_n n p q hn hpq hqlt n hn (Nat.le_refl n) (d'' + 2) F (isWeylAlt_to_tail hF)
                have ha1 := applyNegSteps_on_wPair_lt_n n p q hn hpq hqlt n hn (Nat.le_refl n) (d'' + 1) F (isWeylAlt_to_tail hF)
                simp only [Nat.sub_self, Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte] at ha2 ha1
                have hlt2 : ¬ (d'' + 2 < 2) := by omega
                have hsub1 : d'' + 2 - 1 = d'' + 1 := by omega
                have hsub2 : d'' + 2 - 2 = d'' := by omega
                have h2eq : d'' + 1 + 1 = d'' + 2 := rfl
                simp only [hlt2, hsub2, h2eq, ↓reduceIte]
                rw [hsub1] at ha2
                rw [ha2, ha1]; omega
          rw [h1, eval_negMidPoly_zero n p q d hpq hqn F]
          have hsub_sum : (if d < 2 then 0 else evalWtChain F (negMidPoly n p q 0 (d - 2))) =
              sumNat n (fun p' => sumNat n (fun q' =>
                if p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ 2 * p + 2 * q + 2 = i + j + p' + q' then F (wPair n p' q') else 0)) := by
            by_cases hd2 : d < 2
            · simp only [hd2, ↓reduceIte]
              rw [sumNat_ext (g := fun _ => 0) (fun p' _ => by
                rw [sumNat_ext (g := fun _ => 0) (fun q' _ => by
                  have : ¬ (p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ 2 * p + 2 * q + 2 = i + j + p' + q') := by omega
                  simp [this]), sumNat_zero]), sumNat_zero]
            · simp only [hd2, ↓reduceIte, eval_negMidPoly_zero n p q (d - 2) hpq hqn F]
              apply sumNat_ext; intro p' _
              apply sumNat_ext; intro q' _
              have hiff : (p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ q - q' + (p - p') = d - 2) ↔
                  (p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ 2 * p + 2 * q + 2 = i + j + p' + q') := by omega
              simp [hiff]
          rw [hsub_sum]
          have hsub_gen : ∀ (k : Nat) (f g : Nat → Int), sumNat k f - sumNat k g = sumNat k (fun x => f x - g x) := by
            intro k f g
            induction k with
            | zero => rfl
            | succ k ih => simp only [sumNat, ← ih]; omega
          rw [hsub_gen]
          apply sumNat_ext; intro p' _
          rw [hsub_gen]
          apply sumNat_ext; intro q' _
          by_cases h1' : p' ≤ p ∧ p ≤ q' ∧ q' ≤ q
          · have hiff1 : (q - q' + (p - p') = d) ↔ (2 * p + 2 * q = i + j + p' + q') := by omega
            simp [h1', hcond, hqlt, hiff1]
          · have ha : ¬ (p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ q - q' + (p - p') = d) := by omega
            have hb : ¬ (p' ≤ p ∧ p ≤ q' ∧ q' ≤ q ∧ 2 * p + 2 * q + 2 = i + j + p' + q') := by omega
            rw [if_neg ha, if_neg hb]
            simp only [true_and, and_true]
            rw [if_neg h1']; omega
        · -- q = n: (1 + t) on negMidPoly n p n 0
          have hqeq : q = n := by omega
          subst q
          have h1 : evalWtChain F (onePlusTPoly (applyNegSteps n (singlePoly (wPair n p n)) n (Nat.le_refl n)) d) =
              evalWtChain F (negMidPoly n p n 0 d) +
              (if d = 0 then 0 else evalWtChain F (negMidPoly n p n 0 (d - 1))) := by
            cases d with
            | zero =>
              simp only [onePlusTPoly, ↓reduceIte, Int.add_zero]
              have ha := applyNegSteps_on_wPair_eq_n n p hpn n (Nat.le_refl n) 0 F (isWeylAlt_to_tail hF)
              simp only [Nat.sub_self] at ha; exact ha
            | succ d' =>
              simp only [onePlusTPoly, evalWtChain_append, Nat.succ_ne_zero, Nat.add_sub_cancel, ↓reduceIte]
              have ha1 := applyNegSteps_on_wPair_eq_n n p hpn n (Nat.le_refl n) (d' + 1) F (isWeylAlt_to_tail hF)
              have ha0 := applyNegSteps_on_wPair_eq_n n p hpn n (Nat.le_refl n) d' F (isWeylAlt_to_tail hF)
              simp only [Nat.sub_self] at ha1 ha0
              rw [ha1, ha0]
          rw [h1, eval_negMidPoly_zero n p n d hpq (Nat.le_refl n) F]
          have hadd_sum : (if d = 0 then 0 else evalWtChain F (negMidPoly n p n 0 (d - 1))) =
              sumNat n (fun p' => sumNat n (fun q' =>
                if p' ≤ p ∧ p ≤ q' ∧ q' ≤ n ∧ 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0)) := by
            by_cases hd0 : d = 0
            · simp only [hd0, ↓reduceIte]
              rw [sumNat_ext (g := fun _ => 0) (fun p' _ => by
                rw [sumNat_ext (g := fun _ => 0) (fun q' _ => by
                  have : ¬ (p' ≤ p ∧ p ≤ q' ∧ q' ≤ n ∧ 2 * p + 2 * n + 1 = i + j + p' + q') := by omega
                  simp [this]), sumNat_zero]), sumNat_zero]
            · simp only [hd0, ↓reduceIte, eval_negMidPoly_zero n p n (d - 1) hpq (Nat.le_refl n) F]
              apply sumNat_ext; intro p' _
              apply sumNat_ext; intro q' _
              have hiff : (p' ≤ p ∧ p ≤ q' ∧ q' ≤ n ∧ n - q' + (p - p') = d - 1) ↔
                  (p' ≤ p ∧ p ≤ q' ∧ q' ≤ n ∧ 2 * p + 2 * n + 1 = i + j + p' + q') := by omega
              simp [hiff]
          rw [hadd_sum, ← sumNat_add]
          apply sumNat_ext; intro p' _
          rw [← sumNat_add]
          apply sumNat_ext; intro q' _
          by_cases h1' : p' ≤ p ∧ p ≤ q' ∧ q' ≤ n
          · have hiff1 : (n - q' + (p - p') = d) ↔ (2 * p + 2 * n = i + j + p' + q') := by omega
            simp [h1', hcond, hqlt, hiff1]
          · have ha : ¬ (p' ≤ p ∧ p ≤ q' ∧ q' ≤ n ∧ n - q' + (p - p') = d) := by omega
            have hb : ¬ (p' ≤ p ∧ p ≤ q' ∧ q' ≤ n ∧ 2 * p + 2 * n + 1 = i + j + p' + q') := by omega
            rw [if_neg ha, if_neg hb]
            simp only [true_and, and_true]
            rw [if_neg h1']; omega
      · -- p + (q - j) > i, so both sides are 0!
        have hno : ¬ (p ≤ j ∧ j ≤ q ∧ p + (q - j) ≤ i) := by omega
        simp only [hno, ↓reduceIte]
        rw [sumNat_ext (g := fun _ => 0) (fun p' _ => by
          rw [sumNat_ext (g := fun _ => 0) (fun q' _ => by
            by_cases h1' : p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ j ≤ q ∧ q' ≤ q
            · by_cases hqlt : q < n
              · have hc1 : ¬ (2 * p + 2 * q = i + j + p' + q') := by omega
                have hc2 : ¬ (2 * p + 2 * q + 2 = i + j + p' + q') := by omega
                simp [h1', hqlt, hc1, hc2]
              · have hqeq : q = n := by omega
                have hc1 : ¬ (2 * p + 2 * n = i + j + p' + q') := by omega
                have hc2 : ¬ (2 * p + 2 * n + 1 = i + j + p' + q') := by omega
                simp [h1', hqlt, hc1, hc2]
            · simp [h1']), sumNat_zero]), sumNat_zero]
    · have hno : ¬ (p ≤ j ∧ j ≤ q ∧ p + (q - j) ≤ i) := by omega
      simp only [hno, ↓reduceIte]
      rw [sumNat_ext (g := fun _ => 0) (fun p' _ => by
        rw [sumNat_ext (g := fun _ => 0) (fun q' _ => by
          have : ¬ (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ j ≤ q ∧ q' ≤ q) := by omega
          simp [this]), sumNat_zero]), sumNat_zero]
  rw [sumNat_ext (fun p hp => sumNat_ext (fun q hq => hneg_eval p q hp hq))]
  -- Swap sums: outer (p', q'), inner (p, q)
  have hswap4 : ∀ (g : Nat → Nat → Nat → Nat → Int),
      sumNat n (fun p => sumNat n (fun q => sumNat n (fun p' => sumNat n (fun q' => g p q p' q')))) =
      sumNat n (fun p' => sumNat n (fun q' => sumNat n (fun p => sumNat n (fun q => g p q p' q')))) := by
    intro g
    calc sumNat n (fun p => sumNat n (fun q => sumNat n (fun p' => sumNat n (fun q' => g p q p' q'))))
        = sumNat n (fun p => sumNat n (fun p' => sumNat n (fun q => sumNat n (fun q' => g p q p' q')))) := by
            apply sumNat_ext; intro p _; exact sumNat_swap _
      _ = sumNat n (fun p' => sumNat n (fun p => sumNat n (fun q => sumNat n (fun q' => g p q p' q')))) :=
            sumNat_swap _
      _ = sumNat n (fun p' => sumNat n (fun p => sumNat n (fun q' => sumNat n (fun q => g p q p' q')))) := by
            apply sumNat_ext; intro p' _; apply sumNat_ext; intro p _; exact sumNat_swap _
      _ = sumNat n (fun p' => sumNat n (fun q' => sumNat n (fun p => sumNat n (fun q => g p q p' q')))) := by
            apply sumNat_ext; intro p' _; exact sumNat_swap _
  rw [hswap4, eval_extExtRHS_sum n i j hij hjn F]
  apply sumNat_ext; intro p' hp'
  apply sumNat_ext; intro q' hq'
  -- For fixed p', q' ≤ n, telescope over q, then sum over p!
  have htel : ∀ p, p ≤ n →
      sumNat n (fun q =>
        if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ j ≤ q ∧ q' ≤ q then
          (if q < n then
            (if 2 * p + 2 * q = i + j + p' + q' then F (wPair n p' q') else 0) -
            (if 2 * p + 2 * q + 2 = i + j + p' + q' then F (wPair n p' q') else 0)
          else
            (if 2 * p + 2 * n = i + j + p' + q' then F (wPair n p' q') else 0) +
            (if 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0))
        else 0) =
      if p' ≤ p ∧ p ≤ j ∧ p ≤ q' then
        (if 2 * p + 2 * max j q' = i + j + p' + q' then F (wPair n p' q') else 0) +
        (if 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0)
      else 0 := by
    intro p _
    by_cases hp : p' ≤ p ∧ p ≤ j ∧ p ≤ q'
    · rw [if_pos hp]
      have hrew : sumNat n (fun q =>
          if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ j ≤ q ∧ q' ≤ q then
            (if q < n then
              (if 2 * p + 2 * q = i + j + p' + q' then F (wPair n p' q') else 0) -
              (if 2 * p + 2 * q + 2 = i + j + p' + q' then F (wPair n p' q') else 0)
            else
              (if 2 * p + 2 * n = i + j + p' + q' then F (wPair n p' q') else 0) +
              (if 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0))
          else 0) =
          sumNat n (fun q =>
          if max j q' ≤ q then
            (if q < n then
              (if 2 * p + 2 * q = i + j + p' + q' then F (wPair n p' q') else 0) -
              (if 2 * p + 2 * q + 2 = i + j + p' + q' then F (wPair n p' q') else 0)
            else
              (if 2 * p + 2 * n = i + j + p' + q' then F (wPair n p' q') else 0) +
              (if 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0))
          else 0) := by
        apply sumNat_ext
        intro q _
        have hiff : (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ j ≤ q ∧ q' ≤ q) ↔ (max j q' ≤ q) := by omega
        simp [hiff]
      rw [hrew]
      exact telescope_q n (max j q') (by omega) (fun x => if 2 * p + x = i + j + p' + q' then F (wPair n p' q') else 0)
    · simp only [hp, ↓reduceIte]
      rw [sumNat_ext (g := fun _ => 0) (fun q _ => by
        have : ¬ (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ j ≤ q ∧ q' ≤ q) := by omega
        simp [this]), sumNat_zero]
  rw [sumNat_ext htel]
  -- Now evaluate sumNat n over p of the two terms!
  have hsplit_p : sumNat n (fun p =>
      if p' ≤ p ∧ p ≤ j ∧ p ≤ q' then
        (if 2 * p + 2 * max j q' = i + j + p' + q' then F (wPair n p' q') else 0) +
        (if 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0)
      else 0) =
      sumNat n (fun p => if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * max j q' = i + j + p' + q' then F (wPair n p' q') else 0) +
      sumNat n (fun p => if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0) := by
    rw [← sumNat_add]
    apply sumNat_ext
    intro p _
    by_cases hp : p' ≤ p ∧ p ≤ j ∧ p ≤ q'
    · simp [hp]
    · have ha : ¬ (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * max j q' = i + j + p' + q') := by omega
      have hb : ¬ (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * n + 1 = i + j + p' + q') := by omega
      rw [if_neg hp, if_neg ha, if_neg hb]; omega
  rw [hsplit_p]
  have hterm1 : sumNat n (fun p => if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * max j q' = i + j + p' + q' then F (wPair n p' q') else 0) =
      if p' ≤ q' ∧ p' ≤ i ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0 then F (wPair n p' q') else 0 := by
    by_cases hc : p' ≤ q' ∧ p' ≤ i ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0
    · let p0 := (i + j + p' + q' - 2 * max j q') / 2
      have h1 : sumNat n (fun p => if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * max j q' = i + j + p' + q' then F (wPair n p' q') else 0) =
          sumNat n (fun p => if p = p0 then F (wPair n p' q') else 0) := by
        apply sumNat_ext
        intro p _
        by_cases heq : p = p0
        · subst heq
          have hcond : p' ≤ p0 ∧ p0 ≤ j ∧ p0 ≤ q' ∧ 2 * p0 + 2 * max j q' = i + j + p' + q' := by omega
          simp [hcond]
        · have hcond : ¬ (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * max j q' = i + j + p' + q') := by omega
          simp [heq, hcond]
      rw [h1, sumNat_single]
      have hp0_le : p0 ≤ n := by omega
      simp [hc, hp0_le]
    · have h1 : sumNat n (fun p => if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * max j q' = i + j + p' + q' then F (wPair n p' q') else 0) =
          sumNat n (fun _ => 0) := by
        apply sumNat_ext
        intro p _
        have hcond : ¬ (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * max j q' = i + j + p' + q') := by omega
        simp [hcond]
      rw [h1, sumNat_zero]
      simp [hc]
  have hterm2 : sumNat n (fun p => if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0) =
      if p' ≤ q' ∧ p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0 then F (wPair n p' q') else 0 := by
    by_cases hc : p' ≤ q' ∧ p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0
    · let p0 := (i + j + p' + q' - (2 * n + 1)) / 2
      have h1 : sumNat n (fun p => if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0) =
          sumNat n (fun p => if p = p0 then F (wPair n p' q') else 0) := by
        apply sumNat_ext
        intro p _
        by_cases heq : p = p0
        · subst heq
          have hcond : p' ≤ p0 ∧ p0 ≤ j ∧ p0 ≤ q' ∧ 2 * p0 + 2 * n + 1 = i + j + p' + q' := by omega
          simp [hcond]
        · have hcond : ¬ (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * n + 1 = i + j + p' + q') := by omega
          simp [heq, hcond]
      rw [h1, sumNat_single]
      have hp0_le : p0 ≤ n := by omega
      simp [hc, hp0_le]
    · have h1 : sumNat n (fun p => if p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * n + 1 = i + j + p' + q' then F (wPair n p' q') else 0) =
          sumNat n (fun _ => 0) := by
        apply sumNat_ext
        intro p _
        have hcond : ¬ (p' ≤ p ∧ p ≤ j ∧ p ≤ q' ∧ 2 * p + 2 * n + 1 = i + j + p' + q') := by omega
        simp [hcond]
      rw [h1, sumNat_zero, if_neg hc]
  rw [hterm1, hterm2]
  -- Notice the two conditions are mutually exclusive by parity!
  by_cases hc1 : p' ≤ q' ∧ p' ≤ i ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0
  · have hc2 : ¬ (p' ≤ q' ∧ p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0) := by omega
    have hdisj : p' ≤ q' ∧
        ((p' ≤ i ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0) ∨
         (p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0)) :=
      ⟨hc1.1, Or.inl hc1.2⟩
    rw [if_pos hc1, if_neg hc2, if_pos hdisj]; omega
  · by_cases hc2 : p' ≤ q' ∧ p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0
    · have hdisj : p' ≤ q' ∧
          ((p' ≤ i ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0) ∨
           (p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0)) :=
        ⟨hc2.1, Or.inr hc2.2⟩
      rw [if_neg hc1, if_pos hc2, if_pos hdisj]; omega
    · have hdisj : ¬ (p' ≤ q' ∧
          ((p' ≤ i ∧ j - i + p' ≤ q' ∧ q' ≤ j + i - p' ∧ (q' - (j - i + p')) % 2 = 0) ∨
           (p' ≤ i ∧ 2 * n + 1 - (j + i - p') ≤ q' ∧ q' ≤ n ∧ (2 * n + 1 - q' - (j - i + p')) % 2 = 0))) := by
        intro h
        rcases h with ⟨h1, h2 | h2⟩
        · exact hc1 ⟨h1, h2⟩
        · exact hc2 ⟨h1, h2⟩
      rw [if_neg hc1, if_neg hc2, if_neg hdisj]; omega

end OMA.S_mo_420416

theorem OMA.solution : type_of% @OMA.S_mo_420416.main := by
  refine ⟨OMA.S_mo_420416.part1, OMA.S_mo_420416.part2, OMA.S_mo_420416.part3, ?_, OMA.S_mo_420416.part5⟩
  intro n i j hn hij hjn
  exact ⟨OMA.S_mo_420416.part4_altEq n i j hn hij hjn,
         OMA.S_mo_420416.part4_dom n i j hn hij hjn,
         OMA.S_mo_420416.part4_inj n i j hn hij hjn⟩


