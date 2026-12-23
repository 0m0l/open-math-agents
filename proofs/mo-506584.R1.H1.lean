import OMAReductions.R_mo_506584_R1

-- Credit: @Suaffeng
/-! Symmetry of tableau content via the classical Bender–Knuth involution.
For two adjacent labels, an active cell shares its column with another active cell exactly
when the pair in that column is locked. The switch leaves locked cells fixed and reverses
and exchanges the two labels in the remaining active cells of each row. -/


namespace BenderKnuthScratch

open Finset

/-- The antitone permutation of a finite linear order. -/
noncomputable def reverseOrder (α : Type*) [Fintype α] [LinearOrder α] : Equiv.Perm α :=
  let e := Fintype.orderIsoFinOfCardEq α rfl
  (e.toEquiv.symm.trans Fin.revPerm).trans e.toEquiv

private theorem reverseOrder_spec {α : Type*} [Fintype α] [LinearOrder α] :
    Function.Involutive (reverseOrder α) ∧ Antitone (reverseOrder α) := by
  let e := Fintype.orderIsoFinOfCardEq α rfl
  constructor
  · intro x
    change e ((e.symm (e ((e.symm x).rev))).rev) = x
    simp
  · intro a b hab
    change e (e.symm b).rev ≤ e (e.symm a).rev
    exact e.monotone (Fin.rev_le_rev.mpr (e.symm.monotone hab))

/-- Reverse each key fibre independently, preserving the key. -/
noncomputable def fiberMirror {α β : Type*} [Fintype α] [LinearOrder α]
    [DecidableEq β] (key : α → β) : Equiv.Perm α :=
  let e := Equiv.sigmaFiberEquiv key
  (e.symm.trans (Equiv.sigmaCongrRight (fun b => reverseOrder {a : α // key a = b}))).trans e

private theorem fiberMirror_apply_fiber {α β : Type*} [Fintype α] [LinearOrder α]
    [DecidableEq β] (key : α → β) {b : β} (x : {a : α // key a = b}) :
    fiberMirror key (x : α) = ((reverseOrder {a : α // key a = b} x : {a : α // key a = b}) : α) := by
  rcases x with ⟨x, rfl⟩
  rfl

private theorem fiberMirror_key {α β : Type*} [Fintype α] [LinearOrder α]
    [DecidableEq β] (key : α → β) (x : α) : key (fiberMirror key x) = key x := by
  let z : {a : α // key a = key x} := ⟨x, rfl⟩
  change key (fiberMirror key (z : α)) = key x
  rw [fiberMirror_apply_fiber]
  exact (reverseOrder _ z).property

private theorem fiberMirror_involutive {α β : Type*} [Fintype α] [LinearOrder α]
    [DecidableEq β] (key : α → β) : Function.Involutive (fiberMirror key) := by
  intro x
  let z : {a : α // key a = key x} := ⟨x, rfl⟩
  change fiberMirror key (fiberMirror key (z : α)) = (z : α)
  rw [fiberMirror_apply_fiber, fiberMirror_apply_fiber]
  exact congrArg Subtype.val (reverseOrder_spec.1 z)

/-- Reindexing cells by a permutation and labels by a permutation transforms content by pullback. -/
private theorem relabel_count {C L : Type*} [Fintype C] [DecidableEq L]
    (T : C → L) (π : Equiv.Perm C) (σ : Equiv.Perm L) (k : L) :
    (univ.filter (fun c => σ (T (π c)) = k)).card =
      (univ.filter (fun c => T c = σ.symm k)).card := by
  classical
  apply Finset.card_bij (fun c _ => π c)
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _, σ.injective (by simpa using (mem_filter.mp hc).2)⟩
  · intro a ha b hb hab
    exact π.injective hab
  · intro d hd
    refine ⟨π.symm d, mem_filter.mpr ⟨mem_univ _, ?_⟩, π.apply_symm_apply _⟩
    simp [ (mem_filter.mp hd).2 ]

end BenderKnuthScratch

namespace OMA.BK506584

open Finset OMA.S_mo_506584

abbrev Cell {n : ℕ} (p : Nat.Partition n) := ↥(cells p)

abbrev r {n : ℕ} {p : Nat.Partition n} (x : Cell p) : ℕ := x.val.1
abbrev c {n : ℕ} {p : Nat.Partition n} (x : Cell p) : ℕ := x.val.2

variable {n : ℕ} {p : Nat.Partition n}

def AdjacentGood (T : Cell p → Fin n) : Prop :=
  (∀ x y : Cell p, r x = r y → c x ≤ c y → T x ≤ T y) ∧
  (∀ x y : Cell p, c x = c y → r x < r y → T x < T y)

def Active (T : Cell p → Fin n) (u v : Fin n) (x : Cell p) : Prop :=
  T x = u ∨ T x = v

def Locked (T : Cell p → Fin n) (u v : Fin n) (x : Cell p) : Prop :=
  ∃ y : Cell p, c y = c x ∧ y ≠ x ∧ Active T u v y

private theorem bounds (x : Cell p) : r x < n ∧ c x < n ∧ c x < row p (r x) := by
  have h := Finset.mem_filter.mp x.property
  obtain ⟨hr, hc⟩ := Finset.mem_product.mp h.1
  exact ⟨Finset.mem_range.mp hr, Finset.mem_range.mp hc, h.2⟩

private theorem row_anti (p : Nat.Partition n) : Antitone (row p) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hk, h⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hk, lt_of_le_of_lt hij h⟩

private def corner (rowCell colCell : Cell p) (inside : c colCell < row p (r rowCell)) : Cell p :=
  ⟨(r rowCell, c colCell), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (bounds rowCell).1, Finset.mem_range.mpr (bounds colCell).2.1⟩, inside⟩⟩

private theorem cell_ext {x y : Cell p} (hr : r x = r y) (hc : c x = c y) : x = y :=
  Subtype.ext (Prod.ext hr hc)

/-- The two labels are consecutive. An unchanged outside value to the left of the pair
is strictly below either possible new value. -/
private theorem below_pair {u v a b b' : Fin n} (hv : v.val = u.val+1)
    (ha : ¬(a=u ∨ a=v)) (hb : b=u ∨ b=v) (hb' : b'=u ∨ b'=v) (hab : a≤b) : a<b' := by
  have hau : a.val ≠ u.val := fun e => ha (.inl (Fin.ext e))
  have hav : a.val ≠ v.val := fun e => ha (.inr (Fin.ext e))
  change a.val ≤ b.val at hab
  change a.val < b'.val
  rcases hb with rfl|rfl <;> rcases hb' with rfl|rfl <;> omega

private theorem above_pair {u v a a' b : Fin n} (hv : v.val = u.val+1)
    (hb : ¬(b=u ∨ b=v)) (ha : a=u ∨ a=v) (ha' : a'=u ∨ a'=v) (hab : a≤b) : a'<b := by
  have hbu : b.val ≠ u.val := fun e => hb (.inl (Fin.ext e))
  have hbv : b.val ≠ v.val := fun e => hb (.inr (Fin.ext e))
  change a.val ≤ b.val at hab
  change a'.val < b.val
  rcases ha with rfl|rfl <;> rcases ha' with rfl|rfl <;> omega

variable {T T' : Cell p → Fin n} {u v : Fin n}

/-- Every active cell to the left of a locked low cell in the same row is also locked. -/
theorem locked_low_left (g : AdjacentGood T) (hv : v.val = u.val+1)
    {x y : Cell p} (hr : r x = r y) (hc : c x ≤ c y)
    (hx : Active T u v x) (hy : T y = u) (lockY : Locked T u v y) : Locked T u v x := by
  have huv : u < v := by change u.val < v.val; omega
  obtain ⟨z, hzc, hne, hz⟩ := lockY
  have hzr : r z ≠ r y := fun e => hne (cell_ext e hzc)
  have hdown : r y < r z := by
    by_contra! h
    have hb := g.2 z y hzc (show r z < r y by omega)
    rw [hy] at hb
    rcases hz with hh | hh <;> rw [hh] at hb <;> order
  have hzy := g.2 y z hzc.symm hdown
  have hzv : T z = v := hz.resolve_left (by intro h; rw [hy,h] at hzy; exact (lt_irrefl _ hzy))
  have hxy := g.1 x y hr hc
  have hxu : T x = u := hx.resolve_right (by intro h; rw [hy,h] at hxy; exact (not_le_of_gt huv hxy))
  let w := corner z x (lt_of_le_of_lt (hzc ▸ hc) (bounds z).2.2)
  have hwc : c w = c x := rfl
  have hwr : r w = r z := rfl
  have hlow := g.2 x w hwc.symm (by rw [hwr,hr]; exact hdown)
  have hupp := g.1 w z hwr (by rw [hwc,hzc]; exact hc)
  rw [hxu] at hlow
  rw [hzv] at hupp
  have hwv : T w = v := by
    apply Fin.ext
    change u.val < (T w).val at hlow
    change (T w).val ≤ v.val at hupp
    omega
  refine ⟨w, hwc, ?_, Or.inr hwv⟩
  intro e
  have he := congrArg r e
  omega

/-- Every active cell to the right of a locked high cell in the same row is also locked. -/
theorem locked_high_right (g : AdjacentGood T) (hv : v.val = u.val+1)
    {x y : Cell p} (hr : r x = r y) (hc : c x ≤ c y)
    (hy : Active T u v y) (hx : T x = v) (lockX : Locked T u v x) : Locked T u v y := by
  have huv : u < v := by change u.val < v.val; omega
  obtain ⟨z, hzc, hne, hz⟩ := lockX
  have hzr : r z ≠ r x := fun e => hne (cell_ext e hzc)
  have hup : r z < r x := by
    by_contra! h
    have hb := g.2 x z hzc.symm (show r x < r z by omega)
    rw [hx] at hb
    rcases hz with hh | hh <;> rw [hh] at hb <;> order
  have hzx := g.2 z x hzc hup
  have hzu : T z = u := hz.resolve_right (by intro h; rw [hx,h] at hzx; exact (lt_irrefl _ hzx))
  have hxy := g.1 x y hr hc
  have hyv : T y = v := hy.resolve_left (by intro h; rw [hx,h] at hxy; exact (not_le_of_gt huv hxy))
  let w := corner z y (lt_of_lt_of_le (bounds y).2.2 (row_anti p (show r z ≤ r y by omega)))
  have hwc : c w = c y := rfl
  have hwr : r w = r z := rfl
  have hlow := g.1 z w hwr.symm (by rw [hzc,hwc]; exact hc)
  have hupp := g.2 w y hwc (by rw [hwr]; omega)
  rw [hzu] at hlow
  rw [hyv] at hupp
  have hwu : T w = u := by
    apply Fin.ext
    change u.val ≤ (T w).val at hlow
    change (T w).val < v.val at hupp
    omega
  refine ⟨w, hwc, ?_, Or.inl hwu⟩
  intro e
  have he := congrArg r e
  omega

/-- Reassigning the two consecutive labels among free cells preserves the tableau order
provided the free cells of each row remain weakly increasing. -/
theorem adjacent_preserves (g : AdjacentGood T) (hv : v.val = u.val+1)
    (keepOutside : ∀ x, ¬ Active T u v x → T' x = T x)
    (keepLocked : ∀ x, Active T u v x → Locked T u v x → T' x = T x)
    (keepActive : ∀ x, Active T u v x → Active T' u v x)
    (freeRow : ∀ x y, Active T u v x → Active T u v y →
       ¬Locked T u v x → ¬Locked T u v y → r x=r y → c x≤c y → T' x≤T' y) :
    AdjacentGood T' := by
  have huv : u≤v := by change u.val ≤ v.val; omega
  constructor
  · intro x y hr hc
    have hxy := g.1 x y hr hc
    by_cases hx : Active T u v x <;> by_cases hy : Active T u v y
    · by_cases lx : Locked T u v x <;> by_cases ly : Locked T u v y
      · simpa only [keepLocked x hx lx, keepLocked y hy ly] using hxy
      · have hxu : T x=u := hx.resolve_right (fun ev => ly (locked_high_right g hv hr hc hy ev lx))
        rw [keepLocked x hx lx, hxu]
        rcases keepActive y hy with h|h <;> rw [h] <;> order
      · have hyv : T y=v := hy.resolve_left (fun eu => lx (locked_low_left g hv hr hc hx eu ly))
        rw [keepLocked y hy ly, hyv]
        rcases keepActive x hx with h|h <;> rw [h] <;> order
      · exact freeRow x y hx hy lx ly hr hc
    · rw [keepOutside y hy]
      exact (above_pair hv hy hx (keepActive x hx) hxy).le
    · rw [keepOutside x hx]
      exact (below_pair hv hx hy (keepActive y hy) hxy).le
    · simpa only [keepOutside x hx, keepOutside y hy] using hxy
  · intro x y hc hr
    have hxy := g.2 x y hc hr
    have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hr
    by_cases hx : Active T u v x <;> by_cases hy : Active T u v y
    · rw [keepLocked x hx ⟨y,hc.symm,hne.symm,hy⟩,keepLocked y hy ⟨x,hc,hne,hx⟩]
      exact hxy
    · rw [keepOutside y hy]
      exact above_pair hv hy hx (keepActive x hx) hxy.le
    · rw [keepOutside x hx]
      exact below_pair hv hx hy (keepActive y hy) hxy.le
    · simpa only [keepOutside x hx, keepOutside y hy] using hxy

end OMA.BK506584

namespace OMA.BK506584

variable {n : ℕ} {p : Nat.Partition n}

local instance cellLinearOrder : LinearOrder (Cell p) :=
  LinearOrder.lift' (fun x : Cell p => toLex x.val) (by
    intro x y h
    exact Subtype.ext (congrArg ofLex h))

local instance cellLE : LE (Cell p) := (cellLinearOrder (p := p)).toLE

private theorem cell_le_same_row {x y : Cell p} (hr : r x = r y) :
    x ≤ y ↔ c x ≤ c y := by
  change toLex x.val ≤ toLex y.val ↔ _
  rw [Prod.Lex.toLex_le_toLex]
  change r x < r y ∨ r x = r y ∧ c x ≤ c y ↔ _
  simp [hr]

private theorem cell_le_same_column {x y : Cell p} (hc : c x = c y) :
    x ≤ y ↔ r x ≤ r y := by
  change toLex x.val ≤ toLex y.val ↔ _
  rw [Prod.Lex.toLex_le_toLex]
  change r x < r y ∨ r x = r y ∧ c x ≤ c y ↔ _
  simpa only [hc, le_refl, and_true] using
    (le_iff_lt_or_eq : r x ≤ r y ↔ r x < r y ∨ r x = r y).symm

abbrev SwitchKey := Sum (ℕ × ℕ) (Sum ℕ ℕ)

/-- Outside cells have singleton fibres. Active free cells are grouped by row and
active locked cells by column. -/
noncomputable def key (T : Cell p → Fin n) (u v : Fin n) (x : Cell p) : SwitchKey := by
  classical
  exact if Active T u v x then
    if Locked T u v x then .inr (.inr (c x)) else .inr (.inl (r x))
  else .inl x.val

theorem key_fiber_outside {T : Cell p → Fin n} {u v : Fin n} {x y : Cell p}
    (hx : ¬ Active T u v x) :
    key T u v y = key T u v x ↔ y = x := by
  classical
  constructor
  · intro h
    by_cases hy : Active T u v y
    · by_cases ly : Locked T u v y <;> simp [key, hx, hy, ly] at h
    · exact Subtype.ext (by simpa [key, hx, hy] using h)
  · rintro rfl
    rfl

theorem key_fiber_free {T : Cell p → Fin n} {u v : Fin n} {x y : Cell p}
    (hx : Active T u v x) (lx : ¬ Locked T u v x) :
    key T u v y = key T u v x ↔ Active T u v y ∧ ¬ Locked T u v y ∧ r y = r x := by
  classical
  by_cases hy : Active T u v y <;> by_cases ly : Locked T u v y <;>
    simp [key, hx, lx, hy, ly]

theorem key_fiber_locked {T : Cell p → Fin n} {u v : Fin n} {x y : Cell p}
    (hx : Active T u v x) (lx : Locked T u v x) :
    key T u v y = key T u v x ↔ Active T u v y ∧ Locked T u v y ∧ c y = c x := by
  classical
  by_cases hy : Active T u v y <;> by_cases ly : Locked T u v y <;>
    simp [key, hx, lx, hy, ly]

/-- Reflection of each coordinate fibre in the lexicographic cell order. -/
noncomputable def mirror (T : Cell p → Fin n) (u v : Fin n) : Equiv.Perm (Cell p) :=
  BenderKnuthScratch.fiberMirror (key T u v)

theorem mirror_key (T : Cell p → Fin n) (u v : Fin n) (x : Cell p) :
    key T u v (mirror T u v x) = key T u v x :=
  BenderKnuthScratch.fiberMirror_key (key T u v) x

theorem mirror_involutive (T : Cell p → Fin n) (u v : Fin n) :
    Function.Involutive (mirror T u v) :=
  BenderKnuthScratch.fiberMirror_involutive (key T u v)

theorem mirror_outside {T : Cell p → Fin n} {u v : Fin n} {x : Cell p}
    (hx : ¬ Active T u v x) : mirror T u v x = x :=
  (key_fiber_outside hx).1 (mirror_key T u v x)

theorem mirror_free {T : Cell p → Fin n} {u v : Fin n} {x : Cell p}
    (hx : Active T u v x) (lx : ¬ Locked T u v x) :
    Active T u v (mirror T u v x) ∧ ¬ Locked T u v (mirror T u v x) ∧
      r (mirror T u v x) = r x :=
  (key_fiber_free hx lx).1 (mirror_key T u v x)

theorem mirror_locked {T : Cell p → Fin n} {u v : Fin n} {x : Cell p}
    (hx : Active T u v x) (lx : Locked T u v x) :
    Active T u v (mirror T u v x) ∧ Locked T u v (mirror T u v x) ∧
      c (mirror T u v x) = c x :=
  (key_fiber_locked hx lx).1 (mirror_key T u v x)

private theorem mirror_antitone_same_key {T : Cell p → Fin n} {u v : Fin n} {x y : Cell p}
    (hk : key T u v y = key T u v x) (hxy : x ≤ y) :
    mirror T u v y ≤ mirror T u v x := by
  let a : {z : Cell p // key T u v z = key T u v x} := ⟨x, rfl⟩
  let b : {z : Cell p // key T u v z = key T u v x} := ⟨y, hk⟩
  have hab : a ≤ b := hxy
  have hrev :=
    (BenderKnuthScratch.reverseOrder_spec
      (α := {z : Cell p // key T u v z = key T u v x})).2 hab
  change BenderKnuthScratch.fiberMirror (key T u v) (b : Cell p) ≤
    BenderKnuthScratch.fiberMirror (key T u v) (a : Cell p)
  rw [BenderKnuthScratch.fiberMirror_apply_fiber (key T u v) b,
    BenderKnuthScratch.fiberMirror_apply_fiber (key T u v) a]
  exact hrev

theorem mirror_free_reverses_column {T : Cell p → Fin n} {u v : Fin n} {x y : Cell p}
    (hx : Active T u v x) (hy : Active T u v y)
    (lx : ¬ Locked T u v x) (ly : ¬ Locked T u v y)
    (hr : r x = r y) (hc : c x ≤ c y) :
    c (mirror T u v y) ≤ c (mirror T u v x) := by
  have hk := (key_fiber_free hx lx).2 ⟨hy, ly, hr.symm⟩
  have hxy := (cell_le_same_row hr).2 hc
  have hrow : r (mirror T u v y) = r (mirror T u v x) :=
    (mirror_free hy ly).2.2.trans (hr.symm.trans (mirror_free hx lx).2.2.symm)
  exact (cell_le_same_row hrow).1 (mirror_antitone_same_key hk hxy)

theorem mirror_locked_reverses_row {T : Cell p → Fin n} {u v : Fin n} {x y : Cell p}
    (hx : Active T u v x) (hy : Active T u v y)
    (lx : Locked T u v x) (ly : Locked T u v y)
    (hc : c x = c y) (hr : r x ≤ r y) :
    r (mirror T u v y) ≤ r (mirror T u v x) := by
  have hk := (key_fiber_locked hx lx).2 ⟨hy, ly, hc.symm⟩
  have hxy := (cell_le_same_column hc).2 hr
  have hcol : c (mirror T u v y) = c (mirror T u v x) :=
    (mirror_locked hy ly).2.2.trans (hc.symm.trans (mirror_locked hx lx).2.2.symm)
  exact (cell_le_same_column hcol).1 (mirror_antitone_same_key hk hxy)

noncomputable def transform (T : Cell p → Fin n) (u v : Fin n) (x : Cell p) : Fin n :=
  Equiv.swap u v (T (mirror T u v x))

theorem transform_outside {T : Cell p → Fin n} {u v : Fin n} {x : Cell p}
    (hx : ¬ Active T u v x) : transform T u v x = T x := by
  unfold transform
  rw [mirror_outside hx]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (.inl h)) (fun h => hx (.inr h))

private theorem swap_active_iff {u v a : Fin n} :
    (Equiv.swap u v a = u ∨ Equiv.swap u v a = v) ↔ a = u ∨ a = v := by
  constructor
  · rintro (h | h)
    · exact .inr ((Equiv.swap u v).injective (h.trans (Equiv.swap_apply_right u v).symm))
    · exact .inl ((Equiv.swap u v).injective (h.trans (Equiv.swap_apply_left u v).symm))
  · rintro (h | h)
    · right
      rw [h, Equiv.swap_apply_left]
    · left
      rw [h, Equiv.swap_apply_right]

theorem mirror_active_iff (T : Cell p → Fin n) (u v : Fin n) (x : Cell p) :
    Active T u v (mirror T u v x) ↔ Active T u v x := by
  by_cases hx : Active T u v x
  · have hm : Active T u v (mirror T u v x) := by
      by_cases hl : Locked T u v x
      · exact (mirror_locked hx hl).1
      · exact (mirror_free hx hl).1
    simp only [hx, hm]
  · rw [mirror_outside hx]

theorem transform_active_iff (T : Cell p → Fin n) (u v : Fin n) (x : Cell p) :
    Active (transform T u v) u v x ↔ Active T u v x := by
  change (Equiv.swap u v (T (mirror T u v x)) = u ∨
    Equiv.swap u v (T (mirror T u v x)) = v) ↔ _
  exact swap_active_iff.trans (mirror_active_iff T u v x)

theorem transform_locked_iff (T : Cell p → Fin n) (u v : Fin n) (x : Cell p) :
    Locked (transform T u v) u v x ↔ Locked T u v x := by
  constructor
  · rintro ⟨y, hc, hne, hy⟩
    exact ⟨y, hc, hne, (transform_active_iff T u v y).1 hy⟩
  · rintro ⟨y, hc, hne, hy⟩
    exact ⟨y, hc, hne, (transform_active_iff T u v y).2 hy⟩

theorem transform_key (T : Cell p → Fin n) (u v : Fin n) :
    key (transform T u v) u v = key T u v := by
  funext x
  classical
  simp only [key, transform_active_iff, transform_locked_iff]

theorem transform_mirror (T : Cell p → Fin n) (u v : Fin n) :
    mirror (transform T u v) u v = mirror T u v := by
  unfold mirror
  rw [transform_key]

theorem transform_involutive (u v : Fin n) :
    Function.Involutive (fun T : Cell p → Fin n => transform T u v) := by
  intro T
  funext x
  change Equiv.swap u v (transform T u v (mirror (transform T u v) u v x)) = T x
  rw [transform_mirror]
  change Equiv.swap u v (Equiv.swap u v (T (mirror T u v (mirror T u v x)))) = T x
  rw [mirror_involutive T u v x, Equiv.swap_apply_self]

/-- A strictly ordered column has at most one cell with each label. -/
private theorem same_column_eq_of_value_eq {T : Cell p → Fin n} (g : AdjacentGood T)
    {x y : Cell p} (hc : c x = c y) (ht : T x = T y) : x = y := by
  by_cases hr : r x = r y
  · exact Subtype.ext (Prod.ext hr hc)
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · have h := g.2 x y hc hlt
    rw [ht] at h
    exact (lt_irrefl _ h).elim
  · have h := g.2 y x hc.symm hgt
    rw [ht] at h
    exact (lt_irrefl _ h).elim

private theorem active_column_cases {T : Cell p → Fin n} {u v : Fin n} (g : AdjacentGood T)
    {x y z : Cell p} (hx : Active T u v x) (hy : Active T u v y) (hz : Active T u v z)
    (hc : c y = c x) (hcz : c z = c x) (hne : y ≠ x) : z = x ∨ z = y := by
  have hxy : T x ≠ T y := fun h => hne (same_column_eq_of_value_eq g hc h.symm)
  have he : T z = T x ∨ T z = T y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> simp_all
  exact he.imp (same_column_eq_of_value_eq g hcz)
    (same_column_eq_of_value_eq g (hcz.trans hc.symm))

/-- The antitone permutation of the two active cells of a locked column interchanges them. -/
theorem mirror_locked_partner {T : Cell p → Fin n} {u v : Fin n} (g : AdjacentGood T)
    {x y : Cell p} (hx : Active T u v x) (hy : Active T u v y)
    (hc : c y = c x) (hne : y ≠ x) : mirror T u v x = y := by
  have lx : Locked T u v x := ⟨y, hc, hne, hy⟩
  have ly : Locked T u v y := ⟨x, hc.symm, hne.symm, hx⟩
  have mx := mirror_locked hx lx
  have my := mirror_locked hy ly
  rcases active_column_cases g hx hy mx.1 hc mx.2.2 hne with hmx | hmx
  · have hmy : mirror T u v y = y := by
      rcases active_column_cases g hx hy my.1 hc (my.2.2.trans hc) hne with hmy | hmy
      · exact (hne ((mirror T u v).injective (hmy.trans hmx.symm))).elim
      · exact hmy
    have hr : r x ≠ r y := fun h => hne (Subtype.ext (Prod.ext h.symm hc))
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have h := mirror_locked_reverses_row hx hy lx ly hc.symm hlt.le
      rw [hmx, hmy] at h
      omega
    · have h := mirror_locked_reverses_row hy hx ly lx hc hgt.le
      rw [hmx, hmy] at h
      omega
  · exact hmx

theorem transform_locked {T : Cell p → Fin n} {u v : Fin n} (g : AdjacentGood T)
    {x : Cell p} (hx : Active T u v x) (lx : Locked T u v x) :
    transform T u v x = T x := by
  obtain ⟨y, hc, hne, hy⟩ := lx
  change Equiv.swap u v (T (mirror T u v x)) = T x
  rw [mirror_locked_partner g hx hy hc hne]
  have hxy : T x ≠ T y := fun h => hne (same_column_eq_of_value_eq g hc h.symm)
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all

private theorem swap_pair_antitone {u v a b : Fin n} (hv : v.val = u.val + 1)
    (ha : a = u ∨ a = v) (hb : b = u ∨ b = v) (hab : a ≤ b) :
    Equiv.swap u v b ≤ Equiv.swap u v a := by
  have huv : u < v := by
    change u.val < v.val
    omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] <;> order

theorem transform_good {T : Cell p → Fin n} {u v : Fin n} (g : AdjacentGood T)
    (hv : v.val = u.val + 1) : AdjacentGood (transform T u v) := by
  apply adjacent_preserves g hv
  · intro x hx
    exact transform_outside hx
  · intro x hx lx
    exact transform_locked g hx lx
  · intro x hx
    exact (transform_active_iff T u v x).2 hx
  · intro x y hx hy lx ly hr hc
    have mx := mirror_free hx lx
    have my := mirror_free hy ly
    have hmrow := my.2.2.trans (hr.symm.trans mx.2.2.symm)
    have hmcol := mirror_free_reverses_column hx hy lx ly hr hc
    exact swap_pair_antitone hv my.1 mx.1 (g.1 _ _ hmrow hmcol)

end OMA.BK506584

namespace OMA.BK506584

open Finset OMA.S_mo_506584

variable {n : ℕ} {p : Nat.Partition n}

open Classical in
private noncomputable def fillings (p : Nat.Partition n) (w : ℕ → ℕ) : Finset (Cell p → Fin n) :=
  univ.filter (fun T => AdjacentGood T ∧ ∀ k : Fin n, (univ.filter (fun x => T x = k)).card = w k)

private theorem fillings_card_eq (p : Nat.Partition n) (w : ℕ → ℕ) :
    (fillings p w).card = kostka p w := by
  classical
  unfold fillings kostka
  congr 1
  ext T
  simp [AdjacentGood, and_assoc]

/-- An involution on fillings preserving both orders and acting by the given label swap
on content gives equality of the two Kostka numbers. -/
private theorem kostka_of_switch (u v : Fin n) (f : (Cell p → Fin n) → (Cell p → Fin n))
    (π : (Cell p → Fin n) → Equiv.Perm (Cell p))
    (entry : ∀ T x, f T x = Equiv.swap u v (T (π T x)))
    (invol : Function.Involutive f) (preserves : ∀ T, AdjacentGood T → AdjacentGood (f T))
    (w w' : ℕ → ℕ) (hw : ∀ k : Fin n, w' k = w (Equiv.swap u v k)) :
    kostka p w' = kostka p w := by
  classical
  have transfer {b b' : ℕ → ℕ} (h : ∀ k : Fin n, b' k = b (Equiv.swap u v k))
      (T : Cell p → Fin n) (hT : T ∈ fillings p b) : f T ∈ fillings p b' := by
    obtain ⟨hg, hcount⟩ := (mem_filter.mp hT).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, preserves T hg, ?_⟩
    intro k
    simp only [entry]
    rw [BenderKnuthScratch.relabel_count]
    simpa [h] using hcount ((Equiv.swap u v).symm k)
  have back (k : Fin n) : w k = w' (Equiv.swap u v k) := by simp [hw]
  rw [← fillings_card_eq, ← fillings_card_eq]
  apply Finset.card_bij (fun T _ => f T)
  · intro T hT
    exact transfer back T hT
  · intro T hT U hU h
    exact invol.injective h
  · intro T hT
    exact ⟨f T, transfer hw T hT, invol T⟩

private theorem swapWeight_fin (w : ℕ → ℕ) (u v k : Fin n) :
    (if (k : ℕ) = u then w v else if (k : ℕ) = v then w u else w k) =
      w (Equiv.swap u v k) := by
  by_cases hu : k=u
  · subst k
    simp
  by_cases hv : k=v
  · subst k
    have hne : (v : ℕ) ≠ (u : ℕ) := fun h => hu (Fin.ext h)
    simp [hne]
  have hku : (k : ℕ) ≠ (u : ℕ) := fun h => hu (Fin.ext h)
  have hkv : (k : ℕ) ≠ (v : ℕ) := fun h => hv (Fin.ext h)
  simp [hku, hkv, Equiv.swap_apply_of_ne_of_ne hu hv]

end OMA.BK506584

private def swapWeight (w : Nat → Nat) (a b i : Nat) : Nat :=
  if i = a then w b else if i = b then w a else w i

private theorem allWeightSwaps {n : Nat} (f : (Nat → Nat) → Nat)
    (adj : ∀ (w : Nat → Nat) (a : Nat), a + 1 < n →
      f (swapWeight w a (a + 1)) = f w) :
    ∀ (w : Nat → Nat) (a b : Nat), a < n → b < n → f (swapWeight w a b) = f w := by
  have same (w : Nat → Nat) (a : Nat) : swapWeight w a a = w := by
    funext i
    by_cases h : i = a <;> simp [swapWeight, h]
  have commute (w : Nat → Nat) (a b : Nat) : swapWeight w a b = swapWeight w b a := by
    funext i
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [swapWeight]
  have conjugate (w : Nat → Nat) (a b c : Nat) (hab : a < b) (hbc : b < c) :
      swapWeight (swapWeight (swapWeight w b c) a b) b c = swapWeight w a c := by
    funext i
    have hab' : a ≠ b := by omega
    have hbc' : b ≠ c := by omega
    have hac' : a ≠ c := by omega
    by_cases ha : i = a <;> by_cases hb : i = b <;> by_cases hc : i = c <;>
      simp_all [swapWeight, Ne.symm hab', Ne.symm hbc', Ne.symm hac']
  have increasing : ∀ b a, a ≤ b → b < n → ∀ w, f (swapWeight w a b) = f w := by
    intro b
    induction b with
    | zero =>
      intro a ha _ w
      have : a = 0 := by omega
      subst a
      rw [same]
    | succ b ih =>
      intro a ha bound w
      by_cases last : a = b + 1
      · subst a
        rw [same]
      by_cases neighbor : a = b
      · subst a
        exact adj w b bound
      rw [← conjugate w a b (b + 1) (by omega) (by omega)]
      exact (adj _ b bound).trans ((ih a (by omega) (by omega) _).trans (adj w b bound))
  intro w a b ha hb
  by_cases h : a ≤ b
  · exact increasing b a h hb w
  · rw [commute w a b]
    exact increasing a b (by omega) ha w

open OMA.BK506584 OMA.S_mo_506584 in
theorem OMA.solution : OMA.R_mo_506584_R1.H1 := by
  intro n p
  apply allWeightSwaps (n := n) (kostka p)
  intro w a ha
  let u : Fin n := ⟨a, by omega⟩
  let v : Fin n := ⟨a+1, ha⟩
  apply kostka_of_switch u v (fun T => transform T u v) (fun T => mirror T u v)
    (fun _ _ => rfl) (transform_involutive u v) (fun _ h => transform_good h (by rfl))
  intro k
  exact swapWeight_fin w u v k
