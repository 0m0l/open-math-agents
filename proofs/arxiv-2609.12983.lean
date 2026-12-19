import OMAStatements.S_arxiv_2609_12983

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

/-!
# Rowmotion on alternate Tamari lattices

The proof follows the change of increment in Section 4 of Adenbaum et al.,
*Invariance of rowmotion for variants of the Tamari lattice* (arXiv 2609.12983).
We encode right-flushing by the row in which each column is used. Rotations
then change one coordinate, and the covers give a direct row-by-row sweep
for rowmotion. The cut counts of that sweep describe how reassigning the
columns intertwines rowmotion and changes the up-degree by a difference
that telescopes on each orbit.
-/

open OMA.S_arxiv_2609_12983
open scoped BigOperators

namespace OMA.AltTamari

open scoped Classical

/- An east step of the boundary contributes a column, activated at the height
   of that step. A schedule records the height at which each column is used. -/
variable {C K : Type} [LinearOrder K]

private abbrev Valid (ρ : C ↪ K) (H : C → ℕ) (n : ℕ) (x : C → ℕ) :=
  (∀ c, H c ≤ x c ∧ x c ≤ n) ∧
  ∀ a b, ρ a < ρ b → H a ≤ x b → x a ≤ x b

private abbrev Schedule (ρ : C ↪ K) (H : C → ℕ) (n : ℕ) :=
  {x : C → ℕ // Valid ρ H n x}

variable {ρ : C ↪ K} {H : C → ℕ} {n : ℕ}

/-- All earlier columns that are active at row `i` are used by that row. -/
private def Ready (x : C → ℕ) (c : C) (i : ℕ) : Prop :=
  ∀ a, ρ a < ρ c → H a ≤ i → x a ≤ i

private def Up (x : C → ℕ) (c : C) (i : ℕ) : Prop :=
  x c = i ∧ i < n ∧ ∀ b, ρ c < ρ b → x b ≠ i

private def Down (x : C → ℕ) (c : C) (i : ℕ) : Prop :=
  H c ≤ i ∧ i < x c ∧ Ready (ρ := ρ) (H := H) x c i ∧
    ∀ j, i < j → j < x c → ¬ Ready (ρ := ρ) (H := H) x c j

/-- A cover with label `(c, i)` moves the use of column `c` from row `i` to the next ready row. -/
private def Edge (x y : Schedule ρ H n) (c : C) (i : ℕ) : Prop :=
  x.val c = i ∧ (∀ b, b ≠ c → x.val b = y.val b) ∧
    Down (ρ := ρ) (H := H) y.val c i

private theorem ready_congr {x y : C → ℕ} {c : C} {i : ℕ}
    (h : ∀ a, ρ a < ρ c → x a = y a) :
    Ready (ρ := ρ) (H := H) x c i ↔ Ready (ρ := ρ) (H := H) y c i := by
  unfold Ready
  constructor <;> intro hx a ha hH
  · rw [← h a ha]
    exact hx a ha hH
  · rw [h a ha]
    exact hx a ha hH

private theorem ready_self (x : Schedule ρ H n) (c : C) :
    Ready (ρ := ρ) (H := H) x.val c (x.val c) :=
  fun a h ha => x.property.2 a c h ha

private theorem ready_top (x : Schedule ρ H n) (c : C) :
    Ready (ρ := ρ) (H := H) x.val c n :=
  fun a _ _ => (x.property.1 a).2

private theorem ready_of_later (x : Schedule ρ H n) {b c : C} (h : ρ c < ρ b) :
    Ready (ρ := ρ) (H := H) x.val c (x.val b) :=
  fun a ha hH => x.property.2 a b (ha.trans h) hH

private theorem valid_update [DecidableEq C] (x : Schedule ρ H n) (c : C) (t : ℕ)
    (hH : H c ≤ t) (ht : t ≤ n) (hr : Ready (ρ := ρ) (H := H) x.val c t)
    (hs : ∀ b, ρ c < ρ b → H c ≤ x.val b → t ≤ x.val b) :
    Valid ρ H n (Function.update x.val c t) := by
  constructor
  · intro a
    by_cases h : a = c
    · subst a
      simpa only [Function.update_self] using And.intro hH ht
    · simpa only [Function.update_of_ne h] using x.property.1 a
  · intro a b hab ha
    by_cases h₁ : a = c
    · subst a
      have h₂ : b ≠ c := fun h => (ne_of_lt hab) (congrArg ρ h).symm
      simpa only [Function.update_self, Function.update_of_ne h₂] using
        hs b hab (by simpa only [Function.update_of_ne h₂] using ha)
    · by_cases h₂ : b = c
      · subst b
        simpa only [Function.update_self, Function.update_of_ne h₁] using
          hr a hab (by simpa only [Function.update_self] using ha)
      · simpa only [Function.update_of_ne h₁, Function.update_of_ne h₂] using
          x.property.2 a b hab (by simpa only [Function.update_of_ne h₂] using ha)

private theorem edge_up {x y : Schedule ρ H n} {c : C} {i : ℕ}
    (h : Edge x y c i) : Up (ρ := ρ) (n := n) x.val c i := by
  obtain ⟨hx, hxy, hH, hy, _, _⟩ := h
  refine ⟨hx, hy.trans_le (y.property.1 c).2, ?_⟩
  intro b hcb hb
  have hbc : b ≠ c := fun h => (ne_of_lt hcb) (congrArg ρ h).symm
  have hyb : y.val b = i := (hxy b hbc).symm.trans hb
  have := y.property.2 c b hcb (hyb ▸ hH)
  omega

private theorem exists_edge_up (x : Schedule ρ H n) (c : C) (i : ℕ)
    (h : Up (ρ := ρ) (n := n) x.val c i) : ∃ y, Edge x y c i := by
  classical
  obtain ⟨hx, hi, hlast⟩ := h
  have hExists : ∃ j, i < j ∧ Ready (ρ := ρ) (H := H) x.val c j :=
    ⟨n, hi, ready_top x c⟩
  let j := Nat.find hExists
  have hj : i < j ∧ Ready (ρ := ρ) (H := H) x.val c j := Nat.find_spec hExists
  have hH : H c ≤ i := hx ▸ (x.property.1 c).1
  have hjn : j ≤ n := Nat.find_min' hExists ⟨hi, ready_top x c⟩
  have hv := valid_update x c j (hH.trans hj.1.le) hjn hj.2 (by
    intro b hb hHb
    have hc := x.property.2 c b hb hHb
    have hij : i < x.val b := by
      have := hlast b hb
      omega
    exact Nat.find_min' hExists ⟨hij, ready_of_later x hb⟩)
  let y : Schedule ρ H n := ⟨Function.update x.val c j, hv⟩
  have hyc : y.val c = j := Function.update_self c j x.val
  have hxy (b : C) (hb : b ≠ c) : x.val b = y.val b :=
    (Function.update_of_ne hb j x.val).symm
  have hr {t : ℕ} :
      Ready (ρ := ρ) (H := H) x.val c t ↔ Ready (ρ := ρ) (H := H) y.val c t :=
    ready_congr fun a ha => hxy a (fun h => (ne_of_lt ha) (congrArg ρ h))
  refine ⟨y, hx, hxy, hH, hyc ▸ hj.1, hr.mp (hx ▸ ready_self x c), ?_⟩
  intro t hit ht hrt
  exact Nat.find_min hExists (by omega : t < Nat.find hExists) ⟨hit, hr.mpr hrt⟩

private theorem exists_edge_down (y : Schedule ρ H n) (c : C) (i : ℕ)
    (h : Down (ρ := ρ) (H := H) y.val c i) : ∃ x, Edge x y c i := by
  classical
  let x : Schedule ρ H n :=
    ⟨Function.update y.val c i,
      valid_update y c i h.1 (h.2.1.le.trans (y.property.1 c).2) h.2.2.1
        (fun b hb hHb => h.2.1.le.trans (y.property.2 c b hb hHb))⟩
  exact ⟨x, Function.update_self c i y.val, fun _ hb => Function.update_of_ne hb i y.val, h⟩

private theorem edge_up_unique {x y z : Schedule ρ H n} {c : C} {i : ℕ}
    (hy : Edge x y c i) (hz : Edge x z c i) : y = z := by
  have hdiff (b : C) (hb : b ≠ c) := (hy.2.1 b hb).symm.trans (hz.2.1 b hb)
  have hc : y.val c = z.val c := by
    rcases lt_trichotomy (y.val c) (z.val c) with h | h | h
    · exact (hz.2.2.2.2.2 _ hy.2.2.2.1 h
        ((ready_congr fun b hb => hdiff b (fun e => (ne_of_lt hb) (congrArg ρ e))).mp
          (ready_self y c))).elim
    · exact h
    · exact (hy.2.2.2.2.2 _ hz.2.2.2.1 h
        ((ready_congr fun b hb => hdiff b (fun e => (ne_of_lt hb) (congrArg ρ e))).mpr
          (ready_self z c))).elim
  apply Subtype.ext
  funext b
  by_cases hb : b = c
  · simpa only [hb] using hc
  · exact hdiff b hb

private theorem edge_down_unique {x y z : Schedule ρ H n} {c : C} {i : ℕ}
    (hx : Edge x z c i) (hy : Edge y z c i) : x = y := by
  apply Subtype.ext
  funext b
  by_cases hb : b = c
  · simpa only [hb] using hx.1.trans hy.1.symm
  · exact (hx.2.1 b hb).trans (hy.2.1 b hb).symm

private theorem not_up_down (x : Schedule ρ H n) (c : C) (i : ℕ)
    (hu : Up (ρ := ρ) (n := n) x.val c i) :
    ¬ Down (ρ := ρ) (H := H) x.val c i := by
  intro hd
  exact hd.2.1.ne hu.1.symm

private noncomputable def toggleFn (c : C) (i : ℕ) (x : Schedule ρ H n) :
    Schedule ρ H n := by
  classical
  exact if h : ∃ y, Edge x y c i then h.choose
    else if h : ∃ y, Edge y x c i then h.choose else x

private theorem toggleFn_up {x y : Schedule ρ H n} {c : C} {i : ℕ}
    (h : Edge x y c i) : toggleFn c i x = y := by
  classical
  unfold toggleFn
  split
  · rename_i h'
    exact edge_up_unique h'.choose_spec h
  · rename_i h'
    exact (h' ⟨y, h⟩).elim

private theorem toggleFn_down {x y : Schedule ρ H n} {c : C} {i : ℕ}
    (h : Edge x y c i) : toggleFn c i y = x := by
  classical
  have hny : ¬ ∃ z, Edge y z c i := fun ⟨_, hz⟩ => not_up_down y c i (edge_up hz) h.2.2
  unfold toggleFn
  rw [dif_neg hny]
  split
  · rename_i h'
    exact edge_down_unique h'.choose_spec h
  · rename_i h'
    exact (h' ⟨x, h⟩).elim

private theorem toggleFn_idle (x : Schedule ρ H n) (c : C) (i : ℕ)
    (hu : ¬ Up (ρ := ρ) (n := n) x.val c i)
    (hd : ¬ Down (ρ := ρ) (H := H) x.val c i) :
    toggleFn c i x = x := by
  classical
  unfold toggleFn
  rw [dif_neg (fun ⟨_, h⟩ => hu (edge_up h)), dif_neg (fun ⟨_, h⟩ => hd h.2.2)]

private theorem toggleFn_cases (c : C) (i : ℕ) (x : Schedule ρ H n) :
    Edge x (toggleFn c i x) c i ∨ Edge (toggleFn c i x) x c i ∨ toggleFn c i x = x := by
  classical
  by_cases hu : Up (ρ := ρ) (n := n) x.val c i
  · obtain ⟨y, hy⟩ := exists_edge_up x c i hu
    exact Or.inl (toggleFn_up hy ▸ hy)
  · by_cases hd : Down (ρ := ρ) (H := H) x.val c i
    · obtain ⟨y, hy⟩ := exists_edge_down x c i hd
      exact Or.inr (Or.inl (toggleFn_down hy ▸ hy))
    · exact Or.inr (Or.inr (toggleFn_idle x c i hu hd))

private noncomputable def toggle (c : C) (i : ℕ) : Equiv.Perm (Schedule ρ H n) :=
  Function.Involutive.toPerm (f := toggleFn c i) (by
    intro x
    rcases toggleFn_cases c i x with h | h | h
    · exact toggleFn_down h
    · exact toggleFn_up h
    · simp only [h])

private theorem toggle_other (x : Schedule ρ H n) {b c : C} (h : b ≠ c) (i : ℕ) :
    (toggle c i x).val b = x.val b := by
  change (toggleFn c i x).val b = x.val b
  rcases toggleFn_cases c i x with he | he | he
  · exact (he.2.1 b h).symm
  · exact he.2.1 b h
  · rw [he]

private theorem toggle_down_iff (x : Schedule ρ H n) (c : C) (i : ℕ) :
    Down (ρ := ρ) (H := H) (toggle c i x).val c i ↔ Up (ρ := ρ) (n := n) x.val c i := by
  change Down (ρ := ρ) (H := H) (toggleFn c i x).val c i ↔ _
  rcases toggleFn_cases c i x with h | h | h
  · exact iff_of_true h.2.2 (edge_up h)
  · exact iff_of_false (not_up_down _ c i (edge_up h))
      (fun hu => not_up_down x c i hu h.2.2)
  · constructor
    · rw [h]
      intro hd
      obtain ⟨y, hy⟩ := exists_edge_down x c i hd
      have he := (toggleFn_down hy).symm.trans h
      have := hy.2.2.2.1
      rw [← he, hy.1] at this
      exact (lt_irrefl _ this).elim
    · intro hu
      obtain ⟨y, hy⟩ := exists_edge_up x c i hu
      rw [toggleFn_up hy]
      exact hy.2.2

private theorem edge_le {x y : Schedule ρ H n} {c : C} {i : ℕ} (h : Edge x y c i) :
    x ≤ y := by
  intro b
  by_cases hb : b = c
  · subst b
    exact h.1 ▸ h.2.2.2.1.le
  · exact (h.2.1 b hb).le

private theorem edge_covers {x y : Schedule ρ H n} {c : C} {i : ℕ}
    (h : Edge x y c i) : x < y ∧ ∀ z : Schedule ρ H n, x < z → ¬ z < y := by
  have hn : x.val c < y.val c := h.1 ▸ h.2.2.2.1
  refine ⟨lt_of_le_not_ge (edge_le h) (fun h => hn.not_ge (h c)), ?_⟩
  intro z hxz hzy
  have hother (b : C) (hb : b ≠ c) : x.val b = z.val b :=
    le_antisymm (hxz.le b) ((hzy.le b).trans_eq (h.2.1 b hb).symm)
  have hc₁ : i < z.val c := by
    refine lt_of_le_of_ne (h.1 ▸ hxz.le c) ?_
    intro hc
    exact hxz.ne (Subtype.ext (funext fun b => by
      by_cases hb : b = c
      · subst b
        exact h.1.trans hc
      · exact hother b hb))
  have hc₂ : z.val c < y.val c := by
    refine lt_of_le_of_ne (hzy.le c) ?_
    intro hc
    exact hzy.ne (Subtype.ext (funext fun b => by
      by_cases hb : b = c
      · subst b
        exact hc
      · exact (hother b hb).symm.trans (h.2.1 b hb)))
  have hr := (ready_congr (ρ := ρ) (H := H) (fun b hb => by
    have hne : b ≠ c := fun he => (ne_of_lt hb) (congrArg ρ he)
    exact (hother b hne).symm.trans (h.2.1 b hne))).mp (ready_self z c)
  exact h.2.2.2.2.2 _ hc₁ hc₂ hr

private theorem exists_min_rank [Fintype C] (P : C → Prop) (hP : ∃ c, P c)
    (r : C → K) : ∃ c, P c ∧ ∀ b, r b < r c → ¬ P b := by
  classical
  let s := (Finset.univ.filter P).image r
  have hs : s.Nonempty := by
    obtain ⟨c, hc⟩ := hP
    exact ⟨r c, Finset.mem_image_of_mem r (by simp [hc])⟩
  obtain ⟨c, hc, he⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  refine ⟨c, (Finset.mem_filter.mp hc).2, ?_⟩
  intro b hb hPb
  exact hb.not_ge (he ▸ Finset.min'_le s (r b)
    (Finset.mem_image_of_mem r (by simp [hPb])))

private theorem exists_edge_le [Fintype C] {x y : Schedule ρ H n} (h : x < y) :
    ∃ c i z, Edge x z c i ∧ z ≤ y := by
  classical
  have hn : ∃ c, x.val c < y.val c := by
    by_contra! hle
    exact h.not_ge hle
  obtain ⟨d, hdlt, hmin⟩ := exists_min_rank (fun b => x.val b < y.val b) hn
    (fun b => OrderDual.toDual (ρ b))
  have hmax (b : C) (hb : ρ d < ρ b) : x.val b = y.val b :=
    (h.le b).antisymm (not_lt.mp (hmin b hb))
  have hH := (x.property.1 d).1
  obtain ⟨z, hz⟩ := exists_edge_up x d (x.val d)
      ⟨rfl, hdlt.trans_le (y.property.1 d).2, fun b hb heq => by
        have hby : y.val b = x.val d := (hmax b hb).symm.trans heq
        have hdy := y.property.2 d b hb (hby ▸ hH)
        omega⟩
  have hdy : z.val d ≤ y.val d := by
    by_contra! hlt
    have hr' : Ready (ρ := ρ) (H := H) z.val d (y.val d) := by
      intro b hb hHb
      have hne : b ≠ d := fun he => (ne_of_lt hb) (congrArg ρ he)
      rw [← hz.2.1 b hne]
      exact (h.le b).trans (y.property.2 b d hb hHb)
    exact hz.2.2.2.2.2 _ hdlt hlt hr'
  refine ⟨d, _, z, hz, fun b => ?_⟩
  by_cases hb : b = d
  · subst b
    exact hdy
  · exact (hz.2.1 b hb).symm.le.trans (h.le b)

private theorem covers_edge [Fintype C] {x y : Schedule ρ H n}
    (h : x < y ∧ ∀ z : Schedule ρ H n, x < z → ¬ z < y) :
    ∃ c i, Edge x y c i := by
  obtain ⟨c, i, z, hz, hzy⟩ := exists_edge_le h.1
  obtain rfl : z = y := hzy.eq_of_not_lt (h.2 z (edge_covers hz).1)
  exact ⟨c, i, hz⟩

private theorem edge_closure_iff [Fintype C] {x y : Schedule ρ H n} :
    Relation.ReflTransGen (fun x y : Schedule ρ H n => ∃ c i, Edge x y c i) x y ↔
      x ≤ y := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ hxy ih =>
      obtain ⟨c, i, he⟩ := hxy
      exact ih.trans (edge_le he)
  · intro h
    let dist (z : Schedule ρ H n) : ℕ := ∑ c, (y.val c - z.val c)
    suffices haux : ∀ k (z : Schedule ρ H n), dist z = k → z ≤ y →
        Relation.ReflTransGen (fun x y : Schedule ρ H n => ∃ c i, Edge x y c i) z y by
      exact haux _ x rfl h
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hk hzy
      rcases hzy.eq_or_lt with rfl | hz
      · exact .refl
      obtain ⟨c, i, v, he, hv⟩ := exists_edge_le hz
      have hd : dist v < dist z := by
        apply Finset.sum_lt_sum
        · intro b _
          exact Nat.sub_le_sub_left (edge_le he b) _
        · refine ⟨c, Finset.mem_univ _, ?_⟩
          have := (edge_le he) c
          have hh := he.2.2.2.1
          have hvc := hv c
          dsimp at this hvc ⊢
          have hci := he.1
          omega
      exact (Relation.ReflTransGen.single ⟨c, i, he⟩).trans
        (ih _ (hd.trans_eq hk) _ rfl hv)

private def joinLabel (c : C) (i : ℕ) (b : C) : ℕ :=
  if ρ c ≤ ρ b ∧ H c ≤ H b then max (H b) (i + 1) else H b

private theorem joinLabel_valid (hn : ∀ b, H b ≤ n) (c : C) {i : ℕ} (hi : i < n) :
    Valid ρ H n (joinLabel (ρ := ρ) (H := H) c i) := by
  constructor
  · intro b
    dsimp only [joinLabel]
    split <;> have := hn b <;> omega
  · intro a b hab hH
    dsimp only [joinLabel] at hH ⊢
    by_cases ha : ρ c ≤ ρ a ∧ H c ≤ H a
    · have hcb := ha.1.trans hab.le
      by_cases hb : H c ≤ H b
      · rw [if_pos ha, if_pos ⟨hcb, hb⟩]
        rw [if_pos ⟨hcb, hb⟩] at hH
        exact max_le hH (le_max_right _ _)
      · rw [if_neg (fun h => hb h.2)] at hH
        exact (hb (ha.2.trans hH)).elim
    · simpa only [if_neg ha] using hH

private theorem joinLabel_le (hn : ∀ b, H b ≤ n) (x : Schedule ρ H n) (c : C) {i : ℕ}
    (hi : i < n) :
    (⟨joinLabel (ρ := ρ) (H := H) c i, joinLabel_valid hn c hi⟩ : Schedule ρ H n) ≤ x ↔
      i < x.val c := by
  constructor
  · intro h
    have hc := h c
    change joinLabel (ρ := ρ) (H := H) c i c ≤ x.val c at hc
    simp only [joinLabel, le_refl, and_self, if_true, max_le_iff] at hc
    omega
  · intro hc b
    change joinLabel (ρ := ρ) (H := H) c i b ≤ x.val b
    unfold joinLabel
    split
    · rename_i h
      refine max_le (x.property.1 b).1 ?_
      rcases h.1.lt_or_eq with hb | hb
      · exact hc.trans_le (x.property.2 c b hb (h.2.trans (x.property.1 b).1))
      · obtain rfl := ρ.injective hb
        exact hc
    · exact (x.property.1 b).1

/-- The sweep visits higher rows first and uses the column order within each row. -/
private def Earlier (b d : C × ℕ) : Prop :=
  d.2 < b.2 ∨ b.2 = d.2 ∧ ρ b.1 < ρ d.1

private noncomputable def sweep : List (C × ℕ) → Equiv.Perm (Schedule ρ H n)
  | [] => Equiv.refl _
  | (c,i) :: bs => (toggle c i).trans (sweep bs)

private theorem sweep_append (as bs : List (C × ℕ)) :
    sweep (ρ := ρ) (H := H) (n := n) (as ++ bs) = (sweep as).trans (sweep bs) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a
    ext x
    simp [sweep, ih]

private theorem earlier_up (x : Schedule ρ H n) (b a : C × ℕ)
    (h : Earlier (ρ := ρ) b a) :
    Up (ρ := ρ) (n := n) (toggle b.1 b.2 x).val a.1 a.2 ↔ Up (ρ := ρ) (n := n) x.val a.1 a.2 := by
  obtain ⟨c, i⟩ := b
  obtain ⟨d, j⟩ := a
  change j < i ∨ i = j ∧ ρ c < ρ d at h
  have preserve (b : C) (hb : b = d ∨ ρ d < ρ b) :
      (toggle c i x).val b = j ↔ x.val b = j := by
    by_cases he : b = c
    · rcases h with h | ⟨rfl, h⟩
      · subst b
        change (toggleFn c i x).val c = j ↔ _
        rcases toggleFn_cases c i x with he | he | he
        · exact iff_of_false (by have := he.2.2.2.1; omega) (by have := he.1; omega)
        · exact iff_of_false (by have := he.1; omega) (by have := he.2.2.2.1; omega)
        · rw [he]
      · subst b
        rcases hb with rfl | h'
        · exact (lt_irrefl _ h).elim
        · exact (lt_asymm h h').elim
    · rw [toggle_other x he]
  exact and_congr (preserve d (Or.inl rfl)) (and_congr_right fun _ =>
    forall_congr' fun b => forall_congr' fun hb => not_congr (preserve b (Or.inr hb)))

private theorem ready_edge_later {x y : Schedule ρ H n} {c d : C} {i j : ℕ}
    (h : Edge x y d j) (hij : j < i) :
    Ready (ρ := ρ) (H := H) x.val c i ↔ Ready (ρ := ρ) (H := H) y.val c i := by
  refine ⟨?_, fun hr b hb hHb => ((edge_le h) b).trans (hr b hb hHb)⟩
  intro hr b hb hHb
  by_cases he : b = d
  · subst b
    by_contra! ht
    apply h.2.2.2.2.2 i hij ht
    intro b hbd hH
    have hne : b ≠ d := fun he => (ne_of_lt hbd) (congrArg ρ he)
    exact (h.2.1 b hne).symm.le.trans (hr b (hbd.trans hb) hH)
  · exact (h.2.1 b he).symm.le.trans (hr b hb hHb)

private theorem later_down (x : Schedule ρ H n) (a b : C × ℕ)
    (h : Earlier (ρ := ρ) a b) :
    Down (ρ := ρ) (H := H) (toggle b.1 b.2 x).val a.1 a.2 ↔
      Down (ρ := ρ) (H := H) x.val a.1 a.2 := by
  obtain ⟨c, i⟩ := a
  obtain ⟨d, j⟩ := b
  change Down (ρ := ρ) (H := H) (toggleFn d j x).val c i ↔ _
  have aux {x y : Schedule ρ H n} (he : Edge x y d j) :
      Down (ρ := ρ) (H := H) x.val c i ↔ Down (ρ := ρ) (H := H) y.val c i := by
    by_cases hcd : c = d
    · subst d
      have hj : j < i := by
        rcases h with hj | ⟨_, hj⟩
        · exact hj
        · exact (lt_irrefl _ hj).elim
      exact iff_of_false (fun hd => by have := hd.2.1; have := he.1; omega)
        (fun hd => he.2.2.2.2.2 i hj hd.2.1 hd.2.2.1)
    · have hready (t : ℕ) (ht : i ≤ t) :
          Ready (ρ := ρ) (H := H) x.val c t ↔ Ready (ρ := ρ) (H := H) y.val c t := by
        rcases h with hj | ⟨_, hj⟩
        · exact ready_edge_later he (hj.trans_le ht)
        · exact ready_congr fun b hb => he.2.1 b
            (fun he => (lt_asymm hb) (he ▸ hj))
      unfold Down
      rw [he.2.1 c hcd, hready i le_rfl]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun t => forall_congr' fun ht =>
          forall_congr' fun _ => not_congr (hready t ht.le)
  rcases toggleFn_cases d j x with he | he | he
  · exact (aux he).symm
  · exact aux he
  · rw [he]

private theorem sweep_preserves_down (bs : List (C × ℕ)) (a : C × ℕ)
    (h : ∀ b ∈ bs, Earlier (ρ := ρ) a b) (x : Schedule ρ H n) :
    Down (ρ := ρ) (H := H) (sweep bs x).val a.1 a.2 ↔ Down (ρ := ρ) (H := H) x.val a.1 a.2 := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨d, j⟩ := b
    change Down (ρ := ρ) (H := H) (sweep bs (toggle d j x)).val a.1 a.2 ↔ _
    exact (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) _).trans
      (later_down x a (d, j) (h _ List.mem_cons_self))

private theorem sweep_spec (bs : List (C × ℕ)) (a : C × ℕ) (ha : a ∈ bs)
    (h : bs.Pairwise (Earlier (ρ := ρ))) (x : Schedule ρ H n) :
    Down (ρ := ρ) (H := H) (sweep bs x).val a.1 a.2 ↔ Up (ρ := ρ) (n := n) x.val a.1 a.2 := by
  induction bs generalizing x with
  | nil => cases ha
  | cons b bs ih =>
    obtain ⟨d, j⟩ := b
    change Down (ρ := ρ) (H := H) (sweep bs (toggle d j x)).val a.1 a.2 ↔ _
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (sweep_preserves_down bs (d, j) hb _).trans (toggle_down_iff x d j)
    · exact (ih ha hbs _).trans (earlier_up x (d, j) a (hb a ha))

private def boxKey (b : C × ℕ) : ℕᵒᵈ ×ₗ K :=
  toLex (OrderDual.toDual b.2, ρ b.1)

omit [LinearOrder K] in
private theorem boxKey_injective : Function.Injective (boxKey (ρ := ρ)) := by
  intro a b h
  have he := toLex.injective h
  exact Prod.ext (ρ.injective (congrArg Prod.snd he)) (congrArg Prod.fst he)

private theorem boxKey_lt (a b : C × ℕ) :
    boxKey (ρ := ρ) a < boxKey (ρ := ρ) b ↔ Earlier (ρ := ρ) a b := by
  exact Prod.Lex.toLex_lt_toLex

private noncomputable def boxes [Fintype C] (P : ℕ → Prop) : List (C × ℕ) := by
  classical
  letI : LinearOrder (C × ℕ) := LinearOrder.lift' (boxKey (ρ := ρ)) boxKey_injective
  exact ((Finset.univ.product (Finset.range n)).filter fun b : C × ℕ => H b.1 ≤ b.2 ∧ P b.2).sort

private theorem mem_boxes [Fintype C] {P : ℕ → Prop} {b : C × ℕ} :
    b ∈ boxes (ρ := ρ) (H := H) (n := n) P ↔ H b.1 ≤ b.2 ∧ b.2 < n ∧ P b.2 := by
  classical
  simp [boxes, and_assoc, and_left_comm, and_comm]

private theorem pairwise_boxes [Fintype C] (P : ℕ → Prop) :
    (boxes (ρ := ρ) (H := H) (n := n) P).Pairwise (Earlier (ρ := ρ)) := by
  classical
  let : LinearOrder (C × ℕ) := LinearOrder.lift' (boxKey (ρ := ρ)) boxKey_injective
  change (Finset.sort _ (· ≤ ·)).Pairwise (Earlier (ρ := ρ))
  exact (Finset.sortedLT_sort _).pairwise.imp fun h => (boxKey_lt _ _).mp h

private theorem eq_of_sorted_boxes {as bs : List (C × ℕ)}
    (ha : as.Pairwise (Earlier (ρ := ρ))) (hb : bs.Pairwise (Earlier (ρ := ρ)))
    (hm : ∀ a, a ∈ as ↔ a ∈ bs) : as = bs := by
  let : LinearOrder (C × ℕ) := LinearOrder.lift' (boxKey (ρ := ρ)) boxKey_injective
  have has : as.Pairwise (· < ·) := ha.imp fun h => (boxKey_lt _ _).mpr h
  have hbs : bs.Pairwise (· < ·) := hb.imp fun h => (boxKey_lt _ _).mpr h
  exact ((List.perm_ext_iff_of_nodup (has.imp fun h => ne_of_lt h)
    (hbs.imp fun h => ne_of_lt h)).mpr hm).eq_of_pairwise'
      (has.imp fun h => le_of_lt h) (hbs.imp fun h => le_of_lt h)

private theorem boxes_cut [Fintype C] (k : ℕ) :
    boxes (ρ := ρ) (H := H) (n := n) (fun _ => True) =
      boxes (ρ := ρ) (H := H) (n := n) (k ≤ ·) ++ boxes (ρ := ρ) (H := H) (n := n) (· < k) := by
  apply eq_of_sorted_boxes (pairwise_boxes (fun _ => True))
  · apply List.pairwise_append.mpr
    refine ⟨pairwise_boxes _, pairwise_boxes _, ?_⟩
    intro b hb a ha
    exact Or.inl ((mem_boxes.mp ha).2.2.trans_le (mem_boxes.mp hb).2.2)
  · intro a
    simp only [mem_boxes, List.mem_append, and_true]
    omega

private noncomputable def motion [Fintype C] : Equiv.Perm (Schedule ρ H n) :=
  sweep (boxes (ρ := ρ) (H := H) (n := n) fun _ => True)

private theorem down_in_range (x : Schedule ρ H n) (c : C) (i : ℕ)
    (h : Down (ρ := ρ) (H := H) x.val c i) : H c ≤ i ∧ i < n :=
  ⟨h.1, h.2.1.trans_le (x.property.1 c).2⟩

private theorem up_in_range (x : Schedule ρ H n) (c : C) (i : ℕ)
    (h : Up (ρ := ρ) (n := n) x.val c i) : H c ≤ i ∧ i < n :=
  ⟨h.1 ▸ (x.property.1 c).1, h.2.1⟩

private theorem motion_spec [Fintype C] (x : Schedule ρ H n) (c : C) (i : ℕ) :
    Down (ρ := ρ) (H := H) (motion x).val c i ↔ Up (ρ := ρ) (n := n) x.val c i := by
  by_cases h : H c ≤ i ∧ i < n
  · exact sweep_spec _ (c, i) ((mem_boxes (P := fun _ => True)).mpr ⟨h.1, h.2, trivial⟩) (pairwise_boxes _) x
  · exact iff_of_false (fun hd => h (down_in_range _ _ _ hd)) (fun hu => h (up_in_range _ _ _ hu))

private noncomputable def ascendingRows [Fintype C] (x : Schedule ρ H n) (P : ℕ → Prop) :
    Finset (C × ℕ) := by
  classical
  exact (Finset.univ.product (Finset.range n)).filter
    (fun b => P b.2 ∧ Up (ρ := ρ) (n := n) x.val b.1 b.2)

private noncomputable def descendingRows [Fintype C] (x : Schedule ρ H n) : Finset (C × ℕ) := by
  classical
  exact (Finset.univ.product (Finset.range n)).filter
    (fun b => Down (ρ := ρ) (H := H) x.val b.1 b.2)

private theorem mem_ascendingRows [Fintype C] {x : Schedule ρ H n} {P : ℕ → Prop} {b : C × ℕ} :
    b ∈ ascendingRows x P ↔ P b.2 ∧ Up (ρ := ρ) (n := n) x.val b.1 b.2 := by
  rw [ascendingRows, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mk_mem_product (Finset.mem_univ _)
    (Finset.mem_range.mpr h.2.2.1), h⟩⟩

private theorem mem_descendingRows [Fintype C] {x : Schedule ρ H n} {b : C × ℕ} :
    b ∈ descendingRows x ↔ Down (ρ := ρ) (H := H) x.val b.1 b.2 := by
  rw [descendingRows, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Finset.mk_mem_product (Finset.mem_univ _)
    (Finset.mem_range.mpr (down_in_range x _ _ h).2), h⟩⟩

private noncomputable def upWeight [Fintype C] (x : Schedule ρ H n) (P : ℕ → Prop) : ℤ :=
  (ascendingRows x P).card

private theorem upWeight_cut [Fintype C] (x : Schedule ρ H n) (k : ℕ) :
    upWeight x (fun _ => True) = upWeight x (k ≤ ·) + upWeight x (· < k) := by
  classical
  have hd : Disjoint (ascendingRows x (k ≤ ·)) (ascendingRows x (· < k)) := by
    refine Finset.disjoint_left.mpr fun b hb hc => ?_
    exact ((mem_ascendingRows.mp hc).1.not_ge ((mem_ascendingRows.mp hb).1))
  have he : ascendingRows x (fun _ => True) =
      ascendingRows x (k ≤ ·) ∪ ascendingRows x (· < k) := by
    ext b
    simp only [Finset.mem_union, mem_ascendingRows, true_and]
    by_cases h : k ≤ b.2 <;> simp [h, not_lt_of_ge, lt_of_not_ge]
  simp only [upWeight, he, Finset.card_union_of_disjoint hd, Nat.cast_add]

private theorem sweep_clamp (bs : List (C × ℕ)) (k : ℕ)
    (h : ∀ b ∈ bs, k ≤ b.2) (x : Schedule ρ H n) (c : C) :
    min ((sweep bs x).val c) k = min (x.val c) k := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨d, j⟩ := b
    change min ((sweep bs (toggle d j x)).val c) k = _
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    by_cases hc : c = d
    · subst c
      have hk := h (d, j) List.mem_cons_self
      change min ((toggleFn d j x).val d) k = _
      rcases toggleFn_cases d j x with he | he | he
      · rw [min_eq_right (hk.trans he.2.2.2.1.le), min_eq_right (he.1 ▸ hk)]
      · have hk' : k ≤ (toggleFn d j x).val d := he.1.symm ▸ hk
        rw [min_eq_right hk', min_eq_right (hk.trans he.2.2.2.1.le)]
      · rw [he]
    · rw [toggle_other x hc]

private theorem upWeight_preserved_late_early [Fintype C] (bs : List (C × ℕ)) (k : ℕ)
    (h : ∀ b ∈ bs, k ≤ b.2) (x : Schedule ρ H n) :
    upWeight (sweep bs x) (· < k) = upWeight x (· < k) := by
  have he : ascendingRows (sweep bs x) (· < k) = ascendingRows x (· < k) := by
    ext b
    simp only [mem_ascendingRows]
    refine and_congr_right fun hb => ?_
    have hclamp (c : C) :
        (sweep bs x).val c = b.2 ↔ x.val c = b.2 := by
      have := sweep_clamp bs k h x c
      omega
    exact and_congr (hclamp _) (and_congr_right fun _ =>
      forall_congr' fun c => forall_congr' fun _ => not_congr (hclamp c))
  simp only [upWeight, he]

section Counts

variable [Fintype C]

private noncomputable def occupied (x : C → ℕ) (i : ℕ) : Finset C :=
  open Classical in Finset.univ.filter fun c => x c = i

private noncomputable def beforeRow (x : C → ℕ) (i : ℕ) : Finset C :=
  open Classical in Finset.univ.filter fun c => x c < i

private theorem mem_beforeRow (x : C → ℕ) (i : ℕ) (c : C) :
    c ∈ beforeRow x i ↔ x c < i := by
  simp [beforeRow]

private theorem mem_occupied (x : C → ℕ) (i : ℕ) (c : C) :
    c ∈ occupied x i ↔ x c = i := by
  simp [occupied]

private theorem beforeRow_succ (x : C → ℕ) (i : ℕ) :
    beforeRow x (i + 1) = beforeRow x i ∪ occupied x i := by
  classical
  ext c
  simp only [Finset.mem_union, mem_beforeRow, mem_occupied]
  omega

private theorem card_beforeRow_succ (x : C → ℕ) (i : ℕ) :
    (beforeRow x (i + 1)).card = (beforeRow x i).card + (occupied x i).card := by
  classical
  rw [beforeRow_succ, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro c hc hd
  rw [mem_beforeRow] at hc
  rw [mem_occupied] at hd
  omega

private theorem up_iff_row (x : Schedule ρ H n) {i : ℕ} (hi : i < n) :
    (∃ c, Up (ρ := ρ) (n := n) x.val c i) ↔ ∃ c, x.val c = i := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.1⟩
  · intro h
    obtain ⟨c, hc, hlast⟩ := exists_min_rank (fun c => x.val c = i) h
      (fun c => OrderDual.toDual (ρ c))
    exact ⟨c, hc, hi, hlast⟩

private theorem upWeight_as_rows (x : Schedule ρ H n) (P : ℕ → Prop) :
    upWeight x P = ((Finset.range n).filter
      (fun i => P i ∧ (occupied x.val i).Nonempty)).card := by
  classical
  unfold upWeight
  apply congrArg Int.ofNat
  apply Finset.card_bij (fun b _ => b.2)
  · intro b hb
    obtain ⟨hp, h⟩ := mem_ascendingRows.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.2.1, hp,
      ⟨b.1, (mem_occupied _ _ _).mpr h.1⟩⟩
  · intro a ha b hb he
    have hua := (mem_ascendingRows.mp ha).2
    have hub := (mem_ascendingRows.mp hb).2
    refine Prod.ext (ρ.injective ?_) he
    rcases lt_trichotomy (ρ a.1) (ρ b.1) with hab | hab | hab
    · exact (hua.2.2 _ hab (hub.1.trans he.symm)).elim
    · exact hab
    · exact (hub.2.2 _ hab (hua.1.trans he)).elim
  · intro i hi
    obtain ⟨hin, hp, c, hc⟩ := Finset.mem_filter.mp hi
    obtain ⟨d, hd⟩ := (up_iff_row x (Finset.mem_range.mp hin)).mpr
      ⟨c, (mem_occupied _ _ _).mp hc⟩
    exact ⟨(d, i), mem_ascendingRows.mpr ⟨hp, hd⟩, rfl⟩

private theorem edge_occupied_late {x y : Schedule ρ H n} {c : C} {i k j : ℕ}
    (hGuard : ∃ d, ρ d < ρ c ∧ H d = k)
    (he : Edge x y c i) (hi : i < k) (hj : k ≤ j) :
    (occupied x.val j).Nonempty ↔ (occupied y.val j).Nonempty := by
  simp only [Finset.Nonempty, mem_occupied]
  constructor
  · rintro ⟨b, hb⟩
    have hbc : b ≠ c := fun h => by subst b; have := he.1; omega
    exact ⟨b, (he.2.1 b hbc).symm.trans hb⟩
  · rintro ⟨b, hb⟩
    by_cases hbc : b = c
    · subst b
      suffices h : ∃ d, ρ d < ρ c ∧ y.val d = j by
        obtain ⟨d, hdc, hd⟩ := h
        exact ⟨d, (he.2.1 d (fun h => hdc.ne (congrArg ρ h))).trans hd⟩
      rcases hj.eq_or_lt with rfl | hj'
      · obtain ⟨d, hdc, hd⟩ := hGuard
        have hy : y.val d ≤ k := hb ▸ y.property.2 d c hdc (by omega)
        exact ⟨d, hdc, le_antisymm hy (hd ▸ (y.property.1 d).1)⟩
      · have hnot := he.2.2.2.2.2 (j - 1) (by omega) (by omega)
        unfold Ready at hnot
        push Not at hnot
        obtain ⟨d, hdc, hHd, hd⟩ := hnot
        refine ⟨d, hdc, le_antisymm ?_ (by omega)⟩
        exact hb ▸ y.property.2 d c hdc (by omega)
    · exact ⟨b, (he.2.1 b hbc).trans hb⟩

private theorem upWeight_preserved_early_late
    (bs : List (C × ℕ)) (k : ℕ)
    (hGuard : ∀ c, H c < k → ∃ d, ρ d < ρ c ∧ H d = k)
    (h : ∀ b ∈ bs, b.2 < k) (x : Schedule ρ H n) :
    upWeight (sweep bs x) (k ≤ ·) = upWeight x (k ≤ ·) := by
  classical
  induction bs generalizing x with
  | nil => rfl
  | cons a bs ih =>
    obtain ⟨c, i⟩ := a
    change upWeight (sweep bs (toggle c i x)) (k ≤ ·) = _
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have hi : i < k := h (c, i) List.mem_cons_self
    have aux {x y : Schedule ρ H n} (he : Edge x y c i) (j : ℕ) (hj : k ≤ j) :=
      edge_occupied_late (hGuard c (he.2.2.1.trans_lt hi)) he hi hj
    rw [upWeight_as_rows, upWeight_as_rows]
    apply congrArg (fun s : Finset ℕ => (s.card : ℤ))
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right (fun _ => and_congr_right fun hj => ?_)
    change (occupied (toggleFn c i x).val j).Nonempty ↔ _
    rcases toggleFn_cases c i x with he | he | he
    · exact (aux he j hj).symm
    · exact aux he j hj
    · rw [he]

private noncomputable def sortedColumns (ρ : C ↪ K) (s : Finset C) : List C := by
  letI : LinearOrder C := LinearOrder.lift' ρ ρ.injective
  exact s.sort

omit [Fintype C] in
private theorem mem_sortedColumns (ρ : C ↪ K) (s : Finset C) (c : C) :
    c ∈ sortedColumns ρ s ↔ c ∈ s := by
  let : LinearOrder C := LinearOrder.lift' ρ ρ.injective
  exact Finset.mem_sort (· ≤ ·)

omit [Fintype C] in
private theorem pairwise_sortedColumns (ρ : C ↪ K) (s : Finset C) :
    (sortedColumns ρ s).Pairwise (fun a b => ρ a < ρ b) := by
  let : LinearOrder C := LinearOrder.lift' ρ ρ.injective
  exact (Finset.sortedLT_sort s).pairwise

private noncomputable def headColumns (ρ : C ↪ K) (s : Finset C) (k : ℕ) : Finset C :=
  ((sortedColumns ρ s).take k).toFinset

omit [Fintype C] in
private theorem headColumns_subset (ρ : C ↪ K) (s : Finset C) (k : ℕ) :
    headColumns ρ s k ⊆ s := by
  intro c hc
  exact (mem_sortedColumns ρ s c).mp (List.mem_of_mem_take (List.mem_toFinset.mp hc))

omit [Fintype C] in
private theorem card_headColumns (ρ : C ↪ K) (s : Finset C) (k : ℕ) :
    (headColumns ρ s k).card = min k s.card := by
  have hn := (pairwise_sortedColumns ρ s).imp (fun h => fun he => h.ne (congrArg ρ he))
  change ((sortedColumns ρ s).take k).toFinset.card = _
  rw [List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)), List.length_take]
  let : LinearOrder C := LinearOrder.lift' ρ ρ.injective
  rw [sortedColumns, Finset.length_sort]

omit [Fintype C] in
private theorem headColumns_initial {s : Finset C} {k : ℕ} {a b : C}
    (ha : a ∈ s) (hb : b ∈ headColumns ρ s k) (hab : ρ a < ρ b) :
    a ∈ headColumns ρ s k := by
  simp only [headColumns, List.mem_toFinset] at hb ⊢
  by_contra hn
  have ha' : a ∈ (sortedColumns ρ s).drop k := by
    have hh := (mem_sortedColumns ρ s a).mpr ha
    rw [← List.take_append_drop k (sortedColumns ρ s), List.mem_append] at hh
    exact hh.resolve_left hn
  have hpair := pairwise_sortedColumns ρ s
  rw [← List.take_append_drop k (sortedColumns ρ s), List.pairwise_append] at hpair
  exact hab.not_gt (hpair.2.2 b hb a ha')

omit [Fintype C] in
private theorem headColumns_unique {s t u : Finset C}
    (ht : t ⊆ s) (hu : u ⊆ s) (hcard : t.card = u.card)
    (ht' : ∀ a ∈ s, ∀ b ∈ t, ρ a < ρ b → a ∈ t)
    (hu' : ∀ a ∈ s, ∀ b ∈ u, ρ a < ρ b → a ∈ u) :
    t = u := by
  classical
  by_contra hne
  have htu : ¬ t ⊆ u := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  have hut : ¬ u ⊆ t := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  rw [Finset.not_subset] at htu hut
  obtain ⟨a, ha, hau⟩ := htu
  obtain ⟨b, hb, hbt⟩ := hut
  rcases lt_trichotomy (ρ a) (ρ b) with h | h | h
  · exact hau (hu' a (ht ha) b hb h)
  · obtain rfl := ρ.injective h
    exact hau hb
  · exact hbt (ht' b (hu hb) a ha h)

private theorem beforeRow_subset (x : Schedule ρ H n) (i : ℕ) :
    beforeRow x.val i ⊆ beforeRow H i := by
  intro c hc
  exact (mem_beforeRow _ _ _).mpr ((x.property.1 c).1.trans_lt ((mem_beforeRow _ _ _).mp hc))

private theorem occupied_initial (x : Schedule ρ H n) (i : ℕ) {a b : C}
    (ha : a ∈ beforeRow H (i + 1) \ beforeRow x.val i)
    (hb : b ∈ occupied x.val i) (hab : ρ a < ρ b) : a ∈ occupied x.val i := by
  classical
  obtain ⟨ha, ha'⟩ := Finset.mem_sdiff.mp ha
  have hHi := (mem_beforeRow _ _ _).mp ha
  have hbi := (mem_occupied _ _ _).mp hb
  have hai := not_lt.mp (mt (mem_beforeRow _ _ _).mpr ha')
  have := x.property.2 a b hab (by omega)
  exact (mem_occupied _ _ _).mpr (by omega)

private theorem occupied_subset (x : Schedule ρ H n) (i : ℕ) :
    occupied x.val i ⊆ beforeRow H (i + 1) \ beforeRow x.val i := by
  classical
  intro c hc
  have he := (mem_occupied _ _ _).mp hc
  have hh := (x.property.1 c).1
  exact Finset.mem_sdiff.mpr ⟨(mem_beforeRow _ _ _).mpr (by omega),
    mt (mem_beforeRow _ _ _).mp (by omega)⟩

private theorem beforeRow_determines (x y : Schedule ρ H n)
    (h : ∀ i, (beforeRow x.val i).card = (beforeRow y.val i).card) : x = y := by
  classical
  have he (i : ℕ) : beforeRow x.val i = beforeRow y.val i := by
    induction i with
    | zero => ext c; simp [mem_beforeRow]
    | succ i ih =>
      rw [beforeRow_succ, beforeRow_succ, ih]
      congr 1
      refine headColumns_unique (s := beforeRow H (i + 1) \ beforeRow x.val i)
        (occupied_subset x i) (by rw [ih]; exact occupied_subset y i) ?_
        (fun a ha b hb => occupied_initial x i ha hb)
        (fun a ha b hb => occupied_initial y i (ih ▸ ha) hb)
      have := h (i + 1)
      rw [card_beforeRow_succ, card_beforeRow_succ, h i] at this
      exact Nat.add_left_cancel this
  apply Subtype.ext
  funext c
  have hcmp (i : ℕ) : x.val c < i ↔ y.val c < i := by
    rw [← mem_beforeRow, he i, mem_beforeRow]
  exact le_antisymm (Nat.lt_succ_iff.mp ((hcmp _).mpr (Nat.lt_succ_self _)))
    (Nat.lt_succ_iff.mp ((hcmp _).mp (Nat.lt_succ_self _)))

/-- Cumulative counts specify how many columns have been used strictly below each row. -/
private def CountValid (H : C → ℕ) (n : ℕ) (g : ℕ → ℕ) : Prop :=
  g 0 = 0 ∧ Monotone g ∧ g (n + 1) = Fintype.card C ∧
  ∀ i, g i ≤ (beforeRow H i).card

private theorem countValid_of_schedule (x : Schedule ρ H n) :
    CountValid H n (fun i => (beforeRow x.val i).card) := by
  refine ⟨by simp [beforeRow], ?_, ?_, fun i => Finset.card_le_card (beforeRow_subset x i)⟩
  · intro i j hij
    apply Finset.card_le_card
    intro c hc
    exact (mem_beforeRow _ _ _).mpr (((mem_beforeRow _ _ _).mp hc).trans_le hij)
  · change (beforeRow x.val (n + 1)).card = _
    rw [show beforeRow x.val (n + 1) = Finset.univ by
      ext c
      simp only [mem_beforeRow, Finset.mem_univ, iff_true, Nat.lt_succ_iff]
      exact (x.property.1 c).2]
    exact Finset.card_univ

/-- Use the first available columns at each row to realize the prescribed cumulative counts. -/
private noncomputable def roster (ρ : C ↪ K) (H : C → ℕ) (g : ℕ → ℕ) : ℕ → Finset C
  | 0 => ∅
  | i + 1 => open Classical in
    roster ρ H g i ∪ headColumns ρ (beforeRow H (i + 1) \ roster ρ H g i) (g (i + 1) - g i)

private theorem roster_mono (g : ℕ → ℕ) : Monotone (roster ρ H g) := by
  classical
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left

private theorem roster_subset (g : ℕ → ℕ) (i : ℕ) :
    roster ρ H g i ⊆ beforeRow H i := by
  classical
  induction i with
  | zero => exact Finset.empty_subset _
  | succ i ih =>
    apply Finset.union_subset
    · intro c hc
      exact (mem_beforeRow _ _ _).mpr (Nat.lt_succ_of_lt ((mem_beforeRow _ _ _).mp (ih hc)))
    · exact (headColumns_subset ρ _ _).trans Finset.sdiff_subset

private theorem card_roster {g : ℕ → ℕ} (hg : CountValid H n g) (i : ℕ) :
    (roster ρ H g i).card = g i := by
  classical
  induction i with
  | zero => exact hg.1.symm
  | succ i ih =>
    have hsub : roster ρ H g i ⊆ beforeRow H (i + 1) :=
      fun c hc => (mem_beforeRow _ _ _).mpr (Nat.lt_succ_of_lt ((mem_beforeRow _ _ _).mp (roster_subset g i hc)))
    have hd : Disjoint (roster ρ H g i)
        (headColumns ρ (beforeRow H (i + 1) \ roster ρ H g i) (g (i + 1) - g i)) := by
      refine Finset.disjoint_left.mpr fun c hc hhead => ?_
      exact (Finset.mem_sdiff.mp (headColumns_subset ρ _ _ hhead)).2 hc
    rw [roster]
    rw [Finset.card_union_of_disjoint hd, card_headColumns, Finset.card_sdiff_of_subset hsub, ih]
    have hm : g i ≤ g (i + 1) := hg.2.1 (Nat.le_succ i)
    have hb := hg.2.2.2 (i + 1)
    change g i + min (g (i + 1) - g i) ((beforeRow H (i + 1)).card - g i) = g (i + 1)
    omega

private theorem realize {g : ℕ → ℕ} (hg : CountValid H n g) :
    ∃ x : Schedule ρ H n, ∀ i, (beforeRow x.val i).card = g i := by
  classical
  have hfull : roster ρ H g (n + 1) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [card_roster hg, hg.2.2.1]
    exact le_rfl
  have hEx (c : C) : ∃ i, c ∈ roster ρ H g (i + 1) :=
    ⟨n, by rw [hfull]; exact Finset.mem_univ c⟩
  let x (c : C) := Nat.find (hEx c)
  have hx (c : C) (i : ℕ) : c ∈ roster ρ H g i ↔ x c < i := by
    cases i with
    | zero => simp [roster]
    | succ i =>
      exact ⟨fun h => Nat.lt_succ_iff.mpr (Nat.find_min' (hEx c) h),
        fun h => roster_mono g (Nat.succ_le_succ (Nat.lt_succ_iff.mp h)) (Nat.find_spec (hEx c))⟩
  have hv : Valid ρ H n x := by
    constructor
    · intro c
      have hh := roster_subset g (x c + 1) (Nat.find_spec (hEx c))
      exact ⟨Nat.lt_succ_iff.mp ((mem_beforeRow _ _ _).mp hh), Nat.lt_succ_iff.mp ((hx c _).mp
        (by rw [hfull]; exact Finset.mem_univ _))⟩
    · intro a b hab hH
      by_contra! hlt
      have ha : a ∉ roster ρ H g (x b + 1) := mt (hx _ _).mp (by omega)
      have haj : a ∈ beforeRow H (x b + 1) \ roster ρ H g (x b) := Finset.mem_sdiff.mpr
        ⟨(mem_beforeRow _ _ _).mpr (by omega), mt (hx _ _).mp (by omega)⟩
      have hb := Nat.find_spec (hEx b)
      change b ∈ roster ρ H g (x b + 1) at hb
      rw [roster] at hb
      have hbh := (Finset.mem_union.mp hb).resolve_left (mt (hx b _).mp (lt_irrefl _))
      exact ha (Finset.mem_union_right _ (headColumns_initial haj hbh hab))
  refine ⟨⟨x, hv⟩, fun i => ?_⟩
  have he : beforeRow x i = roster ρ H g i := by ext c; rw [mem_beforeRow, hx]
  exact congrArg Finset.card he |>.trans (card_roster hg i)

private noncomputable def countEquiv :
    Schedule ρ H n ≃ {g : ℕ → ℕ // CountValid H n g} :=
  Equiv.ofBijective (fun x => ⟨fun i => (beforeRow x.val i).card, countValid_of_schedule x⟩)
    ⟨fun _ _ h => beforeRow_determines _ _ (congrFun (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨s, hs⟩ := realize (ρ := ρ) x.property
        exact ⟨s, Subtype.ext (funext hs)⟩⟩

variable {ρ' : C ↪ K}

/-- Reassign the columns in a different order with the same cumulative counts. -/
private noncomputable def flush : Schedule ρ H n ≃ Schedule ρ' H n :=
  countEquiv.trans countEquiv.symm

private theorem flush_count (x : Schedule ρ H n) (i : ℕ) :
    (beforeRow (flush (ρ' := ρ') x).val i).card = (beforeRow x.val i).card := by
  exact congrFun (congrArg Subtype.val (countEquiv.apply_symm_apply (countEquiv x))) i

private theorem flush_weight (x : Schedule ρ H n) (P : ℕ → Prop) :
    upWeight (flush (ρ' := ρ') x) P = upWeight x P := by
  classical
  rw [upWeight_as_rows, upWeight_as_rows]
  apply congrArg (fun s : Finset ℕ => (s.card : ℤ))
  ext i
  have hc := flush_count (ρ' := ρ') x (i + 1)
  rw [card_beforeRow_succ, card_beforeRow_succ, flush_count] at hc
  simp only [Finset.mem_filter, ← Finset.card_pos, Nat.add_left_cancel hc]

end Counts

section Transfer

variable [Fintype C]
variable {L : Type} [Lattice L]

omit [Fintype C] in
private theorem label_of_edge (e : L ≃o Schedule ρ H n) {a b : L} {c : C} {i : ℕ}
    (h : Edge (e a) (e b) c i) :
    ∃ j, Label a b j ∧ (e j).val = joinLabel (ρ := ρ) (H := H) c i := by
  have hh := edge_covers h
  have hcov : Covers a b :=
    ⟨e.lt_iff_lt.mp hh.1, fun z haz hzb => hh.2 (e z) (e.lt_iff_lt.mpr haz) (e.lt_iff_lt.mpr hzb)⟩
  have hi := (down_in_range _ _ _ h.2.2).2
  have hn (d : C) := ((e a).property.1 d).1.trans ((e a).property.1 d).2
  let j : Schedule ρ H n := ⟨joinLabel (ρ := ρ) (H := H) c i, joinLabel_valid hn c hi⟩
  have hJ (z : L) : j ≤ e z ↔ i < (e z).val c := joinLabel_le hn (e z) c hi
  have hset (z : L) : z ⊔ a = b ↔ z ≤ b ∧ ¬ z ≤ a := by
    constructor
    · intro he
      refine ⟨he ▸ le_sup_left, ?_⟩
      intro hz
      exact hcov.1.ne (by rwa [sup_eq_right.mpr hz] at he)
    · rintro ⟨hzb, hza⟩
      have hh₁ : a < z ⊔ a := lt_of_le_of_ne le_sup_right fun he => hza (he ▸ le_sup_left)
      exact (sup_le hzb hcov.1.le).eq_of_not_lt (hcov.2 _ hh₁)
  have hc' (z : L) (hz : z ≤ b) : ¬ z ≤ a ↔ i < (e z).val c := by
    constructor
    · intro hza
      by_contra! hci
      apply hza
      apply e.le_iff_le.mp
      intro d
      by_cases hd : d = c
      · subst d
        exact h.1.symm ▸ hci
      · exact ((e.le_iff_le.mpr hz) d).trans_eq (h.2.1 d hd).symm
    · intro hci hza
      exact hci.not_ge ((e.le_iff_le.mpr hza c).trans_eq h.1)
  have he : e (e.symm j) = j := e.apply_symm_apply j
  refine ⟨e.symm j, ⟨hcov, ?_, ?_⟩, congrArg Subtype.val he⟩
  · apply (hset _).mpr
    have hjb : e.symm j ≤ b := by
      apply e.le_iff_le.mp
      rw [he]
      exact (hJ _).mpr h.2.2.2.1
    refine ⟨hjb, (hc' _ hjb).mpr ?_⟩
    exact (hJ _).mp he.symm.le
  · intro z hz
    have hS := (hset _).mp hz
    apply e.le_iff_le.mp
    rw [he]
    exact (hJ _).mpr ((hc' _ hS.1).mp hS.2)

private theorem label_characterization (e : L ≃o Schedule ρ H n) (a b j : L) :
    Label a b j ↔ ∃ c i, Edge (e a) (e b) c i ∧
      (e j).val = joinLabel (ρ := ρ) (H := H) c i := by
  have hc (h : Covers a b) :
      ∃ c i, Edge (e a) (e b) c i := by
    apply covers_edge
    refine ⟨e.lt_iff_lt.mpr h.1, ?_⟩
    intro z h₁ h₂
    exact h.2 (e.symm z) (by simpa using e.symm.lt_iff_lt.mpr h₁)
      (by simpa using e.symm.lt_iff_lt.mpr h₂)
  constructor
  · intro h
    obtain ⟨c, i, he⟩ := hc h.1
    obtain ⟨j', hj', hjv⟩ := label_of_edge e he
    exact ⟨c, i, he, by rw [h.2.unique hj'.2]; exact hjv⟩
  · rintro ⟨c, i, h, hj⟩
    obtain ⟨j', hj', hjv⟩ := label_of_edge e h
    obtain rfl : j = j' := e.injective (Subtype.ext (hj.trans hjv.symm))
    exact hj'

private noncomputable def transportMotion (e : L ≃o Schedule ρ H n) : Equiv.Perm L :=
  (e.toEquiv.trans motion).trans e.symm.toEquiv

private theorem transportMotion_apply (e : L ≃o Schedule ρ H n) (x : L) :
    e (transportMotion e x) = motion (e x) :=
  e.apply_symm_apply _

private theorem transportMotion_row (e : L ≃o Schedule ρ H n) :
    IsRowmotion (transportMotion e) := by
  intro x j
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨c, i, he, hj⟩ := (label_characterization e x z j).mp hz
    obtain ⟨s, hs⟩ := exists_edge_down (motion (e x)) c i ((motion_spec _ _ _).mpr (edge_up he))
    exact ⟨e.symm s, (label_characterization e _ _ _).mpr
      ⟨c, i, by rwa [transportMotion_apply, e.apply_symm_apply], hj⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨c, i, he, hj⟩ := (label_characterization e _ _ _).mp hz
    rw [transportMotion_apply] at he
    obtain ⟨s, hs⟩ := exists_edge_up (e x) c i ((motion_spec _ _ _).mp he.2.2)
    exact ⟨e.symm s, (label_characterization e _ _ _).mpr
      ⟨c, i, by rwa [e.apply_symm_apply], hj⟩⟩

omit [Fintype C] in
private theorem edge_down_coord_unique {x y : Schedule ρ H n} {c d : C} {i j : ℕ}
    (h : Edge x y c i) (h' : Edge x y d j) : c = d ∧ i = j := by
  by_cases hc : c = d
  · subst d
    exact ⟨rfl, h.1.symm.trans h'.1⟩
  · exact (h.2.2.2.1.ne (h.1.symm.trans (h'.2.1 c hc))).elim

private theorem degree_eq_labels [Fintype L] (e : L ≃o Schedule ρ H n) (x : L) :
    downDegree x = (descendingRows (e x)).card := by
  classical
  let S : Set L := {y | Covers y x}
  let T : Set (C × ℕ) := ↑(descendingRows (e x))
  have hs (y : S) : ∃ c i, Edge (e y.val) (e x) c i := by
    apply covers_edge
    have hcov : Covers y.val x := y.property
    refine ⟨e.lt_iff_lt.mpr hcov.1, ?_⟩
    intro z h₁ h₂
    exact hcov.2 (e.symm z)
      (by simpa using e.symm.lt_iff_lt.mpr h₁) (by simpa using e.symm.lt_iff_lt.mpr h₂)
  let f (y : S) : T :=
    ⟨((hs y).choose, (hs y).choose_spec.choose),
      mem_descendingRows.mpr (hs y).choose_spec.choose_spec.2.2⟩
  have hf (y : S) : Edge (e y.val) (e x) (f y).val.1 (f y).val.2 :=
    (hs y).choose_spec.choose_spec
  have hbij : Function.Bijective f := by
    constructor
    · intro a b he
      apply Subtype.ext
      apply e.injective
      exact edge_down_unique (hf a) (he ▸ hf b)
    · rintro ⟨⟨c, i⟩, hb⟩
      obtain ⟨y, hy⟩ := exists_edge_down (e x) c i (mem_descendingRows.mp hb)
      have hh := edge_covers hy
      let z : S := ⟨e.symm y, ⟨by simpa using e.symm.lt_iff_lt.mpr hh.1, fun u hu huv =>
        hh.2 (e u) (by simpa using e.lt_iff_lt.mpr hu) (e.lt_iff_lt.mpr huv)⟩⟩
      have h := hf z
      change Edge (e (e.symm y)) (e x) _ _ at h
      rw [e.apply_symm_apply] at h
      obtain ⟨hc, hi⟩ := edge_down_coord_unique h hy
      exact ⟨z, Subtype.ext (Prod.ext hc hi)⟩
  change S.ncard = _
  rw [Set.ncard_congr' (Equiv.ofBijective f hbij)]
  exact Set.ncard_coe_finset _

private theorem degree_eq_upWeight [Fintype L] (e : L ≃o Schedule ρ H n) (x : L) :
    (downDegree (transportMotion e x) : ℤ) = upWeight (e x) (fun _ => True) := by
  have he : descendingRows (motion (e x)) = ascendingRows (e x) (fun _ => True) := by
    ext b
    simpa only [mem_descendingRows, mem_ascendingRows, true_and] using motion_spec (e x) b.1 b.2
  rw [degree_eq_labels e, transportMotion_apply, he]
  rfl

end Transfer

private def Conjugate {A B : Type} (r : Equiv.Perm A) (s : Equiv.Perm B) (a : A → ℤ)
    (b : B → ℤ) : Prop :=
  ∃ (f : A ≃ B) (p : A → ℤ), (∀ x, f (r x) = s (f x)) ∧
    ∀ x, b (f x) - a x = p (r x) - p x

private theorem conjugate_trans {A B D : Type} {r : Equiv.Perm A} {s : Equiv.Perm B}
    {t : Equiv.Perm D} {a : A → ℤ} {b : B → ℤ} {d : D → ℤ}
    (h₁ : Conjugate r s a b) (h₂ : Conjugate s t b d) : Conjugate r t a d := by
  obtain ⟨f, p, hf, hp⟩ := h₁
  obtain ⟨g, q, hg, hq⟩ := h₂
  refine ⟨f.trans g, fun x => p x + q (f x), fun x => ?_, fun x => ?_⟩
  · simp only [Equiv.trans_apply, hf, hg]
  · have hq' := hq (f x)
    change d (g (f x)) - a x = _
    rw [← hf] at hq'
    linarith [hp x]

private theorem conjugate_symm {A B : Type} {r : Equiv.Perm A} {s : Equiv.Perm B}
    {a : A → ℤ} {b : B → ℤ} (h : Conjugate r s a b) : Conjugate s r b a := by
  obtain ⟨f, p, hf, hp⟩ := h
  refine ⟨f.symm, fun x => -(p (f.symm x)), fun x => ?_, fun x => ?_⟩
  · apply f.injective
    simp [hf]
  · have hx : f.symm (s x) = r (f.symm x) := by
      apply f.injective
      simp [hf]
    dsimp only
    rw [hx]
    have h' := hp (f.symm x)
    rw [f.apply_symm_apply] at h'
    linarith

private theorem edge_beforeRow [Fintype C] {x y : Schedule ρ H n} {c : C} {i : ℕ}
    (h : Edge x y c i) (j : ℕ) :
    (beforeRow y.val j).card + (if i < j ∧ j ≤ y.val c then 1 else 0) =
      (beforeRow x.val j).card := by
  split
  · rename_i h'
    have he : beforeRow x.val j = insert c (beforeRow y.val j) := by
      ext b
      by_cases hb : b = c
      · subst b
        simp [mem_beforeRow, h.1, h'.1]
      · simp [mem_beforeRow, hb, h.2.1 b hb]
    have hn : c ∉ beforeRow y.val j := by simp [mem_beforeRow, h'.2.not_gt]
    rw [he, Finset.card_insert_of_notMem hn]
  · rename_i hn
    have he : beforeRow x.val j = beforeRow y.val j := by
      ext b
      by_cases hb : b = c
      · subst b
        simp only [mem_beforeRow, h.1]
        have := h.2.2.2.1
        omega
      · simp [mem_beforeRow, h.2.1 b hb]
    simp [he]

section Suffix

variable [Fintype C] {σ : C ↪ K} {k : ℕ}

/-- At or above the cut, the used heights are weakly increasing in the column order. -/
private abbrev TailBound (ρ : C ↪ K) (H : C → ℕ) (k : ℕ) :=
  ∀ a b, ρ a < ρ b → H a ≤ max k (H b)

private abbrev EarlyAgree (ρ σ : C ↪ K) (H : C → ℕ) (k : ℕ) :=
  ∀ a b, H a < k → H b < k → (ρ a < ρ b ↔ σ a < σ b)

private noncomputable abbrev cut {ρ : C ↪ K} {H : C → ℕ} {n : ℕ} (x : Schedule ρ H n) (i : ℕ) :=
  (beforeRow x.val i).card

private theorem cut_succ (x : Schedule ρ H n) (i : ℕ) :
    cut x (i + 1) = cut x i + (occupied x.val i).card :=
  card_beforeRow_succ x.val i

private noncomputable def upper (k : ℕ) : Equiv.Perm (Schedule ρ H n) :=
  sweep (boxes (ρ := ρ) (H := H) (n := n) (k ≤ ·))

private theorem upper_clamp (x : Schedule ρ H n) (c : C) :
    min ((upper k x).val c) k = min (x.val c) k :=
  sweep_clamp _ k (fun _ hb => (mem_boxes.mp hb).2.2) x c

private theorem clamp_lt {a b k : ℕ} (h : min a k = min b k) {j : ℕ} (hj : j ≤ k) :
    a < j ↔ b < j := by omega

private theorem clamp_eq {a b k : ℕ} (h : min a k = min b k) {j : ℕ} (hj : j < k) :
    a = j ↔ b = j := by omega

private theorem upper_cut_le (x : Schedule ρ H n) (j : ℕ) (hj : j ≤ k) :
    cut (upper k x) j = cut x j := by
  apply congrArg Finset.card
  ext c
  simp only [mem_beforeRow]
  exact clamp_lt (upper_clamp x c) hj

private theorem upper_spec (x : Schedule ρ H n) (c : C) {i : ℕ} (hi : k ≤ i) :
    Down (ρ := ρ) (H := H) (upper k x).val c i ↔ Up (ρ := ρ) (n := n) x.val c i := by
  by_cases h : H c ≤ i ∧ i < n
  · exact sweep_spec _ (c, i) ((mem_boxes (P := (k ≤ ·))).mpr ⟨h.1, h.2, hi⟩)
      (pairwise_boxes _) x
  · exact iff_of_false (fun hd => h (down_in_range _ _ _ hd)) (fun hu => h (up_in_range _ _ _ hu))

private theorem flush_clamp (h : EarlyAgree ρ σ H k) (x : Schedule ρ H n) (c : C) :
    min ((flush (ρ' := σ) x).val c) k = min (x.val c) k := by
  let y := flush (ρ' := σ) x
  have he (j : ℕ) (hj : j ≤ k) : beforeRow x.val j = beforeRow y.val j := by
    induction j with
    | zero => ext a; simp [mem_beforeRow]
    | succ j ih =>
      have hj' : j < k := hj
      specialize ih hj'.le
      rw [beforeRow_succ, beforeRow_succ, ih]
      congr 1
      refine headColumns_unique (ρ := ρ) (s := beforeRow H (j + 1) \ beforeRow x.val j)
        (occupied_subset x j) (by rw [ih]; exact occupied_subset y j) ?_
        (fun a ha b hb => occupied_initial x j ha hb) ?_
      · have hh := flush_count (ρ' := σ) x (j + 1)
        change cut y (j + 1) = cut x (j + 1) at hh
        rw [cut_succ, cut_succ, show cut y j = cut x j from flush_count x j] at hh
        exact (Nat.add_left_cancel hh).symm
      · intro a ha b hb hab
        have ha' := (mem_beforeRow _ _ _).mp (Finset.mem_sdiff.mp ha).1
        have hb' := (mem_occupied _ _ _).mp hb
        have hHa : H a < k := ha'.trans_le hj
        have hHb : H b < k := ((y.property.1 b).1.trans_eq hb').trans_lt hj'
        exact occupied_initial y j (ih ▸ ha) hb ((h a b hHa hHb).mp hab)
  have hc (j : ℕ) (hj : j ≤ k) : x.val c < j ↔ y.val c < j := by
    rw [← mem_beforeRow, he j hj, mem_beforeRow]
  change min (y.val c) k = min (x.val c) k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hh := hc (min (x.val c) k) (min_le_right _ _)
    omega
  · have hh := hc (min (y.val c) k) (min_le_right _ _)
    omega

omit [Fintype C] in
private theorem late_mono (h : TailBound ρ H k) (x : Schedule ρ H n) {a b : C}
    (hab : ρ a < ρ b) (hb : k ≤ x.val b) : x.val a ≤ x.val b :=
  x.property.2 a b hab ((h a b hab).trans (max_le hb (x.property.1 b).1))

omit [Fintype C] in
private theorem late_down_iff (h : TailBound ρ H k) (x : Schedule ρ H n) {c : C} {i : ℕ} (hi : k ≤ i) :
    Down (ρ := ρ) (H := H) x.val c i ↔
      H c ≤ i ∧ x.val c = i + 1 ∧ ∀ a, ρ a < ρ c → x.val a ≤ i := by
  constructor
  · intro hd
    have hh (a : C) (ha : ρ a < ρ c) : x.val a ≤ i :=
      hd.2.2.1 a ha ((h a c ha).trans (max_le hi hd.1))
    refine ⟨hd.1, ?_, hh⟩
    by_contra hne
    exact hd.2.2.2 (i + 1) (by omega) (by have := hd.2.1; omega)
      (fun a ha _ => (hh a ha).trans (Nat.le_succ i))
  · rintro ⟨hH, he, hh⟩
    exact ⟨hH, by omega, fun a ha _ => hh a ha, fun j h₁ h₂ => by omega⟩

private theorem upper_le_characterization (h : TailBound ρ H k) (x : Schedule ρ H n)
    {c : C} {t : ℕ} (ht : k ≤ t) (hH : H c ≤ t) (hl : k ≤ x.val c) :
    (upper k x).val c ≤ t ↔ ¬ ∃ a r, ρ a ≤ ρ c ∧ t ≤ r ∧ Up (ρ := ρ) (n := n) x.val a r := by
  let y := upper k x
  have hh (d : C) : k ≤ y.val d ↔ k ≤ x.val d := by
    simpa only [not_lt] using not_congr (clamp_lt (upper_clamp x d) le_rfl)
  constructor
  · intro hy
    rintro ⟨a, r, ha, hr, hu⟩
    have rlt : r < y.val a := ((upper_spec x a (ht.trans hr)).mpr hu).2.1
    change y.val c ≤ t at hy
    have hle : y.val a ≤ y.val c := by
      rcases ha.lt_or_eq with ha | ha
      · exact late_mono h y ha ((hh c).mpr hl)
      · rw [ρ.injective ha]
    omega
  · intro hn
    by_contra! hct
    obtain ⟨a, ha, hmin⟩ := exists_min_rank
      (fun a => k ≤ y.val a ∧ t < y.val a ∧ ρ a ≤ ρ c) ⟨c, (hh c).mpr hl, hct, le_rfl⟩ ρ
    have hprev (b : C) (hb : ρ b < ρ a) : y.val b ≤ t := by
      by_contra! hh
      exact hmin b hb ⟨ht.trans hh.le, hh, hb.le.trans ha.2.2⟩
    have hHa : H a ≤ t := by
      rcases ha.2.2.lt_or_eq with hlt | he
      · exact (h a c hlt).trans (max_le ht hH)
      · rwa [ρ.injective he]
    let r := y.val a - 1
    have hlt := ha.2.1
    have hrt : t ≤ r := by dsimp [r]; omega
    have h₀ : Down (ρ := ρ) (H := H) y.val a r :=
      (late_down_iff h y (ht.trans hrt)).mpr ⟨hHa.trans hrt, by dsimp [r]; omega,
        fun b hb => (hprev b hb).trans hrt⟩
    exact hn ⟨a, r, ha.2.2, hrt, (upper_spec x a (ht.trans hrt)).mp h₀⟩

private theorem up_row_iff (x : Schedule ρ H n) {i : ℕ} (hi : i < n) :
    (∃ c, Up (ρ := ρ) (n := n) x.val c i) ↔ cut x i < cut x (i + 1) := by
  rw [cut_succ]
  constructor
  · rintro ⟨c, hc⟩
    have h := Finset.card_pos.mpr ⟨c, (mem_occupied _ _ _).mpr hc.1⟩
    omega
  · intro h
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (occupied x.val i).card by omega)
    exact (up_iff_row x hi).mpr ⟨c, (mem_occupied _ _ _).mp hc⟩

private theorem upper_cut_empty (h : TailBound ρ H k) (x : Schedule ρ H n)
    {t : ℕ} (ht : k ≤ t)
    (hn : ∀ r, t ≤ r → r < n → ¬ cut x r < cut x (r + 1)) :
    cut (upper k x) (t + 1) = (beforeRow H (t + 1)).card := by
  apply congrArg Finset.card
  ext c
  simp only [mem_beforeRow, Nat.lt_succ_iff]
  refine ⟨fun hc => ((upper k x).property.1 c).1.trans hc, fun hc => ?_⟩
  by_cases hl : k ≤ x.val c
  · refine (upper_le_characterization h x ht hc hl).mpr ?_
    rintro ⟨a, r, -, hr, hu⟩
    exact hn r hr hu.2.1 ((up_row_iff x hu.2.1).mp ⟨a, hu⟩)
  · have hh := upper_clamp (k := k) x c
    omega

/-- At an upper row `t`, the sweep uses the eligible columns before the last column of
    the first occupied row `r ≥ t` that has an ascent. -/
private theorem upper_cut_min (h : TailBound ρ H k) (x : Schedule ρ H n) {t r : ℕ}
    (ht : k ≤ t) (htr : t ≤ r) (hr : r < n) (hrup : cut x r < cut x (r + 1))
    (hfirst : ∀ j, t ≤ j → j < r → ¬ cut x j < cut x (j + 1)) :
    cut (upper k x) (t + 1) = min (beforeRow H (t + 1)).card (cut x (r + 1) - 1) := by
  obtain ⟨e, he⟩ := (up_row_iff x hr).mpr hrup
  have heL : k ≤ x.val e := he.1.symm ▸ (ht.trans htr)
  have hmin (a : C) (s : ℕ) (hs : t ≤ s) (hu : Up (ρ := ρ) (n := n) x.val a s) :
      ρ e ≤ ρ a := by
    by_contra! ha
    have hs' : s ≤ r := hu.1 ▸ (he.1 ▸ late_mono h x ha heL)
    rcases hs'.eq_or_lt with heq | hlt
    · exact hu.2.2 e ha (he.1.trans heq.symm)
    · exact hfirst s hs hlt ((up_row_iff x hu.2.1).mp ⟨a, hu⟩)
  let A := beforeRow H (t + 1)
  let B := (beforeRow x.val (r + 1)).erase e
  have hm (c : C) (hl : k ≤ x.val c) : c ∈ B ↔ ρ c < ρ e := by
    simp only [B, Finset.mem_erase, mem_beforeRow, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hne, hc⟩
      by_contra! hc'
      have hlt : ρ e < ρ c := lt_of_le_of_ne hc' (fun he' => hne (ρ.injective he'.symm))
      have hge := late_mono h x hlt hl
      exact he.2.2 c hlt (hc.antisymm (he.1 ▸ hge))
    · intro hc
      exact ⟨fun hn => hc.ne (congrArg ρ hn), he.1 ▸ late_mono h x hc heL⟩
  have hA (c : C) : c ∈ A ↔ H c ≤ t := by simp [A, mem_beforeRow]
  have hset : beforeRow (upper k x).val (t + 1) = A ∩ B := by
    ext c
    simp only [mem_beforeRow, Nat.lt_succ_iff, Finset.mem_inter, hA]
    by_cases hc : k ≤ x.val c
    · rw [hm c hc]
      refine ⟨fun hle => ⟨((upper k x).property.1 c).1.trans hle, ?_⟩, ?_⟩
      · by_contra! hne
        exact (upper_le_characterization h x ht (((upper k x).property.1 c).1.trans hle) hc).mp hle
          ⟨e, r, hne, htr, he⟩
      · rintro ⟨hH, hce⟩
        refine (upper_le_characterization h x ht hH hc).mpr ?_
        rintro ⟨a, s, hca, hs, hu⟩
        exact hce.not_ge ((hmin a s hs hu).trans hca)
    · have hcl := upper_clamp (k := k) x c
      have hy : (upper k x).val c ≤ t := by omega
      have hH := ((upper k x).property.1 c).1.trans hy
      have hcB : c ∈ B := by
        simp only [B, Finset.mem_erase, mem_beforeRow]
        refine ⟨fun h => hc (h ▸ heL), by omega⟩
      simp [hy, hH, hcB]
  have hcomp : A ⊆ B ∨ B ⊆ A := by
    by_contra! hn
    obtain ⟨a, ha, haB⟩ := Finset.not_subset.mp hn.1
    obtain ⟨b, hb, hbA⟩ := Finset.not_subset.mp hn.2
    have haH := (hA a).mp ha
    have hbH : t < H b := lt_of_not_ge (mt (hA b).mpr hbA)
    have hbl : k ≤ x.val b := ht.trans (hbH.le.trans (x.property.1 b).1)
    have hal : k ≤ x.val a := by
      by_contra! hn
      apply haB
      simp only [B, Finset.mem_erase, mem_beforeRow]
      exact ⟨fun he => (not_le_of_gt hn) (he ▸ heL), by omega⟩
    have hbE := (hm b hbl).mp hb
    have haE := not_lt.mp (mt (hm a hal).mpr haB)
    have hh := h b a (hbE.trans_le haE)
    omega
  have hB : B.card = cut x (r + 1) - 1 := by
    exact Finset.card_erase_of_mem ((mem_beforeRow _ _ _).mpr (he.1.symm ▸ Nat.lt_succ_self _))
  change (beforeRow (upper k x).val (t + 1)).card = min A.card _
  rw [hset, ← hB]
  rcases hcomp with hsub | hsub
  · rw [Finset.inter_eq_left.mpr hsub, min_eq_left (Finset.card_le_card hsub)]
  · rw [Finset.inter_eq_right.mpr hsub, min_eq_right (Finset.card_le_card hsub)]

private theorem upper_cut_congr {x : Schedule ρ H n} {y : Schedule σ H n}
    (hρ : TailBound ρ H k) (hσ : TailBound σ H k)
    (hg : ∀ j, k ≤ j → cut x j = cut y j) (j : ℕ) (hj : k < j) :
    cut (upper k x) j = cut (upper k y) j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have ht : k ≤ t := by omega
  by_cases hex : ∃ r, t ≤ r ∧ r < n ∧ cut x r < cut x (r + 1)
  · let r := Nat.find hex
    have hr : t ≤ r ∧ r < n ∧ cut x r < cut x (r + 1) := Nat.find_spec hex
    have hm (s : ℕ) (hs : t ≤ s) (hsr : s < r) : ¬ cut x s < cut x (s + 1) :=
      fun h => Nat.find_min hex hsr ⟨hs, hsr.trans hr.2.1, h⟩
    rw [upper_cut_min hρ x ht hr.1 hr.2.1 hr.2.2 hm,
      upper_cut_min hσ y ht hr.1 hr.2.1 (by rw [← hg _ (ht.trans hr.1), ← hg _ (by omega)]; exact hr.2.2)
        (fun s hs hsr => by rw [← hg _ (ht.trans hs), ← hg _ (by omega)]; exact hm s hs hsr),
      hg _ (by omega)]
  · push Not at hex
    rw [upper_cut_empty hρ x ht (fun r hr hn => not_lt.mpr (hex r hr hn)), upper_cut_empty hσ y ht (fun r hr hn => by
      rw [← hg _ (ht.trans hr), ← hg _ (by omega)]
      exact not_lt.mpr (hex r hr hn))]

private theorem upper_flush (hρ : TailBound ρ H k) (hσ : TailBound σ H k)
    (x : Schedule ρ H n) :
    flush (ρ' := σ) (upper k x) = upper k (flush (ρ' := σ) x) := by
  apply beforeRow_determines
  intro j
  change cut (flush (ρ' := σ) (upper k x)) j = cut (upper k (flush (ρ' := σ) x)) j
  rw [show cut (flush (ρ' := σ) (upper k x)) j = cut (upper k x) j from flush_count _ _]
  by_cases hj : j ≤ k
  · rw [upper_cut_le x j hj, upper_cut_le (flush (ρ' := σ) x) j hj]
    exact (flush_count x j).symm
  · exact upper_cut_congr hρ hσ (fun j _ => (flush_count x j).symm) j (lt_of_not_ge hj)

end Suffix

section Shift

variable [Fintype C] {σ : C ↪ K} {k : ℕ}

private noncomputable def lower (k : ℕ) : Equiv.Perm (Schedule ρ H n) :=
  sweep (boxes (ρ := ρ) (H := H) (n := n) (· < k))

private theorem motion_cut (x : Schedule ρ H n) (k : ℕ) :
    motion x = lower k (upper k x) := by
  unfold motion upper lower
  rw [boxes_cut k, sweep_append]
  rfl

/-- Apply the upper sweep and then reassign the columns. -/
private noncomputable def changeColumn (k : ℕ) : Schedule ρ H n ≃ Schedule σ H n :=
  (upper k).trans flush

private theorem changeColumn_clamp (h : EarlyAgree ρ σ H k) (x : Schedule ρ H n) (c : C) :
    min ((changeColumn (σ := σ) k x).val c) k = min (x.val c) k :=
  (flush_clamp h (upper k x) c).trans (upper_clamp x c)

omit [Fintype C] in
private theorem ready_early {x : Schedule ρ H n} {y : Schedule σ H n}
    (h : EarlyAgree ρ σ H k) (hxy : ∀ a, min (y.val a) k = min (x.val a) k)
    {c : C} (hc : H c < k) {j : ℕ} (hj : j < k) :
    Ready (ρ := ρ) (H := H) x.val c j ↔ Ready (ρ := σ) (H := H) y.val c j := by
  have hle (a : C) : y.val a ≤ j ↔ x.val a ≤ j := by
    simpa only [Nat.lt_succ_iff] using clamp_lt (hxy a) (j := j + 1) hj
  constructor
  · intro hx a ha hd
    exact (hle a).mpr (hx a ((h _ _ (hd.trans_lt hj) hc).mpr ha) hd)
  · intro hy a ha hd
    exact (hle a).mp (hy a ((h _ _ (hd.trans_lt hj) hc).mp ha) hd)

omit [Fintype C] in
private theorem up_early {x : Schedule ρ H n} {y : Schedule σ H n}
    (h : EarlyAgree ρ σ H k) (hxy : ∀ a, min (y.val a) k = min (x.val a) k)
    {c : C} {j : ℕ} (hj : j < k) :
    Up (ρ := ρ) (n := n) x.val c j ↔ Up (ρ := σ) (n := n) y.val c j := by
  have he (a : C) := clamp_eq (hxy a) hj
  constructor
  · rintro ⟨hc, hn, hx⟩
    refine ⟨(he c).mpr hc, hn, ?_⟩
    intro b hb heq
    have hc' := ((x.property.1 c).1.trans_eq hc).trans_lt hj
    have hb' := ((y.property.1 b).1.trans_eq heq).trans_lt hj
    exact hx b ((h c b hc' hb').mpr hb) ((he b).mp heq)
  · rintro ⟨hc, hn, hy⟩
    refine ⟨(he c).mp hc, hn, ?_⟩
    intro b hb heq
    have hc' := ((y.property.1 c).1.trans_eq hc).trans_lt hj
    have hb' := ((x.property.1 b).1.trans_eq heq).trans_lt hj
    exact hy b ((h c b hc' hb').mp hb) ((he b).mpr heq)

/-- The columns already used below the cut, together with all earlier columns. -/
private noncomputable def earlierColumns (x : Schedule ρ H n) (k : ℕ) (c : C) : Finset C :=
  Finset.univ.filter fun a => x.val a < k ∨ ρ a < ρ c

private theorem mem_earlierColumns (x : Schedule ρ H n) (a c : C) :
    a ∈ earlierColumns x k c ↔ x.val a < k ∨ ρ a < ρ c := by simp [earlierColumns]

private theorem earlierColumns_subset (h : TailBound ρ H k) (x : Schedule ρ H n)
    {c : C} (hc : H c ≤ k) {t : ℕ} (ht : k ≤ t) :
    earlierColumns x k c ⊆ beforeRow H (t + 1) := by
  intro a ha
  apply (mem_beforeRow _ _ _).mpr
  rcases (mem_earlierColumns x a c).mp ha with he | he
  · exact Nat.lt_succ_of_lt ((x.property.1 a).1.trans_lt (he.trans_le ht))
  · exact Nat.lt_succ_of_le ((h a c he).trans (max_le ht (hc.trans ht)))

private theorem ready_card (h : TailBound ρ H k) (x : Schedule ρ H n)
    {c : C} (hc : H c ≤ k) {t : ℕ} (ht : k ≤ t) :
    Ready (ρ := ρ) (H := H) x.val c t ↔ (earlierColumns x k c).card ≤ cut x (t + 1) := by
  constructor
  · intro hh
    apply Finset.card_le_card
    intro a ha
    apply (mem_beforeRow _ _ _).mpr
    rcases (mem_earlierColumns x a c).mp ha with he | he
    · omega
    · exact Nat.lt_succ_of_le (hh a he ((h a c he).trans (max_le ht (hc.trans ht))))
  · intro hcard a ha hHa
    by_contra! hax
    let A := earlierColumns x k c
    let B := beforeRow x.val (t + 1)
    have hAB : B ⊆ A := by
      intro b hb
      rw [mem_beforeRow] at hb
      apply (mem_earlierColumns x b c).mpr
      by_cases hl : x.val b < k
      · exact Or.inl hl
      · refine Or.inr (lt_of_not_ge (fun hcb => ?_))
        have := late_mono h x (ha.trans_le hcb) (not_lt.mp hl)
        omega
    have hlt : B.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hAB, fun he => by
        have hmem : a ∈ A := (mem_earlierColumns x a c).mpr (Or.inr ha)
        rw [← he, mem_beforeRow] at hmem
        omega⟩)
    exact hlt.not_ge hcard

omit [Fintype C] in
private theorem edge_ready {x y : Schedule ρ H n} {c : C} {i j : ℕ} (he : Edge x y c i) :
    Ready (ρ := ρ) (H := H) x.val c j ↔ Ready (ρ := ρ) (H := H) y.val c j :=
  ready_congr fun a ha => he.2.1 a (fun h => ha.ne (congrArg ρ h))

omit [Fintype C] in
private theorem edge_ready_at {x y : Schedule ρ H n} {c : C} {i : ℕ} (he : Edge x y c i) :
    Ready (ρ := ρ) (H := H) x.val c (y.val c) :=
  (edge_ready he).mpr (ready_self y c)

omit [Fintype C] in
private theorem edge_not_ready {x y : Schedule ρ H n} {c : C} {i j : ℕ} (he : Edge x y c i)
    (hi : i < j) (hj : j < y.val c) : ¬ Ready (ρ := ρ) (H := H) x.val c j :=
  fun hr => he.2.2.2.2.2 j hi hj ((edge_ready he).mp hr)

private theorem edge_card_iff {x y : Schedule ρ H n} {c : C} {i : ℕ}
    (h : TailBound ρ H k) (he : Edge x y c i) (hi : i < k) (hy : k ≤ y.val c)
    {r : ℕ} (hr : k ≤ r) :
    y.val c ≤ r ↔ (earlierColumns x k c).card ≤ cut x (r + 1) := by
  have hH := he.2.2.1.trans hi.le
  refine ⟨fun hle => ((ready_card h x hH hy).mp (edge_ready_at he)).trans ?_, ?_⟩
  · exact (countValid_of_schedule x).2.1 (Nat.succ_le_succ hle)
  · intro hcard
    by_contra! hn
    exact edge_not_ready he (hi.trans_le hr) hn ((ready_card h x hH hr).mpr hcard)

private theorem edge_late_occ {x y : Schedule ρ H n} {c d : C} {i : ℕ}
    (hd : H d = k) (hdc : ρ d < ρ c) (he : Edge x y c i) (hi : i < k)
    {r : ℕ} (hr : k ≤ r) :
    cut x r < cut x (r + 1) ↔ cut y r < cut y (r + 1) := by
  rw [cut_succ, cut_succ]
  simp only [show ∀ a b : ℕ, a < a + b ↔ 0 < b by intros; omega, Finset.card_pos]
  exact edge_occupied_late ⟨d, hdc, hd⟩ he hi hr

/-- Moving the distinguished column past the lower columns relates the two orders. -/
private structure ColumnShift (ρ σ : C ↪ K) (H : C → ℕ) (k : ℕ) (d : C) : Prop where
  height : H d = k
  unchanged : ∀ a b, a ≠ d → b ≠ d → (ρ a < ρ b ↔ σ a < σ b)
  past : ∀ c, H c < k → ρ d < ρ c ∧ σ c < σ d
  tail₁ : TailBound ρ H k
  tail₂ : TailBound σ H k

omit [Fintype C] in
private theorem shift_agree {d : C} (h : ColumnShift ρ σ H k d) : EarlyAgree ρ σ H k :=
  fun a b ha hb => h.unchanged a b (fun e => by rw [e, h.height] at ha; omega)
    (fun e => by rw [e, h.height] at hb; omega)

private theorem shift_columns_count {d c : C} (h : ColumnShift ρ σ H k d)
    (x : Schedule ρ H n) (hc : H c < k) :
    (earlierColumns (changeColumn (σ := σ) k x) k c).card =
      (earlierColumns x k c).card - 1 := by
  have hcd : c ≠ d := fun h' => by rw [h', h.height] at hc; omega
  have hd : d ∈ earlierColumns x k c := (mem_earlierColumns x d c).mpr (Or.inr (h.past c hc).1)
  have he : earlierColumns (changeColumn (σ := σ) k x) k c =
      (earlierColumns x k c).erase d := by
    ext a
    simp only [mem_earlierColumns, Finset.mem_erase, clamp_lt (changeColumn_clamp (shift_agree h) x a) le_rfl]
    by_cases ha : a = d
    · subst a
      have hh := (x.property.1 d).1
      rw [h.height] at hh
      simp [hh.not_gt, (h.past c hc).2.not_gt]
    · simp [ha, (h.unchanged a c ha hcd).symm]
  rw [he, Finset.card_erase_of_mem hd]

/-- The reassignment carries each lower-row cover to a cover with the same label. -/
private theorem shift_edge {d c : C} (h : ColumnShift ρ σ H k d)
    {x y : Schedule ρ H n} {i : ℕ} (he : Edge x y c i) (hi : i < k) :
    Edge (changeColumn (σ := σ) k x) (changeColumn (σ := σ) k y) c i := by
  let f : Schedule ρ H n ≃ Schedule σ H n := changeColumn k
  have hc := he.2.2.1.trans_lt hi
  have hclamp (c : C) := changeColumn_clamp (shift_agree h) x c
  obtain ⟨q, hq⟩ := exists_edge_up (f x) c i
    ((up_early (shift_agree h) hclamp hi).mp (edge_up he))
  suffices hh : f y = q by
    rw [hh]
    exact hq
  have hready (r : ℕ) (hr : r < k) :
      Ready (ρ := ρ) (H := H) x.val c r ↔ Ready (ρ := σ) (H := H) (f x).val c r :=
    ready_early (shift_agree h) hclamp hc hr
  have hsmall : y.val c < k → q.val c = y.val c := by
    intro hy
    have hqle : q.val c ≤ y.val c := by
      by_contra! hn
      exact edge_not_ready hq he.2.2.2.1 hn ((hready _ hy).mp (edge_ready_at he))
    exact hqle.antisymm (by
      by_contra! hn
      exact edge_not_ready he hq.2.2.2.1 hn
        ((hready _ (hqle.trans_lt hy)).mpr (edge_ready_at hq)))
  have hcross (hy : k ≤ y.val c) : k ≤ q.val c := by
    by_contra! hn
    exact edge_not_ready he hq.2.2.2.1 (hn.trans_le hy)
      ((hready _ hn).mpr (edge_ready_at hq))
  have hf (z : Schedule ρ H n) (j : ℕ) : cut (f z) j = cut (upper k z) j :=
    flush_count _ _
  apply beforeRow_determines
  intro j
  have hec := edge_beforeRow he j
  have hqc := edge_beforeRow hq j
  change cut y j + _ = cut x j at hec
  change cut q j + _ = cut (f x) j at hqc
  change cut (f y) j = cut q j
  rw [hf] at hqc ⊢
  by_cases hj : j ≤ k
  · rw [upper_cut_le x j hj] at hqc
    rw [upper_cut_le y j hj]
    by_cases hy : y.val c < k
    · rw [hsmall hy] at hqc
      omega
    · have h₀ := hcross (not_lt.mp hy)
      by_cases hij : i < j <;> simp [hij, hj.trans h₀, hj.trans (not_lt.mp hy)] at hec hqc <;> omega
  · by_cases hy : y.val c < k
    · have hcong (r : ℕ) (hr : k ≤ r) : cut y r = cut x r := by
        have hh := edge_beforeRow he r
        simp [show ¬ r ≤ y.val c by omega] at hh
        exact hh
      have hh := upper_cut_congr (k := k) h.tail₁ h.tail₁ hcong j (lt_of_not_ge hj)
      rw [hsmall hy] at hqc
      simp [show ¬ j ≤ y.val c by omega] at hqc
      exact hh.trans hqc.symm
    · have hy' := not_lt.mp hy
      have hq' := hcross hy'
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have ht : k ≤ t := by omega
      let B := (earlierColumns x k c).card
      let A := (beforeRow H (t + 1)).card
      have hBA : B ≤ A := Finset.card_le_card (earlierColumns_subset h.tail₁ x hc.le ht)
      have hB : 0 < B := Finset.card_pos.mpr
        ⟨d, (mem_earlierColumns x d c).mpr (Or.inr (h.past c hc).1)⟩
      have hcrit (r : ℕ) (hr : k ≤ r) : y.val c ≤ r ↔ B ≤ cut x (r + 1) :=
        edge_card_iff h.tail₁ he hi hy' hr
      have hcrit' : q.val c ≤ t ↔ B - 1 ≤ cut (upper k x) (t + 1) := by
        rw [edge_card_iff h.tail₂ hq hi hq' ht, shift_columns_count h x hc, hf]
      have hocc (r : ℕ) (hr : k ≤ r) :=
        edge_late_occ h.height (h.past c hc).1 he hi hr
      by_cases hex : ∃ r, t ≤ r ∧ r < n ∧ cut x r < cut x (r + 1)
      · let r := Nat.find hex
        have hr : t ≤ r ∧ r < n ∧ cut x r < cut x (r + 1) := Nat.find_spec hex
        have hrk := ht.trans hr.1
        have hm (s : ℕ) (hs : t ≤ s) (hsr : s < r) : ¬ cut x s < cut x (s + 1) :=
          fun h => Nat.find_min hex hsr ⟨hs, hsr.trans hr.2.1, h⟩
        have hx := upper_cut_min h.tail₁ x ht hr.1 hr.2.1 hr.2.2 hm
        have hy' := upper_cut_min h.tail₁ y ht hr.1 hr.2.1 ((hocc r hrk).mp hr.2.2)
          (fun s hs hsr => (hocc s (ht.trans hs)).not.mp (hm s hs hsr))
        change cut (upper k x) (t + 1) = min A (cut x (r + 1) - 1) at hx
        change cut (upper k y) (t + 1) = min A (cut y (r + 1) - 1) at hy'
        have hbefore := edge_beforeRow he (r + 1)
        change cut y (r + 1) + _ = cut x (r + 1) at hbefore
        have hrpos : i < r + 1 := by omega
        have hcut : 0 < cut x r := Finset.card_pos.mpr
          ⟨c, (mem_beforeRow _ _ _).mpr (by have := he.1; omega)⟩
        by_cases hrt : y.val c ≤ r
        · have hge := (hcrit r hrk).mp hrt
          have hqle : q.val c ≤ t := hcrit'.mpr (by rw [hx]; omega)
          simp [hrpos, show ¬ r + 1 ≤ y.val c by omega] at hbefore
          simp [show ¬ t + 1 ≤ q.val c by omega] at hqc
          rw [hy', hbefore, ← hx, hqc]
        · have hlt := not_le.mp (mt (hcrit r hrk).mpr hrt)
          have hqt : t < q.val c := lt_of_not_ge (mt hcrit'.mp (by rw [hx]; omega))
          rw [if_pos ⟨hrpos, show r + 1 ≤ y.val c by omega⟩] at hbefore
          rw [if_pos ⟨show i < t + 1 by omega, show t + 1 ≤ q.val c by omega⟩] at hqc
          have hax : cut x (r + 1) - 1 ≤ A := by omega
          have hay : cut y (r + 1) - 1 ≤ A := by omega
          change cut q (t + 1) + 1 = cut (upper k x) (t + 1) at hqc
          rw [hx, min_eq_right hax] at hqc
          rw [hy', min_eq_right hay]
          have hrpos' := hr.2.2
          change cut y (r + 1) - 1 = cut q (t + 1)
          omega
      · push Not at hex
        have hx := upper_cut_empty h.tail₁ x ht (fun r hr hn => not_lt.mpr (hex r hr hn))
        have hy' := upper_cut_empty h.tail₁ y ht
          (fun r hr hn => (hocc r (ht.trans hr)).not.mp (not_lt.mpr (hex r hr hn)))
        change cut (upper k x) (t + 1) = A at hx
        change cut (upper k y) (t + 1) = A at hy'
        have hqle : q.val c ≤ t := hcrit'.mpr (by rw [hx]; omega)
        simp [show ¬ t + 1 ≤ q.val c by omega] at hqc
        rw [hy', ← hx, hqc]

private theorem shift_toggle {d : C} (h : ColumnShift ρ σ H k d)
    (x : Schedule ρ H n) (c : C) (i : ℕ) (hi : i < k) :
    changeColumn (σ := σ) k (toggle c i x) = toggle c i (changeColumn (σ := σ) k x) := by
  let f : Schedule ρ H n ≃ Schedule σ H n := changeColumn k
  have hUp (z : Schedule ρ H n) := up_early (shift_agree h)
    (changeColumn_clamp (shift_agree h) z) (c := c) hi
  change f (toggleFn c i x) = toggleFn c i (f x)
  rcases toggleFn_cases c i x with he | he | he
  · exact (toggleFn_up (shift_edge h he hi)).symm
  · exact (toggleFn_down (shift_edge h he hi)).symm
  · rw [he]
    apply (toggleFn_idle _ _ _ ?_ ?_).symm
    · intro hu
      obtain ⟨y, hy⟩ := exists_edge_up x c i ((hUp x).mpr hu)
      have hv := congrArg (fun z : Schedule ρ H n => z.val c) ((toggleFn_up hy).symm.trans he)
      have hlt := hy.2.2.2.1
      have hxi := hy.1
      omega
    · intro hd
      obtain ⟨z, hz⟩ := exists_edge_down (f x) c i hd
      obtain ⟨y, hy⟩ := exists_edge_up (f.symm z) c i ((hUp (f.symm z)).mpr (by
        change Up (ρ := σ) (n := n) (↑(f (f.symm z))) c i
        rw [f.apply_symm_apply]
        exact edge_up hz))
      have hh := shift_edge h hy hi
      change Edge (f (f.symm z)) (f y) c i at hh
      rw [f.apply_symm_apply] at hh
      have ey : y = x := f.injective (edge_up_unique hh hz)
      subst y
      have hc := he.symm.trans (toggleFn_down hy)
      have hd' := hy.2.2.2.1
      rw [hc, hy.1] at hd'
      exact (lt_irrefl _ hd').elim

private theorem shift_lower {d : C} (h : ColumnShift ρ σ H k d) (x : Schedule ρ H n) :
    changeColumn (σ := σ) k (lower k x) = lower k (changeColumn (σ := σ) k x) := by
  have hlist : boxes (ρ := ρ) (H := H) (n := n) (· < k) =
      boxes (ρ := σ) (H := H) (n := n) (· < k) := by
    refine eq_of_sorted_boxes (ρ := σ) ?_ (pairwise_boxes _) ?_
    · refine List.Pairwise.imp_of_mem ?_ (pairwise_boxes (ρ := ρ) (H := H) (n := n) (· < k))
      intro a b ha hb hab
      have ha' := mem_boxes.mp ha
      have hb' := mem_boxes.mp hb
      rcases hab with hab | ⟨hs, hab⟩
      · exact Or.inl hab
      · exact Or.inr ⟨hs, (shift_agree h a.1 b.1 (ha'.1.trans_lt ha'.2.2)
            (hb'.1.trans_lt hb'.2.2)).mp hab⟩
    · intro a
      rw [mem_boxes, mem_boxes]
  have haux (bs : List (C × ℕ)) (hb : ∀ b ∈ bs, b.2 < k) (x : Schedule ρ H n) :
      changeColumn (σ := σ) k (sweep bs x) = sweep bs (changeColumn (σ := σ) k x) := by
    induction bs generalizing x with
    | nil => rfl
    | cons b bs ih =>
      obtain ⟨c, i⟩ := b
      change changeColumn (σ := σ) k (sweep bs (toggle c i x)) =
        sweep bs (toggle c i (changeColumn (σ := σ) k x))
      rw [ih (fun a ha => hb a (List.mem_cons_of_mem _ ha)),
        shift_toggle h _ _ _ (hb _ List.mem_cons_self)]
  unfold lower
  rw [← hlist]
  exact haux _ (fun b hb => (mem_boxes.mp hb).2.2) x

private theorem shift_conjugate {d : C} (h : ColumnShift ρ σ H k d) :
    Conjugate (motion (ρ := ρ) (H := H) (n := n))
      (motion (ρ := σ) (H := H) (n := n))
      (fun x => upWeight x (fun _ => True)) (fun x => upWeight x (fun _ => True)) := by
  let f : Schedule ρ H n ≃ Schedule σ H n := changeColumn k
  refine ⟨f, fun x => upWeight x (k ≤ ·), ?_, ?_⟩
  · intro x
    rw [motion_cut x k, motion_cut (f x) k]
    change changeColumn (σ := σ) k (lower k (upper k x)) = _
    rw [shift_lower h]
    congr 1
    exact upper_flush h.tail₁ h.tail₂ (upper k x)
  · intro x
    have hu := upWeight_preserved_late_early (boxes (ρ := ρ) (H := H) (n := n) (k ≤ ·))
      k (fun _ hb => (mem_boxes.mp hb).2.2) x
    have hd := upWeight_preserved_early_late (boxes (ρ := ρ) (H := H) (n := n) (· < k))
      k (fun c hc => ⟨d, (h.past c hc).1, h.height⟩) (fun _ hb => (mem_boxes.mp hb).2.2) (upper k x)
    change upWeight (upper k x) (· < k) = _ at hu
    change upWeight (lower k (upper k x)) (k ≤ ·) = _ at hd
    change upWeight (flush (ρ' := σ) (upper k x)) (fun _ => True) -
      upWeight x (fun _ => True) = upWeight (motion x) (k ≤ ·) - upWeight x (k ≤ ·)
    rw [flush_weight, upWeight_cut (upper k x) k, upWeight_cut x k, hu, motion_cut x k, hd]
    ring

end Shift

section Priorities

variable [LinearOrder C] [Fintype C]

/-- Marked columns enter at the beginning of the order and the others at the end. -/
private def columnOrder (H : C → ℕ) (s : Finset C) : C ↪ (ℤ ×ₗ C) where
  toFun c := toLex ((if c ∈ s then -(H c : ℤ) - 1 else H c), c)
  inj' := fun _ _ h => congrArg Prod.snd (toLex.injective h)

private abbrev Model (H : C → ℕ) (s : Finset C) (n : ℕ) :=
  Schedule (columnOrder H s) H n

omit [Fintype C] in
private theorem column_lt (s : Finset C) (a b : C) :
    columnOrder H s a < columnOrder H s b ↔
      ((if a ∈ s then -(H a : ℤ) - 1 else H a) < (if b ∈ s then -(H b : ℤ) - 1 else H b)) ∨
      ((if a ∈ s then -(H a : ℤ) - 1 else H a) = (if b ∈ s then -(H b : ℤ) - 1 else H b)) ∧ a < b := by
  exact Prod.Lex.toLex_lt_toLex

omit [Fintype C] in
private theorem later_inserted (s : Finset C) {a b : C} (h : H a < H b) :
    columnOrder H s b < columnOrder H s a ↔ b ∈ s := by
  rw [column_lt]
  by_cases hb : b ∈ s
  · have hh : -(H b : ℤ) - 1 < (if a ∈ s then -(H a : ℤ) - 1 else H a) := by
      split <;> omega
    exact iff_of_true (by simp [hb, hh]) hb
  · have hh : (if a ∈ s then -(H a : ℤ) - 1 else H a) < (H b : ℤ) := by
      split <;> omega
    exact iff_of_false (by simp [hb, hh.not_gt, hh.ne.symm]) hb

private theorem maximum_marked_step (s : Finset C) {d : C} (hd : d ∈ s)
    (hmax : ∀ c ∈ s, H c ≤ H d) :
    Conjugate (motion (ρ := columnOrder H s) (H := H) (n := n))
      (motion (ρ := columnOrder H (s.erase d)) (H := H) (n := n))
      (fun x => upWeight x (fun _ => True)) (fun x => upWeight x (fun _ => True)) := by
  apply shift_conjugate (d := d) (k := H d)
  constructor
  · rfl
  · intro a b ha hb
    simp [column_lt, ha, hb]
  · intro c hc
    exact ⟨(later_inserted s hc).mpr hd, by
      apply lt_of_not_ge
      intro hn
      rcases hn.lt_or_eq with hn | hn
      · exact (Finset.notMem_erase d s) ((later_inserted (s.erase d) hc).mp hn)
      · exact hc.ne (congrArg H ((columnOrder H (s.erase d)).injective hn).symm)⟩
  · intro a b hab
    by_contra! hn
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hn))
      (hmax a ((later_inserted s (lt_of_le_of_lt (le_max_right _ _) hn)).mp hab))
  · intro a b hab
    by_contra! hn
    have hm := (later_inserted (s.erase d) (lt_of_le_of_lt (le_max_right _ _) hn)).mp hab
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hn))
      (hmax a (Finset.mem_of_mem_erase hm))

private theorem marked_to_empty (s : Finset C) :
    Conjugate (motion (ρ := columnOrder H s) (H := H) (n := n))
      (motion (ρ := columnOrder H ∅) (H := H) (n := n))
      (fun x => upWeight x (fun _ => True)) (fun x => upWeight x (fun _ => True)) := by
  classical
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases he : s.Nonempty
    · have hkey : ∃ c, c ∈ s := he
      obtain ⟨d, hd, hmin⟩ := exists_min_rank (fun c => c ∈ s) hkey
        (fun c => OrderDual.toDual (H c))
      have hmax (c : C) (hc : c ∈ s) : H c ≤ H d := by
        by_contra! hn
        exact hmin c hn hc
      have hcard : (s.erase d).card < m := hs ▸ Finset.card_erase_lt_of_mem hd
      exact conjugate_trans (maximum_marked_step s hd hmax) (ih _ hcard _ rfl)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp he
      exact ⟨Equiv.refl _, fun _ => 0, fun _ => rfl, fun _ => sub_self _⟩

end Priorities

private theorem orbit_reindex {L : Type} [Fintype L] (r : Equiv.Perm L) (x : L) (g : L → ℤ) :
    (∑ y ∈ orbit r x, g (r y)) = ∑ y ∈ orbit r x, g y := by
  classical
  have horb (y : L) (hy : y ∈ orbit r x) : r y ∈ orbit r x := by
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨k, rfl⟩ := hy
    exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩
  let f (y : ↥(orbit r x)) : ↥(orbit r x) := ⟨r y, horb y y.property⟩
  have hj : Function.Injective f := fun _ _ h => Subtype.ext (r.injective (congrArg Subtype.val h))
  have hs := Finite.surjective_of_injective hj
  apply Finset.sum_bij (fun y _ => r y) horb (fun a _ b _ he => r.injective he)
  · intro b hb
    obtain ⟨a, ha⟩ := hs ⟨b, hb⟩
    exact ⟨a, a.property, congrArg Subtype.val ha⟩
  · intros
    rfl

section Words

private def eastCount (p : List Step) : ℕ := p.count Step.east

@[local simp] private theorem n_nil : northCount [] = 0 := rfl
@[local simp] private theorem n_east (p : List Step) : northCount (Step.east :: p) = northCount p := by
  exact List.count_cons_of_ne (by decide)
@[local simp] private theorem n_north (p : List Step) : northCount (Step.north :: p) = northCount p + 1 := by
  exact List.count_cons_self
@[local simp] private theorem e_nil : eastCount [] = 0 := rfl
@[local simp] private theorem e_north (p : List Step) : eastCount (Step.north :: p) = eastCount p := by
  exact List.count_cons_of_ne (by decide)
@[local simp] private theorem e_east (p : List Step) : eastCount (Step.east :: p) = eastCount p + 1 := by
  exact List.count_cons_self

private theorem counts_length (p : List Step) : eastCount p + northCount p = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih => cases s <;> simp <;> omega

private noncomputable def heights (p : List Step) (P : ℕ → Prop) : ℕ :=
  ((Finset.range p.length).filter (fun j => p[j]? = some Step.east ∧ P (northCount (p.take j)))).card

private theorem heights_cons (s : Step) (p : List Step) (P : ℕ → Prop) :
    heights (s :: p) P =
      heights p (fun i => P (i + if s = Step.north then 1 else 0)) +
      (if s = Step.east ∧ P 0 then 1 else 0) := by
  unfold heights
  simp only [Finset.card_filter, List.length_cons, Finset.sum_range_succ']
  cases s <;> simp

private noncomputable def cutCount (p : List Step) (i : ℕ) : ℕ := heights p (· < i)

@[local simp] private theorem cut_nil (i : ℕ) : cutCount [] i = 0 := rfl
@[local simp] private theorem cut_zero (p : List Step) : cutCount p 0 = 0 := by
  simp [cutCount, heights]

@[local simp] private theorem cut_east (p : List Step) (i : ℕ) :
    cutCount (Step.east :: p) (i + 1) = cutCount p (i + 1) + 1 := by
  simp [cutCount, heights_cons]

@[local simp] private theorem cut_north (p : List Step) (i : ℕ) :
    cutCount (Step.north :: p) (i + 1) = cutCount p i := by
  simp [cutCount, heights_cons]

private theorem heights_mono (p : List Step) (P Q : ℕ → Prop) (h : ∀ i, P i → Q i) :
    heights p P ≤ heights p Q := by
  unfold heights
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hl, he, hn⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hl, he, h _ hn⟩

private theorem cut_mono (p : List Step) : Monotone (cutCount p) :=
  fun _ _ hij => heights_mono p _ _ (fun _ hi => hi.trans_le hij)

private theorem cut_full (p : List Step) {i : ℕ} (hi : northCount p < i) :
    cutCount p i = eastCount p := by
  induction p generalizing i with
  | nil => rfl
  | cons s p ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases s
      · rw [cut_east, e_east, ih (n_east p ▸ hi)]
      · rw [cut_north, e_north, ih (by simp at hi; omega)]

/-- The prefix containing the first `i` north steps ends at position `i + cutCount p i`. -/
private theorem cut_rank (p : List Step) {i : ℕ} (hi : i ≤ northCount p) (j : ℕ) :
    i ≤ northCount (p.take j) ↔ i + cutCount p i ≤ j := by
  induction p generalizing i j with
  | nil => simp at hi; subst i; simp
  | cons s p ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        cases s
        · simp only [n_east] at hi
          rw [List.take_succ_cons, n_east, ih hi, cut_east]
          omega
        · simp only [n_north] at hi
          rw [List.take_succ_cons, n_north, Nat.succ_le_succ_iff, ih (Nat.le_of_succ_le_succ hi), cut_north]
          omega

private theorem cut_determines (p q : List Step) (hn : northCount p = northCount q)
    (hg : ∀ i, cutCount p i = cutCount q i) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons s q =>
      cases s
      · have hh := hg 1
        simp at hh
      · simp at hn
  | cons s p ih =>
    cases q with
    | nil =>
      cases s
      · have hh := hg 1
        simp at hh
      · simp at hn
    | cons t q =>
      cases s <;> cases t
      · congr 1
        apply ih _ (by simpa using hn)
        intro i
        cases i with
        | zero => simp
        | succ i => simpa only [cut_east, Nat.add_right_cancel_iff] using hg (i + 1)
      · have hh := hg 1
        simp at hh
      · have hh := hg 1
        simp at hh
      · congr 1
        exact ih _ (by simpa using hn) (fun i => by simpa only [cut_north] using hg (i + 1))

private theorem cut_append (a b : List Step) (i : ℕ) :
    cutCount (a ++ b) i = cutCount a i + cutCount b (i - northCount a) := by
  induction a generalizing i with
  | nil => simp
  | cons s a ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases s
      · simp only [List.cons_append, cut_east, n_east, ih]
        omega
      · simp only [List.cons_append, cut_north, n_north, ih, Nat.succ_sub_succ_eq_sub]

private theorem cut_replicate (k i : ℕ) :
    cutCount (List.replicate k Step.east) (i + 1) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private def word : ℕ → (ℕ → ℕ) → List Step
  | 0, g => List.replicate (g 1) Step.east
  | n + 1, g => List.replicate (g 1) Step.east ++
    Step.north :: word n (fun i => g (i + 1) - g 1)

private theorem n_word (n : ℕ) (g : ℕ → ℕ) : northCount (word n g) = n := by
  induction n generalizing g with
  | zero => simp [word, northCount, List.count_replicate]
  | succ n ih =>
    have hh := ih (fun i => g (i + 1) - g 1)
    unfold northCount at hh ⊢
    simp [word, List.count_append, List.count_replicate, hh]

private theorem cut_word (n : ℕ) (g : ℕ → ℕ) (hg₀ : g 0 = 0) (hm : Monotone g)
    (hconst : ∀ i, n + 1 ≤ i → g i = g (n + 1)) (i : ℕ) : cutCount (word n g) i = g i := by
  induction n generalizing g i with
  | zero =>
    cases i with
    | zero => simpa using hg₀.symm
    | succ i =>
      rw [word, cut_replicate]
      exact (hconst (i + 1) (by omega)).symm
  | succ n ih =>
    cases i with
    | zero => simpa using hg₀.symm
    | succ i =>
      have hnr : northCount (List.replicate (g 1) Step.east) = 0 := n_word 0 g
      rw [word, cut_append, hnr, Nat.sub_zero, cut_replicate, cut_north]
      rw [ih _ (by simp) (fun a b hab => Nat.sub_le_sub_right (hm (Nat.succ_le_succ hab)) _) (by
        intro j hj
        have := hconst (j + 1) (by omega)
        simp [this]) i]
      exact Nat.add_sub_of_le (hm (by omega))

private theorem prefix_bounds (p q : List Step) (h : northCount p = northCount q)
    (he : eastCount p = eastCount q) :
    (∀ j, northCount (q.take j) ≤ northCount (p.take j)) ↔
      ∀ i, cutCount p i ≤ cutCount q i := by
  constructor
  · intro hn i
    by_cases hi : i ≤ northCount p
    · have hq := (cut_rank q (h ▸ hi) (i + cutCount q i)).mpr le_rfl
      have hp := (cut_rank p hi _).mp (hq.trans (hn _))
      omega
    · rw [cut_full p (lt_of_not_ge hi), cut_full q (by omega), he]
  · intro hg j
    let i := northCount (q.take j)
    have hi : i ≤ northCount q := (List.take_sublist j q).count_le _
    have hj := (cut_rank q hi j).mp le_rfl
    exact (cut_rank p (h.symm ▸ hi) j).mpr ((Nat.add_le_add_left (hg i) i).trans hj)

private noncomputable def eastPositions (w : List Step) : Finset ℕ :=
  (Finset.range w.length).filter (fun j => w[j]? = some Step.east)

private abbrev Column (w : List Step) := ↥(eastPositions w)

private def height (w : List Step) (c : Column w) : ℕ := northCount (w.take c.val)

private theorem height_le (w : List Step) (c : Column w) : height w c ≤ northCount w :=
  (List.take_sublist _ _).count_le _

private theorem heights_columns (w : List Step) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun c : Column w => P (height w c))).card = heights w P := by
  let T := (Finset.range w.length).filter (fun j => w[j]? = some Step.east ∧ P (northCount (w.take j)))
  have ht : T.card = heights w P := by
    unfold heights
    apply congrArg Finset.card
    ext j
    simp [T]
  rw [← ht]
  apply Finset.card_bij (fun c _ => c.val)
  · intro c hc
    have hh := (Finset.mem_filter.mp hc).2
    have h := Finset.mem_filter.mp c.property
    exact Finset.mem_filter.mpr ⟨h.1, h.2, hh⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro j hj
    obtain ⟨hl, he, hh⟩ := Finset.mem_filter.mp hj
    refine ⟨⟨j, Finset.mem_filter.mpr ⟨hl, he⟩⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact hh

private theorem columns_card (w : List Step) : Fintype.card (Column w) = eastCount w := by
  rw [← cut_full w (Nat.lt_succ_self _)]
  change _ = heights w (· < northCount w + 1)
  rw [← heights_columns w (· < northCount w + 1)]
  have he : Finset.univ.filter (fun c : Column w => height w c < northCount w + 1) =
      Finset.univ := Finset.filter_true_of_mem fun c _ => Nat.lt_succ_of_le (height_le w c)
  rw [he, Finset.card_univ]

private theorem choose_marks (w : List Step) (δ : ℕ → ℕ) (hd : IsIncrement w δ) :
    ∃ s : Finset (Column w), (∀ c ∈ s, 0 < height w c) ∧
      ∀ i, 1 ≤ i → i ≤ northCount w →
        (s.filter (fun c => height w c = i)).card = δ i := by
  classical
  have ha (i : ℕ) : (occupied (height w) i).card = eastAfter w i := by
    change (Finset.univ.filter (fun c : Column w => height w c = i)).card = _
    rw [heights_columns w (· = i)]
    unfold eastAfter heights
    congr 1
    ext j
    simp
  have he (i : ℕ) (hi : 1 ≤ i ∧ i ≤ northCount w) :=
    Finset.exists_subset_card_eq ((ha i).symm ▸ hd i hi.1 hi.2)
  let f (i : ℕ) : Finset (Column w) := if hi : 1 ≤ i ∧ i ≤ northCount w then (he i hi).choose else ∅
  have hsub (i : ℕ) : f i ⊆ occupied (height w) i := by
    unfold f
    split
    · rename_i hi
      exact (he i hi).choose_spec.1
    · exact Finset.empty_subset _
  let s := Finset.univ.filter (fun c : Column w => c ∈ f (height w c))
  refine ⟨s, ?_, ?_⟩
  · intro c hc
    have hm := (Finset.mem_filter.mp hc).2
    by_contra! h
    have h₀ : height w c = 0 := by omega
    simp [f, h₀] at hm
  · intro i hi hin
    have hEq : s.filter (fun c => height w c = i) = f i := by
      ext c
      constructor
      · intro hc
        obtain ⟨hc, hc'⟩ := Finset.mem_filter.mp hc
        exact hc' ▸ (Finset.mem_filter.mp hc).2
      · intro hc
        have hh := (mem_occupied _ _ _).mp (hsub _ hc)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.symm ▸ hc⟩, hh⟩
    rw [hEq]
    unfold f
    rw [dif_pos ⟨hi, hin⟩]
    exact (he i ⟨hi, hin⟩).choose_spec.2

private theorem path_countValid (w : List Step) (p : Dyck w) :
    CountValid (height w) (northCount w) (cutCount (List.ofFn p.val)) := by
  have hlen : (List.ofFn p.val).length = w.length := List.length_ofFn
  have hn := p.property.1
  have he : eastCount (List.ofFn p.val) = eastCount w := by
    have := counts_length (List.ofFn p.val)
    have := counts_length w
    omega
  refine ⟨cut_zero _, cut_mono _, ?_, ?_⟩
  · rw [cut_full _ (by omega), he, columns_card]
  · intro i
    rw [beforeRow, heights_columns w (· < i)]
    exact (prefix_bounds _ _ hn he).mp p.property.2 i

private noncomputable def pathCount (w : List Step) :
    Dyck w ≃ {g : ℕ → ℕ // CountValid (height w) (northCount w) g} :=
  Equiv.ofBijective (fun p => ⟨_, path_countValid w p⟩) (by
    constructor
    · intro p q hpq
      apply Subtype.ext
      apply List.ofFn_injective
      exact cut_determines _ _ (p.property.1.trans q.property.1.symm)
        (congrFun (congrArg Subtype.val hpq))
    · intro g
      let p := word (northCount w) g.val
      have hn : northCount p = northCount w := n_word _ _
      have hconst (i : ℕ) (hi : northCount w + 1 ≤ i) : g.val i = g.val (northCount w + 1) := by
        apply (g.property.2.1 hi).antisymm'
        rw [g.property.2.2.1]
        exact (g.property.2.2.2 i).trans (Finset.card_le_card (Finset.subset_univ _))
      have hc : ∀ i, cutCount p i = g.val i := cut_word _ _ g.property.1 g.property.2.1 hconst
      have he : eastCount p = eastCount w := by
        rw [← cut_full p (by omega : northCount p < northCount w + 1), hc, g.property.2.2.1, columns_card]
      have hp : p.length = w.length := by
        have := counts_length p
        have := counts_length w
        omega
      let q (j : Fin w.length) := p[j.val]'(hp.symm ▸ j.isLt)
      have hq : List.ofFn q = p := by
        apply List.ext_getElem
        · exact List.length_ofFn.trans hp.symm
        · intro i hi hj
          simp [q]
      refine ⟨⟨q, ?_, ?_⟩, Subtype.ext ?_⟩
      · exact hq.symm ▸ hn
      · rw [hq]
        apply (prefix_bounds _ _ hn he).mpr
        intro i
        rw [hc, cutCount, ← heights_columns w (· < i)]
        exact g.property.2.2.2 i
      · change cutCount (List.ofFn q) = _
        rw [hq]
        exact funext hc)

private noncomputable def paths (w : List Step) (s : Finset (Column w)) :
    Model (height w) s (northCount w) ≃ Dyck w := countEquiv.trans (pathCount w).symm

private theorem paths_counts (w : List Step) (s : Finset (Column w))
    (x : Model (height w) s (northCount w)) (i : ℕ) :
    cutCount (List.ofFn (paths w s x).val) i = (beforeRow x.val i).card :=
  congrFun (congrArg Subtype.val ((pathCount w).apply_symm_apply (countEquiv x))) i

private def rise (δ : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, δ (j + 1)

private theorem rise_succ (δ : ℕ → ℕ) (i : ℕ) : rise δ (i + 1) = rise δ i + δ (i + 1) :=
  Finset.sum_range_succ _ _

private theorem rise_mono (δ : ℕ → ℕ) : Monotone (rise δ) :=
  monotone_nat_of_le_succ (fun i => (rise_succ δ i).symm ▸ Nat.le_add_right _ _)

private theorem altitude_eq (δ : ℕ → ℕ) (p : List Step) :
    altitude δ p = (rise δ (northCount p) : ℤ) - eastCount p := by
  let f (z : ℕ × ℤ) (s : Step) :=
    match s with
    | .east => (z.1, z.2 - 1)
    | .north => (z.1 + 1, z.2 + (δ (z.1 + 1) : ℤ))
  suffices hh : p.foldl f (0, 0) = (northCount p, (rise δ (northCount p) : ℤ) - eastCount p) by
    exact congrArg Prod.snd hh
  induction p using List.reverseRecOn with
  | nil => simp [rise]
  | append_singleton p s ih =>
    rw [List.foldl_append, ih]
    cases s <;>
      simp [f, northCount, eastCount, List.count_append, rise_succ] <;> omega

private theorem n_append (a b : List Step) : northCount (a ++ b) = northCount a + northCount b :=
  List.count_append

private theorem n_mono_take (p : List Step) {i j : ℕ} (h : i ≤ j) :
    northCount (p.take i) ≤ northCount (p.take j) :=
  (List.take_sublist_take_left h).count_le _

private theorem n_take_le (p : List Step) (i : ℕ) : northCount (p.take i) ≤ northCount p :=
  (List.take_sublist i p).count_le _

private theorem cut_interval (p : List Step) {i j : ℕ} (hi : i ≤ northCount p)
    (hj₀ : i + cutCount p i ≤ j) (hj₁ : j ≤ i + cutCount p (i + 1)) :
    northCount (p.take j) = i := by
  have h₀ := (cut_rank p hi j).mpr hj₀
  apply h₀.antisymm'
  by_contra! h
  have h' := (cut_rank p ((Nat.succ_le_iff.mpr h).trans (n_take_le p j)) j).mp (Nat.succ_le_iff.mpr h)
  change i + 1 + cutCount p (i + 1) ≤ j at h'
  omega

private theorem cut_interval_of_take (p : List Step) {j : ℕ} (hj : j ≤ p.length) :
    let i := northCount (p.take j)
    i + cutCount p i ≤ j ∧ j ≤ i + cutCount p (i + 1) := by
  dsimp only
  let i := northCount (p.take j)
  change i + cutCount p i ≤ j ∧ j ≤ i + cutCount p (i + 1)
  have hi := n_take_le p j
  refine ⟨(cut_rank p hi j).mp le_rfl, ?_⟩
  change i ≤ northCount p at hi
  rcases hi.eq_or_lt with he | hlt
  · rw [he, cut_full p (Nat.lt_succ_self _)]
    have := counts_length p
    omega
  · by_contra! hh
    have hh' : i + 1 + cutCount p (i + 1) ≤ j := by omega
    exact (Nat.not_succ_le_self i) ((cut_rank p hlt j).mpr hh')

private theorem rise_marks (w : List Step) (s : Finset (Column w)) (δ : ℕ → ℕ)
    (hs : ∀ i, 1 ≤ i → i ≤ northCount w → (s.filter (fun c => height w c = i)).card = δ i)
    (r : ℕ) (hr : r ≤ northCount w) :
    rise δ r = (s.filter (fun c => 0 < height w c ∧ height w c ≤ r)).card := by
  induction r with
  | zero =>
    have he : s.filter (fun c => 0 < height w c ∧ height w c ≤ 0) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      omega
    rw [he, Finset.card_empty]
    simp [rise]
  | succ r ih =>
    have hsplit : s.filter (fun c => 0 < height w c ∧ height w c ≤ r + 1) =
        s.filter (fun c => 0 < height w c ∧ height w c ≤ r) ∪
          s.filter (fun c => height w c = r + 1) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hc, hpos, hle⟩
        by_cases h : height w c ≤ r
        · exact Or.inl ⟨hc, hpos, h⟩
        · exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, hpos, hle⟩ | ⟨hc, h⟩) <;> exact ⟨hc, by omega, by omega⟩
    rw [rise_succ, ih (Nat.le_of_succ_le hr), ← hs (r + 1) (by omega) hr,
      hsplit, Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro c ha hb
    simp only [Finset.mem_filter] at ha hb
    omega

private theorem rise_gap (w : List Step) (s : Finset (Column w)) (δ : ℕ → ℕ)
    (hs : ∀ i, 1 ≤ i → i ≤ northCount w → (s.filter (fun c => height w c = i)).card = δ i)
    {i r : ℕ} (hi : i ≤ r) (hr : r ≤ northCount w) :
    (s.filter (fun c => i < height w c ∧ height w c ≤ r)).card = rise δ r - rise δ i := by
  have he : s.filter (fun c => i < height w c ∧ height w c ≤ r) =
      s.filter (fun c => 0 < height w c ∧ height w c ≤ r) \
        s.filter (fun c => 0 < height w c ∧ height w c ≤ i) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hc, hlo, hhi⟩
      exact ⟨⟨hc, by omega, hhi⟩, fun h => hlo.not_ge h.2.2⟩
    · rintro ⟨⟨hc, hpos, hhi⟩, hn⟩
      exact ⟨hc, lt_of_not_ge (fun h => hn ⟨hc, hpos, h⟩), hhi⟩
  rw [he, Finset.card_sdiff_of_subset, ← rise_marks w s δ hs r hr,
    ← rise_marks w s δ hs i (hi.trans hr)]
  intro c hc
  simp only [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.1, hc.2.2.trans hi⟩

private theorem gap_count [Fintype C] (x : C → ℕ) {i r : ℕ} (hi : i ≤ r) :
    (Finset.univ.filter (fun c => i < x c ∧ x c ≤ r)).card =
      (beforeRow x (r + 1)).card - (beforeRow x (i + 1)).card := by
  have he : Finset.univ.filter (fun c => i < x c ∧ x c ≤ r) =
      beforeRow x (r + 1) \ beforeRow x (i + 1) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_beforeRow]
    omega
  rw [he, Finset.card_sdiff_of_subset]
  intro c hc
  rw [mem_beforeRow] at hc ⊢
  omega

/-- Before the destination row, the newly activated columns ahead of `c` outnumber the
    east steps. At the destination row there are enough east steps to use them all. -/
private theorem edge_count_gap (w : List Step) (δ : ℕ → ℕ) (s : Finset (Column w))
    (hs : ∀ i, 1 ≤ i → i ≤ northCount w → (s.filter (fun c => height w c = i)).card = δ i)
    {x y : Model (height w) s (northCount w)} {c : Column w} {i : ℕ}
    (e : Edge x y c i) {r : ℕ} (hir : i < r) (hrt : r ≤ y.val c) :
    let g j := (beforeRow x.val j).card
    (r < y.val c → g (r + 1) + rise δ i < g (i + 1) + rise δ r) ∧
    (r = y.val c → g (i + 1) + rise δ r ≤ g (r + 1) + rise δ i) := by
  let A := s.filter (fun d => i < height w d ∧ height w d ≤ r)
  let B := Finset.univ.filter (fun d : Column w => i < x.val d ∧ x.val d ≤ r)
  have hrn := hrt.trans (y.property.1 c).2
  have hA := rise_gap w s δ hs hir.le hrn
  have hB := gap_count x.val hir.le
  change A.card = _ at hA
  change B.card = _ at hB
  have hD := rise_mono δ hir.le
  have hg : (beforeRow x.val (i + 1)).card ≤ (beforeRow x.val (r + 1)).card :=
    (countValid_of_schedule x).2.1 (Nat.succ_le_succ hir.le)
  have hc := e.2.2.1
  let ρ := columnOrder (height w) s
  constructor
  · intro hrt'
    have hBA : B ⊆ A := by
      intro d hd
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      have hne : d ≠ c := fun he => by subst d; have := e.1; omega
      have hp : ρ d < ρ c := by
        apply lt_of_not_ge
        intro hge
        rcases hge.lt_or_eq with hgt | he
        · have hh : height w c ≤ y.val d := hc.trans (hd.1.le.trans_eq (e.2.1 d hne))
          have := y.property.2 c d hgt hh
          have := e.2.1 d hne
          omega
        · exact hne (ρ.injective he.symm)
      have hd' : i < height w d := by
        by_contra! hh
        have := e.2.2.2.2.1 d hp hh
        have := e.2.1 d hne
        omega
      exact Finset.mem_filter.mpr ⟨(later_inserted s (hc.trans_lt hd')).mp hp, hd',
        (x.property.1 d).1.trans hd.2⟩
    have hex := e.2.2.2.2.2 r hir hrt'
    unfold Ready at hex
    push Not at hex
    obtain ⟨d, hdc, hHd, hd⟩ := hex
    have hne : d ≠ c := fun he => hdc.ne (congrArg ρ he)
    have hHd' : i < height w d := by
      by_contra! hn
      have := e.2.2.2.2.1 d hdc hn
      omega
    have hdA : d ∈ A := Finset.mem_filter.mpr
      ⟨(later_inserted s (hc.trans_lt hHd')).mp hdc, hHd', hHd⟩
    have hdB : d ∉ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      have := e.2.1 d hne
      omega
    have hlt : B.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hBA, fun he => hdB (he.symm ▸ hdA)⟩)
    dsimp only
    omega
  · intro ht
    have hAB : A ⊆ B := by
      intro d hd
      obtain ⟨hds, h1, h2⟩ := Finset.mem_filter.mp hd
      have hp := (later_inserted s (hc.trans_lt h1)).mpr hds
      have hne : d ≠ c := fun he => hp.ne (congrArg ρ he)
      have hx := (x.property.1 d).1
      have hy := y.property.2 d c hp (ht ▸ h2)
      have he := e.2.1 d hne
      simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using
        (show i < x.val d ∧ x.val d ≤ r by omega)
    have hle := Finset.card_le_card hAB
    dsimp only
    omega

private theorem cut_move (a b c : List Step) (j : ℕ) :
    cutCount (a ++ b ++ (Step.east :: c)) j +
      (if northCount a < j ∧ j ≤ northCount a + northCount b then 1 else 0) =
      cutCount (a ++ [Step.east] ++ b ++ c) j := by
  have he (p : List Step) (l : ℕ) :
      cutCount (Step.east :: p) l = cutCount p l + if l = 0 then 0 else 1 := by
    cases l <;> simp
  simp only [cut_append, he, n_append, n_east, n_nil, Nat.add_zero, cut_nil, Nat.zero_add]
  split <;> split <;> split <;> omega

private theorem valley_index (p a b c : List Step)
    (hp : p = (a ++ [Step.east]) ++ (Step.north :: b) ++ c) :
    a.length + 1 = northCount a + cutCount p (northCount a + 1) ∧
      cutCount p (northCount a) < cutCount p (northCount a + 1) := by
  subst p
  have hle : northCount a + 1 ≤ northCount ((a ++ [Step.east]) ++ (Step.north :: b) ++ c) := by
    simp only [n_append, n_east, n_nil, n_north]; omega
  have h₀ : northCount (((a ++ [Step.east]) ++ (Step.north :: b) ++ c).take (a.length + 1)) =
      northCount a := by
    rw [List.append_assoc (a ++ [Step.east]), show a.length + 1 = (a ++ [Step.east]).length by simp,
      List.take_left]
    simp [n_append]
  have h₁ : northCount (((a ++ [Step.east]) ++ (Step.north :: b) ++ c).take (a.length + 2)) =
      northCount a + 1 := by
    rw [show (a ++ [Step.east]) ++ (Step.north :: b) ++ c =
        (a ++ [Step.east, Step.north]) ++ (b ++ c) by simp [List.append_assoc]]
    rw [show a.length + 2 = (a ++ [Step.east, Step.north]).length by simp, List.take_left]
    simp [n_append]
  have h₂ : northCount (((a ++ [Step.east]) ++ (Step.north :: b) ++ c).take a.length) =
      northCount a := by
    simp [List.append_assoc]
  have hh₀ := (cut_rank _ hle (a.length + 1)).not.mp (by omega)
  have hh₁ := (cut_rank _ hle (a.length + 2)).mp (by omega)
  have hh₂ := (cut_rank _ (Nat.le_of_succ_le hle) a.length).mp (le_of_eq h₂.symm)
  omega

private theorem edge_rotation (w : List Step) (δ : ℕ → ℕ) (s : Finset (Column w))
    (hs : ∀ i, 1 ≤ i → i ≤ northCount w → (s.filter (fun c => height w c = i)).card = δ i)
    {x y : Model (height w) s (northCount w)} {c : Column w} {i : ℕ}
    (e : Edge x y c i) :
    ∃ a b d : List Step,
      let p := List.ofFn (paths w s x).val
      let q := List.ofFn (paths w s y).val
      northCount a = i ∧
      p = (a ++ [Step.east]) ++ (Step.north :: b) ++ d ∧
      q = a ++ (Step.north :: b) ++ (Step.east :: d) ∧
      altitude δ ((a ++ [Step.east]) ++ (Step.north :: b)) = altitude δ (a ++ [Step.east]) ∧
      ∀ j, 0 < j → j < (Step.north :: b).length →
        altitude δ ((a ++ [Step.east]) ++ (Step.north :: b).take j) ≠ altitude δ (a ++ [Step.east]) := by
  let p := List.ofFn (paths w s x).val
  let q := List.ofFn (paths w s y).val
  let t := y.val c
  let g := cutCount p
  have hpn := (paths w s x).property.1
  have hqn := (paths w s y).property.1
  have hit : i < t := e.2.2.2.1
  have htn : t ≤ northCount p := hpn.symm ▸ (y.property.1 c).2
  have hpq (j : ℕ) : cutCount q j + (if i < j ∧ j ≤ t then 1 else 0) = g j := by
    simp only [g, p, q, paths_counts]
    exact edge_beforeRow e j
  have hg : g i < g (i + 1) := by
    have hh := card_beforeRow_succ x.val i
    have hp : 0 < (occupied x.val i).card := Finset.card_pos.mpr
      ⟨c, (mem_occupied _ _ _).mpr e.1⟩
    simp only [g, p, paths_counts]
    omega
  have hgap (r : ℕ) (hir : i < r) (hrt : r ≤ t) :
      (r < t → g (r + 1) + rise δ i < g (i + 1) + rise δ r) ∧
      (r = t → g (i + 1) + rise δ r ≤ g (r + 1) + rise δ i) := by
    simp only [g, p, paths_counts]
    exact edge_count_gap w δ s hs e hir hrt
  let l := i + g (i + 1)
  let z := t + (g (i + 1) + rise δ t - rise δ i)
  have hD := rise_mono δ hit.le
  have hlz : l < z := by dsimp [l, z]; omega
  have hlast : g t ≤ g (i + 1) + rise δ t - rise δ i := by
    by_cases ht : t = i + 1
    · rw [ht]
      have hm : rise δ i ≤ rise δ (i + 1) := rise_mono δ (Nat.le_succ i)
      omega
    · have hprev := (hgap (t - 1) (by omega) (by omega)).1 (by omega)
      have hprev' : t - 1 + 1 = t := by omega
      rw [hprev'] at hprev
      have := rise_mono δ (Nat.sub_le t 1)
      omega
  have hz₀ : t + g t ≤ z := by dsimp [z]; omega
  have hz₁ : z ≤ t + g (t + 1) := by
    have := (hgap t hit le_rfl).2 rfl
    dsimp [z]
    omega
  have hzlen : z ≤ p.length := by
    have hh : t + g (t + 1) ≤ p.length := by
      rcases htn.eq_or_lt with he | he
      · rw [he, show g (northCount p + 1) = eastCount p from cut_full p (Nat.lt_succ_self _)]
        have := counts_length p
        omega
      · have hb := (cut_rank p he p.length).mp (by simpa using he)
        change t + 1 + g (t + 1) ≤ p.length at hb
        omega
    exact hz₁.trans hh
  have hnl : northCount (p.take l) = i :=
    cut_interval p (hit.le.trans htn) (by change i + g i ≤ l; dsimp [l]; omega) le_rfl
  have hnl' : northCount (p.take (l - 1)) = i :=
    cut_interval p (hit.le.trans htn) (by change i + g i ≤ l - 1; dsimp [l]; omega)
      (by change l - 1 ≤ l; omega)
  have hnls : northCount (p.take (l + 1)) = i + 1 := by
    apply cut_interval p (hit.trans_le htn)
    · change i + 1 + g (i + 1) ≤ l + 1
      dsimp only [l]
      omega
    · have hm : g (i + 1) ≤ g (i + 1 + 1) := cut_mono p (Nat.le_succ _)
      change l + 1 ≤ i + 1 + g (i + 1 + 1)
      dsimp only [l]
      omega
  have hnz : northCount (p.take z) = t := cut_interval p htn hz₀ hz₁
  let a := p.take (l - 1)
  have has : p.take l = a ++ [Step.east] := by
    have he : l - 1 + 1 = l := by dsimp [l]; omega
    have hj : l - 1 < p.length := by omega
    have hh := List.take_succ_eq_append_getElem hj
    rw [he] at hh
    have hk : p[l - 1] = Step.east := by
      cases h' : p[l - 1] with
      | east => rfl
      | north =>
        have := congrArg northCount (List.take_succ_eq_append_getElem hj)
        rw [he, hnl, h', n_append, hnl'] at this
        simp at this
    simpa [a, hk] using hh
  have hnext : p[l]'(hlz.trans_le hzlen) = Step.north := by
    have hh := congrArg northCount (List.take_succ_eq_append_getElem (hlz.trans_le hzlen))
    rw [hnls, n_append, hnl] at hh
    cases he : p[l]'(hlz.trans_le hzlen) <;> simp [he] at hh ⊢
  let seg := (p.drop l).take (z - l)
  have hseg : p.take z = p.take l ++ seg := by
    change p.take z = p.take l ++ (p.drop l).take (z - l)
    rw [← List.take_add, Nat.add_sub_of_le hlz.le]
  have hex : ∃ b, seg = Step.north :: b := by
    cases hz : z - l with
    | zero => omega
    | succ k =>
      have hd : (p.drop l)[0]? = some Step.north := by
        rw [List.getElem?_drop, Nat.add_zero]
        exact List.getElem?_eq_some_iff.mpr ⟨hlz.trans_le hzlen, hnext⟩
      cases hdrop : p.drop l with
      | nil => simp [hdrop] at hd
      | cons s b =>
        have : s = Step.north := by simpa [hdrop] using hd
        exact ⟨b.take k, by simp [seg, hz, hdrop, this]⟩
  obtain ⟨b, hb⟩ := hex
  let d := p.drop z
  have hp : p = (a ++ [Step.east]) ++ (Step.north :: b) ++ d := by
    rw [← hb, ← has, ← hseg]
    exact (List.take_append_drop _ _).symm
  have hnb : northCount seg + i = t := by
    have hh := congrArg northCount hseg
    rw [n_append, hnl, hnz] at hh
    omega
  refine ⟨a, b, d, hnl', hp, ?_, ?_, ?_⟩
  · apply cut_determines
    · change northCount q = _
      rw [show northCount q = northCount p from hqn.trans hpn.symm]
      conv_lhs => rw [hp]
      simp only [n_append, n_east, n_nil, Nat.add_zero]
    · intro j
      have hh := cut_move a (Step.north :: b) d j
      rw [← hp] at hh
      have ht' : northCount a + northCount (Step.north :: b) = t := by
        rw [← hb]
        change northCount (p.take (l - 1)) + northCount seg = t
        omega
      change northCount a = i at hnl'
      rw [ht', hnl'] at hh
      have := hpq j
      change cutCount q j = _
      dsimp only [g] at this
      omega
  · rw [← hb, ← has, ← hseg]
    rw [altitude_eq, altitude_eq, hnl, hnz]
    have h1 := counts_length (p.take l)
    have h2 := counts_length (p.take z)
    simp only [List.length_take, min_eq_left (hlz.le.trans hzlen), min_eq_left hzlen, hnl, hnz] at h1 h2
    dsimp [l, z] at *
    omega
  · intro j hj hj'
    rw [← hb, ← has]
    have hlen : seg.length = z - l := by
      simp [seg, List.length_take, List.length_drop, Nat.sub_le_sub_right hzlen]
    rw [← hb, hlen] at hj'
    have hjz : l + j < z := by omega
    have hjs : p.take l ++ seg.take j = p.take (l + j) := by
      rw [show seg.take j = (p.drop l).take j by simp [seg, List.take_take, min_eq_left hj'.le]]
      exact List.take_add.symm
    rw [hjs, altitude_eq, altitude_eq, hnl]
    let r := northCount (p.take (l + j))
    have hr₀ : i < r := by
      have hh := n_mono_take p (show l + 1 ≤ l + j by omega)
      rwa [hnls] at hh
    have hr₁ : r ≤ t := hnz ▸ n_mono_take p hjz.le
    have hh := (cut_interval_of_take p (hjz.le.trans hzlen)).2
    change l + j ≤ r + g (r + 1) at hh
    have h1 := counts_length (p.take l)
    have h2 := counts_length (p.take (l + j))
    simp only [List.length_take, min_eq_left (hlz.le.trans hzlen), hnl] at h1
    rw [List.length_take, min_eq_left (hjz.le.trans hzlen)] at h2
    change eastCount (p.take (l + j)) + r = l + j at h2
    change (rise δ r : ℤ) - eastCount (p.take (l + j)) ≠
      (rise δ i : ℤ) - eastCount (p.take l)
    change eastCount (p.take l) + i = l at h1
    change eastCount (p.take (l + j)) + r = l + j at h2
    rcases hr₁.eq_or_lt with he | he
    · rw [he] at h2 ⊢
      have hr : r = t := he
      change northCount (p.take (l + j)) = t at hr
      have hh' : eastCount (p.take (l + j)) + t = l + j := by
        simpa only [hr] using h2
      have hl' : l = i + g (i + 1) := rfl
      have hz' : z = t + (g (i + 1) + rise δ t - rise δ i) := rfl
      omega
    · have hlt := (hgap r hr₀ hr₁).1 he
      have hl' : l = i + g (i + 1) := rfl
      omega

private theorem split_unique (δ : ℕ → ℕ) {p : List Step} {a b d a' b' d' : List Step}
    (hp : p = (a ++ [Step.east]) ++ (Step.north :: b) ++ d)
    (hp' : p = (a' ++ [Step.east]) ++ (Step.north :: b') ++ d')
    (hstart : northCount a = northCount a')
    (hret : altitude δ ((a ++ [Step.east]) ++ (Step.north :: b)) = altitude δ (a ++ [Step.east]))
    (hret' : altitude δ ((a' ++ [Step.east]) ++ (Step.north :: b')) = altitude δ (a' ++ [Step.east]))
    (hfirst : ∀ i, 0 < i → i < (Step.north :: b).length →
      altitude δ ((a ++ [Step.east]) ++ (Step.north :: b).take i) ≠ altitude δ (a ++ [Step.east]))
    (hfirst' : ∀ i, 0 < i → i < (Step.north :: b').length →
      altitude δ ((a' ++ [Step.east]) ++ (Step.north :: b').take i) ≠ altitude δ (a' ++ [Step.east])) :
    a = a' ∧ b = b' ∧ d = d' := by
  have ha := (valley_index _ _ _ _ hp).1
  have ha' := (valley_index _ _ _ _ hp').1
  rw [hstart, ← ha'] at ha
  have hpa : p.take a.length = a := by
    rw [hp]
    simp [List.append_assoc]
  have hpa' : p.take a'.length = a' := by
    rw [hp']
    simp [List.append_assoc]
  have he : a = a' := by
    rw [← hpa, ← hpa', show a.length = a'.length by omega]
  subst a'
  have he := hp.symm.trans hp'
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.cons.injEq, true_and] at he
  have htake (i : ℕ) (hi : i ≤ (Step.north :: b).length) (hi' : i ≤ (Step.north :: b').length) :
      (Step.north :: b).take i = (Step.north :: b').take i := by
    rw [← List.take_append_of_le_length (l₂ := d) hi,
      ← List.take_append_of_le_length (l₂ := d') hi']
    exact congrArg (List.take i) (by simp [he])
  have hb : (Step.north :: b).length = (Step.north :: b').length := by
    rcases lt_trichotomy (Step.north :: b).length (Step.north :: b').length with h | h | h
    · have h' := (htake _ le_rfl h.le).symm
      rw [List.take_length] at h'
      have hn := hfirst' _ (by simp) h
      rw [h', hret] at hn
      contradiction
    · exact h
    · have h' := htake _ h.le le_rfl
      rw [List.take_length] at h'
      have hn := hfirst _ (by simp) h
      rw [h', hret'] at hn
      contradiction
  have hh := htake _ le_rfl hb.le
  rw [List.take_length, hb, List.take_length] at hh
  have hbb : b = b' := (List.cons.inj hh).2
  exact ⟨rfl, hbb, List.append_cancel_left (hbb ▸ he)⟩

private theorem rotation_edge (w : List Step) (δ : ℕ → ℕ) (s : Finset (Column w))
    (h : ∀ i, 1 ≤ i → i ≤ northCount w → (s.filter (fun c => height w c = i)).card = δ i)
    (x y : Model (height w) s (northCount w))
    (hr : Rotation δ (List.ofFn (paths w s x).val) (List.ofFn (paths w s y).val)) :
    ∃ c i, Edge x y c i := by
  obtain ⟨a, b, d, hpx, hqy, hret, hfirst⟩ := hr
  let i := northCount a
  let p := List.ofFn (paths w s x).val
  have hi : i < northCount w := by
    have hh := congrArg northCount hpx
    simp only [n_append, n_east, n_nil, n_north, Nat.add_zero, (paths w s x).property.1] at hh
    dsimp [i]
    omega
  have hh := (valley_index p a b d hpx).2
  change cutCount p i < cutCount p (i + 1) at hh
  simp only [p, paths_counts, card_beforeRow_succ] at hh
  have hx : ∃ c, x.val c = i := by
    have hp : 0 < (occupied x.val i).card := by omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hp
    exact ⟨c, (mem_occupied _ _ _).mp hc⟩
  obtain ⟨c, hc⟩ := (up_iff_row x hi).mpr hx
  obtain ⟨z, hz⟩ := exists_edge_up x c i hc
  obtain ⟨a', b', d', hn', hp', hq', hret', hfirst'⟩ := edge_rotation w δ s h hz
  obtain ⟨rfl, rfl, rfl⟩ := split_unique δ hpx hp' hn'.symm hret hret' hfirst hfirst'
  have he : y = z := (paths w s).injective (Subtype.ext
    (List.ofFn_injective (hqy.trans hq'.symm)))
  exact ⟨c, i, he.symm ▸ hz⟩

private theorem paths_order (w : List Step) (δ : ℕ → ℕ) (s : Finset (Column w))
    (h : ∀ i, 1 ≤ i → i ≤ northCount w →
      (s.filter (fun c => height w c = i)).card = δ i)
    (x y : Model (height w) s (northCount w)) :
    x ≤ y ↔ AltLE δ (paths w s x) (paths w s y) := by
  constructor
  · intro hxy
    have H := edge_closure_iff.mpr hxy
    clear hxy
    induction H with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨c, i, he⟩ := he
      obtain ⟨a, b, d, _, hp, hq, hr, hf⟩ := edge_rotation w δ s h he
      exact Relation.ReflTransGen.tail ih ⟨a, b, d, hp, hq, hr, hf⟩
  · intro hxy
    have ha {a b : Dyck w} (hr : AltLE δ a b) :
        (paths w s).symm a ≤ (paths w s).symm b := by
      induction hr with
      | refl => exact le_rfl
      | @tail b c _ he ih =>
        have he' : Rotation δ
            (List.ofFn (paths w s ((paths w s).symm b)).val)
            (List.ofFn (paths w s ((paths w s).symm c)).val) := by
          simpa only [Equiv.apply_symm_apply] using he
        obtain ⟨c, i, hh⟩ := rotation_edge w δ s h _ _ he'
        exact ih.trans (edge_le hh)
    simpa only [Equiv.symm_apply_apply] using ha hxy

end Words

private noncomputable def modelOrderIso {L : Type} [Lattice L] {w : List Step}
    {δ : ℕ → ℕ} {s : Finset (Column w)}
    (h : ∀ i, 1 ≤ i → i ≤ northCount w → (s.filter (fun c => height w c = i)).card = δ i)
    (e : L ≃ Dyck w) (he : ∀ a b, a ≤ b ↔ AltLE δ (e a) (e b)) :
    L ≃o Model (height w) s (northCount w) where
  toEquiv := e.trans (paths w s).symm
  map_rel_iff' := by
    intro a b
    change (paths w s).symm (e a) ≤ (paths w s).symm (e b) ↔ a ≤ b
    rw [paths_order w δ s h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (he a b).symm

end OMA.AltTamari

open OMA.AltTamari in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12983.main := by
  classical
  intro w δ₁ δ₂ h₁ h₂ L₁ L₂ _ _ _ _ e₁ e₂ ho₁ ho₂
  obtain ⟨s₁, _, hs₁⟩ := choose_marks w δ₁ h₁
  obtain ⟨s₂, _, hs₂⟩ := choose_marks w δ₂ h₂
  let E₁ := modelOrderIso hs₁ e₁ ho₁
  let E₂ := modelOrderIso hs₂ e₂ ho₂
  obtain ⟨F, p, hF, hp⟩ := conjugate_trans
    (marked_to_empty (H := height w) (n := northCount w) s₁)
    (conjugate_symm (marked_to_empty (H := height w) (n := northCount w) s₂))
  let r₁ := transportMotion E₁
  let r₂ := transportMotion E₂
  let f : L₁ ≃ L₂ := (E₁.toEquiv.trans F).trans E₂.symm.toEquiv
  have hf (x : L₁) : f (r₁ x) = r₂ (f x) := by
    apply E₂.injective
    simp only [f, r₁, r₂, Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply, transportMotion_apply, hF]
  refine ⟨r₁, r₂, f, transportMotion_row E₁, transportMotion_row E₂, hf, ?_⟩
  intro x
  let A (y : L₁) : ℤ := downDegree y
  let B (y : L₁) : ℤ := downDegree (f y)
  let P (y : L₁) : ℤ := p (E₁ y)
  have hdiff (y : L₁) : B (r₁ y) - A (r₁ y) = P (r₁ y) - P y := by
    have hh := hp (E₁ y)
    dsimp only [A, B, P]
    rw [hf, degree_eq_upWeight E₁, degree_eq_upWeight E₂, transportMotion_apply]
    simpa only [f, Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply] using hh
  have hsum := Finset.sum_congr (s₁ := orbit r₁ x) rfl (fun y _ => hdiff y)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, orbit_reindex r₁ x B, orbit_reindex r₁ x A,
    orbit_reindex r₁ x P, sub_self] at hsum
  have he : (∑ y ∈ orbit r₁ x, A y) = ∑ y ∈ orbit r₁ x, B y :=
    (sub_eq_zero.mp hsum).symm
  dsimp only [A, B] at he
  exact_mod_cast he
