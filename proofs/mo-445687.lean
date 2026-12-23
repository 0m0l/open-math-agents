import OMAStatements.S_mo_445687

-- Problem: mo-445687
-- Credit: @apullin

namespace OMA.MO445687

open OMA.S_mo_445687

theorem gridDist_eq_zero (u v : Site) : gridDist u v = 0 ↔ u = v := by
  simp [gridDist, Nat.add_eq_zero_iff, Prod.ext_iff, sub_eq_zero]

theorem gridDist_triangle (u v w : Site) : gridDist u w ≤ gridDist u v + gridDist v w := by
  have hx := Int.natAbs_add_le (u.1 - v.1) (v.1 - w.1)
  have hy := Int.natAbs_add_le (u.2 - v.2) (v.2 - w.2)
  rw [sub_add_sub_cancel] at hx hy
  unfold gridDist
  omega

def AvoidsThreshold (color : Site → Fin 7) : Prop :=
  ∀ u v, color u = color v → gridDist u v ≠ (color u).val + 1

def HasDescent (color : Site → Fin 7) : Prop :=
  ∀ u v, color u = color v → 1 < gridDist u v → gridDist u v < (color u).val + 1 →
    ∃ w, gridDist u w = 1 ∧ color u = color w ∧ gridDist w v < gridDist u v

theorem island_lt {color : Site → Fin 7} (h : AvoidsThreshold color)
    {u v : Site} (path : SameIsland color u v) :
    color u = color v ∧ gridDist u v < (color u).val + 1 := by
  unfold SameIsland at path
  induction path with
  | refl => exact ⟨rfl, by simp [gridDist]⟩
  | @tail v w _ edge ih =>
    have hc := ih.1.trans edge.2
    have ht := gridDist_triangle u v w
    have hne := h u w hc
    exact ⟨hc, by omega⟩

theorem island_of_lt {color : Site → Fin 7} (h : HasDescent color)
    {u v : Site} (hc : color u = color v) (hlt : gridDist u v < (color u).val + 1) :
    SameIsland color u v := by
  have aux : ∀ n : ℕ, ∀ a b : Site, gridDist a b = n →
      color a = color b → n < (color a).val + 1 → SameIsland color a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hd he hsmall
      by_cases h0 : n = 0
      · have e := (gridDist_eq_zero a b).mp (hd.trans h0)
        subst b
        exact Relation.ReflTransGen.refl
      by_cases h1 : n = 1
      · exact Relation.ReflTransGen.single ⟨hd.trans h1, he⟩
      obtain ⟨w, hstep, hcolor, hdecr⟩ := h a b he (by omega) (by omega)
      exact Relation.ReflTransGen.head ⟨hstep, hcolor⟩
        (ih (gridDist w b) (by omega) w b rfl (hcolor.symm.trans he) (by rw [← hcolor]; omega))
  exact aux _ u v rfl hc hlt

theorem valid_of_local {color : Site → Fin 7} (h : AvoidsThreshold color)
    (s : HasDescent color) (u v : Site) (hc : color u = color v) :
    (SameIsland color u v ∧ gridDist u v < (color u).val + 1) ∨
    (¬ SameIsland color u v ∧ (color u).val + 1 < gridDist u v) := by
  by_cases hlt : gridDist u v < (color u).val + 1
  · exact Or.inl ⟨island_of_lt s hc hlt, hlt⟩
  · exact Or.inr ⟨fun path => hlt (island_lt h path).2, by have := h u v hc; omega⟩

private def shift (u δ : Site) : Site := (u.1 + δ.1, u.2 + δ.2)

private def units : Fin 4 → Site := ![(1, 0), (-1, 0), (0, 1), (0, -1)]

private def mod8 (a : ℤ) : Fin 8 :=
  ⟨(a % 8).toNat, by omega⟩

/-- Rows of the periodic tile, using thresholds minus one as the Fin values. -/
private def tile : Fin 8 → Fin 8 → Fin 7 :=
  ![![6, 3, 1, 0, 4, 0, 2, 0],
    ![1, 2, 2, 2, 0, 3, 0, 1],
    ![4, 0, 2, 0, 1, 3, 3, 0],
    ![4, 4, 1, 5, 3, 3, 3, 2],
    ![2, 0, 1, 0, 6, 3, 2, 2],
    ![0, 3, 0, 2, 0, 1, 1, 2],
    ![1, 3, 3, 1, 4, 4, 0, 5],
    ![3, 3, 3, 4, 4, 4, 5, 5]]

private def latticeColor (u : Site) : Fin 7 := tile (mod8 u.2) (mod8 u.1)

private def localRule (u δ : Site) : Prop :=
  let d := gridDist (0, 0) δ
  let c := (latticeColor u).val + 1
  latticeColor u = latticeColor (shift u δ) →
    d ≠ c ∧ (1 < d → d < c → ∃ i : Fin 4,
      latticeColor u = latticeColor (shift u (units i)) ∧ gridDist (units i) δ < d)

private instance (u δ : Site) : Decidable (localRule u δ) := by
  unfold localRule
  infer_instance

private def offset (a b : Fin 15) : Site := ((a.val : ℤ) - 7, (b.val : ℤ) - 7)

private def allFin (n : ℕ) (f : Fin n → Bool) : Bool := (List.finRange n).all f

private theorem allFin_apply {n : ℕ} {f : Fin n → Bool} (h : allFin n f = true)
    (i : Fin n) : f i = true := List.all_eq_true.mp h i (List.mem_finRange i)

private def checkAt (u δ : Site) : Bool :=
  if gridDist (0, 0) δ ≤ (latticeColor u).val + 1 then decide (localRule u δ) else true

private theorem checkAt_sound {u δ : Site} (h : checkAt u δ = true) : localRule u δ := by
  unfold checkAt at h
  split at h
  · exact of_decide_eq_true h
  · unfold localRule
    dsimp only
    intro _
    exact ⟨by omega, fun _ hlt => by omega⟩

-- Check every starting residue and every displacement in [-7, 7]².
private def checkTile : Bool :=
  allFin 8 fun x => allFin 8 fun y => allFin 15 fun a => allFin 15 fun b =>
    checkAt ((x.val : ℤ), (y.val : ℤ)) (offset a b)

private theorem checkTile_true : checkTile = true := by
  decide +kernel

private theorem tile_checked (x y : Fin 8) (a b : Fin 15) :
    localRule ((x.val : ℤ), (y.val : ℤ)) (offset a b) :=
  checkAt_sound (allFin_apply (allFin_apply (allFin_apply (allFin_apply checkTile_true x) y) a) b)

private def rep (u : Site) : Site := ((mod8 u.1).val, (mod8 u.2).val)

private theorem gridDist_shift (u s t : Site) : gridDist (shift u s) (shift u t) = gridDist s t := by
  simp [gridDist, shift]

private theorem shift_zero (u : Site) : shift u (0, 0) = u := by
  simp [shift]

private theorem units_dist (i : Fin 4) : gridDist (0, 0) (units i) = 1 := by
  fin_cases i <;> decide

private theorem color_rep_shift (u δ : Site) :
    latticeColor (shift (rep u) δ) = latticeColor (shift u δ) := by
  have hm (a b : ℤ) : mod8 (((mod8 a).val : ℤ) + b) = mod8 (a + b) := by
    apply Fin.ext
    change (((((a % 8).toNat : ℕ) : ℤ) + b) % 8).toNat = ((a + b) % 8).toNat
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (8 : ℤ) ≠ 0)), Int.emod_add_emod]
  simp only [latticeColor, shift, rep, hm]

private theorem color_rep (u : Site) : latticeColor (rep u) = latticeColor u := by
  simpa only [shift_zero] using color_rep_shift u (0, 0)

private theorem offset_eq (δ : Site) (hd : gridDist (0, 0) δ ≤ 7) :
    ∃ a b : Fin 15, offset a b = δ := by
  have h : δ.1.natAbs + δ.2.natAbs ≤ 7 := by simpa [gridDist] using hd
  let a : Fin 15 := ⟨(δ.1 + 7).toNat, by omega⟩
  let b : Fin 15 := ⟨(δ.2 + 7).toNat, by omega⟩
  refine ⟨a, b, Prod.ext ?_ ?_⟩ <;> dsimp [offset, a, b] <;> omega

private theorem all_local
    (u δ : Site) (hd : gridDist (0, 0) δ ≤ 7) : localRule u δ := by
  obtain ⟨a, b, rfl⟩ := offset_eq δ hd
  have h : localRule (rep u) (offset a b) := tile_checked (mod8 u.1) (mod8 u.2) a b
  simpa only [localRule, color_rep, color_rep_shift] using h

private theorem pair_checked
    (u v : Site) (hc : latticeColor u = latticeColor v) (hb : gridDist u v ≤ 7) :
    gridDist u v ≠ (latticeColor u).val + 1 ∧
      (1 < gridDist u v → gridDist u v < (latticeColor u).val + 1 →
        ∃ w, gridDist u w = 1 ∧ latticeColor u = latticeColor w ∧ gridDist w v < gridDist u v) := by
  let δ : Site := (v.1 - u.1, v.2 - u.2)
  have hv : shift u δ = v := by
    apply Prod.ext <;> dsimp [shift, δ] <;> omega
  have hd : gridDist (0, 0) δ = gridDist u v := by
    rw [← gridDist_shift u, shift_zero, hv]
  have hc' : latticeColor u = latticeColor (shift u δ) := hv.symm ▸ hc
  obtain ⟨havoid, hnear⟩ := all_local u δ (hd.symm ▸ hb) hc'
  refine ⟨hd ▸ havoid, ?_⟩
  intro h₁ h₂
  obtain ⟨i, hi, hdist⟩ := hnear (hd.symm ▸ h₁) (hd.symm ▸ h₂)
  refine ⟨shift u (units i), ?_, hi, ?_⟩
  · simpa only [shift_zero] using (gridDist_shift u (0, 0) (units i)).trans (units_dist i)
  · calc
      gridDist (shift u (units i)) v = gridDist (units i) δ := by rw [← hv, gridDist_shift]
      _ < gridDist u v := hd ▸ hdist

end OMA.MO445687

open OMA.MO445687 in
theorem OMA.solution : type_of% @OMA.S_mo_445687.main := by
  refine ⟨latticeColor, valid_of_local ?_ ?_⟩
  · intro u v hc hd
    have hc7 := (latticeColor u).isLt
    exact (pair_checked u v hc (by omega)).1 hd
  · intro u v hc h₁ h₂
    have hc7 := (latticeColor u).isLt
    exact (pair_checked u v hc (by omega)).2 h₁ h₂
