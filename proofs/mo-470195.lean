import OMAStatements.S_mo_470195
namespace OMA.P_mo_470195
open OMA.S_mo_470195
theorem dot_zero {K : Type} [Lean.Grind.Field K] : ∀ {m : Nat} (y : Fin m → K),
    dot (fun _ => (0 : K)) y = 0
  | 0, _ => rfl
  | m + 1, y => by
    simp only [dot]
    rw [dot_zero (m := m) (fun j => y j.succ)]
    grind
theorem dot_split {K : Type} [Lean.Grind.Field K] : ∀ {m : Nat} (a y : Fin m → K) (i : Fin m),
    dot a y = dot a (patch y i 0) + a i * y i
  | 0, _, _, i => i.elim0
  | m + 1, a, y, i => by
    induction i using Fin.cases with
    | zero =>
      have h : (fun j : Fin m => patch y 0 (0 : K) j.succ) = fun j => y j.succ := by
        funext j
        simp only [patch, Fin.succ_ne_zero, if_false]
      simp only [dot]
      rw [h]
      simp only [patch, if_true]
      grind
    | succ i' =>
      have ih := dot_split (fun j => a j.succ) (fun j => y j.succ) i'
      have h : (fun j : Fin m => patch y i'.succ (0 : K) j.succ) =
          patch (fun j => y j.succ) i' 0 := by
        funext j
        simp only [patch, Fin.succ_inj]
      have h0 : patch y i'.succ (0 : K) 0 = y 0 := by
        simp only [patch]
        rw [if_neg (Fin.succ_ne_zero i').symm]
      simp only [dot]
      rw [h, h0, ih]
      grind
theorem patch_patch {K : Type} {m : Nat} (y : Fin m → K) (i : Fin m) (c d : K) :
    patch (patch y i c) i d = patch y i d := by
  funext j
  simp only [patch]
  by_cases h : j = i <;> simp [h]
theorem patch_at {K : Type} {m : Nat} (y : Fin m → K) (i : Fin m) (c : K) :
    patch y i c i = c := by
  simp [patch]
theorem dot_patch {K : Type} [Lean.Grind.Field K] {m : Nat} (a y : Fin m → K) (i : Fin m) (c : K) :
    dot a (patch y i c) = dot a (patch y i 0) + a i * c := by
  rw [dot_split a (patch y i c) i, patch_patch, patch_at]
end OMA.P_mo_470195
/-- On constant labelings both sides vanish; otherwise pick an edge i with distinct endpoint labels and solve the linear equation for the i-th edge coordinate. -/
theorem OMA.solution : type_of% @OMA.S_mo_470195.main := by
  intro K _ n m l r o F hconn x
  refine ⟨?_, ?_⟩
  · intro hc y
    unfold OMA.S_mo_470195.eqn
    have ha : (fun j => x (l j) - x (r j)) = fun _ => (0 : K) := by
      funext j
      rw [hc (l j), hc (r j)]
      grind
    have hx : (fun _ : Fin n => x o) = x := funext fun j => (hc j).symm
    rw [ha, OMA.P_mo_470195.dot_zero, hx]
    grind
  · intro hnc
    have hex : ∃ i, x (l i) ≠ x (r i) :=
      Classical.byContradiction fun h =>
        hnc (hconn x fun i => Classical.byContradiction fun h' => h ⟨i, h'⟩)
    obtain ⟨i, hi⟩ := hex
    have hai : x (l i) - x (r i) ≠ 0 := by grind
    refine ⟨i, fun y => OMA.S_mo_470195.patch y i
      ((F (fun _ => x o) - F x - OMA.S_mo_470195.dot (fun j => x (l j) - x (r j))
        (OMA.S_mo_470195.patch y i 0)) / (x (l i) - x (r i))), ?_, ?_⟩
    · intro y hy
      constructor
      · unfold OMA.S_mo_470195.eqn
        rw [OMA.P_mo_470195.dot_patch]
        grind
      · rw [OMA.P_mo_470195.patch_patch]
        funext j
        simp only [OMA.S_mo_470195.patch]
        by_cases h : j = i
        · subst h; simp [hy]
        · simp [h]
    · intro y hy
      constructor
      · exact OMA.P_mo_470195.patch_at _ _ _
      · unfold OMA.S_mo_470195.eqn at hy
        have hs := OMA.P_mo_470195.dot_split (fun j => x (l j) - x (r j)) y i
        simp only [OMA.P_mo_470195.patch_patch]
        have hc : (F (fun _ => x o) - F x - OMA.S_mo_470195.dot (fun j => x (l j) - x (r j))
            (OMA.S_mo_470195.patch y i 0)) / (x (l i) - x (r i)) = y i := by
          grind
        rw [hc]
        funext j
        simp only [OMA.S_mo_470195.patch]
        by_cases h : j = i
        · subst h; simp
        · simp [h]
