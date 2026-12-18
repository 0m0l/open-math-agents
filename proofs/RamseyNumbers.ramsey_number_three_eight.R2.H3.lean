import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R2

/-!
Proof of `OMA.R_RamseyNumbers_ramsey_number_three_eight_R2.H3`:
There exists a 27-vertex triangle-free graph with no independent set of size 8
(witnessing the lower bound R(3, 8) > 27).

We exhibit an explicit 92-edge triangle-free graph on `Fin 27` encoded by its
27-bit adjacency bitmasks, prove soundness of a recursive branch-and-bound
independent-set checker `noIndep`, and verify triangle-freeness and absence of
independent 8-sets in the Lean kernel via `decide`.
-/

namespace OMA.P_RamseyNumbers_ramsey_number_three_eight_R2_H3

private def adjMask : ℕ → ℕ
  | 0 => 145984
  | 1 => 42993812
  | 2 => 4522314
  | 3 => 8921764
  | 4 => 4346402
  | 5 => 35686488
  | 6 => 17843237
  | 7 => 17175562
  | 8 => 25304068
  | 9 => 17105945
  | 10 => 67642304
  | 11 => 4735267
  | 12 => 2654609
  | 13 => 35701769
  | 14 => 8726608
  | 15 => 12922912
  | 16 => 2802180
  | 17 => 34668945
  | 18 => 68207236
  | 19 => 34675720
  | 20 => 3014722
  | 21 => 85012512
  | 22 => 83920916
  | 23 => 67158282
  | 24 => 39846848
  | 25 => 84549666
  | 26 => 48497664
  | _ => 0

private def adjBool (u v : Fin 27) : Bool := (adjMask u.val).testBit v.val

private lemma adjBool_symm : ∀ u v : Fin 27, adjBool u v = adjBool v u := by decide

private lemma adjBool_irrefl : ∀ u : Fin 27, adjBool u u = false := by decide

private def G27 : SimpleGraph (Fin 27) where
  Adj u v := adjBool u v = true
  symm := ⟨fun u v h => by rw [adjBool_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [adjBool_irrefl] at h; exact Bool.noConfusion h⟩

private def noTriEdge (u v : Fin 27) : Bool :=
  !adjBool u v || ((adjMask u.val &&& adjMask v.val) == 0)

private lemma noTri_check : ∀ u v : Fin 27, noTriEdge u v = true := by decide

private lemma G27_cliqueFree3 : G27.CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 : adjBool u v = true := hs.1 (by simp) (by simp) huv
  have h2 : adjBool u w = true := hs.1 (by simp) (by simp) huw
  have h3 : adjBool v w = true := hs.1 (by simp) (by simp) hvw
  have htri := noTri_check u v
  unfold noTriEdge at htri
  rw [h1] at htri
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at htri
  have hbit : (adjMask u.val &&& adjMask v.val).testBit w.val = true := by
    rw [Nat.testBit_and]
    exact Bool.and_eq_true_iff.mpr ⟨h2, h3⟩
  rw [htri] at hbit
  simp at hbit

private def noIndep : ℕ → List (Fin 27) → ℕ → Bool
  | _, _, 0 => false
  | _, [], _ + 1 => true
  | 0, _ :: _, _ + 1 => false
  | fuel + 1, v :: vs, k + 1 =>
    if vs.length < k then true
    else noIndep fuel (vs.filter (fun w => !adjBool v w)) k && noIndep fuel vs (k + 1)

private lemma noIndep_sound_aux :
    ∀ fuel : ℕ, ∀ (l : List (Fin 27)) (k : ℕ),
      noIndep fuel l k = true →
      ∀ S : Finset (Fin 27), (∀ x ∈ S, x ∈ l) → S.card = k →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → adjBool x y = false) → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro l k hok S hsub hcard _
    cases k with
    | zero => simp [noIndep] at hok
    | succ k' =>
      cases l with
      | nil =>
        have hSe : S = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; exact List.not_mem_nil (hsub x hx)
        subst hSe; simp at hcard
      | cons _ _ => simp [noIndep] at hok
  | succ fuel ih =>
    intro l k hok S hsub hcard hind
    cases k with
    | zero => simp [noIndep] at hok
    | succ k' =>
      cases l with
      | nil =>
        have hSe : S = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; exact List.not_mem_nil (hsub x hx)
        subst hSe; simp at hcard
      | cons v vs =>
        unfold noIndep at hok
        by_cases hlt : vs.length < k'
        · have hsub_toF : S ⊆ (v :: vs).toFinset := fun x hx => List.mem_toFinset.mpr (hsub x hx)
          have hc1 : S.card ≤ (v :: vs).toFinset.card := Finset.card_le_card hsub_toF
          have hc2 : (v :: vs).toFinset.card ≤ (v :: vs).length := List.toFinset_card_le _
          simp only [List.length_cons] at hc2
          omega
        · rw [if_neg hlt, Bool.and_eq_true] at hok
          rcases hok with ⟨hinc, hexc⟩
          by_cases hv : v ∈ S
          · let S' := S.erase v
            have hS'_card : S'.card = k' := by
              rw [Finset.card_erase_of_mem hv, hcard]; omega
            have hS'_sub : ∀ x ∈ S', x ∈ vs.filter (fun w => !adjBool v w) := by
              intro x hx
              have hxne : x ≠ v := Finset.ne_of_mem_erase hx
              have hxS : x ∈ S := Finset.mem_of_mem_erase hx
              have hxmem : x ∈ vs := by
                rcases List.mem_cons.mp (hsub x hxS) with rfl | hvs
                · exact absurd rfl hxne
                · exact hvs
              have hna : adjBool v x = false := hind v hv x hxS hxne.symm
              exact List.mem_filter.mpr ⟨hxmem, by simp [hna]⟩
            have hS'_ind : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → adjBool x y = false :=
              fun x hx y hy hxy => hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
            exact ih (vs.filter (fun w => !adjBool v w)) k' hinc S' hS'_sub hS'_card hS'_ind
          · have hS_sub : ∀ x ∈ S, x ∈ vs := by
              intro x hx
              rcases List.mem_cons.mp (hsub x hx) with rfl | hvs
              · exact absurd hx hv
              · exact hvs
            exact ih vs (k' + 1) hexc S hS_sub hcard hind

private lemma noIndep_check : noIndep 27 (List.finRange 27) 8 = true := by decide

private lemma G27_compl_cliqueFree8 : (G27ᶜ).CliqueFree 8 := by
  intro S hS
  apply noIndep_sound_aux 27 (List.finRange 27) 8 noIndep_check S
    (fun x _ => List.mem_finRange x) hS.2
  intro x hx y hy hxy
  have hne : ¬ G27.Adj x y := (hS.1 hx hy hxy).2
  change ¬ (adjBool x y = true) at hne
  exact Bool.eq_false_iff.mpr hne

end OMA.P_RamseyNumbers_ramsey_number_three_eight_R2_H3

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R2.H3 :=
  ⟨OMA.P_RamseyNumbers_ramsey_number_three_eight_R2_H3.G27,
   OMA.P_RamseyNumbers_ramsey_number_three_eight_R2_H3.G27_cliqueFree3,
   OMA.P_RamseyNumbers_ramsey_number_three_eight_R2_H3.G27_compl_cliqueFree8⟩
