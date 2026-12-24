import OMAStatements.S_mo_498549
import Mathlib
open OMA.S_mo_498549
private lemma between {m B : ℕ} (u : Fin m → Fin (B+1)) (a v b : Fin (B+1)) (ha : a ≤ v) (hb : v ≤ b) {C : Set (Pt (m+1))} (hc : Convex ℝ C) (h₁ : boxPt u a ∈ C) (h₂ : boxPt u b ∈ C) : boxPt u v ∈ C := by
  by_cases e : a = b
  · have : v = a := le_antisymm (e ▸ hb) ha
    simpa [this] using h₁
  have hlt : (a.val : ℝ) < b.val := by exact_mod_cast lt_of_le_of_ne (ha.trans hb) e
  have hle : (a.val : ℝ) ≤ v.val := by exact_mod_cast ha
  have hle' : (v.val : ℝ) ≤ b.val := by exact_mod_cast hb
  let t := ((v.val : ℝ)-a.val)/(b.val-a.val)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle) (by linarith)
  have ht' : t ≤ 1 := (div_le_one (by linarith : 0 < (b.val : ℝ)-a.val)).mpr (by linarith)
  have H := hc h₁ h₂ (sub_nonneg.mpr ht') ht (show 1-t+t=1 by ring)
  convert H using 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [boxPt,t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
  · simp [boxPt]; ring
private def decode {m B : ℕ} (c : (Fin m → Fin (B+1)) → Option (Fin (B+1) × Fin (B+1))) : Set (Pt (m+1)) :=
  convexHull ℝ {x | ∃ u a b, c u = some (a,b) ∧ (x = boxPt u a ∨ x = boxPt u b)}
theorem OMA.solution : type_of% @OMA.S_mo_498549.main := by
  classical
  intro m k hk B hbox
  let U := Fin m → Fin (B+1)
  let V := Fin (B+1)
  let D := U → Option (V × V)
  refine ⟨Finset.univ.image (@decode m B), ?_, ?_⟩
  · calc
      _ ≤ Fintype.card D := Finset.card_image_le.trans_eq (Finset.card_univ)
      _ = _ := by simp [D,U,V,pow_two,Nat.add_comm]
  intro P hP
  obtain ⟨s,hs⟩ := hbox P hP
  let f (u : U) := Finset.univ.filter (fun v : V => (u,v) ∈ s)
  let c : D := fun u => if h : (f u).Nonempty then some ((f u).min' h,(f u).max' h) else none
  refine ⟨decode c, Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩, ?_⟩
  suffices decode c = convexHull ℝ ((fun p : U × V => boxPt p.1 p.2) '' (s : Set _)) by rwa [this]
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ..)
    rintro x ⟨u,a,b,h,he⟩
    dsimp [c] at h
    split at h
    next hn =>
      cases h
      apply subset_convexHull
      rcases he with rfl|rfl
      · exact ⟨_,(Finset.mem_filter.mp ((f u).min'_mem hn)).2,rfl⟩
      · exact ⟨_,(Finset.mem_filter.mp ((f u).max'_mem hn)).2,rfl⟩
    next => contradiction
  · apply convexHull_min _ (convex_convexHull ..)
    rintro _ ⟨⟨u,v⟩,hv,rfl⟩
    have hv' : v ∈ f u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    have hn : (f u).Nonempty := ⟨v,hv'⟩
    have hh : c u = some ((f u).min' hn,(f u).max' hn) := dif_pos hn
    apply between u ((f u).min' hn) v ((f u).max' hn) ((f u).min'_le _ hv') ((f u).le_max' _ hv') (convex_convexHull ..)
    · exact subset_convexHull ℝ _ ⟨u,_,_,hh,Or.inl rfl⟩
    · exact subset_convexHull ℝ _ ⟨u,_,_,hh,Or.inr rfl⟩
