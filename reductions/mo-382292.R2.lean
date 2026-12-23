import OMAStatements.S_mo_382292

namespace OMA.R_mo_382292_R2

-- Credit: @bigdegenenergy.

/-- Closed segments on a common affine line have a two-point transversal
if no three of them are pairwise disjoint. -/
def H1 : Prop :=
  ∀ F : Finset (Set (EuclideanSpace ℝ (Fin 2))),
    (∃ o v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
      ∀ A ∈ F, ∃ l r : ℝ, l ≤ r ∧ A = (fun t : ℝ => o + t • v) '' Set.Icc l r) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
      ¬ (Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)) →
    ∃ x y : EuclideanSpace ℝ (Fin 2), ∀ A ∈ F, x ∈ A ∨ y ∈ A

/-- The remaining planar problem, when no common affine line represents
all the members as nonempty closed segments. -/
def H2 : Prop :=
  ∀ F : Finset (Set (EuclideanSpace ℝ (Fin 2))), 100 ≤ F.card →
    (∀ A ∈ F, Convex ℝ A) →
    (∀ G : Finset (Set (EuclideanSpace ℝ (Fin 2))), G ⊆ F → G.card = 100 →
      ∃ p : Fin 2 → EuclideanSpace ℝ (Fin 2), ∀ A ∈ G, ∃ i : Fin 2, p i ∈ A) →
    (¬ ∃ o v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
      ∀ A ∈ F, ∃ l r : ℝ, l ≤ r ∧ A = (fun t : ℝ => o + t • v) '' Set.Icc l r) →
    ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ A ∈ F, ∃ i : Fin 3, p i ∈ A

private theorem greedy_intervals {α : Type*} (s : Finset α) (l r : α → ℝ)
    (hlr : ∀ A ∈ s, l A ≤ r A)
    (h : ∀ A ∈ s, ∀ B ∈ s, ∀ C ∈ s, ¬ (r A < l B ∧ r B < l C)) :
    ∃ x y : ℝ, ∀ A ∈ s, x ∈ Set.Icc (l A) (r A) ∨ y ∈ Set.Icc (l A) (r A) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨A, hA, hmin⟩ := s.exists_min_image r hs
    let tail := s.filter (fun B => r A < l B)
    by_cases ht : tail.Nonempty
    · obtain ⟨B, hB, hmin'⟩ := tail.exists_min_image r ht
      have hBt : B ∈ s ∧ r A < l B := Finset.mem_filter.mp hB
      refine ⟨r A, r B, ?_⟩
      intro C hC
      by_cases hc : l C ≤ r A
      · exact Or.inl ⟨hc, hmin C hC⟩
      · have hCt : C ∈ tail := Finset.mem_filter.mpr ⟨hC, lt_of_not_ge hc⟩
        exact Or.inr ⟨le_of_not_gt (fun hBC => h A hA B hBt.1 C hC ⟨hBt.2, hBC⟩),
          hmin' C hCt⟩
    · refine ⟨r A, r A, ?_⟩
      intro C hC
      exact Or.inl ⟨le_of_not_gt (fun hc => ht ⟨C, Finset.mem_filter.mpr ⟨hC, hc⟩⟩),
        hmin C hC⟩
  · exact ⟨0, 0, fun A hA => (hs ⟨A, hA⟩).elim⟩

/-- Select the least right endpoint, then the least right endpoint of the
segments missed by the first point. A segment missed by both would give
three disjoint segments, in order along the line. -/
theorem closed_segments : H1 := by
  classical
  intro F hline hdisj
  obtain ⟨o, v, hv, hseg⟩ := hline
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => o + t • v
  have hf : Function.Injective f := by
    intro a b hab
    have he : a • v = b • v := add_left_cancel hab
    have hz : (a - b) • v = 0 := by rw [sub_smul, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)
  have hend : ∀ A : {A // A ∈ F}, ∃ l r : ℝ, l ≤ r ∧
      A.val = f '' Set.Icc l r := fun A => hseg A.val A.property
  choose l r hlr heq using hend
  have separated (A B : {A // A ∈ F}) (hab : r A < l B) : Disjoint A.val B.val := by
    rw [heq A, heq B, Set.disjoint_left]
    rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
    have he : a = b := hf (hax.trans hbx.symm)
    exact (not_lt_of_ge (le_trans (he ▸ hb.1) ha.2)) hab
  have hchain : ∀ A ∈ F.attach, ∀ B ∈ F.attach, ∀ C ∈ F.attach,
      ¬ (r A < l B ∧ r B < l C) := by
    intro A _ B _ C _ h
    exact hdisj A.val A.property B.val B.property C.val C.property
      ⟨separated A B h.1, separated A C (lt_trans (lt_of_lt_of_le h.1 (hlr B)) h.2),
        separated B C h.2⟩
  obtain ⟨x, y, hxy⟩ := greedy_intervals F.attach l r (fun A _ => hlr A) hchain
  refine ⟨f x, f y, ?_⟩
  intro A hA
  let A' : {A // A ∈ F} := ⟨A, hA⟩
  change f x ∈ A'.val ∨ f y ∈ A'.val
  rw [heq A']
  rcases hxy A' (Finset.mem_attach F A') with hx | hy
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨y, hy, rfl⟩

private theorem no_disjoint_triple
    (F : Finset (Set (EuclideanSpace ℝ (Fin 2)))) (hF : 100 ≤ F.card)
    (hlocal : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin 2))), G ⊆ F → G.card = 100 →
      ∃ p : Fin 2 → EuclideanSpace ℝ (Fin 2), ∀ A ∈ G, ∃ i : Fin 2, p i ∈ A) :
    ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
      ¬ (Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) := by
  classical
  intro A hA B hB C hC hD
  let T : Finset (Set (EuclideanSpace ℝ (Fin 2))) := {A, B, C}
  have hTF : T ⊆ F := by
    intro X hX
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hC
  have hT : T.card ≤ 100 := by
    change ({A, B, C} : Finset (Set (EuclideanSpace ℝ (Fin 2)))).card ≤ 100
    calc
      _ ≤ ({B, C} : Finset (Set (EuclideanSpace ℝ (Fin 2)))).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ({C} : Finset (Set (EuclideanSpace ℝ (Fin 2)))).card + 1 + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ 100 := by simp
  obtain ⟨G, hTG, hGF, hG⟩ := Finset.exists_subsuperset_card_eq hTF hT hF
  obtain ⟨p, hp⟩ := hlocal G hGF hG
  obtain ⟨i, hi⟩ := hp A (hTG (by simp [T]))
  obtain ⟨j, hj⟩ := hp B (hTG (by simp [T]))
  obtain ⟨k, hk⟩ := hp C (hTG (by simp [T]))
  have hij : i ≠ j := fun e => Set.disjoint_left.mp hD.1 hi (e.symm ▸ hj)
  have hik : i ≠ k := fun e => Set.disjoint_left.mp hD.2.1 hi (e.symm ▸ hk)
  have hjk : j ≠ k := fun e => Set.disjoint_left.mp hD.2.2 hj (e.symm ▸ hk)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Split according to whether all members are segments on one common line.
The 100-set condition implies the packing bound needed in the first branch
by extending any three chosen members to a 100-member subfamily. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_382292.main := by
  classical
  intro h1 h2 F hF hconv hlocal
  by_cases hline : ∃ o v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
      ∀ A ∈ F, ∃ l r : ℝ, l ≤ r ∧ A = (fun t : ℝ => o + t • v) '' Set.Icc l r
  · obtain ⟨x, y, hxy⟩ := h1 F hline (no_disjoint_triple F hF hlocal)
    refine ⟨![x, y, y], ?_⟩
    intro A hA
    rcases hxy A hA with hx | hy
    · exact ⟨0, hx⟩
    · exact ⟨1, hy⟩
  · exact h2 F hF hconv hlocal hline

end OMA.R_mo_382292_R2
