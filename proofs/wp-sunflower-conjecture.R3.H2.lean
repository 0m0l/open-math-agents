import OMAReductions.R_wp_sunflower_conjecture_R3
import Mathlib

-- Step wp-sunflower-conjecture.R3.H2: Erdos-Rado sunflower lemma by induction on k with M = r (k+1) M': either some point lies in more than M' sets, and the induction hypothesis applied to those sets with the point removed gives a sunflower to which the point is added back, or r pairwise disjoint sets are picked greedily.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_wp_sunflower_conjecture_R3.H2 := by
  show ∀ r : ℕ, 2 < r → ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → M < F.card → ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧ ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y
  intro r hr k
  induction k with
  | zero =>
    refine ⟨1, fun n F hF hM => ?_⟩
    exfalso
    have hsub : F ⊆ {∅} := by
      intro A hA
      rw [Finset.mem_singleton]
      exact Finset.card_eq_zero.mp (hF A hA)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨r * (k + 1) * M, fun n F hF hcard => ?_⟩
    by_cases hheavy : ∃ x : Fin n, M < (F.filter fun A => x ∈ A).card
    · obtain ⟨x, hx⟩ := hheavy
      have hinj : Set.InjOn (fun A : Finset (Fin n) => A.erase x) ((F.filter fun A => x ∈ A : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
        intro A hA B hB hAB
        have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
        have hxB : x ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
        have h1 : A.erase x = B.erase x := hAB
        rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, h1]
      have hF' : ∀ A ∈ (F.filter fun A => x ∈ A).image (fun A => A.erase x), A.card = k := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        have hB' := Finset.mem_filter.mp hB
        have h1 := Finset.card_erase_of_mem hB'.2
        have h2 := hF B hB'.1
        show (B.erase x).card = k
        omega
      have hcard' : M < ((F.filter fun A => x ∈ A).image (fun A => A.erase x)).card := by
        rw [Finset.card_image_of_injOn hinj]
        exact hx
      obtain ⟨G', hG'sub, hG'card, Y', hY'⟩ := hM n _ hF' hcard'
      have hxnot : ∀ B ∈ G', x ∉ B := by
        intro B hB
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hG'sub hB)
        exact Finset.notMem_erase x A
      have hinj2 : Set.InjOn (fun B : Finset (Fin n) => insert x B) (G' : Set (Finset (Fin n))) := by
        intro A hA B hB hAB
        have h1 : insert x A = insert x B := hAB
        have hxA := hxnot A (Finset.mem_coe.mp hA)
        have hxB := hxnot B (Finset.mem_coe.mp hB)
        rw [← Finset.erase_insert hxA, ← Finset.erase_insert hxB, h1]
      refine ⟨G'.image (fun B => insert x B), ?_, ?_, insert x Y', ?_⟩
      · intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp (hG'sub hB)
        have hC' := Finset.mem_filter.mp hC
        show insert x (C.erase x) ∈ F
        rw [Finset.insert_erase hC'.2]
        exact hC'.1
      · rw [Finset.card_image_of_injOn hinj2]
        exact hG'card
      · intro A hA B hB hne
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
        have hne' : A' ≠ B' := fun h => hne (congrArg (fun B => insert x B) h)
        show insert x A' ∩ insert x B' = insert x Y'
        rw [← Finset.insert_inter_distrib, hY' A' hA' B' hB' hne']
    · push Not at hheavy
      have hgreedy : ∀ j : ℕ, j ≤ r → ∃ D : Finset (Finset (Fin n)), D ⊆ F ∧ D.card = j ∧ ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B := by
        intro j
        induction j with
        | zero =>
          intro _
          exact ⟨∅, Finset.empty_subset _, Finset.card_empty, fun A hA => absurd hA (Finset.notMem_empty A)⟩
        | succ j ihj =>
          intro hj
          obtain ⟨D, hDF, hDc, hDd⟩ := ihj (by omega)
          have hXc : (D.biUnion id).card ≤ j * (k + 1) := by
            calc (D.biUnion id).card ≤ ∑ A ∈ D, (id A).card := Finset.card_biUnion_le
              _ = ∑ A ∈ D, (k + 1) := Finset.sum_congr rfl (fun A hA => hF A (hDF hA))
              _ = j * (k + 1) := by rw [Finset.sum_const, hDc, smul_eq_mul]
          have hmeet : (F.filter fun A => ¬ Disjoint A (D.biUnion id)).card ≤ j * (k + 1) * M := by
            have hsub : (F.filter fun A => ¬ Disjoint A (D.biUnion id)) ⊆ (D.biUnion id).biUnion (fun x => F.filter fun A => x ∈ A) := by
              intro A hA
              obtain ⟨hAF, hAd⟩ := Finset.mem_filter.mp hA
              rw [Finset.not_disjoint_iff] at hAd
              obtain ⟨x, hxA, hxX⟩ := hAd
              exact Finset.mem_biUnion.mpr ⟨x, hxX, Finset.mem_filter.mpr ⟨hAF, hxA⟩⟩
            calc (F.filter fun A => ¬ Disjoint A (D.biUnion id)).card ≤ ((D.biUnion id).biUnion (fun x => F.filter fun A => x ∈ A)).card := Finset.card_le_card hsub
              _ ≤ ∑ x ∈ D.biUnion id, (F.filter fun A => x ∈ A).card := Finset.card_biUnion_le
              _ ≤ ∑ x ∈ D.biUnion id, M := Finset.sum_le_sum (fun x _ => hheavy x)
              _ = (D.biUnion id).card * M := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ j * (k + 1) * M := Nat.mul_le_mul_right M hXc
          have hex : ∃ A ∈ F, Disjoint A (D.biUnion id) := by
            by_contra hno
            push Not at hno
            have hall : F.filter (fun A => ¬ Disjoint A (D.biUnion id)) = F := Finset.filter_true_of_mem hno
            rw [hall] at hmeet
            have hjr : j ≤ r := by omega
            have h1 : j * (k + 1) * M ≤ r * (k + 1) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_right (k + 1) hjr)
            exact absurd (le_trans hmeet h1) (not_le.mpr hcard)
          obtain ⟨A, hAF, hAd⟩ := hex
          have hAne : A.Nonempty := by
            rw [← Finset.card_pos, hF A hAF]
            omega
          have hAD : A ∉ D := by
            intro hAD
            obtain ⟨x, hx⟩ := hAne
            exact Finset.disjoint_left.mp hAd hx (Finset.mem_biUnion.mpr ⟨A, hAD, hx⟩)
          have hsep : ∀ C ∈ D, Disjoint A C := by
            intro C hC
            exact Finset.disjoint_left.mpr (fun a haA haC => Finset.disjoint_left.mp hAd haA (Finset.mem_biUnion.mpr ⟨C, hC, haC⟩))
          refine ⟨insert A D, Finset.insert_subset hAF hDF, by rw [Finset.card_insert_of_notMem hAD, hDc], ?_⟩
          intro B hB C hC hBC
          rcases Finset.mem_insert.mp hB with hBA | hB'
          · rcases Finset.mem_insert.mp hC with hCA | hC'
            · exact absurd (hBA.trans hCA.symm) hBC
            · rw [hBA]
              exact hsep C hC'
          · rcases Finset.mem_insert.mp hC with hCA | hC'
            · rw [hCA]
              exact (hsep B hB').symm
            · exact hDd B hB' C hC' hBC
      obtain ⟨D, hDF, hDc, hDd⟩ := hgreedy r le_rfl
      refine ⟨D, hDF, hDc, ∅, fun A hA B hB hne => ?_⟩
      exact Finset.disjoint_iff_inter_eq_empty.mp (hDd A hA B hB hne)
