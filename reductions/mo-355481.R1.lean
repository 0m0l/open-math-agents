import OMAStatements.S_mo_355481

/-! Credit: @bigdegenenergy.

Cycles are compared by their arc sets, so cyclic reindexings of the same
cycle are not considered distinct. The disjoint case has the stronger
bound `k`; the remaining case requires two distinct cycles sharing an arc.
-/

namespace OMA.R_mo_355481_R1

open OMA.S_mo_355481 (ArcSet HasCycleOfLength)

/-- The linear bound when distinct directed cycles are arc-disjoint. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : ArcSet n) (k : ℝ), 1 ≤ k →
    (∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) ≤ k * (l : ℝ)) →
    (Set.Pairwise {D : ArcSet n | D ⊆ A ∧
      ∃ (t : ℕ) (v : Fin (t + 1) ↪ Fin n),
        D = Finset.univ.image (fun i => (v i, v (i + 1)))} Disjoint) →
    ∃ X : ArcSet n, X ⊆ A ∧
      (∀ l : ℕ, ¬ HasCycleOfLength (A \ X) l) ∧ (X.card : ℝ) ≤ k

/-- The logarithmic bound when some two distinct directed cycles share an arc. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (A : ArcSet n) (k : ℝ), 1 ≤ k →
      (∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) ≤ k * (l : ℝ)) →
      (¬ Set.Pairwise {D : ArcSet n | D ⊆ A ∧
        ∃ (t : ℕ) (v : Fin (t + 1) ↪ Fin n),
          D = Finset.univ.image (fun i => (v i, v (i + 1)))} Disjoint) →
      ∃ X : ArcSet n, X ⊆ A ∧
        (∀ l : ℕ, ¬ HasCycleOfLength (A \ X) l) ∧
        (X.card : ℝ) ≤ C * k * (1 + Real.log k)

/-- With disjoint cycles, charge each deleted arc to all the arcs of its cycle. -/
theorem disjoint_cycle_cost {n : ℕ} (B : ArcSet n) (w : ℝ) :
    (Set.Pairwise {D : ArcSet n | D ⊆ B ∧
      ∃ (t : ℕ) (v : Fin (t + 1) ↪ Fin n),
        D = Finset.univ.image (fun i => (v i, v (i + 1)))} Disjoint) →
    (∀ l : ℕ, HasCycleOfLength B l → w ≤ (l : ℝ)) →
    ∃ X : ArcSet n, X ⊆ B ∧ (∀ l : ℕ, ¬ HasCycleOfLength (B \ X) l) ∧
      (X.card : ℝ) * w ≤ (B.card : ℝ) := by
  classical
  refine Finset.strongInductionOn B ?_
  clear B
  intro B ih hdis hlen
  by_cases hcyc : ∃ l, HasCycleOfLength B l
  · obtain ⟨_, t, _, v, hv⟩ := hcyc
    let D : ArcSet n := Finset.univ.image (fun i => (v i, v (i + 1)))
    have hD : D ⊆ B := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hv i
    let z : Fin n × Fin n := (v 0, v (0 + 1))
    have hz : z ∈ D := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hsmall : B \ D ⊂ B := Finset.sdiff_ssubset hD ⟨z, hz⟩
    have hdis' : Set.Pairwise {E : ArcSet n | E ⊆ B \ D ∧
        ∃ (s : ℕ) (u : Fin (s + 1) ↪ Fin n),
          E = Finset.univ.image (fun i => (u i, u (i + 1)))} Disjoint := by
      refine Set.Pairwise.mono ?_ hdis
      rintro E ⟨hE, hrepr⟩
      exact ⟨hE.trans Finset.sdiff_subset, hrepr⟩
    have hlen' (l : ℕ) (hl : HasCycleOfLength (B \ D) l) : w ≤ (l : ℝ) := by
      obtain ⟨s, hs, u, hu⟩ := hl
      exact hlen l ⟨s, hs, u, fun i => (Finset.mem_sdiff.mp (hu i)).1⟩
    obtain ⟨Y, hY, hac, hcost⟩ := ih (B \ D) hsmall hdis' hlen'
    have hzY : z ∉ Y := fun hzY => (Finset.mem_sdiff.mp (hY hzY)).2 hz
    refine ⟨insert z Y, Finset.insert_subset_iff.mpr ⟨hD hz, hY.trans Finset.sdiff_subset⟩,
      ?_, ?_⟩
    · intro l hl
      obtain ⟨s, hs, u, hu⟩ := hl
      let E : ArcSet n := Finset.univ.image (fun i => (u i, u (i + 1)))
      have hE : E ⊆ B \ insert z Y := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hu i
      by_cases heq : E = D
      · have hzE : z ∈ E := by rw [heq]; exact hz
        exact (Finset.mem_sdiff.mp (hE hzE)).2 (Finset.mem_insert_self _ _)
      · have hED : Disjoint E D :=
          hdis ⟨hE.trans Finset.sdiff_subset, s, u, rfl⟩ ⟨hD, t, v, rfl⟩ heq
        apply hac l
        refine ⟨s, hs, u, fun i => ?_⟩
        have hiE : (u i, u (i + 1)) ∈ E :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have hi := Finset.mem_sdiff.mp (hu i)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hi.1, fun hiD => Finset.disjoint_left.mp hED hiE hiD⟩,
            fun hiY => hi.2 (Finset.mem_insert_of_mem hiY)⟩
    · have hcard : D.card = t + 1 := by
        dsimp [D]
        rw [Finset.card_image_of_injective Finset.univ
          (fun _ _ hij => v.injective (congrArg Prod.fst hij))]
        exact Fintype.card_fin _
      have hwD : w ≤ (D.card : ℝ) := by
        rw [hcard]
        exact hlen _ ⟨t, rfl, v, hv⟩
      have hcards : ((B \ D).card : ℝ) + (D.card : ℝ) = (B.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hD
      rw [Finset.card_insert_of_notMem hzY, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (add_le_add hcost hwD).trans_eq hcards
  · refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    simpa only [Finset.sdiff_empty] using (fun l hl => hcyc ⟨l, hl⟩ :
      ∀ l, ¬ HasCycleOfLength B l)

theorem pairwise_case : H1 := by
  intro n A k hk hg hdis
  have hk₀ : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hw (l : ℕ) (hl : HasCycleOfLength A l) : (A.card : ℝ) / k ≤ (l : ℝ) :=
    (div_le_iff₀ hk₀).2 (by simpa only [mul_comm] using hg l hl)
  obtain ⟨X, hX, hac, hcost⟩ := disjoint_cycle_cost A ((A.card : ℝ) / k) hdis hw
  refine ⟨X, hX, hac, ?_⟩
  by_cases hzero : A.card = 0
  · have hc := Finset.card_le_card hX
    have hcx : X.card = 0 := by omega
    simpa only [hcx, Nat.cast_zero] using hk₀.le
  · have hm₀ : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hzero
    apply (mul_le_mul_iff_left₀ (div_pos hm₀ hk₀)).mp
    calc
      (X.card : ℝ) * ((A.card : ℝ) / k) ≤ (A.card : ℝ) := hcost
      _ = k * ((A.card : ℝ) / k) := by rw [mul_comm, div_mul_cancel₀ _ hk₀.ne']

theorem main : H1 → H2 → type_of% @OMA.S_mo_355481.main := by
  classical
  intro h1 h2
  obtain ⟨C, hC, h2⟩ := h2
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro n A k hk hg
  have hk₀ : 0 ≤ k := le_trans zero_le_one hk
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk
  have hfactor : 0 ≤ 1 + Real.log k := add_nonneg zero_le_one hlog
  by_cases hd : Set.Pairwise {D : ArcSet n | D ⊆ A ∧
      ∃ (t : ℕ) (v : Fin (t + 1) ↪ Fin n),
        D = Finset.univ.image (fun i => (v i, v (i + 1)))} Disjoint
  · obtain ⟨X, hX, hac, hbound⟩ := h1 n A k hk hg hd
    refine ⟨X, hX, hac, hbound.trans ?_⟩
    calc
      k = (1 : ℝ) * k * 1 := by simp
      _ ≤ max 1 C * k * (1 + Real.log k) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hk₀)
          (le_add_of_nonneg_right hlog) zero_le_one
          (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hk₀)
  · obtain ⟨X, hX, hac, hbound⟩ := h2 n A k hk hg hd
    exact ⟨X, hX, hac, hbound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hk₀) hfactor)⟩

end OMA.R_mo_355481_R1
