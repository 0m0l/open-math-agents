import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R1

/-! Bounding endpoints by successive applications of a uniform unit-fraction gap. -/

namespace OMA.R_Erdos288_erdos_288_variants_k_intervals_R1_H2_R1

open OMA.R_Erdos288_erdos_288_variants_k_intervals_R1

/-- Relative prime gaps for the comparable scales. -/
def H1 : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ B : ℕ+, N ≤ B →
    ∃ p : ℕ+, (p : ℕ).Prime ∧ p ≤ B ∧ (B : ℚ) < (1 + ε) * p

/-- A block of fixed positive harmonic mass far below the maximum forces
a local denominator obstruction. Only multiples of the witness prime
are tested, and no integrality assumption is made. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ ε : ℚ, 0 < ε → ∃ C T : ℕ, ∀ I : Fin k → ℕ+ × ℕ+,
    (∀ i, (I i).1 ≤ (I i).2) →
    ∀ i j, T < ((I i).2 : ℕ) → C * ((I i).2 : ℕ) < ((I j).2 : ℕ) →
    ε ≤ (∑ d ∈ Finset.Icc (I i).1 (I i).2, (d⁻¹ : ℚ)) →
    ∃ p : ℕ, p.Prime ∧ p ∣
      (∑ l, ∑ d ∈ (Finset.Icc (I l).1 (I l).2).filter
        (fun d : ℕ+ => p ∣ (d : ℕ)), (d⁻¹ : ℚ)).den

lemma light (pr : H1) (remote : H2) (k : ℕ) (ε : ℚ) (he : 0 < ε) :
    ∃ U : ℕ, ∀ I : Fin k → ℕ+ × ℕ+, (∀ i, (I i).1 ≤ (I i).2) →
    (∃ n : ℕ+, (∑ i, ∑ d ∈ Set.Icc (I i).1 (I i).2, (d⁻¹ : ℚ)) = n) →
    ∀ i, U < ((I i).2 : ℕ) →
      (∑ d ∈ Finset.Icc (I i).1 (I i).2, (d⁻¹ : ℚ)) < ε := by
  obtain ⟨C,T,h⟩ := remote k ε he
  obtain ⟨V,g⟩ := light_comparable_block pr k C ε he
  refine ⟨max T V, ?_⟩
  rintro I ord ⟨n,hn⟩ i hi
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun l => (I l).2)
    ⟨i, Finset.mem_univ _⟩
  have top (l : Fin k) : (I l).2 ≤ (I j).2 := hj l (Finset.mem_univ _)
  rcases le_or_gt ((I j).2 : ℕ) (C * ((I i).2 : ℕ)) with hc | hc
  · exact g I (I j).2 (lt_of_lt_of_le ((max_lt_iff.mp hi).2) (top i)) top ⟨n,hn⟩ i hc
  by_contra! heavy
  obtain ⟨p,hp,hd⟩ := h I ord i j (max_lt_iff.mp hi).1 hc heavy
  let b (l : Fin k) := Finset.Icc (I l).1 (I l).2
  let r := ∑ l, ∑ d ∈ (b l).filter (fun d : ℕ+ => ¬ p ∣ (d : ℕ)), (d⁻¹ : ℚ)
  have free : ¬ p ∣ r.den := by
    apply prime_free_sum hp
    intro l _
    apply prime_free_sum hp
    intro d hd' dvd
    rw [Rat.den_inv_of_ne_zero (by exact_mod_cast d.ne_zero)] at dvd
    exact (Finset.mem_filter.mp hd').2 (by simpa using dvd)
  have eq : (∑ l, ∑ d ∈ (b l).filter (fun d : ℕ+ => p ∣ (d : ℕ)), (d⁻¹ : ℚ)) =
      ((n : ℕ) : ℚ) - r := by
    apply eq_sub_iff_add_eq.mpr
    unfold r
    rw [← Finset.sum_add_distrib]
    simp only [Finset.sum_filter_add_sum_filter_not]
    simpa only [Set.toFinset_Icc, b] using hn
  rw [eq, Rat.natCast_sub_den] at hd
  exact free hd

lemma bound (pr : H1) (remote : H2) (k m T : ℕ) :
    ∃ U : ℕ, ∀ I : Fin k → ℕ+ × ℕ+, (∀ i, (I i).1 ≤ (I i).2) →
    (∃ n : ℕ+, (∑ i, ∑ d ∈ Set.Icc (I i).1 (I i).2, (d⁻¹ : ℚ)) = n) →
    k ≤ (Finset.univ.filter (fun i => ((I i).2 : ℕ) ≤ T)).card + m →
    ∀ j, ((I j).2 : ℕ) ≤ U := by
  classical
  induction m generalizing T with
  | zero =>
    refine ⟨T, ?_⟩
    intro I _ _ hc j
    by_contra! hj
    have lt := Finset.card_lt_card (show
        (Finset.univ.filter (fun i => ((I i).2 : ℕ) ≤ T)) ⊂ Finset.univ from
      ⟨Finset.filter_subset _ _, fun e => hj.not_ge
        (Finset.mem_filter.mp (e (Finset.mem_univ j))).2⟩)
    simp at lt
    omega
  | succ m ih =>
    obtain ⟨δ, hδ, gap⟩ := bounded_unit_fraction_gap (k * T)
    let ε := δ / (k + 1 : ℚ)
    have he : 0 < ε := div_pos hδ (by positivity)
    have hed : ε * (k + 1 : ℚ) = δ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨V,smallBlock⟩ := light pr remote k ε he
    obtain ⟨U,recBound⟩ := ih (max T V)
    refine ⟨max T U, ?_⟩
    rintro I ordered ⟨n,hn⟩ hc j
    by_cases hj : ((I j).2 : ℕ) ≤ T
    · exact hj.trans (le_max_left ..)
    let larger := Finset.univ.filter (fun i => ((I i).2 : ℕ) ≤ max T V)
    let low := Finset.univ.filter (fun i => ((I i).2 : ℕ) ≤ T)
    have sub : low ⊆ larger := fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans (le_max_left ..)⟩
    by_cases more : low ⊂ larger
    · have inc := Finset.card_lt_card more
      change k ≤ low.card + _ at hc
      exact (recBound I ordered ⟨n,hn⟩ (by change k ≤ larger.card + m; omega) j).trans
        (le_max_right ..)
    have back : larger ⊆ low := Classical.byContradiction fun h => more ⟨sub,h⟩
    let high := Finset.univ.filter (fun i => ¬ ((I i).2 : ℕ) ≤ T)
    let block (i : Fin k) := Finset.Icc (I i).1 (I i).2
    let weight (i : Fin k) := ∑ d ∈ block i, (d⁻¹ : ℚ)
    have hsplit : (∑ i ∈ low, weight i) + (∑ i ∈ high, weight i) = n := by
      rw [show (∑ i ∈ low, weight i) + (∑ i ∈ high, weight i) = ∑ i, weight i from
        Finset.sum_filter_add_sum_filter_not ..]
      simpa only [Set.toFinset_Icc, weight, block] using hn
    have hcard (i) (hi : i ∈ low) : (block i).card ≤ T := by
      have endle : ((I i).2 : ℕ) ≤ T := (Finset.mem_filter.mp hi).2
      have hs : block i ⊆ Finset.Icc 1 (I i).2 := fun d hd =>
        Finset.mem_Icc.mpr ⟨one_le, (Finset.mem_Icc.mp hd).2⟩
      have hcard := Finset.card_le_card hs
      simpa using hcard.trans (by simpa using endle : (Finset.Icc 1 (I i).2).card ≤ T)
    let terms := low.sigma block
    have lc : Fintype.card terms ≤ k * T := by
      rw [Fintype.card_coe, Finset.card_sigma]
      have hc : low.card ≤ k := by simpa using Finset.card_le_card (Finset.subset_univ low)
      exact (low.sum_le_card_nsmul (fun i => (block i).card) T hcard).trans (Nat.mul_le_mul_right _ hc)
    have hl : (∑ x : terms, ((x.val.2 : ℕ) : ℚ)⁻¹) = ∑ i ∈ low, weight i := by
      rw [Finset.sum_coe_sort terms (fun x => ((x.2 : ℕ) : ℚ)⁻¹)]
      exact Finset.sum_sigma ..
    have hjhigh : j ∈ high := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hpos : 0 < ∑ i ∈ high, weight i := by
      apply Finset.sum_pos _ ⟨_, hjhigh⟩
      intro i _
      exact Finset.sum_pos (fun d _ => inv_pos.mpr (by exact_mod_cast d.property))
        ⟨_, Finset.mem_Icc.mpr ⟨le_rfl, ordered i⟩⟩
    have lb := gap terms lc (n : ℕ) (fun x => x.val.2)
    rw [hl] at lb
    have hd := lb (by linarith)
    have small (i) (hi : i ∈ high) : weight i ≤ ε :=
      (smallBlock I ordered ⟨n,hn⟩ i (lt_of_not_ge fun h =>
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (back
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (le_max_right ..)⟩))).2)).le
    exfalso
    have ub : (∑ i ∈ high, weight i) ≤ (k : ℚ) * ε := by
      have hc : high.card ≤ k := by simpa using Finset.card_le_card (Finset.subset_univ high)
      calc
        _ ≤ (high.card : ℚ) * ε := by simpa only [nsmul_eq_mul] using high.sum_le_card_nsmul weight ε small
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he.le
    nlinarith

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_k_intervals_R1.H2 := by
  intro pr remote k
  obtain ⟨U,h⟩ := bound pr remote k k 0
  refine ⟨U+1, 0, by omega, ?_⟩
  intro I ord hn i j _
  exact (h I ord hn (Nat.le_add_left ..) j).trans
    ((Nat.le_succ U).trans (Nat.le_mul_of_pos_right _ (I i).2.property))

end OMA.R_Erdos288_erdos_288_variants_k_intervals_R1_H2_R1
