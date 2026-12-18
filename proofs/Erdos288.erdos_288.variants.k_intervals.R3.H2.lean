import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R3

/-!
Erdos288.erdos_288.variants.k_intervals.R3.H2: for a fixed number `k` of singleton intervals,
only finitely many choices give an integral sum of reciprocals.

Own proof (proverW62). Classical argument: for a fixed length and a fixed rational value `q`, some
term satisfies `1/a ≥ q/len`, so `a ≤ len/q`; removing that term leaves a shorter tuple with value
`q - 1/a`, and induction on the length gives finiteness. An integral sum of `k` reciprocals is at
most `k`, so only finitely many values occur.
-/

open scoped BigOperators

namespace OMA.Erdos288KIntervalsR3H2

/-- For each length `k` and each rational `q`, finitely many `k`-tuples of positive integers have
reciprocal sum `q`. -/
theorem fin_recip (k : ℕ) :
    ∀ q : ℚ, {a : Fin k → ℕ+ | ∑ j, ((a j : ℕ) : ℚ)⁻¹ = q}.Finite := by
  induction k with
  | zero => intro q; exact Set.toFinite _
  | succ k ih =>
    intro q
    let B : ℕ := ⌈((k : ℚ) + 1) / q⌉₊
    have hC : {c : ℕ+ | (c : ℕ) ≤ B}.Finite :=
      (Set.finite_le_nat B).preimage (PNat.coe_injective.injOn)
    have key : {a : Fin (k+1) → ℕ+ | ∑ j, ((a j : ℕ) : ℚ)⁻¹ = q} ⊆
        ⋃ j : Fin (k+1), ⋃ c ∈ {c : ℕ+ | (c : ℕ) ≤ B},
          (fun b : Fin k → ℕ+ => (Fin.insertNth j c b : Fin (k+1) → ℕ+)) ''
            {b : Fin k → ℕ+ | ∑ i, ((b i : ℕ) : ℚ)⁻¹ = q - ((c : ℕ) : ℚ)⁻¹} := by
      intro a ha
      change ∑ j, ((a j : ℕ) : ℚ)⁻¹ = q at ha
      have hpos : ∀ j, (0 : ℚ) < ((a j : ℕ) : ℚ) := fun j => by exact_mod_cast (a j).pos
      have hq : 0 < q := by
        rw [← ha]
        exact Finset.sum_pos (fun j _ => inv_pos.mpr (hpos j)) Finset.univ_nonempty
      have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
      obtain ⟨j, hj⟩ : ∃ j, ((a j : ℕ) : ℚ) ≤ ((k : ℚ) + 1) / q := by
        by_contra! h
        have hlt : ∀ j ∈ (Finset.univ : Finset (Fin (k+1))),
            ((a j : ℕ) : ℚ)⁻¹ < q / ((k : ℚ) + 1) := by
          intro j _
          have h1 := h j
          rw [inv_lt_comm₀ (hpos j) (div_pos hq hk1), inv_div]
          exact h1
        have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt
        rw [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
        push_cast at hs
        rw [mul_div_cancel₀ q hk1.ne'] at hs
        exact lt_irrefl q hs
      have hjB : ((a j : ℕ)) ≤ B := by
        have : ((a j : ℕ) : ℚ) ≤ (B : ℚ) := hj.trans (Nat.le_ceil _)
        exact_mod_cast this
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨a j, hjB, fun i => a (j.succAbove i), ?_, ?_⟩⟩
      · show ∑ i, ((a (j.succAbove i) : ℕ) : ℚ)⁻¹ = q - ((a j : ℕ) : ℚ)⁻¹
        rw [Fin.sum_univ_succAbove (fun i => ((a i : ℕ) : ℚ)⁻¹) j] at ha
        linarith
      · exact Fin.insertNth_self_removeNth j a
    exact Set.Finite.subset
      (Set.finite_iUnion fun j => Set.Finite.biUnion hC fun c _ => (ih _).image _) key

/-- Integral reciprocal sums of a fixed number of positive integers occur for finitely many
tuples. -/
theorem fin_int (k : ℕ) :
    {a : Fin k → ℕ+ | ∃ n : ℕ, ∑ j, ((a j : ℕ) : ℚ)⁻¹ = n}.Finite := by
  refine (Set.Finite.biUnion (Set.finite_le_nat k) fun n _ => fin_recip k (n : ℚ)).subset ?_
  intro a ⟨n, hn⟩
  refine Set.mem_iUnion₂.mpr ⟨n, ?_, hn⟩
  have hle : ∑ j, ((a j : ℕ) : ℚ)⁻¹ ≤ ∑ _j : Fin k, (1 : ℚ) := by
    apply Finset.sum_le_sum
    intro j _
    have h1 : (1 : ℚ) ≤ ((a j : ℕ) : ℚ) := by exact_mod_cast Nat.succ_le_of_lt (a j).pos
    exact inv_le_one_of_one_le₀ h1
  rw [hn] at hle
  simp at hle
  exact_mod_cast hle

end OMA.Erdos288KIntervalsR3H2

open OMA.Erdos288KIntervalsR3H2 in
theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_k_intervals_R3.H2 := by
  intro k _
  refine ((fin_int k).image (fun a j => (a j, a j))).subset ?_
  rintro I ⟨hdiag, -, n, hn⟩
  refine ⟨fun j => (I j).1, ⟨n, ?_⟩, ?_⟩
  · rw [← hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hdiag j]
    simp
  · funext j
    exact Prod.ext rfl (hdiag j)
