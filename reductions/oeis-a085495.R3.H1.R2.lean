import OMAReductions.R_oeis_a085495_R3

/-!
# Reduction R2 for OEIS A085495.R3.H1: unconditional odd-dimension elimination via `-I_n`

Unconditionally proves that for every odd dimension `n` (`n = 1, 3, 5, 7, 9, 11`),
no finite subgroup `G ≤ GL (Fin n) ℚ` with `det x = 1` on all elements can be maximal
among finite subgroups of `GL (Fin n) ℚ`: the central involution `z = -I_n` has
`det z = (-1)^n = -1 ≠ 1`, so `z ∉ G`, and `K = G ∪ z G` is a finite subgroup strictly
containing `G`.

Splits the remaining even dimensions `n ∈ {2, 4, 6, 8, 10}` into two clean hypotheses:
- `H1`: No finite `ℚ`-irreducible maximal subgroup `G ≤ GL (Fin n) ℚ` with `det = 1`
  exists for `n ∈ {2, 4, 6}`.
- `H2`: Every such subgroup for `n ∈ {8, 10}` satisfies `Nat.card G ≤ 28800`.
-/

namespace OMA.R_oeis_a085495_R3_H1_R2

open Matrix

private lemma not_maximal_finite_of_odd_of_det_eq_one
    {n : ℕ} (hn : Odd n)
    (G : Subgroup (GL (Fin n) ℚ))
    (hfin : Finite G)
    (hdet : ∀ x : G, GeneralLinearGroup.det x.val = 1)
    (hmax : ∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) :
    False := by
  let negOne : GL (Fin n) ℚ := GeneralLinearGroup.scalar (Fin n) (-1 : ℚˣ)
  have hcomm : ∀ g : GL (Fin n) ℚ, negOne * g = g * negOne :=
    fun g => GeneralLinearGroup.scalar_commute (-1 : ℚˣ) g
  have hsq : negOne * negOne = 1 := by
    change GeneralLinearGroup.scalar (Fin n) (-1 : ℚˣ) *
      GeneralLinearGroup.scalar (Fin n) (-1 : ℚˣ) = 1
    rw [← map_mul]
    simp
  have hnotmem : negOne ∉ G := by
    intro hmem
    have h1 : GeneralLinearGroup.det negOne = 1 := hdet ⟨negOne, hmem⟩
    have h2 : GeneralLinearGroup.det negOne = -1 := by
      rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, hn.neg_one_pow]
    have hval : (-1 : ℚ) = 1 := by
      simpa using congrArg Units.val (h2.symm.trans h1)
    norm_num at hval
  let K : Subgroup (GL (Fin n) ℚ) :=
    { carrier := {x | x ∈ G ∨ negOne * x ∈ G}
      one_mem' := Or.inl G.one_mem
      mul_mem' := by
        intro a b ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl (G.mul_mem ha hb)
        · refine Or.inr ?_
          have : negOne * (a * b) = a * (negOne * b) := by
            rw [← mul_assoc, hcomm a, mul_assoc]
          rw [this]
          exact G.mul_mem ha hb
        · refine Or.inr ?_
          rw [← mul_assoc]
          exact G.mul_mem ha hb
        · refine Or.inl ?_
          have : a * b = (negOne * a) * (negOne * b) := by
            calc a * b = (negOne * negOne) * (a * b) := by rw [hsq, one_mul]
              _ = negOne * (negOne * a) * b := by simp [mul_assoc]
              _ = negOne * (a * negOne) * b := by rw [hcomm a]
              _ = (negOne * a) * (negOne * b) := by simp [mul_assoc]
          rw [this]
          exact G.mul_mem ha hb
      inv_mem' := by
        intro a ha
        rcases ha with ha | ha
        · exact Or.inl (G.inv_mem ha)
        · refine Or.inr ?_
          have hinv : negOne * a⁻¹ = (negOne * a)⁻¹ := by
            rw [_root_.mul_inv_rev]
            have hni : negOne⁻¹ = negOne := inv_eq_of_mul_eq_one_right hsq
            rw [hni, hcomm a⁻¹]
          rw [hinv]
          exact G.inv_mem ha }
  have hGK : G ≤ K := fun _ hx => Or.inl hx
  have hnegK : negOne ∈ K := Or.inr (by
    rw [hsq]
    exact G.one_mem)
  have hlt : G < K := lt_of_le_of_ne hGK fun heq => hnotmem (heq ▸ hnegK)
  have hKfin : Finite K := by
    let f : G ⊕ G → K := fun
      | Sum.inl g => ⟨g.1, Or.inl g.2⟩
      | Sum.inr g => ⟨negOne * g.1, Or.inr (by
          rw [← mul_assoc, hsq, one_mul]
          exact g.2)⟩
    have hf : Function.Surjective f := by
      rintro ⟨x, hx | hx⟩
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · refine ⟨Sum.inr ⟨negOne * x, hx⟩, ?_⟩
        apply Subtype.ext
        change negOne * (negOne * x) = x
        rw [← mul_assoc, hsq, one_mul]
    exact Finite.of_surjective f hf
  exact hmax K hKfin hlt

/-- `H1`: No finite `ℚ`-irreducible maximal subgroup `G ≤ GL (Fin n) ℚ` with `det = 1`
exists in even dimensions `n ∈ {2, 4, 6}`. -/
def H1 : Prop :=
  ∀ n : ℕ, (n = 2 ∨ n = 4 ∨ n = 6) →
    ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →
    (∀ x : G, GeneralLinearGroup.det x.val = 1) →
    (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →
    (∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
    False

/-- `H2`: Every finite `ℚ`-irreducible maximal subgroup `G ≤ GL (Fin n) ℚ` with `det = 1`
in dimensions `n ∈ {8, 10}` has cardinality at most `28800`. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 8 ∨ n = 10) →
    ∀ G : Subgroup (GL (Fin n) ℚ), Finite G →
    (∀ x : G, GeneralLinearGroup.det x.val = 1) →
    (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) →
    (∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
    Nat.card G ≤ 28800

theorem main : H1 → H2 → OMA.R_oeis_a085495_R3.H1 := by
  intro h1 h2 n hn0 hn11 G hfin hdet hmax hirr
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨k, hk⟩ := heven
    have hcases : (n = 2 ∨ n = 4 ∨ n = 6) ∨ (n = 8 ∨ n = 10) := by omega
    rcases hcases with hsmall | hbig
    · exact False.elim (h1 n hsmall G hfin hdet hmax hirr)
    · exact ⟨hbig, h2 n hbig G hfin hdet hmax hirr⟩
  · exact False.elim (not_maximal_finite_of_odd_of_det_eq_one hodd G hfin hdet hmax)

end OMA.R_oeis_a085495_R3_H1_R2
