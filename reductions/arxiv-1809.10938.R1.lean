import OMAStatements.S_arxiv_1809_10938

-- Credit: @dynamicwebpaige

/-!
# Reduction of Gowers-Janzer Conjecture 1.4 on subspace-closed tensor sets over `𝔽₂`

Reduction of `OMA.S_arxiv_1809_10938.main` (Gowers and Janzer, arXiv:1809.10938).

Unconditional results established here:
* `isSimple_univ`: the full ambient tensor space `Set.univ` is `0`-simple.
* `not_closedAt_of_one_lt`: no set is `ClosedAt A η` when `1 < η` and all dimensions are positive,
  discharging the regime `1 < η` unconditionally.
* `case_d_eq_one`: complete resolution of the one-dimensional case `d = 1` for all `0 < η`,
  with `k = 0`, `ρ = η / 2`, and `C = Set.univ`.

The remaining regime `0 < η ≤ 1`, `2 ≤ d` is split sharply at the rank-one threshold
`1 - 1 / 2 ^ (d - 1)`:
* `H1`: the high-closure regime `1 - 1 / 2 ^ (d - 1) < η ≤ 1` for all `2 ≤ d`.
* `H2`: the sub-threshold regime `0 < η ≤ 1 - 1 / 2 ^ (d - 1)` for all `2 ≤ d`.
-/

namespace OMA.R_arxiv_1809_10938_R1

open OMA.S_arxiv_1809_10938
open scoped BigOperators

/-- High-closure regime `1 - 1 / 2 ^ (d - 1) < η ≤ 1` for `2 ≤ d`. -/
def H1 : Prop :=
  ∀ (η : ℝ), 0 < η → η ≤ 1 → ∀ (d : ℕ), 2 ≤ d →
    1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1) < η →
      ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ (n : Fin d → ℕ), (∀ i, 0 < n i) →
          ∀ A : Set (OMA.S_arxiv_1809_10938.Tensor n),
            OMA.S_arxiv_1809_10938.ClosedAt A η →
              ∃ C : Set (OMA.S_arxiv_1809_10938.Tensor n),
                OMA.S_arxiv_1809_10938.IsSimple C k ∧
                  ρ * (C.ncard : ℝ) ≤ ((A ∩ C).ncard : ℝ)

/-- Sub-threshold regime `0 < η ≤ 1 - 1 / 2 ^ (d - 1)` for `2 ≤ d`. -/
def H2 : Prop :=
  ∀ (η : ℝ), 0 < η → ∀ (d : ℕ), 2 ≤ d →
    η ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1) →
      ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
        ∀ (n : Fin d → ℕ), (∀ i, 0 < n i) →
          ∀ A : Set (OMA.S_arxiv_1809_10938.Tensor n),
            OMA.S_arxiv_1809_10938.ClosedAt A η →
              ∃ C : Set (OMA.S_arxiv_1809_10938.Tensor n),
                OMA.S_arxiv_1809_10938.IsSimple C k ∧
                  ρ * (C.ncard : ℝ) ≤ ((A ∩ C).ncard : ℝ)

/-- The entire ambient tensor space is `0`-simple. -/
lemma isSimple_univ {d : ℕ} {n : Fin d → ℕ} :
    IsSimple (Set.univ : Set (Tensor n)) 0 := by
  refine ⟨0, fun _ => ⊤, ?_, ?_⟩
  · intro I _
    have : Subsingleton (PartialTensor n I ⧸ (⊤ : Submodule (ZMod 2) (PartialTensor n I))) := by
      refine ⟨fun x y => ?_⟩
      induction x using Quotient.inductionOn' with | _ x =>
      induction y using Quotient.inductionOn' with | _ y =>
      exact (Submodule.Quotient.eq (⊤ : Submodule (ZMod 2) (PartialTensor n I))).mpr trivial
    simp [Module.finrank_zero_of_subsingleton]
  · ext a
    simp

/-- No set can be `ClosedAt A η` when `1 < η` and every factor dimension is positive. -/
lemma not_closedAt_of_one_lt {d : ℕ} {n : Fin d → ℕ} {A : Set (Tensor n)} {η : ℝ}
    (hη : 1 < η) (hn : ∀ i, 0 < n i) (hA : ClosedAt A η) : False := by
  rcases hA with ⟨hAne, hineq⟩
  set U : Set (Factors n) := {u | ∀ i, u i ≠ 0}
  set S : Set (Tensor n × Factors n) :=
    {p | p.1 ∈ A ∧ p.2 ∈ U ∧ p.1 + pureTensor p.2 ∈ A}
  have hsub : S ⊆ A ×ˢ U := by
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hcard_le : S.ncard ≤ A.ncard * U.ncard := by
    calc
      S.ncard ≤ (A ×ˢ U).ncard := Set.ncard_le_ncard hsub (Set.toFinite (A ×ˢ U))
      _ = A.ncard * U.ncard := Set.ncard_prod
  have hApos : (0 : ℝ) < (A.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite A)).mpr hAne
  have hUne : U.Nonempty := by
    refine ⟨fun _ _ => 1, fun i h0 => ?_⟩
    have hval := congr_fun h0 ⟨0, hn i⟩
    exact one_ne_zero hval
  have hUpos : (0 : ℝ) < (U.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite U)).mpr hUne
  have hcard_leR : (S.ncard : ℝ) ≤ (A.ncard : ℝ) * (U.ncard : ℝ) := by
    exact_mod_cast hcard_le
  have hAUpos : (0 : ℝ) < (A.ncard : ℝ) * (U.ncard : ℝ) := mul_pos hApos hUpos
  nlinarith

/-- Unconditional resolution of the `d = 1` case for every `0 < η`. -/
lemma case_d_eq_one {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (ρ : ℝ), 0 < ρ ∧
      ∀ (n : Fin 1 → ℕ), (∀ i, 0 < n i) →
        ∀ A : Set (Tensor n), ClosedAt A η →
          ∃ C : Set (Tensor n), IsSimple C k ∧
            ρ * (C.ncard : ℝ) ≤ ((A ∩ C).ncard : ℝ) := by
  classical
  refine ⟨0, η / 2, half_pos hη, fun n hn A hA => ?_⟩
  refine ⟨Set.univ, isSimple_univ, ?_⟩
  rw [Set.inter_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  rcases hA with ⟨hAne, hineq⟩
  set U : Set (Factors n) := {u | ∀ i, u i ≠ 0}
  set S : Set (Tensor n × Factors n) :=
    {p | p.1 ∈ A ∧ p.2 ∈ U ∧ p.1 + pureTensor p.2 ∈ A}
  have hpure_inj : Function.Injective (pureTensor (n := n)) := by
    intro u₁ u₂ hEq
    funext i k
    fin_cases i
    have hval := congr_fun hEq (fun r => (Fin.eq_zero r).symm ▸ k)
    simpa [pureTensor, Fin.prod_univ_one] using hval
  have hpure_zero : pureTensor (n := n) 0 = 0 := by
    funext j
    simp [pureTensor]
  have hpure_ne_zero : ∀ u ∈ U, pureTensor u ≠ 0 := by
    intro u hu h0
    have hu0 : u = 0 := hpure_inj (h0.trans hpure_zero.symm)
    exact hu 0 (by simp [hu0])
  have hcard_fac : Fintype.card (Factors n) = Fintype.card (Tensor n) := by
    let e : Factors n ≃ Tensor n :=
      { toFun := pureTensor
        invFun := fun a i k => a (fun r => (Subsingleton.elim i r) ▸ k)
        left_inv := fun u => by
          funext i k
          fin_cases i
          simp [pureTensor]
        right_inv := fun a => by
          funext j
          simp only [pureTensor, Fin.prod_univ_one]
          congr 1
          funext r
          fin_cases r
          rfl }
    exact Fintype.card_congr e
  have hUeq : U = Set.univ \ {0} := by
    ext u
    simp only [U, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    constructor
    · intro hu h0
      exact hu 0 (by simp [h0])
    · intro hne i hi
      apply hne
      funext r
      fin_cases r
      fin_cases i
      exact hi
  have hUcard : U.ncard = Fintype.card (Tensor n) - 1 := by
    rw [hUeq, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (0 : Factors n)),
      Set.ncard_univ, Nat.card_eq_fintype_card, hcard_fac]
  have hScard : S.ncard ≤ A.ncard * (A.ncard - 1) := by
    have hAfin := Set.toFinite A
    have hSfin := Set.toFinite S
    rw [Set.ncard_eq_toFinset_card S hSfin, Set.ncard_eq_toFinset_card A hAfin]
    have hcard_off :
        hSfin.toFinset.card ≤ hAfin.toFinset.offDiag.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.1 + pureTensor p.2)) ?_ ?_
      · intro p hp
        have hpS : p ∈ S := hSfin.mem_toFinset.mp hp
        refine Finset.mem_offDiag.mpr ⟨hAfin.mem_toFinset.mpr hpS.1,
          hAfin.mem_toFinset.mpr hpS.2.2, ?_⟩
        intro heq
        have hzero : pureTensor p.2 = 0 := by
          have := congr_arg (fun x => x - p.1) heq
          simpa using this.symm
        exact hpure_ne_zero p.2 hpS.2.1 hzero
      · intro p₁ hp₁ p₂ hp₂ hEq
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
        have h2 : p₁.1 + pureTensor p₁.2 = p₂.1 + pureTensor p₂.2 := (Prod.mk.inj hEq).2
        rw [h1] at h2
        have h3 : pureTensor p₁.2 = pureTensor p₂.2 := add_left_cancel h2
        exact Prod.ext h1 (hpure_inj h3)
    have hoff_eq : hAfin.toFinset.offDiag.card = hAfin.toFinset.card * (hAfin.toFinset.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    exact hcard_off.trans_eq hoff_eq
  have hT_ge_two : 2 ≤ Fintype.card (Tensor n) := by
    have hcard_idx : Fintype.card (∀ i : Fin 1, Fin (n i)) = n 0 := by
      simp [Fintype.card_pi]
    have hcard_T : Fintype.card (Tensor n) = 2 ^ n 0 := by
      rw [Fintype.card_fun, ZMod.card, hcard_idx]
    rw [hcard_T]
    have h1 : 1 ≤ n 0 := hn 0
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n 0 := Nat.pow_le_pow_right (by norm_num) h1
  have hAposN : 1 ≤ A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr hAne
  have hAposR : (0 : ℝ) < (A.ncard : ℝ) := by exact_mod_cast hAposN
  have hUcardR : (U.ncard : ℝ) = (Fintype.card (Tensor n) : ℝ) - 1 := by
    rw [hUcard, Nat.cast_sub (by omega), Nat.cast_one]
  have hScardR : (S.ncard : ℝ) ≤ (A.ncard : ℝ) * ((A.ncard : ℝ) - 1) := by
    have hcast : ((A.ncard * (A.ncard - 1) : ℕ) : ℝ) = (A.ncard : ℝ) * ((A.ncard : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hAposN, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hScard
  have hineq1 :
      η * (A.ncard : ℝ) * ((Fintype.card (Tensor n) : ℝ) - 1) ≤
        (A.ncard : ℝ) * ((A.ncard : ℝ) - 1) := by
    rw [← hUcardR]
    exact hineq.trans hScardR
  have hineq2 : η * ((Fintype.card (Tensor n) : ℝ) - 1) ≤ (A.ncard : ℝ) - 1 := by
    nlinarith
  have hT_ge_twoR : (2 : ℝ) ≤ (Fintype.card (Tensor n) : ℝ) := by exact_mod_cast hT_ge_two
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_10938.main := by
  intro h1 h2 η hη0 d hd0
  by_cases hη1 : 1 < η
  · refine ⟨0, 1, zero_lt_one, fun n hn A hA => ?_⟩
    exact False.elim (not_closedAt_of_one_lt hη1 hn hA)
  have hηle : η ≤ 1 := not_lt.mp hη1
  by_cases hd1 : d = 1
  · subst hd1
    exact case_d_eq_one hη0
  have hd2 : 2 ≤ d := by omega
  by_cases hthr : 1 - (1 : ℝ) / (2 : ℝ) ^ (d - 1) < η
  · exact h1 η hη0 hηle d hd2 hthr
  · exact h2 η hη0 d hd2 (not_lt.mp hthr)

end OMA.R_arxiv_1809_10938_R1
