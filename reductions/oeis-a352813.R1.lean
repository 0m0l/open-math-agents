import OMAStatements.S_oeis_a352813

/-!
Reduction of oeis-a352813 (a(n) = A038667(2n): an optimal split of {1, ..., 2n} can be chosen with
both parts of size n).

Two subsets of {1, ..., 2n} with the same product have the same `diff`, because the product of the
complement is (2n)! divided by the product of the subset.  So the question is only whether the
product of an optimal subset is also the product of a subset with exactly n elements.

* `H1` (interpolation; pure combinatorics, no optimisation): if two subsets of {1, ..., 2n} have the
  same product and their sizes lie on both sides of n, then some subset with that product has
  exactly n elements.
* `H2` (short optimal products): the product of every subset minimising `diff` is also the product
  of a subset with at most n elements.

`main`: apply `H2` to an optimal subset and to its complement (also optimal) to get subsets with
the optimal product whose sizes lie on both sides of n, then `H1`.

`target_imp_H2`: conversely the target implies `H2` (the unordered pair of optimal products is
unique), so `H2` is not stronger than the target; all that is added is the lemma `H1`.
-/

namespace OMA.R_oeis_a352813_R1

def H1 : Prop := ∀ (n : ℕ) (S T : Finset ℕ), S ⊆ Finset.Icc 1 (2 * n) → T ⊆ Finset.Icc 1 (2 * n) →
    ∏ x ∈ S, x = ∏ x ∈ T, x → S.card ≤ n → n ≤ T.card →
    ∃ U : Finset ℕ, U ⊆ Finset.Icc 1 (2 * n) ∧ U.card = n ∧ ∏ x ∈ U, x = ∏ x ∈ S, x

def H2 : Prop := ∀ (n : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (2 * n) →
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) →
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) ∧ T.card ≤ n ∧ ∏ x ∈ T, x = ∏ x ∈ S, x

lemma prod_pos_of_subset (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) : 0 < ∏ x ∈ S, x :=
  Finset.prod_pos fun _ hx => (Finset.mem_Icc.mp (hS hx)).1

lemma compl_prod_eq (N : ℕ) (S T : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hT : T ⊆ Finset.Icc 1 N)
    (h : ∏ x ∈ S, x = ∏ x ∈ T, x) :
    ∏ x ∈ Finset.Icc 1 N \ S, x = ∏ x ∈ Finset.Icc 1 N \ T, x := by
  have h1 := Finset.prod_sdiff (f := fun x : ℕ => x) hS
  have h2 := Finset.prod_sdiff (f := fun x : ℕ => x) hT
  rw [h] at h1
  exact Nat.eq_of_mul_eq_mul_right (prod_pos_of_subset N T hT) (h1.trans h2.symm)

lemma diff_eq (N : ℕ) (S : Finset ℕ) :
    OMA.S_oeis_a352813.diff N S =
      Int.natAbs (((∏ x ∈ S, x : ℕ) : ℤ) - ((∏ x ∈ Finset.Icc 1 N \ S, x : ℕ) : ℤ)) := by
  unfold OMA.S_oeis_a352813.diff
  push_cast
  rfl

lemma diff_congr (N : ℕ) (S T : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hT : T ⊆ Finset.Icc 1 N)
    (h : ∏ x ∈ S, x = ∏ x ∈ T, x) :
    OMA.S_oeis_a352813.diff N S = OMA.S_oeis_a352813.diff N T := by
  rw [diff_eq, diff_eq, h, compl_prod_eq N S T hS hT h]

lemma diff_compl (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    OMA.S_oeis_a352813.diff N (Finset.Icc 1 N \ S) = OMA.S_oeis_a352813.diff N S := by
  unfold OMA.S_oeis_a352813.diff
  rw [Finset.sdiff_sdiff_eq_self hS, ← Int.natAbs_neg, neg_sub]

lemma card_compl (n : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 (2 * n)) :
    (Finset.Icc 1 (2 * n) \ T).card = 2 * n - T.card := by
  rw [Finset.card_sdiff_of_subset hT, Nat.card_Icc]
  omega

lemma sInf_all_eq (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (2 * n))
    (hopt : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S ≤ OMA.S_oeis_a352813.diff (2 * n) T) :
    sInf {d : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) ∧
      d = OMA.S_oeis_a352813.diff (2 * n) S} = OMA.S_oeis_a352813.diff (2 * n) S := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S, hS, rfl⟩
  · refine le_csInf ⟨OMA.S_oeis_a352813.diff (2 * n) S, S, hS, rfl⟩ ?_
    rintro d ⟨T, hT, rfl⟩
    exact hopt T hT

lemma pair_unique (p q r s : ℕ) (hp : 0 < p) (hr : 0 < r) (hprod : q * p = s * r)
    (h : Int.natAbs ((r : ℤ) - s) = Int.natAbs ((p : ℤ) - q)) : r = p ∨ r = q := by
  have hz : (q : ℤ) * p = s * r := by exact_mod_cast hprod
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hrz : (0 : ℤ) < r := by exact_mod_cast hr
  have hqz : (0 : ℤ) ≤ q := by exact_mod_cast Nat.zero_le q
  rcases Int.natAbs_eq_natAbs_iff.mp h with h1 | h1
  · left
    have key : ((r : ℤ) - p) * ((q : ℤ) + r) = 0 := by
      linear_combination (-1 : ℤ) * hz + (r : ℤ) * h1
    rcases mul_eq_zero.mp key with h2 | h2
    · have h3 : (r : ℤ) = p := by linarith
      exact_mod_cast h3
    · exfalso
      linarith
  · right
    have key : ((r : ℤ) - q) * ((p : ℤ) + r) = 0 := by
      linear_combination (-1 : ℤ) * hz + (r : ℤ) * h1
    rcases mul_eq_zero.mp key with h2 | h2
    · have h3 : (r : ℤ) = q := by linarith
      exact_mod_cast h3
    · exfalso
      linarith

lemma prod_eq_or_of_diff_eq (N : ℕ) (S T : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hT : T ⊆ Finset.Icc 1 N)
    (h : OMA.S_oeis_a352813.diff N T = OMA.S_oeis_a352813.diff N S) :
    ∏ x ∈ T, x = ∏ x ∈ S, x ∨ ∏ x ∈ T, x = ∏ x ∈ Finset.Icc 1 N \ S, x := by
  rw [diff_eq, diff_eq] at h
  have h1 := Finset.prod_sdiff (f := fun x : ℕ => x) hS
  have h2 := Finset.prod_sdiff (f := fun x : ℕ => x) hT
  exact pair_unique _ _ _ _ (prod_pos_of_subset N S hS) (prod_pos_of_subset N T hT)
    (h1.trans h2.symm) h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352813.main := by
  intro h1 h2 n
  obtain ⟨S0, hS0mem, hS0min⟩ := Finset.exists_min_image (Finset.Icc 1 (2 * n)).powerset
    (fun S => OMA.S_oeis_a352813.diff (2 * n) S) ⟨∅, Finset.empty_mem_powerset _⟩
  have hS0 : S0 ⊆ Finset.Icc 1 (2 * n) := Finset.mem_powerset.mp hS0mem
  have hopt : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) S0 ≤ OMA.S_oeis_a352813.diff (2 * n) T :=
    fun T hT => hS0min T (Finset.mem_powerset.mpr hT)
  have hC : Finset.Icc 1 (2 * n) \ S0 ⊆ Finset.Icc 1 (2 * n) := Finset.sdiff_subset
  have hoptC : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (2 * n) →
      OMA.S_oeis_a352813.diff (2 * n) (Finset.Icc 1 (2 * n) \ S0) ≤
        OMA.S_oeis_a352813.diff (2 * n) T := by
    intro T hT
    rw [diff_compl _ _ hS0]
    exact hopt T hT
  obtain ⟨T1, hT1, hT1c, hT1p⟩ := h2 n S0 hS0 hopt
  obtain ⟨T2, hT2, hT2c, hT2p⟩ := h2 n _ hC hoptC
  have hT2s : Finset.Icc 1 (2 * n) \ T2 ⊆ Finset.Icc 1 (2 * n) := Finset.sdiff_subset
  have hT2q : ∏ x ∈ Finset.Icc 1 (2 * n) \ T2, x = ∏ x ∈ S0, x := by
    rw [compl_prod_eq (2 * n) T2 (Finset.Icc 1 (2 * n) \ S0) hT2 hC hT2p,
      Finset.sdiff_sdiff_eq_self hS0]
  have hT2d : n ≤ (Finset.Icc 1 (2 * n) \ T2).card := by
    rw [card_compl n T2 hT2]
    omega
  obtain ⟨U, hU, hUc, hUp⟩ := h1 n T1 _ hT1 hT2s (hT1p.trans hT2q.symm) hT1c hT2d
  have hdU : OMA.S_oeis_a352813.diff (2 * n) U = OMA.S_oeis_a352813.diff (2 * n) S0 :=
    diff_congr _ _ _ hU hS0 (hUp.trans hT1p)
  have hL : sInf {d : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) ∧ S.card = n ∧
      d = OMA.S_oeis_a352813.diff (2 * n) S} = OMA.S_oeis_a352813.diff (2 * n) S0 := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨U, hU, hUc, hdU.symm⟩
    · refine le_csInf ⟨OMA.S_oeis_a352813.diff (2 * n) U, U, hU, hUc, rfl⟩ ?_
      rintro d ⟨S, hS, _, rfl⟩
      exact hopt S hS
  exact hL.trans (sInf_all_eq n S0 hS0 hopt).symm

theorem target_imp_H2 : type_of% @OMA.S_oeis_a352813.main → H2 := by
  intro hmain n S hS hopt
  have hne : {d : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * n) ∧ S.card = n ∧
      d = OMA.S_oeis_a352813.diff (2 * n) S}.Nonempty := by
    refine ⟨OMA.S_oeis_a352813.diff (2 * n) (Finset.Icc 1 n), Finset.Icc 1 n, ?_, ?_, rfl⟩
    · exact Finset.Icc_subset_Icc le_rfl (by omega)
    · rw [Nat.card_Icc]
      omega
  obtain ⟨T0, hT0, hT0c, hT0d⟩ := Nat.sInf_mem hne
  rw [hmain n, sInf_all_eq n S hS hopt] at hT0d
  rcases prod_eq_or_of_diff_eq (2 * n) S T0 hS hT0 hT0d.symm with h | h
  · exact ⟨T0, hT0, hT0c.le, h⟩
  · refine ⟨Finset.Icc 1 (2 * n) \ T0, Finset.sdiff_subset, ?_, ?_⟩
    · rw [card_compl n T0 hT0]
      omega
    · rw [compl_prod_eq (2 * n) T0 (Finset.Icc 1 (2 * n) \ S) hT0 Finset.sdiff_subset h,
        Finset.sdiff_sdiff_eq_self hS]

end OMA.R_oeis_a352813_R1
