import OMAReductions.R_mo_487945_R1_H3_R1
import Mathlib

-- Step mo-487945.R1.H3.R1.H2
-- Credit: @para1lel

namespace OMA.mo_487945_R1_H3_R1_H2_Proof

private noncomputable def myL {k : ℕ} (e : Fin k → ℕ) : ℕ :=
  Finset.univ.sup e

private noncomputable def myM {k : ℕ} (e : Fin k → ℕ) (i : Fin (myL e)) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => e j = (i : ℕ) + 1)).card

private def myLam {L : ℕ} (m : Fin L → ℕ) (s : ℕ) : ℕ :=
  ∑ i : Fin L, if s ≤ (i : ℕ) + 1 then m i else 0

private noncomputable def myMuPrimeW {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (myL e) → ℕ) (i : Fin (myL e)) : ℕ :=
  myLam (myM e) ((i : ℕ) + 2) + w i

private noncomputable def myMuPrimeWSucc {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (myL e) → ℕ) (i : Fin (myL e)) : ℕ :=
  if h : (i : ℕ) + 1 < myL e then
    myMuPrimeW e w ⟨(i : ℕ) + 1, h⟩
  else 0

private noncomputable def myBMult {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (myL e) → ℕ) (i : Fin (myL e)) : ℕ :=
  myMuPrimeW e w i - myMuPrimeWSucc e w i

private noncomputable def myEexp {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (myL e) → ℕ) : ℕ :=
  ∑ i : Fin (myL e), (myMuPrimeW e w i) ^ 2

private noncomputable def myBsq {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (myL e) → ℕ) : ℕ :=
  ∑ i : Fin (myL e), (myBMult e w i) ^ 2

private noncomputable def myGlProduct (q : ℕ) {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (myL e) → ℕ) : ℕ :=
  ∏ i : Fin (myL e), ∏ j : Fin (myBMult e w i),
    (q ^ (myBMult e w i) - q ^ (j : ℕ))

private noncomputable def myAutFactor (q : ℕ) {k : ℕ} (e : Fin k → ℕ)
    (w : Fin (myL e) → ℕ) : ℕ :=
  q ^ (myEexp e w - myBsq e w) * myGlProduct q e w

private lemma myLam_step {L : ℕ} (m : Fin L → ℕ) (s : ℕ) (hs : s < L) :
    myLam m (s + 1) = m ⟨s, hs⟩ + myLam m (s + 2) := by
  unfold myLam
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s, hs⟩ : Fin L)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s, hs⟩ : Fin L))]
  have hnot : ¬ (s + 2 ≤ s + 1) := by omega
  simp only [le_refl, ite_true, hnot, ite_false, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : (j : ℕ) ≠ s := fun heq => (Finset.mem_erase.mp hj).1 (Fin.ext heq)
  have hiff : s + 1 ≤ (j : ℕ) + 1 ↔ s + 2 ≤ (j : ℕ) + 1 := by omega
  simp only [hiff]

private lemma sum_Icc_one_eq_sum_fin (L : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.Icc 1 L, f s = ∑ i : Fin L, f ((i : ℕ) + 1) := by
  symm
  refine Finset.sum_bij (fun (i : Fin L) _ => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
  · intro a _ b _ hab
    exact Fin.ext (by omega)
  · intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨h1, hL⟩
    exact ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro i _
    rfl

private lemma prod_Icc_one_eq_prod_fin (L : ℕ) (f : ℕ → ℕ) :
    ∏ s ∈ Finset.Icc 1 L, f s = ∏ i : Fin L, f ((i : ℕ) + 1) := by
  symm
  refine Finset.prod_bij (fun (i : Fin L) _ => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩
  · intro a _ b _ hab
    exact Fin.ext (by omega)
  · intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨h1, hL⟩
    exact ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro i _
    rfl

end OMA.mo_487945_R1_H3_R1_H2_Proof

theorem OMA.solution : OMA.R_mo_487945_R1_H3_R1.H2 := by
  intro R instRc instRd instRv π hπ instFinQ instFinF k e he w hw N instAG instMod instFinN hN
  classical
  open OMA.mo_487945_R1_H3_R1_H2_Proof in
  change ∀ i : Fin (myL e), w i ≤ myM e i at hw
  open OMA.mo_487945_R1_H3_R1_H2_Proof in
  change Nat.card (N ≃ₗ[R] N) = myAutFactor (Nat.card (IsLocalRing.ResidueField R)) e w
  open OMA.mo_487945_R1_H3_R1_H2_Proof in
  let mu : ℕ → ℕ := fun s =>
    if s = 0 then
      if h0 : 0 < myL e then myMuPrimeW e w ⟨0, h0⟩ else 0
    else if h : s - 1 < myL e then
      myMuPrimeW e w ⟨s - 1, h⟩
    else 0
  have hmu_succ : ∀ t : ℕ, mu (t + 1) =
      if h : t < myL e then myMuPrimeW e w ⟨t, h⟩ else 0 := by
    intro t
    dsimp only [mu]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  have hmu_fin : ∀ i : Fin (myL e), mu ((i : ℕ) + 1) = myMuPrimeW e w i := by
    intro i
    rw [hmu_succ (i : ℕ), dif_pos i.isLt]
  have hmu_fin_succ : ∀ i : Fin (myL e), mu ((i : ℕ) + 1 + 1) = myMuPrimeWSucc e w i := by
    intro i
    rw [hmu_succ ((i : ℕ) + 1)]
    rfl
  have hdec : ∀ s : ℕ, mu (s + 1) ≤ mu s := by
    intro s
    cases s with
    | zero =>
      rw [hmu_succ 0]
      simp only [mu, ite_true, le_refl]
    | succ t =>
      rw [hmu_succ (t + 1), hmu_succ t]
      split_ifs with h2 h1
      · change myLam (myM e) (t + 1 + 2) + w ⟨t + 1, h2⟩ ≤ myLam (myM e) (t + 2) + w ⟨t, h1⟩
        have hstep : myLam (myM e) (t + 2) = myM e ⟨t + 1, h2⟩ + myLam (myM e) (t + 1 + 2) :=
          myLam_step (myM e) (t + 1) h2
        have hwt : w ⟨t + 1, h2⟩ ≤ myM e ⟨t + 1, h2⟩ := hw ⟨t + 1, h2⟩
        calc myLam (myM e) (t + 1 + 2) + w ⟨t + 1, h2⟩
            ≤ myLam (myM e) (t + 1 + 2) + myM e ⟨t + 1, h2⟩ := Nat.add_le_add_left hwt _
          _ = myLam (myM e) (t + 2) := by rw [Nat.add_comm, ← hstep]
          _ ≤ myLam (myM e) (t + 2) + w ⟨t, h1⟩ := Nat.le_add_right _ _
      · omega
      · exact Nat.zero_le _
      · exact Nat.zero_le _
  have hL : ∀ s : ℕ, myL e < s → mu s = 0 := by
    intro s hs
    have hs0 : s ≠ 0 := by omega
    have hnot : ¬ (s - 1 < myL e) := by omega
    dsimp only [mu]
    simp only [hs0, ite_false, hnot, dif_neg, not_false_eq_true]
  have haut := H3Aut.card_aut_of_typeSeq_mu (R := R) π hπ (myL e) mu hdec hL N
    (fun t => (hN t).trans (hmu_succ t).symm)
  have hq : Nat.card (R ⧸ Ideal.span ({π ^ 1} : Set R)) =
      Nat.card (IsLocalRing.ResidueField R) :=
    H3Field.card_quot_span_eq_residueField π hπ
  rw [haut]
  change (Nat.card (R ⧸ Ideal.span ({π ^ 1} : Set R))) ^
      ((∑ s ∈ Finset.Icc 1 (myL e), (mu s) ^ 2) -
        (∑ s ∈ Finset.Icc 1 (myL e), (mu s - mu (s + 1)) ^ 2)) *
    ∏ s ∈ Finset.Icc 1 (myL e),
      ∏ i : Fin (mu s - mu (s + 1)),
        ((Nat.card (R ⧸ Ideal.span ({π ^ 1} : Set R))) ^ (mu s - mu (s + 1)) -
          (Nat.card (R ⧸ Ideal.span ({π ^ 1} : Set R))) ^ (i : ℕ)) =
    myAutFactor (Nat.card (IsLocalRing.ResidueField R)) e w
  rw [hq]
  unfold myAutFactor myEexp myBsq myGlProduct
  rw [sum_Icc_one_eq_sum_fin (myL e) (fun s => (mu s) ^ 2),
      sum_Icc_one_eq_sum_fin (myL e) (fun s => (mu s - mu (s + 1)) ^ 2),
      prod_Icc_one_eq_prod_fin (myL e)]
  have hsum1 :
      (∑ i : Fin (myL e), (mu ((i : ℕ) + 1)) ^ 2) =
        ∑ i : Fin (myL e), (myMuPrimeW e w i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmu_fin i]
  have hsum2 :
      (∑ i : Fin (myL e), (mu ((i : ℕ) + 1) - mu ((i : ℕ) + 1 + 1)) ^ 2) =
        ∑ i : Fin (myL e), (myBMult e w i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmu_fin i, hmu_fin_succ i]
    rfl
  have hprod :
      (∏ i : Fin (myL e),
          ∏ j : Fin (mu ((i : ℕ) + 1) - mu ((i : ℕ) + 1 + 1)),
            (Nat.card (IsLocalRing.ResidueField R) ^
                (mu ((i : ℕ) + 1) - mu ((i : ℕ) + 1 + 1)) -
              Nat.card (IsLocalRing.ResidueField R) ^ (j : ℕ))) =
        ∏ i : Fin (myL e),
          ∏ j : Fin (myBMult e w i),
            (Nat.card (IsLocalRing.ResidueField R) ^ (myBMult e w i) -
              Nat.card (IsLocalRing.ResidueField R) ^ (j : ℕ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hb : mu ((i : ℕ) + 1) - mu ((i : ℕ) + 1 + 1) = myBMult e w i := by
      rw [hmu_fin i, hmu_fin_succ i]
      rfl
    rw [hb]
  rw [hsum1, hsum2, hprod]
