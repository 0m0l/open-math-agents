import OMAReductions.R_arxiv_2608_27058_R1

/-!
Credit: @William7743 with Codex. Uses the combinatorial recurrence from
@hafidh561 and extends our affine argument to second differences.
Source: https://github.com/William7743/open-math-agents/tree/0798654a2759beae909b4d650264e4423af67f8b/research/zigzag-affine-lifts
-/

namespace OMA.R_arxiv_2608_27058_R1_H3_R2
open OMA.S_arxiv_2608_27058

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2e516d0578b3e759f763242f92afe26ba2f56d1/proofs/arxiv-2608.27058.R1.H2.lean (Part 1, localized)
set_option maxHeartbeats 6000000 in
lemma zigzag_recurrence {N : ℕ} (hN : 1 ≤ N) :
    2 * zigzag (N + 1) =
      ∑ k ∈ Finset.range (N + 1), N.choose k * zigzag k * zigzag (N - k) := by
  let IsUpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
    ∀ i j : Fin n, j.val = i.val + 1 → (σ i < σ j ↔ Even i.val)

  let IsDownUp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
    ∀ i j : Fin n, j.val = i.val + 1 → (σ i < σ j ↔ ¬ Even i.val)

  let IsAlt {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
    IsUpDown σ ∨ IsDownUp σ

  let decIsUpDown {n : ℕ} : DecidablePred (@IsUpDown n) := fun σ => by
    unfold IsUpDown; infer_instance

  let decIsDownUp {n : ℕ} : DecidablePred (@IsDownUp n) := fun σ => by
    unfold IsDownUp; infer_instance

  let decIsAlt {n : ℕ} : DecidablePred (@IsAlt n) := fun σ => by
    unfold IsAlt; infer_instance

  have zigzag_zero : zigzag 0 = 1 := by decide
  have zigzag_one : zigzag 1 = 1 := by decide

  have zigzag_eq_card_upDown (n : ℕ) :
      zigzag n = (Finset.univ.filter (@IsUpDown n)).card := rfl

  have card_downUp_eq_zigzag (n : ℕ) :
      (Finset.univ.filter (@IsDownUp n)).card = zigzag n := by
    rw [zigzag_eq_card_upDown]
    refine Finset.card_bij (fun σ _ => σ.trans Fin.revPerm) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro i j hij
      have hne : σ i ≠ σ j := fun h => by
        have := σ.injective h
        omega
      have hlt : Fin.rev (σ i) < Fin.rev (σ j) ↔ σ j < σ i := Fin.rev_lt_rev
      have hnot : σ j < σ i ↔ ¬ (σ i < σ j) := by
        constructor
        · exact fun h => not_lt.mpr (le_of_lt h)
        · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
      change Fin.rev (σ i) < Fin.rev (σ j) ↔ Even i.val
      rw [hlt, hnot, hσ i j hij, not_not]
    · intro σ₁ _ σ₂ _ h
      apply Equiv.ext
      intro i
      have hi := Equiv.congr_fun h i
      exact Fin.rev_injective hi
    · intro τ hτ
      refine ⟨τ.trans Fin.revPerm, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        intro i j hij
        have hne : τ i ≠ τ j := fun h => by
          have := τ.injective h
          omega
        have hlt : Fin.rev (τ i) < Fin.rev (τ j) ↔ τ j < τ i := Fin.rev_lt_rev
        have hnot : τ j < τ i ↔ ¬ (τ i < τ j) := by
          constructor
          · exact fun h => not_lt.mpr (le_of_lt h)
          · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
        change Fin.rev (τ i) < Fin.rev (τ j) ↔ ¬ Even i.val
        rw [hlt, hnot, hτ i j hij]
      · ext i
        simp [Equiv.trans_apply, Fin.revPerm_apply]

  have card_alt_eq_two_mul_zigzag {n : ℕ} (hn : 1 ≤ n) :
      (Finset.univ.filter (@IsAlt (n + 1))).card = 2 * zigzag (n + 1) := by
    have hdisj : Disjoint (Finset.univ.filter (@IsUpDown (n + 1)))
        (Finset.univ.filter (@IsDownUp (n + 1))) := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hlt1 := (h1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mpr ⟨0, rfl⟩
      have hlt2 := (h2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl).mp hlt1
      exact hlt2 ⟨0, rfl⟩
    have hunion : Finset.univ.filter (@IsAlt (n + 1)) =
        Finset.univ.filter (@IsUpDown (n + 1)) ∪ Finset.univ.filter (@IsDownUp (n + 1)) := by
      ext σ
      simp [IsAlt]
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← zigzag_eq_card_upDown,
        card_downUp_eq_zigzag, two_mul]

  have isAlt_at_last_iff_ge {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1)))
      (k : Fin (n + 1)) (hk : σ k = Fin.last n) :
      IsAlt σ ↔
        (∀ i j : Fin (n + 1), j.val = i.val + 1 →
          (σ i < σ j ↔ (Even i.val ↔ ¬ Even k.val))) := by
    constructor
    · intro h i j hij
      rcases h with hu | hd
      · have hkodd : ¬ Even k.val := by
          intro hke
          by_cases hkn : k.val < n
          · have hlt := (hu k ⟨k.val + 1, by omega⟩ rfl).mpr hke
            rw [hk] at hlt
            exact not_lt.mpr (Fin.le_last _) hlt
          · have hkeq : k.val = n := by omega
            have hlt : σ ⟨k.val - 1, by omega⟩ < σ k := by
              rw [hk]
              exact lt_of_le_of_ne (Fin.le_last _) (fun heq => by
                have := σ.injective (heq.trans hk.symm)
                have : k.val - 1 = k.val := congrArg Fin.val this
                omega)
            have hev := (hu ⟨k.val - 1, by omega⟩ k (by dsimp only; omega)).mp hlt
            rcases hke with ⟨m, hm⟩
            rcases hev with ⟨m', hm'⟩
            dsimp only at hm'
            omega
        simpa [hkodd] using hu i j hij
      · have hkeven : Even k.val := by
          by_contra hko
          by_cases hkn : k.val < n
          · have hlt := (hd k ⟨k.val + 1, by omega⟩ rfl).mpr hko
            rw [hk] at hlt
            exact not_lt.mpr (Fin.le_last _) hlt
          · have h1 : 1 ≤ k.val := by omega
            have hlt : σ ⟨k.val - 1, by omega⟩ < σ k := by
              rw [hk]
              exact lt_of_le_of_ne (Fin.le_last _) (fun heq => by
                have := σ.injective (heq.trans hk.symm)
                have : k.val - 1 = k.val := congrArg Fin.val this
                omega)
            have hnot := (hd ⟨k.val - 1, by omega⟩ k (by dsimp only; omega)).mp hlt
            rcases Nat.even_or_odd k.val with he | ⟨m, hm⟩
            · exact hko he
            · exact hnot ⟨m, by dsimp only; omega⟩
        simpa [hkeven] using hd i j hij
    · intro h
      by_cases hke : Even k.val
      · right
        intro i j hij
        simpa [hke] using h i j hij
      · left
        intro i j hij
        simpa [hke] using h i j hij

  have card_alt_with_last {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
        IsAlt σ ∧ σ k = Fin.last n).card =
      n.choose k.val * zigzag k.val * zigzag (n - k.val) := by
    let A := Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∧ σ k = Fin.last n
    let P := (Finset.univ : Finset (Fin n)).powersetCard k.val
    let U1 := Finset.univ.filter (@IsUpDown k.val)
    let U2 := Finset.univ.filter (@IsUpDown (n - k.val))
    have hcardB : (P ×ˢ (U1 ×ˢ U2)).card = n.choose k.val * zigzag k.val * zigzag (n - k.val) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, ← zigzag_eq_card_upDown, ← zigzag_eq_card_upDown,
          mul_assoc]
    rw [← hcardB]
    -- Build explicit bijection from P ×ˢ (U1 ×ˢ U2) to A
    have hsub_compl : ∀ S : Finset (Fin n), S.card = k.val → Sᶜ.card = n - k.val := by
      intro S hS
      have := Finset.card_compl S
      simp [Fintype.card_fin, hS] at this
      exact this
    let buildFn : ∀ (S : Finset (Fin n)) (hS : S.card = k.val)
        (τ₁ : Equiv.Perm (Fin k.val)) (τ₂ : Equiv.Perm (Fin (n - k.val))),
        Fin (n + 1) → Fin (n + 1) := fun S hS τ₁ τ₂ i =>
      if h1 : i.val < k.val then
        ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc
      else if h2 : i.val = k.val then
        Fin.last n
      else
        ((Sᶜ.orderIsoOfFin (hsub_compl S hS)) (τ₂ ⟨i.val - k.val - 1, by omega⟩)).val.castSucc
    have hbuild_inj : ∀ S hS τ₁ τ₂, Function.Injective (buildFn S hS τ₁ τ₂) := by
      intro S hS τ₁ τ₂ i j hij
      dsimp only [buildFn] at hij
      by_cases hi1 : i.val < k.val <;> by_cases hj1 : j.val < k.val
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have hval := Fin.castSucc_injective _ hij
        have hsub := Subtype.ext hval
        have hτ := τ₁.injective ((S.orderIsoOfFin hS).injective hsub)
        have hfin := congrArg Fin.val hτ
        dsimp only at hfin
        ext; omega
      · by_cases hj2 : j.val = k.val
        · simp only [hi1, hj2, lt_irrefl, ↓reduceDIte] at hij
          exact (Fin.castSucc_ne_last _ hij).elim
        · simp only [hi1, hj1, hj2, ↓reduceDIte] at hij
          have hval := Fin.castSucc_injective _ hij
          have hmem1 := ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).property
          have hmem2 := ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
            (τ₂ ⟨j.val - k.val - 1, by omega⟩)).property
          rw [← hval] at hmem2
          exact (Finset.mem_compl.mp hmem2 hmem1).elim
      · by_cases hi2 : i.val = k.val
        · simp only [hi2, hj1, lt_irrefl, ↓reduceDIte] at hij
          exact (Fin.castSucc_ne_last _ hij.symm).elim
        · simp only [hi1, hi2, hj1, ↓reduceDIte] at hij
          have hval := Fin.castSucc_injective _ hij
          have hmem1 := ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
            (τ₂ ⟨i.val - k.val - 1, by omega⟩)).property
          have hmem2 := ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - j.val, by omega⟩)).property
          rw [hval] at hmem1
          exact (Finset.mem_compl.mp hmem1 hmem2).elim
      · by_cases hi2 : i.val = k.val <;> by_cases hj2 : j.val = k.val
        · ext; omega
        · simp only [hi2, hj1, hj2, lt_irrefl, ↓reduceDIte] at hij
          exact (Fin.castSucc_ne_last _ hij.symm).elim
        · simp only [hi1, hi2, hj2, lt_irrefl, ↓reduceDIte] at hij
          exact (Fin.castSucc_ne_last _ hij).elim
        · simp only [hi1, hi2, hj1, hj2, ↓reduceDIte] at hij
          have hval := Fin.castSucc_injective _ hij
          have hsub := Subtype.ext hval
          have hτ := τ₂.injective ((Sᶜ.orderIsoOfFin (hsub_compl S hS)).injective hsub)
          have hfin := congrArg Fin.val hτ
          dsimp only at hfin
          ext; omega
    let buildPerm : ∀ (S : Finset (Fin n)) (hS : S.card = k.val)
        (τ₁ : Equiv.Perm (Fin k.val)) (τ₂ : Equiv.Perm (Fin (n - k.val))),
        Equiv.Perm (Fin (n + 1)) := fun S hS τ₁ τ₂ =>
      Equiv.ofBijective (buildFn S hS τ₁ τ₂)
        (Finite.injective_iff_bijective.mp (hbuild_inj S hS τ₁ τ₂))
    symm
    refine Finset.card_bij
      (fun x hx => buildPerm x.1 (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx).1).2
        x.2.1 x.2.2) ?_ ?_ ?_
    · intro ⟨S, τ₁, τ₂⟩ hx
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
        Finset.mem_univ, true_and, P, U1, U2] at hx
      rcases hx with ⟨⟨_, hS⟩, hτ₁, hτ₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hklast : buildPerm S hS τ₁ τ₂ k = Fin.last n := by
        change buildFn S hS τ₁ τ₂ k = Fin.last n
        simp [buildFn]
      refine ⟨?_, hklast⟩
      rw [isAlt_at_last_iff_ge hn _ k hklast]
      intro i j hij
      change buildFn S hS τ₁ τ₂ i < buildFn S hS τ₁ τ₂ j ↔ (Even i.val ↔ ¬ Even k.val)
      by_cases hi1 : i.val + 1 < k.val
      · have hi0 : i.val < k.val := by omega
        have hj0 : j.val < k.val := by omega
        simp only [buildFn, hi0, hj0, ↓reduceDIte]
        rw [Fin.castSucc_lt_castSucc_iff]
        have hord : ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val <
            ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - j.val, by omega⟩)).val ↔
            τ₁ ⟨k.val - 1 - i.val, by omega⟩ < τ₁ ⟨k.val - 1 - j.val, by omega⟩ :=
          (S.orderIsoOfFin hS).lt_iff_lt
        rw [hord]
        have hne : τ₁ ⟨k.val - 1 - i.val, by omega⟩ ≠ τ₁ ⟨k.val - 1 - j.val, by omega⟩ := fun h => by
          have h1 := congrArg Fin.val (τ₁.injective h)
          dsimp only at h1; omega
        have hswap : τ₁ ⟨k.val - 1 - i.val, by omega⟩ < τ₁ ⟨k.val - 1 - j.val, by omega⟩ ↔
            ¬ (τ₁ ⟨k.val - 1 - j.val, by omega⟩ < τ₁ ⟨k.val - 1 - i.val, by omega⟩) := by
          constructor
          · exact fun h => not_lt.mpr (le_of_lt h)
          · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne
        rw [hswap, hτ₁ ⟨k.val - 1 - j.val, by omega⟩ ⟨k.val - 1 - i.val, by omega⟩ (by dsimp only; omega)]
        simp only [Nat.even_iff]
        omega
      · by_cases hi2 : i.val + 1 = k.val
        · have hi0 : i.val < k.val := by omega
          have hj1 : ¬ j.val < k.val := by omega
          have hj2 : j.val = k.val := by omega
          simp only [buildFn, hi0, hj2, lt_irrefl, ↓reduceDIte]
          have hlt : ((S.orderIsoOfFin hS) (τ₁ ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc <
              Fin.last n := Fin.castSucc_lt_last _
          simp only [hlt, true_iff, Nat.even_iff]
          omega
        · by_cases hi3 : i.val = k.val
          · have hi0 : ¬ i.val < k.val := by omega
            have hj1 : ¬ j.val < k.val := by omega
            have hj2 : ¬ j.val = k.val := by omega
            simp only [buildFn, hi3, hj1, hj2, lt_irrefl, ↓reduceDIte]
            have hnot : ¬ (Fin.last n <
                ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
                  (τ₂ ⟨j.val - k.val - 1, by omega⟩)).val.castSucc) :=
              not_lt.mpr (Fin.le_last _)
            simp only [hnot, false_iff]
            tauto
          · have hi0 : ¬ i.val < k.val := by omega
            have hj1 : ¬ j.val < k.val := by omega
            have hj2 : ¬ j.val = k.val := by omega
            simp only [buildFn, hi0, hi3, hj1, hj2, ↓reduceDIte]
            rw [Fin.castSucc_lt_castSucc_iff]
            have hord : ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
                (τ₂ ⟨i.val - k.val - 1, by omega⟩)).val <
                ((Sᶜ.orderIsoOfFin (hsub_compl S hS))
                  (τ₂ ⟨j.val - k.val - 1, by omega⟩)).val ↔
                τ₂ ⟨i.val - k.val - 1, by omega⟩ < τ₂ ⟨j.val - k.val - 1, by omega⟩ :=
              (Sᶜ.orderIsoOfFin (hsub_compl S hS)).lt_iff_lt
            rw [hord, hτ₂ ⟨i.val - k.val - 1, by omega⟩ ⟨j.val - k.val - 1, by omega⟩ (by dsimp only; omega)]
            simp only [Nat.even_iff]
            omega
    · intro ⟨S₁, τ₁, τ₂⟩ hx₁ ⟨S₂, ρ₁, ρ₂⟩ hx₂ hEq
      simp only [Finset.mem_product, Finset.mem_powersetCard, P] at hx₁ hx₂
      have hS₁ : S₁.card = k.val := hx₁.1.2
      have hS₂ : S₂.card = k.val := hx₂.1.2
      have hS : S₁ = S₂ := by
        ext x
        constructor
        · intro hxS₁
          let a : Fin k.val := (S₁.orderIsoOfFin hS₁).symm ⟨x, hxS₁⟩
          let i : Fin (n + 1) := ⟨k.val - 1 - (τ₁.symm a).val, by omega⟩
          have hi : i.val < k.val := by dsimp [i]; omega
          have heval := Equiv.congr_fun hEq i
          change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₂ hS₂ ρ₁ ρ₂ i at heval
          simp only [buildFn, hi, ↓reduceDIte] at heval
          have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = τ₁.symm a := by
            ext; dsimp [i]; omega
          rw [hidx, Equiv.apply_symm_apply] at heval
          have hval := Fin.castSucc_injective _ heval
          have hmem := ((S₂.orderIsoOfFin hS₂) (ρ₁ (τ₁.symm a))).property
          have hax : ((S₁.orderIsoOfFin hS₁) a).val = x := by
            dsimp only [a]; rw [OrderIso.apply_symm_apply]
          rw [hax] at hval
          rw [hval]
          exact hmem
        · intro hxS₂
          let a : Fin k.val := (S₂.orderIsoOfFin hS₂).symm ⟨x, hxS₂⟩
          let i : Fin (n + 1) := ⟨k.val - 1 - (ρ₁.symm a).val, by omega⟩
          have hi : i.val < k.val := by dsimp [i]; omega
          have heval := Equiv.congr_fun hEq i
          change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₂ hS₂ ρ₁ ρ₂ i at heval
          simp only [buildFn, hi, ↓reduceDIte] at heval
          have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = ρ₁.symm a := by
            ext; dsimp [i]; omega
          rw [hidx, Equiv.apply_symm_apply] at heval
          have hval := Fin.castSucc_injective _ heval
          have hmem := ((S₁.orderIsoOfFin hS₁) (τ₁ (ρ₁.symm a))).property
          have hax : ((S₂.orderIsoOfFin hS₂) a).val = x := by
            dsimp only [a]; rw [OrderIso.apply_symm_apply]
          rw [hax] at hval
          rw [← hval]
          exact hmem
      subst hS
      have hτ₁ : τ₁ = ρ₁ := by
        ext j
        let i : Fin (n + 1) := ⟨k.val - 1 - j.val, by omega⟩
        have hi : i.val < k.val := by dsimp [i]; omega
        have heval := Equiv.congr_fun hEq i
        change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₁ hS₁ ρ₁ ρ₂ i at heval
        simp only [buildFn, hi, ↓reduceDIte] at heval
        have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val) = j := by
          ext; dsimp [i]; omega
        rw [hidx] at heval
        have hsub := Subtype.ext (Fin.castSucc_injective _ heval)
        exact congrArg Fin.val ((S₁.orderIsoOfFin hS₁).injective hsub)
      have hτ₂ : τ₂ = ρ₂ := by
        ext j
        let i : Fin (n + 1) := ⟨k.val + 1 + j.val, by omega⟩
        have hi1 : ¬ i.val < k.val := by dsimp [i]; omega
        have hi2 : ¬ i.val = k.val := by dsimp [i]; omega
        have heval := Equiv.congr_fun hEq i
        change buildFn S₁ hS₁ τ₁ τ₂ i = buildFn S₁ hS₁ ρ₁ ρ₂ i at heval
        simp only [buildFn, hi1, hi2, ↓reduceDIte] at heval
        have hidx : (⟨i.val - k.val - 1, by omega⟩ : Fin (n - k.val)) = j := by
          ext; dsimp [i]; omega
        rw [hidx] at heval
        have hsub := Subtype.ext (Fin.castSucc_injective _ heval)
        exact congrArg Fin.val ((S₁ᶜ.orderIsoOfFin (hsub_compl S₁ hS₁)).injective hsub)
      subst hτ₁; subst hτ₂; rfl
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ with ⟨halt, hklast⟩
      let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n => (σ.symm x.castSucc).val < k.val
      have hS_card : S.card = k.val := by
        have hbij : S.card = (Finset.univ : Finset (Fin k.val)).card := by
          refine Finset.card_bij (fun x hx => ⟨(σ.symm x.castSucc).val, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro x _ y _ hxy
            have hxy' := congrArg Fin.val hxy
            dsimp only at hxy'
            exact Fin.castSucc_injective _ (σ.symm.injective (Fin.ext hxy'))
          · intro j _
            have hne : σ ⟨j.val, by omega⟩ ≠ Fin.last n := fun h => by
              have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm))
              dsimp only at h1; omega
            let x : Fin n := (σ ⟨j.val, by omega⟩).castPred hne
            refine ⟨x, ?_, ?_⟩
            · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              have hx : x.castSucc = σ ⟨j.val, by omega⟩ := Fin.castSucc_castPred _ hne
              rw [hx, Equiv.symm_apply_apply]
              exact j.isLt
            · apply Fin.ext
              change (σ.symm x.castSucc).val = j.val
              have hx : x.castSucc = σ ⟨j.val, by omega⟩ := Fin.castSucc_castPred _ hne
              rw [hx, Equiv.symm_apply_apply]
        simpa using hbij
      let f1 : Fin k.val → Fin k.val := fun j =>
        let i : Fin (n + 1) := ⟨k.val - 1 - j.val, by omega⟩
        have hne : σ i ≠ Fin.last n := fun h => by
          have := congrArg Fin.val (σ.injective (h.trans hklast.symm))
          dsimp [i] at this; omega
        have hmem : (σ i).castPred hne ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred,
            Equiv.symm_apply_apply]
          dsimp [i]; omega
        (S.orderIsoOfFin hS_card).symm ⟨(σ i).castPred hne, hmem⟩
      have hf1_inj : Function.Injective f1 := by
        intro j₁ j₂ h
        dsimp only [f1] at h
        have hsub := (S.orderIsoOfFin hS_card).symm.injective h
        have hval := congrArg (fun z : S => z.val.castSucc) hsub
        simp only [Fin.castSucc_castPred] at hval
        have hi := congrArg Fin.val (σ.injective hval)
        dsimp only at hi
        ext; omega
      let τ₁ : Equiv.Perm (Fin k.val) :=
        Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
      let f2 : Fin (n - k.val) → Fin (n - k.val) := fun j =>
        let i : Fin (n + 1) := ⟨k.val + 1 + j.val, by omega⟩
        have hne : σ i ≠ Fin.last n := fun h => by
          have := congrArg Fin.val (σ.injective (h.trans hklast.symm))
          dsimp [i] at this; omega
        have hmem : (σ i).castPred hne ∈ Sᶜ := by
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSucc_castPred, Equiv.symm_apply_apply]
          dsimp [i]; omega
        (Sᶜ.orderIsoOfFin (hsub_compl S hS_card)).symm ⟨(σ i).castPred hne, hmem⟩
      have hf2_inj : Function.Injective f2 := by
        intro j₁ j₂ h
        dsimp only [f2] at h
        have hsub := (Sᶜ.orderIsoOfFin (hsub_compl S hS_card)).symm.injective h
        have hval := congrArg (fun z : ↥(Sᶜ) => z.val.castSucc) hsub
        simp only [Fin.castSucc_castPred] at hval
        have hi := congrArg Fin.val (σ.injective hval)
        dsimp only at hi
        ext; omega
      let τ₂ : Equiv.Perm (Fin (n - k.val)) :=
        Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2_inj)
      have halt' := (isAlt_at_last_iff_ge hn σ k hklast).mp halt
      have hτ₁_ud : IsUpDown τ₁ := by
        intro j₁ j₂ hj
        change f1 j₁ < f1 j₂ ↔ Even j₁.val
        dsimp only [f1]
        rw [OrderIso.lt_iff_lt]
        have hne1 : σ ⟨k.val - 1 - j₁.val, by omega⟩ ≠ Fin.last n := fun h => by
          have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
        have hne2 : σ ⟨k.val - 1 - j₂.val, by omega⟩ ≠ Fin.last n := fun h => by
          have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
        change (σ ⟨k.val - 1 - j₁.val, by omega⟩).castPred hne1 <
          (σ ⟨k.val - 1 - j₂.val, by omega⟩).castPred hne2 ↔ Even j₁.val
        rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
        have hne : σ ⟨k.val - 1 - j₁.val, by omega⟩ ≠ σ ⟨k.val - 1 - j₂.val, by omega⟩ := fun h => by
          have h1 := congrArg Fin.val (σ.injective h); dsimp only at h1; omega
        have hswap : σ ⟨k.val - 1 - j₁.val, by omega⟩ < σ ⟨k.val - 1 - j₂.val, by omega⟩ ↔
            ¬ (σ ⟨k.val - 1 - j₂.val, by omega⟩ < σ ⟨k.val - 1 - j₁.val, by omega⟩) := by
          constructor
          · exact fun h => not_lt.mpr (le_of_lt h)
          · intro h; exact lt_of_le_of_ne (not_lt.mp h) hne
        rw [hswap, halt' ⟨k.val - 1 - j₂.val, by omega⟩ ⟨k.val - 1 - j₁.val, by omega⟩ (by dsimp only; omega)]
        simp only [Nat.even_iff]
        omega
      have hτ₂_ud : IsUpDown τ₂ := by
        intro j₁ j₂ hj
        change f2 j₁ < f2 j₂ ↔ Even j₁.val
        dsimp only [f2]
        rw [OrderIso.lt_iff_lt]
        have hne1 : σ ⟨k.val + 1 + j₁.val, by omega⟩ ≠ Fin.last n := fun h => by
          have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
        have hne2 : σ ⟨k.val + 1 + j₂.val, by omega⟩ ≠ Fin.last n := fun h => by
          have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
        change (σ ⟨k.val + 1 + j₁.val, by omega⟩).castPred hne1 <
          (σ ⟨k.val + 1 + j₂.val, by omega⟩).castPred hne2 ↔ Even j₁.val
        rw [← Fin.castSucc_lt_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
        rw [halt' ⟨k.val + 1 + j₁.val, by omega⟩ ⟨k.val + 1 + j₂.val, by omega⟩ (by dsimp only; omega)]
        simp only [Nat.even_iff]
        omega
      refine ⟨(S, τ₁, τ₂), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter,
          Finset.mem_univ, true_and, P, U1, U2]
        exact ⟨⟨Finset.subset_univ _, hS_card⟩, hτ₁_ud, hτ₂_ud⟩
      · ext i
        change (buildFn S hS_card τ₁ τ₂ i).val = (σ i).val
        dsimp only [buildFn]
        by_cases hi1 : i.val < k.val
        · simp only [hi1, ↓reduceDIte]
          change ((S.orderIsoOfFin hS_card) (f1 ⟨k.val - 1 - i.val, by omega⟩)).val.castSucc.val =
            (σ i).val
          dsimp only [f1]
          rw [OrderIso.apply_symm_apply]
          have hne : σ ⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩ ≠ Fin.last n := fun h => by
            have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
          change ((σ ⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩).castPred hne).castSucc.val = (σ i).val
          rw [Fin.castSucc_castPred]
          have hidx : (⟨k.val - 1 - (k.val - 1 - i.val), by omega⟩ : Fin (n + 1)) = i := by
            ext; dsimp only; omega
          rw [hidx]
        · by_cases hi2 : i.val = k.val
          · simp only [hi2, lt_irrefl, ↓reduceDIte]
            have hik : i = k := Fin.ext hi2
            rw [hik, hklast]
          · simp only [hi1, hi2, ↓reduceDIte]
            change ((Sᶜ.orderIsoOfFin (hsub_compl S hS_card))
              (f2 ⟨i.val - k.val - 1, by omega⟩)).val.castSucc.val = (σ i).val
            dsimp only [f2]
            rw [OrderIso.apply_symm_apply]
            have hne : σ ⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ ≠ Fin.last n := fun h => by
              have h1 := congrArg Fin.val (σ.injective (h.trans hklast.symm)); dsimp only at h1; omega
            change ((σ ⟨k.val + 1 + (i.val - k.val - 1), by omega⟩).castPred hne).castSucc.val = (σ i).val
            rw [Fin.castSucc_castPred]
            have hidx : (⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ : Fin (n + 1)) = i := by
              ext; dsimp only; omega
            rw [hidx]

  have aux {n : ℕ} (hn : 1 ≤ n) :
      2 * zigzag (n + 1) =
        ∑ k ∈ Finset.range (n + 1), n.choose k * zigzag k * zigzag (n - k) := by
    rw [← card_alt_eq_two_mul_zigzag hn]
    have hpart : (Finset.univ.filter (@IsAlt (n + 1))).card =
        ∑ k : Fin (n + 1),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
            IsAlt σ ∧ σ k = Fin.last n).card := by
      have hmap : Finset.univ.filter (@IsAlt (n + 1)) =
          Finset.univ.biUnion (fun k : Fin (n + 1) =>
            Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) =>
              IsAlt σ ∧ σ k = Fin.last n) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h; exact ⟨σ.symm (Fin.last n), h, Equiv.apply_symm_apply _ _⟩
        · rintro ⟨_, h, _⟩; exact h
      rw [hmap, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (σ.injective (h1.2.trans h2.2.symm))
    rw [hpart]
    simp_rw [card_alt_with_last hn]
    rw [Fin.sum_univ_eq_sum_range (fun k => n.choose k * zigzag k * zigzag (n - k))]
  exact aux hN

open Polynomial Finset

section Algebra

variable {A : Type} [CommRing A] (D : A[X] →ₗ[A] A[X])
    (hd : ∀ g : A[X], D g = D X * derivative g)

include hd

lemma product (p q : A[X]) : D (p*q) = D p*q + p*D q := by
  rw [hd (p*q),hd p,hd q,derivative_mul]
  ring

-- Adapted from Polynomial.iterate_derivative_mul, Mathlib/Algebra/Polynomial/Derivative.lean.
lemma leibniz (n : ℕ) (p q : A[X]) :
    D^[n] (p*q) = ∑ k ∈ range (n+1), n.choose k • (D^[n-k] p * D^[k] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f := fun k => D^[n-k] p * D^[k+1] q
    have shift : (∑ k ∈ range (n+1), n.choose k • (D^[n-k+1] p * D^[k] q)) =
        (∑ k ∈ range (n+1), n.choose (k+1) • f k) + 1 • (D^[n+1] p * q) := by
      rw [sum_range_succ' _ n, sum_range_succ (fun k => n.choose (k+1) • f k),
        Nat.choose_succ_self, zero_smul, add_zero, Nat.choose_zero_right, tsub_zero]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [show n-(k+1)+1=n-k by omega]
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, product D hd, smul_add, sum_add_distrib, ← Function.iterate_succ_apply']
    rw [shift, add_comm, ← add_assoc, sum_range_succ' _ (n+1)]
    simp only [Nat.choose_succ_succ, Nat.succ_sub_succ, add_smul, sum_add_distrib,
      Nat.choose_zero_right, tsub_zero, Function.iterate_zero_apply, f]

variable (u : A) (hu : 2*u=1) (hx : D X = C u*(1+X^2))
include hu hx

lemma D_step (n : ℕ) (hn : 1 ≤ n) :
    (2:A[X]) * D^[n+1] X = D^[n] (X*X) := by
  have eq : (2:A[X])*D X = 1 + X*X := by
    rw [hx,← mul_assoc, show (2:A[X])*C u = 1 by simpa only [map_mul,map_ofNat,map_one] using congrArg (C : A →+* A[X]) hu, one_mul, sq]
  have add (j : ℕ) (p q : A[X]) : D^[j] (p+q) = D^[j] p + D^[j] q := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply', ih, map_add]
  have z : D^[n] 1 = 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Function.iterate_succ_apply, hd 1, derivative_one, mul_zero]
    exact Function.iterate_fixed (map_zero D) m
  rw [Function.iterate_succ_apply, two_mul, ← add, ← two_mul, eq, add, z, zero_add]

lemma at_one (n : ℕ) : eval 1 (D^[n] X) = (zigzag n : A) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [show zigzag 0 = 1 by decide]; simp
    | 1 =>
      rw [show zigzag 1 = 1 by decide, Function.iterate_one,hx]
      simp only [eval_mul,eval_add,eval_one,eval_X,eval_pow,eval_C,Nat.cast_one,one_pow]
      rw [one_add_one_eq_two, mul_comm, hu]
    | n+2 =>
      have hh := congrArg (eval (1:A)) (D_step D hd u hu hx (n+1) (Nat.succ_pos _))
      rw [leibniz D hd] at hh
      simp only [eval_mul, eval_ofNat, eval_finsetSum, nsmul_eq_mul, eval_natCast] at hh
      have eq : (2:A) * eval 1 (D^[n+2] X) = 2*(zigzag (n+2) : A) := by
        change (2:A) * eval 1 (D^[n+1+1] X) = ((2:ℕ):A)*(zigzag (n+1+1) : A)
        rw [hh, ← Nat.cast_mul,
          zigzag_recurrence (Nat.succ_pos n), Nat.cast_sum]
        refine sum_congr rfl fun k hk => ?_
        have h := mem_range.mp hk
        rw [ih _ (by omega : n+1-k < n+2), ih _ (by omega : k < n+2)]
        push_cast
        ring
      calc
        _ = u*(2*eval (1:A) (D^[n+2] X)) := by
          rw [← mul_assoc, show u*2=1 by rw [mul_comm,hu], one_mul]
        _ = _ := by rw [eq, ← mul_assoc, show u*2=1 by rw [mul_comm,hu], one_mul]

end Algebra

section Prime

variable {p : ℕ} [Fact p.Prime] (D : (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X])
    (hd : ∀ g, D g = D X * derivative g)
include hd

lemma prime_product (f g : (ZMod p)[X]) :
    D^[p] (f*g) = D^[p] f*g + f*D^[p] g := by
  have hp : p.Prime := Fact.out
  rw [leibniz D hd, sum_range_succ]
  have e : (∑ k ∈ range p, p.choose k • (D^[p-k] f * D^[k] g)) = D^[p] f*g := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
    · simp
    intro k hk ne
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr (hp.dvd_choose_self ne (mem_range.mp hk))
    rw [nsmul_eq_mul, ← C_eq_natCast, z, map_zero, zero_mul]
  rw [e]
  simp

lemma prime_rule (f : (ZMod p)[X]) :
    D^[p] f = D^[p] X * derivative f := by
  have hp : p.Prime := Fact.out
  have hpos := hp.pos
  induction f using Polynomial.induction_on with
  | C a =>
    have h : D (C a) = 0 := by rw [hd, derivative_C, mul_zero]
    rw [derivative_C,mul_zero]
    have e : D^[p-1+1] (C a) = 0 := by
      rw [Function.iterate_succ_apply, h]
      exact Function.iterate_fixed (map_zero D) _
    rwa [Nat.sub_add_cancel hpos] at e
  | add a b ha hb =>
    have e (j : ℕ) : D^[j] (a+b) = D^[j] a + D^[j] b := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply', ih, map_add]
    rw [e,ha,hb,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,prime_product D hd,derivative_mul,derivative_X,ih]
    ring

lemma scalar (bound : (D X).natDegree ≤ 2) (hne : D X ≠ 0) :
    ∃ c : ZMod p, ∀ g, D^[p] g = C c * D g := by
  have hp : p.Prime := Fact.out
  have deg (n : ℕ) : (D^[n] X).natDegree ≤ n+1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hd]
      exact le_trans natDegree_mul_le (by have := natDegree_derivative_le (D^[n] X); omega)
  let Q := derivative (D^[p-1] X)
  have rep : D^[p] X = D X * Q := by
    have e : D^[p-1+1] X = D X * Q := by rw [Function.iterate_succ_apply', hd]
    rwa [Nat.sub_add_cancel hp.pos] at e
  have dq : derivative Q = 0 := by
    have h : D (D^[p] X) = D^[p] (D X) :=
      (Function.iterate_succ_apply' D p X).symm.trans (Function.iterate_succ_apply D p X)
    rw [prime_rule D hd (D X),rep,hd (D X*Q),derivative_mul] at h
    have hz : D X * (D X * derivative Q) = 0 := by linear_combination h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)).resolve_left hne
  have lt : Q.natDegree < p := by
    have h := deg (p-1)
    have e : Q.natDegree ≤ (D^[p-1] X).natDegree-1 := natDegree_derivative_le _
    have := hp.pos
    omega
  have z : Q.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    rintro (_|k) hk
    · omega
    by_cases h : Q.natDegree < k+1
    · exact coeff_eq_zero_of_natDegree_lt h
    have e := congrArg (fun f : (ZMod p)[X] => f.coeff k) dq
    change (derivative Q).coeff k = (0 : (ZMod p)[X]).coeff k at e
    rw [coeff_derivative,coeff_zero,← Nat.cast_succ] at e
    exact (mul_eq_zero.mp e).resolve_right fun eq =>
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : k+1 < p))
        ((ZMod.natCast_eq_zero_iff _ p).mp eq)
  refine ⟨Q.coeff 0,fun g => ?_⟩
  rw [prime_rule D hd,rep,← eq_C_of_natDegree_eq_zero z,hd g]
  ring

lemma mod_period (u : ZMod p) (hu : 2*u=1)
    (hx : D X = C u*(1+X^2)) :
    ∀ g, D^[Nat.lcm (p-1) 4 + 1] g = D g := by
  have hp : p.Prime := Fact.out
  have bound : (D X).natDegree ≤ 2 := by
    rw [hx]
    apply le_trans (natDegree_C_mul_le _ _)
    exact le_trans (natDegree_add_le _ _) (by simp)
  have one : eval 1 (D X) = 1 := by
    simpa [show zigzag 1 = 1 by decide] using at_one D hd u hu hx 1
  have ne : D X ≠ 0 := by intro e; rw [e,eval_zero] at one; exact zero_ne_one one
  obtain ⟨c,hc⟩ := scalar D hd bound ne
  have many (m : ℕ) (g : (ZMod p)[X]) : D^[(p-1)*m+1] g = C (c^m) * D g := by
    induction m generalizing g with
    | zero => simp
    | succ m ih =>
      rw [show (p-1)*(m+1)+1=(p-1)*m+p by
        rw [Nat.mul_succ]; have := hp.pos; omega,Function.iterate_add_apply,hc]
      have e (n : ℕ) (y : (ZMod p)[X]) : D^[n] (C c * y) = C c * D^[n] y := by
        simp only [← smul_eq_C_mul]
        induction n with
        | zero => rfl
        | succ n hn => rw [Function.iterate_succ_apply',hn,map_smul,Function.iterate_succ_apply']
      rw [e, ← Function.iterate_succ_apply,ih,pow_succ,map_mul]
      ring
  obtain ⟨m,hm⟩ := Nat.dvd_lcm_left (p-1) 4
  let d := Nat.lcm (p-1) 4
  have dx : derivative (D X) = X := by
    have e : (2:(ZMod p)[X])*C u=1 := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : ZMod p →+* (ZMod p)[X]) hu
    rw [hx,derivative_mul,derivative_C,map_add,derivative_one,sq,derivative_mul,derivative_X]
    linear_combination X * e
  have red (n : ℕ) : 1+X^2 ∣ derivative (D^[n] X) - X^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',hd,derivative_mul,dx,hx]
      convert dvd_add (dvd_mul_of_dvd_right ih X)
        (dvd_mul_of_dvd_left (dvd_mul_left (1+X^2) (C u)) (derivative (derivative (D^[n] X)))) using 1
      ring
  have mult : (1+X^2 : (ZMod p)[X]) ∣ X^d - 1 := by
    obtain ⟨r,hr⟩ := Nat.dvd_lcm_right (p-1) 4
    change _ ∣ X^Nat.lcm (p-1) 4 - 1
    rw [hr,pow_mul]
    apply dvd_trans (b := X^4 - 1)
    · exact ⟨X^2-1, by ring⟩
    simpa using sub_dvd_pow_sub_pow (X^4 : (ZMod p)[X]) 1 r
  have const : derivative (D^[d] X) = C (c^m) := by
    apply mul_left_cancel₀ ne
    rw [← hd,← Function.iterate_succ_apply' D d X,show d = (p-1)*m from hm,many,mul_comm]
  have hh := dvd_add (red d) mult
  rw [const,sub_add_sub_cancel,← map_one C,← map_sub] at hh
  have he : c^m = 1 := by
    by_contra h
    have v := natDegree_le_of_dvd hh (C_ne_zero.mpr (sub_ne_zero.mpr h))
    rw [map_one,natDegree_add_eq_right_of_natDegree_lt (by simp),natDegree_X_pow,natDegree_C] at v
    omega
  intro g
  rw [hm,many,he,map_one,one_mul]

end Prime

lemma newton {A : Type} [CommRing A] (D : A[X] →ₗ[A] A[X]) (d : ℕ)
    (x y z : A[X]) (h₀ : D^[d] x = x+y) (h₁ : D^[d] y = y+z)
    (h₂ : D^[d] z = z) (t : ℕ) :
    D^[d*t] x = x + t • y + t.choose 2 • z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,ih,← Module.End.pow_apply,
      map_add,map_add,map_nsmul,map_nsmul]
    simp only [Module.End.pow_apply,h₀,h₁,h₂,Nat.choose_succ_succ,Nat.choose_one_right,
      add_smul,one_smul,smul_add]
    abel

lemma lift {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) (hn : 3 ≤ n) :
    let d := Nat.lcm (p-1) 4
    ∃ b c : ZMod (p^3), (p:ZMod (p^3))^2*b = 0 ∧ (p:ZMod (p^3))*c = 0 ∧ ∀ t : ℕ,
      (zigzag (n+d*t) : ZMod (p^3)) = (zigzag n : ZMod (p^3)) + (t : ZMod (p^3))*b + (t.choose 2 : ZMod (p^3))*c := by
  intro d
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u := (2 : ZMod (p^3))⁻¹
  have hu : 2*u = 1 := by
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (show ¬2 ∣ p from fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).pow_right 3
    have h := (ZMod.isUnit_iff_coprime 2 (p^3)).mpr hc
    norm_num at h
    exact ZMod.mul_inv_of_unit _ h
  let φ := ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
  let D : (ZMod (p^3))[X] →ₗ[ZMod (p^3)] (ZMod (p^3))[X] :=
    (LinearMap.mulLeft _ (C u*(1+X^2))).comp derivative
  let E : (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X] :=
    (LinearMap.mulLeft _ (C (φ u)*(1+X^2))).comp derivative
  have hx : D X = C u*(1+X^2) := by
    change C u*(1+X^2)*derivative X = _
    rw [derivative_X,mul_one]
  have hy : E X = C (φ u)*(1+X^2) := by
    change C (φ u)*(1+X^2)*derivative X = _
    rw [derivative_X,mul_one]
  have hd (g) : D g = D X * derivative g := by rw [hx]; rfl
  have he (g) : E g = E X * derivative g := by rw [hy]; rfl
  have hu' : 2*φ u = 1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg φ hu
  have commute (k : ℕ) (g : (ZMod (p^3))[X]) :
      Polynomial.map φ (D^[k] g) = E^[k] (Polynomial.map φ g) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' E,hd,he,hx,hy,
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add,
        Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,← derivative_map,ih]
  let L : (ZMod (p^3))[X] →ₗ[ZMod (p^3)] (ZMod (p^3))[X] := D^(d+1) - D
  have eq (g) : L g = D^[d+1] g - D g := by simp only [L,LinearMap.sub_apply,Module.End.pow_apply]
  have div (g) : ∃ h, L g = (p : ZMod (p^3)) • h := by
    have hz : Polynomial.map φ (L g) = 0 := by
      rw [eq,Polynomial.map_sub,commute,mod_period E he _ hu' hy]
      exact sub_eq_zero.mpr (commute 1 g).symm
    simp only [smul_eq_C_mul]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have e : φ ((L g).coeff i) = 0 := by rw [← coeff_map,hz,coeff_zero]
    let a := (L g).coeff i
    have f : (a.val : ZMod p) = 0 := by rw [← map_natCast φ,ZMod.natCast_zmod_val]; exact e
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ p).mp f
    exact ⟨k,by rw [← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]⟩
  have vanish : (p:ZMod (p^3))^3 = 0 := by
    rw [← Nat.cast_pow,(ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)]
  have second (g) : ∃ v, L (L g) = (p:ZMod (p^3))^2 • v := by
    obtain ⟨h,hh⟩ := div g
    obtain ⟨v,hv⟩ := div h
    exact ⟨v,by rw [hh,map_smul,hv,smul_smul,sq]⟩
  have third (g) : L (L (L g)) = 0 := by
    obtain ⟨v,hv⟩ := second g
    obtain ⟨w,hw⟩ := div v
    rw [hv,map_smul,hw,smul_smul,← pow_succ,vanish,zero_smul]
  have jump (g) : D^[d] (D g) = D g + L g := by
    rw [eq,Function.iterate_succ_apply,add_sub_cancel]
  have swap (g) : D^[d] (D g) = D (D^[d] g) :=
    (Function.iterate_succ_apply D d g).symm.trans (Function.iterate_succ_apply' D d g)
  let g := D^[n-3] X
  let x := D (D (D g))
  let y := D (D (L g))
  let z := D (L (L g))
  have h₀ : D^[d] x = x+y := by
    unfold x y
    rw [swap,swap (D g),jump,map_add,map_add]
  have h₁ : D^[d] y = y+z := by
    unfold y z
    rw [swap,jump,map_add]
  have h₂ : D^[d] z = z := by
    unfold z
    rw [jump,third,add_zero]
  have hy' : (p:ZMod (p^3))^2 • y = 0 := by
    obtain ⟨v,hv⟩ := div g
    unfold y
    rw [hv,map_smul,map_smul,smul_smul,← pow_succ,vanish,zero_smul]
  have hz : (p:ZMod (p^3)) • z = 0 := by
    obtain ⟨v,hv⟩ := second g
    unfold z
    rw [hv,map_smul,smul_smul,← pow_succ',vanish,zero_smul]
  have ix : x = D^[n] X := by
    unfold x g
    simp only [← Function.iterate_succ_apply']
    rw [show (n-3).succ.succ.succ = n by omega]
  refine ⟨eval 1 y,eval 1 z,?_,?_,fun t => ?_⟩
  · simpa only [smul_eq_C_mul,eval_mul,eval_C,eval_zero] using congrArg (eval 1) hy'
  · simpa only [smul_eq_C_mul,eval_mul,eval_C,eval_zero] using congrArg (eval 1) hz
  have h := newton D d x y z h₀ h₁ h₂ t
  rw [ix,← Function.iterate_add_apply,add_comm] at h
  simpa only [eval_add,nsmul_eq_mul,eval_mul,eval_natCast,at_one D hd u hu hx] using
    congrArg (eval 1) h

lemma binom (t : ℕ) : 2*t.choose 2 + t = t*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

lemma digit {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {c : ZMod (p^3)} (hc : (p:ZMod (p^3))*c=0) (t k : ℕ) :
    ((t+p*k).choose 2 : ZMod (p^3))*c = (t.choose 2 : ZMod (p^3))*c := by
  have unit : IsUnit (2:ZMod (p^3)) := by
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (show ¬2 ∣ p from fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).pow_right 3
    simpa using (ZMod.isUnit_iff_coprime 2 (p^3)).mpr cop
  have e (j : ℕ) : (2:ZMod (p^3)) * ((j.choose 2 : ZMod (p^3))*c) =
      ((j:ZMod (p^3)) * j - j) * c := by
    have f := congrArg (Nat.cast : ℕ → ZMod (p^3)) (binom j)
    push_cast at f
    linear_combination c*f
  apply unit.mul_right_inj.mp
  rw [e,e]
  push_cast
  linear_combination (2*t*k + p*k^2 - k : ZMod (p^3))*hc

lemma square_test {p x : ℕ} (hp : p.Prime) :
    p^2 ∣ x ↔ (p:ZMod (p^3))*x = 0 := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,show p^3=p*p^2 by ring,
    Nat.mul_dvd_mul_iff_left hp.pos]

lemma solve_digit {p : ℕ} (hp : p.Prime) {x y : ZMod (p^3)}
    (hx : (p:ZMod (p^3))*x = 0) (hy : (p:ZMod (p^3))*y = 0) (hne : y ≠ 0) :
    ∃ k : ℕ, k < p ∧ x + (k:ZMod (p^3))*y = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have rep (z : ZMod (p^3)) (hz : (p:ZMod (p^3))*z = 0) :
      ∃ a : ℕ, z = (p:ZMod (p^3))^2 * (a:ZMod (p^3)) := by
    obtain ⟨a,ha⟩ := (square_test (x:=z.val) hp).mpr (by rwa [ZMod.natCast_zmod_val])
    exact ⟨a,by rw [← Nat.cast_pow,← Nat.cast_mul,← ha,ZMod.natCast_zmod_val]⟩
  have kill (a : ℕ) (ha : (a:ZMod p) = 0) : (p:ZMod (p^3))^2 * a = 0 := by
    rw [← Nat.cast_pow,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_succ]
    exact Nat.mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff _ p).mp ha)
  obtain ⟨a,ha⟩ := rep x hx
  obtain ⟨b,hb⟩ := rep y hy
  have nz : (b:ZMod p) ≠ 0 := fun h => hne (hb.trans (kill b h))
  let k := (-(a:ZMod p)/b).val
  refine ⟨k,ZMod.val_lt _,?_⟩
  have e : ((a+k*b:ℕ):ZMod p) = 0 := by
    push_cast
    unfold k
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ nz,add_neg_cancel]
  have f := kill _ e
  push_cast at f
  rw [ha,hb]
  linear_combination f

/-- The first three samples determine every lift. Only the linear
term sees the second base-p digit of the shift. -/
lemma expand {p d a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : d = Nat.lcm (p-1) 4)
    (ha : 3 ≤ a) (t : ℕ) :
    let E := fun i => (zigzag i : ZMod (p^3))
    let B := E (a+d) - E a
    let C := E (a+d*2) - E a - 2*B
    let F := E a + (t:ZMod (p^3))*B
    let Q := F + (t.choose 2 : ZMod (p^3))*C
    let Y := (p:ZMod (p^3))*B
    (p:ZMod (p^3))*Y = 0 ∧ (p:ZMod (p^3))*Q = (p:ZMod (p^3))*F ∧
      ∀ k : ℕ, E (a+d*(t+p*k)) = Q + (k:ZMod (p^3))*Y := by
  intro E B C F Q Y
  have f := lift hp hp2 a ha
  dsimp only at f
  rw [← hd] at f
  obtain ⟨b,c,hb,hc,h⟩ := f
  have eb : B = b := by
    have u := h 1
    simp only [mul_one,Nat.cast_one,one_mul,show Nat.choose 1 2 = 0 by decide,Nat.cast_zero,
      zero_mul,add_zero] at u
    unfold B E
    rw [u,add_sub_cancel_left]
  have ec : C = c := by
    have u := h 2
    rw [Nat.choose_self,Nat.cast_one,one_mul,Nat.cast_ofNat] at u
    unfold C E
    rw [u,eb]
    ring
  refine ⟨?_,?_,fun k => ?_⟩
  · unfold Y
    rw [eb,← mul_assoc,← sq,hb]
  · unfold Q
    rw [ec]
    linear_combination (t.choose 2 : ZMod (p^3))*hc
  · unfold Q F Y E
    rw [h,eb,ec,digit hp hp2 hc]
    push_cast
    ring

lemma low {p d a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : d = Nat.lcm (p-1) 4)
    (ha : 3 ≤ a) (t k : ℕ) :
    let E := fun i => (zigzag i : ZMod (p^3))
    let P := (p:ZMod (p^3))
    P * E (a+d*(t+p*k)) = P * (E a + (t:ZMod (p^3))*(E (a+d)-E a)) ∧
    P^2 * E (a+d*(t+p*k)) = P^2 * E a := by
  intro E P
  obtain ⟨hy,hq,h⟩ := expand hp hp2 hd ha t
  dsimp only at hy hq h
  unfold E P
  rw [h,mul_add,mul_left_comm _ (k:ZMod (p^3)),hy,mul_zero,add_zero,hq]
  refine ⟨rfl,?_⟩
  linear_combination (p:ZMod (p^3))*hq + ((t:ZMod (p^3)) + p*k)*hy

lemma screen {p d a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : d = Nat.lcm (p-1) 4)
    (ha : 3 ≤ a) (h2 : p ∣ zigzag (a+2)) (t : ℕ) :
    let E := fun i => (zigzag i : ZMod (p^3))
    let B := E (a+d) - E a
    let F := E a + (t:ZMod (p^3))*B
    let G := E (a+1) + (t:ZMod (p^3))*(E (a+1+d) - E (a+1))
    let Q := F + (t.choose 2 : ZMod (p^3))*(E (a+d*2) - E a - 2*B)
    let P := (p:ZMod (p^3))
    (∃ k : ℕ, k < p ∧ p^3 ∣ zigzag (a+(t+p*k)*d) ∧
      p^2 ∣ zigzag (a+(t+p*k)*d+1) ∧ p ∣ zigzag (a+(t+p*k)*d+2)) ↔
      P*F = 0 ∧ P*G = 0 ∧ (P*B = 0 → Q = 0) := by
  intro E B F G Q P
  have hy : P*(P*B) = 0 := (expand hp hp2 hd ha t).1
  have hq : P*Q = P*F := (expand hp hp2 hd ha t).2.1
  have h (k : ℕ) : E (a+d*(t+p*k)) = Q + (k:ZMod (p^3))*(P*B) :=
    (expand hp hp2 hd ha t).2.2 k
  have one (k : ℕ) : p^2 ∣ zigzag (a+(t+p*k)*d+1) ↔ P*G = 0 := by
    rw [mul_comm (t+p*k),add_right_comm a _ 1,square_test hp,
      (low hp hp2 hd (show 3 ≤ a+1 by omega) t k).1]
  have two (k : ℕ) : p ∣ zigzag (a+(t+p*k)*d+2) := by
    have test (x : ℕ) : p ∣ x ↔ P^2 * x = 0 := by
      unfold P
      rw [← Nat.cast_pow,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_succ,
        Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
    rw [mul_comm (t+p*k),add_right_comm a _ 2,test,
      (low hp hp2 hd (show 3 ≤ a+2 by omega) t k).2]
    exact (test _).mp h2
  have zero (k : ℕ) : p^3 ∣ zigzag (a+(t+p*k)*d) ↔ Q + (k:ZMod (p^3))*(P*B) = 0 := by
    rw [mul_comm (t+p*k),← h,← ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k,_,hk,hk',_⟩
    have e := (zero k).mp hk
    refine ⟨?_,(one k).mp hk',fun hz => ?_⟩
    · rw [← hq]
      linear_combination P*e - (k:ZMod (p^3))*hy
    · rwa [hz,mul_zero,add_zero] at e
  · rintro ⟨hf,hg,hs⟩
    by_cases hz : P*B = 0
    · exact ⟨0,hp.pos,(zero 0).mpr (by rw [hs hz,hz,mul_zero,add_zero]),(one 0).mpr hg,two 0⟩
    obtain ⟨k,hk,e⟩ := solve_digit hp (hq.trans hf) hy hz
    exact ⟨k,hk,(zero k).mpr e,(one k).mpr hg,two k⟩

/-- Regular slopes. The two affine equations modulo p² have no common root
at a triple of mod-p zeros where the first slope is nonzero modulo p². -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 →
  let d := Nat.lcm (p-1) 4
  ∀ a : ℕ, 3 ≤ a → a ≤ d →
    p ∣ zigzag a → p ∣ zigzag (a+1) → p ∣ zigzag (a+2) →
    ∀ t : ℕ, t < p →
    let E := fun i => (zigzag i : ZMod (p^3))
    let B := E (a+d) - E a
    let F := E a + (t:ZMod (p^3))*B
    let G := E (a+1) + (t:ZMod (p^3))*(E (a+1+d) - E (a+1))
    let P := (p:ZMod (p^3))
    P*B ≠ 0 → ¬ (P*F = 0 ∧ P*G = 0)

/-- Singular slopes. When the first slope vanishes modulo p²,
test the first coordinate quadratically modulo p³. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 →
  let d := Nat.lcm (p-1) 4
  ∀ a : ℕ, 3 ≤ a → a ≤ d →
    p ∣ zigzag a → p ∣ zigzag (a+1) → p ∣ zigzag (a+2) →
    ∀ t : ℕ, t < p →
    let E := fun i => (zigzag i : ZMod (p^3))
    let B := E (a+d) - E a
    let F := E a + (t:ZMod (p^3))*B
    let G := E (a+1) + (t:ZMod (p^3))*(E (a+1+d) - E (a+1))
    let Q := F + (t.choose 2 : ZMod (p^3))*(E (a+d*2) - E a - 2*B)
    let P := (p:ZMod (p^3))
    P*B = 0 → ¬ (Q = 0 ∧ P*G = 0)

lemma necessary (h : OMA.R_arxiv_2608_27058_R1.H3) : H1 ∧ H2 := by
  have miss (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (d : ℕ) (hd : d = Nat.lcm (p-1) 4)
      (a : ℕ) (ha : 3 ≤ a) (ad : a ≤ d)
      (h0 : p ∣ zigzag a) (h1 : p ∣ zigzag (a+1)) (h2 : p ∣ zigzag (a+2))
      (t : ℕ) (ht : t < p) :
    let E := fun i => (zigzag i : ZMod (p^3))
    let B := E (a+d) - E a
    let F := E a + (t:ZMod (p^3))*B
    let G := E (a+1) + (t:ZMod (p^3))*(E (a+1+d) - E (a+1))
    let Q := F + (t.choose 2 : ZMod (p^3))*(E (a+d*2) - E a - 2*B)
    let P := (p:ZMod (p^3))
    ¬ (P*F = 0 ∧ P*G = 0 ∧ (P*B = 0 → Q = 0)) := by
    intro E B F G Q P bad
    obtain ⟨k,hk,e⟩ := (screen hp hp2 hd ha h2 t).mpr bad
    subst d
    apply h p hp hp2 a (by omega) ad h0 h1 h2 (t+p*k) _ e
    have le : t+p*k+1 ≤ p^2 := by nlinarith [Nat.mul_le_mul_left p hk]
    have up := Nat.mul_le_mul_right (Nat.lcm (p-1) 4) le
    rw [Nat.add_mul,one_mul] at up
    omega
  constructor
  · intro p hp hp2 d a ha ad h0 h1 h2 t ht E B F G P ne bad
    exact miss p hp hp2 d rfl a ha ad h0 h1 h2 t ht
      ⟨bad.1,bad.2,fun e => (ne e).elim⟩
  · intro p hp hp2 d a ha ad h0 h1 h2 t ht E B F G Q P _ bad
    have eq : P*Q = P*F := (expand hp hp2 (d:=d) rfl ha t).2.1
    exact miss p hp hp2 d rfl a ha ad h0 h1 h2 t ht
      ⟨show P*F = 0 by rw [← eq,bad.1,mul_zero],bad.2,fun _ => bad.1⟩

theorem main : H1 → H2 → OMA.R_arxiv_2608_27058_R1.H3 := by
  intro regular singular p hp hp2 d a ha ad h0 h1 h2 j bound bad
  have lo : 3 ≤ a := by
    by_contra! lt
    have e : zigzag a = 1 := by
      rcases (show a = 1 ∨ a = 2 by omega) with rfl|rfl <;> decide
    exact hp.not_dvd_one (e ▸ h0)
  have hj : j < p^2 := by
    by_contra! le
    have := Nat.mul_le_mul_right d le
    omega
  have hk : j/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← sq])
  have ht := Nat.mod_lt j hp.pos
  have m := screen hp hp2 (d:=d) rfl lo h2 (j%p)
  obtain ⟨f,g,s⟩ := m.mp ⟨j/p,hk,by rw [Nat.mod_add_div]; exact bad⟩
  by_cases hz : (p:ZMod (p^3))*((zigzag (a+d):ZMod (p^3))-zigzag a) = 0
  · exact singular p hp hp2 a lo ad h0 h1 h2 _ ht hz ⟨s hz,g⟩
  · exact regular p hp hp2 a lo ad h0 h1 h2 _ ht hz ⟨f,g⟩

end OMA.R_arxiv_2608_27058_R1_H3_R2
