import OMAStatements.S_oeis_a342965

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private def cyclicPowSum {n : ℕ} (τ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, ((τ i : ℕ) + 1) ^ ((τ (finRotate n i) : ℕ) + 1)

private def pathPowSum (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) : ℕ :=
  (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
    ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
    (k + 2) ^ ((σ 0 : ℕ) + 1)

private def liftPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if h : (i : ℕ) < m then Fin.castSucc (σ ⟨i.1, h⟩) else Fin.last m
  invFun i := if h : (i : ℕ) < m then Fin.castSucc (σ.symm ⟨i.1, h⟩) else Fin.last m
  left_inv i := by
    by_cases h : (i : ℕ) < m
    · simp only [dif_pos h]
      have h2 : ((Fin.castSucc (σ ⟨i.1, h⟩) : Fin (m + 1)) : ℕ) < m := (σ ⟨i.1, h⟩).2
      simp only [dif_pos h2]
      ext
      simp
    · simp only [dif_neg h]
      have h2 : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m := by simp
      simp only [dif_neg h2]
      ext
      have hi_le : (i : ℕ) < m + 1 := i.2
      simp
      omega
  right_inv i := by
    by_cases h : (i : ℕ) < m
    · simp only [dif_pos h]
      have h2 : ((Fin.castSucc (σ.symm ⟨i.1, h⟩) : Fin (m + 1)) : ℕ) < m := (σ.symm ⟨i.1, h⟩).2
      simp only [dif_pos h2]
      ext
      simp
    · simp only [dif_neg h]
      have h2 : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m := by simp
      simp only [dif_neg h2]
      ext
      have hi_le : (i : ℕ) < m + 1 := i.2
      simp
      omega

private lemma liftPerm_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    liftPerm σ j.castSucc = (σ j).castSucc := by
  change (if h : (j.castSucc : ℕ) < m then Fin.castSucc (σ ⟨(j.castSucc : ℕ), h⟩) else Fin.last m) =
    (σ j).castSucc
  have hj : (j.castSucc : ℕ) < m := j.2
  rw [dif_pos hj]
  rfl

private lemma liftPerm_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    liftPerm σ (Fin.last m) = Fin.last m := by
  change (if h : ((Fin.last m : Fin (m + 1)) : ℕ) < m then
    Fin.castSucc (σ ⟨_, h⟩) else Fin.last m) = Fin.last m
  have hn : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < m := by simp
  rw [dif_neg hn]

private def restrictPerm {m : ℕ} (τ : Equiv.Perm (Fin (m + 1)))
    (hfix : ∀ i : Fin (m + 1), (i : ℕ) = m → (τ i : ℕ) = m) :
    Equiv.Perm (Fin m) where
  toFun j :=
    ⟨(τ j.castSucc : ℕ), by
      have hlast : τ (Fin.last m) = Fin.last m := Fin.ext (hfix (Fin.last m) rfl)
      have hlt : (τ j.castSucc : ℕ) < m + 1 := (τ j.castSucc).2
      by_contra hge
      have heq_m : (τ j.castSucc : ℕ) = m := by omega
      have hinj : j.castSucc = Fin.last m :=
        τ.injective (Fin.ext (by simp [heq_m, hlast]))
      have hval : (j : ℕ) = m := congr_arg Fin.val hinj
      exact Nat.ne_of_lt j.2 hval⟩
  invFun j :=
    ⟨(τ.symm j.castSucc : ℕ), by
      have hlast : τ (Fin.last m) = Fin.last m := Fin.ext (hfix (Fin.last m) rfl)
      have hlast_symm : τ.symm (Fin.last m) = Fin.last m := by
        rw [Equiv.symm_apply_eq]
        exact hlast.symm
      have hlt : (τ.symm j.castSucc : ℕ) < m + 1 := (τ.symm j.castSucc).2
      by_contra hge
      have heq_m : (τ.symm j.castSucc : ℕ) = m := by omega
      have hinj : j.castSucc = Fin.last m :=
        τ.symm.injective (Fin.ext (by simp [heq_m, hlast_symm]))
      have hval : (j : ℕ) = m := congr_arg Fin.val hinj
      exact Nat.ne_of_lt j.2 hval⟩
  left_inv j := by
    ext
    change (τ.symm ⟨(τ j.castSucc : ℕ), _⟩ : ℕ) = (j : ℕ)
    have heq : (⟨(τ j.castSucc : ℕ), (τ j.castSucc).2⟩ : Fin (m + 1)) = τ j.castSucc :=
      Fin.ext rfl
    rw [heq, Equiv.symm_apply_apply]
    rfl
  right_inv j := by
    ext
    change (τ ⟨(τ.symm j.castSucc : ℕ), _⟩ : ℕ) = (j : ℕ)
    have heq : (⟨(τ.symm j.castSucc : ℕ), (τ.symm j.castSucc).2⟩ : Fin (m + 1)) =
        τ.symm j.castSucc := Fin.ext rfl
    rw [heq, Equiv.apply_symm_apply]
    rfl

private lemma finRotate_castSucc_eq {m : ℕ} (j : Fin m) :
    finRotate (m + 1) j.castSucc = j.succ := by
  rw [finRotate_apply]
  ext
  simp [Fin.add_def]

private lemma finRotate_last_eq (m : ℕ) :
    finRotate (m + 1) (Fin.last m) = 0 :=
  finRotate_last

private lemma cyclicPowSum_liftPerm (k : ℕ) (σ : Equiv.Perm (Fin (k + 1))) :
    cyclicPowSum (liftPerm σ) = pathPowSum k σ := by
  unfold cyclicPowSum pathPowSum
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 :
      ∑ t : Fin k,
        ((liftPerm σ t.castSucc.castSucc : ℕ) + 1) ^
          ((liftPerm σ (finRotate (k + 1 + 1) t.castSucc.castSucc) : ℕ) + 1) =
      ∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [liftPerm_castSucc, finRotate_castSucc_eq]
    have hsucc : t.castSucc.succ = t.succ.castSucc := by ext; rfl
    rw [hsucc, liftPerm_castSucc]
    rfl
  have h2 :
      ((liftPerm σ (Fin.last k).castSucc : ℕ) + 1) ^
        ((liftPerm σ (finRotate (k + 1 + 1) (Fin.last k).castSucc) : ℕ) + 1) =
      ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) := by
    rw [liftPerm_castSucc, finRotate_castSucc_eq]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    rw [hlast, liftPerm_last]
    rfl
  have h3 :
      ((liftPerm σ (Fin.last (k + 1)) : ℕ) + 1) ^
        ((liftPerm σ (finRotate (k + 1 + 1) (Fin.last (k + 1))) : ℕ) + 1) =
      (k + 2) ^ ((σ 0 : ℕ) + 1) := by
    rw [liftPerm_last, finRotate_last_eq]
    have h0 : (0 : Fin (k + 1 + 1)) = (0 : Fin (k + 1)).castSucc := by ext; rfl
    rw [h0, liftPerm_castSucc]
    rfl
  rw [h1, h2, h3]

private lemma cyclicPowSum_restrictPerm (k : ℕ) (τ : Equiv.Perm (Fin (k + 2)))
    (hfix : ∀ i : Fin (k + 2), (i : ℕ) = k + 1 → (τ i : ℕ) = k + 1) :
    pathPowSum k (restrictPerm τ hfix) = cyclicPowSum τ := by
  rw [← cyclicPowSum_liftPerm]
  have heq : liftPerm (restrictPerm τ hfix) = τ := by
    ext i
    by_cases hi : (i : ℕ) < k + 1
    · have hij : i = (⟨i.1, hi⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
      rw [hij, liftPerm_castSucc]
      rfl
    · have hi_last : i = Fin.last (k + 1) := by
        ext
        have := i.2
        simp
        omega
      rw [hi_last, liftPerm_last]
      simp [Fin.last]
      exact (hfix (Fin.last (k + 1)) rfl).symm
  rw [heq]

private lemma pow_succ_mod_two (a b : ℕ) : (a ^ (b + 1)) % 2 = a % 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h0 | h1
    · rw [h0]
    · rw [h1]

private lemma sum_fin_succ_mod_two :
    ∀ n : ℕ, (∑ i : Fin n, (((i : ℕ) + 1) % 2)) % 2 = ((n + 1) / 2) % 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.add_mod]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    omega

private lemma cyclicPowSum_mod_two {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    cyclicPowSum τ % 2 = ((n + 1) / 2) % 2 := by
  unfold cyclicPowSum
  have hmod :
      (∑ i : Fin n, ((τ i : ℕ) + 1) ^ ((τ (finRotate n i) : ℕ) + 1)) % 2 =
      (∑ i : Fin n, (((τ i : ℕ) + 1) % 2)) % 2 := by
    rw [Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact pow_succ_mod_two ((τ i : ℕ) + 1) (τ (finRotate n i) : ℕ)
  rw [hmod]
  have hbij :
      ∑ i : Fin n, (((τ i : ℕ) + 1) % 2) =
      ∑ i : Fin n, (((i : ℕ) + 1) % 2) :=
    Equiv.sum_comp τ (fun x : Fin n => (((x : ℕ) + 1) % 2))
  rw [hbij, sum_fin_succ_mod_two]

private lemma isSquare_even_or_odd {S : ℕ} (hsq : IsSquare S) :
    (S % 2 = 0 → ∃ r : ℕ, S = 4 * (r * r)) ∧
    (S % 2 = 1 → ∃ r : ℕ, S = (2 * r + 1) * (2 * r + 1)) := by
  obtain ⟨m, rfl⟩ := hsq
  refine ⟨?_, ?_⟩
  · intro hev
    have hm_ev : m % 2 = 0 := by
      rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h0 | h1
      · exact h0
      · rw [Nat.mul_mod, h1] at hev; omega
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
    exact ⟨r, by ring⟩
  · intro hodd
    have hm_odd : m % 2 = 1 := by
      rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h0 | h1
      · rw [Nat.mul_mod, h0] at hodd; omega
      · exact h1
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
    exact ⟨r, rfl⟩

private def mkPerm {m : ℕ} (f g : Fin m → Fin m)
    (hl : ∀ x : Fin m, g (f x) = x) (hr : ∀ x : Fin m, f (g x) = x) :
    Equiv.Perm (Fin m) :=
  ⟨f, g, hl, hr⟩

private lemma witness_from_path {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) {r : ℕ}
    (hsq : pathPowSum k σ = r * r) :
    ∃ τ : Equiv.Perm (Fin (k + 2)),
      (∀ i : Fin (k + 2), (i : ℕ) = (k + 2) - 1 → (τ i : ℕ) = (k + 2) - 1) ∧
      IsSquare (cyclicPowSum τ) := by
  refine ⟨liftPerm σ, ?_, ⟨r, ?_⟩⟩
  · intro i hi
    have hi_last : i = Fin.last (k + 1) := by
      ext
      simp
      omega
    rw [hi_last, liftPerm_last]
    simp
  · rw [cyclicPowSum_liftPerm, hsq]

private lemma small_cases_le_11 {n : ℕ} (hngt : 3 < n) (hnle : n ≤ 11) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ i : Fin n, (i : ℕ) = n - 1 → (τ i : ℕ) = n - 1) ∧
      IsSquare (cyclicPowSum τ) := by
  interval_cases n
  · exact witness_from_path (k := 2)
      (mkPerm ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)) (r := 10) (by decide)
  · exact witness_from_path (k := 3)
      (mkPerm ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)) (r := 17) (by decide)
  · exact witness_from_path (k := 4)
      (mkPerm ![0, 4, 1, 3, 2] ![0, 2, 4, 3, 1] (by decide) (by decide)) (r := 29) (by decide)
  · exact witness_from_path (k := 5)
      (mkPerm ![0, 5, 3, 2, 4, 1] ![0, 5, 3, 2, 4, 1] (by decide) (by decide)) (r := 42) (by decide)
  · exact witness_from_path (k := 6)
      (mkPerm ![1, 0, 6, 2, 5, 4, 3] ![1, 0, 3, 6, 5, 4, 2] (by decide) (by decide)) (r := 274) (by decide)
  · exact witness_from_path (k := 7)
      (mkPerm ![0, 6, 4, 3, 5, 1, 7, 2] ![0, 5, 7, 3, 2, 4, 1, 6] (by decide) (by decide))
      (r := 205) (by decide)
  · exact witness_from_path (k := 8)
      (mkPerm ![0, 2, 8, 4, 5, 6, 7, 1, 3] ![0, 7, 1, 8, 3, 4, 5, 6, 2] (by decide) (by decide))
      (r := 2681) (by decide)
  · exact witness_from_path (k := 9)
      (mkPerm ![0, 2, 1, 9, 4, 6, 7, 5, 8, 3] ![0, 2, 1, 9, 4, 7, 5, 6, 8, 3] (by decide) (by decide))
      (r := 4526) (by decide)

private lemma main_from_hyps
    (h1 : ∀ k : ℕ, 10 ≤ k → (k % 4 = 1 ∨ k % 4 = 2) →
      ∃ (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ),
        (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
          ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
          (k + 2) ^ ((σ 0 : ℕ) + 1) = 4 * (r * r))
    (h2 : ∀ k : ℕ, 10 ≤ k → (k % 4 = 0 ∨ k % 4 = 3) →
      ∃ (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ),
        (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
          ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
          (k + 2) ^ ((σ 0 : ℕ) + 1) = (2 * r + 1) * (2 * r + 1)) :
    type_of% @OMA.S_oeis_a342965.main := by
  intro n hngt
  change ∃ τ : Equiv.Perm (Fin n),
    (∀ i : Fin n, (i : ℕ) = n - 1 → (τ i : ℕ) = n - 1) ∧ IsSquare (cyclicPowSum τ)
  by_cases hnle : n ≤ 11
  · exact small_cases_le_11 hngt hnle
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hk10 : 10 ≤ k := by omega
    rcases (show (k % 4 = 1 ∨ k % 4 = 2) ∨ (k % 4 = 0 ∨ k % 4 = 3) by omega) with h12 | h03
    · obtain ⟨σ, r, heq⟩ := h1 k hk10 h12
      exact witness_from_path σ (r := 2 * r) (by unfold pathPowSum; rw [heq]; ring)
    · obtain ⟨σ, r, heq⟩ := h2 k hk10 h03
      exact witness_from_path σ (r := 2 * r + 1) heq

namespace OMA.R_oeis_a342965_R1

/-- Unconstrained path-power-sum even-square representation 4r^2 for k ≥ 10 with k ≡ 1, 2 (mod 4) (n = k + 2 ≡ 3, 0 mod 4). -/
def H1 : Prop :=
  ∀ k : ℕ, 10 ≤ k → (k % 4 = 1 ∨ k % 4 = 2) →
    ∃ (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ),
      (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
        ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
        (k + 2) ^ ((σ 0 : ℕ) + 1) = 4 * (r * r)

/-- Unconstrained path-power-sum odd-square representation (2r + 1)^2 for k ≥ 10 with k ≡ 0, 3 (mod 4) (n = k + 2 ≡ 2, 1 mod 4). -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ≤ k → (k % 4 = 0 ∨ k % 4 = 3) →
    ∃ (σ : Equiv.Perm (Fin (k + 1))) (r : ℕ),
      (∑ t : Fin k, ((σ t.castSucc : ℕ) + 1) ^ ((σ t.succ : ℕ) + 1)) +
        ((σ (Fin.last k) : ℕ) + 1) ^ (k + 2) +
        (k + 2) ^ ((σ 0 : ℕ) + 1) = (2 * r + 1) * (2 * r + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342965.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a342965.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro k hk10 h12
    obtain ⟨τ, hfix, hsq⟩ := hmain (k + 2) (by omega)
    have hfix' : ∀ i : Fin (k + 2), (i : ℕ) = k + 1 → (τ i : ℕ) = k + 1 := hfix
    let σ := restrictPerm τ hfix'
    have hpath : pathPowSum k σ = cyclicPowSum τ := cyclicPowSum_restrictPerm k τ hfix'
    have hpar : cyclicPowSum τ % 2 = 0 := by
      rw [cyclicPowSum_mod_two]
      omega
    obtain ⟨r, hr⟩ := (isSquare_even_or_odd hsq).1 hpar
    exact ⟨σ, r, hpath.trans hr⟩
  · intro k hk10 h03
    obtain ⟨τ, hfix, hsq⟩ := hmain (k + 2) (by omega)
    have hfix' : ∀ i : Fin (k + 2), (i : ℕ) = k + 1 → (τ i : ℕ) = k + 1 := hfix
    let σ := restrictPerm τ hfix'
    have hpath : pathPowSum k σ = cyclicPowSum τ := cyclicPowSum_restrictPerm k τ hfix'
    have hpar : cyclicPowSum τ % 2 = 1 := by
      rw [cyclicPowSum_mod_two]
      omega
    obtain ⟨r, hr⟩ := (isSquare_even_or_odd hsq).2 hpar
    exact ⟨σ, r, hpath.trans hr⟩

end OMA.R_oeis_a342965_R1
