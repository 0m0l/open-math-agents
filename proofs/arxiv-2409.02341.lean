import OMAStatements.S_arxiv_2409_02341
import Mathlib

open OMA.S_arxiv_2409_02341

private lemma rootWt_basisVec (n : ℕ) (i : Fin n) :
    rootWt n (basisVec n i) = 2 * ((n : ℤ) - (i.1 : ℤ)) + 1 := by
  simp [rootWt, basisVec]

private lemma weightSum_basisVec (n : ℕ) (i : Fin n) :
    weightSum n (basisVec n i) = 1 := by
  simp [weightSum, basisVec]

private lemma mem_posRootsA_iff (n : ℕ) (α : Fin n → ℤ) :
    α ∈ posRootsA n ↔ ∃ i j : Fin n, i < j ∧ α = basisVec n i - basisVec n j := by
  simp [posRootsA, eq_comm]

private lemma mem_posRootsCNonA_iff (n : ℕ) (α : Fin n → ℤ) :
    α ∈ posRootsCNonA n ↔
      (∃ i j : Fin n, i < j ∧ α = basisVec n i + basisVec n j) ∨
      (∃ i : Fin n, α = (2 : ℤ) • basisVec n i) := by
  simp [posRootsCNonA, eq_comm]

private lemma mem_posRootsDNonA_iff (n : ℕ) (α : Fin n → ℤ) :
    α ∈ posRootsDNonA n ↔ ∃ i j : Fin n, i < j ∧ α = basisVec n i + basisVec n j := by
  simp [posRootsDNonA, eq_comm]

private lemma mem_posRootsBNonA_iff (n : ℕ) (α : Fin n → ℤ) :
    α ∈ posRootsBNonA n ↔
      (∃ i j : Fin n, i < j ∧ α = basisVec n i + basisVec n j) ∨
      (∃ i : Fin n, α = basisVec n i) := by
  simp [posRootsBNonA, eq_comm]

private lemma rootWt_pos_of_posRootsA {n : ℕ} {α : Fin n → ℤ} (h : α ∈ posRootsA n) :
    1 ≤ rootWt n α := by
  obtain ⟨i, j, hij, rfl⟩ := (mem_posRootsA_iff n α).mp h
  rw [map_sub, rootWt_basisVec, rootWt_basisVec]
  have : (i.1 : ℤ) < (j.1 : ℤ) := by exact_mod_cast hij
  omega

private lemma rootWt_pos_of_posRootsCNonA {n : ℕ} {α : Fin n → ℤ} (h : α ∈ posRootsCNonA n) :
    1 ≤ rootWt n α := by
  rcases (mem_posRootsCNonA_iff n α).mp h with ⟨i, j, _, rfl⟩ | ⟨i, rfl⟩
  · rw [map_add, rootWt_basisVec, rootWt_basisVec]
    have hi : (i.1 : ℤ) < n := by exact_mod_cast i.2
    have hj : (j.1 : ℤ) < n := by exact_mod_cast j.2
    omega
  · rw [map_zsmul, rootWt_basisVec]
    have hi : (i.1 : ℤ) < n := by exact_mod_cast i.2
    simp only [smul_eq_mul]
    omega

private lemma rootWt_pos_of_posRootsDNonA {n : ℕ} {α : Fin n → ℤ} (h : α ∈ posRootsDNonA n) :
    1 ≤ rootWt n α := by
  obtain ⟨i, j, _, rfl⟩ := (mem_posRootsDNonA_iff n α).mp h
  rw [map_add, rootWt_basisVec, rootWt_basisVec]
  have hi : (i.1 : ℤ) < n := by exact_mod_cast i.2
  have hj : (j.1 : ℤ) < n := by exact_mod_cast j.2
  omega

private lemma rootWt_pos_of_posRootsBNonA {n : ℕ} {α : Fin n → ℤ} (h : α ∈ posRootsBNonA n) :
    1 ≤ rootWt n α := by
  rcases (mem_posRootsBNonA_iff n α).mp h with ⟨i, j, _, rfl⟩ | ⟨i, rfl⟩
  · rw [map_add, rootWt_basisVec, rootWt_basisVec]
    have hi : (i.1 : ℤ) < n := by exact_mod_cast i.2
    have hj : (j.1 : ℤ) < n := by exact_mod_cast j.2
    omega
  · rw [rootWt_basisVec]
    have hi : (i.1 : ℤ) < n := by exact_mod_cast i.2
    omega

private lemma weightSum_posRootsA {n : ℕ} {α : Fin n → ℤ} (h : α ∈ posRootsA n) :
    weightSum n α = 0 := by
  obtain ⟨i, j, _, rfl⟩ := (mem_posRootsA_iff n α).mp h
  rw [map_sub, weightSum_basisVec, weightSum_basisVec, sub_self]

private lemma weightSum_posRootsCNonA {n : ℕ} {α : Fin n → ℤ} (h : α ∈ posRootsCNonA n) :
    weightSum n α = 2 := by
  rcases (mem_posRootsCNonA_iff n α).mp h with ⟨i, j, _, rfl⟩ | ⟨i, rfl⟩
  · rw [map_add, weightSum_basisVec, weightSum_basisVec]; norm_num
  · rw [map_zsmul, weightSum_basisVec]; norm_num

private lemma weightSum_posRootsDNonA {n : ℕ} {α : Fin n → ℤ} (h : α ∈ posRootsDNonA n) :
    weightSum n α = 2 := by
  obtain ⟨i, j, _, rfl⟩ := (mem_posRootsDNonA_iff n α).mp h
  rw [map_add, weightSum_basisVec, weightSum_basisVec]; norm_num

private lemma posRootsA_disjoint_CNonA {n : ℕ} {α : Fin n → ℤ}
    (h1 : α ∈ posRootsA n) (h2 : α ∈ posRootsCNonA n) : False := by
  have := weightSum_posRootsA h1
  have := weightSum_posRootsCNonA h2
  omega

private lemma posRootsA_disjoint_DNonA {n : ℕ} {α : Fin n → ℤ}
    (h1 : α ∈ posRootsA n) (h2 : α ∈ posRootsDNonA n) : False := by
  have := weightSum_posRootsA h1
  have := weightSum_posRootsDNonA h2
  omega

private lemma kostantAux_zero_of_wt_neg {n : ℕ} {L : (Fin n → ℤ) → ℕ} :
    ∀ (fuel : ℕ) (rs : List (Fin n → ℤ)) (β : Fin n → ℤ),
      (∀ α ∈ rs, 1 ≤ rootWt n α) →
      rootWt n β < 0 →
      kostantAux n L fuel rs β = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rs β _ hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h, map_zero] at hβ; omega
      simp [kostantAux, hne]
    | cons _ _ => rfl
  | succ fuel ih =>
    intro rs β hpos hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h, map_zero] at hβ; omega
      simp [kostantAux, hne]
    | cons α rs =>
      dsimp only [kostantAux]
      have hα := hpos α List.mem_cons_self
      have h1 := ih rs β (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) hβ
      have h2 := ih (α :: rs) (β - α) hpos (by rw [map_sub]; omega)
      simp [h1, h2]

private lemma kostantAux_zero_of_func_neg {n : ℕ} {L : (Fin n → ℤ) → ℕ}
    {s : (Fin n → ℤ) →+ ℤ} :
    ∀ (fuel : ℕ) (rs : List (Fin n → ℤ)) (β : Fin n → ℤ),
      (∀ α ∈ rs, 0 ≤ s α) →
      s β < 0 →
      kostantAux n L fuel rs β = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rs β _ hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h, map_zero] at hβ; omega
      simp [kostantAux, hne]
    | cons _ _ => rfl
  | succ fuel ih =>
    intro rs β hnn hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h, map_zero] at hβ; omega
      simp [kostantAux, hne]
    | cons α rs =>
      dsimp only [kostantAux]
      have hα := hnn α List.mem_cons_self
      have h1 := ih rs β (fun r hr => hnn r (List.mem_cons_of_mem _ hr)) hβ
      have h2 := ih (α :: rs) (β - α) hnn (by rw [map_sub]; omega)
      simp [h1, h2]

private lemma kostantAux_fuel_eq {n : ℕ} {L : (Fin n → ℤ) → ℕ} :
    ∀ (f₁ : ℕ) (rs : List (Fin n → ℤ)) (β : Fin n → ℤ),
      (∀ α ∈ rs, 1 ≤ rootWt n α) →
      rootWt n β + (rs.length : ℤ) < (f₁ : ℤ) →
      ∀ (f₂ : ℕ), f₁ ≤ f₂ →
      kostantAux n L f₂ rs β = kostantAux n L f₁ rs β := by
  intro f₁
  induction f₁ with
  | zero =>
    intro rs β hpos hlt f₂ _
    have hneg : rootWt n β < 0 := by omega
    rw [kostantAux_zero_of_wt_neg f₂ rs β hpos hneg,
        kostantAux_zero_of_wt_neg 0 rs β hpos hneg]
  | succ f₁ ih =>
    intro rs β hpos hlt f₂ hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    cases k with
    | zero => rfl
    | succ k =>
      cases rs with
      | nil => rfl
      | cons α rs =>
        have hα := hpos α List.mem_cons_self
        have hstep : kostantAux n L (f₁ + 1 + (k + 1)) (α :: rs) β =
            kostantAux n L (f₁ + (k + 1)) rs β +
              Polynomial.X ^ L α * kostantAux n L (f₁ + (k + 1)) (α :: rs) (β - α) := by
          rw [show f₁ + 1 + (k + 1) = (f₁ + (k + 1)) + 1 by omega]; rfl
        rw [hstep]
        have htail : kostantAux n L (f₁ + (k + 1)) rs β = kostantAux n L f₁ rs β :=
          ih rs β (fun r hr => hpos r (List.mem_cons_of_mem _ hr))
            (by simp only [List.length_cons] at hlt; omega)
            (f₁ + (k + 1)) (by omega)
        have hrec : kostantAux n L (f₁ + (k + 1)) (α :: rs) (β - α) =
            kostantAux n L f₁ (α :: rs) (β - α) :=
          ih (α :: rs) (β - α) hpos
            (by rw [map_sub]; omega)
            (f₁ + (k + 1)) (by omega)
        rw [htail, hrec]; rfl

private lemma kostant_cons_eq {n : ℕ} (L : (Fin n → ℤ) → ℕ)
    (α : Fin n → ℤ) (rs : List (Fin n → ℤ)) (β : Fin n → ℤ)
    (hpos : ∀ r ∈ α :: rs, 1 ≤ rootWt n r) :
    kostant n L (α :: rs) β - Polynomial.X ^ L α * kostant n L (α :: rs) (β - α) =
      kostant n L rs β := by
  dsimp only [kostant]
  have hα : 1 ≤ rootWt n α := hpos α List.mem_cons_self
  have hfuel : ((rootWt n β).toNat + (α :: rs).length + 1) =
      ((rootWt n β).toNat + (α :: rs).length) + 1 := rfl
  rw [hfuel]
  have hstep : kostantAux n L (((rootWt n β).toNat + (α :: rs).length) + 1) (α :: rs) β =
      kostantAux n L ((rootWt n β).toNat + (α :: rs).length) rs β +
        Polynomial.X ^ L α *
          kostantAux n L ((rootWt n β).toNat + (α :: rs).length) (α :: rs) (β - α) := rfl
  rw [hstep]
  have h1 : kostantAux n L ((rootWt n β).toNat + (α :: rs).length) rs β =
      kostantAux n L ((rootWt n β).toNat + rs.length + 1) rs β := by
    simp only [List.length_cons, Nat.add_assoc]
  have h2 : kostantAux n L ((rootWt n β).toNat + (α :: rs).length) (α :: rs) (β - α) =
      kostantAux n L ((rootWt n (β - α)).toNat + (α :: rs).length + 1) (α :: rs) (β - α) := by
    by_cases hneg : rootWt n (β - α) < 0
    · rw [kostantAux_zero_of_wt_neg _ _ _ hpos hneg, kostantAux_zero_of_wt_neg _ _ _ hpos hneg]
    · have hlt : rootWt n (β - α) + ((α :: rs).length : ℤ) <
          (((rootWt n (β - α)).toNat + (α :: rs).length + 1 : ℕ) : ℤ) := by omega
      have hle : (rootWt n (β - α)).toNat + (α :: rs).length + 1 ≤
          (rootWt n β).toNat + (α :: rs).length := by
        rw [map_sub] at hneg ⊢; omega
      exact kostantAux_fuel_eq _ (α :: rs) (β - α) hpos hlt _ hle
  rw [h1, h2, add_sub_cancel_right]

private lemma kostantAux_scale {n : ℕ} (L₁ L₂ : (Fin n → ℤ) → ℕ)
    (rs : List (Fin n → ℤ))
    (hsum : ∀ α ∈ rs, weightSum n α = 0 ∨ weightSum n α = 2)
    (hL : ∀ α ∈ rs, (L₂ α : ℤ) = (L₁ α : ℤ) + weightSum n α / 2) :
    ∀ (fuel : ℕ) (β : Fin n → ℤ),
      kostantAux n L₂ fuel rs β =
        if 2 ∣ weightSum n β ∧ 0 ≤ weightSum n β then
          Polynomial.X ^ (weightSum n β / 2).toNat * kostantAux n L₁ fuel rs β
        else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro β
    cases rs with
    | nil =>
      by_cases hβ : β = 0
      · subst hβ; simp [kostantAux]
      · simp [kostantAux, hβ]
    | cons _ _ => simp [kostantAux]
  | succ fuel ih =>
    intro β
    cases rs with
    | nil =>
      by_cases hβ : β = 0
      · subst hβ; simp [kostantAux]
      · simp [kostantAux, hβ]
    | cons α rs =>
      dsimp only [kostantAux]
      have hsum_tail : ∀ r ∈ rs, weightSum n r = 0 ∨ weightSum n r = 2 :=
        fun r hr => hsum r (List.mem_cons_of_mem _ hr)
      have hL_tail : ∀ r ∈ rs, (L₂ r : ℤ) = (L₁ r : ℤ) + weightSum n r / 2 :=
        fun r hr => hL r (List.mem_cons_of_mem _ hr)
      have h1 := kostantAux_scale L₁ L₂ rs hsum_tail hL_tail fuel β
      have h2 := ih (β - α)
      have hα_sum := hsum α List.mem_cons_self
      have hα_L := hL α List.mem_cons_self
      have hnn : ∀ r ∈ α :: rs, 0 ≤ weightSum n r := by
        intro r hr; rcases hsum r hr with h | h <;> omega
      rw [h1, h2]
      by_cases hc : 2 ∣ weightSum n β ∧ 0 ≤ weightSum n β
      · rw [if_pos hc, if_pos hc, mul_add]
        congr 1
        by_cases hsub : 0 ≤ weightSum n (β - α)
        · have hsub_div : 2 ∣ weightSum n (β - α) := by
            rw [map_sub]; rcases hα_sum with h | h <;> rcases hc.1 with ⟨k, hk⟩
            · exact ⟨k, by omega⟩
            · exact ⟨k - 1, by omega⟩
          rw [if_pos ⟨hsub_div, hsub⟩, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
          congr 2
          rw [map_sub] at hsub ⊢
          rcases hα_sum with h | h <;> omega
        · have hzero : kostantAux n L₁ fuel (α :: rs) (β - α) = 0 :=
            kostantAux_zero_of_func_neg fuel (α :: rs) (β - α) hnn (by omega)
          rw [if_neg (fun h => hsub h.2), hzero, mul_zero, mul_zero, mul_zero]
      · rw [if_neg hc, if_neg hc]
        have hnot : ¬ (2 ∣ weightSum n (β - α) ∧ 0 ≤ weightSum n (β - α)) := by
          intro ⟨hd, hge⟩
          apply hc
          rw [map_sub] at hd hge
          rcases hα_sum with h | h
          · exact ⟨by simpa [h] using hd, by omega⟩
          · rcases hd with ⟨k, hk⟩
            exact ⟨⟨k + 1, by omega⟩, by omega⟩
        rw [if_neg hnot, mul_zero, add_zero]

private lemma weightSum_perm (n : ℕ) (w : Equiv.Perm (Fin n)) (v : Fin n → ℤ) :
    weightSum n (fun i => v (w i)) = weightSum n v := by
  dsimp only [weightSum]
  exact Equiv.sum_comp w v

private lemma root_pos_all (n : ℕ) (rs : List (Fin n → ℤ))
    (h : rs = posRootsC n ∨ rs = posRootsD n ∨ rs = posRootsB n) :
    ∀ α ∈ rs, 1 ≤ rootWt n α := by
  intro α hα
  rcases h with rfl | rfl | rfl
  · rcases List.mem_append.mp hα with ha | hc
    · exact rootWt_pos_of_posRootsA ha
    · exact rootWt_pos_of_posRootsCNonA hc
  · rcases List.mem_append.mp hα with ha | hd
    · exact rootWt_pos_of_posRootsA ha
    · exact rootWt_pos_of_posRootsDNonA hd
  · rcases List.mem_append.mp hα with ha | hb
    · exact rootWt_pos_of_posRootsA ha
    · exact rootWt_pos_of_posRootsBNonA hb

private lemma phiAut_single (n : ℕ) (v : Fin n → ℤ) :
    phiAut n (AddMonoidAlgebra.single v 1) =
      AddMonoidAlgebra.single v (LaurentPolynomial.T (weightSum n v)) := by
  change AddMonoidAlgebra.lift (LaurentPolynomial ℤ) _ (Fin n → ℤ) _
    (AddMonoidAlgebra.single v 1) = _
  simp [AddMonoidAlgebra.lift_single]

private lemma stableKL_shift_inv (n : ℕ) (rs : List (Fin n → ℤ)) (ρ : Fin n → ℤ)
    (L : (Fin n → ℤ) → ℕ) (lam mu : Fin n → ℤ) (k : ℤ) :
    stableKL n rs ρ L (fun i => lam i + k) (fun i => mu i + k) =
      stableKL n rs ρ L lam mu := by
  dsimp only [stableKL]
  congr 1; funext w
  congr 2; funext i; ring

private lemma stableKL_scale (n : ℕ) (rs : List (Fin n → ℤ)) (ρ : Fin n → ℤ)
    (hsum : ∀ α ∈ rs, weightSum n α = 0 ∨ weightSum n α = 2)
    (hL : ∀ α ∈ rs, (weightConst n α : ℤ) = (weightLA n α : ℤ) + weightSum n α / 2)
    (lam mu : Fin n → ℤ) :
    if 2 ∣ (weightSum n lam - weightSum n mu) ∧ 0 ≤ weightSum n lam - weightSum n mu then
      stableKL n rs ρ (weightConst n) lam mu =
        Polynomial.X ^ ((weightSum n lam - weightSum n mu) / 2).toNat *
          stableKL n rs ρ (weightLA n) lam mu
    else
      stableKL n rs ρ (weightConst n) lam mu = 0 ∧
      stableKL n rs ρ (weightLA n) lam mu = 0 := by
  have hwt_eq : ∀ w : Equiv.Perm (Fin n),
      weightSum n (fun i => lam (w i) + ρ (w i) - mu i - ρ i) =
        weightSum n lam - weightSum n mu := by
    intro w
    change ∑ i : Fin n, (lam (w i) + ρ (w i) - mu i - ρ i) =
      (∑ i : Fin n, lam i) - (∑ i : Fin n, mu i)
    have h1 : ∑ i : Fin n, (lam (w i) + ρ (w i) - mu i - ρ i) =
        (∑ i : Fin n, lam (w i)) + (∑ i : Fin n, ρ (w i)) -
        (∑ i : Fin n, mu i) - (∑ i : Fin n, ρ i) := by
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1, Equiv.sum_comp w lam, Equiv.sum_comp w ρ]
    ring
  split_ifs with hc
  · dsimp only [stableKL]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [kostant]
    rw [kostantAux_scale (weightLA n) (weightConst n) rs hsum hL _ _, hwt_eq w, if_pos hc]
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring
  · constructor
    · dsimp only [stableKL]
      apply Finset.sum_eq_zero
      intro w _
      dsimp only [kostant]
      rw [kostantAux_scale (weightLA n) (weightConst n) rs hsum hL _ _, hwt_eq w, if_neg hc,
          smul_zero]
    · dsimp only [stableKL]
      apply Finset.sum_eq_zero
      intro w _
      dsimp only [kostant]
      have hbad : 2 ∣ weightSum n lam - weightSum n mu → weightSum n lam - weightSum n mu < 0 := by
        intro hd; by_contra hge; exact hc ⟨hd, by omega⟩
      by_cases hd : 2 ∣ weightSum n lam - weightSum n mu
      · have hnn : ∀ r ∈ rs, 0 ≤ weightSum n r := by
          intro r hr; rcases hsum r hr with h | h <;> omega
        rw [kostantAux_zero_of_func_neg _ rs _ hnn (by rw [hwt_eq w]; exact hbad hd), smul_zero]
      · -- Odd weight sum: cannot be written as sum of elements of weightSum 0 or 2!
        have hodd : ∀ (fuel : ℕ) (rs' : List (Fin n → ℤ)) (β : Fin n → ℤ),
            (∀ r ∈ rs', 2 ∣ weightSum n r) →
            ¬ 2 ∣ weightSum n β →
            kostantAux n (weightLA n) fuel rs' β = 0 := by
          intro fuel
          induction fuel with
          | zero =>
            intro rs' β _ hnb
            cases rs' with
            | nil =>
              have hne : β ≠ 0 := by intro h; apply hnb; rw [h, map_zero]; exact dvd_zero 2
              simp [kostantAux, hne]
            | cons _ _ => rfl
          | succ fuel ih =>
            intro rs' β hev hnb
            cases rs' with
            | nil =>
              have hne : β ≠ 0 := by intro h; apply hnb; rw [h, map_zero]; exact dvd_zero 2
              simp [kostantAux, hne]
            | cons α rs' =>
              dsimp only [kostantAux]
              have h1 := ih rs' β (fun r hr => hev r (List.mem_cons_of_mem _ hr)) hnb
              have hα : 2 ∣ weightSum n α := hev α List.mem_cons_self
              have hnb' : ¬ 2 ∣ weightSum n (β - α) := by
                intro hsub; apply hnb; rw [map_sub] at hsub
                rcases hα with ⟨a, ha⟩; rcases hsub with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
              have h2 := ih (α :: rs') (β - α) hev hnb'
              simp [h1, h2]
        have hev : ∀ r ∈ rs, 2 ∣ weightSum n r := by
          intro r hr; rcases hsum r hr with h | h <;> rw [h] <;> norm_num
        rw [hodd _ rs _ hev (by rw [hwt_eq w]; exact hd), smul_zero]

private lemma perm_fin2_eq (w : Equiv.Perm (Fin 2)) : w = 1 ∨ w = Equiv.swap 0 1 := by
  have h0 : w 0 = 0 ∨ w 0 = 1 := by
    have := (w 0).2
    by_cases hz : (w 0).1 = 0
    · exact Or.inl (Fin.ext hz)
    · exact Or.inr (Fin.ext (by omega))
  rcases h0 with h0 | h0
  · left
    ext i; fin_cases i
    · simp [h0]
    · have h1 : (w 1).1 ≠ 0 := fun h => by
        have := w.injective ((Fin.ext h).trans h0.symm); exact absurd this (by decide)
      have := (w 1).2
      change (w 1).1 = 1; omega
  · right
    ext i; fin_cases i
    · simp [h0]
    · have h1 : (w 1).1 ≠ 1 := fun h => by
        have := w.injective ((Fin.ext h).trans h0.symm); exact absurd this (by decide)
      have := (w 1).2
      change (w 1).1 = 0; omega

private lemma kostantAux_zero_of_first_neg {L : (Fin 2 → ℤ) → ℕ} :
    ∀ (fuel : ℕ) (rs : List (Fin 2 → ℤ)) (β : Fin 2 → ℤ),
      (∀ α ∈ rs, 0 ≤ α 0) →
      β 0 < 0 →
      kostantAux 2 L fuel rs β = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rs β _ hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h] at hβ; simp at hβ
      simp [kostantAux, hne]
    | cons _ _ => rfl
  | succ fuel ih =>
    intro rs β hnn hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h] at hβ; simp at hβ
      simp [kostantAux, hne]
    | cons α rs =>
      dsimp only [kostantAux]
      have hα := hnn α List.mem_cons_self
      have h1 := ih rs β (fun r hr => hnn r (List.mem_cons_of_mem _ hr)) hβ
      have h2 := ih (α :: rs) (β - α) hnn (by change β 0 - α 0 < 0; omega)
      simp [h1, h2]

private lemma kostantAux_zero_of_second_neg {L : (Fin 2 → ℤ) → ℕ} :
    ∀ (fuel : ℕ) (rs : List (Fin 2 → ℤ)) (β : Fin 2 → ℤ),
      (∀ α ∈ rs, 0 ≤ α 1) →
      β 1 < 0 →
      kostantAux 2 L fuel rs β = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rs β _ hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h] at hβ; simp at hβ
      simp [kostantAux, hne]
    | cons _ _ => rfl
  | succ fuel ih =>
    intro rs β hnn hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h] at hβ; simp at hβ
      simp [kostantAux, hne]
    | cons α rs =>
      dsimp only [kostantAux]
      have hα := hnn α List.mem_cons_self
      have h1 := ih rs β (fun r hr => hnn r (List.mem_cons_of_mem _ hr)) hβ
      have h2 := ih (α :: rs) (β - α) hnn (by change β 1 - α 1 < 0; omega)
      simp [h1, h2]

private lemma kostantAux_zero_of_sum_neg {L : (Fin 2 → ℤ) → ℕ} :
    ∀ (fuel : ℕ) (rs : List (Fin 2 → ℤ)) (β : Fin 2 → ℤ),
      (∀ α ∈ rs, 0 ≤ α 0 + α 1) →
      β 0 + β 1 < 0 →
      kostantAux 2 L fuel rs β = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro rs β _ hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h] at hβ; simp at hβ
      simp [kostantAux, hne]
    | cons _ _ => rfl
  | succ fuel ih =>
    intro rs β hnn hβ
    cases rs with
    | nil =>
      have hne : β ≠ 0 := by intro h; rw [h] at hβ; simp at hβ
      simp [kostantAux, hne]
    | cons α rs =>
      dsimp only [kostantAux]
      have hα := hnn α List.mem_cons_self
      have h1 := ih rs β (fun r hr => hnn r (List.mem_cons_of_mem _ hr)) hβ
      have h2 := ih (α :: rs) (β - α) hnn (by change (β 0 - α 0) + (β 1 - α 1) < 0; omega)
      simp [h1, h2]

private lemma kostant_nil_2 (L : (Fin 2 → ℤ) → ℕ) (β : Fin 2 → ℤ) :
    kostant 2 L [] β = if β = 0 then 1 else 0 := by
  simp [kostant, kostantAux]

private lemma kostant_cons_2 (L : (Fin 2 → ℤ) → ℕ) (α : Fin 2 → ℤ)
    (rs : List (Fin 2 → ℤ)) (β : Fin 2 → ℤ)
    (hpos : ∀ r ∈ α :: rs, 1 ≤ rootWt 2 r) :
    kostant 2 L (α :: rs) β =
      kostant 2 L rs β + Polynomial.X ^ L α * kostant 2 L (α :: rs) (β - α) := by
  have h := kostant_cons_eq L α rs β hpos
  rw [← h]; ring

private lemma vec2_eq_iff (a b c d : ℤ) : (![a, b] : Fin 2 → ℤ) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma vec2_zero_iff (a b : ℤ) : (![a, b] : Fin 2 → ℤ) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; ext i; fin_cases i <;> rfl

private lemma vec2_sub (a b c d : ℤ) :
    (![a, b] : Fin 2 → ℤ) - ![c, d] = ![a - c, b - d] := by
  ext i; fin_cases i <;> rfl

private lemma posRootsA_2 : posRootsA 2 = [![1, -1]] := by
  have h1 : (List.finRange 2 : List (Fin 2)) = [0, 1] := rfl
  rw [posRootsA, h1]
  simp [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil]
  ext i; fin_cases i <;> decide

private lemma posRootsC_2 :
    posRootsC 2 = [![1, -1], ![1, 1], ![2, 0], ![0, 2]] := by
  rw [posRootsC, posRootsA_2, posRootsCNonA]
  have h1 : (List.finRange 2 : List (Fin 2)) = [0, 1] := rfl
  rw [h1]
  simp [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil]
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide

private lemma posRootsB_2 :
    posRootsB 2 = [![1, -1], ![1, 1], ![1, 0], ![0, 1]] := by
  rw [posRootsB, posRootsA_2, posRootsBNonA]
  have h1 : (List.finRange 2 : List (Fin 2)) = [0, 1] := rfl
  rw [h1]
  simp [List.flatMap_cons, List.flatMap_nil, List.filter_cons, List.filter_nil]
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide
  · ext i; fin_cases i <;> decide

private lemma kostant_0_fst {L : (Fin 2 → ℤ) → ℕ} {rs : List (Fin 2 → ℤ)} {β : Fin 2 → ℤ}
    (hnn : ∀ α ∈ rs, 0 ≤ α 0) (hβ : β 0 < 0) : kostant 2 L rs β = 0 :=
  kostantAux_zero_of_first_neg _ rs β hnn hβ

private lemma kostant_0_snd {L : (Fin 2 → ℤ) → ℕ} {rs : List (Fin 2 → ℤ)} {β : Fin 2 → ℤ}
    (hnn : ∀ α ∈ rs, 0 ≤ α 1) (hβ : β 1 < 0) : kostant 2 L rs β = 0 :=
  kostantAux_zero_of_second_neg _ rs β hnn hβ

private lemma kostant_0_sum {L : (Fin 2 → ℤ) → ℕ} {rs : List (Fin 2 → ℤ)} {β : Fin 2 → ℤ}
    (hnn : ∀ α ∈ rs, 0 ≤ α 0 + α 1) (hβ : β 0 + β 1 < 0) : kostant 2 L rs β = 0 :=
  kostantAux_zero_of_sum_neg _ rs β hnn hβ

private lemma kostant_eval_C2 (L : (Fin 2 → ℤ) → ℕ) :
    kostant 2 L (posRootsC 2) ![2, 0] =
      Polynomial.X ^ L ![2, 0] +
      Polynomial.X ^ L ![1, -1] * Polynomial.X ^ L ![1, 1] +
      Polynomial.X ^ L ![1, -1] * Polynomial.X ^ L ![1, -1] * Polynomial.X ^ L ![0, 2] := by
  have hposC : posRootsC 2 = [![1, -1], ![1, 1], ![2, 0], ![0, 2]] := posRootsC_2
  rw [hposC]
  have hp : ∀ r ∈ ([![1, -1], ![1, 1], ![2, 0], ![0, 2]] : List (Fin 2 → ℤ)), 1 ≤ rootWt 2 r := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · simp [rootWt, Fin.sum_univ_two]
    · rcases List.mem_cons.mp hr with rfl | hr
      · simp [rootWt, Fin.sum_univ_two]
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp [rootWt, Fin.sum_univ_two]
        · rw [List.mem_singleton.mp hr]; simp [rootWt, Fin.sum_univ_two]
  have hp1 : ∀ r ∈ ([![1, 1], ![2, 0], ![0, 2]] : List (Fin 2 → ℤ)), 1 ≤ rootWt 2 r :=
    fun r hr => hp r (List.mem_cons_of_mem _ hr)
  have hp2 : ∀ r ∈ ([![2, 0], ![0, 2]] : List (Fin 2 → ℤ)), 1 ≤ rootWt 2 r :=
    fun r hr => hp1 r (List.mem_cons_of_mem _ hr)
  have hp3 : ∀ r ∈ ([![0, 2]] : List (Fin 2 → ℤ)), 1 ≤ rootWt 2 r :=
    fun r hr => hp2 r (List.mem_cons_of_mem _ hr)
  have k3_00 : kostant 2 L [![0, 2]] ![0, 0] = 1 := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_pos (by simp),
      kostant_0_snd (by simp) (by norm_num)]; ring
  have k3_02 : kostant 2 L [![0, 2]] ![0, 2] = Polynomial.X ^ L ![0, 2] := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_neg (by simp)]
    simp only [show (0 : ℤ) - 0 = 0 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num, k3_00]; ring
  have k3_20 : kostant 2 L [![0, 2]] ![2, 0] = 0 := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_neg (by simp),
      kostant_0_snd (by simp) (by norm_num)]; ring
  have k3_11 : kostant 2 L [![0, 2]] ![1, 1] = 0 := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_neg (by simp),
      kostant_0_snd (by simp) (by norm_num)]; ring
  have k2_00 : kostant 2 L [![2, 0], ![0, 2]] ![0, 0] = 1 := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_00, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k2_20 : kostant 2 L [![2, 0], ![0, 2]] ![2, 0] = Polynomial.X ^ L ![2, 0] := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_20, vec2_sub]
    simp only [show (2 : ℤ) - 2 = 0 by norm_num, show (0 : ℤ) - 0 = 0 by norm_num, k2_00]; ring
  have k2_11 : kostant 2 L [![2, 0], ![0, 2]] ![1, 1] = 0 := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_11, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k2_02 : kostant 2 L [![2, 0], ![0, 2]] ![0, 2] = Polynomial.X ^ L ![0, 2] := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_02, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k1_00 : kostant 2 L [![1, 1], ![2, 0], ![0, 2]] ![0, 0] = 1 := by
    rw [kostant_cons_2 L _ _ _ hp1, k2_00, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k1_20 : kostant 2 L [![1, 1], ![2, 0], ![0, 2]] ![2, 0] = Polynomial.X ^ L ![2, 0] := by
    rw [kostant_cons_2 L _ _ _ hp1, k2_20, vec2_sub, kostant_0_snd (by simp) (by norm_num)]; ring
  have k1_11 : kostant 2 L [![1, 1], ![2, 0], ![0, 2]] ![1, 1] = Polynomial.X ^ L ![1, 1] := by
    rw [kostant_cons_2 L _ _ _ hp1, k2_11, vec2_sub]
    simp only [show (1 : ℤ) - 1 = 0 by norm_num, k1_00]; ring
  have k1_02 : kostant 2 L [![1, 1], ![2, 0], ![0, 2]] ![0, 2] = Polynomial.X ^ L ![0, 2] := by
    rw [kostant_cons_2 L _ _ _ hp1, k2_02, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k0_02 : kostant 2 L [![1, -1], ![1, 1], ![2, 0], ![0, 2]] ![0, 2] =
      Polynomial.X ^ L ![0, 2] := by
    rw [kostant_cons_2 L _ _ _ hp, k1_02, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k0_11 : kostant 2 L [![1, -1], ![1, 1], ![2, 0], ![0, 2]] ![1, 1] =
      Polynomial.X ^ L ![1, 1] + Polynomial.X ^ L ![1, -1] * Polynomial.X ^ L ![0, 2] := by
    rw [kostant_cons_2 L _ _ _ hp, k1_11, vec2_sub]
    simp only [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - (-1) = 2 by norm_num, k0_02]
  rw [kostant_cons_2 L _ _ _ hp, k1_20, vec2_sub]
  simp only [show (2 : ℤ) - 1 = 1 by norm_num, show (0 : ℤ) - (-1) = 1 by norm_num, k0_11]
  ring

private lemma kostant_eval_B2 (L : (Fin 2 → ℤ) → ℕ) :
    kostant 2 L (posRootsB 2) ![2, 0] =
      Polynomial.X ^ L ![1, 0] * Polynomial.X ^ L ![1, 0] +
      Polynomial.X ^ L ![1, -1] * Polynomial.X ^ L ![1, 1] +
      Polynomial.X ^ L ![1, -1] * Polynomial.X ^ L ![1, 0] * Polynomial.X ^ L ![0, 1] +
      Polynomial.X ^ L ![1, -1] * Polynomial.X ^ L ![1, -1] *
        Polynomial.X ^ L ![0, 1] * Polynomial.X ^ L ![0, 1] := by
  have hposB : posRootsB 2 = [![1, -1], ![1, 1], ![1, 0], ![0, 1]] := posRootsB_2
  rw [hposB]
  have hp : ∀ r ∈ ([![1, -1], ![1, 1], ![1, 0], ![0, 1]] : List (Fin 2 → ℤ)), 1 ≤ rootWt 2 r := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · simp [rootWt, Fin.sum_univ_two]
    · rcases List.mem_cons.mp hr with rfl | hr
      · simp [rootWt, Fin.sum_univ_two]
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp [rootWt, Fin.sum_univ_two]
        · rw [List.mem_singleton.mp hr]; simp [rootWt, Fin.sum_univ_two]
  have hp1 : ∀ r ∈ ([![1, 1], ![1, 0], ![0, 1]] : List (Fin 2 → ℤ)), 1 ≤ rootWt 2 r :=
    fun r hr => hp r (List.mem_cons_of_mem _ hr)
  have hp2 : ∀ r ∈ ([![1, 0], ![0, 1]] : List (Fin 2 → ℤ)), 1 ≤ rootWt 2 r :=
    fun r hr => hp1 r (List.mem_cons_of_mem _ hr)
  have hp3 : ∀ r ∈ ([![0, 1]] : List (Fin 2 → ℤ)), 1 ≤ rootWt 2 r :=
    fun r hr => hp2 r (List.mem_cons_of_mem _ hr)
  have k3_00 : kostant 2 L [![0, 1]] ![0, 0] = 1 := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_pos (by simp),
      kostant_0_snd (by simp) (by norm_num)]; ring
  have k3_01 : kostant 2 L [![0, 1]] ![0, 1] = Polynomial.X ^ L ![0, 1] := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_neg (by simp)]
    simp only [show (0 : ℤ) - 0 = 0 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num, k3_00]; ring
  have k3_02 : kostant 2 L [![0, 1]] ![0, 2] = Polynomial.X ^ L ![0, 1] * Polynomial.X ^ L ![0, 1] := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_neg (by simp)]
    simp only [show (0 : ℤ) - 0 = 0 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, k3_01]; ring
  have k3_10 : kostant 2 L [![0, 1]] ![1, 0] = 0 := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_neg (by simp),
      kostant_0_snd (by simp) (by norm_num)]; ring
  have k3_20 : kostant 2 L [![0, 1]] ![2, 0] = 0 := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_neg (by simp),
      kostant_0_snd (by simp) (by norm_num)]; ring
  have k3_11 : kostant 2 L [![0, 1]] ![1, 1] = 0 := by
    rw [kostant_cons_2 L _ _ _ hp3, kostant_nil_2, vec2_sub, if_neg (by simp)]
    simp only [show (1 : ℤ) - 0 = 1 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num, k3_10]; ring
  have k2_00 : kostant 2 L [![1, 0], ![0, 1]] ![0, 0] = 1 := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_00, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k2_01 : kostant 2 L [![1, 0], ![0, 1]] ![0, 1] = Polynomial.X ^ L ![0, 1] := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_01, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k2_02 : kostant 2 L [![1, 0], ![0, 1]] ![0, 2] =
      Polynomial.X ^ L ![0, 1] * Polynomial.X ^ L ![0, 1] := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_02, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k2_10 : kostant 2 L [![1, 0], ![0, 1]] ![1, 0] = Polynomial.X ^ L ![1, 0] := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_10, vec2_sub]
    simp only [show (1 : ℤ) - 1 = 0 by norm_num, show (0 : ℤ) - 0 = 0 by norm_num, k2_00]; ring
  have k2_20 : kostant 2 L [![1, 0], ![0, 1]] ![2, 0] =
      Polynomial.X ^ L ![1, 0] * Polynomial.X ^ L ![1, 0] := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_20, vec2_sub]
    simp only [show (2 : ℤ) - 1 = 1 by norm_num, show (0 : ℤ) - 0 = 0 by norm_num, k2_10]; ring
  have k2_11 : kostant 2 L [![1, 0], ![0, 1]] ![1, 1] =
      Polynomial.X ^ L ![1, 0] * Polynomial.X ^ L ![0, 1] := by
    rw [kostant_cons_2 L _ _ _ hp2, k3_11, vec2_sub]
    simp only [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 0 = 1 by norm_num, k2_01]; ring
  have k1_00 : kostant 2 L [![1, 1], ![1, 0], ![0, 1]] ![0, 0] = 1 := by
    rw [kostant_cons_2 L _ _ _ hp1, k2_00, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k1_02 : kostant 2 L [![1, 1], ![1, 0], ![0, 1]] ![0, 2] =
      Polynomial.X ^ L ![0, 1] * Polynomial.X ^ L ![0, 1] := by
    rw [kostant_cons_2 L _ _ _ hp1, k2_02, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k1_20 : kostant 2 L [![1, 1], ![1, 0], ![0, 1]] ![2, 0] =
      Polynomial.X ^ L ![1, 0] * Polynomial.X ^ L ![1, 0] := by
    rw [kostant_cons_2 L _ _ _ hp1, k2_20, vec2_sub, kostant_0_snd (by simp) (by norm_num)]; ring
  have k1_11 : kostant 2 L [![1, 1], ![1, 0], ![0, 1]] ![1, 1] =
      Polynomial.X ^ L ![1, 0] * Polynomial.X ^ L ![0, 1] + Polynomial.X ^ L ![1, 1] := by
    rw [kostant_cons_2 L _ _ _ hp1, k2_11, vec2_sub]
    simp only [show (1 : ℤ) - 1 = 0 by norm_num, k1_00]; ring
  have k0_02 : kostant 2 L [![1, -1], ![1, 1], ![1, 0], ![0, 1]] ![0, 2] =
      Polynomial.X ^ L ![0, 1] * Polynomial.X ^ L ![0, 1] := by
    rw [kostant_cons_2 L _ _ _ hp, k1_02, vec2_sub, kostant_0_fst (by simp) (by norm_num)]; ring
  have k0_11 : kostant 2 L [![1, -1], ![1, 1], ![1, 0], ![0, 1]] ![1, 1] =
      Polynomial.X ^ L ![1, 0] * Polynomial.X ^ L ![0, 1] + Polynomial.X ^ L ![1, 1] +
      Polynomial.X ^ L ![1, -1] * (Polynomial.X ^ L ![0, 1] * Polynomial.X ^ L ![0, 1]) := by
    rw [kostant_cons_2 L _ _ _ hp, k1_11, vec2_sub]
    simp only [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - (-1) = 2 by norm_num, k0_02]
  rw [kostant_cons_2 L _ _ _ hp, k1_20, vec2_sub]
  simp only [show (2 : ℤ) - 1 = 1 by norm_num, show (0 : ℤ) - (-1) = 1 by norm_num, k0_11]
  ring

private lemma rhoC_2 : rhoC 2 = ![2, 1] := by
  ext i; fin_cases i <;> norm_num [rhoC]

private lemma rhoD_2 : rhoD 2 = ![1, 0] := by
  ext i; fin_cases i <;> norm_num [rhoD]

private lemma perm_fin2_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  ext w; simp [perm_fin2_eq w]

private lemma perm_fin2_ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
  intro h
  have := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) h
  simp at this

private lemma kostantC2_vals :
    kostant 2 (weightLA 2) (posRootsC 2) ![2, 0] = 1 + Polynomial.X + Polynomial.X ^ 2 ∧
    kostant 2 (weightConst 2) (posRootsC 2) ![2, 0] =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have hLA_vals :
      weightLA 2 ![1, -1] = 1 ∧ weightLA 2 ![1, 1] = 0 ∧
      weightLA 2 ![2, 0] = 0 ∧ weightLA 2 ![0, 2] = 0 := by
    simp [weightLA, posRootsA_2]
  constructor
  · rw [kostant_eval_C2, hLA_vals.1, hLA_vals.2.1, hLA_vals.2.2.1, hLA_vals.2.2.2]; ring
  · rw [kostant_eval_C2]; simp only [weightConst]; ring

private lemma kostantB2_vals :
    kostant 2 (weightLA 2) (posRootsB 2) ![2, 0] = 1 + 2 * Polynomial.X + Polynomial.X ^ 2 ∧
    kostant 2 (weightConst 2) (posRootsB 2) ![2, 0] =
      2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have hLA_vals :
      weightLA 2 ![1, -1] = 1 ∧ weightLA 2 ![1, 1] = 0 ∧
      weightLA 2 ![1, 0] = 0 ∧ weightLA 2 ![0, 1] = 0 := by
    simp [weightLA, posRootsA_2]
  constructor
  · rw [kostant_eval_B2, hLA_vals.1, hLA_vals.2.1, hLA_vals.2.2.1, hLA_vals.2.2.2]; ring
  · rw [kostant_eval_B2]; simp only [weightConst]; ring

private lemma stableKL_C2_vals :
    stableKL 2 (posRootsC 2) (rhoC 2) (weightLA 2) ![2, 0] ![0, 0] =
      1 + Polynomial.X + Polynomial.X ^ 2 ∧
    stableKL 2 (posRootsC 2) (rhoC 2) (weightConst 2) ![2, 0] ![0, 0] =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have hnn : ∀ α ∈ posRootsC 2, 0 ≤ α 0 := by
    rw [posRootsC_2]; intro α hα
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl <;> norm_num
  have hsw : (fun i : Fin 2 => (![2, 0] : Fin 2 → ℤ) (Equiv.swap 0 1 i) +
      rhoC 2 (Equiv.swap 0 1 i) - (![0, 0] : Fin 2 → ℤ) i - rhoC 2 i) = ![-1, 3] := by
    rw [rhoC_2]; ext i; fin_cases i <;> norm_num
  have hid : (fun i : Fin 2 => (![2, 0] : Fin 2 → ℤ) ((1 : Equiv.Perm (Fin 2)) i) +
      rhoC 2 ((1 : Equiv.Perm (Fin 2)) i) - (![0, 0] : Fin 2 → ℤ) i - rhoC 2 i) = ![2, 0] := by
    ext i; fin_cases i <;> norm_num
  constructor
  · dsimp only [stableKL]
    rw [perm_fin2_univ, Finset.sum_pair perm_fin2_ne, hid, hsw]
    rw [show kostant 2 (weightLA 2) (posRootsC 2) ![-1, 3] = 0 from
      kostantAux_zero_of_first_neg _ _ _ hnn (by norm_num)]
    simp [kostantC2_vals.1]
  · dsimp only [stableKL]
    rw [perm_fin2_univ, Finset.sum_pair perm_fin2_ne, hid, hsw]
    rw [show kostant 2 (weightConst 2) (posRootsC 2) ![-1, 3] = 0 from
      kostantAux_zero_of_first_neg _ _ _ hnn (by norm_num)]
    simp [kostantC2_vals.2]

private lemma stableKL_B2_vals :
    stableKL 2 (posRootsB 2) (rhoD 2) (weightLA 2) ![2, 0] ![0, 0] =
      1 + 2 * Polynomial.X + Polynomial.X ^ 2 ∧
    stableKL 2 (posRootsB 2) (rhoD 2) (weightConst 2) ![2, 0] ![0, 0] =
      2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  have hnn : ∀ α ∈ posRootsB 2, 0 ≤ α 0 := by
    rw [posRootsB_2]; intro α hα
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl | rfl <;> norm_num
  have hsw : (fun i : Fin 2 => (![2, 0] : Fin 2 → ℤ) (Equiv.swap 0 1 i) +
      rhoD 2 (Equiv.swap 0 1 i) - (![0, 0] : Fin 2 → ℤ) i - rhoD 2 i) = ![-1, 3] := by
    rw [rhoD_2]; ext i; fin_cases i <;> norm_num
  have hid : (fun i : Fin 2 => (![2, 0] : Fin 2 → ℤ) ((1 : Equiv.Perm (Fin 2)) i) +
      rhoD 2 ((1 : Equiv.Perm (Fin 2)) i) - (![0, 0] : Fin 2 → ℤ) i - rhoD 2 i) = ![2, 0] := by
    ext i; fin_cases i <;> norm_num
  constructor
  · dsimp only [stableKL]
    rw [perm_fin2_univ, Finset.sum_pair perm_fin2_ne, hid, hsw]
    rw [show kostant 2 (weightLA 2) (posRootsB 2) ![-1, 3] = 0 from
      kostantAux_zero_of_first_neg _ _ _ hnn (by norm_num)]
    simp [kostantB2_vals.1]
  · dsimp only [stableKL]
    rw [perm_fin2_univ, Finset.sum_pair perm_fin2_ne, hid, hsw]
    rw [show kostant 2 (weightConst 2) (posRootsB 2) ![-1, 3] = 0 from
      kostantAux_zero_of_first_neg _ _ _ hnn (by norm_num)]
    simp [kostantB2_vals.2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02341.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n rs hrs
    refine ⟨root_pos_all n rs hrs, ?_⟩
    intro L α rs' β hpos
    exact kostant_cons_eq L α rs' β hpos
  · intro n w v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hperm_s : ∀ (p : LaurentPolynomial ℤ),
          permAct n w (AddMonoidAlgebra.single v p) =
            AddMonoidAlgebra.single (fun i => v (w i)) p := fun p => by
        change AddMonoidAlgebra.domCongr (LaurentPolynomial ℤ) (LaurentPolynomial ℤ)
          (permAddEquiv n w) (AddMonoidAlgebra.single v p) = _
        rw [AddMonoidAlgebra.domCongr_single]
        rfl
      rw [hperm_s, phiAut_single, phiAut_single, hperm_s, weightSum_perm]
    · rw [phiAut_single, weightSum_perm]
    · intro α hα
      rw [phiAut_single, weightSum_posRootsA hα, LaurentPolynomial.T_zero]
    · intro α hα
      rw [phiAut_single, weightSum_posRootsCNonA hα]
    · intro α hα
      rw [phiAut_single, weightSum_posRootsDNonA hα]
  · intro n rs ρ hcase lam mu
    refine ⟨fun k => ⟨stableKL_shift_inv n rs ρ (weightConst n) lam mu k,
      stableKL_shift_inv n rs ρ (weightLA n) lam mu k⟩, ?_⟩
    have hsum : ∀ α ∈ rs, weightSum n α = 0 ∨ weightSum n α = 2 := by
      intro α hα
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases List.mem_append.mp hα with ha | hc
        · exact Or.inl (weightSum_posRootsA ha)
        · exact Or.inr (weightSum_posRootsCNonA hc)
      · rcases List.mem_append.mp hα with ha | hd
        · exact Or.inl (weightSum_posRootsA ha)
        · exact Or.inr (weightSum_posRootsDNonA hd)
    have hL : ∀ α ∈ rs, (weightConst n α : ℤ) = (weightLA n α : ℤ) + weightSum n α / 2 := by
      intro α hα
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases List.mem_append.mp hα with ha | hc
        · simp [weightConst, weightLA, ha, weightSum_posRootsA ha]
        · have hnot : α ∉ posRootsA n := fun ha => posRootsA_disjoint_CNonA ha hc
          simp [weightConst, weightLA, hnot, weightSum_posRootsCNonA hc]
      · rcases List.mem_append.mp hα with ha | hd
        · simp [weightConst, weightLA, ha, weightSum_posRootsA ha]
        · have hnot : α ∉ posRootsA n := fun ha => posRootsA_disjoint_DNonA ha hd
          simp [weightConst, weightLA, hnot, weightSum_posRootsDNonA hd]
    exact stableKL_scale n rs ρ hsum hL lam mu
  · refine ⟨stableKL_C2_vals.1, stableKL_C2_vals.2, stableKL_B2_vals.1, stableKL_B2_vals.2, ?_⟩
    intro k hk
    rw [stableKL_B2_vals.1, stableKL_B2_vals.2] at hk
    have hc0 := congrArg (fun p : Polynomial ℤ => p.coeff k) hk
    have hc1 := congrArg (fun p : Polynomial ℤ => p.coeff (k + 1)) hk
    have h1 : (Polynomial.X ^ k * (1 + 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ)).coeff k = 1 := by
      rw [mul_add, mul_add, mul_one]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul']
    have h2 : (Polynomial.X ^ k * (1 + 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ)).coeff (k + 1) = 2 := by
      rw [mul_add, mul_add, mul_one]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul']
    rw [h1] at hc0
    rw [h2] at hc1
    by_cases hk0 : k = 0
    · subst hk0; norm_num [Polynomial.coeff_X_pow] at hc0
    · by_cases hk1 : k = 1
      · subst hk1; norm_num [Polynomial.coeff_X_pow] at hc0
      · by_cases hk2 : k = 2
        · subst hk2; norm_num [Polynomial.coeff_X_pow] at hc1
        · by_cases hk3 : k = 3
          · subst hk3; norm_num [Polynomial.coeff_X_pow] at hc0 hc1
          · by_cases hk4 : k = 4
            · subst hk4; norm_num [Polynomial.coeff_X_pow] at hc0 hc1
            · simp [Polynomial.coeff_X_pow, hk2, hk3, hk4] at hc0
