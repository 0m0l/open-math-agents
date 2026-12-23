import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1_H3_R2

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

private theorem partition_card {α : Type*} (T : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (T.filter P).card + (T.filter (fun a => ¬ P a)).card = T.card := by
  classical
  have hd : Disjoint (T.filter P) (T.filter (fun a => ¬ P a)) :=
    Finset.disjoint_left.mpr (by
      intro a ha hb
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
  have hu : T.filter P ∪ T.filter (fun a => ¬ P a) = T := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases ha : P a <;> simp [ha]
  rw [← Finset.card_union_of_disjoint hd, hu]

private theorem prune (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²) (d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ L ∈ A, ∀ i, p L i ∈ S) :
    ∃ C ⊆ A, (A.card : ℝ) - d * (S.card : ℝ) ≤ C.card ∧
      ∀ L ∈ C, ∀ i, d ≤
        (C.filter (fun M => ∃ j : Fin 4, p M j = p L i)).card := by
  classical
  let keep (W : Finset ℝ²) := A.filter (fun L => ∀ i, p L i ∈ W)
  let score (W : Finset ℝ²) : ℝ :=
    ((keep W).card : ℝ) - d * (W.card : ℝ)
  have hS : S ∈ S.powerset := Finset.mem_powerset.mpr (by
    intro a ha
    exact ha)
  obtain ⟨W, hW, hmax⟩ :=
    Finset.exists_max_image S.powerset score ⟨S, hS⟩
  have hfull : keep S = A := by
    ext L
    simp only [keep, Finset.mem_filter]
    exact ⟨And.left, fun hL => ⟨hL, hp L hL⟩⟩
  have hlo := hmax S hS
  change ((keep S).card : ℝ) - d * (S.card : ℝ) ≤
    ((keep W).card : ℝ) - d * (W.card : ℝ) at hlo
  rw [hfull] at hlo
  have hcost : 0 ≤ d * (W.card : ℝ) := mul_nonneg hd (by positivity)
  refine ⟨keep W, Finset.filter_subset _ _, by linarith only [hlo, hcost], ?_⟩
  intro L hL i
  let x := p L i
  change L ∈ A.filter (fun M => ∀ j, p M j ∈ W) at hL
  have hx : x ∈ W := (Finset.mem_filter.mp hL).2 i
  have hE : W.erase x ∈ S.powerset := Finset.mem_powerset.mpr (by
    intro a ha
    exact (Finset.mem_powerset.mp hW) (Finset.mem_erase.mp ha).2)
  let hit (M : AffineSubspace ℝ ℝ²) : Prop := ∃ j : Fin 4, p M j = x
  have hkeep : keep (W.erase x) = (keep W).filter (fun M => ¬ hit M) := by
    ext M
    simp only [keep, hit, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hM, hm⟩
      exact ⟨⟨hM, fun j => (hm j).2⟩, fun ⟨j, hj⟩ => (hm j).1 hj⟩
    · rintro ⟨⟨hM, hm⟩, hn⟩
      exact ⟨hM, fun j => ⟨fun hj => hn ⟨j, hj⟩, hm j⟩⟩
  have hcount := partition_card (keep W) hit
  rw [← hkeep] at hcount
  have hcountR : (((keep W).filter hit).card : ℝ) +
      ((keep (W.erase x)).card : ℝ) = ((keep W).card : ℝ) := by
    exact_mod_cast hcount
  have hErase : (W.erase x).card + 1 = W.card := by
    have hpos : 0 < W.card := Finset.card_pos.mpr ⟨x, hx⟩
    rw [Finset.card_erase_of_mem hx] <;> omega
  have hEraseR : ((W.erase x).card : ℝ) + 1 = (W.card : ℝ) := by
    exact_mod_cast hErase
  have hmul := congrArg (fun r : ℝ => d * r) hEraseR
  simp only [mul_add, mul_one] at hmul
  have hcompare := hmax (W.erase x) hE
  change ((keep (W.erase x)).card : ℝ) - d * ((W.erase x).card : ℝ) ≤
    ((keep W).card : ℝ) - d * (W.card : ℝ) at hcompare
  change d ≤ (((keep W).filter hit).card : ℝ)
  linarith only [hcompare, hcountR, hmul]

private theorem affine_ratio (x y z w₁ w₂ w₃ : ℝ²) (t₁ t₂ t₃ : ℝ)
    (h₁ : w₁ = (1 - t₁) • x + t₁ • y)
    (h₂ : z = (1 - t₂) • x + t₂ • w₂)
    (h₃ : z = (1 - t₃) • w₃ + t₃ • y)
    (hyw : y 0 ≠ w₁ 0) (hwx : w₂ 0 ≠ x 0) (hyv : y 0 ≠ w₃ 0) :
    (1 - t₂) * (t₁ / (1 - t₁)) / t₃ =
      ((w₂ 0 - z 0) / (w₂ 0 - x 0)) *
      ((w₁ 0 - x 0) / (y 0 - w₁ 0)) /
      ((z 0 - w₃ 0) / (y 0 - w₃ 0)) := by
  have eval (a b c : ℝ²) (t : ℝ) (h : c = (1 - t) • a + t • b) :
      c 0 = (1 - t) * a 0 + t * b 0 := by
    have e := congrArg (fun v : ℝ² => v 0) h
    first
    | exact e
    | simpa [smul_eq_mul] using e
  have a₁ := eval x y w₁ t₁ h₁
  have a₂ := eval x w₂ z t₂ h₂
  have a₃ := eval w₃ y z t₃ h₃
  have hn : 1 - t₁ ≠ 0 := by
    intro ht
    have ht' : t₁ = 1 := by linarith only [ht]
    rw [ht'] at a₁
    apply hyw
    nlinarith only [a₁]
  have r₁ : t₁ / (1 - t₁) = (w₁ 0 - x 0) / (y 0 - w₁ 0) := by
    apply (div_eq_div_iff hn (sub_ne_zero.mpr hyw)).2
    nlinarith only [a₁]
  have r₂ : 1 - t₂ = (w₂ 0 - z 0) / (w₂ 0 - x 0) := by
    apply (eq_div_iff (sub_ne_zero.mpr hwx)).2
    nlinarith only [a₂]
  have r₃ : t₃ = (z 0 - w₃ 0) / (y 0 - w₃ 0) := by
    apply (eq_div_iff (sub_ne_zero.mpr hyv)).2
    nlinarith only [a₃]
  rw [r₁, r₂, r₃]

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
      (p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ A, ∀ i, p L i ∈ S ∧ p L i ∈ L) →
      (∀ L ∈ A, ∀ M ∈ A, ∀ i j, p L i = p M j → i = j) →
      (∀ L ∈ A, ∀ i j, i ≠ j → p L i 0 ≠ p L j 0) →
      (∀ L ∈ A, ∀ i, δ * (S.card : ℝ) ≤
        (A.filter (fun M => ∃ j : Fin 4, p M j = p L i)).card) →
      (∀ L ∈ A, (∀ i : Fin 3, p L 3 0 < p L i.castSucc 0) ∨
        (∀ i : Fin 3, p L i.castSucc 0 < p L 3 0)) →
      let a (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ := p L i 0
      ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∀ L ∈ B, ∀ M ∈ B, ∀ T ∈ B,
            p L 0 = p M 0 → p L 1 = p T 1 → p M 2 = p T 2 →
            ∃ u ∈ K, (u : ℝ) =
              ((a M 1 - a M 2) / (a M 1 - a M 0)) *
              ((a L 2 - a L 0) / (a L 1 - a L 2)) /
              ((a T 2 - a T 0) / (a T 1 - a T 0))

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
      (p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ L ∈ A, ∀ i, p L i ∈ S ∧ p L i ∈ L) →
      (∀ L ∈ A, ∀ M ∈ A, ∀ i j, p L i = p M j → i = j) →
      (∀ L ∈ A, ∀ i j, i ≠ j → p L i 0 ≠ p L j 0) →
      (∀ L ∈ A, ∀ i, δ * (S.card : ℝ) ≤
        (A.filter (fun M => ∃ j : Fin 4, p M j = p L i)).card) →
      (∀ L ∈ A, ¬ ((∀ i : Fin 3, p L 3 0 < p L i.castSucc 0) ∨
        (∀ i : Fin 3, p L i.castSucc 0 < p L 3 0))) →
      let a (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ := p L i 0
      ∃ B ⊆ A, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k ∧
          ∀ L ∈ B, ∀ M ∈ B, ∀ T ∈ B,
            p L 0 = p M 0 → p L 1 = p T 1 → p M 2 = p T 2 →
            ∃ u ∈ K, (u : ℝ) =
              ((a M 1 - a M 2) / (a M 1 - a M 0)) *
              ((a L 2 - a L 0) / (a L 1 - a L 2)) /
              ((a T 2 - a T 0) / (a T 1 - a T 0))

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1.H3 := by
  classical
  intro h₁ h₂
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1.H3
  intro _axis₀ _axis₁ ρ hρ
  let δ : ℝ := ρ / 4
  have hδ : 0 < δ := div_pos hρ (by norm_num)
  obtain ⟨k₁, η₁, hη₁, N₁, f₁⟩ := h₁ δ hδ
  obtain ⟨k₂, η₂, hη₂, N₂, f₂⟩ := h₂ δ hδ
  refine ⟨max k₁ k₂, min η₁ η₂, lt_min_iff.mpr ⟨hη₁, hη₂⟩,
    max N₁ N₂, ?_⟩
  intro S hN hS V₀ V₁ V₂ V₃ hs₀ hs₁ hs₂ hs₃
  intro hd₀₁ hd₀₂ hd₀₃ hd₁₂ hd₁₃ hd₂₃
  intro _size₀ _size₁ _size₂ _size₃ A hA hlines hcoord
  let V : Fin 4 → Finset ℝ² :=
    Fin.cases V₀ (Fin.cases V₁ (Fin.cases V₂ (fun _ => V₃)))
  have hsub (i : Fin 4) : V i ⊆ S := by
    fin_cases i <;> assumption
  have hdis (i j : Fin 4) (hij : i ≠ j) : Disjoint (V i) (V j) := by
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hij rfl).elim
      | exact hd₀₁
      | exact hd₀₂
      | exact hd₀₃
      | exact hd₁₂
      | exact hd₁₃
      | exact hd₂₃
      | exact hd₀₁.symm
      | exact hd₀₂.symm
      | exact hd₀₃.symm
      | exact hd₁₂.symm
      | exact hd₁₃.symm
      | exact hd₂₃.symm
  have hcard (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) (i : Fin 4) :
      ((V i).filter (fun q => q ∈ L)).card = 1 := by
    obtain ⟨_, hc₀, hc₁, hc₂, hc₃⟩ := hlines L hL
    fin_cases i <;> assumption
  have hpoint (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) (i : Fin 4) :
      ∃ q, (V i).filter (fun r => r ∈ L) = {q} :=
    Finset.card_eq_one.mp (hcard L hL i)
  let p (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ² :=
    if hL : L ∈ A then Classical.choose (hpoint L hL i) else 0
  have hsingle (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) (i : Fin 4) :
      (V i).filter (fun q => q ∈ L) = {p L i} := by
    simpa only [p, dif_pos hL] using Classical.choose_spec (hpoint L hL i)
  have hmem (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) (i : Fin 4) :
      p L i ∈ V i ∧ p L i ∈ L := by
    have hm : p L i ∈ (V i).filter (fun q => q ∈ L) := by
      rw [hsingle L hL i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hm
  have huniq (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) (i : Fin 4) (q : ℝ²)
      (hq : q ∈ V i) (hqL : q ∈ L) : p L i = q := by
    have hm : q ∈ (V i).filter (fun r => r ∈ L) :=
      Finset.mem_filter.mpr ⟨hq, hqL⟩
    rw [hsingle L hL i] at hm
    exact (Finset.mem_singleton.mp hm).symm
  have hcolor (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A)
      (M : AffineSubspace ℝ ℝ²) (hM : M ∈ A)
      (i j : Fin 4) (he : p L i = p M j) : i = j := by
    by_contra hij
    have hm : p L i ∈ V j := by
      rw [he]
      exact (hmem M hM j).1
    exact (Finset.disjoint_left.mp (hdis i j hij)) (hmem L hL i).1 hm
  have hx (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) (i j : Fin 4) (hij : i ≠ j) :
      p L i 0 ≠ p L j 0 := by
    have hne : p L i ≠ p L j := fun he => hij (hcolor L hL L hL i j he)
    exact (hcoord L hL _ (hsub i (hmem L hL i).1)
      _ (hsub j (hmem L hL j).1) (hmem L hL i).2 (hmem L hL j).2 hne).1

  let P (L : AffineSubspace ℝ ℝ²) : Prop :=
    (∀ i : Fin 3, p L 3 0 < p L i.castSucc 0) ∨
    (∀ i : Fin 3, p L i.castSucc 0 < p L 3 0)
  have hsplit : ((A.filter P).card : ℝ) +
      ((A.filter (fun L => ¬ P L)).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast (partition_card A P)
  have htotal : 4 * (δ * (S.card : ℝ) ^ 2) ≤ (A.card : ℝ) := by
    calc
      4 * (δ * (S.card : ℝ) ^ 2) = ρ * (S.card : ℝ) ^ 2 := by
        dsimp [δ]
        ring
      _ ≤ (A.card : ℝ) := hA
  have hdense : ∃ D ⊆ A, 2 * (δ * (S.card : ℝ) ^ 2) ≤ (D.card : ℝ) ∧
      ((∀ L ∈ D, P L) ∨ (∀ L ∈ D, ¬ P L)) := by
    rcases le_or_gt (2 * (δ * (S.card : ℝ) ^ 2)) ((A.filter P).card : ℝ)
      with h | h
    · exact ⟨A.filter P, Finset.filter_subset _ _, h,
        Or.inl (fun L hL => (Finset.mem_filter.mp hL).2)⟩
    · exact ⟨A.filter (fun L => ¬ P L), Finset.filter_subset _ _,
        by linarith only [htotal, hsplit, h],
        Or.inr (fun L hL => (Finset.mem_filter.mp hL).2)⟩
  obtain ⟨D, hDA, hD, hP⟩ := hdense
  obtain ⟨C, hCD, hC, hdeg⟩ :=
    prune S D p (δ * (S.card : ℝ)) (mul_nonneg hδ.le (by positivity))
      (fun L hL i => hsub i (hmem L (hDA hL) i).1)
  have hpenalty : (δ * (S.card : ℝ)) * (S.card : ℝ) =
      δ * (S.card : ℝ) ^ 2 := by ring
  rw [hpenalty] at hC
  have hCdense : δ * (S.card : ℝ) ^ 2 ≤ (C.card : ℝ) := by
    linarith only [hD, hC]
  have hCA : C ⊆ A := by
    intro L hL
    exact hDA (hCD hL)
  have hCL (L : AffineSubspace ℝ ℝ²) (hL : L ∈ C) :
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    (hlines L (hCA hL)).1
  have hCp (L : AffineSubspace ℝ ℝ²) (hL : L ∈ C) (i : Fin 4) :
      p L i ∈ S ∧ p L i ∈ L :=
    ⟨hsub i (hmem L (hCA hL) i).1, (hmem L (hCA hL) i).2⟩

  let a (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ := p L i 0
  have chosen : ∃ (k' : ℕ) (η' : ℝ), k' ≤ max k₁ k₂ ∧ min η₁ η₂ ≤ η' ∧
      ∃ B ⊆ C, η' * (S.card : ℝ) ^ 2 ≤ B.card ∧
        ∃ K : Finset ℝˣ, K.card ≤ k' ∧
          ∀ L ∈ B, ∀ M ∈ B, ∀ T ∈ B,
            p L 0 = p M 0 → p L 1 = p T 1 → p M 2 = p T 2 →
            ∃ u ∈ K, (u : ℝ) =
              ((a M 1 - a M 2) / (a M 1 - a M 0)) *
              ((a L 2 - a L 0) / (a L 1 - a L 2)) /
              ((a T 2 - a T 0) / (a T 1 - a T 0)) := by
    rcases hP with hP | hP
    · refine ⟨k₁, η₁, le_max_left _ _, min_le_left _ _, ?_⟩
      exact f₁ S C p ((le_max_left _ _).trans hN) hS hCdense hCL hCp
        (fun L hL M hM => hcolor L (hCA hL) M (hCA hM))
        (fun L hL => hx L (hCA hL)) hdeg (fun L hL => hP L (hCD hL))
    · refine ⟨k₂, η₂, le_max_right _ _, min_le_right _ _, ?_⟩
      exact f₂ S C p ((le_max_right _ _).trans hN) hS hCdense hCL hCp
        (fun L hL M hM => hcolor L (hCA hL) M (hCA hM))
        (fun L hL => hx L (hCA hL)) hdeg (fun L hL => hP L (hCD hL))
  obtain ⟨k', η', hk', hη', B, hBC, hB, K, hK, hR⟩ := chosen
  have hBA : B ⊆ A := by
    intro L hL
    exact hCA (hBC hL)
  refine ⟨B, hBA, (mul_le_mul_of_nonneg_right hη' (sq_nonneg (S.card : ℝ))).trans hB,
    K, hK.trans hk', ?_⟩
  intro L₁ hL₁ L₂ hL₂ L₃ hL₃ x hX y hY z hZ w₁ hW₁ w₂ hW₂ w₃ hW₃
  intro hx₁ hy₁ hw₁ hx₂ hw₂ hz₂ hw₃ hy₃ hz₃ t₁ t₂ t₃ ht₁ ht₂ ht₃
  have e₁₀ := huniq L₁ (hBA hL₁) 0 x hX hx₁
  have e₁₁ := huniq L₁ (hBA hL₁) 1 y hY hy₁
  have e₁₂ := huniq L₁ (hBA hL₁) 2 w₁ hW₁ hw₁
  have e₂₀ := huniq L₂ (hBA hL₂) 0 x hX hx₂
  have e₂₁ := huniq L₂ (hBA hL₂) 1 w₂ hW₂ hw₂
  have e₂₂ := huniq L₂ (hBA hL₂) 2 z hZ hz₂
  have e₃₀ := huniq L₃ (hBA hL₃) 0 w₃ hW₃ hw₃
  have e₃₁ := huniq L₃ (hBA hL₃) 1 y hY hy₃
  have e₃₂ := huniq L₃ (hBA hL₃) 2 z hZ hz₃
  have hyw : y 0 ≠ w₁ 0 := by
    simpa only [e₁₁, e₁₂] using hx L₁ (hBA hL₁) 1 2 (by decide)
  have hwx : w₂ 0 ≠ x 0 := by
    simpa only [e₂₁, e₂₀] using hx L₂ (hBA hL₂) 1 0 (by decide)
  have hyv : y 0 ≠ w₃ 0 := by
    simpa only [e₃₁, e₃₀] using hx L₃ (hBA hL₃) 1 0 (by decide)
  obtain ⟨u, hu, he⟩ := hR L₁ hL₁ L₂ hL₂ L₃ hL₃
    (e₁₀.trans e₂₀.symm) (e₁₁.trans e₃₁.symm) (e₂₂.trans e₃₂.symm)
  simp only [a, e₁₀, e₁₁, e₁₂, e₂₀, e₂₁, e₂₂, e₃₀, e₃₁, e₃₂] at he
  exact ⟨u, hu, he.trans (affine_ratio x y z w₁ w₂ w₃ t₁ t₂ t₃
    ht₁ ht₂ ht₃ hyw hwx hyv).symm⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1_H3_R2
