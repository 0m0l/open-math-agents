import OMAStatements.S_arxiv_1912_11702
import Mathlib

open OMA.S_arxiv_1912_11702

private noncomputable def asympVolG {n : ℕ} (_ : ℕ) (d : Fin n → ℤ) : ℝ := asympVol d

private lemma asympVol_pos {n : ℕ} {d : Fin n → ℤ} (hd : ∀ i, -1 ≤ d i) :
    0 < asympVol d := by
  unfold asympVol
  refine mul_pos (div_pos (by norm_num) Real.pi_pos) ?_
  refine Finset.prod_pos fun i _ => div_pos (by positivity) ?_
  have hi : 1 ≤ d i + 2 := by linarith [hd i]
  exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one hi)

private lemma isStratum_dropTwo {g : ℕ} {n : ℕ} {d : Fin n → ℤ} {i j : Fin n}
    (hs : IsStratum g d) (hg : 2 ≤ g) (hij : i ≠ j) (hi : 1 ≤ d i) (hj : 1 ≤ d j) :
    IsStratum (g - 1) (dropTwo d i j) := by
  refine ⟨?_, ?_⟩
  · intro k
    unfold dropTwo
    by_cases hkj : k = j
    · subst hkj; simp; linarith
    · by_cases hki : k = i
      · subst hki; simp [hkj]; linarith
      · simp [hkj, hki]; exact hs.1 k
  · have hsum : (∑ k : Fin n, dropTwo d i j k) = (∑ k : Fin n, d k) - 4 := by
      unfold dropTwo
      rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.erase_eq, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
      rw [Function.update_of_ne hij.symm]
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.erase_eq, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      ring
    rw [hsum, hs.2]
    omega

private lemma isStratum_dropFour {g : ℕ} {n : ℕ} {d : Fin n → ℤ} {i : Fin n}
    (hs : IsStratum g d) (hg : 2 ≤ g) (hi : 3 ≤ d i) :
    IsStratum (g - 1) (dropFour d i) := by
  refine ⟨?_, ?_⟩
  · intro k
    unfold dropFour
    by_cases hki : k = i
    · subst hki; simp; linarith
    · simp [hki]; exact hs.1 k
  · have hsum : (∑ k : Fin n, dropFour d i k) = (∑ k : Fin n, d k) - 4 := by
      unfold dropFour
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.erase_eq, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      ring
    rw [hsum, hs.2]
    omega

private lemma term_ratio_two {x : ℤ} (hx : 1 ≤ x) :
    ((2 : ℝ) ^ (x - 2 + 2).toNat / ((x - 2 + 2 : ℤ) : ℝ)) /
      ((2 : ℝ) ^ (x + 2).toNat / ((x + 2 : ℤ) : ℝ)) =
      (1 / 4 : ℝ) * (((x + 2 : ℤ) : ℝ) / (x : ℝ)) := by
  have hx1 : (x + 2).toNat = x.toNat + 2 := by omega
  have hx2 : (x - 2 + 2).toNat = x.toNat := by omega
  have hxpos : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have hx2pos : ((x + 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : x + 2 ≠ 0)
  rw [hx1, hx2, pow_add]
  have hcast : ((x - 2 + 2 : ℤ) : ℝ) = (x : ℝ) := by push_cast; ring
  rw [hcast]
  field_simp [hxpos, hx2pos]
  norm_num

private lemma term_ratio_four {x : ℤ} (hx : 3 ≤ x) :
    ((2 : ℝ) ^ (x - 4 + 2).toNat / ((x - 4 + 2 : ℤ) : ℝ)) /
      ((2 : ℝ) ^ (x + 2).toNat / ((x + 2 : ℤ) : ℝ)) =
      (1 / 16 : ℝ) * (((x + 2 : ℤ) : ℝ) / ((x - 2 : ℤ) : ℝ)) := by
  have hx1 : (x + 2).toNat = (x - 2).toNat + 4 := by omega
  have hx2 : (x - 4 + 2).toNat = (x - 2).toNat := by omega
  have hxpos : ((x - 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : x - 2 ≠ 0)
  have hx2pos : ((x + 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : x + 2 ≠ 0)
  rw [hx1, hx2, pow_add]
  have hcast : ((x - 4 + 2 : ℤ) : ℝ) = ((x - 2 : ℤ) : ℝ) := by push_cast; ring
  rw [hcast]
  field_simp [hxpos, hx2pos]
  norm_num

private lemma asympVol_dropTwo_div {n : ℕ} {d : Fin n → ℤ} {i j : Fin n}
    (hd : ∀ k, -1 ≤ d k) (hij : i ≠ j) (hi : 1 ≤ d i) (hj : 1 ≤ d j) :
    asympVol (dropTwo d i j) / asympVol d =
      (1 / 16 : ℝ) * (((d i + 2 : ℤ) : ℝ) / (d i : ℝ)) *
        (((d j + 2 : ℤ) : ℝ) / (d j : ℝ)) := by
  let f : Fin n → ℝ := fun k => (2 : ℝ) ^ (d k + 2).toNat / ((d k + 2 : ℤ) : ℝ)
  let g : Fin n → ℝ := fun k => (2 : ℝ) ^ (dropTwo d i j k + 2).toNat / ((dropTwo d i j k + 2 : ℤ) : ℝ)
  have hpi : (4 / Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : asympVol (dropTwo d i j) / asympVol d = ∏ k : Fin n, (g k / f k) := by
    unfold asympVol
    rw [mul_div_mul_left _ _ hpi, ← Finset.prod_div_distrib]
  rw [hdiv]
  have hother : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ≠ i → k ≠ j → g k / f k = 1 := by
    intro k _ hki hkj
    have hfk : f k ≠ 0 := by
      refine div_ne_zero (by positivity) ?_
      exact_mod_cast (by linarith [hd k] : d k + 2 ≠ 0)
    have hgk : g k = f k := by
      dsimp only [g, f, dropTwo]
      simp [hki, hkj]
    rw [hgk, div_self hfk]
  have hprod : ∏ k : Fin n, (g k / f k) = (g i / f i) * (g j / f j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => g k / f k) (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_eq_single j
      (fun k hk hkj => hother k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk) hkj)
      (fun h => absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) h)
  rw [hprod]
  have hgi : g i / f i = (1 / 4 : ℝ) * (((d i + 2 : ℤ) : ℝ) / (d i : ℝ)) := by
    dsimp only [g, f, dropTwo]
    simp only [Function.update_of_ne hij, Function.update_self]
    exact term_ratio_two hi
  have hgj : g j / f j = (1 / 4 : ℝ) * (((d j + 2 : ℤ) : ℝ) / (d j : ℝ)) := by
    dsimp only [g, f, dropTwo]
    simp only [Function.update_self]
    exact term_ratio_two hj
  rw [hgi, hgj]
  ring

private lemma asympVol_dropFour_div {n : ℕ} {d : Fin n → ℤ} {i : Fin n}
    (hd : ∀ k, -1 ≤ d k) (hi : 3 ≤ d i) :
    asympVol (dropFour d i) / asympVol d =
      (1 / 16 : ℝ) * (((d i + 2 : ℤ) : ℝ) / ((d i - 2 : ℤ) : ℝ)) := by
  let f : Fin n → ℝ := fun k => (2 : ℝ) ^ (d k + 2).toNat / ((d k + 2 : ℤ) : ℝ)
  let g : Fin n → ℝ := fun k => (2 : ℝ) ^ (dropFour d i k + 2).toNat / ((dropFour d i k + 2 : ℤ) : ℝ)
  have hpi : (4 / Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : asympVol (dropFour d i) / asympVol d = ∏ k : Fin n, (g k / f k) := by
    unfold asympVol
    rw [mul_div_mul_left _ _ hpi, ← Finset.prod_div_distrib]
  rw [hdiv]
  have hprod : ∏ k : Fin n, (g k / f k) = g i / f i := by
    refine Finset.prod_eq_single i ?_ (fun h => absurd (Finset.mem_univ i) h)
    intro k _ hki
    have hfk : f k ≠ 0 := by
      refine div_ne_zero (by positivity) ?_
      exact_mod_cast (by linarith [hd k] : d k + 2 ≠ 0)
    have hgk : g k = f k := by
      dsimp only [g, f, dropFour]
      simp [hki]
    rw [hgk, div_self hfk]
  rw [hprod]
  dsimp only [g, f, dropFour]
  simp only [Function.update_self]
  exact term_ratio_four hi

private lemma factorial_ratio {m : ℕ} (hm : 5 ≤ m) :
    (Nat.factorial (m - 5) : ℝ) / (Nat.factorial (m - 3) : ℝ) =
      1 / (((m - 4 : ℕ) : ℝ) * ((m - 3 : ℕ) : ℝ)) := by
  have h1 : m - 3 = (m - 4) + 1 := by omega
  have h2 : m - 4 = (m - 5) + 1 := by omega
  rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
  push_cast
  have hf : (Nat.factorial (m - 5) : ℝ) ≠ 0 := by positivity
  have ha : ((m - 5 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hb : ((m - 5 : ℕ) : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp [hf, ha, hb]

private lemma asympConfigSum_eq {g : ℕ} {n : ℕ} {d : Fin n → ℤ}
    (hs : IsStratum g d) (hg : 3 ≤ g) :
    configSum (asympVolG) g d =
      (1 / (16 * (((2 * g + n - 4 : ℕ) : ℝ) * ((2 * g + n - 3 : ℕ) : ℝ)))) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ d i), ((d i + 2 : ℤ) : ℝ)) ^ 2 -
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ d i), ((d i + 2 : ℤ) : ℝ) ^ 2) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => 3 ≤ d i), ((d i + 2 : ℤ) : ℝ) ^ 2) -
          3 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => 3 ≤ d i), ((d i + 2 : ℤ) : ℝ))) := by
  have hm : 5 ≤ 2 * g + n := by omega
  have hfac := factorial_ratio hm
  let fac : ℝ := 1 / (((2 * g + n - 4 : ℕ) : ℝ) * ((2 * g + n - 3 : ℕ) : ℝ))
  let S₁ := Finset.univ.filter (fun i : Fin n => 1 ≤ d i)
  let S₃ := Finset.univ.filter (fun i : Fin n => 3 ≤ d i)
  let b : Fin n → ℝ := fun i => ((d i + 2 : ℤ) : ℝ)
  have hpart1 :
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), cI (asympVolG) g d p.1 p.2) =
        (fac / 16) * ((∑ i ∈ S₁, b i) ^ 2 - ∑ i ∈ S₁, b i ^ 2) := by
    have hterm : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2),
        cI (asympVolG) g d p.1 p.2 = (fac / 8) * (b p.1 * b p.2) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hlt, h1, h2⟩
      unfold cI
      dsimp only [asympVolG]
      rw [hfac, asympVol_dropTwo_div hs.1 hlt.ne h1 h2]
      have hd1 : (d p.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d p.1 ≠ 0)
      have hd2 : (d p.2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d p.2 ≠ 0)
      dsimp only [fac, b]
      field_simp [hd1, hd2]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hpair : 2 * (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), b p.1 * b p.2) =
        (∑ i ∈ S₁, b i) ^ 2 - ∑ i ∈ S₁, b i ^ 2 := by
      have hsq : (∑ i ∈ S₁, b i) ^ 2 = ∑ p ∈ S₁ ×ˢ S₁, b p.1 * b p.2 := by
        rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      rw [hsq]
      let P₁ := (S₁ ×ˢ S₁).filter (fun p : Fin n × Fin n => p.1 < p.2)
      let P₂ := (S₁ ×ˢ S₁).filter (fun p : Fin n × Fin n => p.2 < p.1)
      let Pd := (S₁ ×ˢ S₁).filter (fun p : Fin n × Fin n => p.1 = p.2)
      have hP1 : P₁ = (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2) := by
        ext ⟨i, j⟩
        simp only [P₁, S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        tauto
      have hswap : ∑ p ∈ P₂, b p.1 * b p.2 = ∑ p ∈ P₁, b p.1 * b p.2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ hp
          simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro ⟨i, j⟩ hp
          refine ⟨(j, i), ?_, rfl⟩
          simp only [P₁, P₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro ⟨i, j⟩ _; ring
      have hdiag : ∑ p ∈ Pd, b p.1 * b p.2 = ∑ i ∈ S₁, b i ^ 2 := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ hp
          simp only [Pd, Finset.mem_filter, Finset.mem_product] at hp
          exact hp.1.1
        · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ h
          simp only [Pd, Finset.mem_filter] at h₁ h₂
          dsimp only at h
          exact Prod.ext h (by rw [← h₁.2, h, h₂.2])
        · intro i hi
          refine ⟨(i, i), ?_, rfl⟩
          simp only [Pd, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hi, hi⟩, trivial⟩
        · intro ⟨i, j⟩ hp
          simp only [Pd, Finset.mem_filter] at hp
          rw [hp.2, sq]
      have hpart : ∑ p ∈ S₁ ×ˢ S₁, b p.1 * b p.2 =
          (∑ p ∈ P₁, b p.1 * b p.2) + (∑ p ∈ P₂, b p.1 * b p.2) + (∑ p ∈ Pd, b p.1 * b p.2) := by
        have hdisj12 : Disjoint P₁ P₂ := by
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          simp only [P₁, P₂, Finset.mem_filter] at h1 h2
          exact lt_asymm h1.2 h2.2
        have hdisj12d : Disjoint (P₁ ∪ P₂) Pd := by
          refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
          simp only [P₁, P₂, Pd, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with h1 | h1
          · exact h1.2.ne h2.2
          · exact h1.2.ne' h2.2
        have hunion : P₁ ∪ P₂ ∪ Pd = S₁ ×ˢ S₁ := by
          ext p
          simp only [P₁, P₂, Pd, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h
            rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
            · exact Or.inl (Or.inl ⟨h, hlt⟩)
            · exact Or.inr ⟨h, heq⟩
            · exact Or.inl (Or.inr ⟨h, hgt⟩)
        rw [← hunion, Finset.sum_union hdisj12d, Finset.sum_union hdisj12]
      rw [← hP1, hpart, hswap, hdiag]
      ring
    rw [← hpair]; ring
  have hpart2 :
      (1 / 2 : ℝ) * ∑ i ∈ S₃, ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1),
          cII (asympVolG) g d i a₁ ((d i - 2).toNat - a₁) =
        (fac / 16) * ((∑ i ∈ S₃, b i ^ 2) - 3 * ∑ i ∈ S₃, b i) := by
    have hinner : ∀ i ∈ S₃,
        ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1),
          cII (asympVolG) g d i a₁ ((d i - 2).toNat - a₁) =
          (fac / 8) * (b i ^ 2 - 3 * b i) := by
      intro i hi
      simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hconst : ∀ a₁ ∈ Finset.range ((d i - 2).toNat + 1),
          cII (asympVolG) g d i a₁ ((d i - 2).toNat - a₁) = (fac / 8) * b i := by
        intro a₁ ha₁
        rw [Finset.mem_range] at ha₁
        have hadd : a₁ + ((d i - 2).toNat - a₁) = (d i - 2).toNat := by omega
        unfold cII
        dsimp only [asympVolG]
        rw [hadd, hfac, asympVol_dropFour_div hs.1 hi]
        have hcast : ((d i - 2).toNat : ℝ) = ((d i - 2 : ℤ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ d i - 2))
        have hnz : ((d i - 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : d i - 2 ≠ 0)
        rw [hcast]
        dsimp only [fac, b]
        field_simp [hnz]
        ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcast : (((d i - 2).toNat + 1 : ℕ) : ℝ) = b i - 3 := by
        have ht : ((d i - 2).toNat : ℝ) = ((d i - 2 : ℤ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ d i - 2))
        push_cast
        rw [ht]
        dsimp only [b]
        push_cast
        ring
      rw [hcast]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  unfold configSum
  change (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), cI (asympVolG) g d p.1 p.2) +
      (1 / 2 : ℝ) * ∑ i ∈ S₃, ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1),
        cII (asympVolG) g d i a₁ ((d i - 2).toNat - a₁) = _
  rw [hpart1, hpart2]
  dsimp only [fac, b]
  ring

private lemma log_div_le_two_div_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x / x ≤ 2 / Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hlog : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hspos
  have hlog2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hxpos.le]
    ring
  have hbound : Real.log x ≤ 2 * Real.sqrt x := by linarith
  calc Real.log x / x
      ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hbound hxpos.le
    _ = 2 / Real.sqrt x := by
        rw [div_eq_div_iff hxpos.ne' hspos.ne']
        nlinarith [Real.sq_sqrt hxpos.le]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_11702.main := by
  intro Vol cArea hVol hConf ε hε
  let η : ℝ := min (1 / 4) (ε / 16)
  have hηpos : 0 < η := lt_min (by norm_num) (by linarith)
  have hηle : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 16 := min_le_right _ _
  let δ : ℝ := η / 4
  have hδpos : 0 < δ := by dsimp only [δ]; linarith
  have hδle : δ ≤ 1 / 16 := by dsimp only [δ]; linarith
  obtain ⟨G₁, hG₁⟩ := hVol δ hδpos
  obtain ⟨G₂, hG₂⟩ := hConf η hηpos
  obtain ⟨K, hK⟩ := exists_nat_gt ((100 / η) ^ 2)
  let G : ℕ := max (max (G₁ + 1) G₂) (max K 10)
  refine ⟨G, ?_⟩
  intro g hg n d hs hlogn
  have hg1 : G₁ ≤ g - 1 := by
    have : G₁ + 1 ≤ g := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hg
    omega
  have hg0 : G₁ ≤ g := by omega
  have hg2 : G₂ ≤ g := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hg
  have hgK : K ≤ g := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hg
  have hg10 : 10 ≤ g := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hg
  have hVpos : ∀ {m : ℕ} (d' : Fin m → ℤ), ∀ g' ≥ G₁, IsStratum g' d' →
      1 - δ ≤ Vol g' d' / asympVol d' ∧ Vol g' d' / asympVol d' ≤ 1 + δ := by
    intro m d' g' hg' hs'
    have h := hG₁ g' hg' d' hs'
    rw [abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  have hVg_bounds := hVpos d g hg0 hs
  have hVg_pos : 0 < Vol g d := by
    have ha := asympVol_pos hs.1
    have h1 : 0 < Vol g d / asympVol d := by linarith [hVg_bounds.1]
    exact (div_pos_iff_of_pos_right ha).mp h1
  have hratio_bounds : ∀ {m : ℕ} (d' : Fin m → ℤ), IsStratum (g - 1) d' →
      1 - η ≤ (Vol (g - 1) d' / Vol g d) / (asympVol d' / asympVol d) ∧
        (Vol (g - 1) d' / Vol g d) / (asympVol d' / asympVol d) ≤ 1 + η := by
    intro m d' hs'
    have hb := hVpos d' (g - 1) hg1 hs'
    have ha' : 0 < asympVol d' := asympVol_pos hs'.1
    have ha : 0 < asympVol d := asympVol_pos hs.1
    have hVg_ne : Vol g d ≠ 0 := hVg_pos.ne'
    have hrewrite : (Vol (g - 1) d' / Vol g d) / (asympVol d' / asympVol d) =
        (Vol (g - 1) d' / asympVol d') / (Vol g d / asympVol d) := by
      field_simp [ha'.ne', ha.ne', hVg_ne]
    rw [hrewrite]
    have hd_pos : 0 < Vol g d / asympVol d := by linarith [hVg_bounds.1]
    constructor
    · rw [le_div_iff₀ hd_pos]
      have h1 : (1 - η) * (1 + δ) ≤ 1 - δ := by
        have hsq : 0 ≤ η * η := mul_nonneg hηpos.le hηpos.le
        dsimp only [δ]; linarith only [hηpos, hsq]
      have h2 := mul_le_mul_of_nonneg_left hVg_bounds.2 (by linarith only [hηle] : 0 ≤ 1 - η)
      linarith only [hb.1, h1, h2]
    · rw [div_le_iff₀ hd_pos]
      have h1 : 1 + δ ≤ (1 + η) * (1 - δ) := by
        have hsq : η * η ≤ η := by
          have := mul_le_mul_of_nonneg_left (show η ≤ 1 by linarith only [hηle]) hηpos.le
          linarith only [this]
        dsimp only [δ]; linarith only [hηpos, hsq]
      have h2 := mul_le_mul_of_nonneg_left hVg_bounds.1 (by linarith only [hηpos] : 0 ≤ 1 + η)
      linarith only [hb.2, h1, h2]
  have hcI_bound : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2),
      (1 - η) * cI (asympVolG) g d p.1 p.2 ≤ cI Vol g d p.1 p.2 ∧
        cI Vol g d p.1 p.2 ≤ (1 + η) * cI (asympVolG) g d p.1 p.2 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hlt, h1, h2⟩
    have hs' := isStratum_dropTwo hs (by omega) hlt.ne h1 h2
    have hr := hratio_bounds (dropTwo d p.1 p.2) hs'
    have ha_pos : 0 < asympVol (dropTwo d p.1 p.2) / asympVol d :=
      div_pos (asympVol_pos hs'.1) (asympVol_pos hs.1)
    have hpref_nn : 0 ≤ ((Nat.factorial (2 * g + n - 5) : ℝ) / (Nat.factorial (2 * g + n - 3) : ℝ)) *
        (2 * (d p.1 : ℝ) * (d p.2 : ℝ)) := by
      have hd1 : (0 : ℝ) ≤ (d p.1 : ℝ) := by exact_mod_cast (by omega : 0 ≤ d p.1)
      have hd2 : (0 : ℝ) ≤ (d p.2 : ℝ) := by exact_mod_cast (by omega : 0 ≤ d p.2)
      positivity
    have heq1 : (1 - η) * (asympVol (dropTwo d p.1 p.2) / asympVol d) ≤
        Vol (g - 1) (dropTwo d p.1 p.2) / Vol g d := (le_div_iff₀ ha_pos).mp hr.1
    have heq2 : Vol (g - 1) (dropTwo d p.1 p.2) / Vol g d ≤
        (1 + η) * (asympVol (dropTwo d p.1 p.2) / asympVol d) := (div_le_iff₀ ha_pos).mp hr.2
    unfold cI
    dsimp only [asympVolG]
    have hmul_lo := mul_le_mul_of_nonneg_left heq1 hpref_nn
    have hmul_hi := mul_le_mul_of_nonneg_left heq2 hpref_nn
    exact ⟨by linarith, by linarith⟩
  have hcII_bound : ∀ i ∈ Finset.univ.filter (fun i : Fin n => 3 ≤ d i),
      ∀ a₁ ∈ Finset.range ((d i - 2).toNat + 1),
      (1 - η) * cII (asympVolG) g d i a₁ ((d i - 2).toNat - a₁) ≤
          cII Vol g d i a₁ ((d i - 2).toNat - a₁) ∧
        cII Vol g d i a₁ ((d i - 2).toNat - a₁) ≤
          (1 + η) * cII (asympVolG) g d i a₁ ((d i - 2).toNat - a₁) := by
    intro i hi a₁ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hs' := isStratum_dropFour hs (by omega) hi
    have hr := hratio_bounds (dropFour d i) hs'
    have ha_pos : 0 < asympVol (dropFour d i) / asympVol d :=
      div_pos (asympVol_pos hs'.1) (asympVol_pos hs.1)
    have hpref_nn : 0 ≤ ((Nat.factorial (2 * g + n - 5) : ℝ) / (Nat.factorial (2 * g + n - 3) : ℝ)) *
        (2 * ((a₁ + ((d i - 2).toNat - a₁) : ℕ) : ℝ)) := by positivity
    have heq1 : (1 - η) * (asympVol (dropFour d i) / asympVol d) ≤
        Vol (g - 1) (dropFour d i) / Vol g d := (le_div_iff₀ ha_pos).mp hr.1
    have heq2 : Vol (g - 1) (dropFour d i) / Vol g d ≤
        (1 + η) * (asympVol (dropFour d i) / asympVol d) := (div_le_iff₀ ha_pos).mp hr.2
    unfold cII
    dsimp only [asympVolG]
    have hmul_lo := mul_le_mul_of_nonneg_left heq1 hpref_nn
    have hmul_hi := mul_le_mul_of_nonneg_left heq2 hpref_nn
    exact ⟨by linarith, by linarith⟩
  have hcfg_bounds :
      (1 - η) * configSum (asympVolG) g d ≤ configSum Vol g d ∧
        configSum Vol g d ≤ (1 + η) * configSum (asympVolG) g d := by
    unfold configSum
    have hs1_lo : (1 - η) * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), cI (asympVolG) g d p.1 p.2 ≤
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), cI Vol g d p.1 p.2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p hp => (hcI_bound p hp).1
    have hs1_hi : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), cI Vol g d p.1 p.2 ≤
        (1 + η) * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
          p.1 < p.2 ∧ 1 ≤ d p.1 ∧ 1 ≤ d p.2), cI (asympVolG) g d p.1 p.2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p hp => (hcI_bound p hp).2
    have hs2_lo : (1 - η) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => 3 ≤ d i),
          ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1), cII (asympVolG) g d i a₁ ((d i - 2).toNat - a₁) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 3 ≤ d i),
          ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1), cII Vol g d i a₁ ((d i - 2).toNat - a₁) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a₁ ha₁ => (hcII_bound i hi a₁ ha₁).1
    have hs2_hi : ∑ i ∈ Finset.univ.filter (fun i : Fin n => 3 ≤ d i),
          ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1), cII Vol g d i a₁ ((d i - 2).toNat - a₁) ≤
        (1 + η) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => 3 ≤ d i),
          ∑ a₁ ∈ Finset.range ((d i - 2).toNat + 1), cII (asympVolG) g d i a₁ ((d i - 2).toNat - a₁) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a₁ ha₁ => (hcII_bound i hi a₁ ha₁).2
    constructor <;> linarith
  -- Now bound `4 * configSum (asympVolG) g d` close to `1`
  let S₁ := Finset.univ.filter (fun i : Fin n => 1 ≤ d i)
  let S₃ := Finset.univ.filter (fun i : Fin n => 3 ≤ d i)
  let b : Fin n → ℝ := fun i => ((d i + 2 : ℤ) : ℝ)
  let dim : ℝ := ((2 * g + n - 2 : ℕ) : ℝ)
  let B : ℝ := 2 * dim
  have hB_eq : ∑ i : Fin n, b i = B := by
    have hsum : ∑ i : Fin n, (d i + 2) = (∑ i : Fin n, d i) + 2 * (n : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    have hBint : (∑ i : Fin n, (d i + 2)) = 2 * ((2 * g + n - 2 : ℕ) : ℤ) := by
      rw [hsum, hs.2]; omega
    have := congrArg (fun z : ℤ => (z : ℝ)) hBint
    simpa [b, B, dim] using this
  have hb_pos : ∀ i : Fin n, 1 ≤ b i := by
    intro i; dsimp only [b]; exact_mod_cast (by linarith [hs.1 i] : (1 : ℤ) ≤ d i + 2)
  have hS1_le_B : ∑ i ∈ S₁, b i ≤ B := by
    rw [← hB_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by linarith [hb_pos i]
  have hS1_nn : 0 ≤ ∑ i ∈ S₁, b i := Finset.sum_nonneg fun i _ => by linarith [hb_pos i]
  have hB_sub_S1 : B - ∑ i ∈ S₁, b i ≤ 2 * (n : ℝ) := by
    rw [← hB_eq, ← Finset.sum_sdiff (Finset.filter_subset (fun i : Fin n => 1 ≤ d i) Finset.univ)]
    have hdiff_le : ∀ i ∈ Finset.univ \ S₁, b i ≤ 2 := by
      intro i hi
      simp only [S₁, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_le] at hi
      dsimp only [b]
      exact_mod_cast (by omega : d i + 2 ≤ 2)
    have h1 := Finset.sum_le_sum hdiff_le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : ((Finset.univ \ S₁).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp))
    linarith
  have hQ_sub : (∑ i ∈ S₁, b i ^ 2) - (∑ i ∈ S₃, b i ^ 2) ≤ 16 * (n : ℝ) := by
    have hsub : S₃ ⊆ S₁ := fun i hi => by
      simp only [S₁, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    have hsd := Finset.sum_sdiff (f := fun i => b i ^ 2) hsub
    have hdiff_le : ∀ i ∈ S₁ \ S₃, b i ^ 2 ≤ 16 := by
      intro i hi
      simp only [S₁, S₃, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      have hlo : (0 : ℝ) ≤ b i := by linarith [hb_pos i]
      have hhi : b i ≤ 4 := by dsimp only [b]; exact_mod_cast (by omega : d i + 2 ≤ 4)
      nlinarith
    have h1 := Finset.sum_le_sum hdiff_le
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : ((S₁ \ S₃).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp))
    linarith
  have hQ_nn : 0 ≤ (∑ i ∈ S₁, b i ^ 2) - (∑ i ∈ S₃, b i ^ 2) := by
    have hsub : S₃ ⊆ S₁ := fun i hi => by
      simp only [S₁, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    linarith [Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => b i ^ 2) hsub fun i _ _ => sq_nonneg _]
  have hS3_le_B : ∑ i ∈ S₃, b i ≤ B := by
    rw [← hB_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by linarith [hb_pos i]
  have hS3_nn : 0 ≤ ∑ i ∈ S₃, b i := Finset.sum_nonneg fun i _ => by linarith [hb_pos i]
  let T : ℝ := (∑ i ∈ S₁, b i) ^ 2 - (∑ i ∈ S₁, b i ^ 2) + (∑ i ∈ S₃, b i ^ 2) - 3 * (∑ i ∈ S₃, b i)
  have hT_abs : |T - B ^ 2| ≤ 4 * (n : ℝ) * B + 16 * (n : ℝ) + 3 * B := by
    have hdiff : T - B ^ 2 = -((B - ∑ i ∈ S₁, b i) * (B + ∑ i ∈ S₁, b i)) -
        ((∑ i ∈ S₁, b i ^ 2) - (∑ i ∈ S₃, b i ^ 2)) - 3 * (∑ i ∈ S₃, b i) := by
      dsimp only [T]; ring
    have hBnn : 0 ≤ B := by dsimp only [B, dim]; positivity
    have hterm1_nn : 0 ≤ (B - ∑ i ∈ S₁, b i) * (B + ∑ i ∈ S₁, b i) :=
      mul_nonneg (sub_nonneg.mpr hS1_le_B) (add_nonneg hBnn hS1_nn)
    have hterm1_le : (B - ∑ i ∈ S₁, b i) * (B + ∑ i ∈ S₁, b i) ≤ 4 * (n : ℝ) * B := by
      calc (B - ∑ i ∈ S₁, b i) * (B + ∑ i ∈ S₁, b i)
          ≤ (2 * (n : ℝ)) * (2 * B) :=
            mul_le_mul hB_sub_S1 (by linarith) (add_nonneg hBnn hS1_nn) (by positivity)
        _ = 4 * (n : ℝ) * B := by ring
    have hnonneg_all : 0 ≤ 4 * (n : ℝ) * B + 16 * (n : ℝ) + 3 * B := by positivity
    rw [hdiff, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdim_ge : 2 * (g : ℝ) - 2 ≤ dim := by
    have : 2 * g - 2 ≤ 2 * g + n - 2 := by omega
    have hcast : ((2 * g - 2 : ℕ) : ℝ) ≤ dim := by dsimp only [dim]; exact_mod_cast this
    have hsub : ((2 * g - 2 : ℕ) : ℝ) = 2 * (g : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * g)]; push_cast; ring
    linarith
  have hg_real : (10 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg10
  have hdim_ge_g : (g : ℝ) ≤ dim := by linarith
  have hB_ge : 2 * (g : ℝ) ≤ B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hlog_bound : (n : ℝ) ≤ Real.log (g : ℝ) := by
    have h1 : Real.log ((g : ℝ) - 1) ≤ Real.log (g : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  have hsqrt_gt : 100 / η < Real.sqrt (g : ℝ) := by
    have hgK_r : (K : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgK
    have hsq : (100 / η) ^ 2 < (g : ℝ) := lt_of_lt_of_le hK hgK_r
    have hpos : 0 ≤ 100 / η := by positivity
    exact (Real.lt_sqrt hpos).mpr hsq
  have hinv_sqrt : 1 / Real.sqrt (g : ℝ) < η / 100 := by
    have hspos : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr (by linarith)
    rw [div_lt_div_iff₀ hspos (by norm_num)]
    have := (div_lt_iff₀ hηpos).mp hsqrt_gt
    linarith
  have hn_div_B : (n : ℝ) / B ≤ η / 100 := by
    have h1 : (n : ℝ) / B ≤ Real.log (g : ℝ) / (2 * (g : ℝ)) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      calc (n : ℝ) / B ≤ Real.log (g : ℝ) / B := div_le_div_of_nonneg_right hlog_bound hB_pos.le
        _ ≤ Real.log (g : ℝ) / (2 * (g : ℝ)) :=
            div_le_div_of_nonneg_left (le_trans hn_nn hlog_bound) (by linarith) hB_ge
    have h2 : Real.log (g : ℝ) / (2 * (g : ℝ)) ≤ 1 / Real.sqrt (g : ℝ) := by
      have hlg := log_div_le_two_div_sqrt (by linarith : (1 : ℝ) ≤ (g : ℝ))
      have heq1 : Real.log (g : ℝ) / (2 * (g : ℝ)) = (1 / 2 : ℝ) * (Real.log (g : ℝ) / (g : ℝ)) := by ring
      have heq2 : (1 : ℝ) / Real.sqrt (g : ℝ) = (1 / 2 : ℝ) * (2 / Real.sqrt (g : ℝ)) := by ring
      linarith
    linarith
  have hinv_B : 1 / B ≤ η / 100 := by
    have hspos : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsg : Real.sqrt (g : ℝ) ≤ 2 * (g : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (g : ℝ) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
      have hsq : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt (by linarith)
      have hle : Real.sqrt (g : ℝ) * 1 ≤ Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hspos.le
      linarith
    calc 1 / B ≤ 1 / (2 * (g : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hB_ge
      _ ≤ 1 / Real.sqrt (g : ℝ) := div_le_div_of_nonneg_left (by norm_num) hspos hsg
      _ ≤ η / 100 := hinv_sqrt.le
  have hT_div_B2 : |T / B ^ 2 - 1| ≤ η / 4 := by
    have h1 : |T / B ^ 2 - 1| = |T - B ^ 2| / B ^ 2 := by
      rw [show T / B ^ 2 - 1 = (T - B ^ 2) / B ^ 2 by field_simp [hB_pos.ne']]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hB_pos)]
    rw [h1]
    have h2 : |T - B ^ 2| / B ^ 2 ≤ 4 * ((n : ℝ) / B) + 16 * ((n : ℝ) / B) * (1 / B) + 3 * (1 / B) := by
      have : (4 * (n : ℝ) * B + 16 * (n : ℝ) + 3 * B) / B ^ 2 =
          4 * ((n : ℝ) / B) + 16 * ((n : ℝ) / B) * (1 / B) + 3 * (1 / B) := by
        field_simp [hB_pos.ne']
      rw [← this]
      exact div_le_div_of_nonneg_right hT_abs (sq_nonneg B)
    have h3 : (n : ℝ) / B ≤ η / 100 := hn_div_B
    have h4 : 1 / B ≤ η / 100 := hinv_B
    have hnn1 : 0 ≤ (n : ℝ) / B := by positivity
    have hnn2 : 0 ≤ 1 / B := by positivity
    have hprod : ((n : ℝ) / B) * (1 / B) ≤ (η / 100) * (η / 100) :=
      mul_le_mul h3 h4 hnn2 (by linarith)
    have hηsq : η * η ≤ η := by
      have := mul_le_mul_of_nonneg_left (show η ≤ 1 by linarith) hηpos.le
      linarith
    linarith
  -- Now relate `4 * configSum (asympVolG) g d` to `T / B ^ 2`
  have hcs_eq : 4 * configSum (asympVolG) g d =
      (dim ^ 2 / (((2 * g + n - 4 : ℕ) : ℝ) * ((2 * g + n - 3 : ℕ) : ℝ))) * (T / B ^ 2) := by
    rw [asympConfigSum_eq hs (by omega)]
    have ha_ne : ((2 * g + n - 4 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * g + n - 4 ≠ 0)
    have hb_ne : ((2 * g + n - 3 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * g + n - 3 ≠ 0)
    have hdim_ne : dim ≠ 0 := by dsimp only [B] at hB_pos; linarith
    dsimp only [T, B, b]
    field_simp [ha_ne, hb_ne, hdim_ne]
    ring
  have hdim_ratio : 1 ≤ dim ^ 2 / (((2 * g + n - 4 : ℕ) : ℝ) * ((2 * g + n - 3 : ℕ) : ℝ)) ∧
      dim ^ 2 / (((2 * g + n - 4 : ℕ) : ℝ) * ((2 * g + n - 3 : ℕ) : ℝ)) ≤ 1 + η / 4 := by
    have ha_eq : ((2 * g + n - 4 : ℕ) : ℝ) = dim - 2 := by
      dsimp only [dim]
      have : 2 * g + n - 2 = (2 * g + n - 4) + 2 := by omega
      rw [this]; push_cast; ring
    have hb_eq : ((2 * g + n - 3 : ℕ) : ℝ) = dim - 1 := by
      dsimp only [dim]
      have : 2 * g + n - 2 = (2 * g + n - 3) + 1 := by omega
      rw [this]; push_cast; ring
    rw [ha_eq, hb_eq]
    have hdim10 : (10 : ℝ) ≤ dim := by linarith
    have hden_pos : 0 < (dim - 2) * (dim - 1) := mul_pos (by linarith) (by linarith)
    constructor
    · rw [le_div_iff₀ hden_pos]
      have hexp : (dim - 2) * (dim - 1) = dim ^ 2 - 3 * dim + 2 := by ring
      linarith only [hexp, hdim10]
    · rw [div_le_iff₀ hden_pos]
      have hdim_pos : 0 < dim := by linarith only [hdim10]
      have hdim_inv : 1 / dim ≤ 2 * (η / 100) := by
        dsimp only [B] at hinv_B
        have hrew : 1 / dim = 2 * (1 / (2 * dim)) := by field_simp [hdim_pos.ne']
        linarith only [hrew, hinv_B]
      have h2 : 1 ≤ (η / 50) * dim := by
        have htmp := (div_le_iff₀ hdim_pos).mp hdim_inv
        linarith only [htmp]
      have h3 : (1 / 2 : ℝ) * dim ≤ dim - 2 := by linarith only [hdim10]
      have h4 : (1 / 2 : ℝ) * dim ≤ dim - 1 := by linarith only [hdim10]
      have h5 : (1 / 4 : ℝ) * dim ^ 2 ≤ (dim - 2) * (dim - 1) := by
        have htmp := mul_le_mul h3 h4 (by linarith only [hdim10]) (by linarith only [hdim10])
        linarith only [htmp]
      have h6 : 3 * dim ≤ (η / 16) * dim ^ 2 := by
        have htmp := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * dim by linarith only [hdim10])
        have hnn : 0 ≤ η * dim ^ 2 := mul_nonneg hηpos.le (sq_nonneg dim)
        linarith only [htmp, hnn]
      have h7 : (η / 16) * dim ^ 2 ≤ (η / 4) * ((dim - 2) * (dim - 1)) := by
        have htmp := mul_le_mul_of_nonneg_left h5 (by linarith only [hηpos] : 0 ≤ η / 4)
        linarith only [htmp]
      have hexp : (dim - 2) * (dim - 1) = dim ^ 2 - 3 * dim + 2 := by ring
      linarith only [hexp, h6, h7]
  have h4cs_bounds : 1 - η / 2 ≤ 4 * configSum (asympVolG) g d ∧
      4 * configSum (asympVolG) g d ≤ 1 + η := by
    rw [hcs_eq]
    have hTlo : 1 - η / 4 ≤ T / B ^ 2 := by linarith only [(abs_le.mp hT_div_B2).1]
    have hThi : T / B ^ 2 ≤ 1 + η / 4 := by linarith only [(abs_le.mp hT_div_B2).2]
    have hlo1 : (1 - η / 4) * 1 ≤ (T / B ^ 2) * (dim ^ 2 / (((2 * g + n - 4 : ℕ) : ℝ) * ((2 * g + n - 3 : ℕ) : ℝ))) :=
      mul_le_mul hTlo hdim_ratio.1 zero_le_one (by linarith only [hTlo, hηle])
    have hlo : 1 - η / 4 ≤ (dim ^ 2 / (((2 * g + n - 4 : ℕ) : ℝ) * ((2 * g + n - 3 : ℕ) : ℝ))) * (T / B ^ 2) := by
      rw [mul_comm] at hlo1; linarith only [hlo1]
    have hhi : (dim ^ 2 / (((2 * g + n - 4 : ℕ) : ℝ) * ((2 * g + n - 3 : ℕ) : ℝ))) * (T / B ^ 2) ≤ (1 + η / 4) * (1 + η / 4) :=
      mul_le_mul hdim_ratio.2 hThi (by linarith only [hTlo, hηle]) (by linarith only [hηpos])
    have hηsq : η * η ≤ η := by
      have := mul_le_mul_of_nonneg_left (show η ≤ 1 by linarith only [hηle]) hηpos.le; linarith only [this]
    exact ⟨by linarith only [hlo, hηpos], by linarith only [hhi, hηsq, hηpos]⟩
  have h4cfg_bounds : 1 - 2 * η ≤ 4 * configSum Vol g d ∧
      4 * configSum Vol g d ≤ 1 + 3 * η := by
    have hlo := mul_le_mul_of_nonneg_left h4cs_bounds.1 (by linarith only [hηle] : 0 ≤ 1 - η)
    have hhi := mul_le_mul_of_nonneg_left h4cs_bounds.2 (by linarith only [hηpos] : 0 ≤ 1 + η)
    have hηnn : 0 ≤ η * η := mul_nonneg hηpos.le hηpos.le
    have hηsq : η * η ≤ η := by
      have := mul_le_mul_of_nonneg_left (show η ≤ 1 by linarith only [hηle]) hηpos.le; linarith only [this]
    exact ⟨by linarith only [hcfg_bounds.1, hlo, hηpos, hηnn], by linarith only [hcfg_bounds.2, hhi, hηpos, hηsq]⟩
  have hcfg_pos : 0 < configSum Vol g d := by linarith only [h4cfg_bounds.1, hηle]
  have hcA := hG₂ g hg2 d hs hlogn
  rw [abs_lt] at hcA
  have hrew : cArea g d / (1 / 4 : ℝ) = (cArea g d / configSum Vol g d) * (4 * configSum Vol g d) := by
    field_simp [hcfg_pos.ne']
  rw [hrew, abs_lt]
  have hlo : (1 - η) * (1 - 2 * η) ≤ (cArea g d / configSum Vol g d) * (4 * configSum Vol g d) :=
    mul_le_mul (by linarith only [hcA.1]) h4cfg_bounds.1 (by linarith only [hηle]) (by linarith only [hcA.1, hηle])
  have hhi : (cArea g d / configSum Vol g d) * (4 * configSum Vol g d) ≤ (1 + η) * (1 + 3 * η) :=
    mul_le_mul (by linarith only [hcA.2]) h4cfg_bounds.2 (by linarith only [hcfg_pos]) (by linarith only [hηpos])
  have hηnn : 0 ≤ η * η := mul_nonneg hηpos.le hηpos.le
  have hηsq : η * η ≤ η := by
    have := mul_le_mul_of_nonneg_left (show η ≤ 1 by linarith only [hηle]) hηpos.le; linarith only [this]
  exact ⟨by linarith only [hlo, hηpos, hηnn, hηε], by linarith only [hhi, hηpos, hηsq, hηε]⟩
