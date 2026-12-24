import OMAReductions.R_arxiv_2405_09134_R3

-- Step arxiv-2405.09134.R3.H2: hypothesis H2 of reduction arxiv-2405.09134.R3
-- Credit: @para1lel

open Finset OMA.S_arxiv_2405_09134

private def signVal (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma signVal_mul_le_abs (b : Bool) (a : ℝ) : signVal b * a ≤ |a| := by
  cases b
  · simp only [signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    exact neg_le_abs a
  · simp only [signVal, ↓reduceIte, one_mul]
    exact le_abs_self a

private lemma abs_eq_signVal_mul (a : ℝ) :
    |a| = signVal (decide (0 ≤ a)) * a := by
  by_cases h : 0 ≤ a
  · simp [signVal, h, abs_of_nonneg h]
  · have hlt : a < 0 := lt_of_not_ge h
    simp [signVal, h, abs_of_neg hlt]

private lemma halfspace_convex {n : ℕ} (x : Lattice n) (σ : Fin n → Bool) (r : ℝ) :
    Convex ℝ {z : Fin n → ℝ | (∑ i, signVal (σ i) * (z i - (x i : ℝ))) ≤ r} := by
  intro u hu v hv a b ha hb hab
  change (∑ i, signVal (σ i) * ((a * u i + b * v i) - (x i : ℝ))) ≤ r
  have hrew :
      (∑ i, signVal (σ i) * ((a * u i + b * v i) - (x i : ℝ))) =
        a * (∑ i, signVal (σ i) * (u i - (x i : ℝ))) +
        b * (∑ i, signVal (σ i) * (v i - (x i : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hx : (x i : ℝ) = a * (x i : ℝ) + b * (x i : ℝ) := by
      rw [← add_mul, hab, one_mul]
    calc
      signVal (σ i) * ((a * u i + b * v i) - (x i : ℝ)) =
          signVal (σ i) * ((a * u i + b * v i) - (a * (x i : ℝ) + b * (x i : ℝ))) := by
        rw [← hx]
      _ = a * (signVal (σ i) * (u i - (x i : ℝ))) +
          b * (signVal (σ i) * (v i - (x i : ℝ))) := by
        ring
  rw [hrew]
  have h1 : a * (∑ i, signVal (σ i) * (u i - (x i : ℝ))) ≤ a * r :=
    mul_le_mul_of_nonneg_left hu ha
  have h2 : b * (∑ i, signVal (σ i) * (v i - (x i : ℝ))) ≤ b * r :=
    mul_le_mul_of_nonneg_left hv hb
  calc
    a * (∑ i, signVal (σ i) * (u i - (x i : ℝ))) +
        b * (∑ i, signVal (σ i) * (v i - (x i : ℝ))) ≤ a * r + b * r := add_le_add h1 h2
    _ = (a + b) * r := (add_mul a b r).symm
    _ = r := by rw [hab, one_mul]

private lemma sum_shift_coord {n : ℕ} (z₀ : Fin n → ℝ) (x : Lattice n) (σ : Fin n → Bool)
    (i0 : Fin n) (δ : ℝ) :
    (∑ i, signVal (σ i) * (Function.update z₀ i0 (z₀ i0 + δ) i - (x i : ℝ))) =
      (∑ i, signVal (σ i) * (z₀ i - (x i : ℝ))) + signVal (σ i0) * δ := by
  have hsub :
      (∑ i, signVal (σ i) * (Function.update z₀ i0 (z₀ i0 + δ) i - (x i : ℝ))) -
        (∑ i, signVal (σ i) * (z₀ i - (x i : ℝ))) =
      signVal (σ i0) * δ := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i0]
    · simp only [Function.update_self]
      ring
    · intro i _ hi
      simp [Function.update_of_ne hi]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  linarith

theorem OMA.solution : OMA.R_arxiv_2405_09134_R3.H2 := by
  classical
  intro n t hn heven S g hA
  let i0 : Fin n := ⟨0, hn⟩
  let P : Finset (Lattice n × (Fin n → Bool)) := S ×ˢ (Finset.univ : Finset (Fin n → Bool))
  let F : Lattice n × (Fin n → Bool) → Set (Fin n → ℝ) := fun p =>
    {z : Fin n → ℝ | (∑ i, signVal (p.2 i) * (z i - (p.1 i : ℝ))) ≤ (t : ℝ) - g / 2}
  have hInter : (⋂ p ∈ P, F p).Nonempty := by
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun p _ => halfspace_convex p.1 p.2 ((t : ℝ) - g / 2)) ?_
    intro I hIsub hIcard
    simp only [Module.finrank_pi, Fintype.card_fin] at hIcard
    let Ipos : Finset (Lattice n × (Fin n → Bool)) := I.filter (fun p => p.2 i0 = true)
    let Ineg : Finset (Lattice n × (Fin n → Bool)) := I.filter (fun p => p.2 i0 = false)
    have hsplit : Ipos.card + Ineg.card = I.card := by
      have hdisj : Disjoint Ipos Ineg := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_filter.mp hp1).2
        have h2 := (Finset.mem_filter.mp hp2).2
        rw [h1] at h2
        exact Bool.noConfusion h2
      have hunion : Ipos ∪ Ineg = I := by
        ext p
        simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter]
        cases h : p.2 i0 <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcases : Ipos.card ≤ n / 2 ∨ Ineg.card ≤ n / 2 := by
      rcases heven with ⟨m, rfl⟩
      omega
    rcases hcases with hpos | hneg
    · let A : Finset (Lattice n) := Ipos.image Prod.fst
      have hAS : A ⊆ S := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (hIsub (Finset.mem_filter.mp hp).1)).1
      have hAcard : A.card ≤ n / 2 := Finset.card_image_le.trans hpos
      obtain ⟨z₀, hzS, hzA⟩ := hA A hAS hAcard
      refine ⟨Function.update z₀ i0 (z₀ i0 + g / 2), Set.mem_iInter₂.mpr fun p hp => ?_⟩
      change (∑ i, signVal (p.2 i) *
        (Function.update z₀ i0 (z₀ i0 + g / 2) i - (p.1 i : ℝ))) ≤ (t : ℝ) - g / 2
      rw [sum_shift_coord]
      have hle_abs :
          (∑ i, signVal (p.2 i) * (z₀ i - (p.1 i : ℝ))) ≤ ∑ i, |z₀ i - (p.1 i : ℝ)| :=
        Finset.sum_le_sum fun i _ => signVal_mul_le_abs (p.2 i) (z₀ i - (p.1 i : ℝ))
      cases hpi0 : p.2 i0
      · have hpS : p.1 ∈ S := (Finset.mem_product.mp (hIsub hp)).1
        have ht : (∑ i, |z₀ i - (p.1 i : ℝ)|) ≤ (t : ℝ) := hzS p.1 hpS
        have hsgn : signVal false = -1 := by simp [signVal]
        rw [hsgn]
        linarith
      · have hpIpos : p ∈ Ipos := Finset.mem_filter.mpr ⟨hp, hpi0⟩
        have hpA : p.1 ∈ A := Finset.mem_image.mpr ⟨p, hpIpos, rfl⟩
        have htg : (∑ i, |z₀ i - (p.1 i : ℝ)|) ≤ (t : ℝ) - g := hzA p.1 hpA
        have hsgn : signVal true = 1 := by simp [signVal]
        rw [hsgn]
        linarith
    · let A : Finset (Lattice n) := Ineg.image Prod.fst
      have hAS : A ⊆ S := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_product.mp (hIsub (Finset.mem_filter.mp hp).1)).1
      have hAcard : A.card ≤ n / 2 := Finset.card_image_le.trans hneg
      obtain ⟨z₀, hzS, hzA⟩ := hA A hAS hAcard
      refine ⟨Function.update z₀ i0 (z₀ i0 - g / 2), Set.mem_iInter₂.mpr fun p hp => ?_⟩
      change (∑ i, signVal (p.2 i) *
        (Function.update z₀ i0 (z₀ i0 - g / 2) i - (p.1 i : ℝ))) ≤ (t : ℝ) - g / 2
      have hupd : Function.update z₀ i0 (z₀ i0 - g / 2) =
          Function.update z₀ i0 (z₀ i0 + -(g / 2)) := by
        simp [sub_eq_add_neg]
      rw [hupd, sum_shift_coord]
      have hle_abs :
          (∑ i, signVal (p.2 i) * (z₀ i - (p.1 i : ℝ))) ≤ ∑ i, |z₀ i - (p.1 i : ℝ)| :=
        Finset.sum_le_sum fun i _ => signVal_mul_le_abs (p.2 i) (z₀ i - (p.1 i : ℝ))
      cases hpi0 : p.2 i0
      · have hpIneg : p ∈ Ineg := Finset.mem_filter.mpr ⟨hp, hpi0⟩
        have hpA : p.1 ∈ A := Finset.mem_image.mpr ⟨p, hpIneg, rfl⟩
        have htg : (∑ i, |z₀ i - (p.1 i : ℝ)|) ≤ (t : ℝ) - g := hzA p.1 hpA
        have hsgn : signVal false = -1 := by simp [signVal]
        rw [hsgn]
        linarith
      · have hpS : p.1 ∈ S := (Finset.mem_product.mp (hIsub hp)).1
        have ht : (∑ i, |z₀ i - (p.1 i : ℝ)|) ≤ (t : ℝ) := hzS p.1 hpS
        have hsgn : signVal true = 1 := by simp [signVal]
        rw [hsgn]
        linarith
  obtain ⟨z, hz⟩ := hInter
  have hzall := Set.mem_iInter₂.mp hz
  refine ⟨z, fun x hx => ?_⟩
  let σ : Fin n → Bool := fun i => decide (0 ≤ z i - (x i : ℝ))
  have hp : (x, σ) ∈ P := Finset.mem_product.mpr ⟨hx, Finset.mem_univ σ⟩
  have hbound : (∑ i, signVal (σ i) * (z i - (x i : ℝ))) ≤ (t : ℝ) - g / 2 := hzall (x, σ) hp
  have heq : (∑ i, |z i - (x i : ℝ)|) = ∑ i, signVal (σ i) * (z i - (x i : ℝ)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact abs_eq_signVal_mul (z i - (x i : ℝ))
  rw [heq]
  exact hbound
