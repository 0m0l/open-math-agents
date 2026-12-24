import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2

-- Step Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R2
-- Credit: @emiliefraipont9-hue

private lemma block_18_zero (a : ℂ) (ha : a ≠ 0) (ha1 : a + 1 ≠ 0)
    (f : Fin 3 → Fin 2 → Fin 3 → ℂ)
    (hw0 : ∀ q : Fin 3, f 0 0 q + a * f 2 0 q = 0)
    (hw1 : ∀ q : Fin 3, f 1 1 q + a * f 2 1 q = 0)
    (hw2 : ∀ q : Fin 3, f 0 0 q + f 0 1 q + a * (f 1 0 q + f 1 1 q) = 0)
    (hv0 : ∀ p : Fin 2, f 0 p 0 + f 0 p 2 + a * (f 2 p 0 + f 2 p 2) = 0)
    (hv1 : ∀ p : Fin 2, f 1 p 1 + f 1 p 2 + a * (f 2 p 1 + f 2 p 2) = 0)
    (hv2 : ∀ p : Fin 2, f 0 p 0 + f 0 p 1 + a * (f 1 p 0 + f 1 p 1) = 0)
    (hu0 : ∀ i : Fin 3, f i 0 0 + f i 0 2 = 0)
    (hu1 : ∀ i : Fin 3, f i 1 1 + f i 1 2 = 0)
    (hu2 : ∀ i : Fin 3, f i 0 0 + f i 0 1 + f i 1 0 + f i 1 1 = 0) :
    ∀ i p q, f i p q = 0 := by
  have h200 : f 2 0 0 = -f 2 0 2 := eq_neg_of_add_eq_zero_left (hu0 2)
  have h002 : f 0 0 2 = -a * f 2 0 2 := by linear_combination hw0 2
  have h000 : f 0 0 0 = a * f 2 0 2 := by linear_combination hw0 0 - a * h200
  have h001 : f 0 0 1 = -a * f 2 0 1 := by linear_combination hw0 1
  have h100 : f 1 0 0 = -f 1 0 2 := eq_neg_of_add_eq_zero_left (hu0 1)
  have h211 : f 2 1 1 = -f 2 1 2 := eq_neg_of_add_eq_zero_left (hu1 2)
  have h112 : f 1 1 2 = -a * f 2 1 2 := by linear_combination hw1 2
  have h111 : f 1 1 1 = a * f 2 1 2 := by linear_combination hw1 1 - a * h211
  have h110 : f 1 1 0 = -a * f 2 1 0 := by linear_combination hw1 0
  have h011 : f 0 1 1 = -f 0 1 2 := eq_neg_of_add_eq_zero_left (hu1 0)
  have hstep1 : a * (a + 1) * (f 2 1 0 - f 2 1 2) = 0 := by
    linear_combination hv2 0 - a * hu2 1 + a * hu2 2 - h000 - h001 + a * h110 + a * h111 - a * h200 - a * h211
  have h210_eq : f 2 1 0 = f 2 1 2 := by
    have hmul : a * (a + 1) ≠ 0 := mul_ne_zero ha ha1
    have hsub : f 2 1 0 - f 2 1 2 = 0 := (mul_eq_zero.mp hstep1).resolve_left hmul
    exact sub_eq_zero.mp hsub
  have h201_eq : f 2 0 1 = f 2 0 2 := by
    linear_combination hu2 2 - h200 - h211 - h210_eq
  have h010_eq : f 0 1 0 = f 0 1 2 := by
    linear_combination hu2 0 - h000 - h001 - h011 + a * h201_eq
  have h101_eq : f 1 0 1 = f 1 0 2 := by
    linear_combination hu2 1 - h100 - h110 - h111 + a * h210_eq
  have h012_eq : 2 * f 0 1 2 = -2 * a * f 2 1 2 := by
    linear_combination hv0 1 - h010_eq - a * h210_eq
  have h102_eq : 2 * f 1 0 2 = -2 * a * f 2 0 2 := by
    linear_combination hv1 0 - h101_eq - a * h201_eq
  have hsum : 2 * a * (a + 1) * (f 2 0 2 + f 2 1 2) = 0 := by
    linear_combination -2 * hw2 2 + 2 * h002 + h012_eq + a * h102_eq + 2 * a * h112
  have hdiff : 2 * a * (a + 1) * (f 2 0 2 - f 2 1 2) = 0 := by
    linear_combination 2 * hw2 0 - 2 * h000 - 2 * h010_eq - h012_eq - 2 * a * h100 + a * h102_eq - 2 * a * h110 + 2 * a * a * h210_eq
  have h2a1 : (2 : ℂ) * a * (a + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) ha1
  have hsum0 : f 2 0 2 + f 2 1 2 = 0 := (mul_eq_zero.mp hsum).resolve_left h2a1
  have hdiff0 : f 2 0 2 - f 2 1 2 = 0 := (mul_eq_zero.mp hdiff).resolve_left h2a1
  have hz02 : f 2 0 2 = 0 := by
    have : (2 : ℂ) * f 2 0 2 = 0 := by linear_combination hsum0 + hdiff0
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hz12 : f 2 1 2 = 0 := by linear_combination hsum0 - hz02
  have hx12 : f 0 1 2 = 0 := by
    have : (2 : ℂ) * f 0 1 2 = 0 := by linear_combination h012_eq - 2 * a * hz12
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hy02 : f 1 0 2 = 0 := by
    have : (2 : ℂ) * f 1 0 2 = 0 := by linear_combination h102_eq - 2 * a * hz02
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hz00 : f 2 0 0 = 0 := by linear_combination h200 - hz02
  have hx02 : f 0 0 2 = 0 := by linear_combination h002 - a * hz02
  have hx00 : f 0 0 0 = 0 := by linear_combination h000 + a * hz02
  have hx01 : f 0 0 1 = 0 := by linear_combination h001 - a * h201_eq - a * hz02
  have hy00 : f 1 0 0 = 0 := by linear_combination h100 - hy02
  have hz11 : f 2 1 1 = 0 := by linear_combination h211 - hz12
  have hy12 : f 1 1 2 = 0 := by linear_combination h112 - a * hz12
  have hy11 : f 1 1 1 = 0 := by linear_combination h111 + a * hz12
  have hy10 : f 1 1 0 = 0 := by linear_combination h110 - a * h210_eq - a * hz12
  have hx11 : f 0 1 1 = 0 := by linear_combination h011 - hx12
  have hz10 : f 2 1 0 = 0 := by linear_combination h210_eq + hz12
  have hz01 : f 2 0 1 = 0 := by linear_combination h201_eq + hz02
  have hx10 : f 0 1 0 = 0 := by linear_combination h010_eq + hx12
  have hy01 : f 1 0 1 = 0 := by linear_combination h101_eq + hy02
  intro i p q
  fin_cases i <;> fin_cases p <;> fin_cases q <;> assumption

private lemma block_12_zero (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab1 : 1 - a * b ≠ 0)
    (f : Fin 3 → Fin 2 → Fin 2 → ℂ)
    (hw0 : ∀ q : Fin 2, f 0 0 q + a * f 2 0 q = 0)
    (hw1 : ∀ q : Fin 2, f 1 1 q + a * f 2 1 q = 0)
    (hw2 : ∀ q : Fin 2, f 0 0 q + f 0 1 q + a * (f 1 0 q + f 1 1 q) = 0)
    (hv0 : ∀ p : Fin 2, f 0 p 0 + b * f 2 p 0 = 0)
    (hv1 : ∀ p : Fin 2, f 1 p 1 + b * f 2 p 1 = 0)
    (hv2 : ∀ p : Fin 2, f 0 p 0 + f 0 p 1 + b * (f 1 p 0 + f 1 p 1) = 0) :
    ∀ i p q, f i p q = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h200 : f 2 0 0 = 0 := by
    have : (b - a) * f 2 0 0 = 0 := by linear_combination hv0 0 - hw0 0
    exact (mul_eq_zero.mp this).resolve_left hba
  have h000 : f 0 0 0 = 0 := by linear_combination hw0 0 - a * h200
  have h211 : f 2 1 1 = 0 := by
    have : (b - a) * f 2 1 1 = 0 := by linear_combination hv1 1 - hw1 1
    exact (mul_eq_zero.mp this).resolve_left hba
  have h111 : f 1 1 1 = 0 := by linear_combination hw1 1 - a * h211
  have h001 : f 0 0 1 = -a * f 2 0 1 := by linear_combination hw0 1
  have h110 : f 1 1 0 = -a * f 2 1 0 := by linear_combination hw1 0
  have h010 : f 0 1 0 = -b * f 2 1 0 := by linear_combination hv0 1
  have h101 : f 1 0 1 = -b * f 2 0 1 := by linear_combination hv1 0
  have hU1 : a * f 1 0 0 = (b + a ^ 2) * f 2 1 0 := by
    linear_combination hw2 0 - h000 - h010 - a * h110
  have hU2 : b * f 1 0 0 = (a + b ^ 2) * f 2 0 1 := by
    linear_combination hv2 0 - h000 - h001 - b * h101
  have hV1 : f 0 1 1 = a * (1 + b) * f 2 0 1 := by
    linear_combination hw2 1 - h001 - a * h101 - a * h111
  have hV2 : f 0 1 1 = b * (1 + a) * f 2 1 0 := by
    linear_combination hv2 1 - h010 - b * h110 - b * h111
  have hX : a * (a - b) * (1 - a * b) * f 2 0 1 = 0 := by
    linear_combination -(1 + a) * (a * hU2 - b * hU1) + (b + a ^ 2) * (hV1 - hV2)
  have hz01 : f 2 0 1 = 0 :=
    (mul_eq_zero.mp hX).resolve_left (mul_ne_zero (mul_ne_zero ha hab') hab1)
  have hY : b * (b - a) * (1 - a * b) * f 2 1 0 = 0 := by
    linear_combination -(1 + b) * (b * hU1 - a * hU2) + (a + b ^ 2) * (hV2 - hV1)
  have hz10 : f 2 1 0 = 0 :=
    (mul_eq_zero.mp hY).resolve_left (mul_ne_zero (mul_ne_zero hb hba) hab1)
  have hV0 : f 0 1 1 = 0 := by linear_combination hV1 + a * (1 + b) * hz01
  have hU0 : f 1 0 0 = 0 := by
    have : b * f 1 0 0 = 0 := by linear_combination hU2 + (a + b ^ 2) * hz01
    exact (mul_eq_zero.mp this).resolve_left hb
  have hx01 : f 0 0 1 = 0 := by linear_combination h001 - a * hz01
  have hy10 : f 1 1 0 = 0 := by linear_combination h110 - a * hz10
  have hx10 : f 0 1 0 = 0 := by linear_combination h010 - b * hz10
  have hy01 : f 1 0 1 = 0 := by linear_combination h101 - b * hz01
  intro i p q
  fin_cases i <;> fin_cases p <;> fin_cases q <;> assumption

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2.H1 := by
  intro k hk b c r D
  have hr : r = 3 * k := by
    have hd : 0 < 3 + b + c - 2 := by omega
    have hmul : 3 * b * c = (3 + b + c - 2) * (3 * k) := by
      dsimp only [b, c]
      have hden : 3 + 2 * k + (2 * k + 1) - 2 = 4 * k + 2 := by omega
      rw [hden]
      ring
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hd).2 hmul.le
    · have hle : 3 * b * c ≤ (3 + b + c - 2) * r := by
        simpa [smul_eq_mul] using le_smul_ceilDiv (b := 3 * b * c) hd
      rw [hmul] at hle
      exact Nat.le_of_mul_le_mul_left hle hd
  have hkD : k < D := by
    dsimp only [D, b, c]
    nlinarith
  have h0D : 0 < D := by omega
  have h1D : 1 < D := by omega
  let e : Fin r ≃ Fin 3 × Fin k := (finCongr hr).trans finProdFinEquiv.symm
  let x : Fin r → Fin 3 → Fin D := fun t i =>
    if (e t).1 = 0 then
      if i = 0 then ⟨1, h1D⟩
      else if i = 2 then ⟨(e t).2.val + 1, by have := (e t).2.isLt; omega⟩
      else ⟨0, h0D⟩
    else if (e t).1 = 1 then
      if i = 1 then ⟨1, h1D⟩
      else if i = 2 then ⟨(e t).2.val + 1, by have := (e t).2.isLt; omega⟩
      else ⟨0, h0D⟩
    else
      if i = 0 then ⟨1, h1D⟩
      else if i = 1 then ⟨(e t).2.val + 1, by have := (e t).2.isLt; omega⟩
      else ⟨0, h0D⟩
  let y : Fin r → Fin b → Fin D := fun t j =>
    let s := (e t).2.val
    if (e t).1 = 0 then
      if j.val = 2 * s then ⟨1, h1D⟩ else ⟨0, h0D⟩
    else if (e t).1 = 1 then
      if j.val = 2 * s + 1 then ⟨1, h1D⟩ else ⟨0, h0D⟩
    else
      if j.val = 2 * s ∨ j.val = 2 * s + 1 then ⟨1, h1D⟩ else ⟨0, h0D⟩
  let z : Fin r → Fin c → Fin D := fun t l =>
    let s := (e t).2.val
    if (e t).1 = 0 then
      if l.val = 2 * s ∨ l.val = 2 * k then ⟨1, h1D⟩ else ⟨0, h0D⟩
    else if (e t).1 = 1 then
      if l.val = 2 * s + 1 ∨ l.val = 2 * k then ⟨1, h1D⟩ else ⟨0, h0D⟩
    else
      if l.val = 2 * s ∨ l.val = 2 * s + 1 then ⟨1, h1D⟩ else ⟨0, h0D⟩
  refine ⟨x, y, z, ?_⟩
  let L : ((Fin r → Fin 3 → ℂ) × (Fin r → Fin b → ℂ) × (Fin r → Fin c → ℂ)) →ₗ[ℂ]
      (Fin 3 → Fin b → Fin c → ℂ) :=
    { toFun := fun p i j l =>
        ∑ t, (p.1 t i * (((y t j).val : ℂ) * ((z t l).val : ℂ)) +
          ((x t i).val : ℂ) * (p.2.1 t j * ((z t l).val : ℂ)) +
          ((x t i).val : ℂ) * (((y t j).val : ℂ) * p.2.2 t l))
      map_add' := fun p q => by
        ext i j l
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring
      map_smul' := fun a p => by
        ext i j l
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring }
  have hφ_zero : ∀ φ : Module.Dual ℂ (Fin 3 → Fin b → Fin c → ℂ),
      φ ∈ (LinearMap.range L).dualAnnihilator → φ = 0 := by
    intro φ hφ
    have hφL : ∀ p, φ (L p) = 0 := fun p =>
      (Submodule.mem_dualAnnihilator φ).mp hφ (L p) ⟨p, rfl⟩
    let basis : Fin 3 → Fin b → Fin c → (Fin 3 → Fin b → Fin c → ℂ) :=
      fun i j l i' j' l' => if i' = i then if j' = j then if l' = l then 1 else 0 else 0 else 0
    let F : Fin 3 → Fin b → Fin c → ℂ := fun i j l => φ (basis i j l)
    have hφ_eval : ∀ T : Fin 3 → Fin b → Fin c → ℂ,
        φ T = ∑ i : Fin 3, ∑ j : Fin b, ∑ l : Fin c, T i j l * F i j l := by
      intro T
      have hT : T = ∑ i : Fin 3, ∑ j : Fin b, ∑ l : Fin c, T i j l • basis i j l := by
        ext i' j' l'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis]
        rw [Finset.sum_eq_single i']
        · rw [Finset.sum_eq_single j']
          · rw [Finset.sum_eq_single l']
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      conv_lhs => rw [hT]
      simp only [map_sum, map_smul, smul_eq_mul, F]
    have hu_all : ∀ (t : Fin r) (i : Fin 3),
        ∑ j : Fin b, ∑ l : Fin c, ((y t j).val : ℂ) * ((z t l).val : ℂ) * F i j l = 0 := by
      intro t i
      have h0 := hφL (fun t' i' => if t' = t ∧ i' = i then 1 else 0, 0, 0)
      rw [hφ_eval] at h0
      have h1 : ∀ i' j l, L (fun t' i' => if t' = t ∧ i' = i then 1 else 0, 0, 0) i' j l =
          if i' = i then ((y t j).val : ℂ) * ((z t l).val : ℂ) else 0 := by
        intro i' j l
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
        rw [Finset.sum_eq_single t]
        · by_cases hi : i' = i <;> simp [hi]
        · intro t' _ ht'; simp [ht']
        · intro ht; exact (ht (Finset.mem_univ t)).elim
      have h2 : ∑ i' : Fin 3, ∑ j : Fin b, ∑ l : Fin c,
          L (fun t' i' => if t' = t ∧ i' = i then 1 else 0, 0, 0) i' j l * F i' j l =
          ∑ j : Fin b, ∑ l : Fin c, ((y t j).val : ℂ) * ((z t l).val : ℂ) * F i j l := by
        rw [Finset.sum_eq_single i]
        · simp [h1]
        · intro i' _ hi'; simp [h1, hi']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rwa [h2] at h0
    have hv_all : ∀ (t : Fin r) (j : Fin b),
        ∑ i : Fin 3, ∑ l : Fin c, ((x t i).val : ℂ) * ((z t l).val : ℂ) * F i j l = 0 := by
      intro t j
      have h0 := hφL (0, fun t' j' => if t' = t ∧ j' = j then 1 else 0, 0)
      rw [hφ_eval] at h0
      have h1 : ∀ i j' l, L (0, fun t' j' => if t' = t ∧ j' = j then 1 else 0, 0) i j' l =
          if j' = j then ((x t i).val : ℂ) * ((z t l).val : ℂ) else 0 := by
        intro i j' l
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add, add_zero]
        rw [Finset.sum_eq_single t]
        · by_cases hj : j' = j <;> simp [hj]
        · intro t' _ ht'; simp [ht']
        · intro ht; exact (ht (Finset.mem_univ t)).elim
      have h2 : ∀ i : Fin 3, ∑ j' : Fin b, ∑ l : Fin c,
          L (0, fun t' j' => if t' = t ∧ j' = j then 1 else 0, 0) i j' l * F i j' l =
          ∑ l : Fin c, ((x t i).val : ℂ) * ((z t l).val : ℂ) * F i j l := by
        intro i
        rw [Finset.sum_eq_single j]
        · simp [h1]
        · intro j' _ hj'; simp [h1, hj']
        · intro h; exact (h (Finset.mem_univ _)).elim
      simpa only [h2] using h0
    have hw_all : ∀ (t : Fin r) (l : Fin c),
        ∑ i : Fin 3, ∑ j : Fin b, ((x t i).val : ℂ) * ((y t j).val : ℂ) * F i j l = 0 := by
      intro t l
      have h0 := hφL (0, 0, fun t' l' => if t' = t ∧ l' = l then 1 else 0)
      rw [hφ_eval] at h0
      have h1 : ∀ i j l', L (0, 0, fun t' l' => if t' = t ∧ l' = l then 1 else 0) i j l' =
          if l' = l then ((x t i).val : ℂ) * ((y t j).val : ℂ) else 0 := by
        intro i j l'
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add]
        rw [Finset.sum_eq_single t]
        · by_cases hl : l' = l <;> simp [hl]
        · intro t' _ ht'; simp [ht']
        · intro ht; exact (ht (Finset.mem_univ t)).elim
      have h2 : ∀ (i : Fin 3) (j : Fin b), ∑ l' : Fin c,
          L (0, 0, fun t' l' => if t' = t ∧ l' = l then 1 else 0) i j l' * F i j l' =
          ((x t i).val : ℂ) * ((y t j).val : ℂ) * F i j l := by
        intro i j
        rw [Finset.sum_eq_single l]
        · simp [h1]
        · intro l' _ hl'; simp [h1, hl']
        · intro h; exact (h (Finset.mem_univ _)).elim
      simpa only [h2] using h0
    let r0 (s : Fin k) : Fin b := ⟨2 * s.val, by have := s.isLt; omega⟩
    let r1 (s : Fin k) : Fin b := ⟨2 * s.val + 1, by have := s.isLt; omega⟩
    let c0 (s : Fin k) : Fin c := ⟨2 * s.val, by have := s.isLt; omega⟩
    let c1 (s : Fin k) : Fin c := ⟨2 * s.val + 1, by have := s.isLt; omega⟩
    let cK : Fin c := ⟨2 * k, by omega⟩
    have hsum_y0 : ∀ (s : Fin k) (g : Fin b → ℂ),
        ∑ j : Fin b, ((y (e.symm (0, s)) j).val : ℂ) * g j = g (r0 s) := by
      intro s g
      rw [Finset.sum_eq_single (r0 s)]
      · simp [y, r0]
      · intro j _ hj
        have hne : j.val ≠ 2 * s.val := fun h => hj (Fin.ext h)
        simp [y, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum_y1 : ∀ (s : Fin k) (g : Fin b → ℂ),
        ∑ j : Fin b, ((y (e.symm (1, s)) j).val : ℂ) * g j = g (r1 s) := by
      intro s g
      rw [Finset.sum_eq_single (r1 s)]
      · simp [y, r1]
      · intro j _ hj
        have hne : j.val ≠ 2 * s.val + 1 := fun h => hj (Fin.ext h)
        simp [y, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum_y2 : ∀ (s : Fin k) (g : Fin b → ℂ),
        ∑ j : Fin b, ((y (e.symm (2, s)) j).val : ℂ) * g j = g (r0 s) + g (r1 s) := by
      intro s g
      have hne : r0 s ≠ r1 s := fun h => by
        have := congrArg Fin.val h; dsimp only [r0, r1] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({r0 s, r1 s} : Finset (Fin b)))]
      · rw [Finset.sum_pair hne]
        simp [y, r0, r1]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h1 : j.val ≠ 2 * s.val := fun h => hj.1 (Fin.ext h)
        have h2 : j.val ≠ 2 * s.val + 1 := fun h => hj.2 (Fin.ext h)
        simp [y, h1, h2]
    have hsum_z0 : ∀ (s : Fin k) (g : Fin c → ℂ),
        ∑ l : Fin c, ((z (e.symm (0, s)) l).val : ℂ) * g l = g (c0 s) + g cK := by
      intro s g
      have hne : c0 s ≠ cK := fun h => by
        have := congrArg Fin.val h; dsimp only [c0, cK] at this; have := s.isLt; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({c0 s, cK} : Finset (Fin c)))]
      · rw [Finset.sum_pair hne]
        simp [z, c0, cK]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have h1 : l.val ≠ 2 * s.val := fun h => hl.1 (Fin.ext h)
        have h2 : l.val ≠ 2 * k := fun h => hl.2 (Fin.ext h)
        simp [z, h1, h2]
    have hsum_z1 : ∀ (s : Fin k) (g : Fin c → ℂ),
        ∑ l : Fin c, ((z (e.symm (1, s)) l).val : ℂ) * g l = g (c1 s) + g cK := by
      intro s g
      have hne : c1 s ≠ cK := fun h => by
        have := congrArg Fin.val h; dsimp only [c1, cK] at this; have := s.isLt; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({c1 s, cK} : Finset (Fin c)))]
      · rw [Finset.sum_pair hne]
        simp [z, c1, cK]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have h1 : l.val ≠ 2 * s.val + 1 := fun h => hl.1 (Fin.ext h)
        have h2 : l.val ≠ 2 * k := fun h => hl.2 (Fin.ext h)
        simp [z, h1, h2]
    have hsum_z2 : ∀ (s : Fin k) (g : Fin c → ℂ),
        ∑ l : Fin c, ((z (e.symm (2, s)) l).val : ℂ) * g l = g (c0 s) + g (c1 s) := by
      intro s g
      have hne : c0 s ≠ c1 s := fun h => by
        have := congrArg Fin.val h; dsimp only [c0, c1] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({c0 s, c1 s} : Finset (Fin c)))]
      · rw [Finset.sum_pair hne]
        simp [z, c0, c1]
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have h1 : l.val ≠ 2 * s.val := fun h => hl.1 (Fin.ext h)
        have h2 : l.val ≠ 2 * s.val + 1 := fun h => hl.2 (Fin.ext h)
        simp [z, h1, h2]
    have hw0_eq : ∀ (s : Fin k) (l : Fin c),
        F 0 (r0 s) l + ((s.val : ℂ) + 1) * F 2 (r0 s) l = 0 := by
      intro s l
      have h := hw_all (e.symm (0, s)) l
      simp only [Fin.sum_univ_three, mul_assoc, ← Finset.mul_sum, hsum_y0] at h
      simpa [x] using h
    have hw1_eq : ∀ (s : Fin k) (l : Fin c),
        F 1 (r1 s) l + ((s.val : ℂ) + 1) * F 2 (r1 s) l = 0 := by
      intro s l
      have h := hw_all (e.symm (1, s)) l
      simp only [Fin.sum_univ_three, mul_assoc, ← Finset.mul_sum, hsum_y1] at h
      simpa [x] using h
    have hw2_eq : ∀ (s : Fin k) (l : Fin c),
        F 0 (r0 s) l + F 0 (r1 s) l + ((s.val : ℂ) + 1) * (F 1 (r0 s) l + F 1 (r1 s) l) = 0 := by
      intro s l
      have h := hw_all (e.symm (2, s)) l
      simp only [Fin.sum_univ_three, mul_assoc, ← Finset.mul_sum, hsum_y2] at h
      simpa [x] using h
    have hv0_eq : ∀ (s : Fin k) (j : Fin b),
        F 0 j (c0 s) + F 0 j cK + ((s.val : ℂ) + 1) * (F 2 j (c0 s) + F 2 j cK) = 0 := by
      intro s j
      have h := hv_all (e.symm (0, s)) j
      simp only [Fin.sum_univ_three, mul_assoc, ← Finset.mul_sum, hsum_z0] at h
      simpa [x] using h
    have hv1_eq : ∀ (s : Fin k) (j : Fin b),
        F 1 j (c1 s) + F 1 j cK + ((s.val : ℂ) + 1) * (F 2 j (c1 s) + F 2 j cK) = 0 := by
      intro s j
      have h := hv_all (e.symm (1, s)) j
      simp only [Fin.sum_univ_three, mul_assoc, ← Finset.mul_sum, hsum_z1] at h
      simpa [x] using h
    have hv2_eq : ∀ (s : Fin k) (j : Fin b),
        F 0 j (c0 s) + F 0 j (c1 s) + ((s.val : ℂ) + 1) * (F 1 j (c0 s) + F 1 j (c1 s)) = 0 := by
      intro s j
      have h := hv_all (e.symm (2, s)) j
      simp only [Fin.sum_univ_three, mul_assoc, ← Finset.mul_sum, hsum_z2] at h
      simpa [x] using h
    have hu0_eq : ∀ (s : Fin k) (i : Fin 3),
        F i (r0 s) (c0 s) + F i (r0 s) cK = 0 := by
      intro s i
      have h := hu_all (e.symm (0, s)) i
      simp only [mul_assoc, ← Finset.mul_sum, hsum_z0] at h
      have h' := hsum_y0 s (fun j => F i j (c0 s) + F i j cK)
      rw [h'] at h
      exact h
    have hu1_eq : ∀ (s : Fin k) (i : Fin 3),
        F i (r1 s) (c1 s) + F i (r1 s) cK = 0 := by
      intro s i
      have h := hu_all (e.symm (1, s)) i
      simp only [mul_assoc, ← Finset.mul_sum, hsum_z1] at h
      have h' := hsum_y1 s (fun j => F i j (c1 s) + F i j cK)
      rw [h'] at h
      exact h
    have hu2_eq : ∀ (s : Fin k) (i : Fin 3),
        F i (r0 s) (c0 s) + F i (r0 s) (c1 s) + F i (r1 s) (c0 s) + F i (r1 s) (c1 s) = 0 := by
      intro s i
      have h := hu_all (e.symm (2, s)) i
      simp only [mul_assoc, ← Finset.mul_sum, hsum_z2] at h
      have h' := hsum_y2 s (fun j => F i j (c0 s) + F i j (c1 s))
      rw [h'] at h
      linear_combination h
    have hdiag : ∀ (t : Fin k) (i : Fin 3) (p : Fin 2) (q : Fin 3),
        F i (if p = 0 then r0 t else r1 t)
          (if q = 0 then c0 t else if q = 1 then c1 t else cK) = 0 := by
      intro t
      have ha : ((t.val : ℂ) + 1) ≠ 0 := by
        have h : ((t.val : ℂ) + 1) = ((t.val + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [h]; exact Nat.cast_ne_zero.mpr (by omega)
      have ha1 : ((t.val : ℂ) + 1) + 1 ≠ 0 := by
        have h : ((t.val : ℂ) + 1) + 1 = ((t.val + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [h]; exact Nat.cast_ne_zero.mpr (by omega)
      let f : Fin 3 → Fin 2 → Fin 3 → ℂ := fun i p q =>
        F i (if p = 0 then r0 t else r1 t) (if q = 0 then c0 t else if q = 1 then c1 t else cK)
      change ∀ i p q, f i p q = 0
      apply block_18_zero ((t.val : ℂ) + 1) ha ha1 f
      · intro q; fin_cases q
        · simpa [f] using hw0_eq t (c0 t)
        · simpa [f] using hw0_eq t (c1 t)
        · simpa [f] using hw0_eq t cK
      · intro q; fin_cases q
        · simpa [f] using hw1_eq t (c0 t)
        · simpa [f] using hw1_eq t (c1 t)
        · simpa [f] using hw1_eq t cK
      · intro q; fin_cases q
        · simpa [f] using hw2_eq t (c0 t)
        · simpa [f] using hw2_eq t (c1 t)
        · simpa [f] using hw2_eq t cK
      · intro p; fin_cases p
        · simpa [f] using hv0_eq t (r0 t)
        · simpa [f] using hv0_eq t (r1 t)
      · intro p; fin_cases p
        · simpa [f] using hv1_eq t (r0 t)
        · simpa [f] using hv1_eq t (r1 t)
      · intro p; fin_cases p
        · simpa [f] using hv2_eq t (r0 t)
        · simpa [f] using hv2_eq t (r1 t)
      · intro i; simpa [f] using hu0_eq t i
      · intro i; simpa [f] using hu1_eq t i
      · intro i; simpa [f] using hu2_eq t i
    have hcK_zero : ∀ (t : Fin k) (i : Fin 3) (p : Fin 2),
        F i (if p = 0 then r0 t else r1 t) cK = 0 := by
      intro t i p
      simpa using hdiag t i p 2
    have hoff : ∀ (t s : Fin k), t ≠ s → ∀ (i : Fin 3) (p : Fin 2) (q : Fin 2),
        F i (if p = 0 then r0 t else r1 t) (if q = 0 then c0 s else c1 s) = 0 := by
      intro t s hts
      have ha : ((t.val : ℂ) + 1) ≠ 0 := by
        have h : ((t.val : ℂ) + 1) = ((t.val + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [h]; exact Nat.cast_ne_zero.mpr (by omega)
      have hb : ((s.val : ℂ) + 1) ≠ 0 := by
        have h : ((s.val : ℂ) + 1) = ((s.val + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [h]; exact Nat.cast_ne_zero.mpr (by omega)
      have hab : ((t.val : ℂ) + 1) ≠ ((s.val : ℂ) + 1) := by
        intro h
        have h' : ((t.val + 1 : ℕ) : ℂ) = ((s.val + 1 : ℕ) : ℂ) := by push_cast; exact h
        have hnat : t.val + 1 = s.val + 1 := Nat.cast_injective h'
        exact hts (Fin.ext (by omega))
      have hab1 : 1 - ((t.val : ℂ) + 1) * ((s.val : ℂ) + 1) ≠ 0 := by
        intro h
        have hmul : (((t.val + 1) * (s.val + 1) : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
          push_cast; linear_combination -h
        have hnat : (t.val + 1) * (s.val + 1) = 1 := Nat.cast_injective hmul
        have hne : t.val ≠ s.val := fun heq => hts (Fin.ext heq)
        have hle1 : t.val + 1 ≤ (t.val + 1) * (s.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hle2 : s.val + 1 ≤ (t.val + 1) * (s.val + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega
      let f : Fin 3 → Fin 2 → Fin 2 → ℂ := fun i p q =>
        F i (if p = 0 then r0 t else r1 t) (if q = 0 then c0 s else c1 s)
      change ∀ i p q, f i p q = 0
      apply block_12_zero ((t.val : ℂ) + 1) ((s.val : ℂ) + 1) ha hb hab hab1 f
      · intro q; fin_cases q
        · simpa [f] using hw0_eq t (c0 s)
        · simpa [f] using hw0_eq t (c1 s)
      · intro q; fin_cases q
        · simpa [f] using hw1_eq t (c0 s)
        · simpa [f] using hw1_eq t (c1 s)
      · intro q; fin_cases q
        · simpa [f] using hw2_eq t (c0 s)
        · simpa [f] using hw2_eq t (c1 s)
      · intro p
        have h := hv0_eq s (if p = 0 then r0 t else r1 t)
        rw [hcK_zero t 0 p, hcK_zero t 2 p] at h
        simpa [f] using h
      · intro p
        have h := hv1_eq s (if p = 0 then r0 t else r1 t)
        rw [hcK_zero t 1 p, hcK_zero t 2 p] at h
        simpa [f] using h
      · intro p; simpa [f] using hv2_eq s (if p = 0 then r0 t else r1 t)
    have hF_zero : ∀ i j l, F i j l = 0 := by
      intro i j l
      let t : Fin k := ⟨j.val / 2, by have := j.isLt; omega⟩
      let p : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
      have hj : j = if p = 0 then r0 t else r1 t := by
        apply Fin.ext
        by_cases hp : j.val % 2 = 0
        · have hp0 : p = 0 := Fin.ext hp
          simp [hp0, r0, t]; omega
        · have hp1 : p ≠ 0 := fun h => hp (congrArg Fin.val h)
          simp [hp1, r1, t]; omega
      rw [hj]
      by_cases hlK : l.val = 2 * k
      · have hl : l = cK := Fin.ext hlK
        rw [hl]
        exact hcK_zero t i p
      · let s : Fin k := ⟨l.val / 2, by have := l.isLt; omega⟩
        let q : Fin 2 := ⟨l.val % 2, Nat.mod_lt _ (by decide)⟩
        have hl : l = if q = 0 then c0 s else c1 s := by
          apply Fin.ext
          by_cases hq : l.val % 2 = 0
          · have hq0 : q = 0 := Fin.ext hq
            simp [hq0, c0, s]; omega
          · have hq1 : q ≠ 0 := fun h => hq (congrArg Fin.val h)
            simp [hq1, c1, s]; omega
        rw [hl]
        by_cases hts : t = s
        · rw [← hts]
          by_cases hq : q = 0
          · rw [hq]; simpa using hdiag t i p 0
          · have hq1 : q = 1 := Fin.ext (by
              have := q.isLt
              have hne : q.val ≠ 0 := fun h => hq (Fin.ext h)
              omega)
            rw [hq1]; simpa using hdiag t i p 1
        · exact hoff t s hts i p q
    apply LinearMap.ext
    intro T
    rw [hφ_eval]
    simp [hF_zero]
  intro T
  have hmem : T ∈ LinearMap.range L :=
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range L) T).mp
      (fun φ hφ => by rw [hφ_zero φ hφ]; rfl)
  obtain ⟨⟨u, v, w⟩, hEq⟩ := hmem
  exact ⟨u, v, w, fun i j l => congrFun (congrFun (congrFun hEq.symm i) j) l⟩
