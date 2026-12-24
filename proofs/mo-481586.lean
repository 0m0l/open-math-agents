import OMAStatements.S_mo_481586

open OMA.S_mo_481586
open scoped BigOperators

namespace OMA.P_mo_481586

lemma mem_band {Z : ℝ} {n : ℕ} :
    n ∈ band Z ↔ Z < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Z := by
  classical
  unfold band
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2)), h⟩

lemma mem_square {x h Z : ℝ} {t : ℕ} :
    t ∈ squareBand x h Z ↔
      t ∈ band Z ∧ ∃ b : ℕ, 0 < b ∧ x < (b : ℝ) * (t : ℝ)^2 ∧
        (b : ℝ) * (t : ℝ)^2 ≤ x + h := by
  classical
  unfold squareBand
  exact Finset.mem_filter

lemma mem_pair {x h X Y : ℝ} {p : ℕ × ℕ} :
    p ∈ squareCubeBand x h X Y ↔
      (p.1 ∈ band X ∧ p.2 ∈ band Y) ∧
        ∃ a : ℕ, 0 < a ∧ x < (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ∧
          (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ≤ x + h := by
  classical
  unfold squareCubeBand
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product]

lemma band_pos {Z : ℝ} {n : ℕ} (hZ : 0 < Z) (hn : n ∈ band Z) : 0 < n := by
  exact_mod_cast hZ.trans (mem_band.mp hn).1

lemma spacing {x h X : ℝ} {a u w v : ℕ}
    (hX : 0 < X) (hh : h ≤ X) (ha : 0 < a) (hv : 0 < v)
    (hu : X < (u : ℝ)) (huw : u < w)
    (hl : x < (a : ℝ) * (u : ℝ)^2 * (v : ℝ)^3)
    (hr : (a : ℝ) * (w : ℝ)^2 * (v : ℝ)^3 ≤ x + h) : False := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hstep : (u : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast Nat.succ_le_of_lt huw
  have hsum : X < (w : ℝ) + (u : ℝ) := by linarith
  have hd : 1 ≤ (w : ℝ) - (u : ℝ) := by linarith
  have hc : (1 : ℝ) ≤ (a : ℝ) * (v : ℝ)^3 := calc
    1 = (1 : ℝ) * 1^3 := by norm_num
    _ ≤ _ := by gcongr
  have hdprod : X < ((w : ℝ) - (u : ℝ)) * ((w : ℝ) + (u : ℝ)) :=
    hsum.trans_le (by simpa using mul_le_mul_of_nonneg_right hd (by positivity :
      0 ≤ (w : ℝ) + (u : ℝ)))
  have hgap : X < (a : ℝ) * (w : ℝ)^2 * (v : ℝ)^3 -
      (a : ℝ) * (u : ℝ)^2 * (v : ℝ)^3 := calc
    X < ((w : ℝ) - (u : ℝ)) * ((w : ℝ) + (u : ℝ)) := hdprod
    _ ≤ ((a : ℝ) * (v : ℝ)^3) *
        (((w : ℝ) - (u : ℝ)) * ((w : ℝ) + (u : ℝ))) := by
      simpa using mul_le_mul_of_nonneg_right hc (le_of_lt (hX.trans hdprod))
    _ = _ := by ring
  linarith

end OMA.P_mo_481586

open OMA.P_mo_481586

theorem OMA.solution : type_of% @OMA.S_mo_481586.main := by
  classical
  intro x h X Y hX hY
  constructor
  · rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ =>
      (⟨p.1 * p.2, p.2⟩ : Σ _ : ℕ, ℕ))
    · intro p hp
      change p ∈ squareCubeBand x h X Y at hp
      obtain ⟨⟨hu, hv⟩, a, ha, hl, hr⟩ := mem_pair.mp hp
      have hu' := mem_band.mp hu
      have hv' := mem_band.mp hv
      have hupos := band_pos hX hu
      have hvpos := band_pos hY hv
      have hlo : X * Y < ((p.1 * p.2 : ℕ) : ℝ) := by
        push_cast
        exact (mul_lt_mul_of_pos_right hu'.1 hY).trans_le
          (mul_le_mul_of_nonneg_left hv'.1.le (by positivity))
      have hhi : ((p.1 * p.2 : ℕ) : ℝ) ≤ 4 * (X * Y) := by
        push_cast
        calc
          _ ≤ (2 * X) * (2 * Y) := mul_le_mul hu'.2 hv'.2 (by positivity) (by positivity)
          _ = _ := by ring
      have heq : ((a * p.2 : ℕ) : ℝ) * ((p.1 * p.2 : ℕ) : ℝ)^2 =
          (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 := by push_cast; ring
      have hb : 0 < a * p.2 := Nat.mul_pos ha hvpos
      change (⟨p.1 * p.2, p.2⟩ : Σ _ : ℕ, ℕ) ∈ _
      refine Finset.mem_sigma.mpr ⟨Finset.mem_union.mpr ?_, Nat.mem_divisors.mpr ?_⟩
      · by_cases ht : ((p.1 * p.2 : ℕ) : ℝ) ≤ 2 * (X * Y)
        · exact Or.inl (mem_square.mpr ⟨mem_band.mpr ⟨hlo, ht⟩,
            a * p.2, hb, heq ▸ hl, heq ▸ hr⟩)
        · exact Or.inr (mem_square.mpr ⟨mem_band.mpr ⟨lt_of_not_ge ht, by linarith⟩,
            a * p.2, hb, heq ▸ hl, heq ▸ hr⟩)
      · exact ⟨⟨p.1, Nat.mul_comm _ _⟩, Nat.ne_of_gt (Nat.mul_pos hupos hvpos)⟩
    · intro p hp q hq he
      have hv := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
      have ht := congrArg (fun z : Σ _ : ℕ, ℕ => z.1) he
      change p.2 = q.2 at hv
      change p.1 * p.2 = q.1 * q.2 at ht
      change p ∈ squareCubeBand x h X Y at hp
      have hpv := band_pos hY (mem_pair.mp hp).1.2
      rw [← hv] at ht
      exact Prod.ext (mul_right_cancel₀ (Nat.ne_of_gt hpv) ht) hv
  · intro hh
    let S := squareCubeBand x h X Y
    have hex : ∀ p ∈ S, ∃ a : ℕ, 0 < a ∧ x < (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ∧
        (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ≤ x + h :=
      fun p hp => (mem_pair.mp hp).2
    choose f hf using hex
    let N := Nat.floor ((x + h) / (X^2 * Y^3))
    have hb : S.card ≤ ((band Y).product (Finset.range N)).card := by
      refine Finset.card_le_card_of_injective (f := fun p : S => ⟨(p.val.2, f p.val p.property - 1), ?_⟩) ?_
      · obtain ⟨ha, hl, hr⟩ := hf p.val p.property
        obtain ⟨hu, hv⟩ := (mem_pair.mp p.property).1
        have hu' := (mem_band.mp hu).1
        have hv' := (mem_band.mp hv).1
        have hbound : (f p.val p.property : ℝ) * (X^2 * Y^3) ≤ x + h := calc
          _ ≤ (f p.val p.property : ℝ) * (p.val.1 : ℝ)^2 * (p.val.2 : ℝ)^3 := by
            rw [← mul_assoc]
            gcongr
          _ ≤ _ := hr
        have hN : f p.val p.property ≤ N :=
          Nat.le_floor ((le_div_iff₀ (by positivity : 0 < X^2 * Y^3)).mpr hbound)
        exact Finset.mem_product.mpr ⟨hv, Finset.mem_range.mpr (by omega)⟩
      · intro p q he
        have he' := congrArg Subtype.val he
        have hv := congrArg Prod.fst he'
        have hfa := congrArg Prod.snd he'
        change p.val.2 = q.val.2 at hv
        change f p.val p.property - 1 = f q.val q.property - 1 at hfa
        obtain ⟨ha, hpl, hpr⟩ := hf p.val p.property
        obtain ⟨hb, hql, hqr⟩ := hf q.val q.property
        have haeq : f p.val p.property = f q.val q.property := by omega
        rw [← haeq, ← hv] at hql hqr
        have hpu := (mem_band.mp (mem_pair.mp p.property).1.1).1
        have hqu := (mem_band.mp (mem_pair.mp q.property).1.1).1
        have hvpos := band_pos hY (mem_pair.mp p.property).1.2
        apply Subtype.ext
        apply Prod.ext _ hv
        exact le_antisymm
          (le_of_not_gt fun hgt => spacing hX hh ha hvpos hqu hgt hql hpr)
          (le_of_not_gt fun hgt => spacing hX hh ha hvpos hpu hgt hpl hqr)
    simpa [Finset.card_product, N] using hb
