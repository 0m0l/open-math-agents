import OMAStatements.S_mo_112458

namespace OMA.S_mo_112458

open Polynomial

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma unit_root (u : ℚ_[2]) (hu : ‖u‖ = 1) (n : ℕ) (hn : n % 2 = 1) :
    ∃ z : ℚ_[2], z ^ n = u := by
  let a : ℤ_[2] := ⟨u, hu.le⟩
  have ha : ‖a‖ = 1 := hu
  have haU := (PadicInt.isUnit_iff.mpr ha).map (PadicInt.toZMod (p := 2))
  have hz : PadicInt.toZMod a = 1 :=
    (show ∀ v : ZMod 2, v ≠ 0 → v = 1 by decide) _ haU.ne_zero
  have hsub : ‖(1 : ℤ_[2]) - a‖ < 1 := by
    apply PadicInt.mem_nonunits.mp
    change 1 - a ∈ IsLocalRing.maximalIdeal ℤ_[2]
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    simp [hz]
  let F : ℤ_[2][X] := X ^ n - C a
  have hnd : ‖(n : ℤ_[2])‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    apply le_of_not_gt
    change ¬ ‖(n : ℚ_[2])‖ < 1
    rw [Padic.norm_natCast_lt_one_iff]
    omega
  have H : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    simpa [F, derivative_X_pow, hnd] using hsub
  obtain ⟨z, hz, _⟩ := hensels_lemma H
  have hz' : z ^ n = a := sub_eq_zero.mp (by simpa [F] using hz)
  refine ⟨z, ?_⟩
  simpa [a] using congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hz'

lemma scaled_root (y : ℚ_[2]) (hy : y ≠ 0) (k q : ℤ) (n : ℕ)
    (hn : n % 2 = 1) (hv : y.valuation = k + n * q) :
    ∃ z : ℚ_[2], (2 : ℚ_[2]) ^ k * z ^ n = y := by
  let u := y / (2 : ℚ_[2]) ^ y.valuation
  have hu : ‖u‖ = 1 := by
    have H : ‖(2 : ℚ_[2]) ^ y.valuation‖ = (2 : ℝ) ^ (-y.valuation) :=
      Padic.norm_p_zpow (p := 2) y.valuation
    change ‖y / (2 : ℚ_[2]) ^ y.valuation‖ = 1
    rw [norm_div, H, Padic.norm_eq_zpow_neg_valuation hy]
    exact div_self (zpow_ne_zero _ (by norm_num))
  obtain ⟨w, hw⟩ := unit_root u hu n hn
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  refine ⟨(2 : ℚ_[2]) ^ q * w, ?_⟩
  rw [mul_pow, ← zpow_natCast, ← zpow_mul, ← mul_assoc, ← zpow_add₀ h2,
    mul_comm q, ← hv, hw]
  exact mul_div_cancel₀ _ (zpow_ne_zero _ h2)

def mixedExp (i : ℕ) : ℕ := if i % 3 = 0 then 3 else 9

noncomputable def mixedPoly (i : ℕ) : ℚ_[2][X] := C ((2 : ℚ_[2]) ^ i) * X ^ mixedExp i

noncomputable def mixedCover : Finset ℚ_[2][X] := by
  classical
  exact (Finset.range 9).image mixedPoly

lemma mixed_mem (i : ℕ) (hi : i < 9) : mixedPoly i ∈ mixedCover := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

lemma mixed_isCover : IsCover ℚ_[2] mixedCover := by
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨mixedPoly 0, mixed_mem 0 (by decide), 0, by simp [mixedPoly, mixedExp]⟩
  by_cases h3 : y.valuation % 3 = 0
  · obtain ⟨x, hx⟩ := scaled_root y hy 0 (y.valuation / 3) 3 (by decide) (by norm_num; omega)
    refine ⟨mixedPoly 0, mixed_mem 0 (by decide), x, ?_⟩
    simpa [mixedPoly, mixedExp] using hx
  · let i := (y.valuation % 9).toNat
    have hi : (i : ℤ) = y.valuation % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have hir : i < 9 := by omega
    have hi3 : i % 3 ≠ 0 := by omega
    obtain ⟨x, hx⟩ := scaled_root y hy i (y.valuation / 9) 9 (by decide) (by norm_num; omega)
    refine ⟨mixedPoly i, mixed_mem i hir, x, ?_⟩
    simpa [mixedPoly, mixedExp, hi3, zpow_natCast] using hx

lemma mixed_val (i : ℕ) (x : ℚ_[2]) (hx : x ≠ 0) :
    ((mixedPoly i).eval x).valuation = (i : ℤ) + (mixedExp i : ℤ) * x.valuation := by
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hv2 : (2 : ℚ_[2]).valuation = 1 := Padic.valuation_p (p := 2)
  simp only [mixedPoly, eval_mul, eval_C, eval_pow, eval_X,
    Padic.valuation_mul (pow_ne_zero _ h2) (pow_ne_zero _ hx), Padic.valuation_pow, hv2, mul_one]

lemma mixed_deg (i : ℕ) : (mixedPoly i).natDegree = mixedExp i := by
  rw [mixedPoly, natDegree_C_mul (pow_ne_zero _ (by norm_num)), natDegree_X_pow]

lemma cover_degree (D : Finset ℚ_[2][X]) (hD : D ⊆ mixedCover) (hC : IsCover ℚ_[2] D)
    (y : ℚ_[2]) (hy : y ≠ 0) :
    ∃ f ∈ D, f.natDegree = (if y.valuation % 3 = 0 then 3 else 9) := by
  classical
  obtain ⟨f, hf, x, hfx⟩ := hC y
  have hmem := hD hf
  change f ∈ (Finset.range 9).image mixedPoly at hmem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
  have hx : x ≠ 0 := by
    rintro rfl
    apply hy
    rw [← hfx]
    by_cases hi : i % 3 = 0 <;> simp [mixedPoly, mixedExp, hi]
  have hv := mixed_val i x hx
  rw [hfx] at hv
  refine ⟨mixedPoly i, hf, ?_⟩
  rw [mixed_deg]
  by_cases hi : i % 3 = 0
  · simp only [mixedExp, if_pos hi, Nat.cast_ofNat] at hv
    have h3 : y.valuation % 3 = 0 := by omega
    simp [mixedExp, hi, h3]
  · simp only [mixedExp, if_neg hi, Nat.cast_ofNat] at hv
    have h3 : y.valuation % 3 ≠ 0 := by omega
    simp [mixedExp, hi, h3]

lemma change_degree {p : ℕ} [Fact p.Prime] {f : ℚ_[p][X]} {s : ℚ_[p]} {n : ℕ}
    (hs : s ≠ 0) (hn : 1 ≤ n) (h : IsObviousChange p f (C s * X ^ n)) :
    f.natDegree = n := by
  obtain ⟨α, β, γ, δ, ha, hg, rfl⟩ := h
  have hd : (C α * X + C β).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp [natDegree_C_mul ha]
    · simp [natDegree_C_mul ha]
  have hinner : (C γ * (C s * X ^ n).comp (C α * X + C β)).natDegree = n := by
    rw [natDegree_C_mul hg, natDegree_comp, hd, mul_one, natDegree_C_mul hs, natDegree_X_pow]
  rw [natDegree_add_eq_left_of_natDegree_lt, hinner]
  simpa only [natDegree_C, hinner] using (show 0 < n by omega)

lemma minimal_subcover {K : Type*} [Field K] (Cv : Finset K[X]) (h : IsCover K Cv) :
    ∃ D ⊆ Cv, IsMinimalCover K D := by
  classical
  induction Cv using Finset.strongInductionOn with
  | _ Cv ih =>
    by_cases hm : IsMinimalCover K Cv
    · exact ⟨Cv, Finset.Subset.refl Cv, hm⟩
    · have H : ∃ D ⊂ Cv, IsCover K D := by
        simpa [IsMinimalCover, h] using hm
      obtain ⟨D, hD, hc⟩ := H
      obtain ⟨E, hE, he⟩ := ih D hD hc
      exact ⟨E, hE.trans hD.subset, he⟩

end OMA.S_mo_112458

open OMA.S_mo_112458

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112458.main) := by
  intro H
  obtain ⟨D, hD, hm⟩ := minimal_subcover mixedCover mixed_isCover
  obtain ⟨n, hn, S, hS, hf, _⟩ := H 2 D hm
  obtain ⟨f, hfD, hd3⟩ := cover_degree D hD hm.1 1 one_ne_zero
  obtain ⟨g, hgD, hd9⟩ := cover_degree D hD hm.1 2 (by norm_num)
  have hv2 : (2 : ℚ_[2]).valuation = 1 := Padic.valuation_p (p := 2)
  rw [Padic.valuation_one] at hd3
  rw [hv2] at hd9
  norm_num at hd3 hd9
  obtain ⟨s, hs, hfs⟩ := hf f hfD
  obtain ⟨t, ht, hgt⟩ := hf g hgD
  have Hf := change_degree (hS.1 s hs) hn hfs
  have Hg := change_degree (hS.1 t ht) hn hgt
  omega
