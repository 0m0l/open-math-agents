import OMAStatements.S_mo_163388

open MeasureTheory ProbabilityTheory OMA.S_mo_163388
open scoped BigOperators

namespace OMA.FreeEdge

lemma cycleRoot (n : ℕ+) (hn : 1 < (n : ℕ)) (k : ℕ) :
    2 * Real.cos (2 * Real.pi * k / ((n : ℕ) : ℝ)) ∈
      (hamiltonian (fun _ : ZMod (n : ℕ) => 0)).charpoly.roots := by
  let : Fact (1 < (n : ℕ)) := ⟨hn⟩
  let a : ℝ := 2 * Real.pi * k / ((n : ℕ) : ℝ)
  let v : ZMod (n : ℕ) → ℝ := fun i => Real.cos (a * i.val)
  let H := hamiltonian (fun _ : ZMod (n : ℕ) => 0)
  let M := Matrix.scalar (ZMod (n : ℕ)) (2 * Real.cos a) - H
  change 2 * Real.cos a ∈ H.charpoly.roots
  have han : a * ((n : ℕ) : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    have hn0 : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt n.pos)
    dsimp [a]
    rw [div_mul_cancel₀ _ hn0]
    ring
  have hvstep (i : ZMod (n : ℕ)) : (i + 1).val = i.val + 1 ∨ i.val + 1 = (i + 1).val + (n : ℕ) := by
    have ho : (1 : ZMod (n : ℕ)).val = 1 := ZMod.val_one _
    by_cases hi : i.val + 1 < (n : ℕ)
    · left
      rw [ZMod.val_add_of_lt (a := i) (b := 1) (by simpa only [ho] using hi), ho]
    · right
      simpa only [ho] using ZMod.val_add_val_of_le (a := i) (b := 1) (by simpa only [ho] using le_of_not_gt hi)
  have hstep (i : ZMod (n : ℕ)) : v (i + 1) = Real.cos (a * i.val + a) := by
    rcases hvstep i with hi | hi
    · simp only [v, hi, Nat.cast_add, Nat.cast_one]
      ring_nf
    · have hc : (i.val : ℝ) + 1 = ((i + 1).val : ℝ) + ((n : ℕ) : ℝ) := by exact_mod_cast hi
      have he : a * i.val + a = a * (i + 1).val + (k : ℝ) * (2 * Real.pi) := by
        rw [← han, ← mul_add, ← hc]
        ring
      simp only [he, Real.cos_add_nat_mul_two_pi, v]
  have hback (i : ZMod (n : ℕ)) : v (i - 1) = Real.cos (a * i.val - a) := by
    rcases hvstep (i - 1) with hi | hi <;> rw [sub_add_cancel] at hi
    · have hc : (i.val : ℝ) = ((i - 1).val : ℝ) + 1 := by exact_mod_cast hi
      dsimp [v]
      congr 1
      rw [hc]
      ring
    · have hc : ((i - 1).val : ℝ) + 1 = (i.val : ℝ) + ((n : ℕ) : ℝ) := by exact_mod_cast hi
      have he : a * (i - 1).val = a * i.val - a + (k : ℝ) * (2 * Real.pi) := by
        rw [← han, show a * i.val - a + a * ((n : ℕ) : ℝ) = a * ((i.val : ℝ) + ((n : ℕ) : ℝ)) - a by ring, ← hc]
        ring
      simp only [v, he, Real.cos_add_nat_mul_two_pi]
  have hHv (i : ZMod (n : ℕ)) : H.mulVec v i = v (i + 1) + v (i - 1) := by
    simp [H, hamiltonian, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
      show ∀ j : ZMod (n : ℕ), j + 1 = i ↔ j = i - 1 from fun j => eq_sub_iff_add_eq.symm]
  have hMv : M.mulVec v = 0 := by
    ext i
    change ((Matrix.scalar (ZMod (n : ℕ)) (2 * Real.cos a) - H).mulVec v) i = 0
    rw [Matrix.sub_mulVec]
    change (Matrix.diagonal (fun _ : ZMod (n : ℕ) => 2 * Real.cos a)).mulVec v i - H.mulVec v i = 0
    rw [hHv, hstep, hback]
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal, v, Real.cos_add, Real.cos_sub]
    ring
  apply (Polynomial.mem_roots H.charpoly_monic.ne_zero).2
  change H.charpoly.eval (2 * Real.cos a) = 0
  rw [Matrix.eval_charpoly]
  change M.det = 0
  by_contra hd
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd))
  have h0 : v = 0 := hi (hMv.trans (Matrix.mulVec_zero M).symm)
  have h := congrFun h0 0
  simp [v] at h

lemma edgeCount (m : ℕ) (hm : 0 < m) : ∃ (n : ℕ+) (E : ℝ),
    E ∈ Set.Ioo (-2 : ℝ) 2 ∧ m ≤ microscopicCount n (fun _ => 0) E (Set.Icc (-16) 1) := by
  classical
  let n : ℕ+ := ⟨4 * m^2, by positivity⟩
  have hn : 1 < (n : ℕ) := by change 1 < 4 * m^2; nlinarith
  let N : ℝ := ((n : ℕ) : ℝ)
  have hN : N = 4 * (m : ℝ)^2 := by dsimp [N, n]; push_cast; rfl
  have hN1 : 1 < N := by
    change (1 : ℝ) < ((n : ℕ) : ℝ)
    exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  let E : ℝ := 2 - 1 / N
  refine ⟨n, E, ⟨?_, ?_⟩, ?_⟩
  · dsimp [E]; have hh := (div_lt_iff₀ hN0).2 (show (1 : ℝ) < 1 * N by simpa using hN1); linarith
  · dsimp [E]; exact sub_lt_self _ (one_div_pos.mpr hN0)
  let a : ℕ → ℝ := fun k => 2 * Real.pi * k / N
  let f : ℕ → ℝ := fun k => 2 * Real.cos (a k)
  have hA (k : ℕ) (hk : k < m) : a k ∈ Set.Icc 0 Real.pi := by
    have hkN : (2 : ℝ) * k ≤ N := by
      have hk' : (k : ℝ) < m := by exact_mod_cast hk
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [hN]
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (sub_nonneg.mpr hm')]
    refine ⟨by dsimp [a]; positivity, ?_⟩
    apply (div_le_iff₀ hN0).2
    calc
      2 * Real.pi * k = Real.pi * (2 * k) := by ring
      _ ≤ Real.pi * N := mul_le_mul_of_nonneg_left hkN Real.pi_pos.le
  have hInj : Set.InjOn f ↑(Finset.range m) := by
    intro k hk l hl he
    have hk' := hA k (Finset.mem_range.mp hk)
    have hl' := hA l (Finset.mem_range.mp hl)
    have hkl : a k = a l := Real.injOn_cos hk' hl' (by dsimp [f] at he; linarith)
    dsimp [a] at hkl
    have hmul := (div_left_inj' hN0.ne').mp hkl
    have hcast := (mul_right_inj' (by positivity : (2 * Real.pi) ≠ 0)).mp hmul
    exact_mod_cast hcast
  let s := @Multiset.filter ℝ (fun x => N * (x - E) ∈ Set.Icc (-16 : ℝ) 1)
    (fun _ => Classical.propDecidable _) (hamiltonian (fun _ : ZMod (n : ℕ) => 0)).charpoly.roots
  change m ≤ s.card
  have hincl : (Finset.range m).image f ⊆ s.toFinset := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hk).le
    apply Multiset.mem_toFinset.mpr
    apply (@Multiset.mem_filter ℝ _ (fun _ => Classical.propDecidable _) _ _).mpr
    refine ⟨cycleRoot n hn k, ?_⟩
    change N * (f k - E) ∈ Set.Icc (-16 : ℝ) 1
    have hiden : N * (f k - E) = 1 + N * (2 * Real.cos (a k) - 2) := by
      dsimp [E, f]
      field_simp
      <;> ring
    have hsq : N * (a k)^2 ≤ 16 := by
      have hb : 2 * Real.pi * k ≤ 8 * (m : ℝ) := calc
        2 * Real.pi * k ≤ 8 * (k : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [Real.pi_lt_four]
        _ ≤ 8 * (m : ℝ) := by linarith
      have hs := mul_le_mul hb hb (by positivity : 0 ≤ 2 * Real.pi * (k : ℝ)) (by positivity : 0 ≤ 8 * (m : ℝ))
      have hd : (2 * Real.pi * (k : ℝ))^2 / N ≤ 16 := by
        apply (div_le_iff₀ hN0).2
        rw [hN]
        nlinarith only [hs]
      calc
        N * (a k)^2 = (2 * Real.pi * (k : ℝ))^2 / N := by dsimp [a]; field_simp
        _ ≤ 16 := hd
    rw [hiden]
    constructor
    · have hc : -(a k)^2 ≤ 2 * Real.cos (a k) - 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := a k)]
      have hh := mul_le_mul_of_nonneg_left hc hN0.le
      linarith only [hh, hsq]
    · have hc : 2 * Real.cos (a k) - 2 ≤ 0 := by linarith [Real.cos_le_one (a k)]
      linarith [mul_nonpos_of_nonneg_of_nonpos hN0.le hc]
  have hh := (Finset.card_le_card hincl).trans (Multiset.toFinset_card_le s)
  rwa [Finset.card_image_of_injOn hInj, Finset.card_range] at hh

lemma indepDirac {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (w : Ω) (f : ι → Ω → ℝ) : iIndepFun f (Measure.dirac w) := by
  classical
  rw [iIndepFun_iff]
  intro s g hg
  simp only [Measure.dirac_apply, Set.indicator, Pi.one_apply, Set.mem_iInter]
  by_cases hs : ∀ i ∈ s, w ∈ g i
  · rw [if_pos hs]
    exact (Finset.prod_eq_one (fun i hi => if_pos (hs i hi))).symm
  · push Not at hs
    obtain ⟨i, hi, hgi⟩ := hs
    rw [if_neg (fun hj => hgi (hj i hi)), Finset.prod_eq_zero hi (if_neg hgi)]

end OMA.FreeEdge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163388.main) := by
  classical
  intro h
  have h' := h (Ω := PUnit) (Measure.dirac PUnit.unit) (fun _ _ _ => 0)
    (fun _ => OMA.FreeEdge.indepDirac _ _)
    (fun _ _ _ _ => IdentDistrib.refl measurable_const.aemeasurable)
    (by intro n i; simp) (by intro n i; exact MemLp.zero)
    (Set.Icc (-16) 1) isCompact_Icc
  obtain ⟨p, C, hp, hC, hB⟩ := h'
  obtain ⟨B, hB⟩ := hB
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0)
  have hm0 : 0 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_right B 0) hm)
  obtain ⟨n, E, hE, hn⟩ := OMA.FreeEdge.edgeCount m hm0
  have hbound' : Real.rpow (microscopicCount n (fun _ => 0) E (Set.Icc (-16) 1) : ℝ) p ≤ C n E := by
    simpa [integral_const] using hC n E hE
  have hcap : C n E ≤ B := hB ⟨n, E, hE, rfl⟩
  have hcount : (m : ℝ) ≤ (microscopicCount n (fun _ => 0) E (Set.Icc (-16) 1) : ℝ) := by exact_mod_cast hn
  have hpos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
  have hr := Real.rpow_le_rpow_of_exponent_le (hpos.trans hcount) hp.le
  rw [Real.rpow_one] at hr
  exact (not_lt_of_ge (hcount.trans (hr.trans (hbound'.trans hcap)))) ((le_max_left B 0).trans_lt hm)
