import OMAStatements.S_mo_197819

namespace OMA.S_mo_197819

open scoped Topology ContDiff BigOperators

noncomputable section

section SmoothTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma smooth (f : Smooth E) : ContDiff ℝ ∞ (f : E → ℝ) := f.property

private lemma continuousJet (p : E) (n : ℕ) (v : Fin n → E) :
    Continuous (fun f : Smooth E => iteratedFDeriv ℝ n (f : E → ℝ) p v) := by
  have hj : Continuous (jetMap (E := E) n) :=
    continuous_iff_le_induced.mpr (iInf_le _ n)
  change Continuous (fun f : Smooth E => jetMap n f p v)
  fun_prop

private lemma continuousValue (p : E) : Continuous (fun f : Smooth E => f p) := by
  simpa only [iteratedFDeriv_zero_apply] using
    (continuousJet p 0 (fun i => Fin.elim0 i))

private lemma firstVanishing_closed (p v : E) : IsClosed (firstVanishing p v : Set (Smooth E)) := by
  have hd : Continuous (fun f : Smooth E => fderiv ℝ (f : E → ℝ) p v) := by
    simpa only [iteratedFDeriv_one_apply] using (continuousJet p 1 (fun _ => v))
  exact (isClosed_eq (continuousValue p) continuous_const).inter
    (isClosed_eq hd continuous_const)

end SmoothTopology

private def mono (p : ℝ) (e : ℕ) : Smooth ℝ :=
  ⟨fun x => (x - p) ^ e, by
    change ContDiff ℝ ∞ (fun x : ℝ => (x - p) ^ e)
    fun_prop⟩

private def constSmooth (c : ℝ) : Smooth ℝ := ⟨fun _ => c, show ContDiff ℝ ∞ (fun _ : ℝ => c) from contDiff_const⟩

private lemma jet_mono (p : ℝ) (i e : ℕ) :
    derivative i (mono p e) p = if i = e then (e.factorial : ℝ) else 0 := by
  change iteratedDeriv i (fun x => (x - p) ^ e) p = _
  rw [iteratedDeriv_comp_sub_const i (fun x : ℝ => x ^ e) p]
  simpa using (iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := i) (m := e))

private lemma jet_mul_mono (p : ℝ) (i e : ℕ) (g : Smooth ℝ) :
    derivative i (mono p e * g) p =
      if e ≤ i then (i.choose e : ℝ) * e.factorial * derivative (i - e) g p else 0 := by
  classical
  change iteratedDeriv i ((mono p e : ℝ → ℝ) * (g : ℝ → ℝ)) p = _
  rw [iteratedDeriv_mul ((smooth _).of_le (mod_cast le_top)).contDiffAt
    ((smooth g).of_le (mod_cast le_top)).contDiffAt]
  change (∑ k ∈ Finset.range (i + 1),
    (i.choose k : ℝ) * derivative k (mono p e) p * derivative (i - k) g p) = _
  simp only [jet_mono]
  by_cases h : e ≤ i
  · rw [if_pos h, Finset.sum_eq_single e]
    · simp
    · intro k _ hk
      simp [hk]
    · simp [Finset.mem_range, Nat.lt_succ_of_le h]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    have hke : k ≠ e := by
      rw [Finset.mem_range] at hk
      omega
    simp [hke]

/-- A first nonzero derivative can be shifted to any higher order by a monomial. -/
private lemma spike (I : Ideal (Smooth ℝ)) (p : ℝ) (r : ℕ)
    (hp : p ∉ vanishingSet I r) :
    ∃ h ∈ I, (∀ i < r, derivative i h p = 0) ∧ derivative r h p ≠ 0 := by
  classical
  change ¬ (∀ f ∈ I, ∀ i ≤ r, derivative i f p = 0) at hp
  push Not at hp
  obtain ⟨f, hf, i, hi, hne⟩ := hp
  let P := fun k : ℕ => ∃ g ∈ I, derivative k g p ≠ 0
  have hex : ∃ k, P k := ⟨i, f, hf, hne⟩
  let k := Nat.find hex
  have hkr : k ≤ r := (Nat.find_min' hex (show P i from ⟨f, hf, hne⟩)).trans hi
  obtain ⟨g, hg, hgn⟩ := Nat.find_spec hex
  have hlow : ∀ j < k, derivative j g p = 0 := by
    intro j hj
    by_contra h
    exact (Nat.find_min hex (show j < Nat.find hex from hj)) ⟨g, hg, h⟩
  refine ⟨mono p (r - k) * g, I.mul_mem_left _ hg, ?_, ?_⟩
  · intro j hj
    rw [jet_mul_mono]
    split_ifs with h
    · rw [hlow _ (by omega), mul_zero]
    · rfl
  · rw [jet_mul_mono, if_pos (Nat.sub_le _ _), show r - (r - k) = k by omega]
    exact mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.sub_le _ _))))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hgn

private lemma jet_add (i : ℕ) (f g : Smooth ℝ) (p : ℝ) :
    derivative i (f + g) p = derivative i f p + derivative i g p := by
  exact iteratedDeriv_add ((smooth f).of_le (mod_cast le_top)).contDiffAt
    ((smooth g).of_le (mod_cast le_top)).contDiffAt

private lemma jet_const_mul (i : ℕ) (c : ℝ) (g : Smooth ℝ) (p : ℝ) :
    derivative i (constSmooth c * g) p = c * derivative i g p := by
  exact iteratedDeriv_const_mul_field c _

/-- Successive corrections match each Taylor coefficient and preserve the earlier ones. -/
private lemma match_jet (I : Ideal (Smooth ℝ)) (f : Smooth ℝ) (p : ℝ)
    (hf : ∀ i, p ∈ vanishingSet I i → derivative i f p = 0) (n : ℕ) :
    ∃ g ∈ I, ∀ i < n, derivative i f p = derivative i g p := by
  classical
  induction n with
  | zero => exact ⟨0, I.zero_mem, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨g, hg, hEq⟩ := ih
    by_cases hp : p ∈ vanishingSet I n
    · refine ⟨g, hg, fun i hi => ?_⟩
      by_cases h : i < n
      · exact hEq _ h
      · have he : i = n := by omega
        subst i
        exact (hf _ hp).trans ((show ∀ w ∈ I, ∀ j ≤ n, derivative j w p = 0 from hp)
          g hg n le_rfl).symm
    · obtain ⟨h, hh, hlow, hne⟩ := spike I p n hp
      let c := (derivative n f p - derivative n g p) / derivative n h p
      refine ⟨g + constSmooth c * h, I.add_mem hg (I.mul_mem_left _ hh), fun i hi => ?_⟩
      rw [jet_add, jet_const_mul]
      by_cases hlt : i < n
      · rw [hlow _ hlt, mul_zero, add_zero]
        exact hEq _ hlt
      · have he : i = n := by omega
        subst i
        rw [show c * derivative n h p = derivative n f p - derivative n g p from
          div_mul_cancel₀ _ hne]
        ring

private lemma isClosed_vanishingSet (I : Ideal (Smooth ℝ)) (n : ℕ) :
    IsClosed (vanishingSet I n) := by
  change IsClosed {p : ℝ | ∀ f ∈ I, ∀ i ≤ n, derivative i f p = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_iInter fun i =>
    isClosed_iInter fun hi => isClosed_eq
      ((smooth f).continuous_iteratedDeriv i (mod_cast le_top)) continuous_const

private lemma dim_one (hW : Whitney) (I : Ideal (Smooth ℝ))
    (hI : IsClosed (I : Set (Smooth ℝ))) :
    (∀ n, IsClosed (vanishingSet I n)) ∧
    ∀ f : Smooth ℝ, f ∈ I ↔ ∀ n p, p ∈ vanishingSet I n → ∀ i ≤ n, derivative i f p = 0 := by
  refine ⟨isClosed_vanishingSet I, fun f => ⟨?_, ?_⟩⟩
  · exact fun hf _ _ hp i hi => hp f hf i hi
  · intro hf
    have hmem : f ∈ closure (I : Set (Smooth ℝ)) := (hW I f).2 (by
      intro p n
      obtain ⟨g, hg, hEq⟩ := match_jet I f p (fun i hp => hf i p hp i le_rfl) (n + 1)
      exact ⟨g, hg, fun i hi => hEq i (Nat.lt_succ_of_le hi)⟩)
    change f ∈ (I : Set (Smooth ℝ))
    simpa only [hI.closure_eq] using hmem


private def evalHom (p : ℝ) : Smooth ℝ →+* ℝ where
  toFun f := f p
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def varyingOrder : Ideal (Smooth ℝ) :=
  RingHom.ker (evalHom 0) ⊓ firstVanishing 1 1

private lemma mem_varyingOrder {f : Smooth ℝ} :
    f ∈ varyingOrder ↔ f 0 = 0 ∧ f 1 = 0 ∧ deriv (f : ℝ → ℝ) 1 = 0 := by
  change (f 0 = 0 ∧ f 1 = 0 ∧ fderiv ℝ (f : ℝ → ℝ) 1 1 = 0) ↔ _
  rw [fderiv_apply_one_eq_deriv]

private lemma separated_orders :
    ∃ I : Ideal (Smooth ℝ), IsClosed (I : Set (Smooth ℝ)) ∧
      ∀ (X : Set ℝ) (n : ℕ),
        ¬ ∀ f : Smooth ℝ, f ∈ I ↔ ∀ p ∈ X, ∀ i ≤ n, derivative i f p = 0 := by
  refine ⟨varyingOrder, (isClosed_eq (continuousValue 0) continuous_const).inter
    (firstVanishing_closed 1 1), ?_⟩
  intro X n hX
  let f : Smooth ℝ := ⟨fun x => x * (x - 1) ^ 2, by
    change ContDiff ℝ ∞ (fun x : ℝ => x * (x - 1) ^ 2)
    fun_prop⟩
  have hdf (x : ℝ) :
      HasDerivAt (f : ℝ → ℝ) (1 * (x - 1) ^ 2 + x * (2 * (x - 1) ^ 1 * 1)) x := by
    change HasDerivAt (fun t : ℝ => t * (t - 1)^2) _ x
    convert (hasDerivAt_id x).mul (((hasDerivAt_id x).sub_const 1).pow 2) using 1 <;> rfl
  have hf : f ∈ varyingOrder := mem_varyingOrder.2
    ⟨by change 0 * (0 - 1) ^ 2 = 0; ring,
     by change 1 * (1 - 1) ^ 2 = 0; ring,
     by rw [(hdf 1).deriv]; norm_num⟩
  have hpoints : ∀ p ∈ X, p = 0 ∨ p = 1 := by
    intro p hp
    have h := (hX f).1 hf p hp 0 (Nat.zero_le _)
    change p * (p - 1) ^ 2 = 0 at h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp h))
  have hzero : (0 : ℝ) ∈ X := by
    by_contra h
    have hm : mono 1 (n + 1) ∈ varyingOrder := (hX _).2 (by
      intro p hp i hi
      rcases hpoints p hp with rfl | rfl
      · exact (h hp).elim
      · rw [jet_mono, if_neg (by omega)])
    have hm0 := (mem_varyingOrder.mp hm).1
    change (0 - 1 : ℝ) ^ (n + 1) = 0 at hm0
    exact (pow_ne_zero _ (by norm_num)) hm0
  have hn : n = 0 := by
    by_contra h
    have hz := (hX f).1 hf 0 hzero 1 (by omega)
    change iteratedDeriv 1 (f : ℝ → ℝ) 0 = 0 at hz
    rw [iteratedDeriv_one, (hdf 0).deriv] at hz
    norm_num at hz
  subst n
  let g : Smooth ℝ := ⟨fun x => x * (x - 1), by
    change ContDiff ℝ ∞ (fun x : ℝ => x * (x - 1))
    fun_prop⟩
  have hg : g ∈ varyingOrder := (hX g).2 (by
    intro p hp i hi
    have he : i = 0 := by omega
    subst i
    rcases hpoints p hp with rfl | rfl
    · change (0 : ℝ) * (0 - 1) = 0
      ring
    · change (1 : ℝ) * (1 - 1) = 0
      ring)
  have hdg : HasDerivAt (g : ℝ → ℝ) 1 1 := by
    change HasDerivAt (fun t : ℝ => t * (t - 1)) 1 1
    convert (hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_id (1 : ℝ)).sub_const 1)
      using 1 <;> first | rfl | norm_num
  have h := (mem_varyingOrder.mp hg).2.2
  rw [hdg.deriv] at h
  exact one_ne_zero h

private abbrev Plane := ℝ × ℝ

private def sumMap : Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

private def diffMap : Plane →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

private def diagonalIdeal : Ideal (Smooth Plane) := firstVanishing 0 (1, 1)

private def expDiff : Smooth Plane := ⟨fun x => Real.exp (diffMap x) - 1, by
  change ContDiff ℝ ∞ (fun x => Real.exp (diffMap x) - 1)
  exact (Real.contDiff_exp.comp diffMap.contDiff).sub contDiff_const⟩

private def sumSquared : Smooth Plane := ⟨fun x => sumMap x ^ 2, by
  change ContDiff ℝ ∞ (fun x => sumMap x ^ 2)
  exact sumMap.contDiff.pow 2⟩

private def sumSmooth : Smooth Plane := ⟨sumMap, show ContDiff ℝ ∞ (sumMap : Plane → ℝ) from sumMap.contDiff⟩

private lemma expDiff_mem : expDiff ∈ diagonalIdeal := by
  change (Real.exp (diffMap 0) - 1 = 0) ∧
    fderiv ℝ (fun x => Real.exp (diffMap x) - 1) 0 (1, 1) = 0
  constructor
  · simp
  · have h : HasFDerivAt (fun x => Real.exp (diffMap x) - 1)
        (Real.exp (diffMap 0) • diffMap) 0 := by
      exact ((Real.hasDerivAt_exp (diffMap 0)).comp_hasFDerivAt 0
        diffMap.hasFDerivAt).sub_const 1
    rw [h.fderiv]
    norm_num [diffMap]

private lemma sumSquared_mem : sumSquared ∈ diagonalIdeal := by
  change sumMap 0 ^ 2 = 0 ∧ fderiv ℝ (fun x => sumMap x ^ 2) 0 (1, 1) = 0
  constructor
  · simp
  · rw [(sumMap.hasFDerivAt.pow 2).fderiv]
    simp


/-- The exponential has a nonzero mixed derivative for every positive coordinate order. -/
private lemma expDiff_coordinate_nonzero (n : ℕ) (hn : 1 ≤ n) (a : Fin n → Fin 2)
    (p : Plane) : coordinateJet ⟨n, a⟩ expDiff p ≠ 0 := by
  let v : Fin n → Plane := fun i => if a i = 0 then (1, 0) else (0, 1)
  let w : Fin n → ℝ := fun i => diffMap (v i)
  change iteratedFDeriv ℝ n (fun x => Real.exp (diffMap x) - 1) p v ≠ 0
  have hsub :
      iteratedFDeriv ℝ n (fun x : Plane => Real.exp (diffMap x) - 1) p =
        iteratedFDeriv ℝ n (Real.exp ∘ diffMap) p := by
    change iteratedFDeriv ℝ n ((Real.exp ∘ diffMap) - (fun _ => 1)) p = _
    rw [iteratedFDeriv_sub_apply
      (((Real.contDiff_exp.comp diffMap.contDiff) : ContDiff ℝ n (Real.exp ∘ diffMap)).contDiffAt)
      contDiff_const.contDiffAt]
    rcases n with _ | n
    · omega
    · have hc : iteratedFDeriv ℝ (n + 1) (fun _ : Plane => (1 : ℝ)) p = 0 := by
        simp [iteratedFDeriv_succ_const]
      rw [hc, sub_zero]
  rw [hsub]
  change iteratedFDeriv ℝ n (Real.exp ∘ diffMap) p v ≠ 0
  rw [diffMap.iteratedFDeriv_comp_right
    (Real.contDiff_exp : ContDiff ℝ ∞ Real.exp) p (mod_cast le_top)]
  change iteratedFDeriv ℝ n Real.exp (diffMap p) w ≠ 0
  have hw : (fun i => w i • (1 : ℝ)) = w := by
    funext i
    simp
  nth_rw 1 [← hw]
  rw [ContinuousMultilinearMap.map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv,
    iteratedDeriv_eq_iterate, Real.iter_deriv_exp, smul_eq_mul]
  apply mul_ne_zero _ (Real.exp_pos _).ne'
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  dsimp [w, v]
  split_ifs <;> norm_num [diffMap]

private lemma dim_two :
    ∃ I : Ideal (Smooth Plane), IsClosed (I : Set (Smooth Plane)) ∧
      ∀ S : Set (Plane × (Σ n : ℕ, (Fin n → Fin 2))),
        ¬ ∀ f : Smooth Plane, f ∈ I ↔ ∀ pj ∈ S, coordinateJet pj.2 f pj.1 = 0 := by
  refine ⟨diagonalIdeal, firstVanishing_closed 0 (1, 1), ?_⟩
  intro S hS
  have hnot : sumSmooth ∉ diagonalIdeal := by
    intro h
    change sumMap 0 = 0 ∧ fderiv ℝ (sumMap : Plane → ℝ) 0 (1, 1) = 0 at h
    have hd := h.2
    rw [sumMap.hasFDerivAt.fderiv] at hd
    norm_num [sumMap] at hd
  apply hnot
  apply (hS _).2
  rintro ⟨p, n, a⟩ hp
  cases n with
  | zero =>
    have hSq := (hS _).1 sumSquared_mem ⟨p, 0, a⟩ hp
    simp only [coordinateJet, iteratedFDeriv_zero_apply] at hSq ⊢
    change sumMap p ^ 2 = 0 at hSq
    exact (pow_eq_zero_iff (by decide)).mp hSq
  | succ n =>
    exact (expDiff_coordinate_nonzero (n + 1) (by omega) a p
      ((hS _).1 expDiff_mem ⟨p, n + 1, a⟩ hp)).elim

end

end OMA.S_mo_197819

open OMA.S_mo_197819 in
theorem OMA.solution : type_of% @OMA.S_mo_197819.main :=
  ⟨dim_one, separated_orders, dim_two⟩
