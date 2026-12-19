import OMAStatements.S_mo_65179

/-!
For finite \(n\), the winning cones have the same probabilities under the Gaussian law
and normalized volume on the unit ball. The lattice sums converge to these volume fractions.

For the length limits, a second-moment argument finds a short cycle above a calibrated
threshold. A Gaussian tail bound excludes any given shorter length at that threshold,
and the average of the edge excesses excludes cycles using half the vertices.
-/

namespace OMA.S_mo_65179

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Pointwise
open scoped Topology

section Helpers

private lemma weight_self {n : ℕ} {R : Type} [Zero R] [Neg R] (w : Edge n → R) (i : Fin n) :
    weight w i i = 0 := by
  simp [weight]

private lemma weight_antisymm {n : ℕ} {R : Type} [AddCommGroup R] (w : Edge n → R) (i j : Fin n) :
    weight w j i = -weight w i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [weight, h, not_lt.mpr h.le]
  · simp [weight]
  · simp [weight, h, not_lt.mpr h.le]

private lemma weight_smul {n : ℕ} (a : ℝ) (w : Edge n → ℝ) (i j : Fin n) :
    weight (fun e => a * w e) i j = a * weight w i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [weight, h]
  · simp [weight]
  · simp [weight, h, not_lt.mpr h.le, mul_neg]

private lemma cycleSum_smul {n k : ℕ} (a : ℝ) (w : Edge n → ℝ) (c : Fin k ↪ Fin n) :
    cycleSum (fun e => a * w e) c = a * cycleSum w c := by
  simp [cycleSum, weight_smul, Finset.mul_sum]

private lemma wins_smul {n k : ℕ} {a : ℝ} (ha : 0 < a) (w : Edge n → ℝ) (c : Fin k ↪ Fin n) :
    wins (fun e => a * w e) c ↔ wins w c := by
  simp only [wins, nsmul_eq_mul, cycleSum_smul]
  constructor
  · intro h j hj1 hj2 d
    have := h j hj1 hj2 d
    nlinarith
  · intro h j hj1 hj2 d
    have := h j hj1 hj2 d
    nlinarith

private def permWeight {n : ℕ} {R : Type} [Zero R] [Neg R]
    (σ : Equiv.Perm (Fin n)) (w : Edge n → R) (e : Edge n) : R :=
  weight w (σ e.1.1) (σ e.1.2)

private lemma weight_permWeight {n : ℕ} {R : Type} [AddCommGroup R]
    (σ : Equiv.Perm (Fin n)) (w : Edge n → R) (i j : Fin n) :
    weight (permWeight σ w) i j = weight w (σ i) (σ j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [weight, h, permWeight]
  · simp [weight]
  · simp only [weight, h, not_lt.mpr h.le, ↓reduceDIte, permWeight]
    exact (weight_antisymm w (σ j) (σ i)).symm

private lemma cycleSum_permWeight {n k : ℕ} {R : Type} [AddCommGroup R]
    (σ : Equiv.Perm (Fin n)) (w : Edge n → R) (c : Fin k ↪ Fin n) :
    cycleSum (permWeight σ w) c = cycleSum w (c.trans σ.toEmbedding) := by
  simp [cycleSum, weight_permWeight]

private lemma wins_permWeight {n k : ℕ} {R : Type} [AddCommGroup R] [LE R]
    (σ : Equiv.Perm (Fin n)) (w : Edge n → R) (c : Fin k ↪ Fin n) :
    wins (permWeight σ w) c ↔ wins w (c.trans σ.toEmbedding) := by
  simp only [wins, cycleSum_permWeight]
  constructor
  · intro h j hj1 hj2 d
    have := h j hj1 hj2 (d.trans σ.symm.toEmbedding)
    have hcomp : (d.trans σ.symm.toEmbedding).trans σ.toEmbedding = d := by
      ext x
      simp
    simpa [hcomp] using this
  · intro h j hj1 hj2 d
    exact h j hj1 hj2 (d.trans σ.toEmbedding)

private def permEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  if h : σ e.1.1 < σ e.1.2 then ⟨(σ e.1.1, σ e.1.2), h⟩
  else ⟨(σ e.1.2, σ e.1.1), lt_of_le_of_ne (not_lt.mp h) (fun heq => by
    have : e.1.1 = e.1.2 := σ.injective heq.symm
    exact e.2.ne this)⟩

private lemma permEdge_involutive {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    permEdge σ.symm (permEdge σ e) = e := by
  dsimp [permEdge]
  split_ifs with h1 h2 h2
  · ext <;> simp
  · exfalso; apply h2; simpa using e.2
  · exfalso
    have hlt : e.1.2 < e.1.1 := by simpa using h2
    exact e.2.asymm hlt
  · ext <;> simp

private def permEdgeEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun := permEdge σ
  invFun := permEdge σ.symm
  left_inv := permEdge_involutive σ
  right_inv := permEdge_involutive σ.symm

private def permSign {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : ℝ :=
  if σ e.1.1 < σ e.1.2 then 1 else -1

private lemma permWeight_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Edge n → ℝ) (e : Edge n) :
    permWeight σ w e = permSign σ e * w (permEdge σ e) := by
  dsimp [permWeight, weight, permSign, permEdge]
  split_ifs with h1 h2
  · simp
  · simp
  · exfalso
    have hne : σ e.1.1 ≠ σ e.1.2 := fun heq => e.2.ne (σ.injective heq)
    exact h2 (lt_of_le_of_ne (not_lt.mp h1) hne.symm)

private noncomputable abbrev normal : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev gaussian (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => normal)

private lemma normal_sign (b : Prop) [Decidable b] :
    MeasurePreserving (fun x : ℝ => if b then x else -x) normal normal := by
  by_cases hb : b
  · simpa only [if_pos hb, Function.id_def] using (MeasurePreserving.id normal)
  · simp only [if_neg hb]
    exact ⟨by fun_prop, by rw [normal, gaussianReal_map_neg, neg_zero]⟩

private lemma measurePreserving_permWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permWeight σ) (gaussian (Edge n)) (gaussian (Edge n)) := by
  let e := permEdgeEquiv σ
  have hreindex : MeasurePreserving (fun w : Edge n → ℝ => fun i => w (e i))
      (gaussian (Edge n)) (gaussian (Edge n)) := by
    simpa [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft'] using
      (measurePreserving_piCongrLeft (fun _ : Edge n => normal) e.symm)
  have hsign := measurePreserving_pi (fun _ : Edge n => normal) (fun _ : Edge n => normal)
    (fun i => normal_sign (σ i.1.1 < σ i.1.2))
  convert hsign.comp hreindex using 1
  funext w i
  rw [permWeight_eq]
  by_cases h : σ i.1.1 < σ i.1.2 <;> simp [permSign, h, e, permEdgeEquiv]

private def edgeOf {n : ℕ} (i j : Fin n) (h : i ≠ j) : Edge n :=
  if hij : i < j then ⟨(i, j), hij⟩
  else ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm h)⟩

private lemma edgeOf_eq_iff {n : ℕ} {a b c d : Fin n} {hab : a ≠ b} {hcd : c ≠ d} :
    edgeOf a b hab = edgeOf c d hcd ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  by_cases h₁ : a < b <;> by_cases h₂ : c < d <;>
    simp only [edgeOf, h₁, h₂, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
  · grind
  · grind
  · grind
  · grind

private lemma rotate_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  intro h
  have hv := congrArg Fin.val h
  rw [coe_finRotate] at hv
  split_ifs at hv with hi
  · subst i
    simp at hv
  · omega

private lemma rotate_rotate_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    finRotate k (finRotate k i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  intro h
  have hv := congrArg Fin.val h
  rw [coe_finRotate, coe_finRotate] at hv
  by_cases hi : i = Fin.last (m + 2)
  · simp [hi, Fin.ext_iff] at hv
  · by_cases hj : finRotate (m + 3) i = Fin.last (m + 2)
    · have hval := congrArg Fin.val hj
      rw [coe_finRotate, if_neg hi, Fin.val_last] at hval
      rw [if_pos hj] at hv
      omega
    · rw [if_neg hj, if_neg hi] at hv
      omega

private def cycleEdge {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) : Fin k ↪ Edge n where
  toFun i := edgeOf (c i) (c (finRotate k i)) (c.injective.ne (rotate_ne hk i).symm)
  inj' i j h := by
    rcases edgeOf_eq_iff.mp h with ⟨h, _⟩ | ⟨h₁, h₂⟩
    · exact c.injective h
    · have h₁ := c.injective h₁
      have h₂ := c.injective h₂
      exact False.elim (rotate_rotate_ne hk j (h₁ ▸ h₂))

private lemma weight_eq_sign {n : ℕ} (w : Edge n → ℝ) {a b : Fin n} (h : a ≠ b) :
    weight w a b = if a < b then w (edgeOf a b h) else -w (edgeOf a b h) := by
  by_cases hab : a < b
  · simp [weight, edgeOf, hab]
  · have hba := lt_of_le_of_ne (le_of_not_gt hab) h.symm
    simp [weight, edgeOf, hab, hba]

private lemma continuous_weight {n : ℕ} (a b : Fin n) :
    Continuous (fun w : Edge n → ℝ => weight w a b) := by
  by_cases h : a = b
  · simpa only [h, weight_self] using (continuous_const : Continuous (fun _ : Edge n → ℝ => (0 : ℝ)))
  · rw [show (fun w : Edge n → ℝ => weight w a b) =
        (fun w => if a < b then w (edgeOf a b h) else -w (edgeOf a b h)) from
        funext (fun w => weight_eq_sign w h)]
    split_ifs <;> fun_prop

private lemma continuous_cycleSum {n k : ℕ} (c : Fin k ↪ Fin n) :
    Continuous (fun w : Edge n → ℝ => cycleSum w c) := by
  unfold cycleSum
  exact continuous_finsetSum _ (fun i _ => continuous_weight (c i) (c (finRotate k i)))

private lemma closed_wins {n k : ℕ} (c : Fin k ↪ Fin n) :
    IsClosed {w : Edge n → ℝ | wins w c} := by
  simp only [wins, Set.ofPred_forall, nsmul_eq_mul]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun d => isClosed_le
      (continuous_const.mul (continuous_cycleSum d)) (continuous_const.mul (continuous_cycleSum c))

private noncomputable def cycleLinear {n k : ℕ} (c : Fin k ↪ Fin n) :
    (Edge n → ℝ) →ₗ[ℝ] ℝ where
  toFun w := cycleSum w c
  map_add' x y := by
    simp only [cycleSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold weight
    split_ifs <;> simp [add_comm]
  map_smul' a w := by
    simpa only [Pi.smul_def, smul_eq_mul, RingHom.id_apply] using cycleSum_smul a w c

private lemma cycleLinear_apply {n k : ℕ} (c : Fin k ↪ Fin n) (w : Edge n → ℝ) :
    cycleLinear c w = cycleSum w c := rfl

private lemma cycleSum_single {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) (e : Edge n) :
    cycleSum (Pi.single (M := fun _ : Edge n => ℝ) e (1 : ℝ)) c =
      if h : e ∈ Set.range (cycleEdge hk c) then
        if c (Classical.choose h) < c (finRotate k (Classical.choose h)) then 1 else -1
      else 0 := by
  classical
  have he (i : Fin k) : weight (Pi.single (M := fun _ : Edge n => ℝ) e (1 : ℝ)) (c i) (c (finRotate k i)) =
      if cycleEdge hk c i = e then
        if c i < c (finRotate k i) then 1 else -1
      else 0 := by
    rw [weight_eq_sign _ (c.injective.ne (rotate_ne hk i).symm)]
    change (if c i < c (finRotate k i) then Pi.single (M := fun _ : Edge n => ℝ) e (1 : ℝ) (cycleEdge hk c i)
      else -Pi.single (M := fun _ : Edge n => ℝ) e (1 : ℝ) (cycleEdge hk c i)) = _
    by_cases h : cycleEdge hk c i = e <;> simp [h]
  unfold cycleSum
  simp_rw [he]
  by_cases h : e ∈ Set.range (cycleEdge hk c)
  · rw [dif_pos h]
    have hc := Classical.choose_spec h
    rw [Finset.sum_eq_single (Classical.choose h)]
    · rw [if_pos hc]
    · intro i _ hi
      simp [show cycleEdge hk c i ≠ e from fun eq => hi ((cycleEdge hk c).injective (eq.trans hc.symm))]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro i _
    simp [show cycleEdge hk c i ≠ e from fun eq => h ⟨i, eq⟩]

private lemma equal_cycle_step {n k : ℕ} (hk : 3 ≤ k) {c d : Fin k ↪ Fin n}
    (h : cycleLinear c = cycleLinear d) (i : Fin k) :
    ∃ j, c i = d j ∧ c (finRotate k i) = d (finRotate k j) := by
  classical
  let e := cycleEdge hk c i
  have hc : e ∈ Set.range (cycleEdge hk c) := ⟨i, rfl⟩
  have hci : Classical.choose hc = i := (cycleEdge hk c).injective (Classical.choose_spec hc)
  have he := DFunLike.congr_fun h (Pi.single (M := fun _ : Edge n => ℝ) e (1 : ℝ))
  rw [cycleLinear_apply, cycleLinear_apply, cycleSum_single hk, cycleSum_single hk,
    dif_pos hc, hci] at he
  by_cases hd : e ∈ Set.range (cycleEdge hk d)
  · rw [dif_pos hd] at he
    refine ⟨Classical.choose hd, ?_⟩
    have hh := (Classical.choose_spec hd : cycleEdge hk d (Classical.choose hd) = e)
    rcases (edgeOf_eq_iff (hab := d.injective.ne (rotate_ne hk _).symm)
      (hcd := c.injective.ne (rotate_ne hk i).symm)).mp hh with hdir | hrev
    · exact ⟨hdir.1.symm, hdir.2.symm⟩
    · rw [hrev.1, hrev.2] at he
      rcases lt_or_gt_of_ne (c.injective.ne (rotate_ne hk i)) with hl | hl
      · rw [if_neg (not_lt_of_gt hl), if_pos hl] at he
        norm_num at he
      · rw [if_pos hl, if_neg (not_lt_of_gt hl)] at he
        norm_num at he
  · rw [dif_neg hd] at he
    split_ifs at he <;> norm_num at he

private lemma rotate_iterate_transitive {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    ∃ r : Fin k, (finRotate k)^[r.val] i = j := by
  have := NeZero.of_pos (show 0 < k by omega)
  refine ⟨j - i, ?_⟩
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_comm, sub_add_cancel]

private lemma cycleSum_finCycle {n k : ℕ} (w : Edge n → ℝ)
    (c : Fin k ↪ Fin n) (r : Fin k) :
    cycleSum w ((finCycle r).toEmbedding.trans c) = cycleSum w c := by
  have := r.neZero
  simp only [cycleSum, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  refine Fintype.sum_equiv (finCycle r) _ _ fun i => ?_
  rw [finCycle_apply, finCycle_apply, finRotate_apply, finRotate_apply, add_right_comm]

private lemma cycleLinear_eq_iff {n k : ℕ} (hk : 3 ≤ k) (c d : Fin k ↪ Fin n) :
    cycleLinear c = cycleLinear d ↔ ∃ r : Fin k, c = (finCycle r).toEmbedding.trans d := by
  have := NeZero.of_pos (show 0 < k by omega)
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ := equal_cycle_step hk h 0
    refine ⟨r, ?_⟩
    apply Function.Embedding.ext
    intro i
    obtain ⟨s, hs⟩ := rotate_iterate_transitive hk 0 i
    have step (m : ℕ) :
        c ((finRotate k)^[m] 0) = d ((finRotate k)^[m] r) := by
      induction m with
      | zero => exact hr
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨j, hj, hj'⟩ := equal_cycle_step hk h ((finRotate k)^[m] 0)
        rwa [← d.injective (hj.symm.trans ih)]
    rw [← hs]
    simpa [← finCycle_eq_finRotate_iterate, finCycle_apply, add_comm] using step s.val
  · rintro ⟨r, rfl⟩
    apply LinearMap.ext
    intro x
    exact cycleSum_finCycle x d r

private noncomputable def normalCoeff : ℝ := (Real.sqrt (2 * Real.pi))⁻¹

private lemma normalCoeff_pos : 0 < normalCoeff := by
  unfold normalCoeff
  positivity

private lemma normal_pdf (x : ℝ) :
    gaussianPDFReal 0 1 x = normalCoeff * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal, normalCoeff]

private noncomputable def energy {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ :=
  ∑ i, (w i) ^ 2

private lemma continuous_energy {ι : Type*} [Fintype ι] :
    Continuous (energy : (ι → ℝ) → ℝ) := by
  unfold energy
  fun_prop

private lemma energy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_smul {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → ℝ) :
    energy (a • x) = a ^ 2 * energy x := by
  simp [energy, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private noncomputable def density {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 1 (w i)

private lemma density_nonneg {ι : Type*} [Fintype ι] (w : ι → ℝ) : 0 ≤ density w :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

private lemma density_integrable {ι : Type*} [Fintype ι] :
    Integrable (density : (ι → ℝ) → ℝ) :=
  Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (fun _ => integrable_gaussianPDFReal _ _)

private lemma density_radial {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    density w = normalCoeff ^ Fintype.card ι * Real.exp (-energy w / 2) := by
  simp_rw [density, normal_pdf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, energy, ← Finset.sum_div, Finset.sum_neg_distrib]

private lemma gaussian_density {ι : Type*} [Fintype ι] :
    gaussian ι = volume.withDensity (fun w : ι → ℝ => ENNReal.ofReal (density w)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal density_integrable.restrict
      (ae_of_all _ density_nonneg)]
  simp_rw [gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))]
  congr 1
  let f (i : ι) := (s i).indicator (gaussianPDFReal 0 1)
  have heq : (univ.pi s).indicator density = fun w => ∏ i, f i (w i) := by
    funext w
    by_cases hw : ∀ i, w i ∈ s i
    · simp [Set.indicator_of_mem, Set.mem_univ_pi.mpr hw, f, density, hw]
    · have hnot : w ∉ univ.pi s := fun h => hw (Set.mem_univ_pi.mp h)
      obtain ⟨i, hi⟩ := not_forall.mp hw
      rw [Set.indicator_of_notMem hnot]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [← integral_indicator (MeasurableSet.univ_pi hs), heq,
    integral_fintype_prod_volume_eq_prod]
  simp only [f, integral_indicator (hs _)]

private lemma gaussian_real_integral {ι : Type*} [Fintype ι]
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    (gaussian ι).real s = ∫ w in s, density w := by
  rw [measureReal_def, gaussian_density, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal density_integrable.restrict
      (ae_of_all _ density_nonneg), ENNReal.toReal_ofReal]
  exact integral_nonneg density_nonneg

/-- Distinct linear forms agree only on a Gaussian-null hyperplane. -/
private lemma ae_distinct_sums {n k : ℕ} :
    ∀ᵐ w ∂gaussian (Edge n), ∀ c d : Fin k ↪ Fin n,
      cycleSum w c = cycleSum w d → cycleLinear c = cycleLinear d := by
  classical
  rw [ae_all_iff]
  intro c
  rw [ae_all_iff]
  intro d
  by_cases h : cycleLinear c = cycleLinear d
  · exact ae_of_all _ fun _ _ => h
  · have hker : LinearMap.ker (cycleLinear c - cycleLinear d) ≠ ⊤ := by
      rwa [Ne, LinearMap.ker_eq_top, sub_eq_zero]
    have hnull := Measure.addHaar_submodule (volume : Measure (Edge n → ℝ)) _ hker
    have habs : gaussian (Edge n) ≪ (volume : Measure (Edge n → ℝ)) := by
      rw [gaussian_density]
      exact withDensity_absolutelyContinuous _ _
    have hae := compl_mem_ae_iff.mpr (habs hnull)
    filter_upwards [hae] with w hw he
    exact (hw (LinearMap.mem_ker.mpr (sub_eq_zero.mpr he))).elim

private lemma wins_eq_card_rotations {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n)
    (w : Edge n → ℝ)
    (hw : ∀ c d : Fin k ↪ Fin n, cycleSum w c = cycleSum w d → cycleLinear c = cycleLinear d)
    {c : Fin k ↪ Fin n} (hc : wins w c) :
    Nat.card {d : Fin k ↪ Fin n // wins w d} = k := by
  classical
  have := NeZero.of_pos (show 0 < k by omega)
  let f (r : Fin k) : {d : Fin k ↪ Fin n // wins w d} :=
    ⟨(finCycle r).toEmbedding.trans c, by simpa only [wins, cycleSum_finCycle] using hc⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j h => ?_, fun ⟨d, hd⟩ => ?_⟩
    · have := congrArg (fun e : {d : Fin k ↪ Fin n // wins w d} => e.val 0) h
      simpa [f, finCycle_apply, c.injective.eq_iff] using this
    · have heq : cycleSum w d = cycleSum w c := by
        have hdc := hc k hk hn d
        have hcd := hd k hk hn c
        simp only [nsmul_eq_mul] at hdc hcd
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        exact le_antisymm ((mul_le_mul_iff_right₀ hk0).mp hdc)
          ((mul_le_mul_iff_right₀ hk0).mp hcd)
      obtain ⟨r, hr⟩ := (cycleLinear_eq_iff hk d c).mp (hw d c heq)
      exact ⟨r, Subtype.ext hr.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

private lemma gaussian_wins_eq {n k : ℕ} (c d : Fin k ↪ Fin n) :
    (gaussian (Edge n)).real {w | wins w c} = (gaussian (Edge n)).real {w | wins w d} := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair c d c.injective d.injective
  have hcomp : c.trans σ.toEmbedding = d := Function.Embedding.ext hσ
  have heq : permWeight σ ⁻¹' {w : Edge n → ℝ | wins w c} = {w | wins w d} := by
    ext x
    change wins (permWeight σ x) c ↔ wins x d
    rw [wins_permWeight, hcomp]
  rw [← heq, (measurePreserving_permWeight σ).measureReal_preimage
    (closed_wins c).measurableSet.nullMeasurableSet]

private lemma probability_eq_card_mul {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    probability n k = ((n.choose k * (k - 1).factorial : ℕ) : ℝ) *
      (gaussian (Edge n)).real {w | wins w (canonical hn)} := by
  classical
  let μ := gaussian (Edge n)
  let A (c : Fin k ↪ Fin n) : Set (Edge n → ℝ) := {w | wins w c}
  let U := ⋃ c, A c
  have hm (c) : MeasurableSet (A c) := (closed_wins c).measurableSet
  have hU : MeasurableSet U := MeasurableSet.iUnion hm
  have hprob : probability n k = μ.real U := by
    unfold probability
    congr 1
    ext w
    simp [hk, U, A]
  have hsum : (fun w => ∑ c, (A c).indicator (1 : (Edge n → ℝ) → ℝ) w) =ᵐ[μ]
      (fun w => (k : ℝ) * U.indicator (1 : (Edge n → ℝ) → ℝ) w) := by
    filter_upwards [ae_distinct_sums (n := n) (k := k)] with w hw
    by_cases hu : ∃ c : Fin k ↪ Fin n, wins w c
    · have hu' : w ∈ U := by simpa [U, A] using hu
      obtain ⟨c, hc⟩ := hu
      have hh := wins_eq_card_rotations hk hn w hw hc
      rw [Set.indicator_of_mem hu', Pi.one_apply, mul_one]
      simp only [A, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
      have hcard : Fintype.card {d : Fin k ↪ Fin n // wins w d} =
          (Finset.univ.filter (fun d : Fin k ↪ Fin n => wins w d)).card :=
        Fintype.subtype_card _ (fun d => by simp)
      rw [Nat.card_eq_fintype_card, hcard] at hh
      exact_mod_cast hh
    · have hu' : w ∉ U := by simpa [U, A] using hu
      rw [Set.indicator_of_notMem hu', mul_zero]
      exact Finset.sum_eq_zero fun c _ => Set.indicator_of_notMem (fun h => hu ⟨c, h⟩) _
  have hint := integral_congr_ae hsum
  rw [integral_finsetSum, integral_const_mul, integral_indicator_one hU, ← hprob] at hint
  · simp_rw [integral_indicator_one (hm _), A, μ, gaussian_wins_eq _ (canonical hn),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hint
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_eq_factorial_mul_choose,
      show k.factorial = k * (k - 1).factorial by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        congr 1
        omega,
      Nat.cast_mul, Nat.cast_mul] at hint
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [Nat.cast_mul]
    linarith [(mul_left_cancel₀ hk0.ne'
      (show (k : ℝ) * (((n.choose k : ℕ) : ℝ) * ((k - 1).factorial : ℝ) *
          (gaussian (Edge n)).real (A (canonical hn))) = (k : ℝ) * probability n k by
        simpa [mul_assoc, mul_comm, mul_left_comm, A] using hint))]
  · exact fun c _ => (integrable_const (1 : ℝ)).indicator (hm c)

end Helpers

section Lattice

open scoped Classical

private def unitEnergy (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {w | energy w ≤ 1}

private lemma convex_energy_sublevel {ι : Type*} [Fintype ι] (r : ℝ) :
    Convex ℝ {x : ι → ℝ | energy x ≤ r} := by
  intro x hx y hy a b ha hb hab
  have hx' : energy x ≤ r := hx
  have hy' : energy y ≤ r := hy
  change energy (a • x + b • y) ≤ r
  calc
    energy (a • x + b • y) ≤ a * energy x + b * energy y := by
      simp only [energy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))
      have heq : (a * x i + b * y i) ^ 2 =
          a * (x i) ^ 2 + b * (y i) ^ 2 - a * b * (x i - y i) ^ 2 := by
        rw [show b = 1 - a by linarith]
        ring
      rw [heq]
      linarith
    _ ≤ r := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left hx' ha)
        (mul_le_mul_of_nonneg_left hy' hb)
      rwa [← add_mul, hab, one_mul] at hh

private lemma isClosed_unitEnergy (ι : Type*) [Fintype ι] : IsClosed (unitEnergy ι) :=
  isClosed_le continuous_energy continuous_const

private lemma energy_le_one_coord {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : w ∈ unitEnergy ι) (i : ι) : |w i| ≤ 1 := by
  have he : (w i) ^ 2 ≤ energy w :=
    Finset.single_le_sum (f := fun i => (w i) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have he' : energy w ≤ 1 := hw
  nlinarith [sq_abs (w i), abs_nonneg (w i)]

private lemma bounded_unitEnergy (ι : Type*) [Fintype ι] :
    Bornology.IsBounded (unitEnergy ι) := by
  apply Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1) |>.subset
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  simpa only [Real.norm_eq_abs] using energy_le_one_coord hx

private lemma unitEnergy_volume_ne_zero (ι : Type*) [Fintype ι] :
    volume (unitEnergy ι) ≠ 0 := by
  have hh : IsOpen {x : ι → ℝ | energy x < 1} := isOpen_lt continuous_energy continuous_const
  have hn : ({x : ι → ℝ | energy x < 1} : Set _).Nonempty :=
    ⟨0, by simp [energy]⟩
  exact ne_of_gt <| lt_of_lt_of_le (pos_iff_ne_zero.mpr (hh.measure_ne_zero volume hn))
    (measure_mono fun x (hx : energy x < 1) => hx.le)

private lemma convex_wins {n k : ℕ} (c : Fin k ↪ Fin n) :
    Convex ℝ {w : Edge n → ℝ | wins w c} := by
  intro x (hx : wins x c) y (hy : wins y c) a b ha hb _ j hj hn d
  simp only [nsmul_eq_mul] at hx hy ⊢
  change (k : ℝ) * cycleLinear d (a • x + b • y) ≤ (j : ℝ) * cycleLinear c (a • x + b • y)
  simp only [map_add, map_smul, smul_eq_mul, cycleLinear_apply]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hx j hj hn d) ha)
    (mul_le_mul_of_nonneg_left (hy j hj hn d) hb)
  simp only [nsmul_eq_mul] at h
  linarith only [h]

private lemma volume_cone_sublevel {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : Set (ι → ℝ)} (hC : ∀ a : ℝ, 0 < a → ∀ w, a • w ∈ C ↔ w ∈ C)
    (r : ℝ) :
    volume (C ∩ {w : ι → ℝ | energy w ≤ r}) =
      (volume (C ∩ unitEnergy ι) / volume (unitEnergy ι)) * volume {w : ι → ℝ | energy w ≤ r} := by
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · have hh : {w : ι → ℝ | energy w ≤ r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w (hw : energy w ≤ r) =>
        (not_le_of_gt hn) ((energy_nonneg w).trans hw)
    simp [hh]
  · have hh : {w : ι → ℝ | energy w ≤ 0} ⊆ {0} := by
      intro x (hx : energy x ≤ 0)
      rw [Set.mem_singleton_iff]
      funext i
      have he : (x i) ^ 2 ≤ energy x :=
        Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      change x i = 0
      have hz := le_antisymm (he.trans hx) (sq_nonneg _)
      simpa using hz
    have hz : volume {w : ι → ℝ | energy w ≤ 0} = 0 := measure_mono_null hh (measure_singleton _)
    rw [measure_mono_null inter_subset_right hz, hz, mul_zero]
  · let a := Real.sqrt r
    have ha : 0 < a := Real.sqrt_pos.2 hp
    have hasq : a ^ 2 = r := Real.sq_sqrt hp.le
    have hset : {w : ι → ℝ | energy w ≤ r} = a • unitEnergy ι := by
      rw [← preimage_smul_inv₀ ha.ne']
      ext w
      change energy w ≤ r ↔ energy (a⁻¹ • w) ≤ 1
      rw [energy_smul, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos ha), hasq, one_mul]
    have hsetC : C ∩ {w : ι → ℝ | energy w ≤ r} = a • (C ∩ unitEnergy ι) := by
      rw [hset, ← preimage_smul_inv₀ ha.ne', ← preimage_smul_inv₀ ha.ne', preimage_inter]
      ext w
      change (w ∈ C ∧ a⁻¹ • w ∈ unitEnergy ι) ↔
        (a⁻¹ • w ∈ C ∧ a⁻¹ • w ∈ unitEnergy ι)
      rw [hC _ (inv_pos.mpr ha)]
    rw [hsetC, hset, Measure.addHaar_smul_of_nonneg _ ha.le,
      Measure.addHaar_smul_of_nonneg _ ha.le]
    have h₀ := unitEnergy_volume_ne_zero ι
    have htop : volume (unitEnergy ι) ≠ ∞ := (bounded_unitEnergy ι).measure_lt_top.ne
    rw [← mul_assoc, mul_comm (_ / _) _, mul_assoc, ENNReal.div_mul_cancel h₀ htop]

/-- Each positive radial sublevel has the same volume fraction in the cone.
The layer-cake formula transfers this fraction to the Gaussian measure. -/
private lemma gaussian_cone {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : Set (ι → ℝ)} (hm : MeasurableSet C)
    (hC : ∀ a : ℝ, 0 < a → ∀ w, a • w ∈ C ↔ w ∈ C) :
    (gaussian ι).real C = volume.real (C ∩ unitEnergy ι) / volume.real (unitEnergy ι) := by
  let p := volume (C ∩ unitEnergy ι) / volume (unitEnergy ι)
  suffices hh : gaussian ι C = p by
    simpa only [measureReal_def, ENNReal.toReal_div, p] using congrArg ENNReal.toReal hh
  have hq : ∀ t > 0, (volume.restrict C) {w : ι → ℝ | t ≤ density w} =
      p * volume {w : ι → ℝ | t ≤ density w} := by
    intro t ht
    let d := normalCoeff ^ Fintype.card ι
    have hd : 0 < d := pow_pos normalCoeff_pos _
    have hs : {w : ι → ℝ | t ≤ density w} =
        {w : ι → ℝ | energy w ≤ -(2 * Real.log (t / d))} := by
      ext w
      change t ≤ density w ↔ energy w ≤ -(2 * Real.log (t / d))
      rw [density_radial, ← div_le_iff₀' hd, ← Real.log_le_iff_le_exp (div_pos ht hd)]
      constructor <;> intro hh <;> linarith only [hh]
    have hclosed : IsClosed {w : ι → ℝ | energy w ≤ -(2 * Real.log (t / d))} :=
      isClosed_le continuous_energy continuous_const
    rw [hs, Measure.restrict_apply hclosed.measurableSet, inter_comm]
    exact volume_cone_sublevel hC _
  calc
    gaussian ι C = ∫⁻ w in C, ENNReal.ofReal (density w) := by
      rw [gaussian_density, withDensity_apply _ hm]
    _ = ∫⁻ t in Ioi (0 : ℝ), (volume.restrict C) {w : ι → ℝ | t ≤ density w} :=
      lintegral_eq_lintegral_meas_le _ (ae_of_all _ density_nonneg)
        density_integrable.aemeasurable.restrict
    _ = ∫⁻ t in Ioi (0 : ℝ), p * volume {w : ι → ℝ | t ≤ density w} := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hq t ht
    _ = p * gaussian ι univ := by
      rw [lintegral_const_mul', ← lintegral_eq_lintegral_meas_le volume
        (ae_of_all _ density_nonneg) density_integrable.aemeasurable,
        gaussian_density, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact ENNReal.div_ne_top (measure_ne_top_of_subset inter_subset_right
        (bounded_unitEnergy ι).measure_lt_top.ne) (unitEnergy_volume_ne_zero ι)
    _ = p := by simp

private noncomputable def scaledGrid {n m : ℕ} (v : Edge n → Fin (2*m+1)) (e : Edge n) : ℝ :=
  (gridWeight v e : ℝ) / m

private noncomputable def gridPoints (n m : ℕ) (s : Set (Edge n → ℝ)) :
    Finset (Edge n → Fin (2*m+1)) :=
  Finset.univ.filter (fun v => scaledGrid v ∈ s)

private lemma scaledGrid_ball {n m : ℕ} (hm : 0 < m) (v : Edge n → Fin (2*m+1)) :
    scaledGrid v ∈ unitEnergy (Edge n) ↔ v ∈ ball n m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [ball, Finset.mem_filter]
  change (∑ e, ((gridWeight v e : ℝ) / m)^2) ≤ 1 ↔
    v ∈ Finset.univ ∧ (∑ e, (gridWeight v e)^2) ≤ (m : ℤ)^2
  simp_rw [div_pow, ← Finset.sum_div, div_le_iff₀ (sq_pos_of_pos hm'), one_mul,
    Finset.mem_univ, true_and]
  exact_mod_cast Iff.rfl

private lemma scaledGrid_wins {n k m : ℕ} (hm : 0 < m)
    (v : Edge n → Fin (2*m+1)) (c : Fin k ↪ Fin n) :
    wins (scaledGrid v) c ↔ wins (gridWeight v) c := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have heq : scaledGrid v = fun e => (m : ℝ)⁻¹ * (gridWeight v e : ℝ) := by
    funext e
    simp [scaledGrid, div_eq_mul_inv, mul_comm]
  rw [heq, wins_smul (inv_pos.mpr hm')]
  have hsum (j : ℕ) (d : Fin j ↪ Fin n) :
      cycleSum (fun e => (gridWeight v e : ℝ)) d = ((cycleSum (gridWeight v) d : ℤ) : ℝ) := by
    unfold cycleSum
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    unfold weight
    split_ifs <;> simp
  simp only [wins, hsum, nsmul_eq_mul]
  constructor <;> intro h j hj hn d <;> have hh := h j hj hn d <;> exact_mod_cast hh

open BoxIntegral.unitPartition in
private lemma card_grid_inter {n m : ℕ} (hm : 0 < m) (s : Set (Edge n → ℝ))
    (hs : s ⊆ unitEnergy (Edge n)) :
    Nat.card ↑(s ∩ (m : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Edge n))) :
      Set (Edge n → ℝ))) =
      (gridPoints n m s).card := by
  classical
  have := NeZero.of_pos hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let T := gridPoints n m s
  let f (v : T) : ↑(s ∩ (m : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Edge n))) :
      Set (Edge n → ℝ))) :=
    ⟨scaledGrid v.val, (Finset.mem_filter.mp v.property).2,
      mem_smul_span_iff.mpr fun i => ⟨gridWeight v.val i, by
        change (gridWeight v.val i : ℝ) = (m : ℝ) * ((gridWeight v.val i : ℝ) / m)
        field_simp⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro v u h
      apply Subtype.ext
      funext i
      apply Fin.ext
      have hh := congrArg (fun w => w.val i) h
      change (gridWeight v.val i : ℝ) / m = (gridWeight u.val i : ℝ) / m at hh
      have hz := (div_left_inj' hm'.ne').mp hh
      simp only [gridWeight, Int.cast_sub, Int.cast_natCast] at hz
      have hval : ((v.val i).val : ℝ) = ((u.val i).val : ℝ) := sub_left_inj.mp hz
      exact_mod_cast hval
    · intro w
      have hw : w.val ∈ s := w.property.1
      have hz := mem_smul_span_iff.mp w.property.2
      choose z hz using hz
      have he (i : Edge n) : (z i : ℝ) = m * w.val i := hz i
      have hbound (i : Edge n) : -(m : ℤ) ≤ z i ∧ z i ≤ m := by
        have hi := abs_le.mp (energy_le_one_coord (hs hw) i)
        constructor
        · exact_mod_cast (show -(m : ℝ) ≤ (z i : ℝ) by rw [he]; nlinarith [mul_le_mul_of_nonneg_left hi.1 hm'.le])
        · exact_mod_cast (show (z i : ℝ) ≤ (m : ℝ) by rw [he]; nlinarith [mul_le_mul_of_nonneg_left hi.2 hm'.le])
      let v (i : Edge n) : Fin (2*m+1) := ⟨(z i + m).toNat, by have := hbound i; omega⟩
      have heq : scaledGrid v = w.val := by
        funext i
        have hv : gridWeight v i = z i := by
          have := hbound i
          simp only [gridWeight, v]
          omega
        rw [scaledGrid, hv, he, mul_div_cancel_left₀ _ hm'.ne']
      exact ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hw⟩⟩, Subtype.ext heq⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
    Fintype.card_coe]

private lemma grid_tendsto {n : ℕ} {s : Set (Edge n → ℝ)}
    (hs : s ⊆ unitEnergy (Edge n)) (hc : Convex ℝ s) (hm : MeasurableSet s) :
    Tendsto (fun m : ℕ =>
      ((gridPoints n m s).card : ℝ) /
        (m : ℝ) ^ Fintype.card (Edge n)) atTop (𝓝 (volume.real s)) := by
  classical
  refine (tendsto_card_div_pow_atTop_volume s ((bounded_unitEnergy _).subset hs) hm
    (hc.addHaar_frontier volume)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hpos
  rw [card_grid_inter hpos s hs]

private lemma approximation_tendsto (n k : ℕ) (hk : 3 ≤ k) (hn : k ≤ n) :
    Tendsto (fun m => approximation n k m hn) atTop (𝓝 (probability n k)) := by
  classical
  let U := unitEnergy (Edge n)
  let W : Set (Edge n → ℝ) := {w | wins w (canonical hn)}
  have hB := grid_tendsto (s := U) Subset.rfl (convex_energy_sublevel 1)
    (isClosed_unitEnergy _).measurableSet
  have hG := grid_tendsto (s := W ∩ U) inter_subset_right
    ((convex_wins _).inter (convex_energy_sublevel 1))
    ((closed_wins _).measurableSet.inter (isClosed_unitEnergy _).measurableSet)
  have hvol : volume.real U ≠ 0 := ENNReal.toReal_ne_zero.mpr
    ⟨unitEnergy_volume_ne_zero _, (bounded_unitEnergy _).measure_lt_top.ne⟩
  have he : Nonempty (Edge n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩⟩
  rw [probability_eq_card_mul hk hn, gaussian_cone (C := W) (closed_wins _).measurableSet
    (fun a ha w => wins_smul ha w _)]
  refine (tendsto_const_nhds.mul (hG.div hB hvol)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hB' : gridPoints n m U =
      ball n m := by
    ext v
    simpa only [gridPoints, Finset.mem_filter, Finset.mem_univ, true_and] using scaledGrid_ball hm v
  have hG' : gridPoints n m (W ∩ U) =
      (ball n m).filter (fun v => wins (gridWeight v) (canonical hn)) := by
    ext v
    simp only [gridPoints, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff]
    rw [scaledGrid_ball hm v, and_comm]
    exact and_congr_right fun _ => scaledGrid_wins hm v _
  change (_ : ℝ) * ((↑(_ : ℕ) / (m : ℝ) ^ Fintype.card (Edge n)) /
    (↑(_ : ℕ) / (m : ℝ) ^ Fintype.card (Edge n))) = _
  rw [hB', hG', div_div_div_cancel_right₀ (by positivity)]
  unfold approximation
  ring

end Lattice

section GaussianBounds

private lemma indep_coords {ι : Type*} [Fintype ι] :
    iIndepFun (fun (i : ι) (w : ι → ℝ) => w i) (gaussian ι) := by
  exact iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

private lemma signed_coords {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ↪ ι) (sign : κ → Prop) [DecidablePred sign] :
    MeasurePreserving (fun (w : ι → ℝ) i => if sign i then w (e i) else -w (e i))
      (gaussian ι) (gaussian κ) := by
  classical
  let X (i : κ) (w : ι → ℝ) := if sign i then w (e i) else -w (e i)
  have hX (i : κ) : MeasurePreserving (X i) (gaussian ι) normal :=
    (normal_sign (sign i)).comp (measurePreserving_eval (fun _ : ι => normal) (e i))
  refine ⟨measurable_pi_iff.mpr (fun i => (hX i).measurable), ?_⟩
  have hind : iIndepFun X (gaussian ι) := by
    exact (indep_coords.precomp e.injective).comp
      (fun i (x : ℝ) => if sign i then x else -x) (fun i => (normal_sign (sign i)).measurable)
  change (gaussian ι).map (fun w i => X i w) = _
  rw [(iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (hX i).measurable.aemeasurable)).mp hind]
  simp_rw [(hX _).map_eq]

private def cycleWeights {n k : ℕ} (c : Fin k ↪ Fin n)
    (w : Edge n → ℝ) (i : Fin k) : ℝ := weight w (c i) (c (finRotate k i))

private lemma law_cycleWeights {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) :
    MeasurePreserving (cycleWeights c) (gaussian (Edge n)) (gaussian (Fin k)) := by
  convert signed_coords (cycleEdge hk c) (fun i => c i < c (finRotate k i)) using 1
  funext w i
  exact weight_eq_sign w (c.injective.ne (rotate_ne hk i).symm)

private lemma law_gaussian_sum (k : ℕ) :
    MeasurePreserving (fun (w : Fin k → ℝ) => ∑ i, w i)
      (gaussian (Fin k)) (gaussianReal 0 k) := by
  have hm : Measurable (fun (w : Fin k → ℝ) => ∑ i, w i) := by fun_prop
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := gaussian (Fin k)) hm.aemeasurable
  apply Measure.ext_of_charFun
  rw [indep_coords.charFun_map_fun_sum_eq_prod (fun i => (measurable_pi_apply i).aemeasurable)]
  simp_rw [(measurePreserving_eval (fun _ : Fin k => normal) _).map_eq]
  funext t
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change charFun normal t ^ k = charFun (gaussianReal 0 k) t
  rw [normal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma law_cycleSum {n k : ℕ} (hk : 3 ≤ k) (c : Fin k ↪ Fin n) :
    MeasurePreserving (fun w => cycleSum w c) (gaussian (Edge n)) (gaussianReal 0 k) :=
  (law_gaussian_sum k).comp (law_cycleWeights hk c)

private lemma normal_tail {a : ℝ} (ha : 0 < a) :
    normal.real (Ici a) ≤ normalCoeff * Real.exp (-(a ^ 2) / 2) / a := by
  have hint : IntegrableOn (fun x : ℝ =>
      (normalCoeff * Real.exp (a ^ 2 / 2)) * Real.exp (-a * x)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) a).const_mul _
  have heq : normal.real (Ici a) = ∫ x in Ioi a, gaussianPDFReal 0 1 x := by
    rw [measureReal_def, normal, gaussianReal_apply_eq_integral 0 (by norm_num),
      ENNReal.toReal_ofReal, setIntegral_congr_set Ioi_ae_eq_Ici]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [heq]
  calc
    _ ≤ ∫ x in Ioi a, (normalCoeff * Real.exp (a ^ 2 / 2)) * Real.exp (-a * x) := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).restrict hint measurableSet_Ioi
      intro x _
      rw [normal_pdf, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) normalCoeff_pos.le
      nlinarith [sq_nonneg (x - a)]
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
      rw [neg_div_neg_eq, neg_mul, ← mul_div_assoc, mul_assoc, ← Real.exp_add,
        show a ^ 2 / 2 + -(a * a) = -(a ^ 2) / 2 by ring]

private lemma abs_normal_tail {a : ℝ} (ha : 0 < a) :
    normal.real {x : ℝ | a ≤ |x|} ≤ 2 * normalCoeff * Real.exp (-(a ^ 2) / 2) / a := by
  have hs : {x : ℝ | a ≤ |x|} = Ici a ∪ (fun x : ℝ => -x) ⁻¹' Ici a := by
    ext x
    simp only [mem_ofPred_eq, abs_eq_max_neg, le_sup_iff, mem_union, mem_Ici, mem_preimage]
  rw [hs]
  calc
    _ ≤ normal.real (Ici a) + normal.real ((fun x : ℝ => -x) ⁻¹' Ici a) :=
      measureReal_union_le _ _
    _ = 2 * normal.real (Ici a) := by
      have h := (normal_sign False).measureReal_preimage (s := Ici a) measurableSet_Ici.nullMeasurableSet
      simp only [if_false] at h
      rw [h]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc, mul_div_assoc] using
        mul_le_mul_of_nonneg_left (normal_tail ha) (by norm_num : (0 : ℝ) ≤ 2)

private noncomputable def excess (a x : ℝ) : ℝ := max (x - a) 0

private lemma measurable_excess (a : ℝ) : Measurable (excess a) := by
  unfold excess
  fun_prop

private lemma excess_nonneg (a x : ℝ) : 0 ≤ excess a x := le_max_right _ _

private lemma integrable_excess (a : ℝ) : Integrable (excess a) normal :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num) |>.sub
    (integrable_const a)).sup (integrable_const 0)

private lemma expected_excess {a : ℝ} (ha : 0 < a) :
    (∫ x, excess a x ∂normal) ≤ 4 * normalCoeff * Real.exp (-(a ^ 2) / 2) / a ^ 2 := by
  rw [normal, integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [smul_eq_mul]
  have hI : (Ioi a).indicator (fun x => gaussianPDFReal 0 1 x * (x - a)) =
      (fun x => gaussianPDFReal 0 1 x * excess a x) := by
    funext x
    by_cases h : a < x
    · simp [Set.indicator_of_mem, h, excess, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [Set.indicator_of_notMem, h, excess, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  rw [← hI, integral_indicator measurableSet_Ioi]
  have hC := normalCoeff_pos
  have hpoint (x : ℝ) : gaussianPDFReal 0 1 x * (x - a) ≤
      (2 / a * normalCoeff) * Real.exp ((-a / 2) * x) := by
    have hle : x - a ≤ (2 / a) * Real.exp (a * (x - a) / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith [Real.add_one_le_exp (a * (x-a) / 2)]
    rw [normal_pdf]
    calc
      _ ≤ (normalCoeff * Real.exp (-(x ^ 2) / 2)) *
          ((2 / a) * Real.exp (a * (x - a) / 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 / a * normalCoeff) *
          Real.exp (-(x ^ 2) / 2 + a * (x - a) / 2) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [sq_nonneg (x - a)]
  have hg : IntegrableOn (fun x => (2 / a * normalCoeff) * Real.exp ((-a / 2) * x)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (show -a / 2 < 0 by linarith) a).const_mul _
  have hf : IntegrableOn (fun x => gaussianPDFReal 0 1 x * (x - a)) (Ioi a) := by
    apply Integrable.mono hg (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sub_nonneg.mpr hx.le)),
      Real.norm_of_nonneg (by positivity)]
    exact hpoint x
  calc
    _ ≤ ∫ x in Ioi a, (2 / a * normalCoeff) * Real.exp ((-a / 2) * x) :=
      setIntegral_mono_on hf hg measurableSet_Ioi fun x _ => hpoint x
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (show -a / 2 < 0 by linarith)]
      rw [show -a / 2 * a = -(a ^ 2) / 2 by ring]
      ring

private noncomputable def normalExp (t : ℝ) : ℝ := Real.exp (-(t ^ 2) / 2)

private lemma normalExp_pos (t : ℝ) : 0 < normalExp t := Real.exp_pos _

private def highCycle (n k : ℕ) (t : ℝ) : Set (Edge n → ℝ) :=
  ⋃ c : Fin k ↪ Fin n, {w | (k : ℝ) * t ≤ cycleSum w c}

private lemma measurable_highCycle (n k : ℕ) (t : ℝ) :
    MeasurableSet (highCycle n k t) :=
  MeasurableSet.iUnion fun c => measurableSet_le measurable_const (continuous_cycleSum c).measurable

private lemma probability_le_compete {n k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hln : l ≤ n) (t : ℝ) :
    probability n k ≤ (gaussian (Edge n)).real (highCycle n k t) +
      (gaussian (Edge n)).real (highCycle n l t)ᶜ := by
  apply le_trans (measureReal_mono (s₂ := highCycle n k t ∪ (highCycle n l t)ᶜ) ?_)
    (measureReal_union_le _ _)
  intro w hw
  obtain ⟨_, c, hc⟩ := hw
  by_cases hh : w ∈ highCycle n l t
  · left
    obtain ⟨d, hd⟩ := mem_iUnion.mp hh
    have hd' : (l : ℝ) * t ≤ cycleSum w d := hd
    have h := hc l hl hln d
    simp only [nsmul_eq_mul] at h
    have hk' : (0 : ℝ) ≤ k := by positivity
    have hl' : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    refine mem_iUnion.mpr ⟨c, (mul_le_mul_iff_right₀ hl').mp ?_⟩
    linarith [mul_le_mul_of_nonneg_left hd' hk']
  · exact Or.inr hh

/-- The union bound from the MathOverflow question with the Gaussian tail prefactor. -/
private lemma highCycle_fixed_bound {n k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 0 < t) :
    (gaussian (Edge n)).real (highCycle n k t) ≤
      normalCoeff * ((n : ℝ) * normalExp t) ^ k / t := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hC := normalCoeff_pos
  have hE := normalExp_pos t
  let a := Real.sqrt k
  have ha : 0 < a := Real.sqrt_pos.2 hk'
  have ha₁ : 1 ≤ a := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    simpa only [Real.sqrt_one, a] using Real.sqrt_le_sqrt this
  have ha₂ : a ^ 2 = k := Real.sq_sqrt hk'.le
  have hscale : MeasurePreserving (fun x : ℝ => a * x) normal (gaussianReal 0 k) := by
    refine ⟨by fun_prop, ?_⟩
    rw [normal, gaussianReal_map_const_mul]
    simp [ha₂]
  have htail (c : Fin k ↪ Fin n) : (gaussian (Edge n)).real
      {w | (k : ℝ) * t ≤ cycleSum w c} ≤ normalCoeff * normalExp t ^ k / t := by
    rw [show {w : Edge n → ℝ | (k : ℝ) * t ≤ cycleSum w c} =
      (fun w => cycleSum w c) ⁻¹' Ici ((k : ℝ) * t) from rfl,
      (law_cycleSum hk c).measureReal_preimage measurableSet_Ici.nullMeasurableSet,
      ← hscale.measureReal_preimage (s := Ici ((k : ℝ) * t)) measurableSet_Ici.nullMeasurableSet]
    have heq : (fun x : ℝ => a * x) ⁻¹' Ici ((k : ℝ) * t) = Ici (a * t) := by
      ext x
      change (k : ℝ) * t ≤ a * x ↔ a * t ≤ x
      rw [← ha₂, sq, mul_assoc, mul_le_mul_iff_right₀ ha]
    rw [heq]
    apply (normal_tail (mul_pos ha ht)).trans
    have he : Real.exp (-((a * t) ^ 2) / 2) = normalExp t ^ k := by
      rw [mul_pow, ha₂, normalExp, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) ht
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha₁ ht.le)
  calc
    _ ≤ ∑ c : Fin k ↪ Fin n, (gaussian (Edge n)).real
        {w | (k : ℝ) * t ≤ cycleSum w c} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin k ↪ Fin n, normalCoeff * normalExp t ^ k / t :=
      Finset.sum_le_sum fun c _ => htail c
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_pow]
      have hcard : (Fintype.card (Fin k ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ k := by
        exact_mod_cast
          (show Fintype.card (Fin k ↪ Fin n) ≤ n ^ k by
            simpa using Fintype.card_le_of_injective
              (fun c : Fin k ↪ Fin n => (c : Fin k → Fin n)) Function.Embedding.coe_injective)
      calc
        _ ≤ (n : ℝ) ^ k * (normalCoeff * normalExp t ^ k / t) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring

private lemma weight_abs_eq {n : ℕ} (w : Edge n → ℝ) {a b : Fin n} (h : a ≠ b) :
    |weight w a b| = |w (edgeOf a b h)| := by
  rw [weight_eq_sign w h]
  split_ifs <;> simp

/-- Following Kevin P. Costello’s edge-weight bound, a long cycle is controlled by
the total excess of all edge weights above a threshold. -/
private lemma highCycle_half_bound {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 2 ≤ t) :
    (gaussian (Edge (2*k))).real (highCycle (2*k) k t) ≤
      (64 * normalCoeff * Real.exp 1) * ((2*k : ℕ) : ℝ) * normalExp t / t := by
  have hC := normalCoeff_pos
  have hE := normalExp_pos t
  let n := 2*k
  let μ := gaussian (Edge n)
  let a := t - 1 / t
  let f (x : ℝ) := excess a x + excess a (-x)
  have ht₀ : 0 < t := by linarith
  have htt : 1 / t ≤ t / 2 := by
    apply (div_le_iff₀ ht₀).mpr
    nlinarith
  have ha' : t / 2 ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := by linarith
  have hf_nonneg (x : ℝ) : 0 ≤ f x := add_nonneg (excess_nonneg _ _) (excess_nonneg _ _)
  have hf_int : Integrable f normal :=
    (integrable_excess a).add ((normal_sign False).integrable_comp_of_integrable (integrable_excess a))
  have hf_int_bound :
      (∫ x, f x ∂normal) ≤ 8 * normalCoeff * Real.exp (-(a ^ 2) / 2) / a ^ 2 := by
    have hneg : (∫ x, excess a (-x) ∂normal) = ∫ x, excess a x ∂normal := by
      have hs : normal.map (fun x : ℝ => -x) = normal := by
        rw [normal, gaussianReal_map_neg, neg_zero]
      have h := integral_map (μ := normal) (φ := fun x : ℝ => -x)
        (f := excess a) (by fun_prop) (measurable_excess a).aestronglyMeasurable
      rw [hs] at h
      exact h.symm
    rw [show (∫ x, f x ∂normal) =
      (∫ x, excess a x ∂normal) + ∫ x, excess a (-x) ∂normal by
        exact integral_add (integrable_excess a)
          ((normal_sign False).integrable_comp_of_integrable (integrable_excess a)), hneg]
    calc
      _ ≤ _ + _ := add_le_add (expected_excess ha) (expected_excess ha)
      _ = _ := by ring
  let Z (w : Edge n → ℝ) := t * ∑ e, f (w e)
  have hZ : Integrable Z μ :=
    (integrable_finsetSum _ (fun e _ =>
      (measurePreserving_eval (fun _ : Edge n => normal) e).integrable_comp_of_integrable hf_int)).const_mul _
  have hcomp (w : Edge n → ℝ) (c : Fin k ↪ Fin n) :
      cycleSum w c ≤ (k : ℝ) * a + ∑ e, f (w e) := by
    let e := cycleEdge hk c
    have hterm (i : Fin k) : cycleWeights c w i ≤ a + f (w (e i)) := by
      unfold cycleWeights
      rw [weight_eq_sign w (c.injective.ne (rotate_ne hk i).symm)]
      change (if c i < c (finRotate k i) then w (e i) else -w (e i)) ≤ _
      split_ifs <;> dsimp only [f, excess] <;>
        linarith [le_max_left (w (e i) - a) 0, le_max_left (-w (e i) - a) 0,
          le_max_right (w (e i) - a) 0, le_max_right (-w (e i) - a) 0]
    calc
      _ ≤ ∑ i, (a + f (w (e i))) := Finset.sum_le_sum (fun i _ => hterm i)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← Finset.sum_map Finset.univ e (fun x => f (w x))]
        exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun i _ _ => hf_nonneg (w i))) _
  have hsubset : highCycle n k t ⊆ {w | (k : ℝ) ≤ Z w} := by
    intro w hw
    obtain ⟨c, hc⟩ := mem_iUnion.mp hw
    have hc' : (k : ℝ) * t ≤ cycleSum w c := hc
    have h := hcomp w c
    have hle : (k : ℝ) / t ≤ ∑ e, f (w e) := by
      dsimp [a] at h
      rw [mul_sub, mul_one_div] at h
      linarith
    change (k : ℝ) ≤ t * ∑ e, f (w e)
    linarith [(div_le_iff₀ ht₀).mp hle]
  have hZnonneg (w : Edge n → ℝ) : 0 ≤ Z w :=
    mul_nonneg ht₀.le (Finset.sum_nonneg fun e _ => hf_nonneg (w e))
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZnonneg) hZ (k : ℝ)
  have hcard : Fintype.card (Edge n) ≤ n * n := by
    simpa using Fintype.card_le_of_injective
      (fun e : Edge n => e.val) Subtype.val_injective
  have hInt : (∫ w, Z w ∂μ) =
      t * Fintype.card (Edge n) * ∫ x, f x ∂normal := by
    dsimp only [Z]
    rw [integral_const_mul, integral_finsetSum]
    · have he (e : Edge n) : (∫ w, f (w e) ∂μ) = ∫ x, f x ∂normal :=
        by
          have hs := measurePreserving_eval (fun _ : Edge n => normal) e
          rw [← hs.map_eq, integral_map hs.measurable.aemeasurable]
          rw [hs.map_eq]
          exact hf_int.aestronglyMeasurable
      simp [he, nsmul_eq_mul, mul_assoc]
    · exact fun e _ => (measurePreserving_eval (fun _ : Edge n => normal) e).integrable_comp_of_integrable hf_int
  have he : Real.exp (-(a ^ 2) / 2) ≤ Real.exp 1 * normalExp t := by
    rw [normalExp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [a]
    have hir : t * (1 / t) = 1 := by field_simp
    nlinarith [sq_nonneg (1 / t)]
  have hbound : (∫ x, f x ∂normal) ≤
      (32 * normalCoeff * Real.exp 1) * normalExp t / t ^ 2 := by
    refine hf_int_bound.trans ?_
    calc
      _ ≤ 8 * normalCoeff * (Real.exp 1 * normalExp t) / (t/2)^2 := by
        gcongr
      _ = _ := by ring
  have hnonneg : 0 ≤ ∫ x, f x ∂normal := integral_nonneg hf_nonneg
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply (mul_le_mul_iff_right₀ hk₀).mp
  calc
    _ ≤ (k : ℝ) * μ.real {w | (k : ℝ) ≤ Z w} :=
      mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsubset) hk₀.le
    _ ≤ ∫ w, Z w ∂μ := by simpa [mul_comm] using hmark
    _ ≤ t * ((n : ℝ) * (n : ℝ)) * ((32 * normalCoeff * Real.exp 1) * normalExp t / t ^ 2) := by
      rw [hInt]
      gcongr
      exact_mod_cast hcard
    _ = _ := by
      dsimp [n]
      push_cast
      field_simp
      ring

end GaussianBounds

section AbundantCycles

open scoped Classical ProbabilityTheory

/-- A short cycle whose weights stay within one unit of the threshold.
The total weight falls in a slab of width reciprocal to the threshold. -/
private def tightCycle (l : ℕ) (t : ℝ) : Set (Fin l → ℝ) :=
  {x | (∀ i, |x i - t| ≤ 1) ∧ (l : ℝ) * t ≤ ∑ i, x i ∧
    (∑ i, x i) ≤ (l : ℝ) * t + 1 / t}

private lemma measurable_tightCycle (l : ℕ) (t : ℝ) : MeasurableSet (tightCycle l t) := by
  unfold tightCycle
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) measurable_const))

private noncomputable def tightCoeff (l : ℕ) : ℝ :=
  normalCoeff ^ l * Real.exp (-((l : ℝ) + 2) / 2) * (1 / (2 * (l : ℝ))) ^ (l - 1)

private lemma tightCoeff_pos {l : ℕ} (hl : 0 < l) : 0 < tightCoeff l := by
  have hc := normalCoeff_pos
  unfold tightCoeff
  positivity

private lemma tightCycle_volume {j : ℕ} {t : ℝ} (ht : 2 ≤ t) :
    (1 / (2 * (j + 1 : ℝ))) ^ j / t ≤ volume.real (tightCycle (j+1) t) := by
  let l : ℝ := j+1
  let δ : ℝ := 1 / (4*l)
  let B : Set (Fin j → ℝ) := univ.pi (fun _ => Icc (t-δ) (t+δ))
  let R : Set (ℝ × (Fin j → ℝ)) :=
    {p | p.2 ∈ B ∧ l*t - (∑ i, p.2 i) ≤ p.1 ∧ p.1 ≤ l*t + 1/t - (∑ i, p.2 i)}
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hR : MeasurableSet R := by
    exact (hB.preimage measurable_snd).inter
      ((measurableSet_le (by fun_prop) measurable_fst).inter
        (measurableSet_le measurable_fst (by fun_prop)))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) 0
  have hE := volume_preserving_piFinSuccAbove (α := fun _ : Fin (j+1) => ℝ) 0
  have ht₀ : 0 < t := by linarith
  have hl : 0 < l := by dsimp [l]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδl : l * δ = 1/4 := by dsimp [δ]; field_simp
  have hBreal : volume B = ENNReal.ofReal ((2*δ)^j) := by
    simp only [B, volume_pi_pi, Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show t + δ - (t - δ) = 2*δ by ring, ENNReal.ofReal_pow (by positivity)]
  have hRvolume : ((volume : Measure ℝ).prod (volume : Measure (Fin j → ℝ))) R =
      ENNReal.ofReal (((2*δ)^j) / t) := by
    rw [Measure.prod_apply_symm hR]
    have hsec (y : Fin j → ℝ) :
        volume ((fun x : ℝ => (x,y)) ⁻¹' R) =
          B.indicator (fun _ => ENNReal.ofReal (1/t)) y := by
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        have he : (fun x : ℝ => (x,y)) ⁻¹' R =
            Icc (l*t - ∑ i, y i) (l*t + 1/t - ∑ i, y i) := by
          ext x
          simp [R, hy]
        rw [he, Real.volume_Icc]
        congr 1
        ring
      · rw [Set.indicator_of_notMem hy]
        have he : (fun x : ℝ => (x,y)) ⁻¹' R = ∅ := by
          ext x
          simp [R, hy]
        rw [he, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, hBreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsub : e ⁻¹' R ⊆ tightCycle (j+1) t := by
    intro w hw
    have hh : Fin.tail w ∈ B ∧
        l*t - (∑ i : Fin j, w i.succ) ≤ w 0 ∧
        w 0 ≤ l*t + 1/t - (∑ i : Fin j, w i.succ) := by
      simpa [e, R, MeasurableEquiv.piFinSuccAbove_apply, Fin.zero_succAbove, Fin.tail] using hw
    have hcoords (i : Fin j) : t-δ ≤ w i.succ ∧ w i.succ ≤ t+δ :=
      (Set.mem_univ_pi.mp hh.1 i)
    have hδj : (j : ℝ)*δ ≤ 1/4 := by
      have hh' : (j : ℝ) ≤ l := by dsimp [l]; linarith
      rw [← hδl]
      exact mul_le_mul_of_nonneg_right hh' hδ.le
    have hδ1 : δ ≤ 1 := by
      have hh' : (1 : ℝ) ≤ l := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hh'' := mul_le_mul_of_nonneg_right hh' hδ.le
      linarith
    have hsumBounds : (j : ℝ) * (t-δ) ≤ (∑ i : Fin j, w i.succ) ∧
        (∑ i : Fin j, w i.succ) ≤ (j : ℝ) * (t+δ) := by
      constructor
      · simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
          (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin j))) => (hcoords i).1)
      · simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] using
          (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin j))) => (hcoords i).2)
    have hrec : 1/t ≤ 1/2 := by
      apply (div_le_iff₀ ht₀).mpr
      linarith
    change (∀ i, |w i - t| ≤ 1) ∧
      (↑(j+1) : ℝ) * t ≤ ∑ i, w i ∧
      (∑ i, w i) ≤ (↑(j+1) : ℝ) * t + 1/t
    rw [Nat.cast_add, Nat.cast_one, Fin.sum_univ_succ]
    refine ⟨?_, by change l*t ≤ _; linarith [hh.2.1], by change _ ≤ l*t + _; linarith [hh.2.2]⟩
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · rw [abs_le]
      dsimp [l] at hh
      constructor <;> linarith [hh.2.1, hh.2.2, hsumBounds.1, hsumBounds.2]
    · rw [abs_le]
      constructor <;> linarith [(hcoords a).1, (hcoords a).2]
  have hM : volume (e ⁻¹' R) ≤ volume (tightCycle (j+1) t) := measure_mono hsub
  rw [hE.measure_preimage (s := R) hR.nullMeasurableSet] at hM
  change ((volume : Measure ℝ).prod (volume : Measure (Fin j → ℝ))) R ≤ _ at hM
  rw [hRvolume] at hM
  have hfin : volume (tightCycle (j+1) t) ≠ ∞ := by
    refine measure_ne_top_of_subset (s := univ.pi (fun _ => Icc (t-1) (t+1))) ?_ ?_
    swap
    · rw [volume_pi_pi]
      simp only [Real.volume_Icc, Finset.prod_const]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    · intro w hw
      apply mem_univ_pi.mpr
      intro i
      have hi := abs_le.mp (hw.1 i)
      exact ⟨by linarith, by linarith⟩
  have h := ENNReal.toReal_mono hfin hM
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  have hδeq : 2*δ = 1 / (2*l) := by
    dsimp [δ]
    field_simp
    norm_num
  simpa only [measureReal_def, hδeq, l] using h

private lemma tightCycle_probability {l : ℕ} (hl : 0 < l) {t : ℝ} (ht : 2 ≤ t) :
    tightCoeff l * normalExp t ^ l / t ≤ (gaussian (Fin l)).real (tightCycle l t) := by
  have hC := normalCoeff_pos
  have hN := normalExp_pos t
  have ht₀ : 0 < t := by linarith
  let D := normalCoeff ^ l * Real.exp (-((l : ℝ) + 2) / 2) * normalExp t ^ l
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hp (w : Fin l → ℝ) (hw : w ∈ tightCycle l t) : D ≤ density w := by
    rw [density_radial, Fintype.card_fin]
    unfold D
    rw [mul_assoc, normalExp, ← Real.exp_nat_mul, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsum : ∑ i, w i ≤ (l : ℝ) * t + 1/t := hw.2.2
    have hsq : ∑ i, (w i - t)^2 ≤ l := by
      have hones : (∑ _ : Fin l, (1 : ℝ)) = l := by simp
      rw [← hones]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |w i - t| ≤ 1 := hw.1 i
      nlinarith [sq_abs (w i - t), abs_nonneg (w i - t)]
    have he : energy w =
        (∑ i, (w i - t)^2) + 2*t*(∑ i, w i) - (l : ℝ)*t^2 := by
      simp only [energy, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      have hsumc : (∑ _ : Fin l, t^2) = (l : ℝ) * t^2 := by simp [nsmul_eq_mul]
      rw [← hsumc, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*t by positivity)
    have hi : 2*t*(1/t) = 2 := by field_simp
    rw [mul_add, hi] at hmul
    rw [he]
    linarith
  have hvol : (1 / (2 * (l : ℝ))) ^ (l-1) / t ≤ volume.real (tightCycle l t) := by
    obtain ⟨j, rfl⟩ : ∃ j, l = j+1 := ⟨l-1, by omega⟩
    simpa using (tightCycle_volume (j := j) ht)
  have hb : Bornology.IsBounded (tightCycle l t) := by
    apply Metric.isBounded_closedBall (x := (fun _ : Fin l => t)) (r := 1) |>.subset
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => by simpa [Real.norm_eq_abs] using hx.1 i
  rw [gaussian_real_integral (measurable_tightCycle _ _)]
  calc
    _ = D * ((1 / (2 * (l : ℝ))) ^ (l-1) / t) := by unfold D tightCoeff; ring
    _ ≤ D * volume.real (tightCycle l t) := mul_le_mul_of_nonneg_left hvol hD
    _ = ∫ _ in tightCycle l t, D := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (hs := hb.measure_lt_top.ne))
      density_integrable.restrict (measurable_tightCycle _ _) hp

private def blockCycle {n l b : ℕ} (h : l*b ≤ n) (x : Fin l → Fin b) : Fin l ↪ Fin n where
  toFun i := canonical h (finProdFinEquiv (i, x i))
  inj' _i _j hij :=
    congrArg Prod.fst (finProdFinEquiv.injective ((canonical h).injective hij))

private lemma block_vertex_eq {n l b : ℕ} (h : l*b ≤ n) (x y : Fin l → Fin b) (i j : Fin l) :
    blockCycle h x i = blockCycle h y j ↔ i = j ∧ x i = y j := by
  change canonical h (finProdFinEquiv (i, x i)) = canonical h (finProdFinEquiv (j, y j)) ↔ _
  rw [(canonical h).injective.eq_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

private lemma block_edge_eq {n l b : ℕ} (h : l*b ≤ n) (hl : 3 ≤ l)
    (x y : Fin l → Fin b) (i j : Fin l) :
    cycleEdge hl (blockCycle h x) i = cycleEdge hl (blockCycle h y) j ↔
      i = j ∧ x i = y i ∧ x (finRotate l i) = y (finRotate l i) := by
  change edgeOf _ _ ((blockCycle h x).injective.ne (rotate_ne hl i).symm) =
    edgeOf _ _ ((blockCycle h y).injective.ne (rotate_ne hl j).symm) ↔ _
  simp only [edgeOf_eq_iff, block_vertex_eq]
  constructor
  · rintro (⟨⟨hij, hxy⟩, _, hxy'⟩ | ⟨⟨hij, _⟩, hji, _⟩)
    · subst j
      exact ⟨rfl, hxy, hxy'⟩
    · exact (rotate_rotate_ne hl j (hij ▸ hji)).elim
  · rintro ⟨rfl, hv, hw⟩
    exact Or.inl ⟨⟨rfl, hv⟩, rfl, hw⟩

private def edgeSet {n l : ℕ} (hl : 3 ≤ l) (c : Fin l ↪ Fin n) : Finset (Edge n) :=
  Finset.univ.map (cycleEdge hl c)

private lemma card_edgeSet {n l : ℕ} (hl : 3 ≤ l) (c : Fin l ↪ Fin n) :
    (edgeSet hl c).card = l := by simp [edgeSet]

private lemma measure_tight_cycle {n l : ℕ} (hl : 3 ≤ l) (t : ℝ) (c : Fin l ↪ Fin n) :
    (gaussian (Edge n)).real (cycleWeights c ⁻¹' tightCycle l t) =
       (gaussian (Fin l)).real (tightCycle l t) :=
  (law_cycleWeights hl c).measureReal_preimage (measurable_tightCycle l t).nullMeasurableSet

private lemma tight_cycle_disjoint {n l : ℕ} (hl : 3 ≤ l) (t : ℝ) (c d : Fin l ↪ Fin n)
    (hcd : Disjoint (edgeSet hl c) (edgeSet hl d)) :
    (gaussian (Edge n)).real ((cycleWeights c ⁻¹' tightCycle l t) ∩
      (cycleWeights d ⁻¹' tightCycle l t)) =
      ((gaussian (Fin l)).real (tightCycle l t)) ^ 2 := by
  let e : Fin l ⊕ Fin l ↪ Edge n :=
    ⟨Sum.elim (cycleEdge hl c) (cycleEdge hl d), by
      intro a b hab
      cases a with
      | inl i =>
        cases b with
        | inl j => exact congrArg Sum.inl ((cycleEdge hl c).injective hab)
        | inr j =>
          change cycleEdge hl c i = cycleEdge hl d j at hab
          exact (Finset.disjoint_left.mp hcd (Finset.mem_map_of_mem _ (Finset.mem_univ i))
            (hab ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j))).elim
      | inr i =>
        cases b with
        | inl j =>
          change cycleEdge hl d i = cycleEdge hl c j at hab
          exact (Finset.disjoint_left.mp hcd (Finset.mem_map_of_mem _ (Finset.mem_univ j))
            (hab.symm ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i))).elim
        | inr j => exact congrArg Sum.inr ((cycleEdge hl d).injective hab)⟩
  let sign : Fin l ⊕ Fin l → Prop :=
    Sum.elim (fun i => c i < c (finRotate l i)) (fun i => d i < d (finRotate l i))
  have hs : MeasurePreserving (fun w => (cycleWeights c w, cycleWeights d w))
      (gaussian (Edge n)) ((gaussian (Fin l)).prod (gaussian (Fin l))) := by
    convert (measurePreserving_sumPiEquivProdPi (fun _ : Fin l ⊕ Fin l => normal)).comp
      (signed_coords e sign) using 1
    funext w
    apply Prod.ext <;> funext i
    · have hproj (f : Fin l ⊕ Fin l → ℝ) :
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) f).1 i = f (Sum.inl i) := rfl
      simp only [Function.comp_apply, hproj, cycleWeights]
      rw [weight_eq_sign w (c.injective.ne (rotate_ne hl i).symm)]
      by_cases hi : c i < c (finRotate l i)
      · rw [if_pos hi, if_pos (show sign (Sum.inl i) from hi)]
        rfl
      · rw [if_neg hi, if_neg (show ¬sign (Sum.inl i) from hi)]
        rfl
    · have hproj (f : Fin l ⊕ Fin l → ℝ) :
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)) f).2 i = f (Sum.inr i) := rfl
      simp only [Function.comp_apply, hproj, cycleWeights]
      rw [weight_eq_sign w (d.injective.ne (rotate_ne hl i).symm)]
      by_cases hi : d i < d (finRotate l i)
      · rw [if_pos hi, if_pos (show sign (Sum.inr i) from hi)]
        rfl
      · rw [if_neg hi, if_neg (show ¬sign (Sum.inr i) from hi)]
        rfl
  rw [show (cycleWeights c ⁻¹' tightCycle l t ∩ cycleWeights d ⁻¹' tightCycle l t) =
      (fun w => (cycleWeights c w, cycleWeights d w)) ⁻¹'
        (tightCycle l t ×ˢ tightCycle l t) from rfl,
      hs.measureReal_preimage (((measurable_tightCycle l t).prod
        (measurable_tightCycle l t)).nullMeasurableSet)]
  simp [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, sq]

private lemma gaussian_box_finset {ι : Type*} [Fintype ι] (s : Finset ι) (V : Set ℝ) :
    (gaussian ι).real {w : ι → ℝ | ∀ e ∈ s, w e ∈ V} = (normal.real V) ^ s.card := by
  let S (i : ι) := if i ∈ s then V else univ
  have hset : {w : ι → ℝ | ∀ e ∈ s, w e ∈ V} = univ.pi S := by
    ext w
    simp only [mem_ofPred_eq, mem_univ_pi, S]
    exact ⟨fun h i => by split_ifs with hi; exacts [h i hi, mem_univ _],
      fun h i hi => by simpa only [hi, if_pos] using h i⟩
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp [S, apply_ite, measureReal_def]

private lemma joint_tight_bound {n l : ℕ} (hl : 3 ≤ l) {t : ℝ}
    (c d : Fin l ↪ Fin n) :
    (gaussian (Edge n)).real ((cycleWeights c ⁻¹' tightCycle l t) ∩
      (cycleWeights d ⁻¹' tightCycle l t)) ≤
      (normal.real {x : ℝ | t-1 ≤ |x|}) ^ (edgeSet hl c ∪ edgeSet hl d).card := by
  rw [← gaussian_box_finset]
  refine measureReal_mono (μ := gaussian (Edge n)) ?_ (measure_ne_top _ _)
  intro w hw e he
  have H (a : Fin l ↪ Fin n) (ha : cycleWeights a w ∈ tightCycle l t)
      (he : e ∈ edgeSet hl a) : t-1 ≤ |w e| := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    have h := (abs_le.mp (ha.1 i)).1
    have heq : |cycleWeights a w i| = |w (cycleEdge hl a i)| :=
      weight_abs_eq w (a.injective.ne (rotate_ne hl i).symm)
    rw [← heq]
    linarith [le_abs_self (cycleWeights a w i)]
  rcases Finset.mem_union.mp he with he | he
  · exact H c hw.1 he
  · exact H d hw.2 he

private lemma second_moment_bound {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : I → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (p : ℝ) (hp : ∀ i, μ.real (A i) = p)
    (err : I → I → ℝ) (herr : ∀ i j, 0 ≤ err i j)
    (hjoint : ∀ i j, i ≠ j → μ.real (A i ∩ A j) ≤ p^2 + err i j)
    (hv : 0 < (Fintype.card I : ℝ) * p) :
    μ.real (⋃ i, A i)ᶜ ≤ 1 / ((Fintype.card I : ℝ) * p) +
      (∑ i, ∑ j, err i j) / ((Fintype.card I : ℝ) * p)^2 := by
  let X (i : I) := (A i).indicator (1 : Ω → ℝ)
  let Z (w : Ω) : ℝ := ∑ i, X i w
  have hX (i : I) : MemLp (X i) 2 μ := (memLp_const (1 : ℝ)).indicator (hA i)
  have hZ : MemLp Z 2 μ := memLp_finsetSum Finset.univ fun i _ => hX i
  let m := (Fintype.card I : ℝ) * p
  have hm : ∫ w, Z w ∂μ = m := by
    rw [show (∫ w, Z w ∂μ) = ∑ i, ∫ w, X i w ∂μ from
      integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp [X, m, integral_indicator_one, hA, hp, nsmul_eq_mul]
  have hprod (i j : I) : (fun w => X i w * X j w) = (A i ∩ A j).indicator (1 : Ω → ℝ) := by
    funext w
    by_cases hi : w ∈ A i <;> by_cases hj : w ∈ A j <;> simp [X, Set.indicator, hi, hj]
  have hint (i j : I) : Integrable (fun w => X i w * X j w) μ := by
    rw [hprod]
    exact (integrable_const (1 : ℝ)).indicator ((hA i).inter (hA j))
  have hZ2 : (∫ w, Z w ^ 2 ∂μ) = ∑ i, ∑ j, μ.real (A i ∩ A j) := by
    simp only [Z, sq, Finset.sum_mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hint i j)]
      simp_rw [hprod, integral_indicator_one ((hA _).inter (hA _))]
    · exact fun i _ => integrable_finsetSum _ fun j _ => hint i j
  have hpair (i j : I) : μ.real (A i ∩ A j) ≤ p^2 + (if i = j then p else 0) + err i j := by
    by_cases hij : i = j
    · subst j
      simp only [inter_self, hp, if_true]
      linarith [sq_nonneg p, herr i i]
    · simp only [if_neg hij, add_zero]
      exact hjoint i j hij
  have hvar : variance Z μ ≤ m + ∑ i, ∑ j, err i j := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpair i j)
    rw [variance_eq_sub hZ, hm]
    change (∫ w, Z w ^ 2 ∂μ) - m ^ 2 ≤ _
    rw [hZ2]
    simp [Finset.sum_add_distrib, nsmul_eq_mul] at hh
    dsimp [m]
    linarith
  have hsub : (⋃ i, A i)ᶜ ⊆ {w | m ≤ |Z w - m|} := by
    intro w hw
    have hw' (i : I) : w ∉ A i := fun hi => hw (mem_iUnion.mpr ⟨i, hi⟩)
    have hz : Z w = 0 := Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hw' i) _
    change m ≤ |Z w - m|
    simp [hz, abs_of_pos hv, m]
  have hcheb := meas_ge_le_variance_div_sq hZ (show 0 < m from hv)
  rw [hm] at hcheb
  refine (measureReal_mono hsub).trans ?_
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg Z μ) (sq_nonneg m))] at hh
  refine hh.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg m)).trans_eq ?_)
  rw [add_div]
  congr 1
  change m / m^2 = 1/m
  field_simp

end AbundantCycles

section Overlaps

open scoped Classical

private def sameVertices {l b : ℕ} (x y : Fin l → Fin b) : Finset (Fin l) :=
  Finset.univ.filter (fun i => x i = y i)

private lemma mem_sameVertices {l b : ℕ} (x y : Fin l → Fin b) (i : Fin l) :
    i ∈ sameVertices x y ↔ x i = y i := by simp [sameVertices]

private lemma card_matching {l b : ℕ} (x : Fin l → Fin b) (S : Finset (Fin l)) :
    (Finset.univ.filter (fun y : Fin l → Fin b => sameVertices x y = S)).card ≤
      b^(l-S.card) := by
  let T := Finset.univ.filter (fun y : Fin l → Fin b => sameVertices x y = S)
  let f (y : T) (i : (Sᶜ : Finset (Fin l))) := y.val i.val
  have hf : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · have hY := (Finset.mem_filter.mp y.property).2
      have hZ := (Finset.mem_filter.mp z.property).2
      exact ((mem_sameVertices x y.val i).mp (hY.symm ▸ hi)).symm.trans
        ((mem_sameVertices x z.val i).mp (hZ.symm ▸ hi))
    · exact congrFun h ⟨i, Finset.mem_compl.mpr hi⟩
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Finset.card_compl] using h

private def adjacentMatches {l : ℕ} (S : Finset (Fin l)) : Finset (Fin l) :=
  S.filter (fun i => finRotate l i ∈ S)

/-- Every nonempty proper subset of a cycle has a vertex whose successor is outside it. -/
private lemma card_adjacentMatches_lt {l : ℕ} (hl : 3 ≤ l) (S : Finset (Fin l))
    (hS : S.Nonempty) (hproper : S ≠ Finset.univ) :
    (adjacentMatches S).card < S.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hstep (i : Fin l) (hi : i ∈ S) : finRotate l i ∈ S :=
    (Finset.mem_filter.mp (heq.symm ▸ hi : i ∈ adjacentMatches S)).2
  obtain ⟨i, hi⟩ := hS
  have hall (j : Fin l) : j ∈ S := by
    obtain ⟨r, hr⟩ := rotate_iterate_transitive hl i j
    rw [← hr]
    generalize r.val = m
    induction m with
    | zero => exact hi
    | succ m ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  exact hproper (Finset.eq_univ_of_forall hall)

private lemma edgeSet_inter_blocks {n l b : ℕ} (h : l*b ≤ n) (hl : 3 ≤ l)
    (x y : Fin l → Fin b) :
    edgeSet hl (blockCycle h x) ∩ edgeSet hl (blockCycle h y) =
      (adjacentMatches (sameVertices x y)).map (cycleEdge hl (blockCycle h x)) := by
  ext e
  constructor
  · intro he
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h₂
    obtain ⟨_, hx, hy⟩ := (block_edge_eq h hl x y i j).mp hj.symm
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr
      ⟨(mem_sameVertices x y i).mpr hx, (mem_sameVertices x y _).mpr hy⟩)
  · intro he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    have hh := Finset.mem_filter.mp hi
    have heq := (block_edge_eq h hl x y i i).mpr
      ⟨rfl, (mem_sameVertices x y i).mp hh.1, (mem_sameVertices x y _).mp hh.2⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _),
      Finset.mem_map.mpr ⟨i, Finset.mem_univ _, heq.symm⟩⟩

private noncomputable def overlapError {n l b : ℕ} (h : l*b ≤ n) (hl : 3 ≤ l)
    (q : ℝ) (x y : Fin l → Fin b) : ℝ :=
  if x = y ∨ Disjoint (edgeSet hl (blockCycle h x)) (edgeSet hl (blockCycle h y)) then 0
  else q ^ (edgeSet hl (blockCycle h x) ∪ edgeSet hl (blockCycle h y)).card

private lemma overlapError_nonneg {n l b : ℕ} (h : l*b ≤ n) (hl : 3 ≤ l)
    {q : ℝ} (hq : 0 ≤ q) (x y : Fin l → Fin b) : 0 ≤ overlapError h hl q x y := by
  unfold overlapError
  split_ifs <;> positivity

private lemma overlapError_le_pow {n l b : ℕ} (h : l*b ≤ n) (hl : 3 ≤ l)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x y : Fin l → Fin b) :
    overlapError h hl q x y ≤ q ^ (2*l - (sameVertices x y).card + 1) := by
  unfold overlapError
  split_ifs with hxy
  · positivity
  push Not at hxy
  have hnonempty : (sameVertices x y).Nonempty := by
    obtain ⟨e, he₁, he₂⟩ := Finset.not_disjoint_iff.mp hxy.2
    have he := Finset.mem_inter.mpr ⟨he₁, he₂⟩
    rw [edgeSet_inter_blocks h hl x y] at he
    obtain ⟨i, hi, _⟩ := Finset.mem_map.mp he
    exact ⟨i, (Finset.mem_filter.mp hi).1⟩
  have hproper : sameVertices x y ≠ Finset.univ := by
    intro heq
    apply hxy.1
    funext i
    exact (mem_sameVertices x y i).mp (heq.symm ▸ Finset.mem_univ i)
  apply pow_le_pow_of_le_one hq₀ hq₁
  have hcard := card_adjacentMatches_lt hl _ hnonempty hproper
  have hsum := Finset.card_union_add_card_inter
    (edgeSet hl (blockCycle h x)) (edgeSet hl (blockCycle h y))
  rw [edgeSet_inter_blocks h hl x y, Finset.card_map, card_edgeSet, card_edgeSet] at hsum
  have hS : (sameVertices x y).card ≤ l := by simpa using Finset.card_le_univ (sameVertices x y)
  omega

private lemma sum_overlapError {n l b : ℕ} (h : l*b ≤ n) (hl : 3 ≤ l)
    (hb : b ≤ n) (hn : 0 < n) {q Q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hQ : 1 ≤ Q) (hQ' : (n : ℝ)*q ≤ Q) :
    (∑ x : Fin l → Fin b, ∑ y : Fin l → Fin b, overlapError h hl q x y) ≤
      (2 : ℝ)^l * Q^(2*l+1) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let F (x y : Fin l → Fin b) := overlapError h hl q x y
  have hinner (x : Fin l → Fin b) : (∑ y, F x y) ≤
      ∑ S : Finset (Fin l), (n : ℝ)^(l - S.card) * q^(2*l-S.card+1) := by
    rw [← Finset.sum_fiberwise Finset.univ (sameVertices x) (F x)]
    refine Finset.sum_le_sum fun S _ => ?_
    calc
        _ ≤ ∑ y ∈ Finset.univ.filter (fun y => sameVertices x y = S),
            q ^ (2*l - S.card + 1) := by
          refine Finset.sum_le_sum fun y hy => ?_
          simpa only [(Finset.mem_filter.mp hy).2, F] using overlapError_le_pow h hl hq₀ hq₁ x y
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq₀ _)
          have hc := (card_matching x S).trans (Nat.pow_le_pow_left hb _)
          exact_mod_cast hc
  calc
    _ ≤ ∑ _x : Fin l → Fin b, ∑ S : Finset (Fin l),
        (n : ℝ)^(l - S.card) * q^(2*l-S.card+1) :=
      Finset.sum_le_sum fun x _ => hinner x
    _ ≤ (n : ℝ)^l * (∑ S : Finset (Fin l),
        (n : ℝ)^(l - S.card) * q^(2*l-S.card+1)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _)
        (Finset.sum_nonneg fun S _ => mul_nonneg (by positivity) (pow_nonneg hq₀ _))
    _ ≤ ∑ _S : Finset (Fin l), Q^(2*l+1)/n := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S _
      have hS : S.card ≤ l := by simpa using Finset.card_le_univ S
      have hpow : 2*l-S.card+1 = l + (l-S.card) + 1 := by omega
      calc
        _ = ((n : ℝ) * q) ^ (2*l-S.card+1) / n := by
          rw [hpow, mul_pow, pow_succ (n : ℝ), pow_add, ← mul_assoc]
          field_simp
          rw [pow_add (n : ℝ) l (l-S.card)]
          ring
        _ ≤ Q^(2*l+1) / n := by
          apply div_le_div_of_nonneg_right _ hnR.le
          exact (pow_le_pow_left₀ (by positivity) hQ' _).trans
            (pow_le_pow_right₀ hQ (by omega))
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      ring

private lemma lower_cycle_failure {n l : ℕ} (hl : 3 ≤ l) (hn : 2*l ≤ n)
    {t Q : ℝ} (ht : 2 ≤ t) (hQ : 1 ≤ Q)
    (hQ' : (n : ℝ)*normal.real {x : ℝ | t-1 ≤ |x|} ≤ Q)
    (hmean : 1 ≤ ((n/l : ℕ) : ℝ)^l * (tightCoeff l * normalExp t ^ l / t)) :
    (gaussian (Edge n)).real (highCycle n l t)ᶜ ≤
      1 / (((n/l : ℕ) : ℝ)^l * (tightCoeff l * normalExp t ^ l / t)) +
        (2 : ℝ)^l * Q^(2*l+1)/n := by
  let b := n/l
  have hb : l*b ≤ n := by simpa [b, mul_comm] using Nat.div_mul_le_self n l
  let q := normal.real {x : ℝ | t-1 ≤ |x|}
  let p := (gaussian (Fin l)).real (tightCycle l t)
  let A (x : Fin l → Fin b) := cycleWeights (blockCycle hb x) ⁻¹' tightCycle l t
  let m := (b : ℝ)^l * p
  let m₀ := (b : ℝ)^l * (tightCoeff l * normalExp t ^ l / t)
  have hsub : (⋃ x, A x) ⊆ highCycle n l t := by
    intro w hw
    obtain ⟨x, hx⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨blockCycle hb x, hx.2.1⟩
  have hA (x : Fin l → Fin b) : MeasurableSet (A x) :=
    (measurable_tightCycle l t).preimage (law_cycleWeights hl _).measurable
  have hprob (x : Fin l → Fin b) : (gaussian (Edge n)).real (A x) = p :=
    measure_tight_cycle hl t _
  have hm : m₀ ≤ m := mul_le_mul_of_nonneg_left
    (tightCycle_probability (by omega) ht) (by positivity)
  have hm' : 1 ≤ m := hmean.trans hm
  let err := overlapError hb hl q
  have hjoint (x y : Fin l → Fin b) (hxy : x ≠ y) :
      (gaussian (Edge n)).real (A x ∩ A y) ≤ p^2 + err x y := by
    by_cases hd : Disjoint (edgeSet hl (blockCycle hb x)) (edgeSet hl (blockCycle hb y))
    · simpa [err, overlapError, hd, A, p] using (tight_cycle_disjoint hl t _ _ hd).le
    · have hh := joint_tight_bound hl (t := t) (blockCycle hb x) (blockCycle hb y)
      have := sq_nonneg p
      simp only [err, overlapError, hxy, hd, false_or, if_false]
      linarith only [hh, this]
  have hM : (Fintype.card (Fin l → Fin b) : ℝ) * p = m := by
    simp [m]
  have hf := second_moment_bound (gaussian (Edge n)) A hA p hprob err
    (overlapError_nonneg hb hl measureReal_nonneg) hjoint (by rw [hM]; linarith)
  rw [hM] at hf
  have herr := sum_overlapError hb hl (Nat.div_le_self n l) (by omega)
    (q := q) measureReal_nonneg measureReal_le_one hQ hQ'
  have herr₀ : 0 ≤ (∑ x, ∑ y, err x y) := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => overlapError_nonneg hb hl measureReal_nonneg x y
  calc
    _ ≤ (gaussian (Edge n)).real (⋃ x, A x)ᶜ :=
      measureReal_mono (compl_subset_compl.mpr hsub) (measure_ne_top _ _)
    _ ≤ _ := hf
    _ ≤ _ := add_le_add (one_div_le_one_div_of_le (by linarith) hm)
      ((div_le_self herr₀ (one_le_pow₀ hm')).trans herr)

end Overlaps

section Limits

open scoped Classical

/-- With threshold \(t=u^d\), the vertex count is \(u\exp(t^2/2)\).
The first-moment scale for length \(l\) is then \(u^{l-d}\). -/
private noncomputable def scaleCount (d : ℕ) (u : ℝ) : ℝ :=
  u * Real.exp ((u^d)^2 / 2)

private lemma scaleCount_mono (d : ℕ) : MonotoneOn (scaleCount d) (Ici 1) := by
  intro u hu v hv huv
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hv₀ : 0 ≤ v := zero_le_one.trans hv
  unfold scaleCount
  gcongr

private noncomputable def scale (d n : ℕ) : ℝ :=
  if h : ∃ u : ℝ, 1 ≤ u ∧ scaleCount d u = n then h.choose else 1

private noncomputable def threshold (d n : ℕ) : ℝ := scale d n ^ d

private lemma eventually_scale (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ scale d n ∧ scaleCount d (scale d n) = n := by
  have hN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max 1 (scaleCount d 1))
  filter_upwards [hN] with n hn
  have h₁ : (1 : ℝ) ≤ n := (le_max_left _ _).trans hn
  have h₂ : scaleCount d 1 ≤ n := (le_max_right _ _).trans hn
  have h₃ : (n : ℝ) ≤ scaleCount d n := by
    unfold scaleCount
    have hexp : 1 ≤ Real.exp ((((n : ℝ)^d)^2) / 2) := Real.one_le_exp (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg n)
  have hc : Continuous (scaleCount d) := by unfold scaleCount; fun_prop
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc h₁ hc.continuousOn ⟨h₂, h₃⟩
  have hx : ∃ u : ℝ, 1 ≤ u ∧ scaleCount d u = n := ⟨u, hu.1, he⟩
  simpa only [scale, dif_pos hx] using hx.choose_spec

private lemma scale_atTop (d : ℕ) : Tendsto (scale d) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  let b := max 1 a
  filter_upwards [eventually_scale d,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (scaleCount d b)] with n hn hlarge
  refine (le_max_right (1 : ℝ) a).trans ?_
  change b ≤ scale d n
  by_contra! h
  have hle := scaleCount_mono d hn.1 (le_max_left (1 : ℝ) a) h.le
  rw [hn.2] at hle
  exact hlarge.not_ge hle

private lemma threshold_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (threshold d) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (scale_atTop d)
  filter_upwards [eventually_scale d] with n hn
  exact le_self_pow₀ hn.1 (by omega)

private lemma scale_exp_identity {d n : ℕ} (h : scaleCount d (scale d n) = n) :
    (n : ℝ) * normalExp (threshold d n) = scale d n := by
  rw [← h]
  change scale d n * Real.exp (threshold d n ^ 2 / 2) *
    Real.exp (-(threshold d n ^ 2) / 2) = scale d n
  rw [mul_assoc, ← Real.exp_add, show threshold d n ^ 2 / 2 +
    -(threshold d n ^ 2) / 2 = 0 by ring, Real.exp_zero, mul_one]

private lemma tail_coarse {t : ℝ} (ht : 2 ≤ t) :
    normal.real {x : ℝ | t-1 ≤ |x|} ≤
      2 * normalCoeff * normalExp t * Real.exp t := by
  have hC := normalCoeff_pos
  have ha : 1 ≤ t-1 := by linarith
  calc
    _ ≤ 2 * normalCoeff * Real.exp (-((t-1)^2) / 2) / (t-1) :=
      abs_normal_tail (by linarith)
    _ ≤ 2 * normalCoeff * Real.exp (-((t-1)^2) / 2) := div_le_self (by positivity) ha
    _ ≤ _ := by
      rw [normalExp, mul_assoc (2 * normalCoeff), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by ring_nf; linarith)) (by positivity)

private lemma threshold_lower (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun n => (gaussian (Edge n)).real (highCycle n (d+1) (threshold d n))ᶜ)
      atTop (𝓝 0) := by
  let l := d+1
  let C := tightCoeff l / (2*(l : ℝ))^l
  have hl : 3 ≤ l := by dsimp [l]; omega
  have hC : 0 < C := div_pos (tightCoeff_pos (by omega)) (by positivity)
  have hU := scale_atTop d
  have hT := threshold_atTop (d := d) (by omega)
  have hM : Tendsto (fun n => C * scale d n) atTop atTop := hU.const_mul_atTop hC
  have hInv : Tendsto (fun n => 1 / (C * scale d n)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hM
  have hExp : Tendsto (fun n => (2 : ℝ)^l * Real.exp (-threshold d n)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hT)).const_mul ((2 : ℝ)^l))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hInv.add hExp)
  filter_upwards [eventually_scale d, eventually_ge_atTop (2*l),
    hT.eventually_ge_atTop (max (2 * normalCoeff) (max 2 (6*((2*l+1 : ℕ) : ℝ)+2))),
    hM.eventually_ge_atTop 1] with n hu hn ht hm
  let u := scale d n
  let t := threshold d n
  let b := n/l
  let E := normalExp t
  let Q := Real.exp (3*t)
  have hC₀ := normalCoeff_pos
  have hE := normalExp_pos t
  have ht₂ : 2 ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht₀ : 0 < t := by linarith
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hNu : (n : ℝ) * E = u := scale_exp_identity hu.2
  have hb : (n : ℝ)/(2*(l : ℝ)) ≤ b := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(l : ℝ))).mpr
    have hmod := Nat.mod_add_div n l
    have hmodlt := Nat.mod_lt n (show 0 < l by omega)
    exact_mod_cast (show n ≤ (n/l) * (2*l) by
      rw [Nat.mul_comm (n/l), Nat.mul_assoc]
      omega)
  let m₀ := (b : ℝ)^l * (tightCoeff l * E^l / t)
  have hm₀ : C*u ≤ m₀ := by
    calc
      _ = C * (u^l / t) := by
        change C * u = C * (u^(d+1) / u^d)
        rw [pow_succ, mul_comm (u^d), mul_div_cancel_right₀ _ (pow_ne_zero _ (by linarith [hu.1] : u ≠ 0))]
      _ = ((n : ℝ)/(2*(l : ℝ)))^l * (tightCoeff l * E^l / t) := by
        rw [← hNu, mul_pow, div_pow]
        unfold C
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by
          have := tightCoeff_pos (show 0 < l by omega)
          positivity)
  have hQ : 1 ≤ Q := Real.one_le_exp (by positivity)
  have hQ' : (n : ℝ) * normal.real {x : ℝ | t-1 ≤ |x|} ≤ Q := by
    have hu' : u ≤ t := le_self_pow₀ hu.1 (by omega)
    have hA : 2 * normalCoeff ≤ Real.exp t :=
      (le_max_left _ _).trans (ht.trans (by linarith [Real.add_one_le_exp t]))
    calc
      _ ≤ (n : ℝ) * (2 * normalCoeff * E * Real.exp t) :=
        mul_le_mul_of_nonneg_left (tail_coarse ht₂) hn₀.le
      _ = 2 * normalCoeff * u * Real.exp t := by
        rw [← hNu]
        ring
      _ ≤ Real.exp t * Real.exp t * Real.exp t := by
        have h_u : u ≤ Real.exp t := hu'.trans (by linarith [Real.add_one_le_exp t])
        gcongr
        exact zero_le_one.trans hu.1
      _ = Q := by rw [← Real.exp_add, ← Real.exp_add]; unfold Q; congr 1; ring
  have hden : Real.exp (t^2/2) ≤ (n : ℝ) := by
    have h := hu.2
    change u * Real.exp (t^2/2) = n at h
    rw [← h]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.1 (Real.exp_pos _).le
  have hsmall : Q^(2*l+1) / n ≤ Real.exp (-t) := by
    calc
      _ ≤ Q^(2*l+1) / Real.exp (t^2/2) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hden
      _ ≤ _ := by
        unfold Q
        rw [← Real.exp_nat_mul, ← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        have ht' : 6*((2*l+1 : ℕ) : ℝ)+2 ≤ t :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ht)
        nlinarith [mul_le_mul_of_nonneg_right ht' ht₀.le]
  have hOne : 1 ≤ m₀ := hm.trans hm₀
  calc
    _ ≤ 1/m₀ + (2 : ℝ)^l * Q^(2*l+1) / n := lower_cycle_failure hl hn ht₂ hQ hQ' hOne
    _ ≤ 1/(C*u) + (2 : ℝ)^l * Real.exp (-t) := by
      rw [mul_div_assoc]
      exact add_le_add (one_div_le_one_div_of_le (mul_pos hC (by linarith [hu.1])) hm₀)
        (mul_le_mul_of_nonneg_left hsmall (by positivity))

private lemma threshold_fixed_upper (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun n => (gaussian (Edge n)).real (highCycle n k (threshold (k+1) n)))
      atTop (𝓝 0) := by
  let d := k+1
  have h := ((tendsto_inv_atTop_zero.comp (scale_atTop d)).const_mul normalCoeff)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [mul_zero] using h)
  filter_upwards [eventually_scale d, (threshold_atTop (d := d) (by omega)).eventually_gt_atTop 0]
    with n hn ht
  have hu : 0 < scale d n := by linarith [hn.1]
  refine (highCycle_fixed_bound hk ht).trans_eq ?_
  rw [scale_exp_identity hn.2, threshold]
  change normalCoeff * scale d n ^ k / scale d n ^ (k+1) = normalCoeff * (scale d n)⁻¹
  rw [pow_succ]
  field_simp

private lemma threshold_half_upper :
    Tendsto (fun k : ℕ => (gaussian (Edge (2*k))).real (highCycle (2*k) k (threshold 2 (2*k))))
      atTop (𝓝 0) := by
  let C := 64 * normalCoeff * Real.exp 1
  have hn : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2*k; omega) tendsto_id
  have hu := (scale_atTop 2).comp hn
  have hlim := (tendsto_inv_atTop_zero.comp hu).const_mul C
  have ht := ((threshold_atTop (d := 2) (by omega)).comp hn).eventually_ge_atTop 2
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [mul_zero] using hlim)
  filter_upwards [hn.eventually (eventually_scale 2), ht, eventually_ge_atTop (3 : ℕ)]
    with k hkS hkT hk
  have hu₀ : 0 < scale 2 (2*k) := by linarith [hkS.1]
  refine (highCycle_half_bound hk hkT).trans_eq ?_
  change C * ((2*k : ℕ) : ℝ) * normalExp (threshold 2 (2*k)) / threshold 2 (2*k) =
    C * (scale 2 (2*k))⁻¹
  rw [mul_assoc, scale_exp_identity hkS.2, threshold]
  field_simp

private lemma fixed_tendsto (k : ℕ) (hk : 3 ≤ k) :
    Tendsto (fun n => probability n k) atTop (𝓝 0) := by
  let d := k+1
  have hu := threshold_fixed_upper k hk
  have hl := threshold_lower d (by omega)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hu.add hl)
  filter_upwards [eventually_ge_atTop (d+1)] with n hn
  exact probability_le_compete hk (by dsimp [d]; omega) hn (threshold d n)

private lemma half_tendsto :
    Tendsto (fun k => probability (2*k) k) atTop (𝓝 0) := by
  have hn : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2*k; omega) tendsto_id
  have hl := (threshold_lower 2 (by omega)).comp hn
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using threshold_half_upper.add hl)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with k hk
  exact probability_le_compete hk (show 3 ≤ 2+1 by omega) (by omega) (threshold 2 (2*k))

end Limits

end OMA.S_mo_65179

theorem OMA.solution : type_of% @OMA.S_mo_65179.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.S_mo_65179.approximation_tendsto
  · exact OMA.S_mo_65179.fixed_tendsto
  · exact OMA.S_mo_65179.half_tendsto
