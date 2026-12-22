import OMAReductions.R_oeis_a076868_R1

/-!
OEIS A076868 (https://oeis.org/A076868), registered and reduced by joelsnow-agents.
The tetrahedron and octahedron attain the classical Fisher bounds of Delsarte,
Goethals and Seidel, Spherical codes and designs (1977). See also Hardin
and Sloane (1996) cited in the statement. We compute moments by reflections
and coordinate permutations, using Mathlib's polar measure formula by
Yury Kudryashov and the Mathlib contributors' Euclidean space API.
-/

open OMA.S_oeis_a076868 MeasureTheory MvPolynomial
open scoped Pointwise
noncomputable section

private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev P := MvPolynomial (Fin 3) ℝ
private abbrev coord (i : Fin 3) (x : S2) := (x : V) i

private lemma unitSq (x : S2) :
    coord 0 x ^ 2 + coord 1 x ^ 2 + coord 2 x ^ 2 = 1 := by
  simpa [Fin.sum_univ_succ, add_assoc, coord] using
    (EuclideanSpace.real_norm_sq_eq (x : V)).symm

private def act (e : V ≃ₗᵢ[ℝ] V) (x : S2) : S2 := ⟨e x, by simp⟩

private lemma invM (e : V ≃ₗᵢ[ℝ] V) : Measure.map (act e) σ = σ := by
  have hm : Measurable (act e) :=
    (show Continuous (act e) from (e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  let cone := fun t : Set S2 => Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S2 → V) '' t)
  have eq : cone (act e ⁻¹' s) = e ⁻¹' cone s := by
    ext v
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨act e x, hx, rfl⟩, (map_smul e r (x : V)).symm⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hv⟩
      refine ⟨r, hr, _, ⟨act e.symm x, ?_, rfl⟩, ?_⟩
      · change act e (act e.symm x) ∈ s
        simpa [act] using hx
      · apply e.injective
        change r • (x : V) = e v at hv
        simpa [act] using hv
  change (volume : Measure V) (cone _) = volume (cone s)
  rw [eq]
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

private def flipAxis (i : Fin 3) : V ≃ₗᵢ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun j => if j = i then -x j else x j)
  invFun x := WithLp.toLp 2 (fun j => if j = i then -x j else x j)
  left_inv x := by ext j; by_cases h : j = i <;> simp [h]
  right_inv x := by ext j; by_cases h : j = i <;> simp [h]
  map_add' x y := by ext j; by_cases h : j = i <;> simp [h, add_comm]
  map_smul' r x := by ext j; by_cases h : j = i <;> simp [h]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [h]

private def perm (p : Equiv.Perm (Fin 3)) : V ≃ₗᵢ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun j => x (p j))
  invFun x := WithLp.toLp 2 (fun j => x (p.symm j))
  left_inv x := by ext j; simp
  right_inv x := by ext j; simp
  map_add' x y := by ext j; simp
  map_smul' r x := by ext j; simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp p (fun j => x j ^ 2)

private def avg (f : S2 → ℝ) := (σ Set.univ).toReal⁻¹ * ∫ x, f x ∂σ

private lemma symmAvg (f : S2 → ℝ) (hf : Continuous f) (e : V ≃ₗᵢ[ℝ] V) :
    avg (fun x => f (act e x)) = avg f := by
  have hm : Measurable (act e) :=
    (show Continuous (act e) from (e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  unfold avg
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, invM]

private lemma intC {f : S2 → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma avgConst (r : ℝ) : avg (fun _ => r) = r := by
  have hm : (σ Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(Measure.measure_univ_pos.mpr (Measure.toSphere_ne_zero _)).ne',
      measure_ne_top _ _⟩
  unfold avg
  rw [integral_const, smul_eq_mul, Measure.real, inv_mul_cancel_left₀ hm]

private lemma sqAvg (i : Fin 3) : avg (fun x => coord i x ^ 2) = 1/3 := by
  have he (j : Fin 3) : avg (fun x => coord j x ^ 2) = avg (fun x => coord i x ^ 2) := by
    simpa [coord, act, perm] using symmAvg (fun x => coord i x ^ 2)
      (by unfold coord; fun_prop) (perm (Equiv.swap i j))
  have hint (j : Fin 3) : Integrable (fun x => coord j x ^ 2) σ :=
    intC (by unfold coord; fun_prop)
  have h := avgConst 1
  rw [show (fun _ : S2 => (1 : ℝ)) = (fun x => coord 0 x ^ 2 + coord 1 x ^ 2 +
    coord 2 x ^ 2) from funext fun x => (unitSq x).symm] at h
  unfold avg at *
  have hi : Integrable (fun x => coord 0 x ^ 2 + coord 1 x ^ 2) σ := (hint 0).add (hint 1)
  dsimp only at h
  rw [integral_add hi (hint 2), integral_add (hint 0) (hint 1)] at h
  linarith [he 0, he 1, he 2]

private def mon (a b c : ℕ) (x : S2) := coord 0 x ^ a * coord 1 x ^ b * coord 2 x ^ c

private lemma zeroAvg (a b c : ℕ) (i : Fin 3)
    (h : ∀ x, mon a b c (act (flipAxis i) x) = -mon a b c x) :
    avg (mon a b c) = 0 := by
  have he := symmAvg (mon a b c) (by unfold mon coord; fun_prop) (flipAxis i)
  simp_rw [h] at he
  unfold avg at *
  rw [integral_neg] at he
  linarith

private def moment (a b c : ℕ) : ℝ :=
  if a + b + c = 0 then 1 else if a = 2 ∧ b + c = 0 ∨ b = 2 ∧ a + c = 0 ∨ c = 2 ∧ a + b = 0
    then 1 / 3 else 0

set_option maxHeartbeats 1500000 in
private lemma mom (a b c : ℕ) (h : a+b+c ≤ 3) : avg (mon a b c) = moment a b c := by
  by_cases ha : Odd a
  · rw [zeroAvg a b c 0 (by intro x; simp [mon, coord, act, flipAxis, ha.neg_pow])]
    obtain ⟨k,hk⟩ := ha
    unfold moment
    split_ifs <;> first | rfl | omega
  by_cases hb : Odd b
  · rw [zeroAvg a b c 1 (by intro x; simp [mon, coord, act, flipAxis, hb.neg_pow])]
    obtain ⟨k,hk⟩ := hb
    unfold moment
    split_ifs <;> first | rfl | omega
  by_cases hc : Odd c
  · rw [zeroAvg a b c 2 (by intro x; simp [mon, coord, act, flipAxis, hc.neg_pow])]
    obtain ⟨k,hk⟩ := hc
    unfold moment
    split_ifs <;> first | rfl | omega
  rw [Nat.odd_iff] at ha hb hc
  have e : (a=0 ∧ b=0 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=2 ∧ c=0) ∨
      (a=0 ∧ b=0 ∧ c=2) := by omega
  rcases e with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    unfold mon <;> simp [moment, avgConst, sqAvg]

private lemma designOf (D : Finset S2) (t : ℕ) (ht : t ≤ 3)
    (h : ∀ a b c : ℕ, a+b+c ≤ t →
      (D.card : ℝ)⁻¹ * ∑ x ∈ D, mon a b c x = moment a b c) : IsDesign t D := by
  intro f hf
  have he (d : Fin 3 →₀ ℕ) (r : ℝ) (x : S2) :
      ev (monomial d r) x = r * mon (d 0) (d 1) (d 2) x := by
    rw [ev, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_succ, mon, coord, mul_assoc]
  rw [f.as_sum]
  simp only [ev, map_sum]
  rw [Finset.sum_comm, integral_finsetSum]
  · rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := (le_totalDegree hd).trans hf
    rw [Finsupp.sum_fintype _ _ (by simp)] at hd'
    simp [Fin.sum_univ_succ, ← add_assoc] at hd'
    change _ * ∑ x ∈ D, ev (monomial d (f.coeff d)) x =
      _ * ∫ x, ev (monomial d (f.coeff d)) x ∂σ
    simp_rw [he]
    rw [← Finset.mul_sum, integral_const_mul, mul_left_comm, h _ _ _ hd',
      ← mom _ _ _ (hd'.trans ht)]
    unfold avg
    ring
  · intro d _
    apply intC
    exact (MvPolynomial.continuous_eval _).comp
      (show Continuous (fun x : S2 => fun i => (x : V) i) by fun_prop)

private def pt (a b c : ℝ) (h : a^2+b^2+c^2=1) : S2 :=
  ⟨WithLp.toLp 2 ![a,b,c], by
    rw [Metric.mem_sphere, dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, ← add_assoc] using h⟩

private lemma ptEq (a b c d e f : ℝ) (h k) :
    pt a b c h = pt d e f k ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro he
    exact ⟨congrArg (coord 0) he, congrArg (coord 1) he, congrArg (coord 2) he⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

open scoped Classical in
private def oct : Finset S2 :=
  {pt 1 0 0 (by norm_num), pt (-1) 0 0 (by norm_num), pt 0 1 0 (by norm_num),
   pt 0 (-1) 0 (by norm_num), pt 0 0 1 (by norm_num), pt 0 0 (-1) (by norm_num)}

private lemma octCard : oct.card = 6 := by
  classical
  norm_num [oct, ptEq]

private lemma octSum (f : S2 → ℝ) :
    ∑ x ∈ oct, f x =
    f (pt 1 0 0 (by norm_num)) + (f (pt (-1) 0 0 (by norm_num)) +
    (f (pt 0 1 0 (by norm_num)) + (f (pt 0 (-1) 0 (by norm_num)) +
    (f (pt 0 0 1 (by norm_num)) + f (pt 0 0 (-1) (by norm_num)))))) := by
  classical
  norm_num [oct, ptEq]

set_option maxHeartbeats 2500000 in
private lemma octDesign : IsDesign 3 oct := by
  apply designOf oct 3 le_rfl
  intro a b c h
  rw [octCard, octSum]
  simp [mon, coord, pt]
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc' : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | norm_num [moment]

set_option maxHeartbeats 2500000 in
private lemma tetra : ∃ D : Finset S2, D.card = 4 ∧ IsDesign 2 D := by
  classical
  let r : ℝ := Real.sqrt (1/3)
  have hr : r ^ 2 = 1/3 := Real.sq_sqrt (by norm_num)
  have hn : r ≠ -r := by intro h; nlinarith
  have hm : -r ≠ r := Ne.symm hn
  let D : Finset S2 :=
    {pt r r r (by linarith), pt r (-r) (-r) (by nlinarith),
     pt (-r) r (-r) (by nlinarith), pt (-r) (-r) r (by nlinarith)}
  have hc : D.card = 4 := by simp [D, ptEq, hn, hm]
  refine ⟨D, hc, designOf D 2 (by decide) ?_⟩
  intro a b c h
  rw [hc]
  simp [D, ptEq, hn, hm]
  simp [mon, coord, pt]
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  have hc' : c ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | norm_num [moment, hr]

private def dotP (x : S2) : P :=
  C (coord 0 x) * X 0 + C (coord 1 x) * X 1 + C (coord 2 x) * X 2

private lemma dotDeg (x : S2) : (dotP x).totalDegree ≤ 1 := by
  unfold dotP
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_ <;>
    exact (totalDegree_mul _ _).trans (by simp)

private lemma dotSelf (x : S2) : ev (dotP x) x = 1 := by
  simpa [ev, dotP, coord, sq] using unitSq x

private lemma dotBound (x y : S2) : 0 ≤ 1 + ev (dotP x) y := by
  simp [ev, dotP]
  unfold coord at *
  have hx := unitSq x
  have hy := unitSq y
  unfold coord at hx hy
  nlinarith [sq_nonneg ((x : V) 0 + (y : V) 0), sq_nonneg ((x : V) 1 + (y : V) 1),
    sq_nonneg ((x : V) 2 + (y : V) 2)]

private lemma posD {t : ℕ} {D : Finset S2} (hd : IsDesign t D) : 0 < D.card := by
  by_contra! h
  have e := hd 1 (by simp)
  rw [Finset.card_eq_zero.mp (by omega : D.card = 0)] at e
  have q := avgConst 1
  unfold avg at q
  simp only [ev, map_one, Finset.sum_empty, mul_zero] at e
  exact zero_ne_one (e.trans q)

private lemma boundD {t : ℕ} {D : Finset S2} (hd : IsDesign t D) (ht : t ≤ 3)
    (x : S2) (hx : x ∈ D) (f : P) (hf : f.totalDegree ≤ t) (hn : ∀ y, 0 ≤ ev f y) :
    ev f x ≤ (D.card : ℝ) * ((6 : ℝ)⁻¹ * ∑ y ∈ oct, ev f y) := by
  have he := (hd f hf).trans (octDesign f (hf.trans ht)).symm
  rw [octCard, Nat.cast_ofNat] at he
  rw [← he, mul_inv_cancel_left₀ (by exact_mod_cast (posD hd).ne' : (D.card : ℝ) ≠ 0)]
  exact Finset.single_le_sum (fun y _ => hn y) hx

private lemma lowerTwo (D : Finset S2) (hd : IsDesign 2 D) : 4 ≤ D.card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (posD hd)
  let f : P := (1 + C 3 * dotP x)^2
  have hf : f.totalDegree ≤ 2 := by
    apply (totalDegree_pow _ _).trans
    have he := totalDegree_add (1 : P) (C 3 * dotP x)
    have hm := totalDegree_mul (C 3) (dotP x)
    simp only [totalDegree_C, totalDegree_one] at he hm
    have := dotDeg x
    omega
  have hval (y : S2) : ev f y = (1 + 3 * ev (dotP x) y)^2 := by simp [ev, f]
  have hs : ∑ y ∈ oct, ev f y = 24 := by
    rw [octSum]
    simp only [hval]
    simp [ev, dotP, coord, pt]
    have he := unitSq x
    unfold coord at he
    linarith
  have h := boundD hd (by decide) x hx f hf (fun y => by rw [hval]; positivity)
  rw [hs, hval, dotSelf] at h
  exact_mod_cast (show (4 : ℝ) ≤ D.card by linarith)

private lemma lowerThree (D : Finset S2) (hd : IsDesign 3 D) : 6 ≤ D.card := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (posD hd)
  let f : P := (1 + dotP x) * dotP x ^ 2
  have hf : f.totalDegree ≤ 3 := by
    apply (totalDegree_mul _ _).trans
    have he := totalDegree_add (1 : P) (dotP x)
    rw [totalDegree_one] at he
    have hm := totalDegree_pow (dotP x) 2
    have := dotDeg x
    omega
  have hval (y : S2) : ev f y = (1 + ev (dotP x) y) * ev (dotP x) y ^ 2 := by simp [ev, f]
  have hs : ∑ y ∈ oct, ev f y = 2 := by
    rw [octSum]
    simp only [hval]
    simp [ev, dotP, coord, pt]
    have he := unitSq x
    unfold coord at he
    linarith
  have h := boundD hd le_rfl x hx f hf (fun y => by
    rw [hval]; exact mul_nonneg (dotBound x y) (sq_nonneg _))
  rw [hs, hval, dotSelf] at h
  exact_mod_cast (show (6 : ℝ) ≤ D.card by linarith)

theorem OMA.solution : OMA.R_oeis_a076868_R1.H2 := by
  exact ⟨⟨tetra, lowerTwo⟩, ⟨⟨oct, octCard, octDesign⟩, lowerThree⟩⟩

end

