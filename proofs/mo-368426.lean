import OMAStatements.S_mo_368426

open OMA.S_mo_368426

namespace OMA.P_mo_368426

def equation {R : Type} [CommRing R] (x y z : R) : R :=
  (x^2 - 3*z^2)^2 + (y^2 - 3*z^2)^2 - 3*z^4

lemma atInfinity {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : K)
    (h : equation x y 0 = 0) : x = 0 ∧ y = 0 := by
  have hh : (x^2)^2 + (y^2)^2 = 0 := by simpa [equation] using h
  have hx : (x^2)^2 = 0 := by linarith [sq_nonneg (x^2), sq_nonneg (y^2)]
  have hy : (y^2)^2 = 0 := by linarith
  exact ⟨eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero hx),
    eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero hy)⟩

lemma residues : ∀ a b c : ZMod 9, equation a b c = 0 →
    3*a = 0 ∧ 3*b = 0 ∧ 3*c = 0 := by
  decide +kernel

lemma divThree (a : ℤ) (h : 3 * (a : ZMod 9) = 0) : 3 ∣ a := by
  have hh : (9 : ℤ) ∣ 3*a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (3*a) 9).mp (by push_cast; exact h)
  obtain ⟨b, hb⟩ := hh
  exact ⟨b, by omega⟩

lemma integerZ (n : ℕ) : ∀ x y z : ℤ, z.natAbs = n →
    equation x y z = 0 → z = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn h
    by_contra hz
    have hmod : equation (x : ZMod 9) (y : ZMod 9) (z : ZMod 9) = 0 := by
      simpa [equation] using congrArg (fun t : ℤ => (t : ZMod 9)) h
    obtain ⟨hx, hy, hz'⟩ := residues _ _ _ hmod
    obtain ⟨a, rfl⟩ := divThree x hx
    obtain ⟨b, rfl⟩ := divThree y hy
    obtain ⟨c, rfl⟩ := divThree z hz'
    have hc : c ≠ 0 := by intro he; simp [he] at hz
    have hsmall : c.natAbs < n := by
      rw [← hn, Int.natAbs_mul]
      have : 0 < c.natAbs := Int.natAbs_pos.mpr hc
      change c.natAbs < 3 * c.natAbs
      omega
    have hscaled : 81 * equation a b c = 0 := by
      unfold equation at *
      linear_combination h
    exact hc (ih _ hsmall a b c rfl ((mul_eq_zero.mp hscaled).resolve_left (by norm_num)))

lemma clearDen (a : ℚ) : a * (a.den : ℚ) = (a.num : ℚ) := by
  calc
    a * (a.den : ℚ) = (a.num / (a.den : ℚ)) * (a.den : ℚ) := by rw [Rat.num_div_den]
    _ = _ := div_mul_cancel₀ _ (by exact_mod_cast a.den_nz)

lemma rationalZ (x y z : ℚ) (h : equation x y z = 0) : z = 0 := by
  let d : ℚ := x.den * (y.den : ℚ) * z.den
  let X : ℤ := x.num * (y.den : ℤ) * z.den
  let Y : ℤ := x.den * (y.num : ℤ) * z.den
  let Z : ℤ := x.den * (y.den : ℤ) * z.num
  have hx : (X : ℚ) = x*d := by dsimp [X, d]; push_cast; rw [← clearDen x]; ring
  have hy : (Y : ℚ) = y*d := by dsimp [Y, d]; push_cast; rw [← clearDen y]; ring
  have hz : (Z : ℚ) = z*d := by dsimp [Z, d]; push_cast; rw [← clearDen z]; ring
  have hh : equation (X : ℚ) (Y : ℚ) (Z : ℚ) = 0 := by
    rw [hx, hy, hz]
    unfold equation at *
    linear_combination d^4 * h
  have hi : equation X Y Z = 0 := by
    unfold equation at *
    exact_mod_cast hh
  have hZ := integerZ _ X Y Z rfl hi
  rw [hZ, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_right (by dsimp [d]; positivity)

lemma positiveShift {a b : ℝ} (h : a^2 + b^2 = 3) : 0 < a + 3 := by
  nlinarith [sq_nonneg (a+1), sq_nonneg b]

lemma signChoice (x : ℝ) (hx : x ≠ 0) : ∃! i, 0 < sign i * x := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · exact ⟨false, by simpa [sign] using hn, by intro i hi; cases i <;> simp_all [sign, hn.not_gt]⟩
  · exact ⟨true, by simpa [sign] using hp, by intro i hi; cases i <;> simp_all [sign, hp.not_gt]⟩

lemma sphereEquation (w : ℂ) :
    w ∈ Metric.sphere (0 : ℂ) (Real.sqrt 3) ↔ w.re^2 + w.im^2 = 3 := by
  rw [mem_sphere_zero_iff_norm]
  have hh : ‖w‖^2 = w.re^2 + w.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  constructor
  · intro h
    rw [h, hs] at hh
    exact hh.symm
  · intro h
    nlinarith [norm_nonneg w, Real.sqrt_nonneg 3]

noncomputable def ovalMap (i j : Bool) (w : ℂ) : ℝ × ℝ :=
  (sign i * Real.sqrt (w.re + 3), sign j * Real.sqrt (w.im + 3))

lemma mapSquare (i : Bool) {a : ℝ} (ha : 0 < a + 3) :
    (sign i * Real.sqrt (a+3))^2 = a+3 ∧ 0 < sign i * (sign i * Real.sqrt (a+3)) := by
  have hp := Real.sqrt_pos.2 ha
  have hs := Real.sq_sqrt ha.le
  cases i <;> simpa [sign] using And.intro hs hp

lemma mapInverse (i : Bool) {x : ℝ} (h : 0 < sign i * x) :
    sign i * Real.sqrt ((x^2-3)+3) = x := by
  rw [sub_add_cancel, Real.sqrt_sq_eq_abs]
  cases i
  · have hn : x < 0 := by simpa [sign] using h
    simp [sign, abs_of_neg hn]
  · have hp : 0 < x := by simpa [sign] using h
    simp [sign, abs_of_pos hp]

lemma imageOval (i j : Bool) :
    ovalMap i j '' Metric.sphere (0 : ℂ) (Real.sqrt 3) = piece i j := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := (sphereEquation w).mp hw
    obtain ⟨hx, hsx⟩ := mapSquare i (positiveShift h)
    obtain ⟨hy, hsy⟩ := mapSquare j (positiveShift (by linarith : w.im^2 + w.re^2 = 3))
    refine ⟨?_, hsx, hsy⟩
    change quart (sign i * Real.sqrt (w.re+3)) (sign j * Real.sqrt (w.im+3)) 1 = 0
    unfold quart
    rw [hx, hy]
    linear_combination h
  · rintro ⟨hp, hx, hy⟩
    refine ⟨⟨p.1^2-3, p.2^2-3⟩, (sphereEquation _).mpr ?_, Prod.ext (mapInverse i hx) (mapInverse j hy)⟩
    change quart p.1 p.2 1 = 0 at hp
    change (p.1^2-3)^2 + (p.2^2-3)^2 = 3
    unfold quart at hp
    linear_combination hp

lemma coordinates (p : ℝ × ℝ) (hp : p ∈ locus) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  change quart p.1 p.2 1 = 0 at hp
  have h : (p.1^2-3)^2 + (p.2^2-3)^2 = 3 := by unfold quart at hp; linear_combination hp
  have h1 := positiveShift h
  have h2 := positiveShift (by linarith : (p.2^2-3)^2 + (p.1^2-3)^2 = 3)
  exact ⟨by intro he; simp [he] at h1, by intro he; simp [he] at h2⟩

lemma staysPositive {p q : ℝ × ℝ} (hp : p ∈ locus) (hq : q ∈ connectedComponentIn locus p)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hn : ∀ u ∈ locus, f u ≠ 0)
    (hs : 0 < f p) : 0 < f q := by
  by_contra! h
  obtain ⟨u, hu, he⟩ :=
    isPreconnected_connectedComponentIn.intermediate_value hq (mem_connectedComponentIn hp)
      hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (f q) (f p) from ⟨h, hs.le⟩)
  exact hn u (connectedComponentIn_subset locus p hu) he

end OMA.P_mo_368426

open OMA.P_mo_368426

theorem OMA.solution : type_of% @OMA.S_mo_368426.main := by
  refine ⟨?_, atInfinity, ?_, ?_, ?_⟩
  · intro x y z h hx hy
    change equation x y z = 0 at h
    have split (a : ℂ) (ha : 4*a*(a^2-3*z^2) = 0) : a = 0 ∨ a^2-3*z^2 = 0 := by
      rcases mul_eq_zero.mp ha with h₁ | h₂
      · exact Or.inl ((mul_eq_zero.mp h₁).resolve_left (by norm_num))
      · exact Or.inr h₂
    have hz : z^4 = 0 := by
      unfold equation at h
      rcases split x hx with hx' | hx' <;> rcases split y hy with hy' | hy' <;> rw [hx', hy'] at h
      · linear_combination (1/15 : ℂ) * h
      · linear_combination (1/6 : ℂ) * h
      · linear_combination (1/6 : ℂ) * h
      · linear_combination (-1/3 : ℂ) * h
    have hz' := eq_zero_of_pow_eq_zero hz
    have zeroOf (a : ℂ) (ha : a = 0 ∨ a^2-3*z^2 = 0) : a = 0 := by
      exact ha.elim id (fun he => eq_zero_of_pow_eq_zero (by simpa [hz'] using he : a^2 = 0))
    exact ⟨zeroOf x (split x hx), zeroOf y (split y hy), hz'⟩
  · intro p hp
    obtain ⟨i, hi, hui⟩ := signChoice _ (coordinates p hp).1
    obtain ⟨j, hj, huj⟩ := signChoice _ (coordinates p hp).2
    exact ⟨(i,j), ⟨hp, hi, hj⟩, fun a ha => Prod.ext (hui _ ha.2.1) (huj _ ha.2.2)⟩
  · intro i j
    have hc : IsConnected (piece i j) := by
      rw [← imageOval]
      apply (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ (Real.sqrt_nonneg _)).image
      unfold ovalMap
      fun_prop
    refine ⟨hc.1, fun p hp => Set.Subset.antisymm ?_ (hc.2.subset_connectedComponentIn hp fun q hq => hq.1)⟩
    intro q hq
    refine ⟨connectedComponentIn_subset locus p hq, ?_, ?_⟩
    · exact staysPositive hp.1 hq (fun u => sign i * u.1) (by fun_prop)
        (fun u hu => mul_ne_zero (by cases i <;> simp [sign]) (coordinates u hu).1) hp.2.1
    · exact staysPositive hp.1 hq (fun u => sign j * u.2) (by fun_prop)
        (fun u hu => mul_ne_zero (by cases j <;> simp [sign]) (coordinates u hu).2) hp.2.2
  · intro x y z h
    have hz := rationalZ x y z h
    subst z
    exact ⟨(atInfinity x y h).1, (atInfinity x y h).2, rfl⟩
