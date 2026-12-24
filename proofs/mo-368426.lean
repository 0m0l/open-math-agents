import OMAStatements.S_mo_368426

open OMA.S_mo_368426

namespace OMA.P_mo_368426

lemma noSum (a b : ℚ) : a^2 + b^2 ≠ 3 := by
  intro h
  rw [← Rat.num_div_den a, ← Rat.num_div_den b] at h
  field_simp at h
  have e : 3 * (a.den * b.den)^2 = (a.num * b.den).natAbs^2 + (b.num * a.den).natAbs^2 := by
    zify
    simp only [sq_abs]
    qify
    linear_combination -h
  have := Nat.eq_sq_add_sq_iff.mp ⟨_, _, e⟩ (q := 3)
    (by simp [Nat.prime_three]) rfl
  simp (disch := positivity) [padicValNat.mul, padicValNat.pow, parity_simps] at this

lemma positiveShift {a b : ℝ} (h : a^2 + b^2 = 3) : 0 < a + 3 := by
  nlinarith [sq_nonneg (a+1), sq_nonneg b]

lemma coordinates (p : ℝ × ℝ) (hp : p ∈ locus) : p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  replace hp : (p.1^2-3)^2 + (p.2^2-3)^2 = 3 := by
    simp [locus, quart] at hp; linear_combination hp
  constructor <;> intro he <;> rw [he] at hp <;> nlinarith [sq_nonneg (p.1^2-2), sq_nonneg (p.2^2-2)]

lemma imageOval (i j : Bool) :
    (fun w : ℂ => (sign i * √(w.re + 3), sign j * √(w.im + 3))) '' Metric.sphere 0 √3 = piece i j := by
  have pos (i : Bool) (a : ℝ) (ha : 0 < a + 3) :
      (sign i * √(a+3))^2 = a+3 ∧ 0 < sign i * (sign i * √(a+3)) := by
    cases i <;> simp [sign, ha, ha.le]
  have inv (i : Bool) (x : ℝ) (h : 0 < sign i * x) : sign i * √(x^2-3+3) = x := by
    rw [sub_add_cancel, Real.sqrt_sq_eq_abs]
    cases i <;> simp [sign] at h ⊢ <;> cases abs_cases x <;> linarith
  have circ (w : ℂ) : w ∈ Metric.sphere (0 : ℂ) √3 ↔ w.re^2 + w.im^2 = 3 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_inj (Complex.normSq_nonneg _) (by norm_num),
      Complex.normSq_apply, sq, sq]
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [circ] at hw
    have hx := pos i _ (positiveShift hw)
    have hy := pos j _ (positiveShift ((add_comm _ _).trans hw))
    refine ⟨?_, hx.2, hy.2⟩
    simp only [locus, quart, Set.mem_setOf_eq, hx.1, hy.1]
    linear_combination hw
  · rintro ⟨hp, hx, hy⟩
    refine ⟨⟨p.1^2-3, p.2^2-3⟩, (circ _).mpr ?_, Prod.ext (inv i _ hx) (inv j _ hy)⟩
    simp [locus, quart] at hp ⊢
    linear_combination hp

lemma staysPositive {p q : ℝ × ℝ} (hp : p ∈ locus) (hq : q ∈ connectedComponentIn locus p)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hn : ∀ u ∈ locus, f u ≠ 0)
    (hs : 0 < f p) : 0 < f q := by
  by_contra! h
  obtain ⟨u, hu, he⟩ :=
    isPreconnected_connectedComponentIn.intermediate_value hq (mem_connectedComponentIn hp)
      hf.continuousOn ⟨h, hs.le⟩
  exact hn u (connectedComponentIn_subset _ _ hu) he

end OMA.P_mo_368426

open OMA.P_mo_368426

theorem OMA.solution : type_of% @OMA.S_mo_368426.main := by
  have inf (x y : ℝ) (h : quart x y 0 = 0) : x = 0 ∧ y = 0 := by
    simp [quart] at h
    rwa [add_eq_zero_iff_of_nonneg (by positivity) (by positivity), pow_eq_zero_iff (by norm_num),
      pow_eq_zero_iff (by norm_num), sq_eq_zero_iff, sq_eq_zero_iff] at h
  refine ⟨?_, inf, ?_, ?_, ?_⟩
  · intro x y z h hx hy
    unfold quart at h
    have split (a : ℂ) (ha : 4*a*(a^2-3*z^2) = 0) : a = 0 ∨ a^2 = 3*z^2 := by
      simpa [sub_eq_zero] using ha
    have hz : z = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 4)
      rcases split x hx with rfl | hx' <;> rcases split y hy with rfl | hy'
      · linear_combination (1/15 : ℂ) * h
      · rw [hy'] at h; linear_combination (1/6 : ℂ) * h
      · rw [hx'] at h; linear_combination (1/6 : ℂ) * h
      · rw [hx', hy'] at h; linear_combination (-1/3 : ℂ) * h
    subst z
    simp at hx hy
    exact ⟨by simpa using hx, by simpa using hy, rfl⟩
  · intro p hp
    have c (x : ℝ) (hx : x ≠ 0) : ∃! i, 0 < sign i * x := by
      rcases hx.lt_or_gt with h | h
      · exact ⟨false, by simpa [sign], by simp [sign, h.not_gt]⟩
      · exact ⟨true, by simpa [sign], by simp [sign, h.not_gt]⟩
    obtain ⟨i, hi, hui⟩ := c _ (coordinates p hp).1
    obtain ⟨j, hj, huj⟩ := c _ (coordinates p hp).2
    exact ⟨(i,j), ⟨hp, hi, hj⟩, fun a ha => Prod.ext (hui _ ha.2.1) (huj _ ha.2.2)⟩
  · intro i j
    have hc : IsConnected (piece i j) := by
      rw [← imageOval]
      exact (isConnected_sphere (by simp) _ (Real.sqrt_nonneg _)).image _ (by fun_prop)
    refine ⟨hc.1, fun p hp => Set.Subset.antisymm (fun q hq => ?_)
      (hc.2.subset_connectedComponentIn hp fun q hq => hq.1)⟩
    have key (i : Bool) (g : ℝ × ℝ → ℝ) (hg : Continuous g) (hn : ∀ u ∈ locus, g u ≠ 0) :=
      staysPositive hp.1 hq (fun u => sign i * g u) (by fun_prop)
        fun u hu => mul_ne_zero (by cases i <;> simp [sign]) (hn u hu)
    exact ⟨connectedComponentIn_subset _ _ hq,
      key i _ continuous_fst (fun u hu => (coordinates u hu).1) hp.2.1,
      key j _ continuous_snd (fun u hu => (coordinates u hu).2) hp.2.2⟩
  · intro x y z h
    have hz : z = 0 := by
      by_contra hz
      apply noSum ((x/z)^2-3) ((y/z)^2-3)
      unfold quart at h
      field_simp
      linear_combination h
    subst z
    have := inf x y (by simp [quart] at h ⊢; exact_mod_cast h)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2, rfl⟩
