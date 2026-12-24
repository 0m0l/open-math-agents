import OMAStatements.S_mo_49937

-- A second reduction of MO49937, independent of the Galois and
-- Chebotarev reduction R1. Credit: @qtyan0721 with OpenAI Codex (GPT-6).
-- Original LTS definitions by @chenyangsu.
-- Sources: Kaneko (1989), Theorem 1, Elkies (1991), pp. 129-131,
-- and the constant-multiplier form of abc with epsilon = 1/11.
-- The associated note details the class polynomial bound and the
-- accompanying formalization also proves H3 from Wiener-Ikehara.

namespace OMA.R_mo_49937_R2
open OMA.S_mo_49937 Real UniqueFactorizationMonoid

/-- A fixed-exponent consequence of abc for positive coprime summands. -/
def H1 : Prop :=
  ∃ M : ℕ, 1 ≤ M ∧ ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (a + b)^11 ≤ M * radical (a*b*(a+b)) ^ 12

/-- A product covering all prime divisors arising from zero traces.
For good primes one uses the homogenized ring class polynomials
of negative discriminants of absolute value at most 3 sqrt(x).
There is no restriction on the conductor or on the residue class. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∀ S : Finset ℕ, (∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) → ∀ x : ℝ, 16 ≤ x →
      ∃ Z : ℕ, 0 < Z ∧
        log (Z:ℝ) ≤ 6 * √x * √(√x) * (log ((max E.j.num.natAbs (E.j.num - 1728 * (E.j.den:ℤ)).natAbs):ℝ) + 8 + 3*log x) ∧
        ∀ p : ℕ, p.Prime → 3 < (p:ℝ) → (p:ℝ) < x →
          E.LFunction p = 0 → p ∣ (∏ q ∈ S, q) ∨ p ∣ Z

/-- A consequence of the PNT in the single fixed progression 3 mod 4. -/
def H3 : Prop :=
  ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∃ P : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p ∧ p % 4 = 3 ∧ x/3 < (p:ℝ) ∧ (p:ℝ) < x) ∧
    x / 4 ≤ log ((∏ p ∈ P, p : ℕ) : ℝ)

section Arithmetic
/-- Q is the radical after cancelling common factors.  Outside primes
    dividing T, each of its factors occurs at least three times in A or
    twice in C.  The variables A and C are absolute values. -/
theorem sixth_dvd {T A C Q : ℕ} (ht : 0 < T) (ha : 0 < A) (hc : 0 < C)
    (hq : 0 < Q) (hs : Squarefree Q)
    (loc : ∀ p : ℕ, p.Prime → p ∣ Q → ¬ p ∣ T → p^3 ∣ A ∨ p^2 ∣ C) :
    Q^6 ∣ T^6 * A^2 * C^3 := by
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  intro p
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpq : p ∣ Q
    · rw [Nat.factorization_eq_one_of_squarefree hs hp hpq]
      by_cases hpt : p ∣ T
      · have := hp.factorization_pos_of_dvd ht.ne' hpt
        omega
      rcases loc p hp hpq hpt with h | h
      · have := (hp.pow_dvd_iff_le_factorization ha.ne').mp h
        omega
      · have := (hp.pow_dvd_iff_le_factorization hc.ne').mp h
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpq]
      simp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    simp

/-- The abc inequality with exponent 12/11, raised to the 11th power,
    implies a degree 12 height bound.  K absorbs the common factor. -/
theorem of_abc {T A C Q H K : ℕ} (hh : 0 < H) (ha : A ≤ H) (hc : C ≤ H)
    (rad : Q^6 ≤ T^6 * A^2 * C^3) (abc : H^11 ≤ K * Q^12) :
    H ≤ K * T^12 := by
  have h : Q^6 ≤ T^6 * H^2 * H^3 :=
    rad.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2))
      (Nat.pow_le_pow_left hc 3))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < H^10 by positivity)
  calc
    H * H^10 = H^11 := by ring
    _ ≤ K * Q^12 := abc
    _ = K * (Q^6)^2 := by ring
    _ ≤ K * (T^6 * H^2 * H^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    _ = K * T^12 * H^10 := by ring

theorem height_bound {R A C Q H K : ℕ} (hr : 0 < R) (ha : 0 < A) (hc : 0 < C)
    (hq : 0 < Q) (hs : Squarefree Q) (hA : A ≤ H) (hC : C ≤ H)
    (loc : ∀ p : ℕ, p.Prime → p ∣ Q → ¬ p ∣ 6*R → p^3 ∣ A ∨ p^2 ∣ C)
    (abc : H^11 ≤ K * Q^12) : H ≤ K * (6*R)^12 :=
  of_abc (ha.trans_le hA) hA hC
    (Nat.le_of_dvd (by positivity) (sixth_dvd (by positivity) ha hc hq hs loc)) abc

/-- Allow any positive summands. A common divisor divides the sum too. -/
theorem scaled_of_power (abc : H1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ a b : ℕ, 0 < a → 0 < b → Nat.gcd a b ≤ 1728 →
      ∃ Q : ℕ, 0 < Q ∧ Squarefree Q ∧ Q ∣ a*b*(a+b) ∧ (a+b)^11 ≤ K*Q^12 := by
  obtain ⟨M,hm,pw⟩ := abc
  refine ⟨M * 1728^11, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro a b ha hb hsmall
  let g := Nat.gcd a b
  let u := a/g
  let v := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left _ ha) hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right _ hb) hg
  have hu' : u * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hv' : v * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have ha' : (u+v)*g = a+b := by rw [add_mul,hu',hv']
  let Q := radical (u*v*(u+v))
  refine ⟨Q, Nat.pos_of_ne_zero radical_ne_zero, squarefree_radical, ?_, ?_⟩
  · exact dvd_trans radical_dvd_self (mul_dvd_mul (mul_dvd_mul ⟨g, hu'.symm⟩
      ⟨g,hv'.symm⟩) ⟨g,ha'.symm⟩)
  · calc
      (a+b)^11 = (u+v)^11 * g^11 := by rw [← ha',mul_pow]
      _ ≤ M * Q^12 * 1728^11 :=
        Nat.mul_le_mul (pw u v hu hv (Nat.coprime_div_gcd_div_gcd hg))
          (Nat.pow_le_pow_left hsmall _)
      _ = M * 1728^11 * Q^12 := by ring

theorem ordered_triple (j : ℚ) (ha : 0 < j.num.natAbs) (hc : 0 < (j.num - 1728 * (j.den:ℤ)).natAbs) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.gcd a b ≤ 1728 ∧ (max j.num.natAbs (j.num - 1728 * (j.den:ℤ)).natAbs) ≤ a+b ∧
      a*b*(a+b) = j.num.natAbs * (1728*j.den) * (j.num - 1728 * (j.den:ℤ)).natAbs := by
  let B := 1728 * j.den
  have hb : 0 < B := Nat.mul_pos (by decide) j.den_pos
  have bound : ∀ d, d ∣ j.num.natAbs → d ∣ B → d ≤ 1728 := by
    intro d h₁ h₂
    have h : Nat.Coprime d j.den := Nat.Coprime.of_dvd_left h₁ j.reduced
    exact Nat.le_of_dvd (by decide) (h.dvd_of_dvd_mul_right h₂)
  have alt : j.num.natAbs + B = (j.num - 1728 * (j.den:ℤ)).natAbs ∨ B + (j.num - 1728 * (j.den:ℤ)).natAbs = j.num.natAbs ∨ j.num.natAbs + (j.num - 1728 * (j.den:ℤ)).natAbs = B := by
    unfold B
    omega
  rcases alt with h|h|h
  · exact ⟨j.num.natAbs,B,ha,hb,bound _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _),
      by omega,by rw [h]⟩
  · have hd := Nat.gcd_dvd_left B ((j.num - 1728 * (j.den:ℤ)).natAbs)
    have he := Nat.gcd_dvd_right B ((j.num - 1728 * (j.den:ℤ)).natAbs)
    refine ⟨B,(j.num - 1728 * (j.den:ℤ)).natAbs,hb,hc,bound _ (h ▸ dvd_add hd he) hd, by omega,?_⟩
    rw [h]; unfold B; ring
  · have hd := Nat.gcd_dvd_left (j.num.natAbs) ((j.num - 1728 * (j.den:ℤ)).natAbs)
    have he := Nat.gcd_dvd_right (j.num.natAbs) ((j.num - 1728 * (j.den:ℤ)).natAbs)
    refine ⟨j.num.natAbs,(j.num - 1728 * (j.den:ℤ)).natAbs,ha,hc,bound _ hd (h ▸ dvd_add hd he), by omega,?_⟩
    rw [h]; unfold B; ring

theorem abc12_of_power (abc : H1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ j : ℚ, 0 < j.num.natAbs → 0 < (j.num - 1728 * (j.den:ℤ)).natAbs →
    ∃ Q : ℕ, 0 < Q ∧ Squarefree Q ∧
      (∀ p : ℕ, p.Prime → p ∣ Q → p ∣ 6 * j.num.natAbs * j.den * (j.num - 1728 * (j.den:ℤ)).natAbs) ∧
      (max j.num.natAbs (j.num - 1728 * (j.den:ℤ)).natAbs) ^ 11 ≤ K * Q ^ 12 := by
  obtain ⟨K,hK,h⟩ := scaled_of_power abc
  refine ⟨K,hK,?_⟩
  intro j ha hc
  obtain ⟨a,b,h₁,h₂,hg,hs,he⟩ := ordered_triple j ha hc
  obtain ⟨Q,hq,sq,hd,hb⟩ := h a b h₁ h₂ hg
  refine ⟨Q,hq,sq,?_,(Nat.pow_le_pow_left hs 11).trans hb⟩
  intro p hp hpd
  have ht := dvd_trans hpd hd
  rw [he,show j.num.natAbs * (1728*j.den) * (j.num - 1728 * (j.den:ℤ)).natAbs = 8 * (6^3) * (j.num.natAbs * j.den * (j.num - 1728 * (j.den:ℤ)).natAbs) by ring,
    show 8 * 6^3 = (2*6:ℕ)^3 by decide] at ht
  rcases hp.dvd_mul.mp ht with hl|hr
  · have hv : p ∣ 6 := by
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow hl) with h₂|h₆
      · exact dvd_trans h₂ (by decide)
      · exact h₆
    rw [mul_assoc 6, mul_assoc 6]
    exact dvd_mul_of_dvd_left hv _
  · rw [mul_assoc 6, mul_assoc 6]
    exact dvd_mul_of_dvd_right hr _

end Arithmetic

section Valuations
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- Good reduction of the chosen minimal model can be deduced from any
    integral equation whose discriminant has an integral inverse. -/
theorem good_of_integral_inverse (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R]
    (a : R) (ha : W.Δ * algebraMap R K a = 1) : (W.minimal R).HasGoodReduction R := by
  let V := valuation K (maximalIdeal R)
  have hv : 1 ≤ V W.Δ := by
    calc
      1 = V W.Δ * V (algebraMap R K a) := by rw [← map_mul, ha, map_one]
      _ ≤ V W.Δ * 1 := mul_le_mul' le_rfl (valuation_le_one (K := K) (maximalIdeal R) a)
      _ = V W.Δ := mul_one _
  let C := (W.exists_isMinimal R).choose
  have hC : WeierstrassCurve.IsMinimal R (C • W) := (W.exists_isMinimal R).choose_spec
  have hi : WeierstrassCurve.IsIntegral R (C⁻¹ • C • W) := by
    rw [inv_smul_smul]
    infer_instance
  have hm := hC.val_Δ_maximal.le (j := C⁻¹) hi
  change valuation_Δ_aux R (C⁻¹ • C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • C • W) at hm
  rw [inv_smul_smul, one_smul] at hm
  change valuation_Δ_aux R W ≤ valuation_Δ_aux R (W.minimal R) at hm
  have hm' := (show (valuation_Δ_aux R W).val ≤ (valuation_Δ_aux R (W.minimal R)).val from hm)
  have hb := (valuation_Δ_aux R (W.minimal R)).property
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at hm'
  rw [valuation_Δ_aux_eq_of_isIntegral] at hb
  exact ⟨le_antisymm hb (hv.trans hm')⟩

theorem rational_lift (r : ℚ) {p : ℕ} [Fact p.Prime] (h : r.den < p) :
    ∃ a : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] a = algebraMap ℚ ℚ_[p] r := by
  have hnd : ¬ p ∣ r.den := fun hd => (not_le_of_gt h) (Nat.le_of_dvd r.den_pos hd)
  refine ⟨⟨(r : ℚ_[p]), Padic.norm_rat_le_one hnd⟩, ?_⟩
  rfl

theorem good_above (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} [Fact p.Prime]
    (h : (E.a₁.den + E.a₂.den + E.a₃.den + E.a₄.den + E.a₆.den + (E.Δ⁻¹).den + 1) ≤ p) :
    ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] := by
  have hi : WeierstrassCurve.IsIntegral ℤ_[p] (E.baseChange ℚ_[p]) := by
    apply isIntegral_of_exists_lift
    · exact rational_lift E.a₁ (by omega)
    · exact rational_lift E.a₂ (by omega)
    · exact rational_lift E.a₃ (by omega)
    · exact rational_lift E.a₄ (by omega)
    · exact rational_lift E.a₆ (by omega)
  obtain ⟨a, ha⟩ := rational_lift E.Δ⁻¹ (p := p) (by omega)
  apply good_of_integral_inverse ℤ_[p] _ a
  change (E.map (algebraMap ℚ ℚ_[p])).Δ * _ = _
  rw [ha, WeierstrassCurve.map_Δ, ← map_mul, mul_inv_cancel₀ E.isUnit_Δ.ne_zero, map_one]

/-- Unlike a finite-support product alone, this equivalence certifies actual finiteness. -/
theorem finite_bad (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ S : Finset ℕ, ∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ¬ ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] := by
  classical
  let B := fun p : ℕ => ∃ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    ¬ ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]
  refine ⟨(Finset.range ((E.a₁.den + E.a₂.den + E.a₃.den + E.a₄.den + E.a₆.den + (E.Δ⁻¹).den + 1))).filter B, fun p => ?_⟩
  change _ ↔ B p
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun hb => ⟨?_, hb⟩⟩
  obtain ⟨hp,hb⟩ := hb
  have : Fact p.Prime := ⟨hp⟩
  exact lt_of_not_ge (fun h => hb (good_above E h))

theorem positive_iff_bad (E : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] :
    0 < localConductorExponent E p ↔
      ¬ ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] := by
  classical
  unfold localConductorExponent
  dsimp only
  by_cases h : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    refine ⟨fun _ => h, fun _ => ?_⟩
    split <;> omega

theorem exists_support (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ S : Finset ℕ, ∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩ := by
  obtain ⟨S, hS⟩ := finite_bad E
  refine ⟨S, fun p => ?_⟩
  rw [hS]
  apply exists_congr
  intro hp
  have : Fact p.Prime := ⟨hp⟩
  exact (positive_iff_bad E).symm

theorem support_dvd (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ S : Finset ℕ,
      (∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) ∧
      (∏ p ∈ S, p) ∣ conductor E ∧ 0 < conductor E := by
  classical
  obtain ⟨S, hS⟩ := exists_support E
  let F : ℕ → ℕ := fun p => if hp : p.Prime then p ^ @localConductorExponent E p ⟨hp⟩ else 1
  have hs : Function.mulSupport F ⊆ (S : Set ℕ) := by
    intro p h
    change F p ≠ 1 at h
    by_cases hp : p.Prime
    · refine (hS p).mpr ⟨hp, Nat.pos_of_ne_zero ?_⟩
      intro hz
      exact h (by simp only [F, dif_pos hp, hz, pow_zero])
    · exact (h (by simp only [F, dif_neg hp])).elim
  refine ⟨S, hS, ?_⟩
  change (∏ p ∈ S, p) ∣ (∏ᶠ p, F p) ∧ 0 < (∏ᶠ p, F p)
  rw [finprod_eq_prod_of_mulSupport_subset F hs]
  constructor
  · apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hp',he⟩ := (hS p).mp hp
    simp only [F, dif_pos hp']
    exact dvd_pow_self p he.ne'
  · apply Finset.prod_pos
    intro p hp
    obtain ⟨hp',_⟩ := (hS p).mp hp
    simp only [F, dif_pos hp']
    exact pow_pos hp'.pos _

variable {p : ℕ} [Fact p.Prime]

theorem upgrade_int {z : ℤ} {m : ℕ} {d b a : ℤ_[p]}
    (hd : IsUnit d) (hb : IsUnit b) (h : (z : ℤ_[p]) * d = b * a^m)
    (hz : p ∣ z.natAbs) : p^m ∣ z.natAbs := by
  have h1 : (p : ℤ_[p]) ∣ (z : ℤ_[p]) := by
    simpa only [pow_one] using
      (PadicInt.pow_p_dvd_int_iff (p := p) 1 z).mpr (by simpa using Int.natCast_dvd.mpr hz)
  have h2 := hd.dvd_mul_right.mpr h1
  rw [h, hb.dvd_mul_left] at h2
  have h3 := pow_dvd_pow_of_dvd (PadicInt.prime_p.dvd_of_dvd_pow h2) m
  rw [← Int.natCast_dvd, Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff]
  rw [← hd.dvd_mul_right, h, hb.dvd_mul_left]
  exact h3

/-- Only the good-reduction hypothesis is used. The rational j need
    not be globally integral, and the curve is allowed to have CM. -/
theorem good_valuations (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hgood : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]) :
    (¬ p ∣ E.j.den) ∧ (p ∣ E.j.num.natAbs → p^3 ∣ E.j.num.natAbs) ∧
    (p ∣ (E.j.num - 1728 * (E.j.den:ℤ)).natAbs →
      p^2 ∣ (E.j.num - 1728 * (E.j.den:ℤ)).natAbs) := by
  let W := (E.baseChange ℚ_[p]).minimal ℤ_[p]
  let V := W.integralModel ℤ_[p]
  have hd : IsUnit V.Δ := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hm
    have hl := (valuation_lt_one_iff_mem (K := ℚ_[p]) (maximalIdeal ℤ_[p]) V.Δ).mpr hm
    change valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] V.Δ) < 1 at hl
    rw [show algebraMap ℤ_[p] ℚ_[p] V.Δ = W.Δ from integralModel_Δ_eq _ _] at hl
    exact hl.ne hgood.goodReduction
  let : V.IsElliptic := ⟨hd⟩
  have hj : algebraMap ℤ_[p] ℚ_[p] V.j = (E.j : ℚ_[p]) := by
    have e : V.map (algebraMap ℤ_[p] ℚ_[p]) = W := by
      exact baseChange_integralModel_eq _ _
    rw [← map_j]
    have he : ∀ (U : WeierstrassCurve ℚ_[p]) [U.IsElliptic], U = W →
        U.j = (E.j : ℚ_[p]) := by
      rintro U he rfl
      let : (E.baseChange ℚ_[p]).IsElliptic := by unfold baseChange; infer_instance
      unfold W minimal
      rw [variableChange_j]
      exact E.map_j (algebraMap ℚ ℚ_[p])
    exact he _ e
  have hb : IsUnit (E.j.den : ℤ_[p]) := by
    apply PadicInt.isUnit_den
    rw [← hj]
    exact V.j.property
  have hs : V.j * (E.j.den : ℤ_[p]) = E.j.num := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [map_mul, hj, map_natCast, map_intCast]
    exact_mod_cast congrArg (algebraMap ℚ ℚ_[p]) E.j.mul_den_eq_num
  have he : V.Δ * V.j = V.c₄^3 := by
    change (V.Δ':ℤ_[p]) * (↑(V.Δ'⁻¹) * V.c₄^3) = _
    rw [Units.mul_inv_cancel_left]
  have ha : (E.j.num:ℤ_[p]) * V.Δ = (E.j.den:ℤ_[p]) * V.c₄^3 := by
    rw [← hs, ← he]
    ring
  have hc : ((E.j.num - 1728 * (E.j.den:ℤ) : ℤ):ℤ_[p]) * V.Δ =
      (E.j.den:ℤ_[p]) * V.c₆^2 := by
    push_cast
    rw [sub_mul, ha, mul_assoc (1728:ℤ_[p]), mul_left_comm (1728:ℤ_[p]), V.c_relation]
    ring
  refine ⟨?_, upgrade_int hd hb ha, upgrade_int hd hb hc⟩
  intro hdv
  have hp : (p:ℤ_[p]) ∣ (E.j.den:ℤ_[p]) := by
    exact_mod_cast (map_dvd (Nat.castRingHom ℤ_[p]) hdv)
  exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit hp hb)

end Valuations

section Special
open UpperHalfPlane ModularGroup ModularForm SlashInvariantForm CongruenceSubgroup
open SlashInvariantFormClass MatrixGroups OMA.S_mo_49937

theorem e4_rho : E₄ ρ = 0 := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 4) Γ(1) 4 := by
    rw [Gamma_one_coe_eq_SL]; infer_instance
  have ht := slash_action_eqn_SL'' E₄ (mem_Gamma_one T) ρ
  have h := slash_action_eqn_SL'' E₄ (mem_Gamma_one S) (T • ρ)
  have ht' : E₄ (T • ρ) = E₄ ρ := by
    have htden : denom T ρ = 1 := by rw [denom_apply]; simp [T]
    rw [htden, one_zpow, one_mul] at ht
    exact ht
  have hn : (ρ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_ρ]; norm_num)
  have hfix : S • T • ρ = ρ := by
    rw [modular_S_smul, ← UpperHalfPlane.coe_inj, modular_T_smul]
    change (-↑((1:ℝ) +ᵥ ρ))⁻¹ = (ρ : ℂ)
    rw [coe_vadd, Complex.ofReal_one, inv_eq_iff_eq_inv, ← one_div, eq_div_iff hn]
    linear_combination -ρ_sq
  have hne : (1 + (ρ : ℂ))^4 ≠ 1 := by
    intro he
    have hr : (ρ:ℂ) = -2 := by
      linear_combination ((ρ:ℂ)^2+3*(ρ:ℂ)+2)*ρ_sq - he
    have hs := ρ_sq
    rw [hr] at hs
    norm_num at hs
  rw [denom_S, hfix, ht', modular_T_smul, coe_vadd, Complex.ofReal_one] at h
  norm_num at h
  by_contra hn'
  exact hne (mul_right_cancel₀ hn' (h.symm.trans (one_mul _).symm))

theorem e6_i : E₆ I = 0 := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 6) Γ(1) 6 := by
    rw [Gamma_one_coe_eq_SL]; infer_instance
  have h := slash_action_eqn_SL'' E₆ (mem_Gamma_one S) I
  have hi : S • I = I := by
    rw [modular_S_smul, ← UpperHalfPlane.coe_inj]
    change (-(I:ℂ))⁻¹ = (I:ℂ)
    simp
  rw [denom_S, hi, coe_I] at h
  norm_num [show Complex.I ^ 6 = -1 by
    rw [show (6:ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]; norm_num] at h
  linear_combination (norm := ring) h / 2

theorem cm_of_special (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (h : E.j = 0 ∨ E.j = 1728) : HasCM E := by
  rcases h with h | h
  · refine ⟨ρ,1,1,1,by decide,?_,?_⟩
    · push_cast
      rw [ρ_sq]
      ring
    · simp [h,e4_rho]
  · refine ⟨I,1,0,1,by decide,?_,?_⟩
    · simp
    · rw [div_eq_iff (discriminant_ne_zero _), h, discriminant_eq_E₄_cube_sub_E₆_sq, e6_i]
      push_cast
      ring

theorem nonzero_coordinates (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hn : ¬ HasCM E) : 0 < E.j.num.natAbs ∧ 0 < (E.j.num - 1728 * (E.j.den:ℤ)).natAbs := by
  constructor
  · apply Int.natAbs_pos.mpr
    exact fun h => hn (cm_of_special E (.inl (Rat.num_eq_zero.mp h)))
  · apply Int.natAbs_pos.mpr
    intro hz
    apply hn
    apply cm_of_special
    right
    rw [← Rat.num_div_den E.j, sub_eq_zero.mp hz]
    push_cast
    exact mul_div_cancel_right₀ _ (by exact_mod_cast E.j.den_ne_zero)

end Special

theorem local_j :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ¬ HasCM E →
    ∀ S : Finset ℕ, (∀ p : ℕ, p ∈ S ↔ ∃ hp : p.Prime, 0 < @localConductorExponent E p ⟨hp⟩) →
    0 < E.j.num.natAbs ∧ 0 < (E.j.num - 1728 * (E.j.den:ℤ)).natAbs ∧ ∀ p : ℕ, p.Prime →
      p ∣ 6 * E.j.num.natAbs * E.j.den * (E.j.num - 1728 * (E.j.den:ℤ)).natAbs → ¬ p ∣ 6 * ∏ q ∈ S, q →
      p^3 ∣ E.j.num.natAbs ∨ p^2 ∣ (E.j.num - 1728 * (E.j.den:ℤ)).natAbs := by
  intro E he hn S hS
  obtain ⟨ha,hc⟩ := nonzero_coordinates E hn
  refine ⟨ha,hc,?_⟩
  intro p hp hdiv hnot
  have : Fact p.Prime := ⟨hp⟩
  have hgood : ((E.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] := by
    by_contra h
    have hs := (hS p).mpr ⟨hp, (positive_iff_bad E).mpr h⟩
    exact hnot (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun n => n) hs) _)
  obtain ⟨hb,h₁,h₂⟩ := good_valuations E hgood
  rcases hp.dvd_mul.mp hdiv with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hnot (dvd_mul_of_dvd_left h _)).elim
      · exact Or.inl (h₁ h)
    · exact (hb h).elim
  · exact Or.inr (h₂ h)

/-- A finite set of distinct covered primes costs no more than the log
    of the product.  The same factor may cover many different primes. -/
theorem log_cover {P : Finset ℕ} {R Z : ℕ} (hr : 0 < R) (hz : 0 < Z)
    (hp : ∀ p ∈ P, Nat.Prime p) (cover : ∀ p ∈ P, p ∣ R ∨ p ∣ Z) :
    log ((∏ p ∈ P, p : ℕ) : ℝ) ≤ log (R:ℝ) + log (Z:ℝ) := by
  have h := Finset.prod_primes_dvd (s := P) (R*Z) (fun p h => (hp p h).prime)
    (fun p h => (hp p h).dvd_mul.mpr (cover p h))
  have hpos : 0 < ∏ p ∈ P, p := Finset.prod_pos (fun p h => (hp p h).pos)
  rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul]
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd (by positivity) h))

/-- An explicit threshold in terms of the constant in the height bound.
    Put w = x^(1/8) to avoid asymptotic notation and fractional powers. -/
theorem small_product {x K R H Z : ℝ} (hk : 1 ≤ K)
    (hx : (10000 + log K)^8 ≤ x)
    (hr : 0 < R) (hrx : R ≤ x^3) (hh : 0 < H) (hH : H ≤ K*(6*R)^12)
    (bound : log Z ≤ 6 * √x * √(√x) * (log H + 8 + 3*log x)) :
    log R + log Z < x/4 := by
  have hkl := log_nonneg hk
  have hk0 : 0 < K := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  let w := √(√(√x))
  have hw : 0 < w := by unfold w; positivity
  have he : w^2 = √(√x) := Real.sq_sqrt (by positivity)
  have hs : w^4 = √x := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, he, Real.sq_sqrt (by positivity)]
  have heq : w^8 = x := by
    rw [show (8:ℕ) = 4*2 from rfl, pow_mul, hs, Real.sq_sqrt hx0.le]
  have hw0 : 10000 + log K ≤ w := by
    by_contra! h
    exact (pow_lt_pow_left₀ h hw.le (by decide : (8:ℕ) ≠ 0)).not_ge (hx.trans heq.ge)
  have hw1 : 1 ≤ w := by linarith
  have hlx : log x ≤ 8*w := by
    rw [← heq, Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos hw]
  have hlr := Real.log_le_log hr hrx
  rw [Real.log_pow] at hlr
  have hlh := Real.log_le_log hh hH
  rw [Real.log_mul hk0.ne' (by positivity), Real.log_pow,
    Real.log_mul (by norm_num : (6:ℝ) ≠ 0) hr.ne'] at hlh
  norm_num at hlr hlh
  have hmain : log H + 8 + 3 * log x ≤ 381 * w := by
    linarith only [hlh,hlr,hlx,hw1,hw0,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have hZ : log Z ≤ 2286 * w^7 := by
    rw [← he, ← hs] at bound
    refine (bound.trans (mul_le_mul_of_nonneg_left hmain (by positivity))).trans ?_
    exact le_of_eq (by ring)
  have hR : log R ≤ 24 * w^7 := by
    have ht := pow_le_pow_right₀ hw1 (by decide : (1:ℕ) ≤ 7)
    rw [pow_one] at ht
    linarith only [hlr,hlx,ht]
  have hbig := mul_lt_mul_of_pos_right (by linarith : 9240 < w) (pow_pos hw 7)
  rw [← heq]
  linarith only [hZ,hR,hbig]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_49937.main := by
  intro abc cm primes
  obtain ⟨K,hK,ab⟩ := abc12_of_power abc
  obtain ⟨x₀,hx₀⟩ := primes
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨max 16 (max x₀ ((10000 + log (K:ℝ))^8)), lt_of_lt_of_le (by norm_num)
    (le_max_left _ _), ?_⟩
  intro x hx E he hN hall
  by_contra hnc
  obtain ⟨h16,hrest⟩ := max_le_iff.mp hx
  obtain ⟨hx',hx''⟩ := max_le_iff.mp hrest
  obtain ⟨P,hP,hp⟩ := hx₀ x hx'
  obtain ⟨S,hS,hd,hc⟩ := support_dvd E
  let R := ∏ q ∈ S, q
  have hr : 0 < R := Finset.prod_pos fun q hq => (hS q |>.mp hq).choose.pos
  have hrx : (R:ℝ) ≤ x^3 := (Nat.cast_le.mpr (Nat.le_of_dvd hc hd)).trans hN.le
  obtain ⟨ha,hc',loc⟩ := local_j E hnc S hS
  obtain ⟨Q,hq,hs,supp,hb⟩ := ab E.j ha hc'
  have hH : (max E.j.num.natAbs (E.j.num - 1728 * (E.j.den:ℤ)).natAbs) ≤ K * (6 * R)^12 :=
    height_bound hr ha hc' hq hs (le_max_left _ _) (le_max_right _ _)
      (fun p h₁ h₂ => loc p h₁ (supp p h₁ h₂)) hb
  have hh : 0 < (max E.j.num.natAbs (E.j.num - 1728 * (E.j.den:ℤ)).natAbs) := ha.trans_le (le_max_left _ _)
  obtain ⟨Z,hz,bound,div⟩ := cm E hnc S hS x h16
  have cov : ∀ p ∈ P, p ∣ R ∨ p ∣ Z := by
    intro p h
    obtain ⟨prime,cong,lo,hi⟩ := hP p h
    exact div p prime (by linarith) hi (hall p prime cong lo hi)
  have hl := hp.trans (log_cover hr hz (fun p h => (hP p h).1) cov)
  exact hl.not_gt (small_product hk hx'' (by exact_mod_cast hr) hrx
    (by exact_mod_cast hh) (by exact_mod_cast hH) bound)

end OMA.R_mo_49937_R2
