import OMAStatements.S_oeis_a338122

namespace OeisA338122

/-- The point at angular index `i` on the unit circle divided into `m` equal parts. -/
noncomputable def rootPoint (m i : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi * i / m : ℝ) * Complex.I)

/-- The closed union of the `3n` rays from the vertices of the inscribed equilateral triangle,
with any ray that hits another vertex terminated at the first such vertex. -/
def trace (n : ℕ) : Set ℂ :=
  {z | ∃ i < 3, ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧
    z = rootPoint 3 i + (t : ℂ) * (rootPoint 3 i * rootPoint n j) ∧
    ∀ k < 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
      rootPoint 3 k = rootPoint 3 i + (u : ℂ) * (rootPoint 3 i * rootPoint n j) → t ≤ u}

/-- Number of regions (connected components of `(trace n)ᶜ`, including unbounded regions). -/
noncomputable def regionCount (n : ℕ) : ℤ :=
  Nat.card (ConnectedComponents (↥((trace n)ᶜ)))

private noncomputable def zeta (M : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))

private lemma zeta_pow (M a : ℕ) :
    zeta M ^ a = Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (M : ℂ)) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma zeta_pow_mod (M a : ℕ) : zeta M ^ (a % M) = zeta M ^ a := by
  by_cases hM : M = 0
  · simp [hM]
  · have h1 : zeta M ^ M = 1 := (Complex.isPrimitiveRoot_exp M hM).pow_eq_one
    conv_rhs => rw [← Nat.div_add_mod a M, add_comm, pow_add, pow_mul, h1, one_pow, mul_one]

private lemma zeta_pow_eq_one_iff {M : ℕ} (hM : 0 < M) (a : ℕ) :
    zeta M ^ a = 1 ↔ M ∣ a :=
  (Complex.isPrimitiveRoot_exp M hM.ne').pow_eq_one_iff_dvd a

private lemma zeta_pow_eq_iff {M : ℕ} (hM : 0 < M) (a b : ℕ) :
    zeta M ^ a = zeta M ^ b ↔ a % M = b % M := by
  rw [← zeta_pow_mod M a, ← zeta_pow_mod M b]
  constructor
  · intro h
    exact (Complex.isPrimitiveRoot_exp M hM.ne').pow_inj
      (Nat.mod_lt a hM) (Nat.mod_lt b hM) h
  · intro h
    rw [h]

private lemma zeta_mul_pow (d M a : ℕ) (hd : 0 < d) :
    zeta (d * M) ^ (d * a) = zeta M ^ a := by
  rw [zeta_pow, zeta_pow]
  congr 1
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp [hd']

private lemma zeta_mul_pow_right (M d a : ℕ) (hd : 0 < d) :
    zeta (M * d) ^ (a * d) = zeta M ^ a := by
  rw [mul_comm M d, mul_comm a d, zeta_mul_pow d M a hd]

private lemma zeta_norm (M : ℕ) : ‖zeta M‖ = 1 := by
  by_cases hM : M = 0
  · simp [zeta, hM]
  · have h : zeta M = Complex.exp (((2 * Real.pi / M : ℝ) : ℂ) * Complex.I) := by
      rw [zeta]
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma zeta_two : zeta 2 = -1 := by
  have h1 : zeta 2 ^ 2 = 1 := (Complex.isPrimitiveRoot_exp 2 (by norm_num)).pow_eq_one
  have h2 : zeta 2 ≠ 1 := (Complex.isPrimitiveRoot_exp 2 (by norm_num)).ne_one (by norm_num)
  exact (sq_eq_one_iff.mp h1).resolve_left h2

private lemma zeta_four : zeta 4 = Complex.I := by
  rw [zeta]; push_cast
  have h : (2 : ℂ) * Real.pi * Complex.I / (4 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp

private lemma zeta_three_sum : 1 + zeta 3 + zeta 3 ^ 2 = 0 := by
  have h1 : zeta 3 ^ 3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_eq_one
  have h2 : zeta 3 ≠ 1 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).ne_one (by norm_num)
  have hf : (zeta 3 - 1) * (1 + zeta 3 + zeta 3 ^ 2) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h2)

private lemma zeta_five_sum :
    1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4 = 0 := by
  have h1 : zeta 5 ^ 5 = 1 := (Complex.isPrimitiveRoot_exp 5 (by norm_num)).pow_eq_one
  have h2 : zeta 5 ≠ 1 := (Complex.isPrimitiveRoot_exp 5 (by norm_num)).ne_one (by norm_num)
  have hf : (zeta 5 - 1) * (1 + zeta 5 + zeta 5 ^ 2 + zeta 5 ^ 3 + zeta 5 ^ 4) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr h2)

private lemma zeta_six_val :
    zeta 6 = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [zeta]; push_cast
  have h : (2 : ℂ) * Real.pi * Complex.I / (6 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private lemma zeta_six_pow_three : zeta 6 ^ 3 = -1 := by
  rw [show (6 : ℕ) = 3 * 2 by norm_num, show (3 : ℕ) = 3 * 1 by norm_num,
    zeta_mul_pow 3 2 1 (by norm_num), pow_one, zeta_two]

private lemma zeta_six_sq : zeta 6 ^ 2 = zeta 6 - 1 := by
  have h : (zeta 6 + 1) * (zeta 6 ^ 2 - zeta 6 + 1) = 0 := by
    linear_combination zeta_six_pow_three
  have hne : zeta 6 + 1 ≠ 0 := by
    intro heq
    have hre := congrArg Complex.re heq
    rw [zeta_six_val] at hre
    norm_num at hre
  have h0 := (mul_eq_zero.mp h).resolve_left hne
  linear_combination h0

private lemma mu6_pair_eq_one {a b : ℕ} (ha : a < 6) (hb : b < 6)
    (h : zeta 6 ^ a + zeta 6 ^ b = 1) : (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) := by
  have hval : ∀ k < 6, zeta 6 ^ k =
      if k = 0 then 1
      else if k = 1 then zeta 6
      else if k = 2 then zeta 6 - 1
      else if k = 3 then -1
      else if k = 4 then -zeta 6
      else 1 - zeta 6 := by
    intro k hk
    interval_cases k
    · simp
    · simp
    · simp [zeta_six_sq]
    · simp [zeta_six_pow_three]
    · rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, zeta_six_pow_three, pow_one]; simp
    · simp only [Nat.reduceEqDiff, ↓reduceIte]
      rw [show (5 : ℕ) = 3 + 2 by norm_num, pow_add, zeta_six_pow_three, zeta_six_sq]; ring
  have hre : (zeta 6).re = 1 / 2 := by rw [zeta_six_val]; norm_num
  have him : (zeta 6).im = Real.sqrt 3 / 2 := by rw [zeta_six_val]; norm_num
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [hval a ha, hval b hb] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  interval_cases a <;> interval_cases b <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, Complex.add_re, Complex.sub_re, Complex.neg_re,
      Complex.one_re, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im,
      hre, him] at hr hi ⊢ <;>
    first | trivial | linarith

private lemma sum_zeta_conj {M : ℕ} (hM : 0 < M) {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h0 : ∑ r ∈ S, zeta M ^ f r = 0) {k : ℕ} (hk : k.Coprime M) :
    ∑ r ∈ S, zeta M ^ (k * f r) = 0 := by
  let P : Polynomial ℚ := ∑ r ∈ S, Polynomial.X ^ f r
  have hprim : IsPrimitiveRoot (zeta M) M := Complex.isPrimitiveRoot_exp M hM.ne'
  have haeval : Polynomial.aeval (zeta M) P = 0 := by
    simpa [P, map_sum] using h0
  have hdvd : Polynomial.cyclotomic M ℚ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hprim hM]
    exact minpoly.dvd ℚ (zeta M) haeval
  rcases hdvd with ⟨Q, hQ⟩
  have hprimk : IsPrimitiveRoot (zeta M ^ k) M := hprim.pow_of_coprime k hk
  have hroot : Polynomial.aeval (zeta M ^ k) (Polynomial.cyclotomic M ℚ) = 0 := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hprimk hM]
    exact minpoly.aeval ℚ (zeta M ^ k)
  have hk0 : Polynomial.aeval (zeta M ^ k) P = 0 := by
    rw [hQ, map_mul, hroot, zero_mul]
  simpa [P, map_sum, ← pow_mul] using hk0

private lemma geom_sum_zeta_prime {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ∑ t ∈ Finset.range p, zeta p ^ (t * d) = if p ∣ d then (p : ℂ) else 0 := by
  have hrew : ∀ t : ℕ, zeta p ^ (t * d) = (zeta p ^ d) ^ t := fun t => by
    rw [mul_comm, pow_mul]
  simp_rw [hrew]
  split_ifs with hd
  · have h1 : zeta p ^ d = 1 := (zeta_pow_eq_one_iff hp.pos d).mpr hd
    simp [h1]
  · have hne : zeta p ^ d ≠ 1 := fun h => hd ((zeta_pow_eq_one_iff hp.pos d).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul,
      (zeta_pow_eq_one_iff hp.pos p).mpr dvd_rfl, one_pow, sub_self, zero_div]

private def IsMinVanish {ι : Type*} (M : ℕ) (S : Finset ι) (f : ι → ℕ) : Prop :=
  S.Nonempty ∧ (∑ r ∈ S, zeta M ^ f r = 0) ∧
    ∀ T : Finset ι, T ⊆ S → T.Nonempty → (∑ r ∈ T, zeta M ^ f r = 0) → T = S

private lemma minVanish_dvd_of_sq_dvd {ι : Type*} {M p : ℕ} (hM : 0 < M)
    (hp : p.Prime) (hp2 : p * p ∣ M) {S : Finset ι} {f : ι → ℕ}
    (hmin : IsMinVanish M S f) {r₀ : ι} (hr₀ : r₀ ∈ S) (hf₀ : f r₀ = 0) :
    ∀ r ∈ S, p ∣ f r := by
  classical
  have hpM : p ∣ M := dvd_trans (dvd_mul_right p p) hp2
  let N : ℕ := M / p
  have hMN : p * N = M := Nat.mul_div_cancel' hpM
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, mul_zero] at hMN; omega
    · exact hpos
  have hpN : p ∣ N := by
    rcases hp2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : p * N = p * (p * k) := by rw [hMN, hk, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hcop : ∀ t : ℕ, (1 + t * N).Coprime M := by
    intro t
    refine Nat.coprime_of_dvd' fun q hq hq1 hqM => ?_
    rw [← hMN] at hqM
    have hqN : q ∣ N := by
      rcases hq.dvd_mul.mp hqM with hqp | hqN
      · exact dvd_trans hqp hpN
      · exact hqN
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqN t)).mpr hq1
  have hω : zeta M ^ N = zeta p := by
    have := zeta_mul_pow_right p N 1 hNpos
    rwa [one_mul, hMN, pow_one] at this
  have hsum0 : (p : ℂ) * ∑ r ∈ S with p ∣ f r, zeta M ^ f r = 0 := by
    have htot : ∑ t ∈ Finset.range p, ∑ r ∈ S, zeta M ^ ((1 + t * N) * f r) = 0 :=
      Finset.sum_eq_zero fun t _ => sum_zeta_conj hM S f hmin.2.1 (hcop t)
    have hexp : ∀ t r, zeta M ^ ((1 + t * N) * f r) = zeta M ^ f r * zeta p ^ (t * f r) := by
      intro t r
      rw [show (1 + t * N) * f r = f r + N * (t * f r) by ring, pow_add, pow_mul, hω]
    simp_rw [hexp] at htot
    rw [Finset.sum_comm] at htot
    simp_rw [← Finset.mul_sum, geom_sum_zeta_prime hp, mul_ite, mul_zero,
      ← Finset.sum_filter, mul_comm _ (p : ℂ), ← Finset.mul_sum] at htot
    exact htot
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hf0 : ∑ r ∈ S with p ∣ f r, zeta M ^ f r = 0 := (mul_eq_zero.mp hsum0).resolve_left hpne
  let T : Finset ι := {r ∈ S | p ∣ f r}
  have hr₀T : r₀ ∈ T := Finset.mem_filter.mpr ⟨hr₀, by simp [hf₀]⟩
  have hTS : T = S := hmin.2.2 T (Finset.filter_subset _ S) ⟨r₀, hr₀T⟩ hf0
  intro r hr
  rw [← hTS] at hr
  exact (Finset.mem_filter.mp hr).2

private lemma exists_mul_mod_eq_one {a b : ℕ} (hcop : a.Coprime b) (hb : 1 < b) :
    ∃ u : ℕ, u * a % b = 1 := by
  let g := Nat.chineseRemainder hcop 0 1
  have h1 : g.val % a = 0 := Eq.trans g.prop.1 (Nat.zero_mod a)
  have h2 : g.val % b = 1 := Eq.trans g.prop.2 (Nat.mod_eq_of_lt hb)
  rcases Nat.dvd_of_mod_eq_zero h1 with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rwa [mul_comm, ← hu]

private lemma mann_coprime_fibers {ι : Type*} {p N : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hpN : ¬ p ∣ N) (S : Finset ι) (f : ι → ℕ)
    (h0 : ∑ r ∈ S, zeta (p * N) ^ f r = 0) :
    ∃ (cf bf : ι → ℕ),
      (∀ r, cf r < p) ∧
      (∀ r, bf r < N) ∧
      (∀ r, zeta (p * N) ^ f r = zeta p ^ cf r * zeta N ^ bf r) ∧
      (∀ c < p, (∑ r ∈ S with cf r = c, zeta N ^ bf r) =
        ∑ r ∈ S with cf r = 0, zeta N ^ bf r) := by
  classical
  have hcop : p.Coprime N := hp.coprime_iff_not_dvd.mpr hpN
  obtain ⟨u, hu⟩ := exists_mul_mod_eq_one hcop.symm hp.one_lt
  obtain ⟨v, hv⟩ : ∃ v : ℕ, v * p % N = 1 % N := by
    by_cases hN1 : N = 1
    · exact ⟨0, by simp [hN1]⟩
    · obtain ⟨v, hv⟩ := exists_mul_mod_eq_one hcop (by omega)
      exact ⟨v, by simpa [Nat.mod_eq_of_lt (show 1 < N by omega)] using hv⟩
  let cf : ι → ℕ := fun r => u * f r % p
  let bf : ι → ℕ := fun r => v * f r % N
  have hcrt : ∀ r, (cf r * N + bf r * p) % (p * N) = f r % (p * N) := by
    intro r
    have hmodp : (cf r * N + bf r * p) % p = f r % p := by
      calc (cf r * N + bf r * p) % p = cf r * N % p := Nat.add_mul_mod_self_right _ _ _
        _ = u * f r * N % p := by dsimp only [cf]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = u * N * f r % p := by rw [show u * f r * N = u * N * f r by ring]
        _ = u * N % p * (f r % p) % p := Nat.mul_mod _ _ _
        _ = f r % p := by rw [hu, one_mul, Nat.mod_mod]
    have hmodN : (cf r * N + bf r * p) % N = f r % N := by
      rw [add_comm]
      calc (bf r * p + cf r * N) % N = bf r * p % N := Nat.add_mul_mod_self_right _ _ _
        _ = v * f r * p % N := by dsimp only [bf]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = v * p * f r % N := by rw [show v * f r * p = v * p * f r by ring]
        _ = v * p % N * (f r % N) % N := Nat.mul_mod _ _ _
        _ = f r % N := by rw [hv, ← Nat.mul_mod, one_mul]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodp, hmodN⟩
  have hsplit : ∀ t c b : ℕ,
      zeta (p * N) ^ (t * c * N + b * p) = zeta p ^ (t * c) * zeta N ^ b := by
    intro t c b
    rw [pow_add, zeta_mul_pow_right p N (t * c) hN, mul_comm b p, zeta_mul_pow p N b hp.pos]
  have hfact : ∀ r, zeta (p * N) ^ f r = zeta p ^ cf r * zeta N ^ bf r := by
    intro r
    rw [← zeta_pow_mod (p * N) (f r), ← hcrt r, zeta_pow_mod]
    simpa using hsplit 1 (cf r) (bf r)
  let α : ℕ → ℂ := fun c => ∑ r ∈ S with cf r = c, zeta N ^ bf r
  have hconj_t : ∀ t : ℕ, 1 ≤ t → t < p →
      ∑ c ∈ Finset.range p, zeta p ^ (t * c) * α c = 0 := by
    intro t ht1 htp
    let kt : ℕ := t * u * N + v * p
    have hkt_p : kt % p = t := by
      calc kt % p = t * u * N % p := Nat.add_mul_mod_self_right _ _ _
        _ = t * (u * N) % p := by rw [mul_assoc]
        _ = t % p * (u * N % p) % p := Nat.mul_mod t (u * N) p
        _ = t := by rw [hu, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt htp]
    have hkt_N : kt % N = 1 % N := by
      calc kt % N = (v * p + t * u * N) % N := by dsimp only [kt]; rw [add_comm]
        _ = v * p % N := Nat.add_mul_mod_self_right _ _ _
        _ = 1 % N := hv
    have hkt_cop_p : kt.Coprime p := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hkt_p]
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) htp)).symm
    have hkt_cop_N : kt.Coprime N := by
      by_cases hN1 : N = 1
      · simp [hN1]
      · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hkt_N, Nat.mod_eq_of_lt (by omega)]
        exact Nat.gcd_one_left N
    have hkt_cop : kt.Coprime (p * N) := hkt_cop_p.mul_right hkt_cop_N
    have hsum := sum_zeta_conj (Nat.mul_pos hp.pos hN) S f h0 hkt_cop
    have hterm : ∀ r, zeta (p * N) ^ (kt * f r) = zeta p ^ (t * cf r) * zeta N ^ bf r := by
      intro r
      have hm : kt * f r % (p * N) = (t * cf r * N + bf r * p) % (p * N) := by
        refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
        · have hfp : cf r * N % p = f r % p := by
            have := congrArg (· % p) (hcrt r)
            rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod,
              Nat.add_mul_mod_self_right] at this
          calc kt * f r % p = kt % p * (f r % p) % p := Nat.mul_mod _ _ _
            _ = t % p * (cf r * N % p) % p := by rw [hkt_p, ← hfp, Nat.mod_eq_of_lt htp]
            _ = t * (cf r * N) % p := (Nat.mul_mod _ _ _).symm
            _ = (t * cf r * N + bf r * p) % p := by
                rw [← mul_assoc, Nat.add_mul_mod_self_right]
        · have hfN : bf r * p % N = f r % N := by
            have := congrArg (· % N) (hcrt r)
            rwa [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod, add_comm,
              Nat.add_mul_mod_self_right] at this
          calc kt * f r % N = kt % N * (f r % N) % N := Nat.mul_mod _ _ _
            _ = f r % N := by rw [hkt_N, ← Nat.mul_mod, one_mul]
            _ = (t * cf r * N + bf r * p) % N := by
                rw [← hfN, add_comm, Nat.add_mul_mod_self_right]
      rw [← zeta_pow_mod (p * N) (kt * f r), hm, zeta_pow_mod, hsplit]
    simp_rw [hterm] at hsum
    have hpart' : ∑ c ∈ Finset.range p, zeta p ^ (t * c) * α c =
        ∑ c ∈ Finset.range p, ∑ r ∈ S with cf r = c, zeta p ^ (t * cf r) * zeta N ^ bf r := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [(Finset.mem_filter.mp hr).2]
    rw [hpart', ← Finset.sum_biUnion]
    · convert hsum using 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨cf r, Nat.mod_lt _ hp.pos, h, rfl⟩⟩
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hdft : ∀ c₀ < p, (p : ℂ) * α c₀ = ∑ c ∈ Finset.range p, α c := by
    intro c₀ hc₀
    have hlhs : ∑ t ∈ Finset.range p, zeta p ^ (t * (p - c₀)) *
        (∑ c ∈ Finset.range p, zeta p ^ (t * c) * α c) =
        ∑ c ∈ Finset.range p, α c := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro t ht ht0
        rw [hconj_t t (Nat.pos_of_ne_zero ht0) (Finset.mem_range.mp ht), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr hp.pos)).elim
    have hrhs : ∑ t ∈ Finset.range p, zeta p ^ (t * (p - c₀)) *
        (∑ c ∈ Finset.range p, zeta p ^ (t * c) * α c) = (p : ℂ) * α c₀ := by
      simp_rw [Finset.mul_sum, ← mul_assoc, ← pow_add, ← mul_add]
      rw [Finset.sum_comm]
      have hinner : ∀ c ∈ Finset.range p,
          (∑ t ∈ Finset.range p, zeta p ^ (t * (p - c₀ + c)) * α c) =
            if c = c₀ then (p : ℂ) * α c else 0 := by
        intro c hc
        have hclt : c < p := Finset.mem_range.mp hc
        rw [← Finset.sum_mul, geom_sum_zeta_prime hp]
        have hdvd_iff : p ∣ p - c₀ + c ↔ c = c₀ := by
          constructor
          · rintro ⟨m, hm⟩
            have h1 : 0 < p - c₀ + c := by omega
            have h2 : p - c₀ + c < 2 * p := by omega
            have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm; omega
            have hmlt : m < 2 := by
              by_contra hge
              have : p * 2 ≤ p * m := Nat.mul_le_mul_left p (by omega)
              omega
            have hm1 : m = 1 := by omega
            rw [hm1, mul_one] at hm; omega
          · rintro rfl
            exact ⟨1, by rw [Nat.sub_add_cancel hc₀.le, mul_one]⟩
        by_cases hcc : c = c₀
        · subst hcc; simp [hdvd_iff.mpr rfl]
        · have hnd : ¬ p ∣ p - c₀ + c := fun h => hcc (hdvd_iff.mp h)
          simp [hcc, hnd]
      rw [Finset.sum_congr rfl hinner]
      simp [Finset.mem_range.mpr hc₀]
    exact hrhs.symm.trans hlhs
  refine ⟨cf, bf, fun r => Nat.mod_lt _ hp.pos, fun r => Nat.mod_lt _ hN, hfact, ?_⟩
  intro c hc
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact mul_left_cancel₀ hpne ((hdft c hc).trans (hdft 0 hp.pos).symm)

private lemma minVanish_normalize {ι : Type*} {M : ℕ} (hM : 0 < M)
    {S : Finset ι} {f : ι → ℕ} (hmin : IsMinVanish M S f) :
    ∃ (M' : ℕ) (f' : ι → ℕ) (α : ℂ) (r₀ : ι),
      0 < M' ∧ ‖α‖ = 1 ∧ r₀ ∈ S ∧ f' r₀ = 0 ∧
      (∀ r ∈ S, zeta M ^ f r = α * zeta M' ^ f' r) ∧
      IsMinVanish M' S f' ∧
      (∀ p : ℕ, p.Prime → p ∣ M' → ¬ (∀ r ∈ S, p ∣ f' r)) ∧
      (∀ p : ℕ, p.Prime → p ∣ M' → ¬ (p * p ∣ M') ∧ p ≤ S.card) := by
  classical
  rcases hmin.1 with ⟨r₀, hr₀⟩
  let f₁ : ι → ℕ := fun r => (f r + M - f r₀ % M) % M
  let α : ℂ := zeta M ^ (f r₀ % M)
  have hα : ‖α‖ = 1 := by simp [α, norm_pow, zeta_norm]
  have hαne : α ≠ 0 := fun h => by simp [h] at hα
  have hrel₁ : ∀ r, zeta M ^ f r = α * zeta M ^ f₁ r := by
    intro r
    dsimp only [α, f₁]
    rw [zeta_pow_mod M (f r + M - f r₀ % M), ← pow_add]
    have heq : f r₀ % M + (f r + M - f r₀ % M) = f r + M := by
      have := Nat.mod_lt (f r₀) hM; omega
    rw [heq, pow_add, (zeta_pow_eq_one_iff hM M).mpr dvd_rfl, mul_one]
  let g : ℕ := S.fold Nat.gcd M f₁
  have hgM : g ∣ M := by
    have : ∀ (A : Finset ι), A.fold Nat.gcd M f₁ ∣ M := fun A => by
      refine Finset.induction_on A (by simp) fun x B _ ih => ?_
      rw [Finset.fold_insert_idem]
      exact dvd_trans (Nat.gcd_dvd_right _ _) ih
    exact this S
  have hgf : ∀ r ∈ S, g ∣ f₁ r := by
    have : ∀ (A : Finset ι), ∀ r ∈ A, A.fold Nat.gcd M f₁ ∣ f₁ r := fun A => by
      refine Finset.induction_on A (by simp) fun x B _ ih r hr => ?_
      rw [Finset.fold_insert_idem]
      rcases Finset.mem_insert.mp hr with rfl | hrB
      · exact Nat.gcd_dvd_left _ _
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (ih r hrB)
    exact this S
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgM hM
  let M' : ℕ := M / g
  have hMM' : g * M' = M := Nat.mul_div_cancel' hgM
  have hM'pos : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h0 | hp
    · rw [h0, mul_zero] at hMM'; omega
    · exact hp
  let f' : ι → ℕ := fun r => f₁ r / g
  have hrel : ∀ r ∈ S, zeta M ^ f r = α * zeta M' ^ f' r := by
    intro r hr
    rw [hrel₁ r, ← hMM', ← Nat.mul_div_cancel' (hgf r hr), zeta_mul_pow g M' (f' r) hgpos]
  have hf'₀ : f' r₀ = 0 := by
    have : f₁ r₀ = 0 := by
      dsimp only [f₁]
      have h1 : f r₀ + M - f r₀ % M = M * (f r₀ / M + 1) := by
        have hd := Nat.div_add_mod (f r₀) M
        have hle' : f r₀ % M ≤ f r₀ + M := le_trans (Nat.mod_lt _ hM).le (by omega)
        have hs := Nat.sub_add_cancel hle'
        linarith
      rw [h1, Nat.mul_mod_right]
    simp [f', this]
  have hsum_iff : ∀ T ⊆ S, (∑ r ∈ T, zeta M' ^ f' r = 0) ↔ (∑ r ∈ T, zeta M ^ f r = 0) := by
    intro T hT
    have heq : ∑ r ∈ T, zeta M ^ f r = α * ∑ r ∈ T, zeta M' ^ f' r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr => hrel r (hT hr)
    rw [heq, mul_eq_zero]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left hαne⟩
  have hmin' : IsMinVanish M' S f' :=
    ⟨⟨r₀, hr₀⟩, (hsum_iff S (Finset.Subset.refl S)).mpr hmin.2.1,
      fun T hT hne h0 => hmin.2.2 T hT hne ((hsum_iff T hT).mp h0)⟩
  have hnodvd : ∀ p : ℕ, p.Prime → p ∣ M' → ¬ (∀ r ∈ S, p ∣ f' r) := by
    intro p hp hpM' hall
    have hgpM : g * p ∣ M := by
      rcases hpM' with ⟨k, hk⟩
      exact ⟨k, by rw [← hMM', hk, mul_assoc]⟩
    have hgpf : ∀ r ∈ S, g * p ∣ f₁ r := by
      intro r hr
      rcases hall r hr with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← Nat.mul_div_cancel' (hgf r hr)]
      change g * f' r = g * p * k
      rw [hk, mul_assoc]
    have hdvdg : g * p ∣ g := by
      have : ∀ (A : Finset ι), A ⊆ S → g * p ∣ A.fold Nat.gcd M f₁ := fun A => by
        refine Finset.induction_on A (fun _ => hgpM) fun x B _ ih hBS => ?_
        rw [Finset.fold_insert_idem]
        exact Nat.dvd_gcd (hgpf x (hBS (Finset.mem_insert_self x B)))
          (ih (Finset.Subset.trans (Finset.subset_insert x B) hBS))
      exact this S (Finset.Subset.refl S)
    have hle : g * p ≤ g := Nat.le_of_dvd hgpos hdvdg
    have hp1 := hp.one_lt
    nlinarith
  refine ⟨M', f', α, r₀, hM'pos, hα, hr₀, hf'₀, hrel, hmin', hnodvd, ?_⟩
  intro p hp hpM'
  have hnsq : ¬ (p * p ∣ M') := fun hp2 =>
    hnodvd p hp hpM' (minVanish_dvd_of_sq_dvd hM'pos hp hp2 hmin' hr₀ hf'₀)
  refine ⟨hnsq, ?_⟩
  let N : ℕ := M' / p
  have hMN : p * N = M' := Nat.mul_div_cancel' hpM'
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, mul_zero] at hMN; omega
    · exact hpos
  have hpN : ¬ p ∣ N := by
    rintro ⟨k, hk⟩
    exact hnsq ⟨k, by rw [← hMN, hk, mul_assoc]⟩
  have hsumN : ∑ r ∈ S, zeta (p * N) ^ f' r = 0 := hMN.symm ▸ hmin'.2.1
  obtain ⟨cf, bf, hcf, _, hfact, hfib⟩ := mann_coprime_fibers hp hNpos hpN S f' hsumN
  have hα0_ne : (∑ r ∈ S with cf r = 0, zeta N ^ bf r) ≠ 0 := by
    intro h0
    let T : Finset ι := {r ∈ S | cf r = 0}
    have hT0 : ∑ r ∈ T, zeta M' ^ f' r = 0 := by
      have : ∑ r ∈ T, zeta M' ^ f' r = ∑ r ∈ T, zeta p ^ 0 * zeta N ^ bf r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [← hMN, hfact r, (Finset.mem_filter.mp hr).2]
      simpa [T, this] using h0
    have hr₀T : r₀ ∈ T := by
      refine Finset.mem_filter.mpr ⟨hr₀, ?_⟩
      have h1 := hfact r₀
      rw [hf'₀, pow_zero] at h1
      have hcr0 : cf r₀ = 0 := by
        have hpow : (zeta p ^ cf r₀) ^ N = 1 := by
          have := congrArg (· ^ N) h1.symm
          rw [one_pow, mul_pow, ← pow_mul (zeta N),
            (zeta_pow_eq_one_iff hNpos _).mpr (dvd_mul_left N _), mul_one] at this
          exact this
        rw [← pow_mul, zeta_pow_eq_one_iff hp.pos] at hpow
        have hpd : p ∣ cf r₀ := (hp.coprime_iff_not_dvd.mpr hpN).dvd_of_dvd_mul_right hpow
        exact Nat.eq_zero_of_dvd_of_lt hpd (hcf r₀)
      exact hcr0
    have hTS : T = S := hmin'.2.2 T (Finset.filter_subset _ S) ⟨r₀, hr₀T⟩ hT0
    refine hnodvd p hp hpM' fun r hr => ?_
    have hcr : cf r = 0 := by
      rw [← hTS] at hr; exact (Finset.mem_filter.mp hr).2
    have h1 := hfact r
    rw [hcr, pow_zero, one_mul, ← zeta_mul_pow p N (bf r) hp.pos,
      zeta_pow_eq_iff (Nat.mul_pos hp.pos hNpos)] at h1
    have hmod : f' r % p = 0 := by
      have := congrArg (· % p) h1
      rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mul_mod_right] at this
    exact Nat.dvd_of_mod_eq_zero hmod
  have hne_c : ∀ c ∈ Finset.range p, 1 ≤ ({r ∈ S | cf r = c} : Finset ι).card := by
    intro c hc
    refine Finset.card_pos.mpr (Finset.nonempty_of_ne_empty fun he => hα0_ne ?_)
    rw [← hfib c (Finset.mem_range.mp hc), he, Finset.sum_empty]
  calc p = ∑ _c ∈ Finset.range p, 1 := by simp
    _ ≤ ∑ c ∈ Finset.range p, ({r ∈ S | cf r = c} : Finset ι).card := Finset.sum_le_sum hne_c
    _ = ((Finset.range p).biUnion fun c => {r ∈ S | cf r = c}).card := by
        refine (Finset.card_biUnion ?_).symm
        intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    _ = S.card := by
        congr 1; ext r
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨cf r, hcf r, h, rfl⟩⟩

private lemma dvd_six_of_primes_le_three {M : ℕ} (hM : 0 < M)
    (hp : ∀ p : ℕ, p.Prime → p ∣ M → ¬ (p * p ∣ M) ∧ p ≤ 3) : M ∣ 6 := by
  have h2 : M.factorization 2 ≤ 1 := by
    by_contra h
    have h22 : 2 ^ 2 ∣ M := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.ordProj_dvd M 2)
    exact (hp 2 Nat.prime_two (dvd_trans (by norm_num) h22)).1 (by simpa using h22)
  have h3 : M.factorization 3 ≤ 1 := by
    by_contra h
    have h33 : 3 ^ 2 ∣ M := dvd_trans (Nat.pow_dvd_pow 3 (by omega)) (Nat.ordProj_dvd M 3)
    exact (hp 3 Nat.prime_three (dvd_trans (by norm_num) h33)).1 (by simpa using h33)
  rw [← Nat.factorization_le_iff_dvd hM.ne' (by norm_num)]
  intro p
  by_cases hp0 : M.factorization p = 0
  · simp [hp0]
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hp0)
    have hpm : p ∣ M := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hp0)
    have hle := (hp p hpp hpm).2
    have hp2 := hpp.two_le
    interval_cases p
    · have : (6 : ℕ).factorization 2 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
      omega
    · have : (6 : ℕ).factorization 3 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num,
          Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.Prime.factorization_self Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by norm_num)]
      omega

private lemma dvd_thirty_of_primes_le_six {M : ℕ} (hM : 0 < M)
    (hp : ∀ p : ℕ, p.Prime → p ∣ M → ¬ (p * p ∣ M) ∧ p ≤ 6) : M ∣ 30 := by
  by_cases h5 : 5 ∣ M
  · rcases h5 with ⟨N, hN⟩
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN; omega
    have hN5 : ¬ 5 ∣ N := fun ⟨k, hk⟩ =>
      (hp 5 Nat.prime_five ⟨N, hN⟩).1 ⟨k, by rw [hN, hk, mul_assoc]⟩
    have hN6 : N ∣ 6 := by
      refine dvd_six_of_primes_le_three hNpos fun p hpp hpN => ?_
      have hpM : p ∣ M := hN ▸ dvd_mul_of_dvd_right hpN 5
      obtain ⟨hnsq, hle⟩ := hp p hpp hpM
      refine ⟨fun h2 => hnsq (hN ▸ dvd_mul_of_dvd_right h2 5), ?_⟩
      have hp2 := hpp.two_le
      by_contra hgt
      have : p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases this with rfl | rfl | rfl
      · exact (Nat.not_prime_mul (a := 2) (b := 2) (by omega) (by omega)) hpp
      · exact hN5 hpN
      · exact (Nat.not_prime_mul (a := 2) (b := 3) (by omega) (by omega)) hpp
    rw [hN, show (30 : ℕ) = 5 * 6 by norm_num]
    exact Nat.mul_dvd_mul_left 5 hN6
  · refine dvd_trans (dvd_six_of_primes_le_three hM fun p hpp hpM => ?_) (by norm_num)
    obtain ⟨hnsq, hle⟩ := hp p hpp hpM
    refine ⟨hnsq, ?_⟩
    have hp2 := hpp.two_le
    by_contra hgt
    have : p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl
    · exact (Nat.not_prime_mul (a := 2) (b := 2) (by omega) (by omega)) hpp
    · exact h5 hpM
    · exact (Nat.not_prime_mul (a := 2) (b := 3) (by omega) (by omega)) hpp

private lemma minVanish_dvd_two_card {ι : Type*} {M : ℕ} (hM : 0 < M)
    (hM2 : M ∣ 2) {S : Finset ι} {f : ι → ℕ} (hmin : IsMinVanish M S f) : S.card = 2 := by
  classical
  have hpm : ∀ r, zeta M ^ f r = 1 ∨ zeta M ^ f r = -1 := by
    intro r
    have h1 : M = 1 ∨ M = 2 := by
      have := Nat.le_of_dvd (by norm_num) hM2; omega
    rcases h1 with rfl | rfl
    · left; rw [show zeta 1 = 1 by rw [zeta]; simp [Complex.exp_two_pi_mul_I], one_pow]
    · rw [← zeta_pow_mod 2 (f r)]
      have hlt : f r % 2 < 2 := Nat.mod_lt _ (by norm_num)
      interval_cases (f r % 2)
      · left; simp
      · right; simp [zeta_two]
  have hex_pos : ∃ a ∈ S, zeta M ^ f a = 1 := by
    by_contra hall
    have hre : (∑ r ∈ S, zeta M ^ f r).re = -(S.card : ℝ) := by
      have : ∀ r ∈ S, (zeta M ^ f r).re = -1 := fun r hr => by
        rw [(hpm r).resolve_left fun h => hall ⟨r, hr, h⟩]; norm_num
      rw [Complex.re_sum, Finset.sum_congr rfl this]
      simp
    rw [hmin.2.1, Complex.zero_re] at hre
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hmin.1)
    linarith
  have hex_neg : ∃ b ∈ S, zeta M ^ f b = -1 := by
    by_contra hall
    have hre : (∑ r ∈ S, zeta M ^ f r).re = (S.card : ℝ) := by
      have : ∀ r ∈ S, (zeta M ^ f r).re = 1 := fun r hr => by
        rw [(hpm r).resolve_right fun h => hall ⟨r, hr, h⟩]; norm_num
      rw [Complex.re_sum, Finset.sum_congr rfl this]
      simp
    rw [hmin.2.1, Complex.zero_re] at hre
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hmin.1)
    linarith
  rcases hex_pos with ⟨a, haS, ha⟩
  rcases hex_neg with ⟨b, hbS, hb⟩
  have hab : a ≠ b := fun h => by subst h; rw [ha] at hb; norm_num at hb
  have hsub : ({a, b} : Finset ι) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact haS
    · exact (Finset.mem_singleton.mp hx) ▸ hbS
  have hsum : ∑ r ∈ ({a, b} : Finset ι), zeta M ^ f r = 0 := by
    rw [Finset.sum_pair hab, ha, hb, add_neg_cancel]
  have heq := hmin.2.2 {a, b} hsub ⟨a, by simp⟩ hsum
  rw [← heq, Finset.card_pair hab]

private lemma minVanish_dvd_six_card {ι : Type*} {M : ℕ} (hM : 0 < M)
    (hM6 : M ∣ 6) {S : Finset ι} {f : ι → ℕ} (hmin : IsMinVanish M S f) :
    S.card = 2 ∨ S.card = 3 := by
  classical
  by_cases hS2 : S.card = 2
  · exact Or.inl hS2
  by_cases h3 : 3 ∣ M
  · right
    rcases h3 with ⟨N, hN⟩
    have hN2 : N ∣ 2 := by
      rcases hM6 with ⟨k, hk⟩
      exact ⟨k, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) (by rw [← mul_assoc, ← hN, ← hk])⟩
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN; omega
    have h3N : ¬ 3 ∣ N := fun h => by have := Nat.le_of_dvd (by norm_num) hN2; omega
    obtain ⟨cf, bf, hcf, _, hfact, hfib⟩ :=
      mann_coprime_fibers Nat.prime_three hNpos h3N S f (hN ▸ hmin.2.1)
    have hpm : ∀ r, zeta N ^ bf r = 1 ∨ zeta N ^ bf r = -1 := by
      intro r
      have : N = 1 ∨ N = 2 := by have := Nat.le_of_dvd (by norm_num) hN2; omega
      rcases this with rfl | rfl
      · left; rw [show zeta 1 = 1 by rw [zeta]; simp [Complex.exp_two_pi_mul_I], one_pow]
      · rw [← zeta_pow_mod 2 (bf r)]
        have := Nat.mod_lt (bf r) (by norm_num : 0 < 2)
        interval_cases (bf r % 2)
        · left; simp
        · right; simp [zeta_two]
    let Sc : ℕ → Finset ι := fun c => {r ∈ S | cf r = c}
    have hcard_sum : (Sc 0).card + (Sc 1).card + (Sc 2).card = S.card := by
      have hbi : (Finset.range 3).biUnion Sc = S := by
        ext r; simp only [Sc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨cf r, hcf r, h, rfl⟩⟩
      have hdisj : ∀ c₁ ∈ Finset.range 3, ∀ c₂ ∈ Finset.range 3, c₁ ≠ c₂ →
          Disjoint (Sc c₁) (Sc c₂) := fun c₁ _ c₂ _ hne =>
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
      have hc := Finset.card_biUnion hdisj
      rw [hbi] at hc
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hc
      linarith
    have hpure : ∀ c < 3, (∀ r ∈ Sc c, zeta N ^ bf r = 1) ∨
        (∀ r ∈ Sc c, zeta N ^ bf r = -1) := by
      intro c _
      by_contra hboth
      have h1 : ∃ a ∈ Sc c, zeta N ^ bf a = 1 := by
        by_contra hno
        exact hboth (Or.inr fun r hr => (hpm r).resolve_left fun h => hno ⟨r, hr, h⟩)
      have h2 : ∃ b ∈ Sc c, zeta N ^ bf b = -1 := by
        by_contra hno
        exact hboth (Or.inl fun r hr => (hpm r).resolve_right fun h => hno ⟨r, hr, h⟩)
      rcases h1 with ⟨a, ha, ha1⟩
      rcases h2 with ⟨b, hb, hb1⟩
      have hab : a ≠ b := fun h => by subst h; rw [ha1] at hb1; norm_num at hb1
      have hsub : ({a, b} : Finset ι) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (Finset.mem_filter.mp ha).1
        · exact (Finset.mem_singleton.mp hx) ▸ (Finset.mem_filter.mp hb).1
      have hsum : ∑ r ∈ ({a, b} : Finset ι), zeta M ^ f r = 0 := by
        rw [hN, Finset.sum_pair hab, hfact a, hfact b,
          (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, ha1, hb1]
        ring
      have heq := hmin.2.2 {a, b} hsub ⟨a, by simp⟩ hsum
      exact hS2 (by rw [← heq, Finset.card_pair hab])
    have hα0_ne : (∑ r ∈ Sc 0, zeta N ^ bf r) ≠ 0 := by
      intro h0
      have hc0 : ∀ c < 3, (Sc c).card = 0 := by
        intro c hc
        have hfc : ∑ r ∈ Sc c, zeta N ^ bf r = 0 := (hfib c hc).trans h0
        rcases hpure c hc with hp1 | hm1
        · have := congrArg Complex.re hfc
          rw [Complex.re_sum, Finset.sum_congr rfl (fun r hr => show (zeta N ^ bf r).re = 1 by
            rw [hp1 r hr]; simp)] at this
          rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this; exact_mod_cast this
        · have := congrArg Complex.re hfc
          rw [Complex.re_sum, Finset.sum_congr rfl (fun r hr => show (zeta N ^ bf r).re = -1 by
            rw [hm1 r hr]; simp), Finset.sum_const, nsmul_eq_mul, Complex.zero_re] at this
          have h0' : ((Sc c).card : ℝ) = 0 := by linarith
          exact_mod_cast h0'
      have := hmin.1.card_pos
      have := hc0 0 (by norm_num); have := hc0 1 (by norm_num); have := hc0 2 (by norm_num)
      omega
    have hpos_c : ∀ c < 3, 0 < (Sc c).card := by
      intro c hc
      refine Finset.card_pos.mpr (Finset.nonempty_of_ne_empty fun he => hα0_ne ?_)
      dsimp only [Sc] at he; rw [← hfib c hc, he, Finset.sum_empty]
    rcases hpure 0 (by norm_num) with hp0 | hm0
    · have hall : ∀ c < 3, (Sc c).card = (Sc 0).card ∧ ∀ r ∈ Sc c, zeta N ^ bf r = 1 := by
        intro c hc
        have heq := congrArg Complex.re (hfib c hc)
        have h0r : (∑ r ∈ Sc 0, zeta N ^ bf r).re = (Sc 0).card := by
          rw [Complex.re_sum, Finset.sum_congr rfl (fun r hr => show (zeta N ^ bf r).re = 1 by
            rw [hp0 r hr]; simp)]; simp
        rcases hpure c hc with hpc | hmc
        · have hcr : (∑ r ∈ Sc c, zeta N ^ bf r).re = (Sc c).card := by
            rw [Complex.re_sum, Finset.sum_congr rfl (fun r hr => show (zeta N ^ bf r).re = 1 by
              rw [hpc r hr]; simp)]; simp
          rw [h0r, hcr] at heq
          exact ⟨by exact_mod_cast heq, hpc⟩
        · have hcr : (∑ r ∈ Sc c, zeta N ^ bf r).re = -((Sc c).card : ℝ) := by
            rw [Complex.re_sum, Finset.sum_congr rfl fun r hr => show (zeta N ^ bf r).re = -1 by
              rw [hmc r hr]; simp]; simp
          rw [h0r, hcr] at heq
          have : (0 : ℝ) < ((Sc 0).card : ℝ) := Nat.cast_pos.mpr (hpos_c 0 (by norm_num))
          have : (0 : ℝ) ≤ ((Sc c).card : ℝ) := Nat.cast_nonneg _
          linarith
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hpos_c 0 (by norm_num))
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (hpos_c 1 (by norm_num))
      obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (hpos_c 2 (by norm_num))
      have h01 : x₀ ≠ x₁ := fun h => by
        subst h; have := (Finset.mem_filter.mp hx₀).2; have := (Finset.mem_filter.mp hx₁).2; omega
      have h02 : x₀ ≠ x₂ := fun h => by
        subst h; have := (Finset.mem_filter.mp hx₀).2; have := (Finset.mem_filter.mp hx₂).2; omega
      have h12 : x₁ ≠ x₂ := fun h => by
        subst h; have := (Finset.mem_filter.mp hx₁).2; have := (Finset.mem_filter.mp hx₂).2; omega
      let T : Finset ι := {x₀, x₁, x₂}
      have hTS : T ⊆ S := by
        intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp hx₀).1
        · exact (Finset.mem_filter.mp hx₁).1
        · exact (Finset.mem_filter.mp hx₂).1
      have hT0 : ∑ r ∈ T, zeta M ^ f r = 0 := by
        simp only [T, Finset.sum_insert (show x₀ ∉ ({x₁, x₂} : Finset ι) by simp [h01, h02]),
          Finset.sum_pair h12, hN, hfact, (Finset.mem_filter.mp hx₀).2,
          (Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2,
          (hall 0 (by norm_num)).2 x₀ hx₀, (hall 1 (by norm_num)).2 x₁ hx₁,
          (hall 2 (by norm_num)).2 x₂ hx₂, mul_one, pow_zero, pow_one]
        linear_combination zeta_three_sum
      have heq := hmin.2.2 T hTS ⟨x₀, by simp [T]⟩ hT0
      rw [← heq]
      simp [T, h01, h02, h12]
    · have hall : ∀ c < 3, (Sc c).card = (Sc 0).card ∧ ∀ r ∈ Sc c, zeta N ^ bf r = -1 := by
        intro c hc
        have heq := congrArg Complex.re (hfib c hc)
        have h0r : (∑ r ∈ Sc 0, zeta N ^ bf r).re = -((Sc 0).card : ℝ) := by
          rw [Complex.re_sum, Finset.sum_congr rfl (fun r hr => show (zeta N ^ bf r).re = -1 by
            rw [hm0 r hr]; simp)]; simp
        rcases hpure c hc with hpc | hmc
        · have hcr : (∑ r ∈ Sc c, zeta N ^ bf r).re = (Sc c).card := by
            rw [Complex.re_sum, Finset.sum_congr rfl (fun r hr => show (zeta N ^ bf r).re = 1 by
              rw [hpc r hr]; simp)]; simp
          rw [h0r, hcr] at heq
          have : (0 : ℝ) < ((Sc 0).card : ℝ) := Nat.cast_pos.mpr (hpos_c 0 (by norm_num))
          have : (0 : ℝ) ≤ ((Sc c).card : ℝ) := Nat.cast_nonneg _
          linarith
        · have hcr : (∑ r ∈ Sc c, zeta N ^ bf r).re = -((Sc c).card : ℝ) := by
            rw [Complex.re_sum, Finset.sum_congr rfl fun r hr => show (zeta N ^ bf r).re = -1 by
              rw [hmc r hr]; simp]; simp
          rw [h0r, hcr] at heq
          exact ⟨by exact_mod_cast (neg_inj.mp heq), hmc⟩
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hpos_c 0 (by norm_num))
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (hpos_c 1 (by norm_num))
      obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (hpos_c 2 (by norm_num))
      have h01 : x₀ ≠ x₁ := fun h => by
        subst h; have := (Finset.mem_filter.mp hx₀).2; have := (Finset.mem_filter.mp hx₁).2; omega
      have h02 : x₀ ≠ x₂ := fun h => by
        subst h; have := (Finset.mem_filter.mp hx₀).2; have := (Finset.mem_filter.mp hx₂).2; omega
      have h12 : x₁ ≠ x₂ := fun h => by
        subst h; have := (Finset.mem_filter.mp hx₁).2; have := (Finset.mem_filter.mp hx₂).2; omega
      let T : Finset ι := {x₀, x₁, x₂}
      have hTS : T ⊆ S := by
        intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp hx₀).1
        · exact (Finset.mem_filter.mp hx₁).1
        · exact (Finset.mem_filter.mp hx₂).1
      have hT0 : ∑ r ∈ T, zeta M ^ f r = 0 := by
        simp only [T, Finset.sum_insert (show x₀ ∉ ({x₁, x₂} : Finset ι) by simp [h01, h02]),
          Finset.sum_pair h12, hN, hfact, (Finset.mem_filter.mp hx₀).2,
          (Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2,
          (hall 0 (by norm_num)).2 x₀ hx₀, (hall 1 (by norm_num)).2 x₁ hx₁,
          (hall 2 (by norm_num)).2 x₂ hx₂, mul_neg, mul_one, pow_zero, pow_one]
        linear_combination -zeta_three_sum
      have heq := hmin.2.2 T hTS ⟨x₀, by simp [T]⟩ hT0
      rw [← heq]
      simp [T, h01, h02, h12]
  · left
    have hM2 : M ∣ 2 := by
      have hle6 := Nat.le_of_dvd (by norm_num) hM6
      have : M = 1 ∨ M = 2 := by
        by_contra hne
        have : M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> omega
      rcases this with rfl | rfl <;> norm_num
    exact minVanish_dvd_two_card hM hM2 hmin

private lemma minVanish_card_three {ι : Type*} [DecidableEq ι] {M : ℕ} (hM : 0 < M)
    {S : Finset ι} {f : ι → ℕ} (hmin : IsMinVanish M S f) (hc : S.card = 3) :
    ∃ (α : ℂ) (a b c : ι), ‖α‖ = 1 ∧ S = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      zeta M ^ f a = α ∧ zeta M ^ f b = α * zeta 3 ∧ zeta M ^ f c = α * zeta 3 ^ 2 := by
  classical
  obtain ⟨M', f', α, r₀, hM', hα, hr₀, hf'₀, hrel, hmin', hnd, hpr⟩ :=
    minVanish_normalize hM hmin
  have hM6 : M' ∣ 6 := dvd_six_of_primes_le_three hM' fun p hp hd => by
    have h := hpr p hp hd; exact ⟨h.1, by omega⟩
  have hM3 : M' = 3 := by
    have hle := Nat.le_of_dvd (by norm_num) hM6
    have hn2 : ¬ (M' ∣ 2) := fun h2 => by
      have := minVanish_dvd_two_card hM' h2 hmin'; omega
    have hn6 : M' ≠ 6 := by
      intro h6; subst h6
      obtain ⟨cf, bf, hcf, _, hfact, hfib⟩ :=
        mann_coprime_fibers Nat.prime_two (by norm_num : 0 < 3) (by norm_num) S f' hmin'.2.1
      let S0 := {r ∈ S | cf r = 0}
      let S1 := {r ∈ S | cf r = 1}
      have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hun : S0 ∪ S1 = S := by
        ext r; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        have := hcf r; constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; exact if h0 : cf r = 0 then Or.inl ⟨h, h0⟩ else Or.inr ⟨h, by omega⟩
      have hcs : S0.card + S1.card = 3 := by rw [← Finset.card_union_of_disjoint hdisj, hun, hc]
      have heq : ∑ r ∈ S1, zeta 3 ^ bf r = ∑ r ∈ S0, zeta 3 ^ bf r := hfib 1 (by norm_num)
      have hpair_ne : ∀ u v w : ℕ, zeta 3 ^ u + zeta 3 ^ v ≠ zeta 3 ^ w := by
        intro u v w h
        have hwl := Nat.mod_lt w (by norm_num : 0 < 3)
        have h1 : zeta 3 ^ (u + (3 - w % 3)) + zeta 3 ^ (v + (3 - w % 3)) = 1 := by
          calc zeta 3 ^ (u + (3 - w % 3)) + zeta 3 ^ (v + (3 - w % 3))
              = (zeta 3 ^ u + zeta 3 ^ v) * zeta 3 ^ (3 - w % 3) := by
                  rw [add_mul, pow_add, pow_add]
            _ = zeta 3 ^ (w % 3 + (3 - w % 3)) := by rw [h, ← zeta_pow_mod 3 w, pow_add]
            _ = 1 := by
                rw [Nat.add_sub_cancel' hwl.le, (zeta_pow_eq_one_iff (by norm_num) 3).mpr dvd_rfl]
        let a := 2 * ((u + (3 - w % 3)) % 3)
        let b := 2 * ((v + (3 - w % 3)) % 3)
        have h6eq : zeta 6 ^ a + zeta 6 ^ b = 1 := by
          dsimp only [a, b]
          rwa [show (6 : ℕ) = 2 * 3 by norm_num, zeta_mul_pow 2 3 _ (by norm_num),
            zeta_mul_pow 2 3 _ (by norm_num), zeta_pow_mod, zeta_pow_mod]
        rcases mu6_pair_eq_one (by dsimp [a]; omega) (by dsimp [b]; omega) h6eq with
            ⟨ha, _⟩ | ⟨ha, _⟩ <;> (dsimp [a] at ha; omega)
      have h0pos : 0 < S0.card := by
        by_contra h0
        have hS0e : S0 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hr₀0 : cf r₀ = 0 := by
          have hf0 := hfact r₀
          rw [hf'₀, pow_zero] at hf0
          by_contra hc1
          have hc1' : cf r₀ = 1 := by have := hcf r₀; omega
          rw [hc1', pow_one, zeta_two, neg_one_mul] at hf0
          have hpow := congrArg (· ^ 3) hf0
          rw [one_pow, neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, ← pow_mul,
            (zeta_pow_eq_one_iff (by norm_num) _).mpr (dvd_mul_left 3 _), mul_one] at hpow
          norm_num at hpow
        have : r₀ ∈ S0 := Finset.mem_filter.mpr ⟨hr₀, hr₀0⟩
        simp [hS0e] at this
      have h1pos : 0 < S1.card := by
        by_contra h1
        have hS1e : S1 = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hS1e, Finset.union_empty] at hun
        refine hnd 2 Nat.prime_two (by norm_num) fun r hr => ?_
        have hr0 : r ∈ S0 := by rwa [← hun] at hr
        have hcr : cf r = 0 := (Finset.mem_filter.mp hr0).2
        have hf1 := hfact r
        rw [hcr, pow_zero, one_mul, show (2 * 3 : ℕ) = 6 by norm_num,
          show zeta 3 ^ bf r = zeta 6 ^ (2 * bf r) by
            rw [show (6 : ℕ) = 2 * 3 by norm_num, zeta_mul_pow 2 3 (bf r) (by norm_num)],
          zeta_pow_eq_iff (by norm_num)] at hf1
        omega
      rcases (show S0.card = 1 ∨ S0.card = 2 by omega) with h1 | h2
      · rcases Finset.card_eq_one.mp h1 with ⟨w, hw⟩
        rcases Finset.card_eq_two.mp (show S1.card = 2 by omega) with ⟨u, v, huv, hS1⟩
        rw [hw, hS1, Finset.sum_singleton, Finset.sum_pair huv] at heq
        exact hpair_ne (bf u) (bf v) (bf w) heq
      · rcases Finset.card_eq_one.mp (show S1.card = 1 by omega) with ⟨w, hw⟩
        rcases Finset.card_eq_two.mp h2 with ⟨u, v, huv, hS0⟩
        rw [hw, hS0, Finset.sum_singleton, Finset.sum_pair huv] at heq
        exact hpair_ne (bf u) (bf v) (bf w) heq.symm
    have hle6 := Nat.le_of_dvd (by norm_num) hM6
    by_contra hne3
    have : M' = 4 ∨ M' = 5 := by
      rcases (show M' = 1 ∨ M' = 2 ∨ M' = 3 ∨ M' = 4 ∨ M' = 5 ∨ M' = 6 by omega) with
        h | h | h | h | h | h
      · exact (hn2 (by simp [h])).elim
      · exact (hn2 (by simp [h])).elim
      · exact (hne3 h).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (hn6 h).elim
    rcases this with rfl | rfl <;> omega
  subst hM3
  have hsum3 : ∑ r ∈ S, zeta (3 * 1) ^ f' r = 0 := by rw [mul_one]; exact hmin'.2.1
  obtain ⟨cf, bf, hcf, hbf, hfact, hfib⟩ :=
    mann_coprime_fibers Nat.prime_three (by norm_num : 0 < 1) (by norm_num) S f' hsum3
  have hbf0 : ∀ r, bf r = 0 := fun r => by have := hbf r; omega
  let Sc : ℕ → Finset ι := fun c => {r ∈ S | cf r = c}
  have hsum_c : ∀ c < 3, (Sc c).card = (Sc 0).card := by
    intro c hc
    have h := hfib c hc
    simp only [hbf0, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact Nat.cast_injective h
  have htot : (Sc 0).card + (Sc 1).card + (Sc 2).card = 3 := by
    have hbi : (Finset.range 3).biUnion Sc = S := by
      ext r; simp only [Sc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨cf r, hcf r, h, rfl⟩⟩
    have hd : ∀ c₁ ∈ Finset.range 3, ∀ c₂ ∈ Finset.range 3, c₁ ≠ c₂ →
        Disjoint (Sc c₁) (Sc c₂) := fun c₁ _ c₂ _ hne =>
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hcard := Finset.card_biUnion hd
    rw [hbi, hc] at hcard
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcard
    linarith
  have hc0 : (Sc 0).card = 1 := by
    have := hsum_c 1 (by norm_num); have := hsum_c 2 (by norm_num); omega
  rcases Finset.card_eq_one.mp hc0 with ⟨a, ha⟩
  rcases Finset.card_eq_one.mp ((hsum_c 1 (by norm_num)).trans hc0) with ⟨b, hb⟩
  rcases Finset.card_eq_one.mp ((hsum_c 2 (by norm_num)).trans hc0) with ⟨c, hc2⟩
  have ha' : a ∈ S ∧ cf a = 0 := Finset.mem_filter.mp (ha ▸ Finset.mem_singleton_self a)
  have hb' : b ∈ S ∧ cf b = 1 := Finset.mem_filter.mp (hb ▸ Finset.mem_singleton_self b)
  have hc' : c ∈ S ∧ cf c = 2 := Finset.mem_filter.mp (hc2 ▸ Finset.mem_singleton_self c)
  have hab : a ≠ b := fun h => by subst h; omega
  have hac : a ≠ c := fun h => by subst h; omega
  have hbc : b ≠ c := fun h => by subst h; omega
  have hS : S = {a, b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by simp [hc, hab, hac, hbc])).symm
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha'.1
    · exact hb'.1
    · exact hc'.1
  have hval : ∀ r, zeta 3 ^ f' r = zeta 3 ^ cf r := fun r => by
    simpa [hbf0 r] using hfact r
  exact ⟨α, a, b, c, hα, hS, hab, hac, hbc,
    by rw [hrel a ha'.1, hval a, ha'.2, pow_zero, mul_one],
    by rw [hrel b hb'.1, hval b, hb'.2, pow_one],
    by rw [hrel c hc'.1, hval c, hc'.2]⟩

private noncomputable def sporTuple : Fin 6 → ℂ
  | 0 => zeta 5
  | 1 => zeta 5 ^ 2
  | 2 => zeta 5 ^ 3
  | 3 => zeta 5 ^ 4
  | 4 => zeta 6
  | 5 => zeta 6 ^ 5

private lemma sporTuple_sq_sum : ∑ i : Fin 6, sporTuple i ^ 2 = -2 := by
  simp only [Fin.sum_univ_six, sporTuple, ← pow_mul]
  have h54 : zeta 5 ^ 4 = -1 - zeta 5 - zeta 5 ^ 2 - zeta 5 ^ 3 := by
    linear_combination zeta_five_sum
  have h56 : zeta 5 ^ 6 = zeta 5 := by rw [← zeta_pow_mod 5 6]; norm_num
  have h58 : zeta 5 ^ 8 = zeta 5 ^ 3 := by rw [← zeta_pow_mod 5 8]
  have h610 : zeta 6 ^ 10 = -zeta 6 := by
    rw [← zeta_pow_mod 6 10, show (10 % 6 : ℕ) = 3 + 1 by norm_num, pow_add,
      zeta_six_pow_three, pow_one, neg_one_mul]
  rw [h56, h58, h54, h610, zeta_six_sq]
  ring

private lemma sporTuple_cube_sum : ∑ i : Fin 6, sporTuple i ^ 3 = -3 := by
  simp only [Fin.sum_univ_six, sporTuple, ← pow_mul]
  have h56 : zeta 5 ^ 6 = zeta 5 := by rw [← zeta_pow_mod 5 6]; norm_num
  have h59 : zeta 5 ^ 9 = zeta 5 ^ 4 := by rw [← zeta_pow_mod 5 9]
  have h512 : zeta 5 ^ 12 = zeta 5 ^ 2 := by rw [← zeta_pow_mod 5 12]
  have h615 : zeta 6 ^ 15 = -1 := by
    rw [← zeta_pow_mod 6 15]; exact zeta_six_pow_three
  rw [h56, h59, h512, zeta_six_pow_three, h615]
  linear_combination zeta_five_sum

private lemma minVanish_card_six {M : ℕ} (hM : 0 < M) {f : Fin 6 → ℕ}
    (hmin : IsMinVanish M Finset.univ f) :
    ∃ (β : ℂ) (σ : Equiv.Perm (Fin 6)), ‖β‖ = 1 ∧
      ∀ i : Fin 6, zeta M ^ f (σ i) = β * sporTuple i := by
  obtain ⟨M', f', α, _, hM', hα, _, _, hrel, hmin', _, hpr⟩ := minVanish_normalize hM hmin
  have hcard : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
  have hM30 : M' ∣ 30 := dvd_thirty_of_primes_le_six hM' fun p hp hd => by
    have h := hpr p hp hd; exact ⟨h.1, by omega⟩
  have h5 : 5 ∣ M' := by
    by_contra hn5
    have hM6 : M' ∣ 6 := by
      have hcop : Nat.Coprime 5 M' := Nat.prime_five.coprime_iff_not_dvd.mpr hn5
      exact hcop.symm.dvd_of_dvd_mul_left (by simpa using hM30)
    rcases minVanish_dvd_six_card hM' hM6 hmin' with h2 | h3 <;> omega
  rcases h5 with ⟨N, hN⟩
  have hN6 : N ∣ 6 := by
    rcases hM30 with ⟨k, hk⟩
    exact ⟨k, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 5)
      (by rw [← mul_assoc, ← hN, ← hk])⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN; omega
  have h5N : ¬ 5 ∣ N := fun h => by
    have hle6 := Nat.le_of_dvd (by norm_num) hN6
    rcases h with ⟨m, rfl⟩
    have hm1 : m = 1 := by omega
    rw [hm1, mul_one] at hN6; omega
  obtain ⟨cf, bf, hcf, _, hfact, hfib⟩ :=
    mann_coprime_fibers Nat.prime_five hNpos h5N Finset.univ f' (hN ▸ hmin'.2.1)
  let d : ℕ := 6 / N
  have hdN : d * N = 6 := Nat.div_mul_cancel hN6
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | hp
    · rw [h0, zero_mul] at hdN; omega
    · exact hp
  let gf : Fin 6 → ℕ := fun r => d * bf r % 6
  have hto6 : ∀ r, zeta N ^ bf r = zeta 6 ^ gf r := fun r => by
    dsimp only [gf]
    rw [zeta_pow_mod, ← hdN, zeta_mul_pow d N (bf r) hdpos]
  let Sc : Fin 5 → Finset (Fin 6) := fun c => {r ∈ Finset.univ | cf r = c.val}
  have hα0_ne : (∑ r ∈ Sc 0, zeta 6 ^ gf r) ≠ 0 := by
    intro h0
    have hall0 : ∀ c : Fin 5, ∑ r ∈ Sc c, zeta N ^ bf r = 0 := fun c => by
      rw [hfib c.val c.isLt]; simpa [Sc, hto6] using h0
    have hne_some : ∃ c : Fin 5, (Sc c).Nonempty := ⟨⟨cf 0, hcf 0⟩, 0, by simp [Sc]⟩
    rcases hne_some with ⟨c, hcne⟩
    have hSc0 : ∑ r ∈ Sc c, zeta M' ^ f' r = 0 := by
      have : ∑ r ∈ Sc c, zeta M' ^ f' r = zeta 5 ^ c.val * ∑ r ∈ Sc c, zeta N ^ bf r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [hN, hfact r, (Finset.mem_filter.mp hr).2]
      rw [this, hall0 c, mul_zero]
    have hScU : Sc c = Finset.univ := hmin'.2.2 (Sc c) (Finset.subset_univ _) hcne hSc0
    have hminN : IsMinVanish N Finset.univ bf := by
      refine ⟨⟨0, by simp⟩, hScU ▸ hall0 c, fun T hT hTne hT0 => ?_⟩
      refine hmin'.2.2 T hT hTne ?_
      have : ∑ r ∈ T, zeta M' ^ f' r = zeta 5 ^ c.val * ∑ r ∈ T, zeta N ^ bf r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrc : r ∈ Sc c := hScU ▸ Finset.mem_univ r
        rw [hN, hfact r, (Finset.mem_filter.mp hrc).2]
      rw [this, hT0, mul_zero]
    rcases minVanish_dvd_six_card hNpos hN6 hminN with h2 | h3 <;> omega
  have hpos_c : ∀ c : Fin 5, 1 ≤ (Sc c).card := by
    intro c
    refine Finset.card_pos.mpr (Finset.nonempty_of_ne_empty fun he => hα0_ne ?_)
    have h := hfib c.val c.isLt
    simp_rw [hto6] at h
    change (∑ r ∈ Sc c, zeta 6 ^ gf r) = ∑ r ∈ Sc 0, zeta 6 ^ gf r at h
    rw [← h, he, Finset.sum_empty]
  have hsum_card : (Sc 0).card + (Sc 1).card + (Sc 2).card + (Sc 3).card + (Sc 4).card = 6 := by
    have hbi : Finset.univ.biUnion Sc = Finset.univ := by
      ext r; simp only [Sc, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨⟨cf r, hcf r⟩, rfl⟩⟩
    have hd : ∀ c₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ c₂ ∈ (Finset.univ : Finset (Fin 5)),
        c₁ ≠ c₂ → Disjoint (Sc c₁) (Sc c₂) := fun c₁ _ c₂ _ hne =>
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))
    have hc := Finset.card_biUnion hd
    rw [hbi, hcard, Fin.sum_univ_five] at hc; exact hc.symm
  have hex2 : ∃ c₀ : Fin 5, (Sc c₀).card = 2 ∧ ∀ c : Fin 5, c ≠ c₀ → (Sc c).card = 1 := by
    have h0 := hpos_c 0; have h1 := hpos_c 1; have h2 := hpos_c 2
    have h3 := hpos_c 3; have h4 := hpos_c 4
    have hlt2 : ∀ a b d e : ℕ, 0 < a → 0 < b → 0 < d → 0 < e →
        2 + a + b + d + e = 6 → a = 1 ∧ b = 1 ∧ d = 1 ∧ e = 1 := by omega
    by_cases e0 : (Sc 0).card = 2
    · obtain ⟨a1, a2, a3, a4⟩ := hlt2 _ _ _ _ h1 h2 h3 h4 (by omega)
      exact ⟨0, e0, fun c hc => by fin_cases c <;> first | exact (hc rfl).elim | assumption⟩
    · by_cases e1 : (Sc 1).card = 2
      · obtain ⟨a0, a2, a3, a4⟩ := hlt2 _ _ _ _ h0 h2 h3 h4 (by omega)
        exact ⟨1, e1, fun c hc => by fin_cases c <;> first | exact (hc rfl).elim | assumption⟩
      · by_cases e2 : (Sc 2).card = 2
        · obtain ⟨a0, a1, a3, a4⟩ := hlt2 _ _ _ _ h0 h1 h3 h4 (by omega)
          exact ⟨2, e2, fun c hc => by fin_cases c <;> first | exact (hc rfl).elim | assumption⟩
        · by_cases e3 : (Sc 3).card = 2
          · obtain ⟨a0, a1, a2, a4⟩ := hlt2 _ _ _ _ h0 h1 h2 h4 (by omega)
            exact ⟨3, e3, fun c hc => by fin_cases c <;> first | exact (hc rfl).elim | assumption⟩
          · have e4 : (Sc 4).card = 2 := by omega
            obtain ⟨a0, a1, a2, a3⟩ := hlt2 _ _ _ _ h0 h1 h2 h3 (by omega)
            exact ⟨4, e4, fun c hc => by fin_cases c <;> first | exact (hc rfl).elim | assumption⟩
  rcases hex2 with ⟨c₀, hc₀2, hc1⟩
  let cs : Fin 4 → Fin 5 := fun k => c₀ + ⟨k.val + 1, by omega⟩
  have hcs_ne : ∀ k : Fin 4, cs k ≠ c₀ := by
    intro k h
    have : (⟨k.val + 1, by omega⟩ : Fin 5) = 0 := add_left_cancel (h.trans (add_zero c₀).symm)
    have := congrArg Fin.val this; dsimp at this; omega
  have hcs_inj : Function.Injective cs := fun k₁ k₂ h => by
    have := congrArg Fin.val (add_left_cancel h); dsimp at this; exact Fin.ext (by omega)
  have hsing : ∀ k : Fin 4, ∃ r : Fin 6, Sc (cs k) = {r} := fun k =>
    Finset.card_eq_one.mp (hc1 (cs k) (hcs_ne k))
  choose rs hrs using hsing
  rcases Finset.card_eq_two.mp hc₀2 with ⟨p₁, p₂, hp12, hp12_eq⟩
  let g₀ : ℕ := gf (rs 0)
  have hfib6 : ∀ c : Fin 5, (∑ r ∈ Sc c, zeta 6 ^ gf r) = zeta 6 ^ g₀ := by
    intro c
    have h1 := hfib c.val c.isLt
    have h2 := hfib (cs 0).val (cs 0).isLt
    simp_rw [hto6] at h1 h2
    change (∑ r ∈ Sc c, zeta 6 ^ gf r) = _ at h1
    change (∑ r ∈ Sc (cs 0), zeta 6 ^ gf r) = _ at h2
    rw [hrs 0, Finset.sum_singleton] at h2
    exact h1.trans h2.symm
  have hrs_val : ∀ k : Fin 4, zeta 6 ^ gf (rs k) = zeta 6 ^ g₀ := fun k => by
    have := hfib6 (cs k); rwa [hrs k, Finset.sum_singleton] at this
  have hpair6 : zeta 6 ^ gf p₁ + zeta 6 ^ gf p₂ = zeta 6 ^ g₀ := by
    have := hfib6 c₀; rwa [hp12_eq, Finset.sum_pair hp12] at this
  let a₁ : ℕ := (gf p₁ + 6 - g₀) % 6
  let a₂ : ℕ := (gf p₂ + 6 - g₀) % 6
  have hg₀_lt : g₀ < 6 := Nat.mod_lt _ (by norm_num)
  have hmul6 : ∀ x : ℕ, zeta 6 ^ g₀ * zeta 6 ^ ((x + 6 - g₀) % 6) = zeta 6 ^ x := fun x => by
    rw [zeta_pow_mod 6 (x + 6 - g₀), ← pow_add, show g₀ + (x + 6 - g₀) = x + 6 by omega,
      pow_add, (zeta_pow_eq_one_iff (by norm_num) 6).mpr dvd_rfl, mul_one]
  have ha12_one : zeta 6 ^ a₁ + zeta 6 ^ a₂ = 1 := by
    have hne : zeta 6 ^ g₀ ≠ 0 := pow_ne_zero _ (by
      intro h; have := zeta_norm 6; simp [h] at this)
    refine mul_left_cancel₀ hne ?_
    rw [mul_add, hmul6, hmul6, mul_one, hpair6]
  have ha12 := mu6_pair_eq_one (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) ha12_one
  let q₁ : Fin 6 := if a₁ = 1 then p₁ else p₂
  let q₂ : Fin 6 := if a₁ = 1 then p₂ else p₁
  have hq12 : q₁ ≠ q₂ ∧ q₁ ∈ Sc c₀ ∧ q₂ ∈ Sc c₀ ∧
      zeta 6 ^ gf q₁ = zeta 6 ^ g₀ * zeta 6 ∧
      zeta 6 ^ gf q₂ = zeta 6 ^ g₀ * zeta 6 ^ 5 := by
    rcases ha12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hq1e : q₁ = p₁ := if_pos h1
      have hq2e : q₂ = p₂ := if_pos h1
      rw [hq1e, hq2e]
      exact ⟨hp12, hp12_eq ▸ Finset.mem_insert_self _ _, hp12_eq ▸ by simp,
        by rw [← hmul6 (gf p₁)]; change _ = _ at h1; rw [h1, pow_one],
        by rw [← hmul6 (gf p₂)]; change _ = _ at h2; rw [h2]⟩
    · have h1' : a₁ ≠ 1 := by omega
      have hq1e : q₁ = p₂ := if_neg h1'
      have hq2e : q₂ = p₁ := if_neg h1'
      rw [hq1e, hq2e]
      exact ⟨hp12.symm, hp12_eq ▸ by simp, hp12_eq ▸ Finset.mem_insert_self _ _,
        by rw [← hmul6 (gf p₂)]; change _ = _ at h2; rw [h2, pow_one],
        by rw [← hmul6 (gf p₁)]; change _ = _ at h1; rw [h1]⟩
  let fn : Fin 6 → Fin 6
    | 0 => rs 0
    | 1 => rs 1
    | 2 => rs 2
    | 3 => rs 3
    | 4 => q₁
    | 5 => q₂
  have hcf_rs : ∀ k : Fin 4, cf (rs k) = (cs k).val := fun k => by
    have hmem : rs k ∈ Sc (cs k) := by rw [hrs k]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hmem).2
  have hcf_q1 : cf q₁ = c₀.val := (Finset.mem_filter.mp hq12.2.1).2
  have hcf_q2 : cf q₂ = c₀.val := (Finset.mem_filter.mp hq12.2.2.1).2
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    have hneq_rs_q : ∀ (k : Fin 4) (q : Fin 6), cf q = c₀.val → rs k ≠ q := fun k q hq h =>
      hcs_ne k (Fin.ext (by rw [← hcf_rs k, h, hq]))
    have hrs_inj : Function.Injective rs := fun k₁ k₂ h =>
      hcs_inj (Fin.ext (by rw [← hcf_rs k₁, h, hcf_rs k₂]))
    fin_cases i <;> fin_cases j <;> dsimp [fn] at hij <;> first
      | rfl
      | (have := congrArg Fin.val (hrs_inj hij); dsimp at this; omega)
      | exact (hneq_rs_q _ _ hcf_q1 hij).elim
      | exact (hneq_rs_q _ _ hcf_q2 hij).elim
      | exact (hneq_rs_q _ _ hcf_q1 hij.symm).elim
      | exact (hneq_rs_q _ _ hcf_q2 hij.symm).elim
      | exact (hq12.1 hij).elim
      | exact (hq12.1 hij.symm).elim
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective fn ((Finite.injective_iff_bijective).mp hfn_inj)
  let β : ℂ := α * zeta 5 ^ c₀.val * zeta 6 ^ g₀
  have hβ : ‖β‖ = 1 := by simp [β, hα, norm_pow, zeta_norm]
  have hcs_pow : ∀ k : Fin 4, zeta 5 ^ (cs k).val = zeta 5 ^ c₀.val * zeta 5 ^ (k.val + 1) := by
    intro k
    have : (cs k).val = (c₀.val + (k.val + 1)) % 5 := rfl
    rw [this, zeta_pow_mod, pow_add]
  refine ⟨β, σ, hβ, fun i => ?_⟩
  have hstep : ∀ r, zeta M ^ f r = α * (zeta 5 ^ cf r * zeta 6 ^ gf r) := fun r => by
    rw [hrel r (Finset.mem_univ r), hN, hfact r, hto6 r]
  fin_cases i <;> simp only [σ, Equiv.ofBijective_apply, fn, sporTuple, hstep]
  · rw [hcf_rs 0, hcs_pow 0, hrs_val 0]; dsimp [β]; ring
  · rw [hcf_rs 1, hcs_pow 1, hrs_val 1]; dsimp [β]; ring
  · rw [hcf_rs 2, hcs_pow 2, hrs_val 2]; dsimp [β]; ring
  · rw [hcf_rs 3, hcs_pow 3, hrs_val 3]; dsimp [β]; ring
  · rw [hcf_q1, hq12.2.2.2.1]; dsimp [β]; ring
  · rw [hcf_q2, hq12.2.2.2.2]; dsimp [β]; ring

private lemma exists_minVanish_subset {ι : Type*} {M : ℕ} {S : Finset ι} {f : ι → ℕ}
    (hne : S.Nonempty) (h0 : ∑ r ∈ S, zeta M ^ f r = 0) :
    ∃ T ⊆ S, IsMinVanish M T f := by
  classical
  have : ∀ k : ℕ, ∀ A : Finset ι, A.card = k → A.Nonempty →
      (∑ r ∈ A, zeta M ^ f r = 0) → ∃ T ⊆ A, IsMinVanish M T f := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hcard hAne hA0
      by_cases hmin : IsMinVanish M A f
      · exact ⟨A, Finset.Subset.refl A, hmin⟩
      · have hex : ∃ B : Finset ι, B ⊆ A ∧ B.Nonempty ∧
            (∑ r ∈ B, zeta M ^ f r = 0) ∧ B ≠ A := by
          by_contra hno
          exact hmin ⟨hAne, hA0, fun B hBA hBne hB0 => by
            by_contra hne'; exact hno ⟨B, hBA, hBne, hB0, hne'⟩⟩
        rcases hex with ⟨B, hBA, hBne, hB0, hBneA⟩
        have hlt : B.card < k := hcard ▸ Finset.card_lt_card (lt_of_le_of_ne hBA hBneA)
        rcases ih B.card hlt B rfl hBne hB0 with ⟨T, hTB, hTmin⟩
        exact ⟨T, Finset.Subset.trans hTB hBA, hTmin⟩
  exact this S.card S rfl hne h0

private lemma mann_six {M : ℕ} (hM : 0 < M) (f : Fin 6 → ℕ)
    (h0 : ∑ r : Fin 6, zeta M ^ f r = 0) :
    (∃ a b : Fin 6, a ≠ b ∧ zeta M ^ f a + zeta M ^ f b = 0) ∨
    (∃ (α₁ α₂ : ℂ) (σ : Equiv.Perm (Fin 6)), ‖α₁‖ = 1 ∧ ‖α₂‖ = 1 ∧
      zeta M ^ f (σ 0) = α₁ ∧ zeta M ^ f (σ 1) = α₁ * zeta 3 ∧
      zeta M ^ f (σ 2) = α₁ * zeta 3 ^ 2 ∧
      zeta M ^ f (σ 3) = α₂ ∧ zeta M ^ f (σ 4) = α₂ * zeta 3 ∧
      zeta M ^ f (σ 5) = α₂ * zeta 3 ^ 2) ∨
    (∃ (β : ℂ) (σ : Equiv.Perm (Fin 6)), ‖β‖ = 1 ∧
      ∀ i : Fin 6, zeta M ^ f (σ i) = β * sporTuple i) := by
  have hno1 : ∀ T : Finset (Fin 6), IsMinVanish M T f → T.card ≠ 1 := by
    intro T hT hc1
    rcases Finset.card_eq_one.mp hc1 with ⟨a, ha⟩
    have hs := hT.2.1
    rw [ha, Finset.sum_singleton] at hs
    have := zeta_norm M
    have hn : ‖zeta M ^ f a‖ = 1 := by simp [norm_pow, this]
    simp [hs] at hn
  have hno4 : ∀ T : Finset (Fin 6), IsMinVanish M T f → T.card ≠ 4 := by
    intro T hT hc4
    obtain ⟨M', f', _, _, hM', _, _, _, _, hmin', _, hpr⟩ := minVanish_normalize hM hT
    have hM6 : M' ∣ 6 := dvd_six_of_primes_le_three hM' fun p hp hd => by
      have h := hpr p hp hd
      refine ⟨h.1, ?_⟩
      have hp2 := hp.two_le
      by_contra hgt
      have : p = 4 := by omega
      subst this; exact (Nat.not_prime_mul (a := 2) (b := 2) (by omega) (by omega)) hp
    rcases minVanish_dvd_six_card hM' hM6 hmin' with h2 | h3 <;> omega
  obtain ⟨T, _, hTmin⟩ := exists_minVanish_subset (Finset.univ_nonempty) h0
  have hTle : T.card ≤ 6 := le_trans (Finset.card_le_univ T) (by simp)
  have hTpos : 0 < T.card := hTmin.1.card_pos
  have hT1 := hno1 T hTmin
  have hT4 := hno4 T hTmin
  have hcompl_sum : ∑ r ∈ Tᶜ, zeta M ^ f r = 0 := by
    have := Finset.sum_add_sum_compl T (fun r => zeta M ^ f r)
    rw [hTmin.2.1, zero_add, h0] at this; exact this
  have hT5 : T.card ≠ 5 := by
    intro hc5
    have hcc : Tᶜ.card = 1 := by
      have := Finset.card_add_card_compl T; rw [hc5, Fintype.card_fin] at this; omega
    rcases Finset.card_eq_one.mp hcc with ⟨a, ha⟩
    rw [ha, Finset.sum_singleton] at hcompl_sum
    have hn : ‖zeta M ^ f a‖ = 1 := by simp [norm_pow, zeta_norm]
    simp [hcompl_sum] at hn
  have hcases : T.card = 2 ∨ T.card = 3 ∨ T.card = 6 := by omega
  rcases hcases with hc2 | hc3 | hc6
  · left
    rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, rfl⟩
    refine ⟨a, b, hab, ?_⟩
    simpa [Finset.sum_pair hab] using hTmin.2.1
  · have hcc3 : Tᶜ.card = 3 := by
      have := Finset.card_add_card_compl T; rw [hc3, Fintype.card_fin] at this; omega
    by_cases hminC : IsMinVanish M Tᶜ f
    · right; left
      obtain ⟨α₁, a, b, c, hα₁, hT, hab, hac, hbc, ha, hb, hc⟩ :=
        minVanish_card_three hM hTmin hc3
      obtain ⟨α₂, d, e, g, hα₂, hTc, hde, hdg, heg, hd, he, hg⟩ :=
        minVanish_card_three hM hminC hcc3
      have hdisj : Disjoint T Tᶜ := disjoint_compl_right
      let fn : Fin 6 → Fin 6
        | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => g
      have hinj : Function.Injective fn := by
        have hmemT : a ∈ T ∧ b ∈ T ∧ c ∈ T := by rw [hT]; simp
        have hmemC : d ∈ Tᶜ ∧ e ∈ Tᶜ ∧ g ∈ Tᶜ := by rw [hTc]; simp
        have hneTC : ∀ x ∈ T, ∀ y ∈ Tᶜ, x ≠ y := fun x hx y hy h =>
          Finset.disjoint_left.mp hdisj hx (h ▸ hy)
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp [fn] at hij <;> first
          | rfl
          | exact absurd hij hab | exact absurd hij.symm hab
          | exact absurd hij hac | exact absurd hij.symm hac
          | exact absurd hij hbc | exact absurd hij.symm hbc
          | exact absurd hij hde | exact absurd hij.symm hde
          | exact absurd hij hdg | exact absurd hij.symm hdg
          | exact absurd hij heg | exact absurd hij.symm heg
          | exact (hneTC _ hmemT.1 _ hmemC.1 hij).elim
          | exact (hneTC _ hmemT.1 _ hmemC.2.1 hij).elim
          | exact (hneTC _ hmemT.1 _ hmemC.2.2 hij).elim
          | exact (hneTC _ hmemT.2.1 _ hmemC.1 hij).elim
          | exact (hneTC _ hmemT.2.1 _ hmemC.2.1 hij).elim
          | exact (hneTC _ hmemT.2.1 _ hmemC.2.2 hij).elim
          | exact (hneTC _ hmemT.2.2 _ hmemC.1 hij).elim
          | exact (hneTC _ hmemT.2.2 _ hmemC.2.1 hij).elim
          | exact (hneTC _ hmemT.2.2 _ hmemC.2.2 hij).elim
          | exact (hneTC _ hmemT.1 _ hmemC.1 hij.symm).elim
          | exact (hneTC _ hmemT.1 _ hmemC.2.1 hij.symm).elim
          | exact (hneTC _ hmemT.1 _ hmemC.2.2 hij.symm).elim
          | exact (hneTC _ hmemT.2.1 _ hmemC.1 hij.symm).elim
          | exact (hneTC _ hmemT.2.1 _ hmemC.2.1 hij.symm).elim
          | exact (hneTC _ hmemT.2.1 _ hmemC.2.2 hij.symm).elim
          | exact (hneTC _ hmemT.2.2 _ hmemC.1 hij.symm).elim
          | exact (hneTC _ hmemT.2.2 _ hmemC.2.1 hij.symm).elim
          | exact (hneTC _ hmemT.2.2 _ hmemC.2.2 hij.symm).elim
      let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hinj)
      exact ⟨α₁, α₂, σ, hα₁, hα₂, ha, hb, hc, hd, he, hg⟩
    · left
      obtain ⟨U, hUTc, hUmin⟩ :=
        exists_minVanish_subset (Finset.card_pos.mp (by omega)) hcompl_sum
      have hUlt : U.card < 3 := by
        have hne : U ≠ Tᶜ := fun h => hminC (h ▸ hUmin)
        exact hcc3 ▸ Finset.card_lt_card (lt_of_le_of_ne hUTc hne)
      have hUpos := hUmin.1.card_pos
      have hU1 := hno1 U hUmin
      have hU2 : U.card = 2 := by omega
      rcases Finset.card_eq_two.mp hU2 with ⟨a, b, hab, rfl⟩
      exact ⟨a, b, hab, by simpa [Finset.sum_pair hab] using hUmin.2.1⟩
  · right; right
    have hTU : T = Finset.univ := Finset.eq_univ_of_card T (by simp [hc6])
    exact minVanish_card_six hM (hTU ▸ hTmin)

private def IsSinThreeZeroClass (n : ℕ) (q : Fin 3 → ℕ) : Prop :=
  (∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 2 * q a % n = 0 ∧
    ((q b + q c) % n = 0 ∨ 2 * ((q b + n - q c) % n) = n)) ∨
  (3 ∣ n ∧ ((q 1 = (q 0 + n / 3) % n ∧ q 2 = (q 0 + 2 * (n / 3)) % n) ∨
    (q 1 = (q 0 + 2 * (n / 3)) % n ∧ q 2 = (q 0 + n / 3) % n))) ∨
  (6 ∣ n ∧ ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ((q b = (q a + n / 3) % n ∧ q c = (n / 2 + n - q a + n / 3) % n) ∨
     (q b = (q a + 2 * (n / 3)) % n ∧ q c = (n / 2 + n - q a + 2 * (n / 3)) % n))) ∨
  (12 ∣ n ∧ ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ((q b = 9 * (n / 12) ∧ (q a = n / 12 ∨ q a = 5 * (n / 12)) ∧
      (q c = n / 12 ∨ q c = 5 * (n / 12))) ∨
     (q b = 3 * (n / 12) ∧ (q a = 7 * (n / 12) ∨ q a = 11 * (n / 12)) ∧
      (q c = 7 * (n / 12) ∨ q c = 11 * (n / 12))))) ∨
  (60 ∣ n ∧ ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (((q a = 3 * (n / 60) ∨ q a = 27 * (n / 60)) ∧
      (q b = 39 * (n / 60) ∨ q b = 51 * (n / 60)) ∧
      (q c = 5 * (n / 60) ∨ q c = 25 * (n / 60))) ∨
     ((q a = 33 * (n / 60) ∨ q a = 57 * (n / 60)) ∧
      (q b = 9 * (n / 60) ∨ q b = 21 * (n / 60)) ∧
      (q c = 35 * (n / 60) ∨ q c = 55 * (n / 60)))))

private lemma mod_lt4 {m x : ℕ} (hx : x < 4 * m) :
    x % m = if x < m then x else if x < 2 * m then x - m
      else if x < 3 * m then x - 2 * m else x - 3 * m := by
  split_ifs with h1 h2 h3
  · exact Nat.mod_eq_of_lt h1
  · conv_lhs => rw [show x = (x - m) + m by omega]
    rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  · conv_lhs => rw [show x = (x - 2 * m) + m * 2 by omega]
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  · conv_lhs => rw [show x = (x - 3 * m) + m * 3 by omega]
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)

private lemma mod_eq_lin {m a b : ℕ} (ha : a < 4 * m) (hb : b < 4 * m) :
    a % m = b % m ↔ a = b ∨ a + m = b ∨ a + 2 * m = b ∨ a + 3 * m = b ∨
      b + m = a ∨ b + 2 * m = a ∨ b + 3 * m = a := by
  rw [mod_lt4 ha, mod_lt4 hb]
  split_ifs <;> omega

private lemma step3_inv {n a b : ℕ} (h3 : 3 ∣ n) (h : b % (2 * n) = (a + 2 * (n / 3)) % (2 * n)) :
    a % (2 * n) = (b + 4 * (n / 3)) % (2 * n) := by
  calc a % (2 * n) = (a + 2 * n) % (2 * n) := (Nat.add_mod_right _ _).symm
    _ = ((a + 2 * (n / 3)) % (2 * n) + 4 * (n / 3) % (2 * n)) % (2 * n) := by
        rw [← Nat.add_mod, show a + 2 * (n / 3) + 4 * (n / 3) = a + 2 * n by omega]
    _ = (b + 4 * (n / 3)) % (2 * n) := by rw [← h, ← Nat.add_mod]

private lemma step3_inv2 {n a b : ℕ} (h3 : 3 ∣ n) (h : b % (2 * n) = (a + 4 * (n / 3)) % (2 * n)) :
    a % (2 * n) = (b + 2 * (n / 3)) % (2 * n) := by
  calc a % (2 * n) = (a + 2 * n) % (2 * n) := (Nat.add_mod_right _ _).symm
    _ = ((a + 4 * (n / 3)) % (2 * n) + 2 * (n / 3) % (2 * n)) % (2 * n) := by
        rw [← Nat.add_mod, show a + 4 * (n / 3) + 2 * (n / 3) = a + 2 * n by omega]
    _ = (b + 2 * (n / 3)) % (2 * n) := by rw [← h, ← Nat.add_mod]

private lemma step3_diff {n a b c : ℕ}
    (hb : b % (2 * n) = (a + 2 * (n / 3)) % (2 * n))
    (hc : c % (2 * n) = (a + 4 * (n / 3)) % (2 * n)) :
    c % (2 * n) = (b + 2 * (n / 3)) % (2 * n) := by
  calc c % (2 * n) = ((a + 2 * (n / 3)) % (2 * n) + 2 * (n / 3) % (2 * n)) % (2 * n) := by
        rw [← Nat.add_mod, show a + 2 * (n / 3) + 2 * (n / 3) = a + 4 * (n / 3) by omega, hc]
    _ = (b + 2 * (n / 3)) % (2 * n) := by rw [← hb, ← Nat.add_mod]

private lemma step3_tri {n a b c : ℕ} (hn : 0 < n) (h3 : 3 ∣ n)
    (hab : b % (2 * n) = (a + 2 * (n / 3)) % (2 * n) ∨ b % (2 * n) = (a + 4 * (n / 3)) % (2 * n))
    (hac : c % (2 * n) = (a + 2 * (n / 3)) % (2 * n) ∨ c % (2 * n) = (a + 4 * (n / 3)) % (2 * n))
    (hbc : c % (2 * n) = (b + 2 * (n / 3)) % (2 * n) ∨ c % (2 * n) = (b + 4 * (n / 3)) % (2 * n)) :
    (b % (2 * n) = (a + 2 * (n / 3)) % (2 * n) ∧ c % (2 * n) = (a + 4 * (n / 3)) % (2 * n)) ∨
    (b % (2 * n) = (a + 4 * (n / 3)) % (2 * n) ∧ c % (2 * n) = (a + 2 * (n / 3)) % (2 * n)) := by
  have hne : ∀ u v : ℕ, u % (2 * n) = v % (2 * n) →
      ¬ (u % (2 * n) = (v + 2 * (n / 3)) % (2 * n) ∨
         u % (2 * n) = (v + 4 * (n / 3)) % (2 * n)) := by
    intro u v he h
    have hv := Nat.mod_lt v (show 0 < 2 * n by omega)
    let r : ℕ := v % (2 * n)
    have hr : r < 2 * n := Nat.mod_lt v (by omega)
    have hne' : ∀ d : ℕ, 0 < d → d < 2 * n → r ≠ (r + d) % (2 * n) := fun d hd0 hdl e => by
      have e' : r % (2 * n) = (r + d) % (2 * n) := (Nat.mod_eq_of_lt hr).trans e
      rw [mod_eq_lin (by omega) (by omega)] at e'; omega
    rcases h with h | h
    · rw [he, ← Nat.mod_add_mod] at h
      exact hne' (2 * (n / 3)) (by omega) (by omega) h
    · rw [he, ← Nat.mod_add_mod] at h
      exact hne' (4 * (n / 3)) (by omega) (by omega) h
  rcases hab with h1 | h1 <;> rcases hac with h2 | h2
  · exact (hne c b (h2.trans h1.symm) hbc).elim
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact (hne c b (h2.trans h1.symm) hbc).elim

private lemma b3_self {n q : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) (hq : q < n)
    (h : (n + 2 * n - 2 * q) % (2 * n) = (2 * q + 2 * (n / 3)) % (2 * n) ∨
         (n + 2 * n - 2 * q) % (2 * n) = (2 * q + 4 * (n / 3)) % (2 * n)) :
    12 ∣ n ∧ ((q = n / 12 ∨ q = 5 * (n / 12)) ∨ (q = 7 * (n / 12) ∨ q = 11 * (n / 12))) := by
  let m : ℕ := n / 3
  have hm : n = 3 * m := by dsimp only [m]; omega
  have hlin : 4 * q = m ∨ 4 * q = 5 * m ∨ 4 * q = 7 * m ∨ 4 * q = 11 * m := by
    clear h3
    rcases h with e | e <;>
      (change _ = (2 * q + _ * m) % (2 * n) at e
       rw [hm] at hq e; rw [mod_eq_lin (by omega) (by omega)] at e; omega)
  clear h h3
  let d : ℕ := m / 4
  have hd : m = 4 * d := by dsimp only [d]; omega
  have hd12 : n / 12 = d := by omega
  exact ⟨by omega, by rw [hd12]; rw [hd] at hlin; omega⟩

private lemma b3_pos1 {d qb r a b : ℕ} (hqb : qb < 12 * d)
    (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) (ha : a = (r + 4) % 12) (hb : b = (r + 8) % 12)
    (h : 2 * qb % (2 * (12 * d)) = (2 * (r * d) + 2 * (4 * d)) % (2 * (12 * d)) ∨
         2 * qb % (2 * (12 * d)) = (2 * (r * d) + 4 * (4 * d)) % (2 * (12 * d))) :
    qb = a * d ∨ qb = b * d := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    (norm_num at ha hb; subst ha hb
     rcases h with e | e
     · left; rw [mod_eq_lin (by omega) (by omega)] at e; omega
     · right; rw [mod_eq_lin (by omega) (by omega)] at e; omega)

private lemma b3_neg1 {d qb r a b : ℕ} (hqb : qb < 12 * d)
    (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) (ha : a = (14 - r) % 12) (hb : b = (22 - r) % 12)
    (h : (12 * d + 2 * (12 * d) - 2 * qb) % (2 * (12 * d)) =
           (2 * (r * d) + 2 * (4 * d)) % (2 * (12 * d)) ∨
         (12 * d + 2 * (12 * d) - 2 * qb) % (2 * (12 * d)) =
           (2 * (r * d) + 4 * (4 * d)) % (2 * (12 * d))) :
    qb = a * d ∨ qb = b * d := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    (norm_num at ha hb; subst ha hb
     rcases h with e | e
     · left; rw [mod_eq_lin (by omega) (by omega)] at e; omega
     · right; rw [mod_eq_lin (by omega) (by omega)] at e; omega)

private lemma b3_arith {n qa qb qc : ℕ} (hn : 0 < n) (h3 : 3 ∣ n)
    (hqa : qa < n) (hqb : qb < n) (hqc : qc < n)
    (ha : (n + 2 * n - 2 * qa) % (2 * n) = (2 * qa + 2 * (n / 3)) % (2 * n) ∨
          (n + 2 * n - 2 * qa) % (2 * n) = (2 * qa + 4 * (n / 3)) % (2 * n))
    (hc : (n + 2 * n - 2 * qc) % (2 * n) = (2 * qc + 2 * (n / 3)) % (2 * n) ∨
          (n + 2 * n - 2 * qc) % (2 * n) = (2 * qc + 4 * (n / 3)) % (2 * n))
    (hb : (2 * qb % (2 * n) = (2 * qa + 2 * (n / 3)) % (2 * n) ∨
           2 * qb % (2 * n) = (2 * qa + 4 * (n / 3)) % (2 * n)) ∧
          (2 * qb % (2 * n) = (n + 2 * n - 2 * qa + 2 * (n / 3)) % (2 * n) ∨
           2 * qb % (2 * n) = (n + 2 * n - 2 * qa + 4 * (n / 3)) % (2 * n)) ∧
          ((n + 2 * n - 2 * qb) % (2 * n) = (2 * qc + 2 * (n / 3)) % (2 * n) ∨
           (n + 2 * n - 2 * qb) % (2 * n) = (2 * qc + 4 * (n / 3)) % (2 * n))) :
    12 ∣ n ∧
      ((qb = 9 * (n / 12) ∧ (qa = n / 12 ∨ qa = 5 * (n / 12)) ∧
        (qc = n / 12 ∨ qc = 5 * (n / 12))) ∨
       (qb = 3 * (n / 12) ∧ (qa = 7 * (n / 12) ∨ qa = 11 * (n / 12)) ∧
        (qc = 7 * (n / 12) ∨ qc = 11 * (n / 12)))) := by
  obtain ⟨h12, hqa_v⟩ := b3_self hn h3 hqa ha
  obtain ⟨_, hqc_v⟩ := b3_self hn h3 hqc hc
  clear ha hc h3
  obtain ⟨hb1, hb2, hc1⟩ := hb
  let d : ℕ := n / 12
  have hnd : n = 12 * d := by dsimp only [d]; omega
  have hn3 : n / 3 = 4 * d := by omega
  change (qa = d ∨ qa = 5 * d) ∨ (qa = 7 * d ∨ qa = 11 * d) at hqa_v
  change (qc = d ∨ qc = 5 * d) ∨ (qc = 7 * d ∨ qc = 11 * d) at hqc_v
  rw [hn3] at hb1 hb2 hc1; rw [hnd] at hqb hb1 hb2 hc1
  refine ⟨h12, ?_⟩
  have hsh : ∀ s k : ℕ, (2 * (s * d) + 24 * d + k) % (2 * (12 * d)) =
      (2 * (s * d) + k) % (2 * (12 * d)) := fun s k => by
    rw [show 2 * (s * d) + 24 * d + k = (2 * (s * d) + k) + 2 * (12 * d) by ring,
      Nat.add_mod_right]
  clear h12 hnd hn3 hn hqa hqc
  rcases hqa_v with ha' | ha'
  · have hqb9 : qb = 9 * d := by
      clear hc1 hqc_v
      rcases ha' with e | e
      · have u1 := b3_pos1 hqb (r := 1) (by simp) rfl rfl (by rw [one_mul]; rwa [e] at hb1)
        have es : 12 * d + 2 * (12 * d) - 2 * qa = 2 * (5 * d) + 24 * d := by omega
        rw [es, hsh, hsh] at hb2
        have u2 := b3_pos1 hqb (r := 5) (by simp) rfl rfl hb2
        clear hb1 hb2; omega
      · have u1 := b3_pos1 hqb (r := 5) (by simp) rfl rfl (by rwa [← e])
        have es : 12 * d + 2 * (12 * d) - 2 * qa = 2 * (1 * d) + 24 * d := by omega
        rw [es, hsh, hsh] at hb2
        have u2 := b3_pos1 hqb (r := 1) (by simp) rfl rfl hb2
        clear hb1 hb2; omega
    refine Or.inl ⟨hqb9, ha', hqc_v.resolve_right fun hc' => ?_⟩
    clear hb1 hb2 ha' hsh
    rcases hc' with e | e
    · have := b3_neg1 hqb (r := 7) (by simp) rfl rfl (by rwa [← e]); clear hc1; omega
    · have := b3_neg1 hqb (r := 11) (by simp) rfl rfl (by rwa [← e]); clear hc1; omega
  · have hqb3 : qb = 3 * d := by
      clear hc1 hqc_v
      rcases ha' with e | e
      · have u1 := b3_pos1 hqb (r := 7) (by simp) rfl rfl (by rwa [← e])
        have es : 12 * d + 2 * (12 * d) - 2 * qa = 2 * (11 * d) := by omega
        have u2 := b3_pos1 hqb (r := 11) (by simp) rfl rfl (by rwa [← es])
        clear hb1 hb2; omega
      · have u1 := b3_pos1 hqb (r := 11) (by simp) rfl rfl (by rwa [← e])
        have es : 12 * d + 2 * (12 * d) - 2 * qa = 2 * (7 * d) := by omega
        have u2 := b3_pos1 hqb (r := 7) (by simp) rfl rfl (by rwa [← es])
        clear hb1 hb2; omega
    refine Or.inr ⟨hqb3, ha', hqc_v.resolve_left fun hc' => ?_⟩
    clear hb1 hb2 ha' hsh
    rcases hc' with e | e
    · have := b3_neg1 hqb (r := 1) (by simp) rfl rfl (by rw [one_mul]; rwa [e] at hc1)
      clear hc1; omega
    · have := b3_neg1 hqb (r := 5) (by simp) rfl rfl (by rwa [← e]); clear hc1; omega

private lemma b3_arith2 {n qa qb qc : ℕ} (hn : 0 < n) (h3 : 3 ∣ n)
    (hqa : qa < n) (hqb : qb < n) (hqc : qc < n)
    (ha : (n + 2 * n - 2 * qa) % (2 * n) = (2 * qa + 2 * (n / 3)) % (2 * n) ∨
          (n + 2 * n - 2 * qa) % (2 * n) = (2 * qa + 4 * (n / 3)) % (2 * n))
    (hc : (n + 2 * n - 2 * qc) % (2 * n) = (2 * qc + 2 * (n / 3)) % (2 * n) ∨
          (n + 2 * n - 2 * qc) % (2 * n) = (2 * qc + 4 * (n / 3)) % (2 * n))
    (hb : ((n + 2 * n - 2 * qb) % (2 * n) = (2 * qa + 2 * (n / 3)) % (2 * n) ∨
           (n + 2 * n - 2 * qb) % (2 * n) = (2 * qa + 4 * (n / 3)) % (2 * n)) ∧
          ((n + 2 * n - 2 * qb) % (2 * n) = (n + 2 * n - 2 * qa + 2 * (n / 3)) % (2 * n) ∨
           (n + 2 * n - 2 * qb) % (2 * n) = (n + 2 * n - 2 * qa + 4 * (n / 3)) % (2 * n)) ∧
          (2 * qb % (2 * n) = (2 * qc + 2 * (n / 3)) % (2 * n) ∨
           2 * qb % (2 * n) = (2 * qc + 4 * (n / 3)) % (2 * n))) :
    12 ∣ n ∧
      ((qb = 9 * (n / 12) ∧ (qa = n / 12 ∨ qa = 5 * (n / 12)) ∧
        (qc = n / 12 ∨ qc = 5 * (n / 12))) ∨
       (qb = 3 * (n / 12) ∧ (qa = 7 * (n / 12) ∨ qa = 11 * (n / 12)) ∧
        (qc = 7 * (n / 12) ∨ qc = 11 * (n / 12)))) := by
  have h12 : 12 ∣ n := (b3_self hn h3 hqa ha).1
  let d : ℕ := n / 12
  have hnd : n = 12 * d := by dsimp only [d]; omega
  let qb' : ℕ := if qb ≤ 6 * d then 6 * d - qb else 18 * d - qb
  have hqb' : qb' < n := by clear ha hc hb h3 h12; dsimp only [qb']; split_ifs <;> omega
  have he1 : 2 * qb' % (2 * n) = (n + 2 * n - 2 * qb) % (2 * n) := by
    clear ha hc hb h3 h12; dsimp only [qb']; split_ifs
    · rw [show n + 2 * n - 2 * qb = 2 * (6 * d - qb) + 2 * n by omega, Nat.add_mod_right]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have he2 : (n + 2 * n - 2 * qb') % (2 * n) = 2 * qb % (2 * n) := by
    clear ha hc hb h3 h12; dsimp only [qb']; split_ifs
    · rw [show n + 2 * n - 2 * (6 * d - qb) = 2 * qb + 2 * n by omega, Nat.add_mod_right]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨_, hres⟩ := b3_arith hn h3 hqa hqb' hqc ha hc
    ⟨by rw [he1]; exact hb.1, by rw [he1]; exact hb.2.1, by rw [he2]; exact hb.2.2⟩
  clear ha hc hb he1 he2 h3
  refine ⟨h12, ?_⟩
  clear h12
  rcases hres with ⟨eb, a1, c1⟩ | ⟨eb, a1, c1⟩
  · exact Or.inl ⟨by change qb' = 9 * d at eb; dsimp only [qb'] at eb; split_ifs at eb <;> omega,
      a1, c1⟩
  · exact Or.inr ⟨by change qb' = 3 * d at eb; dsimp only [qb'] at eb; split_ifs at eb <;> omega,
      a1, c1⟩

private lemma sporTuple_inv_sums :
    ∑ i : Fin 6, (sporTuple i)⁻¹ ^ 2 = -2 ∧ ∑ i : Fin 6, (sporTuple i)⁻¹ ^ 3 = -3 := by
  let τ : Equiv.Perm (Fin 6) :=
    { toFun := fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | 5 => 4
      invFun := fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | 5 => 4
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have hτ : ∀ i : Fin 6, (sporTuple i)⁻¹ = sporTuple (τ i) := by
    have h5 : zeta 5 ^ 5 = 1 := (zeta_pow_eq_one_iff (by norm_num) 5).mpr dvd_rfl
    have h6 : zeta 6 ^ 6 = 1 := (zeta_pow_eq_one_iff (by norm_num) 6).mpr dvd_rfl
    rintro ⟨_ | _ | _ | _ | _ | _ | n, hn⟩ <;> refine inv_eq_of_mul_eq_one_right ?_
    exacts [(pow_succ' _ 4).symm.trans h5, (pow_add _ 2 3).symm.trans h5,
      (pow_add _ 3 2).symm.trans h5, (pow_succ _ 4).symm.trans h5,
      (pow_succ' _ 5).symm.trans h6, (pow_succ _ 5).symm.trans h6,
      (by omega)]
  simp_rw [hτ]
  exact ⟨(Equiv.sum_comp τ fun x => sporTuple x ^ 2).trans sporTuple_sq_sum,
    (Equiv.sum_comp τ fun x => sporTuple x ^ 3).trans sporTuple_cube_sum⟩

private lemma spor_beta_sq_one {β : ℂ} (hβne : β ≠ 0) {w : Fin 6 → ℂ} {σ : Equiv.Perm (Fin 6)}
    (hw : ∀ r : Fin 6, w r = β * sporTuple (σ r))
    (flip : Equiv.Perm (Fin 6)) (hflip : ∀ r : Fin 6, w (flip r) = -(w r)⁻¹) :
    β ^ 4 = 1 ∧ β ^ 6 = -1 := by
  obtain ⟨hi2, hi3⟩ := sporTuple_inv_sums
  refine ⟨?_, ?_⟩
  · have hsq : ∑ r : Fin 6, w r ^ 2 = ∑ r : Fin 6, w (flip r) ^ 2 :=
      (Equiv.sum_comp flip fun x => w x ^ 2).symm
    have hl : ∑ r : Fin 6, w r ^ 2 = β ^ 2 * (-2) := by
      simp_rw [hw, mul_pow, ← Finset.mul_sum]
      rw [Equiv.sum_comp σ fun x => sporTuple x ^ 2, sporTuple_sq_sum]
    have hr : ∑ r : Fin 6, w (flip r) ^ 2 = (β ^ 2)⁻¹ * (-2) := by
      simp_rw [hflip, neg_sq, hw, mul_inv, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Equiv.sum_comp σ fun x => (sporTuple x)⁻¹ ^ 2, hi2]
    rw [hl, hr] at hsq
    have h1 := mul_right_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) hsq
    have h2 : β ^ 2 * β ^ 2 = (β ^ 2)⁻¹ * β ^ 2 := congrArg (· * β ^ 2) h1
    rwa [inv_mul_cancel₀ (pow_ne_zero 2 hβne), ← pow_add] at h2
  · have hcb : ∑ r : Fin 6, w r ^ 3 = ∑ r : Fin 6, w (flip r) ^ 3 :=
      (Equiv.sum_comp flip fun x => w x ^ 3).symm
    have hl : ∑ r : Fin 6, w r ^ 3 = β ^ 3 * (-3) := by
      simp_rw [hw, mul_pow, ← Finset.mul_sum]
      rw [Equiv.sum_comp σ fun x => sporTuple x ^ 3, sporTuple_cube_sum]
    have hr : ∑ r : Fin 6, w (flip r) ^ 3 = -(β ^ 3)⁻¹ * (-3) := by
      have hnc : ∀ z : ℂ, (-z) ^ 3 = -(z ^ 3) := fun z => by ring
      simp_rw [hflip, hnc, Finset.sum_neg_distrib, hw, mul_inv, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Equiv.sum_comp σ fun x => (sporTuple x)⁻¹ ^ 3, hi3, neg_mul]
    rw [hl, hr] at hcb
    have h1 := mul_right_cancel₀ (by norm_num : (-3 : ℂ) ≠ 0) hcb
    have h2 : β ^ 3 * β ^ 3 = -(β ^ 3)⁻¹ * β ^ 3 := congrArg (· * β ^ 3) h1
    rwa [neg_mul, inv_mul_cancel₀ (pow_ne_zero 3 hβne), ← pow_add] at h2

private lemma sin3_twoev_finish {n : ℕ} (hn : 0 < n) {q : Fin 3 → ℕ} (hq : ∀ k, q k < n)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrel3 : (2 * q b % (2 * n) = (2 * q a + 2 * (n / 3)) % (2 * n) ∧
        (n + 2 * n - 2 * q c) % (2 * n) = (2 * q a + 4 * (n / 3)) % (2 * n)) ∨
        (2 * q b % (2 * n) = (2 * q a + 4 * (n / 3)) % (2 * n) ∧
        (n + 2 * n - 2 * q c) % (2 * n) = (2 * q a + 2 * (n / 3)) % (2 * n)))
    (h3n : 3 ∣ n) : IsSinThreeZeroClass n q := by
  have hqa := hq a; have hqb := hq b; have hqc := hq c
  have h6n : 6 ∣ n := by
    rcases hrel3 with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;>
      (rw [mod_eq_lin (by omega) (by omega)] at h2'; omega)
  have hhalf : ∀ u v : ℕ, u < n → v < 3 * n →
      2 * u % (2 * n) = 2 * v % (2 * n) → u = v % n := fun u v hu _ he => by
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at he
    have : u % n = v % n := by omega
    rwa [Nat.mod_eq_of_lt hu] at this
  have hqc_eq : ∀ d : ℕ, 2 * d < 2 * n →
      (n + 2 * n - 2 * q c) % (2 * n) = (2 * q a + 2 * d) % (2 * n) →
      q c = (n / 2 + n - q a + (n - d)) % n := fun d hd he => by
    refine hhalf _ _ hqc (by omega) ?_
    rw [show 2 * (n / 2 + n - q a + (n - d)) = 5 * n - (2 * q a + 2 * d) by omega]
    have h1 : ((n + 2 * n - 2 * q c) % (2 * n) + (2 * q c + 2 * n)) % (2 * n) =
        ((2 * q a + 2 * d) % (2 * n) + (2 * q c + 2 * n)) % (2 * n) := by rw [he]
    rw [Nat.mod_add_mod, show n + 2 * n - 2 * q c + (2 * q c + 2 * n) = 5 * n by omega,
      Nat.mod_add_mod] at h1
    rw [mod_eq_lin (by omega) (by omega)] at h1
    rw [mod_eq_lin (by omega) (by omega)]; omega
  refine Or.inr (Or.inr (Or.inl ⟨h6n, a, b, c, hab, hac, hbc, ?_⟩))
  rcases hrel3 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · refine Or.inl ⟨hhalf _ _ hqb (by omega) (by rwa [mul_add]), ?_⟩
    have e := hqc_eq (2 * (n / 3)) (by omega)
      (by rwa [show 2 * (2 * (n / 3)) = 4 * (n / 3) by ring])
    rwa [show n - 2 * (n / 3) = n / 3 by omega] at e
  · refine Or.inr ⟨hhalf _ _ hqb (by omega)
      (by rwa [mul_add, show 2 * (2 * (n / 3)) = 4 * (n / 3) by ring]), ?_⟩
    have e := hqc_eq (n / 3) (by omega) h2'
    rwa [show n - n / 3 = 2 * (n / 3) by omega] at e

private def sporTab (ε : Bool) : Fin 6 → ℕ :=
  if ε then fun | 0 => 27 | 1 => 39 | 2 => 51 | 3 => 3 | 4 => 25 | 5 => 5
  else fun | 0 => 57 | 1 => 9 | 2 => 21 | 3 => 33 | 4 => 55 | 5 => 35

private lemma sporTab_lt (ε : Bool) (i : Fin 6) : sporTab ε i < 60 := by
  cases ε <;> fin_cases i <;> simp [sporTab]

private def sporTabInv : ℕ → Fin 6
  | 27 => 0 | 57 => 0 | 39 => 1 | 9 => 1 | 51 => 2 | 21 => 2
  | 3 => 3 | 33 => 3 | 25 => 4 | 55 => 4 | _ => 5

private lemma sporTab_inj (ε : Bool) : Function.Injective (sporTab ε) := fun a b h => by
  have inv : ∀ x : Fin 6, sporTabInv (sporTab ε x) = x := fun x => by
    cases ε <;> fin_cases x <;> rfl
  rw [← inv a, h, inv b]

private lemma sporTab_z60 (ε : Bool) (i : Fin 6) :
    (if ε then Complex.I else -Complex.I) * sporTuple i = zeta 60 ^ sporTab ε i := by
  have hI : Complex.I = zeta 60 ^ 15 := by
    rw [show (60 : ℕ) = 4 * 15 by norm_num, show (15 : ℕ) = 1 * 15 by norm_num,
      zeta_mul_pow_right 4 15 1 (by norm_num), pow_one, zeta_four]
  have h30 : zeta 60 ^ 30 = -1 := by
    rw [show (60 : ℕ) = 2 * 30 by norm_num, show (30 : ℕ) = 1 * 30 by norm_num,
      zeta_mul_pow_right 2 30 1 (by norm_num), pow_one, zeta_two]
  have hmI : -Complex.I = zeta 60 ^ 45 := by
    rw [hI, show (45 : ℕ) = 15 + 30 by norm_num, pow_add, h30]; ring
  have h5 : ∀ k : ℕ, zeta 5 ^ k = zeta 60 ^ (12 * k) := fun k => by
    rw [show (60 : ℕ) = 5 * 12 by norm_num, mul_comm 12 k,
      zeta_mul_pow_right 5 12 k (by norm_num)]
  have h6 : ∀ k : ℕ, zeta 6 ^ k = zeta 60 ^ (10 * k) := fun k => by
    rw [show (60 : ℕ) = 6 * 10 by norm_num, mul_comm 10 k,
      zeta_mul_pow_right 6 10 k (by norm_num)]
  have h51 : zeta 5 = zeta 60 ^ 12 := by simpa using h5 1
  have h61 : zeta 6 = zeta 60 ^ 10 := by simpa using h6 1
  cases ε <;> fin_cases i <;> dsimp only [sporTuple, sporTab] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (first | rw [hmI] | rw [hI]) <;>
    (first | rw [h5 2] | rw [h5 3] | rw [h5 4] | rw [h6 5] | rw [h51] | rw [h61]) <;>
    rw [← pow_add, zeta_pow_eq_iff (by norm_num)]

private def sporGrp : Fin 6 → Fin 3
  | 0 => 0 | 3 => 0 | 1 => 1 | 2 => 1 | 4 => 2 | 5 => 2

private lemma sporTab_of_grp (ε : Bool) (i : Fin 6) :
    (sporGrp i = 0 →
      (if ε then sporTab ε i = 3 ∨ sporTab ε i = 27
       else sporTab ε i = 33 ∨ sporTab ε i = 57)) ∧
    (sporGrp i = 1 →
      (if ε then sporTab ε i = 39 ∨ sporTab ε i = 51
       else sporTab ε i = 9 ∨ sporTab ε i = 21)) ∧
    (sporGrp i = 2 →
      (if ε then sporTab ε i = 5 ∨ sporTab ε i = 25
       else sporTab ε i = 35 ∨ sporTab ε i = 55)) := by
  cases ε <;> fin_cases i <;> simp [sporGrp, sporTab]

private lemma sin3_spor_finish {n : ℕ} (hn : 0 < n) {q : Fin 3 → ℕ} (hq : ∀ k, q k < n)
    (f : Fin 6 → ℕ) (hneg : ∀ a : ℕ, zeta (2 * n) ^ (a + n) = -zeta (2 * n) ^ a)
    (hf : f = fun | 0 => 2 * q 0 | 1 => n + 2 * n - 2 * q 0 | 2 => 2 * q 1
                  | 3 => n + 2 * n - 2 * q 1 | 4 => 2 * q 2 | 5 => n + 2 * n - 2 * q 2)
    {β : ℂ} (hβ : ‖β‖ = 1) {σ : Equiv.Perm (Fin 6)}
    (hspor : ∀ i : Fin 6, zeta (2 * n) ^ f (σ i) = β * sporTuple i) :
    IsSinThreeZeroClass n q := by
  let M : ℕ := 2 * n
  have hM : 0 < M := by dsimp only [M]; omega
  let w : Fin 6 → ℂ := fun r => zeta M ^ f r
  let flip : Equiv.Perm (Fin 6) :=
    { toFun := fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
      invFun := fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
      left_inv := fun r => by fin_cases r <;> rfl
      right_inv := fun r => by fin_cases r <;> rfl }
  have hw_flip : ∀ r : Fin 6, w (flip r) = -(w r)⁻¹ := by
    intro r
    have hinv : ∀ k < n, zeta M ^ (n + M - 2 * k) = -(zeta M ^ (2 * k))⁻¹ := by
      intro k hk
      rw [show n + M - 2 * k = M - 2 * k + n by dsimp only [M]; omega, hneg, neg_inj]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, show M - 2 * k + 2 * k = M by dsimp only [M]; omega,
        (zeta_pow_eq_one_iff hM M).mpr dvd_rfl]
    dsimp only [w, flip, Equiv.coe_fn_mk]; rw [hf]; fin_cases r <;> dsimp only
    · exact hinv (q 0) (hq 0)
    · rw [hinv (q 0) (hq 0), neg_inv, neg_neg, inv_inv]
    · exact hinv (q 1) (hq 1)
    · rw [hinv (q 1) (hq 1), neg_inv, neg_neg, inv_inv]
    · exact hinv (q 2) (hq 2)
    · rw [hinv (q 2) (hq 2), neg_inv, neg_neg, inv_inv]
  have hβne : β ≠ 0 := fun h => by simp [h] at hβ
  obtain ⟨hβ4, hβ6⟩ := spor_beta_sq_one (σ := σ.symm) hβne
      (fun r => by simpa [w] using hspor (σ.symm r))
      flip hw_flip
  have hβ2 : β ^ 2 = -1 := by
    calc β ^ 2 = β ^ 6 / (β ^ 4) := by field_simp [hβne]
      _ = -1 := by rw [hβ6, hβ4]; norm_num
  have hβI : β = Complex.I ∨ β = -Complex.I := by
    have : (β - Complex.I) * (β + Complex.I) = 0 := by
      calc (β - Complex.I) * (β + Complex.I) = β ^ 2 - Complex.I ^ 2 := by ring
        _ = -1 - (-1) := by rw [hβ2, Complex.I_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp this with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have hz60 := sporTab_z60
  have hextract : ∀ (e : ℕ), e < 60 → ∀ k : Fin 3,
      zeta M ^ (2 * q k) = zeta 60 ^ e → 60 * q k = e * n := by
    intro e he k heq
    have h1 : zeta (60 * n) ^ (60 * q k) = zeta (60 * n) ^ (e * n) := by
      rw [zeta_mul_pow 60 n (q k) (by norm_num), zeta_mul_pow_right 60 n e hn, ← heq,
        show M = 2 * n from rfl, zeta_mul_pow 2 n (q k) (by norm_num)]
    rw [zeta_pow_eq_iff (by omega), Nat.mod_eq_of_lt (by have := hq k; nlinarith),
      Nat.mod_eq_of_lt (by nlinarith)] at h1
    exact h1
  let ε : Bool := if β = Complex.I then true else false
  have hβε : β = if ε then Complex.I else -Complex.I := by
    rcases hβI with rfl | rfl
    · simp [ε]
    · have hne : -Complex.I ≠ Complex.I := fun h => by
        have := congrArg Complex.im h; norm_num at this
      simp only [ε, if_neg hne, Bool.false_eq_true, ↓reduceIte]
  let tab : Fin 6 → ℕ := sporTab ε
  let idx : Fin 3 → Fin 6 := fun k => σ.symm (match k with | 0 => 0 | 1 => 2 | 2 => 4)
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ h
    have := σ.symm.injective h
    fin_cases k₁ <;> fin_cases k₂ <;> simp at this ⊢
  have hidx_eq : ∀ k : Fin 3, 60 * q k = tab (idx k) * n := by
    intro k
    have hlt : tab (idx k) < 60 := sporTab_lt ε (idx k)
    refine hextract (tab (idx k)) hlt k ?_
    have hs := hspor (idx k)
    rw [hβε, hz60 ε (idx k)] at hs
    rw [hf] at hs; fin_cases k <;> simpa [idx, tab] using hs
  let grp : Fin 6 → Fin 3 := sporGrp
  have hgrp_inj : Function.Injective (fun k => grp (idx k)) := by
    intro k₁ k₂ hg
    by_contra hne
    have hne_i : idx k₁ ≠ idx k₂ := fun h => hne (hidx_inj h)
    have hsum_tab : (tab (idx k₁) + tab (idx k₂)) % 60 = 30 := by
      have aux : ∀ (b : Bool) (i₁ i₂ : Fin 6), sporGrp i₁ = sporGrp i₂ → i₁ ≠ i₂ →
          (sporTab b i₁ + sporTab b i₂) % 60 = 30 := by
        let pr : Fin 6 → Fin 6 := fun | 0 => 3 | 3 => 0 | 1 => 2 | 2 => 1 | 4 => 5 | 5 => 4
        have hp : ∀ i₁ i₂, sporGrp i₁ = sporGrp i₂ → i₁ ≠ i₂ → i₂ = pr i₁ := fun a c => by
          fin_cases a <;> fin_cases c <;> simp [sporGrp, pr]
        intro b i₁ i₂ g ne; rw [hp i₁ i₂ g ne]; cases b <;> fin_cases i₁ <;> simp [sporTab, pr]
      exact aux ε (idx k₁) (idx k₂) hg hne_i
    have hsame_val : zeta M ^ (n + M - 2 * q k₁) = zeta M ^ (2 * q k₂) := by
      have h1 := hidx_eq k₁; have h2 := hidx_eq k₂
      have lt1 := sporTab_lt ε (idx k₁); have lt2 := sporTab_lt ε (idx k₂)
      change tab (idx k₁) < 60 at lt1; change tab (idx k₂) < 60 at lt2
      have h60s : 60 * (q k₁ + q k₂) = 30 * n ∨ 60 * (q k₁ + q k₂) = 90 * n := by
        have hs30 : tab (idx k₁) + tab (idx k₂) = 30 ∨ tab (idx k₁) + tab (idx k₂) = 90 := by
          omega
        rcases hs30 with e | e <;> [left; right] <;>
          (calc 60 * (q k₁ + q k₂) = 60 * q k₁ + 60 * q k₂ := by ring
            _ = (tab (idx k₁) + tab (idx k₂)) * n := by rw [h1, h2]; ring
            _ = _ := by rw [e])
      rw [zeta_pow_eq_iff hM]; have := hq k₁; have := hq k₂; dsimp only [M]
      rw [mod_eq_lin (by omega) (by omega)]; omega
    let o₁ : Fin 6 := match k₁ with | 0 => 1 | 1 => 3 | 2 => 5
    let e₂ : Fin 6 := match k₂ with | 0 => 0 | 1 => 2 | 2 => 4
    have hfo : w o₁ = w e₂ := by
      have ho : w o₁ = zeta M ^ (n + M - 2 * q k₁) := by
        dsimp only [w, o₁]; rw [hf]; fin_cases k₁ <;> rfl
      have he : w e₂ = zeta M ^ (2 * q k₂) := by
        dsimp only [w, e₂]; rw [hf]; fin_cases k₂ <;> rfl
      exact ho.trans (hsame_val.trans he.symm)
    have htab_inj : Function.Injective tab := sporTab_inj ε
    have hso := hspor (σ.symm o₁); have hse := hspor (σ.symm e₂)
    rw [σ.apply_symm_apply, hβε, hz60] at hso hse
    dsimp only [w, M] at hfo
    have hteq : zeta 60 ^ tab (σ.symm o₁) = zeta 60 ^ tab (σ.symm e₂) :=
      hso.symm.trans (hfo.trans hse)
    rw [zeta_pow_eq_iff (by norm_num),
      Nat.mod_eq_of_lt (sporTab_lt ε _), Nat.mod_eq_of_lt (sporTab_lt ε _)] at hteq
    have hoe : o₁ = e₂ := σ.symm.injective (htab_inj hteq)
    fin_cases k₁ <;> fin_cases k₂ <;> simp [o₁, e₂] at hoe
  let πg : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective (fun k => grp (idx k)) (Finite.injective_iff_bijective.mp hgrp_inj)
  let a := πg.symm 0; let b := πg.symm 1; let c := πg.symm 2
  have hga : grp (idx a) = 0 := πg.apply_symm_apply 0
  have hgb : grp (idx b) = 1 := πg.apply_symm_apply 1
  have hgc : grp (idx c) = 2 := πg.apply_symm_apply 2
  have hab : a ≠ b := fun h => by have := congrArg πg h; simp [a, b] at this
  have hac : a ≠ c := fun h => by have := congrArg πg h; simp [a, c] at this
  have hbc : b ≠ c := fun h => by have := congrArg πg h; simp [b, c] at this
  have ha_eq := hidx_eq a; have hb_eq := hidx_eq b; have hc_eq := hidx_eq c
  have hca := (sporTab_of_grp ε (idx a)).1 hga
  have hcb := (sporTab_of_grp ε (idx b)).2.1 hgb
  have hcc := (sporTab_of_grp ε (idx c)).2.2 hgc
  change _ at ha_eq hb_eq hc_eq
  dsimp only [tab] at ha_eq hb_eq hc_eq
  have hdv : ∀ u k : ℕ, 60 * u = k * n → 60 ∣ n → u = k * (n / 60) := fun u k h h6 => by
    have he : n = 60 * (n / 60) := (Nat.mul_div_cancel' h6).symm
    have h' : 60 * u = 60 * (k * (n / 60)) := by
      calc 60 * u = k * n := h
        _ = k * (60 * (n / 60)) := by rw [← he]
        _ = 60 * (k * (n / 60)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h'
  by_cases hε : ε = true
  · rw [if_pos hε] at hca hcb hcc
    have h20 : 20 ∣ n := by rcases hca with e | e <;> (rw [e] at ha_eq; omega)
    have h12 : 12 ∣ n := by rcases hcc with e | e <;> (rw [e] at hc_eq; omega)
    have h60 : 60 ∣ n := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h60, a, b, c, hab, hac, hbc, Or.inl
      ⟨hca.imp (fun e => hdv _ _ (by rwa [e] at ha_eq) h60)
        (fun e => hdv _ _ (by rwa [e] at ha_eq) h60),
       hcb.imp (fun e => hdv _ _ (by rwa [e] at hb_eq) h60)
        (fun e => hdv _ _ (by rwa [e] at hb_eq) h60),
       hcc.imp (fun e => hdv _ _ (by rwa [e] at hc_eq) h60)
        (fun e => hdv _ _ (by rwa [e] at hc_eq) h60)⟩⟩)))
  · rw [if_neg hε] at hca hcb hcc
    have h20 : 20 ∣ n := by rcases hca with e | e <;> (rw [e] at ha_eq; omega)
    have h12 : 12 ∣ n := by rcases hcc with e | e <;> (rw [e] at hc_eq; omega)
    have h60 : 60 ∣ n := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h60, a, b, c, hab, hac, hbc, Or.inr
      ⟨hca.imp (fun e => hdv _ _ (by rwa [e] at ha_eq) h60)
        (fun e => hdv _ _ (by rwa [e] at ha_eq) h60),
       hcb.imp (fun e => hdv _ _ (by rwa [e] at hb_eq) h60)
        (fun e => hdv _ _ (by rwa [e] at hb_eq) h60),
       hcc.imp (fun e => hdv _ _ (by rwa [e] at hc_eq) h60)
        (fun e => hdv _ _ (by rwa [e] at hc_eq) h60)⟩⟩)))

private lemma sin_three_eq_zero_classify {n : ℕ} (hn : 0 < n) (q : Fin 3 → ℕ)
    (hq : ∀ k, q k < n)
    (hsin : ∑ k : Fin 3, Real.sin (2 * Real.pi * (q k : ℝ) / (n : ℝ)) = 0) :
    IsSinThreeZeroClass n q := by
  let M : ℕ := 2 * n
  have hM : 0 < M := by omega
  let f : Fin 6 → ℕ
    | 0 => 2 * q 0
    | 1 => n + M - 2 * q 0
    | 2 => 2 * q 1
    | 3 => n + M - 2 * q 1
    | 4 => 2 * q 2
    | 5 => n + M - 2 * q 2
  have hneg : ∀ a : ℕ, zeta M ^ (a + n) = -zeta M ^ a := by
    intro a
    rw [pow_add, show zeta M ^ n = -1 by
      simpa [M, zeta_two] using zeta_mul_pow_right 2 n 1 hn]
    ring
  have hpair_sin : ∀ k : ℕ, k < n →
      zeta M ^ (2 * k) + zeta M ^ (n + M - 2 * k) =
        2 * Complex.I * (Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℂ) := by
    intro k hk
    have h1 : zeta M ^ (2 * k) =
        Complex.exp (((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [show M = 2 * n from rfl, zeta_mul_pow 2 n k (by norm_num), zeta_pow]
      congr 1; push_cast; ring
    have h2 : zeta M ^ (n + M - 2 * k) =
        -Complex.exp ((-((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ)) : ℂ) * Complex.I) := by
      have heq : n + M - 2 * k = M - 2 * k + n := by dsimp only [M]; omega
      rw [heq, hneg, neg_inj, show M = 2 * n from rfl, show 2 * n - 2 * k = 2 * (n - k) by omega,
        zeta_mul_pow 2 n (n - k) (by norm_num), zeta_pow]
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hexp : (2 : ℂ) * Real.pi * Complex.I * ((n - k : ℕ) : ℂ) / (n : ℂ) =
          -((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I +
            2 * Real.pi * Complex.I := by
        rw [Nat.cast_sub hk.le]; push_cast; field_simp [hn']; ring
      rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hsum6 : ∑ r : Fin 6, zeta M ^ f r = 0 := by
    simp only [Fin.sum_univ_six, f]
    rw [show zeta M ^ (2 * q 0) + zeta M ^ (n + M - 2 * q 0) + zeta M ^ (2 * q 1) +
        zeta M ^ (n + M - 2 * q 1) + zeta M ^ (2 * q 2) + zeta M ^ (n + M - 2 * q 2) =
        (zeta M ^ (2 * q 0) + zeta M ^ (n + M - 2 * q 0)) +
        (zeta M ^ (2 * q 1) + zeta M ^ (n + M - 2 * q 1)) +
        (zeta M ^ (2 * q 2) + zeta M ^ (n + M - 2 * q 2)) by ring,
      hpair_sin (q 0) (hq 0), hpair_sin (q 1) (hq 1), hpair_sin (q 2) (hq 2)]
    simp only [Fin.sum_univ_three] at hsin
    rw [← mul_add, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_add, hsin,
      Complex.ofReal_zero, mul_zero]
  have hcancel_iff : ∀ x y : ℕ, zeta M ^ x + zeta M ^ y = 0 ↔ (x + n) % M = y % M := by
    intro x y
    rw [add_eq_zero_iff_eq_neg, ← hneg y, zeta_pow_eq_iff hM]
    constructor <;> intro h
    · calc (x + n) % M = (x % M + n % M) % M := Nat.add_mod x n M
        _ = ((y + n) % M + n % M) % M := by rw [h]
        _ = (y + n + n) % M := (Nat.add_mod _ _ _).symm
        _ = (y + M) % M := by rw [show y + n + n = y + M by dsimp only [M]; omega]
        _ = y % M := Nat.add_mod_right y M
    · calc x % M = (x + M) % M := (Nat.add_mod_right x M).symm
        _ = (x + n + n) % M := by rw [show x + M = x + n + n by dsimp only [M]; omega]
        _ = ((x + n) % M + n % M) % M := Nat.add_mod _ _ _
        _ = (y % M + n % M) % M := by rw [h]
        _ = (y + n) % M := (Nat.add_mod y n M).symm
  have htwo_sin : ∀ b c : Fin 3,
      Real.sin (2 * Real.pi * (q b : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * (q c : ℝ) / (n : ℝ)) = 0 →
      (q b + q c) % n = 0 ∨ 2 * ((q b + n - q c) % n) = n := by
    intro b c hbc
    have h4 : (zeta M ^ (2 * q b) + zeta M ^ (n + M - 2 * q b)) +
        (zeta M ^ (2 * q c) + zeta M ^ (n + M - 2 * q c)) = 0 := by
      rw [hpair_sin (q b) (hq b), hpair_sin (q c) (hq c), ← mul_add, ← Complex.ofReal_add,
        hbc, Complex.ofReal_zero, mul_zero]
    let ub := zeta M ^ (2 * q b)
    let uc := zeta M ^ (2 * q c)
    have hub_ne : ub ≠ 0 := pow_ne_zero _ (fun h => by have := zeta_norm M; simp [h] at this)
    have huc_ne : uc ≠ 0 := pow_ne_zero _ (fun h => by have := zeta_norm M; simp [h] at this)
    have hinv : ∀ k < n, zeta M ^ (n + M - 2 * k) = -(zeta M ^ (2 * k))⁻¹ := by
      intro k hk
      rw [show n + M - 2 * k = M - 2 * k + n by dsimp only [M]; omega, hneg, neg_inj]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, show M - 2 * k + 2 * k = M by dsimp only [M]; omega,
        (zeta_pow_eq_one_iff hM M).mpr dvd_rfl]
    rw [hinv (q b) (hq b), hinv (q c) (hq c)] at h4
    have hfac : (ub + uc) * (ub * uc - 1) = 0 := by
      have : (ub + uc) * (ub * uc - 1) = ub * uc * ((ub + -ub⁻¹) + (uc + -uc⁻¹)) := by
        field_simp [hub_ne, huc_ne]; ring
      rw [this, h4, mul_zero]
    rcases mul_eq_zero.mp hfac with hadd | hmul
    · right
      have hm := (hcancel_iff (2 * q b) (2 * q c)).mp hadd
      have hqb := hq b; have hqc := hq c; dsimp only [M] at hm
      rw [Nat.mod_eq_of_lt (show 2 * q c < 2 * n by omega)] at hm
      by_cases hhi : 2 * q b + n < 2 * n
      · have hm' : 2 * q b + n = 2 * q c := by
          have h1 := hm; rwa [Nat.mod_eq_of_lt hhi] at h1
        rw [Nat.mod_eq_of_lt (show q b + n - q c < n by omega)]; omega
      · have hm' : 2 * q b - n = 2 * q c := by
          have h1 := hm
          rwa [show 2 * q b + n = (2 * q b - n) + 2 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show 2 * q b - n < 2 * n by omega)] at h1
        rw [show q b + n - q c = (q b - q c) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show q b - q c < n by omega)]; omega
    · left
      have h1 : zeta M ^ (2 * (q b + q c)) = 1 := by
        rw [mul_add, pow_add]; exact sub_eq_zero.mp hmul
      rcases (zeta_pow_eq_one_iff hM _).mp h1 with ⟨t, ht⟩
      rw [show q b + q c = n * t by dsimp only [M] at ht; linarith, Nat.mul_mod_right]
  have h222 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → 2 * q a % n = 0 →
      IsSinThreeZeroClass n q := by
    intro a b c hab hac hbc hqa
    have hsina : Real.sin (2 * Real.pi * (q a : ℝ) / (n : ℝ)) = 0 := by
      have hdiv : 2 * (q a : ℝ) / (n : ℝ) = ((2 * q a / n : ℕ) : ℝ) := by
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hd : n * (2 * q a / n) = 2 * q a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hqa)
        rw [div_eq_iff hn']
        have : (2 * (q a : ℝ)) = ((2 * q a / n : ℕ) : ℝ) * (n : ℝ) := by
          have h' : 2 * q a = 2 * q a / n * n := by rw [mul_comm (2 * q a / n) n]; exact hd.symm
          exact_mod_cast h'
        linarith
      rw [show 2 * Real.pi * (q a : ℝ) / (n : ℝ) = (2 * (q a : ℝ) / (n : ℝ)) * Real.pi by ring,
        hdiv, ← Int.cast_natCast, Real.sin_int_mul_pi]
    have hbc0 : Real.sin (2 * Real.pi * (q b : ℝ) / (n : ℝ)) +
        Real.sin (2 * Real.pi * (q c : ℝ) / (n : ℝ)) = 0 := by
      have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
        symm; refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_pair hbc, Fintype.card_fin]
      have hs' := hsin
      rw [huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hs'
      linarith
    exact Or.inl ⟨a, b, c, hab, hac, hbc, hqa, htwo_sin b c hbc0⟩
  rcases mann_six hM f hsum6 with ⟨i, j, hij, hpair⟩ | ⟨α₁, α₂, σ, _, _, h0, h1, h2, h3, h4, h5⟩ |
      ⟨β, σ, hβ, hspor⟩
  · have hm := (hcancel_iff (f i) (f j)).mp hpair
    have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2
    have hmodM : ∀ x y : ℕ, x < 2 * M → y < 2 * M →
        (x % M = y % M ↔ x = y ∨ x + M = y ∨ y + M = x) := fun x y hx hy => by
      constructor
      · intro h
        have hx' : x % M = if x < M then x else x - M := by
          split_ifs with g
          · exact Nat.mod_eq_of_lt g
          · conv_lhs => rw [show x = (x - M) + M by omega]
            rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        have hy' : y % M = if y < M then y else y - M := by
          split_ifs with g
          · exact Nat.mod_eq_of_lt g
          · conv_lhs => rw [show y = (y - M) + M by omega]
            rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hx', hy'] at h; split_ifs at h <;> omega
      · rintro (rfl | rfl | rfl)
        · rfl
        · exact (Nat.add_mod_right x M).symm
        · exact Nat.add_mod_right y M
    have hself : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (2 * q a + n) % M = (n + M - 2 * q a) % M → IsSinThreeZeroClass n q := by
      intro a b c hab hac hbc h
      have hqa := hq a
      rw [hmodM _ _ (by dsimp only [M]; omega) (by dsimp only [M]; omega)] at h
      have h0' : 2 * q a = 0 ∨ 2 * q a = n := by dsimp only [M] at h; omega
      exact h222 a b c hab hac hbc (by rcases h0' with e | e <;> simp [e])
    have hdiff_same : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (2 * q a + n) % M = 2 * q b % M → IsSinThreeZeroClass n q := by
      intro a b c hab hac hbc h
      have hqa := hq a; have hqb := hq b
      have hsum_ab : Real.sin (2 * Real.pi * (q a : ℝ) / (n : ℝ)) +
          Real.sin (2 * Real.pi * (q b : ℝ) / (n : ℝ)) = 0 := by
        have hu : zeta M ^ (2 * q a) + zeta M ^ (2 * q b) = 0 := (hcancel_iff _ _).mpr h
        have hv : zeta M ^ (n + M - 2 * q a) + zeta M ^ (n + M - 2 * q b) = 0 := by
          refine (hcancel_iff _ _).mpr ?_
          have hqa := hq a; have hqb := hq b
          rw [mod_eq_lin (by dsimp only [M] at *; omega) (by dsimp only [M] at *; omega)] at h ⊢
          dsimp only [M] at h ⊢; omega
        have htot : (zeta M ^ (2 * q a) + zeta M ^ (n + M - 2 * q a)) +
            (zeta M ^ (2 * q b) + zeta M ^ (n + M - 2 * q b)) = 0 := by
          linear_combination hu + hv
        rw [hpair_sin (q a) hqa, hpair_sin (q b) hqb, ← mul_add, ← Complex.ofReal_add] at htot
        have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp htot).resolve_left hne)
      have hsinc : Real.sin (2 * Real.pi * (q c : ℝ) / (n : ℝ)) = 0 := by
        have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
          symm; refine Finset.eq_univ_of_card _ ?_
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_pair hbc, Fintype.card_fin]
        have hs' := hsin
        rw [huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hs'
        linarith
      have hc_pair : zeta M ^ (2 * q c) + zeta M ^ (n + M - 2 * q c) = 0 := by
        rw [hpair_sin (q c) (hq c), hsinc, Complex.ofReal_zero, mul_zero]
      exact hself c a b hac.symm hbc.symm hab ((hcancel_iff _ _).mp hc_pair)
    have hdiff_opp : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (2 * q a + n) % M = (n + M - 2 * q b) % M → IsSinThreeZeroClass n q := by
      intro a b c hab hac hbc h
      have hqa := hq a; have hqb := hq b
      have hsum_ab : Real.sin (2 * Real.pi * (q a : ℝ) / (n : ℝ)) +
          Real.sin (2 * Real.pi * (q b : ℝ) / (n : ℝ)) = 0 := by
        have hu : zeta M ^ (2 * q a) + zeta M ^ (n + M - 2 * q b) = 0 := (hcancel_iff _ _).mpr h
        have hv : zeta M ^ (n + M - 2 * q a) + zeta M ^ (2 * q b) = 0 := by
          refine (hcancel_iff _ _).mpr ?_
          have hqa := hq a; have hqb := hq b
          rw [mod_eq_lin (by dsimp only [M] at *; omega) (by dsimp only [M] at *; omega)] at h ⊢
          dsimp only [M] at h ⊢; omega
        have htot : (zeta M ^ (2 * q a) + zeta M ^ (n + M - 2 * q a)) +
            (zeta M ^ (2 * q b) + zeta M ^ (n + M - 2 * q b)) = 0 := by
          linear_combination hu + hv
        rw [hpair_sin (q a) hqa, hpair_sin (q b) hqb, ← mul_add, ← Complex.ofReal_add] at htot
        have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp htot).resolve_left hne)
      have hsinc : Real.sin (2 * Real.pi * (q c : ℝ) / (n : ℝ)) = 0 := by
        have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
          symm; refine Finset.eq_univ_of_card _ ?_
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_pair hbc, Fintype.card_fin]
        have hs' := hsin
        rw [huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hs'
        linarith
      have hc_pair : zeta M ^ (2 * q c) + zeta M ^ (n + M - 2 * q c) = 0 := by
        rw [hpair_sin (q c) (hq c), hsinc, Complex.ofReal_zero, mul_zero]
      exact hself c a b hac.symm hbc.symm hab ((hcancel_iff _ _).mp hc_pair)
    have hsymm : (f j + n) % M = f i % M := (hcancel_iff (f j) (f i)).mp (by rwa [add_comm])
    have hboth : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        (n + M - 2 * q a + n) % M = (n + M - 2 * q b) % M → IsSinThreeZeroClass n q := by
      intro a b c hab hac hbc h
      refine hdiff_same a b c hab hac hbc ?_
      have hqa := hq a; have hqb := hq b
      rw [mod_eq_lin (by dsimp only [M] at *; omega) (by dsimp only [M] at *; omega)] at h ⊢
      dsimp only [M] at h ⊢; omega
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals dsimp only [f] at hm hsymm
    · exact hself 0 1 2 (by simp) (by simp) (by simp) hm
    · exact hdiff_same 0 1 2 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 0 1 2 (by simp) (by simp) (by simp) hm
    · exact hdiff_same 0 2 1 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 0 2 1 (by simp) (by simp) (by simp) hm
    · exact hself 0 1 2 (by simp) (by simp) (by simp) hsymm
    · exact hdiff_opp 1 0 2 (by simp) (by simp) (by simp) hsymm
    · exact hboth 0 1 2 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 2 0 1 (by simp) (by simp) (by simp) hsymm
    · exact hboth 0 2 1 (by simp) (by simp) (by simp) hm
    · exact hdiff_same 1 0 2 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 1 0 2 (by simp) (by simp) (by simp) hm
    · exact hself 1 0 2 (by simp) (by simp) (by simp) hm
    · exact hdiff_same 1 2 0 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 1 2 0 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 0 1 2 (by simp) (by simp) (by simp) hsymm
    · exact hboth 1 0 2 (by simp) (by simp) (by simp) hm
    · exact hself 1 0 2 (by simp) (by simp) (by simp) hsymm
    · exact hdiff_opp 2 1 0 (by simp) (by simp) (by simp) hsymm
    · exact hboth 1 2 0 (by simp) (by simp) (by simp) hm
    · exact hdiff_same 2 0 1 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 2 0 1 (by simp) (by simp) (by simp) hm
    · exact hdiff_same 2 1 0 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 2 1 0 (by simp) (by simp) (by simp) hm
    · exact hself 2 0 1 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 0 2 1 (by simp) (by simp) (by simp) hsymm
    · exact hboth 2 0 1 (by simp) (by simp) (by simp) hm
    · exact hdiff_opp 1 2 0 (by simp) (by simp) (by simp) hsymm
    · exact hboth 2 1 0 (by simp) (by simp) (by simp) hm
    · exact hself 2 0 1 (by simp) (by simp) (by simp) hsymm
  · have htri : ∀ x y : Fin 6, zeta M ^ f y = zeta M ^ f x * zeta 3 →
        3 ∣ n ∧ (f y) % M = (f x + 2 * (n / 3)) % M := by
      intro x y hxy
      have h1 : zeta (3 * M) ^ (3 * f y) = zeta (3 * M) ^ (3 * f x + M) := by
        rw [pow_add, zeta_mul_pow 3 M (f y) (by norm_num), zeta_mul_pow 3 M (f x) (by norm_num),
          show zeta (3 * M) ^ M = zeta 3 by
            simpa using zeta_mul_pow_right 3 M 1 hM, hxy]
      rw [zeta_pow_eq_iff (by omega)] at h1
      have h3M : 3 ∣ M := by
        have := congrArg (· % 3) h1
        rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mul_mod_right,
          Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at this
        exact Nat.dvd_of_mod_eq_zero this.symm
      have h3n : 3 ∣ n := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 2) h3M)
      refine ⟨h3n, ?_⟩
      have hM3 : M = 2 * (n / 3) * 3 := by dsimp only [M]; omega
      calc f y % M = 3 * f y % (3 * M) / 3 := by
            rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by norm_num)]
        _ = (3 * f x + M) % (3 * M) / 3 := by rw [h1]
        _ = (3 * (f x + 2 * (n / 3))) % (3 * M) / 3 := by congr 2; rw [hM3]; ring
        _ = (f x + 2 * (n / 3)) % M := by
            rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by norm_num)]
    have htri2 : ∀ x z : Fin 6, zeta M ^ f z = zeta M ^ f x * zeta 3 ^ 2 →
        3 ∣ n ∧ (f z) % M = (f x + 4 * (n / 3)) % M := by
      intro x z hxz
      have h1 : zeta (3 * M) ^ (3 * f z) = zeta (3 * M) ^ (3 * f x + 2 * M) := by
        rw [pow_add, zeta_mul_pow 3 M (f z) (by norm_num), zeta_mul_pow 3 M (f x) (by norm_num),
          zeta_mul_pow_right 3 M 2 hM, hxz]
      rw [zeta_pow_eq_iff (by omega)] at h1
      have h3M : 3 ∣ M := by
        have := congrArg (· % 3) h1
        rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mul_mod_right,
          Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at this
        have : 2 * M % 3 = 0 := this.symm
        exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 2)
          (Nat.dvd_of_mod_eq_zero this))
      have h3n : 3 ∣ n := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 2) h3M
      refine ⟨h3n, ?_⟩
      have hM3 : M = 2 * (n / 3) * 3 := by dsimp only [M]; omega
      calc f z % M = 3 * f z % (3 * M) / 3 := by
            rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by norm_num)]
        _ = (3 * f x + 2 * M) % (3 * M) / 3 := by rw [h1]
        _ = (3 * (f x + 4 * (n / 3))) % (3 * M) / 3 := by congr 2; rw [hM3]; ring
        _ = (f x + 4 * (n / 3)) % M := by
            rw [Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by norm_num)]
    obtain ⟨h3n, he01⟩ := htri (σ 0) (σ 1) (by rw [h1, h0])
    obtain ⟨_, he02⟩ := htri2 (σ 0) (σ 2) (by rw [h2, h0])
    obtain ⟨_, he34⟩ := htri (σ 3) (σ 4) (by rw [h4, h3])
    obtain ⟨_, he35⟩ := htri2 (σ 3) (σ 5) (by rw [h5, h3])
    let T1 : Finset (Fin 6) := {σ 0, σ 1, σ 2}
    let T2 : Finset (Fin 6) := {σ 3, σ 4, σ 5}
    have hstep : ∀ x y : Fin 6, y ∈ T1 → x ∈ T1 → x ≠ y →
        f y % M = (f x + 2 * (n / 3)) % M ∨ f y % M = (f x + 4 * (n / 3)) % M := by
      intro x y hy hx hxy
      simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        try exact (hxy rfl).elim
      · exact Or.inl he01
      · exact Or.inr he02
      · exact Or.inr (step3_inv h3n he01)
      · exact Or.inl (step3_diff he01 he02)
      · exact Or.inl (step3_inv2 h3n he02)
      · exact Or.inr (step3_inv h3n (step3_diff he01 he02))
    have hstep2 : ∀ x y : Fin 6, y ∈ T2 → x ∈ T2 → x ≠ y →
        f y % M = (f x + 2 * (n / 3)) % M ∨ f y % M = (f x + 4 * (n / 3)) % M := by
      intro x y hy hx hxy
      simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        try exact (hxy rfl).elim
      · exact Or.inl he34
      · exact Or.inr he35
      · exact Or.inr (step3_inv h3n he34)
      · exact Or.inl (step3_diff he34 he35)
      · exact Or.inl (step3_inv2 h3n he35)
      · exact Or.inr (step3_inv h3n (step3_diff he34 he35))
    have hpart : ∀ r : Fin 6, r ∈ T1 ↔ r ∉ T2 := by
      intro r
      obtain ⟨k, rfl⟩ := σ.surjective r
      simp only [T1, T2, Finset.mem_insert, Finset.mem_singleton, σ.injective.eq_iff]
      fin_cases k <;> simp
    let ev : Fin 3 → Fin 6 | 0 => 0 | 1 => 2 | 2 => 4
    let od : Fin 3 → Fin 6 | 0 => 1 | 1 => 3 | 2 => 5
    have hfev : ∀ k, f (ev k) = 2 * q k := fun k => by fin_cases k <;> rfl
    have hfod : ∀ k, f (od k) = n + M - 2 * q k := fun k => by fin_cases k <;> rfl
    have hev_ne_od : ∀ a b, ev a ≠ od b := fun a b => by
      fin_cases a <;> fin_cases b <;> simp [ev, od]
    have hev_inj : ∀ a b, ev a = ev b → a = b := fun a b => by
      fin_cases a <;> fin_cases b <;> simp [ev]
    have hod_inj : ∀ a b, od a = od b → a = b := fun a b => by
      fin_cases a <;> fin_cases b <;> simp [od]
    by_cases hsame : ∃ a : Fin 3, ev a ∈ T1 ∧ od a ∈ T1
    · rcases hsame with ⟨a, hea, hoa⟩
      have hex_other : ∃ r ∈ T1, r ≠ ev a ∧ r ≠ od a := by
        have hcT1 : T1.card = 3 := by
          simp [T1, σ.injective.eq_iff]
        have hlt : ({ev a, od a} : Finset (Fin 6)).card < T1.card := by
          rw [hcT1, Finset.card_pair (hev_ne_od a a)]; norm_num
        obtain ⟨r, hr1, hr2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr2
        exact ⟨r, hr1, fun h => hr2 (Or.inl h), fun h => hr2 (Or.inr h)⟩
      rcases hex_other with ⟨r, hr1, hre, hro⟩
      have hrb : ∃ b : Fin 3, b ≠ a ∧ (r = ev b ∨ r = od b) := by
        fin_cases r
        · exact ⟨0, fun h => hre (by subst h; rfl), Or.inl rfl⟩
        · exact ⟨0, fun h => hro (by subst h; rfl), Or.inr rfl⟩
        · exact ⟨1, fun h => hre (by subst h; rfl), Or.inl rfl⟩
        · exact ⟨1, fun h => hro (by subst h; rfl), Or.inr rfl⟩
        · exact ⟨2, fun h => hre (by subst h; rfl), Or.inl rfl⟩
        · exact ⟨2, fun h => hro (by subst h; rfl), Or.inr rfl⟩
      rcases hrb with ⟨b, hba, hrb_eq⟩
      obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
        exact if h0 : (0 : Fin 3) ≠ a ∧ (0 : Fin 3) ≠ b then ⟨0, h0⟩
          else if h1 : (1 : Fin 3) ≠ a ∧ (1 : Fin 3) ≠ b then ⟨1, h1⟩
          else ⟨2, by fin_cases a <;> fin_cases b <;> omega⟩
      have hnotT1 : ∀ x : Fin 6, x ≠ ev a → x ≠ od a → x ≠ r → x ∈ T2 := by
        intro x h1' h2' h3'
        by_contra hx2; have hx1 : x ∈ T1 := (hpart x).mpr hx2
        have hsub : ({ev a, od a, r, x} : Finset (Fin 6)) ⊆ T1 := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have h4c : ({ev a, od a, r, x} : Finset (Fin 6)).card = 4 := by
          simp [hev_ne_od a a, hre.symm, hro.symm, Ne.symm h1', Ne.symm h2', Ne.symm h3']
        have hle3 : 4 ≤ 3 := h4c ▸ (show T1.card = 3 by simp [T1, σ.injective.eq_iff]) ▸
          Finset.card_le_card hsub
        omega
      have hec2 : ev c ∈ T2 := hnotT1 (ev c) (fun h => hca (hev_inj c a h)) (hev_ne_od c a)
        (fun h => hrb_eq.elim (fun hb => hcb (hev_inj c b (h.trans hb)))
          (fun hb => hev_ne_od c b (h.trans hb)))
      have hoc2 : od c ∈ T2 := hnotT1 (od c) (hev_ne_od a c).symm (fun h => hca (hod_inj c a h))
        (fun h => hrb_eq.elim (fun hb => (hev_ne_od b c) (hb.symm.trans h.symm))
          (fun hb => hcb (hod_inj c b (h.trans hb))))
      have ha_step := hstep (ev a) (od a) hoa hea (hev_ne_od a a)
      have hc_step := hstep2 (ev c) (od c) hoc2 hec2 (hev_ne_od c c)
      have hqa := hq a; have hqb := hq b; have hqc := hq c
      rw [hfev a, hfod a] at ha_step
      rw [hfev c, hfod c] at hc_step
      right; right; right; left
      rcases hrb_eq with rfl | rfl
      · have hb1 := hstep (ev a) (ev b) hr1 hea (fun h => hba (hev_inj b a h.symm))
        have hb2 := hstep (od a) (ev b) hr1 hoa (hev_ne_od b a).symm
        have hrb2 : od b ∈ T2 := hnotT1 (od b) (hev_ne_od a b).symm
          (fun h => hba (hod_inj b a h)) (hev_ne_od b b).symm
        have hc1 := hstep2 (ev c) (od b) hrb2 hec2 (hev_ne_od c b)
        rw [hfev a, hfev b] at hb1; rw [hfod a, hfev b] at hb2; rw [hfev c, hfod b] at hc1
        obtain ⟨h12, hres⟩ := b3_arith hn h3n hqa hqb hqc ha_step hc_step ⟨hb1, hb2, hc1⟩
        exact ⟨h12, a, b, c, hba.symm, hca.symm, hcb.symm, hres⟩
      · have hb1 := hstep (ev a) (od b) hr1 hea (hev_ne_od a b)
        have hb2 := hstep (od a) (od b) hr1 hoa (fun h => hba (hod_inj b a h.symm))
        have hrb2 : ev b ∈ T2 := hnotT1 (ev b) (fun h => hba (hev_inj b a h))
          (hev_ne_od b a) (hev_ne_od b b)
        have hc1 := hstep2 (ev c) (ev b) hrb2 hec2 (fun h => hcb (hev_inj c b h))
        rw [hfev a, hfod b] at hb1; rw [hfod a, hfod b] at hb2; rw [hfev c, hfev b] at hc1
        obtain ⟨h12, hres⟩ := b3_arith2 hn h3n hqa hqb hqc ha_step hc_step ⟨hb1, hb2, hc1⟩
        exact ⟨h12, a, b, c, hba.symm, hca.symm, hcb.symm, hres⟩
    · have hone : ∀ k : Fin 3, ev k ∈ T1 ∨ od k ∈ T1 := by
        intro k
        by_contra hneither
        have he2 : ev k ∈ T2 := by
          have := (hpart (ev k)).not_left; tauto
        have ho2 : od k ∈ T2 := by
          have := (hpart (od k)).not_left; tauto
        have hex : ∃ a : Fin 3, ev a ∈ T1 ∧ od a ∈ T1 := by
          by_contra hno
          have hcard_le : ∀ a : Fin 3, (T1 ∩ {ev a, od a}).card ≤ 1 := by
            intro a
            by_contra hgt
            have heq_p : T1 ∩ {ev a, od a} = {ev a, od a} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                (by rw [Finset.card_pair (hev_ne_od a a)]; omega)
            have hma : ev a ∈ T1 ∩ {ev a, od a} := by rw [heq_p]; simp
            have hmo : od a ∈ T1 ∩ {ev a, od a} := by rw [heq_p]; simp
            exact hno ⟨a, (Finset.mem_inter.mp hma).1, (Finset.mem_inter.mp hmo).1⟩
          have hk0 : (T1 ∩ {ev k, od k}).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
            rcases hx2 with rfl | rfl
            · exact hneither (Or.inl hx1)
            · exact hneither (Or.inr hx1)
          have htot : (T1 ∩ {ev 0, od 0}).card + (T1 ∩ {ev 1, od 1}).card +
              (T1 ∩ {ev 2, od 2}).card = T1.card := by
            have h01 : Disjoint (T1 ∩ {ev 0, od 0}) (T1 ∩ {ev 1, od 1}) := by
              rw [Finset.disjoint_left]; intro x h1' h2'
              have a1 := (Finset.mem_inter.mp h1').2; have a2 := (Finset.mem_inter.mp h2').2
              fin_cases x <;> simp [ev, od] at a1 a2
            have h012 : Disjoint (T1 ∩ {ev 0, od 0} ∪ T1 ∩ {ev 1, od 1}) (T1 ∩ {ev 2, od 2}) := by
              rw [Finset.disjoint_left]; intro x h1' h2'
              have a2 := (Finset.mem_inter.mp h2').2
              fin_cases x <;> simp [ev, od] at h1' a2
            rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012]
            congr 1; ext x
            fin_cases x <;> simp [ev, od]
          have hcT1 : T1.card = 3 := by simp [T1, σ.injective.eq_iff]
          have c0 := hcard_le 0; have c1 := hcard_le 1; have c2 := hcard_le 2
          rw [hcT1] at htot
          fin_cases k
          · rw [hk0] at htot; omega
          · rw [hk0] at htot; omega
          · rw [hk0] at htot; omega
        exact hsame hex
      have hallev : (∀ k, ev k ∈ T1) ∨ (∀ k, ev k ∈ T2) → IsSinThreeZeroClass n q := by
        intro hall
        right; left; refine ⟨h3n, ?_⟩
        have hq0 := hq 0; have hq1 := hq 1; have hq2 := hq 2
        rcases hall with h1' | h2'
        · have s01 := hstep (ev 0) (ev 1) (h1' 1) (h1' 0) (by simp [ev])
          have s02 := hstep (ev 0) (ev 2) (h1' 2) (h1' 0) (by simp [ev])
          have s12 := hstep (ev 1) (ev 2) (h1' 2) (h1' 1) (by simp [ev])
          have htr := step3_tri hn h3n s01 s02 s12
          rw [hfev 1, hfev 0, hfev 2] at htr
          have hmod_n : ∀ u d : ℕ, u < n → d < n →
              2 * u % (2 * n) = (2 * q 0 + 2 * d) % (2 * n) → u = (q 0 + d) % n := by
            intro u d hu hd he
            rw [mod_eq_lin (by omega) (by omega)] at he
            rcases (show u = q 0 + d ∨ u + n = q 0 + d by omega) with rfl | h
            · exact (Nat.mod_eq_of_lt hu).symm
            · rw [← h, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
          rcases htr with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [show 4 * (n / 3) = 2 * (2 * (n / 3)) by ring] at e2
            exact Or.inl ⟨hmod_n _ _ hq1 (by omega) e1, hmod_n _ _ hq2 (by omega) e2⟩
          · rw [show 4 * (n / 3) = 2 * (2 * (n / 3)) by ring] at e1
            exact Or.inr ⟨hmod_n _ _ hq1 (by omega) e1, hmod_n _ _ hq2 (by omega) e2⟩
        · have s01 := hstep2 (ev 0) (ev 1) (h2' 1) (h2' 0) (by simp [ev])
          have s02 := hstep2 (ev 0) (ev 2) (h2' 2) (h2' 0) (by simp [ev])
          have s12 := hstep2 (ev 1) (ev 2) (h2' 2) (h2' 1) (by simp [ev])
          have htr := step3_tri hn h3n s01 s02 s12
          rw [hfev 1, hfev 0, hfev 2] at htr
          have hmod_n : ∀ u d : ℕ, u < n → d < n →
              2 * u % (2 * n) = (2 * q 0 + 2 * d) % (2 * n) → u = (q 0 + d) % n := by
            intro u d hu hd he
            rw [mod_eq_lin (by omega) (by omega)] at he
            rcases (show u = q 0 + d ∨ u + n = q 0 + d by omega) with rfl | h
            · exact (Nat.mod_eq_of_lt hu).symm
            · rw [← h, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
          rcases htr with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [show 4 * (n / 3) = 2 * (2 * (n / 3)) by ring] at e2
            exact Or.inl ⟨hmod_n _ _ hq1 (by omega) e1, hmod_n _ _ hq2 (by omega) e2⟩
          · rw [show 4 * (n / 3) = 2 * (2 * (n / 3)) by ring] at e1
            exact Or.inr ⟨hmod_n _ _ hq1 (by omega) e1, hmod_n _ _ hq2 (by omega) e2⟩
      have htwoev : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
          ((ev a ∈ T1 ∧ ev b ∈ T1 ∧ od c ∈ T1) ∨ (ev a ∈ T2 ∧ ev b ∈ T2 ∧ od c ∈ T2)) →
          IsSinThreeZeroClass n q := by
        intro a b c hab hac hbc hmem
        have hrel3 : (f (ev b) % M = (f (ev a) + 2 * (n / 3)) % M ∧
            f (od c) % M = (f (ev a) + 4 * (n / 3)) % M) ∨
            (f (ev b) % M = (f (ev a) + 4 * (n / 3)) % M ∧
            f (od c) % M = (f (ev a) + 2 * (n / 3)) % M) := by
          have hne_ab : ev a ≠ ev b := fun h => hab (hev_inj a b h)
          have hne_ac : ev a ≠ od c := hev_ne_od a c
          have hne_bc : ev b ≠ od c := hev_ne_od b c
          rcases hmem with ⟨ha1, hb1, hc1⟩ | ⟨ha2, hb2, hc2⟩
          · have sab := hstep (ev a) (ev b) hb1 ha1 hne_ab
            have sac := hstep (ev a) (od c) hc1 ha1 hne_ac
            have sbc := hstep (ev b) (od c) hc1 hb1 hne_bc
            exact step3_tri hn h3n sab sac sbc
          · have sab := hstep2 (ev a) (ev b) hb2 ha2 hne_ab
            have sac := hstep2 (ev a) (od c) hc2 ha2 hne_ac
            have sbc := hstep2 (ev b) (od c) hc2 hb2 hne_bc
            exact step3_tri hn h3n sab sac sbc
        rw [hfev a, hfev b, hfod c] at hrel3
        exact sin3_twoev_finish hn hq hab hac hbc hrel3 h3n
      have hflip : ∀ k, od k ∈ T1 → ev k ∈ T2 := fun k ho => by
        by_contra he2; exact hsame ⟨k, (hpart (ev k)).mpr he2, ho⟩
      have hflip' : ∀ k, ev k ∈ T1 → od k ∈ T2 := fun k he => by
        by_contra ho2; exact hsame ⟨k, he, (hpart (od k)).mpr ho2⟩
      rcases hone 0 with e0 | o0 <;> rcases hone 1 with e1 | o1 <;> rcases hone 2 with e2 | o2
      · exact hallev (Or.inl fun k => by fin_cases k <;> assumption)
      · exact htwoev 0 1 2 (by simp) (by simp) (by simp)
          (Or.inl ⟨e0, e1, o2⟩)
      · exact htwoev 0 2 1 (by simp) (by simp) (by simp)
          (Or.inl ⟨e0, e2, o1⟩)
      · exact htwoev 1 2 0 (by simp) (by simp) (by simp)
          (Or.inr ⟨hflip 1 o1, hflip 2 o2,
            hflip' 0 e0⟩)
      · exact htwoev 1 2 0 (by simp) (by simp) (by simp)
          (Or.inl ⟨e1, e2, o0⟩)
      · exact htwoev 0 2 1 (by simp) (by simp) (by simp)
          (Or.inr ⟨hflip 0 o0, hflip 2 o2,
            hflip' 1 e1⟩)
      · exact htwoev 0 1 2 (by simp) (by simp) (by simp)
          (Or.inr ⟨hflip 0 o0, hflip 1 o1,
            hflip' 2 e2⟩)
      · exact hallev (Or.inr fun k => by
          fin_cases k
          · exact hflip 0 o0
          · exact hflip 1 o1
          · exact hflip 2 o2)
  · exact sin3_spor_finish hn hq f hneg rfl hβ hspor

private lemma card_fin_lt {M k : ℕ} (hk : k ≤ M) :
    ({q ∈ Finset.univ | q.val < k} : Finset (Fin M)).card = k := by
  have heq : ({q ∈ Finset.univ | q.val < k} : Finset (Fin M)) =
      (Finset.range k).attach.image
        (fun x => ⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.prop) hk⟩) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun hq => ⟨q.val, Finset.mem_range.mpr hq, Fin.ext rfl⟩,
      fun ⟨v, hv, he⟩ => he ▸ Finset.mem_range.mp hv⟩
  rw [heq, Finset.card_image_of_injective _ fun a b h =>
    Subtype.ext (congrArg Fin.val h), Finset.card_attach, Finset.card_range]

private lemma card_fin_le {M k : ℕ} (hk : k < M) :
    ({q ∈ Finset.univ | q.val ≤ k} : Finset (Fin M)).card = k + 1 := by
  have heq : ({q ∈ Finset.univ | q.val ≤ k} : Finset (Fin M)) =
      ({q ∈ Finset.univ | q.val < k + 1} : Finset (Fin M)) := by
    ext q; simp
  rw [heq]; exact card_fin_lt (Nat.succ_le_of_lt hk)

private lemma convex_ball_cplx (z : ℂ) (r : ℝ) : Convex ℝ (Metric.ball z r) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_ball, dist_eq_norm] at hx hy ⊢
  have hsub : a • x + b • y - z = a • (x - z) + b • (y - z) := by
    rw [smul_sub, smul_sub, show a • x - a • z + (b • y - b • z) =
      a • x + b • y - (a • z + b • z) by abel, ← add_smul, hab, one_smul]
  rw [hsub]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · calc ‖a • (x - z) + b • (y - z)‖
        ≤ ‖a • (x - z)‖ + ‖b • (y - z)‖ := norm_add_le _ _
      _ = a * ‖x - z‖ + b * ‖y - z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha'.le, Real.norm_of_nonneg hb]
      _ < a * r + b * r := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left hx ha') (mul_le_mul_of_nonneg_left hy.le hb)
      _ = r := by rw [← add_mul, hab, one_mul]

private def HasOpenConnPart (U : Set ℂ) (c : ℕ) : Prop :=
  ∃ C : Fin c → Set ℂ,
    (∀ i, IsOpen (C i)) ∧
    (∀ i, IsConnected (C i)) ∧
    Pairwise (fun i j => Disjoint (C i) (C j)) ∧
    (⋃ i, C i) = U

private lemma HasOpenConnPart.natCard_components {U : Set ℂ} {c : ℕ}
    (h : HasOpenConnPart U c) : Nat.card (ConnectedComponents ↥U) = c := by
  rcases h with ⟨C, hopen, hconn, hdisj, hcov⟩
  have hsub : ∀ i, C i ⊆ U := fun i z hz => hcov ▸ Set.mem_iUnion.mpr ⟨i, hz⟩
  have hpt : ∀ i : Fin c, ∃ z : ℂ, z ∈ C i := fun i => (hconn i).nonempty
  choose pt hpt using hpt
  let g : Fin c → ConnectedComponents ↥U :=
    fun i => ConnectedComponents.mk ⟨pt i, hsub i (hpt i)⟩
  have hmem_idx : ∀ u : ↥U, ∃ i : Fin c, u.val ∈ C i := fun u => by
    have hu : u.val ∈ ⋃ i, C i := hcov.symm ▸ u.prop
    exact Set.mem_iUnion.mp hu
  have hclopen : ∀ i : Fin c, IsClopen {u : ↥U | u.val ∈ C i} := by
    intro i
    refine ⟨?_, isOpen_induced (hopen i)⟩
    rw [← isOpen_compl_iff]
    have hce : ({u : ↥U | u.val ∈ C i} : Set ↥U)ᶜ = ⋃ j ∈ ({k : Fin c | k ≠ i} : Set (Fin c)),
        {u : ↥U | u.val ∈ C j} := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hni
        rcases hmem_idx u with ⟨j, hj⟩
        exact ⟨j, fun hji => hni (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hi
        exact Set.disjoint_left.mp (hdisj hji) hj hi
    rw [hce]
    exact isOpen_biUnion fun j _ => isOpen_induced (hopen j)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hcc : ⟨pt j, hsub j (hpt j)⟩ ∈ connectedComponent (⟨pt i, hsub i (hpt i)⟩ : ↥U) := by
      rw [← connectedComponent_eq_iff_mem]; exact ConnectedComponents.coe_eq_coe.mp hij.symm
    have hsub_cc : connectedComponent (⟨pt i, hsub i (hpt i)⟩ : ↥U) ⊆
        {u : ↥U | u.val ∈ C i} :=
      IsClopen.connectedComponent_subset (hclopen i) (hpt i)
    exact Set.disjoint_left.mp (hdisj hne) (hsub_cc hcc) (hpt j)
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe x
    rcases hmem_idx u with ⟨i, hi⟩
    refine ⟨i, ConnectedComponents.coe_eq_coe.mpr ?_⟩
    let emb : C i → ↥U := fun w => ⟨w.val, hsub i w.prop⟩
    have hcont : Continuous emb := continuous_subtype_val.subtype_mk _
    let S : Set ↥U := {w : ↥U | w.val ∈ C i}
    have hSpre : IsPreconnected S := by
      intro A B hA hB hSAB hSA hSB
      rcases isOpen_induced_iff.mp hA with ⟨A', hA', rfl⟩
      rcases isOpen_induced_iff.mp hB with ⟨B', hB', rfl⟩
      have hCAB : C i ⊆ A' ∪ B' := fun z hz => hSAB (show (⟨z, hsub i hz⟩ : ↥U) ∈ S from hz)
      rcases hSA with ⟨⟨za, _⟩, hzaC, hzaA⟩
      rcases hSB with ⟨⟨zb, _⟩, hzbC, hzbB⟩
      obtain ⟨z, hzC, hzA, hzB⟩ := (hconn i).isPreconnected A' B' hA' hB' hCAB
        ⟨za, hzaC, hzaA⟩ ⟨zb, hzbC, hzbB⟩
      exact ⟨⟨z, hsub i hzC⟩, hzC, hzA, hzB⟩
    exact (connectedComponent_eq (hSpre.subset_connectedComponent hi (hpt i))).symm
  exact (Nat.card_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩).symm).trans (Nat.card_fin c)

private lemma part_unique_piece {U : Set ℂ} {c : ℕ} {C : Fin c → Set ℂ}
    (hopen : ∀ i, IsOpen (C i)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcov : (⋃ i, C i) = U) {H : Set ℂ} (hHsub : H ⊆ U) (hHconn : IsConnected H) :
    ∃! i : Fin c, H ⊆ C i := by
  rcases hHconn.nonempty with ⟨z₀, hz₀⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ hHsub hz₀)
  refine ⟨i, ?_, fun j hj => ?_⟩
  · let B : Set ℂ := ⋃ j ∈ ({k : Fin c | k ≠ i} : Set (Fin c)), C j
    have hBopen : IsOpen B := isOpen_biUnion fun j _ => hopen j
    have hHB : H ⊆ C i ∪ B := fun z hz => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov.symm ▸ hHsub hz)
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hji, hj⟩)
    have hdCB : Disjoint (C i) B := Set.disjoint_left.mpr fun z hzi hzB => by
      rcases Set.mem_iUnion₂.mp hzB with ⟨j, hji, hzj⟩
      exact Set.disjoint_left.mp (hdisj hji.symm) hzi hzj
    have hsplit : H ⊆ C i ∨ H ⊆ B := by
      by_contra hnot
      have h1 : (H ∩ C i).Nonempty := ⟨z₀, hz₀, hi⟩
      have h2 : (H ∩ B).Nonempty := by
        by_contra he
        refine hnot (Or.inl fun w hw => (hHB hw).elim id fun hwB => (he ⟨w, hw, hwB⟩).elim)
      obtain ⟨w, _, hwC, hwB⟩ := hHconn.isPreconnected (C i) B (hopen i) hBopen hHB h1 h2
      rcases Set.mem_iUnion₂.mp hwB with ⟨j, hji, hwj⟩
      exact Set.disjoint_left.mp (hdisj (Ne.symm hji)) hwC hwj
    rcases hsplit with h1 | h2
    · exact h1
    · exact (Set.disjoint_left.mp hdCB hi (h2 hz₀)).elim
  · by_contra hji
    exact Set.disjoint_left.mp (hdisj hji) (hj hz₀) hi

private def openSlabStrip (I : Set ℝ) (M : ℕ) (sl ic : Fin M → ℝ) (s : Fin (M + 1)) : Set ℂ :=
  {z : ℂ | z.re ∈ I ∧
    (∀ h : 0 < s.val, sl ⟨s.val - 1, by omega⟩ * z.re + ic ⟨s.val - 1, by omega⟩ < z.im) ∧
    (∀ h : s.val < M, z.im < sl ⟨s.val, h⟩ * z.re + ic ⟨s.val, h⟩)}

private lemma openSlabStrip_isOpen {I : Set ℝ} (hI : IsOpen I) (M : ℕ)
    (sl ic : Fin M → ℝ) (s : Fin (M + 1)) : IsOpen (openSlabStrip I M sl ic s) := by
  refine IsOpen.inter (hI.preimage Complex.continuous_re) (IsOpen.inter ?_ ?_)
  · change IsOpen {z : ℂ | ∀ h : 0 < s.val,
      sl ⟨s.val - 1, by omega⟩ * z.re + ic ⟨s.val - 1, by omega⟩ < z.im}
    by_cases h : 0 < s.val
    · rw [show {z : ℂ | ∀ _ : 0 < s.val,
          sl ⟨s.val - 1, by omega⟩ * z.re + ic ⟨s.val - 1, by omega⟩ < z.im} =
          {z : ℂ | sl ⟨s.val - 1, by omega⟩ * z.re + ic ⟨s.val - 1, by omega⟩ < z.im} by
        ext z; exact ⟨fun f => f h, fun f _ => f⟩]
      exact isOpen_lt ((continuous_const.mul Complex.continuous_re).add continuous_const)
        Complex.continuous_im
    · rw [show {z : ℂ | ∀ _ : 0 < s.val,
          sl ⟨s.val - 1, by omega⟩ * z.re + ic ⟨s.val - 1, by omega⟩ < z.im} = Set.univ by
        ext z; exact ⟨fun _ => trivial, fun _ h' => (h h').elim⟩]
      exact isOpen_univ
  · change IsOpen {z : ℂ | ∀ h : s.val < M, z.im < sl ⟨s.val, h⟩ * z.re + ic ⟨s.val, h⟩}
    by_cases h : s.val < M
    · rw [show {z : ℂ | ∀ h' : s.val < M, z.im < sl ⟨s.val, h'⟩ * z.re + ic ⟨s.val, h'⟩} =
          {z : ℂ | z.im < sl ⟨s.val, h⟩ * z.re + ic ⟨s.val, h⟩} by
        ext z; exact ⟨fun f => f h, fun f _ => f⟩]
      exact isOpen_lt Complex.continuous_im
        ((continuous_const.mul Complex.continuous_re).add continuous_const)
    · rw [show {z : ℂ | ∀ h' : s.val < M, z.im < sl ⟨s.val, h'⟩ * z.re + ic ⟨s.val, h'⟩} =
          Set.univ by ext z; exact ⟨fun _ => trivial, fun _ h' => (h h').elim⟩]
      exact isOpen_univ

private lemma openSlabStrip_isConnected {I : Set ℝ} (hIc : Convex ℝ I) (hIne : I.Nonempty)
    {M : ℕ} (sl ic : Fin M → ℝ)
    (hord : ∀ x ∈ I, ∀ q₁ q₂ : Fin M, q₁ < q₂ → sl q₁ * x + ic q₁ < sl q₂ * x + ic q₂)
    (s : Fin (M + 1)) : IsConnected (openSlabStrip I M sl ic s) := by
  refine ⟨?_, (?_ : Convex ℝ (openSlabStrip I M sl ic s)).isPreconnected⟩
  · rcases hIne with ⟨x, hx⟩
    by_cases hlo : 0 < s.val
    · by_cases hhi : s.val < M
      · let y₁ := sl ⟨s.val - 1, by omega⟩ * x + ic ⟨s.val - 1, by omega⟩
        let y₂ := sl ⟨s.val, hhi⟩ * x + ic ⟨s.val, hhi⟩
        have hlt : y₁ < y₂ := hord x hx ⟨s.val - 1, by omega⟩ ⟨s.val, hhi⟩
          (Fin.mk_lt_mk.mpr (by omega))
        exact ⟨⟨x, (y₁ + y₂) / 2⟩, hx, fun _ => by dsimp [y₁, y₂] at hlt ⊢; linarith,
          fun _ => by dsimp [y₁, y₂] at hlt ⊢; linarith⟩
      · let y₁ := sl ⟨s.val - 1, by omega⟩ * x + ic ⟨s.val - 1, by omega⟩
        exact ⟨⟨x, y₁ + 1⟩, hx, fun _ => by dsimp [y₁]; linarith, fun h => (hhi h).elim⟩
    · by_cases hhi : s.val < M
      · let y₂ := sl ⟨s.val, hhi⟩ * x + ic ⟨s.val, hhi⟩
        exact ⟨⟨x, y₂ - 1⟩, hx, fun h => (hlo h).elim, fun _ => by dsimp [y₂]; linarith⟩
      · exact ⟨⟨x, 0⟩, hx, fun h => (hlo h).elim, fun h => (hhi h).elim⟩
  · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp
    have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · rw [hre]; exact hIc hz₁.1 hz₂.1 ha hb hab
    · rw [hre, him]
      have h1 := hz₁.2.1 h; have h2 := hz₂.2.1 h
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using h2
      · have u1 := mul_lt_mul_of_pos_left h1 ha'
        have u2 := mul_le_mul_of_nonneg_left h2.le hb
        have eq1 : sl ⟨s.val - 1, by omega⟩ * (a * z₁.re + b * z₂.re) +
            ic ⟨s.val - 1, by omega⟩ =
            a * (sl ⟨s.val - 1, by omega⟩ * z₁.re + ic ⟨s.val - 1, by omega⟩) +
            b * (sl ⟨s.val - 1, by omega⟩ * z₂.re + ic ⟨s.val - 1, by omega⟩) := by
          linear_combination -ic ⟨s.val - 1, by omega⟩ * hab
        linarith
    · rw [hre, him]
      have h1 := hz₁.2.2 h; have h2 := hz₂.2.2 h
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using h2
      · have u1 := mul_lt_mul_of_pos_left h1 ha'
        have u2 := mul_le_mul_of_nonneg_left h2.le hb
        have eq1 : sl ⟨s.val, h⟩ * (a * z₁.re + b * z₂.re) + ic ⟨s.val, h⟩ =
            a * (sl ⟨s.val, h⟩ * z₁.re + ic ⟨s.val, h⟩) +
            b * (sl ⟨s.val, h⟩ * z₂.re + ic ⟨s.val, h⟩) := by
          linear_combination -ic ⟨s.val, h⟩ * hab
        linarith

private lemma openSlabStrip_disjoint {I : Set ℝ} {M : ℕ} (sl ic : Fin M → ℝ)
    (hord : ∀ x ∈ I, ∀ q₁ q₂ : Fin M, q₁ < q₂ → sl q₁ * x + ic q₁ < sl q₂ * x + ic q₂) :
    Pairwise fun s₁ s₂ : Fin (M + 1) =>
      Disjoint (openSlabStrip I M sl ic s₁) (openSlabStrip I M sl ic s₂) := by
  intro s₁ s₂ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this hne.symm hz₂ hz₁ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h1M : s₁.val < M := by omega
  have h20 : 0 < s₂.val := by omega
  have hu := hz₁.2.2 h1M
  have hl := hz₂.2.1 h20
  have hle : sl ⟨s₁.val, h1M⟩ * z.re + ic ⟨s₁.val, h1M⟩ ≤
      sl ⟨s₂.val - 1, by omega⟩ * z.re + ic ⟨s₂.val - 1, by omega⟩ := by
    by_cases he : s₁.val = s₂.val - 1
    · have : (⟨s₁.val, h1M⟩ : Fin M) = ⟨s₂.val - 1, by omega⟩ := Fin.ext he
      rw [this]
    · exact (hord z.re hz₁.1 _ _ (Fin.mk_lt_mk.mpr (by omega))).le
  linarith

private lemma openSlabStrip_cover {I : Set ℝ} {M : ℕ} (sl ic : Fin M → ℝ)
    (hord : ∀ x ∈ I, ∀ q₁ q₂ : Fin M, q₁ < q₂ → sl q₁ * x + ic q₁ < sl q₂ * x + ic q₂)
    {z : ℂ} (hzI : z.re ∈ I) (hznot : ∀ q : Fin M, z.im ≠ sl q * z.re + ic q) :
    ∃ s : Fin (M + 1), z ∈ openSlabStrip I M sl ic s := by
  classical
  let below : Finset (Fin M) := {q ∈ Finset.univ | sl q * z.re + ic q < z.im}
  refine ⟨⟨below.card, Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))⟩,
    hzI, fun h0 => ?_, fun hM => ?_⟩
  · have hdown : ∀ q₁ q₂ : Fin M, q₁ < q₂ → q₂ ∈ below → q₁ ∈ below := fun q₁ q₂ hlt h2 =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (hord z.re hzI q₁ q₂ hlt) (Finset.mem_filter.mp h2).2⟩
    by_contra hnot
    have hsub : below ⊆ ({q ∈ Finset.univ | q.val < below.card - 1} : Finset (Fin M)) := by
      intro q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hbm : below.card - 1 < M := by omega
      let q0 : Fin M := ⟨below.card - 1, hbm⟩
      have hle' : q0 ≤ q := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge)
      have hmem : q0 ∈ below :=
        (eq_or_lt_of_le hle').elim (fun he => by rwa [he]) (fun hl => hdown _ _ hl hq)
      exact hnot (Finset.mem_filter.mp hmem).2
    have hbl : below.card ≤ M := le_trans (Finset.card_le_univ below) (by simp)
    have hcl := Finset.card_le_card hsub
    rw [card_fin_lt (le_trans (Nat.sub_le _ _) hbl)] at hcl
    exact absurd hcl (Nat.not_le.mpr (Nat.sub_lt ‹0 < below.card› (by norm_num)))
  · by_contra hnot
    have hlt' : sl ⟨below.card, hM⟩ * z.re + ic ⟨below.card, hM⟩ < z.im :=
      lt_of_le_of_ne (not_lt.mp hnot) (hznot _).symm
    have hsup : ({q ∈ Finset.univ | q.val ≤ below.card} : Finset (Fin M)) ⊆ below := by
      intro q hq
      have hle' : q.val ≤ below.card := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases eq_or_lt_of_le hle' with he | hl
      · have : q = ⟨below.card, hM⟩ := Fin.ext he; rwa [this]
      · exact lt_trans (hord z.re hzI q ⟨below.card, hM⟩ (Fin.mk_lt_mk.mpr hl)) hlt'
    have hcard_gt : ({q ∈ Finset.univ | q.val ≤ below.card} : Finset (Fin M)).card =
        below.card + 1 := by
      have : ({q ∈ Finset.univ | q.val ≤ below.card} : Finset (Fin M)) =
          (Finset.range (below.card + 1)).attach.image
            (fun x => ⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.prop)
              (Nat.succ_le_of_lt ‹below.card < M›)⟩) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun hq => ⟨q.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hq), rfl⟩,
          fun ⟨v, hv, he⟩ => he ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)⟩
      rw [this, Finset.card_image_of_injective _ fun a b h =>
        Subtype.ext (congrArg Fin.val h), Finset.card_attach, Finset.card_range]
    have := Finset.card_le_card hsup
    omega

private structure SweepGraph where
  K : ℕ
  F : ℕ
  hK : 0 < K
  vpt : Fin K → ℂ
  hvx : StrictMono fun k => (vpt k).re
  lo : Fin F → Option (Fin K)
  hi : Fin F → Option (Fin K)
  sl : Fin F → ℝ
  ic : Fin F → ℝ
  hord : ∀ (e : Fin F) (u v : Fin K), lo e = some u → hi e = some v → u < v
  hlo : ∀ (e : Fin F) (u : Fin K), lo e = some u → sl e * (vpt u).re + ic e = (vpt u).im
  hhi : ∀ (e : Fin F) (v : Fin K), hi e = some v → sl e * (vpt v).re + ic e = (vpt v).im
  hdisj : ∀ e₁ e₂ : Fin F, e₁ ≠ e₂ → ∀ x : ℝ,
    ((∀ u, lo e₁ = some u → (vpt u).re < x) ∧ (∀ v, hi e₁ = some v → x < (vpt v).re)) →
    ((∀ u, lo e₂ = some u → (vpt u).re < x) ∧ (∀ v, hi e₂ = some v → x < (vpt v).re)) →
    sl e₁ * x + ic e₁ ≠ sl e₂ * x + ic e₂
  havoid : ∀ (e : Fin F) (k : Fin K),
    ((∀ u, lo e = some u → (vpt u).re < (vpt k).re) ∧
     (∀ v, hi e = some v → (vpt k).re < (vpt v).re)) →
    sl e * (vpt k).re + ic e ≠ (vpt k).im
  hout : ∀ k : Fin K, ∃ e : Fin F, lo e = some k

private def SweepGraph.active (G : SweepGraph) (e : Fin G.F) (x : ℝ) : Prop :=
  (∀ u, G.lo e = some u → (G.vpt u).re < x) ∧ (∀ v, G.hi e = some v → x < (G.vpt v).re)

private def SweepGraph.carrier (G : SweepGraph) : Set ℂ :=
  {z : ℂ | (∃ k : Fin G.K, z = G.vpt k) ∨
    ∃ e : Fin G.F, G.active e z.re ∧ z.im = G.sl e * z.re + G.ic e}

private lemma SweepGraph.isClosed_carrier (G : SweepGraph) : IsClosed G.carrier := by
  have heq : G.carrier = (⋃ k : Fin G.K, {G.vpt k}) ∪
      ⋃ e : Fin G.F, {z : ℂ |
        (∀ u, G.lo e = some u → (G.vpt u).re ≤ z.re) ∧
        (∀ v, G.hi e = some v → z.re ≤ (G.vpt v).re) ∧
        z.im = G.sl e * z.re + G.ic e} := by
    ext z
    simp only [SweepGraph.carrier, SweepGraph.active, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨e, ⟨h1, h2⟩, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, fun u hu => (h1 u hu).le, fun v hv => (h2 v hv).le, h3⟩
    · rintro (h | ⟨e, h1, h2, h3⟩)
      · exact Or.inl h
      · by_cases hlu : ∃ u, G.lo e = some u ∧ z.re = (G.vpt u).re
        · rcases hlu with ⟨u, hu, hre⟩
          exact Or.inl ⟨u, Complex.ext hre (by rw [h3, hre, G.hlo e u hu])⟩
        · by_cases hhv : ∃ v, G.hi e = some v ∧ z.re = (G.vpt v).re
          · rcases hhv with ⟨v, hv, hre⟩
            exact Or.inl ⟨v, Complex.ext hre (by rw [h3, hre, G.hhi e v hv])⟩
          · exact Or.inr ⟨e, ⟨fun u hu => lt_of_le_of_ne (h1 u hu) fun he => hlu ⟨u, hu, he.symm⟩,
              fun v hv => lt_of_le_of_ne (h2 v hv) fun he => hhv ⟨v, hv, he⟩⟩, h3⟩
  rw [heq]
  refine (isClosed_iUnion_of_finite fun _ => isClosed_singleton).union
    (isClosed_iUnion_of_finite fun e => IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · change IsClosed {z : ℂ | ∀ u', G.lo e = some u' → (G.vpt u').re ≤ z.re}
    cases h : G.lo e with
    | none =>
      rw [show {z : ℂ | ∀ u', (none : Option (Fin G.K)) = some u' → (G.vpt u').re ≤ z.re} =
        Set.univ by ext z; simp]; exact isClosed_univ
    | some u =>
      rw [show {z : ℂ | ∀ u', some u = some u' → (G.vpt u').re ≤ z.re} =
        {z : ℂ | (G.vpt u).re ≤ z.re} by ext z; simp]
      exact isClosed_le continuous_const Complex.continuous_re
  · change IsClosed {z : ℂ | ∀ v', G.hi e = some v' → z.re ≤ (G.vpt v').re}
    cases h : G.hi e with
    | none =>
      rw [show {z : ℂ | ∀ v', (none : Option (Fin G.K)) = some v' → z.re ≤ (G.vpt v').re} =
        Set.univ by ext z; simp]; exact isClosed_univ
    | some v =>
      rw [show {z : ℂ | ∀ v', some v = some v' → z.re ≤ (G.vpt v').re} =
        {z : ℂ | z.re ≤ (G.vpt v).re} by ext z; simp]
      exact isClosed_le Complex.continuous_re continuous_const
  · exact isClosed_eq Complex.continuous_im
      ((continuous_const.mul Complex.continuous_re).add continuous_const)

private lemma SweepGraph.sort_active (G : SweepGraph) (A : Finset (Fin G.F)) {I : Set ℝ}
    (hIc : Convex ℝ I) {xm : ℝ} (hxm : xm ∈ I)
    (hact : ∀ x ∈ I, ∀ e : Fin G.F, G.active e x ↔ e ∈ A) :
    ∃ g : Fin A.card ≃ ↥A,
      ∀ x ∈ I, ∀ q₁ q₂ : Fin A.card, q₁ < q₂ →
        G.sl (g q₁).val * x + G.ic (g q₁).val < G.sl (g q₂).val * x + G.ic (g q₂).val := by
  let valm : ↥A → ℝ := fun e => G.sl e.val * xm + G.ic e.val
  have hinj : Function.Injective valm := fun e₁ e₂ heq => by
    by_contra hne
    exact G.hdisj e₁.val e₂.val (fun h => hne (Subtype.ext h)) xm
      ((hact xm hxm e₁.val).mpr e₁.prop) ((hact xm hxm e₂.val).mpr e₂.prop) heq
  let S : Finset ℝ := Finset.univ.image valm
  have hScard : S.card = A.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  let iso := S.orderIsoOfFin hScard
  have hmem : ∀ q : Fin A.card, ∃ e : ↥A, valm e = (iso q).val := fun q => by
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp (iso q).prop
    exact ⟨e, he⟩
  choose gfun hgfun using hmem
  have hginj : Function.Injective gfun := fun q₁ q₂ h =>
    iso.injective (Subtype.ext ((hgfun q₁).symm.trans ((congrArg valm h).trans (hgfun q₂))))
  let g : Fin A.card ≃ ↥A := Equiv.ofBijective gfun
    ((Fintype.bijective_iff_injective_and_card gfun).mpr ⟨hginj, by simp⟩)
  refine ⟨g, fun x hx q₁ q₂ hlt => ?_⟩
  have hlt_xm : G.sl (g q₁).val * xm + G.ic (g q₁).val <
      G.sl (g q₂).val * xm + G.ic (g q₂).val := by
    change valm (gfun q₁) < valm (gfun q₂)
    rw [hgfun q₁, hgfun q₂]
    exact iso.strictMono hlt
  by_contra hge
  have hne_e : (g q₁).val ≠ (g q₂).val := fun h =>
    hlt.ne (g.injective (Subtype.ext h))
  have hne_x : G.sl (g q₁).val * x + G.ic (g q₁).val ≠
      G.sl (g q₂).val * x + G.ic (g q₂).val :=
    G.hdisj _ _ hne_e x ((hact x hx _).mpr (g q₁).prop) ((hact x hx _).mpr (g q₂).prop)
  have hgt_x : G.sl (g q₂).val * x + G.ic (g q₂).val <
      G.sl (g q₁).val * x + G.ic (g q₁).val := lt_of_le_of_ne (not_lt.mp hge) hne_x.symm
  let d_xm := (G.sl (g q₂).val * xm + G.ic (g q₂).val) -
    (G.sl (g q₁).val * xm + G.ic (g q₁).val)
  let d_x := (G.sl (g q₁).val * x + G.ic (g q₁).val) -
    (G.sl (g q₂).val * x + G.ic (g q₂).val)
  have hd1 : 0 < d_xm := by dsimp [d_xm]; linarith
  have hd2 : 0 < d_x := by dsimp [d_x]; linarith
  let t : ℝ := d_xm / (d_xm + d_x)
  let xc : ℝ := (1 - t) * xm + t * x
  have ht0 : 0 ≤ t := div_nonneg hd1.le (by linarith)
  have ht1 : 0 ≤ 1 - t := by
    rw [show 1 - t = d_x / (d_xm + d_x) by dsimp [t]; field_simp; ring]
    exact div_nonneg hd2.le (by linarith)
  have hxc : xc ∈ I := hIc hxm hx ht1 ht0 (by ring)
  have heq_xc : G.sl (g q₁).val * xc + G.ic (g q₁).val =
      G.sl (g q₂).val * xc + G.ic (g q₂).val := by
    have hden : d_xm + d_x ≠ 0 := by linarith
    refine mul_right_cancel₀ hden ?_
    have ht : t * (d_xm + d_x) = d_xm := div_mul_cancel₀ d_xm hden
    have hxc' : xc * (d_xm + d_x) = d_x * xm + d_xm * x := by
      dsimp only [xc]; linear_combination (x - xm) * ht
    calc (G.sl (g q₁).val * xc + G.ic (g q₁).val) * (d_xm + d_x)
        = G.sl (g q₁).val * (xc * (d_xm + d_x)) + G.ic (g q₁).val * (d_xm + d_x) := by ring
      _ = G.sl (g q₂).val * (xc * (d_xm + d_x)) + G.ic (g q₂).val * (d_xm + d_x) := by
          rw [hxc']; dsimp only [d_xm, d_x]; ring
      _ = (G.sl (g q₂).val * xc + G.ic (g q₂).val) * (d_xm + d_x) := by ring
  exact G.hdisj _ _ hne_e xc ((hact xc hxc _).mpr (g q₁).prop)
    ((hact xc hxc _).mpr (g q₂).prop) heq_xc

private lemma card_born_eq_sub_one {M : ℕ} (P : Fin M → Prop) [DecidablePred P]
    (hconv : ∀ a b c : Fin M, a ≤ b → b ≤ c → P a → P c → P b)
    (hne : ∃ q : Fin M, P q) :
    ({s : Fin (M + 1) | ∃ (h1 : 0 < s.val) (h2 : s.val < M),
      P ⟨s.val - 1, by omega⟩ ∧ P ⟨s.val, h2⟩} : Finset (Fin (M + 1))).card =
      ({q : Fin M | P q} : Finset (Fin M)).card - 1 := by
  let S : Finset (Fin M) := {q ∈ Finset.univ | P q}
  have hSne : S.Nonempty := by
    rcases hne with ⟨q, hq⟩; exact ⟨q, Finset.mem_filter.mpr ⟨by simp, hq⟩⟩
  let qmax : Fin M := S.max' hSne
  have hqmax : P qmax := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  let B : Finset (Fin (M + 1)) := {s ∈ Finset.univ | ∃ (h1 : 0 < s.val) (h2 : s.val < M),
    P ⟨s.val - 1, by omega⟩ ∧ P ⟨s.val, h2⟩}
  let T : Finset (Fin M) := S.erase qmax
  have hbij : B.card = T.card := by
    refine Finset.card_bij (fun (s : Fin (M + 1)) hs =>
      ⟨s.val - 1, by rcases (Finset.mem_filter.mp hs).2 with ⟨_, _, _⟩; omega⟩) ?_ ?_ ?_
    · intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨h1, h2, hp1, hp2⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨by simp, hp1⟩⟩
      have hle : (⟨s.val, h2⟩ : Fin M) ≤ qmax :=
        Finset.le_max' S _ (Finset.mem_filter.mpr ⟨by simp, hp2⟩)
      intro he
      have := congrArg Fin.val he; dsimp at this
      have : s.val ≤ qmax.val := hle
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rcases (Finset.mem_filter.mp hs₁).2 with ⟨h1, _, _⟩
      rcases (Finset.mem_filter.mp hs₂).2 with ⟨h2, _, _⟩
      have := congrArg Fin.val heq; dsimp at this
      exact Fin.ext (by omega)
    · intro q hq
      have hqne : q ≠ qmax := (Finset.mem_erase.mp hq).1
      have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
      have hqlt : q < qmax := lt_of_le_of_ne (Finset.le_max' S q hqS) hqne
      have h1M : q.val + 1 < M := by have := qmax.isLt; omega
      have hqP : P q := (Finset.mem_filter.mp hqS).2
      have hqv : q.val < qmax.val := hqlt
      have hq1P : P ⟨q.val + 1, h1M⟩ :=
        hconv q ⟨q.val + 1, h1M⟩ qmax (Fin.mk_le_mk.mpr (Nat.le_succ _))
          (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hqv)) hqP hqmax
      refine ⟨⟨q.val + 1, Nat.lt_succ_of_lt h1M⟩, Finset.mem_filter.mpr ⟨by simp,
        ⟨Nat.succ_pos _, h1M, by simpa using hqP, hq1P⟩⟩, Fin.ext (by simp)⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.max'_mem S hSne)]

private lemma SweepGraph.sweep_step (G : SweepGraph) (k : Fin G.K) {c : ℕ}
    (hprev : HasOpenConnPart {z ∈ G.carrierᶜ | z.re < (G.vpt k).re} c) :
    HasOpenConnPart
      {z ∈ G.carrierᶜ | ∀ h : k.val + 1 < G.K, z.re < (G.vpt ⟨k.val + 1, h⟩).re}
      (c + (({e ∈ Finset.univ | G.lo e = some k} : Finset (Fin G.F)).card - 1)) := by
  classical
  let xk : ℝ := (G.vpt k).re
  let yk : ℝ := (G.vpt k).im
  let U : Set ℂ := {z ∈ G.carrierᶜ | z.re < xk}
  let U' : Set ℂ := {z ∈ G.carrierᶜ | ∀ h : k.val + 1 < G.K, z.re < (G.vpt ⟨k.val + 1, h⟩).re}
  let IR : Set ℝ := {x : ℝ | xk < x ∧ ∀ h : k.val + 1 < G.K, x < (G.vpt ⟨k.val + 1, h⟩).re}
  have hIR_open : IsOpen IR := by
    by_cases h : k.val + 1 < G.K
    · have : IR = Set.Ioo xk (G.vpt ⟨k.val + 1, h⟩).re := by
        ext x; exact ⟨fun ⟨a, b⟩ => ⟨a, b h⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩
      rw [this]; exact isOpen_Ioo
    · have : IR = Set.Ioi xk := by ext x; simp [IR, h]
      rw [this]; exact isOpen_Ioi
  have hIR_conv : Convex ℝ IR := by
    by_cases h : k.val + 1 < G.K
    · have : IR = Set.Ioo xk (G.vpt ⟨k.val + 1, h⟩).re := by
        ext x; exact ⟨fun ⟨a, b⟩ => ⟨a, b h⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩
      rw [this]; exact convex_Ioo _ _
    · have : IR = Set.Ioi xk := by ext x; simp [IR, h]
      rw [this]; exact convex_Ioi _
  let xm : ℝ := if h : k.val + 1 < G.K then (xk + (G.vpt ⟨k.val + 1, h⟩).re) / 2 else xk + 1
  have hxm : xm ∈ IR := by
    by_cases h : k.val + 1 < G.K
    · have hlt : xk < (G.vpt ⟨k.val + 1, h⟩).re := G.hvx (Fin.mk_lt_mk.mpr (by omega))
      refine ⟨?_, fun _ => ?_⟩ <;> (simp only [xm, dif_pos h]; linarith)
    · refine ⟨?_, fun h' => (h h').elim⟩; simp only [xm, dif_neg h]; linarith
  let AR : Finset (Fin G.F) :=
    {e ∈ Finset.univ | (∀ u, G.lo e = some u → u ≤ k) ∧ (∀ v, G.hi e = some v → k < v)}
  have hact_IR : ∀ x ∈ IR, ∀ e : Fin G.F, G.active e x ↔ e ∈ AR := by
    intro x ⟨hx1, hx2⟩ e
    simp only [SweepGraph.active, AR, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hl, hh⟩ => ⟨fun u hu => ?_, fun v hv => ?_⟩,
      fun ⟨hl, hh⟩ => ⟨fun u hu => ?_, fun v hv => ?_⟩⟩
    · by_contra hgt
      have hku : k.val + 1 ≤ u.val := by have := not_le.mp hgt; omega
      have hlt' : k.val + 1 < G.K := lt_of_le_of_lt hku u.isLt
      have hle' : (G.vpt ⟨k.val + 1, hlt'⟩).re ≤ (G.vpt u).re :=
        G.hvx.monotone (Fin.mk_le_mk.mpr hku)
      linarith [hl u hu, hx2 hlt']
    · by_contra hle
      have : (G.vpt v).re ≤ xk := G.hvx.monotone (not_lt.mp hle)
      linarith [hh v hv]
    · exact lt_of_le_of_lt (G.hvx.monotone (hl u hu)) hx1
    · have hkv : k.val + 1 ≤ v.val := hh v hv
      have hlt' : k.val + 1 < G.K := lt_of_le_of_lt hkv v.isLt
      exact lt_of_lt_of_le (hx2 hlt') (G.hvx.monotone (Fin.mk_le_mk.mpr hkv))
  obtain ⟨g, hg_ord⟩ := G.sort_active AR hIR_conv hxm hact_IR
  let M : ℕ := AR.card
  let sl : Fin M → ℝ := fun q => G.sl (g q).val
  let ic : Fin M → ℝ := fun q => G.ic (g q).val
  let P : Fin M → Prop := fun q => G.lo (g q).val = some k
  have hact_xk : ∀ q : Fin M, ¬ P q → G.active (g q).val xk := by
    intro q hnp
    obtain ⟨hl, hh⟩ := (Finset.mem_filter.mp (g q).prop).2
    exact ⟨fun u hu => G.hvx (lt_of_le_of_ne (hl u hu) fun he => hnp (by subst he; exact hu)),
      fun v hv => G.hvx (hh v hv)⟩
  have hval_eq_yk : ∀ q : Fin M, sl q * xk + ic q = yk ↔ P q := by
    intro q
    exact ⟨fun he => by by_contra hnp; exact G.havoid _ k (hact_xk q hnp) he,
      fun hp => G.hlo _ k hp⟩
  have hmono_xk : ∀ q₁ q₂ : Fin M, q₁ < q₂ → sl q₁ * xk + ic q₁ ≤ sl q₂ * xk + ic q₂ := by
    intro q₁ q₂ hlt
    by_contra hgt
    let d0 := (sl q₁ * xk + ic q₁) - (sl q₂ * xk + ic q₂)
    let dm := (sl q₂ * xm + ic q₂) - (sl q₁ * xm + ic q₁)
    have hd0 : 0 < d0 := by dsimp [d0]; linarith
    have hdm : 0 < dm := by dsimp [dm]; linarith [hg_ord xm hxm q₁ q₂ hlt]
    let t : ℝ := d0 / (d0 + dm)
    have ht0 : 0 < t := div_pos hd0 (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let xc : ℝ := (1 - t) * xk + t * xm
    have hxc : xc ∈ IR := by
      refine ⟨by dsimp [xc]; nlinarith [hxm.1], fun h => ?_⟩
      dsimp [xc]; nlinarith [hxm.1, hxm.2 h]
    have hlt_c := hg_ord xc hxc q₁ q₂ hlt
    have heq_c : sl q₁ * xc + ic q₁ = sl q₂ * xc + ic q₂ := by
      have hden : d0 + dm ≠ 0 := by linarith
      refine mul_right_cancel₀ hden ?_
      have ht : t * (d0 + dm) = d0 := div_mul_cancel₀ d0 hden
      have hxc' : xc * (d0 + dm) = (d0 + dm) * xk + d0 * (xm - xk) := by
        dsimp only [xc]; linear_combination (xm - xk) * ht
      calc (sl q₁ * xc + ic q₁) * (d0 + dm)
          = sl q₁ * (xc * (d0 + dm)) + ic q₁ * (d0 + dm) := by ring
        _ = (sl q₂ * (xc * (d0 + dm)) + ic q₂ * (d0 + dm)) := by
            rw [hxc']; dsimp only [d0, dm]; ring
        _ = (sl q₂ * xc + ic q₂) * (d0 + dm) := by ring
    linarith
  have hstrict_xk : ∀ q₁ q₂ : Fin M, q₁ < q₂ → ¬ (P q₁ ∧ P q₂) →
      sl q₁ * xk + ic q₁ < sl q₂ * xk + ic q₂ := by
    intro q₁ q₂ hlt hnot
    refine lt_of_le_of_ne (hmono_xk q₁ q₂ hlt) fun heq => hnot ?_
    by_cases hp1 : P q₁
    · exact ⟨hp1, (hval_eq_yk q₂).mp (heq.symm.trans ((hval_eq_yk q₁).mpr hp1))⟩
    · by_cases hp2 : P q₂
      · exact ⟨(hval_eq_yk q₁).mp (heq.trans ((hval_eq_yk q₂).mpr hp2)), hp2⟩
      · exact (G.hdisj _ _ (fun h => hlt.ne (g.injective (Subtype.ext h))) xk
          (hact_xk q₁ hp1) (hact_xk q₂ hp2) heq).elim
  have hP_conv : ∀ a b d : Fin M, a ≤ b → b ≤ d → P a → P d → P b := by
    intro a b d hab hbd ha hd
    have h1 : yk ≤ sl b * xk + ic b := by
      rw [← (hval_eq_yk a).mpr ha]
      exact (eq_or_lt_of_le hab).elim (fun h => by rw [h]) (hmono_xk a b)
    have h2 : sl b * xk + ic b ≤ yk := by
      rw [← (hval_eq_yk d).mpr hd]
      exact (eq_or_lt_of_le hbd).elim (fun h => by rw [h]) (hmono_xk b d)
    exact (hval_eq_yk b).mp (le_antisymm h2 h1)
  let outSet : Finset (Fin G.F) := {e ∈ Finset.univ | G.lo e = some k}
  have hout_sub : ∀ e ∈ outSet, e ∈ AR := fun e he => by
    have hlo_e : G.lo e = some k := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨by simp,
      fun u hu => by cases hlo_e.symm.trans hu; exact le_rfl,
      fun v hv => G.hord e k v hlo_e hv⟩
  have hP_card : ({q ∈ Finset.univ | P q} : Finset (Fin M)).card = outSet.card := by
    refine Finset.card_bij (fun q _ => (g q).val)
      (fun q hq => Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hq).2⟩)
      (fun q₁ _ q₂ _ h => g.injective (Subtype.ext h))
      (fun e he => ⟨g.symm ⟨e, hout_sub e he⟩,
        Finset.mem_filter.mpr ⟨by simp, by simp [P, (Finset.mem_filter.mp he).2]⟩, by simp⟩)
  obtain ⟨e₀, he₀⟩ := G.hout k
  have hq₀_mem : e₀ ∈ AR := hout_sub e₀ (Finset.mem_filter.mpr ⟨by simp, he₀⟩)
  let q₀ : Fin M := g.symm ⟨e₀, hq₀_mem⟩
  have hq₀P : P q₀ := by simp [P, q₀, he₀]
  let isBorn : Fin (M + 1) → Prop := fun s =>
    ∃ (h1 : 0 < s.val) (h2 : s.val < M), P ⟨s.val - 1, by omega⟩ ∧ P ⟨s.val, h2⟩
  let bornFin : Finset (Fin (M + 1)) := {s ∈ Finset.univ | isBorn s}
  have hborn_card : bornFin.card = outSet.card - 1 :=
    (card_born_eq_sub_one P hP_conv ⟨q₀, hq₀P⟩).trans (by rw [hP_card])
  let Vert : Fin (M + 1) → Set ℂ := fun s =>
    {z : ℂ | z.re = xk ∧
      (∀ h : 0 < s.val, sl ⟨s.val - 1, by omega⟩ * xk + ic ⟨s.val - 1, by omega⟩ < z.im) ∧
      (∀ h : s.val < M, z.im < sl ⟨s.val, h⟩ * xk + ic ⟨s.val, h⟩)}
  let SR : Fin (M + 1) → Set ℂ := fun s => openSlabStrip IR M sl ic s
  have hVert_conn : ∀ s : Fin (M + 1), ¬ isBorn s → IsConnected (Vert s) := by
    intro s hnb
    have hst : ∀ (h1 : 0 < s.val) (h2 : s.val < M),
        sl ⟨s.val - 1, by omega⟩ * xk + ic ⟨s.val - 1, by omega⟩ <
          sl ⟨s.val, h2⟩ * xk + ic ⟨s.val, h2⟩ := fun h1 h2 =>
      hstrict_xk _ _ (Fin.mk_lt_mk.mpr (by omega)) fun hp => hnb ⟨h1, h2, hp.1, hp.2⟩
    refine ⟨?_, ?_⟩
    · by_cases h1 : 0 < s.val
      · by_cases h2 : s.val < M
        · have hl := hst h1 h2
          exact ⟨⟨xk, (sl ⟨s.val - 1, by omega⟩ * xk + ic ⟨s.val - 1, by omega⟩ +
            (sl ⟨s.val, h2⟩ * xk + ic ⟨s.val, h2⟩)) / 2⟩, rfl,
            fun _ => by dsimp; linarith, fun _ => by dsimp; linarith⟩
        · exact ⟨⟨xk, sl ⟨s.val - 1, by omega⟩ * xk + ic ⟨s.val - 1, by omega⟩ + 1⟩, rfl,
            fun _ => by dsimp; linarith, fun h => (h2 h).elim⟩
      · by_cases h2 : s.val < M
        · exact ⟨⟨xk, sl ⟨s.val, h2⟩ * xk + ic ⟨s.val, h2⟩ - 1⟩, rfl,
            fun h => (h1 h).elim, fun _ => by dsimp; linarith⟩
        · exact (h2 (by have := q₀.isLt; omega)).elim
    · have hcv : Convex ℝ (Vert s) := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        refine ⟨by simp [hz₁.1, hz₂.1]; linear_combination xk * hab, fun h => ?_, fun h => ?_⟩
        · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
          have c1 := hz₁.2.1 h; have c2 := hz₂.2.1 h
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simpa using c2
          · have m1 := mul_lt_mul_of_pos_left c1 ha'
            have m2 := mul_le_mul_of_nonneg_left c2.le hb
            have h12 := add_lt_add_of_lt_of_le m1 m2
            rwa [← add_mul, hab, one_mul] at h12
        · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
          have c1 := hz₁.2.2 h; have c2 := hz₂.2.2 h
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simpa using c2
          · have m1 := mul_lt_mul_of_pos_left c1 ha'
            have m2 := mul_le_mul_of_nonneg_left c2.le hb
            have h12 := add_lt_add_of_lt_of_le m1 m2
            rwa [← add_mul, hab, one_mul] at h12
      exact hcv.isPreconnected
  have hVert_not_car : ∀ s : Fin (M + 1), ∀ z ∈ Vert s, z ∉ G.carrier := by
    intro s z ⟨hzx, hzl, hzu⟩ hcar
    rcases hcar with ⟨k', rfl⟩ | ⟨e, hact_e, hzim⟩
    · have hkk : k' = k := G.hvx.injective hzx
      subst hkk
      have hy0 : sl q₀ * xk + ic q₀ = yk := (hval_eq_yk q₀).mpr hq₀P
      by_cases hle : s.val ≤ q₀.val
      · have hltM : s.val < M := lt_of_le_of_lt hle q₀.isLt
        have hu := hzu hltM
        have hm : sl ⟨s.val, hltM⟩ * xk + ic ⟨s.val, hltM⟩ ≤ yk := by
          rw [← hy0]
          exact (eq_or_lt_of_le hle).elim
            (fun he => by rw [show (⟨s.val, hltM⟩ : Fin M) = q₀ from Fin.ext he])
            (fun hl => hmono_xk _ _ (Fin.mk_lt_mk.mpr hl))
        change yk < _ at hu; linarith
      · have h0 : 0 < s.val := by omega
        have hl := hzl h0
        have hm : yk ≤ sl ⟨s.val - 1, by omega⟩ * xk + ic ⟨s.val - 1, by omega⟩ := by
          rw [← hy0]
          have hqle : q₀.val ≤ s.val - 1 := by omega
          exact (eq_or_lt_of_le hqle).elim
            (fun he => by rw [show q₀ = ⟨s.val - 1, by omega⟩ from Fin.ext he])
            (fun hlt' => hmono_xk _ _ (Fin.mk_lt_mk.mpr hlt'))
        change _ < yk at hl; linarith
    · rw [hzx] at hact_e hzim
      have heAR : e ∈ AR := Finset.mem_filter.mpr ⟨by simp,
        fun u hu => (G.hvx.lt_iff_lt.mp (hact_e.1 u hu)).le,
        fun v hv => G.hvx.lt_iff_lt.mp (hact_e.2 v hv)⟩
      let q : Fin M := g.symm ⟨e, heAR⟩
      have hqe : sl q * xk + ic q = z.im := by simp [sl, ic, q, hzim]
      by_cases hle : s.val ≤ q.val
      · have hltM : s.val < M := lt_of_le_of_lt hle q.isLt
        have hu := hzu hltM
        have hm : sl ⟨s.val, hltM⟩ * xk + ic ⟨s.val, hltM⟩ ≤ sl q * xk + ic q :=
          (eq_or_lt_of_le hle).elim
            (fun he => by rw [show (⟨s.val, hltM⟩ : Fin M) = q from Fin.ext he])
            (fun hl => hmono_xk _ _ (Fin.mk_lt_mk.mpr hl))
        linarith
      · have h0 : 0 < s.val := by omega
        have hl := hzl h0
        have hqle : q.val ≤ s.val - 1 := by omega
        have hm : sl q * xk + ic q ≤ sl ⟨s.val - 1, by omega⟩ * xk + ic ⟨s.val - 1, by omega⟩ :=
          (eq_or_lt_of_le hqle).elim
            (fun he => by rw [show q = ⟨s.val - 1, by omega⟩ from Fin.ext he])
            (fun hlt' => hmono_xk _ _ (Fin.mk_lt_mk.mpr hlt'))
        linarith
  have hVert_empty_of_born : ∀ s : Fin (M + 1), isBorn s → ∀ z, z ∉ Vert s := by
    rintro s ⟨h1, h2, hp1, hp2⟩ z ⟨_, hzl, hzu⟩
    have e1 := (hval_eq_yk ⟨s.val - 1, by omega⟩).mpr hp1
    have e2 := (hval_eq_yk ⟨s.val, h2⟩).mpr hp2
    have := hzl h1; have := hzu h2; linarith
  have hball_vert : ∀ s : Fin (M + 1), ∀ z ∈ Vert s, ∃ δ : ℝ, 0 < δ ∧
      Metric.ball z δ ⊆ G.carrierᶜ ∧
      (∀ w ∈ Metric.ball z δ, w.re < xk → w ∈ U) ∧
      (∀ w ∈ Metric.ball z δ, w.re = xk → w ∈ Vert s) ∧
      (∀ w ∈ Metric.ball z δ, xk < w.re → w ∈ SR s) := by
    intro s z hz
    let Ω : Set ℂ := G.carrierᶜ ∩
      {w : ℂ | ∀ h : k.val + 1 < G.K, w.re < (G.vpt ⟨k.val + 1, h⟩).re} ∩
      {w : ℂ | (∀ h : 0 < s.val,
          sl ⟨s.val - 1, by omega⟩ * w.re + ic ⟨s.val - 1, by omega⟩ < w.im) ∧
        (∀ h : s.val < M, w.im < sl ⟨s.val, h⟩ * w.re + ic ⟨s.val, h⟩)}
    have hΩopen : IsOpen Ω := by
      refine ((G.isClosed_carrier.isOpen_compl).inter ?_).inter ?_
      · by_cases h : k.val + 1 < G.K
        · have : {w : ℂ | ∀ h' : k.val + 1 < G.K, w.re < (G.vpt ⟨k.val + 1, h'⟩).re} =
              {w : ℂ | w.re < (G.vpt ⟨k.val + 1, h⟩).re} := by
            ext w; exact ⟨fun f => f h, fun f _ => f⟩
          rw [this]; exact isOpen_lt Complex.continuous_re continuous_const
        · change IsOpen {w : ℂ | ∀ h' : k.val + 1 < G.K,
            w.re < (G.vpt ⟨k.val + 1, h'⟩).re}
          rw [show {w : ℂ | ∀ h' : k.val + 1 < G.K,
            w.re < (G.vpt ⟨k.val + 1, h'⟩).re} = Set.univ by
            ext w; exact ⟨fun _ => trivial, fun _ h' => (h h').elim⟩]
          exact isOpen_univ
      · have := openSlabStrip_isOpen isOpen_univ M sl ic s
        simpa [openSlabStrip] using this
    have hzΩ : z ∈ Ω := by
      refine ⟨⟨hVert_not_car s z hz, fun h => ?_⟩, ?_, ?_⟩
      · rw [hz.1]; exact G.hvx (Fin.mk_lt_mk.mpr (by omega))
      · intro h; rw [hz.1]; exact hz.2.1 h
      · intro h; rw [hz.1]; exact hz.2.2 h
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hΩopen z hzΩ
    refine ⟨δ, hδ, fun w hw => (hsub hw).1.1,
      fun w hw hl => ⟨(hsub hw).1.1, hl⟩,
      fun w hw he => ⟨he, fun h => by rw [← he]; exact (hsub hw).2.1 h,
        fun h => by rw [← he]; exact (hsub hw).2.2 h⟩,
      fun w hw hg => ⟨⟨hg, (hsub hw).1.2⟩, (hsub hw).2.1, (hsub hw).2.2⟩⟩
  rcases hprev with ⟨C, hCopen, hCconn, hCdisj, hCcov⟩
  have hleft_conn : ∀ z : ℂ, z.re = xk → ∀ δ : ℝ, 0 < δ →
      IsConnected {w ∈ Metric.ball z δ | w.re < xk} := by
    intro z hzx δ hδ
    refine ⟨⟨z - ((δ / 2 : ℝ) : ℂ), ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_self_sub_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]; linarith
    · simp [hzx]; linarith
    · refine ((convex_ball_cplx z δ).inter fun w₁ hw₁ w₂ hw₂ a b ha hb hab => ?_).isPreconnected
      change (a • w₁ + b • w₂).re < xk
      change w₁.re < xk at hw₁; change w₂.re < xk at hw₂
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; linarith
      · have u1 := mul_lt_mul_of_pos_left hw₁ ha'
        have u2 := mul_le_mul_of_nonneg_left hw₂.le hb
        have u3 : a * xk + b * xk = xk := by rw [← add_mul, hab, one_mul]
        linarith
  have hparent : ∀ s : Fin (M + 1), ¬ isBorn s →
      ∃ i : Fin c, ∀ z ∈ Vert s, ∃ δ : ℝ, 0 < δ ∧
        Metric.ball z δ ⊆ G.carrierᶜ ∧
        {w ∈ Metric.ball z δ | w.re < xk} ⊆ C i ∧
        (∀ w ∈ Metric.ball z δ, w.re = xk → w ∈ Vert s) ∧
        (∀ w ∈ Metric.ball z δ, xk < w.re → w ∈ SR s) := by
    intro s hnb
    have hloc : ∀ z ∈ Vert s, ∃ (i : Fin c) (δ : ℝ), 0 < δ ∧
        Metric.ball z δ ⊆ G.carrierᶜ ∧
        {w ∈ Metric.ball z δ | w.re < xk} ⊆ C i ∧
        (∀ w ∈ Metric.ball z δ, w.re = xk → w ∈ Vert s) ∧
        (∀ w ∈ Metric.ball z δ, xk < w.re → w ∈ SR s) := by
      intro z hz
      obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := hball_vert s z hz
      obtain ⟨i, hi, _⟩ := part_unique_piece hCopen hCdisj hCcov
        (fun w hw => h2 w hw.1 hw.2) (hleft_conn z hz.1 δ hδ)
      exact ⟨i, δ, hδ, h1, hi, h3, h4⟩
    let Vi : Fin c → Set ℂ := fun i => {z ∈ Vert s | ∃ δ : ℝ, 0 < δ ∧
      Metric.ball z δ ⊆ G.carrierᶜ ∧
      {w ∈ Metric.ball z δ | w.re < xk} ⊆ C i ∧
      (∀ w ∈ Metric.ball z δ, w.re = xk → w ∈ Vert s) ∧
      (∀ w ∈ Metric.ball z δ, xk < w.re → w ∈ SR s)}
    have hVi_rel : ∀ i : Fin c, ∀ z ∈ Vi i, ∃ δ > 0, Vert s ∩ Metric.ball z δ ⊆ Vi i := by
      rintro i z ⟨_, δ, hδ, h1, h2, h3, h4⟩
      refine ⟨δ / 2, half_pos hδ, fun z' ⟨hz'V, hz'B⟩ => ⟨hz'V, δ / 2, half_pos hδ, ?_, ?_, ?_, ?_⟩⟩
      · exact fun w hw => h1 (by
          rw [Metric.mem_ball] at hw hz'B ⊢
          exact lt_of_le_of_lt (dist_triangle w z' z) (by linarith))
      · exact fun w ⟨hw, hl⟩ => h2 ⟨by
          rw [Metric.mem_ball] at hw hz'B ⊢
          exact lt_of_le_of_lt (dist_triangle w z' z) (by linarith), hl⟩
      · exact fun w hw he => h3 w (by
          rw [Metric.mem_ball] at hw hz'B ⊢
          exact lt_of_le_of_lt (dist_triangle w z' z) (by linarith)) he
      · exact fun w hw hg => h4 w (by
          rw [Metric.mem_ball] at hw hz'B ⊢
          exact lt_of_le_of_lt (dist_triangle w z' z) (by linarith)) hg
    have hVi_disj : ∀ i j : Fin c, i ≠ j → Disjoint (Vi i) (Vi j) := by
      intro i j hij
      refine Set.disjoint_left.mpr
        fun z ⟨hzV, δ₁, hδ₁, _, hi1, _, _⟩ ⟨_, δ₂, hδ₂, _, hj2, _, _⟩ => ?_
      let ε : ℝ := min δ₁ δ₂ / 2
      have hε : 0 < ε := half_pos (lt_min hδ₁ hδ₂)
      let w : ℂ := z - ((ε : ℝ) : ℂ)
      have hwn : dist w z < min δ₁ δ₂ := by
        rw [dist_self_sub_left, Complex.norm_real, Real.norm_of_nonneg hε.le]
        dsimp [ε]; linarith [lt_min hδ₁ hδ₂]
      have hwl : w.re < xk := by simp [w, hzV.1]; linarith
      exact Set.disjoint_left.mp (hCdisj hij)
        (hi1 ⟨lt_of_lt_of_le hwn (min_le_left _ _), hwl⟩)
        (hj2 ⟨lt_of_lt_of_le hwn (min_le_right _ _), hwl⟩)
    obtain ⟨z₀, hz₀⟩ := (hVert_conn s hnb).nonempty
    obtain ⟨i₀, δ₀, hδ₀, a1, a2, a3, a4⟩ := hloc z₀ hz₀
    have hz₀i : z₀ ∈ Vi i₀ := ⟨hz₀, δ₀, hδ₀, a1, a2, a3, a4⟩
    let O₁ : Set ℂ := ⋃ (z : ℂ) (hz : z ∈ Vi i₀), Metric.ball z (hVi_rel i₀ z hz).choose
    let O₂ : Set ℂ := ⋃ (j : Fin c) (_ : j ≠ i₀) (z : ℂ) (hz : z ∈ Vi j),
      Metric.ball z (hVi_rel j z hz).choose
    have hO₁ : IsOpen O₁ := isOpen_iUnion fun z => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hO₂ : IsOpen O₂ := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
    have hcovV : Vert s ⊆ O₁ ∪ O₂ := fun z hz => by
      obtain ⟨j, δ, hδ, b1, b2, b3, b4⟩ := hloc z hz
      have hzj : z ∈ Vi j := ⟨hz, δ, hδ, b1, b2, b3, b4⟩
      by_cases hji : j = i₀
      · subst hji
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨z, hzj,
          Metric.mem_ball_self (hVi_rel j z hzj).choose_spec.1⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hji, Set.mem_iUnion₂.mpr ⟨z, hzj,
          Metric.mem_ball_self (hVi_rel j z hzj).choose_spec.1⟩⟩)
    have hsub1 : Vert s ∩ O₁ ⊆ Vi i₀ := fun z ⟨hzV, hzO⟩ => by
      rcases Set.mem_iUnion₂.mp hzO with ⟨z', hz'i, hzB⟩
      exact (hVi_rel i₀ z' hz'i).choose_spec.2 ⟨hzV, hzB⟩
    have hdisj12 : ∀ z ∈ Vert s, ¬ (z ∈ O₁ ∧ z ∈ O₂) := by
      rintro z hzV ⟨h1, h2⟩
      rcases Set.mem_iUnion₂.mp h2 with ⟨j, hji, h2'⟩
      rcases Set.mem_iUnion₂.mp h2' with ⟨z', hz'j, hzB⟩
      exact Set.disjoint_left.mp (hVi_disj i₀ j hji.symm) (hsub1 ⟨hzV, h1⟩)
        ((hVi_rel j z' hz'j).choose_spec.2 ⟨hzV, hzB⟩)
    have hsplitV : Vert s ⊆ O₁ ∨ Vert s ⊆ O₂ := by
      by_contra hnot
      have h1 : (Vert s ∩ O₁).Nonempty := by
        by_contra he
        exact hnot (Or.inr fun w hw => (hcovV hw).elim (fun m => (he ⟨w, hw, m⟩).elim) id)
      have h2 : (Vert s ∩ O₂).Nonempty := by
        by_contra he
        exact hnot (Or.inl fun w hw => (hcovV hw).elim id (fun m => (he ⟨w, hw, m⟩).elim))
      obtain ⟨w, hwV, hw1, hw2⟩ := (hVert_conn s hnb).isPreconnected O₁ O₂ hO₁ hO₂ hcovV h1 h2
      exact hdisj12 w hwV ⟨hw1, hw2⟩
    rcases hsplitV with hs1 | hs2
    · exact ⟨i₀, fun z hz => (hsub1 ⟨hz, hs1 hz⟩).2⟩
    · exfalso
      exact hdisj12 z₀ hz₀ ⟨Set.mem_iUnion₂.mpr ⟨z₀, hz₀i,
        Metric.mem_ball_self (hVi_rel i₀ z₀ hz₀i).choose_spec.1⟩, hs2 hz₀⟩
  let nborn := {s : Fin (M + 1) // ¬ isBorn s}
  choose par hpar using fun (s : nborn) => hparent s.val s.prop
  let C' : Fin c → Set ℂ := fun i =>
    C i ∪ ⋃ s ∈ ({t : nborn | par t = i} : Set nborn), (Vert s.val ∪ SR s.val)
  let eqBorn : Fin (outSet.card - 1) ≃ ↥bornFin :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hborn_card])).symm
  let W : Fin (outSet.card - 1) → Set ℂ := fun r => SR (eqBorn r).val
  have hSR_open : ∀ s, IsOpen (SR s) := fun s => openSlabStrip_isOpen hIR_open M sl ic s
  have hSR_conn : ∀ s, IsConnected (SR s) := fun s =>
    openSlabStrip_isConnected hIR_conv ⟨xm, hxm⟩ sl ic hg_ord s
  have hSR_disj := openSlabStrip_disjoint (I := IR) sl ic hg_ord
  have hSR_not_car : ∀ s, ∀ z ∈ SR s, z ∉ G.carrier := by
    intro s z ⟨hzIR, hzl, hzu⟩ hcar
    rcases hcar with ⟨k', rfl⟩ | ⟨e, hact_e, hzim⟩
    · rcases lt_trichotomy k' k with hl | rfl | hg
      · linarith [G.hvx hl, hzIR.1]
      · linarith [hzIR.1]
      · have hlt' : k.val + 1 < G.K := lt_of_le_of_lt (show k.val + 1 ≤ k'.val from hg) k'.isLt
        have hmk : (G.vpt ⟨k.val + 1, hlt'⟩).re ≤ (G.vpt k').re :=
          G.hvx.monotone (Fin.mk_le_mk.mpr hg)
        linarith [hzIR.2 hlt']
    · have heAR : e ∈ AR := (hact_IR z.re hzIR e).mp hact_e
      let q : Fin M := g.symm ⟨e, heAR⟩
      have hqe : z.im = sl q * z.re + ic q := by simp [sl, ic, q, hzim]
      by_cases hle : s.val ≤ q.val
      · have hltM : s.val < M := lt_of_le_of_lt hle q.isLt
        have hm : sl ⟨s.val, hltM⟩ * z.re + ic ⟨s.val, hltM⟩ ≤ sl q * z.re + ic q :=
          (eq_or_lt_of_le hle).elim
            (fun he => by rw [show (⟨s.val, hltM⟩ : Fin M) = q from Fin.ext he])
            (fun hl => (hg_ord z.re hzIR _ _ (Fin.mk_lt_mk.mpr hl)).le)
        linarith [hzu hltM]
      · have h0 : 0 < s.val := by omega
        have hqle : q.val ≤ s.val - 1 := by omega
        have hm : sl q * z.re + ic q ≤
            sl ⟨s.val - 1, by omega⟩ * z.re + ic ⟨s.val - 1, by omega⟩ :=
          (eq_or_lt_of_le hqle).elim
            (fun he => by rw [show q = ⟨s.val - 1, by omega⟩ from Fin.ext he])
            (fun hl => (hg_ord z.re hzIR _ _ (Fin.mk_lt_mk.mpr hl)).le)
        linarith [hzl h0]
  have hC'_open : ∀ i : Fin c, IsOpen (C' i) := by
    intro i
    rw [Metric.isOpen_iff]
    intro z hz
    rcases hz with hzC | hzU
    · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp (hCopen i) z hzC
      exact ⟨δ, hδ, fun w hw => Or.inl (hb hw)⟩
    · rcases Set.mem_iUnion₂.mp hzU with ⟨s, hsi, hzV | hzS⟩
      · obtain ⟨δ, hδ, _, hL, hE, hR⟩ := hpar s z hzV
        refine ⟨δ, hδ, fun w hw => ?_⟩
        rcases lt_trichotomy w.re xk with hl | he | hg
        · exact Or.inl (hsi ▸ hL ⟨hw, hl⟩)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, hsi, Or.inl (hE w hw he)⟩)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨s, hsi, Or.inr (hR w hw hg)⟩)
      · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp (hSR_open s.val) z hzS
        exact ⟨δ, hδ, fun w hw => Or.inr (Set.mem_iUnion₂.mpr ⟨s, hsi, Or.inr (hb hw)⟩)⟩
  have hC'_conn : ∀ i : Fin c, IsConnected (C' i) := by
    intro i
    have hpiece : ∀ s : nborn, par s = i → IsConnected (C i ∪ (Vert s.val ∪ SR s.val)) := by
      intro s hsi
      obtain ⟨z₀, hz₀⟩ := (hVert_conn s.val s.prop).nonempty
      obtain ⟨δ, hδ, _, hL, hE, hR⟩ := hpar s z₀ hz₀
      let B : Set ℂ := Metric.ball z₀ δ
      have hBconn : IsConnected B :=
        ⟨⟨z₀, Metric.mem_ball_self hδ⟩, (convex_ball_cplx z₀ δ).isPreconnected⟩
      have hBsub : B ⊆ C i ∪ (Vert s.val ∪ SR s.val) := fun w hw => by
        rcases lt_trichotomy w.re xk with hl | he | hg
        · exact Or.inl (hsi ▸ hL ⟨hw, hl⟩)
        · exact Or.inr (Or.inl (hE w hw he))
        · exact Or.inr (Or.inr (hR w hw hg))
      let wl : ℂ := z₀ - ((δ / 2 : ℝ) : ℂ)
      have hwlB : wl ∈ B := by
        rw [Metric.mem_ball, dist_self_sub_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]; linarith
      have hCBp : IsPreconnected (C i ∪ B) := (hCconn i).isPreconnected.union'
        ⟨wl, hsi ▸ hL ⟨hwlB, by simp [wl, hz₀.1]; linarith⟩, hwlB⟩ hBconn.isPreconnected
      have hCBVp : IsPreconnected ((C i ∪ B) ∪ Vert s.val) := hCBp.union'
        ⟨z₀, Or.inr (Metric.mem_ball_self hδ), hz₀⟩ (hVert_conn s.val s.prop).isPreconnected
      let wr : ℂ := z₀ + ((δ / 2 : ℝ) : ℂ)
      have hwrB : wr ∈ B := by
        rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]; linarith
      have hCBVS : IsConnected (((C i ∪ B) ∪ Vert s.val) ∪ SR s.val) :=
        ⟨⟨z₀, Or.inl (Or.inr hz₀)⟩, hCBVp.union'
          ⟨wr, Or.inl (Or.inr hwrB), hR wr hwrB (by simp [wr, hz₀.1]; linarith)⟩
          (hSR_conn s.val).isPreconnected⟩
      have heq : ((C i ∪ B) ∪ Vert s.val) ∪ SR s.val = C i ∪ (Vert s.val ∪ SR s.val) := by
        ext w; simp only [Set.mem_union]
        exact ⟨fun h => by
          rcases h with ((hC | hB) | hV) | hS
          · exact Or.inl hC
          · exact hBsub hB
          · exact Or.inr (Or.inl hV)
          · exact Or.inr (Or.inr hS),
          fun h => by tauto⟩
      rwa [heq] at hCBVS
    obtain ⟨zC, hzC⟩ := (hCconn i).nonempty
    refine ⟨⟨zC, Or.inl hzC⟩, ?_⟩
    have heq : C' i = C i ∪ ⋃ s ∈ ({t : nborn | par t = i} : Set nborn),
        (C i ∪ (Vert s.val ∪ SR s.val)) := by
      ext w; simp only [C', Set.mem_union, Set.mem_iUnion]
      refine ⟨fun h => h.elim Or.inl fun ⟨s, hs, m⟩ => Or.inr ⟨s, hs, Or.inr m⟩,
        fun h => h.elim Or.inl fun ⟨s, hs, m⟩ => m.elim Or.inl fun m' => Or.inr ⟨s, hs, m'⟩⟩
    rw [heq]
    by_cases hne : ∃ s : nborn, par s = i
    · have hun : C i ∪ (⋃ s ∈ ({t : nborn | par t = i} : Set nborn),
          (C i ∪ (Vert s.val ∪ SR s.val))) =
          ⋃ s ∈ ({t : nborn | par t = i} : Set nborn), (C i ∪ (Vert s.val ∪ SR s.val)) := by
        rcases hne with ⟨s₀, hs₀⟩
        ext w; simp only [Set.mem_union, Set.mem_iUnion]
        exact ⟨fun h => h.elim (fun hc => ⟨s₀, hs₀, Or.inl hc⟩) id, Or.inr⟩
      rw [hun]
      intro A₁ A₂ hA₁ hA₂ hcovA hI₁ hI₂
      have hzCA : zC ∈ A₁ ∪ A₂ := by
        rcases hne with ⟨s₀, hs₀⟩
        exact hcovA (Set.mem_iUnion₂.mpr ⟨s₀, hs₀, Or.inl hzC⟩)
      rcases hzCA with hz1 | hz2
      · rcases hI₂ with ⟨w₂, hw₂, hwA₂⟩
        rcases Set.mem_iUnion₂.mp hw₂ with ⟨s₂, hs₂, hws₂⟩
        obtain ⟨w, hw, m1, m2⟩ := (hpiece s₂ hs₂).isPreconnected A₁ A₂ hA₁ hA₂
          (fun u hu => hcovA (Set.mem_iUnion₂.mpr ⟨s₂, hs₂, hu⟩))
          ⟨zC, Or.inl hzC, hz1⟩ ⟨w₂, hws₂, hwA₂⟩
        exact ⟨w, Set.mem_iUnion₂.mpr ⟨s₂, hs₂, hw⟩, m1, m2⟩
      · rcases hI₁ with ⟨w₁, hw₁, hwA₁⟩
        rcases Set.mem_iUnion₂.mp hw₁ with ⟨s₁, hs₁, hws₁⟩
        obtain ⟨w, hw, m1, m2⟩ := (hpiece s₁ hs₁).isPreconnected A₁ A₂ hA₁ hA₂
          (fun u hu => hcovA (Set.mem_iUnion₂.mpr ⟨s₁, hs₁, hu⟩))
          ⟨w₁, hws₁, hwA₁⟩ ⟨zC, Or.inl hzC, hz2⟩
        exact ⟨w, Set.mem_iUnion₂.mpr ⟨s₁, hs₁, hw⟩, m1, m2⟩
    · have : (⋃ s ∈ ({t : nborn | par t = i} : Set nborn),
          (C i ∪ (Vert s.val ∪ SR s.val))) = ∅ := by
        ext w; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
        rintro ⟨s, hs, _⟩; exact hne ⟨s, hs⟩
      rw [this, Set.union_empty]; exact (hCconn i).isPreconnected
  let finSplit := finSumFinEquiv (m := c) (n := outSet.card - 1)
  let D : Fin (c + (outSet.card - 1)) → Set ℂ := fun idx =>
    match finSplit.symm idx with
    | Sum.inl i => C' i
    | Sum.inr r => W r
  have hVert_disj : Pairwise fun s₁ s₂ : Fin (M + 1) => Disjoint (Vert s₁) (Vert s₂) := by
    intro s₁ s₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    have hlt_or : s₁ < s₂ ∨ s₂ < s₁ := lt_or_gt_of_ne hne
    rcases hlt_or with hlt | hlt
    · have h1M : s₁.val < M := by omega
      have h20 : 0 < s₂.val := by omega
      have hle : sl ⟨s₁.val, h1M⟩ * xk + ic ⟨s₁.val, h1M⟩ ≤
          sl ⟨s₂.val - 1, by omega⟩ * xk + ic ⟨s₂.val - 1, by omega⟩ :=
        (eq_or_lt_of_le (show s₁.val ≤ s₂.val - 1 by omega)).elim
          (fun he => by rw [show (⟨s₁.val, h1M⟩ : Fin M) = ⟨s₂.val - 1, by omega⟩ from Fin.ext he])
          (fun hl => hmono_xk _ _ (Fin.mk_lt_mk.mpr hl))
      linarith [hz₁.2.2 h1M, hz₂.2.1 h20]
    · have h1M : s₂.val < M := by omega
      have h20 : 0 < s₁.val := by omega
      have hle : sl ⟨s₂.val, h1M⟩ * xk + ic ⟨s₂.val, h1M⟩ ≤
          sl ⟨s₁.val - 1, by omega⟩ * xk + ic ⟨s₁.val - 1, by omega⟩ :=
        (eq_or_lt_of_le (show s₂.val ≤ s₁.val - 1 by omega)).elim
          (fun he => by rw [show (⟨s₂.val, h1M⟩ : Fin M) = ⟨s₁.val - 1, by omega⟩ from Fin.ext he])
          (fun hl => hmono_xk _ _ (Fin.mk_lt_mk.mpr hl))
      linarith [hz₂.2.2 h1M, hz₁.2.1 h20]
  have hre_C : ∀ i, ∀ z ∈ C i, z.re < xk := fun i z hz => by
    have hzU : z ∈ U := hCcov.subset (Set.mem_iUnion.mpr ⟨i, hz⟩)
    exact hzU.2
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro idx; dsimp only [D]
    cases finSplit.symm idx with
    | inl i => exact hC'_open i
    | inr r => exact hSR_open _
  · intro idx; dsimp only [D]
    cases finSplit.symm idx with
    | inl i => exact hC'_conn i
    | inr r => exact hSR_conn _
  · intro a b hab
    refine Set.disjoint_left.mpr fun z hza hzb => ?_
    have hne : finSplit.symm a ≠ finSplit.symm b := fun h => hab (finSplit.symm.injective h)
    dsimp only [D] at hza hzb
    rcases ha_eq : finSplit.symm a with i | r₁ <;>
      rcases hb_eq : finSplit.symm b with j | r₂
    · rw [ha_eq] at hza hne; rw [hb_eq] at hzb hne
      have hij : i ≠ j := fun h => hne (congrArg Sum.inl h)
      rcases hza with haC | haU <;> rcases hzb with hbC | hbU
      · exact Set.disjoint_left.mp (hCdisj hij) haC hbC
      · rcases Set.mem_iUnion₂.mp hbU with ⟨s, _, hbV | hbS⟩
        · linarith [hre_C i z haC, hbV.1]
        · linarith [hre_C i z haC, hbS.1.1]
      · rcases Set.mem_iUnion₂.mp haU with ⟨s, _, haV | haS⟩
        · linarith [hre_C j z hbC, haV.1]
        · linarith [hre_C j z hbC, haS.1.1]
      · rcases Set.mem_iUnion₂.mp haU with ⟨s₁, hs₁, ha1⟩
        rcases Set.mem_iUnion₂.mp hbU with ⟨s₂, hs₂, hb2⟩
        have hsne : s₁.val ≠ s₂.val := fun h =>
          hij (hs₁.symm.trans ((congrArg par (Subtype.ext h)).trans hs₂))
        rcases ha1 with haV | haS <;> rcases hb2 with hbV | hbS
        · exact Set.disjoint_left.mp (hVert_disj hsne) haV hbV
        · linarith [haV.1, hbS.1.1]
        · linarith [haS.1.1, hbV.1]
        · exact Set.disjoint_left.mp (hSR_disj hsne) haS hbS
    · let r := r₂; rw [ha_eq] at hza; rw [hb_eq] at hzb
      have hrb : isBorn (eqBorn r).val := (Finset.mem_filter.mp (eqBorn r).prop).2
      rcases hza with haC | haU
      · linarith [hre_C i z haC, hzb.1.1]
      · rcases Set.mem_iUnion₂.mp haU with ⟨s, _, haV | haS⟩
        · linarith [haV.1, hzb.1.1]
        · exact Set.disjoint_left.mp (hSR_disj fun h => s.prop ((by rwa [← h] at hrb))) haS hzb
    · let r := r₁; let i := j; rw [ha_eq] at hza; rw [hb_eq] at hzb
      have hrb : isBorn (eqBorn r).val := (Finset.mem_filter.mp (eqBorn r).prop).2
      rcases hzb with hbC | hbU
      · linarith [hre_C i z hbC, hza.1.1]
      · rcases Set.mem_iUnion₂.mp hbU with ⟨s, _, hbV | hbS⟩
        · linarith [hbV.1, hza.1.1]
        · exact Set.disjoint_left.mp (hSR_disj fun h => s.prop ((by rwa [h] at hrb))) hza hbS
    · rw [ha_eq] at hza hne; rw [hb_eq] at hzb hne
      have hr : (eqBorn r₁).val ≠ (eqBorn r₂).val := fun h =>
        hne (congrArg Sum.inr (eqBorn.injective (Subtype.ext h)))
      exact Set.disjoint_left.mp (hSR_disj hr) hza hzb
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨idx, hz⟩
      dsimp only [D] at hz
      revert hz
      cases finSplit.symm idx with
      | inl i =>
        rintro (hzC | hzU)
        · have hzU0 : z ∈ U := hCcov.subset (Set.mem_iUnion.mpr ⟨i, hzC⟩)
          exact ⟨hzU0.1, fun h => lt_trans hzU0.2 (G.hvx (Fin.mk_lt_mk.mpr (by omega)))⟩
        · rcases Set.mem_iUnion₂.mp hzU with ⟨s, _, hzV | hzS⟩
          · exact ⟨hVert_not_car s.val z hzV,
              fun h => hzV.1 ▸ G.hvx (Fin.mk_lt_mk.mpr (by omega))⟩
          · exact ⟨hSR_not_car s.val z hzS, hzS.1.2⟩
      | inr r =>
        intro hzS
        exact ⟨hSR_not_car _ z hzS, hzS.1.2⟩
    · rintro ⟨hznot, hzlt⟩
      rcases lt_trichotomy z.re xk with hl | he | hg
      · have hzU0 : z ∈ U := ⟨hznot, hl⟩
        have hzU' : z ∈ ⋃ i, C i := by rw [hCcov]; exact hzU0
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzU'
        refine ⟨finSplit (Sum.inl i), ?_⟩
        simp only [D, Equiv.symm_apply_apply]; exact Or.inl hi
      · have hzneq : ∀ q : Fin M, z.im ≠ sl q * xk + ic q := by
          intro q hq
          by_cases hp : P q
          · have hy : z.im = yk := hq.trans ((hval_eq_yk q).mpr hp)
            exact hznot (Or.inl ⟨k, Complex.ext he hy⟩)
          · exact hznot (Or.inr ⟨(g q).val, he.symm ▸ hact_xk q hp, he.symm ▸ hq⟩)
        let bel : Finset (Fin M) := {q ∈ Finset.univ | sl q * xk + ic q < z.im}
        let s : Fin (M + 1) :=
          ⟨bel.card, Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))⟩
        have hzV : z ∈ Vert s := by
          refine ⟨he, fun h0 => ?_, fun hM => ?_⟩
          · by_contra hnot
            have hsub : bel ⊆ ({q ∈ Finset.univ | q.val < bel.card - 1} : Finset (Fin M)) :=
                fun q hq => by
              refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
              by_contra hge
              have hle' : bel.card - 1 ≤ q.val := by omega
              have hm : sl ⟨bel.card - 1, by omega⟩ * xk + ic ⟨bel.card - 1, by omega⟩ ≤
                  sl q * xk + ic q :=
                (eq_or_lt_of_le hle').elim
                  (fun e => by rw [show (⟨bel.card - 1, by omega⟩ : Fin M) = q from Fin.ext e])
                  (fun l => hmono_xk _ _ (Fin.mk_lt_mk.mpr l))
              linarith [(Finset.mem_filter.mp hq).2]
            have hcl := Finset.card_le_card hsub
            have hbel_le : bel.card ≤ M := le_trans (Finset.card_le_univ bel) (by simp)
            rw [card_fin_lt (le_trans (Nat.sub_le _ _) hbel_le)] at hcl
            exact absurd hcl (Nat.not_le.mpr (Nat.sub_lt h0 (by norm_num)))
          · by_contra hnot
            have hlt' : sl ⟨bel.card, hM⟩ * xk + ic ⟨bel.card, hM⟩ < z.im :=
              lt_of_le_of_ne (not_lt.mp hnot) (hzneq _).symm
            have hsup : ({q ∈ Finset.univ | q.val ≤ bel.card} : Finset (Fin M)) ⊆ bel :=
                fun q hq => by
              have hle' := (Finset.mem_filter.mp hq).2
              refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
              have hm : sl q * xk + ic q ≤ sl ⟨bel.card, hM⟩ * xk + ic ⟨bel.card, hM⟩ :=
                (eq_or_lt_of_le hle').elim
                  (fun e => by rw [show q = ⟨bel.card, hM⟩ from Fin.ext e])
                  (fun l => hmono_xk _ _ (Fin.mk_lt_mk.mpr l))
              linarith
            have hcl := Finset.card_le_card hsup
            rw [card_fin_le hM] at hcl
            exact absurd hcl (Nat.not_le.mpr (Nat.lt_succ_self _))
        have hnb : ¬ isBorn s := fun hb => hVert_empty_of_born s hb z hzV
        let sn : nborn := ⟨s, hnb⟩
        refine ⟨finSplit (Sum.inl (par sn)), ?_⟩
        simp only [D, Equiv.symm_apply_apply]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨sn, rfl, Or.inl hzV⟩)
      · have hzIR : z.re ∈ IR := ⟨hg, hzlt⟩
        have hzneq : ∀ q : Fin M, z.im ≠ sl q * z.re + ic q := fun q hq =>
          hznot (Or.inr ⟨(g q).val, (hact_IR z.re hzIR _).mpr (g q).prop, hq⟩)
        obtain ⟨s, hzs⟩ := openSlabStrip_cover sl ic hg_ord hzIR hzneq
        by_cases hb : isBorn s
        · let r := eqBorn.symm ⟨s, Finset.mem_filter.mpr ⟨by simp, hb⟩⟩
          refine ⟨finSplit (Sum.inr r), ?_⟩
          simp only [D, W, r, Equiv.symm_apply_apply, Equiv.apply_symm_apply]; exact hzs
        · let sn : nborn := ⟨s, hb⟩
          refine ⟨finSplit (Sum.inl (par sn)), ?_⟩
          simp only [D, Equiv.symm_apply_apply]
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨sn, rfl, Or.inr hzs⟩)

private lemma SweepGraph.natCard_components (G : SweepGraph) :
    Nat.card (ConnectedComponents ↥G.carrierᶜ) = 1 + G.F - G.K := by
  classical
  let nL : ℕ := ({e ∈ Finset.univ | G.lo e = none} : Finset (Fin G.F)).card
  let outD : Fin G.K → ℕ := fun k => ({e ∈ Finset.univ | G.lo e = some k} : Finset (Fin G.F)).card
  have hbase : HasOpenConnPart {z ∈ G.carrierᶜ | z.re < (G.vpt ⟨0, G.hK⟩).re} (nL + 1) := by
    let x0 : ℝ := (G.vpt ⟨0, G.hK⟩).re
    let IL : Set ℝ := Set.Iio x0
    let AL : Finset (Fin G.F) := {e ∈ Finset.univ | G.lo e = none}
    have hact_IL : ∀ x ∈ IL, ∀ e : Fin G.F, G.active e x ↔ e ∈ AL := by
      intro x hx e
      change _ < x0 at hx
      simp only [SweepGraph.active, AL, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hl, _⟩ => ?_, fun hnone => ⟨fun u hu => by simp [hnone] at hu, fun v _ => ?_⟩⟩
      · cases h : G.lo e with
        | none => rfl
        | some u =>
          have : x0 ≤ (G.vpt u).re := G.hvx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
          linarith [hl u h]
      · exact lt_of_lt_of_le hx (G.hvx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    obtain ⟨g, hg_ord⟩ := G.sort_active AL (convex_Iio x0)
      (show x0 - 1 ∈ IL by change x0 - 1 < x0; linarith) hact_IL
    let sl : Fin AL.card → ℝ := fun q => G.sl (g q).val
    let ic : Fin AL.card → ℝ := fun q => G.ic (g q).val
    refine ⟨fun s => openSlabStrip IL AL.card sl ic s,
      fun s => openSlabStrip_isOpen isOpen_Iio AL.card sl ic s,
      fun s => openSlabStrip_isConnected (convex_Iio x0) ⟨x0 - 1, by change x0 - 1 < x0; linarith⟩
        sl ic hg_ord s,
      openSlabStrip_disjoint sl ic hg_ord, ?_⟩
    ext z; simp only [Set.mem_iUnion, Set.mem_sep_iff]
    refine ⟨fun ⟨s, hzs⟩ => ⟨?_, hzs.1⟩, fun ⟨hznot, hzl⟩ => ?_⟩
    · rintro (⟨k', rfl⟩ | ⟨e, hact_e, hzim⟩)
      · have : x0 ≤ (G.vpt k').re := G.hvx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hlt0 : (G.vpt k').re < x0 := hzs.1; linarith
      · have heAL : e ∈ AL := (hact_IL z.re hzs.1 e).mp hact_e
        let q : Fin AL.card := g.symm ⟨e, heAL⟩
        have hqe : z.im = sl q * z.re + ic q := by simp [sl, ic, q, hzim]
        by_cases hle : s.val ≤ q.val
        · have hltM : s.val < AL.card := lt_of_le_of_lt hle q.isLt
          have hm : sl ⟨s.val, hltM⟩ * z.re + ic ⟨s.val, hltM⟩ ≤ sl q * z.re + ic q :=
            (eq_or_lt_of_le hle).elim
              (fun he => by rw [show (⟨s.val, hltM⟩ : Fin AL.card) = q from Fin.ext he])
              (fun hl => (hg_ord z.re hzs.1 _ _ (Fin.mk_lt_mk.mpr hl)).le)
          linarith [hzs.2.2 hltM]
        · have h0 : 0 < s.val := by omega
          have hqle : q.val ≤ s.val - 1 := by omega
          have hq'lt : s.val - 1 < AL.card := Nat.lt_of_lt_of_le
            (Nat.sub_lt h0 (by norm_num)) (Nat.le_of_lt_succ s.isLt)
          let q' : Fin AL.card := ⟨s.val - 1, hq'lt⟩
          have hm : sl q * z.re + ic q ≤ sl q' * z.re + ic q' :=
            (eq_or_lt_of_le hqle).elim (fun he => by rw [show q = q' from Fin.ext he])
              (fun hl => (hg_ord z.re hzs.1 q q' (Fin.mk_lt_mk.mpr hl)).le)
          linarith [hzs.2.1 h0]
    · exact openSlabStrip_cover sl ic hg_ord hzl fun q hq =>
        hznot (Or.inr ⟨(g q).val, (hact_IL z.re hzl _).mpr (g q).prop, hq⟩)
  have hind : ∀ (m : ℕ) (hm : m ≤ G.K),
      HasOpenConnPart {z ∈ G.carrierᶜ | ∀ h : m < G.K, z.re < (G.vpt ⟨m, h⟩).re}
        ((nL + 1) + ∑ k ∈ {j ∈ Finset.univ | j.val < m}, (outD k - 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : {z ∈ G.carrierᶜ | ∀ h : 0 < G.K, z.re < (G.vpt ⟨0, h⟩).re} =
          {z ∈ G.carrierᶜ | z.re < (G.vpt ⟨0, G.hK⟩).re} := by
        ext z; exact ⟨fun ⟨a, b⟩ => ⟨a, b G.hK⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩
      have h0 : ({j ∈ Finset.univ | j.val < 0} : Finset (Fin G.K)) = ∅ := by ext j; simp
      rw [heq, h0, Finset.sum_empty, add_zero]
      exact hbase
    | succ m ih =>
      intro hm
      have hmK : m < G.K := Nat.lt_of_succ_le hm
      have hprev : HasOpenConnPart {z ∈ G.carrierᶜ | z.re < (G.vpt ⟨m, hmK⟩).re}
          ((nL + 1) + ∑ k ∈ {j ∈ Finset.univ | j.val < m}, (outD k - 1)) := by
        have heq : {z ∈ G.carrierᶜ | ∀ h : m < G.K, z.re < (G.vpt ⟨m, h⟩).re} =
            {z ∈ G.carrierᶜ | z.re < (G.vpt ⟨m, hmK⟩).re} := by
          ext z; exact ⟨fun ⟨a, b⟩ => ⟨a, b hmK⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩
        exact heq ▸ ih hmK.le
      have hstep := G.sweep_step ⟨m, hmK⟩ hprev
      have hfilt : ({j ∈ Finset.univ | j.val < m + 1} : Finset (Fin G.K)) =
          insert ⟨m, hmK⟩ ({j ∈ Finset.univ | j.val < m} : Finset (Fin G.K)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnm : (⟨m, hmK⟩ : Fin G.K) ∉ ({j ∈ Finset.univ | j.val < m} : Finset (Fin G.K)) := by
        simp
      rw [hfilt, Finset.sum_insert hnm,
        show (nL + 1) + (outD ⟨m, hmK⟩ - 1 + ∑ k ∈ {j ∈ Finset.univ | j.val < m}, (outD k - 1)) =
          (nL + 1) + ∑ k ∈ {j ∈ Finset.univ | j.val < m}, (outD k - 1) + (outD ⟨m, hmK⟩ - 1)
          by omega]
      exact hstep
  have hfull := hind G.K le_rfl
  have hUeq : {z ∈ G.carrierᶜ | ∀ h : G.K < G.K, z.re < (G.vpt ⟨G.K, h⟩).re} = G.carrierᶜ := by
    ext z; simp
  have hFeq : ({j ∈ Finset.univ | j.val < G.K} : Finset (Fin G.K)) = Finset.univ := by
    ext j; simp
  rw [hUeq, hFeq] at hfull
  rw [hfull.natCard_components]
  have hout_pos : ∀ k : Fin G.K, 1 ≤ outD k := fun k => by
    obtain ⟨e, he⟩ := G.hout k
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨by simp, he⟩⟩
  have hsum_F : nL + ∑ k : Fin G.K, outD k = G.F := by
    have h1 : ∑ k : Fin G.K, outD k =
        ({e ∈ Finset.univ | G.lo e ≠ none} : Finset (Fin G.F)).card := by
      have hbi : (Finset.univ : Finset (Fin G.K)).biUnion
          (fun k => ({e ∈ Finset.univ | G.lo e = some k} : Finset (Fin G.F))) =
          ({e ∈ Finset.univ | G.lo e ≠ none} : Finset (Fin G.F)) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        cases G.lo e <;> simp
      rw [← hbi, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ e1 e2 =>
        hne (Option.some.inj (e1.symm.trans e2))
    rw [h1]
    have hd : Disjoint ({e ∈ Finset.univ | G.lo e = none} : Finset (Fin G.F))
        ({e ∈ Finset.univ | G.lo e ≠ none} : Finset (Fin G.F)) :=
      Finset.disjoint_filter.mpr fun _ _ h1' h2' => h2' h1'
    rw [← Finset.card_union_of_disjoint hd]
    have hun : ({e ∈ Finset.univ | G.lo e = none} : Finset (Fin G.F)) ∪
        ({e ∈ Finset.univ | G.lo e ≠ none} : Finset (Fin G.F)) = Finset.univ := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [hun, Finset.card_univ, Fintype.card_fin]
  have hsum_sub : (∑ k : Fin G.K, (outD k - 1)) + G.K = ∑ k : Fin G.K, outD k := by
    calc (∑ k : Fin G.K, (outD k - 1)) + G.K
        = ∑ k : Fin G.K, (outD k - 1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
      _ = ∑ k : Fin G.K, outD k :=
            Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hout_pos k)
  omega

private noncomputable def vtx (i : Fin 3) : ℂ := rootPoint 3 i.val

private noncomputable def rdir (n : ℕ) (i : Fin 3) (j : Fin n) : ℂ :=
  vtx i * rootPoint n j.val

private noncomputable def phi (n : ℕ) (j : ℕ) : ℝ :=
  2 * Real.pi * (j : ℝ) / (n : ℝ)

private noncomputable def rayAng (n : ℕ) (i : Fin 3) (j : Fin n) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / 3 + phi n j.val

private lemma exp_i_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I :=
  by simpa using Complex.exp_mul_I (θ : ℂ)

private lemma norm_exp_i (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma rdir_eq_exp (n : ℕ) (i : Fin 3) (j : Fin n) :
    rdir n i j = Complex.exp ((rayAng n i j : ℂ) * Complex.I) := by
  dsimp only [rdir, vtx, rootPoint, rayAng, phi]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma norm_vtx (i : Fin 3) : ‖vtx i‖ = 1 := by
  simpa [vtx, rootPoint] using norm_exp_i (2 * Real.pi * (i.val : ℝ) / 3)

private lemma vtx_ne_zero (i : Fin 3) : vtx i ≠ 0 :=
  fun h => by have := norm_vtx i; simp [h] at this

private lemma norm_rdir (n : ℕ) (i : Fin 3) (j : Fin n) : ‖rdir n i j‖ = 1 := by
  rw [rdir_eq_exp]; exact norm_exp_i _

private lemma rdir_ne_zero (n : ℕ) (i : Fin 3) (j : Fin n) : rdir n i j ≠ 0 :=
  fun h => by have := norm_rdir n i j; simp [h] at this

private lemma exp_i_eq_one_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = 1 ↔ ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h1 : (θ : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) :=
      mul_right_cancel₀ hne (by push_cast; linear_combination hk)
    exact Complex.ofReal_injective h1
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

private lemma exp_i_eq_iff (α β : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) ↔
      ∃ k : ℤ, α - β = (k : ℝ) * (2 * Real.pi) := by
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub,
    show (α : ℂ) * Complex.I - (β : ℂ) * Complex.I = ((α - β : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    exp_i_eq_one_iff]

private lemma vtx_ratio_one (i : Fin 3) :
    vtx (i + 1) / vtx i = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  dsimp only [vtx, rootPoint]
  rw [← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, exp_i_eq_iff]
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp; ring⟩
  · exact ⟨-1, by simp; ring⟩

private lemma vtx_ratio_two (i : Fin 3) :
    vtx (i + 2) / vtx i = Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  dsimp only [vtx, rootPoint]
  rw [← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, exp_i_eq_iff]
  fin_cases i
  · exact ⟨0, by simp; ring⟩
  · exact ⟨-1, by simp; ring⟩
  · exact ⟨-1, by simp; ring⟩

private lemma diff_vtx_one (i : Fin 3) :
    vtx (i + 1) / vtx i - 1 =
      (Real.sqrt 3 : ℂ) * Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
  rw [vtx_ratio_one, exp_i_eq, exp_i_eq]
  have hc1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hc2 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hs2 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hc1, hs1, hc2, hs2]; push_cast
  linear_combination (1 / 2 : ℂ) * hsq

private lemma diff_vtx_two (i : Fin 3) :
    vtx (i + 2) / vtx i - 1 =
      (Real.sqrt 3 : ℂ) * Complex.exp (((7 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
  rw [vtx_ratio_two, exp_i_eq, exp_i_eq]
  have hc1 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hs1 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have hc2 : Real.cos (7 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_six]
  have hs2 : Real.sin (7 * Real.pi / 6) = -1 / 2 := by
    rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_six]
    ring
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hc1, hs1, hc2, hs2]; push_cast
  linear_combination (1 / 2 : ℂ) * hsq

private lemma vtx_hit_iff {n : ℕ} (hn : 0 < n) (i k : Fin 3) (hki : k ≠ i) (j : Fin n)
    {u : ℝ} (hu : 0 ≤ u) :
    vtx k = vtx i + (u : ℂ) * rdir n i j ↔
      (k = i + 1 ∧ 12 * j.val = 5 * n ∧ u = Real.sqrt 3) ∨
      (k = i + 2 ∧ 12 * j.val = 7 * n ∧ u = Real.sqrt 3) := by
  have hk_cases : k = i + 1 ∨ k = i + 2 := by
    fin_cases i <;> fin_cases k <;> simp at hki ⊢
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsolve : ∀ (m : ℕ), m = 5 ∨ m = 7 →
      ((u : ℂ) * rootPoint n j.val =
        (Real.sqrt 3 : ℂ) * Complex.exp ((((m : ℝ) * Real.pi / 6 : ℝ) : ℂ) * Complex.I) ↔
        12 * j.val = m * n ∧ u = Real.sqrt 3) := by
    intro m hm
    constructor
    · intro heq
      have hnu : u = Real.sqrt 3 := by
        have := congrArg norm heq
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu,
          Real.norm_of_nonneg hs3.le, rootPoint, norm_exp_i, mul_one] at this
        exact this
      subst hnu
      have hs3c : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3.ne'
      have hexp := mul_left_cancel₀ hs3c heq
      dsimp only [rootPoint] at hexp
      rcases (exp_i_eq_iff _ _).mp hexp with ⟨z, hz⟩
      have hrat : (j.val : ℝ) / (n : ℝ) - (m : ℝ) / 12 = (z : ℝ) := by
        have h2p : 2 * Real.pi ≠ 0 := by positivity
        refine mul_right_cancel₀ h2p ?_
        linear_combination hz
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) / (n : ℝ) := by positivity
      have hj1 : (j.val : ℝ) / (n : ℝ) < 1 := (div_lt_one hn').mpr (Nat.cast_lt.mpr j.isLt)
      have hz_bd : (-1 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 := by
        rcases hm with rfl | rfl <;> constructor <;> linarith
      have hz0 : z = 0 := by
        have h1 : (-1 : ℤ) < z := by exact_mod_cast hz_bd.1
        have h2 : z < 1 := by exact_mod_cast hz_bd.2
        omega
      rw [hz0, Int.cast_zero, sub_eq_zero, div_eq_div_iff hn'.ne' (by norm_num)] at hrat
      exact ⟨by exact_mod_cast (show (12 : ℝ) * (j.val : ℝ) = (m : ℝ) * (n : ℝ) by linarith),
        rfl⟩
    · rintro ⟨hj, rfl⟩
      congr 1; dsimp only [rootPoint]
      congr 1; congr 1; congr 1
      exact ((div_eq_div_iff hn'.ne' (by norm_num)).mpr (by
          have hj' : (12 : ℝ) * (j.val : ℝ) = (m : ℝ) * (n : ℝ) := by exact_mod_cast hj
          calc 2 * Real.pi * (j.val : ℝ) * 6 = Real.pi * (12 * (j.val : ℝ)) := by ring
            _ = Real.pi * ((m : ℝ) * (n : ℝ)) := by rw [hj']
            _ = (m : ℝ) * Real.pi * (n : ℝ) := by ring))
  have hrew : vtx k = vtx i + (u : ℂ) * rdir n i j ↔
      (u : ℂ) * rootPoint n j.val = vtx k / vtx i - 1 := by
    have hvi := vtx_ne_zero i
    dsimp only [rdir]
    constructor
    · intro h
      rw [eq_sub_iff_add_eq, eq_div_iff hvi]; linear_combination h.symm
    · intro h
      rw [eq_sub_iff_add_eq, eq_div_iff hvi] at h; linear_combination h.symm
  rw [hrew]
  rcases hk_cases with rfl | rfl
  · have hne2 : i + 1 ≠ i + 2 := by fin_cases i <;> simp
    simp only [true_and, hne2, false_and, or_false]
    rw [diff_vtx_one]; exact hsolve 5 (Or.inl rfl)
  · have hne1 : i + 2 ≠ i + 1 := by fin_cases i <;> simp
    simp only [hne1, false_and, true_and, false_or]
    rw [diff_vtx_two]; exact hsolve 7 (Or.inr rfl)

private def isKept (n : ℕ) (j : Fin n) : Prop := 12 * j.val ≠ 7 * n

private def openRay (n : ℕ) (i : Fin 3) (j : Fin n) : Set ℂ :=
  {z : ℂ | ∃ t : ℝ, 0 < t ∧ (12 * j.val = 5 * n → t < Real.sqrt 3) ∧
    z = vtx i + (t : ℂ) * rdir n i j}

private lemma trace_eq_vtx_union_openRay {n : ℕ} (hn : 0 < n) :
    trace n = {z : ℂ | (∃ i : Fin 3, z = vtx i) ∨
      ∃ (i : Fin 3) (j : Fin n), isKept n j ∧ z ∈ openRay n i j} := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmem_trace : ∀ (i : Fin 3) (j : Fin n) (t : ℝ), 0 ≤ t →
      (12 * j.val = 5 * n ∨ 12 * j.val = 7 * n → t ≤ Real.sqrt 3) →
      vtx i + (t : ℂ) * rdir n i j ∈ trace n := by
    intro i j t ht hbd
    refine ⟨i.val, i.isLt, j.val, j.isLt, t, ht, rfl, fun k hk hki u hu heq => ?_⟩
    have hhit := (vtx_hit_iff hn i ⟨k, hk⟩ (fun h => hki (congrArg Fin.val h)) j hu).mp heq
    rcases hhit with ⟨_, h5, rfl⟩ | ⟨_, h7, rfl⟩
    · exact hbd (Or.inl h5)
    · exact hbd (Or.inr h7)
  ext z
  constructor
  · rintro ⟨iv, hiv, jv, hjv, t, ht, rfl, htrunc⟩
    have h1ne : ∀ a : Fin 3, a + 1 ≠ a := fun a => by fin_cases a <;> simp
    have h2ne : ∀ a : Fin 3, a + 2 ≠ a := fun a => by fin_cases a <;> simp
    have h21eq : ∀ a : Fin 3, (a + 2) + 1 = a := fun a => by fin_cases a <;> rfl
    let i : Fin 3 := ⟨iv, hiv⟩
    let j : Fin n := ⟨jv, hjv⟩
    change (∃ i' : Fin 3, vtx i + (t : ℂ) * rdir n i j = vtx i') ∨ _
    rcases eq_or_lt_of_le ht with rfl | htpos
    · exact Or.inl ⟨i, by simp⟩
    by_cases h7 : 12 * j.val = 7 * n
    · have h12 : 12 ∣ n :=
        Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 12 7) ⟨j.val, h7.symm⟩
      have htle : t ≤ Real.sqrt 3 := by
        refine htrunc (i + 2).val (i + 2).isLt (fun h => h2ne i (Fin.ext h)) (Real.sqrt 3) hs3.le ?_
        exact (vtx_hit_iff hn i (i + 2) (h2ne i) j hs3.le).mpr
          (Or.inr ⟨rfl, h7, rfl⟩)
      rcases eq_or_lt_of_le htle with rfl | htlt
      · refine Or.inl ⟨i + 2, ((vtx_hit_iff hn i (i + 2) (h2ne i) j
          hs3.le).mpr (Or.inr ⟨rfl, h7, rfl⟩)).symm⟩
      · let j5 : Fin n := ⟨5 * (n / 12), by omega⟩
        have hj5 : 12 * j5.val = 5 * n := by dsimp only [j5]; omega
        have hi21 : (i + 2) + 1 = i := h21eq i
        have hvi : vtx i = vtx (i + 2) + (Real.sqrt 3 : ℂ) * rdir n (i + 2) j5 :=
          (vtx_hit_iff hn (i + 2) i (fun h => h2ne i h.symm) j5 hs3.le).mpr
            (Or.inl ⟨hi21.symm, hj5, rfl⟩)
        have hvi2 : vtx (i + 2) = vtx i + (Real.sqrt 3 : ℂ) * rdir n i j :=
          (vtx_hit_iff hn i (i + 2) (h2ne i) j hs3.le).mpr
            (Or.inr ⟨rfl, h7, rfl⟩)
        have hopp : rdir n i j = -rdir n (i + 2) j5 := by
          have hs3c : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3.ne'
          refine mul_left_cancel₀ hs3c ?_
          linear_combination -(hvi + hvi2)
        refine Or.inr ⟨i + 2, j5, by dsimp only [isKept, j5]; omega,
          Real.sqrt 3 - t, by linarith, fun _ => by linarith, ?_⟩
        change vtx i + (t : ℂ) * rdir n i j = _
        rw [hopp]; push_cast; linear_combination hvi
    · by_cases h5 : 12 * j.val = 5 * n
      · have htle : t ≤ Real.sqrt 3 := by
          refine htrunc (i + 1).val (i + 1).isLt (fun h => h1ne i (Fin.ext h))
            (Real.sqrt 3) hs3.le ?_
          exact (vtx_hit_iff hn i (i + 1) (h1ne i) j hs3.le).mpr
            (Or.inl ⟨rfl, h5, rfl⟩)
        rcases eq_or_lt_of_le htle with rfl | htlt
        · exact Or.inl ⟨i + 1, ((vtx_hit_iff hn i (i + 1) (h1ne i) j
            hs3.le).mpr (Or.inl ⟨rfl, h5, rfl⟩)).symm⟩
        · exact Or.inr ⟨i, j, h7, t, htpos, fun _ => htlt, rfl⟩
      · exact Or.inr ⟨i, j, h7, t, htpos, fun h => (h5 h).elim, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, j, hkept, t, htpos, hlt5, rfl⟩)
    · simpa using hmem_trace i ⟨0, hn⟩ 0 le_rfl (fun h => by simp at h; omega)
    · exact hmem_trace i j t htpos.le fun h =>
        h.elim (fun h5 => (hlt5 h5).le) (fun h7 => (hkept h7).elim)

private lemma vtx_notMem_openRay {n : ℕ} (hn : 0 < n) (k i : Fin 3) (j : Fin n)
    (hk : isKept n j) : vtx k ∉ openRay n i j := by
  rintro ⟨t, ht, h5, heq⟩
  by_cases hki : k = i
  · subst hki
    have h0 : (t : ℂ) * rdir n k j = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp h0 with ht0 | hr0
    · linarith [Complex.ofReal_eq_zero.mp ht0]
    · exact rdir_ne_zero n k j hr0
  · rcases (vtx_hit_iff hn i k hki j ht.le).mp heq with ⟨_, hj5, rfl⟩ | ⟨_, hj7, _⟩
    · linarith [h5 hj5]
    · exact hk hj7

private lemma openRay_same_vtx_disjoint {n : ℕ} (hn : 0 < n) (i : Fin 3) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) : Disjoint (openRay n i j₁) (openRay n i j₂) := by
  refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, _, h₁⟩ ⟨t₂, ht₂, _, h₂⟩ => ?_
  have heq : (t₁ : ℂ) * rdir n i j₁ = (t₂ : ℂ) * rdir n i j₂ := by linear_combination h₂ - h₁
  have hteq : t₁ = t₂ := by
    have := congrArg norm heq
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₁.le,
      Real.norm_of_nonneg ht₂.le, norm_rdir, mul_one] at this
    exact this
  subst hteq
  have htc : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁.ne'
  have hreq : rootPoint n j₁.val = rootPoint n j₂.val :=
    mul_left_cancel₀ (vtx_ne_zero i) (mul_left_cancel₀ htc heq)
  dsimp only [rootPoint] at hreq
  rcases (exp_i_eq_iff _ _).mp hreq with ⟨k, hk⟩
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2p : 2 * Real.pi ≠ 0 := by positivity
  have hrat : ((j₁.val : ℝ) - (j₂.val : ℝ)) / (n : ℝ) = (k : ℝ) :=
    mul_right_cancel₀ h2p (by linear_combination hk)
  have hj1 : (j₁.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j₁.isLt
  have hj2 : (j₂.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j₂.isLt
  have hj10 : (0 : ℝ) ≤ (j₁.val : ℝ) := Nat.cast_nonneg _
  have hj20 : (0 : ℝ) ≤ (j₂.val : ℝ) := Nat.cast_nonneg _
  have hlt1 : (-1 : ℝ) < (k : ℝ) := by rw [← hrat, lt_div_iff₀ hn']; linarith
  have hgt1 : (k : ℝ) < 1 := by rw [← hrat, div_lt_iff₀ hn']; linarith
  have hk0 : k = 0 := by
    have a : (-1 : ℤ) < k := by exact_mod_cast hlt1
    have b : k < 1 := by exact_mod_cast hgt1
    omega
  rw [hk0, Int.cast_zero, div_eq_zero_iff] at hrat
  have hv : (j₁.val : ℝ) = (j₂.val : ℝ) := by linarith [hrat.resolve_right hn'.ne']
  exact hne (Fin.ext (Nat.cast_injective hv))

private lemma regionCount_one : regionCount 1 = 1 := by
  have hsub_ray : trace 1 = {z : ℂ | ∃ (i : Fin 3) (t : ℝ), 1 ≤ t ∧ z = (t : ℂ) * vtx i} := by
    rw [trace_eq_vtx_union_openRay (by norm_num)]
    ext z; constructor
    · rintro (⟨i, rfl⟩ | ⟨i, j, _, t, ht, _, rfl⟩)
      · exact ⟨i, 1, le_rfl, by simp⟩
      · have hj0 : j.val = 0 := by omega
        have hr : rdir 1 i j = vtx i := by rw [rdir, hj0]; simp [rootPoint]
        exact ⟨i, 1 + t, by linarith, by rw [hr]; push_cast; ring⟩
    · rintro ⟨i, t, ht, rfl⟩
      rcases eq_or_lt_of_le ht with rfl | hgt
      · exact Or.inl ⟨i, by simp⟩
      · refine Or.inr ⟨i, ⟨0, by norm_num⟩, by simp [isKept], t - 1, by linarith,
          fun h => by simp at h, ?_⟩
        have hr : rdir 1 i ⟨0, by norm_num⟩ = vtx i := by simp [rdir, rootPoint]
        rw [hr]; push_cast; ring
  have hball : Metric.ball (0 : ℂ) 1 ⊆ (trace 1)ᶜ := by
    intro z hz htr
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [hsub_ray] at htr
    rcases htr with ⟨i, t, ht, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_vtx, mul_one] at hz
    linarith
  have h0mem : (0 : ℂ) ∈ (trace 1)ᶜ := hball (Metric.mem_ball_self zero_lt_one)
  have hconn_zero : ∀ z ∈ (trace 1)ᶜ, ∃ S : Set ℂ, S ⊆ (trace 1)ᶜ ∧
      IsPreconnected S ∧ (0 : ℂ) ∈ S ∧ z ∈ S := by
    intro z hz
    by_cases hline : ∀ (i : Fin 3) (s : ℝ), 0 ≤ s → s ≤ 1 → (s : ℂ) * z ∉ trace 1
    · refine ⟨(fun s : ℝ => (s : ℂ) * z) '' Set.Icc 0 1, ?_,
        isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn,
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩⟩
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ htr
      exact hline 0 s hs0 hs1 htr
    · by_cases hzn : ‖z‖ < 1
      · exact ⟨Metric.ball 0 1, hball, (convex_ball_cplx 0 1).isPreconnected,
          Metric.mem_ball_self zero_lt_one, by rwa [Metric.mem_ball, dist_zero_right]⟩
      · exfalso
        have hex : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (s : ℂ) * z ∈ trace 1 := by
          by_contra hno
          exact hline fun i s hs0 hs1 htr => hno ⟨s, hs0, hs1, htr⟩
        rcases hex with ⟨s, hs0, hs1, htr⟩
        rw [hsub_ray] at htr
        rcases htr with ⟨i, t, ht, heq⟩
        have hspos : 0 < s := lt_of_le_of_ne hs0 fun h0 => by
          rw [← h0, Complex.ofReal_zero, zero_mul] at heq
          have := congrArg norm heq
          simp [norm_vtx, Real.norm_of_nonneg (show 0 ≤ t by linarith)] at this; linarith
        refine hz (hsub_ray.symm ▸ ⟨i, t / s, ?_, ?_⟩)
        · rw [le_div_iff₀ hspos]; nlinarith
        · have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
          refine mul_left_cancel₀ hsc ?_
          rw [heq, ← mul_assoc]; congr 1; exact_mod_cast (mul_div_cancel₀ t hspos.ne').symm
  have hpc : IsPreconnected ((trace 1)ᶜ : Set ℂ) := by
    intro A B hA hB hcov ⟨za, hza, hzaA⟩ ⟨zb, hzb, hzbB⟩
    rcases hcov h0mem with h0A | h0B
    · obtain ⟨S, hS, hSp, h0S, hzbS⟩ := hconn_zero zb hzb
      obtain ⟨w, hwS, hwA, hwB⟩ := hSp A B hA hB (hS.trans hcov) ⟨0, h0S, h0A⟩ ⟨zb, hzbS, hzbB⟩
      exact ⟨w, hS hwS, hwA, hwB⟩
    · obtain ⟨S, hS, hSp, h0S, hzaS⟩ := hconn_zero za hza
      obtain ⟨w, hwS, hwA, hwB⟩ := hSp A B hA hB (hS.trans hcov) ⟨za, hzaS, hzaA⟩ ⟨0, h0S, h0B⟩
      exact ⟨w, hS hwS, hwA, hwB⟩
  have hsub : Subsingleton (ConnectedComponents ↥((trace 1)ᶜ)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe y
    have hpre : PreconnectedSpace ↥((trace 1)ᶜ) := isPreconnected_iff_preconnectedSpace.mp hpc
    exact ConnectedComponents.coe_eq_coe.mpr
      (by rw [hpre.connectedComponent_eq_univ u, hpre.connectedComponent_eq_univ v])
  have hne : Nonempty (ConnectedComponents ↥((trace 1)ᶜ)) := ⟨ConnectedComponents.mk ⟨0, h0mem⟩⟩
  dsimp only [regionCount]
  have h1 : Nat.card (ConnectedComponents ↥((trace 1)ᶜ)) = 1 := by
    let u : Unique (ConnectedComponents ↥((trace 1)ᶜ)) :=
      ⟨⟨ConnectedComponents.mk ⟨0, h0mem⟩⟩, fun a => hsub.elim a _⟩
    exact (Nat.card_congr (Equiv.equivPUnit.{_, 1} (ConnectedComponents ↥((trace 1)ᶜ)))).trans
      Nat.card_unique
  exact_mod_cast h1

private def pairOk (n : ℕ) (j₀ j₁ : Fin n) : Prop :=
  12 * j₀.val ≠ 5 * n ∧ 12 * j₀.val ≠ 7 * n ∧ 12 * j₁.val ≠ 7 * n ∧
    if 12 * j₁.val = 5 * n then 5 * n < 12 * j₀.val ∧ 12 * j₀.val < 7 * n
    else
      (if 12 * j₀.val < 5 * n then 12 * j₀.val + 7 * n else 12 * j₀.val - 5 * n) +
        (if 12 * j₁.val < 7 * n then 7 * n - 12 * j₁.val else 19 * n - 12 * j₁.val) < 6 * n ∨
      18 * n < (if 12 * j₀.val < 5 * n then 12 * j₀.val + 7 * n else 12 * j₀.val - 5 * n) +
        (if 12 * j₁.val < 7 * n then 7 * n - 12 * j₁.val else 19 * n - 12 * j₁.val)

private def crs (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma crs_exp (α β : ℝ) :
    crs (Complex.exp ((α : ℂ) * Complex.I)) (Complex.exp ((β : ℂ) * Complex.I)) =
      Real.sin (β - α) := by
  simp only [crs, exp_i_eq, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero,
    add_zero, zero_add]
  rw [Real.sin_sub]; ring

private lemma crs_self (u : ℂ) : crs u u = 0 := by dsimp [crs]; ring

private lemma crs_sub_left (u₁ u₂ v : ℂ) : crs (u₁ - u₂) v = crs u₁ v - crs u₂ v := by
  dsimp [crs]; ring

private lemma crs_real_mul_left (t : ℝ) (u v : ℂ) : crs ((t : ℂ) * u) v = t * crs u v := by
  simp [crs, Complex.mul_re, Complex.mul_im]; ring

private lemma sin_pos_iff_of_lt_two_pi {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi)
    (hne : θ ≠ Real.pi) : 0 < Real.sin θ ↔ θ < Real.pi := by
  constructor
  · intro hs; by_contra hge
    have hgt : Real.pi < θ := lt_of_le_of_ne (not_lt.mp hge) hne.symm
    have : 0 < Real.sin (θ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this; linarith
  · exact Real.sin_pos_of_pos_of_lt_pi h0

private lemma sin_eq_zero_iff_of_Ioo {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) :
    Real.sin θ = 0 ↔ θ = Real.pi := by
  constructor
  · intro hs; by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · linarith [Real.sin_pos_of_pos_of_lt_pi h0 hl]
    · have : 0 < Real.sin (θ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
  · rintro rfl; exact Real.sin_pi

private lemma sin_add_third_sub (α : ℝ) :
    Real.sin (α + Real.pi / 3) - Real.sin α = Real.cos (α + Real.pi / 6) := by
  rw [show α + Real.pi / 3 = (α + Real.pi / 6) + Real.pi / 6 by ring,
    show α = (α + Real.pi / 6) - Real.pi / 6 by ring,
    Real.sin_add, Real.sin_sub, Real.sin_pi_div_six]; ring

private lemma pair_sin_alpha {n : ℕ} (hn : 0 < n) (j₀ : Fin n) :
    let a : ℕ := if 12 * j₀.val < 5 * n then 12 * j₀.val + 7 * n else 12 * j₀.val - 5 * n
    Real.sin (phi n j₀.val - 5 * Real.pi / 6) =
      Real.sin ((a : ℝ) * Real.pi / (6 * (n : ℝ))) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h6n : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have hmul : ∀ x : ℝ, (2 * Real.pi * (j₀.val : ℝ) / (n : ℝ) - x) * (6 * (n : ℝ)) =
      12 * Real.pi * (j₀.val : ℝ) - 6 * (n : ℝ) * x := fun x => by
    rw [sub_mul, show 2 * Real.pi * (j₀.val : ℝ) / (n : ℝ) * (6 * (n : ℝ)) =
      2 * Real.pi * (j₀.val : ℝ) / (n : ℝ) * (n : ℝ) * 6 by ring,
      div_mul_cancel₀ _ hn'.ne']; ring
  dsimp only [phi]; split_ifs with hlt
  · push_cast
    rw [show 2 * Real.pi * (j₀.val : ℝ) / (n : ℝ) - 5 * Real.pi / 6 =
      (12 * (j₀.val : ℝ) + 7 * (n : ℝ)) * Real.pi / (6 * (n : ℝ)) - 2 * Real.pi by
      refine mul_right_cancel₀ h6n.ne' ?_
      rw [hmul, sub_mul, div_mul_cancel₀ _ h6n.ne']; ring, Real.sin_sub_two_pi]
  · rw [Nat.cast_sub (Nat.le_of_not_lt hlt)]; push_cast; congr 1
    refine mul_right_cancel₀ h6n.ne' ?_
    rw [hmul, div_mul_cancel₀ _ h6n.ne']; ring

private lemma pair_sin_beta {n : ℕ} (hn : 0 < n) (j₁ : Fin n) :
    let b : ℕ := if 12 * j₁.val < 7 * n then 7 * n - 12 * j₁.val else 19 * n - 12 * j₁.val
    Real.sin (2 * Real.pi / 3 + phi n j₁.val - 5 * Real.pi / 6) =
      Real.sin ((b : ℝ) * Real.pi / (6 * (n : ℝ))) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h6n : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have hj1 := j₁.isLt
  have hmul : (2 * Real.pi / 3 + 2 * Real.pi * (j₁.val : ℝ) / (n : ℝ) - 5 * Real.pi / 6) *
      (6 * (n : ℝ)) = (12 * (j₁.val : ℝ) - (n : ℝ)) * Real.pi := by
    rw [sub_mul, add_mul, show 2 * Real.pi * (j₁.val : ℝ) / (n : ℝ) * (6 * (n : ℝ)) =
      2 * Real.pi * (j₁.val : ℝ) / (n : ℝ) * (n : ℝ) * 6 by ring,
      div_mul_cancel₀ _ hn'.ne']; ring
  dsimp only [phi]; split_ifs with hlt
  · rw [Nat.cast_sub hlt.le]; push_cast
    rw [show 2 * Real.pi / 3 + 2 * Real.pi * (j₁.val : ℝ) / (n : ℝ) - 5 * Real.pi / 6 =
      Real.pi - (7 * (n : ℝ) - 12 * (j₁.val : ℝ)) * Real.pi / (6 * (n : ℝ)) by
      refine mul_right_cancel₀ h6n.ne' ?_
      rw [hmul]; symm; rw [sub_mul, div_mul_cancel₀ _ h6n.ne']; ring, Real.sin_pi_sub]
  · rw [Nat.cast_sub (show 12 * j₁.val ≤ 19 * n by omega)]; push_cast
    rw [show 2 * Real.pi / 3 + 2 * Real.pi * (j₁.val : ℝ) / (n : ℝ) - 5 * Real.pi / 6 =
      (Real.pi - (19 * (n : ℝ) - 12 * (j₁.val : ℝ)) * Real.pi / (6 * (n : ℝ))) + 2 * Real.pi by
      refine mul_right_cancel₀ h6n.ne' ?_
      rw [hmul]; symm; rw [add_mul, sub_mul, div_mul_cancel₀ _ h6n.ne']; ring,
      Real.sin_add_two_pi, Real.sin_pi_sub]

private lemma pair_sin_det {n : ℕ} (hn : 0 < n) (j₀ j₁ : Fin n) :
    let a : ℕ := if 12 * j₀.val < 5 * n then 12 * j₀.val + 7 * n else 12 * j₀.val - 5 * n
    let b : ℕ := if 12 * j₁.val < 7 * n then 7 * n - 12 * j₁.val else 19 * n - 12 * j₁.val
    Real.sin (2 * Real.pi / 3 + phi n j₁.val - phi n j₀.val) =
      Real.sin ((a : ℝ) * Real.pi / (6 * (n : ℝ)) +
        (b : ℝ) * Real.pi / (6 * (n : ℝ))) := by
  intro a b
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have h6e : (6 * (n : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hne
  have hj1 := j₁.isLt
  let α : ℝ := (a : ℝ) * Real.pi / (6 * (n : ℝ))
  let β : ℝ := (b : ℝ) * Real.pi / (6 * (n : ℝ))
  have h0 : phi n j₀.val - 5 * Real.pi / 6 =
      α - if 12 * j₀.val < 5 * n then 2 * Real.pi else 0 := by
    dsimp only [phi, α, a]; split_ifs with hlt
    · push_cast; field_simp [hne, h6e]; ring
    · rw [Nat.cast_sub (Nat.le_of_not_lt hlt)]; push_cast; field_simp [hne, h6e]; ring
  have h1 : 2 * Real.pi / 3 + phi n j₁.val - 5 * Real.pi / 6 =
      Real.pi - β + if 12 * j₁.val < 7 * n then 0 else 2 * Real.pi := by
    dsimp only [phi, β, b]; split_ifs with hlt
    · rw [Nat.cast_sub hlt.le]; push_cast; field_simp [hne, h6e]; ring
    · rw [Nat.cast_sub (show 12 * j₁.val ≤ 19 * n by omega)]
      push_cast; field_simp [hne, h6e]; ring
  rw [show 2 * Real.pi / 3 + phi n j₁.val - phi n j₀.val =
    (2 * Real.pi / 3 + phi n j₁.val - 5 * Real.pi / 6) -
      (phi n j₀.val - 5 * Real.pi / 6) by ring, h0, h1]
  split_ifs
  · rw [show Real.pi - β + 0 - (α - 2 * Real.pi) = Real.pi - (α + β) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub]
  · rw [show Real.pi - β + 0 - (α - 0) = Real.pi - (α + β) by ring, Real.sin_pi_sub]
  · rw [show Real.pi - β + 2 * Real.pi - (α - 2 * Real.pi) =
      Real.pi - (α + β) + 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_pi_sub]
  · rw [show Real.pi - β + 2 * Real.pi - (α - 0) = Real.pi - (α + β) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub]

private lemma openRay_inter_iff_pairOk {n : ℕ} (hn : 0 < n) (i : Fin 3) (j₀ j₁ : Fin n)
    (hk₀ : isKept n j₀) (hk₁ : isKept n j₁) :
    ((openRay n i j₀ ∩ openRay n (i + 1) j₁).Nonempty ↔ pairOk n j₀ j₁) ∧
      (∀ z₁ z₂, z₁ ∈ openRay n i j₀ ∩ openRay n (i + 1) j₁ →
        z₂ ∈ openRay n i j₀ ∩ openRay n (i + 1) j₁ → z₁ = z₂) := by
  dsimp only [isKept] at hk₀ hk₁
  let a : ℕ := if 12 * j₀.val < 5 * n then 12 * j₀.val + 7 * n else 12 * j₀.val - 5 * n
  let b : ℕ := if 12 * j₁.val < 7 * n then 7 * n - 12 * j₁.val else 19 * n - 12 * j₁.val
  have ha_lt : a < 12 * n := by dsimp only [a]; split_ifs <;> omega
  have hb_pos : 0 < b := by dsimp only [b]; split_ifs <;> omega
  have hb_lt : b < 12 * n := by dsimp only [b]; split_ifs <;> omega
  let α : ℝ := (a : ℝ) * Real.pi / (6 * (n : ℝ))
  let β : ℝ := (b : ℝ) * Real.pi / (6 * (n : ℝ))
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h6n : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hα_lt : α < 2 * Real.pi := by
    dsimp only [α]; rw [div_lt_iff₀ h6n]
    have : (a : ℝ) < 12 * (n : ℝ) := by exact_mod_cast ha_lt
    nlinarith
  have hβ_pos : 0 < β := by
    dsimp only [β]; exact div_pos (mul_pos (Nat.cast_pos.mpr hb_pos) hpi) h6n
  have hβ_lt : β < 2 * Real.pi := by
    dsimp only [β]; rw [div_lt_iff₀ h6n]
    have : (b : ℝ) < 12 * (n : ℝ) := by exact_mod_cast hb_lt
    nlinarith
  let φ₀ : ℝ := phi n j₀.val
  let φ₁ : ℝ := phi n j₁.val
  have hsin_α : Real.sin (φ₀ - 5 * Real.pi / 6) = Real.sin α := pair_sin_alpha hn j₀
  have hsin_β : Real.sin (2 * Real.pi / 3 + φ₁ - 5 * Real.pi / 6) = Real.sin β :=
    pair_sin_beta hn j₁
  have hsin_D : Real.sin (2 * Real.pi / 3 + φ₁ - φ₀) = Real.sin (α + β) :=
    pair_sin_det hn j₀ j₁
  let e₀ : ℂ := Complex.exp ((φ₀ : ℂ) * Complex.I)
  let e₁ : ℂ := Complex.exp (((2 * Real.pi / 3 + φ₁ : ℝ) : ℂ) * Complex.I)
  let e₅ : ℂ := Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)
  have hnorm_eq : ∀ t₀ t₁ : ℝ,
      vtx i + (t₀ : ℂ) * rdir n i j₀ = vtx (i + 1) + (t₁ : ℂ) * rdir n (i + 1) j₁ ↔
      (t₀ : ℂ) * e₀ - (t₁ : ℂ) * e₁ = (Real.sqrt 3 : ℂ) * e₅ := by
    intro t₀ t₁
    have hvi := vtx_ne_zero i
    have hr1 : rdir n (i + 1) j₁ / vtx i = e₁ := by
      dsimp only [rdir, e₁, rootPoint, φ₁, phi]
      rw [mul_div_right_comm, vtx_ratio_one, ← Complex.exp_add]; congr 1; push_cast; ring
    have hr0 : rdir n i j₀ / vtx i = e₀ := by
      dsimp only [rdir, e₀, rootPoint, φ₀, phi]; exact mul_div_cancel_left₀ _ hvi
    have hdv : vtx (i + 1) / vtx i - 1 = (Real.sqrt 3 : ℂ) * e₅ := diff_vtx_one i
    constructor
    · intro h
      have hd : (t₀ : ℂ) * (rdir n i j₀ / vtx i) - (t₁ : ℂ) * (rdir n (i + 1) j₁ / vtx i) =
          vtx (i + 1) / vtx i - 1 := by
        calc (t₀ : ℂ) * (rdir n i j₀ / vtx i) - (t₁ : ℂ) * (rdir n (i + 1) j₁ / vtx i)
            = ((t₀ : ℂ) * rdir n i j₀ - (t₁ : ℂ) * rdir n (i + 1) j₁) / vtx i := by ring
          _ = (vtx (i + 1) - vtx i) / vtx i := by congr 1; linear_combination h
          _ = vtx (i + 1) / vtx i - 1 := by rw [sub_div, div_self hvi]
      rwa [hr0, hr1, hdv] at hd
    · intro h
      rw [← hr0, ← hr1, ← hdv] at h
      have h' : ((t₀ : ℂ) * (rdir n i j₀ / vtx i) - (t₁ : ℂ) * (rdir n (i + 1) j₁ / vtx i)) *
          vtx i = (vtx (i + 1) / vtx i - 1) * vtx i := congrArg (· * vtx i) h
      rw [sub_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hvi, mul_assoc,
        div_mul_cancel₀ _ hvi, div_mul_cancel₀ _ hvi, one_mul] at h'
      linear_combination h'
  have hcrs_eq : ∀ t₀ t₁ : ℝ, (t₀ : ℂ) * e₀ - (t₁ : ℂ) * e₁ = (Real.sqrt 3 : ℂ) * e₅ →
      t₀ * Real.sin (α + β) = Real.sqrt 3 * Real.sin β ∧
      t₁ * Real.sin (α + β) = Real.sqrt 3 * Real.sin α := by
    intro t₀ t₁ heq
    have c1 := congrArg (fun w => crs w e₁) heq
    have c0 := congrArg (fun w => crs w e₀) heq
    simp only [crs_sub_left, crs_real_mul_left, crs_self, mul_zero, sub_zero, zero_sub,
      e₀, e₁, e₅, crs_exp] at c1 c0
    rw [hsin_D, show 2 * Real.pi / 3 + φ₁ - 5 * Real.pi / 6 = _ from rfl, hsin_β] at c1
    rw [show φ₀ - (2 * Real.pi / 3 + φ₁) = -(2 * Real.pi / 3 + φ₁ - φ₀) by ring, Real.sin_neg,
      hsin_D, hsin_α] at c0
    exact ⟨by linarith, by linarith⟩
  have hD_ne_of_inter : ∀ t₀ t₁ : ℝ, 0 < t₀ → 0 < t₁ →
      (12 * j₀.val = 5 * n → t₀ < Real.sqrt 3) →
      (t₀ : ℂ) * e₀ - (t₁ : ℂ) * e₁ = (Real.sqrt 3 : ℂ) * e₅ →
      Real.sin (α + β) ≠ 0 := by
    intro t₀ t₁ ht₀ ht₁ h5₀ heq hD0
    obtain ⟨eβ, eα⟩ := hcrs_eq t₀ t₁ heq
    rw [hD0, mul_zero] at eβ eα
    have hsβ : Real.sin β = 0 := (mul_eq_zero.mp eβ.symm).resolve_left hs3.ne'
    have hsα : Real.sin α = 0 := (mul_eq_zero.mp eα.symm).resolve_left hs3.ne'
    have hβ_pi : β = Real.pi := (sin_eq_zero_iff_of_Ioo hβ_pos hβ_lt).mp hsβ
    have hb6 : b = 6 * n := by
      dsimp only [β] at hβ_pi
      rw [div_eq_iff h6n.ne'] at hβ_pi
      have : (b : ℝ) = 6 * (n : ℝ) := mul_right_cancel₀ hpi.ne' (by linarith)
      exact_mod_cast this
    have hj1 : 12 * j₁.val = n := by dsimp only [b] at hb6; split_ifs at hb6 <;> omega
    have he1 : e₁ = e₅ := by
      dsimp only [e₁, e₅, φ₁, phi]
      congr 1; congr 1; congr 1
      have h' : (12 : ℝ) * (j₁.val : ℝ) = (n : ℝ) := by exact_mod_cast hj1
      refine mul_right_cancel₀ hn'.ne' ?_
      rw [add_mul, div_mul_cancel₀ _ hn'.ne']
      linear_combination Real.pi / 6 * h'
    have ha06 : a = 0 ∨ a = 6 * n := by
      rcases Nat.eq_zero_or_pos a with ha0 | hap
      · exact Or.inl ha0
      · right
        have hαp : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr hap) hpi) h6n
        have hα_pi := (sin_eq_zero_iff_of_Ioo hαp hα_lt).mp hsα
        dsimp only [α] at hα_pi; rw [div_eq_iff h6n.ne'] at hα_pi
        have : (a : ℝ) = 6 * (n : ℝ) := mul_right_cancel₀ hpi.ne' (by linarith)
        exact_mod_cast this
    rcases ha06 with ha0 | ha6
    · have hj0 : 12 * j₀.val = 5 * n := by dsimp only [a] at ha0; split_ifs at ha0 <;> omega
      have he0 : e₀ = e₅ := by
        dsimp only [e₀, e₅, φ₀, phi]; congr 1; congr 1
        have h' : (12 : ℝ) * (j₀.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast hj0
        congr 1; rw [div_eq_div_iff hn'.ne' (by norm_num)]
        calc 2 * Real.pi * (j₀.val : ℝ) * 6 = Real.pi * (12 * (j₀.val : ℝ)) := by ring
          _ = Real.pi * (5 * (n : ℝ)) := by rw [h']
          _ = 5 * Real.pi * (n : ℝ) := by ring
      rw [he0, he1, ← sub_mul, ← Complex.ofReal_sub] at heq
      have hts : t₀ - t₁ = Real.sqrt 3 :=
        Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) heq)
      linarith [h5₀ hj0]
    · have hj0 : 12 * j₀.val = 11 * n := by dsimp only [a] at ha6; split_ifs at ha6 <;> omega
      have he0 : e₀ = -e₅ := by
        dsimp only [e₀, e₅, φ₀, phi]
        have : 2 * Real.pi * (j₀.val : ℝ) / (n : ℝ) = 5 * Real.pi / 6 + Real.pi := by
          have h' : (12 : ℝ) * (j₀.val : ℝ) = 11 * (n : ℝ) := by exact_mod_cast hj0
          rw [div_eq_iff hn'.ne']; linear_combination Real.pi / 6 * h'
        rw [this]; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [he0, he1, show (t₀ : ℂ) * -e₅ - (t₁ : ℂ) * e₅ = ((-(t₀ + t₁) : ℝ) : ℂ) * e₅ by
        push_cast; ring] at heq
      have hts : -(t₀ + t₁) = Real.sqrt 3 :=
        Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) heq)
      linarith
  have huniq : ∀ z₁ z₂, z₁ ∈ openRay n i j₀ ∩ openRay n (i + 1) j₁ →
      z₂ ∈ openRay n i j₀ ∩ openRay n (i + 1) j₁ → z₁ = z₂ := by
    rintro z₁ z₂ ⟨⟨t₀, ht₀, h5₀, rfl⟩, ⟨t₁, ht₁, _, heq1⟩⟩
      ⟨⟨s₀, _, _, rfl⟩, ⟨s₁, _, _, heq2⟩⟩
    have n1 := (hnorm_eq t₀ t₁).mp heq1
    have n2 := (hnorm_eq s₀ s₁).mp heq2
    have hD := hD_ne_of_inter t₀ t₁ ht₀ ht₁ h5₀ n1
    have ht0s0 : t₀ = s₀ := mul_right_cancel₀ hD
      ((hcrs_eq t₀ t₁ n1).1.trans (hcrs_eq s₀ s₁ n2).1.symm)
    rw [ht0s0]
  refine ⟨⟨?_, ?_⟩, huniq⟩
  · rintro ⟨z, ⟨t₀, ht₀, h5₀, rfl⟩, ⟨t₁, ht₁, h5₁, heq⟩⟩
    have n1 := (hnorm_eq t₀ t₁).mp heq
    have hD := hD_ne_of_inter t₀ t₁ ht₀ ht₁ h5₀ n1
    obtain ⟨eβ, eα⟩ := hcrs_eq t₀ t₁ n1
    have hj0_ne5 : 12 * j₀.val ≠ 5 * n := by
      intro h5
      have ha0 : a = 0 := by dsimp only [a]; split_ifs <;> omega
      have hα0 : Real.sin α = 0 := by simp [α, ha0]
      rw [hα0, mul_zero] at eα
      exact hD ((mul_eq_zero.mp eα).resolve_left ht₁.ne')
    have ha_pos : 0 < a := by dsimp only [a]; split_ifs <;> omega
    have hα_pos : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr ha_pos) hpi) h6n
    refine ⟨hj0_ne5, hk₀, hk₁, ?_⟩
    have hsame : (0 < Real.sin (α + β) ∧ 0 < Real.sin α ∧ 0 < Real.sin β) ∨
        (Real.sin (α + β) < 0 ∧ Real.sin α < 0 ∧ Real.sin β < 0) := by
      rcases lt_or_gt_of_ne hD with hneg | hpos
      · right; refine ⟨hneg, ?_, ?_⟩
        · have : Real.sqrt 3 * Real.sin α < 0 := by rw [← eα]; exact mul_neg_of_pos_of_neg ht₁ hneg
          nlinarith
        · have : Real.sqrt 3 * Real.sin β < 0 := by rw [← eβ]; exact mul_neg_of_pos_of_neg ht₀ hneg
          nlinarith
      · left; refine ⟨hpos, ?_, ?_⟩
        · have : 0 < Real.sqrt 3 * Real.sin α := by rw [← eα]; exact mul_pos ht₁ hpos
          nlinarith
        · have : 0 < Real.sqrt 3 * Real.sin β := by rw [← eβ]; exact mul_pos ht₀ hpos
          nlinarith
    have hcases : (a + b < 6 * n) ∨ (18 * n < a + b) := by
      rcases hsame with ⟨hDp, hαp, hβp⟩ | ⟨hDn, hαn, hβn⟩
      · left
        have hαl : α < Real.pi := by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with he | hg
          · rw [← he, Real.sin_pi] at hαp; linarith
          · have := Real.sin_pos_of_pos_of_lt_pi (show 0 < α - Real.pi by linarith) (by linarith)
            rw [Real.sin_sub_pi] at this; linarith
        have hβl : β < Real.pi := by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with he | hg
          · rw [← he, Real.sin_pi] at hβp; linarith
          · have := Real.sin_pos_of_pos_of_lt_pi (show 0 < β - Real.pi by linarith) (by linarith)
            rw [Real.sin_sub_pi] at this; linarith
        have hsuml : α + β < Real.pi :=
          (sin_pos_iff_of_lt_two_pi (by linarith) (by linarith)
            (fun he => by rw [he, Real.sin_pi] at hDp; linarith)).mp hDp
        have hab' : ((a + b : ℕ) : ℝ) * Real.pi < 6 * (n : ℝ) * Real.pi := by
          have : α + β = ((a + b : ℕ) : ℝ) * Real.pi / (6 * (n : ℝ)) := by
            dsimp only [α, β]; push_cast; ring
          rw [this, div_lt_iff₀ h6n] at hsuml; linarith
        have : ((a + b : ℕ) : ℝ) < ((6 * n : ℕ) : ℝ) := by
          exact (mul_lt_mul_iff_left₀ hpi).mp (by push_cast at hab' ⊢; linarith)
        exact_mod_cast this
      · right
        have hαg : Real.pi < α := by
          by_contra hle
          have := Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le (not_lt.mp hle); linarith
        have hβg : Real.pi < β := by
          by_contra hle
          have := Real.sin_nonneg_of_nonneg_of_le_pi hβ_pos.le (not_lt.mp hle); linarith
        have hsumg : 3 * Real.pi < α + β := by
          by_contra hle
          have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ α + β - 2 * Real.pi by linarith)
            (by linarith)
          rw [Real.sin_sub_two_pi] at this; linarith
        have hab' : 18 * (n : ℝ) * Real.pi < ((a + b : ℕ) : ℝ) * Real.pi := by
          have : α + β = ((a + b : ℕ) : ℝ) * Real.pi / (6 * (n : ℝ)) := by
            dsimp only [α, β]; push_cast; ring
          rw [this, lt_div_iff₀ h6n] at hsumg; linarith
        have : ((18 * n : ℕ) : ℝ) < ((a + b : ℕ) : ℝ) := by
          exact (mul_lt_mul_iff_left₀ hpi).mp (by push_cast at hab' ⊢; linarith)
        exact_mod_cast this
    by_cases hj15 : 12 * j₁.val = 5 * n
    · rw [if_pos hj15]
      have hb2 : b = 2 * n := by dsimp only [b]; split_ifs <;> omega
      have hβ3 : β = Real.pi / 3 := by
        dsimp only [β]
        rw [hb2, Nat.cast_mul, Nat.cast_ofNat, div_eq_div_iff h6n.ne' (by norm_num)]; ring
      have ha4 : a < 4 * n := by omega
      have hDp : 0 < Real.sin (α + β) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by linarith) ?_
        have : α + β = ((a + b : ℕ) : ℝ) * Real.pi / (6 * (n : ℝ)) := by
          dsimp only [α, β]; push_cast; ring
        rw [this, div_lt_iff₀ h6n]
        have : ((a + b : ℕ) : ℝ) < 6 * (n : ℝ) :=
          by exact_mod_cast (show a + b < 6 * n by omega)
        nlinarith
      have hlt_s3 := h5₁ hj15
      have hsin_lt : Real.sin α < Real.sin (α + Real.pi / 3) := by
        have : Real.sqrt 3 * Real.sin α < Real.sqrt 3 * Real.sin (α + β) := by
          rw [← eα]; exact mul_lt_mul_of_pos_right hlt_s3 hDp
        rw [← hβ3]; exact lt_of_mul_lt_mul_left this hs3.le
      have hcos_pos : 0 < Real.cos (α + Real.pi / 6) := by
        have hdiff := sin_add_third_sub α
        linarith
      have hα_lt3 : α < Real.pi / 3 := by
        by_contra hge
        have h1 : Real.pi / 2 ≤ α + Real.pi / 6 := by linarith
        have h2 : α + Real.pi / 6 < Real.pi := by
          have : (a : ℝ) < 4 * (n : ℝ) := by exact_mod_cast ha4
          dsimp only [α]
          have : (a : ℝ) * Real.pi / (6 * (n : ℝ)) < 2 * Real.pi / 3 := by
            rw [div_lt_div_iff₀ h6n (by norm_num)]; nlinarith
          linarith
        have hcn : Real.cos (α + Real.pi / 6) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
        linarith
      have ha2 : a < 2 * n := by
        dsimp only [α] at hα_lt3
        rw [div_lt_div_iff₀ h6n (by norm_num)] at hα_lt3
        have : (a : ℝ) < 2 * (n : ℝ) := lt_of_mul_lt_mul_right (by linarith) hpi.le
        exact_mod_cast this
      dsimp only [a] at ha2 ha_pos; split_ifs at ha2 ha_pos <;> omega
    · rw [if_neg hj15]; exact hcases
  · rintro ⟨hj05, _, _, hcond⟩
    have ha_pos : 0 < a := by dsimp only [a]; split_ifs <;> omega
    have hα_pos : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr ha_pos) hpi) h6n
    have hab_eq : α + β = ((a + b : ℕ) : ℝ) * Real.pi / (6 * (n : ℝ)) := by
      dsimp only [α, β]; push_cast; ring
    have hcond' : a + b < 6 * n ∨ 18 * n < a + b := by
      by_cases hj15 : 12 * j₁.val = 5 * n
      · left; rw [if_pos hj15] at hcond; dsimp only [a, b]; split_ifs <;> omega
      · rw [if_neg hj15] at hcond; exact hcond
    have hsigns : (0 < Real.sin (α + β) ∧ 0 < Real.sin α ∧ 0 < Real.sin β) ∨
        (Real.sin (α + β) < 0 ∧ Real.sin α < 0 ∧ Real.sin β < 0) := by
      rcases hcond' with hlt6 | hgt18
      · left
        have hsuml : α + β < Real.pi := by
          rw [hab_eq, div_lt_iff₀ h6n]
          have : ((a + b : ℕ) : ℝ) < 6 * (n : ℝ) := by exact_mod_cast hlt6
          nlinarith
        exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) hsuml,
          Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith),
          Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith)⟩
      · right
        have hsumg : 3 * Real.pi < α + β := by
          rw [hab_eq, lt_div_iff₀ h6n]
          have : 18 * (n : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast hgt18
          nlinarith
        have hsin_neg : ∀ θ : ℝ, Real.pi < θ → θ < 2 * Real.pi → Real.sin θ < 0 := fun θ g1 g2 => by
          have := Real.sin_pos_of_pos_of_lt_pi (show 0 < θ - Real.pi by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this; linarith
        refine ⟨?_, hsin_neg α (by linarith) hα_lt, hsin_neg β (by linarith) hβ_lt⟩
        rw [← Real.sin_sub_two_pi]
        exact hsin_neg (α + β - 2 * Real.pi) (by linarith) (by linarith)
    have hD : Real.sin (α + β) ≠ 0 := by rcases hsigns with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    let t₀ : ℝ := Real.sqrt 3 * Real.sin β / Real.sin (α + β)
    let t₁ : ℝ := Real.sqrt 3 * Real.sin α / Real.sin (α + β)
    have ht₀ : 0 < t₀ := by
      dsimp only [t₀]; rcases hsigns with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact div_pos (mul_pos hs3 h3) h1
      · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs3 h3) h1
    have ht₁ : 0 < t₁ := by
      dsimp only [t₁]; rcases hsigns with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact div_pos (mul_pos hs3 h2) h1
      · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs3 h2) h1
    have hvec : (t₀ : ℂ) * e₀ - (t₁ : ℂ) * e₁ = (Real.sqrt 3 : ℂ) * e₅ := by
      let δ : ℂ := ((t₀ : ℂ) * e₀ - (t₁ : ℂ) * e₁) - (Real.sqrt 3 : ℂ) * e₅
      have hc1 : crs δ e₁ = 0 := by
        simp only [δ, crs_sub_left, crs_real_mul_left, crs_self, mul_zero, sub_zero,
          e₀, e₁, e₅, crs_exp, hsin_β]
        rw [hsin_D]; dsimp only [t₀]; rw [div_mul_cancel₀ _ hD]; ring
      have hc0 : crs δ e₀ = 0 := by
        simp only [δ, crs_sub_left, crs_real_mul_left, crs_self, mul_zero, zero_sub,
          e₀, e₁, e₅, crs_exp, hsin_α]
        rw [show φ₀ - (2 * Real.pi / 3 + φ₁) = -(2 * Real.pi / 3 + φ₁ - φ₀) by ring,
          Real.sin_neg, hsin_D]
        dsimp only [t₁]; rw [mul_neg, div_mul_cancel₀ _ hD]; ring
      have hdet : crs e₀ e₁ ≠ 0 := by simp only [e₀, e₁, crs_exp]; rw [hsin_D]; exact hD
      have hlin : ∀ u a b : ℂ, crs u b = 0 → crs u a = 0 → crs a b ≠ 0 → u = 0 :=
        fun u a b h1 h0 hd => Complex.ext
          ((mul_eq_zero.mp (show u.re * crs a b = 0 by
            dsimp only [crs] at h1 h0 ⊢;
            linear_combination a.re * h1 - b.re * h0)).resolve_right hd)
          ((mul_eq_zero.mp (show u.im * crs a b = 0 by
            dsimp only [crs] at h1 h0 ⊢;
            linear_combination a.im * h1 - b.im * h0)).resolve_right hd)
      have hδ0 : δ = 0 := hlin δ e₀ e₁ hc1 hc0 hdet
      exact sub_eq_zero.mp hδ0
    refine ⟨vtx i + (t₀ : ℂ) * rdir n i j₀,
      ⟨t₀, ht₀, fun h => (hj05 h).elim, rfl⟩,
      ⟨t₁, ht₁, fun hj15 => ?_, (hnorm_eq t₀ t₁).mpr hvec⟩⟩
    rw [if_pos hj15] at hcond
    have ha2 : a < 2 * n := by dsimp only [a]; split_ifs <;> omega
    have hb2 : b = 2 * n := by dsimp only [b]; split_ifs <;> omega
    have hα3 : α < Real.pi / 3 := by
      dsimp only [α]; rw [div_lt_div_iff₀ h6n (by norm_num)]
      have ha2' : (a : ℝ) < 2 * (n : ℝ) := by exact_mod_cast ha2
      have hm : (a : ℝ) * Real.pi < 2 * (n : ℝ) * Real.pi := mul_lt_mul_of_pos_right ha2' hpi
      linarith
    have hβ3 : β = Real.pi / 3 := by
      dsimp only [β]
      rw [hb2, Nat.cast_mul, Nat.cast_ofNat, div_eq_div_iff h6n.ne' (by norm_num)]; ring
    have hdiff : Real.sin (α + β) - Real.sin α = Real.cos (α + Real.pi / 6) := by
      rw [hβ3]; exact sin_add_third_sub α
    have hcp : 0 < Real.cos (α + Real.pi / 6) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hDp : 0 < Real.sin (α + β) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by rw [hβ3]; linarith)
    dsimp only [t₁]; rw [div_lt_iff₀ hDp]; nlinarith

private def tripleOk (n : ℕ) (j : Fin 3 → Fin n) : Prop :=
  pairOk n (j 0) (j 1) ∧ pairOk n (j 1) (j 2) ∧ pairOk n (j 2) (j 0)

private def psiOf (n : ℕ) (j : Fin 3 → Fin n) (k : Fin 3) : ℕ :=
  ((j (k + 1)).val + (j (k + 2)).val + n - (j k).val) % n

private lemma three_sine_det_identity (φ₀ φ₁ φ₂ : ℝ) :
    Real.sin φ₀ * Real.sin (2 * Real.pi / 3 + φ₂ - φ₁) +
    Real.sin φ₁ * Real.sin (2 * Real.pi / 3 + φ₀ - φ₂) +
    Real.sin φ₂ * Real.sin (2 * Real.pi / 3 + φ₁ - φ₀) =
      Real.sqrt 3 / 2 *
        (Real.sin (φ₁ + φ₂ - φ₀) + Real.sin (φ₂ + φ₀ - φ₁) + Real.sin (φ₀ + φ₁ - φ₂)) := by
  have hprod : ∀ x y : ℝ, 2 * (Real.sin x * Real.sin y) = Real.cos (x - y) - Real.cos (x + y) :=
    fun x y => by rw [Real.cos_sub, Real.cos_add]; ring
  have hdiff : ∀ ψ : ℝ,
      Real.cos (ψ - 2 * Real.pi / 3) - Real.cos (ψ + 2 * Real.pi / 3) =
        Real.sqrt 3 * Real.sin ψ := fun ψ => by
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [Real.cos_sub, Real.cos_add, hs]; ring
  have e0 := hprod φ₀ (2 * Real.pi / 3 + φ₂ - φ₁)
  have e1 := hprod φ₁ (2 * Real.pi / 3 + φ₀ - φ₂)
  have e2 := hprod φ₂ (2 * Real.pi / 3 + φ₁ - φ₀)
  rw [show φ₀ - (2 * Real.pi / 3 + φ₂ - φ₁) = (φ₀ + φ₁ - φ₂) - 2 * Real.pi / 3 by ring,
    show φ₀ + (2 * Real.pi / 3 + φ₂ - φ₁) = (φ₂ + φ₀ - φ₁) + 2 * Real.pi / 3 by ring] at e0
  rw [show φ₁ - (2 * Real.pi / 3 + φ₀ - φ₂) = (φ₁ + φ₂ - φ₀) - 2 * Real.pi / 3 by ring,
    show φ₁ + (2 * Real.pi / 3 + φ₀ - φ₂) = (φ₀ + φ₁ - φ₂) + 2 * Real.pi / 3 by ring] at e1
  rw [show φ₂ - (2 * Real.pi / 3 + φ₁ - φ₀) = (φ₂ + φ₀ - φ₁) - 2 * Real.pi / 3 by ring,
    show φ₂ + (2 * Real.pi / 3 + φ₁ - φ₀) = (φ₁ + φ₂ - φ₀) + 2 * Real.pi / 3 by ring] at e2
  linear_combination (e0 + e1 + e2 + hdiff (φ₁ + φ₂ - φ₀) + hdiff (φ₂ + φ₀ - φ₁) +
    hdiff (φ₀ + φ₁ - φ₂)) / 2

private lemma sin_sum_eq_zero_of_class {n : ℕ} (hn : 0 < n) (q : Fin 3 → ℕ)
    (hq : ∀ k, q k < n) (h : IsSinThreeZeroClass n q) :
    ∑ k : Fin 3, Real.sin (2 * Real.pi * (q k : ℝ) / (n : ℝ)) = 0 := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let ang : ℕ → ℝ := fun m => 2 * Real.pi * (m : ℝ) / (n : ℝ)
  have hang_mod : ∀ m : ℕ, Real.sin (ang (m % n)) = Real.sin (ang m) := by
    intro m
    have hd := (Nat.div_add_mod m n).symm
    have hm : ang m = ang (m % n) + ((m / n : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [ang]
      have : (m : ℝ) = (n : ℝ) * ((m / n : ℕ) : ℝ) + ((m % n : ℕ) : ℝ) := by exact_mod_cast hd
      rw [this]; field_simp [hn'.ne']; ring
    rw [hm, ← Int.cast_natCast (m / n), Real.sin_add_int_mul_two_pi]
  have hperm : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∑ k : Fin 3, Real.sin (ang (q k)) =
        Real.sin (ang (q a)) + Real.sin (ang (q b)) + Real.sin (ang (q c)) := by
    intro a b c hab hac hbc
    have hu : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
      symm; refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, Fintype.card_fin]
    rw [hu, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  have hc3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hc32 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hs32 : Real.sin (4 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
    rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.sin_two_pi_sub]
  have htri_id : ∀ θ : ℝ,
      Real.sin θ + Real.sin (θ + 2 * Real.pi / 3) + Real.sin (θ + 4 * Real.pi / 3) = 0 := by
    intro θ; rw [Real.sin_add, Real.sin_add, hc3, hc32, hs32]; ring
  rcases h with ⟨a, b, c, hab, hac, hbc, hqa, hbc0⟩ | ⟨h3, h3c⟩ |
      ⟨h6, a, b, c, hab, hac, hbc, h6c⟩ | ⟨h12, a, b, c, hab, hac, hbc, h12c⟩ |
      ⟨h60, a, b, c, hab, hac, hbc, h60c⟩
  · rw [hperm a b c hab hac hbc]
    have hsa : Real.sin (ang (q a)) = 0 := by
      have hd : n * (2 * q a / n) = 2 * q a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hqa)
      have : ang (q a) = (((2 * q a / n : ℕ) : ℤ) : ℝ) * Real.pi := by
        dsimp only [ang]; set dv : ℕ := 2 * q a / n; rw [Int.cast_natCast]
        have h' : 2 * (q a : ℝ) = (n : ℝ) * (dv : ℝ) := by exact_mod_cast hd.symm
        rw [div_eq_iff hn'.ne',
          show 2 * Real.pi * (q a : ℝ) = Real.pi * (2 * (q a : ℝ)) by ring, h']; ring
      rw [this, Real.sin_int_mul_pi]
    rcases hbc0 with hsum | hdiff
    · have hd : n * ((q b + q c) / n) = q b + q c :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hsum)
      have : ang (q c) = (((q b + q c) / n : ℕ) : ℝ) * (2 * Real.pi) - ang (q b) := by
        dsimp only [ang]
        have h' : (q b : ℝ) + (q c : ℝ) = (n : ℝ) * (((q b + q c) / n : ℕ) : ℝ) :=
          by exact_mod_cast hd.symm
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hn'.ne',
          show 2 * Real.pi * (q c : ℝ) + 2 * Real.pi * (q b : ℝ) =
            2 * Real.pi * ((q b : ℝ) + (q c : ℝ)) by ring, h']; ring
      set dv : ℕ := (q b + q c) / n
      rw [hsa, this, show (dv : ℝ) * (2 * Real.pi) - ang (q b) =
        -ang (q b) + ((dv : ℤ) : ℝ) * (2 * Real.pi) by rw [Int.cast_natCast]; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring
    · have hle : q c ≤ q b + n := by
        by_contra hgt
        have : q b + n - q c = 0 := by omega
        rw [this, Nat.zero_mod, mul_zero] at hdiff; omega
      have hd := (Nat.div_add_mod (q b + n - q c) n).symm
      have : ang (q b) = ang (q c) + Real.pi +
          ((((q b + n - q c) / n : ℕ) : ℤ) - 1 : ℤ) * (2 * Real.pi) := by
        dsimp only [ang]; push_cast
        have h1 : (2 : ℝ) * (((q b + n - q c) % n : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiff
        have h2 : (n : ℝ) * (((q b + n - q c) / n : ℕ) : ℝ) +
            (((q b + n - q c) % n : ℕ) : ℝ) = (q b : ℝ) + (n : ℝ) - (q c : ℝ) := by
          have e := congrArg (fun x : ℕ => (x : ℝ)) hd
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add] at e; exact e.symm
        refine mul_right_cancel₀ hn'.ne' ?_
        calc 2 * Real.pi * (q b : ℝ) / (n : ℝ) * (n : ℝ) = 2 * Real.pi * (q b : ℝ) :=
            div_mul_cancel₀ _ hn'.ne'
          _ = (2 * Real.pi * (q c : ℝ) / (n : ℝ) + Real.pi +
              (((q b + n - q c) / n : ℕ) - 1) * (2 * Real.pi)) * (n : ℝ) := by
            rw [add_mul, add_mul, div_mul_cancel₀ _ hn'.ne']
            linear_combination 2 * Real.pi * h2.symm - Real.pi * h1.symm
      rw [hsa, this, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]; ring
  · change ∑ k : Fin 3, Real.sin (ang (q k)) = 0
    rw [Fin.sum_univ_three]
    have hn3 : (n : ℝ) = 3 * ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' h3).symm
    have hs3' : ((n / 3 : ℕ) : ℝ) ≠ 0 := fun e => by rw [e, mul_zero] at hn3; linarith
    have ha1 : ang (q 0 + n / 3) = ang (q 0) + 2 * Real.pi / 3 := by
      dsimp only [ang]; push_cast; rw [hn3]
      have hne3 : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hs3'
      refine mul_right_cancel₀ hne3 ?_
      rw [div_mul_cancel₀ _ hne3, add_mul, div_mul_cancel₀ _ hne3]; ring
    have ha2 : ang (q 0 + 2 * (n / 3)) = ang (q 0) + 4 * Real.pi / 3 := by
      dsimp only [ang]; push_cast; rw [hn3]
      have hne3 : (3 : ℝ) * ((n / 3 : ℕ) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hs3'
      refine mul_right_cancel₀ hne3 ?_
      rw [div_mul_cancel₀ _ hne3, add_mul, div_mul_cancel₀ _ hne3]; ring
    rcases h3c with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      (rw [e1, e2, hang_mod, hang_mod, ha1, ha2]; linarith [htri_id (ang (q 0))])
  · rw [hperm a b c hab hac hbc]
    have h6' : (n : ℝ) = 6 * ((n / 6 : ℕ) : ℝ) :=
      by exact_mod_cast (Nat.mul_div_cancel' h6).symm
    have hn3 : ((n / 3 : ℕ) : ℝ) = 2 * ((n / 6 : ℕ) : ℝ) :=
      by exact_mod_cast (show n / 3 = 2 * (n / 6) by omega)
    have hn2 : ((n / 2 : ℕ) : ℝ) = 3 * ((n / 6 : ℕ) : ℝ) :=
      by exact_mod_cast (show n / 2 = 3 * (n / 6) by omega)
    have hle : q a ≤ n / 2 + n := by have := hq a; omega
    have hs6 : ((n / 6 : ℕ) : ℝ) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h6'; linarith
    have hb1 : ang (q a + n / 3) = ang (q a) + 2 * Real.pi / 3 := by
      dsimp only [ang]; push_cast; rw [hn3, h6']
      have hne6 : (6 : ℝ) * ((n / 6 : ℕ) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hs6
      refine mul_right_cancel₀ hne6 ?_
      rw [div_mul_cancel₀ _ hne6, add_mul, div_mul_cancel₀ _ hne6]; ring
    have hb2 : ang (q a + 2 * (n / 3)) = ang (q a) + 4 * Real.pi / 3 := by
      dsimp only [ang]; push_cast; rw [hn3, h6']
      have hne6 : (6 : ℝ) * ((n / 6 : ℕ) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hs6
      refine mul_right_cancel₀ hne6 ?_
      rw [div_mul_cancel₀ _ hne6, add_mul, div_mul_cancel₀ _ hne6]; ring
    have hne6 : (6 : ℝ) * ((n / 6 : ℕ) : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hs6
    have hc1 : Real.sin (ang (n / 2 + n - q a + n / 3)) =
        Real.sin (ang (q a) + 4 * Real.pi / 3) := by
      have : ang (n / 2 + n - q a + n / 3) =
          Real.pi - (ang (q a) + 4 * Real.pi / 3) + 2 * Real.pi + 2 * Real.pi := by
        dsimp only [ang]; rw [Nat.cast_add, Nat.cast_sub hle]; push_cast
        rw [hn2, hn3, h6']; refine mul_right_cancel₀ hne6 ?_
        simp only [add_mul, sub_mul, div_mul_cancel₀ _ hne6]; ring
      rw [this, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_pi_sub]
    have hc2 : Real.sin (ang (n / 2 + n - q a + 2 * (n / 3))) =
        Real.sin (ang (q a) + 2 * Real.pi / 3) := by
      have : ang (n / 2 + n - q a + 2 * (n / 3)) =
          Real.pi - (ang (q a) + 2 * Real.pi / 3) + 2 * Real.pi + 2 * Real.pi := by
        dsimp only [ang]; rw [Nat.cast_add, Nat.cast_sub hle]; push_cast
        rw [hn2, hn3, h6']; refine mul_right_cancel₀ hne6 ?_
        simp only [add_mul, sub_mul, div_mul_cancel₀ _ hne6]; ring
      rw [this, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_pi_sub]
    rcases h6c with ⟨eb, ec⟩ | ⟨eb, ec⟩
    · rw [eb, ec, hang_mod, hang_mod, hb1, hc1]; linarith [htri_id (ang (q a))]
    · rw [eb, ec, hang_mod, hang_mod, hb2, hc2]; linarith [htri_id (ang (q a))]
  · rw [hperm a b c hab hac hbc]
    have hs : ∀ m : ℕ, ang (m * (n / 12)) = (m : ℝ) * Real.pi / 6 := fun m => by
      dsimp only [ang]
      have h' : (n : ℝ) = 12 * ((n / 12 : ℕ) : ℝ) :=
        by exact_mod_cast (Nat.mul_div_cancel' h12).symm
      have hs' : ((n / 12 : ℕ) : ℝ) ≠ 0 := fun e => by rw [e, mul_zero] at h'; linarith
      push_cast; rw [h']; field_simp [hs']; ring
    have hs1 : Real.sin (1 * Real.pi / 6) = 1 / 2 := by simp [Real.sin_pi_div_six]
    have hs5 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
      rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    have hs9 : Real.sin (9 * Real.pi / 6) = -1 := by
      rw [show 9 * Real.pi / 6 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    have hs3' : Real.sin (3 * Real.pi / 6) = 1 := by
      rw [show 3 * Real.pi / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hs7 : Real.sin (7 * Real.pi / 6) = -1 / 2 := by
      rw [show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_six]; ring
    have hs11 : Real.sin (11 * Real.pi / 6) = -1 / 2 := by
      rw [show 11 * Real.pi / 6 = 2 * Real.pi - Real.pi / 6 by ring, Real.sin_two_pi_sub,
        Real.sin_pi_div_six]; ring
    rcases h12c with ⟨eb, ea, ec⟩ | ⟨eb, ea, ec⟩
    · have hs1' : Real.sin (ang (n / 12)) = 1 / 2 := by
        have e := hs 1; rw [one_mul, Nat.cast_one] at e; rw [e]; exact hs1
      rcases ea with ea | ea <;> rcases ec with ec | ec <;>
        (rw [ea, eb, ec]; simp only [hs, Nat.cast_ofNat, hs1', hs5, hs9]; ring)
    · rcases ea with ea | ea <;> rcases ec with ec | ec <;>
        (rw [ea, eb, ec]; simp only [hs, Nat.cast_ofNat, hs3', hs7, hs11]; ring)
  · rw [hperm a b c hab hac hbc]
    have hs : ∀ m : ℕ, ang (m * (n / 60)) = (m : ℝ) * Real.pi / 30 := fun m => by
      dsimp only [ang]
      have h' : (n : ℝ) = 60 * ((n / 60 : ℕ) : ℝ) :=
        by exact_mod_cast (Nat.mul_div_cancel' h60).symm
      have hs' : ((n / 60 : ℕ) : ℝ) ≠ 0 := fun e => by rw [e, mul_zero] at h'; linarith
      push_cast; rw [h']; field_simp [hs']; ring
    let c5 : ℝ := Real.cos (Real.pi / 5)
    have hc5_pos : 0 < c5 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc5_quad : 4 * c5 ^ 2 - 2 * c5 - 1 = 0 := by
      have h32 : Real.cos (3 * (Real.pi / 5)) = -Real.cos (2 * (Real.pi / 5)) := by
        rw [show 3 * (Real.pi / 5) = Real.pi - 2 * (Real.pi / 5) by ring, Real.cos_pi_sub]
      rw [Real.cos_three_mul, Real.cos_two_mul] at h32
      have hfac : (c5 + 1) * (4 * c5 ^ 2 - 2 * c5 - 1) = 0 := by dsimp only [c5]; linarith
      exact (mul_eq_zero.mp hfac).resolve_left (by linarith)
    have h_p10 : Real.sin (Real.pi / 10) = 2 * c5 ^ 2 - 1 := by
      rw [show Real.pi / 10 = Real.pi / 2 - 2 * (Real.pi / 5) by ring,
        Real.sin_pi_div_two_sub, Real.cos_two_mul]
    have h_3p10 : Real.sin (3 * Real.pi / 10) = c5 := by
      rw [show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring, Real.sin_pi_div_two_sub]
    have v3 : Real.sin (3 * Real.pi / 30) = 2 * c5 ^ 2 - 1 := by
      rw [show 3 * Real.pi / 30 = Real.pi / 10 by ring]; exact h_p10
    have v27 : Real.sin (27 * Real.pi / 30) = 2 * c5 ^ 2 - 1 := by
      rw [show 27 * Real.pi / 30 = Real.pi - Real.pi / 10 by ring, Real.sin_pi_sub]; exact h_p10
    have v39 : Real.sin (39 * Real.pi / 30) = -c5 := by
      rw [show 39 * Real.pi / 30 = 3 * Real.pi / 10 + Real.pi by ring, Real.sin_add_pi, h_3p10]
    have v51 : Real.sin (51 * Real.pi / 30) = -c5 := by
      rw [show 51 * Real.pi / 30 = 2 * Real.pi - 3 * Real.pi / 10 by ring, Real.sin_two_pi_sub,
        h_3p10]
    have v5 : Real.sin (5 * Real.pi / 30) = 1 / 2 := by
      rw [show 5 * Real.pi / 30 = Real.pi / 6 by ring, Real.sin_pi_div_six]
    have v25 : Real.sin (25 * Real.pi / 30) = 1 / 2 := by
      rw [show 25 * Real.pi / 30 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    have v33 : Real.sin (33 * Real.pi / 30) = -(2 * c5 ^ 2 - 1) := by
      rw [show 33 * Real.pi / 30 = Real.pi / 10 + Real.pi by ring, Real.sin_add_pi, h_p10]
    have v57 : Real.sin (57 * Real.pi / 30) = -(2 * c5 ^ 2 - 1) := by
      rw [show 57 * Real.pi / 30 = 2 * Real.pi - Real.pi / 10 by ring, Real.sin_two_pi_sub, h_p10]
    have v9 : Real.sin (9 * Real.pi / 30) = c5 := by
      rw [show 9 * Real.pi / 30 = 3 * Real.pi / 10 by ring]; exact h_3p10
    have v21 : Real.sin (21 * Real.pi / 30) = c5 := by
      rw [show 21 * Real.pi / 30 = Real.pi - 3 * Real.pi / 10 by ring, Real.sin_pi_sub, h_3p10]
    have v35 : Real.sin (35 * Real.pi / 30) = -1 / 2 := by
      rw [show 35 * Real.pi / 30 = Real.pi / 6 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_six]; ring
    have v55 : Real.sin (55 * Real.pi / 30) = -1 / 2 := by
      rw [show 55 * Real.pi / 30 = 2 * Real.pi - Real.pi / 6 by ring, Real.sin_two_pi_sub,
        Real.sin_pi_div_six]; ring
    rcases h60c with ⟨ea, eb, ec⟩ | ⟨ea, eb, ec⟩
    · rcases ea with ea | ea <;> rcases eb with eb | eb <;> rcases ec with ec | ec <;>
        (rw [ea, eb, ec]; simp only [hs, Nat.cast_ofNat, v3, v27, v39, v51, v5, v25];
         linarith [hc5_quad])
    · rcases ea with ea | ea <;> rcases eb with eb | eb <;> rcases ec with ec | ec <;>
        (rw [ea, eb, ec]; simp only [hs, Nat.cast_ofNat, v33, v57, v9, v21, v35, v55];
         linarith [hc5_quad])

private lemma openRay_triple_iff {n : ℕ} (hn : 0 < n) (j : Fin 3 → Fin n)
    (hk : ∀ k, isKept n (j k)) :
    (∃ z : ℂ, ∀ k : Fin 3, z ∈ openRay n k (j k)) ↔
      tripleOk n j ∧ IsSinThreeZeroClass n (psiOf n j) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpsi_sin : ∀ k : Fin 3,
      Real.sin (2 * Real.pi * (psiOf n j k : ℝ) / (n : ℝ)) =
        Real.sin (phi n (j (k + 1)).val + phi n (j (k + 2)).val - phi n (j k).val) := by
    intro k
    dsimp only [psiOf, phi]
    let m : ℕ := (j (k + 1)).val + (j (k + 2)).val + n - (j k).val
    have hd := (Nat.div_add_mod m n).symm
    have hle : (j k).val ≤ (j (k + 1)).val + (j (k + 2)).val + n := by
      have := (j k).isLt; omega
    have heq : 2 * Real.pi * (j (k + 1)).val / (n : ℝ) +
        2 * Real.pi * (j (k + 2)).val / (n : ℝ) - 2 * Real.pi * (j k).val / (n : ℝ) =
        2 * Real.pi * ((m % n : ℕ) : ℝ) / (n : ℝ) +
          ((((m / n : ℕ) : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      have hm : (n : ℝ) * ((m / n : ℕ) : ℝ) + ((m % n : ℕ) : ℝ) =
          ((j (k + 1)).val : ℝ) + ((j (k + 2)).val : ℝ) + (n : ℝ) - ((j k).val : ℝ) := by
        have e := congrArg (fun x : ℕ => (x : ℝ)) hd
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add, Nat.cast_add] at e
        exact e.symm
      set dv : ℕ := m / n; set rm : ℕ := m % n
      push_cast; refine mul_right_cancel₀ hn'.ne' ?_
      simp only [add_mul, sub_mul, div_mul_cancel₀ _ hn'.ne']
      linear_combination 2 * Real.pi * hm.symm
    rw [heq, Real.sin_add_int_mul_two_pi]
  let u : Fin 3 → ℂ := fun k => rdir n k (j k)
  have hlag : ∀ z : ℂ,
      crs (u 0) z * crs (u 1) (u 2) + crs (u 1) z * crs (u 2) (u 0) +
        crs (u 2) z * crs (u 0) (u 1) = 0 := fun z => by dsimp only [crs]; ring
  have hline : ∀ (k : Fin 3) (t : ℝ),
      crs (u k) (vtx k + (t : ℂ) * u k) = -Real.sin (phi n (j k).val) := by
    intro k t
    dsimp only [u]
    have hv : vtx k = Complex.exp (((2 * Real.pi * (k.val : ℝ) / 3 : ℝ) : ℂ) * Complex.I) := by
      simp [vtx, rootPoint]
    have h1 : crs (rdir n k (j k)) (vtx k) = -Real.sin (phi n (j k).val) := by
      rw [rdir_eq_exp, hv, crs_exp]
      dsimp only [rayAng]
      rw [show 2 * Real.pi * (k.val : ℝ) / 3 -
        (2 * Real.pi * (k.val : ℝ) / 3 + phi n (j k).val) = -phi n (j k).val by ring,
        Real.sin_neg]
    have h2 : crs (rdir n k (j k)) ((t : ℂ) * rdir n k (j k)) = 0 := by
      simp [crs, Complex.mul_re, Complex.mul_im]; ring
    have hadd : ∀ a b c : ℂ, crs a (b + c) = crs a b + crs a c := fun _ _ _ => by dsimp [crs]; ring
    rw [hadd, h1, h2, add_zero]
  have hcrs_u : ∀ k : Fin 3,
      crs (u k) (u (k + 1)) =
        Real.sin (2 * Real.pi / 3 + phi n (j (k + 1)).val - phi n (j k).val) := by
    intro k
    dsimp only [u]; rw [rdir_eq_exp, rdir_eq_exp, crs_exp]; dsimp only [rayAng]
    fin_cases k
    · congr 1; simp
    · congr 1; simp; ring
    · change Real.sin (2 * Real.pi * ↑(0 : ℕ) / 3 + phi n (j 0).val -
        (2 * Real.pi * ↑(2 : ℕ) / 3 + phi n (j 2).val)) =
        Real.sin (2 * Real.pi / 3 + phi n (j 0).val - phi n (j 2).val)
      push_cast
      rw [show 2 * Real.pi * 0 / 3 + phi n (j 0).val - (2 * Real.pi * 2 / 3 + phi n (j 2).val) =
        (2 * Real.pi / 3 + phi n (j 0).val - phi n (j 2).val) - 2 * Real.pi by ring,
        Real.sin_sub_two_pi]
  have hsum_iff : ∀ z : ℂ, crs (u 0) z = -Real.sin (phi n (j 0).val) →
      crs (u 1) z = -Real.sin (phi n (j 1).val) →
      (crs (u 2) z = -Real.sin (phi n (j 2).val) →
        ∑ k : Fin 3, Real.sin (2 * Real.pi * (psiOf n j k : ℝ) / (n : ℝ)) = 0) ∧
      (crs (u 0) (u 1) ≠ 0 →
        ∑ k : Fin 3, Real.sin (2 * Real.pi * (psiOf n j k : ℝ) / (n : ℝ)) = 0 →
        crs (u 2) z = -Real.sin (phi n (j 2).val)) := by
    intro z h0 h1
    have hl := hlag z
    have cu0 := hcrs_u 0; have cu1 := hcrs_u 1; have cu2 := hcrs_u 2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl] at cu0 cu1 cu2
    rw [h0, h1, cu0, cu1, cu2] at hl
    have hdet := three_sine_det_identity (phi n (j 0).val) (phi n (j 1).val) (phi n (j 2).val)
    have hps : ∑ k : Fin 3, Real.sin (2 * Real.pi * (psiOf n j k : ℝ) / (n : ℝ)) =
        Real.sin (phi n (j 1).val + phi n (j 2).val - phi n (j 0).val) +
        Real.sin (phi n (j 2).val + phi n (j 0).val - phi n (j 1).val) +
        Real.sin (phi n (j 0).val + phi n (j 1).val - phi n (j 2).val) := by
      rw [Fin.sum_univ_three, hpsi_sin 0, hpsi_sin 1, hpsi_sin 2]
      simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, add_assoc]
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    constructor
    · intro h2; rw [h2] at hl
      have : Real.sqrt 3 / 2 *
          (∑ k : Fin 3, Real.sin (2 * Real.pi * (psiOf n j k : ℝ) / (n : ℝ))) = 0 := by
        rw [hps]; linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    · intro hne hsum
      have hdet0 : Real.sin (phi n (j 0).val) *
            Real.sin (2 * Real.pi / 3 + phi n (j 2).val - phi n (j 1).val) +
          Real.sin (phi n (j 1).val) *
            Real.sin (2 * Real.pi / 3 + phi n (j 0).val - phi n (j 2).val) +
          Real.sin (phi n (j 2).val) *
            Real.sin (2 * Real.pi / 3 + phi n (j 1).val - phi n (j 0).val) = 0 := by
        rw [hdet, ← hps, hsum, mul_zero]
      rw [cu0] at hne
      exact mul_right_cancel₀ hne (by linarith)
  constructor
  · rintro ⟨z, hz⟩
    have hp01 := ((openRay_inter_iff_pairOk hn 0 (j 0) (j 1) (hk 0) (hk 1)).1).mp ⟨z, hz 0, hz 1⟩
    have hp12 := ((openRay_inter_iff_pairOk hn 1 (j 1) (j 2) (hk 1) (hk 2)).1).mp ⟨z, hz 1, hz 2⟩
    have hp20 := ((openRay_inter_iff_pairOk hn 2 (j 2) (j 0) (hk 2) (hk 0)).1).mp ⟨z, hz 2, hz 0⟩
    have hc : ∀ k, crs (u k) z = -Real.sin (phi n (j k).val) := fun k => by
      rcases hz k with ⟨t, _, _, rfl⟩; exact hline k t
    have hsum := (hsum_iff z (hc 0) (hc 1)).1 (hc 2)
    exact ⟨⟨hp01, hp12, hp20⟩,
      sin_three_eq_zero_classify hn (psiOf n j) (fun k => Nat.mod_lt _ hn) hsum⟩
  · rintro ⟨⟨hp01, hp12, hp20⟩, hcls⟩
    have hq_lt : ∀ k, psiOf n j k < n := fun k => Nat.mod_lt _ hn
    obtain ⟨z₀₁, hz0, hz1⟩ :=
      ((openRay_inter_iff_pairOk hn 0 (j 0) (j 1) (hk 0) (hk 1)).1).mpr hp01
    obtain ⟨z₁₂, hz1', hz2'⟩ :=
      ((openRay_inter_iff_pairOk hn 1 (j 1) (j 2) (hk 1) (hk 2)).1).mpr hp12
    have hnonpar : ∀ k : Fin 3,
        (openRay n k (j k) ∩ openRay n (k + 1) (j (k + 1))).Nonempty →
        crs (u k) (u (k + 1)) ≠ 0 := by
      intro k ⟨w, ⟨t₀, ht₀, _, hw0⟩, ⟨t₁, ht₁, _, hw1⟩⟩ hpar
      have hne_5_0 : 12 * (j k).val ≠ 5 * n :=
        (((openRay_inter_iff_pairOk hn k (j k) (j (k + 1)) (hk k) (hk (k + 1))).1).mp
          ⟨w, ⟨t₀, ht₀, fun h => by
            have := ((openRay_inter_iff_pairOk hn k (j k) (j (k + 1)) (hk k) (hk (k + 1))).1).mp
              (by fin_cases k <;> [exact ((openRay_inter_iff_pairOk hn 0 (j 0) (j 1) (hk 0)
                (hk 1)).1).mpr hp01;
                exact ((openRay_inter_iff_pairOk hn 1 (j 1) (j 2) (hk 1) (hk 2)).1).mpr hp12;
                exact ((openRay_inter_iff_pairOk hn 2 (j 2) (j 0) (hk 2) (hk 0)).1).mpr hp20])
            exact (this.1 h).elim, hw0⟩,
           ⟨t₁, ht₁, fun h => by
            have hno : 12 * (j (k + 1)).val ≠ 5 * n := by
              fin_cases k
              · exact hp12.1
              · exact hp20.1
              · exact hp01.1
            exact (hno h).elim, hw1⟩⟩).1
      have hne_5_1 : 12 * (j (k + 1)).val ≠ 5 * n := by
        fin_cases k
        · exact hp12.1
        · exact hp20.1
        · exact hp01.1
      have hpm : u (k + 1) = u k ∨ u (k + 1) = -u k := by
        have hnu0 := norm_rdir n k (j k)
        have hnu1 := norm_rdir n (k + 1) (j (k + 1))
        have hsq0 : (u k).re ^ 2 + (u k).im ^ 2 = 1 := by
          have := Complex.sq_norm (u k); dsimp only [u] at this
          rw [hnu0, one_pow, Complex.normSq_apply] at this; linarith
        have hsq1 : (u (k + 1)).re ^ 2 + (u (k + 1)).im ^ 2 = 1 := by
          have := Complex.sq_norm (u (k + 1)); dsimp only [u] at this
          rw [hnu1, one_pow, Complex.normSq_apply] at this; linarith
        dsimp only [crs] at hpar
        let d : ℝ := (u k).re * (u (k + 1)).re + (u k).im * (u (k + 1)).im
        have hd2 : d ^ 2 = 1 := by
          calc d ^ 2 = d ^ 2 + ((u k).re * (u (k + 1)).im - (u k).im * (u (k + 1)).re) ^ 2 := by
                rw [hpar]; ring
            _ = ((u k).re ^ 2 + (u k).im ^ 2) * ((u (k + 1)).re ^ 2 + (u (k + 1)).im ^ 2) := by
                dsimp only [d]; ring
            _ = 1 := by rw [hsq0, hsq1, mul_one]
        have hre : (u (k + 1)).re = d * (u k).re := by
          dsimp only [d]; linear_combination -(u (k + 1)).re * hsq0 - (u k).im * hpar
        have him : (u (k + 1)).im = d * (u k).im := by
          dsimp only [d]; linear_combination -(u (k + 1)).im * hsq0 + (u k).re * hpar
        rcases sq_eq_one_iff.mp hd2 with hd1 | hdm1
        · left; exact Complex.ext (by rw [hre, hd1, one_mul]) (by rw [him, hd1, one_mul])
        · right; exact Complex.ext (by simp [hre, hdm1]) (by simp [him, hdm1])
      let ε : ℝ := min t₀ t₁ / 2
      have hε : 0 < ε := by dsimp only [ε]; positivity
      rcases hpm with hpos | hneg
      · let w' : ℂ := w + (ε : ℂ) * u k
        have hw'0 : w' ∈ openRay n k (j k) := ⟨t₀ + ε, by linarith, fun h => (hne_5_0 h).elim,
          by dsimp only [w', u]; rw [hw0]; push_cast; ring⟩
        have hw'1 : w' ∈ openRay n (k + 1) (j (k + 1)) :=
          ⟨t₁ + ε, by linarith, fun h => (hne_5_1 h).elim,
            by dsimp only [w']; rw [hw1, ← hpos]; dsimp only [u]; push_cast; ring⟩
        have heq := (openRay_inter_iff_pairOk hn k (j k) (j (k + 1)) (hk k) (hk (k + 1))).2
          w w' ⟨⟨t₀, ht₀, fun h => (hne_5_0 h).elim, hw0⟩,
                ⟨t₁, ht₁, fun h => (hne_5_1 h).elim, hw1⟩⟩ ⟨hw'0, hw'1⟩
        have h0 : (ε : ℂ) * u k = 0 := by dsimp only [w'] at heq; linear_combination -heq
        exact rdir_ne_zero n k (j k)
          ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hε.ne'))
      · let w' : ℂ := w + (ε : ℂ) * u k
        have hw'0 : w' ∈ openRay n k (j k) := ⟨t₀ + ε, by linarith, fun h => (hne_5_0 h).elim,
          by dsimp only [w', u]; rw [hw0]; push_cast; ring⟩
        have hw'1 : w' ∈ openRay n (k + 1) (j (k + 1)) :=
          ⟨t₁ - ε, by dsimp only [ε]; linarith [min_le_right t₀ t₁], fun h => (hne_5_1 h).elim,
            by dsimp only [w', u]; rw [hw1]
               have hn' : rdir n (k + 1) (j (k + 1)) = -rdir n k (j k) := hneg
               rw [hn']; push_cast; ring⟩
        have heq := (openRay_inter_iff_pairOk hn k (j k) (j (k + 1)) (hk k) (hk (k + 1))).2
          w w' ⟨⟨t₀, ht₀, fun h => (hne_5_0 h).elim, hw0⟩,
                ⟨t₁, ht₁, fun h => (hne_5_1 h).elim, hw1⟩⟩ ⟨hw'0, hw'1⟩
        have h0 : (ε : ℂ) * u k = 0 := by dsimp only [w'] at heq; linear_combination -heq
        exact rdir_ne_zero n k (j k)
          ((mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hε.ne'))
    have hsum : ∑ k : Fin 3, Real.sin (2 * Real.pi * (psiOf n j k : ℝ) / (n : ℝ)) = 0 :=
      sin_sum_eq_zero_of_class hn (psiOf n j) hq_lt hcls
    have hc0 : crs (u 0) z₀₁ = -Real.sin (phi n (j 0).val) := by
      rcases hz0 with ⟨t, _, _, rfl⟩; exact hline 0 t
    have hc1 : crs (u 1) z₀₁ = -Real.sin (phi n (j 1).val) := by
      rcases hz1 with ⟨t, _, _, rfl⟩; exact hline 1 t
    have hc2 : crs (u 2) z₀₁ = -Real.sin (phi n (j 2).val) :=
      (hsum_iff z₀₁ hc0 hc1).2 (hnonpar 0 ⟨z₀₁, hz0, hz1⟩) hsum
    have hc1' : crs (u 1) z₁₂ = -Real.sin (phi n (j 1).val) := by
      rcases hz1' with ⟨t, _, _, rfl⟩; exact hline 1 t
    have hc2' : crs (u 2) z₁₂ = -Real.sin (phi n (j 2).val) := by
      rcases hz2' with ⟨t, _, _, rfl⟩; exact hline 2 t
    have hdet12 : crs (u 1) (u 2) ≠ 0 := hnonpar 1 ⟨z₁₂, hz1', hz2'⟩
    have heq_z : z₀₁ = z₁₂ := by
      let δ : ℂ := z₀₁ - z₁₂
      have d1 : crs (u 1) δ = 0 := by dsimp [δ, crs] at *; linarith
      have d2 : crs (u 2) δ = 0 := by dsimp [δ, crs] at *; linarith
      have hre : δ.re * crs (u 1) (u 2) = 0 := by
        dsimp only [crs] at d1 d2 ⊢; linear_combination (u 2).re * d1 - (u 1).re * d2
      have him : δ.im * crs (u 1) (u 2) = 0 := by
        dsimp only [crs] at d1 d2 ⊢; linear_combination (u 2).im * d1 - (u 1).im * d2
      exact sub_eq_zero.mp (Complex.ext ((mul_eq_zero.mp hre).resolve_right hdet12)
        ((mul_eq_zero.mp him).resolve_right hdet12))
    refine ⟨z₀₁, fun k => ?_⟩
    fin_cases k
    · exact hz0
    · exact hz1
    · rwa [heq_z]

private noncomputable def pairCount (n : ℕ) : ℕ := by
  classical
  exact ({p ∈ (Finset.univ : Finset (Fin n × Fin n)) | pairOk n p.1 p.2}).card

private noncomputable def tripleCount (n : ℕ) : ℕ := by
  classical
  exact ({j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) |
    tripleOk n j ∧ IsSinThreeZeroClass n (psiOf n j)}).card

private lemma exists_gp_rot {α : Type*} (Vset : Finset ℂ) (Ridx : Finset α)
    (rdirFn : α → ℂ) (hrdir_ne : ∀ r ∈ Ridx, rdirFn r ≠ 0) :
    ∃ rot : ℂ, ‖rot‖ = 1 ∧
      (∀ z₁ ∈ Vset, ∀ z₂ ∈ Vset, z₁ ≠ z₂ → (rot * z₁).re ≠ (rot * z₂).re) ∧
      (∀ r ∈ Ridx, (rot * rdirFn r).re ≠ 0) := by
  classical
  let badSlopes : Finset ℝ :=
    ((Vset ×ˢ Vset).image fun p => (p.1.re - p.2.re) / (p.1.im - p.2.im)) ∪
    (Ridx.image fun r => (rdirFn r).re / (rdirFn r).im)
  obtain ⟨m, hm_not⟩ : ∃ m : ℝ, m ∉ badSlopes := by
    by_cases hne : badSlopes.Nonempty
    · refine ⟨badSlopes.max' hne + 1, fun h => ?_⟩
      linarith [Finset.le_max' badSlopes _ h]
    · exact ⟨1, fun h => hne ⟨1, h⟩⟩
  let q : ℝ := Real.sqrt (1 + m ^ 2)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  let rot : ℂ := ((1 : ℂ) + (m : ℂ) * Complex.I) / (q : ℂ)
  have hre : ∀ w : ℂ, (rot * w).re = (w.re - m * w.im) / q := fun w => by
    rw [show rot * w = ((1 : ℂ) + (m : ℂ) * Complex.I) * w / (q : ℂ) from
      div_mul_eq_mul_div _ _ _, Complex.div_ofReal_re]
    simp [Complex.mul_re, Complex.mul_im]
  refine ⟨rot, ?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
    have hn1 : ‖(1 : ℂ) + (m : ℂ) * Complex.I‖ = q := by
      rw [Complex.norm_def]; dsimp only [q]; congr 1
      simp [Complex.normSq_apply, sq]
    rw [hn1, div_self hq_pos.ne']
  · intro z₁ hz₁ z₂ hz₂ hne heq
    rw [hre, hre, div_eq_div_iff hq_pos.ne' hq_pos.ne'] at heq
    have hlin : z₁.re - z₂.re = m * (z₁.im - z₂.im) := by
      linarith [mul_right_cancel₀ hq_pos.ne' heq]
    by_cases him : z₁.im = z₂.im
    · rw [him, sub_self, mul_zero] at hlin
      exact hne (Complex.ext (sub_eq_zero.mp hlin) him)
    · exact hm_not (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(z₁, z₂), Finset.mem_product.mpr ⟨hz₁, hz₂⟩,
          by rw [div_eq_iff (sub_ne_zero.mpr him)]; exact hlin⟩))
  · intro r hr heq
    rw [hre, div_eq_zero_iff] at heq
    have hlin : (rdirFn r).re = m * (rdirFn r).im := by
      rcases heq with h | h
      · linarith
      · exact (hq_pos.ne' h).elim
    by_cases him : (rdirFn r).im = 0
    · exact hrdir_ne r hr (Complex.ext (by simp [hlin, him]) (by simp [him]))
    · exact hm_not (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨r, hr, by rw [div_eq_iff him]; exact hlin⟩))

private lemma keptRays_card {n : ℕ} (hn : 2 ≤ n) :
    (by classical exact ({r ∈ (Finset.univ : Finset (Fin 3 × Fin n)) | isKept n r.2}).card) =
      if 12 ∣ n then 3 * n - 3 else 3 * n := by
  classical
  have hsingle : ({j ∈ (Finset.univ : Finset (Fin n)) | isKept n j}).card =
      if 12 ∣ n then n - 1 else n := by
    split_ifs with h12
    · let j7 : Fin n := ⟨7 * (n / 12), by omega⟩
      have heq : ({j ∈ (Finset.univ : Finset (Fin n)) | isKept n j}) = Finset.univ.erase j7 := by
        ext j; rw [Finset.mem_filter, Finset.mem_erase]
        simp only [Finset.mem_univ, true_and, and_true, isKept]
        refine ⟨fun h hj => h (by rw [hj]; change 12 * (7 * (n / 12)) = 7 * n; omega),
          fun h h7 => h (Fin.ext (show j.val = 7 * (n / 12) by omega))⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · have heq : ({j ∈ (Finset.univ : Finset (Fin n)) | isKept n j}) = Finset.univ := by
        ext j; rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, iff_true, isKept]; intro h7
        exact h12 (Nat.Coprime.dvd_of_dvd_mul_left
          (by norm_num : Nat.Coprime 12 7) ⟨j.val, h7.symm⟩)
      rw [heq, Finset.card_univ, Fintype.card_fin]
  have hprod : ({r ∈ (Finset.univ : Finset (Fin 3 × Fin n)) | isKept n r.2}) =
      (Finset.univ : Finset (Fin 3)) ×ˢ {j ∈ (Finset.univ : Finset (Fin n)) | isKept n j} := by
    refine Finset.ext_iff.mpr fun ⟨i, j⟩ => ?_
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, Finset.mem_univ _, h.2⟩,
      fun h => ⟨Finset.mem_univ _, h.2.2⟩⟩
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, hsingle]
  split_ifs <;> omega

private lemma intSet_euler_counts {n : ℕ} (hn : 2 ≤ n)
    (Pset : Finset (Fin n × Fin n))
    (hPset : ∀ p, p ∈ Pset ↔ pairOk n p.1 p.2)
    (Tset : Finset (Fin 3 → Fin n))
    (hTset : ∀ j, j ∈ Tset ↔ tripleOk n j ∧ IsSinThreeZeroClass n (psiOf n j))
    (crossFn : Fin 3 → Fin n × Fin n → ℂ)
    (hcrossFn : ∀ (i : Fin 3) (p : Fin n × Fin n), pairOk n p.1 p.2 →
      crossFn i p ∈ openRay n i p.1 ∧ crossFn i p ∈ openRay n (i + 1) p.2)
    (IntSet : Finset ℂ)
    (hIntSet : ∀ z, z ∈ IntSet ↔ ∃ i : Fin 3, ∃ p ∈ Pset, crossFn i p = z)
    (KeptRays : Finset (Fin 3 × Fin n))
    (hKept : ∀ r, r ∈ KeptRays ↔ isKept n r.2)
    (rayHit : Fin 3 × Fin n → Finset ℂ)
    (hrayHit : ∀ r z, z ∈ rayHit r ↔ z ∈ IntSet ∧ z ∈ openRay n r.1 r.2) :
    ∃ n2 n3 : ℕ,
      KeptRays.card = (if 12 ∣ n then 3 * n - 3 else 3 * n) ∧
      IntSet.card = n2 + n3 ∧ n3 = Tset.card ∧ 3 * Pset.card = n2 + 3 * n3 ∧
      ∑ r ∈ KeptRays, (rayHit r).card = 2 * n2 + 3 * n3 := by
  classical
  have hn0 : 0 < n := by omega
  have ePset : Pset = {p ∈ (Finset.univ : Finset (Fin n × Fin n)) | pairOk n p.1 p.2} :=
    Finset.ext_iff.mpr fun p => (hPset p).trans (by simp)
  have eTset : Tset = {j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) |
      tripleOk n j ∧ IsSinThreeZeroClass n (psiOf n j)} :=
    Finset.ext_iff.mpr fun j => (hTset j).trans (by simp)
  have eKept : KeptRays = {r ∈ (Finset.univ : Finset (Fin 3 × Fin n)) | isKept n r.2} :=
    Finset.ext_iff.mpr fun r => (hKept r).trans (by simp)
  subst ePset eTset eKept
  set KeptRays : Finset (Fin 3 × Fin n) := {r ∈ Finset.univ | isKept n r.2}
  set Pset : Finset (Fin n × Fin n) := {p ∈ Finset.univ | pairOk n p.1 p.2}
  set Tset : Finset (Fin 3 → Fin n) :=
    {j ∈ Finset.univ | tripleOk n j ∧ IsSinThreeZeroClass n (psiOf n j)}
  let crossPt : Fin 3 → ↥Pset → ℂ := fun i p => crossFn i p.val
  have hcross_mem : ∀ (i : Fin 3) (p : ↥Pset),
      crossPt i p ∈ openRay n i p.val.1 ∧ crossPt i p ∈ openRay n (i + 1) p.val.2 :=
    fun i p => hcrossFn i p.val (Finset.mem_filter.mp p.prop).2
  let AllPairs : Finset (Fin 3 × ↥Pset) := Finset.univ
  have eInt : IntSet = AllPairs.image fun q => crossPt q.1 q.2 := Finset.ext_iff.mpr fun z =>
    (hIntSet z).trans ⟨fun ⟨i, p, hp, h⟩ => Finset.mem_image.mpr ⟨(i, ⟨p, hp⟩),
        Finset.mem_univ _, h⟩,
      fun h => by obtain ⟨⟨i, p⟩, _, hq⟩ := Finset.mem_image.mp h; exact ⟨i, p.val, p.prop, hq⟩⟩
  subst eInt
  set IntSet : Finset ℂ := AllPairs.image fun q => crossPt q.1 q.2
  have hkept_card : KeptRays.card = if 12 ∣ n then 3 * n - 3 else 3 * n := keptRays_card hn
  let incRays : ℂ → Finset (Fin 3 × Fin n) := fun z =>
    {r ∈ KeptRays | z ∈ openRay n r.1 r.2}
  have hinc_unique : ∀ (z : ℂ) (i : Fin 3) (j₁ j₂ : Fin n),
      (i, j₁) ∈ incRays z → (i, j₂) ∈ incRays z → j₁ = j₂ := by
    intro z i j₁ j₂ h1 h2
    by_contra hne
    exact Set.disjoint_left.mp (openRay_same_vtx_disjoint hn0 i hne)
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  let Int3 : Finset ℂ := {z ∈ IntSet | (incRays z).card = 3}
  let Int2 : Finset ℂ := {z ∈ IntSet | (incRays z).card = 2}
  have hinc_two_or_three : ∀ z ∈ IntSet, (incRays z).card = 2 ∨ (incRays z).card = 3 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨i, p⟩, _, rfl⟩
    have hpo := (Finset.mem_filter.mp p.prop).2
    have hm0 : (i, p.val.1) ∈ incRays (crossPt i p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpo.2.1⟩,
        (hcross_mem i p).1⟩
    have hm1 : (i + 1, p.val.2) ∈ incRays (crossPt i p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpo.2.2.1⟩,
        (hcross_mem i p).2⟩
    have hne01 : (i, p.val.1) ≠ (i + 1, p.val.2) := fun h => by
      have : i = i + 1 := congrArg Prod.fst h; fin_cases i <;> simp at this
    have hge2 : 2 ≤ (incRays (crossPt i p)).card := by
      rw [← Finset.card_pair hne01]
      exact Finset.card_le_card fun r hr => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
    have hle3 : (incRays (crossPt i p)).card ≤ 3 := by
      have hle3' : (incRays (crossPt i p)).card ≤ 3 := calc (incRays (crossPt i p)).card
          = ((incRays (crossPt i p)).image Prod.fst).card :=
            (Finset.card_image_of_injOn fun r₁ h₁ r₂ h₂ hf =>
              Prod.ext hf (hinc_unique _ r₁.1 r₁.2 r₂.2 h₁ (hf ▸ h₂))).symm
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
        _ = 3 := Fintype.card_fin 3
      exact hle3'
    exact (show (incRays (crossPt i p)).card = 2 ∨
      (incRays (crossPt i p)).card = 3 by omega)
  have hInt_union : Int2 ∪ Int3 = IntSet := by
    ext z; simp only [Int2, Int3, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun hz => (hinc_two_or_three z hz).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩)⟩
  have hInt_disj : Disjoint Int2 Int3 := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
  have hInt3_card : Int3.card = Tset.card := by
    symm
    refine Finset.card_bij (fun j hj =>
      crossPt 0 ⟨(j 0, j 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hj).2.1.1⟩⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨htr, hcls⟩ := (Finset.mem_filter.mp hj).2
      have hk : ∀ k, isKept n (j k) := by
        intro k; match k with
          | 0 => exact htr.1.2.1 | 1 => exact htr.2.1.2.1 | 2 => exact htr.2.2.2.1
      obtain ⟨w, hw⟩ := (openRay_triple_iff hn0 j hk).mpr ⟨htr, hcls⟩
      let p01 : ↥Pset := ⟨(j 0, j 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr.1⟩⟩
      have hzw : crossPt 0 p01 = w :=
        (openRay_inter_iff_pairOk hn0 0 (j 0) (j 1) (hk 0) (hk 1)).2 _ _
          (hcross_mem 0 p01) ⟨hw 0, hw 1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(0, p01), Finset.mem_univ _, rfl⟩, ?_⟩
      have heq_inc : incRays (crossPt 0 p01) = Finset.univ.image (fun k : Fin 3 => (k, j k)) := by
        ext ⟨k, j'⟩
        simp only [incRays, KeptRays, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Prod.mk.injEq]
        refine ⟨fun ⟨hk', hm⟩ => ⟨k, rfl, hinc_unique w k (j k) j'
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk k⟩, hw k⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, hzw ▸ hm⟩)⟩,
          fun ⟨k', hk', hj'⟩ => by subst hk'; subst hj'; exact ⟨hk k', hzw.symm ▸ hw k'⟩⟩
      rw [heq_inc, Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst h,
        Finset.card_univ, Fintype.card_fin]
    · intro j₁ hj₁ j₂ hj₂ heq
      funext k
      obtain ⟨htr1, hcls1⟩ := (Finset.mem_filter.mp hj₁).2
      obtain ⟨htr2, hcls2⟩ := (Finset.mem_filter.mp hj₂).2
      have hk1 : ∀ m, isKept n (j₁ m) := fun m => by
        match m with
          | 0 => exact htr1.1.2.1 | 1 => exact htr1.2.1.2.1 | 2 => exact htr1.2.2.2.1
      have hk2 : ∀ m, isKept n (j₂ m) := fun m => by
        match m with
          | 0 => exact htr2.1.2.1 | 1 => exact htr2.2.1.2.1 | 2 => exact htr2.2.2.2.1
      obtain ⟨w₁, hw₁⟩ := (openRay_triple_iff hn0 j₁ hk1).mpr ⟨htr1, hcls1⟩
      obtain ⟨w₂, hw₂⟩ := (openRay_triple_iff hn0 j₂ hk2).mpr ⟨htr2, hcls2⟩
      let p1 : ↥Pset := ⟨(j₁ 0, j₁ 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr1.1⟩⟩
      let p2 : ↥Pset := ⟨(j₂ 0, j₂ 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr2.1⟩⟩
      have e1 : crossPt 0 p1 = w₁ := (openRay_inter_iff_pairOk hn0 0 _ _ (hk1 0) (hk1 1)).2 _ _
        (hcross_mem 0 p1) ⟨hw₁ 0, hw₁ 1⟩
      have e2 : crossPt 0 p2 = w₂ := (openRay_inter_iff_pairOk hn0 0 _ _ (hk2 0) (hk2 1)).2 _ _
        (hcross_mem 0 p2) ⟨hw₂ 0, hw₂ 1⟩
      have hw12 : w₁ = w₂ := e1.symm.trans (heq.trans e2)
      exact hinc_unique w₁ k (j₁ k) (j₂ k)
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1 k⟩, hw₁ k⟩)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2 k⟩, hw12.symm ▸ hw₂ k⟩)
    · intro z hz
      have hcard3 : (incRays z).card = 3 := (Finset.mem_filter.mp hz).2
      have himg : (incRays z).image Prod.fst = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_image_of_injOn fun r₁ h₁ r₂ h₂ hf =>
          Prod.ext hf (hinc_unique z r₁.1 r₁.2 r₂.2 h₁ (hf ▸ h₂)), hcard3, Fintype.card_fin]
      have hex : ∀ k : Fin 3, ∃ j : Fin n, (k, j) ∈ incRays z := fun k => by
        obtain ⟨⟨k', j⟩, hm, hk'⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ k)
        dsimp only at hk'; subst hk'; exact ⟨j, hm⟩
      choose j hj using hex
      have hk : ∀ k, isKept n (j k) := fun k =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hj k)).1).2
      have hmem : ∀ k, z ∈ openRay n k (j k) := fun k => (Finset.mem_filter.mp (hj k)).2
      obtain ⟨htr, hcls⟩ := (openRay_triple_iff hn0 j hk).mp ⟨z, hmem⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr, hcls⟩, ?_⟩
      exact (openRay_inter_iff_pairOk hn0 0 (j 0) (j 1) (hk 0) (hk 1)).2 _ _
        (hcross_mem 0 ⟨(j 0, j 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr.1⟩⟩)
        ⟨hmem 0, hmem 1⟩
  have hfiber_card : ∀ z ∈ IntSet,
      ({q ∈ AllPairs | crossPt q.1 q.2 = z}).card = if (incRays z).card = 3 then 3 else 1 := by
    intro z hz
    have hfib_i : ∀ (i : Fin 3) (p₁ p₂ : ↥Pset),
        crossPt i p₁ = z → crossPt i p₂ = z → p₁ = p₂ := by
      intro i p₁ p₂ e1 e2
      have o1 := (Finset.mem_filter.mp p₁.prop).2
      have o2 := (Finset.mem_filter.mp p₂.prop).2
      have m1 := hcross_mem i p₁; rw [e1] at m1
      have m2 := hcross_mem i p₂; rw [e2] at m2
      have f1 : p₁.val.1 = p₂.val.1 := hinc_unique z i _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, o1.2.1⟩, m1.1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, o2.2.1⟩, m2.1⟩)
      have f2 : p₁.val.2 = p₂.val.2 := hinc_unique z (i + 1) _ _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, o1.2.2.1⟩, m1.2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, o2.2.2.1⟩, m2.2⟩)
      exact Subtype.ext (Prod.ext f1 f2)
    have hfib_ex : ∀ i : Fin 3, (∃ p : ↥Pset, crossPt i p = z) ↔
        (∃ j₀, (i, j₀) ∈ incRays z) ∧ (∃ j₁, (i + 1, j₁) ∈ incRays z) := by
      intro i; constructor
      · rintro ⟨p, rfl⟩
        have o := (Finset.mem_filter.mp p.prop).2
        exact ⟨⟨p.val.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.2.1⟩,
            (hcross_mem i p).1⟩⟩,
          ⟨p.val.2, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.2.2.1⟩,
            (hcross_mem i p).2⟩⟩⟩
      · rintro ⟨⟨j₀, h0⟩, ⟨j₁, h1⟩⟩
        have k0 := (Finset.mem_filter.mp (Finset.mem_filter.mp h0).1).2
        have k1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have m0 := (Finset.mem_filter.mp h0).2
        have m1 := (Finset.mem_filter.mp h1).2
        have hpo := ((openRay_inter_iff_pairOk hn0 i j₀ j₁ k0 k1).1).mp ⟨z, m0, m1⟩
        let p : ↥Pset := ⟨(j₀, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpo⟩⟩
        exact ⟨p, (openRay_inter_iff_pairOk hn0 i j₀ j₁ k0 k1).2 _ _ (hcross_mem i p) ⟨m0, m1⟩⟩
    have hcard_fst : ({q ∈ AllPairs | crossPt q.1 q.2 = z}).card =
        ({i ∈ (Finset.univ : Finset (Fin 3)) | ∃ p : ↥Pset, crossPt i p = z}).card := by
      refine Finset.card_bij (fun q _ => q.1)
        (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2, (Finset.mem_filter.mp hq).2⟩)
        (fun q₁ h₁ q₂ h₂ hf => by
          cases q₁ with | mk i₁ p₁ => cases q₂ with | mk i₂ p₂ =>
          dsimp only at hf; subst hf
          exact Prod.ext rfl (hfib_i i₁ p₁ p₂ (Finset.mem_filter.mp h₁).2
            (Finset.mem_filter.mp h₂).2))
        (fun i hi => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨p, hp⟩
          exact ⟨(i, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
    rw [hcard_fst]
    split_ifs with hc3
    · have himg : (incRays z).image Prod.fst = Finset.univ := Finset.eq_univ_of_card _
        (by rw [Finset.card_image_of_injOn fun r₁ h₁ r₂ h₂ hf =>
          Prod.ext hf (hinc_unique z r₁.1 r₁.2 r₂.2 h₁ (hf ▸ h₂)), hc3, Fintype.card_fin])
      have hall : ∀ i : Fin 3, ∃ j, (i, j) ∈ incRays z := fun i => by
        obtain ⟨⟨i', j⟩, hm, hi'⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ i)
        dsimp only at hi'; subst hi'; exact ⟨j, hm⟩
      have heq : ({i ∈ (Finset.univ : Finset (Fin 3)) | ∃ p : ↥Pset, crossPt i p = z}) =
          Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hfib_ex]
        exact ⟨hall i, hall (i + 1)⟩
      rw [heq, Finset.card_univ, Fintype.card_fin]
    · have hc2 : (incRays z).card = 2 := (hinc_two_or_three z hz).resolve_right hc3
      rcases Finset.mem_image.mp hz with ⟨⟨i₀, p₀⟩, _, hzp⟩
      refine Finset.card_eq_one.mpr ⟨i₀, ?_⟩
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨p, hp⟩ => ?_, fun h => h ▸ ⟨p₀, hzp⟩⟩
      by_contra hne
      obtain ⟨h0, h1⟩ := (hfib_ex i₀).mp ⟨p₀, hzp⟩
      obtain ⟨g0, g1⟩ := (hfib_ex i).mp ⟨p, hp⟩
      have h2 : ∃ j, (i₀ + 2, j) ∈ incRays z := by
        fin_cases i₀ <;> fin_cases i <;> first | exact (hne rfl).elim | exact g1 | exact g0
      rcases h0 with ⟨a0, ha0⟩; rcases h1 with ⟨a1, ha1⟩; rcases h2 with ⟨a2, ha2⟩
      have hsub : ({(i₀, a0), (i₀ + 1, a1), (i₀ + 2, a2)} : Finset (Fin 3 × Fin n)) ⊆
          incRays z := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> assumption
      have h3c : ({(i₀, a0), (i₀ + 1, a1), (i₀ + 2, a2)} : Finset (Fin 3 × Fin n)).card = 3 := by
        fin_cases i₀ <;> simp
      have := Finset.card_le_card hsub; omega
  have h3P : 3 * Pset.card = Int2.card + 3 * Int3.card := by
    have htot : AllPairs.card = 3 * Pset.card := by
      change (Finset.univ : Finset (Fin 3 × ↥Pset)).card = 3 * Pset.card
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have hbi : AllPairs = IntSet.biUnion (fun z => {q ∈ AllPairs | crossPt q.1 q.2 = z}) := by
      ext q; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hq => ⟨crossPt q.1 q.2, Finset.mem_image_of_mem _ hq, hq, rfl⟩,
        fun ⟨_, _, hq, _⟩ => hq⟩
    have hdisj : ∀ z₁ ∈ IntSet, ∀ z₂ ∈ IntSet, z₁ ≠ z₂ →
        Disjoint ({q ∈ AllPairs | crossPt q.1 q.2 = z₁})
          ({q ∈ AllPairs | crossPt q.1 q.2 = z₂}) := fun _ _ _ _ hne =>
      Finset.disjoint_filter.mpr fun _ _ e1 e2 => hne (e1.symm.trans e2)
    have hsum : AllPairs.card = ∑ z ∈ IntSet, ({q ∈ AllPairs | crossPt q.1 q.2 = z}).card := by
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion hdisj
    rw [← htot, hsum, ← hInt_union, Finset.sum_union hInt_disj]
    have s2 : ∑ z ∈ Int2, ({q ∈ AllPairs | crossPt q.1 q.2 = z}).card = Int2.card := by
      rw [Finset.sum_congr rfl fun z hz => by
        have m := Finset.mem_filter.mp hz
        rw [hfiber_card z m.1, if_neg (by omega)]]; simp
    have s3 : ∑ z ∈ Int3, ({q ∈ AllPairs | crossPt q.1 q.2 = z}).card = 3 * Int3.card := by
      rw [Finset.sum_congr rfl fun z hz => by
        have m := Finset.mem_filter.mp hz
        rw [hfiber_card z m.1, if_pos m.2]]; simp [mul_comm]
    rw [s2, s3]
  have hinc_sum : ∑ r ∈ KeptRays, ({z ∈ IntSet | z ∈ openRay n r.1 r.2}).card =
      2 * Int2.card + 3 * Int3.card := by
    have hswap : ∑ r ∈ KeptRays, ({z ∈ IntSet | z ∈ openRay n r.1 r.2}).card =
        ∑ z ∈ IntSet, (incRays z).card := by
      simp only [Finset.card_eq_sum_ones, incRays, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap, ← hInt_union, Finset.sum_union hInt_disj,
      Finset.sum_congr rfl (fun z hz => (Finset.mem_filter.mp hz).2),
      Finset.sum_congr rfl (fun z hz => (Finset.mem_filter.mp hz).2)]
    simp only [Finset.sum_const, smul_eq_mul]; ring
  have hinc_sum' : ∑ r ∈ KeptRays, (rayHit r).card = 2 * Int2.card + 3 * Int3.card :=
    (Finset.sum_congr rfl fun r _ => congrArg Finset.card (Finset.ext_iff.mpr fun z =>
      (hrayHit r z).trans Finset.mem_filter.symm)).trans hinc_sum
  exact ⟨Int2.card, Int3.card, hkept_card,
    by rw [← hInt_union, Finset.card_union_of_disjoint hInt_disj],
    hInt3_card, h3P, hinc_sum'⟩

private lemma sort_finset_by_re (Vfin : Finset ℂ) {rot : ℂ}
    (hinj : ∀ z₁ ∈ Vfin, ∀ z₂ ∈ Vfin, z₁ ≠ z₂ → (rot * z₁).re ≠ (rot * z₂).re) :
    ∃ veq : Fin Vfin.card ≃ ↥Vfin, StrictMono (fun k => (rot * (veq k).val).re) := by
  classical
  let rre : ↥Vfin → ℝ := fun z => (rot * z.val).re
  have hrre_inj : Function.Injective rre := fun a b h => by
    by_contra hne
    exact hinj a.val a.prop b.val b.prop (fun e => hne (Subtype.ext e)) h
  let rimg : Finset ℝ := Finset.univ.image rre
  have hcard : rimg.card = Vfin.card :=
    (Finset.card_image_of_injective _ hrre_inj).trans (Fintype.card_coe Vfin)
  let riso : Fin Vfin.card ≃o ↥rimg := rimg.orderIsoOfFin hcard
  have hmem : ∀ k : Fin Vfin.card, ∃ z : ↥Vfin, rre z = (riso k).val := fun k => by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (riso k).prop; exact ⟨z, hz⟩
  let vorig : Fin Vfin.card → ↥Vfin := fun k => (hmem k).choose
  have hvorig_inj : Function.Injective vorig := fun a b h => by
    have ha := (hmem a).choose_spec; have hb := (hmem b).choose_spec
    change rre (vorig a) = _ at ha; change rre (vorig b) = _ at hb
    exact riso.injective (Subtype.ext (ha.symm.trans ((congrArg rre h).trans hb)))
  have hbij : Function.Bijective vorig :=
    (Fintype.bijective_iff_injective_and_card vorig).mpr
      ⟨hvorig_inj, by rw [Fintype.card_fin, Fintype.card_coe]⟩
  refine ⟨Equiv.ofBijective vorig hbij, fun a b hlt => ?_⟩
  change rre (vorig a) < rre (vorig b)
  rw [(hmem a).choose_spec, (hmem b).choose_spec]; exact riso.strictMono hlt

private lemma ray_piece_x_iff {K : ℕ} (vpt : Fin K → ℂ) (hvx : StrictMono fun k => (vpt k).re)
    (ri : Finset (Fin K)) (v0 v1 : Fin K) (pos is5 : Bool)
    (rlo rhi : Fin (ri.card + 1) → Option (Fin K))
    (hrlo : ∀ s : Fin (ri.card + 1), rlo s =
      let iso := ri.orderIsoOfFin rfl
      if pos then
        if h : s.val = 0 then some v0
        else some (iso ⟨s.val - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h)
          (Nat.le_of_lt_succ s.isLt)⟩).val
      else if is5 then
        if h : s.val = 0 then some v1
        else some (iso ⟨s.val - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h)
          (Nat.le_of_lt_succ s.isLt)⟩).val
      else
        if h : s.val = 0 then none
        else some (iso ⟨s.val - 1, Nat.lt_of_lt_of_le (Nat.pred_lt h)
          (Nat.le_of_lt_succ s.isLt)⟩).val)
    (hrhi : ∀ s : Fin (ri.card + 1), rhi s =
      let iso := ri.orderIsoOfFin rfl
      if pos then
        if h : s.val < ri.card then some (iso ⟨s.val, h⟩).val
        else if is5 then some v1 else none
      else
        if h : s.val < ri.card then some (iso ⟨s.val, h⟩).val else some v0)
    (hbnd : ∀ k ∈ ri,
      if pos then v0 < k ∧ (is5 = true → k < v1) else k < v0 ∧ (is5 = true → v1 < k))
    (s : Fin (ri.card + 1)) (x : ℝ)
    (hlo : ∀ k, rlo s = some k → (vpt k).re < x)
    (hhi : ∀ k, rhi s = some k → x < (vpt k).re) :
    (if pos then (vpt v0).re < x ∧ (is5 = true → x < (vpt v1).re)
     else x < (vpt v0).re ∧ (is5 = true → (vpt v1).re < x)) ∧
    (∀ k ∈ ri, (vpt k).re ≠ x) := by
  let iso := ri.orderIsoOfFin rfl
  refine ⟨?_, fun k hk => ?_⟩
  · cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbnd ⊢
      refine ⟨?_, fun h5 => ?_⟩
      · by_cases hs : s.val < ri.card
        · exact lt_trans (hhi _ ((hrhi s).trans (by
              dsimp only
              rw [if_neg Bool.false_ne_true, dif_pos hs])))
            (hvx (hbnd _ (iso ⟨s.val, hs⟩).prop).1)
        · exact hhi v0 ((hrhi s).trans (by
            dsimp only; rw [if_neg Bool.false_ne_true, dif_neg hs]))
      · by_cases hs0 : s.val = 0
        · exact hlo v1 ((hrlo s).trans (by
            dsimp only; rw [if_neg Bool.false_ne_true, if_pos h5, dif_pos hs0]))
        · have hslt : s.val - 1 < ri.card :=
            Nat.lt_of_lt_of_le (Nat.pred_lt hs0) (Nat.le_of_lt_succ s.isLt)
          exact lt_trans (hvx ((hbnd _ (iso ⟨s.val - 1, hslt⟩).prop).2 h5))
            (hlo _ ((hrlo s).trans (by
              dsimp only; rw [if_neg Bool.false_ne_true, if_pos h5, dif_neg hs0])))
    · simp only [↓reduceIte] at hbnd ⊢
      refine ⟨?_, fun h5 => ?_⟩
      · by_cases hs0 : s.val = 0
        · exact hlo v0 ((hrlo s).trans (by
            dsimp only; rw [if_pos rfl, dif_pos hs0]))
        · have hslt : s.val - 1 < ri.card :=
            Nat.lt_of_lt_of_le (Nat.pred_lt hs0) (Nat.le_of_lt_succ s.isLt)
          exact lt_trans (hvx (hbnd _ (iso ⟨s.val - 1, hslt⟩).prop).1)
            (hlo _ ((hrlo s).trans (by
              dsimp only; rw [if_pos rfl, dif_neg hs0])))
      · by_cases hs : s.val < ri.card
        · exact lt_trans (hhi _ ((hrhi s).trans (by
              dsimp only
              rw [if_pos rfl, dif_pos hs])))
            (hvx ((hbnd _ (iso ⟨s.val, hs⟩).prop).2 h5))
        · exact hhi v1 ((hrhi s).trans (by dsimp only; rw [if_pos rfl, dif_neg hs, if_pos h5]))
  · let q : Fin ri.card := iso.symm ⟨k, hk⟩
    have hqk : (iso q).val = k := congrArg Subtype.val (iso.apply_symm_apply ⟨k, hk⟩)
    by_cases hle : s.val ≤ q.val
    · have hsm : s.val < ri.card := lt_of_le_of_lt hle q.isLt
      have h1 := hhi _ ((hrhi s).trans (by
        cases pos
        · dsimp only; rw [if_neg Bool.false_ne_true, dif_pos hsm]
        · dsimp only; rw [if_pos rfl, dif_pos hsm]))
      have h2 : (vpt (iso ⟨s.val, hsm⟩).val).re ≤ (vpt k).re := by
        rw [← hqk]; exact hvx.monotone (iso.monotone (Fin.mk_le_mk.mpr hle))
      exact ne_of_gt (lt_of_lt_of_le h1 h2)
    · have hgt : q.val < s.val := Nat.lt_of_not_le hle
      have hs0 : s.val ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
      have hqle' : q.val ≤ s.val - 1 := Nat.le_pred_of_lt hgt
      have hslt : s.val - 1 < ri.card :=
        Nat.lt_of_lt_of_le (Nat.pred_lt hs0) (Nat.le_of_lt_succ s.isLt)
      have h1 : (vpt (iso ⟨s.val - 1, hslt⟩).val).re < x :=
        hlo _ ((hrlo s).trans (by
          cases pos <;> cases is5 <;> dsimp only
          · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, dif_neg hs0]
          · rw [if_neg Bool.false_ne_true, if_pos rfl, dif_neg hs0]
          · rw [if_pos rfl, dif_neg hs0]
          · rw [if_pos rfl, dif_neg hs0]))
      have h2 : (vpt k).re ≤ (vpt (iso ⟨s.val - 1, hslt⟩).val).re := by
        rw [← hqk]; exact hvx.monotone (iso.monotone (Fin.mk_le_mk.mpr hqle'))
      exact ne_of_lt (lt_of_le_of_lt h2 h1)

private lemma exists_pos_ray_re {n : ℕ} (hn : 2 ≤ n) (i : Fin 3) {rot : ℂ}
    (hdir0 : (rot * rdir n i ⟨0, by omega⟩).re ≠ 0) :
    ∃ j : Fin n, 0 < (rot * rdir n i j).re := by
  have hn0 : 0 < n := by omega
  have hgeom : ∑ j : Fin n, rootPoint n j.val = 0 := by
    have hz1 : rootPoint n 1 ≠ 1 := fun h => by
      obtain ⟨m, hm⟩ := (exp_i_eq_one_iff _).mp h
      have h1 : (1 : ℝ) = (m : ℝ) * (n : ℝ) := by
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        refine mul_left_cancel₀ hpi.ne' ?_
        have hm' := congrArg (· * (n : ℝ)) hm
        rw [Nat.cast_one, mul_one, div_mul_cancel₀ _ hn'] at hm'; linarith
      have hm1 : 1 = m * (n : ℤ) := by exact_mod_cast h1
      have hdvd : (n : ℤ) ∣ 1 := ⟨m, by linarith⟩
      have : n ≤ 1 := Int.le_of_ofNat_le_ofNat (Int.le_of_dvd one_pos hdvd)
      omega
    have hpow : ∀ m : ℕ, rootPoint n m = rootPoint n 1 ^ m := fun m => by
      dsimp only [rootPoint]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hpn : rootPoint n 1 ^ n = 1 := by
      rw [← hpow n]; dsimp only [rootPoint]
      refine (exp_i_eq_one_iff _).mpr ⟨1, ?_⟩
      rw [Int.cast_one, one_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn0.ne')]
    rw [Fin.sum_univ_eq_sum_range (fun m => rootPoint n m),
      Finset.sum_congr rfl fun m _ => hpow m]
    exact mul_right_cancel₀ (sub_ne_zero.mpr hz1)
      (by rw [geom_sum_mul, hpn, sub_self, zero_mul])
  have hsum : ∑ j : Fin n, (rot * rdir n i j).re = 0 := by
    rw [← Complex.re_sum, show ∑ j : Fin n, rot * rdir n i j =
      rot * vtx i * ∑ j : Fin n, rootPoint n j.val by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp only [rdir]; ring,
      hgeom, mul_zero, Complex.zero_re]
  by_contra hall
  have hle : ∀ j : Fin n, (rot * rdir n i j).re ≤ 0 :=
    fun j => not_lt.mp fun h => hall ⟨j, h⟩
  have hlt0 : (rot * rdir n i ⟨0, hn0⟩).re < 0 := lt_of_le_of_ne (hle _) hdir0
  have hneg : ∑ j : Fin n, (rot * rdir n i j).re < ∑ _j : Fin n, (0 : ℝ) :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨⟨0, hn0⟩, Finset.mem_univ _, hlt0⟩
  rw [Finset.sum_const_zero] at hneg; linarith

private lemma locate_sorted_slot {m : ℕ} (f : Fin m → ℝ) (hf : StrictMono f) (x : ℝ)
    (hne : ∀ q : Fin m, f q ≠ x) :
    ∃ s : Fin (m + 1),
      (∀ h0 : s.val ≠ 0, f ⟨s.val - 1, by omega⟩ < x) ∧
      (∀ hm : s.val < m, x < f ⟨s.val, hm⟩) := by
  classical
  let bel : Finset (Fin m) := {q ∈ Finset.univ | f q < x}
  have hbl : bel.card ≤ m := le_trans (Finset.card_le_univ bel) (by simp)
  refine ⟨⟨bel.card, Nat.lt_succ_of_le hbl⟩, fun h0 => ?_, fun hm => ?_⟩
  · by_contra hge
    have hsub : bel ⊆ {q ∈ (Finset.univ : Finset (Fin m)) | q.val < bel.card - 1} := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hqge
        exact not_lt_of_ge (le_trans (not_lt.mp hge)
          (hf.monotone (Fin.mk_le_mk.mpr (not_lt.mp hqge)))) (Finset.mem_filter.mp hq).2⟩
    have hcl := Finset.card_le_card hsub
    rw [card_fin_lt (le_trans (Nat.sub_le _ _) hbl)] at hcl
    exact absurd hcl (Nat.not_le.mpr (Nat.pred_lt h0))
  · by_contra hle
    have hlt' : f ⟨bel.card, hm⟩ < x := lt_of_le_of_ne (not_lt.mp hle) (hne ⟨bel.card, hm⟩)
    have hsup : {q ∈ (Finset.univ : Finset (Fin m)) | q.val ≤ bel.card} ⊆ bel := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_lt (hf.monotone (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hq).2)) hlt'⟩
    have hcl := Finset.card_le_card hsup
    rw [card_fin_le hm] at hcl; exact absurd hcl (Nat.not_le.mpr (Nat.lt_succ_self _))

private lemma slot_endpoint_bounds {K m : ℕ} (vx : Fin K → ℝ) (f : Fin m → Fin K)
    (v0 v1 : Fin K) (d x t s3 : ℝ) (hd : d ≠ 0) (ht : 0 < t)
    (hx : x = vx v0 + t * d) (is5 : Prop) [Decidable is5]
    (h5 : is5 → t < s3) (hv1 : is5 → vx v1 = vx v0 + s3 * d)
    (s : Fin (m + 1))
    (hlo : ∀ h0 : s.val ≠ 0, vx (f ⟨s.val - 1, by omega⟩) < x)
    (hhi : ∀ hm : s.val < m, x < vx (f ⟨s.val, hm⟩)) :
    (∀ u, (if 0 < d then if h : s.val = 0 then some v0 else some (f ⟨s.val - 1, by omega⟩)
           else if is5 then if h : s.val = 0 then some v1 else some (f ⟨s.val - 1, by omega⟩)
           else if h : s.val = 0 then none else some (f ⟨s.val - 1, by omega⟩)) = some u →
      vx u < x) ∧
    (∀ v, (if 0 < d then if h : s.val < m then some (f ⟨s.val, h⟩)
             else if is5 then some v1 else none
           else if h : s.val < m then some (f ⟨s.val, h⟩) else some v0) = some v →
      x < vx v) := by
  constructor
  · intro u hu
    by_cases hp : 0 < d
    · rw [if_pos hp] at hu
      by_cases h0 : s.val = 0
      · rw [dif_pos h0] at hu; cases hu; rw [hx]; nlinarith
      · rw [dif_neg h0] at hu; cases hu; exact hlo h0
    · rw [if_neg hp] at hu; have hn := lt_of_le_of_ne (not_lt.mp hp) hd
      by_cases hi : is5
      · rw [if_pos hi] at hu
        by_cases h0 : s.val = 0
        · rw [dif_pos h0] at hu; cases hu; rw [hx, hv1 hi]; nlinarith [h5 hi]
        · rw [dif_neg h0] at hu; cases hu; exact hlo h0
      · rw [if_neg hi] at hu
        by_cases h0 : s.val = 0
        · rw [dif_pos h0] at hu; cases hu
        · rw [dif_neg h0] at hu; cases hu; exact hlo h0
  · intro v hv
    by_cases hp : 0 < d
    · rw [if_pos hp] at hv
      by_cases hm : s.val < m
      · rw [dif_pos hm] at hv; cases hv; exact hhi hm
      · rw [dif_neg hm] at hv
        by_cases hi : is5
        · rw [if_pos hi] at hv; cases hv; rw [hx, hv1 hi]; nlinarith [h5 hi]
        · rw [if_neg hi] at hv; cases hv
    · rw [if_neg hp] at hv; have hn := lt_of_le_of_ne (not_lt.mp hp) hd
      by_cases hm : s.val < m
      · rw [dif_pos hm] at hv; cases hv; exact hhi hm
      · rw [dif_neg hm] at hv; cases hv; rw [hx]; nlinarith

private lemma rot_ray_re (rot a d : ℂ) (t : ℝ) :
    (rot * (a + (t : ℂ) * d)).re = (rot * a).re + t * (rot * d).re := by
  rw [mul_add, mul_left_comm, Complex.add_re, Complex.re_ofReal_mul]

private lemma ray_line_iff (rot a d : ℂ) (hdx : (rot * d).re ≠ 0) :
    let sl := (rot * d).im / (rot * d).re
    let ic := (rot * a).im - sl * (rot * a).re
    (∀ t : ℝ, sl * (rot * (a + (t : ℂ) * d)).re + ic = (rot * (a + (t : ℂ) * d)).im) ∧
    (∀ w : ℂ, sl * w.re + ic = w.im →
      w = rot * (a + (((w.re - (rot * a).re) / (rot * d).re : ℝ) : ℂ) * d)) := by
  intro sl ic; refine ⟨fun t => ?_, fun w hw => ?_⟩
  · have hre := rot_ray_re rot a d t
    have him : (rot * (a + (t : ℂ) * d)).im = (rot * a).im + t * (rot * d).im := by
      rw [mul_add, mul_left_comm, Complex.add_im, Complex.im_ofReal_mul]
    dsimp only [ic, sl]; rw [hre, him]
    linear_combination t * div_mul_cancel₀ (rot * d).im hdx
  · set t : ℝ := (w.re - (rot * a).re) / (rot * d).re
    have ht : t * (rot * d).re = w.re - (rot * a).re := div_mul_cancel₀ _ hdx
    have him : (rot * a).im + t * (rot * d).im = w.im := by
      have h1 : sl * (rot * d).re = (rot * d).im := div_mul_cancel₀ _ hdx
      dsimp only [ic] at hw; linear_combination hw + t * h1 - sl * ht
    have hweq : rot * (a + (t : ℂ) * d) = w := Complex.ext
      (by rw [rot_ray_re]; linarith)
      (by rw [mul_add, mul_left_comm, Complex.add_im, Complex.im_ofReal_mul]; exact him)
    exact hweq.symm

private lemma vtx_five_re {n : ℕ} (hn0 : 0 < n) (rot : ℂ) (i : Fin 3) (j : Fin n)
    (hj5 : 12 * j.val = 5 * n) :
    (rot * vtx (i + 1)).re = (rot * vtx i).re + Real.sqrt 3 * (rot * rdir n i j).re := by
  have hne : i + 1 ≠ i := by fin_cases i <;> simp
  rw [(vtx_hit_iff hn0 i (i + 1) hne j (Real.sqrt_nonneg 3)).mpr (Or.inl ⟨rfl, hj5, rfl⟩)]
  exact rot_ray_re rot (vtx i) (rdir n i j) (Real.sqrt 3)

private lemma compl_rot_natCard (A B : Set ℂ) (rot : ℂ) (hrot : rot ≠ 0)
    (hB : B = {w : ℂ | rot⁻¹ * w ∈ A}) :
    Nat.card (ConnectedComponents ↥(Aᶜ)) = Nat.card (ConnectedComponents ↥(Bᶜ)) := by
  let h : ↥(Aᶜ) ≃ₜ ↥(Bᶜ) :=
    { toFun := fun z => ⟨rot * z.val, fun m => z.prop (by
        rw [hB] at m; change rot⁻¹ * (rot * z.val) ∈ A at m
        rwa [inv_mul_cancel_left₀ hrot] at m)⟩
      invFun := fun w => ⟨rot⁻¹ * w.val, fun m => w.prop (by
        have m' : w.val ∈ {u : ℂ | rot⁻¹ * u ∈ A} := m; rwa [← hB] at m')⟩
      left_inv := fun z => Subtype.ext (inv_mul_cancel_left₀ hrot z.val)
      right_inv := fun w => Subtype.ext (mul_inv_cancel_left₀ hrot w.val)
      continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _ }
  exact Nat.card_congr
    { toFun := h.continuous.connectedComponentsMap
      invFun := h.symm.continuous.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg ConnectedComponents.mk (h.left_inv z)
      right_inv := fun c => by
        obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg ConnectedComponents.mk (h.right_inv w) }

private lemma regionCount_eq_euler {n : ℕ} (hn : 2 ≤ n) :
    regionCount n = (if 12 ∣ n then 3 * (n : ℤ) - 5 else 3 * (n : ℤ) - 2) +
      3 * (pairCount n : ℤ) - (tripleCount n : ℤ) := by
  classical
  have hn0 : 0 < n := by omega
  let Pset : Finset (Fin n × Fin n) := {p ∈ Finset.univ | pairOk n p.1 p.2}
  let Tset : Finset (Fin 3 → Fin n) :=
    {j ∈ Finset.univ | tripleOk n j ∧ IsSinThreeZeroClass n (psiOf n j)}
  have hPc : Pset.card = pairCount n := rfl
  have hTc : Tset.card = tripleCount n := rfl
  have hcross_ex : ∀ (i : Fin 3) (p : Fin n × Fin n), p ∈ Pset →
      ∃ z : ℂ, z ∈ openRay n i p.1 ∧ z ∈ openRay n (i + 1) p.2 := fun i p hp => by
    have hok : pairOk n p.1 p.2 := (Finset.mem_filter.mp hp).2
    exact ((openRay_inter_iff_pairOk hn0 i p.1 p.2 hok.2.1 hok.2.2.1).1.mpr hok)
  let crossPt : Fin 3 → ↥Pset → ℂ := fun i p => (hcross_ex i p.val p.prop).choose
  have hcross_mem : ∀ (i : Fin 3) (p : ↥Pset),
      crossPt i p ∈ openRay n i p.val.1 ∧ crossPt i p ∈ openRay n (i + 1) p.val.2 :=
    fun i p => (hcross_ex i p.val p.prop).choose_spec
  let VtxSet : Finset ℂ := Finset.univ.image vtx
  let AllPairs : Finset (Fin 3 × ↥Pset) := Finset.univ
  let IntSet : Finset ℂ := AllPairs.image fun q => crossPt q.1 q.2
  let Vfin : Finset ℂ := VtxSet ∪ IntSet
  have hvtx_inj : Function.Injective vtx := fun a b h => by
    by_contra hne
    have hm : vtx b = vtx a + ((0 : ℝ) : ℂ) * rdir n a ⟨0, hn0⟩ := by
      rw [Complex.ofReal_zero, zero_mul, add_zero, h]
    rcases (vtx_hit_iff hn0 a b (Ne.symm hne) ⟨0, hn0⟩ le_rfl).mp hm with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;>
      exact hn0.ne' (by change 12 * 0 = _ at e; omega)
  have hVtx_card : VtxSet.card = 3 :=
    (Finset.card_image_of_injective _ hvtx_inj).trans (Fintype.card_fin 3)
  have hdisj_VI : Disjoint VtxSet IntSet := Finset.disjoint_left.mpr fun z hv hi => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hi
    have hm := (hcross_mem q.1 q.2).1; rw [hq] at hm
    exact vtx_notMem_openRay hn0 k q.1 q.2.val.1 (Finset.mem_filter.mp q.2.prop).2.2.1 hm
  let KeptRays : Finset (Fin 3 × Fin n) := {r ∈ Finset.univ | isKept n r.2}
  obtain ⟨n2, n3, hkept_card, hInt_card, hInt3_card, h3P, hinc_sum⟩ :=
    intSet_euler_counts hn Pset (by simp [Pset]) Tset (by simp [Tset])
      (fun i p => if hp : p ∈ Pset then crossPt i ⟨p, hp⟩ else 0)
      (fun i p hp => by
        have m : p ∈ Pset := by simp [Pset, hp]
        simpa [m] using hcross_mem i ⟨p, m⟩)
      IntSet (fun z => by
        simp only [IntSet, AllPairs, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨i, q⟩, h⟩ => ⟨i, q.val, q.prop, by simp only [dif_pos q.prop, h]⟩,
          fun ⟨i, p, hp, h⟩ => ⟨(i, ⟨p, hp⟩), by rwa [dif_pos hp] at h⟩⟩)
      KeptRays (by simp [KeptRays])
      (fun r => {z ∈ IntSet | z ∈ openRay n r.1 r.2}) (by simp)
  have hVfin_card : Vfin.card = 3 + n2 + n3 := by
    rw [Finset.card_union_of_disjoint hdisj_VI, hVtx_card, hInt_card, add_assoc]
  obtain ⟨rot, hrot_norm, hrot_inj, hrot_dir⟩ :=
    exists_gp_rot Vfin KeptRays (fun r => rdir n r.1 r.2)
      (fun r _ => by rw [← norm_ne_zero_iff, norm_rdir]; exact one_ne_zero)
  have hrot_ne : rot ≠ 0 := fun h => by simp [h] at hrot_norm
  let K : ℕ := Vfin.card
  have hK : 0 < K := by omega
  obtain ⟨veq, hvx⟩ := sort_finset_by_re Vfin hrot_inj
  let vpt : Fin K → ℂ := fun k => rot * (veq k).val
  let rayInt : ↥KeptRays → Finset (Fin K) := fun r =>
    {k ∈ Finset.univ | (veq k).val ∈ IntSet ∧ (veq k).val ∈ openRay n r.val.1 r.val.2}
  let vtxIdx : Fin 3 → Fin K := fun i =>
    veq.symm ⟨vtx i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have hvtxIdx : ∀ i : Fin 3, (veq (vtxIdx i)).val = vtx i := fun i => by simp [vtxIdx]
  let FeatT := Σ r : ↥KeptRays, Fin ((rayInt r).card + 1)
  let F : ℕ := Fintype.card FeatT
  have hF_eq : F = KeptRays.card + 2 * n2 + 3 * n3 := by
    dsimp only [F, FeatT]
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun r _ => Fintype.card_fin _,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one]
    have hsum_eq : ∑ r : ↥KeptRays, (rayInt r).card =
        ∑ r ∈ KeptRays, ({z ∈ IntSet | z ∈ openRay n r.1 r.2}).card := by
      rw [← Finset.sum_attach KeptRays]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.card_bij (fun k _ => (veq k).val)
        (fun k hk => by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
          exact Finset.mem_filter.mpr ⟨h1, h2⟩)
        (fun k₁ _ k₂ _ h => veq.injective (Subtype.ext h))
        (fun z hz => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hz
          let k := veq.symm ⟨z, Finset.mem_union_right _ h1⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [k, h1, h2]⟩, by simp [k]⟩)
    rw [hsum_eq, hinc_sum]; ring
  let feq : Fin F ≃ FeatT := (Fintype.equivFin FeatT).symm
  let rsl : ↥KeptRays → ℝ := fun r =>
    (rot * rdir n r.val.1 r.val.2).im / (rot * rdir n r.val.1 r.val.2).re
  let ric : ↥KeptRays → ℝ := fun r =>
    (rot * vtx r.val.1).im - rsl r * (rot * vtx r.val.1).re
  have hray_line : ∀ (r : ↥KeptRays) (t : ℝ),
      let w := rot * (vtx r.val.1 + (t : ℂ) * rdir n r.val.1 r.val.2)
      rsl r * w.re + ric r = w.im := fun r =>
    (ray_line_iff rot _ _ (hrot_dir r.val r.prop)).1
  have hline_param : ∀ (r : ↥KeptRays) (w : ℂ), rsl r * w.re + ric r = w.im →
      w = rot * (vtx r.val.1 + (((w.re - (rot * vtx r.val.1).re) /
        (rot * rdir n r.val.1 r.val.2).re : ℝ) : ℂ) * rdir n r.val.1 r.val.2) := fun r =>
    (ray_line_iff rot _ _ (hrot_dir r.val r.prop)).2
  have hrayInt_bounds : ∀ (r : ↥KeptRays), ∀ k ∈ rayInt r,
      if (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re then
        vtxIdx r.val.1 < k ∧ (12 * r.val.2.val = 5 * n → k < vtxIdx (r.val.1 + 1))
      else k < vtxIdx r.val.1 ∧ (12 * r.val.2.val = 5 * n → vtxIdx (r.val.1 + 1) < k) := by
    intro r k hk
    obtain ⟨_, t, ht, h5, heq⟩ := (Finset.mem_filter.mp hk).2
    have hdx := hrot_dir r.val r.prop
    have hkr : (vpt k).re = (vpt (vtxIdx r.val.1)).re + t * (rot * rdir n r.val.1 r.val.2).re := by
      dsimp only [vpt]; rw [heq, hvtxIdx]; exact rot_ray_re rot _ _ t
    have hv5 : ∀ hj5 : 12 * r.val.2.val = 5 * n, (vpt (vtxIdx (r.val.1 + 1))).re =
        (vpt (vtxIdx r.val.1)).re + Real.sqrt 3 * (rot * rdir n r.val.1 r.val.2).re := fun hj5 => by
      dsimp only [vpt]; rw [hvtxIdx, hvtxIdx]; exact vtx_five_re hn0 rot _ _ hj5
    split_ifs with hp
    · exact ⟨hvx.lt_iff_lt.mp (by nlinarith),
        fun hj5 => hvx.lt_iff_lt.mp (by have := hv5 hj5; have := h5 hj5; nlinarith)⟩
    · have hn' : (rot * rdir n r.val.1 r.val.2).re < 0 := lt_of_le_of_ne (not_lt.mp hp) hdx
      exact ⟨hvx.lt_iff_lt.mp (by nlinarith),
        fun hj5 => hvx.lt_iff_lt.mp (by have := hv5 hj5; have := h5 hj5; nlinarith)⟩
  have hv1_ord : ∀ (r : ↥KeptRays), 12 * r.val.2.val = 5 * n →
      if (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re then vtxIdx r.val.1 < vtxIdx (r.val.1 + 1)
      else vtxIdx (r.val.1 + 1) < vtxIdx r.val.1 := fun r hj5 => by
    have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hv5 : (vpt (vtxIdx (r.val.1 + 1))).re =
        (vpt (vtxIdx r.val.1)).re + Real.sqrt 3 * (rot * rdir n r.val.1 r.val.2).re := by
      dsimp only [vpt]; rw [hvtxIdx, hvtxIdx]; exact vtx_five_re hn0 rot _ _ hj5
    split_ifs with hp
    · exact hvx.lt_iff_lt.mp (by nlinarith)
    · have := lt_of_le_of_ne (not_lt.mp hp) (hrot_dir r.val r.prop)
      exact hvx.lt_iff_lt.mp (by nlinarith)
  let rlo : ∀ (r : ↥KeptRays), Fin ((rayInt r).card + 1) → Option (Fin K) := fun r s =>
    let iso := (rayInt r).orderIsoOfFin rfl
    let sub1 : ∀ h : s.val ≠ 0, s.val - 1 < (rayInt r).card := fun h =>
      Nat.lt_of_lt_of_le (Nat.pred_lt h) (Nat.le_of_lt_succ s.isLt)
    if (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re then
      if h : s.val = 0 then some (vtxIdx r.val.1) else some (iso ⟨s.val - 1, sub1 h⟩).val
    else if 12 * r.val.2.val = 5 * n then
      if h : s.val = 0 then some (vtxIdx (r.val.1 + 1)) else some (iso ⟨s.val - 1, sub1 h⟩).val
    else
      if h : s.val = 0 then none else some (iso ⟨s.val - 1, sub1 h⟩).val
  let rhi : ∀ (r : ↥KeptRays), Fin ((rayInt r).card + 1) → Option (Fin K) := fun r s =>
    let iso := (rayInt r).orderIsoOfFin rfl
    if (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re then
      if h : s.val < (rayInt r).card then some (iso ⟨s.val, h⟩).val
      else if 12 * r.val.2.val = 5 * n then some (vtxIdx (r.val.1 + 1)) else none
    else
      if h : s.val < (rayInt r).card then some (iso ⟨s.val, h⟩).val else some (vtxIdx r.val.1)
  have hpiece_x : ∀ (r : ↥KeptRays) (s : Fin ((rayInt r).card + 1)) (x : ℝ),
      ((∀ k, rlo r s = some k → (vpt k).re < x) ∧ (∀ k, rhi r s = some k → x < (vpt k).re)) →
      0 < (x - (rot * vtx r.val.1).re) / (rot * rdir n r.val.1 r.val.2).re ∧
      (12 * r.val.2.val = 5 * n →
        (x - (rot * vtx r.val.1).re) / (rot * rdir n r.val.1 r.val.2).re < Real.sqrt 3) ∧
      (∀ k ∈ rayInt r, (vpt k).re ≠ x) := fun r s x ha => by
    have hdx := hrot_dir r.val r.prop
    let pb : Bool := if (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re then true else false
    let b5 : Bool := if 12 * r.val.2.val = 5 * n then true else false
    have ep : (pb = true) ↔ (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re := by
      by_cases h : (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re
      · simp only [pb, if_pos h, true_iff]; exact h
      · simp only [pb, if_neg h, Bool.false_eq_true, false_iff]; exact h
    have e5 : (b5 = true) ↔ 12 * r.val.2.val = 5 * n := by
      by_cases h : 12 * r.val.2.val = 5 * n
      · simp only [b5, if_pos h, true_iff]; exact h
      · simp only [b5, if_neg h, Bool.false_eq_true, false_iff]; exact h
    obtain ⟨hb, hav⟩ := ray_piece_x_iff vpt hvx (rayInt r) (vtxIdx r.val.1)
      (vtxIdx (r.val.1 + 1)) pb b5 (rlo r) (rhi r)
      (fun s' => by simp only [rlo, ep, e5]) (fun s' => by simp only [rhi, ep, e5])
      (fun k hk => by simpa only [ep, e5] using hrayInt_bounds r k hk) s x ha.1 ha.2
    simp only [ep, e5] at hb
    have hv0 : (vpt (vtxIdx r.val.1)).re = (rot * vtx r.val.1).re := by
      dsimp only [vpt]; rw [hvtxIdx]
    have hv5 : ∀ hj5 : 12 * r.val.2.val = 5 * n, (vpt (vtxIdx (r.val.1 + 1))).re =
        (rot * vtx r.val.1).re + Real.sqrt 3 * (rot * rdir n r.val.1 r.val.2).re := fun hj5 => by
      dsimp only [vpt]; rw [hvtxIdx]; exact vtx_five_re hn0 rot _ _ hj5
    by_cases hp : (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re
    · rw [if_pos hp] at hb
      exact ⟨div_pos (by linarith [hb.1]) hp,
        fun hj5 => (div_lt_iff₀ hp).mpr (by linarith [hb.2 hj5, hv5 hj5]), hav⟩
    · rw [if_neg hp] at hb; have hn' := lt_of_le_of_ne (not_lt.mp hp) hdx
      exact ⟨div_pos_of_neg_of_neg (by linarith [hb.1]) hn',
        fun hj5 => (div_lt_iff_of_neg hn').mpr (by linarith [hb.2 hj5, hv5 hj5]), hav⟩
  have hmem_on_line : ∀ (r : ↥KeptRays) (u : Fin K),
      (u = vtxIdx r.val.1 ∨ (12 * r.val.2.val = 5 * n ∧ u = vtxIdx (r.val.1 + 1)) ∨
        u ∈ rayInt r) → rsl r * (vpt u).re + ric r = (vpt u).im := by
    rintro r u (rfl | ⟨hj5, rfl⟩ | hu)
    · simpa [vpt, hvtxIdx] using hray_line r 0
    · have hi1 : r.val.1 + 1 ≠ r.val.1 := by
        rcases r with ⟨⟨i, _⟩, _⟩; fin_cases i <;> simp
      have hv1 := (vtx_hit_iff hn0 r.val.1 (r.val.1 + 1) hi1 r.val.2 (Real.sqrt_nonneg 3)).mpr
        (Or.inl ⟨rfl, hj5, rfl⟩)
      simpa [vpt, hvtxIdx, ← hv1] using hray_line r (Real.sqrt 3)
    · obtain ⟨_, t, _, _, heq⟩ := (Finset.mem_filter.mp hu).2
      simpa [vpt, ← heq] using hray_line r t
  have hinter_in_IntSet : ∀ (r₁ r₂ : ↥KeptRays), r₁ ≠ r₂ → ∀ z : ℂ,
      z ∈ openRay n r₁.val.1 r₁.val.2 → z ∈ openRay n r₂.val.1 r₂.val.2 → z ∈ IntSet := by
    intro r₁ r₂ hne z hz₁ hz₂
    by_cases hi : r₁.val.1 = r₂.val.1
    · have hj : r₁.val.2 ≠ r₂.val.2 := fun h => hne (Subtype.ext (Prod.ext hi h))
      exact (Set.disjoint_left.mp (openRay_same_vtx_disjoint hn0 r₁.val.1 hj)
        hz₁ (hi ▸ hz₂)).elim
    · have hsucc : r₂.val.1 = r₁.val.1 + 1 ∨ r₁.val.1 = r₂.val.1 + 1 := by
        rcases r₁ with ⟨⟨i₁, _⟩, _⟩; rcases r₂ with ⟨⟨i₂, _⟩, _⟩
        dsimp only at hi ⊢; fin_cases i₁ <;> fin_cases i₂ <;> simp at hi ⊢
      have hgo : ∀ (i : Fin 3) (j₀ j₁ : Fin n), isKept n j₀ → isKept n j₁ →
          z ∈ openRay n i j₀ → z ∈ openRay n (i + 1) j₁ → z ∈ IntSet := by
        intro i j₀ j₁ k0 k1 m0 m1
        have hpo := ((openRay_inter_iff_pairOk hn0 i j₀ j₁ k0 k1).1).mp ⟨z, m0, m1⟩
        let p : ↥Pset := ⟨(j₀, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpo⟩⟩
        have heq := (openRay_inter_iff_pairOk hn0 i j₀ j₁ k0 k1).2 _ _ (hcross_mem i p) ⟨m0, m1⟩
        exact heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (i, p))
      rcases hsucc with h1 | h2
      · exact hgo r₁.val.1 r₁.val.2 r₂.val.2 (Finset.mem_filter.mp r₁.prop).2
          (Finset.mem_filter.mp r₂.prop).2 hz₁ (h1 ▸ hz₂)
      · exact hgo r₂.val.1 r₂.val.2 r₁.val.2 (Finset.mem_filter.mp r₂.prop).2
          (Finset.mem_filter.mp r₁.prop).2 hz₂ (h2 ▸ hz₁)
  let G : SweepGraph :=
    { K := K
      F := F
      hK := hK
      vpt := vpt
      hvx := hvx
      sl := fun e => rsl (feq e).1
      ic := fun e => ric (feq e).1
      lo := fun e => rlo (feq e).1 (feq e).2
      hi := fun e => rhi (feq e).1 (feq e).2
      hord := fun e u v hu hv => by
        set p := feq e; let r := p.1; let s := p.2
        let iso := (rayInt r).orderIsoOfFin rfl
        dsimp only [rlo, rhi] at hu hv
        by_cases hpos : (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re
        · rw [if_pos hpos] at hu hv
          by_cases hs0 : s.val = 0 <;> by_cases hsm : s.val < (rayInt r).card
          · rw [dif_pos hs0] at hu; rw [dif_pos hsm] at hv; cases hu; cases hv
            have hb := hrayInt_bounds r _ (iso ⟨s.val, hsm⟩).prop
            rw [if_pos hpos] at hb; exact hb.1
          · rw [dif_pos hs0] at hu; rw [dif_neg hsm] at hv
            split_ifs at hv with hj5; cases hu; cases hv
            have hb := hv1_ord r hj5; rwa [if_pos hpos] at hb
          · rw [dif_neg hs0] at hu; rw [dif_pos hsm] at hv; cases hu; cases hv
            exact iso.strictMono (Fin.mk_lt_mk.mpr (by omega))
          · rw [dif_neg hs0] at hu; rw [dif_neg hsm] at hv
            split_ifs at hv with hj5; cases hu; cases hv
            have hb := hrayInt_bounds r _
              (iso ⟨s.val - 1,
                Nat.lt_of_lt_of_le (Nat.pred_lt hs0) (Nat.le_of_lt_succ s.isLt)⟩).prop
            rw [if_pos hpos] at hb; exact hb.2 hj5
        · rw [if_neg hpos] at hu hv
          by_cases hs0 : s.val = 0 <;> by_cases hsm : s.val < (rayInt r).card
          · rw [dif_pos hsm] at hv
            by_cases hj5 : 12 * r.val.2.val = 5 * n
            · rw [if_pos hj5, dif_pos hs0] at hu; cases hu; cases hv
              have hb := hrayInt_bounds r _ (iso ⟨s.val, hsm⟩).prop
              rw [if_neg hpos] at hb; exact hb.2 hj5
            · rw [if_neg hj5, dif_pos hs0] at hu; cases hu
          · rw [dif_neg hsm] at hv
            by_cases hj5 : 12 * r.val.2.val = 5 * n
            · rw [if_pos hj5, dif_pos hs0] at hu; cases hu; cases hv
              have hb := hv1_ord r hj5; rwa [if_neg hpos] at hb
            · rw [if_neg hj5, dif_pos hs0] at hu; cases hu
          · rw [dif_pos hsm] at hv; cases hv
            by_cases hj5 : 12 * r.val.2.val = 5 * n
            · rw [if_pos hj5, dif_neg hs0] at hu; cases hu
              exact iso.strictMono (Fin.mk_lt_mk.mpr (by omega))
            · rw [if_neg hj5, dif_neg hs0] at hu; cases hu
              exact iso.strictMono (Fin.mk_lt_mk.mpr (by omega))
          · rw [dif_neg hsm] at hv; cases hv
            by_cases hj5 : 12 * r.val.2.val = 5 * n
            · rw [if_pos hj5, dif_neg hs0] at hu; cases hu
              have hb := hrayInt_bounds r _
                (iso ⟨s.val - 1,
                Nat.lt_of_lt_of_le (Nat.pred_lt hs0) (Nat.le_of_lt_succ s.isLt)⟩).prop
              rw [if_neg hpos] at hb; exact hb.1
            · rw [if_neg hj5, dif_neg hs0] at hu; cases hu
              have hb := hrayInt_bounds r _
                (iso ⟨s.val - 1,
                Nat.lt_of_lt_of_le (Nat.pred_lt hs0) (Nat.le_of_lt_succ s.isLt)⟩).prop
              rw [if_neg hpos] at hb; exact hb.1
      hlo := fun e u hu => by
        set p := feq e; dsimp only [rlo] at hu
        by_cases hpos : (0 : ℝ) < (rot * rdir n p.1.val.1 p.1.val.2).re
        · rw [if_pos hpos] at hu
          by_cases hs0 : p.2.val = 0
          · rw [dif_pos hs0] at hu; cases hu; exact hmem_on_line p.1 _ (Or.inl rfl)
          · rw [dif_neg hs0] at hu; cases hu
            exact hmem_on_line p.1 _ (Or.inr (Or.inr ((rayInt p.1).orderIsoOfFin rfl _).prop))
        · rw [if_neg hpos] at hu
          by_cases hj5 : 12 * p.1.val.2.val = 5 * n
          · rw [if_pos hj5] at hu
            by_cases hs0 : p.2.val = 0
            · rw [dif_pos hs0] at hu; cases hu
              exact hmem_on_line p.1 _ (Or.inr (Or.inl ⟨hj5, rfl⟩))
            · rw [dif_neg hs0] at hu; cases hu
              exact hmem_on_line p.1 _
                (Or.inr (Or.inr ((rayInt p.1).orderIsoOfFin rfl _).prop))
          · rw [if_neg hj5] at hu
            by_cases hs0 : p.2.val = 0
            · rw [dif_pos hs0] at hu; cases hu
            · rw [dif_neg hs0] at hu; cases hu
              exact hmem_on_line p.1 _
                (Or.inr (Or.inr ((rayInt p.1).orderIsoOfFin rfl _).prop))
      hhi := fun e v hv => by
        set p := feq e; let r := p.1; let s := p.2; dsimp only [rhi] at hv
        split_ifs at hv with hpos hsm hj5 hsm' <;> cases hv
        · exact hmem_on_line r _ (Or.inr (Or.inr ((rayInt r).orderIsoOfFin rfl _).prop))
        · exact hmem_on_line r _ (Or.inr (Or.inl ⟨hj5, rfl⟩))
        · exact hmem_on_line r _ (Or.inr (Or.inr ((rayInt r).orderIsoOfFin rfl _).prop))
        · exact hmem_on_line r _ (Or.inl rfl)
      hdisj := fun e₁ e₂ hne x ha₁ ha₂ heq => by
        have hfe : feq e₁ ≠ feq e₂ := fun h => hne (feq.injective h)
        rcases h1e : feq e₁ with ⟨r₁, s₁⟩
        rcases h2e : feq e₂ with ⟨r₂, s₂⟩
        rw [h1e] at ha₁ heq hfe; rw [h2e] at ha₂ heq hfe; dsimp only at ha₁ ha₂ heq
        by_cases hr : r₁ = r₂
        · subst hr
          have hs : s₁ ≠ s₂ := fun h => hfe (congrArg (Sigma.mk r₁) h)
          let iso := (rayInt r₁).orderIsoOfFin rfl
          have hlt_false : ∀ a b : Fin ((rayInt r₁).card + 1), a.val < b.val →
              (∀ v, rhi r₁ a = some v → x < (vpt v).re) →
              (∀ u, rlo r₁ b = some u → (vpt u).re < x) → False := fun a b hab h1 h2 => by
            have ham : a.val < (rayInt r₁).card := by omega
            have hb0 : b.val ≠ 0 := by omega
            have hbm : b.val - 1 < (rayInt r₁).card := by omega
            have u1 : x < (vpt (iso ⟨a.val, ham⟩).val).re := h1 _ (by
              dsimp only [rhi]
              by_cases gp : (0 : ℝ) < (rot * rdir n r₁.val.1 r₁.val.2).re
              · rw [if_pos gp, dif_pos ham]
              · rw [if_neg gp, dif_pos ham])
            have u2 : (vpt (iso ⟨b.val - 1, hbm⟩).val).re < x := h2 _ (by
              dsimp only [rlo]
              by_cases gp : (0 : ℝ) < (rot * rdir n r₁.val.1 r₁.val.2).re
              · rw [if_pos gp, dif_neg hb0]
              · rw [if_neg gp]
                by_cases g5 : 12 * r₁.val.2.val = 5 * n
                · rw [if_pos g5, dif_neg hb0]
                · rw [if_neg g5, dif_neg hb0])
            have u3 : (vpt (iso ⟨a.val, ham⟩).val).re ≤ (vpt (iso ⟨b.val - 1, hbm⟩).val).re :=
              hvx.monotone (iso.monotone (Fin.mk_le_mk.mpr (by omega)))
            linarith
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hs) with h | h
          · exact hlt_false s₁ s₂ h ha₁.2 ha₂.1
          · exact hlt_false s₂ s₁ h ha₂.2 ha₁.1
        · let w : ℂ := ⟨x, rsl r₁ * x + ric r₁⟩
          obtain ⟨ht1, h51, hav1⟩ := hpiece_x r₁ s₁ x ha₁
          obtain ⟨ht2, h52, _⟩ := hpiece_x r₂ s₂ x ha₂
          have hw1 := hline_param r₁ w rfl
          have hw2 := hline_param r₂ w heq.symm
          let z : ℂ := rot⁻¹ * w
          have hz1 : z ∈ openRay n r₁.val.1 r₁.val.2 :=
            ⟨_, ht1, h51, by dsimp only [z]; rw [hw1, inv_mul_cancel_left₀ hrot_ne]⟩
          have hz2 : z ∈ openRay n r₂.val.1 r₂.val.2 :=
            ⟨_, ht2, h52, by dsimp only [z]; rw [hw2, inv_mul_cancel_left₀ hrot_ne]⟩
          have hzI : z ∈ IntSet := hinter_in_IntSet r₁ r₂ hr z hz1 hz2
          let k : Fin K := veq.symm ⟨z, Finset.mem_union_right _ hzI⟩
          have hk_mem : k ∈ rayInt r₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [k, hzI, hz1]⟩
          have hkre : (vpt k).re = x := by
            dsimp only [vpt, k]; simp [z, mul_inv_cancel_left₀ hrot_ne, w]
          exact hav1 k hk_mem hkre
      havoid := fun e k ha heq => by
        rcases he : feq e with ⟨r, s⟩
        rw [he] at ha heq; dsimp only at ha heq
        obtain ⟨ht, h5, hav⟩ := hpiece_x r s (vpt k).re ha
        have hw := hline_param r (vpt k) heq
        have hz : (veq k).val ∈ openRay n r.val.1 r.val.2 :=
          ⟨_, ht, h5, mul_left_cancel₀ hrot_ne hw⟩
        rcases Finset.mem_union.mp (veq k).prop with hv | hi
        · rcases Finset.mem_image.mp hv with ⟨i, _, hvi⟩
          exact vtx_notMem_openRay hn0 i r.val.1 r.val.2 (Finset.mem_filter.mp r.prop).2
            (hvi.symm ▸ hz)
        · exact hav k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hz⟩) rfl
      hout := fun k => by
        rcases Finset.mem_union.mp (veq k).prop with hv | hi
        · rcases Finset.mem_image.mp hv with ⟨i, _, hvi⟩
          have hk_eq : k = vtxIdx i := veq.injective (Subtype.ext (hvi.symm.trans (hvtxIdx i).symm))
          subst hk_eq
          have hj_ex := exists_pos_ray_re hn i (hrot_dir (i, ⟨0, hn0⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [isKept]; omega⟩))
          obtain ⟨j, hjpos⟩ := hj_ex
          by_cases hk : isKept n j
          · let r : ↥KeptRays := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
            refine ⟨feq.symm ⟨r, 0⟩, ?_⟩
            rw [Equiv.apply_symm_apply]; dsimp only [rlo]
            have hz0 : (0 : Fin ((rayInt r).card + 1)).val = 0 := rfl
            rw [if_pos hjpos, dif_pos hz0]
          · have hj7 : 12 * j.val = 7 * n := not_not.mp hk
            have h12 : 12 ∣ n := Nat.Coprime.dvd_of_dvd_mul_left
              (by norm_num : Nat.Coprime 12 7) ⟨j.val, hj7.symm⟩
            let j5 : Fin n := ⟨5 * (n / 12), by omega⟩
            have hj5 : 12 * j5.val = 5 * n := by dsimp only [j5]; omega
            have hi21 : (i + 2) + 1 = i := by fin_cases i <;> rfl
            have h2ne : i ≠ i + 2 := by fin_cases i <;> simp
            have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
            have hvi := (vtx_hit_iff hn0 (i + 2) i h2ne j5 hs3.le).mpr
              (Or.inl ⟨hi21.symm, hj5, rfl⟩)
            have hvi2 := (vtx_hit_iff hn0 i (i + 2) h2ne.symm j hs3.le).mpr
              (Or.inr ⟨rfl, hj7, rfl⟩)
            have hopp : rdir n (i + 2) j5 = -rdir n i j :=
              mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs3.ne')
                (by linear_combination -(hvi + hvi2))
            let r : ↥KeptRays :=
              ⟨(i + 2, j5), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [isKept, j5]; omega⟩⟩
            have hneg : ¬ (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re := by
              change ¬ 0 < (rot * rdir n (i + 2) j5).re
              rw [hopp, mul_neg, Complex.neg_re]; linarith
            refine ⟨feq.symm ⟨r, 0⟩, ?_⟩
            rw [Equiv.apply_symm_apply]; dsimp only [rlo]
            have hz0 : (0 : Fin ((rayInt r).card + 1)).val = 0 := rfl
            rw [if_neg hneg, if_pos hj5, dif_pos hz0]
            exact congrArg (fun a => some (vtxIdx a)) hi21
        · rcases Finset.mem_image.mp hi with ⟨⟨i, p⟩, _, heq⟩
          have hpo := (Finset.mem_filter.mp p.prop).2
          let r : ↥KeptRays := ⟨(i, p.val.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpo.2.1⟩⟩
          have hkr : k ∈ rayInt r := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hi, heq ▸ (hcross_mem i p).1⟩
          let iso := (rayInt r).orderIsoOfFin rfl
          let q := iso.symm ⟨k, hkr⟩
          refine ⟨feq.symm ⟨r, ⟨q.val + 1, by omega⟩⟩, ?_⟩
          rw [Equiv.apply_symm_apply]; dsimp only [rlo]
          have hne0 : q.val + 1 ≠ 0 := Nat.succ_ne_zero _
          have hqk : (iso ⟨q.val + 1 - 1, q.isLt⟩).val = k :=
            congrArg Subtype.val (iso.apply_symm_apply ⟨k, hkr⟩)
          by_cases gp : (0 : ℝ) < (rot * rdir n r.val.1 r.val.2).re
          · rw [if_pos gp, dif_neg hne0]; exact congrArg some hqk
          · rw [if_neg gp]
            by_cases g5 : 12 * r.val.2.val = 5 * n
            · rw [if_pos g5, dif_neg hne0]; exact congrArg some hqk
            · rw [if_neg g5, dif_neg hne0]; exact congrArg some hqk }
  have hcarrier : G.carrier = {w : ℂ | rot⁻¹ * w ∈ trace n} := by
    rw [trace_eq_vtx_union_openRay hn0]
    ext w; constructor
    · rintro (⟨k, rfl⟩ | ⟨e, hact, hline⟩)
      · change (∃ i, rot⁻¹ * G.vpt k = vtx i) ∨
          ∃ i j, isKept n j ∧ rot⁻¹ * G.vpt k ∈ openRay n i j
        have hmem : rot⁻¹ * G.vpt k = (veq k).val := inv_mul_cancel_left₀ hrot_ne _
        rw [hmem]
        rcases Finset.mem_union.mp (veq k).prop with hv | hi
        · rcases Finset.mem_image.mp hv with ⟨i, _, hvi⟩; exact Or.inl ⟨i, hvi.symm⟩
        · rcases Finset.mem_image.mp hi with ⟨⟨i, p⟩, _, heq⟩
          exact Or.inr ⟨i, p.val.1, (Finset.mem_filter.mp p.prop).2.2.1,
            heq ▸ (hcross_mem i p).1⟩
      · rcases he : feq e with ⟨r, s⟩
        dsimp only [SweepGraph.active, G] at hact hline
        rw [he] at hact hline; dsimp only at hact hline
        obtain ⟨ht, h5, _⟩ := hpiece_x r s w.re hact
        have hw := hline_param r w hline.symm
        refine Or.inr ⟨r.val.1, r.val.2, (Finset.mem_filter.mp r.prop).2, _, ht, h5,
          (congrArg (rot⁻¹ * ·) hw).trans (inv_mul_cancel_left₀ hrot_ne _)⟩
    · rintro (⟨i, hvi⟩ | ⟨i, j, hk, hz⟩)
      · left; refine ⟨vtxIdx i, ?_⟩
        dsimp only [G, vpt]; rw [hvtxIdx, ← hvi, mul_inv_cancel_left₀ hrot_ne]
      · by_cases hzI : rot⁻¹ * w ∈ IntSet
        · left; let k := veq.symm ⟨rot⁻¹ * w, Finset.mem_union_right _ hzI⟩
          refine ⟨k, ?_⟩; dsimp only [G, vpt, k]; simp [mul_inv_cancel_left₀ hrot_ne]
        · right
          let r : ↥KeptRays := ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
          let iso := (rayInt r).orderIsoOfFin rfl
          have hw_line : rsl r * w.re + ric r = w.im := by
            rcases hz with ⟨t, _, _, heq⟩
            have hrl := hray_line r t
            rwa [show rot * (vtx i + (t : ℂ) * rdir n i j) = w by
              rw [← heq, mul_inv_cancel_left₀ hrot_ne]] at hrl
          obtain ⟨s, hbel_lo, hbel_hi⟩ := locate_sorted_slot
            (fun q => (vpt (iso q).val).re) (fun _ _ h => hvx (iso.strictMono h)) w.re
            (fun q heq_re => by
              have hk_line := hmem_on_line r (iso q).val (Or.inr (Or.inr (iso q).prop))
              have hwk : w = vpt (iso q).val :=
                Complex.ext heq_re.symm (by rw [← hw_line, ← hk_line, heq_re])
              have hzk : rot⁻¹ * w = (veq (iso q).val).val := by
                rw [hwk]; exact inv_mul_cancel_left₀ hrot_ne _
              exact hzI (hzk ▸ (Finset.mem_filter.mp (iso q).prop).2.1))
          rcases hz with ⟨t, ht, h5, heq_z⟩
          have hw_re : w.re = (vpt (vtxIdx i)).re + t * (rot * rdir n i j).re := by
            have hweq : w = rot * (vtx i + (t : ℂ) * rdir n i j) := by
              rw [← heq_z, mul_inv_cancel_left₀ hrot_ne]
            dsimp only [vpt]; rw [hweq, hvtxIdx]; exact rot_ray_re rot _ _ t
          have hv1_re : 12 * j.val = 5 * n →
              (vpt (vtxIdx (i + 1))).re =
                (vpt (vtxIdx i)).re + Real.sqrt 3 * (rot * rdir n i j).re := fun hj5 => by
            dsimp only [vpt]; rw [hvtxIdx, hvtxIdx]; exact vtx_five_re hn0 rot i j hj5
          refine ⟨feq.symm ⟨r, s⟩, ?_, by
            dsimp only [G]; rw [Equiv.apply_symm_apply]; exact hw_line.symm⟩
          have hact_goal : (∀ u, rlo r s = some u → (vpt u).re < w.re) ∧
              (∀ v, rhi r s = some v → w.re < (vpt v).re) :=
            slot_endpoint_bounds (fun k => (vpt k).re) (fun q => (iso q).val)
            (vtxIdx i) (vtxIdx (i + 1)) (rot * rdir n i j).re w.re t (Real.sqrt 3)
            (hrot_dir r.val r.prop) ht hw_re (12 * j.val = 5 * n) h5 hv1_re s hbel_lo hbel_hi
          dsimp only [SweepGraph.active, G]; rw [Equiv.apply_symm_apply]; exact hact_goal
  have hcc := compl_rot_natCard (trace n) G.carrier rot hrot_ne hcarrier
  dsimp only [regionCount]
  rw [hcc, G.natCard_components]
  dsimp only [G, K]
  rw [hF_eq, hVfin_card, hkept_card]
  rw [← hPc, ← hTc, ← hInt3_card]
  split_ifs <;> omega

private lemma pairOk_iff_lin {n : ℕ} (x y : Fin n) :
    pairOk n x y ↔
      (12 * x.val < 4 * n ∧ 7 * n < 12 * y.val ∧ 12 * y.val < 12 * x.val + 8 * n) ∨
      (4 * n ≤ 12 * x.val ∧ 12 * x.val < 5 * n ∧ 12 * y.val ≠ 7 * n ∧
        (7 * n < 12 * y.val ∨ 12 * y.val < 12 * x.val - 4 * n)) ∨
      (5 * n < 12 * x.val ∧ 12 * x.val < 7 * n ∧
        12 * x.val < 12 * y.val + 4 * n ∧ 12 * y.val < 7 * n) ∨
      (7 * n < 12 * x.val ∧ 12 * x.val < 11 * n ∧ 12 * y.val ≠ 5 * n ∧
        12 * x.val < 12 * y.val + 4 * n ∧ 12 * y.val < 7 * n) ∨
      (11 * n < 12 * x.val ∧ 7 * n < 12 * y.val ∧ 12 * y.val < 12 * x.val - 4 * n) := by
  have hx := x.isLt; have hy := y.isLt
  unfold pairOk
  constructor
  · rintro ⟨a1, a2, a3, h⟩
    by_cases e5 : 12 * y.val = 5 * n
    · rw [if_pos e5] at h; exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2, by omega, by omega⟩))
    · rw [if_neg e5] at h
      by_cases g0 : 12 * x.val < 5 * n
      · rw [if_pos g0] at h
        by_cases g1 : 12 * y.val < 7 * n
        · rw [if_pos g1] at h
          exact Or.inr (Or.inl ⟨by omega, g0, a3, Or.inr (by omega)⟩)
        · rw [if_neg g1] at h
          by_cases g4 : 12 * x.val < 4 * n
          · exact Or.inl ⟨g4, by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨by omega, g0, a3, Or.inl (by omega)⟩)
      · rw [if_neg g0] at h
        by_cases g1 : 12 * y.val < 7 * n
        · rw [if_pos g1] at h
          by_cases g7 : 12 * x.val < 7 * n
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, g7, by omega, g1⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, e5, by omega, g1⟩)))
        · rw [if_neg g1] at h
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
  · rintro (h | h | h | h | h)
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; omega
    · refine ⟨by omega, by omega, h.2.2.1, ?_⟩
      rw [if_neg (by omega), if_pos h.2.1]
      rcases h.2.2.2 with u | u
      · rw [if_neg (by omega)]; omega
      · rw [if_pos (by omega)]; omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      by_cases e5 : 12 * y.val = 5 * n
      · rw [if_pos e5]; exact ⟨h.1, h.2.1⟩
      · rw [if_neg e5, if_neg (by omega), if_pos h.2.2.2]; omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [if_neg h.2.2.1, if_neg (by omega), if_pos h.2.2.2.2]; omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private lemma pairOk_row_card {n : ℕ} (hn : 2 ≤ n) (j₀ : Fin n)
    (S : Finset (Fin n)) (hS : ∀ j₁, j₁ ∈ S ↔ pairOk n j₀ j₁) :
    S.card =
    if 12 * j₀.val < 5 * n then j₀.val + (8 * n - 1) / 12 - 7 * n / 12
    else if 5 * n < 12 * j₀.val ∧ 12 * j₀.val < 11 * n ∧ 12 * j₀.val ≠ 7 * n then
      (7 * n - 1) / 12 + (4 * n - 1) / 12 + 1 - j₀.val -
        (if 12 ∣ n ∧ 7 * n < 12 * j₀.val ∧ 12 * j₀.val < 9 * n then 1 else 0)
    else if 11 * n < 12 * j₀.val then j₀.val - 4 * n / 12 - 1 - 7 * n / 12
    else 0 := by
  classical
  have eS : S = {j₁ ∈ (Finset.univ : Finset (Fin n)) | pairOk n j₀ j₁} :=
    Finset.ext_iff.mpr fun j₁ => (hS j₁).trans
      ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
       fun h => (Finset.mem_filter.mp h).2⟩
  subst eS
  have hIoo_card : ∀ lo hi : ℕ, hi ≤ n →
      ({j₁ ∈ (Finset.univ : Finset (Fin n)) | lo ≤ j₁.val ∧ j₁.val < hi}).card = hi - lo := by
    intro lo hi hhi
    by_cases hlt : lo < hi
    · refine (Finset.card_bij (fun j _ => j.val - lo)
        (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun a ha b hb h => by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega))
        (fun d hd => by
          have hld := Finset.mem_range.mp hd
          exact ⟨⟨lo + d, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩)).trans
        (Finset.card_range _)
    · rw [show hi - lo = 0 by omega, Finset.card_eq_zero]
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
  have hj0 := j₀.isLt
  by_cases c1 : 12 * j₀.val < 5 * n
  · rw [if_pos c1]
    by_cases c1a : 12 * j₀.val < 4 * n
    · have heq : ({j₁ ∈ (Finset.univ : Finset (Fin n)) | pairOk n j₀ j₁}) =
          {j₁ ∈ (Finset.univ : Finset (Fin n)) |
            7 * n / 12 + 1 ≤ j₁.val ∧ j₁.val < j₀.val + (8 * n - 1) / 12 + 1} := by
        ext j₁; have := j₁.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairOk_iff_lin]
        omega
      have hhi : j₀.val + (8 * n - 1) / 12 + 1 ≤ n := by omega
      rw [heq, hIoo_card _ _ hhi]; omega
    · let S1 : Finset (Fin n) := {j₁ ∈ Finset.univ | 7 * n / 12 + 1 ≤ j₁.val ∧ j₁.val < n}
      let S2 : Finset (Fin n) := {j₁ ∈ Finset.univ | 0 ≤ j₁.val ∧ j₁.val < j₀.val - 4 * n / 12}
      have hd : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun j _ _ _ => by omega
      have heq : ({j₁ ∈ (Finset.univ : Finset (Fin n)) | pairOk n j₀ j₁}) = S1 ∪ S2 := by
        ext j₁; have := j₁.isLt
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [pairOk_iff_lin]
        have hsub_iff : 12 * j₁.val < 12 * j₀.val - 4 * n ↔ j₁.val < j₀.val - 4 * n / 12 := by
          omega
        omega
      rw [heq, Finset.card_union_of_disjoint hd, hIoo_card _ _ le_rfl, hIoo_card _ _ (by omega)]
      omega
  · rw [if_neg c1]
    by_cases c2 : 5 * n < 12 * j₀.val ∧ 12 * j₀.val < 11 * n ∧ 12 * j₀.val ≠ 7 * n
    · rw [if_pos c2]
      let lo : ℕ := j₀.val - (4 * n - 1) / 12
      let hi : ℕ := (7 * n - 1) / 12 + 1
      by_cases c2s : 12 ∣ n ∧ 7 * n < 12 * j₀.val ∧ 12 * j₀.val < 9 * n
      · rw [if_pos c2s]
        have h12' := c2s.1
        let j5 : Fin n := ⟨5 * (n / 12), by omega⟩
        have heq : ({j₁ ∈ (Finset.univ : Finset (Fin n)) | pairOk n j₀ j₁}) =
            ({j₁ ∈ Finset.univ | lo ≤ j₁.val ∧ j₁.val < hi} : Finset (Fin n)).erase j5 := by
          ext j₁; have := j₁.isLt
          simp only [lo, hi, j5, Finset.mem_erase, Finset.mem_filter,
            Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
          rw [pairOk_iff_lin]; omega
        have hm5 : j5 ∈ ({j₁ ∈ Finset.univ | lo ≤ j₁.val ∧ j₁.val < hi} : Finset (Fin n)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [lo, hi, j5]; omega⟩
        rw [heq, Finset.card_erase_of_mem hm5, hIoo_card lo hi (by dsimp only [hi]; omega)]
        dsimp only [lo, hi]; omega
      · rw [if_neg c2s]
        have heq : ({j₁ ∈ (Finset.univ : Finset (Fin n)) | pairOk n j₀ j₁}) =
            {j₁ ∈ (Finset.univ : Finset (Fin n)) | lo ≤ j₁.val ∧ j₁.val < hi} := by
          ext j₁; have := j₁.isLt
          simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and, pairOk_iff_lin]
          omega
        rw [heq, hIoo_card lo hi (by dsimp only [hi]; omega)]; dsimp only [lo, hi]; omega
    · rw [if_neg c2]
      by_cases c3 : 11 * n < 12 * j₀.val
      · rw [if_pos c3]
        let lo : ℕ := 7 * n / 12 + 1
        let hi : ℕ := j₀.val - 4 * n / 12
        have heq : ({j₁ ∈ (Finset.univ : Finset (Fin n)) | pairOk n j₀ j₁}) =
            {j₁ ∈ (Finset.univ : Finset (Fin n)) | lo ≤ j₁.val ∧ j₁.val < hi} := by
          ext j₁; have := j₁.isLt
          simp only [lo, hi, Finset.mem_filter, Finset.mem_univ, true_and, pairOk_iff_lin]
          omega
        rw [heq, hIoo_card lo hi (by dsimp only [hi]; omega)]; dsimp only [lo, hi]; omega
      · rw [if_neg c3, Finset.card_eq_zero]
        ext j₁; have := j₁.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, pairOk_iff_lin]
        omega

private lemma d12_sub1 (k q r : ℕ) (hk : 0 < k) (hr : 0 < r) :
    (k * (12 * q + r) - 1) / 12 = k * q + (k * r - 1) / 12 := by
  have h1 : 1 ≤ k * r := Nat.mul_pos hk hr
  rw [mul_add, Nat.add_sub_assoc h1, show k * (12 * q) + (k * r - 1) =
    (k * r - 1) + 12 * (k * q) by ring, Nat.add_mul_div_left _ _ (by norm_num), add_comm]

private lemma d12_mul (k q r : ℕ) : k * (12 * q + r) / 12 = k * q + k * r / 12 := by
  rw [mul_add, show k * (12 * q) + k * r = k * r + 12 * (k * q) by ring,
    Nat.add_mul_div_left _ _ (by norm_num), add_comm]

private lemma pair_non12_row (q r a0 b0 c0 cv0 dv0 kv0 : ℕ)
    (h1 : (5 * r - 1) / 12 + 1 = a0) (h2 : 5 * r / 12 + 1 = b0)
    (h3 : (11 * r - 1) / 12 + 1 = c0) (h4 : 11 * r / 12 + 1 = r)
    (h5 : (8 * r - 1) / 12 = 7 * r / 12 + cv0)
    (h6 : (7 * r - 1) / 12 + (4 * r - 1) / 12 + 1 = dv0)
    (h7 : 4 * r / 12 + 1 + 7 * r / 12 = kv0)
    (hr0 : 0 < r) (hke : kv0 ≤ r) (hbc : b0 ≤ c0) (hbd : b0 + c0 ≤ 2 * dv0 + 1) :
    ((2 * (((5 * (12 * q + r) - 1) / 12 + 1) * (((5 * (12 * q + r) - 1) / 12 + 1) +
        2 * ((8 * (12 * q + r) - 1) / 12 - 7 * (12 * q + r) / 12) - 1)) +
      2 * ((((11 * (12 * q + r) - 1) / 12 + 1) - (5 * (12 * q + r) / 12 + 1)) *
        (2 * ((7 * (12 * q + r) - 1) / 12 + (4 * (12 * q + r) - 1) / 12 + 1) + 1 -
          (5 * (12 * q + r) / 12 + 1) - ((11 * (12 * q + r) - 1) / 12 + 1))) +
      2 * (((12 * q + r) - (11 * (12 * q + r) / 12 + 1)) *
        ((11 * (12 * q + r) / 12 + 1) + (12 * q + r) - 1 -
          2 * (4 * (12 * q + r) / 12 + 1 + 7 * (12 * q + r) / 12))) : ℕ) : ℤ) =
    2 * ((5 * (q : ℤ) + a0) * (5 * (q : ℤ) + a0 + 2 * ((q : ℤ) + cv0) - 1)) +
      2 * ((6 * (q : ℤ) + c0 - b0) * (6 * (q : ℤ) + 2 * dv0 + 1 - b0 - c0)) +
      2 * ((q : ℤ) * ((q : ℤ) + 2 * r - 1 - 2 * kv0)) := by
  have ha1 : 1 ≤ a0 := by omega
  have eA : (5 * (12 * q + r) - 1) / 12 + 1 = 5 * q + a0 := by
    rw [d12_sub1 5 q r (by norm_num) hr0, add_assoc, h1]
  have eB : 5 * (12 * q + r) / 12 + 1 = 5 * q + b0 := by rw [d12_mul, add_assoc, h2]
  have eC : (11 * (12 * q + r) - 1) / 12 + 1 = 11 * q + c0 := by
    rw [d12_sub1 11 q r (by norm_num) hr0, add_assoc, h3]
  have eE : 11 * (12 * q + r) / 12 + 1 = 11 * q + r := by rw [d12_mul, add_assoc, h4]
  have ec1 : (8 * (12 * q + r) - 1) / 12 - 7 * (12 * q + r) / 12 = q + cv0 := by
    rw [d12_sub1 8 q r (by norm_num) hr0, d12_mul, h5]; omega
  have eD : (7 * (12 * q + r) - 1) / 12 + (4 * (12 * q + r) - 1) / 12 + 1 = 11 * q + dv0 := by
    rw [d12_sub1 7 q r (by norm_num) hr0, d12_sub1 4 q r (by norm_num) hr0, ← h6]; ring
  have eK : 4 * (12 * q + r) / 12 + 1 + 7 * (12 * q + r) / 12 = 11 * q + kv0 := by
    rw [d12_mul, d12_mul, ← h7]; ring
  rw [eA, eB, eC, eE, ec1, eD, eK]
  clear eA eB eC eE ec1 eD eK h1 h2 h3 h4 h5 h6 h7
  have ga : 1 ≤ 5 * q + a0 + 2 * (q + cv0) := by omega
  have g1 : 5 * q + b0 ≤ 11 * q + c0 := by omega
  have g2 : 11 * q + c0 ≤ 2 * (11 * q + dv0) + 1 - (5 * q + b0) := by omega
  have g3 : 5 * q + b0 ≤ 2 * (11 * q + dv0) + 1 := by omega
  have g4 : 11 * q + r ≤ 12 * q + r := by omega
  by_cases hq0 : q = 0
  · subst hq0
    have ga' : 1 ≤ a0 + 2 * cv0 := by omega
    have g2' : c0 ≤ 2 * dv0 + 1 - b0 := by omega
    have g3' : b0 ≤ 2 * dv0 + 1 := by omega
    simp only [mul_zero, zero_add, tsub_self, Nat.cast_zero]
    zify [ga', hbc, g2', g3']; ring
  · have g5 : 2 * (11 * q + kv0) ≤ 11 * q + r + (12 * q + r) - 1 := by omega
    have g6 : 1 ≤ 11 * q + r + (12 * q + r) := by omega
    zify [ga, g1, g2, g3, g4, g5, g6]; ring

private lemma pair_non12_arith {n A B C E c1 D K3 : ℕ} (hn : 2 ≤ n) (hd12 : ¬ 12 ∣ n)
    (eA : A = (5 * n - 1) / 12 + 1) (eB : B = 5 * n / 12 + 1)
    (eC : C = (11 * n - 1) / 12 + 1) (eE : E = 11 * n / 12 + 1)
    (ec1 : c1 = (8 * n - 1) / 12 - 7 * n / 12)
    (eD : D = (7 * n - 1) / 12 + (4 * n - 1) / 12 + 1)
    (eK : K3 = 4 * n / 12 + 1 + 7 * n / 12) :
    2 * (A * (A + 2 * c1 - 1)) + 2 * ((C - B) * (2 * D + 1 - B - C)) +
      2 * ((n - E) * (E + n - 1 - 2 * K3)) =
    if n % 12 = 0 then (n - 4) ^ 2
    else if n % 12 = 6 then n ^ 2 - 2 * n
    else if n % 12 = 2 ∨ n % 12 = 4 ∨ n % 12 = 8 ∨ n % 12 = 10 then n ^ 2
    else if n % 12 = 3 ∨ n % 12 = 9 then (n - 1) ^ 2
    else if n % 12 = 1 ∨ n % 12 = 11 then n ^ 2 - 1
    else n ^ 2 + 3 := by
  subst eA eB eC eE ec1 eD eK
  obtain ⟨q, r, hr, hnq⟩ : ∃ q r : ℕ, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
      r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11) ∧ n = 12 * q + r :=
    ⟨n / 12, n % 12, by omega, by omega⟩
  have h1n : 1 ≤ n := by omega
  have h1sq : 1 ≤ n ^ 2 := by nlinarith
  have h2n : 2 * n ≤ n ^ 2 := by nlinarith
  clear hd12 hn; subst hnq
  have hmr : (12 * q + r) % 12 = r := by omega
  rw [hmr]; clear hmr
  apply (Nat.cast_inj (R := ℤ)).mp
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
      if_neg (by norm_num), if_pos (by norm_num)]
    rw [pair_non12_row q 1 1 1 1 0 1 1 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), Nat.cast_sub h1sq]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    rw [pair_non12_row q 2 1 1 2 0 2 2 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num),
      if_neg (by norm_num), if_pos (by norm_num)]
    rw [pair_non12_row q 3 2 2 3 0 2 3 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), Nat.cast_pow, Nat.cast_sub h1n]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    rw [pair_non12_row q 4 2 2 4 0 4 4 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
      if_neg (by norm_num), if_neg (by norm_num)]
    rw [pair_non12_row q 5 3 3 5 1 4 4 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    push_cast; ring
  · rw [if_neg (by norm_num), if_pos rfl]
    rw [pair_non12_row q 6 3 3 6 0 5 6 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), Nat.cast_sub h2n]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
      if_neg (by norm_num), if_neg (by norm_num)]
    rw [pair_non12_row q 7 3 3 7 0 7 7 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    rw [pair_non12_row q 8 4 4 8 1 7 7 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num),
      if_neg (by norm_num), if_pos (by norm_num)]
    rw [pair_non12_row q 9 4 4 9 0 8 9 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), Nat.cast_pow, Nat.cast_sub h1n]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by norm_num)]
    rw [pair_non12_row q 10 5 5 10 1 9 9 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    push_cast; ring
  · rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num),
      if_neg (by norm_num), if_pos (by norm_num)]
    rw [pair_non12_row q 11 5 5 11 1 10 10 rfl rfl rfl rfl rfl rfl rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), Nat.cast_sub h1sq]
    push_cast; ring

private lemma four_mul_pairCount {n : ℕ} (hn : 2 ≤ n) :
    4 * pairCount n =
      if n % 12 = 0 then (n - 4) ^ 2
      else if n % 12 = 6 then n ^ 2 - 2 * n
      else if n % 12 = 2 ∨ n % 12 = 4 ∨ n % 12 = 8 ∨ n % 12 = 10 then n ^ 2
      else if n % 12 = 3 ∨ n % 12 = 9 then (n - 1) ^ 2
      else if n % 12 = 1 ∨ n % 12 = 11 then n ^ 2 - 1
      else n ^ 2 + 3 := by
  classical
  have hrow := fun j₀ : Fin n =>
    pairOk_row_card hn j₀ {j₁ ∈ Finset.univ | pairOk n j₀ j₁} (by simp)
  let rowFn : ℕ → ℕ → ℕ := fun m x =>
    if 12 * x < 5 * m then x + (8 * m - 1) / 12 - 7 * m / 12
    else if 5 * m < 12 * x ∧ 12 * x < 11 * m ∧ 12 * x ≠ 7 * m then
      (7 * m - 1) / 12 + (4 * m - 1) / 12 + 1 - x -
        (if 12 ∣ m ∧ 7 * m < 12 * x ∧ 12 * x < 9 * m then 1 else 0)
    else if 11 * m < 12 * x then x - 4 * m / 12 - 1 - 7 * m / 12
    else 0
  have hpc_eq : pairCount n = ∑ x ∈ Finset.range n, rowFn n x := by
    dsimp only [pairCount]
    have hprod : ({p ∈ (Finset.univ : Finset (Fin n × Fin n)) | pairOk n p.1 p.2}).card =
        ∑ j₀ : Fin n, ({j₁ ∈ (Finset.univ : Finset (Fin n)) | pairOk n j₀ j₁}).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
        (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
        (fun a _ b _ h => by
          cases a; cases b; cases h; rfl)
        (fun s hs => ⟨(s.1, s.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩,
          rfl⟩)
    rw [hprod, Finset.sum_congr rfl fun j₀ _ => hrow j₀]
    exact Fin.sum_univ_eq_sum_range (rowFn n) n
  have hsum_up : ∀ k c : ℕ, 2 * ∑ x ∈ Finset.range k, (x + c) = k * (k + 2 * c - 1) := by
    intro k c; induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases m with
      | zero => simp
      | succ t =>
        have h1 : t + 1 + 2 * c - 1 = t + 2 * c := by omega
        have h2 : t + 1 + 1 + 2 * c - 1 = t + 2 * c + 1 := by omega
        rw [h1, h2]; ring
  have hsum_dn : ∀ a b D : ℕ, a ≤ b → b ≤ D + 1 →
      2 * ∑ x ∈ (Finset.Ico a b), (D - x) = (b - a) * (2 * D + 1 - a - b) := by
    intro a b D hab hbD
    have hlen : ∃ k, b = a + k := ⟨b - a, by omega⟩
    rcases hlen with ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : a + m ≤ D + 1 := by omega
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega) hm]
      zify [show a ≤ a + m by omega, show a ≤ a + m + 1 by omega,
        show a + m ≤ D by omega, show a + m ≤ 2 * D + 1 - a by omega,
        show a + m + 1 ≤ 2 * D + 1 - a by omega,
        show a ≤ 2 * D + 1 by omega]
      ring
  have hsum_sh : ∀ a b C : ℕ, a ≤ b → C ≤ a →
      2 * ∑ x ∈ Finset.Ico a b, (x - C) = (b - a) * (a + b - 1 - 2 * C) := by
    intro a b C hab hCa
    rcases (⟨b - a, by omega⟩ : ∃ k, b = a + k) with ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
      rw [add_assoc]
      cases m with
      | zero => simp; omega
      | succ t =>
        zify [hCa, show C ≤ a + (t + 1) by omega, show a ≤ a + (t + 1) by omega,
          show a ≤ a + (t + 1 + 1) by omega, show 2 * C ≤ a + (a + (t + 1)) - 1 by omega,
          show 2 * C ≤ a + (a + (t + 1 + 1)) - 1 by omega,
          show 1 ≤ a + (a + (t + 1)) by omega, show 1 ≤ a + (a + (t + 1 + 1)) by omega]
        ring
  let A : ℕ := (5 * n - 1) / 12 + 1
  let B : ℕ := 5 * n / 12 + 1
  let C : ℕ := (11 * n - 1) / 12 + 1
  let E : ℕ := 11 * n / 12 + 1
  let c1 : ℕ := (8 * n - 1) / 12 - 7 * n / 12
  let D : ℕ := (7 * n - 1) / 12 + (4 * n - 1) / 12 + 1
  let K3 : ℕ := 4 * n / 12 + 1 + 7 * n / 12
  have hord : A ≤ B ∧ B ≤ C ∧ C ≤ E ∧ E ≤ n := by dsimp only [A, B, C, E]; omega
  have hsplit : ∑ x ∈ Finset.range n, rowFn n x =
      (∑ x ∈ Finset.Ico 0 A, rowFn n x) + (∑ x ∈ Finset.Ico A B, rowFn n x) +
      (∑ x ∈ Finset.Ico B C, rowFn n x) + (∑ x ∈ Finset.Ico C E, rowFn n x) +
      (∑ x ∈ Finset.Ico E n, rowFn n x) := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le E) hord.2.2.2,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le C) hord.2.2.1,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le B) hord.2.1,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le A) hord.1]
  have hs1 : 2 * ∑ x ∈ Finset.Ico 0 A, rowFn n x = A * (A + 2 * c1 - 1) := by
    have hrc : ∀ x ∈ Finset.range A, rowFn n x = x + c1 := fun x hx => by
      have h := Finset.mem_range.mp hx; dsimp only [A] at h
      dsimp only [rowFn, c1]; rw [if_pos (by omega)]; omega
    rw [Nat.Ico_zero_eq_range, Finset.sum_congr rfl hrc]
    exact hsum_up A c1
  have hsAB : ∑ x ∈ Finset.Ico A B, rowFn n x = 0 := Finset.sum_eq_zero fun x hx => by
    have h := Finset.mem_Ico.mp hx; dsimp only [A, B] at h
    dsimp only [rowFn]; split_ifs <;> omega
  have hsCE : ∑ x ∈ Finset.Ico C E, rowFn n x = 0 := Finset.sum_eq_zero fun x hx => by
    have h := Finset.mem_Ico.mp hx; dsimp only [C, E] at h
    dsimp only [rowFn]; split_ifs <;> omega
  have hs3 : 2 * ∑ x ∈ Finset.Ico E n, rowFn n x = (n - E) * (E + n - 1 - 2 * K3) := by
    have hrc : ∀ x ∈ Finset.Ico E n, rowFn n x = x - K3 := fun x hx => by
      have := Finset.mem_Ico.mp hx; dsimp only [rowFn, K3]
      split_ifs <;> (dsimp only [E] at this; omega)
    rw [Finset.sum_congr rfl hrc]
    exact hsum_sh E n K3 hord.2.2.2 (by dsimp only [E, K3]; omega)
  rw [hpc_eq, hsplit, hsAB, hsCE, add_zero, add_zero]
  by_cases h12 : 12 ∣ n
  · let q : ℕ := n / 12
    have hnq : n = 12 * q := by dsimp only [q]; omega
    have hq1 : 1 ≤ q := by omega
    have hs2 : 2 * ∑ x ∈ Finset.Ico B C, rowFn n x =
        (C - B) * (2 * D + 1 - B - C) - 2 * (D - 7 * q) - 2 * (2 * q - 1) := by
      have hterm : ∀ x ∈ Finset.Ico B C, rowFn n x +
          (if x = 7 * q then D - 7 * q else if 7 * q < x ∧ x < 9 * q then 1 else 0) = D - x := by
        intro x hx; have := Finset.mem_Ico.mp hx
        dsimp only [rowFn, D]; split_ifs <;> (dsimp only [B, C, q] at *; omega)
      have hadd := Finset.sum_congr rfl hterm
      rw [Finset.sum_add_distrib] at hadd
      have hpen : ∑ x ∈ Finset.Ico B C,
          (if x = 7 * q then D - 7 * q else if 7 * q < x ∧ x < 9 * q then 1 else 0) =
          (D - 7 * q) + (2 * q - 1) := by
        have h7 : 7 * q ∈ Finset.Ico B C := Finset.mem_Ico.mpr (by dsimp only [B, C]; omega)
        rw [← Finset.add_sum_erase _ _ h7, if_pos rfl]
        congr 1
        have hflt : ∑ x ∈ (Finset.Ico B C).erase (7 * q),
            (if x = 7 * q then D - 7 * q else if 7 * q < x ∧ x < 9 * q then 1 else 0) =
            ∑ x ∈ Finset.Ico (7 * q + 1) (9 * q), (1 : ℕ) := by
          rw [Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1,
            ← Finset.sum_filter]
          congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]
          dsimp only [B, C]; omega
        rw [hflt, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega
      have hd := hsum_dn B C D hord.2.1 (by dsimp only [C, D]; omega)
      have htot : ∑ x ∈ Finset.Ico B C, rowFn n x + ((D - 7 * q) + (2 * q - 1)) =
          ∑ x ∈ Finset.Ico B C, (D - x) := by rwa [← hpen]
      omega
    have hvals : A = 5 * q ∧ B = 5 * q + 1 ∧ C = 11 * q ∧ E = 11 * q + 1 ∧
        c1 = q - 1 ∧ D = 11 * q - 1 ∧ K3 = 11 * q + 1 := by
      dsimp only [A, B, C, E, c1, D, K3]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    rcases hvals with ⟨eA, eB, eC, eE, ec1, eD, eK⟩
    rw [if_pos (show n % 12 = 0 by omega)]
    have h4 : 4 * ((∑ x ∈ Finset.Ico 0 A, rowFn n x) + (∑ x ∈ Finset.Ico B C, rowFn n x) +
        (∑ x ∈ Finset.Ico E n, rowFn n x)) =
        2 * (2 * ∑ x ∈ Finset.Ico 0 A, rowFn n x) +
        2 * (2 * ∑ x ∈ Finset.Ico B C, rowFn n x) +
        2 * (2 * ∑ x ∈ Finset.Ico E n, rowFn n x) := by ring
    have hd12 : 12 ∣ n := by omega
    rw [h4, hs1, hs2, hs3, eA, eB, eC, eE, ec1, eD, eK, hnq]
    by_cases hq_one : q = 1
    · rw [hq_one]; rfl
    · rw [show 5 * q + 2 * (q - 1) - 1 = 7 * q - 3 by omega,
          show 11 * q - (5 * q + 1) = 6 * q - 1 by omega,
          show 2 * (11 * q - 1) + 1 - (5 * q + 1) - 11 * q = 6 * q - 2 by omega,
          show 11 * q - 1 - 7 * q = 4 * q - 1 by omega,
          show 12 * q - (11 * q + 1) = q - 1 by omega,
          show 11 * q + 1 + 12 * q - 1 - 2 * (11 * q + 1) = q - 2 by omega]
      have hsub2 : 2 * (4 * q - 1) + 2 * (2 * q - 1) ≤ (6 * q - 1) * (6 * q - 2) := by
        obtain ⟨t, ht⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
        rw [ht]
        rw [show 4 * (t + 2) - 1 = 4 * t + 7 by omega,
            show 2 * (t + 2) - 1 = 2 * t + 3 by omega,
            show 6 * (t + 2) - 1 = 6 * t + 11 by omega,
            show 6 * (t + 2) - 2 = 6 * t + 10 by omega]; nlinarith
      refine (Nat.cast_inj (R := ℤ)).mp ?_
      zify [show 3 ≤ 7 * q by omega, show 1 ≤ 6 * q by omega, show 2 ≤ 6 * q by omega,
            show 1 ≤ 4 * q by omega, show 1 ≤ 2 * q by omega, hq1,
            show 2 ≤ q by omega, show 4 ≤ 12 * q by omega, hsub2,
            show 2 * (4 * q - 1) ≤ (6 * q - 1) * (6 * q - 2) by omega,
            show 2 * (2 * q - 1) ≤ (6 * q - 1) * (6 * q - 2) - 2 * (4 * q - 1) by omega]
      ring
  · have hs2 : 2 * ∑ x ∈ Finset.Ico B C, rowFn n x = (C - B) * (2 * D + 1 - B - C) := by
      have hrc : ∀ x ∈ Finset.Ico B C, rowFn n x = D - x := fun x hx => by
        have := Finset.mem_Ico.mp hx
        have hn7 : 12 * x ≠ 7 * n := fun h7 => h12 (Nat.Coprime.dvd_of_dvd_mul_left
          (by norm_num : Nat.Coprime 12 7) ⟨x, h7.symm⟩)
        dsimp only [rowFn, D]; rw [if_neg (by dsimp only [B] at this; omega),
          if_pos ⟨by dsimp only [B] at this; omega, by dsimp only [C] at this; omega, hn7⟩,
          if_neg (fun h => h12 h.1), Nat.sub_zero]
      rw [Finset.sum_congr rfl hrc]
      exact hsum_dn B C D hord.2.1 (by dsimp only [C, D]; omega)
    have h4 : 4 * ((∑ x ∈ Finset.Ico 0 A, rowFn n x) + (∑ x ∈ Finset.Ico B C, rowFn n x) +
        (∑ x ∈ Finset.Ico E n, rowFn n x)) =
        2 * (2 * ∑ x ∈ Finset.Ico 0 A, rowFn n x) +
        2 * (2 * ∑ x ∈ Finset.Ico B C, rowFn n x) +
        2 * (2 * ∑ x ∈ Finset.Ico E n, rowFn n x) := by ring
    rw [h4, hs1, hs2, hs3]
    let q : ℕ := n / 12
    let r : ℕ := n % 12
    have hnq : n = 12 * q + r := by dsimp only [q, r]; omega
    exact pair_non12_arith hn h12 rfl rfl rfl rfl rfl rfl rfl

private def isA1At (n : ℕ) (j : Fin 3 → Fin n) (a : Fin 3) : Prop :=
  2 * psiOf n j a % n = 0 ∧ (psiOf n j (a + 1) + psiOf n j (a + 2)) % n = 0

private def isA1 (n : ℕ) (j : Fin 3 → Fin n) : Prop := ∃ a : Fin 3, isA1At n j a

private def isA2At (n : ℕ) (j : Fin 3 → Fin n) (a : Fin 3) : Prop :=
  2 * psiOf n j a % n = 0 ∧ 2 * ((psiOf n j (a + 1) + n - psiOf n j (a + 2)) % n) = n

private def isA2 (n : ℕ) (j : Fin 3 → Fin n) : Prop :=
  (∃ a : Fin 3, isA2At n j a) ∧ ¬ isA1 n j

private def isB1 (n : ℕ) (j : Fin 3 → Fin n) : Prop :=
  3 ∣ n ∧
    ((psiOf n j 1 = (psiOf n j 0 + n / 3) % n ∧ psiOf n j 2 = (psiOf n j 0 + 2 * (n / 3)) % n) ∨
     (psiOf n j 1 = (psiOf n j 0 + 2 * (n / 3)) % n ∧ psiOf n j 2 = (psiOf n j 0 + n / 3) % n)) ∧
    ¬ isA1 n j

private def isC (n : ℕ) (j : Fin 3 → Fin n) : Prop :=
  60 ∣ n ∧ ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    (((psiOf n j a = 3 * (n / 60) ∨ psiOf n j a = 27 * (n / 60)) ∧
      (psiOf n j b = 39 * (n / 60) ∨ psiOf n j b = 51 * (n / 60)) ∧
      (psiOf n j c = 5 * (n / 60) ∨ psiOf n j c = 25 * (n / 60))) ∨
     ((psiOf n j a = 33 * (n / 60) ∨ psiOf n j a = 57 * (n / 60)) ∧
      (psiOf n j b = 9 * (n / 60) ∨ psiOf n j b = 21 * (n / 60)) ∧
      (psiOf n j c = 35 * (n / 60) ∨ psiOf n j c = 55 * (n / 60))))

private lemma pairOk_simple {n : ℕ} {j₀ j₁ : Fin n} (h0 : pairOk n j₀ j₁)
    (_h15 : 12 * j₁.val ≠ 5 * n) :
    12 * j₀.val ≠ 5 * n ∧ 12 * j₀.val ≠ 7 * n ∧ 12 * j₁.val ≠ 7 * n ∧
      ((12 * j₀.val < 4 * n ∧ 7 * n < 12 * j₁.val ∧ 12 * j₁.val < 12 * j₀.val + 8 * n) ∨
       (4 * n ≤ 12 * j₀.val ∧ 12 * j₀.val < 5 * n ∧
         (7 * n < 12 * j₁.val ∨ 12 * j₁.val < 12 * j₀.val - 4 * n)) ∨
       (5 * n < 12 * j₀.val ∧ 12 * j₀.val < 11 * n ∧
         12 * j₀.val < 12 * j₁.val + 4 * n ∧ 12 * j₁.val < 7 * n) ∨
       (11 * n < 12 * j₀.val ∧ 7 * n < 12 * j₁.val ∧ 12 * j₁.val < 12 * j₀.val - 4 * n)) := by
  have := j₀.isLt; have := j₁.isLt
  have hlin := (pairOk_iff_lin j₀ j₁).mp h0
  exact ⟨h0.1, h0.2.1, h0.2.2.1, by omega⟩

private lemma tripleOk_bounds {n : ℕ} {j : Fin 3 → Fin n} (ht : tripleOk n j) :
    ∀ k : Fin 3, 12 * (j k).val ≠ 5 * n ∧ 12 * (j k).val ≠ 7 * n ∧
      ((12 * (j k).val < 4 * n ∧ 7 * n < 12 * (j (k + 1)).val ∧
          12 * (j (k + 1)).val < 12 * (j k).val + 8 * n) ∨
       (4 * n ≤ 12 * (j k).val ∧ 12 * (j k).val < 5 * n ∧
         (7 * n < 12 * (j (k + 1)).val ∨ 12 * (j (k + 1)).val < 12 * (j k).val - 4 * n)) ∨
       (5 * n < 12 * (j k).val ∧ 12 * (j k).val < 11 * n ∧
         12 * (j k).val < 12 * (j (k + 1)).val + 4 * n ∧ 12 * (j (k + 1)).val < 7 * n) ∨
       (11 * n < 12 * (j k).val ∧ 7 * n < 12 * (j (k + 1)).val ∧
         12 * (j (k + 1)).val < 12 * (j k).val - 4 * n)) := by
  intro k
  fin_cases k
  · exact (fun h => ⟨h.1, h.2.1, h.2.2.2⟩) (pairOk_simple ht.1 ht.2.1.1)
  · exact (fun h => ⟨h.1, h.2.1, h.2.2.2⟩) (pairOk_simple ht.2.1 ht.2.2.1)
  · exact (fun h => ⟨h.1, h.2.1, h.2.2.2⟩) (pairOk_simple ht.2.2 ht.1.1)

private def cycJ {n : ℕ} (t : Fin 3) (j : Fin 3 → Fin n) : Fin 3 → Fin n := fun k => j (k + t)

private lemma tripleOk_cyc {n : ℕ} (t : Fin 3) (j : Fin 3 → Fin n) :
    tripleOk n (cycJ t j) ↔ tripleOk n j := by
  fin_cases t
  · exact Iff.rfl
  · exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨a, b, c⟩ => ⟨b, c, a⟩⟩
  · exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨a, b, c⟩ => ⟨c, a, b⟩⟩

private lemma psiOf_cyc {n : ℕ} (t : Fin 3) (j : Fin 3 → Fin n) (k : Fin 3) :
    psiOf n (cycJ t j) k = psiOf n j (k + t) := by
  change ((j (k + 1 + t)).val + (j (k + 2 + t)).val + n - (j (k + t)).val) % n = _
  rw [show k + 1 + t = k + t + 1 by abel, show k + 2 + t = k + t + 2 by abel]; rfl

private lemma psi_val {n x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    (y + z + n - x) % n =
      if y + z < x then y + z + n - x
      else if y + z < x + n then y + z - x
      else y + z - x - n := by
  have h := mod_lt4 (m := n) (x := y + z + n - x) (by omega)
  rw [h]; split_ifs <;> omega

private def pbLin (n x y : ℕ) : Prop :=
  (12 * x < 4 * n ∧ 7 * n < 12 * y ∧ 12 * y < 12 * x + 8 * n) ∨
  (4 * n ≤ 12 * x ∧ 12 * x < 5 * n ∧ (7 * n < 12 * y ∨ 12 * y < 12 * x - 4 * n)) ∨
  (5 * n < 12 * x ∧ 12 * x < 11 * n ∧ 12 * x ≠ 7 * n ∧ 12 * y ≠ 5 * n ∧
    12 * x < 12 * y + 4 * n ∧ 12 * y < 7 * n) ∨
  (11 * n < 12 * x ∧ 7 * n < 12 * y ∧ 12 * y < 12 * x - 4 * n)

private lemma tripleOk_no_b2 {n : ℕ} (hn : 2 ≤ n) : ∀ (x y z qa qb qc : ℕ), 6 ∣ n →
    x < n → y < n → z < n → qa < n → qb < n → qc < n →
    (qa + x = y + z + n ∨ qa + x = y + z ∨ qa + x + n = y + z) →
    (qb + y = z + x + n ∨ qb + y = z + x ∨ qb + y + n = z + x) →
    (qc + z = x + y + n ∨ qc + z = x + y ∨ qc + z + n = x + y) →
    ((qb = (qa + n / 3) % n ∧ qc = (n / 2 + n - qa + n / 3) % n) ∨
     (qb = (qa + 2 * (n / 3)) % n ∧ qc = (n / 2 + n - qa + 2 * (n / 3)) % n)) →
    (pbLin n x y ∧ pbLin n y z ∧ pbLin n z x) ∨
      (pbLin n y x ∧ pbLin n x z ∧ pbLin n z y) → False := by
  intro x y z qa qb qc h6 hx hy hz hqa hqb hqc ea eb ec hrel hpb
  have hxy : (12 * y = 5 * n ∨ 12 * y = 11 * n) ∧
      (12 * x = (12 * y + 2 * n) % (12 * n) ∨ 12 * x = (12 * y + 8 * n) % (12 * n)) ∨
      (12 * y = n ∨ 12 * y = 7 * n) ∧
      (12 * x = (12 * y + 4 * n) % (12 * n) ∨ 12 * x = (12 * y + 10 * n) % (12 * n)) := by
    rcases hrel with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · left; refine ⟨?_, ?_⟩
      · have s : 2 * y = qa + qc ∨ 2 * y + n = qa + qc ∨ 2 * y = qa + qc + n := by
          clear hpb r1 r2 eb; omega
        clear hpb r1 ea eb ec
        rw [mod_lt4 (by omega)] at r2; split_ifs at r2 <;> omega
      · have s : 2 * x + qa = 2 * y + qb ∨ 2 * x + qa + n = 2 * y + qb ∨
            2 * x + qa + 2 * n = 2 * y + qb ∨ 2 * x + qa = 2 * y + qb + n ∨
            2 * x + qa = 2 * y + qb + 2 * n := by clear hpb r1 r2 ec; omega
        clear hpb r2 ea eb ec
        have s2 : 6 * x = 6 * y + n ∨ 6 * x = 6 * y + 4 * n ∨
            6 * x + 5 * n = 6 * y ∨ 6 * x + 2 * n = 6 * y := by
          rw [mod_lt4 (by omega)] at r1; split_ifs at r1 <;> omega
        rcases s2 with e | e | e | e
        · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · left; rw [show 12 * y + 2 * n = 12 * x + 12 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · right; rw [show 12 * y + 8 * n = 12 * x + 12 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
    · right; refine ⟨?_, ?_⟩
      · have s : 2 * y = qa + qc ∨ 2 * y + n = qa + qc ∨ 2 * y = qa + qc + n := by
          clear hpb r1 r2 eb; omega
        clear hpb r1 ea eb ec
        rw [mod_lt4 (by omega)] at r2; split_ifs at r2 <;> omega
      · have s : 2 * x + qa = 2 * y + qb ∨ 2 * x + qa + n = 2 * y + qb ∨
            2 * x + qa + 2 * n = 2 * y + qb ∨ 2 * x + qa = 2 * y + qb + n ∨
            2 * x + qa = 2 * y + qb + 2 * n := by clear hpb r1 r2 ec; omega
        clear hpb r2 ea eb ec
        have s2 : 6 * x = 6 * y + 2 * n ∨ 6 * x = 6 * y + 5 * n ∨
            6 * x + 4 * n = 6 * y ∨ 6 * x + n = 6 * y := by
          rw [mod_lt4 (by omega)] at r1; split_ifs at r1 <;> omega
        rcases s2 with e | e | e | e
        · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · left; rw [show 12 * y + 4 * n = 12 * x + 12 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · right; rw [show 12 * y + 10 * n = 12 * x + 12 * n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
  have hpxy : (12 * y = 5 * n ∨ 12 * y = 11 * n) ∧
      (12 * x = n ∨ 12 * x = 7 * n) ∨
      (12 * y = n ∨ 12 * y = 7 * n) ∧
      (12 * x = 5 * n ∨ 12 * x = 11 * n) := by
    rcases hxy with ⟨hy', hx'⟩ | ⟨hy', hx'⟩
    · left; refine ⟨hy', ?_⟩
      rcases hy' with e | e <;> rcases hx' with h | h <;>
        (rw [e, mod_lt4 (by omega)] at h; split_ifs at h <;> omega)
    · right; refine ⟨hy', ?_⟩
      rcases hy' with e | e <;> rcases hx' with h | h <;>
        (rw [e, mod_lt4 (by omega)] at h; split_ifs at h <;> omega)
  have hnot_pb : ∀ u v : ℕ, (12 * u = n ∨ 12 * u = 7 * n) →
      (12 * v = 5 * n ∨ 12 * v = 11 * n) → ¬ pbLin n u v ∧ ¬ pbLin n v u := by
    intro u v hu hv; dsimp only [pbLin]; constructor
    · rintro (h | h | h | h) <;> omega
    · rintro (h | h | h | h) <;> omega
  rcases hpxy with ⟨hy', hx'⟩ | ⟨hy', hx'⟩ <;> rcases hpb with ⟨p1, _, _⟩ | ⟨p1, _, _⟩
  · exact (hnot_pb x y hx' hy').1 p1
  · exact (hnot_pb x y hx' hy').2 p1
  · exact (hnot_pb y x hy' hx').2 p1
  · exact (hnot_pb y x hy' hx').1 p1

private lemma tripleOk_not_B2_B3 {n : ℕ} (hn : 2 ≤ n) {j : Fin 3 → Fin n} (ht : tripleOk n j) :
    ¬ (6 ∣ n ∧ ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((psiOf n j b = (psiOf n j a + n / 3) % n ∧
            psiOf n j c = (n / 2 + n - psiOf n j a + n / 3) % n) ∨
         (psiOf n j b = (psiOf n j a + 2 * (n / 3)) % n ∧
            psiOf n j c = (n / 2 + n - psiOf n j a + 2 * (n / 3)) % n))) ∧
    ¬ (12 ∣ n ∧ ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ((psiOf n j b = 9 * (n / 12) ∧
            (psiOf n j a = n / 12 ∨ psiOf n j a = 5 * (n / 12)) ∧
            (psiOf n j c = n / 12 ∨ psiOf n j c = 5 * (n / 12))) ∨
         (psiOf n j b = 3 * (n / 12) ∧
            (psiOf n j a = 7 * (n / 12) ∨ psiOf n j a = 11 * (n / 12)) ∧
            (psiOf n j c = 7 * (n / 12) ∨ psiOf n j c = 11 * (n / 12))))) := by
  have hb0 := tripleOk_bounds ht 0
  have hb1 := tripleOk_bounds ht 1
  have hb2 := tripleOk_bounds ht 2
  have h0 := (j 0).isLt; have h1 := (j 1).isLt; have h2 := (j 2).isLt
  have hq0 : psiOf n j 0 + n * ((j 1).val + (j 2).val + n - (j 0).val) / n ≥ 0 := Nat.zero_le _
  clear hq0
  have hpsi_lin : ∀ k : Fin 3,
      let q := psiOf n j k
      let x := (j k).val; let y := (j (k + 1)).val; let z := (j (k + 2)).val
      q < n ∧ (q + x = y + z + n ∨ q + x = y + z ∨ q + x + n = y + z) := by
    intro k; dsimp only [psiOf]
    have hx := (j k).isLt; have hy := (j (k + 1)).isLt; have hz := (j (k + 2)).isLt
    rw [psi_val hx hy hz]; split_ifs <;> omega
  obtain ⟨lq0, eq0⟩ := hpsi_lin 0
  obtain ⟨lq1, eq1⟩ := hpsi_lin 1
  obtain ⟨lq2, eq2⟩ := hpsi_lin 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at eq0 eq1 eq2
  let pb : ℕ → ℕ → Prop := pbLin n
  have hno_b2 := tripleOk_no_b2 hn
  have hno_b3 : ∀ (x y z qa qb qc : ℕ), 12 ∣ n →
      x < n → y < n → z < n →
      (qa + x = y + z + n ∨ qa + x = y + z ∨ qa + x + n = y + z) →
      (qb + y = z + x + n ∨ qb + y = z + x ∨ qb + y + n = z + x) →
      (qc + z = x + y + n ∨ qc + z = x + y ∨ qc + z + n = x + y) →
      ((qb = 9 * (n / 12) ∧ (qa = n / 12 ∨ qa = 5 * (n / 12)) ∧
          (qc = n / 12 ∨ qc = 5 * (n / 12))) ∨
       (qb = 3 * (n / 12) ∧ (qa = 7 * (n / 12) ∨ qa = 11 * (n / 12)) ∧
          (qc = 7 * (n / 12) ∨ qc = 11 * (n / 12)))) →
      (pb x y ∧ pb y z ∧ pb z x) ∨ (pb y x ∧ pb x z ∧ pb z y) → False := by
    intro x y z qa qb qc h12 hx hy hz ea eb ec hrel hpb
    let s : ℕ := n / 12
    have hns : n = 12 * s := by dsimp only [s]; omega
    have hlin : (x = 5 * s ∨ x = 11 * s ∨ x = 7 * s ∨ x = s) ∧
        (z = 5 * s ∨ z = 11 * s ∨ z = 7 * s ∨ z = s) := by
      rcases hrel with ⟨r1, r2, r3⟩ | ⟨r1, r2, r3⟩
      · clear hpb; exact ⟨by omega, by omega⟩
      · clear hpb; exact ⟨by omega, by omega⟩
    dsimp only [pb] at hpb
    rcases hlin with ⟨hx', hz'⟩
    rcases hpb with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩
    · have : ¬ pb z x := by dsimp only [pb, pbLin]; rintro (h | h | h | h) <;> omega
      exact this p3
    · have : ¬ pb x z := by dsimp only [pb, pbLin]; rintro (h | h | h | h) <;> omega
      exact this p2
  have mk_pb : ∀ {x y : Fin n}, pairOk n x y → 12 * y.val ≠ 5 * n → pb x.val y.val :=
    fun h hy5 => by
      obtain ⟨_, hx7, _, hc⟩ := pairOk_simple h hy5
      rcases hc with c | c | c | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inl ⟨c.1, c.2.1, hx7, hy5, c.2.2.1, c.2.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr c))
  have p01 : pb (j 0).val (j 1).val := mk_pb ht.1 ht.2.1.1
  have p12 : pb (j 1).val (j 2).val := mk_pb ht.2.1 ht.2.2.1
  have p20 : pb (j 2).val (j 0).val := mk_pb ht.2.2 ht.1.1
  have eq0s : psiOf n j 0 + (j 0).val = (j 2).val + (j 1).val + n ∨
      psiOf n j 0 + (j 0).val = (j 2).val + (j 1).val ∨
      psiOf n j 0 + (j 0).val + n = (j 2).val + (j 1).val := by omega
  have eq1s : psiOf n j 1 + (j 1).val = (j 0).val + (j 2).val + n ∨
      psiOf n j 1 + (j 1).val = (j 0).val + (j 2).val ∨
      psiOf n j 1 + (j 1).val + n = (j 0).val + (j 2).val := by omega
  have eq2s : psiOf n j 2 + (j 2).val = (j 1).val + (j 0).val + n ∨
      psiOf n j 2 + (j 2).val = (j 1).val + (j 0).val ∨
      psiOf n j 2 + (j 2).val + n = (j 1).val + (j 0).val := by omega
  constructor
  · rintro ⟨h6, a, b, c, hab, hac, hbc, hrel⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> try exact (hab rfl).elim
    all_goals try exact (hac rfl).elim
    all_goals try exact (hbc rfl).elim
    · exact hno_b2 _ _ _ _ _ _ h6 h0 h1 h2 lq0 lq1 lq2 eq0 eq1 eq2 hrel (Or.inl ⟨p01, p12, p20⟩)
    · exact hno_b2 _ _ _ _ _ _ h6 h0 h2 h1 lq0 lq2 lq1 eq0s eq2s eq1s hrel (Or.inr ⟨p20, p01, p12⟩)
    · exact hno_b2 _ _ _ _ _ _ h6 h1 h0 h2 lq1 lq0 lq2 eq1s eq0s eq2s hrel (Or.inr ⟨p01, p12, p20⟩)
    · exact hno_b2 _ _ _ _ _ _ h6 h1 h2 h0 lq1 lq2 lq0 eq1 eq2 eq0 hrel (Or.inl ⟨p12, p20, p01⟩)
    · exact hno_b2 _ _ _ _ _ _ h6 h2 h0 h1 lq2 lq0 lq1 eq2 eq0 eq1 hrel (Or.inl ⟨p20, p01, p12⟩)
    · exact hno_b2 _ _ _ _ _ _ h6 h2 h1 h0 lq2 lq1 lq0 eq2s eq1s eq0s hrel (Or.inr ⟨p12, p20, p01⟩)
  · rintro ⟨h12, a, b, c, hab, hac, hbc, hrel⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> try exact (hab rfl).elim
    all_goals try exact (hac rfl).elim
    all_goals try exact (hbc rfl).elim
    · exact hno_b3 _ _ _ _ _ _ h12 h0 h1 h2 eq0 eq1 eq2 hrel (Or.inl ⟨p01, p12, p20⟩)
    · exact hno_b3 _ _ _ _ _ _ h12 h0 h2 h1 eq0s eq2s eq1s hrel (Or.inr ⟨p20, p01, p12⟩)
    · exact hno_b3 _ _ _ _ _ _ h12 h1 h0 h2 eq1s eq0s eq2s hrel (Or.inr ⟨p01, p12, p20⟩)
    · exact hno_b3 _ _ _ _ _ _ h12 h1 h2 h0 eq1 eq2 eq0 hrel (Or.inl ⟨p12, p20, p01⟩)
    · exact hno_b3 _ _ _ _ _ _ h12 h2 h0 h1 eq2 eq0 eq1 hrel (Or.inl ⟨p20, p01, p12⟩)
    · exact hno_b3 _ _ _ _ _ _ h12 h2 h1 h0 eq2s eq1s eq0s hrel (Or.inr ⟨p12, p20, p01⟩)

private lemma card_mul_Ioo {n M L R : ℕ} (hM : 0 < M) (hLR : L < R) (hRn : R ≤ M * n) :
    ({x ∈ Finset.range n | L < M * x ∧ M * x < R}).card = (R - 1) / M - L / M := by
  let lo : ℕ := L / M + 1
  let hi : ℕ := (R - 1) / M + 1
  have hhi_le : hi ≤ n := by
    dsimp only [hi]
    have h1 : (R - 1) / M * M ≤ R - 1 := Nat.div_mul_le_self _ _
    have h2 : (R - 1) / M * M < n * M := by rw [mul_comm n M]; omega
    have h3 : (R - 1) / M < n := by
      by_contra hge
      exact absurd (Nat.mul_le_mul_right M (not_lt.mp hge)) (not_le.mpr h2)
    omega
  have heq : ({x ∈ Finset.range n | L < M * x ∧ M * x < R}) = Finset.Ico lo hi := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, lo, hi]
    constructor
    · rintro ⟨_, h1, h2⟩
      have a : L / M < x := by
        by_contra hge
        have u1 := Nat.mul_le_mul_left M (not_lt.mp hge)
        have u2 := Nat.div_add_mod L M; have u3 := Nat.mod_lt L hM; omega
      have b : x ≤ (R - 1) / M := by
        have hle : M * x ≤ R - 1 := by omega
        calc x = M * x / M := (Nat.mul_div_cancel_left x hM).symm
          _ ≤ (R - 1) / M := Nat.div_le_div_right hle
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, ?_, ?_⟩
      · have u1 : M * (L / M + 1) ≤ M * x := Nat.mul_le_mul_left M h1
        have u2 := Nat.div_add_mod L M; have u3 := Nat.mod_lt L hM
        rw [mul_add, mul_one] at u1; omega
      · have hle : x ≤ (R - 1) / M := by omega
        have u1 : M * x ≤ M * ((R - 1) / M) := Nat.mul_le_mul_left M hle
        have u2 := Nat.mul_div_le (R - 1) M; omega
  rw [heq, Nat.card_Ico]; dsimp only [lo, hi]; omega

private lemma a1_psi_sum_mod (m x : ℕ) (h0 : 0 < x) (h1 : x < 2 * m) :
    ((if 2 * m - x + m < x then 2 * m - x + m + 2 * m - x
      else if 2 * m - x + m < x + 2 * m then 2 * m - x + m - x
      else 2 * m - x + m - x - 2 * m) +
     (if m + x < 2 * m - x then m + x + 2 * m - (2 * m - x)
      else if m + x < 2 * m - x + 2 * m then m + x - (2 * m - x)
      else m + x - (2 * m - x) - 2 * m)) % (2 * m) = 0 := by
  set S : ℕ := (if 2 * m - x + m < x then 2 * m - x + m + 2 * m - x
      else if 2 * m - x + m < x + 2 * m then 2 * m - x + m - x
      else 2 * m - x + m - x - 2 * m) +
     (if m + x < 2 * m - x then m + x + 2 * m - (2 * m - x)
      else if m + x < 2 * m - x + 2 * m then m + x - (2 * m - x)
      else m + x - (2 * m - x) - 2 * m)
  have h02 : S = 0 ∨ S = 2 * m := by dsimp only [S]; split_ifs <;> omega
  rcases h02 with e | e <;> simp [e]

private lemma tripleOk_isA1At_zero_iff {n : ℕ} (hn : 2 ≤ n) (j : Fin 3 → Fin n) :
    (tripleOk n j ∧ isA1At n j 0) ↔
      ((j 0).val = 0 ∧ 7 * n < 12 * (j 1).val ∧ 12 * (j 1).val < 8 * n ∧
        (j 2).val = n - (j 1).val) ∨
      (2 ∣ n ∧ (j 0).val = n / 2 ∧ 2 * n < 12 * (j 1).val ∧ 12 * (j 1).val < 7 * n ∧
        12 * (j 1).val ≠ 5 * n ∧ (j 2).val = n - (j 1).val) := by
  have h0 := (j 0).isLt; have h1 := (j 1).isLt; have h2 := (j 2).isLt
  constructor
  · rintro ⟨ht, hqa, hbc⟩
    have b0 := tripleOk_bounds ht 0
    have b1 := tripleOk_bounds ht 1
    have b2 := tripleOk_bounds ht 2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at b0 b1 b2 hbc
    dsimp only [psiOf] at hqa hbc
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at hqa hbc
    have h0_val : (j 0).val = 0 ∨ (2 ∣ n ∧ (j 0).val = n / 2) := by
      clear b0 b1 b2 ht hqa
      have u1 : ∃ q1 < n, ((j 2).val + (j 0).val + n - (j 1).val) % n = q1 ∧
          ((j 2).val + (j 0).val + n = (j 1).val + q1 ∨ (j 2).val + (j 0).val = (j 1).val + q1 ∨
           (j 2).val + (j 0).val = (j 1).val + q1 + n) :=
        ⟨_, Nat.mod_lt _ (by omega), rfl, by rw [psi_val h1 h2 h0]; split_ifs <;> omega⟩
      have u2 : ∃ q2 < n, ((j 0).val + (j 1).val + n - (j 2).val) % n = q2 ∧
          ((j 0).val + (j 1).val + n = (j 2).val + q2 ∨ (j 0).val + (j 1).val = (j 2).val + q2 ∨
           (j 0).val + (j 1).val = (j 2).val + q2 + n) :=
        ⟨_, Nat.mod_lt _ (by omega), rfl, by rw [psi_val h2 h0 h1]; split_ifs <;> omega⟩
      rcases u1 with ⟨q1, q1l, eq1, l1⟩; rcases u2 with ⟨q2, q2l, eq2, l2⟩
      rw [eq1, eq2, mod_lt4 (by omega)] at hbc; clear eq1 eq2
      split_ifs at hbc <;> omega
    have h12_val : (j 1).val + (j 2).val = 0 ∨ (j 1).val + (j 2).val = n ∨
        (2 ∣ n ∧ ((j 1).val + (j 2).val = n / 2 ∨ (j 1).val + (j 2).val = n + n / 2)) := by
      have hs : 2 * (psiOf n j 0) = 0 ∨ 2 * (psiOf n j 0) = n := by
        have hql : psiOf n j 0 < n := Nat.mod_lt _ (by omega)
        have hqa' : 2 * psiOf n j 0 % n = 0 := hqa
        clear b0 b1 b2 hbc h0_val hqa
        rw [mod_lt4 (by omega)] at hqa'; split_ifs at hqa' <;> omega
      dsimp only [psiOf] at hs
      simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at hs
      rw [psi_val h0 h1 h2] at hs
      rcases h0_val with e0 | ⟨h2n, e0⟩ <;> (split_ifs at hs <;> omega)
    rcases h0_val with e0 | ⟨h2n, e0⟩
    · left; omega
    · right; refine ⟨h2n, e0, by omega⟩
  · intro h
    have hmk_pair : ∀ x y : Fin n,
        12 * x.val ≠ 5 * n → 12 * x.val ≠ 7 * n → 12 * y.val ≠ 5 * n → 12 * y.val ≠ 7 * n →
        ((12 * x.val < 4 * n ∧ 7 * n < 12 * y.val ∧ 12 * y.val < 12 * x.val + 8 * n) ∨
         (4 * n ≤ 12 * x.val ∧ 12 * x.val < 5 * n ∧
           (7 * n < 12 * y.val ∨ 12 * y.val < 12 * x.val - 4 * n)) ∨
         (5 * n < 12 * x.val ∧ 12 * x.val < 11 * n ∧ 12 * x.val < 12 * y.val + 4 * n ∧
           12 * y.val < 7 * n)) → pairOk n x y := by
      intro x y _ _ c d h'; rw [pairOk_iff_lin]
      rcases h' with h1 | h2 | ⟨u1, u2, u3, u4⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, d, h2.2.2⟩)
      · by_cases u7 : 12 * x.val < 7 * n
        · exact Or.inr (Or.inr (Or.inl ⟨u1, u7, u3, u4⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, u2, c, u3, u4⟩)))
    rcases h with ⟨e0, g1, g2, e2⟩ | ⟨h2n, e0, g1, g2, g5, e2⟩
    · refine ⟨⟨hmk_pair _ _ (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by omega, g1, by omega⟩),
        hmk_pair _ _ (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)),
        hmk_pair _ _ (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inl ⟨by omega, by omega, Or.inr (by omega)⟩))⟩, ?_, ?_⟩
      · dsimp only [psiOf]
        simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
        rw [show (j 1).val + (j 2).val + n - (j 0).val = n * 2 by omega, Nat.mul_mod_right,
          mul_zero, Nat.zero_mod]
      · dsimp only [psiOf]
        simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
          show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
        rw [psi_val h1 h2 h0, psi_val h2 h0 h1]
        have hs : (if (j 2).val + (j 0).val < (j 1).val then (j 2).val + (j 0).val + n - (j 1).val
            else if (j 2).val + (j 0).val < (j 1).val + n then (j 2).val + (j 0).val - (j 1).val
            else (j 2).val + (j 0).val - (j 1).val - n) +
          (if (j 0).val + (j 1).val < (j 2).val then (j 0).val + (j 1).val + n - (j 2).val
            else if (j 0).val + (j 1).val < (j 2).val + n then (j 0).val + (j 1).val - (j 2).val
            else (j 0).val + (j 1).val - (j 2).val - n) = n := by split_ifs <;> omega
        rw [hs, Nat.mod_self]
    · refine ⟨⟨hmk_pair _ _ (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inr ⟨by omega, by omega, by omega, g2⟩)),
        hmk_pair _ _ (by omega) (by omega) (by omega) (by omega)
          (by by_cases g4 : 12 * (j 1).val < 4 * n
              · exact Or.inl ⟨g4, by omega, by omega⟩
              · by_cases g5' : 12 * (j 1).val < 5 * n
                · exact Or.inr (Or.inl ⟨by omega, g5', Or.inl (by omega)⟩)
                · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)),
        hmk_pair _ _ (by omega) (by omega) (by omega) (by omega)
          (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))⟩, ?_, ?_⟩
      · dsimp only [psiOf]
        simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
        rw [show (j 1).val + (j 2).val + n - (j 0).val = n / 2 + n by omega,
          Nat.add_mod_right, show n / 2 % n = n / 2 from Nat.mod_eq_of_lt (by omega),
          show 2 * (n / 2) = n by omega, Nat.mod_self]
      · dsimp only [psiOf]
        simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
          show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
        rw [psi_val h1 h2 h0, psi_val h2 h0 h1]
        obtain ⟨m, rfl⟩ := h2n
        have hj0m : (j 0).val = m := by omega
        rw [hj0m, e2]; exact a1_psi_sum_mod m (j 1).val (by omega) (by omega)

private lemma card_A1 {n : ℕ} (hn : 2 ≤ n) :
    (by classical exact ({j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) |
      tripleOk n j ∧ isA1 n j}).card) =
      if n % 12 = 0 then 3 * (n / 2) - 11
      else if n % 12 = 6 then 3 * (n / 2) - 5
      else if n % 12 = 2 ∨ n % 12 = 4 ∨ n % 12 = 8 ∨ n % 12 = 10 then 3 * (n / 2) - 2
      else if n % 12 = 5 ∨ n % 12 = 11 then (n + 12 - n % 12) / 4
      else (n - n % 12) / 4 := by
  classical
  let SA : Fin 3 → Finset (Fin 3 → Fin n) := fun a =>
    {j ∈ Finset.univ | tripleOk n j ∧ isA1At n j a}
  have hcyc : ∀ a : Fin 3, (SA a).card = (SA 0).card := fun a =>
    Finset.card_bij (fun j _ => cycJ a j)
      (fun j hj => by
        obtain ⟨ht, h1, h2⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tripleOk_cyc a j).mpr ht, ?_, ?_⟩
        · rwa [psiOf_cyc, zero_add]
        · rwa [psiOf_cyc, psiOf_cyc, show (0 : Fin 3) + 1 + a = a + 1 by abel,
            show (0 : Fin 3) + 2 + a = a + 2 by abel])
      (fun j₁ _ j₂ _ h => funext fun k => by
        have := congrFun h (k - a); simpa [cycJ] using this)
      (fun j hj => by
        obtain ⟨ht, h1, h2⟩ := (Finset.mem_filter.mp hj).2
        refine ⟨cycJ (-a) j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (tripleOk_cyc (-a) j).mpr ht, ?_, ?_⟩,
          funext fun k => by simp [cycJ]⟩
        · simpa [psiOf_cyc] using h1
        · rw [psiOf_cyc, psiOf_cyc, show a + 1 + -a = (0 : Fin 3) + 1 by abel,
            show a + 2 + -a = (0 : Fin 3) + 2 by abel]; exact h2)
  have hSA0 : (SA 0).card = ((8 * n - 1) / 12 - 7 * n / 12) +
      (if 2 ∣ n then (7 * n - 1) / 12 - 2 * n / 12 - (if 12 ∣ n then 1 else 0) else 0) := by
    let I1 : Finset ℕ := {x ∈ Finset.range n | 7 * n < 12 * x ∧ 12 * x < 8 * n}
    have hI1 : I1.card = (8 * n - 1) / 12 - 7 * n / 12 :=
      card_mul_Ioo (by norm_num) (by omega) (by omega)
    let mkJ : ℕ → ℕ → (Fin 3 → Fin n) := fun x0 x1 k =>
      match k with
      | 0 => ⟨x0 % n, Nat.mod_lt _ (by omega)⟩
      | 1 => ⟨x1 % n, Nat.mod_lt _ (by omega)⟩
      | 2 => ⟨(n - x1 % n) % n, Nat.mod_lt _ (by omega)⟩
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2]
      let I2 : Finset ℕ :=
        {x ∈ Finset.range n | 2 * n < 12 * x ∧ 12 * x < 7 * n ∧ 12 * x ≠ 5 * n}
      have hI2 : I2.card = (7 * n - 1) / 12 - 2 * n / 12 - (if 12 ∣ n then 1 else 0) := by
        let I2' : Finset ℕ := {x ∈ Finset.range n | 2 * n < 12 * x ∧ 12 * x < 7 * n}
        have hI2' : I2'.card = (7 * n - 1) / 12 - 2 * n / 12 :=
          card_mul_Ioo (by norm_num) (by omega) (by omega)
        split_ifs with h12
        · have heq : I2 = I2'.erase (5 * (n / 12)) := by
            ext x; simp only [I2, I2', Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega
          have hm : 5 * (n / 12) ∈ I2' :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          rw [heq, Finset.card_erase_of_mem hm, hI2']
        · have heq : I2 = I2' := by
            ext x; simp only [I2, I2', Finset.mem_filter, Finset.mem_range]
            refine ⟨fun ⟨a, b, c, _⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c, fun h5 =>
              h12 (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 12 5) ⟨x, h5.symm⟩)⟩⟩
          rw [heq, hI2', Nat.sub_zero]
      have hpart : SA 0 = I1.image (mkJ 0) ∪ I2.image (mkJ (n / 2)) := by
        ext j; simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and,
          tripleOk_isA1At_zero_iff hn, h2, Finset.mem_union, Finset.mem_image, I1, I2,
          Finset.mem_range]
        constructor
        · rintro (⟨e0, g1, g2, e2⟩ | ⟨e0, g1, g2, g5, e2⟩)
          · left; refine ⟨(j 1).val, ⟨(j 1).isLt, g1, g2⟩, funext fun k => ?_⟩
            fin_cases k <;> apply Fin.ext <;> dsimp only [mkJ] <;>
              simp [e0, e2, Nat.mod_eq_of_lt (j 1).isLt,
                Nat.mod_eq_of_lt (show n - (j 1).val < n by omega)]
          · right; refine ⟨(j 1).val, ⟨(j 1).isLt, g1, g2, g5⟩, funext fun k => ?_⟩
            fin_cases k <;> apply Fin.ext <;> dsimp only [mkJ] <;>
              simp [e0, e2, Nat.mod_eq_of_lt (show n / 2 < n by omega),
                Nat.mod_eq_of_lt (j 1).isLt,
                Nat.mod_eq_of_lt (show n - (j 1).val < n by omega)]
        · rintro (⟨x, ⟨hx, g1, g2⟩, rfl⟩ | ⟨x, ⟨hx, g1, g2, g5⟩, rfl⟩)
          · left; dsimp only [mkJ]
            simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show n - x < n by omega), g1, g2]
          · right; dsimp only [mkJ]
            simp [Nat.mod_eq_of_lt (show n / 2 < n by omega), Nat.mod_eq_of_lt hx,
              Nat.mod_eq_of_lt (show n - x < n by omega), g1, g2, g5]
      have hd : Disjoint (I1.image (mkJ 0)) (I2.image (mkJ (n / 2))) :=
        Finset.disjoint_left.mpr fun j h1 h2' => by
          rcases Finset.mem_image.mp h1 with ⟨x1, _, rfl⟩
          rcases Finset.mem_image.mp h2' with ⟨x2, _, he⟩
          have := congrArg Fin.val (congrFun he 0)
          dsimp only [mkJ] at this
          rw [Nat.mod_eq_of_lt (show n / 2 < n by omega), Nat.zero_mod] at this; omega
      have hinj : ∀ (c : ℕ) (S : Finset ℕ), (∀ x ∈ S, x < n) → Set.InjOn (mkJ c) S :=
        fun c S hS a ha b hb he => by
          have := congrArg Fin.val (congrFun he 1); dsimp only [mkJ] at this
          rwa [Nat.mod_eq_of_lt (hS a ha), Nat.mod_eq_of_lt (hS b hb)] at this
      rw [hpart, Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injOn
          (hinj 0 I1 fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
        Finset.card_image_of_injOn
          (hinj (n / 2) I2 fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1),
        hI1, hI2]
    · rw [if_neg h2, add_zero, ← hI1]
      symm; refine Finset.card_bij (fun x _ => mkJ 0 x)
        (fun x hx => by
          obtain ⟨hxn, g1, g2⟩ := Finset.mem_filter.mp hx
          have hxn' := Finset.mem_range.mp hxn
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tripleOk_isA1At_zero_iff hn _).mpr
            (Or.inl ?_)⟩
          dsimp only [mkJ]
          simp [Nat.mod_eq_of_lt hxn', Nat.mod_eq_of_lt (show n - x < n by omega), g1, g2])
        (fun a ha b hb he => by
          have := congrArg Fin.val (congrFun he 1); dsimp only [mkJ] at this
          rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
            Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] at this)
        (fun j hj => by
          have h := ((tripleOk_isA1At_zero_iff hn j).mp (Finset.mem_filter.mp hj).2).resolve_right
            fun h' => h2 h'.1
          rcases h with ⟨e0, g1, g2, e2⟩
          refine ⟨(j 1).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (j 1).isLt, g1, g2⟩,
            funext fun k => ?_⟩
          fin_cases k <;> apply Fin.ext <;> dsimp only [mkJ] <;>
            simp [e0, e2, Nat.mod_eq_of_lt (j 1).isLt,
              Nat.mod_eq_of_lt (show n - (j 1).val < n by omega)])
  have hover : ∀ a b : Fin 3, a ≠ b → ∀ j, j ∈ SA a → j ∈ SA b →
      2 ∣ n ∧ ∀ k : Fin 3, (j k).val = n / 2 := by
    intro a b hab j ha hb
    have h0a : cycJ a j ∈ SA 0 := by
      obtain ⟨ht, h1, h2⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tripleOk_cyc a j).mpr ht,
        by simpa [psiOf_cyc] using h1,
        by rw [psiOf_cyc, psiOf_cyc, show (0 : Fin 3) + 1 + a = a + 1 by abel,
          show (0 : Fin 3) + 2 + a = a + 2 by abel]; exact h2⟩
    have h0b : cycJ b j ∈ SA 0 := by
      obtain ⟨ht, h1, h2⟩ := (Finset.mem_filter.mp hb).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tripleOk_cyc b j).mpr ht,
        by simpa [psiOf_cyc] using h1,
        by rw [psiOf_cyc, psiOf_cyc, show (0 : Fin 3) + 1 + b = b + 1 by abel,
          show (0 : Fin 3) + 2 + b = b + 2 by abel]; exact h2⟩
    have ca := (tripleOk_isA1At_zero_iff hn _).mp (Finset.mem_filter.mp h0a).2
    have cb := (tripleOk_isA1At_zero_iff hn _).mp (Finset.mem_filter.mp h0b).2
    dsimp only [cycJ] at ca cb
    have h123 : ∀ k : Fin 3, k = a ∨ k = b ∨ (k ≠ a ∧ k ≠ b) := fun k => by tauto
    clear h123
    fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at ca cb
      rcases ca with ca | ca <;> rcases cb with cb | cb <;>
        refine ⟨by omega, fun k => by
          fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
            omega⟩
  have hun : ({j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) | tripleOk n j ∧ isA1 n j}) =
      SA 0 ∪ SA 1 ∪ SA 2 := by
    refine Finset.ext fun j => ?_
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isA1]
    refine ⟨fun ⟨ht, a, ha⟩ => ?_, fun h => ?_⟩
    · fin_cases a
      · exact Or.inl (Or.inl ⟨ht, ha⟩)
      · exact Or.inl (Or.inr ⟨ht, ha⟩)
      · exact Or.inr ⟨ht, ha⟩
    · rcases h with (⟨ht, h⟩ | ⟨ht, h⟩) | ⟨ht, h⟩
      · exact ⟨ht, 0, h⟩
      · exact ⟨ht, 1, h⟩
      · exact ⟨ht, 2, h⟩
  rw [hun]
  by_cases h2 : 2 ∣ n
  · let jc : Fin 3 → Fin n := fun _ => ⟨n / 2, by omega⟩
    have hjc0 : jc ∈ SA 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (tripleOk_isA1At_zero_iff hn jc).mpr (Or.inr ⟨h2, rfl, by dsimp [jc]; omega,
        by dsimp [jc]; omega, by dsimp [jc]; omega, by dsimp [jc]; omega⟩)⟩
    have hjc : ∀ a : Fin 3, jc ∈ SA a := fun a => by
      have : cycJ (-a) jc = jc := rfl
      obtain ⟨ht, h1, h2'⟩ := (Finset.mem_filter.mp hjc0).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, h1, h2'⟩
    have her : SA 0 ∪ SA 1 ∪ SA 2 =
      insert jc ((SA 0).erase jc ∪ (SA 1).erase jc ∪ (SA 2).erase jc) := by
      ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases he : j = jc
      · subst he; simp [hjc 0]
      · simp [he]
    have hd : ∀ a b : Fin 3, a ≠ b → Disjoint ((SA a).erase jc) ((SA b).erase jc) :=
      fun a b hab => Finset.disjoint_left.mpr fun j ha hb =>
        (Finset.mem_erase.mp ha).1 (funext fun k => Fin.ext
          ((hover a b hab j (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2).2 k))
    have hnot : jc ∉ (SA 0).erase jc ∪ (SA 1).erase jc ∪ (SA 2).erase jc := by simp
    rw [her, Finset.card_insert_of_notMem hnot,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd 0 2 (by simp), hd 1 2 (by simp)⟩),
      Finset.card_union_of_disjoint (hd 0 1 (by simp)),
      Finset.card_erase_of_mem (hjc 0), Finset.card_erase_of_mem (hjc 1),
      Finset.card_erase_of_mem (hjc 2), hcyc 1, hcyc 2, hSA0, if_pos h2]
    split_ifs <;> omega
  · have hd : ∀ a b : Fin 3, a ≠ b → Disjoint (SA a) (SA b) :=
      fun a b hab => Finset.disjoint_left.mpr fun j ha hb => h2 (hover a b hab j ha hb).1
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd 0 2 (by simp), hd 1 2 (by simp)⟩),
      Finset.card_union_of_disjoint (hd 0 1 (by simp)),
      hcyc 1, hcyc 2, hSA0, if_neg h2]
    split_ifs <;> omega

private lemma tripleOk_isA2At_zero_mpr {n : ℕ} (hn : 2 ≤ n) (j : Fin 3 → Fin n)
    (h : 4 ∣ n ∧ 4 * n < 12 * (j 1).val ∧ 12 * (j 1).val < 10 * n ∧
      24 * (j 1).val ≠ 9 * n ∧ 24 * (j 1).val ≠ 10 * n ∧ 24 * (j 1).val ≠ 12 * n ∧
      24 * (j 1).val ≠ 14 * n ∧ 24 * (j 1).val ≠ 15 * n ∧ 24 * (j 1).val ≠ 16 * n ∧
      24 * (j 1).val ≠ 18 * n ∧
      (j 0).val = (2 * (j 1).val + 3 * (n / 4)) % n ∧
      (j 2).val = if 12 * (j 1).val < 5 * n then (j 1).val + n / 4 else (j 1).val - n / 4) :
    tripleOk n j ∧ isA2At n j 0 ∧ ¬ isA1 n j := by
  have h0 := (j 0).isLt; have h1 := (j 1).isLt; have h2 := (j 2).isLt
  obtain ⟨h4, g4, g10, n9, n10, n12, n14, n15, n16, n18, e0, e2⟩ := h
  have l0 : (j 0).val + n = 2 * (j 1).val + 3 * (n / 4) ∨
      (j 0).val + 2 * n = 2 * (j 1).val + 3 * (n / 4) := by
    rw [mod_lt4 (show 2 * (j 1).val + 3 * (n / 4) < 4 * n by omega)] at e0
    split_ifs at e0 <;> omega
  clear e0
  have htr : tripleOk n j := by
    have mk : ∀ x y : Fin n,
        (12 * x.val < 4 * n ∧ 7 * n < 12 * y.val ∧ 12 * y.val < 12 * x.val + 8 * n) ∨
        (4 * n ≤ 12 * x.val ∧ 12 * x.val < 5 * n ∧ 12 * y.val ≠ 7 * n ∧
          (7 * n < 12 * y.val ∨ 12 * y.val < 12 * x.val - 4 * n)) ∨
        (5 * n < 12 * x.val ∧ 12 * x.val < 11 * n ∧ 12 * x.val ≠ 7 * n ∧
          12 * y.val ≠ 5 * n ∧ 12 * x.val < 12 * y.val + 4 * n ∧ 12 * y.val < 7 * n) ∨
        (11 * n < 12 * x.val ∧ 7 * n < 12 * y.val ∧ 12 * y.val < 12 * x.val - 4 * n) →
        pairOk n x y := fun x y h => by
      rw [pairOk_iff_lin]
      rcases h with a | b | c | d
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · by_cases g7 : 12 * x.val < 7 * n
        · exact Or.inr (Or.inr (Or.inl ⟨c.1, g7, c.2.2.2.2.1, c.2.2.2.2.2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c.2.1, c.2.2.2.1,
            c.2.2.2.2.1, c.2.2.2.2.2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr d)))
    by_cases g5 : 12 * (j 1).val < 5 * n
    · rw [if_pos g5] at e2
      exact ⟨mk _ _ (by clear n10 n12 n14 n15 n16 n18; omega),
        mk _ _ (Or.inr (Or.inl ⟨by omega, g5, by omega, Or.inl (by omega)⟩)),
        mk _ _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
          by omega, by omega⟩)))⟩
    · have e2' : (j 2).val + n / 4 = (j 1).val := by rw [if_neg g5] at e2; omega
      refine ⟨mk _ _ ?_, mk _ _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
          by omega, by omega⟩))), mk _ _ ?_⟩
      · clear n9 n12 n15 n16 n18 e2 e2' h2
        have hq4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
        rcases l0 with d | d
        · by_cases g11 : 12 * (j 0).val < 11 * n
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, g11, by omega, by omega,
              by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
        · by_cases g4' : 12 * (j 0).val < 4 * n
          · exact Or.inl ⟨g4', by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inl (by omega)⟩)
      · clear n9 n12 n15 n18 e2
        have hq4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
        by_cases g4' : 12 * (j 2).val < 4 * n
        · exact Or.inl ⟨g4', by omega, by omega⟩
        · by_cases g5' : 12 * (j 2).val < 5 * n
          · exact Or.inr (Or.inl ⟨by omega, g5', by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega,
              by omega, by omega⟩))
  refine ⟨htr, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [psiOf]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    rw [psi_val h0 h1 h2, mod_lt4 (by split_ifs <;> omega)]
    clear n9 n10 n12 n14 n15 n16 n18 htr; split_ifs at e2 ⊢ <;> omega
  · dsimp only [psiOf]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    clear n9 n10 n12 n14 n15 n16 n18 htr
    set q1 := if (j 2).val + (j 0).val < (j 1).val then (j 2).val + (j 0).val + n - (j 1).val
      else if (j 2).val + (j 0).val < (j 1).val + n then (j 2).val + (j 0).val - (j 1).val
      else (j 2).val + (j 0).val - (j 1).val - n
    set q2 := if (j 0).val + (j 1).val < (j 2).val then (j 0).val + (j 1).val + n - (j 2).val
      else if (j 0).val + (j 1).val < (j 2).val + n then (j 0).val + (j 1).val - (j 2).val
      else (j 0).val + (j 1).val - (j 2).val - n
    have hq12 : 2 * q1 = 2 * q2 + n ∨ 2 * q2 = 2 * q1 + n := by
      dsimp only [q1, q2]; split_ifs at e2 ⊢ <;> omega
    rw [psi_val h1 h2 h0, psi_val h2 h0 h1]; change 2 * ((q1 + n - q2) % n) = n
    have lq1 : q1 < n := by dsimp only [q1]; split_ifs <;> omega
    have lq2 : q2 < n := by dsimp only [q2]; split_ifs <;> omega
    clear e2 l0
    have hmod : (q1 + n - q2) % n = n / 2 := by rw [mod_lt4 (by omega)]; split_ifs <;> omega
    rw [hmod]; omega
  · rintro ⟨k, hk⟩
    have hck := (tripleOk_isA1At_zero_iff hn (cycJ k j)).mp
      ⟨(tripleOk_cyc k j).mpr htr, by
        dsimp only [isA1At] at hk ⊢
        rw [psiOf_cyc, psiOf_cyc, psiOf_cyc, zero_add,
          show (0 : Fin 3) + 1 + k = k + 1 by abel,
          show (0 : Fin 3) + 2 + k = k + 2 by abel]; exact hk⟩
    dsimp only [cycJ] at hck
    clear htr hk
    fin_cases k <;> (
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd] at hck
      split_ifs at e2 <;> omega)

private lemma a2_not_a1_four {n : ℕ} (hn : 2 ≤ n) (h4 : 4 ∣ n) (j : Fin 3 → Fin n)
    (hnA1 : ¬ isA1 n j) (he0 : (j 0).val = (2 * (j 1).val + 3 * (n / 4)) % n)
    (he2 : (j 2).val = if 12 * (j 1).val < 5 * n then (j 1).val + n / 4
      else (j 1).val - n / 4) :
    24 * (j 1).val ≠ 9 * n ∧ 24 * (j 1).val ≠ 12 * n ∧
      24 * (j 1).val ≠ 15 * n ∧ 24 * (j 1).val ≠ 18 * n := by
  have hm4 : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  have l0 : (j 0).val + n = 2 * (j 1).val + 3 * (n / 4) ∨
      (j 0).val + 2 * n = 2 * (j 1).val + 3 * (n / 4) ∨
      (j 0).val = 2 * (j 1).val + 3 * (n / 4) := by
    have := (j 1).isLt; rw [mod_lt4 (by omega)] at he0; split_ifs at he0 <;> omega
  have hmkA1 : ∀ (k : Fin 3),
      ((j k).val = 0 ∧ 7 * n < 12 * (j (k + 1)).val ∧ 12 * (j (k + 1)).val < 8 * n ∧
        (j (k + 2)).val = n - (j (k + 1)).val) ∨
      ((j k).val = n / 2 ∧ 2 * n < 12 * (j (k + 1)).val ∧ 12 * (j (k + 1)).val < 7 * n ∧
        12 * (j (k + 1)).val ≠ 5 * n ∧ (j (k + 2)).val = n - (j (k + 1)).val) → False := by
    intro k hk; refine hnA1 ⟨k, ?_⟩
    have hc := ((tripleOk_isA1At_zero_iff hn (cycJ k j)).mpr (by
      dsimp only [cycJ]
      rw [zero_add, show 1 + k = k + 1 by abel, show 2 + k = k + 2 by abel]
      exact hk.imp id fun h => ⟨by omega, h⟩)).2
    dsimp only [isA1At] at hc ⊢
    rw [psiOf_cyc, psiOf_cyc, psiOf_cyc, zero_add, show (0 : Fin 3) + 1 + k = k + 1 by abel,
      show (0 : Fin 3) + 2 + k = k + 2 by abel] at hc
    exact hc
  clear hnA1 he0
  refine ⟨fun e => hmkA1 0 (Or.inr ?_), fun e => hmkA1 1 (Or.inr ?_),
    fun e => hmkA1 0 (Or.inl ?_), fun e => hmkA1 2 (Or.inr ?_)⟩
  · simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    rw [if_pos (by omega)] at he2; omega
  · simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    rw [if_neg (by omega)] at he2; omega
  · simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    rw [if_neg (by omega)] at he2; omega
  · simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    rw [if_neg (by omega)] at he2; omega

private lemma tripleOk_isA2At_zero_iff {n : ℕ} (hn : 2 ≤ n) (j : Fin 3 → Fin n) :
    (tripleOk n j ∧ isA2At n j 0 ∧ ¬ isA1 n j) ↔
      (4 ∣ n ∧ 4 * n < 12 * (j 1).val ∧ 12 * (j 1).val < 10 * n ∧
        24 * (j 1).val ≠ 9 * n ∧ 24 * (j 1).val ≠ 10 * n ∧ 24 * (j 1).val ≠ 12 * n ∧
        24 * (j 1).val ≠ 14 * n ∧ 24 * (j 1).val ≠ 15 * n ∧ 24 * (j 1).val ≠ 16 * n ∧
        24 * (j 1).val ≠ 18 * n ∧
        (j 0).val = (2 * (j 1).val + 3 * (n / 4)) % n ∧
        (j 2).val = if 12 * (j 1).val < 5 * n then (j 1).val + n / 4 else (j 1).val - n / 4) := by
  have h0 := (j 0).isLt; have h1 := (j 1).isLt; have h2 := (j 2).isLt
  constructor
  · rintro ⟨ht, ⟨hqa, hbc⟩, hnA1⟩
    have b0 := tripleOk_bounds ht 0; have b1 := tripleOk_bounds ht 1; have b2 :=
      tripleOk_bounds ht 2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at b0 b1 b2 hbc
    dsimp only [psiOf] at hqa hbc
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at hqa hbc
    have h4_rel : 4 ∣ n ∧ ((j 2).val = (j 1).val + n / 4 ∨ (j 1).val = (j 2).val + n / 4 ∨
        (j 2).val = (j 1).val + 3 * (n / 4) ∨ (j 1).val = (j 2).val + 3 * (n / 4)) := by
      clear b0 b1 b2 ht hqa
      have u1 : ∃ q1 < n, ((j 2).val + (j 0).val + n - (j 1).val) % n = q1 ∧
          ((j 2).val + (j 0).val + n = (j 1).val + q1 ∨ (j 2).val + (j 0).val = (j 1).val + q1 ∨
           (j 2).val + (j 0).val = (j 1).val + q1 + n) :=
        ⟨_, Nat.mod_lt _ (by omega), rfl, by rw [psi_val h1 h2 h0]; split_ifs <;> omega⟩
      have u2 : ∃ q2 < n, ((j 0).val + (j 1).val + n - (j 2).val) % n = q2 ∧
          ((j 0).val + (j 1).val + n = (j 2).val + q2 ∨ (j 0).val + (j 1).val = (j 2).val + q2 ∨
           (j 0).val + (j 1).val = (j 2).val + q2 + n) :=
        ⟨_, Nat.mod_lt _ (by omega), rfl, by rw [psi_val h2 h0 h1]; split_ifs <;> omega⟩
      rcases u1 with ⟨q1, q1l, eq1, l1⟩; rcases u2 with ⟨q2, q2l, eq2, l2⟩
      rw [eq1, eq2, mod_lt4 (by omega)] at hbc; clear eq1 eq2
      split_ifs at hbc <;> omega
    rcases h4_rel with ⟨h4, h12c⟩
    have h0_rel : 2 * ((j 1).val + (j 2).val + n - (j 0).val) = n ∨
        2 * ((j 1).val + (j 2).val + n - (j 0).val) = 2 * n ∨
        2 * ((j 1).val + (j 2).val + n - (j 0).val) = 3 * n ∨
        2 * ((j 1).val + (j 2).val + n - (j 0).val) = 4 * n ∨
        2 * ((j 1).val + (j 2).val + n - (j 0).val) = 5 * n := by
      rw [psi_val h0 h1 h2] at hqa
      rw [mod_lt4 (by split_ifs at hqa ⊢ <;> omega)] at hqa
      split_ifs at hqa <;> omega
    have hmain : (4 * n < 12 * (j 1).val ∧ 12 * (j 1).val < 5 * n ∧
        (j 2).val = (j 1).val + n / 4 ∧
        ((j 0).val + n = 2 * (j 1).val + 3 * (n / 4) ∨
         (j 0).val + 2 * n = 2 * (j 1).val + 3 * (n / 4))) ∨
      (5 * n < 12 * (j 1).val ∧ 12 * (j 1).val < 10 * n ∧
        (j 2).val + n / 4 = (j 1).val ∧
        ((j 0).val + n = 2 * (j 1).val + 3 * (n / 4) ∨
         (j 0).val + 2 * n = 2 * (j 1).val + 3 * (n / 4))) := by
      clear hqa hbc hnA1 ht
      rcases h12c with c | c | c | c
      · left; refine ⟨by omega, by omega, c, by omega⟩
      · right; refine ⟨by omega, by omega, by omega, by omega⟩
      · exfalso; omega
      · exfalso; omega
    have h14 : 12 * (j 1).val ≠ 7 * n := ht.2.1.2.1
    have h16 : 12 * (j 2).val ≠ 5 * n := ht.2.2.1
    clear hqa hbc ht b0 b1 b2 h12c h0_rel
    have he0 : (j 0).val = (2 * (j 1).val + 3 * (n / 4)) % n := by
      rw [mod_lt4 (show 2 * (j 1).val + 3 * (n / 4) < 4 * n by omega)]
      have hd : (j 0).val + n = 2 * (j 1).val + 3 * (n / 4) ∨
          (j 0).val + 2 * n = 2 * (j 1).val + 3 * (n / 4) := by omega
      clear hmain; split_ifs <;> omega
    have he2 : (j 2).val =
        if 12 * (j 1).val < 5 * n then (j 1).val + n / 4 else (j 1).val - n / 4 := by
      split_ifs <;> omega
    obtain ⟨n9, n12, n15, n18⟩ := a2_not_a1_four hn h4 j hnA1 he0 he2
    have n14 : 24 * (j 1).val ≠ 14 * n := fun e => h14 (by omega)
    have n16 : 24 * (j 1).val ≠ 16 * n := fun e => h16 (by
      have m4 := Nat.mul_div_cancel' h4
      have : (j 2).val = (j 1).val - n / 4 := he2.trans (if_neg (by omega))
      clear hmain he0 he2 n9 n12 n15 n18 h14; omega)
    rcases hmain with ⟨a, b, _⟩ | ⟨a, b, _⟩
    · exact ⟨h4, a, Nat.lt_trans b (by omega), n9, by omega, n12, n14, n15, n16, n18, he0, he2⟩
    · exact ⟨h4, Nat.lt_trans (by omega) a, b, n9, by omega, n12, n14, n15, n16, n18, he0, he2⟩
  · exact tripleOk_isA2At_zero_mpr hn j

private lemma a2_disj_arith {n x y z : ℕ} (h4 : 4 ∣ n) (hx : x < n) (hy : y < n) (hz : z < n)
    (ca1 : 4 * n < 12 * y) (ca2 : 12 * y < 10 * n) (_na9 : 24 * y ≠ 9 * n)
    (_na15 : 24 * y ≠ 15 * n) (na18 : 24 * y ≠ 18 * n)
    (ea0 : x = (2 * y + 3 * (n / 4)) % n)
    (ea2 : z = if 12 * y < 5 * n then y + n / 4 else y - n / 4)
    (cb1 : 4 * n < 12 * z) (cb2 : 12 * z < 10 * n)
    (eb0 : y = (2 * z + 3 * (n / 4)) % n)
    (eb2 : x = if 12 * z < 5 * n then z + n / 4 else z - n / 4) : False := by
  have la : x + n = 2 * y + 3 * (n / 4) ∨ x + 2 * n = 2 * y + 3 * (n / 4) := by
    rw [mod_lt4 (by omega)] at ea0; split_ifs at ea0 <;> omega
  have lb : y + n = 2 * z + 3 * (n / 4) ∨ y + 2 * n = 2 * z + 3 * (n / 4) := by
    rw [mod_lt4 (by omega)] at eb0; split_ifs at eb0 <;> omega
  clear ea0 eb0
  have hy2 : z = y + n / 4 ∧ 12 * y < 5 * n ∨ z + n / 4 = y ∧ 5 * n ≤ 12 * y := by
    split_ifs at ea2 <;> omega
  have hz2 : x = z + n / 4 ∧ 12 * z < 5 * n ∨ x + n / 4 = z ∧ 5 * n ≤ 12 * z := by
    split_ifs at eb2 <;> omega
  clear ea2 eb2; omega

private lemma card_A2_bad {n : ℕ} (hn : 2 ≤ n) (h4 : 4 ∣ n) :
    ({x ∈ Finset.range n | (4 * n < 12 * x ∧ 12 * x < 10 * n) ∧
      (24 * x = 9 * n ∨ 24 * x = 10 * n ∨ 24 * x = 12 * n ∨ 24 * x = 14 * n ∨
       24 * x = 15 * n ∨ 24 * x = 16 * n ∨ 24 * x = 18 * n)}).card =
      if n % 24 = 4 ∨ n % 24 = 20 then 2
      else if n % 24 = 8 ∨ n % 24 = 16 then 4
      else if n % 24 = 12 then 5
      else 7 := by
  let S8 : Finset ℕ := if 8 ∣ n then {9 * n / 24, 15 * n / 24} else ∅
  let S3 : Finset ℕ := if 3 ∣ n then {10 * n / 24, 14 * n / 24, 16 * n / 24} else ∅
  let S4 : Finset ℕ := {12 * n / 24, 18 * n / 24}
  have heq : ({x ∈ Finset.range n | (4 * n < 12 * x ∧ 12 * x < 10 * n) ∧
      (24 * x = 9 * n ∨ 24 * x = 10 * n ∨ 24 * x = 12 * n ∨ 24 * x = 14 * n ∨
       24 * x = 15 * n ∨ 24 * x = 16 * n ∨ 24 * x = 18 * n)}) = S8 ∪ S3 ∪ S4 := by
    have mem8 : ∀ x, x ∈ S8 ↔ 24 * x = 9 * n ∨ 24 * x = 15 * n := fun x => by
      dsimp only [S8]; split_ifs with h8 <;> simp <;> omega
    have mem3 : ∀ x, x ∈ S3 ↔ 24 * x = 10 * n ∨ 24 * x = 14 * n ∨ 24 * x = 16 * n := fun x => by
      dsimp only [S3]; split_ifs with h3 <;> simp <;> omega
    have mem4 : ∀ x, x ∈ S4 ↔ 24 * x = 12 * n ∨ 24 * x = 18 * n := fun x => by
      dsimp only [S4]; simp; omega
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, mem8, mem3, mem4]
    omega
  have d83 : Disjoint S8 S3 := Finset.disjoint_left.mpr fun x h1 h2 => by
    dsimp only [S8, S3] at h1 h2
    by_cases h8 : 8 ∣ n <;> by_cases h3 : 3 ∣ n
    · rw [if_pos h8] at h1; rw [if_pos h3] at h2; simp at h1 h2; omega
    · rw [if_neg h3] at h2; exact Finset.notMem_empty x h2
    · rw [if_neg h8] at h1; exact Finset.notMem_empty x h1
    · rw [if_neg h8] at h1; exact Finset.notMem_empty x h1
  have d84 : Disjoint S8 S4 := Finset.disjoint_left.mpr fun x h1 h2 => by
    dsimp only [S8, S4] at h1 h2
    by_cases h8 : 8 ∣ n
    · rw [if_pos h8] at h1; simp at h1 h2; omega
    · rw [if_neg h8] at h1; exact Finset.notMem_empty x h1
  have d34 : Disjoint S3 S4 := Finset.disjoint_left.mpr fun x h1 h2 => by
    dsimp only [S3, S4] at h1 h2
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3] at h1; simp at h1 h2; omega
    · rw [if_neg h3] at h1; exact Finset.notMem_empty x h1
  have c8 : S8.card = if 8 ∣ n then 2 else 0 := by
    dsimp only [S8]; split_ifs with h8
    · exact Finset.card_pair (by omega)
    · rfl
  have c3 : S3.card = if 3 ∣ n then 3 else 0 := by
    dsimp only [S3]; split_ifs with h3
    · rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
    · rfl
  have c4 : S4.card = 2 := Finset.card_pair (by omega)
  rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d84, d34⟩),
    Finset.card_union_of_disjoint d83, c8, c3, c4]
  split_ifs <;> omega

private lemma card_A2 {n : ℕ} (hn : 2 ≤ n) :
    (by classical exact ({j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) |
      tripleOk n j ∧ isA2 n j}).card) =
      if ¬ 4 ∣ n then 0
      else if n % 24 = 4 ∨ n % 24 = 20 then 3 * (n / 2) - 6
      else if n % 24 = 8 ∨ n % 24 = 16 then 3 * (n / 2) - 12
      else if n % 24 = 12 then 3 * (n / 2) - 18
      else 3 * (n / 2) - 24 := by
  classical
  have hnA1_cyc : ∀ (a : Fin 3) (j : Fin 3 → Fin n), isA1 n (cycJ a j) ↔ isA1 n j := fun a j => by
    simp only [isA1, isA1At, psiOf_cyc]
    exact ⟨fun ⟨k, h1, h2⟩ => ⟨k + a, h1, by
        rwa [show k + 1 + a = k + a + 1 by abel, show k + 2 + a = k + a + 2 by abel] at h2⟩,
      fun ⟨k, h1, h2⟩ => ⟨k - a, by simpa using h1, by
        simpa [show k - a + 1 + a = k + 1 by abel, show k - a + 2 + a = k + 2 by abel] using h2⟩⟩
  let S2 : Fin 3 → Finset (Fin 3 → Fin n) := fun a =>
    {j ∈ Finset.univ | tripleOk n j ∧ isA2At n j a ∧ ¬ isA1 n j}
  have hcyc : ∀ a : Fin 3, (S2 a).card = (S2 0).card := fun a =>
    Finset.card_bij (fun j _ => cycJ a j)
      (fun j hj => by
        obtain ⟨ht, ⟨h1, h2⟩, hn1⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tripleOk_cyc a j).mpr ht, ⟨?_, ?_⟩,
          (hnA1_cyc a j).not.mpr hn1⟩
        · simpa [psiOf_cyc] using h1
        · rwa [psiOf_cyc, psiOf_cyc, show (0 : Fin 3) + 1 + a = a + 1 by abel,
            show (0 : Fin 3) + 2 + a = a + 2 by abel])
      (fun j₁ _ j₂ _ h => funext fun k => by have := congrFun h (k - a); simpa [cycJ] using this)
      (fun j hj => by
        obtain ⟨ht, ⟨h1, h2⟩, hn1⟩ := (Finset.mem_filter.mp hj).2
        refine ⟨cycJ (-a) j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (tripleOk_cyc (-a) j).mpr ht, ⟨by simpa [psiOf_cyc] using h1, ?_⟩,
          (hnA1_cyc (-a) j).not.mpr hn1⟩, funext fun k => by simp [cycJ]⟩
        rw [psiOf_cyc, psiOf_cyc, show a + 1 + -a = (0 : Fin 3) + 1 by abel,
          show a + 2 + -a = (0 : Fin 3) + 2 by abel]; exact h2)
  have hdisj : ∀ a b : Fin 3, a ≠ b → Disjoint (S2 a) (S2 b) := fun a b hab =>
    Finset.disjoint_left.mpr fun j ha hb => by
      have to0 : ∀ c : Fin 3, j ∈ S2 c → cycJ c j ∈ S2 0 := fun c hc => by
        obtain ⟨ht, ⟨h1, h2⟩, hn1⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tripleOk_cyc c j).mpr ht,
          ⟨by simpa [psiOf_cyc] using h1, by rwa [psiOf_cyc, psiOf_cyc,
            show (0 : Fin 3) + 1 + c = c + 1 by abel, show (0 : Fin 3) + 2 + c = c + 2 by abel]⟩,
          (hnA1_cyc c j).not.mpr hn1⟩
      have ca := (tripleOk_isA2At_zero_iff hn _).mp (Finset.mem_filter.mp (to0 a ha)).2
      have cb := (tripleOk_isA2At_zero_iff hn _).mp (Finset.mem_filter.mp (to0 b hb)).2
      dsimp only [cycJ] at ca cb
      have := (j 0).isLt; have := (j 1).isLt; have := (j 2).isLt
      fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
      all_goals
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at ca cb
        obtain ⟨h4', ca1, ca2, na9, _, _, _, na15, _, na18, ea0, ea2⟩ := ca
        obtain ⟨_, cb1, cb2, nb9, _, _, _, nb15, _, nb18, eb0, eb2⟩ := cb
        first
          | exact a2_disj_arith h4' (j 0).isLt (j 1).isLt (j 2).isLt
              ca1 ca2 na9 na15 na18 ea0 ea2 cb1 cb2 eb0 eb2
          | exact a2_disj_arith h4' (j 1).isLt (j 2).isLt (j 0).isLt
              ca1 ca2 na9 na15 na18 ea0 ea2 cb1 cb2 eb0 eb2
          | exact a2_disj_arith h4' (j 2).isLt (j 0).isLt (j 1).isLt
              ca1 ca2 na9 na15 na18 ea0 ea2 cb1 cb2 eb0 eb2
          | exact a2_disj_arith h4' (j 0).isLt (j 1).isLt (j 2).isLt
              cb1 cb2 nb9 nb15 nb18 eb0 eb2 ca1 ca2 ea0 ea2
          | exact a2_disj_arith h4' (j 1).isLt (j 2).isLt (j 0).isLt
              cb1 cb2 nb9 nb15 nb18 eb0 eb2 ca1 ca2 ea0 ea2
          | exact a2_disj_arith h4' (j 2).isLt (j 0).isLt (j 1).isLt
              cb1 cb2 nb9 nb15 nb18 eb0 eb2 ca1 ca2 ea0 ea2
  have hun : ({j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) | tripleOk n j ∧ isA2 n j}) =
      S2 0 ∪ S2 1 ∪ S2 2 := by
    refine Finset.ext fun j => ?_
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, isA2]
    refine ⟨fun ⟨ht, ⟨a, ha⟩, hn1⟩ => ?_, fun h => ?_⟩
    · fin_cases a
      · exact Or.inl (Or.inl ⟨ht, ha, hn1⟩)
      · exact Or.inl (Or.inr ⟨ht, ha, hn1⟩)
      · exact Or.inr ⟨ht, ha, hn1⟩
    · rcases h with (⟨ht, h, hn1⟩ | ⟨ht, h, hn1⟩) | ⟨ht, h, hn1⟩
      · exact ⟨ht, ⟨0, h⟩, hn1⟩
      · exact ⟨ht, ⟨1, h⟩, hn1⟩
      · exact ⟨ht, ⟨2, h⟩, hn1⟩
  rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hdisj 0 2 (by simp), hdisj 1 2 (by simp)⟩),
    Finset.card_union_of_disjoint (hdisj 0 1 (by simp)), hcyc 1, hcyc 2]
  by_cases h4 : 4 ∣ n
  · rw [if_neg (not_not.mpr h4)]
    let Base : Finset ℕ := {x ∈ Finset.range n | 4 * n < 12 * x ∧ 12 * x < 10 * n}
    have hBase : Base.card = (10 * n - 1) / 12 - 4 * n / 12 :=
      card_mul_Ioo (by norm_num) (by omega) (by omega)
    let Bad : Finset ℕ := {x ∈ Base |
      24 * x = 9 * n ∨ 24 * x = 10 * n ∨ 24 * x = 12 * n ∨ 24 * x = 14 * n ∨
      24 * x = 15 * n ∨ 24 * x = 16 * n ∨ 24 * x = 18 * n}
    let Good : Finset ℕ := Base \ Bad
    have hS20 : (S2 0).card = Good.card := by
      refine Finset.card_bij (fun j _ => (j 1).val)
        (fun j hj => by
          have c := (tripleOk_isA2At_zero_iff hn j).mp (Finset.mem_filter.mp hj).2
          simp only [Good, Bad, Base, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
          obtain ⟨_, g4, g10, n9, n10, n12, n14, n15, n16, n18, _, _⟩ := c
          refine ⟨⟨(j 1).isLt, g4, g10⟩, fun ⟨_, hb⟩ => ?_⟩
          rcases hb with h | h | h | h | h | h | h <;> exact absurd h (by assumption))
        (fun j₁ h₁ j₂ h₂ he => by
          have c1 := (tripleOk_isA2At_zero_iff hn j₁).mp (Finset.mem_filter.mp h₁).2
          have c2 := (tripleOk_isA2At_zero_iff hn j₂).mp (Finset.mem_filter.mp h₂).2
          funext k; apply Fin.ext; fin_cases k
          · change (j₁ 0).val = (j₂ 0).val
            rw [c1.2.2.2.2.2.2.2.2.2.2.1, c2.2.2.2.2.2.2.2.2.2.2.1, he]
          · exact he
          · change (j₁ 2).val = (j₂ 2).val
            rw [c1.2.2.2.2.2.2.2.2.2.2.2, c2.2.2.2.2.2.2.2.2.2.2.2, he])
        (fun x hx => by
          simp only [Good, Bad, Base, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hx
          let x2 : ℕ := if 12 * x < 5 * n then x + n / 4 else x - n / 4
          have hx2 : x2 < n := by dsimp only [x2]; split_ifs <;> omega
          let j : Fin 3 → Fin n
            | 0 => ⟨(2 * x + 3 * (n / 4)) % n, Nat.mod_lt _ (by omega)⟩
            | 1 => ⟨x, hx.1.1⟩
            | 2 => ⟨x2, hx2⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (tripleOk_isA2At_zero_iff hn j).mpr ?_⟩, rfl⟩
          dsimp only [j, x2]; refine ⟨h4, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, rfl, rfl⟩)
    rw [hS20, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBase]
    have hrem : ∀ (S : Finset ℕ) (m : ℕ), 24 ∣ m * n → 8 * n < m * n → m * n < 20 * n →
        ({x ∈ Base | 24 * x = m * n ∨ x ∈ S}).card =
          (if m * n / 24 ∈ S then 0 else 1) + ({x ∈ Base | x ∈ S}).card := by
      intro S m hd g1 g2
      let x0 : ℕ := m * n / 24
      have hx0 : x0 ∈ Base := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [x0]; omega),
        by dsimp [x0]; omega⟩
      by_cases hm : x0 ∈ S
      · rw [if_pos hm, zero_add]; congr 1; ext x
        simp only [Finset.mem_filter, and_congr_right_iff]; intro _
        exact ⟨fun h => h.elim (fun e => by rwa [show x = x0 by dsimp [x0]; omega]) id, Or.inr⟩
      · rw [if_neg hm, add_comm]
        have heq : ({x ∈ Base | 24 * x = m * n ∨ x ∈ S}) = insert x0 ({x ∈ Base | x ∈ S}) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hb, h⟩ => h.elim (fun e => Or.inl (by dsimp [x0]; omega))
              (fun hs => Or.inr ⟨hb, hs⟩),
            fun h => h.elim (fun e => ⟨e ▸ hx0, Or.inl (by dsimp [x0] at e; omega)⟩)
              (fun ⟨hb, hs⟩ => ⟨hb, Or.inr hs⟩)⟩
        rw [heq, Finset.card_insert_of_notMem (by simp [hm])]
    have hBad_val : Bad.card =
        (if n % 24 = 4 ∨ n % 24 = 20 then 2
         else if n % 24 = 8 ∨ n % 24 = 16 then 4
         else if n % 24 = 12 then 5
         else 7) := by
      simpa only [Bad, Base, Finset.filter_filter] using card_A2_bad hn h4
    clear hrem; rw [hBad_val]; split_ifs <;> omega
  · rw [if_pos h4]
    have h0e : (S2 0).card = 0 := Finset.card_eq_zero.mpr (by
      ext j; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and,
        tripleOk_isA2At_zero_iff hn, Finset.notMem_empty, iff_false]
      exact fun h => h4 h.1)
    omega

private lemma pok_sixth {n : ℕ} (a b : Fin n) (h : pairOk n a b) :
    12 * b.val ≠ 12 * a.val + 2 * n ∧ 12 * b.val ≠ 12 * a.val + 8 * n ∧
    12 * b.val ≠ 12 * a.val + 10 * n ∧ 12 * a.val ≠ 12 * b.val + 4 * n ∧
    12 * a.val ≠ 12 * b.val + 8 * n ∧ 12 * a.val ≠ 12 * b.val + 10 * n ∧
    (12 * b.val = 12 * a.val + 4 * n → 3 * n < 12 * a.val ∧ 12 * a.val < 5 * n) := by
  have p := (pairOk_iff_lin a b).mp h; have := a.isLt; have := b.isLt; clear h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega⟩

private lemma b1_six_dvd {n : ℕ} (hn : 2 ≤ n) (j : Fin 3 → Fin n) (ht : tripleOk n j)
    (h3 : 3 ∣ n)
    (hrel : (psiOf n j 1 = (psiOf n j 0 + n / 3) % n ∧
             psiOf n j 2 = (psiOf n j 0 + 2 * (n / 3)) % n) ∨
            (psiOf n j 1 = (psiOf n j 0 + 2 * (n / 3)) % n ∧
             psiOf n j 2 = (psiOf n j 0 + n / 3) % n)) : 6 ∣ n := by
  by_contra h6
  have h0 := (j 0).isLt; have h1 := (j 1).isLt; have h2 := (j 2).isLt
  have hq0 : psiOf n j 0 < n := Nat.mod_lt _ (by omega)
  have hq1 : psiOf n j 1 < n := Nat.mod_lt _ (by omega)
  have hq2 : psiOf n j 2 < n := Nat.mod_lt _ (by omega)
  have hm3 : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
  have d1 : 2 * (j 1).val + psiOf n j 1 = 2 * (j 0).val + psiOf n j 0 ∨
      2 * (j 1).val + psiOf n j 1 = 2 * (j 0).val + psiOf n j 0 + n ∨
      2 * (j 1).val + psiOf n j 1 = 2 * (j 0).val + psiOf n j 0 + 2 * n ∨
      2 * (j 1).val + psiOf n j 1 + n = 2 * (j 0).val + psiOf n j 0 ∨
      2 * (j 1).val + psiOf n j 1 + 2 * n = 2 * (j 0).val + psiOf n j 0 := by
    have e0 := psi_val h0 h1 h2; change psiOf n j 0 = _ at e0
    have e1 := psi_val h1 h2 h0; change psiOf n j 1 = _ at e1
    split_ifs at e0 <;> split_ifs at e1 <;> omega
  have d2 : 2 * (j 2).val + psiOf n j 2 = 2 * (j 0).val + psiOf n j 0 ∨
      2 * (j 2).val + psiOf n j 2 = 2 * (j 0).val + psiOf n j 0 + n ∨
      2 * (j 2).val + psiOf n j 2 = 2 * (j 0).val + psiOf n j 0 + 2 * n ∨
      2 * (j 2).val + psiOf n j 2 + n = 2 * (j 0).val + psiOf n j 0 ∨
      2 * (j 2).val + psiOf n j 2 + 2 * n = 2 * (j 0).val + psiOf n j 0 := by
    have e0 := psi_val h0 h1 h2; change psiOf n j 0 = _ at e0
    have e2 := psi_val h2 h0 h1; change psiOf n j 2 = _ at e2
    split_ifs at e0 <;> split_ifs at e2 <;> omega
  have hodd : ((j 1).val = (j 0).val + n / 3 ∨ (j 1).val + 2 * (n / 3) = (j 0).val) ∧
        ((j 2).val = (j 0).val + 2 * (n / 3) ∨ (j 2).val + n / 3 = (j 0).val) ∨
      ((j 1).val = (j 0).val + 2 * (n / 3) ∨ (j 1).val + n / 3 = (j 0).val) ∧
        ((j 2).val = (j 0).val + n / 3 ∨ (j 2).val + 2 * (n / 3) = (j 0).val) := by
    clear ht; rcases hrel with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · left; rw [mod_lt4 (by omega)] at r1 r2
      exact ⟨by clear d2 r2; split_ifs at r1 <;> omega,
             by clear d1 r1; split_ifs at r2 <;> omega⟩
    · right; rw [mod_lt4 (by omega)] at r1 r2
      exact ⟨by clear d2 r2; split_ifs at r1 <;> omega,
             by clear d1 r1; split_ifs at r2 <;> omega⟩
  clear d1 d2 hrel hq0 hq1 hq2
  have s01 := pok_sixth (j 0) (j 1) ht.1
  have s20 := pok_sixth (j 2) (j 0) ht.2.2; clear ht
  have h3n : 3 * (n / 3) = n := Nat.mul_div_cancel' h3; clear h3
  rcases hodd with ⟨u, v⟩ | ⟨u, v⟩
  · rcases v with e | e
    · exact s20.2.2.2.2.1 (by omega)
    · exact s20.2.1 (by omega)
  · rcases u with e | e
    · exact s01.2.1 (by omega)
    · exact s01.2.2.2.1 (by omega)

private lemma b1_elim_branch {n x y z : ℕ} (h6 : 6 ∣ n) (j : Fin 3 → Fin n)
    (ht : tripleOk n j) (ex : (j 0).val = x) (ey : (j 1).val = y) (ez : (j 2).val = z)
    (v1 : y = x + 2 * (n / 6) ∨ y + 4 * (n / 6) = x ∨ y = x + 5 * (n / 6) ∨ y + n / 6 = x)
    (v2 : z = x + n / 6 ∨ z + 5 * (n / 6) = x ∨ z = x + 4 * (n / 6) ∨ z + 2 * (n / 6) = x) :
    (3 * n < 12 * x ∧ 12 * x < 5 * n ∧ y = x + n / 3 ∧ z = x + n / 6) ∨
    (3 * n < 12 * z ∧ 12 * z < 5 * n ∧ x = z + n / 3 ∧ y = z + n / 6) ∨
    (3 * n < 12 * y ∧ 12 * y < 5 * n ∧ z = y + n / 3 ∧ x = y + n / 6) := by
  have s01 := pok_sixth (j 0) (j 1) ht.1
  have s12 := pok_sixth (j 1) (j 2) ht.2.1
  have s20 := pok_sixth (j 2) (j 0) ht.2.2
  rw [ex] at s01 s20; rw [ey] at s01 s12; rw [ez] at s12 s20; clear ht ex ey ez
  have h6n : 6 * (n / 6) = n := Nat.mul_div_cancel' h6
  have h36 : n / 3 = 2 * (n / 6) := by omega
  clear h6; rw [h36]
  have u1 : y = x + 2 * (n / 6) ∨ y + n / 6 = x := by
    rcases v1 with e | e | e | e
    · exact Or.inl e
    · exact (s01.2.2.2.2.1 (by omega)).elim
    · exact (s01.2.2.1 (by omega)).elim
    · exact Or.inr e
  have u2 : z = x + n / 6 ∨ z + 2 * (n / 6) = x := by
    rcases v2 with e | e | e | e
    · exact Or.inl e
    · exact (s20.2.2.1 (by omega)).elim
    · exact (s20.2.2.2.2.1 (by omega)).elim
    · exact Or.inr e
  clear v1 v2
  rcases u1 with e1 | e1 <;> rcases u2 with e2 | e2
  · have b := s01.2.2.2.2.2.2 (by omega); exact Or.inl ⟨b.1, b.2, e1, e2⟩
  · exact (s12.2.2.2.2.1 (by omega)).elim
  · have b := s12.2.2.2.2.2.2 (by omega); exact Or.inr (Or.inr ⟨b.1, b.2, by omega, by omega⟩)
  · have b := s20.2.2.2.2.2.2 (by omega); exact Or.inr (Or.inl ⟨b.1, b.2, by omega, by omega⟩)

private lemma b1_elim_branch2 {n x y z : ℕ} (h6 : 6 ∣ n) (j : Fin 3 → Fin n)
    (ht : tripleOk n j) (ex : (j 0).val = x) (ey : (j 1).val = y) (_ : (j 2).val = z)
    (v1 : y = x + n / 6 ∨ y + 5 * (n / 6) = x ∨ y = x + 4 * (n / 6) ∨ y + 2 * (n / 6) = x)
    (_ : z = x + 2 * (n / 6) ∨ z + 4 * (n / 6) = x ∨ z = x + 5 * (n / 6) ∨ z + n / 6 = x) :
    False := by
  have s01 := pok_sixth (j 0) (j 1) ht.1
  rw [ex, ey] at s01; clear ht ex ey
  have h6n : 6 * (n / 6) = n := Nat.mul_div_cancel' h6; clear h6
  rcases v1 with e | e | e | e
  · exact s01.1 (by omega)
  · exact s01.2.2.2.2.2.1 (by omega)
  · exact s01.2.1 (by omega)
  · exact s01.2.2.2.1 (by omega)

private lemma b1_triple_cases {n : ℕ} (hn : 2 ≤ n) (j : Fin 3 → Fin n)
    (ht : tripleOk n j) (h3 : 3 ∣ n)
    (hrel : (psiOf n j 1 = (psiOf n j 0 + n / 3) % n ∧
             psiOf n j 2 = (psiOf n j 0 + 2 * (n / 3)) % n) ∨
            (psiOf n j 1 = (psiOf n j 0 + 2 * (n / 3)) % n ∧
             psiOf n j 2 = (psiOf n j 0 + n / 3) % n)) :
    6 ∣ n ∧
      ((3 * n < 12 * (j 0).val ∧ 12 * (j 0).val < 5 * n ∧
          (j 1).val = (j 0).val + n / 3 ∧ (j 2).val = (j 0).val + n / 6) ∨
       (3 * n < 12 * (j 2).val ∧ 12 * (j 2).val < 5 * n ∧
          (j 0).val = (j 2).val + n / 3 ∧ (j 1).val = (j 2).val + n / 6) ∨
       (3 * n < 12 * (j 1).val ∧ 12 * (j 1).val < 5 * n ∧
          (j 2).val = (j 1).val + n / 3 ∧ (j 0).val = (j 1).val + n / 6)) := by
  have h0 := (j 0).isLt; have h1 := (j 1).isLt; have h2 := (j 2).isLt
  have hq0 : psiOf n j 0 < n := Nat.mod_lt _ (by omega)
  have hq1 : psiOf n j 1 < n := Nat.mod_lt _ (by omega)
  have hq2 : psiOf n j 2 < n := Nat.mod_lt _ (by omega)
  have hm3 : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
  have s0 : psiOf n j 0 + (j 0).val = (j 1).val + (j 2).val + n ∨
      psiOf n j 0 + (j 0).val = (j 1).val + (j 2).val ∨
      psiOf n j 0 + (j 0).val + n = (j 1).val + (j 2).val := by
    have e := psi_val h0 h1 h2; change psiOf n j 0 = _ at e; split_ifs at e <;> omega
  have s1 : psiOf n j 1 + (j 1).val = (j 2).val + (j 0).val + n ∨
      psiOf n j 1 + (j 1).val = (j 2).val + (j 0).val ∨
      psiOf n j 1 + (j 1).val + n = (j 2).val + (j 0).val := by
    have e := psi_val h1 h2 h0; change psiOf n j 1 = _ at e; split_ifs at e <;> omega
  have s2 : psiOf n j 2 + (j 2).val = (j 0).val + (j 1).val + n ∨
      psiOf n j 2 + (j 2).val = (j 0).val + (j 1).val ∨
      psiOf n j 2 + (j 2).val + n = (j 0).val + (j 1).val := by
    have e := psi_val h2 h0 h1; change psiOf n j 2 = _ at e; split_ifs at e <;> omega
  have h6 : 6 ∣ n := b1_six_dvd hn j ht h3 hrel
  have hm6 : 6 * (n / 6) = n := Nat.mul_div_cancel' h6
  refine ⟨h6, ?_⟩
  rcases hrel with ⟨r1, r2⟩ | ⟨r1, r2⟩
  · have l1 : psiOf n j 1 = psiOf n j 0 + n / 3 ∨ psiOf n j 1 + n = psiOf n j 0 + n / 3 := by
      rw [mod_lt4 (by omega)] at r1; split_ifs at r1 <;> omega
    have l2 : psiOf n j 2 = psiOf n j 0 + 2 * (n / 3) ∨
        psiOf n j 2 + n = psiOf n j 0 + 2 * (n / 3) := by
      rw [mod_lt4 (by omega)] at r2; split_ifs at r2 <;> omega
    exact b1_elim_branch h6 j ht rfl rfl rfl (by clear r1 r2 l2 s2 ht; omega)
      (by clear r1 r2 l1 s1 ht; omega)
  · have l1 : psiOf n j 1 = psiOf n j 0 + 2 * (n / 3) ∨
        psiOf n j 1 + n = psiOf n j 0 + 2 * (n / 3) := by
      rw [mod_lt4 (by omega)] at r1; split_ifs at r1 <;> omega
    have l2 : psiOf n j 2 = psiOf n j 0 + n / 3 ∨ psiOf n j 2 + n = psiOf n j 0 + n / 3 := by
      rw [mod_lt4 (by omega)] at r2; split_ifs at r2 <;> omega
    exact (b1_elim_branch2 h6 j ht rfl rfl rfl (by clear r1 r2 l2 s2 ht; omega)
      (by clear r1 r2 l1 s1 ht; omega)).elim

private lemma b1_psi_step {n : ℕ} (h6 : 6 ∣ n) (x y z : ℕ)
    (u1 : 3 * n < 12 * x) (u2 : 12 * x < 5 * n)
    (ey : y = x + n / 3) (ez : z = x + n / 6) :
    let q0 := if y + z < x then y + z + n - x
      else if y + z < x + n then y + z - x else y + z - x - n
    let q1 := if z + x < y then z + x + n - y
      else if z + x < y + n then z + x - y else z + x - y - n
    let q2 := if x + y < z then x + y + n - z
      else if x + y < z + n then x + y - z else x + y - z - n
    q1 = (q0 + n / 3) % n ∧ q2 = (q0 + 2 * (n / 3)) % n := by
  have hm : 6 * (n / 6) = n := Nat.mul_div_cancel' h6
  intro q0 q1 q2
  have v0 : q0 = x + n / 2 := by dsimp only [q0]; split_ifs <;> omega
  have v1 : q1 = x - n / 6 := by dsimp only [q1]; split_ifs <;> omega
  have v2 : q2 = x + n / 6 := by dsimp only [q2]; split_ifs <;> omega
  rw [v0, v1, v2, mod_lt4 (by omega), mod_lt4 (by omega)]
  exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩

private lemma b1_not_a1 {n : ℕ} (hn : 2 ≤ n) (h6 : 6 ∣ n) (j : Fin 3 → Fin n)
    (htr : tripleOk n j) (g : Fin 3) (t : ℕ)
    (g3 : 3 * n < 12 * t) (g5 : 12 * t < 5 * n) (n4 : 12 * t ≠ 4 * n)
    (e0 : (j g).val = t) (e1 : (j (g + 1)).val = t + n / 3)
    (e2 : (j (g + 2)).val = t + n / 6) : ¬ isA1 n j := by
  rintro ⟨a, ha⟩
  have hc : tripleOk n (cycJ a j) ∧ isA1At n (cycJ a j) 0 := ⟨(tripleOk_cyc a j).mpr htr, by
    dsimp only [isA1At] at ha ⊢; rw [psiOf_cyc, psiOf_cyc, psiOf_cyc, zero_add,
      show (0 : Fin 3) + 1 + a = a + 1 by abel, show (0 : Fin 3) + 2 + a = a + 2 by abel]
    exact ha⟩
  have hm := (tripleOk_isA1At_zero_iff hn _).mp hc
  clear htr hc ha; dsimp only [cycJ] at hm
  have hm6 : 6 * (n / 6) = n := Nat.mul_div_cancel' h6
  fin_cases g <;> fin_cases a <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Fin.reduceAdd] at e0 e1 e2 hm; omega)

private lemma b1_mem_iff {n : ℕ} (hn : 2 ≤ n) (j : Fin 3 → Fin n) :
    tripleOk n j ∧ isB1 n j ↔
      6 ∣ n ∧ ∃ (g : Fin 3) (t : ℕ), 3 * n < 12 * t ∧ 12 * t < 5 * n ∧ 12 * t ≠ 4 * n ∧
        (j g).val = t ∧ (j (g + 1)).val = t + n / 3 ∧ (j (g + 2)).val = t + n / 6 := by
  have h0 := (j 0).isLt; have h1 := (j 1).isLt; have h2 := (j 2).isLt
  dsimp only [isB1]
  constructor
  · rintro ⟨ht, h3, hrel, hnA1⟩
    have h6_cases := b1_triple_cases hn j ht h3 hrel
    have hnot4 : ∀ g : Fin 3, (j (g + 1)).val = (j g).val + n / 3 →
        (j (g + 2)).val = (j g).val + n / 6 → 12 * (j g).val ≠ 4 * n := by
      intro g e1 e2 h4'
      refine hnA1 ⟨g + 2, ?_⟩
      have h6 := h6_cases.1
      have hc : isA1At n (cycJ (g + 2) j) 0 := ((tripleOk_isA1At_zero_iff hn _).mpr
        (Or.inr ⟨by omega, by dsimp only [cycJ]; rw [zero_add]; omega,
          by dsimp only [cycJ]; rw [show (1 : Fin 3) + (g + 2) = g by fin_cases g <;> rfl];
             omega,
          by dsimp only [cycJ]; rw [show (1 : Fin 3) + (g + 2) = g by fin_cases g <;> rfl];
             omega,
          by dsimp only [cycJ]; rw [show (1 : Fin 3) + (g + 2) = g by fin_cases g <;> rfl];
             omega,
          by dsimp only [cycJ]; rw [show (2 : Fin 3) + (g + 2) = g + 1 by fin_cases g <;> rfl,
            show (1 : Fin 3) + (g + 2) = g by fin_cases g <;> rfl]; omega⟩)).2
      dsimp only [isA1At] at hc ⊢
      rw [psiOf_cyc, psiOf_cyc, psiOf_cyc, zero_add,
        show (0 : Fin 3) + 1 + (g + 2) = g + 2 + 1 by abel,
        show (0 : Fin 3) + 2 + (g + 2) = g + 2 + 2 by abel] at hc
      exact hc
    refine ⟨h6_cases.1, ?_⟩
    rcases h6_cases.2 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨0, (j 0).val, a, b, hnot4 0 c d, rfl, c, d⟩
    · exact ⟨2, (j 2).val, a, b, hnot4 2 c d, rfl, c, d⟩
    · exact ⟨1, (j 1).val, a, b, hnot4 1 c d, rfl, c, d⟩
  · rintro ⟨h6, g, t, g3, g5, n4, e0, e1, e2⟩
    have htr : tripleOk n j := by
      have mk3 : ∀ a b c : Fin n, a.val = t → b.val = t + n / 3 → c.val = t + n / 6 →
          pairOk n a b ∧ pairOk n b c ∧ pairOk n c a := fun a b c ea eb ec => by
        have m6 : 6 * (n / 6) = n ∧ n / 3 = 2 * (n / 6) := ⟨Nat.mul_div_cancel' h6, by omega⟩
        refine ⟨(pairOk_iff_lin a b).mpr ?_, (pairOk_iff_lin b c).mpr ?_,
          (pairOk_iff_lin c a).mpr ?_⟩
        · by_cases g4 : 12 * t < 4 * n
          · exact Or.inl ⟨by omega, by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inl (by omega)⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨by omega, by omega, by omega, by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
      fin_cases g <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceAdd] at e0 e1 e2
      · exact mk3 (j 0) (j 1) (j 2) e0 e1 e2
      · obtain ⟨p1, p2, p3⟩ := mk3 (j 1) (j 2) (j 0) e0 e1 e2; exact ⟨p3, p1, p2⟩
      · obtain ⟨p1, p2, p3⟩ := mk3 (j 2) (j 0) (j 1) e0 e1 e2; exact ⟨p2, p3, p1⟩
    refine ⟨htr, by omega, ?_, ?_⟩
    · dsimp only [psiOf]
      simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
      rw [psi_val h0 h1 h2, psi_val h1 h2 h0, psi_val h2 h0 h1]
      have hrel_b1 := b1_psi_step h6
      have hm6 : 6 * (n / 6) = n := Nat.mul_div_cancel' h6
      have cyc3 : ∀ a b c : ℕ, a < n → b < n → c < n →
          b = (a + n / 3) % n ∧ c = (a + 2 * (n / 3)) % n →
          c = (b + n / 3) % n ∧ a = (b + 2 * (n / 3)) % n := by
        clear htr e0 e1 e2 g3 g5 n4 h0 h1 h2 hrel_b1
        rintro a b c ha hb hc ⟨u1, u2⟩
        rw [mod_lt4 (by omega)] at u1 u2
        refine ⟨?_, ?_⟩ <;> (rw [mod_lt4 (by omega)]; split_ifs at u1 u2 ⊢ <;> omega)
      fin_cases g
      · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceAdd] at e0 e1 e2
        exact Or.inl (hrel_b1 (j 0).val (j 1).val (j 2).val (by omega) (by omega)
          (by omega) (by omega))
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceAdd] at e0 e1 e2
        exact Or.inl (cyc3 _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by split_ifs <;> omega) (cyc3 _ _ _ (by split_ifs <;> omega)
          (by split_ifs <;> omega) (by split_ifs <;> omega)
          (hrel_b1 (j 1).val (j 2).val (j 0).val (by omega) (by omega)
            (by omega) (by omega))))
      · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at e0 e1 e2
        exact Or.inl (cyc3 _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by split_ifs <;> omega)
          (hrel_b1 (j 2).val (j 0).val (j 1).val (by omega) (by omega)
            (by omega) (by omega)))
    · exact b1_not_a1 hn h6 j htr g t g3 g5 n4 e0 e1 e2

private lemma card_B1 {n : ℕ} (hn : 2 ≤ n) :
    (by classical exact ({j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) |
      tripleOk n j ∧ isB1 n j}).card) =
      if n % 12 = 0 then n / 2 - 6 else if n % 12 = 6 then n / 2 - 3 else 0 := by
  classical
  let SB : Finset (Fin 3 → Fin n) := {j ∈ Finset.univ | tripleOk n j ∧ isB1 n j}
  have hchar : ∀ j : Fin 3 → Fin n, j ∈ SB ↔
      6 ∣ n ∧ ∃ (g : Fin 3) (t : ℕ), 3 * n < 12 * t ∧ 12 * t < 5 * n ∧ 12 * t ≠ 4 * n ∧
        (j g).val = t ∧ (j (g + 1)).val = t + n / 3 ∧ (j (g + 2)).val = t + n / 6 :=
    fun j => (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j))).trans (b1_mem_iff hn j)
  by_cases h6 : 6 ∣ n
  · let T : Finset ℕ := {t ∈ Finset.range n | 3 * n < 12 * t ∧ 12 * t < 5 * n ∧ 12 * t ≠ 4 * n}
    have hbij : SB.card = ((Finset.univ : Finset (Fin 3)) ×ˢ T).card := by
      symm; refine Finset.card_bij
        (fun p _ k =>
          if k = p.1 then ⟨p.2 % n, Nat.mod_lt _ (by omega)⟩
          else if k = p.1 + 1 then ⟨(p.2 + n / 3) % n, Nat.mod_lt _ (by omega)⟩
          else ⟨(p.2 + n / 6) % n, Nat.mod_lt _ (by omega)⟩)
        (fun p hp => by
          obtain ⟨htn, g3, g5, n4⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
          refine (hchar _).mpr ⟨h6, p.1, p.2, g3, g5, n4, ?_, ?_, ?_⟩ <;>
            (rcases p with ⟨g, t⟩; fin_cases g <;> simp [Nat.mod_eq_of_lt (show t < n by omega),
              Nat.mod_eq_of_lt (show t + n / 3 < n by omega),
              Nat.mod_eq_of_lt (show t + n / 6 < n by omega)]))
        (fun p₁ h₁ p₂ h₂ he => by
          obtain ⟨_, g31, g51, _⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h₁).2
          obtain ⟨_, g32, g52, _⟩ := Finset.mem_filter.mp (Finset.mem_product.mp h₂).2
          have hk : ∀ k, (if k = p₁.1 then p₁.2 else if k = p₁.1 + 1 then p₁.2 + n / 3
              else p₁.2 + n / 6) =
              (if k = p₂.1 then p₂.2 else if k = p₂.1 + 1 then p₂.2 + n / 3
              else p₂.2 + n / 6) := fun k => by
            have := congrArg Fin.val (congrFun he k)
            split_ifs at this ⊢ <;> dsimp only at this <;>
              (repeat rw [Nat.mod_eq_of_lt (by omega)] at this) <;> exact this
          have k0 := hk 0; have k1 := hk 1; have k2 := hk 2
          rcases p₁ with ⟨g₁, t₁⟩; rcases p₂ with ⟨g₂, t₂⟩
          fin_cases g₁ <;> fin_cases g₂ <;> simp at k0 k1 k2 ⊢ <;> omega)
        (fun j hj => by
          obtain ⟨_, g, t, g3, g5, n4, e0, e1, e2⟩ := (hchar j).mp hj
          refine ⟨(g, t), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), g3, g5, n4⟩⟩,
            funext fun k => Fin.ext ?_⟩
          have mt0 := Nat.mod_eq_of_lt (show t < n by omega)
          have mt1 := Nat.mod_eq_of_lt (show t + n / 3 < n by omega)
          have mt2 := Nat.mod_eq_of_lt (show t + n / 6 < n by omega)
          fin_cases g <;> fin_cases k <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
              ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq, mt0, mt1, mt2] at e0 e1 e2 ⊢ <;>
            first | exact e0.symm | exact e1.symm | exact e2.symm)
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    let T' : Finset ℕ := {t ∈ Finset.range n | 3 * n < 12 * t ∧ 12 * t < 5 * n}
    have hT' : T'.card = (5 * n - 1) / 12 - 3 * n / 12 :=
      card_mul_Ioo (by norm_num) (by omega) (by omega)
    have heq : T = T'.erase (n / 3) := by
      ext t; simp only [T, T', Finset.mem_erase, Finset.mem_filter, Finset.mem_range]; omega
    have hmem : n / 3 ∈ T' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hcT : T.card = (5 * n - 1) / 12 - 3 * n / 12 - 1 := by
      rw [heq, Finset.card_erase_of_mem hmem, hT']
    rw [hcT]
    by_cases h12 : n % 12 = 0
    · rw [if_pos h12]; omega
    · rw [if_neg h12, if_pos (show n % 12 = 6 by omega)]; omega
  · rw [if_neg (show n % 12 ≠ 0 by omega), if_neg (show n % 12 ≠ 6 by omega)]
    exact Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun j hj => h6 ((hchar j).mp hj).1)

private lemma isB1_disj_A2 {n : ℕ} (hn : 2 ≤ n) (j : Fin 3 → Fin n)
    (_ht : tripleOk n j) (hb : isB1 n j) : ¬ isA2 n j := by
  rintro ⟨⟨a, ha⟩, hnA1⟩
  obtain ⟨h3, hrel, _⟩ := hb
  dsimp only [isA2At] at ha
  have hq0 : psiOf n j 0 < n := Nat.mod_lt _ (by omega)
  have hq1 : psiOf n j 1 < n := Nat.mod_lt _ (by omega)
  have hq2 : psiOf n j 2 < n := Nat.mod_lt _ (by omega)
  rcases ha with ⟨_, hd⟩
  have hdiff : ∀ u v : ℕ, u < n → v < n → 2 * ((u + n - v) % n) = n →
      (u = (v + n / 3) % n ∨ u = (v + 2 * (n / 3)) % n) → False := fun u v hu hv h2 h1 => by
    have l2 : 2 * u = 2 * v + n ∨ 2 * v = 2 * u + n := by
      rw [mod_lt4 (by omega)] at h2; split_ifs at h2 <;> omega
    clear h2
    rcases h1 with e | e <;> (rw [mod_lt4 (by omega)] at e; split_ifs at e <;> omega)
  have h12 : psiOf n j 1 = (psiOf n j 2 + 2 * (n / 3)) % n ∨
      psiOf n j 1 = (psiOf n j 2 + n / 3) % n := by
    clear hd hnA1
    rcases hrel with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · left
      have l1 : psiOf n j 1 = psiOf n j 0 + n / 3 ∨ psiOf n j 1 + n = psiOf n j 0 + n / 3 := by
        rw [mod_lt4 (by omega)] at r1; split_ifs at r1 <;> omega
      have l2 : psiOf n j 2 = psiOf n j 0 + 2 * (n / 3) ∨
          psiOf n j 2 + n = psiOf n j 0 + 2 * (n / 3) := by
        rw [mod_lt4 (by omega)] at r2; split_ifs at r2 <;> omega
      clear r1 r2; rw [mod_lt4 (by omega)]; split_ifs <;> omega
    · right
      have l1 : psiOf n j 1 = psiOf n j 0 + 2 * (n / 3) ∨
          psiOf n j 1 + n = psiOf n j 0 + 2 * (n / 3) := by
        rw [mod_lt4 (by omega)] at r1; split_ifs at r1 <;> omega
      have l2 : psiOf n j 2 = psiOf n j 0 + n / 3 ∨ psiOf n j 2 + n = psiOf n j 0 + n / 3 := by
        rw [mod_lt4 (by omega)] at r2; split_ifs at r2 <;> omega
      clear r1 r2; rw [mod_lt4 (by omega)]; split_ifs <;> omega
  fin_cases a
  · exact hdiff _ _ hq1 hq2 hd h12.symm
  · exact hdiff _ _ hq2 hq0 hd (hrel.imp And.right And.right).symm
  · have h01 : psiOf n j 0 = (psiOf n j 1 + 2 * (n / 3)) % n ∨
        psiOf n j 0 = (psiOf n j 1 + n / 3) % n := by
      clear hd h12 hnA1
      rcases hrel with ⟨r1, _⟩ | ⟨r1, _⟩
      · left; rw [mod_lt4 (by omega)] at r1 ⊢; split_ifs at r1 ⊢ <;> omega
      · right; rw [mod_lt4 (by omega)] at r1 ⊢; split_ifs at r1 ⊢ <;> omega
    exact hdiff _ _ hq0 hq1 hd h01.symm

private def sporSeed (idx : Fin 8) (k : Fin 3) : ℕ :=
  match idx, k with
  | 0, 0 => 8 | 0, 1 => 44 | 0, 2 => 27
  | 1, 0 => 28 | 1, 1 => 16 | 1, 2 => 39
  | 2, 0 => 32 | 2, 1 => 26 | 2, 2 => 33
  | 3, 0 => 52 | 3, 1 => 34 | 3, 2 => 21
  | 4, 0 => 22 | 4, 1 => 46 | 4, 2 => 33
  | 5, 0 => 28 | 5, 1 => 34 | 5, 2 => 27
  | 6, 0 => 32 | 6, 1 => 14 | 6, 2 => 51
  | 7, 0 => 38 | 7, 1 => 26 | 7, 2 => 9

private def sporD3 (g : Fin 6) (t : Fin 3 → ℕ) (k : Fin 3) : ℕ :=
  match g, k with
  | 0, 0 => t 0 | 0, 1 => t 1 | 0, 2 => t 2
  | 1, 0 => t 1 | 1, 1 => t 2 | 1, 2 => t 0
  | 2, 0 => t 2 | 2, 1 => t 0 | 2, 2 => t 1
  | 3, 0 => 60 - t 0 | 3, 1 => 60 - t 2 | 3, 2 => 60 - t 1
  | 4, 0 => 60 - t 2 | 4, 1 => 60 - t 1 | 4, 2 => 60 - t 0
  | 5, 0 => 60 - t 1 | 5, 1 => 60 - t 0 | 5, 2 => 60 - t 2

private def pb60 (a b : ℕ) : Bool :=
  (Nat.ble a 24 && (Nat.ble 36 b || Nat.blt (b + 20) a)) ||
  (Nat.ble 26 a && Nat.ble a 54 && !Nat.beq a 35 && Nat.blt a (b + 20) && Nat.ble b 34) ||
  (Nat.ble 56 a && Nat.ble 36 b && Nat.blt (b + 20) a)

private lemma pb60_of_pair {a b : Fin 60} (h : pairOk 60 a b) : pb60 a.val b.val = true := by
  have m := (pairOk_iff_lin a b).mp h
  have h35 : ∀ u : ℕ, u ≠ 35 → (!Nat.beq u 35) = true := fun u hu => by
    cases e : Nat.beq u 35 with
    | false => rfl
    | true => exact (hu (Nat.beq_eq.mp e)).elim
  simp only [pb60, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  rcases (show a.val ≤ 24 ∨ (26 ≤ a.val ∧ a.val ≤ 54 ∧ a.val ≠ 35) ∨ 56 ≤ a.val by omega) with
    g | g | g
  · exact Or.inl (Or.inl ⟨g, by omega⟩)
  · exact Or.inl (Or.inr ⟨⟨⟨⟨g.1, g.2.1⟩, h35 _ g.2.2⟩, by omega⟩, by omega⟩)
  · exact Or.inr ⟨⟨g, by omega⟩, by omega⟩

private lemma mod60_pair_solve {a b c r1 r2 : ℕ} (ha : a < 60) (hb : b < 60) (hc : c < 60)
    (r1_lt : r1 < 60) (r2_lt : r2 < 60) (hpar : (r1 + r2) % 2 = 0)
    (e1 : (c + a + 60 - b) % 60 = r1) (e2 : (a + b + 60 - c) % 60 = r2) :
    a = (r1 + r2) % 60 / 2 ∨ a = (r1 + r2) % 60 / 2 + 30 := by
  rw [psi_val hb hc ha] at e1; rw [psi_val hc ha hb] at e2
  have u1 : c + a + 60 = b + r1 ∨ c + a = b + r1 ∨ c + a = b + r1 + 60 := by
    split_ifs at e1 <;> omega
  have u2 : a + b + 60 = c + r2 ∨ a + b = c + r2 ∨ a + b = c + r2 + 60 := by
    split_ifs at e2 <;> omega
  clear e1 e2
  have h2 : 2 * a = (r1 + r2) % 60 ∨ 2 * a = (r1 + r2) % 60 + 60 := by
    by_cases h : r1 + r2 < 60
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show (r1 + r2) % 60 = r1 + r2 - 60 by omega]; omega
  omega

private lemma spor_four_lifts {x y z r0 r1 r2 a b : ℕ}
    (hx : x < 60) (hy : y < 60) (hz : z < 60)
    (hr0 : r0 < 60) (hr1 : r1 < 60) (hr2 : r2 < 60)
    (hp1 : (r1 + r2) % 2 = 0) (hp2 : (r2 + r0) % 2 = 0)
    (ha : (r1 + r2) % 60 / 2 = a) (hb : (r2 + r0) % 60 / 2 = b)
    (e0 : (y + z + 60 - x) % 60 = r0) (e1 : (z + x + 60 - y) % 60 = r1)
    (e2 : (x + y + 60 - z) % 60 = r2) :
    (x = a ∧ y = b ∧ z = (a + b + 60 - r2) % 60) ∨
    (x = a ∧ y = b + 30 ∧ z = (a + (b + 30) + 60 - r2) % 60) ∨
    (x = a + 30 ∧ y = b ∧ z = (a + 30 + b + 60 - r2) % 60) ∨
    (x = a + 30 ∧ y = b + 30 ∧ z = (a + 30 + (b + 30) + 60 - r2) % 60) := by
  have sx := mod60_pair_solve hx hy hz hr1 hr2 hp1 e1 e2
  have sy := mod60_pair_solve hy hz hx hr2 hr0 hp2 e2 e0
  rw [ha] at sx; rw [hb] at sy
  have ez : z = (x + y + 60 - r2) % 60 := by
    rw [psi_val hz hx hy] at e2
    have : x + y + 60 = z + r2 ∨ x + y = z + r2 ∨ x + y = z + r2 + 60 := by
      split_ifs at e2 <;> omega
    clear e0 e1 e2 sx sy; omega
  rcases sx with rfl | rfl <;> rcases sy with rfl | rfl
  · exact Or.inl ⟨rfl, rfl, ez⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl, ez⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ez⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ez⟩))

private lemma b3_eq {x y z a b c : ℕ}
    (h : (Nat.beq x a && Nat.beq y b && Nat.beq z c) = true) : x = a ∧ y = b ∧ z = c := by
  have : (Nat.beq x a = true ∧ Nat.beq y b = true) ∧ Nat.beq z c = true := by
    simpa only [Bool.and_eq_true] using h
  exact ⟨Nat.beq_eq.mp this.1.1, Nat.beq_eq.mp this.1.2, Nat.beq_eq.mp this.2⟩

private lemma b4_or {p q r s : Bool} (h : (p || q || r || s) = true) :
    p = true ∨ q = true ∨ r = true ∨ s = true := by
  cases p with
  | true => exact Or.inl rfl
  | false => cases q with
    | true => exact Or.inr (Or.inl rfl)
    | false => cases r with
      | true => exact Or.inr (Or.inr (Or.inl rfl))
      | false => exact Or.inr (Or.inr (Or.inr h))

private def sporSeedB : Bool → ℕ → ℕ → ℕ → Bool
  | true, x, y, z =>
    (Nat.beq x 8 && Nat.beq y 44 && Nat.beq z 27) ||
    (Nat.beq x 28 && Nat.beq y 16 && Nat.beq z 39) ||
    (Nat.beq x 32 && Nat.beq y 26 && Nat.beq z 33) ||
    (Nat.beq x 52 && Nat.beq y 34 && Nat.beq z 21)
  | false, x, y, z =>
    (Nat.beq x 22 && Nat.beq y 46 && Nat.beq z 33) ||
    (Nat.beq x 28 && Nat.beq y 34 && Nat.beq z 27) ||
    (Nat.beq x 32 && Nat.beq y 14 && Nat.beq z 51) ||
    (Nat.beq x 38 && Nat.beq y 26 && Nat.beq z 9)

private lemma spor_chk {pos : Bool} {a b c : ℕ} (p1 : pb60 a b = true) (p2 : pb60 b c = true)
    (p3 : pb60 c a = true)
    (h : (!(pb60 a b && pb60 b c && pb60 c a) || sporSeedB pos a b c) = true) :
    sporSeedB pos a b c = true := by
  rw [p1, p2, p3] at h; exact h

private lemma spor_seed_pos (x y z : ℕ) (hx : x < 60) (hy : y < 60) (hz : z < 60)
    (q0 : (y + z + 60 - x) % 60 = 3 ∨ (y + z + 60 - x) % 60 = 27)
    (q1 : (z + x + 60 - y) % 60 = 39 ∨ (z + x + 60 - y) % 60 = 51)
    (q2 : (x + y + 60 - z) % 60 = 5 ∨ (x + y + 60 - z) % 60 = 25)
    (htr : tripleOk 60 (fun | 0 => ⟨x, hx⟩ | 1 => ⟨y, hy⟩ | 2 => ⟨z, hz⟩)) :
    (x = 8 ∧ y = 44 ∧ z = 27) ∨ (x = 28 ∧ y = 16 ∧ z = 39) ∨
    (x = 32 ∧ y = 26 ∧ z = 33) ∨ (x = 52 ∧ y = 34 ∧ z = 21) := by
  suffices hs : sporSeedB true x y z = true by
    rcases b4_or hs with h | h | h | h
    · exact Or.inl (b3_eq h)
    · exact Or.inr (Or.inl (b3_eq h))
    · exact Or.inr (Or.inr (Or.inl (b3_eq h)))
    · exact Or.inr (Or.inr (Or.inr (b3_eq h)))
  have p1 := pb60_of_pair htr.1; have p2 := pb60_of_pair htr.2.1; have p3 := pb60_of_pair htr.2.2
  dsimp only at p1 p2 p3; clear htr
  rcases q0 with e0 | e0 <;> rcases q1 with e1 | e1 <;> rcases q2 with e2 | e2 <;>
    (have h4 := spor_four_lifts hx hy hz (by norm_num) (by norm_num) (by norm_num)
       (by norm_num) (by norm_num) rfl rfl e0 e1 e2
     clear e0 e1 e2 hx hy hz
     rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
       exact spor_chk p1 p2 p3 rfl)

private lemma spor_seed_neg (x y z : ℕ) (hx : x < 60) (hy : y < 60) (hz : z < 60)
    (q0 : (y + z + 60 - x) % 60 = 33 ∨ (y + z + 60 - x) % 60 = 57)
    (q1 : (z + x + 60 - y) % 60 = 9 ∨ (z + x + 60 - y) % 60 = 21)
    (q2 : (x + y + 60 - z) % 60 = 35 ∨ (x + y + 60 - z) % 60 = 55)
    (htr : tripleOk 60 (fun | 0 => ⟨x, hx⟩ | 1 => ⟨y, hy⟩ | 2 => ⟨z, hz⟩)) :
    (x = 22 ∧ y = 46 ∧ z = 33) ∨ (x = 28 ∧ y = 34 ∧ z = 27) ∨
    (x = 32 ∧ y = 14 ∧ z = 51) ∨ (x = 38 ∧ y = 26 ∧ z = 9) := by
  suffices hs : sporSeedB false x y z = true by
    rcases b4_or hs with h | h | h | h
    · exact Or.inl (b3_eq h)
    · exact Or.inr (Or.inl (b3_eq h))
    · exact Or.inr (Or.inr (Or.inl (b3_eq h)))
    · exact Or.inr (Or.inr (Or.inr (b3_eq h)))
  have p1 := pb60_of_pair htr.1; have p2 := pb60_of_pair htr.2.1; have p3 := pb60_of_pair htr.2.2
  dsimp only at p1 p2 p3; clear htr
  rcases q0 with e0 | e0 <;> rcases q1 with e1 | e1 <;> rcases q2 with e2 | e2 <;>
    (have h4 := spor_four_lifts hx hy hz (by norm_num) (by norm_num) (by norm_num)
       (by norm_num) (by norm_num) rfl rfl e0 e1 e2
     clear e0 e1 e2 hx hy hz
     rcases h4 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
       exact spor_chk p1 p2 p3 rfl)

private lemma spor_pair_refl (u v : ℕ) (u0 : 0 < u) (hu : u < 60) (v0 : 0 < v) (hv : v < 60)
    (hv25 : v ≠ 25) (h : pairOk 60 ⟨u, hu⟩ ⟨v, hv⟩) :
    pairOk 60 ⟨60 - v, by omega⟩ ⟨60 - u, by omega⟩ := by
  rw [pairOk_iff_lin] at h ⊢; dsimp only at h ⊢
  rcases h with h | h | h | h | h
  · by_cases g : 60 - v < 20
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inl (by omega)⟩)
  · rcases h.2.2.2 with w | w
    · by_cases g : 60 - v < 20
      · exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inl (by omega)⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
  · by_cases g : 60 - v < 35
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩)))
  · by_cases g : 60 - v < 35
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩)))
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inr (by omega)⟩)

private lemma sporSeed_bd (idx : Fin 8) (k : Fin 3) :
    0 < sporSeed idx k ∧ sporSeed idx k < 60 ∧ sporSeed idx k ≠ 25 := by
  have : (Nat.blt 0 (sporSeed idx k) && Nat.blt (sporSeed idx k) 60 &&
    !Nat.beq (sporSeed idx k) 25) = true := by fin_cases idx <;> fin_cases k <;> rfl
  have h25 : ∀ m : ℕ, (!Nat.beq m 25) = true → m ≠ 25 := fun m hm e => by subst e; cases hm
  simp only [Bool.and_eq_true, Nat.blt_eq] at this
  exact ⟨this.1.1, this.1.2, h25 _ this.2⟩

private lemma sporD3_lt (g : Fin 6) (idx : Fin 8) (k : Fin 3) :
    sporD3 g (sporSeed idx) k < 60 := by
  have b0 := sporSeed_bd idx 0; have b1 := sporSeed_bd idx 1; have b2 := sporSeed_bd idx 2
  fin_cases g <;> fin_cases k <;> dsimp only [sporD3] <;> omega

private lemma sporD3_tripleOk (g : Fin 6) (idx : Fin 8) :
    tripleOk 60 (fun k => ⟨sporD3 g (sporSeed idx) k, sporD3_lt g idx k⟩) := by
  have h0 : tripleOk 60 (fun k => ⟨sporSeed idx k, (sporSeed_bd idx k).2.1⟩) := by
    have ok : ∀ x y : Fin 60, (x.val < 20 ∧ 35 < y.val ∧ y.val < x.val + 40) ∨
        (20 ≤ x.val ∧ x.val < 25 ∧ y.val ≠ 35 ∧ 35 < y.val) ∨
        (25 < x.val ∧ x.val < 55 ∧ x.val ≠ 35 ∧ y.val ≠ 25 ∧ x.val < y.val + 20 ∧ y.val < 35) →
        pairOk 60 x y := fun x y h => by rw [pairOk_iff_lin]; omega
    fin_cases idx <;>
      exact ⟨ok _ _ (by norm_num [sporSeed]), ok _ _ (by norm_num [sporSeed]),
        ok _ _ (by norm_num [sporSeed])⟩
  have rf : ∀ a b : Fin 3, pairOk 60 ⟨sporSeed idx a, (sporSeed_bd idx a).2.1⟩
      ⟨sporSeed idx b, (sporSeed_bd idx b).2.1⟩ →
      pairOk 60 ⟨60 - sporSeed idx b, by have := sporSeed_bd idx b; omega⟩
        ⟨60 - sporSeed idx a, by have := sporSeed_bd idx a; omega⟩ := fun a b h =>
    spor_pair_refl _ _ (sporSeed_bd idx a).1 (sporSeed_bd idx a).2.1
      (sporSeed_bd idx b).1 (sporSeed_bd idx b).2.1 (sporSeed_bd idx b).2.2 h
  fin_cases g
  · exact h0
  · exact ⟨h0.2.1, h0.2.2, h0.1⟩
  · exact ⟨h0.2.2, h0.1, h0.2.1⟩
  · exact ⟨rf 2 0 h0.2.2, rf 1 2 h0.2.1, rf 0 1 h0.1⟩
  · exact ⟨rf 1 2 h0.2.1, rf 0 1 h0.1, rf 2 0 h0.2.2⟩
  · exact ⟨rf 0 1 h0.1, rf 2 0 h0.2.2, rf 1 2 h0.2.1⟩

private lemma sporD3_psi_ok (g : Fin 6) (idx : Fin 8) :
    let f : Fin 3 → Fin 60 := fun m => ⟨sporD3 g (sporSeed idx) m, sporD3_lt g idx m⟩
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (((psiOf 60 f a = 3 ∨ psiOf 60 f a = 27) ∧ (psiOf 60 f b = 39 ∨ psiOf 60 f b = 51) ∧
        (psiOf 60 f c = 5 ∨ psiOf 60 f c = 25)) ∨
       ((psiOf 60 f a = 33 ∨ psiOf 60 f a = 57) ∧ (psiOf 60 f b = 9 ∨ psiOf 60 f b = 21) ∧
        (psiOf 60 f c = 35 ∨ psiOf 60 f c = 55))) := by
  have ne01 : (0 : Fin 3) ≠ 1 := by simp
  have ne02 : (0 : Fin 3) ≠ 2 := by simp
  have ne12 : (1 : Fin 3) ≠ 2 := by simp
  have ok : ∀ x y z : ℕ,
      (((Nat.beq x 3 || Nat.beq x 27) && (Nat.beq y 39 || Nat.beq y 51) &&
        (Nat.beq z 5 || Nat.beq z 25)) ||
       ((Nat.beq x 33 || Nat.beq x 57) && (Nat.beq y 9 || Nat.beq y 21) &&
        (Nat.beq z 35 || Nat.beq z 55))) = true →
      ((x = 3 ∨ x = 27) ∧ (y = 39 ∨ y = 51) ∧ (z = 5 ∨ z = 25)) ∨
      ((x = 33 ∨ x = 57) ∧ (y = 9 ∨ y = 21) ∧ (z = 35 ∨ z = 55)) := by
    intro _ _ _; simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, and_assoc]; exact id
  fin_cases g
  · refine ⟨0, 1, 2, ne01, ne02, ne12, ?_⟩; fin_cases idx <;> exact ok _ _ _ rfl
  · refine ⟨2, 0, 1, ne02.symm, ne12.symm, ne01, ?_⟩
    fin_cases idx <;> exact ok _ _ _ rfl
  · refine ⟨1, 2, 0, ne12, ne01.symm, ne02.symm, ?_⟩
    fin_cases idx <;> exact ok _ _ _ rfl
  · refine ⟨0, 2, 1, ne02, ne01, ne12.symm, ?_⟩; fin_cases idx <;> exact ok _ _ _ rfl
  · refine ⟨2, 1, 0, ne12.symm, ne02.symm, ne01.symm, ?_⟩
    fin_cases idx <;> exact ok _ _ _ rfl
  · refine ⟨1, 0, 2, ne01.symm, ne12, ne02, ?_⟩; fin_cases idx <;> exact ok _ _ _ rfl

private def sporGInv (u : Fin 3 → ℕ) : Fin 6 :=
  if u 2 % 2 = 1 then if u 0 % 10 = 2 ∨ u 0 % 10 = 8 then 0 else 5
  else if u 1 % 2 = 1 then if u 0 % 10 = 4 ∨ u 0 % 10 = 6 then 1 else 3
  else if u 1 % 10 = 2 ∨ u 1 % 10 = 8 then 2 else 4

private def sporSeedInv (a b : ℕ) : Fin 8 :=
  match 100 * a + b with
  | 844 => 0 | 2816 => 1 | 3226 => 2 | 5234 => 3 | 2246 => 4 | 2834 => 5 | 3214 => 6 | _ => 7

private lemma sporD3_inj :
    Function.Injective (fun p : Fin 6 × Fin 8 => sporD3 p.1 (sporSeed p.2)) := by
  have hg_inv : ∀ (g : Fin 6) (i : Fin 8), sporGInv (sporD3 g (sporSeed i)) = g := fun g i => by
    fin_cases g <;> fin_cases i <;> rfl
  have hi_inv : ∀ i : Fin 8, sporSeedInv (sporSeed i 0) (sporSeed i 1) = i := fun i => by
    fin_cases i <;> rfl
  rintro ⟨g₁, i₁⟩ ⟨g₂, i₂⟩ h
  dsimp only at h
  have hg : g₁ = g₂ := by rw [← hg_inv g₁ i₁, h, hg_inv g₂ i₂]
  subst hg
  have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2
  have b10 := (sporSeed_bd i₁ 0).2.1; have b20 := (sporSeed_bd i₂ 0).2.1
  have b11 := (sporSeed_bd i₁ 1).2.1; have b21 := (sporSeed_bd i₂ 1).2.1
  have b12 := (sporSeed_bd i₁ 2).2.1; have b22 := (sporSeed_bd i₂ 2).2.1
  have hs : sporSeed i₁ 0 = sporSeed i₂ 0 ∧ sporSeed i₁ 1 = sporSeed i₂ 1 := by
    clear h hg_inv hi_inv; fin_cases g₁ <;> dsimp only [sporD3] at e0 e1 e2 <;> omega
  exact Prod.ext rfl (by rw [← hi_inv i₁, hs.1, hs.2, hi_inv i₂])

private lemma fin3_cover {a b c : Fin 3} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (m : Fin 3) :
    m = a ∨ m = b ∨ m = c := by
  have := a.isLt; have := b.isLt; have := c.isLt; have := m.isLt
  have := Fin.val_ne_of_ne ab; have := Fin.val_ne_of_ne ac; have := Fin.val_ne_of_ne bc
  simp only [Fin.ext_iff]; omega

private lemma pok60_from0 {b : ℕ} (hb : b < 60) (h : pairOk 60 ⟨0, by norm_num⟩ ⟨b, hb⟩) :
    35 < b ∧ b < 40 := by
  have p := (pairOk_iff_lin ⟨0, by norm_num⟩ ⟨b, hb⟩).mp h; dsimp only at p; clear h; omega

private lemma pok60_to0 {a : ℕ} (ha : a < 60) (h : pairOk 60 ⟨a, ha⟩ ⟨0, by norm_num⟩) :
    20 < a ∧ a < 25 := by
  have p := (pairOk_iff_lin ⟨a, ha⟩ ⟨0, by norm_num⟩).mp h; dsimp only at p; clear h; omega

private lemma card_C {n : ℕ} (hn : 2 ≤ n) :
    (by classical exact ({j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) |
      tripleOk n j ∧ isC n j}).card) = if 60 ∣ n then 48 else 0 := by
  classical
  let SC : Finset (Fin 3 → Fin n) := {j ∈ Finset.univ | tripleOk n j ∧ isC n j}
  by_cases h60 : 60 ∣ n
  · rw [if_pos h60]
    let s : ℕ := n / 60
    have hns : n = 60 * s := by dsimp only [s]; omega
    have hs0 : 0 < s := by omega
    let mk60 : (Fin 3 → ℕ) → (Fin 3 → Fin n) := fun t k => ⟨(t k % 60) * s, by
      have := Nat.mod_lt (t k) (by norm_num : 0 < 60); nlinarith⟩
    have hseed_pos := spor_seed_pos
    have hseed_neg := spor_seed_neg
    have hrefl60 : ∀ (x y z : ℕ) (x0 : 0 < x) (hx : x < 60) (y0 : 0 < y) (hy : y < 60)
        (z0 : 0 < z) (hz : z < 60),
        x ≠ 25 → x ≠ 35 → y ≠ 25 → y ≠ 35 → z ≠ 25 → z ≠ 35 →
        tripleOk 60 (fun k => match k with | 0 => ⟨x, hx⟩ | 1 => ⟨y, hy⟩ | 2 => ⟨z, hz⟩) →
        tripleOk 60 (fun k => match k with
          | 0 => ⟨60 - x, by omega⟩ | 1 => ⟨60 - z, by omega⟩ | 2 => ⟨60 - y, by omega⟩) := by
      rintro x y z x0 hx y0 hy z0 hz _ _ _ _ _ _ ⟨p1, p2, p3⟩
      have nx : x ≠ 25 := by have := p1.1; dsimp only at this; omega
      have ny : y ≠ 25 := by have := p2.1; dsimp only at this; omega
      have nz : z ≠ 25 := by have := p3.1; dsimp only at this; omega
      exact ⟨spor_pair_refl z x z0 hz x0 hx nx p3, spor_pair_refl y z y0 hy z0 hz nz p2,
        spor_pair_refl x y x0 hx y0 hy ny p1⟩
    have hscale_tr : ∀ (t : Fin 3 → ℕ) (ht : ∀ k, t k < 60),
        tripleOk n (mk60 t) ↔ tripleOk 60 (fun k => ⟨t k, ht k⟩) := by
      intro t ht
      have h0 := ht 0; have h1 := ht 1; have h2 := ht 2
      have hm : ∀ k, (mk60 t k).val = t k * s := fun k => by
        dsimp only [mk60]; rw [Nat.mod_eq_of_lt (ht k)]
      have hp : ∀ a b : Fin 3, pairOk n (mk60 t a) (mk60 t b) ↔
          pairOk 60 ⟨t a, ht a⟩ ⟨t b, ht b⟩ := by
        intro a b; have ha := ht a; have hb := ht b
        rw [pairOk_iff_lin, pairOk_iff_lin]; dsimp only; rw [hm a, hm b, hns]
        have mul_s : ∀ u v : ℕ, u * s = v * s ↔ u = v := fun u v =>
          ⟨fun e => Nat.eq_of_mul_eq_mul_right hs0 e, fun e => e ▸ rfl⟩
        have lt_s : ∀ u v : ℕ, u * s < v * s ↔ u < v := fun u v =>
          ⟨fun e => lt_of_mul_lt_mul_right e (Nat.zero_le s),
           fun e => Nat.mul_lt_mul_of_pos_right e hs0⟩
        have le_s : ∀ u v : ℕ, u * s ≤ v * s ↔ u ≤ v := fun u v =>
          ⟨fun e => Nat.le_of_mul_le_mul_right e hs0, fun e => Nat.mul_le_mul_right s e⟩
        simp only [ne_eq, ← mul_assoc, ← Nat.add_mul, ← Nat.sub_mul, mul_s, lt_s, le_s]
      exact and_congr (hp 0 1) (and_congr (hp 1 2) (hp 2 0))
    have hscale_psi : ∀ (t : Fin 3 → ℕ) (ht : ∀ k, t k < 60) (k : Fin 3),
        psiOf n (mk60 t) k = psiOf 60 (fun m => ⟨t m, ht m⟩) k * s := by
      intro t ht k
      dsimp only [psiOf, mk60]
      rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _), hns,
        show t (k + 1) * s + t (k + 2) * s + 60 * s - t k * s =
          (t (k + 1) + t (k + 2) + 60 - t k) * s by
          rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_mul],
        Nat.mul_mod_mul_right]
    have hbij : SC.card = Fintype.card (Fin 6 × Fin 8) := by
      rw [← Finset.card_univ]; symm
      refine Finset.card_bij (fun p _ => mk60 (sporD3 p.1 (sporSeed p.2))) ?_ ?_ ?_
      · rintro ⟨g, idx⟩ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hscale_tr _ (sporD3_lt g idx)).mpr (sporD3_tripleOk g idx), h60, ?_⟩
        obtain ⟨a, b, c, ab, ac, bc, hm⟩ := sporD3_psi_ok g idx
        have hps := hscale_psi _ (sporD3_lt g idx)
        refine ⟨a, b, c, ab, ac, bc, ?_⟩
        rw [hps a, hps b, hps c]
        rcases hm with ⟨u, v, w⟩ | ⟨u, v, w⟩
        · exact Or.inl ⟨u.imp (fun e => by rw [e]) (fun e => by rw [e]),
            v.imp (fun e => by rw [e]) (fun e => by rw [e]),
            w.imp (fun e => by rw [e]) (fun e => by rw [e])⟩
        · exact Or.inr ⟨u.imp (fun e => by rw [e]) (fun e => by rw [e]),
            v.imp (fun e => by rw [e]) (fun e => by rw [e]),
            w.imp (fun e => by rw [e]) (fun e => by rw [e])⟩
      · rintro ⟨g₁, i₁⟩ _ ⟨g₂, i₂⟩ _ heq
        exact sporD3_inj (funext fun k => by
          have ek := congrArg Fin.val (congrFun heq k)
          dsimp only [mk60] at ek
          rw [Nat.mod_eq_of_lt (sporD3_lt g₁ i₁ k), Nat.mod_eq_of_lt (sporD3_lt g₂ i₂ k)] at ek
          exact Nat.eq_of_mul_eq_mul_right hs0 ek)
      · intro j hj
        obtain ⟨htr, _, a, b, c, ab, ac, bc, hmem⟩ := (Finset.mem_filter.mp hj).2
        have hdvd : ∀ k : Fin 3, s ∣ (j k).val := by
          have hodd : ∀ m : Fin 3, ∃ d : ℕ, psiOf n j m = (2 * d + 1) * s := by
            have mk (u c' : ℕ) (hc : c' = 2 * (c' / 2) + 1) (e : u = c' * s) :
                ∃ d, u = (2 * d + 1) * s := ⟨c' / 2, by rwa [← hc]⟩
            have oa : ∃ d, psiOf n j a = (2 * d + 1) * s := by
              rcases hmem with ⟨e | e, _, _⟩ | ⟨e | e, _, _⟩ <;> exact mk _ _ (by norm_num) e
            have ob : ∃ d, psiOf n j b = (2 * d + 1) * s := by
              rcases hmem with ⟨_, e | e, _⟩ | ⟨_, e | e, _⟩ <;> exact mk _ _ (by norm_num) e
            have oc : ∃ d, psiOf n j c = (2 * d + 1) * s := by
              rcases hmem with ⟨_, _, e | e⟩ | ⟨_, _, e | e⟩ <;> exact mk _ _ (by norm_num) e
            intro m; rcases fin3_cover ab ac bc m with rfl | rfl | rfl <;> assumption
          clear hmem; intro k
          rcases hodd (k + 1) with ⟨d1, e1⟩; rcases hodd (k + 2) with ⟨d2, e2⟩
          have k1 : psiOf n j (k + 1) =
              ((j (k + 2)).val + (j k).val + n - (j (k + 1)).val) % n := by fin_cases k <;> rfl
          have k2 : psiOf n j (k + 2) =
              ((j k).val + (j (k + 1)).val + n - (j (k + 2)).val) % n := by fin_cases k <;> rfl
          have e1' := k1.trans (psi_val (j (k + 1)).isLt (j (k + 2)).isLt (j k).isLt)
          have e2' := k2.trans (psi_val (j (k + 2)).isLt (j k).isLt (j (k + 1)).isLt)
          have hlin : 2 * (j k).val = psiOf n j (k + 1) + psiOf n j (k + 2) ∨
              2 * (j k).val = psiOf n j (k + 1) + psiOf n j (k + 2) + n ∨
              2 * (j k).val + n = psiOf n j (k + 1) + psiOf n j (k + 2) := by
            split_ifs at e1' e2' <;> omega
          rcases hlin with hl | hl | hl
          · exact ⟨d1 + d2 + 1, by
              have : 2 * (j k).val = 2 * (s * (d1 + d2 + 1)) := by rw [hl, e1, e2]; ring
              omega⟩
          · exact ⟨d1 + d2 + 31, by
              have : 2 * (j k).val = 2 * (s * (d1 + d2 + 31)) := by rw [hl, e1, e2, hns]; ring
              omega⟩
          · exact ⟨d1 + d2 + 1 - 30, by
              have hge : 30 ≤ d1 + d2 + 1 := by
                have : 60 * s ≤ 2 * (d1 + d2 + 1) * s := by
                  have : (2 * d1 + 1) * s + (2 * d2 + 1) * s = 2 * (d1 + d2 + 1) * s := by ring
                  omega
                by_contra hlt
                exact absurd (Nat.mul_lt_mul_of_pos_right (show 2 * (d1 + d2 +
                  1) < 60 by omega) hs0)
                  (not_lt.mpr this)
              have : 2 * (j k).val + 60 * s = 2 * (d1 + d2 + 1) * s := by
                rw [← hns, hl, e1, e2]; ring
              zify [hge]; linarith⟩
        let t : Fin 3 → ℕ := fun k => (j k).val / s
        have ht60 : ∀ k, t k < 60 := fun k => by
          have hk := (j k).isLt; have he := Nat.div_mul_cancel (hdvd k)
          dsimp only [t]; by_contra hge
          clear hmem; have := Nat.mul_le_mul_right s (not_lt.mp hge); omega
        have hj_eq : mk60 t = j := funext fun k => Fin.ext (by
          dsimp only [mk60, t]; rw [Nat.mod_eq_of_lt (ht60 k), Nat.div_mul_cancel (hdvd k)])
        have htr60 : tripleOk 60 (fun k => ⟨t k, ht60 k⟩) :=
          (hscale_tr t ht60).mp (hj_eq.symm ▸ htr)
        have hq60 : ∀ k, psiOf 60 (fun m => ⟨t m, ht60 m⟩) k = psiOf n j k / s := fun k => by
          have := hscale_psi t ht60 k; rw [hj_eq] at this
          rw [this, Nat.mul_div_cancel _ hs0]
        have hmem60 :
            (((psiOf 60 (fun m => ⟨t m, ht60 m⟩) a = 3 ∨ psiOf 60 (fun m => ⟨t m, ht60 m⟩) a = 27) ∧
              (psiOf 60 (fun m => ⟨t m, ht60 m⟩) b = 39 ∨ psiOf 60 (fun m => ⟨t m, ht60 m⟩) b =
                51) ∧
              (psiOf 60 (fun m => ⟨t m, ht60 m⟩) c = 5 ∨ psiOf 60 (fun m => ⟨t m, ht60 m⟩) c =
                25)) ∨
             ((psiOf 60 (fun m => ⟨t m, ht60 m⟩) a = 33 ∨ psiOf 60 (fun m => ⟨t m, ht60 m⟩) a =
               57) ∧
              (psiOf 60 (fun m => ⟨t m, ht60 m⟩) b = 9 ∨ psiOf 60 (fun m => ⟨t m, ht60 m⟩) b = 21) ∧
              (psiOf 60 (fun m => ⟨t m, ht60 m⟩) c = 35 ∨ psiOf 60 (fun m => ⟨t m, ht60 m⟩) c =
                55))) := by
          simp only [hq60]
          have hd_eq : ∀ u c' : ℕ, u = c' * s → u / s = c' := fun u c' e => by
            rw [e, Nat.mul_div_cancel _ hs0]
          rcases hmem with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
          · exact Or.inl ⟨e1.imp (hd_eq _ _) (hd_eq _ _), e2.imp (hd_eq _ _) (hd_eq _ _),
              e3.imp (hd_eq _ _) (hd_eq _ _)⟩
          · exact Or.inr ⟨e1.imp (hd_eq _ _) (hd_eq _ _), e2.imp (hd_eq _ _) (hd_eq _ _),
              e3.imp (hd_eq _ _) (hd_eq _ _)⟩
        clear hmem
        have hfind012 : ∀ (x y z : ℕ) (hx : x < 60) (hy : y < 60) (hz : z < 60),
            tripleOk 60 (fun k => match k with | 0 => ⟨x, hx⟩ | 1 => ⟨y, hy⟩ | 2 => ⟨z, hz⟩) →
            ((((y + z + 60 - x) % 60 = 3 ∨ (y + z + 60 - x) % 60 = 27) ∧
              ((z + x + 60 - y) % 60 = 39 ∨ (z + x + 60 - y) % 60 = 51) ∧
              ((x + y + 60 - z) % 60 = 5 ∨ (x + y + 60 - z) % 60 = 25)) ∨
             (((y + z + 60 - x) % 60 = 33 ∨ (y + z + 60 - x) % 60 = 57) ∧
              ((z + x + 60 - y) % 60 = 9 ∨ (z + x + 60 - y) % 60 = 21) ∧
              ((x + y + 60 - z) % 60 = 35 ∨ (x + y + 60 - z) % 60 = 55))) →
            ∃ idx : Fin 8, sporSeed idx 0 = x ∧ sporSeed idx 1 = y ∧ sporSeed idx 2 = z := by
          intro x y z hx hy hz htr' hm'
          rcases hm' with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
          · rcases hseed_pos x y z hx hy hz r0 r1 r2 htr' with h | h | h | h
            · exact ⟨0, by simp [sporSeed, h]⟩
            · exact ⟨1, by simp [sporSeed, h]⟩
            · exact ⟨2, by simp [sporSeed, h]⟩
            · exact ⟨3, by simp [sporSeed, h]⟩
          · rcases hseed_neg x y z hx hy hz r0 r1 r2 htr' with h | h | h | h
            · exact ⟨4, by simp [sporSeed, h]⟩
            · exact ⟨5, by simp [sporSeed, h]⟩
            · exact ⟨6, by simp [sporSeed, h]⟩
            · exact ⟨7, by simp [sporSeed, h]⟩
        have ht_pos : ∀ k, 0 < t k ∧ t k ≠ 25 ∧ t k ≠ 35 := by
          have hp0 : ∀ k, pairOk 60 ⟨t k, ht60 k⟩ ⟨t (k + 1), ht60 (k + 1)⟩ :=
            fun | 0 => htr60.1 | 1 => htr60.2.1 | 2 => htr60.2.2
          have hnot40 : ∀ m : Fin 3, ¬ (40 < psiOf 60 (fun r => ⟨t r, ht60 r⟩) m ∧
              psiOf 60 (fun r => ⟨t r, ht60 r⟩) m < 50) := by
            have fa : ¬ (40 < psiOf 60 (fun r => ⟨t r, ht60 r⟩) a ∧
                psiOf 60 (fun r => ⟨t r, ht60 r⟩) a < 50) := by
              rcases hmem60 with ⟨e | e, _, _⟩ | ⟨e | e, _, _⟩ <;> rw [e] <;> norm_num
            have fb : ¬ (40 < psiOf 60 (fun r => ⟨t r, ht60 r⟩) b ∧
                psiOf 60 (fun r => ⟨t r, ht60 r⟩) b < 50) := by
              rcases hmem60 with ⟨_, e | e, _⟩ | ⟨_, e | e, _⟩ <;> rw [e] <;> norm_num
            have fc : ¬ (40 < psiOf 60 (fun r => ⟨t r, ht60 r⟩) c ∧
                psiOf 60 (fun r => ⟨t r, ht60 r⟩) c < 50) := by
              rcases hmem60 with ⟨_, _, e | e⟩ | ⟨_, _, e | e⟩ <;> rw [e] <;> norm_num
            intro m; rcases fin3_cover ab ac bc m with rfl | rfl | rfl <;> assumption
          clear hmem60 hfind012; intro k
          have po := pb60_of_pair (hp0 k); dsimp only at po
          refine ⟨?_, fun e => (by rw [e] at po; cases po),
            fun e => (by rw [e] at po; cases po)⟩
          by_contra hk0
          have hz0 : t k = 0 := by omega
          have hu : 35 < t (k + 1) ∧ t (k + 1) < 40 :=
            pok60_from0 (ht60 (k + 1)) (by convert hp0 k; exact hz0.symm)
          have hpk : pairOk 60 ⟨t (k + 2), ht60 (k + 2)⟩ ⟨t k, ht60 k⟩ := by
            simpa [show k + 2 + 1 = k by abel] using hp0 (k + 2)
          have hv : 20 < t (k + 2) ∧ t (k + 2) < 25 :=
            pok60_to0 (ht60 (k + 2)) (by convert hpk; exact hz0.symm)
          have hq1 : psiOf 60 (fun r => ⟨t r, ht60 r⟩) (k + 1) = t (k + 2) + 60 - t (k + 1) := by
            dsimp only [psiOf]
            rw [show k + 1 + 1 = k + 2 by abel, show k + 1 + 2 = k by abel, hz0, add_zero,
              Nat.mod_eq_of_lt (by omega)]
          exact hnot40 (k + 1) ⟨by omega, by omega⟩
        have hrefl_mem : ∀ x y z c1 c2 : ℕ, 0 < x → x < 60 → 0 < y → y < 60 → 0 < z → z < 60 →
            c1 < 60 → c2 < 60 → 0 < c1 → 0 < c2 →
            ((y + z + 60 - x) % 60 = c1 ∨ (y + z + 60 - x) % 60 = c2) →
            (((60 - z) + (60 - y) + 60 - (60 - x)) % 60 = 60 - c2 ∨
             ((60 - z) + (60 - y) + 60 - (60 - x)) % 60 = 60 - c1) := by
          clear hmem60 hfind012 ht_pos; intro x y z c1 c2 x0 x6 y0 y6 z0 z6 _ _ _ _ h
          rw [psi_val x6 y6 z6] at h
          rw [psi_val (show 60 - x < 60 by omega) (show 60 - z < 60 by omega)
            (show 60 - y < 60 by omega)]; split_ifs at h ⊢ <;> omega
        have hmk_eq : ∀ (g : Fin 6) (idx : Fin 8),
            sporD3 g (sporSeed idx) 0 = t 0 → sporD3 g (sporSeed idx) 1 = t 1 →
            sporD3 g (sporSeed idx) 2 = t 2 →
            mk60 (sporD3 g (sporSeed idx)) = j := fun g idx e0 e1 e2 => by
          rw [← hj_eq]; funext k; fin_cases k <;> simp [mk60, e0, e1, e2]
        have p0 := ht_pos 0; have p1 := ht_pos 1; have p2 := ht_pos 2
        have t0 := ht60 0; have t1 := ht60 1; have t2 := ht60 2
        dsimp only [psiOf] at hmem60
        have hodd_case : ∀ (u v w : ℕ) (hu : u < 60) (hv : v < 60) (hw : w < 60),
            0 < u → u ≠ 25 → u ≠ 35 → 0 < v → v ≠ 25 → v ≠ 35 → 0 < w → w ≠ 25 → w ≠ 35 →
            tripleOk 60 (fun k => match k with | 0 => ⟨u, hu⟩ | 1 => ⟨v, hv⟩ | 2 => ⟨w, hw⟩) →
            ((((v + w + 60 - u) % 60 = 3 ∨ (v + w + 60 - u) % 60 = 27) ∧
              ((u + v + 60 - w) % 60 = 39 ∨ (u + v + 60 - w) % 60 = 51) ∧
              ((w + u + 60 - v) % 60 = 5 ∨ (w + u + 60 - v) % 60 = 25)) ∨
             (((v + w + 60 - u) % 60 = 33 ∨ (v + w + 60 - u) % 60 = 57) ∧
              ((u + v + 60 - w) % 60 = 9 ∨ (u + v + 60 - w) % 60 = 21) ∧
              ((w + u + 60 - v) % 60 = 35 ∨ (w + u + 60 - v) % 60 = 55))) →
            ∃ idx : Fin 8, sporSeed idx 0 = 60 - u ∧ sporSeed idx 1 = 60 - w ∧
              sporSeed idx 2 = 60 - v := by
          clear hmem60; intro u v w hu hv hw u0 u25 u35 v0 v25 v35 w0 w25 w35 htr' hm'
          refine hfind012 (60 - u) (60 - w) (60 - v) (by omega) (by omega) (by omega)
            (hrefl60 u v w u0 hu v0 hv w0 hw u25 u35 v25 v35 w25 w35 htr') ?_
          rcases hm' with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
          · right; refine ⟨hrefl_mem u v w 3 27 u0 hu v0 hv w0 hw (by omega) (by omega)
                (by omega) (by omega) r0, ?_, ?_⟩
            · simpa [add_comm] using hrefl_mem w u v 39 51 w0 hw u0 hu v0 hv
                (by omega) (by omega) (by omega) (by omega) r1
            · simpa [add_comm] using hrefl_mem v w u 5 25 v0 hv w0 hw u0 hu
                (by omega) (by omega) (by omega) (by omega) r2
          · left; refine ⟨hrefl_mem u v w 33 57 u0 hu v0 hv w0 hw (by omega) (by omega)
                (by omega) (by omega) r0, ?_, ?_⟩
            · simpa [add_comm] using hrefl_mem w u v 9 21 w0 hw u0 hu v0 hv
                (by omega) (by omega) (by omega) (by omega) r1
            · simpa [add_comm] using hrefl_mem v w u 35 55 v0 hv w0 hw u0 hu
                (by omega) (by omega) (by omega) (by omega) r2
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          try (first | exact (ab rfl).elim | exact (ac rfl).elim | exact (bc rfl).elim)
        · obtain ⟨idx, e0, e1, e2⟩ := hfind012 (t 0) (t 1) (t 2) t0 t1 t2
            ⟨htr60.1, htr60.2.1, htr60.2.2⟩ hmem60
          exact ⟨(0, idx), Finset.mem_univ _, hmk_eq 0 idx e0 e1 e2⟩
        · obtain ⟨idx, e0, e1, e2⟩ := hodd_case (t 0) (t 1) (t 2) t0 t1 t2
            p0.1 p0.2.1 p0.2.2 p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2
            ⟨htr60.1, htr60.2.1, htr60.2.2⟩ hmem60
          exact ⟨(3, idx), Finset.mem_univ _,
            hmk_eq 3 idx (by clear hmem60; dsimp [sporD3]; omega)
              (by clear hmem60; dsimp [sporD3]; omega)
              (by clear hmem60; dsimp [sporD3]; omega)⟩
        · obtain ⟨idx, e0, e1, e2⟩ := hodd_case (t 1) (t 2) (t 0) t1 t2 t0
            p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 p0.1 p0.2.1 p0.2.2
            ⟨htr60.2.1, htr60.2.2, htr60.1⟩ (by simpa [add_comm] using hmem60)
          exact ⟨(5, idx), Finset.mem_univ _,
            hmk_eq 5 idx (by clear hmem60; dsimp [sporD3]; omega)
              (by clear hmem60; dsimp [sporD3]; omega)
              (by clear hmem60; dsimp [sporD3]; omega)⟩
        · obtain ⟨idx, e0, e1, e2⟩ := hfind012 (t 1) (t 2) (t 0) t1 t2 t0
            ⟨htr60.2.1, htr60.2.2, htr60.1⟩ (by simpa [add_comm] using hmem60)
          exact ⟨(2, idx), Finset.mem_univ _, hmk_eq 2 idx e2 e0 e1⟩
        · obtain ⟨idx, e0, e1, e2⟩ := hfind012 (t 2) (t 0) (t 1) t2 t0 t1
            ⟨htr60.2.2, htr60.1, htr60.2.1⟩ (by simpa [add_comm] using hmem60)
          exact ⟨(1, idx), Finset.mem_univ _, hmk_eq 1 idx e1 e2 e0⟩
        · obtain ⟨idx, e0, e1, e2⟩ := hodd_case (t 2) (t 0) (t 1) t2 t0 t1
            p2.1 p2.2.1 p2.2.2 p0.1 p0.2.1 p0.2.2 p1.1 p1.2.1 p1.2.2
            ⟨htr60.2.2, htr60.1, htr60.2.1⟩ (by simpa [add_comm] using hmem60)
          exact ⟨(4, idx), Finset.mem_univ _,
            hmk_eq 4 idx (by clear hmem60; dsimp [sporD3]; omega)
              (by clear hmem60; dsimp [sporD3]; omega)
              (by clear hmem60; dsimp [sporD3]; omega)⟩
    rw [hbij]; simp
  · rw [if_neg h60]
    exact Finset.card_eq_zero.mpr (by ext j; simp [isC, h60])

private lemma isC_disjoint {n : ℕ} (hn : 2 ≤ n) (j : Fin 3 → Fin n) (hc : isC n j) :
    ¬ isA1 n j ∧ ¬ isA2 n j ∧ ¬ isB1 n j := by
  obtain ⟨h60, a, b, c, ab, ac, bc, hmem⟩ := hc
  have hodd : ∀ k : Fin 3, 2 * psiOf n j k % n ≠ 0 := by
    have f : ∀ k, psiOf n j k ∈ ({3*(n/60), 27*(n/60), 39*(n/60), 51*(n/60), 5*(n/60), 25*(n/60),
        33*(n/60), 57*(n/60), 9*(n/60), 21*(n/60), 35*(n/60), 55*(n/60)} : Set ℕ) →
        2 * psiOf n j k % n ≠ 0 := by
      intro k hk; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rw [mod_lt4 (by omega)]; split_ifs <;> omega
    have hcov := fin3_cover ab ac bc
    intro k; rcases hcov k with rfl | rfl | rfl <;>
      exact f _ (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
  refine ⟨fun ⟨k, h, _⟩ => hodd k h, fun ⟨⟨k, h, _⟩, _⟩ => hodd k h, fun ⟨_, hrel, _⟩ => ?_⟩
  have h5a : ¬ (5 * (n / 60) ∣ psiOf n j a) := by
    rintro ⟨t, ht⟩
    have hpos : 0 < n / 60 := by omega
    have hd : ∀ m : ℕ, m * (n / 60) = 5 * (n / 60) * t → m = 5 * t := fun m e =>
      Nat.eq_of_mul_eq_mul_right hpos (e.trans (by ring))
    rcases hmem with ⟨e, _, _⟩ | ⟨e, _, _⟩ <;> rcases e with e | e <;>
      (have := hd _ (e.symm.trans ht); omega)
  have h5c : 5 * (n / 60) ∣ psiOf n j c := by
    rcases hmem with ⟨_, _, e | e⟩ | ⟨_, _, e | e⟩
    · exact ⟨1, by rw [e]; ring⟩
    · exact ⟨5, by rw [e]; ring⟩
    · exact ⟨7, by rw [e]; ring⟩
    · exact ⟨11, by rw [e]; ring⟩
  have hstep : ∀ x m : ℕ, (5 * (n / 60) ∣ m) → x = (psiOf n j 0 + m) % n →
      (5 * (n / 60) ∣ x ↔ 5 * (n / 60) ∣ psiOf n j 0) := by
    rintro x m dm rfl
    have dn : 5 * (n / 60) ∣ n := ⟨12, by omega⟩
    have hmod : ∃ q, q * n + (psiOf n j 0 + m) % n = psiOf n j 0 + m :=
      ⟨(psiOf n j 0 + m) / n, by rw [mul_comm]; exact Nat.div_add_mod _ _⟩
    obtain ⟨q, hq⟩ := hmod
    have dqn : 5 * (n / 60) ∣ q * n := dvd_mul_of_dvd_right dn q
    exact ⟨fun dx => (Nat.dvd_add_iff_left dm).mpr (hq ▸ dvd_add dqn dx),
      fun d0 => (Nat.dvd_add_iff_right dqn).mpr (hq.symm ▸ dvd_add d0 dm)⟩
  have d13 : 5 * (n / 60) ∣ n / 3 := ⟨4, by omega⟩
  have d23 : 5 * (n / 60) ∣ 2 * (n / 3) := ⟨8, by omega⟩
  have hs1 : 5 * (n / 60) ∣ psiOf n j 1 ↔ 5 * (n / 60) ∣ psiOf n j 0 :=
    hrel.elim (fun h => hstep _ _ d13 h.1) (fun h => hstep _ _ d23 h.1)
  have hs2 : 5 * (n / 60) ∣ psiOf n j 2 ↔ 5 * (n / 60) ∣ psiOf n j 0 :=
    hrel.elim (fun h => hstep _ _ d23 h.2) (fun h => hstep _ _ d13 h.2)
  have hsame : ∀ k : Fin 3, 5 * (n / 60) ∣ psiOf n j k ↔ 5 * (n / 60) ∣ psiOf n j 0 :=
    fun | 0 => Iff.rfl | 1 => hs1 | 2 => hs2
  exact h5a ((hsame a).mpr ((hsame c).mp h5c))

private lemma tripleCount_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    tripleCount n =
      (if n % 12 = 0 then 3 * (n / 2) - 11
       else if n % 12 = 6 then 3 * (n / 2) - 5
       else if n % 12 = 2 ∨ n % 12 = 4 ∨ n % 12 = 8 ∨ n % 12 = 10 then 3 * (n / 2) - 2
       else if n % 12 = 5 ∨ n % 12 = 11 then (n + 12 - n % 12) / 4
       else (n - n % 12) / 4) +
      (if ¬ 4 ∣ n then 0
       else if n % 24 = 4 ∨ n % 24 = 20 then 3 * (n / 2) - 6
       else if n % 24 = 8 ∨ n % 24 = 16 then 3 * (n / 2) - 12
       else if n % 24 = 12 then 3 * (n / 2) - 18
       else 3 * (n / 2) - 24) +
      (if n % 12 = 0 then n / 2 - 6 else if n % 12 = 6 then n / 2 - 3 else 0) +
      (if 60 ∣ n then 48 else 0) := by
  classical
  let FA1 : Finset (Fin 3 → Fin n) := {j ∈ Finset.univ | tripleOk n j ∧ isA1 n j}
  let FA2 : Finset (Fin 3 → Fin n) := {j ∈ Finset.univ | tripleOk n j ∧ isA2 n j}
  let FB1 : Finset (Fin 3 → Fin n) := {j ∈ Finset.univ | tripleOk n j ∧ isB1 n j}
  let FC : Finset (Fin 3 → Fin n) := {j ∈ Finset.univ | tripleOk n j ∧ isC n j}
  have heq : ({j ∈ (Finset.univ : Finset (Fin 3 → Fin n)) |
      tripleOk n j ∧ IsSinThreeZeroClass n (psiOf n j)}) = FA1 ∪ FA2 ∪ FB1 ∪ FC := by
    ext j
    simp only [FA1, FA2, FB1, FC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ht, hcls⟩
      have ⟨hnb2, hnb3⟩ := tripleOk_not_B2_B3 hn ht
      rcases hcls with ⟨a, b, c, ab, ac, bc, hqa, hbc⟩ | ⟨h3, h3c⟩ | hb2 | hb3 | hc
      · have hbc_eq : (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at ab ac bc ⊢
        rcases hbc with hs | hd
        · refine Or.inl (Or.inl (Or.inl ⟨ht, a, hqa, ?_⟩))
          rcases hbc_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs
          · rwa [add_comm]
        · by_cases ha1 : isA1 n j
          · exact Or.inl (Or.inl (Or.inl ⟨ht, ha1⟩))
          · refine Or.inl (Or.inl (Or.inr ⟨ht, ⟨a, hqa, ?_⟩, ha1⟩))
            rcases hbc_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hd
            · have h1 : psiOf n j (a + 1) < n := Nat.mod_lt _ (by omega)
              have h2 : psiOf n j (a + 2) < n := Nat.mod_lt _ (by omega)
              rw [mod_lt4 (by omega)] at hd ⊢; split_ifs at hd ⊢ <;> omega
      · by_cases ha1 : isA1 n j
        · exact Or.inl (Or.inl (Or.inl ⟨ht, ha1⟩))
        · exact Or.inl (Or.inr ⟨ht, h3, h3c, ha1⟩)
      · exact (hnb2 hb2).elim
      · exact (hnb3 hb3).elim
      · exact Or.inr ⟨ht, hc⟩
    · rintro (((⟨ht, a, h1, h2⟩ | ⟨ht, ⟨a, h1, h2⟩, _⟩) | ⟨ht, h3, h3c, _⟩) | ⟨ht, hc⟩)
      · exact ⟨ht, Or.inl ⟨a, a + 1, a + 2, by fin_cases a <;> simp, by fin_cases a <;> simp,
          by fin_cases a <;> simp, h1, Or.inl h2⟩⟩
      · exact ⟨ht, Or.inl ⟨a, a + 1, a + 2, by fin_cases a <;> simp, by fin_cases a <;> simp,
          by fin_cases a <;> simp, h1, Or.inr h2⟩⟩
      · exact ⟨ht, Or.inr (Or.inl ⟨h3, h3c⟩)⟩
      · exact ⟨ht, Or.inr (Or.inr (Or.inr (Or.inr hc)))⟩
  have d12 : Disjoint FA1 FA2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2.2 h1.2
  have d1b : Disjoint FA1 FB1 := Finset.disjoint_filter.mpr fun _ _ h1 hb => hb.2.2.2 h1.2
  have d2b : Disjoint FA2 FB1 := Finset.disjoint_filter.mpr fun j _ h2 hb =>
    isB1_disj_A2 hn j hb.1 hb.2 h2.2
  have d1c : Disjoint FA1 FC := Finset.disjoint_filter.mpr fun j _ h1 hc =>
    (isC_disjoint hn j hc.2).1 h1.2
  have d2c : Disjoint FA2 FC := Finset.disjoint_filter.mpr fun j _ h2 hc =>
    (isC_disjoint hn j hc.2).2.1 h2.2
  have dbc : Disjoint FB1 FC := Finset.disjoint_filter.mpr fun j _ hb hc =>
    (isC_disjoint hn j hc.2).2.2 hb.2
  dsimp only [tripleCount]
  rw [heq,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨d1c, d2c⟩, dbc⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d1b, d2b⟩),
    Finset.card_union_of_disjoint d12,
    ← card_A1 hn, ← card_A2 hn, ← card_B1 hn, ← card_C hn]

/-- Linear coefficient `b(n)` in Blomberg's mod-`120` closed form
`4 * regionCount n = 3 * n^2 + b(n) * n + c(n)`. -/
def linearCoeff (n : ℕ) : ℤ :=
  if n % 12 = 0 then -26
  else if n % 12 = 4 ∨ n % 12 = 8 then 0
  else if n % 12 = 6 then -2
  else if n % 12 = 2 ∨ n % 12 = 10 then 6
  else if n % 12 = 3 ∨ n % 12 = 9 then 5
  else 11

/-- Constant coefficient `c(n)` in Blomberg's mod-`120` closed form
`4 * regionCount n = 3 * n^2 + b(n) * n + c(n)`. -/
def constCoeff (n : ℕ) : ℤ :=
  if n % 12 = 1 then -10
  else if n % 12 = 2 ∨ n % 12 = 10 then 0
  else if n % 12 = 3 then -2
  else if n % 12 = 5 then -6
  else if n % 12 = 6 then 24
  else if n % 12 = 7 then 8
  else if n % 12 = 9 then 4
  else if n % 12 = 11 then -12
  else if n % 24 = 4 ∨ n % 24 = 20 then 24
  else if n % 24 = 8 ∨ n % 24 = 16 then 48
  else if n % 120 = 0 then 0
  else if n % 120 = 60 then -24
  else if n % 24 = 12 then 168
  else 192

private lemma m120_z {m : ℕ} (h60 : 60 ∣ m) (h8 : m % 8 = 0) : m % 120 = 0 := by omega

private lemma m120_60 {m : ℕ} (h60 : 60 ∣ m) (h8 : m % 8 = 4) : m % 120 = 60 := by omega

private lemma m120_nz {m : ℕ} (h : ¬ 60 ∣ m) : m % 120 ≠ 0 ∧ m % 120 ≠ 60 := by omega

/-- Exact fourteen-row mod-`120` quasi-polynomial closed form of OEIS A338122 (conjectured by
Lars Blomberg, October 25, 2020): for every `n ≥ 1`,
`4 * regionCount n = 3 * n^2 + linearCoeff n * n + constCoeff n`. -/
theorem regionCount_closed_form (n : ℕ) (hn : 1 ≤ n) :
    4 * regionCount n = 3 * (n : ℤ) ^ 2 + linearCoeff n * (n : ℤ) + constCoeff n := by
  by_cases hn1 : n = 1
  · subst hn1; rw [regionCount_one]; norm_num [linearCoeff, constCoeff]
  · have hn2 : 2 ≤ n := by omega
    rw [regionCount_eq_euler hn2]
    have hp := four_mul_pairCount hn2
    have ht := tripleCount_eq_sum hn2
    dsimp only [linearCoeff, constCoeff]
    have h4eq : 4 * ((if 12 ∣ n then 3 * (n : ℤ) - 5 else 3 * (n : ℤ) - 2) +
        3 * (pairCount n : ℤ) - (tripleCount n : ℤ)) =
        4 * (if 12 ∣ n then 3 * (n : ℤ) - 5 else 3 * (n : ℤ) - 2) +
        3 * ((4 * pairCount n : ℕ) : ℤ) - 4 * (tripleCount n : ℤ) := by push_cast; ring
    rw [h4eq, hp, ht]
    by_cases h12 : n % 12 = 0
    · clear hp ht h4eq; have hd12 : 12 ∣ n := Nat.dvd_of_mod_eq_zero h12
      have hsub1 : ((n - 4) ^ 2 : ℕ) = ((n : ℤ) - 4) ^ 2 := by
        have : 4 ≤ n := by omega
        push_cast [this]; rfl
      simp only [h12, hd12, ↓reduceIte, show (4 : ℕ) ∣ n by omega, not_true_eq_false]
      rw [hsub1, show 3 * ((n : ℤ) - 4) ^ 2 = 3 * (n : ℤ) ^ 2 - 24 * (n : ℤ) + 48 by ring]
      have hsubA1 : ((3 * (n / 2) - 11 : ℕ) : ℤ) = 3 * ((n / 2 : ℕ) : ℤ) - 11 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsubB1 : ((n / 2 - 6 : ℕ) : ℤ) = ((n / 2 : ℕ) : ℤ) - 6 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsub18 : ((3 * (n / 2) - 18 : ℕ) : ℤ) = 3 * ((n / 2 : ℕ) : ℤ) - 18 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsub24 : ∀ (_ : n % 24 = 0), ((3 * (n / 2) - 24 : ℕ) : ℤ) =
          3 * ((n / 2 : ℕ) : ℤ) - 24 := fun _ => by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      set sqn : ℤ := (n : ℤ) ^ 2
      have h24 : n % 24 = 0 ∨ n % 24 = 12 := by omega
      by_cases h60 : 60 ∣ n <;> rcases h24 with r24 | r24
      · have h120 := m120_z h60 (by omega)
        push_cast; simp only [h60, r24, h120, ↓reduceIte]; norm_num
        rw [hsubA1, hsub24 r24, hsubB1]; omega
      · have h120 := m120_60 h60 (by omega)
        push_cast; simp only [h60, r24, h120, ↓reduceIte]; norm_num
        rw [hsubA1, hsub18, hsubB1]; omega
      · obtain ⟨h120a, h120b⟩ := m120_nz h60
        push_cast; simp only [h60, r24, h120a, h120b, ↓reduceIte]; norm_num
        rw [hsubA1, hsub24 r24, hsubB1]; omega
      · obtain ⟨h120a, h120b⟩ := m120_nz h60
        push_cast; simp only [h60, r24, h120a, h120b, ↓reduceIte]; norm_num
        rw [hsubA1, hsub18, hsubB1]; omega
    · have hnd12 : ¬ 12 ∣ n := fun h => h12 (Nat.mod_eq_zero_of_dvd h)
      have hnd60 : ¬ 60 ∣ n := fun h => hnd12 (dvd_trans (by norm_num) h)
      simp only [hnd12, hnd60, h12, ↓reduceIte]; clear hp ht h4eq hnd12 hnd60
      have hr : n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨
          n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
      have hdiv4 : ∀ k : ℕ, 4 ∣ k → ((k / 4 : ℕ) : ℤ) * 4 = (k : ℤ) := fun k hk => by
        exact_mod_cast Nat.div_mul_cancel hk
      rcases hr with r | r | r | r | r | r | r | r | r | r | r
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        rw [Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)]; push_cast
        have h4d := hdiv4 (n - 1) (by omega); rw [Nat.cast_sub (by omega)] at h4d; push_cast at h4d
        set sqn : ℤ := (n : ℤ) ^ 2; omega
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        rw [Nat.cast_sub (show 2 ≤ 3 * (n / 2) by omega)]; push_cast
        set sqn : ℤ := (n : ℤ) ^ 2; omega
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        rw [Nat.cast_sub (show 1 ≤ n by omega)]; push_cast
        rw [show 3 * ((n : ℤ) - 1) ^ 2 = 3 * (n : ℤ) ^ 2 - 6 * (n : ℤ) + 3 by ring]
        have h4d := hdiv4 (n - 3) (by omega); rw [Nat.cast_sub (by omega)] at h4d; push_cast at h4d
        set sqn : ℤ := (n : ℤ) ^ 2; omega
      · rcases (show n % 24 = 4 ∨ n % 24 = 16 by omega) with h24 | h24
        · simp only [r, h24, show 4 ∣ n by omega]; norm_num
          rw [Nat.cast_sub (show 2 ≤ 3 * (n / 2) by omega),
            Nat.cast_sub (show 6 ≤ 3 * (n / 2) by omega)]; push_cast
          set sqn : ℤ := (n : ℤ) ^ 2; omega
        · simp only [r, h24, show 4 ∣ n by omega]; norm_num
          rw [Nat.cast_sub (show 2 ≤ 3 * (n / 2) by omega),
            Nat.cast_sub (show 12 ≤ 3 * (n / 2) by omega)]; push_cast
          set sqn : ℤ := (n : ℤ) ^ 2; omega
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        have h4d := hdiv4 (n + 7) (by omega); push_cast at h4d
        set sqn : ℤ := (n : ℤ) ^ 2; omega
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        rw [Nat.cast_sub (show 2 * n ≤ n ^ 2 by nlinarith),
          Nat.cast_sub (show 5 ≤ 3 * (n / 2) by omega),
          Nat.cast_sub (show 3 ≤ n / 2 by omega)]; push_cast
        set sqn : ℤ := (n : ℤ) ^ 2; omega
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        have h4d := hdiv4 (n - 7) (by omega); rw [Nat.cast_sub (by omega)] at h4d; push_cast at h4d
        set sqn : ℤ := (n : ℤ) ^ 2; omega
      · rcases (show n % 24 = 8 ∨ n % 24 = 20 by omega) with h24 | h24
        · simp only [r, h24, show 4 ∣ n by omega]; norm_num
          rw [Nat.cast_sub (show 2 ≤ 3 * (n / 2) by omega),
            Nat.cast_sub (show 12 ≤ 3 * (n / 2) by omega)]; push_cast
          set sqn : ℤ := (n : ℤ) ^ 2; omega
        · simp only [r, h24, show 4 ∣ n by omega]; norm_num
          rw [Nat.cast_sub (show 2 ≤ 3 * (n / 2) by omega),
            Nat.cast_sub (show 6 ≤ 3 * (n / 2) by omega)]; push_cast
          set sqn : ℤ := (n : ℤ) ^ 2; omega
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        rw [Nat.cast_sub (show 1 ≤ n by omega)]; push_cast
        rw [show 3 * ((n : ℤ) - 1) ^ 2 = 3 * (n : ℤ) ^ 2 - 6 * (n : ℤ) + 3 by ring]
        have h4d := hdiv4 (n - 9) (by omega); rw [Nat.cast_sub (by omega)] at h4d; push_cast at h4d
        set sqn : ℤ := (n : ℤ) ^ 2; omega
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        rw [Nat.cast_sub (show 2 ≤ 3 * (n / 2) by omega)]; push_cast
        set sqn : ℤ := (n : ℤ) ^ 2; omega
      · simp only [r, show ¬ 4 ∣ n by omega]; norm_num
        rw [Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)]; push_cast
        have h4d := hdiv4 (n + 1) (by omega); push_cast at h4d
        set sqn : ℤ := (n : ℤ) ^ 2; omega

/-- Unconditional affirmative resolution of Lars Blomberg's OEIS A338122 recurrence conjecture
(October 25, 2020): for all `n > 78` (indeed from `n ≥ 77`), the number of regions satisfies the
inhomogeneous order-`76` recurrence. -/
theorem oeis_a338122 : ∀ n : ℕ, 78 < n →
    regionCount n = 2160 - regionCount (n - 4) + regionCount (n - 12) +
      regionCount (n - 16) + regionCount (n - 60) + regionCount (n - 64) -
      regionCount (n - 72) - regionCount (n - 76) := by
  intro n hn
  have cf : ∀ d : ℕ, d ≤ 76 →
      4 * regionCount (n - d) =
        3 * ((n : ℤ) - (d : ℤ)) ^ 2 + linearCoeff (n - d) * ((n : ℤ) - (d : ℤ)) +
          constCoeff (n - d) := fun d hd => by
    have := regionCount_closed_form (n - d) (by omega)
    rwa [Nat.cast_sub (show d ≤ n by omega)] at this
  have e0 := regionCount_closed_form n (by omega)
  have e4 := cf 4 (by omega); have e12 := cf 12 (by omega); have e16 := cf 16 (by omega)
  have e60 := cf 60 (by omega); have e64 := cf 64 (by omega)
  have e72 := cf 72 (by omega); have e76 := cf 76 (by omega)
  have blin : ∀ m : ℕ, 12 ≤ m → linearCoeff (m - 12) = linearCoeff m := fun m hm => by
    dsimp only [linearCoeff]
    rw [show (m - 12) % 12 = m % 12 by omega]
  have b12 : linearCoeff (n - 12) = linearCoeff n := blin n (by omega)
  have b16 : linearCoeff (n - 16) = linearCoeff (n - 4) := by
    simpa [Nat.sub_sub] using blin (n - 4) (by omega)
  have b60 : linearCoeff (n - 60) = linearCoeff n := by
    dsimp only [linearCoeff]; rw [show (n - 60) % 12 = n % 12 by omega]
  have b64 : linearCoeff (n - 64) = linearCoeff (n - 4) := by
    dsimp only [linearCoeff]; rw [show (n - 64) % 12 = (n - 4) % 12 by omega]
  have b72 : linearCoeff (n - 72) = linearCoeff n := by
    dsimp only [linearCoeff]; rw [show (n - 72) % 12 = n % 12 by omega]
  have b76 : linearCoeff (n - 76) = linearCoeff (n - 4) := by
    dsimp only [linearCoeff]; rw [show (n - 76) % 12 = (n - 4) % 12 by omega]
  have bsum : (linearCoeff n * (n : ℤ) + linearCoeff (n - 4) * ((n : ℤ) - 4) -
      linearCoeff (n - 12) * ((n : ℤ) - 12) - linearCoeff (n - 16) * ((n : ℤ) - 16) -
      linearCoeff (n - 60) * ((n : ℤ) - 60) - linearCoeff (n - 64) * ((n : ℤ) - 64) +
      linearCoeff (n - 72) * ((n : ℤ) - 72) + linearCoeff (n - 76) * ((n : ℤ) - 76)) = 0 := by
    rw [b12, b16, b60, b64, b72, b76]; ring
  have csum : constCoeff n + constCoeff (n - 4) - constCoeff (n - 12) - constCoeff (n - 16) -
      constCoeff (n - 60) - constCoeff (n - 64) + constCoeff (n - 72) + constCoeff (n - 76) =
        0 := by
    let c8 : ℕ → ℤ := fun m => if m % 4 = 0 then (if m % 8 = 0 then 12 else -12) else 0
    let c60 : ℕ → ℤ := fun m => if m % 60 = 0 then -192 else 0
    let c12 : ℕ → ℤ := fun m => constCoeff m - c8 m - c60 m
    have hc : ∀ m, constCoeff m = c12 m + c8 m + c60 m := fun m => by dsimp only [c12]; ring
    have hc12 : ∀ m, c12 m = if m % 12 = 0 then 180
        else if m % 12 = 4 ∨ m % 12 = 8 then 36 else constCoeff m := fun m => by
      by_cases h4 : m % 4 = 0
      · have hr : m % 12 = 0 ∨ m % 12 = 4 ∨ m % 12 = 8 := by omega
        have h8 : m % 8 = 0 ∨ m % 8 = 4 := by omega
        dsimp only [c12, constCoeff, c8, c60]
        rcases hr with r | r | r
        · by_cases h60 : m % 60 = 0 <;> rcases h8 with r8 | r8
          · simp [r, h4, h60, r8, show m % 24 = 0 by omega, m120_z (Nat.dvd_of_mod_eq_zero h60) r8]
          · simp [r, h4, h60, r8, show m % 24 = 12 by omega,
              m120_60 (Nat.dvd_of_mod_eq_zero h60) r8]
          · obtain ⟨z1, z2⟩ := m120_nz (mt Nat.mod_eq_zero_of_dvd h60)
            simp [r, h4, h60, r8, show m % 24 = 0 by omega, z1, z2]
          · obtain ⟨z1, z2⟩ := m120_nz (mt Nat.mod_eq_zero_of_dvd h60)
            simp [r, h4, h60, r8, show m % 24 = 12 by omega, z1, z2]
        · rcases h8 with r8 | r8
          · simp [r, h4, r8, show m % 60 ≠ 0 by omega, show m % 24 = 16 by omega]
          · simp [r, h4, r8, show m % 60 ≠ 0 by omega, show m % 24 = 4 by omega]
        · rcases h8 with r8 | r8
          · simp [r, h4, r8, show m % 60 ≠ 0 by omega, show m % 24 = 8 by omega]
          · simp [r, h4, r8, show m % 60 ≠ 0 by omega, show m % 24 = 20 by omega]
      · simp [c12, c8, c60, h4, show m % 60 ≠ 0 by omega, show m % 12 ≠ 0 by omega,
          show m % 12 ≠ 4 by omega, show m % 12 ≠ 8 by omega]
    have p12 : ∀ m, 12 ≤ m → c12 (m - 12) = c12 m := fun m hm => by
      have em : (m - 12) % 12 = m % 12 := by omega
      rw [hc12, hc12, em]
      by_cases h4 : m % 4 = 0
      · rcases (show m % 12 = 0 ∨ m % 12 = 4 ∨ m % 12 = 8 by omega) with r | r | r <;> simp [r]
      · dsimp only [constCoeff]; rw [em]
        rcases (show m % 12 = 1 ∨ m % 12 = 2 ∨ m % 12 = 3 ∨ m % 12 = 5 ∨ m % 12 = 6 ∨
          m % 12 = 7 ∨ m % 12 = 9 ∨ m % 12 = 10 ∨ m % 12 = 11 by omega) with
          r|r|r|r|r|r|r|r|r <;> simp [r]
    have p8 : ∀ m, 4 ≤ m → c8 m + c8 (m - 4) = 0 := fun m _ => by
      dsimp only [c8]; split_ifs <;> omega
    have p60 : ∀ m, 60 ≤ m → c60 (m - 60) = c60 m := fun m _ => by
      dsimp only [c60]; split_ifs <;> omega
    have e12_60 : ∀ m, 60 ≤ m → c12 (m - 60) = c12 m := fun m hm => by
      calc c12 (m - 60) = c12 (m - 48) := by simpa [Nat.sub_sub] using p12 (m - 48) (by omega)
        _ = c12 (m - 36) := by simpa [Nat.sub_sub] using p12 (m - 36) (by omega)
        _ = c12 (m - 24) := by simpa [Nat.sub_sub] using p12 (m - 24) (by omega)
        _ = c12 (m - 12) := by simpa [Nat.sub_sub] using p12 (m - 12) (by omega)
        _ = c12 m := p12 m (by omega)
    simp only [hc]
    have a1 := p12 n (by omega)
    have a2 : c12 (n - 16) = c12 (n - 4) := by simpa [Nat.sub_sub] using p12 (n - 4) (by omega)
    have a3 := e12_60 n (by omega)
    have a4 : c12 (n - 64) = c12 (n - 4) := by
      simpa [Nat.sub_sub] using e12_60 (n - 4) (by omega)
    have a5 : c12 (n - 72) = c12 n := by
      exact (by simpa [Nat.sub_sub] using p12 (n - 60) (by omega) :
        c12 (n - 72) = c12 (n - 60)).trans a3
    have a6 : c12 (n - 76) = c12 (n - 4) := by
      exact (by simpa [Nat.sub_sub] using p12 (n - 64) (by omega) :
        c12 (n - 76) = c12 (n - 64)).trans a4
    have d1 := p8 n (by omega)
    have d2 : c8 (n - 12) + c8 (n - 16) = 0 := by
      simpa [Nat.sub_sub] using p8 (n - 12) (by omega)
    have d3 : c8 (n - 60) + c8 (n - 64) = 0 := by
      simpa [Nat.sub_sub] using p8 (n - 60) (by omega)
    have d4 : c8 (n - 72) + c8 (n - 76) = 0 := by
      simpa [Nat.sub_sub] using p8 (n - 72) (by omega)
    have f1 := p60 n (by omega)
    have f2 : c60 (n - 64) = c60 (n - 4) := by simpa [Nat.sub_sub] using p60 (n - 4) (by omega)
    have f3 : c60 (n - 72) = c60 (n - 12) := by
      simpa [Nat.sub_sub] using p60 (n - 12) (by omega)
    have f4 : c60 (n - 76) = c60 (n - 16) := by
      simpa [Nat.sub_sub] using p60 (n - 16) (by omega)
    linarith
  have hquad : 3 * (n : ℤ) ^ 2 + 3 * ((n : ℤ) - 4) ^ 2 - 3 * ((n : ℤ) - 12) ^ 2 -
      3 * ((n : ℤ) - 16) ^ 2 - 3 * ((n : ℤ) - 60) ^ 2 - 3 * ((n : ℤ) - 64) ^ 2 +
      3 * ((n : ℤ) - 72) ^ 2 + 3 * ((n : ℤ) - 76) ^ 2 = 4 * 2160 := by ring
  push_cast at e4 e12 e16 e60 e64 e72 e76; linarith

end OeisA338122

theorem OMA.solution : type_of% @OMA.S_oeis_a338122.main :=
  OeisA338122.oeis_a338122
