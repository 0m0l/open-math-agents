import OMAStatements.S_mo_200708

open OMA.S_mo_200708 MvPolynomial

namespace OMA.P_mo_200708

variable {k : Type} [Field k]

theorem wt_eq (d : Fin 4 →₀ ℕ) :
    Finsupp.weight wt d = 2 * (d 0 : ℤ) + 2 * (d 1 : ℤ) - (d 2 : ℤ) - 3 * (d 3 : ℤ) := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four, wt]
  ring

theorem mem_inv (f : MvPolynomial (Fin 4) k) : f ∈ invRing k ↔ f.IsWeightedHomogeneous wt 0 :=
  Iff.rfl

theorem hom_cast {φ : MvPolynomial (Fin 4) k} {m n : ℤ} (h : φ.IsWeightedHomogeneous wt m)
    (e : m = n) : φ.IsWeightedHomogeneous wt n := e ▸ h

theorem coeff_of_X_pow_dvd {p : MvPolynomial (Fin 4) k} {m : ℕ} (h : X 0 ^ m ∣ p)
    {d : Fin 4 →₀ ℕ} (hd : coeff d p ≠ 0) : m ≤ d 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [X_pow_eq_monomial, coeff_monomial_mul'] at hd
  split_ifs at hd with hle
  · exact Finsupp.single_le_iff.mp hle
  · exact absurd rfl hd

/-- The prime divisor `x₁ = 0`. -/
noncomputable def P0 (k : Type) [Field k] : Ideal (invRing k) :=
  Ideal.comap (invRing k).val (Ideal.span {X 0})

theorem mem_P0 (g : invRing k) : g ∈ P0 k ↔ X 0 ∣ (g : MvPolynomial (Fin 4) k) := by
  simp [P0, Ideal.mem_span_singleton]

theorem P0_prime : (P0 k).IsPrime := by
  have : (Ideal.span {X 0} : Ideal (MvPolynomial (Fin 4) k)).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime
  exact Ideal.comap_isPrime _ _

noncomputable def f0 (k : Type) [Field k] : invRing k :=
  ⟨X 0 * X 2 ^ 2, hom_cast ((isWeightedHomogeneous_X k wt 0).mul
    ((isWeightedHomogeneous_X k wt 2).pow 2)) (by simp [wt])⟩

noncomputable def y0 (k : Type) [Field k] : invRing k :=
  ⟨X 1 * X 2 ^ 2, hom_cast ((isWeightedHomogeneous_X k wt 1).mul
    ((isWeightedHomogeneous_X k wt 2).pow 2)) (by simp [wt])⟩

theorem f0_mem : f0 k ∈ P0 k := by
  rw [mem_P0]
  exact dvd_mul_right _ _

theorem y0_not_mem : y0 k ∉ P0 k := by
  rw [mem_P0]
  intro h
  have e : (X 1 * X 2 ^ 2 : MvPolynomial (Fin 4) k) =
      monomial (Finsupp.single 1 1 + Finsupp.single 2 2) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
  have hc : coeff (Finsupp.single 1 1 + Finsupp.single 2 2) ((y0 k : MvPolynomial (Fin 4) k)) ≠ 0 := by
    change coeff _ (X 1 * X 2 ^ 2) ≠ 0
    rw [e, coeff_monomial, if_pos rfl]
    exact one_ne_zero
  have := coeff_of_X_pow_dvd (m := 1) (by rwa [pow_one]) hc
  simp at this

theorem shift_hom {h : MvPolynomial (Fin 4) k} {n : ℤ} (i j : Fin 4)
    (hh : (X i * h).IsWeightedHomogeneous wt n) :
    (X j * h).IsWeightedHomogeneous wt (n - wt i + wt j) := by
  classical
  intro d hd
  rw [coeff_X_mul'] at hd
  split_ifs at hd with hj
  · have hle : Finsupp.single j 1 ≤ d := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have h2 : coeff (Finsupp.single i 1 + (d - Finsupp.single j 1)) (X i * h) ≠ 0 := by
      rwa [coeff_X_mul]
    have h3 := hh h2
    have hd' : d = (d - Finsupp.single j 1) + Finsupp.single j 1 := (tsub_add_cancel_of_le hle).symm
    rw [map_add, Finsupp.weight_single, one_smul] at h3
    rw [hd', map_add, Finsupp.weight_single, one_smul]
    linarith
  · exact absurd rfl hd

theorem P0_minimal : P0 k ∈ (Ideal.span {f0 k}).minimalPrimes := by
  refine ⟨⟨P0_prime, ?_⟩, ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact f0_mem
  · rintro q ⟨hq, hfq⟩ hqP g hg
    rw [mem_P0] at hg
    obtain ⟨h, hh⟩ := hg
    have hgh : (X 0 * h).IsWeightedHomogeneous wt 0 := by
      rw [← hh]
      exact g.2
    have ht : X 1 * h ∈ invRing k := by
      rw [mem_inv]
      exact hom_cast (shift_hom 0 1 hgh) (by simp [wt])
    have key : g * y0 k = f0 k * ⟨X 1 * h, ht⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, hh, f0, y0]
      ring
    have h1 : g * y0 k ∈ q := by
      rw [key]
      exact q.mul_mem_right _ (hfq (Ideal.mem_span_singleton_self _))
    rcases hq.mem_or_mem h1 with h2 | h2
    · exact h2
    · exact absurd (hqP h2) y0_not_mem

/-- The weight-zero projection (Reynolds operator). -/
noncomputable def proj0 (k : Type) [Field k] :
    MvPolynomial (Fin 4) k →ₗ[k] MvPolynomial (Fin 4) k :=
  weightedHomogeneousComponent wt 0

theorem proj0_mem (c : MvPolynomial (Fin 4) k) : proj0 k c ∈ invRing k :=
  weightedHomogeneousComponent_isWeightedHomogeneous 0 c

theorem proj0_mul (c i : MvPolynomial (Fin 4) k) (hi : i ∈ invRing k) :
    proj0 k (c * i) = proj0 k c * i := by
  classical
  ext d
  rw [proj0, coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hd
  · apply Finset.sum_congr rfl
    intro x hx
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with hx1
    · rfl
    · by_cases hi2 : coeff x.2 i = 0
      · simp [hi2]
      · exfalso
        have h2 := hi hi2
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        apply hx1
        have : Finsupp.weight wt d = Finsupp.weight wt x.1 + Finsupp.weight wt x.2 := by
          rw [← hx, map_add]
        rw [h2, add_zero, hd] at this
        exact this.symm
  · symm
    apply Finset.sum_eq_zero
    intro x hx
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with hx1
    · by_cases hi2 : coeff x.2 i = 0
      · simp [hi2]
      · exfalso
        have h2 := hi hi2
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        apply hd
        rw [← hx, map_add, hx1, h2, add_zero]
    · simp

theorem mem_of_map_mem (I : Ideal (invRing k)) (x : invRing k)
    (hx : (x : MvPolynomial (Fin 4) k) ∈ Ideal.map (invRing k).val I) : x ∈ I := by
  have key : ∀ z ∈ Ideal.map (invRing k).val I, ∀ c : MvPolynomial (Fin 4) k,
      ∃ i ∈ I, (i : MvPolynomial (Fin 4) k) = proj0 k (c * z) := by
    intro z hz
    unfold Ideal.map at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i0, hi0, rfl⟩ := hz
      intro c
      refine ⟨⟨proj0 k c, proj0_mem c⟩ * i0, I.mul_mem_left _ hi0, ?_⟩
      simp [proj0_mul c _ i0.2]
    | zero =>
      intro c
      exact ⟨0, I.zero_mem, by simp⟩
    | add z1 z2 _ _ h1 h2 =>
      intro c
      obtain ⟨i1, hi1, e1⟩ := h1 c
      obtain ⟨i2, hi2, e2⟩ := h2 c
      exact ⟨i1 + i2, I.add_mem hi1 hi2, by simp [e1, e2, mul_add]⟩
    | smul a z _ h =>
      intro c
      obtain ⟨i, hi, e⟩ := h (c * a)
      exact ⟨i, hi, by rw [e, smul_eq_mul, mul_assoc]⟩
  obtain ⟨i, hi, e⟩ := key _ hx 1
  have hix : i = x := by
    apply Subtype.ext
    rw [e, one_mul]
    exact IsWeightedHomogeneous.weightedHomogeneousComponent_same x.2
  exact hix ▸ hi

theorem inv_noetherian : IsNoetherianRing (invRing k) := by
  let e : Ideal (invRing k) ↪o Ideal (MvPolynomial (Fin 4) k) :=
    OrderEmbedding.ofMapLEIff (fun I => Ideal.map (invRing k).val I)
      (fun I J => ⟨fun h x hx => mem_of_map_mem J x (h (Ideal.mem_map_of_mem _ hx)),
        fun h => Ideal.map_mono h⟩)
  have H : IsNoetherianRing (MvPolynomial (Fin 4) k) := inferInstance
  exact isNoetherian_mk ⟨OrderEmbedding.wellFounded e.dual H.wf⟩

theorem P0_height : (P0 k).height = 1 := by
  have := inv_noetherian (k := k)
  have := P0_prime (k := k)
  have h1 : (P0 k).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ P0_minimal
  have h0 : (P0 k).height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
    intro hb
    have h := f0_mem (k := k)
    rw [hb, Ideal.mem_bot] at h
    have h' := congrArg Subtype.val h
    change (X 0 * X 2 ^ 2 : MvPolynomial (Fin 4) k) = 0 at h'
    exact mul_ne_zero (X_ne_zero 0) (pow_ne_zero 2 (X_ne_zero 2)) h'
  exact le_antisymm h1 (Order.one_le_iff_ne_zero.mpr h0)

/-- The exponent vector of `x₁^a x₂^b x₃^c x₄^d`. -/
noncomputable def expo (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

theorem Xprod (a b c d : ℕ) : (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d : MvPolynomial (Fin 4) k) =
    monomial (expo a b c d) 1 := by
  simp only [X_pow_eq_monomial, monomial_mul, one_mul, expo]

theorem expo_apply (a b c d : ℕ) :
    expo a b c d 0 = a ∧ expo a b c d 1 = b ∧ expo a b c d 2 = c ∧ expo a b c d 3 = d := by
  simp [expo]

/-- The invariant monomial `x₁^a x₂^b x₃^c x₄^d` (weight `2a + 2b - c - 3d = 0`). -/
noncomputable def mono (k : Type) [Field k] (a b c d : ℕ) (h : 2 * a + 2 * b = c + 3 * d) :
    invRing k :=
  ⟨X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d, by
    rw [mem_inv, Xprod]
    refine isWeightedHomogeneous_monomial _ _ _ ?_
    obtain ⟨h0, h1, h2, h3⟩ := expo_apply a b c d
    rw [wt_eq, h0, h1, h2, h3]
    omega⟩

theorem coeff_mono_self (a b c d : ℕ) (h : 2 * a + 2 * b = c + 3 * d) :
    coeff (expo a b c d) ((mono k a b c d h : invRing k) : MvPolynomial (Fin 4) k) = 1 := by
  change coeff _ (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d) = 1
  rw [Xprod, coeff_monomial, if_pos rfl]

theorem coeff_mono_ne (a b c d : ℕ) (h : 2 * a + 2 * b = c + 3 * d) (e : Fin 4 →₀ ℕ)
    (he : expo a b c d ≠ e) :
    coeff e ((mono k a b c d h : invRing k) : MvPolynomial (Fin 4) k) = 0 := by
  change coeff _ (X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ d) = 0
  rw [Xprod, coeff_monomial, if_neg he]

theorem symb_dvd [(P0 k).IsPrime] {m : ℕ} {g : invRing k} (hg : g ∈ symbolicPower (P0 k) m) :
    X 0 ^ m ∣ (g : MvPolynomial (Fin 4) k) := by
  unfold symbolicPower at hg
  rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff (M := (P0 k).primeCompl)] at hg
  obtain ⟨⟨⟨x, hx⟩, ⟨s, hs⟩⟩, e⟩ := hg
  simp only at e
  rw [← map_mul, IsLocalization.eq_iff_exists (M := (P0 k).primeCompl)] at e
  obtain ⟨⟨c, hc⟩, e⟩ := e
  simp only at e
  have hx' : c * x ∈ (P0 k) ^ m := Ideal.mul_mem_left _ _ hx
  rw [← e] at hx'
  have h1 := Ideal.le_comap_pow (invRing k).val.toRingHom m hx'
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  have hcs : (c * s) ∉ P0 k := (P0 k).primeCompl.mul_mem hc hs
  rw [mem_P0] at hcs
  refine X_prime.pow_dvd_of_dvd_mul_left m hcs ?_
  have : ((c * s : invRing k) : MvPolynomial (Fin 4) k) * (g : MvPolynomial (Fin 4) k) =
      (invRing k).val.toRingHom (c * (g * s)) := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val, Subalgebra.coe_mul]
    ring
  rw [this]
  exact h1

theorem symb_of [(P0 k).IsPrime] {m : ℕ} {g s : invRing k} (hs : s ∉ P0 k)
    (h : s * g ∈ (P0 k) ^ m) : g ∈ symbolicPower (P0 k) m := by
  unfold symbolicPower
  rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff (M := (P0 k).primeCompl)]
  refine ⟨⟨⟨s * g, h⟩, ⟨s, hs⟩⟩, ?_⟩
  simp only
  rw [← map_mul, mul_comm]

theorem coeff_symb [(P0 k).IsPrime] {m : ℕ} {g : invRing k} (hg : g ∈ symbolicPower (P0 k) m)
    {v : Fin 4 →₀ ℕ} (hv : coeff v (g : MvPolynomial (Fin 4) k) ≠ 0) :
    Finsupp.weight wt v = 0 ∧ m ≤ v 0 :=
  ⟨g.2 hv, coeff_of_X_pow_dvd (symb_dvd hg) hv⟩

/-- `d` is a minimal monomial generator of the monomial ideal `{v : weight v = 0, m ≤ v₁}`. -/
def IsMinGen (m : ℕ) (d : Fin 4 →₀ ℕ) : Prop :=
  ∀ u v : Fin 4 →₀ ℕ, u + v = d → Finsupp.weight wt u = 0 → Finsupp.weight wt v = 0 → m ≤ v 0 →
    u = 0

theorem coeff_mul_gen [(P0 k).IsPrime] {m : ℕ} {d : Fin 4 →₀ ℕ} (hd : IsMinGen m d)
    (f : invRing k) {g : invRing k} (hg : g ∈ symbolicPower (P0 k) m) :
    coeff d ((f * g : invRing k) : MvPolynomial (Fin 4) k) =
      constantCoeff (f : MvPolynomial (Fin 4) k) * coeff d (g : MvPolynomial (Fin 4) k) := by
  classical
  rw [Subalgebra.coe_mul, coeff_mul, Finset.sum_eq_single (0, d)]
  · rw [constantCoeff_eq]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_contra hcon
    have h1 : coeff x.1 (f : MvPolynomial (Fin 4) k) ≠ 0 := left_ne_zero_of_mul hcon
    have h2 : coeff x.2 (g : MvPolynomial (Fin 4) k) ≠ 0 := right_ne_zero_of_mul hcon
    obtain ⟨hw2, hm2⟩ := coeff_symb hg h2
    have hu := hd x.1 x.2 hx (f.2 h1) hw2 hm2
    apply hne
    refine Prod.ext hu ?_
    simp only
    rw [← hx, hu, zero_add]
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]

theorem minGen_a (m : ℕ) : IsMinGen m (expo m 0 (2 * m) 0) := by
  intro u v huv hu hv hm
  obtain ⟨h0, h1, h2, h3⟩ := expo_apply m 0 (2 * m) 0
  have e0 := DFunLike.congr_fun huv 0
  have e1 := DFunLike.congr_fun huv 1
  have e2 := DFunLike.congr_fun huv 2
  have e3 := DFunLike.congr_fun huv 3
  rw [Finsupp.add_apply] at e0 e1 e2 e3
  rw [wt_eq] at hu hv
  ext i
  fin_cases i <;> simp <;> omega

theorem minGen_b (m c : ℕ) (hc1 : m ≤ 3 * c) (hc2 : 3 * c < m + 3) :
    IsMinGen m (expo (3 * c) 0 0 (2 * c)) := by
  intro u v huv hu hv hm
  obtain ⟨h0, h1, h2, h3⟩ := expo_apply (3 * c) 0 0 (2 * c)
  have e0 := DFunLike.congr_fun huv 0
  have e1 := DFunLike.congr_fun huv 1
  have e2 := DFunLike.congr_fun huv 2
  have e3 := DFunLike.congr_fun huv 3
  rw [Finsupp.add_apply] at e0 e1 e2 e3
  rw [h0] at e0
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  rw [wt_eq] at hu hv
  have hv1 : v 1 = 0 := by omega
  have hv2 : v 2 = 0 := by omega
  have hu1 : u 1 = 0 := by omega
  have hu2 : u 2 = 0 := by omega
  obtain ⟨w, hw⟩ : ∃ w, v 0 = 3 * w := ⟨v 0 - v 3, by omega⟩
  have hu0 : u 0 = 0 := by omega
  have hu3 : u 3 = 0 := by omega
  ext i
  fin_cases i
  · exact hu0
  · exact hu1
  · exact hu2
  · exact hu3

end OMA.P_mo_200708

open OMA.P_mo_200708

theorem OMA.solution : type_of% @OMA.S_mo_200708.main := by
  intro k _
  refine ⟨P0 k, P0_prime, P0_height, ?_⟩
  intro 𝔪 _ h𝔪 m hm hprin
  have hPp : (P0 k).IsPrime := P0_prime
  obtain ⟨γ, hγ⟩ := hprin.principal
  have hγmem : γ ∈ Ideal.map (algebraMap (invRing k) (Localization.AtPrime 𝔪))
      (symbolicPower (P0 k) m) := by
    rw [hγ]
    exact Submodule.mem_span_singleton_self γ
  rw [IsLocalization.mem_map_algebraMap_iff (M := 𝔪.primeCompl)] at hγmem
  obtain ⟨⟨⟨g, hg⟩, ⟨s, hs⟩⟩, hgs⟩ := hγmem
  simp only at hgs
  have hcc : ∀ σ : invRing k, σ ∈ 𝔪.primeCompl → constantCoeff (σ : MvPolynomial (Fin 4) k) ≠ 0 := by
    intro σ hσ h0
    apply hσ
    show σ ∈ 𝔪
    rw [h𝔪, RingHom.mem_ker]
    exact h0
  have hI : ∀ x ∈ symbolicPower (P0 k) m, ∃ σ ρ : invRing k,
      constantCoeff (σ : MvPolynomial (Fin 4) k) ≠ 0 ∧ σ * x = ρ * g := by
    intro x hx
    have hxm : algebraMap (invRing k) (Localization.AtPrime 𝔪) x ∈
        Ideal.map (algebraMap (invRing k) (Localization.AtPrime 𝔪)) (symbolicPower (P0 k) m) :=
      Ideal.mem_map_of_mem _ hx
    rw [hγ, Submodule.mem_span_singleton] at hxm
    obtain ⟨ρL, hρL⟩ := hxm
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl ρL
    simp only at hrt
    have key : algebraMap (invRing k) (Localization.AtPrime 𝔪) (x * t * s) =
        algebraMap (invRing k) (Localization.AtPrime 𝔪) (r * g) := by
      rw [map_mul, map_mul, map_mul, ← hgs, ← hρL, ← hrt, smul_eq_mul]
      have := IsLocalization.mk'_spec (Localization.AtPrime 𝔪) r t
      rw [← this]
      ring
    rw [IsLocalization.eq_iff_exists (M := 𝔪.primeCompl)] at key
    obtain ⟨⟨c, hc⟩, key⟩ := key
    simp only at key
    refine ⟨c * t * s, c * r, hcc _ ?_, ?_⟩
    · exact 𝔪.primeCompl.mul_mem (𝔪.primeCompl.mul_mem hc t.2) hs
    · linear_combination key
  set c := (m + 2) / 3 with hc
  have hc1 : m ≤ 3 * c := by omega
  have hc2 : 3 * c < m + 3 := by omega
  have hA : 2 * m + 2 * 0 = 2 * m + 3 * 0 := by ring
  have hB : 2 * (3 * c) + 2 * 0 = 0 + 3 * (2 * c) := by ring
  have ha : mono k m 0 (2 * m) 0 hA ∈ symbolicPower (P0 k) m := by
    have : mono k m 0 (2 * m) 0 hA = (f0 k) ^ m := by
      apply Subtype.ext
      simp only [mono, f0, SubmonoidClass.coe_pow]
      ring
    rw [this]
    exact Ideal.le_comap_map (Ideal.pow_mem_pow f0_mem m)
  have hb : mono k (3 * c) 0 0 (2 * c) hB ∈ symbolicPower (P0 k) m := by
    obtain ⟨e, he⟩ : ∃ e, 3 * c = m + e := ⟨3 * c - m, by omega⟩
    have ht : 2 * e + 2 * m = 0 + 3 * (2 * c) := by omega
    refine symb_of (s := (y0 k) ^ m) (fun h => y0_not_mem (hPp.mem_of_pow_mem m h)) ?_
    have : (y0 k) ^ m * mono k (3 * c) 0 0 (2 * c) hB = (f0 k) ^ m * mono k e m 0 (2 * c) ht := by
      apply Subtype.ext
      simp only [mono, f0, y0, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      rw [he]
      ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow f0_mem m)
  have hne : expo m 0 (2 * m) 0 ≠ expo (3 * c) 0 0 (2 * c) := by
    intro h
    have h' := DFunLike.congr_fun h 2
    rw [(expo_apply m 0 (2 * m) 0).2.2.1, (expo_apply (3 * c) 0 0 (2 * c)).2.2.1] at h'
    omega
  obtain ⟨σ1, ρ1, hσ1, e1⟩ := hI _ ha
  obtain ⟨σ2, ρ2, hσ2, e2⟩ := hI _ hb
  have A1 := congrArg (fun z : invRing k => coeff (expo m 0 (2 * m) 0) (z : MvPolynomial (Fin 4) k)) e1
  have B1 := congrArg
    (fun z : invRing k => coeff (expo (3 * c) 0 0 (2 * c)) (z : MvPolynomial (Fin 4) k)) e1
  have B2 := congrArg
    (fun z : invRing k => coeff (expo (3 * c) 0 0 (2 * c)) (z : MvPolynomial (Fin 4) k)) e2
  rw [coeff_mul_gen (minGen_a m) σ1 ha, coeff_mul_gen (minGen_a m) ρ1 hg, coeff_mono_self] at A1
  rw [coeff_mul_gen (minGen_b m c hc1 hc2) σ1 ha, coeff_mul_gen (minGen_b m c hc1 hc2) ρ1 hg,
    coeff_mono_ne _ _ _ _ _ _ hne] at B1
  rw [coeff_mul_gen (minGen_b m c hc1 hc2) σ2 hb, coeff_mul_gen (minGen_b m c hc1 hc2) ρ2 hg,
    coeff_mono_self] at B2
  have hρ1 : constantCoeff (ρ1 : MvPolynomial (Fin 4) k) ≠ 0 := by
    intro h
    rw [h, zero_mul, mul_one] at A1
    exact hσ1 A1
  rw [mul_zero] at B1
  have hg0 := (mul_eq_zero.mp B1.symm).resolve_left hρ1
  rw [hg0, mul_zero, mul_one] at B2
  exact hσ2 B2
