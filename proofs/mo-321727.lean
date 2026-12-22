import OMAStatements.S_mo_321727

open NumberField UniqueFactorizationMonoid Filter Topology
open scoped BigOperators

namespace OMAW321727

abbrev KK : Type := CyclotomicField 4 ℚ

instance instCyc4 : IsCyclotomicExtension {4} ℚ KK := CyclotomicField.isCyclotomicExtension 4 ℚ

theorem hz : IsPrimitiveRoot (IsCyclotomicExtension.zeta 4 ℚ KK) 4 :=
  IsCyclotomicExtension.zeta_spec 4 ℚ KK

noncomputable def zz : 𝓞 KK := hz.toInteger

theorem zz_sq : zz * zz = -1 := by
  have h1 : IsPrimitiveRoot zz 4 := hz.toInteger_isPrimitiveRoot
  have h2 : IsPrimitiveRoot (zz ^ 2) (4 / 2) := h1.pow_of_dvd (by norm_num) (by norm_num)
  have h3 : zz ^ 2 = -1 := IsPrimitiveRoot.eq_neg_one_of_two_right (by simpa using h2)
  rw [← sq]; exact h3

theorem zz_sq' : zz * zz = ((-1 : ℤ) : 𝓞 KK) := by
  rw [zz_sq]; simp

noncomputable def phi : GaussianInt →+* 𝓞 KK :=
  Zsqrtd.lift ⟨zz, zz_sq'⟩

theorem phi_inj : Function.Injective phi := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 : phi ((x.norm : ℤ) : GaussianInt) = 0 := by
    rw [Zsqrtd.norm_eq_mul_conj, map_mul, hx, zero_mul]
  rw [map_intCast] at h1
  have h2 : x.norm = 0 := by exact_mod_cast h1
  exact GaussianInt.norm_eq_zero.1 h2

theorem phi_surj : Function.Surjective phi := by
  intro y
  obtain ⟨f, hf, hy⟩ := hz.integralPowerBasis.exists_eq_aeval y
  have hd : hz.integralPowerBasis.dim = 2 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim]
    decide
  have hf' : f.natDegree ≤ 1 := by
    rw [hd] at hf
    omega
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hf'
  refine ⟨⟨b, a⟩, ?_⟩
  rw [hy, hab]
  simp [phi, Zsqrtd.lift_apply_apply, IsPrimitiveRoot.integralPowerBasis_gen, zz,
    add_comm]

noncomputable def ee : GaussianInt ≃+* 𝓞 KK := RingEquiv.ofBijective phi ⟨phi_inj, phi_surj⟩

theorem ee_apply (x : GaussianInt) : ee x = phi x := rfl

instance : IsPrincipalIdealRing (𝓞 KK) := IsPrincipalIdealRing.of_surjective phi phi_surj

theorem prime3 (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) : Prime ((p : ℕ) : 𝓞 KK) := by
  have := Fact.mk hp
  have h := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p h3
  have : ee (p : GaussianInt) = ((p : ℕ) : 𝓞 KK) := map_natCast ee p
  rw [← this]
  exact (MulEquiv.prime_iff ee).2 h

namespace CodexW25435

theorem norm_prime (z : GaussianInt) (p : ℕ) (hp : p.Prime)
    (hn : z.norm.natAbs = p) : Prime z := by
  apply irreducible_iff_prime.mp
  rw [irreducible_iff]
  constructor
  · intro hu
    have := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hn] at this
    exact hp.ne_one this
  · intro a b hab
    by_contra h
    push Not at h
    have hm : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hn]
    exact Nat.not_prime_of_mul_eq hm
      (fun hh => h.1 (Zsqrtd.norm_eq_one_iff.mp hh))
      (fun hh => h.2 (Zsqrtd.norm_eq_one_iff.mp hh)) hp

end CodexW25435

theorem split1 (p : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) :
    ∃ x y : 𝓞 KK, Prime x ∧ Prime y ∧ ((p : ℕ) : 𝓞 KK) = x * y ∧ IsCoprime x y := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (show p % 4 ≠ 3 by omega)
  have ha : 0 < a := by
    by_contra hh
    have ha0 : a = 0 := by omega
    have hb : b ^ 2 = p := by simpa [ha0] using hab
    exact Nat.Prime.not_prime_pow (by omega : 2 ≤ 2) (hb.symm ▸ hp)
  have hb : 0 < b := by
    by_contra hh
    have hb0 : b = 0 := by omega
    have haa : a ^ 2 = p := by simpa [hb0] using hab
    exact Nat.Prime.not_prime_pow (by omega : 2 ≤ 2) (haa.symm ▸ hp)
  have hap : a < p := by nlinarith
  have hp2 : p ≠ 2 := by omega
  have hc : Nat.Coprime (2 * a) p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd
      have := hp.two_le
      omega
    · have := Nat.le_of_dvd ha hd
      omega
  let x : 𝓞 KK := a + b * zz
  let y : 𝓞 KK := a - b * zz
  have hx : ee (⟨a, b⟩ : GaussianInt) = x := by
    simp [ee_apply, phi, Zsqrtd.lift, x]
  have hy : ee (⟨a, -(b : ℤ)⟩ : GaussianInt) = y := by
    simp [ee_apply, phi, Zsqrtd.lift, y, sub_eq_add_neg]
  have hn : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
  have hg : Prime (⟨a, b⟩ : GaussianInt) := by
    apply CodexW25435.norm_prime _ p hp
    have he : (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm = p := by
      simp only [Zsqrtd.norm_def]
      nlinarith [hn]
    rw [he, Int.natAbs_natCast]
  have hg' : Prime (⟨a, -(b : ℤ)⟩ : GaussianInt) := by
    apply CodexW25435.norm_prime _ p hp
    have he : (⟨(a : ℤ), -(b : ℤ)⟩ : GaussianInt).norm = p := by
      simp only [Zsqrtd.norm_def]
      nlinarith [hn]
    rw [he, Int.natAbs_natCast]
  have hxy : (p : 𝓞 KK) = x * y := by
    have hh : (a : 𝓞 KK) ^ 2 + (b : 𝓞 KK) ^ 2 = p := by exact_mod_cast hab
    dsimp [x, y]
    linear_combination -hh + (b : 𝓞 KK) ^ 2 * zz_sq
  refine ⟨x, y, hx ▸ (MulEquiv.prime_iff ee).mpr hg,
    hy ▸ (MulEquiv.prime_iff ee).mpr hg', hxy, ?_⟩
  obtain ⟨u, v, huv⟩ := (hc.cast : IsCoprime ((2 * a : ℕ) : 𝓞 KK) (p : 𝓞 KK))
  refine ⟨u + v * y, u, ?_⟩
  have hs : x + y = ((2 * a : ℕ) : 𝓞 KK) := by
    dsimp [x, y]
    push_cast
    ring
  linear_combination huv - v * hxy + u * hs

theorem card_nf_of_prime (x : 𝓞 KK) (hx : Prime x) :
    Multiset.card (normalizedFactors (Ideal.span {x})) = 1 := by
  have hne : Ideal.span {x} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hx.ne_zero
  have hP : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hx.ne_zero).2 hx
  have hpr : Prime (Ideal.span {x}) := Ideal.prime_of_isPrime hne hP
  rw [normalizedFactors_irreducible hpr.irreducible]
  simp

theorem card_nf_mul (x y : 𝓞 KK) (hx : x ≠ 0) (hy : y ≠ 0) :
    Multiset.card (normalizedFactors (Ideal.span {x * y})) =
      Multiset.card (normalizedFactors (Ideal.span {x})) +
        Multiset.card (normalizedFactors (Ideal.span {y})) := by
  have hx' : Ideal.span {x} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hx
  have hy' : Ideal.span {y} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hy
  rw [← Ideal.span_singleton_mul_span_singleton, normalizedFactors_mul hx' hy', Multiset.card_add]

theorem parity (n : ℕ) (hn : n % 2 = 1) :
    (Even (Multiset.card (normalizedFactors (Ideal.span {((n : ℕ) : 𝓞 KK)}))) ↔ n % 4 = 1) := by
  revert hn
  refine Nat.recOnMul ?_ ?_ ?_ ?_ n
  · norm_num
  · intro h
    simp [Ideal.span_singleton_one, ← Ideal.one_eq_top, normalizedFactors_one]
  · intro p hp hodd
    have hres : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hres with h1 | h3
    · obtain ⟨x, y, hx, hy, hxy, hcop⟩ := split1 p hp h1
      rw [hxy, card_nf_mul x y hx.ne_zero hy.ne_zero,
        card_nf_of_prime x hx, card_nf_of_prime y hy]
      norm_num [h1]
    · rw [card_nf_of_prime _ (prime3 p hp h3)]
      norm_num [h3]
  · intro a b ha hb hab
    have hodd := Nat.odd_mul.mp (Nat.odd_iff.mpr hab)
    have haodd := Nat.odd_iff.mp hodd.1
    have hbodd := Nat.odd_iff.mp hodd.2
    have ha0 : (a : 𝓞 KK) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : 𝓞 KK) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, card_nf_mul _ _ ha0 hb0, Nat.even_add, ha haodd, hb hbodd,
      Nat.mul_mod]
    have hares : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have hbres : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases hares with ha1 | ha3 <;> rcases hbres with hb1 | hb3 <;>
      simp_all

theorem sqf_elem (n : ℕ) (hsq : Squarefree n) (hn : n % 2 = 1) :
    Squarefree ((n : ℕ) : 𝓞 KK) := by
  suffices h : ∀ k : ℕ, Squarefree k → k % 2 = 1 → Squarefree (k : 𝓞 KK) from
    h n hsq hn
  apply Nat.recOnMul
  · intro _ h
    omega
  · intro _ _
    simpa using (squarefree_one : Squarefree (1 : 𝓞 KK))
  · intro p hp _ hodd
    have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · obtain ⟨x, y, hx, hy, hxy, hc⟩ := split1 p hp h1
      rw [hxy]
      exact squarefree_mul_iff.mpr ⟨hc.isRelPrime, hx.squarefree, hy.squarefree⟩
    · exact (prime3 p hp h3).squarefree
  · intro a b ha hb hs ho
    obtain ⟨hc, hsa, hsb⟩ := Nat.squarefree_mul_iff.mp hs
    obtain ⟨hoa, hob⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr ho)
    have hc' : IsCoprime (a : 𝓞 KK) (b : 𝓞 KK) := by
      simpa using hc.isCoprime.map (Int.castRingHom (𝓞 KK))
    rw [Nat.cast_mul]
    exact squarefree_mul_iff.mpr
      ⟨hc'.isRelPrime, ha hsa (Nat.odd_iff.mp hoa), hb hsb (Nat.odd_iff.mp hob)⟩

namespace CodexW41857

theorem single (N m : ℕ) (hm : 0 < m) :
    (((Finset.range N).filter (fun i => Nat.Coprime m 4 ∧ m * m ∣ 4 * i + 1)).card : ℝ) ≤
      (N : ℝ) / ((m : ℝ) * m) + 1 := by
  classical
  by_cases hc : Nat.Coprime m 4
  · have hcard : ((Finset.range N).filter (fun i => Nat.Coprime m 4 ∧ m * m ∣ 4 * i + 1)).card ≤ N / (m*m) + 1 := by
      apply le_trans (Finset.card_le_card_of_injOn (fun i => i / (m*m)) (t := Finset.range (N / (m*m) + 1)) ?_ ?_) (by simp)
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hi.1))
      · intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
        have he : Nat.ModEq (m*m) (4*i+1) (4*j+1) :=
          (Nat.modEq_zero_iff_dvd.mpr hi.2.2).trans (Nat.modEq_zero_iff_dvd.mpr hj.2.2).symm
        have he' : Nat.ModEq (m*m) i j := Nat.ModEq.cancel_left_of_coprime (hc.mul_left hc) (Nat.ModEq.add_right_cancel' 1 he)
        have hi' := Nat.mod_add_div i (m*m)
        have hj' := Nat.mod_add_div j (m*m)
        change i % (m*m) = j % (m*m) at he'
        change i / (m*m) = j / (m*m) at hij
        rw [hij] at hi'
        omega
    have hd : ((N / (m*m) : ℕ) : ℝ) ≤ (N : ℝ) / ((m : ℝ)*m) := by
      apply (le_div_iff₀ (by positivity)).2
      exact_mod_cast Nat.div_mul_le_self N (m*m)
    calc
      _ ≤ ((N / (m*m) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      _ ≤ _ := by linarith
  · simp [hc]
    positivity

theorem series (M : ℕ) :
    (∑ k ∈ Finset.range M, (1 : ℝ) / (((k : ℝ)+3)*((k : ℝ)+3))) ≤
      1/2 - 1/((M : ℝ)+2) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h : (1 : ℝ) / (((M : ℝ)+3)*((M : ℝ)+3)) ≤
        1/((M : ℝ)+2) - 1/((M : ℝ)+3) := by
      have hp : (0 : ℝ) < (M : ℝ)+2 := by positivity
      have hq : (0 : ℝ) < (M : ℝ)+3 := by positivity
      field_simp
      nlinarith
    push_cast
    simp only [add_assoc] at *
    norm_num at *
    linarith

end CodexW41857

theorem count_lb (N : ℕ) (hN : 10000 ≤ N) :
    (N : ℝ) / 4 ≤ (((Finset.range N).filter (fun i => Squarefree (4 * i + 1))).card : ℝ) := by
  classical
  let M := Nat.sqrt (4*N) + 1
  let B := fun k => (Finset.range N).filter (fun i => Nat.Coprime (k+3) 4 ∧ (k+3)*(k+3) ∣ 4*i+1)
  have cover : (Finset.range N).filter (fun i => ¬ Squarefree (4*i+1)) ⊆
      (Finset.range M).biUnion B := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hn := hi.2
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨p, hp, hd⟩ := hn
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hne : p ≠ 2 := by
        intro he
        subst p
        have hh := Nat.mod_eq_zero_of_dvd hd
        omega
      omega
    have hcp : Nat.Coprime p 4 := by
      have hc : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr (by
        intro h
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega)
      simpa using hc.mul_right hc
    have hsq : p*p ≤ 4*N := le_trans (Nat.le_of_dvd (by omega) hd) (by omega)
    have hpM : p ≤ Nat.sqrt (4*N) := Nat.le_sqrt.mpr hsq
    apply Finset.mem_biUnion.mpr
    refine ⟨p-3, Finset.mem_range.mpr (by dsimp [M]; omega), ?_⟩
    have he : p-3+3 = p := by omega
    simp only [B, he, Finset.mem_filter, Finset.mem_range]
    exact ⟨hi.1, hcp, hd⟩
  have hbad : (((Finset.range N).filter (fun i => ¬ Squarefree (4*i+1))).card : ℝ) ≤
      (N : ℝ)/2 + M := by
    have hcard := (Finset.card_le_card cover).trans (Finset.card_biUnion_le)
    have hcast : (((Finset.range N).filter (fun i => ¬ Squarefree (4*i+1))).card : ℝ) ≤
        ∑ k ∈ Finset.range M, ((B k).card : ℝ) := by exact_mod_cast hcard
    apply hcast.trans
    calc
      (∑ k ∈ Finset.range M, ((B k).card : ℝ)) ≤
          ∑ k ∈ Finset.range M, ((N : ℝ) / (((k : ℝ)+3)*((k : ℝ)+3)) + 1) := by
        apply Finset.sum_le_sum
        intro k hk
        simpa [B] using CodexW41857.single N (k+3) (by omega)
      _ = (N : ℝ) * (∑ k ∈ Finset.range M, (1 : ℝ) / (((k : ℝ)+3)*((k : ℝ)+3))) + M := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp [div_eq_mul_inv]
      _ ≤ (N : ℝ)/2 + M := by
        have hs := CodexW41857.series M
        have ht : (0 : ℝ) ≤ 1 / ((M : ℝ)+2) := by positivity
        have hs2 : (∑ k ∈ Finset.range M, (1 : ℝ) / (((k : ℝ)+3)*((k : ℝ)+3))) ≤ 1/2 := by linarith
        have hh := mul_le_mul_of_nonneg_left hs2 (show (0 : ℝ) ≤ N by positivity)
        linarith
  have hM : (M : ℝ) ≤ (N : ℝ)/4 := by
    have hs := Nat.sqrt_le (4*N)
    have hs' : (Nat.sqrt (4*N) : ℝ) * Nat.sqrt (4*N) ≤ 4*(N : ℝ) := by exact_mod_cast hs
    have hN' : (10000 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [M]
    push_cast
    nlinarith [sq_nonneg ((N : ℝ) - 32), sq_nonneg ((Nat.sqrt (4*N) : ℝ) - 20)]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range N) (p := fun i => Squarefree (4*i+1))
  have hc' : (((Finset.range N).filter (fun i => Squarefree (4*i+1))).card : ℝ) +
      (((Finset.range N).filter (fun i => ¬ Squarefree (4*i+1))).card : ℝ) = N := by
    exact_mod_cast (by simpa using hc : _ = N)
  linarith

theorem mob_ge (n : ℕ) (hn : n % 4 = 1) :
    (if Squarefree n then (1 : ℝ) else 0) ≤ OMA.S_mo_321727.mobius KK ((n : ℕ) : 𝓞 KK) := by
  have hodd : n % 2 = 1 := by omega
  have hpar := (parity n hodd).2 hn
  unfold OMA.S_mo_321727.mobius
  split_ifs with h1 h2 h2
  · rw [hpar.neg_one_pow]
  · exact absurd (Ideal.squarefree_span_singleton.2 (sqf_elem n h1 hodd)) h2
  · rw [hpar.neg_one_pow]; norm_num
  · exact le_refl _

theorem mean_lb (N : ℕ) (hN : 10000 ≤ N) :
    (1 : ℝ) / 4 ≤
      (∑ i ∈ Finset.range N, OMA.S_mo_321727.mobius KK (4 * (i : 𝓞 KK) + 1)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [le_div_iff₀ hNpos]
  have hc := count_lb N hN
  have hsum : (((Finset.range N).filter (fun i => Squarefree (4 * i + 1))).card : ℝ) ≤
      ∑ i ∈ Finset.range N, OMA.S_mo_321727.mobius KK (4 * (i : 𝓞 KK) + 1) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro i _
    have h := mob_ge (4 * i + 1) (by omega)
    have hcast : ((4 * i + 1 : ℕ) : 𝓞 KK) = 4 * (i : 𝓞 KK) + 1 := by push_cast; ring
    rw [hcast] at h
    exact h
  linarith

theorem four_ne : (4 : 𝓞 KK) ≠ 0 := by
  intro h
  have := congrArg (algebraMap (𝓞 KK) KK) h
  simp at this

end OMAW321727

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321727.main) := by
  intro h
  have ht := h OMAW321727.KK 4 1 OMAW321727.four_ne
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop 10000)).exists
  have := OMAW321727.mean_lb N hN.2
  linarith [hN.1]
