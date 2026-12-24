import OMAStatements.S_mo_485589
import Mathlib

-- Problem: Cartier divisors on GIT quotients (comment counterexample)
-- Source: https://mathoverflow.net/questions/485589
-- Credit: @yhay81

open MvPolynomial OMA.S_mo_485589

private lemma monomial_mem_invariant {k : Type*} [Field k] :
    ∀ s (m : Fin 4 →₀ ℕ), m 0 + m 1 = s → m 2 + m 3 = s →
      (monomial m (1 : k)) ∈ invariantSubring k := by
  intro s
  induction s with
  | zero =>
    intro m h01 h23
    have hm : m = 0 := by
      ext i; fin_cases i <;> simp <;> omega
    rw [hm, show (monomial (0 : Fin 4 →₀ ℕ) (1 : k)) = 1 by rw [monomial_zero', map_one]]
    exact (invariantSubring k).one_mem
  | succ t ih =>
    intro m h01 h23
    have hex01 : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ 1 ≤ m i := by
      by_cases h : 1 ≤ m 0
      · exact ⟨0, Or.inl rfl, h⟩
      · exact ⟨1, Or.inr rfl, by omega⟩
    have hex23 : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ 1 ≤ m j := by
      by_cases h : 1 ≤ m 2
      · exact ⟨2, Or.inl rfl, h⟩
      · exact ⟨3, Or.inr rfl, by omega⟩
    obtain ⟨i, hi, hmi⟩ := hex01
    obtain ⟨j, hj, hmj⟩ := hex23
    let m' : Fin 4 →₀ ℕ := m - Finsupp.single i 1 - Finsupp.single j 1
    have hsplit : m' + (Finsupp.single i 1 + Finsupp.single j 1) = m := by
      ext u
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        fin_cases u <;> simp [m'] <;> omega
    have h01' : m' 0 + m' 1 = t := by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [m'] <;> omega
    have h23' : m' 2 + m' 3 = t := by
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [m'] <;> omega
    have hgen : (X i * X j : MvPolynomial (Fin 4) k) ∈ invariantSubring k := by
      apply Algebra.subset_adjoin
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
    have hmul : monomial m (1 : k) = monomial m' 1 * (X i * X j) := by
      rw [X, X, monomial_mul, monomial_mul, one_mul, one_mul, hsplit]
    rw [hmul]
    exact (invariantSubring k).mul_mem (ih m' h01' h23') hgen

private lemma mem_invariant_iff {k : Type*} [Field k] (f : MvPolynomial (Fin 4) k) :
    f ∈ invariantSubring k ↔ ∀ m ∈ f.support, m 0 + m 1 = m 2 + m 3 := by
  constructor
  · intro hf
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
    · intro x hx m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        (rw [X, X, monomial_mul, one_mul, mem_support_iff, coeff_monomial] at hm;
         split_ifs at hm with he
         · rw [← he]; simp
         · exact absurd rfl hm)
    · intro c m hm
      rw [mem_support_iff, algebraMap_eq, coeff_C] at hm
      by_cases h0 : m = 0
      · subst h0; simp
      · simp [Ne.symm h0] at hm
    · intro x y _ _ hx hy m hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add (p := x) (q := y) hm) with h | h
      · exact hx m h
      · exact hy m h
    · intro x y _ _ hx hy m hm
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul x y hm)
      have e1 := hx m1 hm1
      have e2 := hy m2 hm2
      simp only [Finsupp.add_apply]
      omega
  · intro hf
    rw [f.as_sum]
    apply (invariantSubring k).sum_mem
    intro m hm
    have hbal := hf m hm
    rw [show monomial m (f.coeff m) = C (f.coeff m) * monomial m 1 by
      rw [C_mul_monomial, mul_one]]
    exact (invariantSubring k).mul_mem ((invariantSubring k).algebraMap_mem _)
      (monomial_mem_invariant (m 0 + m 1) m rfl hbal.symm)

private noncomputable def weightMap (m : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (m 0 + m 1) + Finsupp.single 1 (m 2 + m 3) +
  Finsupp.single 2 (m 0 + m 2) + Finsupp.single 3 (m 1 + m 3)

private lemma weightMap_inj {m1 m2 : Fin 4 →₀ ℕ}
    (h1 : m1 0 = 0 ∨ m1 3 = 0) (h2 : m2 0 = 0 ∨ m2 3 = 0)
    (heq : weightMap m1 = weightMap m2) : m1 = m2 := by
  have e0 : m1 0 + m1 1 = m2 0 + m2 1 := by
    simpa [weightMap] using congrFun (congrArg DFunLike.coe heq) 0
  have e1 : m1 2 + m1 3 = m2 2 + m2 3 := by
    simpa [weightMap] using congrFun (congrArg DFunLike.coe heq) 1
  have e2 : m1 0 + m1 2 = m2 0 + m2 2 := by
    simpa [weightMap] using congrFun (congrArg DFunLike.coe heq) 2
  have e3 : m1 1 + m1 3 = m2 1 + m2 3 := by
    simpa [weightMap] using congrFun (congrArg DFunLike.coe heq) 3
  ext i; fin_cases i
  · change m1 0 = m2 0; omega
  · change m1 1 = m2 1; omega
  · change m1 2 = m2 2; omega
  · change m1 3 = m2 3; omega

private lemma reduce_monomial {k : Type*} [Field k] :
    ∀ t (m : Fin 4 →₀ ℕ) (c : k), min (m 0) (m 3) = t →
      ∃ Q : MvPolynomial (Fin 4) k,
        monomial m c - Q ∈ Ideal.span ({X 0 * X 3 - X 1 * X 2} : Set (MvPolynomial (Fin 4) k)) ∧
        ∀ u ∈ Q.support, u 0 = 0 ∨ u 3 = 0 := by
  intro t
  induction t with
  | zero =>
    intro m c ht
    refine ⟨monomial m c, by simp, fun u hu => ?_⟩
    rw [mem_support_iff, coeff_monomial] at hu
    have he : m = u := by by_contra h; simp [h] at hu
    rw [← he]; omega
  | succ t' ih =>
    intro m c ht
    let m' : Fin 4 →₀ ℕ := m - Finsupp.single 0 1 - Finsupp.single 3 1
    let m'' : Fin 4 →₀ ℕ := m' + Finsupp.single 1 1 + Finsupp.single 2 1
    have h03 : m' + (Finsupp.single 0 1 + Finsupp.single 3 1) = m := by
      ext i; fin_cases i <;> simp [m'] <;> omega
    have h12 : m' + (Finsupp.single 1 1 + Finsupp.single 2 1) = m'' := by
      simp [m'', add_assoc]
    have hdiff : monomial m c - monomial m'' c =
        monomial m' c * (X 0 * X 3 - X 1 * X 2) := by
      rw [mul_sub, X, X, X, X, monomial_mul, monomial_mul, monomial_mul, monomial_mul,
          mul_one, mul_one, h03, h12]
    have hmin : min (m'' 0) (m'' 3) = t' := by
      have hm0 : m'' 0 = m 0 - 1 := by simp [m'', m']
      have hm3 : m'' 3 = m 3 - 1 := by simp [m'', m']
      omega
    obtain ⟨Q, hQmem, hQred⟩ := ih m'' c hmin
    refine ⟨Q, ?_, hQred⟩
    have hstep : monomial m c - monomial m'' c ∈
        Ideal.span ({X 0 * X 3 - X 1 * X 2} : Set (MvPolynomial (Fin 4) k)) := by
      rw [hdiff]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [show monomial m c - Q = (monomial m c - monomial m'' c) + (monomial m'' c - Q) by ring]
    exact Ideal.add_mem _ hstep hQmem

private lemma reduce_poly {k : Type*} [Field k] (P : MvPolynomial (Fin 4) k) :
    ∃ Q : MvPolynomial (Fin 4) k,
      P - Q ∈ Ideal.span ({X 0 * X 3 - X 1 * X 2} : Set (MvPolynomial (Fin 4) k)) ∧
      ∀ u ∈ Q.support, u 0 = 0 ∨ u 3 = 0 := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Qp, hQp, hrp⟩ := hp
    obtain ⟨Qq, hQq, hrq⟩ := hq
    refine ⟨Qp + Qq, ?_, fun u hu => ?_⟩
    · rw [show p + q - (Qp + Qq) = (p - Qp) + (q - Qq) by ring]
      exact Ideal.add_mem _ hQp hQq
    · rcases Finset.mem_union.mp (MvPolynomial.support_add (p := Qp) (q := Qq) hu) with h | h
      · exact hrp u h
      · exact hrq u h
  | monomial m c =>
    exact reduce_monomial (min (m 0) (m 3)) m c rfl

private lemma quotient_equiv {k : Type*} [Field k] :
    Nonempty ((MvPolynomial (Fin 4) k ⧸ Ideal.span {(X 0 * X 3 - X 1 * X 2 : MvPolynomial (Fin 4) k)}) ≃ₐ[k]
      invariantSubring k) := by
  let g0 : invariantSubring k := ⟨X 0 * X 2, Algebra.subset_adjoin (by simp)⟩
  let g1 : invariantSubring k := ⟨X 0 * X 3, Algebra.subset_adjoin (by simp)⟩
  let g2 : invariantSubring k := ⟨X 1 * X 2, Algebra.subset_adjoin (by simp)⟩
  let g3 : invariantSubring k := ⟨X 1 * X 3, Algebra.subset_adjoin (by simp)⟩
  let gv : Fin 4 → invariantSubring k
    | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3
  let gvP : Fin 4 → MvPolynomial (Fin 4) k
    | 0 => X 0 * X 2 | 1 => X 0 * X 3 | 2 => X 1 * X 2 | 3 => X 1 * X 3
  let φ : MvPolynomial (Fin 4) k →ₐ[k] invariantSubring k := MvPolynomial.aeval gv
  have hval_mon : ∀ m (c : k), (φ (monomial m c)).val = monomial (weightMap m) c := by
    intro m c
    change ((invariantSubring k).val.comp φ) (monomial m c) = monomial (weightMap m) c
    rw [show (invariantSubring k).val.comp φ = MvPolynomial.aeval gvP by
      ext i; fin_cases i <;> simp [φ, gv, gvP, g0, g1, g2, g3]]
    rw [aeval_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (by simp)]
    simp only [Fin.prod_univ_four, gvP]
    have hpow : ∀ (i j : Fin 4) (e : ℕ),
        (X i * X j : MvPolynomial (Fin 4) k) ^ e =
          monomial (Finsupp.single i e + Finsupp.single j e) 1 := by
      intro i j e
      rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
    rw [hpow 0 2, hpow 0 3, hpow 1 2, hpow 1 3]
    simp only [monomial_mul, C_mul_monomial, mul_one, algebraMap_eq]
    exact congrArg (fun s => monomial s c) (by
      ext i; fin_cases i
      · simp [weightMap]
      · simp [weightMap]
      · simp [weightMap]
      · simp [weightMap])
  have hI_le : Ideal.span ({X 0 * X 3 - X 1 * X 2} : Set (MvPolynomial (Fin 4) k)) ≤
      RingHom.ker φ.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    apply Subtype.ext
    simp [φ, gv, g0, g1, g2, g3]; ring
  have hker_eq : RingHom.ker φ.toRingHom =
      Ideal.span ({X 0 * X 3 - X 1 * X 2} : Set (MvPolynomial (Fin 4) k)) := by
    refine le_antisymm ?_ hI_le
    intro P hP
    obtain ⟨Q, hPQ, hQred⟩ := reduce_poly P
    have hQker : φ Q = 0 := by
      have h1 : φ (P - Q) = 0 := hI_le hPQ
      rw [map_sub, sub_eq_zero] at h1
      rw [← h1]; exact hP
    have hQzero : Q = 0 := by
      by_contra hne
      obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hne
      have hcoeff : coeff (weightMap m0) (φ Q).val = Q.coeff m0 := by
        conv_lhs => rw [Q.as_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
        rw [coeff_sum, Finset.sum_eq_single m0]
        · rw [hval_mon, coeff_monomial, if_pos rfl]
        · intro m hm hne'
          rw [hval_mon, coeff_monomial]
          have hwm : weightMap m ≠ weightMap m0 := fun he =>
            hne' (weightMap_inj (hQred m hm) (hQred m0 hm0) he)
          exact if_neg hwm
        · intro hnot; exact absurd hm0 hnot
      rw [hQker] at hcoeff
      simp only [ZeroMemClass.coe_zero, coeff_zero] at hcoeff
      exact (mem_support_iff.mp hm0) hcoeff.symm
    rw [hQzero, sub_zero] at hPQ
    exact hPQ
  have hsurj : Function.Surjective φ := by
    rintro ⟨f, hf⟩
    have hmem : f ∈ AlgHom.range ((invariantSubring k).val.comp φ) := by
      refine Algebra.adjoin_le ?_ hf
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨X 0, by simp [φ, gv, g0]⟩
      · exact ⟨X 1, by simp [φ, gv, g1]⟩
      · exact ⟨X 2, by simp [φ, gv, g2]⟩
      · exact ⟨X 3, by simp [φ, gv, g3]⟩
    obtain ⟨P, hP⟩ := hmem
    exact ⟨P, Subtype.ext hP⟩
  exact ⟨(Ideal.quotientEquivAlgOfEq k hker_eq.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩


private lemma prime_X3 {k : Type*} [Field k] : Prime (X 3 : MvPolynomial (Fin 4) k) := by
  let v : Fin 4 → MvPolynomial (Fin 4) k
    | 0 => X 0 | 1 => X 1 | 2 => X 2 | 3 => 0
  let ev3 : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 4) k := MvPolynomial.aeval v
  have hev_coeff : ∀ (p : MvPolynomial (Fin 4) k) (u : Fin 4 →₀ ℕ),
      coeff u (ev3 p) = if u 3 = 0 then coeff u p else 0 := by
    intro p u
    induction p using MvPolynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, coeff_add, coeff_add, ha, hb]
      split_ifs <;> ring
    | monomial m c =>
      rw [aeval_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (by simp)]
      simp only [Fin.prod_univ_four, v, algebraMap_eq]
      by_cases hm3 : m 3 = 0
      · have hmon : C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * (0 : MvPolynomial (Fin 4) k) ^ m 3) =
            monomial m c := by
          rw [hm3, pow_zero, mul_one, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
            monomial_mul, monomial_mul, C_mul_monomial, one_mul, one_mul, mul_one]
          exact congrArg (fun s => monomial s c) (by ext i; fin_cases i <;> simp [hm3])
        rw [hmon, coeff_monomial]
        by_cases hmu : m = u
        · subst hmu; simp [hm3]
        · simp [hmu]
      · simp only [zero_pow hm3, mul_zero, coeff_zero, coeff_monomial]
        split_ifs with hu hmu
        · subst hmu; exact absurd hu hm3
        · rfl
        · rfl
  have hker : Ideal.span {(X 3 : MvPolynomial (Fin 4) k)} = RingHom.ker ev3.toRingHom := by
    ext p
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    change X 3 ∣ p ↔ ev3 p = 0
    constructor
    · rintro ⟨q, rfl⟩; simp [ev3, v]
    · intro h0
      have hterm : ∀ m ∈ p.support, 1 ≤ m 3 := by
        intro m hm
        by_contra hlt
        have hm3 : m 3 = 0 := Nat.eq_zero_of_not_pos hlt
        have hc := hev_coeff p m
        rw [h0, coeff_zero, if_pos hm3] at hc
        exact (mem_support_iff.mp hm) hc.symm
      refine ⟨∑ m ∈ p.support, monomial (m - Finsupp.single 3 1) (p.coeff m), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [X, monomial_mul, one_mul]
      exact congrArg (fun s => monomial s (p.coeff m))
        (by ext i; fin_cases i <;> simp; exact (Nat.add_sub_of_le (hterm m hm)).symm)
  have hsp : (Ideal.span {(X 3 : MvPolynomial (Fin 4) k)}).IsPrime := by
    rw [hker]; exact RingHom.ker_isPrime ev3.toRingHom
  exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mp hsp

private lemma prime_pow_dvd_of_dvd_mul {A : Type*} [CommRing A] [IsDomain A]
    {p c : A} (hp : Prime p) (hc : ¬ p ∣ c) :
    ∀ (n : ℕ) (x : A), p ^ n ∣ c * x → p ^ n ∣ x := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hdvd
    have hd1 : p ∣ c * x := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero m)) hdvd
    rcases hp.dvd_or_dvd hd1 with h | ⟨x', hx'⟩
    · exact absurd h hc
    · have hd' : p ^ m ∣ c * x' := by
        rw [pow_succ', hx', mul_left_comm] at hdvd
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
      obtain ⟨r, hr⟩ := ih x' hd'
      exact ⟨r, by rw [hx', hr, pow_succ', mul_assoc]⟩

private lemma coeff_single_mul {k : Type*} [Field k] (s : Fin 4 →₀ ℕ)
    (q : MvPolynomial (Fin 4) k) (m : Fin 4 →₀ ℕ) :
    coeff (s + m) (monomial s 1 * q) = coeff m q := by
  conv_lhs => rw [q.as_sum, Finset.mul_sum, coeff_sum]
  by_cases hm : m ∈ q.support
  · rw [Finset.sum_eq_single m]
    · rw [monomial_mul, one_mul, coeff_monomial, if_pos rfl]
    · intro u _ hne
      rw [monomial_mul, one_mul, coeff_monomial, if_neg]
      intro he; exact hne (add_left_cancel he)
    · intro hnot; exact absurd hm hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm]
    · intro u hu
      rw [monomial_mul, one_mul, coeff_monomial, if_neg]
      intro he
      have : u = m := add_left_cancel he
      exact hm (this ▸ hu)

private lemma mem_span_X3_pow_support {k : Type*} [Field k] (n : ℕ)
    {f q : MvPolynomial (Fin 4) k} (hf : f = X 3 ^ n * q)
    {m : Fin 4 →₀ ℕ} (hm : m ∈ q.support) :
    m + Finsupp.single 3 n ∈ f.support := by
  rw [mem_support_iff, hf, X_pow_eq_monomial, add_comm m, coeff_single_mul]
  exact mem_support_iff.mp hm

private lemma symbolicPower_eq {k : Type*} [Field k] (n : ℕ) :
    symbolicPower k n = Ideal.comap (invariantSubring k).val (Ideal.span {X 3 ^ n}) := by
  let R := invariantSubring k
  let p := imagePrime k
  let ac : R := ⟨X 0 * X 2, Algebra.subset_adjoin (by simp)⟩
  let ad : R := ⟨X 0 * X 3, Algebra.subset_adjoin (by simp)⟩
  have hac_notp : ac ∉ p := by
    simp only [p, imagePrime, Ideal.mem_comap, Ideal.mem_span_singleton, ac, Subalgebra.coe_val]
    rintro ⟨r, hr⟩
    have := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) hr
    simp at this
  have had_memp : ad ∈ p := by
    simp only [p, imagePrime, Ideal.mem_comap, Ideal.mem_span_singleton, ad, Subalgebra.coe_val]
    exact ⟨X 0, by ring⟩
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
  ext x
  simp only [symbolicPower, Ideal.mem_comap, Ideal.mem_span_singleton]
  rw [IsLocalization.mem_map_algebraMap_iff p.primeCompl (Localization.AtPrime p)]
  constructor
  · rintro ⟨⟨⟨y, hy⟩, ⟨c, hc⟩⟩, heq⟩
    simp only at heq
    have hcx : c * x = y := hinj (by rw [map_mul, mul_comm]; exact heq)
    have hpn : p ^ n ≤ Ideal.comap R.val (Ideal.span {X 3 ^ n}) := by
      calc p ^ n
          ≤ (Ideal.comap R.val (Ideal.span {X 3})) ^ n := le_rfl
        _ ≤ Ideal.comap R.val (Ideal.span {X 3} ^ n) := by
            have : Ideal.map R.val (Ideal.comap R.val (Ideal.span {X 3}) ^ n) ≤
                Ideal.span {X 3} ^ n := by
              rw [Ideal.map_pow]
              exact pow_le_pow_left' Ideal.map_comap_le n
            exact Ideal.map_le_iff_le_comap.mp this
        _ = Ideal.comap R.val (Ideal.span {X 3 ^ n}) := by rw [Ideal.span_singleton_pow]
    have hdvd : (X 3 : MvPolynomial (Fin 4) k) ^ n ∣ c.val * x.val := by
      have hmem := hpn hy
      rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hmem
      simpa [← hcx] using hmem
    have hndvd : ¬ (X 3 : MvPolynomial (Fin 4) k) ∣ c.val := by
      intro h; exact hc (Ideal.mem_span_singleton.mpr h)
    exact prime_pow_dvd_of_dvd_mul (prime_X3) hndvd n x.val hdvd
  · rintro ⟨q, hq⟩
    have hmem_cq : (X 2 : MvPolynomial (Fin 4) k) ^ n * q ∈ R := by
      rw [mem_invariant_iff]
      intro m hm
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at hm1
      have he1 : Finsupp.single (3 : Fin 4) n = Finsupp.single 3 n := rfl
      have hm1_eq : Finsupp.single (2 : Fin 4) n = m1 := by
        by_contra h; simp [h] at hm1
      rw [← hm1_eq]
      have hxsup := mem_span_X3_pow_support n hq hm2
      have hbal := (mem_invariant_iff x.val).mp x.2 _ hxsup
      simp only [Finsupp.add_apply] at hbal ⊢
      have hs30 : (Finsupp.single (3 : Fin 4) n) 0 = 0 := by simp
      have hs31 : (Finsupp.single (3 : Fin 4) n) 1 = 0 := by simp
      have hs32 : (Finsupp.single (3 : Fin 4) n) 2 = 0 := by simp
      have hs33 : (Finsupp.single (3 : Fin 4) n) 3 = n := by simp
      have hs20 : (Finsupp.single (2 : Fin 4) n) 0 = 0 := by simp
      have hs21 : (Finsupp.single (2 : Fin 4) n) 1 = 0 := by simp
      have hs22 : (Finsupp.single (2 : Fin 4) n) 2 = n := by simp
      have hs23 : (Finsupp.single (2 : Fin 4) n) 3 = 0 := by simp
      omega
    let y : R := ad ^ n * ⟨X 2 ^ n * q, hmem_cq⟩
    have hy_mem : y ∈ p ^ n := Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow had_memp n)
    have hacn : ac ^ n ∈ p.primeCompl := p.primeCompl.pow_mem hac_notp n
    refine ⟨⟨⟨y, hy_mem⟩, ⟨ac ^ n, hacn⟩⟩, ?_⟩
    have hmul : ac ^ n * x = y := by
      apply Subtype.ext
      change (X 0 * X 2) ^ n * (invariantSubring k).val x = (X 0 * X 3) ^ n * (X 2 ^ n * q)
      rw [hq]; ring
    rw [mul_comm, ← map_mul]
    exact congrArg (algebraMap R (Localization.AtPrime p)) hmul

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_485589.main := by
  intro k _
  let R := invariantSubring k
  let g0 : R := ⟨X 0 * X 2, Algebra.subset_adjoin (by simp)⟩
  let g1 : R := ⟨X 0 * X 3, Algebra.subset_adjoin (by simp)⟩
  let g2 : R := ⟨X 1 * X 2, Algebra.subset_adjoin (by simp)⟩
  let g3 : R := ⟨X 1 * X 3, Algebra.subset_adjoin (by simp)⟩
  have h1 : ∀ f : MvPolynomial (Fin 4) k, f ∈ R ↔ ∀ m ∈ f.support, m 0 + m 1 = m 2 + m 3 :=
    mem_invariant_iff
  have h2 := quotient_equiv (k := k)
  have h3 : (imagePrime k).IsPrime := inferInstance
  have h4 : imagePrime k ≠ ⊥ := by
    intro hbot
    have hmem : g1 ∈ imagePrime k := by
      simp only [imagePrime, Ideal.mem_comap, Ideal.mem_span_singleton, g1, Subalgebra.coe_val]
      exact ⟨X 0, by ring⟩
    rw [hbot, Ideal.mem_bot] at hmem
    have hval := congrArg (fun r : R => MvPolynomial.eval ![1, 0, 0, 1] r.val) hmem
    simp [g1] at hval
  have h5 : imagePrime k = Ideal.span {g1, g3} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      rw [imagePrime, Ideal.mem_comap, Ideal.mem_span_singleton] at hx
      obtain ⟨q, hq⟩ := hx
      have hterm : ∀ m ∈ x.val.support,
          ∃ r : R, r.val = monomial m (x.val.coeff m) ∧ r ∈ Ideal.span {g1, g3} := by
        intro m hm
        have hbal := (mem_invariant_iff x.val).mp x.2 m hm
        have hm3 : 1 ≤ m 3 := by
          have hm' : m ∈ ((X 3 : MvPolynomial (Fin 4) k) * q).support := by
            change m ∈ ((invariantSubring k).val x).support at hm
            rwa [hq] at hm
          obtain ⟨m1, hm1, m2, _, hsum⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (X 3) q hm')
          rw [X, mem_support_iff, coeff_monomial] at hm1
          have he : Finsupp.single (3 : Fin 4) 1 = m1 := by by_contra h; simp [h] at hm1
          rw [← hsum, ← he]; simp
        have hex01 : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ 1 ≤ m i := by
          by_cases h : 1 ≤ m 0
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, by omega⟩
        obtain ⟨i, hi, hmi⟩ := hex01
        let m' : Fin 4 →₀ ℕ := m - Finsupp.single i 1 - Finsupp.single 3 1
        have hsplit : m' + (Finsupp.single i 1 + Finsupp.single 3 1) = m := by
          ext u; rcases hi with rfl | rfl <;> fin_cases u <;> simp [m'] <;> omega
        have hm'_mem : monomial m' (x.val.coeff m) ∈ R := by
          rw [mem_invariant_iff]
          intro u hu
          rw [mem_support_iff, coeff_monomial] at hu
          have he : m' = u := by by_contra h; simp [h] at hu
          rw [← he]
          rcases hi with rfl | rfl <;> simp [m'] <;> omega
        let r' : R := ⟨monomial m' (x.val.coeff m), hm'_mem⟩
        have hprod : (if i = 0 then g1 else g3) * r' =
            ⟨monomial m (x.val.coeff m), by
              rw [mem_invariant_iff]; intro u hu
              rw [mem_support_iff, coeff_monomial] at hu
              have he : m = u := by by_contra h; simp [h] at hu
              rw [← he]; exact hbal⟩ := by
          apply Subtype.ext
          rcases hi with rfl | rfl
          · change (X 0 * X 3) * monomial m' (x.val.coeff m) = monomial m (x.val.coeff m)
            rw [X, X, monomial_mul, monomial_mul, one_mul, one_mul, add_comm, hsplit]
          · change (X 1 * X 3) * monomial m' (x.val.coeff m) = monomial m (x.val.coeff m)
            rw [X, X, monomial_mul, monomial_mul, one_mul, one_mul, add_comm, hsplit]
        refine ⟨(if i = 0 then g1 else g3) * r', congrArg Subtype.val hprod, ?_⟩
        apply Ideal.mul_mem_right
        rcases hi with rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
      choose r hr_val hr_mem using fun m (hm : m ∈ x.val.support) => hterm m hm
      have hx_eq : x = ∑ m ∈ x.val.support.attach, r m.1 m.2 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        conv_lhs => rw [x.val.as_sum, ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun m _ => (hr_val m.1 m.2).symm
      rw [hx_eq]
      exact Ideal.sum_mem _ fun m _ => hr_mem m.1 m.2
    · rw [Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · change X 0 * X 3 ∈ Ideal.span {(X 3 : MvPolynomial (Fin 4) k)}
        exact Ideal.mem_span_singleton.mpr ⟨X 0, by ring⟩
      · change X 1 * X 3 ∈ Ideal.span {(X 3 : MvPolynomial (Fin 4) k)}
        exact Ideal.mem_span_singleton.mpr ⟨X 1, by ring⟩
  have h6 : originMaximal k = Ideal.span {g0, g1, g2, g3} := by
    refine le_antisymm ?_ ?_
    · intro x hx
      have h0 : coeff 0 x.val = 0 := by simpa [originMaximal, evalOrigin, constantCoeff_eq] using hx
      have hterm : ∀ m ∈ x.val.support,
          ∃ r : R, r.val = monomial m (x.val.coeff m) ∧ r ∈ Ideal.span {g0, g1, g2, g3} := by
        intro m hm
        have hne0 : m ≠ 0 := fun h => (mem_support_iff.mp hm) (h ▸ h0)
        have hbal := (mem_invariant_iff x.val).mp x.2 m hm
        have hpos : 1 ≤ m 0 + m 1 := by
          by_contra h
          have : m = 0 := by
            ext i; fin_cases i
            · change m 0 = 0; omega
            · change m 1 = 0; omega
            · change m 2 = 0; omega
            · change m 3 = 0; omega
          exact hne0 this
        have hex01 : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ 1 ≤ m i := by
          by_cases h : 1 ≤ m 0
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, by omega⟩
        have hex23 : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ 1 ≤ m j := by
          by_cases h : 1 ≤ m 2
          · exact ⟨2, Or.inl rfl, h⟩
          · exact ⟨3, Or.inr rfl, by omega⟩
        obtain ⟨i, hi, hmi⟩ := hex01
        obtain ⟨j, hj, hmj⟩ := hex23
        let m' : Fin 4 →₀ ℕ := m - Finsupp.single i 1 - Finsupp.single j 1
        have hsplit : m' + (Finsupp.single i 1 + Finsupp.single j 1) = m := by
          ext u; rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            fin_cases u <;> simp [m'] <;> omega
        have hm'_mem : monomial m' (x.val.coeff m) ∈ R := by
          rw [mem_invariant_iff]
          intro u hu
          rw [mem_support_iff, coeff_monomial] at hu
          have he : m' = u := by by_contra h; simp [h] at hu
          rw [← he]
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [m'] <;> omega
        let r' : R := ⟨monomial m' (x.val.coeff m), hm'_mem⟩
        let gij : R := ⟨X i * X j, Algebra.subset_adjoin (by
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp)⟩
        refine ⟨gij * r', ?_, Ideal.mul_mem_right _ _ (Ideal.subset_span (by
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [gij, g0, g1, g2, g3]))⟩
        change (X i * X j) * monomial m' (x.val.coeff m) = monomial m (x.val.coeff m)
        rw [X, X, monomial_mul, monomial_mul, one_mul, one_mul, add_comm, hsplit]
      choose r hr_val hr_mem using fun m (hm : m ∈ x.val.support) => hterm m hm
      have hx_eq : x = ∑ m ∈ x.val.support.attach, r m.1 m.2 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        conv_lhs => rw [x.val.as_sum, ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun m _ => (hr_val m.1 m.2).symm
      rw [hx_eq]
      exact Ideal.sum_mem _ fun m _ => hr_mem m.1 m.2
    · rw [Ideal.span_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp [originMaximal, evalOrigin, g0, g1, g2, g3]
  have h7 : imagePrime k ≤ originMaximal k := by
    rw [h5, h6]
    exact Ideal.span_mono (by intro x hx; simp at hx ⊢; tauto)
  have h8 : ∀ n : ℕ, 1 ≤ n →
      ¬ (Ideal.map (algebraMap R (Localization.AtPrime (originMaximal k)))
          (symbolicPower k n)).IsPrincipal := by
    intro n hn hprinc
    obtain ⟨gen, hgen⟩ := hprinc.principal
    let mMax := originMaximal k
    let Rm := Localization.AtPrime mMax
    have hinj : Function.Injective (algebraMap R Rm) :=
      IsLocalization.injective Rm mMax.primeCompl_le_nonZeroDivisors
    have hgen_mem : gen ∈ Ideal.map (algebraMap R Rm) (symbolicPower k n) := by
      rw [hgen]; exact Submodule.subset_span rfl
    rw [IsLocalization.mem_map_algebraMap_iff mMax.primeCompl Rm] at hgen_mem
    obtain ⟨⟨⟨f, hf_sym⟩, ⟨g, hg_notm⟩⟩, hgen_eq⟩ := hgen_mem
    dsimp only at hgen_eq
    have hf_dvd : (X 3 : MvPolynomial (Fin 4) k) ^ n ∣ f.val := by
      rw [symbolicPower_eq n, Ideal.mem_comap, Ideal.mem_span_singleton] at hf_sym
      exact hf_sym
    obtain ⟨q, hq⟩ := hf_dvd
    have hq_const : constantCoeff q = 0 := by
      by_contra hcne
      have h0sup : (0 : Fin 4 →₀ ℕ) ∈ q.support := by
        rw [mem_support_iff, ← constantCoeff_eq]; exact hcne
      have hsup := mem_span_X3_pow_support n hq h0sup
      have hbal := (mem_invariant_iff f.val).mp f.2 _ hsup
      simp at hbal
      omega
    have hmul_mem : ∀ (u : R), u ∈ symbolicPower k n →
        ∃ (t : R) (h : R), t ∉ mMax ∧ t.val * g.val * u.val = f.val * h.val := by
      intro u hu
      have hum : algebraMap R Rm u ∈ Ideal.span {gen} := by
        change algebraMap R Rm u ∈ Submodule.span Rm {gen}
        rw [← hgen]; exact Ideal.mem_map_of_mem _ hu
      rw [Ideal.mem_span_singleton] at hum
      obtain ⟨w, hw⟩ := hum
      obtain ⟨⟨h, ⟨t, ht⟩⟩, hweq⟩ := IsLocalization.surj mMax.primeCompl w
      dsimp only at hweq
      refine ⟨t, h, ht, ?_⟩
      have hrel : algebraMap R Rm (t * g * u) = algebraMap R Rm (f * h) := by
        rw [map_mul, map_mul, map_mul, hw, ← hgen_eq, ← hweq]
        ring
      exact congrArg Subtype.val (hinj hrel)
    have hg1n : g1 ^ n ∈ symbolicPower k n := by
      rw [symbolicPower_eq n, Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨X 0 ^ n, by simp [g1]; ring⟩
    have hg3n : g3 ^ n ∈ symbolicPower k n := by
      rw [symbolicPower_eq n, Ideal.mem_comap, Ideal.mem_span_singleton]
      exact ⟨X 1 ^ n, by simp [g3]; ring⟩
    obtain ⟨t1, h1', ht1, heq1⟩ := hmul_mem (g1 ^ n) hg1n
    obtain ⟨t2, h2', ht2, heq2⟩ := hmul_mem (g3 ^ n) hg3n
    have hX3_ne : (X 3 : MvPolynomial (Fin 4) k) ^ n ≠ 0 :=
      pow_ne_zero n (MvPolynomial.X_ne_zero 3)
    have hcanc1 : t1.val * g.val * X 0 ^ n = q * h1'.val := by
      apply mul_left_cancel₀ hX3_ne
      calc X 3 ^ n * (t1.val * g.val * X 0 ^ n)
          = t1.val * g.val * (g1 ^ n).val := by simp [g1]; ring
        _ = f.val * h1'.val := heq1
        _ = X 3 ^ n * (q * h1'.val) := by rw [hq]; ring
    have hcanc2 : t2.val * g.val * X 1 ^ n = q * h2'.val := by
      apply mul_left_cancel₀ hX3_ne
      calc X 3 ^ n * (t2.val * g.val * X 1 ^ n)
          = t2.val * g.val * (g3 ^ n).val := by simp [g3]; ring
        _ = f.val * h2'.val := heq2
        _ = X 3 ^ n * (q * h2'.val) := by rw [hq]; ring
    let evV : Fin 4 → MvPolynomial (Fin 2) k
      | 0 => X 0 | 1 => X 1 | 2 => 0 | 3 => 0
    let ev : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k := MvPolynomial.aeval evV
    have hev_R : ∀ r : R, ev r.val = C (constantCoeff r.val) := by
      intro r
      conv_lhs => rw [r.val.as_sum, map_sum]
      rw [constantCoeff_eq]
      have hkill : ∀ m ∈ r.val.support, m ≠ 0 → ev (monomial m (coeff m r.val)) = 0 := by
        intro m hm hne
        have hbal := (mem_invariant_iff r.val).mp r.2 m hm
        have h23 : 1 ≤ m 2 + m 3 := by
          by_contra h
          exact hne (by
            ext i; fin_cases i
            · change m 0 = 0; omega
            · change m 1 = 0; omega
            · change m 2 = 0; omega
            · change m 3 = 0; omega)
        rw [aeval_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (by simp)]
        simp only [Fin.prod_univ_four, evV]
        by_cases hm2 : m 2 = 0
        · have hm3 : m 3 ≠ 0 := by omega
          simp [zero_pow hm3]
        · simp [zero_pow hm2]
      by_cases h0 : (0 : Fin 4 →₀ ℕ) ∈ r.val.support
      · rw [Finset.sum_eq_single 0 (fun m hm hne => hkill m hm hne) (fun hnot => absurd h0 hnot)]
        rw [aeval_monomial]; simp [algebraMap_eq]
      · rw [Finset.sum_eq_zero (fun m hm => hkill m hm (fun h => h0 (h ▸ hm)))]
        rw [MvPolynomial.notMem_support_iff.mp h0, map_zero]
    have hc_g : constantCoeff g.val ≠ 0 := hg_notm
    have hc_t1 : constantCoeff t1.val ≠ 0 := ht1
    have hc_t2 : constantCoeff t2.val ≠ 0 := ht2
    have h1_ev : C (constantCoeff t1.val * constantCoeff g.val) * X 0 ^ n =
        ev q * ev h1'.val := by
      have h := congrArg ev hcanc1
      rw [map_mul, map_mul, map_pow, map_mul, hev_R t1, hev_R g] at h
      have hX0 : ev (X 0) = X 0 := by change MvPolynomial.aeval evV (X 0) = X 0; rw [aeval_X]
      rw [hX0, ← map_mul] at h
      exact h
    have h2_ev : C (constantCoeff t2.val * constantCoeff g.val) * X 1 ^ n =
        ev q * ev h2'.val := by
      have h := congrArg ev hcanc2
      rw [map_mul, map_mul, map_pow, map_mul, hev_R t2, hev_R g] at h
      have hX1 : ev (X 1) = X 1 := by change MvPolynomial.aeval evV (X 1) = X 1; rw [aeval_X]
      rw [hX1, ← map_mul] at h
      exact h
    have hlhs1_ne : C (constantCoeff t1.val * constantCoeff g.val) *
        (X 0 : MvPolynomial (Fin 2) k) ^ n ≠ 0 :=
      mul_ne_zero (by rw [Ne, C_eq_zero]; exact mul_ne_zero hc_t1 hc_g)
        (pow_ne_zero n (MvPolynomial.X_ne_zero 0))
    have hlhs2_ne : C (constantCoeff t2.val * constantCoeff g.val) *
        (X 1 : MvPolynomial (Fin 2) k) ^ n ≠ 0 :=
      mul_ne_zero (by rw [Ne, C_eq_zero]; exact mul_ne_zero hc_t2 hc_g)
        (pow_ne_zero n (MvPolynomial.X_ne_zero 1))
    have hq_ne : ev q ≠ 0 := left_ne_zero_of_mul (h1_ev ▸ hlhs1_ne)
    have hh1_ne : ev h1'.val ≠ 0 := right_ne_zero_of_mul (h1_ev ▸ hlhs1_ne)
    have hh2_ne : ev h2'.val ≠ 0 := right_ne_zero_of_mul (h2_ev ▸ hlhs2_ne)
    have hdeg_C_X_pow : ∀ (c : k) (i j : Fin 2), i ≠ j →
        degreeOf i (C c * (X j : MvPolynomial (Fin 2) k) ^ n) = 0 := by
      intro c i j hij
      rw [X_pow_eq_monomial, C_mul_monomial, mul_one, degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le ?_)
      intro u hu
      rw [mem_support_iff, coeff_monomial] at hu
      split_ifs at hu with he
      · rw [← he, Finsupp.single_eq_of_ne hij]
      · exact absurd rfl hu
    have hdeg1 : degreeOf 1 (ev q) = 0 := by
      have hmul_deg := congrArg (degreeOf (1 : Fin 2)) h1_ev
      rw [degreeOf_mul_eq hq_ne hh1_ne, hdeg_C_X_pow _ 1 0 (by decide)] at hmul_deg
      omega
    have hdeg0 : degreeOf 0 (ev q) = 0 := by
      have hmul_deg := congrArg (degreeOf (0 : Fin 2)) h2_ev
      rw [degreeOf_mul_eq hq_ne hh2_ne, hdeg_C_X_pow _ 0 1 (by decide)] at hmul_deg
      omega
    have hevq_const : ev q = C (constantCoeff (ev q)) := by
      ext m
      by_cases hm : m = 0
      · subst hm; rw [constantCoeff_eq, coeff_C, if_pos rfl]
      · rw [coeff_C, if_neg (Ne.symm hm)]
        by_contra hcoeff
        have hsup : m ∈ (ev q).support := mem_support_iff.mpr hcoeff
        have hm0 : m 0 ≤ degreeOf 0 (ev q) := MvPolynomial.le_degreeOf_of_mem_support 0 hsup
        have hm1 : m 1 ≤ degreeOf 1 (ev q) := MvPolynomial.le_degreeOf_of_mem_support 1 hsup
        apply hm
        ext i; fin_cases i
        · change m 0 = 0; omega
        · change m 1 = 0; omega
    have hconst_evq : constantCoeff (ev q) = constantCoeff q := by
      change (constantCoeff.comp ev.toRingHom) q = constantCoeff q
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ev, evV]
      · intro i; fin_cases i <;> simp [ev, evV]
    rw [hevq_const, hconst_evq, hq_const, map_zero] at hq_ne
    exact hq_ne rfl
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
