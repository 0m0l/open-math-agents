import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1

-- Reduction Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R2 of step Erdos1057.erdos_1057.variants.agp_infinite.R1.H2
-- Credit: @ennui2342

/-! The prime-production step of Alford–Granville–Pomerance for infinitely many Carmichael numbers,
with Siegel–Walfisz in place of their Theorem 2.1.

Take `Q` = the primes `q ∈ (z/2, z]` with `q − 1` free of prime factors above `z^α` (`H2`), `L = ∏ Q`,
`u = ⌊z^β⌋` with `α < β < (1+α)/2`, `D` = the products of `u`-element subsets of `Q` (proper divisors of `L`,
each `≤ z^u`), and `X` with `log X ≥ z^{u/A}`, so that every `d ∈ D` is at most `(log (dX))^A`. By `H1`
(Siegel–Walfisz), `#{k ≤ X : dk + 1 prime} ≥ X/(2 log(dX))` for each `d ∈ D`; by `H3` (Brun–Titchmarsh) the
`k` sharing a prime with `L` contribute at most a fraction `O(1/log z)` of this. Pigeonholing over `k ≤ X`
gives one `k` coprime to `L` with at least `|D|/(3 log(z^u X))` primes `p = dk + 1`, and
`log |D| ≥ u log(|Q|/u) ≥ z^β ((1+α)/2 − β) log z` beats
`log (λ(L)(1 + log(φ(L)/λ(L))) · 3 log(z^u X)) ≤ z^α log z + O(log z) + (u/A) log z` for `A` large, since
`λ(L) ∣ lcm_{q ∈ Q}(q − 1) ≤ ∏_{ℓ ≤ z^α} ℓ^{⌊log z / log ℓ⌋} ≤ z^{z^α}`.

* `H1` Siegel–Walfisz for the class `1`, as a lower bound for prime counts with moduli `d ≤ (log x)^A`.
* `H2` primes with smooth shifted primes (Erdős): for some `α < 1`, at least `z^{(1+α)/2}` primes `q ∈ (z/2, z]`
  have every prime factor of `q − 1` at most `z^α`.
* `H3` Brun–Titchmarsh in counting form. -/

open scoped Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R2

open Finset

/-- Siegel–Walfisz, lower bound for the class `1`: for fixed `A`, every modulus `d ≤ (log x)^A` has
at least `x/(2 φ(d) log x)` primes `p ≤ x`, `p ≡ 1 (mod d)`, once `x` is large. -/
def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log x ^ A →
    x / (2 * (Nat.totient d : ℝ) * Real.log x) ≤
      (((Iic ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD d])).card : ℝ)

/-- Many primes `q ∈ (z/2, z]` with `q − 1` free of prime factors above `z^α`, for some `α < 1`. -/
def H2 : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ z₀ : ℝ, ∀ z : ℝ, z₀ ≤ z →
    z ^ ((1 + α) / 2) ≤ (((Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧ z / 2 < q ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q - 1 → (ℓ : ℝ) ≤ z ^ α)).card : ℝ)

/-- Brun–Titchmarsh: `π(x; q, b) ≤ (2 + ε) x / (φ(q) log(x/q))` for `x ≥ q^u`, `u > 1` fixed. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ u : ℝ, 1 < u → ∃ q₀ : ℕ, ∀ q b : ℕ, q₀ ≤ q → b.Coprime q → ∀ x : ℝ,
    (q : ℝ) ^ u ≤ x →
    (((Iic ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) ≤
      (2 + ε) * x / ((Nat.totient q : ℝ) * Real.log (x / q))

lemma exponent_dvd_of_prod_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {m : ℕ}
    (hm : ∀ q ∈ Q, q - 1 ∣ m) : Monoid.exponent (ZMod (∏ q ∈ Q, q))ˣ ∣ m := by
  have hL0 : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hQ q hq).ne_zero)
  have : NeZero (∏ q ∈ Q, q) := ⟨hL0⟩
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro g
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  set a : ZMod (∏ q ∈ Q, q) := ((g : (ZMod (∏ q ∈ Q, q))ˣ) : ZMod (∏ q ∈ Q, q)) with ha
  have key : ∀ q ∈ Q, (q : ℤ) ∣ (a.val : ℤ) ^ m - 1 := by
    intro q hq
    have hqp := hQ q hq
    have := Fact.mk hqp
    have hcop : Nat.Coprime a.val q :=
      (ZMod.val_coe_unit_coprime g).coprime_dvd_right (Finset.dvd_prod_of_mem _ hq)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hne : ((a.val : ℕ) : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact hqp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop.symm h)
    obtain ⟨c, hc⟩ := hm q hq
    rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow, sub_self]
  have hdvd : ((∏ q ∈ Q, q : ℕ) : ℤ) ∣ (a.val : ℤ) ^ m - 1 := by
    push_cast
    apply Finset.prod_dvd_of_coprime
    · intro q hq q' hq' hne
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hQ q hq) (hQ q' hq')).mpr hne)
    · exact key
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at this
  rw [ZMod.natCast_zmod_val] at this
  exact sub_eq_zero.mp this

lemma dvd_factorial_pow {n w Z : ℕ} (hn : n ≠ 0) (hnZ : n ≤ Z)
    (hs : ∀ ℓ, ℓ.Prime → ℓ ∣ n → ℓ ≤ w) : n ∣ (w.factorial) ^ (Nat.log 2 Z) := by
  rw [← Nat.factorization_le_iff_dvd hn (pow_ne_zero _ (Nat.factorial_ne_zero w)), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases hpn : p ∣ n
    · have h1 : n.factorization p ≤ Nat.log 2 Z := by
        apply Nat.le_log_of_pow_le (by norm_num)
        calc 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp.two_le _
          _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)
          _ ≤ Z := hnZ
      have h2 : 0 < (w.factorial).factorization p :=
        hp.factorization_pos_of_dvd (Nat.factorial_ne_zero w) (Nat.dvd_factorial hp.pos (hs p hp hpn))
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      nlinarith
    · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]; exact Nat.zero_le _

lemma count_K (d X : ℕ) (hd : 1 ≤ d) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    ((Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])).card ≤
      ((Icc 1 X).filter (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d * k + 1).Prime)).card +
      ∑ q ∈ Q, ((Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q])).card := by
  set K := (Icc 1 X).filter (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d * k + 1).Prime)
  set B := Q.biUnion (fun q => (Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q]))
  calc _ ≤ (K.image (fun k => d * k + 1) ∪ B).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_Iic] at hp
        obtain ⟨hpX, hpp, hp1⟩ := hp
        have hdvd : d ∣ p - 1 := (Nat.modEq_iff_dvd' hpp.one_le).mp hp1.symm
        obtain ⟨k, hk⟩ := hdvd
        have hp2 := hpp.two_le
        by_cases hB : p ∈ B
        · exact mem_union_right _ hB
        · apply mem_union_left
          rw [mem_image]
          refine ⟨k, ?_, by omega⟩
          simp only [K, mem_filter, mem_Icc]
          have hk0 : k ≠ 0 := by rintro rfl; omega
          have hdk : d * k ≤ d * X := by omega
          refine ⟨⟨Nat.pos_of_ne_zero hk0, Nat.le_of_mul_le_mul_left hdk hd⟩, ?_, by
            rw [show d * k + 1 = p by omega]; exact hpp⟩
          apply Nat.Coprime.prod_right
          intro q hq
          refine ((Nat.Prime.coprime_iff_not_dvd (hQ q hq)).mpr ?_).symm
          intro hqk
          apply hB
          simp only [B, mem_biUnion, mem_filter, mem_Iic]
          refine ⟨q, hq, hpX, hpp, ?_⟩
          exact ((Nat.modEq_iff_dvd' hpp.one_le).mpr (hk ▸ mul_dvd_mul_left d hqk)).symm
    _ ≤ (K.image (fun k => d * k + 1)).card + B.card := card_union_le _ _
    _ ≤ K.card + ∑ q ∈ Q, ((Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q])).card :=
        add_le_add card_image_le card_biUnion_le

lemma pigeon (D : Finset ℕ) (X : ℕ) (hX : 1 ≤ X) (P : ℕ → ℕ → Prop) (c : ℝ)
    (h : ∀ d ∈ D, c ≤ (((Icc 1 X).filter (fun k => P d k)).card : ℝ)) :
    ∃ k ∈ Icc 1 X, ∃ D' ⊆ D, (∀ d ∈ D', P d k) ∧ (D.card : ℝ) * c / X ≤ (D'.card : ℝ) := by
  have hsum : (D.card : ℝ) * c ≤ ∑ k ∈ Icc 1 X, ((D.filter (fun d => P d k)).card : ℝ) := by
    simp only [Finset.natCast_card_filter]
    rw [Finset.sum_comm]
    calc (D.card : ℝ) * c = ∑ d ∈ D, c := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun d hd => (h d hd).trans_eq (Finset.natCast_card_filter _ _))
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hle : ∑ k ∈ Icc 1 X, (D.card : ℝ) * c / X ≤
      ∑ k ∈ Icc 1 X, ((D.filter (fun d => P d k)).card : ℝ) := by
    calc ∑ k ∈ Icc 1 X, (D.card : ℝ) * c / X = D.card * c := by
          simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
          push_cast
          field_simp
      _ ≤ _ := hsum
  obtain ⟨k, hk, hk'⟩ := Finset.exists_le_of_sum_le ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hX⟩⟩ hle
  exact ⟨k, hk, D.filter (fun d => P d k), filter_subset _ _, fun d hd => (mem_filter.mp hd).2, hk'⟩

lemma build_T (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (u : ℕ) (hu : u < Q.card) (k : ℕ)
    (hk : 1 ≤ k) (hkL : Nat.Coprime k (∏ q ∈ Q, q))
    (D' : Finset ℕ) (hD' : D' ⊆ (Q.powersetCard u).image (fun S => ∏ q ∈ S, q))
    (hbig : ∀ d ∈ D', ∀ q ∈ Q, q ≤ d) (hpr : ∀ d ∈ D', (d * k + 1).Prime) :
    ∀ p ∈ D'.image (fun d => d * k + 1), p.Prime ∧ ¬ p ∣ k * (∏ q ∈ Q, q) ∧ k ∣ p - 1 ∧
      (p - 1) ∣ k * (∏ q ∈ Q, q) ∧ ¬ (∏ q ∈ Q, q) ∣ p - 1 := by
  intro p hp
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
  obtain ⟨S, hS, rfl⟩ := mem_image.mp (hD' hd)
  rw [mem_powersetCard] at hS
  have hpp := hpr _ hd
  have hsub : (∏ q ∈ S, q) * k + 1 - 1 = (∏ q ∈ S, q) * k := by omega
  rw [hsub]
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q1, hq1⟩ := hQne
  have hdq := hbig _ hd q1 hq1
  have hq12 := (hQ q1 hq1).two_le
  refine ⟨hpp, ?_, Dvd.intro_left _ rfl, ?_, ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul hpp).mp h with h | h
    · have := Nat.le_of_dvd (by omega) h
      nlinarith
    · have hmem := OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.mem_of_prime_dvd_prod hQ hpp h
      have := hbig _ hd _ hmem
      nlinarith
  · rw [mul_comm]
    exact mul_dvd_mul_left k (Finset.prod_dvd_prod_of_subset _ _ _ hS.1)
  · intro h
    have h2 : (∏ q ∈ Q, q) ∣ ∏ q ∈ S, q :=
      Nat.Coprime.dvd_of_dvd_mul_right hkL.symm h
    have heq : ∏ q ∈ S, q = ∏ q ∈ Q, q :=
      Nat.dvd_antisymm (Finset.prod_dvd_prod_of_subset _ _ _ hS.1) h2
    have := congrArg Nat.primeFactors heq
    rw [Nat.primeFactors_prod (fun q hq => hQ q (hS.1 hq)), Nat.primeFactors_prod hQ] at this
    rw [this] at hS
    omega


lemma final_ineq (L : ℕ) (hL : 0 < L) (E : ℕ) (hE : Monoid.exponent (ZMod L)ˣ ∣ E) (hEpos : 0 < E)
    (B : ℝ) (hLB : Real.log L ≤ B) :
    (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log ((Nat.card (ZMod L)ˣ : ℝ) /
      (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤ E * (1 + B) := by
  have : NeZero L := ⟨hL.ne'⟩
  have he0 : Monoid.exponent (ZMod L)ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have heE : Monoid.exponent (ZMod L)ˣ ≤ E := Nat.le_of_dvd hEpos hE
  have hcard : Nat.card (ZMod L)ˣ = L.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hc1 : 0 < L.totient := Nat.totient_pos.mpr hL
  have hcL : L.totient ≤ L := Nat.totient_le L
  have he1 : (1:ℝ) ≤ (Monoid.exponent (ZMod L)ˣ : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr he0
  have hlog : Real.log ((L.totient:ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)) ≤ B := by
    calc Real.log ((L.totient:ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ)) ≤ Real.log L := by
          apply Real.log_le_log (by positivity)
          calc (L.totient:ℝ) / (Monoid.exponent (ZMod L)ˣ : ℝ) ≤ L.totient :=
                div_le_self (by positivity) he1
            _ ≤ L := by exact_mod_cast hcL
      _ ≤ B := hLB
  have hB : 0 ≤ B := le_trans (Real.log_nonneg (by exact_mod_cast hL)) hLB
  rw [hcard]
  calc (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + Real.log ((L.totient:ℝ) /
        (Monoid.exponent (ZMod L)ˣ : ℝ))) ≤ (Monoid.exponent (ZMod L)ˣ : ℝ) * (1 + B) := by
        gcongr
    _ ≤ E * (1 + B) := mul_le_mul_of_nonneg_right (by exact_mod_cast heE) (by linarith)

lemma factorial_pow_le_exp (w K : ℕ) (hw : 1 ≤ w) :
    (((w.factorial) ^ K : ℕ) : ℝ) ≤ Real.exp (K * (w * Real.log w)) := by
  have hw0 : (0:ℝ) < w := by exact_mod_cast hw
  push_cast
  calc ((w.factorial : ℕ) : ℝ) ^ K ≤ ((w : ℝ) ^ w) ^ K := by
        gcongr
        exact_mod_cast Nat.factorial_le_pow w
    _ = Real.exp (K * (w * Real.log w)) := by
        rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hw0]

lemma choose_lower (W : ℝ) (u N : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) (hW0 : 0 ≤ W)
    (h : W * u + u ≤ (N : ℝ) + 1) : W ^ u ≤ (N.choose u : ℝ) := by
  have hpc := Nat.pow_le_choose (α := ℝ) u N
  have hcast : (((N + 1 - u : ℕ)) : ℝ) = N + 1 - u := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hpc
  have hu0 : (0:ℝ) < u := by exact_mod_cast hu
  have hfac : (u.factorial : ℝ) ≤ (u : ℝ) ^ u := by exact_mod_cast Nat.factorial_le_pow u
  have hfac0 : (0:ℝ) < u.factorial := by exact_mod_cast Nat.factorial_pos u
  have hWu : (W * u) ^ u ≤ ((N : ℝ) + 1 - u) ^ u :=
    pow_le_pow_left₀ (by positivity) (by linarith) u
  refine le_trans ?_ hpc
  rw [le_div_iff₀ hfac0]
  calc W ^ u * (u.factorial : ℝ) ≤ W ^ u * (u : ℝ) ^ u := by gcongr
    _ = (W * u) ^ u := by rw [mul_pow]
    _ ≤ _ := hWu

lemma big_t (A ℓ : ℝ) (u : ℕ) (hA : 0 < A) (hℓ : 4 * A ^ 2 ≤ ℓ) (hu2 : 2 ≤ u) :
    ((u : ℝ) + 2) * ℓ ≤ Real.exp (ℓ * ((u : ℝ) / A)) := by
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hy0 : 0 ≤ ℓ * ((u : ℝ) / A) := by positivity
  refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hy0)
  have hsq : (ℓ * ((u : ℝ) / A)) ^ 2 / 2 = ℓ ^ 2 * (u : ℝ) ^ 2 / (2 * A ^ 2) := by
    field_simp
  have hu2r : (2:ℝ) ≤ u := by exact_mod_cast hu2
  have key : ((u : ℝ) + 2) * ℓ ≤ ℓ ^ 2 * (u : ℝ) ^ 2 / (2 * A ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h5 : ((u:ℝ) + 2) ≤ 2 * (u:ℝ) ^ 2 := by nlinarith
    calc ((u : ℝ) + 2) * ℓ * (2 * A ^ 2) ≤ (2 * (u:ℝ) ^ 2) * ℓ * (2 * A ^ 2) := by
          gcongr
      _ = (u:ℝ) ^ 2 * ℓ * (4 * A ^ 2) := by ring
      _ ≤ (u:ℝ) ^ 2 * ℓ * ℓ := by gcongr
      _ = ℓ ^ 2 * (u : ℝ) ^ 2 := by ring
  have h0 : 0 ≤ 1 + ℓ * ((u : ℝ) / A) := by linarith
  linarith

lemma final_numeric (s A W Z' ℓ P E : ℝ) (u N : ℕ) (hs0 : 0 < s) (hAdef : A = 16 / s)
    (hW : 32 * (16 / s + 5) / s ≤ W) (hW1 : 1 ≤ W) (hZ1 : 1 ≤ Z') (hℓ1 : 1 ≤ ℓ)
    (hℓW : ℓ ≤ 8 * W / s) (hu_half : Z' * W ^ 2 ≤ 2 * u) (_hE0 : 0 ≤ E)
    (hEb : E ≤ Real.exp (2 * Z' * ℓ ^ 2))
    (hNl : 1 + (N : ℝ) * ℓ ≤ Real.exp (2 * ℓ)) (hNl0 : 0 ≤ 1 + (N : ℝ) * ℓ)
    (hPt : P ≤ 2 * Real.exp (ℓ * ((u : ℝ) / A))) (hP0 : 0 ≤ P)
    (hchoose : Real.exp ((u : ℝ) * (ℓ * (s / 8))) ≤ (N.choose u : ℝ)) :
    E * (1 + N * ℓ) * (8 * P) ≤ (N.choose u : ℝ) := by
  have hAu : ℓ * ((u : ℝ) / A) = (u : ℝ) * ℓ * s / 16 := by
    rw [hAdef]; field_simp
  have hexpo : 2 * Z' * ℓ ^ 2 + 2 * ℓ + 3 + ℓ * ((u : ℝ) / A) ≤ (u : ℝ) * (ℓ * (s / 8)) := by
    rw [hAu]
    have h1 : 16 / s + 5 ≤ s * W / 32 := by
      have h32 : 32 * (16 / s + 5) ≤ W * s := (div_le_iff₀ hs0).mp hW
      linarith
    have hWs : 16 * W / s + 5 ≤ s * W ^ 2 / 32 := by
      have e1 : s * W ^ 2 / 32 = (s * W / 32) * W := by ring
      have e2 : 16 * W / s = 16 / s * W := by ring
      rw [e1, e2]
      have : (16 / s + 5) * W ≤ (s * W / 32) * W := mul_le_mul_of_nonneg_right h1 (by linarith)
      have e3 : (16 / s + 5) * W = 16 / s * W + 5 * W := by ring
      linarith
    have hZl : ℓ ≤ Z' * ℓ := le_mul_of_one_le_left (by linarith) hZ1
    have hstep1 : 2 * Z' * ℓ ^ 2 + 2 * ℓ + 3 ≤ Z' * ℓ * (2 * ℓ + 5) := by
      have e : Z' * ℓ * (2 * ℓ + 5) = 2 * Z' * ℓ ^ 2 + 5 * (Z' * ℓ) := by ring
      linarith
    have hstep2 : Z' * ℓ * (2 * ℓ + 5) ≤ Z' * ℓ * (s * W ^ 2 / 32) := by
      have : 2 * ℓ + 5 ≤ s * W ^ 2 / 32 := by
        have : 2 * (8 * W / s) = 16 * W / s := by ring
        linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hstep3 : Z' * ℓ * (s * W ^ 2 / 32) ≤ (u : ℝ) * ℓ * s / 16 := by
      have e1 : Z' * ℓ * (s * W ^ 2 / 32) = (Z' * W ^ 2) * (ℓ * s / 32) := by ring
      have e2 : (u : ℝ) * ℓ * s / 16 = (2 * u) * (ℓ * s / 32) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hu_half (by positivity)
    have e4 : (u : ℝ) * (ℓ * (s / 8)) = (u : ℝ) * ℓ * s / 16 + (u : ℝ) * ℓ * s / 16 := by ring
    linarith
  have h16 : (16:ℝ) ≤ Real.exp 3 := by
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [h2]
    calc (16:ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have hc1 : E * (1 + N * ℓ) ≤ Real.exp (2 * Z' * ℓ ^ 2) * Real.exp (2 * ℓ) :=
    mul_le_mul hEb hNl hNl0 (Real.exp_pos _).le
  have hc2 : 8 * P ≤ 8 * (2 * Real.exp (ℓ * ((u : ℝ) / A))) := by linarith
  calc E * (1 + N * ℓ) * (8 * P)
      ≤ (Real.exp (2 * Z' * ℓ ^ 2) * Real.exp (2 * ℓ)) * (8 * (2 * Real.exp (ℓ * ((u : ℝ) / A)))) :=
        mul_le_mul hc1 hc2 (by positivity) (by positivity)
    _ = 16 * (Real.exp (2 * Z' * ℓ ^ 2) * Real.exp (2 * ℓ) * Real.exp (ℓ * ((u : ℝ) / A))) := by ring
    _ ≤ Real.exp 3 * (Real.exp (2 * Z' * ℓ ^ 2) * Real.exp (2 * ℓ) * Real.exp (ℓ * ((u : ℝ) / A))) :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
    _ = Real.exp (2 * Z' * ℓ ^ 2 + 2 * ℓ + 3 + ℓ * ((u : ℝ) / A)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((u : ℝ) * (ℓ * (s / 8))) := Real.exp_le_exp.mpr hexpo
    _ ≤ (N.choose u : ℝ) := hchoose

lemma per_d_count (A x₀ z t : ℝ) (q₀ d X u : ℕ) (Q : Finset ℕ) (hQp : ∀ q ∈ Q, q.Prime)
    (hx₀ : ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log x ^ A →
      x / (2 * (Nat.totient d : ℝ) * Real.log x) ≤
      (((Iic ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD d])).card : ℝ))
    (hq₀ : ∀ q b : ℕ, q₀ ≤ q → b.Coprime q → ∀ x : ℝ, (q : ℝ) ^ (2:ℝ) ≤ x →
      (((Iic ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ b [MOD q])).card : ℝ) ≤
      (2 + 1) * x / ((Nat.totient q : ℝ) * Real.log (x / q)))
    (hA : 0 < A) (hd1 : 1 ≤ d) (hz1 : 1 ≤ z)
    (hdz : (d : ℝ) ≤ z ^ u) (hzuX : z ^ (u + 2) ≤ X) (hx₀X : x₀ ≤ X) (ht0 : 0 ≤ t)
    (htA : t ^ A = z ^ u) (hlogX : t ≤ Real.log X) (hP0 : 0 < Real.log X)
    (hQz : ∀ q ∈ Q, (q : ℝ) ≤ z ∧ (q₀ : ℝ) < q)
    (hsumq : ∑ q ∈ Q, 1 / (q.totient : ℝ) ≤ 1 / 48) :
    (X : ℝ) / (8 * Real.log X) ≤
      (((Icc 1 X).filter (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d * k + 1).Prime)).card : ℝ) := by
  set P := Real.log X with hP
  have hXpos : (0:ℝ) < X := by
    by_contra h
    push Not at h
    have : (X:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg X)
    rw [hP, this, Real.log_zero] at hP0
    exact lt_irrefl _ hP0
  have hz0 : 0 < z := by linarith
  have hzX : z ^ u ≤ X := le_trans (pow_le_pow_right₀ hz1 (by omega)) hzuX
  have hdX : (d : ℝ) ≤ X := le_trans hdz hzX
  have hd1r : (1:ℝ) ≤ d := by exact_mod_cast hd1
  set x : ℝ := ((d * X : ℕ) : ℝ) with hx
  have hxeq : x = d * X := by rw [hx]; push_cast; ring
  have hXx : (X : ℝ) ≤ x := by
    rw [hxeq]; exact le_mul_of_one_le_left hXpos.le hd1r
  have hxpos : 0 < x := by linarith
  have hlogx_ge : P ≤ Real.log x := Real.log_le_log hXpos hXx
  have hlogx_le : Real.log x ≤ 2 * P := by
    have : x ≤ (X : ℝ) ^ 2 := by
      rw [hxeq, sq]; exact mul_le_mul_of_nonneg_right hdX hXpos.le
    calc Real.log x ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log hxpos this
      _ = 2 * P := by rw [Real.log_pow]; push_cast; ring
  have hdA : (d : ℝ) ≤ Real.log x ^ A := by
    calc (d : ℝ) ≤ z ^ u := hdz
      _ = t ^ A := htA.symm
      _ ≤ Real.log x ^ A := Real.rpow_le_rpow ht0 (by linarith) hA.le
  have hG := hx₀ x (by linarith) d hd1 hdA
  rw [hx, Nat.floor_natCast] at hG
  rw [← hx] at hG
  have hphid : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
  have hphid_le : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  set c' : ℝ := x / ((d.totient : ℝ) * P) with hc'
  have hc'0 : 0 < c' := by positivity
  have hGc : c' / 4 ≤ (((Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])).card : ℝ) := by
    refine le_trans ?_ hG
    have e : c' / 4 = x / (2 * (d.totient : ℝ) * (2 * P)) := by rw [hc']; field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_left hxpos.le (mul_pos (by positivity) (by linarith))
    exact mul_le_mul_of_nonneg_left hlogx_le (by positivity)
  have hBq : ∀ q ∈ Q, (((Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q])).card : ℝ)
      ≤ 6 * c' * (1 / (q.totient : ℝ)) := by
    intro q hq
    obtain ⟨hqz, hqq⟩ := hQz q hq
    have hqp := hQp q hq
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hqp.two_le
    have hqq₀ : q₀ ≤ d * q := by
      have : (q₀ : ℝ) ≤ d * q := by
        have : (q : ℝ) ≤ d * q := le_mul_of_one_le_left (by linarith) hd1r
        linarith
      exact_mod_cast this
    have hq2X : (q : ℝ) ^ 2 ≤ X := by
      calc (q : ℝ) ^ 2 ≤ z ^ 2 := by gcongr
        _ ≤ z ^ (u + 2) := pow_le_pow_right₀ hz1 (by omega)
        _ ≤ X := hzuX
    have hdqX : (d : ℝ) * q ^ 2 ≤ X := by
      calc (d : ℝ) * q ^ 2 ≤ z ^ u * z ^ 2 := by gcongr
        _ = z ^ (u + 2) := by rw [pow_add]
        _ ≤ X := hzuX
    have hpow : (((d * q : ℕ) : ℝ)) ^ (2:ℝ) ≤ x := by
      rw [Real.rpow_two, hxeq]; push_cast
      calc ((d : ℝ) * (q : ℝ)) ^ 2 = (d : ℝ) * ((d : ℝ) * (q : ℝ) ^ 2) := by ring
        _ ≤ (d : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_left hdqX (by positivity)
    have hB := hq₀ (d * q) 1 hqq₀ (Nat.coprime_one_left _) x hpow
    rw [hx, Nat.floor_natCast] at hB
    rw [← hx] at hB
    have hphiq0 : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hqp.pos
    have hphidq : (d.totient : ℝ) * q.totient ≤ ((d * q).totient : ℝ) := by
      exact_mod_cast Nat.totient_super_multiplicative d q
    have hxdq : x / ((d * q : ℕ) : ℝ) = X / q := by
      rw [hxeq]; push_cast; field_simp
    have hlogXq : P / 2 ≤ Real.log (x / ((d * q : ℕ) : ℝ)) := by
      rw [hxdq]
      have hXq : 0 < (X : ℝ) / q := by positivity
      have : (X : ℝ) ≤ ((X : ℝ) / q) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        calc (X : ℝ) * q ^ 2 ≤ X * X := mul_le_mul_of_nonneg_left hq2X hXpos.le
          _ = (X : ℝ) ^ 2 := by ring
      have := Real.log_le_log hXpos this
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    refine le_trans hB ?_
    have hden : (d.totient : ℝ) * q.totient * (P / 2) ≤
        ((d * q).totient : ℝ) * Real.log (x / ((d * q : ℕ) : ℝ)) := by
      apply mul_le_mul hphidq hlogXq (by positivity) (by positivity)
    calc (2 + 1) * x / (((d * q).totient : ℝ) * Real.log (x / ((d * q : ℕ) : ℝ)))
        ≤ (2 + 1) * x / ((d.totient : ℝ) * q.totient * (P / 2)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = 6 * c' * (1 / (q.totient : ℝ)) := by
          rw [hc']; field_simp; ring
  have hcount := count_K d X hd1 Q hQp
  have hcountR : ((((Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d])).card : ℕ) : ℝ) ≤
      (((Icc 1 X).filter (fun k => Nat.Coprime k (∏ q ∈ Q, q) ∧ (d * k + 1).Prime)).card : ℝ) +
      ∑ q ∈ Q, ((((Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q])).card : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hsumB : ∑ q ∈ Q, ((((Iic (d * X)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD d * q])).card : ℕ) : ℝ)
      ≤ c' / 8 := by
    calc _ ≤ ∑ q ∈ Q, 6 * c' * (1 / (q.totient : ℝ)) := Finset.sum_le_sum hBq
      _ = 6 * c' * ∑ q ∈ Q, 1 / (q.totient : ℝ) := by rw [Finset.mul_sum]
      _ ≤ 6 * c' * (1 / 48) := by gcongr
      _ = c' / 8 := by ring
  have hc'X : (X : ℝ) / P ≤ c' := by
    rw [hc', div_le_div_iff₀ hP0 (by positivity), hxeq]
    have : (X : ℝ) * ((d.totient : ℝ) * P) ≤ X * (d * P) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hphid_le hP0.le) (by positivity)
    linarith
  have : (X : ℝ) / (8 * P) = (X / P) / 8 := by ring
  rw [this]
  linarith

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H2 := by
  intro h1 h2 h3 M
  obtain ⟨α, hα0, hα1, z₀, hz₀⟩ := h2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 - α) / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 16 / s := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; positivity
  obtain ⟨x₀, hx₀⟩ := h1 A hA
  obtain ⟨q₀, hq₀⟩ := h3 1 one_pos 2 one_lt_two
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, C0 = 32 * (16 / s + 5) / s + 2 * A + 106 := ⟨_, rfl⟩
  have ev : ∀ᶠ z : ℝ in Filter.atTop,
      (z₀ ≤ z ∧ 2 * ((M:ℝ) + q₀ + 4) ≤ z ∧ x₀ ≤ z ∧ 1 ≤ z) ∧
      4 * A ^ 2 + 1 ≤ Real.log z ∧ C0 ≤ z ^ (s / 8) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · filter_upwards [Filter.eventually_ge_atTop
        (max (max z₀ (2 * ((M:ℝ) + q₀ + 4))) (max x₀ 1))] with z hz
      simp only [max_le_iff] at hz
      exact ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
    · exact Real.tendsto_log_atTop.eventually_ge_atTop _
    · exact (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  obtain ⟨z, ⟨hzz₀, hzM, hzx₀, hz1⟩, hlogz, hW⟩ := ev.exists
  have hz0 : 0 < z := by linarith
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hq00 : (0:ℝ) ≤ q₀ := Nat.cast_nonneg q₀
  have hz8' : (8:ℝ) ≤ z := by linarith
  have hq₀z : (q₀ : ℝ) ≤ z / 2 := by linarith
  have hMz : (M : ℝ) ≤ z / 2 := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log z := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = z ^ (s / 8) := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z' : ℝ, Z' = z ^ α := ⟨_, rfl⟩
  rw [← hℓ] at hlogz
  rw [← hWdef] at hW
  have hC0pos : 0 ≤ 32 * (16 / s + 5) / s := by positivity
  have hC0W : 100 ≤ W := by linarith
  have hC0W' : 2 * A + 106 ≤ W := by linarith
  have hC0W'' : 32 * (16 / s + 5) / s ≤ W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hZ1 : 1 ≤ Z' := by rw [hZ']; exact Real.one_le_rpow hz1 hα0.le
  have hZz : Z' ≤ z := by
    calc Z' ≤ z ^ (1:ℝ) := by rw [hZ']; exact Real.rpow_le_rpow_of_exponent_le hz1 hα1.le
      _ = z := Real.rpow_one z
  have hWn : ∀ n : ℕ, W ^ n = z ^ (s / 8 * n) := fun n => by
    rw [hWdef, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
  have hzeq : z = Z' * W ^ 16 := by
    rw [hWn, hZ', ← Real.rpow_add hz0]
    conv_lhs => rw [← Real.rpow_one z]
    congr 1
    rw [hs]; push_cast; ring
  have hz8 : z ^ ((1 + α) / 2) = Z' * W ^ 8 := by
    rw [hWn, hZ', ← Real.rpow_add hz0]
    congr 1
    rw [hs]; push_cast; ring
  have hWexp : W = Real.exp (ℓ * (s / 8)) := by rw [hWdef, hℓ]; exact Real.rpow_def_of_pos hz0 _
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓW : ℓ ≤ 8 * W / s := by
    have := Real.log_le_rpow_div hz0.le (show 0 < s / 8 by positivity)
    rw [← hℓ, ← hWdef] at this
    calc ℓ ≤ W / (s / 8) := this
      _ = 8 * W / s := by field_simp
  -- parameters
  obtain ⟨u, hudef⟩ : ∃ u : ℕ, u = ⌊Z' * W ^ 2⌋₊ := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊Z' * W ^ 4⌋₊ := ⟨_, rfl⟩
  have hW2 : 0 ≤ Z' * W ^ 2 := by positivity
  have hu_le : (u : ℝ) ≤ Z' * W ^ 2 := by rw [hudef]; exact Nat.floor_le hW2
  have hu_ge : Z' * W ^ 2 - 1 < u := by
    have := Nat.lt_floor_add_one (Z' * W ^ 2); rw [← hudef] at this; linarith
  have hN_le : (N : ℝ) ≤ Z' * W ^ 4 := by rw [hNdef]; exact Nat.floor_le (by positivity)
  have hN_ge : Z' * W ^ 4 - 1 < N := by
    have := Nat.lt_floor_add_one (Z' * W ^ 4); rw [← hNdef] at this; linarith
  have hZW2 : W ^ 2 ≤ Z' * W ^ 2 := le_mul_of_one_le_left (by positivity) hZ1
  have hWW : W ≤ W ^ 2 := le_self_pow₀ hW1 (by norm_num)
  have huA : A + 2 ≤ (u : ℝ) := by linarith
  have hu2r : (2:ℝ) ≤ u := by linarith
  have hu2 : 2 ≤ u := by exact_mod_cast hu2r
  have hu_half : Z' * W ^ 2 ≤ 2 * (u : ℝ) := by linarith
  have hW4 : Z' * W ^ 4 = W ^ 2 * (Z' * W ^ 2) := by ring
  have h100W : 100 * W ≤ W ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hC0W (by linarith)
  have huN : W * u + u ≤ (N : ℝ) + 1 := by
    have h1 : W * u + u ≤ (W + 1) * (Z' * W ^ 2) := by
      have : W * u + u = (W + 1) * u := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hu_le (by linarith)
    have h2 : (W + 1) * (Z' * W ^ 2) ≤ Z' * W ^ 4 := by
      rw [hW4]; exact mul_le_mul_of_nonneg_right (by linarith) hW2
    linarith
  have hWu100 : 100 * (u : ℝ) ≤ W * u := mul_le_mul_of_nonneg_right hC0W (by linarith)
  have huN' : u < N := by
    have : (u : ℝ) < N := by linarith
    exact_mod_cast this
  -- the set of primes
  obtain ⟨Qbig, hQbig⟩ : ∃ Qbig : Finset ℕ, Qbig = (Iic ⌊z⌋₊).filter (fun q : ℕ => q.Prime ∧
      z / 2 < q ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q - 1 → (ℓ : ℝ) ≤ z ^ α) := ⟨_, rfl⟩
  have hQbig_card : N ≤ Qbig.card := by
    have h := hz₀ z hzz₀
    rw [hz8, ← hQbig] at h
    have : (N : ℝ) ≤ Qbig.card := by
      have : Z' * W ^ 4 ≤ Z' * W ^ 8 := by
        have : W ^ 4 ≤ W ^ 8 := pow_le_pow_right₀ hW1 (by norm_num)
        exact mul_le_mul_of_nonneg_left this (by linarith)
      linarith
    exact_mod_cast this
  obtain ⟨Q, hQsub, hQcard⟩ := exists_subset_card_eq hQbig_card
  have hQmem : ∀ q ∈ Q, q.Prime ∧ z / 2 < q ∧ (q : ℝ) ≤ z ∧ q ≤ ⌊z⌋₊ ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q - 1 → (ℓ : ℝ) ≤ z ^ α := by
    intro q hq
    have := hQsub hq
    rw [hQbig] at this
    simp only [mem_filter, mem_Iic] at this
    exact ⟨this.2.1, this.2.2.1, le_trans (Nat.cast_le.mpr this.1) (Nat.floor_le hz0.le),
      this.1, this.2.2.2⟩
  have hQp : ∀ q ∈ Q, q.Prime := fun q hq => (hQmem q hq).1
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ∏ q ∈ Q, q := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hLdef]; exact Finset.prod_pos (fun q hq => (hQp q hq).pos)
  -- D
  obtain ⟨D, hDdef⟩ : ∃ D : Finset ℕ, D = (Q.powersetCard u).image (fun S => ∏ q ∈ S, q) :=
    ⟨_, rfl⟩
  have hDcard : D.card = N.choose u := by
    rw [hDdef, card_image_of_injOn, card_powersetCard, hQcard]
    intro S hS S' hS' h
    have hS1 := (mem_powersetCard.mp (Finset.mem_coe.mp hS)).1
    have hS1' := (mem_powersetCard.mp (Finset.mem_coe.mp hS')).1
    have := congrArg Nat.primeFactors h
    simp only at this
    rwa [Nat.primeFactors_prod (fun q hq => hQp q (hS1 hq)),
      Nat.primeFactors_prod (fun q hq => hQp q (hS1' hq))] at this
  have hDmem : ∀ d ∈ D, 1 ≤ d ∧ (d : ℝ) ≤ z ^ u ∧ z ≤ (d : ℝ) := by
    intro d hd
    rw [hDdef] at hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    rw [mem_powersetCard] at hS
    refine ⟨Finset.prod_pos (fun q hq => (hQp q (hS.1 hq)).pos), ?_, ?_⟩
    · push_cast
      calc ∏ q ∈ S, (q : ℝ) ≤ ∏ q ∈ S, z :=
            Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => (hQmem q (hS.1 hq)).2.2.1)
        _ = z ^ u := by rw [prod_const, hS.2]
    · push_cast
      calc z ≤ z * (z / 4) := le_mul_of_one_le_right hz0.le (by linarith)
        _ = (z / 2) ^ 2 := by ring
        _ ≤ (z / 2) ^ u := pow_le_pow_right₀ (by linarith) hu2
        _ = ∏ q ∈ S, (z / 2) := by rw [prod_const, hS.2]
        _ ≤ ∏ q ∈ S, (q : ℝ) :=
            Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => (hQmem q (hS.1 hq)).2.1.le)
  -- X
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = z ^ ((u : ℝ) / A) := ⟨_, rfl⟩
  have huA1 : 1 ≤ (u : ℝ) / A := by rw [le_div_iff₀ hA]; linarith
  have ht_ge : z ≤ t := by
    calc z = z ^ (1:ℝ) := (Real.rpow_one z).symm
      _ ≤ t := by rw [htdef]; exact Real.rpow_le_rpow_of_exponent_le hz1 huA1
  have htA : t ^ A = z ^ u := by
    rw [htdef, ← Real.rpow_mul hz0.le, div_mul_cancel₀ _ hA.ne', Real.rpow_natCast]
  have ht0 : 0 ≤ t := by linarith
  have htexp : t = Real.exp (ℓ * ((u : ℝ) / A)) := by
    rw [htdef, hℓ]; exact Real.rpow_def_of_pos hz0 _
  have hzu2 : z ^ (u + 2) ≤ Real.exp t := by
    have hy : ((u : ℝ) + 2) * ℓ ≤ t := by
      rw [htexp]; exact big_t A ℓ u hA (by linarith) hu2
    calc z ^ (u + 2) = Real.exp (((u + 2 : ℕ) : ℝ) * ℓ) := by
          rw [Real.exp_nat_mul, hℓ, Real.exp_log hz0]
      _ ≤ Real.exp t := by
          apply Real.exp_le_exp.mpr
          push_cast; exact hy
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ, X = ⌈Real.exp t⌉₊ := ⟨_, rfl⟩
  have hX1 : Real.exp t ≤ X := by rw [hXdef]; exact Nat.le_ceil _
  have hX2 : (X : ℝ) < Real.exp t + 1 := by rw [hXdef]; exact Nat.ceil_lt_add_one (Real.exp_pos t).le
  have hexpt : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hXpos : (0:ℝ) < X := lt_of_lt_of_le (Real.exp_pos t) hX1
  have hXge1 : 1 ≤ X := by
    have : (1:ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hlogX_ge : t ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]; exact hX1
  have hlogX_le : Real.log X ≤ 2 * t := by
    rw [Real.log_le_iff_le_exp hXpos]
    have : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
    rw [this]
    have h2 : 2 ≤ Real.exp t := by linarith
    have : 2 * Real.exp t ≤ Real.exp t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos t).le
    linarith
  have hzuX : z ^ (u + 2) ≤ X := le_trans hzu2 hX1
  have hx₀X : x₀ ≤ X := by linarith
  have hP0 : 0 < Real.log X := by linarith
  -- sum of reciprocals
  have hz2pos : 0 < z / 2 - 1 := by linarith
  have hphiq : ∀ q ∈ Q, z / 2 - 1 ≤ (q.totient : ℝ) := by
    intro q hq
    have hq := hQmem q hq
    rw [Nat.totient_prime hq.1]
    have : ((q - 1 : ℕ) : ℝ) = q - 1 := by
      rw [Nat.cast_sub hq.1.one_le]; simp
    rw [this]; linarith [hq.2.1]
  have hsumq : ∑ q ∈ Q, 1 / (q.totient : ℝ) ≤ 1 / 48 := by
    calc ∑ q ∈ Q, 1 / (q.totient : ℝ) ≤ ∑ q ∈ Q, 1 / (z / 2 - 1) :=
          Finset.sum_le_sum (fun q hq => one_div_le_one_div_of_le hz2pos (hphiq q hq))
      _ = N / (z / 2 - 1) := by rw [sum_const, hQcard, nsmul_eq_mul]; ring
      _ ≤ 1 / 48 := by
          rw [div_le_div_iff₀ hz2pos (by norm_num)]
          have hW12 : 100 ≤ W ^ 12 := le_trans hC0W (le_self_pow₀ hW1 (by norm_num))
          have hZW4 : 1 ≤ Z' * W ^ 4 :=
            one_le_mul_of_one_le_of_one_le hZ1 (one_le_pow₀ hW1)
          have hz100 : (Z' * W ^ 4) * 100 ≤ z := by
            rw [show z = (Z' * W ^ 4) * W ^ 12 by rw [hzeq]; ring]
            exact mul_le_mul_of_nonneg_left hW12 (by linarith)
          linarith
  -- per-d count
  have hK : ∀ d ∈ D, (X : ℝ) / (8 * Real.log X) ≤
      (((Icc 1 X).filter (fun k => Nat.Coprime k L ∧ (d * k + 1).Prime)).card : ℝ) := by
    intro d hd
    obtain ⟨hd1, hdz, -⟩ := hDmem d hd
    rw [hLdef]
    exact per_d_count A x₀ z t q₀ d X u Q hQp hx₀ hq₀ hA hd1 hz1 hdz hzuX hx₀X ht0 htA hlogX_ge
      hP0 (fun q hq => ⟨(hQmem q hq).2.2.1, by linarith [(hQmem q hq).2.1]⟩) hsumq
  -- pigeonhole
  obtain ⟨k, hkmem, D', hD'sub, hD'P, hk⟩ := pigeon D X hXge1
    (fun d k => Nat.Coprime k L ∧ (d * k + 1).Prime)
    ((X : ℝ) / (8 * Real.log X)) (fun d hd => by convert hK d hd)
  have hk1 : 1 ≤ k := (mem_Icc.mp hkmem).1
  have hDpos : (0:ℝ) < D.card := by
    rw [hDcard]; exact_mod_cast Nat.choose_pos huN'.le
  have hD'pos : 0 < D'.card := by
    have h8 : (0:ℝ) < (D.card : ℝ) * ((X : ℝ) / (8 * Real.log X)) / X :=
      div_pos (mul_pos hDpos (div_pos hXpos (by linarith))) hXpos
    have : (0:ℝ) < D'.card := lt_of_lt_of_le h8 hk
    exact_mod_cast this
  obtain ⟨d0, hd0⟩ := Finset.card_pos.mp hD'pos
  have hkL : Nat.Coprime k L := (hD'P d0 hd0).1
  refine ⟨k, L, ?_, hkL, D'.image (fun d => d * k + 1), ?_, ?_⟩
  · -- M < L
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hq⟩ := hQne
    have hqL : q ≤ L := by rw [hLdef]; exact Nat.le_of_dvd (by rw [← hLdef]; exact hL0) (Finset.dvd_prod_of_mem _ hq)
    have : (M : ℝ) < q := by linarith [(hQmem q hq).2.1]
    have : M < q := by exact_mod_cast this
    omega
  · rw [hLdef] at hkL ⊢
    refine build_T Q hQp u (by omega) k hk1 hkL D' ?_ ?_ ?_
    · rw [← hDdef]; exact hD'sub
    · intro d hd q hq
      have h1 := (hDmem d (hD'sub hd)).2.2
      have h2 := (hQmem q hq).2.2.1
      exact_mod_cast le_trans h2 h1
    · intro d hd
      exact (hD'P d hd).2
  · -- the size estimate
    have hTcard : (D'.image (fun d => d * k + 1)).card = D'.card := by
      apply card_image_of_injective
      intro a b hab
      simp only at hab
      exact Nat.eq_of_mul_eq_mul_right hk1 (by omega)
    rw [hTcard]
    obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = ⌊Z'⌋₊ := ⟨_, rfl⟩
    obtain ⟨Kk, hKk⟩ : ∃ Kk : ℕ, Kk = Nat.log 2 ⌊z⌋₊ := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := by rw [hwdef]; exact Nat.le_floor (by simpa using hZ1)
    have hEdvd : Monoid.exponent (ZMod L)ˣ ∣ (w.factorial) ^ Kk := by
      rw [hLdef]
      apply exponent_dvd_of_prod_primes hQp
      intro q hq
      obtain ⟨hqp, -, -, hqZ, hsm⟩ := hQmem q hq
      rw [hKk]
      apply dvd_factorial_pow (by have := hqp.two_le; omega) (by omega)
      intro ℓ' hℓ' hdv
      rw [hwdef]
      exact Nat.le_floor (by rw [hZ']; exact hsm ℓ' hℓ' hdv)
    have hLlog : Real.log L ≤ N * ℓ := by
      have : (L : ℝ) ≤ z ^ N := by
        rw [hLdef]; push_cast
        calc ∏ q ∈ Q, (q : ℝ) ≤ ∏ q ∈ Q, z :=
              Finset.prod_le_prod (fun q _ => by positivity) (fun q hq => (hQmem q hq).2.2.1)
          _ = z ^ N := by rw [prod_const, hQcard]
      calc Real.log L ≤ Real.log (z ^ N) := Real.log_le_log (by exact_mod_cast hL0) this
        _ = N * ℓ := by rw [Real.log_pow, hℓ]
    have hfin := final_ineq L hL0 _ hEdvd (pow_pos (Nat.factorial_pos w) _) (N * ℓ) hLlog
    refine le_trans hfin ?_
    refine le_trans ?_ hk
    -- numerics
    have hE := factorial_pow_le_exp w Kk hw1
    have hKkb : (Kk : ℝ) ≤ 2 * ℓ := by
      have hfl : ⌊z⌋₊ ≠ 0 := by
        have : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz1)
        omega
      have h2K : ((2:ℕ) : ℝ) ^ Kk ≤ z := by
        have := Nat.pow_log_le_self 2 hfl
        rw [← hKk] at this
        calc ((2:ℕ) : ℝ) ^ Kk = ((2 ^ Kk : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast this
          _ ≤ z := Nat.floor_le hz0.le
      have := Real.log_le_log (by positivity) h2K
      rw [Real.log_pow, ← hℓ] at this
      have hl2 := Real.log_two_gt_d9
      push_cast at this
      have hK0 : (0:ℝ) ≤ Kk := Nat.cast_nonneg Kk
      have : (Kk : ℝ) * (1 / 2) ≤ Kk * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hK0
      linarith
    have hwZ : (w : ℝ) ≤ Z' := by rw [hwdef]; exact Nat.floor_le (by positivity)
    have hw1r : (1:ℝ) ≤ w := by exact_mod_cast hw1
    have hlogw : Real.log w ≤ ℓ := by rw [hℓ]; exact Real.log_le_log (by positivity) (by linarith)
    have hlogw0 : 0 ≤ Real.log w := Real.log_nonneg hw1r
    have hEb : (((w.factorial) ^ Kk : ℕ) : ℝ) ≤ Real.exp (2 * Z' * ℓ ^ 2) := by
      refine le_trans hE (Real.exp_le_exp.mpr ?_)
      calc (Kk : ℝ) * (w * Real.log w) ≤ (2 * ℓ) * (Z' * ℓ) := by
            apply mul_le_mul hKkb (mul_le_mul hwZ hlogw hlogw0 (by positivity))
              (by positivity) (by positivity)
        _ = 2 * Z' * ℓ ^ 2 := by ring
    have hNl : 1 + (N : ℝ) * ℓ ≤ Real.exp (2 * ℓ) := by
      have e : Real.exp (2 * ℓ) = z ^ 2 := by
        rw [show 2 * ℓ = ((2:ℕ):ℝ) * ℓ by norm_num, Real.exp_nat_mul, hℓ, Real.exp_log hz0]
      rw [e]
      have hNz : (N : ℝ) ≤ z := by
        have : W ^ 4 ≤ W ^ 16 := pow_le_pow_right₀ hW1 (by norm_num)
        have : Z' * W ^ 4 ≤ Z' * W ^ 16 := mul_le_mul_of_nonneg_left this (by linarith)
        linarith
      have hlz : ℓ ≤ z - 1 := by rw [hℓ]; exact Real.log_le_sub_one_of_pos hz0
      have hm : (N : ℝ) * ℓ ≤ z * (z - 1) := mul_le_mul hNz hlz hℓ0 hz0.le
      have e2 : z ^ 2 = 1 + z * (z - 1) + (z - 1) := by ring
      linarith
    have hPt : Real.log X ≤ 2 * Real.exp (ℓ * ((u : ℝ) / A)) := by rw [← htexp]; exact hlogX_le
    have hchoose : Real.exp ((u : ℝ) * (ℓ * (s / 8))) ≤ (N.choose u : ℝ) := by
      have : Real.exp ((u : ℝ) * (ℓ * (s / 8))) = W ^ u := by
        rw [hWexp, ← Real.exp_nat_mul]
      rw [this]
      exact choose_lower W u N (by omega) huN'.le (by linarith) huN
    have hgoal := final_numeric s A W Z' ℓ (Real.log X) (((w.factorial) ^ Kk : ℕ) : ℝ) u N hs0
      hAdef hC0W'' hW1 hZ1 hℓ1 hℓW hu_half (by positivity) hEb hNl (by positivity) hPt hP0.le
      hchoose
    rw [hDcard]
    rw [le_div_iff₀ hXpos]
    have e : (N.choose u : ℝ) * ((X : ℝ) / (8 * Real.log X)) =
        ((N.choose u : ℝ) / (8 * Real.log X)) * X := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hXpos.le
    rw [le_div_iff₀ (by positivity)]
    linarith

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R2
