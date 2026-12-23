import OMAReductions.R_oeis_a385676_R1
import Mathlib

/-!
# Proof of oeis-a385676.R1.H1

Proves that for every 6 ≤ n ≤ 100, there exists a prime p ≤ 2 * n ^ 2 - n + 1 such that
sigmaPoly n p = ∑ k ∈ Finset.Icc 1 n, C ((σ₁(k) : ℕ) : ZMod p) * X ^ (n - k) is irreducible
in (ZMod p)[X].

Method:
1. Formalize Rabin's irreducibility test over (ZMod p)[X] (rabin_irreducible).
2. Pack polynomials of degree < d over ZMod p into single ℕ values in base 2 ^ 36
   (Kronecker substitution) so polynomial multiplication reduces to native kernel Nat.mul,
   with verified no-carry invariants (SmallLanes).
3. Verify X ^ (p ^ d) ≡ X (mod f) via Frobenius matrix iteration and IsCoprime f (X ^ (p ^ (d / q)) - X)
   via Bézout witnesses checked by modLanes, for all 95 cases 6 ≤ n ≤ 100 in the Lean kernel
   using decide +kernel.
-/

namespace OMA.P_oeis_a385676_R1_H1

open OMA.S_oeis_a385676 Polynomial

/-! ### Part 1: Rabin's irreducibility test -/

private lemma frob_pow_iter {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (x : K) (k : ℕ) : (frobenius K p)^[k] x = x ^ (p ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, frobenius_def, ← pow_mul, ← pow_succ]

private lemma pow_prime_pow_gcd {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {α : K} {m d : ℕ} (hm : α ^ (p ^ m) = α) (hd : α ^ (p ^ d) = α) :
    α ^ (p ^ Nat.gcd m d) = α := by
  suffices h : ∀ s m d : ℕ, m + d = s → α ^ (p ^ m) = α → α ^ (p ^ d) = α →
      α ^ (p ^ Nat.gcd m d) = α from h (m + d) m d rfl hm hd
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m d hsum hm hd
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simpa using hd
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simpa using hm
    rcases le_or_gt m d with hmd | hdm
    · have hsub : α ^ (p ^ (d - m)) = α := by
        have h1 : (frobenius K p)^[m] (α ^ (p ^ (d - m))) = (frobenius K p)^[m] α := by
          rw [frob_pow_iter, frob_pow_iter, ← pow_mul, ← pow_add, Nat.sub_add_cancel hmd, hd, hm]
        exact (Function.Injective.iterate (frobenius_inj K p) m) h1
      have hgcd : Nat.gcd m d = Nat.gcd m (d - m) := by
        rw [Nat.gcd_comm, ← Nat.gcd_sub_self_left hmd, Nat.gcd_comm]
      rw [hgcd]
      exact ih (m + (d - m)) (by omega) m (d - m) rfl hm hsub
    · have hdm' : d ≤ m := le_of_lt hdm
      have hsub : α ^ (p ^ (m - d)) = α := by
        have h1 : (frobenius K p)^[d] (α ^ (p ^ (m - d))) = (frobenius K p)^[d] α := by
          rw [frob_pow_iter, frob_pow_iter, ← pow_mul, ← pow_add, Nat.sub_add_cancel hdm', hm, hd]
        exact (Function.Injective.iterate (frobenius_inj K p) d) h1
      have hgcd : Nat.gcd m d = Nat.gcd (m - d) d := (Nat.gcd_sub_self_left hdm').symm
      rw [hgcd]
      exact ih ((m - d) + d) (by omega) (m - d) d rfl hsub hd

private lemma pow_prime_pow_mul {K : Type*} [CommRing K] {p : ℕ} {α : K} {m : ℕ}
    (hm : α ^ (p ^ m) = α) (t : ℕ) : α ^ (p ^ (m * t)) = α := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hm]

private lemma adjoinRoot_pow_prime_pow {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    [Fact (Irreducible g)] {r : ℕ}
    (hr : (AdjoinRoot.root g) ^ (p ^ r) = AdjoinRoot.root g) (x : AdjoinRoot g) :
    x ^ (p ^ r) = x := by
  have hchar : CharP (AdjoinRoot g) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot g)).injective p
  rw [← frob_pow_iter p x r]
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective x
  induction h using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    have hadd : ∀ k (u v : AdjoinRoot g), (frobenius (AdjoinRoot g) p)^[k] (u + v) =
        (frobenius (AdjoinRoot g) p)^[k] u + (frobenius (AdjoinRoot g) p)^[k] v := by
      intro k; induction k with
      | zero => intros; rfl
      | succ k ihk => intro u v; simp only [Function.iterate_succ_apply', ihk, map_add]
    rw [hadd, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    have hmul : ∀ k (u v : AdjoinRoot g), (frobenius (AdjoinRoot g) p)^[k] (u * v) =
        (frobenius (AdjoinRoot g) p)^[k] u * (frobenius (AdjoinRoot g) p)^[k] v := by
      intro k; induction k with
      | zero => intros; rfl
      | succ k ihk => intro u v; simp only [Function.iterate_succ_apply', ihk, map_mul]
    rw [hmul, frob_pow_iter, frob_pow_iter]
    have hc : (AdjoinRoot.of g c) ^ (p ^ r) = AdjoinRoot.of g c := by
      rw [← map_pow]
      congr 1
      have hpc : c ^ (p ^ 1) = c := by rw [pow_one]; exact ZMod.pow_card c
      simpa using pow_prime_pow_mul hpc r
    have hx : (AdjoinRoot.root g ^ n) ^ (p ^ r) = AdjoinRoot.root g ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, hr]
    rw [hc, hx]

private theorem rabin_irreducible {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} {d : ℕ}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = d) (hd : 1 ≤ d)
    (h_dvd : f ∣ X ^ (p ^ d) - X)
    (h_coprime : ∀ q : ℕ, q.Prime → q ∣ d → IsCoprime f (X ^ (p ^ (d / q)) - X)) :
    Irreducible f := by
  by_contra hnot
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg_irred, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf_ne0
  have : Fact (Irreducible g) := ⟨hg_irred⟩
  have hg_ne0 : g ≠ 0 := hg_irred.ne_zero
  have hm_pos : 1 ≤ g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    exact hg_irred.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hg_ne0, hdeg0]; rfl))
  have hm_lt : g.natDegree < d := by
    have hle : g.natDegree ≤ d := hf_deg ▸ Polynomial.natDegree_le_of_dvd hg_dvd hf_ne0
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨h, rfl⟩ := hg_dvd
      have hh_ne0 : h ≠ 0 := right_ne_zero_of_mul hf_ne0
      have hh_deg : h.natDegree = 0 := by
        have := Polynomial.natDegree_mul hg_ne0 hh_ne0
        omega
      have hh_unit : IsUnit h := Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hh_ne0, hh_deg]; rfl)
      exact hnot ((associated_mul_unit_right g h hh_unit).irreducible_iff.mp hg_irred)
  set m := g.natDegree
  let K := AdjoinRoot g
  let α : K := AdjoinRoot.root g
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hfin : Finite K := by
    have hfd : Module.Finite (ZMod p) K := (AdjoinRoot.powerBasis hg_ne0).finite
    exact Module.finite_of_finite (ZMod p)
  let : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ m := by
    have hrank : Module.finrank (ZMod p) K = m := by
      rw [(AdjoinRoot.powerBasis hg_ne0).finrank, AdjoinRoot.powerBasis_dim hg_ne0]
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card, hrank]
  have hm_pow : α ^ (p ^ m) = α := by
    rw [← hcard]
    exact FiniteField.pow_card α
  have hd_pow : α ^ (p ^ d) = α := by
    have hgdvd : g ∣ X ^ (p ^ d) - X := dvd_trans hg_dvd h_dvd
    have hzero : aeval α (X ^ (p ^ d) - X : (ZMod p)[X]) = 0 := by
      obtain ⟨u, hu⟩ := hgdvd
      rw [hu, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simp only [map_sub, map_pow, aeval_X] at hzero
    exact sub_eq_zero.mp hzero
  set r := Nat.gcd m d
  have hr_pow : α ^ (p ^ r) = α := pow_prime_pow_gcd p hm_pow hd_pow
  have hall : ∀ x : K, x ^ (p ^ r) = x := adjoinRoot_pow_prime_pow hr_pow
  let P : K[X] := X ^ (p ^ r) - X
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpr_gt1 : 1 < p ^ r := one_lt_pow₀ hp_gt1 (Nat.pos_of_ne_zero (by
    intro hr0; have := Nat.gcd_eq_zero_iff.mp hr0; omega)).ne'
  have hP_deg : P.natDegree = p ^ r := by
    dsimp [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (p ^ r)
    · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hpr_gt1
  have hP_ne0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hcard_le : Fintype.card K ≤ p ^ r := by
    have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      simp [P, hall x]
    calc Fintype.card K = (Finset.univ : Finset K).card := rfl
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = p ^ r := hP_deg
  rw [hcard] at hcard_le
  have hm_le_r : m ≤ r := (Nat.pow_le_pow_iff_right hp_gt1).mp hcard_le
  have hm_dvd_d : m ∣ d := by
    have hr_le_m : r ≤ m := Nat.gcd_le_left d (by omega)
    have hrm : r = m := le_antisymm hr_le_m hm_le_r
    rw [← hrm]; exact Nat.gcd_dvd_right m d
  have hquot_gt1 : 1 < d / m := by
    have : m * (d / m) = d := Nat.mul_div_cancel' hm_dvd_d
    nlinarith
  set q := (d / m).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_quot : q ∣ d / m := Nat.minFac_dvd (d / m)
  have hq_dvd_d : q ∣ d := dvd_trans hq_dvd_quot (Nat.div_dvd_of_dvd hm_dvd_d)
  have hm_dvd_dq : m ∣ d / q := by
    obtain ⟨t, ht⟩ := hq_dvd_quot
    refine ⟨t, ?_⟩
    have h1 : m * (q * t) = d := by rw [← ht]; exact Nat.mul_div_cancel' hm_dvd_d
    have hq_pos : 0 < q := hq_prime.pos
    have h2 : m * t * q = d := by linarith
    exact (Nat.eq_div_of_mul_eq_left hq_pos.ne' h2).symm
  obtain ⟨t, ht⟩ := hm_dvd_dq
  have hα_dq : α ^ (p ^ (d / q)) = α := by
    rw [ht]; exact pow_prime_pow_mul hm_pow t
  obtain ⟨u, v, huv⟩ := h_coprime q hq_prime hq_dvd_d
  have heval := congr_arg (aeval α) huv
  have hf_zero : aeval α f = 0 := by
    obtain ⟨w, hw⟩ := hg_dvd
    rw [hw, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hdiff_zero : aeval α (X ^ (p ^ (d / q)) - X : (ZMod p)[X]) = 0 := by
    simp [hα_dq]
  simp only [map_add, map_mul, map_one, hf_zero, hdiff_zero, mul_zero, add_zero] at heval
  exact zero_ne_one heval

/-! ### Part 2: Kronecker-packed polynomial arithmetic in base 2 ^ 36 -/

private def BASE : ℕ := 2 ^ 36

private lemma base_pos : 0 < BASE := by unfold BASE; positivity

private def SmallLanes (M : ℕ) : ℕ → ℕ → Prop
  | 0, x => x = 0
  | k + 1, x => x % BASE < M ∧ SmallLanes M k (x / BASE)

private def smallLanesBool (M : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == 0
  | k + 1, x => decide (x % BASE < M) && smallLanesBool M k (x / BASE)

private lemma smallLanes_of_bool {M k x : ℕ} (h : smallLanesBool M k x = true) :
    SmallLanes M k x := by
  induction k generalizing x with
  | zero => simpa [smallLanesBool, SmallLanes] using h
  | succ k ih =>
    simp only [smallLanesBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ih h.2⟩

private lemma smallLanes_mono {M₁ M₂ k x : ℕ} (hM : M₁ ≤ M₂) (hx : SmallLanes M₁ k x) :
    SmallLanes M₂ k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ⟨lt_of_lt_of_le hx.1 hM, ih hx.2⟩

private lemma smallLanes_zero (M k : ℕ) (hM : 0 < M) : SmallLanes M k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [SmallLanes, hM, ih]

private lemma smallLanes_one (M k : ℕ) (hM : 1 < M) (hk : 1 ≤ k) : SmallLanes M k 1 := by
  cases k with
  | zero => omega
  | succ k =>
    have h1 : 1 % BASE = 1 := Nat.mod_eq_of_lt (by unfold BASE; omega)
    have h2 : 1 / BASE = 0 := Nat.div_eq_of_lt (by unfold BASE; omega)
    simp [SmallLanes, h1, h2, hM, smallLanes_zero M k (by omega)]

private lemma smallLanes_base (M k : ℕ) (hM : 1 < M) (hk : 2 ≤ k) : SmallLanes M k BASE := by
  cases k with
  | zero => omega
  | succ k =>
    have h1 : BASE % BASE = 0 := Nat.mod_self BASE
    have h2 : BASE / BASE = 1 := Nat.div_self base_pos
    exact ⟨by rw [h1]; omega, by rw [h2]; exact smallLanes_one M k hM (by omega)⟩

private lemma smallLanes_lt_base_pow {M k x : ℕ} (hM : M ≤ BASE) (hx : SmallLanes M k x) :
    x < BASE ^ k := by
  induction k generalizing x with
  | zero => simpa [SmallLanes] using hx
  | succ k ih =>
    have hdiv := ih hx.2
    have hmod : x % BASE < BASE := lt_of_lt_of_le hx.1 hM
    have hdecomp := Nat.div_add_mod x BASE
    rw [pow_succ']
    nlinarith

private noncomputable def toPoly (p : ℕ) : ℕ → ℕ → (ZMod p)[X]
  | 0, _ => 0
  | k + 1, x => C ((x % BASE : ℕ) : ZMod p) + X * toPoly p k (x / BASE)

private lemma toPoly_zero (p k : ℕ) : toPoly p k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toPoly, ih]

private lemma toPoly_one (p k : ℕ) (hk : 1 ≤ k) : toPoly p k 1 = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    have h1 : 1 % BASE = 1 := Nat.mod_eq_of_lt (by unfold BASE; omega)
    have h2 : 1 / BASE = 0 := Nat.div_eq_of_lt (by unfold BASE; omega)
    simp [toPoly, h1, h2, toPoly_zero]

private lemma toPoly_base (p k : ℕ) (hk : 2 ≤ k) : toPoly p k BASE = X := by
  cases k with
  | zero => omega
  | succ k =>
    have h1 : BASE % BASE = 0 := Nat.mod_self BASE
    have h2 : BASE / BASE = 1 := Nat.div_self base_pos
    simp [toPoly, h1, h2, toPoly_one p k (by omega)]

private lemma toPoly_weaken {p M k₁ k₂ x : ℕ} (hk : k₁ ≤ k₂) (hx : SmallLanes M k₁ x) :
    toPoly p k₂ x = toPoly p k₁ x := by
  induction k₁ generalizing k₂ x with
  | zero =>
    rw [hx, toPoly_zero]; rfl
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [toPoly]
      rw [ih (by omega) hx.2]

private lemma smallLanes_weaken {M k₁ k₂ x : ℕ} (hM : 0 < M) (hk : k₁ ≤ k₂)
    (hx : SmallLanes M k₁ x) : SmallLanes M k₂ x := by
  induction k₁ generalizing k₂ x with
  | zero => rw [hx]; exact smallLanes_zero M k₂ hM
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ => exact ⟨hx.1, ih (by omega) hx.2⟩

private lemma toPoly_add {p M₁ M₂ k x y : ℕ} (hM : M₁ + M₂ ≤ BASE)
    (hx : SmallLanes M₁ k x) (hy : SmallLanes M₂ k y) :
    SmallLanes (M₁ + M₂) k (x + y) ∧ toPoly p k (x + y) = toPoly p k x + toPoly p k y := by
  induction k generalizing x y with
  | zero =>
    simp only [SmallLanes] at hx hy ⊢; simp [hx, hy, toPoly]
  | succ k ih =>
    have hsum_lt : x % BASE + y % BASE < BASE := by have := hx.1; have := hy.1; omega
    have hmod : (x + y) % BASE = x % BASE + y % BASE := by
      have hx_eq := Nat.div_add_mod x BASE
      have hy_eq := Nat.div_add_mod y BASE
      have h1 : x + y = BASE * (x / BASE + y / BASE) + (x % BASE + y % BASE) := by linarith
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]
    have hdiv : (x + y) / BASE = x / BASE + y / BASE := by
      have hx_eq := Nat.div_add_mod x BASE
      have hy_eq := Nat.div_add_mod y BASE
      have h1 : x + y = BASE * (x / BASE + y / BASE) + (x % BASE + y % BASE) := by linarith
      rw [h1, Nat.mul_add_div base_pos, Nat.div_eq_of_lt hsum_lt, add_zero]
    obtain ⟨hsm, htp⟩ := ih hx.2 hy.2
    refine ⟨⟨by rw [hmod]; have := hx.1; have := hy.1; omega, by rw [hdiv]; exact hsm⟩, ?_⟩
    simp only [toPoly, hmod, hdiv, htp, Nat.cast_add, map_add, mul_add]
    ring

private lemma toPoly_mul_const {p c M k x : ℕ} (hM : c * M ≤ BASE)
    (hx : SmallLanes M k x) :
    SmallLanes (c * M + 1) k (c * x) ∧ toPoly p k (c * x) = C (c : ZMod p) * toPoly p k x := by
  induction k generalizing x with
  | zero =>
    simp only [SmallLanes] at hx ⊢; simp [hx, toPoly]
  | succ k ih =>
    have hlt : c * (x % BASE) < BASE := by
      have h1 : c * (x % BASE) < c * M ∨ c = 0 := by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · right; rfl
        · left; exact Nat.mul_lt_mul_of_pos_left hx.1 hc
      rcases h1 with h1 | rfl
      · omega
      · simpa using base_pos
    have hmod : (c * x) % BASE = c * (x % BASE) := by
      have hx_eq := Nat.div_add_mod x BASE
      have h1 : c * x = BASE * (c * (x / BASE)) + c * (x % BASE) := by nlinarith
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hdiv : (c * x) / BASE = c * (x / BASE) := by
      have hx_eq := Nat.div_add_mod x BASE
      have h1 : c * x = BASE * (c * (x / BASE)) + c * (x % BASE) := by nlinarith
      rw [h1, Nat.mul_add_div base_pos, Nat.div_eq_of_lt hlt, add_zero]
    obtain ⟨hsm, htp⟩ := ih hx.2
    have hcm : c * (x % BASE) < c * M + 1 := by
      have : c * (x % BASE) ≤ c * M := Nat.mul_le_mul_left c (le_of_lt hx.1)
      omega
    refine ⟨⟨by rw [hmod]; exact hcm, by rw [hdiv]; exact hsm⟩, ?_⟩
    simp only [toPoly, hmod, hdiv, htp, Nat.cast_mul, map_mul]
    ring

private lemma toPoly_mul_base {p M k x : ℕ} (hM : 0 < M) (hx : SmallLanes M k x) :
    SmallLanes M (k + 1) (BASE * x) ∧ toPoly p (k + 1) (BASE * x) = X * toPoly p k x := by
  refine ⟨⟨by rw [Nat.mul_mod_right]; exact hM, by rw [Nat.mul_div_right _ base_pos]; exact hx⟩, ?_⟩
  simp [toPoly, Nat.mul_mod_right, Nat.mul_div_right _ base_pos]

private lemma toPoly_mul_base_pow {p M k r x : ℕ} (hM : 0 < M) (hx : SmallLanes M k x) :
    SmallLanes M (k + r) (x * BASE ^ r) ∧ toPoly p (k + r) (x * BASE ^ r) = X ^ r * toPoly p k x := by
  induction r with
  | zero => simp [hx]
  | succ r ih =>
    have h1 : x * BASE ^ (r + 1) = BASE * (x * BASE ^ r) := by rw [pow_succ]; ring
    rw [← Nat.add_assoc, h1]
    obtain ⟨hsm, htp⟩ := toPoly_mul_base hM ih.1
    refine ⟨hsm, ?_⟩
    rw [htp, ih.2, pow_succ']
    ring

private lemma toPoly_mul {p M₁ M₂ k₁ k₂ x y : ℕ}
    (hM : k₁ * (M₁ * M₂ + 1) ≤ BASE) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hx : SmallLanes M₁ k₁ x) (hy : SmallLanes M₂ k₂ y) :
    SmallLanes (k₁ * (M₁ * M₂ + 1) + 1) (k₁ + k₂) (x * y) ∧
      toPoly p (k₁ + k₂) (x * y) = toPoly p k₁ x * toPoly p k₂ y := by
  induction k₁ generalizing x with
  | zero =>
    simp only [SmallLanes] at hx; rw [hx]; refine ⟨?_, ?_⟩; simpa using smallLanes_zero 1 k₂ (by omega); simp [toPoly_zero]
  | succ k₁ ih =>
    have hsub_bound : k₁ * (M₁ * M₂ + 1) ≤ BASE := by
      have : k₁ ≤ k₁ + 1 := Nat.le_succ k₁
      exact le_trans (Nat.mul_le_mul_right _ this) hM
    have hc_bound : (x % BASE) * M₂ ≤ BASE := by
      have h1 : (x % BASE) * M₂ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ (le_of_lt hx.1)
      have h2 : M₁ * M₂ ≤ (k₁ + 1) * (M₁ * M₂ + 1) := by nlinarith [hM₁, hM₂, Nat.zero_le (k₁ * (M₁ * M₂))]
      exact le_trans h1 (le_trans h2 hM)
    obtain ⟨hsm_c, htp_c⟩ := toPoly_mul_const (p := p) hc_bound hy
    obtain ⟨hsm_r, htp_r⟩ := ih hsub_bound hx.2
    obtain ⟨hsm_b, htp_b⟩ := toPoly_mul_base (p := p) (by positivity) hsm_r
    have htp_c' : toPoly p (k₁ + 1 + k₂) ((x % BASE) * y) = C ((x % BASE : ℕ) : ZMod p) * toPoly p k₂ y := by
      rw [toPoly_weaken (by omega) hsm_c, htp_c]
    have hsm_b' : SmallLanes (k₁ * (M₁ * M₂ + 1) + 1) (k₁ + 1 + k₂) (BASE * ((x / BASE) * y)) := by
      simpa [Nat.succ_add] using hsm_b
    have htp_b' : toPoly p (k₁ + 1 + k₂) (BASE * ((x / BASE) * y)) =
        X * (toPoly p k₁ (x / BASE) * toPoly p k₂ y) := by
      have heq : k₁ + 1 + k₂ = k₁ + k₂ + 1 := by omega
      rw [heq, htp_b, htp_r]
    have hsm_c_tight : SmallLanes (M₁ * M₂) (k₁ + 1 + k₂) ((x % BASE) * y) := by
      have : ∀ j z, SmallLanes M₂ j z → SmallLanes (M₁ * M₂) j ((x % BASE) * z) := by
        intro j; induction j with
        | zero => intro z hz; simp only [SmallLanes] at hz ⊢; simp [hz]
        | succ j ihj =>
          intro z hz
          have hlt : (x % BASE) * (z % BASE) < M₁ * M₂ :=
            Nat.mul_lt_mul_of_lt_of_lt hx.1 hz.1
          have hltB : (x % BASE) * (z % BASE) < BASE := lt_of_lt_of_le hlt (by nlinarith)
          have hmod : ((x % BASE) * z) % BASE = (x % BASE) * (z % BASE) := by
            have hz_eq := Nat.div_add_mod z BASE
            have h1 : (x % BASE) * z = BASE * ((x % BASE) * (z / BASE)) + (x % BASE) * (z % BASE) := by nlinarith
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hltB]
          have hdiv : ((x % BASE) * z) / BASE = (x % BASE) * (z / BASE) := by
            have hz_eq := Nat.div_add_mod z BASE
            have h1 : (x % BASE) * z = BASE * ((x % BASE) * (z / BASE)) + (x % BASE) * (z % BASE) := by nlinarith
            rw [h1, Nat.mul_add_div base_pos, Nat.div_eq_of_lt hltB, add_zero]
          exact ⟨by rw [hmod]; exact hlt, by rw [hdiv]; exact ihj _ hz.2⟩
      exact smallLanes_weaken (Nat.mul_pos hM₁ hM₂) (by omega) (this k₂ y hy)
    have hadd_b : M₁ * M₂ + (k₁ * (M₁ * M₂ + 1) + 1) ≤ BASE := by
      have : (k₁ + 1) * (M₁ * M₂ + 1) = k₁ * (M₁ * M₂ + 1) + M₁ * M₂ + 1 := by ring
      omega
    have hxy : x * y = (x % BASE) * y + BASE * ((x / BASE) * y) := by
      have hx_eq := Nat.div_add_mod x BASE
      nlinarith
    obtain ⟨hsm_sum, htp_sum⟩ := toPoly_add (p := p) hadd_b hsm_c_tight hsm_b'
    rw [hxy]
    refine ⟨smallLanes_mono (by nlinarith) hsm_sum, ?_⟩
    rw [htp_sum, htp_c', htp_b']
    simp only [toPoly]
    ring

private def modLanes (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (x % BASE) % p + BASE * modLanes p k (x / BASE)

private lemma toPoly_modLanes {p k x : ℕ} (hp0 : 0 < p) (hpB : p ≤ BASE) :
    SmallLanes p k (modLanes p k x) ∧ toPoly p k (modLanes p k x) = toPoly p k x := by
  induction k generalizing x with
  | zero => simp [modLanes, SmallLanes, toPoly]
  | succ k ih =>
    obtain ⟨hsm, htp⟩ := ih (x := x / BASE)
    have hlt : (x % BASE) % p < p := Nat.mod_lt _ hp0
    have hltB : (x % BASE) % p < BASE := lt_of_lt_of_le hlt hpB
    have hmod : (modLanes p (k + 1) x) % BASE = (x % BASE) % p := by
      simp only [modLanes]
      rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltB]
    have hdiv : (modLanes p (k + 1) x) / BASE = modLanes p k (x / BASE) := by
      simp only [modLanes]
      rw [add_comm, Nat.mul_add_div base_pos, Nat.div_eq_of_lt hltB, add_zero]
    refine ⟨⟨by rw [hmod]; exact hlt, by rw [hdiv]; exact hsm⟩, ?_⟩
    simp only [toPoly, hmod, hdiv, htp]
    congr 2
    exact ZMod.natCast_mod (x % BASE) p

/-! ### Part 3: Verified modular polynomial reduction and Frobenius iteration -/

private def reduceModAux (p d : ℕ) (negF : ℕ) : ℕ → ℕ → ℕ
  | 0, x => modLanes p d x
  | k + 1, x =>
    let pos := d + k
    let sp := BASE ^ pos
    let c := (x / sp) % BASE
    let rem := x % sp
    let cMod := c % p
    let x' := if cMod = 0 then rem else rem + cMod * negF * (BASE ^ k)
    reduceModAux p d negF k x'

private lemma toPoly_split_top {p M k x : ℕ} (hM : M ≤ BASE) (hx : SmallLanes M (k + 1) x) :
    SmallLanes M k (x % BASE ^ k) ∧
      toPoly p (k + 1) x = toPoly p k (x % BASE ^ k) + C (((x / BASE ^ k) % BASE : ℕ) : ZMod p) * X ^ k := by
  induction k generalizing x with
  | zero =>
    have hlt : x % BASE < BASE := lt_of_lt_of_le hx.1 hM
    simp [SmallLanes, toPoly, Nat.mod_eq_of_lt hlt, Nat.mod_one]
  | succ k ih =>
    have hdiv_eq : x / BASE ^ (k + 1) = (x / BASE) / BASE ^ k := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hmod_div : (x % BASE ^ (k + 1)) / BASE = (x / BASE) % BASE ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hmod_mod : (x % BASE ^ (k + 1)) % BASE = x % BASE := by
      rw [pow_succ', Nat.mod_mul_right_mod]
    obtain ⟨hsm, htp⟩ := ih hx.2
    refine ⟨⟨by rw [hmod_mod]; exact hx.1, by rw [hmod_div]; exact hsm⟩, ?_⟩
    simp only [toPoly, hmod_mod, hmod_div, hdiv_eq]
    have htp2 := htp
    simp only [toPoly] at htp2
    rw [htp2, mul_add, pow_succ']
    ring

private lemma reduceModAux_spec {p d negF : ℕ} {f : (ZMod p)[X]}
    (hp0 : 0 < p) (hpB : p ≤ BASE)
    (hnegF_sm : SmallLanes p d negF)
    (hf_dvd : f ∣ X ^ d - toPoly p d negF)
    (k M x : ℕ) (hM : M + k * (p * p + 1) ≤ BASE) (hx : SmallLanes M (d + k) x) :
    SmallLanes p d (reduceModAux p d negF k x) ∧
      f ∣ toPoly p (d + k) x - toPoly p d (reduceModAux p d negF k x) := by
  induction k generalizing M x with
  | zero =>
    obtain ⟨hsm, htp⟩ := toPoly_modLanes (p := p) (k := d) (x := x) hp0 hpB
    exact ⟨hsm, by simp [reduceModAux, htp]⟩
  | succ k ih =>
    have hM_le_B : M ≤ BASE := by nlinarith
    obtain ⟨hrem_sm, hsplit⟩ := toPoly_split_top (p := p) hM_le_B hx
    set pos := d + k
    set sp := BASE ^ pos
    set c := (x / sp) % BASE
    set rem := x % sp
    set cMod := c % p
    have hcMod_lt : cMod < p := Nat.mod_lt c hp0
    have hcMod_cast : (cMod : ZMod p) = (c : ZMod p) := ZMod.natCast_mod c p
    by_cases h0 : cMod = 0
    · have hc_zero : (c : ZMod p) = 0 := by rw [← hcMod_cast, h0, Nat.cast_zero]
      have hM' : M + k * (p * p + 1) ≤ BASE := by nlinarith
      obtain ⟨hsm', hdvd'⟩ := ih M rem hM' hrem_sm
      refine ⟨by simpa [reduceModAux, pos, sp, c, rem, cMod, h0] using hsm', ?_⟩
      simp only [reduceModAux, pos, sp, c, rem, cMod, h0, ↓reduceIte]
      erw [show d + (k + 1) = (d + k) + 1 by omega, hsplit, hc_zero, map_zero, zero_mul, add_zero]
      exact hdvd'
    · have hcm_bound : cMod * p ≤ BASE := by
        have : cMod * p ≤ p * p := Nat.mul_le_mul_right p (le_of_lt hcMod_lt)
        nlinarith
      obtain ⟨hcn_sm, hcn_tp⟩ := toPoly_mul_const (p := p) hcm_bound hnegF_sm
      have hcn_sm' : SmallLanes (p * p + 1) d (cMod * negF) :=
        smallLanes_mono (by nlinarith) hcn_sm
      obtain ⟨hshift_sm, hshift_tp⟩ := toPoly_mul_base_pow (p := p) (r := k) (by positivity) hcn_sm'
      have hadd_bound : M + (p * p + 1) ≤ BASE := by have : p * p + 1 ≤ (k + 1) * (p * p + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k); omega
      obtain ⟨hx'_sm, hx'_tp⟩ := toPoly_add (p := p) hadd_bound hrem_sm hshift_sm
      have hM' : (M + (p * p + 1)) + k * (p * p + 1) ≤ BASE := by nlinarith
      obtain ⟨hsm', hdvd'⟩ := ih (M + (p * p + 1)) (rem + cMod * negF * BASE ^ k) hM' hx'_sm
      refine ⟨by simpa [reduceModAux, pos, sp, c, rem, cMod, h0] using hsm', ?_⟩
      simp only [reduceModAux, pos, sp, c, rem, cMod, h0, ↓reduceIte]
      have hstep : f ∣ toPoly p (d + (k + 1)) x - toPoly p (d + k) (rem + cMod * negF * BASE ^ k) := by
        erw [show d + (k + 1) = (d + k) + 1 by omega, hsplit, hx'_tp, hshift_tp, hcn_tp, hcMod_cast]
        have hdiff :
            toPoly p (d + k) rem + C (c : ZMod p) * X ^ (d + k) -
              (toPoly p (d + k) rem + X ^ k * (C (c : ZMod p) * toPoly p d negF)) =
            C (c : ZMod p) * X ^ k * (X ^ d - toPoly p d negF) := by
          rw [pow_add]; ring
        erw [hdiff]
        exact dvd_mul_of_dvd_right hf_dvd _
      have hcomb := dvd_add hstep hdvd'
      convert hcomb using 2 <;> simp only [pos, rem, sp, c, cMod] <;> ring

private def packedMulMod (p d : ℕ) (negF a b : ℕ) : ℕ :=
  reduceModAux p d negF d (a * b)

private lemma packedMulMod_spec {p d negF a b : ℕ} {f : (ZMod p)[X]}
    (hp0 : 0 < p) (hpB : p ≤ BASE)
    (hbound : 2 * d * (p * p + 1) + 1 ≤ BASE)
    (hnegF_sm : SmallLanes p d negF) (hf_dvd : f ∣ X ^ d - toPoly p d negF)
    (ha : SmallLanes p d a) (hb : SmallLanes p d b) :
    SmallLanes p d (packedMulMod p d negF a b) ∧
      f ∣ toPoly p d a * toPoly p d b - toPoly p d (packedMulMod p d negF a b) := by
  have hmul_b : d * (p * p + 1) ≤ BASE := by nlinarith
  obtain ⟨hab_sm, hab_tp⟩ := toPoly_mul (p := p) hmul_b hp0 hp0 ha hb
  have hred_b : (d * (p * p + 1) + 1) + d * (p * p + 1) ≤ BASE := by nlinarith
  obtain ⟨hsm, hdvd⟩ := reduceModAux_spec hp0 hpB hnegF_sm hf_dvd d (d * (p * p + 1) + 1) (a * b) hred_b hab_sm
  rw [hab_tp] at hdvd
  exact ⟨hsm, hdvd⟩

private def packedPowMod (p d : ℕ) (negF : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, exp =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then packedMulMod p d negF acc base else acc
      let base' := packedMulMod p d negF base base
      packedPowMod p d negF fuel acc' base' (exp / 2)

private lemma dvd_sub_mul {R : Type*} [CommRing R] {f a b c d : R}
    (h1 : f ∣ a - b) (h2 : f ∣ c - d) : f ∣ a * c - b * d := by
  have : a * c - b * d = (a - b) * c + b * (c - d) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left h1 c) (dvd_mul_of_dvd_right h2 b)

private lemma dvd_sub_pow {R : Type*} [CommRing R] {f a b : R} (h : f ∣ a - b) (n : ℕ) :
    f ∣ a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact dvd_sub_mul ih h

private lemma packedPowMod_spec {p d negF : ℕ} {f : (ZMod p)[X]}
    (hp0 : 0 < p) (hpB : p ≤ BASE) (hbound : 2 * d * (p * p + 1) + 1 ≤ BASE)
    (hnegF_sm : SmallLanes p d negF) (hf_dvd : f ∣ X ^ d - toPoly p d negF)
    (fuel acc base exp : ℕ) (hexp : exp < 2 ^ fuel)
    (hacc : SmallLanes p d acc) (hbase : SmallLanes p d base) :
    SmallLanes p d (packedPowMod p d negF fuel acc base exp) ∧
      f ∣ toPoly p d acc * (toPoly p d base) ^ exp -
        toPoly p d (packedPowMod p d negF fuel acc base exp) := by
  induction fuel generalizing acc base exp with
  | zero =>
    have he0 : exp = 0 := by simp at hexp; omega
    subst he0
    simp [packedPowMod, hacc]
  | succ fuel ih =>
    simp only [packedPowMod]
    by_cases he0 : exp = 0
    · subst he0; simp [hacc]
    · simp only [he0, ↓reduceIte]
      have hhalf : exp / 2 < 2 ^ fuel := by
        rw [pow_succ] at hexp; omega
      obtain ⟨hb2_sm, hb2_dvd⟩ := packedMulMod_spec hp0 hpB hbound hnegF_sm hf_dvd hbase hbase
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        obtain ⟨ha'_sm, ha'_dvd⟩ := packedMulMod_spec hp0 hpB hbound hnegF_sm hf_dvd hacc hbase
        obtain ⟨hres_sm, hres_dvd⟩ := ih _ _ (exp / 2) hhalf ha'_sm hb2_sm
        refine ⟨hres_sm, ?_⟩
        have hstep1 : f ∣ (toPoly p d acc * toPoly p d base) * (toPoly p d base * toPoly p d base) ^ (exp / 2) -
            toPoly p d (packedMulMod p d negF acc base) * (toPoly p d (packedMulMod p d negF base base)) ^ (exp / 2) :=
          dvd_sub_mul ha'_dvd (dvd_sub_pow hb2_dvd (exp / 2))
        have hexp_eq : toPoly p d acc * toPoly p d base ^ exp =
            (toPoly p d acc * toPoly p d base) * (toPoly p d base * toPoly p d base) ^ (exp / 2) := by
          have : exp = 1 + 2 * (exp / 2) := by omega
          conv_lhs => rw [this, pow_add, pow_one, pow_mul, sq]
          ring
        rw [hexp_eq]
        have hcomb := dvd_add hstep1 hres_dvd
        simpa using hcomb
      · simp only [hodd, ↓reduceIte]
        obtain ⟨hres_sm, hres_dvd⟩ := ih acc _ (exp / 2) hhalf hacc hb2_sm
        refine ⟨hres_sm, ?_⟩
        have hstep1 : f ∣ toPoly p d acc * (toPoly p d base * toPoly p d base) ^ (exp / 2) -
            toPoly p d acc * (toPoly p d (packedMulMod p d negF base base)) ^ (exp / 2) :=
          dvd_sub_mul (by simp) (dvd_sub_pow hb2_dvd (exp / 2))
        have hexp_eq : toPoly p d acc * toPoly p d base ^ exp =
            toPoly p d acc * (toPoly p d base * toPoly p d base) ^ (exp / 2) := by
          have : exp = 2 * (exp / 2) := by omega
          conv_lhs => rw [this, pow_mul, sq]
        rw [hexp_eq]
        have hcomb := dvd_add hstep1 hres_dvd
        simpa using hcomb

private def buildRows (p d : ℕ) (negF xp : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur => cur :: buildRows p d negF xp k (packedMulMod p d negF cur xp)

private def frobApplyGo (p d : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => modLanes p d acc
  | r :: rs, cur, acc =>
    let gj := cur % BASE
    let acc' := if gj = 0 then acc else acc + gj * r
    frobApplyGo p d rs (cur / BASE) acc'

private def frobApplyPacked (p d : ℕ) (rows : List ℕ) (g : ℕ) : ℕ :=
  frobApplyGo p d rows g 0

private def iterFrobPacked (p d : ℕ) (rows : List ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | k + 1, cur => iterFrobPacked p d rows k (frobApplyPacked p d rows cur)

private lemma poly_comp_X_pow_prime {p : ℕ} [Fact p.Prime] (h : (ZMod p)[X]) :
    h.comp (X ^ p) = h ^ p := by
  induction h using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.add_comp, ha, hb, add_pow_char]
  | monomial n c =>
    rw [Polynomial.monomial_comp, Polynomial.monomial_pow, ZMod.pow_card, ← pow_mul, mul_comm p n,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma frobApplyGo_spec {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hpB : p ≤ BASE)
    (rows : List ℕ) (j : ℕ)
    (hrows : ∀ i (hi : i < rows.length),
      SmallLanes p d (rows[i]'hi) ∧ f ∣ X ^ (p * (j + i)) - toPoly p d (rows[i]'hi))
    (g acc M : ℕ) (hM : M + rows.length * (p * p + 1) ≤ BASE)
    (hg : SmallLanes p rows.length g) (hacc : SmallLanes M d acc) :
    SmallLanes p d (frobApplyGo p d rows g acc) ∧
      f ∣ (toPoly p d acc + X ^ (p * j) * (toPoly p rows.length g).comp (X ^ p)) -
        toPoly p d (frobApplyGo p d rows g acc) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction rows generalizing j g acc M with
  | nil =>
    obtain ⟨hsm, htp⟩ := toPoly_modLanes (p := p) (k := d) (x := acc) hp0 hpB
    refine ⟨hsm, ?_⟩
    simp [frobApplyGo, toPoly, htp]
  | cons r rs ih =>
    have hr_spec := hrows 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at hr_spec
    have hrs_spec : ∀ i (hi : i < rs.length),
        SmallLanes p d (rs[i]'hi) ∧ f ∣ X ^ (p * (j + 1 + i)) - toPoly p d (rs[i]'hi) := by
      intro i hi
      have h := hrows (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa [show j + (i + 1) = j + 1 + i by omega] using h
    have hgj_lt : g % BASE < p := hg.1
    simp only [frobApplyGo]
    have htp_g : (toPoly p (rs.length + 1) g).comp (X ^ p) =
        C ((g % BASE : ℕ) : ZMod p) + X ^ p * (toPoly p rs.length (g / BASE)).comp (X ^ p) := by
      simp [toPoly, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    by_cases h0 : g % BASE = 0
    · simp only [h0, ↓reduceIte]
      have hM' : M + rs.length * (p * p + 1) ≤ BASE := by simp at hM; nlinarith
      obtain ⟨hsm', hdvd'⟩ := ih (j + 1) hrs_spec (g / BASE) acc M hM' hg.2 hacc
      refine ⟨hsm', ?_⟩
      rw [List.length_cons, htp_g, h0, Nat.cast_zero, map_zero, zero_add]
      have hpow : X ^ (p * j) * (X ^ p * (toPoly p rs.length (g / BASE)).comp (X ^ p)) =
          X ^ (p * (j + 1)) * (toPoly p rs.length (g / BASE)).comp (X ^ p) := by
        rw [Nat.mul_succ, pow_add]; ring
      rw [hpow]
      exact hdvd'
    · simp only [h0, ↓reduceIte]
      have hcm_b : (g % BASE) * p ≤ BASE := by
        have : (g % BASE) * p ≤ p * p := Nat.mul_le_mul_right p (le_of_lt hgj_lt)
        simp at hM; nlinarith
      obtain ⟨hgr_sm, hgr_tp⟩ := toPoly_mul_const (p := p) hcm_b hr_spec.1
      have hgr_sm' : SmallLanes (p * p + 1) d ((g % BASE) * r) :=
        smallLanes_mono (by nlinarith) hgr_sm
      have hadd_b : M + (p * p + 1) ≤ BASE := by simp at hM; have : p * p + 1 ≤ (rs.length + 1) * (p * p + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _); omega
      obtain ⟨hacc'_sm, hacc'_tp⟩ := toPoly_add (p := p) hadd_b hacc hgr_sm'
      have hM' : (M + (p * p + 1)) + rs.length * (p * p + 1) ≤ BASE := by simp at hM; nlinarith
      obtain ⟨hsm', hdvd'⟩ := ih (j + 1) hrs_spec (g / BASE) (acc + (g % BASE) * r) (M + (p * p + 1)) hM' hg.2 hacc'_sm
      refine ⟨hsm', ?_⟩
      rw [List.length_cons, htp_g]
      have hstep : f ∣ (toPoly p d acc + X ^ (p * j) * (C ((g % BASE : ℕ) : ZMod p) +
            X ^ p * (toPoly p rs.length (g / BASE)).comp (X ^ p))) -
          (toPoly p d (acc + (g % BASE) * r) + X ^ (p * (j + 1)) * (toPoly p rs.length (g / BASE)).comp (X ^ p)) := by
        rw [hacc'_tp, hgr_tp]
        have heq : (toPoly p d acc + X ^ (p * j) * (C ((g % BASE : ℕ) : ZMod p) +
              X ^ p * (toPoly p rs.length (g / BASE)).comp (X ^ p))) -
            (toPoly p d acc + C ((g % BASE : ℕ) : ZMod p) * toPoly p d r +
              X ^ (p * (j + 1)) * (toPoly p rs.length (g / BASE)).comp (X ^ p)) =
            C ((g % BASE : ℕ) : ZMod p) * (X ^ (p * j) - toPoly p d r) := by
          rw [Nat.mul_succ, pow_add]; ring
        rw [heq]
        exact dvd_mul_of_dvd_right hr_spec.2 _
      have hcomb := dvd_add hstep hdvd'
      simpa using hcomb

private lemma buildRows_spec {p d negF xp : ℕ} {f : (ZMod p)[X]}
    (hp0 : 0 < p) (hpB : p ≤ BASE) (hbound : 2 * d * (p * p + 1) + 1 ≤ BASE)
    (hnegF_sm : SmallLanes p d negF) (hf_dvd : f ∣ X ^ d - toPoly p d negF)
    (hxp_sm : SmallLanes p d xp) (hxp_dvd : f ∣ X ^ p - toPoly p d xp)
    (k j cur : ℕ) (hcur_sm : SmallLanes p d cur) (hcur_dvd : f ∣ X ^ (p * j) - toPoly p d cur) :
    (buildRows p d negF xp k cur).length = k ∧
    ∀ i (hi : i < (buildRows p d negF xp k cur).length),
      SmallLanes p d ((buildRows p d negF xp k cur)[i]'hi) ∧
      f ∣ X ^ (p * (j + i)) - toPoly p d ((buildRows p d negF xp k cur)[i]'hi) := by
  induction k generalizing j cur with
  | zero => simp [buildRows]
  | succ k ih =>
    obtain ⟨hnext_sm, hnext_dvd⟩ := packedMulMod_spec hp0 hpB hbound hnegF_sm hf_dvd hcur_sm hxp_sm
    have hnext_pow : f ∣ X ^ (p * (j + 1)) - toPoly p d (packedMulMod p d negF cur xp) := by
      have h1 : f ∣ X ^ (p * j) * X ^ p - toPoly p d cur * toPoly p d xp :=
        dvd_sub_mul hcur_dvd hxp_dvd
      have h2 := dvd_add h1 hnext_dvd
      rw [Nat.mul_succ, pow_add]
      simpa using h2
    obtain ⟨hlen, hall⟩ := ih (j + 1) _ hnext_sm hnext_pow
    refine ⟨by simp [buildRows, hlen], ?_⟩
    intro i hi
    cases i with
    | zero => simpa [buildRows] using ⟨hcur_sm, hcur_dvd⟩
    | succ i =>
      have h := hall i (by simpa [buildRows] using hi)
      simpa [buildRows, show j + (i + 1) = j + 1 + i by omega] using h

private lemma iterFrobPacked_spec {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hpB : p ≤ BASE) (hbound : 2 * d * (p * p + 1) + 1 ≤ BASE)
    (rows : List ℕ) (hlen : rows.length = d)
    (hrows : ∀ i (hi : i < rows.length),
      SmallLanes p d (rows[i]'hi) ∧ f ∣ X ^ (p * i) - toPoly p d (rows[i]'hi))
    (k m cur : ℕ) (hcur_sm : SmallLanes p d cur) (hcur_dvd : f ∣ X ^ (p ^ m) - toPoly p d cur) :
    SmallLanes p d (iterFrobPacked p d rows k cur) ∧
      f ∣ X ^ (p ^ (m + k)) - toPoly p d (iterFrobPacked p d rows k cur) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction k generalizing m cur with
  | zero => simpa [iterFrobPacked] using ⟨hcur_sm, hcur_dvd⟩
  | succ k ih =>
    have hrows0 : ∀ i (hi : i < rows.length),
        SmallLanes p d (rows[i]'hi) ∧ f ∣ X ^ (p * (0 + i)) - toPoly p d (rows[i]'hi) := by
      simpa using hrows
    have hM : 1 + rows.length * (p * p + 1) ≤ BASE := by rw [hlen]; nlinarith
    obtain ⟨hnext_sm, hnext_dvd⟩ := frobApplyGo_spec hpB rows 0 hrows0 cur 0 1 hM
      (hlen.symm ▸ hcur_sm) (smallLanes_zero 1 d (by omega))
    simp only [toPoly_zero, zero_add, mul_zero, pow_zero, one_mul, hlen] at hnext_dvd
    rw [poly_comp_X_pow_prime] at hnext_dvd
    have hpow_dvd : f ∣ X ^ (p ^ (m + 1)) - (toPoly p d cur) ^ p := by
      have h1 : f ∣ (X ^ (p ^ m) - toPoly p d cur) ^ p := dvd_pow hcur_dvd hp0.ne'
      rw [sub_pow_char, ← pow_mul, ← pow_succ] at h1
      exact h1
    have hstep : f ∣ X ^ (p ^ (m + 1)) - toPoly p d (frobApplyPacked p d rows cur) := by
      have hcomb := dvd_add hpow_dvd hnext_dvd
      simpa [frobApplyPacked] using hcomb
    obtain ⟨hres_sm, hres_dvd⟩ := ih (m + 1) (frobApplyPacked p d rows cur) hnext_sm hstep
    rw [show m + 1 + k = m + (k + 1) by omega] at hres_dvd
    simpa [iterFrobPacked] using ⟨hres_sm, hres_dvd⟩

/-! ### Part 4: Unverified Bézout finder + verified coprimality check -/

private def packList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + BASE * packList xs

private lemma packList_spec {p M : ℕ} (hM : M ≤ BASE) (hM0 : 0 < M) (L : List ℕ)
    (hL : ∀ x ∈ L, x < M) :
    SmallLanes M L.length (packList L) ∧
      toPoly p L.length (packList L) =
        ∑ i ∈ Finset.range L.length, C ((L.getD i 0 : ℕ) : ZMod p) * X ^ i := by
  induction L with
  | nil => simp [packList, SmallLanes, toPoly]
  | cons a as ih =>
    have ha : a < M := hL a (by simp)
    have haB : a < BASE := lt_of_lt_of_le ha hM
    obtain ⟨hsm, htp⟩ := ih (fun x hx => hL x (by simp [hx]))
    have hmod : (packList (a :: as)) % BASE = a := by
      simp only [packList]; rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haB]
    have hdiv : (packList (a :: as)) / BASE = packList as := by
      simp only [packList]; rw [add_comm, Nat.mul_add_div base_pos, Nat.div_eq_of_lt haB, add_zero]
    refine ⟨⟨by rw [hmod]; exact ha, by rw [hdiv]; exact hsm⟩, ?_⟩
    simp only [List.length_cons, toPoly, hmod, hdiv, htp]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
    ring

private def unpackList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => (x % BASE) :: unpackList k (x / BASE)

private def trimPoly (L : List ℕ) : List ℕ :=
  (L.reverse.dropWhile (· == 0)).reverse

private def modPowNat (a e m : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ → ℕ → ℕ
    | 0, acc, _, _ => acc
    | fuel + 1, acc, b, e =>
      if e = 0 then acc
      else
        let acc' := if e % 2 = 1 then (acc * b) % m else acc
        go fuel acc' ((b * b) % m) (e / 2)
  go 16 1 (a % m) e

private def listScaleSub (p c shift : ℕ) (b a : List ℕ) : List ℕ :=
  let rec subGo : List ℕ → List ℕ → List ℕ
    | [], as => as
    | x :: xs, [] => ((p - (c * x) % p) % p) :: subGo xs []
    | x :: xs, y :: ys => ((y + p - (c * x) % p) % p) :: subGo xs ys
  let rec shiftGo : ℕ → List ℕ → List ℕ → List ℕ
    | 0, bs, as => subGo bs as
    | s + 1, bs, [] => 0 :: shiftGo s bs []
    | s + 1, bs, y :: ys => y :: shiftGo s bs ys
  trimPoly (shiftGo shift b a)

private def listMulMod (p : ℕ) (a b : List ℕ) : List ℕ :=
  let rec scaleAdd (c : ℕ) : List ℕ → List ℕ → List ℕ
    | [], ys => ys
    | x :: xs, [] => ((c * x) % p) :: scaleAdd c xs []
    | x :: xs, y :: ys => ((y + c * x) % p) :: scaleAdd c xs ys
  let rec go : List ℕ → List ℕ
    | [] => []
    | x :: xs => scaleAdd x b (0 :: go xs)
  trimPoly (go a)

private def listSubMod (p : ℕ) (a b : List ℕ) : List ℕ :=
  let rec negGo : List ℕ → List ℕ
    | [] => []
    | y :: ys => ((p - y % p) % p) :: negGo ys
  let rec go : List ℕ → List ℕ → List ℕ
    | [], [] => []
    | x :: xs, [] => (x % p) :: go xs []
    | [], y :: ys => ((p - y % p) % p) :: negGo ys
    | x :: xs, y :: ys => ((x + p - y % p) % p) :: go xs ys
  trimPoly (go a b)

private def listDivMod (p : ℕ) (a b : List ℕ) : List ℕ × List ℕ :=
  let b := trimPoly b
  let db := b.length
  if db = 0 then ([], trimPoly a)
  else
    let inv := modPowNat (b.getLastD 1) (p - 2) p
    let rec go : ℕ → List ℕ → List ℕ → List ℕ × List ℕ
      | 0, q, r => (trimPoly q, trimPoly r)
      | fuel + 1, q, r =>
        let r := trimPoly r
        if r.length < db then (trimPoly q, r)
        else
          let shift := r.length - db
          let c := (r.getLastD 0 * inv) % p
          let r' := listScaleSub p c shift b r
          let q' := listSubMod p q (List.replicate shift 0 ++ [(p - c) % p])
          go fuel q' r'
    go (a.length + 2) [] (trimPoly a)

/-- Unverified extended GCD returning packed Bézout witnesses (u, v) with u * f + v * g ≡ 1. -/
private def findBezout (p : ℕ) (fList gList : List ℕ) : ℕ × ℕ :=
  let rec go : ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → ℕ × ℕ
    | 0, _, _, u0, _, v0, _ => (packList u0, packList v0)
    | fuel + 1, r0, r1, u0, u1, v0, v1 =>
      let r1 := trimPoly r1
      if r1.isEmpty then
        let c := r0.getD 0 1
        let inv := modPowNat c (p - 2) p
        (packList (u0.map (fun x => (x * inv) % p)),
         packList (v0.map (fun x => (x * inv) % p)))
      else
        let (q, r2) := listDivMod p r0 r1
        let u2 := listSubMod p u0 (listMulMod p q u1)
        let v2 := listSubMod p v0 (listMulMod p q v1)
        go fuel r1 r2 u1 u2 v1 v2
  go (fList.length + gList.length + 5) (trimPoly fList) (trimPoly gList) [1] [] [] [1]

private def checkBezout (p d fPacked gPacked : ℕ) : Bool :=
  let (u, v) := findBezout p (unpackList (d + 1) fPacked) (unpackList d gPacked)
  smallLanesBool p d u && smallLanesBool p d v &&
    modLanes p (2 * d + 1) (u * fPacked + v * gPacked) == 1

private lemma checkBezout_spec {p d fPacked gPacked : ℕ}
    (hp0 : 0 < p) (hpB : p ≤ BASE) (hbound : 2 * d * (p * p + 1) + 2 ≤ BASE)
    (hd : 1 ≤ d)
    (hf_sm : SmallLanes p (d + 1) fPacked) (hg_sm : SmallLanes p d gPacked)
    (hchk : checkBezout p d fPacked gPacked = true) :
    IsCoprime (toPoly p (d + 1) fPacked) (toPoly p d gPacked) := by
  simp only [checkBezout, Bool.and_eq_true, beq_iff_eq] at hchk
  set uv := findBezout p (unpackList (d + 1) fPacked) (unpackList d gPacked)
  have hu : SmallLanes p d uv.1 := smallLanes_of_bool hchk.1.1
  have hv : SmallLanes p d uv.2 := smallLanes_of_bool hchk.1.2
  have h1 : modLanes p (2 * d + 1) (uv.1 * fPacked + uv.2 * gPacked) = 1 := hchk.2
  have hmul_b : d * (p * p + 1) ≤ BASE := by nlinarith
  obtain ⟨huf_sm, huf_tp⟩ := toPoly_mul (p := p) hmul_b hp0 hp0 hu hf_sm
  obtain ⟨hvg_sm, hvg_tp⟩ := toPoly_mul (p := p) hmul_b hp0 hp0 hv hg_sm
  have hvg_sm' : SmallLanes (d * (p * p + 1) + 1) (2 * d + 1) (uv.2 * gPacked) :=
    smallLanes_weaken (by positivity) (by omega) hvg_sm
  have hvg_tp' : toPoly p (2 * d + 1) (uv.2 * gPacked) = toPoly p d uv.2 * toPoly p d gPacked := by
    rw [toPoly_weaken (by omega) hvg_sm, hvg_tp]
  have huf_sm' : SmallLanes (d * (p * p + 1) + 1) (2 * d + 1) (uv.1 * fPacked) := by
    simpa [show d + (d + 1) = 2 * d + 1 by omega] using huf_sm
  have huf_tp' : toPoly p (2 * d + 1) (uv.1 * fPacked) = toPoly p d uv.1 * toPoly p (d + 1) fPacked := by
    simpa [show d + (d + 1) = 2 * d + 1 by omega] using huf_tp
  have hadd_b : (d * (p * p + 1) + 1) + (d * (p * p + 1) + 1) ≤ BASE := by
    have e1 : (d * (p * p + 1) + 1) + (d * (p * p + 1) + 1) = 2 * d * (p * p + 1) + 2 := by ring
    omega
  obtain ⟨_, hsum_tp⟩ := toPoly_add (p := p) hadd_b huf_sm' hvg_sm'
  refine ⟨toPoly p d uv.1, toPoly p d uv.2, ?_⟩
  have hmod_eq := (toPoly_modLanes (p := p) (k := 2 * d + 1) (x := uv.1 * fPacked + uv.2 * gPacked) hp0 hpB).2
  rw [h1, toPoly_one p (2 * d + 1) (by omega)] at hmod_eq
  rw [← huf_tp', ← hvg_tp', ← hsum_tp, ← hmod_eq]

private def subXPacked (p r : ℕ) : ℕ :=
  let c0 := r % BASE
  let rest := r / BASE
  let c1 := rest % BASE
  let hi := rest / BASE
  c0 + BASE * (((c1 + p - 1) % p) + BASE * hi)

private lemma subXPacked_spec {p d r : ℕ} (hp0 : 0 < p) (hpB : p ≤ BASE) (hd : 2 ≤ d)
    (hr : SmallLanes p d r) :
    SmallLanes p d (subXPacked p r) ∧ toPoly p d (subXPacked p r) = toPoly p d r - X := by
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero => omega
    | succ d'' =>
      have hc0 : r % BASE < p := hr.1
      have hc0B : r % BASE < BASE := lt_of_lt_of_le hc0 hpB
      have hc1 : (r / BASE) % BASE < p := hr.2.1
      have hnew : ((r / BASE) % BASE + p - 1) % p < p := Nat.mod_lt _ hp0
      have hnewB : ((r / BASE) % BASE + p - 1) % p < BASE := lt_of_lt_of_le hnew hpB
      have hmod0 : subXPacked p r % BASE = r % BASE := by
        simp only [subXPacked]; rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc0B]
      have hdiv0 : subXPacked p r / BASE = ((r / BASE) % BASE + p - 1) % p + BASE * ((r / BASE) / BASE) := by
        simp only [subXPacked]; rw [add_comm, Nat.mul_add_div base_pos, Nat.div_eq_of_lt hc0B, add_zero]
      have hmod1 : (subXPacked p r / BASE) % BASE = ((r / BASE) % BASE + p - 1) % p := by
        rw [hdiv0, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hnewB]
      have hdiv1 : (subXPacked p r / BASE) / BASE = (r / BASE) / BASE := by
        rw [hdiv0, add_comm, Nat.mul_add_div base_pos, Nat.div_eq_of_lt hnewB, add_zero]
      refine ⟨⟨by rw [hmod0]; exact hc0, by rw [hmod1]; exact hnew, by rw [hdiv1]; exact hr.2.2⟩, ?_⟩
      simp only [toPoly, hmod0, hmod1, hdiv1]
      have hcast : ((((r / BASE) % BASE + p - 1) % p : ℕ) : ZMod p) =
          (((r / BASE) % BASE : ℕ) : ZMod p) - 1 := by
        rw [ZMod.natCast_mod]
        have hge : 1 ≤ (r / BASE) % BASE + p := by omega
        rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
      rw [hcast, map_sub, map_one]
      ring

/-! ### Part 5: Primality checker, σ₁ table, and witness table for 6 ≤ n ≤ 100 -/

private def isPrimeBool (p : ℕ) : Bool :=
  if p < 2 then false
  else
    let rec go : ℕ → ℕ → Bool
      | 0, _ => true
      | fuel + 1, d =>
        if d * d > p then true
        else if p % d == 0 then false
        else go fuel (d + 1)
    go p 2

private lemma isPrimeBool_go_dvd {p : ℕ} :
    ∀ fuel d, isPrimeBool.go p fuel d = true → ∀ k, d ≤ k → k * k ≤ p → p % k = 0 → d + fuel ≤ k := by
  intro fuel
  induction fuel with
  | zero => intro d _ k _ _ _; omega
  | succ fuel ih =>
    intro d htr k hdk hk2 hmod
    unfold isPrimeBool.go at htr
    by_cases hgt : d * d > p
    · have := Nat.mul_le_mul hdk hdk; omega
    · rw [if_neg hgt] at htr
      by_cases hd0 : p % d == 0
      · rw [if_pos hd0] at htr; simp at htr
      · rw [if_neg hd0] at htr
        rcases eq_or_lt_of_le hdk with rfl | hlt'
        · exact absurd (by simp [hmod]) hd0
        · have := ih (d + 1) htr k hlt' hk2 hmod
          omega

private lemma isPrimeBool_spec {p : ℕ} (h : isPrimeBool p = true) : p.Prime := by
  unfold isPrimeBool at h
  by_cases hlt : p < 2
  · rw [if_pos hlt] at h; simp at h
  · rw [if_neg hlt] at h
    have hp2 : 2 ≤ p := by omega
    rw [Nat.prime_def_lt']
    refine ⟨hp2, ?_⟩
    intro m hm1 hmp hdvd
    have hgo := isPrimeBool_go_dvd (p := p) p 2 h
    have key : ∀ k, 2 ≤ k → k * k ≤ p → ¬ k ∣ p := by
      intro k hk2 hksq hkd
      have := hgo k hk2 hksq (Nat.mod_eq_zero_of_dvd hkd)
      have := Nat.le_mul_self k; omega
    rcases le_or_gt (m * m) p with hm2 | hm2
    · exact key m hm1 hm2 hdvd
    · have hmul : m * (p / m) = p := Nat.mul_div_cancel' hdvd
      have hq_dvd : (p / m) ∣ p := Nat.div_dvd_of_dvd hdvd
      have hq_ge2 : 2 ≤ p / m := by
        by_contra hlt2
        have hq1 : p / m ≤ 1 := by omega
        have : m * (p / m) ≤ m * 1 := Nat.mul_le_mul_left m hq1
        omega
      have hmq : p / m < m := by
        by_contra hle
        have hle' : m ≤ p / m := by omega
        have : m * m ≤ m * (p / m) := Nat.mul_le_mul_left m hle'
        omega
      have hq2 : (p / m) * (p / m) ≤ p := by
        have : (p / m) * (p / m) ≤ m * (p / m) := Nat.mul_le_mul_right _ (le_of_lt hmq)
        omega
      exact key (p / m) hq_ge2 hq2 hq_dvd

private def sigmaTable : List ℕ :=
  [1, 3, 4, 7, 6, 12, 8, 15, 13, 18,
   12, 28, 14, 24, 24, 31, 18, 39, 20, 42,
   32, 36, 24, 60, 31, 42, 40, 56, 30, 72,
   32, 63, 48, 54, 48, 91, 38, 60, 56, 90,
   42, 96, 44, 84, 78, 72, 48, 124, 57, 93,
   72, 98, 54, 120, 72, 120, 80, 90, 60, 168,
   62, 96, 104, 127, 84, 144, 68, 126, 96, 144,
   72, 195, 74, 114, 124, 140, 96, 168, 80, 186,
   121, 126, 84, 224, 108, 132, 120, 180, 90, 234,
   112, 168, 128, 144, 120, 252, 98, 171, 156, 217]

private lemma sigma_eq_table :
    ∀ k ∈ Finset.Icc 1 100, ArithmeticFunction.sigma 1 k = sigmaTable.getD (k - 1) 0 := by
  decide +kernel

private def witnessPrimes : List ℕ :=
  [5, 11, 29, 2, 47, 5, 31, 13, 379, 37,
   251, 23, 29, 67, 97, 41, 131, 11, 173, 41,
   139, 79, 103, 281, 19, 7, 53, 71, 281, 131,
   19, 3, 43, 149, 23, 347, 47, 29, 107, 107,
   47, 823, 47, 311, 547, 67, 419, 263, 379, 349,
   23, 227, 349, 19, 113, 43, 751, 1109, 3, 233,
   1987, 29, 59, 173, 389, 487, 157, 139, 641, 317,
   883, 151, 19, 1367, 73, 241, 181, 673, 13, 971,
   263, 383, 2131, 307, 1087, 211, 151, 379, 1039, 149,
   853, 487, 193, 3323, 421]

private def sigmaLowList (n p : ℕ) : List ℕ :=
  (List.range (n - 1)).map (fun i => sigmaTable.getD (n - 1 - i) 0 % p)

private def checkOneCase (n p : ℕ) : Bool :=
  let d := n - 1
  if !isPrimeBool p then false
  else if !(p ≤ 2 * n ^ 2 - n + 1) then false
  else if !(p < 2 ^ 13) then false
  else if !(2 * d * (p * p + 1) + 2 ≤ BASE) then false
  else
    let fLowList := sigmaLowList n p
    let fLow := packList fLowList
    let fPacked := fLow + BASE ^ d
    let negF := packList (fLowList.map (fun x => (p - x) % p))
    let xp := packedPowMod p d negF 13 1 BASE p
    let rows := buildRows p d negF xp d 1
    let xpd := iterFrobPacked p d rows d BASE
    if xpd != BASE then false
    else
      (List.range (d + 1)).all (fun q =>
        if isPrimeBool q && d % q == 0 then
          let r := iterFrobPacked p d rows (d / q) BASE
          checkBezout p d fPacked (subXPacked p r)
        else true)

private def checkAllCases : Bool :=
  (List.range 95).all (fun i =>
    let n := i + 6
    let p := witnessPrimes.getD i 0
    checkOneCase n p)

set_option maxRecDepth 200000 in
private theorem case_0 : checkOneCase (0 + 6) (witnessPrimes.getD 0 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_1 : checkOneCase (1 + 6) (witnessPrimes.getD 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_2 : checkOneCase (2 + 6) (witnessPrimes.getD 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_3 : checkOneCase (3 + 6) (witnessPrimes.getD 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_4 : checkOneCase (4 + 6) (witnessPrimes.getD 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_5 : checkOneCase (5 + 6) (witnessPrimes.getD 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_6 : checkOneCase (6 + 6) (witnessPrimes.getD 6 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_7 : checkOneCase (7 + 6) (witnessPrimes.getD 7 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_8 : checkOneCase (8 + 6) (witnessPrimes.getD 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_9 : checkOneCase (9 + 6) (witnessPrimes.getD 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_10 : checkOneCase (10 + 6) (witnessPrimes.getD 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_11 : checkOneCase (11 + 6) (witnessPrimes.getD 11 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_12 : checkOneCase (12 + 6) (witnessPrimes.getD 12 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_13 : checkOneCase (13 + 6) (witnessPrimes.getD 13 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_14 : checkOneCase (14 + 6) (witnessPrimes.getD 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_15 : checkOneCase (15 + 6) (witnessPrimes.getD 15 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_16 : checkOneCase (16 + 6) (witnessPrimes.getD 16 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_17 : checkOneCase (17 + 6) (witnessPrimes.getD 17 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_18 : checkOneCase (18 + 6) (witnessPrimes.getD 18 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_19 : checkOneCase (19 + 6) (witnessPrimes.getD 19 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_20 : checkOneCase (20 + 6) (witnessPrimes.getD 20 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_21 : checkOneCase (21 + 6) (witnessPrimes.getD 21 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_22 : checkOneCase (22 + 6) (witnessPrimes.getD 22 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_23 : checkOneCase (23 + 6) (witnessPrimes.getD 23 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_24 : checkOneCase (24 + 6) (witnessPrimes.getD 24 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_25 : checkOneCase (25 + 6) (witnessPrimes.getD 25 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_26 : checkOneCase (26 + 6) (witnessPrimes.getD 26 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_27 : checkOneCase (27 + 6) (witnessPrimes.getD 27 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_28 : checkOneCase (28 + 6) (witnessPrimes.getD 28 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_29 : checkOneCase (29 + 6) (witnessPrimes.getD 29 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_30 : checkOneCase (30 + 6) (witnessPrimes.getD 30 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_31 : checkOneCase (31 + 6) (witnessPrimes.getD 31 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_32 : checkOneCase (32 + 6) (witnessPrimes.getD 32 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_33 : checkOneCase (33 + 6) (witnessPrimes.getD 33 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_34 : checkOneCase (34 + 6) (witnessPrimes.getD 34 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_35 : checkOneCase (35 + 6) (witnessPrimes.getD 35 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_36 : checkOneCase (36 + 6) (witnessPrimes.getD 36 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_37 : checkOneCase (37 + 6) (witnessPrimes.getD 37 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_38 : checkOneCase (38 + 6) (witnessPrimes.getD 38 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_39 : checkOneCase (39 + 6) (witnessPrimes.getD 39 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_40 : checkOneCase (40 + 6) (witnessPrimes.getD 40 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_41 : checkOneCase (41 + 6) (witnessPrimes.getD 41 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_42 : checkOneCase (42 + 6) (witnessPrimes.getD 42 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_43 : checkOneCase (43 + 6) (witnessPrimes.getD 43 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_44 : checkOneCase (44 + 6) (witnessPrimes.getD 44 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_45 : checkOneCase (45 + 6) (witnessPrimes.getD 45 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_46 : checkOneCase (46 + 6) (witnessPrimes.getD 46 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_47 : checkOneCase (47 + 6) (witnessPrimes.getD 47 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_48 : checkOneCase (48 + 6) (witnessPrimes.getD 48 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_49 : checkOneCase (49 + 6) (witnessPrimes.getD 49 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_50 : checkOneCase (50 + 6) (witnessPrimes.getD 50 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_51 : checkOneCase (51 + 6) (witnessPrimes.getD 51 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_52 : checkOneCase (52 + 6) (witnessPrimes.getD 52 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_53 : checkOneCase (53 + 6) (witnessPrimes.getD 53 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_54 : checkOneCase (54 + 6) (witnessPrimes.getD 54 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_55 : checkOneCase (55 + 6) (witnessPrimes.getD 55 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_56 : checkOneCase (56 + 6) (witnessPrimes.getD 56 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_57 : checkOneCase (57 + 6) (witnessPrimes.getD 57 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_58 : checkOneCase (58 + 6) (witnessPrimes.getD 58 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_59 : checkOneCase (59 + 6) (witnessPrimes.getD 59 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_60 : checkOneCase (60 + 6) (witnessPrimes.getD 60 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_61 : checkOneCase (61 + 6) (witnessPrimes.getD 61 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_62 : checkOneCase (62 + 6) (witnessPrimes.getD 62 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_63 : checkOneCase (63 + 6) (witnessPrimes.getD 63 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_64 : checkOneCase (64 + 6) (witnessPrimes.getD 64 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_65 : checkOneCase (65 + 6) (witnessPrimes.getD 65 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_66 : checkOneCase (66 + 6) (witnessPrimes.getD 66 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_67 : checkOneCase (67 + 6) (witnessPrimes.getD 67 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_68 : checkOneCase (68 + 6) (witnessPrimes.getD 68 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_69 : checkOneCase (69 + 6) (witnessPrimes.getD 69 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_70 : checkOneCase (70 + 6) (witnessPrimes.getD 70 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_71 : checkOneCase (71 + 6) (witnessPrimes.getD 71 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_72 : checkOneCase (72 + 6) (witnessPrimes.getD 72 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_73 : checkOneCase (73 + 6) (witnessPrimes.getD 73 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_74 : checkOneCase (74 + 6) (witnessPrimes.getD 74 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_75 : checkOneCase (75 + 6) (witnessPrimes.getD 75 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_76 : checkOneCase (76 + 6) (witnessPrimes.getD 76 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_77 : checkOneCase (77 + 6) (witnessPrimes.getD 77 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_78 : checkOneCase (78 + 6) (witnessPrimes.getD 78 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_79 : checkOneCase (79 + 6) (witnessPrimes.getD 79 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_80 : checkOneCase (80 + 6) (witnessPrimes.getD 80 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_81 : checkOneCase (81 + 6) (witnessPrimes.getD 81 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_82 : checkOneCase (82 + 6) (witnessPrimes.getD 82 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_83 : checkOneCase (83 + 6) (witnessPrimes.getD 83 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_84 : checkOneCase (84 + 6) (witnessPrimes.getD 84 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_85 : checkOneCase (85 + 6) (witnessPrimes.getD 85 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_86 : checkOneCase (86 + 6) (witnessPrimes.getD 86 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_87 : checkOneCase (87 + 6) (witnessPrimes.getD 87 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_88 : checkOneCase (88 + 6) (witnessPrimes.getD 88 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_89 : checkOneCase (89 + 6) (witnessPrimes.getD 89 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_90 : checkOneCase (90 + 6) (witnessPrimes.getD 90 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_91 : checkOneCase (91 + 6) (witnessPrimes.getD 91 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_92 : checkOneCase (92 + 6) (witnessPrimes.getD 92 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_93 : checkOneCase (93 + 6) (witnessPrimes.getD 93 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem case_94 : checkOneCase (94 + 6) (witnessPrimes.getD 94 0) = true := by
  decide +kernel

private theorem checkAllCases_true : checkAllCases = true := by
  have hall : ∀ i < 95, checkOneCase (i + 6) (witnessPrimes.getD i 0) = true := by
    intro i hi
    interval_cases i
    · exact case_0
    · exact case_1
    · exact case_2
    · exact case_3
    · exact case_4
    · exact case_5
    · exact case_6
    · exact case_7
    · exact case_8
    · exact case_9
    · exact case_10
    · exact case_11
    · exact case_12
    · exact case_13
    · exact case_14
    · exact case_15
    · exact case_16
    · exact case_17
    · exact case_18
    · exact case_19
    · exact case_20
    · exact case_21
    · exact case_22
    · exact case_23
    · exact case_24
    · exact case_25
    · exact case_26
    · exact case_27
    · exact case_28
    · exact case_29
    · exact case_30
    · exact case_31
    · exact case_32
    · exact case_33
    · exact case_34
    · exact case_35
    · exact case_36
    · exact case_37
    · exact case_38
    · exact case_39
    · exact case_40
    · exact case_41
    · exact case_42
    · exact case_43
    · exact case_44
    · exact case_45
    · exact case_46
    · exact case_47
    · exact case_48
    · exact case_49
    · exact case_50
    · exact case_51
    · exact case_52
    · exact case_53
    · exact case_54
    · exact case_55
    · exact case_56
    · exact case_57
    · exact case_58
    · exact case_59
    · exact case_60
    · exact case_61
    · exact case_62
    · exact case_63
    · exact case_64
    · exact case_65
    · exact case_66
    · exact case_67
    · exact case_68
    · exact case_69
    · exact case_70
    · exact case_71
    · exact case_72
    · exact case_73
    · exact case_74
    · exact case_75
    · exact case_76
    · exact case_77
    · exact case_78
    · exact case_79
    · exact case_80
    · exact case_81
    · exact case_82
    · exact case_83
    · exact case_84
    · exact case_85
    · exact case_86
    · exact case_87
    · exact case_88
    · exact case_89
    · exact case_90
    · exact case_91
    · exact case_92
    · exact case_93
    · exact case_94
  unfold checkAllCases
  rw [List.all_eq_true]
  intro i hi
  exact hall i (List.mem_range.mp hi)

private lemma sigmaPoly_eq_monic_add {n p : ℕ} (hn6 : 6 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hpB : p ≤ BASE) :
    sigmaPoly n p = X ^ (n - 1) + toPoly p (n - 1) (packList (sigmaLowList n p)) := by
  have hlen : (sigmaLowList n p).length = n - 1 := by simp [sigmaLowList]
  have hL : ∀ x ∈ sigmaLowList n p, x < p := by
    intro x hx
    simp only [sigmaLowList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact Nat.mod_lt _ hp0
  obtain ⟨_, htp⟩ := packList_spec (p := p) hpB hp0 (sigmaLowList n p) hL
  rw [hlen] at htp
  rw [htp]
  unfold sigmaPoly
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  rw [h1, Nat.cast_one, map_one, one_mul]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_range] at hi₁ hi₂; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨n - k, by simp only [Finset.mem_range]; omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hk_mem : n - i ∈ Finset.Icc 1 100 := by simp only [Finset.mem_Icc]; omega
    rw [sigma_eq_table (n - i) hk_mem]
    have hget : (sigmaLowList n p).getD i 0 = sigmaTable.getD (n - 1 - i) 0 % p := by
      simp [sigmaLowList, hi]
    rw [hget, ZMod.natCast_mod, show n - (n - i) = i by omega, show n - i - 1 = n - 1 - i by omega]

private lemma toPoly_natDegree_lt {p k x : ℕ} (hk : 1 ≤ k) :
    (toPoly p k x).degree < (k : WithBot ℕ) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    simp only [toPoly]
    cases k with
    | zero =>
      simp only [toPoly, mul_zero, add_zero]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast)
    | succ k' =>
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_cast)
      · have h1 := ih (x := x / BASE) (by omega)
        have hX := Polynomial.degree_X_le (R := ZMod p)
        have hmul := Polynomial.degree_mul_le (X : (ZMod p)[X]) (toPoly p (k' + 1) (x / BASE))
        have hle1 : X.degree + (toPoly p (k' + 1) (x / BASE)).degree ≤
            1 + (toPoly p (k' + 1) (x / BASE)).degree := add_le_add hX le_rfl
        have hle2 : (1 : WithBot ℕ) + (toPoly p (k' + 1) (x / BASE)).degree ≤ 1 + ((k' : ℕ) : WithBot ℕ) := by
          apply add_le_add le_rfl
          rcases hd : (toPoly p (k' + 1) (x / BASE)).degree with _ | n
          · exact bot_le
          · rw [hd] at h1
            have hn : n < k' + 1 := WithBot.coe_lt_coe.mp h1
            exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hn)
        have hlt : (1 : WithBot ℕ) + ((k' : ℕ) : WithBot ℕ) < ((k' + 2 : ℕ) : WithBot ℕ) := by
          norm_cast; omega
        exact lt_of_le_of_lt (le_trans hmul (le_trans hle1 hle2)) hlt

private lemma checkOneCase_sound {n p : ℕ} (hn6 : 6 ≤ n) (hn100 : n ≤ 100)
    (hchk : checkOneCase n p = true) :
    p.Prime ∧ p ≤ 2 * n ^ 2 - n + 1 ∧ Irreducible (sigmaPoly n p) := by
  unfold checkOneCase at hchk
  set d := n - 1
  have hd2 : 2 ≤ d := by omega
  have hp_bool : isPrimeBool p = true := by
    by_contra h; simp [h] at hchk
  have hp : p.Prime := isPrimeBool_spec hp_bool
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hp_le : p ≤ 2 * n ^ 2 - n + 1 := by
    by_contra h; simp [hp_bool, h] at hchk
  have hp_lt : p < 2 ^ 13 := by
    by_contra h; simp [checkOneCase, hp_bool, hp_le, h] at hchk
    exact h hchk.1
  have hbound2 : 2 * d * (p * p + 1) + 2 ≤ BASE := by
    by_contra h; simp [hp_bool, hp_le, hp_lt, h] at hchk
  have hbound : 2 * d * (p * p + 1) + 1 ≤ BASE := by omega
  have hpB : p ≤ BASE := by unfold BASE; omega
  simp only [hp_bool, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp_le, hp_lt, hbound2,
    decide_true, Bool.not_true] at hchk
  set fLowList := sigmaLowList n p
  set fLow := packList fLowList
  set fPacked := fLow + BASE ^ d
  set negF := packList (fLowList.map (fun x => (p - x) % p))
  set xp := packedPowMod p d negF 13 1 BASE p
  set rows := buildRows p d negF xp d 1
  set xpd := iterFrobPacked p d rows d BASE
  have hxpd_eq : xpd = BASE := by
    by_contra h
    have hne : (xpd != BASE) = true := by simp [h]
    simp [hne] at hchk
  simp only [hxpd_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    decide_true, Bool.not_true] at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  have hf_eq : sigmaPoly n p = X ^ d + toPoly p d fLow :=
    sigmaPoly_eq_monic_add hn6 hn100 hp0 hpB
  have hdeg_low : (toPoly p d fLow).degree < (X ^ d : (ZMod p)[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact toPoly_natDegree_lt (by omega)
  have hf_monic : (sigmaPoly n p).Monic := by
    rw [hf_eq]
    exact (Polynomial.monic_X_pow d).add_of_left hdeg_low
  have hf_deg : (sigmaPoly n p).natDegree = d := by
    rw [hf_eq, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_low, Polynomial.natDegree_X_pow]
  have hfLowList_len : fLowList.length = d := by simp [fLowList, sigmaLowList, d]
  have hfLowList_lt : ∀ x ∈ fLowList, x < p := by
    intro x hx
    simp only [fLowList, sigmaLowList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact Nat.mod_lt _ hp0
  obtain ⟨hfLow_sm, hfLow_tp⟩ := packList_spec (p := p) hpB hp0 fLowList hfLowList_lt
  rw [hfLowList_len] at hfLow_sm hfLow_tp
  have hnegList_lt : ∀ x ∈ fLowList.map (fun x => (p - x) % p), x < p := by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.mod_lt _ hp0
  obtain ⟨hnegF_sm, hnegF_tp⟩ := packList_spec (p := p) hpB hp0 _ hnegList_lt
  rw [List.length_map, hfLowList_len] at hnegF_sm hnegF_tp
  have hneg_eq : toPoly p d negF = - toPoly p d fLow := by
    rw [hnegF_tp, hfLow_tp, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    have hi' : i < fLowList.length := by omega
    have hget : (fLowList.map (fun x => (p - x) % p)).getD i 0 = (p - fLowList.getD i 0) % p := by
      simp [List.getD_eq_getElem?_getD, hi']
    have hle : fLowList.getD i 0 ≤ p := by
      have : fLowList.getD i 0 = fLowList[i]'hi' := by simp [List.getD_eq_getElem?_getD, hi']
      rw [this]; exact le_of_lt (hfLowList_lt _ (List.getElem_mem hi'))
    rw [hget, ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, map_neg, neg_mul]
  have hf_dvd_neg : sigmaPoly n p ∣ X ^ d - toPoly p d negF := by
    rw [hneg_eq, sub_neg_eq_add, ← hf_eq]
  have h1_sm : SmallLanes p d 1 := smallLanes_one p d hp.one_lt (by omega)
  have hB_sm : SmallLanes p d BASE := smallLanes_base p d hp.one_lt hd2
  obtain ⟨hxp_sm, hxp_dvd_raw⟩ := packedPowMod_spec hp0 hpB hbound hnegF_sm hf_dvd_neg 13 1 BASE p hp_lt h1_sm hB_sm
  rw [toPoly_one p d (by omega), one_mul, toPoly_base p d hd2] at hxp_dvd_raw
  obtain ⟨hrows_len, hrows_spec⟩ := buildRows_spec hp0 hpB hbound hnegF_sm hf_dvd_neg hxp_sm hxp_dvd_raw d 0 1 h1_sm
    (by simp [toPoly_one p d (by omega)])
  have hrows_spec' : ∀ i (hi : i < rows.length),
      SmallLanes p d (rows[i]'hi) ∧ sigmaPoly n p ∣ X ^ (p * i) - toPoly p d (rows[i]'hi) := by
    simpa using hrows_spec
  obtain ⟨_, hxpd_dvd⟩ := iterFrobPacked_spec hpB hbound rows hrows_len hrows_spec' d 0 BASE hB_sm
    (by simp [toPoly_base p d hd2])
  rw [zero_add] at hxpd_dvd
  erw [show iterFrobPacked p d rows d BASE = BASE from hxpd_eq, toPoly_base p d hd2] at hxpd_dvd
  have h1_sm1 : SmallLanes p 1 1 := smallLanes_one p 1 hp.one_lt le_rfl
  obtain ⟨hBd_sm, hBd_tp⟩ := toPoly_mul_base_pow (p := p) (r := d) hp0 h1_sm1
  simp only [one_mul, toPoly_one p 1 le_rfl, mul_one] at hBd_sm hBd_tp
  have hfLow_sm' : SmallLanes p (d + 1) fLow := smallLanes_weaken hp0 (by omega) hfLow_sm
  have hfPacked_sm : SmallLanes p (d + 1) fPacked := by
    have hlt : fLow < BASE ^ d := smallLanes_lt_base_pow hpB hfLow_sm
    have : ∀ k a, a < BASE ^ k → SmallLanes p k a → SmallLanes p (k + 1) (a + BASE ^ k) := by
      intro k; induction k with
      | zero =>
        intro a ha _
        have ha0 : a = 0 := by simpa using ha
        subst ha0; simpa using h1_sm1
      | succ k ih =>
        intro a ha hsa
        have hmod : (a + BASE ^ (k + 1)) % BASE = a % BASE := by
          rw [pow_succ', add_comm, Nat.mul_add_mod]
        have hdiv : (a + BASE ^ (k + 1)) / BASE = a / BASE + BASE ^ k := by
          rw [pow_succ', add_comm, Nat.mul_add_div base_pos, add_comm]
        have hlt' : a / BASE < BASE ^ k := by
          rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
        exact ⟨by rw [hmod]; exact hsa.1, by rw [hdiv]; exact ih (a / BASE) hlt' hsa.2⟩
    exact this d fLow hlt hfLow_sm
  have hfPacked_tp : toPoly p (d + 1) fPacked = sigmaPoly n p := by
    have hadd_b : p + p ≤ BASE := by nlinarith
    have hBd_sm' : SmallLanes p (d + 1) (BASE ^ d) := by simpa [Nat.add_comm] using hBd_sm
    have hBd_tp' : toPoly p (d + 1) (BASE ^ d) = X ^ d := by simpa [Nat.add_comm] using hBd_tp
    obtain ⟨_, htp_sum⟩ := toPoly_add (p := p) hadd_b hfLow_sm' hBd_sm'
    rw [htp_sum, toPoly_weaken (by omega) hfLow_sm, hBd_tp', hf_eq, add_comm]
  refine ⟨hp, hp_le, rabin_irreducible hf_monic hf_deg (by omega) hxpd_dvd ?_⟩
  intro q hq hqd
  have hq_le : q ≤ d := Nat.le_of_dvd (by omega) hqd
  have hq_bool : isPrimeBool q = true := by
    have : ∀ m ≤ 100, m.Prime → isPrimeBool m = true := by decide +kernel
    exact this q (by omega) hq
  have hq_chk := hchk q (by omega)
  have hmod0 : (d % q == 0) = true := by simp [Nat.mod_eq_zero_of_dvd hqd]
  simp only [hq_bool, hmod0, Bool.and_self, ↓reduceIte] at hq_chk
  set r := iterFrobPacked p d rows (d / q) BASE
  obtain ⟨hr_sm, hr_dvd⟩ := iterFrobPacked_spec hpB hbound rows hrows_len hrows_spec' (d / q) 0 BASE hB_sm
    (by simp [toPoly_base p d hd2])
  rw [zero_add] at hr_dvd
  obtain ⟨hg_sm, hg_tp⟩ := subXPacked_spec hp0 hpB hd2 hr_sm
  have hcop := checkBezout_spec hp0 hpB hbound2 (by omega) hfPacked_sm hg_sm hq_chk
  rw [hfPacked_tp, hg_tp] at hcop
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨w, hw⟩ := hr_dvd
  refine ⟨u - v * w, v, ?_⟩
  have hdiff : X ^ (p ^ (d / q)) - X = (toPoly p d r - X) + sigmaPoly n p * w := by
    have : X ^ (p ^ (d / q)) - toPoly p d r = sigmaPoly n p * w := hw
    linear_combination this
  rw [hdiff]
  linear_combination huv

private theorem main : OMA.R_oeis_a385676_R1.H1 := by
  intro n hn6 hn100
  have h := checkAllCases_true
  unfold checkAllCases at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hi := h (n - 6) (by omega)
  rw [show n - 6 + 6 = n by omega] at hi
  exact ⟨witnessPrimes.getD (n - 6) 0, checkOneCase_sound hn6 hn100 hi⟩

end OMA.P_oeis_a385676_R1_H1

theorem OMA.solution : OMA.R_oeis_a385676_R1.H1 := OMA.P_oeis_a385676_R1_H1.main
