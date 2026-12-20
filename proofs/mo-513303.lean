import OMAStatements.S_mo_513303

open scoped Classical
open OMA.S_mo_513303

namespace OMA.P_mo_513303

noncomputable section

/-- Invert the upper-set sum using the incidence algebra of a finite ordered set. -/
lemma upperSum {A : Type} [PartialOrder A] [OrderTop A] [Fintype A]
    (t : A → ℂ) : ∃ w : A → ℂ, ∀ a, (∑ b : A, if a ≤ b then w b else 0) = t a := by
  classical
  let : LocallyFiniteOrder A := Fintype.toLocallyFiniteOrder
  let v : IncidenceAlgebra ℂ A :=
    ⟨fun a b => if b = ⊤ then t a else 0, by
      intro a b hab
      exact if_neg fun hb => hab (by rw [hb]; exact le_top)⟩
  let u := IncidenceAlgebra.mu ℂ * v
  have hu : IncidenceAlgebra.zeta ℂ * u = v := by
    simp [u, ← mul_assoc, IncidenceAlgebra.zeta_mul_mu]
  refine ⟨fun b => u b ⊤, fun a => ?_⟩
  have ha := congrArg (fun f : IncidenceAlgebra ℂ A => f a ⊤) hu
  rw [IncidenceAlgebra.mul_apply] at ha
  change _ = (if (⊤ : A) = ⊤ then t a else 0) at ha
  rw [if_pos rfl] at ha
  rw [← ha, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext b
    simp
  · intro b hb
    rw [IncidenceAlgebra.zeta_of_le ((Finset.mem_Icc.mp hb).1), one_mul]

/-- Average the subgroup indicators over conjugation to get permutation characters. -/
lemma expand {G : Type} [Group G] [Finite G] (f : Subgroup G → ℂ)
    (hf : ∀ (x : G) (H : Subgroup G), f (H.map (MulAut.conj x).toMonoidHom) = f H) :
    ∃ c : Subgroup G → ℂ, ∀ g, (∑' H, c H * permCharacter H g) = f (Subgroup.zpowers g) := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Subgroup G)
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hH (H : Subgroup G) : (Nat.card H : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨w, hw⟩ := upperSum f
  refine ⟨fun H => w H * (Nat.card H : ℂ) / (Nat.card G : ℂ), fun g => ?_⟩
  simp only [permCharacter, tsum_fintype]
  calc
    (∑ H : Subgroup G, w H * (Nat.card H : ℂ) / (Nat.card G : ℂ) *
        ((∑ x : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0) / (Nat.card H : ℂ))) =
        ∑ H : Subgroup G, (∑ x : G, if x⁻¹ * g * x ∈ H then w H else 0) /
          (Nat.card G : ℂ) := by
      apply Finset.sum_congr rfl
      intro H _
      rw [show (∑ x : G, if x⁻¹ * g * x ∈ H then w H else 0) =
          w H * (∑ x : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0) by
        simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]]
      field_simp
    _ = (∑ x : G, f (Subgroup.zpowers (x⁻¹ * g * x))) / (Nat.card G : ℂ) := by
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      simpa only [Subgroup.zpowers_le] using hw (Subgroup.zpowers (x⁻¹ * g * x))
    _ = f (Subgroup.zpowers g) := by
      have heq (x : G) : f (Subgroup.zpowers (x⁻¹ * g * x)) = f (Subgroup.zpowers g) := by
        simpa only [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
          using hf x⁻¹ (Subgroup.zpowers g)
      simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
      field_simp

/-- Expand each power pullback of the splitting condition using the same characters. -/
lemma weights {G : Type} [Group G] [Finite G] (C : Set (Subgroup G))
    (hC : ∀ (x : G) (H : Subgroup G), H.map (MulAut.conj x).toMonoidHom ∈ C ↔ H ∈ C) :
    ∃ c : ℕ → Subgroup G → ℂ, ∀ n g,
      (∑' H, c (n % Nat.card G) H * permCharacter H g) = splittingWeight C (g ^ n) := by
  classical
  have hexpand (n : ℕ) :
      ∃ b : Subgroup G → ℂ, ∀ g,
        (∑' H, b H * permCharacter H g) = splittingWeight C (g ^ n) := by
    let t : Subgroup G → ℂ := fun H =>
      if Subgroup.closure (Set.range (fun h : H => (h : G) ^ n)) ∈ C then 1 else 0
    have ht {g : G} :
        Subgroup.closure (Set.range (fun h : Subgroup.zpowers g => (h : G) ^ n)) =
          Subgroup.zpowers (g ^ n) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro _ ⟨h, rfl⟩
        obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp h.property
        refine Subgroup.mem_zpowers_iff.mpr ⟨a, ?_⟩
        calc
          (g ^ n) ^ a = (g ^ a) ^ n := by
            rw [← zpow_natCast g n, ← zpow_natCast (g ^ a) n]
            rw [← zpow_mul, ← zpow_mul, mul_comm (n : ℤ) a]
          _ = (h : G) ^ n := by rw [ha]
      · rw [Subgroup.zpowers_le]
        exact Subgroup.subset_closure ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩
    obtain ⟨b, hb⟩ := expand t (by
      intro x H
      unfold t
      rw [show Set.range (fun h : H.map (MulAut.conj x).toMonoidHom => (h : G) ^ n) =
          (MulAut.conj x).toMonoidHom '' Set.range (fun h : H => (h : G) ^ n) by
        ext y
        constructor
        · rintro ⟨h, rfl⟩
          obtain ⟨z, hz, hz'⟩ := Subgroup.mem_map.mp h.property
          exact ⟨z ^ n, ⟨⟨z, hz⟩, rfl⟩, by rw [map_pow, hz']⟩
        · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
          refine ⟨⟨_, Subgroup.mem_map.mpr ⟨h, h.property, rfl⟩⟩, ?_⟩
          exact (map_pow (MulAut.conj x).toMonoidHom (h : G) n).symm]
      rw [← MonoidHom.map_closure, hC])
    refine ⟨b, fun g => ?_⟩
    simpa only [t, ht, splittingWeight] using hb g
  choose c hc using hexpand
  refine ⟨c, fun n g => ?_⟩
  rw [hc, pow_mod_natCard]

variable {bad : Finset Nat.Primes}

def primePower (s : ℂ) (p : GoodPrime bad) : ℂ := (p.val.val : ℂ) ^ (-s)

lemma power_bound {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : GoodPrime bad => ‖primePower s p‖) ∧
      ∀ p : GoodPrime bad, ‖primePower s p‖ ≤ 1 / 2 := by
  have norm_eq (p : GoodPrime bad) :
      ‖primePower s p‖ = (p.val.val : ℝ) ^ (-s.re) := by
    simp [primePower, Complex.norm_natCast_cpow_of_pos p.val.property.pos]
  refine ⟨?_, fun p => ?_⟩
  · simp only [norm_eq]
    exact (Real.summable_nat_rpow.mpr (show -s.re < -1 by linarith)).comp_injective
      (Nat.Primes.coe_nat_injective.comp Subtype.val_injective)
  · have hp : (2 : ℝ) ≤ p.val.val := by exact_mod_cast p.val.property.two_le
    rw [norm_eq]
    calc
      (p.val.val : ℝ) ^ (-s.re) ≤ (p.val.val : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ 1 / 2 := by simpa only [Real.rpow_neg_one, one_div] using one_div_le_one_div_of_le (by norm_num) hp

/-- A product of two geometric series and the sum of prime weights bounds the expansion. -/
lemma weighted_summable {P : Type} (x : P → ℂ)
    (hx : Summable fun p => ‖x p‖) (hx' : ∀ p, ‖x p‖ ≤ 1 / 2)
    (a : ℕ × (ℕ × P) → ℂ) (M : ℝ) (ha : ∀ z, ‖a z‖ ≤ M) :
    Summable fun z : ℕ × (ℕ × P) =>
      ‖a z * x z.2.2 ^ ((z.1 + 1) * (z.2.1 + 1))‖ := by
  have hg : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hgn (i : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ i := by positivity
  have hgp := hg.mul_of_nonneg hx hgn (fun _ => norm_nonneg _)
  have hmajor := (hg.mul_of_nonneg hgp hgn (fun _ => by positivity)).mul_left M
  apply hmajor.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨i, k, p⟩
  have hM := (norm_nonneg (a (i, k, p))).trans (ha (i, k, p))
  have he : i + k + 1 ≤ (i + 1) * (k + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [norm_mul, norm_pow]
  calc
    ‖a (i, k, p)‖ * ‖x p‖ ^ ((i + 1) * (k + 1)) ≤ M * ‖x p‖ ^ (i + k + 1) :=
      mul_le_mul (ha _) (pow_le_pow_of_le_one (norm_nonneg _) (by linarith [hx' p]) he)
        (by positivity) hM
    _ = M * (‖x p‖ ^ i * (‖x p‖ ^ k * ‖x p‖)) := by simp [pow_add, mul_assoc]
    _ ≤ M * ((1 / 2 : ℝ) ^ i * ((1 / 2 : ℝ) ^ k * ‖x p‖)) := by
      gcongr <;> exact hx' p

def mobius (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)

lemma norm_mobius_le (n : ℕ) : ‖mobius n‖ ≤ 1 := by
  rw [mobius, Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma mobius_cancellation (m : ℕ) :
    (∑ q ∈ m.divisorsAntidiagonal, mobius q.1) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f m)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hq' := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hq
  simp [mobius, ArithmeticFunction.zeta_apply_ne hq']

def kernel {G : Type} [Group G] (C : Set (Subgroup G))
    (g : G) (x : ℂ) (i k : ℕ) : ℂ :=
  mobius (i + 1) / (((i + 1) * (k + 1) : ℕ) : ℂ) *
    (splittingWeight C (g ^ ((i + 1) * (k + 1))) * x ^ ((i + 1) * (k + 1)))

/-- Group the local terms by the product of their positive indices and cancel by Möbius inversion. -/
lemma cancel_kernel {G : Type} [Group G] (C : Set (Subgroup G)) (g : G) (x : ℂ)
    (h : Summable fun q : ℕ × ℕ => kernel C g x q.1 q.2) :
    (∑' q : ℕ × ℕ, kernel C g x q.1 q.2) = splittingWeight C g * x := by
  let e := sigmaAntidiagonalEquivProd.trans (Equiv.pnatEquivNat.prodCongr Equiv.pnatEquivNat)
  let f (m : ℕ+) (q : Nat.divisorsAntidiagonal m) : ℂ :=
    mobius q.val.1 * (splittingWeight C (g ^ (m : ℕ)) * x ^ (m : ℕ) / ((m : ℕ) : ℂ))
  have hreindex (q : (m : ℕ+) × Nat.divisorsAntidiagonal m) :
      kernel C g x (e q).1 (e q).2 = f q.1 q.2 := by
    rcases q with ⟨m, q⟩
    have ha : (e ⟨m, q⟩).1 + 1 = q.val.1 := by
      change (divisorsAntidiagonalFactors m q).1.natPred + 1 = q.val.1
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
        (Nat.left_ne_zero_of_mem_divisorsAntidiagonal q.property))
    have hb : (e ⟨m, q⟩).2 + 1 = q.val.2 := by
      change (divisorsAntidiagonalFactors m q).2.natPred + 1 = q.val.2
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
        (Nat.right_ne_zero_of_mem_divisorsAntidiagonal q.property))
    simp only [kernel, ha, hb, (Nat.mem_divisorsAntidiagonal.mp q.property).1, f]
    ring
  have hf : Summable fun q : (m : ℕ+) × Nat.divisorsAntidiagonal m => f q.1 q.2 :=
    (e.summable_iff.mpr h).congr hreindex
  calc
    (∑' q : ℕ × ℕ, kernel C g x q.1 q.2) =
        ∑' q : (m : ℕ+) × Nat.divisorsAntidiagonal m, f q.1 q.2 := by
      rw [← e.tsum_eq (fun q : ℕ × ℕ => kernel C g x q.1 q.2)]
      exact tsum_congr hreindex
    _ = ∑' m : ℕ+, ∑' q : Nat.divisorsAntidiagonal m, f m q := hf.tsum_sigma
    _ = splittingWeight C g * x := by
      have hinner (m : ℕ+) :
          (∑' q : Nat.divisorsAntidiagonal m, f m q) =
          (if (m : ℕ) = 1 then 1 else 0) *
            (splittingWeight C (g ^ (m : ℕ)) * x ^ (m : ℕ) / ((m : ℕ) : ℂ)) := by
        simp only [f, tsum_fintype, Finset.univ_eq_attach, ← Finset.sum_mul]
        rw [Finset.sum_attach _ (fun q : ℕ × ℕ => mobius q.1), mobius_cancellation]
      simp_rw [hinner]
      rw [tsum_eq_single (1 : ℕ+)]
      · simp
      · intro m hm
        have hm' : (m : ℕ) ≠ 1 := fun he => hm (Subtype.ext he)
        rw [if_neg hm', zero_mul]

lemma analytic_formula {G : Type} [Group G] [Finite G] (F : GoodPrime bad → G)
    (C : Set (Subgroup G)) (c : ℕ → Subgroup G → ℂ)
    (hc : ∀ n g, (∑' H, c (n % Nat.card G) H * permCharacter H g) = splittingWeight C (g ^ n))
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun i => ‖formulaTerm F c s i‖) ∧
      primeZeta F C s = ∑' i, formulaTerm F c s i := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  let P := GoodPrime bad
  let x : P → ℂ := primePower s
  obtain ⟨hx, hx'⟩ := power_bound (bad := bad) hs
  let B (z : ℕ × (ℕ × P)) := kernel C (F z.2.2) (x z.2.2) z.1 z.2.1
  have hBnorm : Summable (fun z => ‖B z‖) := by
    let a (z : ℕ × (ℕ × P)) :=
      mobius (z.1 + 1) / (((z.1 + 1) * (z.2.1 + 1) : ℕ) : ℂ) *
        splittingWeight C (F z.2.2 ^ ((z.1 + 1) * (z.2.1 + 1)))
    have ha (z) : ‖a z‖ ≤ 1 := by
      have hd : (1 : ℝ) ≤ ((z.1 + 1) * (z.2.1 + 1) : ℕ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity) :
          1 ≤ (z.1 + 1) * (z.2.1 + 1))
      have hm := norm_mobius_le (z.1 + 1)
      simp only [a, norm_mul, norm_div, Complex.norm_natCast, splittingWeight]
      split_ifs
      · simp only [norm_one, mul_one]
        exact (div_le_one (by linarith)).mpr (hm.trans hd)
      · simp
    apply (weighted_summable x hx hx' a 1 ha).congr
    intro z
    simp only [B, kernel, a, mul_assoc]
  have hB := hBnorm.of_norm
  let L (i : ℕ) (H : Subgroup G) (q : ℕ × P) : ℂ :=
    permCharacter H (F q.2 ^ (q.1 + 1)) * x q.2 ^ ((i + 1) * (q.1 + 1)) /
      ((q.1 + 1 : ℕ) : ℂ)
  have hL (i H) : Summable (L i H) := by
    obtain ⟨M, hM⟩ := (Set.finite_range (permCharacter H)).isBounded.exists_norm_le
    let a (z : ℕ × (ℕ × P)) :=
      permCharacter H (F z.2.2 ^ (z.2.1 + 1)) / ((z.2.1 + 1 : ℕ) : ℂ)
    have ha (z) : ‖a z‖ ≤ M := by
      simp only [a, norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast (Nat.succ_pos z.2.1))).trans
        (hM _ ⟨_, rfl⟩)
    refine ((weighted_summable x hx hx' a M ha).of_norm.prod_factor i).congr (fun q => ?_)
    simp only [L, a]
    ring
  have hlog (i H) : logArtin F H (((i + 1 : ℕ) : ℂ) * s) = ∑' q, L i H q := by
    unfold logArtin
    apply tsum_congr
    intro q
    simp only [L, x, primePower, ← mul_neg, Complex.cpow_nat_mul, ← pow_mul]
  have hrow (i : ℕ) : formulaTerm F c s i = ∑' q, B (i, q) := by
    unfold formulaTerm
    simp only [hlog, tsum_fintype]
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun H _ => (hL i H).mul_left _)]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro q
    simp only [L, B, kernel]
    have hchar := hc (i + 1) (F q.2 ^ (q.1 + 1))
    simp only [tsum_fintype, ← pow_mul, mul_comm (q.1 + 1) (i + 1)] at hchar
    have hsum :
        (∑ H : Subgroup G, c ((i + 1) % Nat.card G) H *
            (permCharacter H (F q.2 ^ (q.1 + 1)) *
              x q.2 ^ ((i + 1) * (q.1 + 1)) / ((q.1 + 1 : ℕ) : ℂ))) =
          splittingWeight C (F q.2 ^ ((i + 1) * (q.1 + 1))) *
            (x q.2 ^ ((i + 1) * (q.1 + 1)) / ((q.1 + 1 : ℕ) : ℂ)) := by
      rw [← hchar, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro H _
      ring
    rw [hsum, mobius, Nat.cast_mul]
    ring
  constructor
  · refine hBnorm.prod.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    rw [hrow]
    exact norm_tsum_le_tsum_norm (hBnorm.prod_factor i)
  · let e : P × (ℕ × ℕ) ≃ ℕ × (ℕ × P) :=
      { toFun := fun z => (z.2.1, z.2.2, z.1)
        invFun := fun z => (z.2.2, z.1, z.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he : Summable (B ∘ e) := e.summable_iff.mpr hB
    simp_rw [hrow]
    rw [← hB.tsum_prod, ← e.tsum_eq B]
    change _ = ∑' z, (B ∘ e) z
    rw [he.tsum_prod]
    unfold primeZeta
    apply tsum_congr
    intro p
    symm
    exact cancel_kernel C (F p) (x p) (he.prod_factor p)

end

end OMA.P_mo_513303

theorem OMA.solution : type_of% @OMA.S_mo_513303.main := by
  intro L _ _ _ C hC
  obtain ⟨c, hc⟩ := OMA.P_mo_513303.weights C hC
  exact ⟨c, fun _ D s hs => OMA.P_mo_513303.analytic_formula D.frobenius C c hc s hs⟩
