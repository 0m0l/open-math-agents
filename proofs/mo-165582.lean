import OMAStatements.S_mo_165582

open CategoryTheory OMA.S_mo_165582

namespace OMA.P_mo_165582

/-! ## Section 1: Characteristic 2 field `k = Frac(𝔽₂[x₀, x₁, ...])` and `kSq` -/

abbrev Poly := MvPolynomial ℕ (ZMod 2)
abbrev k := FractionRing Poly

lemma two_eq_zero_poly : (2 : Poly) = 0 := by
  have h : MvPolynomial.C (2 : ZMod 2) = (0 : Poly) := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  rw [← map_ofNat (MvPolynomial.C : ZMod 2 →+* Poly) 2]
  exact h

lemma two_eq_zero_k : (2 : k) = 0 := by
  have h := congrArg (algebraMap Poly k) two_eq_zero_poly
  rw [map_ofNat, map_zero] at h
  exact h

lemma add_self_k (x : k) : x + x = 0 := by
  have h : (2 : k) * x = 0 := by rw [two_eq_zero_k, zero_mul]
  simpa [two_mul] using h

lemma neg_eq_self_k (x : k) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_k]

lemma add_self_poly (p : Poly) : p + p = 0 := by
  have h : (2 : Poly) * p = 0 := by rw [two_eq_zero_poly, zero_mul]
  simpa [two_mul] using h

lemma add_sq_poly (p q : Poly) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h : (p + q) ^ 2 = p ^ 2 + (p * q + p * q) + q ^ 2 := by ring
  rw [h, add_self_poly, add_zero]

lemma add_sq_k (x y : k) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [h, add_self_k, add_zero]

/-- The subfield `k²` of squares in `k`. -/
noncomputable def kSq : Subfield k where
  carrier := Set.range (fun x : k => x ^ 2)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, mul_pow a b 2⟩
  one_mem' := ⟨1, one_pow 2⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, add_sq_k a b⟩
  zero_mem' := ⟨0, zero_pow (by norm_num)⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a, by rw [neg_eq_self_k]⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, inv_pow a 2⟩

lemma sq_mem_kSq (x : k) : x ^ 2 ∈ kSq := ⟨x, rfl⟩

/-- Frobenius endomorphism `p ↦ p ^ 2` on `Poly`. -/
noncomputable def sqHomPoly : Poly →+* Poly where
  toFun p := p ^ 2
  map_one' := one_pow 2
  map_mul' p q := mul_pow p q 2
  map_zero' := zero_pow (by norm_num)
  map_add' p q := add_sq_poly p q

private lemma sq_poly_eq_sum (p : Poly) :
    p ^ 2 = ∑ d ∈ p.support, MvPolynomial.monomial (2 • d) ((p.coeff d) ^ 2) := by
  conv_lhs => rw [p.as_sum]
  change sqHomPoly (∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (MvPolynomial.monomial d (p.coeff d)) ^ 2 = _
  rw [sq, MvPolynomial.monomial_mul, two_smul, sq]

private lemma coeff_sq_poly_mul_X (p : Poly) (n : ℕ) (e : ℕ →₀ ℕ) :
    (p ^ 2 * MvPolynomial.X n).coeff e =
      ∑ d ∈ p.support, if 2 • d + Finsupp.single n 1 = e then (p.coeff d) ^ 2 else 0 := by
  rw [sq_poly_eq_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial]

/-- The indeterminates `X n` are linearly independent over `k²` inside `k`. -/
lemma X_linearIndependent_kSq :
    LinearIndependent kSq (fun n : ℕ => algebraMap Poly k (MvPolynomial.X n)) := by
  rw [linearIndependent_iff]
  intro c hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  have hsq : ∀ n : ℕ, ∃ a : k, a ^ 2 = (c n : k) := fun n => (c n).2
  choose a ha using hsq
  have hfrac : ∀ n : ℕ, ∃ p q : Poly, q ≠ 0 ∧ a n * algebraMap Poly k q = algebraMap Poly k p := by
    intro n
    obtain ⟨⟨p, ⟨q, hq⟩⟩, h⟩ := IsLocalization.surj (nonZeroDivisors Poly) (a n)
    exact ⟨p, q, mem_nonZeroDivisors_iff_ne_zero.mp hq, h⟩
  choose p q hq hpq using hfrac
  let Q : Poly := ∏ n ∈ c.support, q n
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hq n
  let r : ℕ → Poly := fun n =>
    if hn : n ∈ c.support then p n * ∏ m ∈ c.support.erase n, q m else 0
  have hr : ∀ n ∈ c.support, a n * algebraMap Poly k Q = algebraMap Poly k (r n) := by
    intro n hn
    simp only [r, dif_pos hn, Q]
    rw [← Finset.mul_prod_erase c.support q hn, map_mul, ← mul_assoc, hpq n, ← map_mul]
  have hsum_k :
      algebraMap Poly k (∑ n ∈ c.support, (r n) ^ 2 * MvPolynomial.X n) = 0 := by
    rw [map_sum]
    have hmul := congrArg (fun x : k => (algebraMap Poly k Q) ^ 2 * x) hc
    simp only [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun n hn => ?_
    change algebraMap Poly k ((r n) ^ 2 * MvPolynomial.X n) =
      (algebraMap Poly k Q) ^ 2 * ((c n : k) * algebraMap Poly k (MvPolynomial.X n))
    rw [map_mul, map_pow, ← hr n hn, mul_pow, ha n]
    ring
  have hsum_poly : ∑ n ∈ c.support, (r n) ^ 2 * MvPolynomial.X n = 0 :=
    (IsFractionRing.injective Poly k) (by rw [hsum_k, map_zero])
  have hr_zero : ∀ n ∈ c.support, r n = 0 := by
    intro n₀ hn₀
    by_contra hne
    have hsupp : (r n₀).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨d₀, hd₀⟩ := hsupp
    let e : ℕ →₀ ℕ := 2 • d₀ + Finsupp.single n₀ 1
    have hcoeff := congrArg (MvPolynomial.coeff e) hsum_poly
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
    have hterm_eq : ∀ n ∈ c.support,
        ((r n) ^ 2 * MvPolynomial.X n).coeff e =
          if n = n₀ then ((r n₀).coeff d₀) ^ 2 else 0 := by
      intro n _
      rw [coeff_sq_poly_mul_X]
      split_ifs with hnn
      · subst hnn
        rw [Finset.sum_eq_single d₀]
        · simp [e]
        · intro d _ hd_ne
          rw [if_neg]
          intro heq
          apply hd_ne
          have h2 : 2 • d = 2 • d₀ := add_right_cancel heq
          ext i
          have hi := congrArg (fun f : ℕ →₀ ℕ => f i) h2
          simp only [Finsupp.smul_apply, smul_eq_mul] at hi
          omega
        · intro hnot; exact absurd hd₀ hnot
      · apply Finset.sum_eq_zero
        intro d _
        rw [if_neg]
        intro heq
        have hi := congrArg (fun f : ℕ →₀ ℕ => f n₀) heq
        simp only [e, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, if_neg hnn, ite_true] at hi
        omega
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_ite_eq', if_pos hn₀] at hcoeff
    have hcd0 : (r n₀).coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
    exact pow_ne_zero 2 hcd0 hcoeff
  ext n
  by_cases hn : n ∈ c.support
  · have harn : a n * algebraMap Poly k Q = 0 := by
      rw [hr n hn, hr_zero n hn, map_zero]
    have hQ_k : algebraMap Poly k Q ≠ 0 := by
      intro h0
      exact hQ_ne ((IsFractionRing.injective Poly k) (by rw [h0, map_zero]))
    have han : a n = 0 := (mul_eq_zero.mp harn).resolve_right hQ_k
    have hcn : (c n : k) = 0 := by rw [← ha n, han]; ring
    exact hcn
  · have : c n = 0 := Finsupp.notMem_support_iff.mp hn
    simp [this]

/-! ## Section 2: Laurent series `L = k((t))`, subfield `E`, and Zorn subfield `K` -/

abbrev L := LaurentSeries k

lemma two_eq_zero_L : (2 : L) = 0 := by
  have h2 : (2 : L) = (1 : L) + (1 : L) := one_add_one_eq_two.symm
  rw [h2]
  ext n
  rw [HahnSeries.coeff_add]
  by_cases hn : n = 0
  · subst hn
    simp [HahnSeries.coeff_one, add_self_k]
  · simp [HahnSeries.coeff_one, hn]

lemma add_self_L (x : L) : x + x = 0 := by
  have h : (2 : L) * x = 0 := by rw [two_eq_zero_L, zero_mul]
  simpa [two_mul] using h

lemma neg_eq_self_L (x : L) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_L]

lemma add_sq_L (x y : L) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [h, add_self_L, add_zero]

/-- Helper: any subset of `ℤ` bounded below is partially well-ordered. -/
lemma isPWO_of_bddBelow {s : Set ℤ} (h : BddBelow s) : s.IsPWO := by
  obtain ⟨m, hm⟩ := h
  have hwf : s.IsWF := by
    show WellFounded (fun a b : s => a.1 < b.1)
    have hsub : Subrelation (fun a b : s => a.1 < b.1)
        (InvImage (· < ·) (fun a : s => (a.1 - m).toNat)) := by
      intro a b hab
      have ha : m ≤ a.1 := hm a.2
      have hb : m ≤ b.1 := hm b.2
      change (a.1 - m).toNat < (b.1 - m).toNat
      omega
    exact hsub.wf (InvImage.wf _ Nat.lt_wfRel.wf)
  exact hwf.isPWO

/-- The uniformizer `t ∈ k((t))`. -/
noncomputable def tL : L := HahnSeries.single (1 : ℤ) (1 : k)

lemma tL_ne_zero : tL ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : L => f.coeff 1) h
  simp [tL] at h1

lemma tL_zpow (m : ℤ) : tL ^ m = HahnSeries.single m (1 : k) := by
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    rfl
  | succ n ih =>
    rw [zpow_add_one₀ tL_ne_zero, ih, tL, HahnSeries.single_mul_single, one_mul]
  | pred n ih =>
    have hmul : HahnSeries.single (-(n : ℤ) - 1) (1 : k) * tL =
        HahnSeries.single (-(n : ℤ)) (1 : k) := by
      rw [tL, HahnSeries.single_mul_single, one_mul, sub_add_cancel]
    have hmul' : tL ^ (-(n : ℤ) - 1) * tL = tL ^ (-(n : ℤ)) := by
      rw [← zpow_add_one₀ tL_ne_zero, sub_add_cancel]
    exact mul_right_cancel₀ tL_ne_zero (hmul'.trans (ih.trans hmul.symm))

lemma coeff_tL_zpow_mul (m n : ℤ) (f : L) : (tL ^ m * f).coeff n = f.coeff (n - m) := by
  rw [tL_zpow, HahnSeries.coeff_single_mul, one_mul]

/-- The element `u = ∑_{n ≥ 0} X_n t^n ∈ k[[t]] ⊂ k((t))`. -/
noncomputable def uL : L where
  coeff n := if 0 ≤ n then algebraMap Poly k (MvPolynomial.X n.toNat) else 0
  isPWO_support' := isPWO_of_bddBelow ⟨0, fun n hn => by
    by_contra hlt
    push Not at hlt
    have : (if 0 ≤ n then algebraMap Poly k (MvPolynomial.X n.toNat) else 0) = 0 :=
      if_neg hlt.not_ge
    exact hn this⟩

lemma uL_coeff_nat (n : ℕ) : uL.coeff (n : ℤ) = algebraMap Poly k (MvPolynomial.X n) := by
  simp [uL]

/-- The power series subring `k[[t]]` inside `k((t))`. -/
noncomputable def subRingAhat : Subring L where
  carrier := {f : L | ∀ n : ℤ, n < 0 → f.coeff n = 0}
  mul_mem' := by
    intro f g hf hg n hn
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    have hij_sum : i + j = n := (Finset.mem_antidiagonal.mp hij).2.2
    by_cases hi : i < 0
    · rw [hf i hi, zero_mul]
    · have hj : j < 0 := by omega
      rw [hg j hj, mul_zero]
  one_mem' := by
    intro n hn
    change (1 : L).coeff n = 0
    rw [HahnSeries.coeff_one, if_neg (ne_of_lt hn)]
  add_mem' := by
    intro f g hf hg n hn
    rw [HahnSeries.coeff_add, hf n hn, hg n hn, add_zero]
  zero_mem' := by
    intro n _
    exact HahnSeries.coeff_zero
  neg_mem' := by
    intro f hf n hn
    rw [HahnSeries.coeff_neg, hf n hn, neg_zero]

lemma tL_mem_Ahat : tL ∈ subRingAhat := by
  intro n hn
  change (HahnSeries.single (1 : ℤ) (1 : k)).coeff n = 0
  rw [HahnSeries.coeff_single_of_ne (by omega)]

lemma uL_mem_Ahat : uL ∈ subRingAhat := by
  intro n hn
  change (if 0 ≤ n then algebraMap Poly k (MvPolynomial.X n.toNat) else 0) = 0
  exact if_neg hn.not_ge

lemma single_zero_mem_Ahat (c : k) : HahnSeries.single (0 : ℤ) c ∈ subRingAhat := by
  intro n hn
  rw [HahnSeries.coeff_single_of_ne (by omega)]

/-- A `k²`-subalgebra of `k` is automatically a subfield of `k` (since `x⁻¹ = (x²)⁻¹ • x`). -/
private def subfieldOfSubalgebra (S : Subalgebra kSq k) : Subfield k where
  carrier := S
  mul_mem' := S.mul_mem
  one_mem' := S.one_mem
  add_mem' := S.add_mem
  zero_mem' := S.zero_mem
  neg_mem' := S.neg_mem
  inv_mem' := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [S.zero_mem]
    · have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      have hinv : x⁻¹ = ((x ^ 2)⁻¹ : k) * x := by field_simp
      rw [hinv]
      have hmem : (x ^ 2)⁻¹ ∈ kSq := kSq.inv_mem (sq_mem_kSq x)
      exact S.smul_mem hx ⟨(x ^ 2)⁻¹, hmem⟩

/-- Ring homomorphism `LaurentSeries V →+* LaurentSeries k` for a subfield `V ≤ k`. -/
private noncomputable def mapSubfield (V : Subfield k) : LaurentSeries V →+* L where
  toFun f := f.map V.subtype
  map_one' := by
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_one]
  map_mul' f g := HahnSeries.map_mul V.subtype.toNonUnitalRingHom
  map_zero' := by
    ext n
    simp [HahnSeries.map_coeff]
  map_add' f g := by
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_add]

/-- Every `f ∈ L` whose coefficients lie in a `k²`-subalgebra `S` has `f⁻¹` with coefficients in `S`. -/
private lemma inv_coeff_mem_of_coeff_mem (S : Subalgebra kSq k) (f : L)
    (hf : ∀ n : ℤ, f.coeff n ∈ S) : ∀ n : ℤ, (f⁻¹).coeff n ∈ S := by
  let V : Subfield k := subfieldOfSubalgebra S
  let fV : LaurentSeries V :=
    { coeff := fun n => ⟨f.coeff n, hf n⟩
      isPWO_support' := f.isPWO_support.mono fun n hn => by
        intro h0
        apply hn
        exact Subtype.ext h0 }
  have hmap : mapSubfield V fV = f := by
    ext n; rfl
  have hmap_inv : mapSubfield V (fV⁻¹) = f⁻¹ := by
    rw [map_inv₀, hmap]
  intro n
  rw [← hmap_inv]
  exact (fV⁻¹.coeff n).2

/-- Given two finite-dimensional `k²`-subalgebras `S₁, S₂` of `k`, there is a finite-dimensional
`k²`-subalgebra `S` containing both `S₁` and `S₂`. -/
private lemma exists_finite_sup_subalgebra (S₁ S₂ : Subalgebra kSq k)
    (h1 : Module.Finite kSq S₁) (h2 : Module.Finite kSq S₂) :
    ∃ S : Subalgebra kSq k, S₁ ≤ S ∧ S₂ ≤ S ∧ Module.Finite kSq S := by
  obtain ⟨s₁, hs₁⟩ := h1.fg_top
  obtain ⟨s₂, hs₂⟩ := h2.fg_top
  let gens : Finset k := (s₁.image Subtype.val ×ˢ s₂.image Subtype.val).image (fun p => p.1 * p.2)
  let W : Submodule kSq k := Submodule.span kSq (gens : Set k)
  have hprod_mem : ∀ a ∈ S₁, ∀ b ∈ S₂, a * b ∈ W := by
    intro a ha b hb
    have ha' : (⟨a, ha⟩ : S₁) ∈ Submodule.span kSq (s₁ : Set S₁) := by rw [hs₁]; trivial
    have hb' : (⟨b, hb⟩ : S₂) ∈ Submodule.span kSq (s₂ : Set S₂) := by rw [hs₂]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at ha' hb'
    obtain ⟨c₁, hc₁⟩ := ha'
    obtain ⟨c₂, hc₂⟩ := hb'
    have h1e : a = ∑ i ∈ c₁.support, (c₁ i : k) * (i.1 : k) := by
      have htmp := congrArg S₁.val hc₁
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at htmp
      exact htmp.symm
    have h2e : b = ∑ j ∈ c₂.support, (c₂ j : k) * (j.1 : k) := by
      have htmp := congrArg S₂.val hc₂
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at htmp
      exact htmp.symm
    have heq : a * b = ∑ i ∈ c₁.support, ∑ j ∈ c₂.support,
        (c₁ i * c₂ j) • ((i.1 : k) * (j.1 : k)) := by
      calc a * b
          = (∑ i ∈ c₁.support, (c₁ i : k) * (i.1 : k)) *
            (∑ j ∈ c₂.support, (c₂ j : k) * (j.1 : k)) := by rw [← h1e, ← h2e]
        _ = ∑ i ∈ c₁.support, ∑ j ∈ c₂.support,
            ((c₁ i : k) * (c₂ j : k)) * ((i.1 : k) * (j.1 : k)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = _ := rfl
    rw [heq]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    apply Submodule.subset_span
    simp only [gens, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_image]
    exact ⟨((i.1 : k), (j.1 : k)), ⟨⟨i.1, i.2, rfl⟩, ⟨j.1, j.2, rfl⟩⟩, rfl⟩
  have h1_le : (S₁ : Set k) ≤ W := fun x hx => by
    simpa [mul_one] using hprod_mem x hx 1 S₂.one_mem
  have h2_le : (S₂ : Set k) ≤ W := fun y hy => by
    simpa [one_mul] using hprod_mem 1 S₁.one_mem y hy
  have hmul_W : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ hmem y hy
      simp only [gens, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
        Finset.mem_image] at hmem
      rcases hmem with ⟨⟨a₁, b₁⟩, ⟨⟨⟨a₁', ha₁'⟩, _, rfl⟩, ⟨⟨b₁', hb₁'⟩, _, rfl⟩⟩, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ hmem2
        simp only [gens, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
          Finset.mem_image] at hmem2
        rcases hmem2 with ⟨⟨a₂, b₂⟩, ⟨⟨⟨a₂', ha₂'⟩, _, rfl⟩, ⟨⟨b₂', hb₂'⟩, _, rfl⟩⟩, rfl⟩
        have hrearr : (a₁' * b₁') * (a₂' * b₂') = (a₁' * a₂') * (b₁' * b₂') := by ring
        rw [hrearr]
        exact hprod_mem _ (S₁.mul_mem ha₁' ha₂') _ (S₂.mul_mem hb₁' hb₂')
      · simp [W.zero_mem]
      · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add]; exact W.add_mem h₁ h₂
      · intro r y₁ _ hy₁
        change (a₁' * b₁') * ((r : k) * y₁) ∈ W
        rw [mul_left_comm]
        exact W.smul_mem r hy₁
    · intro y _; simp [W.zero_mem]
    · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [add_mul]; exact W.add_mem (h₁ y hy) (h₂ y hy)
    · intro r x₁ _ hx₁ y hy
      change ((r : k) * x₁) * y ∈ W
      rw [mul_assoc]
      exact W.smul_mem r (hx₁ y hy)
  let S : Subalgebra kSq k :=
    { carrier := W
      mul_mem' := fun hx hy => hmul_W _ hx _ hy
      one_mem' := h1_le S₁.one_mem
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      algebraMap_mem' := fun r => h1_le (S₁.algebraMap_mem r) }
  have hfin : Module.Finite kSq S :=
    Module.Finite.span_of_finite kSq (Finset.finite_toSet gens)
  exact ⟨S, h1_le, h2_le, hfin⟩

/-- The subfield `E ⊆ L` of Laurent series whose coefficients lie in a finite-dimensional
`k²`-subalgebra of `k`. -/
noncomputable def E : Subfield L where
  carrier := {f : L | ∃ S : Subalgebra kSq k, Module.Finite kSq S ∧ ∀ n : ℤ, f.coeff n ∈ S}
  one_mem' := by
    refine ⟨⊥, Module.Finite.of_basis (Module.Basis.singleton Unit kSq |>.map
      (Algebra.botEquiv kSq k).symm.toLinearEquiv), fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn; simp [HahnSeries.coeff_one]
    · simp [HahnSeries.coeff_one, hn]
  zero_mem' := by
    refine ⟨⊥, Module.Finite.of_basis (Module.Basis.singleton Unit kSq |>.map
      (Algebra.botEquiv kSq k).symm.toLinearEquiv), fun n => ?_⟩
    simp
  neg_mem' := by
    rintro f ⟨S, hfin, hf⟩
    exact ⟨S, hfin, fun n => by rw [HahnSeries.coeff_neg]; exact S.neg_mem (hf n)⟩
  add_mem' := by
    rintro f g ⟨S₁, h1, hf⟩ ⟨S₂, h2, hg⟩
    obtain ⟨S, hS1, hS2, hfin⟩ := exists_finite_sup_subalgebra S₁ S₂ h1 h2
    exact ⟨S, hfin, fun n => by
      rw [HahnSeries.coeff_add]
      exact S.add_mem (hS1 (hf n)) (hS2 (hg n))⟩
  mul_mem' := by
    rintro f g ⟨S₁, h1, hf⟩ ⟨S₂, h2, hg⟩
    obtain ⟨S, hS1, hS2, hfin⟩ := exists_finite_sup_subalgebra S₁ S₂ h1 h2
    refine ⟨S, hfin, fun n => ?_⟩
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun p _ => S.mul_mem (hS1 (hf p.1)) (hS2 (hg p.2))
  inv_mem' := by
    rintro f ⟨S, hfin, hf⟩
    exact ⟨S, hfin, inv_coeff_mem_of_coeff_mem S f hf⟩

lemma tL_mem_E : tL ∈ E := by
  refine ⟨⊥, Module.Finite.of_basis (Module.Basis.singleton Unit kSq |>.map
    (Algebra.botEquiv kSq k).symm.toLinearEquiv), fun n => ?_⟩
  by_cases hn : n = 1
  · subst hn; simp [tL]
  · simp [tL, HahnSeries.coeff_single_of_ne hn]

lemma single_zero_mem_E (c : k) : HahnSeries.single (0 : ℤ) c ∈ E := by
  let W : Submodule kSq k := Submodule.span kSq ({(1 : k), c} : Set k)
  have h1 : (1 : k) ∈ W := Submodule.subset_span (by simp)
  have hc : c ∈ W := Submodule.subset_span (by simp)
  have hc2 : c * c ∈ W := by
    have : c * c = (⟨c ^ 2, sq_mem_kSq c⟩ : kSq) • (1 : k) := by
      change c * c = c ^ 2 * 1; ring
    rw [this]
    exact W.smul_mem _ h1
  have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro a ha y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · intro b hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simpa using h1
        · simpa using hc
        · simpa using hc
        · exact hc2
      · simp [W.zero_mem]
      · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add]; exact W.add_mem h₁ h₂
      · intro r y₁ _ hy₁; change a * ((r : k) * y₁) ∈ W; rw [mul_left_comm]; exact W.smul_mem r hy₁
    · intro y _; simp [W.zero_mem]
    · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [add_mul]; exact W.add_mem (h₁ y hy) (h₂ y hy)
    · intro r x₁ _ hx₁ y hy; change ((r : k) * x₁) * y ∈ W; rw [mul_assoc]; exact W.smul_mem r (hx₁ y hy)
  let S : Subalgebra kSq k :=
    { carrier := W
      mul_mem' := fun hx hy => hmul _ hx _ hy
      one_mem' := h1
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      algebraMap_mem' := fun r => by
        have : algebraMap kSq k r = r • (1 : k) := by
          change (r : k) = (r : k) * 1; ring
        rw [this]; exact W.smul_mem r h1 }
  have hfin : Module.Finite kSq S :=
    Module.Finite.span_of_finite kSq ((Set.finite_singleton c).insert 1)
  refine ⟨S, hfin, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; rw [HahnSeries.coeff_single_same]; exact hc
  · rw [HahnSeries.coeff_single_of_ne hn]; exact S.zero_mem

lemma sq_mem_E (f : L) : f ^ 2 ∈ E := by
  refine ⟨⊥, Module.Finite.of_basis (Module.Basis.singleton Unit kSq |>.map
    (Algebra.botEquiv kSq k).symm.toLinearEquiv), fun n => ?_⟩
  rw [sq, HahnSeries.coeff_mul]
  let S := Finset.antidiagonal f.isPWO_support f.isPWO_support n
  have hsymm : ∀ p ∈ S, Prod.swap p ∈ S := by
    intro ⟨i, j⟩ hp
    rw [Finset.mem_antidiagonal] at hp ⊢
    exact ⟨hp.2.1, hp.1, by simp [Prod.swap]; omega⟩
  let S_eq := S.filter (fun p => p.1 = p.2)
  let S_lt := S.filter (fun p => p.1 < p.2)
  let S_gt := S.filter (fun p => p.2 < p.1)
  have hdisj1 : Disjoint S_eq S_lt := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
  have hdisj2 : Disjoint (S_eq ∪ S_lt) S_gt := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega,
           Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega⟩
  have hunion : S = S_eq ∪ S_lt ∪ S_gt := by
    ext ⟨i, j⟩
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inl (Or.inl ⟨h, heq⟩)
      · exact Or.inr ⟨h, hgt⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hgt_eq : ∑ p ∈ S_gt, f.coeff p.1 * f.coeff p.2 =
      ∑ p ∈ S_lt, f.coeff p.1 * f.coeff p.2 := by
    refine Finset.sum_bij (fun p _ => Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_gt, S_lt, Finset.mem_filter] at hp ⊢
      exact ⟨hsymm p hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      simp only [S_gt, S_lt, Finset.mem_filter] at hp ⊢
      exact ⟨Prod.swap p, ⟨hsymm p hp.1, hp.2⟩, Prod.swap_swap p⟩
    · intro ⟨i, j⟩ _; exact mul_comm _ _
  have hsum : ∑ p ∈ S, f.coeff p.1 * f.coeff p.2 =
      ∑ p ∈ S_eq, f.coeff p.1 * f.coeff p.2 := by
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hgt_eq, add_assoc,
      add_self_k, add_zero]
  change ∑ p ∈ S, f.coeff p.1 * f.coeff p.2 ∈ (⊥ : Subalgebra kSq k)
  rw [hsum]
  refine Subalgebra.sum_mem _ fun ⟨i, j⟩ hp => ?_
  have hij : i = j := (Finset.mem_filter.mp hp).2
  subst hij
  rw [← sq]
  exact Subalgebra.algebraMap_mem (⊥ : Subalgebra kSq k) ⟨f.coeff i ^ 2, sq_mem_kSq _⟩

lemma uL_not_mem_E : uL ∉ E := by
  rintro ⟨S, hfin, hu⟩
  have hli := X_linearIndependent_kSq
  let g : ℕ → S := fun n => ⟨algebraMap Poly k (MvPolynomial.X n), by
    rw [← uL_coeff_nat n]; exact hu (n : ℤ)⟩
  have hli_S : LinearIndependent kSq g := by
    refine LinearIndependent.of_comp (S.val.toLinearMap) ?_
    exact hli
  have hlt : Module.rank kSq S < Cardinal.aleph0 := Module.rank_lt_aleph0 kSq S
  have hle : Cardinal.mk ℕ ≤ Module.rank kSq S := hli_S.cardinal_le_rank
  have hnat : Cardinal.mk ℕ = Cardinal.aleph0 := Cardinal.mk_nat
  rw [hnat] at hle
  exact not_lt_of_ge hle hlt

/-- Existence of a maximal subfield `K` of `L` containing `E` and avoiding `uL`. -/
lemma exists_maximal_K :
    ∃ K : Subfield L, E ≤ K ∧ uL ∉ K ∧
      ∀ F : Subfield L, K ≤ F → uL ∉ F → F = K := by
  let P : Set (Subfield L) := {F | E ≤ F ∧ uL ∉ F}
  have hchain : ∀ c ⊆ P, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ P, ∀ F ∈ c, F ≤ ub := by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨(sSup c : Subfield L), ⟨?_, ?_⟩, fun F hF => le_sSup hF⟩
    · exact le_trans (hc hy).1 (le_sSup hy)
    · intro hu
      have hmem : uL ∈ ⋃ F ∈ c, (F : Set L) := by
        have hEq : ((sSup c : Subfield L) : Set L) = ⋃ F ∈ c, (F : Set L) := by
          ext x
          simp only [SetLike.mem_coe, Set.mem_iUnion, exists_prop]
          exact Subfield.mem_sSup_of_directedOn hne hch.directedOn
        rwa [← hEq]
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨F, hFc, huF⟩ := hmem
      exact (hc hFc).2 huF
  obtain ⟨K, hEK, hKmax⟩ := zorn_le_nonempty₀ P hchain E ⟨le_rfl, uL_not_mem_E⟩
  refine ⟨K, hKmax.prop.1, hKmax.prop.2, fun F hKF huF => ?_⟩
  exact le_antisymm (hKmax.le_of_ge ⟨le_trans hKmax.prop.1 hKF, huF⟩ hKF) hKF

/-- Fix a maximal subfield `K ≤ L` with `E ≤ K` and `uL ∉ K`. -/
noncomputable def K : Subfield L := exists_maximal_K.choose

lemma E_le_K : E ≤ K := exists_maximal_K.choose_spec.1
lemma uL_not_mem_K : uL ∉ K := exists_maximal_K.choose_spec.2.1
lemma K_maximal (F : Subfield L) (hKF : K ≤ F) (huF : uL ∉ F) : F = K :=
  exists_maximal_K.choose_spec.2.2 F hKF huF

lemma tL_mem_K : tL ∈ K := E_le_K tL_mem_E
lemma single_zero_mem_K (c : k) : HahnSeries.single (0 : ℤ) c ∈ K := E_le_K (single_zero_mem_E c)
lemma sq_mem_K (f : L) : f ^ 2 ∈ K := E_le_K (sq_mem_E f)

/-- Every element of `L` is uniquely of the form `a + b * uL` with `a, b ∈ K`. -/
lemma L_eq_K_add_K_mul_uL (y : L) : ∃ a b : K, y = (a : L) + (b : L) * uL := by
  by_cases hy : y ∈ K
  · exact ⟨⟨y, hy⟩, 0, by simp⟩
  · let Ky : Subfield L :=
      { carrier := {z : L | ∃ a b : K, z = (a : L) + (b : L) * y}
        one_mem' := ⟨1, 0, by simp⟩
        zero_mem' := ⟨0, 0, by simp⟩
        neg_mem' := by
          rintro _ ⟨a, b, rfl⟩
          exact ⟨-a, -b, by push_cast; ring⟩
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          have hy2 : y ^ 2 ∈ K := sq_mem_K y
          refine ⟨a₁ * a₂ + b₁ * b₂ * ⟨y ^ 2, hy2⟩, a₁ * b₂ + b₁ * a₂, ?_⟩
          push_cast; ring
        inv_mem' := by
          rintro _ ⟨a, b, rfl⟩
          by_cases h0 : (a : L) + (b : L) * y = 0
          · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
          · have hsq_mem : ((a : L) + (b : L) * y) ^ 2 ∈ K := sq_mem_K _
            have hsq_ne : ((a : L) + (b : L) * y) ^ 2 ≠ 0 := pow_ne_zero 2 h0
            let c : K := ⟨((a : L) + (b : L) * y) ^ 2, hsq_mem⟩⁻¹
            refine ⟨c * a, c * b, ?_⟩
            have hinv : ((a : L) + (b : L) * y)⁻¹ = (c : L) * ((a : L) + (b : L) * y) := by
              change ((a : L) + (b : L) * y)⁻¹ = (((a : L) + (b : L) * y) ^ 2)⁻¹ * ((a : L) + (b : L) * y)
              field_simp
            rw [hinv]; push_cast; ring }
    have hK_le : K ≤ Ky := fun x hx => ⟨⟨x, hx⟩, 0, by simp⟩
    have hy_mem : y ∈ Ky := ⟨0, 1, by simp⟩
    have hu_mem : uL ∈ Ky := by
      by_contra hu_not
      have heq := K_maximal Ky hK_le hu_not
      exact hy (heq ▸ hy_mem)
    obtain ⟨a, b, hu_eq⟩ := hu_mem
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, ZeroMemClass.coe_zero, zero_mul, add_zero] at hu_eq
      exact uL_not_mem_K (hu_eq ▸ a.2)
    refine ⟨-b⁻¹ * a, b⁻¹, ?_⟩
    have hb_ne' : (b : L) ≠ 0 := Subtype.coe_ne_coe.mpr hb_ne
    have : y = (b : L)⁻¹ * (uL - (a : L)) := by
      rw [hu_eq, add_sub_cancel_left, inv_mul_cancel_left₀ hb_ne']
    rw [this]; push_cast; ring

lemma K_add_K_mul_uL_unique {a₁ b₁ a₂ b₂ : K}
    (h : (a₁ : L) + (b₁ : L) * uL = (a₂ : L) + (b₂ : L) * uL) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    have hsub : ((b₁ : L) - (b₂ : L)) * uL = (a₂ : L) - (a₁ : L) := by
      linear_combination h
    have hne' : (b₁ : L) - (b₂ : L) ≠ 0 := by
      intro h0
      apply hne
      exact Subtype.ext (sub_eq_zero.mp h0)
    have hu : uL = (((b₁ - b₂)⁻¹ * (a₂ - a₁) : K) : L) := by
      push_cast
      rw [← hsub, inv_mul_cancel_left₀ hne']
    exact uL_not_mem_K (hu ▸ ((b₁ - b₂)⁻¹ * (a₂ - a₁)).2)
  subst hb
  have ha : (a₁ : L) = (a₂ : L) := add_right_cancel h
  exact ⟨Subtype.ext ha, rfl⟩

/-- The two `K`-linear coordinate projections of `L = K ⊕ K uL`. -/
noncomputable def coord0 (y : L) : K := (L_eq_K_add_K_mul_uL y).choose
noncomputable def coord1 (y : L) : K := (L_eq_K_add_K_mul_uL y).choose_spec.choose

lemma coord_spec (y : L) : y = (coord0 y : L) + (coord1 y : L) * uL :=
  (L_eq_K_add_K_mul_uL y).choose_spec.choose_spec

lemma coord0_add (x y : L) : coord0 (x + y) = coord0 x + coord0 y := by
  have h : ((coord0 (x + y) : K) : L) + (coord1 (x + y) : L) * uL =
      ((coord0 x + coord0 y : K) : L) + ((coord1 x + coord1 y : K) : L) * uL := by
    rw [← coord_spec (x + y)]
    push_cast
    conv_lhs => rw [coord_spec x, coord_spec y]
    ring
  exact (K_add_K_mul_uL_unique h).1

lemma coord1_add (x y : L) : coord1 (x + y) = coord1 x + coord1 y := by
  have h : ((coord0 (x + y) : K) : L) + (coord1 (x + y) : L) * uL =
      ((coord0 x + coord0 y : K) : L) + ((coord1 x + coord1 y : K) : L) * uL := by
    rw [← coord_spec (x + y)]
    push_cast
    conv_lhs => rw [coord_spec x, coord_spec y]
    ring
  exact (K_add_K_mul_uL_unique h).2

lemma coord0_K_mul (c : K) (y : L) : coord0 ((c : L) * y) = c * coord0 y := by
  have h : ((coord0 ((c : L) * y) : K) : L) + (coord1 ((c : L) * y) : L) * uL =
      ((c * coord0 y : K) : L) + ((c * coord1 y : K) : L) * uL := by
    rw [← coord_spec ((c : L) * y)]
    push_cast
    conv_lhs => rw [coord_spec y]
    ring
  exact (K_add_K_mul_uL_unique h).1

lemma coord1_K_mul (c : K) (y : L) : coord1 ((c : L) * y) = c * coord1 y := by
  have h : ((coord0 ((c : L) * y) : K) : L) + (coord1 ((c : L) * y) : L) * uL =
      ((c * coord0 y : K) : L) + ((c * coord1 y : K) : L) * uL := by
    rw [← coord_spec ((c : L) * y)]
    push_cast
    conv_lhs => rw [coord_spec y]
    ring
  exact (K_add_K_mul_uL_unique h).2

lemma coord0_coe (a : K) : coord0 (a : L) = a := by
  have h : ((coord0 (a : L) : K) : L) + (coord1 (a : L) : L) * uL =
      (a : L) + ((0 : K) : L) * uL := by
    rw [← coord_spec (a : L)]; simp
  exact (K_add_K_mul_uL_unique h).1

lemma coord1_coe (a : K) : coord1 (a : L) = 0 := by
  have h : ((coord0 (a : L) : K) : L) + (coord1 (a : L) : L) * uL =
      (a : L) + ((0 : K) : L) * uL := by
    rw [← coord_spec (a : L)]; simp
  exact (K_add_K_mul_uL_unique h).2

lemma coord0_uL : coord0 uL = 0 := by
  have h : ((coord0 uL : K) : L) + (coord1 uL : L) * uL = ((0 : K) : L) + ((1 : K) : L) * uL := by
    rw [← coord_spec uL]; simp
  exact (K_add_K_mul_uL_unique h).1

lemma coord1_uL : coord1 uL = 1 := by
  have h : ((coord0 uL : K) : L) + (coord1 uL : L) * uL = ((0 : K) : L) + ((1 : K) : L) * uL := by
    rw [← coord_spec uL]; simp
  exact (K_add_K_mul_uL_unique h).2

/-! ## Section 3: The DVR `A = K ∩ k[[t]]`, Noetherianity, Injectivity, and Hom identifications -/

/-- The subring `A = K ∩ k[[t]]` of `K`. -/
noncomputable def A : Subring K := subRingAhat.comap K.subtype

/-- The uniformizer `t` as an element of `K` and of `A`. -/
noncomputable def tK : K := ⟨tL, tL_mem_K⟩
noncomputable def tA : A := ⟨tK, tL_mem_Ahat⟩

lemma tK_coe : (tK : L) = tL := rfl
lemma tA_coe_K : (tA : K) = tK := rfl
lemma tA_coe_L : ((tA : K) : L) = tL := rfl
lemma tK_ne_zero : tK ≠ 0 := fun h => tL_ne_zero (congrArg Subtype.val h)
lemma tA_ne_zero : tA ≠ 0 := fun h => tK_ne_zero (congrArg Subtype.val h)

lemma tK_zpow_coe (m : ℤ) : ((tK ^ m : K) : L) = tL ^ m :=
  map_zpow₀ K.subtype tK m

lemma tA_pow_coe_K (n : ℕ) : ((tA ^ n : A) : K) = tK ^ n :=
  map_pow A.subtype tA n

lemma coeff_order_ne_zero_L {f : L} (hf : f ≠ 0) : f.coeff f.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.mpr hf

/-- An element of `L` with order `0` is a unit in `subRingAhat` (its inverse also has order `0`). -/
private lemma inv_mem_Ahat_of_order_zero {f : L} (hf0 : f ≠ 0) (hf : f ∈ subRingAhat)
    (h0 : f.coeff 0 ≠ 0) : f⁻¹ ∈ subRingAhat := by
  have hord : f.order = 0 := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero h0
    · by_contra hlt
      push Not at hlt
      exact coeff_order_ne_zero_L hf0 (hf f.order hlt)
  have hmul : f * f⁻¹ = 1 := mul_inv_cancel₀ hf0
  have hinv_ne : f⁻¹ ≠ 0 := inv_ne_zero hf0
  have hlc : f.leadingCoeff * (f⁻¹).leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hf0) (HahnSeries.leadingCoeff_ne_zero.mpr hinv_ne)
  have hord_inv : (f⁻¹).order = 0 := by
    have h1 : (f * f⁻¹).order = f.order + (f⁻¹).order :=
      HahnSeries.order_mul_of_ne_zero hlc
    rw [hmul, HahnSeries.order_one, hord, zero_add] at h1
    exact h1.symm
  intro n hn
  by_contra hne
  have hle : (f⁻¹).order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hne
  omega

/-- Every nonzero `x : K` can be written as `tK ^ n * w` with `n : ℤ` and `w : Aˣ`. -/
lemma K_eq_tK_zpow_mul_unit {x : K} (hx : x ≠ 0) :
    ∃ (n : ℤ) (w : Aˣ), x = tK ^ n * ((w : A) : K) := by
  have hxL : (x : L) ≠ 0 := Subtype.coe_ne_coe.mpr hx
  let n : ℤ := (x : L).order
  let wK : K := tK ^ (-n) * x
  have hwL : (wK : L) = tL ^ (-n) * (x : L) := by
    change ((tK ^ (-n) * x : K) : L) = tL ^ (-n) * (x : L)
    rw [MulMemClass.coe_mul, tK_zpow_coe]
  have hw_Ahat : (wK : L) ∈ subRingAhat := by
    intro m hm
    rw [hwL, coeff_tL_zpow_mul]
    by_contra hne
    have hle : (x : L).order ≤ m - -n := HahnSeries.order_le_of_coeff_ne_zero hne
    change n ≤ m - -n at hle
    omega
  have hw_c0 : (wK : L).coeff 0 ≠ 0 := by
    rw [hwL, coeff_tL_zpow_mul]
    simpa [n] using coeff_order_ne_zero_L hxL
  have hw_ne : (wK : L) ≠ 0 := fun h => hw_c0 (by rw [h, HahnSeries.coeff_zero])
  have hwinv_Ahat : ((wK⁻¹ : K) : L) ∈ subRingAhat :=
    inv_mem_Ahat_of_order_zero hw_ne hw_Ahat hw_c0
  let wA : A := ⟨wK, hw_Ahat⟩
  let winvA : A := ⟨wK⁻¹, hwinv_Ahat⟩
  have hw_mul : wA * winvA = 1 := Subtype.ext (mul_inv_cancel₀ (Subtype.coe_ne_coe.mp hw_ne))
  have hwinv_mul : winvA * wA = 1 := Subtype.ext (inv_mul_cancel₀ (Subtype.coe_ne_coe.mp hw_ne))
  let w : Aˣ := ⟨wA, winvA, hw_mul, hwinv_mul⟩
  refine ⟨n, w, ?_⟩
  change x = tK ^ n * (tK ^ (-n) * x)
  rw [← mul_assoc, ← zpow_add₀ tK_ne_zero, add_neg_cancel, zpow_zero, one_mul]

/-- Every nonzero `a : A` can be written as `tA ^ n * w` with `n : ℕ` and `w : Aˣ`. -/
lemma A_eq_tA_pow_mul_unit {a : A} (ha : a ≠ 0) :
    ∃ (n : ℕ) (w : Aˣ), a = tA ^ n * (w : A) := by
  have haK : (a : K) ≠ 0 := Subtype.coe_ne_coe.mpr ha
  obtain ⟨m, w, hm⟩ := K_eq_tK_zpow_mul_unit haK
  have hm_nonneg : 0 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hwL_c0 : (((w : A) : K) : L).coeff 0 ≠ 0 := by
      intro h0
      have hmul : (((w : A) : K) : L) * (((w⁻¹ : Aˣ) : A) : K) = 1 := by
        have : (w : A) * ((w⁻¹ : Aˣ) : A) = 1 := Units.mul_inv w
        exact congrArg (fun z : A => ((z : K) : L)) this
      have hc := congrArg (fun f : L => f.coeff 0) hmul
      rw [HahnSeries.coeff_one, if_pos rfl, HahnSeries.coeff_mul] at hc
      have hzero : ∑ p ∈ Finset.antidiagonal (((w : A) : K) : L).isPWO_support
          (((w⁻¹ : Aˣ) : A) : K).1.isPWO_support 0,
          (((w : A) : K) : L).coeff p.1 * (((w⁻¹ : Aˣ) : A) : K).1.coeff p.2 = 0 := by
        apply Finset.sum_eq_zero
        rintro ⟨i, j⟩ hij
        have hsum : i + j = 0 := (Finset.mem_antidiagonal.mp hij).2.2
        dsimp only
        by_cases hi : i < 0
        · have hwi : (((w : A) : K) : L).coeff i = 0 := (w : A).2 i hi
          rw [hwi, zero_mul]
        · by_cases hj : j < 0
          · have hwj : ((((w⁻¹ : Aˣ) : A) : K) : L).coeff j = 0 := ((w⁻¹ : Aˣ) : A).2 j hj
            rw [hwj, mul_zero]
          · have hi0 : i = 0 := by omega
            subst hi0; rw [h0, zero_mul]
      rw [hzero] at hc
      exact zero_ne_one hc
    have hcoeff : ((a : K) : L).coeff m ≠ 0 := by
      have haL : ((a : K) : L) = tL ^ m * (((w : A) : K) : L) := by
        have := congrArg Subtype.val hm
        simpa [tK_zpow_coe] using this
      rw [haL, coeff_tL_zpow_mul, sub_self]
      exact hwL_c0
    exact hcoeff (a.2 m hlt)
  refine ⟨m.toNat, w, Subtype.ext ?_⟩
  rw [hm, MulMemClass.coe_mul, tA_pow_coe_K]
  congr 1
  have hm_eq : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm_nonneg).symm
  conv_lhs => rw [hm_eq, zpow_natCast]

/-- Every nonzero ideal of `A` is generated by `tA ^ n` for some `n : ℕ`. -/
lemma ideal_eq_span_tA_pow (J : Ideal A) (hJ : J ≠ ⊥) :
    ∃ n : ℕ, J = Ideal.span {tA ^ n} := by
  classical
  have hex : ∃ n : ℕ, tA ^ n ∈ J := by
    have hne : ∃ a ∈ J, a ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hJ
      ext a
      exact ⟨fun ha => Ideal.mem_bot.mpr (hall a ha), fun ha => (Ideal.mem_bot.mp ha) ▸ J.zero_mem⟩
    obtain ⟨a, haJ, ha0⟩ := hne
    obtain ⟨n, w, rfl⟩ := A_eq_tA_pow_mul_unit ha0
    refine ⟨n, ?_⟩
    have := J.mul_mem_right ((w⁻¹ : Aˣ) : A) haJ
    simpa [mul_assoc] using this
  let n := Nat.find hex
  have hn_mem : tA ^ n ∈ J := Nat.find_spec hex
  refine ⟨n, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem))⟩
  intro a haJ
  by_cases ha0 : a = 0
  · subst ha0; exact Ideal.zero_mem _
  · obtain ⟨m, w, rfl⟩ := A_eq_tA_pow_mul_unit ha0
    have hm_mem : tA ^ m ∈ J := by
      have := J.mul_mem_right ((w⁻¹ : Aˣ) : A) haJ
      simpa [mul_assoc] using this
    have hnm : n ≤ m := Nat.find_min' hex hm_mem
    rw [Ideal.mem_span_singleton]
    refine ⟨tA ^ (m - n) * (w : A), ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hnm]

instance instIsPrincipalIdealRingA : IsPrincipalIdealRing A where
  principal J := by
    by_cases hJ : J = ⊥
    · subst hJ; exact ⟨0, by simp⟩
    · obtain ⟨n, hn⟩ := ideal_eq_span_tA_pow J hJ
      exact ⟨tA ^ n, hn⟩

instance instIsNoetherianRingA : IsNoetherianRing A :=
  PrincipalIdealRing.isNoetherianRing

/-- `K` as an `A`-module via the inclusion `A →+* K`. -/
noncomputable instance instAlgebraAK : Algebra A K := A.subtype.toAlgebra

lemma smul_K_eq (a : A) (x : K) : a • x = (a : K) * x := rfl

/-- The `A`-submodule `A ⊆ K`. -/
noncomputable def Asub : Submodule A K :=
  LinearMap.range (Algebra.linearMap A K)

lemma mem_Asub_iff (x : K) : x ∈ Asub ↔ (x : L) ∈ subRingAhat := by
  constructor
  · rintro ⟨a, rfl⟩; exact a.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

/-- The quotient `A`-module `K / A`. -/
abbrev KmodA := K ⧸ Asub

/-- `K` is NOT finitely generated as an `A`-module. -/
lemma not_finite_K : ¬ Module.Finite A K := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N : ℕ := s.sup (fun x => (-(x : L).order).toNat)
  have hbound : ∀ x : K, ∀ m : ℤ, m < -(N : ℤ) → (x : L).coeff m = 0 := by
    intro x
    have hx : x ∈ Submodule.span A (s : Set K) := by rw [hs]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy m hm
      have hyN : (-(y : L).order).toNat ≤ N :=
        Finset.le_sup (f := fun z : K => (-(z : L).order).toNat) hy
      by_contra hne
      have hle := HahnSeries.order_le_of_coeff_ne_zero hne
      omega
    · intro m _; simp
    · intro x₁ x₂ _ _ h1 h2 m hm
      change ((x₁ : L) + (x₂ : L)).coeff m = 0
      rw [HahnSeries.coeff_add, h1 m hm, h2 m hm, add_zero]
    · intro a y _ hy m hm
      change (((a : K) : L) * (y : L)).coeff m = 0
      rw [HahnSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      have hsum : i + j = m := (Finset.mem_antidiagonal.mp hij).2.2
      dsimp only
      by_cases hi : i < 0
      · have hai : ((a : K) : L).coeff i = 0 := a.2 i hi
        rw [hai, zero_mul]
      · rw [hy j (by omega), mul_zero]
  have hbad := hbound (tK ^ (-(N + 1 : ℤ))) (-(N + 1 : ℤ)) (by omega)
  have hcoeff : ((tK ^ (-(N + 1 : ℤ)) : K) : L).coeff (-(N + 1 : ℤ)) = 1 := by
    rw [tK_zpow_coe, tL_zpow, HahnSeries.coeff_single_same]
  rw [hcoeff] at hbad
  exact one_ne_zero hbad

/-- Any `tA`-divisible `A`-module satisfies Baer's criterion, hence is an injective `A`-module. -/
lemma injective_of_tA_divisible (Q : Type) [AddCommGroup Q] [Module A Q]
    (hdiv : ∀ q : Q, ∃ q' : Q, tA • q' = q) :
    CategoryTheory.Injective (ModuleCat.of A Q) := by
  have hdiv_pow : ∀ (n : ℕ) (q : Q), ∃ q' : Q, (tA ^ n) • q' = q := by
    intro n
    induction n with
    | zero => intro q; exact ⟨q, by simp⟩
    | succ n ih =>
      intro q
      obtain ⟨q₁, hq₁⟩ := hdiv q
      obtain ⟨q₂, hq₂⟩ := ih q₁
      refine ⟨q₂, ?_⟩
      rw [pow_succ', mul_smul, hq₂, hq₁]
  have hbaer : Module.Baer A Q := by
    intro J g
    by_cases hJ : J = ⊥
    · refine ⟨0, fun x hx => ?_⟩
      subst hJ
      have hx0 : x = 0 := Ideal.mem_bot.mp hx
      subst hx0
      have h0 : (⟨0, hx⟩ : (⊥ : Ideal A)) = 0 := rfl
      simp [h0]
    · obtain ⟨n, hJn⟩ := ideal_eq_span_tA_pow J hJ
      have htn_mem : tA ^ n ∈ J := by rw [hJn]; exact Ideal.subset_span (Set.mem_singleton _)
      obtain ⟨q', hq'⟩ := hdiv_pow n (g ⟨tA ^ n, htn_mem⟩)
      refine ⟨LinearMap.toSpanSingleton A Q q', fun x hx => ?_⟩
      have hx' : x ∈ Ideal.span {tA ^ n} := hJn ▸ hx
      rw [Ideal.mem_span_singleton] at hx'
      obtain ⟨r, rfl⟩ := hx'
      have hx_eq : (⟨tA ^ n * r, hx⟩ : J) = r • (⟨tA ^ n, htn_mem⟩ : J) := by
        apply Subtype.ext
        change tA ^ n * r = r * tA ^ n
        ring
      rw [hx_eq, map_smul]
      change (tA ^ n * r) • q' = r • g ⟨tA ^ n, htn_mem⟩
      rw [mul_comm, mul_smul, hq']
  exact (Module.injective_iff_injective_object A (ModuleCat.of A Q)).mp hbaer.injective

lemma injective_K : CategoryTheory.Injective (ModuleCat.of A K) :=
  injective_of_tA_divisible K fun x => ⟨tK⁻¹ * x, by
    change tK * (tK⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ tK_ne_zero, one_mul]⟩

lemma injective_KmodA : CategoryTheory.Injective (ModuleCat.of A KmodA) :=
  injective_of_tA_divisible KmodA fun q => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Asub q
    refine ⟨Submodule.Quotient.mk (tK⁻¹ * x), ?_⟩
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    change tK * (tK⁻¹ * x) = x
    rw [← mul_assoc, mul_inv_cancel₀ tK_ne_zero, one_mul]

private lemma negPart_support_finite (f : L) :
    (f.support ∩ Set.Iio (0 : ℤ)).Finite := by
  by_cases hf : f = 0
  · subst hf; simp
  · refine (Set.finite_Ico f.order 0).subset fun n hn => ?_
    exact ⟨HahnSeries.order_le_of_coeff_ne_zero hn.1, hn.2⟩

/-- Splitting `L = K + k[[t]]`: every `f ∈ L` decomposes as `x + r` with `x ∈ K` and `r ∈ k[[t]]`. -/
lemma L_eq_K_add_Ahat (f : L) : ∃ (x : K) (r : L), r ∈ subRingAhat ∧ f = (x : L) + r := by
  classical
  have hfin : (f.support ∩ Set.Iio (0 : ℤ)).Finite := negPart_support_finite f
  let s : Finset ℤ := hfin.toFinset
  let p : L := ∑ n ∈ s, HahnSeries.single (0 : ℤ) (f.coeff n) * tL ^ n
  have hp_mem : p ∈ K := by
    refine K.sum_mem fun n _ => K.mul_mem (single_zero_mem_K (f.coeff n)) (K.zpow_mem tL_mem_K n)
  have hp_coeff : ∀ m : ℤ, p.coeff m = if m < 0 then f.coeff m else 0 := by
    intro m
    simp only [p, HahnSeries.coeff_sum]
    have hterm : ∀ n ∈ s, (HahnSeries.single (0 : ℤ) (f.coeff n) * tL ^ n).coeff m =
        if n = m then f.coeff n else 0 := by
      intro n _
      rw [tL_zpow, HahnSeries.single_mul_single, zero_add, mul_one]
      by_cases hnm : n = m
      · subst hnm; simp
      · rw [if_neg hnm, HahnSeries.coeff_single_of_ne (Ne.symm hnm)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hm : m < 0
    · rw [if_pos hm]
      by_cases hms : m ∈ s
      · rw [if_pos hms]
      · rw [if_neg hms]
        by_contra hne
        apply hms
        rw [Set.Finite.mem_toFinset]
        exact ⟨Ne.symm hne, hm⟩
    · rw [if_neg hm, if_neg]
      intro hms
      rw [Set.Finite.mem_toFinset] at hms
      exact hm hms.2
  refine ⟨⟨p, hp_mem⟩, f - p, ?_, by ring⟩
  intro m hm
  rw [HahnSeries.coeff_sub, hp_coeff m, if_pos hm, sub_self]

/-- The quotient map `L → KmodA` identifying `L / k[[t]] ≃ K / A`. -/
noncomputable def LtoKmodA (f : L) : KmodA :=
  Submodule.Quotient.mk (L_eq_K_add_Ahat f).choose

lemma LtoKmodA_eq_mk_of_sub_mem {f : L} {x : K} (h : f - (x : L) ∈ subRingAhat) :
    LtoKmodA f = Submodule.Quotient.mk x := by
  let x₀ := (L_eq_K_add_Ahat f).choose
  have hx₀ := (L_eq_K_add_Ahat f).choose_spec
  rcases hx₀ with ⟨r₀, hr₀, hfeq⟩
  change Submodule.Quotient.mk x₀ = Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq, mem_Asub_iff]
  have hdiff : ((x₀ - x : K) : L) = (f - (x : L)) - r₀ := by
    push_cast; rw [hfeq]; ring
  rw [hdiff]
  exact subRingAhat.sub_mem h hr₀

lemma LtoKmodA_coe_K (x : K) : LtoKmodA (x : L) = Submodule.Quotient.mk x :=
  LtoKmodA_eq_mk_of_sub_mem (by rw [sub_self]; exact subRingAhat.zero_mem)

lemma LtoKmodA_eq_zero_iff (f : L) : LtoKmodA f = 0 ↔ f ∈ subRingAhat := by
  constructor
  · intro h
    obtain ⟨x, r, hr, rfl⟩ := L_eq_K_add_Ahat f
    rw [LtoKmodA_eq_mk_of_sub_mem (f := (x : L) + r) (x := x) (by simpa using hr)] at h
    have hx : x ∈ Asub := (Submodule.Quotient.mk_eq_zero Asub).mp h
    rw [mem_Asub_iff] at hx
    exact subRingAhat.add_mem hx hr
  · intro hf
    rw [LtoKmodA_eq_mk_of_sub_mem (f := f) (x := 0) (by simpa using hf)]
    simp

lemma LtoKmodA_add (f g : L) : LtoKmodA (f + g) = LtoKmodA f + LtoKmodA g := by
  obtain ⟨x, r₁, hr₁, rfl⟩ := L_eq_K_add_Ahat f
  obtain ⟨y, r₂, hr₂, rfl⟩ := L_eq_K_add_Ahat g
  have h1 : LtoKmodA ((x : L) + r₁) = Submodule.Quotient.mk x :=
    LtoKmodA_eq_mk_of_sub_mem (by simpa using hr₁)
  have h2 : LtoKmodA ((y : L) + r₂) = Submodule.Quotient.mk y :=
    LtoKmodA_eq_mk_of_sub_mem (by simpa using hr₂)
  rw [h1, h2, ← Submodule.Quotient.mk_add]
  apply LtoKmodA_eq_mk_of_sub_mem
  have : ((x : L) + r₁) + ((y : L) + r₂) - ((x + y : K) : L) = r₁ + r₂ := by push_cast; ring
  rw [this]
  exact subRingAhat.add_mem hr₁ hr₂

lemma LtoKmodA_mul_A (a : A) (f : L) : LtoKmodA (((a : K) : L) * f) = a • LtoKmodA f := by
  obtain ⟨x, r, hr, rfl⟩ := L_eq_K_add_Ahat f
  have h1 : LtoKmodA ((x : L) + r) = Submodule.Quotient.mk x :=
    LtoKmodA_eq_mk_of_sub_mem (by simpa using hr)
  rw [h1, ← Submodule.Quotient.mk_smul]
  apply LtoKmodA_eq_mk_of_sub_mem
  have : ((a : K) : L) * ((x : L) + r) - ((a • x : K) : L) = ((a : K) : L) * r := by
    simp only [smul_K_eq]; push_cast; ring
  rw [this]
  exact subRingAhat.mul_mem a.2 hr

/-- Any `A`-linear map `φ : K →ₗ[A] K` is `K`-linear. -/
lemma K_linear_of_A_linear_K (φ : K →ₗ[A] K) (c x : K) : φ (c * x) = c * φ x := by
  by_cases hc : c = 0
  · subst hc; simp
  · obtain ⟨n, w, rfl⟩ := K_eq_tK_zpow_mul_unit hc
    have hw : φ (((w : A) : K) * x) = ((w : A) : K) * φ x := φ.map_smul (w : A) x
    have hpow : ∀ (m : ℤ) (y : K), φ (tK ^ m * y) = tK ^ m * φ y := by
      intro m
      induction m using Int.induction_on with
      | zero => intro y; simp
      | succ j ih =>
        intro y
        rw [zpow_add_one₀ tK_ne_zero, mul_comm (tK ^ (j : ℤ)) tK, mul_assoc]
        have ht : φ (tK * (tK ^ (j : ℤ) * y)) = tK * φ (tK ^ (j : ℤ) * y) :=
          φ.map_smul tA (tK ^ (j : ℤ) * y)
        rw [ht, ih y, mul_assoc]
      | pred j ih =>
        intro y
        have hstep : tK * φ (tK ^ (-(j : ℤ) - 1) * y) = φ (tK ^ (-(j : ℤ)) * y) := by
          have ht : φ (tK * (tK ^ (-(j : ℤ) - 1) * y)) = tK * φ (tK ^ (-(j : ℤ) - 1) * y) :=
            φ.map_smul tA (tK ^ (-(j : ℤ) - 1) * y)
          rw [← ht]
          congr 1
          rw [← mul_assoc, mul_comm tK, ← zpow_add_one₀ tK_ne_zero, sub_add_cancel]
        rw [ih y] at hstep
        have hinv := congrArg (fun v : K => tK⁻¹ * v) hstep
        simp only [← mul_assoc, inv_mul_cancel₀ tK_ne_zero, one_mul] at hinv
        rw [hinv, zpow_sub_one₀ tK_ne_zero, mul_comm (tK ^ (-(j : ℤ))) tK⁻¹, mul_assoc]
    rw [mul_assoc, hpow n _, hw, mul_assoc]

/-- Hom identification 1: every `A`-linear map `K → K` is multiplication by `φ 1`. -/
lemma hom_K_K_apply (φ : K →ₗ[A] K) (x : K) : φ x = φ 1 * x := by
  have h := K_linear_of_A_linear_K φ x 1
  simpa [mul_one, mul_comm] using h

/-- Hom identification 2: there are no nonzero `A`-linear maps `K/A → K`. -/
lemma hom_KmodA_K_eq_zero (φ : KmodA →ₗ[A] K) : φ = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Asub q
  change φ (Submodule.Quotient.mk x) = 0
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨n, w, rfl⟩ := K_eq_tK_zpow_mul_unit hx
    by_cases hn : 0 ≤ n
    · have hmem : tK ^ n * ((w : A) : K) ∈ Asub := by
        rw [mem_Asub_iff]
        have htn : (tK ^ n : K) = ((tA ^ n.toNat : A) : K) := by
          rw [tA_pow_coe_K]
          have heq : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hn).symm
          conv_lhs => rw [heq, zpow_natCast]
        rw [htn]
        exact (tA ^ n.toNat * (w : A)).2
      rw [(Submodule.Quotient.mk_eq_zero Asub).mpr hmem, map_zero]
    · push Not at hn
      let m : ℕ := (-n).toNat
      have hmn : (m : ℤ) + n = 0 := by omega
      have hmul_mem : (tA ^ m) • (tK ^ n * ((w : A) : K)) ∈ Asub := by
        rw [mem_Asub_iff]
        have hcoe : (((tA ^ m) • (tK ^ n * ((w : A) : K)) : K) : L) =
            tL ^ (m : ℤ) * (tL ^ n * (((w : A) : K) : L)) := by
          rw [smul_K_eq, MulMemClass.coe_mul, MulMemClass.coe_mul, tA_pow_coe_K,
            SubmonoidClass.coe_pow, tK_coe, tK_zpow_coe, zpow_natCast]
        rw [hcoe, ← mul_assoc, ← zpow_add₀ tL_ne_zero, hmn, zpow_zero, one_mul]
        exact (w : A).2
      have hzero : (tA ^ m) • φ (Submodule.Quotient.mk (tK ^ n * ((w : A) : K))) = 0 := by
        rw [← map_smul, ← Submodule.Quotient.mk_smul,
          (Submodule.Quotient.mk_eq_zero Asub).mpr hmul_mem, map_zero]
      rw [smul_K_eq, tA_pow_coe_K] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero m tK_ne_zero)

/-- Hom identification 3: `L → Hom_A(K, K/A)` sending `z ↦ (x ↦ LtoKmodA (x * z))` is a bijection. -/
noncomputable def LtoHomKKmodA (z : L) : K →ₗ[A] KmodA where
  toFun x := LtoKmodA ((x : L) * z)
  map_add' x y := by push_cast; rw [add_mul, LtoKmodA_add]
  map_smul' a x := by
    simp only [RingHom.id_apply, smul_K_eq]
    rw [show (((a : K) * x : K) : L) * z = ((a : K) : L) * ((x : L) * z) by
      push_cast; ring]
    exact LtoKmodA_mul_A a _

lemma LtoHomKKmodA_add (z₁ z₂ : L) : LtoHomKKmodA (z₁ + z₂) = LtoHomKKmodA z₁ + LtoHomKKmodA z₂ := by
  ext x
  change LtoKmodA ((x : L) * (z₁ + z₂)) = LtoKmodA ((x : L) * z₁) + LtoKmodA ((x : L) * z₂)
  rw [mul_add, LtoKmodA_add]

lemma LtoHomKKmodA_mul_A (a : A) (z : L) : LtoHomKKmodA (((a : K) : L) * z) = a • LtoHomKKmodA z := by
  ext x
  change LtoKmodA ((x : L) * (((a : K) : L) * z)) = a • LtoKmodA ((x : L) * z)
  rw [show (x : L) * (((a : K) : L) * z) = ((a : K) : L) * ((x : L) * z) by ring]
  exact LtoKmodA_mul_A a _

lemma LtoHomKKmodA_injective : Function.Injective LtoHomKKmodA := by
  intro z₁ z₂ h
  have hdiff : ∀ x : K, (x : L) * (z₁ - z₂) ∈ subRingAhat := by
    intro x
    rw [← LtoKmodA_eq_zero_iff]
    have hx := congrArg (fun f : K →ₗ[A] KmodA => f x) h
    change LtoKmodA ((x : L) * z₁) = LtoKmodA ((x : L) * z₂) at hx
    have : LtoKmodA ((x : L) * (z₁ - z₂)) + LtoKmodA ((x : L) * z₂) = LtoKmodA ((x : L) * z₁) := by
      rw [← LtoKmodA_add, ← mul_add, sub_add_cancel]
    rw [hx] at this
    exact add_right_cancel (this.trans (zero_add _).symm)
  apply sub_eq_zero.mp
  ext j
  rw [HahnSeries.coeff_zero]
  by_cases hj : j < 0
  · have := hdiff 1 j hj
    simpa using this
  · let n : ℕ := j.toNat + 1
    have hmem := hdiff (tK ^ (-(n : ℤ))) (-1) (by omega)
    rw [tK_zpow_coe, coeff_tL_zpow_mul] at hmem
    have heq : (-1 : ℤ) - -(n : ℤ) = j := by omega
    rw [heq] at hmem
    exact hmem

lemma LtoHomKKmodA_surjective : Function.Surjective LtoHomKKmodA := by
  intro φ
  have hlift : ∀ n : ℕ, ∃ y : K, Submodule.Quotient.mk y = φ (tK ^ (-(n : ℤ))) :=
    fun n => Submodule.Quotient.mk_surjective Asub (φ (tK ^ (-(n : ℤ))))
  choose y hy using hlift
  let zseq : ℕ → L := fun n => tL ^ (n : ℤ) * (y n : L)
  have hstep : ∀ n : ℕ, tL * (y (n + 1) : L) - (y n : L) ∈ subRingAhat := by
    intro n
    have hcoe : tL * (y (n + 1) : L) - (y n : L) = ((tK * y (n + 1) - y n : K) : L) := by
      push_cast; rfl
    rw [hcoe, ← mem_Asub_iff (tK * y (n + 1) - y n)]
    rw [← Submodule.Quotient.mk_eq_zero Asub, Submodule.Quotient.mk_sub,
      show tK * y (n + 1) = tA • y (n + 1) from rfl, Submodule.Quotient.mk_smul, hy (n + 1), hy n,
      ← map_smul, sub_eq_zero]
    congr 1
    change tK * tK ^ (-((n + 1 : ℕ) : ℤ)) = tK ^ (-(n : ℤ))
    rw [mul_comm, ← zpow_add_one₀ tK_ne_zero]
    congr 1; omega
  have hstep_z : ∀ n : ℕ, ∀ j : ℤ, j < (n : ℤ) → (zseq (n + 1)).coeff j = (zseq n).coeff j := by
    intro n j hj
    have hdiff : zseq (n + 1) - zseq n = tL ^ (n : ℤ) * (tL * (y (n + 1) : L) - (y n : L)) := by
      simp only [zseq]
      have : tL ^ ((n + 1 : ℕ) : ℤ) = tL ^ (n : ℤ) * tL := by
        rw [Nat.cast_add, Nat.cast_one, zpow_add_one₀ tL_ne_zero]
      rw [this]; ring
    have h0 : (zseq (n + 1) - zseq n).coeff j = 0 := by
      rw [hdiff, coeff_tL_zpow_mul]
      exact hstep n (j - (n : ℤ)) (by omega)
    rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
    exact h0
  have hstab : ∀ m n : ℕ, m ≤ n → ∀ j : ℤ, j < (m : ℤ) → (zseq n).coeff j = (zseq m).coeff j := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst this; intro _ _; rfl
    | succ n ih =>
      intro j hj
      by_cases hlt : m ≤ n
      · rw [hstep_z n j (by omega), ih hlt j hj]
      · have : m = n + 1 := by omega
        subst this; rfl
  let idx (j : ℤ) : ℕ := max (j + 1).toNat 0
  have hidx_gt : ∀ j : ℤ, j < (idx j : ℤ) := fun j => by
    simp only [idx, max_eq_left (Nat.zero_le _)]; omega
  have hbdd : BddBelow {j : ℤ | (zseq (idx j)).coeff j ≠ 0} := by
    refine ⟨min 0 (zseq 0).order, fun j hj => ?_⟩
    by_contra hlt
    push Not at hlt
    have hj0 : j < 0 := lt_of_lt_of_le hlt (min_le_left _ _)
    have heq : (zseq (idx j)).coeff j = (zseq 0).coeff j := hstab 0 (idx j) (Nat.zero_le _) j hj0
    have hj' : (zseq 0).coeff j ≠ 0 := by
      rw [← heq]
      exact hj
    have hle : (zseq 0).order ≤ j := HahnSeries.order_le_of_coeff_ne_zero hj'
    have hlt2 : j < (zseq 0).order := lt_of_lt_of_le hlt (min_le_right _ _)
    omega
  let z : L :=
    { coeff := fun j => (zseq (idx j)).coeff j
      isPWO_support' := isPWO_of_bddBelow hbdd }
  have hz_approx : ∀ n : ℕ, tL ^ (-(n : ℤ)) * z - (y n : L) ∈ subRingAhat := by
    intro n j hj
    rw [HahnSeries.coeff_sub, coeff_tL_zpow_mul]
    have hjn : j - -(n : ℤ) < (n : ℤ) := by omega
    have hzcoeff : z.coeff (j - -(n : ℤ)) = (zseq n).coeff (j - -(n : ℤ)) := by
      change (zseq (idx (j - -(n : ℤ)))).coeff (j - -(n : ℤ)) = _
      by_cases hle : n ≤ idx (j - -(n : ℤ))
      · exact hstab n (idx (j - -(n : ℤ))) hle _ hjn
      · exact (hstab (idx (j - -(n : ℤ))) n (by omega) _ (hidx_gt _)).symm
    rw [hzcoeff]
    simp only [zseq, coeff_tL_zpow_mul]
    have : j - -(n : ℤ) - (n : ℤ) = j := by omega
    rw [this, sub_self]
  refine ⟨z, ?_⟩
  ext x
  change LtoKmodA ((x : L) * z) = φ x
  by_cases hx : x = 0
  · subst hx; simp [LtoKmodA_eq_zero_iff, subRingAhat.zero_mem]
  · obtain ⟨m, w, rfl⟩ := K_eq_tK_zpow_mul_unit hx
    by_cases hm : 0 ≤ m
    · let a : A := tA ^ m.toNat * (w : A)
      have hx_eq : tK ^ m * ((w : A) : K) = a • (1 : K) := by
        simp only [smul_K_eq, mul_one, a, MulMemClass.coe_mul, tA_pow_coe_K]
        congr 1
        have : m = (m.toNat : ℤ) := (Int.toNat_of_nonneg hm).symm
        conv_lhs => rw [this, zpow_natCast]
      rw [hx_eq, map_smul]
      have h1 : LtoKmodA ((1 : K).1 * z) = φ 1 := by
        have h0 : φ 1 = Submodule.Quotient.mk (y 0) := by
          have := (hy 0).symm
          simpa using this
        rw [h0]
        apply LtoKmodA_eq_mk_of_sub_mem
        simpa using hz_approx 0
      rw [show ((a • (1 : K) : K) : L) * z = ((a : K) : L) * ((1 : K).1 * z) by
        simp only [smul_K_eq]; push_cast; ring, LtoKmodA_mul_A, h1]
    · push Not at hm
      let n : ℕ := (-m).toNat
      have hmn : m = -(n : ℤ) := by omega
      rw [hmn]
      have hx_eq : tK ^ (-(n : ℤ)) * ((w : A) : K) = (w : A) • (tK ^ (-(n : ℤ))) := by
        simp only [smul_K_eq]; ring
      rw [hx_eq, map_smul]
      have hn : LtoKmodA ((tK ^ (-(n : ℤ)) : K).1 * z) = φ (tK ^ (-(n : ℤ))) := by
        rw [← hy n]
        apply LtoKmodA_eq_mk_of_sub_mem
        rw [tK_zpow_coe]
        exact hz_approx n
      rw [show (((w : A) • tK ^ (-(n : ℤ)) : K) : L) * z =
          (((w : A) : K) : L) * ((tK ^ (-(n : ℤ)) : K).1 * z) by
        simp only [smul_K_eq]; push_cast; ring, LtoKmodA_mul_A, hn]

/-- Hom identification 4: an element `z : L` gives a map `K → K/A` killing `A` iff `z ∈ k[[t]]`. -/
lemma LtoHomKKmodA_kills_A_iff (z : L) :
    (∀ x ∈ Asub, LtoHomKKmodA z x = 0) ↔ z ∈ subRingAhat := by
  constructor
  · intro h
    have h1 := h 1 ((mem_Asub_iff 1).mpr subRingAhat.one_mem)
    change LtoKmodA ((1 : L) * z) = 0 at h1
    rwa [one_mul, LtoKmodA_eq_zero_iff] at h1
  · intro hz x hx
    rw [mem_Asub_iff] at hx
    change LtoKmodA ((x : L) * z) = 0
    rw [LtoKmodA_eq_zero_iff]
    exact subRingAhat.mul_mem hx hz



/-- Helper 1 for the abstract counterexample package: any `A`-linear map `L → K` landing in `k[[t]]` is zero. -/
lemma L_to_K_eq_zero_of_mem_Ahat (h : L → K)
    (hsmul : ∀ (a : A) (z : L), h (((a : K) : L) * z) = (a : K) * h z)
    (hA : ∀ z : L, (h z : L) ∈ subRingAhat) : ∀ z : L, h z = 0 := by
  intro z
  have hdiv : ∀ n : ℕ, ∀ m : ℤ, m < (n : ℤ) → (h z : L).coeff m = 0 := by
    intro n m hm
    have hmul : (((tA ^ n : A) : K) : L) * (tL ^ (-(n : ℤ)) * z) = z := by
      rw [tA_pow_coe_K, SubmonoidClass.coe_pow, tK_coe, ← zpow_natCast, ← mul_assoc,
        ← zpow_add₀ tL_ne_zero, add_neg_cancel, zpow_zero, one_mul]
    have hh := hsmul (tA ^ n) (tL ^ (-(n : ℤ)) * z)
    rw [hmul, tA_pow_coe_K] at hh
    have hcoe : (h z : L) = tL ^ (n : ℤ) * (h (tL ^ (-(n : ℤ)) * z) : L) := by
      rw [hh, MulMemClass.coe_mul, SubmonoidClass.coe_pow, tK_coe, zpow_natCast]
    rw [hcoe, coeff_tL_zpow_mul]
    exact hA (tL ^ (-(n : ℤ)) * z) (m - (n : ℤ)) (by omega)
  apply Subtype.ext
  ext m
  rw [ZeroMemClass.coe_zero, HahnSeries.coeff_zero]
  by_cases hm : m < 0
  · exact hA z m hm
  · exact hdiv (m.toNat + 1) m (by omega)

/-- Helper 2 for the abstract counterexample package: if `h(z) - c * z ∈ k[[t]]` for all `z ∈ L`, then `c = 0`. -/
lemma ev_inj_concrete (c : K) (h : L → K)
    (hsmul : ∀ (a : A) (z : L), h (((a : K) : L) * z) = (a : K) * h z)
    (hmod : ∀ z : L, (h z : L) - (c : L) * z ∈ subRingAhat) : c = 0 := by
  have hu_eq : (h uL : L) = (c : L) * uL := by
    apply sub_eq_zero.mp
    ext j
    rw [HahnSeries.coeff_zero]
    by_cases hj : j < 0
    · exact hmod uL j hj
    · let n : ℕ := j.toNat + 1
      have hstep : h (tL ^ (-(n : ℤ)) * uL) = tK ^ (-(n : ℤ)) * h uL := by
        have hmul : (((tA ^ n : A) : K) : L) * (tL ^ (-(n : ℤ)) * uL) = uL := by
          rw [tA_pow_coe_K, SubmonoidClass.coe_pow, tK_coe, ← zpow_natCast, ← mul_assoc,
            ← zpow_add₀ tL_ne_zero, add_neg_cancel, zpow_zero, one_mul]
        have hh := hsmul (tA ^ n) (tL ^ (-(n : ℤ)) * uL)
        rw [hmul, tA_pow_coe_K] at hh
        calc h (tL ^ (-(n : ℤ)) * uL)
            = tK ^ (-(n : ℤ)) * (tK ^ (n : ℤ) * h (tL ^ (-(n : ℤ)) * uL)) := by
              rw [← mul_assoc, ← zpow_add₀ tK_ne_zero, neg_add_cancel, zpow_zero, one_mul]
          _ = tK ^ (-(n : ℤ)) * h uL := by rw [zpow_natCast, ← hh]
      have hm := hmod (tL ^ (-(n : ℤ)) * uL) (-1) (by omega)
      rw [hstep, MulMemClass.coe_mul, tK_zpow_coe,
        show tL ^ (-(n : ℤ)) * (h uL : L) - (c : L) * (tL ^ (-(n : ℤ)) * uL) =
          tL ^ (-(n : ℤ)) * ((h uL : L) - (c : L) * uL) by ring,
        coeff_tL_zpow_mul] at hm
      have heq : (-1 : ℤ) - -(n : ℤ) = j := by omega
      rwa [heq] at hm
  by_contra hc
  have hcL : (c : L) ≠ 0 := Subtype.coe_ne_coe.mpr hc
  have hu_K : uL ∈ K := by
    have : uL = (((c⁻¹ * h uL) : K) : L) := by
      push_cast
      rw [hu_eq, inv_mul_cancel_left₀ hcL]
    rw [this]
    exact (c⁻¹ * h uL).2
  exact uL_not_mem_K hu_K

/-! ## Section 4: Abstract homological algebra (parameterized so typeclass search stays instant) -/

/-- Abstract bundle of the algebraic properties of `(A, K, K/A, L)` needed to construct the
dualizing complex `I = [K → K/A]` and prove `K[0] ≃ D(D(K[0]))`. -/
structure CounterexampleData where
  R : Type
  [commRingR : CommRing R]
  [noethR : IsNoetherianRing R]
  F : Type
  [fieldF : Field F]
  [algRF : Algebra R F]
  alg_inj : Function.Injective (algebraMap R F)
  Q : Type
  [addQ : AddCommGroup Q]
  [modRQ : Module R Q]
  π : F →ₗ[R] Q
  π_surj : Function.Surjective π
  π_ker : ∀ x : F, π x = 0 ↔ ∃ a : R, algebraMap R F a = x
  injF : CategoryTheory.Injective (ModuleCat.of R F)
  injQ : CategoryTheory.Injective (ModuleCat.of R Q)
  not_fin_F : ¬ Module.Finite R F
  L : Type
  [fieldL : Field L]
  incl : F →+* L
  Ahat : Subring L
  LtoQ : L → Q
  LtoQ_add : ∀ x y : L, LtoQ (x + y) = LtoQ x + LtoQ y
  LtoQ_mul_R : ∀ (a : R) (z : L), LtoQ (incl (algebraMap R F a) * z) = a • LtoQ z
  LtoQ_incl : ∀ x : F, LtoQ (incl x) = π x
  LtoQ_eq_zero_iff : ∀ z : L, LtoQ z = 0 ↔ z ∈ Ahat
  L_eq_F_add_Ahat : ∀ z : L, ∃ (x : F) (r : L), r ∈ Ahat ∧ z = incl x + r
  hom_F_F : ∀ φ : F →ₗ[R] F, ∀ x : F, φ x = φ 1 * x
  hom_Q_F : ∀ φ : Q →ₗ[R] F, φ = 0
  LtoHom_inj : ∀ z₁ z₂ : L, (∀ x : F, LtoQ (incl x * z₁) = LtoQ (incl x * z₂)) → z₁ = z₂
  LtoHom_surj : ∀ φ : F →ₗ[R] Q, ∃ z : L, ∀ x : F, LtoQ (incl x * z) = φ x
  u : L
  coord0 : L → F
  coord1 : L → F
  coord_spec : ∀ z : L, z = incl (coord0 z) + incl (coord1 z) * u
  coord0_add : ∀ x y : L, coord0 (x + y) = coord0 x + coord0 y
  coord1_add : ∀ x y : L, coord1 (x + y) = coord1 x + coord1 y
  coord0_mul : ∀ (c : F) (y : L), coord0 (incl c * y) = c * coord0 y
  coord1_mul : ∀ (c : F) (y : L), coord1 (incl c * y) = c * coord1 y
  coord0_incl : ∀ x : F, coord0 (incl x) = x
  coord1_incl : ∀ x : F, coord1 (incl x) = 0
  no_div_Ahat : ∀ (h : L → F),
    (∀ (a : R) (z : L), h (incl (algebraMap R F a) * z) = algebraMap R F a * h z) →
    (∀ z, incl (h z) ∈ Ahat) →
    ∀ z, h z = 0
  ev_inj : ∀ (c : F) (h : L → F),
    (∀ (a : R) (z : L), h (incl (algebraMap R F a) * z) = algebraMap R F a * h z) →
    (∀ z, incl (h z) - incl c * z ∈ Ahat) →
    c = 0

section HomologicalPart

variable (D : CounterexampleData)

local instance : CommRing D.R := D.commRingR
local instance : IsNoetherianRing D.R := D.noethR
local instance : Field D.F := D.fieldF
local instance : Algebra D.R D.F := D.algRF
local instance : AddCommGroup D.Q := D.addQ
local instance : Module D.R D.Q := D.modRQ
local instance : Field D.L := D.fieldL

private lemma modHom_add_v {X Y : CochainComplex (ModuleCat.{0} D.R) ℤ} {n : ℤ}
    (f g : (modHomComplex X Y).X n) (p q : ℤ) (hpq : p + n = q) :
    CochainComplex.HomComplex.Cochain.v (f + g) p q hpq =
      CochainComplex.HomComplex.Cochain.v f p q hpq +
        CochainComplex.HomComplex.Cochain.v g p q hpq := rfl

private lemma modHom_smul_v {X Y : CochainComplex (ModuleCat.{0} D.R) ℤ} {n : ℤ}
    (a : D.R) (f : (modHomComplex X Y).X n) (p q : ℤ) (hpq : p + n = q) :
    CochainComplex.HomComplex.Cochain.v (a • f) p q hpq =
      a • CochainComplex.HomComplex.Cochain.v f p q hpq := rfl

private lemma negOnePow_one_smul {M : Type*} [AddCommGroup M] (x : M) :
    (1 : ℤ).negOnePow • x = -x := by
  rw [Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]

private lemma LtoQ_neg (z : D.L) : D.LtoQ (-z) = -D.LtoQ z := by
  rw [eq_neg_iff_add_eq_zero, ← D.LtoQ_add, neg_add_cancel, D.LtoQ_eq_zero_iff]
  exact D.Ahat.zero_mem

private lemma LtoQ_sub (z₁ z₂ : D.L) : D.LtoQ (z₁ - z₂) = D.LtoQ z₁ - D.LtoQ z₂ := by
  rw [sub_eq_add_neg, D.LtoQ_add, LtoQ_neg, ← sub_eq_add_neg]

private noncomputable def LtoHom (z : D.L) : D.F →ₗ[D.R] D.Q where
  toFun x := D.LtoQ (D.incl x * z)
  map_add' x y := by rw [map_add, add_mul, D.LtoQ_add]
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, mul_assoc]
    exact D.LtoQ_mul_R a (D.incl x * z)

private lemma LtoHom_add (z₁ z₂ : D.L) : LtoHom D (z₁ + z₂) = LtoHom D z₁ + LtoHom D z₂ := by
  apply LinearMap.ext; intro x
  change D.LtoQ (D.incl x * (z₁ + z₂)) = D.LtoQ (D.incl x * z₁) + D.LtoQ (D.incl x * z₂)
  rw [mul_add, D.LtoQ_add]

private lemma LtoHom_mul_R (a : D.R) (z : D.L) :
    LtoHom D (D.incl (algebraMap D.R D.F a) * z) = a • LtoHom D z := by
  apply LinearMap.ext; intro x
  change D.LtoQ (D.incl x * (D.incl (algebraMap D.R D.F a) * z)) = a • D.LtoQ (D.incl x * z)
  rw [mul_left_comm]
  exact D.LtoQ_mul_R a (D.incl x * z)

/-- Criterion for a morphism `φ : single_0(M₀) ⟶ Y` of cochain complexes of `D.R`-modules to be a
quasi-isomorphism. -/
private lemma quasiIso_fromSingle
    {M₀ : ModuleCat.{0} D.R} {Y : CochainComplex (ModuleCat.{0} D.R) ℤ}
    (φ : (HomologicalComplex.single (ModuleCat.{0} D.R) (ComplexShape.up ℤ) 0).obj M₀ ⟶ Y)
    (hexact : ∀ n : ℤ, n ≠ 0 → ∀ z : Y.X n, (Y.d n (n + 1)).hom z = 0 →
      ∃ w : Y.X (n - 1), (Y.d (n - 1) n).hom w = z)
    (hinj : ∀ m : M₀, ∀ w : Y.X (-1),
      (Y.d (-1) 0).hom w =
        (φ.f 0).hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M₀).inv.hom m) →
      m = 0)
    (hsurj : ∀ z : Y.X 0, (Y.d 0 1).hom z = 0 →
      ∃ (m : M₀) (w : Y.X (-1)),
        z = (φ.f 0).hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M₀).inv.hom m) +
          (Y.d (-1) 0).hom w) :
    QuasiIso φ := by
  rw [quasiIso_iff]
  intro n
  by_cases hn : n = 0
  · subst hn
    rw [quasiIsoAt_iff' φ (-1) 0 1 (by simp) (by simp)]
    rw [ShortComplex.quasiIso_iff]
    let X := (HomologicalComplex.single (ModuleCat.{0} D.R) (ComplexShape.up ℤ) 0).obj M₀
    let S₁ := X.sc' (-1) 0 1
    let S₂ := Y.sc' (-1) 0 1
    let ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} D.R)
      (ComplexShape.up ℤ) (-1) 0 1).map φ
    let hmap : S₁.moduleCatLeftHomologyData.H ⟶ S₂.moduleCatLeftHomologyData.H :=
      S₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap ψ ≫ S₂.moduleCatHomologyIso.hom
    have hcomm : S₁.moduleCatLeftHomologyData.π ≫ hmap =
        (S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap ψ ≫ S₂.moduleCatCyclesIso.hom) ≫
          S₂.moduleCatLeftHomologyData.π := by
      dsimp only [hmap]
      rw [← Category.assoc, ← ShortComplex.moduleCatCyclesIso_inv_π,
        Category.assoc, Category.assoc, ShortComplex.homologyπ_naturality_assoc,
        ShortComplex.π_moduleCatCyclesIso_hom, Category.assoc]
    have hcyc_mor :
        (S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap ψ ≫ S₂.moduleCatCyclesIso.hom) ≫
          S₂.moduleCatLeftHomologyData.i = S₁.moduleCatLeftHomologyData.i ≫ ψ.τ₂ := by
      rw [Category.assoc, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i,
        ShortComplex.cyclesMap_i, ShortComplex.moduleCatCyclesIso_inv_iCycles_assoc]
    have hcyc : ∀ c : LinearMap.ker S₁.g.hom,
        ((S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap ψ ≫ S₂.moduleCatCyclesIso.hom).hom c).1 =
          ψ.τ₂.hom c.1 := fun c => congrArg (fun g => g.hom c) hcyc_mor
    have hker : ∀ c : LinearMap.ker S₁.g.hom, ψ.τ₂.hom c.1 ∈ LinearMap.ker S₂.g.hom := by
      intro c
      rw [LinearMap.mem_ker]
      have h0 : (S₁.g ≫ ψ.τ₃).hom c.1 = 0 := by
        change ψ.τ₃.hom (S₁.g.hom c.1) = 0
        rw [LinearMap.mem_ker.mp c.2, map_zero]
      have hc := congrArg (fun f => f.hom c.1) ψ.comm₂₃
      exact hc.trans h0
    have hmap_apply : ∀ c : LinearMap.ker S₁.g.hom,
        hmap.hom (Submodule.Quotient.mk c) = Submodule.Quotient.mk ⟨ψ.τ₂.hom c.1, hker c⟩ := by
      intro c
      have h1 := congrArg (fun g => g.hom c) hcomm
      change hmap.hom (Submodule.Quotient.mk c) =
        Submodule.Quotient.mk ((S₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap ψ ≫
          S₂.moduleCatCyclesIso.hom).hom c) at h1
      rw [h1]
      congr 1
      exact Subtype.ext (hcyc c)
    have hbij : Function.Bijective hmap.hom := by
      constructor
      · intro q₁ q₂ hq
        obtain ⟨c₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨c₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        rw [hmap_apply, hmap_apply] at hq
        change (Submodule.Quotient.mk ⟨ψ.τ₂.hom c₁.1, hker c₁⟩ :
            LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) =
          Submodule.Quotient.mk ⟨ψ.τ₂.hom c₂.1, hker c₂⟩ at hq
        rw [Submodule.Quotient.eq] at hq
        obtain ⟨w, hw⟩ := hq
        let x₁ : X.X 0 := c₁.1
        let x₂ : X.X 0 := c₂.1
        let d : X.X 0 := x₁ - x₂
        have hw' : (Y.d (-1) 0).hom w = (φ.f 0).hom d := by
          have h1 := congrArg Subtype.val hw
          change (Y.d (-1) 0).hom w = (φ.f 0).hom x₁ - (φ.f 0).hom x₂ at h1
          rw [h1, ← map_sub]
        let m : M₀ := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M₀).hom.hom d
        have hm_eq : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M₀).inv.hom m = d := by
          change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M₀).hom ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M₀).inv).hom d = d
          rw [Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]
        rw [← hm_eq] at hw'
        have hm0 : m = 0 := hinj m w hw'
        have hdiff0 : d = 0 := by rw [← hm_eq, hm0, map_zero]
        have hc_eq : c₁ = c₂ := Subtype.ext (sub_eq_zero.mp (show x₁ - x₂ = 0 from hdiff0))
        rw [hc_eq]
      · intro q
        obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        let z0 : Y.X 0 := z
        have hz' : (Y.d 0 1).hom z0 = 0 := LinearMap.mem_ker.mp hz
        obtain ⟨m, w, hzw⟩ := hsurj z0 hz'
        let x₀ : X.X 0 := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M₀).inv.hom m
        have hx₀ : (x₀ : S₁.X₂) ∈ LinearMap.ker S₁.g.hom := by
          change (X.d 0 1).hom x₀ = 0
          have h0 : X.d 0 1 = 0 := rfl
          rw [h0, ModuleCat.hom_zero, LinearMap.zero_apply]
        refine ⟨Submodule.Quotient.mk ⟨x₀, hx₀⟩, ?_⟩
        rw [hmap_apply]
        change (Submodule.Quotient.mk ⟨ψ.τ₂.hom x₀, hker ⟨x₀, hx₀⟩⟩ :
            LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) =
          Submodule.Quotient.mk ⟨z, hz⟩
        rw [Submodule.Quotient.eq]
        refine ⟨-w, Subtype.ext ?_⟩
        change (Y.d (-1) 0).hom (-w) = (φ.f 0).hom x₀ - z0
        rw [map_neg, hzw]
        abel
    have : IsIso hmap := (ConcreteCategory.isIso_iff_bijective hmap).mpr hbij
    have hEq : ShortComplex.homologyMap ψ =
        S₁.moduleCatHomologyIso.hom ≫ hmap ≫ S₂.moduleCatHomologyIso.inv := by
      dsimp only [hmap]
      rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change IsIso (ShortComplex.homologyMap ψ)
    rw [hEq]
    infer_instance
  · have hX_exact : ((HomologicalComplex.single (ModuleCat.{0} D.R) (ComplexShape.up ℤ) 0).obj M₀).ExactAt n :=
      ShortComplex.exact_of_isZero_X₂ _
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M₀ n hn)
    rw [quasiIsoAt_iff_exactAt φ n hX_exact]
    rw [Y.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    exact hexact n hn

/-- The 2-term injective resolution `I_cx = [F → Q]` in degrees `0` and `1`. -/
private noncomputable def I_cx : CochainComplex (ModuleCat.{0} D.R) ℤ where
  X i :=
    if i = 0 then ModuleCat.of D.R D.F
    else if i = 1 then ModuleCat.of D.R D.Q
    else ModuleCat.of D.R PUnit
  d i j :=
    if h : i = 0 ∧ j = 1 then
      eqToHom (by simp [h.1]) ≫ ModuleCat.ofHom D.π ≫ eqToHom (by simp [h.2])
    else 0
  shape i j hij := by
    rw [dif_neg]
    rintro ⟨rfl, rfl⟩
    exact hij (by simp)
  d_comp_d' i j k hij hjk := by
    have hi : i + 1 = j := hij
    have hj : j + 1 = k := hjk
    by_cases h0 : i = 0 ∧ j = 1
    · have h1 : ¬ (j = 0 ∧ k = 1) := fun h => by omega
      rw [dif_pos h0, dif_neg h1, Limits.comp_zero]
    · rw [dif_neg h0, Limits.zero_comp]

private noncomputable def I_cx_X0 : (I_cx D).X 0 ≅ ModuleCat.of D.R D.F := eqToIso (by simp [I_cx])
private noncomputable def I_cx_X1 : (I_cx D).X 1 ≅ ModuleCat.of D.R D.Q := eqToIso (by simp [I_cx])

private lemma I_cx_X_subsingleton {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : Subsingleton ((I_cx D).X n) := by
  have h : (I_cx D).X n = ModuleCat.of D.R PUnit := by simp [I_cx, h0, h1]
  rw [h]; infer_instance

private lemma I_cx_X_isZero {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : Limits.IsZero ((I_cx D).X n) :=
  ModuleCat.isZero_iff_subsingleton.mpr (I_cx_X_subsingleton D h0 h1)

private lemma I_cx_d01 :
    (I_cx_X0 D).inv ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom = ModuleCat.ofHom D.π := by
  have hd : (I_cx D).d 0 1 = (I_cx_X0 D).hom ≫ ModuleCat.ofHom D.π ≫ (I_cx_X1 D).inv := by
    change (if h : (0 : ℤ) = 0 ∧ (1 : ℤ) = 1 then _ else 0) = _
    rw [dif_pos ⟨rfl, rfl⟩]
    rfl
  rw [hd, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private lemma I_cx_isStrictlyGE : (I_cx D).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi; exact I_cx_X_isZero D (by omega) (by omega)

private lemma I_cx_isStrictlyLE : (I_cx D).IsStrictlyLE 1 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi; exact I_cx_X_isZero D (by omega) (by omega)

private lemma I_cx_injective (n : ℤ) : Injective ((I_cx D).X n) := by
  by_cases h0 : n = 0
  · subst h0; exact Injective.of_iso (I_cx_X0 D).symm D.injF
  · by_cases h1 : n = 1
    · subst h1; exact Injective.of_iso (I_cx_X1 D).symm D.injQ
    · exact (I_cx_X_isZero D h0 h1).injective

private lemma I_cx_homology_finite (n : ℤ) : Module.Finite D.R ((I_cx D).homology n) := by
  by_cases h0 : n = 0
  · subst h0
    let S := (I_cx D).sc' (-1) 0 1
    let eH : (I_cx D).homology 0 ≅ S.moduleCatLeftHomologyData.H :=
      (I_cx D).homologyIsoSc' (-1) 0 1 (by simp) (by simp) ≪≫ S.moduleCatHomologyIso
    let ι0 : D.R →ₗ[D.R] S.X₂ :=
      { toFun := fun a => (I_cx_X0 D).inv.hom (algebraMap D.R D.F a)
        map_add' := fun a b => by rw [map_add, map_add]; rfl
        map_smul' := fun r a => by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul, ← Algebra.smul_def, map_smul]; rfl }
    have hmem : ∀ a : D.R, ι0 a ∈ LinearMap.ker S.g.hom := by
      intro a
      rw [LinearMap.mem_ker]
      have hd := congrArg (fun g => g.hom (algebraMap D.R D.F a)) (I_cx_d01 D)
      change (I_cx_X1 D).hom.hom (((I_cx D).d 0 1).hom ((I_cx_X0 D).inv.hom (algebraMap D.R D.F a))) =
        D.π (algebraMap D.R D.F a) at hd
      rw [(D.π_ker _).mpr ⟨a, rfl⟩] at hd
      have h0 : (I_cx_X1 D).hom.hom (((I_cx D).d 0 1).hom ((I_cx_X0 D).inv.hom (algebraMap D.R D.F a))) =
          (I_cx_X1 D).hom.hom 0 := by
        rw [hd, map_zero]
      exact (ModuleCat.mono_iff_injective (I_cx_X1 D).hom).mp inferInstance h0
    let gR : D.R →ₗ[D.R] LinearMap.ker S.g.hom := ι0.codRestrict (LinearMap.ker S.g.hom) hmem
    let fR : D.R →ₗ[D.R] S.moduleCatLeftHomologyData.H := (Submodule.mkQ _).comp gR
    have hfR_surj : Function.Surjective fR := by
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hx0 : ((I_cx D).d 0 1).hom x = 0 := LinearMap.mem_ker.mp hx
      let x0 : (I_cx D).X 0 := x
      let xF : D.F := (I_cx_X0 D).hom.hom x0
      have hxF_eq : (I_cx_X0 D).inv.hom xF = x0 := by
        change ((I_cx_X0 D).hom ≫ (I_cx_X0 D).inv).hom x0 = x0
        rw [Iso.hom_inv_id, ModuleCat.hom_id, LinearMap.id_apply]
      have hπ0 : D.π xF = 0 := by
        have hd := congrArg (fun g => g.hom xF) (I_cx_d01 D)
        change (I_cx_X1 D).hom.hom (((I_cx D).d 0 1).hom ((I_cx_X0 D).inv.hom xF)) = D.π xF at hd
        rw [hxF_eq, hx0, map_zero] at hd
        exact hd.symm
      obtain ⟨a, ha⟩ := (D.π_ker xF).mp hπ0
      refine ⟨a, ?_⟩
      change Submodule.Quotient.mk (gR a) = Submodule.Quotient.mk ⟨x, hx⟩
      congr 1; apply Subtype.ext
      change (I_cx_X0 D).inv.hom (algebraMap D.R D.F a) = x0
      rw [ha, hxF_eq]
    have hfinH : Module.Finite D.R S.moduleCatLeftHomologyData.H :=
      Module.Finite.of_surjective fR hfR_surj
    exact Module.Finite.equiv eH.symm.toLinearEquiv
  · have hex : (I_cx D).ExactAt n := by
      by_cases h1 : n = 1
      · subst h1
        rw [(I_cx D).exactAt_iff' 0 1 2 (by simp) (by simp)]
        rw [ShortComplex.moduleCat_exact_iff]
        intro z _
        obtain ⟨xF, hxF⟩ := D.π_surj ((I_cx_X1 D).hom.hom z)
        refine ⟨(I_cx_X0 D).inv.hom xF, ?_⟩
        apply (ModuleCat.mono_iff_injective (I_cx_X1 D).hom).mp inferInstance
        exact (congrArg (fun g => g.hom xF) (I_cx_d01 D)).trans hxF
      · exact ShortComplex.exact_of_isZero_X₂ _ (I_cx_X_isZero D h0 h1)
    have hzero : Limits.IsZero ((I_cx D).homology n) := hex.isZero_homology
    have : Subsingleton ((I_cx D).homology n) := ModuleCat.isZero_iff_subsingleton.mp hzero
    exact ⟨⟨∅, by
      ext x
      exact ⟨fun _ => trivial, fun _ => by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩⟩

private lemma homII_exact (n : ℤ) (hn : n ≠ 0) (z : (modHomComplex (I_cx D) (I_cx D)).X n)
    (_ : ((modHomComplex (I_cx D) (I_cx D)).d n (n + 1)).hom z = 0) :
    ∃ w : (modHomComplex (I_cx D) (I_cx D)).X (n - 1),
      ((modHomComplex (I_cx D) (I_cx D)).d (n - 1) n).hom w = z := by
  by_cases h1 : n = 1
  · subst h1
    let zc : CochainComplex.HomComplex.Cochain (I_cx D) (I_cx D) 1 := z
    let φ : D.F →ₗ[D.R] D.Q := ((I_cx_X0 D).inv ≫ zc.v 0 1 (by omega) ≫ (I_cx_X1 D).hom).hom
    obtain ⟨fL, hfL⟩ := D.LtoHom_surj φ
    obtain ⟨xF, rL, hrL, hsplit⟩ := D.L_eq_F_add_Ahat fL
    let w0 : D.F →ₗ[D.R] D.F :=
      { toFun := fun x => xF * x
        map_add' := fun x y => mul_add xF x y
        map_smul' := fun a x => by simp only [RingHom.id_apply, Algebra.smul_def]; ring }
    -- Define `w1 : D.Q →ₗ[D.R] D.Q` induced by `x ↦ LtoQ (incl x * (-rL))`
    have hw1_wd : ∀ x₁ x₂ : D.F, D.π x₁ = D.π x₂ →
        D.LtoQ (D.incl x₁ * (-rL)) = D.LtoQ (D.incl x₂ * (-rL)) := by
      intro x₁ x₂ hπ
      have hsub : D.π (x₁ - x₂) = 0 := by rw [map_sub, hπ, sub_self]
      obtain ⟨a, ha⟩ := (D.π_ker (x₁ - x₂)).mp hsub
      apply sub_eq_zero.mp
      rw [← LtoQ_sub, ← sub_mul, ← map_sub, ← ha, D.LtoQ_mul_R]
      have h0 : D.LtoQ (-rL) = 0 := (D.LtoQ_eq_zero_iff (-rL)).mpr (D.Ahat.neg_mem hrL)
      rw [h0, smul_zero]
    let w1 : D.Q →ₗ[D.R] D.Q :=
      { toFun := fun q => D.LtoQ (D.incl (D.π_surj q).choose * (-rL))
        map_add' := fun q₁ q₂ => by
          rw [← D.LtoQ_add, ← add_mul, ← map_add]
          apply hw1_wd
          rw [map_add, (D.π_surj (q₁ + q₂)).choose_spec, (D.π_surj q₁).choose_spec,
            (D.π_surj q₂).choose_spec]
        map_smul' := fun a q => by
          simp only [RingHom.id_apply]
          rw [← D.LtoQ_mul_R a, ← mul_assoc, ← map_mul, ← Algebra.smul_def]
          apply hw1_wd
          rw [map_smul, (D.π_surj (a • q)).choose_spec, (D.π_surj q).choose_spec] }
    have hw1_π : ∀ x : D.F, w1 (D.π x) = D.LtoQ (D.incl x * (-rL)) := fun x =>
      hw1_wd _ _ (D.π_surj (D.π x)).choose_spec
    let w : CochainComplex.HomComplex.Cochain (I_cx D) (I_cx D) 0 :=
      CochainComplex.HomComplex.Cochain.mk fun p q hpq =>
        if hp0 : p = 0 then
          eqToHom (by rw [hp0]) ≫ (I_cx_X0 D).hom ≫ ModuleCat.ofHom w0 ≫ (I_cx_X0 D).inv ≫
            eqToHom (by congr 1; omega)
        else if hp1 : p = 1 then
          eqToHom (by rw [hp1]) ≫ (I_cx_X1 D).hom ≫ ModuleCat.ofHom w1 ≫ (I_cx_X1 D).inv ≫
            eqToHom (by congr 1; omega)
        else 0
    refine ⟨w, ?_⟩
    change CochainComplex.HomComplex.δ 0 1 w = zc
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    by_cases hp0 : p = 0
    · subst hp0
      have hq1 : q = 1 := by omega
      subst hq1
      rw [CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) w 0 1 hpq 0 1 rfl rfl]
      apply (cancel_epi (I_cx_X0 D).inv).mp
      apply (cancel_mono (I_cx_X1 D).hom).mp
      have hw0 : w.v 0 0 (add_zero 0) = (I_cx_X0 D).hom ≫ ModuleCat.ofHom w0 ≫ (I_cx_X0 D).inv := by
        simp only [w, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      have hw1 : w.v 1 1 (add_zero 1) = (I_cx_X1 D).hom ≫ ModuleCat.ofHom w1 ≫ (I_cx_X1 D).inv := by
        simp only [w, CochainComplex.HomComplex.Cochain.mk_v, dif_neg (by decide : (1 : ℤ) ≠ 0),
          dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
      have hcomp1 : (I_cx_X0 D).inv ≫ w.v 0 0 (add_zero 0) ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom =
          ModuleCat.ofHom w0 ≫ ModuleCat.ofHom D.π := by
        rw [hw0]; simp only [Category.assoc, Iso.inv_hom_id_assoc]; rw [I_cx_d01 D]
      have hcomp2 : (I_cx_X0 D).inv ≫ (I_cx D).d 0 1 ≫ w.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom =
          ModuleCat.ofHom D.π ≫ ModuleCat.ofHom w1 := by
        rw [hw1]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← Category.assoc ((I_cx D).d 0 1), ← Category.assoc (I_cx_X0 D).inv, I_cx_d01 D]
      rw [Category.assoc, Category.assoc, negOnePow_one_smul, Preadditive.add_comp,
        Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg,
        Category.assoc, Category.assoc, hcomp1, hcomp2]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change D.π (xF * x) + -(w1 (D.π x)) = φ x
      rw [← hfL x, hw1_π x, ← D.LtoQ_incl (xF * x), map_mul, mul_neg, LtoQ_neg, neg_neg,
        ← D.LtoQ_add, hsplit, mul_add, mul_comm (D.incl xF) (D.incl x)]
    · by_cases hp1 : p = 1
      · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
      · exact (I_cx_X_isZero D hp0 hp1).eq_of_src _ _
  · refine ⟨0, ?_⟩
    rw [map_zero]
    symm
    let zc : CochainComplex.HomComplex.Cochain (I_cx D) (I_cx D) n := z
    change zc = 0
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    by_cases hneg1 : n = -1
    · subst hneg1
      by_cases hp1 : p = 1
      · subst hp1
        have hq0 : q = 0 := by omega
        subst hq0
        let ψ : D.Q →ₗ[D.R] D.F := ((I_cx_X1 D).inv ≫ zc.v 1 0 hpq ≫ (I_cx_X0 D).hom).hom
        have hψ0 : ψ = 0 := D.hom_Q_F ψ
        apply (cancel_epi (I_cx_X1 D).inv).mp
        apply (cancel_mono (I_cx_X0 D).hom).mp
        rw [CochainComplex.HomComplex.Cochain.zero_v, Limits.comp_zero, Limits.zero_comp,
          Category.assoc]
        exact ModuleCat.hom_ext hψ0
      · by_cases hp0 : p = 0
        · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
        · exact (I_cx_X_isZero D hp0 hp1).eq_of_src _ _
    · by_cases hp0 : p = 0
      · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
      · by_cases hp1 : p = 1
        · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
        · exact (I_cx_X_isZero D hp0 hp1).eq_of_src _ _

private lemma homothetiesMap_f_zero_apply (a : D.R) :
    ((homothetiesMap (I_cx D)).f 0).hom
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.R)).inv.hom a) =
      a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 (I_cx D)) := by
  let φ : ModuleCat.of D.R D.R ⟶ (modHomComplex (I_cx D) (I_cx D)).X 0 :=
    ModuleCat.ofHom
      { toFun := fun b => b • CochainComplex.HomComplex.Cochain.ofHom (𝟙 (I_cx D))
        map_add' := fun b₁ b₂ => add_smul b₁ b₂ _
        map_smul' := fun r b => by simp [mul_smul] }
  have h1 : (homothetiesMap (I_cx D)).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.R)).hom ≫ φ := by
    change (HomologicalComplex.mkHomFromSingle φ _).f 0 = _
    exact HomologicalComplex.mkHomFromSingle_f φ _
  change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.R)).inv ≫
    (homothetiesMap (I_cx D)).f 0).hom a = _
  rw [h1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl

private lemma homII_H0_inj (a : D.R) (w : (modHomComplex (I_cx D) (I_cx D)).X (-1))
    (hw : ((modHomComplex (I_cx D) (I_cx D)).d (-1) 0).hom w =
      ((homothetiesMap (I_cx D)).f 0).hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.R)).inv.hom a)) :
    a = 0 := by
  have hw0 : w = 0 := by
    let wc : CochainComplex.HomComplex.Cochain (I_cx D) (I_cx D) (-1) := w
    change wc = 0
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    by_cases hp1 : p = 1
    · subst hp1
      have hq0 : q = 0 := by omega
      subst hq0
      let ψ : D.Q →ₗ[D.R] D.F := ((I_cx_X1 D).inv ≫ wc.v 1 0 hpq ≫ (I_cx_X0 D).hom).hom
      apply (cancel_epi (I_cx_X1 D).inv).mp
      apply (cancel_mono (I_cx_X0 D).hom).mp
      rw [CochainComplex.HomComplex.Cochain.zero_v, Limits.comp_zero, Limits.zero_comp,
        Category.assoc]
      exact ModuleCat.hom_ext (D.hom_Q_F ψ)
    · by_cases hp0 : p = 0
      · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
      · exact (I_cx_X_isZero D hp0 hp1).eq_of_src _ _
  rw [hw0, map_zero] at hw
  have ha0 : a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 (I_cx D)) = 0 :=
    (homothetiesMap_f_zero_apply D a).symm.trans hw.symm
  have hv0 := congrArg (fun c : CochainComplex.HomComplex.Cochain (I_cx D) (I_cx D) 0 =>
    ((I_cx_X0 D).inv ≫ c.v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom 1) ha0
  simp only [CochainComplex.HomComplex.Cochain.smul_v, CochainComplex.HomComplex.Cochain.ofHom_v,
    CochainComplex.HomComplex.Cochain.zero_v, HomologicalComplex.id_f,
    Linear.comp_smul, Linear.smul_comp, Category.id_comp, Iso.inv_hom_id,
    Limits.comp_zero, Limits.zero_comp, ModuleCat.hom_smul, ModuleCat.hom_id,
    ModuleCat.hom_zero, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply] at hv0
  have h1 : algebraMap D.R D.F a = 0 := by simpa [Algebra.smul_def] using hv0
  exact D.alg_inj (by rw [h1, map_zero])

private lemma homII_H0_surj (z : (modHomComplex (I_cx D) (I_cx D)).X 0)
    (hz : ((modHomComplex (I_cx D) (I_cx D)).d 0 1).hom z = 0) :
    ∃ (a : D.R) (w : (modHomComplex (I_cx D) (I_cx D)).X (-1)),
      z = ((homothetiesMap (I_cx D)).f 0).hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.R)).inv.hom a) +
        ((modHomComplex (I_cx D) (I_cx D)).d (-1) 0).hom w := by
  let zc : CochainComplex.HomComplex.Cochain (I_cx D) (I_cx D) 0 := z
  let f0 : D.F →ₗ[D.R] D.F := ((I_cx_X0 D).inv ≫ zc.v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom
  let f1 : D.Q →ₗ[D.R] D.Q := ((I_cx_X1 D).inv ≫ zc.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom
  let x₀ : D.F := f0 1
  have hf0 : ∀ x : D.F, f0 x = x₀ * x := D.hom_F_F f0
  obtain ⟨yL, hyL⟩ := D.LtoHom_surj (f1.comp D.π)
  have hyL_Ahat : yL ∈ D.Ahat := by
    rw [← D.LtoQ_eq_zero_iff]
    have h1 := hyL 1
    rw [map_one, one_mul] at h1
    rw [h1]
    change f1 (D.π 1) = 0
    rw [(D.π_ker 1).mpr ⟨1, map_one _⟩, map_zero]
  have hcomm : D.incl x₀ = yL := by
    apply D.LtoHom_inj
    intro x
    have hz' : CochainComplex.HomComplex.δ 0 1 zc = 0 := hz
    have hz01 := congrArg (fun c : CochainComplex.HomComplex.Cochain (I_cx D) (I_cx D) 1 =>
      ((I_cx_X0 D).inv ≫ c.v 0 1 (zero_add 1) ≫ (I_cx_X1 D).hom).hom x) hz'
    rw [CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) zc 0 1 (zero_add 1) 0 1 rfl rfl,
      CochainComplex.HomComplex.Cochain.zero_v, negOnePow_one_smul] at hz01
    simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_neg,
      Preadditive.neg_comp, Limits.comp_zero, Limits.zero_comp, ModuleCat.hom_add,
      ModuleCat.hom_neg, ModuleCat.hom_zero, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.zero_apply] at hz01
    have hterm1 : ((I_cx_X0 D).inv ≫ zc.v 0 0 (add_zero 0) ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom).hom x =
        D.LtoQ (D.incl x * D.incl x₀) := by
      have hcomp : (I_cx_X0 D).inv ≫ zc.v 0 0 (add_zero 0) ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom =
          ModuleCat.ofHom f0 ≫ ModuleCat.ofHom D.π := by
        rw [← I_cx_d01 D]
        simp only [f0, ModuleCat.ofHom_hom, Category.assoc, Iso.hom_inv_id_assoc]
      rw [hcomp]
      change D.π (f0 x) = _
      rw [hf0 x, ← D.LtoQ_incl (x₀ * x), map_mul, mul_comm]
    have hterm2 : ((I_cx_X0 D).inv ≫ (I_cx D).d 0 1 ≫ zc.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom x =
        D.LtoQ (D.incl x * yL) := by
      have hcomp : (I_cx_X0 D).inv ≫ (I_cx D).d 0 1 ≫ zc.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom =
          ModuleCat.ofHom D.π ≫ ModuleCat.ofHom f1 := by
        rw [← I_cx_d01 D]
        simp only [f1, ModuleCat.ofHom_hom, Category.assoc, Iso.hom_inv_id_assoc]
      rw [hcomp]
      exact (hyL x).symm
    rw [Category.assoc, Category.assoc] at hz01
    rw [hterm1, hterm2, ← sub_eq_add_neg] at hz01
    exact eq_of_sub_eq_zero hz01
  have hx₀_mem : D.π x₀ = 0 := by
    rw [← D.LtoQ_incl x₀, hcomm, D.LtoQ_eq_zero_iff]
    exact hyL_Ahat
  obtain ⟨a, ha⟩ := (D.π_ker x₀).mp hx₀_mem
  refine ⟨a, 0, ?_⟩
  rw [map_zero, add_zero, homothetiesMap_f_zero_apply D a]
  change zc = a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 (I_cx D))
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  have hpq' : p = q := by omega
  subst hpq'
  by_cases hp0 : p = 0
  · subst hp0
    apply (cancel_epi (I_cx_X0 D).inv).mp
    apply (cancel_mono (I_cx_X0 D).hom).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f0 x = ((I_cx_X0 D).inv ≫ (a • 𝟙 ((I_cx D).X 0)) ≫ (I_cx_X0 D).hom).hom x
    simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Iso.inv_hom_id,
      ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hf0 x, ← ha, Algebra.smul_def]
  · by_cases hp1 : p = 1
    · subst hp1
      apply (cancel_epi (I_cx_X1 D).inv).mp
      apply (cancel_mono (I_cx_X1 D).hom).mp
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := D.π_surj q
      change (f1.comp D.π) x = ((I_cx_X1 D).inv ≫ (a • 𝟙 ((I_cx D).X 1)) ≫ (I_cx_X1 D).hom).hom (D.π x)
      simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Iso.inv_hom_id,
        ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
      rw [← hyL x, ← hcomm, ← ha, mul_comm, D.LtoQ_mul_R, D.LtoQ_incl]
    · exact (I_cx_X_isZero D hp0 hp1).eq_of_src _ _

private noncomputable abbrev M_cx : CochainComplex (ModuleCat.{0} D.R) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} D.R) (ComplexShape.up ℤ) 0).obj (ModuleCat.of D.R D.F)

private noncomputable def M_cx_X0 : (M_cx D).X 0 ≅ ModuleCat.of D.R D.F :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.F)

private noncomputable abbrev Y_cx : CochainComplex (ModuleCat.{0} D.R) ℤ :=
  modHomComplex (M_cx D) (I_cx D)

private noncomputable abbrev Z_cx : CochainComplex (ModuleCat.{0} D.R) ℤ :=
  modHomComplex (Y_cx D) (I_cx D)

private lemma Y_cx_X_subsingleton {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : Subsingleton ((Y_cx D).X n) := by
  constructor
  intro f g
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp0 : p = 0
  · subst hp0
    have hq : q = n := by omega
    subst hq
    exact (I_cx_X_isZero D h0 h1).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.F) p hp0).eq_of_src _ _

private lemma Y_cx_X_isZero {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) : Limits.IsZero ((Y_cx D).X n) :=
  ModuleCat.isZero_iff_subsingleton.mpr (Y_cx_X_subsingleton D h0 h1)

private noncomputable def Y0_to_F : (Y_cx D).X 0 →ₗ[D.R] D.F where
  toFun f := ((M_cx_X0 D).inv ≫ f.v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom 1
  map_add' f g := by
    rw [modHom_add_v, Preadditive.add_comp, Preadditive.comp_add, ModuleCat.hom_add,
      LinearMap.add_apply]
  map_smul' a f := by
    simp only [RingHom.id_apply]
    rw [modHom_smul_v, Linear.smul_comp, Linear.comp_smul, ModuleCat.hom_smul,
      LinearMap.smul_apply]

private noncomputable def F_to_Y0 (c : D.F) : (Y_cx D).X 0 :=
  CochainComplex.HomComplex.Cochain.mk fun p q hpq =>
    if hp0 : p = 0 then
      eqToHom (by rw [hp0]) ≫ (M_cx_X0 D).hom ≫
        ModuleCat.ofHom
          { toFun := fun x => c * x
            map_add' := fun x y => mul_add c x y
            map_smul' := fun a x => by simp only [RingHom.id_apply, Algebra.smul_def]; ring } ≫
        (I_cx_X0 D).inv ≫ eqToHom (by congr 1; omega)
    else 0

private lemma Y0_to_F_F_to_Y0 (c : D.F) : Y0_to_F D (F_to_Y0 D c) = c := by
  change ((M_cx_X0 D).inv ≫ (F_to_Y0 D c).v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom 1 = c
  simp only [F_to_Y0, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
    Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  change c * 1 = c
  exact mul_one c

private lemma F_to_Y0_Y0_to_F (f : (Y_cx D).X 0) : F_to_Y0 D (Y0_to_F D f) = f := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp0 : p = 0
  · subst hp0
    have hq0 : q = 0 := by omega
    subst hq0
    apply (cancel_epi (M_cx_X0 D).inv).mp
    apply (cancel_mono (I_cx_X0 D).hom).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hF := D.hom_F_F ((M_cx_X0 D).inv ≫ f.v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom x
    simp only [F_to_Y0, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
      Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    exact hF.symm
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.F) p hp0).eq_of_src _ _

private lemma F_to_Y0_add (c₁ c₂ : D.F) : F_to_Y0 D (c₁ + c₂) = F_to_Y0 D c₁ + F_to_Y0 D c₂ := by
  rw [← F_to_Y0_Y0_to_F D (F_to_Y0 D c₁ + F_to_Y0 D c₂), map_add, Y0_to_F_F_to_Y0, Y0_to_F_F_to_Y0]

private lemma F_to_Y0_smul (a : D.R) (c : D.F) : F_to_Y0 D (a • c) = a • F_to_Y0 D c := by
  rw [← F_to_Y0_Y0_to_F D (a • F_to_Y0 D c), map_smul, Y0_to_F_F_to_Y0]

private noncomputable def L_to_Y1 (z : D.L) : (Y_cx D).X 1 :=
  CochainComplex.HomComplex.Cochain.mk fun p q hpq =>
    if hp0 : p = 0 then
      eqToHom (by rw [hp0]) ≫ (M_cx_X0 D).hom ≫ ModuleCat.ofHom (LtoHom D z) ≫
        (I_cx_X1 D).inv ≫ eqToHom (by congr 1; omega)
    else 0

private noncomputable def Y1_to_L (g : (Y_cx D).X 1) : D.L :=
  (D.LtoHom_surj ((M_cx_X0 D).inv ≫ g.v 0 1 (zero_add 1) ≫ (I_cx_X1 D).hom).hom).choose

private lemma LtoHom_Y1_to_L (g : (Y_cx D).X 1) :
    LtoHom D (Y1_to_L D g) = ((M_cx_X0 D).inv ≫ g.v 0 1 (zero_add 1) ≫ (I_cx_X1 D).hom).hom :=
  LinearMap.ext (D.LtoHom_surj _).choose_spec

private lemma Y1_to_L_L_to_Y1 (z : D.L) : Y1_to_L D (L_to_Y1 D z) = z := by
  apply D.LtoHom_inj
  intro x
  have h := congrArg (fun φ : D.F →ₗ[D.R] D.Q => φ x) (LtoHom_Y1_to_L D (L_to_Y1 D z))
  change D.LtoQ (D.incl x * Y1_to_L D (L_to_Y1 D z)) = _ at h
  rw [h]
  simp only [L_to_Y1, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
    Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rfl

private lemma L_to_Y1_Y1_to_L (g : (Y_cx D).X 1) : L_to_Y1 D (Y1_to_L D g) = g := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp0 : p = 0
  · subst hp0
    have hq1 : q = 1 := by omega
    subst hq1
    apply (cancel_epi (M_cx_X0 D).inv).mp
    apply (cancel_mono (I_cx_X1 D).hom).mp
    simp only [L_to_Y1, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
      Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    exact ModuleCat.hom_ext (LtoHom_Y1_to_L D g)
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.F) p hp0).eq_of_src _ _

private lemma L_to_Y1_add (z₁ z₂ : D.L) : L_to_Y1 D (z₁ + z₂) = L_to_Y1 D z₁ + L_to_Y1 D z₂ := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp0 : p = 0
  · subst hp0
    have hq1 : q = 1 := by omega
    subst hq1
    apply (cancel_epi (M_cx_X0 D).inv).mp
    apply (cancel_mono (I_cx_X1 D).hom).mp
    rw [modHom_add_v, Preadditive.comp_add, Preadditive.add_comp]
    simp only [L_to_Y1, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
      Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    exact ModuleCat.hom_ext (LtoHom_add D z₁ z₂)
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.F) p hp0).eq_of_src _ _

private lemma L_to_Y1_mul_R (a : D.R) (z : D.L) :
    L_to_Y1 D (D.incl (algebraMap D.R D.F a) * z) = a • L_to_Y1 D z := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp0 : p = 0
  · subst hp0
    have hq1 : q = 1 := by omega
    subst hq1
    apply (cancel_epi (M_cx_X0 D).inv).mp
    apply (cancel_mono (I_cx_X1 D).hom).mp
    rw [modHom_smul_v, Linear.comp_smul, Linear.smul_comp]
    simp only [L_to_Y1, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
      Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    exact ModuleCat.hom_ext (LtoHom_mul_R D a z)
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.F) p hp0).eq_of_src _ _

private lemma Y1_to_L_add (g₁ g₂ : (Y_cx D).X 1) : Y1_to_L D (g₁ + g₂) = Y1_to_L D g₁ + Y1_to_L D g₂ := by
  apply D.LtoHom_inj
  intro x
  have h1 := congrArg (fun φ : D.F →ₗ[D.R] D.Q => φ x) (LtoHom_Y1_to_L D (g₁ + g₂))
  have h2 := congrArg (fun φ : D.F →ₗ[D.R] D.Q => φ x) (LtoHom_Y1_to_L D g₁)
  have h3 := congrArg (fun φ : D.F →ₗ[D.R] D.Q => φ x) (LtoHom_Y1_to_L D g₂)
  change D.LtoQ (D.incl x * Y1_to_L D (g₁ + g₂)) = _ at h1
  change D.LtoQ (D.incl x * Y1_to_L D g₁) = _ at h2
  change D.LtoQ (D.incl x * Y1_to_L D g₂) = _ at h3
  rw [mul_add, D.LtoQ_add, h1, h2, h3, modHom_add_v, Preadditive.add_comp, Preadditive.comp_add,
    ModuleCat.hom_add, LinearMap.add_apply]

private lemma Y1_to_L_smul (a : D.R) (g : (Y_cx D).X 1) :
    Y1_to_L D (a • g) = D.incl (algebraMap D.R D.F a) * Y1_to_L D g := by
  apply D.LtoHom_inj
  intro x
  have h1 := congrArg (fun φ : D.F →ₗ[D.R] D.Q => φ x) (LtoHom_Y1_to_L D (a • g))
  have h2 := congrArg (fun φ : D.F →ₗ[D.R] D.Q => φ x) (LtoHom_Y1_to_L D g)
  change D.LtoQ (D.incl x * Y1_to_L D (a • g)) = _ at h1
  change D.LtoQ (D.incl x * Y1_to_L D g) = _ at h2
  rw [mul_left_comm, D.LtoQ_mul_R, h1, h2, modHom_smul_v, Linear.smul_comp, Linear.comp_smul,
    ModuleCat.hom_smul, LinearMap.smul_apply]

private lemma Y_cx_d01_F_to_Y0 (c : D.F) : ((Y_cx D).d 0 1).hom (F_to_Y0 D c) = L_to_Y1 D (D.incl c) := by
  let kc : CochainComplex.HomComplex.Cochain (M_cx D) (I_cx D) 0 := F_to_Y0 D c
  let lc : CochainComplex.HomComplex.Cochain (M_cx D) (I_cx D) 1 := L_to_Y1 D (D.incl c)
  change CochainComplex.HomComplex.δ 0 1 kc = lc
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp0 : p = 0
  · subst hp0
    have hq1 : q = 1 := by omega
    subst hq1
    rw [CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) kc 0 1 hpq 0 1 rfl rfl]
    apply (cancel_epi (M_cx_X0 D).inv).mp
    apply (cancel_mono (I_cx_X1 D).hom).mp
    have hM01 : (M_cx D).d 0 1 = 0 := rfl
    rw [hM01, Limits.zero_comp, smul_zero, add_zero]
    have hk0 : kc.v 0 0 (add_zero 0) =
        (M_cx_X0 D).hom ≫ ModuleCat.ofHom
          { toFun := fun y => c * y
            map_add' := fun y₁ y₂ => mul_add c y₁ y₂
            map_smul' := fun a y => by simp only [RingHom.id_apply, Algebra.smul_def]; ring } ≫
          (I_cx_X0 D).inv := by
      simp only [kc, F_to_Y0, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    have hL1 : (M_cx_X0 D).inv ≫ lc.v 0 1 hpq ≫ (I_cx_X1 D).hom =
        ModuleCat.ofHom (LtoHom D (D.incl c)) := by
      simp only [lc, L_to_Y1, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
        Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [Category.assoc, Category.assoc, Category.assoc, hk0, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc, I_cx_d01 D, hL1]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change D.π (c * x) = D.LtoQ (D.incl x * D.incl c)
    rw [← D.LtoQ_incl (c * x), map_mul, mul_comm]
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.F) p hp0).eq_of_src _ _

private lemma Z_cx_exact (n : ℤ) (hn : n ≠ 0) (z : (Z_cx D).X n)
    (hz : ((Z_cx D).d n (n + 1)).hom z = 0) :
    ∃ w : (Z_cx D).X (n - 1), ((Z_cx D).d (n - 1) n).hom w = z := by
  by_cases hneg1 : n = -1
  · subst hneg1
    let zc : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) (-1) := z
    refine ⟨0, ?_⟩
    rw [map_zero]
    symm
    change zc = 0
    apply CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    by_cases hp1 : p = 1
    · subst hp1
      have hq0 : q = 0 := by omega
      subst hq0
      let h : (Y_cx D).X 1 →ₗ[D.R] D.F := (zc.v 1 0 hpq ≫ (I_cx_X0 D).hom).hom
      have hA : ∀ g : (Y_cx D).X 1, D.incl (h g) ∈ D.Ahat := by
        intro g
        rw [← D.LtoQ_eq_zero_iff, D.LtoQ_incl]
        have hz' : CochainComplex.HomComplex.δ (-1) 0 zc = 0 := hz
        have hz11 := congrArg (fun c : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) 0 =>
          (c.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom g) hz'
        rw [CochainComplex.HomComplex.δ_v (-1) 0 (neg_add_cancel 1) zc 1 1 (add_zero 1) 0 2 rfl rfl,
          CochainComplex.HomComplex.Cochain.zero_v] at hz11
        have hY12 : (Y_cx D).d 1 2 = 0 := (Y_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
        rw [hY12, Limits.zero_comp, smul_zero, add_zero, Limits.zero_comp, ModuleCat.hom_zero,
          LinearMap.zero_apply] at hz11
        have hcomp : zc.v 1 0 hpq ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom =
            ModuleCat.ofHom h ≫ ModuleCat.ofHom D.π := by
          rw [← I_cx_d01 D]
          simp only [h, ModuleCat.ofHom_hom, Category.assoc, Iso.hom_inv_id_assoc]
        rw [Category.assoc, hcomp] at hz11
        exact hz11
      have hh0 : h = 0 := by
        apply LinearMap.ext; intro g
        have h0 := D.no_div_Ahat (fun zL => h (L_to_Y1 D zL))
          (fun a zL => by rw [L_to_Y1_mul_R, map_smul, Algebra.smul_def])
          (fun zL => hA (L_to_Y1 D zL))
          (Y1_to_L D g)
        rw [L_to_Y1_Y1_to_L] at h0
        exact h0
      apply (cancel_mono (I_cx_X0 D).hom).mp
      rw [CochainComplex.HomComplex.Cochain.zero_v, Limits.zero_comp]
      exact ModuleCat.hom_ext hh0
    · by_cases hp0 : p = 0
      · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
      · exact (Y_cx_X_isZero D hp0 hp1).eq_of_src _ _
  · by_cases h1 : n = 1
    · subst h1
      let zc : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) 1 := z
      let ψ : (Y_cx D).X 0 →ₗ[D.R] D.Q := (zc.v 0 1 (zero_add 1) ≫ (I_cx_X1 D).hom).hom
      let β : (Y_cx D).X 1 →ₗ[D.R] D.Q :=
        { toFun := fun g => -(ψ (F_to_Y0 D (D.coord0 (Y1_to_L D g))))
          map_add' := fun g₁ g₂ => by
            rw [Y1_to_L_add, D.coord0_add, F_to_Y0_add, map_add, neg_add]
          map_smul' := fun a g => by
            simp only [RingHom.id_apply]
            rw [Y1_to_L_smul, D.coord0_mul, ← Algebra.smul_def, F_to_Y0_smul, map_smul, smul_neg] }
      let w : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) 0 :=
        CochainComplex.HomComplex.Cochain.mk fun p q hpq =>
          if hp1 : p = 1 then
            eqToHom (by rw [hp1]) ≫ ModuleCat.ofHom β ≫ (I_cx_X1 D).inv ≫ eqToHom (by congr 1; omega)
          else 0
      refine ⟨w, ?_⟩
      change CochainComplex.HomComplex.δ 0 1 w = zc
      apply CochainComplex.HomComplex.Cochain.ext
      intro p q hpq
      by_cases hp0 : p = 0
      · subst hp0
        have hq1 : q = 1 := by omega
        subst hq1
        rw [CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) w 0 1 hpq 0 1 rfl rfl]
        have hw0 : w.v 0 0 (add_zero 0) = 0 := by
          simp only [w, CochainComplex.HomComplex.Cochain.mk_v, dif_neg (by decide : (0 : ℤ) ≠ 1)]
        rw [hw0, Limits.zero_comp, zero_add]
        apply (cancel_mono (I_cx_X1 D).hom).mp
        have hw1 : w.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom = ModuleCat.ofHom β := by
          simp only [w, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
            Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id]
        rw [negOnePow_one_smul, Preadditive.neg_comp, Category.assoc, hw1]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        have hfd : ((Y_cx D).d 0 1).hom f = L_to_Y1 D (D.incl (Y0_to_F D f)) := by
          conv_lhs => rw [← F_to_Y0_Y0_to_F D f]
          exact Y_cx_d01_F_to_Y0 D (Y0_to_F D f)
        change -(β (((Y_cx D).d 0 1).hom f)) = ψ f
        rw [hfd]
        change -(-(ψ (F_to_Y0 D (D.coord0 (Y1_to_L D (L_to_Y1 D (D.incl (Y0_to_F D f)))))))) = ψ f
        rw [neg_neg, Y1_to_L_L_to_Y1, D.coord0_incl, F_to_Y0_Y0_to_F]
      · by_cases hp1 : p = 1
        · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
        · exact (Y_cx_X_isZero D hp0 hp1).eq_of_src _ _
    · refine ⟨0, ?_⟩
      rw [map_zero]
      symm
      let zc : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) n := z
      change zc = 0
      apply CochainComplex.HomComplex.Cochain.ext
      intro p q hpq
      by_cases hp0 : p = 0
      · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
      · by_cases hp1 : p = 1
        · exact (I_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
        · exact (Y_cx_X_isZero D hp0 hp1).eq_of_src _ _

private lemma Z_cx_H0_inj (c : D.F) (w : (Z_cx D).X (-1))
    (hw : ((Z_cx D).d (-1) 0).hom w =
      ((bidualityMap (M_cx D) (I_cx D)).f 0).hom ((M_cx_X0 D).inv.hom c)) :
    c = 0 := by
  let wc : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) (-1) := w
  let h : (Y_cx D).X 1 →ₗ[D.R] D.F := (wc.v 1 0 (by omega) ≫ (I_cx_X0 D).hom).hom
  apply D.ev_inj c (fun zL => h (L_to_Y1 D zL))
    (fun a zL => by rw [L_to_Y1_mul_R, map_smul, Algebra.smul_def])
  intro z
  rw [← D.LtoQ_eq_zero_iff]
  have hw11 := congrArg (fun α : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) 0 =>
    (α.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom (L_to_Y1 D z)) hw
  have hLHS : ((CochainComplex.HomComplex.δ (-1) 0 wc).v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom
      (L_to_Y1 D z) = D.LtoQ (D.incl (h (L_to_Y1 D z))) := by
    rw [CochainComplex.HomComplex.δ_v (-1) 0 (neg_add_cancel 1) wc 1 1 (add_zero 1) 0 2 rfl rfl]
    have hY12 : (Y_cx D).d 1 2 = 0 := (Y_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
    rw [hY12, Limits.zero_comp, smul_zero, add_zero, Category.assoc]
    have hcomp : wc.v 1 0 (by omega) ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom =
        ModuleCat.ofHom h ≫ ModuleCat.ofHom D.π := by
      rw [← I_cx_d01 D]
      simp only [h, ModuleCat.ofHom_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [hcomp]
    exact (D.LtoQ_incl _).symm
  have hRHS : ((((bidualityMap (M_cx D) (I_cx D)).f 0).hom ((M_cx_X0 D).inv.hom c)).v 1 1 (add_zero 1) ≫
      (I_cx_X1 D).hom).hom (L_to_Y1 D z) = D.LtoQ (D.incl c * z) := by
    change (I_cx_X1 D).hom.hom
      (((0 * 1 : ℤ).negOnePow • ((L_to_Y1 D z).v 0 1 (zero_add 1)).hom ((M_cx_X0 D).inv.hom c))) = _
    simp only [zero_mul, Int.negOnePow_zero, one_smul]
    change ((M_cx_X0 D).inv ≫ (L_to_Y1 D z).v 0 1 (zero_add 1) ≫ (I_cx_X1 D).hom).hom c = _
    simp only [L_to_Y1, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
      Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rfl
  change ((CochainComplex.HomComplex.δ (-1) 0 wc).v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom
      (L_to_Y1 D z) = _ at hw11
  rw [hLHS, hRHS] at hw11
  rw [LtoQ_sub, hw11, sub_self]

private lemma Z_cx_H0_surj (z : (Z_cx D).X 0) (hz : ((Z_cx D).d 0 1).hom z = 0) :
    ∃ (c : D.F) (w : (Z_cx D).X (-1)),
      z = ((bidualityMap (M_cx D) (I_cx D)).f 0).hom ((M_cx_X0 D).inv.hom c) +
        ((Z_cx D).d (-1) 0).hom w := by
  let zc : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) 0 := z
  let α : D.F →ₗ[D.R] D.F :=
    { toFun := fun x => (zc.v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom (F_to_Y0 D x)
      map_add' := fun x y => by rw [F_to_Y0_add, map_add]
      map_smul' := fun a x => by simp only [RingHom.id_apply]; rw [F_to_Y0_smul, map_smul] }
  let a₀ : D.F := α 1
  have hα : ∀ x : D.F, α x = a₀ * x := D.hom_F_F α
  let β : (Y_cx D).X 1 →ₗ[D.R] D.Q := (zc.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom
  have hβ_F : ∀ x : D.F, β (L_to_Y1 D (D.incl x)) = D.LtoQ (D.incl a₀ * D.incl x) := by
    intro x
    have hz' : CochainComplex.HomComplex.δ 0 1 zc = 0 := hz
    have hz01 := congrArg (fun c : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) 1 =>
      (c.v 0 1 (zero_add 1) ≫ (I_cx_X1 D).hom).hom (F_to_Y0 D x)) hz'
    rw [CochainComplex.HomComplex.δ_v 0 1 (zero_add 1) zc 0 1 (zero_add 1) 0 1 rfl rfl,
      CochainComplex.HomComplex.Cochain.zero_v, negOnePow_one_smul] at hz01
    simp only [Preadditive.add_comp, Preadditive.neg_comp, Limits.zero_comp,
      ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_zero, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.zero_apply] at hz01
    have hterm1 : (zc.v 0 0 (add_zero 0) ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom).hom (F_to_Y0 D x) =
        D.LtoQ (D.incl a₀ * D.incl x) := by
      have hcomp : zc.v 0 0 (add_zero 0) ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom =
          (zc.v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom) ≫ ModuleCat.ofHom D.π := by
        rw [← I_cx_d01 D]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hcomp]
      change D.π (α x) = _
      rw [hα x, ← D.LtoQ_incl, map_mul]
    have hterm2 : ((Y_cx D).d 0 1 ≫ zc.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom (F_to_Y0 D x) =
        β (L_to_Y1 D (D.incl x)) := by
      change β (((Y_cx D).d 0 1).hom (F_to_Y0 D x)) = _
      rw [Y_cx_d01_F_to_Y0]
    rw [Category.assoc, Category.assoc] at hz01
    rw [hterm1, hterm2, ← sub_eq_add_neg] at hz01
    exact (eq_of_sub_eq_zero hz01).symm
  let ψu : D.F →ₗ[D.R] D.Q :=
    { toFun := fun x => β (L_to_Y1 D (D.incl x * D.u))
      map_add' := fun x y => by rw [map_add, add_mul, L_to_Y1_add, map_add]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, mul_assoc]
        rw [L_to_Y1_mul_R, map_smul] }
  obtain ⟨wL, hwL⟩ := D.LtoHom_surj ψu
  let w₀ : D.F := D.coord0 wL
  let w₁ : D.F := D.coord1 wL
  have hwL_eq : wL = D.incl w₀ + D.incl w₁ * D.u := D.coord_spec wL
  let h : (Y_cx D).X 1 →ₗ[D.R] D.F :=
    { toFun := fun g => (a₀ - w₁) * D.coord0 (Y1_to_L D g) + w₀ * D.coord1 (Y1_to_L D g)
      map_add' := fun g₁ g₂ => by rw [Y1_to_L_add, D.coord0_add, D.coord1_add]; ring
      map_smul' := fun a g => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [Y1_to_L_smul, D.coord0_mul, D.coord1_mul]; ring }
  let w : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) (-1) :=
    CochainComplex.HomComplex.Cochain.mk fun p q hpq =>
      if hp1 : p = 1 then
        eqToHom (by rw [hp1]) ≫ ModuleCat.ofHom h ≫ (I_cx_X0 D).inv ≫ eqToHom (by congr 1; omega)
      else 0
  let evc : CochainComplex.HomComplex.Cochain (Y_cx D) (I_cx D) 0 :=
    ((bidualityMap (M_cx D) (I_cx D)).f 0).hom ((M_cx_X0 D).inv.hom w₁)
  refine ⟨w₁, w, ?_⟩
  change zc = evc + CochainComplex.HomComplex.δ (-1) 0 w
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  have hpq' : p = q := by omega
  subst hpq'
  by_cases hp0 : p = 0
  · subst hp0
    apply (cancel_mono (I_cx_X0 D).hom).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    let x : D.F := Y0_to_F D f
    have hf : f = F_to_Y0 D x := (F_to_Y0_Y0_to_F D f).symm
    rw [hf]
    have hLHS : (zc.v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom (F_to_Y0 D x) = a₀ * x := hα x
    have hEv : ((((bidualityMap (M_cx D) (I_cx D)).f 0).hom ((M_cx_X0 D).inv.hom w₁)).v 0 0 (add_zero 0) ≫
        (I_cx_X0 D).hom).hom (F_to_Y0 D x) = w₁ * x := by
      change (I_cx_X0 D).hom.hom
        (((0 * 0 : ℤ).negOnePow • ((F_to_Y0 D x).v 0 0 (add_zero 0)).hom ((M_cx_X0 D).inv.hom w₁))) = _
      simp only [zero_mul, Int.negOnePow_zero, one_smul]
      change ((M_cx_X0 D).inv ≫ (F_to_Y0 D x).v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom w₁ = _
      simp only [F_to_Y0, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
        Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
      change x * w₁ = w₁ * x
      exact mul_comm x w₁
    have hDW : ((CochainComplex.HomComplex.δ (-1) 0 w).v 0 0 (add_zero 0) ≫ (I_cx_X0 D).hom).hom
        (F_to_Y0 D x) = (a₀ - w₁) * x := by
      rw [CochainComplex.HomComplex.δ_v (-1) 0 (neg_add_cancel 1) w 0 0 (add_zero 0) (-1) 1 rfl rfl]
      have hw0 : w.v 0 (-1) (by omega) = 0 := by
        simp only [w, CochainComplex.HomComplex.Cochain.mk_v, dif_neg (by decide : (0 : ℤ) ≠ 1)]
      rw [hw0, Limits.zero_comp, zero_add, Int.negOnePow_zero, one_smul, Category.assoc]
      have hw1 : w.v 1 0 (by omega) ≫ (I_cx_X0 D).hom = ModuleCat.ofHom h := by
        simp only [w, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
          Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id]
      rw [hw1]
      change h (((Y_cx D).d 0 1).hom (F_to_Y0 D x)) = (a₀ - w₁) * x
      rw [Y_cx_d01_F_to_Y0]
      change (a₀ - w₁) * D.coord0 (Y1_to_L D (L_to_Y1 D (D.incl x))) +
        w₀ * D.coord1 (Y1_to_L D (L_to_Y1 D (D.incl x))) = (a₀ - w₁) * x
      rw [Y1_to_L_L_to_Y1, D.coord0_incl, D.coord1_incl, mul_zero, add_zero]
    rw [CochainComplex.HomComplex.Cochain.add_v, Preadditive.add_comp,
      ModuleCat.hom_add, LinearMap.add_apply, hLHS, hEv, hDW]
    ring
  · by_cases hp1 : p = 1
    · subst hp1
      apply (cancel_mono (I_cx_X1 D).hom).mp
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro g
      let yL : D.L := Y1_to_L D g
      have hg : g = L_to_Y1 D yL := (L_to_Y1_Y1_to_L D g).symm
      rw [hg]
      have hEv : ((((bidualityMap (M_cx D) (I_cx D)).f 0).hom ((M_cx_X0 D).inv.hom w₁)).v 1 1 (add_zero 1) ≫
          (I_cx_X1 D).hom).hom (L_to_Y1 D yL) = D.LtoQ (D.incl w₁ * yL) := by
        change (I_cx_X1 D).hom.hom
          (((0 * 1 : ℤ).negOnePow • ((L_to_Y1 D yL).v 0 1 (zero_add 1)).hom ((M_cx_X0 D).inv.hom w₁))) = _
        simp only [zero_mul, Int.negOnePow_zero, one_smul]
        change ((M_cx_X0 D).inv ≫ (L_to_Y1 D yL).v 0 1 (zero_add 1) ≫ (I_cx_X1 D).hom).hom w₁ = _
        simp only [L_to_Y1, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
          Category.id_comp, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
        rfl
      have hDW : ((CochainComplex.HomComplex.δ (-1) 0 w).v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom
          (L_to_Y1 D yL) = D.LtoQ (D.incl ((a₀ - w₁) * D.coord0 yL + w₀ * D.coord1 yL)) := by
        rw [CochainComplex.HomComplex.δ_v (-1) 0 (neg_add_cancel 1) w 1 1 (add_zero 1) 0 2 rfl rfl]
        have hY12 : (Y_cx D).d 1 2 = 0 := (Y_cx_X_isZero D (by omega) (by omega)).eq_of_tgt _ _
        rw [hY12, Limits.zero_comp, smul_zero, add_zero, Category.assoc]
        have hcomp : w.v 1 0 (by omega) ≫ (I_cx D).d 0 1 ≫ (I_cx_X1 D).hom =
            ModuleCat.ofHom h ≫ ModuleCat.ofHom D.π := by
          rw [← I_cx_d01 D]
          simp only [w, CochainComplex.HomComplex.Cochain.mk_v, dif_pos rfl, eqToHom_refl,
            Category.id_comp, Category.comp_id, Category.assoc]
        rw [hcomp]
        change D.π (h (L_to_Y1 D yL)) = _
        rw [← D.LtoQ_incl]
        congr 2
        change (a₀ - w₁) * D.coord0 (Y1_to_L D (L_to_Y1 D yL)) +
          w₀ * D.coord1 (Y1_to_L D (L_to_Y1 D yL)) = _
        rw [Y1_to_L_L_to_Y1]
      have hLHS : (zc.v 1 1 (add_zero 1) ≫ (I_cx_X1 D).hom).hom (L_to_Y1 D yL) =
          D.LtoQ (D.incl a₀ * D.incl (D.coord0 yL) + D.incl (D.coord1 yL) * wL) := by
        change β (L_to_Y1 D yL) = _
        conv_lhs => rw [D.coord_spec yL, L_to_Y1_add, map_add]
        rw [hβ_F (D.coord0 yL)]
        change D.LtoQ (D.incl a₀ * D.incl (D.coord0 yL)) + ψu (D.coord1 yL) = _
        rw [← hwL (D.coord1 yL), ← D.LtoQ_add]
      rw [CochainComplex.HomComplex.Cochain.add_v, Preadditive.add_comp,
        ModuleCat.hom_add, LinearMap.add_apply, hLHS, hEv, hDW, ← D.LtoQ_add]
      congr 1
      rw [hwL_eq]
      have hy_eq : D.incl w₁ * yL =
          D.incl w₁ * (D.incl (D.coord0 yL) + D.incl (D.coord1 yL) * D.u) :=
        congrArg (D.incl w₁ * ·) (D.coord_spec yL)
      rw [hy_eq]
      simp only [map_add, map_mul, map_sub]
      ring
    · exact (Y_cx_X_isZero D hp0 hp1).eq_of_src _ _

lemma isDualizing_I_cx : IsDualizingComplex (I_cx D) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} D.R)
  refine ⟨⟨0, 1, I_cx_isStrictlyGE D, I_cx_isStrictlyLE D⟩, I_cx_injective D,
    I_cx_homology_finite D, ?_⟩
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} D.R)
    (homothetiesMap (I_cx D))).mpr
    (quasiIso_fromSingle D (homothetiesMap (I_cx D))
      (homII_exact D) (homII_H0_inj D) (homII_H0_surj D))

lemma biduality_iso :
    letI := HasDerivedCategory.standard (ModuleCat.{0} D.R)
    IsIso (DerivedCategory.Q.map (bidualityMap (M_cx D) (I_cx D))) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} D.R)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} D.R)
    (bidualityMap (M_cx D) (I_cx D))).mpr
    (quasiIso_fromSingle D (bidualityMap (M_cx D) (I_cx D))
      (Z_cx_exact D) (Z_cx_H0_inj D) (Z_cx_H0_surj D))

lemma not_finite_homology_zero : ¬ Module.Finite D.R ((M_cx D).homology 0) := by
  intro hfin
  let e : (M_cx D).homology 0 ≅ ModuleCat.of D.R D.F :=
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of D.R D.F)
  exact D.not_fin_F (Module.Finite.equiv e.toLinearEquiv)

end HomologicalPart

/-- Instantiation of `CounterexampleData` with our characteristic-2 DVR `A = K ∩ k[[t]]`. -/
noncomputable def counterexampleData : CounterexampleData where
  R := A
  F := K
  alg_inj := Subtype.val_injective
  Q := KmodA
  π := Asub.mkQ
  π_surj := Submodule.Quotient.mk_surjective Asub
  π_ker := fun x => by
    change Submodule.Quotient.mk x = 0 ↔ ∃ a : A, (a : K) = x
    rw [Submodule.Quotient.mk_eq_zero Asub]
    rfl
  injF := injective_K
  injQ := injective_KmodA
  not_fin_F := not_finite_K
  L := L
  incl := K.subtype
  Ahat := subRingAhat
  LtoQ := LtoKmodA
  LtoQ_add := LtoKmodA_add
  LtoQ_mul_R := LtoKmodA_mul_A
  LtoQ_incl := LtoKmodA_coe_K
  LtoQ_eq_zero_iff := LtoKmodA_eq_zero_iff
  L_eq_F_add_Ahat := L_eq_K_add_Ahat
  hom_F_F := hom_K_K_apply
  hom_Q_F := hom_KmodA_K_eq_zero
  LtoHom_inj := fun z₁ z₂ h => LtoHomKKmodA_injective (LinearMap.ext h)
  LtoHom_surj := fun φ => by
    obtain ⟨z, hz⟩ := LtoHomKKmodA_surjective φ
    exact ⟨z, fun x => congrArg (fun g : K →ₗ[A] KmodA => g x) hz⟩
  u := uL
  coord0 := coord0
  coord1 := coord1
  coord_spec := coord_spec
  coord0_add := coord0_add
  coord1_add := coord1_add
  coord0_mul := coord0_K_mul
  coord1_mul := coord1_K_mul
  coord0_incl := coord0_coe
  coord1_incl := coord1_coe
  no_div_Ahat := L_to_K_eq_zero_of_mem_Ahat
  ev_inj := ev_inj_concrete

lemma disproof_aux :
    ∀ _ : (∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (I : CochainComplex (ModuleCat.{0} R) ℤ),
      IsDualizingComplex I →
      ∀ (M : CochainComplex (ModuleCat.{0} R) ℤ),
        (∃ a b : ℤ, M.IsStrictlyGE a ∧ M.IsStrictlyLE b) →
        (letI := HasDerivedCategory.standard (ModuleCat.{0} R)
         IsIso (DerivedCategory.Q.map (bidualityMap M I))) →
        ∀ n : ℤ, Module.Finite R (M.homology n)), False := by
  intro h
  let D := counterexampleData
  let _ : CommRing D.R := D.commRingR
  let _ : IsNoetherianRing D.R := D.noethR
  have hfin := h D.R (I_cx D) (isDualizing_I_cx D) (M_cx D)
    ⟨0, 0, inferInstance, inferInstance⟩ (biduality_iso D) 0
  exact not_finite_homology_zero D hfin

end OMA.P_mo_165582

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165582.main) :=
  OMA.P_mo_165582.disproof_aux
