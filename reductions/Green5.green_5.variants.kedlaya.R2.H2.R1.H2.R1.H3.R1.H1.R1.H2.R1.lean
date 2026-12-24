import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Odd order: the orders of `U` and `V` from two estimates

The orders of `U` and `V` in a pair of maximal subgroups `N(P) = P U W₁`, `N(Q) = Q V W₂` are
exact values, up to one factor `q`. Here they follow from two inequalities, with a margin factor 2.

* `H1`: `(q ^ p - 1) / (q - 1) ≤ |V| * (2 p)`.
* `H2`: `(p ^ q - 1) / (p - 1) ≤ |U| * (2 q)`.

These are estimates of character theory (Peterfalvi, *Character Theory for the Odd Order Theorem*,
Section 13 and (14.6)). Proved here, with `N = (p ^ q - 1) / (p - 1)`:

* `P` is irreducible under `U`. A proper invariant subgroup has order `p ^ a` with `a` prime to
  `q`, so `|U|` divides `p - 1`, and this is against the estimate.
* `|U|` is prime to `p - 1`. If not, an element of prime order of `U` has an eigenvector in `P`, so
  it is a scalar on `P`, so it commutes with `W₁`.
* So `|U|` divides `N`. Each prime divisor of `N` is `q` or more than `2 q`, so the index is 1 or
  `q`.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

theorem geom_mul {p : ℕ} (_ : 2 ≤ p) (q : ℕ) : (p - 1) * ((p ^ q - 1) / (p - 1)) = p ^ q - 1 :=
  Nat.mul_div_cancel' (by simpa using Nat.sub_dvd_pow_sub_pow p 1 q)

theorem geom_d {p q d : ℕ} (hp : 2 ≤ p) (hd : d ∣ p - 1) : (p ^ q - 1) / (p - 1) ≡ q [MOD d] := by
  rw [← Nat.geomSum_eq hp]
  have h1 : p ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' (by omega)).mpr hd).symm
  have : ∀ n, ∑ i ∈ Finset.range n, p ^ i ≡ n [MOD d] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (by simpa using h1.pow n)
  exact this q

theorem geom_big {p : ℕ} (hp : 3 ≤ p) {q : ℕ} (hq : 3 ≤ q) :
    (p - 1) * (2 * q) < (p ^ q - 1) / (p - 1) := by
  rw [← Nat.geomSum_eq (by omega : 2 ≤ p)]
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction q, hq using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    nlinarith [sq_nonneg ((r : ℤ) - 2), sq_nonneg (r - 2), Nat.mul_le_mul (show 2 ≤ r by omega) (show 2 ≤ r by omega)]
  | succ q hq ih =>
    have h1 : ∑ i ∈ Finset.range (q + 1), (r + 1) ^ i =
        (r + 1) * ∑ i ∈ Finset.range q, (r + 1) ^ i + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      simp only [pow_succ']
    rw [h1]
    have h2 : 3 * ∑ i ∈ Finset.range q, (r + 1) ^ i ≤ (r + 1) * ∑ i ∈ Finset.range q, (r + 1) ^ i :=
      Nat.mul_le_mul_right _ hp
    have h3 : r * (2 * (q + 1)) ≤ 3 * (r * (2 * q)) := by nlinarith
    omega

/-- A prime divisor of `(p ^ q - 1) / (p - 1)` is `q` (and then `q ∣ p - 1`) or more than `2 q`. -/
theorem prime_dvd_geom {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hr : r.Prime)
    (h : r ∣ (p ^ q - 1) / (p - 1)) : (r = q ∧ q ∣ p - 1) ∨ 2 * q < r := by
  have hF : Fact r.Prime := ⟨hr⟩
  have h1 : r ∣ p ^ q - 1 := geom_mul hp.two_le q ▸ h.mul_left _
  have h2 : (p : ZMod r) ^ q = 1 := by
    have h3 : ((p ^ q - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)] at h3
    push_cast at h3
    exact sub_eq_zero.mp h3
  rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one h2) with h3 | h3
  · left
    have h4 : ((p - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hp.one_le, orderOf_eq_one_iff.mp h3]
      simp
    have h5 := (ZMod.natCast_eq_zero_iff _ _).mp h4
    have h6 : r ∣ q := (Nat.modEq_zero_iff_dvd.mp
      ((geom_d hp.two_le h5).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    have h7 := (Nat.prime_dvd_prime_iff_eq hr hq).mp h6
    exact ⟨h7, h7 ▸ h5⟩
  · right
    have hp0 : (p : ZMod r) ≠ 0 := by
      intro h4
      rw [h4, zero_pow hq.ne_zero] at h2
      exact zero_ne_one h2
    have h4 : q ∣ r - 1 := h3 ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp0)
    obtain ⟨t, ht⟩ := h4
    have hr2 := hr.two_le
    have ht0 : t ≠ 0 := by rintro rfl; omega
    have ht1 : t ≠ 1 := by
      rintro rfl
      have h5 : Odd q := hq.odd_of_ne_two (by omega)
      have h6 : Odd r := hr.odd_of_ne_two (by omega)
      obtain ⟨a, ha⟩ := h5
      obtain ⟨b, hb⟩ := h6
      omega
    have : q * 2 ≤ q * t := Nat.mul_le_mul_left q (by omega)
    omega

theorem index_cases {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hm : 0 < m)
    (hd : m ∣ (p ^ q - 1) / (p - 1)) (hb : (p ^ q - 1) / (p - 1) ≤ m * (2 * q))
    (hN : (p ^ q - 1) / (p - 1) ≠ 0) :
    m = (p ^ q - 1) / (p - 1) ∨ q ∣ p - 1 ∧ m * q = (p ^ q - 1) / (p - 1) := by
  obtain ⟨k, hk⟩ := hd
  have hkb : k ≤ 2 * q := Nat.le_of_mul_le_mul_left (hk ▸ hb) hm
  have hk0 : k ≠ 0 := by rintro rfl; exact hN (by simpa using hk)
  have hpr : ∀ r, r.Prime → r ∣ k → r = q ∧ q ∣ p - 1 := by
    intro r hr hrk
    rcases prime_dvd_geom hp hq hq3 hr (hk ▸ hrk.mul_left m) with h | h
    · exact h
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hrk
      omega
  by_cases hk1 : k = 1
  · left; rw [hk, hk1, mul_one]
  · right
    obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
    obtain ⟨rfl, hqp⟩ := hpr r hr hrk
    refine ⟨hqp, ?_⟩
    obtain ⟨j, rfl⟩ := hrk
    have hj : j ≤ 2 := by
      by_contra h
      have : r * 3 ≤ r * j := Nat.mul_le_mul_left r (by omega)
      omega
    interval_cases j
    · simp at hk0
    · rw [hk, mul_one]
    · have := (hpr 2 Nat.prime_two (dvd_mul_left 2 r)).1
      omega

/-- An additive map of an `𝔽_p`-space with `f ^ p = f` has an eigenvector. -/
theorem eigen {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [Nontrivial V] (f : V → V) (fa : ∀ v w, f (v + w) = f v + f w) (hf : ∀ v, f^[p] v = f v) :
    ∃ v ≠ 0, ∃ c : ℕ, f v = c • v := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let F : Module.End (ZMod p) V := AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' f fa)
  have hF : ∀ v, F v = f v := fun _ => rfl
  have h1 : Polynomial.aeval F (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
    refine LinearMap.ext fun v => ?_
    rw [Module.End.pow_apply]
    exact hf v
  have h2 : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Splits := by
    have := FiniteField.splits_X_pow_card_sub_X (K := ZMod p) p
    simpa using this
  have h3 : (minpoly (ZMod p) F).Splits := h2.of_dvd
    (FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (Fact.out : p.Prime).one_lt) (minpoly.dvd _ _ h1)
  obtain ⟨c, hc⟩ := h3.exists_eval_eq_zero (minpoly.degree_pos (Algebra.IsIntegral.isIntegral F)).ne'
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hc).exists_hasEigenvector
  refine ⟨v, hv.2, c.val, ?_⟩
  rw [← hF, hv.apply_eq_smul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- A group that acts freely on a group has order that divides `|X| - 1`. -/
theorem free_dvd {S : Type} [Group S] [Finite S] (U X : Subgroup S)
    (hn : U ≤ normalizer (X : Set S))
    (hf : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ X, u * x = x * u → x = 1) : Nat.card U ∣ Nat.card X - 1 := by
  classical
  have hmem : ∀ (u : U) (x : {x : X // x ≠ 1}), (u : S) * (x.1 : S) * (u : S)⁻¹ ∈ X := fun u x =>
    (mem_normalizer_iff.mp (hn u.2) _).mp x.1.2
  let _ : MulAction U {x : X // x ≠ 1} :=
    { smul := fun u x => ⟨⟨u * x.1 * (u : S)⁻¹, hmem u x⟩, fun h => x.2 (Subtype.ext (by
        have h1 : (u : S) * (x.1 : S) * (u : S)⁻¹ = 1 := congrArg Subtype.val h
        simpa using h1))⟩
      one_smul := fun x => Subtype.ext (Subtype.ext (by
        change ((1 : U) : S) * (x.1 : S) * ((1 : U) : S)⁻¹ = x.1
        simp))
      mul_smul := fun a b x => Subtype.ext (Subtype.ext (by
        change ((a * b : U) : S) * (x.1 : S) * ((a * b : U) : S)⁻¹ =
          a * (b * (x.1 : S) * (b : S)⁻¹) * (a : S)⁻¹
        rw [Subgroup.coe_mul]; group)) }
  have hstab : ∀ x : {x : X // x ≠ 1}, MulAction.stabilizer U x = ⊥ := by
    intro x
    rw [Subgroup.eq_bot_iff_forall]
    intro u hu
    by_contra hu1
    have h1 : (u : S) * (x.1 : S) * (u : S)⁻¹ = x.1 :=
      congrArg (fun y : {x : X // x ≠ 1} => (y.1 : S)) (MulAction.mem_stabilizer_iff.mp hu)
    exact x.2 (Subtype.ext (hf u u.2 (fun h => hu1 (Subtype.ext h)) _ x.1.2
      (mul_inv_eq_iff_eq_mul.mp h1)))
  have h2 := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab)
  rw [Nat.card_prod] at h2
  have h3 : Nat.card {x : X // x ≠ 1} = Nat.card X - 1 := by
    have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  rw [← h3, h2]
  exact dvd_mul_left _ _

/-- **The order of `U`** up to a factor `q`, from the estimate that its index in the group of
elements of norm one is at most `2 q`. -/
theorem order_U {S : Type} [Group S] [Finite S] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (P U W : Subgroup S)
    (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hPe : ∀ a ∈ P, a ^ p = 1) (hP : Nat.card P = p ^ q)
    (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) (hUP : U ≤ normalizer (P : Set S))
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1)
    (hW : Nat.card W = q) (hWP : W ≤ normalizer (P : Set S)) (hWU : W ≤ normalizer (U : Set S))
    (hWf : ∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1)
    (hb : (p ^ q - 1) / (p - 1) ≤ Nat.card U * (2 * q)) :
    Nat.card U = (p ^ q - 1) / (p - 1) ∨
      q ∣ p - 1 ∧ Nat.card U * q = (p ^ q - 1) / (p - 1) := by
  have hF : Fact p.Prime := ⟨hp⟩
  have hbig := geom_big hp3 hq3
  have hPn : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp
    (hP ▸ Nat.one_lt_pow hq.ne_zero hp.one_lt)
  obtain ⟨x0, hx0⟩ := exists_ne (1 : P)
  -- `P` is irreducible
  have irr : ∀ X ≤ P, U ≤ normalizer (X : Set S) → X ≠ ⊥ → X = P := by
    intro X hX hUX hX0
    obtain ⟨a, haq, ha⟩ := (Nat.dvd_prime_pow hp).mp (hP ▸ card_dvd_of_le hX)
    rcases haq.eq_or_lt with h | h
    · exact Subgroup.eq_of_le_of_card_ge hX (by rw [ha, hP, h])
    · exfalso
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ha
        exact hX0 (Subgroup.card_eq_one.mp ha)
      have h1 := free_dvd U X hUX (fun u hu h1 x hx => hfree u hu h1 x (hX hx))
      have h2 := free_dvd U P hUP hfree
      rw [ha] at h1
      rw [hP] at h2
      have h3 := Nat.dvd_gcd h1 h2
      have h4 : Nat.gcd a q = 1 := (Nat.coprime_of_lt_prime ha0 h hq).symm ▸ rfl
      rw [Nat.pow_sub_one_gcd_pow_sub_one, h4, pow_one] at h3
      have h5 := Nat.le_of_dvd (by omega) h3
      have h6 := Nat.mul_le_mul_right (2 * q) h5
      omega
  -- the order of `U` is prime to `p - 1`
  have hcop : (Nat.card U).Coprime (p - 1) := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun l hl hlp hlU => ?_)
    have hFl : Fact l.Prime := ⟨hl⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' l hlU
    have hu1 : u ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hu
      exact hl.one_lt.ne hu
    have hupow : u ^ p = u := by
      obtain ⟨t, ht⟩ := hlp
      have h1 : p = l * t + 1 := by have := hp.pos; omega
      rw [h1, pow_succ, pow_mul, ← hu, pow_orderOf_eq_one, one_pow, one_mul]
    have hmem : ∀ x : P, (u : S) * x * (u : S)⁻¹ ∈ P := fun x =>
      (mem_normalizer_iff.mp (hUP u.2) _).mp x.2
    obtain ⟨x, hx, c, hc⟩ : ∃ x : P, x ≠ 1 ∧ ∃ c : ℕ, (u : S) * x * (u : S)⁻¹ = (x : S) ^ c := by
      let _ : CommGroup P :=
        { (inferInstance : Group P) with mul_comm := fun a b => Subtype.ext (hPc a a.2 b b.2) }
      let _ : Module (ZMod p) (Additive P) := AddCommGroup.zmodModule
        (fun x => Additive.toMul.injective (Subtype.ext (hPe _ (Additive.toMul x).2)))
      let f : Additive P → Additive P := fun v => Additive.ofMul ⟨_, hmem (Additive.toMul v)⟩
      have hfv : ∀ v, ((Additive.toMul (f v) : P) : S) = u * (Additive.toMul v : P) * (u : S)⁻¹ :=
        fun _ => rfl
      have hit : ∀ n v, ((Additive.toMul (f^[n] v) : P) : S) =
          (u : S) ^ n * (Additive.toMul v : P) * ((u : S) ^ n)⁻¹ := by
        intro n
        induction n with
        | zero => intro v; simp
        | succ n ih =>
          intro v
          rw [Function.iterate_succ_apply', hfv, ih, pow_succ']
          group
      obtain ⟨v, hv, c, hc⟩ := eigen (p := p) f
        (fun v w => Additive.toMul.injective (Subtype.ext (by
          rw [toMul_add, Subgroup.coe_mul, hfv, hfv, hfv, toMul_add, Subgroup.coe_mul]; group)))
        (fun v => Additive.toMul.injective (Subtype.ext (by
          rw [hit, hfv, ← Subgroup.coe_pow, hupow])))
      refine ⟨Additive.toMul v, fun h => hv (Additive.toMul.injective h), c, ?_⟩
      rw [← hfv, hc, toMul_nsmul, Subgroup.coe_pow]
    -- the eigenspace is all of `P`
    let X : Subgroup S :=
      { carrier := {y | y ∈ P ∧ (u : S) * y * (u : S)⁻¹ = y ^ c}
        one_mem' := ⟨P.one_mem, by simp⟩
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨P.mul_mem ha hb, ?_⟩
          rw [(show Commute a b from hPc a ha b hb).mul_pow, ← ha', ← hb']
          group
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          refine ⟨P.inv_mem ha, ?_⟩
          rw [inv_pow, ← ha']
          group }
    have hX : ∀ y, y ∈ X ↔ y ∈ P ∧ (u : S) * y * (u : S)⁻¹ = y ^ c := fun _ => Iff.rfl
    have hXP : X = P := by
      refine irr X (fun y hy => ((hX y).mp hy).1) ?_ ?_
      · intro v hv
        refine mem_normalizer_fintype fun y hy => ?_
        obtain ⟨h1, h2⟩ := (hX y).mp hy
        refine (hX _).mpr ⟨(mem_normalizer_iff.mp (hUP hv) _).mp h1, ?_⟩
        have h3 := hUc u u.2 v hv
        rw [conj_pow, ← h2]
        calc (u : S) * (v * y * v⁻¹) * (u : S)⁻¹ = (u * v) * y * (u * v)⁻¹ := by group
          _ = (v * u) * y * (v * u)⁻¹ := by rw [h3]
          _ = v * (u * y * (u : S)⁻¹) * v⁻¹ := by group
      · intro h
        have h1 : (x : S) ∈ X := (hX _).mpr ⟨x.2, hc⟩
        rw [h] at h1
        exact hx (Subtype.ext (mem_bot.mp h1))
    -- so `u` commutes with `W`
    have hWn : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (hW ▸ hq.one_lt)
    obtain ⟨w, hw⟩ := exists_ne (1 : W)
    have hall : ∀ y ∈ P, (u : S) * y * (u : S)⁻¹ = y ^ c := fun y hy =>
      ((hX y).mp (hXP ▸ hy)).2
    have h1 : (w : S) * u * (w : S)⁻¹ ∈ U := (mem_normalizer_iff.mp (hWU w.2) _).mp u.2
    have h2 : ((w : S) * u * (w : S)⁻¹)⁻¹ * u = 1 := by
      by_contra hne
      refine hx0 (Subtype.ext (hfree _ (U.mul_mem (U.inv_mem h1) u.2) hne x0 x0.2 ?_))
      have h3 : (w : S)⁻¹ * x0 * w ∈ P := by
        have := (mem_normalizer_iff.mp (inv_mem (hWP w.2)) (x0 : S)).mp x0.2
        rwa [inv_inv] at this
      have h4 : (w : S) * u * (w : S)⁻¹ * x0 * ((w : S) * u * (w : S)⁻¹)⁻¹ = (x0 : S) ^ c := by
        calc _ = (w : S) * (u * ((w : S)⁻¹ * x0 * w) * (u : S)⁻¹) * (w : S)⁻¹ := by group
          _ = (w : S) * ((w : S)⁻¹ * x0 * w) ^ c * (w : S)⁻¹ := by rw [hall _ h3]
          _ = ((w : S) * ((w : S)⁻¹ * x0 * w) * (w : S)⁻¹) ^ c := (conj_pow).symm
          _ = (x0 : S) ^ c := by congr 1; group
      rw [← hall x0 x0.2] at h4
      calc ((w : S) * u * (w : S)⁻¹)⁻¹ * u * x0
          = ((w : S) * u * (w : S)⁻¹)⁻¹ * (u * x0 * (u : S)⁻¹) * u := by group
        _ = ((w : S) * u * (w : S)⁻¹)⁻¹ *
            ((w : S) * u * (w : S)⁻¹ * x0 * ((w : S) * u * (w : S)⁻¹)⁻¹) * u := by rw [h4]
        _ = x0 * (((w : S) * u * (w : S)⁻¹)⁻¹ * u) := by group
    have h5 : (w : S) * u = u * w := by
      have h6 := inv_mul_eq_one.mp h2
      exact mul_inv_eq_iff_eq_mul.mp h6
    exact hu1 (Subtype.ext (hWf w w.2 (fun h => hw (Subtype.ext h)) u u.2 h5))
  have hd : Nat.card U ∣ (p ^ q - 1) / (p - 1) := by
    have h2 := free_dvd U P hUP hfree
    rw [hP, ← geom_mul hp.two_le q] at h2
    exact hcop.dvd_of_dvd_mul_left h2
  exact index_cases hp hq hq3 Nat.card_pos hd hb (by omega)

/-- **The estimate for `V`** (`q < p`): the order of `V` is at least `(q ^ p - 1) / (q - 1)`
divided by `2 p`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  ∀ (p : Bool → ℕ) (P U W : Bool → Subgroup S), p false < p true →
    (∀ i, (p i).Prime ∧ (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    Nat.card (P i) = p i ^ p !i ∧ U i ≠ ⊥ ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧
    U i ≤ normalizer (P i : Set S) ∧ (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p !i ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧
    W (!i) = P i ⊓ centralizer (W i : Set S) ∧ IsCoatom (normalizer (P i : Set S)) ∧
    normalizer (P i : Set S) = P i ⊔ U i ⊔ W i ∧
    ¬ normalizer (U i : Set S) ≤ normalizer (P i : Set S) ∧
    ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1) →
    normalizer (P true : Set S) ⊓ normalizer (P false : Set S) = W true ⊔ W false →
    (∀ M : Subgroup S, IsCoatom M →
    (∃ i g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P i : Set S)) ∨
    ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
      ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) →
    (p false ^ p true - 1) / (p false - 1) ≤ Nat.card (U false) * (2 * p true)

/-- **The estimate for `U`** (`q < p`): the order of `U` is at least `(p ^ q - 1) / (p - 1)`
divided by `2 q`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  ∀ (p : Bool → ℕ) (P U W : Bool → Subgroup S), p false < p true →
    (∀ i, (p i).Prime ∧ (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    Nat.card (P i) = p i ^ p !i ∧ U i ≠ ⊥ ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧
    U i ≤ normalizer (P i : Set S) ∧ (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p !i ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧
    W (!i) = P i ⊓ centralizer (W i : Set S) ∧ IsCoatom (normalizer (P i : Set S)) ∧
    normalizer (P i : Set S) = P i ⊔ U i ⊔ W i ∧
    ¬ normalizer (U i : Set S) ≤ normalizer (P i : Set S) ∧
    ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1) →
    normalizer (P true : Set S) ⊓ normalizer (P false : Set S) = W true ⊔ W false →
    (∀ M : Subgroup S, IsCoatom M →
    (∃ i g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P i : Set S)) ∨
    ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
      ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) →
    (p true ^ p false - 1) / (p true - 1) ≤ Nat.card (U true) * (2 * p false)

theorem main : H1 → H2 → OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 S _ _ _ hodd hsol p P U W hlt hside hinf hM
  have hthree : ∀ i, 3 ≤ p i := by
    intro i
    obtain ⟨-, -, -, -, -, -, -, -, hW, -⟩ := hside !i
    rw [Bool.not_not] at hW
    have h3 : Odd (p i) := hW ▸ hodd.of_dvd_nat (card_subgroup_dvd_card (W !i))
    have h4 := (hside i).1.two_le
    rcases h4.eq_or_lt with h5 | h5
    · rw [← h5] at h3; exact absurd h3 (by decide)
    · exact h5
  have key : ∀ i, (p i ^ p (!i) - 1) / (p i - 1) ≤ Nat.card (U i) * (2 * p !i) →
      Nat.card (U i) = (p i ^ p (!i) - 1) / (p i - 1) ∨
        p (!i) ∣ p i - 1 ∧ Nat.card (U i) * p (!i) = (p i ^ p (!i) - 1) / (p i - 1) := by
    intro i hb
    obtain ⟨hp, hPc, hPe, hP, -, hUc, hUP, hfree, hW, hWU, hWf, -, -, hN, -⟩ := hside i
    exact order_U hp (hside !i).1 (hthree i) (hthree !i) (P i) (U i) (W i) hPc hPe hP hUc hUP hfree
      hW (hN ▸ le_sup_right) hWU hWf hb
  refine ⟨?_, key true (h2 S hodd hsol p P U W hlt hside hinf hM)⟩
  rcases key false (h1 S hodd hsol p P U W hlt hside hinf hM) with h | ⟨h, -⟩
  · exact h
  · -- `p` does not divide `q - 1`, because `q < p`
    exfalso
    have h3 := Nat.le_of_dvd (by have := hthree false; omega) h
    simp only [Bool.not_false] at h3
    omega

end OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
