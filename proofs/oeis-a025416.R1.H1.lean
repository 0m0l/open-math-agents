import OMAReductions.R_oeis_a025416_R1

/-!
# oeis-a025416.R1.H1: four-square zeros modulo `M` have unbounded density

Proof (proverW64 for @YevhenDiachenko0). For an odd prime `p` write `-1 = a² + b²` in `ZMod p`
(`ZMod.sq_add_sq`). With `y = a x₂ - b x₃`, `z = b x₂ + a x₃` the linear change of variables
`(u, s, v, t) = (x₀ - y, x₁ - z, x₀ + y, x₁ + z)` is a bijection of `(ZMod p)⁴` and turns
`x₀² + x₁² + x₂² + x₃²` into `u v + s t`, whose zero set has `p² + (p² - 1) p` points (count the fibres over
`(u, s)`). The count is multiplicative by the Chinese remainder theorem, so for `M` a product of distinct
odd primes the density `#zeros / M³` is at least `∏ (1 + 1/(2p)) ≥ 1 + ∑ 1/(2p)`, which is unbounded since
`∑ 1/p` over the primes diverges (`Nat.Primes.not_summable_one_div`).
-/

namespace A025416H1

open Finset

noncomputable def Z (M : ℕ) : ℕ := Nat.card {x : Fin 4 → ZMod M // ∑ i, (x i)^2 = 0}

theorem Z_one : Z 1 = 1 := by
  unfold Z
  rw [Nat.card_eq_one_iff_exists]
  exact ⟨⟨0, Subsingleton.elim _ _⟩, fun y => Subtype.ext (Subsingleton.elim _ _)⟩

theorem Z_mul {m n : ℕ} (h : m.Coprime n) : Z (m * n) = Z m * Z n := by
  unfold Z
  rw [← Nat.card_prod]
  let e := ZMod.chineseRemainder h
  let E : (Fin 4 → ZMod (m*n)) ≃ (Fin 4 → ZMod m) × (Fin 4 → ZMod n) :=
    { toFun := fun x => (fun i => (e (x i)).1, fun i => (e (x i)).2)
      invFun := fun y i => e.symm (y.1 i, y.2 i)
      left_inv := fun x => by funext i; simp
      right_inv := fun y => by ext i <;> simp }
  have key : ∀ x : Fin 4 → ZMod (m*n), (∑ i, (x i)^2 = 0) ↔
      ((∑ i, ((E x).1 i)^2 = 0) ∧ (∑ i, ((E x).2 i)^2 = 0)) := by
    intro x
    rw [← (EmbeddingLike.map_eq_zero_iff (f := e)), map_sum, Prod.ext_iff]
    simp [E, Prod.fst_sum, Prod.snd_sum]
  exact Nat.card_congr ((E.subtypeEquiv key).trans (Equiv.subtypeProdEquivProd))

theorem fiber_card {p : ℕ} [hp : Fact p.Prime] (u s : ZMod p) :
    Fintype.card {b : ZMod p × ZMod p // u * b.1 + s * b.2 = 0} = if u = 0 ∧ s = 0 then p^2 else p := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [Fintype.card_subtype, ZMod.card, sq]
  · by_cases hu : u = 0
    · subst hu
      have hs : s ≠ 0 := fun hs => h ⟨rfl, hs⟩
      have hmem : ∀ v : ZMod p, (0:ZMod p) * (v, (0:ZMod p)).1 + s * (v, (0:ZMod p)).2 = 0 :=
        fun v => by simp
      let E : ZMod p ≃ {b : ZMod p × ZMod p // (0:ZMod p) * b.1 + s * b.2 = 0} :=
        { toFun := fun v => ⟨(v, 0), hmem v⟩
          invFun := fun b => b.1.1
          left_inv := fun v => rfl
          right_inv := fun b => by
            obtain ⟨⟨v, t⟩, hb⟩ := b
            have ht : t = 0 := by simpa [hs] using hb
            subst ht
            rfl }
      exact (Fintype.card_congr E).symm.trans (ZMod.card p)
    · have hmem : ∀ t : ZMod p, u * (-(s*t)*u⁻¹, t).1 + s * (-(s*t)*u⁻¹, t).2 = 0 := by
        intro t
        show u * (-(s*t)*u⁻¹) + s * t = 0
        rw [show u * (-(s*t)*u⁻¹) = -(s*t) * (u * u⁻¹) by ring, mul_inv_cancel₀ hu]; ring
      let E : ZMod p ≃ {b : ZMod p × ZMod p // u * b.1 + s * b.2 = 0} :=
        { toFun := fun t => ⟨(-(s*t)*u⁻¹, t), hmem t⟩
          invFun := fun b => b.1.2
          left_inv := fun t => rfl
          right_inv := fun b => by
            obtain ⟨⟨v, t⟩, hb⟩ := b
            have e : s * t = -(u * v) := by linear_combination hb
            have e2 : -(s*t)*u⁻¹ = v := by
              rw [e, neg_neg, mul_comm u, mul_assoc, mul_inv_cancel₀ hu, mul_one]
            exact Subtype.ext (Prod.ext e2 rfl) }
      exact (Fintype.card_congr E).symm.trans (ZMod.card p)

theorem Z_prime (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) : Z p = p^2 + (p^2 - 1) * p := by
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')
  let Φ : (Fin 4 → ZMod p) → (ZMod p × ZMod p) × (ZMod p × ZMod p) := fun x =>
    ((x 0 - (a * x 2 - b * x 3), x 1 - (b * x 2 + a * x 3)),
     (x 0 + (a * x 2 - b * x 3), x 1 + (b * x 2 + a * x 3)))
  have inj : Function.Injective Φ := by
    intro x y hxy
    simp only [Φ, Prod.mk.injEq] at hxy
    obtain ⟨⟨h1, h2'⟩, h3, h4⟩ := hxy
    have e0 : (2:ZMod p) * (x 0 - y 0) = 0 := by linear_combination h1 + h3
    have e1 : (2:ZMod p) * (x 1 - y 1) = 0 := by linear_combination h2' + h4
    have e2 : (2:ZMod p) * ((a * x 2 - b * x 3) - (a * y 2 - b * y 3)) = 0 := by linear_combination h3 - h1
    have e3 : (2:ZMod p) * ((b * x 2 + a * x 3) - (b * y 2 + a * y 3)) = 0 := by linear_combination h4 - h2'
    have f0 := (mul_eq_zero.mp e0).resolve_left two
    have f1 := (mul_eq_zero.mp e1).resolve_left two
    have f2 := (mul_eq_zero.mp e2).resolve_left two
    have f3 := (mul_eq_zero.mp e3).resolve_left two
    funext i
    fin_cases i
    · exact sub_eq_zero.mp f0
    · exact sub_eq_zero.mp f1
    · show x 2 = y 2
      linear_combination (-a) * f2 + (-b) * f3 + (x 2 - y 2) * hab
    · show x 3 = y 3
      linear_combination b * f2 - a * f3 + (x 3 - y 3) * hab
  have bij : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨inj, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    ring
  have key : ∀ x, (∑ i, (x i)^2 = 0) ↔ ((Φ x).1.1 * (Φ x).2.1 + (Φ x).1.2 * (Φ x).2.2 = 0) := by
    intro x
    have : (Φ x).1.1 * (Φ x).2.1 + (Φ x).1.2 * (Φ x).2.2 = ∑ i, (x i)^2 := by
      simp only [Φ, Fin.sum_univ_four]
      linear_combination (-(x 2 ^ 2 + x 3 ^ 2)) * hab
    rw [this]
  unfold Z
  rw [Nat.card_congr ((Equiv.ofBijective Φ bij).subtypeEquiv
    (q := fun q => q.1.1 * q.2.1 + q.1.2 * q.2.2 = 0) key), Nat.card_eq_fintype_card]
  calc Fintype.card {q : (ZMod p × ZMod p) × (ZMod p × ZMod p) // q.1.1 * q.2.1 + q.1.2 * q.2.2 = 0}
      = Fintype.card (Σ a : ZMod p × ZMod p, {b : ZMod p × ZMod p // a.1 * b.1 + a.2 * b.2 = 0}) :=
        Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
          (fun (a : ZMod p × ZMod p) (b : ZMod p × ZMod p) => a.1 * b.1 + a.2 * b.2 = 0))
    _ = ∑ a : ZMod p × ZMod p, (if a.1 = 0 ∧ a.2 = 0 then p^2 else p) := by
        rw [Fintype.card_sigma]
        exact sum_congr rfl (fun a _ => fiber_card a.1 a.2)
    _ = p^2 + (p^2 - 1) * p := by
        rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p × ZMod p))]
        have hne : ∀ a ∈ (univ.erase (0 : ZMod p × ZMod p)), (if a.1 = 0 ∧ a.2 = 0 then p^2 else p) = p := by
          intro a ha
          have : a ≠ 0 := (mem_erase.mp ha).1
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact this (Prod.ext h1 h2)
        rw [sum_congr rfl hne, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod,
          ZMod.card]
        simp [sq]

theorem Z_prime_ge (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) :
    (p:ℝ)^3 * (1 + 1/(2*(p:ℝ))) ≤ (Z p : ℝ) := by
  have := Fact.mk hp
  rw [Z_prime p h2]
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.pos
  push_cast [h1]
  have hr : (2:ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (0:ℝ) < p := by linarith
  have e : (p:ℝ)^3 * (1 + 1/(2*(p:ℝ))) = (p:ℝ)^3 + (p:ℝ)^2/2 := by
    field_simp
  rw [e]
  nlinarith

theorem Z_prod (S : Finset Nat.Primes) : Z (∏ p ∈ S, (p:ℕ)) = ∏ p ∈ S, Z p := by
  induction S using Finset.induction_on with
  | empty => simp [Z_one]
  | insert q S hq ih =>
    rw [prod_insert hq, prod_insert hq, Z_mul, ih]
    apply Nat.Coprime.prod_right
    intro p hp
    rw [Nat.coprime_primes q.2 p.2]
    intro h
    apply hq
    rw [Subtype.ext h]
    exact hp

theorem prod_bound (S : Finset Nat.Primes) (hS : ∀ p ∈ S, (p:ℕ) ≠ 2) :
    (∏ p ∈ S, ((p:ℕ):ℝ)^3) * (1 + ∑ p ∈ S, 1/(2*((p:ℕ):ℝ))) ≤ ∏ p ∈ S, ((Z p : ℕ) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [prod_insert hq, prod_insert hq, sum_insert hq]
    have hq' := Z_prime_ge q q.2 (hS q (mem_insert_self _ _))
    have ih' := ih (fun p hp => hS p (mem_insert_of_mem hp))
    have hA : 0 ≤ ∏ p ∈ S, ((p:ℕ):ℝ)^3 := prod_nonneg (fun _ _ => by positivity)
    have hs : 0 ≤ ∑ p ∈ S, 1/(2*((p:ℕ):ℝ)) := sum_nonneg (fun _ _ => by positivity)
    have hc : 0 ≤ 1/(2*((q:ℕ):ℝ)) := by positivity
    have hq3 : 0 ≤ ((q:ℕ):ℝ)^3 := by positivity
    calc ((q:ℕ):ℝ)^3 * (∏ p ∈ S, ((p:ℕ):ℝ)^3) *
          (1 + (1/(2*((q:ℕ):ℝ)) + ∑ p ∈ S, 1/(2*((p:ℕ):ℝ))))
        ≤ (((q:ℕ):ℝ)^3 * (1 + 1/(2*((q:ℕ):ℝ)))) *
          ((∏ p ∈ S, ((p:ℕ):ℝ)^3) * (1 + ∑ p ∈ S, 1/(2*((p:ℕ):ℝ)))) := by
          nlinarith [mul_nonneg (mul_nonneg hq3 hA) (mul_nonneg hc hs)]
      _ ≤ ((Z q : ℕ) : ℝ) * ∏ p ∈ S, ((Z p : ℕ) : ℝ) :=
          mul_le_mul hq' ih' (by positivity) (by positivity)

theorem exists_primes (B : ℕ) :
    ∃ S : Finset Nat.Primes, (∀ p ∈ S, (p:ℕ) ≠ 2) ∧ (B:ℝ) < ∑ p ∈ S, 1/(2*((p:ℕ):ℝ)) := by
  obtain ⟨s, hs⟩ : ∃ s : Finset Nat.Primes, 2 * (B:ℝ) + 1 < ∑ p ∈ s, (1 / ((p:ℕ):ℝ)) := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) h)
  refine ⟨s.filter (fun p => (p:ℕ) ≠ 2), fun p hp => (mem_filter.mp hp).2, ?_⟩
  have split := sum_filter_add_sum_filter_not s (fun p : Nat.Primes => (p:ℕ) ≠ 2)
    (fun p => 1/((p:ℕ):ℝ))
  have h2 : ∑ p ∈ s.filter (fun p : Nat.Primes => ¬ (p:ℕ) ≠ 2), 1/((p:ℕ):ℝ) ≤ 1/2 := by
    have hc : (s.filter (fun p : Nat.Primes => ¬ (p:ℕ) ≠ 2)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      simp only [ne_eq, not_not] at hx' hy'
      exact Subtype.ext (hx'.trans hy'.symm)
    calc ∑ p ∈ s.filter (fun p : Nat.Primes => ¬ (p:ℕ) ≠ 2), 1/((p:ℕ):ℝ)
        = ∑ p ∈ s.filter (fun p : Nat.Primes => ¬ (p:ℕ) ≠ 2), (1/2 : ℝ) := by
          apply sum_congr rfl
          intro p hp
          have hp' := (mem_filter.mp hp).2
          simp only [ne_eq, not_not] at hp'
          rw [hp']
          norm_num
      _ = ((s.filter (fun p : Nat.Primes => ¬ (p:ℕ) ≠ 2)).card : ℝ) * (1/2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1/2) := by
          gcongr
          exact_mod_cast hc
      _ = 1/2 := by norm_num
  have e : ∑ p ∈ s.filter (fun p : Nat.Primes => (p:ℕ) ≠ 2), 1/(2*((p:ℕ):ℝ)) =
      (∑ p ∈ s.filter (fun p : Nat.Primes => (p:ℕ) ≠ 2), 1/((p:ℕ):ℝ)) / 2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro p _
    have : (0:ℝ) < ((p:ℕ):ℝ) := by exact_mod_cast p.2.pos
    field_simp
  rw [e]
  linarith

theorem H1_holds : OMA.R_oeis_a025416_R1.H1 := by
  intro B
  obtain ⟨S, hS, hsum⟩ := exists_primes B
  refine ⟨∏ p ∈ S, (p:ℕ), prod_pos (fun p _ => p.2.pos), ?_⟩
  change B * (∏ p ∈ S, (p:ℕ))^3 < Z (∏ p ∈ S, (p:ℕ))
  rw [Z_prod]
  have key := prod_bound S hS
  have hpos : 0 < ∏ p ∈ S, ((p:ℕ):ℝ)^3 :=
    prod_pos (fun p _ => by have := p.2.pos; positivity)
  have hB : (B:ℝ) * ∏ p ∈ S, ((p:ℕ):ℝ)^3 < ∏ p ∈ S, ((Z p : ℕ) : ℝ) := by
    nlinarith
  have : ((B * (∏ p ∈ S, (p:ℕ))^3 : ℕ) : ℝ) < ((∏ p ∈ S, Z p : ℕ) : ℝ) := by
    push_cast
    rw [← prod_pow]
    exact hB
  exact_mod_cast this

end A025416H1

theorem OMA.solution : OMA.R_oeis_a025416_R1.H1 := A025416H1.H1_holds
