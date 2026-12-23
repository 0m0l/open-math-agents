import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2

/-!
# Reduction `Erdos1160.erdos_1160.R1.H2.R1.H3.R2.H1.R1`

Reduces `OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2.H1` (counting pairwise non-equivariantly
isomorphic `C₂`-actions on odd groups of composite order `q ≥ 9`) to `g (2 * q) ≤ g (2 ^ m)` via
non-abelian odd-order Hilbert 90 (`H¹(C₂, K) = 1`), and splits into four explicit subgoals:

* `H1`: odd prime squares `q = p ^ 2` (`p ≥ 3` prime);
* `H2`: odd semiprimes `q = p * r` (`3 ≤ p < r` primes);
* `H3`: super-increasing odd prime chains `q = ps.prod` (`ps.length ≥ 3`,
  `∀ p ∈ ps, p.Prime ∧ 3 ≤ p`, `∀ i : Fin ps.length, (ps.take i.1).prod < ps[i]`);
* `H4`: remaining composite odd orders `q ≥ 9`.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1

open OMA.R_Erdos1160_erdos_1160_R1

/-- Odd prime squares `q = p ^ 2` (`p ≥ 3`). -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 3 ≤ p → 5 ≤ m →
    2 ^ (m - 1) < 2 * p ^ 2 → 2 * p ^ 2 < 2 ^ m →
    Erdos1160.g (2 * p ^ 2) ≤ Erdos1160.g (2 ^ m)

/-- Odd semiprimes `q = p * r` (`3 ≤ p < r`). -/
def H2 : Prop :=
  ∀ p r m : ℕ, p.Prime → r.Prime → 3 ≤ p → p < r → 5 ≤ m →
    2 ^ (m - 1) < 2 * (p * r) → 2 * (p * r) < 2 ^ m →
    Erdos1160.g (2 * (p * r)) ≤ Erdos1160.g (2 ^ m)

/-- Super-increasing odd prime chains `q = ps.prod` of length at least `3`. -/
def H3 : Prop :=
  ∀ (ps : List ℕ) (m : ℕ), 3 ≤ ps.length →
    (∀ p ∈ ps, p.Prime ∧ 3 ≤ p) →
    (∀ i : Fin ps.length, (ps.take i.1).prod < ps[i]) →
    5 ≤ m → 2 ^ (m - 1) < 2 * ps.prod → 2 * ps.prod < 2 ^ m →
    Erdos1160.g (2 * ps.prod) ≤ Erdos1160.g (2 ^ m)

/-- Remaining composite odd orders `q ≥ 9`. -/
def H4 : Prop :=
  ∀ q m : ℕ, Odd q → 9 ≤ q → ¬q.Prime → 5 ≤ m →
    2 ^ (m - 1) < 2 * q → 2 * q < 2 ^ m →
    (¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ q = p ^ 2) →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 3 ≤ p ∧ p < r ∧ q = p * r) →
    (¬ ∃ ps : List ℕ, 3 ≤ ps.length ∧ (∀ p ∈ ps, p.Prime ∧ 3 ≤ p) ∧
      (∀ i : Fin ps.length, (ps.take i.1).prod < ps[i]) ∧ q = ps.prod) →
    Erdos1160.g (2 * q) ≤ Erdos1160.g (2 ^ m)

lemma zmod2_cases : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide

lemma c2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases zmod2_cases x.toAdd with h0 | h1
  · left; exact Multiplicative.toAdd.injective h0
  · right; exact Multiplicative.toAdd.injective h1

lemma equiv_of_semidirect_iso {K₁ K₂ : Type} [Group K₁] [Group K₂]
    [Finite K₁] [Finite K₂] {q : ℕ} (hodd : Odd q)
    (hq₁ : Nat.card K₁ = q) (hq₂ : Nat.card K₂ = q)
    {A₁ : Multiplicative (ZMod 2) →* MulAut K₁}
    {A₂ : Multiplicative (ZMod 2) →* MulAut K₂}
    (Φ : SemidirectProduct K₁ (Multiplicative (ZMod 2)) A₁ ≃*
         SemidirectProduct K₂ (Multiplicative (ZMod 2)) A₂) :
    ∃ e : K₁ ≃* K₂, ∀ x, (A₁ x).trans e = e.trans (A₂ x) := by
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ_ne : σ ≠ 1 := fun h => by
    have h0 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (1 : ZMod 2) ≠ 0) h0
  have hσ_pow_odd : σ ^ q ≠ 1 := fun h => by
    have h0 : Multiplicative.toAdd (σ ^ q) = 0 := congrArg Multiplicative.toAdd h
    have h1 : (q : ZMod 2) = 0 := by simpa [σ, toAdd_pow, nsmul_eq_mul] using h0
    have h2 : 2 ∣ q := (ZMod.natCast_eq_zero_iff q 2).mp h1
    exact hodd.not_two_dvd_nat h2
  have hright_one : ∀ {M₁ M₂ : Type} [Group M₁] [Group M₂] [Finite M₁]
      {B₁ : Multiplicative (ZMod 2) →* MulAut M₁}
      {B₂ : Multiplicative (ZMod 2) →* MulAut M₂}
      (ψ : SemidirectProduct M₁ (Multiplicative (ZMod 2)) B₁ →*
           SemidirectProduct M₂ (Multiplicative (ZMod 2)) B₂),
      Nat.card M₁ = q → ∀ n : M₁, (ψ (SemidirectProduct.inl n)).right = 1 := by
    intro M₁ M₂ _ _ _ B₁ B₂ ψ hM₁ n
    have hn : n ^ q = 1 := by
      let : Fintype M₁ := Fintype.ofFinite M₁
      have hc : Fintype.card M₁ = q := by rw [← Nat.card_eq_fintype_card]; exact hM₁
      rw [← hc]; exact pow_card_eq_one
    have hpow : (ψ (SemidirectProduct.inl n)).right ^ q = 1 := by
      change (SemidirectProduct.rightHom (ψ (SemidirectProduct.inl n))) ^ q = 1
      rw [← map_pow, ← map_pow, ← map_pow, hn, map_one, map_one, map_one]
    exact (c2_cases _).resolve_right fun hs =>
      hσ_pow_odd (by dsimp only [σ]; rw [← hs]; exact hpow)
  have hΦ_inl : ∀ n : K₁, Φ (SemidirectProduct.inl n) =
      SemidirectProduct.inl (Φ (SemidirectProduct.inl n)).left := fun n =>
    SemidirectProduct.ext rfl (hright_one Φ.toMonoidHom hq₁ n)
  have hΦs_inl : ∀ m : K₂, Φ.symm (SemidirectProduct.inl m) =
      SemidirectProduct.inl (Φ.symm (SemidirectProduct.inl m)).left := fun m =>
    SemidirectProduct.ext rfl (hright_one Φ.symm.toMonoidHom hq₂ m)
  let e₀ : K₁ ≃* K₂ :=
    { toFun := fun n => (Φ (SemidirectProduct.inl n)).left
      invFun := fun m => (Φ.symm (SemidirectProduct.inl m)).left
      left_inv := fun n => by
        have h1 := congrArg (fun z => (Φ.symm z).left) (hΦ_inl n).symm
        simpa using h1
      right_inv := fun m => by
        have h1 := congrArg (fun z => (Φ z).left) (hΦs_inl m).symm
        simpa using h1
      map_mul' := fun n₁ n₂ => by
        have h1 : Φ (SemidirectProduct.inl (n₁ * n₂)) =
            SemidirectProduct.inl ((Φ (SemidirectProduct.inl n₁)).left) *
            SemidirectProduct.inl ((Φ (SemidirectProduct.inl n₂)).left) := by
          rw [map_mul, map_mul, ← hΦ_inl n₁, ← hΦ_inl n₂]
        have h2 := congrArg SemidirectProduct.left h1
        simpa using h2 }
  let k : K₂ := (Φ (SemidirectProduct.inr σ)).left
  have hs : (Φ (SemidirectProduct.inr σ)).right = σ :=
    (c2_cases _).resolve_left fun h1 => by
      have heq : Φ (SemidirectProduct.inr σ) = Φ (SemidirectProduct.inl (e₀.symm k)) := by
        rw [hΦ_inl (e₀.symm k)]
        apply SemidirectProduct.ext
        · exact (e₀.apply_symm_apply k).symm
        · exact h1
      have h2 := congrArg SemidirectProduct.right (Φ.injective heq)
      exact hσ_ne h2
  have hΦ_inr : Φ (SemidirectProduct.inr σ) = ⟨k, σ⟩ :=
    SemidirectProduct.ext rfl hs
  have htwist : ∀ n : K₁, e₀ (A₁ σ n) = k * A₂ σ (e₀ n) * k⁻¹ := by
    intro n
    have hrel : (SemidirectProduct.inr σ :
        SemidirectProduct K₁ (Multiplicative (ZMod 2)) A₁) *
        SemidirectProduct.inl n =
        SemidirectProduct.inl (A₁ σ n) * SemidirectProduct.inr σ := by
      apply SemidirectProduct.ext <;> simp
    have h1 : (Φ (SemidirectProduct.inr σ * SemidirectProduct.inl n)).left =
        (Φ (SemidirectProduct.inl (A₁ σ n) * SemidirectProduct.inr σ)).left :=
      congrArg (fun z => (Φ z).left) hrel
    rw [map_mul, map_mul, hΦ_inr, hΦ_inl n, hΦ_inl (A₁ σ n)] at h1
    have h2 : k * A₂ σ (e₀ n) = e₀ (A₁ σ n) * k := by
      change (⟨k, σ⟩ * SemidirectProduct.inl (e₀ n)).left =
        (SemidirectProduct.inl (e₀ (A₁ σ n)) * ⟨k, σ⟩).left at h1
      simpa using h1
    exact (mul_inv_cancel_right (e₀ (A₁ σ n)) k).symm.trans (congrArg (· * k⁻¹) h2.symm)
  have hσ2 : σ * σ = 1 := Multiplicative.toAdd.injective (by decide)
  have hAk : A₂ σ k = k⁻¹ := by
    have h1 : Φ (SemidirectProduct.inr σ) * Φ (SemidirectProduct.inr σ) = 1 := by
      rw [← map_mul, ← map_mul, hσ2, map_one, map_one]
    rw [hΦ_inr] at h1
    have h2 : k * A₂ σ k = 1 := by simpa using congrArg SemidirectProduct.left h1
    exact eq_inv_of_mul_eq_one_right h2
  have hk_pow : k ^ q = 1 := by
    let : Fintype K₂ := Fintype.ofFinite K₂
    have hc : Fintype.card K₂ = q := by rw [← Nat.card_eq_fintype_card]; exact hq₂
    rw [← hc]; exact pow_card_eq_one
  let d := orderOf k
  have hd_odd : Odd d := hodd.of_dvd_nat (orderOf_dvd_of_pow_eq_one hk_pow)
  let r := d / 2
  have hr : r + 1 + r = d := by rcases hd_odd with ⟨t, ht⟩; omega
  let y : K₂ := k ^ r
  have hy : y * k = A₂ σ y := by
    dsimp only [y]
    rw [map_pow, hAk, inv_pow]
    apply eq_inv_of_mul_eq_one_left
    calc
      k ^ r * k * k ^ r = k ^ (r + 1) * k ^ r := by rw [pow_succ]
      _ = k ^ (r + 1 + r) := (pow_add k (r + 1) r).symm
      _ = k ^ d := by rw [hr]
      _ = 1 := pow_orderOf_eq_one k
  refine ⟨e₀.trans (MulAut.conj y), fun x => ?_⟩
  rcases c2_cases x with rfl | rfl
  · ext n; simp
  · ext n
    change y * e₀ (A₁ σ n) * y⁻¹ = A₂ σ (y * e₀ n * y⁻¹)
    rw [htwist n, map_mul, map_mul, map_inv, ← hy]
    group

lemma card_equivariant_le_g_two_mul {q : ℕ} (hodd : Odd q)
    (ι : Type 1) [Fintype ι] (K : ι → FiniteGrp.{0})
    (A : ∀ i, Multiplicative (ZMod 2) →* MulAut (K i))
    (hcard : ∀ i, Nat.card (K i) = q)
    (hdist : ∀ i j (e : K i ≃* K j), (∀ x, (A i x).trans e = e.trans (A j x)) → i = j) :
    Fintype.card ι ≤ Erdos1160.g (2 * q) := by
  classical
  let classes := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 * q}
  let : Fintype classes := (finite_groups_of_order (2 * q)).fintype
  have hfinS : ∀ i, Finite (SemidirectProduct (K i) (Multiplicative (ZMod 2)) (A i)) := fun i =>
    Finite.of_equiv (K i × Multiplicative (ZMod 2))
      ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.left, s.right), fun _ => rfl, fun _ => rfl⟩
  have hcardS : ∀ i, Nat.card (SemidirectProduct (K i) (Multiplicative (ZMod 2)) (A i)) = 2 * q :=
    fun i => by
      have eqv : SemidirectProduct (K i) (Multiplicative (ZMod 2)) (A i) ≃
          K i × Multiplicative (ZMod 2) :=
        ⟨fun s => (s.left, s.right), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr eqv, Nat.card_prod, hcard i, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, mul_comm]
  let f : ι → classes := fun i =>
    letI : Finite (SemidirectProduct (K i) (Multiplicative (ZMod 2)) (A i)) := hfinS i
    ⟨Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
      (FiniteGrp.of (SemidirectProduct (K i) (Multiplicative (ZMod 2)) (A i))),
      ⟨FiniteGrp.of (SemidirectProduct (K i) (Multiplicative (ZMod 2)) (A i)), hcardS i, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hq : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
        (@FiniteGrp.of (SemidirectProduct (K i) (Multiplicative (ZMod 2)) (A i)) _ (hfinS i)) =
        Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})
        (@FiniteGrp.of (SemidirectProduct (K j) (Multiplicative (ZMod 2)) (A j)) _ (hfinS j)) :=
      congrArg Subtype.val hij
    rcases Quotient.exact hq with ⟨iso⟩
    let Φ : SemidirectProduct (K i) (Multiplicative (ZMod 2)) (A i) ≃*
            SemidirectProduct (K j) (Multiplicative (ZMod 2)) (A j) :=
      { toFun := iso.hom.hom.hom
        invFun := iso.inv.hom.hom
        left_inv := fun x => congrArg (fun g => g.hom.hom x) iso.hom_inv_id
        right_inv := fun x => congrArg (fun g => g.hom.hom x) iso.inv_hom_id
        map_mul' := fun x y => map_mul iso.hom.hom.hom x y }
    rcases equiv_of_semidirect_iso hodd (hcard i) (hcard j) Φ with ⟨e, he⟩
    exact hdist i j e he
  calc
    Fintype.card ι ≤ Fintype.card classes := Fintype.card_le_of_injective f hf
    _ = Nat.card classes := Nat.card_eq_fintype_card.symm
    _ = Erdos1160.g (2 * q) := Nat.card_coe_set_eq _

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 h3 h4 q m hodd hq9 hnp hm hlo hhi ι _ K A hcard hdist
  refine (card_equivariant_le_g_two_mul hodd ι K A hcard hdist).trans ?_
  by_cases c1 : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ q = p ^ 2
  · rcases c1 with ⟨p, hp, hp3, rfl⟩
    exact h1 p m hp hp3 hm hlo hhi
  · by_cases c2 : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ 3 ≤ p ∧ p < r ∧ q = p * r
    · rcases c2 with ⟨p, r, hp, hr, hp3, hpr, rfl⟩
      exact h2 p r m hp hr hp3 hpr hm hlo hhi
    · by_cases c3 : ∃ ps : List ℕ, 3 ≤ ps.length ∧ (∀ p ∈ ps, p.Prime ∧ 3 ≤ p) ∧
          (∀ i : Fin ps.length, (ps.take i.1).prod < ps[i]) ∧ q = ps.prod
      · rcases c3 with ⟨ps, hlen, hpr, hinc, rfl⟩
        exact h3 ps m hlen hpr hinc hm hlo hhi
      · exact h4 q m hodd hq9 hnp hm hlo hhi c1 c2 c3

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H1_R1
