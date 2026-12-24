import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# Odd order: the maximal subgroup over `N(U)`

Peterfalvi, *Character Theory for the Odd Order Theorem*, Section 14. The conjugate of `W₂` that
normalizes `U` is found from the maximal subgroup `M` over `N(U)` with Frobenius kernel `K`.

* `H1`: the order of `M` is `|K| p q`, (14.3) and (14.5).
* `H2`: then `U` is normal in `M`, (14.8) to (14.16).

Both are character theory. The proof here gives the rest, with elementary group theory: `M` is not
a conjugate of `N(P)` or `N(Q)`; the order of `K` is prime to `p q`; a complement of order `p q`
that acts freely on `U` has commuting elements of orders `p` and `q`; and each subgroup of order `p`
that commutes with `W₁` is `y W₂ y⁻¹` for some `y` in `Q`.

Credit: @bigdegenenergy
-/

open Subgroup
open scoped Pointwise

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-- **The order of the maximal subgroup over `N(U)`**, Peterfalvi (14.3) and (14.5): its Frobenius
complement has order `p q` (and not `q`). -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  let N := fun P : Subgroup S => normalizer (P : Set S)
  let Side := fun (p q : ℕ) (P U A B : Subgroup S) =>
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ P, a ^ p = 1) ∧ Nat.card P = p ^ q ∧
    (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) ∧ U ≤ N P ∧
    (∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) ∧ Nat.card A = q ∧ A ≤ N U ∧
    (∀ a ∈ A, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) ∧ B ≤ P ∧ IsCoatom (N P) ∧
    Nat.card (N P) = Nat.card P * Nat.card U * q ∧ ¬ N U ≤ N P ∧
    ∀ g, g ∉ N P → ∀ x ∈ P, g * x * g⁻¹ ∈ P → x = 1
  let F := fun M K : Subgroup S => K ≤ M ∧ K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ N K ∧
    ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K
  let C := fun M L : Subgroup S => ∃ g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ L
  ∀ (p q : ℕ) (P U Q V W₁ W₂ : Subgroup S), p.Prime → q.Prime → q < p →
    Side p q P U W₁ W₂ → Side q p Q V W₂ W₁ →
    (∀ a ∈ W₁, ∀ b ∈ W₂, a * b = b * a) → N P ⊓ N Q = W₁ ⊔ W₂ →
    (Nat.card U = (p ^ q - 1) / (p - 1) ∨
      q ∣ p - 1 ∧ Nat.card U * q = (p ^ q - 1) / (p - 1)) →
    Nat.card V = (q ^ p - 1) / (q - 1) →
    (∀ M, IsCoatom M → C M (N P) ∨ C M (N Q) ∨ ∃ K, F M K) →
    ∀ M K, IsCoatom M → N U ≤ M → F M K → Nat.card M = Nat.card K * (p * q)

/-- **The maximal subgroup over `N(U)` is `N(U)`**, Peterfalvi (14.8) to (14.16): when its Frobenius
complement has order `p q`, the subgroup `U` of the kernel is normal in it. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  let N := fun P : Subgroup S => normalizer (P : Set S)
  let Side := fun (p q : ℕ) (P U A B : Subgroup S) =>
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ P, a ^ p = 1) ∧ Nat.card P = p ^ q ∧
    (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) ∧ U ≤ N P ∧
    (∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) ∧ Nat.card A = q ∧ A ≤ N U ∧
    (∀ a ∈ A, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) ∧ B ≤ P ∧ IsCoatom (N P) ∧
    Nat.card (N P) = Nat.card P * Nat.card U * q ∧ ¬ N U ≤ N P ∧
    ∀ g, g ∉ N P → ∀ x ∈ P, g * x * g⁻¹ ∈ P → x = 1
  let F := fun M K : Subgroup S => K ≤ M ∧ K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ N K ∧
    ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K
  let C := fun M L : Subgroup S => ∃ g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ L
  ∀ (p q : ℕ) (P U Q V W₁ W₂ : Subgroup S), p.Prime → q.Prime → q < p →
    Side p q P U W₁ W₂ → Side q p Q V W₂ W₁ →
    (∀ a ∈ W₁, ∀ b ∈ W₂, a * b = b * a) → N P ⊓ N Q = W₁ ⊔ W₂ →
    (Nat.card U = (p ^ q - 1) / (p - 1) ∨
      q ∣ p - 1 ∧ Nat.card U * q = (p ^ q - 1) / (p - 1)) →
    Nat.card V = (q ^ p - 1) / (q - 1) →
    (∀ M, IsCoatom M → C M (N P) ∨ C M (N Q) ∨ ∃ K, F M K) →
    ∀ M K, IsCoatom M → N U ≤ M → F M K → Nat.card M = Nat.card K * (p * q) → M ≤ N U

theorem geom (p q : ℕ) (hp : 2 ≤ p) (hq : 0 < q) :
    p ^ (q - 1) ≤ (p ^ q - 1) / (p - 1) := by
  rw [← Nat.geomSum_eq hp]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

theorem free_card {S : Type} [Group S] [Finite S] {r : ℕ} (hr : r.Prime) (A U : Subgroup S) (y : S)
    (hA : Nat.card A = r) (hn : ∀ a ∈ A, y * a * y⁻¹ ∈ normalizer (U : Set S))
    (hf : ∀ a ∈ A, a ≠ 1 → ∀ u ∈ U, y * a * y⁻¹ * u = u * (y * a * y⁻¹) → u = 1) :
    Nat.card U ≡ 1 [MOD r] := by
  have : Fact r.Prime := ⟨hr⟩
  let f : A →* normalizer (U : Set S) :=
    { toFun := fun a => ⟨y * a * y⁻¹, hn a a.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  let _ : MulAction A U := MulAction.compHom U ((normalizerMonoidHom U).comp f)
  have hs : ∀ (a : A) (u : U), ((a • u : U) : S) = y * a * y⁻¹ * u * (y * a * y⁻¹)⁻¹ :=
    fun _ _ => rfl
  have h := (IsPGroup.of_card (n := 1) (by rw [hA, pow_one]) : IsPGroup r A).card_modEq_card_fixedPoints
    (α := U)
  have h1 : MulAction.fixedPoints A U = {1} := by
    ext u
    rw [Set.mem_singleton_iff, MulAction.mem_fixedPoints]
    constructor
    · intro hu
      have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (hA ▸ hr.one_lt)
      obtain ⟨a, ha⟩ := exists_ne (1 : A)
      refine Subtype.ext (hf a a.2 (fun h => ha (Subtype.ext h)) u u.2 ?_)
      have := hs a u
      rw [hu a] at this
      exact (mul_inv_eq_iff_eq_mul.mp this.symm)
    · rintro rfl a
      apply Subtype.ext
      rw [hs]
      simp
  rwa [h1, Nat.card_coe_set_eq, Set.ncard_singleton] at h

theorem geom_p {p q : ℕ} (hp : 2 ≤ p) (hq : 0 < q) : (p ^ q - 1) / (p - 1) ≡ 1 [MOD p] := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [← Nat.geomSum_eq hp, Finset.sum_range_succ', pow_zero]
  have h : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p i.succ_ne_zero
  exact ((Nat.modEq_zero_iff_dvd.mpr h).add_right 1)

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

theorem one_of_coprime {S : Type} [Group S] {A B : Subgroup S}
    (h : (Nat.card A).Coprime (Nat.card B)) {x : S} (ha : x ∈ A) (hb : x ∈ B) : x = 1 :=
  Subgroup.disjoint_def.mp (Subgroup.disjoint_of_coprime_natCard h) ha hb

theorem comm_of_norm {S : Type} [Group S] {A B : Subgroup S}
    (h : (Nat.card A).Coprime (Nat.card B)) {x y : S} (hx : x ∈ A) (hy : y ∈ B)
    (h1 : y * x⁻¹ * y⁻¹ ∈ A) (h2 : x * y * x⁻¹ ∈ B) : x * y = y * x := by
  have h3 : x * y * x⁻¹ * y⁻¹ = 1 := one_of_coprime h
    (by simpa [mul_assoc] using A.mul_mem hx h1) (B.mul_mem h2 (B.inv_mem hy))
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h3)

theorem norm_mem {S : Type} [Group S] {A : Subgroup S} {g x : S}
    (hg : g ∈ normalizer (A : Set S)) (hx : x ∈ A) : g * x * g⁻¹ ∈ A :=
  (mem_normalizer_iff.mp hg x).mp hx

/-- The counting step: a group `X` that centralizes a nontrivial element of `P` is small. -/
theorem count {S : Type} [Group S] [Finite S] {q : ℕ} (P U X : Subgroup S)
    (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hUP : U ≤ normalizer (P : Set S))
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1)
    (hN : Nat.card (normalizer (P : Set S)) = Nat.card P * Nat.card U * q)
    {t : S} (ht : t ∈ P) (ht1 : t ≠ 1) (hX : ∀ x ∈ X, x * t = t * x)
    (hXP : X ≤ normalizer (P : Set S)) (hcop : (Nat.card X).Coprime (Nat.card P)) :
    ∃ f : P × X × U → normalizer (P : Set S), Function.Injective f ∧
      (∀ a, (f a : S) = a.1 * a.2.1 * a.2.2) ∧ Nat.card X ≤ q := by
  let f : P × X × U → normalizer (P : Set S) := fun a =>
    ⟨a.1 * a.2.1 * a.2.2, mul_mem (mul_mem (le_normalizer a.1.2) (hXP a.2.1.2)) (hUP a.2.2.2)⟩
  have hf : Function.Injective f := by
    rintro ⟨x, a, u⟩ ⟨x', a', u'⟩ h
    have h0 : (x : S) * a * u = x' * a' * u' := congrArg Subtype.val h
    let C := centralizer ({t} : Set S)
    have hPC : ∀ y ∈ P, y ∈ C := fun y hy => mem_centralizer_singleton_iff.mpr (by
      first | exact hPc _ ht _ hy | exact hPc _ hy _ ht)
    have hXC : ∀ y ∈ X, y ∈ C := fun y hy => mem_centralizer_singleton_iff.mpr (by
      first | exact (hX _ hy).symm | exact hX _ hy)
    have h1 : (u : S) * (u' : S)⁻¹ ∈ C := by
      have : (u : S) * (u' : S)⁻¹ = (x * a : S)⁻¹ * (x' * a') := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h0, mul_inv_cancel_right]
      rw [this]
      exact C.mul_mem (C.inv_mem (C.mul_mem (hPC _ x.2) (hXC _ a.2)))
        (C.mul_mem (hPC _ x'.2) (hXC _ a'.2))
    have h2 : (u : S) * (u' : S)⁻¹ = 1 := by
      by_contra hne
      refine ht1 (hfree _ (U.mul_mem u.2 (U.inv_mem u'.2)) hne t ht ?_)
      have := mem_centralizer_singleton_iff.mp h1
      first | exact this | exact this.symm
    have h3 : (u : S) = u' := mul_inv_eq_one.mp h2
    rw [h3] at h0
    have h4 := mul_right_cancel h0
    have h5 : (a : S) * (a' : S)⁻¹ = 1 := by
      refine one_of_coprime hcop (X.mul_mem a.2 (X.inv_mem a'.2)) ?_
      have : (a : S) * (a' : S)⁻¹ = (x : S)⁻¹ * x' := by
        rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h4, mul_inv_cancel_right]
      rw [this]
      exact P.mul_mem (P.inv_mem x.2) x'.2
    have h6 : (a : S) = a' := mul_inv_eq_one.mp h5
    rw [h6] at h4
    exact Prod.ext (Subtype.ext (mul_right_cancel h4)) (Prod.ext (Subtype.ext h6) (Subtype.ext h3))
  refine ⟨f, hf, fun _ => rfl, ?_⟩
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_prod, hN] at h
  have h1 : 0 < Nat.card P * Nat.card U := Nat.mul_pos Nat.card_pos Nat.card_pos
  refine Nat.le_of_mul_le_mul_left ?_ h1
  calc Nat.card P * Nat.card U * Nat.card X = Nat.card P * (Nat.card X * Nat.card U) := by ring
    _ ≤ _ := h

theorem conj_mem {S : Type} [Group S] [Finite S] {p n : ℕ} (hp : p.Prime) (P : Subgroup S)
    (hP : Nat.card P = p ^ n) (hi : ¬ p ∣ P.index) {t : S} (ht : t ^ p = 1) :
    ∃ g : S, g * t * g⁻¹ ∈ P := by
  have : Fact p.Prime := ⟨hp⟩
  let R : Sylow p S := (IsPGroup.of_card hP).toSylow hi
  have h1 : IsPGroup p (zpowers t) := by
    have h2 : Nat.card (zpowers t) ∣ p ^ 1 := by
      rw [Nat.card_zpowers, pow_one]
      exact orderOf_dvd_of_pow_eq_one ht
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp h2
    exact IsPGroup.of_card hk
  obtain ⟨R', hR'⟩ := h1.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq S R' R
  refine ⟨g, ?_⟩
  have h3 : g * t * g⁻¹ ∈ (g • R' : Sylow p S) := by
    rw [← SetLike.mem_coe, Sylow.coe_smul, ← MulAut.conj_apply]
    exact Set.smul_mem_smul_set (hR' (mem_zpowers t))
  rw [hg] at h3
  exact h3

theorem not_dvd_index {S : Type} [Group S] [Finite S] {p n m : ℕ} (hp : p.Prime) (P : Subgroup S)
    (hP : Nat.card P = p ^ n) (hN : Nat.card (normalizer (P : Set S)) = Nat.card P * m)
    (hm : ¬ p ∣ m) : ¬ p ∣ P.index := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨k, hk⟩
  have h1 := P.card_mul_index
  have h2 := Sylow.card_normalizer_modEq_card hP
  have h3 : p ^ (n + 1) ∣ Nat.card S := ⟨k, by rw [← h1, hk, hP]; ring⟩
  have h4 : p ^ (n + 1) ∣ Nat.card (normalizer (P : Set S)) :=
    (Nat.modEq_zero_iff_dvd).mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr h3))
  rw [hN, hP, pow_succ] at h4
  exact hm (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h4)

/-- A group of order prime to `p` that centralizes an element of order `p` has order at most `q`. -/
theorem cent_card {S : Type} [Group S] [Finite S] {p q n : ℕ} (hp : p.Prime) (P U X : Subgroup S)
    (hP : Nat.card P = p ^ n)
    (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hUP : U ≤ normalizer (P : Set S))
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1)
    (hN : Nat.card (normalizer (P : Set S)) = Nat.card P * Nat.card U * q)
    (hTI : ∀ g, g ∉ normalizer (P : Set S) → ∀ x ∈ P, g * x * g⁻¹ ∈ P → x = 1)
    (hpU : ¬ p ∣ Nat.card U * q) {t : S} (ht : t ^ p = 1) (ht1 : t ≠ 1)
    (hX : ∀ x ∈ X, x * t = t * x) (hcop : (Nat.card X).Coprime p) : Nat.card X ≤ q := by
  obtain ⟨g, hg⟩ := conj_mem hp P hP (not_dvd_index hp P hP (by rw [hN, mul_assoc]) hpU) ht
  let X' := X.map (MulAut.conj g).toMonoidHom
  have hc : Nat.card X' = Nat.card X :=
    Nat.card_congr (X.equivMapOfInjective _ (MulAut.conj g).injective).symm.toEquiv
  have h1 : g * t * g⁻¹ ≠ 1 := fun h => ht1 (by
    have := mul_inv_eq_one.mp h
    simpa using this)
  have h2 : ∀ x ∈ X', x * (g * t * g⁻¹) = (g * t * g⁻¹) * x := by
    rintro _ ⟨x, hx, rfl⟩
    have := hX x hx
    change g * x * g⁻¹ * (g * t * g⁻¹) = g * t * g⁻¹ * (g * x * g⁻¹)
    calc _ = g * (x * t) * g⁻¹ := by group
      _ = g * (t * x) * g⁻¹ := by rw [this]
      _ = _ := by group
  rw [← hc]
  refine (count P U X' hPc hUP hfree hN hg h1 h2 ?_ ?_).choose_spec.2.2
  · intro x hx
    by_contra hne
    refine h1 (hTI x hne _ hg ?_)
    rw [h2 x hx, mul_inv_cancel_right]
    exact hg
  · rw [hc, hP]
    exact hcop.pow_right n

theorem mem_of_pow {S : Type} [Group S] [Finite S] {k m : ℕ} (D G : Subgroup S) (hD : D ≤ G)
    (hG : G ≤ normalizer (D : Set S)) (hc : Nat.card G = Nat.card D * m) (hk : k.Coprime m)
    {x : S} (hx : x ∈ G) (hxk : x ^ k = 1) : x ∈ D := by
  have hn : (D.subgroupOf G).Normal := (normal_subgroupOf_iff_le_normalizer hD).mpr hG
  have hi : (D.subgroupOf G).index = m := by
    have h1 := (D.subgroupOf G).card_mul_index
    rw [Nat.card_congr (subgroupOfEquivOfLe hD).toEquiv, hc] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have h2 : x ^ m ∈ D := by
    have := (D.subgroupOf G).pow_index_mem ⟨x, hx⟩
    rw [hi] at this
    exact this
  have h3 : orderOf (QuotientGroup.mk (s := D.subgroupOf G) ⟨x, hx⟩) ∣ 1 := by
    rw [← hk.gcd_eq_one]
    refine Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ?_) (orderOf_dvd_of_pow_eq_one ?_)
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change x ^ k ∈ D
      rw [hxk]; exact one_mem _
    · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact h2
  have h4 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)
  rw [QuotientGroup.eq_one_iff] at h4
  exact h4

/-- A group `T W` with commuting-free action of `W` on `T` cannot act freely on an abelian group. -/
theorem pq_act {G V : Type} [Group G] [CommGroup V] (φ : G →* MulAut V) (T W : Subgroup G)
    [Finite T] [Finite W] (hW : ∀ v, (∀ w ∈ W, φ w v = v) → v = 1)
    (hT : ∀ v, (∀ t ∈ T, φ t v = v) → v = 1) (hn : ∀ w ∈ W, ∀ t ∈ T, w * t * w⁻¹ ∈ T)
    (hc : ∀ w ∈ W, w ≠ 1 → ∀ t ∈ T, t * w = w * t → t = 1) (v : V) : v ^ Nat.card T = 1 := by
  classical
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite W
  have fixT : ∀ x, ∏ t : T, φ t x = 1 := fun x => hT _ fun s hs => by
    rw [map_prod, ← Equiv.prod_comp (Equiv.mulLeft (⟨s, hs⟩ : T)) (fun t : T => φ t x)]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [map_mul]
  have fixW : ∀ x, ∏ t : W, φ t x = 1 := fun x => hW _ fun s hs => by
    rw [map_prod, ← Equiv.prod_comp (Equiv.mulLeft (⟨s, hs⟩ : W)) (fun t : W => φ t x)]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [map_mul]
  have h1 : ∏ t : T, ∏ w : W, φ (t * w * (t : G)⁻¹) v = 1 := by
    refine Finset.prod_eq_one fun t _ => ?_
    have : ∀ w : W, φ (t * w * (t : G)⁻¹) v = φ t (φ w (φ (t : G)⁻¹ v)) := fun w => by
      rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply]
    simp_rw [this]
    rw [← map_prod, fixW, map_one]
  have h2 : ∀ w : W, w ≠ 1 → ∏ t : T, φ (t * w * (t : G)⁻¹) v = 1 := by
    intro w hw
    let e : T → T := fun t => ⟨t * (w * (t : G)⁻¹ * (w : G)⁻¹),
      T.mul_mem t.2 (hn _ w.2 _ (T.inv_mem t.2))⟩
    have he : Function.Injective e := by
      intro a b hab
      have h3 : (a : G) * (w * (a : G)⁻¹ * (w : G)⁻¹) = b * (w * (b : G)⁻¹ * (w : G)⁻¹) :=
        congrArg Subtype.val hab
      have h4 : (a : G) * w * (a : G)⁻¹ = b * w * (b : G)⁻¹ := by
        apply mul_right_cancel (b := (w : G)⁻¹)
        simpa [mul_assoc] using h3
      have h5 : (b : G)⁻¹ * a = 1 := by
        refine hc w w.2 (fun h => hw (Subtype.ext h)) _ (T.mul_mem (T.inv_mem b.2) a.2) ?_
        calc (b : G)⁻¹ * a * w = (b : G)⁻¹ * (a * w * (a : G)⁻¹) * a := by group
          _ = (b : G)⁻¹ * (b * w * (b : G)⁻¹) * a := by rw [h4]
          _ = _ := by group
      exact Subtype.ext (inv_mul_eq_one.mp h5).symm
    have h6 : ∀ t : T, φ (t * w * (t : G)⁻¹) v = φ (e t) (φ w v) := fun t => by
      rw [← MulAut.mul_apply, ← map_mul]
      congr 2
      change _ = (t : G) * (w * (t : G)⁻¹ * (w : G)⁻¹) * w
      group
    simp_rw [h6]
    rw [(Finite.injective_iff_bijective.mp he).prod_comp (fun t : T => φ t (φ w v)), fixT]
  rw [Finset.prod_comm, Finset.prod_eq_single 1 (fun w _ hw => h2 w hw) (by simp)] at h1
  simpa [Nat.card_eq_fintype_card] using h1

theorem conj_unique {S : Type} [Group S] {p : ℕ} (hp : p.Prime) (A : Subgroup S)
    (hA : Nat.card A = p) {a b : S} (ha : a ∈ A) (ha1 : a ≠ 1) (hb : b ∈ A) :
    ∃ k : ℕ, a ^ k = b := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite A := Nat.finite_of_card_ne_zero (hA ▸ hp.ne_zero)
  have h : (⟨b, hb⟩ : A) ∈ zpowers (⟨a, ha⟩ : A) :=
    mem_zpowers_of_prime_card hA (fun h => ha1 (congrArg Subtype.val h))
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.mpr h)
  exact ⟨k, congrArg Subtype.val hk⟩

theorem norm_of_map {S : Type} [Group S] [Finite S] (U : Subgroup S) {h : S}
    (hU : ∀ z ∈ U, h * z * h⁻¹ ∈ U) : h ∈ normalizer (U : Set S) := by
  let f : U → U := fun z => ⟨h * z * h⁻¹, hU z z.2⟩
  have hf : Function.Injective f := fun a b hab => by
    have h1 : h * a * h⁻¹ = h * b * h⁻¹ := congrArg Subtype.val hab
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  rw [mem_normalizer_iff]
  refine fun z => ⟨hU z, fun hz => ?_⟩
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective hf ⟨_, hz⟩
  have h1 : h * w * h⁻¹ = h * z * h⁻¹ := congrArg Subtype.val hw
  rw [← mul_left_cancel (mul_right_cancel h1)]
  exact w.2

/-- In `N(Q) = Q V W₂` each subgroup of order `p` that commutes with `W₁` is `y W₂ y⁻¹`, `y ∈ Q`. -/
theorem place {S : Type} [Group S] [Finite S] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (P Q V W₁ W₂ : Subgroup S) (hQc : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a)
    (hQ : Nat.card Q = q ^ p) (hVQ : V ≤ normalizer (Q : Set S))
    (hfree : ∀ u ∈ V, u ≠ 1 → ∀ x ∈ Q, u * x = x * u → x = 1)
    (hW2 : Nat.card W₂ = p) (hW1Q : W₁ ≤ Q) (hW1 : Nat.card W₁ = q)
    (hVW : W₂ ≤ normalizer (V : Set S))
    (hN : Nat.card (normalizer (Q : Set S)) = Nat.card Q * Nat.card V * p)
    (hTI : ∀ g, g ∉ normalizer (Q : Set S) → ∀ x ∈ Q, g * x * g⁻¹ ∈ Q → x = 1)
    (hW2P : W₂ ≤ P)
    (hTIP : ∀ g, g ∉ normalizer (P : Set S) → ∀ x ∈ P, g * x * g⁻¹ ∈ P → x = 1)
    (hcomm : ∀ a ∈ W₁, ∀ b ∈ W₂, a * b = b * a)
    (hinf : normalizer (P : Set S) ⊓ normalizer (Q : Set S) = W₁ ⊔ W₂)
    (hV : Nat.card V = (q ^ p - 1) / (q - 1)) (hpV : ¬ p ∣ Nat.card V)
    {t : S} (ht : t ^ p = 1) (ht1 : t ≠ 1) (htW : ∀ a ∈ W₁, a * t = t * a) :
    ∃ y ∈ Q, ∀ w ∈ W₂, ∃ k : ℕ, y * w * y⁻¹ = t ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hqp.ne'
  obtain ⟨a, ha, ha1⟩ : ∃ a ∈ W₁, a ≠ 1 := by
    have : Nontrivial W₁ := Finite.one_lt_card_iff_nontrivial.mp (hW1 ▸ hq.one_lt)
    obtain ⟨a, h⟩ := exists_ne (1 : W₁)
    exact ⟨a, a.2, fun h' => h (Subtype.ext h')⟩
  have hcN : ∀ s : S, a * s = s * a → s ∈ normalizer (Q : Set S) := by
    intro s hs
    by_contra hne
    refine ha1 (hTI s hne a (hW1Q ha) ?_)
    rw [← hs, mul_inv_cancel_right]
    exact hW1Q ha
  have hW2N : W₂ ≤ normalizer (Q : Set S) := fun b hb => hcN b (hcomm a ha b hb)
  have htN := hcN t (htW a ha)
  -- the decomposition of `N(Q)`
  have hcop : (Nat.card W₂).Coprime (Nat.card Q) := by
    rw [hW2, hQ]; exact hpq.pow_right p
  obtain ⟨f, hf, hfe, -⟩ := count Q V W₂ hQc hVQ hfree hN (hW1Q ha) ha1
    (fun b hb => (hcomm a ha b hb).symm) hW2N hcop
  have hfb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by
    rw [Nat.card_prod, Nat.card_prod, hN, hW2]; ring⟩
  -- a conjugate of `t` is in `W₂`
  have hpQ : ¬ p ∣ Nat.card Q := by
    rw [hQ]
    exact fun h => hqp.ne' ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  have hW2' : Nat.card (W₂.subgroupOf (normalizer (Q : Set S))) = p ^ 1 := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hW2N).toEquiv, hW2, pow_one]
  have hidx : ¬ p ∣ (W₂.subgroupOf (normalizer (Q : Set S))).index := by
    have h1 := (W₂.subgroupOf (normalizer (Q : Set S))).card_mul_index
    rw [hW2', hN, pow_one, mul_comm] at h1
    rw [Nat.eq_of_mul_eq_mul_right hp.pos h1]
    exact fun h => (hp.dvd_mul.mp h).elim hpQ hpV
  obtain ⟨g, hg⟩ := conj_mem hp _ hW2' hidx (t := ⟨t, htN⟩) (Subtype.ext ht)
  have hg' : (g : S) * t * (g : S)⁻¹ ∈ W₂ := hg
  obtain ⟨⟨y, b, v⟩, he⟩ := hfb.surjective g⁻¹
  have he' : (g : S)⁻¹ = y * b * v := by
    have h1 := hfe (y, b, v)
    rw [he] at h1
    simpa using h1
  -- `t = y v' b₁ v'⁻¹ y⁻¹`
  obtain ⟨b₀, hb₀, htb⟩ : ∃ b₀ ∈ W₂, t = (g : S)⁻¹ * b₀ * g := ⟨_, hg', by group⟩
  have hv' : (b : S) * v * (b : S)⁻¹ ∈ V := norm_mem (hVW b.2) v.2
  obtain ⟨v', hv'V, hv'e⟩ : ∃ v' ∈ V, v' = (b : S) * v * (b : S)⁻¹ := ⟨_, hv', rfl⟩
  obtain ⟨b₁, hb₁, hb₁e⟩ : ∃ b₁ ∈ W₂, b₁ = (b : S) * b₀ * (b : S)⁻¹ :=
    ⟨_, W₂.mul_mem (W₂.mul_mem b.2 hb₀) (W₂.inv_mem b.2), rfl⟩
  have ht2 : t = y * (v' * b₁ * v'⁻¹) * (y : S)⁻¹ := by
    have hg2 : (g : S) = (y * b * v : S)⁻¹ := by rw [← he', inv_inv]
    rw [htb, he', hg2, hv'e, hb₁e]
    group
  have hb11 : b₁ ≠ 1 := fun h => ht1 (by rw [ht2, h]; group)
  have hW1c : ∀ c ∈ W₁, v'⁻¹ * c * v' ∈ W₁ := by
    intro c hc
    have hcQ : v'⁻¹ * c * v' ∈ Q := by
      have := norm_mem (hVQ (V.inv_mem hv'V)) (hW1Q hc)
      rwa [inv_inv] at this
    have h1 : c * (v' * b₁ * v'⁻¹) = (v' * b₁ * v'⁻¹) * c := by
      have h2 : v' * b₁ * v'⁻¹ = (y : S)⁻¹ * t * y := by rw [ht2]; group
      have h3 := hQc c (hW1Q hc) y y.2
      have h4 : c * (y : S)⁻¹ = (y : S)⁻¹ * c := hQc c (hW1Q hc) _ (Q.inv_mem y.2)
      calc c * (v' * b₁ * v'⁻¹) = (c * (y : S)⁻¹) * t * y := by rw [h2]; group
        _ = (y : S)⁻¹ * (c * t) * y := by rw [h4]; group
        _ = (y : S)⁻¹ * t * (c * y) := by rw [htW c hc]; group
        _ = _ := by rw [h3, h2]; group
    have h5 : (v'⁻¹ * c * v') * b₁ = b₁ * (v'⁻¹ * c * v') := by
      calc _ = v'⁻¹ * (c * (v' * b₁ * v'⁻¹)) * v' := by group
        _ = v'⁻¹ * ((v' * b₁ * v'⁻¹) * c) * v' := by rw [h1]
        _ = _ := by group
    have h6 : v'⁻¹ * c * v' ∈ normalizer (P : Set S) := by
      by_contra hne
      refine hb11 (hTIP _ hne b₁ (hW2P hb₁) ?_)
      rw [h5, mul_inv_cancel_right]
      exact hW2P hb₁
    have h7 : v'⁻¹ * c * v' ∈ W₁ ⊔ W₂ := hinf ▸ ⟨h6, le_normalizer hcQ⟩
    have h8 : W₁ ≤ normalizer (W₂ : Set S) := by
      intro d hd
      rw [mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        rw [hcomm d hd h hh, mul_inv_cancel_right]; exact hh
      · intro hh
        have := hcomm d hd _ hh
        have h9 : d * h * d⁻¹ = h := by
          have h10 : d * (d * h * d⁻¹) * d⁻¹ = d * h * d⁻¹ := by rw [this, mul_inv_cancel_right]
          have h11 : d⁻¹ * (d * (d * h * d⁻¹) * d⁻¹) * d = d⁻¹ * (d * h * d⁻¹) * d := by rw [h10]
          simpa [mul_assoc] using h11
        rwa [h9] at hh
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right _ _ h8] at h7
    obtain ⟨d, hd, e, he, hde⟩ := h7
    have h9 : e ∈ Q := by
      have : e = d⁻¹ * (v'⁻¹ * c * v') := by rw [← hde]; group
      rw [this]
      exact Q.mul_mem (Q.inv_mem (hW1Q hd)) hcQ
    have h10 : e = 1 := one_of_coprime hcop he h9
    have h11 : d * e = v'⁻¹ * c * v' := hde
    rw [← h11, h10, mul_one]
    exact hd
  -- `v'` acts on `W₁` as a scalar, so it is trivial
  have hv1 : v' = 1 := by
    by_contra hne
    let u : S := v'⁻¹
    have hu : u ∈ normalizer (W₁ : Set S) := norm_of_map W₁ fun c hc => by
      change v'⁻¹ * c * v'⁻¹⁻¹ ∈ W₁
      rw [inv_inv]; exact hW1c c hc
    have hcy : IsCyclic W₁ := isCyclic_of_prime_card hW1
    have hca : Nat.card (MulAut W₁) = q - 1 := by
      rw [IsCyclic.card_mulAut, hW1, Nat.totient_prime hq]
    have h1 : (normalizerMonoidHom W₁ ⟨u, hu⟩) ^ (q - 1) = 1 := by
      rw [← hca]; exact pow_card_eq_one'
    rw [← map_pow] at h1
    have h2 : u ^ (q - 1) * a * (u ^ (q - 1))⁻¹ = a :=
      congrArg Subtype.val (DFunLike.congr_fun h1 (⟨a, ha⟩ : W₁))
    have huV : u ∈ V := V.inv_mem hv'V
    have h3 : u ^ (q - 1) = 1 := by
      by_contra h4
      exact ha1 (hfree _ (V.pow_mem huV _) h4 a (hW1Q ha) (mul_inv_eq_iff_eq_mul.mp h2))
    have h4 : u ^ Nat.card V = 1 := by
      have := pow_card_eq_one' (x := (⟨u, huV⟩ : V))
      exact congrArg Subtype.val this
    have h5 : (Nat.card V).Coprime (q - 1) := by
      have h6 : (q ^ p - 1) / (q - 1) ≡ p [MOD q - 1] := geom_d hq.two_le dvd_rfl
      unfold Nat.Coprime
      rw [hV, h6.gcd_eq]
      refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_
      have := Nat.le_of_dvd (by have := hq.two_le; omega) h
      omega
    have h6 : orderOf u ∣ 1 := by
      rw [← h5.gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h4) (orderOf_dvd_of_pow_eq_one h3)
    have h7 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp h6)
    exact hne (inv_eq_one.mp h7)
  rw [hv1, one_mul, inv_one, mul_one] at ht2
  refine ⟨y, y.2, fun w hw => ?_⟩
  obtain ⟨k, hk⟩ := conj_unique hp W₂ hW2 hb₁ hb11 hw
  refine ⟨k, ?_⟩
  rw [ht2, conj_pow, hk]

theorem nil_comm {S : Type} [Group S] [Finite S] {p : ℕ} (hp : p.Prime) (K U : Subgroup S)
    (hK : Group.IsNilpotent K) (hUK : U ≤ K) (hKU : K ≤ normalizer (U : Set S))
    (hpU : ¬ p ∣ Nat.card U) {k : S} (hk : k ∈ K) (hkp : k ^ p = 1) :
    ∀ u ∈ U, u * k = k * u := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : IsPGroup p (zpowers (⟨k, hk⟩ : K)) := by
    have h2 : Nat.card (zpowers (⟨k, hk⟩ : K)) ∣ p ^ 1 := by
      rw [Nat.card_zpowers, pow_one]
      exact orderOf_dvd_of_pow_eq_one (Subtype.ext hkp)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp h2
    exact IsPGroup.of_card hj
  obtain ⟨R, hR⟩ := h1.exists_le_sylow
  have hn : (R : Subgroup K).Normal :=
    Sylow.normal_of_normalizerCondition Group.normalizerCondition_of_isNilpotent R
  obtain ⟨n, hn'⟩ := IsPGroup.iff_card.mp R.2
  intro u hu
  have hc : (Nat.card (U.subgroupOf K)).Coprime (Nat.card (R : Subgroup K)) := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hUK).toEquiv, hn']
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpU).symm.pow_right n
  have h3 := comm_of_norm hc (x := ⟨u, hUK hu⟩) (y := ⟨k, hk⟩) hu (hR (mem_zpowers _))
    (norm_mem (A := U) (hKU hk) (U.inv_mem hu))
    (hn.conj_mem _ (hR (mem_zpowers _)) _)
  exact congrArg Subtype.val h3

/-- A Frobenius complement of order `p q` over `W₁` has an element of order `p` that commutes
with `W₁`. -/
theorem exists_t {S : Type} [Group S] [Finite S] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (U K M W₁ : Subgroup S) (hKM : K ≤ M) (hMK : M ≤ normalizer (K : Set S))
    (hF : ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) (hc : Nat.card M = Nat.card K * (p * q))
    (hpK : ¬ p ∣ Nat.card K) (hqK : ¬ q ∣ Nat.card K) (hW1M : W₁ ≤ M) (hW1 : Nat.card W₁ = q)
    (hUK : U ≤ K) (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) (hMU : M ≤ normalizer (U : Set S))
    (hWf : ∀ a ∈ W₁, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) (hU1 : ∃ u ∈ U, u ≠ 1)
    (hpU : ¬ p ∣ Nat.card U) :
    ∃ t ∈ M, t ^ p = 1 ∧ t ≠ 1 ∧ ∀ a ∈ W₁, a * t = t * a := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hne : ¬ q ∣ p := fun h => hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have hn : (K.subgroupOf M).Normal := (normal_subgroupOf_iff_le_normalizer hKM).mpr hMK
  have hcK : Nat.card (K.subgroupOf M) = Nat.card K :=
    Nat.card_congr (subgroupOfEquivOfLe hKM).toEquiv
  have hi : (K.subgroupOf M).index = p * q := by
    have h1 := (K.subgroupOf M).card_mul_index
    rw [hcK, hc] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have hcop : (Nat.card K).Coprime (p * q) :=
    Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpK).symm
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqK).symm
  obtain ⟨E₀, hE₀⟩ := exists_right_complement'_of_coprime (N := K.subgroupOf M)
    (by rw [hcK, hi]; exact hcop)
  have hcE₀ : Nat.card E₀ = p * q := by
    have h1 := hE₀.card_mul_card
    rw [hcK, hc] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  obtain ⟨w₀, hw₀⟩ := exists_prime_orderOf_dvd_card' q (hcE₀ ▸ Dvd.intro_left p rfl)
  have hcW : Nat.card (W₁.subgroupOf M) = q ^ 1 := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hW1M).toEquiv, hW1, pow_one]
  have hiW : ¬ q ∣ (W₁.subgroupOf M).index := by
    have h1 := (W₁.subgroupOf M).card_mul_index
    rw [hcW, hc, pow_one, ← mul_assoc, mul_comm] at h1
    rw [Nat.eq_of_mul_eq_mul_right hq.pos h1]
    exact fun h => (hq.dvd_mul.mp h).elim hqK hne
  have hw₀q : (w₀ : M) ^ q = 1 := by
    have := pow_orderOf_eq_one w₀
    rw [hw₀] at this
    exact congrArg Subtype.val this
  have hw₀1 : (w₀ : M) ≠ 1 := fun h => hq.one_lt.ne' (by
    rw [← hw₀, orderOf_eq_one_iff]; exact Subtype.ext h)
  obtain ⟨m, hm⟩ := conj_mem hq _ hcW hiW hw₀q
  let E : Subgroup S := (E₀.map (MulAut.conj m).toMonoidHom).map M.subtype
  have hcE : Nat.card E = p * q := by
    rw [← hcE₀]
    exact (Nat.card_congr ((E₀.equivMapOfInjective _ (MulAut.conj m).injective).trans
      (equivMapOfInjective _ _ M.subtype_injective)).toEquiv).symm
  have hEM : E ≤ M := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hW1E : W₁ ≤ E := by
    intro a ha
    have h1 : ((m * w₀ * m⁻¹ : M) : S) ∈ E := ⟨_, ⟨w₀, w₀.2, rfl⟩, rfl⟩
    have h2 : ((m * w₀ * m⁻¹ : M) : S) ≠ 1 := fun h => hw₀1 (by
      have h3 : m * w₀ * m⁻¹ = 1 := Subtype.ext h
      have := mul_inv_eq_one.mp h3
      simpa using this)
    obtain ⟨k, hk⟩ := conj_unique hq W₁ hW1 (hm : ((m * w₀ * m⁻¹ : M) : S) ∈ W₁) h2 ha
    rw [← hk]
    exact E.pow_mem h1 k
  obtain ⟨t₀, ht₀⟩ := exists_prime_orderOf_dvd_card' (G := E) p (hcE ▸ Dvd.intro q rfl)
  have ht₀p : (t₀ : S) ^ p = 1 := by
    have := pow_orderOf_eq_one t₀
    rw [ht₀] at this
    exact congrArg Subtype.val this
  have ht₀1 : (t₀ : S) ≠ 1 := fun h => hp.one_lt.ne' (by
    rw [← ht₀, orderOf_eq_one_iff]; exact Subtype.ext h)
  have hcT : Nat.card (zpowers t₀) = p := by rw [Nat.card_zpowers, ht₀]
  have hT : (zpowers t₀).Normal := by
    refine normal_of_index_eq_minFac_card ?_
    have h1 := (zpowers t₀).card_mul_index
    rw [hcT, hcE] at h1
    rw [Nat.eq_of_mul_eq_mul_left hp.pos h1, hcE]
    have h2 : (p * q).minFac.Prime := Nat.minFac_prime (by
      have := hp.two_le; have := hq.two_le; nlinarith)
    have h3 : (p * q).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le (Dvd.intro_left p rfl)
    rcases h2.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq h2 hp).mp h] at h3
      omega
    · exact ((Nat.prime_dvd_prime_iff_eq h2 hq).mp h).symm
  by_contra hno
  push Not at hno
  let _ : CommGroup U :=
    { (inferInstance : Group U) with mul_comm := fun a b => Subtype.ext (hUc a a.2 b b.2) }
  let φ : E →* MulAut U := (normalizerMonoidHom U).comp (Subgroup.inclusion (hEM.trans hMU))
  have hφ : ∀ (e : E) (u : U), ((φ e u : U) : S) = e * u * (e : S)⁻¹ := fun _ _ => rfl
  obtain ⟨u, hu, hu1⟩ := hU1
  have key := pq_act φ (zpowers t₀) (W₁.subgroupOf E) ?_ ?_ ?_ ?_ ⟨u, hu⟩
  · rw [hcT] at key
    have h1 : u ^ p = 1 := congrArg Subtype.val key
    have h2 := (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1)
    rcases h2 with h2 | h2
    · exact hu1 (orderOf_eq_one_iff.mp h2)
    · exact hpU (h2 ▸ U.orderOf_dvd_natCard hu)
  · intro v hv
    obtain ⟨a, ha, ha1⟩ : ∃ a ∈ W₁, a ≠ 1 := by
      have : Nontrivial W₁ := Finite.one_lt_card_iff_nontrivial.mp (hW1 ▸ hq.one_lt)
      obtain ⟨a, h⟩ := exists_ne (1 : W₁)
      exact ⟨a, a.2, fun h' => h (Subtype.ext h')⟩
    have h1 := congrArg Subtype.val (hv ⟨a, hW1E ha⟩ ha)
    rw [hφ] at h1
    exact Subtype.ext (hWf a ha ha1 v v.2 (mul_inv_eq_iff_eq_mul.mp h1))
  · intro v hv
    have h1 := congrArg Subtype.val (hv t₀ (mem_zpowers _))
    rw [hφ] at h1
    have h2 := mul_inv_eq_iff_eq_mul.mp h1
    by_contra h3
    have h4 : (t₀ : S) ∈ K := hF v (hUK v.2) (fun h => h3 (Subtype.ext h))
      ⟨mem_centralizer_singleton_iff.mpr h2, hEM t₀.2⟩
    have h5 := K.orderOf_dvd_natCard h4
    rw [Subgroup.orderOf_coe, ht₀] at h5
    exact hpK h5
  · intro w _ t ht
    exact hT.conj_mem t ht w
  · intro w hw hw1 t ht htw
    by_contra ht1
    have h1 : t ^ p = 1 := by
      have := pow_card_eq_one' (x := (⟨t, ht⟩ : zpowers t₀))
      rw [hcT] at this
      exact congrArg Subtype.val this
    obtain ⟨a, ha, hat⟩ := hno t (hEM t.2) (congrArg Subtype.val h1)
      (fun h => ht1 (Subtype.ext h))
    obtain ⟨k, hk⟩ := conj_unique hq W₁ hW1 (hw : (w : S) ∈ W₁) (fun h => hw1 (Subtype.ext h)) ha
    refine hat ?_
    rw [← hk]
    have h2 : Commute (w : S) t := (congrArg Subtype.val htw).symm
    exact h2.pow_left k

theorem pow_coprime_one {S : Type} [Group S] {A : Subgroup S} {k : ℕ} {x : S} (hx : x ∈ A)
    (hk : x ^ k = 1) (hc : k.Coprime (Nat.card A)) : x = 1 := by
  have h : orderOf x ∣ 1 := by
    rw [← hc.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) (A.orderOf_dvd_natCard hx)
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h)

theorem pow_card_mem {S : Type} [Group S] {A : Subgroup S} {x : S} (hx : x ∈ A) :
    x ^ Nat.card A = 1 :=
  congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : A)))

/-- A conjugate of `U` in `N(P)` that has a conjugating element `g` with `N(U) ≤ N(P)^g`. -/
theorem not_conj {S : Type} [Group S] [Finite S] {q : ℕ} (P U M : Subgroup S)
    (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) (hUP : U ≤ normalizer (P : Set S))
    (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a)
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1)
    (hN : Nat.card (normalizer (P : Set S)) = Nat.card P * Nat.card U * q)
    (hPU : (Nat.card P).Coprime (Nat.card U)) (hUq : (Nat.card U).Coprime q)
    (W₁ : Subgroup S) (hW1 : W₁ ≤ normalizer (U : Set S)) (hW1P : W₁ ≤ normalizer (P : Set S))
    (hdec : ∀ s ∈ normalizer (P : Set S), ∃ x ∈ P, ∃ w ∈ W₁, ∃ u ∈ U, s = x * w * u)
    (hU1 : ∃ u ∈ U, u ≠ 1) (hNU : ¬ normalizer (U : Set S) ≤ normalizer (P : Set S))
    (hUM : normalizer (U : Set S) ≤ M) (g : S)
    (hg : ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P : Set S)) : False := by
  have hset : ((U ⊔ P : Subgroup S) : Set S) = (U : Set S) * (P : Set S) := coe_mul_of_left_le_normalizer_right _ _ hUP
  have hmem : ∀ d ∈ U ⊔ P, ∃ x ∈ P, ∃ u ∈ U, d = x * u := by
    intro d hd
    rw [← SetLike.mem_coe, hset] at hd
    obtain ⟨u, hu, x, hx, rfl⟩ := hd
    exact ⟨u * x * u⁻¹, norm_mem (hUP hu) hx, u, hu, by simp⟩
  have hPD : P ≤ U ⊔ P := le_sup_right
  have hUD : U ≤ U ⊔ P := le_sup_left
  have hcD : Nat.card (U ⊔ P : Subgroup S) = Nat.card P * Nat.card U := by
    rw [← Nat.card_prod]
    let e : P × U → (U ⊔ P : Subgroup S) := fun a =>
      ⟨a.1 * a.2, mul_mem (hPD a.1.2) (hUD a.2.2)⟩
    refine (Nat.card_congr (Equiv.ofBijective e ⟨?_, ?_⟩)).symm
    · rintro ⟨x, u⟩ ⟨x', u'⟩ h
      have h0 : (x : S) * u = x' * u' := congrArg Subtype.val h
      have h1 : (u : S) * (u' : S)⁻¹ = 1 := by
        refine one_of_coprime hPU ?_ (U.mul_mem u.2 (U.inv_mem u'.2))
        have : (u : S) * (u' : S)⁻¹ = (x : S)⁻¹ * x' := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, h0, mul_inv_cancel_right]
        rw [this]
        exact P.mul_mem (P.inv_mem x.2) x'.2
      have h2 : (u : S) = u' := mul_inv_eq_one.mp h1
      rw [h2] at h0
      exact Prod.ext (Subtype.ext (mul_right_cancel h0)) (Subtype.ext h2)
    · rintro ⟨d, hd⟩
      obtain ⟨x, hx, u, hu, rfl⟩ := hmem d hd
      exact ⟨(⟨x, hx⟩, ⟨u, hu⟩), rfl⟩
  have hDN : U ⊔ P ≤ normalizer (P : Set S) := sup_le hUP le_normalizer
  have hND : normalizer (P : Set S) ≤ normalizer ((U ⊔ P : Subgroup S) : Set S) := by
    intro s hs
    obtain ⟨x, hx, w, hw, u, hu, rfl⟩ := hdec s hs
    refine mul_mem (mul_mem (le_normalizer (hPD hx)) ?_) (le_normalizer (hUD hu))
    refine norm_of_map _ fun d hd => ?_
    obtain ⟨y, hy, v, hv, rfl⟩ := hmem d hd
    have h1 : w * (y * v) * w⁻¹ = (w * y * w⁻¹) * (w * v * w⁻¹) := by group
    rw [h1]
    exact mul_mem (hPD (norm_mem (hW1P hw) hy)) (hUD (norm_mem (hW1 hw) hv))
  have hUg : ∀ z ∈ U, g * z * g⁻¹ ∈ U ⊔ P := by
    intro z hz
    refine mem_of_pow _ _ hDN hND (by rw [hN, hcD]) hUq
      ((hg z).mp (hUM (le_normalizer hz))) ?_
    rw [conj_pow, pow_card_mem hz]; group
  obtain ⟨u, hu, hu1⟩ := hU1
  obtain ⟨x, hx, u₀, hu₀, hxu⟩ := hmem _ (hUg u hu)
  have hu₀1 : u₀ ≠ 1 := by
    intro h
    rw [h, mul_one] at hxu
    have h1 : x = 1 := pow_coprime_one (k := Nat.card U) hx
      (by rw [← hxu, conj_pow, pow_card_mem hu]; group) hPU.symm
    rw [h1] at hxu
    have := mul_inv_eq_one.mp hxu
    exact hu1 (by simpa using this)
  let f : P → P := fun y => ⟨y * (u₀ * (y : S)⁻¹ * u₀⁻¹),
    P.mul_mem y.2 (norm_mem (hUP hu₀) (P.inv_mem y.2))⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h3 : (a : S) * (u₀ * (a : S)⁻¹ * u₀⁻¹) = b * (u₀ * (b : S)⁻¹ * u₀⁻¹) :=
      congrArg Subtype.val hab
    have h4 : (a : S) * u₀ * (a : S)⁻¹ = b * u₀ * (b : S)⁻¹ := by
      apply mul_right_cancel (b := u₀⁻¹)
      simpa [mul_assoc] using h3
    have h5 : (b : S)⁻¹ * a = 1 := by
      refine hfree u₀ hu₀ hu₀1 _ (P.mul_mem (P.inv_mem b.2) a.2) ?_
      symm
      calc (b : S)⁻¹ * a * u₀ = (b : S)⁻¹ * (a * u₀ * (a : S)⁻¹) * a := by group
        _ = (b : S)⁻¹ * (b * u₀ * (b : S)⁻¹) * a := by rw [h4]
        _ = _ := by group
    exact Subtype.ext (inv_mul_eq_one.mp h5).symm
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hf ⟨x, hx⟩
  have hy' : (y : S) * (u₀ * (y : S)⁻¹ * u₀⁻¹) = x := congrArg Subtype.val hy
  have hgu : g * u * g⁻¹ = y * u₀ * (y : S)⁻¹ := by rw [hxu, ← hy']; group
  have hh : (y : S)⁻¹ * g ∈ normalizer (U : Set S) := by
    refine norm_of_map U fun z hz => ?_
    have h1 : (y : S)⁻¹ * g * z * ((y : S)⁻¹ * g)⁻¹ ∈ U ⊔ P := by
      have : (y : S)⁻¹ * g * z * ((y : S)⁻¹ * g)⁻¹ = (y : S)⁻¹ * (g * z * g⁻¹) * y := by group
      rw [this]
      exact mul_mem (mul_mem (inv_mem (hPD y.2)) (hUg z hz)) (hPD y.2)
    obtain ⟨x₁, hx₁, u₁, hu₁, h2⟩ := hmem _ h1
    have h3 : (x₁ * u₁) * u₀ = u₀ * (x₁ * u₁) := by
      have h4 : u₀ = (y : S)⁻¹ * (g * u * g⁻¹) * y := by rw [hgu]; group
      rw [← h2, h4]
      calc _ = (y : S)⁻¹ * g * (z * u) * g⁻¹ * y := by group
        _ = (y : S)⁻¹ * g * (u * z) * g⁻¹ * y := by rw [hUc z hz u hu]
        _ = _ := by group
    have h5 : u₀ * x₁ = x₁ * u₀ := by
      apply mul_right_cancel (b := u₁)
      calc u₀ * x₁ * u₁ = (x₁ * u₁) * u₀ := by rw [h3, mul_assoc]
        _ = x₁ * (u₁ * u₀) := by group
        _ = x₁ * (u₀ * u₁) := by rw [hUc u₁ hu₁ u₀ hu₀]
        _ = _ := by group
    rw [h2, hfree u₀ hu₀ hu₀1 x₁ hx₁ h5, one_mul]
    exact hu₁
  have hgN : g ∈ normalizer (P : Set S) := by
    have h1 := (hg _).mp (hUM hh)
    have h2 : g = g * ((y : S)⁻¹ * g) * g⁻¹ * y := by group
    rw [h2]
    exact mul_mem h1 (le_normalizer y.2)
  refine hNU fun s hs => ?_
  have h1 := (hg s).mp (hUM hs)
  have h2 : s = g⁻¹ * (g * s * g⁻¹) * g := by group
  rw [h2]
  exact mul_mem (mul_mem (inv_mem hgN) h1) hgN

theorem final {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (hodd : Odd (Nat.card S))
    {p q : ℕ} (P U Q V W₁ W₂ : Subgroup S) (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hP : Nat.card P = p ^ q)
    (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) (hUP : U ≤ normalizer (P : Set S))
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) (hW1 : Nat.card W₁ = q)
    (hW1U : W₁ ≤ normalizer (U : Set S))
    (hW1f : ∀ a ∈ W₁, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) (hW2P : W₂ ≤ P)
    (hPm : IsCoatom (normalizer (P : Set S)))
    (hNP : Nat.card (normalizer (P : Set S)) = Nat.card P * Nat.card U * q)
    (hNU : ¬ normalizer (U : Set S) ≤ normalizer (P : Set S))
    (hTIP : ∀ g, g ∉ normalizer (P : Set S) → ∀ x ∈ P, g * x * g⁻¹ ∈ P → x = 1)
    (hQc : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) (hQ : Nat.card Q = q ^ p)
    (hVQ : V ≤ normalizer (Q : Set S))
    (hfreeQ : ∀ u ∈ V, u ≠ 1 → ∀ x ∈ Q, u * x = x * u → x = 1) (hW2 : Nat.card W₂ = p)
    (hW2V : W₂ ≤ normalizer (V : Set S))
    (hW2f : ∀ a ∈ W₂, a ≠ 1 → ∀ u ∈ V, a * u = u * a → u = 1) (hW1Q : W₁ ≤ Q)
    (hNQ : Nat.card (normalizer (Q : Set S)) = Nat.card Q * Nat.card V * p)
    (hTIQ : ∀ g, g ∉ normalizer (Q : Set S) → ∀ x ∈ Q, g * x * g⁻¹ ∈ Q → x = 1)
    (hcomm : ∀ a ∈ W₁, ∀ b ∈ W₂, a * b = b * a)
    (hinf : normalizer (P : Set S) ⊓ normalizer (Q : Set S) = W₁ ⊔ W₂)
    (hU : Nat.card U = (p ^ q - 1) / (p - 1) ∨
      q ∣ p - 1 ∧ Nat.card U * q = (p ^ q - 1) / (p - 1))
    (hV : Nat.card V = (q ^ p - 1) / (q - 1))
    (htri : ∀ M : Subgroup S, IsCoatom M →
      (∃ g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P : Set S)) ∨
      (∃ g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (Q : Set S)) ∨
      ∃ K, K ≤ M ∧ K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
        ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K)
    (hAB : ∀ M K : Subgroup S, IsCoatom M → normalizer (U : Set S) ≤ M →
      (K ≤ M ∧ K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
        ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) →
      Nat.card M = Nat.card K * (p * q) ∧ M ≤ normalizer (U : Set S)) :
    ∃ y ∈ Q, (∀ w ∈ W₂, y * w * y⁻¹ ∈ normalizer (U : Set S)) ∧
      ∀ w ∈ W₂, w ≠ 1 → ∀ u ∈ U, y * w * y⁻¹ * u = u * (y * w * y⁻¹) → u = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hqp.ne'
  -- numbers
  have hUdvd : Nat.card U ∣ (p ^ q - 1) / (p - 1) := by
    rcases hU with h | ⟨-, h⟩
    · rw [h]
    · exact Dvd.intro _ h
  have hpU : ¬ p ∣ Nat.card U := fun h => by
    have h1 := (geom_p hp.two_le hq.pos).symm.trans
      ((Nat.modEq_zero_iff_dvd).mpr (h.trans hUdvd))
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.modEq_zero_iff_dvd).mp h1))
  have hU1q : Nat.card U ≡ 1 [MOD q] := free_card hq W₁ U 1 hW1
    (fun a ha => by simpa using hW1U ha)
    (fun a ha hne u hu h => hW1f a ha hne u hu (by simpa using h))
  have hqU : ¬ q ∣ Nat.card U := fun h => by
    have h1 := hU1q.symm.trans ((Nat.modEq_zero_iff_dvd).mpr h)
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.modEq_zero_iff_dvd).mp h1))
  have hV1p : Nat.card V ≡ 1 [MOD p] := free_card hp W₂ V 1 hW2
    (fun a ha => by simpa using hW2V ha)
    (fun a ha hne u hu h => hW2f a ha hne u hu (by simpa using h))
  have hpV : ¬ p ∣ Nat.card V := fun h => by
    have h1 := hV1p.symm.trans ((Nat.modEq_zero_iff_dvd).mpr h)
    exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.modEq_zero_iff_dvd).mp h1))
  have hqV : ¬ q ∣ Nat.card V := fun h => by
    rw [hV] at h
    have h1 := (geom_p hq.two_le hp.pos).symm.trans ((Nat.modEq_zero_iff_dvd).mpr h)
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.modEq_zero_iff_dvd).mp h1))
  have hq3 : 3 ≤ q := by
    rcases hq.two_le.lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 : q ∣ Nat.card S := hW1 ▸ W₁.card_subgroup_dvd_card
      rw [← h] at h1
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h1)
  have hUbig : p < Nat.card U := by
    have h1 : p ^ 2 ≤ (p ^ q - 1) / (p - 1) :=
      (Nat.pow_le_pow_right hp.pos (by omega)).trans (geom p q hp.two_le hq.pos)
    have h2 : (p ^ q - 1) / (p - 1) ≤ Nat.card U * q := by
      rcases hU with h | ⟨-, h⟩
      · rw [← h]; exact Nat.le_mul_of_pos_right _ hq.pos
      · exact h.ge
    by_contra h3
    push Not at h3
    have h4 : Nat.card U * q ≤ p * q := Nat.mul_le_mul_right _ h3
    have h5 : p * q < p * p := Nat.mul_lt_mul_of_pos_left hqp hp.pos
    nlinarith
  have hpP : ¬ p ∣ q := fun h => hqp.ne' ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hqP : ¬ q ∣ p := fun h => hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have cUp : (Nat.card U).Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpU).symm
  have cUq : (Nat.card U).Coprime q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqU).symm
  have cVq : (Nat.card V).Coprime q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqV).symm
  have hU1 : ∃ u ∈ U, u ≠ 1 := by
    have : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (hp.one_lt.trans hUbig)
    obtain ⟨a, h⟩ := exists_ne (1 : U)
    exact ⟨a, a.2, fun h' => h (Subtype.ext h')⟩
  obtain ⟨a₁, ha₁, ha₁1⟩ : ∃ a ∈ W₁, a ≠ 1 := by
    have : Nontrivial W₁ := Finite.one_lt_card_iff_nontrivial.mp (hW1 ▸ hq.one_lt)
    obtain ⟨a, h⟩ := exists_ne (1 : W₁)
    exact ⟨a, a.2, fun h' => h (Subtype.ext h')⟩
  obtain ⟨b₁, hb₁, hb₁1⟩ : ∃ a ∈ W₂, a ≠ 1 := by
    have : Nontrivial W₂ := Finite.one_lt_card_iff_nontrivial.mp (hW2 ▸ hp.one_lt)
    obtain ⟨a, h⟩ := exists_ne (1 : W₂)
    exact ⟨a, a.2, fun h' => h (Subtype.ext h')⟩
  obtain ⟨u₁, hu₁, hu₁1⟩ := id hU1
  have hW1P : W₁ ≤ normalizer (P : Set S) := by
    have h : W₁ ≤ normalizer (P : Set S) ⊓ normalizer (Q : Set S) := hinf ▸ le_sup_left
    exact fun x hx => (h hx).1
  -- the maximal subgroup over `N(U)`
  have hNUt : normalizer (U : Set S) ≠ ⊤ := by
    intro h
    have hn : U.Normal := normalizer_eq_top_iff.mp h
    rcases hn.eq_bot_or_eq_top with h1 | h1
    · rw [h1] at hu₁
      exact hu₁1 (mem_bot.mp hu₁)
    · exact hPm.1 (top_le_iff.mp (h1 ▸ hUP))
  obtain ⟨M, hM, hUM⟩ := (eq_top_or_exists_le_coatom (normalizer (U : Set S))).resolve_left hNUt
  rcases htri M hM with ⟨g, hg⟩ | ⟨g, hg⟩ | ⟨K, hK⟩
  · exfalso
    obtain ⟨f, hf, hfe, -⟩ := count P U W₁ hPc hUP hfree hNP (hW2P hb₁) hb₁1
      (fun a ha => hcomm a ha b₁ hb₁) hW1P (by rw [hW1, hP]; exact hpq.symm.pow_right q)
    have hfb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by
      rw [Nat.card_prod, Nat.card_prod, hNP, hW1]; ring⟩
    refine not_conj P U M hUc hUP hPc hfree hNP (by rw [hP]; exact cUp.symm.pow_left q) cUq W₁
      hW1U hW1P (fun s hs => ?_) hU1 hNU hUM g hg
    obtain ⟨⟨x, w, u⟩, he⟩ := hfb.surjective ⟨s, hs⟩
    have h1 := hfe (x, w, u)
    rw [he] at h1
    exact ⟨x, x.2, w, w.2, u, u.2, h1⟩
  · exfalso
    have h1 : g * a₁ * g⁻¹ ∈ Q := by
      refine mem_of_pow (k := q) (m := Nat.card V * p) Q (normalizer (Q : Set S)) le_normalizer
        le_rfl (by rw [hNQ, mul_assoc]) (cVq.symm.mul_right hpq.symm)
        ((hg _).mp (hUM (hW1U ha₁))) ?_
      have h2 := pow_card_mem ha₁
      rw [hW1] at h2
      rw [conj_pow, h2]; group
    have h2 : g * u₁ * g⁻¹ ∈ normalizer (Q : Set S) := (hg _).mp (hUM (le_normalizer hu₁))
    have h3 : g * (a₁ * u₁ * a₁⁻¹ * u₁⁻¹) * g⁻¹ ∈ Q := by
      have h4 := Q.mul_mem h1 (norm_mem h2 (Q.inv_mem h1))
      have h5 : g * a₁ * g⁻¹ * (g * u₁ * g⁻¹ * (g * a₁ * g⁻¹)⁻¹ * (g * u₁ * g⁻¹)⁻¹) =
          g * (a₁ * u₁ * a₁⁻¹ * u₁⁻¹) * g⁻¹ := by group
      rwa [h5] at h4
    have h4 : a₁ * u₁ * a₁⁻¹ * u₁⁻¹ ∈ U :=
      U.mul_mem (norm_mem (hW1U ha₁) hu₁) (U.inv_mem hu₁)
    have h5 : g * (a₁ * u₁ * a₁⁻¹ * u₁⁻¹) * g⁻¹ = 1 := pow_coprime_one (k := Nat.card U) h3
      (by rw [conj_pow, pow_card_mem h4]; group) (by rw [hQ]; exact cUq.pow_right p)
    have h6 : a₁ * u₁ * a₁⁻¹ * u₁⁻¹ = 1 := by
      have := mul_inv_eq_one.mp h5
      simpa using this
    exact hu₁1 (hW1f a₁ ha₁ ha₁1 u₁ hu₁ (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h6)))
  · obtain ⟨hcM, hMU⟩ := hAB M K hM hUM hK
    obtain ⟨hKM, hK1, hKn, hMK, hF⟩ := hK
    -- `U ≤ K`
    have hUM' : U ≤ M := le_normalizer.trans hUM
    have hex : ∃ u ∈ U, u ≠ 1 ∧ u ∈ K := by
      by_contra hno
      push Not at hno
      obtain ⟨k, hk, hk1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hK1 : ∃ k : K, k ≠ 1) |>.elim
        (fun k hk => (⟨k, k.2, fun h => hk (Subtype.ext h)⟩ : ∃ k ∈ K, k ≠ 1))
      have h1 : u₁ * k * u₁⁻¹ * k⁻¹ = 1 := by
        by_contra h2
        refine hno _ ?_ h2 (K.mul_mem (norm_mem (hMK (hUM' hu₁)) hk) (K.inv_mem hk))
        have h3 := U.mul_mem hu₁ (norm_mem (hMU (hKM hk)) (U.inv_mem hu₁))
        simpa [mul_assoc] using h3
      have h2 := mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
      exact hno u₁ hu₁ hu₁1 (hF k hk hk1 ⟨mem_centralizer_singleton_iff.mpr
        h2, hUM' hu₁⟩)
    obtain ⟨u₂, hu₂, hu₂1, hu₂K⟩ := hex
    have hUK : U ≤ K := fun z hz => hF u₂ hu₂K hu₂1 ⟨mem_centralizer_singleton_iff.mpr
      (by first | exact hUc _ hu₂ _ hz | exact hUc _ hz _ hu₂), hUM' hz⟩
    -- `K` has order prime to `p q`
    have hpK : ¬ p ∣ Nat.card K := by
      intro h
      obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' p h
      have h1 : (k : S) ^ p = 1 := by
        have := pow_orderOf_eq_one k
        rw [hk] at this
        exact congrArg Subtype.val this
      have h2 : (k : S) ≠ 1 := fun h => hp.one_lt.ne' (by
        rw [← hk, orderOf_eq_one_iff]; exact Subtype.ext h)
      have h3 := cent_card hp P U U hP hPc hUP hfree hNP hTIP
        (fun h => (hp.dvd_mul.mp h).elim hpU hpP) h1 h2
        (nil_comm hp K U hKn hUK (hKM.trans hMU) hpU k.2 h1) cUp
      omega
    have hqK : ¬ q ∣ Nat.card K := by
      intro h
      obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' q h
      have h1 : (k : S) ^ q = 1 := by
        have := pow_orderOf_eq_one k
        rw [hk] at this
        exact congrArg Subtype.val this
      have h2 : (k : S) ≠ 1 := fun h => hq.one_lt.ne' (by
        rw [← hk, orderOf_eq_one_iff]; exact Subtype.ext h)
      have h3 := cent_card hq Q V U hQ hQc hVQ hfreeQ hNQ hTIQ
        (fun h => (hq.dvd_mul.mp h).elim hqV hqP) h1 h2
        (nil_comm hq K U hKn hUK (hKM.trans hMU) hqU k.2 h1) cUq
      omega
    obtain ⟨t, htM, htp, ht1, htW⟩ := exists_t hp hq hqp U K M W₁ hKM hMK hF hcM hpK hqK
      (hW1U.trans hUM) hW1 hUK hUc hMU hW1f hU1 hpU
    obtain ⟨y, hy, hyt⟩ := place hp hq hqp P Q V W₁ W₂ hQc hQ hVQ hfreeQ hW2 hW1Q hW1 hW2V hNQ
      hTIQ hW2P hTIP hcomm hinf hV hpV htp ht1 htW
    refine ⟨y, hy, fun w hw => ?_, fun w hw hw1 u hu hwu => ?_⟩
    · obtain ⟨k, hk⟩ := hyt w hw
      rw [hk]
      exact hMU (M.pow_mem htM k)
    · by_contra hu0
      obtain ⟨k, hk⟩ := hyt w hw
      have h1 : y * w * y⁻¹ ∈ M := hk ▸ M.pow_mem htM k
      have h2 : y * w * y⁻¹ ∈ K := hF u (hUK hu) hu0 ⟨mem_centralizer_singleton_iff.mpr
        hwu, h1⟩
      have h3 : y * w * y⁻¹ = 1 := pow_coprime_one (k := p) h2 (by
        have h4 := pow_card_mem hw
        rw [hW2] at h4
        rw [conj_pow, h4]; group) ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpK)
      have h4 := mul_inv_eq_one.mp h3
      exact hw1 (by simpa using h4)

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 S _ _ _ hodd hsol N Side p q P U Q V W₁ W₂ hp hq hqp ⟨s1, s2, hcomm, hinf, hU, hV, htri⟩
  have h1' := h1 S hodd hsol p q P U Q V W₁ W₂ hp hq hqp s1 s2 hcomm hinf hU hV htri
  have h2' := h2 S hodd hsol p q P U Q V W₁ W₂ hp hq hqp s1 s2 hcomm hinf hU hV htri
  obtain ⟨hPc, -, hP, hUc, hUP, hfree, hW1, hW1U, hW1f, hW2P, hPm, hNP, hNU, hTIP⟩ := s1
  obtain ⟨hQc, -, hQ, -, hVQ, hfreeQ, hW2, hW2V, hW2f, hW1Q, -, hNQ, -, hTIQ⟩ := s2
  exact final hodd P U Q V W₁ W₂ hp hq hqp hPc hP hUc hUP hfree hW1 hW1U hW1f hW2P hPm hNP hNU
    hTIP hQc hQ hVQ hfreeQ hW2 hW2V hW2f hW1Q hNQ hTIQ hcomm hinf hU hV htri
    (fun M K hM hUM hK => ⟨h1' M K hM hUM hK, h2' M K hM hUM hK (h1' M K hM hUM hK)⟩)

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
