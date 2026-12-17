import FormalConjectures.Wikipedia.InverseGalois
import Mathlib

/-!
# Finite Galois covers along a chief series

A surjection from a finite Galois group suffices, by passage to the fixed
field of its kernel. Cyclic targets follow from a prime cyclotomic field.
For a proper minimal normal subgroup N, the quotient is strictly smaller.
If N is abelian, its prime torsion is characteristic and hence all of N.
Otherwise N is perfect and centerless. The extension then has a concrete
description as the pullback of Aut(N) along an outer action of the quotient.
The lift conditions below allow the realization of the quotient to vary.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R2

open InverseGalois IntermediateField

theorem realize_cover {G : Type} [Group G] (L : Type) [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (π : (L ≃ₐ[ℚ] L) →* G) (hπ : Function.Surjective π) : IsRealizable ℚ G := by
  let E := fixedField π.ker
  exact ⟨⟨⟨E, inferInstance, E.algebra', inferInstance,
    (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
      (IsGalois.normalAutEquivQuotient π.ker)⟩⟩⟩

theorem realize_cyclic (G : Type) [Group G] [Finite G] [IsCyclic G] :
    IsRealizable ℚ G := by
  obtain ⟨p, hp, _, hres⟩ := Nat.exists_prime_gt_modEq_one 0 (Nat.card_pos (α := G)).ne'
  let _ : Fact p.Prime := ⟨hp⟩
  let L := CyclotomicField p ℚ
  let _ : IsCyclotomicExtension {p} ℚ L := CyclotomicField.isCyclotomicExtension p ℚ
  let _ := IsCyclotomicExtension.isGalois {p} ℚ L
  let _ := IsCyclotomicExtension.finiteDimensional {p} ℚ L
  let e := IsCyclotomicExtension.autEquivPow L (Polynomial.cyclotomic.irreducible_rat hp.pos)
  let _ : IsCyclic (L ≃ₐ[ℚ] L) := e.isCyclic.mpr inferInstance
  let _ := IsCyclic.commGroup (α := L ≃ₐ[ℚ] L)
  let D := (powMonoidHom (Nat.card G) : (L ≃ₐ[ℚ] L) →* _).range
  let _ : IsCyclic ((L ≃ₐ[ℚ] L) ⧸ D) :=
    isCyclic_of_surjective _ (QuotientGroup.mk'_surjective D)
  have heq : Nat.card ((L ≃ₐ[ℚ] L) ⧸ D) = Nat.card G := by
    rw [← Subgroup.index_eq_card, IsCyclic.index_powMonoidHom_range,
      Nat.card_congr e.toEquiv, Nat.card_units, Nat.card_zmod,
      Nat.gcd_eq_right ((Nat.modEq_iff_dvd' hp.one_le).mp hres.symm)]
  let f : ((L ≃ₐ[ℚ] L) ⧸ D) ≃* G := mulEquivOfCyclicCardEq heq
  exact realize_cover L (f.toMonoidHom.comp (QuotientGroup.mk' D))
    (f.surjective.comp (QuotientGroup.mk'_surjective D))

theorem inner_normal (N : Type) [Group N] : (MulAut.conj (G := N)).range.Normal := by
  constructor
  rintro _ ⟨n, rfl⟩ a
  refine ⟨a n, ?_⟩
  ext x
  simp [MulAut.conj_apply]

theorem pullback_of_centerless {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hz : Subgroup.center N = ⊥) :
    let I := (MulAut.conj (G := N)).range
    letI : I.Normal := inner_normal N
    ∃ ρ : G ⧸ N →* MulAut N ⧸ I,
      Nonempty (G ≃* (ρ.comp (MonoidHom.fst (G ⧸ N) (MulAut N))).eqLocus
        ((QuotientGroup.mk' I).comp (MonoidHom.snd (G ⧸ N) (MulAut N)))) := by
  let I := (MulAut.conj (G := N)).range
  let _ : I.Normal := inner_normal N
  let a : G →* MulAut N := MulAut.conjNormal
  let q := QuotientGroup.mk' N
  let b := QuotientGroup.mk' I
  have hk : N ≤ (b.comp a).ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr ⟨⟨x, hx⟩, MulAut.conjNormal_val.symm⟩
  let ρ := QuotientGroup.lift N (b.comp a) hk
  let P := (ρ.comp (MonoidHom.fst (G ⧸ N) (MulAut N))).eqLocus
    (b.comp (MonoidHom.snd (G ⧸ N) (MulAut N)))
  let j : G →* P := (q.prod a).codRestrict P (fun _ => rfl)
  have hker : ∀ x : G, j x = 1 → x = 1 := by
    intro x hx
    have hq : q x = 1 := congrArg (fun t : P => t.val.1) hx
    have ha : a x = 1 := congrArg (fun t : P => t.val.2) hx
    let n : N := ⟨x, (QuotientGroup.eq_one_iff x).mp hq⟩
    have hn : MulAut.conj n = 1 := MulAut.conjNormal_val.symm.trans ha
    have hc : n ∈ Subgroup.center N := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      have h : n * y * n⁻¹ = y := DFunLike.congr_fun hn y
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    rw [hz] at hc
    exact congrArg N.subtype (show n = 1 from hc)
  have hinj : Function.Injective j := by
    intro x y h
    apply inv_mul_eq_one.mp
    apply hker
    rw [map_mul, map_inv, h, inv_mul_cancel]
  refine ⟨ρ, ⟨MulEquiv.ofBijective j ⟨hinj, ?_⟩⟩⟩
  rintro ⟨⟨u, v⟩, huv⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N u
  have hv : b (a x) = b v := huv
  have hi : (a x)⁻¹ * v ∈ I := (QuotientGroup.eq_one_iff _).mp
    (show b ((a x)⁻¹ * v) = 1 by rw [map_mul, map_inv, hv, inv_mul_cancel])
  obtain ⟨n, hn⟩ := hi
  refine ⟨x * n.val, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change q (x * n.val) = q x
    rw [map_mul, show q n.val = 1 from (QuotientGroup.eq_one_iff _).mpr n.property, mul_one]
  · change a (x * n.val) = v
    rw [map_mul, show a n.val = MulAut.conj n from MulAut.conjNormal_val, hn, mul_inv_cancel_left]

theorem characteristic_dichotomy {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hm : Minimal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) N) :
    ∀ D : Subgroup N, D.Characteristic → D = ⊥ ∨ D = ⊤ := by
  intro D hD
  by_cases h : D = ⊥
  · exact Or.inl h
  right
  have hne : D.map N.subtype ≠ ⊥ := by
    intro hz
    apply h
    apply Subgroup.map_subtype_inj.mp
    rw [hz, Subgroup.map_bot]
  have hu := hm.2 (y := D.map N.subtype) ⟨inferInstance, hne⟩ (Subgroup.map_subtype_le D)
  apply Subgroup.map_subtype_inj.mp
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact le_antisymm (Subgroup.map_subtype_le D) hu

theorem prime_exponent (A : Type) [Group A] [Finite A] [Nontrivial A]
    (hab : IsMulCommutative A)
    (hs : ∀ D : Subgroup A, D.Characteristic → D = ⊥ ∨ D = ⊤) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : A, x ^ p = 1 := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Fintype.one_lt_card (α := A)).ne'
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := A) p hd
  obtain ⟨⟨hcomm⟩⟩ := hab
  let D : Subgroup A :=
    { carrier := {y | y ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := by
        intro a b ha hb
        change a ^ p = 1 at ha
        change b ^ p = 1 at hb
        change (a * b) ^ p = 1
        rw [(show Commute a b from hcomm a b).mul_pow, ha, hb, one_mul]
      inv_mem' := by
        intro a ha
        change a ^ p = 1 at ha
        change a⁻¹ ^ p = 1
        rw [inv_pow, ha, inv_one] }
  have hc : D.Characteristic := by
    apply Subgroup.characteristic_iff_map_eq.mpr
    intro e
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change z ^ p = 1 at hz
      change (e z) ^ p = 1
      rw [← map_pow, hz, map_one]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      change y ^ p = 1 at hy
      change (e.symm y) ^ p = 1
      rw [← map_pow, hy, map_one]
  have hxD : x ∈ D := show x ^ p = 1 by rw [← hx, pow_orderOf_eq_one]
  rcases hs D hc with h | h
  · rw [h, Subgroup.mem_bot] at hxD
    rw [hxD, orderOf_one] at hx
    exact (hp.ne_one hx.symm).elim
  · exact ⟨p, hp, fun y => show y ∈ D by rw [h]; exact Subgroup.mem_top y⟩

/-- Covers of noncommutative finite simple groups. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : (L ≃ₐ[ℚ] L) →* S), Function.Surjective π

/-- Lifting across a minimal elementary abelian kernel, including nonsplit extensions. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ IsCyclic G →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
      Minimal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) N →
      IsMulCommutative N → (∃ p : ℕ, p.Prime ∧ ∀ x : N, x ^ p = 1) →
      IsRealizable ℚ (G ⧸ N) →
      ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
        (_ : IsGalois ℚ L) (π : (L ≃ₐ[ℚ] L) →* G), Function.Surjective π

/-- Covers of automorphism pullbacks for characteristically simple perfect kernels. -/
def H3 : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] [Nontrivial Q], IsRealizable ℚ Q →
    ∀ (N : Type) [Group N] [Finite N] [Nontrivial N],
      (∀ D : Subgroup N, D.Characteristic → D = ⊥ ∨ D = ⊤) →
      commutator N = ⊤ → Subgroup.center N = ⊥ →
      let I := (MulAut.conj (G := N)).range
      letI : I.Normal := inner_normal N
      ∀ ρ : Q →* MulAut N ⧸ I,
        ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
          (_ : IsGalois ℚ L) (π : (L ≃ₐ[ℚ] L) →*
            (ρ.comp (MonoidHom.fst Q (MulAut N))).eqLocus
              ((QuotientGroup.mk' I).comp (MonoidHom.snd Q (MulAut N)))),
          Function.Surjective π

theorem realize_finite (h1 : H1) (h2 : H2) (h3 : H3)
    (n : ℕ) (G : Type) [Group G] [Finite G] (hcard : Nat.card G = n) : IsRealizable ℚ G := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hcyc : IsCyclic G
    · exact realize_cyclic G
    have hnt : Nontrivial G := by
      rcases subsingleton_or_nontrivial G with h | h
      · exact (hcyc inferInstance).elim
      · exact h
    obtain ⟨N, hm⟩ := (Set.toFinite {M : Subgroup G | M.Normal ∧ M ≠ ⊥}).exists_minimal
      ⟨⊤, inferInstance, top_ne_bot⟩
    change Minimal (fun M : Subgroup G => M.Normal ∧ M ≠ ⊥) N at hm
    have hn : N.Normal := hm.1.1
    have hN : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hm.1.2
    by_cases htop : N = ⊤
    · have hs : IsSimpleGroup G := by
        constructor
        intro M hM
        by_cases h : M = ⊥
        · exact Or.inl h
        · have hl := hm.2 (y := M) ⟨hM, h⟩ (by rw [htop]; exact le_top)
          rw [htop] at hl
          exact Or.inr (top_unique hl)
      have hna : ¬ IsMulCommutative G := by
        rintro ⟨⟨hcomm⟩⟩
        let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
        exact hcyc (IsSimpleGroup.isCyclic (α := G))
      obtain ⟨L, _, _, _, _, π, hπ⟩ := h1 G hna
      exact realize_cover L π hπ
    have hq : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr htop
    have hlt : Nat.card (G ⧸ N) < n := by
      rw [← hcard, ← N.index_eq_card]
      have hc := N.index_mul_card
      have hpos := Subgroup.one_lt_index_of_ne_top htop
      have hlarge := (Subgroup.one_lt_card_iff_ne_bot N).mpr hm.1.2
      nlinarith
    have hbase := ih _ hlt (G ⧸ N) rfl
    have hs := characteristic_dichotomy N hm
    by_cases ha : IsMulCommutative N
    · obtain ⟨L, _, _, _, _, π, hπ⟩ :=
        h2 G hcyc N htop hm ha (prime_exponent N ha hs) hbase
      exact realize_cover L π hπ
    have hp : commutator N = ⊤ :=
      (hs _ inferInstance).resolve_left (fun h => ha ((commutator_eq_bot_iff N).mp h))
    have hz : Subgroup.center N = ⊥ := by
      refine (hs _ inferInstance).resolve_right ?_
      intro ht
      apply ha
      exact ⟨⟨fun x y => Subgroup.mem_center_iff.mp (ht.symm ▸ Subgroup.mem_top y) x⟩⟩
    obtain ⟨ρ, ⟨e⟩⟩ := pullback_of_centerless N hz
    obtain ⟨L, _, _, _, _, π, hπ⟩ := h3 (G ⧸ N) hbase N hs hp hz ρ
    exact realize_cover L (e.symm.toMonoidHom.comp π) (e.symm.surjective.comp hπ)

theorem main : H1 → H2 → H3 → type_of% @InverseGalois.inverse_galois_problem := by
  intro h1 h2 h3 G _ _
  obtain ⟨S, _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  obtain ⟨r⟩ := (realize_finite h1 h2 h3 _ S rfl).exists_realization
  exact ⟨⟨⟨r.L, r.to_field, r.to_algebra, r.to_isGalois, e.trans r.iso⟩⟩⟩

end OMA.R_InverseGalois_inverse_galois_problem_R2
