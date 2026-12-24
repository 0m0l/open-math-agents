import OMAStatements.S_mo_164980
import Mathlib

open LaurentPolynomial Polynomial

namespace OMA_Helpers

noncomputable def tU (k : Type) [Field k] (m : ℤ) : (k[T;T⁻¹])ˣ :=
  ⟨T m, T (-m), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

noncomputable def cU (k : Type) [Field k] (c : kˣ) : (k[T;T⁻¹])ˣ :=
  Units.map (LaurentPolynomial.C : k →+* k[T;T⁻¹]).toMonoidHom c

lemma tU_add (k : Type) [Field k] (a b : ℤ) : tU k (a + b) = tU k a * tU k b := by
  ext1; exact T_add a b

lemma tU_pow (k : Type) [Field k] (a : ℤ) (n : ℕ) : tU k a ^ n = tU k (n * a) := by
  ext1; exact T_pow a n

lemma unit_form (k : Type) [Field k] (u : (k[T;T⁻¹])ˣ) :
    ∃ (c : kˣ) (m : ℤ), u = cU k c * tU k m := by
  obtain ⟨N, p, hp⟩ := exists_T_pow (u : k[T;T⁻¹])
  obtain ⟨M, q, hq⟩ := exists_T_pow ((u⁻¹ : (k[T;T⁻¹])ˣ) : k[T;T⁻¹])
  have h : p * q = (X : k[X]) ^ (N + M) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, Units.mul_inv, one_mul,
      ← T_add]
    push_cast; rfl
  obtain ⟨i, -, w, hw⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro _ h)
  obtain ⟨c, hc, hcw⟩ := Polynomial.isUnit_iff.1 (w⁻¹).isUnit
  have hp2 : p = Polynomial.C c * X ^ i := by
    rw [hcw, ← hw, mul_comm, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨hc.unit, i - N, ?_⟩
  ext1
  have h3 : (u : k[T;T⁻¹]) = Polynomial.toLaurent p * T (-(N : ℤ)) := by
    rw [hp, mul_assoc, ← T_add]; simp
  rw [h3, hp2, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, mul_assoc, ← T_add,
    ← sub_eq_add_neg]
  rfl

lemma ct_inj (k : Type) [Field k] (c : kˣ) (a b : ℤ) (h : tU k a = cU k c * tU k b) :
    a = b := by
  have h1 := congrArg Units.val h
  change T a = LaurentPolynomial.C (c : k) * T b at h1
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [degree_T, degree_C_mul_T _ _ c.ne_zero] at h2
  exact_mod_cast h2

lemma cU_pow (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (hn : 0 < n) (c : kˣ) :
    ∃ d : kˣ, cU k d ^ n = cU k c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) hn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact c.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0, ?_⟩
  rw [cU, ← map_pow]
  congr 1
  ext; simpa using hz

lemma card_quot {G : Type*} [CommGroup G] (H : Subgroup G) (t : Multiplicative ℤ →* G) (n : ℕ)
    (h1 : ∀ m : ℤ, t (Multiplicative.ofAdd m) ∈ H ↔ (n : ℤ) ∣ m)
    (h2 : ∀ u : G, ∃ m : ℤ, (t (Multiplicative.ofAdd m))⁻¹ * u ∈ H) :
    Nat.card (G ⧸ H) = n := by
  have hs : Function.Surjective ((QuotientGroup.mk' H).comp t) := by
    intro x
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨m, hm⟩ := h2 u
    exact ⟨Multiplicative.ofAdd m, QuotientGroup.eq.2 hm⟩
  have hk : ((QuotientGroup.mk' H).comp t).ker =
      AddSubgroup.toSubgroup (AddSubgroup.zmultiples (n : ℤ)) := by
    ext m
    rw [MonoidHom.mem_ker]
    exact (QuotientGroup.eq_one_iff (t m)).trans ((h1 m.toAdd).trans Int.mem_zmultiples_iff.symm)
  have h3 := Subgroup.index_ker ((QuotientGroup.mk' H).comp t)
  rw [hk, AddSubgroup.index_toSubgroup, Int.index_zmultiples, MonoidHom.range_eq_top.2 hs,
    Int.natAbs_natCast] at h3
  rw [h3]
  exact (Nat.card_congr (Equiv.Set.univ _)).symm

noncomputable def tH (k : Type) [Field k] : Multiplicative ℤ →* (k[T;T⁻¹])ˣ :=
  MonoidHom.mk' (fun m => tU k m.toAdd) (fun a b => tU_add k a.toAdd b.toAdd)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_164980.main := by
  intro k _ _ n hn
  constructor
  · refine card_quot _ (tH k) n (fun m => ?_) (fun u => ?_)
    · change tU k m ∈ _ ↔ _
      constructor
      · rintro ⟨w, hw⟩
        change w ^ n = _ at hw
        obtain ⟨c, j, rfl⟩ := unit_form k w
        refine ⟨j, ct_inj k (c ^ n) _ _ ?_⟩
        rw [← hw, mul_pow, tU_pow, cU, cU, map_pow]
      · rintro ⟨j, rfl⟩
        exact ⟨tU k j, tU_pow k j n⟩
    · obtain ⟨c, m, rfl⟩ := unit_form k u
      obtain ⟨d, hd⟩ := cU_pow k n hn c
      refine ⟨m, cU k d, ?_⟩
      change cU k d ^ n = (tU k m)⁻¹ * _
      rw [hd, mul_comm (cU k c), inv_mul_cancel_left]
  · intro u
    obtain ⟨c, m, rfl⟩ := unit_form k u
    obtain ⟨d, hd⟩ := cU_pow k n hn c
    refine ⟨cU k d * tU k m, ?_⟩
    change (cU k d * tU k m) ^ n = _
    rw [mul_pow, hd, map_mul]
    congr 1
    · ext1
      simp [cU, OMA.S_mo_164980.powMap]
    · ext1
      rw [tU_pow]
      change T _ = OMA.S_mo_164980.powMap k n (T m)
      rw [OMA.S_mo_164980.powMap, eval₂_T]
      have : (isUnit_T (R := k) (n : ℤ)).unit = tU k n := by ext1; rfl
      rw [this]
      have h : ∀ m : ℤ, tU k n ^ m = tU k (n * m) := by
        intro m
        cases m with
        | ofNat a =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, tU_pow, mul_comm]
        | negSucc a =>
          rw [zpow_negSucc, tU_pow, inv_eq_iff_mul_eq_one, ← tU_add, Int.negSucc_eq]
          have e : ((a + 1 : ℕ) : ℤ) * n + n * -((a : ℤ) + 1) = 0 := by push_cast; ring
          rw [e]
          ext1; exact T_zero
      rw [h]; rfl
