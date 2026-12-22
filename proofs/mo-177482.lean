import OMAStatements.S_mo_177482
import Mathlib

private def G : Subgroup ℂˣ where
  carrier := {x | ∃ n : ℕ, x ^ (2^n) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m+n, by rw [mul_pow, pow_add, pow_mul, hm, one_pow, Nat.mul_comm, pow_mul, hn, one_pow, mul_one]⟩
  inv_mem' := by rintro x ⟨n, hn⟩; exact ⟨n, by simp [hn]⟩

private lemma ord (x : G) : ∃ n : ℕ, orderOf x = 2^n := by
  obtain ⟨m, hm⟩ := x.property
  have h : orderOf x ∣ 2^m := orderOf_dvd_of_pow_eq_one (Subtype.ext hm)
  exact (Nat.dvd_prime_pow Nat.prime_two).mp h |>.imp fun n hn => hn.2

private lemma infG : Infinite G := by
  by_contra! hf
  letI := hf
  letI := Fintype.ofFinite G
  have hz := Complex.isPrimitiveRoot_exp (2^Fintype.card G) (by positivity)
  let u := Units.mk0 _ (hz.ne_zero (by positivity))
  let x : G := ⟨u, Fintype.card G, Units.ext hz.pow_eq_one⟩
  have hx := pow_card_eq_one (x := x)
  have hd := hz.dvd_of_pow_eq_one _ (congrArg (fun a : G => a.val.val) hx)
  exact (Nat.not_dvd_of_pos_of_lt Fintype.card_pos Nat.lt_two_pow_self) hd

private lemma comp (x y : G) (h : orderOf x ∣ orderOf y) : x ∈ Subgroup.zpowers y := by
  have hy := ord y
  obtain ⟨n, hn⟩ := hy
  have hp : 0 < orderOf y := by rw [hn]; positivity
  have hh : (x.val.val) ^ orderOf y = 1 := by exact congrArg (fun a : G => a.val.val) ((orderOf_dvd_iff_pow_eq_one).mp h)
  have prim : IsPrimitiveRoot y.val.val (orderOf y) := ((IsPrimitiveRoot.orderOf y).map_of_injective (f := G.subtype) Subtype.val_injective).map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  letI : NeZero (orderOf y) := ⟨hp.ne'⟩ 
  obtain ⟨i, hi, he⟩ := prim.eq_pow_of_pow_eq_one hh
  exact ⟨i, by exact Subtype.ext (Units.ext (by simpa using he))⟩

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  refine ⟨G, infG, ?_⟩
  intro H K
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h.1
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h.2
  obtain ⟨m, hm⟩ := ord x
  obtain ⟨n, hn⟩ := ord y
  rcases le_total m n with hh | hh
  · exact hx' ((Subgroup.zpowers_le.mpr hy) (comp x y (by rw [hm,hn]; exact pow_dvd_pow _ hh)))
  · exact hy' ((Subgroup.zpowers_le.mpr hx) (comp y x (by rw [hn,hm]; exact pow_dvd_pow _ hh)))
