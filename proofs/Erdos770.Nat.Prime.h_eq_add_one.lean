import FormalConjectures.ErdosProblems.«770»

/-! This shortens shenxicao's root-counting proof by expressing divisibility of
the common gcd directly in terms of roots of `X^n - 1` in `ZMod p`. -/

open Finset

theorem OMA.solution : type_of% @Erdos770.Nat.Prime.h_eq_add_one := by
  intro n hn
  have hnpos : 0 < n := by omega
  let G (k : ℕ) := ((Icc 2 k).image fun i => i ^ n - 1).gcd id
  have dvdG (p k : ℕ) : p ∣ G k ↔ ∀ i ∈ Icc 2 k, (i : ZMod p) ^ n = 1 := by
    simp only [G, Finset.dvd_gcd_iff, forall_mem_image, id_eq]
    refine forall₂_congr fun i hi => ?_
    have h := (mem_Icc.mp hi).1
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
      Nat.cast_one, Nat.cast_pow, sub_eq_zero]
  have gcdOne (k : ℕ) (hk : n ≤ k) (hc : k = n → ¬ (n + 1).Prime) : G k = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hd => ?_
    have : Fact p.Prime := ⟨hp⟩
    have H := (dvdG p k).mp hd
    have hkp : k < p := by
      by_contra! h
      simpa [hnpos.ne'] using H p (mem_Icc.mpr ⟨hp.two_le, h⟩)
    have hnp : n + 1 < p := by
      by_contra! h
      exact hc (by omega) (show p = n + 1 by omega ▸ hp)
    let I := Icc 1 (n + 1)
    let f : ℕ → ZMod p := Nat.cast
    have hinj : Set.InjOn f I := by
      intro i hi j hj e
      simp only [I, coe_Icc, Set.mem_Icc] at hi hj
      simpa [Nat.mod_eq_of_lt (show i < p by omega), Nat.mod_eq_of_lt (show j < p by omega)]
        using (ZMod.natCast_eq_natCast_iff' i j p).mp e
    have hsub : I.image f ⊆ (Polynomial.nthRoots n (1 : ZMod p)).toFinset := by
      rintro _ hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hnpos).mpr ?_)
      change (i : ZMod p) ^ n = 1
      have hi' := mem_Icc.mp hi
      rcases Nat.eq_or_lt_of_le hi'.1 with rfl | h2
      · simp
      by_cases hik : i ≤ k
      · exact H i (mem_Icc.mpr ⟨h2, hik⟩)
      obtain ⟨a, ⟨b, hab⟩, ha, ha'⟩ := Nat.exists_dvd_of_not_prime2
        (show 2 ≤ n + 1 by omega) (hc (by omega))
      have hb : 2 ≤ b := by
        by_contra! h
        have hle := Nat.mul_le_mul_left a (show b ≤ 1 by omega)
        rw [Nat.mul_one] at hle
        omega
      rw [show i = a * b by omega, Nat.cast_mul, mul_pow, H a (mem_Icc.mpr ⟨ha, by omega⟩),
        H b (mem_Icc.mpr ⟨hb, by nlinarith⟩), one_mul]
    have hcard := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_nthRoots n (1 : ZMod p)))
    rw [card_image_of_injOn hinj] at hcard
    simp [I] at hcard
  let A := {m : ℕ∞ | 2 < m ∧ G m.toNat = 1}
  have memA {k : ℕ} (hk : 2 < k) (hg : G k = 1) : (k : ℕ∞) ∈ A := by
    simpa [A] using And.intro hk hg
  change sInf A = ((n + 1 : ℕ) : ℕ∞) ↔ (n + 1).Prime
  constructor
  · intro e
    by_contra hp
    have h := sInf_le (memA hn (gcdOne n le_rfl fun _ => hp))
    rw [e] at h
    exact (Nat.not_succ_le_self _ (by exact_mod_cast h))
  · intro hp
    refine le_antisymm (sInf_le (memA (by omega) (gcdOne _ (by omega) (by omega)))) ?_
    refine le_sInf fun m hm => ?_
    cases m with
    | top => exact le_top
    | coe k =>
      by_contra! h
      have hk : k ≤ n := Nat.lt_succ_iff.mp (by exact_mod_cast h)
      have hd : n + 1 ∣ G k := (dvdG (n + 1) k).mpr fun i hi => by
        have hI := mem_Icc.mp hi
        have : Fact (n + 1).Prime := ⟨hp⟩
        have hi0 : (i : ZMod (n + 1)) ≠ 0 := fun e => by
          have hl := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp e)
          omega
        simpa using ZMod.pow_card_sub_one_eq_one hi0
      have hg : G k = 1 := hm.2
      exact hp.ne_one (Nat.dvd_one.mp (hg ▸ hd))
