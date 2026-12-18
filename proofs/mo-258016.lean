import OMAStatements.S_mo_258016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258016.main := by
  classical
  intro k x y hS
  set t : Fin k → Finset ℕ := fun i => (y i - x i).natAbs.primeFactors with ht
  have hall : ∀ S : Finset (Fin k), S.card ≤ (S.biUnion t).card := by
    intro S
    refine (hS S).trans (Finset.card_le_card ?_)
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hpd, hne⟩ := hp
    have hpd' : (p : ℤ) ∣ ∏ i ∈ S, (y i - x i) := Int.natCast_dvd.mpr hpd
    have hne' : ∏ i ∈ S, (y i - x i) ≠ 0 := Int.natAbs_ne_zero.mp hne
    obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hpp) _).mp hpd'
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, ?_⟩
    rw [ht, Nat.mem_primeFactors]
    refine ⟨hpp, Int.natCast_dvd.mp hpi, ?_⟩
    exact Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hne' i hi)
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hfp : ∀ i, (f i).Prime ∧ f i ∣ (y i - x i).natAbs ∧ (y i - x i).natAbs ≠ 0 := by
    intro i
    have := hf i
    rw [ht, Nat.mem_primeFactors] at this
    exact this
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin k)), f i ≠ 0 := fun i _ => (hfp i).1.ne_zero
  have pp : Set.Pairwise ((Finset.univ : Finset (Fin k)) : Set (Fin k)) (Function.onFun Nat.Coprime f) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hfp i).1 (hfp j).1).mpr (fun h => hij (hfinj h))
  let r : Fin k → ℕ := fun i => ((-x i) % (f i : ℤ)).toNat
  obtain ⟨m, hm⟩ := Nat.chineseRemainderOfFinset r f Finset.univ hs pp
  refine ⟨(m : ℤ), fun i => ?_⟩
  obtain ⟨hp, hpd, hne⟩ := hfp i
  have hfpos : (0 : ℤ) < (f i : ℤ) := by exact_mod_cast hp.pos
  have h1 : (f i : ℤ) ∣ (r i : ℤ) - (m : ℤ) := (hm i (Finset.mem_univ i)).dvd
  have h2 : ((r i : ℕ) : ℤ) = (-x i) % (f i : ℤ) := by
    simp only [r]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hfpos.ne')
  have h3 : (f i : ℤ) ∣ (m : ℤ) + x i := by
    have h4 := Int.emod_add_ediv_mul (-x i) (f i : ℤ)
    have h5 : (m : ℤ) + x i = -((r i : ℤ) - m) - ((-x i) / (f i : ℤ)) * (f i : ℤ) := by
      rw [h2]; linarith
    rw [h5]
    exact dvd_sub (dvd_neg.mpr h1) (dvd_mul_left _ _)
  have h6 : (f i : ℤ) ∣ y i - x i := Int.natCast_dvd.mpr hpd
  have h7 : (f i : ℤ) ∣ (m : ℤ) + y i := by
    have : (m : ℤ) + y i = ((m : ℤ) + x i) + (y i - x i) := by ring
    rw [this]; exact dvd_add h3 h6
  have h8 : (f i : ℤ) ∣ ((Int.gcd ((m : ℤ) + x i) ((m : ℤ) + y i) : ℕ) : ℤ) :=
    Int.dvd_coe_gcd h3 h7
  have h9 : f i ∣ Int.gcd ((m : ℤ) + x i) ((m : ℤ) + y i) := Int.natCast_dvd_natCast.mp h8
  have h10 : Int.gcd ((m : ℤ) + x i) ((m : ℤ) + y i) ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    apply hne
    rw [Int.natAbs_eq_zero]
    linarith [h0.1, h0.2]
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero h10) h9
  have := hp.two_le
  omega
