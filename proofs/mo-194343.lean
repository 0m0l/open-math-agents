import OMAStatements.S_mo_194343
import Mathlib

open scoped NumberField
open OMA.S_mo_194343

theorem OMA.aux_dvd {K : Type} [Field K] [NumberField K] (l : ℕ) (hl : l.Prime) (s : 𝓞 K) :
    (∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ s ∈ P) ↔
    l ∣ (Algebra.norm ℤ s).natAbs := by
  rw [← Ideal.absNorm_span_singleton]
  constructor
  · rintro ⟨P, hP, hPl, hsP⟩
    have h1 : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {s}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hsP)
    have h2 : ((Ideal.absNorm P : ℕ) : ℤ) ∈ P.under ℤ := by
      rw [Ideal.under, Ideal.mem_comap]; simpa using Ideal.absNorm_mem P
    rw [hPl, Ideal.mem_span_singleton] at h2
    exact dvd_trans (Int.natCast_dvd_natCast.mp h2) h1
  · intro h
    obtain ⟨P, hPmax, hPl, hPd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl _ h
    exact ⟨P, hPmax.isPrime, hPl, Ideal.dvd_span_singleton.mp hPd⟩

theorem OMA.aux_notp {K : Type} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) (z : 𝓞 K)
    (hz : IsPrimitiveRoot z p) : ¬ Occurs (p := p) z p := by
  rintro ⟨I, hI, P, hP, hPp, hsP⟩
  have := hP
  haveI : Fact p.Prime := ⟨hp⟩
  have hmem : ∀ n : ℕ, ((n : 𝓞 K) ∈ P ↔ p ∣ n) := by
    intro n
    have : ((n : ℤ) ∈ P.under ℤ) ↔ (n : 𝓞 K) ∈ P := by
      rw [Ideal.under, Ideal.mem_comap]; simp
    rw [← this, hPp, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  have hq : ∀ n : ℕ, ((n : 𝓞 K ⧸ P) = 0 ↔ p ∣ n) := by
    intro n
    rw [← hmem, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  haveI : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr ((hq p).mpr dvd_rfl)
  have hw : Ideal.Quotient.mk P z = 1 := by
    have h1 : (Ideal.Quotient.mk P z - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← map_pow, hz.pow_eq_one, map_one, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp h1)
  have hs : Ideal.Quotient.mk P (rootSum z I) = (I.card : 𝓞 K ⧸ P) := by
    simp [rootSum, map_sum, map_pow, hw]
  have hcard : p ∣ I.card := by
    rw [← hq, ← hs]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsP
  have hne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact hI (by simp [rootSum])
  have h1 : I.card ≤ p - 1 := by
    simpa using Finset.card_le_univ I
  have h2 := Nat.le_of_dvd (Finset.card_pos.mpr hne) hcard
  have := hp.two_le
  omega

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  classical
  intro p hp _ K _ _ _ z hz
  refine ⟨fun l hl => ?_, OMA.aux_notp p hp z hz⟩
  unfold normProduct
  rw [(Nat.prime_iff.mp hl).dvd_finset_prod_iff]
  constructor
  · rintro ⟨I, hI, h⟩
    exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, (OMA.aux_dvd l hl _).mp h⟩
  · rintro ⟨I, hI, h⟩
    exact ⟨I, (Finset.mem_filter.mp hI).2, (OMA.aux_dvd l hl _).mpr h⟩
