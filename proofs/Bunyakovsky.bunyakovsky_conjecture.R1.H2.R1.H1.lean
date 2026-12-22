import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1
import Mathlib

/-! Bridge: an irreducible `f` of degree at least `2` has `f 0 ≠ 0` (else `X ∣ f`); the Schinzel
condition at `p` gives a residue `r < p` with `p ∤ f r` (as `n - n % p ∣ f n - f (n % p)`); a positive
leading coefficient makes `f n` eventually positive; unbounded prime values give an infinite set. -/

open Polynomial Filter

theorem OMA.solution : OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1.H1 := by
  intro H f hdeg hB hS
  obtain ⟨hdeg1, hirr, hlc⟩ := hB
  have h0 : f.coeff 0 ≠ 0 := by
    intro hc
    obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr hc
    rcases hirr.isUnit_or_isUnit hg with hu | hu
    · exact Polynomial.not_isUnit_X hu
    · have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : f.natDegree = 1 := by
        rw [hg, Polynomial.natDegree_mul Polynomial.X_ne_zero hu.ne_zero, hg0,
          Polynomial.natDegree_X]
      omega
  have hloc : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ f.eval (r : ℤ) := by
    intro p hp
    obtain ⟨n, hn⟩ := hS p hp
    have hn' := hn f (Finset.mem_singleton_self f)
    refine ⟨n % p, Nat.mod_lt _ hp.pos, fun hd => hn' ?_⟩
    have h1 := Polynomial.sub_dvd_eval_sub (n : ℤ) ((n % p : ℕ) : ℤ) f
    have h2 : (p : ℤ) ∣ (n : ℤ) - ((n % p : ℕ) : ℤ) := by
      rw [Int.natCast_mod, Int.emod_def]
      simp
    have h3 := dvd_add (h2.trans h1) hd
    simpa using h3
  have hpos : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
    have hinj : Function.Injective (Int.castRingHom ℝ) := by
      intro a b h
      exact Int.cast_injective h
    have hgdeg : (f.map (Int.castRingHom ℝ)).degree = f.degree :=
      Polynomial.degree_map_eq_of_injective hinj f
    have hglc : (f.map (Int.castRingHom ℝ)).leadingCoeff = (f.leadingCoeff : ℝ) :=
      Polynomial.leadingCoeff_map_of_injective hinj f
    have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (f.map (Int.castRingHom ℝ))
      (by rw [hgdeg]; exact lt_of_lt_of_le (by norm_num) hdeg1)
      (by rw [hglc]; exact_mod_cast hlc.le)
    have hev := (ht.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    refine ⟨M, fun n hn => ?_⟩
    have h1 := hM n hn
    simp only [Function.comp, Polynomial.eval_natCast_map, eq_intCast] at h1
    exact_mod_cast h1
  have hres := H f hdeg hirr hlc h0 hloc hpos
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hBd⟩
  obtain ⟨n, hn, p, hp, he⟩ := hres (B + 1)
  have hmem : n ∈ {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime} := by
    simp only [Set.mem_setOf_eq, he, Int.natAbs_natCast]
    exact hp
  have := hBd hmem
  omega
