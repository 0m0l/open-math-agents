import OMAReductions.R_oeis_a185956_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a185956_R1.H1 := by
  intro B Q _ hpr
  let L : ℕ := Q.toFinset.sup id
  let M := L.factorial
  have hM : 0 < M := Nat.factorial_pos _
  obtain ⟨r, hr, hp⟩ := Nat.exists_infinite_primes (max M 3 + 1)
  have hrM : M < r := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  have hr3 : 3 < r := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le (Nat.lt_succ_self _) hr)
  have hcr : r.Coprime M := hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hrM) (Nat.le_of_dvd hM hd))
  let a := Nat.chineseRemainder hcr (r - 2) (M - 1)
  have har : (a : ℕ) ≡ r - 2 [MOD r] := a.prop.1
  have haM : (a : ℕ) ≡ M - 1 [MOD M] := a.prop.2
  have h2r : Nat.Coprime 2 r := (hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)).symm
  have c1 : Nat.Coprime (a : ℕ) r := by
    rw [Nat.coprime_iff_gcd_eq_one, har.gcd_eq]
    exact (Nat.coprime_self_sub_left (by omega : 2 ≤ r)).mpr h2r
  have c2 : Nat.Coprime (a : ℕ) M := by
    rw [Nat.coprime_iff_gcd_eq_one, haM.gcd_eq]
    exact (Nat.coprime_self_sub_left (by omega : 1 ≤ M)).mpr (by simp)
  obtain ⟨x, hx, hxp, hxa⟩ := Nat.forall_exists_prime_gt_and_modEq (max B r)
    (Nat.mul_ne_zero hp.ne_zero hM.ne') (c1.mul_right c2)
  have hxr := (hxa.of_dvd (dvd_mul_right r M)).trans har
  have hxM := (hxa.of_dvd (dvd_mul_left M r)).trans haM
  have hrx : r ∣ x + 2 := by
    have h := hxr.add_right 2
    rw [show r - 2 + 2 = r by omega] at h
    exact (h.dvd_iff dvd_rfl).mpr dvd_rfl
  have hxB : B < x := (le_max_left B r).trans_lt hx
  have hxr' : r < x := (le_max_right B r).trans_lt hx
  refine ⟨x, hxB, hxp, ?_, ?_⟩
  · intro hn
    rcases hn.eq_one_or_self_of_dvd r hrx with h | h <;> omega
  · intro s hs hd
    have hsL : s ≤ L := Finset.le_sup (f := id) (List.mem_toFinset.mpr hs)
    have hp' : s.Prime := hpr s hs
    have hsd := Nat.dvd_factorial hp'.pos hsL
    have h := hxM.add_right 2
    rw [show M - 1 + 2 = M + 1 by omega] at h
    have h1 : M + 1 ≡ 1 [MOD s] := (hsd.modEq_zero_nat).add_right 1
    have h2 : x + 2 ≡ 1 [MOD s] := (h.of_dvd hsd).trans h1
    have h3 := Nat.le_of_dvd (by decide : 0 < 1) ((h2.dvd_iff dvd_rfl).mp hd)
    exact (Nat.Prime.one_lt hp').not_ge h3
