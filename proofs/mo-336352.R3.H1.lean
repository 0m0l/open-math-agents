import OMAReductions.R_mo_336352_R3

/-!
# Unit-coordinate solutions of the Diophantine equation in MO 336352

Credit: @rautej1. The factorization and reciprocity strategy are given in
@nickpon's reduction mo-336352.R3, for the equation asked by @jarrettbranch.
-/

private theorem odd_of_first_coordinate_one (n : ℕ) (b c : ℤ)
    (hb : 0 < b) (he : (n : ℤ)^2 = c * (4*1*b-1-b)-b) : n % 2 = 1 := by
  let d := (3*b-1).toNat
  have hd : (d : ℤ) = 3*b-1 := Int.toNat_of_nonneg (by omega)
  have hfac : 3*(n : ℤ)^2+1 = d*(3*c-1) := by
    rw [hd]
    linarith only [he]
  by_contra hn
  have hn0 : n % 2 = 0 := by omega
  have dn : d % 3 = 2 := by omega
  have dd : d % 2 = 1 := by
    by_contra h
    have hd0 : (d : ℤ) = 2*((d/2 : ℕ) : ℤ) := by omega
    have hn0' : (n : ℤ) = 2*((n/2 : ℕ) : ℤ) := by omega
    rw [hd0, hn0'] at hfac
    ring_nf at hfac
    omega
  have hs : jacobiSym (-3) d = -1 := by
    rw [jacobiSym.mod_right (-3) (Nat.odd_iff.mpr dd)]
    change jacobiSym (-3) (d % 12) = -1
    rcases (show d % 12 = 5 ∨ d % 12 = 11 by omega) with h | h <;> rw [h] <;> norm_num
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hs
  have hz := congrArg (fun z : ℤ => (z : ZMod d)) hfac
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul] at hz
  refine ⟨3*(n : ZMod d), ?_⟩
  push_cast
  linear_combination -3 * hz

theorem OMA.solution : OMA.R_mo_336352_R3.H1 := by
  intro n
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hu,he⟩
    rcases hu with rfl | rfl | rfl
    · have h := odd_of_first_coordinate_one n b c hb he
      obtain ⟨k, hk⟩ := Nat.odd_iff.mpr h
      refine Or.inl ⟨2, rfl, ?_⟩
      rw [hk]
      use 2*k^2+2*k+1
      ring
    · let q := (3*a-1).toNat
      have hq : (q : ℤ) = 3*a-1 := Int.toNat_of_nonneg (by omega)
      refine Or.inl ⟨q, by omega, c.toNat, ?_⟩
      zify
      rw [hq, Int.toNat_of_nonneg hc.le]
      linarith only [he]
    · let q := (4*b-1).toNat
      have hq : (q : ℤ) = 4*b-1 := Int.toNat_of_nonneg (by omega)
      refine Or.inr ⟨q, by omega, (2*a-1).toNat, ?_⟩
      zify
      rw [hq, Int.toNat_of_nonneg (by omega : 0 ≤ 2*a-1)]
      linarith only [he]
  · rintro (⟨q,hq,m,hm⟩ | ⟨q,hq,m,hm⟩)
    · have hq' : (q : ℤ) = 3*(q/3 : ℕ)+2 := by omega
      have hm' : (n : ℤ)^2+1 = (q : ℤ)*m := by exact_mod_cast hm
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      refine ⟨(q/3 : ℕ)+1, 1, m, by positivity, by decide, by positivity, Or.inr (Or.inl rfl), ?_⟩
      rw [hq'] at hm'
      linarith only [hm']
    · have hq' : (q : ℤ) = 4*(q/4 : ℕ)+3 := by omega
      have hm' : 2*(n : ℤ)^2+1 = (q : ℤ)*m := by exact_mod_cast hm
      have hmod : m % 2 = 1 := by
        by_contra h
        have hme : m = 2*(m/2) := by omega
        rw [hme] at hm
        ring_nf at hm
        omega
      have hm2 : (m : ℤ) = 2*(m/2 : ℕ)+1 := by omega
      refine ⟨(m/2 : ℕ)+1, (q/4 : ℕ)+1, 1, by positivity, by positivity, by decide,
        Or.inr (Or.inr rfl), ?_⟩
      rw [hq', hm2] at hm'
      linarith only [hm']

