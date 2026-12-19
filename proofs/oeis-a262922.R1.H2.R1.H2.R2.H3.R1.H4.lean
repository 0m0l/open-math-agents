import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1

-- Credit: @Takagi-Masao

/-!
H4 of `oeis-a262922.R1.H2.R1.H2.R2.H3.R1`: the least flat value is at least two and the
lane `x - R` before the bad reset is itself a reset. Two resets at distance `R` are
impossible by reset spacing, so H4 holds.

The reset-spacing lemmas below are not yet in the R2 reduction on upstream main; they
are copied here together with their proofs so that this file compiles against the
post-merge environment. They use only lemmas already available from
`OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2` (via the H3.R1 reduction import).
-/

namespace A262922.ResetLag

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

variable {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}

/-- **Any two reset lanes are at least `R + 2` apart.**  After a reset the slope is zero;
a (possibly empty) run of flat divisions is followed by a flat adding lane, and then the
excursion length bound gives the distance. -/
theorem resets_spacing_general (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x y : ℕ}
    (hx : 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2))
    (hy : 0 < (d y).val ∧ (d (y+1)).val = 0 ∧
      T * sequence R u (N+y) = (d y).val * (N+y+2))
    (hxy : x < y) :
    R + 2 ≤ y - x := by
  classical
  let IsReset : ℕ → Prop := fun z =>
    0 < (d z).val ∧ (d (z+1)).val = 0 ∧
      T * sequence R u (N+z) = (d z).val * (N+z+2)
  have hex : ∃ z, x < z ∧ IsReset z := ⟨y, hxy, hy⟩
  let z := Nat.find hex
  have hz : x < z ∧ IsReset z := Nat.find_spec hex
  have hzmin : ∀ w, x < w → w < z → ¬ IsReset w := by
    intro w hxw hwz h
    exact Nat.find_min hex hwz ⟨hxw, h⟩
  have hzle : z ≤ y := Nat.find_min' hex ⟨hxy, hy⟩
  have hxflat : (d (x+1)).val = 0 := hx.2.1
  -- first lane after x+1 with a nonzero slope
  have hexpos : ∃ w, x + 1 < w ∧ 0 < (d w).val := by
    refine ⟨z, ?_, hz.2.1⟩
    have hne : z ≠ x + 1 := by
      intro h
      have hp := hz.2.1
      rw [h, hxflat] at hp
      omega
    have hx1z : x + 1 < z := by omega
    omega
  let w := Nat.find hexpos
  have hw : x + 1 < w ∧ 0 < (d w).val := Nat.find_spec hexpos
  have hwle : w ≤ z := Nat.find_min' hexpos ⟨by
    have hne : z ≠ x + 1 := by
      intro h
      have hp := hz.2.1
      rw [h, hxflat] at hp
      omega
    omega, hz.2.1⟩
  let y0 := w - 1
  have hy0_range : x + 1 ≤ y0 := by omega
  have hy0flat : (d y0).val = 0 := by
    by_cases heq : y0 = x + 1
    · rw [heq]; exact hxflat
    · have hlt : x + 1 < y0 := by omega
      have hnot : ¬ (x + 1 < y0 ∧ 0 < (d y0).val) := Nat.find_min hexpos (by omega)
      have hnotpos : ¬ 0 < (d y0).val := by
        intro hp
        exact hnot ⟨hlt, hp⟩
      omega
  have hwpos : 0 < (d (y0+1)).val := by
    have e : y0 + 1 = w := by omega
    rw [e]; exact hw.2
  -- y0 cannot be a reset
  have hy0_const : ∃ g, ∀ k,
      (sequence R u (N+(y0)+k*T)).gcd (N+(y0)+k*T+2) = g := by
    rcases lane_trichotomy (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hu y0 with
      ⟨g, hg⟩ | ⟨_, hzero, _⟩
    · exact ⟨g, hg⟩
    · exfalso
      have e : y0 + 1 = w := by omega
      rw [e] at hwpos
      omega
  obtain ⟨g0, hg0⟩ := hy0_const
  have hg0val : g0 = 1 := by
    by_cases h1 : g0 = 1
    · exact h1
    · exfalso
      have hg0pos : 0 < g0 := by
        have h := hg0 0
        simp only [zero_mul, add_zero] at h
        have hp : 0 < (sequence R u (N+y0)).gcd (N+y0+2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        rw [h] at hp
        exact hp
      have hg2 : 2 ≤ g0 := by omega
      obtain ⟨_, hBeq⟩ := lane_div_step (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
        hper haff (x:=y0) (g:=g0) hg2 hg0
      have e : y0 + 1 = w := by omega
      rw [e, hy0flat] at hBeq
      have hzero : (d w).val = 0 := by simpa using hBeq
      omega
  have hadd0 : ∀ k, (sequence R u (N+y0+k*T)).gcd (N+y0+k*T+2) = 1 := by
    intro k
    rw [hg0 k, hg0val]
  let L := y0 - (x + 1)
  have hy0eq : (x + 1) + L = y0 := by
    dsimp [L]; omega
  let n := z - y0
  have hzne : y0 + n = z := by
    dsimp [n]
    have : z ≥ y0 := by omega
    omega
  have hlanes : ∀ j, 1 ≤ j → j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+((x+1)+L+j)+i*T)).gcd
          (N+((x+1)+L+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+((x+1)+L+j)+i*T)).gcd
          (N+((x+1)+L+j)+i*T+2) = 1) := by
    intro j hj1 hj2
    have hv : (x + 1) + L + j = y0 + j := by omega
    have hvgt : x < y0 + j := by omega
    have hvlt : y0 + j < z := by omega
    have hnotreset : ¬ (0 < (d (y0+j)).val ∧ (d (y0+j+1)).val = 0 ∧
        T * sequence R u (N+(y0+j)) = (d (y0+j)).val * (N+(y0+j)+2)) := by
      intro h
      exact hzmin (y0+j) hvgt hvlt h
    rcases lane_trichotomy (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff hu (y0+j) with
      ⟨g, hg⟩ | hres
    · have hgpos : 0 < g := by
        have h := hg 0
        simp only [zero_mul, add_zero] at h
        have hp : 0 < (sequence R u (N+(y0+j))).gcd (N+(y0+j)+2) :=
          Nat.gcd_pos_of_pos_right _ (by omega)
        rw [h] at hp
        exact hp
      by_cases hg1 : g = 1
      · right
        intro i
        rw [hv, hg i, hg1]
      · left
        refine ⟨g, by omega, ?_⟩
        intro i
        rw [hv, hg i]
    · exfalso
      exact hnotreset hres
  have hflatL : (d ((x+1)+L)).val = 0 := by
    rw [hy0eq]; exact hy0flat
  have hadd0' : ∀ i, (sequence R u (N+((x+1)+L)+i*T)).gcd
      (N+((x+1)+L)+i*T+2) = 1 := by
    rw [hy0eq]; exact hadd0
  have hres : T * sequence R u (N+((x+1)+L+n)) =
      (d ((x+1)+L+n)).val * (N+((x+1)+L+n)+2) := by
    have e : (x+1)+L+n = z := by omega
    rw [e]; exact hz.2.2.2
  have hsp := chain_step_advance (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff (x:=x) (L:=L) (n:=n) hflatL hadd0' hlanes hres
  have hzx : z - x = L + 1 + n := by
    dsimp [L]
    omega
  omega


/-- No two resets can be exactly `R` lanes apart (the H4 case of the last-leaf split). -/
theorem no_reset_at_distance_R (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hR : 4 ≤ R) {x : ℕ} (hxR : R ≤ x)
    (hx : 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2))
    (hy : 0 < (d (x-R)).val ∧ (d (x-R+1)).val = 0 ∧
      T * sequence R u (N+(x-R)) = (d (x-R)).val * (N+(x-R)+2)) :
    False := by
  have h := resets_spacing_general (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff (x:=x-R) (y:=x) hy hx (by omega)
  have hdist : x - (x - R) = R := by omega
  omega
end A262922.ResetLag

/-- **H4 holds**: two resets at distance `R` are impossible by
`A262922.ResetLag.no_reset_at_distance_R`. -/
theorem OMA.solution : OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1.H4 := by
  intro R u T N d hR hu hT hper haff _hdp hh _hleast _hEven
  obtain ⟨_hdiv, hbad⟩ := hh
  obtain ⟨x, hx1, hx2, hx3, hxR, _hnot1, _hnot2, hy1, hy2, hy3⟩ := hbad
  exact A262922.ResetLag.no_reset_at_distance_R (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hR hxR ⟨hx1, hx2, hx3⟩ ⟨hy1, hy2, hy3⟩
