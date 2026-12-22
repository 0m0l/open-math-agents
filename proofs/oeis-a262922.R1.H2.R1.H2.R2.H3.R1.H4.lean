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

namespace A262922.ResetLag

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

/-- Strip from K all primes dividing the final modulus M. The remaining
factor k gives an offset at which no divisor of P greater than one can occur. -/
theorem coprime_offset {P M K : ℕ} (hK : 0 < K) (hP : P ∣ M * K) :
    ∃ k, 0 < k ∧ k ∣ K ∧ ∀ z : ℕ, z + k = M → Nat.Coprime z P := by
  suffices aux : ∀ l : ℕ, 0 < l → (∃ a : ℕ, P ∣ M^a * l) →
      ∃ k, 0 < k ∧ k ∣ l ∧ ∀ z : ℕ, z + k = M → Nat.Coprime z P from
    aux K hK ⟨1, by simpa only [pow_one] using hP⟩
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    rintro hl ⟨a, ha⟩
    by_cases hc : ∀ z : ℕ, z + l = M → Nat.Coprime z P
    · exact ⟨l, hl, dvd_refl _, hc⟩
    push Not at hc
    obtain ⟨z, hz, hn⟩ := hc
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (show z.gcd P ≠ 1 from hn)
    have hqz := hqg.trans (Nat.gcd_dvd_left z P)
    have hqa := (hqg.trans (Nat.gcd_dvd_right z P)).trans ha
    have hql : q ∣ l := by
      rcases hq.dvd_mul.mp hqa with h | h
      · exact (Nat.dvd_add_iff_right hqz).mpr (hz.symm ▸ hq.dvd_of_dvd_pow h)
      · exact h
    have hqm : q ∣ M := hz ▸ dvd_add hqz hql
    have hnext : P ∣ M^(a+1) * (l/q) := by
      rw [pow_succ, mul_assoc]
      apply ha.trans
      apply Nat.mul_dvd_mul_left
      have hmul := Nat.mul_dvd_mul_right hqm (l/q)
      rwa [mul_comm q, Nat.div_mul_cancel hql] at hmul
    obtain ⟨k, hk, hkl, hcop⟩ := ih (l/q) (Nat.div_lt_self hl hq.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hl hql) hq.pos) ⟨a+1, hnext⟩
    exact ⟨k, hk, hkl.trans (Nat.div_dvd_of_dvd hql), hcop⟩

/-- If t ordinary divisions end the excursion, then (t+1)p ≤ S.
We exhibit an addition j with (n-j)p ≤ S, possibly the initial one. -/
theorem addition_near_reset {n M K p S : ℕ} {g : ℕ → ℕ}
    (hn : 0 < n) (hm : n ≤ M) (h0 : g 0 = 1)
    (hd : ∀ j < n, g j ∣ M - (n-j))
    (hK : 0 < K) (hP : (∏ j ∈ Finset.range n, g j) ∣ M * K)
    (hS : S = p * K) :
    ∃ j < n, g j = 1 ∧ (n-j)*p ≤ S := by
  obtain ⟨k, hk, hdk, hcop⟩ := coprime_offset hK hP
  have hle : k ≤ K := Nat.le_of_dvd hK hdk
  rw [hS, mul_comm p K]
  by_cases hkn : k ≤ n
  · let j := n-k
    have hj : j < n := by dsimp [j]; omega
    have hjk : n-j = k := by dsimp [j]; omega
    refine ⟨j, hj, ?_, Nat.mul_le_mul_right p (hjk.le.trans hle)⟩
    have hc := hcop (M-(n-j)) (by omega)
    have hdiv := Nat.dvd_gcd (hd j hj) (Finset.dvd_prod_of_mem g (Finset.mem_range.mpr hj))
    exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ hdiv)
  · exact ⟨0, hn, h0, Nat.mul_le_mul_right p (by omega)⟩

/-- Center the weighted positions at q. Only the first q terms can give a
positive contribution to the deficit. -/
theorem centered_weights (w : ℕ → ℕ) {n q : ℕ} (hq : q ≤ n) :
    q * (∑ i ∈ Finset.range n, w i) + (∑ i ∈ Finset.range n, (i-q)*w i) =
    (∑ i ∈ Finset.range n, i*w i) + (∑ i ∈ Finset.range q, (q-i)*w i) := by
  have cut : (∑ i ∈ Finset.range q, (q-i)*w i) =
      ∑ i ∈ Finset.range n, (q-i)*w i := by
    apply Finset.sum_subset (Finset.range_mono hq)
    intro i _ hi
    rw [Nat.sub_eq_zero_of_le (by simp only [Finset.mem_range] at hi; omega), zero_mul]
  rw [cut, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, ← add_mul, show q + (i-q) = i + (q-i) by omega]

/-- The weighted identity and the last-addition bound together rule out
lengths R + 1 and R + 2 when both endpoint values are at least two. -/
theorem short_excursion_impossible {n R c p : ℕ} {w : ℕ → ℕ}
    (hR : 4 ≤ R) (hn : R < n) (hc : 2 ≤ c) (hp : 2 ≤ p)
    (h0 : w 0 = 1)
    (h12 : (w 1 = 1 ∧ w 2 ≤ 1) ∨ (w 1 = 0 ∧ w 2 ≤ c+R-1))
    (he : c + R * (∑ i ∈ Finset.range n, w i) + (∑ i ∈ Finset.range n, i*w i) =
      n * (∑ i ∈ Finset.range n, w i))
    (hj : ∃ j < n, 0 < w j ∧ (n-j)*p ≤ ∑ i ∈ Finset.range n, w i) :
    R+3 ≤ n := by
  by_contra! hsmall
  have h1 := centered_weights w (q := 1) (n := n) (by omega)
  have h2 := centered_weights w (q := 2) (n := n) (by omega)
  have h3 := centered_weights w (q := 3) (n := n) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, Nat.sub_zero,
    zero_add, one_mul, mul_one, show 2-1 = (1 : ℕ) by decide,
    show 3-1 = (2 : ℕ) by decide] at h1 h2 h3
  have hn2 : n = R+2 := by
    by_contra hne
    have hn1 : n = R+1 := by omega
    have he1 : c + R * (∑ i ∈ Finset.range n, w i)
        + (∑ i ∈ Finset.range n, i*w i) =
        (R+1) * (∑ i ∈ Finset.range n, w i) := by
      calc c + R * (∑ i ∈ Finset.range n, w i) + (∑ i ∈ Finset.range n, i*w i)
          = n * (∑ i ∈ Finset.range n, w i) := he
        _ = (R+1) * (∑ i ∈ Finset.range n, w i) := by rw [hn1]
    rw [add_mul, one_mul] at he1
    omega
  have he2 : c + R * (∑ i ∈ Finset.range n, w i)
      + (∑ i ∈ Finset.range n, i*w i) =
      R * (∑ i ∈ Finset.range n, w i)
        + 2 * (∑ i ∈ Finset.range n, w i) := by
    calc c + R * (∑ i ∈ Finset.range n, w i) + (∑ i ∈ Finset.range n, i*w i)
        = n * (∑ i ∈ Finset.range n, w i) := he
      _ = (R+2) * (∑ i ∈ Finset.range n, w i) := by rw [hn2]
      _ = R * (∑ i ∈ Finset.range n, w i)
        + 2 * (∑ i ∈ Finset.range n, w i) := by rw [add_mul]
  have h2c : c + (∑ i ∈ Finset.range n, (i - 2) * w i) = 2 + w 1 := by
    omega
  have h3c : c + (∑ i ∈ Finset.range n, w i)
      + (∑ i ∈ Finset.range n, (i - 3) * w i) = 3 + 2*w 1 + w 2 := by
    omega
  obtain ⟨j, hjn, hjw, hjS⟩ := hj
  have hj2 : j-2 ≤ ∑ i ∈ Finset.range n, (i-2)*w i :=
    (Nat.le_mul_of_pos_right (j-2) hjw).trans
      (Finset.single_le_sum (f := fun i => (i-2)*w i) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr hjn))
  rcases h12 with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
  · have hjle : j ≤ 3 := by omega
    have hSle : ∑ i ∈ Finset.range n, w i ≤ 4 := by omega
    have hlow : 6 ≤ (n-j)*p := by
      have h1 : (n-j)*2 ≤ (n-j)*p := Nat.mul_le_mul_left _ hp
      have h2 : 3 ≤ n-j := by omega
      have h3 : 6 ≤ (n-j)*2 := by omega
      omega
    omega
  · have hc2 : c = 2 := by omega
    have hjle : j ≤ 2 := by omega
    have hw2b : w 2 ≤ c+R-1 := hw2
    have hSle : ∑ i ∈ Finset.range n, w i ≤ R+2 := by omega
    have hlow : 2*R ≤ (n-j)*p := by
      have h1 : (n-j)*2 ≤ (n-j)*p := Nat.mul_le_mul_left _ hp
      have h2 : 2*R ≤ (n-j)*2 := by omega
      omega
    omega

variable {R u T N : ℕ} {d : ℕ → Fin (6*T+1)}

/-- **Short excursions are impossible when both endpoint flat values are at least 2.**
This is the sequence-level form of `short_excursion_impossible`, applying the scaling
identities of `excursion_scaled` and `reset_scaled_split`. -/
theorem excursion_length_ge_three (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    {x0 n : ℕ} (hflat : (d x0).val = 0)
    (hadd0 : ∀ i, (sequence R u (N+x0+i*T)).gcd (N+x0+i*T+2) = 1)
    (hlanes : ∀ j, 1 ≤ j → j < n → (∃ g, 2 ≤ g ∧
        ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = g) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1))
    (hres : T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2))
    (hpos : 0 < (d (x0+n)).val)
    (hnext : (d (x0+n+1)).val = 0)
    (hdivn : 2 ≤ (sequence R u (N+(x0+n))).gcd (N+(x0+n)+2))
    (hflat2 : ∀ y, (d y).val = 0 → 2 ≤ sequence R u (N+y)) :
    R+3 ≤ n := by
  let A : ℕ → ℕ := fun j => sequence R u (N + (x0 + j))
  let M : ℕ → ℕ := fun j => N + (x0 + j) + 2
  let g : ℕ → ℕ := fun j => (A j).gcd (M j)
  let P : ℕ → ℕ := fun j => (Finset.range j).prod (fun i => g i)
  let S1 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then P i else 0)
  let S2 : ℕ → ℕ := fun j => (Finset.range j).sum (fun i => if g i = 1 then i * P i else 0)
  let w : ℕ → ℕ := fun i => if g i = 1 then P i else 0
  have hlanes_all : ∀ j, j < n → (∃ gg, 2 ≤ gg ∧
      ∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = gg) ∨
      (∀ i, (sequence R u (N+(x0+j)+i*T)).gcd (N+(x0+j)+i*T+2) = 1) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; right; exact hadd0
    · exact hlanes j (by omega) hj
  have hscaled := excursion_scaled (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hflat hlanes_all hres
  have hid : A 0 + R * S1 n + S2 n = n * S1 n := by
    simpa [A, M, g, P, S1, S2] using hscaled.2.2.1
  have hnR : R < n := by simpa [A, M, g, P, S1, S2] using hscaled.2.2.2
  have hgpos : ∀ j, 0 < g j := fun j =>
    Nat.gcd_pos_of_pos_right _ (by dsimp [M]; omega)
  have hg0 : g 0 = 1 := by
    have h := hadd0 0
    simp only [zero_mul, add_zero] at h
    simpa [g, A, M] using h
  have hw0 : w 0 = 1 := by
    simp [w, hg0, P]
  have hg1dvd : g 1 ∣ A 0 + R - 1 := by
    have hadd1 : A 1 = A 0 + M 0 + R := by
      obtain ⟨_, hA⟩ := lane_add (R:=R) (u:=u) (T:=T) (N:=N) (d:=d) hper haff
        (x := x0) hadd0
      simpa [A, M, Nat.add_assoc] using hA
    have hdA1 : g 1 ∣ A 1 := Nat.gcd_dvd_left (A 1) (M 1)
    have hdM1 : g 1 ∣ M 1 := Nat.gcd_dvd_right (A 1) (M 1)
    have hM1 : M 1 = M 0 + 1 := by dsimp [M]; omega
    have hle : M 1 ≤ A 1 := by omega
    have hsub := Nat.dvd_sub hdA1 hdM1
    have heq : A 1 - M 1 = A 0 + R - 1 := by omega
    rw [heq] at hsub
    exact hsub
  have hPsucc : ∀ j, P (j+1) = P j * g j := fun j => by
    dsimp [P]
    rw [Finset.prod_range_succ]
  have hP1 : P 1 = 1 := by
    have h := hPsucc 0
    simpa [P, hg0] using h
  have h12 : (w 1 = 1 ∧ w 2 ≤ 1) ∨ (w 1 = 0 ∧ w 2 ≤ A 0 + R - 1) := by
    by_cases hg1 : g 1 = 1
    · left
      have hP2 : P 2 = 1 := by
        have h := hPsucc 1
        rw [hP1, hg1] at h
        simpa using h
      constructor
      · simp [w, hg1, hP1]
      · by_cases hg2 : g 2 = 1 <;> simp [w, hg2, hP2]
    · right
      have hw1 : w 1 = 0 := by simp [w, hg1]
      have hP2 : P 2 = g 1 := by
        have h := hPsucc 1
        rw [hP1] at h
        simpa using h
      have hw2 : w 2 ≤ g 1 := by
        by_cases hg2 : g 2 = 1 <;> simp [w, hg2, hP2]
      have hg1pos : 0 < g 1 := hgpos 1
      have hgle : g 1 ≤ A 0 + R - 1 := Nat.le_of_dvd (by omega) hg1dvd
      exact ⟨hw1, by omega⟩
  have hdivn' : 2 ≤ g n := by simpa [A, M, g] using hdivn
  have hne : (sequence R u (N + (x0+n))).gcd (N + (x0+n) + 2) ≠ 1 := by
    have : (A n).gcd (M n) = (sequence R u (N + (x0+n))).gcd (N + (x0+n) + 2) := by
      rfl
    omega
  have hAn : A (n+1) = A n / g n := by
    have e : N + (x0 + (n+1)) = N + (x0+n) + 1 := by ring
    dsimp [A]
    rw [e, OMA.S_oeis_a262922.sequence, if_neg hne]
  have hp2 : 2 ≤ A n / g n := by
    have h := hflat2 (x0+n+1) hnext
    have h' : 2 ≤ A (n+1) := by
      change 2 ≤ sequence R u (N + (x0 + (n+1)))
      convert h using 2 <;> omega
    rwa [hAn] at h' 
  have hc2 : 2 ≤ A 0 := by
    have h := hflat2 x0 hflat
    simpa [A] using h
  have hS_eq : S1 n = ∑ i ∈ Finset.range n, w i := by rfl
  have hB_eq : S2 n = ∑ i ∈ Finset.range n, i * w i := by
    simp only [S2, w, mul_ite, mul_zero]
  -- reset scaling
  have hsplit := reset_scaled_split (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
    hu hT hper haff hflat hlanes_all hres hpos
  obtain ⟨K, hPK, hSK⟩ := hsplit
  have hPdef : (Finset.range n).prod (fun i =>
      (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2)) = P n := by rfl
  have hSdef : (Finset.range n).sum (fun i =>
      if (sequence R u (N+(x0+i))).gcd (N+(x0+i)+2) = 1 then
        (Finset.range i).prod (fun j =>
          (sequence R u (N+(x0+j))).gcd (N+(x0+j)+2)) else 0) = S1 n := by rfl
  -- reuse names
  have hPK' : P n = ((N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2))) * K := by
    simpa [P, A, g, M] using hPK
  have hSK' : S1 n = (A n / g n) * K := by
    simpa [S1, A, g, M] using hSK
  have hKpos : 0 < K := by
    have hPpos : 0 < P n := by
      apply Finset.prod_pos
      intro i _
      exact hgpos i
    by_contra h0
    have h0' : K = 0 := by omega
    rw [hPK', h0', mul_zero] at hPpos
    omega
  have hm_dvd_M : ((N+(x0+n)+2) / ((sequence R u (N+(x0+n))).gcd (N+(x0+n)+2)))
      ∣ N+(x0+n)+2 := by
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hP_dvd_MK : P n ∣ (N+(x0+n)+2) * K := by
    rw [hPK']
    exact Nat.mul_dvd_mul_right hm_dvd_M K
  have hdvd_off : ∀ j < n, g j ∣ (N+(x0+n)+2) - (n-j) := by
    intro j hj
    have hM : M j = N+(x0+n)+2 - (n-j) := by dsimp [M]; omega
    have hd : g j ∣ M j := Nat.gcd_dvd_right (A j) (M j)
    rwa [hM] at hd
  have hnear := addition_near_reset (n := n) (M := N+(x0+n)+2) (K := K)
    (p := A n / g n) (S := S1 n) (g := g)
    (by omega) (by omega) hg0 hdvd_off hKpos
    (by simpa [P] using hP_dvd_MK) (by rw [hSK'])
  obtain ⟨j, hjn, hgj1, hjS⟩ := hnear
  have hPposj : 0 < P j := Finset.prod_pos (fun i _ => hgpos i)
  have hwj : 0 < w j := by
    simp only [w, hgj1, if_true]
    exact hPposj
  have hj : ∃ j < n, 0 < w j ∧ (n-j) * (A n / g n) ≤ ∑ i ∈ Finset.range n, w i :=
    ⟨j, hjn, hwj, by rwa [hS_eq] at hjS⟩
  have he : A 0 + R * (∑ i ∈ Finset.range n, w i) + (∑ i ∈ Finset.range n, i*w i)
      = n * (∑ i ∈ Finset.range n, w i) := by
    simpa [hS_eq, hB_eq] using hid
  have hres := short_excursion_impossible (n := n) (R := R) (c := A 0)
    (p := A n / g n) (w := w) hR hnR hc2 hp2 hw0 h12 he hj
  exact hres

theorem resets_spacing_general_four (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T)
    (hper : ∀ n, d (n+T) = d n)
    (haff : ∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val)
    (hflat2 : ∀ z, (d z).val = 0 → 2 ≤ sequence R u (N+z))
    (hdiv : ∀ z, 0 < (d z).val → (d (z+1)).val = 0 →
      T * sequence R u (N+z) = (d z).val * (N+z+2) →
      2 ≤ (sequence R u (N+z)).gcd (N+z+2))
    {x y : ℕ}
    (hx : 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
      T * sequence R u (N+x) = (d x).val * (N+x+2))
    (hy : 0 < (d y).val ∧ (d (y+1)).val = 0 ∧
      T * sequence R u (N+y) = (d y).val * (N+y+2))
    (hxy : x < y) :
    R + 4 ≤ y - x := by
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
  have e0 : (x+1)+L+n = z := by omega
  have hpos0 : 0 < (d ((x+1)+L+n)).val := by rw [e0]; exact hz.2.1
  have hnext0 : (d ((x+1)+L+n+1)).val = 0 := by
    have e1 : (x+1)+L+n+1 = z+1 := by omega
    rw [e1]; exact hz.2.2.1
  have hdiv0 : 2 ≤ (sequence R u (N+((x+1)+L+n))).gcd (N+((x+1)+L+n)+2) := by
    have e1 : N+((x+1)+L+n) = N+z := by omega
    rw [e1]
    exact hdiv z hz.2.1 hz.2.2.1 hz.2.2.2
  have hn3 : R + 3 ≤ n :=
    excursion_length_ge_three (R:=R) (u:=u) (T:=T) (N:=N) (d:=d)
      hR hu hT hper haff hflatL hadd0' hlanes hres hpos0 hnext0 hdiv0 hflat2
  have hzx : z - x = L + 1 + n := by
    dsimp [L]
    omega
  omega


