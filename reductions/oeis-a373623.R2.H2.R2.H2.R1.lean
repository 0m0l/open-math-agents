import OMAReductions.R_oeis_a373623_R2_H2_R2

/-!
# The large-prime exception in A373623

Following @Qianfanshuihe's argument in root board note 2590394, separate
the two size estimates from the greedy history argument. The latter needs
only integer cutoffs. A large prime at the head cannot have any multiple
above the cutoff in its history, since a second large prime cannot divide
such an entry and the head itself is fresh.
-/

namespace OMA.R_oeis_a373623_R2_H2_R2_H2_R1

open OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

/-- A prefix omitting an even number has all its values on that scale. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ k e : ℕ, 4 ≤ e → Even e → e ∉ terms k →
    ∀ y ∈ terms k, y ≤ C * e

/-- In a bounded prefix missing e, small odd primes have an unused odd
multiple at most e + O(e / log e), uniformly in the prime. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ k e : ℕ, 4 ≤ e → Even e → e ∉ terms k →
    (∀ y ∈ terms k, y ≤ C * e) →
    ∃ Y : ℕ, e ≤ Y ∧
      (Y : ℝ) * Real.log e ≤ (e : ℝ) * Real.log e + D * (e : ℝ) ∧
      ∀ p : ℕ, p.Prime → Odd p → p ^ 2 ≤ C * e →
        ∃ w : ℕ, 0 < w ∧ Odd w ∧ p ∣ w ∧ w ∉ terms k ∧ w ≤ Y

lemma prefix_mono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  intro x hx
  rcases mem_terms.mp hx with rfl | rfl | ⟨n, hn, rfl⟩
  · exact mem_terms.mpr (.inl rfl)
  · exact mem_terms.mpr (.inr (.inl rfl))
  · exact past (hn.trans h)

lemma target_mem (i : ℕ) : target (terms i) ∈ terms i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [tstep]
    split
    · exact prefix_mono (Nat.le_succ i) ih
    · exact past (Nat.le_succ i)

lemma choose_le {j p w : ℕ} (hp : 1 < p) (ht : p ∣ target (terms j))
    (hw : 0 < w) (hd : p ∣ w) (hn : w ∉ terms j) :
    (terms (j+1)).headD 0 ≤ w :=
  (selected j).2 ⟨hw, hn, hp.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) (Nat.dvd_gcd hd ht))⟩

lemma prime_target_dvd {x t : ℕ} (ht : t.Prime) (hg : 1 < x.gcd t) : t ∣ x := by
  have e := (ht.dvd_iff_eq (ne_of_gt hg)).mp (Nat.gcd_dvd_right x t)
  exact e.symm ▸ Nat.gcd_dvd_left x t

variable {k e M Y : ℕ}

/-- Any choice above the cutoff must use a large prime target. This
applies both inside the prefix and just after appending e. -/
lemma large_target (ee : Even e) (ep : 0 < e) (ey : e ≤ Y)
    (small : ∀ p : ℕ, p.Prime → Odd p → p ^ 2 ≤ M →
      ∃ w : ℕ, 0 < w ∧ Odd w ∧ p ∣ w ∧ w ∉ terms k ∧ w ≤ Y)
    {j : ℕ} (bound : target (terms j) ≤ M)
    (two : e ∉ terms j ∨ Odd (target (terms j)))
    (olds : ∀ w : ℕ, Odd w → w ∉ terms k → w ∉ terms j)
    (large : Y < (terms (j+1)).headD 0) :
    (target (terms j)).Prime ∧ M < (target (terms j)) ^ 2 ∧
      target (terms j) ∣ (terms (j+1)).headD 0 := by
  have ht := (invariant j).2.1
  have big (p : ℕ) (hp : p.Prime) (hd : p ∣ target (terms j)) : M < p ^ 2 := by
    by_contra! hs
    by_cases h2 : p = 2
    · subst p
      have miss := two.resolve_right fun h => Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr hd)
      exact large.not_ge ((choose_le hp.one_lt hd ep (even_iff_two_dvd.mp ee) miss).trans ey)
    obtain ⟨w, hw, wo, wd, wn, wy⟩ := small p hp (hp.odd_of_ne_two h2) hs
    exact large.not_ge ((choose_le hp.one_lt hd hw wd (olds w wo wn)).trans wy)
  have prime : (target (terms j)).Prime := by
    by_contra h
    have hmin := big _ (Nat.minFac_prime (ne_of_gt ht)) (Nat.minFac_dvd _)
    exact hmin.not_ge ((Nat.minFac_sq_le_self (by omega) h).trans bound)
  exact ⟨prime, big _ prime (dvd_refl _), prime_target_dvd prime (selected j).1.2.2⟩

lemma head_fresh {j : ℕ} (hj : j < k) : (terms k).headD 0 ∉ terms j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact fun h => (selected n).1.2.1 (prefix_mono (show j ≤ n by omega) h)

/-- Two primes larger than the square root of the bound cannot both
divide the same positive entry unless they coincide. -/
lemma unique_large_factor {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (bp : M < p ^ 2) (bq : M < q ^ 2) (px : p ∣ x) (qx : q ∣ x)
    (hx : 0 < x) (bound : x ≤ M) : p = q := by
  by_contra h
  have dv := ((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd px qx
  have le := (Nat.le_of_dvd hx dv).trans bound
  rcases le_total p q with l | l
  · rw [sq] at bp
    exact bp.not_ge ((Nat.mul_le_mul_left p l).trans le)
  · rw [sq] at bq
    exact bq.not_ge ((Nat.mul_le_mul_right q l).trans le)

/-- All multiples in the history of a fresh large prime are small.
A larger entry would have to have that prime as its earlier target. -/
lemma history_bound (hy : 3 ≤ Y) (bound : ∀ y ∈ terms k, y ≤ M)
    (large : ∀ i < k, Y < (terms (i+1)).headD 0 →
      (target (terms i)).Prime ∧ M < (target (terms i)) ^ 2 ∧
      target (terms i) ∣ (terms (i+1)).headD 0)
    {u : ℕ} (head : (terms k).headD 0 = u) (hu : u.Prime) (big : M < u ^ 2)
    {y : ℕ} (hyold : y ∈ terms k) (hd : u ∣ y) : y ≤ Y := by
  by_contra! high
  have by' := bound y hyold
  rcases mem_terms.mp hyold with rfl | rfl | ⟨i, hi, rfl⟩
  · omega
  · omega
  cases i with
  | zero =>
    change Y < 3 at high
    omega
  | succ i =>
    have il : i < k := hi
    obtain ⟨pt, bt, td⟩ := large i il high
    have eu := unique_large_factor hu pt big bt hd td (selected i).1.1 by'
    exact head_fresh il (by rw [head, eu]; exact target_mem i)

/-- A prime beyond the seeds was itself selected using a previous
multiple, different from the prime. That multiple is at least twice it. -/
lemma previous_multiple {u : ℕ} (head : (terms k).headD 0 = u)
    (hu : u.Prime) (h3 : 3 < u) :
    ∃ y ∈ terms k, u ∣ y ∧ 2*u ≤ y := by
  cases k with
  | zero =>
    change 3 = u at head
    omega
  | succ j =>
    have hg := (selected j).1.2.2
    rw [head, Nat.gcd_comm] at hg
    have hd := prime_target_dvd hu hg
    have hm := target_mem j
    refine ⟨_, prefix_mono (Nat.le_succ j) hm, hd, ?_⟩
    by_contra! hlt
    have ne : target (terms j) ≠ 0 := ne_of_gt (lt_trans Nat.zero_lt_one (invariant j).2.1)
    have eq := Nat.eq_of_dvd_of_lt_two_mul ne hd hlt
    exact (selected j).1.2.1 (by rw [head, ← eq]; exact hm)

/-- The integer version of the dichotomy, independent of any logarithmic
estimate. In the exceptional case z is an even multiple of u, at least
4u, and the preceding odd multiple z-u already lies below the cutoff. -/
lemma cutoff {u z : ℕ} (head : (terms k).headD 0 = u)
    (start : (terms (k+1)).headD 0 = e) (succ : (terms (k+2)).headD 0 = z)
    (ou : Odd u) (ee : Even e) (ez : Even z)
    (he : 4 ≤ e) (em : 3*e ≤ M) (ey : e ≤ Y)
    (bound : ∀ y ∈ terms k, y ≤ M)
    (small : ∀ p : ℕ, p.Prime → Odd p → p ^ 2 ≤ M →
      ∃ w : ℕ, 0 < w ∧ Odd w ∧ p ∣ w ∧ w ∉ terms k ∧ w ≤ Y)
    (high : Y < z) :
    u.Prime ∧ M < u ^ 2 ∧ u ∣ z ∧ 4*u ≤ z ∧ z-u ∈ terms k ∧ z-u ≤ Y := by
  have missing : e ∉ terms k := start ▸ (selected k).1.2.1
  have flip : target (terms (k+1)) = u := by
    rw [tstep, start, head, Nat.even_iff.mp ee, Nat.odd_iff.mp ou, if_neg (by decide)]
  have odds (w : ℕ) (wo : Odd w) (wn : w ∉ terms k) : w ∉ terms (k+1) := by
    change w ∉ (terms (k+1)).headD 0 :: terms k
    rw [start, List.mem_cons]
    exact fun h => Nat.not_even_iff_odd.mpr wo ((h.resolve_right wn).symm ▸ ee)
  have bu : target (terms (k+1)) ≤ M := by
    rw [flip, ← head]
    exact bound _ (past le_rfl)
  have h := large_target ee (by omega) ey small bu (.inr (flip.symm ▸ ou)) odds
    (show Y < (terms (k+2)).headD 0 by rwa [succ])
  rw [flip, succ] at h
  obtain ⟨hu, big, uz⟩ := h
  have hist : ∀ y ∈ terms k, u ∣ y → y ≤ Y := by
    intro y hy dy
    refine history_bound (by omega) bound ?_ head hu big hy dy
    intro i hi hit
    have sub := prefix_mono hi.le
    exact large_target ee (by omega) ey small (bound _ (sub (target_mem i)))
      (.inl fun he' => missing (sub he')) (fun _ _ wn hw => wn (sub hw)) hit
  have h3 : 3 < u := by
    by_contra! hle
    have hs : u ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  obtain ⟨y, hy, dy, ly⟩ := previous_multiple head hu h3
  have double := ly.trans (hist y hy dy)
  have four : 4*u ≤ z := by
    obtain ⟨m, hm⟩ := uz
    have hm2 : 2 < m := by
      by_contra! hm2
      have := Nat.mul_le_mul_left u hm2
      omega
    have even := (Nat.even_mul.mp (show Even (u*m) by rwa [← hm])).resolve_left
      (Nat.not_even_iff_odd.mpr ou)
    have := Nat.even_iff.mp even
    rw [hm, mul_comm 4]
    exact Nat.mul_le_mul_left u (by omega)
  have dw := Nat.dvd_sub uz (dvd_refl u)
  have prev : z-u ∈ terms k := by
    by_contra wn
    have ow : Odd (z-u) := by
      have := Nat.odd_iff.mp ou
      have := Nat.even_iff.mp ez
      exact Nat.odd_iff.mpr (by omega)
    have ht : u ∣ target (terms (k+1)) := by rw [flip]
    have hz := choose_le hu.one_lt ht (show 0 < z-u by omega) dw (odds _ ow wn)
    rw [succ] at hz
    omega
  exact ⟨hu, big, uz, four, prev, hist _ prev dw⟩

theorem main : H1 → H2 → OMA.R_oeis_a373623_R2_H2_R2.H2 := by
  rintro ⟨C, hC⟩ h
  obtain ⟨D, hD, windows⟩ := h (C + 3)
  refine ⟨4*D, by positivity, ?_⟩
  intro k u e z logE ou ee ez
  have he : 4 ≤ e := by
    have ht : 2 < e := head_gt_two (k+1)
    have := Nat.even_iff.mp ee
    omega
  have miss : e ∉ terms k := (selected k).1.2.1
  have bound : ∀ y ∈ terms k, y ≤ (C+3)*e := fun y hy =>
    (hC k e he ee miss y hy).trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨Y, ey, size, small⟩ := windows k e he ee miss bound
  have hl : 0 ≤ logE := Real.log_nonneg (by exact_mod_cast (show 1 ≤ e by omega))
  change (Y : ℝ) * logE ≤ (e : ℝ) * logE + D * (e : ℝ) at size
  rcases le_or_gt z Y with low | high
  · left
    have hle : (z : ℝ) ≤ Y := by exact_mod_cast low
    have pos : 0 ≤ D * (e : ℝ) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hle hl, size, pos]
  have em : 3*e ≤ (C+3)*e := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hu, big, _, four, _, prev⟩ :=
    cutoff (k := k) (u := u) (z := z) rfl rfl rfl ou ee ez he em ey bound small high
  refine Or.inr ⟨hu, by omega, ?_⟩
  have hn : 3*z ≤ 4*Y := by omega
  have hr : 3*(z : ℝ) ≤ 4*(Y : ℝ) := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right hr hl, size]

end OMA.R_oeis_a373623_R2_H2_R2_H2_R1

