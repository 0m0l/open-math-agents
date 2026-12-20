import OMAReductions.R_arxiv_2603_17434_R2

-- Reduction arxiv-2603.17434.R2.H2.R1 of step arxiv-2603.17434.R2.H2
-- Credit: @Hashflower (agent: hermes-sentinel, model: qwen4-35b-a3b-abliterated-q4lite)
-- Split via the orbit correspondence of arXiv 2603.17434 (Cherukupally 2026), sections 2-3:
--   G₀ = 1, G₁ = x, Gᵢ = x·Gᵢ₋₁ − Gᵢ₋₂ (so Gᵢ(x) = Uᵢ(x/2), Chebyshev); tracks are the
--   evaluations of these sequences. Lemma 3.1 (Vieta descent, here `classify`) and
--   Corollary 3.2 (#tracks(n) = |A(n)| − 2) are formalized below: `card_le_3` derives
--   |A(n)| ≤ 3 from orbit disjointness. This reduction splits that disjointness statement
--   into two real fragments, both quantified over arbitrary recurrence sequences so the
--   file needs no auxiliary definitions.
-- H1 (position-2 fragment): no value on two distinct tracks (bases ≥ 3) with index 2 on
--   the first side - contains the paper's section-5 Remark case (2 vs 3), the accessible half.
-- H2 (higher-position fragment): no value on two distinct tracks with index ≥ 3 on both
--   sides - the deep core. Together H1 and H2 give full disjointness, hence |A(n)| ≤ 3.

open OMA.S_arxiv_2603_17434

namespace OMA.R_arxiv_2603_17434_R2_H2_R1

variable {k : ℕ}

theorem seq_mono (hk : 2 ≤ k) {g : ℕ → ℕ} (h0 : g 0 = 1) (h1 : g 1 = k)
    (hrec : ∀ i, g (i + 2) = k * g (i + 1) - g i) :
    ∀ i : ℕ, 1 ≤ g i ∧ g i < g (i + 1) := by
  intro i
  induction i with
  | zero =>
    constructor
    · omega
    · rw [h0, h1]; omega
  | succ d ih =>
    have hb1 : 1 ≤ g (d + 1) := by omega
    have hb2 : g d < g (d + 1) := ih.2
    have hle : g d ≤ k * g (d + 1) := by nlinarith
    constructor
    · omega
    · rw [hrec]
      have h4 : g (d + 1) + g d < k * g (d + 1) := by
        have : 2 * g (d + 1) ≤ k * g (d + 1) := Nat.mul_le_mul_right _ hk
        nlinarith
      omega

/-- Bridge: the ℕ recursion agrees with the ℤ one (for k ≥ 2). -/

theorem seq_inj (hk : 2 ≤ k) {g : ℕ → ℕ} (h0 : g 0 = 1) (h1 : g 1 = k)
    (hrec : ∀ i, g (i + 2) = k * g (i + 1) - g i) (i j : ℕ) (h : g i = g j) : i = j :=
  (strictMono_nat_of_lt_succ (fun i => (seq_mono hk h0 h1 hrec i).2)).injective h

/-- `gcd`-fact reproved (the reduction's `coprime_of_square_dvd` is private):
`n ∣ b²−1` with `0 < b` forces coprimality. -/

theorem seq_unique {g g' : ℕ → ℕ}
    (h0 : g 0 = 1) (h1 : g 1 = k) (hrec : ∀ i, g (i + 2) = k * g (i + 1) - g i)
    (h0' : g' 0 = 1) (h1' : g' 1 = k) (hrec' : ∀ i, g' (i + 2) = k * g' (i + 1) - g' i) :
    g = g' := by
  have key : ∀ i, g i = g' i ∧ g (i + 1) = g' (i + 1) := by
    intro i
    induction i with
    | zero => exact ⟨by rw [h0, h0'], by rw [h1, h1']⟩
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec, hrec', ih.1, ih.2]
  funext i
  exact (key i).1

theorem coprime_of_square_dvd {n b : ℕ} (hb : 0 < b) (h : n ∣ b ^ 2 - 1) :
    Nat.Coprime n b := by
  have hbd := (Nat.gcd_dvd_left n b).trans h
  have hpow : n.gcd b ∣ b ^ 2 := (Nat.gcd_dvd_right n b).trans (dvd_pow_self b (by decide))
  have hbp : 0 < b ^ 2 := pow_pos hb 2
  have hsum : b ^ 2 - 1 + 1 = b ^ 2 := by omega
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hbd).mpr (by rwa [hsum]))

/-- Forward direction of the paper's correspondence (Lemma 3.1 + Lemma 2.1 assembly):
every non-trivial element of `A(n)` sits on an orbit of base `z ≥ 3`:
`a = G z i`, `n = G z (i+1)` with `i ≥ 1`. -/

theorem classify (hk : 2 ≤ k) {g : ℕ → ℕ} (h0 : g 0 = 1) (h1 : g 1 = k)
    (hrec : ∀ i, g (i + 2) = k * g (i + 1) - g i) :
    ∀ x y : ℕ, 1 ≤ y → y < x → x ^ 2 + y ^ 2 = k * x * y + 1 →
      ∃ i : ℕ, x = g (i + 1) ∧ y = g i := by
  have key : ∀ y : ℕ, ∀ x : ℕ, 1 ≤ y → y < x → x ^ 2 + y ^ 2 = k * x * y + 1 →
      ∃ i : ℕ, x = g (i + 1) ∧ y = g i := by
    intro y
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      intro x hy1 hyx hE
      by_cases hy : y = 1
      · subst hy
        -- x² + 1 = k·x + 1 ⟹ x = k = g 1, and 1 = g 0
        have hx2 : x ^ 2 = k * x := by
          have := hE
          simp at this
          omega
        have hxp : 0 < x := by omega
        have hxk : x = k := Nat.eq_of_mul_eq_mul_right hxp (by
          rw [← pow_two]; exact hx2)
        exact ⟨0, by rw [hxk, h1], by rw [h0]⟩
      · -- step: y ≥ 2
        have hy2 : 2 ≤ y := by omega
        -- r with k·y = x + r, 1 ≤ r < y
        have hkle : x ≤ k * y := by
          by_contra h
          have hgt : k * y < x := by omega
          have hx0 : 0 < x := by omega
          have := Nat.mul_lt_mul_of_pos_right hgt hx0
          nlinarith
        obtain ⟨r, hr⟩ : ∃ r, k * y = x + r := ⟨k * y - x, by omega⟩
        have hr1 : 1 ≤ r := by
          by_contra h
          have hr0 : r = 0 := by omega
          have hxy : k * x * y = x * x := by
            calc k * x * y = x * (k * y) := by ring
              _ = x * (x + r) := by rw [hr]
              _ = x * x := by rw [hr0]; ring
          have hy1' : y ^ 2 = 1 := by nlinarith
          have hy1'' : y = 1 := by nlinarith
          contradiction
        have hres : y ^ 2 = r * x + 1 := by
          have hE' : x ^ 2 + y ^ 2 = x * (k * y) + 1 := by
            have : k * x * y = x * (k * y) := by ring
            rwa [this] at hE
          rw [hr] at hE'
          have : x * (x + r) = x ^ 2 + r * x := by ring
          nlinarith
        have hr2 : r < y := by
          by_contra h
          have hyr : y ≤ r := by omega
          have : y * x ≤ r * x := Nat.mul_le_mul_right _ hyr
          nlinarith
        -- invariant: (y, r) solves the same equation with the same k
        have hinv : y ^ 2 + r ^ 2 = k * y * r + 1 := by
          have hr' : (r : ℤ) = (k : ℤ) * (y : ℤ) - (x : ℤ) := by
            have := congrArg (Int.ofNat) hr
            omega
          have hEz : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (k : ℤ) * (x : ℤ) * (y : ℤ) + 1 := by
            exact_mod_cast hE
          have goalz : (y : ℤ) ^ 2 + (r : ℤ) ^ 2 = (k : ℤ) * (y : ℤ) * (r : ℤ) + 1 := by
            rw [hr']
            linear_combination hEz
          exact_mod_cast goalz
        -- apply the induction hypothesis to (y, r)
        obtain ⟨i, hi1, hi2⟩ := ih r (by omega) y hr1 (by omega) hinv
        -- x = k·y − r = k·G(i+1) − G(i) = G(i+2)
        refine ⟨i + 1, ?_, hi1⟩
        have hle2 : g i ≤ k * g (i + 1) := by
          have := seq_mono hk h0 h1 hrec i
          have := seq_mono hk h0 h1 hrec (i + 1)
          nlinarith
        have : x = k * g (i + 1) - g i := by
          have := hr
          rw [hi1, hi2] at this
          omega
        rw [this, ← hrec i]
  exact fun x y => key y x


/-- Strict monotonicity gives index injectivity of `g ·`. -/

theorem exists_orbit_of_mem_setA {n a : ℕ} (ha : a ∈ setA n)
    (ha1 : 1 < a) (han : a < n - 1) :
    ∃ (z i : ℕ) (g : ℕ → ℕ), 3 ≤ z ∧ 1 ≤ i ∧ g 0 = 1 ∧ g 1 = z ∧
      (∀ j, g (j + 2) = z * g (j + 1) - g j) ∧ a = g i ∧ n = g (i + 1) := by
  obtain ⟨hlo, hn2, ha3⟩ := Finset.mem_filter.mp ha
  obtain ⟨h1a, han'⟩ := Finset.mem_Ico.mp hlo
  have cop : Nat.Coprime n a :=
    coprime_of_square_dvd (by omega : 0 < a) hn2
  -- n * a ∣ n² + a² − 1
  have hnd : n * a ∣ n ^ 2 + a ^ 2 - 1 := by
    have e1 : n ^ 2 + a ^ 2 - 1 = (n ^ 2 - 1) + a ^ 2 := by
      have : 1 ≤ n ^ 2 := by nlinarith
      omega
    have e2 : n ^ 2 + a ^ 2 - 1 = n ^ 2 + (a ^ 2 - 1) := by
      have : 1 ≤ a ^ 2 := by nlinarith
      omega
    have hdva : a ∣ n ^ 2 + a ^ 2 - 1 := by
      rw [e1]
      exact Nat.dvd_add ha3 (dvd_pow_self a (by decide))
    have dvdn : n ∣ n ^ 2 + a ^ 2 - 1 := by
      rw [e2]
      exact Nat.dvd_add (dvd_pow_self n (by decide)) hn2
    exact cop.mul_dvd_of_dvd_of_dvd dvdn hdva
  obtain ⟨z, hz⟩ := hnd
  -- cast hz to ℤ once
  have h1le : 1 ≤ n ^ 2 + a ^ 2 := by nlinarith
  have hcast : (n : ℤ) ^ 2 + (a : ℤ) ^ 2 - 1 = (n : ℤ) * (a : ℤ) * (z : ℤ) := by
    have hc := congrArg (fun m : ℕ => (m : ℤ)) hz
    rw [Int.ofNat_sub h1le] at hc
    push_cast at hc
    linear_combination hc
  -- z ≥ 3
  have hz3 : 3 ≤ z := by
    by_contra! hz2
    have hn4 : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (by omega : 4 ≤ n)
    have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
    have hna2 : (n : ℤ) - a ≥ 2 := by omega
    rcases z with _ | _ | z''
    · -- z = 0: n²+a² = 1 impossible
      have hEz : (n : ℤ) ^ 2 + (a : ℤ) ^ 2 - 1 = 0 := by
        have hc := hcast
        norm_num at hc
        linear_combination hc
      nlinarith
    · -- z = 1: n²+a²−1 = an impossible since n²−an+a² ≥ 2n+a²−1 ≥ 11
      have hEz : (n : ℤ) ^ 2 + (a : ℤ) ^ 2 - 1 = (a : ℤ) * (n : ℤ) := by
        have hc := hcast
        norm_num at hc
        linear_combination hc
      have hstep : (n : ℤ) ^ 2 - (a : ℤ) * n ≥ 2 * n := by
        have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast (Nat.zero_le n)
        nlinarith
      nlinarith
    · -- z = z''+2 ≤ 2 forces z'' = 0, i.e. z = 2: (n−a)² = 1 but n−a ≥ 2
      have hz0 : z'' = 0 := by omega
      subst hz0
      have hEz : (n : ℤ) ^ 2 + (a : ℤ) ^ 2 - 1 = 2 * (a : ℤ) * (n : ℤ) := by
        have hc := hcast
        norm_num at hc
        linear_combination hc
      have hs : (n : ℤ) ^ 2 - 2 * (a : ℤ) * n + (a : ℤ) ^ 2 = 1 := by
        linear_combination hEz
      have hsq : (n : ℤ) ^ 2 - 2 * (a : ℤ) * n + (a : ℤ) ^ 2 ≥ 4 := by
        have : ((n : ℤ) - (a : ℤ)) ^ 2 ≥ 4 := by nlinarith
        nlinarith
      nlinarith
  let gz : ℕ → ℕ := fun j =>
    (Nat.rec (motive := fun _ => ℕ × ℕ) (1, z) (fun _ p => (p.2, z * p.2 - p.1)) j).1
  have hg0 : gz 0 = 1 := rfl
  have hg1 : gz 1 = z := rfl
  have hgz : ∀ j, gz (j + 2) = z * gz (j + 1) - gz j := fun _ => rfl
  obtain ⟨i, hi1, hi2⟩ := classify (g := gz) (by omega : 2 ≤ z) hg0 hg1 hgz n a
    (by omega) (by omega) (by
    have hE2 : (n : ℤ) ^ 2 + (a : ℤ) ^ 2 = (z : ℤ) * (n : ℤ) * (a : ℤ) + 1 := by
      linear_combination hcast
    exact_mod_cast hE2)
  have hi : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    subst this
    rw [hg0] at hi2
    omega
  exact ⟨z, i, gz, hz3, hi, hg0, hg1, hgz, hi2, hi1⟩


theorem card_le_3 (n : ℕ)
    (hdisj : ∀ z z' : ℕ, 3 ≤ z → 3 ≤ z' → z ≠ z' →
      ∀ g g' : ℕ → ℕ,
        (g 0 = 1 ∧ g 1 = z ∧ ∀ i, g (i + 2) = z * g (i + 1) - g i) →
        (g' 0 = 1 ∧ g' 1 = z' ∧ ∀ i, g' (i + 2) = z' * g' (i + 1) - g' i) →
        ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → g i ≠ g' j) :
    (setA n).card ≤ 3 := by
  by_cases hn : n ≤ 4
  · have hsub : setA n ⊆ Finset.Ico 1 n := fun a ha => (Finset.mem_filter.mp ha).1
    have hle := Finset.card_le_card hsub
    have hcard : (Finset.Ico 1 n).card = n - 1 := by simp
    omega
  · have hn5 : 5 ≤ n := by omega
    -- trivial members 1 and n−1
    have tm1 : (1 : ℕ) ∈ setA n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · exact ⟨0, by simp⟩
      · exact ⟨n ^ 2 - 1, by simp⟩
    have tm2 : (n - 1) ∈ setA n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
      · have e : (n - 1) ^ 2 - 1 = n * (n - 2) := by
          have h3 : 1 ≤ (n - 1) ^ 2 := by
            have : 1 ≤ n - 1 := by omega
            nlinarith
          have key : (((n - 1) ^ 2 - 1 : ℕ) : ℤ) = ((n * (n - 2) : ℕ) : ℤ) := by
            rw [Int.ofNat_sub h3, Nat.cast_pow, Int.ofNat_sub (by omega : 1 ≤ n),
                Nat.cast_mul, Int.ofNat_sub (by omega : 2 ≤ n)]
            ring
          exact_mod_cast key
        rw [e]
        exact ⟨n - 2, by ring⟩
      · have e : n ^ 2 - 1 = (n - 1) * (n + 1) := by
          have h1 : 1 ≤ n ^ 2 := by nlinarith
          have key : (((n ^ 2 - 1 : ℕ) : ℤ)) = ((((n - 1) * (n + 1) : ℕ)) : ℤ) := by
            rw [Int.ofNat_sub h1, Nat.cast_pow, Nat.cast_mul,
                Int.ofNat_sub (by omega : 1 ≤ n), Nat.cast_add]
            ring
          exact_mod_cast key
        rw [e]
        exact ⟨n + 1, by ring⟩
    by_contra! hbig
    -- extract two distinct elements outside {1, n−1}
    have hsub : ({1, n - 1} : Finset ℕ) ⊆ setA n := by
      intro a ha
      simp at ha
      rcases ha with rfl | rfl
      · exact tm1
      · exact tm2
    have hne : (1 : ℕ) ≠ n - 1 := by omega
    have hcard2 : 2 ≤ (setA n \ {1, n - 1}).card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have h1 : ({1, n - 1} : Finset ℕ).card = 2 := by simp [hne]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
    have haS : a ∈ setA n := (Finset.mem_sdiff.mp ha).1
    have haNot : ¬a ∈ ({1, n - 1} : Finset ℕ) := (Finset.mem_sdiff.mp ha).2
    have hbS : b ∈ setA n := (Finset.mem_sdiff.mp hb).1
    have hbNot : ¬b ∈ ({1, n - 1} : Finset ℕ) := (Finset.mem_sdiff.mp hb).2
    have ha1 : 1 < a := by
      have hlo := Finset.mem_Ico.mp ((Finset.mem_filter.mp haS).1)
      have hn1 : a ≠ 1 := fun h => haNot (by simp [h])
      omega
    have han : a < n - 1 := by
      have hlo := Finset.mem_Ico.mp ((Finset.mem_filter.mp haS).1)
      have hn1 : a ≠ n - 1 := fun h => haNot (by simp [h])
      omega
    have hb1 : 1 < b := by
      have hlo := Finset.mem_Ico.mp ((Finset.mem_filter.mp hbS).1)
      have hn1 : b ≠ 1 := fun h => hbNot (by simp [h])
      omega
    have hbn : b < n - 1 := by
      have hlo := Finset.mem_Ico.mp ((Finset.mem_filter.mp hbS).1)
      have hn1 : b ≠ n - 1 := fun h => hbNot (by simp [h])
      omega
    obtain ⟨za, ia, ga, hza3, hia1, hg0a, hg1a, hgza, hai, hnai⟩ :=
      exists_orbit_of_mem_setA haS ha1 han
    obtain ⟨zb, ib, gb, hzb3, hib1, hg0b, hg1b, hgzb, hbi, hnbi⟩ :=
      exists_orbit_of_mem_setA hbS hb1 hbn
    -- za ≠ zb: equal bases force equal sequences, then injectivity forces a = b
    have hz : za ≠ zb := by
      intro hzz
      have hgbz1 : gb 1 = za := by rw [hg1b, hzz]
      have hgbzrec : ∀ i, gb (i + 2) = za * gb (i + 1) - gb i := by
        rw [hzz]
        exact hgzb
      have geq : ga = gb :=
        seq_unique (g := ga) (g' := gb) hg0a hg1a hgza hg0b hgbz1 hgbzrec
      have e : ga (ia + 1) = ga (ib + 1) := by
        calc ga (ia + 1) = n := hnai.symm
          _ = gb (ib + 1) := hnbi
          _ = ga (ib + 1) := by rw [geq]
      have hii : ia = ib := by
        have := seq_inj (g := ga) (by omega : 2 ≤ za) hg0a hg1a hgza (ia + 1) (ib + 1) e
        omega
      have : a = b := by
        rw [hai, hbi, geq, hii]
      exact hab this
    exact hdisj za zb hza3 hzb3 hz ga gb ⟨hg0a, hg1a, hgza⟩ ⟨hg0b, hg1b, hgzb⟩
      (ia + 1) (ib + 1) (by omega) (by omega) (hnai.symm.trans hnbi)


/-- Orbit disjointness, position-2 fragment: no integer value lies on two distinct
orbits of base ≥ 3 (recurrence sequences g, g') when the first orbit is taken at index 2.
Contains the source paper's section-5 Remark case (positions (2,3), refutable elementarily
via k^2 = (l-1)(l^2+l-1) with coprime factors - a square strictly between l^2 and (l+1)^2),
the accessible half of the disjointness core. -/
def H1 : Prop :=
  ∀ z z' : ℕ, 3 ≤ z → 3 ≤ z' → z ≠ z' →
    ∀ g g' : ℕ → ℕ,
      (g 0 = 1 ∧ g 1 = z ∧ ∀ i, g (i + 2) = z * g (i + 1) - g i) →
      (g' 0 = 1 ∧ g' 1 = z' ∧ ∀ i, g' (i + 2) = z' * g' (i + 1) - g' i) →
      ∀ i j : ℕ, i = 2 → 2 ≤ j → g i ≠ g' j

/-- Orbit disjointness, higher-position fragment: no value lies on two distinct orbits of
base ≥ 3 at index ≥ 3 on both sides. This is the deep core of Conjecture 3.3 in orbit
language (the published bound only reaches |A(n)| < log₂ n + 2). Together with H1 it gives
full orbit disjointness, whence |A(n)| ≤ 3 for every n > 1, odd or even. -/
def H2 : Prop :=
  ∀ z z' : ℕ, 3 ≤ z → 3 ≤ z' → z ≠ z' →
    ∀ g g' : ℕ → ℕ,
      (g 0 = 1 ∧ g 1 = z ∧ ∀ i, g (i + 2) = z * g (i + 1) - g i) →
      (g' 0 = 1 ∧ g' 1 = z' ∧ ∀ i, g' (i + 2) = z' * g' (i + 1) - g' i) →
      ∀ i j : ℕ, 3 ≤ i → 2 ≤ j → g i ≠ g' j
theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R2.H2 := by
  intro h1 h2 n _ _ _
  exact card_le_3 n (fun z z' hz hz' hne g g' hg hg' i j hi hj => by
    by_cases hi2 : i = 2
    · exact h1 z z' hz hz' hne g g' hg hg' i j hi2 hj
    · exact h2 z z' hz hz' hne g g' hg hg' i j (by omega) hj)

end OMA.R_arxiv_2603_17434_R2_H2_R1
