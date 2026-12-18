import FormalConjectures.ErdosProblems.«873»

-- Reduction Erdos873.erdos_873.R2 of Erdős Problem 873
-- Credit: @MBimrose; the reduction it formalises and the `h,s,M` map are due to
-- @jgabel27's desk note of 2026-11-30 (see the docstring below)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# R2 for Erdős Problem 873: uniform short-interval divisor clustering ⇒ #873

This is a **new Lean formalization of a known non-lossless reduction** of
`Erdos873.erdos_873` (the open Erdős–Szemerédi lcm-window exponent conjecture).
The reduction strategy and the `h,s,M` transformation are due to **@jgabel27's
2026-11-30 desk note**, as is the span/residue-class/geometric packing argument; the
contribution here is the Lean formalization of those arguments (they were not
formalised before), not a new mathematical argument.

* `H1` is the *packing bridge*: a uniform bound on the number of divisors of an integer
  `L` in a short relative interval `[u, u + u/R]` (uniform once `R^d ≥ L`) implies, for
  every `ε > 0`, the dyadic window-count bounds `< (2^m)^ε`.
* `H2` is that *uniform relative divisor clustering* hypothesis itself: it is the
  general-`u`, relative-window form of the divisor clustering of Erdős Problem #886
  (Ruzsa's conjecture, <https://www.erdosproblems.com/886>: the number of divisors of
  `n` in `(n^{1/2}, n^{1/2} + n^{1/2-ε})` is `O_ε(1)`).  **Honest calibration:** `H2`
  is *not literally* #886.  Its windows are *shorter* than #886's (relative length
  `1/R ≤ L^{-1/d}` uniformly in `u`, whereas #886 sits at height `n^{1/2}`), and the
  standard `h,s,M` reduction (recorded in @jgabel27's 2026-11-30 desk note; not formalised
  before this file) is what
  turns a cluster of divisors of `L` in `[u, u+u/R]` with `R^d ≥ L` into a #886-type
  window for `M = L h s`.  So `H2` is *implied by* #886, and open.  It is *not* the
  target in disguise (it mentions no sequence `a`, no `F`, no `ε`), and `H1` (the
  implication actually used) is not bookkeeping — it is the span/geometric-counting
  argument sketched in that desk note, formalised here.  The reduction is therefore
  non-lossless: `H1 ∧ H2 ⇒ target`, but no converse is claimed.
  (Uniformity in `L` at FIXED `R` would be false, e.g. for `L = lcm(1..N)`, `R = 2`,
  `u = N`, the number of divisors of `L` in `[N, 3N/2]` is `7, 15, 38, 82, 124` for
  `N = 20, 40, 100, 200, 300`; hence the explicit side condition `L ≤ R^d`.)

* `main` composes the packing bridge with the quantifier/`k`-boosting bridge to the
  root target.  That last mile, `BridgeHyp → Erdos873.erdos_873`, is the statement of
  the merged step `Erdos873.erdos_873.R1.H1` (`proofs/Erdos873.erdos_873.R1.H1.lean`,
  credit **@Oceanswave**).  Merged proofs are not importable Lean modules, so it is
  *re-proved here from scratch* (namespace `E873Bridge`, `E873Bridge.main`) with its
  own argument (dyadic rounding + small-`X` boosting), not copied from that file.
-/

namespace OMA.R_Erdos873_erdos_873_R2

open Filter
open scoped Classical

/-- **H1 — the packing bridge.**  Assume: for every `d ≥ 1` there is `C` such that every
`L` has at most `C` divisors in any interval `[u, u + u/R]` with `0 < u ≤ L` and
`R^d ≥ L` (uniform relative divisor clustering, the form supplied by a #886-type bound).
Then for every strictly increasing positive sequence `a` and every `d ≥ 1` there is `k`
with the dyadic window count eventually below `(2^m)^{1/d}`. -/
def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
      (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C) →
    ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
      ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
        (((Finset.range (2 ^ m)).filter (fun i =>
          (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
            ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))

/-- **H2 — uniform relative divisor clustering** (Erdős #886 / Letendre Conj. 1 in the
general-`u` relative-window form; OPEN).  For every `d ≥ 1` there is `C` such that every
`L` has at most `C` divisors in any interval `[u, u + u/R]` with `0 < u ≤ L` and
`R^d ≥ L`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C



/-! ## The packing bridge and the last mile, both proved in this file

`H1` (uniform relative divisor clustering ⇒ dyadic window counts) is proved below by
`bridge_core` (span lemma + residue-class decomposition + geometric counting + explicit
arithmetic), and the quantifier bridge `BridgeHyp → target` — the statement of the merged step
`R1.H1` (credit @Oceanswave), which cannot be imported because merged proofs are not Lean
modules — is re-proved here from scratch (namespace `E873Bridge`).  So the only unproved
hypothesis left is `H2`, the general-`u` relative form of the *published, open* divisor
clustering of Erdős #886 / Letendre Conj. 1. -/

namespace E873H1

open Filter
open scoped Classical

/- ## 1. The span lemma (after @jgabel27's 2026-11-30 desk note; earlier team draft
`Span.span_of_cluster`) -/

theorem span_of_cluster {a : ℕ → ℕ} {e C : ℕ}
    (hC : ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ e → 2 ≤ R →
      (L.divisors.filter (fun d => u ≤ d ∧ d ≤ u + u / R)).card ≤ C)
    (hpos : 0 < a 0) (hmono : StrictMono a) {k i R : ℕ} (hR : 2 ≤ R) (hk : C < k)
    (hLR : (Finset.range k).lcm (fun m => a (i + m)) ≤ R ^ e) :
    a i + a i / R < a (i + k - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hai_pos : 0 < a i := lt_of_lt_of_le hpos (hmono.monotone (Nat.zero_le i))
  have hterm_ne : ∀ j ∈ Finset.range k, a (i + j) ≠ 0 := by
    intro j _
    exact ne_of_gt (lt_of_lt_of_le hpos (hmono.monotone (Nat.zero_le (i + j))))
  set L := (Finset.range k).lcm (fun m => a (i + m)) with hL
  have hLne : L ≠ 0 := by
    rw [hL]; exact Finset.lcm_ne_zero_iff.2 hterm_ne
  have hai_dvd : a i ∣ L := by
    rw [hL]; exact Finset.dvd_lcm (b := 0) (Finset.mem_range.mpr hk1)
  have hu_le_L : a i ≤ L := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hLne) hai_dvd
  by_contra hcon
  push Not at hcon
  -- `hcon : a (i + k - 1) ≤ a i + a i / R`
  have hbound : (L.divisors.filter (fun d => a i ≤ d ∧ d ≤ a i + a i / R)).card ≤ C :=
    hC L (a i) R hai_pos hu_le_L hLR hR
  have hsub :
      (Finset.range k).image (fun j => a (i + j)) ⊆
        L.divisors.filter (fun d => a i ≤ d ∧ d ≤ a i + a i / R) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjlt : j < k := Finset.mem_range.mp hj
    have hjle : j ≤ k - 1 := by omega
    have hik : i + (k - 1) = i + k - 1 := by omega
    have hx_le : a (i + j) ≤ a (i + k - 1) := by
      rw [← hik]; exact hmono.monotone (by omega)
    have hx_dvd : a (i + j) ∣ L := by rw [hL]; exact Finset.dvd_lcm hj
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hx_dvd, hLne⟩, hmono.monotone (Nat.le_add_right i j), le_trans hx_le hcon⟩
  have hcard : ((Finset.range k).image (fun j => a (i + j))).card = k := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro x _ y _ hxy
      exact Nat.add_left_cancel (hmono.injective hxy)
  have : k ≤ C := by
    calc k = ((Finset.range k).image (fun j => a (i + j))).card := hcard.symm
      _ ≤ (L.divisors.filter (fun d => a i ≤ d ∧ d ≤ a i + a i / R)).card :=
        Finset.card_le_card hsub
      _ ≤ C := hbound
  omega

/- ## 2. A geometric-cardinality lemma for finsets of naturals

If the values `u i` of a finite set of indices are separated by the factor `1 + t` in the sense
`i < i' ⇒ (1+t)·u i ≤ u i'`, all lie in `[A, B]`, then the set has at most
`log (B/A)/log (1+t) + 1` elements.  Established by induction on the maximum element. -/

theorem geom_card_le {T : Finset ℕ} {u : ℕ → ℕ} {A B t : ℝ}
    (hA : 0 < A) (ht : 0 < t) (hAB : A ≤ B)
    (hsep : ∀ i ∈ T, ∀ i' ∈ T, i < i' → (u i : ℝ) * (1 + t) ≤ (u i' : ℝ))
    (hlo : ∀ i ∈ T, A ≤ (u i : ℝ)) (hup : ∀ i ∈ T, (u i : ℝ) ≤ B) :
    (T.card : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) + 1 := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have hlog : (0 : ℝ) < Real.log (1 + t) := Real.log_pos (by linarith)
  have hlogA : (0 : ℝ) ≤ Real.log (B / A) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hA]; linarith
  suffices key : ∀ (T : Finset ℕ), (∀ i ∈ T, ∀ i' ∈ T, i < i' → (u i : ℝ) * (1 + t) ≤ (u i' : ℝ)) →
      (∀ i ∈ T, A ≤ (u i : ℝ)) → ∀ B : ℝ, A ≤ B → (∀ i ∈ T, (u i : ℝ) ≤ B) →
      (T.card : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) + 1 by
    exact key T hsep hlo B hAB hup
  intro T
  induction T using Finset.induction_on_max with
  | empty =>
    intro _ _ B hAB _
    simp only [Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ Real.log (B / A) := by
      apply Real.log_nonneg; rw [le_div_iff₀ hA]; linarith
    have h0 : (0 : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) := div_nonneg this hlog.le
    linarith
  | insert a s hlt ih =>
    intro hsep hlo B hAB hup
    have ha_notmem : a ∉ s := by
      intro ha; exact absurd (hlt a ha) (lt_irrefl a)
    have hsep' : ∀ i ∈ s, ∀ i' ∈ s, i < i' → (u i : ℝ) * (1 + t) ≤ (u i' : ℝ) :=
      fun i hi i' hi' hlt' => hsep i (Finset.mem_insert_of_mem hi) i' (Finset.mem_insert_of_mem hi') hlt'
    have hlo' : ∀ i ∈ s, A ≤ (u i : ℝ) :=
      fun i hi => hlo i (Finset.mem_insert_of_mem hi)
    by_cases hne : s.Nonempty
    · have hm_sep : ∀ i ∈ s, (u i : ℝ) * (1 + t) ≤ (u a : ℝ) := by
        intro i hi
        exact hsep i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) (hlt i hi)
      have hup' : ∀ i ∈ s, (u i : ℝ) ≤ B / (1 + t) := by
        intro i hi
        have h1 := hm_sep i hi
        have h2 : (u a : ℝ) ≤ B := hup a (Finset.mem_insert_self a s)
        rw [le_div_iff₀ h1t]; linarith
      have hAB' : A ≤ B / (1 + t) := by
        obtain ⟨i, hi⟩ := hne
        exact le_trans (hlo' i hi) (hup' i hi)
      have ih' := ih hsep' hlo' (B / (1 + t)) hAB' hup'
      have hstep : Real.log (B / (1 + t) / A) = Real.log (B / A) - Real.log (1 + t) := by
        have hB : (0 : ℝ) < B := lt_of_lt_of_le hA hAB
        have h1tne : (1 + t) ≠ 0 := by linarith
        have hBA : (0 : ℝ) < B / A := div_pos hB hA
        have heq : B / (1 + t) / A = (B / A) / (1 + t) := by field_simp
        rw [heq, Real.log_div hBA.ne' h1tne]
      have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha_notmem]; push_cast; ring
      have hdiv : (Real.log (B / A) - Real.log (1 + t)) / Real.log (1 + t)
          = Real.log (B / A) / Real.log (1 + t) - 1 := by
        rw [sub_div, div_self hlog.ne']
      have hmain : (s.card : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) := by
        rw [hstep, hdiv] at ih'
        linarith
      rw [hcard]
      linarith
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      rw [Finset.card_insert_of_notMem (Finset.notMem_empty a)]
      simp only [Finset.card_empty, Nat.cast_zero]
      have : (0 : ℝ) ≤ Real.log (B / A) := by
        apply Real.log_nonneg; rw [le_div_iff₀ hA]; linarith
      have h0 : (0 : ℝ) ≤ Real.log (B / A) / Real.log (1 + t) := div_nonneg this hlog.le
      linarith

/- ## 3. Two real-analysis estimates -/

/-- `log (1 + 1/R) ≥ 1/(2R)` for `R ≥ 2`. -/
theorem log_one_add_inv_ge {R : ℕ} (hR : 2 ≤ R) :
    (1 : ℝ) / (2 * R) ≤ Real.log (1 + 1 / (R : ℝ)) := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_trans (by norm_num) hR)
  have hRpos : (0 : ℝ) < (R : ℝ) := by linarith
  set t : ℝ := 1 / (R : ℝ) with ht_def
  have htpos : (0 : ℝ) < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht_def, div_le_one hRpos]; linarith
  have h1t : (0 : ℝ) < 1 + t := by linarith
  -- `log (1+t) ≥ t/(1+t)` from `log x ≤ x - 1` at `x = 1/(1+t)`
  have hlow : t / (1 + t) ≤ Real.log (1 + t) := by
    have hpos : (0 : ℝ) < (1 + t)⁻¹ := by positivity
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv] at h
    have hval : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by
      field_simp
      ring
    rw [hval] at h
    linarith
  have hhalf : t / 2 ≤ t / (1 + t) := by
    have h2 : (1 : ℝ) / 2 ≤ 1 / (1 + t) := by
      rw [le_div_iff₀ h1t]; linarith
    calc t / 2 = t * (1 / 2) := by ring
      _ ≤ t * (1 / (1 + t)) := mul_le_mul_of_nonneg_left h2 htpos.le
      _ = t / (1 + t) := by ring
  rw [ht_def] at *
  have : (1 : ℝ) / (2 * (R : ℝ)) = (1 / (R : ℝ)) / 2 := by ring
  rw [this]
  linarith

/-- `log (2^m) = m log 2` and `log 2 ≤ 1`. -/
theorem log_two_pow_le (m : ℕ) : Real.log (((2 : ℕ) ^ m : ℕ) : ℝ) ≤ m := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  calc (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left hlog2 hm
    _ = (m : ℝ) := mul_one _


/- ## 4. Elementary arithmetic: exponential beats linear, and a Nat-division cast -/

lemma pow_sq_le_two_pow : ∀ q : ℕ, 4 ≤ q → q ^ 2 ≤ 2 ^ q := by
  intro q hq
  induction q with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · have h4 : n = 3 := by omega
      subst h4
      norm_num
    · have ih' := ih hn
      have h2 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      have h3 : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      nlinarith

lemma linear_lt_two_pow (N m : ℕ) (h4 : 4 ≤ m) (hN : N < m) : N * m < 2 ^ m := by
  have hsq : m ^ 2 ≤ 2 ^ m := pow_sq_le_two_pow m h4
  have hm : 0 < m := by omega
  nlinarith

/-- `∀ m ≥ (2 * d * (24 * d * (C + 1) + 4) + 1), 6(C+1)·m < 2^(m/(2d))`. -/
lemma arith_bound (C d : ℕ) (hd : 1 ≤ d) :
    ∀ m ≥ (2 * d * (24 * d * (C + 1) + 4) + 1), 6 * (C + 1) * m < 2 ^ (m / (2 * d)) := by
  intro m hm
  have hd0 : 0 < 2 * d := by omega
  have hq4 : 4 ≤ m / (2 * d) := by
    rw [Nat.le_div_iff_mul_le hd0]
    calc 4 * (2 * d) = (2 * d) * 4 := Nat.mul_comm _ _
      _ ≤ (2 * d) * (24 * d * (C + 1) + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ m := by omega
  have hqN' : 24 * d * (C + 1) + 1 ≤ m / (2 * d) := by
    rw [Nat.le_div_iff_mul_le hd0]
    calc (24 * d * (C + 1) + 1) * (2 * d) = (2 * d) * (24 * d * (C + 1) + 1) := Nat.mul_comm _ _
      _ ≤ (2 * d) * (24 * d * (C + 1) + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ m := by omega
  have hqN : 24 * d * (C + 1) < m / (2 * d) := by omega
  set q : ℕ := m / (2 * d) with hqdef
  have hq1 : 1 ≤ q := by omega
  have hdec : m = 2 * d * q + m % (2 * d) := (Nat.div_add_mod m (2 * d)).symm
  have hmod : m % (2 * d) < 2 * d := Nat.mod_lt _ hd0
  have hmlt : m < 2 * d * (q + 1) := by
    have he : 2 * d * (q + 1) = 2 * d * q + 2 * d := by ring
    omega
  have hmain : 24 * d * (C + 1) * q < 2 ^ q := linear_lt_two_pow _ _ hq4 hqN
  have hcpos : 0 < 6 * (C + 1) := by omega
  have h1 : 6 * (C + 1) * m < 6 * (C + 1) * (2 * d * (q + 1)) :=
    Nat.mul_lt_mul_of_pos_left hmlt hcpos
  have h2 : 6 * (C + 1) * (2 * d * (q + 1)) = 12 * d * (C + 1) * (q + 1) := by ring
  have hq2 : q + 1 ≤ 2 * q := by omega
  have h3 : 12 * d * (C + 1) * (q + 1) ≤ 12 * d * (C + 1) * (2 * q) :=
    Nat.mul_le_mul_left _ hq2
  have h4 : 12 * d * (C + 1) * (2 * q) = 24 * d * (C + 1) * q := by ring
  omega

/-- `n/k ≤ ⌊n/k⌋ + 1` as reals, for `k ≥ 1`. -/
lemma div_cast_le (n k : ℕ) (hk : 1 ≤ k) : (n : ℝ) / (k : ℝ) ≤ ((n / k : ℕ) : ℝ) + 1 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
  have h2 : n % k < k := Nat.mod_lt _ hk
  have h3 : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) := by
    have := congrArg (fun t : ℕ => (t : ℝ)) h1
    push_cast at this ⊢
    linarith
  have h4 : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast h2
  rw [div_le_iff₀ hk0]
  nlinarith


/- ## 5. The packing bridge: `ClusterHyp → BridgeHyp` -/

/-- Two indices in the same residue class mod `k` are at least `k` apart. -/
lemma add_k_le_of_mod_eq {i i' k r : ℕ} (hri : i % k = r) (hri' : i' % k = r)
    (hlt : i < i') : i + k ≤ i' := by
  have h : i ≡ i' [MOD k] := by rw [Nat.ModEq, hri, hri']
  have hdvdZ : (k : ℤ) ∣ ((i' : ℤ) - (i : ℤ)) := h.dvd
  have hcast : ((i' - i : ℕ) : ℤ) = (i' : ℤ) - (i : ℤ) := by
    push_cast [Nat.cast_sub (le_of_lt hlt)]
    ring
  rw [← hcast] at hdvdZ
  have hdvd : k ∣ i' - i := by exact_mod_cast hdvdZ
  have hpos : 0 < i' - i := by omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

lemma bridge_core
    (hCl : ∀ e : ℕ, 1 ≤ e → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ e → 2 ≤ R →
      (L.divisors.filter (fun x => u ≤ x ∧ x ≤ u + u / R)).card ≤ C) :
    ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
      ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
        (((Finset.range (2 ^ m)).filter (fun i =>
          (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
            ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  intro a d ha0 hmono hd1
  obtain ⟨C, hC⟩ := hCl (2 * d) (by omega)
  have hM := arith_bound C d hd1
  refine ⟨C + 1, eventually_atTop.2 ⟨max ((2 * d * (24 * d * (C + 1) + 4) + 1)) 1, ?_⟩⟩
  intro m hm
  set q : ℕ := m / (2 * d) with hqdef
  set R : ℕ := 2 ^ (q + 1) with hRdef
  set k : ℕ := C + 1 with hkdef
  have hM_le : (2 * d * (24 * d * (C + 1) + 4) + 1) ≤ m := le_trans (le_max_left _ 1) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ 1) hm
  have hd0 : 0 < 2 * d := by omega
  have hk1 : 1 ≤ k := by omega
  have hkC : C < k := by omega
  have harith : 6 * (C + 1) * m < 2 ^ q := hM m hM_le
  have hq4 : 4 ≤ q := by
    rw [hqdef, Nat.le_div_iff_mul_le hd0]
    calc 4 * (2 * d) = (2 * d) * 4 := Nat.mul_comm _ _
      _ ≤ (2 * d) * (24 * d * (C + 1) + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (2 * d * (24 * d * (C + 1) + 4) + 1) := by omega
      _ ≤ m := hM_le
  have hR2 : 2 ≤ R := by
    rw [hRdef]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRpos : 0 < R := by omega
  -- `2^m ≤ R^(2d)`
  have hRpow : 2 ^ m ≤ R ^ (2 * d) := by
    have hdec : m = 2 * d * q + m % (2 * d) := (Nat.div_add_mod m (2 * d)).symm
    have hmod : m % (2 * d) < 2 * d := Nat.mod_lt _ hd0
    have hmle : m ≤ 2 * d * (q + 1) := by
      have he : 2 * d * (q + 1) = 2 * d * q + 2 * d := by ring
      omega
    calc 2 ^ m ≤ 2 ^ (2 * d * (q + 1)) := Nat.pow_le_pow_right (by norm_num) hmle
      _ = (2 ^ (q + 1)) ^ (2 * d) := by
          rw [← Nat.pow_mul]
          congr 1
          ring
      _ = R ^ (2 * d) := by rw [hRdef]
  -- the good-start set
  set S : Finset ℕ := (Finset.range (2 ^ m)).filter
    (fun i => (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m) with hSdef
  have hai_pos : ∀ i, 0 < a i := fun i =>
    lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le i))
  have hlcm_pos : ∀ i, 0 < (Finset.range k).lcm (fun j => a (i + j)) := by
    intro i
    have hne : (Finset.range k).lcm (fun j => a (i + j)) ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      intro j _
      exact (hai_pos (i + j)).ne'
    exact Nat.pos_of_ne_zero hne
  -- residue-class decomposition of `S`
  have hmaps : Set.MapsTo (fun i : ℕ => i % k) (↑S : Set ℕ) (↑(Finset.range k) : Set ℕ) := by
    intro i _
    simp only [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt _ (by omega)
  have hdecomp : S.card = ∑ r ∈ Finset.range k, (S.filter (fun i => i % k = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  -- per class geometric bound
  have hfiber : ∀ r ∈ Finset.range k,
      ((S.filter (fun i => i % k = r)).card : ℝ) ≤ 3 * (m : ℝ) * (R : ℝ) := by
    intro r hr
    set T : Finset ℕ := S.filter (fun i => i % k = r) with hTdef
    have hsep : ∀ i ∈ T, ∀ i' ∈ T, i < i' → (a i : ℝ) * (1 + 1 / (R : ℝ)) ≤ (a i' : ℝ) := by
      intro i hi i' hi' hlt
      simp only [hTdef, Finset.mem_filter] at hi hi'
      obtain ⟨hiS, hri⟩ := hi
      obtain ⟨hi'S, hri'⟩ := hi'
      simp only [hSdef, Finset.mem_filter] at hiS hi'S
      obtain ⟨_, hgoodi⟩ := hiS
      obtain ⟨_, _⟩ := hi'S
      have hik : i + k ≤ i' := add_k_le_of_mod_eq hri hri' hlt
      have hLR : (Finset.range k).lcm (fun j => a (i + j)) ≤ R ^ (2 * d) :=
        le_trans (le_of_lt hgoodi) hRpow
      have hspan := span_of_cluster (a := a) (e := 2 * d) (C := C) hC ha0 hmono
        (k := k) (i := i) (R := R) hR2 hkC hLR
      have hspan1 : a i + a i / R + 1 ≤ a (i + k - 1) := by omega
      have hspanR : (a i : ℝ) + ((a i / R : ℕ) : ℝ) + 1 ≤ (a (i + k - 1) : ℝ) := by
        exact_mod_cast hspan1
      have hdivR : (a i : ℝ) / (R : ℝ) ≤ ((a i / R : ℕ) : ℝ) + 1 :=
        div_cast_le (a i) R (by omega)
      have hmonoR : (a (i + k - 1) : ℝ) ≤ (a i' : ℝ) := by
        have hle : i + k - 1 ≤ i' := by omega
        exact_mod_cast hmono.monotone hle
      have h1 : (a i : ℝ) * (1 + 1 / (R : ℝ)) = (a i : ℝ) + (a i : ℝ) / (R : ℝ) := by
        field_simp
      rw [h1]
      linarith
    have hlo : ∀ i ∈ T, (1 : ℝ) ≤ (a i : ℝ) := by
      intro i _
      have h1 : 1 ≤ a i := le_trans ha0 (hmono.monotone (Nat.zero_le i))
      exact_mod_cast h1
    have hup : ∀ i ∈ T, (a i : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      intro i hi
      simp only [hTdef, Finset.mem_filter] at hi
      obtain ⟨hiS, _⟩ := hi
      simp only [hSdef, Finset.mem_filter] at hiS
      obtain ⟨_, hgoodi⟩ := hiS
      have hdvd : a i ∣ (Finset.range k).lcm (fun j => a (i + j)) :=
        Finset.dvd_lcm (b := 0) (Finset.mem_range.mpr hk1)
      have hle : a i ≤ (Finset.range k).lcm (fun j => a (i + j)) :=
        Nat.le_of_dvd (hlcm_pos i) hdvd
      have : a i < 2 ^ m := lt_of_le_of_lt hle hgoodi
      exact_mod_cast le_of_lt this
    have hAB : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
      have : 1 ≤ 2 ^ m := hpos
      exact_mod_cast this
    have ht : (0 : ℝ) < 1 / (R : ℝ) := by positivity
    have hgeom := geom_card_le (T := T) (u := a) (A := 1)
      (B := ((2 ^ m : ℕ) : ℝ)) (t := 1 / (R : ℝ))
      (hA := by norm_num) (ht := ht) (hAB := hAB) (hsep := hsep) (hlo := hlo) (hup := hup)
    have hlogbound : Real.log (((2 ^ m : ℕ) : ℝ)) / Real.log (1 + 1 / (R : ℝ))
        ≤ 2 * (m : ℝ) * (R : ℝ) := by
      have h1 : Real.log (((2 ^ m : ℕ) : ℝ)) ≤ (m : ℝ) := log_two_pow_le m
      have h2 : (1 : ℝ) / (2 * (R : ℝ)) ≤ Real.log (1 + 1 / (R : ℝ)) := log_one_add_inv_ge hR2
      have h3 : (0 : ℝ) < (1 : ℝ) / (2 * (R : ℝ)) := by positivity
      have h4 : (0 : ℝ) < Real.log (1 + 1 / (R : ℝ)) := lt_of_lt_of_le h3 h2
      have h5 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hRpos
      rw [div_le_iff₀ h4]
      have h6 : (2 * (m : ℝ) * (R : ℝ)) * ((1 : ℝ) / (2 * (R : ℝ))) = (m : ℝ) := by
        field_simp
      nlinarith [h1, h2, h5, h6]
    have hfin : Real.log (((2 ^ m : ℕ) : ℝ)) / Real.log (1 + 1 / (R : ℝ)) + 1
        ≤ 3 * (m : ℝ) * (R : ℝ) := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) * (R : ℝ) := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
        nlinarith
      nlinarith [hlogbound, hmR]
    have hlog2 : Real.log ((((2 ^ m : ℕ) : ℝ)) / 1) = Real.log (((2 ^ m : ℕ) : ℝ)) := by
      rw [div_one]
    rw [hlog2] at hgeom
    exact le_trans hgeom hfin
  have hS_le : (S.card : ℝ) ≤ (k : ℝ) * (3 * (m : ℝ) * (R : ℝ)) := by
    rw [hdecomp]
    push_cast
    calc (∑ r ∈ Finset.range k, ((S.filter (fun i => i % k = r)).card : ℝ))
        ≤ ∑ r ∈ Finset.range k, 3 * (m : ℝ) * (R : ℝ) :=
          Finset.sum_le_sum (fun r hr => hfiber r hr)
      _ = (k : ℝ) * (3 * (m : ℝ) * (R : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- final geometric comparison
  have hkval : (k : ℝ) = (C : ℝ) + 1 := by
    rw [hkdef]; push_cast; ring
  have hRval : (R : ℝ) = (2 : ℝ) ^ q * 2 := by
    rw [hRdef, pow_succ]
    push_cast
    ring
  have harithR : (2 : ℝ) ^ q * 2 * 3 * ((C : ℝ) + 1) * (m : ℝ) < ((2 : ℝ) ^ q) * ((2 : ℝ) ^ q) := by
    have h1 : ((6 * (C + 1) * m : ℕ) : ℝ) < ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast harith
    push_cast at h1
    have hApos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    have hkey := mul_lt_mul_of_pos_left h1 hApos
    nlinarith [hkey]
  have hrpow : ((2 : ℝ) ^ q) * ((2 : ℝ) ^ q) ≤ ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hqd : ((2 : ℝ) ^ q) * ((2 : ℝ) ^ q) = (2 : ℝ) ^ ((2 * q : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← pow_add]
      ring_nf
    rw [hqd]
    have hbase : ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) = (2 : ℝ) ^ ((m : ℝ) / (d : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      field_simp
    rw [hbase]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hd0' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd1)
    rw [le_div_iff₀ hd0']
    have hdec : m = 2 * d * q + m % (2 * d) := (Nat.div_add_mod m (2 * d)).symm
    have h2 : 2 * d * q ≤ m := by
      rw [hdec]; exact Nat.le_add_right _ _
    have h3 : (2 * q) * d ≤ m := by
      have he : (2 * q) * d = 2 * d * q := by ring
      rw [he]; exact h2
    have h4 : ((2 * q : ℕ) : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
    push_cast at h4 ⊢
    linarith
  have hfinal : (k : ℝ) * (3 * (m : ℝ) * (R : ℝ)) < ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [hkval, hRval]
    nlinarith [harithR, hrpow]
  exact lt_of_le_of_lt hS_le hfinal




end E873H1

open E873H1 in
lemma H1_proof : H1 := bridge_core

namespace E873Bridge

open Filter
open scoped Classical

/-- Eventual dyadic counts imply the exact target. -/
theorem main (hb : ∀ (a : ℕ → ℕ) (d : ℕ), 0 < a 0 → StrictMono a → 1 ≤ d →
      ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
        (((Finset.range (2 ^ m)).filter (fun i =>
          (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
            ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :
    ∀ (a : ℕ → ℕ) (ε : ℝ), 0 < ε → 0 < a 0 → StrictMono a →
      ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal := by
  intro a ε hε ha0 hmono
  -- `a t ≥ t + 1`, hence all terms are positive
  have ha_ge : ∀ t : ℕ, t + 1 ≤ a t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      have h : a t < a (t + 1) := hmono (Nat.lt_succ_self t)
      omega
  have ha_pos : ∀ t : ℕ, 0 < a t := fun t => by have := ha_ge t; omega
  -- exponents: `1/d ≤ ε/2`, and `2 ≤ X^{ε/2}` once `X ≥ 2^{2/ε}`
  let d : ℕ := ⌈2 / ε⌉₊ + 1
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1d_le : (1 : ℝ) / (d : ℝ) ≤ ε / 2 := by
    have hceil : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hdle : (⌈2 / ε⌉₊ : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show ⌈2 / ε⌉₊ ≤ d by omega)
    rw [div_le_iff₀ hdpos]
    have h2 : 2 / ε * ε = 2 := by field_simp
    have := mul_le_mul_of_nonneg_right (le_trans hceil hdle) hε.le
    linarith
  let Mexp : ℕ := ⌈2 / ε⌉₊ + 1
  obtain ⟨k0, hk0⟩ := hb a d ha0 hmono hd1
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hk0
  let M : ℕ := max (max M0 1) Mexp
  have hM_ge_M0 : M0 ≤ M := le_trans (le_max_left _ 1) (le_max_left _ _)
  have hM_ge_1 : 1 ≤ M := le_trans (le_max_right M0 1) (le_max_left _ _)
  have hM_ge_exp : Mexp ≤ M := le_max_right _ _
  -- `2^{2/ε} ≤ 2^M`
  have h2M_big : (2 : ℝ) ^ (2 / ε) ≤ ((2 ^ M : ℕ) : ℝ) := by
    have hexp_le : 2 / ε ≤ (M : ℝ) := by
      have h1 : (Mexp : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_exp
      have h2 : 2 / ε ≤ (Mexp : ℝ) := by
        have := Nat.le_ceil (2 / ε)
        have h3 : ((⌈2 / ε⌉₊ : ℕ) : ℝ) ≤ (Mexp : ℝ) := by
          push_cast [Mexp]; linarith
        linarith
      linarith
    calc (2 : ℝ) ^ (2 / ε) ≤ (2 : ℝ) ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ M : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  refine ⟨max k0 (2 ^ M), ?_⟩
  intro X hX
  let K : ℕ := max k0 (2 ^ M)
  have hK_ge_k0 : k0 ≤ K := le_max_left _ _
  have hK_ge_2M : 2 ^ M ≤ K := le_max_right _ _
  have hK_pos : 0 < K := lt_of_lt_of_le (pow_pos (by norm_num) M) hK_ge_2M
  have hlcm_ne0 : ∀ r i : ℕ, (Finset.range r).lcm (fun j => a (i + j)) ≠ 0 := by
    intro r i
    rw [Finset.lcm_ne_zero_iff]
    intro j _
    exact (ha_pos (i + j)).ne'
  -- small `X`: no good window at all
  by_cases hXsmall : X ≤ ((2 ^ M : ℕ) : ℝ)
  · have hempty : {i : ℕ | (((Finset.range K).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hmem : K - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
      have hdvd : a (i + (K - 1)) ∣ (Finset.range K).lcm (fun j => a (i + j)) :=
        Finset.dvd_lcm hmem
      have hle : a (i + (K - 1)) ≤ (Finset.range K).lcm (fun j => a (i + j)) :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 K i)) hdvd
      have hbig : 2 ^ M ≤ (Finset.range K).lcm (fun j => a (i + j)) := by
        have := ha_ge (i + (K - 1))
        omega
      exact hXsmall.trans (by exact_mod_cast hbig)
    unfold Erdos873.F
    rw [hempty, Set.encard_empty]
    have : ((0 : ℕ∞) : EReal) = ((0 : ℝ) : EReal) := by simp
    rw [this]
    exact EReal.coe_lt_coe_iff.mpr (Real.rpow_pos_of_pos hX ε)
  · -- large `X`
    push Not at hXsmall
    set n : ℕ := ⌊X⌋₊ with hn
    have h2M_le_n : 2 ^ M ≤ n := Nat.le_floor hXsmall.le
    set m : ℕ := Nat.log 2 n with hm
    have hm_ge_M : M ≤ m := Nat.le_log_of_pow_le (by norm_num) h2M_le_n
    have hm_ge_1 : 1 ≤ m := le_trans hM_ge_1 hm_ge_M
    have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) M) h2M_le_n
    have h2m_le_X : ((2 ^ m : ℕ) : ℝ) ≤ X := by
      have h1 : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
      have h2 : (n : ℝ) ≤ X := Nat.floor_le hX.le
      exact le_trans (by exact_mod_cast h1) h2
    have hX_lt : X < ((2 ^ (m + 1) : ℕ) : ℝ) := by
      have h1 : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h2 : X < (n : ℝ) + 1 := Nat.lt_floor_add_one X
      have h3 : ((n : ℝ) + 1) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
        have : n + 1 ≤ 2 ^ (m + 1) := h1
        exact_mod_cast this
      linarith
    set S : Finset ℕ := (Finset.range (2 ^ (m + 1))).filter (fun i =>
      (Finset.range k0).lcm (fun j => a (i + j)) < 2 ^ (m + 1)) with hS
    have hsub : {i : ℕ | (((Finset.range K).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X} ⊆ (S : Set ℕ) := by
      intro i hi
      have hiR : (((Finset.range K).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X := hi
      have hi_lt : i < 2 ^ (m + 1) := by
        have h0 : a i ≤ (Finset.range K).lcm (fun j => a (i + j)) := by
          have hdvd : a (i + 0) ∣ (Finset.range K).lcm (fun j => a (i + j)) :=
            Finset.dvd_lcm (by simp [hK_pos])
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 K i)) hdvd
          simpa using this
        have h1 : (((Finset.range K).lcm (fun j => a (i + j)) : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) :=
          lt_trans hiR hX_lt
        have h2 : ((a i : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) :=
          lt_of_le_of_lt (by exact_mod_cast h0) h1
        have h3 : a i < 2 ^ (m + 1) := by exact_mod_cast h2
        have := ha_ge i
        omega
      have hgood : (Finset.range k0).lcm (fun j => a (i + j)) < 2 ^ (m + 1) := by
        have hlt : (((Finset.range K).lcm (fun j => a (i + j)) : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) :=
          lt_trans hiR hX_lt
        have hK_lt : (Finset.range K).lcm (fun j => a (i + j)) < 2 ^ (m + 1) := by
          exact_mod_cast hlt
        have hdvd : (Finset.range k0).lcm (fun j => a (i + j)) ∣
            (Finset.range K).lcm (fun j => a (i + j)) :=
          Finset.lcm_dvd fun j hj =>
            Finset.dvd_lcm (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hK_ge_k0))
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 K i)) hdvd
        omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hgood⟩)
    have hScard : ((S.card : ℝ)) < (((2 ^ (m + 1) : ℕ) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
      hM0 (m + 1) (by omega)
    -- `(2^{m+1})^{1/d} ≤ X^ε`
    have h2X : (2 : ℝ) ≤ X := by
      have h1 : (2 : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
        have h2 : (2 : ℕ) ≤ 2 ^ M := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM_ge_1
        exact_mod_cast h2
      exact le_trans h1 hXsmall.le
    have hbase1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have h : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      simpa [Nat.cast_pow, Nat.cast_ofNat] using h
    have hExpLe : (((2 ^ (m + 1) : ℕ) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) ≤ X ^ ε := by
      have hcast : (((2 ^ (m + 1) : ℕ) : ℝ)) = ((2 ^ m : ℕ) : ℝ) * 2 := by
        rw [pow_succ]; push_cast; ring
      rw [hcast, Real.mul_rpow (by positivity) (by norm_num)]
      have hA : (((2 ^ m : ℕ) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) ≤ X ^ (ε / 2) := by
        calc (((2 ^ m : ℕ) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) ≤ (((2 ^ m : ℕ) : ℝ)) ^ (ε / 2) :=
              Real.rpow_le_rpow_of_exponent_le hbase1 h1d_le
          _ ≤ X ^ (ε / 2) := Real.rpow_le_rpow (by positivity) h2m_le_X (by positivity)
      have hB : (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ X ^ (ε / 2) := by
        calc (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ (ε / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1d_le
          _ ≤ X ^ (ε / 2) := Real.rpow_le_rpow (by norm_num) h2X (by positivity)
      calc (((2 ^ m : ℕ) : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
          ≤ X ^ (ε / 2) * X ^ (ε / 2) :=
            mul_le_mul hA hB (by positivity) (by positivity)
        _ = X ^ ε := by
            rw [← Real.rpow_add (by linarith)]
            congr 1
            ring
    -- conclude
    have hF_le : Erdos873.F a X K ≤ (S.card : ℕ∞) := by
      unfold Erdos873.F
      calc {i : ℕ | (((Finset.range K).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X}.encard
          ≤ (S : Set ℕ).encard := Set.encard_le_encard hsub
        _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    have hF_ne_top : Erdos873.F a X K ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.coe_ne_top S.card) hF_le
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hF_ne_top
    rw [← hr] at hF_le ⊢
    have hr_le : r ≤ S.card := Nat.cast_le.mp hF_le
    have hr_lt : (r : ℝ) < X ^ ε := lt_of_le_of_lt (by exact_mod_cast hr_le) (lt_of_lt_of_le hScard hExpLe)
    change ((r : ℝ) : EReal) < ((X ^ ε : ℝ) : EReal)
    exact EReal.coe_lt_coe_iff.mpr hr_lt

end E873Bridge

theorem main : H1 → H2 → type_of% @Erdos873.erdos_873 := by
  intro h1 h2
  exact E873Bridge.main (h1 h2)

end OMA.R_Erdos873_erdos_873_R2
