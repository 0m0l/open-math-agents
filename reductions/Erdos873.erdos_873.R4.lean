import FormalConjectures.ErdosProblems.«873»

-- Reduction Erdos873.erdos_873.R4 of Erdős Problem 873
-- Credit: @MBimrose
/-!
# Splitting Erdős 873 by the gap structure of the sequence, with the dense case proved

`H1` is the target statement restricted to sequences with UNBOUNDED gaps (`∀ D ∃ t, a t + D < a (t+1)`),
written with the problem's own definition `Erdos873.F`; it does not mention the target, `main` or itself.
`main` runs the dichotomy: if the gaps are bounded by some `D`, the file PROVES the statement outright
(pairwise gcds in a window are `≤ D·k` because `gcd(a_p,a_q) ∣ a_q − a_p ≤ D(q−p)`, so the product bound
gives `(i+1)^k ≤ lcm·(Dk)^(k²) < X(Dk)^(k²)`, hence `F(A,X,k) ≤ X^(1/k)(Dk)^k`, and `k = 2d+2` beats
`X^(1/d)`); otherwise `H1` applies. So `H1` is the sparse (unbounded-gap) residual only, and it is the
one branch of the split that this file does not prove.
-/

/-!
# Erdős 873, dense (bounded-gap) case: the dyadic count bound

Credit: the product bound `product_le_lcm_mul_pow` is @pRizz's (merged reduction
`Erdos873.erdos_873.R1.H2.R1`); it is copied here so that this file is self-contained.

If `a (t+1) ≤ a t + D` (bounded gaps / positive lower density), then inside a `k`-term window every
pairwise gcd divides a difference of values `≤ D·(k-1)`, so the merged product bound gives
`(i+1)^k ≤ ∏_{j<k} a (i+j) ≤ L · (D·k)^(k^2)`. A good window (`L < 2^m`) therefore has
`i + 1 < (2^m)^(1/k) · (D·k)^k`, and with `k = n := 2d+2` the count of good starts is eventually
below `(2^m)^(1/d)` because `1/n < 1/d`.
-/

namespace OMA.R_Erdos873_erdos_873_R4

open Finset Filter
open scoped Classical

private lemma gcd_prod_dvd {s : Finset ℕ} (f : ℕ → ℕ) (x : ℕ) :
    x.gcd (∏ j ∈ s, f j) ∣ ∏ j ∈ s, x.gcd (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (gcd_mul_dvd_mul_gcd x (f j) (∏ t ∈ s, f t)).trans (Nat.mul_dvd_mul_left _ ih)

/-- Coarse product estimate: if all pairwise gcds of the first `k` terms are at most `G`, the
product is at most `lcm · G^(k*k)`.  (Merged content, credit @pRizz.) -/
theorem product_le_lcm_mul_pow (A : ℕ → ℕ) (k G : ℕ) (hG : 1 ≤ G)
    (hpos : ∀ j < k, 0 < A j)
    (hg : ∀ i j, i < j → j < k → (A j).gcd (A i) ≤ G) :
    (∏ j ∈ range k, A j) ≤ (range k).lcm A * G ^ (k*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih (fun j hj => hpos j (by omega)) (fun i j hij hj => hg i j hij (by omega))
    let L := (range k).lcm A
    have hL : L ∣ ∏ j ∈ range k, A j :=
      Finset.lcm_dvd (fun j hj => Finset.dvd_prod_of_mem A hj)
    have hprodpos : 0 < ∏ j ∈ range k, (A k).gcd (A j) :=
      Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (hpos k (by omega))
    have hdiv : (A k).gcd L ∣ ∏ j ∈ range k, (A k).gcd (A j) :=
      (Nat.gcd_dvd_gcd_of_dvd_right _ hL).trans (gcd_prod_dvd A (A k))
    have hbound : (A k).gcd L ≤ G ^ k := by
      calc
        _ ≤ ∏ j ∈ range k, (A k).gcd (A j) := Nat.le_of_dvd hprodpos hdiv
        _ ≤ ∏ _ ∈ range k, G := Finset.prod_le_prod' fun j hj => hg j k (mem_range.mp hj) (by omega)
        _ = _ := by simp
    rw [Finset.prod_range_succ, Finset.range_add_one, Finset.lcm_insert]
    change (∏ j ∈ range k, A j) * A k ≤ (A k).lcm L * G ^ ((k+1)*(k+1))
    calc
      _ ≤ (L * G ^ (k*k)) * A k := Nat.mul_le_mul_right _ ih
      _ = (A k).lcm L * ((A k).gcd L * G ^ (k*k)) := by
        calc
          _ = (A k * L) * G ^ (k*k) := by ac_rfl
          _ = ((A k).gcd L * (A k).lcm L) * G ^ (k*k) := by rw [Nat.gcd_mul_lcm]
          _ = _ := by ac_rfl
      _ ≤ (A k).lcm L * (G ^ k * G ^ (k*k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hbound)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by nlinarith))

/-- `t + 1 ≤ a t` for a strictly increasing positive sequence. -/
lemma index_le_value {a : ℕ → ℕ} (ha0 : 0 < a 0) (ha : StrictMono a) (i : ℕ) : i + 1 ≤ a i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have h : a i < a (i+1) := ha (Nat.lt_succ_self i)
    omega

/-- Telescoping the bounded-gap hypothesis. -/
lemma le_add_gap {a : ℕ → ℕ} (D : ℕ) (hgap : ∀ t, a (t + 1) ≤ a t + D) :
    ∀ m p : ℕ, a (p + m) ≤ a p + D * m := by
  intro m
  induction m with
  | zero => intro p; simp
  | succ m ih =>
    intro p
    have h1 : a (p + (m+1)) = a (p + m + 1) := by rw [← Nat.add_assoc]
    rw [h1]
    have h2 : a (p + m + 1) ≤ a (p + m) + D := hgap (p + m)
    have h3 : a (p + m) ≤ a p + D * m := ih p
    have : D * (m+1) = D * m + D := by ring
    omega

/-- Consequence of the product bound, in the form needed for counting. -/
theorem prod_le_lcm_mul_pow_of_bounded_gaps {a : ℕ → ℕ} (D : ℕ) (hD : 1 ≤ D)
    (hgap : ∀ t, a (t + 1) ≤ a t + D) (ha0 : 0 < a 0) (ha : StrictMono a)
    (i k : ℕ) (hk : 1 ≤ k) :
    (∏ j ∈ range k, a (i + j)) ≤
      (range k).lcm (fun j => a (i + j)) * (D * k) ^ (k*k) := by
  classical
  have hG : 1 ≤ D * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpos : ∀ j < k, 0 < a (i + j) := fun j _ => lt_of_lt_of_le ha0 (ha.monotone (Nat.zero_le _))
  have hg : ∀ p q, p < q → q < k → (a (i + q)).gcd (a (i + p)) ≤ D * k := by
    intro p q hpq hq
    have h1 : Nat.gcd (a (i + q)) (a (i + p)) ∣ a (i + q) - a (i + p) :=
      Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2 : a (i + p) ≤ a (i + q) := ha.monotone (by omega)
    have hidx : i + p + (q - p) = i + q := by omega
    have hg1 := le_add_gap D hgap (q - p) (i + p)
    rw [hidx] at hg1
    have h4 : a (i + q) - a (i + p) ≤ D * (q - p) := by omega
    have h5 : q - p ≤ k := by omega
    have h6 : D * (q - p) ≤ D * k := Nat.mul_le_mul_left D h5
    have hpos' : 0 < a (i + q) - a (i + p) := Nat.sub_pos_of_lt (ha (by omega))
    exact (Nat.le_of_dvd hpos' h1).trans (h4.trans h6)
  exact product_le_lcm_mul_pow (fun j => a (i + j)) k (D * k) hG hpos hg

/-- From `C^n ≤ N` in `ℕ`, conclude `C ≤ N^(1/n)` in `ℝ`. -/
theorem cast_le_root {C N n : ℕ} (hn : 1 ≤ n) (hC : C ^ n ≤ N) :
    (C : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnne : ((n : ℝ)) ≠ 0 := ne_of_gt hn0
  have hCn : ((C : ℝ) ^ n) = ((C : ℝ) ^ (n : ℝ)) := by rw [Real.rpow_natCast]
  have hNn : ((N : ℝ) ^ n) = ((N : ℝ) ^ (n : ℝ)) := by rw [Real.rpow_natCast]
  have hcast : ((C : ℝ)) ^ n ≤ ((N : ℝ)) := by
    have : ((C ^ n : ℕ) : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at this ⊢
    linarith
  have hstep : (((C : ℝ) ^ (n : ℝ))) ^ ((1 : ℝ) / (n : ℝ)) =
      (C : ℝ) ^ ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) :=
    (Real.rpow_mul (by positivity : (0 : ℝ) ≤ (C : ℝ)) _ _).symm
  have hkey : (C : ℝ) = (((C : ℝ) ^ n)) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [hCn, hstep, show (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 by field_simp, Real.rpow_one]
  rw [hkey]
  exact Real.rpow_le_rpow (by positivity) hcast (by positivity)

/-- **Dense case, dyadic form.**  For a sequence with bounded gaps `D`, and any `d ≥ 1`, the number
of good windows of length `k = 2d+2` below `2^m` is eventually below `(2^m)^(1/d)`. -/
theorem dense_dyadic (a : ℕ → ℕ) (D : ℕ) (hD : 1 ≤ D) (ha0 : 0 < a 0) (ha : StrictMono a)
    (hgap : ∀ t, a (t + 1) ≤ a t + D) (d : ℕ) (hd : 1 ≤ d) :
    ∃ k : ℕ, ∀ᶠ m : ℕ in atTop,
      (((range (2 ^ m)).filter (fun i =>
        (range k).lcm (fun j => a (i + j)) < 2 ^ m)).card : ℝ) <
          ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  classical
  set n : ℕ := 2 * d + 2 with hn_def
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  -- `1/n < 1/d`
  have hnd : (1 : ℝ) / (n : ℝ) < 1 / (d : ℝ) := by
    apply one_div_lt_one_div_of_lt hd_pos
    have : (d : ℝ) < (n : ℝ) := by
      have : d < n := by omega
      exact_mod_cast this
    exact this
  set δ : ℝ := (1 : ℝ) / (d : ℝ) - (1 : ℝ) / (n : ℝ) with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  -- the real constant
  set Cst : ℝ := ((D * n : ℕ) : ℝ) ^ n with hCst_def
  have hCst : 0 ≤ Cst := by positivity
  -- `2^(m*δ) → ∞`
  have hb1 : (1 : ℝ) < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have htend : Tendsto (fun m : ℕ => ((2 : ℝ) ^ δ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (htend.eventually_ge_atTop (Cst + 2))
  refine ⟨n, ?_⟩
  filter_upwards [eventually_ge_atTop (max M₀ 1)] with m hm
  have hmM : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hbpow : ((2 : ℝ) ^ δ) ^ m = (2 : ℝ) ^ ((m : ℝ) * δ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ δ) m,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) δ (m : ℝ), mul_comm δ (m : ℝ)]
  have hbig : Cst + 2 ≤ (2 : ℝ) ^ ((m : ℝ) * δ) := by
    rw [← hbpow]; exact hM₀ m hmM
  set N : ℕ := 2 ^ m with hN_def
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- every good start satisfies `(i+1)^n < N * (D*n)^(n*n)`
  have hkey : ∀ i ∈ (range N).filter (fun i =>
      (range n).lcm (fun j => a (i + j)) < N),
      (i + 1) ^ n ≤ N * (D * n) ^ (n * n) := by
    intro i hi
    obtain ⟨_, hLi⟩ := mem_filter.mp hi
    have hprod := prod_le_lcm_mul_pow_of_bounded_gaps D hD hgap ha0 ha i n hn1
    have hprod2 : (∏ j ∈ range n, a (i + j)) ≤
        (range n).lcm (fun j => a (i + j)) * (D * n) ^ (n * n) := hprod
    have hge : (i + 1) ^ n ≤ ∏ j ∈ range n, a (i + j) := by
      calc (i + 1) ^ n = ∏ _j ∈ range n, (i + 1) := by simp
        _ ≤ ∏ j ∈ range n, a (i + j) :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
            (fun j _ => le_trans (by omega : i + 1 ≤ i + j + 1) (index_le_value ha0 ha (i + j)))
    have hfin : (i + 1) ^ n ≤ (range n).lcm (fun j => a (i + j)) * (D * n) ^ (n * n) :=
      hge.trans hprod2
    have hlt : (range n).lcm (fun j => a (i + j)) * (D * n) ^ (n * n) ≤
        N * (D * n) ^ (n * n) := Nat.mul_le_mul_right _ (le_of_lt hLi)
    exact hfin.trans hlt
  -- hence the real bound `i + 1 ≤ (2^m)^(1/n) * (D*n)^n`
  have hreal : ∀ i ∈ (range N).filter (fun i =>
      (range n).lcm (fun j => a (i + j)) < N),
      ((i : ℝ) + 1) ≤ ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst := by
    intro i hi
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ ((N * (D * n) ^ (n * n) : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
      cast_le_root hn1 (hkey i hi)
    have hstep2 : (((D * n : ℕ) : ℝ) ^ (n * n : ℕ)) ^ ((1 : ℝ) / (n : ℝ)) =
        (((D * n : ℕ) : ℝ)) ^ (n : ℝ) := by
      rw [← Real.rpow_natCast (((D * n : ℕ) : ℝ)) (n * n),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((D * n : ℕ) : ℝ))
          ((n * n : ℕ) : ℝ) ((1 : ℝ) / (n : ℝ))]
      congr 1
      have hnne : (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have h2 : ((N * (D * n) ^ (n * n) : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) =
        ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst := by
      have hcast : ((N * (D * n) ^ (n * n) : ℕ) : ℝ) =
          (N : ℝ) * ((D * n : ℕ) : ℝ) ^ (n * n : ℕ) := by push_cast; ring
      rw [hcast, Real.mul_rpow (by positivity) (by positivity), hstep2, hCst_def,
        Real.rpow_natCast]
    rw [h2] at h1
    push_cast at h1
    linarith
  -- count: the good starts inject into `{i | (i:ℝ) < (2^m)^(1/n) * Cst}`
  have hcard : (((range N).filter (fun i =>
      (range n).lcm (fun j => a (i + j)) < N)).card : ℝ) ≤
      ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst + 1 := by
    have hsub : (range N).filter (fun i => (range n).lcm (fun j => a (i + j)) < N) ⊆
        range (⌊((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst⌋₊ + 1) := by
      intro i hi
      have h := hreal i hi
      have hlt : (i : ℝ) < ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst := by linarith
      have : i < ⌊((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst⌋₊ + 1 := by
        have hfloor : (i : ℝ) < ((⌊((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst⌋₊ : ℕ) : ℝ) + 1 := by
          have : (i : ℝ) < (⌊((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst⌋₊ : ℝ) + 1 := by
            have h1 : (i : ℝ) ≤ ((⌊((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst⌋₊ : ℕ) : ℝ) := by
              apply Nat.cast_le.mpr
              exact Nat.le_floor (le_of_lt hlt)
            linarith
          linarith
        exact_mod_cast hfloor
      exact mem_range.mpr this
    have := card_le_card hsub
    rw [card_range] at this
    have : ((((range N).filter (fun i =>
        (range n).lcm (fun j => a (i + j)) < N)).card : ℕ) : ℝ) ≤
        ((⌊((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    have hfloor : ((⌊((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst⌋₊ : ℕ) : ℝ) ≤
        ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * Cst := Nat.floor_le (by positivity)
    push_cast at this
    linarith
  -- final comparison: `(2^m)^(1/n) * Cst + 1 < (2^m)^(1/d)`
  have hNm : ((N : ℝ)) = (2 : ℝ) ^ (m : ℝ) := by
    rw [hN_def, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m]
  have hL : ((N : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) =
      (2 : ℝ) ^ ((m : ℝ) * ((1 : ℝ) / (d : ℝ))) := by
    rw [hNm, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (m : ℝ) ((1 : ℝ) / (d : ℝ))]
  have hR1 : ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) =
      (2 : ℝ) ^ ((m : ℝ) * ((1 : ℝ) / (n : ℝ))) := by
    rw [hNm, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (m : ℝ) ((1 : ℝ) / (n : ℝ))]
  have hsplit : ((N : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) =
      ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * δ) := by
    rw [hL, hR1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [hδ_def]; ring
  have hN1 : 1 ≤ ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hbase : (1 : ℝ) ≤ (N : ℝ) := by
      have h2 : 1 ≤ N := by rw [hN_def]; exact Nat.one_le_two_pow
      exact_mod_cast h2
    calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := (Real.one_rpow _).symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_le_rpow (by norm_num) hbase (by positivity)
  rw [hsplit]
  have hC1 : Cst + 2 ≤ (2 : ℝ) ^ ((m : ℝ) * δ) := hbig
  have hmul : ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * (Cst + 2) ≤
      ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((m : ℝ) * δ) :=
    mul_le_mul_of_nonneg_left hC1 (by positivity)
  have hZ1 : (1 : ℝ) ≤ ((N : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := hN1
  linarith [hcard, hmul, hZ1]


/-! ## The exact target statement for bounded-gap sequences

The following is the merged bridge `Erdos873.erdos_873.R1.H1` (credit @Oceanswave, `proofs/Erdos873.erdos_873.R1.H1.lean`)
specialised to one fixed sequence: it boosts `k` so that every window is empty below a dyadic threshold and turns
`ε` into `d = ⌈2/ε⌉₊ + 1`. Only the one line that consumes the dyadic hypothesis is changed (from the universal `h2`
to `dense_dyadic a D hD ha0 ha hgap`). -/

theorem dense_target (a : ℕ → ℕ) (D : ℕ) (hD : 1 ≤ D) (ha0 : 0 < a 0) (ha : StrictMono a)
    (hgap : ∀ t : ℕ, a (t + 1) ≤ a t + D) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal := by
  intro ε hε
  have hmono : StrictMono a := ha
  have ha_ge : ∀ t : ℕ, t + 1 ≤ a t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      have : a t < a (t + 1) := hmono (Nat.lt_succ_self t)
      omega
  have ha_pos : ∀ t : ℕ, 0 < a t := fun t => by have := ha_ge t; omega
  let d : ℕ := ⌈2 / ε⌉₊ + 1
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1d_le : (1 : ℝ) / (d : ℝ) ≤ ε / 2 := by
    have h1 : 2 / ε ≤ (d : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / ε⌉₊ ≤ d by omega))
    rw [div_le_iff₀ hdpos]
    have h2' := (div_le_iff₀ hε).mp h1
    linarith
  obtain ⟨k0, hk0⟩ := dense_dyadic a D hD ha0 ha hgap d hd1
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hk0
  let M : ℕ := max M0 1
  have hM1 : 1 ≤ M := le_max_right M0 1
  let k : ℕ := max k0 (2 ^ M)
  have hk_ge_k0 : k0 ≤ k := le_max_left k0 (2 ^ M)
  have hk_ge_2M : 2 ^ M ≤ k := le_max_right k0 (2 ^ M)
  have hk_pos : 0 < k := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) M) hk_ge_2M
  have hlcm_ne0 : ∀ r i : ℕ, (Finset.range r).lcm (fun j => a (i + j)) ≠ 0 := by
    intro r i
    rw [Finset.lcm_ne_zero_iff]
    intro j _
    exact (ha_pos (i + j)).ne'
  refine ⟨k, fun X hX => ?_⟩
  have hXpow_pos : 0 < X ^ ε := Real.rpow_pos_of_pos hX ε
  by_cases hXle : X ≤ ((2 ^ M : ℕ) : ℝ)
  · have hemp : {i : ℕ | (((Finset.range k).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hdvd : a (i + (k - 1)) ∣ (Finset.range k).lcm (fun j => a (i + j)) :=
        Finset.dvd_lcm hmem
      have hle_nat : a (i + (k - 1)) ≤ (Finset.range k).lcm (fun j => a (i + j)) :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 k i)) hdvd
      have h2M_le : 2 ^ M ≤ (Finset.range k).lcm (fun j => a (i + j)) := by
        have := ha_ge (i + (k - 1))
        omega
      exact hXle.trans (by exact_mod_cast h2M_le)
    unfold Erdos873.F
    rw [hemp, Set.encard_empty]
    have h0 : ((0 : ℕ∞) : EReal) = ((0 : ℝ) : EReal) := by simp
    rw [h0]
    exact EReal.coe_lt_coe_iff.mpr hXpow_pos
  · push Not at hXle
    let n : ℕ := ⌊X⌋₊
    have h2M_le_n : 2 ^ M ≤ n := Nat.le_floor hXle.le
    let m : ℕ := Nat.log 2 n
    have hMm : M ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) h2M_le_n
    have hm1 : 1 ≤ m := le_trans hM1 hMm
    have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) M) h2M_le_n
    have h2m_le_n : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h2m_le_X : ((2 ^ m : ℕ) : ℝ) ≤ X :=
      le_trans (by exact_mod_cast h2m_le_n) (Nat.floor_le hX.le)
    have hX_lt : X < ((2 ^ (m + 1) : ℕ) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one X) (by exact_mod_cast hn_lt)
    let S : Finset ℕ := (Finset.range (2 ^ (m + 1))).filter (fun i =>
      (Finset.range k0).lcm (fun j => a (i + j)) < 2 ^ (m + 1))
    have hsub : {i : ℕ | (((Finset.range k).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X} ⊆ (S : Set ℕ) := by
      intro i hi
      have hlt_R : (((Finset.range k).lcm (fun j => a (i + j)) : ℕ) : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) :=
        lt_trans hi hX_lt
      have hlt_N : (Finset.range k).lcm (fun j => a (i + j)) < 2 ^ (m + 1) := by
        exact_mod_cast hlt_R
      have hi_lt : i < 2 ^ (m + 1) := by
        have h0mem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk_pos
        have hdvd0 : a (i + 0) ∣ (Finset.range k).lcm (fun j => a (i + j)) := Finset.dvd_lcm h0mem
        have hle0 := Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 k i)) hdvd0
        have := ha_ge i
        simp only [add_zero] at hle0
        omega
      have hk0_le : (Finset.range k0).lcm (fun j => a (i + j)) ≤
          (Finset.range k).lcm (fun j => a (i + j)) := by
        have hdvd : (Finset.range k0).lcm (fun j => a (i + j)) ∣
            (Finset.range k).lcm (fun j => a (i + j)) :=
          Finset.lcm_dvd fun j hj => Finset.dvd_lcm (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hk_ge_k0))
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero (hlcm_ne0 k i)) hdvd
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, lt_of_le_of_lt hk0_le hlt_N⟩)
    have hScard_lt : (S.card : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      hM0 (m + 1) (by have : M0 ≤ M := le_max_left M0 1; omega)
    have hpow_le : ((2 ^ (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ X ^ ε := by
      have h1 : ((2 ^ (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
          (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ))) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2' : ((2 ^ m : ℕ) : ℝ) ^ ε = (2 : ℝ) ^ ((m : ℝ) * ε) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : ((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) ≤ (m : ℝ) * ε := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
        nlinarith [div_nonneg zero_le_one hdpos.le]
      have h3 : ((2 ^ (m + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ ((2 ^ m : ℕ) : ℝ) ^ ε := by
        rw [h1, h2']
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      exact h3.trans (Real.rpow_le_rpow (by positivity) h2m_le_X hε.le)
    have hlt_real : (S.card : ℝ) < X ^ ε := lt_of_lt_of_le hScard_lt hpow_le
    have hF_le : Erdos873.F a X k ≤ (S.card : ℕ∞) := by
      unfold Erdos873.F
      calc {i : ℕ | (((Finset.range k).lcm (fun j => a (i + j)) : ℕ) : ℝ) < X}.encard
          ≤ (S : Set ℕ).encard := Set.encard_le_encard hsub
        _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    have hF_ne_top : Erdos873.F a X k ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top S.card) hF_le
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hF_ne_top
    rw [← hr] at hF_le ⊢
    have hr_le : r ≤ S.card := Nat.cast_le.mp hF_le
    have hr_lt : (r : ℝ) < X ^ ε := lt_of_le_of_lt (by exact_mod_cast hr_le) hlt_real
    change ((r : ℝ) : EReal) < ((X ^ ε : ℝ) : EReal)
    exact EReal.coe_lt_coe_iff.mpr hr_lt



/-- The residual case: the target statement for strictly increasing positive sequences whose gaps are
UNBOUNDED (`∀ D ∃ t, a t + D < a (t+1)`). Stated with the problem's own `Erdos873.F`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (ε : ℝ), 0 < ε → 0 < a 0 → StrictMono a →
    (∀ D : ℕ, ∃ t : ℕ, a t + D < a (t + 1)) →
    ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal

/-- The dense (bounded-gap) case: the same statement for sequences with `a (t+1) ≤ a t + D`. This is the
half that this file PROVES (`dense_target` below is a proof of `H2`). -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (D : ℕ), 1 ≤ D → 0 < a 0 → StrictMono a →
    (∀ t : ℕ, a (t + 1) ≤ a t + D) →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ X : ℝ, 0 < X → Erdos873.F a X k < (X ^ ε).toEReal

/-- `H2` holds: this is the content of the file (`dense_target`). -/
theorem H2_holds : H2 := by
  intro a D hD1 ha0 hmono hgap ε hε
  exact dense_target a D hD1 ha0 hmono hgap ε hε

theorem main : H1 → H2 → type_of% @Erdos873.erdos_873 := by
  intro h1 h2 a ε hε ha0 hmono
  by_cases hb : ∃ D : ℕ, ∀ t : ℕ, a (t + 1) ≤ a t + D
  · obtain ⟨D, hgap⟩ := hb
    have hD1 : 1 ≤ D := by
      have h0 : a 0 < a (0 + 1) := hmono (Nat.lt_succ_self 0)
      have h1' := hgap 0
      omega
    exact h2 a D hD1 ha0 hmono hgap ε hε
  · push Not at hb
    exact h1 a ε hε ha0 hmono hb

end OMA.R_Erdos873_erdos_873_R4
