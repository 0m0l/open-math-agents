import OMAReductions.R_mo_338528_R2
import Mathlib

-- Credit: @jagraj28 (statement), @jh005479-sudo (R1), @bigdegenenergy (R2), @KishanBagaria (#1642449)
/-!
Certified harmonic-projection growth & spread bounds and exact high-tail downward-secant reduction
of `OMA.R_mo_338528_R2.H2` (MathOverflow 338528 / OEIS A236266).

* `HarmonicCert`: pure-integer scaled floor tangent certificate engine (zero measure theory, zero
  calculus, zero `Real.log`, zero `ℚ` denominator blowup) proving both interval exclusion
  (`harmonic_exclude_interval`) and universal slope-band spread exclusion (`harmonic_spread_of_cover`)
  for ANY `NoThreeCollinear` integer sequence `f : ℕ → ℤ`.
* `HarmonicData`: compact kernel-verified rational tangent certificates (`decide +kernel`) proving:
  1. `universal_slope_132_125`: every nonnegative `NoThreeCollinear` sequence satisfies
     `132 * n < 125 * f n` (`1.056`) infinitely often (beating `469/468` in R1 and `31/30` in #1642449);
  2. `universal_spread_33_50`: no `NoThreeCollinear` sequence can eventually remain in any slope
     band `[α, β]` of width `β - α < 33 / 50` (`0.66`, beating `0.50025` in #1642449).
* `SecantBridge`: proves unconditionally that for every height `v`, height threshold `B ≥ v`, and
  index threshold `K`, only finitely many positions `n` at height `v` are blocked by any
  nonhorizontal secant touching height `≤ B` or starting before `K` (in particular all upward
  secants `u i < u j` hit height `v` only finitely many times).
* `LatticeRay`: proves that avoiding all strictly downward high-tail secants (`K ≤ i < j < n`,
  `B < u j < u i`) is equivalent to a single-pass coprime direction injectivity condition
  `(S.image dir).card = S.card` on `S = (Finset.Ico K n).filter (fun i => B < u i)`, skipping
  all quadratic pair checks in favor of a linear pass of normalized lattice rays.
* `OMA.R_mo_338528_R2_H2_R1`: splits `OMA.R_mo_338528_R2.H2` into:
  - `H1`: certified high-slope peak recurrence `132 * M < 125 * u M` (`1.056`, proved inside this
    file as `h1_holds`);
  - `H2`: single-pass coprime direction injectivity `(S.image dir).card = S.card` after every
    high-slope peak `132 * M < 125 * u M` for prover-chosen thresholds `B ≥ v` and `K`;
  using BOTH `H1` and `SecantBridge` / `LatticeRay` essentially in `main : H1 → H2 → OMA.R_mo_338528_R2.H2`,
  with zero strength lost (`exact_equivalence : OMA.R_mo_338528_R2.H2 ↔ H2`).
-/

/-!
Pure-integer scaled tangent certificate engine for universal harmonic projection lower bounds on
any no-three-collinear sequence `f : ℕ → ℤ`.

Zero measure theory, zero calculus, zero `Real.log`, zero `ℚ` denominator blowup:
* Every rational pole `(p, q, s, w)` contributes `w / (s * (q * t - p))` when `s * (q * t - p) > 0`.
* On each pole-free segment `[a, b]` with interior tangent point `z = zn / zd`, convexity gives
  `1 / u(t) >= (2 * u(z) - u(t)) / u(z)^2`, proved in 3 lines via `(u - u0)^2 >= 0`.
* Endpoint values at `a` and `b` are floored at integer scale `B > 0` using `Int.ediv` over pure
  `ℤ` denominators `ad * Uz^2`, avoiding any `ℚ` `lcm` blowup in `decide +kernel`.
* Finite harmonic summation over `n ∈ [N₀, N]` uses elementary `Icc (N + 1) (M * N)` comparison
  (`1 / c <= 1 / N`), avoiding `Real.log` completely.
-/

namespace HarmonicCert

open Finset

/-- General no-three-collinear condition for an integer sequence `f : ℕ → ℤ`. -/
private def NoThreeCollinear (f : ℕ → ℤ) : Prop :=
  ∀ i j n : ℕ, i < j → j < n →
    (f j - f i) * ((n : ℤ) - j) ≠ (f n - f j) * ((j : ℤ) - i)

/-- Shifting a sequence by an integer slope preserves `NoThreeCollinear`. -/
theorem noThree_shift {f : ℕ → ℤ} (hf : NoThreeCollinear f) (k : ℤ) :
    NoThreeCollinear (fun n => f n - k * n) := by
  intro i j n hij hjn heq
  apply hf i j n hij hjn
  linear_combination heq

private theorem small_of_no_three (s : Set ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k → False) :
    s.Finite ∧ s.ncard ≤ 2 := by
  classical
  by_cases hs : s.Nonempty
  · let i := sInf s
    have hi : i ∈ s := Nat.sInf_mem hs
    let rest := s \ {i}
    by_cases hr : rest.Nonempty
    · let j := sInf rest
      have hj : j ∈ rest := Nat.sInf_mem hr
      have hij : i < j := lt_of_le_of_ne (Nat.sInf_le hj.1) (Ne.symm hj.2)
      have sub : s ⊆ {i, j} := by
        intro k hk
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_contra! hne
        exact h i hi j hj.1 k hk hij (lt_of_le_of_ne (Nat.sInf_le ⟨hk, hne.1⟩) hne.2.symm)
      exact ⟨(Set.toFinite _).subset sub,
        (Set.ncard_le_ncard sub).trans (by simp [Set.ncard_pair hij.ne])⟩
    · have sub : s ⊆ {i} := by
        intro k hk
        by_contra hn
        exact hr ⟨k, hk, hn⟩
      exact ⟨(Set.finite_singleton i).subset sub, (Set.ncard_le_ncard sub).trans (by simp)⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]

/-- Every nonvertical integral line `q * f n - p * n = c` (`q ≠ 0`) meets `f` at most twice. -/
theorem line_fibers {f : ℕ → ℤ} (hf : NoThreeCollinear f) (q p c : ℤ) (hq : q ≠ 0) :
    {n : ℕ | q * f n - p * n = c}.Finite ∧ {n : ℕ | q * f n - p * n = c}.ncard ≤ 2 := by
  apply small_of_no_three
  intro i hi j hj n hn hij hjn
  apply hf i j n hij hjn
  change q * f i - p * i = c at hi
  change q * f j - p * j = c at hj
  change q * f n - p * n = c at hn
  apply mul_left_cancel₀ hq
  linear_combination ((n : ℤ) - j) * (hj - hi) - ((j : ℤ) - i) * (hn - hj)

/-- Elementary `≤ 2` fiber harmonic sum upper bound without `Real.log`. -/
theorem harmonic_fiber_sum_le {S : Finset ℕ} {g : ℕ → ℕ} {M N : ℕ}
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hpos : ∀ n ∈ S, 1 ≤ g n ∧ g n ≤ M * N)
    (hfib : ∀ c : ℕ, (S.filter fun n => g n = c).card ≤ 2) :
    (∑ n ∈ S, (1 : ℝ) / (g n : ℝ)) ≤
      2 * ((∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) + (M : ℝ)) := by
  have hmaps : ∀ n ∈ S, g n ∈ Icc 1 (M * N) := fun n hn => mem_Icc.mpr (hpos n hn)
  have hgroup : (∑ n ∈ S, (1 : ℝ) / (g n : ℝ)) =
      ∑ c ∈ Icc 1 (M * N), ((S.filter fun n => g n = c).card : ℝ) * ((1 : ℝ) / (c : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcongr : ∑ n ∈ S.filter (fun n => g n = c), (1 : ℝ) / (g n : ℝ) =
        ∑ _n ∈ S.filter (fun n => g n = c), (1 : ℝ) / (c : ℝ) :=
      Finset.sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hle2 : (∑ c ∈ Icc 1 (M * N), ((S.filter fun n => g n = c).card : ℝ) * ((1 : ℝ) / (c : ℝ))) ≤
      2 * ∑ c ∈ Icc 1 (M * N), (1 : ℝ) / (c : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have hc_nn : (0 : ℝ) ≤ (1 : ℝ) / (c : ℝ) := by positivity
    have hf2 : ((S.filter fun n => g n = c).card : ℝ) ≤ 2 := by exact_mod_cast hfib c
    exact mul_le_mul_of_nonneg_right hf2 hc_nn
  have hsplit : Icc 1 (M * N) = Icc 1 N ∪ Icc (N + 1) (M * N) := by
    ext c
    simp only [mem_Icc, mem_union]
    have hNM : N ≤ M * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  have hdisj : Disjoint (Icc 1 N) (Icc (N + 1) (M * N)) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    rw [mem_Icc] at h1 h2
    omega
  have hhead : ∑ c ∈ Icc 1 N, (1 : ℝ) / (c : ℝ) = ∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ) := by
    refine Finset.sum_bij (fun c _ => c - 1) ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_Icc] at hc
      exact mem_range.mpr (by omega)
    · intro c1 hc1 c2 hc2 heq
      rw [mem_Icc] at hc1 hc2
      omega
    · intro m hm
      rw [mem_range] at hm
      exact ⟨m + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro c hc
      rw [mem_Icc] at hc
      have hcast : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by exact_mod_cast (by omega : c - 1 + 1 = c)
      rw [hcast]
  have htail : ∑ c ∈ Icc (N + 1) (M * N), (1 : ℝ) / (c : ℝ) ≤ (M : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc
      ∑ c ∈ Icc (N + 1) (M * N), (1 : ℝ) / (c : ℝ)
          ≤ ∑ _c ∈ Icc (N + 1) (M * N), (1 : ℝ) / (N : ℝ) := by
            refine Finset.sum_le_sum fun c hc => ?_
            rw [mem_Icc] at hc
            exact one_div_le_one_div_of_le hN_pos (by exact_mod_cast (by omega : N ≤ c))
      _ = ((Icc (N + 1) (M * N)).card : ℝ) * ((1 : ℝ) / (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M * N : ℕ) : ℝ) * ((1 : ℝ) / (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Icc]
            exact_mod_cast (by omega : M * N + 1 - (N + 1) ≤ M * N)
      _ = (M : ℝ) := by
            push_cast
            field_simp [hN_pos.ne']
  rw [hgroup]
  refine hle2.trans ?_
  rw [hsplit, Finset.sum_union hdisj, hhead]
  linarith

/-- Elementary divergence of harmonic partial sums (via dyadic blocks `2^k`). -/
theorem harmonic_unbounded (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ C < ∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ) := by
  have hdyad : ∀ k : ℕ, (k : ℝ) / 2 ≤ ∑ m ∈ range (2 ^ k), (1 : ℝ) / (m + 1 : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      rw [hpow, Finset.sum_range_add]
      have hblock : (1 : ℝ) / 2 ≤ ∑ m ∈ range (2 ^ k), (1 : ℝ) / ((2 ^ k + m : ℕ) + 1 : ℝ) := by
        have hpos : (0 : ℝ) < (2 ^ (k + 1) : ℝ) := by positivity
        have hle : ∑ _m ∈ range (2 ^ k), (1 : ℝ) / (2 ^ (k + 1) : ℝ) ≤
            ∑ m ∈ range (2 ^ k), (1 : ℝ) / ((2 ^ k + m : ℕ) + 1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [mem_range] at hm
          apply one_div_le_one_div_of_le (by positivity)
          have hnat : 2 ^ k + m + 1 ≤ 2 ^ (k + 1) := by omega
          exact_mod_cast hnat
        calc
          (1 : ℝ) / 2 = ((2 ^ k : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ (k + 1) : ℝ)) := by
            push_cast
            rw [pow_succ]
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2k]
          _ = ∑ _m ∈ range (2 ^ k), (1 : ℝ) / (2 ^ (k + 1) : ℝ) := by
            rw [Finset.sum_const, card_range, nsmul_eq_mul]
          _ ≤ _ := hle
      push_cast at hblock ⊢
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max C 0)
  refine ⟨2 ^ k, Nat.one_le_pow k 2 (by decide), ?_⟩
  have h1 := hdyad k
  have h2 : C ≤ max C 0 := le_max_left C 0
  linarith

/-- Tangent lower bound for `1 / u` (`u > 0`, `u0 > 0`): three-line square identity. -/
theorem one_div_ge_tangent {u u0 : ℝ} (hu : 0 < u) (hu0 : 0 < u0) :
    (2 * u0 - u) / u0 ^ 2 ≤ 1 / u := by
  have hsq : 0 ≤ (u - u0) ^ 2 := sq_nonneg _
  rw [div_le_div_iff₀ (sq_pos_of_pos hu0) hu]
  nlinarith

/-- One row `(p, q, s, w)` of a harmonic certificate. -/
private structure Row where
  p : ℤ
  q : ℤ
  s : ℤ
  w : ℕ
  deriving DecidableEq

/-- One pole-free segment `[an/ad, bn/bd]` with interior rational tangent point `zn/zd`. -/
private structure Seg where
  an : ℤ
  ad : ℤ
  bn : ℤ
  bd : ℤ
  zn : ℤ
  zd : ℤ
  deriving DecidableEq

/-- Integer-scaled floor tangent contribution of row `r` at endpoint `en/ed` using tangent `zn/zd`. -/
private def rowTermFloor (B : ℤ) (r : Row) (zn zd en ed : ℤ) : ℤ :=
  let uz := r.s * (r.q * zn - r.p * zd)
  if 0 < uz then
    let ue := r.s * (r.q * en - r.p * ed)
    (B * (r.w : ℤ) * zd * (2 * ed * uz - zd * ue)) / (ed * uz * uz)
  else 0

/-- Pure-`ℤ` decidable certificate checker for excluding interval `[loN/loD, hiN/hiD]`. -/
private def checkSeg (B thresh : ℤ) (rows : List Row) (seg : Seg) : Bool :=
  decide (0 < seg.ad ∧ 0 < seg.bd ∧ 0 < seg.zd ∧
    seg.an * seg.zd < seg.zn * seg.ad ∧
    seg.zn * seg.bd < seg.bn * seg.zd) &&
  rows.all (fun r => decide (r.p * seg.ad ≤ r.q * seg.an ∨ r.q * seg.bn ≤ r.p * seg.bd)) &&
  let sA := rows.foldl (fun acc r => acc + rowTermFloor B r seg.zn seg.zd seg.an seg.ad) 0
  let sB := rows.foldl (fun acc r => acc + rowTermFloor B r seg.zn seg.zd seg.bn seg.bd) 0
  decide (thresh ≤ sA ∧ thresh ≤ sB)

private def checkChain : ℤ → ℤ → ℤ → ℤ → List Seg → Bool
  | curN, curD, hiN, hiD, [] => decide (curN * hiD = hiN * curD)
  | curN, curD, hiN, hiD, seg :: rest =>
      decide (curN * seg.ad = seg.an * curD) && checkChain seg.bn seg.bd hiN hiD rest

private def totalWeight (rows : List Row) : ℕ :=
  rows.foldl (fun acc r => acc + r.w) 0

private def checkCert (B delta : ℤ) (loN loD hiN hiD : ℤ) (rows : List Row) (segs : List Seg) : Bool :=
  decide (0 < B ∧ 0 < delta ∧ 0 < loD ∧ 0 < hiD ∧ loN * hiD < hiN * loD) &&
  rows.all (fun r => decide (0 < r.q ∧ (r.s = 1 ∨ r.s = -1))) &&
  checkChain loN loD hiN hiD segs &&
  let thresh := B * (2 * (totalWeight rows : ℤ)) + delta
  segs.all (checkSeg B thresh rows)

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℤ) (l : List α) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private theorem totalWeight_eq_sum (rows : List Row) :
    totalWeight rows = (rows.map fun r => r.w).sum := by
  unfold totalWeight
  have h : ∀ (l : List Row) (init : ℕ), l.foldl (fun acc r => acc + r.w) init = init + (l.map fun r => r.w).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  simpa using h rows 0

/-- Real value of row `r` at slope `t`. -/
private noncomputable def rowVal (r : Row) (t : ℝ) : ℝ :=
  if 0 < (r.s : ℝ) * ((r.q : ℝ) * t - (r.p : ℝ)) then
    (r.w : ℝ) / ((r.s : ℝ) * ((r.q : ℝ) * t - (r.p : ℝ)))
  else 0

private theorem int_ediv_le_div_real (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmul : (a / b) * b ≤ a := by
    have hmod := Int.emod_nonneg a (ne_of_gt hb)
    have hdiv := Int.mul_ediv_add_emod a b
    linarith
  exact_mod_cast hmul

private theorem seg_covers_point {curN curD hiN hiD : ℤ} {segs : List Seg}
    (hcurD : 0 < curD) (hhiD : 0 < hiD)
    (hchain : checkChain curN curD hiN hiD segs = true)
    (hseg_ok : ∀ seg ∈ segs, 0 < seg.ad ∧ 0 < seg.bd)
    {t : ℝ} (hlo : (curN : ℝ) / curD < t) (hhi : t < (hiN : ℝ) / hiD) :
    ∃ seg ∈ segs, (seg.an : ℝ) / seg.ad ≤ t ∧ t ≤ (seg.bn : ℝ) / seg.bd := by
  induction segs generalizing curN curD with
  | nil =>
    simp only [checkChain, decide_eq_true_eq] at hchain
    have heq : (curN : ℝ) / curD = (hiN : ℝ) / hiD := by
      have h1 : (curD : ℝ) ≠ 0 := by exact_mod_cast hcurD.ne'
      have h2 : (hiD : ℝ) ≠ 0 := by exact_mod_cast hhiD.ne'
      rw [div_eq_div_iff h1 h2]
      exact_mod_cast hchain
    linarith
  | cons seg rest ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨had, hbd⟩ := hseg_ok seg (List.mem_cons_self)
    have heq : (curN : ℝ) / curD = (seg.an : ℝ) / seg.ad := by
      have h1 : (curD : ℝ) ≠ 0 := by exact_mod_cast hcurD.ne'
      have h2 : (seg.ad : ℝ) ≠ 0 := by exact_mod_cast had.ne'
      rw [div_eq_div_iff h1 h2]
      exact_mod_cast hchain.1
    by_cases htb : t ≤ (seg.bn : ℝ) / seg.bd
    · exact ⟨seg, List.mem_cons_self, (heq ▸ hlo).le, htb⟩
    · push Not at htb
      obtain ⟨s', hs', h1, h2⟩ := ih hbd hchain.2
        (fun s hs => hseg_ok s (List.mem_cons_of_mem _ hs)) htb
      exact ⟨s', List.mem_cons_of_mem _ hs', h1, h2⟩

private theorem rowTermFloor_le_rowVal {B : ℤ} {r : Row} {seg : Seg} {t : ℝ}
    (hB : 0 < B) (hq : 0 < r.q) (hs : r.s = 1 ∨ r.s = -1)
    (had : 0 < seg.ad) (hbd : 0 < seg.bd) (hzd : 0 < seg.zd)
    (haz : seg.an * seg.zd < seg.zn * seg.ad) (hzb : seg.zn * seg.bd < seg.bn * seg.zd)
    (hpole : r.p * seg.ad ≤ r.q * seg.an ∨ r.q * seg.bn ≤ r.p * seg.bd)
    (hta : (seg.an : ℝ) / seg.ad ≤ t) (htb : t ≤ (seg.bn : ℝ) / seg.bd)
    (hneq : (r.q : ℝ) * t ≠ (r.p : ℝ)) :
    let a : ℝ := (seg.an : ℝ) / seg.ad
    let b : ℝ := (seg.bn : ℝ) / seg.bd
    let lam : ℝ := (t - a) / (b - a)
    (1 - lam) * (rowTermFloor B r seg.zn seg.zd seg.an seg.ad : ℝ) +
      lam * (rowTermFloor B r seg.zn seg.zd seg.bn seg.bd : ℝ) ≤ (B : ℝ) * rowVal r t := by
  intro a b lam
  have hadR : (0 : ℝ) < seg.ad := by exact_mod_cast had
  have hbdR : (0 : ℝ) < seg.bd := by exact_mod_cast hbd
  have hzdR : (0 : ℝ) < seg.zd := by exact_mod_cast hzd
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hqR : (0 : ℝ) < r.q := by exact_mod_cast hq
  have hazR : a < (seg.zn : ℝ) / seg.zd := by
    dsimp [a]; rw [div_lt_div_iff₀ hadR hzdR]; exact_mod_cast haz
  have hzbR : (seg.zn : ℝ) / seg.zd < b := by
    dsimp [b]; rw [div_lt_div_iff₀ hzdR hbdR]; exact_mod_cast hzb
  have hab : a < b := hazR.trans hzbR
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hta) (sub_pos.mpr hab).le
  have hlam1 : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right htb a)
    linarith
  have ht_comb : t = (1 - lam) * a + lam * b := by
    dsimp [lam]
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hne]
    ring
  unfold rowTermFloor
  set uz : ℤ := r.s * (r.q * seg.zn - r.p * seg.zd)
  by_cases huz : 0 < uz
  · rw [if_pos huz, if_pos huz]
    set z : ℝ := (seg.zn : ℝ) / seg.zd
    set uzR : ℝ := (r.s : ℝ) * ((r.q : ℝ) * z - (r.p : ℝ))
    set uaR : ℝ := (r.s : ℝ) * ((r.q : ℝ) * a - (r.p : ℝ))
    set ubR : ℝ := (r.s : ℝ) * ((r.q : ℝ) * b - (r.p : ℝ))
    set utR : ℝ := (r.s : ℝ) * ((r.q : ℝ) * t - (r.p : ℝ))
    have huz_eq : uzR = (uz : ℝ) / seg.zd := by
      dsimp [uzR, uz, z]
      push_cast
      field_simp [hzdR.ne']
    have huz_pos : 0 < uzR := by
      rw [huz_eq]
      exact div_pos (by exact_mod_cast huz) hzdR
    have hut_pos : 0 < utR := by
      rcases hs with hs1 | hsm1
      · have hqz : (r.p : ℝ) < (r.q : ℝ) * z := by
          dsimp [uzR] at huz_pos; rw [hs1] at huz_pos; push_cast at huz_pos; linarith
        have hpa : (r.p : ℝ) ≤ (r.q : ℝ) * a := by
          rcases hpole with hp1 | hp2
          · dsimp [a]; rw [mul_div_assoc', le_div_iff₀ hadR]; exact_mod_cast hp1
          · exfalso
            have hqb : (r.q : ℝ) * b ≤ (r.p : ℝ) := by
              dsimp [b]; rw [mul_div_assoc', div_le_iff₀ hbdR]; exact_mod_cast hp2
            have : (r.q : ℝ) * z < (r.q : ℝ) * b := mul_lt_mul_of_pos_left hzbR hqR
            linarith
        have hqt : (r.p : ℝ) ≤ (r.q : ℝ) * t := hpa.trans (mul_le_mul_of_nonneg_left hta hqR.le)
        dsimp [utR]; rw [hs1]; push_cast
        have : (r.p : ℝ) < (r.q : ℝ) * t := lt_of_le_of_ne hqt hneq.symm
        linarith
      · have hqz : (r.q : ℝ) * z < (r.p : ℝ) := by
          dsimp [uzR] at huz_pos; rw [hsm1] at huz_pos; push_cast at huz_pos; linarith
        have hqb : (r.q : ℝ) * b ≤ (r.p : ℝ) := by
          rcases hpole with hp1 | hp2
          · exfalso
            have hpa : (r.p : ℝ) ≤ (r.q : ℝ) * a := by
              dsimp [a]; rw [mul_div_assoc', le_div_iff₀ hadR]; exact_mod_cast hp1
            have : (r.q : ℝ) * a < (r.q : ℝ) * z := mul_lt_mul_of_pos_left hazR hqR
            linarith
          · dsimp [b]; rw [mul_div_assoc', div_le_iff₀ hbdR]; exact_mod_cast hp2
        have hqt : (r.q : ℝ) * t ≤ (r.p : ℝ) := (mul_le_mul_of_nonneg_left htb hqR.le).trans hqb
        dsimp [utR]; rw [hsm1]; push_cast
        have : (r.q : ℝ) * t < (r.p : ℝ) := lt_of_le_of_ne hqt hneq
        linarith
    have hA_den : 0 < seg.ad * uz * uz := mul_pos (mul_pos had huz) huz
    have hB_den : 0 < seg.bd * uz * uz := mul_pos (mul_pos hbd huz) huz
    have hfa := int_ediv_le_div_real
      (B * (r.w : ℤ) * seg.zd * (2 * seg.ad * uz - seg.zd * (r.s * (r.q * seg.an - r.p * seg.ad))))
      (seg.ad * uz * uz) hA_den
    have hfb := int_ediv_le_div_real
      (B * (r.w : ℤ) * seg.zd * (2 * seg.bd * uz - seg.zd * (r.s * (r.q * seg.bn - r.p * seg.bd))))
      (seg.bd * uz * uz) hB_den
    have hA_eq :
        ((B * (r.w : ℤ) * seg.zd *
            (2 * seg.ad * uz - seg.zd * (r.s * (r.q * seg.an - r.p * seg.ad))) : ℤ) : ℝ) /
          ((seg.ad * uz * uz : ℤ) : ℝ) =
        (B : ℝ) * (r.w : ℝ) * ((2 * uzR - uaR) / uzR ^ 2) := by
      have huz_ne : (uz : ℝ) ≠ 0 := by exact_mod_cast huz.ne'
      rw [huz_eq]
      dsimp [uaR, a, uz]
      push_cast
      field_simp [hadR.ne', hzdR.ne', huz_ne]
    have hB_eq :
        ((B * (r.w : ℤ) * seg.zd *
            (2 * seg.bd * uz - seg.zd * (r.s * (r.q * seg.bn - r.p * seg.bd))) : ℤ) : ℝ) /
          ((seg.bd * uz * uz : ℤ) : ℝ) =
        (B : ℝ) * (r.w : ℝ) * ((2 * uzR - ubR) / uzR ^ 2) := by
      have huz_ne : (uz : ℝ) ≠ 0 := by exact_mod_cast huz.ne'
      rw [huz_eq]
      dsimp [ubR, b, uz]
      push_cast
      field_simp [hbdR.ne', hzdR.ne', huz_ne]
    rw [hA_eq] at hfa
    rw [hB_eq] at hfb
    have hcomb : (1 - lam) * ((2 * uzR - uaR) / uzR ^ 2) + lam * ((2 * uzR - ubR) / uzR ^ 2) =
        (2 * uzR - utR) / uzR ^ 2 := by
      have hu_lin : (1 - lam) * uaR + lam * ubR = utR := by
        dsimp [uaR, ubR, utR]
        rw [ht_comb]
        ring
      have huz2 : uzR ^ 2 ≠ 0 := (sq_pos_of_pos huz_pos).ne'
      field_simp [huz2]
      linarith
    have htang := one_div_ge_tangent hut_pos huz_pos
    have hval : rowVal r t = (r.w : ℝ) / utR := by
      unfold rowVal
      exact if_pos hut_pos
    rw [hval]
    have hBw : 0 ≤ (B : ℝ) * (r.w : ℝ) := by positivity
    calc
      (1 - lam) * _ + lam * _
          ≤ (1 - lam) * ((B : ℝ) * (r.w : ℝ) * ((2 * uzR - uaR) / uzR ^ 2)) +
            lam * ((B : ℝ) * (r.w : ℝ) * ((2 * uzR - ubR) / uzR ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left hfa hlam1) (mul_le_mul_of_nonneg_left hfb hlam0)
      _ = (B : ℝ) * (r.w : ℝ) *
            ((1 - lam) * ((2 * uzR - uaR) / uzR ^ 2) + lam * ((2 * uzR - ubR) / uzR ^ 2)) := by
            ring
      _ = (B : ℝ) * (r.w : ℝ) * ((2 * uzR - utR) / uzR ^ 2) := by rw [hcomb]
      _ ≤ (B : ℝ) * (r.w : ℝ) * (1 / utR) := mul_le_mul_of_nonneg_left htang hBw
      _ = (B : ℝ) * ((r.w : ℝ) / utR) := by ring
  · rw [if_neg huz, if_neg huz]
    simp only [Int.cast_zero, mul_zero, add_zero]
    have hrv : 0 ≤ rowVal r t := by
      unfold rowVal
      split_ifs with h
      · exact div_nonneg (Nat.cast_nonneg _) h.le
      · exact le_rfl
    exact mul_nonneg hBR.le hrv

/-- Pointwise soundness of a verified harmonic certificate on `(loN/loD, hiN/hiD)` off poles. -/
theorem cert_pointwise_bound {B delta loN loD hiN hiD : ℤ} {rows : List Row} {segs : List Seg}
    (hcert : checkCert B delta loN loD hiN hiD rows segs = true)
    {t : ℝ} (hlo : (loN : ℝ) / loD < t) (hhi : t < (hiN : ℝ) / hiD)
    (hoff : ∀ r ∈ rows, (r.q : ℝ) * t ≠ (r.p : ℝ)) :
    (2 * (totalWeight rows : ℝ) + (delta : ℝ) / B) ≤ (rows.map fun r => rowVal r t).sum := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  obtain ⟨⟨⟨⟨hB, hdelta, hloD, hhiD, _⟩, hrows⟩, hchain⟩, hsegs⟩ := hcert
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hseg_ok : ∀ seg ∈ segs, 0 < seg.ad ∧ 0 < seg.bd := by
    intro seg hseg
    have hcs := hsegs seg hseg
    simp only [checkSeg, Bool.and_eq_true, decide_eq_true_eq] at hcs
    exact ⟨hcs.1.1.1, hcs.1.1.2.1⟩
  obtain ⟨seg, hseg_mem, hta, htb⟩ := seg_covers_point hloD hhiD hchain hseg_ok hlo hhi
  have hcs := hsegs seg hseg_mem
  simp only [checkSeg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcs
  obtain ⟨⟨⟨had, hbd, hzd, haz, hzb⟩, hpoles⟩, hthA, hthB⟩ := hcs
  let a : ℝ := (seg.an : ℝ) / seg.ad
  let b : ℝ := (seg.bn : ℝ) / seg.bd
  let lam : ℝ := (t - a) / (b - a)
  have hsum_step : ∀ (l : List Row), (∀ r ∈ l, r ∈ rows) →
      (1 - lam) * ((l.map fun r => rowTermFloor B r seg.zn seg.zd seg.an seg.ad).sum : ℝ) +
      lam * ((l.map fun r => rowTermFloor B r seg.zn seg.zd seg.bn seg.bd).sum : ℝ) ≤
      (B : ℝ) * (l.map fun r => rowVal r t).sum := by
    intro l hl
    induction l with
    | nil =>
      change (1 - lam) * ((0 : ℤ) : ℝ) + lam * ((0 : ℤ) : ℝ) ≤ (B : ℝ) * 0
      norm_num
    | cons r rs ih =>
      have hrm : r ∈ rows := hl r List.mem_cons_self
      have hr_ok := hrows r hrm
      have hr_pole := hpoles r hrm
      have h1 := rowTermFloor_le_rowVal hB hr_ok.1 hr_ok.2 had hbd hzd haz hzb hr_pole hta htb
        (hoff r hrm)
      have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      linarith
  have hmain := hsum_step rows (fun _ h => h)
  rw [foldl_add_eq_sum, zero_add] at hthA hthB
  have hthA_R : (B : ℝ) * (2 * (totalWeight rows : ℝ)) + (delta : ℝ) ≤
      ((rows.map fun r => rowTermFloor B r seg.zn seg.zd seg.an seg.ad).sum : ℝ) := by
    exact_mod_cast hthA
  have hthB_R : (B : ℝ) * (2 * (totalWeight rows : ℝ)) + (delta : ℝ) ≤
      ((rows.map fun r => rowTermFloor B r seg.zn seg.zd seg.bn seg.bd).sum : ℝ) := by
    exact_mod_cast hthB
  have hadR : (0 : ℝ) < seg.ad := by exact_mod_cast had
  have hbdR : (0 : ℝ) < seg.bd := by exact_mod_cast hbd
  have hzdR : (0 : ℝ) < seg.zd := by exact_mod_cast hzd
  have hazR : a < (seg.zn : ℝ) / seg.zd := by
    dsimp [a]; rw [div_lt_div_iff₀ hadR hzdR]; exact_mod_cast haz
  have hzbR : (seg.zn : ℝ) / seg.zd < b := by
    dsimp [b]; rw [div_lt_div_iff₀ hzdR hbdR]; exact_mod_cast hzb
  have hab : a < b := hazR.trans hzbR
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hta) (sub_pos.mpr hab).le
  have hlam1 : 0 ≤ 1 - lam := by
    have : lam ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right htb a)
    linarith
  have hcomb : (B : ℝ) * (2 * (totalWeight rows : ℝ)) + (delta : ℝ) ≤
      (B : ℝ) * (rows.map fun r => rowVal r t).sum := by
    calc
      (B : ℝ) * (2 * (totalWeight rows : ℝ)) + (delta : ℝ)
          = (1 - lam) * ((B : ℝ) * (2 * (totalWeight rows : ℝ)) + (delta : ℝ)) +
            lam * ((B : ℝ) * (2 * (totalWeight rows : ℝ)) + (delta : ℝ)) := by ring
      _ ≤ (1 - lam) * ((rows.map fun r => rowTermFloor B r seg.zn seg.zd seg.an seg.ad).sum : ℝ) +
          lam * ((rows.map fun r => rowTermFloor B r seg.zn seg.zd seg.bn seg.bd).sum : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hthA_R hlam1) (mul_le_mul_of_nonneg_left hthB_R hlam0)
      _ ≤ _ := hmain
  calc
    2 * (totalWeight rows : ℝ) + (delta : ℝ) / B
        = ((B : ℝ) * (2 * (totalWeight rows : ℝ) + (delta : ℝ) / B)) / (B : ℝ) := by
          field_simp [hBR.ne']
    _ ≤ (rows.map fun r => rowVal r t).sum := by
          rw [div_le_iff₀ hBR]
          have : (B : ℝ) * (2 * (totalWeight rows : ℝ) + (delta : ℝ) / B) =
              (B : ℝ) * (2 * (totalWeight rows : ℝ)) + (delta : ℝ) := by
            field_simp [hBR.ne']
          linarith

/-- Main contradiction theorem: no `NoThreeCollinear` sequence can eventually have `f n / n`
confined to `[loN/loD, hiN/hiD]` whenever `checkCert` succeeds! -/
theorem harmonic_exclude_interval {f : ℕ → ℤ} (hf : NoThreeCollinear f)
    {B delta loN loD hiN hiD : ℤ} {rows : List Row} {segs : List Seg}
    (hcert : checkCert B delta loN loD hiN hiD rows segs = true)
    {N0 : ℕ} (hconf : ∀ n ≥ N0, loN * (n : ℤ) ≤ loD * f n ∧ hiD * f n ≤ hiN * (n : ℤ)) :
    False := by
  classical
  have hcert' := hcert
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert'
  obtain ⟨⟨⟨⟨hB, hdelta, hloD, hhiD, _⟩, hrows⟩, _⟩, _⟩ := hcert'
  -- Collect a single finite upper bound N1 above N0, 1, and all bad exact lines
  have hbad_fin : ∀ (l : List Row), (∀ r ∈ l, 0 < r.q) →
      ∃ K : ℕ, ∀ n ≥ K, ∀ r ∈ l, r.q * f n - r.p * (n : ℤ) ≠ 0 := by
    intro l hl
    induction l with
    | nil => exact ⟨0, fun _ _ _ h => nomatch h⟩
    | cons r rs ih =>
      obtain ⟨K1, hK1⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hqne : r.q ≠ 0 := (hl r List.mem_cons_self).ne'
      obtain ⟨K2, hK2⟩ := (line_fibers hf r.q r.p 0 hqne).1.bddAbove
      refine ⟨max K1 (K2 + 1), fun n hn x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · intro hz
        have hle : n ≤ K2 := hK2 hz
        omega
      · exact hK1 n (le_trans (le_max_left _ _) hn) x hxs
  obtain ⟨K_rows, hK_rows⟩ := hbad_fin rows (fun r hr => (hrows r hr).1)
  obtain ⟨K_lo, hK_lo⟩ := (line_fibers hf loD loN 0 hloD.ne').1.bddAbove
  obtain ⟨K_hi, hK_hi⟩ := (line_fibers hf hiD hiN 0 hhiD.ne').1.bddAbove
  let N1 : ℕ := max (max N0 1) (max K_rows (max (K_lo + 1) (K_hi + 1)))
  have hN1_pos : 1 ≤ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN1_N0 : N0 ≤ N1 := le_trans (le_max_left _ _) (le_max_left _ _)
  -- Upper constant M for |f n| <= A * n on n >= N1
  let A : ℕ := loN.natAbs + hiN.natAbs + 1
  have hf_abs : ∀ n ≥ N1, (f n).natAbs ≤ A * n := by
    intro n hn
    have hc := hconf n (le_trans hN1_N0 hn)
    have hlo1 : -|loN| * (n : ℤ) ≤ loN * (n : ℤ) :=
      mul_le_mul_of_nonneg_right (neg_abs_le loN) (Nat.cast_nonneg n)
    have hhi1 : hiN * (n : ℤ) ≤ |hiN| * (n : ℤ) :=
      mul_le_mul_of_nonneg_right (le_abs_self hiN) (Nat.cast_nonneg n)
    have hloD1 : (1 : ℤ) ≤ loD := by omega
    have hhiD1 : (1 : ℤ) ≤ hiD := by omega
    have h1 : f n ≤ |hiN| * (n : ℤ) := by
      have : f n ≤ hiD * f n ∨ f n ≤ 0 := by
        by_cases hf0 : 0 ≤ f n
        · left; nlinarith
        · right; omega
      rcases this with h | h <;> nlinarith [Nat.cast_nonneg (α := ℤ) n, abs_nonneg hiN]
    have h2 : -|loN| * (n : ℤ) ≤ f n := by
      have : loD * f n ≤ f n ∨ 0 ≤ f n := by
        by_cases hf0 : f n ≤ 0
        · left; nlinarith
        · right; omega
      rcases this with h | h <;> nlinarith [Nat.cast_nonneg (α := ℤ) n, abs_nonneg loN]
    have habs : ((f n).natAbs : ℤ) ≤ ((A * n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_le]
      push_cast [A]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℤ) n, abs_nonneg loN, abs_nonneg hiN]
    exact_mod_cast habs
  -- Uniform row-sum upper bound on Icc N1 N for any N >= N1
  have hrow_upper : ∀ (r : Row), r ∈ rows →
      ∃ Mr : ℕ, ∀ N ≥ N1,
        (∑ n ∈ Icc N1 N, (1 : ℝ) / (n : ℝ) * rowVal r ((f n : ℝ) / n)) ≤
          2 * (r.w : ℝ) * ((∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) + (Mr : ℝ)) := by
    intro r hr
    have hr_ok := hrows r hr
    let Mr : ℕ := r.q.natAbs * A + r.p.natAbs + 1
    refine ⟨Mr, fun N hN => ?_⟩
    let S := (Icc N1 N).filter fun n => 0 < r.s * (r.q * f n - r.p * (n : ℤ))
    let g (n : ℕ) : ℕ := (r.s * (r.q * f n - r.p * (n : ℤ))).toNat
    have hsum_eq : (∑ n ∈ Icc N1 N, (1 : ℝ) / (n : ℝ) * rowVal r ((f n : ℝ) / n)) =
        (r.w : ℝ) * ∑ n ∈ S, (1 : ℝ) / (g n : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hN1_pos (mem_Icc.mp hn).1
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsign_iff : 0 < (r.s : ℝ) * ((r.q : ℝ) * ((f n : ℝ) / n) - (r.p : ℝ)) ↔
          0 < r.s * (r.q * f n - r.p * (n : ℤ)) := by
        have heq : (r.s : ℝ) * ((r.q : ℝ) * ((f n : ℝ) / n) - (r.p : ℝ)) =
            ((r.s * (r.q * f n - r.p * (n : ℤ)) : ℤ) : ℝ) / (n : ℝ) := by
          push_cast; field_simp [hnR.ne']
        rw [heq, div_pos_iff_of_pos_right hnR]
        exact Int.cast_pos
      unfold rowVal
      by_cases hpos : 0 < r.s * (r.q * f n - r.p * (n : ℤ))
      · rw [if_pos (hsign_iff.mpr hpos), if_pos hpos]
        have hg_cast : (g n : ℝ) = ((r.s * (r.q * f n - r.p * (n : ℤ)) : ℤ) : ℝ) := by
          have : ((g n : ℕ) : ℤ) = r.s * (r.q * f n - r.p * (n : ℤ)) := Int.toNat_of_nonneg hpos.le
          exact_mod_cast this
        rw [hg_cast]
        push_cast
        field_simp [hnR.ne']
      · rw [if_neg (mt hsign_iff.mp hpos), if_neg hpos, mul_zero]
    rw [hsum_eq]
    have hpos_g : ∀ n ∈ S, 1 ≤ g n ∧ g n ≤ Mr * N := by
      intro n hn
      obtain ⟨hnI, hpos⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := mem_Icc.mp hnI
      have hge1 : 1 ≤ g n := by dsimp [g]; omega
      have hle : g n ≤ Mr * N := by
        have hsn : (r.s).natAbs = 1 := by rcases hr_ok.2 with h | h <;> simp [h]
        have hg_nat : g n = (r.q * f n - r.p * (n : ℤ)).natAbs := by
          have h1 : (g n : ℤ) = r.s * (r.q * f n - r.p * (n : ℤ)) := Int.toNat_of_nonneg hpos.le
          have h2 := congrArg Int.natAbs h1
          simpa [Int.natAbs_mul, hsn] using h2
        rw [hg_nat]
        calc
          (r.q * f n - r.p * (n : ℤ)).natAbs
              ≤ (r.q * f n).natAbs + (r.p * (n : ℤ)).natAbs := Int.natAbs_sub_le _ _
          _ = r.q.natAbs * (f n).natAbs + r.p.natAbs * n := by simp [Int.natAbs_mul]
          _ ≤ r.q.natAbs * (A * n) + r.p.natAbs * n := by
                gcongr; exact hf_abs n hn1
          _ ≤ (r.q.natAbs * A + r.p.natAbs + 1) * N := by
                have : r.q.natAbs * (A * n) + r.p.natAbs * n = (r.q.natAbs * A + r.p.natAbs) * n := by ring
                rw [this]
                exact (Nat.mul_le_mul_right n (by omega)).trans (Nat.mul_le_mul_left _ hnN)
      exact ⟨hge1, hle⟩
    have hfib_g : ∀ c : ℕ, (S.filter fun n => g n = c).card ≤ 2 := by
      intro c
      have hline := line_fibers hf r.q r.p (r.s * (c : ℤ)) hr_ok.1.ne'
      rw [← Set.ncard_coe_finset]
      have hsub : ((S.filter fun n => g n = c : Finset ℕ) : Set ℕ) ⊆
          {n : ℕ | r.q * f n - r.p * (n : ℤ) = r.s * (c : ℤ)} := by
        intro n hn
        simp only [Finset.mem_coe, mem_filter] at hn
        have hpos := (mem_filter.mp hn.1).2
        have hg_eq : (g n : ℤ) = r.s * (r.q * f n - r.p * (n : ℤ)) := Int.toNat_of_nonneg hpos.le
        rw [hn.2] at hg_eq
        change r.q * f n - r.p * (n : ℤ) = r.s * (c : ℤ)
        rcases hr_ok.2 with h | h <;> rw [h] at hg_eq ⊢ <;> linarith
      exact (Set.ncard_le_ncard hsub hline.1).trans hline.2
    have hfib_sum := harmonic_fiber_sum_le (by dsimp [Mr]; omega : 1 ≤ Mr)
      (le_trans hN1_pos hN) hpos_g hfib_g
    have hw_nn : (0 : ℝ) ≤ (r.w : ℝ) := Nat.cast_nonneg _
    calc
      (r.w : ℝ) * ∑ n ∈ S, (1 : ℝ) / (g n : ℝ)
          ≤ (r.w : ℝ) * (2 * ((∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) + (Mr : ℝ))) :=
            mul_le_mul_of_nonneg_left hfib_sum hw_nn
      _ = 2 * (r.w : ℝ) * ((∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) + (Mr : ℝ)) := by ring
  -- Combine over all rows by list induction to get total constant C_up
  have hall_upper : ∀ (l : List Row), (∀ r ∈ l, r ∈ rows) →
      ∃ C : ℝ, ∀ N ≥ N1,
        (∑ n ∈ Icc N1 N, (1 : ℝ) / (n : ℝ) * (l.map fun r => rowVal r ((f n : ℝ) / n)).sum) ≤
          2 * ((l.map fun r => r.w).sum : ℝ) * (∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) + C := by
    intro l hl
    induction l with
    | nil => exact ⟨0, fun N _ => by simp⟩
    | cons r rs ih =>
      obtain ⟨Mr, hMr⟩ := hrow_upper r (hl r List.mem_cons_self)
      obtain ⟨Cs, hCs⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      refine ⟨2 * (r.w : ℝ) * (Mr : ℝ) + Cs, fun N hN => ?_⟩
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have h1 := hMr N hN
      have h2 := hCs N hN
      linarith
  obtain ⟨Cup, hCup⟩ := hall_upper rows (fun _ h => h)
  -- Pick N large enough via harmonic_unbounded to contradict!
  let Hhead : ℝ := ∑ m ∈ range (N1 - 1), (1 : ℝ) / (m + 1 : ℝ)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hdelR : (0 : ℝ) < delta := by exact_mod_cast hdelta
  have hdb : (0 : ℝ) < (delta : ℝ) / B := div_pos hdelR hBR
  let Cneed : ℝ := max (N1 : ℝ)
    ((Cup + (2 * (totalWeight rows : ℝ) + (delta : ℝ) / B) * Hhead) / ((delta : ℝ) / B) + 1)
  obtain ⟨N, hN_pos, hH_gt⟩ := harmonic_unbounded Cneed
  have hN_ge_N1 : N1 ≤ N := by
    by_contra! hlt
    have hH_le_N : (∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) ≤ (N : ℝ) := by
      calc
        ∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)
            ≤ ∑ _m ∈ range N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [div_le_one (by positivity)]
              linarith [Nat.cast_nonneg (α := ℝ) m]
        _ = (N : ℝ) := by simp
    have hN1_le_C : (N1 : ℝ) ≤ Cneed := le_max_left _ _
    have hN_lt_N1 : (N : ℝ) < (N1 : ℝ) := by exact_mod_cast hlt
    linarith
  -- Lower bound on Icc N1 N
  have hlow : (2 * (totalWeight rows : ℝ) + (delta : ℝ) / B) *
      (∑ n ∈ Icc N1 N, (1 : ℝ) / (n : ℝ)) ≤
      ∑ n ∈ Icc N1 N, (1 : ℝ) / (n : ℝ) * (rows.map fun r => rowVal r ((f n : ℝ) / n)).sum := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : N1 ≤ n := (mem_Icc.mp hn).1
    have hn_pos : 1 ≤ n := le_trans hN1_pos hn1
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hc := hconf n (le_trans hN1_N0 hn1)
    have hloD_R : (0 : ℝ) < loD := by exact_mod_cast hloD
    have hhiD_R : (0 : ℝ) < hiD := by exact_mod_cast hhiD
    have hlo_ne : loD * f n - loN * (n : ℤ) ≠ 0 := by
      intro hz
      have hle : n ≤ K_lo := hK_lo hz
      dsimp [N1] at hn1
      omega
    have hhi_ne : hiD * f n - hiN * (n : ℤ) ≠ 0 := by
      intro hz
      have hle : n ≤ K_hi := hK_hi hz
      dsimp [N1] at hn1
      omega
    have hlo_lt : (loN : ℝ) / loD < (f n : ℝ) / n := by
      rw [div_lt_div_iff₀ hloD_R hnR]
      exact_mod_cast (show loN * (n : ℤ) < f n * loD by rw [mul_comm (f n) loD]; omega)
    have hhi_lt : (f n : ℝ) / n < (hiN : ℝ) / hiD := by
      rw [div_lt_div_iff₀ hnR hhiD_R]
      exact_mod_cast (show f n * hiD < hiN * (n : ℤ) by rw [mul_comm (f n) hiD]; omega)
    have hoff : ∀ r ∈ rows, (r.q : ℝ) * ((f n : ℝ) / n) ≠ (r.p : ℝ) := by
      intro r hr heq
      have hne := hK_rows n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn1) r hr
      apply hne
      have hmul : (r.q : ℝ) * (f n : ℝ) = (r.p : ℝ) * (n : ℝ) := by
        field_simp [hnR.ne'] at heq
        linarith
      have hsub : ((r.q * f n - r.p * (n : ℤ) : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast hsub
    have hpt := cert_pointwise_bound hcert hlo_lt hhi_lt hoff
    rw [mul_comm ((1 : ℝ) / (n : ℝ))]
    exact mul_le_mul_of_nonneg_right hpt (by positivity)
  -- Express ∑_{n ∈ Icc N1 N} 1/n = H_N - H_{N1 - 1}
  have hIcc_eq : (∑ n ∈ Icc N1 N, (1 : ℝ) / (n : ℝ)) =
      (∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) - Hhead := by
    have h1 : (∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) =
        (∑ m ∈ range (N1 - 1), (1 : ℝ) / (m + 1 : ℝ)) +
        ∑ m ∈ Ico (N1 - 1) N, (1 : ℝ) / (m + 1 : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : N1 - 1 ≤ N)]
    have h2 : ∑ m ∈ Ico (N1 - 1) N, (1 : ℝ) / (m + 1 : ℝ) =
        ∑ n ∈ Icc N1 N, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_Ico] at hm; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m1 _ m2 _ heq; omega
      · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _; push_cast; rfl
    dsimp [Hhead]
    linarith
  have hup := hCup N hN_ge_N1
  have hcast_sum : ∀ l : List Row,
      (l.map fun r => (r.w : ℝ)).sum = (((l.map fun r => r.w).sum : ℕ) : ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  have htot_cast : (rows.map fun r => (r.w : ℝ)).sum = (totalWeight rows : ℝ) := by
    rw [totalWeight_eq_sum, hcast_sum]
  rw [htot_cast] at hup
  rw [hIcc_eq] at hlow
  have hC2 : (Cup + (2 * (totalWeight rows : ℝ) + (delta : ℝ) / B) * Hhead) / ((delta : ℝ) / B) + 1 ≤
      Cneed := le_max_right _ _
  have hcontra : Cup + (2 * (totalWeight rows : ℝ) + (delta : ℝ) / B) * Hhead <
      ((delta : ℝ) / B) * (∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ)) := by
    have hgt1 : (Cup + (2 * (totalWeight rows : ℝ) + (delta : ℝ) / B) * Hhead) / ((delta : ℝ) / B) <
        ∑ m ∈ range N, (1 : ℝ) / (m + 1 : ℝ) := by linarith
    have := (div_lt_iff₀ hdb).mp hgt1
    linarith
  linarith

/-- Direct corollary for nonnegative sequences: if `[0, hiN/hiD]` is certified, then for every `N`
there exists `n ≥ N` with `hiN * n < hiD * f n`. -/
theorem harmonic_limsup_gt {f : ℕ → ℕ} (hf : NoThreeCollinear (fun n => (f n : ℤ)))
    {B delta hiN hiD : ℤ} {rows : List Row} {segs : List Seg}
    (hcert : checkCert B delta 0 1 hiN hiD rows segs = true) :
    ∀ N : ℕ, ∃ n ≥ N, hiN * (n : ℤ) < hiD * (f n : ℤ) := by
  intro N
  by_contra hno
  push Not at hno
  exact harmonic_exclude_interval hf hcert (N0 := N) (fun n hn =>
    ⟨by simp, hno n hn⟩)

/-- A single entry of a spread cover for width `wN / wD`. -/
private structure CoverEntry where
  B : ℤ
  delta : ℤ
  loN : ℤ
  loD : ℤ
  hiN : ℤ
  hiD : ℤ
  rows : List Row
  segs : List Seg

/-- Check that a list of intervals covers `(curN/curD, 1]` with each entry `(lo, hi]` satisfying
`lo ≤ cur` and `hi - wN/wD` advancing the frontier to at least `1`. -/
private def checkSpreadCover (wN wD : ℤ) : ℤ → ℤ → List CoverEntry → Bool
  | curN, curD, [] => decide (curD ≤ curN)
  | curN, curD, e :: rest =>
      decide (0 < e.loD ∧ 0 < e.hiD ∧ e.loN * curD ≤ curN * e.loD ∧
        e.loN * e.hiD * wD < e.hiN * e.loD * wD - wN * e.loD * e.hiD) &&
      checkCert e.B e.delta e.loN e.loD e.hiN e.hiD e.rows e.segs &&
      let nextN := e.hiN * wD - wN * e.hiD
      let nextD := e.hiD * wD
      if curN * nextD ≤ nextN * curD then
        checkSpreadCover wN wD nextN nextD rest
      else
        checkSpreadCover wN wD curN curD rest

private theorem spread_cover_hits {wN wD curN curD : ℤ} {cover : List CoverEntry}
    (hwD : 0 < wD) (hcurD : 0 < curD)
    (hcov : checkSpreadCover wN wD curN curD cover = true)
    {x : ℝ} (hlo : (curN : ℝ) / curD < x) (hhi : x ≤ 1) :
    ∃ e ∈ cover,
      checkCert e.B e.delta e.loN e.loD e.hiN e.hiD e.rows e.segs = true ∧
      0 < e.loD ∧ 0 < e.hiD ∧
      (e.loN : ℝ) / e.loD < x ∧ x ≤ (e.hiN : ℝ) / e.hiD - (wN : ℝ) / wD := by
  induction cover generalizing curN curD with
  | nil =>
    simp only [checkSpreadCover, decide_eq_true_eq] at hcov
    have h1 : (1 : ℝ) ≤ (curN : ℝ) / curD := by
      rw [one_le_div (by exact_mod_cast hcurD)]
      exact_mod_cast hcov
    linarith
  | cons e rest ih =>
    simp only [checkSpreadCover, Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨⟨hloD, hhiD, hle_cur, _⟩, hcert⟩, hrest⟩ := hcov
    have hloD_R : (0 : ℝ) < e.loD := by exact_mod_cast hloD
    have hhiD_R : (0 : ℝ) < e.hiD := by exact_mod_cast hhiD
    have hwD_R : (0 : ℝ) < wD := by exact_mod_cast hwD
    have hcurD_R : (0 : ℝ) < curD := by exact_mod_cast hcurD
    have helo_lt : (e.loN : ℝ) / e.loD < x := by
      have h1 : (e.loN : ℝ) / e.loD ≤ (curN : ℝ) / curD := by
        rw [div_le_div_iff₀ hloD_R hcurD_R]
        exact_mod_cast hle_cur
      exact lt_of_le_of_lt h1 hlo
    by_cases hhit : x ≤ (e.hiN : ℝ) / e.hiD - (wN : ℝ) / wD
    · exact ⟨e, List.mem_cons_self, hcert, hloD, hhiD, helo_lt, hhit⟩
    · push Not at hhit
      let nextN := e.hiN * wD - wN * e.hiD
      let nextD := e.hiD * wD
      have hnextD : 0 < nextD := mul_pos hhiD hwD
      have hnext_eq : (nextN : ℝ) / nextD = (e.hiN : ℝ) / e.hiD - (wN : ℝ) / wD := by
        dsimp [nextN, nextD]
        push_cast
        field_simp [hhiD_R.ne', hwD_R.ne']
      split_ifs at hrest with hcmp
      · obtain ⟨e', he', hc', h1, h2, h3, h4⟩ := ih hnextD hrest (hnext_eq.symm ▸ hhit)
        exact ⟨e', List.mem_cons_of_mem _ he', hc', h1, h2, h3, h4⟩
      · obtain ⟨e', he', hc', h1, h2, h3, h4⟩ := ih hcurD hrest hlo
        exact ⟨e', List.mem_cons_of_mem _ he', hc', h1, h2, h3, h4⟩

/-- Universal spread lower bound: if `checkSpreadCover wN wD 0 1 cover = true`, then no
`NoThreeCollinear` sequence `f : ℕ → ℤ` can eventually stay inside any slope band `[α, β]`
of width `β - α < wN / wD`! -/
theorem harmonic_spread_of_cover {f : ℕ → ℤ} (hf : NoThreeCollinear f)
    {wN wD : ℤ} (hwD : 0 < wD) {cover : List CoverEntry}
    (hcov : checkSpreadCover wN wD 0 1 cover = true)
    {α β : ℝ} (hgap : β - α < (wN : ℝ) / wD)
    {N0 : ℕ} (hband : ∀ n ≥ N0, α * (n : ℝ) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ β * (n : ℝ)) :
    False := by
  let k : ℤ := ⌈α⌉ - 1
  let α' : ℝ := α - k
  let β' : ℝ := β - k
  have hα_pos : 0 < α' := by
    have hlt : (⌈α⌉ - 1 : ℝ) < α := by
      have := Int.ceil_lt_add_one α
      linarith
    dsimp [α', k]
    push_cast
    linarith
  have hα_le1 : α' ≤ 1 := by
    have hle : α ≤ (⌈α⌉ : ℝ) := Int.le_ceil α
    dsimp [α', k]
    push_cast
    linarith
  have hlo0 : ((0 : ℤ) : ℝ) / (1 : ℤ) < α' := by simpa using hα_pos
  obtain ⟨e, _, hcert, hloD, hhiD, hlo_lt, hhi_le⟩ :=
    spread_cover_hits hwD (by decide : (0 : ℤ) < 1) hcov hlo0 hα_le1
  have hβ_lt : β' < (e.hiN : ℝ) / e.hiD := by
    dsimp [α', β'] at hhi_le ⊢
    linarith
  have hloD_R : (0 : ℝ) < e.loD := by exact_mod_cast hloD
  have hhiD_R : (0 : ℝ) < e.hiD := by exact_mod_cast hhiD
  let f' : ℕ → ℤ := fun n => f n - k * n
  have hf' : NoThreeCollinear f' := noThree_shift hf k
  apply harmonic_exclude_interval hf' hcert (N0 := N0)
  intro n hn
  obtain ⟨h1, h2⟩ := hband n hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hf'_lo : (e.loN : ℝ) / e.loD * (n : ℝ) ≤ (f' n : ℝ) := by
    dsimp [f']; push_cast
    have : (e.loN : ℝ) / e.loD * (n : ℝ) ≤ α' * (n : ℝ) := mul_le_mul_of_nonneg_right hlo_lt.le hn_nn
    dsimp [α'] at this
    linarith
  have hf'_hi : (f' n : ℝ) ≤ (e.hiN : ℝ) / e.hiD * (n : ℝ) := by
    dsimp [f']; push_cast
    have : β' * (n : ℝ) ≤ (e.hiN : ℝ) / e.hiD * (n : ℝ) := mul_le_mul_of_nonneg_right hβ_lt.le hn_nn
    dsimp [β'] at this
    linarith
  constructor
  · have : (e.loN : ℝ) * (n : ℝ) ≤ (e.loD : ℝ) * (f' n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hf'_lo hloD_R.le
      have hsimp : (e.loD : ℝ) * ((e.loN : ℝ) / e.loD * (n : ℝ)) = (e.loN : ℝ) * (n : ℝ) := by
        field_simp [hloD_R.ne']
      linarith
    exact_mod_cast this
  · have : (e.hiD : ℝ) * (f' n : ℝ) ≤ (e.hiN : ℝ) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hf'_hi hhiD_R.le
      have hsimp : (e.hiD : ℝ) * ((e.hiN : ℝ) / e.hiD * (n : ℝ)) = (e.hiN : ℝ) * (n : ℝ) := by
        field_simp [hhiD_R.ne']
      linarith
    exact_mod_cast this

end HarmonicCert

/-!
Exact secant-elimination bridge for `OMA.R_mo_338528_R2.H2` (MO 338528 / OEIS A236266).

* Re-establishes `u_noThree : NoThreeCollinear (fun n => (u n : ℤ))` directly from `u.eq_def`.
* Proves unconditionally (`low_secants_eventually_free`): for EVERY target height `v`, EVERY
  height threshold `B ≥ v`, and EVERY index threshold `K`, there exists a finite cutoff `N₀`
  such that for ALL `n ≥ N₀`, NO nonhorizontal secant through `(i, u i)` and `(j, u j)`
  (`i < j < n`, `u i ≠ u j`) with `min (u i) (u j) ≤ B ∨ i < K` is collinear with `(n, v)`.
  In particular ALL upward secants (`u i < u j`) hit height `v` only finitely many times!
* Consequently `OMA.R_mo_338528_R2.H2` is **100% equivalent** to avoiding ONLY strictly downward
  high-tail secants (`K ≤ i < j < n` and `B < u j < u i`) for a prover-chosen pair `(B, K)`!
-/

namespace SecantBridge

open OMA.S_mo_338528 (u)

private theorem prefix_bound (n : ℕ) : ∃ b : ℕ, ∀ i < n, u i ≤ b := by
  induction n with
  | zero => exact ⟨0, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (u n), fun i hi => ?_⟩
    by_cases e : i = n
    · subst e; exact le_max_right _ _
    · exact (hb i (by omega)).trans (le_max_left _ _)

private theorem greedy (n : ℕ) : IsLeast
    {m : ℕ | ∀ j < n, ∀ i < j,
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((m : ℤ) - u j) * ((j : ℤ) - i)}
    (u n) := by
  rw [u.eq_def n]
  refine ⟨Nat.sInf_mem ?_, fun m hm => Nat.sInf_le hm⟩
  obtain ⟨b, hb⟩ := prefix_bound n
  refine ⟨b + b * n + 1, fun j hj i hi => ?_⟩
  have hb' : (u j : ℤ) ≤ b := by exact_mod_cast hb j hj
  have hd : 0 ≤ (n : ℤ) - j := by omega
  have he : 1 ≤ (j : ℤ) - i := by omega
  have hz : 0 ≤ (b : ℤ) + (b : ℤ) * n + 1 - u j := by
    have := mul_nonneg (show (0 : ℤ) ≤ b by positivity) (show (0 : ℤ) ≤ n by positivity)
    linarith
  push_cast
  apply ne_of_lt
  calc
    ((u j : ℤ) - u i) * ((n : ℤ) - j) ≤ (b : ℤ) * ((n : ℤ) - j) :=
      mul_le_mul_of_nonneg_right (by omega) hd
    _ ≤ (b : ℤ) * n := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    _ < ((b : ℤ) + (b : ℤ) * n + 1 - u j) * 1 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left he hz

/-- The official A236266 sequence `u` satisfies `NoThreeCollinear`. -/
theorem u_noThree :
    ∀ i j n : ℕ, i < j → j < n →
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((u n : ℤ) - u j) * ((j : ℤ) - i) :=
  fun i j n hij hjn => (greedy n).1 j hjn i hij

/-- Each horizontal height `w` occurs at most twice, hence `{k | u k ≤ M}` is finite and bounded. -/
theorem height_le_bounded (M : ℕ) : ∃ J : ℕ, ∀ k : ℕ, u k ≤ M → k < J := by
  have hsingle : ∀ w : ℕ, ∃ Jw : ℕ, ∀ k : ℕ, u k = w → k < Jw := by
    intro w
    by_contra! hall
    obtain ⟨a, ha, _⟩ := hall 0
    obtain ⟨b, hb, hab⟩ := hall (a + 1)
    obtain ⟨c, hc, hbc⟩ := hall (b + 1)
    have h := u_noThree a b c (by omega) (by omega)
    rw [ha, hb, hc] at h
    exact h (by ring)
  induction M with
  | zero =>
    obtain ⟨J0, hJ0⟩ := hsingle 0
    exact ⟨J0, fun k hk => hJ0 k (by omega)⟩
  | succ M ih =>
    obtain ⟨J1, hJ1⟩ := ih
    obtain ⟨J2, hJ2⟩ := hsingle (M + 1)
    refine ⟨max J1 J2, fun k hk => ?_⟩
    by_cases he : u k = M + 1
    · exact (hJ2 k he).trans_le (le_max_right _ _)
    · exact (hJ1 k (by omega)).trans_le (le_max_left _ _)

/-- For any fixed bound `J`, only finitely many indices `n` lie on a nonhorizontal line through
two points `(i, u i), (j, u j)` with `i < j < J` hitting height `v`. -/
theorem bounded_pairs_hit_bounded (v J : ℕ) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ j < J, ∀ i < j, u i ≠ u j →
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((v : ℤ) - u j) * ((j : ℤ) - i) := by
  obtain ⟨M, hM⟩ := prefix_bound J
  refine ⟨J + (v + M) * J + 1, fun n hn j hj i hi hne heq => ?_⟩
  have huj : u j ≤ M := hM j hj
  have hdiff_ge : (1 : ℤ) ≤ |(u j : ℤ) - u i| :=
    Int.one_le_abs (by omega)
  have habs_eq : |(u j : ℤ) - u i| * |(n : ℤ) - j| = |(v : ℤ) - u j| * |(j : ℤ) - i| := by
    simpa [abs_mul] using congrArg abs heq
  have h1 : (n : ℤ) - j ≤ |(u j : ℤ) - u i| * |(n : ℤ) - j| := by
    have hnj : 0 ≤ (n : ℤ) - j := by omega
    rw [abs_of_nonneg hnj]
    nlinarith
  have h2 : |(v : ℤ) - u j| ≤ (v : ℤ) + M := by
    rw [abs_le]; constructor <;> omega
  have h3 : |(j : ℤ) - i| ≤ J := by
    rw [abs_le]; constructor <;> omega
  have h4 : |(v : ℤ) - u j| * |(j : ℤ) - i| ≤ ((v : ℤ) + M) * J :=
    mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  have hnj_big : ((v : ℤ) + M) * J < (n : ℤ) - j := by
    have hnZ : ((J + (v + M) * J + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    push_cast at hnZ
    omega
  linarith

/-- Unconditional elimination of ALL upward secants, ALL secants touching height `≤ B` (`B ≥ v`),
and ALL secants starting at `i < K`: for every `v, B, K` (`v ≤ B`), above a finite cutoff `N0`,
only strictly downward high-tail secants (`K ≤ i < j < n` and `B < u j < u i`) can ever hit
`(n, v)`. -/
theorem low_secants_eventually_free (v B K : ℕ) (hvB : v ≤ B) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ j < n, ∀ i < j, u i ≠ u j →
      (u i ≤ B ∨ u j ≤ B ∨ i < K) →
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((v : ℤ) - u j) * ((j : ℤ) - i) := by
  obtain ⟨MK, hMK⟩ := prefix_bound K
  let M : ℕ := max B MK
  obtain ⟨J, hJ⟩ := height_le_bounded M
  obtain ⟨N0, hN0⟩ := bounded_pairs_hit_bounded v J
  refine ⟨N0, fun n hn j hjn i hij hne hlow heq => ?_⟩
  -- In every case where `u i ≤ B ∨ u j ≤ B ∨ i < K`, we deduce `u j ≤ M`, hence `j < J`!
  have huj_le : u j ≤ M := by
    rcases hlow with hiB | hjB | hiK
    · -- Either u j ≤ u i ≤ B ≤ M, or u i < u j (upward secant -> forces u j < v ≤ B ≤ M)!
      by_cases hup : u i < u j
      · have hpos1 : (0 : ℤ) < (u j : ℤ) - u i := by omega
        have hpos2 : (0 : ℤ) < (n : ℤ) - j := by omega
        have hpos3 : (0 : ℤ) < (j : ℤ) - i := by omega
        have hprod : (0 : ℤ) < ((v : ℤ) - u j) * ((j : ℤ) - i) := by
          rw [← heq]; exact mul_pos hpos1 hpos2
        have hv_gt : (u j : ℤ) < v := by nlinarith
        have : u j ≤ B := by omega
        exact this.trans (le_max_left B MK)
      · have : u j ≤ B := by omega
        exact this.trans (le_max_left B MK)
    · exact hjB.trans (le_max_left B MK)
    · -- i < K => u i ≤ MK ≤ M; again upward secant gives u j < v ≤ B ≤ M, downward gives u j < u i ≤ MK ≤ M!
      have hiM : u i ≤ MK := hMK i hiK
      by_cases hup : u i < u j
      · have hpos1 : (0 : ℤ) < (u j : ℤ) - u i := by omega
        have hpos2 : (0 : ℤ) < (n : ℤ) - j := by omega
        have hpos3 : (0 : ℤ) < (j : ℤ) - i := by omega
        have hprod : (0 : ℤ) < ((v : ℤ) - u j) * ((j : ℤ) - i) := by
          rw [← heq]; exact mul_pos hpos1 hpos2
        have hv_gt : (u j : ℤ) < v := by nlinarith
        have : u j ≤ B := by omega
        exact this.trans (le_max_left B MK)
      · have : u j ≤ MK := by omega
        exact this.trans (le_max_right B MK)
  have hjJ : j < J := hJ j huj_le
  exact hN0 n hn j hjJ i hij hne heq

end SecantBridge

namespace LatticeRay

/- Multiplying both coordinates by the same positive integer preserves the key. -/
private theorem scale (x y m : ℕ) (hm : 0 < m) :
    (m * x / Nat.gcd (m * x) (m * y), m * y / Nat.gcd (m * x) (m * y)) =
    (x / Nat.gcd x y, y / Nat.gcd x y) := by
  rw [Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hm, Nat.mul_div_mul_left _ _ hm]

/-- Equality of primitive integer directions is equivalent to a zero determinant. -/
theorem key_eq (x y z w : ℕ) (hy : 0 < y) (hw : 0 < w) :
    (x / Nat.gcd x y, y / Nat.gcd x y) = (z / Nat.gcd z w, w / Nat.gcd z w) ↔
    x * w = z * y := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    calc
      x * w = (x / Nat.gcd x y * Nat.gcd x y) *
          (w / Nat.gcd z w * Nat.gcd z w) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left x y), Nat.div_mul_cancel (Nat.gcd_dvd_right z w)]
      _ = (z / Nat.gcd z w * Nat.gcd z w) * (y / Nat.gcd x y * Nat.gcd x y) := by
        rw [h₁, h₂]
        ring
      _ = z * y := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left z w), Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
  · intro h
    rw [← scale x y w hw, ← scale z w y hy, mul_comm w x, h, mul_comm z y, mul_comm w y]

private theorem det (u : ℕ → ℕ) {v n i j : ℕ}
    (hi : i < j) (hj : j < n) (hvi : v < u i) (hvj : v < u j) :
    (u i - v) * (n - j) = (u j - v) * (n - i) ↔
    ((u j : ℤ) - u i) * ((n : ℤ) - j) = ((v : ℤ) - u j) * ((j : ℤ) - i) := by
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hvi.le,
    Nat.cast_sub hvj.le, Nat.cast_sub hj.le, Nat.cast_sub (hi.trans hj).le]
  constructor <;> intro he <;> linear_combination -he

/-- Only one primitive direction per retained index is needed to test all high secants. -/
theorem card_iff (u : ℕ → ℕ) (v B K n : ℕ) (hvB : v ≤ B) :
    (∀ j < n, ∀ i < j, K ≤ i → B < u j → u j < u i →
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((v : ℤ) - u j) * ((j : ℤ) - i)) ↔
    (let S := (Finset.Ico K n).filter (fun i => B < u i)
     (S.image (fun i => ((u i - v) / Nat.gcd (u i - v) (n - i),
       (n - i) / Nat.gcd (u i - v) (n - i)))).card = S.card) := by
  dsimp only
  rw [Finset.card_image_iff]
  constructor
  · intro h
    have aux : ∀ i j : ℕ, K ≤ i → i < j → j < n → B < u i → B < u j →
        (u i - v) * (n - j) ≠ (u j - v) * (n - i) := by
      intro i j hK hi hj hBi hBj he
      have hlt : u j < u i := by
        by_contra! hle
        have hbad : (u i - v) * (n - j) < (u j - v) * (n - i) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hle v))
            (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
        exact hbad.ne he
      exact h j hj i hi hK hBj hlt ((det u hi hj (by omega) (by omega)).mp he)
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi hj
    have hd := (key_eq (u i - v) (n - i) (u j - v) (n - j) (by omega) (by omega)).mp he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (aux i j hi.1.1 hij hj.1.2 hi.2 hj.2 hd).elim
    · exact hij
    · exact (aux j i hj.1.1 hij hi.1.2 hj.2 hi.2 hd.symm).elim
  · intro h j hj i hi hK hBj hlt he
    apply hi.ne
    apply h
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hK, hi.trans hj⟩, hBj.trans hlt⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hK.trans hi.le, hj⟩, hBj⟩
    exact (key_eq _ _ _ _ (by omega) (by omega)).mpr
      ((det u hi hj (by omega) (by omega)).mpr he)

end LatticeRay

namespace HarmonicData
open HarmonicCert

private def rows132 : List Row := [
  ⟨0, 1, 1, 19581⟩, ⟨1, 1, -1, 17802⟩, ⟨1, 1, 1, 3756⟩, ⟨1, 2, -1, 2164⟩, ⟨1, 2, 1, 2388⟩,
  ⟨1, 3, -1, 233⟩, ⟨1, 3, 1, 926⟩, ⟨2, 3, -1, 963⟩, ⟨2, 3, 1, 396⟩, ⟨2, 5, -1, 150⟩,
  ⟨2, 5, 1, 230⟩, ⟨3, 5, -1, 191⟩, ⟨3, 5, 1, 171⟩, ⟨3, 7, -1, 58⟩, ⟨3, 7, 1, 26⟩,
  ⟨4, 7, -1, 8⟩, ⟨4, 7, 1, 62⟩, ⟨5, 7, -1, 47⟩, ⟨5, 7, 1, 3⟩, ⟨3, 8, -1, 2⟩,
  ⟨3, 8, 1, 42⟩, ⟨5, 8, -1, 48⟩, ⟨5, 8, 1, 9⟩, ⟨19, 18, 1, 83⟩, ⟨8, 13, -1, 14⟩,
  ⟨7, 12, 1, 12⟩, ⟨5, 12, 1, 16⟩, ⟨7, 10, -1, 24⟩, ⟨5, 13, 1, 16⟩, ⟨8, 13, 1, 12⟩,
  ⟨4, 13, 1, 7⟩, ⟨5, 16, -1, 5⟩, ⟨9, 13, 1, 9⟩, ⟨7, 18, -1, 3⟩, ⟨5, 13, -1, 8⟩,
  ⟨7, 10, 1, 12⟩, ⟨7, 12, -1, 12⟩, ⟨4, 13, -1, 4⟩, ⟨19, 18, -1, 186⟩, ⟨5, 12, -1, 9⟩,
  ⟨5, 16, 1, 3⟩, ⟨9, 13, -1, 4⟩, ⟨13, 21, -1, 3⟩, ⟨8, 19, -1, 3⟩, ⟨20, 19, 1, 49⟩,
  ⟨11, 18, 1, 5⟩, ⟨20, 19, -1, 54⟩, ⟨7, 18, 1, 1⟩, ⟨10, 17, -1, 5⟩, ⟨3, 10, 1, 13⟩,
  ⟨11, 19, 1, 3⟩, ⟨8, 19, 1, 1⟩, ⟨12, 17, -1, 6⟩, ⟨21, 20, 1, 10⟩, ⟨8, 21, 1, 4⟩
]

private def segs132 : List Seg := [
  ⟨0, 1, 3, 10, 5, 17⟩, ⟨3, 10, 4, 13, 11, 36⟩, ⟨4, 13, 5, 16, 9, 29⟩,
  ⟨5, 16, 1, 3, 6, 19⟩, ⟨1, 3, 3, 8, 19, 51⟩, ⟨3, 8, 8, 21, 35, 92⟩,
  ⟨8, 21, 5, 13, 13, 34⟩, ⟨5, 13, 7, 18, 12, 31⟩, ⟨7, 18, 2, 5, 16, 41⟩,
  ⟨2, 5, 5, 12, 12, 29⟩, ⟨5, 12, 8, 19, 13, 31⟩, ⟨8, 19, 3, 7, 19, 45⟩,
  ⟨3, 7, 1, 2, 10, 23⟩, ⟨1, 2, 4, 7, 25, 44⟩, ⟨4, 7, 11, 19, 48, 83⟩,
  ⟨11, 19, 7, 12, 18, 31⟩, ⟨7, 12, 10, 17, 17, 29⟩, ⟨10, 17, 3, 5, 33, 56⟩,
  ⟨3, 5, 11, 18, 36, 59⟩, ⟨11, 18, 8, 13, 19, 31⟩, ⟨8, 13, 13, 21, 21, 34⟩,
  ⟨13, 21, 5, 8, 57, 92⟩, ⟨5, 8, 2, 3, 22, 35⟩, ⟨2, 3, 9, 13, 20, 29⟩,
  ⟨9, 13, 7, 10, 16, 23⟩, ⟨7, 10, 12, 17, 19, 27⟩, ⟨12, 17, 5, 7, 53, 75⟩,
  ⟨5, 7, 1, 1, 23, 32⟩, ⟨1, 1, 21, 20, 106, 101⟩, ⟨21, 20, 20, 19, 185, 176⟩,
  ⟨20, 19, 19, 18, 529, 502⟩, ⟨19, 18, 132, 125, 283, 268⟩
]

private theorem cert132_ok : checkCert 10000 1 0 1 132 125 rows132 segs132 = true := by
  decide +kernel

private def spRows0 : List Row := [
  ⟨0, 1, 1, 18863⟩, ⟨1, 1, -1, 18890⟩, ⟨1, 2, -1, 2395⟩, ⟨1, 2, 1, 2406⟩, ⟨1, 3, -1, 296⟩,
  ⟨1, 3, 1, 1028⟩, ⟨2, 3, -1, 1008⟩, ⟨2, 3, 1, 287⟩, ⟨2, 5, -1, 140⟩, ⟨2, 5, 1, 201⟩,
  ⟨3, 5, -1, 197⟩, ⟨3, 5, 1, 143⟩
]
private def spSegs0 : List Seg := [
  ⟨0, 1, 1, 3, 2, 7⟩, ⟨1, 3, 2, 5, 5, 13⟩, ⟨2, 5, 1, 2, 3, 7⟩,
  ⟨1, 2, 3, 5, 4, 7⟩, ⟨3, 5, 2, 3, 8, 13⟩, ⟨2, 3, 91, 100, 5, 7⟩
]
private def spEntry0 : CoverEntry := ⟨10000, 1, 0, 1, 91, 100, spRows0, spSegs0⟩

private def spRows1 : List Row := [
  ⟨0, 1, 1, 19416⟩, ⟨1, 1, -1, 18361⟩, ⟨1, 1, 1, 2702⟩, ⟨1, 2, -1, 2335⟩, ⟨1, 2, 1, 2511⟩,
  ⟨1, 3, -1, 230⟩, ⟨1, 3, 1, 1001⟩, ⟨2, 3, -1, 989⟩, ⟨2, 3, 1, 345⟩, ⟨2, 5, -1, 133⟩,
  ⟨2, 5, 1, 215⟩, ⟨3, 5, -1, 174⟩, ⟨3, 5, 1, 157⟩
]
private def spSegs1 : List Seg := [
  ⟨1, 4, 1, 3, 4, 13⟩, ⟨1, 3, 2, 5, 5, 13⟩, ⟨2, 5, 1, 2, 3, 7⟩,
  ⟨1, 2, 3, 5, 7, 12⟩, ⟨3, 5, 2, 3, 8, 13⟩, ⟨2, 3, 1, 1, 7, 10⟩,
  ⟨1, 1, 207, 200, 30, 29⟩
]
private def spEntry1 : CoverEntry := ⟨10000, 1, 1, 4, 207, 200, spRows1, spSegs1⟩

private def spRows2 : List Row := [
  ⟨1, 1, -1, 19540⟩, ⟨1, 1, 1, 7417⟩, ⟨1, 2, -1, 4833⟩, ⟨1, 2, 1, 5567⟩, ⟨1, 3, 1, 6272⟩,
  ⟨2, 3, -1, 1680⟩, ⟨2, 3, 1, 1002⟩, ⟨3, 4, -1, 660⟩, ⟨3, 4, 1, 1⟩, ⟨2, 5, -1, 278⟩,
  ⟨2, 5, 1, 950⟩, ⟨3, 5, -1, 190⟩, ⟨3, 5, 1, 310⟩, ⟨3, 7, -1, 2⟩, ⟨11, 10, -1, 891⟩,
  ⟨5, 7, -1, 41⟩, ⟨5, 8, -1, 24⟩, ⟨7, 12, 1, 7⟩, ⟨7, 10, 1, 5⟩, ⟨8, 13, 1, 4⟩,
  ⟨5, 13, 1, 50⟩
]
private def spSegs2 : List Seg := [
  ⟨3, 8, 5, 13, 33, 86⟩, ⟨5, 13, 2, 5, 16, 41⟩, ⟨2, 5, 3, 7, 17, 40⟩,
  ⟨3, 7, 1, 2, 31, 72⟩, ⟨1, 2, 7, 12, 11, 19⟩, ⟨7, 12, 3, 5, 10, 17⟩,
  ⟨3, 5, 8, 13, 35, 57⟩, ⟨8, 13, 5, 8, 13, 21⟩, ⟨5, 8, 2, 3, 22, 35⟩,
  ⟨2, 3, 7, 10, 23, 33⟩, ⟨7, 10, 5, 7, 19, 27⟩, ⟨5, 7, 3, 4, 33, 46⟩,
  ⟨3, 4, 1, 1, 25, 33⟩, ⟨1, 1, 439, 400, 109, 100⟩
]
private def spEntry2 : CoverEntry := ⟨10000, 1, 3, 8, 439, 400, spRows2, spSegs2⟩

private def spRows3 : List Row := [
  ⟨1, 1, -1, 18445⟩, ⟨1, 1, 1, 9607⟩, ⟨1, 2, -1, 4951⟩, ⟨1, 2, 1, 7672⟩, ⟨2, 3, -1, 1470⟩,
  ⟨2, 3, 1, 1212⟩, ⟨3, 4, -1, 593⟩, ⟨3, 4, 1, 72⟩, ⟨3, 5, -1, 165⟩, ⟨3, 5, 1, 430⟩,
  ⟨7, 6, -1, 2104⟩, ⟨7, 16, 1, 535⟩, ⟨8, 7, -1, 403⟩, ⟨5, 8, -1, 75⟩, ⟨5, 7, -1, 129⟩,
  ⟨4, 9, -1, 371⟩, ⟨17, 15, 1, 25⟩, ⟨7, 10, 1, 37⟩, ⟨9, 8, 1, 170⟩, ⟨8, 13, 1, 16⟩,
  ⟨7, 10, -1, 8⟩, ⟨5, 8, 1, 66⟩, ⟨8, 7, 1, 344⟩, ⟨5, 7, 1, 82⟩, ⟨9, 8, -1, 89⟩,
  ⟨4, 9, 1, 531⟩, ⟨17, 15, -1, 38⟩, ⟨5, 11, -1, 28⟩
]
private def spSegs3 : List Seg := [
  ⟨7, 16, 4, 9, 63, 143⟩, ⟨4, 9, 5, 11, 51, 113⟩, ⟨5, 11, 1, 2, 31, 68⟩,
  ⟨1, 2, 3, 5, 10, 17⟩, ⟨3, 5, 8, 13, 35, 57⟩, ⟨8, 13, 5, 8, 13, 21⟩,
  ⟨5, 8, 2, 3, 12, 19⟩, ⟨2, 3, 7, 10, 30, 43⟩, ⟨7, 10, 5, 7, 12, 17⟩,
  ⟨5, 7, 3, 4, 13, 18⟩, ⟨3, 4, 1, 1, 19, 25⟩, ⟨1, 1, 9, 8, 131, 117⟩,
  ⟨9, 8, 17, 15, 69, 61⟩, ⟨17, 15, 8, 7, 42, 37⟩, ⟨8, 7, 29, 25, 107, 93⟩
]
private def spEntry3 : CoverEntry := ⟨10000, 1, 7, 16, 29, 25, spRows3, spSegs3⟩

private def spRows4 : List Row := [
  ⟨1, 1, -1, 15755⟩, ⟨1, 1, 1, 11530⟩, ⟨1, 2, 1, 9619⟩, ⟨2, 3, -1, 1334⟩, ⟨2, 3, 1, 2001⟩,
  ⟨3, 4, -1, 704⟩, ⟨3, 4, 1, 302⟩, ⟨5, 4, -1, 4166⟩, ⟨3, 5, -1, 31⟩, ⟨3, 5, 1, 722⟩,
  ⟨6, 5, -1, 830⟩, ⟨6, 5, 1, 541⟩, ⟨7, 6, -1, 138⟩, ⟨7, 6, 1, 318⟩
]
private def spSegs4 : List Seg := [
  ⟨1, 2, 3, 5, 10, 17⟩, ⟨3, 5, 2, 3, 17, 27⟩, ⟨2, 3, 3, 4, 5, 7⟩,
  ⟨3, 4, 1, 1, 7, 9⟩, ⟨1, 1, 7, 6, 15, 13⟩, ⟨7, 6, 6, 5, 13, 11⟩,
  ⟨6, 5, 489, 400, 17, 14⟩
]
private def spEntry4 : CoverEntry := ⟨10000, 1, 1, 2, 489, 400, spRows4, spSegs4⟩

private def spRows5 : List Row := [
  ⟨1, 1, -1, 15419⟩, ⟨1, 1, 1, 11790⟩, ⟨1, 2, 1, 9881⟩, ⟨2, 3, -1, 1227⟩, ⟨2, 3, 1, 2232⟩,
  ⟨3, 4, -1, 516⟩, ⟨3, 4, 1, 306⟩, ⟨5, 4, -1, 3595⟩, ⟨5, 4, 1, 640⟩, ⟨3, 5, -1, 41⟩,
  ⟨3, 5, 1, 820⟩, ⟨6, 5, -1, 851⟩, ⟨6, 5, 1, 566⟩, ⟨7, 6, -1, 92⟩, ⟨7, 6, 1, 267⟩,
  ⟨13, 11, -1, 4⟩, ⟨5, 7, 1, 19⟩, ⟨5, 8, 1, 31⟩, ⟨7, 9, -1, 16⟩, ⟨11, 9, -1, 164⟩,
  ⟨7, 11, -1, 12⟩, ⟨8, 11, -1, 20⟩
]
private def spSegs5 : List Seg := [
  ⟨9, 16, 3, 5, 16, 27⟩, ⟨3, 5, 5, 8, 33, 53⟩, ⟨5, 8, 7, 11, 12, 19⟩,
  ⟨7, 11, 2, 3, 23, 36⟩, ⟨2, 3, 5, 7, 22, 31⟩, ⟨5, 7, 8, 11, 13, 18⟩,
  ⟨8, 11, 3, 4, 35, 48⟩, ⟨3, 4, 7, 9, 10, 13⟩, ⟨7, 9, 1, 1, 11, 14⟩,
  ⟨1, 1, 7, 6, 22, 19⟩, ⟨7, 6, 13, 11, 33, 28⟩, ⟨13, 11, 6, 5, 71, 60⟩,
  ⟨6, 5, 11, 9, 17, 14⟩, ⟨11, 9, 5, 4, 60, 49⟩, ⟨5, 4, 1003, 800, 84, 67⟩
]
private def spEntry5 : CoverEntry := ⟨10000, 1, 9, 16, 1003, 800, spRows5, spSegs5⟩

private def spRows6 : List Row := [
  ⟨1, 1, -1, 15448⟩, ⟨1, 1, 1, 12510⟩, ⟨1, 2, 1, 9996⟩, ⟨2, 3, -1, 1220⟩, ⟨2, 3, 1, 2212⟩,
  ⟨3, 4, -1, 539⟩, ⟨3, 4, 1, 325⟩, ⟨5, 4, -1, 3058⟩, ⟨5, 4, 1, 1393⟩, ⟨3, 5, -1, 32⟩,
  ⟨3, 5, 1, 793⟩, ⟨6, 5, -1, 550⟩, ⟨6, 5, 1, 631⟩, ⟨7, 6, -1, 38⟩, ⟨7, 6, 1, 386⟩,
  ⟨13, 11, 1, 5⟩, ⟨28, 23, -1, 4⟩, ⟨5, 7, 1, 16⟩, ⟨17, 22, -1, 1⟩, ⟨5, 8, 1, 32⟩,
  ⟨10, 13, 1, 1⟩, ⟨11, 9, -1, 51⟩, ⟨17, 14, 1, 4⟩, ⟨7, 9, -1, 10⟩, ⟨24, 19, -1, 393⟩,
  ⟨7, 11, -1, 11⟩, ⟨13, 18, -1, 1⟩, ⟨32, 27, -1, 1⟩, ⟨8, 11, -1, 21⟩
]
private def spSegs6 : List Seg := [
  ⟨19, 32, 3, 5, 25, 42⟩, ⟨3, 5, 5, 8, 33, 53⟩, ⟨5, 8, 7, 11, 12, 19⟩,
  ⟨7, 11, 2, 3, 23, 36⟩, ⟨2, 3, 5, 7, 22, 31⟩, ⟨5, 7, 13, 18, 18, 25⟩,
  ⟨13, 18, 8, 11, 86, 119⟩, ⟨8, 11, 3, 4, 35, 48⟩, ⟨3, 4, 10, 13, 33, 43⟩,
  ⟨10, 13, 17, 22, 27, 35⟩, ⟨17, 22, 7, 9, 75, 97⟩, ⟨7, 9, 1, 1, 11, 14⟩,
  ⟨1, 1, 7, 6, 36, 31⟩, ⟨7, 6, 13, 11, 72, 61⟩, ⟨13, 11, 32, 27, 45, 38⟩,
  ⟨32, 27, 6, 5, 51, 43⟩, ⟨6, 5, 17, 14, 74, 61⟩, ⟨17, 14, 28, 23, 45, 37⟩,
  ⟨28, 23, 11, 9, 123, 101⟩, ⟨11, 9, 5, 4, 60, 49⟩, ⟨5, 4, 4037, 3200, 179, 142⟩
]
private def spEntry6 : CoverEntry := ⟨10000, 1, 19, 32, 4037, 3200, spRows6, spSegs6⟩

private def spRows7 : List Row := [
  ⟨1, 1, -1, 16090⟩, ⟨1, 1, 1, 13543⟩, ⟨2, 3, -1, 2510⟩, ⟨2, 3, 1, 3896⟩, ⟨3, 4, -1, 863⟩,
  ⟨3, 4, 1, 583⟩, ⟨5, 4, -1, 2920⟩, ⟨5, 4, 1, 1748⟩, ⟨3, 5, 1, 4116⟩, ⟨4, 5, -1, 420⟩,
  ⟨4, 5, 1, 1⟩, ⟨6, 5, -1, 464⟩, ⟨6, 5, 1, 608⟩, ⟨7, 6, -1, 13⟩, ⟨7, 6, 1, 354⟩,
  ⟨12, 19, 1, 10⟩, ⟨5, 7, 1, 42⟩, ⟨11, 9, -1, 45⟩, ⟨13, 11, 1, 8⟩, ⟨7, 9, -1, 19⟩,
  ⟨5, 8, 1, 118⟩, ⟨14, 11, -1, 1160⟩, ⟨7, 11, -1, 12⟩, ⟨10, 13, 1, 5⟩, ⟨19, 16, -1, 11⟩,
  ⟨17, 14, 1, 8⟩, ⟨8, 11, -1, 22⟩
]
private def spSegs7 : List Seg := [
  ⟨77, 128, 5, 8, 38, 61⟩, ⟨5, 8, 12, 19, 53, 84⟩, ⟨12, 19, 7, 11, 19, 30⟩,
  ⟨7, 11, 2, 3, 23, 36⟩, ⟨2, 3, 5, 7, 22, 31⟩, ⟨5, 7, 8, 11, 13, 18⟩,
  ⟨8, 11, 3, 4, 35, 48⟩, ⟨3, 4, 10, 13, 33, 43⟩, ⟨10, 13, 7, 9, 17, 22⟩,
  ⟨7, 9, 4, 5, 46, 59⟩, ⟨4, 5, 1, 1, 25, 31⟩, ⟨1, 1, 7, 6, 50, 43⟩,
  ⟨7, 6, 13, 11, 72, 61⟩, ⟨13, 11, 19, 16, 32, 27⟩, ⟨19, 16, 6, 5, 63, 53⟩,
  ⟨6, 5, 17, 14, 74, 61⟩, ⟨17, 14, 11, 9, 28, 23⟩, ⟨11, 9, 5, 4, 60, 49⟩,
  ⟨5, 4, 2031, 1600, 62, 49⟩
]
private def spEntry7 : CoverEntry := ⟨10000, 1, 77, 128, 2031, 1600, spRows7, spSegs7⟩

private def spRows8 : List Row := [
  ⟨1, 1, -1, 16104⟩, ⟨1, 1, 1, 13703⟩, ⟨2, 3, -1, 2222⟩, ⟨2, 3, 1, 3383⟩, ⟨3, 4, -1, 904⟩,
  ⟨3, 4, 1, 634⟩, ⟨5, 4, -1, 2183⟩, ⟨5, 4, 1, 1343⟩, ⟨3, 5, 1, 3360⟩, ⟨4, 5, -1, 343⟩,
  ⟨4, 5, 1, 10⟩, ⟨6, 5, -1, 446⟩, ⟨6, 5, 1, 602⟩, ⟨7, 6, -1, 9⟩, ⟨7, 6, 1, 252⟩,
  ⟨12, 19, -1, 1⟩, ⟨14, 11, -1, 224⟩, ⟨11, 9, -1, 122⟩, ⟨17, 22, 1, 1⟩, ⟨5, 7, 1, 189⟩,
  ⟨19, 16, -1, 10⟩, ⟨32, 27, 1, 5⟩, ⟨7, 9, -1, 72⟩, ⟨5, 8, 1, 396⟩, ⟨7, 11, -1, 84⟩,
  ⟨13, 18, -1, 2⟩, ⟨19, 30, -1, 2⟩, ⟨13, 11, 1, 47⟩, ⟨10, 13, 1, 18⟩, ⟨28, 23, 1, 1⟩,
  ⟨9, 7, -1, 2071⟩, ⟨8, 11, -1, 47⟩, ⟨19, 15, 1, 69⟩, ⟨17, 14, 1, 34⟩, ⟨5, 7, -1, 102⟩,
  ⟨13, 18, 1, 8⟩, ⟨8, 11, 1, 20⟩, ⟨7, 11, 1, 117⟩, ⟨13, 11, -1, 22⟩, ⟨7, 9, 1, 34⟩,
  ⟨19, 15, -1, 85⟩, ⟨5, 8, -1, 156⟩, ⟨14, 11, 1, 76⟩, ⟨10, 13, -1, 12⟩, ⟨19, 16, 1, 6⟩,
  ⟨17, 14, -1, 16⟩, ⟨11, 9, 1, 62⟩, ⟨17, 22, -1, 6⟩, ⟨28, 23, -1, 5⟩, ⟨32, 27, -1, 1⟩,
  ⟨19, 30, 1, 3⟩, ⟨33, 26, -1, 8⟩, ⟨12, 19, 1, 22⟩
]
private def spSegs8 : List Seg := [
  ⟨39, 64, 5, 8, 18, 29⟩, ⟨5, 8, 12, 19, 41, 65⟩, ⟨12, 19, 19, 30, 50, 79⟩,
  ⟨19, 30, 7, 11, 45, 71⟩, ⟨7, 11, 2, 3, 41, 64⟩, ⟨2, 3, 5, 7, 80, 113⟩,
  ⟨5, 7, 13, 18, 31, 43⟩, ⟨13, 18, 8, 11, 21, 29⟩, ⟨8, 11, 3, 4, 27, 37⟩,
  ⟨3, 4, 10, 13, 23, 30⟩, ⟨10, 13, 17, 22, 27, 35⟩, ⟨17, 22, 7, 9, 41, 53⟩,
  ⟨7, 9, 4, 5, 18, 23⟩, ⟨4, 5, 1, 1, 37, 46⟩, ⟨1, 1, 7, 6, 57, 49⟩,
  ⟨7, 6, 13, 11, 33, 28⟩, ⟨13, 11, 32, 27, 77, 65⟩, ⟨32, 27, 19, 16, 51, 43⟩,
  ⟨19, 16, 6, 5, 44, 37⟩, ⟨6, 5, 17, 14, 40, 33⟩, ⟨17, 14, 28, 23, 45, 37⟩,
  ⟨28, 23, 11, 9, 67, 55⟩, ⟨11, 9, 5, 4, 38, 31⟩, ⟨5, 4, 19, 15, 67, 53⟩,
  ⟨19, 15, 33, 26, 52, 41⟩, ⟨33, 26, 14, 11, 146, 115⟩, ⟨14, 11, 257, 200, 167, 131⟩
]
private def spEntry8 : CoverEntry := ⟨10000, 1, 39, 64, 257, 200, spRows8, spSegs8⟩

private def spRows9 : List Row := [
  ⟨1, 1, -1, 15486⟩, ⟨1, 1, 1, 13518⟩, ⟨2, 3, -1, 2736⟩, ⟨2, 3, 1, 4458⟩, ⟨4, 3, -1, 6194⟩,
  ⟨3, 4, -1, 899⟩, ⟨3, 4, 1, 652⟩, ⟨5, 4, -1, 1425⟩, ⟨5, 4, 1, 727⟩, ⟨4, 5, -1, 495⟩,
  ⟨4, 5, 1, 15⟩, ⟨6, 5, -1, 223⟩, ⟨6, 5, 1, 357⟩, ⟨14, 11, -1, 17⟩, ⟨11, 9, -1, 17⟩,
  ⟨5, 7, 1, 60⟩, ⟨19, 16, -1, 1⟩, ⟨7, 9, -1, 14⟩, ⟨5, 8, 1, 1988⟩, ⟨13, 11, 1, 10⟩,
  ⟨10, 13, 1, 13⟩, ⟨9, 7, -1, 372⟩, ⟨8, 11, -1, 15⟩, ⟨19, 15, 1, 9⟩, ⟨17, 14, 1, 12⟩
]
private def spSegs9 : List Seg := [
  ⟨5, 8, 2, 3, 23, 36⟩, ⟨2, 3, 5, 7, 22, 31⟩, ⟨5, 7, 8, 11, 13, 18⟩,
  ⟨8, 11, 3, 4, 35, 48⟩, ⟨3, 4, 10, 13, 33, 43⟩, ⟨10, 13, 7, 9, 17, 22⟩,
  ⟨7, 9, 4, 5, 46, 59⟩, ⟨4, 5, 1, 1, 41, 51⟩, ⟨1, 1, 13, 11, 20, 17⟩,
  ⟨13, 11, 19, 16, 51, 43⟩, ⟨19, 16, 6, 5, 63, 53⟩, ⟨6, 5, 17, 14, 74, 61⟩,
  ⟨17, 14, 11, 9, 28, 23⟩, ⟨11, 9, 5, 4, 60, 49⟩, ⟨5, 4, 19, 15, 62, 49⟩,
  ⟨19, 15, 14, 11, 33, 26⟩, ⟨14, 11, 9, 7, 93, 73⟩, ⟨9, 7, 1053, 800, 67, 52⟩
]
private def spEntry9 : CoverEntry := ⟨10000, 1, 5, 8, 1053, 800, spRows9, spSegs9⟩

private def spRows10 : List Row := [
  ⟨1, 1, -1, 14358⟩, ⟨1, 1, 1, 14583⟩, ⟨2, 3, -1, 1599⟩, ⟨2, 3, 1, 5885⟩, ⟨4, 3, -1, 5694⟩,
  ⟨4, 3, 1, 2146⟩, ⟨3, 4, -1, 927⟩, ⟨3, 4, 1, 1055⟩, ⟨5, 4, -1, 996⟩, ⟨5, 4, 1, 943⟩,
  ⟨4, 5, -1, 474⟩, ⟨4, 5, 1, 106⟩, ⟨6, 5, -1, 78⟩, ⟨6, 5, 1, 466⟩
]
private def spSegs10 : List Seg := [
  ⟨21, 32, 2, 3, 23, 35⟩, ⟨2, 3, 3, 4, 21, 29⟩, ⟨3, 4, 4, 5, 7, 9⟩,
  ⟨4, 5, 1, 1, 13, 16⟩, ⟨1, 1, 6, 5, 25, 21⟩, ⟨6, 5, 5, 4, 11, 9⟩,
  ⟨5, 4, 4, 3, 37, 29⟩, ⟨4, 3, 539, 400, 97, 72⟩
]
private def spEntry10 : CoverEntry := ⟨10000, 1, 21, 32, 539, 400, spRows10, spSegs10⟩

private def spRows11 : List Row := [
  ⟨1, 1, -1, 13515⟩, ⟨1, 1, 1, 15213⟩, ⟨2, 3, 1, 6212⟩, ⟨4, 3, -1, 4760⟩, ⟨4, 3, 1, 2485⟩,
  ⟨3, 4, -1, 738⟩, ⟨3, 4, 1, 1421⟩, ⟨5, 4, -1, 704⟩, ⟨5, 4, 1, 913⟩, ⟨4, 5, -1, 367⟩,
  ⟨4, 5, 1, 227⟩, ⟨6, 5, -1, 39⟩, ⟨6, 5, 1, 565⟩, ⟨8, 11, 1, 15⟩, ⟨15, 11, -1, 1182⟩,
  ⟨7, 9, 1, 11⟩, ⟨11, 9, 1, 6⟩, ⟨13, 16, 1, 1⟩, ⟨9, 7, -1, 83⟩, ⟨22, 27, -1, 1⟩,
  ⟨27, 22, -1, 2⟩, ⟨9, 11, -1, 8⟩, ⟨14, 11, 1, 8⟩, ⟨18, 23, -1, 1⟩, ⟨5, 7, 1, 339⟩,
  ⟨16, 13, -1, 21⟩, ⟨11, 15, -1, 10⟩, ⟨11, 14, -1, 16⟩
]
private def spSegs11 : List Seg := [
  ⟨11, 16, 5, 7, 42, 59⟩, ⟨5, 7, 8, 11, 53, 73⟩, ⟨8, 11, 11, 15, 19, 26⟩,
  ⟨11, 15, 3, 4, 36, 49⟩, ⟨3, 4, 7, 9, 38, 49⟩, ⟨7, 9, 18, 23, 25, 32⟩,
  ⟨18, 23, 11, 14, 119, 152⟩, ⟨11, 14, 4, 5, 48, 61⟩, ⟨4, 5, 13, 16, 43, 53⟩,
  ⟨13, 16, 22, 27, 35, 43⟩, ⟨22, 27, 9, 11, 97, 119⟩, ⟨9, 11, 1, 1, 5, 6⟩,
  ⟨1, 1, 6, 5, 25, 21⟩, ⟨6, 5, 11, 9, 72, 59⟩, ⟨11, 9, 27, 22, 38, 31⟩,
  ⟨27, 22, 16, 13, 178, 145⟩, ⟨16, 13, 5, 4, 53, 43⟩, ⟨5, 4, 14, 11, 61, 48⟩,
  ⟨14, 11, 9, 7, 37, 29⟩, ⟨9, 7, 4, 3, 40, 31⟩, ⟨4, 3, 2181, 1600, 61, 45⟩
]
private def spEntry11 : CoverEntry := ⟨10000, 1, 11, 16, 2181, 1600, spRows11, spSegs11⟩

private def spRows12 : List Row := [
  ⟨1, 1, -1, 13514⟩, ⟨1, 1, 1, 15433⟩, ⟨2, 3, 1, 6216⟩, ⟨4, 3, -1, 4472⟩, ⟨4, 3, 1, 2744⟩,
  ⟨3, 4, -1, 722⟩, ⟨3, 4, 1, 1412⟩, ⟨5, 4, -1, 672⟩, ⟨5, 4, 1, 909⟩, ⟨4, 5, -1, 368⟩,
  ⟨4, 5, 1, 226⟩, ⟨6, 5, -1, 17⟩, ⟨6, 5, 1, 497⟩, ⟨8, 11, 1, 19⟩, ⟨7, 9, 1, 11⟩,
  ⟨27, 22, -1, 1⟩, ⟨9, 7, -1, 61⟩, ⟨13, 16, 1, 1⟩, ⟨22, 27, -1, 1⟩, ⟨11, 9, 1, 8⟩,
  ⟨11, 8, -1, 1992⟩, ⟨9, 11, -1, 8⟩, ⟨16, 13, -1, 14⟩, ⟨18, 23, -1, 1⟩, ⟨5, 7, 1, 358⟩,
  ⟨14, 11, 1, 14⟩, ⟨11, 15, -1, 8⟩, ⟨11, 14, -1, 13⟩
]
private def spSegs12 : List Seg := [
  ⟨45, 64, 5, 7, 92, 129⟩, ⟨5, 7, 8, 11, 53, 73⟩, ⟨8, 11, 11, 15, 19, 26⟩,
  ⟨11, 15, 3, 4, 36, 49⟩, ⟨3, 4, 7, 9, 38, 49⟩, ⟨7, 9, 18, 23, 25, 32⟩,
  ⟨18, 23, 11, 14, 119, 152⟩, ⟨11, 14, 4, 5, 48, 61⟩, ⟨4, 5, 13, 16, 43, 53⟩,
  ⟨13, 16, 22, 27, 35, 43⟩, ⟨22, 27, 9, 11, 97, 119⟩, ⟨9, 11, 1, 1, 14, 17⟩,
  ⟨1, 1, 6, 5, 61, 51⟩, ⟨6, 5, 11, 9, 72, 59⟩, ⟨11, 9, 27, 22, 38, 31⟩,
  ⟨27, 22, 16, 13, 178, 145⟩, ⟨16, 13, 5, 4, 53, 43⟩, ⟨5, 4, 14, 11, 61, 48⟩,
  ⟨14, 11, 9, 7, 23, 18⟩, ⟨9, 7, 4, 3, 40, 31⟩, ⟨4, 3, 4387, 3200, 49, 36⟩
]
private def spEntry12 : CoverEntry := ⟨10000, 1, 45, 64, 4387, 3200, spRows12, spSegs12⟩

private def spRows13 : List Row := [
  ⟨1, 1, -1, 13506⟩, ⟨1, 1, 1, 15419⟩, ⟨2, 3, 1, 6178⟩, ⟨4, 3, -1, 4488⟩, ⟨4, 3, 1, 2708⟩,
  ⟨3, 4, -1, 748⟩, ⟨3, 4, 1, 1426⟩, ⟨5, 4, -1, 668⟩, ⟨5, 4, 1, 900⟩, ⟨4, 5, -1, 372⟩,
  ⟨4, 5, 1, 231⟩, ⟨6, 5, -1, 17⟩, ⟨6, 5, 1, 495⟩, ⟨8, 11, 1, 11⟩, ⟨7, 9, 1, 13⟩,
  ⟨27, 22, -1, 1⟩, ⟨9, 7, -1, 62⟩, ⟨13, 16, 1, 1⟩, ⟨22, 27, -1, 1⟩, ⟨11, 9, 1, 9⟩,
  ⟨11, 8, -1, 2047⟩, ⟨9, 11, -1, 7⟩, ⟨16, 13, -1, 14⟩, ⟨5, 7, 1, 354⟩, ⟨14, 11, 1, 13⟩,
  ⟨11, 15, -1, 11⟩, ⟨11, 14, -1, 12⟩
]
private def spSegs13 : List Seg := [
  ⟨91, 128, 5, 7, 307, 430⟩, ⟨5, 7, 8, 11, 53, 73⟩, ⟨8, 11, 11, 15, 19, 26⟩,
  ⟨11, 15, 3, 4, 36, 49⟩, ⟨3, 4, 7, 9, 38, 49⟩, ⟨7, 9, 11, 14, 18, 23⟩,
  ⟨11, 14, 4, 5, 48, 61⟩, ⟨4, 5, 13, 16, 43, 53⟩, ⟨13, 16, 22, 27, 35, 43⟩,
  ⟨22, 27, 9, 11, 97, 119⟩, ⟨9, 11, 1, 1, 14, 17⟩, ⟨1, 1, 6, 5, 61, 51⟩,
  ⟨6, 5, 11, 9, 72, 59⟩, ⟨11, 9, 27, 22, 38, 31⟩, ⟨27, 22, 16, 13, 178, 145⟩,
  ⟨16, 13, 5, 4, 53, 43⟩, ⟨5, 4, 14, 11, 61, 48⟩, ⟨14, 11, 9, 7, 23, 18⟩,
  ⟨9, 7, 4, 3, 40, 31⟩, ⟨4, 3, 8799, 6400, 49, 36⟩
]
private def spEntry13 : CoverEntry := ⟨10000, 1, 91, 128, 8799, 6400, spRows13, spSegs13⟩

private def spRows14 : List Row := [
  ⟨1, 1, -1, 13820⟩, ⟨1, 1, 1, 16310⟩, ⟨4, 3, -1, 3759⟩, ⟨4, 3, 1, 2723⟩, ⟨3, 4, -1, 1365⟩,
  ⟨3, 4, 1, 2145⟩, ⟨5, 4, -1, 682⟩, ⟨5, 4, 1, 956⟩, ⟨4, 5, -1, 624⟩, ⟨4, 5, 1, 470⟩,
  ⟨6, 5, -1, 17⟩, ⟨6, 5, 1, 365⟩, ⟨5, 6, -1, 243⟩, ⟨5, 6, 1, 9⟩, ⟨26, 19, 1, 2⟩,
  ⟨8, 11, 1, 244⟩, ⟨7, 9, 1, 127⟩, ⟨27, 22, -1, 1⟩, ⟨9, 7, -1, 209⟩, ⟨13, 16, 1, 11⟩,
  ⟨22, 27, -1, 5⟩, ⟨11, 9, 1, 81⟩, ⟨11, 8, -1, 1065⟩, ⟨15, 11, 1, 168⟩, ⟨23, 18, 1, 5⟩,
  ⟨41, 30, 1, 4⟩, ⟨9, 11, -1, 48⟩, ⟨16, 13, -1, 23⟩, ⟨18, 23, -1, 4⟩, ⟨5, 7, 1, 1952⟩,
  ⟨14, 11, 1, 59⟩, ⟨11, 15, -1, 55⟩, ⟨11, 14, -1, 35⟩, ⟨18, 23, 1, 10⟩, ⟨13, 16, -1, 5⟩,
  ⟨15, 11, -1, 230⟩, ⟨11, 8, 1, 603⟩, ⟨9, 7, 1, 125⟩, ⟨7, 9, -1, 74⟩, ⟨9, 11, 1, 24⟩,
  ⟨11, 9, -1, 41⟩, ⟨14, 11, -1, 30⟩, ⟨23, 18, -1, 9⟩, ⟨8, 11, -1, 99⟩, ⟨11, 15, 1, 57⟩,
  ⟨27, 22, 1, 6⟩, ⟨11, 14, 1, 19⟩, ⟨16, 13, 1, 15⟩, ⟨22, 27, 1, 1⟩, ⟨41, 30, -1, 5⟩,
  ⟨19, 26, 1, 22⟩, ⟨26, 19, -1, 44⟩, ⟨37, 29, 1, 3⟩, ⟨24, 31, -1, 1⟩, ⟨28, 23, 1, 1⟩,
  ⟨23, 28, -1, 2⟩, ⟨34, 25, -1, 5⟩, ⟨39, 32, -1, 1⟩, ⟨24, 31, 1, 1⟩, ⟨19, 14, 1, 23⟩,
  ⟨14, 19, -1, 29⟩, ⟨33, 26, 1, 5⟩, ⟨40, 29, -1, 241⟩, ⟨17, 22, 1, 3⟩, ⟨22, 17, -1, 9⟩,
  ⟨21, 29, 1, 13⟩, ⟨37, 30, -1, 1⟩
]
private def spSegs14 : List Seg := [
  ⟨183, 256, 21, 29, 34, 47⟩, ⟨21, 29, 8, 11, 29, 40⟩, ⟨8, 11, 19, 26, 84, 115⟩,
  ⟨19, 26, 11, 15, 30, 41⟩, ⟨11, 15, 14, 19, 25, 34⟩, ⟨14, 19, 3, 4, 31, 42⟩,
  ⟨3, 4, 17, 22, 27, 35⟩, ⟨17, 22, 24, 31, 65, 84⟩, ⟨24, 31, 7, 9, 55, 71⟩,
  ⟨7, 9, 18, 23, 43, 55⟩, ⟨18, 23, 11, 14, 29, 37⟩, ⟨11, 14, 4, 5, 26, 33⟩,
  ⟨4, 5, 13, 16, 30, 37⟩, ⟨13, 16, 22, 27, 35, 43⟩, ⟨22, 27, 9, 11, 53, 65⟩,
  ⟨9, 11, 23, 28, 32, 39⟩, ⟨23, 28, 5, 6, 37, 45⟩, ⟨5, 6, 1, 1, 21, 25⟩,
  ⟨1, 1, 6, 5, 31, 26⟩, ⟨6, 5, 28, 23, 45, 37⟩, ⟨28, 23, 39, 32, 67, 55⟩,
  ⟨39, 32, 11, 9, 128, 105⟩, ⟨11, 9, 27, 22, 65, 53⟩, ⟨27, 22, 16, 13, 43, 35⟩,
  ⟨16, 13, 37, 30, 53, 43⟩, ⟨37, 30, 5, 4, 58, 47⟩, ⟨5, 4, 33, 26, 52, 41⟩,
  ⟨33, 26, 14, 11, 47, 37⟩, ⟨14, 11, 37, 29, 162, 127⟩, ⟨37, 29, 23, 18, 60, 47⟩,
  ⟨23, 18, 9, 7, 55, 43⟩, ⟨9, 7, 22, 17, 31, 24⟩, ⟨22, 17, 4, 3, 35, 27⟩,
  ⟨4, 3, 19, 14, 42, 31⟩, ⟨19, 14, 34, 25, 53, 39⟩, ⟨34, 25, 15, 11, 151, 111⟩,
  ⟨15, 11, 41, 30, 97, 71⟩, ⟨41, 30, 26, 19, 108, 79⟩, ⟨26, 19, 11, 8, 167, 122⟩,
  ⟨11, 8, 1103, 800, 266, 193⟩
]
private def spEntry14 : CoverEntry := ⟨10000, 1, 183, 256, 1103, 800, spRows14, spSegs14⟩

private def spRows15 : List Row := [
  ⟨1, 1, -1, 13737⟩, ⟨1, 1, 1, 16049⟩, ⟨4, 3, -1, 3370⟩, ⟨4, 3, 1, 2196⟩, ⟨3, 4, -1, 1390⟩,
  ⟨3, 4, 1, 2173⟩, ⟨5, 4, -1, 663⟩, ⟨5, 4, 1, 905⟩, ⟨4, 5, -1, 592⟩, ⟨4, 5, 1, 444⟩,
  ⟨6, 5, -1, 11⟩, ⟨6, 5, 1, 334⟩, ⟨7, 5, -1, 3439⟩, ⟨5, 6, -1, 234⟩, ⟨5, 6, 1, 7⟩,
  ⟨8, 11, 1, 223⟩, ⟨26, 19, -1, 21⟩, ⟨26, 19, 1, 4⟩, ⟨7, 9, 1, 124⟩, ⟨27, 22, -1, 2⟩,
  ⟨9, 7, -1, 192⟩, ⟨13, 16, 1, 17⟩, ⟨22, 27, -1, 4⟩, ⟨11, 9, 1, 64⟩, ⟨11, 8, -1, 368⟩,
  ⟨15, 11, 1, 83⟩, ⟨41, 30, 1, 9⟩, ⟨23, 18, 1, 4⟩, ⟨9, 11, -1, 41⟩, ⟨16, 13, -1, 21⟩,
  ⟨18, 23, -1, 4⟩, ⟨5, 7, 1, 1984⟩, ⟨14, 11, 1, 47⟩, ⟨19, 26, -1, 1⟩, ⟨11, 15, -1, 55⟩,
  ⟨11, 14, -1, 33⟩, ⟨11, 8, 1, 141⟩, ⟨18, 23, 1, 11⟩, ⟨9, 7, 1, 111⟩, ⟨7, 9, -1, 71⟩,
  ⟨15, 11, -1, 132⟩, ⟨11, 9, -1, 36⟩, ⟨9, 11, 1, 25⟩, ⟨27, 22, 1, 5⟩, ⟨8, 11, -1, 92⟩,
  ⟨11, 15, 1, 70⟩, ⟨23, 18, -1, 13⟩, ⟨14, 11, -1, 25⟩, ⟨16, 13, 1, 11⟩, ⟨13, 16, -1, 10⟩,
  ⟨11, 14, 1, 21⟩, ⟨41, 30, -1, 10⟩, ⟨22, 27, 1, 2⟩, ⟨19, 26, 1, 21⟩
]
private def spSegs15 : List Seg := [
  ⟨23, 32, 8, 11, 29, 40⟩, ⟨8, 11, 19, 26, 103, 141⟩, ⟨19, 26, 11, 15, 30, 41⟩,
  ⟨11, 15, 3, 4, 64, 87⟩, ⟨3, 4, 7, 9, 113, 146⟩, ⟨7, 9, 18, 23, 43, 55⟩,
  ⟨18, 23, 11, 14, 29, 37⟩, ⟨11, 14, 4, 5, 26, 33⟩, ⟨4, 5, 13, 16, 30, 37⟩,
  ⟨13, 16, 22, 27, 35, 43⟩, ⟨22, 27, 9, 11, 53, 65⟩, ⟨9, 11, 5, 6, 23, 28⟩,
  ⟨5, 6, 1, 1, 41, 49⟩, ⟨1, 1, 6, 5, 55, 46⟩, ⟨6, 5, 11, 9, 28, 23⟩,
  ⟨11, 9, 27, 22, 65, 53⟩, ⟨27, 22, 16, 13, 43, 35⟩, ⟨16, 13, 5, 4, 37, 30⟩,
  ⟨5, 4, 14, 11, 221, 174⟩, ⟨14, 11, 23, 18, 37, 29⟩, ⟨23, 18, 9, 7, 55, 43⟩,
  ⟨9, 7, 4, 3, 115, 89⟩, ⟨4, 3, 15, 11, 53, 39⟩, ⟨15, 11, 41, 30, 56, 41⟩,
  ⟨41, 30, 26, 19, 67, 49⟩, ⟨26, 19, 11, 8, 89, 65⟩, ⟨11, 8, 2231, 1600, 40, 29⟩
]
private def spEntry15 : CoverEntry := ⟨10000, 1, 23, 32, 2231, 1600, spRows15, spSegs15⟩

private def spRows16 : List Row := [
  ⟨1, 1, -1, 12525⟩, ⟨1, 1, 1, 14521⟩, ⟨3, 2, -1, 10118⟩, ⟨4, 3, -1, 2034⟩, ⟨4, 3, 1, 1223⟩,
  ⟨3, 4, -1, 1409⟩, ⟨3, 4, 1, 2685⟩, ⟨5, 4, -1, 450⟩, ⟨5, 4, 1, 666⟩, ⟨4, 5, -1, 588⟩,
  ⟨4, 5, 1, 573⟩, ⟨6, 5, 1, 222⟩, ⟨7, 5, -1, 596⟩, ⟨7, 5, 1, 52⟩, ⟨5, 6, -1, 276⟩,
  ⟨5, 6, 1, 44⟩, ⟨9, 7, -1, 132⟩, ⟨27, 22, 1, 2⟩, ⟨11, 15, 1, 548⟩, ⟨9, 11, -1, 40⟩,
  ⟨26, 19, 1, 1⟩, ⟨11, 8, -1, 129⟩, ⟨16, 13, -1, 15⟩, ⟨7, 9, 1, 148⟩, ⟨22, 27, 1, 2⟩,
  ⟨11, 9, 1, 54⟩, ⟨15, 11, 1, 38⟩, ⟨11, 14, -1, 34⟩, ⟨14, 19, -1, 42⟩, ⟨23, 18, 1, 3⟩,
  ⟨13, 16, 1, 8⟩, ⟨14, 11, 1, 29⟩, ⟨11, 8, 1, 64⟩, ⟨9, 7, 1, 84⟩, ⟨7, 9, -1, 49⟩,
  ⟨26, 19, -1, 9⟩, ⟨9, 11, 1, 33⟩, ⟨16, 13, 1, 11⟩, ⟨11, 9, -1, 22⟩, ⟨11, 14, 1, 32⟩,
  ⟨15, 11, -1, 28⟩, ⟨22, 27, -1, 3⟩, ⟨14, 19, 1, 101⟩, ⟨23, 18, -1, 9⟩, ⟨14, 11, -1, 12⟩,
  ⟨17, 23, -1, 3⟩, ⟨18, 23, 1, 7⟩
]
private def spSegs16 : List Seg := [
  ⟨47, 64, 14, 19, 92, 125⟩, ⟨14, 19, 17, 23, 48, 65⟩, ⟨17, 23, 3, 4, 37, 50⟩,
  ⟨3, 4, 7, 9, 86, 111⟩, ⟨7, 9, 18, 23, 79, 101⟩, ⟨18, 23, 11, 14, 29, 37⟩,
  ⟨11, 14, 4, 5, 26, 33⟩, ⟨4, 5, 13, 16, 43, 53⟩, ⟨13, 16, 22, 27, 35, 43⟩,
  ⟨22, 27, 9, 11, 53, 65⟩, ⟨9, 11, 5, 6, 23, 28⟩, ⟨5, 6, 1, 1, 26, 31⟩,
  ⟨1, 1, 6, 5, 43, 36⟩, ⟨6, 5, 11, 9, 28, 23⟩, ⟨11, 9, 27, 22, 119, 97⟩,
  ⟨27, 22, 16, 13, 43, 35⟩, ⟨16, 13, 5, 4, 37, 30⟩, ⟨5, 4, 14, 11, 33, 26⟩,
  ⟨14, 11, 23, 18, 37, 29⟩, ⟨23, 18, 9, 7, 55, 43⟩, ⟨9, 7, 4, 3, 53, 41⟩,
  ⟨4, 3, 15, 11, 34, 25⟩, ⟨15, 11, 26, 19, 41, 30⟩, ⟨26, 19, 11, 8, 89, 65⟩,
  ⟨11, 8, 7, 5, 69, 50⟩, ⟨7, 5, 141, 100, 52, 37⟩
]
private def spEntry16 : CoverEntry := ⟨10000, 1, 47, 64, 141, 100, spRows16, spSegs16⟩

private def spRows17 : List Row := [
  ⟨1, 1, -1, 11559⟩, ⟨1, 1, 1, 15743⟩, ⟨3, 2, -1, 9627⟩, ⟨4, 3, -1, 2018⟩, ⟨4, 3, 1, 1357⟩,
  ⟨3, 4, 1, 4129⟩, ⟨5, 4, -1, 305⟩, ⟨5, 4, 1, 701⟩, ⟨4, 5, -1, 548⟩, ⟨4, 5, 1, 821⟩,
  ⟨7, 5, -1, 696⟩, ⟨7, 5, 1, 29⟩, ⟨5, 6, -1, 323⟩, ⟨5, 6, 1, 135⟩
]
private def spSegs17 : List Seg := [
  ⟨3, 4, 4, 5, 11, 14⟩, ⟨4, 5, 5, 6, 9, 11⟩, ⟨5, 6, 1, 1, 11, 13⟩,
  ⟨1, 1, 5, 4, 11, 9⟩, ⟨5, 4, 4, 3, 9, 7⟩, ⟨4, 3, 7, 5, 37, 27⟩,
  ⟨7, 5, 589, 400, 31, 22⟩
]
private def spEntry17 : CoverEntry := ⟨10000, 1, 3, 4, 589, 400, spRows17, spSegs17⟩

private def spRows18 : List Row := [
  ⟨1, 1, -1, 11337⟩, ⟨1, 1, 1, 17612⟩, ⟨3, 2, -1, 8360⟩, ⟨3, 2, 1, 3462⟩, ⟨4, 3, -1, 1444⟩,
  ⟨4, 3, 1, 1389⟩, ⟨5, 4, -1, 127⟩, ⟨5, 4, 1, 873⟩, ⟨4, 5, 1, 2397⟩, ⟨7, 5, -1, 666⟩,
  ⟨7, 5, 1, 96⟩, ⟨5, 6, -1, 325⟩, ⟨5, 6, 1, 550⟩, ⟨11, 8, -1, 2⟩, ⟨9, 7, 1, 5⟩,
  ⟨6, 7, -1, 40⟩, ⟨20, 13, -1, 744⟩, ⟨11, 13, 1, 15⟩, ⟨9, 11, 1, 139⟩
]
private def spSegs18 : List Seg := [
  ⟨13, 16, 9, 11, 139, 170⟩, ⟨9, 11, 5, 6, 47, 57⟩, ⟨5, 6, 11, 13, 60, 71⟩,
  ⟨11, 13, 6, 7, 17, 20⟩, ⟨6, 7, 1, 1, 31, 36⟩, ⟨1, 1, 5, 4, 21, 17⟩,
  ⟨5, 4, 9, 7, 59, 46⟩, ⟨9, 7, 4, 3, 22, 17⟩, ⟨4, 3, 11, 8, 26, 19⟩,
  ⟨11, 8, 7, 5, 73, 53⟩, ⟨7, 5, 3, 2, 31, 22⟩, ⟨3, 2, 307, 200, 118, 77⟩
]
private def spEntry18 : CoverEntry := ⟨10000, 1, 13, 16, 307, 200, spRows18, spSegs18⟩

private def spRows19 : List Row := [
  ⟨1, 1, -1, 8900⟩, ⟨1, 1, 1, 19332⟩, ⟨3, 2, -1, 6271⟩, ⟨3, 2, 1, 4511⟩, ⟨4, 3, -1, 1150⟩,
  ⟨4, 3, 1, 1805⟩, ⟨5, 4, -1, 20⟩, ⟨5, 4, 1, 807⟩, ⟨7, 5, -1, 345⟩, ⟨7, 5, 1, 186⟩,
  ⟨8, 5, -1, 4369⟩, ⟨7, 8, 1, 1401⟩, ⟨11, 8, 1, 18⟩, ⟨11, 7, -1, 104⟩, ⟨9, 7, 1, 25⟩,
  ⟨14, 9, 1, 50⟩, ⟨13, 10, -1, 16⟩, ⟨17, 12, -1, 17⟩, ⟨18, 13, -1, 12⟩
]
private def spSegs19 : List Seg := [
  ⟨7, 8, 1, 1, 57, 64⟩, ⟨1, 1, 5, 4, 46, 37⟩, ⟨5, 4, 9, 7, 59, 46⟩,
  ⟨9, 7, 13, 10, 22, 17⟩, ⟨13, 10, 4, 3, 43, 33⟩, ⟨4, 3, 11, 8, 48, 35⟩,
  ⟨11, 8, 18, 13, 29, 21⟩, ⟨18, 13, 7, 5, 79, 57⟩, ⟨7, 5, 17, 12, 24, 17⟩,
  ⟨17, 12, 3, 2, 27, 19⟩, ⟨3, 2, 14, 9, 45, 29⟩, ⟨14, 9, 11, 7, 25, 16⟩,
  ⟨11, 7, 639, 400, 96, 61⟩
]
private def spEntry19 : CoverEntry := ⟨10000, 1, 7, 8, 639, 400, spRows19, spSegs19⟩

private def spRows20 : List Row := [
  ⟨1, 1, -1, 5713⟩, ⟨1, 1, 1, 21919⟩, ⟨3, 2, -1, 4920⟩, ⟨3, 2, 1, 4278⟩, ⟨4, 3, -1, 769⟩,
  ⟨4, 3, 1, 1439⟩, ⟨5, 3, -1, 6405⟩, ⟨7, 5, -1, 318⟩, ⟨7, 5, 1, 210⟩, ⟨8, 5, -1, 1004⟩,
  ⟨8, 5, 1, 252⟩
]
private def spSegs20 : List Seg := [
  ⟨15, 16, 1, 1, 16, 17⟩, ⟨1, 1, 4, 3, 9, 7⟩, ⟨4, 3, 7, 5, 11, 8⟩,
  ⟨7, 5, 3, 2, 17, 12⟩, ⟨3, 2, 8, 5, 11, 7⟩, ⟨8, 5, 83, 50, 21, 13⟩
]
private def spEntry20 : CoverEntry := ⟨10000, 1, 15, 16, 83, 50, spRows20, spSegs20⟩

private def spreadCover33 : List CoverEntry := [spEntry0, spEntry1, spEntry2, spEntry3, spEntry4, spEntry5, spEntry6, spEntry7, spEntry8, spEntry9, spEntry10, spEntry11, spEntry12, spEntry13, spEntry14, spEntry15, spEntry16, spEntry17, spEntry18, spEntry19, spEntry20]

private theorem spread33_ok : checkSpreadCover 33 50 0 1 spreadCover33 = true := by
  decide +kernel

end HarmonicData

namespace OMA.R_mo_338528_R2_H2_R1

open OMA.S_mo_338528 (u)

/-- Universal harmonic slope lower bound: every nonnegative no-three-collinear sequence satisfies
`132 * n < 125 * f n` (`limsup f(n)/n ≥ 132/125 = 1.056`) infinitely often. -/
theorem universal_slope_132_125 {f : ℕ → ℕ}
    (hf : ∀ i j n : ℕ, i < j → j < n →
      ((f j : ℤ) - f i) * ((n : ℤ) - j) ≠ ((f n : ℤ) - f j) * ((j : ℤ) - i)) :
    ∀ N : ℕ, ∃ n ≥ N, 132 * n < 125 * f n := by
  intro N
  obtain ⟨n, hn, hlt⟩ := HarmonicCert.harmonic_limsup_gt hf HarmonicData.cert132_ok N
  exact ⟨n, hn, by omega⟩

/-- Universal spread lower bound: no no-three-collinear sequence `f : ℕ → ℤ` can eventually stay
inside any slope band `[α, β]` of width `β - α < 33 / 50` (`0.66`). -/
theorem universal_spread_33_50 {f : ℕ → ℤ}
    (hf : ∀ i j n : ℕ, i < j → j < n →
      (f j - f i) * ((n : ℤ) - j) ≠ (f n - f j) * ((j : ℤ) - i))
    {α β : ℝ} (hgap : β - α < (33 : ℝ) / 50)
    {N0 : ℕ} (hband : ∀ n ≥ N0, α * (n : ℝ) ≤ (f n : ℝ) ∧ (f n : ℝ) ≤ β * (n : ℝ)) :
    False :=
  HarmonicCert.harmonic_spread_of_cover hf (by decide : (0 : ℤ) < 50)
    HarmonicData.spread33_ok hgap hband

/-- Applied to `u`: `u` cannot eventually stay inside any slope band of width `< 33 / 50`. -/
theorem u_spread_33_50 {α β : ℝ} (hgap : β - α < (33 : ℝ) / 50)
    {N0 : ℕ} (hband : ∀ n ≥ N0, α * (n : ℝ) ≤ (u n : ℝ) ∧ (u n : ℝ) ≤ β * (n : ℝ)) :
    False :=
  universal_spread_33_50 SecantBridge.u_noThree hgap (fun n hn => by
    have h := hband n hn
    simpa only [Int.cast_natCast] using h)

/-- Certified high-slope peak recurrence `132 * M < 125 * u M` (`1.056`), proved unconditionally
inside this file as `h1_holds`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ M ≥ N, 132 * M < 125 * u M

/-- Open single-pass coprime-direction injectivity residual: for every height `v ≥ 10`, there
exist prover-chosen height and index thresholds `B ≥ v` and `K` such that after every high-slope
peak `132 * M < 125 * u M`, some position `n ≥ M` has pairwise distinct normalized lattice
directions from `(n, v)` to all retained high-tail graph points `S = {i ∈ [K, n) | B < u i}`. -/
def H2 : Prop :=
  ∀ v : ℕ, 10 ≤ v → ∃ B K : ℕ, v ≤ B ∧
    ∀ M : ℕ, 132 * M < 125 * u M →
      ∃ n : ℕ, M ≤ n ∧
        let S := (Finset.Ico K n).filter (fun i => B < u i)
        (S.image fun i =>
          ((u i - v) / Nat.gcd (u i - v) (n - i),
           (n - i) / Nat.gcd (u i - v) (n - i))).card = S.card

/-- `H1` holds unconditionally via `universal_slope_132_125`. -/
theorem h1_holds : H1 := universal_slope_132_125 SecantBridge.u_noThree

/-- Main reduction theorem: feeds certified `132/125` peaks above the low-secant cutoff into `H2`
and translates single-pass direction injectivity via `LatticeRay.card_iff` to deduce
`OMA.R_mo_338528_R2.H2`. -/
theorem main : H1 → H2 → OMA.R_mo_338528_R2.H2 := by
  intro hpeaks_all hhigh v hv N
  obtain ⟨B, K, hvB, hpeaks⟩ := hhigh v hv
  obtain ⟨N0, hlow⟩ := SecantBridge.low_secants_eventually_free v B K hvB
  obtain ⟨M, hM_ge, hM_peak⟩ := hpeaks_all (max N N0)
  obtain ⟨n, hn_ge, hcard⟩ := hpeaks M hM_peak
  have hfree := (LatticeRay.card_iff u v B K n hvB).mpr hcard
  refine ⟨n, le_trans (le_max_left N N0) (le_trans hM_ge hn_ge), fun j hj i hi hne => ?_⟩
  by_cases hlow_case : u i ≤ B ∨ u j ≤ B ∨ i < K
  · exact hlow n (le_trans (le_max_right N N0) (le_trans hM_ge hn_ge)) j hj i hi hne hlow_case
  · push Not at hlow_case
    obtain ⟨hiB, hjB, hiK⟩ := hlow_case
    by_cases hup : u i < u j
    · intro heq
      have hpos1 : (0 : ℤ) < (u j : ℤ) - u i := by omega
      have hpos2 : (0 : ℤ) < (n : ℤ) - j := by omega
      have hpos3 : (0 : ℤ) < (j : ℤ) - i := by omega
      have hprod : (0 : ℤ) < ((v : ℤ) - u j) * ((j : ℤ) - i) := by
        rw [← heq]; exact mul_pos hpos1 hpos2
      have hv_gt : (u j : ℤ) < v := by nlinarith
      omega
    · exact hfree j hj i hi hiK hjB (by omega)

/-- Exact equivalence: zero strength is lost in reducing `OMA.R_mo_338528_R2.H2` to `H2`. -/
theorem exact_equivalence : OMA.R_mo_338528_R2.H2 ↔ H2 := by
  constructor
  · intro h v hv
    refine ⟨v, 0, le_rfl, fun M _ => ?_⟩
    obtain ⟨n, hn, hfree⟩ := h v hv M
    refine ⟨n, hn, (LatticeRay.card_iff u v v 0 n le_rfl).mp ?_⟩
    exact fun j hj i hi _ _ hlt => hfree j hj i hi (by omega)
  · exact main h1_holds

end OMA.R_mo_338528_R2_H2_R1
