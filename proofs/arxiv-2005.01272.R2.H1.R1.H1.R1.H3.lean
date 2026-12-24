import OMAReductions.R_arxiv_2005_01272_R2_H1_R1_H1_R1

namespace LeafAgClean
open OMA.S_arxiv_2005_01272
private abbrev PS := PowerSeries
private abbrev LP := LaurentPolynomial
private abbrev W := ℚ
private lemma pE {R : Type*} [Semiring R] {f g : PowerSeries R} (h : ∀ n, PowerSeries.coeff n f = PowerSeries.coeff n g) : f = g := PowerSeries.ext h
private noncomputable abbrev pC {R : Type*} [Semiring R] := PowerSeries.C (R := R)
private noncomputable abbrev pK {R : Type*} [Semiring R] := PowerSeries.coeff (R := R)
private noncomputable abbrev pM {R : Type*} [Semiring R] := PowerSeries.mk (R := R)
private noncomputable abbrev pF {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) := PowerSeries.map φ
open Finset (range Icc sum_congr mem_range mem_Icc mem_filter mem_univ mem_singleton mem_insert sum_bij sum_eq_zero sum_subset sum_add_distrib sum_sub_distrib mul_sum sum_mul prod_congr prod_range_succ prod_empty sum_range_succ sum_range_zero sum_range_one sum_insert sum_singleton sum_empty prod_singleton range_one Icc_subset_Icc mem_image sum_comm mem_union_right mem_product sum_image mem_union_left univ sum_eq_single mem_coe range_zero sum_pair sum_neg_distrib mem_sdiff prod_range_one)
open PowerSeries (X coeff_mk coeff_mul coeff_one coeff_C coeff_C_mul coeff_X_pow coeff_X_pow_mul' constantCoeff coeff_zero_eq_constantCoeff coeff_map map_C map_X coeff_X_pow_mul)
open Int (cast_add cast_mul cast_sub cast_neg cast_one cast_zero cast_natCast cast_ofNat natCast_nonneg even_or_odd ediv_nonneg mul_ediv_cancel_left toNat_natCast toNat_of_nonneg)
open LaurentPolynomial (T)
open Nat (le_of_lt_succ lt_succ_self reduceSub reduceAdd)
open Units (val_one val_mul)
private lemma mtf {α : Type*} {s : Set α} (h : s.Finite) {x : α} : x ∈ h.toFinset ↔ x ∈ s := Set.Finite.mem_toFinset h


lemma tri_even_dvd (m : ℤ) : (2 : ℤ) ∣ m * (m - 1) := by
  rcases even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  . exact ⟨t * (m - 1), by rw [ht]; ring⟩
  . exact ⟨m * t, by rw [ht]; ring⟩
lemma tri_succ (m : ℤ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  have h1 : (2 : ℤ) ∣ m * (m - 1) := tri_even_dvd m
  have h2 : (m + 1) * m = m * (m - 1) + 2 * m := by ring
  rw [h2, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
lemma tri_pred (m : ℤ) : m * (m - 1) / 2 = (m - 1) * (m - 2) / 2 + (m - 1) := by
  have := tri_succ (m - 1)
  have h1 : (m - 1) + 1 = m := by ring
  have h2 : (m - 1) - 1 = m - 2 := by ring
  rwa [h1, h2] at this
structure ThetaSeries (K : Type*) [Zero K] where
  coeff : ℤ -> ℤ -> K
  finite_below : ∀ r N : ℤ, { p : ℤ × ℤ | p.2 + r * p.1 ≤ N /\ coeff p.1 p.2 ≠ 0 }.Finite
namespace ThetaSeries
variable {K : Type*}
theorem eq_iff [Zero K] {f g : ThetaSeries K} (h : ∀ m n, f.coeff m n = g.coeff m n) :
    f = g := by
  cases f; cases g; congr 1; funext m n; exact h m n
noncomputable def minSlope [Zero K] (f : ThetaSeries K) (r : ℤ) : ℤ := by
  classical
  exact if h : (f.finite_below r 0).toFinset.Nonempty then
    (f.finite_below r 0).toFinset.inf' h (fun p => p.2 + r * p.1)
  else 0
lemma minSlope_le [Zero K] (f : ThetaSeries K) (r : ℤ) {m n : ℤ}
    (h : f.coeff m n ≠ 0) : f.minSlope r ≤ n + r * m := by
  classical
  unfold minSlope
  split_ifs with hs
  . by_cases hle : n + r * m ≤ 0
    . have hmem : (m, n) ∈ (f.finite_below r 0).toFinset :=
        (mtf _).2 ⟨by dsimp only; exact hle, h⟩
      exact Finset.inf'_le (fun p : ℤ × ℤ => p.2 + r * p.1) hmem
    . obtain ⟨p, hp⟩ := hs
      have hp0 : p.2 + r * p.1 ≤ 0 := ((mtf _).1 hp).1
      exact le_trans (Finset.inf'_le (fun p : ℤ × ℤ => p.2 + r * p.1) hp) (le_trans hp0 (by omega))
  . by_contra hlt
    push Not at hlt
    have hmem : (m, n) ∈ (f.finite_below r 0).toFinset :=
      (mtf _).2 ⟨by dsimp only; exact le_of_lt hlt, h⟩
    exact hs ⟨(m, n), hmem⟩
lemma finite_at_q [Zero K] (f : ThetaSeries K) (n : ℤ) :
    { m : ℤ | f.coeff m n ≠ 0 }.Finite := by
  have h := (f.finite_below 0 n).image Prod.fst
  refine h.subset ?_
  intro m hm
  exact ⟨(m, n), ⟨by simp, hm⟩, rfl⟩
lemma finite_at_slope_eq [Zero K] (f : ThetaSeries K) (r N : ℤ) :
    { m : ℤ | f.coeff m (N - r * m) ≠ 0 }.Finite := by
  have h := (f.finite_below r N).image Prod.fst
  refine h.subset ?_
  intro m hm
  exact ⟨(m, N - r * m), ⟨by dsimp only; omega, hm⟩, rfl⟩
def zero [Zero K] : ThetaSeries K where
  coeff := fun _ _ => 0
  finite_below := fun _ _ => by simp
noncomputable def monomial [Zero K] (a b : ℤ) (c : K) : ThetaSeries K where
  coeff := fun m n => by classical exact if m = a /\ n = b then c else 0
  finite_below := fun _ _ => by
    refine (Set.finite_singleton (a, b)).subset ?_
    rintro ⟨m, n⟩ ⟨_, hne⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    by_contra h
    exact hne (by classical simp [h])
noncomputable def C [Zero K] (c : K) : ThetaSeries K := monomial 0 0 c
noncomputable def one [Zero K] [One K] : ThetaSeries K := C 1
def add [AddMonoid K] (f g : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => f.coeff m n + g.coeff m n
  finite_below := fun r N => by
    refine ((f.finite_below r N).union (g.finite_below r N)).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    by_cases hf : f.coeff m n = 0
    . right; refine ⟨hle, ?_⟩; intro hg; apply hne; simp [hf, hg]
    . left; exact ⟨hle, hf⟩
def neg [AddGroup K] (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => -f.coeff m n
  finite_below := fun r N => by
    refine (f.finite_below r N).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    exact ⟨hle, fun h => hne (by simp [h])⟩
def smul [Semiring K] (c : K) (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => c * f.coeff m n
  finite_below := fun r N => by
    refine (f.finite_below r N).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    exact ⟨hle, fun h => hne (by simp [h])⟩
lemma mul_support_finite [Semiring K] (f g : ThetaSeries K) (m n : ℤ) :
    { p : ℤ × ℤ | f.coeff p.1 p.2 ≠ 0 /\ g.coeff (m - p.1) (n - p.2) ≠ 0 }.Finite := by
  have h := f.finite_below 0 (n - g.minSlope 0)
  refine h.subset ?_
  rintro ⟨m1, n1⟩ ⟨hf, hg⟩
  have hbg : g.minSlope 0 ≤ (n - n1) + 0 * (m - m1) := g.minSlope_le 0 hg
  simp only [zero_mul, add_zero] at hbg
  exact ⟨by dsimp only; omega, hf⟩
noncomputable def mul [Semiring K] (f g : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => by
    classical
    exact ∑ p ∈ (mul_support_finite f g m n).toFinset,
      f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2)
  finite_below := fun r N => by
    classical
    let sf := (f.finite_below r (N - g.minSlope r)).toFinset
    let sg := (g.finite_below r (N - f.minSlope r)).toFinset
    refine ((sf ×ˢ sg).image (fun pq : (ℤ × ℤ) × (ℤ × ℤ) =>
      (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle
    have hex : ∃ p ∈ (mul_support_finite f g m n).toFinset,
        f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (sum_eq_zero hall)
    rcases hex with ⟨⟨m1, n1⟩, hp, _⟩
    have ⟨hf, hg⟩ := (mtf _).1 hp
    have hbf : f.minSlope r ≤ n1 + r * m1 := f.minSlope_le r hf
    have hbg : g.minSlope r ≤ (n - n1) + r * (m - m1) := g.minSlope_le r hg
    have hsum : (n1 + r * m1) + ((n - n1) + r * (m - m1)) = n + r * m := by ring
    have h1 : n1 + r * m1 ≤ N - g.minSlope r := by linarith
    have h2 : (n - n1) + r * (m - m1) ≤ N - f.minSlope r := by linarith
    refine mem_coe.2 (mem_image.2 ⟨((m1, n1), (m - m1, n - n1)), ?_, by simp⟩)
    exact mem_product.2 ⟨(mtf _).2 ⟨by dsimp only; exact h1, hf⟩,
      (mtf _).2 ⟨by dsimp only; exact h2, hg⟩⟩
lemma mul_coeff_eq_sum [Semiring K] (f g : ThetaSeries K) (m n : ℤ)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g.coeff (m - p.1) (n - p.2) ≠ 0 -> p ∈ S) :
    (mul f g).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) := by
  classical
  change ∑ p ∈ (mul_support_finite f g m n).toFinset, _ = _
  refine sum_subset ?_ ?_
  . intro p hp
    have ⟨hf, hg⟩ := (mtf _).1 hp
    exact hS p hf hg
  . intro p _ hp
    rw [mtf] at hp
    change ¬ (f.coeff p.1 p.2 ≠ 0 /\ g.coeff (m - p.1) (n - p.2) ≠ 0) at hp
    by_cases hf : f.coeff p.1 p.2 = 0
    . simp [hf]
    . have hg : g.coeff (m - p.1) (n - p.2) = 0 := by tauto
      simp [hg]
lemma mul_coeff_eq_sum_pairs [Semiring K] (f g : ThetaSeries K) (m n : ℤ)
    (Sf Sg : Finset (ℤ × ℤ))
    (hSf : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g.coeff (m - p.1) (n - p.2) ≠ 0 -> p ∈ Sf)
    (hSg : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g.coeff (m - p.1) (n - p.2) ≠ 0 ->
      (m - p.1, n - p.2) ∈ Sg) :
    (mul f g).coeff m n =
      ∑ p ∈ Sf, ∑ q ∈ Sg, if p.1 + q.1 = m /\ p.2 + q.2 = n then f.coeff p.1 p.2 * g.coeff q.1 q.2 else 0 := by
  classical
  rw [mul_coeff_eq_sum f g m n Sf hSf]
  refine sum_congr rfl fun p _ => ?_
  by_cases hfg : f.coeff p.1 p.2 ≠ 0 /\ g.coeff (m - p.1) (n - p.2) ≠ 0
  . have hmem : (m - p.1, n - p.2) ∈ Sg := hSg p hfg.1 hfg.2
    rw [sum_eq_single (m - p.1, n - p.2)]
    . simp
    . intro q _ hne
      have : ¬ (p.1 + q.1 = m /\ p.2 + q.2 = n) := by
        rintro ⟨h1, h2⟩; apply hne; ext <;> omega
      simp [this]
    . intro hnot; exact absurd hmem hnot
  . have hzero : f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) = 0 := by
      by_cases hf : f.coeff p.1 p.2 = 0
      . simp [hf]
      . have hg : g.coeff (m - p.1) (n - p.2) = 0 := by tauto
        simp [hg]
    rw [hzero]
    symm
    refine sum_eq_zero fun q _ => ?_
    split_ifs with heq
    . have hq1 : q.1 = m - p.1 := by omega
      have hq2 : q.2 = n - p.2 := by omega
      rw [hq1, hq2, hzero]
    . rfl
lemma mul_comm_aux [CommSemiring K] (f g : ThetaSeries K) : mul f g = mul g f := by
  classical
  apply eq_iff; intro m n
  let sf := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  let sg := (g.finite_below 0 (n - f.minSlope 0)).toFinset
  have hL := mul_coeff_eq_sum_pairs f g m n sf sg
    (fun p hf hg => by
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩)
    (fun p hf hg => by
      have hbf := f.minSlope_le 0 hf; simp only [zero_mul, add_zero] at hbf
      exact (mtf _).2 ⟨by simp; omega, hg⟩)
  have hR := mul_coeff_eq_sum_pairs g f m n sg sf
    (fun q hg hf => by
      have hbf := f.minSlope_le 0 hf; simp only [zero_mul, add_zero] at hbf
      exact (mtf _).2 ⟨by simp; omega, hg⟩)
    (fun q hg hf => by
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩)
  rw [hL, hR, sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p.1 + q.1 = m /\ p.2 + q.2 = n
  . have h' : q.1 + p.1 = m /\ q.2 + p.2 = n := ⟨by omega, by omega⟩
    simp [h, h', mul_comm]
  . have h' : ¬ (q.1 + p.1 = m /\ q.2 + p.2 = n) := by rintro ⟨h1, h2⟩; exact h ⟨by omega, by omega⟩
    simp [h, h']
lemma mul_assoc_aux [Semiring K] (f g h : ThetaSeries K) :
    mul (mul f g) h = mul f (mul g h) := by
  classical
  apply eq_iff; intro m n
  let sf := (f.finite_below 0 (n - g.minSlope 0 - h.minSlope 0)).toFinset
  let sg := (g.finite_below 0 (n - f.minSlope 0 - h.minSlope 0)).toFinset
  let sh := (h.finite_below 0 (n - f.minSlope 0 - g.minSlope 0)).toFinset
  let sfg := (sf ×ˢ sg).image (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
  let sgh := (sg ×ˢ sh).image (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
  have hLHS : (mul (mul f g) h).coeff m n =
      ∑ p ∈ sf, ∑ q ∈ sg, ∑ r ∈ sh,
        if p.1 + q.1 + r.1 = m /\ p.2 + q.2 + r.2 = n
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
    rw [mul_coeff_eq_sum_pairs (mul f g) h m n sfg sh]
    . have hstep : ∀ u ∈ sfg, ∀ r ∈ sh,
          (if u.1 + r.1 = m /\ u.2 + r.2 = n then (mul f g).coeff u.1 u.2 * h.coeff r.1 r.2 else 0) =
          ∑ p ∈ sf, ∑ q ∈ sg,
            if (p.1 + q.1 = u.1 /\ p.2 + q.2 = u.2) /\ (u.1 + r.1 = m /\ u.2 + r.2 = n)
            then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
        intro u _ r hr
        by_cases hur : u.1 + r.1 = m /\ u.2 + r.2 = n
        . have hrle : h.minSlope 0 ≤ r.2 := by
            have hr' := ((mtf _).1 hr).2
            have := h.minSlope_le 0 hr'; simp only [zero_mul, add_zero] at this; exact this
          rw [if_pos hur]
          rw [mul_coeff_eq_sum_pairs f g u.1 u.2 sf sg]
          . rw [sum_mul]
            refine sum_congr rfl fun p _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun q _ => ?_
            by_cases hpq : p.1 + q.1 = u.1 /\ p.2 + q.2 = u.2
            . simp [hpq, hur]
            . simp [hpq]
          . intro p hf hg
            have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
            exact (mtf _).2 ⟨by simp; omega, hf⟩
          . intro p hf hg
            have hbf := f.minSlope_le 0 hf; simp only [zero_mul, add_zero] at hbf
            exact (mtf _).2 ⟨by simp; omega, hg⟩
        . rw [if_neg hur]
          symm
          refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
          simp [hur]
      trans ∑ u ∈ sfg, ∑ r ∈ sh, ∑ p ∈ sf, ∑ q ∈ sg,
        if (p.1 + q.1 = u.1 /\ p.2 + q.2 = u.2) /\ (u.1 + r.1 = m /\ u.2 + r.2 = n)
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0
      . exact sum_congr rfl fun u hu => sum_congr rfl fun r hr => hstep u hu r hr
      . trans ∑ p ∈ sf, ∑ q ∈ sg, ∑ r ∈ sh, ∑ u ∈ sfg,
          if (p.1 + q.1 = u.1 /\ p.2 + q.2 = u.2) /\ (u.1 + r.1 = m /\ u.2 + r.2 = n)
          then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0
        . rw [sum_comm]
          trans ∑ r ∈ sh, ∑ p ∈ sf, ∑ q ∈ sg, ∑ u ∈ sfg,
            if (p.1 + q.1 = u.1 /\ p.2 + q.2 = u.2) /\ (u.1 + r.1 = m /\ u.2 + r.2 = n)
            then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0
          . refine sum_congr rfl fun r _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun p _ => ?_
            rw [sum_comm]
          . rw [sum_comm]
            refine sum_congr rfl fun p _ => ?_
            rw [sum_comm]
        . refine sum_congr rfl fun p hp => sum_congr rfl fun q hq =>
            sum_congr rfl fun r _ => ?_
          have hmem : (p.1 + q.1, p.2 + q.2) ∈ sfg :=
            mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, rfl⟩
          rw [sum_eq_single (p.1 + q.1, p.2 + q.2)]
          . simp
          . intro u _ hne
            have : ¬ ((p.1 + q.1 = u.1 /\ p.2 + q.2 = u.2) /\ (u.1 + r.1 = m /\ u.2 + r.2 = n)) := by
              rintro ⟨⟨h1, h2⟩, _⟩; apply hne; ext <;> omega
            simp [this]
          . intro hnot; exact absurd hmem hnot
    . intro u hfg hh
      have hex : ∃ p ∈ (mul_support_finite f g u.1 u.2).toFinset,
          f.coeff p.1 p.2 * g.coeff (u.1 - p.1) (u.2 - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hfg (sum_eq_zero hall)
      rcases hex with ⟨p, hp, _⟩
      have ⟨hf, hg⟩ := (mtf _).1 hp
      have hbf := f.minSlope_le 0 hf; have hbg := g.minSlope_le 0 hg; have hbh := h.minSlope_le 0 hh
      simp only [zero_mul, add_zero] at hbf hbg hbh
      refine mem_image.2 ⟨(p, (u.1 - p.1, u.2 - p.2)), mem_product.2 ⟨?_, ?_⟩, by simp⟩
      . exact (mtf _).2 ⟨by simp; omega, hf⟩
      . exact (mtf _).2 ⟨by simp; omega, hg⟩
    . intro u hfg hh
      have hex : ∃ p ∈ (mul_support_finite f g u.1 u.2).toFinset,
          f.coeff p.1 p.2 * g.coeff (u.1 - p.1) (u.2 - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hfg (sum_eq_zero hall)
      rcases hex with ⟨p, hp, _⟩
      have ⟨hf, hg⟩ := (mtf _).1 hp
      have hbf := f.minSlope_le 0 hf; have hbg := g.minSlope_le 0 hg
      simp only [zero_mul, add_zero] at hbf hbg
      exact (mtf _).2 ⟨by simp; omega, hh⟩
  have hRHS : (mul f (mul g h)).coeff m n =
      ∑ p ∈ sf, ∑ q ∈ sg, ∑ r ∈ sh,
        if p.1 + q.1 + r.1 = m /\ p.2 + q.2 + r.2 = n
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
    rw [mul_coeff_eq_sum_pairs f (mul g h) m n sf sgh]
    . have hstep : ∀ p ∈ sf, ∀ v ∈ sgh,
          (if p.1 + v.1 = m /\ p.2 + v.2 = n then f.coeff p.1 p.2 * (mul g h).coeff v.1 v.2 else 0) =
          ∑ q ∈ sg, ∑ r ∈ sh,
            if (q.1 + r.1 = v.1 /\ q.2 + r.2 = v.2) /\ (p.1 + v.1 = m /\ p.2 + v.2 = n)
            then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
        intro p hp v _
        by_cases hpv : p.1 + v.1 = m /\ p.2 + v.2 = n
        . have hple : f.minSlope 0 ≤ p.2 := by
            have hp' := ((mtf _).1 hp).2
            have := f.minSlope_le 0 hp'; simp only [zero_mul, add_zero] at this; exact this
          rw [if_pos hpv]
          rw [mul_coeff_eq_sum_pairs g h v.1 v.2 sg sh]
          . rw [mul_sum]
            refine sum_congr rfl fun q _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun r _ => ?_
            by_cases hqr : q.1 + r.1 = v.1 /\ q.2 + r.2 = v.2
            . simp [hqr, hpv, mul_assoc]
            . simp [hqr]
          . intro q hg hh
            have hbh := h.minSlope_le 0 hh; simp only [zero_mul, add_zero] at hbh
            exact (mtf _).2 ⟨by simp; omega, hg⟩
          . intro q hg hh
            have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
            exact (mtf _).2 ⟨by simp; omega, hh⟩
        . rw [if_neg hpv]
          symm
          refine sum_eq_zero fun q _ => sum_eq_zero fun r _ => ?_
          simp [hpv]
      refine sum_congr rfl fun p hp => ?_
      trans ∑ v ∈ sgh, ∑ q ∈ sg, ∑ r ∈ sh,
        if (q.1 + r.1 = v.1 /\ q.2 + r.2 = v.2) /\ (p.1 + v.1 = m /\ p.2 + v.2 = n)
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0
      . exact sum_congr rfl fun v hv => hstep p hp v hv
      . rw [sum_comm]
        refine sum_congr rfl fun q hq => ?_
        rw [sum_comm]
        refine sum_congr rfl fun r hr => ?_
        have hmem : (q.1 + r.1, q.2 + r.2) ∈ sgh :=
          mem_image.2 ⟨(q, r), mem_product.2 ⟨hq, hr⟩, rfl⟩
        rw [sum_eq_single (q.1 + r.1, q.2 + r.2)]
        . have heq : (p.1 + (q.1 + r.1) = m /\ p.2 + (q.2 + r.2) = n) ↔
              (p.1 + q.1 + r.1 = m /\ p.2 + q.2 + r.2 = n) := by omega
          simp [heq]
        . intro v _ hne
          have : ¬ ((q.1 + r.1 = v.1 /\ q.2 + r.2 = v.2) /\ (p.1 + v.1 = m /\ p.2 + v.2 = n)) := by
            rintro ⟨⟨h1, h2⟩, _⟩; apply hne; ext <;> omega
          simp [this]
        . intro hnot; exact absurd hmem hnot
    . intro p hf hgh
      have hex : ∃ q ∈ (mul_support_finite g h (m - p.1) (n - p.2)).toFinset,
          g.coeff q.1 q.2 * h.coeff (m - p.1 - q.1) (n - p.2 - q.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hgh (sum_eq_zero hall)
      rcases hex with ⟨q, hq, _⟩
      have ⟨hg, hh⟩ := (mtf _).1 hq
      have hbg := g.minSlope_le 0 hg; have hbh := h.minSlope_le 0 hh
      simp only [zero_mul, add_zero] at hbg hbh
      exact (mtf _).2 ⟨by simp; omega, hf⟩
    . intro p hf hgh
      have hex : ∃ q ∈ (mul_support_finite g h (m - p.1) (n - p.2)).toFinset,
          g.coeff q.1 q.2 * h.coeff (m - p.1 - q.1) (n - p.2 - q.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hgh (sum_eq_zero hall)
      rcases hex with ⟨q, hq, _⟩
      have ⟨hg, hh⟩ := (mtf _).1 hq
      have hbf := f.minSlope_le 0 hf; have hbg := g.minSlope_le 0 hg; have hbh := h.minSlope_le 0 hh
      simp only [zero_mul, add_zero] at hbf hbg hbh
      refine mem_image.2 ⟨(q, (m - p.1 - q.1, n - p.2 - q.2)),
        mem_product.2 ⟨?_, ?_⟩, by ext <;> simp⟩
      . exact (mtf _).2 ⟨by simp; omega, hg⟩
      . exact (mtf _).2 ⟨by simp; omega, hh⟩
  rw [hLHS, hRHS]
lemma left_distrib_aux [Semiring K] (f g h : ThetaSeries K) :
    mul f (add g h) = add (mul f g) (mul f h) := by
  classical
  apply eq_iff; intro m n
  let S := (f.finite_below 0 (n - min (g.minSlope 0) (h.minSlope 0))).toFinset
  have hL : (mul f (add g h)).coeff m n =
      ∑ p ∈ S, f.coeff p.1 p.2 * (g.coeff (m - p.1) (n - p.2) + h.coeff (m - p.1) (n - p.2)) := by
    refine mul_coeff_eq_sum f (add g h) m n S fun p hf hgh => ?_
    have : g.coeff (m - p.1) (n - p.2) ≠ 0 \/ h.coeff (m - p.1) (n - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; apply hgh; change _ + _ = 0; simp [hall.1, hall.2]
    rcases this with hg | hh
    . have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩
    . have hbh := h.minSlope_le 0 hh; simp only [zero_mul, add_zero] at hbh
      exact (mtf _).2 ⟨by simp; omega, hf⟩
  have h1 : (mul f g).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) := by
    refine mul_coeff_eq_sum f g m n S fun p hf hg => ?_
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf⟩
  have h2 : (mul f h).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * h.coeff (m - p.1) (n - p.2) := by
    refine mul_coeff_eq_sum f h m n S fun p hf hh => ?_
    have hbh := h.minSlope_le 0 hh; simp only [zero_mul, add_zero] at hbh
    exact (mtf _).2 ⟨by simp; omega, hf⟩
  change (mul f (add g h)).coeff m n = (mul f g).coeff m n + (mul f h).coeff m n
  rw [hL, h1, h2, <- sum_add_distrib]
  refine sum_congr rfl fun p _ => mul_add _ _ _
lemma mul_monomial_left [Semiring K] (a b : ℤ) (c : K) (f : ThetaSeries K) (m n : ℤ) :
    (mul (monomial a b c) f).coeff m n = c * f.coeff (m - a) (n - b) := by
  classical
  rw [mul_coeff_eq_sum (monomial a b c) f m n {(a, b)}]
  . simp [monomial]
  . intro p hp _
    simp only [mem_singleton]
    by_contra hne
    apply hp
    change (if p.1 = a /\ p.2 = b then c else 0) ≠ 0 at hp
    have : ¬ (p.1 = a /\ p.2 = b) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    simp [this] at hp
instance [Zero K] : Zero (ThetaSeries K) := ⟨zero⟩
noncomputable instance [Zero K] [One K] : One (ThetaSeries K) := ⟨one⟩
instance [AddMonoid K] : Add (ThetaSeries K) := ⟨add⟩
instance [AddGroup K] : Neg (ThetaSeries K) := ⟨neg⟩
instance [AddGroup K] : Sub (ThetaSeries K) := ⟨fun f g => add f (neg g)⟩
noncomputable instance [Semiring K] : Mul (ThetaSeries K) := ⟨mul⟩
noncomputable instance [CommRing K] : CommRing (ThetaSeries K) where
  add_assoc := fun f g h => eq_iff fun _ _ => add_assoc _ _ _
  zero_add := fun f => eq_iff fun _ _ => zero_add _
  add_zero := fun f => eq_iff fun _ _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun f => eq_iff fun _ _ => neg_add_cancel _
  add_comm := fun f g => eq_iff fun _ _ => add_comm _ _
  mul_assoc := mul_assoc_aux
  zero_mul := fun f => eq_iff fun m n => by
    change (mul zero f).coeff m n = 0
    rw [mul_coeff_eq_sum zero f m n ∅]
    . simp
    . intro _ hp _; exact absurd rfl hp
  mul_zero := fun f => by
    change mul f zero = zero
    rw [mul_comm_aux]
    exact eq_iff fun m n => by
      change (mul zero f).coeff m n = 0
      rw [mul_coeff_eq_sum zero f m n ∅]
      . simp
      . intro _ hp _; exact absurd rfl hp
  one_mul := fun f => eq_iff fun m n => by
    change (mul (monomial 0 0 1) f).coeff m n = f.coeff m n
    rw [mul_monomial_left]; simp
  mul_one := fun f => by
    change mul f one = f
    rw [mul_comm_aux]
    exact eq_iff fun m n => by
      change (mul (monomial 0 0 1) f).coeff m n = f.coeff m n
      rw [mul_monomial_left]; simp
  left_distrib := left_distrib_aux
  right_distrib := fun f g h => by
    change mul (add f g) h = add (mul f h) (mul g h)
    rw [mul_comm_aux (add f g) h, left_distrib_aux, mul_comm_aux h f, mul_comm_aux h g]
  mul_comm := mul_comm_aux
@[simp] lemma zero_coeff [CommRing K] (m n : ℤ) : (0 : ThetaSeries K).coeff m n = 0 := rfl
@[simp] lemma add_coeff [CommRing K] (f g : ThetaSeries K) (m n : ℤ) :
    (f + g).coeff m n = f.coeff m n + g.coeff m n := rfl
@[simp] lemma sub_coeff [CommRing K] (f g : ThetaSeries K) (m n : ℤ) :
    (f - g).coeff m n = f.coeff m n - g.coeff m n := (sub_eq_add_neg _ _).symm
@[simp] lemma neg_coeff [CommRing K] (f : ThetaSeries K) (m n : ℤ) :
    (-f).coeff m n = -f.coeff m n := rfl
@[simp] lemma monomial_mul_coeff [CommRing K] (a b : ℤ) (c : K) (f : ThetaSeries K) (m n : ℤ) :
    (monomial a b c * f).coeff m n = c * f.coeff (m - a) (n - b) :=
  mul_monomial_left a b c f m n
noncomputable def Z [CommRing K] : ThetaSeries K := monomial 1 0 1
noncomputable def Q [CommRing K] : ThetaSeries K := monomial 0 1 1
noncomputable def zpow [CommRing K] (a : ℤ) : ThetaSeries K := monomial a 0 1
noncomputable def qpow [CommRing K] (b : ℤ) : ThetaSeries K := monomial 0 b 1
@[simp] lemma zpow_mul_coeff [CommRing K] (a : ℤ) (f : ThetaSeries K) (m n : ℤ) :
    (zpow a * f).coeff m n = f.coeff (m - a) n := by
  simp [zpow]
@[simp] lemma qpow_mul_coeff [CommRing K] (b : ℤ) (f : ThetaSeries K) (m n : ℤ) :
    (qpow b * f).coeff m n = f.coeff m (n - b) := by
  simp [qpow]
@[simp] lemma C_mul_coeff [CommRing K] (c : K) (f : ThetaSeries K) (m n : ℤ) :
    (C c * f).coeff m n = c * f.coeff m n := by
  simp [C]
lemma monomial_mul_monomial [CommRing K] (a1 b1 a2 b2 : ℤ) (c1 c2 : K) :
    monomial a1 b1 c1 * monomial a2 b2 c2 = monomial (a1 + a2) (b1 + b2) (c1 * c2) := by
  classical
  apply eq_iff; intro m n
  rw [monomial_mul_coeff]
  simp only [monomial]
  split_ifs with h1 h2 h2
  . rfl
  . omega
  . omega
  . simp
def shiftZ [CommRing K] (r : ℤ) (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => f.coeff m (n - r * m)
  finite_below := fun s N => by
    have h := (f.finite_below (s + r) N).image (fun p : ℤ × ℤ => (p.1, p.2 + r * p.1))
    refine h.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle
    refine ⟨(m, n - r * m), ⟨?_, hne⟩, by simp⟩
    dsimp only
    have : (n - r * m) + (s + r) * m = n + s * m := by ring
    linarith
@[simp] lemma shiftZ_coeff [CommRing K] (r : ℤ) (f : ThetaSeries K) (m n : ℤ) :
    (shiftZ r f).coeff m n = f.coeff m (n - r * m) := rfl
lemma shiftZ_add [CommRing K] (r : ℤ) (f g : ThetaSeries K) :
    shiftZ r (f + g) = shiftZ r f + shiftZ r g :=
  eq_iff fun _ _ => rfl
lemma shiftZ_sub [CommRing K] (r : ℤ) (f g : ThetaSeries K) :
    shiftZ r (f - g) = shiftZ r f - shiftZ r g :=
  eq_iff fun _ _ => by simp
lemma shiftZ_neg [CommRing K] (r : ℤ) (f : ThetaSeries K) :
    shiftZ r (-f) = -shiftZ r f :=
  eq_iff fun _ _ => rfl
lemma shiftZ_monomial [CommRing K] (r a b : ℤ) (c : K) :
    shiftZ r (monomial a b c) = monomial a (b + r * a) c := by
  classical
  apply eq_iff; intro m n
  simp only [shiftZ_coeff, monomial]
  split_ifs with h1 h2 h2
  . rfl
  . rcases h1 with ⟨rfl, h1b⟩; omega
  . rcases h2 with ⟨rfl, h2b⟩; omega
  . rfl
lemma shiftZ_mul [CommRing K] (r : ℤ) (f g : ThetaSeries K) :
    shiftZ r (f * g) = shiftZ r f * shiftZ r g := by
  classical
  apply eq_iff; intro m n
  let sf := (f.finite_below r (n - g.minSlope r)).toFinset
  let sf' := sf.image (fun p : ℤ × ℤ => (p.1, p.2 + r * p.1))
  change (mul f g).coeff m (n - r * m) = (mul (shiftZ r f) (shiftZ r g)).coeff m n
  rw [mul_coeff_eq_sum f g m (n - r * m) sf]
  . rw [mul_coeff_eq_sum (shiftZ r f) (shiftZ r g) m n sf']
    . rw [sum_image]
      . refine sum_congr rfl fun p _ => ?_
        simp only [shiftZ_coeff]
        congr 2
        . ring
        . ring
      . intro p1 _ p2 _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 : p1.1 = p2.1 := heq.1
        have h2 : p1.2 = p2.2 := by have := heq.2; rw [h1] at this; omega
        exact Prod.ext h1 h2
    . intro p hf hg
      have hbg := g.minSlope_le r hg
      have hsum : (p.2 - r * p.1 + r * p.1) + ((n - p.2 - r * (m - p.1)) + r * (m - p.1)) = n := by ring
      have hle : (p.2 - r * p.1) + r * p.1 ≤ n - g.minSlope r := by linarith
      refine mem_image.2 ⟨(p.1, p.2 - r * p.1), ?_, by simp⟩
      exact (mtf _).2 ⟨by dsimp only; exact hle, hf⟩
  . intro p hf hg
    have hbg := g.minSlope_le r hg
    have hsum : (p.2 + r * p.1) + ((n - r * m - p.2) + r * (m - p.1)) = n := by ring
    exact (mtf _).2 ⟨by linarith, hf⟩
noncomputable def shiftZHom [CommRing K] (r : ℤ) : ThetaSeries K →+* ThetaSeries K where
  toFun := shiftZ r
  map_one' := by
    change shiftZ r (monomial 0 0 (1 : K)) = monomial 0 0 (1 : K)
    rw [shiftZ_monomial]; simp
  map_mul' := shiftZ_mul r
  map_zero' := eq_iff fun _ _ => rfl
  map_add' := shiftZ_add r
lemma shiftZ_comp [CommRing K] (r s : ℤ) (f : ThetaSeries K) :
    shiftZ r (shiftZ s f) = shiftZ (r + s) f := by
  apply eq_iff; intro m n
  simp only [shiftZ_coeff]
  congr 1; ring
theorem liouville_const [CommRing K] {r : ℤ} (hr : r ≠ 0) {f : ThetaSeries K}
    (h : shiftZ r f = f) {m n : ℤ} (hm : m ≠ 0) : f.coeff m n = 0 := by
  by_contra hne
  have hstep : ∀ k : ℤ, f.coeff m (n - k * (r * m)) = f.coeff m n := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have hi : (shiftZ r f).coeff m (n - i * (r * m)) = f.coeff m (n - i * (r * m)) := by rw [h]
      simp only [shiftZ_coeff] at hi
      have heq : n - (↑i + 1) * (r * m) = n - ↑i * (r * m) - r * m := by ring
      rw [heq, hi, ih]
    | pred i ih =>
      have hi : (shiftZ r f).coeff m (n - (-(i : ℤ) - 1) * (r * m)) =
          f.coeff m (n - (-(i : ℤ) - 1) * (r * m)) := by rw [h]
      simp only [shiftZ_coeff] at hi
      have heq : n - (-(i : ℤ) - 1) * (r * m) - r * m = n - (-(i : ℤ)) * (r * m) := by ring
      rw [heq, ih] at hi
      exact hi.symm
  have hrm : r * m ≠ 0 := mul_ne_zero hr hm
  have hinf : ({ p : ℤ × ℤ | p.2 + 0 * p.1 ≤ n /\ f.coeff p.1 p.2 ≠ 0 }).Infinite := by
    let g : ℕ -> ℤ × ℤ := fun k =>
      if 0 < r * m then (m, n - (k : ℤ) * (r * m)) else (m, n - (-(k : ℤ)) * (r * m))
    refine Set.infinite_of_injective_forall_mem (f := g) ?_ ?_
    . intro k1 k2 heq
      dsimp only [g] at heq
      split_ifs at heq with hpos
      . have h2 : n - (k1 : ℤ) * (r * m) = n - (k2 : ℤ) * (r * m) := congrArg Prod.snd heq
        have h3 : ((k1 : ℤ) - (k2 : ℤ)) * (r * m) = 0 := by linarith
        have h4 : (k1 : ℤ) = (k2 : ℤ) := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hrm)
        exact Int.ofNat.inj h4
      . have h2 : n - (-(k1 : ℤ)) * (r * m) = n - (-(k2 : ℤ)) * (r * m) := congrArg Prod.snd heq
        have h3 : ((k2 : ℤ) - (k1 : ℤ)) * (r * m) = 0 := by linarith
        have h4 : (k2 : ℤ) = (k1 : ℤ) := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hrm)
        exact (Int.ofNat.inj h4).symm
    . intro k
      dsimp only [g]
      split_ifs with hpos
      . refine ⟨?_, ?_⟩
        . simp only [zero_mul, add_zero]
          have : (0 : ℤ) ≤ (k : ℤ) * (r * m) := mul_nonneg (natCast_nonneg k) (le_of_lt hpos)
          linarith
        . rw [hstep (k : ℤ)]; exact hne
      . refine ⟨?_, ?_⟩
        . simp only [zero_mul, add_zero]
          have hneg : r * m < 0 := lt_of_le_of_ne (not_lt.1 hpos) hrm
          have : (0 : ℤ) ≤ (-(k : ℤ)) * (r * m) :=
            mul_nonneg_of_nonpos_of_nonpos (by omega) (le_of_lt hneg)
          linarith
        . rw [hstep (-(k : ℤ))]; exact hne
  exact hinf (f.finite_below 0 n)
theorem liouville_zero_pos [CommRing K] {r d s : ℤ} (hr : 0 < r) (hd : 0 < d) (c : K)
    {f : ThetaSeries K} (h : shiftZ r f = monomial d s c * f) : f = 0 := by
  apply eq_iff; intro m0 n0
  rw [zero_coeff]
  by_contra hne
  have hstep : ∀ m n : ℤ, f.coeff m n ≠ 0 -> f.coeff (m - d) (n + r * m - s) ≠ 0 := by
    intro m n hmn
    have heq : (shiftZ r f).coeff m (n + r * m) = (monomial d s c * f).coeff m (n + r * m) := by rw [h]
    simp only [shiftZ_coeff, monomial_mul_coeff, add_sub_cancel_right] at heq
    intro h0
    apply hmn
    rw [heq, h0, mul_zero]
  let mk : ℕ -> ℤ := fun k => m0 - (k : ℤ) * d
  let nk : ℕ -> ℤ := fun k =>
    n0 + (k : ℤ) * (r * m0 - s) - r * d * (((k : ℤ) * ((k : ℤ) - 1)) / 2)
  have hne_k : ∀ k : ℕ, f.coeff (mk k) (nk k) ≠ 0 := by
    intro k
    induction k with
    | zero => simpa [mk, nk] using hne
    | succ k ih =>
      have h1 := hstep (mk k) (nk k) ih
      have hm1 : mk k - d = mk (k + 1) := by dsimp [mk]; ring
      have hn1 : nk k + r * mk k - s = nk (k + 1) := by
        dsimp [mk, nk]
        have htri := tri_succ (k : ℤ)
        have hsub : ((k : ℤ) + 1 - 1) = (k : ℤ) := by ring
        rw [hsub, htri]; ring
      rwa [hm1, hn1] at h1
  have hrd : 1 ≤ r * d := by nlinarith
  let K0 : ℕ := Int.toNat (2 * |r * m0 - s| + 2)
  have hbound : ∀ k : ℕ, nk (k + K0) ≤ n0 := by
    intro k
    dsimp [nk]
    set t : ℤ := ((k + K0 : ℕ) : ℤ)
    have ht0 : 0 ≤ t := natCast_nonneg _
    have ht : 2 * |r * m0 - s| + 2 ≤ t := by dsimp [t, K0]; omega
    have ht2 : 2 * |r * m0 - s| + 1 ≤ t - 1 := by omega
    have hdiv : t * |r * m0 - s| ≤ t * (t - 1) / 2 := by
      have h2 : 2 * (t * |r * m0 - s|) ≤ t * (t - 1) := by nlinarith
      omega
    have hlin : t * (r * m0 - s) ≤ t * |r * m0 - s| := by
      have : r * m0 - s ≤ |r * m0 - s| := le_abs_self _
      nlinarith
    have hmul : t * |r * m0 - s| ≤ r * d * (t * (t - 1) / 2) := by
      have h0 : 0 ≤ t * |r * m0 - s| := mul_nonneg ht0 (abs_nonneg _)
      nlinarith
    have hfinal : n0 + t * (r * m0 - s) - r * d * (t * (t - 1) / 2) ≤ n0 := by linarith
    simpa [t] using hfinal
  have hinf : ({ p : ℤ × ℤ | p.2 + 0 * p.1 ≤ n0 /\ f.coeff p.1 p.2 ≠ 0 }).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (mk (k + K0), nk (k + K0))) ?_ ?_
    . intro k1 k2 heq
      have h1 : mk (k1 + K0) = mk (k2 + K0) := congrArg Prod.fst heq
      dsimp [mk] at h1
      have h1' : ((k1 + K0 : ℕ) : ℤ) * d = ((k2 + K0 : ℕ) : ℤ) * d := by
        push_cast at h1 ⊢; linarith
      have : ((k1 + K0 : ℕ) : ℤ) = ((k2 + K0 : ℕ) : ℤ) := mul_right_cancel₀ (ne_of_gt hd) h1'
      omega
    . intro k
      exact ⟨by simp only [zero_mul, add_zero]; exact hbound k, hne_k (k + K0)⟩
  exact hinf (f.finite_below 0 n0)
theorem liouville_theta1_eq_zero [CommRing K] (c : Kˣ) {f : ThetaSeries K}
    (h : monomial 1 0 (c : K) * shiftZ 1 f = -f) (h0 : ∀ n, f.coeff 0 n = 0) : f = 0 := by
  apply eq_iff; intro m n
  rw [zero_coeff]
  have hrel : ∀ k r : ℤ, (c : K) * f.coeff k (r - k) = -f.coeff (k + 1) r := by
    intro k r
    have heq := congrArg (fun g : ThetaSeries K => g.coeff (k + 1) r) h
    simpa [monomial_mul_coeff, shiftZ_coeff] using heq
  induction m using Int.induction_on generalizing n with
  | zero => exact h0 n
  | succ k ih =>
    have := hrel k n
    rw [ih (n - k), mul_zero] at this
    have := congrArg Neg.neg this
    simpa using this.symm
  | pred k ih =>
    have := hrel (-(k : ℤ) - 1) (n + (-(k : ℤ) - 1))
    have h1 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
    have h2 : n + (-(k : ℤ) - 1) - (-(k : ℤ) - 1) = n := by ring
    rw [h1, h2, ih] at this
    simp only [neg_zero] at this
    have h3 := congrArg (fun x => ((c⁻¹ : Kˣ) : K) * x) this
    simp only [<- mul_assoc, Units.inv_mul, one_mul, mul_zero] at h3
    exact h3
noncomputable def jTheta [CommRing K] : ThetaSeries K where
  coeff := fun m n => by
    classical
    exact if n = m * (m - 1) / 2 then (if Even m then 1 else -1) else 0
  finite_below := fun r N => by
    let B : ℤ := 2 * |r| + |N| + 4
    refine ((Icc (-B) B).image (fun m => (m, m * (m - 1) / 2))).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hn : n = m * (m - 1) / 2 := by
      by_contra h; exact hne (by classical simp [h])
    subst hn
    refine mem_coe.2 (mem_image.2 ⟨m, mem_Icc.2 ?_, rfl⟩)
    have h2 : m * (m - 1) = 2 * (m * (m - 1) / 2) := by
      rcases tri_even_dvd m with ⟨t, ht⟩
      rw [ht, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    have hq : m * (m - 1) + 2 * r * m ≤ 2 * N + 1 := by linarith
    have hr1 : -(|r| * |m|) ≤ r * m := by
      have := neg_abs_le (r * m); rwa [abs_mul] at this
    have hm_abs : |m| ≤ B := by
      by_contra hgt
      push Not at hgt
      have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
      have hm_le : m ≤ |m| := le_abs_self m
      have h1 : m * (m - 1) = |m| * |m| - m := by linarith [hm2]
      have hlow : |m| * (|m| - 1 - 2 * |r|) ≤ 2 * N + 1 := by nlinarith
      have hbig : |N| + 3 ≤ |m| - 1 - 2 * |r| := by dsimp [B] at hgt; linarith
      have hmpos : 4 ≤ |m| := by
        have : 0 ≤ |r| := abs_nonneg r
        have : 0 ≤ |N| := abs_nonneg N
        dsimp [B] at hgt; linarith
      have hN0 : 0 ≤ |N| := abs_nonneg N
      have hmul : 4 * (|N| + 3) ≤ |m| * (|m| - 1 - 2 * |r|) := by nlinarith
      have hNle : N ≤ |N| := le_abs_self N
      linarith
    exact abs_le.1 hm_abs
lemma jTheta_shiftZ [CommRing K] :
    monomial 1 0 (1 : K) * shiftZ 1 (jTheta (K := K)) = -jTheta := by
  classical
  apply eq_iff; intro m n
  simp only [monomial_mul_coeff, shiftZ_coeff, neg_coeff, one_mul, sub_zero, jTheta]
  have htri : m * (m - 1) / 2 = (m - 1) * (m - 1 - 1) / 2 + (m - 1) := by
    have := tri_pred m
    have hsub : m - 1 - 1 = m - 2 := by ring
    rwa [hsub]
  have heq : (n - (m - 1) = (m - 1) * (m - 1 - 1) / 2) ↔ (n = m * (m - 1) / 2) := by omega
  have hev : Even (m - 1) ↔ ¬ Even m := by
    rcases even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    . constructor
      . rintro ⟨s, hs⟩; omega
      . intro h; exact absurd ⟨t, ht⟩ h
    . constructor
      . intro _ ⟨s, hs⟩; omega
      . intro _; exact ⟨t, by omega⟩
  by_cases h1 : n = m * (m - 1) / 2
  . have h2 : n - (m - 1) = (m - 1) * (m - 1 - 1) / 2 := heq.2 h1
    rw [if_pos h2, if_pos h1]
    by_cases hm : Even m
    . have hnm : ¬ Even (m - 1) := fun h => (hev.1 h) hm
      simp [hm, hnm]
    . have hnm : Even (m - 1) := hev.2 hm
      simp [hm, hnm]
  . have h2 : ¬ (n - (m - 1) = (m - 1) * (m - 1 - 1) / 2) := fun h => h1 (heq.1 h)
    rw [if_neg h2, if_neg h1, neg_zero]
noncomputable def embedPS [CommRing K] (f : PS K) : ThetaSeries K where
  coeff := fun m n => by
    classical exact if m = 0 /\ 0 ≤ n then pK n.toNat f else 0
  finite_below := fun r N => by
    refine ((Icc (0 : ℤ) (max 0 N)).image (fun n => ((0 : ℤ), n))).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hmn : m = 0 /\ 0 ≤ n := by
      by_contra h; exact hne (by classical simp [h])
    rcases hmn with ⟨rfl, hn0⟩
    simp only [mul_zero, add_zero] at hle
    exact mem_coe.2 (mem_image.2 ⟨n, mem_Icc.2 ⟨hn0, le_trans hle (le_max_right _ _)⟩, rfl⟩)
@[simp] lemma embedPS_coeff [CommRing K] (f : PS K) (m n : ℤ) :
    (embedPS f).coeff m n = if m = 0 /\ 0 ≤ n then pK n.toNat f else 0 := rfl
lemma embedPS_add [CommRing K] (f g : PS K) :
    embedPS (f + g) = embedPS f + embedPS g := by
  classical
  apply eq_iff; intro m n
  simp only [embedPS_coeff, add_coeff, map_add]
  split_ifs <;> simp
lemma embedPS_mul [CommRing K] (f g : PS K) :
    embedPS (f * g) = embedPS f * embedPS g := by
  classical
  apply eq_iff; intro m n
  change (embedPS (f * g)).coeff m n = (mul (embedPS f) (embedPS g)).coeff m n
  by_cases hmn : m = 0 /\ 0 ≤ n
  . rcases hmn with ⟨rfl, hn0⟩
    lift n to ℕ using hn0
    simp only [embedPS_coeff, natCast_nonneg, and_self, ↓reduceIte, toNat_natCast,
      coeff_mul]
    let S : Finset (ℤ × ℤ) := (range (n + 1)).image (fun k : ℕ => ((0 : ℤ), (k : ℤ)))
    rw [mul_coeff_eq_sum (embedPS f) (embedPS g) 0 (n : ℤ) S]
    . rw [sum_image (by intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Int.ofNat.inj h.2)]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => pK i f * pK j g) n]
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have hsub : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := (Int.ofNat_sub hkn).symm
      simp [hsub]
    . intro p hf hg
      have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by
        by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
      have hp2 : 0 - p.1 = 0 /\ 0 ≤ (n : ℤ) - p.2 := by
        by_contra h; exact hg (by rw [embedPS_coeff, if_neg h])
      rcases hp1 with ⟨hp10, hp20⟩
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hp20
      refine mem_image.2 ⟨k, mem_range.2 (by omega), ?_⟩
      exact Prod.ext hp10.symm hk.symm
  . rw [embedPS_coeff, if_neg hmn]
    rw [mul_coeff_eq_sum (embedPS f) (embedPS g) m n ∅]
    . simp
    . intro p hf hg
      have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
      have hp2 : m - p.1 = 0 /\ 0 ≤ n - p.2 := by by_contra h; exact hg (by rw [embedPS_coeff, if_neg h])
      exact absurd ⟨by omega, by omega⟩ hmn
noncomputable def embedPSHom [CommRing K] : PS K →+* ThetaSeries K where
  toFun := embedPS
  map_one' := by
    classical
    apply eq_iff; intro m n
    change (embedPS 1).coeff m n = (monomial 0 0 (1 : K)).coeff m n
    simp only [embedPS_coeff, monomial]
    by_cases hm : m = 0
    . subst hm
      by_cases hn : n = 0
      . subst hn; simp
      . by_cases h0 : 0 ≤ n
        . have hne : n.toNat ≠ 0 := by omega
          simp [h0, hn, coeff_one, hne]
        . simp [h0, hn]
    . simp [hm]
  map_mul' := embedPS_mul
  map_zero' := by
    classical
    apply eq_iff; intro m n; simp
  map_add' := embedPS_add
lemma shiftZ_embedPS [CommRing K] (r : ℤ) (f : PS K) :
    shiftZ r (embedPS f) = embedPS f := by
  classical
  apply eq_iff; intro m n
  simp only [shiftZ_coeff, embedPS_coeff]
  by_cases hm : m = 0
  . subst hm; simp
  . simp [hm]
def scaleZ [CommRing K] (a : Kˣ) (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => ((a ^ m : Kˣ) : K) * f.coeff m n
  finite_below := fun r N => by
    refine (f.finite_below r N).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    exact ⟨hle, fun h => hne (by simp [h])⟩
@[simp] lemma scaleZ_coeff [CommRing K] (a : Kˣ) (f : ThetaSeries K) (m n : ℤ) :
    (scaleZ a f).coeff m n = ((a ^ m : Kˣ) : K) * f.coeff m n := rfl
lemma scaleZ_mul [CommRing K] (a : Kˣ) (f g : ThetaSeries K) :
    scaleZ a (f * g) = scaleZ a f * scaleZ a g := by
  classical
  apply eq_iff; intro m n
  let S := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  change ((a ^ m : Kˣ) : K) * (mul f g).coeff m n = (mul (scaleZ a f) (scaleZ a g)).coeff m n
  rw [mul_coeff_eq_sum f g m n S, mul_coeff_eq_sum (scaleZ a f) (scaleZ a g) m n S, mul_sum]
  . refine sum_congr rfl fun p _ => ?_
    simp only [scaleZ_coeff]
    have hpow : ((a ^ m : Kˣ) : K) = ((a ^ p.1 : Kˣ) : K) * ((a ^ (m - p.1) : Kˣ) : K) := by
      rw [<- val_mul, <- zpow_add, add_sub_cancel]
    rw [hpow]; ring
  . intro p hf hg
    have hf' : f.coeff p.1 p.2 ≠ 0 := fun h => hf (by simp [h])
    have hg' : g.coeff (m - p.1) (n - p.2) ≠ 0 := fun h => hg (by simp [h])
    have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf'⟩
  . intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf⟩
noncomputable def scaleZHom [CommRing K] (a : Kˣ) : ThetaSeries K →+* ThetaSeries K where
  toFun := scaleZ a
  map_one' := by
    classical
    apply eq_iff; intro m n
    change ((a ^ m : Kˣ) : K) * (monomial 0 0 (1 : K)).coeff m n = (monomial 0 0 (1 : K)).coeff m n
    simp only [monomial]
    split_ifs with h
    . rcases h with ⟨rfl, rfl⟩; simp
    . simp
  map_mul' := scaleZ_mul a
  map_zero' := eq_iff fun _ _ => by simp
  map_add' := fun _ _ => eq_iff fun _ _ => by simp [mul_add]
lemma scaleZ_monomial [CommRing K] (a : Kˣ) (x y : ℤ) (c : K) :
    scaleZ a (monomial x y c) = monomial x y (((a ^ x : Kˣ) : K) * c) := by
  classical
  apply eq_iff; intro m n
  simp only [scaleZ_coeff, monomial]
  split_ifs with h
  . rcases h with ⟨rfl, rfl⟩; rfl
  . simp
def flipZ [CommRing K] (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => f.coeff (-m) n
  finite_below := fun r N => by
    have h := (f.finite_below (-r) N).image (fun p : ℤ × ℤ => (-p.1, p.2))
    refine h.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle
    refine ⟨(-m, n), ⟨?_, hne⟩, by simp⟩
    dsimp only; linarith
@[simp] lemma flipZ_coeff [CommRing K] (f : ThetaSeries K) (m n : ℤ) :
    (flipZ f).coeff m n = f.coeff (-m) n := rfl
lemma flipZ_mul [CommRing K] (f g : ThetaSeries K) :
    flipZ (f * g) = flipZ f * flipZ g := by
  classical
  apply eq_iff; intro m n
  let sf := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  let sf' := sf.image (fun p : ℤ × ℤ => (-p.1, p.2))
  change (mul f g).coeff (-m) n = (mul (flipZ f) (flipZ g)).coeff m n
  rw [mul_coeff_eq_sum f g (-m) n sf, mul_coeff_eq_sum (flipZ f) (flipZ g) m n sf']
  . rw [sum_image (by intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2)]
    refine sum_congr rfl fun p _ => ?_
    simp only [flipZ_coeff, neg_neg]
    congr 2; ring
  . intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    refine mem_image.2 ⟨(-p.1, p.2), ?_, by simp⟩
    exact (mtf _).2 ⟨by simp; omega, hf⟩
  . intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf⟩
noncomputable def flipZHom [CommRing K] : ThetaSeries K →+* ThetaSeries K where
  toFun := flipZ
  map_one' := by
    classical
    apply eq_iff; intro m n
    change (monomial 0 0 (1 : K)).coeff (-m) n = (monomial 0 0 (1 : K)).coeff m n
    simp only [monomial]
    split_ifs with h1 h2 h2 <;> try rfl
    . omega
    . omega
  map_mul' := flipZ_mul
  map_zero' := eq_iff fun _ _ => rfl
  map_add' := fun _ _ => eq_iff fun _ _ => rfl
lemma flipZ_monomial [CommRing K] (a b : ℤ) (c : K) :
    flipZ (monomial a b c) = monomial (-a) b c := by
  classical
  apply eq_iff; intro m n
  simp only [flipZ_coeff, monomial]
  split_ifs with h1 h2 h2 <;> try rfl
  . omega
  . omega
lemma flipZ_shiftZ [CommRing K] (r : ℤ) (f : ThetaSeries K) :
    flipZ (shiftZ r f) = shiftZ (-r) (flipZ f) := by
  apply eq_iff; intro m n
  simp only [flipZ_coeff, shiftZ_coeff]
  congr 1; ring
noncomputable def powBoth [CommRing K] (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => by
    classical exact if (k : ℤ) ∣ m /\ (k : ℤ) ∣ n then f.coeff (m / (k : ℤ)) (n / (k : ℤ)) else 0
  finite_below := fun r N => by
    have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
    have h := (f.finite_below r (max 0 N)).image (fun p : ℤ × ℤ => ((k : ℤ) * p.1, (k : ℤ) * p.2))
    refine h.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hdvd : (k : ℤ) ∣ m /\ (k : ℤ) ∣ n := by
      by_contra h; exact hne (by classical simp [h])
    rcases hdvd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have ha : (k : ℤ) * a / (k : ℤ) = a := mul_ediv_cancel_left a (ne_of_gt hk0)
    have hb : (k : ℤ) * b / (k : ℤ) = b := mul_ediv_cancel_left b (ne_of_gt hk0)
    have hf : f.coeff a b ≠ 0 := by
      intro h0; apply hne
      classical simp [ha, hb, h0]
    refine ⟨(a, b), ⟨?_, hf⟩, rfl⟩
    dsimp only
    have hmul : (k : ℤ) * (b + r * a) ≤ N := by linarith
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
    by_cases hpos : b + r * a ≤ 0
    . exact le_trans hpos (le_max_left 0 N)
    . push Not at hpos
      have : b + r * a ≤ (k : ℤ) * (b + r * a) := by nlinarith
      exact le_trans (le_trans this hmul) (le_max_right 0 N)
lemma powBoth_coeff [CommRing K] (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) (m n : ℤ) :
    (powBoth k hk f).coeff m n =
      if (k : ℤ) ∣ m /\ (k : ℤ) ∣ n then f.coeff (m / (k : ℤ)) (n / (k : ℤ)) else 0 := rfl
lemma powBoth_mul [CommRing K] (k : ℕ) (hk : 0 < k) (f g : ThetaSeries K) :
    powBoth k hk (f * g) = powBoth k hk f * powBoth k hk g := by
  classical
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  have hkne : (k : ℤ) ≠ 0 := ne_of_gt hk0
  apply eq_iff; intro m n
  change (powBoth k hk (mul f g)).coeff m n = (mul (powBoth k hk f) (powBoth k hk g)).coeff m n
  by_cases hdvd : (k : ℤ) ∣ m /\ (k : ℤ) ∣ n
  . rcases hdvd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have ha : (k : ℤ) * a / (k : ℤ) = a := mul_ediv_cancel_left a hkne
    have hb : (k : ℤ) * b / (k : ℤ) = b := mul_ediv_cancel_left b hkne
    rw [powBoth_coeff, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩, ha, hb]
    let sf := (f.finite_below 0 (b - g.minSlope 0)).toFinset
    let sf' := sf.image (fun p : ℤ × ℤ => ((k : ℤ) * p.1, (k : ℤ) * p.2))
    rw [mul_coeff_eq_sum f g a b sf, mul_coeff_eq_sum (powBoth k hk f) (powBoth k hk g) ((k : ℤ) * a) ((k : ℤ) * b) sf']
    . rw [sum_image (by
        intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (mul_left_cancel₀ hkne h.1) (mul_left_cancel₀ hkne h.2))]
      refine sum_congr rfl fun p _ => ?_
      have h1 : (k : ℤ) * a - (k : ℤ) * p.1 = (k : ℤ) * (a - p.1) := by ring
      have h2 : (k : ℤ) * b - (k : ℤ) * p.2 = (k : ℤ) * (b - p.2) := by ring
      rw [powBoth_coeff, powBoth_coeff, h1, h2]
      simp [mul_ediv_cancel_left _ hkne]
    . intro p hf hg
      have hp : (k : ℤ) ∣ p.1 /\ (k : ℤ) ∣ p.2 := by
        by_contra h; exact hf (by rw [powBoth_coeff, if_neg h])
      rcases hp with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
      have hf' : f.coeff p1 p2 ≠ 0 := by
        rw [powBoth_coeff, hp1, hp2, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩,
          mul_ediv_cancel_left _ hkne, mul_ediv_cancel_left _ hkne] at hf
        exact hf
      have hg' : g.coeff (a - p1) (b - p2) ≠ 0 := by
        have h1 : (k : ℤ) * a - p.1 = (k : ℤ) * (a - p1) := by rw [hp1]; ring
        have h2 : (k : ℤ) * b - p.2 = (k : ℤ) * (b - p2) := by rw [hp2]; ring
        rw [powBoth_coeff, h1, h2, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩,
          mul_ediv_cancel_left _ hkne, mul_ediv_cancel_left _ hkne] at hg
        exact hg
      have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
      refine mem_image.2 ⟨(p1, p2), ?_, Prod.ext hp1.symm hp2.symm⟩
      exact (mtf _).2 ⟨by simp; omega, hf'⟩
    . intro p hf hg
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩
  . rw [powBoth_coeff, if_neg hdvd]
    rw [mul_coeff_eq_sum (powBoth k hk f) (powBoth k hk g) m n ∅]
    . simp
    . intro p hf hg
      have hp1 : (k : ℤ) ∣ p.1 /\ (k : ℤ) ∣ p.2 := by
        by_contra h; exact hf (by rw [powBoth_coeff, if_neg h])
      have hp2 : (k : ℤ) ∣ m - p.1 /\ (k : ℤ) ∣ n - p.2 := by
        by_contra h; exact hg (by rw [powBoth_coeff, if_neg h])
      exfalso
      apply hdvd
      have hm : p.1 + (m - p.1) = m := by ring
      have hn : p.2 + (n - p.2) = n := by ring
      exact ⟨hm ▸ dvd_add hp1.1 hp2.1, hn ▸ dvd_add hp1.2 hp2.2⟩
noncomputable def powBothHom [CommRing K] (k : ℕ) (hk : 0 < k) :
    ThetaSeries K →+* ThetaSeries K where
  toFun := powBoth k hk
  map_one' := by
    classical
    have hkne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (ne_of_gt hk)
    apply eq_iff; intro m n
    change (powBoth k hk (monomial 0 0 (1 : K))).coeff m n = (monomial 0 0 (1 : K)).coeff m n
    rw [powBoth_coeff]
    by_cases h0 : m = 0 /\ n = 0
    . rcases h0 with ⟨rfl, rfl⟩; simp [monomial]
    . split_ifs with hd
      . rcases hd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        rw [mul_ediv_cancel_left _ hkne, mul_ediv_cancel_left _ hkne]
        have hab : ¬ (a = 0 /\ b = 0) := by rintro ⟨rfl, rfl⟩; exact h0 ⟨by simp, by simp⟩
        change (if a = 0 /\ b = 0 then (1 : K) else 0) = if (k : ℤ) * a = 0 /\ (k : ℤ) * b = 0 then (1 : K) else 0
        rw [if_neg hab, if_neg h0]
      . change (0 : K) = if m = 0 /\ n = 0 then (1 : K) else 0
        rw [if_neg h0]
  map_mul' := powBoth_mul k hk
  map_zero' := by classical apply eq_iff; intro m n; simp [powBoth_coeff]
  map_add' := fun _ _ => by classical apply eq_iff; intro m n; simp [powBoth_coeff]; split_ifs <;> simp
lemma one_sub_monomial_mul_eq_zero [CommRing K] {a b : ℤ} (ha : a ≠ 0) (c : K)
    {f : ThetaSeries K} (h : (1 - monomial a b c) * f = 0) : f = 0 := by
  apply eq_iff; intro m n
  rw [zero_coeff]
  have hrel : ∀ x y : ℤ, f.coeff x y = c * f.coeff (x - a) (y - b) := by
    intro x y
    have heq := congrArg (fun g : ThetaSeries K => g.coeff x y) h
    rw [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, zero_coeff] at heq
    exact sub_eq_zero.1 heq
  by_contra hne
  let r : ℤ := if 0 < a then |b| else -|b|
  have hr : 0 ≤ b + r * a := by
    dsimp [r]
    split_ifs with hpos
    . have ha1 : 1 ≤ a := by omega
      have hb : -|b| ≤ b := neg_abs_le b
      have : |b| ≤ |b| * a := by nlinarith [abs_nonneg b]
      linarith
    . have ha1 : a ≤ -1 := by omega
      have hb : -|b| ≤ b := neg_abs_le b
      have : |b| ≤ (-|b|) * a := by nlinarith [abs_nonneg b]
      linarith
  have hne_k : ∀ k : ℕ, f.coeff (m - (k : ℤ) * a) (n - (k : ℤ) * b) ≠ 0 := by
    intro k
    induction k with
    | zero => simpa using hne
    | succ k ih =>
      have h1 := hrel (m - (k : ℤ) * a) (n - (k : ℤ) * b)
      intro h0
      apply ih
      have hm1 : m - (k : ℤ) * a - a = m - ((k + 1 : ℕ) : ℤ) * a := by push_cast; ring
      have hn1 : n - (k : ℤ) * b - b = n - ((k + 1 : ℕ) : ℤ) * b := by push_cast; ring
      rw [h1, hm1, hn1, h0, mul_zero]
  have hinf : ({ p : ℤ × ℤ | p.2 + r * p.1 ≤ n + r * m /\ f.coeff p.1 p.2 ≠ 0 }).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (m - (k : ℤ) * a, n - (k : ℤ) * b)) ?_ ?_
    . intro k1 k2 heq
      have h1 : m - (k1 : ℤ) * a = m - (k2 : ℤ) * a := congrArg Prod.fst heq
      have : ((k1 : ℤ) - (k2 : ℤ)) * a = 0 := by linarith
      have : (k1 : ℤ) = (k2 : ℤ) := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ha)
      exact Int.ofNat.inj this
    . intro k
      refine ⟨?_, hne_k k⟩
      dsimp only
      have hmul : 0 ≤ (k : ℤ) * (b + r * a) := mul_nonneg (natCast_nonneg k) hr
      linarith
  exact hinf (f.finite_below r (n + r * m))
noncomputable def evalZCoeff [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℤ) : K := by
  classical
  exact ∑ m ∈ (f.finite_at_slope_eq s n).toFinset, f.coeff m (n - s * m) * ((a ^ m : Kˣ) : K)
lemma evalZCoeff_eq_sum [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℤ)
    (S : Finset ℤ) (hS : ∀ m : ℤ, f.coeff m (n - s * m) ≠ 0 -> m ∈ S) :
    evalZCoeff a s f n = ∑ m ∈ S, f.coeff m (n - s * m) * ((a ^ m : Kˣ) : K) := by
  classical
  unfold evalZCoeff
  refine sum_subset ?_ ?_
  . intro m hm; exact hS m ((mtf _).1 hm)
  . intro m _ hm
    rw [mtf] at hm
    change ¬ (f.coeff m (n - s * m) ≠ 0) at hm
    push Not at hm
    simp [hm]
lemma evalZCoeff_add [CommRing K] (a : Kˣ) (s : ℤ) (f g : ThetaSeries K) (n : ℤ) :
    evalZCoeff a s (f + g) n = evalZCoeff a s f n + evalZCoeff a s g n := by
  classical
  let S := (f.finite_at_slope_eq s n).toFinset ∪ (g.finite_at_slope_eq s n).toFinset
  rw [evalZCoeff_eq_sum a s (f + g) n S, evalZCoeff_eq_sum a s f n S, evalZCoeff_eq_sum a s g n S,
    <- sum_add_distrib]
  . refine sum_congr rfl fun m _ => by simp [add_mul]
  . intro m hm; exact mem_union_right _ ((mtf _).2 hm)
  . intro m hm; exact mem_union_left _ ((mtf _).2 hm)
  . intro m hm
    by_cases hf : f.coeff m (n - s * m) = 0
    . refine mem_union_right _ ((mtf _).2 ?_)
      intro hg; apply hm; simp [hf, hg]
    . exact mem_union_left _ ((mtf _).2 hf)
lemma evalZCoeff_embedPS [CommRing K] (a : Kˣ) (s : ℤ) (f : PS K) (n : ℕ) :
    evalZCoeff a s (embedPS f) (n : ℤ) = pK n f := by
  classical
  rw [evalZCoeff_eq_sum a s (embedPS f) (n : ℤ) {0}]
  . simp
  . intro m hm
    rw [mem_singleton]
    by_contra hne
    exact hm (by simp [hne])
noncomputable def evalZPS [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) : PS K :=
  pM fun n => evalZCoeff a s f (n : ℤ)
@[simp] lemma evalZPS_coeff [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℕ) :
    pK n (evalZPS a s f) = evalZCoeff a s f (n : ℤ) := by
  unfold evalZPS; exact coeff_mk n _
lemma evalZPS_mul [CommRing K] (a : Kˣ) (s : ℤ) {f g : ThetaSeries K}
    (hf0 : 0 ≤ f.minSlope s) (hg0 : 0 ≤ g.minSlope s) :
    evalZPS a s (f * g) = evalZPS a s f * evalZPS a s g := by
  classical
  ext n
  rw [evalZPS_coeff, coeff_mul]
  let sf := (f.finite_below s (n : ℤ)).toFinset
  let sg := (g.finite_below s (n : ℤ)).toFinset
  let Sm : Finset ℤ := (sf ×ˢ sg).image (fun pq => pq.1.1 + pq.2.1)
  rw [evalZCoeff_eq_sum a s (f * g) (n : ℤ) Sm]
  ·
    have hmul : ∀ m ∈ Sm,
        (f * g).coeff m ((n : ℤ) - s * m) * ((a ^ m : Kˣ) : K) =
        ∑ p ∈ sf, ∑ q ∈ sg,
          if p.1 + q.1 = m /\ p.2 + q.2 = (n : ℤ) - s * m
          then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
          else 0 := by
      intro m _
      change (mul f g).coeff m ((n : ℤ) - s * m) * _ = _
      rw [mul_coeff_eq_sum_pairs f g m ((n : ℤ) - s * m) sf sg]
      . rw [sum_mul]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun q _ => ?_
        split_ifs with heq
        . have hm : ((a ^ m : Kˣ) : K) = ((a ^ p.1 : Kˣ) : K) * ((a ^ q.1 : Kˣ) : K) := by
            rw [<- heq.1, zpow_add, val_mul]
          rw [hm]; ring
        . simp
      . intro p hp hq
        have hbg := g.minSlope_le s hq
        have hsum : (p.2 + s * p.1) + (((n : ℤ) - s * m - p.2) + s * (m - p.1)) = (n : ℤ) := by ring
        exact (mtf _).2 ⟨by linarith, hp⟩
      . intro p hp hq
        have hbf := f.minSlope_le s hp
        have hsum : (p.2 + s * p.1) + (((n : ℤ) - s * m - p.2) + s * (m - p.1)) = (n : ℤ) := by ring
        exact (mtf _).2 ⟨by linarith, hq⟩
    trans ∑ m ∈ Sm, ∑ p ∈ sf, ∑ q ∈ sg,
      if p.1 + q.1 = m /\ p.2 + q.2 = (n : ℤ) - s * m
      then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
      else 0
    . exact sum_congr rfl hmul
    . rw [sum_comm]
      trans ∑ p ∈ sf, ∑ q ∈ sg, ∑ m ∈ Sm,
        if p.1 + q.1 = m /\ p.2 + q.2 = (n : ℤ) - s * m
        then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
        else 0
      . refine sum_congr rfl fun p _ => sum_comm
      ·
        have hcol : ∀ p ∈ sf, ∀ q ∈ sg,
            (∑ m ∈ Sm, if p.1 + q.1 = m /\ p.2 + q.2 = (n : ℤ) - s * m
              then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
              else 0) =
            if (p.2 + s * p.1) + (q.2 + s * q.1) = (n : ℤ)
            then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
            else 0 := by
          intro p hp q hq
          have hmem : p.1 + q.1 ∈ Sm := mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, rfl⟩
          rw [sum_eq_single (p.1 + q.1)]
          . have heq : (p.2 + q.2 = (n : ℤ) - s * (p.1 + q.1)) ↔
                ((p.2 + s * p.1) + (q.2 + s * q.1) = (n : ℤ)) := by
              constructor <;> intro h <;> linarith
            simp [heq]
          . intro m _ hne; simp [Ne.symm hne]
          . intro hnot; exact absurd hmem hnot
        trans ∑ p ∈ sf, ∑ q ∈ sg,
          if (p.2 + s * p.1) + (q.2 + s * q.1) = (n : ℤ)
          then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
          else 0
        . exact sum_congr rfl fun p hp => sum_congr rfl fun q hq => hcol p hp q hq
        ·
          symm
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            pK i (evalZPS a s f) * pK j (evalZPS a s g)) n]
          have hslice : ∀ (h : ThetaSeries K) (k : ℕ), k ≤ n ->
              pK k (evalZPS a s h) =
              ∑ p ∈ (h.finite_below s (n : ℤ)).toFinset,
                if p.2 + s * p.1 = (k : ℤ) then h.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K) else 0 := by
            intro h k hk
            rw [evalZPS_coeff, evalZCoeff, <- Finset.sum_filter]
            refine sum_bij (fun m _ => (m, (k : ℤ) - s * m)) ?_ ?_ ?_ ?_
            . intro m hm
              have hne : h.coeff m ((k : ℤ) - s * m) ≠ 0 := (mtf _).1 hm
              exact mem_filter.2 ⟨(mtf _).2 ⟨by dsimp only; omega, hne⟩, by ring⟩
            . intro _ _ _ _ heq; exact congrArg Prod.fst heq
            . intro p hp
              rcases mem_filter.1 hp with ⟨hps, hpk⟩
              have hne : h.coeff p.1 p.2 ≠ 0 := ((mtf _).1 hps).2
              have hp2 : p.2 = (k : ℤ) - s * p.1 := by linarith
              refine ⟨p.1, (mtf _).2 ?_, Prod.ext rfl hp2.symm⟩
              show h.coeff p.1 ((k : ℤ) - s * p.1) ≠ 0
              rwa [<- hp2]
            . intro _ _; rfl
          trans ∑ k ∈ range (n + 1), ∑ p ∈ sf, ∑ q ∈ sg,
            if p.2 + s * p.1 = (k : ℤ) /\ q.2 + s * q.1 = ((n - k : ℕ) : ℤ)
            then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
            else 0
          . refine sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
            rw [hslice f k hkn, hslice g (n - k) (Nat.sub_le n k), sum_mul]
            refine sum_congr rfl fun p _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun q _ => ?_
            by_cases hp : p.2 + s * p.1 = (k : ℤ) <;> by_cases hq : q.2 + s * q.1 = ((n - k : ℕ) : ℤ) <;> simp [hp, hq]
          . rw [sum_comm]
            refine sum_congr rfl fun p hp => ?_
            rw [sum_comm]
            refine sum_congr rfl fun q hq => ?_
            have hp0 : 0 ≤ p.2 + s * p.1 := le_trans hf0 (f.minSlope_le s ((mtf _).1 hp).2)
            have hpn : p.2 + s * p.1 ≤ (n : ℤ) := ((mtf _).1 hp).1
            let k0 : ℕ := (p.2 + s * p.1).toNat
            have hk0_eq : (k0 : ℤ) = p.2 + s * p.1 := toNat_of_nonneg hp0
            have hk0_mem : k0 ∈ range (n + 1) := mem_range.2 (by omega)
            rw [sum_eq_single k0]
            . have hsub : ((n - k0 : ℕ) : ℤ) = (n : ℤ) - (k0 : ℤ) := Int.ofNat_sub (by omega)
              have hiff : (p.2 + s * p.1 = (k0 : ℤ) /\ q.2 + s * q.1 = ((n - k0 : ℕ) : ℤ)) ↔
                  (p.2 + s * p.1) + (q.2 + s * q.1) = (n : ℤ) := by
                rw [hsub, hk0_eq]; constructor <;> intro h <;> omega
              simp [hiff]
            . intro k _ hne
              have : p.2 + s * p.1 ≠ (k : ℤ) := by omega
              simp [this]
            . intro hnot; exact absurd hk0_mem hnot
  . intro m hm
    change (mul f g).coeff m ((n : ℤ) - s * m) ≠ 0 at hm
    have hex : ∃ p ∈ (mul_support_finite f g m ((n : ℤ) - s * m)).toFinset,
        f.coeff p.1 p.2 * g.coeff (m - p.1) ((n : ℤ) - s * m - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (sum_eq_zero hall)
    rcases hex with ⟨p, hp, _⟩
    have ⟨hf, hg⟩ := (mtf _).1 hp
    have hbf := f.minSlope_le s hf; have hbg := g.minSlope_le s hg
    have hsum : (p.2 + s * p.1) + (((n : ℤ) - s * m - p.2) + s * (m - p.1)) = (n : ℤ) := by ring
    refine mem_image.2 ⟨(p, (m - p.1, (n : ℤ) - s * m - p.2)),
      mem_product.2 ⟨(mtf _).2 ⟨by linarith, hf⟩,
        (mtf _).2 ⟨by linarith, hg⟩⟩, by simp⟩
end ThetaSeries

private abbrev TS := ThetaSeries

open ThetaSeries

open ThetaSeries
variable {K : Type*} [CommRing K]
lemma ps_coeff_mul (f g : PS K) (n : ℕ) :
    pK n (f * g) =
      ∑ k ∈ range (n + 1), pK k f * pK (n - k) g := by
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => pK i f * pK j g) n]
def mapTheta {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : TS R) :
    TS S where
  coeff := fun m n => φ (f.coeff m n)
  finite_below := fun r N => by
    refine (f.finite_below r N).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    exact ⟨hle, fun h => hne (by simp [h])⟩
lemma mapTheta_coeff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : TS R)
    (m n : ℤ) : (mapTheta φ f).coeff m n = φ (f.coeff m n) := rfl
lemma mapTheta_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : TS R) :
    mapTheta φ (f * g) = mapTheta φ f * mapTheta φ g := by
  classical
  apply eq_iff; intro m n
  let S_fin := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  change φ ((mul f g).coeff m n) = (mul (mapTheta φ f) (mapTheta φ g)).coeff m n
  rw [mul_coeff_eq_sum f g m n S_fin, mul_coeff_eq_sum (mapTheta φ f) (mapTheta φ g) m n S_fin,
    map_sum]
  . refine sum_congr rfl fun p _ => map_mul φ _ _
  . intro p hf hg
    have hf' : f.coeff p.1 p.2 ≠ 0 := fun h => hf (by simp [mapTheta_coeff, h])
    have hg' : g.coeff (m - p.1) (n - p.2) ≠ 0 := fun h => hg (by simp [mapTheta_coeff, h])
    have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf'⟩
  . intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf⟩
noncomputable def mapThetaHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    TS R →+* TS S where
  toFun := mapTheta φ
  map_one' := by
    classical
    apply eq_iff; intro m n
    change φ ((monomial 0 0 (1 : R)).coeff m n) = (monomial 0 0 (1 : S)).coeff m n
    simp only [monomial]; split_ifs <;> simp
  map_mul' := mapTheta_mul φ
  map_zero' := eq_iff fun _ _ => map_zero φ
  map_add' := fun _ _ => eq_iff fun _ _ => map_add φ _ _
noncomputable def infProdPS (f : ℕ -> PS K) : PS K :=
  pM fun n => pK n (∏ k ∈ range (n + 1), f k)
lemma infProdPS_coeff_eq {f : ℕ -> PS K}
    (hf : ∀ k n, n < k -> pK n (f k - 1) = 0) {n N : ℕ} (hN : n < N) :
    pK n (infProdPS f) = pK n (∏ k ∈ range N, f k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hN)
  rw [infProdPS, coeff_mk]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∀ g : PS K,
        pK n (g * f (n + 1 + d)) = pK n g := by
      intro g
      have hsub : g * f (n + 1 + d) - g = g * (f (n + 1 + d) - 1) := by ring
      have h0 : pK n (g * (f (n + 1 + d) - 1)) = 0 := by
        rw [ps_coeff_mul]
        refine sum_eq_zero fun k hk => ?_
        have hkn : n - k < n + 1 + d := by omega
        rw [hf (n + 1 + d) (n - k) hkn, mul_zero]
      have h1 : pK n (g * f (n + 1 + d)) - pK n g = 0 := by
        rw [<- map_sub, hsub, h0]
      exact sub_eq_zero.1 h1
    have hadd : n.succ + (d + 1) = (n + 1 + d) + 1 := by omega
    have hadd2 : n.succ + d = n + 1 + d := by omega
    calc pK n (∏ k ∈ range (n + 1), f k)
        = pK n (∏ k ∈ range (n.succ + d), f k) := ih (by omega)
      _ = pK n (∏ k ∈ range (n + 1 + d), f k) := by rw [hadd2]
      _ = pK n ((∏ k ∈ range (n + 1 + d), f k) * f (n + 1 + d)) := (hstep _).symm
      _ = pK n (∏ k ∈ range (n.succ + (d + 1)), f k) := by
          rw [hadd, prod_range_succ]
lemma infProdPS_mul {f g : ℕ -> PS K}
    (hf : ∀ k n, n < k -> pK n (f k - 1) = 0)
    (hg : ∀ k n, n < k -> pK n (g k - 1) = 0) :
    infProdPS f * infProdPS g = infProdPS (fun k => f k * g k) := by
  have hfg : ∀ k n, n < k -> pK n (f k * g k - 1) = 0 := by
    intro k n hnk
    have hsplit : f k * g k - 1 = (f k - 1) * g k + (g k - 1) := by ring
    rw [hsplit, map_add, hg k n hnk, add_zero, ps_coeff_mul]
    refine sum_eq_zero fun j hj => ?_
    have hjk : j < k := by have := mem_range.1 hj; omega
    rw [hf k j hjk, zero_mul]
  ext n
  rw [ps_coeff_mul, infProdPS_coeff_eq hfg (lt_succ_self n), Finset.prod_mul_distrib, ps_coeff_mul]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : k < n + 1 := mem_range.1 hk
  have hk2 : n - k < n + 1 := by omega
  rw [infProdPS_coeff_eq hf hk1, infProdPS_coeff_eq hg hk2]
noncomputable def eulerProd : PS K :=
  infProdPS (fun k => if k = 0 then 1 else 1 - X ^ k)
lemma eulerProd_cond (k n : ℕ) (h : n < k) :
    pK n ((if k = 0 then (1 : PS K) else 1 - X ^ k) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  have hsub : (1 : PS K) - X ^ k - 1 = -(X ^ k) := by ring
  rw [hsub, map_neg, coeff_X_pow, if_neg (ne_of_lt h), neg_zero]
lemma eulerProd_constantCoeff : constantCoeff (eulerProd (K := K)) = 1 := by
  rw [<- coeff_zero_eq_constantCoeff, eulerProd,
    infProdPS_coeff_eq (eulerProd_cond (K := K)) (Nat.zero_lt_one)]
  simp
noncomputable def psPow (k : ℕ) (f : PS K) : PS K :=
  pM fun n => if k ∣ n then pK (n / k) f else 0
lemma psPow_coeff (k : ℕ) (f : PS K) (n : ℕ) :
    pK n (psPow k f) = if k ∣ n then pK (n / k) f else 0 := by
  unfold psPow; exact coeff_mk n _
lemma psPow_mul {k : ℕ} (hk : 0 < k) (f g : PS K) :
    psPow k (f * g) = psPow k f * psPow k g := by
  ext n
  rw [psPow_coeff, ps_coeff_mul (psPow k f) (psPow k g) n]
  by_cases hd : k ∣ n
  . rcases hd with ⟨m, rfl⟩
    rw [if_pos (dvd_mul_right k m), Nat.mul_div_cancel_left m hk, ps_coeff_mul]
    symm
    rw [<- sum_subset (s₁ := (range (m + 1)).image (fun i => k * i))]
    . rw [sum_image (by intro a _ b _ h; exact mul_left_cancel₀ (ne_of_gt hk) h)]
      refine sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hsub : k * m - k * i = k * (m - i) := (Nat.mul_sub_left_distrib k m i).symm
      rw [hsub, psPow_coeff, psPow_coeff, if_pos (dvd_mul_right k i), if_pos (dvd_mul_right k (m - i)),
        Nat.mul_div_cancel_left i hk, Nat.mul_div_cancel_left (m - i) hk]
    . intro x hx
      rcases mem_image.1 hx with ⟨i, hi, rfl⟩
      have him : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
      exact mem_range.2 (by nlinarith)
    . intro x hx hnot
      rw [psPow_coeff]
      by_cases hdx : k ∣ x
      . rcases hdx with ⟨i, rfl⟩
        exfalso; apply hnot
        have hxle : k * i ≤ k * m := Nat.lt_succ_iff.1 (mem_range.1 hx)
        have him : i ≤ m := le_of_mul_le_mul_left hxle hk
        exact mem_image.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le him), rfl⟩
      . simp [hdx]
  . rw [if_neg hd]
    symm
    refine sum_eq_zero fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [psPow_coeff, psPow_coeff]
    by_cases h1 : k ∣ j
    . by_cases h2 : k ∣ n - j
      . exfalso; apply hd
        have : j + (n - j) = n := Nat.add_sub_of_le hjn
        rw [<- this]; exact dvd_add h1 h2
      . simp [h2]
    . simp [h1]
lemma psPow_one {k : ℕ} (hk : 0 < k) : psPow k (1 : PS K) = 1 := by
  ext n
  rw [psPow_coeff]
  by_cases hn : n = 0
  . subst hn; simp
  . rw [coeff_one (R := K) (n := n), if_neg hn]
    split_ifs with hd
    . rcases hd with ⟨m, rfl⟩
      have hm : m ≠ 0 := by intro h; subst h; exact hn (mul_zero k)
      rw [Nat.mul_div_cancel_left m hk, coeff_one, if_neg hm]
    . rfl
lemma eq_one_of_sq_eq_psPow2_sq {u : PS ℤ} (hu0 : constantCoeff u = 1)
    (hsq : u * u = psPow 2 u * psPow 2 u) : u = 1 := by
  have h0 : pK 0 u = 1 := by simpa [coeff_zero_eq_constantCoeff] using hu0
  have hcoeff : ∀ n : ℕ, pK n u = if n = 0 then 1 else 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n = 0
      . subst hn; simpa using h0
      . rw [if_neg hn]
        have heq := congrArg (pK n) hsq
        rw [ps_coeff_mul, ps_coeff_mul] at heq
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hLHS : ∑ k ∈ range (m.succ + 1),
            pK k u * pK (m.succ - k) u =
            2 * pK m.succ u := by
          rw [sum_range_succ, Finset.sum_range_succ']
          have hmid : ∑ k ∈ range m,
              pK (k + 1) u * pK (m.succ - (k + 1)) u = 0 := by
            refine sum_eq_zero fun k hk => ?_
            rw [ih (k + 1) (Nat.succ_lt_succ (mem_range.1 hk)), if_neg (Nat.succ_ne_zero k), zero_mul]
          rw [hmid, zero_add, Nat.sub_zero, Nat.sub_self, h0]; ring
        have hRHS : ∑ k ∈ range (m.succ + 1),
            pK k (psPow 2 u) * pK (m.succ - k) (psPow 2 u) = 0 := by
          refine sum_eq_zero fun k hk => ?_
          have hkle : k ≤ m.succ := Nat.lt_succ_iff.1 (mem_range.1 hk)
          have hpos : 0 < k \/ 0 < m.succ - k := by omega
          rcases hpos with h1 | h2
          . have : pK k (psPow 2 u) = 0 := by
              rw [psPow_coeff]
              split_ifs with hd
              . have hlt : k / 2 < m.succ := by omega
                have hne : k / 2 ≠ 0 := by rcases hd with ⟨t, ht⟩; omega
                rw [ih (k / 2) hlt, if_neg hne]
              . rfl
            rw [this, zero_mul]
          . have : pK (m.succ - k) (psPow 2 u) = 0 := by
              rw [psPow_coeff]
              split_ifs with hd
              . have hlt : (m.succ - k) / 2 < m.succ := by omega
                have hne : (m.succ - k) / 2 ≠ 0 := by rcases hd with ⟨t, ht⟩; omega
                rw [ih ((m.succ - k) / 2) hlt, if_neg hne]
              . rfl
            rw [this, mul_zero]
        rw [hLHS, hRHS] at heq
        omega
  ext n
  rw [hcoeff n, coeff_one]
variable {K : Type*} [CommRing K]
noncomputable def qpochZPosFin (c : K) (N : ℕ) : TS K :=
  ∏ k ∈ range N, (1 - monomial 1 (k : ℤ) c)
lemma qpochZPosFin_support (c : K) (N : ℕ) {m n : ℤ}
    (h : (qpochZPosFin c N).coeff m n ≠ 0) :
    0 ≤ m /\ m ≤ (N : ℤ) /\ m * (m - 1) / 2 ≤ n := by
  induction N generalizing m n with
  | zero =>
    simp only [qpochZPosFin, range_zero, prod_empty] at h
    have hmn : m = 0 /\ n = 0 := by
      by_contra hne
      apply h
      change (if m = 0 /\ n = 0 then (1 : K) else 0) = 0
      rw [if_neg hne]
    rcases hmn with ⟨rfl, rfl⟩; norm_num
  | succ N ih =>
    rw [qpochZPosFin, prod_range_succ, mul_sub, mul_one, mul_comm _ (monomial 1 (N : ℤ) c),
      sub_coeff, monomial_mul_coeff] at h
    by_cases h1 : (qpochZPosFin c N).coeff m n ≠ 0
    . obtain ⟨h0, hle, htri⟩ := ih h1
      exact ⟨h0, by omega, htri⟩
    . push Not at h1
      have h2 : (qpochZPosFin c N).coeff (m - 1) (n - (N : ℤ)) ≠ 0 := by
        intro h0; apply h
        change (qpochZPosFin c N).coeff m n - c * (qpochZPosFin c N).coeff (m - 1) (n - (N : ℤ)) = 0
        rw [h1, h0, mul_zero, sub_zero]
      obtain ⟨h0, hle, htri⟩ := ih h2
      have htp := tri_pred m
      refine ⟨by omega, by omega, ?_⟩
      have : (m - 1) * (m - 2) / 2 ≤ n - (N : ℤ) := by
        have hsub : m - 1 - 1 = m - 2 := by ring
        rwa [<- hsub]
      omega
lemma qpochZPosFin_stable (c : K) {m n : ℤ} {N : ℕ} (hN : n < (N : ℤ)) :
    (qpochZPosFin c (N + 1)).coeff m n = (qpochZPosFin c N).coeff m n := by
  rw [qpochZPosFin, prod_range_succ, mul_sub, mul_one, mul_comm _ (monomial 1 (N : ℤ) c),
    sub_coeff, monomial_mul_coeff]
  have h0 : (qpochZPosFin c N).coeff (m - 1) (n - (N : ℤ)) = 0 := by
    by_contra hne
    obtain ⟨hm0, _, htri⟩ := qpochZPosFin_support c N hne
    have htri0 : 0 ≤ (m - 1) * (m - 1 - 1) / 2 := by
      have : 0 ≤ (m - 1) * (m - 1 - 1) := by
        by_cases h1 : m - 1 = 0
        . simp [h1]
        . have : 1 ≤ m - 1 := by omega
          nlinarith
      omega
    omega
  change (qpochZPosFin c N).coeff m n - c * (qpochZPosFin c N).coeff (m - 1) (n - (N : ℤ)) =
    (qpochZPosFin c N).coeff m n
  rw [h0, mul_zero, sub_zero]
lemma qpochZPosFin_stable_ge (c : K) {m n : ℤ} {M N : ℕ} (hN : n < (N : ℤ)) (hMN : N ≤ M) :
    (qpochZPosFin c M).coeff m n = (qpochZPosFin c N).coeff m n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction d with
  | zero => simp
  | succ d ih =>
    rw [<- add_assoc, qpochZPosFin_stable c (by omega), ih (by omega)]
noncomputable def qpochZPos (c : K) : TS K where
  coeff := fun m n => if 0 ≤ n then (qpochZPosFin c (n.toNat + 1)).coeff m n else 0
  finite_below := fun r N => by
    let B : ℤ := 2 * |r| + |N| + 4
    let S : Finset (ℤ × ℤ) :=
      (Icc (0 : ℤ) B) ×ˢ (Icc (0 : ℤ) (N + |r| * B))
    refine S.finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hn0 : 0 ≤ n := by
      by_contra h; exact hne (by simp [h])
    rw [if_pos hn0] at hne
    obtain ⟨hm0, _, htri⟩ := qpochZPosFin_support c (n.toNat + 1) hne
    have hmle : m ≤ B := by
      by_contra hgt
      push Not at hgt
      have h2 : m * (m - 1) = 2 * (m * (m - 1) / 2) := by
        rcases tri_even_dvd m with ⟨t, ht⟩
        rw [ht, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
      have hq : m * (m - 1) + 2 * r * m ≤ 2 * N := by linarith
      have hr1 : -(|r| * m) ≤ r * m := by
        have := neg_abs_le r; nlinarith
      have hlow : m * (m - 1 - 2 * |r|) ≤ 2 * N := by nlinarith
      have hbig : |N| + 3 ≤ m - 1 - 2 * |r| := by dsimp [B] at hgt; linarith
      have hm4 : 4 ≤ m := by dsimp [B] at hgt; linarith [abs_nonneg r, abs_nonneg N]
      have hN0 : 0 ≤ |N| := abs_nonneg N
      have hmul : 4 * (|N| + 3) ≤ m * (m - 1 - 2 * |r|) := by nlinarith
      have hNle : N ≤ |N| := le_abs_self N
      linarith
    have hnle : n ≤ N + |r| * B := by
      have hrm : -(|r| * B) ≤ r * m := by
        have h1 : -(|r| * m) ≤ r * m := by nlinarith [neg_abs_le r]
        have h2 : |r| * m ≤ |r| * B := mul_le_mul_of_nonneg_left hmle (abs_nonneg r)
        linarith
      linarith
    exact mem_coe.2 (mem_product.2 ⟨mem_Icc.2 ⟨hm0, hmle⟩, mem_Icc.2 ⟨hn0, hnle⟩⟩)
lemma qpochZPos_coeff_eq (c : K) {m n : ℤ} {N : ℕ} (hN : n < (N : ℤ)) :
    (qpochZPos c).coeff m n = (qpochZPosFin c N).coeff m n := by
  change (if 0 ≤ n then (qpochZPosFin c (n.toNat + 1)).coeff m n else 0) = _
  by_cases hn0 : 0 ≤ n
  . rw [if_pos hn0]
    have hle : n.toNat + 1 ≤ N := by omega
    exact (qpochZPosFin_stable_ge c (by omega) hle).symm
  . rw [if_neg hn0]
    symm
    by_contra hne
    obtain ⟨hm0, _, htri⟩ := qpochZPosFin_support c N hne
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      . simp [h0]
      . have : 1 ≤ m := by omega
        nlinarith
    omega
lemma qpochZPos_support (c : K) {m n : ℤ} (h : (qpochZPos c).coeff m n ≠ 0) :
    0 ≤ m /\ m * (m - 1) / 2 ≤ n := by
  have h' : (qpochZPosFin c (max 0 n).toNat.succ).coeff m n ≠ 0 := by
    rwa [<- qpochZPos_coeff_eq c (by omega)]
  obtain ⟨h1, _, h3⟩ := qpochZPosFin_support c _ h'
  exact ⟨h1, h3⟩
lemma qpochZPos_shift (c : K) :
    (1 - monomial 1 0 c) * shiftZ 1 (qpochZPos c) = qpochZPos c := by
  apply eq_iff; intro m n
  have hfin : ∀ N : ℕ, (1 - monomial 1 0 c) * shiftZ 1 (qpochZPosFin c N) = qpochZPosFin c (N + 1) := by
    intro N
    change (1 - monomial 1 0 c) * shiftZHom 1 (qpochZPosFin c N) = qpochZPosFin c (N + 1)
    rw [qpochZPosFin, qpochZPosFin, map_prod (shiftZHom 1), Finset.prod_range_succ', mul_comm]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    rw [map_sub, map_one]
    change 1 - shiftZ 1 (monomial 1 (k : ℤ) c) = 1 - monomial 1 ((k + 1 : ℕ) : ℤ) c
    rw [shiftZ_monomial]; push_cast; simp
  let N : ℕ := (max 0 (n - m + 1) + max 0 (n + 1)).toNat + 2
  have hL : ((1 - monomial 1 0 c) * shiftZ 1 (qpochZPos c)).coeff m n =
      ((1 - monomial 1 0 c) * shiftZ 1 (qpochZPosFin c N)).coeff m n := by
    simp only [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, shiftZ_coeff, sub_zero, one_mul]
    have h1 : n - m < (N : ℤ) := by dsimp [N]; omega
    have h2 : n - (m - 1) < (N : ℤ) := by dsimp [N]; omega
    rw [qpochZPos_coeff_eq c h1, qpochZPos_coeff_eq c h2]
  have hltN : n < ((N + 1 : ℕ) : ℤ) := by dsimp [N]; omega
  rw [hL, hfin N, qpochZPos_coeff_eq c hltN]
lemma qpochZPos_mul_neg (c : K) :
    qpochZPos c * qpochZPos (-c) = powBoth 2 (by norm_num) (qpochZPos (c * c)) := by
  have hfin : ∀ N : ℕ, qpochZPosFin c N * qpochZPosFin (-c) N =
      powBoth 2 (by norm_num) (qpochZPosFin (c * c) N) := by
    intro N
    change qpochZPosFin c N * qpochZPosFin (-c) N = powBothHom 2 (by norm_num) (qpochZPosFin (c * c) N)
    rw [qpochZPosFin, qpochZPosFin, qpochZPosFin, <- Finset.prod_mul_distrib,
      map_prod (powBothHom 2 (by norm_num))]
    refine prod_congr rfl fun k _ => ?_
    have h1 : (1 - monomial 1 (k : ℤ) c) * (1 - monomial 1 (k : ℤ) (-c)) =
        1 - monomial 2 (2 * (k : ℤ)) (c * c) := by
      have hmul : monomial 1 (k : ℤ) c * monomial 1 (k : ℤ) (-c) =
          monomial 2 (2 * (k : ℤ)) (-(c * c)) := by
        rw [monomial_mul_monomial]; congr 1 <;> ring
      have hsum : monomial 1 (k : ℤ) c + monomial 1 (k : ℤ) (-c) = 0 := by
        apply eq_iff; intro a b; simp [monomial]; split_ifs <;> ring
      have hneg : -(monomial 2 (2 * (k : ℤ)) (-(c * c))) = monomial 2 (2 * (k : ℤ)) (c * c) := by
        apply eq_iff; intro a b; simp [monomial]; split_ifs <;> ring
      calc (1 - monomial 1 (k : ℤ) c) * (1 - monomial 1 (k : ℤ) (-c))
          = 1 - (monomial 1 (k : ℤ) c + monomial 1 (k : ℤ) (-c)) +
              monomial 1 (k : ℤ) c * monomial 1 (k : ℤ) (-c) := by ring
        _ = 1 + monomial 2 (2 * (k : ℤ)) (-(c * c)) := by rw [hsum, sub_zero, hmul]
        _ = 1 - monomial 2 (2 * (k : ℤ)) (c * c) := by rw [<- hneg]; ring
    rw [h1, map_sub, map_one]
    congr 1
    classical
    apply eq_iff; intro a b
    change (monomial 2 (2 * (k : ℤ)) (c * c)).coeff a b =
      (powBoth 2 (by norm_num) (monomial 1 (k : ℤ) (c * c))).coeff a b
    rw [powBoth_coeff]
    simp only [monomial]
    by_cases h2 : a = 2 /\ b = 2 * (k : ℤ)
    . rcases h2 with ⟨rfl, rfl⟩
      have hd : ((2 : ℕ) : ℤ) ∣ 2 /\ ((2 : ℕ) : ℤ) ∣ 2 * (k : ℤ) := ⟨dvd_refl _, dvd_mul_right _ _⟩
      rw [if_pos ⟨rfl, rfl⟩, if_pos hd]
      have hdiv1 : (2 : ℤ) / ((2 : ℕ) : ℤ) = 1 := by norm_num
      have hdiv2 : 2 * (k : ℤ) / ((2 : ℕ) : ℤ) = (k : ℤ) :=
        mul_ediv_cancel_left (k : ℤ) (by norm_num : (2 : ℤ) ≠ 0)
      rw [hdiv1, hdiv2, if_pos ⟨rfl, rfl⟩]
    . rw [if_neg h2]
      split_ifs with hd h3
      . rcases hd with ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
        rw [mul_ediv_cancel_left a' (by norm_num : ((2 : ℕ) : ℤ) ≠ 0),
          mul_ediv_cancel_left b' (by norm_num : ((2 : ℕ) : ℤ) ≠ 0)] at h3
        rcases h3 with ⟨rfl, rfl⟩
        exact absurd ⟨by norm_num, by ring⟩ h2
      . rfl
      . rfl
  apply eq_iff; intro m n
  let N : ℕ := (max 0 n).toNat + 2
  have hLHS : (qpochZPos c * qpochZPos (-c)).coeff m n =
      (qpochZPosFin c N * qpochZPosFin (-c) N).coeff m n := by
    let S : Finset (ℤ × ℤ) := (Icc (0 : ℤ) (N : ℤ)) ×ˢ (Icc (0 : ℤ) (N : ℤ))
    have hnonneg : ∀ a : ℤ, 0 ≤ a -> 0 ≤ a * (a - 1) / 2 := by
      intro a ha
      have : 0 ≤ a * (a - 1) := by
        by_cases h0 : a = 0
        . simp [h0]
        . have : 1 ≤ a := by omega
          nlinarith
      omega
    have hmem : ∀ (f g : TS K),
        (∀ a b, f.coeff a b ≠ 0 -> 0 ≤ a /\ a * (a - 1) / 2 ≤ b) ->
        (∀ a b, g.coeff a b ≠ 0 -> 0 ≤ a /\ a * (a - 1) / 2 ≤ b) ->
        ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g.coeff (m - p.1) (n - p.2) ≠ 0 -> p ∈ S := by
      intro f g hf hg p hp hq
      obtain ⟨ha1, hb1⟩ := hf p.1 p.2 hp
      obtain ⟨ha2, hb2⟩ := hg (m - p.1) (n - p.2) hq
      have h01 : 0 ≤ p.2 := le_trans (hnonneg p.1 ha1) hb1
      have h02 : 0 ≤ n - p.2 := le_trans (hnonneg (m - p.1) ha2) hb2
      have hp1le : p.1 ≤ (N : ℤ) := by
        by_contra hgt; push Not at hgt
        have h2 : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
          rcases tri_even_dvd p.1 with ⟨t, ht⟩
          rw [ht, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
        have hN2 : (2 : ℤ) ≤ (N : ℤ) := by dsimp [N]; omega
        have : 2 * (N : ℤ) < p.1 * (p.1 - 1) := by nlinarith
        have : p.2 ≤ (N : ℤ) := by dsimp [N]; omega
        omega
      exact mem_product.2 ⟨mem_Icc.2 ⟨ha1, hp1le⟩, mem_Icc.2 ⟨h01, by dsimp [N] at *; omega⟩⟩
    change (mul (qpochZPos c) (qpochZPos (-c))).coeff m n =
      (mul (qpochZPosFin c N) (qpochZPosFin (-c) N)).coeff m n
    rw [mul_coeff_eq_sum _ _ m n S (hmem _ _ (fun _ _ h => qpochZPos_support c h) (fun _ _ h => qpochZPos_support (-c) h)),
      mul_coeff_eq_sum _ _ m n S (hmem _ _
        (fun _ _ h => let ⟨h1, _, h3⟩ := qpochZPosFin_support c N h; ⟨h1, h3⟩)
        (fun _ _ h => let ⟨h1, _, h3⟩ := qpochZPosFin_support (-c) N h; ⟨h1, h3⟩))]
    refine sum_congr rfl fun p hp => ?_
    have hp2 := mem_Icc.1 (mem_product.1 hp).2
    by_cases hle : p.2 ≤ n
    . have h1 : p.2 < (N : ℤ) := by dsimp [N]; omega
      have h2 : n - p.2 < (N : ℤ) := by dsimp [N]; omega
      rw [qpochZPos_coeff_eq c h1, qpochZPos_coeff_eq (-c) h2]
    . have h0a : (qpochZPos (-c)).coeff (m - p.1) (n - p.2) = 0 := by
        by_contra hne; obtain ⟨ha, hb⟩ := qpochZPos_support (-c) hne
        have := hnonneg (m - p.1) ha; omega
      have h0b : (qpochZPosFin (-c) N).coeff (m - p.1) (n - p.2) = 0 := by
        by_contra hne; obtain ⟨ha, _, hb⟩ := qpochZPosFin_support (-c) N hne
        have := hnonneg (m - p.1) ha; omega
      rw [h0a, h0b, mul_zero, mul_zero]
  rw [hLHS, hfin N, powBoth_coeff, powBoth_coeff]
  split_ifs with hd
  . have hlt : n / ((2 : ℕ) : ℤ) < (N : ℤ) := by dsimp [N]; omega
    exact (qpochZPos_coeff_eq (c * c) hlt).symm
  . rfl
noncomputable def qpochZNeg (c : K) : TS K :=
  flipZ (shiftZ 1 (qpochZPos c))
lemma qpochZNeg_shift (c : K) :
    shiftZ 1 (qpochZNeg c) = (1 - monomial (-1) 0 c) * qpochZNeg c := by
  unfold qpochZNeg
  have h2 : flipZ (1 - monomial 1 0 c) * flipZ (shiftZ 1 (qpochZPos c)) = flipZ (qpochZPos c) := by
    rw [<- flipZ_mul, qpochZPos_shift]
  have h3 : flipZ (1 - monomial 1 0 c) = 1 - monomial (-1) 0 c := by
    change flipZHom (1 - monomial 1 0 c) = _
    rw [map_sub, map_one]; exact congrArg (1 - ·) (flipZ_monomial 1 0 c)
  rw [h3] at h2
  have h4 : shiftZ 1 (flipZ (shiftZ 1 (qpochZPos c))) = flipZ (qpochZPos c) := by
    rw [flipZ_shiftZ, shiftZ_comp]
    apply eq_iff; intro m n; simp [shiftZ_coeff]
  rw [h4, h2]
noncomputable def JProd (c : Kˣ) : TS K :=
  qpochZPos (c : K) * qpochZNeg ((c⁻¹ : Kˣ) : K)
lemma JProd_shift (c : Kˣ) :
    monomial 1 0 (c : K) * shiftZ 1 (JProd c) = -JProd c := by
  have h1 : (1 - monomial 1 0 (c : K)) * shiftZ 1 (JProd c) =
      qpochZPos (c : K) * ((1 - monomial (-1) 0 ((c⁻¹ : Kˣ) : K)) * qpochZNeg ((c⁻¹ : Kˣ) : K)) := by
    rw [JProd, shiftZ_mul, <- mul_assoc, qpochZPos_shift, qpochZNeg_shift]
  have h2 : (1 - monomial 1 0 (c : K)) * (monomial 1 0 (c : K) * shiftZ 1 (JProd c) + JProd c) = 0 := by
    have hm : (1 - monomial 1 0 (c : K)) * (monomial 1 0 (c : K) * shiftZ 1 (JProd c)) =
        monomial 1 0 (c : K) * ((1 - monomial 1 0 (c : K)) * shiftZ 1 (JProd c)) := by ring
    rw [mul_add, hm, h1]
    have hkey : monomial 1 0 (c : K) * (1 - monomial (-1) 0 ((c⁻¹ : Kˣ) : K)) + (1 - monomial 1 0 (c : K)) = 0 := by
      rw [mul_sub, mul_one, monomial_mul_monomial]
      have hunit : (c : K) * ((c⁻¹ : Kˣ) : K) = 1 := Units.mul_inv c
      have h10 : monomial (1 + -1) (0 + 0) ((c : K) * ((c⁻¹ : Kˣ) : K)) = 1 := by
        rw [hunit]; rfl
      rw [h10]; ring
    calc monomial 1 0 (c : K) * (qpochZPos (c : K) * ((1 - monomial (-1) 0 ((c⁻¹ : Kˣ) : K)) * qpochZNeg ((c⁻¹ : Kˣ) : K))) +
          (1 - monomial 1 0 (c : K)) * JProd c
        = (monomial 1 0 (c : K) * (1 - monomial (-1) 0 ((c⁻¹ : Kˣ) : K)) + (1 - monomial 1 0 (c : K))) *
          (qpochZPos (c : K) * qpochZNeg ((c⁻¹ : Kˣ) : K)) := by unfold JProd; ring
      _ = 0 := by rw [hkey, zero_mul]
  have h0 := one_sub_monomial_mul_eq_zero (a := 1) (b := 0) (by norm_num) (c : K) h2
  exact eq_neg_of_add_eq_zero_left h0
lemma JProd_mul_neg :
    JProd (1 : Kˣ) * scaleZ (-1 : Kˣ) (JProd (1 : Kˣ)) =
      powBoth 2 (by norm_num) (JProd (1 : Kˣ)) := by
  have hs1 : scaleZ (-1 : Kˣ) (qpochZPos (1 : K)) = qpochZPos (-1 : K) := by
    apply eq_iff; intro m n
    let N : ℕ := (max 0 n).toNat + 2
    have hfin : ∀ M : ℕ, scaleZ (-1 : Kˣ) (qpochZPosFin (1 : K) M) = qpochZPosFin (-1 : K) M := by
      intro M
      change scaleZHom (-1 : Kˣ) (qpochZPosFin (1 : K) M) = qpochZPosFin (-1 : K) M
      rw [qpochZPosFin, qpochZPosFin, map_prod (scaleZHom (-1 : Kˣ))]
      refine prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]
      change 1 - scaleZ (-1 : Kˣ) (monomial 1 (k : ℤ) (1 : K)) = 1 - monomial 1 (k : ℤ) (-1 : K)
      rw [scaleZ_monomial]; simp
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    simp only [scaleZ_coeff]
    rw [qpochZPos_coeff_eq (1 : K) hlt, qpochZPos_coeff_eq (-1 : K) hlt]
    exact congrArg (fun g : TS K => g.coeff m n) (hfin N)
  have hs2 : scaleZ (-1 : Kˣ) (qpochZNeg (1 : K)) = qpochZNeg (-1 : K) := by
    unfold qpochZNeg
    have hcomm : ∀ f : TS K, scaleZ (-1 : Kˣ) (flipZ (shiftZ 1 f)) =
        flipZ (shiftZ 1 (scaleZ (-1 : Kˣ) f)) := by
      intro f; apply eq_iff; intro m n
      simp only [scaleZ_coeff, flipZ_coeff, shiftZ_coeff]
      have hinv : ((((-1 : Kˣ) ^ m : Kˣ) : K)) = ((((-1 : Kˣ) ^ (-m) : Kˣ) : K)) := by
        rw [zpow_neg]
        have : ((-1 : Kˣ)⁻¹ : Kˣ) = (-1 : Kˣ) := by ext; simp
        rw [<- inv_zpow, this]
      rw [hinv]
    rw [hcomm, hs1]
  have hneg : qpochZNeg (1 : K) * qpochZNeg (-1 : K) =
      powBoth 2 (by norm_num) (qpochZNeg (1 : K)) := by
    unfold qpochZNeg
    rw [<- flipZ_mul, <- shiftZ_mul, qpochZPos_mul_neg]
    simp only [mul_one]
    apply eq_iff; intro m n
    rw [flipZ_coeff, shiftZ_coeff, powBoth_coeff, powBoth_coeff]
    by_cases hm : ((2 : ℕ) : ℤ) ∣ m
    . rcases hm with ⟨a, rfl⟩
      have h1 : ((2 : ℕ) : ℤ) ∣ -(((2 : ℕ) : ℤ) * a) := ⟨-a, by ring⟩
      have h2 : ((2 : ℕ) : ℤ) ∣ (n - 1 * -(((2 : ℕ) : ℤ) * a)) ↔ ((2 : ℕ) : ℤ) ∣ n := by
        constructor
        . rintro ⟨b, hb⟩; exact ⟨b - a, by linarith⟩
        . rintro ⟨b, hb⟩; exact ⟨b + a, by linarith⟩
      by_cases hn : ((2 : ℕ) : ℤ) ∣ n
      . rcases hn with ⟨b, rfl⟩
        rw [if_pos ⟨h1, h2.2 ⟨b, rfl⟩⟩, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩]
        have hd1 : (-(((2 : ℕ) : ℤ) * a)) / ((2 : ℕ) : ℤ) = -a := by
          have : -(((2 : ℕ) : ℤ) * a) = ((2 : ℕ) : ℤ) * (-a) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
        have hd2 : (((2 : ℕ) : ℤ) * b - 1 * -(((2 : ℕ) : ℤ) * a)) / ((2 : ℕ) : ℤ) = b + a := by
          have : ((2 : ℕ) : ℤ) * b - 1 * -(((2 : ℕ) : ℤ) * a) = ((2 : ℕ) : ℤ) * (b + a) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
        have hd3 : (((2 : ℕ) : ℤ) * a) / ((2 : ℕ) : ℤ) = a := mul_ediv_cancel_left _ (by norm_num)
        have hd4 : (((2 : ℕ) : ℤ) * b) / ((2 : ℕ) : ℤ) = b := mul_ediv_cancel_left _ (by norm_num)
        rw [hd1, hd2, hd3, hd4, flipZ_coeff, shiftZ_coeff]
        congr 1; ring
      . rw [if_neg (fun h => hn (h2.1 h.2)), if_neg (fun h => hn h.2)]
    . rw [if_neg (fun h => hm (by rcases h.1 with ⟨a, ha⟩; exact ⟨-a, by linarith⟩)),
        if_neg (fun h => hm h.1)]
  rw [JProd, scaleZ_mul, val_one, inv_one, val_one, hs1, hs2]
  have hr : qpochZPos (1 : K) * qpochZNeg (1 : K) * (qpochZPos (-1 : K) * qpochZNeg (-1 : K)) =
      (qpochZPos (1 : K) * qpochZPos (-1 : K)) * (qpochZNeg (1 : K) * qpochZNeg (-1 : K)) := by ring
  rw [hr, qpochZPos_mul_neg, hneg, <- powBoth_mul]
  simp
noncomputable def powQ (k : ℕ) (hk : 0 < k) (f : TS K) : TS K where
  coeff := fun m n => by
    classical exact if (k : ℤ) ∣ n then f.coeff m (n / (k : ℤ)) else 0
  finite_below := fun r N => by
    have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
    have hkne : (k : ℤ) ≠ 0 := ne_of_gt hk0
    let r1 : ℤ := r / (k : ℤ)
    let r2 : ℤ := r1 + 1
    have hr1 : (k : ℤ) * r1 ≤ r := by
      have := Int.mul_ediv_add_emod r (k : ℤ)
      have := Int.emod_nonneg r hkne
      dsimp [r1]; linarith
    have hr2 : r ≤ (k : ℤ) * r2 := by
      have := Int.mul_ediv_add_emod r (k : ℤ)
      have := Int.emod_lt_of_pos r hk0
      dsimp [r2, r1]; linarith
    let S1 := (f.finite_below r1 (max 0 N)).image (fun p : ℤ × ℤ => (p.1, (k : ℤ) * p.2))
    let S2 := (f.finite_below r2 (max 0 N)).image (fun p : ℤ × ℤ => (p.1, (k : ℤ) * p.2))
    refine (S1.union S2).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hd : (k : ℤ) ∣ n := by
      by_contra h; exact hne (by classical simp [h])
    rcases hd with ⟨b, rfl⟩
    have hf : f.coeff m b ≠ 0 := by
      intro h0; apply hne
      classical simp [mul_ediv_cancel_left b hkne, h0]
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
    by_cases hm : 0 ≤ m
    . left
      refine ⟨(m, b), ⟨?_, hf⟩, rfl⟩
      dsimp only
      have hmul : (k : ℤ) * (b + r1 * m) ≤ N := by nlinarith
      by_cases h0 : b + r1 * m ≤ 0
      . exact le_trans h0 (le_max_left 0 N)
      . push Not at h0
        have : b + r1 * m ≤ (k : ℤ) * (b + r1 * m) := by nlinarith
        exact le_trans (le_trans this hmul) (le_max_right 0 N)
    . right
      refine ⟨(m, b), ⟨?_, hf⟩, rfl⟩
      dsimp only
      have hmul : (k : ℤ) * (b + r2 * m) ≤ N := by nlinarith
      by_cases h0 : b + r2 * m ≤ 0
      . exact le_trans h0 (le_max_left 0 N)
      . push Not at h0
        have : b + r2 * m ≤ (k : ℤ) * (b + r2 * m) := by nlinarith
        exact le_trans (le_trans this hmul) (le_max_right 0 N)
lemma powQ_coeff (k : ℕ) (hk : 0 < k) (f : TS K) (m n : ℤ) :
    (powQ k hk f).coeff m n = if (k : ℤ) ∣ n then f.coeff m (n / (k : ℤ)) else 0 := rfl
lemma powQ_mul (k : ℕ) (hk : 0 < k) (f g : TS K) :
    powQ k hk (f * g) = powQ k hk f * powQ k hk g := by
  classical
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  have hkne : (k : ℤ) ≠ 0 := ne_of_gt hk0
  apply eq_iff; intro m n
  change (powQ k hk (mul f g)).coeff m n = (mul (powQ k hk f) (powQ k hk g)).coeff m n
  by_cases hd : (k : ℤ) ∣ n
  . rcases hd with ⟨b, rfl⟩
    rw [powQ_coeff, if_pos (dvd_mul_right _ _), mul_ediv_cancel_left b hkne]
    let sf := (f.finite_below 0 (b - g.minSlope 0)).toFinset
    let sf' := sf.image (fun p : ℤ × ℤ => (p.1, (k : ℤ) * p.2))
    rw [mul_coeff_eq_sum f g m b sf, mul_coeff_eq_sum (powQ k hk f) (powQ k hk g) m ((k : ℤ) * b) sf']
    . rw [sum_image (by
        intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (mul_left_cancel₀ hkne h.2))]
      refine sum_congr rfl fun p _ => ?_
      have h2 : (k : ℤ) * b - (k : ℤ) * p.2 = (k : ℤ) * (b - p.2) := by ring
      rw [powQ_coeff, powQ_coeff, h2]
      simp [mul_ediv_cancel_left _ hkne]
    . intro p hf hg
      have hp : (k : ℤ) ∣ p.2 := by by_contra h; exact hf (by rw [powQ_coeff, if_neg h])
      rcases hp with ⟨p2, hp2⟩
      have hf' : f.coeff p.1 p2 ≠ 0 := by
        rw [powQ_coeff, hp2, if_pos (dvd_mul_right _ _), mul_ediv_cancel_left _ hkne] at hf; exact hf
      have hg' : g.coeff (m - p.1) (b - p2) ≠ 0 := by
        have h2 : (k : ℤ) * b - p.2 = (k : ℤ) * (b - p2) := by rw [hp2]; ring
        rw [powQ_coeff, h2, if_pos (dvd_mul_right _ _), mul_ediv_cancel_left _ hkne] at hg; exact hg
      have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
      refine mem_image.2 ⟨(p.1, p2), ?_, Prod.ext rfl hp2.symm⟩
      exact (mtf _).2 ⟨by simp; omega, hf'⟩
    . intro p hf hg
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩
  . rw [powQ_coeff, if_neg hd]
    rw [mul_coeff_eq_sum (powQ k hk f) (powQ k hk g) m n ∅]
    . simp
    . intro p hf hg
      have hp1 : (k : ℤ) ∣ p.2 := by by_contra h; exact hf (by rw [powQ_coeff, if_neg h])
      have hp2 : (k : ℤ) ∣ n - p.2 := by by_contra h; exact hg (by rw [powQ_coeff, if_neg h])
      exfalso; apply hd
      have hn : p.2 + (n - p.2) = n := by ring
      exact hn ▸ dvd_add hp1 hp2
noncomputable def theta4 : PS K :=
  pM fun n =>
    ∑ v ∈ Icc (-(n : ℤ)) (n : ℤ),
      if (n : ℤ) = v * v then (if Even v then (1 : K) else -1) else 0
lemma theta4_coeff (n : ℕ) :
    pK n (theta4 (K := K)) =
      ∑ v ∈ Icc (-(n : ℤ)) (n : ℤ),
        if (n : ℤ) = v * v then (if Even v then (1 : K) else -1) else 0 := by
  unfold theta4; exact coeff_mk n _
lemma theta4_eq_evalZPS_powQ2_jTheta :
    evalZPS (1 : Kˣ) 1 (powQ 2 (by norm_num) (jTheta (K := K))) = theta4 := by
  classical
  ext n
  rw [evalZPS_coeff, theta4_coeff]
  rw [evalZCoeff_eq_sum (1 : Kˣ) 1 (powQ 2 (by norm_num) jTheta) (n : ℤ) (Icc (-(n : ℤ)) (n : ℤ))]
  . refine sum_congr rfl fun v _ => ?_
    rw [one_zpow, val_one, mul_one, powQ_coeff]
    have h2 : v * (v - 1) = 2 * (v * (v - 1) / 2) := by
      rcases tri_even_dvd v with ⟨t, ht⟩
      rw [ht, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    have hiff : ((2 : ℤ) ∣ (n : ℤ) - v /\ ((n : ℤ) - v) / (2 : ℤ) = v * (v - 1) / 2) ↔ (n : ℤ) = v * v := by
      constructor
      . rintro ⟨⟨b, hb⟩, hdiv⟩
        rw [hb, mul_ediv_cancel_left b (by norm_num : (2 : ℤ) ≠ 0)] at hdiv
        linarith
      . intro hnv
        have hsub : (n : ℤ) - v = 2 * (v * (v - 1) / 2) := by linarith
        exact ⟨⟨v * (v - 1) / 2, hsub⟩, by rw [hsub, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]⟩
    by_cases hnv : (n : ℤ) = v * v
    . have ⟨hd, hdiv⟩ := hiff.2 hnv
      have hd' : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * v := by simpa using hd
      have hdiv' : ((n : ℤ) - 1 * v) / ((2 : ℕ) : ℤ) = v * (v - 1) / 2 := by simpa using hdiv
      rw [if_pos hd', if_pos hnv]
      change (if ((n : ℤ) - 1 * v) / ((2 : ℕ) : ℤ) = v * (v - 1) / 2 then (if Even v then (1 : K) else -1) else 0) = _
      rw [if_pos hdiv']
    . rw [if_neg hnv]
      by_cases hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * v
      . rw [if_pos hd]
        have hndiv : ((n : ℤ) - 1 * v) / ((2 : ℕ) : ℤ) ≠ v * (v - 1) / 2 := by
          intro hdiv; apply hnv; exact hiff.1 ⟨by simpa using hd, by simpa using hdiv⟩
        change (if ((n : ℤ) - 1 * v) / ((2 : ℕ) : ℤ) = v * (v - 1) / 2 then (if Even v then (1 : K) else -1) else 0) = 0
        rw [if_neg hndiv]
      . rw [if_neg hd]
  . intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    have hdiv : ((n : ℤ) - 1 * m) / ((2 : ℕ) : ℤ) = m * (m - 1) / 2 := by
      by_contra h
      exact hm (by
        change (if ((n : ℤ) - 1 * m) / ((2 : ℕ) : ℤ) = m * (m - 1) / 2 then (if Even m then (1 : K) else -1) else 0) = 0
        rw [if_neg h])
    have h2 : m * (m - 1) = 2 * (m * (m - 1) / 2) := by
      rcases tri_even_dvd m with ⟨t, ht⟩
      rw [ht, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    rcases hd with ⟨b, hb⟩
    rw [hb, mul_ediv_cancel_left b (by norm_num : ((2 : ℕ) : ℤ) ≠ 0)] at hdiv
    have hnm : (n : ℤ) = m * m := by push_cast at hb; linarith
    have habs : |m| ≤ (n : ℤ) := by
      have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
      have h0 : 0 ≤ |m| := abs_nonneg m
      by_cases hm0 : |m| = 0
      . omega
      . have hm1 : 1 ≤ |m| := by omega
        have : |m| ≤ |m| * |m| := by nlinarith
        linarith
    exact mem_Icc.2 (abs_le.1 habs)
lemma jTheta_mul_neg :
    jTheta (K := K) * scaleZ (-1 : Kˣ) (jTheta (K := K)) =
      embedPS (theta4 (K := K)) * powBoth 2 (by norm_num) (jTheta (K := K)) := by
  classical
  apply eq_iff; intro m n
  let B : ℤ := |m| + |n| + 4
  let S : Finset (ℤ × ℤ) := (Icc (-B) B).image (fun a => (a, a * (a - 1) / 2))
  have hLHS : (jTheta (K := K) * scaleZ (-1 : Kˣ) jTheta).coeff m n =
      ∑ a ∈ Icc (-B) B,
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0 := by
    change (mul jTheta (scaleZ (-1 : Kˣ) jTheta)).coeff m n = _
    rw [mul_coeff_eq_sum jTheta (scaleZ (-1 : Kˣ) jTheta) m n S]
    . rw [sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
      refine sum_congr rfl fun a _ => ?_
      simp only [scaleZ_coeff, jTheta, ↓reduceIte]
      have hsign : ((((-1 : Kˣ) ^ (m - a) : Kˣ) : K) * (if Even (m - a) then (1 : K) else -1)) = 1 := by
        have hunit : ((((-1 : Kˣ) ^ (m - a) : Kˣ) : K)) = if Even (m - a) then (1 : K) else -1 := by
          rcases even_or_odd (m - a) with ⟨t, ht⟩ | ⟨t, ht⟩
          . rw [if_pos ⟨t, ht⟩, ht]
            have : t + t = 2 * t := by ring
            rw [this, zpow_mul]
            have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by ext; norm_num
            rw [hsq, one_zpow, val_one]
          . have hnot : ¬ Even (m - a) := by
              rintro ⟨s, hs⟩; omega
            rw [if_neg hnot, ht, zpow_add, zpow_mul]
            have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by ext; norm_num
            rw [hsq, one_zpow, one_mul, zpow_one]; simp
        rw [hunit]
        split_ifs <;> ring
      have heq : (n - a * (a - 1) / 2 = (m - a) * (m - a - 1) / 2) ↔
          (n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2) := by omega
      by_cases h : n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
      . rw [if_pos (heq.2 h), if_pos h]
        have : (if Even a then (1 : K) else -1) *
            ((((-1 : Kˣ) ^ (m - a) : Kˣ) : K) * (if Even (m - a) then 1 else -1)) =
            (if Even a then (1 : K) else -1) := by rw [hsign, mul_one]
        exact this
      . rw [if_neg (fun h' => h (heq.1 h')), if_neg h, mul_zero, mul_zero]
    . intro p hf hg
      have hp2 : p.2 = p.1 * (p.1 - 1) / 2 := by
        by_contra h; exact hf (by simp [jTheta, h])
      have hq2 : n - p.2 = (m - p.1) * (m - p.1 - 1) / 2 := by
        by_contra h; exact hg (by simp only [scaleZ_coeff, jTheta, if_neg h, mul_zero])
      have htri_nn : ∀ x : ℤ, 0 ≤ x * (x - 1) / 2 := by
        intro x
        have : 0 ≤ x * (x - 1) := by
          by_cases hx : 0 ≤ x
          . by_cases hx0 : x = 0
            . simp [hx0]
            . have : 1 ≤ x := by omega
              nlinarith
          . nlinarith
        omega
      have hbound : p.1 * (p.1 - 1) / 2 ≤ n := by linarith [htri_nn (m - p.1)]
      have habs : |p.1| ≤ B := by
        by_contra hgt; push Not at hgt
        have h2 : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
          rcases tri_even_dvd p.1 with ⟨t, ht⟩
          rw [ht, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
        have hm2 : p.1 * p.1 = |p.1| * |p.1| := (abs_mul_abs_self p.1).symm
        have hle1 : |p.1| * (|p.1| - 1) ≤ 2 * n := by
          have : p.1 ≤ |p.1| := le_abs_self p.1
          nlinarith
        have hbig : 4 ≤ |p.1| := by dsimp [B] at hgt; linarith [abs_nonneg m, abs_nonneg n]
        have hbig2 : |n| + 3 ≤ |p.1| - 1 := by dsimp [B] at hgt; linarith [abs_nonneg m]
        have hn0 : 0 ≤ |n| := abs_nonneg n
        have : 4 * (|n| + 3) ≤ |p.1| * (|p.1| - 1) := by nlinarith
        have : n ≤ |n| := le_abs_self n
        linarith
      exact mem_image.2 ⟨p.1, mem_Icc.2 (abs_le.1 habs), Prod.ext rfl hp2.symm⟩
  rw [hLHS]
  by_cases hm : Even m
  . rcases hm with ⟨u, rfl⟩
    have h2 : ((2 : ℕ) : ℤ) ∣ u + u := ⟨u, by push_cast; ring⟩
    have hdiv : (u + u) / ((2 : ℕ) : ℤ) = u := by
      have : u + u = ((2 : ℕ) : ℤ) * u := by push_cast; ring
      rw [this, mul_ediv_cancel_left _ (by norm_num)]
    have hRHS : (embedPS (theta4 (K := K)) * powBoth 2 (by norm_num) jTheta).coeff (u + u) n =
        if 0 ≤ n - 2 * (u * (u - 1) / 2) then
          (if Even u then (1 : K) else -1) *
            pK (n - 2 * (u * (u - 1) / 2)).toNat (theta4 (K := K))
        else 0 := by
      change (mul (embedPS theta4) (powBoth 2 (by norm_num) jTheta)).coeff (u + u) n = _
      rw [mul_coeff_eq_sum _ _ (u + u) n {(0, n - 2 * (u * (u - 1) / 2))}]
      . simp only [sum_singleton, embedPS_coeff, sub_zero, powBoth_coeff, true_and]
        have hsub : n - (n - 2 * (u * (u - 1) / 2)) = ((2 : ℕ) : ℤ) * (u * (u - 1) / 2) := by
          push_cast; ring
        rw [hsub]
        have hd2 : ((2 : ℕ) : ℤ) ∣ u + u /\ ((2 : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) * (u * (u - 1) / 2) :=
          ⟨h2, dvd_mul_right _ _⟩
        have hj : (powBoth 2 (by norm_num) (jTheta (K := K))).coeff (u + u)
            (((2 : ℕ) : ℤ) * (u * (u - 1) / 2)) = if Even u then (1 : K) else -1 := by
          rw [powBoth_coeff, if_pos hd2, hdiv, mul_ediv_cancel_left _ (by norm_num)]
          simp [jTheta]
        rw [<- powBoth_coeff 2 (by norm_num) (jTheta (K := K)), hj]
        split_ifs <;> ring
      . intro p hf hg
        have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [powBoth_coeff] at hg
        have hd : ((2 : ℕ) : ℤ) ∣ u + u - p.1 /\ ((2 : ℕ) : ℤ) ∣ n - p.2 := by
          by_contra h; exact hg (if_neg h)
        rw [if_pos hd] at hg
        have hj : (n - p.2) / ((2 : ℕ) : ℤ) = ((u + u - p.1) / ((2 : ℕ) : ℤ)) * (((u + u - p.1) / ((2 : ℕ) : ℤ)) - 1) / 2 := by
          by_contra h
          exact hg (by
            change (if (n - p.2) / ((2 : ℕ) : ℤ) = ((u + u - p.1) / ((2 : ℕ) : ℤ)) * (((u + u - p.1) / ((2 : ℕ) : ℤ)) - 1) / 2
              then (if Even ((u + u - p.1) / ((2 : ℕ) : ℤ)) then (1 : K) else -1) else 0) = 0
            rw [if_neg h])
        rw [hp1.1, sub_zero, hdiv] at hj
        rcases hd.2 with ⟨t, ht⟩
        rw [ht, mul_ediv_cancel_left t (by norm_num)] at hj
        have hp2 : p.2 = n - 2 * (u * (u - 1) / 2) := by push_cast at ht; linarith
        exact mem_singleton.2 (Prod.ext hp1.1 hp2)
    rw [hRHS]
    have hquad : ∀ a : ℤ,
        a * (a - 1) / 2 + (u + u - a) * (u + u - a - 1) / 2 =
          2 * (u * (u - 1) / 2) + (a - u) * (a - u) := by
      intro a
      have h1 : a * (a - 1) = 2 * (a * (a - 1) / 2) := by
        rcases tri_even_dvd a with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
      have h2' : (u + u - a) * (u + u - a - 1) = 2 * ((u + u - a) * (u + u - a - 1) / 2) := by
        rcases tri_even_dvd (u + u - a) with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
      have h3 : u * (u - 1) = 2 * (u * (u - 1) / 2) := by
        rcases tri_even_dvd u with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
      linarith
    by_cases hnn : 0 ≤ n - 2 * (u * (u - 1) / 2)
    . rw [if_pos hnn, theta4_coeff, mul_sum]
      set d : ℕ := (n - 2 * (u * (u - 1) / 2)).toNat
      have hd_eq : (d : ℤ) = n - 2 * (u * (u - 1) / 2) := toNat_of_nonneg hnn
      have hsum_eq :
          (∑ a ∈ Icc (-B) B,
            if n = a * (a - 1) / 2 + (u + u - a) * (u + u - a - 1) / 2
            then (if Even a then (1 : K) else -1) else 0) =
          ∑ v ∈ Icc (-(B + |u|)) (B + |u|),
            if (d : ℤ) = v * v then (if Even u then (1 : K) else -1) * (if Even v then 1 else -1) else 0 := by
        symm
        rw [<- sum_subset (s₁ := (Icc (-B) B).image (fun a => a - u))]
        . rw [sum_image (by intro x _ y _ h; linarith)]
          refine sum_congr rfl fun a _ => ?_
          rw [hquad a]
          have hiff : (n = 2 * (u * (u - 1) / 2) + (a - u) * (a - u)) ↔ ((d : ℤ) = (a - u) * (a - u)) := by
            omega
          by_cases he : (d : ℤ) = (a - u) * (a - u)
          . rw [if_pos (hiff.2 he), if_pos he]
            rcases even_or_odd u with ⟨tu, htu⟩ | ⟨tu, htu⟩ <;>
            rcases even_or_odd (a - u) with ⟨tv, htv⟩ | ⟨tv, htv⟩
            . have ha : Even a := ⟨tu + tv, by linarith⟩
              have hu : Even u := ⟨tu, htu⟩
              have hv : Even (a - u) := ⟨tv, htv⟩
              simp [ha, hu, hv]
            . have ha : ¬ Even a := by rintro ⟨s, hs⟩; omega
              have hu : Even u := ⟨tu, htu⟩
              have hnv : ¬ Even (a - u) := by rintro ⟨s, hs⟩; omega
              simp [ha, hu, hnv]
            . have ha : ¬ Even a := by rintro ⟨s, hs⟩; omega
              have hnu : ¬ Even u := by rintro ⟨s, hs⟩; omega
              have hv : Even (a - u) := ⟨tv, htv⟩
              simp [ha, hnu, hv]
            . have ha : Even a := ⟨tu + tv + 1, by linarith⟩
              have hnu : ¬ Even u := by rintro ⟨s, hs⟩; omega
              have hnv : ¬ Even (a - u) := by rintro ⟨s, hs⟩; omega
              simp [ha, hnu, hnv]
          . rw [if_neg (fun h => he (hiff.1 h)), if_neg he]
        . intro v hv
          rcases mem_image.1 hv with ⟨a, ha, rfl⟩
          have ha' := mem_Icc.1 ha
          have hu1 := le_abs_self u
          have hu2 := neg_abs_le u
          exact mem_Icc.2 ⟨by linarith, by linarith⟩
        . intro v _ hnot
          by_cases hv : (d : ℤ) = v * v
          . exfalso; apply hnot
            refine mem_image.2 ⟨u + v, mem_Icc.2 ?_, by ring⟩
            have htri_u : 0 ≤ u * (u - 1) / 2 := by
              have : 0 ≤ u * (u - 1) := by
                by_cases hu0 : 0 ≤ u
                . by_cases h0 : u = 0
                  . simp [h0]
                  . have : 1 ≤ u := by omega
                    nlinarith
                . nlinarith
              omega
            have hvv : v * v ≤ n := by linarith
            have hvle : |v| ≤ |n| + 1 := by
              have hv2 : v * v = |v| * |v| := (abs_mul_abs_self v).symm
              have hv0 : 0 ≤ |v| := abs_nonneg v
              by_cases h0 : |v| = 0
              . linarith [abs_nonneg n]
              . have h1 : 1 ≤ |v| := by omega
                have : |v| ≤ |v| * |v| := by nlinarith
                have : n ≤ |n| := le_abs_self n
                linarith
            have hu2 : |u| ≤ |u + u| := by
              have : |u + u| = 2 * |u| := by
                have : u + u = 2 * u := by ring
                rw [this, abs_mul]; norm_num
              linarith [abs_nonneg u]
            have htri_abs : |u + v| ≤ |u| + |v| := abs_add_le u v
            have : |u + v| ≤ B := by dsimp [B]; linarith
            exact abs_le.1 this
          . rw [if_neg hv]
      rw [hsum_eq]
      symm
      rw [<- sum_subset (s₁ := Icc (-(d : ℤ)) (d : ℤ)) (s₂ := Icc (-(B + |u|)) (B + |u|))]
      . refine sum_congr rfl fun v _ => by split_ifs <;> ring
      . intro v hv
        have hv' := mem_Icc.1 hv
        have htri_u : 0 ≤ u * (u - 1) / 2 := by
          have : 0 ≤ u * (u - 1) := by
            by_cases hu0 : 0 ≤ u
            . by_cases h0 : u = 0
              . simp [h0]
              . have : 1 ≤ u := by omega
                nlinarith
            . nlinarith
          omega
        have hdle : (d : ℤ) ≤ |n| := by
          have : n ≤ |n| := le_abs_self n
          omega
        have : (d : ℤ) ≤ B + |u| := by dsimp [B]; linarith [abs_nonneg (u + u), abs_nonneg u]
        exact mem_Icc.2 ⟨by linarith, by linarith⟩
      . intro v _ hnot
        by_cases hv : (d : ℤ) = v * v
        . exfalso; apply hnot
          have hvle : |v| ≤ (d : ℤ) := by
            have hv2 : v * v = |v| * |v| := (abs_mul_abs_self v).symm
            have hv0 : 0 ≤ |v| := abs_nonneg v
            by_cases h0 : |v| = 0
            . omega
            . have h1 : 1 ≤ |v| := by omega
              have : |v| ≤ |v| * |v| := by nlinarith
              linarith
          exact mem_Icc.2 (abs_le.1 hvle)
        . rw [if_neg hv]
    . rw [if_neg hnn]
      refine sum_eq_zero fun a _ => ?_
      rw [hquad a]
      have hsq : 0 ≤ (a - u) * (a - u) := mul_self_nonneg _
      have : n ≠ 2 * (u * (u - 1) / 2) + (a - u) * (a - u) := by omega
      rw [if_neg this]
  ·
    have hndvd : ¬ ((2 : ℕ) : ℤ) ∣ m := by
      rintro ⟨u, hu⟩; apply hm; exact ⟨u, by push_cast at hu; linarith⟩
    have hRHS0 : (embedPS (theta4 (K := K)) * powBoth 2 (by norm_num) jTheta).coeff m n = 0 := by
      change (mul (embedPS theta4) (powBoth 2 (by norm_num) jTheta)).coeff m n = 0
      rw [mul_coeff_eq_sum _ _ m n ∅]
      . simp
      . intro p hf hg
        have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [powBoth_coeff] at hg
        have hd : ((2 : ℕ) : ℤ) ∣ m - p.1 /\ ((2 : ℕ) : ℤ) ∣ n - p.2 := by
          by_contra h; exact hg (if_neg h)
        rw [hp1.1, sub_zero] at hd
        exact absurd hd.1 hndvd
    rw [hRHS0]
    let B' : ℤ := B + |m|
    have hgrow : (∑ a ∈ Icc (-B) B,
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0) =
        ∑ a ∈ Icc (-B') B',
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0 := by
      refine sum_subset (fun a ha => mem_Icc.2
        ⟨by linarith [(mem_Icc.1 ha).1, abs_nonneg m],
         by linarith [(mem_Icc.1 ha).2, abs_nonneg m]⟩) ?_
      intro a _ hnot
      by_cases he : n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
      . exfalso; apply hnot
        have htri_nn : ∀ x : ℤ, 0 ≤ x * (x - 1) / 2 := by
          intro x
          have : 0 ≤ x * (x - 1) := by
            by_cases hx : 0 ≤ x
            . by_cases hx0 : x = 0
              . simp [hx0]
              . have : 1 ≤ x := by omega
                nlinarith
            . nlinarith
          omega
        have hbound : a * (a - 1) / 2 ≤ n := by linarith [htri_nn (m - a)]
        have habs : |a| ≤ B := by
          by_contra hgt; push Not at hgt
          have h2 : a * (a - 1) = 2 * (a * (a - 1) / 2) := by
            rcases tri_even_dvd a with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
          have hm2 : a * a = |a| * |a| := (abs_mul_abs_self a).symm
          have hle1 : |a| * (|a| - 1) ≤ 2 * n := by
            have : a ≤ |a| := le_abs_self a
            nlinarith
          have hbig : 4 ≤ |a| := by dsimp [B] at hgt; linarith [abs_nonneg m, abs_nonneg n]
          have hbig2 : |n| + 3 ≤ |a| - 1 := by dsimp [B] at hgt; linarith [abs_nonneg m]
          have hn0 : 0 ≤ |n| := abs_nonneg n
          have : 4 * (|n| + 3) ≤ |a| * (|a| - 1) := by nlinarith
          have : n ≤ |n| := le_abs_self n
          linarith
        exact mem_Icc.2 (abs_le.1 habs)
      . rw [if_neg he]
    rw [hgrow]
    let Ssym : Finset ℤ := Icc (-B' - |m|) (B' + |m| + |m|)
    let R_end : ℤ := B' + |m|
    let L_end : ℤ := m - R_end
    have hgrow2 : (∑ a ∈ Icc (-B') B',
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0) =
        ∑ a ∈ Icc L_end R_end,
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0 := by
      refine sum_subset (fun a ha => mem_Icc.2
        ⟨by dsimp [L_end, R_end]; linarith [(mem_Icc.1 ha).1, le_abs_self m],
         by dsimp [R_end]; linarith [(mem_Icc.1 ha).2, abs_nonneg m]⟩) ?_
      intro a _ hnot
      by_cases he : n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
      . exfalso; apply hnot
        have htri_nn : ∀ x : ℤ, 0 ≤ x * (x - 1) / 2 := by
          intro x
          have : 0 ≤ x * (x - 1) := by
            by_cases hx : 0 ≤ x
            . by_cases hx0 : x = 0
              . simp [hx0]
              . have : 1 ≤ x := by omega
                nlinarith
            . nlinarith
          omega
        have hbound : a * (a - 1) / 2 ≤ n := by linarith [htri_nn (m - a)]
        have habs : |a| ≤ B' := by
          have habs0 : |a| ≤ B := by
            by_contra hgt; push Not at hgt
            have h2 : a * (a - 1) = 2 * (a * (a - 1) / 2) := by
              rcases tri_even_dvd a with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
            have hm2 : a * a = |a| * |a| := (abs_mul_abs_self a).symm
            have hle1 : |a| * (|a| - 1) ≤ 2 * n := by
              have : a ≤ |a| := le_abs_self a
              nlinarith
            have hbig : 4 ≤ |a| := by dsimp [B] at hgt; linarith [abs_nonneg m, abs_nonneg n]
            have hbig2 : |n| + 3 ≤ |a| - 1 := by dsimp [B] at hgt; linarith [abs_nonneg m]
            have hn0 : 0 ≤ |n| := abs_nonneg n
            have : 4 * (|n| + 3) ≤ |a| * (|a| - 1) := by nlinarith
            have : n ≤ |n| := le_abs_self n
            linarith
          dsimp [B']; linarith [abs_nonneg m]
        exact mem_Icc.2 (abs_le.1 habs)
      . rw [if_neg he]
    rw [hgrow2]
    refine Finset.sum_involution (fun a _ => m - a) ?_ ?_ ?_ ?_
    . intro a _
      have hev : Even (m - a) ↔ ¬ Even a := by
        rcases even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
        . constructor
          . rintro ⟨s, hs⟩; exfalso; apply hm; exact ⟨s + t, by linarith⟩
          . intro h; exact absurd ⟨t, ht⟩ h
        . constructor
          . intro _ ⟨s, hs⟩; omega
          . intro _
            rcases even_or_odd m with hm' | ⟨s, hs⟩
            . exact absurd hm' hm
            . exact ⟨s - t, by linarith⟩
      have hcomm : (m - a) * (m - a - 1) / 2 + (m - (m - a)) * (m - (m - a) - 1) / 2 =
          a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2 := by
        have : m - (m - a) = a := by ring
        rw [this, add_comm]
      rw [hcomm]
      by_cases he : n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
      . rw [if_pos he, if_pos he]
        by_cases ha : Even a
        . rw [if_pos ha, if_neg (fun h => (hev.1 h) ha)]; ring
        . rw [if_neg ha, if_pos (hev.2 ha)]; ring
      . rw [if_neg he, if_neg he, add_zero]
    . intro a _ _ h; apply hm; exact ⟨a, by linarith⟩
    . intro a ha
      have ha' := mem_Icc.1 ha
      exact mem_Icc.2 ⟨by dsimp [L_end, R_end] at *; linarith, by dsimp [L_end, R_end] at *; linarith⟩
    . intro a _; ring
lemma qpochZNeg_support (c : K) {m n : ℤ} (h : (qpochZNeg c).coeff m n ≠ 0) :
    m ≤ 0 /\ (-m) * (-m + 1) / 2 ≤ n := by
  unfold qpochZNeg at h
  rw [flipZ_coeff, shiftZ_coeff] at h
  obtain ⟨h1, h2⟩ := qpochZPos_support c h
  have htri : (-m) * (-m + 1) / 2 = (-m) * (-m - 1) / 2 + (-m) := by
    rw [mul_comm (-m) (-m + 1)]
    exact tri_succ (-m)
  exact ⟨by omega, by omega⟩
lemma JProd_support_nonneg (c : Kˣ) {m n : ℤ} (h : (JProd c).coeff m n ≠ 0) : 0 ≤ n := by
  classical
  change (mul (qpochZPos (c : K)) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (mul_support_finite (qpochZPos (c : K)) (qpochZNeg ((c⁻¹ : Kˣ) : K)) m n).toFinset,
      (qpochZPos (c : K)).coeff p.1 p.2 * (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (mtf _).1 hp
  obtain ⟨ha1, hb1⟩ := qpochZPos_support (c : K) hf
  obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
  have h1 : 0 ≤ p.1 * (p.1 - 1) / 2 := by
    have : 0 ≤ p.1 * (p.1 - 1) := by
      by_cases h0 : p.1 = 0
      . simp [h0]
      . have : 1 ≤ p.1 := by omega
        nlinarith
    omega
  have h2 : 0 ≤ (-(m - p.1)) * (-(m - p.1) + 1) / 2 := by
    have : 0 ≤ (-(m - p.1)) * (-(m - p.1) + 1) := by nlinarith
    omega
  omega
lemma JProd_coeff_zero_zero : (JProd (1 : Kˣ)).coeff 0 0 = 1 := by
  classical
  change (mul (qpochZPos (1 : K)) (qpochZNeg ((1⁻¹ : Kˣ) : K))).coeff 0 0 = 1
  rw [mul_coeff_eq_sum _ _ 0 0 {(0, 0)}]
  . simp only [sum_singleton, sub_zero, inv_one, val_one]
    have h1 : (qpochZPos (1 : K)).coeff 0 0 = 1 := by
      rw [qpochZPos_coeff_eq (1 : K) (N := 1) (by norm_num)]
      rw [qpochZPosFin, prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 /\ (0 : ℤ) = 0 then (1 : K) else 0) = 1
      simp
    have h2 : (qpochZNeg (1 : K)).coeff 0 0 = 1 := by
      unfold qpochZNeg; rw [flipZ_coeff, shiftZ_coeff]; simp [h1]
    rw [h1, h2, mul_one]
  . intro p hf hg
    obtain ⟨ha1, hb1⟩ := qpochZPos_support (1 : K) hf
    obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((1⁻¹ : Kˣ) : K) hg
    have h01 : 0 ≤ p.2 := by
      have : 0 ≤ p.1 * (p.1 - 1) := by
        by_cases h0 : p.1 = 0
        . simp [h0]
        . have : 1 ≤ p.1 := by omega
          nlinarith
      omega
    have h02 : 0 ≤ (0 - p.2) := by
      have : 0 ≤ (-(0 - p.1)) * (-(0 - p.1) + 1) := by nlinarith
      omega
    have hp2 : p.2 = 0 := by omega
    have hp1 : p.1 = 0 := by
      by_contra hne
      have hpos : 1 ≤ p.1 := by omega
      have hge1 : 1 ≤ p.1 * (p.1 + 1) / 2 := by
        have : 2 ≤ p.1 * (p.1 + 1) := by nlinarith
        omega
      have : -(0 - p.1) = p.1 := by ring
      rw [this] at hb2; omega
    exact mem_singleton.2 (Prod.ext hp1 hp2)
lemma embedPS_mul_jTheta_coeff_zero (a : PS K) (n : ℤ) :
    (embedPS a * jTheta).coeff 0 n = if 0 ≤ n then pK n.toNat a else 0 := by
  classical
  change (mul (embedPS a) jTheta).coeff 0 n = _
  rw [mul_coeff_eq_sum (embedPS a) jTheta 0 n {(0, n)}]
  . simp [embedPS_coeff, jTheta]
  . intro p hf hg
    have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
    rw [hp1.1, sub_zero] at hg
    have hp2 : n - p.2 = 0 := by by_contra h; exact hg (by simp [jTheta, h])
    exact mem_singleton.2 (Prod.ext hp1.1 (by omega))
lemma JProd_eq_embedPS_mul_jTheta :
    let a : PS K := pM fun n => (JProd (1 : Kˣ)).coeff 0 (n : ℤ)
    JProd (1 : Kˣ) = embedPS a * jTheta := by
  intro a
  have hdiff : JProd (1 : Kˣ) - embedPS a * jTheta = 0 := by
    refine liouville_theta1_eq_zero (1 : Kˣ) ?_ ?_
    . rw [shiftZ_sub, shiftZ_mul, shiftZ_embedPS, mul_sub, JProd_shift, val_one]
      have h2 : monomial 1 0 (1 : K) * (embedPS a * shiftZ 1 jTheta) =
          embedPS a * (monomial 1 0 (1 : K) * shiftZ 1 jTheta) := by ring
      rw [h2, jTheta_shiftZ]; ring
    . intro n
      rw [sub_coeff, embedPS_mul_jTheta_coeff_zero]
      by_cases hn : 0 ≤ n
      . lift n to ℕ using hn
        simp [a]
      . rw [if_neg hn, sub_zero]
        by_contra hne
        exact hn (JProd_support_nonneg (1 : Kˣ) hne)
  exact sub_eq_zero.1 hdiff
noncomputable def oddEulerProd : PS K :=
  infProdPS (fun k => if k = 0 then 1 else if Odd k then 1 - X ^ k else 1)
lemma oddEulerProd_cond (k n : ℕ) (h : n < k) :
    pK n
      ((if k = 0 then (1 : PS K) else if Odd k then 1 - X ^ k else 1) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  split_ifs with ho
  . have hsub : (1 : PS K) - X ^ k - 1 = -(X ^ k) := by ring
    rw [hsub, map_neg, coeff_X_pow, if_neg (ne_of_lt h), neg_zero]
  . simp
lemma oddEulerProd_mul_psPow2_eulerProd :
    oddEulerProd (K := K) * psPow 2 (eulerProd (K := K)) = eulerProd (K := K) := by
  have heven : psPow 2 (eulerProd (K := K)) =
      infProdPS (fun k => if k = 0 then 1 else if Even k then 1 - X ^ k else 1) := by
    have hcond : ∀ k n, n < k ->
        pK n ((if k = 0 then (1 : PS K) else if Even k then 1 - X ^ k else 1) - 1) = 0 := by
      intro k n hnk
      have hk : k ≠ 0 := by omega
      rw [if_neg hk]
      split_ifs with he
      . have hsub : (1 : PS K) - X ^ k - 1 = -(X ^ k) := by ring
        rw [hsub, map_neg, coeff_X_pow, if_neg (ne_of_lt hnk), neg_zero]
      . simp
    ext n
    rw [infProdPS_coeff_eq hcond (n := n) (N := 2 * (n + 1)) (by omega)]
    rw [psPow_coeff]
    have hfin : ∀ M : ℕ, psPow 2 (∏ j ∈ range M, if j = 0 then (1 : PS K) else 1 - X ^ j) =
        ∏ k ∈ range (2 * M), if k = 0 then (1 : PS K) else if Even k then 1 - X ^ k else 1 := by
      intro M
      induction M with
      | zero => simp [psPow_one (by norm_num : 0 < 2)]
      | succ M ih =>
        rw [prod_range_succ, psPow_mul (by norm_num : 0 < 2), ih]
        have h2M : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
        rw [h2M, prod_range_succ, prod_range_succ]
        have hodd : ¬ Even (2 * M + 1) := by rintro ⟨t, ht⟩; omega
        have hev : Even (2 * M) := ⟨M, by omega⟩
        have h2M1 : 2 * M + 1 ≠ 0 := by omega
        rw [if_neg h2M1, if_neg hodd, mul_one]
        congr 1
        by_cases hM : M = 0
        . subst hM; simp [psPow_one (by norm_num : 0 < 2)]
        . rw [if_neg hM, if_neg (by omega), if_pos hev]
          ext t
          rw [psPow_coeff, map_sub, map_sub, coeff_one, coeff_X_pow,
            coeff_X_pow]
          by_cases ht0 : t = 0
          . subst ht0; simp [hM, Ne.symm hM]
          . rw [coeff_one, if_neg ht0]
            by_cases h2t : 2 ∣ t
            . rcases h2t with ⟨s, rfl⟩
              have hs0 : s ≠ 0 := by omega
              rw [if_pos (dvd_mul_right 2 s), Nat.mul_div_cancel_left s (by norm_num),
                if_neg hs0]
              have hiff : s = M ↔ 2 * s = 2 * M := by omega
              by_cases hsm : s = M
              . rw [if_pos hsm, if_pos (hiff.1 hsm)]
              . rw [if_neg hsm, if_neg (fun h => hsm (hiff.2 h))]
            . rw [if_neg h2t]
              have hne : 2 * M ≠ t := by intro h; exact h2t ⟨M, h.symm⟩
              rw [if_neg (Ne.symm hne), sub_self]
    have hmul : pK n (psPow 2 (∏ j ∈ range (n + 1),
        if j = 0 then (1 : PS K) else 1 - X ^ j)) =
        if 2 ∣ n then pK (n / 2) (eulerProd (K := K)) else 0 := by
      rw [psPow_coeff]
      split_ifs with hd
      . exact (infProdPS_coeff_eq (eulerProd_cond (K := K)) (by omega)).symm
      . rfl
    rw [<- hmul, hfin (n + 1)]
  rw [oddEulerProd, heven, infProdPS_mul oddEulerProd_cond]
  . rw [eulerProd]
    congr 1; funext k
    by_cases hk : k = 0
    . simp [hk]
    . rw [if_neg hk, if_neg hk, if_neg hk]
      rcases Nat.even_or_odd k with he | ho
      . have hno : ¬ Odd k := Nat.not_odd_iff_even.2 he
        rw [if_neg hno, if_pos he, one_mul]
      . have hne : ¬ Even k := Nat.not_even_iff_odd.2 ho
        rw [if_pos ho, if_neg hne, mul_one]
  . intro k n hnk
    have hk : k ≠ 0 := by omega
    rw [if_neg hk]
    split_ifs with he
    . have hsub : (1 : PS K) - X ^ k - 1 = -(X ^ k) := by ring
      rw [hsub, map_neg, coeff_X_pow, if_neg (ne_of_lt hnk), neg_zero]
    . simp
lemma evalZPS_powQ2_qpochZPos :
    evalZPS (1 : Kˣ) 1 (powQ 2 (by norm_num) (qpochZPos (1 : K))) = oddEulerProd (K := K) := by
  ext n
  rw [evalZPS_coeff, oddEulerProd, infProdPS_coeff_eq oddEulerProd_cond (n := n) (N := 2 * (n + 1)) (by omega)]
  have hfin : ∀ M : ℕ, evalZPS (1 : Kˣ) 1 (powQ 2 (by norm_num) (qpochZPosFin (1 : K) M)) =
      ∏ k ∈ range (2 * M), if k = 0 then (1 : PS K) else if Odd k then 1 - X ^ k else 1 := by
    intro M
    induction M with
    | zero =>
      simp only [qpochZPosFin, range_zero, prod_empty, mul_zero]
      ext t; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : Kˣ) 1 _ (t : ℤ) {0}]
      . rw [sum_singleton, one_zpow, val_one, mul_one, powQ_coeff, coeff_one]
        by_cases ht : t = 0
        . subst ht
          simp only [↓reduceIte, mul_zero, sub_zero]
          change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) = 1
          simp
        . rw [if_neg ht]
          split_ifs with hd
          . rcases hd with ⟨b, hb⟩
            have hb0 : b ≠ 0 := by intro h; subst h; omega
            change (if (0 : ℤ) = 0 /\ ((t : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ) = 0 then (1 : K) else 0) = 0
            rw [hb, mul_ediv_cancel_left b (by norm_num)]; simp [hb0]
          . rfl
      . intro m hm
        rw [powQ_coeff] at hm
        have hd : ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
        rw [if_pos hd] at hm
        rw [mem_singleton]
        by_contra hne
        exact hm (by change (if m = 0 /\ _ then (1 : K) else 0) = 0; simp [hne])
    | succ M ih =>
      have hmin1 : ∀ f : TS K,
          (∀ a b, f.coeff a b ≠ 0 -> 0 ≤ a /\ a * (a - 1) / 2 ≤ b) ->
          0 ≤ (powQ 2 (by norm_num) f).minSlope 1 := by
        intro f hf
        unfold minSlope
        split_ifs with hs
        . rw [Finset.le_inf'_iff]; intro p hp
          have hne := ((mtf _).1 hp).2
          rw [powQ_coeff] at hne
          have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
          rw [if_pos hd] at hne
          obtain ⟨ha, hb⟩ := hf p.1 (p.2 / ((2 : ℕ) : ℤ)) hne
          rcases hd with ⟨b, hb2⟩
          rw [hb2, mul_ediv_cancel_left b (by norm_num)] at hb
          have h0 : 0 ≤ p.1 * (p.1 - 1) / 2 := by
            have : 0 ≤ p.1 * (p.1 - 1) := by
              by_cases h : p.1 = 0
              . simp [h]
              . have : 1 ≤ p.1 := by omega
                nlinarith
            omega
          push_cast at hb2; omega
        . exact le_refl 0
      have hmin_fac : 0 ≤ (powQ 2 (by norm_num) (1 - monomial 1 (M : ℤ) (1 : K))).minSlope 1 := by
        refine hmin1 _ fun a b hab => ?_
        by_cases h0 : a = 0 /\ b = 0
        . rcases h0 with ⟨rfl, rfl⟩; norm_num
        . by_cases h1 : a = 1 /\ b = (M : ℤ)
          . rcases h1 with ⟨rfl, rfl⟩; simp
          . exfalso; apply hab
            rw [sub_coeff]
            change (if a = 0 /\ b = 0 then (1 : K) else 0) - (if a = 1 /\ b = (M : ℤ) then (1 : K) else 0) = 0
            rw [if_neg h0, if_neg h1, sub_zero]
      have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) (1 : K)) :=
        prod_range_succ _ M
      rw [hstep, powQ_mul,
        evalZPS_mul (1 : Kˣ) 1 (hmin1 _ (fun _ _ h => let ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) M h; ⟨h1, h3⟩)) hmin_fac,
        ih]
      have h2M : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
      rw [h2M, prod_range_succ, prod_range_succ]
      have hev : ¬ Odd (2 * M) := Nat.not_odd_iff_even.2 ⟨M, by omega⟩
      have hodd : Odd (2 * M + 1) := ⟨M, by omega⟩
      have hfac1 : (if 2 * M = 0 then (1 : PS K) else if Odd (2 * M) then 1 - X ^ (2 * M) else 1) = 1 := by
        split_ifs <;> tauto
      rw [hfac1, mul_one, if_neg (by omega), if_pos hodd]
      congr 1
      ext t
      rw [evalZPS_coeff, map_sub, coeff_one, coeff_X_pow]
      rw [evalZCoeff_eq_sum (1 : Kˣ) 1 _ (t : ℤ) {0, 1}]
      . rw [sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
        simp only [zpow_zero, zpow_one, val_one, mul_one, powQ_coeff, sub_coeff]
        have ht0 : (if ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 * 0 then
            (1 : TS K).coeff 0 (((t : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ)) -
              (monomial 1 (M : ℤ) (1 : K)).coeff 0 (((t : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ)) else 0) =
            if t = 0 then 1 else 0 := by
          by_cases h : t = 0
          . subst h
            simp only [mul_zero, sub_zero, ↓reduceIte]
            change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) -
              (if (0 : ℤ) = 1 /\ (0 : ℤ) = (M : ℤ) then (1 : K) else 0) = 1
            simp
          . rw [if_neg h]
            split_ifs with hd
            . rcases hd with ⟨b, hb⟩
              have hb0 : b ≠ 0 := by intro hb'; subst hb'; omega
              rw [hb, mul_ediv_cancel_left b (by norm_num)]
              change (if (0 : ℤ) = 0 /\ b = 0 then (1 : K) else 0) - (if (0 : ℤ) = 1 /\ b = (M : ℤ) then (1 : K) else 0) = 0
              simp [hb0]
            . rfl
        have ht1 : (if ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 then
            (1 : TS K).coeff 1 (((t : ℤ) - 1) / ((2 : ℕ) : ℤ)) -
              (monomial 1 (M : ℤ) (1 : K)).coeff 1 (((t : ℤ) - 1) / ((2 : ℕ) : ℤ)) else 0) =
            -(if t = 2 * M + 1 then (1 : K) else 0) := by
          by_cases h : t = 2 * M + 1
          . subst h
            have hd : ((2 : ℕ) : ℤ) ∣ (((2 * M + 1 : ℕ) : ℤ) - 1) :=
              ⟨(M : ℤ), by push_cast; ring⟩
            rw [if_pos hd, if_pos rfl]
            have hdiv : (((2 * M + 1 : ℕ) : ℤ) - 1) / ((2 : ℕ) : ℤ) = (M : ℤ) := by
              have : (((2 * M + 1 : ℕ) : ℤ) - 1) = ((2 : ℕ) : ℤ) * (M : ℤ) := by push_cast; ring
              rw [this, mul_ediv_cancel_left _ (by norm_num)]
            rw [hdiv]
            change (if (1 : ℤ) = 0 /\ (M : ℤ) = 0 then (1 : K) else 0) -
              (if (1 : ℤ) = 1 /\ (M : ℤ) = (M : ℤ) then (1 : K) else 0) = -1
            simp
          . rw [if_neg h, neg_zero]
            split_ifs with hd
            . rcases hd with ⟨b, hb⟩
              have hbM : b ≠ (M : ℤ) := by intro hb'; subst hb'; push_cast at hb; omega
              rw [hb, mul_ediv_cancel_left b (by norm_num)]
              change (if (1 : ℤ) = 0 /\ b = 0 then (1 : K) else 0) -
                (if (1 : ℤ) = 1 /\ b = (M : ℤ) then (1 : K) else 0) = 0
              simp [hbM]
            . rfl
        rw [ht0, ht1]; ring
      . intro m hm
        rw [powQ_coeff] at hm
        have hd : ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
        rw [if_pos hd, sub_coeff] at hm
        by_contra hnot
        have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
        have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
        exact hm (by change (if m = 0 /\ _ then (1 : K) else 0) - (if m = 1 /\ _ then (1 : K) else 0) = 0; simp [hm0, hm1])
  rw [<- hfin (n + 1), evalZPS_coeff]
  let S : Finset ℤ := Icc (0 : ℤ) (n : ℤ)
  rw [evalZCoeff_eq_sum (1 : Kˣ) 1 _ (n : ℤ) S, evalZCoeff_eq_sum (1 : Kˣ) 1 _ (n : ℤ) S]
  . refine sum_congr rfl fun m hm => ?_
    have hm' := mem_Icc.1 hm
    rw [powQ_coeff, powQ_coeff]
    split_ifs with hd
    . congr 1
      exact qpochZPos_coeff_eq (1 : K) (by omega)
    . rfl
  . intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) (n + 1) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        . simp [h]
        . have : 1 ≤ m := by omega
          nlinarith
      omega
    exact mem_Icc.2 ⟨h1, by omega⟩
  . intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        . simp [h]
        . have : 1 ≤ m := by omega
          nlinarith
      omega
    exact mem_Icc.2 ⟨h1, by omega⟩
lemma evalZPS_powQ2_qpochZNeg :
    evalZPS (1 : Kˣ) 1 (powQ 2 (by norm_num) (qpochZNeg (1 : K))) = oddEulerProd (K := K) := by
  rw [<- evalZPS_powQ2_qpochZPos]
  ext n
  rw [evalZPS_coeff, evalZPS_coeff]
  let S1 : Finset ℤ := Icc (-(n : ℤ)) 0
  let S2 : Finset ℤ := Icc 0 (n : ℤ)
  rw [evalZCoeff_eq_sum (1 : Kˣ) 1 _ (n : ℤ) S1, evalZCoeff_eq_sum (1 : Kˣ) 1 _ (n : ℤ) S2]
  . refine sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
    . intro m hm; have := mem_Icc.1 hm; exact mem_Icc.2 ⟨by omega, by omega⟩
    . intro _ _ _ _ h; omega
    . intro m hm; have := mem_Icc.1 hm; exact ⟨-m, mem_Icc.2 ⟨by omega, by omega⟩, by ring⟩
    . intro m _
      simp only [one_zpow, val_one, mul_one, powQ_coeff, qpochZNeg, flipZ_coeff, shiftZ_coeff]
      have hiff : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m ↔ ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * -m := by
        constructor
        . rintro ⟨b, hb⟩; exact ⟨b + m, by push_cast at hb ⊢; linarith⟩
        . rintro ⟨b, hb⟩; exact ⟨b - m, by push_cast at hb ⊢; linarith⟩
      by_cases hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m
      . rw [if_pos hd, if_pos (hiff.1 hd)]
        congr 1
        rcases hd with ⟨b, hb⟩
        have hb' : (n : ℤ) - 1 * -m = ((2 : ℕ) : ℤ) * (b + m) := by push_cast at hb ⊢; linarith
        rw [hb, hb', mul_ediv_cancel_left b (by norm_num), mul_ediv_cancel_left (b + m) (by norm_num)]
        ring
      . rw [if_neg hd, if_neg (fun h => hd (hiff.2 h))]
  . intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        . simp [h]
        . have : 1 ≤ m := by omega
          nlinarith
      omega
    exact mem_Icc.2 ⟨h1, by omega⟩
  . intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := qpochZNeg_support (1 : K) hm
    have h0 : 0 ≤ (-m) * (-m + 1) / 2 := by
      have : 0 ≤ (-m) * (-m + 1) := by nlinarith
      omega
    rcases hd with ⟨b, hb⟩
    rw [hb, mul_ediv_cancel_left b (by norm_num)] at h3
    have hge : -m ≤ (-m) * (-m + 1) / 2 := by
      have : 2 * (-m) ≤ (-m) * (-m + 1) := by
        by_cases hm0 : m = 0
        . simp [hm0]
        . have : 1 ≤ -m := by omega
          nlinarith
      omega
    push_cast at hb
    exact mem_Icc.2 ⟨by omega, h1⟩
theorem jacobi_triple_product_int :
    embedPS (eulerProd (K := ℤ)) * JProd (1 : ℤˣ) = jTheta (K := ℤ) := by
  let a : PS ℤ := pM fun n => (JProd (1 : ℤˣ)).coeff 0 (n : ℤ)
  have hJ : JProd (1 : ℤˣ) = embedPS a * jTheta := JProd_eq_embedPS_mul_jTheta
  have h1 : psPow 2 a = a * a * theta4 := by
    have hmul : JProd (1 : ℤˣ) * scaleZ (-1 : ℤˣ) (JProd (1 : ℤˣ)) =
        powBoth 2 (by norm_num) (JProd (1 : ℤˣ)) := JProd_mul_neg
    rw [hJ, scaleZ_mul, powBoth_mul] at hmul
    have hsc_a : scaleZ (-1 : ℤˣ) (embedPS a) = embedPS a := by
      classical
      apply eq_iff; intro m n
      simp only [scaleZ_coeff, embedPS_coeff]
      by_cases h : m = 0 /\ 0 ≤ n
      . rcases h with ⟨rfl, hn⟩; simp [hn]
      . simp [h]
    have hpow_a : powBoth 2 (by norm_num) (embedPS a) = embedPS (psPow 2 a) := by
      classical
      apply eq_iff; intro m n
      rw [powBoth_coeff]
      by_cases h : m = 0 /\ 0 ≤ n
      . rcases h with ⟨rfl, hn⟩
        lift n to ℕ using hn
        have hrhs : (embedPS (psPow 2 a)).coeff 0 (n : ℤ) =
            if 2 ∣ n then pK (n / 2) a else 0 := by
          rw [embedPS_coeff, if_pos ⟨rfl, natCast_nonneg n⟩, toNat_natCast, psPow_coeff]
        rw [hrhs]
        have hiff : ((2 : ℕ) : ℤ) ∣ (n : ℤ) ↔ 2 ∣ n := Int.ofNat_dvd
        by_cases hd : 2 ∣ n
        . rcases hd with ⟨k, rfl⟩
          rw [if_pos ⟨dvd_zero _, hiff.2 ⟨k, rfl⟩⟩, if_pos ⟨k, rfl⟩,
            Nat.mul_div_cancel_left k (by norm_num), embedPS_coeff]
          have hdiv : (((2 * k : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) = (k : ℤ) := by
            push_cast; exact mul_ediv_cancel_left (k : ℤ) (by norm_num)
          rw [Int.zero_ediv, hdiv, if_pos ⟨rfl, natCast_nonneg k⟩, toNat_natCast]
        . rw [if_neg (fun h => hd (hiff.1 h.2)), if_neg hd]
      . rw [embedPS_coeff (psPow 2 a), if_neg h]
        by_cases hd : ((2 : ℕ) : ℤ) ∣ m /\ ((2 : ℕ) : ℤ) ∣ n
        . rw [if_pos hd, embedPS_coeff]
          rcases hd with ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩
          rw [mul_ediv_cancel_left m' (by norm_num), mul_ediv_cancel_left n' (by norm_num)]
          have h' : ¬ (m' = 0 /\ 0 ≤ n') := by
            rintro ⟨rfl, hn'⟩; apply h; exact ⟨by simp, by push_cast; omega⟩
          rw [if_neg h']
        . rw [if_neg hd]
    rw [hsc_a, hpow_a] at hmul
    have hL : embedPS a * jTheta * (embedPS a * scaleZ (-1 : ℤˣ) jTheta) =
        embedPS (a * a * theta4) * powBoth 2 (by norm_num) jTheta := by
      calc embedPS a * jTheta * (embedPS a * scaleZ (-1 : ℤˣ) jTheta)
          = (embedPS a * embedPS a) * (jTheta * scaleZ (-1 : ℤˣ) jTheta) := by ring
        _ = embedPS (a * a) * (embedPS theta4 * powBoth 2 (by norm_num) jTheta) := by
            rw [<- embedPS_mul, jTheta_mul_neg]
        _ = embedPS (a * a * theta4) * powBoth 2 (by norm_num) jTheta := by
            rw [<- mul_assoc, <- embedPS_mul]
    rw [hL] at hmul
    ext n
    have heq := congrArg (fun g : TS ℤ => g.coeff 0 (n : ℤ)) hmul
    have h0 : ∀ f : PS ℤ, (embedPS f * powBoth 2 (by norm_num) jTheta).coeff 0 (n : ℤ) =
        pK n f := by
      intro f
      classical
      change (mul (embedPS f) (powBoth 2 (by norm_num) jTheta)).coeff 0 (n : ℤ) = _
      rw [mul_coeff_eq_sum _ _ 0 (n : ℤ) {(0, (n : ℤ))}]
      . simp [embedPS_coeff, powBoth_coeff, jTheta]
      . intro p hf hg
        have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [powBoth_coeff, hp1.1, sub_zero] at hg
        have hd : ((2 : ℕ) : ℤ) ∣ (0 : ℤ) /\ ((2 : ℕ) : ℤ) ∣ (n : ℤ) - p.2 := by
          by_contra h; exact hg (if_neg h)
        rw [if_pos hd] at hg
        have hj : ((n : ℤ) - p.2) / ((2 : ℕ) : ℤ) = 0 := by
          by_contra h
          exact hg (by
            change (if ((n : ℤ) - p.2) / ((2 : ℕ) : ℤ) = (0 / ((2 : ℕ) : ℤ)) * ((0 / ((2 : ℕ) : ℤ)) - 1) / 2
              then (if Even (0 / ((2 : ℕ) : ℤ)) then (1 : ℤ) else -1) else 0) = 0
            simp only [Int.zero_ediv, zero_mul, if_neg h])
        rcases hd.2 with ⟨b, hb⟩
        rw [hb, mul_ediv_cancel_left b (by norm_num)] at hj
        subst hj
        exact mem_singleton.2 (Prod.ext hp1.1 (by omega))
    rw [h0, h0] at heq
    exact heq.symm
  have h2 : psPow 2 a * theta4 = oddEulerProd * oddEulerProd := by
    have hpow := congrArg (powQ 2 (by norm_num)) hJ
    rw [powQ_mul, JProd, powQ_mul] at hpow
    simp only [val_one, inv_one] at hpow
    have hmin_pos : 0 ≤ (powQ 2 (by norm_num) (qpochZPos (1 : ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      . rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((mtf _).1 hp).2
        rw [powQ_coeff] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        obtain ⟨ha, hb⟩ := qpochZPos_support (1 : ℤ) hne
        rcases hd with ⟨b, hb2⟩
        rw [hb2, mul_ediv_cancel_left b (by norm_num)] at hb
        have h0 : 0 ≤ p.1 * (p.1 - 1) / 2 := by
          have : 0 ≤ p.1 * (p.1 - 1) := by
            by_cases h : p.1 = 0
            . simp [h]
            . have : 1 ≤ p.1 := by omega
              nlinarith
          omega
        push_cast at hb2; omega
      . exact le_refl 0
    have hmin_neg : 0 ≤ (powQ 2 (by norm_num) (qpochZNeg (1 : ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      . rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((mtf _).1 hp).2
        rw [powQ_coeff] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        obtain ⟨ha, hb⟩ := qpochZNeg_support (1 : ℤ) hne
        rcases hd with ⟨b, hb2⟩
        rw [hb2, mul_ediv_cancel_left b (by norm_num)] at hb
        have hge : -p.1 ≤ (-p.1) * (-p.1 + 1) / 2 := by
          have : 2 * (-p.1) ≤ (-p.1) * (-p.1 + 1) := by
            by_cases h : p.1 = 0
            . simp [h]
            . have : 1 ≤ -p.1 := by omega
              nlinarith
          omega
        push_cast at hb2; omega
      . exact le_refl 0
    have hmin_a : 0 ≤ (powQ 2 (by norm_num) (embedPS a)).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      . rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((mtf _).1 hp).2
        rw [powQ_coeff] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        have hp1 : p.1 = 0 /\ 0 ≤ p.2 / ((2 : ℕ) : ℤ) := by
          by_contra h; exact hne (by rw [embedPS_coeff, if_neg h])
        rcases hd with ⟨b, hb2⟩
        rw [hb2, mul_ediv_cancel_left b (by norm_num)] at hp1
        rw [hp1.1, hb2]; push_cast; omega
      . exact le_refl 0
    have hmin_j : 0 ≤ (powQ 2 (by norm_num) (jTheta (K := ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      . rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((mtf _).1 hp).2
        rw [powQ_coeff] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        have hj : p.2 / ((2 : ℕ) : ℤ) = p.1 * (p.1 - 1) / 2 := by
          by_contra h
          exact hne (by
            change (if p.2 / ((2 : ℕ) : ℤ) = p.1 * (p.1 - 1) / 2 then (if Even p.1 then (1 : ℤ) else -1) else 0) = 0
            rw [if_neg h])
        rcases hd with ⟨b, hb2⟩
        rw [hb2, mul_ediv_cancel_left b (by norm_num)] at hj
        have h2' : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
          rcases tri_even_dvd p.1 with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
        have hsq : 0 ≤ p.1 * p.1 := mul_self_nonneg p.1
        push_cast at hb2; linarith
      . exact le_refl 0
    have heval := congrArg (evalZPS (1 : ℤˣ) 1) hpow
    rw [evalZPS_mul (1 : ℤˣ) 1 hmin_pos hmin_neg, evalZPS_mul (1 : ℤˣ) 1 hmin_a hmin_j] at heval
    rw [evalZPS_powQ2_qpochZPos, evalZPS_powQ2_qpochZNeg, theta4_eq_evalZPS_powQ2_jTheta] at heval
    have hea : evalZPS (1 : ℤˣ) 1 (powQ 2 (by norm_num) (embedPS a)) = psPow 2 a := by
      ext n
      rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) 1 _ (n : ℤ) {0}]
      . rw [sum_singleton, zpow_zero, val_one, mul_one, powQ_coeff, psPow_coeff]
        have hiff : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * 0 ↔ 2 ∣ n := by
          rw [mul_zero, sub_zero]; exact Int.ofNat_dvd
        by_cases hd : 2 ∣ n
        . rcases hd with ⟨k, rfl⟩
          rw [if_pos (hiff.2 ⟨k, rfl⟩), if_pos ⟨k, rfl⟩, Nat.mul_div_cancel_left k (by norm_num)]
          have hdiv : (((2 * k : ℕ) : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ) = (k : ℤ) := by
            rw [mul_zero, sub_zero]; push_cast; exact mul_ediv_cancel_left _ (by norm_num)
          rw [hdiv]; simp [embedPS_coeff]
        . rw [if_neg (fun h => hd (hiff.1 h)), if_neg hd]
      . intro m hm
        rw [powQ_coeff] at hm
        have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
        rw [if_pos hd] at hm
        rw [mem_singleton]
        by_contra hne; exact hm (by rw [embedPS_coeff, if_neg (fun h => hne h.1)])
    rw [hea] at heval
    exact heval.symm
  have hu_sq : (a * eulerProd) * (a * eulerProd) =
      psPow 2 (a * eulerProd) * psPow 2 (a * eulerProd) := by
    rw [psPow_mul (by norm_num : 0 < 2)]
    calc (a * eulerProd) * (a * eulerProd)
        = (a * a) * (eulerProd * eulerProd) := by ring
      _ = (a * a) * ((oddEulerProd * psPow 2 eulerProd) * (oddEulerProd * psPow 2 eulerProd)) := by
          rw [oddEulerProd_mul_psPow2_eulerProd]
      _ = (a * a) * (oddEulerProd * oddEulerProd) * (psPow 2 eulerProd * psPow 2 eulerProd) := by ring
      _ = (a * a) * (psPow 2 a * theta4) * (psPow 2 eulerProd * psPow 2 eulerProd) := by rw [<- h2]
      _ = (a * a * theta4) * psPow 2 a * (psPow 2 eulerProd * psPow 2 eulerProd) := by ring
      _ = (psPow 2 a * psPow 2 a) * (psPow 2 eulerProd * psPow 2 eulerProd) := by rw [<- h1]
      _ = psPow 2 a * psPow 2 eulerProd * (psPow 2 a * psPow 2 eulerProd) := by ring
  have hu0 : constantCoeff (a * eulerProd) = 1 := by
    rw [map_mul, eulerProd_constantCoeff, mul_one, <- coeff_zero_eq_constantCoeff]
    dsimp [a]; rw [coeff_mk]; exact JProd_coeff_zero_zero
  have hu : a * eulerProd = 1 := eq_one_of_sq_eq_psPow2_sq hu0 hu_sq
  calc embedPS eulerProd * JProd (1 : ℤˣ)
      = embedPS eulerProd * (embedPS a * jTheta) := by rw [hJ]
    _ = (embedPS (a * eulerProd)) * jTheta := by rw [<- mul_assoc, <- embedPS_mul, mul_comm a eulerProd]
    _ = embedPS 1 * jTheta := by rw [hu]
    _ = jTheta := by rw [show embedPS (1 : PS ℤ) = 1 from map_one embedPSHom, one_mul]
theorem jacobi_triple_product (c : Kˣ) :
    embedPS (eulerProd (K := K)) * JProd c = scaleZ c (jTheta (K := K)) := by
  have h1 : embedPS (eulerProd (K := K)) * JProd (1 : Kˣ) = jTheta (K := K) := by
    let φ : ℤ →+* K := Int.castRingHom K
    have hmap := congrArg (mapThetaHom φ) jacobi_triple_product_int
    rw [map_mul] at hmap
    have heul : mapTheta φ (embedPS (eulerProd (K := ℤ))) = embedPS (eulerProd (K := K)) := by
      classical
      apply eq_iff; intro m n
      simp only [mapTheta_coeff, embedPS_coeff]
      split_ifs with h
      . have hfin : ∀ N : ℕ, (pF φ) (∏ k ∈ range N,
            if k = 0 then (1 : PS ℤ) else 1 - X ^ k) =
            ∏ k ∈ range N, if k = 0 then (1 : PS K) else 1 - X ^ k := by
          intro N; rw [map_prod]
          refine prod_congr rfl fun k _ => by split_ifs <;> simp
        rw [eulerProd, eulerProd, infProdPS_coeff_eq (eulerProd_cond (K := ℤ)) (lt_succ_self _),
          infProdPS_coeff_eq (eulerProd_cond (K := K)) (lt_succ_self _),
          <- coeff_map, hfin]
      . simp
    have hqp : mapTheta φ (qpochZPos (1 : ℤ)) = qpochZPos (1 : K) := by
      apply eq_iff; intro m n
      let N : ℕ := (max 0 n).toNat + 2
      have hlt : n < (N : ℤ) := by dsimp [N]; omega
      rw [mapTheta_coeff, qpochZPos_coeff_eq (1 : ℤ) hlt, qpochZPos_coeff_eq (1 : K) hlt]
      have hfin : mapThetaHom φ (qpochZPosFin (1 : ℤ) N) = qpochZPosFin (1 : K) N := by
        rw [qpochZPosFin, qpochZPosFin, map_prod]
        refine prod_congr rfl fun k _ => ?_
        rw [map_sub, map_one]
        congr 1; classical apply eq_iff; intro a b; simp [mapThetaHom, mapTheta_coeff, monomial]
      exact congrArg (fun g : TS K => g.coeff m n) hfin
    have hqn : mapTheta φ (qpochZNeg (1 : ℤ)) = qpochZNeg (1 : K) := by
      unfold qpochZNeg
      have : ∀ f : TS ℤ, mapTheta φ (flipZ (shiftZ 1 f)) = flipZ (shiftZ 1 (mapTheta φ f)) :=
        fun _ => eq_iff fun _ _ => rfl
      rw [this, hqp]
    have hJ : mapTheta φ (JProd (1 : ℤˣ)) = JProd (1 : Kˣ) := by
      change mapThetaHom φ (qpochZPos (1 : ℤ) * qpochZNeg (1 : ℤ)) = qpochZPos (1 : K) * qpochZNeg (1 : K)
      rw [map_mul]; exact congrArg₂ (· * ·) hqp hqn
    have hj : mapTheta φ (jTheta (K := ℤ)) = jTheta (K := K) := by
      classical apply eq_iff; intro m n
      simp only [mapTheta_coeff, jTheta]; split_ifs <;> simp
    change mapTheta φ (embedPS eulerProd) * mapTheta φ (JProd 1) = mapTheta φ jTheta at hmap
    rwa [heul, hJ, hj] at hmap
  have hsc := congrArg (scaleZHom c) h1
  rw [map_mul] at hsc
  have hsc_e : scaleZ c (embedPS (eulerProd (K := K))) = embedPS (eulerProd (K := K)) := by
    classical apply eq_iff; intro m n
    simp only [scaleZ_coeff, embedPS_coeff]
    by_cases h : m = 0 /\ 0 ≤ n
    . rcases h with ⟨rfl, hn⟩; simp [hn]
    . simp [h]
  have hsc_p : scaleZ c (qpochZPos (1 : K)) = qpochZPos (c : K) := by
    apply eq_iff; intro m n
    let N : ℕ := (max 0 n).toNat + 2
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    simp only [scaleZ_coeff]
    rw [qpochZPos_coeff_eq (1 : K) hlt, qpochZPos_coeff_eq (c : K) hlt]
    have hfin : scaleZHom c (qpochZPosFin (1 : K) N) = qpochZPosFin (c : K) N := by
      rw [qpochZPosFin, qpochZPosFin, map_prod]
      refine prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]; change 1 - scaleZ c (monomial 1 (k : ℤ) 1) = _; rw [scaleZ_monomial]; simp
    exact congrArg (fun g : TS K => g.coeff m n) hfin
  have hsc_n : scaleZ c (qpochZNeg (1 : K)) = qpochZNeg ((c⁻¹ : Kˣ) : K) := by
    unfold qpochZNeg
    have hcomm : scaleZ c (flipZ (shiftZ 1 (qpochZPos (1 : K)))) =
        flipZ (shiftZ 1 (scaleZ c⁻¹ (qpochZPos (1 : K)))) := by
      apply eq_iff; intro m n
      simp only [scaleZ_coeff, flipZ_coeff, shiftZ_coeff, inv_zpow, zpow_neg, inv_inv]
    rw [hcomm]
    have hfin_inv : scaleZ c⁻¹ (qpochZPos (1 : K)) = qpochZPos ((c⁻¹ : Kˣ) : K) := by
      apply eq_iff; intro m n
      let N : ℕ := (max 0 n).toNat + 2
      have hlt : n < (N : ℤ) := by dsimp [N]; omega
      simp only [scaleZ_coeff]
      rw [qpochZPos_coeff_eq (1 : K) hlt, qpochZPos_coeff_eq ((c⁻¹ : Kˣ) : K) hlt]
      have hfin : scaleZHom c⁻¹ (qpochZPosFin (1 : K) N) = qpochZPosFin ((c⁻¹ : Kˣ) : K) N := by
        rw [qpochZPosFin, qpochZPosFin, map_prod]
        refine prod_congr rfl fun k _ => ?_
        rw [map_sub, map_one]; change 1 - scaleZ c⁻¹ (monomial 1 (k : ℤ) 1) = _; rw [scaleZ_monomial]; simp
      exact congrArg (fun g : TS K => g.coeff m n) hfin
    rw [hfin_inv]
  have hsc_J : scaleZ c (JProd (1 : Kˣ)) = JProd c := by
    rw [JProd, JProd, scaleZ_mul, val_one, inv_one, val_one, hsc_p, hsc_n]
  change scaleZ c (embedPS eulerProd) * scaleZ c (JProd 1) = scaleZ c jTheta at hsc
  rwa [hsc_e, hsc_J] at hsc

open ThetaSeries
variable {K : Type*} [CommRing K]
def deltaZ (f : TS K) : TS K where
  coeff := fun m n => (m : K) * f.coeff m n
  finite_below := fun r N =>
    (f.finite_below r N).subset fun ⟨m, n⟩ ⟨hle, hne⟩ =>
      ⟨hle, fun h => hne (by simp [h])⟩
def deltaQ (f : TS K) : TS K where
  coeff := fun m n => (n : K) * f.coeff m n
  finite_below := fun r N =>
    (f.finite_below r N).subset fun ⟨m, n⟩ ⟨hle, hne⟩ =>
      ⟨hle, fun h => hne (by simp [h])⟩
lemma deltaZ_coeff (f : TS K) (m n : ℤ) :
    (deltaZ f).coeff m n = (m : K) * f.coeff m n := rfl
lemma deltaQ_coeff (f : TS K) (m n : ℤ) :
    (deltaQ f).coeff m n = (n : K) * f.coeff m n := rfl
lemma deltaZ_add (f g : TS K) : deltaZ (f + g) = deltaZ f + deltaZ g := by
  apply eq_iff; intro m n; simp only [deltaZ_coeff, add_coeff]; ring
lemma deltaZ_sub (f g : TS K) : deltaZ (f - g) = deltaZ f - deltaZ g := by
  apply eq_iff; intro m n; simp only [deltaZ_coeff, sub_coeff]; ring
lemma deltaZ_monomial (a b : ℤ) (c : K) :
    deltaZ (monomial a b c) = monomial a b ((a : K) * c) := by
  classical
  apply eq_iff; intro m n
  simp only [deltaZ_coeff, monomial]
  split_ifs with h
  . rcases h with ⟨rfl, rfl⟩; rfl
  . simp
lemma deltaZ_mul (f g : TS K) : deltaZ (f * g) = deltaZ f * g + f * deltaZ g := by
  classical
  apply eq_iff; intro m n
  let S := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  have hmem : ∀ (u v : TS K),
      (∀ a b, u.coeff a b ≠ 0 -> f.coeff a b ≠ 0) ->
      (∀ a b, v.coeff a b ≠ 0 -> g.coeff a b ≠ 0) ->
      ∀ p : ℤ × ℤ, u.coeff p.1 p.2 ≠ 0 -> v.coeff (m - p.1) (n - p.2) ≠ 0 -> p ∈ S := by
    intro u v hu hv p hp hq
    have hbg := g.minSlope_le 0 (hv _ _ hq); simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hu _ _ hp⟩
  have h1 := mul_coeff_eq_sum f g m n S (hmem f g (fun _ _ h => h) (fun _ _ h => h))
  have h2 := mul_coeff_eq_sum (deltaZ f) g m n S
    (hmem (deltaZ f) g (fun _ _ h h0 => h (by simp [deltaZ_coeff, h0])) (fun _ _ h => h))
  have h3 := mul_coeff_eq_sum f (deltaZ g) m n S
    (hmem f (deltaZ g) (fun _ _ h => h) (fun _ _ h h0 => h (by simp [deltaZ_coeff, h0])))
  change (m : K) * (mul f g).coeff m n = (mul (deltaZ f) g).coeff m n + (mul f (deltaZ g)).coeff m n
  rw [h1, h2, h3, mul_sum, <- sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [deltaZ_coeff, cast_sub]
  ring
lemma deltaZ_embedPS (a : PS K) : deltaZ (embedPS a) = 0 := by
  classical
  apply eq_iff; intro m n
  simp only [deltaZ_coeff, embedPS_coeff]
  change (m : K) * (if m = 0 /\ 0 ≤ n then pK n.toNat a else 0) = 0
  split_ifs with h
  . simp [h.1]
  . simp
theorem jTheta_heat :
    (2 : TS K) * deltaQ (jTheta (K := K)) =
      deltaZ (deltaZ (jTheta (K := K))) - deltaZ (jTheta (K := K)) := by
  classical
  apply eq_iff; intro m n
  have htwo : ((2 : TS K) * deltaQ (jTheta (K := K))).coeff m n =
      (2 : K) * ((n : K) * (jTheta (K := K)).coeff m n) := by
    rw [two_mul, add_coeff, deltaQ_coeff]; ring
  rw [htwo, sub_coeff, deltaZ_coeff, deltaZ_coeff]
  by_cases h : n = m * (m - 1) / 2
  . have h2 : 2 * n = m * (m - 1) := by
      rcases tri_even_dvd m with ⟨t, ht⟩
      rw [h, ht, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    have h2K : (2 : K) * (n : K) = (m : K) * ((m : K) - 1) := by
      have h' := congrArg (Int.cast (R := K)) h2
      push_cast at h'
      exact h'
    calc (2 : K) * ((n : K) * (jTheta (K := K)).coeff m n)
        = ((2 : K) * (n : K)) * (jTheta (K := K)).coeff m n := by ring
      _ = ((m : K) * ((m : K) - 1)) * (jTheta (K := K)).coeff m n := by rw [h2K]
      _ = _ := by ring
  . have h0 : (jTheta (K := K)).coeff m n = 0 := by
      change (if n = m * (m - 1) / 2 then _ else 0) = 0; rw [if_neg h]
    rw [h0]; ring
noncomputable def deltaPS (f : PS K) : PS K :=
  pM fun n => (n : K) * pK n f
lemma deltaPS_coeff (f : PS K) (n : ℕ) :
    pK n (deltaPS f) = (n : K) * pK n f := by
  unfold deltaPS; exact coeff_mk n _
lemma deltaPS_sub (f g : PS K) : deltaPS (f - g) = deltaPS f - deltaPS g := by
  ext n; simp [deltaPS_coeff, mul_sub]
lemma deltaPS_neg (f : PS K) : deltaPS (-f) = -deltaPS f := by
  ext n; simp [deltaPS_coeff]
lemma deltaPS_mul (f g : PS K) : deltaPS (f * g) = deltaPS f * g + f * deltaPS g := by
  ext n
  rw [deltaPS_coeff, map_add, ps_coeff_mul, ps_coeff_mul, ps_coeff_mul, mul_sum,
    <- sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have hcast : (n : K) = (k : K) + ((n - k : ℕ) : K) := by
    rw [<- Nat.cast_add, Nat.add_sub_of_le hkn]
  rw [deltaPS_coeff, deltaPS_coeff, hcast]; ring
lemma deltaPS_one : deltaPS (1 : PS K) = 0 := by
  ext n; rw [deltaPS_coeff, coeff_one]; split_ifs with h <;> simp [h]
lemma deltaPS_X_pow (k : ℕ) :
    deltaPS ((X : PS K) ^ k) = pC (k : K) * X ^ k := by
  ext n
  rw [deltaPS_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  . subst h; simp
  . simp
lemma deltaPS_pow (f : PS K) (k : ℕ) :
    deltaPS (f ^ k) = pC (k : K) * (f ^ (k - 1) * deltaPS f) := by
  induction k with
  | zero => simp [deltaPS_one]
  | succ k ih =>
    rw [pow_succ, deltaPS_mul, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      rw [pow_succ]
      ring
variable {K : Type*} [CommRing K]
lemma shiftZ_zero (f : TS K) : shiftZ 0 f = f := by
  apply eq_iff; intro m n; simp [shiftZ_coeff]
lemma shiftZ_one (k : ℤ) : shiftZ k (1 : TS K) = 1 :=
  map_one (shiftZHom k)
noncomputable def JDiv0 (c : Kˣ) : TS K :=
  shiftZ 1 (qpochZPos (c : K)) * qpochZNeg ((c⁻¹ : Kˣ) : K)
lemma one_sub_mul_JDiv0 (c : Kˣ) :
    (1 - monomial 1 0 (c : K)) * JDiv0 c = JProd c := by
  rw [JDiv0, JProd, <- mul_assoc, qpochZPos_shift]
lemma JDiv0_support (c : Kˣ) {m n : ℤ} (h : (JDiv0 c).coeff m n ≠ 0) :
    |m| ≤ n /\ (n = 0 -> m = 0) := by
  classical
  change (mul (shiftZ 1 (qpochZPos (c : K))) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (mul_support_finite (shiftZ 1 (qpochZPos (c : K)))
      (qpochZNeg ((c⁻¹ : Kˣ) : K)) m n).toFinset,
      (shiftZ 1 (qpochZPos (c : K))).coeff p.1 p.2 *
        (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (mtf _).1 hp
  rw [shiftZ_coeff] at hf
  obtain ⟨ha1, hb1⟩ := qpochZPos_support (c : K) hf
  obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
  have h1 : p.1 ≤ p.2 := by
    have htri : 0 ≤ p.1 * (p.1 - 1) / 2 := by
      have : 0 ≤ p.1 * (p.1 - 1) := by
        by_cases h0 : p.1 = 0
        . simp [h0]
        . have : 1 ≤ p.1 := by omega
          nlinarith
      omega
    omega
  have h2 : -(m - p.1) ≤ n - p.2 := by
    have htri : -(m - p.1) ≤ (-(m - p.1)) * (-(m - p.1) + 1) / 2 := by
      have : 2 * (-(m - p.1)) ≤ (-(m - p.1)) * (-(m - p.1) + 1) := by
        by_cases h0 : m - p.1 = 0
        . simp [h0]
        . have : 1 ≤ -(m - p.1) := by omega
          nlinarith
      omega
    omega
  refine ⟨?_, ?_⟩
  . have hle1 : m ≤ n := by omega
    have hle2 : -m ≤ n := by omega
    exact abs_le.2 ⟨by omega, hle1⟩
  . intro hn0; subst hn0
    have hp1 : p.1 = 0 := by omega
    have hm : m - p.1 = 0 := by omega
    omega
lemma JDiv0_coeff_zero_zero (c : Kˣ) : (JDiv0 c).coeff 0 0 = 1 := by
  classical
  change (mul (shiftZ 1 (qpochZPos (c : K))) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff 0 0 = 1
  rw [mul_coeff_eq_sum _ _ 0 0 {(0, 0)}]
  . simp only [sum_singleton, sub_zero, shiftZ_coeff, mul_zero]
    have h1 : (qpochZPos (c : K)).coeff 0 0 = 1 := by
      rw [qpochZPos_coeff_eq (c : K) (N := 1) (by norm_num)]
      rw [qpochZPosFin, prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 /\ (0 : ℤ) = 0 then (c : K) else 0) = 1
      simp
    have h2 : (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff 0 0 = 1 := by
      unfold qpochZNeg; rw [flipZ_coeff, shiftZ_coeff]
      simp only [neg_zero, mul_zero, sub_zero]
      rw [qpochZPos_coeff_eq ((c⁻¹ : Kˣ) : K) (N := 1) (by norm_num)]
      rw [qpochZPosFin, prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 /\ (0 : ℤ) = 0 then ((c⁻¹ : Kˣ) : K) else 0) = 1
      simp
    rw [h1, h2, mul_one]
  . intro p hf hg
    rw [shiftZ_coeff] at hf
    obtain ⟨ha1, hb1⟩ := qpochZPos_support (c : K) hf
    obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
    have h1 : p.1 ≤ p.2 := by
      have : 0 ≤ p.1 * (p.1 - 1) := by
        by_cases h0 : p.1 = 0
        . simp [h0]
        . have : 1 ≤ p.1 := by omega
          nlinarith
      omega
    have h2 : p.1 ≤ 0 - p.2 := by
      have : 2 * p.1 ≤ p.1 * (p.1 + 1) := by
        by_cases h0 : p.1 = 0
        . simp [h0]
        . have : 1 ≤ p.1 := by omega
          nlinarith
      have : -(0 - p.1) = p.1 := by ring
      rw [this] at hb2; omega
    have hp1 : p.1 = 0 := by omega
    have hp2 : p.2 = 0 := by omega
    exact mem_singleton.2 (Prod.ext hp1 hp2)
lemma JProd_shift_int (c : Kˣ) (k : ℤ) :
    monomial k (k * (k - 1) / 2) ((if Even k then (1 : K) else -1) * ((c ^ k : Kˣ) : K)) *
      shiftZ k (JProd c) = JProd c := by
  have hstep_pos : ∀ j : ℤ,
      monomial (j + 1) ((j + 1) * j / 2) ((if Even (j + 1) then (1 : K) else -1) * ((c ^ (j + 1) : Kˣ) : K)) *
        shiftZ (j + 1) (JProd c) =
      monomial j (j * (j - 1) / 2) ((if Even j then (1 : K) else -1) * ((c ^ j : Kˣ) : K)) *
        shiftZ j (JProd c) := by
    intro j
    have hsh : shiftZ (j + 1) (JProd c) = shiftZ j (shiftZ 1 (JProd c)) := by
      rw [shiftZ_comp]
    have hbase := congrArg (shiftZ j) (JProd_shift c)
    rw [shiftZ_mul, shiftZ_monomial, shiftZ_neg] at hbase
    have hneg : monomial 1 (0 + j * 1) (-(c : K)) * shiftZ j (shiftZ 1 (JProd c)) = shiftZ j (JProd c) := by
      have h1 : monomial 1 (0 + j * 1) (-(c : K)) = -monomial 1 (0 + j * 1) (c : K) := by
        apply eq_iff; intro a b; simp [monomial]; split_ifs <;> ring
      rw [h1, neg_mul, hbase, neg_neg]
    rw [hsh, <- hneg, <- mul_assoc, monomial_mul_monomial]
    congr 1
    have htri : (j + 1) * j / 2 = j * (j - 1) / 2 + (0 + j * 1) := by
      have := tri_succ j; omega
    have hsign : (if Even (j + 1) then (1 : K) else -1) * ((c ^ (j + 1) : Kˣ) : K) =
        ((if Even j then (1 : K) else -1) * ((c ^ j : Kˣ) : K)) * -(c : K) := by
      rw [zpow_add, zpow_one, val_mul]
      have hev : Even (j + 1) ↔ ¬ Even j := by
        rcases even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
        . constructor
          . rintro ⟨s, hs⟩; omega
          . intro h; exact absurd ⟨t, ht⟩ h
        . constructor
          . intro _ ⟨s, hs⟩; omega
          . intro _; exact ⟨t + 1, by linarith⟩
      by_cases hj : Even j
      . rw [if_pos hj, if_neg (fun h => hev.1 h hj)]; ring
      . rw [if_neg hj, if_pos (hev.2 hj)]; ring
    rw [htri, hsign]
  refine Int.induction_on k ?_ ?_ ?_
  . simp [shiftZ_zero]
    have : monomial 0 0 (1 : K) = 1 := rfl
    rw [this, one_mul]
  . intro n ih
    have h1 := hstep_pos (n : ℤ)
    have : ((n : ℤ) + 1 - 1) = (n : ℤ) := by ring
    rw [this, h1, ih]
  . intro n ih
    have h1 := hstep_pos (-(n : ℤ) - 1)
    have hsub : (-(n : ℤ) - 1) + 1 = -(n : ℤ) := by ring
    have hsub2 : (-(n : ℤ) - 1) - 1 = -(n : ℤ) - 2 := by ring
    rw [hsub] at h1
    have htri : (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2 = (-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2 := rfl
    calc monomial (-(n : ℤ) - 1) ((-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2)
            ((if Even (-(n : ℤ) - 1) then (1 : K) else -1) * ((c ^ (-(n : ℤ) - 1) : Kˣ) : K)) *
          shiftZ (-(n : ℤ) - 1) (JProd c)
        = monomial (-(n : ℤ)) (-(n : ℤ) * (-(n : ℤ) - 1) / 2)
            ((if Even (-(n : ℤ)) then (1 : K) else -1) * ((c ^ (-(n : ℤ)) : Kˣ) : K)) *
          shiftZ (-(n : ℤ)) (JProd c) := h1.symm
      _ = JProd c := ih
noncomputable def JDiv (c : Kˣ) (n : ℤ) : TS K :=
  monomial n (n * (n - 1) / 2) ((if Even n then (1 : K) else -1) * ((c ^ n : Kˣ) : K)) *
    shiftZ n (JDiv0 c)
lemma one_sub_mul_JDiv (c : Kˣ) (n : ℤ) :
    (1 - monomial 1 n (c : K)) * JDiv c n = JProd c := by
  have h1 := congrArg (shiftZ n) (one_sub_mul_JDiv0 c)
  rw [shiftZ_mul, shiftZ_sub, shiftZ_one, shiftZ_monomial] at h1
  have hadd : (0 : ℤ) + n * 1 = n := by ring
  rw [hadd] at h1
  unfold JDiv
  calc (1 - monomial 1 n (c : K)) *
        (monomial n (n * (n - 1) / 2) ((if Even n then (1 : K) else -1) * ((c ^ n : Kˣ) : K)) *
          shiftZ n (JDiv0 c))
      = monomial n (n * (n - 1) / 2) ((if Even n then (1 : K) else -1) * ((c ^ n : Kˣ) : K)) *
        ((1 - monomial 1 n (c : K)) * shiftZ n (JDiv0 c)) := by ring
    _ = monomial n (n * (n - 1) / 2) ((if Even n then (1 : K) else -1) * ((c ^ n : Kˣ) : K)) *
        shiftZ n (JProd c) := by rw [h1]
    _ = JProd c := JProd_shift_int c n
lemma shiftZ_JDiv (c : Kˣ) (n : ℤ) :
    -(monomial 1 0 (c : K) * shiftZ 1 (JDiv c n)) = JDiv c (n + 1) := by
  have h1 := congrArg (shiftZ 1) (one_sub_mul_JDiv c n)
  rw [shiftZ_mul, shiftZ_sub, shiftZ_one, shiftZ_monomial] at h1
  have hadd : n + 1 * 1 = n + 1 := by ring
  rw [hadd] at h1
  have hdiff : (1 - monomial 1 (n + 1) (c : K)) *
      (-(monomial 1 0 (c : K) * shiftZ 1 (JDiv c n)) - JDiv c (n + 1)) = 0 := by
    calc (1 - monomial 1 (n + 1) (c : K)) *
          (-(monomial 1 0 (c : K) * shiftZ 1 (JDiv c n)) - JDiv c (n + 1))
        = -(monomial 1 0 (c : K) * ((1 - monomial 1 (n + 1) (c : K)) * shiftZ 1 (JDiv c n))) -
          (1 - monomial 1 (n + 1) (c : K)) * JDiv c (n + 1) := by ring
      _ = -(monomial 1 0 (c : K) * shiftZ 1 (JProd c)) - JProd c := by rw [h1, one_sub_mul_JDiv]
      _ = -(-JProd c) - JProd c := by rw [JProd_shift]
      _ = 0 := by ring
  exact sub_eq_zero.1 (one_sub_monomial_mul_eq_zero (a := 1) (b := n + 1) (by norm_num) (c : K) hdiff)
noncomputable def divOneSub (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) : TS K where
  coeff := fun m n =>
    let S := (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m)
    ∑ p ∈ S, (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n
  finite_below := fun r N => by
    classical
    have halt : ∀ m n : ℤ,
        (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) =
        -(∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ m < p.1),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) := by
      intro m n
      let F := (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n)
      have htot : ∑ p ∈ F, (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n = 0 := by
        have hF : ∑ p ∈ F, (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n =
            ((c ^ m : Kˣ) : K) * ∑ j ∈ F.image Prod.fst, (((c⁻¹ ^ j : Kˣ) : K)) * f.coeff j n := by
          rw [mul_sum]
          refine sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          . intro p hp; exact mem_image.2 ⟨p, hp, rfl⟩
          . intro p1 hp1 p2 hp2 h1
            have hp1' := (mem_filter.1 hp1).2
            have hp2' := (mem_filter.1 hp2).2
            exact Prod.ext h1 (by rw [hp1', hp2'])
          . intro j hj; rcases mem_image.1 hj with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
          . intro p _
            rw [zpow_sub, <- inv_zpow, val_mul]; ring
        rw [hF]
        have heval : ∑ j ∈ F.image Prod.fst, (((c⁻¹ ^ j : Kˣ) : K)) * f.coeff j n =
            evalZCoeff c⁻¹ 0 f n := by
          symm
          rw [evalZCoeff_eq_sum c⁻¹ 0 f n (F.image Prod.fst)]
          . refine sum_congr rfl fun j _ => by simp [mul_comm]
          . intro j hj
            simp only [zero_mul, sub_zero] at hj
            exact mem_image.2 ⟨(j, n),
              mem_filter.2 ⟨(mtf _).2 ⟨by simp, hj⟩, rfl⟩, rfl⟩
        rw [heval, h0 n, mul_zero]
      have hpart : F.filter (fun p => p.1 ≤ m) ∪ F.filter (fun p => m < p.1) = F := by
        ext p; simp only [Finset.mem_union, mem_filter]
        constructor
        . rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        . intro h; rcases le_or_gt p.1 m with hle | hgt
          . exact Or.inl ⟨h, hle⟩
          . exact Or.inr ⟨h, hgt⟩
      have hdisj : Disjoint (F.filter (fun p => p.1 ≤ m)) (F.filter (fun p => m < p.1)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have := (mem_filter.1 hp1).2; have := (mem_filter.1 hp2).2; omega
      have hsum : ∑ p ∈ F.filter (fun p => p.1 ≤ m), (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n +
          ∑ p ∈ F.filter (fun p => m < p.1), (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n = 0 := by
        rw [<- Finset.sum_union hdisj, hpart, htot]
      have hfilt1 : (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m) =
          F.filter (fun p => p.1 ≤ m) := by ext p; simp [F, and_assoc]
      have hfilt2 : (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ m < p.1) =
          F.filter (fun p => m < p.1) := by ext p; simp [F, and_assoc]
      rw [hfilt1, hfilt2]
      exact eq_neg_of_add_eq_zero_left hsum
    let B_fin := (f.finite_below r N).toFinset
    have hfold_props : ∀ s : Finset (ℤ × ℤ),
        0 ≤ s.fold max 0 (fun p => |p.1| + |p.2|) /\
        ∀ p ∈ s, |p.1| + |p.2| ≤ s.fold max 0 (fun q => |q.1| + |q.2|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨le_refl 0, fun p hp => by simp at hp⟩
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        refine ⟨le_trans ih.1 (le_max_right _ _), fun p hp => ?_⟩
        rcases mem_insert.1 hp with rfl | hps
        . exact le_max_left _ _
        . exact le_trans (ih.2 p hps) (le_max_right _ _)
    let M0 : ℤ := B_fin.fold max 0 (fun p => |p.1| + |p.2|)
    have hM0_nn : 0 ≤ M0 := (hfold_props B_fin).1
    have hM0_le : ∀ p ∈ B_fin, |p.1| + |p.2| ≤ M0 := (hfold_props B_fin).2
    let M : ℤ := M0 + |N| + 2
    have hM_nn : 0 ≤ M := by dsimp [M]; linarith [abs_nonneg N]
    let Sbox : Finset (ℤ × ℤ) :=
      (Icc (-M) M) ×ˢ (Icc (-M - |r| * M) (N + |r| * M))
    refine Sbox.finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hrm_lo : -(|r| * M) ≤ r * m -> n ≤ N + |r| * M := fun h => by linarith
    by_cases hr0 : r = 0
    . subst hr0; simp only [zero_mul, add_zero] at hle
      have hexL : ∃ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      have hne' : (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ m < p.1),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) ≠ 0 := by
        rw [halt m n] at hne; exact neg_ne_zero.1 hne
      have hexR : ∃ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ m < p.1),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n ≠ 0 := by
        by_contra hall; push Not at hall; exact hne' (sum_eq_zero hall)
      rcases hexL with ⟨p1, hp1, h1⟩
      rcases hexR with ⟨p2, hp2, h2⟩
      have hp1m := mem_filter.1 hp1
      have hp2m := mem_filter.1 hp2
      have hf1 : f.coeff p1.1 p1.2 ≠ 0 := by rw [hp1m.2.1]; intro h0; exact h1 (by simp [h0])
      have hf2 : f.coeff p2.1 p2.2 ≠ 0 := by rw [hp2m.2.1]; intro h0; exact h2 (by simp [h0])
      have hB1 : p1 ∈ B_fin := (mtf _).2 ⟨by simp [hp1m.2.1, hle], hf1⟩
      have hB2 : p2 ∈ B_fin := (mtf _).2 ⟨by simp [hp2m.2.1, hle], hf2⟩
      have hb1 := hM0_le p1 hB1
      have hb2 := hM0_le p2 hB2
      have habs_p1 : -M0 ≤ p1.1 := by linarith [neg_abs_le p1.1, abs_nonneg p1.2]
      have habs_p2 : p2.1 ≤ M0 := by linarith [le_abs_self p2.1, abs_nonneg p2.2]
      have habs_n : -M0 ≤ n := by rw [<- hp1m.2.1]; linarith [neg_abs_le p1.2, abs_nonneg p1.1]
      exact mem_coe.2 (mem_product.2
        ⟨mem_Icc.2 ⟨by dsimp [M]; linarith [hp1m.2.2, abs_nonneg N],
            by dsimp [M]; linarith [hp2m.2.2, abs_nonneg N]⟩,
         mem_Icc.2 ⟨by simp; dsimp [M]; linarith [abs_nonneg N], by simp; linarith⟩⟩)
    . by_cases hrp : 0 < r
      . have hexL : ∃ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m),
            (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
        rcases hexL with ⟨p1, hp1, h1⟩
        have hp1m := mem_filter.1 hp1
        have hf1 : f.coeff p1.1 p1.2 ≠ 0 := by rw [hp1m.2.1]; intro h0; exact h1 (by simp [h0])
        have hle1 : p1.2 + r * p1.1 ≤ N := by rw [hp1m.2.1]; nlinarith [hp1m.2.2]
        have hB1 : p1 ∈ B_fin := (mtf _).2 ⟨hle1, hf1⟩
        have hb1 := hM0_le p1 hB1
        have hm_lo : -M ≤ m := by dsimp [M]; linarith [neg_abs_le p1.1, abs_nonneg p1.2, hp1m.2.2, abs_nonneg N]
        have hn_lo : -M0 ≤ n := by rw [<- hp1m.2.1]; linarith [neg_abs_le p1.2, abs_nonneg p1.1]
        have hm_hi : m ≤ M := by
          by_cases hm0 : 0 ≤ m
          . have : m ≤ r * m := by nlinarith
            have : N ≤ |N| := le_abs_self N
            dsimp [M]; linarith
          . linarith
        have hn_hi : n ≤ N + |r| * M := by
          have : -(|r| * M) ≤ r * m := by
            have h1' : |r| = r := abs_of_pos hrp
            rw [h1']; nlinarith
          linarith
        exact mem_coe.2 (mem_product.2
          ⟨mem_Icc.2 ⟨hm_lo, hm_hi⟩,
           mem_Icc.2 ⟨by dsimp [M]; nlinarith [abs_nonneg N, abs_nonneg r], hn_hi⟩⟩)
      . have hrn : r < 0 := lt_of_le_of_ne (not_lt.1 hrp) hr0
        have hne' : (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ m < p.1),
            (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) ≠ 0 := by
          rw [halt m n] at hne; exact neg_ne_zero.1 hne
        have hexR : ∃ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ m < p.1),
            (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n ≠ 0 := by
          by_contra hall; push Not at hall; exact hne' (sum_eq_zero hall)
        rcases hexR with ⟨p2, hp2, h2⟩
        have hp2m := mem_filter.1 hp2
        have hf2 : f.coeff p2.1 p2.2 ≠ 0 := by rw [hp2m.2.1]; intro h0; exact h2 (by simp [h0])
        have hle2 : p2.2 + r * p2.1 ≤ N := by rw [hp2m.2.1]; nlinarith [hp2m.2.2]
        have hB2 : p2 ∈ B_fin := (mtf _).2 ⟨hle2, hf2⟩
        have hb2 := hM0_le p2 hB2
        have hm_hi : m ≤ M := by dsimp [M]; linarith [le_abs_self p2.1, abs_nonneg p2.2, hp2m.2.2, abs_nonneg N]
        have hn_lo : -M0 ≤ n := by rw [<- hp2m.2.1]; linarith [neg_abs_le p2.2, abs_nonneg p2.1]
        have hm_lo : -M ≤ m := by
          by_cases hm0 : m ≤ 0
          . have : -m ≤ r * m := by nlinarith
            have : N ≤ |N| := le_abs_self N
            dsimp [M]; linarith
          . linarith
        have hn_hi : n ≤ N + |r| * M := by
          have : -(|r| * M) ≤ r * m := by
            have h1' : |r| = -r := abs_of_neg hrn
            rw [h1']; nlinarith
          linarith
        exact mem_coe.2 (mem_product.2
          ⟨mem_Icc.2 ⟨hm_lo, hm_hi⟩,
           mem_Icc.2 ⟨by dsimp [M]; nlinarith [abs_nonneg N, abs_nonneg r], hn_hi⟩⟩)
lemma one_sub_mul_divOneSub (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) :
    (1 - monomial 1 0 (c : K)) * divOneSub c f h0 = f := by
  classical
  apply eq_iff; intro m n
  rw [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero]
  change (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m),
      (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) -
    (c : K) * (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m - 1),
      (((c ^ (m - 1 - p.1) : Kˣ) : K)) * f.coeff p.1 n) = f.coeff m n
  let S1 := (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m - 1)
  let S2 := (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n /\ p.1 ≤ m)
  rw [mul_sum]
  have hmul : ∑ p ∈ S1, (c : K) * ((((c ^ (m - 1 - p.1) : Kˣ) : K)) * f.coeff p.1 n) =
      ∑ p ∈ S1, (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n := by
    refine sum_congr rfl fun p _ => ?_
    have hexp : m - p.1 = 1 + (m - 1 - p.1) := by ring
    rw [hexp, zpow_add, zpow_one, val_mul]; ring
  rw [hmul]
  have hsub : S1 ⊆ S2 := fun p hp => by
    have hp' := mem_filter.1 hp
    exact mem_filter.2 ⟨hp'.1, hp'.2.1, by omega⟩
  rw [<- Finset.sum_sdiff hsub, add_sub_cancel_right]
  by_cases hfnz : f.coeff m n = 0
  . rw [hfnz]
    refine sum_eq_zero fun p hp => ?_
    have hp1 := (mem_filter.1 (mem_sdiff.1 hp).1).2
    have hp2 := (mem_sdiff.1 hp).2
    have hpm : p.1 = m := by
      by_contra hne
      apply hp2
      exact mem_filter.2 ⟨(mem_filter.1 (mem_sdiff.1 hp).1).1, hp1.1, by omega⟩
    rw [hpm, hfnz, mul_zero]
  . have hmem : (m, n) ∈ S2 \ S1 := by
      refine mem_sdiff.2 ⟨?_, ?_⟩
      . exact mem_filter.2 ⟨(mtf _).2 ⟨by simp, hfnz⟩, rfl, le_refl m⟩
      . intro h; have := (mem_filter.1 h).2.2; omega
    have hsing : S2 \ S1 = {(m, n)} := by
      ext p; simp only [S1, S2, mem_sdiff, mem_filter, mem_singleton]
      constructor
      . rintro ⟨⟨hpF, hp2, hle⟩, hnot⟩
        have hpm : p.1 = m := by
          by_contra hne; exact hnot ⟨hpF, hp2, by omega⟩
        exact Prod.ext hpm hp2
      . rintro rfl; exact ⟨⟨(mtf _).2 ⟨by simp, hfnz⟩, rfl, le_refl m⟩,
          fun h => by omega⟩
    rw [hsing, sum_singleton, sub_self, zpow_zero, val_one, one_mul]
noncomputable def divJDiv0Nat (c : Kˣ) (h : TS K) : ℕ -> ℤ -> K
  | d, m =>
    h.coeff m (h.minSlope 0 + (d : ℤ)) -
      ∑ j ∈ Icc 1 d,
        ∑ a ∈ Icc (-(j : ℤ)) (j : ℤ),
          (JDiv0 c).coeff a (j : ℤ) *
            if _hj : 1 ≤ j /\ j ≤ d then divJDiv0Nat c h (d - j) (m - a) else 0
termination_by d => d
decreasing_by omega
noncomputable def divJDiv0Raw (c : Kˣ) (h : TS K) (m n : ℤ) : K :=
  if h.minSlope 0 ≤ n then divJDiv0Nat c h (n - h.minSlope 0).toNat m else 0
lemma divJDiv0Nat_eq (c : Kˣ) (h : TS K) (d : ℕ) (m : ℤ) :
    divJDiv0Nat c h d m =
      h.coeff m (h.minSlope 0 + (d : ℤ)) -
        ∑ j ∈ Icc 1 d,
          ∑ a ∈ Icc (-(j : ℤ)) (j : ℤ),
            (JDiv0 c).coeff a (j : ℤ) * divJDiv0Nat c h (d - j) (m - a) := by
  rw [divJDiv0Nat]
  congr 1
  refine sum_congr rfl fun j hj => sum_congr rfl fun a _ => ?_
  have hj' := mem_Icc.1 hj
  rw [dif_pos hj']
lemma divJDiv0Nat_slopes (c : Kˣ) (h : TS K) (d : ℕ) (m : ℤ)
    (hne : divJDiv0Nat c h d m ≠ 0) :
    h.minSlope 1 ≤ (h.minSlope 0 + (d : ℤ)) + m /\
      h.minSlope (-1) ≤ (h.minSlope 0 + (d : ℤ)) - m := by
  induction d using Nat.strongRecOn generalizing m with
  | ind d ih =>
    rw [divJDiv0Nat_eq] at hne
    by_cases hh : h.coeff m (h.minSlope 0 + (d : ℤ)) ≠ 0
    . have h1 := h.minSlope_le 1 hh
      have h2 := h.minSlope_le (-1) hh
      exact ⟨by linarith, by linarith⟩
    . push Not at hh
      rw [hh, zero_sub, neg_ne_zero] at hne
      have hex : ∃ j ∈ Icc 1 d,
          ∑ a ∈ Icc (-(j : ℤ)) (j : ℤ),
            (JDiv0 c).coeff a (j : ℤ) * divJDiv0Nat c h (d - j) (m - a) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨j, hj, hjnz⟩
      have hex2 : ∃ a ∈ Icc (-(j : ℤ)) (j : ℤ),
          (JDiv0 c).coeff a (j : ℤ) * divJDiv0Nat c h (d - j) (m - a) ≠ 0 := by
        by_contra hall; push Not at hall; exact hjnz (sum_eq_zero hall)
      rcases hex2 with ⟨a, ha, hanz⟩
      have hj' := mem_Icc.1 hj
      have ha' := mem_Icc.1 ha
      have hgnz : divJDiv0Nat c h (d - j) (m - a) ≠ 0 := fun h0 => hanz (by simp [h0])
      obtain ⟨ih1, ih2⟩ := ih (d - j) (by omega) (m - a) hgnz
      have hsub : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := Nat.cast_sub hj'.2
      rw [hsub] at ih1 ih2
      exact ⟨by omega, by omega⟩
noncomputable def rawConv (f : TS K) (g : ℤ -> ℤ -> K)
    (Ng : ℤ) (m n : ℤ) : K :=
  ∑ p ∈ (f.finite_below 0 (n - Ng)).toFinset, f.coeff p.1 p.2 * g (m - p.1) (n - p.2)
lemma rawConv_eq_sum (f : TS K) (g : ℤ -> ℤ -> K) (Ng m n : ℤ)
    (hgN : ∀ a b, g a b ≠ 0 -> Ng ≤ b) (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g (m - p.1) (n - p.2) ≠ 0 -> p ∈ S) :
    rawConv f g Ng m n = ∑ p ∈ S, f.coeff p.1 p.2 * g (m - p.1) (n - p.2) := by
  classical
  unfold rawConv
  let T := (f.finite_below 0 (n - Ng)).toFinset
  rw [<- sum_subset (s₁ := T ∩ S) (s₂ := T) Finset.inter_subset_left,
    sum_subset (s₁ := T ∩ S) (s₂ := S) Finset.inter_subset_right]
  . intro p hp hnot
    by_contra hne
    have hf : f.coeff p.1 p.2 ≠ 0 := fun h => hne (by simp [h])
    have hg : g (m - p.1) (n - p.2) ≠ 0 := fun h => hne (by simp [h])
    have hbg := hgN (m - p.1) (n - p.2) hg
    have hpT : p ∈ T := (mtf _).2 ⟨by simp; omega, hf⟩
    exact hnot (Finset.mem_inter.2 ⟨hpT, hp⟩)
  . intro p hp hnot
    by_contra hne
    have hf : f.coeff p.1 p.2 ≠ 0 := fun h => hne (by simp [h])
    have hg : g (m - p.1) (n - p.2) ≠ 0 := fun h => hne (by simp [h])
    exact hnot (Finset.mem_inter.2 ⟨hp, hS p hf hg⟩)
lemma rawConv_JDiv0_divJDiv0Raw (c : Kˣ) (h : TS K) (m n : ℤ) :
    rawConv (JDiv0 c) (divJDiv0Raw c h) (h.minSlope 0) m n = h.coeff m n := by
  have hgN : ∀ a b, divJDiv0Raw c h a b ≠ 0 -> h.minSlope 0 ≤ b := by
    intro a b hab; by_contra hlt; exact hab (by unfold divJDiv0Raw; rw [if_neg hlt])
  by_cases hn : h.minSlope 0 ≤ n
  . obtain ⟨d, hd⟩ : ∃ d : ℕ, n = h.minSlope 0 + (d : ℤ) := ⟨(n - h.minSlope 0).toNat, by omega⟩
    subst hd
    let S : Finset (ℤ × ℤ) :=
      (Icc (0 : ℕ) d).biUnion fun j =>
        (Icc (-(j : ℤ)) (j : ℤ)).image fun a => (a, (j : ℤ))
    rw [rawConv_eq_sum (JDiv0 c) (divJDiv0Raw c h) _ _ _ hgN S]
    . rw [Finset.sum_biUnion]
      . have hsplit : Icc (0 : ℕ) d = insert 0 (Icc 1 d) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hsplit, sum_insert (by simp)]
        have h0 : ∑ p ∈ (Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).image (fun a => (a, ((0 : ℕ) : ℤ))),
            (JDiv0 c).coeff p.1 p.2 * divJDiv0Raw c h (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) =
            divJDiv0Nat c h d m := by
          have : (Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).image (fun a => (a, ((0 : ℕ) : ℤ))) = {(0, 0)} := by
            ext p; simp only [mem_image, mem_Icc, mem_singleton, Nat.cast_zero, neg_zero]
            constructor
            . rintro ⟨a, ⟨h1, h2⟩, rfl⟩; have : a = 0 := by omega
              subst this; rfl
            . rintro rfl; exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
          rw [this, sum_singleton, JDiv0_coeff_zero_zero, one_mul, sub_zero, sub_zero]
          unfold divJDiv0Raw
          rw [if_pos (by omega)]
          have : (h.minSlope 0 + (d : ℤ) - h.minSlope 0).toNat = d := by omega
          rw [this]
        have hrest : ∑ j ∈ Icc 1 d,
            ∑ p ∈ (Icc (-(j : ℤ)) (j : ℤ)).image (fun a => (a, (j : ℤ))),
              (JDiv0 c).coeff p.1 p.2 * divJDiv0Raw c h (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) =
            ∑ j ∈ Icc 1 d, ∑ a ∈ Icc (-(j : ℤ)) (j : ℤ),
              (JDiv0 c).coeff a (j : ℤ) * divJDiv0Nat c h (d - j) (m - a) := by
          refine sum_congr rfl fun j hj => ?_
          have hj' := mem_Icc.1 hj
          rw [sum_image (by intro a _ b _ heq; exact congrArg Prod.fst heq)]
          refine sum_congr rfl fun a _ => ?_
          congr 1
          unfold divJDiv0Raw
          rw [if_pos (by omega)]
          have : (h.minSlope 0 + (d : ℤ) - (j : ℤ) - h.minSlope 0).toNat = d - j := by omega
          rw [this]
        rw [h0, hrest, divJDiv0Nat_eq]; ring
      . intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases mem_image.1 hp1 with ⟨a1, _, rfl⟩
        rcases mem_image.1 hp2 with ⟨a2, _, heq⟩
        exact hne (Int.ofNat.inj (congrArg Prod.snd heq).symm)
    . intro p hf hg
      obtain ⟨hab, _⟩ := JDiv0_support c hf
      have hge := hgN (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) hg
      have hp2_nn : 0 ≤ p.2 := le_trans (abs_nonneg p.1) hab
      obtain ⟨j, hj⟩ : ∃ j : ℕ, p.2 = (j : ℤ) := ⟨p.2.toNat, by omega⟩
      refine Finset.mem_biUnion.2 ⟨j, mem_Icc.2 ⟨Nat.zero_le j, by omega⟩, ?_⟩
      refine mem_image.2 ⟨p.1, mem_Icc.2 (abs_le.1 (by omega)), Prod.ext rfl hj.symm⟩
  . have hh0 : h.coeff m n = 0 := by
      by_contra hne; have := h.minSlope_le 0 hne; simp only [zero_mul, add_zero] at this; omega
    rw [hh0, rawConv_eq_sum (JDiv0 c) (divJDiv0Raw c h) _ _ _ hgN ∅]
    . simp
    . intro p hf hg
      obtain ⟨hab, _⟩ := JDiv0_support c hf
      have hge := hgN (m - p.1) (n - p.2) hg
      have hp2_nn : 0 ≤ p.2 := le_trans (abs_nonneg p.1) hab
      omega
lemma rawConv_JProd_eq_zero_rec (c : Kˣ) (u : ℤ -> ℤ -> K) (Nu : ℤ)
    (huN : ∀ m n, u m n ≠ 0 -> Nu ≤ n)
    (hzero : ∀ m n, rawConv (JProd c) u Nu m n = 0)
    (d : ℕ) (ih : ∀ k < d, ∀ a, u a (Nu + (k : ℤ)) = 0) (a : ℤ) :
    u a (Nu + (d : ℤ)) = (c : K) * u (a - 1) (Nu + (d : ℤ)) := by
  have hz := hzero a (Nu + (d : ℤ))
  rw [rawConv_eq_sum (JProd c) u Nu a (Nu + (d : ℤ)) huN {(0, 0), (1, 0)}] at hz
  . rw [sum_pair (by intro h; injection h; omega)] at hz
    have hj0 : (JProd c).coeff 0 0 = 1 := by
      rw [<- one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero,
        zero_sub, JDiv0_coeff_zero_zero]
      have hneg : (JDiv0 c).coeff (-1) 0 = 0 := by
        by_contra hne; have := (JDiv0_support c hne).2 rfl; omega
      rw [hneg, mul_zero, sub_zero]
    have hj1 : (JProd c).coeff 1 0 = -(c : K) := by
      rw [<- one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero,
        sub_self, JDiv0_coeff_zero_zero]
      have h10 : (JDiv0 c).coeff 1 0 = 0 := by
        by_contra hne; have := (JDiv0_support c hne).2 rfl; omega
      rw [h10]; ring
    rw [hj0, hj1, sub_zero, sub_zero, one_mul] at hz
    calc u a (Nu + (d : ℤ))
        = u a (Nu + (d : ℤ)) - (u a (Nu + (d : ℤ)) + -(c : K) * u (a - 1) (Nu + (d : ℤ))) := by rw [hz, sub_zero]
      _ = (c : K) * u (a - 1) (Nu + (d : ℤ)) := by ring
  . intro p hf hg
    have hp2_nn : 0 ≤ p.2 := JProd_support_nonneg c hf
    have hle : Nu ≤ Nu + (d : ℤ) - p.2 := huN (a - p.1) (Nu + (d : ℤ) - p.2) hg
    have hp2_0 : p.2 = 0 := by
      by_contra hne
      have hpos : 0 < p.2 := lt_of_le_of_ne hp2_nn (Ne.symm hne)
      have hlt : (d - p.2.toNat) < d := by omega
      have hsub : Nu + (d : ℤ) - p.2 = Nu + ((d - p.2.toNat : ℕ) : ℤ) := by omega
      rw [hsub] at hg
      exact hg (ih (d - p.2.toNat) hlt (a - p.1))
    rw [hp2_0] at hf
    rw [<- one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hf
    by_cases h0 : p.1 = 0
    . exact mem_insert.2 (Or.inl (Prod.ext h0 hp2_0))
    . by_cases h1 : p.1 = 1
      . exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h1 hp2_0)))
      . exfalso; apply hf
        have ha0 : (JDiv0 c).coeff p.1 0 = 0 := by
          by_contra hne; exact h0 ((JDiv0_support c hne).2 rfl)
        have ha1 : (JDiv0 c).coeff (p.1 - 1) 0 = 0 := by
          by_contra hne; have := (JDiv0_support c hne).2 rfl; omega
        rw [ha0, ha1, mul_zero, sub_zero]
lemma rawConv_JProd_eq_zero_left (c : Kˣ) (u : ℤ -> ℤ -> K) (Nu B1 : ℤ)
    (huN : ∀ m n, u m n ≠ 0 -> Nu ≤ n)
    (hu1 : ∀ m n, u m n ≠ 0 -> B1 ≤ n + m)
    (hzero : ∀ m n, rawConv (JProd c) u Nu m n = 0) :
    ∀ m n, u m n = 0 := by
  intro m n
  by_cases hn : Nu ≤ n
  . obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = Nu + (d : ℤ) := ⟨(n - Nu).toNat, by omega⟩
    clear hn
    induction d using Nat.strongRecOn generalizing m with
    | ind d ih =>
      have hrec := rawConv_JProd_eq_zero_rec c u Nu huN hzero d ih
      have hstep : ∀ k : ℕ, ∀ a : ℤ,
          u a (Nu + (d : ℤ)) = ((c ^ k : Kˣ) : K) * u (a - (k : ℤ)) (Nu + (d : ℤ)) := by
        intro k; induction k with
        | zero => intro a; simp
        | succ k ihk =>
          intro a
          rw [ihk a, hrec (a - (k : ℤ))]
          have : a - (k : ℤ) - 1 = a - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, pow_succ, val_mul]; ring
      let k : ℕ := (max 0 (m - (B1 - (Nu + (d : ℤ))) + 1)).toNat
      rw [hstep k m]
      have hzero_lo : u (m - (k : ℤ)) (Nu + (d : ℤ)) = 0 := by
        by_contra hne
        have := hu1 (m - (k : ℤ)) (Nu + (d : ℤ)) hne
        dsimp [k] at this; omega
      rw [hzero_lo, mul_zero]
  . by_contra hne; exact hn (huN m n hne)
lemma rawConv_JProd_eq_zero_right (c : Kˣ) (u : ℤ -> ℤ -> K) (Nu Bm1 : ℤ)
    (huN : ∀ m n, u m n ≠ 0 -> Nu ≤ n)
    (hum1 : ∀ m n, u m n ≠ 0 -> Bm1 ≤ n - m)
    (hzero : ∀ m n, rawConv (JProd c) u Nu m n = 0) :
    ∀ m n, u m n = 0 := by
  intro m n
  by_cases hn : Nu ≤ n
  . obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = Nu + (d : ℤ) := ⟨(n - Nu).toNat, by omega⟩
    clear hn
    induction d using Nat.strongRecOn generalizing m with
    | ind d ih =>
      have hrec0 := rawConv_JProd_eq_zero_rec c u Nu huN hzero d ih
      have hrec : ∀ a : ℤ, u a (Nu + (d : ℤ)) = ((c⁻¹ : Kˣ) : K) * u (a + 1) (Nu + (d : ℤ)) := by
        intro a
        have h1 := hrec0 (a + 1)
        rw [add_sub_cancel_right] at h1
        rw [h1, <- mul_assoc, Units.inv_mul, one_mul]
      have hstep : ∀ k : ℕ, ∀ a : ℤ,
          u a (Nu + (d : ℤ)) = (((c⁻¹) ^ k : Kˣ) : K) * u (a + (k : ℤ)) (Nu + (d : ℤ)) := by
        intro k; induction k with
        | zero => intro a; simp
        | succ k ihk =>
          intro a
          rw [ihk a, hrec (a + (k : ℤ))]
          have : a + (k : ℤ) + 1 = a + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, pow_succ, val_mul]; ring
      let k : ℕ := (max 0 ((Nu + (d : ℤ) - Bm1) - m + 1)).toNat
      rw [hstep k m]
      have hzero_hi : u (m + (k : ℤ)) (Nu + (d : ℤ)) = 0 := by
        by_contra hne
        have := hum1 (m + (k : ℤ)) (Nu + (d : ℤ)) hne
        dsimp [k] at this; omega
      rw [hzero_hi, mul_zero]
  . by_contra hne; exact hn (huN m n hne)
noncomputable def divJProdRaw (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) : ℤ -> ℤ -> K :=
  divJDiv0Raw c (divOneSub c f h0)
lemma divJProdRaw_slopes (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) {a b : ℤ}
    (hab : divJProdRaw c f h0 a b ≠ 0) :
    (divOneSub c f h0).minSlope 0 ≤ b /\
      (divOneSub c f h0).minSlope 1 ≤ b + a /\
      (divOneSub c f h0).minSlope (-1) ≤ b - a := by
  let h := divOneSub c f h0
  have hge : h.minSlope 0 ≤ b := by
    by_contra hlt; exact hab (by unfold divJProdRaw divJDiv0Raw; rw [if_neg hlt])
  have hab' : divJDiv0Nat c h (b - h.minSlope 0).toNat a ≠ 0 := by
    unfold divJProdRaw divJDiv0Raw at hab; rwa [if_pos hge] at hab
  obtain ⟨s1, s2⟩ := divJDiv0Nat_slopes c h (b - h.minSlope 0).toNat a hab'
  have heq : h.minSlope 0 + ((b - h.minSlope 0).toNat : ℤ) = b := by omega
  rw [heq] at s1 s2; exact ⟨hge, s1, s2⟩
lemma rawConv_JProd_divJProdRaw (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) (m n : ℤ) :
    let h := divOneSub c f h0
    rawConv (JProd c) (divJProdRaw c f h0) (h.minSlope 0) m n = f.coeff m n := by
  classical
  intro h
  set g : ℤ -> ℤ -> K := divJDiv0Raw c h
  have hgN : ∀ a b, g a b ≠ 0 -> h.minSlope 0 ≤ b :=
    fun a b hab => (divJProdRaw_slopes c f h0 hab).1
  let S := ((JDiv0 c).finite_below 0 (n - h.minSlope 0)).toFinset
  let S1 := S.image (fun p => (p.1 + 1, p.2))
  let Sf := S ∪ S1
  change rawConv (JProd c) g (h.minSlope 0) m n = f.coeff m n
  rw [rawConv_eq_sum (JProd c) g _ m n hgN Sf]
  . have hstep : ∀ p : ℤ × ℤ,
        (JProd c).coeff p.1 p.2 = (JDiv0 c).coeff p.1 p.2 - (c : K) * (JDiv0 c).coeff (p.1 - 1) p.2 := by
      intro p
      rw [<- one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero]
    simp_rw [hstep, sub_mul, sum_sub_distrib]
    have h1 : ∑ p ∈ Sf, (JDiv0 c).coeff p.1 p.2 * g (m - p.1) (n - p.2) =
        rawConv (JDiv0 c) g (h.minSlope 0) m n := by
      symm
      exact rawConv_eq_sum (JDiv0 c) g _ m n hgN Sf fun p hf hg =>
        mem_union_left _ ((mtf _).2 ⟨by simp; linarith [hgN _ _ hg], hf⟩)
    have h2 : ∑ p ∈ Sf, (c : K) * (JDiv0 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) =
        (c : K) * rawConv (JDiv0 c) g (h.minSlope 0) (m - 1) n := by
      rw [rawConv_eq_sum (JDiv0 c) g _ (m - 1) n hgN S
        (fun p hf hg => (mtf _).2 ⟨by simp; linarith [hgN _ _ hg], hf⟩), mul_sum]
      have hsub : ∑ p ∈ S1, (c : K) * (JDiv0 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) =
          ∑ p ∈ Sf, (c : K) * (JDiv0 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) := by
        refine sum_subset Finset.subset_union_right fun p _ hnot => ?_
        by_contra hne
        have hf : (JDiv0 c).coeff (p.1 - 1) p.2 ≠ 0 := fun h0 => hne (by simp [h0])
        have hg : g (m - p.1) (n - p.2) ≠ 0 := fun h0 => hne (by simp [h0])
        have hbg := hgN _ _ hg
        exact hnot (mem_image.2 ⟨(p.1 - 1, p.2),
          (mtf _).2 ⟨by simp; omega, hf⟩, Prod.ext (by ring) rfl⟩)
      rw [<- hsub, sum_image (by
        intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) heq.2)]
      refine sum_congr rfl fun p _ => ?_
      have hm1 : m - (p.1 + 1) = m - 1 - p.1 := by ring
      rw [add_sub_cancel_right, hm1]; ring
    rw [h1, h2, rawConv_JDiv0_divJDiv0Raw, rawConv_JDiv0_divJDiv0Raw]
    have hEq := congrArg (fun x : TS K => x.coeff m n) (one_sub_mul_divOneSub c f h0)
    rw [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hEq
    exact hEq
  . intro p hf hg
    have hbg := hgN _ _ hg
    rw [<- one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hf
    by_cases h1 : (JDiv0 c).coeff p.1 p.2 ≠ 0
    . exact mem_union_left _ ((mtf _).2 ⟨by simp; omega, h1⟩)
    . push Not at h1
      have h2 : (JDiv0 c).coeff (p.1 - 1) p.2 ≠ 0 := fun h0 => hf (by simp [h1, h0])
      exact mem_union_right _ (mem_image.2 ⟨(p.1 - 1, p.2),
        (mtf _).2 ⟨by simp; omega, h2⟩, Prod.ext (by ring) rfl⟩)
lemma evalZCoeff_shiftZ (c : Kˣ) (k s : ℤ) (f : TS K) (n : ℤ) :
    evalZCoeff c k (shiftZ s f) n = evalZCoeff c (k + s) f n := by
  classical
  let S1 := ((shiftZ s f).finite_below k n).toFinset.image Prod.fst
  let S2 := (f.finite_below (k + s) n).toFinset.image Prod.fst
  let S := S1 ∪ S2
  rw [evalZCoeff_eq_sum c k (shiftZ s f) n S, evalZCoeff_eq_sum c (k + s) f n S]
  . refine sum_congr rfl fun m _ => ?_
    rw [shiftZ_coeff]; congr 2; ring
  . intro m hm
    exact mem_union_right _ (mem_image.2 ⟨(m, n - (k + s) * m),
      (mtf _).2 ⟨by ring_nf; exact le_refl n, hm⟩, rfl⟩)
  . intro m hm
    exact mem_union_left _ (mem_image.2 ⟨(m, n - k * m),
      (mtf _).2 ⟨by ring_nf; exact le_refl n, hm⟩, rfl⟩)
lemma divJProdRaw_shiftZ_one (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0)
    (h1 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 (shiftZ 1 f) n = 0) (m n : ℤ) :
    divJProdRaw c (shiftZ 1 f) h1 m n =
      -(((c⁻¹ : Kˣ) : K)) * divJProdRaw c f h0 (m + 1) (n - (m + 1)) := by
  let h := divOneSub c f h0
  let h' := divOneSub c (shiftZ 1 f) h1
  let g := divJProdRaw c f h0
  let g' := divJProdRaw c (shiftZ 1 f) h1
  let v : ℤ -> ℤ -> K := fun a b => ((c⁻¹ : Kˣ) : K) * g (a + 1) (b - (a + 1))
  let u : ℤ -> ℤ -> K := fun a b => g' a b + v a b
  let Nu : ℤ := min (h'.minSlope 0) (h.minSlope 1)
  let Bm1 : ℤ := min (h'.minSlope (-1)) (h.minSlope 0 + 1)
  have hvN : ∀ a b, v a b ≠ 0 -> h.minSlope 1 ≤ b := by
    intro a b hab
    have hgnz : g (a + 1) (b - (a + 1)) ≠ 0 := fun h0' => hab (by simp [v, h0'])
    have hs := (divJProdRaw_slopes c f h0 hgnz).2.1
    linarith
  have hvBm1 : ∀ a b, v a b ≠ 0 -> h.minSlope 0 + 1 ≤ b - a := by
    intro a b hab
    have hgnz : g (a + 1) (b - (a + 1)) ≠ 0 := fun h0' => hab (by simp [v, h0'])
    have hs := (divJProdRaw_slopes c f h0 hgnz).1
    linarith
  have huN : ∀ a b, u a b ≠ 0 -> Nu ≤ b := by
    intro a b hab
    by_cases h1' : g' a b ≠ 0
    . exact le_trans (min_le_left _ _) (divJProdRaw_slopes c (shiftZ 1 f) h1 h1').1
    . push Not at h1'
      have h2' : v a b ≠ 0 := fun h0' => hab (by simp [u, h1', h0'])
      exact le_trans (min_le_right _ _) (hvN a b h2')
  have hum1 : ∀ a b, u a b ≠ 0 -> Bm1 ≤ b - a := by
    intro a b hab
    by_cases h1' : g' a b ≠ 0
    . exact le_trans (min_le_left _ _) (divJProdRaw_slopes c (shiftZ 1 f) h1 h1').2.2
    . push Not at h1'
      have h2' : v a b ≠ 0 := fun h0' => hab (by simp [u, h1', h0'])
      exact le_trans (min_le_right _ _) (hvBm1 a b h2')
  have hzero : ∀ a b, rawConv (JProd c) u Nu a b = 0 := by
    intro a b
    let S1 := ((JProd c).finite_below 0 (b - Nu)).toFinset
    let S2 := ((JProd c).finite_below 1 (b - a - h.minSlope 0 + 1)).toFinset
    let S := S1 ∪ (((JProd c).finite_below 0 (b - h'.minSlope 0)).toFinset ∪
      ((JProd c).finite_below 0 (b - h.minSlope 1)).toFinset)
    have hsplit : rawConv (JProd c) u Nu a b =
        rawConv (JProd c) g' (h'.minSlope 0) a b + rawConv (JProd c) v (h.minSlope 1) a b := by
      rw [rawConv_eq_sum (JProd c) u Nu a b huN S
          (fun p hf hg => mem_union_left _ ((mtf _).2 ⟨by simp; linarith [huN _ _ hg], hf⟩)),
        rawConv_eq_sum (JProd c) g' (h'.minSlope 0) a b (fun x y hxy => (divJProdRaw_slopes _ _ _ hxy).1) S
          (fun p hf hg => mem_union_right _ (mem_union_left _ ((mtf _).2 ⟨by simp; linarith [(divJProdRaw_slopes _ _ _ hg).1], hf⟩))),
        rawConv_eq_sum (JProd c) v (h.minSlope 1) a b hvN S
          (fun p hf hg => mem_union_right _ (mem_union_right _ ((mtf _).2 ⟨by simp; linarith [hvN _ _ hg], hf⟩))),
        <- sum_add_distrib]
      refine sum_congr rfl fun p _ => by simp only [u]; ring
    rw [hsplit, rawConv_JProd_divJProdRaw]
    have hshift : ∀ p1 p2 : ℤ, (JProd c).coeff p1 p2 = -(c : K) * (JProd c).coeff (p1 - 1) (p2 - (p1 - 1)) := by
      intro p1 p2
      have hJ := congrArg (fun x : TS K => x.coeff p1 p2) (JProd_shift c)
      rw [monomial_mul_coeff, shiftZ_coeff, neg_coeff] at hJ
      calc (JProd c).coeff p1 p2
          = -(-((JProd c).coeff p1 p2)) := by ring
        _ = -((c : K) * (JProd c).coeff (p1 - 1) (p2 - 0 - 1 * (p1 - 1))) := by rw [<- hJ]
        _ = -(c : K) * (JProd c).coeff (p1 - 1) (p2 - (p1 - 1)) := by ring_nf
    let T := ((JProd c).finite_below 0 (b - a - h.minSlope 0)).toFinset
    let T' := T.image (fun p : ℤ × ℤ => (p.1 + 1, p.2 + p.1))
    have hv_eq : rawConv (JProd c) v (h.minSlope 1) a b =
        -(rawConv (JProd c) g (h.minSlope 0) a (b - a)) := by
      rw [rawConv_eq_sum (JProd c) v (h.minSlope 1) a b hvN T',
        rawConv_eq_sum (JProd c) g (h.minSlope 0) a (b - a) (fun x y hxy => (divJProdRaw_slopes _ _ _ hxy).1) T
          (fun p hf hg => (mtf _).2 ⟨by simp; linarith [(divJProdRaw_slopes _ _ _ hg).1], hf⟩),
        sum_image (by
          intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by omega) (by omega)), <- sum_neg_distrib]
      . refine sum_congr rfl fun p _ => ?_
        rw [hshift (p.1 + 1) (p.2 + p.1)]
        have h1' : p.1 + 1 - 1 = p.1 := by ring
        have h2' : p.2 + p.1 - p.1 = p.2 := by ring
        have h3' : a - (p.1 + 1) + 1 = a - p.1 := by ring
        have h4' : b - (p.2 + p.1) - (a - p.1) = b - a - p.2 := by ring
        rw [h1', h2']
        dsimp [v]; rw [h3', h4']
        calc -(c : K) * (JProd c).coeff p.1 p.2 * (((c⁻¹ : Kˣ) : K) * g (a - p.1) (b - a - p.2))
            = -(((c : K) * ((c⁻¹ : Kˣ) : K)) * ((JProd c).coeff p.1 p.2 * g (a - p.1) (b - a - p.2))) := by ring
          _ = -((JProd c).coeff p.1 p.2 * g (a - p.1) (b - a - p.2)) := by rw [Units.mul_inv, one_mul]
      . intro p hf hg
        have hgnz : g (a - p.1 + 1) (b - p.2 - (a - p.1 + 1)) ≠ 0 := fun h0' => hg (by simp [v, h0'])
        have hbg := (divJProdRaw_slopes c f h0 hgnz).1
        have hf' : (JProd c).coeff (p.1 - 1) (p.2 - (p.1 - 1)) ≠ 0 := by
          intro h0'; apply hf; rw [hshift p.1 p.2, h0', mul_zero]
        refine mem_image.2 ⟨(p.1 - 1, p.2 - (p.1 - 1)), ?_, Prod.ext (by ring) (by ring)⟩
        exact (mtf _).2 ⟨by simp; linarith, hf'⟩
    rw [hv_eq, rawConv_JProd_divJProdRaw, shiftZ_coeff]
    have : b - 1 * a = b - a := by ring
    rw [this]; ring
  have hu0 := rawConv_JProd_eq_zero_right c u Nu Bm1 huN hum1 hzero m n
  have := eq_neg_of_add_eq_zero_left hu0
  simpa [g', v, neg_mul] using this
lemma divJProdRaw_shiftZ_neg_one (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0)
    (hm1 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 (shiftZ (-1) f) n = 0) (m n : ℤ) :
    divJProdRaw c (shiftZ (-1) f) hm1 m n =
      -(c : K) * divJProdRaw c f h0 (m - 1) (n + m) := by
  have h0' : ∀ k : ℤ, evalZCoeff c⁻¹ 0 (shiftZ 1 (shiftZ (-1) f)) k = 0 := by
    intro k; rw [shiftZ_comp]; simpa [shiftZ_zero] using h0 k
  have hstep := divJProdRaw_shiftZ_one c (shiftZ (-1) f) hm1 h0' (m - 1) (n + m)
  have hfeq : shiftZ 1 (shiftZ (-1) f) = f := by rw [shiftZ_comp]; simp [shiftZ_zero]
  have hsub : m - 1 + 1 = m := by ring
  have hsub2 : n + m - m = n := by ring
  rw [hsub, hsub2] at hstep
  have hraw : divJProdRaw c (shiftZ 1 (shiftZ (-1) f)) h0' (m - 1) (n + m) =
      divJProdRaw c f h0 (m - 1) (n + m) := by
    congr 1
  rw [hraw] at hstep
  calc divJProdRaw c (shiftZ (-1) f) hm1 m n
      = ((c : K) * ((c⁻¹ : Kˣ) : K)) * divJProdRaw c (shiftZ (-1) f) hm1 m n := by rw [Units.mul_inv, one_mul]
    _ = -(c : K) * (-(((c⁻¹ : Kˣ) : K)) * divJProdRaw c (shiftZ (-1) f) hm1 m n) := by ring
    _ = -(c : K) * divJProdRaw c f h0 (m - 1) (n + m) := by rw [<- hstep]
lemma divJProdRaw_slope_bounded (c : Kˣ) :
    ∀ k : ℕ, ∀ (f : TS K) (h : ∀ j n : ℤ, evalZCoeff c⁻¹ j f n = 0),
      (∃ B : ℤ, ∀ m n : ℤ, divJProdRaw c f (h 0) m n ≠ 0 -> B ≤ n + (k : ℤ) * m) /\
      (∃ B : ℤ, ∀ m n : ℤ, divJProdRaw c f (h 0) m n ≠ 0 -> B ≤ n - (k : ℤ) * m) := by
  intro k
  induction k with
  | zero =>
    intro f h
    exact ⟨⟨(divOneSub c f (h 0)).minSlope 0, fun m n hne => by
      simpa using (divJProdRaw_slopes c f (h 0) hne).1⟩,
      ⟨(divOneSub c f (h 0)).minSlope 0, fun m n hne => by
      simpa using (divJProdRaw_slopes c f (h 0) hne).1⟩⟩
  | succ k ih =>
    intro f h
    have h1 : ∀ j n : ℤ, evalZCoeff c⁻¹ j (shiftZ 1 f) n = 0 := fun j n => by
      rw [evalZCoeff_shiftZ]; exact h (j + 1) n
    have hm1 : ∀ j n : ℤ, evalZCoeff c⁻¹ j (shiftZ (-1) f) n = 0 := fun j n => by
      rw [evalZCoeff_shiftZ]; exact h (j + -1) n
    obtain ⟨B1, hB1⟩ := (ih (shiftZ 1 f) h1).1
    obtain ⟨B2, hB2⟩ := (ih (shiftZ (-1) f) hm1).2
    refine ⟨⟨B1 + (k : ℤ), fun m n hne => ?_⟩, ⟨B2 + (k : ℤ) + 1, fun m n hne => ?_⟩⟩
    . have heq := divJProdRaw_shiftZ_one c f (h 0) (h1 0) (m - 1) (n + m)
      have hsub1 : m - 1 + 1 = m := by ring
      have hsub2 : n + m - m = n := by ring
      rw [hsub1, hsub2] at heq
      have hne' : divJProdRaw c (shiftZ 1 f) (h1 0) (m - 1) (n + m) ≠ 0 := by
        rw [heq]; intro h0'
        have := congrArg (fun x => -((c : K) * x)) h0'
        simp only [mul_zero, neg_zero] at this
        apply hne
        calc divJProdRaw c f (h 0) m n
            = ((c : K) * ((c⁻¹ : Kˣ) : K)) * divJProdRaw c f (h 0) m n := by rw [Units.mul_inv, one_mul]
          _ = -((c : K) * (-(((c⁻¹ : Kˣ) : K)) * divJProdRaw c f (h 0) m n)) := by ring
          _ = 0 := this
      have hb := hB1 (m - 1) (n + m) hne'
      push_cast; linarith
    . have heq := divJProdRaw_shiftZ_neg_one c f (h 0) (hm1 0) (m + 1) (n - (m + 1))
      have hsub1 : m + 1 - 1 = m := by ring
      have hsub2 : n - (m + 1) + (m + 1) = n := by ring
      rw [hsub1, hsub2] at heq
      have hne' : divJProdRaw c (shiftZ (-1) f) (hm1 0) (m + 1) (n - (m + 1)) ≠ 0 := by
        rw [heq]; intro h0'
        have := congrArg (fun x => -(((c⁻¹ : Kˣ) : K) * x)) h0'
        simp only [mul_zero, neg_zero] at this
        apply hne
        calc divJProdRaw c f (h 0) m n
            = (((c⁻¹ : Kˣ) : K) * (c : K)) * divJProdRaw c f (h 0) m n := by rw [Units.inv_mul, one_mul]
          _ = -(((c⁻¹ : Kˣ) : K) * (-(c : K) * divJProdRaw c f (h 0) m n)) := by ring
          _ = 0 := this
      have hb := hB2 (m + 1) (n - (m + 1)) hne'
      push_cast; linarith
noncomputable def divJProd (c : Kˣ) (f : TS K)
    (h : ∀ j n : ℤ, evalZCoeff c⁻¹ j f n = 0) : TS K where
  coeff := divJProdRaw c f (h 0)
  finite_below := fun r N => by
    have hslope : ∀ s : ℤ, ∃ B : ℤ, ∀ m n : ℤ, divJProdRaw c f (h 0) m n ≠ 0 -> B ≤ n + s * m := by
      intro s
      by_cases hs : 0 ≤ s
      . obtain ⟨B, hB⟩ := (divJProdRaw_slope_bounded c s.toNat f h).1
        refine ⟨B, fun m n hne => ?_⟩
        have hs' : (s.toNat : ℤ) = s := toNat_of_nonneg hs
        rw [<- hs']; exact hB m n hne
      . obtain ⟨B, hB⟩ := (divJProdRaw_slope_bounded c (-s).toNat f h).2
        refine ⟨B, fun m n hne => ?_⟩
        have hs' : ((-s).toNat : ℤ) = -s := toNat_of_nonneg (by omega)
        have := hB m n hne; rw [hs'] at this; linarith
    obtain ⟨Bp, hBp⟩ := hslope (r + 1)
    obtain ⟨Bm, hBm⟩ := hslope (r - 1)
    let M : ℤ := max (N - Bm) (Bp - N)
    let Sbox : Finset (ℤ × ℤ) :=
      (Icc (Bp - N) (N - Bm)) ×ˢ (Icc (Bp - (|r| + 1) * (|Bp - N| + |N - Bm|)) (N + |r| * (|Bp - N| + |N - Bm|)))
    refine Sbox.finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hp := hBp m n hne
    have hm := hBm m n hne
    have hm_lo : Bp - N ≤ m := by linarith
    have hm_hi : m ≤ N - Bm := by linarith
    have habs_m : |m| ≤ |Bp - N| + |N - Bm| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Bp - N), abs_nonneg (N - Bm)],
        by linarith [le_abs_self (N - Bm), abs_nonneg (Bp - N)]⟩
    have hn_lo : Bp - (|r| + 1) * (|Bp - N| + |N - Bm|) ≤ n := by
      have h1 : (r + 1) * m ≤ |r + 1| * |m| := le_trans (le_abs_self _) (by rw [abs_mul])
      have h2 : |r + 1| ≤ |r| + 1 := by
        have := abs_add_le r 1; simpa using this
      have h3 : |r + 1| * |m| ≤ (|r| + 1) * (|Bp - N| + |N - Bm|) :=
        mul_le_mul h2 habs_m (abs_nonneg m) (by linarith [abs_nonneg r])
      linarith
    have hn_hi : n ≤ N + |r| * (|Bp - N| + |N - Bm|) := by
      have h1 : -(|r| * |m|) ≤ r * m := by
        have := neg_abs_le (r * m); rwa [abs_mul] at this
      have h2 : |r| * |m| ≤ |r| * (|Bp - N| + |N - Bm|) :=
        mul_le_mul_of_nonneg_left habs_m (abs_nonneg r)
      linarith
    exact mem_coe.2 (mem_product.2 ⟨mem_Icc.2 ⟨hm_lo, hm_hi⟩, mem_Icc.2 ⟨hn_lo, hn_hi⟩⟩)
theorem JProd_mul_divJProd (c : Kˣ) (f : TS K)
    (h : ∀ j n : ℤ, evalZCoeff c⁻¹ j f n = 0) :
    JProd c * divJProd c f h = f := by
  classical
  apply eq_iff; intro m n
  let g := divJProd c f h
  let N0 := (divOneSub c f (h 0)).minSlope 0
  let S := ((JProd c).finite_below 0 (n - min (g.minSlope 0) N0)).toFinset
  change (mul (JProd c) g).coeff m n = f.coeff m n
  rw [mul_coeff_eq_sum (JProd c) g m n S]
  . rw [<- rawConv_JProd_divJProdRaw c f (h 0) m n]
    symm
    exact rawConv_eq_sum (JProd c) (divJProdRaw c f (h 0)) N0 m n
      (fun a b hab => (divJProdRaw_slopes c f (h 0) hab).1) S
      (fun p hf hg => (mtf _).2 ⟨by simp; linarith [(divJProdRaw_slopes c f (h 0) hg).1, min_le_right (g.minSlope 0) N0], hf⟩)
  . intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; linarith [min_le_left (g.minSlope 0) N0], hf⟩
lemma JProd_mul_eq_zero (c : Kˣ) {g : TS K} (h : JProd c * g = 0) : g = 0 := by
  apply eq_iff; intro m n
  refine rawConv_JProd_eq_zero_left c g.coeff (g.minSlope 0) (g.minSlope 1)
    (fun a b hab => by simpa using g.minSlope_le 0 hab)
    (fun a b hab => by simpa using g.minSlope_le 1 hab) ?_ m n
  intro a b
  have hcoeff : (mul (JProd c) g).coeff a b = 0 := congrArg (fun x : TS K => x.coeff a b) h
  rw [<- hcoeff]
  let S := ((JProd c).finite_below 0 (b - g.minSlope 0)).toFinset
  rw [rawConv_eq_sum (JProd c) g.coeff (g.minSlope 0) a b
      (fun x y hxy => by simpa using g.minSlope_le 0 hxy) S
      (fun p hf hg => (mtf _).2 ⟨by simp; linarith [show g.minSlope 0 ≤ b - p.2 by simpa using g.minSlope_le 0 hg], hf⟩),
    mul_coeff_eq_sum (JProd c) g a b S
      (fun p hf hg => (mtf _).2 ⟨by simp; linarith [show g.minSlope 0 ≤ b - p.2 by simpa using g.minSlope_le 0 hg], hf⟩)]

open ThetaSeries
noncomputable def laurentT : (LP ℤ)ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [<- LaurentPolynomial.T_add]; simp
  inv_val := by rw [<- LaurentPolynomial.T_add]; simp
noncomputable def laurentEvalHom {K : Type*} [CommRing K] (a : Kˣ) :
    LP ℤ →+* K :=
  (AddMonoidAlgebra.lift ℤ K ℤ
    { toFun := fun x => ((a ^ (Multiplicative.toAdd x) : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }).toRingHom
lemma laurentEvalHom_T {K : Type*} [CommRing K] (a : Kˣ) (n : ℤ) :
    laurentEvalHom a (T n) = ((a ^ n : Kˣ) : K) := by
  unfold laurentEvalHom
  have hT : T n = AddMonoidAlgebra.single n (1 : ℤ) := rfl
  rw [hT]
  change (AddMonoidAlgebra.lift ℤ K ℤ _) (AddMonoidAlgebra.single n (1 : ℤ)) = _
  rw [AddMonoidAlgebra.lift_single]
  simp
lemma laurentEvalHom_laurentT {K : Type*} [CommRing K] (a : Kˣ) :
    Units.map (laurentEvalHom a).toMonoidHom laurentT = a := by
  ext
  change laurentEvalHom a (T 1) = (a : K)
  rw [laurentEvalHom_T, zpow_one]
lemma laurentT_one_sub_ne_zero : (1 : LP ℤ) - (laurentT : LP ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (laurentEvalHom (-1 : ℤˣ)) h
  rw [map_sub, map_one, map_zero] at hc
  have ht : laurentEvalHom (-1 : ℤˣ) (laurentT : LP ℤ) = (-1 : ℤ) := by
    change laurentEvalHom (-1 : ℤˣ) (T 1) = (-1 : ℤ)
    rw [laurentEvalHom_T, zpow_one]; rfl
  rw [ht] at hc; norm_num at hc
variable {R S : Type*} [CommRing R] [CommRing S]
lemma mapTheta_embedPS (φ : R →+* S) (a : PS R) :
    mapTheta φ (embedPS a) = embedPS (pF φ a) := by
  classical
  apply eq_iff; intro m n
  simp only [mapTheta_coeff, embedPS_coeff]
  split_ifs with h
  . rw [coeff_map]
  . simp
lemma mapTheta_monomial (φ : R →+* S) (a b : ℤ) (c : R) :
    mapTheta φ (monomial a b c) = monomial a b (φ c) := by
  classical
  apply eq_iff; intro m n
  simp only [mapTheta_coeff, monomial]; split_ifs <;> simp
lemma mapTheta_JProd (φ : R →+* S) (c : Rˣ) :
    mapTheta φ (JProd c) = JProd (Units.map φ.toMonoidHom c) := by
  have hqp : ∀ r : R, mapTheta φ (qpochZPos r) = qpochZPos (φ r) := by
    intro r; apply eq_iff; intro m n
    let N : ℕ := (max 0 n).toNat + 2
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    rw [mapTheta_coeff, qpochZPos_coeff_eq r hlt, qpochZPos_coeff_eq (φ r) hlt]
    have hfin : mapThetaHom φ (qpochZPosFin r N) = qpochZPosFin (φ r) N := by
      rw [qpochZPosFin, qpochZPosFin, map_prod]
      refine prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]; exact congrArg (1 - ·) (mapTheta_monomial φ 1 (k : ℤ) r)
    exact congrArg (fun g : TS S => g.coeff m n) hfin
  have hqn : ∀ r : R, mapTheta φ (qpochZNeg r) = qpochZNeg (φ r) := by
    intro r; unfold qpochZNeg
    have : ∀ f : TS R, mapTheta φ (flipZ (shiftZ 1 f)) = flipZ (shiftZ 1 (mapTheta φ f)) :=
      fun _ => eq_iff fun _ _ => rfl
    rw [this, hqp]
  rw [JProd, JProd, mapTheta_mul, hqp, hqn]
  rfl
lemma map_evalZPS (φ : R →+* S) (c : Rˣ) (k : ℤ) (f : TS R) :
    pF φ (evalZPS c k f) = evalZPS (Units.map φ.toMonoidHom c) k (mapTheta φ f) := by
  classical
  ext n
  rw [coeff_map, evalZPS_coeff, evalZPS_coeff]
  let S_fin := (f.finite_below k (n : ℤ)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum c k f (n : ℤ) S_fin,
    evalZCoeff_eq_sum (Units.map φ.toMonoidHom c) k (mapTheta φ f) (n : ℤ) S_fin, map_sum]
  . refine sum_congr rfl fun m _ => ?_
    rw [map_mul, mapTheta_coeff]
    congr 1
    have : ((Units.map φ.toMonoidHom c ^ m : Sˣ) : S) = φ ((c ^ m : Rˣ) : R) := by
      rw [<- map_zpow (Units.map φ.toMonoidHom)]; rfl
    exact this.symm
  . intro m hm
    have hm' : f.coeff m ((n : ℤ) - k * m) ≠ 0 := fun h0 => hm (by simp [mapTheta_coeff, h0])
    exact mem_image.2 ⟨(m, (n : ℤ) - k * m),
      (mtf _).2 ⟨by ring_nf; exact le_refl _, hm'⟩, rfl⟩
  . intro m hm
    exact mem_image.2 ⟨(m, (n : ℤ) - k * m),
      (mtf _).2 ⟨by ring_nf; exact le_refl _, hm⟩, rfl⟩
variable {K : Type*} [CommRing K]
lemma minSlope_nonneg_of_support {f : TS K} (h : ∀ m n, f.coeff m n ≠ 0 -> 0 ≤ n) :
    0 ≤ f.minSlope 0 := by
  unfold minSlope; split_ifs with hs
  . rw [Finset.le_inf'_iff]; intro p hp
    have hne := ((mtf _).1 hp).2
    simpa using h p.1 p.2 hne
  . exact le_refl 0
lemma JProd_minSlope_zero (c : Kˣ) : 0 ≤ (JProd c).minSlope 0 :=
  minSlope_nonneg_of_support fun _ _ h => JProd_support_nonneg c h
lemma JDiv0_minSlope_zero (c : Kˣ) : 0 ≤ (JDiv0 c).minSlope 0 :=
  minSlope_nonneg_of_support fun m _n h => le_trans (abs_nonneg m) (JDiv0_support c h).1
lemma deltaZ_minSlope_zero {f : TS K} (hf : ∀ m n, f.coeff m n ≠ 0 -> 0 ≤ n) :
    0 ≤ (deltaZ f).minSlope 0 :=
  minSlope_nonneg_of_support fun m n h => hf m n fun h0 => h (by simp [deltaZ_coeff, h0])
lemma evalZPS_scaleZ (c a : Kˣ) (f : TS K) :
    evalZPS a 0 (scaleZ c f) = evalZPS (c * a) 0 f := by
  classical
  ext n
  rw [evalZPS_coeff, evalZPS_coeff]
  let S := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum a 0 (scaleZ c f) (n : ℤ) S, evalZCoeff_eq_sum (c * a) 0 f (n : ℤ) S]
  . refine sum_congr rfl fun m _ => ?_
    rw [scaleZ_coeff, mul_zpow, val_mul]; ring
  . intro m hm
    exact mem_image.2 ⟨(m, (n : ℤ) - 0 * m), (mtf _).2 ⟨by simp, hm⟩, rfl⟩
  . intro m hm
    simp only [zero_mul, sub_zero, scaleZ_coeff] at hm
    have hm' : f.coeff m (n : ℤ) ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
    exact mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, hm'⟩, rfl⟩
lemma scaleZ_JProd (c : Kˣ) : scaleZ c (JProd (1 : Kˣ)) = JProd c := by
  have h1 := jacobi_triple_product (K := K) (1 : Kˣ)
  have h2 := jacobi_triple_product (K := K) c
  have hsc := congrArg (scaleZHom c) h1
  rw [map_mul] at hsc
  have hsc_e : scaleZ c (embedPS (eulerProd (K := K))) = embedPS (eulerProd (K := K)) := by
    classical apply eq_iff; intro m n
    simp only [scaleZ_coeff, embedPS_coeff]
    by_cases h : m = 0 /\ 0 ≤ n
    . rcases h with ⟨rfl, hn⟩; simp [hn]
    . simp [h]
  change scaleZ c (embedPS eulerProd) * scaleZ c (JProd 1) = scaleZ c (scaleZ 1 jTheta) at hsc
  have hsc1 : scaleZ (1 : Kˣ) (jTheta (K := K)) = jTheta := by
    apply eq_iff; intro m n; simp [scaleZ_coeff]
  rw [hsc_e, hsc1, <- h2] at hsc
  have hu : IsUnit (eulerProd (K := K)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [eulerProd_constantCoeff]; exact isUnit_one)
  rcases hu with ⟨u, hu⟩
  have hinv : embedPS ((u⁻¹ : (PS K)ˣ) : PS K) * embedPS (eulerProd (K := K)) = 1 := by
    rw [<- embedPS_mul, <- hu, Units.inv_mul]; exact map_one embedPSHom
  calc scaleZ c (JProd 1)
      = embedPS ((u⁻¹ : (PS K)ˣ) : PS K) * (embedPS eulerProd * scaleZ c (JProd 1)) := by
          rw [<- mul_assoc, hinv, one_mul]
    _ = embedPS ((u⁻¹ : (PS K)ˣ) : PS K) * (embedPS eulerProd * JProd c) := by rw [hsc]
    _ = JProd c := by rw [<- mul_assoc, hinv, one_mul]
lemma flipZ_JProd_one :
    flipZ (JProd (1 : Kˣ)) = -monomial (-1) 0 (1 : K) * JProd (1 : Kˣ) := by
  have h1 : flipZ (JProd (1 : Kˣ)) = flipZ (qpochZPos (1 : K)) * shiftZ 1 (qpochZPos (1 : K)) := by
    rw [JProd, flipZ_mul, val_one, inv_one, val_one]
    unfold qpochZNeg
    congr 1
    apply eq_iff; intro m n; simp [flipZ_coeff]
  have h2 : flipZ (qpochZPos (1 : K)) = (1 - monomial (-1) 0 (1 : K)) * qpochZNeg (1 : K) := by
    rw [<- qpochZPos_shift (1 : K), flipZ_mul]
    congr 1
    change flipZHom (1 - monomial 1 0 (1 : K)) = _
    rw [map_sub, map_one]; exact congrArg (1 - ·) (flipZ_monomial 1 0 1)
  rw [h1, h2]
  have hkey : (1 - monomial (-1) 0 (1 : K)) = -monomial (-1) 0 (1 : K) * (1 - monomial 1 0 (1 : K)) := by
    rw [mul_sub, mul_one, neg_mul, monomial_mul_monomial]
    have : monomial (-1 + 1) (0 + 0) ((1 : K) * 1) = 1 := by simp; rfl
    rw [this]; ring
  calc (1 - monomial (-1) 0 (1 : K)) * qpochZNeg 1 * shiftZ 1 (qpochZPos 1)
      = -monomial (-1) 0 (1 : K) * ((1 - monomial 1 0 (1 : K)) * (shiftZ 1 (qpochZPos 1) * qpochZNeg 1)) := by
          rw [hkey]; ring
    _ = -monomial (-1) 0 (1 : K) * JProd 1 := by
          have hJ1 := one_sub_mul_JDiv0 (1 : Kˣ)
          simp only [JDiv0, val_one, inv_one] at hJ1
          rw [hJ1]
lemma evalZPS_JProd_inv (a : Kˣ) :
    evalZPS a⁻¹ 0 (JProd (1 : Kˣ)) = -(pC ((a⁻¹ : Kˣ) : K) * evalZPS a 0 (JProd (1 : Kˣ))) := by
  have hflip : ∀ f : TS K, evalZPS a⁻¹ 0 f = evalZPS a 0 (flipZ f) := by
    intro f; classical ext n
    rw [evalZPS_coeff, evalZPS_coeff]
    let S := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    let S' := S.image Neg.neg
    rw [evalZCoeff_eq_sum a⁻¹ 0 f (n : ℤ) S
        (fun m hm => mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩),
      evalZCoeff_eq_sum a 0 (flipZ f) (n : ℤ) S'
        (fun m hm => by
          rw [flipZ_coeff] at hm
          exact mem_image.2 ⟨-m, mem_image.2 ⟨(-m, (n : ℤ)),
            (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩, by ring⟩)]
    symm
    rw [sum_image (by intro x _ y _ h; exact neg_inj.1 h)]
    refine sum_congr rfl fun m _ => ?_
    simp [flipZ_coeff, zpow_neg]
  rw [hflip, flipZ_JProd_one]
  have hmin1 : 0 ≤ (-monomial (-1) 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m n h => by
      by_contra hlt; apply h
      change -(if m = -1 /\ n = 0 then (1 : K) else 0) = 0
      rw [if_neg (by omega), neg_zero]
  rw [evalZPS_mul a 0 hmin1 (JProd_minSlope_zero 1), <- neg_mul]
  congr 1
  ext n
  rw [evalZPS_coeff, evalZCoeff_eq_sum a 0 _ (n : ℤ) {-1}]
  . rw [sum_singleton, neg_coeff, zpow_neg, zpow_one]
    by_cases hn : n = 0
    . subst hn; simp [monomial]
    . rw [map_neg, coeff_C, if_neg hn, neg_zero]
      change -(if (-1 : ℤ) = -1 /\ (n : ℤ) = 0 then (1 : K) else 0) * ((a⁻¹ : Kˣ) : K) = 0
      rw [if_neg (by omega), neg_zero, zero_mul]
  . intro m hm
    rw [mem_singleton]; by_contra hne
    exact hm (by change -(if m = -1 /\ _ then (1 : K) else 0) = 0; rw [if_neg (fun h => hne h.1), neg_zero])
lemma evalZPS_one_JProd_one : evalZPS (1 : Kˣ) 0 (JProd (1 : Kˣ)) = 0 := by
  rw [<- one_sub_mul_JDiv0 (1 : Kˣ), val_one]
  have hmin1 : 0 ≤ (1 - monomial 1 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m n h => by
      by_contra hlt; apply h
      rw [sub_coeff]; change (if m = 0 /\ n = 0 then (1 : K) else 0) - (if m = 1 /\ n = 0 then 1 else 0) = 0
      rw [if_neg (by omega), if_neg (by omega), sub_zero]
  rw [evalZPS_mul (1 : Kˣ) 0 hmin1 (JDiv0_minSlope_zero 1)]
  have h0 : evalZPS (1 : Kˣ) 0 (1 - monomial 1 0 (1 : K)) = 0 := by
    ext n; rw [evalZPS_coeff, map_zero, evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) {0, 1}]
    . rw [sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      simp only [zpow_zero, zpow_one, val_one, mul_one, mul_zero, sub_zero, sub_coeff]
      by_cases hn : n = 0
      . subst hn; change ((1 : K) - 0) + (0 - 1) = 0; ring
      . change ((if (0:ℤ)=0 /\ (n:ℤ)=0 then (1:K) else 0) - (if (0:ℤ)=1 /\ (n:ℤ)=0 then 1 else 0)) +
          ((if (1:ℤ)=0 /\ (n:ℤ)=0 then 1 else 0) - (if (1:ℤ)=1 /\ (n:ℤ)=0 then 1 else 0)) = 0
        simp [hn]
    . intro m hm; by_contra hnot
      have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
      have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
      rw [sub_coeff] at hm
      exact hm (by change (if m = 0 /\ _ then (1:K) else 0) - (if m = 1 /\ _ then 1 else 0) = 0; simp [hm0, hm1])
  rw [h0, zero_mul]
lemma evalZPS_one_shiftZ1_qpochZPos :
    evalZPS (1 : Kˣ) 0 (shiftZ 1 (qpochZPos (1 : K))) = eulerProd (K := K) := by
  ext n
  rw [evalZPS_coeff, eulerProd, infProdPS_coeff_eq (eulerProd_cond (K := K)) (lt_succ_self n)]
  have hfin : ∀ M : ℕ, evalZPS (1 : Kˣ) 0 (shiftZ 1 (qpochZPosFin (1 : K) M)) =
      ∏ k ∈ range (M + 1), if k = 0 then (1 : PS K) else 1 - X ^ k := by
    intro M; induction M with
    | zero =>
      simp only [qpochZPosFin, range_zero, prod_empty, Nat.zero_add,
        prod_range_one, ↓reduceIte, shiftZ_one]
      ext t; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : Kˣ) 0 1 (t : ℤ) {0}, sum_singleton,
        zpow_zero, val_one, mul_one, mul_zero, sub_zero, coeff_one]
      . by_cases ht : t = 0
        . subst ht; change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) = 1; simp
        . rw [if_neg ht]; change (if (0 : ℤ) = 0 /\ (t : ℤ) = 0 then (1 : K) else 0) = 0; simp [ht]
      . intro m hm; rw [mem_singleton]; by_contra hne
        exact hm (by change (if m = 0 /\ _ then (1 : K) else 0) = 0; simp [hne])
    | succ M ih =>
      have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
        prod_range_succ _ M
      rw [hstep, shiftZ_mul]
      have hminA : 0 ≤ (shiftZ 1 (qpochZPosFin (1 : K) M)).minSlope 0 :=
        minSlope_nonneg_of_support fun a b hab => by
          rw [shiftZ_coeff] at hab; obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) M hab
          have : 0 ≤ a * (a - 1) := by
            by_cases h0 : a = 0
            . simp [h0]
            . have : 1 ≤ a := by omega
              nlinarith
          omega
      have hminB : 0 ≤ (shiftZ 1 (1 - monomial 1 (M : ℤ) (1 : K))).minSlope 0 :=
        minSlope_nonneg_of_support fun a b hab => by
          rw [shiftZ_sub, shiftZ_one, shiftZ_monomial, sub_coeff] at hab
          by_contra hlt; apply hab
          change (if a = 0 /\ b = 0 then (1 : K) else 0) - (if a = 1 /\ b = (M : ℤ) + 1 * 1 then 1 else 0) = 0
          rw [if_neg (by omega), if_neg (by omega), sub_zero]
      rw [evalZPS_mul (1 : Kˣ) 0 hminA hminB, ih, prod_range_succ _ (M + 1), if_neg (Nat.succ_ne_zero M)]
      congr 1
      rw [shiftZ_sub, shiftZ_one, shiftZ_monomial]
      ext t; rw [evalZPS_coeff, map_sub, coeff_one, coeff_X_pow]
      rw [evalZCoeff_eq_sum (1 : Kˣ) 0 _ (t : ℤ) {0, 1}, sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      . simp only [zpow_zero, zpow_one, val_one, mul_one, mul_zero, sub_zero, sub_coeff]
        have h0 : (1 : TS K).coeff 0 (t : ℤ) - (monomial 1 ((M : ℤ) + 1) (1 : K)).coeff 0 (t : ℤ) =
            if t = 0 then 1 else 0 := by
          by_cases ht : t = 0
          . subst ht; change (1 : K) - 0 = 1; ring
          . rw [if_neg ht]
            change (if (0:ℤ)=0 /\ (t:ℤ)=0 then (1:K) else 0) - (if (0:ℤ)=1 /\ (t:ℤ)=(M:ℤ)+1 then 1 else 0) = 0
            simp [ht]
        have h1 : (1 : TS K).coeff 1 (t : ℤ) - (monomial 1 ((M : ℤ) + 1) (1 : K)).coeff 1 (t : ℤ) =
            -(if t = M + 1 then (1 : K) else 0) := by
          by_cases ht : t = M + 1
          . subst ht; rw [if_pos rfl]
            change (if (1:ℤ)=0 /\ ((M+1:ℕ):ℤ)=0 then (1:K) else 0) -
              (if (1:ℤ)=1 /\ ((M+1:ℕ):ℤ)=(M:ℤ)+1 then 1 else 0) = -1
            have : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; ring
            rw [if_neg (by norm_num), if_pos ⟨rfl, this⟩]; ring
          . rw [if_neg ht, neg_zero]
            change (if (1:ℤ)=0 /\ (t:ℤ)=0 then (1:K) else 0) - (if (1:ℤ)=1 /\ (t:ℤ)=(M:ℤ)+1 then 1 else 0) = 0
            have : (t : ℤ) ≠ (M : ℤ) + 1 := by omega
            rw [if_neg (by norm_num), if_neg (fun h => this h.2), sub_zero]
        rw [h0, h1]; ring
      . intro m hm; by_contra hnot
        have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
        have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
        rw [sub_coeff] at hm
        exact hm (by change (if m = 0 /\ _ then (1:K) else 0) - (if m = 1 /\ _ then 1 else 0) = 0; simp [hm0, hm1])
  rw [<- hfin n, evalZPS_coeff]
  let S : Finset ℤ := Icc 0 (n : ℤ)
  rw [evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) S, evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) S]
  . refine sum_congr rfl fun m hm => ?_
    have hm' := mem_Icc.1 hm
    simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, shiftZ_coeff]
    by_cases hm0 : m = 0
    . subst hm0; simp only [mul_zero, sub_zero]
      have h1 : (qpochZPos (1 : K)).coeff 0 (n : ℤ) = (qpochZPosFin (1 : K) (n + 1)).coeff 0 (n : ℤ) :=
        qpochZPos_coeff_eq (1 : K) (by omega)
      have h2 : (qpochZPosFin (1 : K) (n + 1)).coeff 0 (n : ℤ) = (qpochZPosFin (1 : K) n).coeff 0 (n : ℤ) := by
        have hstep : qpochZPosFin (1 : K) (n + 1) = qpochZPosFin 1 n * (1 - monomial 1 (n : ℤ) 1) :=
          prod_range_succ _ n
        rw [hstep, mul_sub, mul_one, mul_comm _ (monomial 1 (n : ℤ) 1), sub_coeff, monomial_mul_coeff]
        have hneg : (qpochZPosFin (1 : K) n).coeff (-1) 0 = 0 := by
          by_contra hne; have := (qpochZPosFin_support (1 : K) n hne).1; omega
        rw [zero_sub, sub_self, hneg, mul_zero, sub_zero]
      rw [h1, h2]
    . exact qpochZPos_coeff_eq (1 : K) (by omega)
  . intro m hm; rw [shiftZ_coeff] at hm
    obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) n hm
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      . simp [h0]
      . have : 1 ≤ m := by omega
        nlinarith
    exact mem_Icc.2 ⟨h1, by omega⟩
  . intro m hm; rw [shiftZ_coeff] at hm
    obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      . simp [h0]
      . have : 1 ≤ m := by omega
        nlinarith
    exact mem_Icc.2 ⟨h1, by omega⟩
lemma evalZPS_one_JDiv0_one : evalZPS (1 : Kˣ) 0 (JDiv0 (1 : Kˣ)) = eulerProd (K := K) ^ 2 := by
  have hmin1 : 0 ≤ (shiftZ 1 (qpochZPos (1 : K))).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      rw [shiftZ_coeff] at hab; obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hab
      have : 0 ≤ a * (a - 1) := by
        by_cases h0 : a = 0
        . simp [h0]
        . have : 1 ≤ a := by omega
          nlinarith
      omega
  have hmin2 : 0 ≤ (qpochZNeg (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      obtain ⟨h1, h3⟩ := qpochZNeg_support (1 : K) hab
      have : 0 ≤ (-a) * (-a + 1) := by nlinarith
      omega
  have hflip : evalZPS (1 : Kˣ) 0 (qpochZNeg (1 : K)) = evalZPS (1 : Kˣ) 0 (shiftZ 1 (qpochZPos (1 : K))) := by
    unfold qpochZNeg
    classical ext n; rw [evalZPS_coeff, evalZPS_coeff]
    let S := ((shiftZ 1 (qpochZPos (1 : K))).finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) (S.image Neg.neg),
      evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) S, sum_image (by intro x _ y _ h; omega)]
    . refine sum_congr rfl fun m _ => by simp [flipZ_coeff]
    . intro m hm
      exact mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩
    . intro m hm
      rw [flipZ_coeff] at hm
      exact mem_image.2 ⟨-m, mem_image.2 ⟨(-m, (n : ℤ)),
        (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩, by ring⟩
  rw [JDiv0, val_one, inv_one, val_one, evalZPS_mul (1 : Kˣ) 0 hmin1 hmin2,
    hflip, evalZPS_one_shiftZ1_qpochZPos, sq]
lemma evalZPS_one_deltaZ_JProd_one :
    evalZPS (1 : Kˣ) 0 (deltaZ (JProd (1 : Kˣ))) = -(eulerProd (K := K) ^ 2) := by
  have h1 : deltaZ (JProd (1 : Kˣ)) =
      -monomial 1 0 (1 : K) * JDiv0 1 + (1 - monomial 1 0 (1 : K)) * deltaZ (JDiv0 1) := by
    rw [<- one_sub_mul_JDiv0 (1 : Kˣ), deltaZ_mul, deltaZ_sub, val_one, deltaZ_monomial]
    have hd1 : deltaZ (1 : TS K) = 0 := by
      apply eq_iff; intro m n; rw [deltaZ_coeff]
      by_cases h : m = 0
      . subst h; simp
      . have : (1 : TS K).coeff m n = 0 := by
          change (if m = 0 /\ n = 0 then (1 : K) else 0) = 0; simp [h]
        rw [this, mul_zero]; rfl
    rw [hd1]; simp [zero_sub]
  have hadd : ∀ f g : TS K, evalZPS (1 : Kˣ) 0 (f + g) = evalZPS (1 : Kˣ) 0 f + evalZPS (1 : Kˣ) 0 g := by
    intro f g; classical ext n; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff]
    let Sf := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    let Sg := (g.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    let S := Sf ∪ Sg
    rw [evalZCoeff_eq_sum (1 : Kˣ) 0 (f + g) (n : ℤ) S,
      evalZCoeff_eq_sum (1 : Kˣ) 0 f (n : ℤ) S, evalZCoeff_eq_sum (1 : Kˣ) 0 g (n : ℤ) S,
      <- sum_add_distrib]
    . refine sum_congr rfl fun m _ => by rw [add_coeff]; ring
    . intro m hm; exact mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
    . intro m hm; exact mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
    . intro m hm; simp only [add_coeff, zero_mul, sub_zero] at hm
      by_cases hf : f.coeff m (n : ℤ) ≠ 0
      . exact mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, hf⟩, rfl⟩)
      . push Not at hf
        have hg : g.coeff m (n : ℤ) ≠ 0 := fun h0 => hm (by rw [hf, h0, add_zero])
        exact mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, hg⟩, rfl⟩)
  rw [h1, hadd]
  have hminA : 0 ≤ (-monomial 1 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m n h => by
      by_contra hlt; apply h; change -(if m = 1 /\ n = 0 then (1 : K) else 0) = 0; simp [show n ≠ 0 by omega]
  have hminB : 0 ≤ (1 - monomial 1 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m n h => by
      by_contra hlt; apply h; rw [sub_coeff]
      change (if m = 0 /\ n = 0 then (1 : K) else 0) - (if m = 1 /\ n = 0 then 1 else 0) = 0
      simp [show n ≠ 0 by omega]
  have hminC : 0 ≤ (deltaZ (JDiv0 (1 : Kˣ))).minSlope 0 :=
    deltaZ_minSlope_zero fun m n h => le_trans (abs_nonneg m) (JDiv0_support 1 h).1
  rw [evalZPS_mul (1 : Kˣ) 0 hminA (JDiv0_minSlope_zero 1), evalZPS_mul (1 : Kˣ) 0 hminB hminC]
  have hzero : evalZPS (1 : Kˣ) 0 (1 - monomial 1 0 (1 : K)) = 0 := by
    ext n; rw [evalZPS_coeff, map_zero, evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) {0, 1},
      sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
    . simp only [zpow_zero, zpow_one, val_one, mul_one, mul_zero, sub_zero, sub_coeff]
      by_cases hn : n = 0
      . subst hn; change ((1 : K) - 0) + (0 - 1) = 0; ring
      . change ((if (0:ℤ)=0 /\ (n:ℤ)=0 then (1:K) else 0) - (if (0:ℤ)=1 /\ (n:ℤ)=0 then 1 else 0)) +
          ((if (1:ℤ)=0 /\ (n:ℤ)=0 then 1 else 0) - (if (1:ℤ)=1 /\ (n:ℤ)=0 then 1 else 0)) = 0
        simp [hn]
    . intro m hm; by_contra hnot
      have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
      have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
      rw [sub_coeff] at hm
      exact hm (by change (if m = 0 /\ _ then (1:K) else 0) - (if m = 1 /\ _ then 1 else 0) = 0; simp [hm0, hm1])
  have hm1 : evalZPS (1 : Kˣ) 0 (-monomial 1 0 (1 : K)) = -1 := by
    ext n; rw [evalZPS_coeff, map_neg, coeff_one, evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) {1},
      sum_singleton, zpow_one, val_one, mul_one, zero_mul, sub_zero, neg_coeff]
    . by_cases hn : n = 0
      . subst hn; simp [monomial]
      . rw [if_neg hn, neg_zero]; change -(if (1 : ℤ) = 1 /\ (n : ℤ) = 0 then (1 : K) else 0) = 0; simp [hn]
    . intro m hm; rw [mem_singleton]; by_contra hne
      exact hm (by change -(if m = 1 /\ _ then (1 : K) else 0) = 0; simp [hne])
  rw [hzero, zero_mul, add_zero, hm1, evalZPS_one_JDiv0_one, neg_one_mul]

lemma evalZPS_add (a : Kˣ) (f g : TS K) :
    evalZPS a 0 (f + g) = evalZPS a 0 f + evalZPS a 0 g := by
  classical ext n; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff]
  let Sf := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  let Sg := (g.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  let S := Sf ∪ Sg
  rw [evalZCoeff_eq_sum a 0 (f + g) (n : ℤ) S, evalZCoeff_eq_sum a 0 f (n : ℤ) S,
    evalZCoeff_eq_sum a 0 g (n : ℤ) S, <- sum_add_distrib]
  . refine sum_congr rfl fun m _ => by rw [add_coeff]; ring
  . intro m hm; exact mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
  . intro m hm; exact mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
  . intro m hm; simp only [add_coeff, zero_mul, sub_zero] at hm
    by_cases hf : f.coeff m (n : ℤ) ≠ 0
    . exact mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, hf⟩, rfl⟩)
    . push Not at hf
      have hg : g.coeff m (n : ℤ) ≠ 0 := fun h0 => hm (by rw [hf, h0, add_zero])
      exact mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, hg⟩, rfl⟩)
lemma evalZPS_sub (a : Kˣ) (f g : TS K) :
    evalZPS a 0 (f - g) = evalZPS a 0 f - evalZPS a 0 g := by
  have h1 : evalZPS a 0 (f - g) + evalZPS a 0 g = evalZPS a 0 f := by
    rw [<- evalZPS_add, sub_add_cancel]
  exact eq_sub_of_add_eq h1
lemma evalZPS_embedPS (a : Kˣ) (p : PS K) : evalZPS a 0 (embedPS p) = p := by
  classical ext n; rw [evalZPS_coeff, evalZCoeff_eq_sum a 0 (embedPS p) (n : ℤ) {0}]
  . simp [embedPS_coeff]
  . intro m hm; rw [mem_singleton]; by_contra hne
    exact hm (by rw [embedPS_coeff, if_neg (fun h => hne h.1)])
lemma embedPS_minSlope_zero (p : PS K) : 0 ≤ (embedPS p).minSlope 0 :=
  minSlope_nonneg_of_support fun m n h => by
    by_contra hlt; exact h (by rw [embedPS_coeff, if_neg (fun h' => hlt h'.2)])
lemma mul_support_nonneg {f g : TS K}
    (hf : ∀ m n, f.coeff m n ≠ 0 -> 0 ≤ n) (hg : ∀ m n, g.coeff m n ≠ 0 -> 0 ≤ n) :
    ∀ m n, (f * g).coeff m n ≠ 0 -> 0 ≤ n := by
  classical intro m n h
  change (mul f g).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (mul_support_finite f g m n).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨h1, h2⟩ := (mtf _).1 hp
  have := hf p.1 p.2 h1; have := hg (m - p.1) (n - p.2) h2; omega
variable {K : Type*} [CommRing K]
noncomputable def qpochPS (a : K) : PS K :=
  infProdPS (fun k => if k = 0 then 1 else 1 - pC a * X ^ k)
lemma qpochPS_cond (a : K) (k n : ℕ) (h : n < k) :
    pK n ((if k = 0 then (1 : PS K) else 1 - pC a * X ^ k) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  have hsub : (1 : PS K) - pC a * X ^ k - 1 = -(pC a * X ^ k) := by ring
  rw [hsub, map_neg, coeff_C_mul, coeff_X_pow, if_neg (ne_of_lt h), mul_zero, neg_zero]
lemma qpochPS_one : qpochPS (1 : K) = eulerProd (K := K) := by
  unfold qpochPS eulerProd; congr 1; funext k; split_ifs <;> simp
lemma qpochPS_constantCoeff (a : K) : constantCoeff (qpochPS a) = 1 := by
  rw [<- coeff_zero_eq_constantCoeff, qpochPS, infProdPS_coeff_eq (qpochPS_cond a) Nat.zero_lt_one]
  simp
noncomputable def qpochPSFin (a : K) (m : ℕ) : PS K :=
  ∏ j ∈ range m, (1 - pC a * X ^ (j + 1))
lemma qpochPSFin_succ (a : K) (m : ℕ) :
    qpochPSFin a (m + 1) = qpochPSFin a m * (1 - pC a * X ^ (m + 1)) :=
  prod_range_succ _ m
lemma qpochPSFin_coeff_eq_qpochPS (a : K) {n M : ℕ} (hM : n < M) :
    pK n (qpochPSFin a M) = pK n (qpochPS a) := by
  rw [qpochPS, infProdPS_coeff_eq (qpochPS_cond a) (N := M + 1) (by omega),
    Finset.prod_range_succ', if_pos rfl, mul_one, qpochPSFin]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

open ThetaSeries
variable {K : Type*} [CommRing K]
lemma JDiv0_support_sq (c : Kˣ) {m n : ℤ} (h : (JDiv0 c).coeff m n ≠ 0) :
    m * m ≤ 2 * n := by
  classical
  change (mul (shiftZ 1 (qpochZPos (c : K))) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (mul_support_finite (shiftZ 1 (qpochZPos (c : K)))
      (qpochZNeg ((c⁻¹ : Kˣ) : K)) m n).toFinset,
      (shiftZ 1 (qpochZPos (c : K))).coeff p.1 p.2 *
        (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (mtf _).1 hp
  rw [shiftZ_coeff] at hf
  obtain ⟨ha1, hb1⟩ := qpochZPos_support (c : K) hf
  obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
  have h1 : p.1 * p.1 ≤ 2 * p.2 := by
    have h2 : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
      rcases tri_even_dvd p.1 with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
    linarith
  have h2 : (m - p.1) * (m - p.1) ≤ 2 * (n - p.2) := by
    have he : (-(m - p.1)) * (-(m - p.1) + 1) = 2 * ((-(m - p.1)) * (-(m - p.1) + 1) / 2) := by
      rcases tri_even_dvd (-(m - p.1) + 1) with ⟨t, ht⟩
      have : -(m - p.1) + 1 - 1 = -(m - p.1) := by ring
      rw [this] at ht
      have hcomm : (-(m - p.1)) * (-(m - p.1) + 1) = 2 * t := by linarith
      rw [hcomm, mul_ediv_cancel_left _ (by norm_num)]
    nlinarith
  have hcross : 2 * p.1 * (m - p.1) ≤ 0 := by nlinarith
  nlinarith
lemma JDiv_support_sq (c : Kˣ) (n m k : ℤ) (h : (JDiv c n).coeff m k ≠ 0) :
    (m - n) * (m - n) + 2 * n * (m - n) + n * (n - 1) ≤ 2 * k := by
  unfold JDiv at h
  rw [monomial_mul_coeff, shiftZ_coeff] at h
  have hnz : (JDiv0 c).coeff (m - n) (k - n * (n - 1) / 2 - n * (m - n)) ≠ 0 :=
    fun h0 => h (by simp [h0])
  have hsq := JDiv0_support_sq c hnz
  have htri : n * (n - 1) = 2 * (n * (n - 1) / 2) := by
    rcases tri_even_dvd n with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
  linarith
lemma scaleZ_JDiv0 (c : Kˣ) : scaleZ c (JDiv0 (1 : Kˣ)) = JDiv0 c := by
  have h1 := congrArg (scaleZHom c) (one_sub_mul_JDiv0 (1 : Kˣ))
  rw [map_mul, map_sub, map_one] at h1
  have hsc : scaleZ c (monomial 1 0 (1 : K)) = monomial 1 0 (c : K) := by
    rw [scaleZ_monomial]; simp
  change (1 - scaleZ c (monomial 1 0 (1 : K))) * scaleZ c (JDiv0 1) = scaleZ c (JProd 1) at h1
  rw [hsc, scaleZ_JProd, <- one_sub_mul_JDiv0 c] at h1
  have hdiff : (1 - monomial 1 0 (c : K)) * (scaleZ c (JDiv0 1) - JDiv0 c) = 0 := by
    rw [mul_sub, h1, sub_self]
  exact sub_eq_zero.1 (one_sub_monomial_mul_eq_zero (a := 1) (b := 0) (by norm_num) (c : K) hdiff)
lemma evalZCoeff_monomial_mul (a : Kˣ) (d s : ℤ) (r : K) (f : TS K) (k : ℤ) :
    evalZCoeff a 0 (monomial d s r * f) k =
      r * ((a ^ d : Kˣ) : K) * evalZCoeff a 0 f (k - s) := by
  classical
  let S := (f.finite_below 0 (k - s)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum a 0 (monomial d s r * f) k (S.image (· + d))
      (fun m hm => by
        simp only [zero_mul, sub_zero, monomial_mul_coeff] at hm
        have hnz : f.coeff (m - d) (k - s) ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
        exact mem_image.2 ⟨m - d, mem_image.2 ⟨(m - d, k - s),
          (mtf _).2 ⟨by simp, hnz⟩, rfl⟩, by ring⟩),
    evalZCoeff_eq_sum a 0 f (k - s) S
      (fun m hm => mem_image.2 ⟨(m, k - s), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩),
    sum_image (by intro x _ y _ h; linarith), mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [zero_mul, sub_zero, monomial_mul_coeff, add_sub_cancel_right, zpow_add, val_mul]
  ring
lemma evalZCoeff_JDiv_self (c : Kˣ) (n k : ℤ) :
    evalZCoeff c⁻¹ 0 (JDiv c n) k =
      if n = 0 then (if 0 ≤ k then pK k.toNat (eulerProd (K := K) ^ 2) else 0) else 0 := by
  by_cases hn : n = 0
  . subst hn; rw [if_pos rfl]
    have h0 : JDiv c 0 = JDiv0 c := by
      unfold JDiv; simp [shiftZ_zero]; change monomial 0 0 1 * JDiv0 c = JDiv0 c; exact one_mul _
    rw [h0]
    by_cases hk : 0 ≤ k
    . lift k to ℕ using hk
      rw [if_pos (natCast_nonneg k), toNat_natCast, <- evalZPS_coeff, <- scaleZ_JDiv0 c,
        evalZPS_scaleZ, mul_inv_cancel, evalZPS_one_JDiv0_one]
    . rw [if_neg hk]; classical
      rw [evalZCoeff_eq_sum c⁻¹ 0 (JDiv0 c) k ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        have := le_trans (abs_nonneg m) (JDiv0_support c hm).1; omega
  . rw [if_neg hn]
    have hJ0 : ∀ j : ℤ, evalZCoeff c⁻¹ 0 (JProd c) j = 0 := by
      intro j
      by_cases hj : 0 ≤ j
      . lift j to ℕ using hj
        rw [<- evalZPS_coeff, <- scaleZ_JProd c, evalZPS_scaleZ, mul_inv_cancel, evalZPS_one_JProd_one, map_zero]
      . classical rw [evalZCoeff_eq_sum c⁻¹ 0 (JProd c) j ∅]
        . simp
        . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg c hm) hj
    have hstep : ∀ j : ℤ, evalZCoeff c⁻¹ 0 (JDiv c n) j = evalZCoeff c⁻¹ 0 (JDiv c n) (j - n) := by
      intro j
      have h1 := congrArg (fun g => evalZCoeff c⁻¹ 0 g j) (one_sub_mul_JDiv c n)
      rw [sub_mul, one_mul, hJ0 j] at h1
      have hsub : evalZCoeff c⁻¹ 0 (JDiv c n - monomial 1 n (c : K) * JDiv c n) j =
          evalZCoeff c⁻¹ 0 (JDiv c n) j - evalZCoeff c⁻¹ 0 (monomial 1 n (c : K) * JDiv c n) j := by
        classical
        let f1 := JDiv c n
        let f2 := monomial 1 n (c : K) * JDiv c n
        let S := ((f1.finite_below 0 j).toFinset ∪ (f2.finite_below 0 j).toFinset).image Prod.fst
        rw [evalZCoeff_eq_sum c⁻¹ 0 (f1 - f2) j S, evalZCoeff_eq_sum c⁻¹ 0 f1 j S,
          evalZCoeff_eq_sum c⁻¹ 0 f2 j S, <- sum_sub_distrib]
        . refine sum_congr rfl fun m _ => by rw [sub_coeff]; ring
        . intro m hm; exact mem_image.2 ⟨(m, j), mem_union_right _ ((mtf _).2 ⟨by simp, by simpa using hm⟩), rfl⟩
        . intro m hm; exact mem_image.2 ⟨(m, j), mem_union_left _ ((mtf _).2 ⟨by simp, by simpa using hm⟩), rfl⟩
        . intro m hm; simp only [sub_coeff, zero_mul, sub_zero] at hm
          by_cases h1' : f1.coeff m j ≠ 0
          . exact mem_image.2 ⟨(m, j), mem_union_left _ ((mtf _).2 ⟨by simp, h1'⟩), rfl⟩
          . push Not at h1'
            have h2' : f2.coeff m j ≠ 0 := fun h0 => hm (by rw [h1', h0, sub_zero])
            exact mem_image.2 ⟨(m, j), mem_union_right _ ((mtf _).2 ⟨by simp, h2'⟩), rfl⟩
      rw [hsub, evalZCoeff_monomial_mul, zpow_one, Units.mul_inv, one_mul] at h1
      exact sub_eq_zero.1 h1
    have hlow : ∀ j : ℤ, j < (JDiv c n).minSlope 0 -> evalZCoeff c⁻¹ 0 (JDiv c n) j = 0 := by
      intro j hj; classical
      rw [evalZCoeff_eq_sum c⁻¹ 0 (JDiv c n) j ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        have := (JDiv c n).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
    have hstep_abs : ∀ j : ℤ, evalZCoeff c⁻¹ 0 (JDiv c n) j = evalZCoeff c⁻¹ 0 (JDiv c n) (j - |n|) := by
      intro j
      by_cases hpos : 0 < n
      . rw [abs_of_pos hpos]; exact hstep j
      . have hneg : n < 0 := lt_of_le_of_ne (not_lt.1 hpos) hn
        rw [abs_of_neg hneg]
        have := (hstep (j + n)).symm
        have hsub : j + n - n = j := by ring
        have hadd : j - -n = j + n := by ring
        rw [hsub] at this; rwa [hadd]
    have hiter : ∀ t : ℕ, evalZCoeff c⁻¹ 0 (JDiv c n) k = evalZCoeff c⁻¹ 0 (JDiv c n) (k - (t : ℤ) * |n|) := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [ih, hstep_abs]; congr 1; push_cast; ring
    let t : ℕ := (max 0 (k - (JDiv c n).minSlope 0 + 1)).toNat
    rw [hiter t]
    apply hlow
    have h1 : 1 ≤ |n| := by
      have : 0 < |n| := abs_pos.2 hn; omega
    have ht : k - (JDiv c n).minSlope 0 + 1 ≤ (t : ℤ) := by dsimp [t]; omega
    nlinarith
noncomputable def theta3Z (d : ℤ) (w₀ : Kˣ) (t : ℤ) : TS K where
  coeff := fun m k =>
    let B : ℤ := |k| + |t| + 2
    ∑ n ∈ Icc (-B) B,
      if m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
      then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0
  finite_below := fun r N => by
    let C0 : ℤ := |2 * t + 1 + 2 * r * d| + 2 * |N| + 4
    let S : Finset (ℤ × ℤ) :=
      (Icc (-C0) C0).image fun n => (d * n, n * (3 * n + 1) / 2 + t * n)
    refine S.finite_toSet.subset ?_
    rintro ⟨m, k⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hex : ∃ n ∈ Icc (-(|k| + |t| + 2)) (|k| + |t| + 2),
        (if m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
          then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
    rcases hex with ⟨n, _, hn⟩
    have hmk : m = d * n /\ k = n * (3 * n + 1) / 2 + t * n := by
      by_contra h; exact hn (if_neg h)
    refine mem_coe.2 (mem_image.2 ⟨n, mem_Icc.2 (abs_le.1 ?_), Prod.ext hmk.1.symm hmk.2.symm⟩)
    by_contra hgt; push Not at hgt
    have h2 : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
      rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
      . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
        rw [this, mul_ediv_cancel_left _ (by norm_num)]
      . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
        rw [this, mul_ediv_cancel_left _ (by norm_num)]
    have hq : 3 * (|n| * |n|) + (2 * t + 1 + 2 * r * d) * n ≤ 2 * N := by
      rw [hmk.1, hmk.2] at hle
      have hsq : n * n = |n| * |n| := (abs_mul_abs_self n).symm
      linarith
    have hlin : -(|2 * t + 1 + 2 * r * d| * |n|) ≤ (2 * t + 1 + 2 * r * d) * n := by
      have := neg_abs_le ((2 * t + 1 + 2 * r * d) * n); rwa [abs_mul] at this
    have hbig : 2 ≤ |n| := by dsimp [C0] at hgt; linarith [abs_nonneg (2 * t + 1 + 2 * r * d), abs_nonneg N]
    have hbig2 : 2 * |N| + 4 ≤ 3 * |n| - |2 * t + 1 + 2 * r * d| := by
      dsimp [C0] at hgt; linarith [abs_nonneg (2 * t + 1 + 2 * r * d), abs_nonneg N]
    have hprod : 2 * (2 * |N| + 4) ≤ |n| * (3 * |n| - |2 * t + 1 + 2 * r * d|) := by
      nlinarith [abs_nonneg N]
    linarith [le_abs_self N, abs_nonneg N]
noncomputable def theta3 (w₀ : Kˣ) (t : ℤ) : TS K := theta3Z 0 w₀ t
lemma theta3Z_coeff_eq_sum (d : ℤ) (w₀ : Kˣ) (t m k B : ℤ) (hB : |k| + |t| + 2 ≤ B) :
    (theta3Z d w₀ t).coeff m k =
      ∑ n ∈ Icc (-B) B,
        if m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
        then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0 := by
  change ∑ n ∈ Icc (-(|k| + |t| + 2)) (|k| + |t| + 2), _ = _
  refine sum_subset (Icc_subset_Icc (by omega) hB) fun n _ hnot => ?_
  rw [if_neg]; rintro ⟨_, hk⟩
  apply hnot; refine mem_Icc.2 (abs_le.1 ?_)
  by_contra hgt; push Not at hgt
  have h2 : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
    rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
    . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
      rw [this, mul_ediv_cancel_left _ (by norm_num)]
    . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
      rw [this, mul_ediv_cancel_left _ (by norm_num)]
  have hsq : n * n = |n| * |n| := (abs_mul_abs_self n).symm
  have hlin : -(|2 * t + 1| * |n|) ≤ (2 * t + 1) * n := by
    have := neg_abs_le ((2 * t + 1) * n); rwa [abs_mul] at this
  have h2t : |2 * t + 1| ≤ 2 * |t| + 1 := by
    have := abs_add_le (2 * t) 1; rw [abs_mul] at this; norm_num at this; linarith
  have hbig : 2 ≤ |n| := by linarith [abs_nonneg k, abs_nonneg t]
  have hbig2 : 2 * |k| + 4 ≤ 3 * |n| - (2 * |t| + 1) := by linarith [abs_nonneg k, abs_nonneg t]
  have hprod : 2 * (2 * |k| + 4) ≤ |n| * (3 * |n| - (2 * |t| + 1)) := by nlinarith [abs_nonneg k]
  have hmul : |2 * t + 1| * |n| ≤ (2 * |t| + 1) * |n| := mul_le_mul_of_nonneg_right h2t (abs_nonneg n)
  linarith [le_abs_self k, abs_nonneg k]
lemma theta3Z_shiftZ (d : ℤ) (w₀ : Kˣ) (t s : ℤ) :
    shiftZ s (theta3Z d w₀ t) = theta3Z d w₀ (t + s * d) := by
  apply eq_iff; intro m k
  let B : ℤ := |k - s * m| + |k| + |t| + |t + s * d| + 4
  rw [shiftZ_coeff, theta3Z_coeff_eq_sum d w₀ t m (k - s * m) B (by dsimp [B]; linarith [abs_nonneg k, abs_nonneg (t + s * d)]),
    theta3Z_coeff_eq_sum d w₀ (t + s * d) m k B (by dsimp [B]; linarith [abs_nonneg (k - s * m), abs_nonneg t])]
  refine sum_congr rfl fun n _ => ?_
  have hiff : (m = d * n /\ k - s * m = n * (3 * n + 1) / 2 + t * n) ↔
      (m = d * n /\ k = n * (3 * n + 1) / 2 + (t + s * d) * n) := by
    constructor
    . rintro ⟨rfl, h⟩; exact ⟨rfl, by linarith⟩
    . rintro ⟨rfl, h⟩; exact ⟨rfl, by linarith⟩
  by_cases h : m = d * n /\ k = n * (3 * n + 1) / 2 + (t + s * d) * n
  . rw [if_pos (hiff.2 h), if_pos h]
  . rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
lemma theta3Z_step (d : ℤ) (w₀ : Kˣ) (t : ℤ) :
    theta3Z d w₀ (t - 3) = -(monomial d (t - 1) (w₀ : K) * theta3Z d w₀ t) := by
  apply eq_iff; intro m k
  let B : ℤ := |k| + |k - (t - 1)| + |t| + |t - 3| + 6
  rw [neg_coeff, monomial_mul_coeff,
    theta3Z_coeff_eq_sum d w₀ (t - 3) m k (B + 1) (by dsimp [B]; linarith [abs_nonneg (k - (t - 1)), abs_nonneg t]),
    theta3Z_coeff_eq_sum d w₀ t (m - d) (k - (t - 1)) B (by dsimp [B]; linarith [abs_nonneg k, abs_nonneg (t - 3)])]
  rw [mul_sum, <- sum_neg_distrib]
  symm
  rw [<- sum_subset (s₁ := (Icc (-B) B).image (· + 1)) (s₂ := Icc (-(B + 1)) (B + 1))]
  . rw [sum_image (by intro x _ y _ h; linarith)]
    refine sum_congr rfl fun n _ => ?_
    have htri : (n + 1) * (3 * (n + 1) + 1) / 2 + (t - 3) * (n + 1) =
        n * (3 * n + 1) / 2 + t * n + (t - 1) := by
      have h1 : (n + 1) * (3 * (n + 1) + 1) = n * (3 * n + 1) + 2 * (3 * n + 2) := by ring
      rw [h1, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]; ring
    have hiff : (m = d * (n + 1) /\ k = (n + 1) * (3 * (n + 1) + 1) / 2 + (t - 3) * (n + 1)) ↔
        (m - d = d * n /\ k - (t - 1) = n * (3 * n + 1) / 2 + t * n) := by
      rw [htri]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
    by_cases h : m - d = d * n /\ k - (t - 1) = n * (3 * n + 1) / 2 + t * n
    . rw [if_pos h, if_pos (hiff.2 h), zpow_add, zpow_one, val_mul]
      have hev : Even (n + 1) ↔ ¬ Even n := by
        rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
        . constructor
          . rintro ⟨s, hs⟩; omega
          . intro h'; exact absurd ⟨u, rfl⟩ h'
        . constructor
          . intro _ ⟨s, hs⟩; omega
          . intro _; exact ⟨u + 1, by ring⟩
      by_cases hn : Even n
      . rw [if_pos hn, if_neg (fun h' => hev.1 h' hn)]; ring
      . rw [if_neg hn, if_pos (hev.2 hn)]; ring
    . rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]; ring
  . intro x hx; rcases mem_image.1 hx with ⟨n, hn, rfl⟩
    have := mem_Icc.1 hn; exact mem_Icc.2 ⟨by omega, by omega⟩
  . intro x hx hnot; rw [if_neg]; rintro ⟨_, hk⟩
    apply hnot; refine mem_image.2 ⟨x - 1, mem_Icc.2 (abs_le.1 ?_), by ring⟩
    have h2 : x * (3 * x + 1) = 2 * (x * (3 * x + 1) / 2) := by
      rcases even_or_odd x with ⟨u, rfl⟩ | ⟨u, rfl⟩
      . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
        rw [this, mul_ediv_cancel_left _ (by norm_num)]
      . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
        rw [this, mul_ediv_cancel_left _ (by norm_num)]
    have hab : |x| ≤ |k| + |t - 3| + 2 := by
      by_contra hgt; push Not at hgt
      have hsq : x * x = |x| * |x| := (abs_mul_abs_self x).symm
      have hlin : -(|2 * (t - 3) + 1| * |x|) ≤ (2 * (t - 3) + 1) * x := by
        have := neg_abs_le ((2 * (t - 3) + 1) * x); rwa [abs_mul] at this
      have h2t : |2 * (t - 3) + 1| ≤ 2 * |t - 3| + 1 := by
        have := abs_add_le (2 * (t - 3)) 1; rw [abs_mul] at this; norm_num at this; linarith
      have hbig : 2 ≤ |x| := by linarith [abs_nonneg k, abs_nonneg (t - 3)]
      have hbig2 : 2 * |k| + 4 ≤ 3 * |x| - (2 * |t - 3| + 1) := by linarith [abs_nonneg k, abs_nonneg (t - 3)]
      have hprod : 2 * (2 * |k| + 4) ≤ |x| * (3 * |x| - (2 * |t - 3| + 1)) := by nlinarith [abs_nonneg k]
      have hmul : |2 * (t - 3) + 1| * |x| ≤ (2 * |t - 3| + 1) * |x| := mul_le_mul_of_nonneg_right h2t (abs_nonneg x)
      linarith [le_abs_self k, abs_nonneg k]
    have htri : |x - 1| ≤ |x| + 1 := by rw [abs_le]; constructor <;> linarith [le_abs_self x, neg_abs_le x]
    dsimp [B]; linarith [abs_nonneg (k - (t - 1)), abs_nonneg t]
noncomputable def STilde (c w₀ : Kˣ) (s : ℤ) : TS K where
  coeff := fun m k =>
    let B : ℤ := |k| + |s| + 2
    ∑ n ∈ Icc (-B) B,
      (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
        (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n)
  finite_below := fun r N => by
    let B0 : ℤ := 2 * |r| + |s| + |N| + 4
    let S : Finset (ℤ × ℤ) :=
      (Icc (-B0) B0) ×ˢ (Icc (-|s| * |s| - 2) (N + |r| * B0))
    refine S.finite_toSet.subset ?_
    rintro ⟨m, k⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hex : ∃ n ∈ Icc (-(|k| + |s| + 2)) (|k| + |s| + 2),
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
    rcases hex with ⟨n, _, hn⟩
    have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := fun h0 => hn (by simp [h0])
    have hsq := JDiv_support_sq c n m (k - n * (3 * n + 1) / 2 - s * n) hjnz
    have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
      rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
      . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
        rw [this, mul_ediv_cancel_left _ (by norm_num)]
      . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
        rw [this, mul_ediv_cancel_left _ (by norm_num)]
    have hmain : 3 * n * n + 2 * s * n + m * m ≤ 2 * k := by linarith
    have hns : -(|s| * |s|) ≤ 3 * n * n + 2 * s * n := by
      have : 0 ≤ (n + s) * (n + s) + 2 * n * n := by nlinarith [mul_self_nonneg (n + s), mul_self_nonneg n]
      have hs2 : s * s = |s| * |s| := (abs_mul_abs_self s).symm
      nlinarith
    have hm_bound : |m| ≤ B0 := by
      by_contra hgt; push Not at hgt
      have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
      have hrm : -(|r| * |m|) ≤ r * m := by
        have := neg_abs_le (r * m); rwa [abs_mul] at this
      have hq : |m| * (|m| - 2 * |r|) ≤ 2 * N + |s| * |s| := by nlinarith
      have h1 : |s| + |N| + 4 ≤ |m| - 2 * |r| := by dsimp [B0] at hgt; linarith
      have h2 : |s| + 4 ≤ |m| := by dsimp [B0] at hgt; linarith [abs_nonneg r, abs_nonneg N]
      have hprod : (|s| + 4) * (|s| + |N| + 4) ≤ |m| * (|m| - 2 * |r|) := by
        nlinarith [abs_nonneg s, abs_nonneg N]
      nlinarith [le_abs_self N, abs_nonneg s, abs_nonneg N]
    have hk_lo : -|s| * |s| - 2 ≤ k := by nlinarith [mul_self_nonneg m]
    have hk_hi : k ≤ N + |r| * B0 := by
      have hrm : -(|r| * |m|) ≤ r * m := by
        have := neg_abs_le (r * m); rwa [abs_mul] at this
      have hmul : |r| * |m| ≤ |r| * B0 := mul_le_mul_of_nonneg_left hm_bound (abs_nonneg r)
      linarith
    exact mem_coe.2 (mem_product.2 ⟨mem_Icc.2 (abs_le.1 hm_bound), mem_Icc.2 ⟨hk_lo, hk_hi⟩⟩)
lemma STilde_coeff_eq_sum (c w₀ : Kˣ) (s m k B : ℤ) (hB : |k| + |s| + 2 ≤ B) :
    (STilde c w₀ s).coeff m k =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) := by
  change ∑ n ∈ Icc (-(|k| + |s| + 2)) (|k| + |s| + 2), _ = _
  refine sum_subset (Icc_subset_Icc (by omega) hB) fun n _ hnot => ?_
  by_contra hne
  have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := fun h0 => hne (by simp [h0])
  have hsq := JDiv_support_sq c n m (k - n * (3 * n + 1) / 2 - s * n) hjnz
  have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
    rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
    . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
      rw [this, mul_ediv_cancel_left _ (by norm_num)]
    . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
      rw [this, mul_ediv_cancel_left _ (by norm_num)]
  have hmain : 3 * (|n| * |n|) + 2 * s * n ≤ 2 * k := by
    have hn2 : n * n = |n| * |n| := (abs_mul_abs_self n).symm
    nlinarith [mul_self_nonneg m]
  apply hnot; refine mem_Icc.2 (abs_le.1 ?_)
  by_contra hgt; push Not at hgt
  have hsn : -(2 * |s| * |n|) ≤ 2 * s * n := by
    have := neg_abs_le (2 * s * n); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
  have hbig : 2 ≤ |n| := by linarith [abs_nonneg k, abs_nonneg s]
  have hbig2 : 2 * |k| + 4 ≤ 3 * |n| - 2 * |s| := by linarith [abs_nonneg k, abs_nonneg s]
  have hprod : 2 * (2 * |k| + 4) ≤ |n| * (3 * |n| - 2 * |s|) := by nlinarith [abs_nonneg k]
  linarith [le_abs_self k, abs_nonneg k]
theorem STilde_shift (c w₀ : Kˣ) (s : ℤ) :
    -(monomial 1 (s - 1) ((c * w₀ : Kˣ) : K) * shiftZ 1 (STilde c w₀ s)) +
      monomial 3 0 ((c ^ 3 : Kˣ) : K) * STilde c w₀ s =
    -(JProd c * (theta3 w₀ (s - 3) + monomial 1 0 (c : K) * theta3 w₀ (s - 2) +
      monomial 2 0 ((c ^ 2 : Kˣ) : K) * theta3 w₀ (s - 1))) := by
  apply eq_iff; intro m k
  let B : ℤ := |k| + |k - (s - 1) - (m - 1)| + (|s| + 6) * (|s| + 6) + |m| + 20
  have hB_s : |s| ≤ (|s| + 6) * (|s| + 6) := by nlinarith [abs_nonneg s]
  have hL1 : (-(monomial 1 (s - 1) ((c * w₀ : Kˣ) : K) * shiftZ 1 (STilde c w₀ s))).coeff m k =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (-((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n))) := by
    rw [neg_coeff, monomial_mul_coeff, shiftZ_coeff,
      STilde_coeff_eq_sum c w₀ s (m - 1) (k - (s - 1) - 1 * (m - 1)) (B + 1)
        (by rw [one_mul]; dsimp [B]; linarith [abs_nonneg k, abs_nonneg m, hB_s])]
    rw [mul_sum, <- sum_neg_distrib]
    have hreidx : ∑ n ∈ Icc (-B) B,
          (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
            (-((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n))) =
        ∑ j ∈ (Icc (-B) B).image (· - 1),
          -(((((c * w₀ : Kˣ) : K)) * ((if Even j then (1 : K) else -1) * ((w₀ ^ j : Kˣ) : K) *
            (JDiv c j).coeff (m - 1) (k - (s - 1) - 1 * (m - 1) - j * (3 * j + 1) / 2 - s * j)))) := by
      rw [sum_image (by intro x _ y _ h; linarith)]
      refine sum_congr rfl fun n _ => ?_
      have hjd := congrArg (fun g : TS K => g.coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n))
        (shiftZ_JDiv c (n - 1))
      rw [sub_add_cancel, neg_coeff, monomial_mul_coeff, shiftZ_coeff] at hjd
      have hexp : k - n * (3 * n + 1) / 2 - (s - 3) * n - 0 - 1 * (m - 1) =
          k - (s - 1) - 1 * (m - 1) - (n - 1) * (3 * (n - 1) + 1) / 2 - s * (n - 1) := by
        have h1 : n * (3 * n + 1) = (n - 1) * (3 * (n - 1) + 1) + 2 * (3 * n - 1) := by ring
        have h2 : n * (3 * n + 1) / 2 = (n - 1) * (3 * (n - 1) + 1) / 2 + (3 * n - 1) := by
          rw [h1, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
        linarith
      rw [hexp] at hjd
      rw [<- hjd]
      have hw : ((w₀ ^ n : Kˣ) : K) = (w₀ : K) * ((w₀ ^ (n - 1) : Kˣ) : K) := by
        have : n = 1 + (n - 1) := by ring
        conv_lhs => rw [this, zpow_add, zpow_one, val_mul]
      have hev : Even (n - 1) ↔ ¬ Even n := by
        rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
        . constructor
          . rintro ⟨v, hv⟩; omega
          . intro h'; exact absurd ⟨u, rfl⟩ h'
        . constructor
          . intro _ ⟨v, hv⟩; omega
          . intro _; exact ⟨u, by ring⟩
      rw [hw, val_mul]
      by_cases hn : Even n
      . rw [if_pos hn, if_neg (fun h' => hev.1 h' hn)]; ring
      . rw [if_neg hn, if_pos (hev.2 hn)]; ring
    rw [hreidx]
    symm
    refine sum_subset (fun x hx => ?_) (fun j _ hnot => ?_)
    . rcases mem_image.1 hx with ⟨n, hn, rfl⟩
      have := mem_Icc.1 hn; exact mem_Icc.2 ⟨by omega, by omega⟩
    . by_contra hne
      have hjnz : (JDiv c j).coeff (m - 1) (k - (s - 1) - 1 * (m - 1) - j * (3 * j + 1) / 2 - s * j) ≠ 0 :=
        fun h0 => hne (by rw [h0, mul_zero, mul_zero, neg_zero])
      have hsq := JDiv_support_sq c j (m - 1) (k - (s - 1) - 1 * (m - 1) - j * (3 * j + 1) / 2 - s * j) hjnz
      have htri : j * (3 * j + 1) = 2 * (j * (3 * j + 1) / 2) := by
        rcases even_or_odd j with ⟨u, rfl⟩ | ⟨u, rfl⟩
        . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
        . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
      have hmain : 3 * (|j| * |j|) + 2 * s * j ≤ 2 * (k - (s - 1) - (m - 1)) := by
        have hj2 : j * j = |j| * |j| := (abs_mul_abs_self j).symm
        nlinarith [mul_self_nonneg (m - 1)]
      apply hnot; refine mem_image.2 ⟨j + 1, mem_Icc.2 (abs_le.1 ?_), by ring⟩
      have hab : |j| ≤ |k - (s - 1) - (m - 1)| + |s| + 2 := by
        by_contra hgt; push Not at hgt
        have hsn : -(2 * |s| * |j|) ≤ 2 * s * j := by
          have := neg_abs_le (2 * s * j); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
        have hbig : 2 ≤ |j| := by linarith [abs_nonneg (k - (s - 1) - (m - 1)), abs_nonneg s]
        have hbig2 : 2 * |k - (s - 1) - (m - 1)| + 4 ≤ 3 * |j| - 2 * |s| := by
          linarith [abs_nonneg (k - (s - 1) - (m - 1)), abs_nonneg s]
        have hprod : 2 * (2 * |k - (s - 1) - (m - 1)| + 4) ≤ |j| * (3 * |j| - 2 * |s|) := by
          nlinarith [abs_nonneg (k - (s - 1) - (m - 1))]
        linarith [le_abs_self (k - (s - 1) - (m - 1)), abs_nonneg (k - (s - 1) - (m - 1))]
      have htri1 : |j + 1| ≤ |j| + 1 := by have := abs_add_le j 1; simpa using this
      dsimp [B]; linarith [abs_nonneg k, abs_nonneg m, hB_s]
  have hL2 : (monomial 3 0 ((c ^ 3 : Kˣ) : K) * STilde c w₀ s).coeff m k =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (((c ^ 3 : Kˣ) : K) * (JDiv c n).coeff (m - 3) (k - n * (3 * n + 1) / 2 - s * n)) := by
    rw [monomial_mul_coeff, sub_zero,
      STilde_coeff_eq_sum c w₀ s (m - 3) k B
        (by dsimp [B]; linarith [abs_nonneg (k - (s - 1) - (m - 1)), abs_nonneg m, hB_s]),
      mul_sum]
    refine sum_congr rfl fun n _ => by ring
  have hterm : ∀ n : ℤ,
      -((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n)) +
        ((c ^ 3 : Kˣ) : K) * (JDiv c n).coeff (m - 3) (k - n * (3 * n + 1) / 2 - s * n) =
      -((JProd c).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n) +
        (c : K) * (JProd c).coeff (m - 1) (k - n * (3 * n + 1) / 2 - (s - 2) * n) +
        ((c ^ 2 : Kˣ) : K) * (JProd c).coeff (m - 2) (k - n * (3 * n + 1) / 2 - (s - 1) * n)) := by
    intro n
    have hpoly : (monomial 3 (3 * n) ((c ^ 3 : Kˣ) : K) - 1) * JDiv c n =
        -((1 + monomial 1 n (c : K) + monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K)) * JProd c) := by
      have hfac : monomial 3 (3 * n) ((c ^ 3 : Kˣ) : K) - 1 =
          -((1 + monomial 1 n (c : K) + monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K)) * (1 - monomial 1 n (c : K))) := by
        have hm1 : monomial 1 n (c : K) * monomial 1 n (c : K) = monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K) := by
          rw [monomial_mul_monomial, sq]; congr 1; ring
        have hm2 : monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K) * monomial 1 n (c : K) = monomial 3 (3 * n) ((c ^ 3 : Kˣ) : K) := by
          have hc : ((c ^ 2 : Kˣ) : K) * (c : K) = ((c ^ 3 : Kˣ) : K) := by rw [<- val_mul, <- pow_succ]
          rw [monomial_mul_monomial, hc]; congr 1; ring
        calc monomial 3 (3 * n) ((c ^ 3 : Kˣ) : K) - 1
            = monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K) * monomial 1 n (c : K) - 1 := by rw [hm2]
          _ = -((1 + monomial 1 n (c : K) + monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K)) * (1 - monomial 1 n (c : K))) := by
                have : (1 + monomial 1 n (c : K) + monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K)) * (1 - monomial 1 n (c : K)) =
                    1 - monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K) * monomial 1 n (c : K) +
                      (monomial 2 (2 * n) ((c ^ 2 : Kˣ) : K) - monomial 1 n (c : K) * monomial 1 n (c : K)) := by ring
                rw [this, hm1, sub_self, add_zero]; ring
      rw [hfac, neg_mul, mul_assoc, one_sub_mul_JDiv]
    have hcoeff := congrArg (fun g : TS K => g.coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n)) hpoly
    simp only [sub_mul, one_mul, add_mul, neg_coeff, sub_coeff, add_coeff, monomial_mul_coeff] at hcoeff
    have hsub : s * n - 3 * n = (s - 3) * n := by ring
    have he1 : k - n * (3 * n + 1) / 2 - (s - 3) * n - 3 * n = k - n * (3 * n + 1) / 2 - s * n := by ring
    have he2 : k - n * (3 * n + 1) / 2 - (s - 3) * n - n = k - n * (3 * n + 1) / 2 - (s - 2) * n := by ring
    have he3 : k - n * (3 * n + 1) / 2 - (s - 3) * n - 2 * n = k - n * (3 * n + 1) / 2 - (s - 1) * n := by ring
    rw [hsub, he1, he2, he3] at hcoeff
    calc -((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n)) +
          ((c ^ 3 : Kˣ) : K) * (JDiv c n).coeff (m - 3) (k - n * (3 * n + 1) / 2 - s * n)
        = ((c ^ 3 : Kˣ) : K) * (JDiv c n).coeff (m - 3) (k - n * (3 * n + 1) / 2 - s * n) -
          (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n) := by ring
      _ = _ := hcoeff
  have hmul_th : ∀ (a : ℤ) (r : K) (t : ℤ), |t| ≤ |s| + 3 ->
      (JProd c * (monomial a 0 r * theta3 w₀ t)).coeff m k =
        ∑ n ∈ Icc (-B) B,
          (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
            (r * (JProd c).coeff (m - a) (k - n * (3 * n + 1) / 2 - t * n)) := by
    intro a r t ht; classical
    have hcomm : JProd c * (monomial a 0 r * theta3 w₀ t) = theta3 w₀ t * (monomial a 0 r * JProd c) := by ring
    rw [hcomm]
    change (mul (theta3 w₀ t) (monomial a 0 r * JProd c)).coeff m k = _
    have hlow_f : ∀ n : ℤ, -((|t| + 1) * (|t| + 1)) ≤ n * (3 * n + 1) / 2 + t * n := by
      intro n
      have h2 : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
        rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
        . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
        . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
      have hge : 0 ≤ 3 * n * n + (2 * t + 1) * n + 2 * ((|t| + 1) * (|t| + 1)) := by
        have h1 : -(|2 * t + 1| * |n|) ≤ (2 * t + 1) * n := by
          have := neg_abs_le ((2 * t + 1) * n); rwa [abs_mul] at this
        have h2t : |2 * t + 1| ≤ 2 * |t| + 1 := by
          have := abs_add_le (2 * t) 1; rw [abs_mul] at this; norm_num at this; linarith
        have hnn : 0 ≤ (|n| - (|t| + 1)) * (|n| - (|t| + 1)) := mul_self_nonneg _
        have hn2 : n * n = |n| * |n| := (abs_mul_abs_self n).symm
        nlinarith [abs_nonneg n, abs_nonneg t]
      linarith
    let Kset : Finset ℤ := Icc (-((|t| + 1) * (|t| + 1))) k
    let T0 : Finset (ℤ × ℤ) := Kset.image fun y => (0, y)
    rw [mul_coeff_eq_sum (theta3 w₀ t) (monomial a 0 r * JProd c) m k T0]
    . rw [sum_image (by intro x _ y _ h; exact congrArg Prod.snd h)]
      have hth : ∀ y ∈ Kset, (theta3 w₀ t).coeff 0 y =
          ∑ n ∈ Icc (-B) B,
            if y = n * (3 * n + 1) / 2 + t * n
            then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0 := by
        intro y hy
        have hy' := mem_Icc.1 hy
        have hyabs : |y| ≤ |k| + (|t| + 1) * (|t| + 1) := by
          rw [abs_le]; exact ⟨by linarith [abs_nonneg k], by linarith [le_abs_self k, mul_self_nonneg (|t| + 1)]⟩
        have hyB : |y| + |t| + 2 ≤ B := by
          dsimp [B]
          have : (|t| + 1) * (|t| + 1) + |t| + 2 ≤ (|s| + 6) * (|s| + 6) := by nlinarith [abs_nonneg s, abs_nonneg t]
          linarith [abs_nonneg (k - (s - 1) - (m - 1)), abs_nonneg m]
        rw [theta3, theta3Z_coeff_eq_sum 0 w₀ t 0 y B hyB]
        refine sum_congr rfl fun n _ => by simp
      calc ∑ y ∈ Kset, (theta3 w₀ t).coeff 0 y * (monomial a 0 r * JProd c).coeff (m - 0) (k - y)
          = ∑ y ∈ Kset, ∑ n ∈ Icc (-B) B,
              (if y = n * (3 * n + 1) / 2 + t * n
                then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0) *
                (r * (JProd c).coeff (m - a) (k - y)) := by
              refine sum_congr rfl fun y hy => ?_
              rw [hth y hy, sum_mul, sub_zero, monomial_mul_coeff, sub_zero]
        _ = ∑ n ∈ Icc (-B) B, ∑ y ∈ Kset,
              (if y = n * (3 * n + 1) / 2 + t * n
                then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) * (r * (JProd c).coeff (m - a) (k - y)) else 0) := by
              rw [sum_comm]
              refine sum_congr rfl fun n _ => sum_congr rfl fun y _ => by split_ifs <;> ring
        _ = ∑ n ∈ Icc (-B) B,
              (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
                (r * (JProd c).coeff (m - a) (k - n * (3 * n + 1) / 2 - t * n)) := by
              refine sum_congr rfl fun n _ => ?_
              rw [Finset.sum_ite_eq']
              by_cases hmem : n * (3 * n + 1) / 2 + t * n ∈ Kset
              . rw [if_pos hmem]
                have : k - (n * (3 * n + 1) / 2 + t * n) = k - n * (3 * n + 1) / 2 - t * n := by ring
                rw [this]
              . rw [if_neg hmem]
                have hgt : k < n * (3 * n + 1) / 2 + t * n := by
                  by_contra hle; push Not at hle
                  exact hmem (mem_Icc.2 ⟨hlow_f n, hle⟩)
                have hj0 : (JProd c).coeff (m - a) (k - n * (3 * n + 1) / 2 - t * n) = 0 := by
                  by_contra hne; have := JProd_support_nonneg c hne; omega
                rw [hj0, mul_zero, mul_zero]
    . intro p hf hg
      rw [monomial_mul_coeff, sub_zero] at hg
      have hjnz : (JProd c).coeff (m - p.1 - a) (k - p.2) ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      have hkn : 0 ≤ k - p.2 := JProd_support_nonneg c hjnz
      have hth_nz : p.1 = 0 /\ -((|t| + 1) * (|t| + 1)) ≤ p.2 := by
        have hex : ∃ n ∈ Icc (-(|p.2| + |t| + 2)) (|p.2| + |t| + 2),
            (if p.1 = 0 * n /\ p.2 = n * (3 * n + 1) / 2 + t * n
              then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0) ≠ 0 := by
          by_contra hall; push Not at hall; exact hf (sum_eq_zero hall)
        rcases hex with ⟨n, _, hn⟩
        have hp : p.1 = 0 * n /\ p.2 = n * (3 * n + 1) / 2 + t * n := by by_contra h'; exact hn (if_neg h')
        exact ⟨by simpa using hp.1, hp.2 ▸ hlow_f n⟩
      exact mem_image.2 ⟨p.2, mem_Icc.2 ⟨hth_nz.2, by omega⟩, Prod.ext hth_nz.1.symm rfl⟩
  have hR0 := hmul_th 0 (1 : K) (s - 3) (by rw [abs_le]; constructor <;> linarith [le_abs_self s, neg_abs_le s])
  have hR1 := hmul_th 1 (c : K) (s - 2) (by rw [abs_le]; constructor <;> linarith [le_abs_self s, neg_abs_le s])
  have hR2 := hmul_th 2 ((c ^ 2 : Kˣ) : K) (s - 1) (by rw [abs_le]; constructor <;> linarith [le_abs_self s, neg_abs_le s])
  have hm0 : monomial 0 0 (1 : K) * theta3 w₀ (s - 3) = theta3 w₀ (s - 3) := one_mul _
  rw [hm0] at hR0
  rw [add_coeff, hL1, hL2, <- sum_add_distrib, mul_add, mul_add, neg_coeff, add_coeff, add_coeff,
    hR0, hR1, hR2, <- sum_add_distrib, <- sum_add_distrib, <- sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  have ht := hterm n
  calc (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (-((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n))) +
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (((c ^ 3 : Kˣ) : K) * (JDiv c n).coeff (m - 3) (k - n * (3 * n + 1) / 2 - s * n))
      = (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (-((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n)) +
            ((c ^ 3 : Kˣ) : K) * (JDiv c n).coeff (m - 3) (k - n * (3 * n + 1) / 2 - s * n)) := by ring
    _ = (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (-((JProd c).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n) +
            (c : K) * (JProd c).coeff (m - 1) (k - n * (3 * n + 1) / 2 - (s - 2) * n) +
            ((c ^ 2 : Kˣ) : K) * (JProd c).coeff (m - 2) (k - n * (3 * n + 1) / 2 - (s - 1) * n))) := by rw [ht]
    _ = _ := by rw [sub_zero, one_mul]; ring
lemma evalZCoeff_STilde_inv (c w₀ : Kˣ) (s k : ℤ) :
    evalZCoeff c⁻¹ 0 (STilde c w₀ s) k =
      if 0 ≤ k then pK k.toNat (eulerProd (K := K) ^ 2) else 0 := by
  classical
  let B : ℤ := |k| + |s| + 2
  let M : ℤ := |k| + |s| + 4
  let S : Finset ℤ := Icc (-M) M
  have hmemS : ∀ m : ℤ, (STilde c w₀ s).coeff m (k - 0 * m) ≠ 0 -> m ∈ S := by
    intro m hm; simp only [zero_mul, sub_zero] at hm
    have hex : ∃ n ∈ Icc (-B) B, (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
        (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (sum_eq_zero hall)
    rcases hex with ⟨n, _, hn⟩
    have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := fun h0 => hn (by simp [h0])
    have hsq := JDiv_support_sq c n m (k - n * (3 * n + 1) / 2 - s * n) hjnz
    have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
      rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
      . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
        rw [this, mul_ediv_cancel_left _ (by norm_num)]
      . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
        rw [this, mul_ediv_cancel_left _ (by norm_num)]
    have hmain : 3 * n * n + 2 * s * n + m * m ≤ 2 * k := by linarith
    have hns : -(|s| * |s|) ≤ 3 * n * n + 2 * s * n := by
      have : 0 ≤ (n + s) * (n + s) + 2 * n * n := by nlinarith [mul_self_nonneg (n + s), mul_self_nonneg n]
      have hs2 : s * s = |s| * |s| := (abs_mul_abs_self s).symm
      nlinarith
    have hm_le : |m| ≤ M := by
      by_contra hgt; push Not at hgt
      have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
      have h1 : |k| + |s| + 4 ≤ |m| := by dsimp [M] at hgt; linarith
      nlinarith [le_abs_self k, abs_nonneg k, abs_nonneg s]
    exact mem_Icc.2 (abs_le.1 hm_le)
  rw [evalZCoeff_eq_sum c⁻¹ 0 (STilde c w₀ s) k S hmemS]
  have hswap : ∑ m ∈ S, (STilde c w₀ s).coeff m (k - 0 * m) * (((c⁻¹ ^ m : Kˣ) : K)) =
      ∑ n ∈ Icc (-B) B, (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
        evalZCoeff c⁻¹ 0 (JDiv c n) (k - n * (3 * n + 1) / 2 - s * n) := by
    have h1 : ∑ m ∈ S, (STilde c w₀ s).coeff m (k - 0 * m) * (((c⁻¹ ^ m : Kˣ) : K)) =
        ∑ m ∈ S, ∑ n ∈ Icc (-B) B,
          (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
            ((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) * (((c⁻¹ ^ m : Kˣ) : K))) := by
      refine sum_congr rfl fun m _ => ?_
      rw [zero_mul, sub_zero, STilde_coeff_eq_sum c w₀ s m k B (le_refl B), sum_mul]
      refine sum_congr rfl fun n _ => by ring
    rw [h1, sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [<- mul_sum]
    congr 1
    rw [evalZCoeff_eq_sum c⁻¹ 0 (JDiv c n) (k - n * (3 * n + 1) / 2 - s * n) S]
    . refine sum_congr rfl fun m _ => by rw [zero_mul, sub_zero]
    . intro m hm
      simp only [zero_mul, sub_zero] at hm
      have hsq := JDiv_support_sq c n m (k - n * (3 * n + 1) / 2 - s * n) hm
      have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
        rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
        . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
        . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
      have hmain : 3 * n * n + 2 * s * n + m * m ≤ 2 * k := by linarith
      have hns : -(|s| * |s|) ≤ 3 * n * n + 2 * s * n := by
        have : 0 ≤ (n + s) * (n + s) + 2 * n * n := by nlinarith [mul_self_nonneg (n + s), mul_self_nonneg n]
        have hs2 : s * s = |s| * |s| := (abs_mul_abs_self s).symm
        nlinarith
      have hm_le : |m| ≤ M := by
        by_contra hgt; push Not at hgt
        have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
        have h1 : |k| + |s| + 4 ≤ |m| := by dsimp [M] at hgt; linarith
        nlinarith [le_abs_self k, abs_nonneg k, abs_nonneg s]
      exact mem_Icc.2 (abs_le.1 hm_le)
  rw [hswap]
  have h0mem : (0 : ℤ) ∈ Icc (-B) B := mem_Icc.2 ⟨by dsimp [B]; linarith [abs_nonneg k, abs_nonneg s],
    by dsimp [B]; linarith [abs_nonneg k, abs_nonneg s]⟩
  rw [sum_eq_single (0 : ℤ)]
  . rw [evalZCoeff_JDiv_self, if_pos rfl]; simp
  . intro n _ hn; rw [evalZCoeff_JDiv_self, if_neg hn, mul_zero]
  . intro hnot; exact absurd h0mem hnot
noncomputable def DObst (r : ℤ) : TS (LP ℤ) :=
  let b : (LP ℤ)ˣ := laurentT
  let Jb : PS (LP ℤ) := evalZPS b⁻¹ 0 (JProd 1)
  monomial (r - 2) 0 1 * embedPS Jb * theta3Z 2 b⁻¹ (r - 2) +
    -(monomial (-1) 0 1 * JProd b⁻¹ * theta3Z (-1) b⁻¹ (r - 2)) +
    monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1 * theta3Z (-1) (b ^ 2) (r - 2)
private lemma monomial_zero_one : monomial 0 0 (1 : K) = 1 := rfl
private lemma shiftZ_one_JProd_one_LP :
    shiftZ 1 (JProd (1 : (LP ℤ)ˣ)) = -(monomial (-1) 0 (1 : LP ℤ) * JProd 1) := by
  have h0 := JProd_shift (1 : (LP ℤ)ˣ); rw [val_one] at h0
  calc shiftZ 1 (JProd (1 : (LP ℤ)ˣ))
      = monomial (-1) 0 (1 : LP ℤ) * (monomial 1 0 (1 : LP ℤ) * shiftZ 1 (JProd 1)) := by
          rw [<- mul_assoc, monomial_mul_monomial, mul_one, show (-1 : ℤ) + 1 = 0 by norm_num,
            show (0 : ℤ) + 0 = 0 by norm_num, monomial_zero_one, one_mul]
    _ = monomial (-1) 0 (1 : LP ℤ) * (-JProd 1) := by rw [h0]
    _ = -(monomial (-1) 0 (1 : LP ℤ) * JProd 1) := by ring
lemma DObst_shift_1 :
    shiftZ 1 (DObst 1) = -(monomial (-1) (-1) (laurentT : LP ℤ) * DObst 0) := by
  let b : (LP ℤ)ˣ := laurentT
  have hJb : shiftZ 1 (embedPS (evalZPS b⁻¹ 0 (JProd (1 : (LP ℤ)ˣ)))) =
      embedPS (evalZPS b⁻¹ 0 (JProd 1)) := shiftZ_embedPS 1 _
  have hJ1 := shiftZ_one_JProd_one_LP
  have hJb' : shiftZ 1 (JProd b⁻¹) = -(monomial (-1) 0 (b : LP ℤ) * JProd b⁻¹) := by
    have h0 := JProd_shift b⁻¹
    calc shiftZ 1 (JProd b⁻¹) = monomial (-1) 0 (b : LP ℤ) *
            (monomial 1 0 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * shiftZ 1 (JProd b⁻¹)) := by
            rw [<- mul_assoc, monomial_mul_monomial, Units.mul_inv, show (-1 : ℤ) + 1 = 0 by norm_num,
              show (0 : ℤ) + 0 = 0 by norm_num, monomial_zero_one, one_mul]
      _ = monomial (-1) 0 (b : LP ℤ) * (-JProd b⁻¹) := by rw [h0]
      _ = -(monomial (-1) 0 (b : LP ℤ) * JProd b⁻¹) := by ring
  have hth1 : theta3Z 2 b⁻¹ 1 = -(monomial (-2) 0 (b : LP ℤ) * theta3Z 2 b⁻¹ (-2)) := by
    have hst := theta3Z_step (K := LP ℤ) 2 b⁻¹ 1
    rw [show (1 : ℤ) - 3 = -2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at hst
    calc theta3Z 2 b⁻¹ 1 = monomial (-2) 0 (b : LP ℤ) *
            (monomial 2 0 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * theta3Z 2 b⁻¹ 1) := by
            rw [<- mul_assoc, monomial_mul_monomial, Units.mul_inv, show (-2 : ℤ) + 2 = 0 by norm_num,
              show (0 : ℤ) + 0 = 0 by norm_num, monomial_zero_one, one_mul]
      _ = monomial (-2) 0 (b : LP ℤ) * (-theta3Z 2 b⁻¹ (-2)) := by rw [hst, neg_neg]
      _ = -(monomial (-2) 0 (b : LP ℤ) * theta3Z 2 b⁻¹ (-2)) := by ring
  dsimp only [DObst]
  rw [shiftZ_add, shiftZ_add, shiftZ_neg, shiftZ_mul, shiftZ_mul, shiftZ_mul, shiftZ_mul,
    shiftZ_mul, shiftZ_mul, shiftZ_monomial, shiftZ_monomial, shiftZ_monomial,
    hJb, hJ1, hJb', theta3Z_shiftZ, theta3Z_shiftZ, theta3Z_shiftZ]
  rw [show (1 : ℤ) - 2 + 1 * 2 = 1 by norm_num, show (1 : ℤ) - 2 + 1 * (-1) = -2 by norm_num,
    show (0 : ℤ) - 2 = -2 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, hth1]
  have hm1 : monomial (-1) (0 + 1 * -1) (1 : LP ℤ) * monomial (-2) 0 (b : LP ℤ) =
      monomial (-1) (-1) (b : LP ℤ) * monomial (-2) 0 1 := by
    rw [monomial_mul_monomial, monomial_mul_monomial]; congr 1; ring
  have hm2 : monomial (-1) (0 + 1 * -1) (1 : LP ℤ) * monomial (-1) 0 (b : LP ℤ) =
      monomial (-1) (-1) (b : LP ℤ) * monomial (-1) 0 1 := by
    rw [monomial_mul_monomial, monomial_mul_monomial]; congr 1; ring
  have hm3 : monomial (-1) (0 + 1 * -1) ((b ^ (-1 : ℤ) : (LP ℤ)ˣ) : LP ℤ) * monomial (-1) 0 1 =
      monomial (-1) (-1) (b : LP ℤ) *
        monomial (-1) 0 ((b ^ (-2 : ℤ) : (LP ℤ)ˣ) : LP ℤ) := by
    rw [monomial_mul_monomial, monomial_mul_monomial, mul_one]
    have hb : (b : LP ℤ) * ((b ^ (-2 : ℤ) : (LP ℤ)ˣ) : LP ℤ) =
        ((b ^ (-1 : ℤ) : (LP ℤ)ˣ) : LP ℤ) := by
      have : (b : (LP ℤ)ˣ) * b ^ (-2 : ℤ) = b ^ (-1 : ℤ) := by
        rw [show (-1 : ℤ) = 1 + (-2) by norm_num, zpow_add, zpow_one]
      exact congrArg Units.val this
    rw [hb]; congr 1
  calc monomial (-1) (0 + 1 * -1) 1 * embedPS (evalZPS b⁻¹ 0 (JProd 1)) * -(monomial (-2) 0 ↑b * theta3Z 2 b⁻¹ (-2)) +
        -(monomial (-1) (0 + 1 * -1) 1 * -(monomial (-1) 0 ↑b * JProd b⁻¹) * theta3Z (-1) b⁻¹ (-2)) +
        monomial (-1) (0 + 1 * -1) ↑(b ^ (-1 : ℤ)) * -(monomial (-1) 0 1 * JProd 1) * theta3Z (-1) (b ^ 2) (-2)
      = -((monomial (-1) (0 + 1 * -1) 1 * monomial (-2) 0 ↑b) * embedPS (evalZPS b⁻¹ 0 (JProd 1)) * theta3Z 2 b⁻¹ (-2) -
          (monomial (-1) (0 + 1 * -1) 1 * monomial (-1) 0 ↑b) * JProd b⁻¹ * theta3Z (-1) b⁻¹ (-2) +
          (monomial (-1) (0 + 1 * -1) ↑(b ^ (-1 : ℤ)) * monomial (-1) 0 1) * JProd 1 * theta3Z (-1) (b ^ 2) (-2)) := by ring
    _ = _ := by rw [hm1, hm2, hm3]; ring
lemma DObst_shift_2 :
    shiftZ 1 (DObst 2) = -(monomial (-1) (-1) (laurentT : LP ℤ) * DObst 1) := by
  let b : (LP ℤ)ˣ := laurentT
  have hJb : shiftZ 1 (embedPS (evalZPS b⁻¹ 0 (JProd (1 : (LP ℤ)ˣ)))) =
      embedPS (evalZPS b⁻¹ 0 (JProd 1)) := shiftZ_embedPS 1 _
  have hJ1 := shiftZ_one_JProd_one_LP
  have hJb' : shiftZ 1 (JProd b⁻¹) = -(monomial (-1) 0 (b : LP ℤ) * JProd b⁻¹) := by
    have h0 := JProd_shift b⁻¹
    calc shiftZ 1 (JProd b⁻¹) = monomial (-1) 0 (b : LP ℤ) *
            (monomial 1 0 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * shiftZ 1 (JProd b⁻¹)) := by
            rw [<- mul_assoc, monomial_mul_monomial, Units.mul_inv, show (-1 : ℤ) + 1 = 0 by norm_num,
              show (0 : ℤ) + 0 = 0 by norm_num, monomial_zero_one, one_mul]
      _ = monomial (-1) 0 (b : LP ℤ) * (-JProd b⁻¹) := by rw [h0]
      _ = -(monomial (-1) 0 (b : LP ℤ) * JProd b⁻¹) := by ring
  have hth2 : theta3Z 2 b⁻¹ 2 = -(monomial (-2) (-1) (b : LP ℤ) * theta3Z 2 b⁻¹ (-1)) := by
    have hst := theta3Z_step (K := LP ℤ) 2 b⁻¹ 2
    rw [show (2 : ℤ) - 3 = -1 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at hst
    calc theta3Z 2 b⁻¹ 2 = monomial (-2) (-1) (b : LP ℤ) *
            (monomial 2 1 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * theta3Z 2 b⁻¹ 2) := by
            rw [<- mul_assoc, monomial_mul_monomial, Units.mul_inv, show (-2 : ℤ) + 2 = 0 by norm_num,
              show (-1 : ℤ) + 1 = 0 by norm_num, monomial_zero_one, one_mul]
      _ = monomial (-2) (-1) (b : LP ℤ) * (-theta3Z 2 b⁻¹ (-1)) := by rw [hst, neg_neg]
      _ = -(monomial (-2) (-1) (b : LP ℤ) * theta3Z 2 b⁻¹ (-1)) := by ring
  dsimp only [DObst]
  rw [shiftZ_add, shiftZ_add, shiftZ_neg, shiftZ_mul, shiftZ_mul, shiftZ_mul, shiftZ_mul,
    shiftZ_mul, shiftZ_mul, shiftZ_monomial, shiftZ_monomial, shiftZ_monomial,
    hJb, hJ1, hJb', theta3Z_shiftZ, theta3Z_shiftZ, theta3Z_shiftZ]
  rw [show (2 : ℤ) - 2 + 1 * 2 = 2 by norm_num, show (2 : ℤ) - 2 + 1 * (-1) = -1 by norm_num,
    show (2 : ℤ) - 2 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, hth2]
  have hm1 : monomial 0 (0 + 1 * 0) (1 : LP ℤ) * monomial (-2) (-1) (b : LP ℤ) =
      monomial (-1) (-1) (b : LP ℤ) * monomial (-1) 0 1 := by
    rw [monomial_mul_monomial, monomial_mul_monomial]; congr 1; ring
  have hm2 : monomial (-1) (0 + 1 * -1) (1 : LP ℤ) * monomial (-1) 0 (b : LP ℤ) =
      monomial (-1) (-1) (b : LP ℤ) * monomial (-1) 0 1 := by
    rw [monomial_mul_monomial, monomial_mul_monomial]; congr 1; ring
  have hm3 : monomial (-1) (0 + 1 * -1) ((b ^ (0 : ℤ) : (LP ℤ)ˣ) : LP ℤ) * monomial (-1) 0 1 =
      monomial (-1) (-1) (b : LP ℤ) *
        monomial (-1) 0 ((b ^ (-1 : ℤ) : (LP ℤ)ˣ) : LP ℤ) := by
    rw [monomial_mul_monomial, monomial_mul_monomial, mul_one, zpow_zero, val_one]
    have hb : (b : LP ℤ) * ((b ^ (-1 : ℤ) : (LP ℤ)ˣ) : LP ℤ) = 1 := by
      rw [zpow_neg, zpow_one]; exact Units.mul_inv b
    rw [hb]; congr 1
  calc monomial 0 (0 + 1 * 0) 1 * embedPS (evalZPS b⁻¹ 0 (JProd 1)) * -(monomial (-2) (-1) ↑b * theta3Z 2 b⁻¹ (-1)) +
        -(monomial (-1) (0 + 1 * -1) 1 * -(monomial (-1) 0 ↑b * JProd b⁻¹) * theta3Z (-1) b⁻¹ (-1)) +
        monomial (-1) (0 + 1 * -1) ↑(b ^ (0 : ℤ)) * -(monomial (-1) 0 1 * JProd 1) * theta3Z (-1) (b ^ 2) (-1)
      = -((monomial 0 (0 + 1 * 0) 1 * monomial (-2) (-1) ↑b) * embedPS (evalZPS b⁻¹ 0 (JProd 1)) * theta3Z 2 b⁻¹ (-1) -
          (monomial (-1) (0 + 1 * -1) 1 * monomial (-1) 0 ↑b) * JProd b⁻¹ * theta3Z (-1) b⁻¹ (-1) +
          (monomial (-1) (0 + 1 * -1) ↑(b ^ (0 : ℤ)) * monomial (-1) 0 1) * JProd 1 * theta3Z (-1) (b ^ 2) (-1)) := by ring
    _ = _ := by rw [hm1, hm2, hm3]; ring
lemma DObst_shift_0 :
    shiftZ 1 (DObst 0) = monomial (-2) (-2) 1 * DObst 2 := by
  let b : (LP ℤ)ˣ := laurentT
  have hJb : shiftZ 1 (embedPS (evalZPS b⁻¹ 0 (JProd (1 : (LP ℤ)ˣ)))) =
      embedPS (evalZPS b⁻¹ 0 (JProd 1)) := shiftZ_embedPS 1 _
  have hJ1 := shiftZ_one_JProd_one_LP
  have hJb' : shiftZ 1 (JProd b⁻¹) = -(monomial (-1) 0 (b : LP ℤ) * JProd b⁻¹) := by
    have h0 := JProd_shift b⁻¹
    calc shiftZ 1 (JProd b⁻¹) = monomial (-1) 0 (b : LP ℤ) *
            (monomial 1 0 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * shiftZ 1 (JProd b⁻¹)) := by
            rw [<- mul_assoc, monomial_mul_monomial, Units.mul_inv, show (-1 : ℤ) + 1 = 0 by norm_num,
              show (0 : ℤ) + 0 = 0 by norm_num, monomial_zero_one, one_mul]
      _ = monomial (-1) 0 (b : LP ℤ) * (-JProd b⁻¹) := by rw [h0]
      _ = -(monomial (-1) 0 (b : LP ℤ) * JProd b⁻¹) := by ring
  have hthA : theta3Z (-1) b⁻¹ (-3) = -(monomial (-1) (-1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * theta3Z (-1) b⁻¹ 0) := by
    have h := theta3Z_step (K := LP ℤ) (-1) b⁻¹ 0
    rw [show (0 : ℤ) - 3 = -3 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num] at h; exact h
  have hthB : theta3Z (-1) (b ^ 2) (-3) = -(monomial (-1) (-1) ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) * theta3Z (-1) (b ^ 2) 0) := by
    have h := theta3Z_step (K := LP ℤ) (-1) (b ^ 2) 0
    rw [show (0 : ℤ) - 3 = -3 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num] at h; exact h
  dsimp only [DObst]
  rw [shiftZ_add, shiftZ_add, shiftZ_neg, shiftZ_mul, shiftZ_mul, shiftZ_mul, shiftZ_mul,
    shiftZ_mul, shiftZ_mul, shiftZ_monomial, shiftZ_monomial, shiftZ_monomial,
    hJb, hJ1, hJb', theta3Z_shiftZ, theta3Z_shiftZ, theta3Z_shiftZ]
  rw [show (0 : ℤ) - 2 + 1 * 2 = 0 by norm_num, show (0 : ℤ) - 2 + 1 * (-1) = -3 by norm_num,
    show (2 : ℤ) - 2 = 0 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num, hthA, hthB]
  have hm1 : monomial (-2) (0 + 1 * -2) (1 : LP ℤ) =
      monomial (-2) (-2) 1 * monomial 0 0 1 := by rw [monomial_mul_monomial]; congr 1; ring
  have hm2 : monomial (-1) (0 + 1 * -1) (1 : LP ℤ) * monomial (-1) 0 (b : LP ℤ) *
        monomial (-1) (-1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) =
      monomial (-2) (-2) 1 * monomial (-1) 0 1 := by
    rw [monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul, Units.mul_inv]; congr 1; ring
  have hm3 : monomial (-1) (0 + 1 * -1) ((b ^ (-2 : ℤ) : (LP ℤ)ˣ) : LP ℤ) *
        monomial (-1) 0 1 * monomial (-1) (-1) ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) =
      monomial (-2) (-2) 1 * monomial (-1) 0 ((b ^ (0 : ℤ) : (LP ℤ)ˣ) : LP ℤ) := by
    rw [monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial, mul_one, zpow_zero, val_one]
    have hb : ((b ^ (-2 : ℤ) : (LP ℤ)ˣ) : LP ℤ) *
        ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) = 1 := by
      have : b ^ (-2 : ℤ) * b ^ (2 : ℤ) = 1 := by rw [<- zpow_add]; simp
      exact congrArg Units.val this
    rw [hb]; congr 1; ring
  calc monomial (-2) (0 + 1 * -2) 1 * embedPS (evalZPS b⁻¹ 0 (JProd 1)) * theta3Z 2 b⁻¹ 0 +
        -(monomial (-1) (0 + 1 * -1) 1 * -(monomial (-1) 0 ↑b * JProd b⁻¹) * -(monomial (-1) (-1) ↑b⁻¹ * theta3Z (-1) b⁻¹ 0)) +
        monomial (-1) (0 + 1 * -1) ↑(b ^ (-2 : ℤ)) * -(monomial (-1) 0 1 * JProd 1) * -(monomial (-1) (-1) ↑(b ^ 2) * theta3Z (-1) (b ^ 2) 0)
      = monomial (-2) (0 + 1 * -2) 1 * embedPS (evalZPS b⁻¹ 0 (JProd 1)) * theta3Z 2 b⁻¹ 0 -
        (monomial (-1) (0 + 1 * -1) 1 * monomial (-1) 0 ↑b * monomial (-1) (-1) ↑b⁻¹) * JProd b⁻¹ * theta3Z (-1) b⁻¹ 0 +
        (monomial (-1) (0 + 1 * -1) ↑(b ^ (-2 : ℤ)) * monomial (-1) 0 1 * monomial (-1) (-1) ↑(b ^ 2)) * JProd 1 * theta3Z (-1) (b ^ 2) 0 := by ring
    _ = _ := by rw [hm1, hm2, hm3]; ring
lemma evalZCoeff_add (a : Kˣ) (k : ℤ) (f g : TS K) (n : ℤ) :
    evalZCoeff a k (f + g) n = evalZCoeff a k f n + evalZCoeff a k g n := by
  classical
  let S := ((f.finite_below k n).toFinset ∪ (g.finite_below k n).toFinset).image Prod.fst
  rw [evalZCoeff_eq_sum a k (f + g) n S, evalZCoeff_eq_sum a k f n S, evalZCoeff_eq_sum a k g n S,
    <- sum_add_distrib]
  . refine sum_congr rfl fun m _ => by rw [add_coeff]; ring
  . intro m hm; exact mem_image.2 ⟨(m, n - k * m), mem_union_right _ ((mtf _).2 ⟨by ring_nf; exact le_refl _, hm⟩), rfl⟩
  . intro m hm; exact mem_image.2 ⟨(m, n - k * m), mem_union_left _ ((mtf _).2 ⟨by ring_nf; exact le_refl _, hm⟩), rfl⟩
  . intro m hm; rw [add_coeff] at hm
    by_cases h1 : f.coeff m (n - k * m) ≠ 0
    . exact mem_image.2 ⟨(m, n - k * m), mem_union_left _ ((mtf _).2 ⟨by ring_nf; exact le_refl _, h1⟩), rfl⟩
    . push Not at h1
      have h2 : g.coeff m (n - k * m) ≠ 0 := fun h0 => hm (by rw [h1, h0, add_zero])
      exact mem_image.2 ⟨(m, n - k * m), mem_union_right _ ((mtf _).2 ⟨by ring_nf; exact le_refl _, h2⟩), rfl⟩
lemma evalZCoeff_neg (a : Kˣ) (k : ℤ) (f : TS K) (n : ℤ) :
    evalZCoeff a k (-f) n = -evalZCoeff a k f n := by
  have h := evalZCoeff_add a k f (-f) n
  rw [add_neg_cancel] at h
  have hz : evalZCoeff a k (0 : TS K) n = 0 := by
    classical rw [evalZCoeff_eq_sum a k 0 n ∅]
    . simp
    . intro m hm; exact absurd rfl hm
  rw [hz] at h; exact eq_neg_of_add_eq_zero_right h.symm
lemma evalZCoeff_mul_eq_sum (a : Kˣ) (f g : TS K) (n : ℤ) :
    evalZCoeff a 0 (f * g) n =
      ∑ j ∈ Icc (f.minSlope 0) (n - g.minSlope 0),
        evalZCoeff a 0 f j * evalZCoeff a 0 g (n - j) := by
  classical
  let Sf := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  let Sg := (g.finite_below 0 (n - f.minSlope 0)).toFinset
  let Sm : Finset ℤ := (Sf.image Prod.fst) ∪ (Sg.image Prod.fst) ∪
    ((Sf ×ˢ Sg).image fun p => p.1.1 + p.2.1)
  have hL : evalZCoeff a 0 (f * g) n =
      ∑ p ∈ Sf ×ˢ Sg, if p.1.2 + p.2.2 = n then
        (f.coeff p.1.1 p.1.2 * (((a ^ p.1.1 : Kˣ) : K))) *
          (g.coeff p.2.1 p.2.2 * (((a ^ p.2.1 : Kˣ) : K))) else 0 := by
    rw [evalZCoeff_eq_sum a 0 (f * g) n Sm]
    . have h1 : ∀ m ∈ Sm, (f * g).coeff m (n - 0 * m) * (((a ^ m : Kˣ) : K)) =
          ∑ p ∈ Sf, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) * (((a ^ m : Kˣ) : K)) := by
        intro m _
        change (mul f g).coeff m (n - 0 * m) * _ = _
        rw [zero_mul, sub_zero, mul_coeff_eq_sum f g m n Sf (fun p hf hg => by
          have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
          exact (mtf _).2 ⟨by simp; omega, hf⟩), sum_mul]
      rw [sum_congr rfl h1, sum_comm]
      rw [Finset.sum_product]
      refine sum_congr rfl fun p hp => ?_
      have hterm : ∀ m ∈ Sm,
          f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) * (((a ^ m : Kˣ) : K)) =
          ∑ q ∈ Sg, if q.1 = m - p.1 /\ q.2 = n - p.2 then
            (f.coeff p.1 p.2 * (((a ^ p.1 : Kˣ) : K))) * (g.coeff q.1 q.2 * (((a ^ q.1 : Kˣ) : K))) else 0 := by
        intro m _
        by_cases hgnz : g.coeff (m - p.1) (n - p.2) = 0
        . rw [hgnz, mul_zero, zero_mul]
          symm; refine sum_eq_zero fun q _ => ?_
          split_ifs with hq
          . rw [hq.1, hq.2, hgnz, zero_mul, mul_zero]
          . rfl
        . have hmem : (m - p.1, n - p.2) ∈ Sg := by
            have hbf := f.minSlope_le 0 ((mtf _).1 hp).2
            simp only [zero_mul, add_zero] at hbf
            exact (mtf _).2 ⟨by simp; omega, hgnz⟩
          rw [sum_eq_single (m - p.1, n - p.2)]
          . rw [if_pos ⟨rfl, rfl⟩]
            have ha : ((a ^ m : Kˣ) : K) = ((a ^ p.1 : Kˣ) : K) * ((a ^ (m - p.1) : Kˣ) : K) := by
              have : m = p.1 + (m - p.1) := by ring
              conv_lhs => rw [this, zpow_add, val_mul]
            rw [ha]; ring
          . intro q _ hne; rw [if_neg]; rintro ⟨h1', h2'⟩; exact hne (Prod.ext h1' h2')
          . intro hnot; exact absurd hmem hnot
      rw [sum_congr rfl hterm, sum_comm]
      refine sum_congr rfl fun q hq => ?_
      by_cases hsum : p.2 + q.2 = n
      . rw [if_pos hsum]
        have hmem : p.1 + q.1 ∈ Sm :=
          mem_union_right _ (mem_image.2 ⟨(p, q), mem_product.2 ⟨hp, hq⟩, rfl⟩)
        rw [sum_eq_single (p.1 + q.1)]
        . rw [if_pos ⟨by ring, by omega⟩]
        . intro m _ hne; rw [if_neg]; rintro ⟨h1', _⟩; exact hne (by omega)
        . intro hnot; exact absurd hmem hnot
      . rw [if_neg hsum]
        refine sum_eq_zero fun m _ => ?_
        rw [if_neg]; rintro ⟨_, h2'⟩; omega
    . intro m hm; simp only [zero_mul, sub_zero] at hm
      change (mul f g).coeff m n ≠ 0 at hm
      have hex : ∃ p ∈ (mul_support_finite f g m n).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hm (sum_eq_zero hall)
      rcases hex with ⟨p, hp, _⟩
      have ⟨hf, hg⟩ := (mtf _).1 hp
      have hbf := f.minSlope_le 0 hf; simp only [zero_mul, add_zero] at hbf
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      have hpS : p ∈ Sf := (mtf _).2 ⟨by simp; omega, hf⟩
      have hqS : (m - p.1, n - p.2) ∈ Sg := (mtf _).2 ⟨by simp; omega, hg⟩
      exact mem_union_right _ (mem_image.2 ⟨(p, (m - p.1, n - p.2)),
        mem_product.2 ⟨hpS, hqS⟩, by simp⟩)
  rw [hL]
  symm
  have hR : ∀ j ∈ Icc (f.minSlope 0) (n - g.minSlope 0),
      evalZCoeff a 0 f j * evalZCoeff a 0 g (n - j) =
      ∑ p ∈ Sf ×ˢ Sg, if p.1.2 = j /\ p.2.2 = n - j then
        (f.coeff p.1.1 p.1.2 * (((a ^ p.1.1 : Kˣ) : K))) *
          (g.coeff p.2.1 p.2.2 * (((a ^ p.2.1 : Kˣ) : K))) else 0 := by
    intro j hj
    have hj' := mem_Icc.1 hj
    rw [evalZCoeff_eq_sum a 0 f j (Sf.image Prod.fst) (fun m hm => by
        simp only [zero_mul, sub_zero] at hm
        exact mem_image.2 ⟨(m, j), (mtf _).2 ⟨by simp; omega, hm⟩, rfl⟩),
      evalZCoeff_eq_sum a 0 g (n - j) (Sg.image Prod.fst) (fun m hm => by
        simp only [zero_mul, sub_zero] at hm
        exact mem_image.2 ⟨(m, n - j), (mtf _).2 ⟨by simp; omega, hm⟩, rfl⟩)]
    have hf_eq : ∑ m ∈ Sf.image Prod.fst, f.coeff m (j - 0 * m) * (((a ^ m : Kˣ) : K)) =
        ∑ p ∈ Sf, if p.2 = j then f.coeff p.1 p.2 * (((a ^ p.1 : Kˣ) : K)) else 0 := by
      have h1 : ∀ m ∈ Sf.image Prod.fst, f.coeff m (j - 0 * m) * (((a ^ m : Kˣ) : K)) =
          ∑ p ∈ Sf, if p.1 = m /\ p.2 = j then f.coeff p.1 p.2 * (((a ^ p.1 : Kˣ) : K)) else 0 := by
        intro m _; simp only [zero_mul, sub_zero]
        by_cases h0 : f.coeff m j = 0
        . rw [h0, zero_mul]; symm; refine sum_eq_zero fun p _ => ?_
          split_ifs with hp
          . rw [hp.1, hp.2, h0, zero_mul]
          . rfl
        . have hmem : (m, j) ∈ Sf := (mtf _).2 ⟨by simp; omega, h0⟩
          rw [sum_eq_single (m, j)]
          . rw [if_pos ⟨rfl, rfl⟩]
          . intro p _ hne; rw [if_neg]; rintro ⟨h1', h2'⟩; exact hne (Prod.ext h1' h2')
          . intro hnot; exact absurd hmem hnot
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun p hp => ?_
      by_cases hp2 : p.2 = j
      . rw [if_pos hp2, sum_eq_single p.1]
        . rw [if_pos ⟨rfl, hp2⟩]
        . intro m _ hne; rw [if_neg]; rintro ⟨h1', _⟩; exact hne h1'.symm
        . intro hnot; exact absurd (mem_image.2 ⟨p, hp, rfl⟩) hnot
      . rw [if_neg hp2]; refine sum_eq_zero fun m _ => by rw [if_neg (fun h => hp2 h.2)]
    have hg_eq : ∑ m ∈ Sg.image Prod.fst, g.coeff m (n - j - 0 * m) * (((a ^ m : Kˣ) : K)) =
        ∑ q ∈ Sg, if q.2 = n - j then g.coeff q.1 q.2 * (((a ^ q.1 : Kˣ) : K)) else 0 := by
      have h1 : ∀ m ∈ Sg.image Prod.fst, g.coeff m (n - j - 0 * m) * (((a ^ m : Kˣ) : K)) =
          ∑ q ∈ Sg, if q.1 = m /\ q.2 = n - j then g.coeff q.1 q.2 * (((a ^ q.1 : Kˣ) : K)) else 0 := by
        intro m _; simp only [zero_mul, sub_zero]
        by_cases h0 : g.coeff m (n - j) = 0
        . rw [h0, zero_mul]; symm; refine sum_eq_zero fun q _ => ?_
          split_ifs with hq
          . rw [hq.1, hq.2, h0, zero_mul]
          . rfl
        . have hmem : (m, n - j) ∈ Sg := (mtf _).2 ⟨by simp; omega, h0⟩
          rw [sum_eq_single (m, n - j)]
          . rw [if_pos ⟨rfl, rfl⟩]
          . intro q _ hne; rw [if_neg]; rintro ⟨h1', h2'⟩; exact hne (Prod.ext h1' h2')
          . intro hnot; exact absurd hmem hnot
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun q hq => ?_
      by_cases hq2 : q.2 = n - j
      . rw [if_pos hq2, sum_eq_single q.1]
        . rw [if_pos ⟨rfl, hq2⟩]
        . intro m _ hne; rw [if_neg]; rintro ⟨h1', _⟩; exact hne h1'.symm
        . intro hnot; exact absurd (mem_image.2 ⟨q, hq, rfl⟩) hnot
      . rw [if_neg hq2]; refine sum_eq_zero fun m _ => by rw [if_neg (fun h => hq2 h.2)]
    rw [hf_eq, hg_eq, Finset.sum_mul_sum, <- Finset.sum_product']
    refine sum_congr rfl fun p _ => by split_ifs <;> simp_all
  rw [sum_congr rfl hR, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hp1 := (mem_product.1 hp).1
  have hp2 := (mem_product.1 hp).2
  by_cases hsum : p.1.2 + p.2.2 = n
  . rw [if_pos hsum]
    have hj_mem : p.1.2 ∈ Icc (f.minSlope 0) (n - g.minSlope 0) := by
      have hf := f.minSlope_le 0 ((mtf _).1 hp1).2
      have hg := g.minSlope_le 0 ((mtf _).1 hp2).2
      simp only [zero_mul, add_zero] at hf hg; exact mem_Icc.2 ⟨hf, by omega⟩
    rw [sum_eq_single p.1.2]
    . rw [if_pos ⟨rfl, by omega⟩]
    . intro j _ hne; rw [if_neg]; rintro ⟨h1', _⟩; exact hne h1'.symm
    . intro hnot; exact absurd hj_mem hnot
  . rw [if_neg hsum]
    refine sum_eq_zero fun j _ => ?_
    rw [if_neg]; rintro ⟨h1', h2'⟩; omega
lemma evalZCoeff_theta3Z (a : Kˣ) (d : ℤ) (w₀ : Kˣ) (t k : ℤ) :
    evalZCoeff a 0 (theta3Z d w₀ t) k = (theta3 (w₀ * a ^ d) t).coeff 0 k := by
  classical
  let B : ℤ := |k| + |t| + 2
  let S : Finset ℤ := (Icc (-B) B).image (d * ·)
  rw [evalZCoeff_eq_sum a 0 (theta3Z d w₀ t) k S]
  . have h1 : ∀ m ∈ S, (theta3Z d w₀ t).coeff m (k - 0 * m) * (((a ^ m : Kˣ) : K)) =
        ∑ n ∈ Icc (-B) B,
          if m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
          then (if Even n then (1 : K) else -1) * (((w₀ * a ^ d) ^ n : Kˣ) : K) else 0 := by
      intro m _
      rw [zero_mul, sub_zero, theta3Z_coeff_eq_sum d w₀ t m k B (le_refl B), sum_mul]
      refine sum_congr rfl fun n _ => ?_
      by_cases h : m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
      . rw [if_pos h, if_pos h, h.1, mul_zpow, <- zpow_mul, val_mul]; ring
      . rw [if_neg h, if_neg h, zero_mul]
    rw [sum_congr rfl h1, sum_comm, theta3, theta3Z_coeff_eq_sum 0 (w₀ * a ^ d) t 0 k B (le_refl B)]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_eq_single (d * n)]
    . simp
    . intro m _ hne; rw [if_neg (fun h => hne h.1)]
    . intro hnot; exact absurd (mem_image.2 ⟨n, hn, rfl⟩) hnot
  . intro m hm; simp only [zero_mul, sub_zero] at hm
    have hex : ∃ n ∈ Icc (-B) B, (if m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
        then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (sum_eq_zero hall)
    rcases hex with ⟨n, hn, hnz⟩
    have hm' : m = d * n := (by by_contra h; exact hnz (if_neg (fun h' => h h'.1)))
    exact mem_image.2 ⟨n, hn, hm'.symm⟩
lemma evalZCoeff_embedPS (a : Kˣ) (p : PS K) (k : ℤ) :
    evalZCoeff a 0 (embedPS p) k = if 0 ≤ k then pK k.toNat p else 0 := by
  classical
  rw [evalZCoeff_eq_sum a 0 (embedPS p) k {0}, sum_singleton, zpow_zero, val_one, mul_one,
    zero_mul, sub_zero, embedPS_coeff]
  . simp
  . intro m hm; rw [mem_singleton]; by_contra hne
    exact hm (by rw [embedPS_coeff, if_neg (fun h => hne h.1)])
lemma DObst_vanish_zero (r : ℤ) :
    (∀ k : ℤ, evalZCoeff (1 : (LP ℤ)ˣ) 0 (DObst r) k = 0) /\
    (∀ k : ℤ, evalZCoeff laurentT 0 (DObst r) k = 0) := by
  let b : (LP ℤ)ˣ := laurentT
  let Jb : PS (LP ℤ) := evalZPS b⁻¹ 0 (JProd 1)
  have hJ1_at1 : ∀ j : ℤ, evalZCoeff (1 : (LP ℤ)ˣ) 0 (JProd 1) j = 0 := by
    intro j
    by_cases hj : 0 ≤ j
    . lift j to ℕ using hj; rw [<- evalZPS_coeff, evalZPS_one_JProd_one, map_zero]
    . classical rw [evalZCoeff_eq_sum 1 0 (JProd 1) j ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg 1 hm) hj
  have hJb_atb : ∀ j : ℤ, evalZCoeff b 0 (JProd b⁻¹) j = 0 := by
    intro j
    by_cases hj : 0 ≤ j
    . lift j to ℕ using hj
      rw [<- evalZPS_coeff, <- scaleZ_JProd b⁻¹, evalZPS_scaleZ, inv_mul_cancel, evalZPS_one_JProd_one, map_zero]
    . classical rw [evalZCoeff_eq_sum b 0 (JProd b⁻¹) j ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg b⁻¹ hm) hj
  constructor
  . intro k
    dsimp only [DObst]
    rw [evalZCoeff_add, evalZCoeff_add, evalZCoeff_neg, evalZCoeff_mul_eq_sum, evalZCoeff_mul_eq_sum,
      evalZCoeff_mul_eq_sum]
    have h3 : ∑ j ∈ Icc ((monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1).minSlope 0)
        (k - (theta3Z (-1) (b ^ 2) (r - 2)).minSlope 0),
        evalZCoeff 1 0 (monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1) j *
          evalZCoeff 1 0 (theta3Z (-1) (b ^ 2) (r - 2)) (k - j) = 0 :=
      sum_eq_zero fun j _ => by rw [evalZCoeff_monomial_mul, sub_zero, hJ1_at1 j, mul_zero, zero_mul]
    rw [h3, add_zero]
    have h1eq : ∀ j : ℤ,
        evalZCoeff 1 0 (monomial (r - 2) 0 1 * embedPS Jb) j =
          evalZCoeff 1 0 (monomial (-1) 0 1 * JProd b⁻¹) j := by
      intro j
      simp only [evalZCoeff_monomial_mul, sub_zero, one_zpow, val_one, one_mul, evalZCoeff_embedPS]
      by_cases hj : 0 ≤ j
      . lift j to ℕ using hj
        rw [if_pos (natCast_nonneg j), toNat_natCast, <- evalZPS_coeff, <- scaleZ_JProd b⁻¹,
          evalZPS_scaleZ, mul_one]
      . rw [if_neg hj]; symm; classical rw [evalZCoeff_eq_sum 1 0 (JProd b⁻¹) j ∅]
        . simp
        . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg b⁻¹ hm) hj
    have hth_eq : ∀ j : ℤ, evalZCoeff (1 : (LP ℤ)ˣ) 0 (theta3Z 2 b⁻¹ (r - 2)) j =
        evalZCoeff 1 0 (theta3Z (-1) b⁻¹ (r - 2)) j := fun j => by
      simp only [evalZCoeff_theta3Z, one_zpow, mul_one]
    let Lo := min ((monomial (r - 2) 0 1 * embedPS Jb).minSlope 0) ((monomial (-1) 0 1 * JProd b⁻¹).minSlope 0)
    let Hi := max (k - (theta3Z 2 b⁻¹ (r - 2)).minSlope 0) (k - (theta3Z (-1) b⁻¹ (r - 2)).minSlope 0)
    have hS1 : ∑ j ∈ Icc ((monomial (r - 2) 0 1 * embedPS Jb).minSlope 0) (k - (theta3Z 2 b⁻¹ (r - 2)).minSlope 0),
        evalZCoeff 1 0 (monomial (r - 2) 0 1 * embedPS Jb) j * evalZCoeff 1 0 (theta3Z 2 b⁻¹ (r - 2)) (k - j) =
        ∑ j ∈ Icc Lo Hi,
        evalZCoeff 1 0 (monomial (r - 2) 0 1 * embedPS Jb) j * evalZCoeff 1 0 (theta3Z 2 b⁻¹ (r - 2)) (k - j) := by
      refine sum_subset (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)) fun j _ hnot => ?_
      rw [mem_Icc] at hnot
      by_cases hlt : j < (monomial (r - 2) 0 1 * embedPS Jb).minSlope 0
      . have : evalZCoeff (1 : (LP ℤ)ˣ) 0 (monomial (r - 2) 0 1 * embedPS Jb) j = 0 := by
          classical rw [evalZCoeff_eq_sum 1 0 _ j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm
            have := (monomial (r - 2) 0 1 * embedPS Jb).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
        rw [this, zero_mul]
      . have hgt : k - j < (theta3Z 2 b⁻¹ (r - 2)).minSlope 0 := by omega
        have : evalZCoeff (1 : (LP ℤ)ˣ) 0 (theta3Z 2 b⁻¹ (r - 2)) (k - j) = 0 := by
          classical rw [evalZCoeff_eq_sum 1 0 _ (k - j) ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm
            have := (theta3Z 2 b⁻¹ (r - 2)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
        rw [this, mul_zero]
    have hS2 : ∑ j ∈ Icc ((monomial (-1) 0 1 * JProd b⁻¹).minSlope 0) (k - (theta3Z (-1) b⁻¹ (r - 2)).minSlope 0),
        evalZCoeff 1 0 (monomial (-1) 0 1 * JProd b⁻¹) j * evalZCoeff 1 0 (theta3Z (-1) b⁻¹ (r - 2)) (k - j) =
        ∑ j ∈ Icc Lo Hi,
        evalZCoeff 1 0 (monomial (r - 2) 0 1 * embedPS Jb) j * evalZCoeff 1 0 (theta3Z 2 b⁻¹ (r - 2)) (k - j) := by
      rw [sum_subset (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))]
      . refine sum_congr rfl fun j _ => by rw [h1eq j, hth_eq (k - j)]
      . intro j _ hnot; rw [mem_Icc] at hnot
        by_cases hlt : j < (monomial (-1) 0 1 * JProd b⁻¹).minSlope 0
        . have : evalZCoeff (1 : (LP ℤ)ˣ) 0 (monomial (-1) 0 1 * JProd b⁻¹) j = 0 := by
            classical rw [evalZCoeff_eq_sum 1 0 _ j ∅]
            . simp
            . intro m hm; simp only [zero_mul, sub_zero] at hm
              have := (monomial (-1) 0 1 * JProd b⁻¹).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
          rw [this, zero_mul]
        . have hgt : k - j < (theta3Z (-1) b⁻¹ (r - 2)).minSlope 0 := by omega
          have : evalZCoeff (1 : (LP ℤ)ˣ) 0 (theta3Z (-1) b⁻¹ (r - 2)) (k - j) = 0 := by
            classical rw [evalZCoeff_eq_sum 1 0 _ (k - j) ∅]
            . simp
            . intro m hm; simp only [zero_mul, sub_zero] at hm
              have := (theta3Z (-1) b⁻¹ (r - 2)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
          rw [this, mul_zero]
    rw [hS1, hS2, add_neg_cancel]
  . intro k
    dsimp only [DObst]
    rw [evalZCoeff_add, evalZCoeff_add, evalZCoeff_neg, evalZCoeff_mul_eq_sum, evalZCoeff_mul_eq_sum,
      evalZCoeff_mul_eq_sum]
    have h2 : ∑ j ∈ Icc ((monomial (-1) 0 1 * JProd b⁻¹).minSlope 0)
        (k - (theta3Z (-1) b⁻¹ (r - 2)).minSlope 0),
        evalZCoeff b 0 (monomial (-1) 0 1 * JProd b⁻¹) j *
          evalZCoeff b 0 (theta3Z (-1) b⁻¹ (r - 2)) (k - j) = 0 :=
      sum_eq_zero fun j _ => by rw [evalZCoeff_monomial_mul, sub_zero, hJb_atb j, mul_zero, zero_mul]
    rw [h2, neg_zero, add_zero]
    have h13 : ∀ j : ℤ,
        evalZCoeff b 0 (monomial (r - 2) 0 1 * embedPS Jb) j =
          -(evalZCoeff b 0 (monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1) j) := by
      intro j
      simp only [evalZCoeff_monomial_mul, sub_zero, one_mul, evalZCoeff_embedPS]
      by_cases hj : 0 ≤ j
      . lift j to ℕ using hj
        rw [if_pos (natCast_nonneg j), toNat_natCast, <- evalZPS_coeff]
        have hinv := congrArg (pK j) (evalZPS_JProd_inv b)
        rw [map_neg, coeff_C_mul] at hinv
        change ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * pK j (evalZPS b⁻¹ 0 (JProd 1)) = _
        rw [hinv, zpow_neg, zpow_one]; ring
      . rw [if_neg hj, mul_zero]; symm; rw [neg_eq_zero]
        have : evalZCoeff b 0 (JProd (1 : (LP ℤ)ˣ)) j = 0 := by
          classical rw [evalZCoeff_eq_sum b 0 (JProd 1) j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg 1 hm) hj
        rw [this, mul_zero]
    have hth_eq : ∀ j : ℤ, evalZCoeff b 0 (theta3Z 2 b⁻¹ (r - 2)) j =
        evalZCoeff b 0 (theta3Z (-1) (b ^ 2) (r - 2)) j := fun j => by
      rw [evalZCoeff_theta3Z, evalZCoeff_theta3Z]
      have hw : b⁻¹ * b ^ (2 : ℤ) = b ^ 2 * b ^ (-1 : ℤ) := by
        rw [zpow_neg, zpow_one]; group
      rw [hw]
    let Lo := min ((monomial (r - 2) 0 1 * embedPS Jb).minSlope 0)
      ((monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1).minSlope 0)
    let Hi := max (k - (theta3Z 2 b⁻¹ (r - 2)).minSlope 0) (k - (theta3Z (-1) (b ^ 2) (r - 2)).minSlope 0)
    have hS1 : ∑ j ∈ Icc ((monomial (r - 2) 0 1 * embedPS Jb).minSlope 0) (k - (theta3Z 2 b⁻¹ (r - 2)).minSlope 0),
        evalZCoeff b 0 (monomial (r - 2) 0 1 * embedPS Jb) j * evalZCoeff b 0 (theta3Z 2 b⁻¹ (r - 2)) (k - j) =
        ∑ j ∈ Icc Lo Hi,
        -(evalZCoeff b 0 (monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1) j *
          evalZCoeff b 0 (theta3Z (-1) (b ^ 2) (r - 2)) (k - j)) := by
      rw [sum_subset (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))]
      . refine sum_congr rfl fun j _ => by rw [h13 j, hth_eq (k - j)]; ring
      . intro j _ hnot; rw [mem_Icc] at hnot
        by_cases hlt : j < (monomial (r - 2) 0 1 * embedPS Jb).minSlope 0
        . have : evalZCoeff b 0 (monomial (r - 2) 0 1 * embedPS Jb) j = 0 := by
            classical rw [evalZCoeff_eq_sum b 0 _ j ∅]
            . simp
            . intro m hm; simp only [zero_mul, sub_zero] at hm
              have := (monomial (r - 2) 0 1 * embedPS Jb).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
          rw [this, zero_mul]
        . have hgt : k - j < (theta3Z 2 b⁻¹ (r - 2)).minSlope 0 := by omega
          have : evalZCoeff b 0 (theta3Z 2 b⁻¹ (r - 2)) (k - j) = 0 := by
            classical rw [evalZCoeff_eq_sum b 0 _ (k - j) ∅]
            . simp
            . intro m hm; simp only [zero_mul, sub_zero] at hm
              have := (theta3Z 2 b⁻¹ (r - 2)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
          rw [this, mul_zero]
    have hS3 : ∑ j ∈ Icc ((monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1).minSlope 0)
          (k - (theta3Z (-1) (b ^ 2) (r - 2)).minSlope 0),
        evalZCoeff b 0 (monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1) j *
          evalZCoeff b 0 (theta3Z (-1) (b ^ 2) (r - 2)) (k - j) =
        ∑ j ∈ Icc Lo Hi,
        evalZCoeff b 0 (monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1) j *
          evalZCoeff b 0 (theta3Z (-1) (b ^ 2) (r - 2)) (k - j) := by
      refine sum_subset (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)) fun j _ hnot => ?_
      rw [mem_Icc] at hnot
      by_cases hlt : j < (monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1).minSlope 0
      . have : evalZCoeff b 0 (monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1) j = 0 := by
          classical rw [evalZCoeff_eq_sum b 0 _ j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm
            have := (monomial (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * JProd 1).minSlope_le 0 hm
            simp only [zero_mul, add_zero] at this; omega
        rw [this, zero_mul]
      . have hgt : k - j < (theta3Z (-1) (b ^ 2) (r - 2)).minSlope 0 := by omega
        have : evalZCoeff b 0 (theta3Z (-1) (b ^ 2) (r - 2)) (k - j) = 0 := by
          classical rw [evalZCoeff_eq_sum b 0 _ (k - j) ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm
            have := (theta3Z (-1) (b ^ 2) (r - 2)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
        rw [this, mul_zero]
    rw [hS1, hS3, sum_neg_distrib, neg_add_cancel]
theorem DObst_eq_zero : DObst 0 = 0 /\ DObst 1 = 0 /\ DObst 2 = 0 := by
  let b : (LP ℤ)ˣ := laurentT
  have hvan_all : ∀ a : (LP ℤ)ˣ,
      (∀ k, evalZCoeff a 0 (DObst 0) k = 0) ->
      (∀ k, evalZCoeff a 0 (DObst 1) k = 0) ->
      (∀ k, evalZCoeff a 0 (DObst 2) k = 0) ->
      ∀ j k : ℤ, evalZCoeff a j (DObst 0) k = 0 /\ evalZCoeff a j (DObst 1) k = 0 /\ evalZCoeff a j (DObst 2) k = 0 := by
    intro a h0 h1 h2 j
    have hstep_pos : ∀ s : ℤ,
        (∀ k, evalZCoeff a s (DObst 0) k = 0) ->
        (∀ k, evalZCoeff a s (DObst 1) k = 0) ->
        (∀ k, evalZCoeff a s (DObst 2) k = 0) ->
        (∀ k, evalZCoeff a (s + 1) (DObst 0) k = 0) /\
        (∀ k, evalZCoeff a (s + 1) (DObst 1) k = 0) /\
        (∀ k, evalZCoeff a (s + 1) (DObst 2) k = 0) := by
      intro s hs0 hs1 hs2
      have hsh0 : shiftZ (s + 1) (DObst 0) = monomial (-2) (-2 + s * -2) 1 * shiftZ s (DObst 2) := by
        rw [<- shiftZ_comp, DObst_shift_0, shiftZ_mul, shiftZ_monomial]
      have hsh1 : shiftZ (s + 1) (DObst 1) = -(monomial (-1) (-1 + s * -1) (b : LP ℤ) * shiftZ s (DObst 0)) := by
        rw [<- shiftZ_comp, DObst_shift_1, shiftZ_neg, shiftZ_mul, shiftZ_monomial]
      have hsh2 : shiftZ (s + 1) (DObst 2) = -(monomial (-1) (-1 + s * -1) (b : LP ℤ) * shiftZ s (DObst 1)) := by
        rw [<- shiftZ_comp, DObst_shift_2, shiftZ_neg, shiftZ_mul, shiftZ_monomial]
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
      . rw [<- zero_add (s + 1), <- evalZCoeff_shiftZ, hsh0, evalZCoeff_monomial_mul, evalZCoeff_shiftZ, zero_add, hs2, mul_zero]
      . rw [<- zero_add (s + 1), <- evalZCoeff_shiftZ, hsh1, evalZCoeff_neg, evalZCoeff_monomial_mul, evalZCoeff_shiftZ, zero_add, hs0, mul_zero, neg_zero]
      . rw [<- zero_add (s + 1), <- evalZCoeff_shiftZ, hsh2, evalZCoeff_neg, evalZCoeff_monomial_mul, evalZCoeff_shiftZ, zero_add, hs1, mul_zero, neg_zero]
    have hstep_neg : ∀ s : ℤ,
        (∀ k, evalZCoeff a s (DObst 0) k = 0) ->
        (∀ k, evalZCoeff a s (DObst 1) k = 0) ->
        (∀ k, evalZCoeff a s (DObst 2) k = 0) ->
        (∀ k, evalZCoeff a (s - 1) (DObst 0) k = 0) /\
        (∀ k, evalZCoeff a (s - 1) (DObst 1) k = 0) /\
        (∀ k, evalZCoeff a (s - 1) (DObst 2) k = 0) := by
      intro s hs0 hs1 hs2
      have hsh0 : shiftZ (s - 1) (DObst 0) = -(monomial 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * shiftZ s (DObst 1)) := by
        have h := congrArg (shiftZ (s - 1)) DObst_shift_1
        rw [shiftZ_comp, show (s - 1) + 1 = s by ring, shiftZ_neg, shiftZ_mul, shiftZ_monomial] at h
        calc shiftZ (s - 1) (DObst 0)
            = monomial 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) *
              (monomial (-1) (-1 + (s - 1) * -1) (b : LP ℤ) * shiftZ (s - 1) (DObst 0)) := by
                rw [<- mul_assoc, monomial_mul_monomial, Units.inv_mul]
                have : (1 : ℤ) + (s - 1) * 1 + (-1 + (s - 1) * -1) = 0 := by ring
                rw [add_neg_cancel, this]; exact (one_mul _).symm
          _ = monomial 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * (-shiftZ s (DObst 1)) := by
                rw [h, neg_neg]
          _ = _ := by ring
      have hsh1 : shiftZ (s - 1) (DObst 1) = -(monomial 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * shiftZ s (DObst 2)) := by
        have h := congrArg (shiftZ (s - 1)) DObst_shift_2
        rw [shiftZ_comp, show (s - 1) + 1 = s by ring, shiftZ_neg, shiftZ_mul, shiftZ_monomial] at h
        calc shiftZ (s - 1) (DObst 1)
            = monomial 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) *
              (monomial (-1) (-1 + (s - 1) * -1) (b : LP ℤ) * shiftZ (s - 1) (DObst 1)) := by
                rw [<- mul_assoc, monomial_mul_monomial, Units.inv_mul]
                have : (1 : ℤ) + (s - 1) * 1 + (-1 + (s - 1) * -1) = 0 := by ring
                rw [add_neg_cancel, this]; exact (one_mul _).symm
          _ = monomial 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * (-shiftZ s (DObst 2)) := by
                rw [h, neg_neg]
          _ = _ := by ring
      have hsh2 : shiftZ (s - 1) (DObst 2) = monomial 2 (2 + (s - 1) * 2) 1 * shiftZ s (DObst 0) := by
        have h := congrArg (shiftZ (s - 1)) DObst_shift_0
        rw [shiftZ_comp, show (s - 1) + 1 = s by ring, shiftZ_mul, shiftZ_monomial] at h
        calc shiftZ (s - 1) (DObst 2)
            = monomial 2 (2 + (s - 1) * 2) 1 * (monomial (-2) (-2 + (s - 1) * -2) 1 * shiftZ (s - 1) (DObst 2)) := by
                rw [<- mul_assoc, monomial_mul_monomial, mul_one]
                have : (2 : ℤ) + (s - 1) * 2 + (-2 + (s - 1) * -2) = 0 := by ring
                rw [add_neg_cancel, this]; exact (one_mul _).symm
          _ = monomial 2 (2 + (s - 1) * 2) 1 * shiftZ s (DObst 0) := by rw [<- h]
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
      . rw [<- zero_add (s - 1), <- evalZCoeff_shiftZ, hsh0, evalZCoeff_neg, evalZCoeff_monomial_mul, evalZCoeff_shiftZ, zero_add, hs1, mul_zero, neg_zero]
      . rw [<- zero_add (s - 1), <- evalZCoeff_shiftZ, hsh1, evalZCoeff_neg, evalZCoeff_monomial_mul, evalZCoeff_shiftZ, zero_add, hs2, mul_zero, neg_zero]
      . rw [<- zero_add (s - 1), <- evalZCoeff_shiftZ, hsh2, evalZCoeff_monomial_mul, evalZCoeff_shiftZ, zero_add, hs0, mul_zero]
    have hmain : (∀ k, evalZCoeff a j (DObst 0) k = 0) /\ (∀ k, evalZCoeff a j (DObst 1) k = 0) /\ (∀ k, evalZCoeff a j (DObst 2) k = 0) := by
      refine Int.induction_on j ⟨h0, h1, h2⟩ ?_ ?_
      . intro n ⟨ih0, ih1, ih2⟩; exact hstep_pos (n : ℤ) ih0 ih1 ih2
      . intro n ⟨ih0, ih1, ih2⟩; exact hstep_neg (-(n : ℤ)) ih0 ih1 ih2
    intro k; exact ⟨hmain.1 k, hmain.2.1 k, hmain.2.2 k⟩
  have hvan1 : ∀ j k : ℤ, evalZCoeff (1 : (LP ℤ)ˣ)⁻¹ j (DObst 0) k = 0 := fun j k => by
    rw [inv_one]
    exact (hvan_all 1 (DObst_vanish_zero 0).1 (DObst_vanish_zero 1).1 (DObst_vanish_zero 2).1 j k).1
  have hvanb : ∀ j k : ℤ, evalZCoeff b j (DObst 0) k = 0 := fun j k =>
    (hvan_all b (DObst_vanish_zero 0).2 (DObst_vanish_zero 1).2 (DObst_vanish_zero 2).2 j k).1
  let E0 := divJProd (1 : (LP ℤ)ˣ) (DObst 0) hvan1
  have hE0 : JProd 1 * E0 = DObst 0 := JProd_mul_divJProd 1 (DObst 0) hvan1
  have hE0_vanb : ∀ j k : ℤ, evalZCoeff (b⁻¹)⁻¹ j E0 k = 0 := by
    rw [inv_inv]; intro j
    have hsh := congrArg (shiftZ j) hE0
    rw [shiftZ_mul] at hsh
    let Mj : TS (LP ℤ) :=
      monomial j (j * (j - 1) / 2) (if Even j then (1 : LP ℤ) else -1)
    have hprod : JProd 1 * shiftZ j E0 = Mj * shiftZ j (DObst 0) := by
      have hJsh := JProd_shift_int (1 : (LP ℤ)ˣ) j
      simp only [one_zpow, val_one, mul_one] at hJsh
      calc JProd 1 * shiftZ j E0 = (Mj * shiftZ j (JProd 1)) * shiftZ j E0 := by rw [hJsh]
        _ = Mj * (shiftZ j (JProd 1) * shiftZ j E0) := by ring
        _ = Mj * shiftZ j (DObst 0) := by rw [hsh]
    have hRHS0 : ∀ k : ℤ, evalZCoeff b 0 (JProd 1 * shiftZ j E0) k = 0 := by
      intro k; rw [hprod, evalZCoeff_monomial_mul, evalZCoeff_shiftZ, zero_add, hvanb j, mul_zero]
    have hJb0 : evalZCoeff b 0 (JProd (1 : (LP ℤ)ˣ)) 0 = 1 - (b : LP ℤ) := by
      rw [evalZCoeff_eq_sum b 0 (JProd 1) 0 {0, 1}, sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      . simp only [zero_mul, sub_zero, zpow_zero, zpow_one, val_one]
        have hj0 : (JProd (1 : (LP ℤ)ˣ)).coeff 0 0 = 1 := JProd_coeff_zero_zero
        have hj1 : (JProd (1 : (LP ℤ)ˣ)).coeff 1 0 = -1 := by
          rw [<- one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero, sub_self,
            JDiv0_coeff_zero_zero]
          have h10 : (JDiv0 (1 : (LP ℤ)ˣ)).coeff 1 0 = 0 := by
            by_contra hne; have := (JDiv0_support 1 hne).2 rfl; omega
          rw [h10]; simp
        rw [hj0, hj1]; ring
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        rw [<- one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hm
        by_cases h0 : m = 0
        . simp [h0]
        . by_cases h1 : m = 1
          . simp [h1]
          . exfalso; apply hm
            have ha0 : (JDiv0 (1 : (LP ℤ)ˣ)).coeff m 0 = 0 := by
              by_contra hne; exact h0 ((JDiv0_support 1 hne).2 rfl)
            have ha1 : (JDiv0 (1 : (LP ℤ)ˣ)).coeff (m - 1) 0 = 0 := by
              by_contra hne; have := (JDiv0_support 1 hne).2 rfl; omega
            rw [ha0, ha1, mul_zero, sub_zero]
    have h0_below : ∀ k : ℤ, k < (shiftZ j E0).minSlope 0 -> evalZCoeff b 0 (shiftZ j E0) k = 0 := by
      intro k hk; classical rw [evalZCoeff_eq_sum b 0 _ k ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        have := (shiftZ j E0).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
    have hind : ∀ d : ℕ, evalZCoeff b 0 (shiftZ j E0) ((shiftZ j E0).minSlope 0 + (d : ℤ)) = 0 := by
      intro d; induction d using Nat.strongRecOn with
      | ind d ih =>
        have hz := hRHS0 ((shiftZ j E0).minSlope 0 + (d : ℤ))
        rw [evalZCoeff_mul_eq_sum] at hz
        have hJmin : (JProd (1 : (LP ℤ)ˣ)).minSlope 0 = 0 := by
          apply le_antisymm
          . have := (JProd (1 : (LP ℤ)ˣ)).minSlope_le 0 (m := 0) (n := 0) (by rw [JProd_coeff_zero_zero]; exact one_ne_zero)
            simpa using this
          . exact JProd_minSlope_zero 1
        rw [hJmin] at hz
        have hsub : (shiftZ j E0).minSlope 0 + (d : ℤ) - (shiftZ j E0).minSlope 0 = (d : ℤ) := by ring
        rw [hsub] at hz
        have h0mem : (0 : ℤ) ∈ Icc (0 : ℤ) (d : ℤ) := mem_Icc.2 ⟨le_refl 0, natCast_nonneg d⟩
        rw [sum_eq_single (0 : ℤ)] at hz
        . rw [hJb0, sub_zero] at hz
          rcases mul_eq_zero.1 hz with hb0 | he0
          . exact absurd hb0 laurentT_one_sub_ne_zero
          . exact he0
        . intro t ht ht0
          have ht' := mem_Icc.1 ht
          have htpos : 0 < t := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
          lift t to ℕ using ht'.1
          have hlt : d - t < d := by omega
          have heq : (shiftZ j E0).minSlope 0 + (d : ℤ) - (t : ℤ) = (shiftZ j E0).minSlope 0 + ((d - t : ℕ) : ℤ) := by omega
          rw [heq, ih (d - t) hlt, mul_zero]
        . intro hnot; exact absurd h0mem hnot
    intro k
    rw [<- zero_add j, <- evalZCoeff_shiftZ]
    by_cases hk : (shiftZ j E0).minSlope 0 ≤ k
    . obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = (shiftZ j E0).minSlope 0 + (d : ℤ) := ⟨(k - (shiftZ j E0).minSlope 0).toNat, by omega⟩
      exact hind d
    . exact h0_below k (not_le.1 hk)
  let K0 := divJProd b⁻¹ E0 hE0_vanb
  have hK0 : JProd 1 * JProd b⁻¹ * K0 = DObst 0 := by
    rw [mul_assoc, JProd_mul_divJProd, hE0]
  have hD0_sh3 : shiftZ 3 (DObst 0) = monomial (-4) (-9) ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) * DObst 0 := by
    have h1 : shiftZ 2 (DObst 0) = -(monomial (-3) (-5) (b : LP ℤ) * DObst 1) := by
      have h := congrArg (shiftZ 1) DObst_shift_0
      rw [shiftZ_comp, shiftZ_mul, shiftZ_monomial, DObst_shift_2] at h
      rw [show (1 : ℤ) + 1 = 2 by norm_num] at h
      rw [h, mul_neg, <- mul_assoc, monomial_mul_monomial, one_mul]
      congr 2; · norm_num; · rfl
    have h2 := congrArg (shiftZ 1) h1
    rw [shiftZ_comp, shiftZ_neg, shiftZ_mul, shiftZ_monomial, DObst_shift_1] at h2
    rw [show (1 : ℤ) + 2 = 3 by norm_num] at h2
    rw [h2, mul_neg, neg_neg, <- mul_assoc, monomial_mul_monomial]
    have hb : (laurentT : LP ℤ) * (b : LP ℤ) =
        ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) := by rw [sq, val_mul]
    rw [hb]
    congr 1
  have hJJ_sh3 : shiftZ 3 (JProd (1 : (LP ℤ)ˣ) * JProd b⁻¹) =
      monomial (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) * (JProd 1 * JProd b⁻¹) := by
    have h1 := JProd_shift_int (1 : (LP ℤ)ˣ) 3
    have h2 := JProd_shift_int b⁻¹ 3
    have h3even : ¬ Even (3 : ℤ) := by rintro ⟨t, ht⟩; omega
    simp only [h3even, ↓reduceIte, one_zpow, val_one, mul_one] at h1
    simp only [h3even, ↓reduceIte, neg_one_mul] at h2
    have hprod := congrArg₂ (· * ·) h1 h2
    have hm : monomial 3 (3 * (3 - 1) / 2) (-1 : LP ℤ) *
        monomial 3 (3 * (3 - 1) / 2) (-((b⁻¹ ^ (3 : ℤ) : (LP ℤ)ˣ) : LP ℤ)) =
        monomial 6 6 (((b ^ 3)⁻¹ : (LP ℤ)ˣ) : LP ℤ) := by
      rw [monomial_mul_monomial, neg_mul_neg, one_mul, inv_zpow]; rfl
    have hJ3 : monomial 6 6 (((b ^ 3)⁻¹ : (LP ℤ)ˣ) : LP ℤ) *
        shiftZ 3 (JProd 1 * JProd b⁻¹) = JProd 1 * JProd b⁻¹ := by
      rw [shiftZ_mul, <- hm]
      calc (monomial 3 (3 * (3 - 1) / 2) (-1) * monomial 3 (3 * (3 - 1) / 2) (-((b⁻¹ ^ (3 : ℤ) : (LP ℤ)ˣ) : LP ℤ))) *
            (shiftZ 3 (JProd 1) * shiftZ 3 (JProd b⁻¹))
          = (monomial 3 (3 * (3 - 1) / 2) (-1) * shiftZ 3 (JProd 1)) *
            (monomial 3 (3 * (3 - 1) / 2) (-((b⁻¹ ^ (3 : ℤ) : (LP ℤ)ˣ) : LP ℤ)) * shiftZ 3 (JProd b⁻¹)) := by ring
        _ = JProd 1 * JProd b⁻¹ := hprod
    calc shiftZ 3 (JProd 1 * JProd b⁻¹)
        = monomial (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
          (monomial 6 6 (((b ^ 3)⁻¹ : (LP ℤ)ˣ) : LP ℤ) * shiftZ 3 (JProd 1 * JProd b⁻¹)) := by
            rw [<- mul_assoc, monomial_mul_monomial, Units.mul_inv, show (-6 : ℤ) + 6 = 0 by norm_num,
              monomial_zero_one, one_mul]
      _ = _ := by rw [hJ3]
  have hK0_sh3 : shiftZ 3 K0 = monomial 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * K0 := by
    have h0 : JProd 1 * (JProd b⁻¹ * (shiftZ 3 K0 - monomial 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * K0)) = 0 := by
      have hmul := congrArg (shiftZ 3) hK0
      rw [shiftZ_mul, hJJ_sh3, hD0_sh3, <- hK0] at hmul
      have hcancel : monomial (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
          (JProd 1 * JProd b⁻¹ * (shiftZ 3 K0 - monomial 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * K0)) = 0 := by
        have hm : monomial (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
            monomial 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) =
            monomial (-4) (-9) ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) := by
          rw [monomial_mul_monomial]
          have hb : ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) * ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) =
              ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) := by
            have : b ^ 3 * b⁻¹ = b ^ 2 := by rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
            exact congrArg Units.val this
          rw [hb]; congr 1
        calc monomial (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
              (JProd 1 * JProd b⁻¹ * (shiftZ 3 K0 - monomial 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * K0))
            = monomial (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) * (JProd 1 * JProd b⁻¹) * shiftZ 3 K0 -
              (monomial (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
                monomial 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ)) * (JProd 1 * JProd b⁻¹ * K0) := by ring
          _ = 0 := by rw [hm, hmul, sub_self]
      have hinv := congrArg (monomial 6 6 (((b ^ 3)⁻¹ : (LP ℤ)ˣ) : LP ℤ) * ·) hcancel
      rw [mul_zero, <- mul_assoc, monomial_mul_monomial, Units.inv_mul] at hinv
      have h1 : monomial (6 + -6) (6 + -6) (1 : LP ℤ) = 1 := by
        rw [show (6 : ℤ) + -6 = 0 by norm_num]; exact monomial_zero_one
      rw [h1, one_mul, mul_assoc] at hinv
      exact hinv
    exact sub_eq_zero.1 (JProd_mul_eq_zero b⁻¹ (JProd_mul_eq_zero 1 h0))
  have hK0_zero : K0 = 0 :=
    liouville_zero_pos (r := 3) (d := 2) (s := -3) (c := ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ))
      (by norm_num) (by norm_num) hK0_sh3
  have hD0_zero : DObst 0 = 0 := by rw [<- hK0, hK0_zero, mul_zero]
  have hsz : shiftZ 1 (0 : TS (LP ℤ)) = 0 := by apply eq_iff; intro m n; simp [shiftZ]
  have hD2_zero : DObst 2 = 0 := by
    have h := DObst_shift_0
    rw [hD0_zero, hsz] at h
    have h1 := congrArg (monomial 2 2 (1 : LP ℤ) * ·) h.symm
    rw [mul_zero, <- mul_assoc, monomial_mul_monomial, mul_one] at h1
    have : monomial (2 + -2) (2 + -2) (1 : LP ℤ) = 1 := by
      rw [show (2 : ℤ) + -2 = 0 by norm_num]; exact monomial_zero_one
    rwa [this, one_mul] at h1
  have hD1_zero : DObst 1 = 0 := by
    have h := DObst_shift_2
    rw [hD2_zero, hsz] at h
    have h1 := congrArg (fun x => monomial 1 1 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * (-x)) h.symm
    rw [neg_zero, mul_zero, neg_neg, <- mul_assoc, monomial_mul_monomial] at h1
    have hinv_b : ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * (laurentT : LP ℤ) = 1 :=
      Units.inv_mul b
    rw [hinv_b, show (1 : ℤ) + -1 = 0 by norm_num, monomial_zero_one, one_mul] at h1
    exact h1
  exact ⟨hD0_zero, hD1_zero, hD2_zero⟩
private lemma evalZCoeff_mul_congr (a : Kˣ) (f₁ f₂ g₁ g₂ : TS K) (r : K)
    (hf : ∀ j, evalZCoeff a 0 f₁ j = r * evalZCoeff a 0 f₂ j)
    (hg : ∀ j, evalZCoeff a 0 g₁ j = evalZCoeff a 0 g₂ j) (k : ℤ) :
    evalZCoeff a 0 (f₁ * g₁) k = r * evalZCoeff a 0 (f₂ * g₂) k := by
  rw [evalZCoeff_mul_eq_sum, evalZCoeff_mul_eq_sum, mul_sum]
  let Lo := min (f₁.minSlope 0) (f₂.minSlope 0)
  let Hi := max (k - g₁.minSlope 0) (k - g₂.minSlope 0)
  have hzero : ∀ (h : TS K) (j : ℤ), j < h.minSlope 0 -> evalZCoeff a 0 h j = 0 := fun h j hlt => by
    classical rw [evalZCoeff_eq_sum a 0 h j ∅]
    . simp
    . intro m hm; simp only [zero_mul, sub_zero] at hm
      have := h.minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
  have h1 : ∑ j ∈ Icc (f₁.minSlope 0) (k - g₁.minSlope 0), evalZCoeff a 0 f₁ j * evalZCoeff a 0 g₁ (k - j) =
      ∑ j ∈ Icc Lo Hi, evalZCoeff a 0 f₁ j * evalZCoeff a 0 g₁ (k - j) := by
    refine sum_subset (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)) fun j _ hnot => ?_
    rw [mem_Icc] at hnot
    by_cases hlt : j < f₁.minSlope 0
    . rw [hzero f₁ j hlt, zero_mul]
    . rw [hzero g₁ (k - j) (by omega), mul_zero]
  have h2 : ∑ j ∈ Icc (f₂.minSlope 0) (k - g₂.minSlope 0), r * (evalZCoeff a 0 f₂ j * evalZCoeff a 0 g₂ (k - j)) =
      ∑ j ∈ Icc Lo Hi, r * (evalZCoeff a 0 f₂ j * evalZCoeff a 0 g₂ (k - j)) := by
    refine sum_subset (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)) fun j _ hnot => ?_
    rw [mem_Icc] at hnot
    by_cases hlt : j < f₂.minSlope 0
    . rw [hzero f₂ j hlt, zero_mul, mul_zero]
    . rw [hzero g₂ (k - j) (by omega), mul_zero, mul_zero]
  rw [h1, h2]
  exact sum_congr rfl fun j _ => by rw [hf j, hg (k - j)]; ring
theorem D_sum_eq_zero (a₁ a₂ a₃ : Kˣ) (r : ℤ) (hr : r = 0 \/ r = 1 \/ r = 2) :
    let w₀ : Kˣ := (a₁ * a₂ * a₃)⁻¹
    let J12 : TS K := embedPS (evalZPS (a₁ * a₂⁻¹) 0 (JProd 1))
    let J23 : TS K := embedPS (evalZPS (a₂ * a₃⁻¹) 0 (JProd 1))
    let J31 : TS K := embedPS (evalZPS (a₃ * a₁⁻¹) 0 (JProd 1))
    C (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * J23 * theta3 (w₀ * a₁ ^ 3) (r - 2) +
    C (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * J31 * theta3 (w₀ * a₂ ^ 3) (r - 2) +
    C (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * J12 * theta3 (w₀ * a₃ ^ 3) (r - 2) = 0 := by
  intro w₀ J12 J23 J31
  have hDr0 : DObst r = 0 := by
    rcases hr with rfl | rfl | rfl
    . exact DObst_eq_zero.1
    . exact DObst_eq_zero.2.1
    . exact DObst_eq_zero.2.2
  let bK : Kˣ := a₃ * a₂⁻¹
  let zK : Kˣ := a₁ * a₂⁻¹
  let φ := laurentEvalHom bK
  have hmap : mapTheta φ (DObst r) = 0 := by rw [hDr0]; exact map_zero (mapThetaHom φ)
  have hth_map : ∀ (d : ℤ) (u : (LP ℤ)ˣ) (t : ℤ),
      mapTheta φ (theta3Z d u t) = theta3Z d (Units.map φ.toMonoidHom u) t := by
    intro d u t; apply eq_iff; intro m k
    simp only [mapTheta_coeff, theta3Z, map_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
    . rw [if_pos h, if_pos h, map_mul]
      congr 1
      . split_ifs <;> simp
      . exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) u n)
    . rw [if_neg h, if_neg h, map_zero]
  have heval0 : ∀ k : ℤ, evalZCoeff zK 0 (mapTheta φ (DObst r)) k = 0 := by
    intro k; rw [hmap]; classical rw [evalZCoeff_eq_sum zK 0 0 k ∅]
    . simp
    . intro m hm; exact absurd rfl hm
  have hcoeff_m0 : ∀ (p : PS K) (u : Kˣ) (t : ℤ) (m k : ℤ),
      (embedPS p * theta3 u t).coeff m k =
        if m = 0 then evalZCoeff zK 0 (embedPS p * theta3 u t) k else 0 := by
    intro p u t m k
    have hsupp : ∀ a b, (embedPS p * theta3 u t).coeff a b ≠ 0 -> a = 0 := by
      classical intro a b hne
      change (mul (embedPS p) (theta3 u t)).coeff a b ≠ 0 at hne
      have hex : ∃ q ∈ (mul_support_finite (embedPS p) (theta3 u t) a b).toFinset,
          (embedPS p).coeff q.1 q.2 * (theta3 u t).coeff (a - q.1) (b - q.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨q, hq, _⟩
      have ⟨h1, h2⟩ := (mtf _).1 hq
      have hq1 : q.1 = 0 := by by_contra h'; exact h1 (by rw [embedPS_coeff, if_neg (fun h => h' h.1)])
      have hq2 : a - q.1 = 0 := by
        by_contra h'; apply h2; unfold theta3 theta3Z; dsimp only
        refine sum_eq_zero fun n _ => by rw [if_neg (fun h => h' (by simpa using h.1))]
      omega
    by_cases hm : m = 0
    . subst hm; rw [if_pos rfl]; symm; classical
      rw [evalZCoeff_eq_sum zK 0 (embedPS p * theta3 u t) k {0}, sum_singleton, zpow_zero,
        val_one, mul_one, zero_mul, sub_zero]
      intro a ha; rw [mem_singleton]; exact hsupp a _ ha
    . rw [if_neg hm]; by_contra hne; exact hm (hsupp m k hne)
  have hscale_ev : ∀ k : ℤ,
      evalZCoeff zK 0 (C (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * J23 * theta3 (w₀ * a₁ ^ 3) (r - 2) +
        C (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * J31 * theta3 (w₀ * a₂ ^ 3) (r - 2) +
        C (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * J12 * theta3 (w₀ * a₃ ^ 3) (r - 2)) k =
      ((a₂ ^ (r - 3) : Kˣ) : K) * evalZCoeff zK 0 (mapTheta φ (DObst r)) k := by
    intro k
    have hmap_exp : mapTheta φ (DObst r) =
        monomial (r - 2) 0 1 * J23 * theta3Z 2 bK⁻¹ (r - 2) +
        -(monomial (-1) 0 1 * JProd bK⁻¹ * theta3Z (-1) bK⁻¹ (r - 2)) +
        monomial (-1) 0 ((bK ^ (r - 2) : Kˣ) : K) * JProd 1 * theta3Z (-1) (bK ^ 2) (r - 2) := by
      dsimp only [DObst]
      change mapThetaHom φ _ = _
      simp only [map_add, map_neg, map_mul]
      change mapTheta φ (monomial (r - 2) 0 1) * mapTheta φ (embedPS _) * mapTheta φ (theta3Z 2 laurentT⁻¹ (r - 2)) +
        -(mapTheta φ (monomial (-1) 0 1) * mapTheta φ (JProd laurentT⁻¹) * mapTheta φ (theta3Z (-1) laurentT⁻¹ (r - 2))) +
        mapTheta φ (monomial (-1) 0 _) * mapTheta φ (JProd 1) * mapTheta φ (theta3Z (-1) (laurentT ^ 2) (r - 2)) = _
      rw [mapTheta_monomial, mapTheta_monomial, mapTheta_monomial, mapTheta_embedPS,
        map_evalZPS, mapTheta_JProd, mapTheta_JProd, hth_map, hth_map, hth_map]
      simp only [map_one, map_inv, map_pow]
      have hlt : Units.map φ.toMonoidHom laurentT = bK := laurentEvalHom_laurentT bK
      rw [hlt]
      have hJb_eq : bK⁻¹ = a₂ * a₃⁻¹ := by dsimp [bK]; rw [mul_inv, inv_inv]; exact mul_comm _ _
      have hbpow : φ ((laurentT ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) = ((bK ^ (r - 2) : Kˣ) : K) := by
        have := congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) laurentT (r - 2))
        rw [hlt] at this; exact this
      rw [hJb_eq, hbpow]
    rw [hmap_exp, evalZCoeff_add, evalZCoeff_add, evalZCoeff_add, evalZCoeff_add, evalZCoeff_neg,
      mul_add, mul_add, mul_neg]
    have ht1 : evalZCoeff zK 0 (C (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * J23 * theta3 (w₀ * a₁ ^ 3) (r - 2)) k =
        ((a₂ ^ (r - 3) : Kˣ) : K) * evalZCoeff zK 0 (monomial (r - 2) 0 1 * J23 * theta3Z 2 bK⁻¹ (r - 2)) k := by
      have hmul1 : C (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * J23 * theta3 (w₀ * a₁ ^ 3) (r - 2) =
          monomial 0 0 (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * (J23 * theta3 (w₀ * a₁ ^ 3) (r - 2)) := by
        rw [mul_assoc]; rfl
      have hmul2 : monomial (r - 2) 0 (1 : K) * J23 * theta3Z 2 bK⁻¹ (r - 2) =
          monomial (r - 2) 0 1 * (J23 * theta3Z 2 bK⁻¹ (r - 2)) := by ring
      rw [hmul1, hmul2]; simp only [evalZCoeff_monomial_mul, sub_zero, zpow_zero, val_one, mul_one, one_mul]
      have hcoef : ((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K) = ((a₂ ^ (r - 3) : Kˣ) : K) * ((zK ^ (r - 2) : Kˣ) : K) := by
        have : a₁ * a₂⁻¹ * a₁ ^ (r - 3) = a₂ ^ (r - 3) * (a₁ * a₂⁻¹) ^ (r - 2) := by
          rw [mul_zpow, inv_zpow, show r - 2 = 1 + (r - 3) by ring, zpow_add, zpow_add, zpow_one, zpow_one, mul_inv]
          calc a₁ * a₂⁻¹ * a₁ ^ (r - 3)
              = (a₂ ^ (r - 3) * (a₂ ^ (r - 3))⁻¹) * (a₁ * a₂⁻¹ * a₁ ^ (r - 3)) := by rw [mul_inv_cancel, one_mul]
            _ = a₂ ^ (r - 3) * (a₁ * a₁ ^ (r - 3) * (a₂⁻¹ * (a₂ ^ (r - 3))⁻¹)) := by ac_rfl
        exact congrArg Units.val this
      have hw : bK⁻¹ * zK ^ (2 : ℤ) = w₀ * a₁ ^ 3 := by
        apply mul_right_cancel (b := a₁ * a₂ ^ 2 * a₃)
        dsimp [bK, zK, w₀]
        rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, mul_pow, inv_pow, mul_inv, inv_inv]
        have hL : a₃⁻¹ * a₂ * (a₁ ^ 2 * (a₂ ^ 2)⁻¹) * (a₁ * a₂ ^ 2 * a₃) = a₁ ^ 3 * a₂ := by
          calc a₃⁻¹ * a₂ * (a₁ ^ 2 * (a₂ ^ 2)⁻¹) * (a₁ * a₂ ^ 2 * a₃)
              = (a₃⁻¹ * a₃) * ((a₂ ^ 2)⁻¹ * a₂ ^ 2) * (a₁ ^ 2 * a₁ * a₂) := by ac_rfl
            _ = a₁ ^ 2 * a₁ * a₂ := by rw [inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]
            _ = a₁ ^ 3 * a₂ := Units.ext (by push_cast; ring)
        have hR : (a₁ * a₂ * a₃)⁻¹ * a₁ ^ 3 * (a₁ * a₂ ^ 2 * a₃) = a₁ ^ 3 * a₂ := by
          rw [show a₁ * a₂ ^ 2 * a₃ = (a₁ * a₂ * a₃) * a₂ from Units.ext (by push_cast; ring)]
          calc (a₁ * a₂ * a₃)⁻¹ * a₁ ^ 3 * (a₁ * a₂ * a₃ * a₂)
              = ((a₁ * a₂ * a₃)⁻¹ * (a₁ * a₂ * a₃)) * (a₁ ^ 3 * a₂) := by ac_rfl
            _ = a₁ ^ 3 * a₂ := by rw [inv_mul_cancel, one_mul]
        rw [hL, hR]
      have hth : ∀ j, evalZCoeff zK 0 (theta3 (w₀ * a₁ ^ 3) (r - 2)) j =
          evalZCoeff zK 0 (theta3Z 2 bK⁻¹ (r - 2)) j := fun j => by
        rw [theta3, evalZCoeff_theta3Z, evalZCoeff_theta3Z, zpow_zero, mul_one, hw]
      rw [hcoef, mul_assoc]
      congr 1
      simpa [one_mul] using evalZCoeff_mul_congr zK J23 J23 (theta3 (w₀ * a₁ ^ 3) (r - 2)) (theta3Z 2 bK⁻¹ (r - 2)) 1
        (fun j => by rw [one_mul]) hth k
    have ht2 : evalZCoeff zK 0 (C (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * J31 * theta3 (w₀ * a₂ ^ 3) (r - 2)) k =
        -(((a₂ ^ (r - 3) : Kˣ) : K) * evalZCoeff zK 0 (monomial (-1) 0 1 * JProd bK⁻¹ * theta3Z (-1) bK⁻¹ (r - 2)) k) := by
      have hmul1 : C (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * J31 * theta3 (w₀ * a₂ ^ 3) (r - 2) =
          monomial 0 0 (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * (J31 * theta3 (w₀ * a₂ ^ 3) (r - 2)) := by
        rw [mul_assoc]; rfl
      have hmul2 : monomial (-1) 0 (1 : K) * JProd bK⁻¹ * theta3Z (-1) bK⁻¹ (r - 2) =
          monomial (-1) 0 1 * (JProd bK⁻¹ * theta3Z (-1) bK⁻¹ (r - 2)) := by ring
      rw [hmul1, hmul2]; simp only [evalZCoeff_monomial_mul, sub_zero, zpow_zero, val_one, mul_one, one_mul]
      have hJeq : ∀ j : ℤ, evalZCoeff zK 0 (JProd bK⁻¹) j =
          -(((a₁ * a₃⁻¹ : Kˣ) : K)) * evalZCoeff zK 0 J31 j := by
        intro j
        rw [evalZCoeff_embedPS]
        by_cases hj : 0 ≤ j
        . lift j to ℕ using hj
          rw [if_pos (natCast_nonneg j), toNat_natCast, <- evalZPS_coeff, <- scaleZ_JProd bK⁻¹,
            evalZPS_scaleZ]
          have hinv := congrArg (pK j) (evalZPS_JProd_inv (a₃ * a₁⁻¹))
          rw [map_neg, coeff_C_mul] at hinv
          have hu : bK⁻¹ * zK = (a₃ * a₁⁻¹)⁻¹ := by
            dsimp [bK, zK]; rw [mul_inv, inv_inv, mul_inv, inv_inv]
            calc a₃⁻¹ * a₂ * (a₁ * a₂⁻¹) = (a₂ * a₂⁻¹) * (a₃⁻¹ * a₁) := by ac_rfl
              _ = a₃⁻¹ * a₁ := by rw [mul_inv_cancel, one_mul]
          have hu2 : ((a₃ * a₁⁻¹)⁻¹ : Kˣ) = a₁ * a₃⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
          rw [hu, hinv, hu2]; ring
        . rw [if_neg hj, mul_zero]
          classical rw [evalZCoeff_eq_sum zK 0 (JProd bK⁻¹) j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg bK⁻¹ hm) hj
      have hw : bK⁻¹ * zK ^ (-1 : ℤ) = w₀ * a₂ ^ 3 := by
        apply mul_right_cancel (b := a₁ * a₂ * a₃)
        dsimp [bK, zK, w₀]
        rw [zpow_neg, zpow_one, mul_inv, inv_inv, mul_inv, inv_inv]
        have hL : a₃⁻¹ * a₂ * (a₁⁻¹ * a₂) * (a₁ * a₂ * a₃) = a₂ ^ 3 := by
          calc a₃⁻¹ * a₂ * (a₁⁻¹ * a₂) * (a₁ * a₂ * a₃)
              = (a₁⁻¹ * a₁) * (a₃⁻¹ * a₃) * (a₂ * a₂ * a₂) := by ac_rfl
            _ = a₂ * a₂ * a₂ := by rw [inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]
            _ = a₂ ^ 3 := Units.ext (by push_cast; ring)
        have hR : (a₁ * a₂ * a₃)⁻¹ * a₂ ^ 3 * (a₁ * a₂ * a₃) = a₂ ^ 3 := by
          calc (a₁ * a₂ * a₃)⁻¹ * a₂ ^ 3 * (a₁ * a₂ * a₃)
              = ((a₁ * a₂ * a₃)⁻¹ * (a₁ * a₂ * a₃)) * a₂ ^ 3 := by ac_rfl
            _ = a₂ ^ 3 := by rw [inv_mul_cancel, one_mul]
        rw [hL, hR]
      have hth : ∀ j, evalZCoeff zK 0 (theta3Z (-1) bK⁻¹ (r - 2)) j =
          evalZCoeff zK 0 (theta3 (w₀ * a₂ ^ 3) (r - 2)) j := fun j => by
        rw [theta3, evalZCoeff_theta3Z, evalZCoeff_theta3Z, zpow_zero, mul_one, hw]
      have hcoef : ((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K) =
          ((a₂ ^ (r - 3) : Kˣ) : K) * ((zK ^ (-1 : ℤ) : Kˣ) : K) * ((a₁ * a₃⁻¹ : Kˣ) : K) := by
        have : a₂ * a₃⁻¹ * a₂ ^ (r - 3) = a₂ ^ (r - 3) * (a₁ * a₂⁻¹) ^ (-1 : ℤ) * (a₁ * a₃⁻¹) := by
          rw [zpow_neg, zpow_one, mul_inv, inv_inv]
          calc a₂ * a₃⁻¹ * a₂ ^ (r - 3)
              = (a₁⁻¹ * a₁) * (a₂ * a₃⁻¹ * a₂ ^ (r - 3)) := by rw [inv_mul_cancel, one_mul]
            _ = a₂ ^ (r - 3) * (a₁⁻¹ * a₂) * (a₁ * a₃⁻¹) := by ac_rfl
        exact congrArg Units.val this
      have hmc := evalZCoeff_mul_congr zK (JProd bK⁻¹) J31 (theta3Z (-1) bK⁻¹ (r - 2)) (theta3 (w₀ * a₂ ^ 3) (r - 2))
        (-(((a₁ * a₃⁻¹ : Kˣ) : K))) hJeq hth k
      rw [hmc, hcoef]; ring
    have ht3 : evalZCoeff zK 0 (C (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * J12 * theta3 (w₀ * a₃ ^ 3) (r - 2)) k =
        ((a₂ ^ (r - 3) : Kˣ) : K) * evalZCoeff zK 0 (monomial (-1) 0 ((bK ^ (r - 2) : Kˣ) : K) * JProd 1 * theta3Z (-1) (bK ^ 2) (r - 2)) k := by
      have hmul1 : C (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * J12 * theta3 (w₀ * a₃ ^ 3) (r - 2) =
          monomial 0 0 (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * (J12 * theta3 (w₀ * a₃ ^ 3) (r - 2)) := by
        rw [mul_assoc]; rfl
      have hmul2 : monomial (-1) 0 ((bK ^ (r - 2) : Kˣ) : K) * JProd 1 * theta3Z (-1) (bK ^ 2) (r - 2) =
          monomial (-1) 0 ((bK ^ (r - 2) : Kˣ) : K) * (JProd 1 * theta3Z (-1) (bK ^ 2) (r - 2)) := by ring
      rw [hmul1, hmul2]; simp only [evalZCoeff_monomial_mul, sub_zero, zpow_zero, val_one, mul_one]
      have hJeq : ∀ j : ℤ, evalZCoeff zK 0 J12 j = 1 * evalZCoeff zK 0 (JProd (1 : Kˣ)) j := by
        intro j; rw [one_mul, evalZCoeff_embedPS]
        by_cases hj : 0 ≤ j
        . lift j to ℕ using hj; rw [if_pos (natCast_nonneg j), toNat_natCast, <- evalZPS_coeff]
        . rw [if_neg hj]; symm; classical rw [evalZCoeff_eq_sum zK 0 (JProd 1) j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg 1 hm) hj
      have hw : bK ^ 2 * zK ^ (-1 : ℤ) = w₀ * a₃ ^ 3 := by
        apply mul_right_cancel (b := a₁ * a₂ * a₃)
        dsimp [bK, zK, w₀]
        rw [zpow_neg, zpow_one, mul_pow, inv_pow, mul_inv, inv_inv]
        have hL : a₃ ^ 2 * (a₂ ^ 2)⁻¹ * (a₁⁻¹ * a₂) * (a₁ * a₂ * a₃) = a₃ ^ 3 := by
          calc a₃ ^ 2 * (a₂ ^ 2)⁻¹ * (a₁⁻¹ * a₂) * (a₁ * a₂ * a₃)
              = (a₁⁻¹ * a₁) * ((a₂ ^ 2)⁻¹ * (a₂ * a₂)) * (a₃ ^ 2 * a₃) := by ac_rfl
            _ = (a₁⁻¹ * a₁) * ((a₂ ^ 2)⁻¹ * a₂ ^ 2) * (a₃ ^ 2 * a₃) := by rw [sq]
            _ = a₃ ^ 2 * a₃ := by rw [inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]
            _ = a₃ ^ 3 := Units.ext (by push_cast; ring)
        have hR : (a₁ * a₂ * a₃)⁻¹ * a₃ ^ 3 * (a₁ * a₂ * a₃) = a₃ ^ 3 := by
          calc (a₁ * a₂ * a₃)⁻¹ * a₃ ^ 3 * (a₁ * a₂ * a₃)
              = ((a₁ * a₂ * a₃)⁻¹ * (a₁ * a₂ * a₃)) * a₃ ^ 3 := by ac_rfl
            _ = a₃ ^ 3 := by rw [inv_mul_cancel, one_mul]
        rw [hL, hR]
      have hth : ∀ j, evalZCoeff zK 0 (theta3 (w₀ * a₃ ^ 3) (r - 2)) j =
          evalZCoeff zK 0 (theta3Z (-1) (bK ^ 2) (r - 2)) j := fun j => by
        rw [theta3, evalZCoeff_theta3Z, evalZCoeff_theta3Z, zpow_zero, mul_one, hw]
      have hcoef : ((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K) =
          ((a₂ ^ (r - 3) : Kˣ) : K) * (((bK ^ (r - 2) : Kˣ) : K) * ((zK ^ (-1 : ℤ) : Kˣ) : K)) := by
        have : a₃ * a₁⁻¹ * a₃ ^ (r - 3) = a₂ ^ (r - 3) * ((a₃ * a₂⁻¹) ^ (r - 2) * (a₁ * a₂⁻¹) ^ (-1 : ℤ)) := by
          rw [mul_zpow, inv_zpow, zpow_neg, zpow_one, mul_inv, inv_inv,
            show r - 2 = 1 + (r - 3) by ring, zpow_add, zpow_add, zpow_one, zpow_one, mul_inv]
          calc a₃ * a₁⁻¹ * a₃ ^ (r - 3)
              = (a₂ ^ (r - 3) * (a₂ ^ (r - 3))⁻¹) * (a₂⁻¹ * a₂) * (a₃ * a₁⁻¹ * a₃ ^ (r - 3)) := by
                  rw [mul_inv_cancel, inv_mul_cancel, one_mul, one_mul]
            _ = a₂ ^ (r - 3) * (a₃ * a₃ ^ (r - 3) * (a₂⁻¹ * (a₂ ^ (r - 3))⁻¹) * (a₁⁻¹ * a₂)) := by ac_rfl
        exact congrArg Units.val this
      have hmc := evalZCoeff_mul_congr zK J12 (JProd 1) (theta3 (w₀ * a₃ ^ 3) (r - 2)) (theta3Z (-1) (bK ^ 2) (r - 2))
        1 hJeq hth k
      rw [one_mul] at hmc
      rw [hmc, hcoef]; ring
    rw [ht1, ht2, ht3]
  apply eq_iff; intro m k
  have hzero_coeff : (0 : TS K).coeff m k = 0 := rfl
  rw [hzero_coeff]
  have hCmul : ∀ (c : K) (p : PS K) (u : Kˣ) (t : ℤ),
      C c * embedPS p * theta3 u t = embedPS (pC c * p) * theta3 u t := by
    intro c p u t; congr 1; classical apply eq_iff; intro a b
    change (monomial 0 0 c * embedPS p).coeff a b = (embedPS (pC c * p)).coeff a b
    rw [monomial_mul_coeff, sub_zero, sub_zero, embedPS_coeff, embedPS_coeff]
    split_ifs with h
    . rw [coeff_C_mul]
    . simp
  rw [hCmul, hCmul, hCmul]
  rw [add_coeff, add_coeff, hcoeff_m0, hcoeff_m0, hcoeff_m0]
  by_cases hm : m = 0
  . subst hm; simp only [↓reduceIte]
    have hsum := hscale_ev k
    rw [hCmul, hCmul, hCmul, evalZCoeff_add, evalZCoeff_add, heval0 k, mul_zero] at hsum
    exact hsum
  . simp [hm]
theorem universal_ASD_3term (a₁ a₂ a₃ : Kˣ) :
    let w₀ : Kˣ := (a₁ * a₂ * a₃)⁻¹
    let J12 : TS K := embedPS (evalZPS (a₁ * a₂⁻¹) 0 (JProd 1))
    let J23 : TS K := embedPS (evalZPS (a₂ * a₃⁻¹) 0 (JProd 1))
    let J31 : TS K := embedPS (evalZPS (a₃ * a₁⁻¹) 0 (JProd 1))
    C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 * STilde a₁ (w₀ * a₁ ^ 3) 1 * JProd a₂ * JProd a₃ +
    C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 * STilde a₂ (w₀ * a₂ ^ 3) 1 * JProd a₃ * JProd a₁ +
    C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 * STilde a₃ (w₀ * a₃ ^ 3) 1 * JProd a₁ * JProd a₂ =
    -(embedPS (eulerProd (K := K) ^ 2) * J12 * J23 * J31) := by
  intro w₀ J12 J23 J31
  let L : TS K :=
    C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 * STilde a₁ (w₀ * a₁ ^ 3) 1 * JProd a₂ * JProd a₃ +
    C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 * STilde a₂ (w₀ * a₂ ^ 3) 1 * JProd a₃ * JProd a₁ +
    C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 * STilde a₃ (w₀ * a₃ ^ 3) 1 * JProd a₁ * JProd a₂
  let M : TS K := L + embedPS (eulerProd (K := K) ^ 2) * J12 * J23 * J31
  have hshiftL : shiftZ 1 L = L := by
    have hcyc : ∀ (c₁ c₂ c₃ : Kˣ), c₁ * c₂ * c₃ = w₀⁻¹ ->
        monomial 3 0 (1 : K) * (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃ -
            shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃)) =
          -(JProd c₁ * JProd c₂ * JProd c₃) *
            (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * theta3 (w₀ * c₁ ^ 3) (-2) +
              monomial 1 0 1 * (C (((c₁ ^ (-2 : ℤ) : Kˣ) : K)) * theta3 (w₀ * c₁ ^ 3) (-1)) +
              monomial 2 0 1 * (C (((c₁ ^ (-1 : ℤ) : Kˣ) : K)) * theta3 (w₀ * c₁ ^ 3) 0)) := by
      intro c₁ c₂ c₃ hprod
      have hS := STilde_shift c₁ (w₀ * c₁ ^ 3) 1
      rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 3 = -2 by norm_num,
        show (1 : ℤ) - 2 = -1 by norm_num] at hS
      have hJ2 := JProd_shift c₂
      have hJ3 := JProd_shift c₃
      have hmon : monomial 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) *
            monomial 1 0 (c₂ : K) * monomial 1 0 (c₃ : K) =
          monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) := by
        rw [monomial_mul_monomial, monomial_mul_monomial]
        have hu : c₁ * (w₀ * c₁ ^ 3) * c₂ * c₃ = c₁ ^ 3 := by
          have : c₁ * (w₀ * c₁ ^ 3) * c₂ * c₃ = (c₁ * c₂ * c₃) * w₀ * c₁ ^ 3 := Units.ext (by push_cast; ring)
          rw [this, hprod, inv_mul_cancel, one_mul]
        have hu' : ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * (c₂ : K) * (c₃ : K) = ((c₁ ^ 3 : Kˣ) : K) := by
          exact congrArg Units.val hu
        rw [hu']; congr 1
      have hmulJ : monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) *
            (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃ -
              shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃)) =
          -(JProd c₁ * JProd c₂ * JProd c₃) *
            (theta3 (w₀ * c₁ ^ 3) (-2) + monomial 1 0 (c₁ : K) * theta3 (w₀ * c₁ ^ 3) (-1) +
              monomial 2 0 ((c₁ ^ 2 : Kˣ) : K) * theta3 (w₀ * c₁ ^ 3) 0) := by
        have hstep1 : -(monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) * shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃)) =
            -(monomial 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1)) * JProd c₂ * JProd c₃ := by
          rw [<- hmon, shiftZ_mul, shiftZ_mul]
          calc -(monomial 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * monomial 1 0 (c₂ : K) * monomial 1 0 (c₃ : K) *
                (shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1) * shiftZ 1 (JProd c₂) * shiftZ 1 (JProd c₃)))
              = -(monomial 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1)) *
                (monomial 1 0 (c₂ : K) * shiftZ 1 (JProd c₂)) * (monomial 1 0 (c₃ : K) * shiftZ 1 (JProd c₃)) := by ring
            _ = -(monomial 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1)) *
                (-JProd c₂) * (-JProd c₃) := by rw [hJ2, hJ3]
            _ = _ := by ring
        calc monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) *
              (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃ -
                shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃))
            = (-(monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) * shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃))) +
              (monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) * STilde c₁ (w₀ * c₁ ^ 3) 1) * JProd c₂ * JProd c₃ := by ring
          _ = (-(monomial 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1)) +
                monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) * STilde c₁ (w₀ * c₁ ^ 3) 1) * JProd c₂ * JProd c₃ := by
                rw [hstep1]; ring
          _ = _ := by rw [hS]; ring
      have hsc := congrArg (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * ·) hmulJ
      have hcL : C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) = monomial 3 0 (1 : K) := by
        change monomial 0 0 _ * monomial 3 0 _ = _
        rw [monomial_mul_monomial, zero_add, zero_add]
        have : c₁ ^ (-3 : ℤ) * c₁ ^ 3 = 1 := by
          have h3 : c₁ ^ (3 : ℕ) = c₁ ^ (3 : ℤ) := rfl
          rw [h3, <- zpow_add]; simp
        exact congrArg (monomial 3 0) (congrArg Units.val this)
      have hc1 : C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * monomial 1 0 (c₁ : K) =
          monomial 1 0 1 * C (((c₁ ^ (-2 : ℤ) : Kˣ) : K)) := by
        change monomial 0 0 _ * monomial 1 0 _ = monomial 1 0 1 * monomial 0 0 _
        simp only [monomial_mul_monomial, zero_add, add_zero, one_mul]
        have : c₁ ^ (-3 : ℤ) * c₁ = c₁ ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = (-3) + 1 by norm_num, zpow_add, zpow_one]
        exact congrArg (monomial 1 0) (congrArg Units.val this)
      have hc2 : C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * monomial 2 0 ((c₁ ^ 2 : Kˣ) : K) =
          monomial 2 0 1 * C (((c₁ ^ (-1 : ℤ) : Kˣ) : K)) := by
        change monomial 0 0 _ * monomial 2 0 _ = monomial 2 0 1 * monomial 0 0 _
        simp only [monomial_mul_monomial, zero_add, add_zero, one_mul]
        have : c₁ ^ (-3 : ℤ) * c₁ ^ 2 = c₁ ^ (-1 : ℤ) := by
          have h2 : c₁ ^ (2 : ℕ) = c₁ ^ (2 : ℤ) := rfl
          rw [h2, <- zpow_add]; norm_num
        exact congrArg (monomial 2 0) (congrArg Units.val this)
      calc monomial 3 0 (1 : K) * (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃ -
              shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃))
          = C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * (monomial 3 0 ((c₁ ^ 3 : Kˣ) : K) *
              (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃ -
                shiftZ 1 (STilde c₁ (w₀ * c₁ ^ 3) 1 * JProd c₂ * JProd c₃))) := by rw [<- mul_assoc, hcL]
        _ = C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * (-(JProd c₁ * JProd c₂ * JProd c₃) *
              (theta3 (w₀ * c₁ ^ 3) (-2) + monomial 1 0 (c₁ : K) * theta3 (w₀ * c₁ ^ 3) (-1) +
                monomial 2 0 ((c₁ ^ 2 : Kˣ) : K) * theta3 (w₀ * c₁ ^ 3) 0)) := hsc
        _ = -(JProd c₁ * JProd c₂ * JProd c₃) *
              (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * theta3 (w₀ * c₁ ^ 3) (-2) +
                (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * monomial 1 0 (c₁ : K)) * theta3 (w₀ * c₁ ^ 3) (-1) +
                (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * monomial 2 0 ((c₁ ^ 2 : Kˣ) : K)) * theta3 (w₀ * c₁ ^ 3) 0) := by ring
        _ = _ := by rw [hc1, hc2]; ring
    have hshC : ∀ c : K, shiftZ 1 (C c) = C c := fun c => by
      apply eq_iff; intro m n; rw [shiftZ_coeff]
      by_cases hm : m = 0
      . subst hm; simp
      . change (if m = 0 /\ n - 1 * m = 0 then c else 0) = if m = 0 /\ n = 0 then c else 0; simp [hm]
    have hCmulC : ∀ u v : Kˣ, C (u : K) * C (v : K) = C ((u * v : Kˣ) : K) := fun u v => by
      change monomial 0 0 _ * monomial 0 0 _ = monomial 0 0 _
      rw [monomial_mul_monomial, zero_add]; rfl
    have hcyc1 := hcyc a₁ a₂ a₃ (by dsimp [w₀]; exact (inv_inv _).symm)
    have hcyc2 := hcyc a₂ a₃ a₁ (by dsimp [w₀]; rw [inv_inv]; exact Units.ext (by push_cast; ring))
    have hcyc3 := hcyc a₃ a₁ a₂ (by dsimp [w₀]; rw [inv_inv]; exact Units.ext (by push_cast; ring))
    have hD0 := D_sum_eq_zero a₁ a₂ a₃ 0 (Or.inl rfl)
    have hD1 := D_sum_eq_zero a₁ a₂ a₃ 1 (Or.inr (Or.inl rfl))
    have hD2 := D_sum_eq_zero a₁ a₂ a₃ 2 (Or.inr (Or.inr rfl))
    rw [show (0 : ℤ) - 3 = -3 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num] at hD0
    rw [show (1 : ℤ) - 3 = -2 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num] at hD1
    rw [show (2 : ℤ) - 3 = -1 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num] at hD2
    have hLdiff : monomial 3 0 (1 : K) * (L - shiftZ 1 L) = 0 := by
      have hshL_exp : shiftZ 1 L =
          C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 * shiftZ 1 (STilde a₁ (w₀ * a₁ ^ 3) 1 * JProd a₂ * JProd a₃) +
          C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 * shiftZ 1 (STilde a₂ (w₀ * a₂ ^ 3) 1 * JProd a₃ * JProd a₁) +
          C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 * shiftZ 1 (STilde a₃ (w₀ * a₃ ^ 3) 1 * JProd a₁ * JProd a₂) := by
        dsimp only [L, J12, J23, J31]
        simp only [shiftZ_add, shiftZ_mul, hshC, shiftZ_embedPS]; ring
      calc monomial 3 0 (1 : K) * (L - shiftZ 1 L)
          = C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 *
              (monomial 3 0 (1 : K) * (STilde a₁ (w₀ * a₁ ^ 3) 1 * JProd a₂ * JProd a₃ -
                shiftZ 1 (STilde a₁ (w₀ * a₁ ^ 3) 1 * JProd a₂ * JProd a₃))) +
            C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 *
              (monomial 3 0 (1 : K) * (STilde a₂ (w₀ * a₂ ^ 3) 1 * JProd a₃ * JProd a₁ -
                shiftZ 1 (STilde a₂ (w₀ * a₂ ^ 3) 1 * JProd a₃ * JProd a₁))) +
            C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 *
              (monomial 3 0 (1 : K) * (STilde a₃ (w₀ * a₃ ^ 3) 1 * JProd a₁ * JProd a₂ -
                shiftZ 1 (STilde a₃ (w₀ * a₃ ^ 3) 1 * JProd a₁ * JProd a₂))) := by
              rw [hshL_exp]; dsimp only [L]; ring
        _ = -(JProd a₁ * JProd a₂ * JProd a₃) *
              ((C (((a₁ * a₂⁻¹ * a₁ ^ (-3 : ℤ) : Kˣ) : K)) * J23 * theta3 (w₀ * a₁ ^ 3) (-2) +
                C (((a₂ * a₃⁻¹ * a₂ ^ (-3 : ℤ) : Kˣ) : K)) * J31 * theta3 (w₀ * a₂ ^ 3) (-2) +
                C (((a₃ * a₁⁻¹ * a₃ ^ (-3 : ℤ) : Kˣ) : K)) * J12 * theta3 (w₀ * a₃ ^ 3) (-2)) +
              monomial 1 0 1 *
                (C (((a₁ * a₂⁻¹ * a₁ ^ (-2 : ℤ) : Kˣ) : K)) * J23 * theta3 (w₀ * a₁ ^ 3) (-1) +
                C (((a₂ * a₃⁻¹ * a₂ ^ (-2 : ℤ) : Kˣ) : K)) * J31 * theta3 (w₀ * a₂ ^ 3) (-1) +
                C (((a₃ * a₁⁻¹ * a₃ ^ (-2 : ℤ) : Kˣ) : K)) * J12 * theta3 (w₀ * a₃ ^ 3) (-1)) +
              monomial 2 0 1 *
                (C (((a₁ * a₂⁻¹ * a₁ ^ (-1 : ℤ) : Kˣ) : K)) * J23 * theta3 (w₀ * a₁ ^ 3) 0 +
                C (((a₂ * a₃⁻¹ * a₂ ^ (-1 : ℤ) : Kˣ) : K)) * J31 * theta3 (w₀ * a₂ ^ 3) 0 +
                C (((a₃ * a₁⁻¹ * a₃ ^ (-1 : ℤ) : Kˣ) : K)) * J12 * theta3 (w₀ * a₃ ^ 3) 0)) := by
              rw [hcyc1, hcyc2, hcyc3]
              simp only [<- hCmulC]; ring
        _ = 0 := by rw [hD0, hD1, hD2]; ring
    have hinv := congrArg (monomial (-3) 0 (1 : K) * ·) hLdiff
    rw [mul_zero, <- mul_assoc, monomial_mul_monomial, mul_one] at hinv
    have h1 : monomial (-3 + 3) (0 + 0) (1 : K) = 1 := rfl
    rw [h1, one_mul] at hinv
    exact (sub_eq_zero.1 hinv).symm
  have hshiftM : shiftZ 1 M = M := by
    dsimp only [M]
    rw [shiftZ_add, shiftZ_mul, shiftZ_mul, shiftZ_mul, shiftZ_embedPS, shiftZ_embedPS,
      shiftZ_embedPS, shiftZ_embedPS, hshiftL]
  have hconst : ∀ m k : ℤ, m ≠ 0 -> M.coeff m k = 0 := fun m k hm => liouville_const (by norm_num : (1 : ℤ) ≠ 0) hshiftM hm
  have hevalM : ∀ k : ℤ, evalZCoeff a₁⁻¹ 0 M k = 0 := by
    have hST_nn : ∀ (c u : Kˣ) (m k : ℤ), (STilde c u 1).coeff m k ≠ 0 -> 0 ≤ k := by
      intro c u m k hne
      have hex : ∃ n ∈ Icc (-(|k| + |(1 : ℤ)| + 2)) (|k| + |(1 : ℤ)| + 2),
          (if Even n then (1 : K) else -1) * ((u ^ n : Kˣ) : K) *
            (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨n, _, hn⟩
      have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
      have hsq := JDiv_support_sq c n m (k - n * (3 * n + 1) / 2 - 1 * n) hjnz
      have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
        rcases even_or_odd n with ⟨v, rfl⟩ | ⟨v, rfl⟩
        . have : (v + v) * (3 * (v + v) + 1) = 2 * (v * (3 * (v + v) + 1)) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
        . have : (2 * v + 1) * (3 * (2 * v + 1) + 1) = 2 * ((2 * v + 1) * (3 * v + 2)) := by ring
          rw [this, mul_ediv_cancel_left _ (by norm_num)]
      have hmain : 3 * n * n + 2 * n + m * m ≤ 2 * k := by linarith
      have h3n : 0 ≤ 3 * n * n + 2 * n := by
        by_cases h0 : n = 0
        . simp [h0]
        . by_cases hpos : 0 < n
          . nlinarith
          . have : n ≤ -1 := by omega
            nlinarith
      nlinarith [mul_self_nonneg m]
    have hC_nn : ∀ (r : K) (m k : ℤ), (C r).coeff m k ≠ 0 -> 0 ≤ k := fun r m k h => by
      by_contra hlt; apply h; simp [C, monomial, show k ≠ 0 by omega]
    have hE_nn : ∀ (p : PS K) (m k : ℤ), (embedPS p).coeff m k ≠ 0 -> 0 ≤ k := fun p m k h => by
      by_contra hlt; exact h (by rw [embedPS_coeff, if_neg (fun h' => hlt h'.2)])
    have hM_nn : ∀ m k, M.coeff m k ≠ 0 -> 0 ≤ k := by
      have hadd_nn : ∀ {f g : TS K}, (∀ m k, f.coeff m k ≠ 0 -> 0 ≤ k) -> (∀ m k, g.coeff m k ≠ 0 -> 0 ≤ k) ->
          ∀ m k, (f + g).coeff m k ≠ 0 -> 0 ≤ k := by
        intro f g hf hg m k h
        rw [add_coeff] at h
        by_cases h1 : f.coeff m k ≠ 0
        . exact hf m k h1
        . push Not at h1; exact hg m k fun h2 => h (by rw [h1, h2, add_zero])
      exact hadd_nn
        (hadd_nn
          (hadd_nn
            (mul_support_nonneg (mul_support_nonneg (mul_support_nonneg (mul_support_nonneg (hC_nn _) (hE_nn _)) (hST_nn _ _))
              (fun _ _ h => JProd_support_nonneg a₂ h)) (fun _ _ h => JProd_support_nonneg a₃ h))
            (mul_support_nonneg (mul_support_nonneg (mul_support_nonneg (mul_support_nonneg (hC_nn _) (hE_nn _)) (hST_nn _ _))
              (fun _ _ h => JProd_support_nonneg a₃ h)) (fun _ _ h => JProd_support_nonneg a₁ h)))
          (mul_support_nonneg (mul_support_nonneg (mul_support_nonneg (mul_support_nonneg (hC_nn _) (hE_nn _)) (hST_nn _ _))
            (fun _ _ h => JProd_support_nonneg a₁ h)) (fun _ _ h => JProd_support_nonneg a₂ h)))
        (mul_support_nonneg (mul_support_nonneg (mul_support_nonneg (hE_nn _) (hE_nn _)) (hE_nn _)) (hE_nn _))
    have hevalPS : evalZPS a₁⁻¹ 0 M = 0 := by
      have hJa1 : evalZPS a₁⁻¹ 0 (JProd a₁) = 0 := by
        rw [<- scaleZ_JProd a₁, evalZPS_scaleZ, mul_inv_cancel, evalZPS_one_JProd_one]
      have hJa2 : evalZPS a₁⁻¹ 0 (JProd a₂) = -(pC (((a₂ * a₁⁻¹ : Kˣ) : K)) * evalZPS (a₁ * a₂⁻¹) 0 (JProd 1)) := by
        rw [<- scaleZ_JProd a₂, evalZPS_scaleZ]
        have hu : a₂ * a₁⁻¹ = (a₁ * a₂⁻¹)⁻¹ := by group
        rw [hu, evalZPS_JProd_inv, <- hu]
      have hJa3 : evalZPS a₁⁻¹ 0 (JProd a₃) = evalZPS (a₃ * a₁⁻¹) 0 (JProd 1) := by
        rw [<- scaleZ_JProd a₃, evalZPS_scaleZ]
      have hST1 : evalZPS a₁⁻¹ 0 (STilde a₁ (w₀ * a₁ ^ 3) 1) = eulerProd ^ 2 := by
        ext n; rw [evalZPS_coeff, evalZCoeff_STilde_inv, if_pos (natCast_nonneg n), toNat_natCast]
      have hCe : ∀ r : K, evalZPS a₁⁻¹ 0 (C r) = pC r := fun r => by
        classical ext n; rw [evalZPS_coeff, evalZCoeff_eq_sum a₁⁻¹ 0 (C r) (n : ℤ) {0},
          sum_singleton, zpow_zero, val_one, mul_one, zero_mul, sub_zero, coeff_C]
        . by_cases hn : n = 0
          . subst hn; simp [C, monomial]
          . rw [if_neg hn]; simp [C, monomial, hn]
        . intro m hm; rw [mem_singleton]; by_contra hne; exact hm (by simp [C, monomial, hne])
      dsimp only [M, L]
      rw [evalZPS_add, evalZPS_add, evalZPS_add]
      have hmC : ∀ r : K, 0 ≤ (C r).minSlope 0 := fun r => minSlope_nonneg_of_support (hC_nn r)
      have hmS : ∀ (c u : Kˣ), 0 ≤ (STilde c u 1).minSlope 0 := fun c u => minSlope_nonneg_of_support (hST_nn c u)
      have hmM : ∀ {f g : TS K}, (∀ m k, f.coeff m k ≠ 0 -> 0 ≤ k) -> (∀ m k, g.coeff m k ≠ 0 -> 0 ≤ k) ->
          0 ≤ (f * g).minSlope 0 := fun hf hg => minSlope_nonneg_of_support (mul_support_nonneg hf hg)
      have hT1 : evalZPS a₁⁻¹ 0 (C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 * STilde a₁ (w₀ * a₁ ^ 3) 1 * JProd a₂ * JProd a₃) =
          -(eulerProd ^ 2 * evalZPS (a₁ * a₂⁻¹) 0 (JProd 1) * evalZPS (a₂ * a₃⁻¹) 0 (JProd 1) * evalZPS (a₃ * a₁⁻¹) 0 (JProd 1)) := by
        rw [evalZPS_mul a₁⁻¹ 0 (hmM (mul_support_nonneg (mul_support_nonneg (hC_nn _) (hE_nn _)) (hST_nn _ _)) (fun _ _ h => JProd_support_nonneg a₂ h)) (JProd_minSlope_zero a₃),
          evalZPS_mul a₁⁻¹ 0 (hmM (mul_support_nonneg (hC_nn _) (hE_nn _)) (hST_nn _ _)) (JProd_minSlope_zero a₂),
          evalZPS_mul a₁⁻¹ 0 (hmM (hC_nn _) (hE_nn _)) (hmS _ _),
          evalZPS_mul a₁⁻¹ 0 (hmC _) (embedPS_minSlope_zero _),
          hCe, evalZPS_embedPS, hST1, hJa2, hJa3]
        have hc1 : pC (((a₁ * a₂⁻¹ : Kˣ) : K)) * pC (((a₂ * a₁⁻¹ : Kˣ) : K)) = 1 := by
          rw [<- map_mul]; have : (a₁ * a₂⁻¹) * (a₂ * a₁⁻¹) = 1 := by group
          exact (congrArg pC (congrArg Units.val this)).trans (map_one pC)
        calc pC (((a₁ * a₂⁻¹ : Kˣ) : K)) * evalZPS (a₂ * a₃⁻¹) 0 (JProd 1) * eulerProd ^ 2 *
              -(pC (((a₂ * a₁⁻¹ : Kˣ) : K)) * evalZPS (a₁ * a₂⁻¹) 0 (JProd 1)) * evalZPS (a₃ * a₁⁻¹) 0 (JProd 1)
            = -((pC (((a₁ * a₂⁻¹ : Kˣ) : K)) * pC (((a₂ * a₁⁻¹ : Kˣ) : K))) *
                (eulerProd ^ 2 * evalZPS (a₁ * a₂⁻¹) 0 (JProd 1) * evalZPS (a₂ * a₃⁻¹) 0 (JProd 1) * evalZPS (a₃ * a₁⁻¹) 0 (JProd 1))) := by ring
          _ = _ := by rw [hc1, one_mul]
      have hT2 : evalZPS a₁⁻¹ 0 (C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 * STilde a₂ (w₀ * a₂ ^ 3) 1 * JProd a₃ * JProd a₁) = 0 := by
        rw [evalZPS_mul a₁⁻¹ 0 (hmM (mul_support_nonneg (mul_support_nonneg (hC_nn _) (hE_nn _)) (hST_nn _ _)) (fun _ _ h => JProd_support_nonneg a₃ h)) (JProd_minSlope_zero a₁),
          hJa1, mul_zero]
      have hT3 : evalZPS a₁⁻¹ 0 (C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 * STilde a₃ (w₀ * a₃ ^ 3) 1 * JProd a₁ * JProd a₂) = 0 := by
        rw [evalZPS_mul a₁⁻¹ 0 (hmM (mul_support_nonneg (mul_support_nonneg (hC_nn _) (hE_nn _)) (hST_nn _ _)) (fun _ _ h => JProd_support_nonneg a₁ h)) (JProd_minSlope_zero a₂),
          evalZPS_mul a₁⁻¹ 0 (hmM (mul_support_nonneg (hC_nn _) (hE_nn _)) (hST_nn _ _)) (JProd_minSlope_zero a₁),
          hJa1, mul_zero, zero_mul]
      have hT4 : evalZPS a₁⁻¹ 0 (embedPS (eulerProd (K := K) ^ 2) * J12 * J23 * J31) =
          eulerProd ^ 2 * evalZPS (a₁ * a₂⁻¹) 0 (JProd 1) * evalZPS (a₂ * a₃⁻¹) 0 (JProd 1) * evalZPS (a₃ * a₁⁻¹) 0 (JProd 1) := by
        rw [evalZPS_mul a₁⁻¹ 0 (hmM (mul_support_nonneg (hE_nn _) (hE_nn _)) (hE_nn _)) (embedPS_minSlope_zero _),
          evalZPS_mul a₁⁻¹ 0 (hmM (hE_nn _) (hE_nn _)) (embedPS_minSlope_zero _),
          evalZPS_mul a₁⁻¹ 0 (embedPS_minSlope_zero _) (embedPS_minSlope_zero _),
          evalZPS_embedPS, evalZPS_embedPS, evalZPS_embedPS, evalZPS_embedPS]
      rw [hT1, hT2, hT3, hT4]; ring
    intro k
    by_cases hk : 0 ≤ k
    . lift k to ℕ using hk
      have := congrArg (pK k) hevalPS
      simpa [evalZPS_coeff] using this
    . classical rw [evalZCoeff_eq_sum a₁⁻¹ 0 M k ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (hM_nn m k hm) hk
  have hM0 : M = 0 := by
    apply eq_iff; intro m k
    by_cases hm : m = 0
    . subst hm
      have he := hevalM k
      rw [evalZCoeff_eq_sum a₁⁻¹ 0 M k {0}, sum_singleton, zpow_zero, val_one, mul_one,
        zero_mul, sub_zero] at he
      . exact he
      . intro a ha; rw [mem_singleton]; by_contra hne; exact ha (hconst a _ hne)
    . exact hconst m k hm
  exact eq_neg_of_add_eq_zero_left hM0

section LocalK
variable {K : Type*} [CommRing K]

variable {K : Type*} [CommRing K]
lemma one_sub_mul_filter_parts (a : K) (P : ℕ -> Prop) [DecidablePred P] (m : ℕ) (hm : 0 < m)
    (hPm : ¬ P m) :
    (1 - pC a * X ^ m) *
      pM (fun n => ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x \/ x = m), a ^ p.parts.card) =
    pM (fun n => ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x), a ^ p.parts.card) := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_mk, mul_assoc, coeff_C_mul]
  have hX : pK n (X ^ m *
      pM (fun k => ∑ p ∈ (univ : Finset (Nat.Partition k)).filter (fun p => ∀ x ∈ p.parts, P x \/ x = m), a ^ p.parts.card)) =
      if m ≤ n then ∑ p ∈ (univ : Finset (Nat.Partition (n - m))).filter (fun p => ∀ x ∈ p.parts, P x \/ x = m), a ^ p.parts.card else 0 := by
    rw [coeff_X_pow_mul']
    split_ifs <;> simp
  rw [hX]
  let S := (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x \/ x = m)
  have hsplit : ∑ p ∈ S, a ^ p.parts.card =
      (∑ p ∈ S.filter (fun p => m ∉ p.parts), a ^ p.parts.card) +
      (∑ p ∈ S.filter (fun p => m ∈ p.parts), a ^ p.parts.card) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hS1 : S.filter (fun p => m ∉ p.parts) =
      (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x) := by
    ext p; simp only [S, mem_filter, mem_univ, true_and]
    constructor
    . rintro ⟨h1, h2⟩ x hx; rcases h1 x hx with hPx | rfl
      . exact hPx
      . exact absurd hx h2
    . intro h1; exact ⟨fun x hx => Or.inl (h1 x hx), fun hmem => hPm (h1 m hmem)⟩
  have hS2 : ∑ p ∈ S.filter (fun p => m ∈ p.parts), a ^ p.parts.card =
      a * (if m ≤ n then ∑ p ∈ (univ : Finset (Nat.Partition (n - m))).filter (fun p => ∀ x ∈ p.parts, P x \/ x = m), a ^ p.parts.card else 0) := by
    by_cases hmn : m ≤ n
    . rw [if_pos hmn, mul_sum]
      symm
      refine sum_bij (fun p hp =>
        ⟨m ::ₘ p.parts, fun hx => by rcases Multiset.mem_cons.1 hx with rfl | hx'; exact hm; exact p.parts_pos hx',
          by rw [Multiset.sum_cons, p.parts_sum]; omega⟩) ?_ ?_ ?_ ?_
      . intro p hp; simp only [S, mem_filter, mem_univ, true_and] at hp ⊢
        refine ⟨fun x hx => ?_, Multiset.mem_cons_self m p.parts⟩
        rcases Multiset.mem_cons.1 hx with rfl | hx'
        . exact Or.inr rfl
        . exact hp x hx'
      . intro p₁ _ p₂ _ h
        apply Nat.Partition.ext
        have h' := congrArg Nat.Partition.parts h; dsimp only at h'
        exact Multiset.cons_inj_right m |>.1 h'
      . intro q hq; simp only [S, mem_filter, mem_univ, true_and] at hq
        refine ⟨⟨q.parts.erase m, fun hx => q.parts_pos (Multiset.mem_of_mem_erase hx), ?_⟩, ?_, ?_⟩
        . have := Multiset.sum_cons m (q.parts.erase m)
          rw [Multiset.cons_erase hq.2, q.parts_sum] at this; omega
        . simp only [mem_filter, mem_univ, true_and]
          exact fun x hx => hq.1 x (Multiset.mem_of_mem_erase hx)
        . exact Nat.Partition.ext (Multiset.cons_erase hq.2)
      . intro p _; simp [pow_succ']
    . rw [if_neg hmn, mul_zero]
      refine sum_eq_zero fun p hp => ?_
      have hmem := (mem_filter.1 hp).2
      have hle : m ≤ p.parts.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) m hmem
      rw [p.parts_sum] at hle; exact absurd hle hmn
  rw [hsplit, hS1, hS2]; ring
noncomputable def gePartGF (a : K) (k : ℕ) : PS K :=
  pM fun n =>
    ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, k < x),
      a ^ p.parts.card
lemma qpochPS_mul_gePartGF (a : K) (k : ℕ) : qpochPS a * gePartGF a k = qpochPSFin a k := by
  ext n
  let M := max n k + 1
  have hq : pK n (qpochPS a * gePartGF a k) =
      pK n (qpochPSFin a M * gePartGF a k) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine sum_congr rfl fun j hj => ?_
    have hjm : j < M := by have := mem_range.1 hj; omega
    rw [qpochPSFin_coeff_eq_qpochPS a hjm]
  rw [hq]
  have hrange : ∀ d : ℕ,
      (∏ j ∈ range d, (1 - pC a * X ^ (k + j + 1))) *
        pM (fun m => ∑ p ∈ (univ : Finset (Nat.Partition m)).filter
          (fun p => ∀ x ∈ p.parts, k < x /\ x ≤ k + d), a ^ p.parts.card) = 1 := by
    intro d; induction d with
    | zero =>
      simp only [range_zero, prod_empty, one_mul, add_zero]
      ext m; rw [coeff_mk, coeff_one]
      by_cases hm : m = 0
      . subst hm
        have huniq : (univ : Finset (Nat.Partition 0)).filter (fun p => ∀ x ∈ p.parts, k < x /\ x ≤ k) =
            {⟨0, fun h => absurd h (Multiset.notMem_zero _), rfl⟩} := by
          ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          . intro _; apply Nat.Partition.ext
            by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
            have := p.parts_pos hx; have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx; rw [p.parts_sum] at this; omega
          . rintro rfl x hx; exact absurd hx (Multiset.notMem_zero x)
        rw [huniq, sum_singleton]; simp
      . rw [if_neg hm]; refine sum_eq_zero fun p hp => ?_
        have hne : p.parts ≠ 0 := fun h0 => hm (by rw [<- p.parts_sum, h0]; rfl)
        rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
        have := (mem_filter.1 hp).2 x hx; omega
    | succ d ih =>
      rw [prod_range_succ, mul_assoc]
      have hstep := one_sub_mul_filter_parts a (fun x => k < x /\ x ≤ k + d) (k + d + 1) (by omega) (by omega)
      have heq : pM (fun m => ∑ p ∈ (univ : Finset (Nat.Partition m)).filter
            (fun p => ∀ x ∈ p.parts, k < x /\ x ≤ k + (d + 1)), a ^ p.parts.card) =
          pM (fun m => ∑ p ∈ (univ : Finset (Nat.Partition m)).filter
            (fun p => ∀ x ∈ p.parts, (k < x /\ x ≤ k + d) \/ x = k + d + 1), a ^ p.parts.card) := by
        ext m; simp only [coeff_mk]; congr 1; ext p
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h x hx => by have := h x hx; omega, fun h x hx => by rcases h x hx with h1 | rfl <;> omega⟩
      rw [heq, hstep, ih]
  have hM_ge : k ≤ M := by omega
  have hprod_split : qpochPSFin a M =
      qpochPSFin a k * ∏ j ∈ range (M - k), (1 - pC a * X ^ (k + j + 1)) := by
    have : M = k + (M - k) := by omega
    conv_lhs => rw [this, qpochPSFin, Finset.prod_range_add]
    rfl
  have hge_eq : ∀ j ≤ n, pK j (gePartGF a k) =
      pK j (pM fun m => ∑ p ∈ (univ : Finset (Nat.Partition m)).filter
        (fun p => ∀ x ∈ p.parts, k < x /\ x ≤ k + (M - k)), a ^ p.parts.card) := by
    intro j hj; simp only [gePartGF, coeff_mk]; congr 1; ext p
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h x hx => ⟨h x hx, by
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx; rw [p.parts_sum] at this; omega⟩,
      fun h x hx => (h x hx).1⟩
  have hmul_eq : pK n (qpochPSFin a M * gePartGF a k) =
      pK n (qpochPSFin a M *
        pM fun m => ∑ p ∈ (univ : Finset (Nat.Partition m)).filter
          (fun p => ∀ x ∈ p.parts, k < x /\ x ≤ k + (M - k)), a ^ p.parts.card) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [hge_eq (n - j) (Nat.sub_le n j)]
  rw [hmul_eq, hprod_split, mul_assoc, hrange (M - k), mul_one]

noncomputable def invOneSubPS (a : K) (m : ℕ) : PS K :=
  pM fun n => if m = 0 then 0 else if m ∣ n then a ^ (n / m) else 0
lemma one_sub_mul_invOneSubPS (a : K) {m : ℕ} (hm : 0 < m) :
    (1 - pC a * X ^ m) * invOneSubPS a m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    coeff_one]
  simp only [invOneSubPS, coeff_mk, if_neg (Nat.ne_of_gt hm)]
  by_cases hmn : m ≤ n
  . rw [if_pos hmn]
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0]
    by_cases hd : m ∣ n
    . have hd' : m ∣ n - m := Nat.dvd_sub hd (dvd_refl m)
      rw [if_pos hd, if_pos hd']
      have hdiv : n / m = (n - m) / m + 1 := by
        rcases hd with ⟨k, rfl⟩
        have hk : 1 ≤ k := by nlinarith
        have hsub : m * k - m = m * (k - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hsub, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm]; omega
      rw [hdiv, pow_succ', sub_self]
    . have hd' : ¬ (m ∣ n - m) := fun h => hd (by
        rcases h with ⟨k, hk⟩; exact ⟨k + 1, by rw [mul_add, mul_one]; omega⟩)
      rw [if_neg hd, if_neg hd', mul_zero, sub_zero]
  . rw [if_neg hmn, mul_zero, sub_zero]
    by_cases hn0 : n = 0
    . subst hn0; simp
    . rw [if_neg hn0, if_neg]; intro hd
      rcases hd with ⟨k, rfl⟩
      have hk : k ≠ 0 := fun h0 => hn0 (by simp [h0])
      have : m ≤ m * k := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk)
      omega

private lemma evalZCoeff_sub_ps (a : Kˣ) (s : ℤ) (f g : TS K) (n : ℤ) :
    evalZCoeff a s (f - g) n = evalZCoeff a s f n - evalZCoeff a s g n := by
  classical
  let Sf := (f.finite_below s n).toFinset.image Prod.fst
  let Sg := (g.finite_below s n).toFinset.image Prod.fst
  let S := Sf ∪ Sg
  rw [evalZCoeff_eq_sum a s (f - g) n S, evalZCoeff_eq_sum a s f n S, evalZCoeff_eq_sum a s g n S, <- sum_sub_distrib]
  . refine sum_congr rfl fun m _ => by rw [sub_coeff, sub_mul]
  . intro m hm; exact mem_union_right _ (mem_image.2 ⟨(m, n - s * m), (mtf _).2 ⟨by linarith, hm⟩, rfl⟩)
  . intro m hm; exact mem_union_left _ (mem_image.2 ⟨(m, n - s * m), (mtf _).2 ⟨by linarith, hm⟩, rfl⟩)
  . intro m hm; rw [sub_coeff] at hm
    by_cases hf : f.coeff m (n - s * m) ≠ 0
    . exact mem_union_left _ (mem_image.2 ⟨(m, n - s * m), (mtf _).2 ⟨by linarith, hf⟩, rfl⟩)
    . push Not at hf; rw [hf, zero_sub, neg_ne_zero] at hm
      exact mem_union_right _ (mem_image.2 ⟨(m, n - s * m), (mtf _).2 ⟨by linarith, hm⟩, rfl⟩)
private lemma evalZCoeff_one_ps (a : Kˣ) (s k : ℤ) :
    evalZCoeff a s (1 : TS K) k = if k = 0 then 1 else 0 := by
  classical
  rw [evalZCoeff_eq_sum a s 1 k {0}]
  . simp only [sum_singleton, mul_zero, sub_zero, zpow_zero, val_one, mul_one]
    change (if (0 : ℤ) = 0 /\ k = 0 then (1 : K) else 0) = if k = 0 then 1 else 0
    simp
  . intro m hm
    change (if m = 0 /\ k - s * m = 0 then (1 : K) else 0) ≠ 0 at hm
    split_ifs at hm with h
    . exact mem_singleton.2 h.1
    . exact absurd rfl hm
private lemma evalZCoeff_monomial_ps (a : Kˣ) (s m n : ℤ) (c : K) (k : ℤ) :
    evalZCoeff a s (monomial m n c) k = if k = n + s * m then c * ((a ^ m : Kˣ) : K) else 0 := by
  classical
  rw [evalZCoeff_eq_sum a s (monomial m n c) k {m}]
  . simp only [sum_singleton]
    change (if m = m /\ k - s * m = n then c else 0) * ((a ^ m : Kˣ) : K) = _
    by_cases h : k = n + s * m
    . rw [if_pos (by omega), if_pos h]
    . rw [if_neg (by omega), if_neg h, zero_mul]
  . intro j hj
    change (if j = m /\ k - s * j = n then c else 0) ≠ 0 at hj
    split_ifs at hj with h
    . exact mem_singleton.2 h.1
    . exact absurd rfl hj
lemma evalZPS_shiftZ1_qpochZPos (z : Kˣ) :
    evalZPS z 0 (shiftZ 1 (qpochZPos (1 : K))) = qpochPS (z : K) := by
  have hfin : ∀ M : ℕ, evalZPS z 0 (shiftZ 1 (qpochZPosFin (1 : K) M)) = qpochPSFin (z : K) M := by
    intro M; induction M with
    | zero =>
      ext n; rw [qpochZPosFin, range_zero, prod_empty, shiftZ_one, qpochPSFin,
        range_zero, prod_empty, evalZPS_coeff, evalZCoeff_one_ps, coeff_one]
      by_cases hn : n = 0 <;> simp [hn]
    | succ M ih =>
      have hfac_min : 0 ≤ (shiftZ 1 (1 - monomial 1 (M : ℤ) (1 : K))).minSlope 0 :=
        minSlope_nonneg_of_support fun a b hab => by
          rw [shiftZ_coeff, sub_coeff] at hab
          by_cases h1 : (1 : TS K).coeff a (b - 1 * a) ≠ 0
          . change (if a = 0 /\ b - 1 * a = 0 then (1 : K) else 0) ≠ 0 at h1
            split_ifs at h1 with h
            . omega
            . exact absurd rfl h1
          . push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hab
            change (if a = 1 /\ b - 1 * a = (M : ℤ) then (1 : K) else 0) ≠ 0 at hab
            split_ifs at hab with h
            . omega
            . exact absurd rfl hab
      have hM_min : 0 ≤ (shiftZ 1 (qpochZPosFin (1 : K) M)).minSlope 0 :=
        minSlope_nonneg_of_support fun a b hab => by
          rw [shiftZ_coeff] at hab
          obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) M hab
          have : 0 ≤ a * (a - 1) := by
            by_cases h0 : a = 0
            . simp [h0]
            . have : 1 ≤ a := by omega
              nlinarith
          omega
      have hfac_ev : evalZPS z 0 (shiftZ 1 (1 - monomial 1 (M : ℤ) (1 : K))) =
          1 - pC (z : K) * X ^ (M + 1) := by
        ext n; rw [shiftZ_sub, shiftZ_one, shiftZ_monomial, evalZPS_coeff, evalZCoeff_sub_ps,
          evalZCoeff_one_ps, evalZCoeff_monomial_ps, map_sub, coeff_one, coeff_C_mul,
          coeff_X_pow]
        simp only [zpow_one, one_mul, zero_mul, add_zero]
        by_cases h0 : n = 0
        . subst h0
          rw [Nat.cast_zero, if_pos rfl, if_neg (by omega : (0 : ℤ) ≠ (M : ℤ) + 1),
            if_pos rfl, if_neg (by omega : (0 : ℕ) ≠ M + 1)]; ring
        . by_cases h1 : n = M + 1
          . subst h1
            rw [if_neg (by omega), if_pos (by push_cast; ring), if_neg h0, if_pos rfl]; ring
          . have h1z : (n : ℤ) ≠ (M : ℤ) + 1 := by omega
            simp [h0, h1, h1z]
      have hqsucc : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) (1 : K)) := by
        simp only [qpochZPosFin, prod_range_succ]
      rw [hqsucc, shiftZ_mul, evalZPS_mul z 0 hM_min hfac_min, ih, hfac_ev, qpochPSFin_succ]
  ext n
  rw [<- qpochPSFin_coeff_eq_qpochPS (z : K) (M := n + 1) (lt_succ_self n), <- hfin (n + 1),
    evalZPS_coeff, evalZPS_coeff]
  classical
  let S := Icc (0 : ℤ) (n : ℤ)
  rw [evalZCoeff_eq_sum z 0 (shiftZ 1 (qpochZPos (1 : K))) (n : ℤ) S,
    evalZCoeff_eq_sum z 0 (shiftZ 1 (qpochZPosFin (1 : K) (n + 1))) (n : ℤ) S]
  . refine sum_congr rfl fun m hm => ?_
    rw [zero_mul, sub_zero, shiftZ_coeff, shiftZ_coeff]
    have hmn : m ≤ (n : ℤ) := (mem_Icc.1 hm).2
    have hm0 : 0 ≤ m := (mem_Icc.1 hm).1
    congr 1
    exact qpochZPos_coeff_eq (1 : K) (by omega)
  . intro m hm; simp only [zero_mul, sub_zero, shiftZ_coeff] at hm
    obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) (n + 1) hm
    have : m ≤ (n : ℤ) := by
      by_cases h0 : m = 0
      . omega
      . have hm1 : 1 ≤ m := by omega
        have hnn : 0 ≤ m * (m - 1) / 2 := ediv_nonneg (by nlinarith) (by norm_num)
        omega
    exact mem_Icc.2 ⟨h1, this⟩
  . intro m hm; simp only [zero_mul, sub_zero, shiftZ_coeff] at hm
    obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
    have : m ≤ (n : ℤ) := by
      by_cases h0 : m = 0
      . omega
      . have hm1 : 1 ≤ m := by omega
        have hnn : 0 ≤ m * (m - 1) / 2 := ediv_nonneg (by nlinarith) (by norm_num)
        omega
    exact mem_Icc.2 ⟨h1, this⟩
lemma evalZPS_qpochZNeg (z : Kˣ) : evalZPS z 0 (qpochZNeg (1 : K)) = qpochPS ((z⁻¹ : Kˣ) : K) := by
  rw [<- evalZPS_shiftZ1_qpochZPos z⁻¹]
  unfold qpochZNeg; classical ext n; rw [evalZPS_coeff, evalZPS_coeff]
  let S := ((shiftZ 1 (qpochZPos (1 : K))).finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum z 0 _ (n : ℤ) (S.image Neg.neg),
    evalZCoeff_eq_sum z⁻¹ 0 _ (n : ℤ) S, sum_image (by intro x _ y _ h; omega)]
  . refine sum_congr rfl fun m _ => ?_
    simp only [zero_mul, sub_zero, flipZ_coeff, neg_neg, zpow_neg, inv_zpow]
  . intro m hm
    exact mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩
  . intro m hm; rw [zero_mul, sub_zero, flipZ_coeff] at hm
    exact mem_image.2 ⟨-m, mem_image.2 ⟨(-m, (n : ℤ)),
      (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩, by ring⟩
lemma evalZPS_JDiv0_one (z : Kˣ) :
    evalZPS z 0 (JDiv0 (1 : Kˣ)) = qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) := by
  have hmin1 : 0 ≤ (shiftZ 1 (qpochZPos (1 : K))).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      rw [shiftZ_coeff] at hab; obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hab
      have : 0 ≤ a * (a - 1) := by
        by_cases h0 : a = 0
        . simp [h0]
        . have : 1 ≤ a := by omega
          nlinarith
      omega
  have hmin2 : 0 ≤ (qpochZNeg (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      obtain ⟨h1, h3⟩ := qpochZNeg_support (1 : K) hab
      have : 0 ≤ (-a) * (-a + 1) := by nlinarith
      omega
  rw [JDiv0, val_one, inv_one, val_one, evalZPS_mul z 0 hmin1 hmin2,
    evalZPS_shiftZ1_qpochZPos, evalZPS_qpochZNeg]
lemma evalZPS_JProd_one (z : Kˣ) :
    evalZPS z 0 (JProd (1 : Kˣ)) = (1 - pC (z : K)) * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K)) := by
  have hmin1 : 0 ≤ (1 - monomial 1 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      by_contra hlt; apply hab; rw [sub_coeff]
      have h0 : (1 : TS K).coeff a b = 0 := by
        change (if a = 0 /\ b = 0 then (1 : K) else 0) = 0; rw [if_neg (by omega)]
      have h1 : (monomial 1 0 (1 : K)).coeff a b = 0 := by
        change (if a = 1 /\ b = 0 then (1 : K) else 0) = 0; rw [if_neg (by omega)]
      rw [h0, h1, sub_self]
  have hmin2 : 0 ≤ (JDiv0 (1 : Kˣ)).minSlope 0 := JDiv0_minSlope_zero 1
  have h1 : evalZPS z 0 (1 - monomial 1 0 (1 : K)) = 1 - pC (z : K) := by
    ext n; rw [evalZPS_coeff, evalZCoeff_sub_ps, evalZCoeff_one_ps, evalZCoeff_monomial_ps, map_sub,
      coeff_one, coeff_C]
    simp only [zpow_one, one_mul, zero_mul, add_zero]
    by_cases hn : n = 0
    . subst hn; simp
    . simp [hn]
  rw [<- one_sub_mul_JDiv0 (1 : Kˣ), val_one, evalZPS_mul z 0 hmin1 hmin2, h1, evalZPS_JDiv0_one]

end LocalK


private lemma gePartGF_one_zero_eq_partGF :
    gePartGF (1 : W) 0 = pM fun n => (Fintype.card (Nat.Partition n) : W) := by
  ext n; rw [gePartGF, coeff_mk, coeff_mk]
  have hfilt : (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, 0 < x) = univ := by
    ext p; simp only [mem_filter, mem_univ, true_and, iff_true]
    intro x hx; exact p.parts_pos hx
  rw [hfilt]; simp

private lemma eulerProd_mul_partGF_direct :
    eulerProd (K := W) * (pM fun n => (Fintype.card (Nat.Partition n) : W)) = 1 := by
  have h := qpochPS_mul_gePartGF (1 : W) 0
  rw [qpochPS_one, gePartGF_one_zero_eq_partGF] at h
  simpa [qpochPSFin] using h


def sigmaNat (r n : ℕ) : ℕ := ∑ d ∈ n.divisors, d ^ r
noncomputable def sigmaPS (r : ℕ) : PS W :=
  pM fun n => if n = 0 then 0 else (sigmaNat r n : W)
@[simp] lemma sigmaPS_coeff (r n : ℕ) :
    pK n (sigmaPS r) = if n = 0 then 0 else (sigmaNat r n : W) := by
  unfold sigmaPS; exact coeff_mk n _
noncomputable def E2 : PS W := 1 - (24 : W) • sigmaPS 1
noncomputable def partGF : PS W := pM fun n => (Fintype.card (Nat.Partition n) : W)
lemma partGF_coeff (n : ℕ) :
    pK n partGF = (Fintype.card (Nat.Partition n) : W) := by
  unfold partGF; exact coeff_mk n _
lemma C_mul_eq_smul {R : Type*} [CommRing R] (c : R) (f : PS R) :
    pC c * f = c • f := by
  ext n; simp [coeff_C_mul]
lemma eulerProd_mul_partGF : eulerProd (K := W) * partGF = 1 := eulerProd_mul_partGF_direct
lemma invOneSubPS_coeff {K : Type*} [CommRing K] (a : K) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    pK n (invOneSubPS a m) = if m ∣ n then a ^ (n / m) else 0 := by
  simp [invOneSubPS, Nat.ne_of_gt hm]
lemma minSlope_ge_of_bound {K : Type*} [Zero K] (f : TS K) (r B : ℤ)
    (hB0 : B ≤ 0) (h : ∀ m n, f.coeff m n ≠ 0 -> B ≤ n + r * m) : B ≤ f.minSlope r := by
  classical
  unfold minSlope
  split_ifs with hs
  . exact Finset.le_inf' hs _ fun p hp => h p.1 p.2 ((mtf _).1 hp).2
  . exact hB0
lemma evalZCoeff_sub {K : Type*} [CommRing K] (a : Kˣ) (s : ℤ) (f g : TS K) (n : ℤ) :
    evalZCoeff a s (f - g) n = evalZCoeff a s f n - evalZCoeff a s g n := by
  rw [sub_eq_add_neg, evalZCoeff_add, evalZCoeff_neg, sub_eq_add_neg]
private lemma deltaPS_qpochPSFin_one (M : ℕ) :
    deltaPS (qpochPSFin (1 : W) M) =
      -(qpochPSFin (1 : W) M *
        ∑ j ∈ range M, ((j + 1 : W) • X ^ (j + 1)) * invOneSubPS (1 : W) (j + 1)) := by
  induction M with
  | zero => simp [qpochPSFin, deltaPS_one]
  | succ M ih =>
    rw [qpochPSFin_succ, deltaPS_mul, ih, deltaPS_sub, deltaPS_one, map_one, one_mul,
      deltaPS_X_pow, zero_sub, sum_range_succ, mul_add]
    have hcan : (1 - pC (1 : W) * X ^ (M + 1)) * invOneSubPS (1 : W) (M + 1) = 1 :=
      one_sub_mul_invOneSubPS (1 : W) (Nat.succ_pos M)
    rw [map_one, one_mul] at hcan
    have hsm : pC ((M + 1 : ℕ) : W) * X ^ (M + 1) =
        ((M + 1 : W) • (X : PS W) ^ (M + 1)) := by
      rw [C_mul_eq_smul]; push_cast; rfl
    rw [hsm]
    calc -(qpochPSFin (1 : W) M * ∑ j ∈ range M, ((j + 1 : W) • X ^ (j + 1)) * invOneSubPS (1 : W) (j + 1)) *
            (1 - X ^ (M + 1)) +
          qpochPSFin (1 : W) M * -(((M + 1 : W) • X ^ (M + 1)))
        = -(qpochPSFin (1 : W) M * (1 - X ^ (M + 1)) *
            ∑ j ∈ range M, ((j + 1 : W) • X ^ (j + 1)) * invOneSubPS (1 : W) (j + 1)) +
          -(qpochPSFin (1 : W) M * ((1 - X ^ (M + 1)) * invOneSubPS (1 : W) (M + 1)) *
            (((M + 1 : W) • X ^ (M + 1)))) := by
          rw [hcan]; ring
      _ = _ := by ring
private lemma coeff_lambert_sigma1 (n : ℕ) :
    pK n (∑ j ∈ range n,
      ((j + 1 : W) • X ^ (j + 1)) * invOneSubPS (1 : W) (j + 1)) =
    pK n (sigmaPS 1) := by
  rw [map_sum, sigmaPS_coeff]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sigmaNat, pow_one, Nat.cast_sum]
    have hterm : ∀ j ∈ range (k + 1),
        pK (k + 1) (((j + 1 : W) • X ^ (j + 1)) * invOneSubPS (1 : W) (j + 1)) =
        if (j + 1) ∣ (k + 1) then (j + 1 : W) else 0 := fun j hj => by
      have hle : j + 1 ≤ k + 1 := mem_range.1 hj
      rw [smul_mul_assoc, map_smul, coeff_X_pow_mul', if_pos hle, smul_eq_mul,
        invOneSubPS_coeff (1 : W) (Nat.succ_pos j)]
      have hdvd : (j + 1) ∣ (k + 1 - (j + 1)) ↔ (j + 1) ∣ (k + 1) := by
        constructor
        . rintro ⟨c, hc⟩; exact ⟨c + 1, by rw [mul_add_one]; omega⟩
        . rintro ⟨c, hc⟩; exact ⟨c - 1, by
            have hc1 : 1 ≤ c := by nlinarith
            have : (j + 1) * (c - 1) + (j + 1) = (j + 1) * c := by
              rw [<- mul_add_one, Nat.sub_add_cancel hc1]
            omega⟩
      simp only [hdvd]; split_ifs <;> simp
    rw [sum_congr rfl hterm, <- Finset.sum_filter]
    refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    . intro j hj
      have hj' := mem_filter.1 hj
      exact Nat.mem_divisors.2 ⟨hj'.2, Nat.succ_ne_zero k⟩
    . intro _ _ _ _ h; omega
    . intro d hd
      have hd' := Nat.mem_divisors.1 hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (Nat.succ_pos k)
      have hle : d ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hd'.1
      exact ⟨d - 1, mem_filter.2 ⟨mem_range.2 (by omega), by rw [Nat.sub_add_cancel hpos]; exact hd'.1⟩,
        Nat.sub_add_cancel hpos⟩
    . intro j _; push_cast; rfl
theorem deltaPS_eulerProd : deltaPS (eulerProd (K := W)) = -sigmaPS 1 * eulerProd := by
  ext n
  rw [deltaPS_coeff, <- qpochPS_one, <- qpochPSFin_coeff_eq_qpochPS (1 : W) (M := n + 1) (lt_succ_self n)]
  have hc := congrArg (pK n) (deltaPS_qpochPSFin_one (n + 1))
  rw [deltaPS_coeff] at hc
  rw [hc, neg_mul, map_neg, map_neg]; refine congrArg Neg.neg ?_
  rw [ps_coeff_mul, ps_coeff_mul]
  rw [<- Finset.sum_range_reflect (fun i => pK i (sigmaPS 1) * pK (n - i) (qpochPS 1))]
  refine sum_congr rfl fun i hi => ?_
  have hlt : i < n + 1 := mem_range.1 hi
  rw [Nat.add_sub_cancel, show n - (n - i) = i by omega,
    qpochPSFin_coeff_eq_qpochPS (1 : W) (M := n + 1) hlt, mul_comm]
  refine congrArg (· * pK i (qpochPS 1)) ?_
  have hsub : pK (n - i) (∑ j ∈ range (n + 1),
        ((j + 1 : W) • X ^ (j + 1)) * invOneSubPS (1 : W) (j + 1)) =
      pK (n - i) (∑ j ∈ range (n - i),
        ((j + 1 : W) • X ^ (j + 1)) * invOneSubPS (1 : W) (j + 1)) := by
    rw [map_sum, map_sum]; symm
    refine sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
    have hgt : n - i < j + 1 := by rw [mem_range] at hnot; omega
    rw [smul_mul_assoc, map_smul, coeff_X_pow_mul', if_neg (by omega), smul_zero]
  rw [hsub, coeff_lambert_sigma1]
noncomputable def expPS (a : W) : PS W :=
  pM fun k => a ^ k / (k.factorial : W)
@[simp] lemma expPS_coeff (a : W) (k : ℕ) :
    pK k (expPS a) = a ^ k / (k.factorial : W) := by
  unfold expPS; exact coeff_mk k _
lemma expPS_zero : expPS 0 = 1 := by
  ext k; rw [expPS_coeff, coeff_one]; cases k with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
lemma expPS_add (a b : W) : expPS a * expPS b = expPS (a + b) := by
  ext k
  rw [ps_coeff_mul, expPS_coeff]
  have hk0 : (k.factorial : W) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [add_pow, Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  have hle : i ≤ k := le_of_lt_succ (mem_range.1 hi)
  have hi0 : (i.factorial : W) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : W) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k - i))
  have hch : (k.choose i : W) * (i.factorial : W) * ((k - i).factorial : W) = (k.factorial : W) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [expPS_coeff, expPS_coeff]
  field_simp [hk0, hi0, hki0]
  rw [<- hch]; ring
noncomputable def expPSUnit (a : W) : (PS W)ˣ where
  val := expPS a
  inv := expPS (-a)
  val_inv := by rw [expPS_add, add_neg_cancel, expPS_zero]
  inv_val := by rw [expPS_add, neg_add_cancel, expPS_zero]
noncomputable abbrev dPS := PowerSeries.derivative W
lemma dPS_coeff (f : PS W) (k : ℕ) :
    pK k (dPS f) = ((k + 1 : ℕ) : W) * pK (k + 1) f := by
  rw [dPS, PowerSeries.coeff_derivative]; push_cast; ring
lemma dPS_C (a : W) : dPS (pC a) = 0 := by
  ext k; rw [dPS_coeff, coeff_C, if_neg (Nat.succ_ne_zero k), mul_zero, map_zero]
lemma dPS_mul (f g : PS W) : dPS (f * g) = dPS f * g + f * dPS g := by
  dsimp only [dPS]; rw [Derivation.leibniz]; simp [smul_eq_mul]; ring
lemma derivative_expPS (a : W) : dPS (expPS a) = pC a * expPS a := by
  ext k
  rw [dPS_coeff, coeff_C_mul, expPS_coeff, expPS_coeff]
  have hk0 : (k.factorial : W) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : W) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [hk0, hk1]
noncomputable abbrev embedQ (f : PS W) : PS (PS W) :=
  pF pC f
noncomputable def derivU (F : PS (PS W)) : PS (PS W) :=
  pM fun n => dPS (pK n F)
noncomputable def coeffU (k : ℕ) (F : PS (PS W)) : PS W :=
  pM fun n => pK k (pK n F)
@[simp] lemma coeffU_coeff (k n : ℕ) (F : PS (PS W)) :
    pK n (coeffU k F) = pK k (pK n F) := by
  unfold coeffU; exact coeff_mk n _
noncomputable def qpochU : PS (PS W) :=
  qpochPS (expPS 1) * qpochPS (expPS (-1))
lemma qsmul_eq_CC (c : W) (F : PS (PS W)) :
    c • F = pC (pC c) * F := by
  ext n k; simp [coeff_C_mul]
lemma coeff_qsmul (c : W) (n : ℕ) (F : PS (PS W)) :
    pK n (c • F) = c • pK n F := by
  rw [qsmul_eq_CC, coeff_C_mul, C_mul_eq_smul]

structure Jet5 (K : Type*) where
  c0 : K
  c1 : K
  c2 : K
  c3 : K
  c4 : K
namespace Jet5
variable {K : Type*}
lemma ext_iff {x y : Jet5 K} :
    x = y ↔ x.c0 = y.c0 /\ x.c1 = y.c1 /\ x.c2 = y.c2 /\ x.c3 = y.c3 /\ x.c4 = y.c4 := by
  cases x; cases y; simp
lemma ext {x y : Jet5 K} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) (h4 : x.c4 = y.c4) : x = y :=
  ext_iff.2 ⟨h0, h1, h2, h3, h4⟩
instance [CommRing K] : Zero (Jet5 K) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance [CommRing K] : One (Jet5 K) := ⟨⟨1, 0, 0, 0, 0⟩⟩
instance [CommRing K] : Add (Jet5 K) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩⟩
instance [CommRing K] : Neg (Jet5 K) :=
  ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4⟩⟩
instance [CommRing K] : Sub (Jet5 K) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4⟩⟩
instance [CommRing K] : Mul (Jet5 K) :=
  ⟨fun x y => ⟨
    x.c0 * y.c0,
    x.c0 * y.c1 + x.c1 * y.c0,
    x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0,
    x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0,
    x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0⟩⟩
instance [CommRing K] : CommRing (Jet5 K) where
  add_assoc a b c := by apply ext <;> exact add_assoc _ _ _
  zero_add a := by apply ext <;> exact zero_add _
  add_zero a := by apply ext <;> exact add_zero _
  add_comm a b := by apply ext <;> exact add_comm _ _
  neg_add_cancel a := by apply ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by apply ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    apply ext
    . show (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring
    . show (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
           a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring
    . show (a.c0 * b.c0) * c.c2 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c1 + (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c0 =
           a.c0 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) + a.c1 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c2 * (b.c0 * c.c0); ring
    . show (a.c0 * b.c0) * c.c3 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c2 + (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c1 +
             (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) * c.c0 =
           a.c0 * (b.c0 * c.c3 + b.c1 * c.c2 + b.c2 * c.c1 + b.c3 * c.c0) +
             a.c1 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
             a.c2 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c3 * (b.c0 * c.c0); ring
    . show (a.c0 * b.c0) * c.c4 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c3 + (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c2 +
             (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) * c.c1 +
             (a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0) * c.c0 =
           a.c0 * (b.c0 * c.c4 + b.c1 * c.c3 + b.c2 * c.c2 + b.c3 * c.c1 + b.c4 * c.c0) +
             a.c1 * (b.c0 * c.c3 + b.c1 * c.c2 + b.c2 * c.c1 + b.c3 * c.c0) +
             a.c2 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
             a.c3 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c4 * (b.c0 * c.c0); ring
  one_mul a := by
    apply ext
    . show 1 * a.c0 = a.c0; ring
    . show 1 * a.c1 + 0 * a.c0 = a.c1; ring
    . show 1 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c2; ring
    . show 1 * a.c3 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c3; ring
    . show 1 * a.c4 + 0 * a.c3 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c4; ring
  mul_one a := by
    apply ext
    . show a.c0 * 1 = a.c0; ring
    . show a.c0 * 0 + a.c1 * 1 = a.c1; ring
    . show a.c0 * 0 + a.c1 * 0 + a.c2 * 1 = a.c2; ring
    . show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 1 = a.c3; ring
    . show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 0 + a.c4 * 1 = a.c4; ring
  left_distrib a b c := by
    apply ext
    . show a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring
    . show a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) = (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring
    . show a.c0 * (b.c2 + c.c2) + a.c1 * (b.c1 + c.c1) + a.c2 * (b.c0 + c.c0) =
           (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0); ring
    . show a.c0 * (b.c3 + c.c3) + a.c1 * (b.c2 + c.c2) + a.c2 * (b.c1 + c.c1) + a.c3 * (b.c0 + c.c0) =
           (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) + (a.c0 * c.c3 + a.c1 * c.c2 + a.c2 * c.c1 + a.c3 * c.c0); ring
    . show a.c0 * (b.c4 + c.c4) + a.c1 * (b.c3 + c.c3) + a.c2 * (b.c2 + c.c2) + a.c3 * (b.c1 + c.c1) + a.c4 * (b.c0 + c.c0) =
           (a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0) + (a.c0 * c.c4 + a.c1 * c.c3 + a.c2 * c.c2 + a.c3 * c.c1 + a.c4 * c.c0); ring
  right_distrib a b c := by
    apply ext
    . show (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring
    . show (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 = (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring
    . show (a.c0 + b.c0) * c.c2 + (a.c1 + b.c1) * c.c1 + (a.c2 + b.c2) * c.c0 =
           (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0) + (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0); ring
    . show (a.c0 + b.c0) * c.c3 + (a.c1 + b.c1) * c.c2 + (a.c2 + b.c2) * c.c1 + (a.c3 + b.c3) * c.c0 =
           (a.c0 * c.c3 + a.c1 * c.c2 + a.c2 * c.c1 + a.c3 * c.c0) + (b.c0 * c.c3 + b.c1 * c.c2 + b.c2 * c.c1 + b.c3 * c.c0); ring
    . show (a.c0 + b.c0) * c.c4 + (a.c1 + b.c1) * c.c3 + (a.c2 + b.c2) * c.c2 + (a.c3 + b.c3) * c.c1 + (a.c4 + b.c4) * c.c0 =
           (a.c0 * c.c4 + a.c1 * c.c3 + a.c2 * c.c2 + a.c3 * c.c1 + a.c4 * c.c0) + (b.c0 * c.c4 + b.c1 * c.c3 + b.c2 * c.c2 + b.c3 * c.c1 + b.c4 * c.c0); ring
  zero_mul a := by
    apply ext
    . show 0 * a.c0 = 0; ring
    . show 0 * a.c1 + 0 * a.c0 = 0; ring
    . show 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring
    . show 0 * a.c3 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring
    . show 0 * a.c4 + 0 * a.c3 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring
  mul_zero a := by
    apply ext
    . show a.c0 * 0 = 0; ring
    . show a.c0 * 0 + a.c1 * 0 = 0; ring
    . show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 = 0; ring
    . show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 0 = 0; ring
    . show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 0 + a.c4 * 0 = 0; ring
  mul_comm a b := by
    apply ext
    . show a.c0 * b.c0 = b.c0 * a.c0; ring
    . show a.c0 * b.c1 + a.c1 * b.c0 = b.c0 * a.c1 + b.c1 * a.c0; ring
    . show a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 = b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0; ring
    . show a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 = b.c0 * a.c3 + b.c1 * a.c2 + b.c2 * a.c1 + b.c3 * a.c0; ring
    . show a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 = b.c0 * a.c4 + b.c1 * a.c3 + b.c2 * a.c2 + b.c3 * a.c1 + b.c4 * a.c0; ring
def ofRing [CommRing K] : K →+* Jet5 K where
  toFun a := ⟨a, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by
    apply ext
    . show a * b = a * b; rfl
    . show 0 = a * 0 + 0 * b; ring
    . show 0 = a * 0 + 0 * 0 + 0 * b; ring
    . show 0 = a * 0 + 0 * 0 + 0 * 0 + 0 * b; ring
    . show 0 = a * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * b; ring
  map_zero' := rfl
  map_add' a b := by
    apply ext
    . show a + b = a + b; rfl
    . show 0 = 0 + 0; ring
    . show 0 = 0 + 0; ring
    . show 0 = 0 + 0; ring
    . show 0 = 0 + 0; ring
def mapHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : Jet5 R →+* Jet5 S where
  toFun x := ⟨φ x.c0, φ x.c1, φ x.c2, φ x.c3, φ x.c4⟩
  map_one' := by apply ext <;> first | exact map_one φ | exact map_zero φ
  map_mul' x y := by
    apply ext
    . show φ (x.c0 * y.c0) = φ x.c0 * φ y.c0; exact map_mul φ _ _
    . show φ (x.c0 * y.c1 + x.c1 * y.c0) = φ x.c0 * φ y.c1 + φ x.c1 * φ y.c0; simp
    . show φ (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) = φ x.c0 * φ y.c2 + φ x.c1 * φ y.c1 + φ x.c2 * φ y.c0; simp
    . show φ (x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0) = φ x.c0 * φ y.c3 + φ x.c1 * φ y.c2 + φ x.c2 * φ y.c1 + φ x.c3 * φ y.c0; simp
    . show φ (x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0) = φ x.c0 * φ y.c4 + φ x.c1 * φ y.c3 + φ x.c2 * φ y.c2 + φ x.c3 * φ y.c1 + φ x.c4 * φ y.c0; simp
  map_zero' := by apply ext <;> exact map_zero φ
  map_add' x y := by apply ext <;> exact map_add φ _ _
def expVal (a : W) : Jet5 W := ⟨1, a, a ^ 2 / 2, a ^ 3 / 6, a ^ 4 / 24⟩
lemma expVal_zero : expVal 0 = 1 := by
  apply ext <;> (dsimp [expVal, OfNat.ofNat, One.one]; try norm_num)
lemma expVal_mul (a b : W) : expVal a * expVal b = expVal (a + b) := by
  apply ext
  . show 1 * 1 = 1; ring
  . show 1 * b + a * 1 = a + b; ring
  . show 1 * (b ^ 2 / 2) + a * b + (a ^ 2 / 2) * 1 = (a + b) ^ 2 / 2; ring
  . show 1 * (b ^ 3 / 6) + a * (b ^ 2 / 2) + (a ^ 2 / 2) * b + (a ^ 3 / 6) * 1 = (a + b) ^ 3 / 6; ring
  . show 1 * (b ^ 4 / 24) + a * (b ^ 3 / 6) + (a ^ 2 / 2) * (b ^ 2 / 2) + (a ^ 3 / 6) * b + (a ^ 4 / 24) * 1 = (a + b) ^ 4 / 24; ring
def expUnit (a : W) : (Jet5 W)ˣ where
  val := expVal a
  inv := expVal (-a)
  val_inv := by rw [expVal_mul, add_neg_cancel, expVal_zero]
  inv_val := by rw [expVal_mul, neg_add_cancel, expVal_zero]
lemma expUnit_zpow (a : W) (m : ℤ) : ((expUnit a ^ m : (Jet5 W)ˣ) : Jet5 W) = expVal ((m : W) * a) := by
  induction m using Int.induction_on with
  | zero => simp [expVal_zero]
  | succ j ih =>
    rw [zpow_add_one, val_mul, ih]
    change expVal ((j : W) * a) * expVal a = _
    rw [expVal_mul]; congr 1; push_cast; ring
  | pred j ih =>
    rw [zpow_sub_one, val_mul, ih]
    change expVal ((-(j : W)) * a) * expVal (-a) = _
    rw [expVal_mul]; congr 1; push_cast; ring
end Jet5
open Jet5 (expUnit expVal ofRing expVal_mul expVal_zero expUnit_zpow mapHom)
noncomputable def psJ0 {K : Type*} [CommRing K] (f : PS (Jet5 K)) : PS K :=
  pM fun n => (pK n f).c0
noncomputable def psJ1 {K : Type*} [CommRing K] (f : PS (Jet5 K)) : PS K :=
  pM fun n => (pK n f).c1
noncomputable def psJ2 {K : Type*} [CommRing K] (f : PS (Jet5 K)) : PS K :=
  pM fun n => (pK n f).c2
noncomputable def psJ3 {K : Type*} [CommRing K] (f : PS (Jet5 K)) : PS K :=
  pM fun n => (pK n f).c3
noncomputable def psJ4 {K : Type*} [CommRing K] (f : PS (Jet5 K)) : PS K :=
  pM fun n => (pK n f).c4
lemma evalZPS_exp5_jet {f : TS W} (a : W) :
    let E := evalZPS (expUnit a) 0 (mapTheta ofRing f)
    psJ0 E = evalZPS 1 0 f /\
    psJ1 E = a • evalZPS 1 0 (deltaZ f) /\
    psJ2 E = (a ^ 2 / 2) • evalZPS 1 0 (deltaZ (deltaZ f)) /\
    psJ3 E = (a ^ 3 / 6) • evalZPS 1 0 (deltaZ (deltaZ (deltaZ f))) /\
    psJ4 E = (a ^ 4 / 24) • evalZPS 1 0 (deltaZ (deltaZ (deltaZ (deltaZ f)))) := by
  intro E
  have hcoeff : ∀ (r : ℕ) (g : TS W) (n : ℕ),
      let s := (f.finite_below 0 n).toFinset.image Prod.fst
      evalZCoeff (expUnit a) 0 (mapTheta ofRing f) n =
        ∑ m ∈ s, ofRing (f.coeff m n) * expVal ((m : W) * a) := fun _ _ n => by
    classical
    let s := (f.finite_below 0 n).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum (expUnit a) 0 (mapTheta ofRing f) n s]
    . refine sum_congr rfl fun m _ => ?_
      simp only [zero_mul, sub_zero, mapTheta_coeff, expUnit_zpow]
    . intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff] at hm
      have hne : f.coeff m n ≠ 0 := fun h0 => hm (by simp [h0])
      exact mem_image.2 ⟨(m, n), (mtf _).2 ⟨by simp, hne⟩, rfl⟩
  have hsum_c : ∀ (n : ℕ),
      let s := (f.finite_below 0 n).toFinset.image Prod.fst
      (pK n E).c0 = ∑ m ∈ s, f.coeff m n /\
      (pK n E).c1 = a * ∑ m ∈ s, (m : W) * f.coeff m n /\
      (pK n E).c2 = (a ^ 2 / 2) * ∑ m ∈ s, (m : W) ^ 2 * f.coeff m n /\
      (pK n E).c3 = (a ^ 3 / 6) * ∑ m ∈ s, (m : W) ^ 3 * f.coeff m n /\
      (pK n E).c4 = (a ^ 4 / 24) * ∑ m ∈ s, (m : W) ^ 4 * f.coeff m n := fun n => by
    classical
    let s := (f.finite_below 0 n).toFinset.image Prod.fst
    have hE := hcoeff 0 f n
    have hproj : ∀ (t : Finset ℤ) (g : ℤ -> Jet5 W),
        (∑ m ∈ t, g m).c0 = ∑ m ∈ t, (g m).c0 /\
        (∑ m ∈ t, g m).c1 = ∑ m ∈ t, (g m).c1 /\
        (∑ m ∈ t, g m).c2 = ∑ m ∈ t, (g m).c2 /\
        (∑ m ∈ t, g m).c3 = ∑ m ∈ t, (g m).c3 /\
        (∑ m ∈ t, g m).c4 = ∑ m ∈ t, (g m).c4 := fun t g => by
      induction t using Finset.induction_on with
      | empty => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | insert x t hx ih =>
        rw [sum_insert hx, sum_insert hx, sum_insert hx, sum_insert hx,
          sum_insert hx, sum_insert hx]
        exact ⟨by dsimp [HAdd.hAdd, Add.add]; rw [ih.1], by dsimp [HAdd.hAdd, Add.add]; rw [ih.2.1],
          by dsimp [HAdd.hAdd, Add.add]; rw [ih.2.2.1], by dsimp [HAdd.hAdd, Add.add]; rw [ih.2.2.2.1],
          by dsimp [HAdd.hAdd, Add.add]; rw [ih.2.2.2.2]⟩
    have hp := hproj s (fun m => ofRing (f.coeff m n) * expVal ((m : W) * a))
    simp only [E, evalZPS_coeff]
    rw [hE]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    . rw [hp.1]; refine sum_congr rfl fun m _ => by change f.coeff m n * 1 = _; ring
    . rw [hp.2.1, mul_sum]; refine sum_congr rfl fun m _ => by
        change f.coeff m n * ((m : W) * a) + 0 * 1 = _; ring
    . rw [hp.2.2.1, mul_sum]; refine sum_congr rfl fun m _ => by
        change f.coeff m n * (((m : W) * a) ^ 2 / 2) + 0 * ((m : W) * a) + 0 * 1 = _; ring
    . rw [hp.2.2.2.1, mul_sum]; refine sum_congr rfl fun m _ => by
        change f.coeff m n * (((m : W) * a) ^ 3 / 6) + 0 * (((m : W) * a) ^ 2 / 2) + 0 * ((m : W) * a) + 0 * 1 = _; ring
    . rw [hp.2.2.2.2, mul_sum]; refine sum_congr rfl fun m _ => by
        change f.coeff m n * (((m : W) * a) ^ 4 / 24) + 0 * (((m : W) * a) ^ 3 / 6) + 0 * (((m : W) * a) ^ 2 / 2) + 0 * ((m : W) * a) + 0 * 1 = _; ring
  have hev : ∀ (n : ℕ),
      let s := (f.finite_below 0 n).toFinset.image Prod.fst
      pK n (evalZPS 1 0 f) = ∑ m ∈ s, f.coeff m n /\
      pK n (evalZPS 1 0 (deltaZ f)) = ∑ m ∈ s, (m : W) * f.coeff m n /\
      pK n (evalZPS 1 0 (deltaZ (deltaZ f))) = ∑ m ∈ s, (m : W) ^ 2 * f.coeff m n /\
      pK n (evalZPS 1 0 (deltaZ (deltaZ (deltaZ f)))) = ∑ m ∈ s, (m : W) ^ 3 * f.coeff m n /\
      pK n (evalZPS 1 0 (deltaZ (deltaZ (deltaZ (deltaZ f))))) = ∑ m ∈ s, (m : W) ^ 4 * f.coeff m n := fun n => by
    classical
    let s := (f.finite_below 0 n).toFinset.image Prod.fst
    have hmem : ∀ m, f.coeff m n ≠ 0 -> m ∈ s := fun m hm =>
      mem_image.2 ⟨(m, n), (mtf _).2 ⟨by simp, hm⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    . rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 f n s]
      . refine sum_congr rfl fun m _ => by simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm; exact hmem m hm
    . rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 (deltaZ f) n s]
      . refine sum_congr rfl fun m _ => by simp [deltaZ_coeff]
      . intro m hm; simp only [zero_mul, sub_zero, deltaZ_coeff] at hm; exact hmem m (right_ne_zero_of_mul hm)
    . rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 (deltaZ (deltaZ f)) n s]
      . refine sum_congr rfl fun m _ => by simp [deltaZ_coeff]; ring
      . intro m hm; simp only [zero_mul, sub_zero, deltaZ_coeff] at hm
        exact hmem m (right_ne_zero_of_mul (right_ne_zero_of_mul hm))
    . rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 (deltaZ (deltaZ (deltaZ f))) n s]
      . refine sum_congr rfl fun m _ => by simp [deltaZ_coeff]; ring
      . intro m hm; simp only [zero_mul, sub_zero, deltaZ_coeff] at hm
        exact hmem m (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hm)))
    . rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 (deltaZ (deltaZ (deltaZ (deltaZ f)))) n s]
      . refine sum_congr rfl fun m _ => by simp [deltaZ_coeff]; ring
      . intro m hm; simp only [zero_mul, sub_zero, deltaZ_coeff] at hm
        exact hmem m (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hm))))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  . ext n; rw [psJ0, coeff_mk, (hsum_c n).1, (hev n).1]
  . ext n; rw [psJ1, coeff_mk, map_smul, smul_eq_mul, (hsum_c n).2.1, (hev n).2.1]
  . ext n; rw [psJ2, coeff_mk, map_smul, smul_eq_mul, (hsum_c n).2.2.1, (hev n).2.2.1]
  . ext n; rw [psJ3, coeff_mk, map_smul, smul_eq_mul, (hsum_c n).2.2.2.1, (hev n).2.2.2.1]
  . ext n; rw [psJ4, coeff_mk, map_smul, smul_eq_mul, (hsum_c n).2.2.2.2, (hev n).2.2.2.2]

private lemma two_mul_tri_div (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
  have h2 : 2 ∣ x * (x - 1) := by
    rcases even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    . exact ⟨t * (x - 1), by rw [hx]; ring⟩
    . exact ⟨x * t, by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, mul_ediv_cancel_left _ (by decide)]
private lemma two_mul_tri_plus_div (x : ℤ) : 2 * (x * (x + 1) / 2) = x * (x + 1) := by
  have h2 : 2 ∣ x * (x + 1) := by
    rcases even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    . exact ⟨t * (x + 1), by rw [hx]; ring⟩
    . exact ⟨x * (t + 1), by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, mul_ediv_cancel_left _ (by decide)]
private lemma two_mul_pent_div (x : ℤ) : 2 * (x * (3 * x + 1) / 2) = x * (3 * x + 1) := by
  have h2 : 2 ∣ x * (3 * x + 1) := by
    rcases even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    . exact ⟨t * (3 * x + 1), by rw [hx]; ring⟩
    . exact ⟨x * (3 * t + 2), by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, mul_ediv_cancel_left _ (by decide)]
private lemma one_coeff {K : Type*} [CommRing K] (m n : ℤ) :
    (1 : TS K).coeff m n = if m = 0 /\ n = 0 then 1 else 0 := rfl
private lemma monomial_coeff {K : Type*} [CommRing K] (a b : ℤ) (c : K) (m n : ℤ) :
    (monomial a b c).coeff m n = if m = a /\ n = b then c else 0 := rfl
private lemma C_coeff {K : Type*} [CommRing K] (c : K) (m n : ℤ) :
    (C c).coeff m n = if m = 0 /\ n = 0 then c else 0 := rfl
private lemma JDiv_zero {K : Type*} [CommRing K] (c : Kˣ) : JDiv c 0 = JDiv0 c := by
  unfold JDiv
  apply eq_iff; intro m k
  rw [monomial_mul_coeff, shiftZ_coeff]
  simp

private lemma minSlope_mul_nonneg {K : Type*} [CommRing K] (r : ℤ) {f g : TS K}
    (hf : 0 ≤ f.minSlope r) (hg : 0 ≤ g.minSlope r) : 0 ≤ (f * g).minSlope r :=
  minSlope_ge_of_bound _ r 0 (le_refl 0) fun m k hne => by
    classical
    change (mul f g).coeff m k ≠ 0 at hne
    have hex : ∃ p ∈ (mul_support_finite f g m k).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (k - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
    rcases hex with ⟨p, hp, _⟩
    have ⟨hfp, hgp⟩ := (mtf _).1 hp
    have h1 := f.minSlope_le r hfp
    have h2 := g.minSlope_le r hgp
    linarith

lemma JDiv_support_nonneg {K : Type*} [CommRing K] (c : Kˣ) (n : ℤ) {m k : ℤ}
    (h : (JDiv c n).coeff m k ≠ 0) : 0 ≤ k := by
  have hJD0 : ∀ {a b : ℤ}, (JDiv0 c).coeff a b ≠ 0 -> a ^ 2 + |a| ≤ 2 * b := by
    intro a b hab
    classical
    change (mul (shiftZ 1 (qpochZPos (c : K))) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff a b ≠ 0 at hab
    have hex : ∃ p ∈ (mul_support_finite (shiftZ 1 (qpochZPos (c : K)))
        (qpochZNeg ((c⁻¹ : Kˣ) : K)) a b).toFinset,
        (shiftZ 1 (qpochZPos (c : K))).coeff p.1 p.2 *
          (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff (a - p.1) (b - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; exact hab (sum_eq_zero hall)
    rcases hex with ⟨p, hp, _⟩
    have ⟨hf, hg⟩ := (mtf _).1 hp
    rw [shiftZ_coeff] at hf
    obtain ⟨ha1, hq1⟩ := qpochZPos_support (c : K) hf
    obtain ⟨ha2, hq2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
    have h2_1 : p.1 * (p.1 + 1) ≤ 2 * p.2 := by
      have hev := two_mul_tri_div p.1
      nlinarith
    have h2_2 : (p.1 - a) * (p.1 - a + 1) ≤ 2 * (b - p.2) := by
      set u := -(a - p.1)
      have hev := two_mul_tri_plus_div u
      have hu : u = p.1 - a := by omega
      nlinarith
    rcases le_or_gt 0 a with ha | ha
    . rw [abs_of_nonneg ha]; nlinarith
    . rw [abs_of_neg ha]; nlinarith
  rw [JDiv, monomial_mul_coeff, shiftZ_coeff] at h
  have h0 : (JDiv0 c).coeff (m - n) (k - n * (n - 1) / 2 - n * (m - n)) ≠ 0 :=
    fun hz => h (by simp [hz])
  have hq := hJD0 h0
  set a := m - n
  have h2t := two_mul_tri_div n
  have hge : 0 ≤ (a + n) ^ 2 + |a| - n := by
    rcases le_or_gt n 0 with hn | hn
    . nlinarith [abs_nonneg a]
    . have habs : -a ≤ |a| := neg_le_abs a
      have hsq : 0 ≤ (a + n) * (a + n - 1) := by
        rcases le_or_gt (a + n) 0 with h1 | h1
        . nlinarith
        . have : 1 ≤ a + n := by omega
          nlinarith
      nlinarith
  linarith
private lemma mapTheta_JDiv0 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : Rˣ) :
    mapTheta φ (JDiv0 c) = JDiv0 (Units.map φ.toMonoidHom c) := by
  have h1 := congrArg (mapTheta φ) (one_sub_mul_JDiv0 c)
  have hm_sub : mapTheta φ (1 - monomial 1 0 (c : R)) = 1 - monomial 1 0 (φ (c : R)) := by
    apply eq_iff; intro m n; simp only [mapTheta_coeff, sub_coeff, one_coeff, monomial_coeff]
    split_ifs <;> simp
  rw [mapTheta_mul, hm_sub, mapTheta_JProd] at h1
  have h2 := one_sub_mul_JDiv0 (Units.map φ.toMonoidHom c)
  have hdiff : (1 - monomial 1 0 ((Units.map φ.toMonoidHom c : Sˣ) : S)) *
      (mapTheta φ (JDiv0 c) - JDiv0 (Units.map φ.toMonoidHom c)) = 0 := by
    rw [mul_sub]; change (1 - monomial 1 0 (φ (c : R))) * mapTheta φ (JDiv0 c) - _ = 0
    rw [h1, h2, sub_self]
  exact sub_eq_zero.1 (one_sub_monomial_mul_eq_zero (a := 1) (b := 0) (by decide) _ hdiff)
private noncomputable def agPhi : Jet5 W →+* Jet5 (PS W) := mapHom pC
private noncomputable def agZJ : (Jet5 (PS W))ˣ := Units.map ofRing.toMonoidHom (expPSUnit 1)
private noncomputable def agEpJ (a : W) : (Jet5 (PS W))ˣ := Units.map agPhi.toMonoidHom (expUnit a)
private noncomputable def agQp (a : W) : PS (Jet5 (PS W)) :=
  qpochPS ((agEpJ a * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) *
  qpochPS (((agEpJ a * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))
private noncomputable def agHterm (a : W) (n : ℤ) : PS (Jet5 (PS W)) :=
  if n = 0 then 0
  else if 0 < n then
    pC ((if Even n then (1 : Jet5 (PS W)) else -1) * ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
      X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
      invOneSubPS ((agEpJ a * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) n.toNat
  else
    -(pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
        ((agEpJ (3 * a) ^ n * (agEpJ a * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
      X ^ ((n * (3 * n + 1) / 2).toNat) *
      invOneSubPS (((agEpJ a * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat)
private noncomputable def agHJ (a : W) : PS (Jet5 (PS W)) :=
  pM fun k => ∑ n ∈ Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), pK k (agHterm a n)
private noncomputable def agH0 : PS (PS W) := psJ0 (agHJ 0)
private noncomputable def agJb (b : W) : PS (Jet5 (PS W)) :=
  pF agPhi (evalZPS (expUnit b) 0 (JProd (1 : (Jet5 W)ˣ)))
private noncomputable abbrev agJm1 : PS (Jet5 (PS W)) := agJb (-1)
private noncomputable abbrev agJp2 : PS (Jet5 (PS W)) := agJb 2
private noncomputable def agOm0 : PS (Jet5 (PS W)) :=
  pC (1 - ((agEpJ 0 * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)))
private noncomputable def agOmp : PS (Jet5 (PS W)) :=
  pC (1 - ((agEpJ 1 * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)))
private noncomputable def agOmm : PS (Jet5 (PS W)) :=
  pC (1 - ((agEpJ (-1) * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)))

private lemma embedQ_one : embedQ (1 : PS W) = 1 := map_one _
private lemma embedQ_mul (f g : PS W) : embedQ (f * g) = embedQ f * embedQ g := map_mul _ f g
private lemma embedQ_pow (f : PS W) (n : ℕ) : embedQ (f ^ n) = embedQ f ^ n := map_pow _ f n
private lemma embedQ_smul (c : W) (f : PS W) : embedQ (c • f) = c • embedQ f := by
  apply pE; intro n
  rw [embedQ, coeff_map, coeff_qsmul, coeff_map, map_smul, smul_eq_mul]
  ext k; rw [coeff_C, map_smul, coeff_C, smul_eq_mul]; split_ifs <;> simp
private lemma C_C_mul_embedQ (c : W) (f : PS W) :
    pC (pC c) * embedQ f = c • embedQ f := by
  apply pE; intro n
  rw [coeff_C_mul, coeff_qsmul]
  ext k; rw [coeff_C_mul, map_smul, smul_eq_mul]
private lemma qpochU_isUnit : IsUnit qpochU :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by
    unfold qpochU; rw [map_mul, qpochPS_constantCoeff, qpochPS_constantCoeff, mul_one]; exact isUnit_one)
private noncomputable def C_u : PS (PS W) :=
  ((qpochU_isUnit.unit⁻¹ : (PS (PS W))ˣ) : PS (PS W)) * embedQ eulerProd
private lemma qpochU_mul_C_u : qpochU * C_u = embedQ eulerProd := by
  dsimp only [C_u]; rw [<- mul_assoc]
  have h : qpochU * ((qpochU_isUnit.unit⁻¹ : (PS (PS W))ˣ) : PS (PS W)) = 1 := by
    have h0 := qpochU_isUnit.unit.mul_inv; rwa [IsUnit.unit_spec] at h0
  rw [h, one_mul]
private lemma ag_hmin_J (c : (Jet5 W)ˣ) : 0 ≤ (mapTheta agPhi (JProd c)).minSlope 0 :=
  minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
    rw [mapTheta_coeff] at hne
    have h0 : (JProd c).coeff m k ≠ 0 := fun hz => hne (by rw [hz, map_zero])
    linarith [JProd_support_nonneg c h0]
private lemma ag_hmin_S (c w₀ : (Jet5 W)ˣ) : 0 ≤ (mapTheta agPhi (STilde c w₀ 1)).minSlope 0 :=
  minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
    rw [mapTheta_coeff] at hne
    have hne' : (STilde c w₀ 1).coeff m k ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    rw [STilde_coeff_eq_sum c w₀ 1 m k (|k| + 3) (by simp only [abs_one]; omega)] at hne'
    obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    have hjd := JDiv_support_nonneg c n (right_ne_zero_of_mul hn)
    have h2 := two_mul_pent_div n
    have hnn : 0 ≤ n * (3 * n + 3) := by
      rcases le_or_gt 0 n with h1 | h1
      . nlinarith
      . have : n ≤ -1 := by omega
        nlinarith
    linarith
private lemma ag_hmin_emb (p : PS (Jet5 W)) : 0 ≤ (mapTheta agPhi (embedPS p)).minSlope 0 :=
  minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
    rw [mapTheta_coeff, embedPS_coeff] at hne; split_ifs at hne with h
    . linarith [h.2]
    . exact absurd (map_zero agPhi) hne
private lemma ag_hmin_C (c : Jet5 W) : 0 ≤ (mapTheta agPhi (C c)).minSlope 0 :=
  minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
    rw [mapTheta_coeff, C_coeff] at hne; split_ifs at hne with h
    . rw [h.2]; linarith
    . exact absurd (map_zero agPhi) hne
private lemma ag_hJP_ev (a : W) :
    evalZPS agZJ 0 (mapTheta agPhi (JProd (expUnit a))) =
      pC (1 - ((agEpJ a * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) * agQp a := by
  have hm : mapTheta agPhi (JProd (expUnit a)) = JProd (agEpJ a) := mapTheta_JProd agPhi (expUnit a)
  rw [hm, <- scaleZ_JProd (agEpJ a), evalZPS_scaleZ, evalZPS_JProd_one (agEpJ a * agZJ), map_sub, map_one]; rfl
private lemma ag_psJ_mul (A B : PS (Jet5 (PS W))) :
    psJ0 (A * B) = psJ0 A * psJ0 B /\
    psJ1 (A * B) = psJ0 A * psJ1 B + psJ1 A * psJ0 B /\
    psJ2 (A * B) = psJ0 A * psJ2 B + psJ1 A * psJ1 B + psJ2 A * psJ0 B /\
    psJ3 (A * B) = psJ0 A * psJ3 B + psJ1 A * psJ2 B + psJ2 A * psJ1 B + psJ3 A * psJ0 B := by
  have hsum : ∀ (t : Finset (ℕ × ℕ)) (u : ℕ × ℕ -> Jet5 (PS W)),
      (∑ p ∈ t, u p).c0 = ∑ p ∈ t, (u p).c0 /\ (∑ p ∈ t, u p).c1 = ∑ p ∈ t, (u p).c1 /\
      (∑ p ∈ t, u p).c2 = ∑ p ∈ t, (u p).c2 /\ (∑ p ∈ t, u p).c3 = ∑ p ∈ t, (u p).c3 := fun t u => by
    induction t using Finset.induction_on with
    | empty => exact ⟨rfl, rfl, rfl, rfl⟩
    | insert x t hx ih =>
      rw [sum_insert hx, sum_insert hx, sum_insert hx, sum_insert hx, sum_insert hx]
      exact ⟨congrArg (_ + ·) ih.1, congrArg (_ + ·) ih.2.1, congrArg (_ + ·) ih.2.2.1, congrArg (_ + ·) ih.2.2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  . apply pE; intro n
    simp only [psJ0, psJ1, psJ2, psJ3, map_add, coeff_mk, coeff_mul,
      <- sum_add_distrib]
    first | rw [(hsum _ _).1] | rw [(hsum _ _).2.1] | rw [(hsum _ _).2.2.1] | rw [(hsum _ _).2.2.2]
    exact sum_congr rfl fun p _ => rfl
private lemma ag_evalZPS_one : evalZPS agZJ 0 (1 : TS (Jet5 (PS W))) = 1 := by
  apply pE; intro k; rw [evalZPS_coeff, coeff_one]
  classical rw [evalZCoeff_eq_sum agZJ 0 1 k {0}]
  . simp only [sum_singleton, zero_mul, sub_zero, one_coeff, zpow_zero, val_one, mul_one, true_and]
    by_cases hk : k = 0
    . subst hk; simp
    . rw [if_neg (by omega), if_neg hk]
  . intro m hm; simp only [zero_mul, sub_zero, one_coeff] at hm
    split_ifs at hm with h
    . exact mem_singleton.2 h.1
    . exact absurd rfl hm
private lemma ag_evalZPS_monomial (m₀ : ℤ) (n₀ : ℕ) (c : Jet5 W) :
    evalZPS agZJ 0 (mapTheta agPhi (monomial m₀ (n₀ : ℤ) c)) =
      pC (agPhi c * ((agZJ ^ m₀ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) * X ^ n₀ := by
  apply pE; intro k; rw [evalZPS_coeff, coeff_C_mul, coeff_X_pow]
  classical rw [evalZCoeff_eq_sum agZJ 0 _ k {m₀}]
  . simp only [sum_singleton, zero_mul, sub_zero, mapTheta_coeff, monomial_coeff, true_and]
    by_cases hk : k = n₀
    . subst hk; rw [if_pos rfl, if_pos rfl, mul_one]
    . rw [if_neg (by omega), if_neg hk, map_zero, zero_mul, mul_zero]
  . intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff, monomial_coeff] at hm
    split_ifs at hm with h
    . exact mem_singleton.2 h.1
    . exact absurd (map_zero agPhi) hm
private lemma ag_hJD_ev (a : W) (n : ℤ) :
    let cz : (Jet5 (PS W))ˣ := agEpJ a * agZJ
    evalZPS agZJ 0 (mapTheta agPhi (JDiv (expUnit a) n)) =
      agQp a * (if n = 0 then 1
              else if 0 < n then pC (1 - (cz : Jet5 (PS W))) * invOneSubPS (cz : Jet5 (PS W)) n.toNat
              else -(pC ((1 - (cz : Jet5 (PS W))) * ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
                X ^ (-n).toNat * invOneSubPS ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat)) := by
  intro cz
  have hmin2 : 0 ≤ (mapTheta agPhi (JDiv (expUnit a) n)).minSlope 0 :=
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      rw [mapTheta_coeff] at hne
      linarith [JDiv_support_nonneg _ _ (fun h0 => hne (by rw [h0, map_zero]))]
  by_cases hn0 : n = 0
  . subst hn0; rw [if_pos rfl, mul_one]
    have hJ0 : mapTheta agPhi (JDiv (expUnit a) 0) = scaleZ (agEpJ a) (JDiv0 (1 : (Jet5 (PS W))ˣ)) := by
      rw [JDiv_zero, mapTheta_JDiv0]; exact (scaleZ_JDiv0 (agEpJ a)).symm
    rw [hJ0, evalZPS_scaleZ, evalZPS_JDiv0_one cz]; rfl
  . rw [if_neg hn0]
    rcases lt_or_gt_of_ne hn0 with hn_neg | hn_pos
    . rw [if_neg (by omega)]
      have ho : (1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) * JDiv (expUnit a) n =
          -(monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) * JProd (expUnit a)) := by
        have h := congrArg (-(monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) * ·)
          (one_sub_mul_JDiv (expUnit a) n)
        have hmul : monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) *
            monomial 1 n ((expUnit a : (Jet5 W)ˣ) : Jet5 W) = 1 := by
          rw [monomial_mul_monomial, neg_add_cancel, neg_add_cancel]
          have : ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) * ((expUnit a : (Jet5 W)ˣ) : Jet5 W) = 1 := by
            change expVal (-a) * expVal a = 1; rw [expVal_mul, neg_add_cancel, expVal_zero]
          rw [this]; rfl
        have hfac : 1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) =
            -(monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) *
              (1 - monomial 1 n ((expUnit a : (Jet5 W)ˣ) : Jet5 W)) := by
          calc 1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)
              = monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) *
                  monomial 1 n ((expUnit a : (Jet5 W)ˣ) : Jet5 W) -
                monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) := by rw [hmul]
            _ = _ := by ring
        calc (1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) * JDiv (expUnit a) n
            = -(monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) *
                ((1 - monomial 1 n ((expUnit a : (Jet5 W)ˣ) : Jet5 W)) * JDiv (expUnit a) n) := by
              rw [hfac, mul_assoc]
          _ = -(monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) * JProd (expUnit a)) := by
              rw [h]; ring
      have ho' := congrArg (evalZPS agZJ 0 ∘ mapTheta agPhi) ho
      dsimp only [Function.comp_apply] at ho'
      have hmin1 : 0 ≤ (mapTheta agPhi (1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W))).minSlope 0 :=
        minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
          rw [mapTheta_coeff, sub_coeff, one_coeff, monomial_coeff] at hne
          split_ifs at hne with h1 h2
          . omega
          . omega
          . omega
          . exact absurd (by simp) hne
      have hminM : 0 ≤ (mapTheta agPhi (monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W))).minSlope 0 :=
        minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
          rw [mapTheta_coeff, monomial_coeff] at hne
          split_ifs at hne with h
          . omega
          . exact absurd (map_zero agPhi) hne
      have hmL : mapTheta agPhi ((1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) * JDiv (expUnit a) n) =
          mapTheta agPhi (1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) * mapTheta agPhi (JDiv (expUnit a) n) :=
        mapTheta_mul agPhi _ _
      have hmR : mapTheta agPhi (-(monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) * JProd (expUnit a))) =
          -(mapTheta agPhi (monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) * mapTheta agPhi (JProd (expUnit a))) := by
        change mapThetaHom agPhi _ = -(mapThetaHom agPhi _ * mapThetaHom agPhi _); rw [map_neg, map_mul]
      have hneg : ∀ f : TS (Jet5 (PS W)), evalZPS agZJ 0 (-f) = -evalZPS agZJ 0 f := fun f => by
        apply pE; intro k; rw [evalZPS_coeff, map_neg, evalZPS_coeff, evalZCoeff_neg]
      rw [hmL, hmR, evalZPS_mul agZJ 0 hmin1 hmin2, hneg, evalZPS_mul agZJ 0 hminM (ag_hmin_J _), ag_hJP_ev a] at ho'
      have hinv_a : agPhi ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) * ((agZJ ^ (-1 : ℤ) : (Jet5 (PS W))ˣ) : Jet5 (PS W)) =
          ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) := by
        have h1 : (agEpJ a)⁻¹ = Units.map agPhi.toMonoidHom (expUnit (-a)) := by
          apply Units.ext
          have hmul : (agEpJ a : Jet5 (PS W)) * agPhi ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W) = 1 := by
            change agPhi (expVal a) * agPhi (expVal (-a)) = 1
            rw [<- map_mul, expVal_mul, add_neg_cancel, expVal_zero, map_one]
          have := congrArg (((agEpJ a)⁻¹ : (Jet5 (PS W))ˣ).val * ·) hmul
          rw [mul_one, <- mul_assoc, Units.inv_mul, one_mul] at this; exact this.symm
        rw [zpow_neg_one, show cz⁻¹ = (agEpJ a)⁻¹ * agZJ⁻¹ by simp [cz, mul_comm], val_mul, h1]; rfl
      have hmn : ((-n).toNat : ℤ) = -n := toNat_of_nonneg (by omega)
      have hevM : evalZPS agZJ 0 (mapTheta agPhi (monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W))) =
          pC ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) * X ^ (-n).toNat := by
        rw [<- hmn, ag_evalZPS_monomial, hinv_a, toNat_natCast]
      have hev1 : evalZPS agZJ 0 (mapTheta agPhi (1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W))) =
          1 - pC ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) * X ^ (-n).toNat := by
        have h1 : mapTheta agPhi (1 - monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) =
            1 - mapTheta agPhi (monomial (-1) (-n) ((expUnit (-a) : (Jet5 W)ˣ) : Jet5 W)) := by
          change mapThetaHom agPhi _ = 1 - mapThetaHom agPhi _; rw [map_sub, map_one]
        rw [h1, evalZPS_sub, ag_evalZPS_one, hevM]
      rw [hev1, hevM] at ho'
      have hcan := one_sub_mul_invOneSubPS ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (by omega : 0 < (-n).toNat)
      have hmul := congrArg (invOneSubPS ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat * ·) ho'
      rw [<- mul_assoc, mul_comm (invOneSubPS _ _), hcan, one_mul] at hmul
      rw [hmul, map_mul]; ring
    . rw [if_pos hn_pos]
      have ho := congrArg (evalZPS agZJ 0 ∘ mapTheta agPhi) (one_sub_mul_JDiv (expUnit a) n)
      dsimp only [Function.comp_apply] at ho
      have hmin1 : 0 ≤ (mapTheta agPhi (1 - monomial 1 n ((expUnit a : (Jet5 W)ˣ) : Jet5 W))).minSlope 0 :=
        minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
          rw [mapTheta_coeff, sub_coeff, one_coeff, monomial_coeff] at hne
          split_ifs at hne with h1 h2
          . omega
          . omega
          . omega
          . exact absurd (by simp) hne
      rw [mapTheta_mul, evalZPS_mul agZJ 0 hmin1 hmin2, ag_hJP_ev a] at ho
      have hmn : (n.toNat : ℤ) = n := toNat_of_nonneg (by omega)
      have hlin : evalZPS agZJ 0 (mapTheta agPhi (1 - monomial 1 n ((expUnit a : (Jet5 W)ˣ) : Jet5 W))) =
          1 - pC (cz : Jet5 (PS W)) * X ^ n.toNat := by
        have h1 : mapTheta agPhi (1 - monomial 1 n ((expUnit a : (Jet5 W)ˣ) : Jet5 W)) =
            1 - mapTheta agPhi (monomial 1 n ((expUnit a : (Jet5 W)ˣ) : Jet5 W)) := by
          change mapThetaHom agPhi _ = 1 - mapThetaHom agPhi _; rw [map_sub, map_one]
        rw [h1, evalZPS_sub, ag_evalZPS_one, <- hmn, ag_evalZPS_monomial, zpow_one]
        rfl
      rw [hlin] at ho
      have hcan := one_sub_mul_invOneSubPS (cz : Jet5 (PS W)) (by omega : 0 < n.toNat)
      have hmul := congrArg (invOneSubPS (cz : Jet5 (PS W)) n.toNat * ·) ho
      rw [<- mul_assoc, mul_comm (invOneSubPS _ _), hcan, one_mul] at hmul
      rw [hmul]; ring
private lemma exists_support_finset {R : Type*} [CommRing R]
    (F : TS R) (G : ℤ -> TS R) (B k : ℤ) (e : ℤ -> ℤ) :
    ∃ S : Finset ℤ,
      (∀ m : ℤ, F.coeff m (k - 0 * m) ≠ 0 -> m ∈ S) /\
      (∀ n ∈ Icc (-B) B, ∀ m : ℤ, (G n).coeff m (e n - 0 * m) ≠ 0 -> m ∈ S) := by
  classical
  refine ⟨(F.finite_below 0 k).toFinset.image Prod.fst ∪
    (Icc (-B) B).biUnion fun n => ((G n).finite_below 0 (e n)).toFinset.image Prod.fst, ?_, ?_⟩
  . intro m hm
    exact mem_union_left _ (mem_image.2 ⟨(m, k - 0 * m),
      (F.finite_below 0 k).mem_toFinset.2 ⟨by dsimp; omega, hm⟩, rfl⟩)
  . intro n hn m hm
    exact mem_union_right _ (Finset.mem_biUnion.2 ⟨n, hn,
      mem_image.2 ⟨(m, e n - 0 * m),
        ((G n).finite_below 0 (e n)).mem_toFinset.2 ⟨by dsimp; omega, hm⟩, rfl⟩⟩)
set_option maxHeartbeats 400000 in
private lemma ag_hST_ev (a : W) :
    evalZPS agZJ 0 (mapTheta agPhi (STilde (expUnit a) (expUnit (3 * a)) 1)) =
      agQp a * (1 + pC (1 - ((agEpJ a * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) * agHJ a) := by
  let cz : (Jet5 (PS W))ˣ := agEpJ a * agZJ
  apply pE; intro k
  rw [evalZPS_coeff, coeff_mul]
  let B : ℤ := (k : ℤ) + 2
  have hcoeff_ST : evalZCoeff agZJ 0 (mapTheta agPhi (STilde (expUnit a) (expUnit (3 * a)) 1)) (k : ℤ) =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : Jet5 (PS W)) else -1) *
        ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W)) *
        evalZCoeff agZJ 0 (mapTheta agPhi (JDiv (expUnit a) n)) ((k : ℤ) - n * (3 * n + 1) / 2 - n) := by
    classical
    obtain ⟨S, hS1, hS2⟩ := exists_support_finset
      (mapTheta agPhi (STilde (expUnit a) (expUnit (3 * a)) 1))
      (fun n => mapTheta agPhi (JDiv (expUnit a) n)) B (k : ℤ)
      (fun n => (k : ℤ) - n * (3 * n + 1) / 2 - n)
    rw [evalZCoeff_eq_sum agZJ 0 _ (k : ℤ) S hS1]
    have hterm : ∀ m ∈ S,
          (mapTheta agPhi (STilde (expUnit a) (expUnit (3 * a)) 1)).coeff m k * ((agZJ ^ m : (Jet5 (PS W))ˣ) : Jet5 (PS W)) =
          ∑ n ∈ Icc (-B) B,
            (if Even n then (1 : Jet5 (PS W)) else -1) *
            ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W)) *
            ((mapTheta agPhi (JDiv (expUnit a) n)).coeff m ((k : ℤ) - n * (3 * n + 1) / 2 - n) * ((agZJ ^ m : (Jet5 (PS W))ˣ) : Jet5 (PS W))) := fun m _ => by
        rw [mapTheta_coeff, STilde_coeff_eq_sum _ _ 1 m k (B + 1) (by dsimp [B]; rw [abs_one, abs_of_nonneg (natCast_nonneg k)]; omega)]
        have hIcc : ∑ n ∈ Icc (-(B + 1)) (B + 1),
            (if Even n then (1 : Jet5 W) else -1) * ((expUnit (3 * a) ^ n : (Jet5 W)ˣ) : Jet5 W) *
            (JDiv (expUnit a) n).coeff m ((k : ℤ) - n * (3 * n + 1) / 2 - 1 * n) =
            ∑ n ∈ Icc (-B) B,
            (if Even n then (1 : Jet5 W) else -1) * ((expUnit (3 * a) ^ n : (Jet5 W)ˣ) : Jet5 W) *
            (JDiv (expUnit a) n).coeff m ((k : ℤ) - n * (3 * n + 1) / 2 - 1 * n) := by
          symm; refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun n hn hnot => ?_
          have hgt : k < n * (3 * n + 1) / 2 + 1 * n := by
            rw [mem_Icc] at hn hnot
            have h2 := two_mul_pent_div n
            dsimp [B] at hn hnot; rcases lt_or_ge n (-(↑k + 2)) with hlt | hge; · nlinarith
            . have : (k : ℤ) + 2 < n := by omega
              nlinarith
          have h0 : (JDiv (expUnit a) n).coeff m ((k : ℤ) - n * (3 * n + 1) / 2 - 1 * n) = 0 := by
            by_contra hne; have := JDiv_support_nonneg _ _ hne; omega
          rw [h0, mul_zero]
        rw [hIcc, map_sum, sum_mul]
        refine sum_congr rfl fun n _ => ?_
        rw [map_mul, map_mul, <- mapTheta_coeff]
        have h1 : agPhi (if Even n then (1 : Jet5 W) else -1) = if Even n then 1 else -1 := by split_ifs <;> simp
        have h2 : agPhi ((expUnit (3 * a) ^ n : (Jet5 W)ˣ) : Jet5 W) = ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W)) := by
          have hu : Units.map agPhi.toMonoidHom (expUnit (3 * a) ^ n) = agEpJ (3 * a) ^ n := map_zpow (Units.map agPhi.toMonoidHom) _ _
          exact congrArg Units.val hu
        rw [h1, h2, one_mul]; ring
    simp only [zero_mul, sub_zero]; rw [sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [<- mul_sum]
    apply congrArg (((if Even n then (1 : Jet5 (PS W)) else -1) *
      ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) * ·)
    symm
    rw [evalZCoeff_eq_sum agZJ 0 (mapTheta agPhi (JDiv (expUnit a) n)) ((k : ℤ) - n * (3 * n + 1) / 2 - n) S (hS2 n hn)]
    refine sum_congr rfl fun m _ => by simp
  rw [hcoeff_ST]
  have hsum_eq : ∑ n ∈ Icc (-B) B,
      (if Even n then (1 : Jet5 (PS W)) else -1) *
      ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W)) *
      evalZCoeff agZJ 0 (mapTheta agPhi (JDiv (expUnit a) n)) ((k : ℤ) - n * (3 * n + 1) / 2 - n) =
      pK k (agQp a) +
      ∑ n ∈ Icc (-B) B, pK k (agQp a * (pC (1 - (cz : Jet5 (PS W))) * agHterm a n)) := by
    have h0mem : (0 : ℤ) ∈ Icc (-B) B := mem_Icc.2 ⟨by dsimp [B]; omega, by dsimp [B]; omega⟩
    have h0rhs : pK k (agQp a * (pC (1 - (cz : Jet5 (PS W))) * agHterm a 0)) = 0 := by
      have h0term : agHterm a 0 = 0 := by unfold agHterm; rw [if_pos rfl]
      rw [h0term, mul_zero, mul_zero, map_zero]
    rw [<- Finset.add_sum_erase _ _ h0mem, <- Finset.add_sum_erase _ _ h0mem, h0rhs, zero_add]
    congr 1
    . rw [if_pos Even.zero, zpow_zero, val_one, one_mul, one_mul,
        show (k : ℤ) - 0 * (3 * 0 + 1) / 2 - 0 = (k : ℤ) by norm_num, <- evalZPS_coeff, ag_hJD_ev a 0, if_pos rfl, mul_one]
    . refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_erase.1 hn).1
      have hnn : 0 ≤ n * (3 * n + 1) / 2 + n := by
        have h2 := two_mul_pent_div n
        have : 0 ≤ n * (3 * n + 3) := by
          rcases le_or_gt 0 n with h1 | h1
          . nlinarith
          . have : n ≤ -1 := by omega
            nlinarith
        linarith
      by_cases hle : (n * (3 * n + 1) / 2 + n).toNat ≤ k
      . have hsub_eq : ((k - (n * (3 * n + 1) / 2 + n).toNat : ℕ) : ℤ) = (k : ℤ) - n * (3 * n + 1) / 2 - n := by omega
        rw [<- hsub_eq, <- evalZPS_coeff, ag_hJD_ev a n, if_neg hn0]
        dsimp only [agHterm]; rw [if_neg hn0]
        by_cases hpos : 0 < n
        . rw [if_pos hpos, if_pos hpos]
          have hre : agQp a * (pC (1 - (cz : Jet5 (PS W))) *
              (pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
              X ^ (n * (3 * n + 1) / 2 + n).toNat * invOneSubPS (cz : Jet5 (PS W)) n.toNat)) =
              pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
              (X ^ (n * (3 * n + 1) / 2 + n).toNat *
                (agQp a * (pC (1 - (cz : Jet5 (PS W))) * invOneSubPS (cz : Jet5 (PS W)) n.toNat))) := by ring
          dsimp only [cz] at hre ⊢
          rw [hre, coeff_C_mul, coeff_X_pow_mul', if_pos hle]
        . rw [if_neg hpos, if_neg hpos]
          have hre : agQp a * (pC (1 - (cz : Jet5 (PS W))) *
              -(pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                ((agEpJ (3 * a) ^ n * cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
              X ^ (n * (3 * n + 1) / 2).toNat * invOneSubPS ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat)) =
              pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
              (X ^ (n * (3 * n + 1) / 2 + n).toNat *
                (agQp a * -(pC ((1 - (cz : Jet5 (PS W))) * ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
                  X ^ (-n).toNat * invOneSubPS ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat))) := by
            have hpow : (X : PS (Jet5 (PS W))) ^ (n * (3 * n + 1) / 2).toNat =
                X ^ (n * (3 * n + 1) / 2 + n).toNat * X ^ (-n).toNat := by
              rw [<- pow_add]; congr 1; omega
            rw [hpow, val_mul (agEpJ (3 * a) ^ n) cz⁻¹, map_mul, map_mul, map_mul, map_mul]; ring
          dsimp only [cz] at hre ⊢
          rw [hre, coeff_C_mul, coeff_X_pow_mul', if_pos hle]
      . push Not at hle
        have hneg_k : (k : ℤ) - n * (3 * n + 1) / 2 - n < 0 := by omega
        have hL0 : evalZCoeff agZJ 0 (mapTheta agPhi (JDiv (expUnit a) n)) ((k : ℤ) - n * (3 * n + 1) / 2 - n) = 0 := by
          classical rw [evalZCoeff_eq_sum agZJ 0 _ _ ∅]; · simp
          . intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff] at hm
            have := JDiv_support_nonneg (expUnit a) n (fun h0 => hm (by rw [h0, map_zero])); omega
        rw [hL0, mul_zero]
        dsimp only [agHterm]; rw [if_neg hn0]
        by_cases hpos : 0 < n
        . rw [if_pos hpos]
          have hre : agQp a * (pC (1 - (cz : Jet5 (PS W))) *
              (pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
              X ^ (n * (3 * n + 1) / 2 + n).toNat * invOneSubPS (cz : Jet5 (PS W)) n.toNat)) =
              X ^ (n * (3 * n + 1) / 2 + n).toNat *
                (agQp a * pC (1 - (cz : Jet5 (PS W))) *
                  pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                    ((agEpJ (3 * a) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
                  invOneSubPS (cz : Jet5 (PS W)) n.toNat) := by ring
          dsimp only [cz] at hre ⊢
          rw [hre, coeff_X_pow_mul', if_neg (by omega)]
        . rw [if_neg hpos]
          have hlt2 : k < (n * (3 * n + 1) / 2).toNat := by omega
          have hre : agQp a * (pC (1 - (cz : Jet5 (PS W))) *
              -(pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                ((agEpJ (3 * a) ^ n * cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
              X ^ (n * (3 * n + 1) / 2).toNat * invOneSubPS ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat)) =
              X ^ (n * (3 * n + 1) / 2).toNat *
                -(agQp a * pC (1 - (cz : Jet5 (PS W))) *
                  pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                    ((agEpJ (3 * a) ^ n * cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
                  invOneSubPS ((cz⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat) := by ring
          dsimp only [cz] at hre ⊢
          rw [hre, coeff_X_pow_mul', if_neg (by omega)]
  rw [hsum_eq, <- coeff_mul, mul_add, map_add, mul_one]; congr 1
  rw [<- map_sum, <- mul_sum, <- mul_sum, ps_coeff_mul, ps_coeff_mul]
  refine sum_congr rfl fun i hi => ?_
  congr 1; rw [coeff_C_mul, coeff_C_mul]; congr 1
  rw [map_sum]; dsimp only [agHJ]; rw [coeff_mk]
  have hp2 : k - i ≤ k := Nat.sub_le k i
  symm
  refine sum_subset (Icc_subset_Icc (by dsimp [B]; omega) (by dsimp [B]; omega)) fun n hn hnot => ?_
  have hn0 : n ≠ 0 := by rw [mem_Icc] at hnot; intro h; subst h; exact hnot ⟨by omega, by omega⟩
  dsimp only [agHterm]; rw [if_neg hn0]
  have hgt : k - i < (n * (3 * n + 1) / 2 + n).toNat := by
    rw [mem_Icc] at hnot
    have h2 := two_mul_pent_div n
    have hnn_ki : (0 : ℤ) ≤ ((k - i : ℕ) : ℤ) := natCast_nonneg _
    have hne0 : n ≤ -((k - i : ℕ) : ℤ) - 3 \/ ((k - i : ℕ) : ℤ) + 3 ≤ n := by omega
    rcases hne0 with hlt | hge
    . have : ((k - i : ℕ) : ℤ) < n * (3 * n + 1) / 2 + n := by nlinarith
      omega
    . have : ((k - i : ℕ) : ℤ) < n * (3 * n + 1) / 2 + n := by nlinarith
      omega
  have hgt2 : k - i < (n * (3 * n + 1) / 2).toNat := by
    rw [mem_Icc] at hnot
    have h2 := two_mul_pent_div n
    have hnn_ki : (0 : ℤ) ≤ ((k - i : ℕ) : ℤ) := natCast_nonneg _
    have hne0 : n ≤ -((k - i : ℕ) : ℤ) - 3 \/ ((k - i : ℕ) : ℤ) + 3 ≤ n := by omega
    rcases hne0 with hlt | hge
    . have : ((k - i : ℕ) : ℤ) < n * (3 * n + 1) / 2 := by nlinarith
      omega
    . have : ((k - i : ℕ) : ℤ) < n * (3 * n + 1) / 2 := by nlinarith
      omega
  by_cases hpos : 0 < n
  . rw [if_pos hpos, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_neg (not_le.2 hgt), mul_zero]
  . rw [if_neg hpos, map_neg, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_neg (not_le.2 hgt2), mul_zero, neg_zero]


private lemma ag_hJ_exp (b : W) :
    psJ0 (agJb b) = 0 /\
    psJ1 (agJb b) = embedQ ((-b : W) • eulerProd ^ 2) /\
    psJ2 (agJb b) = embedQ ((-b ^ 2 / 2 : W) • eulerProd ^ 2) /\
    psJ3 (agJb b) = embedQ ((-b ^ 3 / 8 : W) • eulerProd ^ 2 - (b ^ 3 : W) • (eulerProd ^ 2 * ((1 / 24 : W) • E2))) := by
  have hJm : JProd (1 : (Jet5 W)ˣ) = mapTheta ofRing (JProd (1 : Wˣ)) := by rw [mapTheta_JProd, map_one]
  have hjet := evalZPS_exp5_jet (f := JProd (1 : Wˣ)) b
  have hjt_eq : jTheta (K := W) = embedPS eulerProd * JProd (1 : Wˣ) := by
    have h := jacobi_triple_product (1 : Wˣ) (K := W)
    have hs : scaleZ (1 : Wˣ) (jTheta (K := W)) = jTheta := eq_iff fun _ _ => by simp [scaleZ_coeff]
    rw [hs] at h; exact h.symm
  have hjt_d : ∀ r : ℕ, deltaZ^[r] (jTheta (K := W)) = embedPS eulerProd * deltaZ^[r] (JProd (1 : Wˣ)) := fun r => by
    induction r with
    | zero => exact hjt_eq
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, deltaZ_mul, deltaZ_embedPS, zero_mul, zero_add]
  have hmin_eu : 0 ≤ (embedPS (eulerProd (K := W))).minSlope 0 :=
    minSlope_ge_of_bound _ 0 0 le_rfl fun m n h => by
      rw [embedPS_coeff] at h; split_ifs at h with hm
      . omega
      . exact absurd rfl h
  have hmin_dJ : ∀ r : ℕ, 0 ≤ (deltaZ^[r] (JProd (1 : Wˣ))).minSlope 0 := fun r => by
    induction r with
    | zero => exact JProd_minSlope_zero 1
    | succ r ih => rw [Function.iterate_succ_apply']; exact minSlope_ge_of_bound _ 0 0 le_rfl fun m n h => by rw [deltaZ_coeff] at h; have h1 := (deltaZ^[r] (JProd (1 : Wˣ))).minSlope_le 0 (right_ne_zero_of_mul h); linarith
  have hev_jt : ∀ r : ℕ, evalZPS 1 0 (deltaZ^[r] (jTheta (K := W))) =
      eulerProd * evalZPS 1 0 (deltaZ^[r] (JProd (1 : Wˣ))) := fun r => by
    rw [hjt_d r, evalZPS_mul 1 0 hmin_eu (hmin_dJ r), evalZPS_embedPS]
  have hjt_sum : ∀ (r : ℕ) (n : ℕ),
      pK n (evalZPS 1 0 (deltaZ^[r] (jTheta (K := W)))) =
      ∑ k ∈ Icc (-(n : ℤ) - 2) ((n : ℤ) + 2),
        if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ r * (if Even k then (1 : W) else -1) else 0 := fun r n => by
    have hdc : ∀ (r : ℕ) (m d : ℤ), (deltaZ^[r] (jTheta (K := W))).coeff m d =
        (m : W) ^ r * (jTheta (K := W)).coeff m d := fun r => by
      induction r with
      | zero => intro m d; simp
      | succ r ih => intro m d; rw [Function.iterate_succ_apply', deltaZ_coeff, ih, pow_succ']; ring
    rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : Wˣ) 0 _ (n : ℤ) (Icc (-(n : ℤ) - 2) ((n : ℤ) + 2))]
    . refine sum_congr rfl fun k _ => ?_
      have hjt_c : (jTheta (K := W)).coeff k (n : ℤ) = if k * (k - 1) / 2 = (n : ℤ) then (if Even k then (1 : W) else -1) else 0 := by classical change (if (n : ℤ) = k * (k - 1) / 2 then _ else _) = _; simp only [eq_comm]
      rw [zero_mul, sub_zero, one_zpow, val_one, mul_one, hdc, hjt_c]
      split_ifs with h <;> simp
    . intro k hk; have hjt_c : (jTheta (K := W)).coeff k (n : ℤ) = if k * (k - 1) / 2 = (n : ℤ) then (if Even k then (1 : W) else -1) else 0 := by classical change (if (n : ℤ) = k * (k - 1) / 2 then _ else _) = _; simp only [eq_comm]
      rw [zero_mul, sub_zero, hdc, hjt_c] at hk
      have htri : k * (k - 1) / 2 = (n : ℤ) := by
        by_contra hne; rw [if_neg hne, mul_zero] at hk; exact hk rfl
      have h2 := two_mul_tri_div k
      have hle : |k| ≤ (n : ℤ) + 2 := by
        rcases le_or_gt 0 k with hk0 | hk0
        . rw [abs_of_nonneg hk0]; nlinarith
        . rw [abs_of_neg hk0]; nlinarith
      exact mem_Icc.2 ⟨by linarith [(abs_le.1 hle).1], (abs_le.1 hle).2⟩
  have hT0 : evalZPS 1 0 (jTheta (K := W)) = 0 := by
    ext n; rw [show jTheta (K := W) = deltaZ^[0] jTheta from rfl, hjt_sum 0 n, map_zero]
    have hsub : ∑ k ∈ Icc (-(n : ℤ) - 2) ((n : ℤ) + 2),
        (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 0 * (if Even k then (1 : W) else -1) else 0) =
        ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
        (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 0 * (if Even k then (1 : W) else -1) else 0) := by
      refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun k _ hnot => ?_
      rw [if_neg]; intro htri
      have h2 := two_mul_tri_div k
      have hle : |k| ≤ (n : ℤ) + 2 := by
        rcases le_or_gt 0 k with hk0 | hk0
        . rw [abs_of_nonneg hk0]; nlinarith
        . rw [abs_of_neg hk0]; nlinarith
      exact hnot (mem_Icc.2 ⟨by linarith [(abs_le.1 hle).1], (abs_le.1 hle).2⟩)
    rw [hsub]
    have hpair : ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
        (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 0 * (if Even k then (1 : W) else -1) else 0) =
        ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
        -(if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 0 * (if Even k then (1 : W) else -1) else 0) := by
      refine sum_bij (fun k _ => 1 - k)
        (fun k hk => by simp only [mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨1 - k, by simp only [mem_Icc] at hk ⊢; omega, by ring⟩) ?_
      intro k _
      have htri : (1 - k) * (1 - k - 1) / 2 = k * (k - 1) / 2 := by congr 1; ring
      have hev : Even (1 - k) ↔ ¬Even k := by
        rcases even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        . exact ⟨fun ⟨a, ha⟩ => by omega, fun hn => absurd ⟨t, rfl⟩ hn⟩
        . exact ⟨fun _ hn => by rcases hn with ⟨a, ha⟩; omega, fun _ => ⟨-t, by ring⟩⟩
      rw [htri]; simp only [hev]; split_ifs <;> ring
    rw [sum_neg_distrib] at hpair; linarith
  have h0 : evalZPS 1 0 (JProd (1 : Wˣ)) = 0 := by
    have := hev_jt 0; change evalZPS 1 0 (jTheta (K := W)) = eulerProd * evalZPS 1 0 (JProd 1) at this
    rw [hT0] at this
    have hm := congrArg (partGF * ·) this.symm
    rw [mul_zero, <- mul_assoc, mul_comm partGF eulerProd, eulerProd_mul_partGF, one_mul] at hm; exact hm
  have h1 : evalZPS 1 0 (deltaZ (JProd (1 : Wˣ))) = -eulerProd ^ 2 := by
    exact evalZPS_one_deltaZ_JProd_one (K := W)
  have hT1 : evalZPS 1 0 (deltaZ (jTheta (K := W))) = -eulerProd ^ 3 := by
    have := hev_jt 1; change evalZPS 1 0 (deltaZ jTheta) = eulerProd * evalZPS 1 0 (deltaZ (JProd 1)) at this
    rw [this, h1]; ring
  have hT2 : evalZPS 1 0 (deltaZ (deltaZ (jTheta (K := W)))) = evalZPS 1 0 (deltaZ (jTheta (K := W))) := by
    ext n
    have h2' := hjt_sum 2 n; have h1' := hjt_sum 1 n; have h0' := hjt_sum 0 n
    change pK n (evalZPS 1 0 (deltaZ (deltaZ jTheta))) = _ at h2'
    change pK n (evalZPS 1 0 (deltaZ jTheta)) = _ at h1'
    change pK n (evalZPS 1 0 jTheta) = _ at h0'
    rw [hT0, map_zero] at h0'
    -- `2 * T2 - 2 * T1 = T0 = 0` via `k ↔ 1 - k` on `Icc (-n-3) (n+3)`!
    have hwide : ∀ r : ℕ, pK n (evalZPS 1 0 (deltaZ^[r] (jTheta (K := W)))) =
        ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
          if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ r * (if Even k then (1 : W) else -1) else 0 := fun r => by
      rw [hjt_sum r n]
      refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun k _ hnot => ?_
      rw [if_neg]; intro htri
      have h2 := two_mul_tri_div k
      have hle : |k| ≤ (n : ℤ) + 2 := by
        rcases le_or_gt 0 k with hk0 | hk0
        . rw [abs_of_nonneg hk0]; nlinarith
        . rw [abs_of_neg hk0]; nlinarith
      exact hnot (mem_Icc.2 ⟨by linarith [(abs_le.1 hle).1], (abs_le.1 hle).2⟩)
    have h2w := hwide 2; have h1w := hwide 1
    change pK n (evalZPS 1 0 (deltaZ (deltaZ jTheta))) = _ at h2w
    change pK n (evalZPS 1 0 (deltaZ jTheta)) = _ at h1w
    rw [h2w, h1w]
    have hbij : ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
          (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 2 * (if Even k then (1 : W) else -1) else 0) =
        ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
          (if k * (k - 1) / 2 = (n : ℤ) then -((1 - (k : W)) ^ 2) * (if Even k then (1 : W) else -1) else 0) := by
      refine sum_bij (fun k _ => 1 - k)
        (fun k hk => by simp only [mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨1 - k, by simp only [mem_Icc] at hk ⊢; omega, by ring⟩) ?_
      intro k _
      have htri : (1 - k) * (1 - k - 1) / 2 = k * (k - 1) / 2 := by congr 1; ring
      have hev : Even (1 - k) ↔ ¬Even k := by
        rcases even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        . exact ⟨fun ⟨a, ha⟩ => by omega, fun hn => absurd ⟨t, rfl⟩ hn⟩
        . exact ⟨fun _ hn => by rcases hn with ⟨a, ha⟩; omega, fun _ => ⟨-t, by ring⟩⟩
      rw [htri]; simp only [hev]; split_ifs <;> (push_cast; ring)
    have hsum0 : ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
        (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 0 * (if Even k then (1 : W) else -1) else 0) = 0 := by
      have := hwide 0; change pK n (evalZPS 1 0 jTheta) = _ at this; rw [<- this, hT0, map_zero]
    have hdiff : ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
        (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 2 * (if Even k then (1 : W) else -1) else 0) -
        ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
        (if k * (k - 1) / 2 = (n : ℤ) then -((1 - (k : W)) ^ 2) * (if Even k then (1 : W) else -1) else 0) =
        2 * ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
          (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 2 * (if Even k then (1 : W) else -1) else 0) -
        2 * ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
          (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 1 * (if Even k then (1 : W) else -1) else 0) +
        ∑ k ∈ Icc (-(n : ℤ) - 3) ((n : ℤ) + 4),
          (if k * (k - 1) / 2 = (n : ℤ) then (k : W) ^ 0 * (if Even k then (1 : W) else -1) else 0) := by
      rw [mul_sum, mul_sum, <- sum_sub_distrib, <- sum_sub_distrib, <- sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_; split_ifs <;> ring
    linarith
  have h2 : evalZPS 1 0 (deltaZ (deltaZ (JProd (1 : Wˣ)))) = -eulerProd ^ 2 := by
    have := hev_jt 2; change evalZPS 1 0 (deltaZ (deltaZ jTheta)) = eulerProd * evalZPS 1 0 (deltaZ (deltaZ (JProd 1))) at this
    rw [hT2, hT1] at this
    have hm := congrArg (partGF * ·) this.symm
    rw [<- mul_assoc, mul_comm partGF eulerProd, eulerProd_mul_partGF, one_mul] at hm
    rw [hm]; calc partGF * -eulerProd ^ 3 = -(eulerProd * partGF) * eulerProd ^ 2 := by ring
      _ = -eulerProd ^ 2 := by rw [eulerProd_mul_partGF]; ring
  have hT3 : evalZPS 1 0 (deltaZ (deltaZ (deltaZ (jTheta (K := W))))) =
      evalZPS 1 0 (deltaZ (deltaZ (jTheta (K := W)))) + (2 : W) • deltaPS (evalZPS 1 0 (deltaZ (jTheta (K := W)))) := by
    have hh := congrArg (fun X => evalZPS (1 : Wˣ) 0 (deltaZ X)) (jTheta_heat (K := W))
    have hev_add : ∀ A B : TS W, evalZPS 1 0 (A + B) = evalZPS 1 0 A + evalZPS 1 0 B := fun A B => by
      ext n; simp [evalZPS_coeff, evalZCoeff_add]
    have hev_sub : ∀ A B : TS W, evalZPS 1 0 (A - B) = evalZPS 1 0 A - evalZPS 1 0 B := fun A B => by
      ext n; simp [evalZPS_coeff, evalZCoeff_sub]
    have hcomm : deltaZ (deltaQ (jTheta (K := W))) = deltaQ (deltaZ (jTheta (K := W))) := by
      apply eq_iff; intro m d; simp [deltaZ_coeff, deltaQ_coeff]; ring
    have hev_dQ : ∀ F : TS W, evalZPS 1 0 (deltaQ F) = deltaPS (evalZPS 1 0 F) := fun F => by
      ext n; rw [evalZPS_coeff, deltaPS_coeff, evalZPS_coeff]
      classical let s := (F.finite_below 0 n).toFinset.image Prod.fst
      rw [evalZCoeff_eq_sum 1 0 (deltaQ F) n s, evalZCoeff_eq_sum 1 0 F n s, mul_sum]
      . refine sum_congr rfl fun m _ => ?_
        simp only [zero_mul, sub_zero, deltaQ_coeff, one_zpow, val_one, mul_one, cast_natCast]
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        exact mem_image.2 ⟨(m, n), (mtf _).2 ⟨by simp, hm⟩, rfl⟩
      . intro m hm; simp only [zero_mul, sub_zero, deltaQ_coeff] at hm
        exact mem_image.2 ⟨(m, n), (mtf _).2 ⟨by simp, fun h0 => hm (by simp [h0])⟩, rfl⟩
    have h2_d : deltaZ ((2 : TS W) * deltaQ jTheta) = C (2 : W) * deltaZ (deltaQ jTheta) := by
      apply eq_iff; intro m d; rw [two_mul, deltaZ_add, add_coeff, C_mul_coeff]; ring
    have hev_C2 : ∀ F : TS W, evalZPS 1 0 (C (2 : W) * F) = (2 : W) • evalZPS 1 0 F := fun F => by
      ext n; rw [evalZPS_coeff, map_smul, evalZPS_coeff, smul_eq_mul]
      classical let s := (F.finite_below 0 n).toFinset.image Prod.fst
      rw [evalZCoeff_eq_sum 1 0 (C 2 * F) n s, evalZCoeff_eq_sum 1 0 F n s, mul_sum]
      . refine sum_congr rfl fun m _ => ?_; simp [C_mul_coeff]
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        exact mem_image.2 ⟨(m, n), (mtf _).2 ⟨by simp, hm⟩, rfl⟩
      . intro m hm; simp only [zero_mul, sub_zero, C_mul_coeff] at hm
        exact mem_image.2 ⟨(m, n), (mtf _).2 ⟨by simp, fun h0 => hm (by simp [h0])⟩, rfl⟩
    rw [h2_d, hcomm, hev_C2, hev_dQ, deltaZ_sub, hev_sub] at hh
    exact (eq_add_of_sub_eq' hh.symm)
  have h3 : evalZPS 1 0 (deltaZ (deltaZ (deltaZ (JProd (1 : Wˣ))))) =
      (-3 / 4 : W) • eulerProd ^ 2 - (6 : W) • (eulerProd ^ 2 * ((1 / 24 : W) • E2)) := by
    have h3j := hev_jt 3
    change evalZPS 1 0 (deltaZ (deltaZ (deltaZ jTheta))) = eulerProd * evalZPS 1 0 (deltaZ (deltaZ (deltaZ (JProd 1)))) at h3j
    rw [hT3, hT2, hT1] at h3j
    have hd3 : deltaPS (-eulerProd ^ 3) = (3 : W) • (sigmaPS 1 * eulerProd ^ 3) := by
      rw [deltaPS_neg, deltaPS_pow, deltaPS_eulerProd, <- C_mul_eq_smul]
      simp only [reduceSub, Nat.cast_ofNat, mul_neg, neg_mul, neg_neg, show (pC (3 : W) : PS W) = 3 from map_ofNat _ 3]
      ring
    rw [hd3, smul_smul] at h3j
    have hm := congrArg (partGF * ·) h3j.symm
    rw [<- mul_assoc, mul_comm partGF eulerProd, eulerProd_mul_partGF, one_mul] at hm
    rw [hm]; unfold E2
    have hpe : partGF * eulerProd ^ 3 = eulerProd ^ 2 := by
      calc partGF * eulerProd ^ 3 = (eulerProd * partGF) * eulerProd ^ 2 := by ring
        _ = eulerProd ^ 2 := by rw [eulerProd_mul_partGF, one_mul]
    rw [mul_add, mul_neg, mul_smul_comm, show partGF * (sigmaPS 1 * eulerProd ^ 3) = sigmaPS 1 * (partGF * eulerProd ^ 3) by ring, hpe]
    rw [mul_comm (sigmaPS 1) (eulerProd ^ 2)]
    simp only [smul_sub, mul_sub, mul_one, mul_smul_comm, smul_smul]; norm_num; module
  have hproj : ∀ (f : PS (Jet5 W)),
      psJ0 (pF agPhi f) = embedQ (psJ0 f) /\
      psJ1 (pF agPhi f) = embedQ (psJ1 f) /\
      psJ2 (pF agPhi f) = embedQ (psJ2 f) /\
      psJ3 (pF agPhi f) = embedQ (psJ3 f) := fun f => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply pE; intro n; simp [psJ0, psJ1, psJ2, psJ3, agPhi, mapHom, embedQ])
  dsimp only [agJb]; rw [hJm, (hproj _).1, (hproj _).2.1, (hproj _).2.2.1, (hproj _).2.2.2,
    hjet.1, hjet.2.1, hjet.2.2.1, hjet.2.2.2.1, h0, h1, h2, h3]
  refine ⟨by simp [embedQ], by congr 1; simp [smul_neg],
    by congr 1; rw [smul_neg]; module,
    by congr 1; rw [smul_sub, smul_smul, smul_smul]; module⟩


private lemma ag_jet_mul_c0 (x : W) (y : PS W) :
    (agPhi (expVal x) * ofRing y).c0 = y := by
  change pC (1 : W) * y = y; rw [map_one, one_mul]
private lemma ag_jet_mul_c1 (x : W) (y : PS W) :
    (agPhi (expVal x) * ofRing y).c1 = pC x * y := by
  change pC (1 : W) * 0 + pC x * y = pC x * y
  rw [mul_zero, zero_add]
private lemma ag_jet_mul_c2 (x : W) (y : PS W) :
    (agPhi (expVal x) * ofRing y).c2 = pC (x ^ 2 / 2) * y := by
  change pC (1 : W) * 0 + pC x * 0 + pC (x ^ 2 / 2) * y = pC (x ^ 2 / 2) * y
  rw [mul_zero, mul_zero, add_zero, zero_add]
private lemma ag_hH_jet (a : W) :
      psJ0 (agHJ a) = agH0 /\
      psJ1 (agHJ a) = a • psJ1 (agHJ 1) /\
      psJ2 (pC (agEpJ (3 * a / 2) : Jet5 (PS W)) * agHJ a) =
        (a ^ 2 / 2 : W) • ((6 : W) • deltaPS agH0 + derivU (derivU agH0) + (3 : W) • derivU agH0 + (9 / 4 : W) • agH0) := by
    have hcoeff_term : ∀ (n : ℤ) (k : ℕ),
        (pK k (agHterm a n)).c0 = (pK k (agHterm 0 n)).c0 /\
        (pK k (agHterm a n)).c1 = pC a * (pK k (agHterm 1 n)).c1 /\
        (pK k (pC (agEpJ (3 * a / 2) : Jet5 (PS W)) * agHterm a n)).c2 =
          pC (a ^ 2 / 2) *
            ((6 * (k : W) + 9 / 4) • (pK k (agHterm 0 n)).c0 +
              dPS (dPS (pK k (agHterm 0 n)).c0) +
              (3 : W) • dPS (pK k (agHterm 0 n)).c0) := by
      intro n k
      by_cases hn0 : n = 0
      . subst hn0
        have hz : ∀ b, agHterm b 0 = 0 := fun b => by unfold agHterm; rw [if_pos rfl]
        simp only [hz, mul_zero, map_zero]
        have hc0 : (0 : Jet5 (PS W)).c0 = 0 := rfl
        have hc1 : (0 : Jet5 (PS W)).c1 = 0 := rfl
        have hc2 : (0 : Jet5 (PS W)).c2 = 0 := rfl
        rw [hc0, hc1, hc2]; simp [dPS]
      . by_cases hpos : 0 < n
        . have heq_t : ∀ b, agHterm b n =
              pC ((if Even n then (1 : Jet5 (PS W)) else -1) * ((agEpJ (3 * b) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
                X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
                invOneSubPS ((agEpJ b * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) n.toNat := fun b => by
            unfold agHterm; rw [if_neg hn0, if_pos hpos]
          simp_rw [heq_t]
          set e := (n * (3 * n + 1) / 2 + n).toNat
          have hex : ∀ b : W,
              pK k (pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                  ((agEpJ (3 * b) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
                X ^ e * invOneSubPS ((agEpJ b * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) n.toNat) =
              if e ≤ k /\ n.toNat ∣ (k - e) then
                (if Even n then 1 else -1) * agPhi (expVal (((3 * n + ((k - e) / n.toNat : ℕ) : ℤ) : W) * b)) *
                  ofRing (expPS (((k - e) / n.toNat : ℕ) : W))
              else 0 := fun b => by
            rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
            by_cases hle : e ≤ k
            . rw [if_pos hle, invOneSubPS_coeff _ (by omega)]
              by_cases hdvd : n.toNat ∣ (k - e)
              . rw [if_pos hdvd, if_pos (show e ≤ k /\ n.toNat ∣ (k - e) from ⟨hle, hdvd⟩)]
                have hep : ((agEpJ (3 * b) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W)) =
                    agPhi (expVal ((n : W) * (3 * b))) := by
                  have h1 : (agEpJ (3 * b) ^ n : (Jet5 (PS W))ˣ) =
                      Units.map agPhi.toMonoidHom (expUnit (3 * b) ^ n) := (map_zpow (Units.map agPhi.toMonoidHom) _ _).symm
                  rw [h1]; change agPhi (((expUnit (3 * b) ^ n : (Jet5 W)ˣ) : Jet5 W)) = _
                  rw [expUnit_zpow]
                have hcz : ((agEpJ b * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) ^ ((k - e) / n.toNat) =
                    agPhi (expVal ((((k - e) / n.toNat : ℕ) : W) * b)) * ofRing (expPS (((k - e) / n.toNat : ℕ) : W)) := by
                  rw [val_mul, mul_pow]
                  have h1 : ((agEpJ b : (Jet5 (PS W))ˣ) : Jet5 (PS W)) ^ ((k - e) / n.toNat) =
                      agPhi (expVal ((((k - e) / n.toNat : ℕ) : W) * b)) := by
                    have hpow : ∀ r : ℕ, (agEpJ b : Jet5 (PS W)) ^ r = agPhi (expVal ((r : W) * b)) := fun r => by
                      induction r with
                      | zero => simp [expVal_zero]
                      | succ r ihr => rw [pow_succ, ihr]; change agPhi (expVal ((r : W) * b)) * agPhi (expVal b) = _; rw [<- map_mul, expVal_mul]; congr 2; push_cast; ring
                    exact hpow _
                  have h2 : ((agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) ^ ((k - e) / n.toNat) =
                      ofRing (expPS (((k - e) / n.toNat : ℕ) : W)) := by
                    have hpow : ∀ r : ℕ, (agZJ : Jet5 (PS W)) ^ r = ofRing (expPS (r : W)) := fun r => by
                      induction r with
                      | zero => simp [expPS_zero]
                      | succ r ihr => rw [pow_succ, ihr]; change ofRing (expPS (r : W)) * ofRing (expPS 1) = _; rw [<- map_mul, expPS_add]; congr 2; push_cast; ring
                    exact hpow _
                  rw [h1, h2]
                rw [hep, hcz]
                calc (if Even n then (1 : Jet5 (PS W)) else -1) * agPhi (expVal ((n : W) * (3 * b))) *
                      (agPhi (expVal ((((k - e) / n.toNat : ℕ) : W) * b)) * ofRing (expPS (((k - e) / n.toNat : ℕ) : W)))
                    = (if Even n then (1 : Jet5 (PS W)) else -1) *
                        (agPhi (expVal ((n : W) * (3 * b))) * agPhi (expVal ((((k - e) / n.toNat : ℕ) : W) * b))) *
                        ofRing (expPS (((k - e) / n.toNat : ℕ) : W)) := by ring
                  _ = _ := by
                      rw [<- map_mul, expVal_mul]
                      set q := (k - e) / n.toNat
                      exact congrArg (fun u => (if Even n then (1 : Jet5 (PS W)) else -1) *
                        agPhi (expVal u) * ofRing (expPS (q : W))) (by push_cast; ring)
              . rw [if_neg hdvd, if_neg (show ¬ (e ≤ k /\ n.toNat ∣ (k - e)) from fun h => hdvd h.2), mul_zero]
            . rw [if_neg hle, if_neg (show ¬ (e ≤ k /\ n.toNat ∣ (k - e)) from fun h => hle h.1), mul_zero]
          rw [coeff_C_mul, hex a, hex 0, hex 1]
          by_cases hc : e ≤ k /\ n.toNat ∣ (k - e)
          . simp only [if_pos hc]
            set j := (k - e) / n.toNat
            have hkj : (k : W) = (n : W) * (3 * (n : W) + 3) / 2 + (j : W) * (n : W) := by
              have hdiv : n.toNat * j = k - e := Nat.mul_div_cancel' hc.2
              have h2 := two_mul_pent_div n
              have hez : (e : ℤ) = n * (3 * n + 1) / 2 + n := by
                dsimp [e]; refine toNat_of_nonneg ?_; nlinarith
              have hdivz : (n.toNat : ℤ) * (j : ℤ) = (k : ℤ) - (e : ℤ) := by have := congrArg (Nat.cast (R := ℤ)) hdiv; push_cast at this; omega
              have hnz : (n.toNat : ℤ) = n := toNat_of_nonneg (by omega)
              have hkz : (k : ℤ) = (e : ℤ) + n * (j : ℤ) := by nlinarith
              have hkq : (k : W) = (e : W) + (n : W) * (j : W) := by exact_mod_cast hkz
              have heq : 2 * (e : W) = (n : W) * (3 * (n : W) + 3) := by
                have : 2 * (e : ℤ) = n * (3 * n + 3) := by linarith
                exact_mod_cast this
              linarith
            have hmul3 : (agEpJ (3 * a / 2) : Jet5 (PS W)) *
                ((if Even n then 1 else -1) * agPhi (expVal (((3 * n + (j : ℤ) : ℤ) : W) * a)) * ofRing (expPS (j : W))) =
                (if Even n then 1 else -1) * agPhi (expVal ((3 * (n : W) + 3 / 2 + (j : W)) * a)) * ofRing (expPS (j : W)) := by
              have h1 : (agEpJ (3 * a / 2) : Jet5 (PS W)) = agPhi (expVal (3 * a / 2)) := rfl
              rw [h1]
              calc agPhi (expVal (3 * a / 2)) * ((if Even n then 1 else -1) * agPhi (expVal (((3 * n + (j : ℤ) : ℤ) : W) * a)) * ofRing (expPS (j : W)))
                  = (if Even n then 1 else -1) * (agPhi (expVal (3 * a / 2)) * agPhi (expVal (((3 * n + (j : ℤ) : ℤ) : W) * a))) * ofRing (expPS (j : W)) := by ring
                _ = _ := by
                    rw [<- map_mul, expVal_mul]
                    exact congrArg (fun u => (if Even n then (1 : Jet5 (PS W)) else -1) *
                      agPhi (expVal u) * ofRing (expPS (j : W))) (by push_cast; ring)
            rw [hmul3]
            have hder1 : dPS (expPS (j : W)) = pC (j : W) * expPS (j : W) := derivative_expPS (j : W)
            have hder2 : dPS (dPS (expPS (j : W))) =
                pC ((j : W) ^ 2) * expPS (j : W) := by
              rw [hder1, dPS_mul, dPS_C, zero_mul, zero_add, hder1, <- mul_assoc, <- map_mul, sq]
            have hpol : ((3 * (n : W) + 3 / 2 + (j : W)) * a) ^ 2 / 2 =
                a ^ 2 / 2 * (6 * (k : W) + 9 / 4 + (j : W) ^ 2 + 3 * (j : W)) := by rw [hkj]; ring
            have hstep2 : pC (((3 * (n : W) + 3 / 2 + (j : W)) * a) ^ 2 / 2) * expPS (j : W) =
                pC (a ^ 2 / 2) *
                  ((6 * (k : W) + 9 / 4) • expPS (j : W) + dPS (dPS (expPS (j : W))) + (3 : W) • dPS (expPS (j : W))) := by
              rw [hpol, hder2, hder1, <- C_mul_eq_smul, <- C_mul_eq_smul, <- mul_assoc, <- map_mul, map_mul]
              simp only [map_add, map_mul]; ring
            by_cases hev : Even n
            . refine ⟨?_, ?_, ?_⟩
              . simp only [if_pos hev, one_mul, ag_jet_mul_c0]
              . simp only [if_pos hev, one_mul, ag_jet_mul_c1]
                rw [<- mul_assoc, <- map_mul]; congr 1; congr 1; ring
              . simp only [if_pos hev, one_mul, ag_jet_mul_c0, ag_jet_mul_c2]
                exact hstep2
            . have hnc0 : ∀ X : Jet5 (PS W), (-X).c0 = -X.c0 := fun _ => rfl
              have hnc1 : ∀ X : Jet5 (PS W), (-X).c1 = -X.c1 := fun _ => rfl
              have hnc2 : ∀ X : Jet5 (PS W), (-X).c2 = -X.c2 := fun _ => rfl
              refine ⟨?_, ?_, ?_⟩
              . simp only [if_neg hev, neg_mul, one_mul, hnc0, ag_jet_mul_c0]
              . simp only [if_neg hev, neg_mul, one_mul, hnc1, ag_jet_mul_c1]
                rw [mul_neg, <- mul_assoc, <- map_mul]; congr 1; congr 1; congr 1; ring
              . simp only [if_neg hev, neg_mul, one_mul, hnc0, hnc2, ag_jet_mul_c0, ag_jet_mul_c2]
                rw [map_neg dPS, map_neg dPS, smul_neg, smul_neg, <- neg_add, <- neg_add, mul_neg, <- hstep2]
          . simp only [if_neg hc, mul_zero]
            have hc0 : (0 : Jet5 (PS W)).c0 = 0 := rfl
            have hc1 : (0 : Jet5 (PS W)).c1 = 0 := rfl
            have hc2 : (0 : Jet5 (PS W)).c2 = 0 := rfl
            rw [hc0, hc1, hc2]; simp [dPS]
        . have hneg' : ¬ (0 < n) := hpos
          have heq_t : ∀ b, agHterm b n =
              -(pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                ((agEpJ (3 * b) ^ n * (agEpJ b * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
              X ^ ((n * (3 * n + 1) / 2).toNat) *
              invOneSubPS (((agEpJ b * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat) := fun b => by
            unfold agHterm; rw [if_neg hn0, if_neg hneg']
          simp_rw [heq_t]
          set m := (-n).toNat
          set e := (n * (3 * n + 1) / 2).toNat
          have hm_pos : 0 < m := by omega
          have hex : ∀ b : W,
              pK k (-(pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
                  ((agEpJ (3 * b) ^ n * (agEpJ b * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
                X ^ e * invOneSubPS (((agEpJ b * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) m)) =
              if e ≤ k /\ m ∣ (k - e) then
                -(if Even n then 1 else -1) * agPhi (expVal (((3 * n - (((k - e) / m + 1 : ℕ) : ℤ) : ℤ) : W) * b)) *
                  ofRing (expPS (-(((k - e) / m + 1 : ℕ) : W)))
              else 0 := fun b => by
            rw [map_neg, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
            by_cases hle : e ≤ k
            . rw [if_pos hle, invOneSubPS_coeff _ hm_pos]
              by_cases hdvd : m ∣ (k - e)
              . rw [if_pos hdvd, if_pos (show e ≤ k /\ m ∣ (k - e) from ⟨hle, hdvd⟩)]
                have hinv_b : ((agEpJ b)⁻¹ : (Jet5 (PS W))ˣ).val = agPhi (expVal (-b)) := by
                  have h1 : (agEpJ b : Jet5 (PS W)) * agPhi (expVal (-b)) = 1 := by
                    change agPhi (expVal b) * agPhi (expVal (-b)) = 1
                    rw [<- map_mul, expVal_mul, add_neg_cancel, expVal_zero, map_one]
                  have := congrArg (((agEpJ b)⁻¹ : (Jet5 (PS W))ˣ).val * ·) h1
                  rw [mul_one, <- mul_assoc, Units.inv_mul, one_mul] at this; exact this.symm
                have hep : ((agEpJ (3 * b) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W)) =
                    agPhi (expVal ((n : W) * (3 * b))) := by
                  have h1 : (agEpJ (3 * b) ^ n : (Jet5 (PS W))ˣ) =
                      Units.map agPhi.toMonoidHom (expUnit (3 * b) ^ n) := (map_zpow (Units.map agPhi.toMonoidHom) _ _).symm
                  rw [h1]; change agPhi (((expUnit (3 * b) ^ n : (Jet5 W)ˣ) : Jet5 W)) = _
                  rw [expUnit_zpow]
                have hpow : ∀ r : ℕ, (((agEpJ b * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) ^ r =
                    agPhi (expVal (-(r : W) * b)) * ofRing (expPS (-(r : W))) := fun r => by
                  induction r with
                  | zero => simp [expVal_zero, expPS_zero]
                  | succ r ihr =>
                    rw [pow_succ, ihr, show (agEpJ b * agZJ)⁻¹ = (agEpJ b)⁻¹ * agZJ⁻¹ by simp [mul_comm],
                      val_mul, hinv_b]
                    have hz : ((agZJ⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) = ofRing (expPS (-1)) := rfl
                    rw [hz]
                    calc agPhi (expVal (-(r : W) * b)) * ofRing (expPS (-(r : W))) * (agPhi (expVal (-b)) * ofRing (expPS (-1)))
                        = (agPhi (expVal (-(r : W) * b)) * agPhi (expVal (-b))) * (ofRing (expPS (-(r : W))) * ofRing (expPS (-1))) := by ring
                      _ = _ := by rw [<- map_mul, expVal_mul, <- map_mul, expPS_add]; congr 1 <;> (congr 2; push_cast; ring)
                have h1 : (((agEpJ b * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) *
                    (((agEpJ b * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) ^ ((k - e) / m) =
                    (((agEpJ b * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) ^ ((k - e) / m + 1) := by ring
                rw [val_mul, mul_assoc, mul_assoc, h1, hep, hpow ((k - e) / m + 1)]
                calc -((if Even n then 1 else -1) * (agPhi (expVal ((n : W) * (3 * b))) *
                        (agPhi (expVal (-(((k - e) / m + 1 : ℕ) : W) * b)) * ofRing (expPS (-(((k - e) / m + 1 : ℕ) : W))))))
                    = -(if Even n then 1 else -1) * (agPhi (expVal ((n : W) * (3 * b))) * agPhi (expVal (-(((k - e) / m + 1 : ℕ) : W) * b))) *
                        ofRing (expPS (-(((k - e) / m + 1 : ℕ) : W))) := by ring
                  _ = _ := by
                      rw [<- map_mul, expVal_mul]
                      set q := (k - e) / m + 1
                      exact congrArg (fun u => -(if Even n then (1 : Jet5 (PS W)) else -1) *
                        agPhi (expVal u) * ofRing (expPS (-(q : W)))) (by push_cast; ring)
              . rw [if_neg hdvd, if_neg (show ¬ (e ≤ k /\ m ∣ (k - e)) from fun h => hdvd h.2), mul_zero, neg_zero]
            . rw [if_neg hle, if_neg (show ¬ (e ≤ k /\ m ∣ (k - e)) from fun h => hle h.1), mul_zero, neg_zero]
          rw [coeff_C_mul, hex a, hex 0, hex 1]
          by_cases hc : e ≤ k /\ m ∣ (k - e)
          . simp only [if_pos hc]
            set j := (k - e) / m + 1
            have hkj : (k : W) = (n : W) * (3 * (n : W) + 3) / 2 - (j : W) * (n : W) := by
              have hdiv : m * (j - 1) = k - e := by
                exact Nat.mul_div_cancel' hc.2
              have h2 := two_mul_pent_div n
              have hez : (e : ℤ) = n * (3 * n + 1) / 2 := by
                dsimp [e]; refine toNat_of_nonneg ?_
                have : n ≤ -1 := by omega
                nlinarith
              have hmz : (m : ℤ) = -n := by dsimp [m]; omega
              have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
              have hdivz : (m : ℤ) * ((j : ℤ) - 1) = (k : ℤ) - (e : ℤ) := by have := congrArg (Nat.cast (R := ℤ)) hdiv; rw [Nat.cast_mul, Nat.cast_sub hj1, Nat.cast_sub hc.1] at this; push_cast at this; linarith
              have hkz : (k : ℤ) = (e : ℤ) + (-n) * ((j : ℤ) - 1) := by nlinarith
              have hkq : (k : W) = (e : W) + (-(n : W)) * ((j : W) - 1) := by exact_mod_cast hkz
              have heq : 2 * (e : W) = (n : W) * (3 * (n : W) + 1) := by
                have : 2 * (e : ℤ) = n * (3 * n + 1) := by linarith
                exact_mod_cast this
              linarith
            have hmul3 : (agEpJ (3 * a / 2) : Jet5 (PS W)) *
                (-(if Even n then 1 else -1) * agPhi (expVal (((3 * n - (j : ℤ) : ℤ) : W) * a)) * ofRing (expPS (-(j : W)))) =
                -(if Even n then 1 else -1) * agPhi (expVal ((3 * (n : W) + 3 / 2 - (j : W)) * a)) * ofRing (expPS (-(j : W))) := by
              have h1 : (agEpJ (3 * a / 2) : Jet5 (PS W)) = agPhi (expVal (3 * a / 2)) := rfl
              rw [h1]
              calc agPhi (expVal (3 * a / 2)) * (-(if Even n then 1 else -1) * agPhi (expVal (((3 * n - (j : ℤ) : ℤ) : W) * a)) * ofRing (expPS (-(j : W))))
                  = -(if Even n then 1 else -1) * (agPhi (expVal (3 * a / 2)) * agPhi (expVal (((3 * n - (j : ℤ) : ℤ) : W) * a))) * ofRing (expPS (-(j : W))) := by ring
                _ = _ := by
                    rw [<- map_mul, expVal_mul]
                    exact congrArg (fun u => -(if Even n then (1 : Jet5 (PS W)) else -1) *
                      agPhi (expVal u) * ofRing (expPS (-(j : W)))) (by push_cast; ring)
            rw [hmul3]
            have hder1 : dPS (expPS (-(j : W))) = pC (-(j : W)) * expPS (-(j : W)) := derivative_expPS (-(j : W))
            have hder2 : dPS (dPS (expPS (-(j : W)))) =
                pC ((j : W) ^ 2) * expPS (-(j : W)) := by
              rw [hder1, dPS_mul, dPS_C, zero_mul, zero_add, hder1, <- mul_assoc, <- map_mul]
              congr 1; congr 1; ring
            have hpol : ((3 * (n : W) + 3 / 2 - (j : W)) * a) ^ 2 / 2 =
                a ^ 2 / 2 * (6 * (k : W) + 9 / 4 + (j : W) ^ 2 + 3 * (-(j : W))) := by rw [hkj]; ring
            have hstep2 : pC (((3 * (n : W) + 3 / 2 - (j : W)) * a) ^ 2 / 2) * expPS (-(j : W)) =
                pC (a ^ 2 / 2) *
                  ((6 * (k : W) + 9 / 4) • expPS (-(j : W)) + dPS (dPS (expPS (-(j : W)))) + (3 : W) • dPS (expPS (-(j : W)))) := by
              rw [hpol, hder2, hder1, <- C_mul_eq_smul, <- C_mul_eq_smul, <- mul_assoc, <- map_mul, map_mul]
              simp only [map_add, map_mul, map_neg]; ring
            by_cases hev : Even n
            . have hnc0 : ∀ X : Jet5 (PS W), (-X).c0 = -X.c0 := fun _ => rfl
              have hnc1 : ∀ X : Jet5 (PS W), (-X).c1 = -X.c1 := fun _ => rfl
              have hnc2 : ∀ X : Jet5 (PS W), (-X).c2 = -X.c2 := fun _ => rfl
              refine ⟨?_, ?_, ?_⟩
              . simp only [if_pos hev, neg_mul, one_mul, hnc0, ag_jet_mul_c0]
              . simp only [if_pos hev, neg_mul, one_mul, hnc1, ag_jet_mul_c1]
                rw [mul_neg, <- mul_assoc, <- map_mul]; congr 1; congr 1; congr 1; ring
              . simp only [if_pos hev, neg_mul, one_mul, hnc0, hnc2, ag_jet_mul_c0, ag_jet_mul_c2]
                rw [map_neg dPS, map_neg dPS, smul_neg, smul_neg, <- neg_add, <- neg_add, mul_neg, <- hstep2]
            . refine ⟨?_, ?_, ?_⟩
              . simp only [if_neg hev, neg_neg, one_mul, ag_jet_mul_c0]
              . simp only [if_neg hev, neg_neg, one_mul, ag_jet_mul_c1]
                rw [<- mul_assoc, <- map_mul]; congr 1; congr 1; ring
              . simp only [if_neg hev, neg_neg, one_mul, ag_jet_mul_c0, ag_jet_mul_c2]
                exact hstep2
          . simp only [if_neg hc, mul_zero]
            have hc0 : (0 : Jet5 (PS W)).c0 = 0 := rfl
            have hc1 : (0 : Jet5 (PS W)).c1 = 0 := rfl
            have hc2 : (0 : Jet5 (PS W)).c2 = 0 := rfl
            rw [hc0, hc1, hc2]; simp [dPS]
    have hsum_proj : ∀ (t : Finset ℤ) (u : ℤ -> Jet5 (PS W)),
        (∑ n ∈ t, u n).c0 = ∑ n ∈ t, (u n).c0 /\
        (∑ n ∈ t, u n).c1 = ∑ n ∈ t, (u n).c1 /\
        (∑ n ∈ t, u n).c2 = ∑ n ∈ t, (u n).c2 := fun t u => by
      induction t using Finset.induction_on with
      | empty => exact ⟨rfl, rfl, rfl⟩
      | insert x t hx ih =>
        rw [sum_insert hx, sum_insert hx, sum_insert hx, sum_insert hx]
        exact ⟨congrArg (_ + ·) ih.1, congrArg (_ + ·) ih.2.1, congrArg (_ + ·) ih.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    . apply pE; intro k; simp only [psJ0, agHJ, agH0, coeff_mk]
      rw [(hsum_proj _ _).1, (hsum_proj _ _).1]
      exact sum_congr rfl fun n _ => (hcoeff_term n k).1
    . apply pE; intro k; rw [coeff_qsmul]; simp only [psJ1, agHJ, coeff_mk]
      rw [(hsum_proj _ _).2.1, (hsum_proj _ _).2.1, <- C_mul_eq_smul, mul_sum]
      exact sum_congr rfl fun n _ => (hcoeff_term n k).2.1
    . apply pE; intro k
      rw [psJ2, coeff_mk, coeff_C_mul, agHJ, coeff_mk,
        coeff_qsmul, map_add, map_add, map_add, coeff_qsmul, coeff_qsmul, coeff_qsmul,
        deltaPS_coeff, derivU, derivU, coeff_mk, coeff_mk]
      have hH0k : pK k agH0 = ∑ n ∈ Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), (pK k (agHterm 0 n)).c0 := by
        rw [agH0, psJ0, coeff_mk, agHJ, coeff_mk, (hsum_proj _ _).1]
      rw [hH0k, mul_sum, (hsum_proj _ _).2.2, <- C_mul_eq_smul]; simp only [map_sum]
      have hterm2 : ∀ n, ((agEpJ (3 * a / 2) : Jet5 (PS W)) * pK k (agHterm a n)).c2 =
          (pK k (pC (agEpJ (3 * a / 2) : Jet5 (PS W)) * agHterm a n)).c2 := fun n => by
        rw [coeff_C_mul]
      simp_rw [hterm2, (hcoeff_term _ k).2.2, <- mul_sum]
      congr 1
      simp only [<- C_mul_eq_smul, map_add, map_mul, map_ofNat, map_natCast, mul_sum, <- sum_add_distrib]
      refine sum_congr rfl fun n _ => by ring
set_option maxHeartbeats 400000 in

private lemma ag_hRHS3 (U : (PS (Jet5 (PS W)))ˣ)
    (hU : (U : PS (Jet5 (PS W))) = agQp 0 * agQp 1 * agQp (-1)) :
    psJ3 (((U⁻¹ : (PS (Jet5 (PS W)))ˣ) : PS (Jet5 (PS W))) *
      -(pF agPhi (eulerProd (K := Jet5 W) ^ 2) * agJm1 * agJp2 * agJm1)) =
      (2 : W) • (embedQ (eulerProd ^ 5) * C_u ^ 3) := by
    have hJm1 := ag_hJ_exp (-1)
    have hJp2 := ag_hJ_exp 2
    have hJ3 : psJ0 (agJm1 * agJp2 * agJm1) = 0 /\ psJ1 (agJm1 * agJp2 * agJm1) = 0 /\ psJ2 (agJm1 * agJp2 * agJm1) = 0 /\
        psJ3 (agJm1 * agJp2 * agJm1) = (-2 : W) • embedQ (eulerProd ^ 6) := by
      have h12_0 : psJ0 (agJm1 * agJp2) = 0 := by rw [(ag_psJ_mul _ _).1, hJm1.1, zero_mul]
      have h12_1 : psJ1 (agJm1 * agJp2) = 0 := by rw [(ag_psJ_mul _ _).2.1, hJm1.1, hJp2.1, zero_mul, mul_zero, add_zero]
      have h12_2 : psJ2 (agJm1 * agJp2) = (-2 : W) • embedQ (eulerProd ^ 4) := by
        rw [(ag_psJ_mul _ _).2.2.1, hJm1.1, hJp2.1, zero_mul, mul_zero, add_zero, zero_add, hJm1.2.1, hJp2.2.1,
          embedQ_smul, embedQ_smul, smul_mul_assoc, mul_smul_comm, smul_smul, <- embedQ_mul]
        rw [show (-(-1 : W)) * (-2 : W) = -2 by norm_num, show eulerProd ^ 2 * eulerProd ^ 2 = eulerProd ^ 4 by ring]
      refine ⟨by rw [(ag_psJ_mul _ _).1, h12_0, zero_mul],
        by rw [(ag_psJ_mul _ _).2.1, h12_0, h12_1, zero_mul, zero_mul, add_zero],
        by rw [(ag_psJ_mul _ _).2.2.1, h12_0, h12_1, hJm1.1, zero_mul, zero_mul, mul_zero, add_zero, add_zero],
        ?_⟩
      rw [(ag_psJ_mul _ _).2.2.2, h12_0, h12_1, hJm1.1, h12_2, hJm1.2.1, zero_mul, zero_mul, mul_zero,
        zero_add, zero_add, add_zero, embedQ_smul, smul_mul_assoc, mul_smul_comm, smul_smul, <- embedQ_mul]
      rw [show (-2 : W) * -(-1 : W) = -2 by norm_num, show eulerProd ^ 4 * eulerProd ^ 2 = eulerProd ^ 6 by ring]
    have heu0 : psJ0 (pF agPhi (eulerProd (K := Jet5 W) ^ 2)) = embedQ (eulerProd ^ 2) := by
      apply pE; intro k; rw [psJ0, coeff_mk, coeff_map, embedQ, coeff_map]
      let c0H : Jet5 W →+* W := { toFun := Jet5.c0, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hq : pF c0H (eulerProd (K := Jet5 W) ^ 2) = eulerProd (K := W) ^ 2 := by
        rw [map_pow]; congr 1; ext n
        rw [coeff_map, <- qpochPS_one, <- qpochPS_one,
          <- qpochPSFin_coeff_eq_qpochPS (1 : Jet5 W) (M := n + 1) (lt_succ_self n),
          <- qpochPSFin_coeff_eq_qpochPS (1 : W) (M := n + 1) (lt_succ_self n)]
        have hfin : pF c0H (qpochPSFin (1 : Jet5 W) (n + 1)) = qpochPSFin (1 : W) (n + 1) := by
          unfold qpochPSFin; rw [map_prod]; refine prod_congr rfl fun j _ => by simp [c0H]
        simpa [c0H, coeff_map] using congrArg (pK n) hfin
      have hk := congrArg (pK k) hq
      rw [coeff_map] at hk
      exact congrArg pC hk
    have hU0 : psJ0 (U : PS (Jet5 (PS W))) = qpochU ^ 3 := by
      rw [hU]
      have hQ0 : ∀ a : W, psJ0 (agQp a) = qpochU := fun a => by
        let c0H : Jet5 (PS W) →+* PS W := { toFun := Jet5.c0, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
        have h0 : ∀ f, psJ0 f = pF c0H f := fun f => by apply pE; intro k; simp [psJ0, c0H]
        rw [h0]; dsimp only [agQp, qpochU]; rw [map_mul]
        have hq' : ∀ x : Jet5 (PS W), pF c0H (qpochPS x) = qpochPS (c0H x) := fun x => by
          apply pE; intro k; rw [coeff_map, <- qpochPSFin_coeff_eq_qpochPS x (M := k + 1) (lt_succ_self k),
            <- qpochPSFin_coeff_eq_qpochPS (c0H x) (M := k + 1) (lt_succ_self k)]
          have hfin : pF c0H (qpochPSFin x (k + 1)) = qpochPSFin (c0H x) (k + 1) := by
            unfold qpochPSFin; rw [map_prod]; refine prod_congr rfl fun j _ => by simp
          simpa [coeff_map] using congrArg (pK k) hfin
        rw [hq', hq']
        have h1 : c0H ((agEpJ a * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) = expPS 1 := by
          change (1 : PS W) * expPS 1 = expPS 1; exact one_mul _
        have h2 : c0H (((agEpJ a * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) = expPS (-1) := by
          have : (agEpJ a)⁻¹.val.c0 = 1 := by
            have hm := congrArg Jet5.c0 (Units.inv_mul (agEpJ a))
            change ((agEpJ a)⁻¹ : (Jet5 (PS W))ˣ).val.c0 * 1 = 1 at hm; simpa using hm
          rw [show (agEpJ a * agZJ)⁻¹ = (agEpJ a)⁻¹ * agZJ⁻¹ by simp [mul_comm], val_mul]
          change ((agEpJ a)⁻¹ : (Jet5 (PS W))ˣ).val.c0 * expPS (-1) = expPS (-1)
          rw [this, one_mul]
        rw [h1, h2]
      rw [(ag_psJ_mul _ _).1, (ag_psJ_mul _ _).1, hQ0 0, hQ0 1, hQ0 (-1)]; ring
    have hUinv0 : psJ0 ((U⁻¹ : (PS (Jet5 (PS W)))ˣ) : PS (Jet5 (PS W))) * qpochU ^ 3 = 1 := by
      have h1 := congrArg psJ0 (Units.inv_mul U)
      rw [(ag_psJ_mul _ _).1, hU0] at h1
      have h1' : psJ0 (1 : PS (Jet5 (PS W))) = 1 := by
        apply pE; intro k; rw [psJ0, coeff_mk, coeff_one, coeff_one]; split_ifs <;> rfl
      rwa [h1'] at h1
    have hcr3 : qpochU ^ 3 * C_u ^ 3 = embedQ (eulerProd ^ 3) := by
      calc qpochU ^ 3 * C_u ^ 3 = (qpochU * C_u) ^ 3 := by ring
        _ = (embedQ eulerProd) ^ 3 := by rw [qpochU_mul_C_u]
        _ = embedQ (eulerProd ^ 3) := (embedQ_pow _ 3).symm
    have hps_neg : ∀ A : PS (Jet5 (PS W)), psJ3 (-A) = -psJ3 A := fun A => by apply pE; intro k; rfl
    have hprod_R : psJ3 (pF agPhi (eulerProd (K := Jet5 W) ^ 2) * (agJm1 * agJp2 * agJm1)) =
        (-2 : W) • embedQ (eulerProd ^ 8) := by
      rw [(ag_psJ_mul _ _).2.2.2, hJ3.1, hJ3.2.1, hJ3.2.2.1, hJ3.2.2.2, heu0]
      simp only [mul_zero, add_zero, mul_smul_comm]
      congr 1; rw [<- embedQ_mul]; congr 1; ring
    have hR0 : psJ0 (pF agPhi (eulerProd (K := Jet5 W) ^ 2) * (agJm1 * agJp2 * agJm1)) = 0 := by
      rw [(ag_psJ_mul _ _).1, hJ3.1, mul_zero]
    have hR1 : psJ1 (pF agPhi (eulerProd (K := Jet5 W) ^ 2) * (agJm1 * agJp2 * agJm1)) = 0 := by
      rw [(ag_psJ_mul _ _).2.1, hJ3.1, hJ3.2.1, mul_zero, mul_zero, add_zero]
    have hR2 : psJ2 (pF agPhi (eulerProd (K := Jet5 W) ^ 2) * (agJm1 * agJp2 * agJm1)) = 0 := by
      rw [(ag_psJ_mul _ _).2.2.1, hJ3.1, hJ3.2.1, hJ3.2.2.1, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    rw [show pF agPhi (eulerProd (K := Jet5 W) ^ 2) * agJm1 * agJp2 * agJm1 =
        pF agPhi (eulerProd (K := Jet5 W) ^ 2) * (agJm1 * agJp2 * agJm1) by ring,
      mul_neg, hps_neg, (ag_psJ_mul _ _).2.2.2, hR0, hR1, hR2, hprod_R]
    simp only [mul_zero, add_zero, neg_smul, mul_neg, neg_neg, mul_smul_comm]
    congr 1
    calc psJ0 ((U⁻¹ : (PS (Jet5 (PS W)))ˣ) : PS (Jet5 (PS W))) * embedQ (eulerProd ^ 8)
        = psJ0 ((U⁻¹ : (PS (Jet5 (PS W)))ˣ) : PS (Jet5 (PS W))) *
            (embedQ (eulerProd ^ 5) * embedQ (eulerProd ^ 3)) := by rw [show eulerProd ^ 8 = eulerProd ^ 5 * eulerProd ^ 3 by ring, embedQ_mul]
      _ = (psJ0 ((U⁻¹ : (PS (Jet5 (PS W)))ˣ) : PS (Jet5 (PS W))) * qpochU ^ 3) *
            (embedQ (eulerProd ^ 5) * C_u ^ 3) := by
          rw [<- hcr3, mul_left_comm (embedQ (eulerProd ^ 5)) (qpochU ^ 3), <- mul_assoc]
      _ = embedQ (eulerProd ^ 5) * C_u ^ 3 := by rw [hUinv0, one_mul]
set_option maxHeartbeats 400000 in
private lemma ag_hLHS3 :
    psJ3 (pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJp2 * agOmp * agOmm * (1 + agOm0 * agHJ 0) +
       pC (agPhi ((expUnit 2 : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * agOm0 * agOmm * (1 + agOmp * agHJ 1) +
       pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * agOm0 * agOmp * (1 + agOmm * agHJ (-1))) =
      (2 : W) • (embedQ (eulerProd ^ 2) *
        (pC ((1 - expPS 1) ^ 3) *
          ((1 / 2 : W) • ((6 : W) • deltaPS agH0 + derivU (derivU agH0) + (3 : W) • derivU agH0 + (9 / 4 : W) • agH0) -
            (3 : W) • (embedQ (((1 / 24 : W) • E2)) * agH0)) -
          (3 : W) • (embedQ (((1 / 24 : W) • E2)) * pC ((1 - expPS 1) ^ 2)) +
          pC ((1 / 8 : W) • ((9 : PS W) - (2 : W) • expPS 1 + expPS 1 ^ 2)))) := by
    let F1J : PS (Jet5 (PS W)) := pC (agEpJ (1 / 2) : Jet5 (PS W)) * agJm1
    let F2J : PS (Jet5 (PS W)) := -(pC (agEpJ (-1) : Jet5 (PS W)) * agJp2)
    have hC_ep : ∀ c : W,
        psJ0 (pC (agEpJ c : Jet5 (PS W))) = 1 /\
        psJ1 (pC (agEpJ c : Jet5 (PS W))) = pC (pC c) /\
        psJ2 (pC (agEpJ c : Jet5 (PS W))) = pC (pC (c ^ 2 / 2)) /\
        psJ3 (pC (agEpJ c : Jet5 (PS W))) = pC (pC (c ^ 3 / 6)) := fun c => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply pE; intro n; simp only [psJ0, psJ1, psJ2, psJ3, coeff_mk, coeff_C, coeff_one]; split_ifs <;> rfl)
    have hF1 : psJ0 F1J = 0 /\ psJ1 F1J = embedQ (eulerProd ^ 2) /\ psJ2 F1J = 0 /\
        psJ3 F1J = embedQ (eulerProd ^ 2 * ((1 / 24 : W) • E2)) := by
      have hJm := ag_hJ_exp (-1); have he := hC_ep (1 / 2)
      refine ⟨by rw [(ag_psJ_mul _ _).1, hJm.1, mul_zero],
        by rw [(ag_psJ_mul _ _).2.1, hJm.1, he.1, hJm.2.1, mul_zero, add_zero, one_mul, embedQ_smul]; norm_num,
        by rw [(ag_psJ_mul _ _).2.2.1, hJm.1, he.1, he.2.1, hJm.2.1, hJm.2.2.1, mul_zero, add_zero, one_mul,
              embedQ_smul, embedQ_smul, mul_smul_comm, C_C_mul_embedQ, smul_smul, <- add_smul]
           norm_num,
        by rw [(ag_psJ_mul _ _).2.2.2, hJm.1, he.1, he.2.1, he.2.2.1, hJm.2.1, hJm.2.2.1, hJm.2.2.2,
              mul_zero, add_zero, one_mul, show embedQ ((-(-1 : W) ^ 3 / 8) • eulerProd ^ 2 - (-1 : W) ^ 3 • (eulerProd ^ 2 * ((1 / 24 : W) • E2))) =
                embedQ ((-(-1 : W) ^ 3 / 8) • eulerProd ^ 2) - embedQ ((-1 : W) ^ 3 • (eulerProd ^ 2 * ((1 / 24 : W) • E2))) from map_sub _ _ _,
              embedQ_smul, embedQ_smul, embedQ_smul, embedQ_smul,
              mul_smul_comm, mul_smul_comm, mul_smul_comm, C_C_mul_embedQ, C_C_mul_embedQ, smul_smul, smul_smul]
           module⟩
    have hF2 : psJ0 F2J = 0 /\ psJ1 F2J = (2 : W) • embedQ (eulerProd ^ 2) /\ psJ2 F2J = 0 /\
        psJ3 F2J = (8 : W) • embedQ (eulerProd ^ 2 * ((1 / 24 : W) • E2)) := by
      have hJp := ag_hJ_exp 2; have he := hC_ep (-1)
      have hneg0 : ∀ A : PS (Jet5 (PS W)), psJ0 (-A) = -psJ0 A := fun _ => by apply pE; intro k; rfl
      have hneg1 : ∀ A : PS (Jet5 (PS W)), psJ1 (-A) = -psJ1 A := fun _ => by apply pE; intro k; rfl
      have hneg2 : ∀ A : PS (Jet5 (PS W)), psJ2 (-A) = -psJ2 A := fun _ => by apply pE; intro k; rfl
      have hneg3 : ∀ A : PS (Jet5 (PS W)), psJ3 (-A) = -psJ3 A := fun _ => by apply pE; intro k; rfl
      refine ⟨by rw [hneg0, (ag_psJ_mul _ _).1, hJp.1, mul_zero, neg_zero],
        by rw [hneg1, (ag_psJ_mul _ _).2.1, hJp.1, he.1, hJp.2.1, mul_zero, add_zero, one_mul, embedQ_smul]; norm_num,
        by rw [hneg2, (ag_psJ_mul _ _).2.2.1, hJp.1, he.1, he.2.1, hJp.2.1, hJp.2.2.1, mul_zero, add_zero, one_mul,
              embedQ_smul, embedQ_smul, mul_smul_comm, C_C_mul_embedQ, smul_smul, <- add_smul]
           norm_num,
        by rw [hneg3, (ag_psJ_mul _ _).2.2.2, hJp.1, he.1, he.2.1, he.2.2.1, hJp.2.1, hJp.2.2.1, hJp.2.2.2,
              mul_zero, add_zero, one_mul, show embedQ ((-2 ^ 3 / 8 : W) • eulerProd ^ 2 - (2 : W) ^ 3 • (eulerProd ^ 2 * ((1 / 24 : W) • E2))) =
                embedQ ((-2 ^ 3 / 8 : W) • eulerProd ^ 2) - embedQ ((2 : W) ^ 3 • (eulerProd ^ 2 * ((1 / 24 : W) • E2))) from map_sub _ _ _,
              embedQ_smul, embedQ_smul, embedQ_smul, embedQ_smul,
              mul_smul_comm, mul_smul_comm, mul_smul_comm, C_C_mul_embedQ, C_C_mul_embedQ, smul_smul, smul_smul]
           module⟩
    have hep_mul : ∀ a b : W, (pC (agEpJ a : Jet5 (PS W))) * pC (agEpJ b : Jet5 (PS W)) =
        pC (agEpJ (a + b) : Jet5 (PS W)) := fun a b => by
      rw [<- map_mul]; congr 1; change agPhi (expVal a) * agPhi (expVal b) = agPhi (expVal (a + b))
      rw [<- map_mul, expVal_mul]
    let Ap := pC (agEpJ (3 / 2) : Jet5 (PS W)) * agOmm * (1 + agOmp * agHJ 1)
    let Am := pC (agEpJ (-3 / 2) : Jet5 (PS W)) * agOmp * (1 + agOmm * agHJ (-1))
    have hrew : pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJp2 * agOmp * agOmm * (1 + agOm0 * agHJ 0) +
        pC (agPhi ((expUnit 2 : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * agOm0 * agOmm * (1 + agOmp * agHJ 1) +
        pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * agOm0 * agOmp * (1 + agOmm * agHJ (-1)) =
        -(F2J * (agOmp * agOmm * (1 + agOm0 * agHJ 0))) + F1J * (agOm0 * (Ap + Am)) := by
      have h2 : pC (agPhi ((expUnit 2 : (Jet5 W)ˣ) : Jet5 W)) =
          pC (agEpJ (1 / 2) : Jet5 (PS W)) * pC (agEpJ (3 / 2) : Jet5 (PS W)) := by
        rw [hep_mul]; norm_num; rfl
      have hm1 : pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) =
          pC (agEpJ (1 / 2) : Jet5 (PS W)) * pC (agEpJ (-3 / 2) : Jet5 (PS W)) := by
        rw [hep_mul]; norm_num; rfl
      dsimp only [F1J, F2J, Ap, Am]
      calc pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJp2 * agOmp * agOmm * (1 + agOm0 * agHJ 0) +
            pC (agPhi ((expUnit 2 : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * agOm0 * agOmm * (1 + agOmp * agHJ 1) +
            pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * agOm0 * agOmp * (1 + agOmm * agHJ (-1))
          = -(-(pC (agEpJ (-1) : Jet5 (PS W)) * agJp2) * (agOmp * agOmm * (1 + agOm0 * agHJ 0))) +
            (pC (agEpJ (1 / 2) : Jet5 (PS W)) * pC (agEpJ (3 / 2) : Jet5 (PS W))) * agJm1 * agOm0 * agOmm * (1 + agOmp * agHJ 1) +
            (pC (agEpJ (1 / 2) : Jet5 (PS W)) * pC (agEpJ (-3 / 2) : Jet5 (PS W))) * agJm1 * agOm0 * agOmp * (1 + agOmm * agHJ (-1)) := by
            rw [<- h2, <- hm1]; change _ + _ + _ = -(-(pC (agPhi _) * agJp2) * _) + _ + _; ring
        _ = _ := by ring
    rw [hrew]
    have hom_gen : ∀ c : W,
        psJ0 (pC (1 - ((agEpJ c * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)))) = pC (1 - expPS 1) /\
        psJ1 (pC (1 - ((agEpJ c * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)))) = pC ((-c : W) • expPS 1) /\
        psJ2 (pC (1 - ((agEpJ c * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)))) = pC ((-c ^ 2 / 2 : W) • expPS 1) := fun c => by
      refine ⟨?_, ?_, ?_⟩
      . apply pE; intro n; simp only [psJ0, coeff_mk, coeff_C]
        split_ifs
        . change (1 : PS W) - (1 : PS W) * expPS 1 = 1 - expPS 1; rw [one_mul]
        . rfl
      . apply pE; intro n; simp only [psJ1, coeff_mk, coeff_C]
        split_ifs
        . change (0 : PS W) - ((1 : PS W) * 0 + pC c * expPS 1) = (-c : W) • expPS 1
          rw [mul_zero, zero_add, zero_sub, C_mul_eq_smul, neg_smul]
        . rfl
      . apply pE; intro n; simp only [psJ2, coeff_mk, coeff_C]
        split_ifs
        . change (0 : PS W) - ((1 : PS W) * 0 + pC c * 0 + pC (c ^ 2 / 2) * expPS 1) = (-c ^ 2 / 2 : W) • expPS 1
          rw [mul_zero, mul_zero, add_zero, zero_add, zero_sub, C_mul_eq_smul, <- neg_smul]; congr 1; ring
        . rfl
    have hom : psJ0 agOm0 = pC (1 - expPS 1) /\ psJ1 agOm0 = 0 /\ psJ2 agOm0 = 0 /\
        psJ0 agOmp = pC (1 - expPS 1) /\ psJ1 agOmp = -pC (expPS 1) /\ psJ2 agOmp = pC ((-1 / 2 : W) • expPS 1) /\
        psJ0 agOmm = pC (1 - expPS 1) /\ psJ1 agOmm = pC (expPS 1) /\ psJ2 agOmm = pC ((-1 / 2 : W) • expPS 1) := by
      have h0 := hom_gen 0; have h1 := hom_gen 1; have hm := hom_gen (-1)
      dsimp only [agOm0, agOmp, agOmm]
      refine ⟨h0.1, by rw [h0.2.1]; simp, by rw [h0.2.2]; simp,
        h1.1, by rw [h1.2.1]; simp, by rw [h1.2.2]; norm_num,
        hm.1, by rw [hm.2.1]; simp, by rw [hm.2.2]; norm_num⟩
    have hpm : psJ0 (agOmp * agOmm) = pC ((1 - expPS 1) ^ 2) /\
        psJ1 (agOmp * agOmm) = 0 /\ psJ2 (agOmp * agOmm) = -pC (expPS 1) := by
      refine ⟨by rw [(ag_psJ_mul _ _).1, hom.2.2.2.1, hom.2.2.2.2.2.2.1, <- map_mul, sq],
        by rw [(ag_psJ_mul _ _).2.1, hom.2.2.2.1, hom.2.2.2.2.1, hom.2.2.2.2.2.2.1, hom.2.2.2.2.2.2.2.1]; ring,
        by rw [(ag_psJ_mul _ _).2.2.1, hom.2.2.2.1, hom.2.2.2.2.1, hom.2.2.2.2.2.1, hom.2.2.2.2.2.2.1,
              hom.2.2.2.2.2.2.2.1, hom.2.2.2.2.2.2.2.2]
           simp only [<- map_mul, <- map_add, <- map_neg]; congr 1
           simp only [mul_sub, sub_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, neg_mul]; module⟩
    have hApAm : Ap + Am =
        (pC (agEpJ (3 / 2) : Jet5 (PS W)) * agOmm + pC (agEpJ (-3 / 2) : Jet5 (PS W)) * agOmp) +
        (agOmp * agOmm) * (pC (agEpJ (3 / 2) : Jet5 (PS W)) * agHJ 1 + pC (agEpJ (-3 / 2) : Jet5 (PS W)) * agHJ (-1)) := by
      dsimp only [Ap, Am]; ring
    have hB1 : psJ0 (agOmp * agOmm * (1 + agOm0 * agHJ 0)) = pC ((1 - expPS 1) ^ 2) * (1 + pC (1 - expPS 1) * agH0) /\
        psJ2 (agOmp * agOmm * (1 + agOm0 * agHJ 0)) = -pC (expPS 1) * (1 + pC (1 - expPS 1) * agH0) := by
      have hH0_0 := (ag_hH_jet 0).1
      have hH0_1 := (ag_hH_jet 0).2.1; rw [zero_smul] at hH0_1
      have hH0_2 := (ag_hH_jet 0).2.2
      have h0e : agEpJ (3 * 0 / 2) = 1 := Units.ext (by change agPhi (expVal (3 * 0 / 2)) = 1; norm_num; rw [expVal_zero, map_one])
      rw [h0e, val_one, map_one, one_mul, show (0 : W) ^ 2 / 2 = 0 by norm_num, zero_smul] at hH0_2
      have h1U : psJ0 (1 + agOm0 * agHJ 0) = 1 + pC (1 - expPS 1) * agH0 /\
          psJ1 (1 + agOm0 * agHJ 0) = 0 /\ psJ2 (1 + agOm0 * agHJ 0) = 0 := by
        have hadd : ∀ (X Y : PS (Jet5 (PS W))),
            psJ0 (X + Y) = psJ0 X + psJ0 Y /\ psJ1 (X + Y) = psJ1 X + psJ1 Y /\ psJ2 (X + Y) = psJ2 X + psJ2 Y := fun _ _ => ⟨rfl, rfl, rfl⟩
        have hone : psJ0 (1 : PS (Jet5 (PS W))) = 1 /\
            psJ1 (1 : PS (Jet5 (PS W))) = 0 /\ psJ2 (1 : PS (Jet5 (PS W))) = 0 := by
          refine ⟨?_, ?_, ?_⟩ <;> (apply pE; intro k; simp [psJ0, psJ1, psJ2, coeff_one]; split_ifs <;> rfl)
        refine ⟨by rw [(hadd _ _).1, hone.1, (ag_psJ_mul _ _).1, hom.1, hH0_0],
          by rw [(hadd _ _).2.1, hone.2.1, zero_add, (ag_psJ_mul _ _).2.1, hom.1, hom.2.1, hH0_1]; simp,
          by rw [(hadd _ _).2.2, hone.2.2, zero_add, (ag_psJ_mul _ _).2.2.1, hom.1, hom.2.1, hom.2.2.1, hH0_1, hH0_2]; simp⟩
      refine ⟨by rw [(ag_psJ_mul _ _).1, hpm.1, h1U.1],
        by rw [(ag_psJ_mul _ _).2.2.1, hpm.1, hpm.2.1, hpm.2.2, h1U.1, h1U.2.1, h1U.2.2]; simp⟩
    have hB2 : psJ0 (agOm0 * (Ap + Am)) = (2 : W) • (pC ((1 - expPS 1) ^ 2) * (1 + pC (1 - expPS 1) * agH0)) /\
        psJ2 (agOm0 * (Ap + Am)) =
          pC ((1 - expPS 1) * ((9 / 4 : W) • 1 - (1 / 4 : W) • expPS 1)) -
          (2 : W) • (pC (1 - expPS 1) * pC (expPS 1) * agH0) +
          pC ((1 - expPS 1) ^ 3) *
            ((6 : W) • deltaPS agH0 + derivU (derivU agH0) + (3 : W) • derivU agH0 + (9 / 4 : W) • agH0) := by
      have hadd : ∀ (X Y : PS (Jet5 (PS W))),
          psJ0 (X + Y) = psJ0 X + psJ0 Y /\ psJ1 (X + Y) = psJ1 X + psJ1 Y /\ psJ2 (X + Y) = psJ2 X + psJ2 Y := fun _ _ => ⟨rfl, rfl, rfl⟩
      have he3p := hC_ep (3 / 2); have he3m := hC_ep (-3 / 2)
      have hH1 := ag_hH_jet 1; have hHm := ag_hH_jet (-1)
      have hP1_0 : psJ0 (pC (agEpJ (3 / 2) : Jet5 (PS W)) * agOmm + pC (agEpJ (-3 / 2) : Jet5 (PS W)) * agOmp) =
          (2 : W) • pC (1 - expPS 1) := by
        rw [(hadd _ _).1, (ag_psJ_mul _ _).1, (ag_psJ_mul _ _).1, he3p.1, he3m.1, hom.2.2.2.1, hom.2.2.2.2.2.2.1, one_mul]
        module
      have hP1_2 : psJ2 (pC (agEpJ (3 / 2) : Jet5 (PS W)) * agOmm + pC (agEpJ (-3 / 2) : Jet5 (PS W)) * agOmp) =
          pC ((9 / 4 : W) • 1 - (1 / 4 : W) • expPS 1) := by
        rw [(hadd _ _).2.2, (ag_psJ_mul _ _).2.2.1, (ag_psJ_mul _ _).2.2.1,
          he3p.1, he3p.2.1, he3p.2.2.1, he3m.1, he3m.2.1, he3m.2.2.1,
          hom.2.2.2.1, hom.2.2.2.2.1, hom.2.2.2.2.2.1,
          hom.2.2.2.2.2.2.1, hom.2.2.2.2.2.2.2.1, hom.2.2.2.2.2.2.2.2]
        simp only [one_mul, <- map_mul, <- map_add, <- map_neg, C_mul_eq_smul]
        congr 1; module
      have hP2_0 : psJ0 (pC (agEpJ (3 / 2) : Jet5 (PS W)) * agHJ 1 + pC (agEpJ (-3 / 2) : Jet5 (PS W)) * agHJ (-1)) =
          (2 : W) • agH0 := by
        rw [(hadd _ _).1, (ag_psJ_mul _ _).1, (ag_psJ_mul _ _).1, he3p.1, he3m.1, hH1.1, hHm.1, one_mul]
        module
      have hP2_1 : psJ1 (pC (agEpJ (3 / 2) : Jet5 (PS W)) * agHJ 1 + pC (agEpJ (-3 / 2) : Jet5 (PS W)) * agHJ (-1)) = 0 := by
        have hCC : ∀ (c : W) (F : PS (PS W)), pC (pC c) * F = c • F := fun c F => by
          apply pE; intro n; rw [coeff_C_mul, coeff_qsmul, C_mul_eq_smul]
        rw [(hadd _ _).2.1, (ag_psJ_mul _ _).2.1, (ag_psJ_mul _ _).2.1, he3p.1, he3p.2.1, he3m.1, he3m.2.1,
          hH1.1, hH1.2.1, hHm.1, hHm.2.1, one_mul, one_mul, hCC, hCC]; module
      have hP2_2 : psJ2 (pC (agEpJ (3 / 2) : Jet5 (PS W)) * agHJ 1 + pC (agEpJ (-3 / 2) : Jet5 (PS W)) * agHJ (-1)) =
          (6 : W) • deltaPS agH0 + derivU (derivU agH0) + (3 : W) • derivU agH0 + (9 / 4 : W) • agH0 := by
        rw [(hadd _ _).2.2, show (3 / 2 : W) = 3 * 1 / 2 by norm_num, show (-3 / 2 : W) = 3 * (-1) / 2 by norm_num,
          hH1.2.2, hHm.2.2]
        module
      rw [hApAm]
      refine ⟨?_, ?_⟩
      . rw [(ag_psJ_mul _ _).1, hom.1, (hadd _ _).1, hP1_0, (ag_psJ_mul _ _).1, hpm.1, hP2_0]
        rw [mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, <- smul_add, mul_add, mul_one, <- mul_assoc, <- map_mul, sq]
        congr 1; ring
      . rw [(ag_psJ_mul _ _).2.2.1, hom.1, hom.2.1, hom.2.2.1, zero_mul, zero_mul, add_zero, add_zero,
          (hadd _ _).2.2, hP1_2, (ag_psJ_mul _ _).2.2.1, hpm.1, hpm.2.1, hpm.2.2, hP2_0, hP2_1, hP2_2]
        simp only [zero_mul, add_zero, mul_add, neg_mul, mul_neg, mul_smul_comm, <- mul_assoc, <- map_mul]
        have h3 : (1 - expPS 1) * (1 - expPS 1) ^ 2 = (1 - expPS 1) ^ 3 := by ring
        rw [h3, map_mul, smul_neg, <- sub_eq_add_neg]; ring
    have hadd3 : ∀ X Y : PS (Jet5 (PS W)), psJ3 (X + Y) = psJ3 X + psJ3 Y := fun _ _ => rfl
    have hneg3 : ∀ X : PS (Jet5 (PS W)), psJ3 (-X) = -psJ3 X := fun _ => by apply pE; intro k; rfl
    rw [hadd3, hneg3, (ag_psJ_mul F2J _).2.2.2, (ag_psJ_mul F1J _).2.2.2,
      hF2.1, hF2.2.1, hF2.2.2.1, hF2.2.2.2, hF1.1, hF1.2.1, hF1.2.2.1, hF1.2.2.2,
      hB1.1, hB1.2, hB2.1, hB2.2]
    have hCsm : ∀ (c : W) (p : PS W), pC (c • p) = c • pC p := fun c p => by
      apply pE; intro n; rw [coeff_C, coeff_qsmul, coeff_C]; split_ifs <;> simp
    have hpow2 : pC ((1 - expPS 1) ^ 2) = (1 - pC (expPS 1)) ^ 2 := by rw [map_pow, map_sub, map_one]
    have hpow3 : pC ((1 - expPS 1) ^ 3) = (1 - pC (expPS 1)) ^ 3 := by rw [map_pow, map_sub, map_one]
    have hC1 : pC (1 - expPS 1) = 1 - pC (expPS 1) := by rw [map_sub, map_one]
    have hC9 : pC ((1 - expPS 1) * ((9 / 4 : W) • 1 - (1 / 4 : W) • expPS 1)) =
        (1 - pC (expPS 1)) * ((9 / 4 : W) • (1 : PS (PS W)) - (1 / 4 : W) • pC (expPS 1)) := by
      rw [map_mul, map_sub, map_one, map_sub, hCsm, hCsm, map_one]
    have hC8 : pC ((1 / 8 : W) • ((9 : PS W) - (2 : W) • expPS 1 + expPS 1 ^ 2)) =
        (1 / 8 : W) • ((9 : PS (PS W)) - (2 : W) • pC (expPS 1) + pC (expPS 1) ^ 2) := by
      rw [hCsm, map_add, map_sub, map_ofNat, hCsm, map_pow]
    rw [hpow2, hpow3, hC1, hC9, hC8, embedQ_mul]
    have hmul4 : ∀ A B : PS (PS W), (4 : W) • A = (4 : W) • B -> A = B := fun A B h => by
      have := congrArg ((1 / 4 : W) • ·) h; simpa [smul_smul] using this
    have hofN : ∀ (n : ℕ) [n.AtLeastTwo] (X : PS (PS W)),
        (OfNat.ofNat n : W) • X = (OfNat.ofNat n : PS (PS W)) * X := fun n _ X => by
      rw [show (OfNat.ofNat n : W) = (n : W) from rfl, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; rfl
    apply hmul4
    simp only [zero_mul, zero_add, add_zero, mul_add, mul_sub, sub_mul,
      smul_add, smul_sub, smul_neg, smul_mul_assoc, mul_smul_comm, smul_smul]
    norm_num
    simp only [hofN]
    ring
set_option maxHeartbeats 2400000 in
private lemma ag_hclean :
    pC ((1 - expPS 1) ^ 3) *
      ((1 / 2 : W) • ((6 : W) • deltaPS agH0 + derivU (derivU agH0) + (3 : W) • derivU agH0 + (9 / 4 : W) • agH0) -
        (3 : W) • (embedQ (((1 / 24 : W) • E2)) * agH0)) -
      (3 : W) • (embedQ (((1 / 24 : W) • E2)) * pC ((1 - expPS 1) ^ 2)) +
      pC ((1 / 8 : W) • ((9 : PS W) - (2 : W) • expPS 1 + expPS 1 ^ 2)) =
      embedQ (eulerProd ^ 3) * C_u ^ 3 := by
  have hasd := universal_ASD_3term (1 : (Jet5 W)ˣ) (expUnit 1) (expUnit (-1))
  dsimp only at hasd
  have hev_asd := congrArg (evalZPS agZJ 0 ∘ mapTheta agPhi) hasd
  dsimp only [Function.comp_apply] at hev_asd
  have hQp_unit : IsUnit (agQp 0 * agQp 1 * agQp (-1)) := by
    have h1 : ∀ a : W, IsUnit (agQp a) := fun a =>
      PowerSeries.isUnit_iff_constantCoeff.2 (by
        dsimp only [agQp]; rw [map_mul, qpochPS_constantCoeff, qpochPS_constantCoeff, mul_one]; exact isUnit_one)
    exact ((h1 0).mul (h1 1)).mul (h1 (-1))
  have h1m1 : (1 : (Jet5 W)ˣ) * (expUnit 1)⁻¹ = expUnit (-1) := Units.ext (by
    change (1 : Jet5 W) * expVal (-1) = expVal (-1); rw [one_mul])
  have h2m3 : expUnit 1 * (expUnit (-1))⁻¹ = expUnit 2 := Units.ext (by
    change expVal 1 * expVal 1 = expVal 2; rw [expVal_mul]; norm_num)
  have h3m1 : expUnit (-1) * (1 : (Jet5 W)ˣ)⁻¹ = expUnit (-1) := Units.ext (by simp)
  have hw0' : (1 : (Jet5 W)ˣ) * expUnit 1 * expUnit (-1) = 1 := Units.ext (by
    change (1 : Jet5 W) * expVal 1 * expVal (-1) = 1
    rw [one_mul, expVal_mul, add_neg_cancel, expVal_zero])
  have hp3 : ∀ a : W, expUnit a ^ (3 : ℕ) = expUnit (3 * a) := fun a => Units.ext (by
    change expVal a ^ 3 = expVal (3 * a)
    rw [pow_succ, pow_succ, pow_one, expVal_mul, expVal_mul]; congr 1; ring)
  have hev_add : ∀ f g : TS (Jet5 (PS W)), evalZPS agZJ 0 (f + g) = evalZPS agZJ 0 f + evalZPS agZJ 0 g := fun f g => by
    ext k; simp [evalZCoeff_add]
  have hev_neg : ∀ f : TS (Jet5 (PS W)), evalZPS agZJ 0 (-f) = -evalZPS agZJ 0 f := fun f => by
    ext k; simp [evalZCoeff_neg]
  have hev_C : ∀ c : Jet5 W, evalZPS agZJ 0 (mapTheta agPhi (C c)) = pC (agPhi c) := fun c => by
    apply pE; intro k; rw [evalZPS_coeff, coeff_C]
    classical rw [evalZCoeff_eq_sum agZJ 0 _ k {0}]
    . simp only [sum_singleton, zero_mul, sub_zero, mapTheta_coeff, C_coeff, zpow_zero, val_one, mul_one, true_and]
      by_cases hk : k = 0
      . subst hk; simp
      . rw [if_neg (by omega), if_neg hk, map_zero]
    . intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff, C_coeff] at hm
      split_ifs at hm with h
      . exact mem_singleton.2 h.1
      . exact absurd (map_zero agPhi) hm
  have hev_emb : ∀ p : PS (Jet5 W), evalZPS agZJ 0 (mapTheta agPhi (embedPS p)) = pF agPhi p := fun p => by
    apply pE; intro k; rw [evalZPS_coeff, coeff_map]
    classical rw [evalZCoeff_eq_sum agZJ 0 _ k {0}]
    . simp [mapTheta_coeff, embedPS_coeff]
    . intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff, embedPS_coeff] at hm
      split_ifs at hm with h
      . exact mem_singleton.2 h.1
      . exact absurd (map_zero agPhi) hm
  have hm_add : ∀ f g : TS (Jet5 W), mapTheta agPhi (f + g) = mapTheta agPhi f + mapTheta agPhi g := fun f g =>
    map_add (mapThetaHom agPhi) f g
  have hm_mul : ∀ f g : TS (Jet5 W), mapTheta agPhi (f * g) = mapTheta agPhi f * mapTheta agPhi g := fun f g =>
    map_mul (mapThetaHom agPhi) f g
  have hm_neg : ∀ f : TS (Jet5 W), mapTheta agPhi (-f) = -mapTheta agPhi f := fun f =>
    map_neg (mapThetaHom agPhi) f
  have hev_prod5 : ∀ (c : Jet5 W) (p : PS (Jet5 W)) (a1 a2 a3 : W),
      evalZPS agZJ 0 (mapTheta agPhi (C c * embedPS p * STilde (expUnit a1) (expUnit (3 * a1)) 1 * JProd (expUnit a2) * JProd (expUnit a3))) =
      pC (agPhi c) * pF agPhi p *
        (agQp a1 * (1 + pC (1 - (agEpJ a1 * agZJ : (Jet5 (PS W))ˣ).val) * agHJ a1)) *
        (pC (1 - (agEpJ a2 * agZJ : (Jet5 (PS W))ˣ).val) * agQp a2) *
        (pC (1 - (agEpJ a3 * agZJ : (Jet5 (PS W))ˣ).val) * agQp a3) := fun c p a1 a2 a3 => by
    have h1 := ag_hmin_C c
    have h2 := ag_hmin_emb p
    have h3 := ag_hmin_S (expUnit a1) (expUnit (3 * a1))
    have h4 := ag_hmin_J (expUnit a2)
    have h5 := ag_hmin_J (expUnit a3)
    have h12 := minSlope_mul_nonneg 0 h1 h2
    have h123 := minSlope_mul_nonneg 0 h12 h3
    have h1234 := minSlope_mul_nonneg 0 h123 h4
    rw [hm_mul, hm_mul, hm_mul, hm_mul,
      evalZPS_mul agZJ 0 h1234 h5, evalZPS_mul agZJ 0 h123 h4, evalZPS_mul agZJ 0 h12 h3, evalZPS_mul agZJ 0 h1 h2,
      hev_C, hev_emb, ag_hST_ev a1, ag_hJP_ev a2, ag_hJP_ev a3]
  have hev_rhs4 : ∀ (p1 p2 p3 p4 : PS (Jet5 W)),
      evalZPS agZJ 0 (mapTheta agPhi (embedPS p1 * embedPS p2 * embedPS p3 * embedPS p4)) =
      pF agPhi p1 * pF agPhi p2 * pF agPhi p3 * pF agPhi p4 := fun p1 p2 p3 p4 => by
    have h1 := ag_hmin_emb p1; have h2 := ag_hmin_emb p2; have h3 := ag_hmin_emb p3; have h4 := ag_hmin_emb p4
    have h12 := minSlope_mul_nonneg 0 h1 h2
    have h123 := minSlope_mul_nonneg 0 h12 h3
    rw [hm_mul, hm_mul, hm_mul,
      evalZPS_mul agZJ 0 h123 h4, evalZPS_mul agZJ 0 h12 h3, evalZPS_mul agZJ 0 h1 h2,
      hev_emb, hev_emb, hev_emb, hev_emb]
  have h10 : (1 : (Jet5 W)ˣ) = expUnit 0 := Units.ext expVal_zero.symm
  rw [h1m1, h2m3, h3m1, hw0', inv_one, one_pow, one_mul, one_mul, one_mul, hp3 1, hp3 (-1), h10] at hev_asd
  rw [hm_add, hm_add, hev_add, hev_add, hm_neg, hev_neg] at hev_asd
  have h30 : (3 * 0 : W) = 0 := by norm_num
  have h1s := hev_prod5 ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W) (evalZPS (expUnit 2) 0 (JProd (expUnit 0))) 0 1 (-1)
  rw [h30] at h1s
  have h2s := hev_prod5 ((expUnit 2 : (Jet5 W)ˣ) : Jet5 W) (evalZPS (expUnit (-1)) 0 (JProd (expUnit 0))) 1 (-1) 0
  have h3s := hev_prod5 ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W) (evalZPS (expUnit (-1)) 0 (JProd (expUnit 0))) (-1) 0 1
  have hrs := hev_rhs4 (eulerProd (K := Jet5 W) ^ 2) (evalZPS (expUnit (-1)) 0 (JProd (expUnit 0)))
    (evalZPS (expUnit 2) 0 (JProd (expUnit 0))) (evalZPS (expUnit (-1)) 0 (JProd (expUnit 0)))
  rw [h1s, h2s, h3s, hrs] at hev_asd
  rcases hQp_unit with ⟨U, hU⟩
  have hLHS_fac :
      pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJp2 * (agQp 0 * (1 + agOm0 * agHJ 0)) * (agOmp * agQp 1) * (agOmm * agQp (-1)) +
      pC (agPhi ((expUnit 2 : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * (agQp 1 * (1 + agOmp * agHJ 1)) * (agOmm * agQp (-1)) * (agOm0 * agQp 0) +
      pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * (agQp (-1) * (1 + agOmm * agHJ (-1))) * (agOm0 * agQp 0) * (agOmp * agQp 1) =
      (agQp 0 * agQp 1 * agQp (-1)) *
        (pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJp2 * agOmp * agOmm * (1 + agOm0 * agHJ 0) +
         pC (agPhi ((expUnit 2 : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * agOm0 * agOmm * (1 + agOmp * agHJ 1) +
         pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W)) * agJm1 * agOm0 * agOmp * (1 + agOmm * agHJ (-1))) := by
    set q0 := agQp 0; set q1 := agQp 1; set qm := agQp (-1)
    set o0 := agOm0; set op := agOmp; set om := agOmm
    set h0 := 1 + o0 * agHJ 0; set h1 := 1 + op * agHJ 1; set hm := 1 + om * agHJ (-1)
    set c1 := pC (agPhi ((expUnit (-1) : (Jet5 W)ˣ) : Jet5 W))
    set c2 := pC (agPhi ((expUnit 2 : (Jet5 W)ˣ) : Jet5 W))
    ring
  rw [show pF agPhi (evalZPS (expUnit 2) 0 (JProd (expUnit 0))) = agJp2 by rw [<- h10]; rfl,
    show pF agPhi (evalZPS (expUnit (-1)) 0 (JProd (expUnit 0))) = agJm1 by rw [<- h10]; rfl,
    show pC (1 - (agEpJ 0 * agZJ : (Jet5 (PS W))ˣ).val) = agOm0 from rfl,
    show pC (1 - (agEpJ 1 * agZJ : (Jet5 (PS W))ˣ).val) = agOmp from rfl,
    show pC (1 - (agEpJ (-1) * agZJ : (Jet5 (PS W))ˣ).val) = agOmm from rfl,
    hLHS_fac, <- hU] at hev_asd
  have hdiv := congrArg (((U⁻¹ : (PS (Jet5 (PS W)))ˣ) : PS (Jet5 (PS W))) * ·) hev_asd
  rw [<- mul_assoc, Units.inv_mul, one_mul] at hdiv
  have h3 := congrArg psJ3 hdiv
  rw [ag_hLHS3, ag_hRHS3 U hU] at h3
  have hcancel := congrArg (fun X => (1 / 2 : W) • (embedQ (partGF ^ 2) * X)) h3
  have hcan2 : embedQ (partGF ^ 2) * embedQ (eulerProd ^ 2) = 1 := by
    rw [<- embedQ_mul]
    have h1 : partGF ^ 2 * eulerProd ^ 2 = 1 := by
      calc partGF ^ 2 * eulerProd ^ 2 = (eulerProd * partGF) ^ 2 := by ring
        _ = 1 := by rw [eulerProd_mul_partGF, one_pow]
    rw [h1, embedQ_one]
  have hcan5 : embedQ (partGF ^ 2) * embedQ (eulerProd ^ 5) = embedQ (eulerProd ^ 3) := by
    rw [<- embedQ_mul]
    have h1 : partGF ^ 2 * eulerProd ^ 5 = eulerProd ^ 3 := by
      calc partGF ^ 2 * eulerProd ^ 5 = (eulerProd * partGF) ^ 2 * eulerProd ^ 3 := by ring
        _ = eulerProd ^ 3 := by rw [eulerProd_mul_partGF, one_pow, one_mul]
    exact congrArg embedQ h1
  have hL : (1 / 2 : W) • (embedQ (partGF ^ 2) * ((2 : W) • (embedQ (eulerProd ^ 2) *
      (pC ((1 - expPS 1) ^ 3) *
        ((1 / 2 : W) • ((6 : W) • deltaPS agH0 + derivU (derivU agH0) + (3 : W) • derivU agH0 + (9 / 4 : W) • agH0) -
          (3 : W) • (embedQ (((1 / 24 : W) • E2)) * agH0)) -
        (3 : W) • (embedQ (((1 / 24 : W) • E2)) * pC ((1 - expPS 1) ^ 2)) +
        pC ((1 / 8 : W) • ((9 : PS W) - (2 : W) • expPS 1 + expPS 1 ^ 2)))))) =
      pC ((1 - expPS 1) ^ 3) *
        ((1 / 2 : W) • ((6 : W) • deltaPS agH0 + derivU (derivU agH0) + (3 : W) • derivU agH0 + (9 / 4 : W) • agH0) -
          (3 : W) • (embedQ (((1 / 24 : W) • E2)) * agH0)) -
        (3 : W) • (embedQ (((1 / 24 : W) • E2)) * pC ((1 - expPS 1) ^ 2)) +
        pC ((1 / 8 : W) • ((9 : PS W) - (2 : W) • expPS 1 + expPS 1 ^ 2)) := by
    rw [mul_smul_comm, smul_smul, show (1 / 2 : W) * 2 = 1 by norm_num, one_smul, <- mul_assoc, hcan2, one_mul]
  have hR : (1 / 2 : W) • (embedQ (partGF ^ 2) * ((2 : W) • (embedQ (eulerProd ^ 5) * C_u ^ 3))) =
      embedQ (eulerProd ^ 3) * C_u ^ 3 := by
    rw [mul_smul_comm, smul_smul, show (1 / 2 : W) * 2 = 1 by norm_num, one_smul, <- mul_assoc, hcan5]
  rw [<- hL, <- hR]; exact hcancel


private lemma agH0_eq_direct :
    agH0 = PowerSeries.mk fun k => ∑ n ∈ Finset.Icc (-(k : ℤ) - 2) ((k : ℤ) + 2),
      if n = 0 then 0 else if 0 < n then
        PowerSeries.coeff k (PowerSeries.C (if Even n then (1 : PowerSeries ℚ) else -1) *
          PowerSeries.X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
          (PowerSeries.mk fun j => if n.toNat ∣ j then expPS 1 ^ (j / n.toNat) else 0))
      else -PowerSeries.coeff k (PowerSeries.C ((if Even n then (1 : PowerSeries ℚ) else -1) * expPS (-1)) *
          PowerSeries.X ^ ((n * (3 * n + 1) / 2).toNat) *
          (PowerSeries.mk fun j => if (-n).toNat ∣ j then expPS (-1) ^ (j / (-n).toNat) else 0)) := by
  let c0Hom : Jet5 (PS W) →+* PS W :=
    { toFun := Jet5.c0, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  apply pE; intro k; rw [agH0, psJ0, agHJ, coeff_mk, coeff_mk, coeff_mk]
  have hsum : (∑ n ∈ Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), pK k (agHterm 0 n)).c0 =
      ∑ n ∈ Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), (pK k (agHterm 0 n)).c0 := by
    change c0Hom (∑ n ∈ Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), pK k (agHterm 0 n)) = _
    rw [map_sum]; rfl
  rw [hsum]; refine sum_congr rfl fun n _ => ?_
  dsimp only [agHterm]
  by_cases h0 : n = 0
  . rw [if_pos h0, if_pos h0, map_zero]; rfl
  . rw [if_neg h0, if_neg h0]
    have hep : (agEpJ 0 : (Jet5 (PS W))ˣ) = 1 := Units.ext (by
      change agPhi (expVal 0) = 1; rw [expVal_zero, map_one])
    have hep3 : (agEpJ (3 * 0) : (Jet5 (PS W))ˣ) = 1 := by rw [mul_zero]; exact hep
    by_cases hpos : 0 < n
    . rw [if_pos hpos, if_pos hpos]
      have hm : n.toNat ≠ 0 := by omega
      have hmap : pF c0Hom (pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
            ((agEpJ (3 * 0) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
          X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
          invOneSubPS ((agEpJ 0 * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) n.toNat) =
          pC (if Even n then (1 : PS W) else -1) *
            X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
            (pM fun j => if n.toNat ∣ j then expPS 1 ^ (j / n.toNat) else 0) := by
        rw [map_mul, map_mul, map_C, map_pow, map_X]
        have hc1 : c0Hom ((if Even n then (1 : Jet5 (PS W)) else -1) *
            ((agEpJ (3 * 0) ^ n : (Jet5 (PS W))ˣ) : Jet5 (PS W))) =
            if Even n then (1 : PS W) else -1 := by
          rw [hep3, one_zpow, val_one, mul_one]; split_ifs <;> rfl
        have hinv : pF c0Hom (invOneSubPS ((agEpJ 0 * agZJ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) n.toNat) =
            pM fun j => if n.toNat ∣ j then expPS 1 ^ (j / n.toNat) else 0 := by
          apply pE; intro j; rw [coeff_map, invOneSubPS, coeff_mk, coeff_mk, if_neg hm]
          split_ifs with hd
          . rw [map_pow]; congr 1; rw [hep, one_mul]; rfl
          . exact map_zero _
        rw [hc1, hinv]
      have hkc := congrArg (pK k) hmap
      rw [coeff_map] at hkc; exact hkc
    . rw [if_neg hpos, if_neg hpos]
      have hm : (-n).toNat ≠ 0 := by omega
      have hmap : pF c0Hom (-(pC ((if Even n then (1 : Jet5 (PS W)) else -1) *
            ((agEpJ (3 * 0) ^ n * (agEpJ 0 * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) *
          X ^ ((n * (3 * n + 1) / 2).toNat) *
          invOneSubPS (((agEpJ 0 * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat)) =
          -(pC ((if Even n then (1 : PS W) else -1) * expPS (-1)) *
            X ^ ((n * (3 * n + 1) / 2).toNat) *
            (pM fun j => if (-n).toNat ∣ j then expPS (-1) ^ (j / (-n).toNat) else 0)) := by
        rw [map_neg, map_mul, map_mul, map_C, map_pow, map_X]
        have hc1 : c0Hom ((if Even n then (1 : Jet5 (PS W)) else -1) *
            ((agEpJ (3 * 0) ^ n * (agEpJ 0 * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W))) =
            (if Even n then (1 : PS W) else -1) * expPS (-1) := by
          rw [hep3, one_zpow, one_mul, hep, one_mul, map_mul]
          congr 1; split_ifs <;> rfl
        have hinv : pF c0Hom (invOneSubPS (((agEpJ 0 * agZJ)⁻¹ : (Jet5 (PS W))ˣ) : Jet5 (PS W)) (-n).toNat) =
            pM fun j => if (-n).toNat ∣ j then expPS (-1) ^ (j / (-n).toNat) else 0 := by
          apply pE; intro j; rw [coeff_map, invOneSubPS, coeff_mk, coeff_mk, if_neg hm]
          split_ifs with hd
          . rw [map_pow]; congr 1; rw [hep, one_mul]; rfl
          . exact map_zero _
        rw [hc1, hinv]
      have hkc := congrArg (pK k) hmap
      rw [coeff_map, map_neg] at hkc; exact hkc

end LeafAgClean

open LeafAgClean in
theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1.H3]
  have hS1 : (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else ∑ d ∈ n.divisors, (d : ℚ) ^ 1) = sigmaPS 1 := by
    ext n; simp [sigmaPS, sigmaNat]
  have heu : Ring.inverse (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)) = eulerProd := by
    have hP : (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)) = partGF := by
      ext n; simp [partGF_coeff]
    rw [hP]
    have hPu : IsUnit partGF :=
      isUnit_iff_exists_inv.2 ⟨eulerProd, mul_comm eulerProd partGF ▸ eulerProd_mul_partGF⟩
    calc Ring.inverse partGF
        = Ring.inverse partGF * (partGF * eulerProd) := by rw [mul_comm partGF eulerProd, eulerProd_mul_partGF, mul_one]
      _ = (Ring.inverse partGF * partGF) * eulerProd := by ring
      _ = eulerProd := by rw [Ring.inverse_mul_cancel _ hPu, one_mul]
  have hqp : ∀ a : PowerSeries ℚ,
      (PowerSeries.mk fun n => PowerSeries.coeff n (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C a * PowerSeries.X ^ (j + 1)))) =
      qpochPS a := fun a => by
    ext n; rw [PowerSeries.coeff_mk, ← qpochPSFin_coeff_eq_qpochPS a (M := n + 1) (Nat.lt_succ_self n)]; rfl
  have hDq_eq : ∀ f : PowerSeries (PowerSeries ℚ), (PowerSeries.mk fun n => (n : PowerSeries ℚ) * PowerSeries.coeff n f) = deltaPS f := fun _ => rfl
  have hDu_eq : ∀ f : PowerSeries (PowerSeries ℚ), (PowerSeries.mk fun n => PowerSeries.mk fun k =>
      ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) (PowerSeries.coeff n f)) = derivU f := fun f => by
    apply PowerSeries.ext; intro n; apply PowerSeries.ext; intro k; simp [derivU, dPS, PowerSeries.coeff_derivative]; ring
  have hexp : ∀ c : ℚ, (PowerSeries.mk fun k => c ^ k / (k.factorial : ℚ)) = expPS c := fun _ => rfl
  simp_rw [hexp]
  rw [hS1, heu, hqp, hqp, ← agH0_eq_direct, hDq_eq, hDu_eq, hDu_eq]
  have hcl := ag_hclean
  have h18 : ∀ X : PowerSeries (PowerSeries ℚ), (3 : ℚ) • (embedQ ((1 / 24 : ℚ) • E2) * X) =
      (1 / 8 : ℚ) • (embedQ E2 * X) := fun X => by
    rw [embedQ_smul, smul_mul_assoc, smul_smul]; norm_num
  rw [h18, h18] at hcl
  have hm := congrArg (qpochU ^ 3 * ·) hcl
  have hrhs : qpochU ^ 3 * (embedQ (eulerProd ^ 3) * C_u ^ 3) =
      embedQ (eulerProd ^ 6) := by
    calc qpochU ^ 3 * (embedQ (eulerProd ^ 3) * C_u ^ 3)
        = embedQ (eulerProd ^ 3) * (qpochU * C_u) ^ 3 := by ring
      _ = embedQ (eulerProd ^ 3) * embedQ eulerProd ^ 3 := by rw [qpochU_mul_C_u]
      _ = embedQ (eulerProd ^ 6) := by rw [← embedQ_pow, ← embedQ_mul]; congr 1; ring
  rw [hrhs] at hm; exact hm
