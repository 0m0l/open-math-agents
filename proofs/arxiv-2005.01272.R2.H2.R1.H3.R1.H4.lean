import OMAReductions.R_arxiv_2005_01272_R2_H2_R1_H3_R1

namespace LeafSSEval
open OMA.S_arxiv_2005_01272
private abbrev PS := PowerSeries
private abbrev LP := LaurentPolynomial
open Finset (range Icc sum_congr mem_range mem_Icc mem_filter mem_univ mem_singleton mem_insert sum_bij sum_eq_zero sum_subset sum_add_distrib sum_sub_distrib mul_sum sum_mul prod_congr prod_range_succ prod_empty sum_range_succ sum_range_zero sum_range_one sum_insert sum_singleton sum_empty prod_singleton range_one Icc_subset_Icc mem_image sum_comm mem_union_right mem_product sum_image mem_union_left univ sum_eq_single mem_coe range_zero sum_pair sum_neg_distrib mem_sdiff prod_range_one)
open PowerSeries (X coeff_mk coeff_mul coeff_one coeff_C coeff_C_mul coeff_X_pow coeff_X_pow_mul' constantCoeff coeff_zero_eq_constantCoeff coeff_map)
open Int (cast_add cast_mul cast_sub cast_neg cast_one cast_zero cast_natCast cast_ofNat natCast_nonneg even_or_odd ediv_nonneg mul_ediv_cancel_left)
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
    classical exact if m = 0 /\ 0 ≤ n then PowerSeries.coeff n.toNat f else 0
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
    (embedPS f).coeff m n = if m = 0 /\ 0 ≤ n then PowerSeries.coeff n.toNat f else 0 := rfl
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
    simp only [embedPS_coeff, natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
      coeff_mul]
    let S : Finset (ℤ × ℤ) := (range (n + 1)).image (fun k : ℕ => ((0 : ℤ), (k : ℤ)))
    rw [mul_coeff_eq_sum (embedPS f) (embedPS g) 0 (n : ℤ) S]
    . rw [sum_image (by intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Int.ofNat.inj h.2)]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n]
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
    evalZCoeff a s (embedPS f) (n : ℤ) = PowerSeries.coeff n f := by
  classical
  rw [evalZCoeff_eq_sum a s (embedPS f) (n : ℤ) {0}]
  . simp
  . intro m hm
    rw [mem_singleton]
    by_contra hne
    exact hm (by simp [hne])
noncomputable def evalZPS [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) : PS K :=
  PowerSeries.mk fun n => evalZCoeff a s f (n : ℤ)
@[simp] lemma evalZPS_coeff [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℕ) :
    PowerSeries.coeff n (evalZPS a s f) = evalZCoeff a s f (n : ℤ) :=
  coeff_mk n _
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
            PowerSeries.coeff i (evalZPS a s f) * PowerSeries.coeff j (evalZPS a s g)) n]
          have hslice : ∀ (h : ThetaSeries K) (k : ℕ), k ≤ n ->
              PowerSeries.coeff k (evalZPS a s h) =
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
            have hk0_eq : (k0 : ℤ) = p.2 + s * p.1 := Int.toNat_of_nonneg hp0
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
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n]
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
  PowerSeries.mk fun n => PowerSeries.coeff n (∏ k ∈ range (n + 1), f k)
lemma infProdPS_coeff_eq {f : ℕ -> PS K}
    (hf : ∀ k n, n < k -> PowerSeries.coeff n (f k - 1) = 0) {n N : ℕ} (hN : n < N) :
    PowerSeries.coeff n (infProdPS f) = PowerSeries.coeff n (∏ k ∈ range N, f k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hN)
  rw [infProdPS, coeff_mk]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∀ g : PS K,
        PowerSeries.coeff n (g * f (n + 1 + d)) = PowerSeries.coeff n g := by
      intro g
      have hsub : g * f (n + 1 + d) - g = g * (f (n + 1 + d) - 1) := by ring
      have h0 : PowerSeries.coeff n (g * (f (n + 1 + d) - 1)) = 0 := by
        rw [ps_coeff_mul]
        refine sum_eq_zero fun k hk => ?_
        have hkn : n - k < n + 1 + d := by omega
        rw [hf (n + 1 + d) (n - k) hkn, mul_zero]
      have h1 : PowerSeries.coeff n (g * f (n + 1 + d)) - PowerSeries.coeff n g = 0 := by
        rw [<- map_sub, hsub, h0]
      exact sub_eq_zero.1 h1
    have hadd : n.succ + (d + 1) = (n + 1 + d) + 1 := by omega
    have hadd2 : n.succ + d = n + 1 + d := by omega
    calc PowerSeries.coeff n (∏ k ∈ range (n + 1), f k)
        = PowerSeries.coeff n (∏ k ∈ range (n.succ + d), f k) := ih (by omega)
      _ = PowerSeries.coeff n (∏ k ∈ range (n + 1 + d), f k) := by rw [hadd2]
      _ = PowerSeries.coeff n ((∏ k ∈ range (n + 1 + d), f k) * f (n + 1 + d)) := (hstep _).symm
      _ = PowerSeries.coeff n (∏ k ∈ range (n.succ + (d + 1)), f k) := by
          rw [hadd, prod_range_succ]
lemma infProdPS_mul {f g : ℕ -> PS K}
    (hf : ∀ k n, n < k -> PowerSeries.coeff n (f k - 1) = 0)
    (hg : ∀ k n, n < k -> PowerSeries.coeff n (g k - 1) = 0) :
    infProdPS f * infProdPS g = infProdPS (fun k => f k * g k) := by
  have hfg : ∀ k n, n < k -> PowerSeries.coeff n (f k * g k - 1) = 0 := by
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
    PowerSeries.coeff n ((if k = 0 then (1 : PS K) else 1 - X ^ k) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  have hsub : (1 : PS K) - X ^ k - 1 = -(X ^ k) := by ring
  rw [hsub, map_neg, coeff_X_pow, if_neg (ne_of_lt h), neg_zero]
lemma eulerProd_constantCoeff : constantCoeff (eulerProd (K := K)) = 1 := by
  rw [<- coeff_zero_eq_constantCoeff, eulerProd,
    infProdPS_coeff_eq (eulerProd_cond (K := K)) (Nat.zero_lt_one)]
  simp
noncomputable def psPow (k : ℕ) (f : PS K) : PS K :=
  PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) f else 0
lemma psPow_coeff (k : ℕ) (f : PS K) (n : ℕ) :
    PowerSeries.coeff n (psPow k f) = if k ∣ n then PowerSeries.coeff (n / k) f else 0 :=
  coeff_mk n _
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
  have h0 : PowerSeries.coeff 0 u = 1 := by simpa [coeff_zero_eq_constantCoeff] using hu0
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n u = if n = 0 then 1 else 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n = 0
      . subst hn; simpa using h0
      . rw [if_neg hn]
        have heq := congrArg (PowerSeries.coeff n) hsq
        rw [ps_coeff_mul, ps_coeff_mul] at heq
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hLHS : ∑ k ∈ range (m.succ + 1),
            PowerSeries.coeff k u * PowerSeries.coeff (m.succ - k) u =
            2 * PowerSeries.coeff m.succ u := by
          rw [sum_range_succ, Finset.sum_range_succ']
          have hmid : ∑ k ∈ range m,
              PowerSeries.coeff (k + 1) u * PowerSeries.coeff (m.succ - (k + 1)) u = 0 := by
            refine sum_eq_zero fun k hk => ?_
            rw [ih (k + 1) (Nat.succ_lt_succ (mem_range.1 hk)), if_neg (Nat.succ_ne_zero k), zero_mul]
          rw [hmid, zero_add, Nat.sub_zero, Nat.sub_self, h0]; ring
        have hRHS : ∑ k ∈ range (m.succ + 1),
            PowerSeries.coeff k (psPow 2 u) * PowerSeries.coeff (m.succ - k) (psPow 2 u) = 0 := by
          refine sum_eq_zero fun k hk => ?_
          have hkle : k ≤ m.succ := Nat.lt_succ_iff.1 (mem_range.1 hk)
          have hpos : 0 < k \/ 0 < m.succ - k := by omega
          rcases hpos with h1 | h2
          . have : PowerSeries.coeff k (psPow 2 u) = 0 := by
              rw [psPow_coeff]
              split_ifs with hd
              . have hlt : k / 2 < m.succ := by omega
                have hne : k / 2 ≠ 0 := by rcases hd with ⟨t, ht⟩; omega
                rw [ih (k / 2) hlt, if_neg hne]
              . rfl
            rw [this, zero_mul]
          . have : PowerSeries.coeff (m.succ - k) (psPow 2 u) = 0 := by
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
  PowerSeries.mk fun n =>
    ∑ v ∈ Icc (-(n : ℤ)) (n : ℤ),
      if (n : ℤ) = v * v then (if Even v then (1 : K) else -1) else 0
lemma theta4_coeff (n : ℕ) :
    PowerSeries.coeff n (theta4 (K := K)) =
      ∑ v ∈ Icc (-(n : ℤ)) (n : ℤ),
        if (n : ℤ) = v * v then (if Even v then (1 : K) else -1) else 0 :=
  coeff_mk n _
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
            PowerSeries.coeff (n - 2 * (u * (u - 1) / 2)).toNat (theta4 (K := K))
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
      have hd_eq : (d : ℤ) = n - 2 * (u * (u - 1) / 2) := Int.toNat_of_nonneg hnn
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
    (embedPS a * jTheta).coeff 0 n = if 0 ≤ n then PowerSeries.coeff n.toNat a else 0 := by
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
    let a : PS K := PowerSeries.mk fun n => (JProd (1 : Kˣ)).coeff 0 (n : ℤ)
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
    PowerSeries.coeff n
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
        PowerSeries.coeff n ((if k = 0 then (1 : PS K) else if Even k then 1 - X ^ k else 1) - 1) = 0 := by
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
    have hmul : PowerSeries.coeff n (psPow 2 (∏ j ∈ range (n + 1),
        if j = 0 then (1 : PS K) else 1 - X ^ j)) =
        if 2 ∣ n then PowerSeries.coeff (n / 2) (eulerProd (K := K)) else 0 := by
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
  let a : PS ℤ := PowerSeries.mk fun n => (JProd (1 : ℤˣ)).coeff 0 (n : ℤ)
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
            if 2 ∣ n then PowerSeries.coeff (n / 2) a else 0 := by
          rw [embedPS_coeff, if_pos ⟨rfl, natCast_nonneg n⟩, Int.toNat_natCast, psPow_coeff]
        rw [hrhs]
        have hiff : ((2 : ℕ) : ℤ) ∣ (n : ℤ) ↔ 2 ∣ n := Int.ofNat_dvd
        by_cases hd : 2 ∣ n
        . rcases hd with ⟨k, rfl⟩
          rw [if_pos ⟨dvd_zero _, hiff.2 ⟨k, rfl⟩⟩, if_pos ⟨k, rfl⟩,
            Nat.mul_div_cancel_left k (by norm_num), embedPS_coeff]
          have hdiv : (((2 * k : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) = (k : ℤ) := by
            push_cast; exact mul_ediv_cancel_left (k : ℤ) (by norm_num)
          rw [Int.zero_ediv, hdiv, if_pos ⟨rfl, natCast_nonneg k⟩, Int.toNat_natCast]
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
        PowerSeries.coeff n f := by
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
      . have hfin : ∀ N : ℕ, (PowerSeries.map φ) (∏ k ∈ range N,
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
lemma deltaZ_coeff (f : TS K) (m n : ℤ) :
    (deltaZ f).coeff m n = (m : K) * f.coeff m n := rfl
lemma deltaZ_add (f g : TS K) : deltaZ (f + g) = deltaZ f + deltaZ g := by
  apply eq_iff; intro m n; simp only [deltaZ_coeff, add_coeff]; ring
lemma deltaZ_sub (f g : TS K) : deltaZ (f - g) = deltaZ f - deltaZ g := by
  apply eq_iff; intro m n; simp only [deltaZ_coeff, sub_coeff]; ring
lemma deltaZ_neg (f : TS K) : deltaZ (-f) = -deltaZ f := by
  apply eq_iff; intro m n; simp only [deltaZ_coeff, neg_coeff]; ring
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
lemma deltaZ_shiftZ (k : ℤ) (f : TS K) :
    deltaZ (shiftZ k f) = shiftZ k (deltaZ f) := by
  apply eq_iff; intro m n; rfl
lemma deltaZ_embedPS (a : PS K) : deltaZ (embedPS a) = 0 := by
  classical
  apply eq_iff; intro m n
  simp only [deltaZ_coeff, embedPS_coeff]
  change (m : K) * (if m = 0 /\ 0 ≤ n then PowerSeries.coeff n.toNat a else 0) = 0
  split_ifs with h
  . simp [h.1]
  . simp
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
open ThetaSeries
noncomputable def laurentT : (LP ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [<- LaurentPolynomial.T_add]; simp
  inv_val := by rw [<- LaurentPolynomial.T_add]; simp
variable {R S : Type*} [CommRing R] [CommRing S]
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
variable {K : Type*} [CommRing K]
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

variable {K : Type*} [CommRing K]
noncomputable def qpochPS (a : K) : PS K :=
  infProdPS (fun k => if k = 0 then 1 else 1 - PowerSeries.C a * X ^ k)
lemma qpochPS_cond (a : K) (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n ((if k = 0 then (1 : PS K) else 1 - PowerSeries.C a * X ^ k) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  have hsub : (1 : PS K) - PowerSeries.C a * X ^ k - 1 = -(PowerSeries.C a * X ^ k) := by ring
  rw [hsub, map_neg, coeff_C_mul, coeff_X_pow, if_neg (ne_of_lt h), mul_zero, neg_zero]
lemma qpochPS_one : qpochPS (1 : K) = eulerProd (K := K) := by
  unfold qpochPS eulerProd; congr 1; funext k; split_ifs <;> simp
noncomputable def qpochPSFin (a : K) (m : ℕ) : PS K :=
  ∏ j ∈ range m, (1 - PowerSeries.C a * X ^ (j + 1))
lemma qpochPSFin_succ (a : K) (m : ℕ) :
    qpochPSFin a (m + 1) = qpochPSFin a m * (1 - PowerSeries.C a * X ^ (m + 1)) :=
  prod_range_succ _ m
lemma qpochPSFin_coeff_eq_qpochPS (a : K) {n M : ℕ} (hM : n < M) :
    PowerSeries.coeff n (qpochPSFin a M) = PowerSeries.coeff n (qpochPS a) := by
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

section LocalK
variable {K : Type*} [CommRing K]

lemma evalZCoeff_neg (a : Kˣ) (k : ℤ) (f : TS K) (n : ℤ) :
    evalZCoeff a k (-f) n = -evalZCoeff a k f n := by
  have h := evalZCoeff_add a k f (-f) n
  rw [add_neg_cancel] at h
  have hz : evalZCoeff a k (0 : TS K) n = 0 := by
    classical rw [evalZCoeff_eq_sum a k 0 n ∅]
    . simp
    . intro m hm; exact absurd rfl hm
  rw [hz] at h; exact eq_neg_of_add_eq_zero_right h.symm

noncomputable def invOneSubPS (a : K) (m : ℕ) : PS K :=
  PowerSeries.mk fun n => if m = 0 then 0 else if m ∣ n then a ^ (n / m) else 0
lemma one_sub_mul_invOneSubPS (a : K) {m : ℕ} (hm : 0 < m) :
    (1 - PowerSeries.C a * X ^ m) * invOneSubPS a m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, PowerSeries.coeff_X_pow_mul',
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

end LocalK

lemma invOneSubPS_coeff {K : Type*} [CommRing K] (a : K) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    PowerSeries.coeff n (invOneSubPS a m) = if m ∣ n then a ^ (n / m) else 0 := by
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

private lemma two_mul_tri_div_e (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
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
private lemma two_mul_pent_div_e (x : ℤ) : 2 * (x * (3 * x + 1) / 2) = x * (3 * x + 1) := by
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
private noncomputable def powQ3 {K : Type*} [CommRing K] (f : TS K) : TS K :=
  powQ 3 (by decide : 0 < 3) f
private lemma powQ3_coeff {K : Type*} [CommRing K] (f : TS K) (m n : ℤ) :
    (powQ3 f).coeff m n = if (3 : ℤ) ∣ n then f.coeff m (n / 3) else 0 := by
  unfold powQ3; simpa using powQ_coeff 3 (by decide : 0 < 3) f m n
private lemma powQ3_mul {K : Type*} [CommRing K] (f g : TS K) :
    powQ3 (f * g) = powQ3 f * powQ3 g :=
  powQ_mul 3 (by decide : 0 < 3) f g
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
private lemma evalZPS_powQ3_qpochZPos {K : Type*} [CommRing K] (r : ℤ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (n : ℕ) :
    ∀ m ≤ n, PowerSeries.coeff m (evalZPS (1 : Kˣ) r (powQ3 (qpochZPos (1 : K)))) =
      PowerSeries.coeff m (∏ j ∈ range (n + 1), (1 - X ^ (3 * j + r.toNat))) := by
  have hfin : ∀ M : ℕ, evalZPS (1 : Kˣ) r (powQ3 (qpochZPosFin (1 : K) M)) =
      ∏ j ∈ range M, (1 - X ^ (3 * j + r.toNat)) := fun M => by
    induction M with
    | zero =>
      rw [range_zero, prod_empty, qpochZPosFin, range_zero, prod_empty]
      ext k; rw [evalZPS_coeff, coeff_one]
      classical
      rw [evalZCoeff_eq_sum 1 r (powQ3 1) k {0}]
      . simp only [sum_singleton, mul_zero, sub_zero, powQ3_coeff, one_coeff, val_one, zpow_zero, mul_one, true_and]
        by_cases hk : k = 0
        . subst hk; simp
        . rw [if_neg hk]; split_ifs with hd h0
          . exfalso; rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at h0; omega
          . rfl
          . rfl
      . intro s hs; rw [powQ3_coeff] at hs; split_ifs at hs with hd
        . rw [one_coeff] at hs; split_ifs at hs with h
          . exact mem_singleton.2 h.1
          . exact absurd rfl hs
        . exact absurd rfl hs
    | succ M ih =>
      have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) (1 : K)) := by
        rw [qpochZPosFin, qpochZPosFin, prod_range_succ]
      rw [hstep, powQ3_mul, prod_range_succ]
      have hm1 : 0 ≤ (powQ3 (qpochZPosFin (1 : K) M)).minSlope r :=
        minSlope_ge_of_bound _ r 0 (le_refl 0) fun s k hne => by
          rw [powQ3_coeff] at hne; split_ifs at hne with hd
          . obtain ⟨hs0, _, htri⟩ := qpochZPosFin_support (1 : K) M hne
            have h2 := two_mul_tri_div_e s
            have hnn : 0 ≤ s * (s - 1) := by
              by_cases h0 : s = 0
              . simp [h0]
              . have : 1 ≤ s := by omega
                nlinarith
            rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at htri
            nlinarith
          . exact absurd rfl hne
      have hm2 : 0 ≤ (powQ3 (1 - monomial 1 (M : ℤ) (1 : K))).minSlope r :=
        minSlope_ge_of_bound _ r 0 (le_refl 0) fun s k hne => by
          rw [powQ3_coeff] at hne; split_ifs at hne with hd
          . rw [sub_coeff, one_coeff, monomial_coeff] at hne
            rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at hne
            by_cases h1 : s = 0 /\ c = 0
            . nlinarith
            . by_cases h2 : s = 1 /\ c = (M : ℤ)
              . nlinarith
              . rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
          . exact absurd rfl hne
      rw [evalZPS_mul 1 r hm1 hm2, ih]; congr 1
      ext k; rw [evalZPS_coeff, map_sub, coeff_one, coeff_X_pow]
      classical
      rw [evalZCoeff_eq_sum 1 r (powQ3 (1 - monomial 1 (M : ℤ) (1 : K))) k {0, 1}]
      . simp only [sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), sum_singleton,
          mul_zero, mul_one, sub_zero, powQ3_coeff, sub_coeff, one_coeff, monomial_coeff, val_one, zpow_zero, zpow_one]
        have hiff : (3 : ℤ) ∣ (k : ℤ) - r /\ ((k : ℤ) - r) / 3 = (M : ℤ) ↔ k = 3 * M + r.toNat := by
          constructor
          . rintro ⟨⟨c, hc⟩, heq⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at heq; omega
          . intro hk; refine ⟨⟨M, by omega⟩, by omega⟩
        have h0 : (if (3 : ℤ) ∣ (k : ℤ) then (if True /\ (k : ℤ) / 3 = 0 then (1 : K) else 0) -
            (if (0 : ℤ) = 1 /\ (k : ℤ) / 3 = (M : ℤ) then 1 else 0) else 0) = if k = 0 then 1 else 0 := by
          by_cases hk0 : k = 0
          . subst hk0; simp
          . rw [if_neg hk0]; split_ifs with hd h1 h2
            . exfalso; rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at h1; omega
            . exfalso; rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at h1; omega
            . exfalso; omega
            . exact sub_self _
            . rfl
        have h1 : (if (3 : ℤ) ∣ (k : ℤ) - r then (if (1 : ℤ) = 0 /\ ((k : ℤ) - r) / 3 = 0 then (1 : K) else 0) -
            (if True /\ ((k : ℤ) - r) / 3 = (M : ℤ) then 1 else 0) else 0) =
            -(if k = 3 * M + r.toNat then (1 : K) else 0) := by
          by_cases hk : k = 3 * M + r.toNat
          . rw [if_pos hk, if_pos (hiff.2 hk).1, if_neg (by omega), if_pos ⟨trivial, (hiff.2 hk).2⟩, zero_sub]
          . rw [if_neg hk, neg_zero]
            by_cases hd : (3 : ℤ) ∣ (k : ℤ) - r
            . rw [if_pos hd, if_neg (by omega), if_neg (fun h => hk (hiff.1 ⟨hd, h.2⟩)), sub_self]
            . rw [if_neg hd]
        rw [h0, h1]; ring
      . intro s hs; rw [powQ3_coeff] at hs; split_ifs at hs with hd
        . rw [sub_coeff, one_coeff, monomial_coeff] at hs
          by_cases h1 : s = 0 /\ ((k : ℤ) - r * s) / 3 = 0
          . rw [h1.1]; exact Finset.mem_insert_self _ _
          . by_cases h2 : s = 1 /\ ((k : ℤ) - r * s) / 3 = (M : ℤ)
            . rw [h2.1]; exact Finset.mem_insert_of_mem (mem_singleton.2 rfl)
            . rw [if_neg h1, if_neg h2, sub_self] at hs; exact absurd rfl hs
        . exact absurd rfl hs
  intro m hm
  rw [<- hfin (n + 1), evalZPS_coeff, evalZPS_coeff]
  classical
  let S := Icc (0 : ℤ) (m : ℤ)
  rw [evalZCoeff_eq_sum 1 r (powQ3 (qpochZPos 1)) m S, evalZCoeff_eq_sum 1 r (powQ3 (qpochZPosFin 1 (n + 1))) m S]
  . refine sum_congr rfl fun s hs => ?_
    have hs' := mem_Icc.1 hs
    rw [powQ3_coeff, powQ3_coeff]; split_ifs with hd
    . have hle : ((m : ℤ) - r * s) / 3 ≤ (m : ℤ) := by rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)]; nlinarith
      rw [qpochZPos_coeff_eq (1 : K) (N := n + 1) (by omega)]
    . rfl
  . intro s hs; rw [powQ3_coeff] at hs; split_ifs at hs with hd
    . obtain ⟨h1, _, htri⟩ := qpochZPosFin_support (1 : K) (n + 1) hs
      have h2 := two_mul_tri_div_e s
      have hnn : 0 ≤ s * (s - 1) := by
        by_cases h0 : s = 0
        . simp [h0]
        . have : 1 ≤ s := by omega
          nlinarith
      rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at htri
      exact mem_Icc.2 ⟨h1, by nlinarith⟩
    . exact absurd rfl hs
  . intro s hs; rw [powQ3_coeff] at hs; split_ifs at hs with hd
    . obtain ⟨h1, htri⟩ := qpochZPos_support (1 : K) hs
      have h2 := two_mul_tri_div_e s
      have hnn : 0 ≤ s * (s - 1) := by
        by_cases h0 : s = 0
        . simp [h0]
        . have : 1 ≤ s := by omega
          nlinarith
      rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at htri
      exact mem_Icc.2 ⟨h1, by nlinarith⟩
    . exact absurd rfl hs
theorem theta3_one_zero_eq_eulerProd {K : Type*} [CommRing K] :
    theta3 (1 : Kˣ) 0 = embedPS (eulerProd (K := K)) := by
  have hjtp : jTheta (K := K) = embedPS eulerProd * JProd (1 : Kˣ) := by
    have h := jacobi_triple_product (1 : Kˣ) (K := K)
    have h1 : scaleZ (1 : Kˣ) (jTheta (K := K)) = jTheta := by
      apply eq_iff; intro m k; rw [scaleZ_coeff]; simp
    rw [h1] at h; exact h.symm
  have hpow := congrArg (evalZPS (1 : Kˣ) 1 ∘ powQ3) hjtp
  dsimp only [Function.comp_apply] at hpow
  have hLHS : ∀ n : ℕ, PowerSeries.coeff n (evalZPS (1 : Kˣ) 1 (powQ3 (jTheta (K := K)))) =
      (theta3 (1 : Kˣ) 0).coeff 0 (n : ℤ) := fun n => by
    classical
    rw [evalZPS_coeff]
    let B : ℤ := (n : ℤ) + 2
    rw [evalZCoeff_eq_sum 1 1 (powQ3 jTheta) (n : ℤ) (Icc (-B) B)]
    . rw [theta3, theta3Z_coeff_eq_sum 0 1 0 0 (n : ℤ) B (by dsimp [B]; rw [abs_zero, abs_of_nonneg (natCast_nonneg n)]; omega)]
      simp only [val_one, one_zpow, mul_one, zero_mul, add_zero]
      refine sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
      . intro m hm; have := mem_Icc.1 hm; exact mem_Icc.2 ⟨by omega, by omega⟩
      . intro _ _ _ _ h; omega
      . intro r hr; have := mem_Icc.1 hr; exact ⟨-r, mem_Icc.2 ⟨by omega, by omega⟩, neg_neg r⟩
      . intro m _
        rw [powQ3_coeff]
        simp only [one_mul, true_and]
        have htri : (n : ℤ) - m = 3 * (m * (m - 1) / 2) ↔ (n : ℤ) = (-m) * (3 * (-m) + 1) / 2 := by
          have h1 := two_mul_tri_div_e m
          have h2 := two_mul_pent_div_e (-m)
          have hpol : (-m) * (3 * (-m) + 1) = 3 * (m * (m - 1)) + 2 * m := by ring
          omega
        by_cases hd : (3 : ℤ) ∣ ((n : ℤ) - m)
        . rw [if_pos hd]; change (if ((n : ℤ) - m) / 3 = m * (m - 1) / 2 then _ else 0) = _
          have hiff : ((n : ℤ) - m) / 3 = m * (m - 1) / 2 ↔ (n : ℤ) = (-m) * (3 * (-m) + 1) / 2 := by
            rw [<- htri]; rcases hd with ⟨c, hc⟩
            rw [hc, mul_ediv_cancel_left _ (by decide)]; omega
          by_cases h1 : ((n : ℤ) - m) / 3 = m * (m - 1) / 2
          . rw [if_pos h1, if_pos (hiff.1 h1)]; simp [even_neg]
          . rw [if_neg h1, if_neg (fun h2 => h1 (hiff.2 h2))]
        . rw [if_neg hd, if_neg]
          intro h2; exact hd (by rw [htri.2 h2]; exact dvd_mul_right _ _)
    . intro m hm
      rw [one_mul, powQ3_coeff] at hm
      split_ifs at hm with hd
      . change (if ((n : ℤ) - m) / 3 = m * (m - 1) / 2 then (if Even m then (1 : K) else -1) else 0) ≠ 0 at hm
        by_cases heq : ((n : ℤ) - m) / 3 = m * (m - 1) / 2
        . rcases hd with ⟨c, hc⟩
          rw [hc, mul_ediv_cancel_left _ (by decide)] at heq
          have h2 := two_mul_tri_div_e m
          have hnm : 2 * (n : ℤ) = 3 * m ^ 2 - m := by linarith
          exact mem_Icc.2 ⟨by dsimp [B]; nlinarith, by dsimp [B]; nlinarith⟩
        . rw [if_neg heq] at hm; exact absurd rfl hm
      . exact absurd rfl hm
  have hRHS : evalZPS (1 : Kˣ) 1 (powQ3 (embedPS eulerProd * JProd (1 : Kˣ))) = eulerProd := by
    have hp_mul : ∀ f g : TS K, powQ3 (f * g) = powQ3 f * powQ3 g := fun f g =>
      powQ3_mul f g
    rw [hp_mul, JProd, hp_mul]
    have hms1 : 0 ≤ (powQ3 (embedPS (eulerProd (K := K)))).minSlope 1 :=
      minSlope_ge_of_bound _ 1 0 (le_refl 0) fun m k hne => by
        rw [powQ3_coeff] at hne; split_ifs at hne with hd
        . rw [embedPS_coeff] at hne; split_ifs at hne with h
          . rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at h; rw [h.1]; linarith [h.2]
          . exact absurd rfl hne
        . exact absurd rfl hne
    have hms2 : 0 ≤ (powQ3 (qpochZPos (1 : K))).minSlope 1 :=
      minSlope_ge_of_bound _ 1 0 (le_refl 0) fun m k hne => by
        rw [powQ3_coeff] at hne; split_ifs at hne with hd
        . obtain ⟨hm0, hge⟩ := qpochZPos_support (1 : K) hne
          have h2 := two_mul_tri_div_e m
          have hnn : 0 ≤ m * (m - 1) := by
            by_cases h0 : m = 0
            . simp [h0]
            . have : 1 ≤ m := by omega
              nlinarith
          rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at hge; nlinarith
        . exact absurd rfl hne
    have hms3 : 0 ≤ (powQ3 (qpochZNeg (1 : K))).minSlope 1 :=
      minSlope_ge_of_bound _ 1 0 (le_refl 0) fun m k hne => by
        rw [powQ3_coeff] at hne; split_ifs at hne with hd
        . obtain ⟨hm0, hge⟩ := qpochZNeg_support (1 : K) hne
          have h2 := two_mul_tri_plus_div (-m)
          have hnn : 2 * (-m) ≤ (-m) * (-m + 1) := by
            by_cases h0 : m = 0
            . simp [h0]
            . have : 1 ≤ -m := by omega
              nlinarith
          rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at hge; nlinarith
        . exact absurd rfl hne
    have hms23 : 0 ≤ (powQ3 (qpochZPos (1 : K)) * powQ3 (qpochZNeg (1 : K))).minSlope 1 :=
      minSlope_mul_nonneg 1 hms2 hms3
    rw [val_one, inv_one, val_one, evalZPS_mul 1 1 hms1 hms23, evalZPS_mul 1 1 hms2 hms3]
    have hneg_eq : evalZPS (1 : Kˣ) 1 (powQ3 (qpochZNeg (1 : K))) = evalZPS (1 : Kˣ) 2 (powQ3 (qpochZPos (1 : K))) := by
      ext k; rw [evalZPS_coeff, evalZPS_coeff]
      let S1 := Icc (-(k : ℤ)) 0
      let S2 := Icc (0 : ℤ) (k : ℤ)
      rw [evalZCoeff_eq_sum 1 1 _ (k : ℤ) S1, evalZCoeff_eq_sum 1 2 _ (k : ℤ) S2]
      . refine sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
        . intro m hm; have := mem_Icc.1 hm; exact mem_Icc.2 ⟨by omega, by omega⟩
        . intro _ _ _ _ h; omega
        . intro m hm; have := mem_Icc.1 hm; exact ⟨-m, mem_Icc.2 ⟨by omega, by omega⟩, neg_neg m⟩
        . intro m _
          simp only [one_zpow, val_one, mul_one, powQ3_coeff, qpochZNeg, flipZ_coeff, shiftZ_coeff]
          have hiff : (3 : ℤ) ∣ (k : ℤ) - 1 * m ↔ (3 : ℤ) ∣ (k : ℤ) - 2 * -m := by
            constructor
            . rintro ⟨b, hb⟩; exact ⟨b + m, by linarith⟩
            . rintro ⟨b, hb⟩; exact ⟨b - m, by linarith⟩
          by_cases hd : (3 : ℤ) ∣ (k : ℤ) - 1 * m
          . rw [if_pos hd, if_pos (hiff.1 hd)]
            congr 1; rcases hd with ⟨b, hb⟩
            have hb' : (k : ℤ) - 2 * -m = (3 : ℤ) * (b + m) := by linarith
            rw [hb, hb', mul_ediv_cancel_left b (by decide), mul_ediv_cancel_left (b + m) (by decide)]
            ring
          . rw [if_neg hd, if_neg (fun h => hd (hiff.2 h))]
      . intro m hm; rw [powQ3_coeff] at hm; split_ifs at hm with hd
        . obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
          have h2 := two_mul_tri_div_e m
          have hnn : 0 ≤ m * (m - 1) := by
            by_cases h0 : m = 0
            . simp [h0]
            . have : 1 ≤ m := by omega
              nlinarith
          rcases hd with ⟨b, hb⟩; rw [hb, mul_ediv_cancel_left _ (by decide)] at h3
          exact mem_Icc.2 ⟨h1, by nlinarith⟩
        . exact absurd rfl hm
      . intro m hm; rw [powQ3_coeff] at hm; split_ifs at hm with hd
        . obtain ⟨h1, h3⟩ := qpochZNeg_support (1 : K) hm
          have h2 := two_mul_tri_plus_div (-m)
          have hnn : 2 * (-m) ≤ (-m) * (-m + 1) := by
            by_cases h0 : m = 0
            . simp [h0]
            . have : 1 ≤ -m := by omega
              nlinarith
          rcases hd with ⟨b, hb⟩; rw [hb, mul_ediv_cancel_left _ (by decide)] at h3
          exact mem_Icc.2 ⟨by nlinarith, h1⟩
        . exact absurd rfl hm
    rw [hneg_eq]
    ext n
    have hE3 : ∀ m ≤ n, PowerSeries.coeff m (evalZPS (1 : Kˣ) 1 (powQ3 (embedPS eulerProd))) =
        PowerSeries.coeff m (∏ j ∈ range (n + 1), (1 - X ^ (3 * (j + 1)))) := fun m hm => by
      have hf : evalZPS (1 : Kˣ) 1 (powQ3 (embedPS (eulerProd (K := K)))) =
          PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) eulerProd else 0 := by
        ext k; rw [evalZPS_coeff, coeff_mk]
        classical
        rw [evalZCoeff_eq_sum 1 1 (powQ3 (embedPS eulerProd)) k {0}]
        . simp only [sum_singleton, mul_zero, sub_zero, powQ3_coeff, embedPS_coeff, val_one, zpow_zero, mul_one, true_and]
          by_cases h3 : 3 ∣ k
          . have h3z : (3 : ℤ) ∣ (k : ℤ) := by rcases h3 with ⟨c, hc⟩; exact ⟨c, by omega⟩
            rw [if_pos h3z, if_pos (ediv_nonneg (natCast_nonneg k) (by decide)), if_pos h3]
            have : ((k : ℤ) / 3).toNat = k / 3 := by omega
            rw [this]
          . have h3z : ¬ (3 : ℤ) ∣ (k : ℤ) := fun ⟨c, hc⟩ => h3 ⟨c.toNat, by omega⟩
            rw [if_neg h3z, if_neg h3]
        . intro r hr; rw [powQ3_coeff] at hr; split_ifs at hr with hd
          . rw [embedPS_coeff] at hr; split_ifs at hr with h
            . exact mem_singleton.2 h.1
            . exact absurd rfl hr
          . exact absurd rfl hr
      rw [hf, coeff_mk]
      have hprod : ∏ j ∈ range (n + 1), (1 - (X : PS K) ^ (3 * (j + 1))) =
          PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) (qpochPSFin (1 : K) (n + 1)) else 0 := by
        have hind : ∀ M : ℕ, ∏ j ∈ range M, (1 - (X : PS K) ^ (3 * (j + 1))) =
            PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) (qpochPSFin (1 : K) M) else 0 := fun M => by
          induction M with
          | zero =>
            ext k; simp only [range_zero, prod_empty, qpochPSFin, coeff_mk, coeff_one]
            by_cases hk : k = 0
            . subst hk; simp
            . rw [if_neg hk]; by_cases h3 : 3 ∣ k
              . rw [if_pos h3, if_neg (by rcases h3 with ⟨c, hc⟩; omega)]
              . rw [if_neg h3]
          | succ M ih =>
            rw [prod_range_succ, ih, qpochPSFin_succ]
            ext k; rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mk,
              mul_comm _ (X ^ _), PowerSeries.coeff_X_pow_mul', coeff_mk]
            have hq : PowerSeries.coeff (k / 3) (qpochPSFin (1 : K) M * (1 - PowerSeries.C 1 * X ^ (M + 1))) =
                PowerSeries.coeff (k / 3) (qpochPSFin (1 : K) M) -
                if M + 1 ≤ k / 3 then PowerSeries.coeff (k / 3 - (M + 1)) (qpochPSFin (1 : K) M) else 0 := by
              rw [map_one, one_mul, mul_sub, mul_one, map_sub, mul_comm _ (X ^ _), PowerSeries.coeff_X_pow_mul']
            by_cases h3 : 3 ∣ k
            . rw [if_pos h3, if_pos h3, hq]
              by_cases hle : 3 * (M + 1) ≤ k
              . have h3' : 3 ∣ k - 3 * (M + 1) := by rcases h3 with ⟨c, hc⟩; exact ⟨c - (M + 1), by omega⟩
                rw [if_pos hle, if_pos h3', if_pos (by omega), show (k - 3 * (M + 1)) / 3 = k / 3 - (M + 1) by omega]
              . rw [if_neg hle, if_neg (by omega)]
            . rw [if_neg h3, if_neg h3]
              by_cases hle : 3 * (M + 1) ≤ k
              . have h3' : ¬ 3 ∣ k - 3 * (M + 1) := fun ⟨c, hc⟩ => h3 ⟨c + (M + 1), by omega⟩
                rw [if_pos hle, if_neg h3', sub_self]
              . rw [if_neg hle, sub_self]
        exact hind (n + 1)
      rw [hprod, coeff_mk]
      split_ifs with hd
      . rw [<- qpochPS_one, qpochPSFin_coeff_eq_qpochPS (1 : K) (by omega)]
      . rfl
    have hP1 := evalZPS_powQ3_qpochZPos (K := K) 1 (by decide) (by decide) n
    have hP2 := evalZPS_powQ3_qpochZPos (K := K) 2 (by decide) (by decide) n
    have hcomb : (∏ j ∈ range (n + 1), (1 - (X : PS K) ^ (3 * (j + 1)))) *
        ((∏ j ∈ range (n + 1), (1 - X ^ (3 * j + 1))) *
          (∏ j ∈ range (n + 1), (1 - X ^ (3 * j + 2)))) =
        qpochPSFin (1 : K) (3 * (n + 1)) := by
      rw [<- Finset.prod_mul_distrib, <- Finset.prod_mul_distrib]
      unfold qpochPSFin
      have htri : ∀ M : ℕ, ∏ j ∈ range M,
            ((1 - (X : PS K) ^ (3 * (j + 1))) *
              ((1 - X ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2)))) =
          ∏ j ∈ range (3 * M), (1 - PowerSeries.C (1 : K) * X ^ (j + 1)) := fun M => by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [prod_range_succ, ih, show 3 * (M + 1) = 3 * M + 3 by omega,
            prod_range_succ, prod_range_succ, prod_range_succ]
          simp only [map_one, one_mul, show 3 * M + 2 + 1 = 3 * (M + 1) by omega]; ring
      exact htri (n + 1)
    rw [ps_coeff_mul]
    have hstep1 : ∑ i ∈ range (n + 1),
        PowerSeries.coeff i (evalZPS (1 : Kˣ) 1 (powQ3 (embedPS eulerProd))) *
        PowerSeries.coeff (n - i) (evalZPS (1 : Kˣ) 1 (powQ3 (qpochZPos 1)) * evalZPS (1 : Kˣ) 2 (powQ3 (qpochZPos 1))) =
        PowerSeries.coeff n ((∏ j ∈ range (n + 1), (1 - X ^ (3 * (j + 1)))) *
          ((∏ j ∈ range (n + 1), (1 - X ^ (3 * j + 1))) *
            (∏ j ∈ range (n + 1), (1 - X ^ (3 * j + 2))))) := by
      rw [ps_coeff_mul]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := le_of_lt_succ (mem_range.1 hi)
      rw [hE3 i hi', ps_coeff_mul, ps_coeff_mul]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n - i := le_of_lt_succ (mem_range.1 hj)
      rw [hP1 j (by omega), hP2 (n - i - j) (by omega)]; rfl
    rw [hstep1, hcomb, <- qpochPS_one, qpochPSFin_coeff_eq_qpochPS (1 : K) (by omega)]
  rw [hRHS] at hpow
  apply eq_iff; intro m k
  by_cases hm : m = 0
  . subst hm
    by_cases hk : 0 ≤ k
    . have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      rw [embedPS_coeff, if_pos ⟨rfl, hk⟩, <- hk', <- hLHS k.toNat, hpow, Int.toNat_natCast]
    . push Not at hk
      rw [embedPS_coeff, if_neg (by omega)]
      rw [theta3, theta3Z_coeff_eq_sum 0 1 0 0 k (|k| + 2) (by simp only [abs_zero]; omega)]
      refine sum_eq_zero fun r _ => ?_
      rw [if_neg]; intro h
      have hnn : 0 ≤ r * (3 * r + 1) / 2 := by
        have : 0 ≤ r * (3 * r + 1) := by
          rcases le_or_gt 0 r with hr | hr
          . nlinarith
          . have : r ≤ -1 := by omega
            nlinarith
        exact ediv_nonneg this (by decide)
      omega
  . rw [embedPS_coeff, if_neg (by intro h; exact hm h.1)]
    rw [theta3, theta3Z_coeff_eq_sum 0 1 0 m k (|k| + 2) (by simp only [abs_zero]; omega)]
    refine sum_eq_zero fun r _ => by simp [hm]


lemma eu_pent_eq_eulerProd :
    (PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
    eulerProd (K := ℤ) := by
  have heul_pent : ∀ n : ℕ, PowerSeries.coeff n (eulerProd (K := ℤ)) =
      ∑ k ∈ Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if k * (3 * k + 1) / 2 = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0 := fun n => by
    have h1 := congrArg (fun f : TS ℤ => f.coeff 0 (n : ℤ)) (theta3_one_zero_eq_eulerProd (K := ℤ))
    rw [embedPS_coeff, if_pos ⟨rfl, natCast_nonneg n⟩, Int.toNat_natCast] at h1
    rw [<- h1]
    change (theta3Z 0 (1 : ℤˣ) 0).coeff 0 (n : ℤ) = _
    rw [theta3Z_coeff_eq_sum 0 (1 : ℤˣ) 0 0 (n : ℤ) ((n : ℤ) + 2) (by simp)]
    refine sum_congr rfl fun k _ => by simp [eq_comm]
  ext n; rw [coeff_mk, heul_pent n]
  have h2 : ∀ k : ℤ, 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := fun k => by
    rcases even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    . have : (t + t) * (3 * (t + t) + 1) = 2 * (t * (3 * (t + t) + 1)) := by ring
      rw [this, mul_ediv_cancel_left _ (by decide)]
    . have : (2 * t + 1) * (3 * (2 * t + 1) + 1) = 2 * ((2 * t + 1) * (3 * t + 2)) := by ring
      rw [this, mul_ediv_cancel_left _ (by decide)]
  have hsub : ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      (if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
    ∑ k ∈ Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
      (if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) := by
    refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun k _ hnot => ?_
    rw [if_neg]; intro hk
    apply hnot; refine mem_Icc.2 ?_
    have hsq : k * (3 * k - 1) = 3 * |k| * |k| - k := by
      have : 3 * k * k = 3 * |k| * |k| := by rw [mul_assoc, <- abs_mul_abs_self k, mul_assoc]
      linarith [show k * (3 * k - 1) = 3 * k * k - k by ring]
    have hle : |k| ≤ (n : ℤ) + 1 := by
      by_contra hgt; push Not at hgt; nlinarith [le_abs_self k, neg_abs_le k]
    have hab := abs_le.1 hle; exact ⟨by linarith, by linarith⟩
  rw [hsub]
  refine sum_bij (fun k _ => -k)
    (fun k hk => by simp only [mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h => by omega)
    (fun k hk => ⟨-k, by simp only [mem_Icc] at hk ⊢; omega, neg_neg k⟩) ?_
  intro k _
  have hiff : k * (3 * k - 1) = 2 * (n : ℤ) ↔ (-k) * (3 * (-k) + 1) / 2 = (n : ℤ) := by
    have hk := h2 (-k); have hp : (-k) * (3 * (-k) + 1) = k * (3 * k - 1) := by ring
    omega
  by_cases h : k * (3 * k - 1) = 2 * (n : ℤ)
  . rw [if_pos h, if_pos (hiff.1 h)]; simp [even_neg]
  . rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]


section Dissect5
variable {K : Type*} [CommRing K]
noncomputable def dissect5 (r : ℕ) (f : PS K) : PS K :=
  PowerSeries.mk fun n => PowerSeries.coeff (5 * n + r) f
@[simp] lemma dissect5_coeff (r : ℕ) (f : PS K) (n : ℕ) :
    PowerSeries.coeff n (dissect5 r f) = PowerSeries.coeff (5 * n + r) f :=
  coeff_mk n _
lemma psPow_sub {k : ℕ} (f g : PS K) :
    psPow k (f - g) = psPow k f - psPow k g := by
  ext n; simp only [psPow_coeff, map_sub]; split_ifs <;> simp
lemma psPow_X {k : ℕ} (hk : 0 < k) :
    psPow k (X (R := K)) = X ^ k := by
  ext n; rw [psPow_coeff, coeff_X_pow]
  split_ifs with h1 h2 h3
  . rw [h2, Nat.div_self hk, PowerSeries.coeff_X]; simp
  . have : n / k ≠ 1 := by
      rcases h1 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left _ hk]; intro hm; subst hm; exact h2 (mul_one k)
    rw [PowerSeries.coeff_X, if_neg this]
  . exact absurd (h3 ▸ dvd_refl k) h1
  . rfl
lemma psPow_pow {k : ℕ} (hk : 0 < k) (f : PS K) (m : ℕ) :
    psPow k (f ^ m) = psPow k f ^ m := by
  induction m with
  | zero => simp [psPow_one hk]
  | succ m ih => rw [pow_succ, pow_succ, psPow_mul hk, ih]
noncomputable def substQTheta (k : ℕ) (hk : 0 < k) (f : TS K) : TS K where
  coeff := fun m n => if (k : ℤ) ∣ n then f.coeff m (n / (k : ℤ)) else 0
  finite_below := fun r N => by
    have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
    let r' : ℤ := if r ≥ 0 then r / k else (r - k + 1) / k
    let q_lo : ℤ := r / (k : ℤ) - 1
    let q_hi : ℤ := r / (k : ℤ) + 1
    let M : ℤ := N / (k : ℤ) + 1
    let S1 := (f.finite_below q_lo M).toFinset.image (fun p => (p.1, (k : ℤ) * p.2))
    let S2 := (f.finite_below q_hi M).toFinset.image (fun p => (p.1, (k : ℤ) * p.2))
    refine (S1 ∪ S2).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hdvd : (k : ℤ) ∣ n := by
      by_contra hnd; exact hne (if_neg hnd)
    rw [if_pos hdvd] at hne
    rcases hdvd with ⟨d, rfl⟩
    rw [mul_ediv_cancel_left _ (ne_of_gt hkZ)] at hne
    have hdiv_lo : (k : ℤ) * q_lo ≤ r := by
      have h1 := Int.mul_ediv_add_emod r (k : ℤ)
      have h2 := Int.emod_nonneg r (ne_of_gt hkZ)
      have h3 : (k : ℤ) * q_lo = (k : ℤ) * (r / (k : ℤ)) - (k : ℤ) := by dsimp [q_lo]; ring
      linarith
    have hdiv_hi : r ≤ (k : ℤ) * q_hi := by
      have h1 := Int.mul_ediv_add_emod r (k : ℤ)
      have h2 := Int.emod_lt_of_pos r hkZ
      have h3 : (k : ℤ) * q_hi = (k : ℤ) * (r / (k : ℤ)) + (k : ℤ) := by dsimp [q_hi]; ring
      linarith
    have hN : N < (k : ℤ) * M := by
      have h1 := Int.mul_ediv_add_emod N (k : ℤ)
      have h2 := Int.emod_lt_of_pos N hkZ
      have h3 : (k : ℤ) * M = (k : ℤ) * (N / (k : ℤ)) + (k : ℤ) := by dsimp [M]; ring
      linarith
    simp only [mem_coe, Finset.mem_union, S1, S2, mem_image,
      mtf, Set.mem_ofPred_eq]
    by_cases hm : 0 ≤ m
    . left
      refine ⟨(m, d), ⟨?_, hne⟩, rfl⟩
      have hrm : (k : ℤ) * q_lo * m ≤ r * m := mul_le_mul_of_nonneg_right hdiv_lo hm
      have hkm : (k : ℤ) * (d + q_lo * m) < (k : ℤ) * M := by nlinarith
      exact le_of_lt (lt_of_mul_lt_mul_left hkm (le_of_lt hkZ))
    . right
      refine ⟨(m, d), ⟨?_, hne⟩, rfl⟩
      have hrm : (k : ℤ) * q_hi * m ≤ r * m := mul_le_mul_of_nonpos_right hdiv_hi (by omega)
      have hkm : (k : ℤ) * (d + q_hi * m) < (k : ℤ) * M := by nlinarith
      exact le_of_lt (lt_of_mul_lt_mul_left hkm (le_of_lt hkZ))
@[simp] lemma substQTheta_coeff (k : ℕ) (hk : 0 < k) (f : TS K) (m n : ℤ) :
    (substQTheta k hk f).coeff m n = if (k : ℤ) ∣ n then f.coeff m (n / (k : ℤ)) else 0 := rfl
lemma substQTheta_add (k : ℕ) (hk : 0 < k) (f g : TS K) :
    substQTheta k hk (f + g) = substQTheta k hk f + substQTheta k hk g := by
  apply eq_iff; intro m n; simp only [substQTheta_coeff, add_coeff]; split_ifs <;> simp
lemma substQTheta_sub (k : ℕ) (hk : 0 < k) (f g : TS K) :
    substQTheta k hk (f - g) = substQTheta k hk f - substQTheta k hk g := by
  apply eq_iff; intro m n; simp only [substQTheta_coeff, sub_coeff]; split_ifs <;> simp
lemma substQTheta_mul (k : ℕ) (hk : 0 < k) (f g : TS K) :
    substQTheta k hk (f * g) = substQTheta k hk f * substQTheta k hk g := by
  classical
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply eq_iff; intro m n
  rw [substQTheta_coeff]
  by_cases hkn : (k : ℤ) ∣ n
  . rw [if_pos hkn]
    rcases hkn with ⟨d, rfl⟩
    rw [mul_ediv_cancel_left _ (ne_of_gt hkZ)]
    have hf_supp := (mul_support_finite f g m d)
    have hsf_supp := (mul_support_finite (substQTheta k hk f) (substQTheta k hk g) m ((k : ℤ) * d))
    let P := hf_supp.toFinset ∪ (hsf_supp.toFinset.image fun p => (p.1, p.2 / (k : ℤ)))
    let Q := hsf_supp.toFinset ∪ (P.image fun p => (p.1, (k : ℤ) * p.2))
    change (mul f g).coeff m d = (mul (substQTheta k hk f) (substQTheta k hk g)).coeff m ((k : ℤ) * d)
    rw [mul_coeff_eq_sum f g m d P (fun p h1 h2 =>
      mem_union_left _ ((mtf _).2 ⟨h1, h2⟩))]
    rw [mul_coeff_eq_sum (substQTheta k hk f) (substQTheta k hk g) m ((k : ℤ) * d) Q (fun p h1 h2 =>
      mem_union_left _ ((mtf _).2 ⟨h1, h2⟩))]
    conv_rhs =>
      rw [<- Finset.sum_filter_of_ne (p := fun p : ℤ × ℤ => (k : ℤ) ∣ p.2) (by
        intro p _ hne
        by_contra hnd; apply hne
        rw [substQTheta_coeff, if_neg hnd, zero_mul])]
    refine (sum_bij (fun p _ => (p.1, p.2 / (k : ℤ))) ?_ ?_ ?_ ?_).symm
    . intro p hp
      simp only [mem_filter] at hp
      rcases hp.2 with ⟨b, hb⟩
      by_cases hmem : p ∈ hsf_supp.toFinset
      . exact mem_union_right _ (mem_image.2 ⟨p, hmem, rfl⟩)
      . simp only [Q, Finset.mem_union, mem_image] at hp
        rcases hp.1 with h1 | ⟨q, hq, hqp⟩
        . exact absurd h1 hmem
        . have hq2 : (p.1, p.2 / (k : ℤ)) = q := by
            rcases q with ⟨qa, qb⟩
            have h1 : qa = p.1 := congrArg Prod.fst hqp
            have h2 : (k : ℤ) * qb = p.2 := congrArg Prod.snd hqp
            rw [<- h1, <- h2, mul_ediv_cancel_left _ (ne_of_gt hkZ)]
          rw [hq2]; exact hq
    . intro p₁ hp₁ p₂ hp₂ heq
      simp only [mem_filter] at hp₁ hp₂
      rcases hp₁.2 with ⟨b₁, hb₁⟩; rcases hp₂.2 with ⟨b₂, hb₂⟩
      have h1 : p₁.1 = p₂.1 := congrArg Prod.fst (a₁ := (p₁.1, p₁.2 / (k : ℤ))) (a₂ := (p₂.1, p₂.2 / (k : ℤ))) heq
      have h2 : p₁.2 / (k : ℤ) = p₂.2 / (k : ℤ) := congrArg Prod.snd (a₁ := (p₁.1, p₁.2 / (k : ℤ))) (a₂ := (p₂.1, p₂.2 / (k : ℤ))) heq
      rw [hb₁, hb₂, mul_ediv_cancel_left _ (ne_of_gt hkZ),
        mul_ediv_cancel_left _ (ne_of_gt hkZ)] at h2
      exact Prod.ext h1 (by rw [hb₁, hb₂, h2])
    . intro q hq
      refine ⟨(q.1, (k : ℤ) * q.2), ?_, Prod.ext rfl (mul_ediv_cancel_left _ (ne_of_gt hkZ))⟩
      simp only [mem_filter]
      exact ⟨mem_union_right _ (mem_image.2 ⟨q, hq, rfl⟩), dvd_mul_right (k : ℤ) q.2⟩
    . intro p hp
      simp only [mem_filter] at hp
      rcases hp.2 with ⟨b, hb⟩
      rw [hb, substQTheta_coeff, substQTheta_coeff, if_pos (dvd_mul_right (k : ℤ) b)]
      have hd2 : (k : ℤ) ∣ (k : ℤ) * d - (k : ℤ) * b := ⟨d - b, by ring⟩
      rw [if_pos hd2, mul_ediv_cancel_left _ (ne_of_gt hkZ),
        show (k : ℤ) * d - (k : ℤ) * b = (k : ℤ) * (d - b) by ring,
        mul_ediv_cancel_left _ (ne_of_gt hkZ)]
  . rw [if_neg hkn]
    have hsf := mul_support_finite (substQTheta k hk f) (substQTheta k hk g) m n
    change (0 : K) = (mul (substQTheta k hk f) (substQTheta k hk g)).coeff m n
    rw [mul_coeff_eq_sum (substQTheta k hk f) (substQTheta k hk g) m n hsf.toFinset
      (fun p h1 h2 => (mtf _).2 ⟨h1, h2⟩)]
    refine (sum_eq_zero fun p _ => ?_).symm
    by_cases h1 : (k : ℤ) ∣ p.2
    . have h2 : ¬((k : ℤ) ∣ n - p.2) := by
        intro h2; apply hkn
        rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact ⟨a + b, by linarith⟩
      rw [substQTheta_coeff, substQTheta_coeff, if_neg h2, mul_zero]
    . rw [substQTheta_coeff, if_neg h1, zero_mul]
lemma substQTheta_monomial (k : ℕ) (hk : 0 < k) (a b : ℤ) (c : K) :
    substQTheta k hk (monomial a b c) = monomial a ((k : ℤ) * b) c := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply eq_iff; intro m n
  simp only [substQTheta_coeff]
  change (if (k : ℤ) ∣ n then if m = a /\ n / (k : ℤ) = b then c else 0 else 0) =
    if m = a /\ n = (k : ℤ) * b then c else 0
  by_cases h : m = a /\ n = (k : ℤ) * b
  . rcases h with ⟨rfl, rfl⟩
    rw [if_pos (dvd_mul_right (k : ℤ) b), mul_ediv_cancel_left _ (ne_of_gt hkZ), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
  . rw [if_neg h]
    split_ifs with hd h1
    . exfalso; apply h; refine ⟨h1.1, ?_⟩
      rcases hd with ⟨d, rfl⟩; rw [mul_ediv_cancel_left _ (ne_of_gt hkZ)] at h1; rw [h1.2]
    . rfl
    . rfl
lemma substQTheta_C (k : ℕ) (hk : 0 < k) (c : K) :
    substQTheta k hk (C c) = C c := by
  simpa [C] using substQTheta_monomial k hk 0 0 c
lemma substQTheta_one (k : ℕ) (hk : 0 < k) :
    substQTheta k hk (1 : TS K) = 1 := by
  change substQTheta k hk (C (1 : K)) = C (1 : K)
  exact substQTheta_C k hk (1 : K)
lemma substQTheta_flipZ (k : ℕ) (hk : 0 < k) (f : TS K) :
    substQTheta k hk (flipZ f) = flipZ (substQTheta k hk f) := by
  apply eq_iff; intro m n; simp only [substQTheta_coeff, flipZ_coeff]
lemma substQTheta_shiftZ (k : ℕ) (hk : 0 < k) (r : ℤ) (f : TS K) :
    substQTheta k hk (shiftZ r f) = shiftZ ((k : ℤ) * r) (substQTheta k hk f) := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply eq_iff; intro m n
  simp only [substQTheta_coeff, shiftZ_coeff]
  have hd_iff : (k : ℤ) ∣ n ↔ (k : ℤ) ∣ n - (k : ℤ) * r * m := by
    constructor <;> rintro ⟨d, hd⟩
    . exact ⟨d - r * m, by linarith⟩
    . exact ⟨d + r * m, by linarith⟩
  by_cases hkn : (k : ℤ) ∣ n
  . rw [if_pos hkn, if_pos (hd_iff.1 hkn)]
    rcases hkn with ⟨d, rfl⟩
    rw [mul_ediv_cancel_left _ (ne_of_gt hkZ),
      show (k : ℤ) * d - (k : ℤ) * r * m = (k : ℤ) * (d - r * m) by ring,
      mul_ediv_cancel_left _ (ne_of_gt hkZ)]
  . rw [if_neg hkn, if_neg (fun h => hkn (hd_iff.2 h))]
noncomputable def substQ5Hom : TS K →+* TS K where
  toFun := substQTheta 5 (by omega)
  map_one' := substQTheta_one 5 (by omega)
  map_mul' := substQTheta_mul 5 (by omega)
  map_zero' := by apply eq_iff; intro m n; simp [substQTheta_coeff]
  map_add' := substQTheta_add 5 (by omega)
end Dissect5
def Bounded5 (f : TS (LP ℤ)) : Prop :=
  ∀ r N : ℤ, {p : ℤ × ℤ × ℤ | 5 * p.2.1 + p.2.2 + r * p.1 ≤ N /\ (f.coeff p.1 p.2.1).coeff p.2.2 ≠ 0}.Finite
lemma Bounded5.mono {f : TS (LP ℤ)} (hf : Bounded5 f)
    {g : TS (LP ℤ)}
    (hsub : ∀ m k j, (g.coeff m k).coeff j ≠ 0 -> (f.coeff m k).coeff j ≠ 0) :
    Bounded5 g := fun r N => (hf r N).subset fun _ hp => ⟨hp.1, hsub _ _ _ hp.2⟩
lemma Bounded5.exists_min_bound {f : TS (LP ℤ)} (hf : Bounded5 f) (r : ℤ) :
    ∃ B : ℤ, ∀ m k j, (f.coeff m k).coeff j ≠ 0 -> B ≤ 5 * k + j + r * m := by
  classical
  let S := (hf r 0).toFinset
  by_cases hne : S.Nonempty
  . obtain ⟨p0, hp0, hmin⟩ := S.exists_min_image (fun p => 5 * p.2.1 + p.2.2 + r * p.1) hne
    refine ⟨min 0 (5 * p0.2.1 + p0.2.2 + r * p0.1), fun m k j hcoeff => ?_⟩
    by_cases h0 : 5 * k + j + r * m ≤ 0
    . have hmem : (m, k, j) ∈ S := (mtf _).2 ⟨h0, hcoeff⟩
      exact le_trans (min_le_right _ _) (hmin _ hmem)
    . exact le_trans (min_le_left _ _) (by omega)
  . refine ⟨0, fun m k j hcoeff => ?_⟩
    by_contra hlt
    have hmem : (m, k, j) ∈ S := (mtf _).2 ⟨by dsimp; omega, hcoeff⟩
    exact hne ⟨(m, k, j), hmem⟩
noncomputable def evalQ5 (f : TS (LP ℤ)) (hf : Bounded5 f) : TS ℤ where
  coeff := fun m n =>
    ∑ p ∈ (hf 0 n).toFinset.filter (fun p => p.1 = m /\ 5 * p.2.1 + p.2.2 = n),
      (f.coeff p.1 p.2.1).coeff p.2.2
  finite_below := fun r N => by
    classical
    refine ((hf r N).toFinset.image fun p => (p.1, 5 * p.2.1 + p.2.2)).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hex : ∃ p ∈ (hf 0 n).toFinset.filter (fun p => p.1 = m /\ 5 * p.2.1 + p.2.2 = n),
        (f.coeff p.1 p.2.1).coeff p.2.2 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
    rcases hex with ⟨⟨pm, pk, pj⟩, hmem, hpne⟩
    simp only [mem_filter] at hmem
    rcases hmem.2 with ⟨rfl, rfl⟩
    simp only [mem_coe, mem_image, mtf, Set.mem_ofPred_eq]
    exact ⟨(pm, pk, pj), ⟨hle, hpne⟩, rfl⟩
lemma evalQ5_coeff_eq_sum {f : TS (LP ℤ)} (hf : Bounded5 f)
    (m n : ℤ) (S : Finset (ℤ × ℤ))
    (hS : ∀ k j, 5 * k + j = n -> (f.coeff m k).coeff j ≠ 0 -> (k, j) ∈ S) :
    (evalQ5 f hf).coeff m n =
      ∑ kj ∈ S, if 5 * kj.1 + kj.2 = n then (f.coeff m kj.1).coeff kj.2 else 0 := by
  classical
  change ∑ p ∈ (hf 0 n).toFinset.filter (fun p => p.1 = m /\ 5 * p.2.1 + p.2.2 = n),
      (f.coeff p.1 p.2.1).coeff p.2.2 = _
  rw [<- Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun p _ _ => (p.2.1, p.2.2)) ?_ ?_ ?_ ?_
  . intro p hp hne
    simp only [mem_filter, mtf, Set.mem_ofPred_eq] at hp ⊢
    rcases hp.2 with ⟨rfl, rfl⟩
    exact ⟨hS p.2.1 p.2.2 rfl hne, rfl⟩
  . intro p1 hp1 _ p2 hp2 _ heq
    simp only [mem_filter] at hp1 hp2
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (Prod.ext heq.1 heq.2)
  . intro kj hkj hne
    simp only [mem_filter] at hkj
    refine ⟨(m, kj.1, kj.2), ?_, hne, rfl⟩
    simp only [mem_filter, mtf]
    exact ⟨⟨by change 5 * kj.1 + kj.2 + 0 * m ≤ n; linarith [hkj.2], hne⟩, trivial, hkj.2⟩
  . intro p hp _
    simp only [mem_filter] at hp
    simp [hp.2.1]
lemma laurentT_zpow_val (a : ℤ) :
    (((laurentT ^ a : (LP ℤ)ˣ) : LP ℤ)) =
      AddMonoidAlgebra.single a (1 : ℤ) := by
  have : (laurentT : (LP ℤ)ˣ) ^ a =
      ⟨AddMonoidAlgebra.single a 1, AddMonoidAlgebra.single (-a) 1,
        by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel]; rfl,
        by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel]; rfl⟩ := by
    induction a with
    | zero => apply Units.ext; rfl
    | succ k ih =>
      apply Units.ext
      rw [zpow_add_one, val_mul, congrArg Units.val ih]
      change AddMonoidAlgebra.single (k : ℤ) (1 : ℤ) * AddMonoidAlgebra.single 1 1 =
        AddMonoidAlgebra.single ((k : ℤ) + 1) 1
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    | pred k ih =>
      apply Units.ext
      rw [zpow_sub_one, val_mul, congrArg Units.val ih]
      change AddMonoidAlgebra.single (-(k : ℤ)) (1 : ℤ) * AddMonoidAlgebra.single (-1) 1 =
        AddMonoidAlgebra.single (-(k : ℤ) - 1) 1
      rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl
  exact congrArg Units.val this
lemma scaleZ_one {K : Type*} [CommRing K] (f : TS K) :
    scaleZ (1 : Kˣ) f = f := by
  apply eq_iff; intro m n; simp [scaleZ_coeff]
private lemma minSlope_nonneg_of_forall {K : Type*} [Zero K] (f : TS K) (r : ℤ)
    (h : ∀ m n, f.coeff m n ≠ 0 -> 0 ≤ n + r * m) : 0 ≤ f.minSlope r := by
  classical
  unfold ThetaSeries.minSlope
  split_ifs with hs
  . exact (Finset.le_inf'_iff hs _).2 fun p hp => h p.1 p.2 ((mtf _).1 hp).2
  . exact le_rfl
private lemma evalZCoeff_embedPS_gen {K : Type*} [CommRing K] (a : Kˣ) (s : ℤ)
    (p : PS K) (n : ℕ) :
    evalZCoeff a s (embedPS p) (n : ℤ) = PowerSeries.coeff n p := by
  rw [evalZCoeff_eq_sum a s (embedPS p) (n : ℤ) {0} (fun m hm => by
    rw [embedPS_coeff] at hm
    by_cases h0 : m = 0
    . simp [h0]
    . exact absurd (if_neg (by tauto)) hm)]
  rw [sum_singleton, mul_zero, sub_zero, zpow_zero, val_one, mul_one,
    embedPS_coeff, if_pos ⟨rfl, natCast_nonneg n⟩, Int.toNat_natCast]
private lemma embedPS_one_eq {K : Type*} [CommRing K] :
    embedPS (1 : PS K) = (1 : TS K) := by
  apply eq_iff; intro m n
  rw [embedPS_coeff]
  change (if m = 0 /\ 0 ≤ n then PowerSeries.coeff n.toNat (1 : PS K) else 0) =
    if m = 0 /\ n = 0 then (1 : K) else 0
  by_cases hm : m = 0
  . subst hm
    by_cases hn : n = 0
    . subst hn; simp
    . have hnot : ¬((0 : ℤ) = 0 /\ n = 0) := by tauto
      rw [if_neg hnot]
      split_ifs with h0
      . rw [coeff_one, if_neg (by omega)]
      . rfl
  . rw [if_neg (by tauto), if_neg (by tauto)]
private lemma tri_nonneg (u : ℤ) : 0 ≤ u * (u - 1) := by
  rcases le_or_gt 0 u with hu | hu
  . by_cases h0 : u = 0
    . rw [h0]; norm_num
    . have : 1 ≤ u := by omega
      nlinarith
  . nlinarith
noncomputable def E5Z : PS ℤ := psPow 5 (eulerProd (K := ℤ))
lemma E5Z_constantCoeff : constantCoeff E5Z = 1 := by
  rw [<- coeff_zero_eq_constantCoeff, E5Z, psPow_coeff, if_pos (dvd_zero 5),
    Nat.zero_div, coeff_zero_eq_constantCoeff, eulerProd_constantCoeff]
lemma E5Z_isUnit : IsUnit E5Z :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by rw [E5Z_constantCoeff]; exact isUnit_one)
lemma evalZPS_substQ_qpochZPos_coeff {K : Type*} [CommRing K] (k : ℕ) (hk : 0 < k)
    (a : Kˣ) (c : K) (s : ℤ) (hs : 1 ≤ s) (n : ℕ) :
    PowerSeries.coeff n (evalZPS a s (substQTheta k hk (qpochZPos c))) =
      PowerSeries.coeff n (∏ j ∈ range (n + 1),
        (1 - PowerSeries.C ((a : K) * c) * X ^ (k * j + s.toNat))) := by
  have hsN : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hfin : ∀ m d : ℤ, d + s * m ≤ (n : ℤ) ->
      (substQTheta k hk (qpochZPos c)).coeff m d =
      (substQTheta k hk (qpochZPosFin c (n + 1))).coeff m d := by
    intro m d hle
    simp only [substQTheta_coeff]
    by_cases hd : (k : ℤ) ∣ d
    . rw [if_pos hd, if_pos hd]
      rcases hd with ⟨q, rfl⟩
      have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
      rw [mul_ediv_cancel_left _ (ne_of_gt hkZ)]
      by_cases hq : 0 ≤ q
      . rw [qpochZPos]; dsimp only; rw [if_pos hq]
        by_cases hm : 0 ≤ m
        . have hqn : q ≤ (n : ℤ) := by nlinarith
          have hqN : q.toNat + 1 ≤ n + 1 := by omega
          have hstab : ∀ M, q.toNat + 1 ≤ M -> (qpochZPosFin c M).coeff m q = (qpochZPosFin c (q.toNat + 1)).coeff m q := by
            intro M hM
            induction M, hM using Nat.le_induction with
            | base => rfl
            | succ M hM ih =>
              have hstep : qpochZPosFin c (M + 1) = qpochZPosFin c M * (1 - monomial 1 (M : ℤ) c) :=
                prod_range_succ _ M
              rw [hstep, mul_sub, mul_one, sub_coeff]
              have h0 : (qpochZPosFin c M * monomial 1 (M : ℤ) c).coeff m q = 0 := by
                rw [mul_comm, monomial_mul_coeff]
                have hlt : q - (M : ℤ) < 0 := by omega
                have : (qpochZPosFin c M).coeff (m - 1) (q - (M : ℤ)) = 0 := by
                  by_contra hne
                  have hs' := qpochZPosFin_support c M hne
                  have hnn : 0 ≤ (m - 1) * (m - 1 - 1) / 2 := by
                    have := tri_nonneg (m - 1); omega
                  omega
                rw [this, mul_zero]
              rw [h0, sub_zero]; exact ih
          exact (hstab (n + 1) hqN).symm
        . have h0a : (qpochZPosFin c (q.toNat + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support c _ hne).1
          have h0b : (qpochZPosFin c (n + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support c _ hne).1
          rw [h0a, h0b]
      . rw [qpochZPos]; dsimp only; rw [if_neg hq]
        symm; by_contra hne
        have hs' := qpochZPosFin_support c (n + 1) hne
        have : 0 ≤ m * (m - 1) / 2 := by have := tri_nonneg m; omega
        omega
    . rw [if_neg hd, if_neg hd]
  have hprod : evalZPS a s (substQTheta k hk (qpochZPosFin c (n + 1))) =
      ∏ j ∈ range (n + 1), (1 - PowerSeries.C ((a : K) * c) * X ^ (k * j + s.toNat)) := by
    have hnn : ∀ N : ℕ, 0 ≤ (substQTheta k hk (qpochZPosFin c N)).minSlope s := fun N => by
      refine minSlope_nonneg_of_forall _ _ fun m d hne => ?_
      rw [substQTheta_coeff] at hne
      have hd : (k : ℤ) ∣ d := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨q, rfl⟩
      have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
      rw [mul_ediv_cancel_left _ (ne_of_gt hkZ)] at hne
      have hs' := qpochZPosFin_support c N hne
      have : 0 ≤ q := by have := tri_nonneg m; omega
      nlinarith [hs'.1]
    have hfac : ∀ j : ℕ, 0 ≤ (1 - monomial 1 ((k : ℤ) * (j : ℤ)) c : TS K).minSlope s := fun j => by
      refine minSlope_nonneg_of_forall _ _ fun m d hne => ?_
      rw [sub_coeff] at hne
      change (if m = 0 /\ d = 0 then (1 : K) else 0) - (if m = 1 /\ d = (k : ℤ) * (j : ℤ) then c else 0) ≠ 0 at hne
      by_cases h1 : m = 0 /\ d = 0
      . rcases h1 with ⟨rfl, rfl⟩; norm_num
      . by_cases h2 : m = 1 /\ d = (k : ℤ) * (j : ℤ)
        . rcases h2 with ⟨rfl, rfl⟩; nlinarith
        . rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
    have hind : ∀ N : ℕ, evalZPS a s (substQTheta k hk (qpochZPosFin c N)) =
        ∏ j ∈ range N, (1 - PowerSeries.C ((a : K) * c) * X ^ (k * j + s.toNat)) := by
      intro N; induction N with
      | zero =>
        rw [qpochZPosFin, Finset.prod_range_zero, Finset.prod_range_zero, substQTheta_one]
        ext r; rw [evalZPS_coeff, <- embedPS_one_eq, evalZCoeff_embedPS_gen]
      | succ M ih =>
        have hstep : qpochZPosFin c (M + 1) = qpochZPosFin c M * (1 - monomial 1 (M : ℤ) c) :=
          prod_range_succ _ M
        rw [hstep, substQTheta_mul, substQTheta_sub, substQTheta_one,
          substQTheta_monomial, evalZPS_mul a s (hnn M) (hfac M), ih, prod_range_succ]
        congr 1
        ext r
        rw [evalZPS_coeff, evalZCoeff_sub, map_sub]
        have h1 : evalZCoeff a s (1 : TS K) (r : ℤ) = PowerSeries.coeff r (1 : PS K) := by
          rw [<- embedPS_one_eq]; exact evalZCoeff_embedPS_gen a s 1 r
        have h2 : evalZCoeff a s (monomial 1 ((k : ℤ) * (M : ℤ)) c) (r : ℤ) =
            PowerSeries.coeff r (PowerSeries.C ((a : K) * c) * X ^ (k * M + s.toNat)) := by
          rw [evalZCoeff_eq_sum a s _ (r : ℤ) {1} (fun m hne => by
            change (if m = 1 /\ (r : ℤ) - s * m = (k : ℤ) * (M : ℤ) then c else 0) ≠ 0 at hne
            split_ifs at hne with h
            . simp [h.1]
            . exact absurd rfl hne)]
          rw [sum_singleton, zpow_one, PowerSeries.coeff_C_mul_X_pow]
          change (if (1 : ℤ) = 1 /\ (r : ℤ) - s * 1 = (k : ℤ) * (M : ℤ) then c else 0) * (a : K) = _
          by_cases hr : r = k * M + s.toNat
          . subst hr; rw [if_pos ⟨rfl, by push_cast; linarith⟩, if_pos rfl]; ring
          . rw [if_neg (by intro h; apply hr; omega), if_neg hr, zero_mul]
        rw [h1, h2]
    exact hind (n + 1)
  rw [<- hprod, evalZPS_coeff, evalZPS_coeff]
  let S1 := ((substQTheta k hk (qpochZPos c)).finite_below s (n : ℤ)).toFinset.image Prod.fst
  let S2 := ((substQTheta k hk (qpochZPosFin c (n + 1))).finite_below s (n : ℤ)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum a s _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
    mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ) - s * m), (mtf _).2 ⟨by dsimp; omega, hm⟩, rfl⟩)),
    evalZCoeff_eq_sum a s _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
    mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ) - s * m), (mtf _).2 ⟨by dsimp; omega, hm⟩, rfl⟩))]
  refine sum_congr rfl fun m _ => ?_
  rw [hfin m ((n : ℤ) - s * m) (by omega)]
lemma eulerProd_coeff_eq_finProd {K : Type*} [CommRing K] (n : ℕ) :
    PowerSeries.coeff n (eulerProd (K := K)) =
      PowerSeries.coeff n (∏ m ∈ Icc 1 n, (1 - X ^ m)) := by
  have h := infProdPS_coeff_eq (eulerProd_cond (K := K)) (lt_succ_self n)
  rw [eulerProd, h]
  have hprod : ∏ k ∈ range (n + 1), (if k = 0 then (1 : PS K) else 1 - X ^ k) =
      ∏ m ∈ Icc 1 n, (1 - X ^ m) := by
    rw [Finset.prod_range_succ']
    simp only [↓reduceIte, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    . intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
    . intro a _ b _ h; omega
    . intro m hm; simp only [mem_Icc] at hm
      exact ⟨m - 1, mem_range.2 (by omega), by omega⟩
    . intro j _; rfl
  rw [hprod]
lemma psZ_nsmul_cancel {c : ℤ} (hc : c ≠ 0) {f g : PS ℤ}
    (h : PowerSeries.C c * f = PowerSeries.C c * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [coeff_C_mul] at hn
  exact mul_left_cancel₀ hc hn

lemma evalZPS_substQ_deltaZ_qpochZPos_coeff (k : ℕ) (hk : 0 < k) (z : Kˣ) (s : ℤ) (hs : 0 ≤ s) (n : ℕ)
    (hpos : 1 ≤ s \/ s = 0) :
    PowerSeries.coeff n (evalZPS z s (substQTheta k hk (deltaZ (qpochZPos (1 : K))))) =
      PowerSeries.coeff n (
        (if s = 0 then
          -(PowerSeries.C (z : K) * ∏ j ∈ range n, (1 - PowerSeries.C (z : K) * X ^ (k * (j + 1)))) -
          (1 - PowerSeries.C (z : K)) * (∏ j ∈ range n, (1 - PowerSeries.C (z : K) * X ^ (k * (j + 1)))) *
            ∑ j ∈ range n, PowerSeries.C (z : K) * X ^ (k * (j + 1)) * invOneSubPS (z : K) (k * (j + 1))
        else
          -(∏ j ∈ range (n + 1), (1 - PowerSeries.C (z : K) * X ^ (k * j + s.toNat))) *
            ∑ j ∈ range (n + 1), PowerSeries.C (z : K) * X ^ (k * j + s.toNat) * invOneSubPS (z : K) (k * j + s.toNat))) := by
  have hsN : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs
  have hfin : ∀ m d : ℤ, d + s * m ≤ (n : ℤ) ->
      (substQTheta k hk (deltaZ (qpochZPos (1 : K)))).coeff m d =
      (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (n + 1)))).coeff m d := by
    intro m d hle
    simp only [substQTheta_coeff]
    split_ifs with hd
    . rcases hd with ⟨q, rfl⟩
      have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
      rw [mul_ediv_cancel_left _ (ne_of_gt hkZ), deltaZ_coeff, deltaZ_coeff]
      congr 1
      by_cases hq : 0 ≤ q
      . rw [qpochZPos]; dsimp only; rw [if_pos hq]
        by_cases hm : 0 ≤ m
        . have hqn : q ≤ (n : ℤ) := by nlinarith
          have hstab : ∀ M, q.toNat + 1 ≤ M ->
              (qpochZPosFin (1 : K) M).coeff m q = (qpochZPosFin (1 : K) (q.toNat + 1)).coeff m q := by
            intro M hM; induction M, hM using Nat.le_induction with
            | base => rfl
            | succ M hM ih =>
              have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
                prod_range_succ _ M
              rw [hstep, mul_sub, mul_one, sub_coeff]
              have h0 : (qpochZPosFin (1 : K) M * monomial 1 (M : ℤ) 1).coeff m q = 0 := by
                rw [mul_comm, monomial_mul_coeff, one_mul]
                by_contra hne
                have hs' := qpochZPosFin_support (1 : K) M hne
                have htri : 0 ≤ (m - 1) * (m - 1 - 1) := by
                  rcases le_or_gt 1 m with h1 | h1
                  . by_cases hm1 : m = 1
                    . rw [hm1]; norm_num
                    . have : 2 ≤ m := by omega
                      nlinarith
                  . nlinarith [hs'.1]
                omega
              rw [h0, sub_zero]; exact ih
          exact (hstab (n + 1) (by omega)).symm
        . have h0a : (qpochZPosFin (1 : K) (q.toNat + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support (1 : K) _ hne).1
          have h0b : (qpochZPosFin (1 : K) (n + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support (1 : K) _ hne).1
          rw [h0a, h0b]
      . rw [qpochZPos]; dsimp only; rw [if_neg hq]
        symm; by_contra hne
        have hs' := qpochZPosFin_support (1 : K) (n + 1) hne
        have htri : 0 ≤ m * (m - 1) := by
          rcases eq_or_ne m 0 with rfl | h0
          . norm_num
          . have : 1 ≤ m := by omega
            nlinarith
        omega
    . rfl
  have hev : PowerSeries.coeff n (evalZPS z s (substQTheta k hk (deltaZ (qpochZPos (1 : K))))) =
      PowerSeries.coeff n (evalZPS z s (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (n + 1))))) := by
    classical
    rw [evalZPS_coeff, evalZPS_coeff]
    let S1 := ((substQTheta k hk (deltaZ (qpochZPos (1 : K)))).finite_below s (n : ℤ)).toFinset.image Prod.fst
    let S2 := ((substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (n + 1)))).finite_below s (n : ℤ)).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum z s _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
      mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ) - s * m), (mtf _).2 ⟨by dsimp; omega, hm⟩, rfl⟩)),
      evalZCoeff_eq_sum z s _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
      mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ) - s * m), (mtf _).2 ⟨by dsimp; omega, hm⟩, rfl⟩))]
    refine sum_congr rfl fun m _ => by rw [hfin m ((n : ℤ) - s * m) (by omega)]
  rw [hev]
  have hnn_P : ∀ N : ℕ, 0 ≤ (substQTheta k hk (qpochZPosFin (1 : K) N)).minSlope s := fun N => by
    classical
    unfold ThetaSeries.minSlope
    split_ifs with hne_set
    . refine (Finset.le_inf'_iff hne_set _).2 fun p hp => ?_
      have hne := ((mtf _).1 hp).2
      rw [substQTheta_coeff] at hne
      have hd : (k : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, mul_ediv_cancel_left _ (ne_of_gt (Int.natCast_pos.2 hk))] at hne
      have hs' := qpochZPosFin_support (1 : K) N hne
      have htri : 0 ≤ p.1 * (p.1 - 1) := by
        rcases eq_or_ne p.1 0 with h0 | h0
        . rw [h0]; norm_num
        . have : 1 ≤ p.1 := by omega
          nlinarith
      have hq0 : 0 ≤ q := by omega
      rw [hq]; nlinarith [hs'.1]
    . exact le_rfl
  have hnn_dP : ∀ N : ℕ, 0 ≤ (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) N))).minSlope s := fun N => by
    classical
    unfold ThetaSeries.minSlope
    split_ifs with hne_set
    . refine (Finset.le_inf'_iff hne_set _).2 fun p hp => ?_
      have hne := ((mtf _).1 hp).2
      rw [substQTheta_coeff] at hne
      have hd : (k : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, deltaZ_coeff] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, mul_ediv_cancel_left _ (ne_of_gt (Int.natCast_pos.2 hk))] at hne
      have hne' : (qpochZPosFin (1 : K) N).coeff p.1 q ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have hs' := qpochZPosFin_support (1 : K) N hne'
      have htri : 0 ≤ p.1 * (p.1 - 1) := by
        rcases eq_or_ne p.1 0 with h0 | h0
        . rw [h0]; norm_num
        . have : 1 ≤ p.1 := by omega
          nlinarith
      have hq0 : 0 ≤ q := by omega
      rw [hq]; nlinarith [hs'.1]
    . exact le_rfl
  have hnn_fac : ∀ j : ℕ, 0 ≤ (1 - monomial 1 ((k : ℤ) * (j : ℤ)) (1 : K) : TS K).minSlope s := fun j => by
    classical
    unfold ThetaSeries.minSlope
    split_ifs with hne_set
    . refine (Finset.le_inf'_iff hne_set _).2 fun p hp => ?_
      have hne := ((mtf _).1 hp).2
      rw [sub_coeff] at hne
      change (if p.1 = 0 /\ p.2 = 0 then (1 : K) else 0) - (if p.1 = 1 /\ p.2 = (k : ℤ) * (j : ℤ) then 1 else 0) ≠ 0 at hne
      by_cases h1 : p.1 = 0 /\ p.2 = 0
      . rw [h1.1, h1.2]; norm_num
      . by_cases h2 : p.1 = 1 /\ p.2 = (k : ℤ) * (j : ℤ)
        . rw [h2.1, h2.2]; nlinarith
        . rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
    . exact le_rfl
  have hnn_mon : ∀ j : ℕ, 0 ≤ (monomial 1 ((k : ℤ) * (j : ℤ)) (-1 : K) : TS K).minSlope s := fun j => by
    classical
    unfold ThetaSeries.minSlope
    split_ifs with hne_set
    . refine (Finset.le_inf'_iff hne_set _).2 fun p hp => ?_
      have hne := ((mtf _).1 hp).2
      change (if p.1 = 1 /\ p.2 = (k : ℤ) * (j : ℤ) then (-1 : K) else 0) ≠ 0 at hne
      have h2 : p.1 = 1 /\ p.2 = (k : ℤ) * (j : ℤ) := by by_contra h; exact hne (if_neg h)
      rw [h2.1, h2.2]; nlinarith
    . exact le_rfl
  have hev_mon : ∀ (j : ℕ) (c : K),
      evalZPS z s (monomial 1 ((k : ℤ) * (j : ℤ)) c) =
        PowerSeries.C (c * (z : K)) * X ^ (k * j + s.toNat) := fun j c => by
    ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum z s _ (r : ℤ) {1} (fun m hm => by
      change (if m = 1 /\ (r : ℤ) - s * m = (k : ℤ) * (j : ℤ) then c else 0) ≠ 0 at hm
      by_cases h1' : m = 1
      . simp [h1']
      . exact absurd (if_neg (by tauto)) hm)]
    rw [sum_singleton, zpow_one, PowerSeries.coeff_C_mul_X_pow]
    change (if (1 : ℤ) = 1 /\ (r : ℤ) - s * 1 = (k : ℤ) * (j : ℤ) then c else 0) * (z : K) = _
    by_cases hr : r = k * j + s.toNat
    . subst hr; rw [if_pos ⟨rfl, by push_cast; linarith⟩, if_pos rfl]
    . rw [if_neg (by intro h; apply hr; omega), if_neg hr, zero_mul]
  have hev_1m : ∀ j : ℕ,
      evalZPS z s (1 - monomial 1 ((k : ℤ) * (j : ℤ)) (1 : K)) =
        1 - PowerSeries.C (z : K) * X ^ (k * j + s.toNat) := fun j => by
    ext r; rw [evalZPS_coeff, evalZCoeff_sub, map_sub]
    have h1 : evalZCoeff z s (1 : TS K) (r : ℤ) = PowerSeries.coeff r (1 : PS K) := by
      rw [evalZCoeff_eq_sum z s 1 (r : ℤ) {0} (fun m hm => by
        change (if m = 0 /\ (r : ℤ) - s * m = 0 then (1 : K) else 0) ≠ 0 at hm
        by_cases h0 : m = 0
        . simp [h0]
        . exact absurd (if_neg (by tauto)) hm)]
      rw [sum_singleton, zpow_zero, val_one, mul_one, coeff_one]
      change (if (0 : ℤ) = 0 /\ (r : ℤ) - s * 0 = 0 then (1 : K) else 0) = _
      by_cases hr : r = 0
      . subst hr; simp
      . rw [if_neg (by omega), if_neg hr]
    have h2 := congrArg (PowerSeries.coeff r) (hev_mon j 1)
    rw [evalZPS_coeff, one_mul] at h2
    rw [h1, h2]
  have hev_add : ∀ f g : TS K, evalZPS z s (f + g) = evalZPS z s f + evalZPS z s g := fun f g => by
    ext r; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_add]
  have hev_P : ∀ N : ℕ, evalZPS z s (substQTheta k hk (qpochZPosFin (1 : K) N)) =
      ∏ j ∈ range N, (1 - PowerSeries.C (z : K) * X ^ (k * j + s.toNat)) := fun N => by
    induction N with
    | zero =>
      rw [qpochZPosFin, Finset.prod_range_zero, Finset.prod_range_zero, substQTheta_one]
      ext r; rw [evalZPS_coeff]
      rw [evalZCoeff_eq_sum z s 1 (r : ℤ) {0} (fun m hm => by
        change (if m = 0 /\ (r : ℤ) - s * m = 0 then (1 : K) else 0) ≠ 0 at hm
        by_cases h0 : m = 0
        . simp [h0]
        . exact absurd (if_neg (by tauto)) hm)]
      rw [sum_singleton, zpow_zero, val_one, mul_one, coeff_one]
      change (if (0 : ℤ) = 0 /\ (r : ℤ) - s * 0 = 0 then (1 : K) else 0) = _
      by_cases hr : r = 0
      . subst hr; simp
      . rw [if_neg (by omega), if_neg hr]
    | succ M ih =>
      have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
        prod_range_succ _ M
      rw [hstep, substQTheta_mul, substQTheta_sub, substQTheta_one, substQTheta_monomial,
        evalZPS_mul z s (hnn_P M) (hnn_fac M), ih, hev_1m M, prod_range_succ]
  have hd_step : ∀ M : ℕ,
      evalZPS z s (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (M + 1)))) =
      evalZPS z s (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) M))) *
        (1 - PowerSeries.C (z : K) * X ^ (k * M + s.toNat)) -
      (∏ j ∈ range M, (1 - PowerSeries.C (z : K) * X ^ (k * j + s.toNat))) *
        (PowerSeries.C (z : K) * X ^ (k * M + s.toNat)) := fun M => by
    have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
      prod_range_succ _ M
    have hd1 : deltaZ (1 - monomial 1 (M : ℤ) (1 : K)) = monomial 1 (M : ℤ) (-1 : K) := by
      apply eq_iff; intro m d
      rw [deltaZ_coeff, sub_coeff]
      change (m : K) * ((if m = 0 /\ d = 0 then (1 : K) else 0) - (if m = 1 /\ d = (M : ℤ) then 1 else 0)) =
        if m = 1 /\ d = (M : ℤ) then -1 else 0
      by_cases h1 : m = 1 /\ d = (M : ℤ)
      . rcases h1 with ⟨rfl, rfl⟩; simp
      . rw [if_neg h1, if_neg h1, sub_zero]
        by_cases h0 : m = 0 /\ d = 0
        . rcases h0 with ⟨rfl, rfl⟩; simp
        . rw [if_neg h0, mul_zero]
    rw [hstep, deltaZ_mul, hd1, substQTheta_add, substQTheta_mul, substQTheta_mul,
      substQTheta_sub, substQTheta_one, substQTheta_monomial, substQTheta_monomial,
      hev_add, evalZPS_mul z s (hnn_dP M) (hnn_fac M), evalZPS_mul z s (hnn_P M) (hnn_mon M),
      hev_1m M, hev_P M, hev_mon M (-1)]
    rw [neg_one_mul, map_neg]; ring
  have hsub0 : substQTheta k hk (0 : TS K) = 0 := by
    apply eq_iff; intro m d; simp [substQTheta_coeff]
  split_ifs with hs0
  ·
    subst hs0
    have h0 : evalZPS z 0 (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) 1))) = -PowerSeries.C (z : K) := by
      have h1 := hd_step 0
      have hd0 : deltaZ (qpochZPosFin (1 : K) 0) = 0 := by
        rw [qpochZPosFin, Finset.prod_range_zero]
        apply eq_iff; intro m d; rw [deltaZ_coeff]
        change (m : K) * (if m = 0 /\ d = 0 then (1 : K) else 0) = 0
        split_ifs with h
        . rw [h.1]; simp
        . simp
      rw [hd0, hsub0] at h1
      have hz0 : evalZPS z 0 (0 : TS K) = 0 := by
        ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum z 0 0 (r : ℤ) ∅ (fun _ h => absurd rfl h)]; simp
      rw [hz0, zero_mul, zero_sub, Finset.prod_range_zero, one_mul, mul_zero,
        show (0 : ℤ).toNat = 0 by rfl, add_zero, pow_zero, mul_one] at h1
      exact h1
    have hind : ∀ N : ℕ, evalZPS z 0 (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (N + 1)))) =
        -(PowerSeries.C (z : K) * ∏ j ∈ range N, (1 - PowerSeries.C (z : K) * X ^ (k * (j + 1)))) -
        (1 - PowerSeries.C (z : K)) * (∏ j ∈ range N, (1 - PowerSeries.C (z : K) * X ^ (k * (j + 1)))) *
          ∑ j ∈ range N, PowerSeries.C (z : K) * X ^ (k * (j + 1)) * invOneSubPS (z : K) (k * (j + 1)) := by
      intro N; induction N with
      | zero => simp [h0]
      | succ M ih =>
        rw [hd_step (M + 1), ih]
        have hs0N : (0 : ℤ).toNat = 0 := rfl
        simp only [hs0N, add_zero]
        have hcan := one_sub_mul_invOneSubPS (z : K) (Nat.mul_pos hk (Nat.succ_pos M))
        have hprod_split : (∏ j ∈ range (M + 1), (1 - PowerSeries.C (z : K) * X ^ (k * j))) =
            (1 - PowerSeries.C (z : K)) * ∏ j ∈ range M, (1 - PowerSeries.C (z : K) * X ^ (k * (j + 1))) := by
          rw [Finset.prod_range_succ']; simp [mul_comm]
        rw [hprod_split, prod_range_succ, sum_range_succ]
        set P := ∏ j ∈ range M, (1 - PowerSeries.C (z : K) * X ^ (k * (j + 1)))
        set F := 1 - PowerSeries.C (z : K) * X ^ (k * (M + 1))
        set S := ∑ j ∈ range M, PowerSeries.C (z : K) * X ^ (k * (j + 1)) * invOneSubPS (z : K) (k * (j + 1))
        calc (-(PowerSeries.C (z : K) * P) - (1 - PowerSeries.C (z : K)) * P * S) * F -
              (1 - PowerSeries.C (z : K)) * P * (PowerSeries.C (z : K) * X ^ (k * (M + 1)))
            = -(PowerSeries.C (z : K) * (P * F)) - (1 - PowerSeries.C (z : K)) * (P * F) * S -
              (1 - PowerSeries.C (z : K)) * P * (F * invOneSubPS (z : K) (k * (M + 1))) *
                (PowerSeries.C (z : K) * X ^ (k * (M + 1))) := by rw [hcan]; ring
          _ = _ := by ring
    rw [hind n]
  ·
    have hs1 : 1 ≤ s := by rcases hpos with h | h; exact h; exact absurd h hs0
    have hind : ∀ N : ℕ, evalZPS z s (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) N))) =
        -(∏ j ∈ range N, (1 - PowerSeries.C (z : K) * X ^ (k * j + s.toNat))) *
          ∑ j ∈ range N, PowerSeries.C (z : K) * X ^ (k * j + s.toNat) * invOneSubPS (z : K) (k * j + s.toNat) := by
      intro N; induction N with
      | zero =>
        rw [range_zero, sum_empty, mul_zero, qpochZPosFin, Finset.prod_range_zero]
        have hd0 : deltaZ (1 : TS K) = 0 := by
          apply eq_iff; intro m d; rw [deltaZ_coeff]
          change (m : K) * (if m = 0 /\ d = 0 then (1 : K) else 0) = 0
          split_ifs with h
          . rw [h.1]; simp
          . simp
        rw [hd0, hsub0]
        ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum z s 0 (r : ℤ) ∅ (fun _ h => absurd rfl h)]; simp
      | succ M ih =>
        rw [hd_step M, ih, prod_range_succ, sum_range_succ]
        have hcan := one_sub_mul_invOneSubPS (z : K) (show 0 < k * M + s.toNat by omega)
        set P := ∏ j ∈ range M, (1 - PowerSeries.C (z : K) * X ^ (k * j + s.toNat))
        set F := 1 - PowerSeries.C (z : K) * X ^ (k * M + s.toNat)
        set S := ∑ j ∈ range M, PowerSeries.C (z : K) * X ^ (k * j + s.toNat) * invOneSubPS (z : K) (k * j + s.toNat)
        calc (-P * S) * F - P * (PowerSeries.C (z : K) * X ^ (k * M + s.toNat))
            = -(P * F) * S - P * (F * invOneSubPS (z : K) (k * M + s.toNat)) *
                (PowerSeries.C (z : K) * X ^ (k * M + s.toNat)) := by rw [hcan]; ring
          _ = _ := by ring
    rw [hind (n + 1)]

noncomputable def D0Z : PS ℤ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Icc 1 n,
      PowerSeries.coeff n (X ^ (5 * k) * invOneSubPS (1 : ℤ) (5 * k) ^ 2)
private lemma evalZPS_substQ5_deltaZ2_qpochZPos_coeff (s : ℤ) (hs1 : 1 ≤ s) (n : ℕ) :
    let P := ∏ j ∈ range (n + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)
    let S1 := ∑ j ∈ range (n + 1), X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat)
    let S2 := ∑ j ∈ range (n + 1), X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat) ^ 2
    PowerSeries.coeff n (evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (deltaZ (qpochZPos (1 : ℤ)))))) =
      PowerSeries.coeff n (P * (S1 ^ 2 - S2)) := by
  intro P S1 S2
  have hsN : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hfin : ∀ m d : ℤ, d + s * m ≤ (n : ℤ) ->
      (substQ5Hom (deltaZ (deltaZ (qpochZPos (1 : ℤ))))).coeff m d =
      (substQ5Hom (deltaZ (deltaZ (qpochZPosFin (1 : ℤ) (n + 1))))).coeff m d := by
    intro m d hle
    change (if (5 : ℤ) ∣ d then (deltaZ (deltaZ (qpochZPos (1 : ℤ)))).coeff m (d / 5) else 0) =
      if (5 : ℤ) ∣ d then (deltaZ (deltaZ (qpochZPosFin (1 : ℤ) (n + 1)))).coeff m (d / 5) else 0
    split_ifs with hd
    . rcases hd with ⟨q, rfl⟩
      rw [mul_ediv_cancel_left _ (by norm_num), deltaZ_coeff, deltaZ_coeff, deltaZ_coeff, deltaZ_coeff]
      congr 2
      by_cases hq : 0 ≤ q
      . rw [qpochZPos]; dsimp only; rw [if_pos hq]
        by_cases hm : 0 ≤ m
        . have hqn : q ≤ (n : ℤ) := by nlinarith
          have hstab : ∀ M, q.toNat + 1 ≤ M ->
              (qpochZPosFin (1 : ℤ) M).coeff m q = (qpochZPosFin (1 : ℤ) (q.toNat + 1)).coeff m q := by
            intro M hM; induction M, hM using Nat.le_induction with
            | base => rfl
            | succ M hM ih =>
              have hstep : qpochZPosFin (1 : ℤ) (M + 1) = qpochZPosFin (1 : ℤ) M * (1 - monomial 1 (M : ℤ) 1) :=
                prod_range_succ _ M
              rw [hstep, mul_sub, mul_one, sub_coeff]
              have h0 : (qpochZPosFin (1 : ℤ) M * monomial 1 (M : ℤ) 1).coeff m q = 0 := by
                rw [mul_comm, monomial_mul_coeff, one_mul]
                by_contra hne
                have hs' := qpochZPosFin_support (1 : ℤ) M hne
                have htri : 0 ≤ (m - 1) * (m - 1 - 1) := by
                  rcases le_or_gt 1 m with h1 | h1
                  . by_cases hm1 : m = 1
                    . rw [hm1]; norm_num
                    . have : 2 ≤ m := by omega
                      nlinarith
                  . nlinarith [hs'.1]
                omega
              rw [h0, sub_zero]; exact ih
          exact (hstab (n + 1) (by omega)).symm
        . have h0a : (qpochZPosFin (1 : ℤ) (q.toNat + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support (1 : ℤ) _ hne).1
          have h0b : (qpochZPosFin (1 : ℤ) (n + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support (1 : ℤ) _ hne).1
          rw [h0a, h0b]
      . rw [qpochZPos]; dsimp only; rw [if_neg hq]
        symm; by_contra hne
        have hs' := qpochZPosFin_support (1 : ℤ) (n + 1) hne
        have htri : 0 ≤ m * (m - 1) := by
          rcases eq_or_ne m 0 with rfl | h0
          . norm_num
          . have : 1 ≤ m := by omega
            nlinarith
        omega
    . rfl
  have hev : PowerSeries.coeff n (evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (deltaZ (qpochZPos (1 : ℤ)))))) =
      PowerSeries.coeff n (evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (deltaZ (qpochZPosFin (1 : ℤ) (n + 1)))))) := by
    classical
    rw [evalZPS_coeff, evalZPS_coeff]
    let S1f := ((substQ5Hom (deltaZ (deltaZ (qpochZPos (1 : ℤ))))).finite_below s (n : ℤ)).toFinset.image Prod.fst
    let S2f := ((substQ5Hom (deltaZ (deltaZ (qpochZPosFin (1 : ℤ) (n + 1))))).finite_below s (n : ℤ)).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum (1 : ℤˣ) s _ (n : ℤ) (S1f ∪ S2f) (fun m hm =>
      mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ) - s * m), (mtf _).2 ⟨by dsimp; omega, hm⟩, rfl⟩)),
      evalZCoeff_eq_sum (1 : ℤˣ) s _ (n : ℤ) (S1f ∪ S2f) (fun m hm =>
      mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ) - s * m), (mtf _).2 ⟨by dsimp; omega, hm⟩, rfl⟩))]
    refine sum_congr rfl fun m _ => by rw [hfin m ((n : ℤ) - s * m) (by omega)]
  rw [hev]
  have hnn_gen : ∀ (f : TS ℤ), (∀ m q, f.coeff m q ≠ 0 -> 0 ≤ m /\ 0 ≤ q) ->
      0 ≤ (substQ5Hom f).minSlope s := fun f hf => by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    . refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((mtf _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then f.coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, mul_ediv_cancel_left _ (by norm_num)] at hne
      obtain ⟨hm, hq0⟩ := hf p.1 q hne; rw [hq]; nlinarith
    . exact le_rfl
  have hsupp_P : ∀ N m q, (qpochZPosFin (1 : ℤ) N).coeff m q ≠ 0 -> 0 ≤ m /\ 0 ≤ q := fun N m q hne => by
    have hs' := qpochZPosFin_support (1 : ℤ) N hne
    have htri : 0 ≤ m * (m - 1) := by
      rcases eq_or_ne m 0 with rfl | h0
      . norm_num
      . have : 1 ≤ m := by omega
        nlinarith
    exact ⟨hs'.1, by omega⟩
  have hsupp_dP : ∀ N m q, (deltaZ (qpochZPosFin (1 : ℤ) N)).coeff m q ≠ 0 -> 0 ≤ m /\ 0 ≤ q := fun N m q hne => by
    rw [deltaZ_coeff] at hne; exact hsupp_P N m q fun h0 => hne (by rw [h0, mul_zero])
  have hsupp_d2P : ∀ N m q, (deltaZ (deltaZ (qpochZPosFin (1 : ℤ) N))).coeff m q ≠ 0 -> 0 ≤ m /\ 0 ≤ q := fun N m q hne => by
    rw [deltaZ_coeff] at hne; exact hsupp_dP N m q fun h0 => hne (by rw [h0, mul_zero])
  have hsupp_fac : ∀ j : ℕ, ∀ m q, (1 - monomial 1 (j : ℤ) (1 : ℤ) : TS ℤ).coeff m q ≠ 0 -> 0 ≤ m /\ 0 ≤ q := fun j m q hne => by
    rw [sub_coeff] at hne
    change (if m = 0 /\ q = 0 then (1 : ℤ) else 0) - (if m = 1 /\ q = (j : ℤ) then 1 else 0) ≠ 0 at hne
    by_cases h1 : m = 0 /\ q = 0
    . exact ⟨by omega, by omega⟩
    . by_cases h2 : m = 1 /\ q = (j : ℤ)
      . exact ⟨by omega, by omega⟩
      . rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
  have hsupp_mon : ∀ (j : ℕ) (c : ℤ), ∀ m q, (monomial 1 (j : ℤ) c : TS ℤ).coeff m q ≠ 0 -> 0 ≤ m /\ 0 ≤ q := fun j c m q hne => by
    change (if m = 1 /\ q = (j : ℤ) then c else 0) ≠ 0 at hne
    have h2 : m = 1 /\ q = (j : ℤ) := by by_contra h; exact hne (if_neg h)
    exact ⟨by omega, by omega⟩
  have hev_add : ∀ f g : TS ℤ, evalZPS (1 : ℤˣ) s (f + g) = evalZPS (1 : ℤˣ) s f + evalZPS (1 : ℤˣ) s g := fun f g => by
    ext r; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_add]
  have hev_mon : ∀ (j : ℕ) (c : ℤ),
      evalZPS (1 : ℤˣ) s (substQ5Hom (monomial 1 (j : ℤ) c)) =
        PowerSeries.C c * X ^ (5 * j + s.toNat) := fun j c => by
    change evalZPS (1 : ℤˣ) s (substQTheta 5 (by omega) (monomial 1 (j : ℤ) c)) = _
    rw [substQTheta_monomial]
    ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) s _ (r : ℤ) {1} (fun m hm => by
      change (if m = 1 /\ (r : ℤ) - s * m = 5 * (j : ℤ) then c else 0) ≠ 0 at hm
      by_cases h1' : m = 1; simp [h1']; exact absurd (if_neg (by tauto)) hm)]
    rw [sum_singleton, zpow_one, val_one, mul_one, PowerSeries.coeff_C_mul_X_pow]
    change (if (1 : ℤ) = 1 /\ (r : ℤ) - s * 1 = 5 * (j : ℤ) then c else 0) = _
    by_cases hr : r = 5 * j + s.toNat
    . subst hr; rw [if_pos ⟨rfl, by push_cast; linarith⟩, if_pos rfl]
    . rw [if_neg (by intro h; apply hr; omega), if_neg hr]
  have hev_1m : ∀ j : ℕ,
      evalZPS (1 : ℤˣ) s (substQ5Hom (1 - monomial 1 (j : ℤ) (1 : ℤ))) =
        1 - X ^ (5 * j + s.toNat) := fun j => by
    rw [map_sub, map_one]
    ext r; rw [evalZPS_coeff, evalZCoeff_sub, map_sub]
    have h1 : evalZCoeff (1 : ℤˣ) s (1 : TS ℤ) (r : ℤ) = PowerSeries.coeff r (1 : PS ℤ) := by
      rw [evalZCoeff_eq_sum (1 : ℤˣ) s 1 (r : ℤ) {0} (fun m hm => by
        change (if m = 0 /\ (r : ℤ) - s * m = 0 then (1 : ℤ) else 0) ≠ 0 at hm
        by_cases h0 : m = 0; simp [h0]; exact absurd (if_neg (by tauto)) hm)]
      rw [sum_singleton, zpow_zero, val_one, mul_one, coeff_one]
      change (if (0 : ℤ) = 0 /\ (r : ℤ) - s * 0 = 0 then (1 : ℤ) else 0) = _
      by_cases hr : r = 0; subst hr; simp; rw [if_neg (by omega), if_neg hr]
    have h2 := congrArg (PowerSeries.coeff r) (hev_mon j 1)
    rw [evalZPS_coeff, map_one, one_mul] at h2; rw [h1, h2]
  have hind : ∀ N : ℕ,
      let PN := ∏ j ∈ range N, (1 - X ^ (5 * j + s.toNat) : PS ℤ)
      let S1N := ∑ j ∈ range N, X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat)
      let S2N := ∑ j ∈ range N, X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat) ^ 2
      evalZPS (1 : ℤˣ) s (substQ5Hom (qpochZPosFin (1 : ℤ) N)) = PN /\
      evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (qpochZPosFin (1 : ℤ) N))) = -(PN * S1N) /\
      evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (deltaZ (qpochZPosFin (1 : ℤ) N)))) = PN * (S1N ^ 2 - S2N) := by
    intro N; induction N with
    | zero =>
      dsimp only
      rw [range_zero, prod_empty, sum_empty, sum_empty, qpochZPosFin, Finset.prod_range_zero]
      have hd0 : deltaZ (1 : TS ℤ) = 0 := by
        apply eq_iff; intro m d; rw [deltaZ_coeff]
        change (m : ℤ) * (if m = 0 /\ d = 0 then (1 : ℤ) else 0) = 0
        split_ifs with h; rw [h.1]; simp; simp
      have hz0 : evalZPS (1 : ℤˣ) s (0 : TS ℤ) = 0 := by
        ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) s 0 (r : ℤ) ∅ (fun _ h => absurd rfl h)]; simp
      have h1 : evalZPS (1 : ℤˣ) s (substQ5Hom (1 : TS ℤ)) = 1 := by
        rw [map_one]; ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) s 1 (r : ℤ) {0} (fun m hm => by
          change (if m = 0 /\ (r : ℤ) - s * m = 0 then (1 : ℤ) else 0) ≠ 0 at hm
          by_cases h0 : m = 0; simp [h0]; exact absurd (if_neg (by tauto)) hm)]
        rw [sum_singleton, zpow_zero, val_one, mul_one, coeff_one]
        change (if (0 : ℤ) = 0 /\ (r : ℤ) - s * 0 = 0 then (1 : ℤ) else 0) = _
        by_cases hr : r = 0; subst hr; simp; rw [if_neg (by omega), if_neg hr]
      rw [hd0, show deltaZ (0 : TS ℤ) = 0 by apply eq_iff; intro m d; simp [deltaZ_coeff], map_zero, hz0, h1]
      simp
    | succ M ih =>
      rcases ih with ⟨ihP, ihd, ihd2⟩
      have hstep : qpochZPosFin (1 : ℤ) (M + 1) = qpochZPosFin (1 : ℤ) M * (1 - monomial 1 (M : ℤ) 1) :=
        prod_range_succ _ M
      have hd_fac : deltaZ (1 - monomial 1 (M : ℤ) (1 : ℤ)) = monomial 1 (M : ℤ) (-1 : ℤ) := by
        apply eq_iff; intro m d; rw [deltaZ_coeff, sub_coeff]
        change (m : ℤ) * ((if m = 0 /\ d = 0 then (1 : ℤ) else 0) - (if m = 1 /\ d = (M : ℤ) then 1 else 0)) =
          if m = 1 /\ d = (M : ℤ) then -1 else 0
        by_cases h1 : m = 1 /\ d = (M : ℤ)
        . rcases h1 with ⟨rfl, rfl⟩; simp
        . rw [if_neg h1, if_neg h1, sub_zero]
          by_cases h0 : m = 0 /\ d = 0
          . rcases h0 with ⟨rfl, rfl⟩; simp
          . rw [if_neg h0, mul_zero]
      have hd2_fac : deltaZ (monomial 1 (M : ℤ) (-1 : ℤ)) = monomial 1 (M : ℤ) (-1 : ℤ) := by
        apply eq_iff; intro m d; rw [deltaZ_coeff]
        change (m : ℤ) * (if m = 1 /\ d = (M : ℤ) then (-1 : ℤ) else 0) = if m = 1 /\ d = (M : ℤ) then -1 else 0
        split_ifs with h; rw [h.1]; simp; simp
      have hcan := one_sub_mul_invOneSubPS (1 : ℤ) (show 0 < 5 * M + s.toNat by omega)
      simp only [map_one, one_mul] at hcan
      set PM := ∏ j ∈ range M, (1 - X ^ (5 * j + s.toNat) : PS ℤ)
      set S1M := ∑ j ∈ range M, X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat)
      set S2M := ∑ j ∈ range M, X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat) ^ 2
      set xM := (X ^ (5 * M + s.toNat) : PS ℤ)
      set invM := invOneSubPS (1 : ℤ) (5 * M + s.toNat)
      have hP_succ : evalZPS (1 : ℤˣ) s (substQ5Hom (qpochZPosFin (1 : ℤ) (M + 1))) = PM * (1 - xM) := by
        rw [hstep, map_mul, evalZPS_mul (1 : ℤˣ) s (hnn_gen _ (hsupp_P M)) (hnn_gen _ (hsupp_fac M)), ihP, hev_1m M]
      have hd_succ : evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (qpochZPosFin (1 : ℤ) (M + 1)))) =
          -(PM * (1 - xM) * (S1M + xM * invM)) := by
        rw [hstep, deltaZ_mul, hd_fac, map_add, map_mul, map_mul, hev_add,
          evalZPS_mul (1 : ℤˣ) s (hnn_gen _ (hsupp_dP M)) (hnn_gen _ (hsupp_fac M)),
          evalZPS_mul (1 : ℤˣ) s (hnn_gen _ (hsupp_P M)) (hnn_gen _ (hsupp_mon M (-1))),
          ihd, ihP, hev_1m M, hev_mon M (-1)]
        simp only [map_neg, map_one]
        calc -(PM * S1M) * (1 - xM) + PM * (-1 * xM)
            = -(PM * (1 - xM) * S1M) - PM * ((1 - xM) * invM) * xM := by rw [hcan]; ring
          _ = _ := by ring
      have hd2_succ : evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (deltaZ (qpochZPosFin (1 : ℤ) (M + 1))))) =
          PM * (1 - xM) * ((S1M + xM * invM) ^ 2 - (S2M + xM * invM ^ 2)) := by
        rw [hstep, deltaZ_mul, hd_fac, deltaZ_add, deltaZ_mul, deltaZ_mul, hd_fac, hd2_fac,
          map_add, map_add, map_add, map_mul, map_mul, map_mul,
          hev_add, hev_add, hev_add,
          evalZPS_mul (1 : ℤˣ) s (hnn_gen _ (hsupp_d2P M)) (hnn_gen _ (hsupp_fac M)),
          evalZPS_mul (1 : ℤˣ) s (hnn_gen _ (hsupp_dP M)) (hnn_gen _ (hsupp_mon M (-1))),
          evalZPS_mul (1 : ℤˣ) s (hnn_gen _ (hsupp_P M)) (hnn_gen _ (hsupp_mon M (-1))),
          ihd2, ihd, ihP, hev_1m M, hev_mon M (-1)]
        simp only [map_neg, map_one]
        have hsq_term : (1 - xM) * ((xM * invM) ^ 2 - xM * invM ^ 2) = -xM := by
          calc (1 - xM) * ((xM * invM) ^ 2 - xM * invM ^ 2)
              = -xM * ((1 - xM) * invM) ^ 2 := by ring
            _ = -xM := by rw [hcan, one_pow, mul_one]
        calc PM * (S1M ^ 2 - S2M) * (1 - xM) + -(PM * S1M) * (-1 * xM) +
              (-(PM * S1M) * (-1 * xM) + PM * (-1 * xM))
            = PM * (1 - xM) * (S1M ^ 2 - S2M) + 2 * PM * S1M * (((1 - xM) * invM) * xM) +
              PM * (-xM) := by rw [hcan]; ring
          _ = PM * (1 - xM) * (S1M ^ 2 - S2M) + 2 * PM * S1M * ((1 - xM) * (xM * invM)) +
              PM * ((1 - xM) * ((xM * invM) ^ 2 - xM * invM ^ 2)) := by rw [hsq_term]; ring
          _ = _ := by ring
      refine ⟨?_, ?_, ?_⟩
      . rw [prod_range_succ]; exact hP_succ
      . rw [prod_range_succ, sum_range_succ]; exact hd_succ
      . rw [prod_range_succ, sum_range_succ, sum_range_succ]; exact hd2_succ
  rw [(hind (n + 1)).2.2]
lemma evalZPS_substQ5_WPos_eq (s : ℤ) (hs1 : 1 ≤ s) :
    evalZPS (1 : ℤˣ) s (substQ5Hom (qpochZPos (1 : ℤ) * deltaZ (deltaZ (qpochZPos (1 : ℤ))) -
        deltaZ (qpochZPos (1 : ℤ)) * deltaZ (qpochZPos (1 : ℤ)))) =
      -(evalZPS (1 : ℤˣ) s (substQ5Hom (qpochZPos (1 : ℤ))) ^ 2 *
        PowerSeries.mk fun n => ∑ j ∈ range (n + 1),
          PowerSeries.coeff n (X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat) ^ 2)) := by
  have hnn0 : 0 ≤ (substQ5Hom (qpochZPos (1 : ℤ))).minSlope s := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    . refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((mtf _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (qpochZPos (1 : ℤ)).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, mul_ediv_cancel_left _ (by norm_num)] at hne
      have hq0 : 0 ≤ q := by by_contra h; rw [qpochZPos] at hne; dsimp only at hne; rw [if_neg h] at hne; exact hne rfl
      rw [qpochZPos] at hne; dsimp only at hne; rw [if_pos hq0] at hne
      rw [hq]; nlinarith [(qpochZPosFin_support (1 : ℤ) _ hne).1]
    . exact le_rfl
  have hnn1 : 0 ≤ (substQ5Hom (deltaZ (qpochZPos (1 : ℤ)))).minSlope s := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    . refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((mtf _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (deltaZ (qpochZPos (1 : ℤ))).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, deltaZ_coeff] at hne
      have hne' : (substQ5Hom (qpochZPos (1 : ℤ))).coeff p.1 p.2 ≠ 0 := by
        change (if (5 : ℤ) ∣ p.2 then (qpochZPos (1 : ℤ)).coeff p.1 (p.2 / 5) else 0) ≠ 0
        rw [if_pos hd]; intro h0; exact hne (by rw [h0, mul_zero])
      exact le_trans hnn0 (ThetaSeries.minSlope_le _ s hne')
    . exact le_rfl
  have hnn2 : 0 ≤ (substQ5Hom (deltaZ (deltaZ (qpochZPos (1 : ℤ))))).minSlope s := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    . refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((mtf _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (deltaZ (deltaZ (qpochZPos (1 : ℤ)))).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, deltaZ_coeff] at hne
      have hne' : (substQ5Hom (deltaZ (qpochZPos (1 : ℤ)))).coeff p.1 p.2 ≠ 0 := by
        change (if (5 : ℤ) ∣ p.2 then (deltaZ (qpochZPos (1 : ℤ))).coeff p.1 (p.2 / 5) else 0) ≠ 0
        rw [if_pos hd]; intro h0; exact hne (by rw [h0, mul_zero])
      exact le_trans hnn1 (ThetaSeries.minSlope_le _ s hne')
    . exact le_rfl
  have hev_sub : ∀ f g : TS ℤ, evalZPS (1 : ℤˣ) s (f - g) = evalZPS (1 : ℤˣ) s f - evalZPS (1 : ℤˣ) s g := fun f g => by
    ext r; rw [map_sub, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_sub]
  rw [map_sub, map_mul, map_mul, hev_sub, evalZPS_mul (1 : ℤˣ) s hnn0 hnn2, evalZPS_mul (1 : ℤˣ) s hnn1 hnn1]
  ext n
  let PN := ∏ j ∈ range (n + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)
  let S1N := ∑ j ∈ range (n + 1), X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat)
  let S2N := ∑ j ∈ range (n + 1), X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat) ^ 2
  have hP_eq : ∀ r ≤ n, PowerSeries.coeff r (evalZPS (1 : ℤˣ) s (substQ5Hom (qpochZPos (1 : ℤ)))) =
      PowerSeries.coeff r PN := fun r hr => by
    have h := evalZPS_substQ_qpochZPos_coeff 5 (by omega) (1 : ℤˣ) 1 s hs1 r
    simp only [val_one, mul_one, map_one, one_mul] at h
    change PowerSeries.coeff r (evalZPS (1 : ℤˣ) s (substQTheta 5 (by omega) (qpochZPos (1 : ℤ)))) = _
    rw [h]
    have hinc : ∀ M, r ≤ M ->
        PowerSeries.coeff r (∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) =
        PowerSeries.coeff r (∏ j ∈ range (r + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) := by
      intro M hM; induction M, hM using Nat.le_induction with
      | base => rfl
      | succ M hM ih =>
        rw [prod_range_succ, mul_sub, mul_one, map_sub,
          show (∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) * X ^ (5 * (M + 1) + s.toNat) =
            X ^ (5 * (M + 1) + s.toNat) * ∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ) by ring,
          PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]; exact ih
    exact (hinc n hr).symm
  have hd_eq : ∀ r ≤ n, PowerSeries.coeff r (evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (qpochZPos (1 : ℤ))))) =
      PowerSeries.coeff r (-(PN * S1N)) := fun r hr => by
    have h := evalZPS_substQ_deltaZ_qpochZPos_coeff 5 (by omega) (1 : ℤˣ) s (by omega) r (Or.inl hs1)
    rw [if_neg (by omega)] at h
    simp only [val_one, map_one, one_mul] at h
    change PowerSeries.coeff r (evalZPS (1 : ℤˣ) s (substQTheta 5 (by omega) (deltaZ (qpochZPos (1 : ℤ))))) = _
    rw [h, neg_mul, map_neg, map_neg]; congr 1
    rw [ps_coeff_mul, ps_coeff_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hi)
    congr 1
    . have hinc : ∀ M, r ≤ M ->
          PowerSeries.coeff i (∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) =
          PowerSeries.coeff i (∏ j ∈ range (r + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) := by
        intro M hM; induction M, hM using Nat.le_induction with
        | base => rfl
        | succ M hM ih =>
          rw [prod_range_succ, mul_sub, mul_one, map_sub,
            show (∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) * X ^ (5 * (M + 1) + s.toNat) =
              X ^ (5 * (M + 1) + s.toNat) * ∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ) by ring,
            PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]; exact ih
      exact (hinc n hr).symm
    . dsimp only [S1N]; simp only [map_sum]
      refine sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun j hj hnot => ?_
      have hgt : r < j := by simp only [mem_range] at hj hnot; omega
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hd2_eq : ∀ r ≤ n, PowerSeries.coeff r (evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (deltaZ (qpochZPos (1 : ℤ)))))) =
      PowerSeries.coeff r (PN * (S1N ^ 2 - S2N)) := fun r hr => by
    rw [evalZPS_substQ5_deltaZ2_qpochZPos_coeff s hs1 r, ps_coeff_mul, ps_coeff_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hinc : ∀ u M, u ≤ M ->
        PowerSeries.coeff u (∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) =
        PowerSeries.coeff u (∏ j ∈ range (u + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) := by
      intro u M hM; induction M, hM using Nat.le_induction with
      | base => rfl
      | succ M hM ih =>
        rw [prod_range_succ, mul_sub, mul_one, map_sub,
          show (∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ)) * X ^ (5 * (M + 1) + s.toNat) =
            X ^ (5 * (M + 1) + s.toNat) * ∏ j ∈ range (M + 1), (1 - X ^ (5 * j + s.toNat) : PS ℤ) by ring,
          PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]; exact ih
    have hsum1 : ∀ u ≤ r, PowerSeries.coeff u (∑ j ∈ range (r + 1), X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat)) =
        PowerSeries.coeff u S1N := fun u hu => by
      dsimp only [S1N]; simp only [map_sum]
      refine sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun j hj hnot => ?_
      have hgt : r < j := by simp only [mem_range] at hj hnot; omega
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    have hsum2 : ∀ u ≤ r, PowerSeries.coeff u (∑ j ∈ range (r + 1), X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat) ^ 2) =
        PowerSeries.coeff u S2N := fun u hu => by
      dsimp only [S2N]; simp only [map_sum]
      refine sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun j hj hnot => ?_
      have hgt : r < j := by simp only [mem_range] at hj hnot; omega
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    congr 1
    . rw [hinc i r hi', <- hinc i n (by omega)]
    . rw [map_sub, map_sub, sq, sq, ps_coeff_mul, ps_coeff_mul, hsum2 (r - i) (by omega)]
      congr 1; refine sum_congr rfl fun a ha => by
        have ha' : a ≤ r - i := Nat.lt_succ_iff.1 (mem_range.1 ha)
        rw [hsum1 a (by omega), hsum1 (r - i - a) (by omega)]
  have hD_eq : ∀ r ≤ n, PowerSeries.coeff r (PowerSeries.mk fun m =>
        ∑ j ∈ range (m + 1), PowerSeries.coeff m (X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat) ^ 2)) =
      PowerSeries.coeff r S2N := fun r hr => by
    dsimp only [S2N]; rw [coeff_mk, map_sum]
    refine sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun j hj hnot => ?_
    have hgt : r < j := by simp only [mem_range] at hj hnot; omega
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hmul_eq : ∀ f1 g1 f2 g2 : PS ℤ,
      (∀ r ≤ n, PowerSeries.coeff r f1 = PowerSeries.coeff r f2) ->
      (∀ r ≤ n, PowerSeries.coeff r g1 = PowerSeries.coeff r g2) ->
      ∀ r ≤ n, PowerSeries.coeff r (f1 * g1) = PowerSeries.coeff r (f2 * g2) := by
    intro f1 g1 f2 g2 hf hg r hr
    rw [ps_coeff_mul, ps_coeff_mul]
    refine sum_congr rfl fun i hi => by
      have hi' : i ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [hf i (by omega), hg (r - i) (by omega)]
  rw [map_sub, hmul_eq _ _ _ _ hP_eq hd2_eq n le_rfl, hmul_eq _ _ _ _ hd_eq hd_eq n le_rfl,
    <- map_sub, map_neg]
  conv_rhs => rw [sq]
  rw [hmul_eq _ _ _ _ (hmul_eq _ _ _ _ hP_eq hP_eq) hD_eq n le_rfl, <- map_neg]
  congr 1; ring

def alTermS (sh s w m : ℤ) (q : ℕ) : ℤ :=
  if s = 0 /\ m = 0 then 0
  else
    let b : ℤ := sh + 5 * (m * (3 * m + 1) / 2) + w * m
    let d : ℤ := 5 * m + s
    if 0 < d then
      if b ≤ (q : ℤ) /\ d ∣ ((q : ℤ) - b) then (if Even m then 1 else -1) else 0
    else
      let pd : ℤ := -d
      if b + pd ≤ (q : ℤ) /\ pd ∣ ((q : ℤ) - b) then -(if Even m then 1 else -1) else 0
def alTermdS (sh s w m : ℤ) (q : ℕ) : ℤ :=
  if s = 0 /\ m = 0 then 0
  else
    let b : ℤ := sh + 5 * (m * (3 * m + 1) / 2) + w * m
    let pd : ℤ := |5 * m + s|
    if pd = 0 then 0
    else if b + pd ≤ (q : ℤ) /\ pd ∣ ((q : ℤ) - b) then
      (if Even m then 1 else -1) * (((q : ℤ) - b) / pd)
    else 0
private lemma two_mul_pent_div_ra (m : ℤ) : 2 * (m * (3 * m + 1) / 2) = m * (3 * m + 1) := by
  rcases even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  . have : (k + k) * (3 * (k + k) + 1) = 2 * (k * (3 * (k + k) + 1)) := by ring
    rw [this, mul_ediv_cancel_left _ (by norm_num)]
  . have : (2 * k + 1) * (3 * (2 * k + 1) + 1) = 2 * ((2 * k + 1) * (3 * k + 2)) := by ring
    rw [this, mul_ediv_cancel_left _ (by norm_num)]
private lemma pent_quad_bound (sh s w m : ℤ) (q : ℕ)
    (hm : (q : ℤ) + |sh| + |s| + |w| + 5 < |m|) :
    (q : ℤ) < sh + 5 * (m * (3 * m + 1) / 2) + w * m := by
  have h2 := two_mul_pent_div_ra m
  have hsq : m * m = |m| * |m| := (abs_mul_abs_self m).symm
  have hwm : -(|w| * |m|) ≤ w * m := by
    have := neg_abs_le (w * m); rwa [abs_mul] at this
  have hsh : -|sh| ≤ sh := neg_abs_le sh
  have h5m : -|m| ≤ m := neg_abs_le m
  have hw_lt : |w| + 5 ≤ |m| := by linarith [natCast_nonneg q, abs_nonneg sh, abs_nonneg s]
  have hq_lt : (q : ℤ) + |sh| + 5 ≤ |m| := by linarith [abs_nonneg s, abs_nonneg w]
  have h1 : 2 * |w| * |m| + 10 * |m| ≤ 2 * (|m| * |m|) := by nlinarith [abs_nonneg m]
  have h2' : 2 * ((q : ℤ) + |sh|) + 10 ≤ 2 * |m| := by linarith
  have h3 : 5 * |m| ≤ |m| * |m| := by nlinarith [abs_nonneg m, abs_nonneg w]
  nlinarith [abs_nonneg m]
noncomputable def alSShift (sh s w : ℤ) : PS ℤ :=
  PowerSeries.mk fun q =>
    let B : ℤ := (q : ℤ) + |sh| + |s| + |w| + 5
    ∑ m ∈ Icc (-B) B, alTermS sh s w m q
noncomputable def aldSShift (sh s w : ℤ) : PS ℤ :=
  PowerSeries.mk fun q =>
    let B : ℤ := (q : ℤ) + |sh| + |s| + |w| + 5
    ∑ m ∈ Icc (-B) B, alTermdS sh s w m q
private lemma alSShift_coeff_eq_sum (sh s w : ℤ) (q : ℕ) (B : ℤ)
    (hB : (q : ℤ) + |sh| + |s| + |w| + 5 ≤ B) :
    PowerSeries.coeff q (alSShift sh s w) = ∑ m ∈ Icc (-B) B, alTermS sh s w m q := by
  rw [alSShift, coeff_mk]
  refine sum_subset (Icc_subset_Icc (by omega) hB) fun m _ hnot => ?_
  have hgt : (q : ℤ) + |sh| + |s| + |w| + 5 < |m| := by
    rw [mem_Icc] at hnot; rcases le_or_gt 0 m with hm | hm
    . rw [abs_of_nonneg hm]; omega
    . rw [abs_of_neg hm]; omega
  have hlt := pent_quad_bound sh s w m q hgt
  dsimp only [alTermS]
  by_cases h0 : s = 0 /\ m = 0
  . rw [if_pos h0]
  . rw [if_neg h0]
    by_cases hpos : 0 < 5 * m + s
    . rw [if_pos hpos, if_neg (fun h => by linarith [h.1])]
    . rw [if_neg hpos, if_neg (fun h => by linarith [h.1])]
private lemma aldSShift_coeff_eq_sum (sh s w : ℤ) (q : ℕ) (B : ℤ)
    (hB : (q : ℤ) + |sh| + |s| + |w| + 5 ≤ B) :
    PowerSeries.coeff q (aldSShift sh s w) = ∑ m ∈ Icc (-B) B, alTermdS sh s w m q := by
  rw [aldSShift, coeff_mk]
  refine sum_subset (Icc_subset_Icc (by omega) hB) fun m _ hnot => ?_
  have hgt : (q : ℤ) + |sh| + |s| + |w| + 5 < |m| := by
    rw [mem_Icc] at hnot; rcases le_or_gt 0 m with hm | hm
    . rw [abs_of_nonneg hm]; omega
    . rw [abs_of_neg hm]; omega
  have hlt := pent_quad_bound sh s w m q hgt
  dsimp only [alTermdS]
  by_cases h0 : s = 0 /\ m = 0
  . rw [if_pos h0]
  . rw [if_neg h0]
    by_cases hzero : |5 * m + s| = 0
    . rw [if_pos hzero]
    . rw [if_neg hzero, if_neg (fun h => by linarith [h.1, abs_nonneg (5 * m + s)])]
open scoped BigOperators
lemma scaleZ_shiftZ {K : Type*} [CommRing K] (c : Kˣ) (k : ℤ) (f : TS K) :
    scaleZ c (shiftZ k f) = shiftZ k (scaleZ c f) := by
  apply eq_iff; intro m d
  simp only [scaleZ_coeff, shiftZ_coeff]
lemma scaleZ_JDiv {K : Type*} [CommRing K] (c : Kˣ) (n : ℤ) :
    scaleZ c (JDiv (1 : Kˣ) n) = JDiv c n := by
  unfold JDiv
  rw [scaleZ_mul, scaleZ_monomial, scaleZ_shiftZ, scaleZ_JDiv0]
  simp only [one_zpow, val_one, mul_comm]
  rw [one_mul]
private lemma mapTheta_shiftZ' {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (k : ℤ) (f : TS K) :
    mapTheta φ (shiftZ k f) = shiftZ k (mapTheta φ f) := by
  apply eq_iff; intro m d; simp only [mapTheta_coeff, shiftZ_coeff]
lemma mapTheta_JDiv0 {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) :
    mapTheta φ (JDiv0 (1 : Kˣ)) = JDiv0 (1 : Lˣ) := by
  have h1 := congrArg (mapThetaHom φ) (one_sub_mul_JDiv0 (1 : Kˣ))
  rw [map_mul, map_sub, map_one] at h1
  change (1 - mapTheta φ (monomial 1 0 (1 : K))) * mapTheta φ (JDiv0 (1 : Kˣ)) =
    mapTheta φ (JProd (1 : Kˣ)) at h1
  rw [mapTheta_monomial, map_one, mapTheta_JProd, map_one] at h1
  have h2 := one_sub_mul_JDiv0 (1 : Lˣ)
  rw [val_one] at h2
  have hdiff : (1 - monomial 1 0 (1 : L)) * (mapTheta φ (JDiv0 (1 : Kˣ)) - JDiv0 (1 : Lˣ)) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  exact sub_eq_zero.1 (one_sub_monomial_mul_eq_zero (a := 1) (b := 0) (by norm_num) (1 : L) hdiff)
lemma mapTheta_JDiv {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (n : ℤ) :
    mapTheta φ (JDiv (1 : Kˣ) n) = JDiv (1 : Lˣ) n := by
  unfold JDiv
  simp only [one_zpow, val_one, mul_one]
  change mapThetaHom φ (monomial n (n * (n - 1) / 2) (if Even n then (1 : K) else -1) *
    shiftZ n (JDiv0 (1 : Kˣ))) = _
  rw [map_mul]
  change mapTheta φ (monomial n (n * (n - 1) / 2) _) * mapTheta φ (shiftZ n (JDiv0 (1 : Kˣ))) = _
  rw [mapTheta_monomial, mapTheta_shiftZ', mapTheta_JDiv0]
  by_cases h : Even n <;> simp [h]
private lemma laurentT_sign_mul_coeff (n e1 e2 c j : ℤ) :
    ((if Even n then (1 : LP ℤ) else -1) *
      (((laurentT ^ e1 : (LP ℤ)ˣ) : LP ℤ)) *
      (LaurentPolynomial.T e2 * (c : LP ℤ))).coeff j =
    if e1 + e2 = j then (if Even n then (1 : ℤ) else -1) * c else 0 := by
  rw [laurentT_zpow_val]
  have h1 : (AddMonoidAlgebra.single e1 (1 : ℤ) : LP ℤ) = LaurentPolynomial.T e1 := rfl
  have hc : (c : LP ℤ) = LaurentPolynomial.C c := by
    simp
  have hCT : ∀ (k r : ℤ), (LaurentPolynomial.C r * LaurentPolynomial.T k).coeff j = if k = j then r else 0 := fun k r => by
    change (AddMonoidAlgebra.single (0 : ℤ) r * AddMonoidAlgebra.single k (1 : ℤ)).coeff j = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_apply
  rw [h1, hc]
  by_cases he : Even n
  . rw [if_pos he, if_pos he, one_mul, one_mul]
    have hmul : LaurentPolynomial.T e1 * (LaurentPolynomial.T e2 * LaurentPolynomial.C c) =
        LaurentPolynomial.C c * LaurentPolynomial.T (e1 + e2) := by
      rw [<- mul_assoc, <- LaurentPolynomial.T_add, mul_comm]
    rw [hmul, hCT]
  . rw [if_neg he, if_neg he, neg_one_mul, neg_one_mul]
    have hmul : -LaurentPolynomial.T e1 * (LaurentPolynomial.T e2 * LaurentPolynomial.C c) =
        LaurentPolynomial.C (-c) * LaurentPolynomial.T (e1 + e2) := by
      rw [neg_mul, <- mul_assoc, <- LaurentPolynomial.T_add, mul_comm, <- neg_mul, <- map_neg]
    rw [hmul, hCT]
lemma JDiv_Tpow_coeff (a n m k : ℤ) :
    (JDiv (laurentT ^ a) n).coeff m k =
      LaurentPolynomial.T (a * m) * ((JDiv (1 : ℤˣ) n).coeff m k : LP ℤ) := by
  let φ : ℤ →+* LP ℤ := Int.castRingHom (LP ℤ)
  rw [<- scaleZ_JDiv (laurentT ^ a) n, <- mapTheta_JDiv φ n, scaleZ_coeff, mapTheta_coeff]
  change (((laurentT ^ a) ^ m : (LP ℤ)ˣ) : LP ℤ) * _ = _
  rw [<- zpow_mul, laurentT_zpow_val]; rfl
private lemma JDiv_support_sq_clean {K : Type*} [CommRing K] (c : Kˣ) (n m k : ℤ)
    (h : (JDiv c n).coeff m k ≠ 0) : m * m - n ≤ 2 * k := by
  have hsq := JDiv_support_sq c n m k h
  linarith
private lemma two_mul_pent_div' (n : ℤ) : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
  . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
    rw [this, mul_ediv_cancel_left _ (by norm_num)]
  . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
    rw [this, mul_ediv_cancel_left _ (by norm_num)]
lemma Bounded5_STilde_Tpow (a u : ℤ) :
    Bounded5 (STilde (laurentT ^ a) (laurentT ^ u) 1) := by
  intro r N
  let P : ℤ := |a + r| + |u + 5| + |N| + 10
  let M0 : ℤ := 2 * P + 5
  let N0 : ℤ := 2 * P + 5
  let K0 : ℤ := 5 * M0 * M0 + 15 * N0 * N0 + (|a| + |u| + |r| + |N| + 10) * (M0 + N0 + 1) + 20
  let S : Finset (ℤ × ℤ × ℤ) :=
    (Icc (-M0) M0) ×ˢ ((Icc (-K0) K0) ×ˢ (Icc (-K0) K0))
  refine S.finite_toSet.subset ?_
  rintro ⟨m, k, j⟩ ⟨hle, hne⟩
  dsimp only at hle hne
  let B : ℤ := |k| + |(1 : ℤ)| + 2
  have hst : (STilde (laurentT ^ a) (laurentT ^ u) 1).coeff m k =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : LP ℤ) else -1) *
          (((laurentT ^ u) ^ n : (LP ℤ)ˣ) : LP ℤ) *
          (JDiv (laurentT ^ a) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) := rfl
  rw [hst, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  have hex : ∃ n ∈ Icc (-B) B,
      (((if Even n then (1 : LP ℤ) else -1) *
          (((laurentT ^ u) ^ n : (LP ℤ)ˣ) : LP ℤ) *
          (JDiv (laurentT ^ a) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n))).coeff j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
  rcases hex with ⟨n, _, hn⟩
  rw [JDiv_Tpow_coeff a n m (k - n * (3 * n + 1) / 2 - 1 * n), <- zpow_mul, laurentT_sign_mul_coeff] at hn
  have hj_eq : j = u * n + a * m := by
    by_contra hne'; exact hn (if_neg (Ne.symm hne'))
  rw [if_pos hj_eq.symm] at hn
  have hjdiv_ne : (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 := by
    intro h0; exact hn (by rw [h0, mul_zero])
  have hsq := JDiv_support_sq_clean (1 : ℤˣ) n m (k - n * (3 * n + 1) / 2 - 1 * n) hjdiv_ne
  have hpent := two_mul_pent_div' n
  have hquad : 5 * m * m + 15 * n * n + 2 * (u + 5) * n + 2 * (a + r) * m ≤ 2 * N := by
    linarith
  have hcm : -(2 * |a + r| * |m|) ≤ 2 * (a + r) * m := by
    have := neg_abs_le (2 * (a + r) * m); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
  have hcn : -(2 * |u + 5| * |n|) ≤ 2 * (u + 5) * n := by
    have := neg_abs_le (2 * (u + 5) * n); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
  have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
  have hn2 : n * n = |n| * |n| := (abs_mul_abs_self n).symm
  have hcomp_m : -(|a + r| * |a + r|) ≤ 5 * |m| * |m| - 2 * |a + r| * |m| := by
    have : 0 ≤ (|m| - |a + r|) * (|m| - |a + r|) + 4 * |m| * |m| := by nlinarith [mul_self_nonneg (|m| - |a + r|), mul_self_nonneg |m|]
    linarith
  have hcomp_n : -(|u + 5| * |u + 5|) ≤ 15 * |n| * |n| - 2 * |u + 5| * |n| := by
    have : 0 ≤ (|n| - |u + 5|) * (|n| - |u + 5|) + 14 * |n| * |n| := by nlinarith [mul_self_nonneg (|n| - |u + 5|), mul_self_nonneg |n|]
    linarith
  have hquad_abs : 5 * |m| * |m| - 2 * |a + r| * |m| + (15 * |n| * |n| - 2 * |u + 5| * |n|) ≤ 2 * N := by
    have hm2' : 5 * m * m = 5 * |m| * |m| := by rw [mul_assoc, <- abs_mul_abs_self m, mul_assoc]
    have hn2' : 15 * n * n = 15 * |n| * |n| := by rw [mul_assoc, <- abs_mul_abs_self n, mul_assoc]
    linarith
  have hm_le : |m| ≤ M0 := by
    by_contra hgt; push Not at hgt
    have hP0 : 0 ≤ P := by dsimp [P]; linarith [abs_nonneg (a + r), abs_nonneg (u + 5), abs_nonneg N]
    have h1 : 5 * |m| * |m| - 2 * |a + r| * |m| ≤ 2 * N + |u + 5| * |u + 5| := by linarith
    have h2 : |m| * (5 * |m| - 2 * |a + r|) ≤ 2 * |N| + |u + 5| * |u + 5| := by
      have hfac : |m| * (5 * |m| - 2 * |a + r|) = 5 * |m| * |m| - 2 * |a + r| * |m| := by ring
      linarith [le_abs_self N]
    have h3 : 2 * P + 5 ≤ |m| := by dsimp [M0] at hgt; linarith
    have h4 : 8 * P + 25 ≤ 5 * |m| - 2 * |a + r| := by dsimp [P]; linarith [abs_nonneg (u + 5), abs_nonneg N]
    have h5 : (2 * P + 5) * (8 * P + 25) ≤ |m| * (5 * |m| - 2 * |a + r|) :=
      mul_le_mul h3 h4 (by linarith) (by linarith)
    have h6 : 2 * |N| + |u + 5| * |u + 5| ≤ 2 * P + P * P := by
      have hu : |u + 5| ≤ P := by dsimp [P]; linarith [abs_nonneg (a + r), abs_nonneg N]
      have hN' : |N| ≤ P := by dsimp [P]; linarith [abs_nonneg (a + r), abs_nonneg (u + 5)]
      have hsq : |u + 5| * |u + 5| ≤ P * P := mul_le_mul hu hu (abs_nonneg _) hP0
      linarith
    have hpoly : (2 * P + 5) * (8 * P + 25) - (2 * P + P * P) = 15 * (P * P) + 88 * P + 125 := by ring
    linarith [mul_self_nonneg P]
  have hn_le : |n| ≤ N0 := by
    by_contra hgt; push Not at hgt
    have hP0 : 0 ≤ P := by dsimp [P]; linarith [abs_nonneg (a + r), abs_nonneg (u + 5), abs_nonneg N]
    have h1 : 15 * |n| * |n| - 2 * |u + 5| * |n| ≤ 2 * N + |a + r| * |a + r| := by linarith
    have h2 : |n| * (15 * |n| - 2 * |u + 5|) ≤ 2 * |N| + |a + r| * |a + r| := by
      have hfac : |n| * (15 * |n| - 2 * |u + 5|) = 15 * |n| * |n| - 2 * |u + 5| * |n| := by ring
      linarith [le_abs_self N]
    have h3 : 2 * P + 5 ≤ |n| := by dsimp [N0] at hgt; linarith
    have h4 : 28 * P + 75 ≤ 15 * |n| - 2 * |u + 5| := by dsimp [P]; linarith [abs_nonneg (a + r), abs_nonneg N]
    have h5 : (2 * P + 5) * (28 * P + 75) ≤ |n| * (15 * |n| - 2 * |u + 5|) :=
      mul_le_mul h3 h4 (by linarith) (by linarith)
    have h6 : 2 * |N| + |a + r| * |a + r| ≤ 2 * P + P * P := by
      have ha' : |a + r| ≤ P := by dsimp [P]; linarith [abs_nonneg (u + 5), abs_nonneg N]
      have hN' : |N| ≤ P := by dsimp [P]; linarith [abs_nonneg (a + r), abs_nonneg (u + 5)]
      have hsq : |a + r| * |a + r| ≤ P * P := mul_le_mul ha' ha' (abs_nonneg _) hP0
      linarith
    have hpoly : (2 * P + 5) * (28 * P + 75) - (2 * P + P * P) = 55 * (P * P) + 288 * P + 375 := by ring
    linarith [mul_self_nonneg P]
  have hP0 : 0 ≤ P := by dsimp [P]; linarith [abs_nonneg (a + r), abs_nonneg (u + 5), abs_nonneg N]
  have hM0_nn : 0 ≤ M0 := by dsimp [M0]; linarith
  have hN0_nn : 0 ≤ N0 := by dsimp [N0]; linarith
  have hC_nn : 0 ≤ |a| + |u| + |r| + |N| + 10 := by linarith [abs_nonneg a, abs_nonneg u, abs_nonneg r, abs_nonneg N]
  have hj_le : |j| ≤ K0 := by
    rw [hj_eq]
    have h1 : |u * n + a * m| ≤ |u| * |n| + |a| * |m| := by
      have := abs_add_le (u * n) (a * m); rw [abs_mul, abs_mul] at this; exact this
    have h2 : |u| * |n| ≤ |u| * N0 := mul_le_mul_of_nonneg_left hn_le (abs_nonneg u)
    have h3 : |a| * |m| ≤ |a| * M0 := mul_le_mul_of_nonneg_left hm_le (abs_nonneg a)
    have h4 : |u| * N0 + |a| * M0 ≤ (|a| + |u| + |r| + |N| + 10) * (M0 + N0 + 1) := by
      have hdiff : (|a| + |u| + |r| + |N| + 10) * (M0 + N0 + 1) - (|u| * N0 + |a| * M0) =
          |u| * (M0 + 1) + |a| * (N0 + 1) + (|r| + |N| + 10) * (M0 + N0 + 1) := by ring
      have ha1 : 0 ≤ |u| * (M0 + 1) := mul_nonneg (abs_nonneg u) (by linarith)
      have ha2 : 0 ≤ |a| * (N0 + 1) := mul_nonneg (abs_nonneg a) (by linarith)
      have ha3 : 0 ≤ (|r| + |N| + 10) * (M0 + N0 + 1) := mul_nonneg (by linarith [abs_nonneg r, abs_nonneg N]) (by linarith)
      linarith
    have hM2 : 0 ≤ 5 * M0 * M0 := by have := mul_self_nonneg M0; linarith [show 5 * M0 * M0 = 5 * (M0 * M0) by ring]
    have hN2 : 0 ≤ 15 * N0 * N0 := by have := mul_self_nonneg N0; linarith [show 15 * N0 * N0 = 15 * (N0 * N0) by ring]
    dsimp [K0]; linarith
  have hk_lo : -K0 ≤ k := by
    have : 2 * k ≥ m * m + 3 * n * n + 2 * n := by linarith
    have hn_abs : -|n| ≤ n := neg_abs_le n
    have h1 : -(2 * N0) ≤ 2 * k := by linarith [mul_self_nonneg m, mul_self_nonneg n]
    have h2 : N0 ≤ (|a| + |u| + |r| + |N| + 10) * (M0 + N0 + 1) := by
      have hge1 : (1 : ℤ) ≤ |a| + |u| + |r| + |N| + 10 := by
        linarith [abs_nonneg a, abs_nonneg u, abs_nonneg r, abs_nonneg N]
      have := mul_le_mul hge1 (show N0 ≤ M0 + N0 + 1 by linarith) hN0_nn hC_nn
      linarith
    have hM2 : 0 ≤ 5 * M0 * M0 := by have := mul_self_nonneg M0; linarith [show 5 * M0 * M0 = 5 * (M0 * M0) by ring]
    have hN2 : 0 ≤ 15 * N0 * N0 := by have := mul_self_nonneg N0; linarith [show 15 * N0 * N0 = 15 * (N0 * N0) by ring]
    dsimp [K0]; linarith
  have hk_hi : k ≤ K0 := by
    have hrm : -( |r| * M0 ) ≤ r * m := by
      have h1 := neg_abs_le (r * m); rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hm_le (abs_nonneg r); linarith
    have h5k : 5 * k ≤ N - j - r * m := by linarith
    have hN' : N ≤ |N| := le_abs_self N
    have h5k2 : 5 * k ≤ |N| + (|u| * N0 + |a| * M0) + |r| * M0 := by
      have h1 : -j ≤ |j| := neg_le_abs j
      have h2 : |j| ≤ |u| * N0 + |a| * M0 := by
        rw [hj_eq]
        have hadd := abs_add_le (u * n) (a * m); rw [abs_mul, abs_mul] at hadd
        have hu := mul_le_mul_of_nonneg_left hn_le (abs_nonneg u)
        have ha := mul_le_mul_of_nonneg_left hm_le (abs_nonneg a)
        linarith
      linarith
    have h4 : |N| + (|u| * N0 + |a| * M0) + |r| * M0 ≤ (|a| + |u| + |r| + |N| + 10) * (M0 + N0 + 1) := by
      have hdiff : (|a| + |u| + |r| + |N| + 10) * (M0 + N0 + 1) - (|N| + (|u| * N0 + |a| * M0) + |r| * M0) =
          |u| * (M0 + 1) + |a| * (N0 + 1) + |r| * (N0 + 1) + |N| * (M0 + N0) + 10 * (M0 + N0 + 1) := by ring
      have ha1 : 0 ≤ |u| * (M0 + 1) := mul_nonneg (abs_nonneg u) (by linarith)
      have ha2 : 0 ≤ |a| * (N0 + 1) := mul_nonneg (abs_nonneg a) (by linarith)
      have ha3 : 0 ≤ |r| * (N0 + 1) := mul_nonneg (abs_nonneg r) (by linarith)
      have ha4 : 0 ≤ |N| * (M0 + N0) := mul_nonneg (abs_nonneg N) (by linarith)
      linarith
    have hM2 : 0 ≤ 5 * M0 * M0 := by have := mul_self_nonneg M0; linarith [show 5 * M0 * M0 = 5 * (M0 * M0) by ring]
    have hN2 : 0 ≤ 15 * N0 * N0 := by have := mul_self_nonneg N0; linarith [show 15 * N0 * N0 = 15 * (N0 * N0) by ring]
    have hK0_nn : 0 ≤ K0 := by dsimp [K0]; linarith
    dsimp [K0] at hK0_nn ⊢; linarith
  exact mem_coe.2 (mem_product.2 ⟨mem_Icc.2 (abs_le.1 hm_le),
    mem_product.2 ⟨mem_Icc.2 ⟨hk_lo, hk_hi⟩, mem_Icc.2 (abs_le.1 hj_le)⟩⟩)
lemma evalQ5_STilde_Tpow_coeff (a u m d B : ℤ) (hB : |d| + |a| + |u| + 10 ≤ B) :
    (evalQ5 (STilde (laurentT ^ a) (laurentT ^ u) 1) (Bounded5_STilde_Tpow a u)).coeff m d =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : ℤ) else -1) *
          (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) := by
  let K : ℤ := |d| + (|u| + |a| + 20) * (B + |m| + 2) + 3 * B * B + 20
  have hK_pos : 0 ≤ K := by
    have hB0 : 0 ≤ B := by linarith [abs_nonneg d, abs_nonneg a, abs_nonneg u]
    dsimp [K]
    nlinarith [abs_nonneg d, abs_nonneg u, abs_nonneg a, abs_nonneg m, mul_self_nonneg B]
  have hn_bound : ∀ k n : ℤ,
      (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 ->
      5 * k + u * n + a * m = d -> |n| ≤ B /\ |k| ≤ K := fun k n hnz h5 => by
    have hsq := JDiv_support_sq_clean (1 : ℤˣ) n m (k - n * (3 * n + 1) / 2 - 1 * n) hnz
    have hpent := two_mul_pent_div' n
    have hquad : 5 * m * m + 15 * n * n + 2 * (u + 5) * n + 2 * a * m ≤ 2 * d := by linarith
    have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
    have hn2 : n * n = |n| * |n| := (abs_mul_abs_self n).symm
    have hcm : -(2 * |a| * |m|) ≤ 2 * a * m := by
      have := neg_abs_le (2 * a * m); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
    have hcn : -(2 * |u + 5| * |n|) ≤ 2 * (u + 5) * n := by
      have := neg_abs_le (2 * (u + 5) * n); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
    have hcomp_m : -(|a| * |a|) ≤ 5 * |m| * |m| - 2 * |a| * |m| := by
      have : 0 ≤ (|m| - |a|) * (|m| - |a|) + 4 * |m| * |m| := by nlinarith [mul_self_nonneg (|m| - |a|), mul_self_nonneg |m|]
      linarith
    have hn_le : |n| ≤ B := by
      by_contra hgt; push Not at hgt
      have h1 : 15 * |n| * |n| - 2 * |u + 5| * |n| ≤ 2 * |d| + |a| * |a| := by linarith [le_abs_self d]
      have h2 : |u + 5| ≤ |u| + 5 := by linarith [abs_add_le u 5, show |(5 : ℤ)| = 5 by norm_num]
      have hB0 : 0 ≤ B := by linarith [abs_nonneg d, abs_nonneg a, abs_nonneg u]
      have h3 : 13 * B ≤ 15 * |n| - 2 * |u + 5| := by linarith [abs_nonneg d, abs_nonneg a]
      have h4 : B * (13 * B) ≤ |n| * (15 * |n| - 2 * |u + 5|) := by nlinarith
      have h5 : 2 * |d| + |a| * |a| ≤ 2 * B + B * B := by
        have hd' : |d| ≤ B := by linarith [abs_nonneg a, abs_nonneg u]
        have ha' : |a| ≤ B := by linarith [abs_nonneg d, abs_nonneg u]
        nlinarith [abs_nonneg a]
      have hB10 : 10 ≤ B := by linarith [abs_nonneg d, abs_nonneg a, abs_nonneg u]
      nlinarith
    have hk_le : |k| ≤ K := by
      have h1 : |5 * k| = |d - u * n - a * m| := by congr 1; omega
      have h2 : |5 * k| ≤ |d| + |u| * |n| + |a| * |m| := by
        rw [h1]
        have hsub1 : |d - u * n - a * m| ≤ |d - u * n| + |a * m| := abs_sub _ _
        have hsub2 : |d - u * n| ≤ |d| + |u * n| := abs_sub _ _
        rw [abs_mul] at hsub1
        rw [abs_mul] at hsub2
        linarith
      have h3 : 5 * |k| = |5 * k| := by rw [abs_mul]; norm_num
      have h4 : |u| * |n| ≤ |u| * B := mul_le_mul_of_nonneg_left hn_le (abs_nonneg u)
      have hB0 : 0 ≤ B := by linarith [abs_nonneg d, abs_nonneg a, abs_nonneg u]
      have h5 : |d| + |u| * B + |a| * |m| ≤ K := by
        dsimp [K]
        have hmul1 : |u| * B ≤ (|u| + |a| + 20) * (B + |m| + 2) := by
          nlinarith [abs_nonneg u, abs_nonneg a, abs_nonneg m]
        have hmul2 : |a| * |m| ≤ (|u| + |a| + 20) * (B + |m| + 2) := by
          nlinarith [abs_nonneg u, abs_nonneg a, abs_nonneg m]
        have hmul3 : |u| * B + |a| * |m| ≤ (|u| + |a| + 20) * (B + |m| + 2) := by
          nlinarith [abs_nonneg u, abs_nonneg a, abs_nonneg m]
        linarith [mul_self_nonneg B]
      linarith [abs_nonneg k]
    exact ⟨hn_le, hk_le⟩
  rw [evalQ5_coeff_eq_sum (Bounded5_STilde_Tpow a u) m d
    ((Icc (-K) K).image fun k => (k, d - 5 * k)) (fun k j hkj hne => by
      have hj_def : j = d - 5 * k := by omega
      subst hj_def
      let B' : ℤ := |k| + |(1 : ℤ)| + 2
      have hst : (STilde (laurentT ^ a) (laurentT ^ u) 1).coeff m k =
          ∑ n ∈ Icc (-B') B',
            (if Even n then (1 : LP ℤ) else -1) *
              (((laurentT ^ u) ^ n : (LP ℤ)ˣ) : LP ℤ) *
              (JDiv (laurentT ^ a) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) := rfl
      rw [hst, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
      have hex : ∃ n ∈ Icc (-B') B',
          (((if Even n then (1 : LP ℤ) else -1) *
              (((laurentT ^ u) ^ n : (LP ℤ)ˣ) : LP ℤ) *
              (JDiv (laurentT ^ a) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n))).coeff (d - 5 * k) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨n, _, hn⟩
      rw [JDiv_Tpow_coeff, <- zpow_mul, laurentT_sign_mul_coeff] at hn
      have h5 : 5 * k + u * n + a * m = d := by
        by_contra hne'; exact hn (if_neg (by omega))
      rw [if_pos (by omega)] at hn
      exact mem_image.2 ⟨k, mem_Icc.2 (abs_le.1 (hn_bound k n (fun h0 => hn (by rw [h0, mul_zero])) h5).2), rfl⟩),
    sum_image (by intro x _ y _ h; exact congrArg Prod.fst h)]
  have hclean : ∑ k ∈ Icc (-K) K,
        (if 5 * k + (d - 5 * k) = d then ((STilde (laurentT ^ a) (laurentT ^ u) 1).coeff m k).coeff (d - 5 * k) else 0) =
      ∑ k ∈ Icc (-K) K, ((STilde (laurentT ^ a) (laurentT ^ u) 1).coeff m k).coeff (d - 5 * k) :=
    sum_congr rfl fun k _ => if_pos (by ring)
  rw [hclean]
  let B2 : ℤ := K + B + 5
  have hB0 : 0 ≤ B := by linarith [abs_nonneg d, abs_nonneg a, abs_nonneg u]
  have hstep1 : ∀ k ∈ Icc (-K) K,
      ((STilde (laurentT ^ a) (laurentT ^ u) 1).coeff m k).coeff (d - 5 * k) =
      ∑ n ∈ Icc (-B2) B2,
        if u * n + a * m = d - 5 * k then
          (if Even n then (1 : ℤ) else -1) * (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n)
        else 0 := fun k hk => by
    have hk_abs : |k| ≤ K := abs_le.2 (mem_Icc.1 hk)
    rw [STilde_coeff_eq_sum (laurentT ^ a) (laurentT ^ u) 1 m k B2 (by dsimp [B2]; norm_num; linarith),
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun n _ => ?_
    rw [JDiv_Tpow_coeff, <- zpow_mul, laurentT_sign_mul_coeff]
  rw [sum_congr rfl hstep1, sum_comm]
  have htrim : ∑ n ∈ Icc (-B2) B2, ∑ k ∈ Icc (-K) K,
        (if u * n + a * m = d - 5 * k then
          (if Even n then (1 : ℤ) else -1) * (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n)
        else 0) =
      ∑ n ∈ Icc (-B) B, ∑ k ∈ Icc (-K) K,
        (if u * n + a * m = d - 5 * k then
          (if Even n then (1 : ℤ) else -1) * (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n)
        else 0) := by
    symm; refine sum_subset (Icc_subset_Icc (by dsimp [B2]; linarith) (by dsimp [B2]; linarith)) ?_
    intro n _ hnot
    refine sum_eq_zero fun k _ => ?_
    by_cases h5 : u * n + a * m = d - 5 * k
    . rw [if_pos h5]
      by_contra hne
      have hnz : (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      exact hnot (mem_Icc.2 (abs_le.1 (hn_bound k n hnz (by omega)).1))
    . exact if_neg h5
  rw [htrim]
  refine sum_congr rfl fun n hn => ?_
  have hn_abs : |n| ≤ B := abs_le.2 (mem_Icc.1 hn)
  rw [shiftZ_coeff]
  change _ = (if Even n then (1 : ℤ) else -1) *
      if (5 : ℤ) ∣ d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m then
        (JDiv (1 : ℤˣ) n).coeff m ((d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m) / 5)
      else 0
  by_cases hdvd : (5 : ℤ) ∣ d - u * n - a * m
  . rcases hdvd with ⟨k0, hk0⟩
    have hdvd2 : (5 : ℤ) ∣ d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m :=
      ⟨k0 - n * (3 * n + 1) / 2 - n, by linarith⟩
    rw [if_pos hdvd2]
    have hdiv : (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m) / 5 =
        k0 - n * (3 * n + 1) / 2 - 1 * n := by
      rw [show d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m =
          5 * (k0 - n * (3 * n + 1) / 2 - 1 * n) by linarith,
        mul_ediv_cancel_left _ (by norm_num)]
    rw [hdiv]
    have hk0_in : k0 ∈ Icc (-K) K := by
      refine mem_Icc.2 (abs_le.1 ?_)
      have h1 : 5 * |k0| = |d - u * n - a * m| := by rw [hk0, abs_mul]; norm_num
      have hsub1 : |d - u * n - a * m| ≤ |d - u * n| + |a * m| := abs_sub _ _
      have hsub2 : |d - u * n| ≤ |d| + |u * n| := abs_sub _ _
      rw [abs_mul] at hsub1; rw [abs_mul] at hsub2
      have h3 : |u| * |n| ≤ |u| * B := mul_le_mul_of_nonneg_left hn_abs (abs_nonneg u)
      have hdiff : (|u| + |a| + 20) * (B + |m| + 2) - (|u| * B + |a| * |m|) =
          |u| * (|m| + 2) + |a| * (B + 2) + 20 * (B + |m| + 2) := by ring
      have ha1 : 0 ≤ |u| * (|m| + 2) := mul_nonneg (abs_nonneg u) (by linarith [abs_nonneg m])
      have ha2 : 0 ≤ |a| * (B + 2) := mul_nonneg (abs_nonneg a) (by linarith)
      have ha3 : 0 ≤ 3 * B * B := by have := mul_self_nonneg B; linarith [show 3 * B * B = 3 * (B * B) by ring]
      dsimp [K]; linarith [abs_nonneg k0, abs_nonneg d, abs_nonneg m]
    rw [<- Finset.add_sum_erase _ _ hk0_in]
    have hzero : ∑ k ∈ (Icc (-K) K).erase k0,
        (if u * n + a * m = d - 5 * k then
          (if Even n then (1 : ℤ) else -1) * (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n)
        else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hne : k ≠ k0 := (Finset.mem_erase.1 hk).1
      exact if_neg (by omega)
    rw [hzero, add_zero, if_pos (by omega)]
  . have hndvd2 : ¬((5 : ℤ) ∣ d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m) := by
      rintro ⟨t, ht⟩; exact hdvd ⟨t + n * (3 * n + 1) / 2 + n, by linarith⟩
    rw [if_neg hndvd2, mul_zero]
    refine sum_eq_zero fun k _ => if_neg fun h => hdvd ⟨k, by linarith⟩
private def kernS (d r q : ℤ) : ℤ :=
  if 0 < d then (if r ≤ q /\ d ∣ q - r then 1 else 0)
  else (if r + (-d) ≤ q /\ (-d) ∣ q - r then -1 else 0)
private def kernD (d r q : ℤ) : ℤ :=
  if r + |d| ≤ q /\ |d| ∣ q - r then (q - r) / |d| else 0
private lemma kernS_rec (d r q : ℤ) (hd : d ≠ 0) :
    kernS d r q - kernS d r (q - d) = if r = q then 1 else 0 := by
  dsimp only [kernS]
  by_cases hpos : 0 < d
  . rw [if_pos hpos, if_pos hpos]
    have hdvd : d ∣ q - d - r ↔ d ∣ q - r := by
      rw [show q - d - r = (q - r) - d by ring]; exact dvd_sub_self_right
    by_cases hq : r = q
    . rw [if_pos hq, if_pos ⟨le_of_eq hq, by rw [hq, sub_self]; exact dvd_zero d⟩,
        if_neg (fun h => by linarith [h.1]), sub_zero]
    . rw [if_neg hq]
      by_cases hc : r ≤ q /\ d ∣ q - r
      . have hle : r ≤ q - d := by
          rcases hc.2 with ⟨t, ht⟩
          have hlt : r < q := lt_of_le_of_ne hc.1 hq
          have ht1 : 1 ≤ t := by
            by_contra h
            have : t ≤ 0 := by omega
            have : d * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            linarith
          have : d ≤ d * t := by have := mul_le_mul_of_nonneg_left ht1 (by omega : 0 ≤ d); linarith
          linarith
        rw [if_pos hc, if_pos ⟨hle, hdvd.2 hc.2⟩, sub_self]
      . rw [if_neg hc, if_neg (fun h => hc ⟨by linarith [h.1], hdvd.1 h.2⟩), sub_self]
  . have hneg : d < 0 := by omega
    rw [if_neg hpos, if_neg hpos]
    have hdvd : -d ∣ q - d - r ↔ -d ∣ q - r := by
      rw [show q - d - r = (q - r) + (-d) by ring]; exact dvd_add_self_right
    by_cases hq : r = q
    . rw [if_pos hq, if_neg (fun h => by linarith [h.1]),
        if_pos ⟨by linarith, by rw [hq, show q - d - q = -d by ring]⟩]; ring
    . rw [if_neg hq]
      by_cases hc : r ≤ q /\ -d ∣ q - r
      . have hle : r + -d ≤ q := by
          rcases hc.2 with ⟨t, ht⟩
          have hlt : r < q := lt_of_le_of_ne hc.1 hq
          have ht1 : 1 ≤ t := by
            by_contra h
            have : t ≤ 0 := by omega
            have : -d * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            linarith
          have : -d ≤ -d * t := by have := mul_le_mul_of_nonneg_left ht1 (by omega : 0 ≤ -d); linarith
          linarith
        rw [if_pos ⟨hle, hc.2⟩, if_pos ⟨by linarith [hc.1], hdvd.2 hc.2⟩, sub_self]
      . rw [if_neg (fun h => hc ⟨by linarith [h.1], h.2⟩), if_neg (fun h => hc ⟨by linarith [h.1], hdvd.1 h.2⟩), sub_self]
private lemma kernD_rec (d r q : ℤ) (hd : d ≠ 0) :
    kernD d r q - kernD d r (q - d) = kernS d r (q - d) := by
  dsimp only [kernD, kernS]
  by_cases hpos : 0 < d
  . rw [if_pos hpos, abs_of_pos hpos]
    have hdvd : d ∣ q - d - r ↔ d ∣ q - r := by
      rw [show q - d - r = (q - r) - d by ring]; exact dvd_sub_self_right
    by_cases hc : r ≤ q - d /\ d ∣ q - d - r
    . rw [if_pos ⟨by linarith [hc.1], hdvd.1 hc.2⟩, if_pos hc]
      by_cases hc2 : r + d ≤ q - d
      . rw [if_pos ⟨hc2, hc.2⟩]
        have hdiv : (q - r) / d = (q - d - r) / d + 1 := by
          rw [show q - r = (q - d - r) + d by ring, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hd]
        rw [hdiv]; ring
      . rw [if_neg (fun h => hc2 h.1), sub_zero]
        rcases hc.2 with ⟨t, ht⟩
        have ht0 : t = 0 := by
          have hle : t ≤ 0 := by
            by_contra h; have h1 : 1 ≤ t := by omega
            have : d ≤ d * t := by have := mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ d); linarith
            linarith
          have hge : 0 ≤ t := by
            by_contra h; have h1 : t ≤ -1 := by omega
            have : d * t ≤ -d := by have := mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ d); linarith
            linarith
          omega
        rw [ht0, mul_zero] at ht
        rw [show q - r = d by linarith, Int.ediv_self hd]
    . rw [if_neg (fun h => hc ⟨by linarith [h.1], hdvd.2 h.2⟩), if_neg (fun h => hc ⟨by linarith [h.1], h.2⟩),
        if_neg hc, sub_self]
  . have hneg : d < 0 := by omega
    rw [if_neg hpos, abs_of_neg hneg]
    have hdvd : -d ∣ q - d - r ↔ -d ∣ q - r := by
      rw [show q - d - r = (q - r) + (-d) by ring]; exact dvd_add_self_right
    by_cases hc : r + -d ≤ q - d /\ -d ∣ q - d - r
    . rw [if_pos hc, if_pos hc]
      by_cases hq : r = q
      . rw [if_neg (fun h => by linarith [h.1]), zero_sub,
          show q - d - r = -d by linarith, Int.ediv_self (by omega)]
      . have hle : r + -d ≤ q := by
          rcases hdvd.1 hc.2 with ⟨t, ht⟩
          have hlt : r < q := lt_of_le_of_ne (by linarith [hc.1]) hq
          have ht1 : 1 ≤ t := by
            by_contra h; have : t ≤ 0 := by omega
            have : -d * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            linarith
          have : -d ≤ -d * t := by have := mul_le_mul_of_nonneg_left ht1 (by omega : 0 ≤ -d); linarith
          linarith
        rw [if_pos ⟨hle, hdvd.1 hc.2⟩]
        have hdiv : (q - d - r) / -d = (q - r) / -d + 1 := by
          rw [show q - d - r = (q - r) + (-d) by ring, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self (by omega)]
        rw [hdiv]; ring
    . rw [if_neg (fun h => hc ⟨by linarith [h.1], hdvd.2 h.2⟩), if_neg hc, if_neg hc, sub_self]
private lemma shift_eq_zero_of_vanish (d : ℤ) (hd : d ≠ 0) (Δ : ℤ -> ℤ)
    (hper : ∀ q, Δ q = Δ (q - d)) (hvan : ∃ L : ℤ, ∀ q ≤ L, Δ q = 0) :
    ∀ q, Δ q = 0 := by
  rcases hvan with ⟨L, hL⟩
  intro q
  have hstep : ∀ k : ℕ, Δ q = Δ (q - (k : ℤ) * |d|) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, show q - ((k + 1 : ℕ) : ℤ) * |d| = (q - (k : ℤ) * |d|) - |d| by push_cast; ring]
      by_cases hpos : 0 < d
      . rw [abs_of_pos hpos]; exact hper _
      . have hneg : d < 0 := by omega
        rw [abs_of_neg hneg]
        have h1 := hper (q - (k : ℤ) * (-d) + d)
        rw [show q - (k : ℤ) * (-d) + d - d = q - (k : ℤ) * (-d) by ring] at h1
        rw [<- h1]; congr 1; ring
  let k : ℕ := (max 0 (q - L)).toNat
  rw [hstep k]; apply hL
  have hk : (q - L) ≤ (k : ℤ) := by dsimp [k]; omega
  have hd1 : 1 ≤ |d| := abs_pos.2 hd
  have : (k : ℤ) ≤ (k : ℤ) * |d| := by nlinarith [natCast_nonneg k]
  linarith
private lemma eval_telescope_S (d : ℤ) (hd : d ≠ 0) (M : ℤ) (c j : ℤ -> ℤ)
    (hrec : ∀ q, c q - c (q - d) = j q)
    (hvan_c : ∃ L : ℤ, ∀ q ≤ L, c q = 0)
    (hvan_j : ∀ r, r < M -> j r = 0) :
    ∀ q B : ℤ, max q (q + |d|) ≤ B ->
      c q = ∑ r ∈ Icc M B, j r * kernS d r q := by
  have hda : 0 ≤ |d| := abs_nonneg d
  have hdp : 0 < |d| := abs_pos.2 hd
  have hind : ∀ q B1 B2 : ℤ, max q (q + |d|) ≤ B1 -> max q (q + |d|) ≤ B2 ->
      ∑ r ∈ Icc M B1, j r * kernS d r q = ∑ r ∈ Icc M B2, j r * kernS d r q := by
    intro q B1 B2 h1 h2
    have hsub : ∀ B : ℤ, max q (q + |d|) ≤ B ->
        ∑ r ∈ Icc M B, j r * kernS d r q = ∑ r ∈ Icc M q, j r * kernS d r q := by
      intro B hB
      symm; refine sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot => ?_
      have hgt : q < r := by rw [mem_Icc] at hr hnot; omega
      dsimp only [kernS]
      by_cases hp : 0 < d
      . rw [if_pos hp, if_neg (fun h => by linarith [h.1]), mul_zero]
      . rw [if_neg hp, if_neg (fun h => by linarith [h.1]), mul_zero]
    rw [hsub B1 h1, hsub B2 h2]
  let F : ℤ -> ℤ := fun q => ∑ r ∈ Icc M q, j r * kernS d r q
  have hF_rec : ∀ q, F q - F (q - d) = j q := fun q => by
    let B : ℤ := max q (q - d) + |d| + 1
    have hB_q : q ≤ B := by dsimp [B]; linarith [le_max_left q (q - d), abs_nonneg d]
    have hB_qd : q - d ≤ B := by dsimp [B]; linarith [le_max_right q (q - d), abs_nonneg d]
    have hq1 : F q = ∑ r ∈ Icc M B, j r * kernS d r q := by
      dsimp only [F]
      refine sum_subset (Finset.Icc_subset_Icc_right hB_q) fun r hr hnot => ?_
      have hgt : q < r := by rw [mem_Icc] at hr hnot; omega
      have hk0 : kernS d r q = 0 := by dsimp only [kernS]; split_ifs <;> first | rfl | omega
      rw [hk0, mul_zero]
    have hq2 : F (q - d) = ∑ r ∈ Icc M B, j r * kernS d r (q - d) := by
      dsimp only [F]
      refine sum_subset (Finset.Icc_subset_Icc_right hB_qd) fun r hr hnot => ?_
      have hgt : q - d < r := by rw [mem_Icc] at hr hnot; omega
      have hk0 : kernS d r (q - d) = 0 := by dsimp only [kernS]; split_ifs <;> first | rfl | omega
      rw [hk0, mul_zero]
    rw [hq1, hq2, <- sum_sub_distrib]
    have hterm : ∀ r ∈ Icc M B, j r * kernS d r q - j r * kernS d r (q - d) = if r = q then j q else 0 := fun r _ => by
      rw [<- mul_sub, kernS_rec d r q hd]; split_ifs with h <;> simp [h]
    rw [sum_congr rfl hterm]
    by_cases hMq : M ≤ q
    . rw [Finset.sum_ite_eq' (Icc M B) q (fun _ => j q), if_pos (mem_Icc.2 ⟨hMq, hB_q⟩)]
    . rw [Finset.sum_ite_eq' (Icc M B) q (fun _ => j q), if_neg (fun h => hMq (mem_Icc.1 h).1)]
      exact (hvan_j q (by omega)).symm
  have hF_van : ∃ L : ℤ, ∀ q ≤ L, F q = 0 := ⟨M - 1, fun q hq => by
    dsimp only [F]; rw [Finset.Icc_eq_empty (by omega), sum_empty]⟩
  have hΔ : ∀ q, c q - F q = 0 := shift_eq_zero_of_vanish d hd (fun q => c q - F q)
    (fun q => by have h1 := hrec q; have h2 := hF_rec q; linarith)
    (by rcases hvan_c with ⟨L1, hL1⟩; rcases hF_van with ⟨L2, hL2⟩
        exact ⟨min L1 L2, fun q hq => by rw [hL1 q (le_trans hq (min_le_left _ _)), hL2 q (le_trans hq (min_le_right _ _)), sub_self]⟩)
  intro q B hB
  have hcq : c q = F q := sub_eq_zero.1 (hΔ q)
  rw [hcq]; dsimp only [F]
  refine sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot => ?_
  have hgt : q < r := by rw [mem_Icc] at hr hnot; omega
  have hk0 : kernS d r q = 0 := by dsimp only [kernS]; split_ifs <;> first | rfl | omega
  rw [hk0, mul_zero]
private lemma eval_telescope_D (d a : ℤ) (hd : d ≠ 0) (M : ℤ) (c c₁ j j₁ : ℤ -> ℤ)
    (hrec : ∀ q, c q - c (q - d) = j q)
    (hrec1 : ∀ q, c₁ q - c₁ (q - d) = j₁ q + a * c (q - d))
    (hvan_c : ∃ L : ℤ, ∀ q ≤ L, c q = 0)
    (hvan_c1 : ∃ L : ℤ, ∀ q ≤ L, c₁ q = 0)
    (hvan_j : ∀ r, r < M -> j r = 0)
    (hvan_j1 : ∀ r, r < M -> j₁ r = 0) :
    ∀ q B : ℤ, max q (q + |d|) ≤ B ->
      c₁ q = ∑ r ∈ Icc M B, (j₁ r * kernS d r q + a * j r * kernD d r q) := by
  have hda : 0 ≤ |d| := abs_nonneg d
  have hdp : 0 < |d| := abs_pos.2 hd
  have hc_eq := eval_telescope_S d hd M c j hrec hvan_c hvan_j
  let F : ℤ -> ℤ := fun q => ∑ r ∈ Icc M q, (j₁ r * kernS d r q + a * j r * kernD d r q)
  have hF_rec : ∀ q, F q - F (q - d) = j₁ q + a * c (q - d) := fun q => by
    let B : ℤ := max q (q - d) + |d| + 1
    have hB_q : q ≤ B := by dsimp [B]; linarith [le_max_left q (q - d), abs_nonneg d]
    have hB_qd : q - d ≤ B := by dsimp [B]; linarith [le_max_right q (q - d), abs_nonneg d]
    have hB_qdd : max (q - d) (q - d + |d|) ≤ B := by
      dsimp [B]; exact max_le (by linarith [le_max_right q (q - d), abs_nonneg d]) (by linarith [le_max_right q (q - d)])
    have hq1 : F q = ∑ r ∈ Icc M B, (j₁ r * kernS d r q + a * j r * kernD d r q) := by
      dsimp only [F]
      refine sum_subset (Finset.Icc_subset_Icc_right hB_q) fun r hr hnot => ?_
      have hgt : q < r := by rw [mem_Icc] at hr hnot; omega
      have hkS0 : kernS d r q = 0 := by dsimp only [kernS]; split_ifs <;> first | rfl | omega
      have hkD0 : kernD d r q = 0 := by dsimp only [kernD]; split_ifs <;> first | rfl | omega
      rw [hkS0, hkD0]; ring
    have hq2 : F (q - d) = ∑ r ∈ Icc M B, (j₁ r * kernS d r (q - d) + a * j r * kernD d r (q - d)) := by
      dsimp only [F]
      refine sum_subset (Finset.Icc_subset_Icc_right hB_qd) fun r hr hnot => ?_
      have hgt : q - d < r := by rw [mem_Icc] at hr hnot; omega
      have hkS0 : kernS d r (q - d) = 0 := by dsimp only [kernS]; split_ifs <;> first | rfl | omega
      have hkD0 : kernD d r (q - d) = 0 := by dsimp only [kernD]; split_ifs <;> first | rfl | omega
      rw [hkS0, hkD0]; ring
    rw [hq1, hq2, <- sum_sub_distrib, hc_eq (q - d) B hB_qdd, mul_sum]
    have hterm : ∀ r ∈ Icc M B,
        (j₁ r * kernS d r q + a * j r * kernD d r q) - (j₁ r * kernS d r (q - d) + a * j r * kernD d r (q - d)) =
        (if r = q then j₁ q else 0) + a * (j r * kernS d r (q - d)) := fun r _ => by
      have hs := kernS_rec d r q hd
      have hd' := kernD_rec d r q hd
      by_cases hrq : r = q
      . rw [if_pos hrq] at hs ⊢; subst hrq; linear_combination j₁ r * hs + a * j r * hd'
      . rw [if_neg hrq] at hs ⊢; linear_combination j₁ r * hs + a * j r * hd'
    rw [sum_congr rfl hterm, sum_add_distrib]
    congr 1
    by_cases hMq : M ≤ q
    . rw [Finset.sum_ite_eq' (Icc M B) q (fun _ => j₁ q), if_pos (mem_Icc.2 ⟨hMq, hB_q⟩)]
    . rw [Finset.sum_ite_eq' (Icc M B) q (fun _ => j₁ q), if_neg (fun h => hMq (mem_Icc.1 h).1)]
      exact (hvan_j1 q (by omega)).symm
  have hF_van : ∃ L : ℤ, ∀ q ≤ L, F q = 0 := ⟨M - 1, fun q hq => by
    dsimp only [F]; rw [Finset.Icc_eq_empty (by omega), sum_empty]⟩
  have hΔ : ∀ q, c₁ q - F q = 0 := shift_eq_zero_of_vanish d hd (fun q => c₁ q - F q)
    (fun q => by have h1 := hrec1 q; have h2 := hF_rec q; linarith)
    (by rcases hvan_c1 with ⟨L1, hL1⟩; rcases hF_van with ⟨L2, hL2⟩
        exact ⟨min L1 L2, fun q hq => by rw [hL1 q (le_trans hq (min_le_left _ _)), hL2 q (le_trans hq (min_le_right _ _)), sub_self]⟩)
  intro q B hB
  have hcq : c₁ q = F q := sub_eq_zero.1 (hΔ q)
  rw [hcq]; dsimp only [F]
  refine sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot => ?_
  have hgt : q < r := by rw [mem_Icc] at hr hnot; omega
  have hkS0 : kernS d r q = 0 := by dsimp only [kernS]; split_ifs <;> first | rfl | omega
  have hkD0 : kernD d r q = 0 := by dsimp only [kernD]; split_ifs <;> first | rfl | omega
  rw [hkS0, hkD0]; ring
private lemma evalZCoeff_monomial_mul' (a d : ℤ) (F : TS ℤ) (q : ℤ) :
    evalZCoeff (1 : ℤˣ) 0 (monomial a d (1 : ℤ) * F) q = evalZCoeff (1 : ℤˣ) 0 F (q - d) := by
  classical
  let S1 := ((monomial a d (1 : ℤ) * F).finite_below 0 q).toFinset.image Prod.fst
  let S2 := (F.finite_below 0 (q - d)).toFinset.image Prod.fst
  let S := S2 ∪ S1.image (· - a)
  rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 (monomial a d 1 * F) q (S.image (· + a)) (fun m hm =>
    mem_image.2 ⟨m - a, mem_union_right _ (mem_image.2 ⟨m,
      mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩, rfl⟩), sub_add_cancel m a⟩),
    evalZCoeff_eq_sum (1 : ℤˣ) 0 F (q - d) S (fun m hm =>
    mem_union_left _ (mem_image.2 ⟨(m, q - d),
      (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩)),
    sum_image (by intro x _ y _ h; dsimp at h; omega)]
  refine sum_congr rfl fun m _ => ?_
  simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, monomial_mul_coeff, add_sub_cancel_right, one_mul]
private lemma evalZCoeff_one_sub_mul (d : ℤ) (F : TS ℤ) (q : ℤ) :
    evalZCoeff (1 : ℤˣ) 0 ((1 - monomial 1 d (1 : ℤ)) * F) q =
      evalZCoeff (1 : ℤˣ) 0 F q - evalZCoeff (1 : ℤˣ) 0 F (q - d) := by
  rw [sub_mul, one_mul, evalZCoeff_sub, evalZCoeff_monomial_mul']
private lemma evalZCoeff_vanish_below (F : TS ℤ) :
    ∃ L : ℤ, ∀ q ≤ L, evalZCoeff (1 : ℤˣ) 0 F q = 0 := by
  classical
  let S := (F.finite_below 0 0).toFinset
  by_cases hne : S.Nonempty
  . have ⟨p0, hp0⟩ := hne
    have hinf_le : S.inf' hne Prod.snd ≤ 0 := by
      have h1 := Finset.inf'_le Prod.snd hp0
      have h2 : p0.2 ≤ 0 := by have := ((mtf _).1 hp0).1; omega
      linarith
    refine ⟨S.inf' hne Prod.snd - 1, fun q hq => ?_⟩
    rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 F q ∅ (fun m hm => by
      exfalso
      have hmem : (m, q) ∈ S := (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩
      have hle := Finset.inf'_le Prod.snd hmem
      dsimp at hle; omega)]
    simp
  . refine ⟨0, fun q hq => ?_⟩
    rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 F q ∅ (fun m hm => by
      exfalso
      have hmem : (m, q) ∈ S := (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩
      exact hne ⟨(m, q), hmem⟩)]
    simp
private lemma deltaZ_one' {K : Type*} [CommRing K] : deltaZ (1 : TS K) = 0 := by
  apply eq_iff; intro m d
  change (m : K) * (if m = 0 /\ d = 0 then (1 : K) else 0) = 0
  split_ifs with h <;> simp [h]
private lemma two_eq_C_two : (2 : TS ℤ) = C (2 : ℤ) := by
  rw [show (2 : TS ℤ) = 1 + 1 by norm_num]
  apply eq_iff; intro m d
  rw [add_coeff]
  change (if m = 0 /\ d = 0 then (1 : ℤ) else 0) + (if m = 0 /\ d = 0 then 1 else 0) =
    if m = 0 /\ d = 0 then 2 else 0
  split_ifs <;> norm_num
private lemma evalZCoeff_C_mul' (c : ℤ) (f : TS ℤ) (q : ℤ) :
    evalZCoeff (1 : ℤˣ) 0 (C c * f) q = c * evalZCoeff (1 : ℤˣ) 0 f q := by
  classical
  let S1 := ((C c * f).finite_below 0 q).toFinset.image Prod.fst
  let S2 := (f.finite_below 0 q).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 (C c * f) q (S1 ∪ S2) (fun m hm =>
    mem_union_left _ (mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩)),
    evalZCoeff_eq_sum (1 : ℤˣ) 0 f q (S1 ∪ S2) (fun m hm =>
    mem_union_right _ (mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩)),
    mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, C_mul_coeff]
private lemma one_eq_embedPS_one : (1 : TS ℤ) = embedPS (1 : PS ℤ) := by
  apply eq_iff; intro m d
  rw [embedPS_coeff]
  change (if m = 0 /\ d = 0 then (1 : ℤ) else 0) = _
  by_cases h : m = 0 /\ d = 0
  . rw [if_pos h, if_pos ⟨h.1, by omega⟩, h.2]; simp
  . rw [if_neg h]; split_ifs with h2
    . rw [coeff_one, if_neg (by omega)]
    . rfl
private lemma flipZ_flipZ' (f : TS ℤ) : flipZ (flipZ f) = f := by
  apply eq_iff; intro m d; simp [flipZ_coeff]
private lemma flipZ_sub' (f g : TS ℤ) : flipZ (f - g) = flipZ f - flipZ g := by
  apply eq_iff; intro m d; simp [flipZ_coeff, sub_coeff]
private lemma substQ5Hom_embedPS (p : PS ℤ) :
    substQ5Hom (embedPS p) = embedPS (psPow 5 p) := by
  apply eq_iff; intro m d
  change (if (5 : ℤ) ∣ d then (embedPS p).coeff m (d / 5) else 0) = (embedPS (psPow 5 p)).coeff m d
  rw [embedPS_coeff, embedPS_coeff, psPow_coeff]
  by_cases h5 : (5 : ℤ) ∣ d
  . rw [if_pos h5]; rcases h5 with ⟨q, rfl⟩
    rw [mul_ediv_cancel_left _ (by norm_num)]
    by_cases hm : m = 0
    . subst hm; by_cases hq0 : 0 ≤ q
      . have h5n : 5 ∣ (5 * q).toNat := ⟨q.toNat, by omega⟩
        rw [if_pos ⟨rfl, hq0⟩, if_pos ⟨rfl, by omega⟩, if_pos h5n]
        congr 1; rw [show (5 * q).toNat = 5 * q.toNat by omega, Nat.mul_div_cancel_left _ (by omega)]
      . rw [if_neg (by omega), if_neg (by omega)]
    . rw [if_neg (by tauto), if_neg (by tauto)]
  . rw [if_neg h5]
    by_cases hm : m = 0 /\ 0 ≤ d
    . rw [if_pos hm, if_neg (fun h => h5 (by rcases h with ⟨t, ht⟩; exact ⟨(t : ℤ), by omega⟩))]
    . rw [if_neg hm]
private lemma evalZCoeff_shift_JDiv (a n : ℤ) (hd : 5 * n + a ≠ 0) (M : ℤ)
    (hvanJ : ∀ r, r < M -> evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) r = 0)
    (hvanDJ : ∀ r, r < M -> evalZCoeff (1 : ℤˣ) 0 (deltaZ (shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))) r = 0) :
    (∀ q B : ℤ, max q (q + |5 * n + a|) ≤ B ->
      evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))) q =
        ∑ r ∈ Icc M B,
          evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) r * kernS (5 * n + a) r q) /\
    (∀ q B : ℤ, max q (q + |5 * n + a|) ≤ B ->
      evalZCoeff (1 : ℤˣ) 0 (deltaZ (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n)))) q =
        ∑ r ∈ Icc M B,
          (evalZCoeff (1 : ℤˣ) 0 (deltaZ (shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))) r * kernS (5 * n + a) r q +
           evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) r * kernD (5 * n + a) r q)) := by
  let F := shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))
  let J := shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))
  have hrel : (1 - monomial 1 (5 * n + a) (1 : ℤ)) * F = J := by
    have h1 := congrArg (fun g => shiftZ a (substQ5Hom g)) (one_sub_mul_JDiv (1 : ℤˣ) n)
    rw [map_mul, map_sub, map_one, shiftZ_mul, shiftZ_sub, shiftZ_one] at h1
    change (1 - shiftZ a (substQTheta 5 (by omega) (monomial 1 n (1 : ℤ)))) * F = J at h1
    rw [substQTheta_monomial, shiftZ_monomial, mul_one] at h1
    simpa only [show ((5 : ℕ) : ℤ) = 5 by rfl] using h1
  have hrec : ∀ q, evalZCoeff (1 : ℤˣ) 0 F q - evalZCoeff (1 : ℤˣ) 0 F (q - (5 * n + a)) = evalZCoeff (1 : ℤˣ) 0 J q := by
    intro q; rw [<- evalZCoeff_one_sub_mul, hrel]
  have hd_rel : (1 - monomial 1 (5 * n + a) (1 : ℤ)) * deltaZ F = deltaZ J + monomial 1 (5 * n + a) 1 * F := by
    have h1 := congrArg deltaZ hrel
    rw [deltaZ_mul, deltaZ_sub, deltaZ_one', deltaZ_monomial, cast_one, one_mul, zero_sub, neg_mul] at h1
    linear_combination h1
  have hrec1 : ∀ q, evalZCoeff (1 : ℤˣ) 0 (deltaZ F) q - evalZCoeff (1 : ℤˣ) 0 (deltaZ F) (q - (5 * n + a)) =
      evalZCoeff (1 : ℤˣ) 0 (deltaZ J) q + 1 * evalZCoeff (1 : ℤˣ) 0 F (q - (5 * n + a)) := by
    intro q; rw [<- evalZCoeff_one_sub_mul, hd_rel, evalZCoeff_add, evalZCoeff_monomial_mul', one_mul]
  refine ⟨eval_telescope_S (5 * n + a) hd M _ _ hrec (evalZCoeff_vanish_below F) hvanJ, ?_⟩
  intro q B hB
  simpa only [one_mul] using eval_telescope_D (5 * n + a) 1 hd M _ _ _ _ hrec hrec1
    (evalZCoeff_vanish_below F) (evalZCoeff_vanish_below (deltaZ F)) hvanJ hvanDJ q B hB
private lemma evalZCoeff_JDiv_a0_ne (n : ℤ) (hn : n ≠ 0)
    (hJ0 : ∀ r, evalZCoeff (1 : ℤˣ) 0 (substQ5Hom (JProd (1 : ℤˣ))) r = 0)
    (hdJ0 : ∀ r, r < 0 -> evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) r = 0)
    (hd2J0 : ∀ r, r < 0 -> evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JProd (1 : ℤˣ))))) r = 0) :
    (∀ q, evalZCoeff (1 : ℤˣ) 0 (substQ5Hom (JDiv (1 : ℤˣ) n)) q = 0) /\
    (∀ q B : ℤ, max q (q + |5 * n|) ≤ B ->
      evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JDiv (1 : ℤˣ) n))) q =
        ∑ r ∈ Icc 0 B,
          evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) r * kernS (5 * n) r q) /\
    (∀ q B : ℤ, max q (q + |5 * n|) ≤ B ->
      evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JDiv (1 : ℤˣ) n)))) q =
        ∑ r ∈ Icc 0 B,
          (evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JProd (1 : ℤˣ))))) r * kernS (5 * n) r q +
           2 * evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) r * kernD (5 * n) r q)) := by
  let F := substQ5Hom (JDiv (1 : ℤˣ) n)
  let J := substQ5Hom (JProd (1 : ℤˣ))
  have hd : 5 * n ≠ 0 := by omega
  have hrel : (1 - monomial 1 (5 * n) (1 : ℤ)) * F = J := by
    have h1 := congrArg substQ5Hom (one_sub_mul_JDiv (1 : ℤˣ) n)
    rw [map_mul, map_sub, map_one] at h1
    change (1 - substQTheta 5 (by omega) (monomial 1 n (1 : ℤ))) * F = J at h1
    rw [substQTheta_monomial] at h1
    simpa only [show ((5 : ℕ) : ℤ) = 5 by rfl] using h1
  have hF0 : ∀ q, evalZCoeff (1 : ℤˣ) 0 F q = 0 := by
    refine shift_eq_zero_of_vanish (5 * n) hd _ (fun q => ?_) (evalZCoeff_vanish_below F)
    have h1 := congrArg (fun g => evalZCoeff (1 : ℤˣ) 0 g q) hrel
    rw [evalZCoeff_one_sub_mul, hJ0 q] at h1; linarith
  have hd1_rel : (1 - monomial 1 (5 * n) (1 : ℤ)) * deltaZ F = deltaZ J + monomial 1 (5 * n) 1 * F := by
    have h1 := congrArg deltaZ hrel
    rw [deltaZ_mul, deltaZ_sub, deltaZ_one', deltaZ_monomial, cast_one, one_mul, zero_sub, neg_mul] at h1
    linear_combination h1
  have hrec1 : ∀ q, evalZCoeff (1 : ℤˣ) 0 (deltaZ F) q - evalZCoeff (1 : ℤˣ) 0 (deltaZ F) (q - 5 * n) =
      evalZCoeff (1 : ℤˣ) 0 (deltaZ J) q := by
    intro q; rw [<- evalZCoeff_one_sub_mul, hd1_rel, evalZCoeff_add, evalZCoeff_monomial_mul', hF0, add_zero]
  have hd2_rel : (1 - monomial 1 (5 * n) (1 : ℤ)) * deltaZ (deltaZ F) =
      deltaZ (deltaZ J) + 2 * (monomial 1 (5 * n) 1 * deltaZ F) + monomial 1 (5 * n) 1 * F := by
    have h1 := congrArg deltaZ hd1_rel
    rw [deltaZ_mul, deltaZ_sub, deltaZ_one', deltaZ_monomial, cast_one, one_mul, zero_sub, neg_mul,
      deltaZ_add, deltaZ_mul, deltaZ_monomial, cast_one, one_mul] at h1
    linear_combination h1
  have hrec2 : ∀ q, evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ F)) q - evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ F)) (q - 5 * n) =
      evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ J)) q + 2 * evalZCoeff (1 : ℤˣ) 0 (deltaZ F) (q - 5 * n) := by
    intro q
    rw [<- evalZCoeff_one_sub_mul, hd2_rel, evalZCoeff_add, evalZCoeff_add,
      evalZCoeff_monomial_mul', hF0, add_zero, two_eq_C_two,
      evalZCoeff_C_mul', evalZCoeff_monomial_mul']
  exact ⟨hF0,
    eval_telescope_S (5 * n) hd 0 _ _ hrec1 (evalZCoeff_vanish_below (deltaZ F)) hdJ0,
    eval_telescope_D (5 * n) 2 hd 0 _ _ _ _ hrec1 hrec2
      (evalZCoeff_vanish_below (deltaZ F)) (evalZCoeff_vanish_below (deltaZ (deltaZ F))) hdJ0 hd2J0⟩
private lemma deltaZ_flipZ {K : Type*} [CommRing K] (f : TS K) :
    deltaZ (flipZ f) = -flipZ (deltaZ f) := by
  apply eq_iff; intro m d; simp only [deltaZ_coeff, neg_coeff, flipZ_coeff]; push_cast; ring
private lemma deltaZ_substQ5Hom (f : TS ℤ) :
    deltaZ (substQ5Hom f) = substQ5Hom (deltaZ f) := by
  apply eq_iff; intro m d
  change (m : ℤ) * (if (5 : ℤ) ∣ d then f.coeff m (d / 5) else 0) =
    if (5 : ℤ) ∣ d then (m : ℤ) * f.coeff m (d / 5) else 0
  split_ifs <;> ring
private lemma evalZCoeff_shiftZ' (a : ℤ) (f : TS ℤ) (q : ℤ) :
    evalZCoeff (1 : ℤˣ) 0 (shiftZ a f) q = evalZCoeff (1 : ℤˣ) a f q := by
  classical
  let S1 := ((shiftZ a f).finite_below 0 q).toFinset.image Prod.fst
  let S2 := (f.finite_below a q).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 (shiftZ a f) q (S1 ∪ S2) (fun m hm =>
    mem_union_left _ (mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩)),
    evalZCoeff_eq_sum (1 : ℤˣ) a f q (S1 ∪ S2) (fun m hm =>
    mem_union_right _ (mem_image.2 ⟨(m, q - a * m), (mtf _).2 ⟨by dsimp; omega, hm⟩, rfl⟩))]
  refine sum_congr rfl fun m _ => by simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, shiftZ_coeff]
private lemma evalZCoeff_flipZ (f : TS ℤ) (q : ℤ) :
    evalZCoeff (1 : ℤˣ) 0 (flipZ f) q = evalZCoeff (1 : ℤˣ) 0 f q := by
  classical
  let S1 := ((flipZ f).finite_below 0 q).toFinset.image Prod.fst
  let S2 := (f.finite_below 0 q).toFinset.image Prod.fst
  let S := S2 ∪ S1.image (- ·)
  rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 (flipZ f) q (S.image (- ·)) (fun m hm =>
    mem_image.2 ⟨-m, mem_union_right _ (mem_image.2 ⟨m,
      mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩, rfl⟩), neg_neg m⟩),
    evalZCoeff_eq_sum (1 : ℤˣ) 0 f q S (fun m hm =>
    mem_union_left _ (mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩)),
    sum_image (by intro x _ y _ h; exact neg_inj.1 h)]
  refine sum_congr rfl fun m _ => by simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, flipZ_coeff, neg_neg]
private lemma evalZPS_shiftZ_zero (a : ℤ) (f : TS ℤ) :
    evalZPS (1 : ℤˣ) 0 (shiftZ a f) = evalZPS (1 : ℤˣ) a f := by
  ext n; rw [evalZPS_coeff, evalZPS_coeff, evalZCoeff_shiftZ']
private lemma evalZPS_flipZ_zero (f : TS ℤ) :
    evalZPS (1 : ℤˣ) 0 (flipZ f) = evalZPS (1 : ℤˣ) 0 f := by
  ext n; rw [evalZPS_coeff, evalZPS_coeff, evalZCoeff_flipZ]
private lemma evalZPS_add_zero (f g : TS ℤ) :
    evalZPS (1 : ℤˣ) 0 (f + g) = evalZPS (1 : ℤˣ) 0 f + evalZPS (1 : ℤˣ) 0 g := by
  ext n; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_add]
private lemma evalZPS_sub_zero (f g : TS ℤ) :
    evalZPS (1 : ℤˣ) 0 (f - g) = evalZPS (1 : ℤˣ) 0 f - evalZPS (1 : ℤˣ) 0 g := by
  ext n; rw [map_sub, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_sub]
private lemma evalZPS_neg_zero (f : TS ℤ) :
    evalZPS (1 : ℤˣ) 0 (-f) = -evalZPS (1 : ℤˣ) 0 f := by
  ext n; rw [map_neg, evalZPS_coeff, evalZPS_coeff, evalZCoeff_neg]
private lemma evalZPS_embedPS_zero (p : PS ℤ) :
    evalZPS (1 : ℤˣ) 0 (embedPS p) = p := by
  ext n; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) 0 (embedPS p) (n : ℤ) {0} (fun m hm => by
    rw [zero_mul, sub_zero, embedPS_coeff] at hm
    by_cases h0 : m = 0; simp [h0]; exact absurd (if_neg (by tauto)) hm)]
  rw [sum_singleton, zero_mul, sub_zero, zpow_zero, val_one, mul_one,
    embedPS_coeff, if_pos ⟨rfl, natCast_nonneg n⟩, Int.toNat_natCast]
private lemma minSlope0_nonneg_of (f : TS ℤ) (hf : ∀ m q, f.coeff m q ≠ 0 -> 0 ≤ q) :
    0 ≤ f.minSlope 0 := by
  classical unfold ThetaSeries.minSlope; split_ifs with hne
  . refine (Finset.le_inf'_iff hne _).2 fun p hp => ?_
    have h := hf p.1 p.2 ((mtf _).1 hp).2
    linarith
  . exact le_rfl
private lemma minSlope0_mul (f g : TS ℤ) (hf : 0 ≤ f.minSlope 0) (hg : 0 ≤ g.minSlope 0) :
    0 ≤ (f * g).minSlope 0 := by
  refine minSlope0_nonneg_of _ fun m q hne => ?_
  classical
  change (mul f g).coeff m q ≠ 0 at hne
  let S := (mul_support_finite f g m q).toFinset
  rw [mul_coeff_eq_sum f g m q S (fun p h1 h2 => (mtf _).2 ⟨h1, h2⟩)] at hne
  have hex : ∃ p ∈ S, f.coeff p.1 p.2 * g.coeff (m - p.1) (q - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
  rcases hex with ⟨p, _, hp⟩
  have h1 := le_trans hf (ThetaSeries.minSlope_le f 0 (left_ne_zero_of_mul hp))
  have h2 := le_trans hg (ThetaSeries.minSlope_le g 0 (right_ne_zero_of_mul hp))
  linarith
private lemma minSlope0_add (f g : TS ℤ) (hf : 0 ≤ f.minSlope 0) (hg : 0 ≤ g.minSlope 0) :
    0 ≤ (f + g).minSlope 0 := by
  refine minSlope0_nonneg_of _ fun m q hne => ?_
  rw [add_coeff] at hne
  by_cases h1 : f.coeff m q ≠ 0
  . have := le_trans hf (ThetaSeries.minSlope_le f 0 h1); linarith
  . push Not at h1; rw [h1, zero_add] at hne
    have := le_trans hg (ThetaSeries.minSlope_le g 0 hne); linarith
private lemma minSlope0_neg (f : TS ℤ) (hf : 0 ≤ f.minSlope 0) : 0 ≤ (-f).minSlope 0 :=
  minSlope0_nonneg_of _ fun m q hne => by
    rw [neg_coeff, neg_ne_zero] at hne
    have := le_trans hf (ThetaSeries.minSlope_le f 0 hne); linarith
private lemma minSlope0_deltaZ (f : TS ℤ) (hf : 0 ≤ f.minSlope 0) :
    0 ≤ (deltaZ f).minSlope 0 :=
  minSlope0_nonneg_of _ fun m q hne => by
    rw [deltaZ_coeff] at hne
    have := le_trans hf (ThetaSeries.minSlope_le f 0 (fun h0 => hne (by rw [h0, mul_zero]))); linarith
private lemma minSlope0_embedPS (p : PS ℤ) : 0 ≤ (embedPS p).minSlope 0 :=
  minSlope0_nonneg_of _ fun m q hne => by
    rw [embedPS_coeff] at hne
    by_contra hlt; exact hne (if_neg (by omega))
private lemma minSlope0_monomial (a b c : ℤ) (hb : 0 ≤ b) : 0 ≤ (monomial a b c : TS ℤ).minSlope 0 :=
  minSlope0_nonneg_of _ fun m q hne => by
    change (if m = a /\ q = b then c else 0) ≠ 0 at hne
    by_contra hlt; exact hne (if_neg (by omega))
private lemma evalZCoeff_zero_of_minSlope0 (f : TS ℤ) (hf : 0 ≤ f.minSlope 0) (r : ℤ) (hr : r < 0) :
    evalZCoeff (1 : ℤˣ) 0 f r = 0 := by
  rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 f r ∅ (fun m hm => by
    have := le_trans hf (ThetaSeries.minSlope_le f 0 (by simpa using hm)); linarith)]
  simp
lemma evalZPS_substQ5_JDiv0_jets :
    0 ≤ (substQ5Hom (JDiv0 (1 : ℤˣ))).minSlope 0 /\
    evalZPS (1 : ℤˣ) 0 (substQ5Hom (JDiv0 (1 : ℤˣ))) = E5Z ^ 2 /\
    evalZPS (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ)))) = 0 /\
    evalZPS (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ))))) = -(2 * E5Z ^ 2 * D0Z) := by
  have hnn_JDiv0 : 0 ≤ (substQ5Hom (JDiv0 (1 : ℤˣ))).minSlope 0 := by
    refine minSlope0_nonneg_of _ fun m q hne => ?_
    change (if (5 : ℤ) ∣ q then (JDiv0 (1 : ℤˣ)).coeff m (q / 5) else 0) ≠ 0 at hne
    have hd : (5 : ℤ) ∣ q := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne; rcases hd with ⟨k, rfl⟩
    rw [mul_ediv_cancel_left _ (by norm_num)] at hne
    have h := (JDiv0_support (1 : ℤˣ) hne).1
    linarith [abs_nonneg m]
  let P : TS ℤ := shiftZ 1 (qpochZPos (1 : ℤ))
  let Q : TS ℤ := qpochZNeg (1 : ℤ)
  have hQ_eq : Q = flipZ P := rfl
  have hJDiv0_eq : JDiv0 (1 : ℤˣ) = P * Q := by simp [JDiv0, P, Q]
  have hnn_P : 0 ≤ (substQ5Hom P).minSlope 0 := by
    refine minSlope0_nonneg_of _ fun m q hne => ?_
    change (if (5 : ℤ) ∣ q then (shiftZ 1 (qpochZPos (1 : ℤ))).coeff m (q / 5) else 0) ≠ 0 at hne
    have hd : (5 : ℤ) ∣ q := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd, shiftZ_coeff] at hne; rcases hd with ⟨k, rfl⟩
    rw [mul_ediv_cancel_left _ (by norm_num)] at hne
    have h1 := (qpochZPos_support (1 : ℤ) hne).1
    have h2 := (qpochZPos_support (1 : ℤ) hne).2
    have htri : 0 ≤ m * (m - 1) / 2 :=
      ediv_nonneg (if h0 : m = 0 then by subst h0; norm_num else mul_nonneg h1 (by omega)) (by norm_num)
    omega
  have hnn_Q : 0 ≤ (substQ5Hom Q).minSlope 0 := by
    refine minSlope0_nonneg_of _ fun m q hne => ?_
    change (if (5 : ℤ) ∣ q then (flipZ P).coeff m (q / 5) else 0) ≠ 0 at hne
    have hd : (5 : ℤ) ∣ q := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd, flipZ_coeff] at hne; rcases hd with ⟨k, rfl⟩
    rw [mul_ediv_cancel_left _ (by norm_num)] at hne
    have hne' : (substQ5Hom P).coeff (-m) (5 * k) ≠ 0 := by
      change (if (5 : ℤ) ∣ 5 * k then P.coeff (-m) ((5 * k) / 5) else 0) ≠ 0
      rw [if_pos ⟨k, rfl⟩, mul_ediv_cancel_left _ (by norm_num)]; exact hne
    have := le_trans hnn_P (ThetaSeries.minSlope_le _ 0 hne'); linarith
  have hev_P_shift : ∀ F : TS ℤ,
      evalZPS (1 : ℤˣ) 0 (substQ5Hom (shiftZ 1 F)) = evalZPS (1 : ℤˣ) 5 (substQ5Hom F) := fun F => by
    change evalZPS (1 : ℤˣ) 0 (substQTheta 5 (by omega) (shiftZ 1 F)) = _
    rw [substQTheta_shiftZ, mul_one, show ((5 : ℕ) : ℤ) = 5 by rfl, evalZPS_shiftZ_zero]; rfl
  have hev_P : evalZPS (1 : ℤˣ) 0 (substQ5Hom P) = E5Z := by
    rw [hev_P_shift]
    ext n; rw [E5Z, psPow_coeff]
    change PowerSeries.coeff n (evalZPS (1 : ℤˣ) 5 (substQTheta 5 (by omega) (qpochZPos (1 : ℤ)))) = _
    rw [evalZPS_substQ_qpochZPos_coeff 5 (by omega) (1 : ℤˣ) 1 5 (by omega) n]
    simp only [val_one, mul_one, map_one, one_mul, show (5 : ℤ).toNat = 5 by rfl]
    have hprod : ∀ m : ℕ, ∏ j ∈ range m, (1 - X ^ (5 * j + 5) : PS ℤ) =
        psPow 5 (∏ j ∈ Icc 1 m, (1 - X ^ j : PS ℤ)) := fun m => by
      induction m with
      | zero => simp [psPow_one (by omega : 0 < 5)]
      | succ m ih =>
        rw [prod_range_succ, ih, show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) from by
            ext x; simp only [mem_Icc, mem_insert]; omega,
          Finset.prod_insert (by simp), psPow_mul (by omega : 0 < 5), mul_comm, psPow_sub,
          psPow_one (by omega : 0 < 5), psPow_pow (by omega : 0 < 5), psPow_X (by omega : 0 < 5), <- pow_mul]
        congr 3
    rw [hprod (n + 1), psPow_coeff]
    by_cases hd : 5 ∣ n
    . rw [if_pos hd, if_pos hd, eulerProd_coeff_eq_finProd (n / 5)]
      have hinc : ∀ M, n / 5 ≤ M ->
          PowerSeries.coeff (n / 5) (∏ j ∈ Icc 1 M, (1 - X ^ j : PS ℤ)) =
          PowerSeries.coeff (n / 5) (∏ j ∈ Icc 1 (n / 5), (1 - X ^ j : PS ℤ)) := by
        intro M hM; induction M, hM using Nat.le_induction with
        | base => rfl
        | succ M hM ih =>
          rw [show Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) from by
              ext x; simp only [mem_Icc, mem_insert]; omega,
            Finset.prod_insert (by simp), mul_comm, mul_sub, mul_one, map_sub,
            show (∏ j ∈ Icc 1 M, (1 - X ^ j : PS ℤ)) * X ^ (M + 1) =
              X ^ (M + 1) * _ by ring,
            PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]; exact ih
      exact hinc (n + 1) (by omega)
    . rw [if_neg hd, if_neg hd]
  have hQ_sub : substQ5Hom Q = flipZ (substQ5Hom P) := by
    change substQTheta 5 (by omega) (flipZ P) = _; exact substQTheta_flipZ 5 (by omega) P
  have hev_Q : evalZPS (1 : ℤˣ) 0 (substQ5Hom Q) = E5Z := by
    rw [hQ_sub, evalZPS_flipZ_zero, hev_P]
  have hval : evalZPS (1 : ℤˣ) 0 (substQ5Hom (JDiv0 (1 : ℤˣ))) = E5Z ^ 2 := by
    rw [hJDiv0_eq, map_mul, evalZPS_mul (1 : ℤˣ) 0 hnn_P hnn_Q, hev_P, hev_Q, sq]
  have hflip_JDiv0 : flipZ (substQ5Hom (JDiv0 (1 : ℤˣ))) = substQ5Hom (JDiv0 (1 : ℤˣ)) := by
    rw [hJDiv0_eq, map_mul, flipZ_mul, hQ_sub, flipZ_flipZ', mul_comm]
  have hd1_zero : evalZPS (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ)))) = 0 := by
    have h1 : evalZPS (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ)))) =
        -evalZPS (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ)))) := by
      conv_lhs => rw [<- hflip_JDiv0]
      rw [deltaZ_flipZ, evalZPS_neg_zero, evalZPS_flipZ_zero]
    exact psZ_nsmul_cancel (by norm_num : (2 : ℤ) ≠ 0) (by
      simp only [map_ofNat, mul_zero]; linear_combination h1)
  have hW_P : evalZPS (1 : ℤˣ) 0 (substQ5Hom (P * deltaZ (deltaZ P) - deltaZ P * deltaZ P)) = -(E5Z ^ 2 * D0Z) := by
    have hsh : P * deltaZ (deltaZ P) - deltaZ P * deltaZ P =
        shiftZ 1 (qpochZPos (1 : ℤ) * deltaZ (deltaZ (qpochZPos (1 : ℤ))) -
          deltaZ (qpochZPos (1 : ℤ)) * deltaZ (qpochZPos (1 : ℤ))) := by
      dsimp only [P]
      rw [shiftZ_sub, shiftZ_mul, shiftZ_mul, deltaZ_shiftZ, deltaZ_shiftZ]
    rw [hsh, hev_P_shift, evalZPS_substQ5_WPos_eq 5 (by omega), <- hev_P_shift, hev_P]
    congr 2; ext n; rw [D0Z, coeff_mk, coeff_mk]
    simp only [show (5 : ℤ).toNat = 5 by rfl]
    rw [sum_range_succ, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
    refine sum_bij (fun j _ => j + 1)
      (fun j hj => mem_Icc.2 ⟨by omega, by rw [mem_range] at hj; omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - 1, mem_range.2 (by rw [mem_Icc] at hk; omega), by rw [mem_Icc] at hk; omega⟩)
      (fun j _ => by congr 1)
  have hW_Q : evalZPS (1 : ℤˣ) 0 (substQ5Hom (Q * deltaZ (deltaZ Q) - deltaZ Q * deltaZ Q)) = -(E5Z ^ 2 * D0Z) := by
    have hfl : substQ5Hom (Q * deltaZ (deltaZ Q) - deltaZ Q * deltaZ Q) =
        flipZ (substQ5Hom (P * deltaZ (deltaZ P) - deltaZ P * deltaZ P)) := by
      rw [map_sub, map_mul, map_mul, <- deltaZ_substQ5Hom, <- deltaZ_substQ5Hom, hQ_sub,
        deltaZ_flipZ, deltaZ_neg, deltaZ_flipZ, neg_neg, neg_mul_neg,
        map_sub, map_mul, map_mul, <- deltaZ_substQ5Hom, <- deltaZ_substQ5Hom,
        flipZ_sub', flipZ_mul, flipZ_mul]
    rw [hfl, evalZPS_flipZ_zero, hW_P]
  have hd2_eq : evalZPS (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ))))) = -(2 * E5Z ^ 2 * D0Z) := by
    have hW_mul : ∀ f g : TS ℤ,
        (f * g) * deltaZ (deltaZ (f * g)) - deltaZ (f * g) * deltaZ (f * g) =
          g ^ 2 * (f * deltaZ (deltaZ f) - deltaZ f * deltaZ f) +
          f ^ 2 * (g * deltaZ (deltaZ g) - deltaZ g * deltaZ g) := fun f g => by
      rw [deltaZ_mul, deltaZ_add, deltaZ_mul, deltaZ_mul]; ring
    have hJ_W := congrArg (fun x => evalZPS (1 : ℤˣ) 0 (substQ5Hom x)) (hW_mul P Q)
    rw [<- hJDiv0_eq] at hJ_W
    have hnn_WP : 0 ≤ (substQ5Hom (P * deltaZ (deltaZ P) - deltaZ P * deltaZ P)).minSlope 0 := by
      rw [map_sub, map_mul, map_mul, <- deltaZ_substQ5Hom, <- deltaZ_substQ5Hom]
      exact minSlope0_add _ _ (minSlope0_mul _ _ hnn_P (minSlope0_deltaZ _ (minSlope0_deltaZ _ hnn_P)))
        (minSlope0_neg _ (minSlope0_mul _ _ (minSlope0_deltaZ _ hnn_P) (minSlope0_deltaZ _ hnn_P)))
    have hnn_WQ : 0 ≤ (substQ5Hom (Q * deltaZ (deltaZ Q) - deltaZ Q * deltaZ Q)).minSlope 0 := by
      rw [map_sub, map_mul, map_mul, <- deltaZ_substQ5Hom, <- deltaZ_substQ5Hom]
      exact minSlope0_add _ _ (minSlope0_mul _ _ hnn_Q (minSlope0_deltaZ _ (minSlope0_deltaZ _ hnn_Q)))
        (minSlope0_neg _ (minSlope0_mul _ _ (minSlope0_deltaZ _ hnn_Q) (minSlope0_deltaZ _ hnn_Q)))
    rw [map_sub, map_mul, map_mul, <- deltaZ_substQ5Hom, <- deltaZ_substQ5Hom,
      evalZPS_sub_zero,
      evalZPS_mul (1 : ℤˣ) 0 hnn_JDiv0 (minSlope0_deltaZ _ (minSlope0_deltaZ _ hnn_JDiv0)),
      evalZPS_mul (1 : ℤˣ) 0 (minSlope0_deltaZ _ hnn_JDiv0) (minSlope0_deltaZ _ hnn_JDiv0),
      hval, hd1_zero, mul_zero, sub_zero,
      map_add, map_mul, map_mul, map_pow, map_pow,
      show substQ5Hom Q ^ 2 = substQ5Hom Q * substQ5Hom Q by ring,
      show substQ5Hom P ^ 2 = substQ5Hom P * substQ5Hom P by ring,
      evalZPS_add_zero,
      evalZPS_mul (1 : ℤˣ) 0 (minSlope0_mul _ _ hnn_Q hnn_Q) hnn_WP,
      evalZPS_mul (1 : ℤˣ) 0 (minSlope0_mul _ _ hnn_P hnn_P) hnn_WQ,
      evalZPS_mul (1 : ℤˣ) 0 hnn_Q hnn_Q, evalZPS_mul (1 : ℤˣ) 0 hnn_P hnn_P,
      hev_P, hev_Q, hW_P, hW_Q] at hJ_W
    apply (E5Z_isUnit.pow 2).mul_left_cancel
    linear_combination hJ_W
  exact ⟨hnn_JDiv0, hval, hd1_zero, hd2_eq⟩
lemma evalZPS_substQ5_J_a0_jets :
    0 ≤ (substQ5Hom (JProd (1 : ℤˣ))).minSlope 0 /\
    evalZPS (1 : ℤˣ) 0 (substQ5Hom (JProd (1 : ℤˣ))) = 0 /\
    evalZPS (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) = -(E5Z ^ 2) /\
    evalZPS (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JProd (1 : ℤˣ))))) = -(E5Z ^ 2) := by
  obtain ⟨hnn0, hval0, hd1_0, _⟩ := evalZPS_substQ5_JDiv0_jets
  have hfac : substQ5Hom (JProd (1 : ℤˣ)) = (1 - monomial 1 0 (1 : ℤ)) * substQ5Hom (JDiv0 (1 : ℤˣ)) := by
    have h1 := congrArg substQ5Hom (one_sub_mul_JDiv0 (1 : ℤˣ))
    rw [map_mul, map_sub, map_one, val_one] at h1
    change (1 - substQTheta 5 (by omega) (monomial 1 0 (1 : ℤ))) * _ = _ at h1
    rw [substQTheta_monomial, mul_zero] at h1; exact h1.symm
  have hnn_1m : 0 ≤ (1 - monomial 1 0 (1 : ℤ) : TS ℤ).minSlope 0 :=
    minSlope0_add _ _ (minSlope0_monomial 0 0 1 le_rfl) (minSlope0_neg _ (minSlope0_monomial 1 0 1 le_rfl))
  have hnn_mon : 0 ≤ (monomial 1 0 (1 : ℤ) : TS ℤ).minSlope 0 := minSlope0_monomial 1 0 1 le_rfl
  have hev_mon : evalZPS (1 : ℤˣ) 0 (monomial 1 0 (1 : ℤ)) = 1 := by
    ext n; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) 0 _ (n : ℤ) {1} (fun m hm => by
      change (if m = 1 /\ (n : ℤ) - 0 * m = 0 then (1 : ℤ) else 0) ≠ 0 at hm
      by_cases h1 : m = 1; simp [h1]; exact absurd (if_neg (by tauto)) hm)]
    rw [sum_singleton, zpow_one, val_one, mul_one, zero_mul, sub_zero, coeff_one]
    change (if (1 : ℤ) = 1 /\ (n : ℤ) = 0 then (1 : ℤ) else 0) = if n = 0 then 1 else 0
    by_cases hn : n = 0 <;> simp [hn]
  have hev_1m : evalZPS (1 : ℤˣ) 0 (1 - monomial 1 0 (1 : ℤ)) = 0 := by
    rw [evalZPS_sub_zero, one_eq_embedPS_one, evalZPS_embedPS_zero, hev_mon, sub_self]
  have hnnJ : 0 ≤ (substQ5Hom (JProd (1 : ℤˣ))).minSlope 0 := by
    rw [hfac]; exact minSlope0_mul _ _ hnn_1m hnn0
  have hval : evalZPS (1 : ℤˣ) 0 (substQ5Hom (JProd (1 : ℤˣ))) = 0 := by
    rw [hfac, evalZPS_mul (1 : ℤˣ) 0 hnn_1m hnn0, hev_1m, zero_mul]
  have hd1_eq : deltaZ (substQ5Hom (JProd (1 : ℤˣ))) =
      -(monomial 1 0 1 * substQ5Hom (JDiv0 (1 : ℤˣ))) +
        (1 - monomial 1 0 1) * deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ))) := by
    rw [hfac, deltaZ_mul, deltaZ_sub, deltaZ_one', deltaZ_monomial, cast_one, one_mul, zero_sub, neg_mul]
  have hd1 : evalZPS (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) = -(E5Z ^ 2) := by
    rw [hd1_eq, evalZPS_add_zero, evalZPS_neg_zero,
      evalZPS_mul (1 : ℤˣ) 0 hnn_mon hnn0, evalZPS_mul (1 : ℤˣ) 0 hnn_1m (minSlope0_deltaZ _ hnn0),
      hev_mon, hval0, hev_1m, one_mul, zero_mul, add_zero]
  have hd2_eq : deltaZ (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) =
      -(monomial 1 0 1 * substQ5Hom (JDiv0 (1 : ℤˣ))) -
        2 * (monomial 1 0 1 * deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ)))) +
        (1 - monomial 1 0 1) * deltaZ (deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ)))) := by
    rw [hd1_eq, deltaZ_add, deltaZ_neg, deltaZ_mul, deltaZ_mul, deltaZ_sub, deltaZ_one',
      deltaZ_monomial, cast_one, one_mul]
    ring
  have hd2 : evalZPS (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JProd (1 : ℤˣ))))) = -(E5Z ^ 2) := by
    have h2_emb : (2 : TS ℤ) = embedPS (PowerSeries.C 2) := by
      rw [two_eq_C_two]; apply eq_iff; intro m d
      rw [embedPS_coeff]; change (if m = 0 /\ d = 0 then (2 : ℤ) else 0) = _
      by_cases h : m = 0 /\ d = 0
      . rw [if_pos h, if_pos ⟨h.1, by omega⟩, h.2]; simp only [Int.toNat_zero, coeff_C, ↓reduceIte]
      . rw [if_neg h]; split_ifs with h2
        . rw [coeff_C, if_neg (by omega)]
        . rfl
    rw [hd2_eq, evalZPS_add_zero, evalZPS_sub_zero, evalZPS_neg_zero, h2_emb,
      evalZPS_mul (1 : ℤˣ) 0 hnn_mon hnn0,
      evalZPS_mul (1 : ℤˣ) 0 (minSlope0_embedPS _) (minSlope0_mul _ _ hnn_mon (minSlope0_deltaZ _ hnn0)),
      evalZPS_mul (1 : ℤˣ) 0 hnn_mon (minSlope0_deltaZ _ hnn0),
      evalZPS_mul (1 : ℤˣ) 0 hnn_1m (minSlope0_deltaZ _ (minSlope0_deltaZ _ hnn0)),
      hev_mon, hval0, hd1_0, hev_1m]
    ring
  exact ⟨hnnJ, hval, hd1, hd2⟩


private lemma substQ5Hom_coeff (f : TS ℤ) (m k : ℤ) :
    (substQ5Hom f).coeff m k = if (5 : ℤ) ∣ k then f.coeff m (k / 5) else 0 :=
  substQTheta_coeff 5 (by decide) f m k

private lemma jTheta_coeff {K : Type*} [CommRing K] (m n : ℤ) :
    (jTheta (K := K)).coeff m n = if n = m * (m - 1) / 2 then (if Even m then (1 : K) else -1) else 0 := by
  classical rfl

private lemma deltaZ_iter_coeff (r : ℕ) (f : TS ℤ) (m n : ℤ) :
    (deltaZ^[r] f).coeff m n = m ^ r * f.coeff m n := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', deltaZ_coeff, ih, Int.cast_id]; ring

private lemma deltaZ_iter_embedPS_mul (r : ℕ) (p : PS ℤ) (f : TS ℤ) :
    deltaZ^[r] (embedPS p * f) = embedPS p * deltaZ^[r] f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, deltaZ_mul, deltaZ_embedPS, zero_mul, zero_add]

private lemma minSlope0_deltaZ_iter (r : ℕ) (f : TS ℤ) (hf : 0 ≤ f.minSlope 0) :
    0 ≤ (deltaZ^[r] f).minSlope 0 := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact minSlope0_deltaZ _ ih

private lemma E5Z_mul_evalZPS_deltaZ_JJ_eq (r : ℕ) (a : ℤ) (ha : |a| ≤ 2)
    (hnn : 0 ≤ (monomial 0 (if a < 0 then -a else 0) (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))).minSlope 0) :
    E5Z * evalZPS (1 : ℤˣ) 0 (deltaZ^[r] (monomial 0 (if a < 0 then -a else 0) (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))) =
      PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
        if (if a < 0 then -a else 0) + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then
          (if Even k then (1 : ℤ) else -1) * k ^ r else 0 := by
  let sha : ℤ := if a < 0 then -a else 0
  have hprod : embedPS E5Z * (monomial 0 sha (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) =
      monomial 0 sha (1 : ℤ) * shiftZ a (substQ5Hom (jTheta (K := ℤ))) := by
    have hE : embedPS E5Z = shiftZ a (substQ5Hom (embedPS (eulerProd (K := ℤ)))) := by
      rw [substQ5Hom_embedPS, shiftZ_embedPS]; rfl
    have hjtp := jacobi_triple_product (1 : ℤˣ) (K := ℤ)
    rw [scaleZ_one] at hjtp
    calc embedPS E5Z * (monomial 0 sha (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))
        = monomial 0 sha (1 : ℤ) * (embedPS E5Z * shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) := by ring
      _ = monomial 0 sha (1 : ℤ) * shiftZ a (substQ5Hom (embedPS (eulerProd (K := ℤ)) * JProd (1 : ℤˣ))) := by
          rw [hE, <- shiftZ_mul, <- map_mul]
      _ = monomial 0 sha (1 : ℤ) * shiftZ a (substQ5Hom (jTheta (K := ℤ))) := by rw [hjtp]
  have hmul : E5Z * evalZPS (1 : ℤˣ) 0 (deltaZ^[r] (monomial 0 sha (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))) =
      evalZPS (1 : ℤˣ) 0 (deltaZ^[r] (monomial 0 sha (1 : ℤ) * shiftZ a (substQ5Hom (jTheta (K := ℤ))))) := by
    rw [<- evalZPS_embedPS_zero E5Z, <- evalZPS_mul (1 : ℤˣ) 0 (minSlope0_embedPS E5Z) (minSlope0_deltaZ_iter r _ hnn),
      <- deltaZ_iter_embedPS_mul, hprod]
  rw [hmul]; ext n
  rw [evalZPS_coeff, coeff_mk]
  have hcoeff : ∀ k : ℤ, (deltaZ^[r] (monomial 0 sha (1 : ℤ) * shiftZ a (substQ5Hom (jTheta (K := ℤ))))).coeff k (n : ℤ) =
      if sha + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) * k ^ r else 0 := fun k => by
    rw [deltaZ_iter_coeff, monomial_mul_coeff, sub_zero, one_mul, shiftZ_coeff, substQ5Hom_coeff]
    by_cases h5 : 5 ∣ ((n : ℤ) - sha - a * k)
    . rw [if_pos h5, jTheta_coeff]
      have hiff : ((n : ℤ) - sha - a * k) / 5 = k * (k - 1) / 2 ↔ sha + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) := by
        rcases h5 with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by decide)]; omega
      by_cases h1 : ((n : ℤ) - sha - a * k) / 5 = k * (k - 1) / 2
      . rw [if_pos h1, if_pos (hiff.1 h1)]; ring
      . rw [if_neg h1, mul_zero, if_neg (fun h => h1 (hiff.2 h))]
    . rw [if_neg h5, mul_zero, if_neg]; intro heq; apply h5; exact ⟨k * (k - 1) / 2, by linarith⟩
  rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 _ (n : ℤ) (Icc (-(n : ℤ) - 5) ((n : ℤ) + 5))]
  . refine sum_congr rfl fun k _ => ?_
    simp only [zero_mul, sub_zero, one_zpow, val_one, mul_one, hcoeff]; rfl
  . intro k hk
    rw [zero_mul, sub_zero, hcoeff] at hk
    have heq : sha + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) := by
      by_contra hne; exact hk (if_neg hne)
    have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      rcases even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      . have : (t + t) * (t + t - 1) = 2 * (t * (t + t - 1)) := by ring
        rw [this, mul_ediv_cancel_left _ (by decide)]
      . have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by ring
        rw [this, mul_ediv_cancel_left _ (by decide)]
    have ha_bd := abs_le.1 ha
    have hsha0 : 0 ≤ sha := by dsimp only [sha]; split_ifs <;> omega
    refine mem_Icc.2 ⟨?_, ?_⟩ <;> nlinarith



private lemma minSlope0_JJ_h4 (a : ℤ) (ha : |a| ≤ 2) :
    0 ≤ (monomial 0 (if a < 0 then -a else 0) (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))).minSlope 0 := by
  have hnn_j : ∀ m q : ℤ, (monomial 0 (if a < 0 then -a else 0) (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))).coeff m q ≠ 0 -> 0 ≤ q := by
    intro m q hne; by_contra hlt; push Not at hlt
    rw [monomial_mul_coeff, sub_zero, one_mul, shiftZ_coeff, substQ5Hom_coeff] at hne
    have h5 : 5 ∣ (q - (if a < 0 then -a else 0) - a * m) := by by_contra hnd; exact hne (if_neg hnd)
    rw [if_pos h5] at hne
    have hJtri : ∀ {x y : ℤ}, (JProd (1 : ℤˣ)).coeff x y ≠ 0 -> x * (x - 1) ≤ 2 * y := by
      intro x y hxy
      classical
      change (mul (qpochZPos (1 : ℤ)) (qpochZNeg (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ))).coeff x y ≠ 0 at hxy
      have hex : ∃ p ∈ (mul_support_finite (qpochZPos (1 : ℤ)) (qpochZNeg (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ)) x y).toFinset,
          (qpochZPos (1 : ℤ)).coeff p.1 p.2 * (qpochZNeg (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ)).coeff (x - p.1) (y - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hxy (sum_eq_zero hall)
      rcases hex with ⟨⟨p1, p2⟩, hp, _⟩
      have ⟨hf, hg⟩ := (mtf _).1 hp
      have ⟨hp1, hp2⟩ := qpochZPos_support (1 : ℤ) hf
      have ⟨hq1, hq2⟩ := qpochZNeg_support (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) hg
      have h2t : ∀ z : ℤ, 2 * (z * (z - 1) / 2) = z * (z - 1) := fun z => by
        rcases even_or_odd z with ⟨u, rfl⟩ | ⟨u, rfl⟩
        . have : (u + u) * (u + u - 1) = 2 * (u * (u + u - 1)) := by ring
          rw [this, mul_ediv_cancel_left _ (by decide)]
        . have : (2 * u + 1) * (2 * u + 1 - 1) = 2 * ((2 * u + 1) * u) := by ring
          rw [this, mul_ediv_cancel_left _ (by decide)]
      have h2p := h2t p1
      have h2q := h2t (1 - (x - p1))
      have hqeq : (-(x - p1)) * (-(x - p1) + 1) = (1 - (x - p1)) * ((1 - (x - p1)) - 1) := by ring
      rw [hqeq] at hq2
      nlinarith
    have h5eq : 5 * ((q - (if a < 0 then -a else 0) - a * m) / 5) = q - (if a < 0 then -a else 0) - a * m := Int.mul_ediv_cancel' h5
    have htri := hJtri hne
    have ha_bd := abs_le.1 ha
    have hcases : a = -2 \/ a = -1 \/ a = 0 \/ a = 1 \/ a = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    . norm_num at h5eq htri
      have hm_cases : m ≤ 0 \/ 1 ≤ m := by omega
      rcases hm_cases with h | h <;> nlinarith
  exact minSlope0_nonneg_of _ hnn_j


lemma minSlope0_monomial_evalQ5_STilde (a u sh : ℤ) (ha : |a| ≤ 2) (hu : |u + 5| ≤ 11) (hsh : 4 ≤ sh) :
    0 ≤ (monomial 0 sh (1 : ℤ) * evalQ5 (STilde (laurentT ^ a) (laurentT ^ u) 1) (Bounded5_STilde_Tpow a u)).minSlope 0 := by
  refine minSlope0_nonneg_of _ fun m q hne => ?_
  rw [monomial_mul_coeff, sub_zero, one_mul] at hne
  let B : ℤ := |q - sh| + |a| + |u| + 10
  rw [evalQ5_STilde_Tpow_coeff a u m (q - sh) B le_rfl] at hne
  have hex : ∃ n ∈ Icc (-B) B,
      (if Even n then (1 : ℤ) else -1) *
        (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m (q - sh - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
  rcases hex with ⟨n, _, hn⟩
  have hnz : (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m (q - sh - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) ≠ 0 :=
    fun h0 => hn (by rw [h0, mul_zero])
  rw [shiftZ_coeff] at hnz
  change (if (5 : ℤ) ∣ _ then (JDiv (1 : ℤˣ) n).coeff m (_ / 5) else 0) ≠ 0 at hnz
  have h5 : (5 : ℤ) ∣ q - sh - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m := by
    by_contra hc; exact hnz (if_neg hc)
  rw [if_pos h5] at hnz; rcases h5 with ⟨k, hk⟩
  rw [hk, mul_ediv_cancel_left _ (by norm_num)] at hnz
  have hsq := JDiv_support_sq_clean (1 : ℤˣ) n m k hnz
  have hpent := two_mul_pent_div' n
  have hquad : 5 * m * m + 2 * a * m + 15 * n * n + 2 * (u + 5) * n ≤ 2 * (q - sh) := by linarith
  have hm_nn : 0 ≤ 5 * m * m + 2 * a * m := by
    have hm2 : 5 * m * m = 5 * |m| * |m| := by rw [mul_assoc, <- abs_mul_abs_self m, mul_assoc]
    have hcm : -(2 * |a| * |m|) ≤ 2 * a * m := by
      have := neg_abs_le (2 * a * m); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
    have h4 : 2 * |a| * |m| ≤ 4 * |m| := by nlinarith [abs_nonneg m]
    have hm_abs := abs_nonneg m
    rcases eq_or_ne |m| 0 with h0 | hne0
    . rw [hm2, h0]; linarith
    . have : 1 ≤ |m| := by omega
      rw [hm2]; nlinarith
  have hn_bd : -8 ≤ 15 * n * n + 2 * (u + 5) * n := by
    have hn2 : 15 * n * n = 15 * |n| * |n| := by rw [mul_assoc, <- abs_mul_abs_self n, mul_assoc]
    have hcn : -(2 * |u + 5| * |n|) ≤ 2 * (u + 5) * n := by
      have := neg_abs_le (2 * (u + 5) * n); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
    have h22 : 2 * |u + 5| * |n| ≤ 22 * |n| := by nlinarith [abs_nonneg n]
    have hn_abs := abs_nonneg n
    have hcase : |n| = 0 \/ |n| = 1 \/ 2 ≤ |n| := by omega
    rw [hn2]
    rcases hcase with h0 | h1 | h2
    . rw [h0]; linarith
    . rw [h1]; linarith
    . nlinarith
  linarith
private lemma four_add_pent_kern_nonneg (a u n : ℤ) (ha2 : |a| ≤ 2) (hu : |u + 5| ≤ 11) :
    0 ≤ 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + (if 0 < 5 * n + a then 0 else -(5 * n + a)) := by
  have hpent := two_mul_pent_div' n
  have ha_bd := abs_le.1 ha2
  have hu_bd := abs_le.1 hu
  have hna : |n| = 0 \/ |n| = 1 \/ 2 ≤ |n| := by have := abs_nonneg n; omega
  rcases hna with h0 | h1 | h2
  . have hn0 : n = 0 := abs_eq_zero.1 h0
    subst hn0; simp only [zero_mul, Int.zero_ediv, mul_zero, add_zero, zero_add]; split_ifs <;> omega
  . have hn1 : n = 1 \/ n = -1 := abs_eq (by norm_num) |>.1 h1
    rcases hn1 with rfl | rfl <;> (norm_num at hpent ⊢; split_ifs <;> omega)
  . have hnn : 15 * n * n = 15 * |n| * |n| := by rw [mul_assoc, <- abs_mul_abs_self n, mul_assoc]
    have hcn : -(2 * |u + 5| * |n|) ≤ 2 * (u + 5) * n := by
      have := neg_abs_le (2 * (u + 5) * n); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
    have h22 : 2 * |u + 5| * |n| ≤ 22 * |n| := by nlinarith [abs_nonneg n]
    have h5n : -(5 * |n|) ≤ 5 * n := by linarith [neg_abs_le n]
    have hbase : 0 ≤ 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n := by
      have h2p : 0 ≤ 8 + 15 * |n| * |n| - 27 * |n| := by nlinarith
      linarith
    split_ifs <;> omega
private lemma deltaZ_monomial_zero_mul (d : ℤ) (F : TS ℤ) :
    deltaZ (monomial 0 d (1 : ℤ) * F) = monomial 0 d (1 : ℤ) * deltaZ F := by
  rw [deltaZ_mul, deltaZ_monomial, cast_zero, zero_mul]
  have h0 : monomial 0 d (0 : ℤ) = 0 := by apply eq_iff; intro m k; change (if m = 0 /\ k = d then (0 : ℤ) else 0) = 0; split_ifs <;> rfl
  rw [h0, zero_mul, zero_add]
lemma evalZPS_evalQ5_STilde_nonzero (a u : ℤ) (ha0 : a ≠ 0) (ha2 : |a| ≤ 2) (hu : |u + 5| ≤ 11) :
    let sh_a : ℤ := if a < 0 then -a else 0
    let F := monomial 0 (4 + sh_a) (1 : ℤ) * evalQ5 (STilde (laurentT ^ a) (laurentT ^ u) 1) (Bounded5_STilde_Tpow a u)
    let J0 := evalZPS (1 : ℤˣ) 0 (monomial 0 sh_a (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))
    let J1 := evalZPS (1 : ℤˣ) 0 (deltaZ (monomial 0 sh_a (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))))
    evalZPS (1 : ℤˣ) 0 F = J0 * alSShift 4 a (u + 5) /\
    evalZPS (1 : ℤˣ) 0 (deltaZ F) = J1 * alSShift 4 a (u + 5) + J0 * aldSShift 4 a (u + 5) := by
  intro sh_a F J0 J1
  have hsh_nn : 0 ≤ sh_a := by dsimp [sh_a]; split_ifs <;> omega
  have hnnJ : 0 ≤ (monomial 0 sh_a (1 : ℤ) * shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))).minSlope 0 := by
    have ha_bd := abs_le.1 ha2
    have ha_cases : a = -2 \/ a = -1 \/ a = 1 \/ a = 2 := by omega
    have hmon0 : (monomial 0 0 (1 : ℤ) : TS ℤ) = 1 := rfl
    rcases ha_cases with rfl | rfl | rfl | rfl
    . exact minSlope0_JJ_h4 (-2) (by norm_num)
    . exact minSlope0_JJ_h4 (-1) (by norm_num)
    . exact minSlope0_JJ_h4 1 (by norm_num)
    . exact minSlope0_JJ_h4 2 (by norm_num)
  have hvanJ : ∀ r, r < -sh_a -> evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) r = 0 := by
    intro r hr
    have h1 := evalZCoeff_zero_of_minSlope0 _ hnnJ (r + sh_a) (by omega)
    rw [evalZCoeff_monomial_mul', add_sub_cancel_right] at h1; exact h1
  have hvanDJ : ∀ r, r < -sh_a -> evalZCoeff (1 : ℤˣ) 0 (deltaZ (shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))) r = 0 := by
    intro r hr
    have h1 := evalZCoeff_zero_of_minSlope0 _ (minSlope0_deltaZ _ hnnJ) (r + sh_a) (by omega)
    rw [deltaZ_monomial_zero_mul, evalZCoeff_monomial_mul', add_sub_cancel_right] at h1
    exact h1
  have hJ0_c : ∀ r : ℕ, PowerSeries.coeff r J0 =
      evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) ((r : ℤ) - sh_a) := fun r => by
    dsimp only [J0]; rw [evalZPS_coeff, evalZCoeff_monomial_mul']
  have hJ1_c : ∀ r : ℕ, PowerSeries.coeff r J1 =
      evalZCoeff (1 : ℤˣ) 0 (deltaZ (shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))) ((r : ℤ) - sh_a) := fun r => by
    dsimp only [J1]; rw [evalZPS_coeff, deltaZ_monomial_zero_mul, evalZCoeff_monomial_mul']
  have hnd : ∀ n : ℤ, 5 * n + a ≠ 0 := fun n => by have := abs_le.1 ha2; omega
  have hswap : ∀ (deg : ℕ) (d B : ℤ), |d| + |a| + |u| + 10 ≤ B ->
      evalZCoeff (1 : ℤˣ) 0 (if deg = 0 then evalQ5 (STilde (laurentT ^ a) (laurentT ^ u) 1) (Bounded5_STilde_Tpow a u)
        else deltaZ (evalQ5 (STilde (laurentT ^ a) (laurentT ^ u) 1) (Bounded5_STilde_Tpow a u))) d =
      ∑ n ∈ Icc (-B) B, (if Even n then (1 : ℤ) else -1) *
        evalZCoeff (1 : ℤˣ) 0 (if deg = 0 then shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))
          else deltaZ (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n)))) (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) := by
    intro deg d B hB
    classical
    let G := evalQ5 (STilde (laurentT ^ a) (laurentT ^ u) 1) (Bounded5_STilde_Tpow a u)
    let M1 := ((if deg = 0 then G else deltaZ G).finite_below 0 d).toFinset.image Prod.fst
    let M2 := (Icc (-B) B).biUnion fun n =>
      ((if deg = 0 then shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))
        else deltaZ (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n)))).finite_below 0
        (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n)).toFinset.image Prod.fst
    let M := M1 ∪ M2
    rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 _ d M (fun m hm =>
      mem_union_left _ (mem_image.2 ⟨(m, d),
        (mtf _).2 ⟨by dsimp; simp only [zero_mul, add_zero]; omega, by simpa using hm⟩, rfl⟩))]
    have hR : ∀ n ∈ Icc (-B) B,
        evalZCoeff (1 : ℤˣ) 0 (if deg = 0 then shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))
          else deltaZ (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n)))) (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) =
        ∑ m ∈ M, (if deg = 0 then shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))
          else deltaZ (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n)))).coeff m (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) := by
      intro n hn
      rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 _ _ M (fun m hm =>
        mem_union_right _ (Finset.mem_biUnion.2 ⟨n, hn, mem_image.2 ⟨(m, d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n),
          (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩⟩))]
      refine sum_congr rfl fun m _ => by simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero]
    conv_rhs => rw [sum_congr rfl fun n hn => by rw [hR n hn, mul_sum], sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero]
    by_cases hd0 : deg = 0
    . simp only [hd0, ↓reduceIte]; exact evalQ5_STilde_Tpow_coeff a u m d B hB
    . simp only [hd0, ↓reduceIte, deltaZ_coeff]; rw [evalQ5_STilde_Tpow_coeff a u m d B hB, mul_sum]
      refine sum_congr rfl fun n _ => by ring
  constructor
  . ext q
    rw [evalZPS_coeff, evalZCoeff_monomial_mul', ps_coeff_mul]
    let B : ℤ := (q : ℤ) + |4| + |a| + |u + 5| + 20
    have hB_st : |(q : ℤ) - (4 + sh_a)| + |a| + |u| + 10 ≤ B := by
      have h1 := abs_sub (q : ℤ) (4 + sh_a)
      have h2 : |(q : ℤ)| = (q : ℤ) := abs_of_nonneg (natCast_nonneg q)
      have h3 : |4 + sh_a| = 4 + sh_a := abs_of_nonneg (by omega)
      have h4 : |u| ≤ |u + 5| + 5 := by
        have := abs_add_le (u + 5) (-5); rw [show (u + 5) + -5 = u by ring, show |(-5 : ℤ)| = 5 by norm_num] at this; linarith
      have h5 : |(4 : ℤ)| = 4 := by norm_num
      have ha_bd := abs_le.1 ha2
      dsimp [B, sh_a] at *; split_ifs at * <;> omega
    have hsw := hswap 0 ((q : ℤ) - (4 + sh_a)) B hB_st
    simp only [↓reduceIte] at hsw; rw [hsw]
    have hterm : ∀ n ∈ Icc (-B) B,
        (if Even n then (1 : ℤ) else -1) *
          evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n)))
            ((q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) =
        ∑ i ∈ range (q + 1), PowerSeries.coeff i J0 *
          alTermS 4 a (u + 5) n (q - i) := fun n hn => by
      let D : ℤ := (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n
      let U : ℤ := max (q : ℤ) (max D (D + |5 * n + a|)) + sh_a + 1
      have hU_le : max D (D + |5 * n + a|) ≤ U := by
        dsimp [U]; linarith [le_max_right (q : ℤ) (max D (D + |5 * n + a|))]
      rw [(evalZCoeff_shift_JDiv a n (hnd n) (-sh_a) hvanJ hvanDJ).1 D U hU_le, mul_sum]
      have hU_q : (q : ℤ) ≤ U := by dsimp [U]; linarith [le_max_left (q : ℤ) (max D (D + |5 * n + a|))]
      have hU_nn : 0 ≤ U + sh_a := by omega
      have hUt : ((U + sh_a).toNat : ℤ) = U + sh_a := Int.toNat_of_nonneg hU_nn
      have hre : ∑ r ∈ Icc (-sh_a) U,
            (if Even n then (1 : ℤ) else -1) *
              (evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) r * kernS (5 * n + a) r D) =
          ∑ i ∈ range ((U + sh_a).toNat + 1),
            PowerSeries.coeff i J0 *
              ((if Even n then (1 : ℤ) else -1) * kernS (5 * n + a) ((i : ℤ) - sh_a) D) := by
        refine sum_bij (fun r _ => (r + sh_a).toNat)
          (fun r hr => mem_range.2 (by rw [mem_Icc] at hr; omega))
          (fun r1 hr1 r2 hr2 h => by rw [mem_Icc] at hr1 hr2; omega)
          (fun i hi => ⟨(i : ℤ) - sh_a, mem_Icc.2 ⟨by omega, by rw [mem_range] at hi; omega⟩, by omega⟩)
          (fun r hr => by
            rw [mem_Icc] at hr; rw [hJ0_c, Int.toNat_of_nonneg (by omega), add_sub_cancel_right]; ring)
      rw [hre]
      have hmin := four_add_pent_kern_nonneg a u n ha2 hu
      have htrim_i : ∑ i ∈ range ((U + sh_a).toNat + 1),
            PowerSeries.coeff i J0 *
              ((if Even n then (1 : ℤ) else -1) * kernS (5 * n + a) ((i : ℤ) - sh_a) D) =
          ∑ i ∈ range (q + 1),
            PowerSeries.coeff i J0 *
              ((if Even n then (1 : ℤ) else -1) * kernS (5 * n + a) ((i : ℤ) - sh_a) D) := by
        symm; refine sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
        have hgt : q < i := by simp only [mem_range] at hi hnot; omega
        have hk0 : kernS (5 * n + a) ((i : ℤ) - sh_a) D = 0 := by
          dsimp only [kernS, D]
          by_cases hpos : 0 < 5 * n + a
          . rw [if_pos hpos] at hmin ⊢; rw [if_neg (fun hc => by omega)]
          . rw [if_neg hpos] at hmin ⊢; rw [if_neg (fun hc => by omega)]
        rw [hk0, mul_zero, mul_zero]
      rw [htrim_i]
      refine sum_congr rfl fun i hi => ?_
      have hiq : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
      congr 1
      dsimp only [alTermS, kernS, D]
      rw [if_neg (by omega : ¬(a = 0 /\ n = 0))]
      set sgn : ℤ := if Even n then 1 else -1
      have hdiff_eq : (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - ((i : ℤ) - sh_a) =
          ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n) := by omega
      by_cases hpos : 0 < 5 * n + a
      . rw [if_pos hpos, if_pos hpos, hdiff_eq]
        have hle_iff : (i : ℤ) - sh_a ≤ (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
            4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n ≤ ((q - i : ℕ) : ℤ) := by omega
        by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n ≤ ((q - i : ℕ) : ℤ) /\
            5 * n + a ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
        . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc, mul_one]
        . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
      . rw [if_neg hpos, if_neg hpos, hdiff_eq]
        have hle_iff : (i : ℤ) - sh_a + -(5 * n + a) ≤ (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
            4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + -(5 * n + a) ≤ ((q - i : ℕ) : ℤ) := by omega
        by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + -(5 * n + a) ≤ ((q - i : ℕ) : ℤ) /\
            -(5 * n + a) ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
        . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc, mul_neg_one]
        . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
    rw [sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hiq : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [<- mul_sum, alSShift_coeff_eq_sum 4 a (u + 5) (q - i) B (by dsimp [B]; omega)]
  . ext q
    rw [evalZPS_coeff, deltaZ_monomial_zero_mul,
      evalZCoeff_monomial_mul', map_add, ps_coeff_mul, ps_coeff_mul, <- sum_add_distrib]
    let B : ℤ := (q : ℤ) + |4| + |a| + |u + 5| + 20
    have hB_st : |(q : ℤ) - (4 + sh_a)| + |a| + |u| + 10 ≤ B := by
      have h1 := abs_sub (q : ℤ) (4 + sh_a)
      have h2 : |(q : ℤ)| = (q : ℤ) := abs_of_nonneg (natCast_nonneg q)
      have h3 : |4 + sh_a| = 4 + sh_a := abs_of_nonneg (by omega)
      have h4 : |u| ≤ |u + 5| + 5 := by
        have := abs_add_le (u + 5) (-5); rw [show (u + 5) + -5 = u by ring, show |(-5 : ℤ)| = 5 by norm_num] at this; linarith
      have h5 : |(4 : ℤ)| = 4 := by norm_num
      have ha_bd := abs_le.1 ha2
      dsimp [B, sh_a] at *; split_ifs at * <;> omega
    have hsw := hswap 1 ((q : ℤ) - (4 + sh_a)) B hB_st
    simp only [one_ne_zero, ↓reduceIte] at hsw; rw [hsw]
    have hterm : ∀ n ∈ Icc (-B) B,
        (if Even n then (1 : ℤ) else -1) *
          evalZCoeff (1 : ℤˣ) 0 (deltaZ (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))))
            ((q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) =
        ∑ i ∈ range (q + 1),
          (PowerSeries.coeff i J1 * alTermS 4 a (u + 5) n (q - i) +
           PowerSeries.coeff i J0 * alTermdS 4 a (u + 5) n (q - i)) := fun n _ => by
      let D : ℤ := (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n
      let U : ℤ := max (q : ℤ) (max D (D + |5 * n + a|)) + sh_a + 1
      have hU_le : max D (D + |5 * n + a|) ≤ U := by
        dsimp [U]; linarith [le_max_right (q : ℤ) (max D (D + |5 * n + a|))]
      have hU_q : (q : ℤ) ≤ U := by dsimp [U]; linarith [le_max_left (q : ℤ) (max D (D + |5 * n + a|))]
      have hU_nn : 0 ≤ U + sh_a := by omega
      have hUt : ((U + sh_a).toNat : ℤ) = U + sh_a := Int.toNat_of_nonneg hU_nn
      rw [(evalZCoeff_shift_JDiv a n (hnd n) (-sh_a) hvanJ hvanDJ).2 D U hU_le, mul_sum]
      have hre : ∑ r ∈ Icc (-sh_a) U,
            (if Even n then (1 : ℤ) else -1) *
              (evalZCoeff (1 : ℤˣ) 0 (deltaZ (shiftZ a (substQ5Hom (JProd (1 : ℤˣ))))) r * kernS (5 * n + a) r D +
               evalZCoeff (1 : ℤˣ) 0 (shiftZ a (substQ5Hom (JProd (1 : ℤˣ)))) r * kernD (5 * n + a) r D) =
          ∑ i ∈ range ((U + sh_a).toNat + 1),
            (PowerSeries.coeff i J1 * ((if Even n then (1 : ℤ) else -1) * kernS (5 * n + a) ((i : ℤ) - sh_a) D) +
             PowerSeries.coeff i J0 * ((if Even n then (1 : ℤ) else -1) * kernD (5 * n + a) ((i : ℤ) - sh_a) D)) := by
        refine sum_bij (fun r _ => (r + sh_a).toNat)
          (fun r hr => mem_range.2 (by rw [mem_Icc] at hr; omega))
          (fun r1 hr1 r2 hr2 h => by rw [mem_Icc] at hr1 hr2; omega)
          (fun i hi => ⟨(i : ℤ) - sh_a, mem_Icc.2 ⟨by omega, by rw [mem_range] at hi; omega⟩, by omega⟩)
          (fun r hr => by
            rw [mem_Icc] at hr; rw [hJ0_c, hJ1_c, Int.toNat_of_nonneg (by omega), add_sub_cancel_right]; ring)
      rw [hre]
      have hmin := four_add_pent_kern_nonneg a u n ha2 hu
      have htrim_i : ∑ i ∈ range ((U + sh_a).toNat + 1),
            (PowerSeries.coeff i J1 * ((if Even n then (1 : ℤ) else -1) * kernS (5 * n + a) ((i : ℤ) - sh_a) D) +
             PowerSeries.coeff i J0 * ((if Even n then (1 : ℤ) else -1) * kernD (5 * n + a) ((i : ℤ) - sh_a) D)) =
          ∑ i ∈ range (q + 1),
            (PowerSeries.coeff i J1 * ((if Even n then (1 : ℤ) else -1) * kernS (5 * n + a) ((i : ℤ) - sh_a) D) +
             PowerSeries.coeff i J0 * ((if Even n then (1 : ℤ) else -1) * kernD (5 * n + a) ((i : ℤ) - sh_a) D)) := by
        symm; refine sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
        have hgt : q < i := by simp only [mem_range] at hi hnot; omega
        have hkS0 : kernS (5 * n + a) ((i : ℤ) - sh_a) D = 0 := by
          dsimp only [kernS, D]
          by_cases hpos : 0 < 5 * n + a
          . rw [if_pos hpos] at hmin ⊢; rw [if_neg (fun hc => by omega)]
          . rw [if_neg hpos] at hmin ⊢; rw [if_neg (fun hc => by omega)]
        have hkD0 : kernD (5 * n + a) ((i : ℤ) - sh_a) D = 0 := by
          dsimp only [kernD, D]
          have hge : (if 0 < 5 * n + a then 0 else -(5 * n + a)) ≤ |5 * n + a| := by
            split_ifs with hp
            . exact abs_nonneg _
            . rw [abs_of_nonpos (by omega)]
          rw [if_neg (fun hc => by omega)]
        rw [hkS0, hkD0]; ring
      rw [htrim_i]
      refine sum_congr rfl fun i hi => ?_
      have hiq : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hdiff_eq : (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - ((i : ℤ) - sh_a) =
          ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n) := by omega
      congr 1
      . congr 1; dsimp only [alTermS, kernS, D]
        rw [if_neg (by omega : ¬(a = 0 /\ n = 0))]
        set sgn : ℤ := if Even n then 1 else -1
        by_cases hpos : 0 < 5 * n + a
        . rw [if_pos hpos, if_pos hpos, hdiff_eq]
          have hle_iff : (i : ℤ) - sh_a ≤ (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
              4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n ≤ ((q - i : ℕ) : ℤ) := by omega
          by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n ≤ ((q - i : ℕ) : ℤ) /\
              5 * n + a ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
          . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc, mul_one]
          . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
        . rw [if_neg hpos, if_neg hpos, hdiff_eq]
          have hle_iff : (i : ℤ) - sh_a + -(5 * n + a) ≤ (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
              4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + -(5 * n + a) ≤ ((q - i : ℕ) : ℤ) := by omega
          by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + -(5 * n + a) ≤ ((q - i : ℕ) : ℤ) /\
              -(5 * n + a) ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
          . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc, mul_neg_one]
          . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
      . congr 1; dsimp only [alTermdS, kernD, D]
        rw [if_neg (by omega : ¬(a = 0 /\ n = 0)), if_neg (abs_ne_zero.2 (hnd n)), hdiff_eq]
        set sgn : ℤ := if Even n then 1 else -1
        have hle_iff : (i : ℤ) - sh_a + |5 * n + a| ≤ (q : ℤ) - (4 + sh_a) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
            4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + |5 * n + a| ≤ ((q - i : ℕ) : ℤ) := by omega
        by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + |5 * n + a| ≤ ((q - i : ℕ) : ℤ) /\
            |5 * n + a| ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
        . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc]
        . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
    rw [sum_congr rfl hterm, sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have hiq : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [sum_add_distrib, <- mul_sum, <- mul_sum,
      alSShift_coeff_eq_sum 4 a (u + 5) (q - i) B (by dsimp [B]; omega),
      aldSShift_coeff_eq_sum 4 a (u + 5) (q - i) B (by dsimp [B]; omega)]
lemma evalZPS_evalQ5_STilde_zero (u : ℤ) (hu : |u + 5| ≤ 11) :
    let F := monomial 0 4 (1 : ℤ) * evalQ5 (STilde (laurentT ^ (0 : ℤ)) (laurentT ^ u) 1) (Bounded5_STilde_Tpow 0 u)
    evalZPS (1 : ℤˣ) 0 F = X ^ 4 * E5Z ^ 2 /\
    evalZPS (1 : ℤˣ) 0 (deltaZ F) = -(E5Z ^ 2 * alSShift 4 0 (u + 5)) /\
    evalZPS (1 : ℤˣ) 0 (deltaZ (deltaZ F)) =
      -(2 * X ^ 4 * E5Z ^ 2 * D0Z + E5Z ^ 2 * alSShift 4 0 (u + 5) + 2 * E5Z ^ 2 * aldSShift 4 0 (u + 5)) := by
  intro F
  obtain ⟨hnnJ0, hJ0_val, hJ0_d1, hJ0_d2⟩ := evalZPS_substQ5_J_a0_jets
  obtain ⟨hnnD0, hD0_val, hD0_d1, hD0_d2⟩ := evalZPS_substQ5_JDiv0_jets
  have hJ0_c : ∀ r, evalZCoeff (1 : ℤˣ) 0 (substQ5Hom (JProd (1 : ℤˣ))) r = 0 := fun r => by
    by_cases hr : 0 ≤ r
    . have h1 := congrArg (PowerSeries.coeff r.toNat) hJ0_val
      rw [evalZPS_coeff, Int.toNat_of_nonneg hr, map_zero] at h1; exact h1
    . exact evalZCoeff_zero_of_minSlope0 _ hnnJ0 r (by omega)
  have hdJ0_van : ∀ r, r < 0 -> evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) r = 0 :=
    evalZCoeff_zero_of_minSlope0 _ (minSlope0_deltaZ _ hnnJ0)
  have hd2J0_van : ∀ r, r < 0 -> evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JProd (1 : ℤˣ))))) r = 0 :=
    evalZCoeff_zero_of_minSlope0 _ (minSlope0_deltaZ _ (minSlope0_deltaZ _ hnnJ0))
  have hdJ0_c : ∀ i : ℕ, evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) (i : ℤ) =
      -PowerSeries.coeff i (E5Z ^ 2) := fun i => by
    have h1 := congrArg (PowerSeries.coeff i) hJ0_d1
    rwa [evalZPS_coeff, map_neg] at h1
  have hd2J0_c : ∀ i : ℕ, evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JProd (1 : ℤˣ))))) (i : ℤ) =
      -PowerSeries.coeff i (E5Z ^ 2) := fun i => by
    have h1 := congrArg (PowerSeries.coeff i) hJ0_d2
    rwa [evalZPS_coeff, map_neg] at h1
  have hJDiv_0 : JDiv (1 : ℤˣ) 0 = JDiv0 (1 : ℤˣ) := by
    unfold JDiv; simp [shiftZ_zero, show monomial 0 0 (1 : ℤ) = 1 from rfl]
  have hswap : ∀ (deg : ℕ) (d B : ℤ), |d| + |u| + 10 ≤ B ->
      evalZCoeff (1 : ℤˣ) 0 (if deg = 0 then evalQ5 (STilde (laurentT ^ (0 : ℤ)) (laurentT ^ u) 1) (Bounded5_STilde_Tpow 0 u)
        else if deg = 1 then deltaZ (evalQ5 (STilde (laurentT ^ (0 : ℤ)) (laurentT ^ u) 1) (Bounded5_STilde_Tpow 0 u))
        else deltaZ (deltaZ (evalQ5 (STilde (laurentT ^ (0 : ℤ)) (laurentT ^ u) 1) (Bounded5_STilde_Tpow 0 u)))) d =
      ∑ n ∈ Icc (-B) B, (if Even n then (1 : ℤ) else -1) *
        evalZCoeff (1 : ℤˣ) 0 (if deg = 0 then substQ5Hom (JDiv (1 : ℤˣ) n)
          else if deg = 1 then deltaZ (substQ5Hom (JDiv (1 : ℤˣ) n))
          else deltaZ (deltaZ (substQ5Hom (JDiv (1 : ℤˣ) n)))) (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) := by
    intro deg d B hB
    classical
    let G := evalQ5 (STilde (laurentT ^ (0 : ℤ)) (laurentT ^ u) 1) (Bounded5_STilde_Tpow 0 u)
    let fG := if deg = 0 then G else if deg = 1 then deltaZ G else deltaZ (deltaZ G)
    let fJ : ℤ -> TS ℤ := fun n =>
      if deg = 0 then substQ5Hom (JDiv (1 : ℤˣ) n)
      else if deg = 1 then deltaZ (substQ5Hom (JDiv (1 : ℤˣ) n))
      else deltaZ (deltaZ (substQ5Hom (JDiv (1 : ℤˣ) n)))
    let M1 := (fG.finite_below 0 d).toFinset.image Prod.fst
    let M2 := (Icc (-B) B).biUnion fun n =>
      ((fJ n).finite_below 0 (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n)).toFinset.image Prod.fst
    let M := M1 ∪ M2
    change evalZCoeff (1 : ℤˣ) 0 fG d = ∑ n ∈ Icc (-B) B, (if Even n then (1 : ℤ) else -1) *
      evalZCoeff (1 : ℤˣ) 0 (fJ n) (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n)
    rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 fG d M (fun m hm =>
      mem_union_left _ (mem_image.2 ⟨(m, d), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩))]
    have hR : ∀ n ∈ Icc (-B) B,
        evalZCoeff (1 : ℤˣ) 0 (fJ n) (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) =
        ∑ m ∈ M, (fJ n).coeff m (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) := by
      intro n hn
      rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 _ _ M (fun m hm =>
        mem_union_right _ (Finset.mem_biUnion.2 ⟨n, hn, mem_image.2 ⟨(m, d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n),
          (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩⟩))]
      refine sum_congr rfl fun m _ => by simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero]
    conv_rhs => rw [sum_congr rfl fun n hn => by rw [hR n hn, mul_sum], sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero]
    have hst := evalQ5_STilde_Tpow_coeff 0 u m d B (by simp only [abs_zero, add_zero]; exact hB)
    simp only [shiftZ_zero] at hst
    dsimp only [fG, fJ]
    by_cases h0 : deg = 0
    . simp only [h0, ↓reduceIte]; exact hst
    . simp only [h0, ↓reduceIte]
      by_cases h1 : deg = 1
      . simp only [h1, ↓reduceIte, deltaZ_coeff]; rw [hst, mul_sum]
        refine sum_congr rfl fun n _ => by ring
      . simp only [h1, ↓reduceIte, deltaZ_coeff]; rw [hst, mul_sum, mul_sum]
        refine sum_congr rfl fun n _ => by ring
  have hmin_n : ∀ n : ℤ, 0 ≤ 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + (if 0 < 5 * n then 0 else -(5 * n)) := fun n => by
    simpa only [add_zero] using four_add_pent_kern_nonneg 0 u n (by norm_num) hu
  refine ⟨?_, ?_, ?_⟩
  . ext q
    rw [evalZPS_coeff, evalZCoeff_monomial_mul', PowerSeries.coeff_X_pow_mul']
    let B : ℤ := (q : ℤ) + |u| + 20
    have hB_st : |(q : ℤ) - 4| + |u| + 10 ≤ B := by
      have h1 := abs_sub (q : ℤ) 4
      have h2 : |(q : ℤ)| = (q : ℤ) := abs_of_nonneg (natCast_nonneg q)
      have h3 : |(4 : ℤ)| = 4 := by norm_num
      dsimp [B]; omega
    have hsw := hswap 0 ((q : ℤ) - 4) B hB_st
    simp only [↓reduceIte] at hsw; rw [hsw]
    have h0in : (0 : ℤ) ∈ Icc (-B) B := mem_Icc.2 ⟨by have := abs_nonneg u; dsimp [B]; omega, by have := abs_nonneg u; dsimp [B]; omega⟩
    rw [<- Finset.add_sum_erase _ _ h0in]
    have hrest : ∑ n ∈ (Icc (-B) B).erase 0, (if Even n then (1 : ℤ) else -1) *
        evalZCoeff (1 : ℤˣ) 0 (substQ5Hom (JDiv (1 : ℤˣ) n)) ((q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) = 0 := by
      refine sum_eq_zero fun n hn => by
        rw [(evalZCoeff_JDiv_a0_ne n (Finset.mem_erase.1 hn).1 hJ0_c hdJ0_van hd2J0_van).1, mul_zero]
    rw [hrest, add_zero, hJDiv_0]
    simp only [Even.zero, ↓reduceIte, one_mul, zero_mul, Int.zero_ediv, mul_zero, sub_zero]
    by_cases hq4 : 4 ≤ q
    . rw [if_pos hq4, <- hD0_val, evalZPS_coeff]; congr 1; omega
    . rw [if_neg hq4]; exact evalZCoeff_zero_of_minSlope0 _ hnnD0 ((q : ℤ) - 4) (by omega)
  . ext q
    rw [evalZPS_coeff, deltaZ_monomial_zero_mul,
      evalZCoeff_monomial_mul', map_neg, ps_coeff_mul]
    let B : ℤ := (q : ℤ) + |4| + |0| + |u + 5| + 20
    have hB_st : |(q : ℤ) - 4| + |u| + 10 ≤ B := by
      have h1 := abs_sub (q : ℤ) 4
      have h2 : |(q : ℤ)| = (q : ℤ) := abs_of_nonneg (natCast_nonneg q)
      have h3 : |(4 : ℤ)| = 4 := by norm_num
      have h4 : |u| ≤ |u + 5| + 5 := by
        have := abs_add_le (u + 5) (-5); rw [show (u + 5) + -5 = u by ring, show |(-5 : ℤ)| = 5 by norm_num] at this; linarith
      have h5 : |(0 : ℤ)| = 0 := by norm_num
      dsimp [B]; omega
    have hsw := hswap 1 ((q : ℤ) - 4) B hB_st
    simp only [one_ne_zero, ↓reduceIte] at hsw; rw [hsw]
    have hterm : ∀ n ∈ Icc (-B) B,
        (if Even n then (1 : ℤ) else -1) *
          evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JDiv (1 : ℤˣ) n))) ((q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) =
        ∑ i ∈ range (q + 1), -(PowerSeries.coeff i (E5Z ^ 2) * alTermS 4 0 (u + 5) n (q - i)) := fun n _ => by
      by_cases hn0 : n = 0
      . subst hn0; rw [hJDiv_0]
        have h0c : evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JDiv0 (1 : ℤˣ)))) ((q : ℤ) - 4 - 5 * (0 * (3 * 0 + 1) / 2) - (u + 5) * 0) = 0 := by
          by_cases hq4 : 4 ≤ q
          . have h1 := congrArg (PowerSeries.coeff (q - 4)) hD0_d1
            rw [evalZPS_coeff, map_zero] at h1
            convert h1 using 2; omega
          . exact evalZCoeff_zero_of_minSlope0 _ (minSlope0_deltaZ _ hnnD0) _ (by simp; omega)
        rw [h0c, mul_zero]; symm; refine sum_eq_zero fun i _ => by simp [alTermS]
      . let D : ℤ := (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n
        let U : ℤ := max (q : ℤ) (max D (D + |5 * n|)) + 1
        have hU_le : max D (D + |5 * n|) ≤ U := by dsimp [U]; linarith [le_max_right (q : ℤ) (max D (D + |5 * n|))]
        have hU_q : (q : ℤ) ≤ U := by dsimp [U]; linarith [le_max_left (q : ℤ) (max D (D + |5 * n|))]
        have hU_nn : 0 ≤ U := by omega
        have hUt : (U.toNat : ℤ) = U := Int.toNat_of_nonneg hU_nn
        rw [(evalZCoeff_JDiv_a0_ne n hn0 hJ0_c hdJ0_van hd2J0_van).2.1 D U hU_le, mul_sum]
        have hre : ∑ r ∈ Icc 0 U, (if Even n then (1 : ℤ) else -1) *
              (evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) r * kernS (5 * n) r D) =
            ∑ i ∈ range (U.toNat + 1), -(PowerSeries.coeff i (E5Z ^ 2) * ((if Even n then (1 : ℤ) else -1) * kernS (5 * n) (i : ℤ) D)) := by
          refine sum_bij (fun r _ => r.toNat)
            (fun r hr => mem_range.2 (by rw [mem_Icc] at hr; omega))
            (fun r1 hr1 r2 hr2 h => by rw [mem_Icc] at hr1 hr2; omega)
            (fun i hi => ⟨(i : ℤ), mem_Icc.2 ⟨by omega, by rw [mem_range] at hi; omega⟩, by omega⟩)
            (fun r hr => by
              rw [mem_Icc] at hr
              have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr.1
              conv_lhs => rw [<- hr_eq]
              rw [hdJ0_c]; ring)
        rw [hre]
        have htrim : ∑ i ∈ range (U.toNat + 1), -(PowerSeries.coeff i (E5Z ^ 2) * ((if Even n then (1 : ℤ) else -1) * kernS (5 * n) (i : ℤ) D)) =
            ∑ i ∈ range (q + 1), -(PowerSeries.coeff i (E5Z ^ 2) * ((if Even n then (1 : ℤ) else -1) * kernS (5 * n) (i : ℤ) D)) := by
          symm; refine sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
          have hgt : q < i := by simp only [mem_range] at hi hnot; omega
          have hm := hmin_n n
          have hk0 : kernS (5 * n) (i : ℤ) D = 0 := by
            dsimp only [kernS, D]
            by_cases hpos : 0 < 5 * n
            . rw [if_pos hpos] at hm ⊢; rw [if_neg (fun hc => by omega)]
            . rw [if_neg hpos] at hm ⊢; rw [if_neg (fun hc => by omega)]
          rw [hk0]; ring
        rw [htrim]; refine sum_congr rfl fun i hi => ?_
        have hiq : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
        congr 2; dsimp only [alTermS, kernS, D]
        rw [if_neg (by omega : ¬((0 : ℤ) = 0 /\ n = 0)), add_zero]
        set sgn : ℤ := if Even n then 1 else -1
        have hdiff_eq : (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - (i : ℤ) =
            ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n) := by omega
        by_cases hpos : 0 < 5 * n
        . rw [if_pos hpos, if_pos hpos, hdiff_eq]
          have hle_iff : (i : ℤ) ≤ (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
              4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n ≤ ((q - i : ℕ) : ℤ) := by omega
          by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n ≤ ((q - i : ℕ) : ℤ) /\
              5 * n ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
          . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc, mul_one]
          . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
        . rw [if_neg hpos, if_neg hpos, hdiff_eq]
          have hle_iff : (i : ℤ) + -(5 * n) ≤ (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
              4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + -(5 * n) ≤ ((q - i : ℕ) : ℤ) := by omega
          by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + -(5 * n) ≤ ((q - i : ℕ) : ℤ) /\
              -(5 * n) ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
          . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc, mul_neg_one]
          . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
    rw [sum_congr rfl hterm, sum_comm, <- sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hiq : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [sum_neg_distrib, <- mul_sum, alSShift_coeff_eq_sum 4 0 (u + 5) (q - i) B (by dsimp [B]; omega)]
  . ext q
    rw [evalZPS_coeff, deltaZ_monomial_zero_mul, deltaZ_monomial_zero_mul,
      evalZCoeff_monomial_mul']
    let B : ℤ := (q : ℤ) + |4| + |0| + |u + 5| + 20
    have hB_st : |(q : ℤ) - 4| + |u| + 10 ≤ B := by
      have h1 := abs_sub (q : ℤ) 4
      have h2 : |(q : ℤ)| = (q : ℤ) := abs_of_nonneg (natCast_nonneg q)
      have h3 : |(4 : ℤ)| = 4 := by norm_num
      have h4 : |u| ≤ |u + 5| + 5 := by
        have := abs_add_le (u + 5) (-5); rw [show (u + 5) + -5 = u by ring, show |(-5 : ℤ)| = 5 by norm_num] at this; linarith
      have h5 : |(0 : ℤ)| = 0 := by norm_num
      dsimp [B]; omega
    have hsw := hswap 2 ((q : ℤ) - 4) B hB_st
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hsw; rw [hsw]
    have hB_nn : 0 ≤ B := by
      have h1 := abs_nonneg (u + 5)
      have h2 : |(4 : ℤ)| = 4 := by norm_num
      have h3 : |(0 : ℤ)| = 0 := by norm_num
      dsimp [B]; omega
    have h0in : (0 : ℤ) ∈ Icc (-B) B := mem_Icc.2 ⟨by omega, by omega⟩
    rw [<- Finset.add_sum_erase _ _ h0in]
    have h0_part : (if Even (0 : ℤ) then (1 : ℤ) else -1) *
          evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JDiv (1 : ℤˣ) 0))))
            ((q : ℤ) - 4 - 5 * (0 * (3 * 0 + 1) / 2) - (u + 5) * 0) =
        PowerSeries.coeff q (-(2 * X ^ 4 * E5Z ^ 2 * D0Z)) := by
      rw [hJDiv_0]
      simp only [Even.zero, ↓reduceIte, one_mul, zero_mul, Int.zero_ediv, mul_zero, sub_zero]
      rw [show -(2 * X ^ 4 * E5Z ^ 2 * D0Z) = X ^ 4 * (-(2 * E5Z ^ 2 * D0Z)) by ring,
        PowerSeries.coeff_X_pow_mul', <- hD0_d2]
      by_cases hq4 : 4 ≤ q
      . rw [if_pos hq4, evalZPS_coeff]; congr 1; omega
      . rw [if_neg hq4]; exact evalZCoeff_zero_of_minSlope0 _ (minSlope0_deltaZ _ (minSlope0_deltaZ _ hnnD0)) _ (by omega)
    rw [h0_part]
    have hterm_ne : ∀ n ∈ (Icc (-B) B).erase 0,
        (if Even n then (1 : ℤ) else -1) *
          evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JDiv (1 : ℤˣ) n))))
            ((q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) =
        ∑ i ∈ range (q + 1),
          -(PowerSeries.coeff i (E5Z ^ 2) * (alTermS 4 0 (u + 5) n (q - i) + 2 * alTermdS 4 0 (u + 5) n (q - i))) := by
      intro n hn
      have hn0 : n ≠ 0 := (Finset.mem_erase.1 hn).1
      let D : ℤ := (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n
      let U : ℤ := max (q : ℤ) (max D (D + |5 * n|)) + 1
      have hU_le : max D (D + |5 * n|) ≤ U := by dsimp [U]; linarith [le_max_right (q : ℤ) (max D (D + |5 * n|))]
      have hU_q : (q : ℤ) ≤ U := by dsimp [U]; linarith [le_max_left (q : ℤ) (max D (D + |5 * n|))]
      have hU_nn : 0 ≤ U := by omega
      have hUt : (U.toNat : ℤ) = U := Int.toNat_of_nonneg hU_nn
      rw [(evalZCoeff_JDiv_a0_ne n hn0 hJ0_c hdJ0_van hd2J0_van).2.2 D U hU_le, mul_sum]
      have hre : ∑ r ∈ Icc 0 U, (if Even n then (1 : ℤ) else -1) *
            (evalZCoeff (1 : ℤˣ) 0 (deltaZ (deltaZ (substQ5Hom (JProd (1 : ℤˣ))))) r * kernS (5 * n) r D +
             2 * evalZCoeff (1 : ℤˣ) 0 (deltaZ (substQ5Hom (JProd (1 : ℤˣ)))) r * kernD (5 * n) r D) =
          ∑ i ∈ range (U.toNat + 1),
            -(PowerSeries.coeff i (E5Z ^ 2) *
              ((if Even n then (1 : ℤ) else -1) * kernS (5 * n) (i : ℤ) D +
               2 * ((if Even n then (1 : ℤ) else -1) * kernD (5 * n) (i : ℤ) D))) := by
        refine sum_bij (fun r _ => r.toNat)
          (fun r hr => mem_range.2 (by rw [mem_Icc] at hr; omega))
          (fun r1 hr1 r2 hr2 h => by rw [mem_Icc] at hr1 hr2; omega)
          (fun i hi => ⟨(i : ℤ), mem_Icc.2 ⟨by omega, by rw [mem_range] at hi; omega⟩, by omega⟩)
          (fun r hr => by
            rw [mem_Icc] at hr
            have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr.1
            conv_lhs => rw [<- hr_eq]
            rw [hdJ0_c, hd2J0_c]; ring)
      rw [hre]
      have htrim : ∑ i ∈ range (U.toNat + 1),
            -(PowerSeries.coeff i (E5Z ^ 2) *
              ((if Even n then (1 : ℤ) else -1) * kernS (5 * n) (i : ℤ) D +
               2 * ((if Even n then (1 : ℤ) else -1) * kernD (5 * n) (i : ℤ) D))) =
          ∑ i ∈ range (q + 1),
            -(PowerSeries.coeff i (E5Z ^ 2) *
              ((if Even n then (1 : ℤ) else -1) * kernS (5 * n) (i : ℤ) D +
               2 * ((if Even n then (1 : ℤ) else -1) * kernD (5 * n) (i : ℤ) D))) := by
        symm; refine sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
        have hgt : q < i := by simp only [mem_range] at hi hnot; omega
        have hm := hmin_n n
        have hkS0 : kernS (5 * n) (i : ℤ) D = 0 := by
          dsimp only [kernS, D]
          by_cases hpos : 0 < 5 * n
          . rw [if_pos hpos] at hm ⊢; rw [if_neg (fun hc => by omega)]
          . rw [if_neg hpos] at hm ⊢; rw [if_neg (fun hc => by omega)]
        have hkD0 : kernD (5 * n) (i : ℤ) D = 0 := by
          dsimp only [kernD, D]
          have hge : (if 0 < 5 * n then 0 else -(5 * n)) ≤ |5 * n| := by
            split_ifs with hp
            . exact abs_nonneg _
            . rw [abs_of_nonpos (by omega)]
          rw [if_neg (fun hc => by omega)]
        rw [hkS0, hkD0]; ring
      rw [htrim]; refine sum_congr rfl fun i hi => ?_
      have hiq : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hdiff_eq : (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - (i : ℤ) =
          ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n) := by omega
      congr 2; congr 1
      . dsimp only [alTermS, kernS, D]
        rw [if_neg (by omega : ¬((0 : ℤ) = 0 /\ n = 0)), add_zero]
        set sgn : ℤ := if Even n then 1 else -1
        by_cases hpos : 0 < 5 * n
        . rw [if_pos hpos, if_pos hpos, hdiff_eq]
          have hle_iff : (i : ℤ) ≤ (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
              4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n ≤ ((q - i : ℕ) : ℤ) := by omega
          by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n ≤ ((q - i : ℕ) : ℤ) /\
              5 * n ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
          . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc, mul_one]
          . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
        . rw [if_neg hpos, if_neg hpos, hdiff_eq]
          have hle_iff : (i : ℤ) + -(5 * n) ≤ (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
              4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + -(5 * n) ≤ ((q - i : ℕ) : ℤ) := by omega
          by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + -(5 * n) ≤ ((q - i : ℕ) : ℤ) /\
              -(5 * n) ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
          . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc, mul_neg_one]
          . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
      . congr 1; dsimp only [alTermdS, kernD, D]
        rw [if_neg (by omega : ¬((0 : ℤ) = 0 /\ n = 0)), add_zero, if_neg (abs_ne_zero.2 (by omega)), hdiff_eq]
        set sgn : ℤ := if Even n then 1 else -1
        have hle_iff : (i : ℤ) + |5 * n| ≤ (q : ℤ) - 4 - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n ↔
            4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + |5 * n| ≤ ((q - i : ℕ) : ℤ) := by omega
        by_cases hc : 4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n + |5 * n| ≤ ((q - i : ℕ) : ℤ) /\
            |5 * n| ∣ ((q - i : ℕ) : ℤ) - (4 + 5 * (n * (3 * n + 1) / 2) + (u + 5) * n)
        . rw [if_pos ⟨hle_iff.2 hc.1, hc.2⟩, if_pos hc]
        . rw [if_neg (fun h => hc ⟨hle_iff.1 h.1, h.2⟩), if_neg hc, mul_zero]
    rw [sum_congr rfl hterm_ne]
    have hreins : ∑ n ∈ (Icc (-B) B).erase 0, ∑ i ∈ range (q + 1),
          -(PowerSeries.coeff i (E5Z ^ 2) * (alTermS 4 0 (u + 5) n (q - i) + 2 * alTermdS 4 0 (u + 5) n (q - i))) =
        ∑ n ∈ Icc (-B) B, ∑ i ∈ range (q + 1),
          -(PowerSeries.coeff i (E5Z ^ 2) * (alTermS 4 0 (u + 5) n (q - i) + 2 * alTermdS 4 0 (u + 5) n (q - i))) := by
      rw [<- Finset.add_sum_erase _ _ h0in]
      have hz : ∑ i ∈ range (q + 1), -(PowerSeries.coeff i (E5Z ^ 2) * (alTermS 4 0 (u + 5) 0 (q - i) + 2 * alTermdS 4 0 (u + 5) 0 (q - i))) = 0 :=
        sum_eq_zero fun i _ => by simp [alTermS, alTermdS]
      rw [hz, zero_add]
    rw [hreins, sum_comm]
    have hrhs_split : PowerSeries.coeff q (-(2 * X ^ 4 * E5Z ^ 2 * D0Z +
          E5Z ^ 2 * alSShift 4 0 (u + 5) + 2 * E5Z ^ 2 * aldSShift 4 0 (u + 5))) =
        PowerSeries.coeff q (-(2 * X ^ 4 * E5Z ^ 2 * D0Z)) +
        ∑ i ∈ range (q + 1),
          -(PowerSeries.coeff i (E5Z ^ 2) * (PowerSeries.coeff (q - i) (alSShift 4 0 (u + 5)) +
            2 * PowerSeries.coeff (q - i) (aldSShift 4 0 (u + 5)))) := by
      rw [show -(2 * X ^ 4 * E5Z ^ 2 * D0Z + E5Z ^ 2 * alSShift 4 0 (u + 5) +
            2 * E5Z ^ 2 * aldSShift 4 0 (u + 5)) =
          -(2 * X ^ 4 * E5Z ^ 2 * D0Z) - E5Z ^ 2 * (alSShift 4 0 (u + 5) + 2 * aldSShift 4 0 (u + 5)) by ring,
        map_sub, sub_eq_add_neg, ps_coeff_mul, <- sum_neg_distrib]
      congr 1; refine sum_congr rfl fun i _ => by
        rw [map_add, show (2 : PS ℤ) * aldSShift 4 0 (u + 5) = PowerSeries.C 2 * aldSShift 4 0 (u + 5) from rfl,
          coeff_C_mul]
    rw [hrhs_split]; congr 1
    refine sum_congr rfl fun i hi => ?_
    have hiq : i ≤ q := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [sum_neg_distrib, <- mul_sum, sum_add_distrib, <- mul_sum,
      alSShift_coeff_eq_sum 4 0 (u + 5) (q - i) B (by dsimp [B]; omega),
      aldSShift_coeff_eq_sum 4 0 (u + 5) (q - i) B (by dsimp [B]; omega)]


private lemma coeff_X_pow_invOneSubPS_one_sq (m n : ℕ) (hm : 0 < m) :
    PowerSeries.coeff n (X ^ m * invOneSubPS (1 : ℤ) m ^ 2) =
      if m ∣ n /\ m ≤ n then ((n / m : ℕ) : ℤ) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : m ≤ n
  . rw [if_pos hle, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (invOneSubPS (1 : ℤ) m) * PowerSeries.coeff j (invOneSubPS (1 : ℤ) m))]
    simp_rw [invOneSubPS_coeff (1 : ℤ) hm, one_pow]
    by_cases hd : m ∣ n
    . rw [if_pos ⟨hd, hle⟩]
      rcases hd with ⟨t, rfl⟩
      have ht1 : 1 ≤ t := by
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht; · simp at hle; omega
        . omega
      rw [Nat.mul_div_cancel_left t hm]
      have hterm : ∀ k ∈ range (m * t - m + 1),
          (if m ∣ k then (1 : ℤ) else 0) * (if m ∣ (m * t - m - k) then (1 : ℤ) else 0) =
            if m ∣ k then (1 : ℤ) else 0 := fun k hk => by
        rw [mem_range] at hk
        by_cases hdk : m ∣ k
        . rw [if_pos hdk, one_mul, if_pos]
          rcases hdk with ⟨j, rfl⟩
          exact ⟨t - 1 - j, by have h1 : m * (t - 1) = m * t - m := (by rw [Nat.mul_sub, mul_one]); rw [<- h1, <- Nat.mul_sub]⟩
        . rw [if_neg hdk, zero_mul]
      rw [sum_congr rfl hterm, <- Finset.sum_filter]
      have hbij : ((range (m * t - m + 1)).filter (fun k => m ∣ k)).card = t := by
        conv_rhs => rw [<- Finset.card_range t]
        refine Finset.card_bij (fun k _ => k / m) (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ h => ?_) (fun j hj => ?_)
        . simp only [mem_filter, mem_range] at hk ⊢
          rcases hk.2 with ⟨j, rfl⟩
          rw [Nat.mul_div_cancel_left j hm]
          have h1 : m * (t - 1) = m * t - m := by rw [Nat.mul_sub, mul_one]
          have : m * j ≤ m * (t - 1) := by omega
          have : j ≤ t - 1 := Nat.le_of_mul_le_mul_left this hm
          omega
        . simp only [mem_filter] at hk₁ hk₂
          rcases hk₁.2 with ⟨j₁, rfl⟩; rcases hk₂.2 with ⟨j₂, rfl⟩
          rw [Nat.mul_div_cancel_left j₁ hm, Nat.mul_div_cancel_left j₂ hm] at h; rw [h]
        . rw [mem_range] at hj
          refine ⟨m * j, ?_, Nat.mul_div_cancel_left j hm⟩
          simp only [mem_filter, mem_range]
          have h1 : m * j ≤ m * (t - 1) := Nat.mul_le_mul_left m (by omega)
          have h2 : m * (t - 1) = m * t - m := by rw [Nat.mul_sub, mul_one]
          have : m ≤ m * t := hle
          exact ⟨by omega, ⟨j, rfl⟩⟩
      simp [hbij]
    . rw [if_neg (fun h => hd h.1)]
      refine sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk
      by_cases hdk : m ∣ k
      . rw [if_pos hdk, one_mul, if_neg]; intro h2
        apply hd
        have : n = m + k + (n - m - k) := by omega
        rw [this]; exact (dvd_add (dvd_refl m) hdk).add h2
      . rw [if_neg hdk, zero_mul]
  . rw [if_neg hle, if_neg (by tauto)]

private lemma D0Z_eq_divisors :
    (PowerSeries.mk fun n => ∑ d ∈ n.divisors, if d % 5 = 0 then (n / d : ℤ) else 0) = D0Z := by
  ext n; rw [coeff_mk, D0Z, coeff_mk]
  have hed : ∀ d : ℕ, ((n : ℤ) / (d : ℤ)) = ((n / d : ℕ) : ℤ) := fun d => (Int.natCast_ediv n d).symm
  simp_rw [hed]
  have hr : ∀ k ∈ Icc 1 n, PowerSeries.coeff n (X ^ (5 * k) * invOneSubPS (1 : ℤ) (5 * k) ^ 2) =
      if (5 * k) ∣ n /\ 5 * k ≤ n then ((n / (5 * k) : ℕ) : ℤ) else 0 := fun k hk =>
    coeff_X_pow_invOneSubPS_one_sq (5 * k) n (by rw [mem_Icc] at hk; omega)
  rw [sum_congr rfl hr, <- Finset.sum_filter, <- Finset.sum_filter]
  refine sum_bij (fun d _ => d / 5) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ h => ?_) (fun k hk => ?_) (fun d hd => ?_)
  . simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
    have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2)
    have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
    have h5 : 5 * (d / 5) = d := by omega
    exact ⟨⟨by omega, by omega⟩, h5.symm ▸ hd.1.1, by omega⟩
  . simp only [mem_filter] at hd₁ hd₂; omega
  . simp only [mem_filter, mem_Icc, Nat.mem_divisors] at hk ⊢
    refine ⟨5 * k, ⟨⟨hk.2.1, by omega⟩, by omega⟩, by omega⟩
  . simp only [mem_filter] at hd; have h5 : 5 * (d / 5) = d := (by omega); rw [h5]



private noncomputable def Fval (m k : ℤ) : ℤ :=
  if k < 0 then 0 else ∑ t ∈ Icc (-k) m, if t * (t - 1) / 2 = k then (if Even t then 1 else -1) else 0

private lemma two_mul_tri_div_F (t : ℤ) : 2 * (t * (t - 1) / 2) = t * (t - 1) := by
  rcases even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
  . have : (j + j) * (j + j - 1) = 2 * (j * (j + j - 1)) := by ring
    rw [this, mul_ediv_cancel_left _ (by decide)]
  . have : (2 * j + 1) * (2 * j + 1 - 1) = 2 * ((2 * j + 1) * j) := by ring
    rw [this, mul_ediv_cancel_left _ (by decide)]

private lemma Fval_support {m k : ℤ} (h : Fval m k ≠ 0) : 0 ≤ k /\ |m| ≤ k := by
  dsimp only [Fval] at h
  have hk0 : 0 ≤ k := by by_contra hlt; push Not at hlt; exact h (if_pos hlt)
  rw [if_neg (not_lt.2 hk0)] at h
  have hmlo : -k ≤ m := by
    by_contra hlt; push Not at hlt
    exact h (sum_eq_zero fun t ht => by rw [mem_Icc] at ht; omega)
  have hmhi : m ≤ k := by
    by_contra hgt; push Not at hgt
    have hsub : ∑ t ∈ Icc (-k) m, (if t * (t - 1) / 2 = k then (if Even t then (1 : ℤ) else -1) else 0) =
        ∑ t ∈ Icc (-k) (k + 1), (if t * (t - 1) / 2 = k then (if Even t then (1 : ℤ) else -1) else 0) := by
      symm; refine sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun t ht hnot => ?_
      rw [mem_Icc] at ht hnot; have h2 := two_mul_tri_div_F t
      have hgt_t : k + 1 < t := by omega
      exact if_neg (by nlinarith)
    have hzero : ∑ t ∈ Icc (-k) (k + 1), (if t * (t - 1) / 2 = k then (if Even t then (1 : ℤ) else -1) else 0) = 0 := by
      have hneg : ∑ t ∈ Icc (-k) (k + 1), (if t * (t - 1) / 2 = k then (if Even t then (1 : ℤ) else -1) else 0) =
          -(∑ t ∈ Icc (-k) (k + 1), (if t * (t - 1) / 2 = k then (if Even t then (1 : ℤ) else -1) else 0)) := by
        rw [<- sum_neg_distrib]
        refine sum_bij (fun t _ => 1 - t) (fun t ht => mem_Icc.2 (by rw [mem_Icc] at ht; omega))
          (fun _ _ _ _ h => by omega) (fun t ht => ⟨1 - t, mem_Icc.2 (by rw [mem_Icc] at ht; omega), by ring⟩) fun t _ => ?_
        have htri : (1 - t) * (1 - t - 1) / 2 = t * (t - 1) / 2 := by
          have : (1 - t) * (1 - t - 1) = t * (t - 1) := by ring
          rw [this]
        have hev : Even (1 - t) ↔ ¬Even t := by
          rcases even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
          . exact ⟨fun ⟨a, ha⟩ => by omega, fun hnt => absurd ⟨j, rfl⟩ hnt⟩
          . exact ⟨fun _ ⟨a, ha⟩ => by omega, fun _ => ⟨-j, by ring⟩⟩
        rw [htri]
        by_cases h1 : t * (t - 1) / 2 = k
        . rw [if_pos h1, if_pos h1]
          by_cases h2 : Even t
          . rw [if_pos h2, if_neg (fun h => (hev.1 h) h2)]; rfl
          . rw [if_neg h2, if_pos (hev.2 h2)]
        . rw [if_neg h1, if_neg h1, neg_zero]
      omega
    exact h (hsub.trans hzero)
  exact ⟨hk0, abs_le.2 ⟨hmlo, hmhi⟩⟩

private noncomputable def FTheta : TS ℤ where
  coeff := Fval
  finite_below := fun r N => by
    let B : ℤ := (|r| + 1) * (max 0 N + 2) + 5
    refine ((Icc (-B) B) ×ˢ (Icc 0 (max 0 N + |r| * B + 5))).finite_toSet.subset ?_
    rintro ⟨m, k⟩ ⟨hle, hne⟩
    have ⟨hk0, hmk⟩ := Fval_support hne
    have h2 : |m| ≤ k := hmk
    have hm_le : |m| ≤ B := by
      have hrb : -( |r| * |m| ) ≤ r * m := by have := neg_abs_le (r * m); rw [abs_mul] at this; linarith
      by_cases hkr : k = 0
      . subst hkr; have : m = 0 := abs_eq_zero.1 (le_antisymm hmk (abs_nonneg m))
        subst this; simp [B]; nlinarith [abs_nonneg r, le_max_left (0 : ℤ) N]
      . -- From Fval_support we actually have m^2 ≤ 2*k? Let's prove |m| ≤ B using t^2!
        -- Wait: for r ≠ 0 we need quadratic bound m^2 ≤ 2*k! Let's prove m^2 ≤ 2*k directly!
        have hsq : m * m ≤ 2 * k := by
          dsimp only [Fval] at hne; rw [if_neg (not_lt.2 hk0)] at hne
          have hex : ∃ t ∈ Icc (-k) m, t * (t - 1) / 2 = k := by
            by_contra hall; push Not at hall
            exact hne (sum_eq_zero fun t ht => if_neg (hall t ht))
          rcases hex with ⟨t, ht, htk⟩
          have h2t := two_mul_tri_div_F t
          -- Either t ≤ 0 (then 1-t ≥ 1 and m < 1-t else sum cancels!) or t ≥ 1 (then m ≥ t, impossible since then 1-t ≤ m too!)
          have hm_lt : ∀ t0 : ℤ, t0 * (t0 - 1) / 2 = k -> 1 ≤ t0 -> m < t0 := by
            intro t0 ht0 h1; by_contra hge; push Not at hge
            have h1mt : 1 - t0 ≤ m := by omega
            have hsub : ∑ u ∈ Icc (-k) m, (if u * (u - 1) / 2 = k then (if Even u then (1 : ℤ) else -1) else 0) =
                ∑ u ∈ Icc (1 - t0) t0, (if u * (u - 1) / 2 = k then (if Even u then (1 : ℤ) else -1) else 0) := by
              have h20 := two_mul_tri_div_F t0
              have hlo : -k ≤ 1 - t0 := by nlinarith
              symm; refine sum_subset (Icc_subset_Icc hlo hge) fun u hu hnot => ?_
              rw [mem_Icc] at hu hnot; refine if_neg ?_; intro hu0; have h2u := two_mul_tri_div_F u
              have : u < 1 - t0 \/ t0 < u := by omega
              rcases this with hlt | hgt <;> nlinarith
            have hzero : ∑ u ∈ Icc (1 - t0) t0, (if u * (u - 1) / 2 = k then (if Even u then (1 : ℤ) else -1) else 0) = 0 := by
              have hneg : ∑ u ∈ Icc (1 - t0) t0, (if u * (u - 1) / 2 = k then (if Even u then (1 : ℤ) else -1) else 0) =
                  -(∑ u ∈ Icc (1 - t0) t0, (if u * (u - 1) / 2 = k then (if Even u then (1 : ℤ) else -1) else 0)) := by
                rw [<- sum_neg_distrib]
                refine sum_bij (fun u _ => 1 - u) (fun u hu => mem_Icc.2 (by rw [mem_Icc] at hu; omega))
                  (fun _ _ _ _ h => by omega) (fun u hu => ⟨1 - u, mem_Icc.2 (by rw [mem_Icc] at hu; omega), by ring⟩) fun u _ => ?_
                have htri : (1 - u) * (1 - u - 1) / 2 = u * (u - 1) / 2 := by rw [show (1 - u) * (1 - u - 1) = u * (u - 1) by ring]
                have hev : Even (1 - u) ↔ ¬Even u := by
                  rcases even_or_odd u with ⟨j, rfl⟩ | ⟨j, rfl⟩
                  . exact ⟨fun ⟨a, ha⟩ => by omega, fun hnt => absurd ⟨j, rfl⟩ hnt⟩
                  . exact ⟨fun _ ⟨a, ha⟩ => by omega, fun _ => ⟨-j, by ring⟩⟩
                rw [htri]
                by_cases h1 : u * (u - 1) / 2 = k
                . rw [if_pos h1, if_pos h1]
                  by_cases h2 : Even u
                  . rw [if_pos h2, if_neg (fun h => (hev.1 h) h2)]; rfl
                  . rw [if_neg h2, if_pos (hev.2 h2)]
                . rw [if_neg h1, if_neg h1, neg_zero]
              omega
            exact hne (hsub.trans hzero)
          rw [mem_Icc] at ht
          by_cases ht1 : 1 ≤ t
          . exact absurd (hm_lt t htk ht1) (not_lt.2 ht.2)
          . have h1mt : 1 ≤ 1 - t := by omega
            have h1mt_eq : (1 - t) * (1 - t - 1) / 2 = k := by rw [show (1 - t) * (1 - t - 1) = t * (t - 1) by ring]; exact htk
            have hm_hi : m ≤ -t := by have := hm_lt (1 - t) h1mt_eq h1mt; omega
            have hle_m : |m| ≤ -t := abs_le.2 ⟨by omega, hm_hi⟩
            have : m * m = |m| * |m| := (abs_mul_abs_self m).symm
            nlinarith [abs_nonneg m]
        have hmsq : m * m = |m| * |m| := (abs_mul_abs_self m).symm
        by_contra hgt; push Not at hgt
        have hB0 : 0 ≤ B := by dsimp [B]; nlinarith [abs_nonneg r, le_max_left (0 : ℤ) N]
        have hN : N ≤ max 0 N := le_max_right 0 N
        have : 2 * |r| * |m| + 2 * max 0 N < |m| * |m| := by
          dsimp [B] at hgt
          have hM0 : 0 ≤ max (0 : ℤ) N := le_max_left 0 N
          have hR0 : 0 ≤ |r| := abs_nonneg r
          have hm0 : 0 ≤ |m| := abs_nonneg m
          have h1 : 2 * |r| + 2 ≤ |m| := by nlinarith
          have h2 : max (0 : ℤ) N + 2 ≤ |m| := by nlinarith
          nlinarith
        nlinarith
    have hk_le : k ≤ max 0 N + |r| * B + 5 := by
      have hrb : -( |r| * |m| ) ≤ r * m := by have := neg_abs_le (r * m); rw [abs_mul] at this; linarith
      have : |r| * |m| ≤ |r| * B := mul_le_mul_of_nonneg_left hm_le (abs_nonneg r)
      linarith [le_max_right (0 : ℤ) N]
    exact mem_coe.2 (mem_product.2 ⟨mem_Icc.2 (abs_le.1 hm_le), mem_Icc.2 ⟨hk0, hk_le⟩⟩)

private lemma FTheta_eq_embedPS_mul_JDiv0 :
    embedPS (eulerProd (K := ℤ)) * JDiv0 (1 : ℤˣ) = FTheta := by
  have hmul : (1 - monomial 1 0 (1 : ℤ)) * FTheta = jTheta (K := ℤ) := by
    apply eq_iff; intro m k
    rw [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero, one_mul]
    change Fval m k - Fval (m - 1) k = jTheta.coeff m k
    rw [jTheta_coeff]; simp only [eq_comm (a := k)]
    dsimp only [Fval]
    by_cases hk : k < 0
    . rw [if_pos hk, if_pos hk, sub_self, if_neg]
      have h2 := two_mul_tri_div_F m; intro heq
      have : 0 ≤ m * (m - 1) := by
        rcases le_or_gt m 0 with h0 | h0 <;> nlinarith
      omega
    . rw [if_neg hk, if_neg hk]
      by_cases hmk : -k ≤ m
      . have hins : Icc (-k) m = insert m (Icc (-k) (m - 1)) := by
          ext t; simp only [mem_Icc, mem_insert]; omega
        rw [hins, sum_insert (by simp)]
        ring
      . have he1 : Icc (-k) m = ∅ := Finset.Icc_eq_empty (by omega)
        have he2 : Icc (-k) (m - 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [he1, he2, sum_empty, sub_self, if_neg]
        have h2 := two_mul_tri_div_F m; intro heq; nlinarith
  have hjtp := jacobi_triple_product (1 : ℤˣ) (K := ℤ)
  rw [scaleZ_one] at hjtp
  have h1m : (1 - monomial 1 0 (1 : ℤ)) * JDiv0 (1 : ℤˣ) = JProd (1 : ℤˣ) := by
    simpa only [val_one] using one_sub_mul_JDiv0 (1 : ℤˣ)
  have hdiff : (1 - monomial 1 0 (1 : ℤ)) * (embedPS (eulerProd (K := ℤ)) * JDiv0 (1 : ℤˣ) - FTheta) = 0 := by
    rw [mul_sub, show (1 - monomial 1 0 (1 : ℤ)) * (embedPS (eulerProd (K := ℤ)) * JDiv0 (1 : ℤˣ)) =
      embedPS (eulerProd (K := ℤ)) * ((1 - monomial 1 0 (1 : ℤ)) * JDiv0 (1 : ℤˣ)) by ring,
      h1m, hjtp, hmul, sub_self]
  exact sub_eq_zero.1 (one_sub_monomial_mul_eq_zero (a := 1) (b := 0) (by norm_num) (1 : ℤ) hdiff)

set_option maxHeartbeats 600000 in
private lemma E5Z_mul_evalZPS_deltaZ_SS_eq (r : ℕ) (a u : ℤ) (ha : |a| ≤ 2) (hu : |u + 5| ≤ 11) :
    E5Z * evalZPS (1 : ℤˣ) 0 (deltaZ^[r] (monomial 0 (4 + (if a < 0 then -a else 0)) (1 : ℤ) *
      evalQ5 (STilde (laurentT ^ a) (laurentT ^ u) 1) (Bounded5_STilde_Tpow a u))) =
      PowerSeries.mk fun q => ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
        ∑ m ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
          let e := (q : ℤ) - (4 + (if a < 0 then -a else 0)) - u * n - a * m
          if 5 ∣ e then m ^ r * Fval (m - n) (e / 5 - n * (n + m + 1)) else 0 := by
  let sha : ℤ := if a < 0 then -a else 0
  let S0 : TS ℤ := monomial 0 (4 + sha) (1 : ℤ) * evalQ5 (STilde (laurentT ^ a) (laurentT ^ u) 1) (Bounded5_STilde_Tpow a u)
  have hsha0 : 0 ≤ sha := by dsimp only [sha]; split_ifs <;> omega
  have hnnS : 0 ≤ S0.minSlope 0 := minSlope0_monomial_evalQ5_STilde a u (4 + sha) ha hu (by omega)
  have hmul : E5Z * evalZPS (1 : ℤˣ) 0 (deltaZ^[r] S0) = evalZPS (1 : ℤˣ) 0 (deltaZ^[r] (embedPS E5Z * S0)) := by
    conv_lhs => rw [<- evalZPS_embedPS_zero E5Z]
    rw [<- evalZPS_mul (1 : ℤˣ) 0 (minSlope0_embedPS E5Z) (minSlope0_deltaZ_iter r _ hnnS),
      <- deltaZ_iter_embedPS_mul]
  -- Exact (m, q)-th coeff of embedPS E5Z * S0!
  have hES_coeff : ∀ (m : ℤ) (q : ℕ),
      (embedPS E5Z * S0).coeff m (q : ℤ) =
        ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
          let e := (q : ℤ) - (4 + sha) - u * n - a * m
          if 5 ∣ e then Fval (m - n) (e / 5 - n * (n + m + 1)) else 0 := fun m q => by
    classical
    let B : ℤ := (q : ℤ) + |a| + |u| + 25
    have hB_ge : (q : ℤ) + 15 ≤ B := by dsimp [B]; linarith [abs_nonneg a, abs_nonneg u]
    have hmul_c : (embedPS E5Z * S0).coeff m (q : ℤ) =
        ∑ j ∈ range (q + 1), PowerSeries.coeff j E5Z * S0.coeff m ((q : ℤ) - (j : ℤ)) := by
      change (mul (embedPS E5Z) S0).coeff m (q : ℤ) = _
      let T : Finset (ℤ × ℤ) := (range (q + 1)).image (fun (j : ℕ) => ((0 : ℤ), (j : ℤ)))
      rw [mul_coeff_eq_sum (embedPS E5Z) S0 m (q : ℤ) T]
      . dsimp only [T]; rw [sum_image (fun i _ j _ h => Int.natCast_inj.1 (Prod.mk.inj h).2)]
        refine sum_congr rfl fun j _ => ?_
        rw [embedPS_coeff, if_pos ⟨rfl, natCast_nonneg j⟩, Int.toNat_natCast, sub_zero]
      . rintro ⟨p1, p2⟩ hf hg
        rw [embedPS_coeff] at hf
        have hp : p1 = 0 /\ 0 ≤ p2 := by by_contra hnot; exact hf (if_neg hnot)
        have hge := S0.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hge
        have hp2_le : p2 ≤ (q : ℤ) := by linarith
        refine mem_image.2 ⟨p2.toNat, mem_range.2 (by omega), Prod.ext hp.1.symm (Int.toNat_of_nonneg hp.2)⟩
    have hterm_j : ∀ j ∈ range (q + 1),
        S0.coeff m ((q : ℤ) - (j : ℤ)) =
          ∑ n ∈ Icc (-B) B, (if Even n then (1 : ℤ) else -1) *
            (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m
              ((q : ℤ) - (j : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) := fun j hj => by
      rw [mem_range] at hj
      dsimp only [S0]; rw [monomial_mul_coeff, sub_zero, one_mul]
      have hd_abs : |(q : ℤ) - (j : ℤ) - (4 + sha)| + |a| + |u| + 10 ≤ B := by
        have ha_bd := abs_le.1 ha; have hsha2 : sha ≤ 2 := by dsimp only [sha]; split_ifs <;> omega
        have hab : |(q : ℤ) - (j : ℤ) - (4 + sha)| ≤ (q : ℤ) + 6 := abs_le.2 ⟨by omega, by omega⟩
        dsimp [B]; linarith
      exact evalQ5_STilde_Tpow_coeff a u m ((q : ℤ) - (j : ℤ) - (4 + sha)) B hd_abs
    rw [hmul_c]
    trans (∑ j ∈ range (q + 1), ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : ℤ) else -1) *
          (PowerSeries.coeff j E5Z *
            (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m
              ((q : ℤ) - (j : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n)))
    . refine sum_congr rfl fun j hj => ?_
      rw [hterm_j j hj, mul_sum]
      refine sum_congr rfl fun n _ => by ring
    rw [sum_comm]
    -- For each n, ∑_j coeff j E5Z * (shiftZ a (substQ5Hom (JDiv 1 n))).coeff m (D - j) = (embedPS E5Z * shiftZ a (substQ5Hom (JDiv 1 n))).coeff m D!
    have hinner : ∀ n ∈ Icc (-B) B,
        (∑ j ∈ range (q + 1), (if Even n then (1 : ℤ) else -1) *
          (PowerSeries.coeff j E5Z *
            (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m
              ((q : ℤ) - (j : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n))) =
        (let e := (q : ℤ) - (4 + sha) - u * n - a * m
         if 5 ∣ e then Fval (m - n) (e / 5 - n * (n + m + 1)) else 0) := fun n _ => by
      rw [<- mul_sum]
      let D : ℤ := (q : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n
      have hsub_eq : ∀ j : ℕ, (q : ℤ) - (j : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n = D - (j : ℤ) := fun j => by
        dsimp [D]; ring
      simp_rw [hsub_eq]
      -- Compute `(embedPS E5Z * shiftZ a (substQ5Hom (JDiv 1 n))).coeff m D` two ways!
      have hprod_n : embedPS E5Z * shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n)) =
          shiftZ a (substQ5Hom (monomial n (n * (n - 1) / 2) (if Even n then (1 : ℤ) else -1) * shiftZ n FTheta)) := by
        have hE : embedPS E5Z = shiftZ a (substQ5Hom (embedPS (eulerProd (K := ℤ)))) := by
          rw [substQ5Hom_embedPS, shiftZ_embedPS]; rfl
        rw [hE, <- shiftZ_mul, <- map_mul]; congr 2
        rw [JDiv, one_zpow, val_one, mul_one,
          show embedPS (eulerProd (K := ℤ)) * (monomial n (n * (n - 1) / 2) (if Even n then (1 : ℤ) else -1) * shiftZ n (JDiv0 (1 : ℤˣ))) =
            monomial n (n * (n - 1) / 2) (if Even n then (1 : ℤ) else -1) * (shiftZ n (embedPS (eulerProd (K := ℤ)) * JDiv0 (1 : ℤˣ))) by
            rw [shiftZ_mul, shiftZ_embedPS]; ring,
          FTheta_eq_embedPS_mul_JDiv0]
      have hnn_j : ∀ j : ℤ, 0 ≤ j -> (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m (D - j) ≠ 0 -> j ≤ (q : ℤ) := by
        intro j hj0 hnz
        rw [shiftZ_coeff, substQ5Hom_coeff] at hnz
        have h5d : 5 ∣ (D - j - a * m) := by by_contra hnd; exact hnz (if_neg hnd)
        rw [if_pos h5d] at hnz
        have hsq := JDiv_support_sq_clean (1 : ℤˣ) n m ((D - j - a * m) / 5) hnz
        have hpent := two_mul_pent_div' n
        have h5eq : 5 * ((D - j - a * m) / 5) = D - j - a * m := Int.mul_ediv_cancel' h5d
        have hquad : 5 * m * m + 15 * n * n + 2 * (u + 5) * n + 2 * a * m ≤ 2 * ((q : ℤ) - j - (4 + sha)) := by
          dsimp [D] at h5eq; linarith
        have ha_bd := abs_le.1 ha; have hu_bd := abs_le.1 hu
        have hcm : 0 ≤ 5 * m * m + 2 * a * m := by
          have hm0 := abs_nonneg m
          have : -(4 * |m|) ≤ 2 * a * m := by
            have := neg_abs_le (2 * a * m); rw [abs_mul, abs_mul] at this; norm_num at this; nlinarith [ha, hm0]
          have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
          have hcase : |m| = 0 \/ 1 ≤ |m| := by omega
          rcases hcase with h0 | h1 <;> nlinarith
        have hcn : 0 ≤ 15 * n * n + 2 * (u + 5) * n + 8 := by
          have hn0 := abs_nonneg n
          have : -(22 * |n|) ≤ 2 * (u + 5) * n := by
            have := neg_abs_le (2 * (u + 5) * n); rw [abs_mul, abs_mul] at this; norm_num at this; nlinarith [hu, hn0]
          have hn2 : n * n = |n| * |n| := (abs_mul_abs_self n).symm
          have hcase : |n| = 0 \/ |n| = 1 \/ 2 ≤ |n| := by omega
          rcases hcase with h0 | h1 | h2 <;> nlinarith
        linarith
      have hconv : (∑ j ∈ range (q + 1), PowerSeries.coeff j E5Z *
            (shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m (D - (j : ℤ))) =
          (embedPS E5Z * shiftZ a (substQ5Hom (JDiv (1 : ℤˣ) n))).coeff m D := by
        symm; change (mul (embedPS E5Z) _).coeff m D = _
        let T : Finset (ℤ × ℤ) := (range (q + 1)).image (fun (j : ℕ) => ((0 : ℤ), (j : ℤ)))
        rw [mul_coeff_eq_sum _ _ m D T]
        . dsimp only [T]; rw [sum_image (fun i _ j _ h => Int.natCast_inj.1 (Prod.mk.inj h).2)]
          refine sum_congr rfl fun j _ => ?_
          rw [embedPS_coeff, if_pos ⟨rfl, natCast_nonneg j⟩, Int.toNat_natCast, sub_zero]
        . rintro ⟨p1, p2⟩ hf hg
          rw [embedPS_coeff] at hf
          have hp : p1 = 0 /\ 0 ≤ p2 := by by_contra hnot; exact hf (if_neg hnot)
          rw [hp.1, sub_zero] at hg
          have hp2_le := hnn_j p2 hp.2 hg
          refine mem_image.2 ⟨p2.toNat, mem_range.2 (by omega), Prod.ext hp.1.symm (Int.toNat_of_nonneg hp.2)⟩
      rw [hconv, hprod_n, shiftZ_coeff, substQ5Hom_coeff]
      have h5iff : (5 : ℤ) ∣ (D - a * m) ↔ (5 : ℤ) ∣ ((q : ℤ) - (4 + sha) - u * n - a * m) := by
        dsimp [D]
        have hdiff : ((q : ℤ) - (4 + sha) - u * n - a * m) - ((q : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m) =
            5 * (n * (3 * n + 1) / 2 + n) := by ring
        constructor
        . rintro ⟨t, ht⟩; exact ⟨t + (n * (3 * n + 1) / 2 + n), by linarith⟩
        . rintro ⟨t, ht⟩; exact ⟨t - (n * (3 * n + 1) / 2 + n), by linarith⟩
      by_cases h5 : (5 : ℤ) ∣ ((q : ℤ) - (4 + sha) - u * n - a * m)
      . rw [if_pos (h5iff.2 h5), if_pos h5, monomial_mul_coeff, shiftZ_coeff]
        change (if Even n then (1 : ℤ) else -1) * ((if Even n then (1 : ℤ) else -1) *
          Fval (m - n) ((D - a * m) / 5 - n * (n - 1) / 2 - n * (m - n))) = _
        have hsgn : (if Even n then (1 : ℤ) else -1) * (if Even n then (1 : ℤ) else -1) = 1 := by split_ifs <;> norm_num
        rw [<- mul_assoc, hsgn, one_mul]
        congr 1
        have hdiv : (D - a * m) / 5 = ((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (3 * n + 1) / 2 - n := by
          rcases h5 with ⟨t, ht⟩
          have hDa : D - a * m = 5 * (t - n * (3 * n + 1) / 2 - n) := by dsimp [D]; linarith
          rw [ht, hDa, mul_ediv_cancel_left _ (by decide), mul_ediv_cancel_left _ (by decide)]
        have h1 := two_mul_pent_div' n; have h2 := two_mul_tri_div_F n
        rw [hdiv]; linarith [show n * (3 * n + 1) + 2 * n + n * (n - 1) + 2 * (n * (m - n)) = 2 * (n * (n + m + 1)) by ring]
      . rw [if_neg (fun h => h5 (h5iff.1 h)), if_neg h5, mul_zero]
    rw [sum_congr rfl hinner]
    -- Shrink n-sum from [-B, B] to [-q-15, q+15]
    symm; refine sum_subset (Icc_subset_Icc (by omega) hB_ge) fun n _ hnot => ?_
    dsimp only; split_ifs with h5
    . by_contra hnz
      have ⟨hk0, hmk⟩ := Fval_support hnz
      -- Also use FTheta = embedPS eulerProd * JDiv0 1 -> (m - n)^2 ≤ 2 * k!
      have hsq : (m - n) * (m - n) ≤ 2 * (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1)) := by
        have hnz' : (embedPS (eulerProd (K := ℤ)) * JDiv0 (1 : ℤˣ)).coeff (m - n) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1)) ≠ 0 := by
          rw [FTheta_eq_embedPS_mul_JDiv0]; exact hnz
        -- From mul support: exists j ≥ 0 with (JDiv0 1).coeff (m-n) (k - j) ≠ 0, and JDiv0_support_sq gives (m-n)^2 ≤ 2*(k-j) ≤ 2*k!
        have hex : ∃ p ∈ (mul_support_finite (embedPS (eulerProd (K := ℤ))) (JDiv0 (1 : ℤˣ)) (m - n) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1))).toFinset,
            (embedPS (eulerProd (K := ℤ))).coeff p.1 p.2 * (JDiv0 (1 : ℤˣ)).coeff (m - n - p.1) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1) - p.2) ≠ 0 := by
          by_contra hall; push Not at hall; exact hnz' (sum_eq_zero hall)
        rcases hex with ⟨⟨p1, p2⟩, hp, _⟩
        have ⟨hf, hg⟩ := (mtf _).1 hp
        rw [embedPS_coeff] at hf
        have hp12 : p1 = 0 /\ 0 ≤ p2 := by by_contra hbad; exact hf (if_neg hbad)
        rw [hp12.1, sub_zero] at hg
        have hJsq := JDiv0_support_sq (1 : ℤˣ) hg
        have : (m - n) ^ 2 = (m - n) * (m - n) := sq _
        linarith [abs_nonneg (m - n)]
      have h5eq : 5 * (((q : ℤ) - (4 + sha) - u * n - a * m) / 5) = (q : ℤ) - (4 + sha) - u * n - a * m := Int.mul_ediv_cancel' h5
      have hquad : 5 * m * m + 15 * n * n + 2 * (u + 5) * n + 2 * a * m ≤ 2 * (q : ℤ) - 8 := by linarith
      have ha_bd := abs_le.1 ha; have hu_bd := abs_le.1 hu
      have hcm : -8 ≤ 5 * m * m + 2 * a * m := by nlinarith [sq_nonneg (5 * m + a)]
      have hcn : -(22 * |n|) ≤ 2 * (u + 5) * n := by
        have := neg_abs_le (2 * (u + 5) * n); rw [abs_mul, abs_mul] at this; norm_num at this; nlinarith [hu, abs_nonneg n]
      have hn2 : n * n = |n| * |n| := (abs_mul_abs_self n).symm
      rw [mem_Icc] at hnot
      have hgt : (q : ℤ) + 15 < |n| := by rcases le_or_gt 0 n with h0 | h0 <;> [rw [abs_of_nonneg h0]; rw [abs_of_neg h0]] <;> omega
      nlinarith
    . rfl
  -- Now evaluate evalZPS 1 0 (deltaZ^[r] (embedPS E5Z * S0))!
  rw [hmul]; ext q; rw [evalZPS_coeff, coeff_mk]
  rw [evalZCoeff_eq_sum (1 : ℤˣ) 0 _ (q : ℤ) (Icc (-(q : ℤ) - 15) ((q : ℤ) + 15))]
  . rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [zero_mul, sub_zero, one_zpow, val_one, mul_one, deltaZ_iter_coeff, hES_coeff, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    dsimp only [sha]; rw [mul_ite, mul_zero]
  . -- Support bound |m| ≤ q + 15
    intro m hm; rw [zero_mul, sub_zero, deltaZ_iter_coeff, hES_coeff] at hm
    have hne : ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
        (let e := (q : ℤ) - (4 + sha) - u * n - a * m; if 5 ∣ e then Fval (m - n) (e / 5 - n * (n + m + 1)) else 0) ≠ 0 :=
      right_ne_zero_of_mul hm
    have hex : ∃ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
        (let e := (q : ℤ) - (4 + sha) - u * n - a * m; if 5 ∣ e then Fval (m - n) (e / 5 - n * (n + m + 1)) else 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
    rcases hex with ⟨n, _, hn⟩
    dsimp only at hn
    have h5 : (5 : ℤ) ∣ ((q : ℤ) - (4 + sha) - u * n - a * m) := by by_contra hnd; exact hn (if_neg hnd)
    rw [if_pos h5] at hn
    have hsq : (m - n) * (m - n) ≤ 2 * (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1)) := by
      have hnz' : (embedPS (eulerProd (K := ℤ)) * JDiv0 (1 : ℤˣ)).coeff (m - n) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1)) ≠ 0 := by
        rw [FTheta_eq_embedPS_mul_JDiv0]; exact hn
      have hex2 : ∃ p ∈ (mul_support_finite (embedPS (eulerProd (K := ℤ))) (JDiv0 (1 : ℤˣ)) (m - n) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1))).toFinset,
          (embedPS (eulerProd (K := ℤ))).coeff p.1 p.2 * (JDiv0 (1 : ℤˣ)).coeff (m - n - p.1) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1) - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hnz' (sum_eq_zero hall)
      rcases hex2 with ⟨⟨p1, p2⟩, hp, _⟩
      have ⟨hf, hg⟩ := (mtf _).1 hp
      rw [embedPS_coeff] at hf
      have hp12 : p1 = 0 /\ 0 ≤ p2 := by by_contra hbad; exact hf (if_neg hbad)
      rw [hp12.1, sub_zero] at hg
      have hJsq := JDiv0_support_sq (1 : ℤˣ) hg
      have : (m - n) ^ 2 = (m - n) * (m - n) := sq _
      linarith [abs_nonneg (m - n)]
    have h5eq : 5 * (((q : ℤ) - (4 + sha) - u * n - a * m) / 5) = (q : ℤ) - (4 + sha) - u * n - a * m := Int.mul_ediv_cancel' h5
    have hquad : 5 * m * m + 15 * n * n + 2 * (u + 5) * n + 2 * a * m ≤ 2 * (q : ℤ) - 8 := by linarith
    have ha_bd := abs_le.1 ha; have hu_bd := abs_le.1 hu
    have hcn : -8 ≤ 15 * n * n + 2 * (u + 5) * n := by
      have hn0 := abs_nonneg n
      have : -(22 * |n|) ≤ 2 * (u + 5) * n := by
        have := neg_abs_le (2 * (u + 5) * n); rw [abs_mul, abs_mul] at this; norm_num at this; nlinarith [hu, hn0]
      have hn2 : n * n = |n| * |n| := (abs_mul_abs_self n).symm
      have hcase : |n| = 0 \/ |n| = 1 \/ 2 ≤ |n| := by omega
      rcases hcase with h0 | h1 | h2 <;> nlinarith
    have hcm : -(4 * |m|) ≤ 2 * a * m := by
      have := neg_abs_le (2 * a * m); rw [abs_mul, abs_mul] at this; norm_num at this; nlinarith [ha, abs_nonneg m]
    have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
    have hle : |m| ≤ (q : ℤ) + 15 := by by_contra hgt; push Not at hgt; nlinarith
    exact mem_Icc.2 (by have := abs_le.1 hle; constructor <;> omega)



end LeafSSEval

private lemma rw_h4_sol (E5a E5b D0a D0b : PowerSeries ℤ)
    (Fa Fb : ℤ → ℤ → ℤ) (J : ℕ → ℤ → PowerSeries ℤ)
    (S4a S4b dS4a dS4b : ℤ → ℤ → PowerSeries ℤ)
    (hE5 : E5a = E5b) (hD0 : D0a = D0b) (hF : Fa = Fb) (hS4 : S4a = S4b) (hdS4 : dS4a = dS4b)
    (h :
      let S (r : ℕ) (a u : ℤ) : PowerSeries ℤ := PowerSeries.mk fun q =>
        ∑ n ∈ Finset.Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), ∑ m ∈ Finset.Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
          let e := (q : ℤ) - (4 + (if a < 0 then -a else 0)) - u * n - a * m
          if 5 ∣ e then m ^ r * Fb (m - n) (e / 5 - n * (n + m + 1)) else 0
      (∀ a u : ℤ, a ≠ 0 → |a| ≤ 2 → |u + 5| ≤ 11 →
        S 0 a u = J 0 a * S4b a (u + 5) ∧ S 1 a u = J 1 a * S4b a (u + 5) + J 0 a * dS4b a (u + 5)) ∧
      (∀ u : ℤ, |u + 5| ≤ 11 →
        S 0 0 u = PowerSeries.X ^ 4 * E5b ^ 3 ∧ S 1 0 u = -(E5b ^ 3 * S4b 0 (u + 5)) ∧
        S 2 0 u = -(2 * PowerSeries.X ^ 4 * E5b ^ 3 * D0b + E5b ^ 3 * S4b 0 (u + 5) + 2 * E5b ^ 3 * dS4b 0 (u + 5)))) :
    let S (r : ℕ) (a u : ℤ) : PowerSeries ℤ := PowerSeries.mk fun q =>
      ∑ n ∈ Finset.Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), ∑ m ∈ Finset.Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
        let e := (q : ℤ) - (4 + (if a < 0 then -a else 0)) - u * n - a * m
        if 5 ∣ e then m ^ r * Fa (m - n) (e / 5 - n * (n + m + 1)) else 0
    (∀ a u : ℤ, a ≠ 0 → |a| ≤ 2 → |u + 5| ≤ 11 →
      S 0 a u = J 0 a * S4a a (u + 5) ∧ S 1 a u = J 1 a * S4a a (u + 5) + J 0 a * dS4a a (u + 5)) ∧
    (∀ u : ℤ, |u + 5| ≤ 11 →
      S 0 0 u = PowerSeries.X ^ 4 * E5a ^ 3 ∧ S 1 0 u = -(E5a ^ 3 * S4a 0 (u + 5)) ∧
      S 2 0 u = -(2 * PowerSeries.X ^ 4 * E5a ^ 3 * D0a + E5a ^ 3 * S4a 0 (u + 5) + 2 * E5a ^ 3 * dS4a 0 (u + 5))) := by
  subst hE5; subst hD0; subst hF; subst hS4; subst hdS4; exact h

theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H2_R1_H3_R1.H4 := by
  let sg (k : ℤ) : ℤ := if Even k then 1 else -1
  let eu : PowerSeries ℤ := PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
    if k * (3 * k - 1) = 2 * (n : ℤ) then sg k else 0
  let E5a : PowerSeries ℤ := PowerSeries.mk fun n => if 5 ∣ n then PowerSeries.coeff (n / 5) eu else 0
  let sh (x : ℤ) : ℤ := if x < 0 then -x else 0
  let J (r : ℕ) (a : ℤ) : PowerSeries ℤ := PowerSeries.mk fun n =>
    ∑ k ∈ Finset.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
      if sh a + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then sg k * k ^ r else 0
  let Fa (m k : ℤ) : ℤ := if k < 0 then 0 else ∑ t ∈ Finset.Icc (-k) m, if t * (t - 1) / 2 = k then sg t else 0
  let S4a (s w : ℤ) : PowerSeries ℤ := PowerSeries.mk fun q =>
    ∑ m ∈ Finset.Icc (-((q : ℤ) + 9 + |s| + |w|)) ((q : ℤ) + 9 + |s| + |w|),
      if s = 0 ∧ m = 0 then 0 else let b := 4 + 5 * (m * (3 * m + 1) / 2) + w * m; let d := 5 * m + s;
      if 0 < d then (if b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b) then sg m else 0)
      else (if b - d ≤ (q : ℤ) ∧ (-d) ∣ ((q : ℤ) - b) then -sg m else 0)
  let dS4a (s w : ℤ) : PowerSeries ℤ := PowerSeries.mk fun q =>
    ∑ m ∈ Finset.Icc (-((q : ℤ) + 9 + |s| + |w|)) ((q : ℤ) + 9 + |s| + |w|),
      if s = 0 ∧ m = 0 then 0 else let b := 4 + 5 * (m * (3 * m + 1) / 2) + w * m; let p := |5 * m + s|;
      if p = 0 then 0 else if b + p ≤ (q : ℤ) ∧ p ∣ ((q : ℤ) - b) then sg m * (((q : ℤ) - b) / p) else 0
  let D0a : PowerSeries ℤ := PowerSeries.mk fun n => ∑ d ∈ n.divisors, if d % 5 = 0 then (n / d : ℤ) else 0
  have heu : eu = LeafSSEval.eulerProd (K := ℤ) := LeafSSEval.eu_pent_eq_eulerProd
  have hE5 : E5a = LeafSSEval.E5Z := by
    dsimp only [E5a]; rw [heu]; ext n; rw [PowerSeries.coeff_mk, LeafSSEval.E5Z, LeafSSEval.psPow_coeff]
  have hD0 : D0a = LeafSSEval.D0Z := LeafSSEval.D0Z_eq_divisors
  have hS4 : ∀ s w : ℤ, S4a s w = LeafSSEval.alSShift 4 s w := fun s w => by
    ext q; dsimp only [S4a, sg, LeafSSEval.alSShift, LeafSSEval.alTermS]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hab : (q : ℤ) + |(4 : ℤ)| + |s| + |w| + 5 = (q : ℤ) + 9 + |s| + |w| := by norm_num; ring
    rw [hab]; refine Finset.sum_congr rfl fun m _ => ?_; simp [sub_eq_add_neg]
  have hdS4 : ∀ s w : ℤ, dS4a s w = LeafSSEval.aldSShift 4 s w := fun s w => by
    ext q; dsimp only [dS4a, sg, LeafSSEval.aldSShift, LeafSSEval.alTermdS]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hab : (q : ℤ) + |(4 : ℤ)| + |s| + |w| + 5 = (q : ℤ) + 9 + |s| + |w| := by norm_num; ring
    rw [hab]
  refine rw_h4_sol E5a LeafSSEval.E5Z D0a LeafSSEval.D0Z Fa LeafSSEval.Fval J S4a (LeafSSEval.alSShift 4) dS4a (LeafSSEval.aldSShift 4)
    hE5 hD0 rfl (funext fun s => funext fun w => hS4 s w) (funext fun s => funext fun w => hdS4 s w) ?_
  constructor
  · intro a u ha0 ha2 hu
    have hnz := LeafSSEval.evalZPS_evalQ5_STilde_nonzero a u ha0 ha2 hu
    have hS0 := LeafSSEval.E5Z_mul_evalZPS_deltaZ_SS_eq 0 a u ha2 hu
    have hS1 := LeafSSEval.E5Z_mul_evalZPS_deltaZ_SS_eq 1 a u ha2 hu
    have hJ0 := LeafSSEval.E5Z_mul_evalZPS_deltaZ_JJ_eq 0 a ha2 (LeafSSEval.minSlope0_JJ_h4 a ha2)
    have hJ1 := LeafSSEval.E5Z_mul_evalZPS_deltaZ_JJ_eq 1 a ha2 (LeafSSEval.minSlope0_JJ_h4 a ha2)
    simp only [Function.iterate_zero, Function.iterate_one, id_eq] at hS0 hS1 hJ0 hJ1
    dsimp only [J, sh, sg]; rw [← hS0, ← hS1, ← hJ0, ← hJ1]
    exact ⟨by linear_combination LeafSSEval.E5Z * hnz.1, by linear_combination LeafSSEval.E5Z * hnz.2⟩
  · intro u hu
    have hz := LeafSSEval.evalZPS_evalQ5_STilde_zero u hu
    have hS0 := LeafSSEval.E5Z_mul_evalZPS_deltaZ_SS_eq 0 0 u (by norm_num) hu
    have hS1 := LeafSSEval.E5Z_mul_evalZPS_deltaZ_SS_eq 1 0 u (by norm_num) hu
    have hS2 := LeafSSEval.E5Z_mul_evalZPS_deltaZ_SS_eq 2 0 u (by norm_num) hu
    simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq,
      show (if (0 : ℤ) < 0 then -(0 : ℤ) else 0) = 0 by decide, add_zero] at hS0 hS1 hS2
    dsimp only; simp only [show (if (0 : ℤ) < 0 then -(0 : ℤ) else 0) = 0 by decide, add_zero]
    rw [← hS0, ← hS1, ← hS2]
    exact ⟨by linear_combination LeafSSEval.E5Z * hz.1,
      by linear_combination LeafSSEval.E5Z * hz.2.1,
      by linear_combination LeafSSEval.E5Z * hz.2.2⟩
