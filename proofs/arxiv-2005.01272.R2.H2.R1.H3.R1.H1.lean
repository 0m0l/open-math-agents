import OMAReductions.R_arxiv_2005_01272_R2_H2_R1_H3_R1

namespace LeafRankASD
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
variable {K : Type*} [CommRing K]
open ThetaSeries
noncomputable def laurentT : (LP ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [<- LaurentPolynomial.T_add]; simp
  inv_val := by rw [<- LaurentPolynomial.T_add]; simp
noncomputable def laurentEvalHom {K : Type*} [CommRing K] (a : Kˣ) :
    LP ℤ →+* K :=
  (AddMonoidAlgebra.lift ℤ K ℤ
    { toFun := fun x => ((a ^ (Multiplicative.toAdd x) : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }).toRingHom
lemma laurentEvalHom_T {K : Type*} [CommRing K] (a : Kˣ) (n : ℤ) :
    laurentEvalHom a (LaurentPolynomial.T n) = ((a ^ n : Kˣ) : K) := by
  unfold laurentEvalHom
  have hT : LaurentPolynomial.T n = AddMonoidAlgebra.single n (1 : ℤ) := rfl
  rw [hT]
  change (AddMonoidAlgebra.lift ℤ K ℤ _) (AddMonoidAlgebra.single n (1 : ℤ)) = _
  rw [AddMonoidAlgebra.lift_single]
  simp
lemma laurentEvalHom_laurentT {K : Type*} [CommRing K] (a : Kˣ) :
    Units.map (laurentEvalHom a).toMonoidHom laurentT = a := by
  ext
  change laurentEvalHom a (LaurentPolynomial.T 1) = (a : K)
  rw [laurentEvalHom_T, zpow_one]
variable {R S : Type*} [CommRing R] [CommRing S]
lemma map_eulerProd (φ : R →+* S) :
    PowerSeries.map φ (eulerProd (K := R)) = eulerProd (K := S) := by
  ext n
  rw [coeff_map, eulerProd, eulerProd,
    infProdPS_coeff_eq (eulerProd_cond (K := R)) (lt_succ_self n),
    infProdPS_coeff_eq (eulerProd_cond (K := S)) (lt_succ_self n),
    <- coeff_map, map_prod]
  congr 1
  refine prod_congr rfl fun k _ => by split_ifs <;> simp
variable {K : Type*} [CommRing K]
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
lemma qpochPSFin_constantCoeff (a : K) (m : ℕ) :
    constantCoeff (qpochPSFin a m) = 1 := by
  rw [qpochPSFin, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  simp [map_sub, map_mul, PowerSeries.constantCoeff_X]
lemma qpochPSFin_isUnit (a : K) (m : ℕ) : IsUnit (qpochPSFin a m) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by rw [qpochPSFin_constantCoeff]; exact isUnit_one)
noncomputable def qpochPSFinInv (a : K) (m : ℕ) : PS K :=
  ((qpochPSFin_isUnit a m).unit⁻¹ : (PS K)ˣ)
lemma qpochPSFin_mul_inv (a : K) (m : ℕ) : qpochPSFin a m * qpochPSFinInv a m = 1 :=
  (congrArg (· * qpochPSFinInv a m) (qpochPSFin_isUnit a m).unit_spec.symm).trans
    (Units.mul_inv (qpochPSFin_isUnit a m).unit)
lemma qpochPSFin_succ (a : K) (m : ℕ) :
    qpochPSFin a (m + 1) = qpochPSFin a m * (1 - PowerSeries.C a * X ^ (m + 1)) :=
  prod_range_succ _ m
lemma qpochPSFin_coeff_eq_qpochPS (a : K) {n M : ℕ} (hM : n < M) :
    PowerSeries.coeff n (qpochPSFin a M) = PowerSeries.coeff n (qpochPS a) := by
  rw [qpochPS, infProdPS_coeff_eq (qpochPS_cond a) (N := M + 1) (by omega),
    Finset.prod_range_succ', if_pos rfl, mul_one, qpochPSFin]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
noncomputable def shiftedDurfeeV (m : ℕ) : PS K :=
  PowerSeries.mk fun n =>
    ∑ k ∈ range (n + 1),
      PowerSeries.coeff n (qpochPSFinInv 1 k * qpochPSFin 1 m * qpochPSFinInv 1 (m + k) *
        X ^ (k * (k + m)))
lemma shiftedDurfeeV_coeff_eq (m n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (shiftedDurfeeV (K := K) m) =
      PowerSeries.coeff n (∑ k ∈ range N,
        qpochPSFinInv 1 k * qpochPSFin 1 m * qpochPSFinInv 1 (m + k) * X ^ (k * (k + m))) := by
  rw [shiftedDurfeeV, coeff_mk, map_sum]
  refine sum_subset (Finset.range_mono (Nat.succ_le_of_lt hN)) fun k _ hnot => ?_
  have hgt : n < k := by rw [mem_range] at hnot; omega
  rw [ps_coeff_mul]
  refine sum_eq_zero fun j hj => ?_
  have hjle : n - j ≤ n := Nat.sub_le n j
  have hlt : n - j < k * (k + m) := by nlinarith
  rw [coeff_X_pow, if_neg (ne_of_lt hlt), mul_zero]
theorem shifted_durfee (m : ℕ) :
    eulerProd (K := K) * shiftedDurfeeV m = qpochPSFin 1 m := by
  have hrec : ∀ j : ℕ, (1 - X ^ (j + 1)) * shiftedDurfeeV (K := K) j = shiftedDurfeeV (j + 1) := by
    intro j
    ext n
    let N := n + 2
    have hL : PowerSeries.coeff n ((1 - X ^ (j + 1)) * shiftedDurfeeV (K := K) j) =
        PowerSeries.coeff n ((1 - X ^ (j + 1)) *
          ∑ k ∈ range N, qpochPSFinInv 1 k * qpochPSFin 1 j * qpochPSFinInv 1 (j + k) *
            X ^ (k * (k + j))) := by
      rw [ps_coeff_mul, ps_coeff_mul]
      refine sum_congr rfl fun t ht => ?_
      have htle : t ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ht)
      rw [shiftedDurfeeV_coeff_eq j (n - t) N (by omega)]
    have hR : PowerSeries.coeff n (shiftedDurfeeV (K := K) (j + 1)) =
        PowerSeries.coeff n (∑ k ∈ range N,
          qpochPSFinInv 1 k * qpochPSFin 1 (j + 1) * qpochPSFinInv 1 (j + 1 + k) *
            X ^ (k * (k + (j + 1)))) :=
      shiftedDurfeeV_coeff_eq (j + 1) n N (by omega)
    rw [hL, hR]
    let B : ℕ -> PS K := fun k =>
      qpochPSFinInv 1 k * qpochPSFin 1 (j + 1) * qpochPSFinInv 1 (j + 1 + k) *
        X ^ ((k + 1) * (k + j + 1))
    let A : ℕ -> PS K := fun k =>
      (1 - X ^ (j + 1)) * (qpochPSFinInv 1 k * qpochPSFin 1 j * qpochPSFinInv 1 (j + k) *
        X ^ (k * (k + j))) -
      qpochPSFinInv 1 k * qpochPSFin 1 (j + 1) * qpochPSFinInv 1 (j + 1 + k) *
        X ^ (k * (k + (j + 1)))
    have hA0 : A 0 = -B 0 := by
      dsimp only [A, B]
      have h1 : qpochPSFin (1 : K) (j + 1) = qpochPSFin 1 j * (1 - X ^ (j + 1)) := by
        simpa using qpochPSFin_succ (1 : K) j
      have h2 : qpochPSFin (1 : K) j * qpochPSFinInv 1 j = 1 := qpochPSFin_mul_inv 1 j
      have h3 : qpochPSFin (1 : K) (j + 1) * qpochPSFinInv 1 (j + 1) = 1 := qpochPSFin_mul_inv 1 (j + 1)
      have h0 : qpochPSFinInv (1 : K) 0 = 1 := by
        have := qpochPSFin_mul_inv (1 : K) 0; simpa [qpochPSFin] using this
      simp only [h0, add_zero, zero_mul, pow_zero, one_mul, mul_one, zero_add]
      rw [h2, h3]; ring
    have hAs : ∀ k : ℕ, A (k + 1) = B k - B (k + 1) := by
      intro k
      dsimp only [A, B]
      have hq1 : qpochPSFin (1 : K) (j + 1) = qpochPSFin 1 j * (1 - X ^ (j + 1)) := by
        simpa using qpochPSFin_succ (1 : K) j
      have hinv_k : qpochPSFinInv (1 : K) (k + 1) * (1 - X ^ (k + 1)) = qpochPSFinInv 1 k := by
        have h1 : qpochPSFin (1 : K) (k + 1) = qpochPSFin 1 k * (1 - X ^ (k + 1)) := by
          simpa using qpochPSFin_succ (1 : K) k
        calc qpochPSFinInv (1 : K) (k + 1) * (1 - X ^ (k + 1))
            = (qpochPSFin (1 : K) k * qpochPSFinInv (1 : K) k) *
              (qpochPSFinInv (1 : K) (k + 1) * (1 - X ^ (k + 1))) := by
                rw [qpochPSFin_mul_inv (1 : K) k, one_mul]
          _ = qpochPSFinInv (1 : K) k * (qpochPSFin (1 : K) (k + 1) * qpochPSFinInv (1 : K) (k + 1)) := by
                rw [h1]; ring
          _ = qpochPSFinInv (1 : K) k := by rw [qpochPSFin_mul_inv (1 : K) (k + 1), mul_one]
      have hinv_jk : qpochPSFinInv (1 : K) (j + 1 + (k + 1)) * (1 - X ^ (j + 1 + (k + 1))) =
          qpochPSFinInv (1 : K) (j + 1 + k) := by
        have h1 : qpochPSFin (1 : K) (j + 1 + (k + 1)) =
            qpochPSFin (1 : K) (j + 1 + k) * (1 - X ^ (j + 1 + (k + 1))) := by
          simpa [add_assoc] using qpochPSFin_succ (1 : K) (j + 1 + k)
        calc qpochPSFinInv (1 : K) (j + 1 + (k + 1)) * (1 - X ^ (j + 1 + (k + 1)))
            = (qpochPSFin (1 : K) (j + 1 + k) * qpochPSFinInv (1 : K) (j + 1 + k)) *
              (qpochPSFinInv (1 : K) (j + 1 + (k + 1)) * (1 - X ^ (j + 1 + (k + 1)))) := by
                rw [qpochPSFin_mul_inv (1 : K) (j + 1 + k), one_mul]
          _ = qpochPSFinInv (1 : K) (j + 1 + k) *
              (qpochPSFin (1 : K) (j + 1 + (k + 1)) * qpochPSFinInv (1 : K) (j + 1 + (k + 1))) := by rw [h1]; ring
          _ = qpochPSFinInv (1 : K) (j + 1 + k) := by rw [qpochPSFin_mul_inv (1 : K) (j + 1 + (k + 1)), mul_one]
      have hidx : j + (k + 1) = j + 1 + k := by omega
      rw [hidx, <- hinv_jk]
      have hexp1 : (k + 1) * (k + 1 + j) = (k + 1) * (k + j + 1) := by ring
      have hexp2 : (k + 1) * (k + 1 + (j + 1)) = (k + 1) * (k + j + 1) + (k + 1) := by ring
      have hexp3 : (k + 1 + 1) * (k + 1 + j + 1) = (k + 1) * (k + j + 1) + (k + 1) + (j + 1 + (k + 1)) := by ring
      rw [hexp1, hexp2, hexp3, hq1]
      set u1 := qpochPSFinInv (1 : K) (k + 1)
      set u2 := qpochPSFin (1 : K) j
      set u3 := qpochPSFinInv (1 : K) (j + 1 + (k + 1))
      set x1 := (X : PS K) ^ (j + 1)
      set x2 := (X : PS K) ^ (k + 1)
      set x3 := (X : PS K) ^ (j + 1 + (k + 1))
      set xp := (X : PS K) ^ ((k + 1) * (k + j + 1))
      have hp2 : (X : PS K) ^ ((k + 1) * (k + j + 1) + (k + 1)) = xp * x2 := pow_add _ _ _
      have hp3 : (X : PS K) ^ ((k + 1) * (k + j + 1) + (k + 1) + (j + 1 + (k + 1))) = xp * x2 * x3 := by
        rw [pow_add, pow_add]
      rw [hp2, hp3]
      have hkey : (1 : PS K) - x3 - x2 = (1 - x2) * (1 - x3) - x2 * x3 := by ring
      calc (1 - x1) * (u1 * u2 * (u3 * (1 - x3)) * xp) - u1 * (u2 * (1 - x1)) * u3 * (xp * x2)
          = u1 * (u2 * (1 - x1)) * u3 * xp * ((1 - x3) - x2) := by ring
        _ = u1 * (u2 * (1 - x1)) * u3 * xp * ((1 - x2) * (1 - x3) - x2 * x3) := by rw [hkey]
        _ = (u1 * (1 - x2)) * (u2 * (1 - x1)) * (u3 * (1 - x3)) * xp -
            u1 * (u2 * (1 - x1)) * u3 * (xp * x2 * x3) := by ring
        _ = qpochPSFinInv (1 : K) k * (u2 * (1 - x1)) * (u3 * (1 - x3)) * xp -
            u1 * (u2 * (1 - x1)) * u3 * (xp * x2 * x3) := by rw [hinv_k]
    have htele : ∀ M : ℕ, ∑ k ∈ range (M + 1), A k = -B M := by
      intro M; induction M with
      | zero => simp [hA0]
      | succ M ih => rw [sum_range_succ, ih, hAs]; ring
    have hdiff : (1 - X ^ (j + 1)) *
        (∑ k ∈ range N, qpochPSFinInv 1 k * qpochPSFin 1 j * qpochPSFinInv 1 (j + k) * X ^ (k * (k + j))) -
        (∑ k ∈ range N, qpochPSFinInv 1 k * qpochPSFin 1 (j + 1) * qpochPSFinInv 1 (j + 1 + k) * X ^ (k * (k + (j + 1)))) =
        -B (n + 1) := by
      rw [mul_sum, <- sum_sub_distrib]
      exact htele (n + 1)
    have hBn0 : PowerSeries.coeff n (-B (n + 1)) = 0 := by
      dsimp only [B]; rw [map_neg, ps_coeff_mul, sum_eq_zero, neg_zero]
      intro t ht
      have hnt : n - t ≤ n := Nat.sub_le n t
      have hlt : n - t < (n + 1 + 1) * (n + 1 + j + 1) := by nlinarith
      rw [coeff_X_pow, if_neg (ne_of_lt hlt), mul_zero]
    exact sub_eq_zero.1 (by rw [<- map_sub, hdiff, hBn0])
  have hiter : ∀ M : ℕ, qpochPSFin (1 : K) (m + M) * shiftedDurfeeV m = qpochPSFin 1 m * shiftedDurfeeV (m + M) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      have h1 : m + (M + 1) = (m + M) + 1 := by omega
      rw [h1, qpochPSFin_succ]
      calc qpochPSFin (1 : K) (m + M) * (1 - PowerSeries.C 1 * X ^ (m + M + 1)) * shiftedDurfeeV m
          = (qpochPSFin 1 (m + M) * shiftedDurfeeV m) * (1 - X ^ (m + M + 1)) := by simp; ring
        _ = (qpochPSFin 1 m * shiftedDurfeeV (m + M)) * (1 - X ^ (m + M + 1)) := by rw [ih]
        _ = qpochPSFin 1 m * ((1 - X ^ (m + M + 1)) * shiftedDurfeeV (m + M)) := by ring
        _ = qpochPSFin 1 m * shiftedDurfeeV (m + M + 1) := by rw [hrec (m + M)]
  ext n
  have heq := congrArg (PowerSeries.coeff n) (hiter (n + 1))
  have hL : PowerSeries.coeff n (eulerProd (K := K) * shiftedDurfeeV m) =
      PowerSeries.coeff n (qpochPSFin 1 (m + (n + 1)) * shiftedDurfeeV m) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine sum_congr rfl fun j hj => ?_
    have hlt : j < m + (n + 1) := by have := mem_range.1 hj; omega
    rw [qpochPSFin_coeff_eq_qpochPS 1 hlt, qpochPS_one]
  have htail : ∀ j ≤ n, PowerSeries.coeff j (shiftedDurfeeV (K := K) (m + (n + 1))) = if j = 0 then 1 else 0 := by
    intro j hj
    rw [shiftedDurfeeV_coeff_eq (m + (n + 1)) j (j + 1) (lt_succ_self j), map_sum, Finset.sum_range_succ']
    have hrest : ∑ k ∈ range j,
        PowerSeries.coeff j (qpochPSFinInv (1 : K) (k + 1) * qpochPSFin 1 (m + (n + 1)) *
          qpochPSFinInv 1 (m + (n + 1) + (k + 1)) * X ^ ((k + 1) * (k + 1 + (m + (n + 1))))) = 0 := by
      refine sum_eq_zero fun k _ => ?_
      rw [ps_coeff_mul]
      refine sum_eq_zero fun t ht => ?_
      have hjt : j - t ≤ j := Nat.sub_le j t
      have hlt : j - t < (k + 1) * (k + 1 + (m + (n + 1))) := by nlinarith
      rw [coeff_X_pow, if_neg (ne_of_lt hlt), mul_zero]
    rw [hrest, zero_add]
    have h0 : qpochPSFinInv (1 : K) 0 = 1 := by
      have := qpochPSFin_mul_inv (1 : K) 0; simpa [qpochPSFin] using this
    simp only [h0, one_mul, add_zero, zero_mul, pow_zero, mul_one, qpochPSFin_mul_inv, coeff_one]
  have hR : PowerSeries.coeff n (qpochPSFin (1 : K) m * shiftedDurfeeV (m + (n + 1))) =
      PowerSeries.coeff n (qpochPSFin 1 m) := by
    rw [ps_coeff_mul, sum_range_succ]
    have hrest : ∑ k ∈ range n,
        PowerSeries.coeff k (qpochPSFin (1 : K) m) *
          PowerSeries.coeff (n - k) (shiftedDurfeeV (m + (n + 1))) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hkn : k < n := mem_range.1 hk
      rw [htail (n - k) (by omega), if_neg (by omega), mul_zero]
    rw [hrest, zero_add, Nat.sub_self, htail 0 (Nat.zero_le n), if_pos rfl, mul_one]
  rw [hL, heq, hR]

open ThetaSeries
variable {K : Type*} [CommRing K]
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
section LocalK
variable {K : Type*} [CommRing K]

end LocalK

def countGe (M : Multiset ℕ) (j : ℕ) : ℕ := (M.filter (j ≤ ·)).card
lemma countGe_antitone (M : Multiset ℕ) {i j : ℕ} (h : i ≤ j) : countGe M j ≤ countGe M i :=
  Multiset.card_le_card (Multiset.le_iff_count.2 fun x => by
    simp only [Multiset.count_filter]; split_ifs <;> omega)
lemma countGe_eq_zero_of_sup_lt (M : Multiset ℕ) {j : ℕ} (h : M.sup < j) : countGe M j = 0 := by
  rw [countGe, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx; have := Multiset.le_sup hx; omega
lemma countGe_pos_of_le_sup (M : Multiset ℕ) {j : ℕ} (hj : 1 ≤ j) (hle : j ≤ M.sup) :
    0 < countGe M j := by
  by_contra h0; push Not at h0
  have hnil : M.filter (j ≤ ·) = 0 := Multiset.card_eq_zero.1 (Nat.eq_zero_of_le_zero h0)
  have hle' : M.sup ≤ j - 1 := by
    rw [Multiset.sup_le]; intro x hx
    by_contra hgt; push Not at hgt
    have : x ∈ M.filter (j ≤ ·) := Multiset.mem_filter.2 ⟨hx, by omega⟩
    rw [hnil] at this; exact Multiset.notMem_zero x this
  omega
lemma count_eq_countGe_sub (M : Multiset ℕ) (x : ℕ) :
    M.count x = countGe M x - countGe M (x + 1) := by
  have hdisj : M.filter (x ≤ ·) = M.filter (· = x) + M.filter (x + 1 ≤ ·) := by
    ext y; simp only [Multiset.count_add, Multiset.count_filter]; split_ifs <;> omega
  have hcard := congrArg Multiset.card hdisj
  rw [Multiset.card_add] at hcard
  have hcnt : (M.filter (· = x)).card = M.count x := by
    rw [Multiset.count_eq_card_filter_eq]; congr 1; ext y; simp [eq_comm]
  rw [hcnt] at hcard; unfold countGe; omega
lemma sum_countGe_eq_sum (N : ℕ) (M : Multiset ℕ) (hM : ∀ x ∈ M, x ≤ N) :
    ∑ j ∈ Icc 1 N, countGe M j = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp [countGe]
  | cons a s ih =>
    have ha : a ≤ N := hM a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, x ≤ N := fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    have hstep : ∀ j, countGe (a ::ₘ s) j = (if j ≤ a then 1 else 0) + countGe s j := fun j => by
      simp only [countGe, Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
    simp_rw [hstep, sum_add_distrib, ih hs, Multiset.sum_cons]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Icc 1 N).filter (· ≤ a) = Icc 1 a := by
      ext j; simp only [mem_filter, mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
def conjM (M : Multiset ℕ) : Multiset ℕ :=
  (Icc 1 M.sup).val.map (countGe M)
lemma conjM_pos (M : Multiset ℕ) {x : ℕ} (hx : x ∈ conjM M) : 0 < x := by
  rcases Multiset.mem_map.1 hx with ⟨j, hj, rfl⟩
  have hj' := mem_Icc.1 (show j ∈ Icc 1 M.sup from hj)
  exact countGe_pos_of_le_sup M hj'.1 hj'.2
lemma conjM_card (M : Multiset ℕ) : (conjM M).card = M.sup := by
  simp [conjM, Nat.card_Icc]
lemma conjM_sum (M : Multiset ℕ) : (conjM M).sum = M.sum := by
  change ∑ j ∈ Icc 1 M.sup, countGe M j = M.sum
  exact sum_countGe_eq_sum M.sup M fun _ hx => Multiset.le_sup hx
lemma conjM_sup (M : Multiset ℕ) (hpos : ∀ x ∈ M, 0 < x) : (conjM M).sup = M.card := by
  by_cases hM : M = 0
  . subst hM; simp [conjM]
  . have hsup : 1 ≤ M.sup := by
      rcases Multiset.exists_mem_of_ne_zero hM with ⟨x, hx⟩
      exact le_trans (hpos x hx) (Multiset.le_sup hx)
    apply le_antisymm
    . rw [Multiset.sup_le]; intro y hy
      rcases Multiset.mem_map.1 hy with ⟨j, _, rfl⟩
      exact Multiset.card_le_card (Multiset.filter_le _ M)
    . have h1 : countGe M 1 ∈ conjM M :=
        Multiset.mem_map.2 ⟨1, mem_Icc.2 ⟨le_refl 1, hsup⟩, rfl⟩
      have hc1 : countGe M 1 = M.card := by
        rw [countGe, Multiset.filter_eq_self.2 fun x hx => show 1 ≤ x from hpos x hx]
      rw [<- hc1]; exact Multiset.le_sup h1
lemma conjM_countGe_ge_iff (M : Multiset ℕ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ≤ countGe (conjM M) b ↔ b ≤ countGe M a := by
  have hfilt : countGe (conjM M) b = ((Icc 1 M.sup).filter (fun j => b ≤ countGe M j)).card := by
    simp only [countGe, conjM, Multiset.filter_map, Multiset.card_map]; rfl
  rw [hfilt]
  constructor
  . intro hle
    by_contra hlt; push Not at hlt
    have hsub : (Icc 1 M.sup).filter (fun j => b ≤ countGe M j) ⊆ Finset.Ico 1 a := by
      intro j hj
      have hj' := mem_filter.1 hj
      have hj1 := (mem_Icc.1 hj'.1).1
      refine Finset.mem_Ico.2 ⟨hj1, ?_⟩
      by_contra hge; push Not at hge
      have := countGe_antitone M hge; omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard; omega
  . intro hle
    have hasup : a ≤ M.sup := by
      by_contra hgt; push Not at hgt
      have := countGe_eq_zero_of_sup_lt M hgt; omega
    have hsub : Icc 1 a ⊆ (Icc 1 M.sup).filter (fun j => b ≤ countGe M j) := by
      intro j hj; have hj' := mem_Icc.1 hj
      exact mem_filter.2 ⟨mem_Icc.2 ⟨hj'.1, le_trans hj'.2 hasup⟩,
        le_trans hle (countGe_antitone M hj'.2)⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard; omega
lemma conjM_conjM (M : Multiset ℕ) (hpos : ∀ x ∈ M, 0 < x) : conjM (conjM M) = M := by
  ext x
  by_cases hx : x = 0
  . subst hx
    rw [Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (conjM_pos _ h) rfl,
        Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (hpos 0 h) rfl]
  . have hcg : ∀ j, 1 ≤ j -> countGe (conjM (conjM M)) j = countGe M j := fun j hj => by
      apply le_antisymm
      . by_cases h0 : countGe (conjM (conjM M)) j = 0
        . omega
        . have hpos1 : 1 ≤ countGe (conjM (conjM M)) j := by omega
          exact (conjM_countGe_ge_iff M (a := j) (b := countGe (conjM (conjM M)) j) hj hpos1).1
            ((conjM_countGe_ge_iff (conjM M) (a := countGe (conjM (conjM M)) j) (b := j) hpos1 hj).1 (le_refl _))
      . by_cases h0 : countGe M j = 0
        . omega
        . have hpos2 : 1 ≤ countGe M j := by omega
          exact (conjM_countGe_ge_iff (conjM M) (a := countGe M j) (b := j) hpos2 hj).2
            ((conjM_countGe_ge_iff M (a := j) (b := countGe M j) hj hpos2).2 (le_refl _))
    rw [count_eq_countGe_sub, count_eq_countGe_sub, hcg x (by omega), hcg (x + 1) (by omega)]
def conjugate {n : ℕ} (p : Nat.Partition n) : Nat.Partition n where
  parts := conjM p.parts
  parts_pos := fun hx => conjM_pos p.parts hx
  parts_sum := by rw [conjM_sum, p.parts_sum]
lemma conjugate_involutive {n : ℕ} (p : Nat.Partition n) : conjugate (conjugate p) = p :=
  Nat.Partition.ext (conjM_conjM p.parts fun _ hx => p.parts_pos hx)
lemma card_conjugate {n : ℕ} (p : Nat.Partition n) : (conjugate p).parts.card = p.parts.sup :=
  conjM_card p.parts
lemma sup_conjugate {n : ℕ} (p : Nat.Partition n) : (conjugate p).parts.sup = p.parts.card :=
  conjM_sup p.parts fun _ hx => p.parts_pos hx
lemma rank_conjugate {n : ℕ} (p : Nat.Partition n) : rank (conjugate p) = -rank p := by
  simp only [rank, sup_conjugate, card_conjugate]; ring
theorem NT_sub_symm (m k n : ℕ) (_hk : 0 < k) (hm : m ≤ k) :
    NT m k n - NT (k - m) k n =
      -∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => rank p ≡ (m : ℤ) [ZMOD k]),
        rank p := by
  classical
  have hkm : ((k - m : ℕ) : ℤ) ≡ -(m : ℤ) [ZMOD k] := by
    rw [Int.ModEq, Int.ofNat_sub hm]
    have : ((k : ℤ) - (m : ℤ)) % (k : ℤ) = (-(m : ℤ)) % (k : ℤ) := by
      have : (k : ℤ) - (m : ℤ) = -(m : ℤ) + (k : ℤ) * 1 := by ring
      rw [this, Int.add_mul_emod_self_left]
    exact this
  have h2 : NT (k - m) k n =
      ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => rank p ≡ (m : ℤ) [ZMOD k]),
        (p.parts.sup : ℤ) := by
    unfold NT
    refine sum_bij (fun p _ => conjugate p) ?_ ?_ ?_ ?_
    . intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [rank_conjugate]
      have := hp.2.trans hkm
      have hneg := this.neg
      rwa [neg_neg] at hneg
    . intro p₁ _ p₂ _ h
      have := congrArg conjugate h; rwa [conjugate_involutive, conjugate_involutive] at this
    . intro q hq
      refine ⟨conjugate q, ?_, conjugate_involutive q⟩
      rw [mem_filter] at hq ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [rank_conjugate]
      exact hq.2.neg.trans hkm.symm
    . intro p _
      rw [<- sup_conjugate p]
  unfold NT at h2 ⊢
  rw [h2, <- sum_sub_distrib, <- sum_neg_distrib]
  refine sum_congr rfl fun p _ => by simp only [rank]; ring
private lemma sigma_part_ext {n k a b : ℕ}
    {p₁ : Nat.Partition a} {p₂ : Nat.Partition (n - k - a)}
    {q₁ : Nat.Partition b} {q₂ : Nat.Partition (n - k - b)}
    (h1 : p₁.parts = q₁.parts) (h2 : p₂.parts = q₂.parts) :
    (⟨a, p₁, p₂⟩ : Σ i : ℕ, Nat.Partition i × Nat.Partition (n - k - i)) = ⟨b, q₁, q₂⟩ := by
  have hab : a = b := by rw [<- p₁.parts_sum, h1, q₁.parts_sum]
  subst hab
  exact congrArg (Sigma.mk a) (Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2))
variable {K : Type*} [CommRing K]
noncomputable def boundedPartGF (a : K) (d : ℕ) : PS K :=
  PowerSeries.mk fun n =>
    ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, x ≤ d),
      a ^ p.parts.card
lemma boundedPartGF_zero (a : K) : boundedPartGF a 0 = 1 := by
  ext n; rw [boundedPartGF, coeff_mk, coeff_one]
  by_cases hn : n = 0
  . subst hn
    have huniq : (univ : Finset (Nat.Partition 0)).filter (fun p => ∀ x ∈ p.parts, x ≤ 0) =
        {⟨0, fun h => absurd h (Multiset.notMem_zero _), rfl⟩} := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      . intro _; apply Nat.Partition.ext
        by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
        have hpos := p.parts_pos hx
        have hsum := p.parts_sum
        have : x ≤ p.parts.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
        omega
      . rintro rfl x hx; exact absurd hx (Multiset.notMem_zero x)
    rw [huniq, sum_singleton]; simp
  . rw [if_neg hn]
    refine sum_eq_zero fun p hp => ?_
    have hle := (mem_filter.1 hp).2
    have hne : p.parts ≠ 0 := fun h0 => hn (by rw [<- p.parts_sum, h0]; rfl)
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
    exact absurd (hle x hx) (by have := p.parts_pos hx; omega)
lemma one_sub_mul_filter_parts (a : K) (P : ℕ -> Prop) [DecidablePred P] (m : ℕ) (hm : 0 < m)
    (hPm : ¬ P m) :
    (1 - PowerSeries.C a * X ^ m) *
      PowerSeries.mk (fun n => ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x \/ x = m), a ^ p.parts.card) =
    PowerSeries.mk (fun n => ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x), a ^ p.parts.card) := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_mk, mul_assoc, coeff_C_mul]
  have hX : PowerSeries.coeff n (X ^ m *
      PowerSeries.mk (fun k => ∑ p ∈ (univ : Finset (Nat.Partition k)).filter (fun p => ∀ x ∈ p.parts, P x \/ x = m), a ^ p.parts.card)) =
      if m ≤ n then ∑ p ∈ (univ : Finset (Nat.Partition (n - m))).filter (fun p => ∀ x ∈ p.parts, P x \/ x = m), a ^ p.parts.card else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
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
lemma boundedPartGF_eq_qpochPSFinInv (a : K) (d : ℕ) : boundedPartGF a d = qpochPSFinInv a d := by
  have hmul : qpochPSFin a d * boundedPartGF a d = 1 := by
    induction d with
    | zero => simp [qpochPSFin, boundedPartGF_zero]
    | succ d ih =>
      rw [qpochPSFin_succ, mul_assoc]
      have hstep : (1 - PowerSeries.C a * X ^ (d + 1)) * boundedPartGF a (d + 1) = boundedPartGF a d := by
        have h := one_sub_mul_filter_parts a (fun x => x ≤ d) (d + 1) (Nat.succ_pos d) (by omega)
        have h1 : boundedPartGF a (d + 1) = PowerSeries.mk fun n =>
            ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, x ≤ d \/ x = d + 1), a ^ p.parts.card := by
          ext n; simp only [boundedPartGF, coeff_mk]
          congr 1; ext p; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h x hx => by have := h x hx; omega, fun h x hx => by rcases h x hx with h1 | rfl <;> omega⟩
        rw [h1]; exact h
      rw [hstep, ih]
  calc boundedPartGF a d = (qpochPSFinInv a d * qpochPSFin a d) * boundedPartGF a d := by
          rw [mul_comm (qpochPSFinInv a d), qpochPSFin_mul_inv, one_mul]
    _ = qpochPSFinInv a d * (qpochPSFin a d * boundedPartGF a d) := by ring
    _ = qpochPSFinInv a d := by rw [hmul, mul_one]
variable {K : Type*} [CommRing K]
noncomputable def rankGF (z : Kˣ) : PS K :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, ((z ^ rank p : Kˣ) : K)
def durfee {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Icc 1 p.parts.sup).filter (fun d => d ≤ countGe p.parts d)).sup id
lemma durfee_le_countGe {n : ℕ} (p : Nat.Partition n) : durfee p ≤ countGe p.parts (durfee p) := by
  by_cases h0 : durfee p = 0
  . rw [h0]; exact Nat.zero_le _
  . have hne : ((Icc 1 p.parts.sup).filter (fun d => d ≤ countGe p.parts d)).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact h0 (by simp [durfee, hempty])
    have hmem : durfee p ∈ (Icc 1 p.parts.sup).filter (fun d => d ≤ countGe p.parts d) := by
      obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup _ hne id
      rwa [durfee, heq]
    exact (mem_filter.1 hmem).2
lemma countGe_durfee_succ_le {n : ℕ} (p : Nat.Partition n) :
    countGe p.parts (durfee p + 1) ≤ durfee p := by
  by_contra hgt; push Not at hgt
  have hsup : durfee p + 1 ≤ p.parts.sup := by
    by_contra hlt; push Not at hlt
    have := countGe_eq_zero_of_sup_lt p.parts hlt; omega
  have hmem : durfee p + 1 ∈ (Icc 1 p.parts.sup).filter (fun d => d ≤ countGe p.parts d) :=
    mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hsup⟩, hgt⟩
  have hle : durfee p + 1 ≤ durfee p := Finset.le_sup (f := id) hmem
  omega
lemma durfee_le_sup {n : ℕ} (p : Nat.Partition n) : durfee p ≤ p.parts.sup := by
  by_cases h0 : durfee p = 0
  . rw [h0]; exact Nat.zero_le _
  . by_contra hgt; push Not at hgt
    have := countGe_eq_zero_of_sup_lt p.parts hgt
    have := durfee_le_countGe p; omega
lemma durfee_le_card {n : ℕ} (p : Nat.Partition n) : durfee p ≤ p.parts.card :=
  le_trans (durfee_le_countGe p) (Multiset.card_le_card (Multiset.filter_le _ _))
lemma durfee_sq_le {n : ℕ} (p : Nat.Partition n) : durfee p * durfee p ≤ n := by
  have hle : ∀ j ∈ Icc 1 (durfee p), durfee p ≤ countGe p.parts j := fun j hj =>
    le_trans (durfee_le_countGe p) (countGe_antitone p.parts (mem_Icc.1 hj).2)
  have h1 : durfee p * durfee p = ∑ _j ∈ Icc 1 (durfee p), durfee p := by
    simp [Nat.card_Icc]
  have h2 : ∑ j ∈ Icc 1 (durfee p), durfee p ≤ ∑ j ∈ Icc 1 p.parts.sup, countGe p.parts j :=
    le_trans (Finset.sum_le_sum hle)
      (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (durfee_le_sup p)))
  rw [sum_countGe_eq_sum p.parts.sup p.parts (fun _ hx => Multiset.le_sup hx), p.parts_sum] at h2
  omega
theorem rankGF_eq_durfeeSum (z : Kˣ) :
    rankGF z = PowerSeries.mk fun n =>
      ∑ d ∈ range (n + 1),
        PowerSeries.coeff n (qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
          X ^ (d * d)) := by
  classical
  ext n
  rw [rankGF, coeff_mk, coeff_mk]
  have hfib : ∑ p : Nat.Partition n, ((z ^ rank p : Kˣ) : K) =
      ∑ d ∈ range (n + 1),
        ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => durfee p = d),
          ((z ^ rank p : Kˣ) : K) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p _ => mem_range.2 ?_) _
    have hsq := durfee_sq_le p
    have : durfee p ≤ durfee p * durfee p := Nat.le_mul_self _
    omega
  rw [hfib]
  refine sum_congr rfl fun d _ => ?_
  rw [<- boundedPartGF_eq_qpochPSFinInv (z : K) d, <- boundedPartGF_eq_qpochPSFinInv ((z⁻¹ : Kˣ) : K) d]
  by_cases hdn : d * d ≤ n
  . rw [mul_comm _ (X ^ (d * d)), PowerSeries.coeff_X_pow_mul', if_pos hdn, ps_coeff_mul]
    simp only [boundedPartGF, coeff_mk]
    let R := Finset.sigma (range (n - d * d + 1)) fun a =>
      ((univ : Finset (Nat.Partition a)).filter (fun p => ∀ x ∈ p.parts, x ≤ d)) ×ˢ
      ((univ : Finset (Nat.Partition (n - d * d - a))).filter (fun p => ∀ x ∈ p.parts, x ≤ d))
    have hR : ∑ a ∈ range (n - d * d + 1),
        (∑ p₁ ∈ (univ : Finset (Nat.Partition a)).filter (fun p => ∀ x ∈ p.parts, x ≤ d), (z : K) ^ p₁.parts.card) *
        (∑ p₂ ∈ (univ : Finset (Nat.Partition (n - d * d - a))).filter (fun p => ∀ x ∈ p.parts, x ≤ d), ((z⁻¹ : Kˣ) : K) ^ p₂.parts.card) =
        ∑ t ∈ R, (z : K) ^ t.2.1.parts.card * ((z⁻¹ : Kˣ) : K) ^ t.2.2.parts.card := by
      simp only [R, Finset.sum_sigma, Finset.sum_product]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun _ _ => mul_sum _ _ _
    rw [hR]
    refine sum_bij (fun p hp => by
      have hd : durfee p = d := (mem_filter.1 hp).2
      let A : Multiset ℕ := (Icc (d + 1) p.parts.sup).val.map (countGe p.parts)
      let B : Multiset ℕ := p.parts.filter (· < d) + Multiset.replicate (countGe p.parts d - d) d
      have hAsum : A.sum = ∑ j ∈ Icc (d + 1) p.parts.sup, countGe p.parts j := rfl
      have hBsum : B.sum = (p.parts.filter (· < d)).sum + (countGe p.parts d - d) * d := by
        simp [B, Multiset.sum_add, Multiset.sum_replicate]
      have hA_plus_B : d * d + A.sum + B.sum = n := by
        have htot := sum_countGe_eq_sum p.parts.sup p.parts (fun _ hx => Multiset.le_sup hx)
        rw [p.parts_sum] at htot
        have hdsup : d ≤ p.parts.sup := hd ▸ durfee_le_sup p
        have hpart : Icc 1 p.parts.sup = Icc 1 d ∪ Icc (d + 1) p.parts.sup := by
          ext j; simp only [Finset.mem_union, mem_Icc]; omega
        rw [hpart, Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 => by
          have := (mem_Icc.1 h1).2; have := (mem_Icc.1 h2).1; omega)] at htot
        have hlow : ∑ j ∈ Icc 1 d, countGe p.parts j =
            (p.parts.filter (· < d)).sum + countGe p.parts d * d := by
          have hdecomp : p.parts = p.parts.filter (· < d) + p.parts.filter (d ≤ ·) := by
            ext x; simp only [Multiset.count_add, Multiset.count_filter]
            by_cases hx : x < d
            . rw [if_pos hx, if_neg (by omega), add_zero]
            . rw [if_neg hx, if_pos (by omega), zero_add]
          have hcg_add : ∀ j ∈ Icc 1 d,
              countGe p.parts j = countGe (p.parts.filter (· < d)) j + countGe p.parts d := fun j hj => by
            have hjd := (mem_Icc.1 hj).2
            conv_lhs => rw [hdecomp]
            simp only [countGe, Multiset.filter_add, Multiset.card_add]
            congr 1
            rw [Multiset.filter_eq_self.2 fun x hx => le_trans hjd (Multiset.mem_filter.1 hx).2]
          rw [sum_congr rfl hcg_add, sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            smul_eq_mul, mul_comm, sum_countGe_eq_sum d _ (fun x hx => by have := (Multiset.mem_filter.1 hx).2; omega)]
          have : d + 1 - 1 = d := by omega
          rw [this]
        have hdc : d ≤ countGe p.parts d := hd ▸ durfee_le_countGe p
        rw [hAsum, hBsum]
        have hsub : (countGe p.parts d - d) * d + d * d = countGe p.parts d * d := by
          rw [<- Nat.add_mul, Nat.sub_add_cancel hdc]
        omega
      exact ⟨A.sum,
        ⟨A, fun hx => by
          rcases Multiset.mem_map.1 hx with ⟨j, hj, rfl⟩
          have hj' := mem_Icc.1 (show j ∈ Icc (d + 1) p.parts.sup from hj)
          exact countGe_pos_of_le_sup p.parts (by omega) hj'.2,
          rfl⟩,
        ⟨B, fun hx => by
          rcases Multiset.mem_add.1 hx with h1 | h2
          . exact p.parts_pos (Multiset.mem_of_mem_filter h1)
          . rcases Multiset.mem_replicate.1 h2 with ⟨hne, hxd⟩
            rw [hxd]
            by_contra hd0; push Not at hd0
            have hd0' : d = 0 := by omega
            have hcnt : countGe p.parts 1 ≤ 0 := by
              have := countGe_durfee_succ_le p; rw [hd, hd0'] at this; exact this
            have hnil : p.parts = 0 := by
              by_contra hne'; rcases Multiset.exists_mem_of_ne_zero hne' with ⟨y, hy⟩
              have h1 : 0 < countGe p.parts 1 := countGe_pos_of_le_sup p.parts (le_refl 1) (le_trans (p.parts_pos hy) (Multiset.le_sup hy))
              omega
            rw [hnil, hd0'] at hne; simp [countGe] at hne,
          by omega⟩⟩) ?_ ?_ ?_ ?_
    ·
      intro p hp
      have hd : durfee p = d := (mem_filter.1 hp).2
      simp only [R, Finset.mem_sigma, mem_range, mem_product, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      . have htot := sum_countGe_eq_sum p.parts.sup p.parts (fun _ hx => Multiset.le_sup hx)
        rw [p.parts_sum] at htot
        have hdsup : d ≤ p.parts.sup := hd ▸ durfee_le_sup p
        have hpart : Icc 1 p.parts.sup = Icc 1 d ∪ Icc (d + 1) p.parts.sup := by
          ext j; simp only [Finset.mem_union, mem_Icc]; omega
        rw [hpart, Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 => by
          have := (mem_Icc.1 h1).2; have := (mem_Icc.1 h2).1; omega)] at htot
        have hle1 : d * d ≤ ∑ j ∈ Icc 1 d, countGe p.parts j := by
          calc d * d = ∑ _j ∈ Icc 1 d, d := by simp [Nat.card_Icc]
            _ ≤ ∑ j ∈ Icc 1 d, countGe p.parts j :=
                Finset.sum_le_sum fun j hj => le_trans (hd ▸ durfee_le_countGe p) (countGe_antitone p.parts (mem_Icc.1 hj).2)
        change (∑ j ∈ Icc (d + 1) p.parts.sup, countGe p.parts j) < n - d * d + 1
        omega
      . intro x hx
        rcases Multiset.mem_map.1 hx with ⟨j, hj, rfl⟩
        exact le_trans (countGe_antitone p.parts (mem_Icc.1 (show j ∈ Icc (d + 1) p.parts.sup from hj)).1) (hd ▸ countGe_durfee_succ_le p)
      . intro x hx
        rcases Multiset.mem_add.1 hx with h1 | h2
        . have := (Multiset.mem_filter.1 h1).2; omega
        . rw [(Multiset.mem_replicate.1 h2).2]
    ·
      intro p₁ hp₁ p₂ hp₂ heq
      have hd₁ : durfee p₁ = d := (mem_filter.1 hp₁).2
      have hd₂ : durfee p₂ = d := (mem_filter.1 hp₂).2
      have hAeq : ((Icc (d + 1) p₁.parts.sup).val.map (countGe p₁.parts)) =
          ((Icc (d + 1) p₂.parts.sup).val.map (countGe p₂.parts)) :=
        congrArg (fun t => t.2.1.parts) heq
      have hBeq : (p₁.parts.filter (· < d) + Multiset.replicate (countGe p₁.parts d - d) d) =
          (p₂.parts.filter (· < d) + Multiset.replicate (countGe p₂.parts d - d) d) :=
        congrArg (fun t => t.2.2.parts) heq
      apply Nat.Partition.ext; ext x
      by_cases hxlt : x < d
      . have hc := congrArg (fun M => M.count x) hBeq
        simp only [Multiset.count_add, Multiset.count_filter, if_pos hxlt, Multiset.count_replicate,
          if_neg (Ne.symm (ne_of_lt hxlt)), add_zero] at hc
        exact hc
      . by_cases hxd : x = d
        . subst hxd
          have hcd : countGe p₁.parts x = countGe p₂.parts x := by
            have hc := congrArg (fun M => M.count x) hBeq
            simp only [Multiset.count_add, Multiset.count_filter, if_neg (lt_irrefl x),
              Multiset.count_replicate_self, zero_add] at hc
            have h1 := hd₁ ▸ durfee_le_countGe p₁; have h2 := hd₂ ▸ durfee_le_countGe p₂; omega
          have hc1 : countGe p₁.parts (x + 1) = countGe p₂.parts (x + 1) := by
            have hsupA := congrArg Multiset.sup hAeq
            have hsup_eq : ∀ (p : Nat.Partition n), durfee p = x ->
                ((Icc (x + 1) p.parts.sup).val.map (countGe p.parts)).sup = countGe p.parts (x + 1) := fun p hp => by
              by_cases hlt : p.parts.sup < x + 1
              . rw [countGe_eq_zero_of_sup_lt p.parts hlt]
                have : Icc (x + 1) p.parts.sup = ∅ := Finset.Icc_eq_empty (by omega)
                rw [this]; rfl
              . apply le_antisymm
                . rw [Multiset.sup_le]; intro y hy
                  rcases Multiset.mem_map.1 hy with ⟨j, hj, rfl⟩
                  exact countGe_antitone p.parts (mem_Icc.1 (show j ∈ Icc (x + 1) p.parts.sup from hj)).1
                . exact Multiset.le_sup (Multiset.mem_map.2 ⟨x + 1, mem_Icc.2 ⟨le_refl (x + 1), by omega⟩, rfl⟩)
            rw [hsup_eq p₁ hd₁, hsup_eq p₂ hd₂] at hsupA; exact hsupA
          rw [count_eq_countGe_sub, count_eq_countGe_sub, hcd, hc1]
        ·
          have hcg_gt : ∀ j ≥ d + 1, countGe p₁.parts j = countGe p₂.parts j := fun j hj => by
            have hiff : ∀ (p : Nat.Partition n) (k : ℕ), 1 ≤ k ->
                (j - d ≤ countGe ((Icc (d + 1) p.parts.sup).val.map (countGe p.parts)) k ↔
                  k ≤ countGe p.parts j) := fun p k hk => by
              have hfilt : countGe ((Icc (d + 1) p.parts.sup).val.map (countGe p.parts)) k =
                  ((Icc (d + 1) p.parts.sup).filter (fun i => k ≤ countGe p.parts i)).card := by
                simp only [countGe, Multiset.filter_map, Multiset.card_map]; rfl
              rw [hfilt]; constructor
              . intro hle; by_contra hlt; push Not at hlt
                have hsub : (Icc (d + 1) p.parts.sup).filter (fun i => k ≤ countGe p.parts i) ⊆
                    Finset.Ico (d + 1) j := by
                  intro i hi; have hi' := mem_filter.1 hi
                  refine Finset.mem_Ico.2 ⟨(mem_Icc.1 hi'.1).1, ?_⟩
                  by_contra hge; push Not at hge
                  have := countGe_antitone p.parts hge; omega
                have hc := Finset.card_le_card hsub; rw [Nat.card_Ico] at hc; omega
              . intro hle
                have hjsup : j ≤ p.parts.sup := by
                  by_contra hgt; push Not at hgt; have := countGe_eq_zero_of_sup_lt p.parts hgt; omega
                have hsub : Icc (d + 1) j ⊆
                    (Icc (d + 1) p.parts.sup).filter (fun i => k ≤ countGe p.parts i) := by
                  intro i hi; have hi' := mem_Icc.1 hi
                  exact mem_filter.2 ⟨mem_Icc.2 ⟨hi'.1, le_trans hi'.2 hjsup⟩,
                    le_trans hle (countGe_antitone p.parts hi'.2)⟩
                have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
            apply le_antisymm
            . by_cases h0 : countGe p₁.parts j = 0; · omega
              exact (hiff p₂ _ (by omega)).1 (hAeq ▸ (hiff p₁ _ (by omega)).2 (le_refl _))
            . by_cases h0 : countGe p₂.parts j = 0; · omega
              exact (hiff p₁ _ (by omega)).1 (hAeq.symm ▸ (hiff p₂ _ (by omega)).2 (le_refl _))
          rw [count_eq_countGe_sub, count_eq_countGe_sub, hcg_gt x (by omega), hcg_gt (x + 1) (by omega)]
    ·
      intro t ht
      simp only [R, Finset.mem_sigma, mem_range, mem_product, mem_filter, mem_univ, true_and] at ht
      rcases t with ⟨a, p₁, p₂⟩
      dsimp only at ht
      rcases ht with ⟨ha, hp₁_le, hp₂_le⟩
      let top : Multiset ℕ := (Icc 1 d).val.map (fun i => d + countGe p₁.parts i)
      let P : Multiset ℕ := top + p₂.parts
      have hPpos : ∀ x ∈ P, 0 < x := fun x hx => by
        rcases Multiset.mem_add.1 hx with h1 | h2
        . rcases Multiset.mem_map.1 h1 with ⟨i, hi, rfl⟩
          have hi' := mem_Icc.1 (show i ∈ Icc 1 d from hi); omega
        . exact p₂.parts_pos h2
      have hPsum : P.sum = n := by
        have htop : top.sum = d * d + a := by
          change ∑ i ∈ Icc 1 d, (d + countGe p₁.parts i) = d * d + a
          rw [sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
            sum_countGe_eq_sum d p₁.parts hp₁_le, p₁.parts_sum]
          have : d + 1 - 1 = d := by omega
          rw [this]
        rw [Multiset.sum_add, htop, p₂.parts_sum]; omega
      let q : Nat.Partition n := ⟨P, fun hx => hPpos _ hx, hPsum⟩
      have hq_cd : countGe P d = d + p₂.parts.count d := by
        simp only [countGe, P, Multiset.filter_add, Multiset.card_add]
        have h1 : (top.filter (d ≤ ·)).card = d := by
          rw [Multiset.filter_eq_self.2 (fun x hx => by
            rcases Multiset.mem_map.1 hx with ⟨i, _, rfl⟩; omega)]
          simp [top, Nat.card_Icc]
        have h2 : (p₂.parts.filter (d ≤ ·)).card = p₂.parts.count d := by
          rw [Multiset.count_eq_card_filter_eq]; congr 1
          refine Multiset.filter_congr fun x hx => by have := hp₂_le x hx; omega
        rw [h1, h2]
      have hq_cd1 : ∀ j ≥ d + 1, countGe P j = countGe (conjM p₁.parts) (j - d) := fun j hj => by
        have h2 : (p₂.parts.filter (j ≤ ·)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; intro x hx; have := hp₂_le x hx; omega
        simp only [countGe, P, Multiset.filter_add, Multiset.card_add, h2, add_zero]
        have htop_f : (top.filter (j ≤ ·)).card = ((Icc 1 d).filter (fun i => j - d ≤ countGe p₁.parts i)).card := by
          simp only [top, Multiset.filter_map, Multiset.card_map]
          change ((Icc 1 d).val.filter (fun i => j ≤ d + countGe p₁.parts i)).card =
            ((Icc 1 d).val.filter (fun i => j - d ≤ countGe p₁.parts i)).card
          congr 1; exact Multiset.filter_congr fun i _ => by omega
        have hconj_f : (conjM p₁.parts).filter (j - d ≤ ·) =
            ((Icc 1 p₁.parts.sup).filter (fun i => j - d ≤ countGe p₁.parts i)).val.map (countGe p₁.parts) := by
          simp [conjM, Multiset.filter_map, Finset.filter_val]
        rw [htop_f, hconj_f, Multiset.card_map]
        congr 1; ext i; simp only [mem_filter, mem_Icc]
        have hsup1 : p₁.parts.sup ≤ d := Multiset.sup_le.2 hp₁_le
        constructor
        . rintro ⟨⟨hi1, hid⟩, hle⟩
          refine ⟨⟨hi1, ?_⟩, hle⟩
          by_contra hgt; push Not at hgt; have := countGe_eq_zero_of_sup_lt p₁.parts hgt; omega
        . rintro ⟨⟨hi1, hisup⟩, hle⟩; exact ⟨⟨hi1, le_trans hisup hsup1⟩, hle⟩
      have hq_durfee : durfee q = d := by
        apply le_antisymm
        . by_contra hgt; push Not at hgt
          have h1 : durfee q ≤ countGe P (durfee q) := durfee_le_countGe q
          have h2 := countGe_antitone P (show d + 1 ≤ durfee q by omega)
          have h3 : countGe P (d + 1) ≤ d := by
            rw [hq_cd1 (d + 1) (le_refl _)]
            have hle := Multiset.card_le_card (Multiset.filter_le (d + 1 - d ≤ ·) (conjM p₁.parts))
            rw [conjM_card] at hle
            exact le_trans hle (Multiset.sup_le.2 hp₁_le)
          omega
        . by_cases hd0 : d = 0; · omega
          have hdsup : d ≤ P.sup := by
            have hmem : d + countGe p₁.parts 1 ∈ P :=
              Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨1, mem_Icc.2 ⟨le_refl 1, by omega⟩, rfl⟩))
            exact le_trans (Nat.le_add_right _ _) (Multiset.le_sup hmem)
          unfold durfee; dsimp only [q]
          exact Finset.le_sup (f := id) (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hdsup⟩, by rw [hq_cd]; omega⟩)
      refine ⟨q, mem_filter.2 ⟨mem_univ _, hq_durfee⟩, ?_⟩
      have hA_rec : (Icc (d + 1) P.sup).val.map (countGe P) = p₁.parts := by
        have hPsup : P.sup = d + (conjM p₁.parts).sup := by
          rw [conjM_sup p₁.parts fun _ hx => p₁.parts_pos hx]
          by_cases hd0 : d = 0
          . subst hd0
            have hp10 : p₁.parts = 0 := by
              by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
              have := p₁.parts_pos hx; have := hp₁_le x hx; omega
            have hp20 : p₂.parts = 0 := by
              by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
              have := p₂.parts_pos hx; have := hp₂_le x hx; omega
            simp [P, top, hp10, hp20]
          . apply le_antisymm
            . rw [Multiset.sup_le]; intro x hx
              rcases Multiset.mem_add.1 hx with h1 | h2
              . rcases Multiset.mem_map.1 h1 with ⟨i, _, rfl⟩
                unfold countGe
                have := Multiset.card_le_card (Multiset.filter_le (i ≤ ·) p₁.parts); omega
              . have := hp₂_le x h2; omega
            . have hmem : d + countGe p₁.parts 1 ∈ P :=
                Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨1, mem_Icc.2 ⟨le_refl 1, by omega⟩, rfl⟩))
              have hc1 : countGe p₁.parts 1 = p₁.parts.card := by
                rw [countGe, Multiset.filter_eq_self.2 fun x hx => show 1 ≤ x from p₁.parts_pos hx]
              rw [<- hc1]; exact Multiset.le_sup hmem
        have hmap_eq : (Icc (d + 1) P.sup).val.map (countGe P) = conjM (conjM p₁.parts) := by
          rw [hPsup]; conv_rhs => rw [conjM]
          have hshift : Icc (d + 1) (d + (conjM p₁.parts).sup) =
              (Icc 1 (conjM p₁.parts).sup).image (d + ·) := by
            ext j; simp only [mem_Icc, mem_image]
            constructor
            . intro hj; exact ⟨j - d, ⟨by omega, by omega⟩, by omega⟩
            . rintro ⟨i, hi, rfl⟩; omega
          rw [hshift, Finset.image_val_of_injOn (fun _ _ _ _ h => by omega), Multiset.map_map]
          refine Multiset.map_congr rfl fun i hi => ?_
          have hi1 := (mem_Icc.1 (show i ∈ Icc 1 (conjM p₁.parts).sup from hi)).1
          dsimp only [Function.comp_apply]
          rw [hq_cd1 (d + i) (by omega), Nat.add_sub_cancel_left]
        rw [hmap_eq, conjM_conjM p₁.parts fun _ hx => p₁.parts_pos hx]
      have hB_rec : P.filter (· < d) + Multiset.replicate (countGe P d - d) d = p₂.parts := by
        have htop_lt : top.filter (· < d) = 0 := by
          rw [Multiset.filter_eq_nil]; intro x hx; rcases Multiset.mem_map.1 hx with ⟨i, _, rfl⟩; omega
        rw [hq_cd, Nat.add_sub_cancel_left]
        simp only [P, Multiset.filter_add, htop_lt, zero_add]
        ext x
        by_cases hx : x < d
        . simp [hx, Multiset.count_replicate, Ne.symm (ne_of_lt hx)]
        . by_cases hxd : x = d
          . subst hxd; simp [Multiset.count_replicate_self]
          . simp only [Multiset.count_add, Multiset.count_filter, if_neg hx, Multiset.count_replicate,
              if_neg (Ne.symm hxd), add_zero]
            symm; exact Multiset.count_eq_zero.2 fun hmem => absurd (hp₂_le x hmem) (by omega)
      exact sigma_part_ext hA_rec hB_rec
    ·
      intro p hp
      have hd : durfee p = d := (mem_filter.1 hp).2
      have hAcard : ((Icc (d + 1) p.parts.sup).val.map (countGe p.parts)).card = p.parts.sup - d := by
        simp [Nat.card_Icc]
      have hBcard : (p.parts.filter (· < d) + Multiset.replicate (countGe p.parts d - d) d).card = p.parts.card - d := by
        rw [Multiset.card_add, Multiset.card_replicate]
        have hdecomp : p.parts.card = (p.parts.filter (· < d)).card + countGe p.parts d := by
          rw [countGe, <- Multiset.card_add]
          congr 1; ext x; simp only [Multiset.count_add, Multiset.count_filter]
          by_cases hx : x < d
          . rw [if_pos hx, if_neg (by omega), add_zero]
          . rw [if_neg hx, if_pos (by omega), zero_add]
        have hdc : d ≤ countGe p.parts d := hd ▸ durfee_le_countGe p
        omega
      dsimp only
      rw [hAcard, hBcard]
      have hdsup : d ≤ p.parts.sup := hd ▸ durfee_le_sup p
      have hdcard : d ≤ p.parts.card := hd ▸ durfee_le_card p
      have hrank : rank p = ((p.parts.sup - d : ℕ) : ℤ) - ((p.parts.card - d : ℕ) : ℤ) := by
        simp only [rank, Int.ofNat_sub hdsup, Int.ofNat_sub hdcard]; ring
      rw [hrank, zpow_sub, zpow_natCast, zpow_natCast, val_mul, Units.val_pow_eq_pow_val,
        <- inv_pow, Units.val_pow_eq_pow_val]
  ·
    rw [mul_comm _ (X ^ (d * d)), PowerSeries.coeff_X_pow_mul', if_neg hdn]
    refine sum_eq_zero fun p hp => ?_
    have hd : durfee p = d := (mem_filter.1 hp).2
    have := durfee_sq_le p; rw [hd] at this; exact absurd this hdn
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
private noncomputable def pfPolyG' (d : ℕ) : Polynomial (Polynomial ℤ) :=
  let P := Polynomial ℤ
  let q' : P := Polynomial.X
  let qP' : ℕ -> P := fun m => ∏ j ∈ range m, (1 - q' ^ (j + 1))
  let qP_div' : ℕ -> ℕ -> P := fun a b => ∏ j ∈ Finset.Ico a b, (1 - q' ^ (j + 1))
  let linF' : ℕ -> Polynomial P := fun j =>
    Polynomial.C (1 + q' ^ (2 * j)) - Polynomial.C (q' ^ j) * Polynomial.X
  Polynomial.C (qP_div' d (2 * d)) * (∏ j ∈ Icc 1 d, linF' j) +
  ∑ n ∈ Icc 1 d,
    Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
      qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
    (Polynomial.C (2 : P) - Polynomial.X) *
    (∏ j ∈ (Icc 1 d).erase n, linF' j) -
  Polynomial.C (qP' d * qP' (2 * d))
private lemma pfPolyG'_eq_zero (d : ℕ) : pfPolyG' d = 0 := by
  let R := LP ℤ
  let q : R := (laurentT : R)
  let qP : ℕ -> R := fun m => ∏ j ∈ range m, (1 - q ^ (j + 1))
  let qP_div : ℕ -> ℕ -> R := fun a b => ∏ j ∈ Finset.Ico a b, (1 - q ^ (j + 1))
  have hqP_split : ∀ a b, a ≤ b -> qP b = qP a * qP_div a b := fun a b hab => by
    dsimp [qP, qP_div]
    rw [<- Finset.prod_union (Finset.disjoint_left.2 fun x h1 h2 => by
      have := mem_range.1 h1; have := (Finset.mem_Ico.1 h2).1; omega)]
    congr 1; ext x; simp only [mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  let linF : ℕ -> Polynomial R := fun j =>
    Polynomial.C (1 + q ^ (2 * j)) - Polynomial.C (q ^ j) * Polynomial.X
  let G : Polynomial R :=
    Polynomial.C (qP_div d (2 * d)) * (∏ j ∈ Icc 1 d, linF j) +
    ∑ n ∈ Icc 1 d,
      Polynomial.C ((if Even n then (1 : R) else -1) * q ^ (n * (n + 1) / 2) *
        qP_div (d - n) d * qP_div (d + n) (2 * d) * (1 + q ^ n)) *
      (Polynomial.C (2 : R) - Polynomial.X) *
      (∏ j ∈ (Icc 1 d).erase n, linF j) -
    Polynomial.C (qP d * qP (2 * d))
  have hdeg_lin : ∀ j, (linF j).natDegree ≤ 1 := fun j =>
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
        (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])))
  have hdeg_prod : ∀ s : Finset ℕ, (∏ j ∈ s, linF j).natDegree ≤ s.card := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      exact le_trans Polynomial.natDegree_mul_le (by have := hdeg_lin a; omega)
  have hG_deg : G.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; exact Nat.zero_le d))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    . refine le_trans Polynomial.natDegree_mul_le ?_
      have := hdeg_prod (Icc 1 d); rw [Nat.card_Icc] at this; rw [Polynomial.natDegree_C]; omega
    . refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun n hn => ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (Polynomial.C ((if Even n then (1 : R) else -1) * q ^ (n * (n + 1) / 2) *
          qP_div (d - n) d * qP_div (d + n) (2 * d) * (1 + q ^ n)) * (Polynomial.C (2 : R) - Polynomial.X)).natDegree ≤ 1 :=
        le_trans Polynomial.natDegree_mul_le (by
          have : (Polynomial.C (2 : R) - Polynomial.X).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) (by rw [Polynomial.natDegree_X]))
          rw [Polynomial.natDegree_C]; omega)
      have h2 := hdeg_prod ((Icc 1 d).erase n)
      rw [Finset.card_erase_of_mem hn, Nat.card_Icc] at h2
      have hd1 : 1 ≤ d := by have := mem_Icc.1 hn; omega
      omega
  let Xk : ℕ -> R := fun k => ((laurentT ^ (k : ℤ) : (LP ℤ)ˣ) : R) +
    ((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R)
  have hlin_eval : ∀ j k : ℕ, Polynomial.eval (Xk k) (linF j) =
      (1 - ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R)) *
      (1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R)) := fun j k => by
    simp only [linF, Xk, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hq_j : q ^ j = ((laurentT ^ (j : ℤ) : (LP ℤ)ˣ) : R) := by
      rw [zpow_natCast]; simp [q]
    have hq_2j : q ^ (2 * j) = ((laurentT ^ ((2 * j : ℕ) : ℤ) : (LP ℤ)ˣ) : R) := by
      rw [zpow_natCast]; simp [q]
    have h1 : q ^ j * ((laurentT ^ (k : ℤ) : (LP ℤ)ˣ) : R) =
        ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R) := by
      rw [hq_j, <- val_mul, <- zpow_add]
    have h2 : q ^ j * ((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R) =
        ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R) := by
      rw [hq_j, <- val_mul, <- zpow_add]; rfl
    have h3 : ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R) *
        ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R) = q ^ (2 * j) := by
      rw [<- val_mul, <- zpow_add, hq_2j]
      congr 2; push_cast; ring
    rw [<- h3, <- h1, <- h2]; ring
  have hG_eval : ∀ k ∈ range (d + 1), Polynomial.eval (Xk k) G = 0 := by
    intro k hk; have hkd : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
    simp only [G, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_finsetSum]
    by_cases hk0 : k = 0
    . subst hk0
      have hX0 : Xk 0 = 2 := by simp [Xk]; ring
      rw [hX0, sub_self]
      have hsum0 : ∑ n ∈ Icc 1 d,
          ((if Even n then (1 : R) else -1) * q ^ (n * (n + 1) / 2) * qP_div (d - n) d *
            qP_div (d + n) (2 * d) * (1 + q ^ n)) * 0 * ∏ j ∈ (Icc 1 d).erase n, Polynomial.eval 2 (linF j) = 0 :=
        sum_eq_zero fun _ _ => by ring
      rw [hsum0, add_zero]
      have hprod0 : ∏ j ∈ Icc 1 d, Polynomial.eval (2 : R) (linF j) = qP d * qP d := by
        have h1 : ∀ j ∈ Icc 1 d, Polynomial.eval (2 : R) (linF j) = (1 - q ^ j) * (1 - q ^ j) := fun j _ => by
          simp only [linF, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          rw [mul_comm 2 j, pow_mul]; ring
        rw [prod_congr rfl h1, Finset.prod_mul_distrib]
        have hreidx : ∏ j ∈ Icc 1 d, (1 - q ^ j) = qP d := by
          dsimp [qP]; refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          . intro j hj; have := mem_Icc.1 hj; exact mem_range.2 (by omega)
          . intro j₁ hj₁ j₂ hj₂ h; have := mem_Icc.1 hj₁; have := mem_Icc.1 hj₂; omega
          . intro i hi; have := mem_range.1 hi; exact ⟨i + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
          . intro j hj; have := mem_Icc.1 hj; congr 2; omega
        rw [hreidx]
      rw [hprod0, <- mul_assoc, mul_comm (qP_div d (2 * d)), <- hqP_split d (2 * d) (by omega), mul_comm, sub_self]
    . have hk1 : 1 ≤ k := by omega
      have hlin_kk : Polynomial.eval (Xk k) (linF k) = 0 := by
        rw [hlin_eval k k, sub_self, zpow_zero, val_one, sub_self, mul_zero]
      have hfirst0 : ∏ j ∈ Icc 1 d, Polynomial.eval (Xk k) (linF j) = 0 :=
        Finset.prod_eq_zero (mem_Icc.2 ⟨hk1, hkd⟩) hlin_kk
      rw [hfirst0, mul_zero, zero_add]
      rw [sum_eq_single k]
      ·
        have herase : ∏ j ∈ (Icc 1 d).erase k, Polynomial.eval (Xk k) (linF j) =
            (∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R))) *
            (∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R))) := by
          rw [<- Finset.prod_mul_distrib]
          exact prod_congr rfl fun j _ => hlin_eval j k
        have hfac1 : (1 + q ^ k) * (2 - Xk k) =
            -((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R) * (1 - q ^ k) * (1 - q ^ (2 * k)) := by
          dsimp [Xk]
          have hq_k : q ^ k = ((laurentT ^ (k : ℤ) : (LP ℤ)ˣ) : R) := by simp [q, zpow_natCast]
          have hq_2k : q ^ (2 * k) = q ^ k * q ^ k := by rw [two_mul, pow_add]
          have hinv : ((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R) * q ^ k = 1 := by
            rw [hq_k, <- val_mul, <- zpow_add, neg_add_cancel, zpow_zero, val_one]
          rw [hq_2k, <- hq_k]
          calc (1 + q ^ k) * (2 - (q ^ k + ((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R)))
              = (1 + q ^ k) * (2 * (((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R) * q ^ k) -
                  q ^ k * (((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R) * q ^ k) -
                  ((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R)) := by rw [hinv]; ring
            _ = _ := by ring
        have hfac2 : (1 - q ^ (2 * k)) *
            ∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R)) =
            qP_div k (d + k) := by
          have h2k : 1 - q ^ (2 * k) = 1 - ((laurentT ^ ((k : ℤ) + k) : (LP ℤ)ˣ) : R) := by
            congr 1; simp [q, two_mul, zpow_natCast, pow_add, zpow_add]
          rw [h2k, Finset.mul_prod_erase (Icc 1 d) (fun j => 1 - ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R))
            (mem_Icc.2 ⟨hk1, hkd⟩)]
          dsimp [qP_div]
          refine Finset.prod_bij (fun j _ => j + k - 1) ?_ ?_ ?_ ?_
          . intro j hj; have := mem_Icc.1 hj; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
          . intro j₁ hj₁ j₂ hj₂ h; have := mem_Icc.1 hj₁; have := mem_Icc.1 hj₂; omega
          . intro i hi; have := Finset.mem_Ico.1 hi; exact ⟨i + 1 - k, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
          . intro j hj; have := mem_Icc.1 hj
            congr 1
            have : ((j : ℤ) + k) = ((j + k - 1 + 1 : ℕ) : ℤ) := by omega
            rw [this, zpow_natCast]; simp [q]
        have hfac3 : ∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R)) =
            (if Even (k - 1) then (1 : R) else -1) *
              ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LP ℤ)ˣ) : R) *
              qP (k - 1) * qP (d - k) := by
          have hsplitE : (Icc 1 d).erase k = Finset.Ico 1 k ∪ Icc (k + 1) d := by
            ext j; simp only [Finset.mem_erase, mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
          rw [hsplitE, Finset.prod_union (Finset.disjoint_left.2 fun _ h1 h2 => by
            have := (Finset.mem_Ico.1 h1).2; have := (mem_Icc.1 h2).1; omega)]
          have hhi : ∏ j ∈ Icc (k + 1) d, (1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R)) = qP (d - k) := by
            dsimp [qP]; refine Finset.prod_bij (fun j _ => j - k - 1) ?_ ?_ ?_ ?_
            . intro j hj; have := mem_Icc.1 hj; exact mem_range.2 (by omega)
            . intro j₁ hj₁ j₂ hj₂ h; have := mem_Icc.1 hj₁; have := mem_Icc.1 hj₂; omega
            . intro i hi; have := mem_range.1 hi; exact ⟨k + i + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
            . intro j hj; have := mem_Icc.1 hj
              congr 1; have : ((j : ℤ) - k) = ((j - k - 1 + 1 : ℕ) : ℤ) := by omega
              rw [this, zpow_natCast]; simp [q]
          have hlo : ∏ j ∈ Finset.Ico 1 k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R)) =
              (if Even (k - 1) then (1 : R) else -1) *
                ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LP ℤ)ˣ) : R) * qP (k - 1) := by
            have hterm : ∀ j ∈ Finset.Ico 1 k,
                1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R) =
                  (-((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R)) * (1 - q ^ (k - j)) := fun j hj => by
              have hjk : j < k := (Finset.mem_Ico.1 hj).2
              have hmul : ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R) * q ^ (k - j) = 1 := by
                have : q ^ (k - j) = ((laurentT ^ ((k - j : ℕ) : ℤ) : (LP ℤ)ˣ) : R) := by simp [q, zpow_natCast]
                rw [this, <- val_mul, <- zpow_add]
                have : (j : ℤ) - k + ((k - j : ℕ) : ℤ) = 0 := by omega
                rw [this, zpow_zero, val_one]
              calc 1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R)
                  = ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R) * q ^ (k - j) -
                    ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R) := by rw [hmul]
                _ = _ := by ring
            rw [prod_congr rfl hterm, Finset.prod_mul_distrib]
            have hneg : ∏ j ∈ Finset.Ico 1 k, (-((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R)) =
                (if Even (k - 1) then (1 : R) else -1) *
                  ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LP ℤ)ˣ) : R) := by
              have hneg1 : ∀ j ∈ Finset.Ico 1 k, (-((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R)) =
                  (-1 : R) * ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R) := fun _ _ => by ring
              rw [prod_congr rfl hneg1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
              congr 1
              . by_cases he : Even (k - 1)
                . rw [if_pos he, he.neg_one_pow]
                . rw [if_neg he, (Nat.not_even_iff_odd.1 he).neg_one_pow]
              . have hpu : ∀ (s : Finset ℕ) (f : ℕ -> ℤ),
                    ∏ j ∈ s, ((laurentT ^ f j : (LP ℤ)ˣ) : R) =
                    ((laurentT ^ (∑ j ∈ s, f j) : (LP ℤ)ˣ) : R) := fun s f => by
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert a s ha ih =>
                    rw [Finset.prod_insert ha, sum_insert ha, ih, <- val_mul, <- zpow_add]
                rw [hpu]
                congr 2
                have hsum_exp : ∑ j ∈ Finset.Ico 1 k, ((j : ℤ) - k) = -(k * (k - 1) / 2 : ℕ) := by
                  have hnat : ∀ m : ℕ, ∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - (m + 1 : ℕ)) = -(((m + 1) * m / 2 : ℕ) : ℤ) := by
                    intro m; induction m with
                    | zero => simp
                    | succ m ih =>
                      have hI : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
                        ext x; simp only [Finset.mem_Ico, mem_insert]; omega
                      rw [hI, sum_insert (by simp)]
                      have hshift : ∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - (m + 2 : ℕ)) =
                          (∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - (m + 1 : ℕ))) - (m : ℤ) := by
                        have hsub : ∀ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - (m + 2 : ℕ)) = ((j : ℤ) - (m + 1 : ℕ)) - 1 := fun _ _ => by
                          push_cast; ring
                        rw [sum_congr rfl hsub, sum_sub_distrib, Finset.sum_const, Nat.card_Ico]
                        simp
                      rw [hshift, ih]
                      have htri : (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
                        have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
                        rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
                      rw [htri]; push_cast; ring
                  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                  simpa using hnat m
                exact hsum_exp
            have hqpk : ∏ j ∈ Finset.Ico 1 k, (1 - q ^ (k - j)) = qP (k - 1) := by
              dsimp [qP]; refine Finset.prod_bij (fun j _ => k - j - 1) ?_ ?_ ?_ ?_
              . intro j hj; have := Finset.mem_Ico.1 hj; exact mem_range.2 (by omega)
              . intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Ico.1 hj₁; have := Finset.mem_Ico.1 hj₂; omega
              . intro i hi; have := mem_range.1 hi; exact ⟨k - i - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
              . intro j hj; have := Finset.mem_Ico.1 hj; congr 2; omega
            rw [hneg, hqpk]
          rw [hlo, hhi]
        have hsgn : (if Even k then (1 : R) else -1) * (-1 : R) * (if Even (k - 1) then (1 : R) else -1) = 1 := by
          have hev : Even (k - 1) ↔ ¬ Even k := by
            rcases Nat.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
            . constructor
              . rintro ⟨v, hv⟩; omega
              . intro h'; exact absurd ⟨u, hu⟩ h'
            . constructor
              . intro _ ⟨v, hv⟩; omega
              . intro _; exact ⟨u, by omega⟩
          by_cases hk_ev : Even k
          . rw [if_pos hk_ev, if_neg (fun h' => hev.1 h' hk_ev)]; ring
          . rw [if_neg hk_ev, if_pos (hev.2 hk_ev)]; ring
        have hqpow : q ^ (k * (k + 1) / 2) *
            ((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R) *
            ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LP ℤ)ˣ) : R) = 1 := by
          have hq_tri : q ^ (k * (k + 1) / 2) = ((laurentT ^ ((k * (k + 1) / 2 : ℕ) : ℤ) : (LP ℤ)ˣ) : R) := by
            rw [zpow_natCast]; simp [q]
          rw [hq_tri, <- val_mul, <- val_mul, <- zpow_add, <- zpow_add]
          have htri_id : k * (k + 1) / 2 = k + k * (k - 1) / 2 := by
            have : k * (k + 1) = k * (k - 1) + 2 * k := by
              obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
              rw [Nat.add_sub_cancel]; ring
            rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; omega
          have hexp : ((k * (k + 1) / 2 : ℕ) : ℤ) + -(k : ℤ) + -(k * (k - 1) / 2 : ℕ) = 0 := by omega
          rw [hexp, zpow_zero, val_one]
        have hqPk : qP (k - 1) * (1 - q ^ k) = qP k := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          simp [qP, prod_range_succ]
        have hqP_prod : qP_div (d - k) d * qP_div (d + k) (2 * d) * (1 - q ^ k) * qP_div k (d + k) * qP (k - 1) * qP (d - k) =
            qP d * qP (2 * d) := by
          calc qP_div (d - k) d * qP_div (d + k) (2 * d) * (1 - q ^ k) * qP_div k (d + k) * qP (k - 1) * qP (d - k)
              = (qP (d - k) * qP_div (d - k) d) * ((qP (k - 1) * (1 - q ^ k)) * qP_div k (d + k) * qP_div (d + k) (2 * d)) := by ring
            _ = qP d * (qP k * qP_div k (d + k) * qP_div (d + k) (2 * d)) := by
                  rw [<- hqP_split (d - k) d (by omega), hqPk]
            _ = qP d * (qP (d + k) * qP_div (d + k) (2 * d)) := by rw [<- hqP_split k (d + k) (by omega)]
            _ = qP d * qP (2 * d) := by rw [<- hqP_split (d + k) (2 * d) (by omega)]
        rw [herase]
        calc ((if Even k then (1 : R) else -1) * q ^ (k * (k + 1) / 2) * qP_div (d - k) d *
                qP_div (d + k) (2 * d) * (1 + q ^ k)) * (2 - Xk k) *
              ((∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R))) *
                ∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R))) -
              qP d * qP (2 * d)
            = (if Even k then (1 : R) else -1) * q ^ (k * (k + 1) / 2) * qP_div (d - k) d *
                qP_div (d + k) (2 * d) * ((1 + q ^ k) * (2 - Xk k)) *
                (∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R))) *
                (∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LP ℤ)ˣ) : R))) -
              qP d * qP (2 * d) := by ring
          _ = ((if Even k then (1 : R) else -1) * (-1) * (if Even (k - 1) then (1 : R) else -1)) *
                (q ^ (k * (k + 1) / 2) * ((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R) *
                  ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LP ℤ)ˣ) : R)) *
                (qP_div (d - k) d * qP_div (d + k) (2 * d) * (1 - q ^ k) *
                  ((1 - q ^ (2 * k)) * ∏ j ∈ (Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LP ℤ)ˣ) : R))) *
                  qP (k - 1) * qP (d - k)) - qP d * qP (2 * d) := by rw [hfac1, hfac3]; ring
          _ = 1 * 1 * (qP d * qP (2 * d)) - qP d * qP (2 * d) := by rw [hsgn, hqpow, hfac2, hqP_prod]
          _ = 0 := by ring
      . intro n _ hnk
        have hmem : k ∈ (Icc 1 d).erase n := Finset.mem_erase.2 ⟨Ne.symm hnk, mem_Icc.2 ⟨hk1, hkd⟩⟩
        rw [Finset.prod_eq_zero hmem hlin_kk, mul_zero]
      . intro hnot; exact absurd (mem_Icc.2 ⟨hk1, hkd⟩) hnot
  have hXk_inj : Set.InjOn Xk (range (d + 1)) := by
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let ψ : R →+* ℚ := laurentEvalHom u2
    have hψ : ∀ k : ℕ, ψ (Xk k) = (2 : ℚ) ^ k + ((2 : ℚ) ^ k)⁻¹ := fun k => by
      dsimp [Xk, ψ]
      rw [map_add]
      have h1 : ψ ((laurentT ^ (k : ℤ) : (LP ℤ)ˣ) : R) = (2 : ℚ) ^ k := by
        have := congrArg Units.val (map_zpow (Units.map ψ.toMonoidHom) laurentT (k : ℤ))
        rw [laurentEvalHom_laurentT] at this
        simpa [u2, zpow_natCast] using this
      have h2 : ψ ((laurentT ^ (-(k : ℤ)) : (LP ℤ)ˣ) : R) = ((2 : ℚ) ^ k)⁻¹ := by
        have := congrArg Units.val (map_zpow (Units.map ψ.toMonoidHom) laurentT (-(k : ℤ)))
        rw [laurentEvalHom_laurentT] at this
        simpa [u2, zpow_neg, zpow_natCast] using this
      rw [h1, h2]
    have hstrict : StrictMono (fun k : ℕ => (2 : ℚ) ^ k + ((2 : ℚ) ^ k)⁻¹) := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      have hp : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
      have hpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      have h1 : (2 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ k := by rw [pow_succ']
      have h2 : ((2 : ℚ) ^ (k + 1))⁻¹ = ((2 : ℚ) ^ k)⁻¹ / 2 := by rw [h1, mul_inv, div_eq_mul_inv, mul_comm]
      rw [h2, h1]
      have hinv_le : ((2 : ℚ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
      have hinv_pos : (0 : ℚ) < ((2 : ℚ) ^ k)⁻¹ := inv_pos.2 hpos
      linarith
    intro a _ b _ hab
    exact hstrict.injective (by rw [<- hψ a, <- hψ b, hab])
  have hG_zero : G = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' G ((range (d + 1)).image Xk) ?_ ?_
    . intro x hx; rcases mem_image.1 hx with ⟨k, hk, rfl⟩; exact hG_eval k hk
    . rw [Finset.card_image_of_injOn hXk_inj, Finset.card_range]; omega
  let P := Polynomial ℤ
  let q' : P := Polynomial.X
  let qP' : ℕ -> P := fun m => ∏ j ∈ range m, (1 - q' ^ (j + 1))
  let qP_div' : ℕ -> ℕ -> P := fun a b => ∏ j ∈ Finset.Ico a b, (1 - q' ^ (j + 1))
  let linF' : ℕ -> Polynomial P := fun j =>
    Polynomial.C (1 + q' ^ (2 * j)) - Polynomial.C (q' ^ j) * Polynomial.X
  let G' : Polynomial P :=
    Polynomial.C (qP_div' d (2 * d)) * (∏ j ∈ Icc 1 d, linF' j) +
    ∑ n ∈ Icc 1 d,
      Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
        qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
      (Polynomial.C (2 : P) - Polynomial.X) *
      (∏ j ∈ (Icc 1 d).erase n, linF' j) -
    Polynomial.C (qP' d * qP' (2 * d))
  have hmapG' : Polynomial.map (Polynomial.toLaurent : P →+* R) G' = G := by
    let φ : Polynomial P →+* Polynomial R := Polynomial.mapRingHom (Polynomial.toLaurent : P →+* R)
    change φ G' = G
    have hq' : (Polynomial.toLaurent : P →+* R) q' = q := Polynomial.toLaurent_X
    have hqP_m : ∀ m, Polynomial.toLaurent (qP' m) = qP m := fun m => by
      dsimp [qP', qP]; simp [map_prod, map_sub, map_one, map_pow, hq']
    have hqPd_m : ∀ a b, Polynomial.toLaurent (qP_div' a b) = qP_div a b := fun a b => by
      dsimp [qP_div', qP_div]; simp [map_prod, map_sub, map_one, map_pow, hq']
    have hlin_m : ∀ j, φ (linF' j) = linF j := fun j => by
      dsimp [φ, linF', linF]; simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hq']
    have hφC : ∀ c : P, φ (Polynomial.C c) = Polynomial.C (Polynomial.toLaurent c) := fun _ => Polynomial.map_C _
    have hφX : φ Polynomial.X = Polynomial.X := Polynomial.map_X _
    have h1 : φ (Polynomial.C (qP_div' d (2 * d)) * (∏ j ∈ Icc 1 d, linF' j)) =
        Polynomial.C (qP_div d (2 * d)) * (∏ j ∈ Icc 1 d, linF j) := by
      rw [map_mul, hφC, hqPd_m]; congr 1
      rw [map_prod]; exact prod_congr rfl fun j _ => hlin_m j
    have h2 : φ (∑ n ∈ Icc 1 d,
          Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
            qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
          (Polynomial.C (2 : P) - Polynomial.X) *
          (∏ j ∈ (Icc 1 d).erase n, linF' j)) =
        ∑ n ∈ Icc 1 d,
          Polynomial.C ((if Even n then (1 : R) else -1) * q ^ (n * (n + 1) / 2) *
            qP_div (d - n) d * qP_div (d + n) (2 * d) * (1 + q ^ n)) *
          (Polynomial.C (2 : R) - Polynomial.X) *
          (∏ j ∈ (Icc 1 d).erase n, linF j) := by
      rw [map_sum]; refine sum_congr rfl fun n _ => ?_
      rw [map_mul, map_mul, map_sub, hφC, hφC, hφX, map_ofNat]
      congr 1
      . congr 1; congr 1
        simp only [map_mul, map_add, map_one, map_pow, hq', hqPd_m]
        split_ifs
        . simp
        . simp; ring
      . rw [map_prod]; exact prod_congr rfl fun j _ => hlin_m j
    have h3 : φ (Polynomial.C (qP' d * qP' (2 * d))) = Polynomial.C (qP d * qP (2 * d)) := by
      rw [hφC, map_mul, hqP_m, hqP_m]
    dsimp only [G', G]
    rw [map_sub, map_add, h1, h2, h3]
  show G' = 0
  exact Polynomial.map_injective Polynomial.toLaurent Polynomial.toLaurent_injective (by rw [hmapG', Polynomial.map_zero, hG_zero])
theorem qpochPSFinInv_mul_inv_pf (z : Kˣ) (d : ℕ) :
    qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d =
      qpochPSFinInv 1 d * qpochPSFinInv 1 d +
      ∑ n ∈ Icc 1 d,
        (if Even n then (1 : PS K) else -1) * X ^ (n * (n + 1) / 2) *
          qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (d + n) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by
  let P := Polynomial ℤ
  let q' : P := Polynomial.X
  let qP' : ℕ -> P := fun m => ∏ j ∈ range m, (1 - q' ^ (j + 1))
  let qP_div' : ℕ -> ℕ -> P := fun a b => ∏ j ∈ Finset.Ico a b, (1 - q' ^ (j + 1))
  let linF' : ℕ -> Polynomial P := fun j =>
    Polynomial.C (1 + q' ^ (2 * j)) - Polynomial.C (q' ^ j) * Polynomial.X
  let G' : Polynomial P :=
    Polynomial.C (qP_div' d (2 * d)) * (∏ j ∈ Icc 1 d, linF' j) +
    ∑ n ∈ Icc 1 d,
      Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
        qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
      (Polynomial.C (2 : P) - Polynomial.X) *
      (∏ j ∈ (Icc 1 d).erase n, linF' j) -
    Polynomial.C (qP' d * qP' (2 * d))
  have hG'_zero : G' = 0 := pfPolyG'_eq_zero d
  let evQ : P →+* PS K := Polynomial.eval₂RingHom (Int.castRingHom (PS K)) X
  let zsum : PS K := PowerSeries.C ((z : K) + ((z⁻¹ : Kˣ) : K))
  have hev0 : Polynomial.eval₂ evQ zsum G' = 0 := by rw [hG'_zero, Polynomial.eval₂_zero]
  have hevQ_X : evQ q' = X := Polynomial.eval₂_X _ _
  have hev_qP : ∀ m, evQ (qP' m) = qpochPSFin (1 : K) m := fun m => by
    dsimp [qP', qpochPSFin]; simp [map_prod, map_sub, map_one, map_pow, hevQ_X]
  have hev_lin : ∀ j, Polynomial.eval₂ evQ zsum (linF' j) =
      (1 - PowerSeries.C (z : K) * X ^ j) * (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * X ^ j) := fun j => by
    dsimp [linF', zsum]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [map_add, map_one, map_pow, hevQ_X]
    have hmulz : PowerSeries.C (z : K) * PowerSeries.C ((z⁻¹ : Kˣ) : K) = 1 := by
      rw [<- map_mul, Units.mul_inv, map_one]
    have h2j : (X : PS K) ^ (2 * j) = X ^ j * X ^ j := by
      rw [two_mul, pow_add]
    rw [h2j]
    calc 1 + X ^ j * X ^ j - X ^ j * (PowerSeries.C (z : K) + PowerSeries.C ((z⁻¹ : Kˣ) : K))
        = 1 + (PowerSeries.C (z : K) * PowerSeries.C ((z⁻¹ : Kˣ) : K)) * (X ^ j * X ^ j) -
            X ^ j * (PowerSeries.C (z : K) + PowerSeries.C ((z⁻¹ : Kˣ) : K)) := by
              rw [hmulz, one_mul]
      _ = _ := by ring
  have hprod_lin : ∏ j ∈ Icc 1 d, Polynomial.eval₂ evQ zsum (linF' j) =
      qpochPSFin (z : K) d * qpochPSFin ((z⁻¹ : Kˣ) : K) d := by
    rw [prod_congr rfl fun j _ => hev_lin j, Finset.prod_mul_distrib]
    have hre : ∀ c : K, ∏ j ∈ Icc 1 d, (1 - PowerSeries.C c * X ^ j) = qpochPSFin c d := fun c => by
      dsimp [qpochPSFin]; refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      . intro j hj; have := mem_Icc.1 hj; exact mem_range.2 (by omega)
      . intro j₁ hj₁ j₂ hj₂ h; have := mem_Icc.1 hj₁; have := mem_Icc.1 hj₂; omega
      . intro i hi; have := mem_range.1 hi; exact ⟨i + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      . intro j hj; have := mem_Icc.1 hj; rw [show j - 1 + 1 = j by omega]
    rw [hre, hre]
  have hev_qPd : ∀ a b, a ≤ b -> qpochPSFin (1 : K) a * evQ (qP_div' a b) = qpochPSFin (1 : K) b := fun a b hab => by
    rw [<- hev_qP a, <- hev_qP b, <- map_mul]; congr 1
    dsimp [qP', qP_div']
    rw [<- Finset.prod_union (Finset.disjoint_left.2 fun x h1 h2 => by
      have := mem_range.1 h1; have := (Finset.mem_Ico.1 h2).1; omega)]
    congr 1; ext x; simp only [mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  let M_inv : PS K :=
    qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
      qpochPSFinInv 1 d * qpochPSFinInv 1 (2 * d)
  let evH : Polynomial P →+* PS K := Polynomial.eval₂RingHom evQ zsum
  have hmul0 : M_inv * evH G' = 0 := by change M_inv * Polynomial.eval₂ evQ zsum G' = 0; rw [hev0, mul_zero]
  have hdiv_simp : ∀ a b, a ≤ b -> qpochPSFinInv (1 : K) b * evQ (qP_div' a b) = qpochPSFinInv 1 a := fun a b hab => by
    calc qpochPSFinInv (1 : K) b * evQ (qP_div' a b)
        = (qpochPSFin (1 : K) a * qpochPSFinInv 1 a) * (qpochPSFinInv 1 b * evQ (qP_div' a b)) := by
            rw [qpochPSFin_mul_inv, one_mul]
      _ = qpochPSFinInv 1 a * (qpochPSFin 1 a * evQ (qP_div' a b)) * qpochPSFinInv 1 b := by ring
      _ = qpochPSFinInv 1 a * (qpochPSFin 1 b * qpochPSFinInv 1 b) := by rw [hev_qPd a b hab]; ring
      _ = qpochPSFinInv 1 a := by rw [qpochPSFin_mul_inv, mul_one]
  have hevC : ∀ c : P, evH (Polynomial.C c) = evQ c := fun _ => Polynomial.eval₂_C _ _
  have hevX : evH Polynomial.X = zsum := Polynomial.eval₂_X _ _
  dsimp only [G'] at hmul0
  rw [map_sub, map_add, map_mul, hevC, map_sum, hevC, map_mul, hev_qP, hev_qP] at hmul0
  have hprod_evH : evH (∏ j ∈ Icc 1 d, linF' j) = qpochPSFin (z : K) d * qpochPSFin ((z⁻¹ : Kˣ) : K) d := by
    rw [map_prod]; exact hprod_lin
  rw [hprod_evH] at hmul0
  have hsum_evH : ∑ n ∈ Icc 1 d,
      evH (Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
          qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
        (Polynomial.C (2 : P) - Polynomial.X) *
        ∏ j ∈ (Icc 1 d).erase n, linF' j) =
      ∑ n ∈ Icc 1 d,
        evQ ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) * qP_div' (d - n) d *
            qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
          (evQ 2 - zsum) * ∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j) := by
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, map_mul, map_sub, hevC, hevC, hevX, map_prod]; rfl
  rw [hsum_evH] at hmul0
  have hT_last : M_inv * (qpochPSFin (1 : K) d * qpochPSFin (1 : K) (2 * d)) =
      qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d := by
    dsimp only [M_inv]
    calc qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * qpochPSFinInv 1 d * qpochPSFinInv 1 (2 * d) *
          (qpochPSFin 1 d * qpochPSFin 1 (2 * d))
        = qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
            (qpochPSFin 1 d * qpochPSFinInv 1 d) * (qpochPSFin 1 (2 * d) * qpochPSFinInv 1 (2 * d)) := by ring
      _ = _ := by rw [qpochPSFin_mul_inv, qpochPSFin_mul_inv, mul_one, mul_one]
  have hT_first : M_inv * (evQ (qP_div' d (2 * d)) * (qpochPSFin (z : K) d * qpochPSFin ((z⁻¹ : Kˣ) : K) d)) =
      qpochPSFinInv 1 d * qpochPSFinInv 1 d := by
    dsimp only [M_inv]
    calc qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * qpochPSFinInv 1 d * qpochPSFinInv 1 (2 * d) *
          (evQ (qP_div' d (2 * d)) * (qpochPSFin (z : K) d * qpochPSFin ((z⁻¹ : Kˣ) : K) d))
        = (qpochPSFin (z : K) d * qpochPSFinInv (z : K) d) *
          (qpochPSFin ((z⁻¹ : Kˣ) : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d) *
          qpochPSFinInv 1 d * (qpochPSFinInv 1 (2 * d) * evQ (qP_div' d (2 * d))) := by ring
      _ = qpochPSFinInv 1 d * qpochPSFinInv 1 d := by
            rw [qpochPSFin_mul_inv, qpochPSFin_mul_inv, hdiv_simp d (2 * d) (by omega), one_mul, one_mul]
  have hT_sum : M_inv * ∑ n ∈ Icc 1 d,
      evQ ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) * qP_div' (d - n) d *
          qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
        (evQ 2 - zsum) * ∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j) =
      ∑ n ∈ Icc 1 d,
        (if Even n then (1 : PS K) else -1) * X ^ (n * (n + 1) / 2) *
          qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (d + n) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_Icc.1 hn
    have hprod_er : (∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j)) *
        Polynomial.eval₂ evQ zsum (linF' n) = qpochPSFin (z : K) d * qpochPSFin ((z⁻¹ : Kˣ) : K) d := by
      rw [mul_comm, Finset.mul_prod_erase (Icc 1 d) (fun j => Polynomial.eval₂ evQ zsum (linF' j)) hn, hprod_lin]
    have hinv_er : qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
        (∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j)) =
        invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n := by
      have h1 := one_sub_mul_invOneSubPS (z : K) hn'.1
      have h2 := one_sub_mul_invOneSubPS ((z⁻¹ : Kˣ) : K) hn'.1
      calc qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
            (∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j))
          = qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
            (∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j)) *
            ((1 - PowerSeries.C (z : K) * X ^ n) * invOneSubPS (z : K) n) *
            ((1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * X ^ n) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by
              rw [h1, h2, mul_one, mul_one]
        _ = qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
            ((∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j)) *
              Polynomial.eval₂ evQ zsum (linF' n)) *
            (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by rw [hev_lin n]; ring
        _ = (qpochPSFin (z : K) d * qpochPSFinInv (z : K) d) *
            (qpochPSFin ((z⁻¹ : Kˣ) : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d) *
            (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by rw [hprod_er]; ring
        _ = _ := by rw [qpochPSFin_mul_inv, qpochPSFin_mul_inv, one_mul, one_mul]
    have hcomb : (1 + X ^ n) * (evQ 2 - zsum) *
        (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n) =
        (1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
          (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n := by
      have h2 : evQ (2 : P) = 2 := map_ofNat evQ 2
      have hnum : (1 + X ^ n) * (2 - zsum) =
          (1 - PowerSeries.C (z : K)) * (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * X ^ n) +
          (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * (1 - PowerSeries.C (z : K) * X ^ n) := by
        dsimp [zsum]; rw [map_add]
        have hzz : PowerSeries.C (z : K) * PowerSeries.C ((z⁻¹ : Kˣ) : K) = 1 := by
          rw [<- map_mul, Units.mul_inv, map_one]
        calc (1 + X ^ n) * (2 - (PowerSeries.C (z : K) + PowerSeries.C ((z⁻¹ : Kˣ) : K)))
            = (1 + X ^ n) * (2 - PowerSeries.C (z : K) - PowerSeries.C ((z⁻¹ : Kˣ) : K)) +
              2 * X ^ n * (PowerSeries.C (z : K) * PowerSeries.C ((z⁻¹ : Kˣ) : K) - 1) := by
                rw [hzz, sub_self, mul_zero, add_zero]; ring
          _ = _ := by ring
      rw [h2, hnum, add_mul]
      have h1 := one_sub_mul_invOneSubPS (z : K) hn'.1
      have h2' := one_sub_mul_invOneSubPS ((z⁻¹ : Kˣ) : K) hn'.1
      calc (1 - PowerSeries.C (z : K)) * (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * X ^ n) *
              (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n) +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * (1 - PowerSeries.C (z : K) * X ^ n) *
              (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n)
          = (1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n *
              ((1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * X ^ n) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n *
              ((1 - PowerSeries.C (z : K) * X ^ n) * invOneSubPS (z : K) n) := by ring
        _ = _ := by rw [h1, h2', mul_one, mul_one]
    have hsgn_ev : evQ (if Even n then (1 : P) else -1) = if Even n then (1 : PS K) else -1 := by
      split_ifs <;> simp
    simp only [map_mul, map_add, map_one, map_pow, hevQ_X, hsgn_ev]
    calc M_inv *
          (((if Even n then (1 : PS K) else -1) * X ^ (n * (n + 1) / 2) *
              evQ (qP_div' (d - n) d) * evQ (qP_div' (d + n) (2 * d)) * (1 + X ^ n)) *
            (evQ 2 - zsum) * ∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j))
        = (if Even n then (1 : PS K) else -1) * X ^ (n * (n + 1) / 2) *
          (qpochPSFinInv 1 d * evQ (qP_div' (d - n) d)) *
          (qpochPSFinInv 1 (2 * d) * evQ (qP_div' (d + n) (2 * d))) *
          ((1 + X ^ n) * (evQ 2 - zsum) *
            (qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
              ∏ j ∈ (Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j))) := by
            dsimp only [M_inv]; ring
      _ = _ := by
            rw [hdiv_simp (d - n) d (by omega), hdiv_simp (d + n) (2 * d) (by omega), hinv_er, hcomb]
  rw [mul_sub, mul_add, hT_first, hT_sum, hT_last] at hmul0
  exact (sub_eq_zero.1 hmul0).symm
theorem eulerProd_mul_rankGF (z : Kˣ) :
    eulerProd (K := K) * rankGF z =
      1 + PowerSeries.mk fun m =>
        ∑ n ∈ Icc 1 m,
          (if Even n then (1 : K) else -1) *
            PowerSeries.coeff m (X ^ (n * (3 * n + 1) / 2) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n)) := by
  ext m
  rw [rankGF_eq_durfeeSum]
  let N := m + 1
  have hL : PowerSeries.coeff m (eulerProd (K := K) * PowerSeries.mk fun r =>
        ∑ d ∈ range (r + 1), PowerSeries.coeff r (qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * X ^ (d * d))) =
      PowerSeries.coeff m (eulerProd (K := K) *
        ∑ d ∈ range N, qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * X ^ (d * d)) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine sum_congr rfl fun j hj => ?_
    congr 1; rw [coeff_mk, map_sum]
    have hjle : m - j < N := by omega
    refine sum_subset (Finset.range_mono (by omega)) fun d _ hnot => ?_
    have hgt : m - j < d := by rw [mem_range] at hnot; omega
    rw [mul_comm _ (X ^ (d * d)), PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith)]
  rw [hL]
  have hpf_sum : ∑ d ∈ range N, qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * X ^ (d * d) =
      (∑ d ∈ range N, qpochPSFinInv 1 d * qpochPSFinInv 1 d * X ^ (d * d)) +
      ∑ n ∈ Icc 1 m,
        (if Even n then (1 : PS K) else -1) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
          X ^ (n * (3 * n + 1) / 2) *
          (∑ k ∈ range (N - n), qpochPSFinInv 1 k * qpochPSFinInv 1 (2 * n + k) * X ^ (k * (k + 2 * n))) := by
    have h1 : ∀ d ∈ range N,
        qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * X ^ (d * d) =
        qpochPSFinInv 1 d * qpochPSFinInv 1 d * X ^ (d * d) +
        ∑ n ∈ Icc 1 m, if n ≤ d then
          (if Even n then (1 : PS K) else -1) * X ^ (n * (n + 1) / 2) *
            qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (d + n) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
            X ^ (d * d) else 0 := fun d hd => by
      have hdm : d ≤ m := by have := mem_range.1 hd; omega
      rw [qpochPSFinInv_mul_inv_pf z d, add_mul, sum_mul]
      congr 1; symm
      rw [<- Finset.sum_filter]
      have hf : (Icc 1 m).filter (· ≤ d) = Icc 1 d := by
        ext x; simp only [mem_filter, mem_Icc]; omega
      rw [hf]
    rw [sum_congr rfl h1, sum_add_distrib, sum_comm]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have hn' := mem_Icc.1 hn
    rw [<- Finset.sum_filter, mul_sum]
    refine sum_bij (fun d _ => d - n) ?_ ?_ ?_ ?_
    . intro d hd; simp only [mem_filter, mem_range] at hd; exact mem_range.2 (by omega)
    . intro d₁ hd₁ d₂ hd₂ h; simp only [mem_filter] at hd₁ hd₂; omega
    . intro k hk; simp only [mem_range] at hk
      exact ⟨k + n, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩, by omega⟩
    . intro d hd; simp only [mem_filter] at hd
      have hdn : n ≤ d := hd.2
      have hadd : d + n = 2 * n + (d - n) := by omega
      have hexp : n * (n + 1) / 2 + d * d = n * (3 * n + 1) / 2 + (d - n) * ((d - n) + 2 * n) := by
        have h1 : n * (3 * n + 1) = n * (n + 1) + 2 * (n * n) := by ring
        have h2 : n * (3 * n + 1) / 2 = n * (n + 1) / 2 + n * n := by
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
        have h3 : (d - n) + 2 * n = d + n := by omega
        have h4 : (d - n) * ((d - n) + 2 * n) + n * n = d * d := by
          rw [h3]; zify [hdn]; ring
        omega
      rw [hadd]
      calc (if Even n then (1 : PS K) else -1) * X ^ (n * (n + 1) / 2) *
              qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (2 * n + (d - n)) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
              X ^ (d * d)
          = (if Even n then (1 : PS K) else -1) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
              (X ^ (n * (n + 1) / 2) * X ^ (d * d)) *
              (qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (2 * n + (d - n))) := by ring
        _ = _ := by rw [<- pow_add, hexp, pow_add]; ring
  rw [hpf_sum, mul_add, map_add]
  have hsd_eval : ∀ (t : ℕ) (r : ℕ) (M : ℕ), r < M ->
      PowerSeries.coeff r (eulerProd (K := K) *
        ∑ k ∈ range M, qpochPSFinInv 1 k * qpochPSFinInv 1 (t + k) * X ^ (k * (k + t))) =
      PowerSeries.coeff r (1 : PS K) := fun t r M hM => by
    have hsd : eulerProd (K := K) * (qpochPSFinInv 1 t * shiftedDurfeeV t) = 1 := by
      calc eulerProd (K := K) * (qpochPSFinInv 1 t * shiftedDurfeeV t)
          = qpochPSFinInv 1 t * (eulerProd (K := K) * shiftedDurfeeV t) := by ring
        _ = qpochPSFinInv 1 t * qpochPSFin 1 t := by rw [shifted_durfee t]
        _ = 1 := by rw [mul_comm, qpochPSFin_mul_inv]
    rw [<- hsd, ps_coeff_mul, ps_coeff_mul]
    refine sum_congr rfl fun j hj => ?_
    congr 1
    have hjr : r - j < M := by omega
    have hV : qpochPSFinInv (1 : K) t * shiftedDurfeeV t =
        PowerSeries.mk fun s =>
          ∑ k ∈ range (s + 1),
            PowerSeries.coeff s (qpochPSFinInv 1 k * qpochPSFinInv 1 (t + k) * X ^ (k * (k + t))) := by
      ext s; rw [coeff_mk]
      have h1 : PowerSeries.coeff s (qpochPSFinInv (1 : K) t * shiftedDurfeeV t) =
          PowerSeries.coeff s (qpochPSFinInv (1 : K) t *
            ∑ k ∈ range (s + 1), qpochPSFinInv 1 k * qpochPSFin 1 t * qpochPSFinInv 1 (t + k) *
              X ^ (k * (k + t))) := by
        rw [ps_coeff_mul, ps_coeff_mul]
        refine sum_congr rfl fun i hi => ?_
        congr 1; exact shiftedDurfeeV_coeff_eq t (s - i) (s + 1) (by omega)
      rw [h1, mul_sum, map_sum]
      refine sum_congr rfl fun k _ => ?_
      congr 1
      calc qpochPSFinInv (1 : K) t * (qpochPSFinInv 1 k * qpochPSFin 1 t * qpochPSFinInv 1 (t + k) * X ^ (k * (k + t)))
          = (qpochPSFin 1 t * qpochPSFinInv 1 t) * (qpochPSFinInv 1 k * qpochPSFinInv 1 (t + k) * X ^ (k * (k + t))) := by ring
        _ = _ := by rw [qpochPSFin_mul_inv, one_mul]
    rw [hV, coeff_mk, map_sum]
    symm
    refine sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
    have hgt : r - j < k := by rw [mem_range] at hnot; omega
    rw [mul_comm _ (X ^ (k * (k + t))), PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith)]
  have h0 : PowerSeries.coeff m (eulerProd (K := K) *
        ∑ d ∈ range N, qpochPSFinInv 1 d * qpochPSFinInv 1 d * X ^ (d * d)) =
      PowerSeries.coeff m (1 : PS K) := by
    have := hsd_eval 0 m N (by omega)
    simpa [Nat.zero_add, add_zero] using this
  rw [h0, mul_sum, map_sum, map_add, coeff_mk]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_Icc.1 hn
  have hassoc : eulerProd (K := K) *
      ((if Even n then (1 : PS K) else -1) *
        ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
          (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
        X ^ (n * (3 * n + 1) / 2) *
        ∑ k ∈ range (N - n), qpochPSFinInv 1 k * qpochPSFinInv 1 (2 * n + k) * X ^ (k * (k + 2 * n))) =
      ((if Even n then (1 : PS K) else -1) *
        (X ^ (n * (3 * n + 1) / 2) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) *
      (eulerProd (K := K) *
        ∑ k ∈ range (N - n), qpochPSFinInv 1 k * qpochPSFinInv 1 (2 * n + k) * X ^ (k * (k + 2 * n))) := by ring
  rw [hassoc, ps_coeff_mul]
  have hsimp : ∑ j ∈ range (m + 1),
      PowerSeries.coeff j ((if Even n then (1 : PS K) else -1) *
        (X ^ (n * (3 * n + 1) / 2) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) *
      PowerSeries.coeff (m - j) (eulerProd (K := K) *
        ∑ k ∈ range (N - n), qpochPSFinInv 1 k * qpochPSFinInv 1 (2 * n + k) * X ^ (k * (k + 2 * n))) =
      ∑ j ∈ range (m + 1),
        PowerSeries.coeff j ((if Even n then (1 : PS K) else -1) *
          (X ^ (n * (3 * n + 1) / 2) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) *
        PowerSeries.coeff (m - j) (1 : PS K) := by
    refine sum_congr rfl fun j hj => ?_
    by_cases hlt : j < n * (3 * n + 1) / 2
    . have h0' : PowerSeries.coeff j ((if Even n then (1 : PS K) else -1) *
          (X ^ (n * (3 * n + 1) / 2) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) = 0 := by
        split_ifs
        . rw [one_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
        . rw [neg_one_mul, map_neg, PowerSeries.coeff_X_pow_mul', if_neg (by omega), neg_zero]
      rw [h0', zero_mul, zero_mul]
    . have hge : n * (3 * n + 1) / 2 ≥ n := by
        have : 2 * n ≤ n * (3 * n + 1) := by nlinarith
        omega
      congr 1; exact hsd_eval (2 * n) (m - j) (N - n) (by omega)
  rw [hsimp, <- ps_coeff_mul, mul_one]
  split_ifs <;> simp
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
end Dissect5

noncomputable abbrev phi5 : Polynomial ℚ :=
  Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
abbrev Q5 : Type := AdjoinRoot phi5
noncomputable def zetaVal : Q5 := AdjoinRoot.root phi5
private lemma phi5_tail_degree_lt :
    (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).degree < (4 : ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  . refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    . refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      . rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.2 (by decide)
      . rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.2 (by decide)
    . rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.2 (by decide)
  . rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.2 (by decide)
lemma phi5_natDegree : phi5.natDegree = 4 := by
  have heq : phi5 = Polynomial.X ^ 4 + (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
    unfold phi5; ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_degree_lt]
  . exact Polynomial.natDegree_X_pow 4
  . rw [Polynomial.degree_X_pow]; exact phi5_tail_degree_lt
lemma zetaVal_sum : 1 + zetaVal + zetaVal ^ 2 + zetaVal ^ 3 + zetaVal ^ 4 = 0 := by
  have h := AdjoinRoot.eval₂_root phi5
  unfold phi5 at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at h
  change AdjoinRoot.root phi5 ^ 4 + AdjoinRoot.root phi5 ^ 3 + AdjoinRoot.root phi5 ^ 2 + AdjoinRoot.root phi5 + 1 = 0 at h
  unfold zetaVal
  linear_combination h
lemma zetaVal_pow5 : zetaVal ^ 5 = 1 := by
  linear_combination (zetaVal - 1) * zetaVal_sum
noncomputable def zeta : Q5ˣ where
  val := zetaVal
  inv := zetaVal ^ 4
  val_inv := by rw [<- pow_succ', zetaVal_pow5]
  inv_val := by rw [<- pow_succ, zetaVal_pow5]
lemma zeta_val : (zeta : Q5) = zetaVal := rfl
lemma zeta_inv_val : ((zeta⁻¹ : Q5ˣ) : Q5) = zetaVal ^ 4 := rfl
lemma zeta_pow5 : zeta ^ 5 = 1 := Units.ext (by simp [zeta_val, zetaVal_pow5])
lemma Q5_basis_indep (a b c d : ℚ)
    (h : algebraMap ℚ Q5 a + algebraMap ℚ Q5 b * zetaVal +
         algebraMap ℚ Q5 c * zetaVal ^ 2 + algebraMap ℚ Q5 d * zetaVal ^ 3 = 0) :
    a = 0 /\ b = 0 /\ c = 0 /\ d = 0 := by
  let p : Polynomial ℚ :=
    Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3
  have hmk : AdjoinRoot.mk phi5 p = 0 := by
    simp only [p, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact h
  have hdvd : phi5 ∣ p := AdjoinRoot.mk_eq_zero.1 hmk
  have hp0 : p = 0 := by
    by_contra hne
    have hdeg_le : p.natDegree ≤ 3 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      . refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        . refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          . simp
          . exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        . exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      . exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hdeg_ge : 4 ≤ p.natDegree := by
      rw [<- phi5_natDegree]
      exact Polynomial.natDegree_le_of_dvd hdvd hne
    omega
  have hc0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) hp0
  have hc1 := congrArg (fun q : Polynomial ℚ => q.coeff 1) hp0
  have hc2 := congrArg (fun q : Polynomial ℚ => q.coeff 2) hp0
  have hc3 := congrArg (fun q : Polynomial ℚ => q.coeff 3) hp0
  simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_zero] at hc0 hc1 hc2 hc3
  norm_num at hc0 hc1 hc2 hc3
  exact ⟨hc0, hc1, hc2, hc3⟩
noncomputable def zToQ5 : PS ℤ →+* PS Q5 :=
  PowerSeries.map (Int.castRingHom Q5)
lemma zToQ5_coeff (f : PS ℤ) (n : ℕ) :
    PowerSeries.coeff n (zToQ5 f) = ((PowerSeries.coeff n f : ℤ) : Q5) := by
  rw [zToQ5, coeff_map]; rfl
lemma zToQ5_eulerProd : zToQ5 (eulerProd (K := ℤ)) = eulerProd (K := Q5) :=
  map_eulerProd (Int.castRingHom Q5)
lemma Q5_psZ_basis_indep (f0 f1 f2 f3 : PS ℤ)
    (h : zToQ5 f0 + PowerSeries.C zetaVal * zToQ5 f1 +
         PowerSeries.C (zetaVal ^ 2) * zToQ5 f2 + PowerSeries.C (zetaVal ^ 3) * zToQ5 f3 = 0) :
    f0 = 0 /\ f1 = 0 /\ f2 = 0 /\ f3 = 0 := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n f0 = 0 /\ PowerSeries.coeff n f1 = 0 /\
      PowerSeries.coeff n f2 = 0 /\ PowerSeries.coeff n f3 = 0 := fun n => by
    have hn := congrArg (PowerSeries.coeff n) h
    simp only [map_add, map_zero, coeff_C_mul, zToQ5_coeff] at hn
    have hq : algebraMap ℚ Q5 ((PowerSeries.coeff n f0 : ℤ) : ℚ) +
        algebraMap ℚ Q5 ((PowerSeries.coeff n f1 : ℤ) : ℚ) * zetaVal +
        algebraMap ℚ Q5 ((PowerSeries.coeff n f2 : ℤ) : ℚ) * zetaVal ^ 2 +
        algebraMap ℚ Q5 ((PowerSeries.coeff n f3 : ℤ) : ℚ) * zetaVal ^ 3 = 0 := by
      have hint : ∀ k : ℤ, algebraMap ℚ Q5 (k : ℚ) = (k : Q5) := fun k => by simp
      rw [hint, hint, hint, hint]
      linear_combination hn
    obtain ⟨h0, h1, h2, h3⟩ := Q5_basis_indep _ _ _ _ hq
    exact ⟨Int.cast_eq_zero.1 h0, Int.cast_eq_zero.1 h1, Int.cast_eq_zero.1 h2, Int.cast_eq_zero.1 h3⟩
  exact ⟨PowerSeries.ext fun n => (hcoeff n).1, PowerSeries.ext fun n => (hcoeff n).2.1,
    PowerSeries.ext fun n => (hcoeff n).2.2.1, PowerSeries.ext fun n => (hcoeff n).2.2.2⟩
lemma Q5_psZ_anti_indep (f g : PS ℤ)
    (h : PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 f +
         PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 g = 0) :
    f = 0 /\ g = 0 := by
  have h1 : zetaVal - zetaVal ^ 4 = 1 + 2 * zetaVal + zetaVal ^ 2 + zetaVal ^ 3 := by
    linear_combination -zetaVal_sum
  have h4 : zToQ5 f + PowerSeries.C zetaVal * zToQ5 (2 * f) +
      PowerSeries.C (zetaVal ^ 2) * zToQ5 (f + g) + PowerSeries.C (zetaVal ^ 3) * zToQ5 (f - g) = 0 := by
    rw [h1] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, map_one] at h ⊢
    linear_combination h
  obtain ⟨hf, _, hfg, _⟩ := Q5_psZ_basis_indep f (2 * f) (f + g) (f - g) h4
  refine ⟨hf, ?_⟩
  rw [hf, zero_add] at hfg; exact hfg
lemma psZ_nsmul_cancel {c : ℤ} (hc : c ≠ 0) {f g : PS ℤ}
    (h : PowerSeries.C c * f = PowerSeries.C c * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [coeff_C_mul] at hn
  exact mul_left_cancel₀ hc hn

noncomputable def R1Z : PS ℤ := PowerSeries.mk fun n => NT 1 5 n - NT 4 5 n
noncomputable def R2Z : PS ℤ := PowerSeries.mk fun n => NT 2 5 n - NT 3 5 n
noncomputable def ER1Z : PS ℤ := eulerProd (K := ℤ) * R1Z
noncomputable def ER2Z : PS ℤ := eulerProd (K := ℤ) * R2Z
def chi1 (k : ℕ) : ℤ := if k % 5 = 1 then 1 else if k % 5 = 4 then -1 else 0
def chi2 (k : ℕ) : ℤ := if k % 5 = 2 then 1 else if k % 5 = 3 then -1 else 0
private lemma chi1_mod5 (k : ℕ) : chi1 k = chi1 (k % 5) := by
  simp only [chi1, Nat.mod_mod]
private lemma chi2_mod5 (k : ℕ) : chi2 k = chi2 (k % 5) := by
  simp only [chi2, Nat.mod_mod]
private lemma zeta_sub_inv_pow (k : ℕ) :
    (zeta : Q5) ^ k - ((zeta⁻¹ : Q5ˣ) : Q5) ^ k =
      (chi1 k : Q5) * (zetaVal - zetaVal ^ 4) + (chi2 k : Q5) * (zetaVal ^ 2 - zetaVal ^ 3) := by
  have hpow : (zeta : Q5) ^ k = zetaVal ^ (k % 5) := by
    conv_lhs => rw [zeta_val, <- Nat.div_add_mod k 5]
    rw [pow_add, pow_mul, zetaVal_pow5, one_pow, one_mul]
  have hinv : ((zeta⁻¹ : Q5ˣ) : Q5) ^ k = zetaVal ^ ((4 * (k % 5)) % 5) := by
    rw [zeta_inv_val, <- pow_mul]
    have h1 : zetaVal ^ (4 * k) = zetaVal ^ ((4 * k) % 5) := by
      conv_lhs => rw [<- Nat.div_add_mod (4 * k) 5]
      rw [pow_add, pow_mul, zetaVal_pow5, one_pow, one_mul]
    rw [h1]; congr 1; omega
  rw [hpow, hinv, chi1_mod5, chi2_mod5]
  have hr : k % 5 = 0 \/ k % 5 = 1 \/ k % 5 = 2 \/ k % 5 = 3 \/ k % 5 = 4 := by omega
  rcases hr with h | h | h | h | h <;> rw [h] <;> simp [chi1, chi2]
private lemma trivSqZeroExt_snd_sum {ι : Type*} (s : Finset ι) (f : ι -> TrivSqZeroExt Q5 Q5) :
    TrivSqZeroExt.snd (∑ i ∈ s, f i) = ∑ i ∈ s, TrivSqZeroExt.snd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, TrivSqZeroExt.snd_add, ih]
private noncomputable def zetaDual : (TrivSqZeroExt Q5 Q5)ˣ where
  val := TrivSqZeroExt.inl zetaVal + TrivSqZeroExt.inr zetaVal
  inv := TrivSqZeroExt.inl (zetaVal ^ 4) - TrivSqZeroExt.inr (zetaVal ^ 4)
  val_inv := by
    ext
    . simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_one, add_zero, sub_zero]
      calc zetaVal * zetaVal ^ 4 = zetaVal ^ 5 := by ring
        _ = 1 := zetaVal_pow5
    . simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one,
        add_zero, zero_add, sub_zero, zero_sub, smul_eq_mul, op_smul_eq_mul]
      ring
  inv_val := by
    ext
    . simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_one, add_zero, sub_zero]
      calc zetaVal ^ 4 * zetaVal = zetaVal ^ 5 := by ring
        _ = 1 := zetaVal_pow5
    . simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one,
        add_zero, zero_add, sub_zero, zero_sub, smul_eq_mul, op_smul_eq_mul]
      ring
private lemma zetaDual_zpow (m : ℤ) :
    ((zetaDual ^ m : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5) =
      TrivSqZeroExt.inl ((zeta ^ m : Q5ˣ) : Q5) +
      TrivSqZeroExt.inr ((m : Q5) * ((zeta ^ m : Q5ˣ) : Q5)) := by
  induction m using Int.induction_on with
  | zero =>
    ext <;> simp
  | succ k ih =>
    rw [zpow_add_one, val_mul, ih]
    have hzv : (zetaDual : TrivSqZeroExt Q5 Q5) = TrivSqZeroExt.inl zetaVal + TrivSqZeroExt.inr zetaVal := rfl
    rw [hzv, zpow_add_one, val_mul, zeta_val]
    ext
    . simp [TrivSqZeroExt.fst_mul]
    . simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, smul_eq_mul, op_smul_eq_mul, cast_add, cast_one]
      ring
  | pred k ih =>
    rw [zpow_sub_one, val_mul, ih]
    have hzi : ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5) =
        TrivSqZeroExt.inl (zetaVal ^ 4) - TrivSqZeroExt.inr (zetaVal ^ 4) := rfl
    rw [hzi, zpow_sub_one, val_mul, zeta_inv_val]
    ext
    . simp [TrivSqZeroExt.fst_mul]
    . simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add, sub_zero, zero_sub,
        smul_eq_mul, op_smul_eq_mul, cast_sub, cast_one]
      ring
private lemma zetaDual_pow_nat (k : ℕ) :
    ((zetaDual : TrivSqZeroExt Q5 Q5) ^ k) =
      TrivSqZeroExt.inl ((zeta : Q5) ^ k) + TrivSqZeroExt.inr ((k : Q5) * (zeta : Q5) ^ k) := by
  have h := zetaDual_zpow (k : ℤ)
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val, cast_natCast] using h
private lemma zetaDual_inv_pow_nat (k : ℕ) :
    (((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5) ^ k) =
      TrivSqZeroExt.inl (((zeta⁻¹ : Q5ˣ) : Q5) ^ k) -
      TrivSqZeroExt.inr ((k : Q5) * ((zeta⁻¹ : Q5ˣ) : Q5) ^ k) := by
  have h := zetaDual_zpow (-(k : ℤ))
  rw [zpow_neg, zpow_natCast, <- inv_pow, Units.val_pow_eq_pow_val,
    zpow_neg, zpow_natCast, <- inv_pow, Units.val_pow_eq_pow_val,
    cast_neg, cast_natCast, neg_mul] at h
  rw [h, sub_eq_add_neg]; rfl
private lemma rankGF_zetaDual_snd (n : ℕ) :
    TrivSqZeroExt.snd (PowerSeries.coeff n (rankGF zetaDual)) =
      PowerSeries.coeff n (-(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 R1Z +
        PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 R2Z)) := by
  rw [rankGF, coeff_mk, trivSqZeroExt_snd_sum, map_neg, map_add,
    coeff_C_mul, coeff_C_mul, zToQ5_coeff, zToQ5_coeff,
    R1Z, R2Z, coeff_mk, coeff_mk]
  have hterm : ∀ p : Nat.Partition n,
      TrivSqZeroExt.snd (((zetaDual ^ rank p : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5)) =
        (rank p : Q5) * ((zeta ^ rank p : Q5ˣ) : Q5) := fun p => by
    rw [zetaDual_zpow, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  rw [sum_congr rfl fun p _ => hterm p]
  have hzpow : ∀ m : ℤ, (zeta ^ m : Q5ˣ) = zeta ^ (m % 5) := fun m => by
    conv_lhs => rw [<- Int.mul_ediv_add_emod m 5]
    rw [zpow_add, zpow_mul, show (zeta ^ (5 : ℤ)) = 1 from by exact_mod_cast zeta_pow5, one_zpow, one_mul]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Nat.Partition n)))
    (t := ({0, 1, 2, 3, 4} : Finset ℤ))
    (g := fun p => rank p % 5) (fun p _ => by
      have h1 := Int.emod_nonneg (rank p) (by norm_num : (5 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (rank p) (by norm_num : (0 : ℤ) < 5)
      simp only [mem_insert, mem_singleton]; omega)
    (f := fun p => (rank p : Q5) * ((zeta ^ rank p : Q5ˣ) : Q5))
  rw [<- hfib]
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
    show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (0 : ℤ) ≠ 3 by decide, show (0 : ℤ) ≠ 4 by decide,
    show (1 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 3 by decide, show (1 : ℤ) ≠ 4 by decide,
    show (2 : ℤ) ≠ 3 by decide, show (2 : ℤ) ≠ 4 by decide, show (3 : ℤ) ≠ 4 by decide,
    not_false_eq_true, or_self]
  have hpart : ∀ r : ℕ, r < 5 ->
      ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => rank p % 5 = (r : ℤ)),
        (rank p : Q5) * ((zeta ^ rank p : Q5ˣ) : Q5) =
      zetaVal ^ r * (((∑ p ∈ (univ : Finset (Nat.Partition n)).filter
          (fun p => rank p ≡ (r : ℤ) [ZMOD (5 : ℕ)]), rank p) : ℤ) : Q5) := fun r hr => by
    have hfilt : (univ : Finset (Nat.Partition n)).filter (fun p => rank p % 5 = (r : ℤ)) =
        (univ : Finset (Nat.Partition n)).filter (fun p => rank p ≡ (r : ℤ) [ZMOD (5 : ℕ)]) := by
      refine Finset.filter_congr fun p _ => ?_
      simp only [Int.ModEq]
      rw [show ((5 : ℕ) : ℤ) = 5 by rfl, Int.emod_eq_of_lt (natCast_nonneg r) (by omega)]
    rw [hfilt, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hmod : rank p % 5 = (r : ℤ) := by
      have := (mem_filter.1 hp).2
      rw [Int.ModEq, Int.emod_eq_of_lt (natCast_nonneg r) (by omega)] at this; exact this
    rw [hzpow, hmod, zpow_natCast, Units.val_pow_eq_pow_val, zeta_val, mul_comm]
  have h0_zero : ∑ p ∈ (univ : Finset (Nat.Partition n)).filter
      (fun p => rank p ≡ (0 : ℤ) [ZMOD (5 : ℕ)]), rank p = 0 := by
    have hsym := NT_sub_symm 0 5 n (by omega) (by omega)
    have h50 : NT 5 5 n = NT 0 5 n := by
      simp only [NT, Int.ModEq, Nat.cast_ofNat, Nat.cast_zero, Int.emod_self, Int.zero_emod]
    rw [show (5 : ℕ) - 0 = 5 by omega, h50, sub_self] at hsym
    have : ∑ p ∈ (univ : Finset (Nat.Partition n)).filter
        (fun p => rank p ≡ ((0 : ℕ) : ℤ) [ZMOD (5 : ℕ)]), rank p = 0 := by linarith
    simpa using this
  have hsym_pair : ∀ m : ℕ, 1 ≤ m -> m ≤ 4 ->
      ∑ p ∈ (univ : Finset (Nat.Partition n)).filter
        (fun p => rank p ≡ ((5 - m : ℕ) : ℤ) [ZMOD (5 : ℕ)]), rank p =
      -(∑ p ∈ (univ : Finset (Nat.Partition n)).filter
        (fun p => rank p ≡ (m : ℤ) [ZMOD (5 : ℕ)]), rank p) := fun m hm1 hm4 => by
    have h1 := NT_sub_symm m 5 n (by omega) (by omega)
    have h2 := NT_sub_symm (5 - m) 5 n (by omega) (by omega)
    rw [show 5 - (5 - m) = m by omega] at h2
    linarith
  have h0 := hpart 0 (by omega)
  have h1 := hpart 1 (by omega)
  have h2 := hpart 2 (by omega)
  have h3 := hpart 3 (by omega)
  have h4 := hpart 4 (by omega)
  have hNT1 := NT_sub_symm 1 5 n (by omega) (by omega)
  have hNT2 := NT_sub_symm 2 5 n (by omega) (by omega)
  have h41 := hsym_pair 1 (by omega) (by omega)
  have h32 := hsym_pair 2 (by omega) (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
    show 5 - 1 = 4 by omega, show 5 - 2 = 3 by omega] at h0 h1 h2 h3 h4 h0_zero hNT1 hNT2 h41 h32
  rw [h0, h1, h2, h3, h4, h0_zero, h41, h32]
  have hc1 : (((∑ p ∈ (univ : Finset (Nat.Partition n)).filter
        (fun p => rank p ≡ (1 : ℤ) [ZMOD (5 : ℤ)]), rank p) : ℤ) : Q5) =
      -((NT 1 5 n - NT 4 5 n : ℤ) : Q5) := by
    rw [hNT1]; push_cast; ring
  have hc2 : (((∑ p ∈ (univ : Finset (Nat.Partition n)).filter
        (fun p => rank p ≡ (2 : ℤ) [ZMOD (5 : ℤ)]), rank p) : ℤ) : Q5) =
      -((NT 2 5 n - NT 3 5 n : ℤ) : Q5) := by
    rw [hNT2]; push_cast; ring
  rw [cast_zero, mul_zero, zero_add, cast_neg, cast_neg, hc1, hc2]
  push_cast; ring
theorem ER1Z_ER2Z_coeff :
    (∀ m : ℕ, PowerSeries.coeff m ER1Z =
      -∑ n ∈ Icc 1 m, (if Even n then (1 : ℤ) else -1) *
        if n * (3 * n + 1) / 2 ≤ m /\ n ∣ (m - n * (3 * n + 1) / 2) then
          let k := (m - n * (3 * n + 1) / 2) / n
          (k : ℤ) * chi1 k - ((k + 1 : ℕ) : ℤ) * chi1 (k + 1)
        else 0) /\
    (∀ m : ℕ, PowerSeries.coeff m ER2Z =
      -∑ n ∈ Icc 1 m, (if Even n then (1 : ℤ) else -1) *
        if n * (3 * n + 1) / 2 ≤ m /\ n ∣ (m - n * (3 * n + 1) / 2) then
          let k := (m - n * (3 * n + 1) / 2) / n
          (k : ℤ) * chi2 k - ((k + 1 : ℕ) : ℤ) * chi2 (k + 1)
        else 0) := by
  let F1 : PS ℤ := PowerSeries.mk fun m =>
    -∑ n ∈ Icc 1 m, (if Even n then (1 : ℤ) else -1) *
      if n * (3 * n + 1) / 2 ≤ m /\ n ∣ (m - n * (3 * n + 1) / 2) then
        let k := (m - n * (3 * n + 1) / 2) / n
        (k : ℤ) * chi1 k - ((k + 1 : ℕ) : ℤ) * chi1 (k + 1)
      else 0
  let F2 : PS ℤ := PowerSeries.mk fun m =>
    -∑ n ∈ Icc 1 m, (if Even n then (1 : ℤ) else -1) *
      if n * (3 * n + 1) / 2 ≤ m /\ n ∣ (m - n * (3 * n + 1) / 2) then
        let k := (m - n * (3 * n + 1) / 2) / n
        (k : ℤ) * chi2 k - ((k + 1 : ℕ) : ℤ) * chi2 (k + 1)
      else 0
  have hE_inl : eulerProd (K := TrivSqZeroExt Q5 Q5) =
      PowerSeries.map (TrivSqZeroExt.inlHom Q5 Q5) (eulerProd (K := Q5)) :=
    (map_eulerProd (TrivSqZeroExt.inlHom Q5 Q5)).symm
  have hzero : PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 (ER1Z - F1) +
      PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 (ER2Z - F2) = 0 := by
    ext m
    have hw := congrArg (fun f => TrivSqZeroExt.snd (PowerSeries.coeff m f)) (eulerProd_mul_rankGF zetaDual)
    have hLHS : TrivSqZeroExt.snd (PowerSeries.coeff m (eulerProd (K := TrivSqZeroExt Q5 Q5) * rankGF zetaDual)) =
        PowerSeries.coeff m (-(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 ER1Z +
          PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 ER2Z)) := by
      rw [hE_inl, ps_coeff_mul, trivSqZeroExt_snd_sum]
      have hconv : ∀ k ∈ range (m + 1),
          TrivSqZeroExt.snd (PowerSeries.coeff k (PowerSeries.map (TrivSqZeroExt.inlHom Q5 Q5) (eulerProd (K := Q5))) *
            PowerSeries.coeff (m - k) (rankGF zetaDual)) =
          PowerSeries.coeff k (eulerProd (K := Q5)) *
            PowerSeries.coeff (m - k) (-(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 R1Z +
              PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 R2Z)) := fun k _ => by
        rw [coeff_map, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero, smul_eq_mul,
          rankGF_zetaDual_snd]
      rw [sum_congr rfl hconv, <- ps_coeff_mul]
      congr 1; simp only [ER1Z, ER2Z, map_mul, zToQ5_eulerProd]; ring
    have hRHS : TrivSqZeroExt.snd (PowerSeries.coeff m
          (1 + PowerSeries.mk fun r =>
            ∑ n ∈ Icc 1 r, (if Even n then (1 : TrivSqZeroExt Q5 Q5) else -1) *
              PowerSeries.coeff r (X ^ (n * (3 * n + 1) / 2) *
                ((1 - PowerSeries.C (zetaDual : TrivSqZeroExt Q5 Q5)) * invOneSubPS (zetaDual : TrivSqZeroExt Q5 Q5) n +
                 (1 - PowerSeries.C ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5)) *
                   invOneSubPS ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5) n)))) =
        PowerSeries.coeff m (-(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 F1 +
          PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 F2)) := by
      rw [map_add, coeff_one, coeff_mk, TrivSqZeroExt.snd_add]
      have h1_snd : TrivSqZeroExt.snd (if m = 0 then (1 : TrivSqZeroExt Q5 Q5) else 0) = 0 := by
        split_ifs <;> simp
      rw [h1_snd, zero_add, trivSqZeroExt_snd_sum, map_neg, map_add, coeff_C_mul, coeff_C_mul,
        zToQ5_coeff, zToQ5_coeff]
      dsimp only [F1, F2]; rw [coeff_mk, coeff_mk, cast_neg, cast_neg,
        Int.cast_sum, Int.cast_sum, mul_neg, mul_neg, neg_add, neg_neg, neg_neg,
        mul_sum, mul_sum, <- sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hn_pos : 0 < n := (mem_Icc.1 hn).1
      rw [PowerSeries.coeff_X_pow_mul']
      have hsgn : (if Even n then (1 : TrivSqZeroExt Q5 Q5) else -1) =
          TrivSqZeroExt.inl (if Even n then (1 : Q5) else -1) := by
        split_ifs <;> simp
      rw [hsgn, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero,
        add_zero, smul_eq_mul]
      set sgnQ : Q5 := if Even n then 1 else -1
      set sgnZ : ℤ := if Even n then 1 else -1
      have hsgnZ : (sgnZ : Q5) = sgnQ := by dsimp only [sgnZ, sgnQ]; split_ifs <;> simp
      by_cases hle : n * (3 * n + 1) / 2 ≤ m
      . rw [if_pos hle, map_add, coeff_mul, coeff_mul]
        have hc_sub : ∀ (u : TrivSqZeroExt Q5 Q5) (d : ℕ),
            PowerSeries.coeff d ((1 - PowerSeries.C u) * invOneSubPS u n) =
              if n ∣ d then (1 - u) * u ^ (d / n) else 0 := fun u d => by
          rw [sub_mul, one_mul, map_sub, coeff_C_mul, invOneSubPS_coeff u hn_pos]
          split_ifs <;> ring
        rw [<- coeff_mul, <- coeff_mul, hc_sub, hc_sub]
        by_cases hdvd : n ∣ (m - n * (3 * n + 1) / 2)
        . rw [if_pos hdvd, if_pos hdvd, if_pos ⟨hle, hdvd⟩, if_pos ⟨hle, hdvd⟩]
          set k := (m - n * (3 * n + 1) / 2) / n
          have hpair : TrivSqZeroExt.snd
              ((1 - (zetaDual : TrivSqZeroExt Q5 Q5)) * (zetaDual : TrivSqZeroExt Q5 Q5) ^ k +
               (1 - ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5)) *
                 ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5) ^ k) =
              ((k : Q5) * (chi1 k : Q5) - ((k + 1 : ℕ) : Q5) * (chi1 (k + 1) : Q5)) * (zetaVal - zetaVal ^ 4) +
              ((k : Q5) * (chi2 k : Q5) - ((k + 1 : ℕ) : Q5) * (chi2 (k + 1) : Q5)) * (zetaVal ^ 2 - zetaVal ^ 3) := by
            have h1 : (1 - (zetaDual : TrivSqZeroExt Q5 Q5)) * (zetaDual : TrivSqZeroExt Q5 Q5) ^ k =
                (zetaDual : TrivSqZeroExt Q5 Q5) ^ k - (zetaDual : TrivSqZeroExt Q5 Q5) ^ (k + 1) := by
              rw [pow_succ]; ring
            have h2 : (1 - ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5)) *
                  ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5) ^ k =
                ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5) ^ k -
                ((zetaDual⁻¹ : (TrivSqZeroExt Q5 Q5)ˣ) : TrivSqZeroExt Q5 Q5) ^ (k + 1) := by
              rw [pow_succ]; ring
            rw [h1, h2, zetaDual_pow_nat k, zetaDual_pow_nat (k + 1),
              zetaDual_inv_pow_nat k, zetaDual_inv_pow_nat (k + 1)]
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub,
              TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
            have hz1 := zeta_sub_inv_pow k
            have hz2 := zeta_sub_inv_pow (k + 1)
            linear_combination (k : Q5) * hz1 - ((k + 1 : ℕ) : Q5) * hz2
          rw [hpair]; push_cast; rw [hsgnZ]; ring
        . rw [if_neg hdvd, if_neg hdvd, if_neg (fun h => hdvd h.2), if_neg (fun h => hdvd h.2)]
          simp
      . rw [if_neg hle, if_neg (fun h => hle h.1), if_neg (fun h => hle h.1)]
        simp
    rw [hLHS, hRHS] at hw
    have hsub0 : PowerSeries.coeff m (PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 (ER1Z - F1) +
        PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 (ER2Z - F2)) = 0 := by
      simp only [map_neg, map_add, coeff_C_mul, zToQ5_coeff] at hw
      rw [map_add, coeff_C_mul, coeff_C_mul, zToQ5_coeff, zToQ5_coeff,
        map_sub, map_sub, cast_sub, cast_sub]
      linear_combination -hw
    simpa only [map_zero] using hsub0
  obtain ⟨h1, h2⟩ := Q5_psZ_anti_indep _ _ hzero
  have heq1 : ER1Z = F1 := sub_eq_zero.1 h1
  have heq2 : ER2Z = F2 := sub_eq_zero.1 h2
  exact ⟨fun m => by rw [heq1]; exact coeff_mk _ _,
         fun m => by rw [heq2]; exact coeff_mk _ _⟩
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
private lemma two_mul_pent_div (m : ℤ) : 2 * (m * (3 * m + 1) / 2) = m * (3 * m + 1) := by
  rcases even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  . have : (k + k) * (3 * (k + k) + 1) = 2 * (k * (3 * (k + k) + 1)) := by ring
    rw [this, mul_ediv_cancel_left _ (by norm_num)]
  . have : (2 * k + 1) * (3 * (2 * k + 1) + 1) = 2 * ((2 * k + 1) * (3 * k + 2)) := by ring
    rw [this, mul_ediv_cancel_left _ (by norm_num)]
private lemma pent_quad_bound (sh s w m : ℤ) (q : ℕ)
    (hm : (q : ℤ) + |sh| + |s| + |w| + 5 < |m|) :
    (q : ℤ) < sh + 5 * (m * (3 * m + 1) / 2) + w * m := by
  have h2 := two_mul_pent_div m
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
noncomputable def alS (s w : ℤ) : PS ℤ := alSShift 0 s w
noncomputable def aldS (s w : ℤ) : PS ℤ := aldSShift 0 s w
noncomputable def alG (s w : ℤ) : PS ℤ := 2 * aldS s w + alS s w
noncomputable def alG0 (w : ℤ) : PS ℤ := aldS 0 w + aldS 0 (-w)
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
lemma alSShift_neg (sh s w : ℤ) (hs : s = 0 \/ ¬((5 : ℤ) ∣ s)) :
    alSShift sh (-s) w = -alSShift (sh + s) s (-w) := by
  ext q; rw [map_neg]
  let B : ℤ := (q : ℤ) + |sh| + |sh + s| + |s| + |w| + 5
  rw [alSShift_coeff_eq_sum sh (-s) w q B (by dsimp [B]; rw [abs_neg]; linarith [abs_nonneg (sh + s)]),
    alSShift_coeff_eq_sum (sh + s) s (-w) q B (by dsimp [B]; rw [abs_neg]; linarith [abs_nonneg sh]),
    <- sum_neg_distrib]
  refine sum_bij (fun m _ => -m) (fun m hm => ?_) (fun _ _ _ _ h => neg_inj.1 h)
    (fun m hm => ⟨-m, ?_, neg_neg m⟩) (fun m _ => ?_)
  . rw [mem_Icc] at hm ⊢; omega
  . rw [mem_Icc] at hm ⊢; omega
  . dsimp only [alTermS]
    have hneg_zero : (-s = 0 /\ m = 0) ↔ (s = 0 /\ -m = 0) := by omega
    have hpent : (-m) * (3 * (-m) + 1) / 2 = m * (3 * m + 1) / 2 - m := by
      have h1 := two_mul_pent_div m
      have h2 := two_mul_pent_div (-m)
      have : (-m) * (3 * (-m) + 1) = m * (3 * m + 1) - 2 * m := by ring
      omega
    have hev : Even (-m) ↔ Even m := even_neg
    have hbd : sh + s + 5 * ((-m) * (3 * (-m) + 1) / 2) + (-w) * (-m) =
        sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s) := by rw [hpent]; ring
    by_cases h0 : -s = 0 /\ m = 0
    . rw [if_pos h0, if_pos (hneg_zero.1 h0), neg_zero]
    . rw [if_neg h0, if_neg (mt hneg_zero.2 h0)]
      have hne : 5 * m + -s ≠ 0 := by
        rcases hs with rfl | hnd
        . omega
        . intro h; exact hnd ⟨m, by omega⟩
      by_cases hpos : 0 < 5 * m + -s
      . have hneg : ¬(0 < 5 * -m + s) := by omega
        rw [if_pos hpos, if_neg hneg]
        have hpd : -(5 * -m + s) = 5 * m + -s := by omega
        rw [hpd, hbd]
        have hiff : (sh + 5 * (m * (3 * m + 1) / 2) + w * m ≤ (q : ℤ) /\
            5 * m + -s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)) ↔
            (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s) + (5 * m + -s) ≤ (q : ℤ) /\
            5 * m + -s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s))) := by
          constructor <;> rintro ⟨hl, hd⟩
          . refine ⟨by linarith, ?_⟩
            rw [show (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s)) =
              ((q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)) + (5 * m + -s) by ring]
            exact dvd_add hd dvd_rfl
          . refine ⟨by linarith, ?_⟩
            have := dvd_sub hd (dvd_refl (5 * m + -s))
            rwa [show (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s)) - (5 * m + -s) =
              (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m) by ring] at this
        by_cases hc : sh + 5 * (m * (3 * m + 1) / 2) + w * m ≤ (q : ℤ) /\
            5 * m + -s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)
        . rw [if_pos hc, if_pos (hiff.1 hc)]
          by_cases he : Even m <;> simp [he, hev]
        . rw [if_neg hc, if_neg (mt hiff.2 hc), neg_zero]
      . have hpos' : 0 < 5 * -m + s := by omega
        rw [if_neg hpos, if_pos hpos']
        have hpd : -(5 * m + -s) = 5 * -m + s := by omega
        rw [hpd, hbd]
        have hiff : (sh + 5 * (m * (3 * m + 1) / 2) + w * m + (5 * -m + s) ≤ (q : ℤ) /\
            5 * -m + s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)) ↔
            (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s) ≤ (q : ℤ) /\
            5 * -m + s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s))) := by
          constructor <;> rintro ⟨hl, hd⟩
          . refine ⟨by linarith, ?_⟩
            rw [show (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s)) =
              ((q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)) - (5 * -m + s) by ring]
            exact dvd_sub hd dvd_rfl
          . refine ⟨by linarith, ?_⟩
            have := dvd_add hd (dvd_refl (5 * -m + s))
            rwa [show (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m - s)) + (5 * -m + s) =
              (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m) by ring] at this
        by_cases hc : sh + 5 * (m * (3 * m + 1) / 2) + w * m + (5 * -m + s) ≤ (q : ℤ) /\
            5 * -m + s ∣ (q : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m)
        . rw [if_pos hc, if_pos (hiff.1 hc)]
          by_cases he : Even m <;> simp [he, hev]
        . rw [if_neg hc, if_neg (mt hiff.2 hc), neg_zero]
lemma aldSShift_neg (sh s w : ℤ) :
    aldSShift sh (-s) w = aldSShift sh s (-5 - w) := by
  ext q
  let B : ℤ := (q : ℤ) + |sh| + |s| + |w| + |-5 - w| + 5
  rw [aldSShift_coeff_eq_sum sh (-s) w q B (by dsimp [B]; rw [abs_neg]; linarith [abs_nonneg (-5 - w)]),
    aldSShift_coeff_eq_sum sh s (-5 - w) q B (by dsimp [B]; linarith [abs_nonneg w])]
  refine sum_bij (fun m _ => -m) (fun m hm => ?_) (fun _ _ _ _ h => neg_inj.1 h)
    (fun m hm => ⟨-m, ?_, neg_neg m⟩) (fun m _ => ?_)
  . rw [mem_Icc] at hm ⊢; omega
  . rw [mem_Icc] at hm ⊢; omega
  . dsimp only [alTermdS]
    have hneg_zero : (-s = 0 /\ m = 0) ↔ (s = 0 /\ -m = 0) := by omega
    have hpent : (-m) * (3 * (-m) + 1) / 2 = m * (3 * m + 1) / 2 - m := by
      have h1 := two_mul_pent_div m; have h2 := two_mul_pent_div (-m)
      have : (-m) * (3 * (-m) + 1) = m * (3 * m + 1) - 2 * m := by ring
      omega
    have hbd : sh + 5 * ((-m) * (3 * (-m) + 1) / 2) + (-5 - w) * (-m) =
        sh + 5 * (m * (3 * m + 1) / 2) + w * m := by rw [hpent]; ring
    have habs : |5 * -m + s| = |5 * m + -s| := by
      rw [show 5 * -m + s = -(5 * m + -s) by ring, abs_neg]
    have hev : Even (-m) ↔ Even m := even_neg
    simp only [hneg_zero, hbd, habs, hev]
lemma aldSShift_sub_shift (sh s w : ℤ) (hs : s = 0 \/ ¬((5 : ℤ) ∣ s)) :
    aldSShift sh s w - aldSShift (sh + s) s (w + 5) = alSShift (sh + s) s (w + 5) := by
  ext q; rw [map_sub]
  let B : ℤ := (q : ℤ) + |sh| + |sh + s| + |s| + |w| + |w + 5| + 5
  rw [aldSShift_coeff_eq_sum sh s w q B (by dsimp [B]; linarith [abs_nonneg (sh + s), abs_nonneg (w + 5)]),
    aldSShift_coeff_eq_sum (sh + s) s (w + 5) q B (by dsimp [B]; linarith [abs_nonneg sh, abs_nonneg w]),
    alSShift_coeff_eq_sum (sh + s) s (w + 5) q B (by dsimp [B]; linarith [abs_nonneg sh, abs_nonneg w]),
    <- sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  dsimp only [alTermdS, alTermS]
  by_cases h0 : s = 0 /\ m = 0
  . rw [if_pos h0, if_pos h0, if_pos h0, sub_self]
  . rw [if_neg h0, if_neg h0, if_neg h0]
    have hd_ne : 5 * m + s ≠ 0 := by
      rcases hs with rfl | hnd
      . omega
      . intro h; exact hnd ⟨-m, by omega⟩
    have habs_ne : |5 * m + s| ≠ 0 := abs_ne_zero.2 hd_ne
    rw [if_neg habs_ne, if_neg habs_ne]
    have hb2 : sh + s + 5 * (m * (3 * m + 1) / 2) + (w + 5) * m =
        (sh + 5 * (m * (3 * m + 1) / 2) + w * m) + (5 * m + s) := by ring
    set b := sh + 5 * (m * (3 * m + 1) / 2) + w * m
    set d := 5 * m + s
    set sgn : ℤ := if Even m then 1 else -1
    rw [hb2]
    by_cases hpos : 0 < d
    . rw [if_pos hpos, abs_of_pos hpos]
      have hdvd_iff : d ∣ ((q : ℤ) - (b + d)) ↔ d ∣ ((q : ℤ) - b) := by
        rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) - d by ring]; exact dvd_sub_self_right
      by_cases hc : b + d ≤ (q : ℤ) /\ d ∣ ((q : ℤ) - (b + d))
      . rw [if_pos ⟨hc.1, hdvd_iff.1 hc.2⟩, if_pos hc]
        by_cases hc2 : b + d + d ≤ (q : ℤ)
        . rw [if_pos ⟨hc2, hc.2⟩]
          have hdiv : ((q : ℤ) - b) / d = ((q : ℤ) - (b + d)) / d + 1 := by
            rw [show (q : ℤ) - b = ((q : ℤ) - (b + d)) + d by ring, Int.add_ediv_of_dvd_right dvd_rfl,
              Int.ediv_self hd_ne]
          rw [hdiv]; ring
        . rw [if_neg (fun h => hc2 h.1), sub_zero]
          rcases hc.2 with ⟨k, hk⟩
          have hlt : (q : ℤ) - (b + d) < d := by omega
          have hnn : 0 ≤ (q : ℤ) - (b + d) := by omega
          have hk0 : k = 0 := by
            have hk_le : k ≤ 0 := by
              by_contra h
              have : 1 ≤ k := by omega
              nlinarith
            have hk_ge : 0 ≤ k := by
              by_contra h
              have : k ≤ -1 := by omega
              nlinarith
            omega
          have hdiv1 : ((q : ℤ) - b) / d = 1 := by
            rw [hk0, mul_zero] at hk
            rw [show (q : ℤ) - b = d by linarith, Int.ediv_self hd_ne]
          rw [hdiv1, mul_one]
      . rw [if_neg (fun h => hc ⟨h.1, hdvd_iff.2 h.2⟩), if_neg (fun h => hc ⟨by linarith [h.1], h.2⟩),
          if_neg hc, sub_self]
    . have hneg : d < 0 := by omega
      rw [if_neg hpos, abs_of_neg hneg]
      have hdvd_iff : -d ∣ ((q : ℤ) - (b + d)) ↔ -d ∣ ((q : ℤ) - b) := by
        rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) + (-d) by ring]; exact dvd_add_self_right
      have hbd : b + d + -d = b := by ring
      rw [hbd]
      by_cases hc : b ≤ (q : ℤ) /\ -d ∣ ((q : ℤ) - (b + d))
      . rw [if_pos hc, if_pos hc]
        by_cases hq : b = (q : ℤ)
        . rw [if_neg (fun h => by linarith [h.1])]
          have hdiv1 : ((q : ℤ) - (b + d)) / -d = 1 := by
            rw [show (q : ℤ) - (b + d) = -d by linarith, Int.ediv_self (by omega)]
          rw [hdiv1]; ring
        . have hle1 : b + -d ≤ (q : ℤ) := by
            rcases hdvd_iff.1 hc.2 with ⟨k, hk⟩
            have hlt : b < (q : ℤ) := lt_of_le_of_ne hc.1 hq
            have hk1 : 1 ≤ k := by
              by_contra h
              have : k ≤ 0 := by omega
              nlinarith
            nlinarith
          rw [if_pos ⟨hle1, hdvd_iff.1 hc.2⟩]
          have hdiv : ((q : ℤ) - (b + d)) / -d = ((q : ℤ) - b) / -d + 1 := by
            rw [show (q : ℤ) - (b + d) = ((q : ℤ) - b) + -d by ring, Int.add_ediv_of_dvd_right dvd_rfl,
              Int.ediv_self (by omega)]
          rw [hdiv]; ring
      . rw [if_neg (fun h => hc ⟨by linarith [h.1], hdvd_iff.2 h.2⟩), if_neg hc, if_neg hc, sub_self]
lemma X_pow_mul_alSShift (k : ℕ) (sh s w : ℤ)
    (hnn : ∀ m : ℤ, ¬(s = 0 /\ m = 0) ->
      (0 < 5 * m + s -> 0 ≤ sh + 5 * (m * (3 * m + 1) / 2) + w * m) /\
      (¬(0 < 5 * m + s) -> 0 ≤ sh + 5 * (m * (3 * m + 1) / 2) + w * m + -(5 * m + s))) :
    X ^ k * alSShift sh s w = alSShift (sh + k) s w := by
  ext q
  rw [PowerSeries.coeff_X_pow_mul']
  let B : ℤ := (q : ℤ) + |sh| + |sh + k| + |s| + |w| + 5
  rw [alSShift_coeff_eq_sum (sh + k) s w q B (by dsimp [B]; linarith [abs_nonneg sh])]
  by_cases hle : k ≤ q
  . rw [if_pos hle, alSShift_coeff_eq_sum sh s w (q - k) B (by dsimp [B]; linarith [abs_nonneg (sh + k), show ((q - k : ℕ) : ℤ) ≤ (q : ℤ) by omega])]
    refine sum_congr rfl fun m _ => ?_
    dsimp only [alTermS]
    have hqsub : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by omega
    rw [hqsub]
    have hsub : (q : ℤ) - (sh + k + 5 * (m * (3 * m + 1) / 2) + w * m) =
        (q : ℤ) - (k : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m) := by ring
    have hle1 : sh + 5 * (m * (3 * m + 1) / 2) + w * m ≤ (q : ℤ) - (k : ℤ) ↔
        sh + k + 5 * (m * (3 * m + 1) / 2) + w * m ≤ (q : ℤ) := by omega
    have hle2 : sh + 5 * (m * (3 * m + 1) / 2) + w * m + -(5 * m + s) ≤ (q : ℤ) - (k : ℤ) ↔
        sh + k + 5 * (m * (3 * m + 1) / 2) + w * m + -(5 * m + s) ≤ (q : ℤ) := by omega
    simp only [hsub, hle1, hle2]
  . rw [if_neg hle]; symm
    refine sum_eq_zero fun m _ => ?_
    dsimp only [alTermS]
    by_cases h0 : s = 0 /\ m = 0
    . rw [if_pos h0]
    . rw [if_neg h0]
      have ⟨hp, hn⟩ := hnn m h0
      by_cases hpos : 0 < 5 * m + s
      . rw [if_pos hpos, if_neg (fun h => by linarith [hp hpos, h.1])]
      . rw [if_neg hpos, if_neg (fun h => by linarith [hn hpos, h.1])]
lemma X_pow_mul_aldSShift (k : ℕ) (sh s w : ℤ)
    (hnn : ∀ m : ℤ, ¬(s = 0 /\ m = 0) ->
      0 ≤ sh + 5 * (m * (3 * m + 1) / 2) + w * m + |5 * m + s|) :
    X ^ k * aldSShift sh s w = aldSShift (sh + k) s w := by
  ext q
  rw [PowerSeries.coeff_X_pow_mul']
  let B : ℤ := (q : ℤ) + |sh| + |sh + k| + |s| + |w| + 5
  rw [aldSShift_coeff_eq_sum (sh + k) s w q B (by dsimp [B]; linarith [abs_nonneg sh])]
  by_cases hle : k ≤ q
  . rw [if_pos hle, aldSShift_coeff_eq_sum sh s w (q - k) B (by dsimp [B]; linarith [abs_nonneg (sh + k), show ((q - k : ℕ) : ℤ) ≤ (q : ℤ) by omega])]
    refine sum_congr rfl fun m _ => ?_
    dsimp only [alTermdS]
    have hqsub : ((q - k : ℕ) : ℤ) = (q : ℤ) - (k : ℤ) := by omega
    rw [hqsub]
    have hsub : (q : ℤ) - (sh + k + 5 * (m * (3 * m + 1) / 2) + w * m) =
        (q : ℤ) - (k : ℤ) - (sh + 5 * (m * (3 * m + 1) / 2) + w * m) := by ring
    have hle1 : sh + 5 * (m * (3 * m + 1) / 2) + w * m + |5 * m + s| ≤ (q : ℤ) - (k : ℤ) ↔
        sh + k + 5 * (m * (3 * m + 1) / 2) + w * m + |5 * m + s| ≤ (q : ℤ) := by omega
    simp only [hsub, hle1]
  . rw [if_neg hle]; symm
    refine sum_eq_zero fun m _ => ?_
    dsimp only [alTermdS]
    by_cases h0 : s = 0 /\ m = 0
    . rw [if_pos h0]
    . rw [if_neg h0]
      by_cases h1 : |5 * m + s| = 0
      . rw [if_pos h1]
      . rw [if_neg h1, if_neg (fun h => by linarith [hnn m h0, h.1])]
private lemma al_nonneg_cond (s w : ℤ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hw_lo : -5 ≤ w) (hw_hi : w ≤ 10 - s) :
    (∀ m : ℤ, ¬(s = 0 /\ m = 0) ->
      (0 < 5 * m + s -> 0 ≤ 0 + 5 * (m * (3 * m + 1) / 2) + w * m) /\
      (¬(0 < 5 * m + s) -> 0 ≤ 0 + 5 * (m * (3 * m + 1) / 2) + w * m + -(5 * m + s))) /\
    (∀ m : ℤ, ¬(s = 0 /\ m = 0) ->
      0 ≤ 0 + 5 * (m * (3 * m + 1) / 2) + w * m + |5 * m + s|) := by
  have hbase : ∀ m : ℤ, ¬(s = 0 /\ m = 0) ->
      (0 < 5 * m + s -> 0 ≤ 5 * (m * (3 * m + 1) / 2) + w * m) /\
      (¬(0 < 5 * m + s) -> 0 ≤ 5 * (m * (3 * m + 1) / 2) + w * m - (5 * m + s)) := fun m h0 => by
    have h2 := two_mul_pent_div m
    constructor
    . intro hpos
      have hm0 : 0 ≤ m := by omega
      rcases eq_or_lt_of_le hm0 with rfl | hm1
      . simp
      . nlinarith
    . intro hneg
      have hm1 : m ≤ -1 := by omega
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      . have : (-1 : ℤ) * (3 * (-1) + 1) / 2 = 1 := by norm_num
        rw [this]; omega
      . nlinarith
  refine ⟨fun m h0 => ?_, fun m h0 => ?_⟩
  . have ⟨h1, h2⟩ := hbase m h0
    exact ⟨fun hp => by linarith [h1 hp], fun hn => by linarith [h2 hn]⟩
  . have ⟨h1, h2⟩ := hbase m h0
    by_cases hp : 0 < 5 * m + s
    . rw [abs_of_pos hp]; linarith [h1 hp]
    . rw [abs_of_nonpos (by omega)]; linarith [h2 hp]
private lemma two_mul_dissect5_ER_chi (chi : ℕ -> ℤ)
    (hchi_per : ∀ k : ℕ, chi k = chi (k % 5))
    (hchi_anti : ∀ a : ℕ, a < 5 -> chi (4 - a) = -chi ((a + 1) % 5) /\ chi ((5 - a) % 5) = -chi a)
    (F : PS ℤ)
    (hF : ∀ m : ℕ, PowerSeries.coeff m F =
      -∑ n ∈ Icc 1 m, (if Even n then (1 : ℤ) else -1) *
        if n * (3 * n + 1) / 2 ≤ m /\ n ∣ (m - n * (3 * n + 1) / 2) then
          let k := (m - n * (3 * n + 1) / 2) / n
          (k : ℤ) * chi k - ((k + 1 : ℕ) : ℤ) * chi (k + 1)
        else 0)
    (r : ℕ) (hr : r < 5) :
    2 * dissect5 r F =
      ∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
        ∑ a ∈ (range 5).filter (fun a : ℕ => (s * (3 * s + 1) / 2 + (a : ℤ) * s) % 5 = (r : ℤ)),
          let e : ℤ := s * (3 * s + 1) / 2 + (a : ℤ) * s
          let qsh : ℤ := (e - (r : ℤ)) / 5
          let w : ℤ := 3 * s - 2 + (a : ℤ)
          let sgn_s : ℤ := if Even s then 1 else -1
          let A_a : ℤ := -((a : ℤ) * chi a - ((a + 1 : ℕ) : ℤ) * chi (a + 1))
          let B_a : ℤ := -(chi a - chi (a + 1))
          PowerSeries.C (sgn_s * A_a) * alSShift qsh s w +
          PowerSeries.C (5 * sgn_s * B_a) * aldSShift qsh s w := by
  ext q
  rw [show (2 : PS ℤ) = PowerSeries.C 2 from rfl, coeff_C_mul, dissect5_coeff, hF (5 * q + r)]
  simp only [map_sum, map_add, coeff_C_mul]
  let B : ℤ := (q : ℤ) + 30
  have hB_al : ∀ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ∀ a ∈ range 5,
      (q : ℤ) + |((s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ)) / 5)| + |s| + |3 * s - 2 + (a : ℤ)| + 5 ≤ B := by
    intro s hs a ha
    simp only [mem_insert, mem_singleton] at hs
    rw [mem_range] at ha
    dsimp only [B]
    have h1 : |s| ≤ 2 := abs_le.2 ⟨by omega, by omega⟩
    have h2 : |3 * s - 2 + (a : ℤ)| ≤ 12 := abs_le.2 ⟨by omega, by omega⟩
    have h3 : |((s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ)) / 5)| ≤ 6 := by
      have hp : -10 ≤ s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ) /\
          s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ) ≤ 25 := by
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> omega
      exact abs_le.2 ⟨by omega, by omega⟩
    linarith
  let M : ℕ := 5 * q + r
  have hRHS_eq :
      (∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ),
        ∑ a ∈ (range 5).filter (fun a : ℕ => (s * (3 * s + 1) / 2 + (a : ℤ) * s) % 5 = (r : ℤ)),
          ((if Even s then (1 : ℤ) else -1) * -((a : ℤ) * chi a - ((a + 1 : ℕ) : ℤ) * chi (a + 1)) *
            PowerSeries.coeff q (alSShift ((s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ)) / 5) s (3 * s - 2 + (a : ℤ))) +
           5 * (if Even s then (1 : ℤ) else -1) * -(chi a - chi (a + 1)) *
            PowerSeries.coeff q (aldSShift ((s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ)) / 5) s (3 * s - 2 + (a : ℤ))))) =
      (∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ∑ m ∈ Icc (-B) B,
        ∑ a ∈ (range 5).filter (fun a : ℕ => (s * (3 * s + 1) / 2 + (a : ℤ) * s) % 5 = (r : ℤ)),
          ((if Even s then (1 : ℤ) else -1) * -((a : ℤ) * chi a - ((a + 1 : ℕ) : ℤ) * chi (a + 1)) *
            alTermS ((s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ)) / 5) s (3 * s - 2 + (a : ℤ)) m q +
           5 * (if Even s then (1 : ℤ) else -1) * -(chi a - chi (a + 1)) *
            alTermdS ((s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ)) / 5) s (3 * s - 2 + (a : ℤ)) m q)) := by
    refine sum_congr rfl fun s hs => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    have ha' := (mem_filter.1 ha).1
    rw [alSShift_coeff_eq_sum _ _ _ q B (hB_al s hs a ha'),
      aldSShift_coeff_eq_sum _ _ _ q B (hB_al s hs a ha'),
      mul_sum, mul_sum, <- sum_add_distrib]
  rw [hRHS_eq]
  let g : ℕ -> ℤ := fun n =>
    -(if Even n then (1 : ℤ) else -1) *
      if n * (3 * n + 1) / 2 ≤ M /\ n ∣ (M - n * (3 * n + 1) / 2) then
        let k := (M - n * (3 * n + 1) / 2) / n
        (k : ℤ) * chi k - ((k + 1 : ℕ) : ℤ) * chi (k + 1)
      else 0
  have hLHS_g : 2 * (-∑ n ∈ Icc 1 M, (if Even n then (1 : ℤ) else -1) *
        if n * (3 * n + 1) / 2 ≤ M /\ n ∣ (M - n * (3 * n + 1) / 2) then
          let k := (M - n * (3 * n + 1) / 2) / n
          (k : ℤ) * chi k - ((k + 1 : ℕ) : ℤ) * chi (k + 1)
        else 0) =
      (∑ n ∈ Icc 1 M, g n) + (∑ n ∈ Icc 1 M, g n) := by
    rw [<- sum_neg_distrib]
    have : ∀ n ∈ Icc 1 M, -((if Even n then (1 : ℤ) else -1) *
        if n * (3 * n + 1) / 2 ≤ M /\ n ∣ (M - n * (3 * n + 1) / 2) then
          let k := (M - n * (3 * n + 1) / 2) / n
          (k : ℤ) * chi k - ((k + 1 : ℕ) : ℤ) * chi (k + 1)
        else 0) = g n := fun n _ => by dsimp only [g]; ring
    rw [sum_congr rfl this]; ring
  rw [hLHS_g]
  let hTerm : ℤ -> ℤ -> ℤ := fun s m =>
    ∑ a ∈ (range 5).filter (fun a : ℕ => (s * (3 * s + 1) / 2 + (a : ℤ) * s) % 5 = (r : ℤ)),
      ((if Even s then (1 : ℤ) else -1) * -((a : ℤ) * chi a - ((a + 1 : ℕ) : ℤ) * chi (a + 1)) *
        alTermS ((s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ)) / 5) s (3 * s - 2 + (a : ℤ)) m q +
       5 * (if Even s then (1 : ℤ) else -1) * -(chi a - chi (a + 1)) *
        alTermdS ((s * (3 * s + 1) / 2 + (a : ℤ) * s - (r : ℤ)) / 5) s (3 * s - 2 + (a : ℤ)) m q)
  change (∑ n ∈ Icc 1 M, g n) + (∑ n ∈ Icc 1 M, g n) =
    ∑ s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), ∑ m ∈ Icc (-B) B, hTerm s m
  rw [<- Finset.sum_product']
  let P := ({-2, -1, 0, 1, 2} : Finset ℤ) ×ˢ Icc (-B) B
  have hP_split : ∑ p ∈ P, hTerm p.1 p.2 =
      (∑ p ∈ P.filter (fun p => 0 < 5 * p.2 + p.1), hTerm p.1 p.2) +
      (∑ p ∈ P.filter (fun p => 5 * p.2 + p.1 < 0), hTerm p.1 p.2) := by
    rw [<- Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
    symm; refine sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    intro p hp hnot
    have h0 : 5 * p.2 + p.1 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      . exact hnot (mem_union_right _ (mem_filter.2 ⟨hp, hlt⟩))
      . exact hnot (mem_union_left _ (mem_filter.2 ⟨hp, hgt⟩))
    have hs := (mem_product.1 hp).1
    simp only [mem_insert, mem_singleton] at hs
    have hsm : p.1 = 0 /\ p.2 = 0 := by omega
    dsimp only [hTerm]; refine sum_eq_zero fun a _ => ?_
    simp [alTermS, alTermdS, hsm.1, hsm.2]
  rw [hP_split]
  have h5_pent : ∀ s m a : ℤ,
      5 * (5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + a) * m) + (s * (3 * s + 1) / 2 + a * s) =
      (5 * m + s) * (3 * (5 * m + s) + 1) / 2 + a * (5 * m + s) := fun s m a => by
    have h1 := two_mul_pent_div m
    have h2 := two_mul_pent_div s
    have h3 := two_mul_pent_div (5 * m + s)
    have hpoly : (5 * m + s) * (3 * (5 * m + s) + 1) =
        25 * (m * (3 * m + 1)) + s * (3 * s + 1) + 10 * (3 * s - 2) * m := by ring
    linarith
  have hev_5ms : ∀ s m : ℤ, (if Even s then (1 : ℤ) else -1) * (if Even m then (1 : ℤ) else -1) =
      if Even (5 * m + s) then 1 else -1 := fun s m => by
    rcases even_or_odd s with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases even_or_odd m with ⟨v, rfl⟩ | ⟨v, rfl⟩
    . have h1 : Even (u + u) := ⟨u, rfl⟩
      have h2 : Even (v + v) := ⟨v, rfl⟩
      have h3 : Even (5 * (v + v) + (u + u)) := ⟨5 * v + u, by ring⟩
      simp [h1, h2, h3]
    . have h1 : Even (u + u) := ⟨u, rfl⟩
      have h2 : ¬Even (2 * v + 1) := by rintro ⟨t, ht⟩; omega
      have h3 : ¬Even (5 * (2 * v + 1) + (u + u)) := by rintro ⟨t, ht⟩; omega
      simp [h1, h2, h3]
    . have h1 : ¬Even (2 * u + 1) := by rintro ⟨t, ht⟩; omega
      have h2 : Even (v + v) := ⟨v, rfl⟩
      have h3 : ¬Even (5 * (v + v) + (2 * u + 1)) := by rintro ⟨t, ht⟩; omega
      simp [h1, h2, h3]
    . have h1 : ¬Even (2 * u + 1) := by rintro ⟨t, ht⟩; omega
      have h2 : ¬Even (2 * v + 1) := by rintro ⟨t, ht⟩; omega
      have h3 : Even (5 * (2 * v + 1) + (2 * u + 1)) := ⟨5 * v + u + 3, by ring⟩
      simp [h1, h2, h3]
  have hnat_div : ∀ n : ℕ, ((n * (3 * n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * (3 * (n : ℤ) + 1) / 2 := fun n => by
    have h2n := two_mul_pent_div (n : ℤ)
    have hnat2 : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
      rcases Nat.even_or_odd n with ⟨u, hu⟩ | ⟨u, hu⟩
      . rw [hu, show (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) by ring, Nat.mul_div_cancel_left _ (by omega)]
      . rw [hu, show (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) by ring, Nat.mul_div_cancel_left _ (by omega)]
    have hnat2Z : 2 * ((n * (3 * n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * (3 * (n : ℤ) + 1) := by exact_mod_cast hnat2
    linarith
  have hg_eq_hTerm : ∀ (n : ℕ) (s m : ℤ), 1 ≤ n -> (n : ℤ) = 5 * m + s -> g n = hTerm s m := fun n s m hn1 hn_eq => by
    have hd_pos : 0 < 5 * m + s := by omega
    have hcalc : ∀ b ∈ range 5,
        (s * (3 * s + 1) / 2 + (b : ℤ) * s) % 5 = (r : ℤ) ->
        5 * (((s * (3 * s + 1) / 2 + (b : ℤ) * s - (r : ℤ)) / 5) +
          5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + (b : ℤ)) * m) =
        (n : ℤ) * (3 * (n : ℤ) + 1) / 2 + (b : ℤ) * (n : ℤ) - (r : ℤ) := fun b _ hbr => by
      have h5b := h5_pent s m b; rw [<- hn_eq] at h5b
      have hdivq : 5 * ((s * (3 * s + 1) / 2 + (b : ℤ) * s - (r : ℤ)) / 5) =
          s * (3 * s + 1) / 2 + (b : ℤ) * s - (r : ℤ) := by omega
      linarith
    by_cases hcond : n * (3 * n + 1) / 2 ≤ M /\ n ∣ (M - n * (3 * n + 1) / 2)
    . dsimp only [g]; rw [if_pos hcond]
      set k := (M - n * (3 * n + 1) / 2) / n
      have hk_eq : (n : ℤ) * (3 * (n : ℤ) + 1) / 2 + (k : ℤ) * (n : ℤ) = (M : ℤ) := by
        have hnk : n * k = M - n * (3 * n + 1) / 2 := Nat.mul_div_cancel' hcond.2
        have hnkZ : (n : ℤ) * (k : ℤ) = (M : ℤ) - ((n * (3 * n + 1) / 2 : ℕ) : ℤ) := by omega
        rw [hnat_div n] at hnkZ; linarith
      have hdiv5 : (k : ℤ) = 5 * ((k / 5 : ℕ) : ℤ) + ((k % 5 : ℕ) : ℤ) := by omega
      have ha0_mod : (s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s) % 5 = (r : ℤ) := by
        have h5k := h5_pent s m ((k % 5 : ℕ) : ℤ); rw [<- hn_eq] at h5k
        have h5mul : (M : ℤ) - (s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s) =
            5 * (5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + ((k % 5 : ℕ) : ℤ)) * m + ((k / 5 : ℕ) : ℤ) * (n : ℤ)) := by
          linear_combination -hk_eq - h5k + (n : ℤ) * hdiv5
        have hmod0 : ((M : ℤ) - (s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s)) % 5 = 0 := by rw [h5mul]; omega
        dsimp [M] at hmod0; omega
      have ha0_mem : k % 5 ∈ (range 5).filter (fun b : ℕ => (s * (3 * s + 1) / 2 + (b : ℤ) * s) % 5 = (r : ℤ)) :=
        mem_filter.2 ⟨mem_range.2 (Nat.mod_lt k (by omega)), ha0_mod⟩
      dsimp only [hTerm]; rw [<- Finset.add_sum_erase _ _ ha0_mem]
      have hrest : ∑ b ∈ ((range 5).filter (fun b : ℕ => (s * (3 * s + 1) / 2 + (b : ℤ) * s) % 5 = (r : ℤ))).erase (k % 5),
          ((if Even s then (1 : ℤ) else -1) * -((b : ℤ) * chi b - ((b + 1 : ℕ) : ℤ) * chi (b + 1)) *
            alTermS ((s * (3 * s + 1) / 2 + (b : ℤ) * s - (r : ℤ)) / 5) s (3 * s - 2 + (b : ℤ)) m q +
           5 * (if Even s then (1 : ℤ) else -1) * -(chi b - chi (b + 1)) *
            alTermdS ((s * (3 * s + 1) / 2 + (b : ℤ) * s - (r : ℤ)) / 5) s (3 * s - 2 + (b : ℤ)) m q) = 0 := by
        refine sum_eq_zero fun b hb => ?_
        have hbne : b ≠ k % 5 := (Finset.mem_erase.1 hb).1
        have hbf := mem_filter.1 (Finset.mem_erase.1 hb).2
        have hb5 : b < 5 := mem_range.1 hbf.1
        have h5bb := hcalc b hbf.1 hbf.2
        have hnotdvd : ¬((n : ℤ) ∣ (q : ℤ) - (((s * (3 * s + 1) / 2 + (b : ℤ) * s - (r : ℤ)) / 5) +
            5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + (b : ℤ)) * m)) := by
          rintro ⟨j, hj⟩
          have h5j : 5 * (n : ℤ) * j = ((k : ℤ) - (b : ℤ)) * (n : ℤ) := by
            dsimp [M] at hk_eq; linear_combination -5 * hj - hk_eq - h5bb
          have : 5 * j = (k : ℤ) - (b : ℤ) := mul_right_cancel₀ (by omega : (n : ℤ) ≠ 0) (by linarith)
          omega
        set sgn_s : ℤ := if Even s then 1 else -1
        dsimp only [alTermS, alTermdS]
        rw [if_neg (by omega : ¬(s = 0 /\ m = 0)), if_neg (by omega : ¬(s = 0 /\ m = 0)),
          if_pos hd_pos, if_neg (abs_ne_zero.2 (by omega) : ¬|5 * m + s| = 0), abs_of_pos hd_pos, <- hn_eq,
          if_neg (fun h => hnotdvd h.2), if_neg (fun h => hnotdvd h.2)]; ring
      rw [hrest, add_zero]
      have h5k0 := hcalc (k % 5) (mem_range.2 (Nat.mod_lt k (by omega))) ha0_mod
      have hdiff : (q : ℤ) - (((s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s - (r : ℤ)) / 5) +
          5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + ((k % 5 : ℕ) : ℤ)) * m) =
          ((k / 5 : ℕ) : ℤ) * (n : ℤ) := by
        have h5d : 5 * ((q : ℤ) - (((s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s - (r : ℤ)) / 5) +
            5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + ((k % 5 : ℕ) : ℤ)) * m)) =
            5 * (((k / 5 : ℕ) : ℤ) * (n : ℤ)) := by
          dsimp [M] at hk_eq; linear_combination -hk_eq - h5k0 + (n : ℤ) * hdiv5
        omega
      have hevn : (if Even n then (1 : ℤ) else -1) = (if Even s then (1 : ℤ) else -1) * (if Even m then (1 : ℤ) else -1) := by
        rw [hev_5ms s m, <- hn_eq]
        by_cases he : Even n
        . have heZ : Even (n : ℤ) := (Int.even_coe_nat n).2 he; simp [he, heZ]
        . have heZ : ¬Even (n : ℤ) := by rwa [Int.even_coe_nat]
          simp [he, heZ]
      rw [hevn]
      set sgn_s : ℤ := if Even s then 1 else -1
      set sgn_m : ℤ := if Even m then 1 else -1
      dsimp only [alTermS, alTermdS]
      rw [if_neg (by omega : ¬(s = 0 /\ m = 0)), if_neg (by omega : ¬(s = 0 /\ m = 0)),
        if_pos hd_pos, if_neg (abs_ne_zero.2 (by omega) : ¬|5 * m + s| = 0), abs_of_pos hd_pos, <- hn_eq]
      have hleS : ((s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s - (r : ℤ)) / 5) +
          5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + ((k % 5 : ℕ) : ℤ)) * m ≤ (q : ℤ) := by
        have : 0 ≤ ((k / 5 : ℕ) : ℤ) * (n : ℤ) := mul_nonneg (natCast_nonneg _) (natCast_nonneg _)
        linarith
      have hdvdS : (n : ℤ) ∣ (q : ℤ) - (((s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s - (r : ℤ)) / 5) +
          5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + ((k % 5 : ℕ) : ℤ)) * m) := ⟨(k / 5 : ℕ), by linarith⟩
      rw [if_pos ⟨hleS, hdvdS⟩]
      have htermD : (if ((s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s - (r : ℤ)) / 5) +
            5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + ((k % 5 : ℕ) : ℤ)) * m + (n : ℤ) ≤ (q : ℤ) /\
            (n : ℤ) ∣ (q : ℤ) - (((s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s - (r : ℤ)) / 5) +
              5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + ((k % 5 : ℕ) : ℤ)) * m) then
            sgn_m * (((q : ℤ) - (((s * (3 * s + 1) / 2 + ((k % 5 : ℕ) : ℤ) * s - (r : ℤ)) / 5) +
              5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + ((k % 5 : ℕ) : ℤ)) * m)) / (n : ℤ))
          else 0) = sgn_m * ((k / 5 : ℕ) : ℤ) := by
        by_cases hj0 : k / 5 = 0
        . rw [if_neg (fun h => by rw [hj0, Nat.cast_zero, zero_mul] at hdiff; linarith [h.1]), hj0, Nat.cast_zero, mul_zero]
        . have hge1 : (n : ℤ) ≤ ((k / 5 : ℕ) : ℤ) * (n : ℤ) := by
            have h1N : 1 ≤ k / 5 := Nat.pos_of_ne_zero hj0
            have h1 : (1 : ℤ) ≤ ((k / 5 : ℕ) : ℤ) := by exact_mod_cast h1N
            have := mul_le_mul_of_nonneg_right h1 (natCast_nonneg n); linarith
          rw [if_pos ⟨by linarith, hdvdS⟩, hdiff, Int.mul_ediv_cancel _ (by exact_mod_cast (by omega : n ≠ 0))]
      rw [htermD, hchi_per k, show chi (k + 1) = chi (k % 5 + 1) by rw [hchi_per (k + 1), hchi_per (k % 5 + 1)]; congr 1; omega]
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
        show ((k % 5 + 1 : ℕ) : ℤ) = ((k % 5 : ℕ) : ℤ) + 1 by push_cast; ring, hdiv5]
      dsimp only [sgn_m]; ring
    . dsimp only [g, hTerm]; rw [if_neg hcond, mul_zero]; symm
      refine sum_eq_zero fun b hb => ?_
      have hbf := mem_filter.1 hb
      have h5bb := hcalc b hbf.1 hbf.2
      have hbad : ¬(((s * (3 * s + 1) / 2 + (b : ℤ) * s - (r : ℤ)) / 5) +
            5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + (b : ℤ)) * m ≤ (q : ℤ) /\
          (n : ℤ) ∣ (q : ℤ) - (((s * (3 * s + 1) / 2 + (b : ℤ) * s - (r : ℤ)) / 5) +
            5 * (m * (3 * m + 1) / 2) + (3 * s - 2 + (b : ℤ)) * m)) := by
        rintro ⟨hle, ⟨j, hj⟩⟩
        have hj0 : 0 ≤ j := nonneg_of_mul_nonneg_right (by linarith) (by omega : (0 : ℤ) < (n : ℤ))
        have hMj : (M : ℤ) - ((n * (3 * n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * (5 * j + (b : ℤ)) := by
          rw [hnat_div n]; dsimp [M]; linear_combination 5 * hj + h5bb
        have hprod_nn : 0 ≤ (n : ℤ) * (5 * j + (b : ℤ)) := mul_nonneg (natCast_nonneg n) (by omega)
        have hleN : n * (3 * n + 1) / 2 ≤ M := by omega
        have hdvdN : n ∣ (M - n * (3 * n + 1) / 2) := by
          refine ⟨(5 * j + (b : ℤ)).toNat, ?_⟩
          have hZ : ((M - n * (3 * n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * (((5 * j + (b : ℤ)).toNat : ℕ) : ℤ) := by
            rw [Int.toNat_of_nonneg (by omega), Int.ofNat_sub hleN]; exact hMj
          exact_mod_cast hZ
        exact hcond ⟨hleN, hdvdN⟩
      set sgn_s : ℤ := if Even s then 1 else -1
      dsimp only [alTermS, alTermdS]
      rw [if_neg (by omega : ¬(s = 0 /\ m = 0)), if_neg (by omega : ¬(s = 0 /\ m = 0)),
        if_pos hd_pos, if_neg (abs_ne_zero.2 (by omega) : ¬|5 * m + s| = 0), abs_of_pos hd_pos, <- hn_eq,
        if_neg hbad, if_neg (fun h => hbad ⟨by linarith [h.1], h.2⟩)]; ring
  have hbi_pos : ∑ n ∈ Icc 1 M, g n = ∑ p ∈ P.filter (fun p => 0 < 5 * p.2 + p.1), hTerm p.1 p.2 := by
    refine Finset.sum_bij_ne_zero (fun n _ _ => ((((n + 2) % 5 : ℕ) : ℤ) - 2, (((n + 2) / 5 : ℕ) : ℤ))) ?_ ?_ ?_ ?_
    . intro n hn _
      have h1 := (mem_Icc.1 hn).1; have h2 := (mem_Icc.1 hn).2
      have hmod := Nat.mod_lt (n + 2) (by omega : 0 < 5)
      have hdiv : 5 * ((n + 2) / 5) + (n + 2) % 5 = n + 2 := Nat.div_add_mod (n + 2) 5
      refine mem_filter.2 ⟨mem_product.2 ⟨?_, mem_Icc.2 ⟨by dsimp [B]; omega, by dsimp [B, M] at h2 ⊢; omega⟩⟩, by omega⟩
      simp only [mem_insert, mem_singleton]; omega
    . intro n1 _ _ n2 _ _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2; omega
    . intro p hp hne
      have hmem := mem_filter.1 hp
      have hs := (mem_product.1 hmem.1).1
      simp only [mem_insert, mem_singleton] at hs
      have hd_pos : 0 < 5 * p.2 + p.1 := hmem.2
      set n : ℕ := (5 * p.2 + p.1).toNat
      have hn_eq : (n : ℤ) = 5 * p.2 + p.1 := Int.toNat_of_nonneg (by omega)
      have hn_pos : 1 ≤ n := by omega
      have hEq : g n = hTerm p.1 p.2 := hg_eq_hTerm n p.1 p.2 hn_pos hn_eq
      have hgn_ne : g n ≠ 0 := by rw [hEq]; exact hne
      have hnleM : n * (3 * n + 1) / 2 ≤ M := by
        by_contra hlt; apply hgn_ne; dsimp only [g]
        rw [if_neg (fun h : n * (3 * n + 1) / 2 ≤ M /\ n ∣ M - n * (3 * n + 1) / 2 => hlt h.1), mul_zero]
      have hnM : n ≤ M := by
        have h2n : 2 * n ≤ n * (3 * n + 1) := by nlinarith
        omega
      have hpair_eq : p = ((((n + 2) % 5 : ℕ) : ℤ) - 2, (((n + 2) / 5 : ℕ) : ℤ)) := by
        ext <;> dsimp <;> omega
      exact ⟨n, mem_Icc.2 ⟨hn_pos, hnM⟩, hgn_ne, hpair_eq.symm⟩
    . intro n hn _
      exact hg_eq_hTerm n ((((n + 2) % 5 : ℕ) : ℤ) - 2) (((n + 2) / 5 : ℕ) : ℤ)
        (mem_Icc.1 hn).1 (by omega)
  have hbi_neg : ∑ n ∈ Icc 1 M, g n = ∑ p ∈ P.filter (fun p => 5 * p.2 + p.1 < 0), hTerm p.1 p.2 := by
    rw [hbi_pos]
    refine sum_bij (fun p _ => (-p.1, -p.2)) ?_ ?_ ?_ ?_
    . intro p hp
      have hmem := mem_filter.1 hp
      have hp1 := (mem_product.1 hmem.1).1; have hp2 := (mem_product.1 hmem.1).2
      simp only [mem_insert, mem_singleton] at hp1
      rw [mem_Icc] at hp2
      refine mem_filter.2 ⟨mem_product.2 ⟨?_, mem_Icc.2 ⟨by omega, by omega⟩⟩, by omega⟩
      simp only [mem_insert, mem_singleton]; omega
    . intro p1 _ p2 _ h
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp at h1 h2; ext <;> omega
    . intro p hp
      have hmem := mem_filter.1 hp
      have hp1 := (mem_product.1 hmem.1).1; have hp2 := (mem_product.1 hmem.1).2
      simp only [mem_insert, mem_singleton] at hp1
      rw [mem_Icc] at hp2
      refine ⟨(-p.1, -p.2), mem_filter.2 ⟨mem_product.2 ⟨?_, mem_Icc.2 ⟨by omega, by omega⟩⟩, by omega⟩, by ext <;> dsimp <;> ring⟩
      simp only [mem_insert, mem_singleton]; omega
    . intro p hp
      have hd_pos : 0 < 5 * p.2 + p.1 := (mem_filter.1 hp).2
      have hd_neg : 5 * (-p.2) + (-p.1) < 0 := by omega
      dsimp only [hTerm]
      refine sum_bij (fun a _ => 4 - a) ?_ ?_ ?_ ?_
      . intro a ha
        have hbf := mem_filter.1 ha; have ha5 := mem_range.1 hbf.1
        refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
        have h1 := two_mul_pent_div p.1; have h2 := two_mul_pent_div (-p.1)
        have hpent : (-p.1) * (3 * (-p.1) + 1) / 2 = p.1 * (3 * p.1 + 1) / 2 - p.1 := by
          have : (-p.1) * (3 * (-p.1) + 1) = p.1 * (3 * p.1 + 1) - 2 * p.1 := by ring
          omega
        rw [hpent, show ((4 - a : ℕ) : ℤ) = 4 - (a : ℤ) by omega,
          show p.1 * (3 * p.1 + 1) / 2 - p.1 + (4 - (a : ℤ)) * (-p.1) =
            (p.1 * (3 * p.1 + 1) / 2 + (a : ℤ) * p.1) + 5 * (-p.1) by ring,
          Int.add_mul_emod_self_left, hbf.2]
      . intro a1 ha1 a2 ha2 h
        have h1 := mem_range.1 (mem_filter.1 ha1).1
        have h2 := mem_range.1 (mem_filter.1 ha2).1; omega
      . intro a ha
        have hbf := mem_filter.1 ha; have ha5 := mem_range.1 hbf.1
        refine ⟨4 - a, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega⟩
        have h1 := two_mul_pent_div p.1; have h2 := two_mul_pent_div (-p.1)
        have hpent : (-p.1) * (3 * (-p.1) + 1) / 2 = p.1 * (3 * p.1 + 1) / 2 - p.1 := by
          have : (-p.1) * (3 * (-p.1) + 1) = p.1 * (3 * p.1 + 1) - 2 * p.1 := by ring
          omega
        have hbf2 := hbf.2
        rw [hpent] at hbf2
        rw [show ((4 - a : ℕ) : ℤ) = 4 - (a : ℤ) by omega]
        have : p.1 * (3 * p.1 + 1) / 2 + (4 - (a : ℤ)) * p.1 =
            (p.1 * (3 * p.1 + 1) / 2 - p.1 + (a : ℤ) * (-p.1)) + 5 * p.1 := by ring
        rw [this, Int.add_mul_emod_self_left]; exact hbf2
      . intro a ha
        have hbf := mem_filter.1 ha; have ha5 := mem_range.1 hbf.1
        have ⟨hca1, hca2⟩ := hchi_anti a ha5
        have hchi4 : chi (4 - a) = -chi (a + 1) := by rw [hca1, <- hchi_per (a + 1)]
        have hchi5 : chi (4 - a + 1) = -chi a := by
          rw [show 4 - a + 1 = 5 - a by omega, hchi_per (5 - a), hca2]
        have hev_s : Even (-p.1) ↔ Even p.1 := even_neg
        have hev_m : Even (-p.2) ↔ Even p.2 := even_neg
        have hpent_s : (-p.1) * (3 * (-p.1) + 1) / 2 = p.1 * (3 * p.1 + 1) / 2 - p.1 := by
          have h1 := two_mul_pent_div p.1; have h2 := two_mul_pent_div (-p.1)
          have : (-p.1) * (3 * (-p.1) + 1) = p.1 * (3 * p.1 + 1) - 2 * p.1 := by ring
          omega
        have hpent_m : (-p.2) * (3 * (-p.2) + 1) / 2 = p.2 * (3 * p.2 + 1) / 2 - p.2 := by
          have h1 := two_mul_pent_div p.2; have h2 := two_mul_pent_div (-p.2)
          have : (-p.2) * (3 * (-p.2) + 1) = p.2 * (3 * p.2 + 1) - 2 * p.2 := by ring
          omega
        set d : ℤ := 5 * p.2 + p.1
        set b1 : ℤ := ((p.1 * (3 * p.1 + 1) / 2 + (a : ℤ) * p.1 - (r : ℤ)) / 5) +
            5 * (p.2 * (3 * p.2 + 1) / 2) + (3 * p.1 - 2 + (a : ℤ)) * p.2
        have hb_rel : (((-p.1) * (3 * (-p.1) + 1) / 2 + ((4 - a : ℕ) : ℤ) * (-p.1) - (r : ℤ)) / 5) +
              5 * ((-p.2) * (3 * (-p.2) + 1) / 2) + (3 * (-p.1) - 2 + ((4 - a : ℕ) : ℤ)) * (-p.2) =
            b1 - d := by
          have hq2 : ((-p.1) * (3 * (-p.1) + 1) / 2 + ((4 - a : ℕ) : ℤ) * (-p.1) - (r : ℤ)) / 5 =
              ((p.1 * (3 * p.1 + 1) / 2 + (a : ℤ) * p.1 - (r : ℤ)) / 5) - p.1 := by
            have hnum : (-p.1) * (3 * (-p.1) + 1) / 2 + ((4 - a : ℕ) : ℤ) * (-p.1) - (r : ℤ) =
                (p.1 * (3 * p.1 + 1) / 2 + (a : ℤ) * p.1 - (r : ℤ)) + 5 * (-p.1) := by
              rw [hpent_s, show ((4 - a : ℕ) : ℤ) = 4 - (a : ℤ) by omega]; ring
            rw [hnum, Int.add_mul_ediv_left _ _ (by norm_num)]; ring
          rw [hq2, hpent_m, show ((4 - a : ℕ) : ℤ) = 4 - (a : ℤ) by omega]
          dsimp only [b1, d]; ring
        have hsgn_eq : (if Even (-p.1) then (1 : ℤ) else -1) = (if Even p.1 then 1 else -1) := by
          by_cases h : Even p.1 <;> simp [h, hev_s]
        have hm_eq : (if Even (-p.2) then (1 : ℤ) else -1) = (if Even p.2 then 1 else -1) := by
          by_cases h : Even p.2 <;> simp [h, hev_m]
        rw [hsgn_eq]
        set sgn1 : ℤ := if Even p.1 then 1 else -1
        dsimp only [alTermS, alTermdS]
        rw [if_neg (by omega : ¬(p.1 = 0 /\ p.2 = 0)), if_neg (by omega : ¬(p.1 = 0 /\ p.2 = 0)),
          if_neg (by omega : ¬(-p.1 = 0 /\ -p.2 = 0)), if_neg (by omega : ¬(-p.1 = 0 /\ -p.2 = 0)),
          if_pos hd_pos, if_neg (by omega : ¬(0 < 5 * (-p.2) + (-p.1))),
          if_neg (abs_ne_zero.2 (by omega) : ¬|5 * p.2 + p.1| = 0),
          if_neg (abs_ne_zero.2 (by omega) : ¬|5 * (-p.2) + (-p.1)| = 0),
          abs_of_pos hd_pos, abs_of_neg hd_neg,
          show -(5 * (-p.2) + (-p.1)) = d by dsimp [d]; ring, hb_rel, hm_eq]
        set sgn2 : ℤ := if Even p.2 then 1 else -1
        change sgn1 * -((a : ℤ) * chi a - ((a + 1 : ℕ) : ℤ) * chi (a + 1)) *
              (if b1 ≤ (q : ℤ) /\ d ∣ (q : ℤ) - b1 then sgn2 else 0) +
            5 * sgn1 * -(chi a - chi (a + 1)) *
              (if b1 + d ≤ (q : ℤ) /\ d ∣ (q : ℤ) - b1 then sgn2 * (((q : ℤ) - b1) / d) else 0) =
            sgn1 * -(((4 - a : ℕ) : ℤ) * chi (4 - a) - ((4 - a + 1 : ℕ) : ℤ) * chi (4 - a + 1)) *
              (if (b1 - d) + d ≤ (q : ℤ) /\ d ∣ (q : ℤ) - (b1 - d) then -sgn2 else 0) +
            5 * sgn1 * -(chi (4 - a) - chi (4 - a + 1)) *
              (if (b1 - d) + d ≤ (q : ℤ) /\ d ∣ (q : ℤ) - (b1 - d) then sgn2 * (((q : ℤ) - (b1 - d)) / d) else 0)
        rw [hchi4, hchi5, sub_add_cancel]
        have hdvd_iff : d ∣ (q : ℤ) - (b1 - d) ↔ d ∣ (q : ℤ) - b1 := by
          rw [show (q : ℤ) - (b1 - d) = ((q : ℤ) - b1) + d by ring]; exact dvd_add_self_right
        by_cases hc : b1 ≤ (q : ℤ) /\ d ∣ (q : ℤ) - b1
        . have hda : (if b1 + d ≤ (q : ℤ) /\ d ∣ (q : ℤ) - b1 then sgn2 * (((q : ℤ) - b1) / d) else 0) =
              sgn2 * (((q : ℤ) - b1) / d) := by
            by_cases hq : b1 = (q : ℤ)
            . rw [if_neg (fun h => by linarith [h.1]), hq, sub_self, Int.zero_ediv, mul_zero]
            . rcases hc.2 with ⟨j, hj⟩
              have hlt : b1 < (q : ℤ) := lt_of_le_of_ne hc.1 hq
              have hj1 : 1 ≤ j := by
                by_contra h
                have : j ≤ 0 := by omega
                have : d * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
                linarith
              have hdj : d ≤ d * j := by
                have := mul_le_mul_of_nonneg_left hj1 (by omega : 0 ≤ d); linarith
              rw [if_pos ⟨by linarith, hc.2⟩]
          rw [hda, if_pos hc, if_pos ⟨hc.1, hdvd_iff.2 hc.2⟩, if_pos ⟨hc.1, hdvd_iff.2 hc.2⟩]
          have hdiv : ((q : ℤ) - (b1 - d)) / d = ((q : ℤ) - b1) / d + 1 := by
            rw [show (q : ℤ) - (b1 - d) = ((q : ℤ) - b1) + d by ring, Int.add_ediv_of_dvd_right dvd_rfl,
              Int.ediv_self (by omega)]
          rw [hdiv, show ((4 - a : ℕ) : ℤ) = 4 - (a : ℤ) by omega, show ((4 - a + 1 : ℕ) : ℤ) = 5 - (a : ℤ) by omega]
          push_cast; ring
        . rw [if_neg hc, if_neg (fun h => hc ⟨by linarith [h.1], h.2⟩),
            if_neg (fun h => hc ⟨h.1, hdvd_iff.1 h.2⟩), if_neg (fun h => hc ⟨h.1, hdvd_iff.1 h.2⟩)]; ring
  exact congrArg₂ (· + ·) hbi_pos hbi_neg
private lemma chi1_anti (a : ℕ) (ha : a < 5) :
    chi1 (4 - a) = -chi1 ((a + 1) % 5) /\ chi1 ((5 - a) % 5) = -chi1 a := by
  have h : a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma chi2_anti (a : ℕ) (ha : a < 5) :
    chi2 (4 - a) = -chi2 ((a + 1) % 5) /\ chi2 ((5 - a) % 5) = -chi2 a := by
  have h : a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
private lemma alSShift_pos_eq (k : ℕ) (s w : ℤ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hw_lo : -5 ≤ w) (hw_hi : w ≤ 10 - s) :
    alSShift (k : ℤ) s w = X ^ k * alS s w := by
  rw [alS, X_pow_mul_alSShift k 0 s w (al_nonneg_cond s w hs0 hs2 hw_lo hw_hi).1, zero_add]
private lemma aldSShift_pos_eq (k : ℕ) (s w : ℤ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (hw_lo : -5 ≤ w) (hw_hi : w ≤ 10 - s) :
    aldSShift (k : ℤ) s w = X ^ k * aldS s w := by
  rw [aldS, X_pow_mul_aldSShift k 0 s w (al_nonneg_cond s w hs0 hs2 hw_lo hw_hi).2, zero_add]
private lemma aldSShift_pair_eq_G (k : ℕ) (s w : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hw_lo : -5 ≤ w) (hw_hi : w ≤ 10 - s) :
    aldSShift ((k : ℤ) - s) s (w - 5) + aldSShift (k : ℤ) s w = X ^ k * alG s w := by
  have hsh := aldSShift_sub_shift ((k : ℤ) - s) s (w - 5) (Or.inr (by intro ⟨t, ht⟩; omega))
  rw [sub_add_cancel, sub_add_cancel] at hsh
  have h1 : aldSShift ((k : ℤ) - s) s (w - 5) = aldSShift (k : ℤ) s w + alSShift (k : ℤ) s w := by
    linear_combination hsh
  rw [h1, aldSShift_pos_eq k s w (by omega) hs2 hw_lo hw_hi,
    alSShift_pos_eq k s w (by omega) hs2 hw_lo hw_hi, alG]
  ring
private lemma alS0_zero : alS 0 0 = 0 := by
  have h := alSShift_neg 0 0 0 (Or.inl rfl)
  simp only [neg_zero, add_zero] at h
  exact psZ_nsmul_cancel (by norm_num : (2 : ℤ) ≠ 0) (by
    change PowerSeries.C (2 : ℤ) * alSShift 0 0 0 = PowerSeries.C (2 : ℤ) * 0
    simp only [map_ofNat, mul_zero]; linear_combination h)
theorem two_mul_dissect5_ER1Z :
    2 * dissect5 0 ER1Z =
      -(3 * alS 0 1) + 3 * alS 0 2 + 3 * X * alS 1 4 + 3 * X ^ 3 * alS 2 8 +
      5 * alG0 2 - 5 * alG0 1 + 5 * X * alG 1 4 + 5 * X ^ 3 * alG 2 8 /\
    2 * dissect5 1 ER1Z = -(3 * X * alS 1 5) - 5 * X * alG 1 5 /\
    2 * dissect5 2 ER1Z = 3 * alS 1 1 - 3 * X * alS 2 4 - 5 * alG 1 1 + 5 * X * alG 2 4 /\
    2 * dissect5 3 ER1Z = -(3 * alS 1 2) - 3 * X ^ 2 * alS 2 7 + 5 * alG 1 2 - 5 * X ^ 2 * alG 2 7 /\
    2 * dissect5 4 ER1Z = 3 * X * alS 2 5 - 5 * X * alG 2 5 := by
  have hgen := two_mul_dissect5_ER_chi chi1 chi1_mod5 chi1_anti ER1Z ER1Z_ER2Z_coeff.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  . rw [hgen 0 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_zero]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 0) = {0} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 0) = {1} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 0) = {0, 1, 2, 3, 4} := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 0) = {3} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 0) = {4} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true, or_self]
    norm_num [chi1]
    rw [alSShift_neg 1 2 (-8) (Or.inr (by norm_num)), alSShift_neg 0 1 (-4) (Or.inr (by norm_num)), aldSShift_neg 1 2 (-8), aldSShift_neg 0 1 (-4),
      show alSShift 0 0 (-2) = -alSShift 0 0 2 from by simpa using alSShift_neg 0 0 (-2) (Or.inl rfl),
      show alSShift 0 0 (-1) = -alSShift 0 0 1 from by simpa using alSShift_neg 0 0 (-1) (Or.inl rfl)]
    norm_num
    have hS2 : alSShift 3 2 8 = X ^ 3 * alS 2 8 :=
      alSShift_pos_eq 3 2 8 (by omega) (by omega) (by omega) (by omega)
    have hS1 : alSShift 1 1 4 = X * alS 1 4 := by
      simpa [pow_one] using alSShift_pos_eq 1 1 4 (by omega) (by omega) (by omega) (by omega)
    have hG2 : aldSShift 1 2 3 + aldSShift 3 2 8 = X ^ 3 * alG 2 8 := by
      simpa using aldSShift_pair_eq_G 3 2 8 (by omega) (by omega) (by omega) (by omega)
    have hG1 : aldSShift 0 1 (-1) + aldSShift 1 1 4 = X * alG 1 4 := by
      simpa [pow_one] using aldSShift_pair_eq_G 1 1 4 (by omega) (by omega) (by omega) (by omega)
    dsimp only [alS, aldS, alG0]
    rw [hS2, hS1]; dsimp only [alS]
    linear_combination 5 * hG2 + 5 * hG1
  . rw [hgen 1 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_one]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 1) = {2} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 1) = {0} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 1) = ∅ := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 1) = {4} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 1) = {2} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_singleton, sum_empty]
    norm_num [chi1]
    rw [alSShift_neg 0 1 (-5) (Or.inr (by norm_num)), aldSShift_neg 0 1 (-5)]
    norm_num
    have hS : alSShift 1 1 5 = X * alS 1 5 := by
      simpa [pow_one] using alSShift_pos_eq 1 1 5 (by omega) (by omega) (by omega) (by omega)
    have hG : aldSShift 0 1 0 + aldSShift 1 1 5 = X * alG 1 5 := by
      simpa [pow_one] using aldSShift_pair_eq_G 1 1 5 (by omega) (by omega) (by omega) (by omega)
    rw [hS]; linear_combination -5 * hG
  . rw [hgen 2 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_ofNat]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 2) = {4} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 2) = {4} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 2) = ∅ := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 2) = {0} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 2) = {0} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_singleton, sum_empty]
    norm_num [chi1]
    rw [alSShift_neg (-1) 2 (-4) (Or.inr (by norm_num)), alSShift_neg (-1) 1 (-1) (Or.inr (by norm_num)), aldSShift_neg (-1) 2 (-4), aldSShift_neg (-1) 1 (-1)]
    norm_num
    have hS2 : alSShift 1 2 4 = X * alS 2 4 := by
      simpa [pow_one] using alSShift_pos_eq 1 2 4 (by omega) (by omega) (by omega) (by omega)
    have hG1 : aldSShift (-1) 1 (-4) + aldSShift 0 1 1 = alG 1 1 := by
      simpa using aldSShift_pair_eq_G 0 1 1 (by omega) (by omega) (by omega) (by omega)
    have hG2 : aldSShift (-1) 2 (-1) + aldSShift 1 2 4 = X * alG 2 4 := by
      simpa [pow_one] using aldSShift_pair_eq_G 1 2 4 (by omega) (by omega) (by omega) (by omega)
    rw [hS2]; dsimp only [alS]
    linear_combination -5 * hG1 + 5 * hG2
  . rw [hgen 3 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_ofNat]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 3) = {1} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 3) = {3} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 3) = ∅ := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 3) = {1} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 3) = {3} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_singleton, sum_empty]
    norm_num [chi1]
    rw [alSShift_neg 0 2 (-7) (Or.inr (by norm_num)), alSShift_neg (-1) 1 (-2) (Or.inr (by norm_num)), aldSShift_neg 0 2 (-7), aldSShift_neg (-1) 1 (-2)]
    norm_num
    have hS2 : alSShift 2 2 7 = X ^ 2 * alS 2 7 :=
      alSShift_pos_eq 2 2 7 (by omega) (by omega) (by omega) (by omega)
    have hG1 : aldSShift (-1) 1 (-3) + aldSShift 0 1 2 = alG 1 2 := by
      simpa using aldSShift_pair_eq_G 0 1 2 (by omega) (by omega) (by omega) (by omega)
    have hG2 : aldSShift 0 2 2 + aldSShift 2 2 7 = X ^ 2 * alG 2 7 := by
      simpa using aldSShift_pair_eq_G 2 2 7 (by omega) (by omega) (by omega) (by omega)
    rw [hS2]; dsimp only [alS]
    linear_combination 5 * hG1 - 5 * hG2
  . rw [hgen 4 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_ofNat]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 4) = {3} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 4) = {2} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 4) = ∅ := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 4) = {2} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 4) = {1} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_singleton, sum_empty]
    norm_num [chi1]
    rw [alSShift_neg (-1) 2 (-5) (Or.inr (by norm_num)), aldSShift_neg (-1) 2 (-5)]
    norm_num
    have hS2 : alSShift 1 2 5 = X * alS 2 5 := by
      simpa [pow_one] using alSShift_pos_eq 1 2 5 (by omega) (by omega) (by omega) (by omega)
    have hG2 : aldSShift (-1) 2 0 + aldSShift 1 2 5 = X * alG 2 5 := by
      simpa [pow_one] using aldSShift_pair_eq_G 1 2 5 (by omega) (by omega) (by omega) (by omega)
    rw [hS2]; linear_combination -5 * hG2
theorem two_mul_dissect5_ER2Z :
    2 * dissect5 0 ER2Z =
      alS 0 1 - X * alS 1 4 + 5 * alG0 1 - 10 * aldS 0 0 - 5 * X * alG 1 4 /\
    2 * dissect5 1 ER2Z = -(10 * X ^ 2 * alG 2 6) /\
    2 * dissect5 2 ER2Z = 0 /\
    2 * dissect5 3 ER2Z = alS 1 2 + X ^ 2 * alS 2 7 - 5 * alG 1 2 + 5 * X ^ 2 * alG 2 7 /\
    2 * dissect5 4 ER2Z = -(X * alS 2 5) + 5 * X * alG 2 5 + 10 * alG 1 3 := by
  have hgen := two_mul_dissect5_ER_chi chi2 chi2_mod5 chi2_anti ER2Z ER1Z_ER2Z_coeff.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  . rw [hgen 0 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_zero]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 0) = {0} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 0) = {1} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 0) = {0, 1, 2, 3, 4} := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 0) = {3} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 0) = {4} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      Nat.reduceEqDiff, not_false_eq_true, or_self]
    norm_num [chi2]
    rw [alSShift_neg 0 1 (-4) (Or.inr (by norm_num)), aldSShift_neg 0 1 (-4),
      show alSShift 0 0 (-1) = -alSShift 0 0 1 from by simpa using alSShift_neg 0 0 (-1) (Or.inl rfl),
      show alSShift 0 0 0 = 0 from alS0_zero]
    norm_num
    have hS1 : alSShift 1 1 4 = X * alS 1 4 := by
      simpa [pow_one] using alSShift_pos_eq 1 1 4 (by omega) (by omega) (by omega) (by omega)
    have hG1 : aldSShift 0 1 (-1) + aldSShift 1 1 4 = X * alG 1 4 := by
      simpa [pow_one] using aldSShift_pair_eq_G 1 1 4 (by omega) (by omega) (by omega) (by omega)
    dsimp only [alS, aldS, alG0]; rw [hS1]; dsimp only [alS]; linear_combination -5 * hG1
  . rw [hgen 1 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_one]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 1) = {2} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 1) = {0} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 1) = ∅ := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 1) = {4} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 1) = {2} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_singleton, sum_empty]
    norm_num [chi2]
    rw [alSShift_neg 0 2 (-6) (Or.inr (by norm_num)), aldSShift_neg 0 2 (-6)]
    norm_num
    have hG2 : aldSShift 0 2 1 + aldSShift 2 2 6 = X ^ 2 * alG 2 6 := by
      simpa using aldSShift_pair_eq_G 2 2 6 (by omega) (by omega) (by omega) (by omega)
    linear_combination -10 * hG2
  . rw [hgen 2 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_ofNat]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 2) = {4} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 2) = {4} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 2) = ∅ := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 2) = {0} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 2) = {0} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_singleton, sum_empty]
    norm_num [chi2]
  . rw [hgen 3 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_ofNat]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 3) = {1} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 3) = {3} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 3) = ∅ := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 3) = {1} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 3) = {3} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_singleton, sum_empty]
    norm_num [chi2]
    rw [alSShift_neg 0 2 (-7) (Or.inr (by norm_num)), alSShift_neg (-1) 1 (-2) (Or.inr (by norm_num)), aldSShift_neg 0 2 (-7), aldSShift_neg (-1) 1 (-2)]
    norm_num
    have hS2 : alSShift 2 2 7 = X ^ 2 * alS 2 7 :=
      alSShift_pos_eq 2 2 7 (by omega) (by omega) (by omega) (by omega)
    have hG1 : aldSShift (-1) 1 (-3) + aldSShift 0 1 2 = alG 1 2 := by
      simpa using aldSShift_pair_eq_G 0 1 2 (by omega) (by omega) (by omega) (by omega)
    have hG2 : aldSShift 0 2 2 + aldSShift 2 2 7 = X ^ 2 * alG 2 7 := by
      simpa using aldSShift_pair_eq_G 2 2 7 (by omega) (by omega) (by omega) (by omega)
    rw [hS2]; dsimp only [alS]
    linear_combination -5 * hG1 + 5 * hG2
  . rw [hgen 4 (by omega)]
    simp only [sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (-2 : ℤ) ≠ -1 by decide, show (-2 : ℤ) ≠ 0 by decide, show (-2 : ℤ) ≠ 1 by decide, show (-2 : ℤ) ≠ 2 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (-1 : ℤ) ≠ 2 by decide,
      show (0 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 2 by decide, show (1 : ℤ) ≠ 2 by decide,
      not_false_eq_true, or_self, Nat.cast_ofNat]
    have hf_m2 : (range 5).filter (fun a : ℕ => ((-2 : ℤ) * (3 * (-2) + 1) / 2 + (a : ℤ) * (-2)) % 5 = 4) = {3} := by decide
    have hf_m1 : (range 5).filter (fun a : ℕ => ((-1 : ℤ) * (3 * (-1) + 1) / 2 + (a : ℤ) * (-1)) % 5 = 4) = {2} := by decide
    have hf_0 : (range 5).filter (fun a : ℕ => ((0 : ℤ) * (3 * 0 + 1) / 2 + (a : ℤ) * 0) % 5 = 4) = ∅ := by decide
    have hf_1 : (range 5).filter (fun a : ℕ => ((1 : ℤ) * (3 * 1 + 1) / 2 + (a : ℤ) * 1) % 5 = 4) = {2} := by decide
    have hf_2 : (range 5).filter (fun a : ℕ => ((2 : ℤ) * (3 * 2 + 1) / 2 + (a : ℤ) * 2) % 5 = 4) = {1} := by decide
    rw [hf_m2, hf_m1, hf_0, hf_1, hf_2]
    simp only [sum_singleton, sum_empty]
    norm_num [chi2]
    rw [alSShift_neg (-1) 2 (-5) (Or.inr (by norm_num)), alSShift_neg (-1) 1 (-3) (Or.inr (by norm_num)), aldSShift_neg (-1) 2 (-5), aldSShift_neg (-1) 1 (-3)]
    norm_num
    have hS2 : alSShift 1 2 5 = X * alS 2 5 := by
      simpa [pow_one] using alSShift_pos_eq 1 2 5 (by omega) (by omega) (by omega) (by omega)
    have hG2 : aldSShift (-1) 2 0 + aldSShift 1 2 5 = X * alG 2 5 := by
      simpa [pow_one] using aldSShift_pair_eq_G 1 2 5 (by omega) (by omega) (by omega) (by omega)
    have hG1 : aldSShift (-1) 1 (-2) + aldSShift 0 1 3 = alG 1 3 := by
      simpa using aldSShift_pair_eq_G 0 1 3 (by omega) (by omega) (by omega) (by omega)
    rw [hS2]; linear_combination 5 * hG2 + 10 * hG1


end LeafRankASD

private lemma rw_h1_sol (eu1 eu2 R1a R1b R2a R2b : PowerSeries ℤ)
    (d5a d5b : ℕ → PowerSeries ℤ → PowerSeries ℤ)
    (S1 S2 dS1 dS2 : ℤ → ℤ → PowerSeries ℤ)
    (heu : eu1 = eu2) (hR1 : R1a = R1b) (hR2 : R2a = R2b) (hd5 : d5a = d5b)
    (hS : S1 = S2) (hdS : dS1 = dS2)
    (h :
      (let ER1 := eu2 * R1b; let ER2 := eu2 * R2b
       let G (s w : ℤ) := 2 * dS2 s w + S2 s w
       let G0 (w : ℤ) := dS2 0 w + dS2 0 (-w)
       (2 * d5b 0 ER1 = -(3 * S2 0 1) + 3 * S2 0 2 + 3 * PowerSeries.X * S2 1 4 + 3 * PowerSeries.X ^ 3 * S2 2 8 +
         5 * G0 2 - 5 * G0 1 + 5 * PowerSeries.X * G 1 4 + 5 * PowerSeries.X ^ 3 * G 2 8 ∧
        2 * d5b 1 ER1 = -(3 * PowerSeries.X * S2 1 5) - 5 * PowerSeries.X * G 1 5 ∧
        2 * d5b 2 ER1 = 3 * S2 1 1 - 3 * PowerSeries.X * S2 2 4 - 5 * G 1 1 + 5 * PowerSeries.X * G 2 4 ∧
        2 * d5b 3 ER1 = -(3 * S2 1 2) - 3 * PowerSeries.X ^ 2 * S2 2 7 + 5 * G 1 2 - 5 * PowerSeries.X ^ 2 * G 2 7 ∧
        2 * d5b 4 ER1 = 3 * PowerSeries.X * S2 2 5 - 5 * PowerSeries.X * G 2 5) ∧
       (2 * d5b 0 ER2 = S2 0 1 - PowerSeries.X * S2 1 4 + 5 * G0 1 - 10 * dS2 0 0 - 5 * PowerSeries.X * G 1 4 ∧
        2 * d5b 1 ER2 = -(10 * PowerSeries.X ^ 2 * G 2 6) ∧
        2 * d5b 2 ER2 = 0 ∧
        2 * d5b 3 ER2 = S2 1 2 + PowerSeries.X ^ 2 * S2 2 7 - 5 * G 1 2 + 5 * PowerSeries.X ^ 2 * G 2 7 ∧
        2 * d5b 4 ER2 = -(PowerSeries.X * S2 2 5) + 5 * PowerSeries.X * G 2 5 + 10 * G 1 3))) :
    (let ER1 := eu1 * R1a; let ER2 := eu1 * R2a
     let G (s w : ℤ) := 2 * dS1 s w + S1 s w
     let G0 (w : ℤ) := dS1 0 w + dS1 0 (-w)
     (2 * d5a 0 ER1 = -(3 * S1 0 1) + 3 * S1 0 2 + 3 * PowerSeries.X * S1 1 4 + 3 * PowerSeries.X ^ 3 * S1 2 8 +
       5 * G0 2 - 5 * G0 1 + 5 * PowerSeries.X * G 1 4 + 5 * PowerSeries.X ^ 3 * G 2 8 ∧
      2 * d5a 1 ER1 = -(3 * PowerSeries.X * S1 1 5) - 5 * PowerSeries.X * G 1 5 ∧
      2 * d5a 2 ER1 = 3 * S1 1 1 - 3 * PowerSeries.X * S1 2 4 - 5 * G 1 1 + 5 * PowerSeries.X * G 2 4 ∧
      2 * d5a 3 ER1 = -(3 * S1 1 2) - 3 * PowerSeries.X ^ 2 * S1 2 7 + 5 * G 1 2 - 5 * PowerSeries.X ^ 2 * G 2 7 ∧
      2 * d5a 4 ER1 = 3 * PowerSeries.X * S1 2 5 - 5 * PowerSeries.X * G 2 5) ∧
     (2 * d5a 0 ER2 = S1 0 1 - PowerSeries.X * S1 1 4 + 5 * G0 1 - 10 * dS1 0 0 - 5 * PowerSeries.X * G 1 4 ∧
      2 * d5a 1 ER2 = -(10 * PowerSeries.X ^ 2 * G 2 6) ∧
      2 * d5a 2 ER2 = 0 ∧
      2 * d5a 3 ER2 = S1 1 2 + PowerSeries.X ^ 2 * S1 2 7 - 5 * G 1 2 + 5 * PowerSeries.X ^ 2 * G 2 7 ∧
      2 * d5a 4 ER2 = -(PowerSeries.X * S1 2 5) + 5 * PowerSeries.X * G 2 5 + 10 * G 1 3)) := by
  subst heu; subst hR1; subst hR2; subst hd5; subst hS; subst hdS; exact h

theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H2_R1_H3_R1.H1 := by
  let eu1 : PowerSeries ℤ := PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
    if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0
  let R1a : PowerSeries ℤ := PowerSeries.mk fun n => OMA.S_arxiv_2005_01272.NT 1 5 n - OMA.S_arxiv_2005_01272.NT 4 5 n
  let R2a : PowerSeries ℤ := PowerSeries.mk fun n => OMA.S_arxiv_2005_01272.NT 2 5 n - OMA.S_arxiv_2005_01272.NT 3 5 n
  let d5a : ℕ → PowerSeries ℤ → PowerSeries ℤ := fun r f => PowerSeries.mk fun n => PowerSeries.coeff (5 * n + r) f
  let S1 : ℤ → ℤ → PowerSeries ℤ := fun s w => PowerSeries.mk fun q =>
    ∑ m ∈ Finset.Icc (-((q : ℤ) + |s| + |w| + 5)) ((q : ℤ) + |s| + |w| + 5),
      if s = 0 ∧ m = 0 then 0 else let b : ℤ := 5 * (m * (3 * m + 1) / 2) + w * m; let d : ℤ := 5 * m + s;
      if 0 < d then (if b ≤ (q : ℤ) ∧ d ∣ ((q : ℤ) - b) then (if Even m then (1 : ℤ) else -1) else 0)
      else (if b - d ≤ (q : ℤ) ∧ (-d) ∣ ((q : ℤ) - b) then -(if Even m then (1 : ℤ) else -1) else 0)
  let dS1 : ℤ → ℤ → PowerSeries ℤ := fun s w => PowerSeries.mk fun q =>
    ∑ m ∈ Finset.Icc (-((q : ℤ) + |s| + |w| + 5)) ((q : ℤ) + |s| + |w| + 5),
      if s = 0 ∧ m = 0 then 0 else let b : ℤ := 5 * (m * (3 * m + 1) / 2) + w * m; let p : ℤ := |5 * m + s|;
      if p = 0 then 0 else if b + p ≤ (q : ℤ) ∧ p ∣ ((q : ℤ) - b) then (if Even m then (1 : ℤ) else -1) * (((q : ℤ) - b) / p) else 0
  have heu : eu1 = LeafRankASD.eulerProd (K := ℤ) := LeafRankASD.eu_pent_eq_eulerProd
  have hS : ∀ s w : ℤ, S1 s w = LeafRankASD.alS s w := fun s w => by
    ext q; dsimp only [S1, LeafRankASD.alS, LeafRankASD.alSShift, LeafRankASD.alTermS]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hab : (q : ℤ) + |(0 : ℤ)| + |s| + |w| + 5 = (q : ℤ) + |s| + |w| + 5 := by simp
    rw [hab]; refine Finset.sum_congr rfl fun m _ => ?_; simp [sub_eq_add_neg]
  have hdS : ∀ s w : ℤ, dS1 s w = LeafRankASD.aldS s w := fun s w => by
    ext q; dsimp only [dS1, LeafRankASD.aldS, LeafRankASD.aldSShift, LeafRankASD.alTermdS]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    have hab : (q : ℤ) + |(0 : ℤ)| + |s| + |w| + 5 = (q : ℤ) + |s| + |w| + 5 := by simp
    rw [hab]; refine Finset.sum_congr rfl fun m _ => ?_; simp
  exact rw_h1_sol eu1 (LeafRankASD.eulerProd (K := ℤ)) R1a LeafRankASD.R1Z R2a LeafRankASD.R2Z
    d5a LeafRankASD.dissect5 S1 LeafRankASD.alS dS1 LeafRankASD.aldS
    heu rfl rfl rfl (funext fun s => funext fun w => hS s w) (funext fun s => funext fun w => hdS s w)
    ⟨LeafRankASD.two_mul_dissect5_ER1Z, LeafRankASD.two_mul_dissect5_ER2Z⟩
