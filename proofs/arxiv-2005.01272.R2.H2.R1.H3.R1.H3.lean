import OMAReductions.R_arxiv_2005_01272_R2_H2_R1_H3_R1
namespace LeafASD3
open OMA.S_arxiv_2005_01272
private abbrev PS := PowerSeries
private abbrev LP := LaurentPolynomial
open Finset (range Icc sum_congr mem_range mem_Icc mem_filter mem_univ mem_singleton mem_insert sum_bij sum_eq_zero sum_subset sum_add_distrib sum_sub_distrib mul_sum sum_mul prod_congr prod_range_succ prod_empty sum_range_succ sum_range_zero sum_range_one sum_insert sum_singleton sum_empty prod_singleton range_one Icc_subset_Icc mem_image sum_comm mem_union_right mem_product sum_image mem_union_left univ sum_eq_single mem_coe range_zero sum_pair sum_neg_distrib mem_sdiff prod_range_one)
open PowerSeries (X coeff_mk coeff_mul coeff_one coeff_C coeff_C_mul coeff_X_pow coeff_X_pow_mul' constantCoeff coeff_zero_eq_constantCoeff coeff_map)
open Int (cast_add cast_mul cast_sub cast_neg cast_one cast_zero cast_natCast cast_ofNat natCast_nonneg even_or_odd ediv_nonneg mul_ediv_cancel_left)
open Nat (le_of_lt_succ lt_succ_self reduceSub reduceAdd)
open Units (val_one val_mul)
private lemma mtf {α : Type*} {s : Set α} (h : s.Finite) {x : α} : x ∈ h.toFinset ↔ x ∈ s := Set.Finite.mem_toFinset h
lemma z59 (m : ℤ) : (2 : ℤ) ∣ m * (m - 1) := by
  rcases even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  . exact ⟨t * (m - 1), by rw [ht]; ring⟩
  . exact ⟨m * t, by rw [ht]; ring⟩
lemma z251 (m : ℤ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  have h1 : (2 : ℤ) ∣ m * (m - 1) := z59 m
  have h2 : (m + 1) * m = m * (m - 1) + 2 * m := by ring
  rw [h2, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
lemma z294 (m : ℤ) : m * (m - 1) / 2 = (m - 1) * (m - 2) / 2 + (m - 1) := by
  have := z251 (m - 1)
  have h1 : (m - 1) + 1 = m := by ring
  have h2 : (m - 1) - 1 = m - 2 := by ring
  rwa [h1, h2] at this
structure ThetaSeries (K : Type*) [Zero K] where
  coeff : ℤ -> ℤ -> K
  finite_below : ∀ r N : ℤ, { p : ℤ × ℤ | p.2 + r * p.1 ≤ N /\ coeff p.1 p.2 ≠ 0 }.Finite
namespace ThetaSeries
variable {K : Type*}
theorem z21 [Zero K] {f g : ThetaSeries K} (h : ∀ m n, f.coeff m n = g.coeff m n) :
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
lemma z299 [Zero K] (f : ThetaSeries K) (n : ℤ) :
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
noncomputable def z0 [Zero K] (a b : ℤ) (c : K) : ThetaSeries K where
  coeff := fun m n => by classical exact if m = a /\ n = b then c else 0
  finite_below := fun _ _ => by
    refine (Set.finite_singleton (a, b)).subset ?_
    rintro ⟨m, n⟩ ⟨_, hne⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    by_contra h
    exact hne (by classical simp [h])
noncomputable def C [Zero K] (c : K) : ThetaSeries K := z0 0 0 c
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
lemma z17 [Semiring K] (f g : ThetaSeries K) (m n : ℤ) :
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
    exact ∑ p ∈ (z17 f g m n).toFinset,
      f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2)
  finite_below := fun r N => by
    classical
    let sf := (f.finite_below r (N - g.minSlope r)).toFinset
    let sg := (g.finite_below r (N - f.minSlope r)).toFinset
    refine ((sf ×ˢ sg).image (fun pq : (ℤ × ℤ) × (ℤ × ℤ) =>
      (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle
    have hex : ∃ p ∈ (z17 f g m n).toFinset,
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
lemma z10 [Semiring K] (f g : ThetaSeries K) (m n : ℤ)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g.coeff (m - p.1) (n - p.2) ≠ 0 -> p ∈ S) :
    (mul f g).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) := by
  classical
  change ∑ p ∈ (z17 f g m n).toFinset, _ = _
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
lemma z60 [Semiring K] (f g : ThetaSeries K) (m n : ℤ)
    (Sf Sg : Finset (ℤ × ℤ))
    (hSf : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g.coeff (m - p.1) (n - p.2) ≠ 0 -> p ∈ Sf)
    (hSg : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g.coeff (m - p.1) (n - p.2) ≠ 0 ->
      (m - p.1, n - p.2) ∈ Sg) :
    (mul f g).coeff m n =
      ∑ p ∈ Sf, ∑ q ∈ Sg, if p.1 + q.1 = m /\ p.2 + q.2 = n then f.coeff p.1 p.2 * g.coeff q.1 q.2 else 0 := by
  classical
  rw [z10 f g m n Sf hSf]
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
lemma z140 [CommSemiring K] (f g : ThetaSeries K) : mul f g = mul g f := by
  classical
  apply z21; intro m n
  let sf := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  let sg := (g.finite_below 0 (n - f.minSlope 0)).toFinset
  have hL := z60 f g m n sf sg
    (fun p hf hg => by
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩)
    (fun p hf hg => by
      have hbf := f.minSlope_le 0 hf; simp only [zero_mul, add_zero] at hbf
      exact (mtf _).2 ⟨by simp; omega, hg⟩)
  have hR := z60 g f m n sg sf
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
lemma z278 [Semiring K] (f g h : ThetaSeries K) :
    mul (mul f g) h = mul f (mul g h) := by
  classical
  apply z21; intro m n
  let sf := (f.finite_below 0 (n - g.minSlope 0 - h.minSlope 0)).toFinset
  let sg := (g.finite_below 0 (n - f.minSlope 0 - h.minSlope 0)).toFinset
  let sh := (h.finite_below 0 (n - f.minSlope 0 - g.minSlope 0)).toFinset
  let sfg := (sf ×ˢ sg).image (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
  let sgh := (sg ×ˢ sh).image (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
  have hLHS : (mul (mul f g) h).coeff m n =
      ∑ p ∈ sf, ∑ q ∈ sg, ∑ r ∈ sh,
        if p.1 + q.1 + r.1 = m /\ p.2 + q.2 + r.2 = n
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
    rw [z60 (mul f g) h m n sfg sh]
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
          rw [z60 f g u.1 u.2 sf sg]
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
      have hex : ∃ p ∈ (z17 f g u.1 u.2).toFinset,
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
      have hex : ∃ p ∈ (z17 f g u.1 u.2).toFinset,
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
    rw [z60 f (mul g h) m n sf sgh]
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
          rw [z60 g h v.1 v.2 sg sh]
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
      have hex : ∃ q ∈ (z17 g h (m - p.1) (n - p.2)).toFinset,
          g.coeff q.1 q.2 * h.coeff (m - p.1 - q.1) (n - p.2 - q.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hgh (sum_eq_zero hall)
      rcases hex with ⟨q, hq, _⟩
      have ⟨hg, hh⟩ := (mtf _).1 hq
      have hbg := g.minSlope_le 0 hg; have hbh := h.minSlope_le 0 hh
      simp only [zero_mul, add_zero] at hbg hbh
      exact (mtf _).2 ⟨by simp; omega, hf⟩
    . intro p hf hgh
      have hex : ∃ q ∈ (z17 g h (m - p.1) (n - p.2)).toFinset,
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
lemma z210 [Semiring K] (f g h : ThetaSeries K) :
    mul f (add g h) = add (mul f g) (mul f h) := by
  classical
  apply z21; intro m n
  let S := (f.finite_below 0 (n - min (g.minSlope 0) (h.minSlope 0))).toFinset
  have hL : (mul f (add g h)).coeff m n =
      ∑ p ∈ S, f.coeff p.1 p.2 * (g.coeff (m - p.1) (n - p.2) + h.coeff (m - p.1) (n - p.2)) := by
    refine z10 f (add g h) m n S fun p hf hgh => ?_
    have : g.coeff (m - p.1) (n - p.2) ≠ 0 \/ h.coeff (m - p.1) (n - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; apply hgh; change _ + _ = 0; simp [hall.1, hall.2]
    rcases this with hg | hh
    . have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩
    . have hbh := h.minSlope_le 0 hh; simp only [zero_mul, add_zero] at hbh
      exact (mtf _).2 ⟨by simp; omega, hf⟩
  have h1 : (mul f g).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) := by
    refine z10 f g m n S fun p hf hg => ?_
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf⟩
  have h2 : (mul f h).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * h.coeff (m - p.1) (n - p.2) := by
    refine z10 f h m n S fun p hf hh => ?_
    have hbh := h.minSlope_le 0 hh; simp only [zero_mul, add_zero] at hbh
    exact (mtf _).2 ⟨by simp; omega, hf⟩
  change (mul f (add g h)).coeff m n = (mul f g).coeff m n + (mul f h).coeff m n
  rw [hL, h1, h2, <- sum_add_distrib]
  refine sum_congr rfl fun p _ => mul_add _ _ _
lemma z154 [Semiring K] (a b : ℤ) (c : K) (f : ThetaSeries K) (m n : ℤ) :
    (mul (z0 a b c) f).coeff m n = c * f.coeff (m - a) (n - b) := by
  classical
  rw [z10 (z0 a b c) f m n {(a, b)}]
  . simp [z0]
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
  add_assoc := fun f g h => z21 fun _ _ => add_assoc _ _ _
  zero_add := fun f => z21 fun _ _ => zero_add _
  add_zero := fun f => z21 fun _ _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun f => z21 fun _ _ => neg_add_cancel _
  add_comm := fun f g => z21 fun _ _ => add_comm _ _
  mul_assoc := z278
  zero_mul := fun f => z21 fun m n => by
    change (mul zero f).coeff m n = 0
    rw [z10 zero f m n ∅]
    . simp
    . intro _ hp _; exact absurd rfl hp
  mul_zero := fun f => by
    change mul f zero = zero
    rw [z140]
    exact z21 fun m n => by
      change (mul zero f).coeff m n = 0
      rw [z10 zero f m n ∅]
      . simp
      . intro _ hp _; exact absurd rfl hp
  one_mul := fun f => z21 fun m n => by
    change (mul (z0 0 0 1) f).coeff m n = f.coeff m n
    rw [z154]; simp
  mul_one := fun f => by
    change mul f one = f
    rw [z140]
    exact z21 fun m n => by
      change (mul (z0 0 0 1) f).coeff m n = f.coeff m n
      rw [z154]; simp
  left_distrib := z210
  right_distrib := fun f g h => by
    change mul (add f g) h = add (mul f h) (mul g h)
    rw [z140 (add f g) h, z210, z140 h f, z140 h g]
  mul_comm := z140
@[simp] lemma zero_coeff [CommRing K] (m n : ℤ) : (0 : ThetaSeries K).coeff m n = 0 := rfl
@[simp] lemma add_coeff [CommRing K] (f g : ThetaSeries K) (m n : ℤ) :
    (f + g).coeff m n = f.coeff m n + g.coeff m n := rfl
@[simp] lemma sub_coeff [CommRing K] (f g : ThetaSeries K) (m n : ℤ) :
    (f - g).coeff m n = f.coeff m n - g.coeff m n := (sub_eq_add_neg _ _).symm
@[simp] lemma neg_coeff [CommRing K] (f : ThetaSeries K) (m n : ℤ) :
    (-f).coeff m n = -f.coeff m n := rfl
@[simp] lemma monomial_mul_coeff [CommRing K] (a b : ℤ) (c : K) (f : ThetaSeries K) (m n : ℤ) :
    (z0 a b c * f).coeff m n = c * f.coeff (m - a) (n - b) :=
  z154 a b c f m n
noncomputable def Z [CommRing K] : ThetaSeries K := z0 1 0 1
noncomputable def Q [CommRing K] : ThetaSeries K := z0 0 1 1
noncomputable def zpow [CommRing K] (a : ℤ) : ThetaSeries K := z0 a 0 1
noncomputable def qpow [CommRing K] (b : ℤ) : ThetaSeries K := z0 0 b 1
@[simp] lemma zpow_mul_coeff [CommRing K] (a : ℤ) (f : ThetaSeries K) (m n : ℤ) :
    (zpow a * f).coeff m n = f.coeff (m - a) n := by
  simp [zpow]
@[simp] lemma qpow_mul_coeff [CommRing K] (b : ℤ) (f : ThetaSeries K) (m n : ℤ) :
    (qpow b * f).coeff m n = f.coeff m (n - b) := by
  simp [qpow]
@[simp] lemma C_mul_coeff [CommRing K] (c : K) (f : ThetaSeries K) (m n : ℤ) :
    (C c * f).coeff m n = c * f.coeff m n := by
  simp [C]
lemma z7 [CommRing K] (a1 b1 a2 b2 : ℤ) (c1 c2 : K) :
    z0 a1 b1 c1 * z0 a2 b2 c2 = z0 (a1 + a2) (b1 + b2) (c1 * c2) := by
  classical
  apply z21; intro m n
  rw [monomial_mul_coeff]
  simp only [z0]
  split_ifs with h1 h2 h2
  . rfl
  . omega
  . omega
  . simp
def z5 [CommRing K] (r : ℤ) (f : ThetaSeries K) : ThetaSeries K where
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
    (z5 r f).coeff m n = f.coeff m (n - r * m) := rfl
lemma z126 [CommRing K] (r : ℤ) (f g : ThetaSeries K) :
    z5 r (f + g) = z5 r f + z5 r g :=
  z21 fun _ _ => rfl
lemma z192 [CommRing K] (r : ℤ) (f g : ThetaSeries K) :
    z5 r (f - g) = z5 r f - z5 r g :=
  z21 fun _ _ => by simp
lemma z115 [CommRing K] (r : ℤ) (f : ThetaSeries K) :
    z5 r (-f) = -z5 r f :=
  z21 fun _ _ => rfl
lemma z25 [CommRing K] (r a b : ℤ) (c : K) :
    z5 r (z0 a b c) = z0 a (b + r * a) c := by
  classical
  apply z21; intro m n
  simp only [shiftZ_coeff, z0]
  split_ifs with h1 h2 h2
  . rfl
  . rcases h1 with ⟨rfl, h1b⟩; omega
  . rcases h2 with ⟨rfl, h2b⟩; omega
  . rfl
lemma z23 [CommRing K] (r : ℤ) (f g : ThetaSeries K) :
    z5 r (f * g) = z5 r f * z5 r g := by
  classical
  apply z21; intro m n
  let sf := (f.finite_below r (n - g.minSlope r)).toFinset
  let sf' := sf.image (fun p : ℤ × ℤ => (p.1, p.2 + r * p.1))
  change (mul f g).coeff m (n - r * m) = (mul (z5 r f) (z5 r g)).coeff m n
  rw [z10 f g m (n - r * m) sf]
  . rw [z10 (z5 r f) (z5 r g) m n sf']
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
noncomputable def z257 [CommRing K] (r : ℤ) : ThetaSeries K →+* ThetaSeries K where
  toFun := z5 r
  map_one' := by
    change z5 r (z0 0 0 (1 : K)) = z0 0 0 (1 : K)
    rw [z25]; simp
  map_mul' := z23 r
  map_zero' := z21 fun _ _ => rfl
  map_add' := z126 r
lemma z86 [CommRing K] (r s : ℤ) (f : ThetaSeries K) :
    z5 r (z5 s f) = z5 (r + s) f := by
  apply z21; intro m n
  simp only [shiftZ_coeff]
  congr 1; ring
theorem z262 [CommRing K] {r : ℤ} (hr : r ≠ 0) {f : ThetaSeries K}
    (h : z5 r f = f) {m n : ℤ} (hm : m ≠ 0) : f.coeff m n = 0 := by
  by_contra hne
  have hstep : ∀ k : ℤ, f.coeff m (n - k * (r * m)) = f.coeff m n := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have hi : (z5 r f).coeff m (n - i * (r * m)) = f.coeff m (n - i * (r * m)) := by rw [h]
      simp only [shiftZ_coeff] at hi
      have heq : n - (↑i + 1) * (r * m) = n - ↑i * (r * m) - r * m := by ring
      rw [heq, hi, ih]
    | pred i ih =>
      have hi : (z5 r f).coeff m (n - (-(i : ℤ) - 1) * (r * m)) =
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
theorem z236 [CommRing K] {r d s : ℤ} (hr : 0 < r) (hd : 0 < d) (c : K)
    {f : ThetaSeries K} (h : z5 r f = z0 d s c * f) : f = 0 := by
  apply z21; intro m0 n0
  rw [zero_coeff]
  by_contra hne
  have hstep : ∀ m n : ℤ, f.coeff m n ≠ 0 -> f.coeff (m - d) (n + r * m - s) ≠ 0 := by
    intro m n hmn
    have heq : (z5 r f).coeff m (n + r * m) = (z0 d s c * f).coeff m (n + r * m) := by rw [h]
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
        have htri := z251 (k : ℤ)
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
theorem z198 [CommRing K] (c : Kˣ) {f : ThetaSeries K}
    (h : z0 1 0 (c : K) * z5 1 f = -f) (h0 : ∀ n, f.coeff 0 n = 0) : f = 0 := by
  apply z21; intro m n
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
noncomputable def z33 [CommRing K] : ThetaSeries K where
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
      rcases z59 m with ⟨t, ht⟩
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
lemma z280 [CommRing K] :
    z0 1 0 (1 : K) * z5 1 (z33 (K := K)) = -z33 := by
  classical
  apply z21; intro m n
  simp only [monomial_mul_coeff, shiftZ_coeff, neg_coeff, one_mul, sub_zero, z33]
  have htri : m * (m - 1) / 2 = (m - 1) * (m - 1 - 1) / 2 + (m - 1) := by
    have := z294 m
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
noncomputable def z3 [CommRing K] (f : PS K) : ThetaSeries K where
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
    (z3 f).coeff m n = if m = 0 /\ 0 ≤ n then PowerSeries.coeff n.toNat f else 0 := rfl
lemma z293 [CommRing K] (f g : PS K) :
    z3 (f + g) = z3 f + z3 g := by
  classical
  apply z21; intro m n
  simp only [embedPS_coeff, add_coeff, map_add]
  split_ifs <;> simp
lemma z157 [CommRing K] (f g : PS K) :
    z3 (f * g) = z3 f * z3 g := by
  classical
  apply z21; intro m n
  change (z3 (f * g)).coeff m n = (mul (z3 f) (z3 g)).coeff m n
  by_cases hmn : m = 0 /\ 0 ≤ n
  . rcases hmn with ⟨rfl, hn0⟩
    lift n to ℕ using hn0
    simp only [embedPS_coeff, natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
      coeff_mul]
    let S : Finset (ℤ × ℤ) := (range (n + 1)).image (fun k : ℕ => ((0 : ℤ), (k : ℤ)))
    rw [z10 (z3 f) (z3 g) 0 (n : ℤ) S]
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
    rw [z10 (z3 f) (z3 g) m n ∅]
    . simp
    . intro p hf hg
      have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
      have hp2 : m - p.1 = 0 /\ 0 ≤ n - p.2 := by by_contra h; exact hg (by rw [embedPS_coeff, if_neg h])
      exact absurd ⟨by omega, by omega⟩ hmn
noncomputable def z273 [CommRing K] : PS K →+* ThetaSeries K where
  toFun := z3
  map_one' := by
    classical
    apply z21; intro m n
    change (z3 1).coeff m n = (z0 0 0 (1 : K)).coeff m n
    simp only [embedPS_coeff, z0]
    by_cases hm : m = 0
    . subst hm
      by_cases hn : n = 0
      . subst hn; simp
      . by_cases h0 : 0 ≤ n
        . have hne : n.toNat ≠ 0 := by omega
          simp [h0, hn, coeff_one, hne]
        . simp [h0, hn]
    . simp [hm]
  map_mul' := z157
  map_zero' := by
    classical
    apply z21; intro m n; simp
  map_add' := z293
lemma z69 [CommRing K] (r : ℤ) (f : PS K) :
    z5 r (z3 f) = z3 f := by
  classical
  apply z21; intro m n
  simp only [shiftZ_coeff, embedPS_coeff]
  by_cases hm : m = 0
  . subst hm; simp
  . simp [hm]
def z45 [CommRing K] (a : Kˣ) (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => ((a ^ m : Kˣ) : K) * f.coeff m n
  finite_below := fun r N => by
    refine (f.finite_below r N).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    exact ⟨hle, fun h => hne (by simp [h])⟩
@[simp] lemma scaleZ_coeff [CommRing K] (a : Kˣ) (f : ThetaSeries K) (m n : ℤ) :
    (z45 a f).coeff m n = ((a ^ m : Kˣ) : K) * f.coeff m n := rfl
lemma z195 [CommRing K] (a : Kˣ) (f g : ThetaSeries K) :
    z45 a (f * g) = z45 a f * z45 a g := by
  classical
  apply z21; intro m n
  let S := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  change ((a ^ m : Kˣ) : K) * (mul f g).coeff m n = (mul (z45 a f) (z45 a g)).coeff m n
  rw [z10 f g m n S, z10 (z45 a f) (z45 a g) m n S, mul_sum]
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
noncomputable def z179 [CommRing K] (a : Kˣ) : ThetaSeries K →+* ThetaSeries K where
  toFun := z45 a
  map_one' := by
    classical
    apply z21; intro m n
    change ((a ^ m : Kˣ) : K) * (z0 0 0 (1 : K)).coeff m n = (z0 0 0 (1 : K)).coeff m n
    simp only [z0]
    split_ifs with h
    . rcases h with ⟨rfl, rfl⟩; simp
    . simp
  map_mul' := z195 a
  map_zero' := z21 fun _ _ => by simp
  map_add' := fun _ _ => z21 fun _ _ => by simp [mul_add]
lemma z121 [CommRing K] (a : Kˣ) (x y : ℤ) (c : K) :
    z45 a (z0 x y c) = z0 x y (((a ^ x : Kˣ) : K) * c) := by
  classical
  apply z21; intro m n
  simp only [scaleZ_coeff, z0]
  split_ifs with h
  . rcases h with ⟨rfl, rfl⟩; rfl
  . simp
def z100 [CommRing K] (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => f.coeff (-m) n
  finite_below := fun r N => by
    have h := (f.finite_below (-r) N).image (fun p : ℤ × ℤ => (-p.1, p.2))
    refine h.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle
    refine ⟨(-m, n), ⟨?_, hne⟩, by simp⟩
    dsimp only; linarith
@[simp] lemma flipZ_coeff [CommRing K] (f : ThetaSeries K) (m n : ℤ) :
    (z100 f).coeff m n = f.coeff (-m) n := rfl
lemma z200 [CommRing K] (f g : ThetaSeries K) :
    z100 (f * g) = z100 f * z100 g := by
  classical
  apply z21; intro m n
  let sf := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  let sf' := sf.image (fun p : ℤ × ℤ => (-p.1, p.2))
  change (mul f g).coeff (-m) n = (mul (z100 f) (z100 g)).coeff m n
  rw [z10 f g (-m) n sf, z10 (z100 f) (z100 g) m n sf']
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
noncomputable def z295 [CommRing K] : ThetaSeries K →+* ThetaSeries K where
  toFun := z100
  map_one' := by
    classical
    apply z21; intro m n
    change (z0 0 0 (1 : K)).coeff (-m) n = (z0 0 0 (1 : K)).coeff m n
    simp only [z0]
    split_ifs with h1 h2 h2 <;> try rfl
    . omega
    . omega
  map_mul' := z200
  map_zero' := z21 fun _ _ => rfl
  map_add' := fun _ _ => z21 fun _ _ => rfl
lemma z225 [CommRing K] (a b : ℤ) (c : K) :
    z100 (z0 a b c) = z0 (-a) b c := by
  classical
  apply z21; intro m n
  simp only [flipZ_coeff, z0]
  split_ifs with h1 h2 h2 <;> try rfl
  . omega
  . omega
lemma z287 [CommRing K] (r : ℤ) (f : ThetaSeries K) :
    z100 (z5 r f) = z5 (-r) (z100 f) := by
  apply z21; intro m n
  simp only [flipZ_coeff, shiftZ_coeff]
  congr 1; ring
noncomputable def z70 [CommRing K] (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) : ThetaSeries K where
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
lemma z32 [CommRing K] (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) (m n : ℤ) :
    (z70 k hk f).coeff m n =
      if (k : ℤ) ∣ m /\ (k : ℤ) ∣ n then f.coeff (m / (k : ℤ)) (n / (k : ℤ)) else 0 := rfl
lemma z230 [CommRing K] (k : ℕ) (hk : 0 < k) (f g : ThetaSeries K) :
    z70 k hk (f * g) = z70 k hk f * z70 k hk g := by
  classical
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  have hkne : (k : ℤ) ≠ 0 := ne_of_gt hk0
  apply z21; intro m n
  change (z70 k hk (mul f g)).coeff m n = (mul (z70 k hk f) (z70 k hk g)).coeff m n
  by_cases hdvd : (k : ℤ) ∣ m /\ (k : ℤ) ∣ n
  . rcases hdvd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have ha : (k : ℤ) * a / (k : ℤ) = a := mul_ediv_cancel_left a hkne
    have hb : (k : ℤ) * b / (k : ℤ) = b := mul_ediv_cancel_left b hkne
    rw [z32, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩, ha, hb]
    let sf := (f.finite_below 0 (b - g.minSlope 0)).toFinset
    let sf' := sf.image (fun p : ℤ × ℤ => ((k : ℤ) * p.1, (k : ℤ) * p.2))
    rw [z10 f g a b sf, z10 (z70 k hk f) (z70 k hk g) ((k : ℤ) * a) ((k : ℤ) * b) sf']
    . rw [sum_image (by
        intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (mul_left_cancel₀ hkne h.1) (mul_left_cancel₀ hkne h.2))]
      refine sum_congr rfl fun p _ => ?_
      have h1 : (k : ℤ) * a - (k : ℤ) * p.1 = (k : ℤ) * (a - p.1) := by ring
      have h2 : (k : ℤ) * b - (k : ℤ) * p.2 = (k : ℤ) * (b - p.2) := by ring
      rw [z32, z32, h1, h2]
      simp [mul_ediv_cancel_left _ hkne]
    . intro p hf hg
      have hp : (k : ℤ) ∣ p.1 /\ (k : ℤ) ∣ p.2 := by
        by_contra h; exact hf (by rw [z32, if_neg h])
      rcases hp with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
      have hf' : f.coeff p1 p2 ≠ 0 := by
        rw [z32, hp1, hp2, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩,
          mul_ediv_cancel_left _ hkne, mul_ediv_cancel_left _ hkne] at hf
        exact hf
      have hg' : g.coeff (a - p1) (b - p2) ≠ 0 := by
        have h1 : (k : ℤ) * a - p.1 = (k : ℤ) * (a - p1) := by rw [hp1]; ring
        have h2 : (k : ℤ) * b - p.2 = (k : ℤ) * (b - p2) := by rw [hp2]; ring
        rw [z32, h1, h2, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩,
          mul_ediv_cancel_left _ hkne, mul_ediv_cancel_left _ hkne] at hg
        exact hg
      have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
      refine mem_image.2 ⟨(p1, p2), ?_, Prod.ext hp1.symm hp2.symm⟩
      exact (mtf _).2 ⟨by simp; omega, hf'⟩
    . intro p hf hg
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩
  . rw [z32, if_neg hdvd]
    rw [z10 (z70 k hk f) (z70 k hk g) m n ∅]
    . simp
    . intro p hf hg
      have hp1 : (k : ℤ) ∣ p.1 /\ (k : ℤ) ∣ p.2 := by
        by_contra h; exact hf (by rw [z32, if_neg h])
      have hp2 : (k : ℤ) ∣ m - p.1 /\ (k : ℤ) ∣ n - p.2 := by
        by_contra h; exact hg (by rw [z32, if_neg h])
      exfalso
      apply hdvd
      have hm : p.1 + (m - p.1) = m := by ring
      have hn : p.2 + (n - p.2) = n := by ring
      exact ⟨hm ▸ dvd_add hp1.1 hp2.1, hn ▸ dvd_add hp1.2 hp2.2⟩
noncomputable def z271 [CommRing K] (k : ℕ) (hk : 0 < k) :
    ThetaSeries K →+* ThetaSeries K where
  toFun := z70 k hk
  map_one' := by
    classical
    have hkne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (ne_of_gt hk)
    apply z21; intro m n
    change (z70 k hk (z0 0 0 (1 : K))).coeff m n = (z0 0 0 (1 : K)).coeff m n
    rw [z32]
    by_cases h0 : m = 0 /\ n = 0
    . rcases h0 with ⟨rfl, rfl⟩; simp [z0]
    . split_ifs with hd
      . rcases hd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        rw [mul_ediv_cancel_left _ hkne, mul_ediv_cancel_left _ hkne]
        have hab : ¬ (a = 0 /\ b = 0) := by rintro ⟨rfl, rfl⟩; exact h0 ⟨by simp, by simp⟩
        change (if a = 0 /\ b = 0 then (1 : K) else 0) = if (k : ℤ) * a = 0 /\ (k : ℤ) * b = 0 then (1 : K) else 0
        rw [if_neg hab, if_neg h0]
      . change (0 : K) = if m = 0 /\ n = 0 then (1 : K) else 0
        rw [if_neg h0]
  map_mul' := z230 k hk
  map_zero' := by classical apply z21; intro m n; simp [z32]
  map_add' := fun _ _ => by classical apply z21; intro m n; simp [z32]; split_ifs <;> simp
lemma z63 [CommRing K] {a b : ℤ} (ha : a ≠ 0) (c : K)
    {f : ThetaSeries K} (h : (1 - z0 a b c) * f = 0) : f = 0 := by
  apply z21; intro m n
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
noncomputable def z2 [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℤ) : K := by
  classical
  exact ∑ m ∈ (f.finite_at_slope_eq s n).toFinset, f.coeff m (n - s * m) * ((a ^ m : Kˣ) : K)
lemma z1 [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℤ)
    (S : Finset ℤ) (hS : ∀ m : ℤ, f.coeff m (n - s * m) ≠ 0 -> m ∈ S) :
    z2 a s f n = ∑ m ∈ S, f.coeff m (n - s * m) * ((a ^ m : Kˣ) : K) := by
  classical
  unfold z2
  refine sum_subset ?_ ?_
  . intro m hm; exact hS m ((mtf _).1 hm)
  . intro m _ hm
    rw [mtf] at hm
    change ¬ (f.coeff m (n - s * m) ≠ 0) at hm
    push Not at hm
    simp [hm]
lemma z58 [CommRing K] (a : Kˣ) (s : ℤ) (f g : ThetaSeries K) (n : ℤ) :
    z2 a s (f + g) n = z2 a s f n + z2 a s g n := by
  classical
  let S := (f.finite_at_slope_eq s n).toFinset ∪ (g.finite_at_slope_eq s n).toFinset
  rw [z1 a s (f + g) n S, z1 a s f n S, z1 a s g n S,
    <- sum_add_distrib]
  . refine sum_congr rfl fun m _ => by simp [add_mul]
  . intro m hm; exact mem_union_right _ ((mtf _).2 hm)
  . intro m hm; exact mem_union_left _ ((mtf _).2 hm)
  . intro m hm
    by_cases hf : f.coeff m (n - s * m) = 0
    . refine mem_union_right _ ((mtf _).2 ?_)
      intro hg; apply hm; simp [hf, hg]
    . exact mem_union_left _ ((mtf _).2 hf)
lemma z102 [CommRing K] (a : Kˣ) (s : ℤ) (f : PS K) (n : ℕ) :
    z2 a s (z3 f) (n : ℤ) = PowerSeries.coeff n f := by
  classical
  rw [z1 a s (z3 f) (n : ℤ) {0}]
  . simp
  . intro m hm
    rw [mem_singleton]
    by_contra hne
    exact hm (by simp [hne])
noncomputable def z4 [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) : PS K :=
  PowerSeries.mk fun n => z2 a s f (n : ℤ)
@[simp] lemma evalZPS_coeff [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℕ) :
    PowerSeries.coeff n (z4 a s f) = z2 a s f (n : ℤ) :=
  coeff_mk n _
lemma z30 [CommRing K] (a : Kˣ) (s : ℤ) {f g : ThetaSeries K}
    (hf0 : 0 ≤ f.minSlope s) (hg0 : 0 ≤ g.minSlope s) :
    z4 a s (f * g) = z4 a s f * z4 a s g := by
  classical
  ext n
  rw [evalZPS_coeff, coeff_mul]
  let sf := (f.finite_below s (n : ℤ)).toFinset
  let sg := (g.finite_below s (n : ℤ)).toFinset
  let Sm : Finset ℤ := (sf ×ˢ sg).image (fun pq => pq.1.1 + pq.2.1)
  rw [z1 a s (f * g) (n : ℤ) Sm]
  ·
    have hmul : ∀ m ∈ Sm,
        (f * g).coeff m ((n : ℤ) - s * m) * ((a ^ m : Kˣ) : K) =
        ∑ p ∈ sf, ∑ q ∈ sg,
          if p.1 + q.1 = m /\ p.2 + q.2 = (n : ℤ) - s * m
          then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
          else 0 := by
      intro m _
      change (mul f g).coeff m ((n : ℤ) - s * m) * _ = _
      rw [z60 f g m ((n : ℤ) - s * m) sf sg]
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
            PowerSeries.coeff i (z4 a s f) * PowerSeries.coeff j (z4 a s g)) n]
          have hslice : ∀ (h : ThetaSeries K) (k : ℕ), k ≤ n ->
              PowerSeries.coeff k (z4 a s h) =
              ∑ p ∈ (h.finite_below s (n : ℤ)).toFinset,
                if p.2 + s * p.1 = (k : ℤ) then h.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K) else 0 := by
            intro h k hk
            rw [evalZPS_coeff, z2, <- Finset.sum_filter]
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
    have hex : ∃ p ∈ (z17 f g m ((n : ℤ) - s * m)).toFinset,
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
private noncomputable abbrev pC {R : Type*} [Semiring R] := PowerSeries.C (R := R)
private noncomputable abbrev pF {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) := PowerSeries.map φ
private lemma pE {R : Type*} [Semiring R] {f g : PS R} (h : ∀ n, PowerSeries.coeff n f = PowerSeries.coeff n g) : f = g := PowerSeries.ext h
private abbrev TS := ThetaSeries
open ThetaSeries
open ThetaSeries
variable {K : Type*} [CommRing K]
lemma z78 (f g : PS K) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n]
def z15 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : TS R) :
    TS S where
  coeff := fun m n => φ (f.coeff m n)
  finite_below := fun r N => by
    refine (f.finite_below r N).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    exact ⟨hle, fun h => hne (by simp [h])⟩
lemma z34 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : TS R)
    (m n : ℤ) : (z15 φ f).coeff m n = φ (f.coeff m n) := rfl
lemma z248 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : TS R) :
    z15 φ (f * g) = z15 φ f * z15 φ g := by
  classical
  apply z21; intro m n
  let S_fin := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  change φ ((mul f g).coeff m n) = (mul (z15 φ f) (z15 φ g)).coeff m n
  rw [z10 f g m n S_fin, z10 (z15 φ f) (z15 φ g) m n S_fin,
    map_sum]
  . refine sum_congr rfl fun p _ => map_mul φ _ _
  . intro p hf hg
    have hf' : f.coeff p.1 p.2 ≠ 0 := fun h => hf (by simp [z34, h])
    have hg' : g.coeff (m - p.1) (n - p.2) ≠ 0 := fun h => hg (by simp [z34, h])
    have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf'⟩
  . intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hf⟩
noncomputable def z110 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    TS R →+* TS S where
  toFun := z15 φ
  map_one' := by
    classical
    apply z21; intro m n
    change φ ((z0 0 0 (1 : R)).coeff m n) = (z0 0 0 (1 : S)).coeff m n
    simp only [z0]; split_ifs <;> simp
  map_mul' := z248 φ
  map_zero' := z21 fun _ _ => map_zero φ
  map_add' := fun _ _ => z21 fun _ _ => map_add φ _ _
noncomputable def z146 (f : ℕ -> PS K) : PS K :=
  PowerSeries.mk fun n => PowerSeries.coeff n (∏ k ∈ range (n + 1), f k)
lemma z43 {f : ℕ -> PS K}
    (hf : ∀ k n, n < k -> PowerSeries.coeff n (f k - 1) = 0) {n N : ℕ} (hN : n < N) :
    PowerSeries.coeff n (z146 f) = PowerSeries.coeff n (∏ k ∈ range N, f k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hN)
  rw [z146, coeff_mk]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∀ g : PS K,
        PowerSeries.coeff n (g * f (n + 1 + d)) = PowerSeries.coeff n g := by
      intro g
      have hsub : g * f (n + 1 + d) - g = g * (f (n + 1 + d) - 1) := by ring
      have h0 : PowerSeries.coeff n (g * (f (n + 1 + d) - 1)) = 0 := by
        rw [z78]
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
lemma z281 {f g : ℕ -> PS K}
    (hf : ∀ k n, n < k -> PowerSeries.coeff n (f k - 1) = 0)
    (hg : ∀ k n, n < k -> PowerSeries.coeff n (g k - 1) = 0) :
    z146 f * z146 g = z146 (fun k => f k * g k) := by
  have hfg : ∀ k n, n < k -> PowerSeries.coeff n (f k * g k - 1) = 0 := by
    intro k n hnk
    have hsplit : f k * g k - 1 = (f k - 1) * g k + (g k - 1) := by ring
    rw [hsplit, map_add, hg k n hnk, add_zero, z78]
    refine sum_eq_zero fun j hj => ?_
    have hjk : j < k := by have := mem_range.1 hj; omega
    rw [hf k j hjk, zero_mul]
  ext n
  rw [z78, z43 hfg (lt_succ_self n), Finset.prod_mul_distrib, z78]
  refine sum_congr rfl fun k hk => ?_
  have hk1 : k < n + 1 := mem_range.1 hk
  have hk2 : n - k < n + 1 := by omega
  rw [z43 hf hk1, z43 hg hk2]
noncomputable def eulerProd : PS K :=
  z146 (fun k => if k = 0 then 1 else 1 - X ^ k)
lemma z107 (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n ((if k = 0 then (1 : PS K) else 1 - X ^ k) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  have hsub : (1 : PS K) - X ^ k - 1 = -(X ^ k) := by ring
  rw [hsub, map_neg, coeff_X_pow, if_neg (ne_of_lt h), neg_zero]
lemma z112 : constantCoeff (eulerProd (K := K)) = 1 := by
  rw [<- coeff_zero_eq_constantCoeff, eulerProd,
    z43 (z107 (K := K)) (Nat.zero_lt_one)]
  simp
noncomputable def z87 (k : ℕ) (f : PS K) : PS K :=
  PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) f else 0
lemma psPow_coeff (k : ℕ) (f : PS K) (n : ℕ) :
    PowerSeries.coeff n (z87 k f) = if k ∣ n then PowerSeries.coeff (n / k) f else 0 :=
  coeff_mk n _
lemma z261 {k : ℕ} (hk : 0 < k) (f g : PS K) :
    z87 k (f * g) = z87 k f * z87 k g := by
  ext n
  rw [psPow_coeff, z78 (z87 k f) (z87 k g) n]
  by_cases hd : k ∣ n
  . rcases hd with ⟨m, rfl⟩
    rw [if_pos (dvd_mul_right k m), Nat.mul_div_cancel_left m hk, z78]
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
lemma z285 {k : ℕ} (hk : 0 < k) : z87 k (1 : PS K) = 1 := by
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
lemma z191 {u : PS ℤ} (hu0 : constantCoeff u = 1)
    (hsq : u * u = z87 2 u * z87 2 u) : u = 1 := by
  have h0 : PowerSeries.coeff 0 u = 1 := by simpa [coeff_zero_eq_constantCoeff] using hu0
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n u = if n = 0 then 1 else 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n = 0
      . subst hn; simpa using h0
      . rw [if_neg hn]
        have heq := congrArg (PowerSeries.coeff n) hsq
        rw [z78, z78] at heq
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
            PowerSeries.coeff k (z87 2 u) * PowerSeries.coeff (m.succ - k) (z87 2 u) = 0 := by
          refine sum_eq_zero fun k hk => ?_
          have hkle : k ≤ m.succ := Nat.lt_succ_iff.1 (mem_range.1 hk)
          have hpos : 0 < k \/ 0 < m.succ - k := by omega
          rcases hpos with h1 | h2
          . have : PowerSeries.coeff k (z87 2 u) = 0 := by
              rw [psPow_coeff]
              split_ifs with hd
              . have hlt : k / 2 < m.succ := by omega
                have hne : k / 2 ≠ 0 := by rcases hd with ⟨t, ht⟩; omega
                rw [ih (k / 2) hlt, if_neg hne]
              . rfl
            rw [this, zero_mul]
          . have : PowerSeries.coeff (m.succ - k) (z87 2 u) = 0 := by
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
noncomputable def z8 (c : K) (N : ℕ) : TS K :=
  ∏ k ∈ range N, (1 - z0 1 (k : ℤ) c)
lemma z28 (c : K) (N : ℕ) {m n : ℤ}
    (h : (z8 c N).coeff m n ≠ 0) :
    0 ≤ m /\ m ≤ (N : ℤ) /\ m * (m - 1) / 2 ≤ n := by
  induction N generalizing m n with
  | zero =>
    simp only [z8, range_zero, prod_empty] at h
    have hmn : m = 0 /\ n = 0 := by
      by_contra hne
      apply h
      change (if m = 0 /\ n = 0 then (1 : K) else 0) = 0
      rw [if_neg hne]
    rcases hmn with ⟨rfl, rfl⟩; norm_num
  | succ N ih =>
    rw [z8, prod_range_succ, mul_sub, mul_one, mul_comm _ (z0 1 (N : ℤ) c),
      sub_coeff, monomial_mul_coeff] at h
    by_cases h1 : (z8 c N).coeff m n ≠ 0
    . obtain ⟨h0, hle, htri⟩ := ih h1
      exact ⟨h0, by omega, htri⟩
    . push Not at h1
      have h2 : (z8 c N).coeff (m - 1) (n - (N : ℤ)) ≠ 0 := by
        intro h0; apply h
        change (z8 c N).coeff m n - c * (z8 c N).coeff (m - 1) (n - (N : ℤ)) = 0
        rw [h1, h0, mul_zero, sub_zero]
      obtain ⟨h0, hle, htri⟩ := ih h2
      have htp := z294 m
      refine ⟨by omega, by omega, ?_⟩
      have : (m - 1) * (m - 2) / 2 ≤ n - (N : ℤ) := by
        have hsub : m - 1 - 1 = m - 2 := by ring
        rwa [<- hsub]
      omega
lemma z229 (c : K) {m n : ℤ} {N : ℕ} (hN : n < (N : ℤ)) :
    (z8 c (N + 1)).coeff m n = (z8 c N).coeff m n := by
  rw [z8, prod_range_succ, mul_sub, mul_one, mul_comm _ (z0 1 (N : ℤ) c),
    sub_coeff, monomial_mul_coeff]
  have h0 : (z8 c N).coeff (m - 1) (n - (N : ℤ)) = 0 := by
    by_contra hne
    obtain ⟨hm0, _, htri⟩ := z28 c N hne
    have htri0 : 0 ≤ (m - 1) * (m - 1 - 1) / 2 := by
      have : 0 ≤ (m - 1) * (m - 1 - 1) := by
        by_cases h1 : m - 1 = 0
        . simp [h1]
        . have : 1 ≤ m - 1 := by omega
          nlinarith
      omega
    omega
  change (z8 c N).coeff m n - c * (z8 c N).coeff (m - 1) (n - (N : ℤ)) =
    (z8 c N).coeff m n
  rw [h0, mul_zero, sub_zero]
lemma z212 (c : K) {m n : ℤ} {M N : ℕ} (hN : n < (N : ℤ)) (hMN : N ≤ M) :
    (z8 c M).coeff m n = (z8 c N).coeff m n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction d with
  | zero => simp
  | succ d ih =>
    rw [<- add_assoc, z229 c (by omega), ih (by omega)]
noncomputable def z12 (c : K) : TS K where
  coeff := fun m n => if 0 ≤ n then (z8 c (n.toNat + 1)).coeff m n else 0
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
    obtain ⟨hm0, _, htri⟩ := z28 c (n.toNat + 1) hne
    have hmle : m ≤ B := by
      by_contra hgt
      push Not at hgt
      have h2 : m * (m - 1) = 2 * (m * (m - 1) / 2) := by
        rcases z59 m with ⟨t, ht⟩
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
lemma z20 (c : K) {m n : ℤ} {N : ℕ} (hN : n < (N : ℤ)) :
    (z12 c).coeff m n = (z8 c N).coeff m n := by
  change (if 0 ≤ n then (z8 c (n.toNat + 1)).coeff m n else 0) = _
  by_cases hn0 : 0 ≤ n
  . rw [if_pos hn0]
    have hle : n.toNat + 1 ≤ N := by omega
    exact (z212 c (by omega) hle).symm
  . rw [if_neg hn0]
    symm
    by_contra hne
    obtain ⟨hm0, _, htri⟩ := z28 c N hne
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      . simp [h0]
      . have : 1 ≤ m := by omega
        nlinarith
    omega
lemma z31 (c : K) {m n : ℤ} (h : (z12 c).coeff m n ≠ 0) :
    0 ≤ m /\ m * (m - 1) / 2 ≤ n := by
  have h' : (z8 c (max 0 n).toNat.succ).coeff m n ≠ 0 := by
    rwa [<- z20 c (by omega)]
  obtain ⟨h1, _, h3⟩ := z28 c _ h'
  exact ⟨h1, h3⟩
lemma z144 (c : K) :
    (1 - z0 1 0 c) * z5 1 (z12 c) = z12 c := by
  apply z21; intro m n
  have hfin : ∀ N : ℕ, (1 - z0 1 0 c) * z5 1 (z8 c N) = z8 c (N + 1) := by
    intro N
    change (1 - z0 1 0 c) * z257 1 (z8 c N) = z8 c (N + 1)
    rw [z8, z8, map_prod (z257 1), Finset.prod_range_succ', mul_comm]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    rw [map_sub, map_one]
    change 1 - z5 1 (z0 1 (k : ℤ) c) = 1 - z0 1 ((k + 1 : ℕ) : ℤ) c
    rw [z25]; push_cast; simp
  let N : ℕ := (max 0 (n - m + 1) + max 0 (n + 1)).toNat + 2
  have hL : ((1 - z0 1 0 c) * z5 1 (z12 c)).coeff m n =
      ((1 - z0 1 0 c) * z5 1 (z8 c N)).coeff m n := by
    simp only [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, shiftZ_coeff, sub_zero, one_mul]
    have h1 : n - m < (N : ℤ) := by dsimp [N]; omega
    have h2 : n - (m - 1) < (N : ℤ) := by dsimp [N]; omega
    rw [z20 c h1, z20 c h2]
  have hltN : n < ((N + 1 : ℕ) : ℤ) := by dsimp [N]; omega
  rw [hL, hfin N, z20 c hltN]
lemma z196 (c : K) :
    z12 c * z12 (-c) = z70 2 (by norm_num) (z12 (c * c)) := by
  have hfin : ∀ N : ℕ, z8 c N * z8 (-c) N =
      z70 2 (by norm_num) (z8 (c * c) N) := by
    intro N
    change z8 c N * z8 (-c) N = z271 2 (by norm_num) (z8 (c * c) N)
    rw [z8, z8, z8, <- Finset.prod_mul_distrib,
      map_prod (z271 2 (by norm_num))]
    refine prod_congr rfl fun k _ => ?_
    have h1 : (1 - z0 1 (k : ℤ) c) * (1 - z0 1 (k : ℤ) (-c)) =
        1 - z0 2 (2 * (k : ℤ)) (c * c) := by
      have hmul : z0 1 (k : ℤ) c * z0 1 (k : ℤ) (-c) =
          z0 2 (2 * (k : ℤ)) (-(c * c)) := by
        rw [z7]; congr 1 <;> ring
      have hsum : z0 1 (k : ℤ) c + z0 1 (k : ℤ) (-c) = 0 := by
        apply z21; intro a b; simp [z0]; split_ifs <;> ring
      have hneg : -(z0 2 (2 * (k : ℤ)) (-(c * c))) = z0 2 (2 * (k : ℤ)) (c * c) := by
        apply z21; intro a b; simp [z0]; split_ifs <;> ring
      calc (1 - z0 1 (k : ℤ) c) * (1 - z0 1 (k : ℤ) (-c))
          = 1 - (z0 1 (k : ℤ) c + z0 1 (k : ℤ) (-c)) +
              z0 1 (k : ℤ) c * z0 1 (k : ℤ) (-c) := by ring
        _ = 1 + z0 2 (2 * (k : ℤ)) (-(c * c)) := by rw [hsum, sub_zero, hmul]
        _ = 1 - z0 2 (2 * (k : ℤ)) (c * c) := by rw [<- hneg]; ring
    rw [h1, map_sub, map_one]
    congr 1
    classical
    apply z21; intro a b
    change (z0 2 (2 * (k : ℤ)) (c * c)).coeff a b =
      (z70 2 (by norm_num) (z0 1 (k : ℤ) (c * c))).coeff a b
    rw [z32]
    simp only [z0]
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
  apply z21; intro m n
  let N : ℕ := (max 0 n).toNat + 2
  have hLHS : (z12 c * z12 (-c)).coeff m n =
      (z8 c N * z8 (-c) N).coeff m n := by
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
          rcases z59 p.1 with ⟨t, ht⟩
          rw [ht, mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
        have hN2 : (2 : ℤ) ≤ (N : ℤ) := by dsimp [N]; omega
        have : 2 * (N : ℤ) < p.1 * (p.1 - 1) := by nlinarith
        have : p.2 ≤ (N : ℤ) := by dsimp [N]; omega
        omega
      exact mem_product.2 ⟨mem_Icc.2 ⟨ha1, hp1le⟩, mem_Icc.2 ⟨h01, by dsimp [N] at *; omega⟩⟩
    change (mul (z12 c) (z12 (-c))).coeff m n =
      (mul (z8 c N) (z8 (-c) N)).coeff m n
    rw [z10 _ _ m n S (hmem _ _ (fun _ _ h => z31 c h) (fun _ _ h => z31 (-c) h)),
      z10 _ _ m n S (hmem _ _
        (fun _ _ h => let ⟨h1, _, h3⟩ := z28 c N h; ⟨h1, h3⟩)
        (fun _ _ h => let ⟨h1, _, h3⟩ := z28 (-c) N h; ⟨h1, h3⟩))]
    refine sum_congr rfl fun p hp => ?_
    have hp2 := mem_Icc.1 (mem_product.1 hp).2
    by_cases hle : p.2 ≤ n
    . have h1 : p.2 < (N : ℤ) := by dsimp [N]; omega
      have h2 : n - p.2 < (N : ℤ) := by dsimp [N]; omega
      rw [z20 c h1, z20 (-c) h2]
    . have h0a : (z12 (-c)).coeff (m - p.1) (n - p.2) = 0 := by
        by_contra hne; obtain ⟨ha, hb⟩ := z31 (-c) hne
        have := hnonneg (m - p.1) ha; omega
      have h0b : (z8 (-c) N).coeff (m - p.1) (n - p.2) = 0 := by
        by_contra hne; obtain ⟨ha, _, hb⟩ := z28 (-c) N hne
        have := hnonneg (m - p.1) ha; omega
      rw [h0a, h0b, mul_zero, mul_zero]
  rw [hLHS, hfin N, z32, z32]
  split_ifs with hd
  . have hlt : n / ((2 : ℕ) : ℤ) < (N : ℤ) := by dsimp [N]; omega
    exact (z20 (c * c) hlt).symm
  . rfl
noncomputable def z16 (c : K) : TS K :=
  z100 (z5 1 (z12 c))
lemma z258 (c : K) :
    z5 1 (z16 c) = (1 - z0 (-1) 0 c) * z16 c := by
  unfold z16
  have h2 : z100 (1 - z0 1 0 c) * z100 (z5 1 (z12 c)) = z100 (z12 c) := by
    rw [<- z200, z144]
  have h3 : z100 (1 - z0 1 0 c) = 1 - z0 (-1) 0 c := by
    change z295 (1 - z0 1 0 c) = _
    rw [map_sub, map_one]; exact congrArg (1 - ·) (z225 1 0 c)
  rw [h3] at h2
  have h4 : z5 1 (z100 (z5 1 (z12 c))) = z100 (z12 c) := by
    rw [z287, z86]
    apply z21; intro m n; simp [shiftZ_coeff]
  rw [h4, h2]
noncomputable def z6 (c : Kˣ) : TS K :=
  z12 (c : K) * z16 ((c⁻¹ : Kˣ) : K)
lemma z95 (c : Kˣ) :
    z0 1 0 (c : K) * z5 1 (z6 c) = -z6 c := by
  have h1 : (1 - z0 1 0 (c : K)) * z5 1 (z6 c) =
      z12 (c : K) * ((1 - z0 (-1) 0 ((c⁻¹ : Kˣ) : K)) * z16 ((c⁻¹ : Kˣ) : K)) := by
    rw [z6, z23, <- mul_assoc, z144, z258]
  have h2 : (1 - z0 1 0 (c : K)) * (z0 1 0 (c : K) * z5 1 (z6 c) + z6 c) = 0 := by
    have hm : (1 - z0 1 0 (c : K)) * (z0 1 0 (c : K) * z5 1 (z6 c)) =
        z0 1 0 (c : K) * ((1 - z0 1 0 (c : K)) * z5 1 (z6 c)) := by ring
    rw [mul_add, hm, h1]
    have hkey : z0 1 0 (c : K) * (1 - z0 (-1) 0 ((c⁻¹ : Kˣ) : K)) + (1 - z0 1 0 (c : K)) = 0 := by
      rw [mul_sub, mul_one, z7]
      have hunit : (c : K) * ((c⁻¹ : Kˣ) : K) = 1 := Units.mul_inv c
      have h10 : z0 (1 + -1) (0 + 0) ((c : K) * ((c⁻¹ : Kˣ) : K)) = 1 := by
        rw [hunit]; rfl
      rw [h10]; ring
    calc z0 1 0 (c : K) * (z12 (c : K) * ((1 - z0 (-1) 0 ((c⁻¹ : Kˣ) : K)) * z16 ((c⁻¹ : Kˣ) : K))) +
          (1 - z0 1 0 (c : K)) * z6 c
        = (z0 1 0 (c : K) * (1 - z0 (-1) 0 ((c⁻¹ : Kˣ) : K)) + (1 - z0 1 0 (c : K))) *
          (z12 (c : K) * z16 ((c⁻¹ : Kˣ) : K)) := by unfold z6; ring
      _ = 0 := by rw [hkey, zero_mul]
  have h0 := z63 (a := 1) (b := 0) (by norm_num) (c : K) h2
  exact eq_neg_of_add_eq_zero_left h0
lemma z282 :
    z6 (1 : Kˣ) * z45 (-1 : Kˣ) (z6 (1 : Kˣ)) =
      z70 2 (by norm_num) (z6 (1 : Kˣ)) := by
  have hs1 : z45 (-1 : Kˣ) (z12 (1 : K)) = z12 (-1 : K) := by
    apply z21; intro m n
    let N : ℕ := (max 0 n).toNat + 2
    have hfin : ∀ M : ℕ, z45 (-1 : Kˣ) (z8 (1 : K) M) = z8 (-1 : K) M := by
      intro M
      change z179 (-1 : Kˣ) (z8 (1 : K) M) = z8 (-1 : K) M
      rw [z8, z8, map_prod (z179 (-1 : Kˣ))]
      refine prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]
      change 1 - z45 (-1 : Kˣ) (z0 1 (k : ℤ) (1 : K)) = 1 - z0 1 (k : ℤ) (-1 : K)
      rw [z121]; simp
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    simp only [scaleZ_coeff]
    rw [z20 (1 : K) hlt, z20 (-1 : K) hlt]
    exact congrArg (fun g : TS K => g.coeff m n) (hfin N)
  have hs2 : z45 (-1 : Kˣ) (z16 (1 : K)) = z16 (-1 : K) := by
    unfold z16
    have hcomm : ∀ f : TS K, z45 (-1 : Kˣ) (z100 (z5 1 f)) =
        z100 (z5 1 (z45 (-1 : Kˣ) f)) := by
      intro f; apply z21; intro m n
      simp only [scaleZ_coeff, flipZ_coeff, shiftZ_coeff]
      have hinv : ((((-1 : Kˣ) ^ m : Kˣ) : K)) = ((((-1 : Kˣ) ^ (-m) : Kˣ) : K)) := by
        rw [zpow_neg]
        have : ((-1 : Kˣ)⁻¹ : Kˣ) = (-1 : Kˣ) := by ext; simp
        rw [<- inv_zpow, this]
      rw [hinv]
    rw [hcomm, hs1]
  have hneg : z16 (1 : K) * z16 (-1 : K) =
      z70 2 (by norm_num) (z16 (1 : K)) := by
    unfold z16
    rw [<- z200, <- z23, z196]
    simp only [mul_one]
    apply z21; intro m n
    rw [flipZ_coeff, shiftZ_coeff, z32, z32]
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
  rw [z6, z195, val_one, inv_one, val_one, hs1, hs2]
  have hr : z12 (1 : K) * z16 (1 : K) * (z12 (-1 : K) * z16 (-1 : K)) =
      (z12 (1 : K) * z12 (-1 : K)) * (z16 (1 : K) * z16 (-1 : K)) := by ring
  rw [hr, z196, hneg, <- z230]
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
lemma z41 (k : ℕ) (hk : 0 < k) (f : TS K) (m n : ℤ) :
    (powQ k hk f).coeff m n = if (k : ℤ) ∣ n then f.coeff m (n / (k : ℤ)) else 0 := rfl
lemma z252 (k : ℕ) (hk : 0 < k) (f g : TS K) :
    powQ k hk (f * g) = powQ k hk f * powQ k hk g := by
  classical
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  have hkne : (k : ℤ) ≠ 0 := ne_of_gt hk0
  apply z21; intro m n
  change (powQ k hk (mul f g)).coeff m n = (mul (powQ k hk f) (powQ k hk g)).coeff m n
  by_cases hd : (k : ℤ) ∣ n
  . rcases hd with ⟨b, rfl⟩
    rw [z41, if_pos (dvd_mul_right _ _), mul_ediv_cancel_left b hkne]
    let sf := (f.finite_below 0 (b - g.minSlope 0)).toFinset
    let sf' := sf.image (fun p : ℤ × ℤ => (p.1, (k : ℤ) * p.2))
    rw [z10 f g m b sf, z10 (powQ k hk f) (powQ k hk g) m ((k : ℤ) * b) sf']
    . rw [sum_image (by
        intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (mul_left_cancel₀ hkne h.2))]
      refine sum_congr rfl fun p _ => ?_
      have h2 : (k : ℤ) * b - (k : ℤ) * p.2 = (k : ℤ) * (b - p.2) := by ring
      rw [z41, z41, h2]
      simp [mul_ediv_cancel_left _ hkne]
    . intro p hf hg
      have hp : (k : ℤ) ∣ p.2 := by by_contra h; exact hf (by rw [z41, if_neg h])
      rcases hp with ⟨p2, hp2⟩
      have hf' : f.coeff p.1 p2 ≠ 0 := by
        rw [z41, hp2, if_pos (dvd_mul_right _ _), mul_ediv_cancel_left _ hkne] at hf; exact hf
      have hg' : g.coeff (m - p.1) (b - p2) ≠ 0 := by
        have h2 : (k : ℤ) * b - p.2 = (k : ℤ) * (b - p2) := by rw [hp2]; ring
        rw [z41, h2, if_pos (dvd_mul_right _ _), mul_ediv_cancel_left _ hkne] at hg; exact hg
      have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
      refine mem_image.2 ⟨(p.1, p2), ?_, Prod.ext rfl hp2.symm⟩
      exact (mtf _).2 ⟨by simp; omega, hf'⟩
    . intro p hf hg
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (mtf _).2 ⟨by simp; omega, hf⟩
  . rw [z41, if_neg hd]
    rw [z10 (powQ k hk f) (powQ k hk g) m n ∅]
    . simp
    . intro p hf hg
      have hp1 : (k : ℤ) ∣ p.2 := by by_contra h; exact hf (by rw [z41, if_neg h])
      have hp2 : (k : ℤ) ∣ n - p.2 := by by_contra h; exact hg (by rw [z41, if_neg h])
      exfalso; apply hd
      have hn : p.2 + (n - p.2) = n := by ring
      exact hn ▸ dvd_add hp1 hp2
noncomputable def z176 : PS K :=
  PowerSeries.mk fun n =>
    ∑ v ∈ Icc (-(n : ℤ)) (n : ℤ),
      if (n : ℤ) = v * v then (if Even v then (1 : K) else -1) else 0
lemma z246 (n : ℕ) :
    PowerSeries.coeff n (z176 (K := K)) =
      ∑ v ∈ Icc (-(n : ℤ)) (n : ℤ),
        if (n : ℤ) = v * v then (if Even v then (1 : K) else -1) else 0 :=
  coeff_mk n _
lemma z160 :
    z4 (1 : Kˣ) 1 (powQ 2 (by norm_num) (z33 (K := K))) = z176 := by
  classical
  ext n
  rw [evalZPS_coeff, z246]
  rw [z1 (1 : Kˣ) 1 (powQ 2 (by norm_num) z33) (n : ℤ) (Icc (-(n : ℤ)) (n : ℤ))]
  . refine sum_congr rfl fun v _ => ?_
    rw [one_zpow, val_one, mul_one, z41]
    have h2 : v * (v - 1) = 2 * (v * (v - 1) / 2) := by
      rcases z59 v with ⟨t, ht⟩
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
    rw [z41] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    have hdiv : ((n : ℤ) - 1 * m) / ((2 : ℕ) : ℤ) = m * (m - 1) / 2 := by
      by_contra h
      exact hm (by
        change (if ((n : ℤ) - 1 * m) / ((2 : ℕ) : ℤ) = m * (m - 1) / 2 then (if Even m then (1 : K) else -1) else 0) = 0
        rw [if_neg h])
    have h2 : m * (m - 1) = 2 * (m * (m - 1) / 2) := by
      rcases z59 m with ⟨t, ht⟩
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
lemma z268 :
    z33 (K := K) * z45 (-1 : Kˣ) (z33 (K := K)) =
      z3 (z176 (K := K)) * z70 2 (by norm_num) (z33 (K := K)) := by
  classical
  apply z21; intro m n
  let B : ℤ := |m| + |n| + 4
  let S : Finset (ℤ × ℤ) := (Icc (-B) B).image (fun a => (a, a * (a - 1) / 2))
  have hLHS : (z33 (K := K) * z45 (-1 : Kˣ) z33).coeff m n =
      ∑ a ∈ Icc (-B) B,
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0 := by
    change (mul z33 (z45 (-1 : Kˣ) z33)).coeff m n = _
    rw [z10 z33 (z45 (-1 : Kˣ) z33) m n S]
    . rw [sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
      refine sum_congr rfl fun a _ => ?_
      simp only [scaleZ_coeff, z33, ↓reduceIte]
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
        by_contra h; exact hf (by simp [z33, h])
      have hq2 : n - p.2 = (m - p.1) * (m - p.1 - 1) / 2 := by
        by_contra h; exact hg (by simp only [scaleZ_coeff, z33, if_neg h, mul_zero])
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
          rcases z59 p.1 with ⟨t, ht⟩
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
    have hRHS : (z3 (z176 (K := K)) * z70 2 (by norm_num) z33).coeff (u + u) n =
        if 0 ≤ n - 2 * (u * (u - 1) / 2) then
          (if Even u then (1 : K) else -1) *
            PowerSeries.coeff (n - 2 * (u * (u - 1) / 2)).toNat (z176 (K := K))
        else 0 := by
      change (mul (z3 z176) (z70 2 (by norm_num) z33)).coeff (u + u) n = _
      rw [z10 _ _ (u + u) n {(0, n - 2 * (u * (u - 1) / 2))}]
      . simp only [sum_singleton, embedPS_coeff, sub_zero, z32, true_and]
        have hsub : n - (n - 2 * (u * (u - 1) / 2)) = ((2 : ℕ) : ℤ) * (u * (u - 1) / 2) := by
          push_cast; ring
        rw [hsub]
        have hd2 : ((2 : ℕ) : ℤ) ∣ u + u /\ ((2 : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) * (u * (u - 1) / 2) :=
          ⟨h2, dvd_mul_right _ _⟩
        have hj : (z70 2 (by norm_num) (z33 (K := K))).coeff (u + u)
            (((2 : ℕ) : ℤ) * (u * (u - 1) / 2)) = if Even u then (1 : K) else -1 := by
          rw [z32, if_pos hd2, hdiv, mul_ediv_cancel_left _ (by norm_num)]
          simp [z33]
        rw [<- z32 2 (by norm_num) (z33 (K := K)), hj]
        split_ifs <;> ring
      . intro p hf hg
        have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [z32] at hg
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
        rcases z59 a with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
      have h2' : (u + u - a) * (u + u - a - 1) = 2 * ((u + u - a) * (u + u - a - 1) / 2) := by
        rcases z59 (u + u - a) with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
      have h3 : u * (u - 1) = 2 * (u * (u - 1) / 2) := by
        rcases z59 u with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
      linarith
    by_cases hnn : 0 ≤ n - 2 * (u * (u - 1) / 2)
    . rw [if_pos hnn, z246, mul_sum]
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
    have hRHS0 : (z3 (z176 (K := K)) * z70 2 (by norm_num) z33).coeff m n = 0 := by
      change (mul (z3 z176) (z70 2 (by norm_num) z33)).coeff m n = 0
      rw [z10 _ _ m n ∅]
      . simp
      . intro p hf hg
        have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [z32] at hg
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
            rcases z59 a with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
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
              rcases z59 a with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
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
lemma z52 (c : K) {m n : ℤ} (h : (z16 c).coeff m n ≠ 0) :
    m ≤ 0 /\ (-m) * (-m + 1) / 2 ≤ n := by
  unfold z16 at h
  rw [flipZ_coeff, shiftZ_coeff] at h
  obtain ⟨h1, h2⟩ := z31 c h
  have htri : (-m) * (-m + 1) / 2 = (-m) * (-m - 1) / 2 + (-m) := by
    rw [mul_comm (-m) (-m + 1)]
    exact z251 (-m)
  exact ⟨by omega, by omega⟩
lemma z13 (c : Kˣ) {m n : ℤ} (h : (z6 c).coeff m n ≠ 0) : 0 ≤ n := by
  classical
  change (mul (z12 (c : K)) (z16 ((c⁻¹ : Kˣ) : K))).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (z17 (z12 (c : K)) (z16 ((c⁻¹ : Kˣ) : K)) m n).toFinset,
      (z12 (c : K)).coeff p.1 p.2 * (z16 ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (mtf _).1 hp
  obtain ⟨ha1, hb1⟩ := z31 (c : K) hf
  obtain ⟨ha2, hb2⟩ := z52 ((c⁻¹ : Kˣ) : K) hg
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
lemma z125 : (z6 (1 : Kˣ)).coeff 0 0 = 1 := by
  classical
  change (mul (z12 (1 : K)) (z16 ((1⁻¹ : Kˣ) : K))).coeff 0 0 = 1
  rw [z10 _ _ 0 0 {(0, 0)}]
  . simp only [sum_singleton, sub_zero, inv_one, val_one]
    have h1 : (z12 (1 : K)).coeff 0 0 = 1 := by
      rw [z20 (1 : K) (N := 1) (by norm_num)]
      rw [z8, prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 /\ (0 : ℤ) = 0 then (1 : K) else 0) = 1
      simp
    have h2 : (z16 (1 : K)).coeff 0 0 = 1 := by
      unfold z16; rw [flipZ_coeff, shiftZ_coeff]; simp [h1]
    rw [h1, h2, mul_one]
  . intro p hf hg
    obtain ⟨ha1, hb1⟩ := z31 (1 : K) hf
    obtain ⟨ha2, hb2⟩ := z52 ((1⁻¹ : Kˣ) : K) hg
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
lemma z167 (a : PS K) (n : ℤ) :
    (z3 a * z33).coeff 0 n = if 0 ≤ n then PowerSeries.coeff n.toNat a else 0 := by
  classical
  change (mul (z3 a) z33).coeff 0 n = _
  rw [z10 (z3 a) z33 0 n {(0, n)}]
  . simp [embedPS_coeff, z33]
  . intro p hf hg
    have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
    rw [hp1.1, sub_zero] at hg
    have hp2 : n - p.2 = 0 := by by_contra h; exact hg (by simp [z33, h])
    exact mem_singleton.2 (Prod.ext hp1.1 (by omega))
lemma z181 :
    let a : PS K := PowerSeries.mk fun n => (z6 (1 : Kˣ)).coeff 0 (n : ℤ)
    z6 (1 : Kˣ) = z3 a * z33 := by
  intro a
  have hdiff : z6 (1 : Kˣ) - z3 a * z33 = 0 := by
    refine z198 (1 : Kˣ) ?_ ?_
    . rw [z192, z23, z69, mul_sub, z95, val_one]
      have h2 : z0 1 0 (1 : K) * (z3 a * z5 1 z33) =
          z3 a * (z0 1 0 (1 : K) * z5 1 z33) := by ring
      rw [h2, z280]; ring
    . intro n
      rw [sub_coeff, z167]
      by_cases hn : 0 ≤ n
      . lift n to ℕ using hn
        simp [a]
      . rw [if_neg hn, sub_zero]
        by_contra hne
        exact hn (z13 (1 : Kˣ) hne)
  exact sub_eq_zero.1 hdiff
noncomputable def z84 : PS K :=
  z146 (fun k => if k = 0 then 1 else if Odd k then 1 - X ^ k else 1)
lemma z197 (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n
      ((if k = 0 then (1 : PS K) else if Odd k then 1 - X ^ k else 1) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  split_ifs with ho
  . have hsub : (1 : PS K) - X ^ k - 1 = -(X ^ k) := by ring
    rw [hsub, map_neg, coeff_X_pow, if_neg (ne_of_lt h), neg_zero]
  . simp
lemma z145 :
    z84 (K := K) * z87 2 (eulerProd (K := K)) = eulerProd (K := K) := by
  have heven : z87 2 (eulerProd (K := K)) =
      z146 (fun k => if k = 0 then 1 else if Even k then 1 - X ^ k else 1) := by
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
    rw [z43 hcond (n := n) (N := 2 * (n + 1)) (by omega)]
    rw [psPow_coeff]
    have hfin : ∀ M : ℕ, z87 2 (∏ j ∈ range M, if j = 0 then (1 : PS K) else 1 - X ^ j) =
        ∏ k ∈ range (2 * M), if k = 0 then (1 : PS K) else if Even k then 1 - X ^ k else 1 := by
      intro M
      induction M with
      | zero => simp [z285 (by norm_num : 0 < 2)]
      | succ M ih =>
        rw [prod_range_succ, z261 (by norm_num : 0 < 2), ih]
        have h2M : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
        rw [h2M, prod_range_succ, prod_range_succ]
        have hodd : ¬ Even (2 * M + 1) := by rintro ⟨t, ht⟩; omega
        have hev : Even (2 * M) := ⟨M, by omega⟩
        have h2M1 : 2 * M + 1 ≠ 0 := by omega
        rw [if_neg h2M1, if_neg hodd, mul_one]
        congr 1
        by_cases hM : M = 0
        . subst hM; simp [z285 (by norm_num : 0 < 2)]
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
    have hmul : PowerSeries.coeff n (z87 2 (∏ j ∈ range (n + 1),
        if j = 0 then (1 : PS K) else 1 - X ^ j)) =
        if 2 ∣ n then PowerSeries.coeff (n / 2) (eulerProd (K := K)) else 0 := by
      rw [psPow_coeff]
      split_ifs with hd
      . exact (z43 (z107 (K := K)) (by omega)).symm
      . rfl
    rw [<- hmul, hfin (n + 1)]
  rw [z84, heven, z281 z197]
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
lemma z148 :
    z4 (1 : Kˣ) 1 (powQ 2 (by norm_num) (z12 (1 : K))) = z84 (K := K) := by
  ext n
  rw [evalZPS_coeff, z84, z43 z197 (n := n) (N := 2 * (n + 1)) (by omega)]
  have hfin : ∀ M : ℕ, z4 (1 : Kˣ) 1 (powQ 2 (by norm_num) (z8 (1 : K) M)) =
      ∏ k ∈ range (2 * M), if k = 0 then (1 : PS K) else if Odd k then 1 - X ^ k else 1 := by
    intro M
    induction M with
    | zero =>
      simp only [z8, range_zero, prod_empty, mul_zero]
      ext t; rw [evalZPS_coeff, z1 (1 : Kˣ) 1 _ (t : ℤ) {0}]
      . rw [sum_singleton, one_zpow, val_one, mul_one, z41, coeff_one]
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
        rw [z41] at hm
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
          rw [z41] at hne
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
      have hmin_fac : 0 ≤ (powQ 2 (by norm_num) (1 - z0 1 (M : ℤ) (1 : K))).minSlope 1 := by
        refine hmin1 _ fun a b hab => ?_
        by_cases h0 : a = 0 /\ b = 0
        . rcases h0 with ⟨rfl, rfl⟩; norm_num
        . by_cases h1 : a = 1 /\ b = (M : ℤ)
          . rcases h1 with ⟨rfl, rfl⟩; simp
          . exfalso; apply hab
            rw [sub_coeff]
            change (if a = 0 /\ b = 0 then (1 : K) else 0) - (if a = 1 /\ b = (M : ℤ) then (1 : K) else 0) = 0
            rw [if_neg h0, if_neg h1, sub_zero]
      have hstep : z8 (1 : K) (M + 1) = z8 (1 : K) M * (1 - z0 1 (M : ℤ) (1 : K)) :=
        prod_range_succ _ M
      rw [hstep, z252,
        z30 (1 : Kˣ) 1 (hmin1 _ (fun _ _ h => let ⟨h1, _, h3⟩ := z28 (1 : K) M h; ⟨h1, h3⟩)) hmin_fac,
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
      rw [z1 (1 : Kˣ) 1 _ (t : ℤ) {0, 1}]
      . rw [sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
        simp only [zpow_zero, zpow_one, val_one, mul_one, z41, sub_coeff]
        have ht0 : (if ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 * 0 then
            (1 : TS K).coeff 0 (((t : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ)) -
              (z0 1 (M : ℤ) (1 : K)).coeff 0 (((t : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ)) else 0) =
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
              (z0 1 (M : ℤ) (1 : K)).coeff 1 (((t : ℤ) - 1) / ((2 : ℕ) : ℤ)) else 0) =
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
        rw [z41] at hm
        have hd : ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
        rw [if_pos hd, sub_coeff] at hm
        by_contra hnot
        have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
        have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
        exact hm (by change (if m = 0 /\ _ then (1 : K) else 0) - (if m = 1 /\ _ then (1 : K) else 0) = 0; simp [hm0, hm1])
  rw [<- hfin (n + 1), evalZPS_coeff]
  let S : Finset ℤ := Icc (0 : ℤ) (n : ℤ)
  rw [z1 (1 : Kˣ) 1 _ (n : ℤ) S, z1 (1 : Kˣ) 1 _ (n : ℤ) S]
  . refine sum_congr rfl fun m hm => ?_
    have hm' := mem_Icc.1 hm
    rw [z41, z41]
    split_ifs with hd
    . congr 1
      exact z20 (1 : K) (by omega)
    . rfl
  . intro m hm
    rw [z41] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, _, h3⟩ := z28 (1 : K) (n + 1) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        . simp [h]
        . have : 1 ≤ m := by omega
          nlinarith
      omega
    exact mem_Icc.2 ⟨h1, by omega⟩
  . intro m hm
    rw [z41] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := z31 (1 : K) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        . simp [h]
        . have : 1 ≤ m := by omega
          nlinarith
      omega
    exact mem_Icc.2 ⟨h1, by omega⟩
lemma z205 :
    z4 (1 : Kˣ) 1 (powQ 2 (by norm_num) (z16 (1 : K))) = z84 (K := K) := by
  rw [<- z148]
  ext n
  rw [evalZPS_coeff, evalZPS_coeff]
  let S1 : Finset ℤ := Icc (-(n : ℤ)) 0
  let S2 : Finset ℤ := Icc 0 (n : ℤ)
  rw [z1 (1 : Kˣ) 1 _ (n : ℤ) S1, z1 (1 : Kˣ) 1 _ (n : ℤ) S2]
  . refine sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
    . intro m hm; have := mem_Icc.1 hm; exact mem_Icc.2 ⟨by omega, by omega⟩
    . intro _ _ _ _ h; omega
    . intro m hm; have := mem_Icc.1 hm; exact ⟨-m, mem_Icc.2 ⟨by omega, by omega⟩, by ring⟩
    . intro m _
      simp only [one_zpow, val_one, mul_one, z41, z16, flipZ_coeff, shiftZ_coeff]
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
    rw [z41] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := z31 (1 : K) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        . simp [h]
        . have : 1 ≤ m := by omega
          nlinarith
      omega
    exact mem_Icc.2 ⟨h1, by omega⟩
  . intro m hm
    rw [z41] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := z52 (1 : K) hm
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
theorem z190 :
    z3 (eulerProd (K := ℤ)) * z6 (1 : ℤˣ) = z33 (K := ℤ) := by
  let a : PS ℤ := PowerSeries.mk fun n => (z6 (1 : ℤˣ)).coeff 0 (n : ℤ)
  have hJ : z6 (1 : ℤˣ) = z3 a * z33 := z181
  have h1 : z87 2 a = a * a * z176 := by
    have hmul : z6 (1 : ℤˣ) * z45 (-1 : ℤˣ) (z6 (1 : ℤˣ)) =
        z70 2 (by norm_num) (z6 (1 : ℤˣ)) := z282
    rw [hJ, z195, z230] at hmul
    have hsc_a : z45 (-1 : ℤˣ) (z3 a) = z3 a := by
      classical
      apply z21; intro m n
      simp only [scaleZ_coeff, embedPS_coeff]
      by_cases h : m = 0 /\ 0 ≤ n
      . rcases h with ⟨rfl, hn⟩; simp [hn]
      . simp [h]
    have hpow_a : z70 2 (by norm_num) (z3 a) = z3 (z87 2 a) := by
      classical
      apply z21; intro m n
      rw [z32]
      by_cases h : m = 0 /\ 0 ≤ n
      . rcases h with ⟨rfl, hn⟩
        lift n to ℕ using hn
        have hrhs : (z3 (z87 2 a)).coeff 0 (n : ℤ) =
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
      . rw [embedPS_coeff (z87 2 a), if_neg h]
        by_cases hd : ((2 : ℕ) : ℤ) ∣ m /\ ((2 : ℕ) : ℤ) ∣ n
        . rw [if_pos hd, embedPS_coeff]
          rcases hd with ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩
          rw [mul_ediv_cancel_left m' (by norm_num), mul_ediv_cancel_left n' (by norm_num)]
          have h' : ¬ (m' = 0 /\ 0 ≤ n') := by
            rintro ⟨rfl, hn'⟩; apply h; exact ⟨by simp, by push_cast; omega⟩
          rw [if_neg h']
        . rw [if_neg hd]
    rw [hsc_a, hpow_a] at hmul
    have hL : z3 a * z33 * (z3 a * z45 (-1 : ℤˣ) z33) =
        z3 (a * a * z176) * z70 2 (by norm_num) z33 := by
      calc z3 a * z33 * (z3 a * z45 (-1 : ℤˣ) z33)
          = (z3 a * z3 a) * (z33 * z45 (-1 : ℤˣ) z33) := by ring
        _ = z3 (a * a) * (z3 z176 * z70 2 (by norm_num) z33) := by
            rw [<- z157, z268]
        _ = z3 (a * a * z176) * z70 2 (by norm_num) z33 := by
            rw [<- mul_assoc, <- z157]
    rw [hL] at hmul
    ext n
    have heq := congrArg (fun g : TS ℤ => g.coeff 0 (n : ℤ)) hmul
    have h0 : ∀ f : PS ℤ, (z3 f * z70 2 (by norm_num) z33).coeff 0 (n : ℤ) =
        PowerSeries.coeff n f := by
      intro f
      classical
      change (mul (z3 f) (z70 2 (by norm_num) z33)).coeff 0 (n : ℤ) = _
      rw [z10 _ _ 0 (n : ℤ) {(0, (n : ℤ))}]
      . simp [embedPS_coeff, z32, z33]
      . intro p hf hg
        have hp1 : p.1 = 0 /\ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [z32, hp1.1, sub_zero] at hg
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
  have h2 : z87 2 a * z176 = z84 * z84 := by
    have hpow := congrArg (powQ 2 (by norm_num)) hJ
    rw [z252, z6, z252] at hpow
    simp only [val_one, inv_one] at hpow
    have hmin_pos : 0 ≤ (powQ 2 (by norm_num) (z12 (1 : ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      . rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((mtf _).1 hp).2
        rw [z41] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        obtain ⟨ha, hb⟩ := z31 (1 : ℤ) hne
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
    have hmin_neg : 0 ≤ (powQ 2 (by norm_num) (z16 (1 : ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      . rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((mtf _).1 hp).2
        rw [z41] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        obtain ⟨ha, hb⟩ := z52 (1 : ℤ) hne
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
    have hmin_a : 0 ≤ (powQ 2 (by norm_num) (z3 a)).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      . rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((mtf _).1 hp).2
        rw [z41] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        have hp1 : p.1 = 0 /\ 0 ≤ p.2 / ((2 : ℕ) : ℤ) := by
          by_contra h; exact hne (by rw [embedPS_coeff, if_neg h])
        rcases hd with ⟨b, hb2⟩
        rw [hb2, mul_ediv_cancel_left b (by norm_num)] at hp1
        rw [hp1.1, hb2]; push_cast; omega
      . exact le_refl 0
    have hmin_j : 0 ≤ (powQ 2 (by norm_num) (z33 (K := ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      . rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((mtf _).1 hp).2
        rw [z41] at hne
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
          rcases z59 p.1 with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
        have hsq : 0 ≤ p.1 * p.1 := mul_self_nonneg p.1
        push_cast at hb2; linarith
      . exact le_refl 0
    have heval := congrArg (z4 (1 : ℤˣ) 1) hpow
    rw [z30 (1 : ℤˣ) 1 hmin_pos hmin_neg, z30 (1 : ℤˣ) 1 hmin_a hmin_j] at heval
    rw [z148, z205, z160] at heval
    have hea : z4 (1 : ℤˣ) 1 (powQ 2 (by norm_num) (z3 a)) = z87 2 a := by
      ext n
      rw [evalZPS_coeff, z1 (1 : ℤˣ) 1 _ (n : ℤ) {0}]
      . rw [sum_singleton, zpow_zero, val_one, mul_one, z41, psPow_coeff]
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
        rw [z41] at hm
        have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
        rw [if_pos hd] at hm
        rw [mem_singleton]
        by_contra hne; exact hm (by rw [embedPS_coeff, if_neg (fun h => hne h.1)])
    rw [hea] at heval
    exact heval.symm
  have hu_sq : (a * eulerProd) * (a * eulerProd) =
      z87 2 (a * eulerProd) * z87 2 (a * eulerProd) := by
    rw [z261 (by norm_num : 0 < 2)]
    calc (a * eulerProd) * (a * eulerProd)
        = (a * a) * (eulerProd * eulerProd) := by ring
      _ = (a * a) * ((z84 * z87 2 eulerProd) * (z84 * z87 2 eulerProd)) := by
          rw [z145]
      _ = (a * a) * (z84 * z84) * (z87 2 eulerProd * z87 2 eulerProd) := by ring
      _ = (a * a) * (z87 2 a * z176) * (z87 2 eulerProd * z87 2 eulerProd) := by rw [<- h2]
      _ = (a * a * z176) * z87 2 a * (z87 2 eulerProd * z87 2 eulerProd) := by ring
      _ = (z87 2 a * z87 2 a) * (z87 2 eulerProd * z87 2 eulerProd) := by rw [<- h1]
      _ = z87 2 a * z87 2 eulerProd * (z87 2 a * z87 2 eulerProd) := by ring
  have hu0 : constantCoeff (a * eulerProd) = 1 := by
    rw [map_mul, z112, mul_one, <- coeff_zero_eq_constantCoeff]
    dsimp [a]; rw [coeff_mk]; exact z125
  have hu : a * eulerProd = 1 := z191 hu0 hu_sq
  calc z3 eulerProd * z6 (1 : ℤˣ)
      = z3 eulerProd * (z3 a * z33) := by rw [hJ]
    _ = (z3 (a * eulerProd)) * z33 := by rw [<- mul_assoc, <- z157, mul_comm a eulerProd]
    _ = z3 1 * z33 := by rw [hu]
    _ = z33 := by rw [show z3 (1 : PS ℤ) = 1 from map_one z273, one_mul]
theorem z72 (c : Kˣ) :
    z3 (eulerProd (K := K)) * z6 c = z45 c (z33 (K := K)) := by
  have h1 : z3 (eulerProd (K := K)) * z6 (1 : Kˣ) = z33 (K := K) := by
    let φ : ℤ →+* K := Int.castRingHom K
    have hmap := congrArg (z110 φ) z190
    rw [map_mul] at hmap
    have heul : z15 φ (z3 (eulerProd (K := ℤ))) = z3 (eulerProd (K := K)) := by
      classical
      apply z21; intro m n
      simp only [z34, embedPS_coeff]
      split_ifs with h
      . have hfin : ∀ N : ℕ, (pF φ) (∏ k ∈ range N,
            if k = 0 then (1 : PS ℤ) else 1 - X ^ k) =
            ∏ k ∈ range N, if k = 0 then (1 : PS K) else 1 - X ^ k := by
          intro N; rw [map_prod]
          refine prod_congr rfl fun k _ => by split_ifs <;> simp
        rw [eulerProd, eulerProd, z43 (z107 (K := ℤ)) (lt_succ_self _),
          z43 (z107 (K := K)) (lt_succ_self _),
          <- coeff_map, hfin]
      . simp
    have hqp : z15 φ (z12 (1 : ℤ)) = z12 (1 : K) := by
      apply z21; intro m n
      let N : ℕ := (max 0 n).toNat + 2
      have hlt : n < (N : ℤ) := by dsimp [N]; omega
      rw [z34, z20 (1 : ℤ) hlt, z20 (1 : K) hlt]
      have hfin : z110 φ (z8 (1 : ℤ) N) = z8 (1 : K) N := by
        rw [z8, z8, map_prod]
        refine prod_congr rfl fun k _ => ?_
        rw [map_sub, map_one]
        congr 1; classical apply z21; intro a b; simp [z110, z34, z0]
      exact congrArg (fun g : TS K => g.coeff m n) hfin
    have hqn : z15 φ (z16 (1 : ℤ)) = z16 (1 : K) := by
      unfold z16
      have : ∀ f : TS ℤ, z15 φ (z100 (z5 1 f)) = z100 (z5 1 (z15 φ f)) :=
        fun _ => z21 fun _ _ => rfl
      rw [this, hqp]
    have hJ : z15 φ (z6 (1 : ℤˣ)) = z6 (1 : Kˣ) := by
      change z110 φ (z12 (1 : ℤ) * z16 (1 : ℤ)) = z12 (1 : K) * z16 (1 : K)
      rw [map_mul]; exact congrArg₂ (· * ·) hqp hqn
    have hj : z15 φ (z33 (K := ℤ)) = z33 (K := K) := by
      classical apply z21; intro m n
      simp only [z34, z33]; split_ifs <;> simp
    change z15 φ (z3 eulerProd) * z15 φ (z6 1) = z15 φ z33 at hmap
    rwa [heul, hJ, hj] at hmap
  have hsc := congrArg (z179 c) h1
  rw [map_mul] at hsc
  have hsc_e : z45 c (z3 (eulerProd (K := K))) = z3 (eulerProd (K := K)) := by
    classical apply z21; intro m n
    simp only [scaleZ_coeff, embedPS_coeff]
    by_cases h : m = 0 /\ 0 ≤ n
    . rcases h with ⟨rfl, hn⟩; simp [hn]
    . simp [h]
  have hsc_p : z45 c (z12 (1 : K)) = z12 (c : K) := by
    apply z21; intro m n
    let N : ℕ := (max 0 n).toNat + 2
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    simp only [scaleZ_coeff]
    rw [z20 (1 : K) hlt, z20 (c : K) hlt]
    have hfin : z179 c (z8 (1 : K) N) = z8 (c : K) N := by
      rw [z8, z8, map_prod]
      refine prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]; change 1 - z45 c (z0 1 (k : ℤ) 1) = _; rw [z121]; simp
    exact congrArg (fun g : TS K => g.coeff m n) hfin
  have hsc_n : z45 c (z16 (1 : K)) = z16 ((c⁻¹ : Kˣ) : K) := by
    unfold z16
    have hcomm : z45 c (z100 (z5 1 (z12 (1 : K)))) =
        z100 (z5 1 (z45 c⁻¹ (z12 (1 : K)))) := by
      apply z21; intro m n
      simp only [scaleZ_coeff, flipZ_coeff, shiftZ_coeff, inv_zpow, zpow_neg, inv_inv]
    rw [hcomm]
    have hfin_inv : z45 c⁻¹ (z12 (1 : K)) = z12 ((c⁻¹ : Kˣ) : K) := by
      apply z21; intro m n
      let N : ℕ := (max 0 n).toNat + 2
      have hlt : n < (N : ℤ) := by dsimp [N]; omega
      simp only [scaleZ_coeff]
      rw [z20 (1 : K) hlt, z20 ((c⁻¹ : Kˣ) : K) hlt]
      have hfin : z179 c⁻¹ (z8 (1 : K) N) = z8 ((c⁻¹ : Kˣ) : K) N := by
        rw [z8, z8, map_prod]
        refine prod_congr rfl fun k _ => ?_
        rw [map_sub, map_one]; change 1 - z45 c⁻¹ (z0 1 (k : ℤ) 1) = _; rw [z121]; simp
      exact congrArg (fun g : TS K => g.coeff m n) hfin
    rw [hfin_inv]
  have hsc_J : z45 c (z6 (1 : Kˣ)) = z6 c := by
    rw [z6, z6, z195, val_one, inv_one, val_one, hsc_p, hsc_n]
  change z45 c (z3 eulerProd) * z45 c (z6 1) = z45 c z33 at hsc
  rwa [hsc_e, hsc_J] at hsc
open ThetaSeries
variable {K : Type*} [CommRing K]
def z19 (f : TS K) : TS K where
  coeff := fun m n => (m : K) * f.coeff m n
  finite_below := fun r N =>
    (f.finite_below r N).subset fun ⟨m, n⟩ ⟨hle, hne⟩ =>
      ⟨hle, fun h => hne (by simp [h])⟩
lemma z103 (f : TS K) (m n : ℤ) :
    (z19 f).coeff m n = (m : K) * f.coeff m n := rfl
lemma z143 (f g : TS K) : z19 (f + g) = z19 f + z19 g := by
  apply z21; intro m n; simp only [z103, add_coeff]; ring
lemma z274 (f : TS K) : z19 (-f) = -z19 f := by
  apply z21; intro m n; simp only [z103, neg_coeff]; ring
lemma z221 (f g : TS K) : z19 (f * g) = z19 f * g + f * z19 g := by
  classical
  apply z21; intro m n
  let S := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  have hmem : ∀ (u v : TS K),
      (∀ a b, u.coeff a b ≠ 0 -> f.coeff a b ≠ 0) ->
      (∀ a b, v.coeff a b ≠ 0 -> g.coeff a b ≠ 0) ->
      ∀ p : ℤ × ℤ, u.coeff p.1 p.2 ≠ 0 -> v.coeff (m - p.1) (n - p.2) ≠ 0 -> p ∈ S := by
    intro u v hu hv p hp hq
    have hbg := g.minSlope_le 0 (hv _ _ hq); simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; omega, hu _ _ hp⟩
  have h1 := z10 f g m n S (hmem f g (fun _ _ h => h) (fun _ _ h => h))
  have h2 := z10 (z19 f) g m n S
    (hmem (z19 f) g (fun _ _ h h0 => h (by simp [z103, h0])) (fun _ _ h => h))
  have h3 := z10 f (z19 g) m n S
    (hmem f (z19 g) (fun _ _ h => h) (fun _ _ h h0 => h (by simp [z103, h0])))
  change (m : K) * (mul f g).coeff m n = (mul (z19 f) g).coeff m n + (mul f (z19 g)).coeff m n
  rw [h1, h2, h3, mul_sum, <- sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [z103, cast_sub]
  ring
lemma z116 (a : PS K) : z19 (z3 a) = 0 := by
  classical
  apply z21; intro m n
  simp only [z103, embedPS_coeff]
  change (m : K) * (if m = 0 /\ 0 ≤ n then PowerSeries.coeff n.toNat a else 0) = 0
  split_ifs with h
  . simp [h.1]
  . simp
variable {K : Type*} [CommRing K]
lemma z178 (f : TS K) : z5 0 f = f := by
  apply z21; intro m n; simp [shiftZ_coeff]
lemma z193 (k : ℤ) : z5 k (1 : TS K) = 1 :=
  map_one (z257 k)
noncomputable def z62 (c : Kˣ) : TS K :=
  z5 1 (z12 (c : K)) * z16 ((c⁻¹ : Kˣ) : K)
lemma z39 (c : Kˣ) :
    (1 - z0 1 0 (c : K)) * z62 c = z6 c := by
  rw [z62, z6, <- mul_assoc, z144]
lemma z74 (c : Kˣ) {m n : ℤ} (h : (z62 c).coeff m n ≠ 0) :
    |m| ≤ n /\ (n = 0 -> m = 0) := by
  classical
  change (mul (z5 1 (z12 (c : K))) (z16 ((c⁻¹ : Kˣ) : K))).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (z17 (z5 1 (z12 (c : K)))
      (z16 ((c⁻¹ : Kˣ) : K)) m n).toFinset,
      (z5 1 (z12 (c : K))).coeff p.1 p.2 *
        (z16 ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (mtf _).1 hp
  rw [shiftZ_coeff] at hf
  obtain ⟨ha1, hb1⟩ := z31 (c : K) hf
  obtain ⟨ha2, hb2⟩ := z52 ((c⁻¹ : Kˣ) : K) hg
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
lemma z105 (c : Kˣ) : (z62 c).coeff 0 0 = 1 := by
  classical
  change (mul (z5 1 (z12 (c : K))) (z16 ((c⁻¹ : Kˣ) : K))).coeff 0 0 = 1
  rw [z10 _ _ 0 0 {(0, 0)}]
  . simp only [sum_singleton, sub_zero, shiftZ_coeff, mul_zero]
    have h1 : (z12 (c : K)).coeff 0 0 = 1 := by
      rw [z20 (c : K) (N := 1) (by norm_num)]
      rw [z8, prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 /\ (0 : ℤ) = 0 then (c : K) else 0) = 1
      simp
    have h2 : (z16 ((c⁻¹ : Kˣ) : K)).coeff 0 0 = 1 := by
      unfold z16; rw [flipZ_coeff, shiftZ_coeff]
      simp only [neg_zero, mul_zero, sub_zero]
      rw [z20 ((c⁻¹ : Kˣ) : K) (N := 1) (by norm_num)]
      rw [z8, prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 /\ (0 : ℤ) = 0 then ((c⁻¹ : Kˣ) : K) else 0) = 1
      simp
    rw [h1, h2, mul_one]
  . intro p hf hg
    rw [shiftZ_coeff] at hf
    obtain ⟨ha1, hb1⟩ := z31 (c : K) hf
    obtain ⟨ha2, hb2⟩ := z52 ((c⁻¹ : Kˣ) : K) hg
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
lemma z150 (c : Kˣ) (k : ℤ) :
    z0 k (k * (k - 1) / 2) ((if Even k then (1 : K) else -1) * ((c ^ k : Kˣ) : K)) *
      z5 k (z6 c) = z6 c := by
  have hstep_pos : ∀ j : ℤ,
      z0 (j + 1) ((j + 1) * j / 2) ((if Even (j + 1) then (1 : K) else -1) * ((c ^ (j + 1) : Kˣ) : K)) *
        z5 (j + 1) (z6 c) =
      z0 j (j * (j - 1) / 2) ((if Even j then (1 : K) else -1) * ((c ^ j : Kˣ) : K)) *
        z5 j (z6 c) := by
    intro j
    have hsh : z5 (j + 1) (z6 c) = z5 j (z5 1 (z6 c)) := by
      rw [z86]
    have hbase := congrArg (z5 j) (z95 c)
    rw [z23, z25, z115] at hbase
    have hneg : z0 1 (0 + j * 1) (-(c : K)) * z5 j (z5 1 (z6 c)) = z5 j (z6 c) := by
      have h1 : z0 1 (0 + j * 1) (-(c : K)) = -z0 1 (0 + j * 1) (c : K) := by
        apply z21; intro a b; simp [z0]; split_ifs <;> ring
      rw [h1, neg_mul, hbase, neg_neg]
    rw [hsh, <- hneg, <- mul_assoc, z7]
    congr 1
    have htri : (j + 1) * j / 2 = j * (j - 1) / 2 + (0 + j * 1) := by
      have := z251 j; omega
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
  . simp [z178]
    have : z0 0 0 (1 : K) = 1 := rfl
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
    calc z0 (-(n : ℤ) - 1) ((-(n : ℤ) - 1) * (-(n : ℤ) - 1 - 1) / 2)
            ((if Even (-(n : ℤ) - 1) then (1 : K) else -1) * ((c ^ (-(n : ℤ) - 1) : Kˣ) : K)) *
          z5 (-(n : ℤ) - 1) (z6 c)
        = z0 (-(n : ℤ)) (-(n : ℤ) * (-(n : ℤ) - 1) / 2)
            ((if Even (-(n : ℤ)) then (1 : K) else -1) * ((c ^ (-(n : ℤ)) : Kˣ) : K)) *
          z5 (-(n : ℤ)) (z6 c) := h1.symm
      _ = z6 c := ih
noncomputable def JDiv (c : Kˣ) (n : ℤ) : TS K :=
  z0 n (n * (n - 1) / 2) ((if Even n then (1 : K) else -1) * ((c ^ n : Kˣ) : K)) *
    z5 n (z62 c)
lemma z136 (c : Kˣ) (n : ℤ) :
    (1 - z0 1 n (c : K)) * JDiv c n = z6 c := by
  have h1 := congrArg (z5 n) (z39 c)
  rw [z23, z192, z193, z25] at h1
  have hadd : (0 : ℤ) + n * 1 = n := by ring
  rw [hadd] at h1
  unfold JDiv
  calc (1 - z0 1 n (c : K)) *
        (z0 n (n * (n - 1) / 2) ((if Even n then (1 : K) else -1) * ((c ^ n : Kˣ) : K)) *
          z5 n (z62 c))
      = z0 n (n * (n - 1) / 2) ((if Even n then (1 : K) else -1) * ((c ^ n : Kˣ) : K)) *
        ((1 - z0 1 n (c : K)) * z5 n (z62 c)) := by ring
    _ = z0 n (n * (n - 1) / 2) ((if Even n then (1 : K) else -1) * ((c ^ n : Kˣ) : K)) *
        z5 n (z6 c) := by rw [h1]
    _ = z6 c := z150 c n
lemma z290 (c : Kˣ) (n : ℤ) :
    -(z0 1 0 (c : K) * z5 1 (JDiv c n)) = JDiv c (n + 1) := by
  have h1 := congrArg (z5 1) (z136 c n)
  rw [z23, z192, z193, z25] at h1
  have hadd : n + 1 * 1 = n + 1 := by ring
  rw [hadd] at h1
  have hdiff : (1 - z0 1 (n + 1) (c : K)) *
      (-(z0 1 0 (c : K) * z5 1 (JDiv c n)) - JDiv c (n + 1)) = 0 := by
    calc (1 - z0 1 (n + 1) (c : K)) *
          (-(z0 1 0 (c : K) * z5 1 (JDiv c n)) - JDiv c (n + 1))
        = -(z0 1 0 (c : K) * ((1 - z0 1 (n + 1) (c : K)) * z5 1 (JDiv c n))) -
          (1 - z0 1 (n + 1) (c : K)) * JDiv c (n + 1) := by ring
      _ = -(z0 1 0 (c : K) * z5 1 (z6 c)) - z6 c := by rw [h1, z136]
      _ = -(-z6 c) - z6 c := by rw [z95]
      _ = 0 := by ring
  exact sub_eq_zero.1 (z63 (a := 1) (b := n + 1) (by norm_num) (c : K) hdiff)
noncomputable def z114 (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, z2 c⁻¹ 0 f n = 0) : TS K where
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
            z2 c⁻¹ 0 f n := by
          symm
          rw [z1 c⁻¹ 0 f n (F.image Prod.fst)]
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
lemma z214 (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, z2 c⁻¹ 0 f n = 0) :
    (1 - z0 1 0 (c : K)) * z114 c f h0 = f := by
  classical
  apply z21; intro m n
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
noncomputable def z89 (c : Kˣ) (h : TS K) : ℕ -> ℤ -> K
  | d, m =>
    h.coeff m (h.minSlope 0 + (d : ℤ)) -
      ∑ j ∈ Icc 1 d,
        ∑ a ∈ Icc (-(j : ℤ)) (j : ℤ),
          (z62 c).coeff a (j : ℤ) *
            if _hj : 1 ≤ j /\ j ≤ d then z89 c h (d - j) (m - a) else 0
termination_by d => d
decreasing_by omega
noncomputable def z81 (c : Kˣ) (h : TS K) (m n : ℤ) : K :=
  if h.minSlope 0 ≤ n then z89 c h (n - h.minSlope 0).toNat m else 0
lemma z226 (c : Kˣ) (h : TS K) (d : ℕ) (m : ℤ) :
    z89 c h d m =
      h.coeff m (h.minSlope 0 + (d : ℤ)) -
        ∑ j ∈ Icc 1 d,
          ∑ a ∈ Icc (-(j : ℤ)) (j : ℤ),
            (z62 c).coeff a (j : ℤ) * z89 c h (d - j) (m - a) := by
  rw [z89]
  congr 1
  refine sum_congr rfl fun j hj => sum_congr rfl fun a _ => ?_
  have hj' := mem_Icc.1 hj
  rw [dif_pos hj']
lemma z239 (c : Kˣ) (h : TS K) (d : ℕ) (m : ℤ)
    (hne : z89 c h d m ≠ 0) :
    h.minSlope 1 ≤ (h.minSlope 0 + (d : ℤ)) + m /\
      h.minSlope (-1) ≤ (h.minSlope 0 + (d : ℤ)) - m := by
  induction d using Nat.strongRecOn generalizing m with
  | ind d ih =>
    rw [z226] at hne
    by_cases hh : h.coeff m (h.minSlope 0 + (d : ℤ)) ≠ 0
    . have h1 := h.minSlope_le 1 hh
      have h2 := h.minSlope_le (-1) hh
      exact ⟨by linarith, by linarith⟩
    . push Not at hh
      rw [hh, zero_sub, neg_ne_zero] at hne
      have hex : ∃ j ∈ Icc 1 d,
          ∑ a ∈ Icc (-(j : ℤ)) (j : ℤ),
            (z62 c).coeff a (j : ℤ) * z89 c h (d - j) (m - a) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨j, hj, hjnz⟩
      have hex2 : ∃ a ∈ Icc (-(j : ℤ)) (j : ℤ),
          (z62 c).coeff a (j : ℤ) * z89 c h (d - j) (m - a) ≠ 0 := by
        by_contra hall; push Not at hall; exact hjnz (sum_eq_zero hall)
      rcases hex2 with ⟨a, ha, hanz⟩
      have hj' := mem_Icc.1 hj
      have ha' := mem_Icc.1 ha
      have hgnz : z89 c h (d - j) (m - a) ≠ 0 := fun h0 => hanz (by simp [h0])
      obtain ⟨ih1, ih2⟩ := ih (d - j) (by omega) (m - a) hgnz
      have hsub : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := Nat.cast_sub hj'.2
      rw [hsub] at ih1 ih2
      exact ⟨by omega, by omega⟩
noncomputable def z128 (f : TS K) (g : ℤ -> ℤ -> K)
    (Ng : ℤ) (m n : ℤ) : K :=
  ∑ p ∈ (f.finite_below 0 (n - Ng)).toFinset, f.coeff p.1 p.2 * g (m - p.1) (n - p.2)
lemma z56 (f : TS K) (g : ℤ -> ℤ -> K) (Ng m n : ℤ)
    (hgN : ∀ a b, g a b ≠ 0 -> Ng ≤ b) (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 -> g (m - p.1) (n - p.2) ≠ 0 -> p ∈ S) :
    z128 f g Ng m n = ∑ p ∈ S, f.coeff p.1 p.2 * g (m - p.1) (n - p.2) := by
  classical
  unfold z128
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
lemma z132 (c : Kˣ) (h : TS K) (m n : ℤ) :
    z128 (z62 c) (z81 c h) (h.minSlope 0) m n = h.coeff m n := by
  have hgN : ∀ a b, z81 c h a b ≠ 0 -> h.minSlope 0 ≤ b := by
    intro a b hab; by_contra hlt; exact hab (by unfold z81; rw [if_neg hlt])
  by_cases hn : h.minSlope 0 ≤ n
  . obtain ⟨d, hd⟩ : ∃ d : ℕ, n = h.minSlope 0 + (d : ℤ) := ⟨(n - h.minSlope 0).toNat, by omega⟩
    subst hd
    let S : Finset (ℤ × ℤ) :=
      (Icc (0 : ℕ) d).biUnion fun j =>
        (Icc (-(j : ℤ)) (j : ℤ)).image fun a => (a, (j : ℤ))
    rw [z56 (z62 c) (z81 c h) _ _ _ hgN S]
    . rw [Finset.sum_biUnion]
      . have hsplit : Icc (0 : ℕ) d = insert 0 (Icc 1 d) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hsplit, sum_insert (by simp)]
        have h0 : ∑ p ∈ (Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).image (fun a => (a, ((0 : ℕ) : ℤ))),
            (z62 c).coeff p.1 p.2 * z81 c h (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) =
            z89 c h d m := by
          have : (Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).image (fun a => (a, ((0 : ℕ) : ℤ))) = {(0, 0)} := by
            ext p; simp only [mem_image, mem_Icc, mem_singleton, Nat.cast_zero, neg_zero]
            constructor
            . rintro ⟨a, ⟨h1, h2⟩, rfl⟩; have : a = 0 := by omega
              subst this; rfl
            . rintro rfl; exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
          rw [this, sum_singleton, z105, one_mul, sub_zero, sub_zero]
          unfold z81
          rw [if_pos (by omega)]
          have : (h.minSlope 0 + (d : ℤ) - h.minSlope 0).toNat = d := by omega
          rw [this]
        have hrest : ∑ j ∈ Icc 1 d,
            ∑ p ∈ (Icc (-(j : ℤ)) (j : ℤ)).image (fun a => (a, (j : ℤ))),
              (z62 c).coeff p.1 p.2 * z81 c h (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) =
            ∑ j ∈ Icc 1 d, ∑ a ∈ Icc (-(j : ℤ)) (j : ℤ),
              (z62 c).coeff a (j : ℤ) * z89 c h (d - j) (m - a) := by
          refine sum_congr rfl fun j hj => ?_
          have hj' := mem_Icc.1 hj
          rw [sum_image (by intro a _ b _ heq; exact congrArg Prod.fst heq)]
          refine sum_congr rfl fun a _ => ?_
          congr 1
          unfold z81
          rw [if_pos (by omega)]
          have : (h.minSlope 0 + (d : ℤ) - (j : ℤ) - h.minSlope 0).toNat = d - j := by omega
          rw [this]
        rw [h0, hrest, z226]; ring
      . intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases mem_image.1 hp1 with ⟨a1, _, rfl⟩
        rcases mem_image.1 hp2 with ⟨a2, _, heq⟩
        exact hne (Int.ofNat.inj (congrArg Prod.snd heq).symm)
    . intro p hf hg
      obtain ⟨hab, _⟩ := z74 c hf
      have hge := hgN (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) hg
      have hp2_nn : 0 ≤ p.2 := le_trans (abs_nonneg p.1) hab
      obtain ⟨j, hj⟩ : ∃ j : ℕ, p.2 = (j : ℤ) := ⟨p.2.toNat, by omega⟩
      refine Finset.mem_biUnion.2 ⟨j, mem_Icc.2 ⟨Nat.zero_le j, by omega⟩, ?_⟩
      refine mem_image.2 ⟨p.1, mem_Icc.2 (abs_le.1 (by omega)), Prod.ext rfl hj.symm⟩
  . have hh0 : h.coeff m n = 0 := by
      by_contra hne; have := h.minSlope_le 0 hne; simp only [zero_mul, add_zero] at this; omega
    rw [hh0, z56 (z62 c) (z81 c h) _ _ _ hgN ∅]
    . simp
    . intro p hf hg
      obtain ⟨hab, _⟩ := z74 c hf
      have hge := hgN (m - p.1) (n - p.2) hg
      have hp2_nn : 0 ≤ p.2 := le_trans (abs_nonneg p.1) hab
      omega
lemma z131 (c : Kˣ) (u : ℤ -> ℤ -> K) (Nu : ℤ)
    (huN : ∀ m n, u m n ≠ 0 -> Nu ≤ n)
    (hzero : ∀ m n, z128 (z6 c) u Nu m n = 0)
    (d : ℕ) (ih : ∀ k < d, ∀ a, u a (Nu + (k : ℤ)) = 0) (a : ℤ) :
    u a (Nu + (d : ℤ)) = (c : K) * u (a - 1) (Nu + (d : ℤ)) := by
  have hz := hzero a (Nu + (d : ℤ))
  rw [z56 (z6 c) u Nu a (Nu + (d : ℤ)) huN {(0, 0), (1, 0)}] at hz
  . rw [sum_pair (by intro h; injection h; omega)] at hz
    have hj0 : (z6 c).coeff 0 0 = 1 := by
      rw [<- z39, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero,
        zero_sub, z105]
      have hneg : (z62 c).coeff (-1) 0 = 0 := by
        by_contra hne; have := (z74 c hne).2 rfl; omega
      rw [hneg, mul_zero, sub_zero]
    have hj1 : (z6 c).coeff 1 0 = -(c : K) := by
      rw [<- z39, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero,
        sub_self, z105]
      have h10 : (z62 c).coeff 1 0 = 0 := by
        by_contra hne; have := (z74 c hne).2 rfl; omega
      rw [h10]; ring
    rw [hj0, hj1, sub_zero, sub_zero, one_mul] at hz
    calc u a (Nu + (d : ℤ))
        = u a (Nu + (d : ℤ)) - (u a (Nu + (d : ℤ)) + -(c : K) * u (a - 1) (Nu + (d : ℤ))) := by rw [hz, sub_zero]
      _ = (c : K) * u (a - 1) (Nu + (d : ℤ)) := by ring
  . intro p hf hg
    have hp2_nn : 0 ≤ p.2 := z13 c hf
    have hle : Nu ≤ Nu + (d : ℤ) - p.2 := huN (a - p.1) (Nu + (d : ℤ) - p.2) hg
    have hp2_0 : p.2 = 0 := by
      by_contra hne
      have hpos : 0 < p.2 := lt_of_le_of_ne hp2_nn (Ne.symm hne)
      have hlt : (d - p.2.toNat) < d := by omega
      have hsub : Nu + (d : ℤ) - p.2 = Nu + ((d - p.2.toNat : ℕ) : ℤ) := by omega
      rw [hsub] at hg
      exact hg (ih (d - p.2.toNat) hlt (a - p.1))
    rw [hp2_0] at hf
    rw [<- z39, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hf
    by_cases h0 : p.1 = 0
    . exact mem_insert.2 (Or.inl (Prod.ext h0 hp2_0))
    . by_cases h1 : p.1 = 1
      . exact mem_insert.2 (Or.inr (mem_singleton.2 (Prod.ext h1 hp2_0)))
      . exfalso; apply hf
        have ha0 : (z62 c).coeff p.1 0 = 0 := by
          by_contra hne; exact h0 ((z74 c hne).2 rfl)
        have ha1 : (z62 c).coeff (p.1 - 1) 0 = 0 := by
          by_contra hne; have := (z74 c hne).2 rfl; omega
        rw [ha0, ha1, mul_zero, sub_zero]
lemma z183 (c : Kˣ) (u : ℤ -> ℤ -> K) (Nu B1 : ℤ)
    (huN : ∀ m n, u m n ≠ 0 -> Nu ≤ n)
    (hu1 : ∀ m n, u m n ≠ 0 -> B1 ≤ n + m)
    (hzero : ∀ m n, z128 (z6 c) u Nu m n = 0) :
    ∀ m n, u m n = 0 := by
  intro m n
  by_cases hn : Nu ≤ n
  . obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = Nu + (d : ℤ) := ⟨(n - Nu).toNat, by omega⟩
    clear hn
    induction d using Nat.strongRecOn generalizing m with
    | ind d ih =>
      have hrec := z131 c u Nu huN hzero d ih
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
lemma z180 (c : Kˣ) (u : ℤ -> ℤ -> K) (Nu Bm1 : ℤ)
    (huN : ∀ m n, u m n ≠ 0 -> Nu ≤ n)
    (hum1 : ∀ m n, u m n ≠ 0 -> Bm1 ≤ n - m)
    (hzero : ∀ m n, z128 (z6 c) u Nu m n = 0) :
    ∀ m n, u m n = 0 := by
  intro m n
  by_cases hn : Nu ≤ n
  . obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = Nu + (d : ℤ) := ⟨(n - Nu).toNat, by omega⟩
    clear hn
    induction d using Nat.strongRecOn generalizing m with
    | ind d ih =>
      have hrec0 := z131 c u Nu huN hzero d ih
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
noncomputable def z35 (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, z2 c⁻¹ 0 f n = 0) : ℤ -> ℤ -> K :=
  z81 c (z114 c f h0)
lemma z38 (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, z2 c⁻¹ 0 f n = 0) {a b : ℤ}
    (hab : z35 c f h0 a b ≠ 0) :
    (z114 c f h0).minSlope 0 ≤ b /\
      (z114 c f h0).minSlope 1 ≤ b + a /\
      (z114 c f h0).minSlope (-1) ≤ b - a := by
  let h := z114 c f h0
  have hge : h.minSlope 0 ≤ b := by
    by_contra hlt; exact hab (by unfold z35 z81; rw [if_neg hlt])
  have hab' : z89 c h (b - h.minSlope 0).toNat a ≠ 0 := by
    unfold z35 z81 at hab; rwa [if_pos hge] at hab
  obtain ⟨s1, s2⟩ := z239 c h (b - h.minSlope 0).toNat a hab'
  have heq : h.minSlope 0 + ((b - h.minSlope 0).toNat : ℤ) = b := by omega
  rw [heq] at s1 s2; exact ⟨hge, s1, s2⟩
lemma z106 (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, z2 c⁻¹ 0 f n = 0) (m n : ℤ) :
    let h := z114 c f h0
    z128 (z6 c) (z35 c f h0) (h.minSlope 0) m n = f.coeff m n := by
  classical
  intro h
  set g : ℤ -> ℤ -> K := z81 c h
  have hgN : ∀ a b, g a b ≠ 0 -> h.minSlope 0 ≤ b :=
    fun a b hab => (z38 c f h0 hab).1
  let S := ((z62 c).finite_below 0 (n - h.minSlope 0)).toFinset
  let S1 := S.image (fun p => (p.1 + 1, p.2))
  let Sf := S ∪ S1
  change z128 (z6 c) g (h.minSlope 0) m n = f.coeff m n
  rw [z56 (z6 c) g _ m n hgN Sf]
  . have hstep : ∀ p : ℤ × ℤ,
        (z6 c).coeff p.1 p.2 = (z62 c).coeff p.1 p.2 - (c : K) * (z62 c).coeff (p.1 - 1) p.2 := by
      intro p
      rw [<- z39, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero]
    simp_rw [hstep, sub_mul, sum_sub_distrib]
    have h1 : ∑ p ∈ Sf, (z62 c).coeff p.1 p.2 * g (m - p.1) (n - p.2) =
        z128 (z62 c) g (h.minSlope 0) m n := by
      symm
      exact z56 (z62 c) g _ m n hgN Sf fun p hf hg =>
        mem_union_left _ ((mtf _).2 ⟨by simp; linarith [hgN _ _ hg], hf⟩)
    have h2 : ∑ p ∈ Sf, (c : K) * (z62 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) =
        (c : K) * z128 (z62 c) g (h.minSlope 0) (m - 1) n := by
      rw [z56 (z62 c) g _ (m - 1) n hgN S
        (fun p hf hg => (mtf _).2 ⟨by simp; linarith [hgN _ _ hg], hf⟩), mul_sum]
      have hsub : ∑ p ∈ S1, (c : K) * (z62 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) =
          ∑ p ∈ Sf, (c : K) * (z62 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) := by
        refine sum_subset Finset.subset_union_right fun p _ hnot => ?_
        by_contra hne
        have hf : (z62 c).coeff (p.1 - 1) p.2 ≠ 0 := fun h0 => hne (by simp [h0])
        have hg : g (m - p.1) (n - p.2) ≠ 0 := fun h0 => hne (by simp [h0])
        have hbg := hgN _ _ hg
        exact hnot (mem_image.2 ⟨(p.1 - 1, p.2),
          (mtf _).2 ⟨by simp; omega, hf⟩, Prod.ext (by ring) rfl⟩)
      rw [<- hsub, sum_image (by
        intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) heq.2)]
      refine sum_congr rfl fun p _ => ?_
      have hm1 : m - (p.1 + 1) = m - 1 - p.1 := by ring
      rw [add_sub_cancel_right, hm1]; ring
    rw [h1, h2, z132, z132]
    have hEq := congrArg (fun x : TS K => x.coeff m n) (z214 c f h0)
    rw [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hEq
    exact hEq
  . intro p hf hg
    have hbg := hgN _ _ hg
    rw [<- z39, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hf
    by_cases h1 : (z62 c).coeff p.1 p.2 ≠ 0
    . exact mem_union_left _ ((mtf _).2 ⟨by simp; omega, h1⟩)
    . push Not at h1
      have h2 : (z62 c).coeff (p.1 - 1) p.2 ≠ 0 := fun h0 => hf (by simp [h1, h0])
      exact mem_union_right _ (mem_image.2 ⟨(p.1 - 1, p.2),
        (mtf _).2 ⟨by simp; omega, h2⟩, Prod.ext (by ring) rfl⟩)
lemma z36 (c : Kˣ) (k s : ℤ) (f : TS K) (n : ℤ) :
    z2 c k (z5 s f) n = z2 c (k + s) f n := by
  classical
  let S1 := ((z5 s f).finite_below k n).toFinset.image Prod.fst
  let S2 := (f.finite_below (k + s) n).toFinset.image Prod.fst
  let S := S1 ∪ S2
  rw [z1 c k (z5 s f) n S, z1 c (k + s) f n S]
  . refine sum_congr rfl fun m _ => ?_
    rw [shiftZ_coeff]; congr 2; ring
  . intro m hm
    exact mem_union_right _ (mem_image.2 ⟨(m, n - (k + s) * m),
      (mtf _).2 ⟨by ring_nf; exact le_refl n, hm⟩, rfl⟩)
  . intro m hm
    exact mem_union_left _ (mem_image.2 ⟨(m, n - k * m),
      (mtf _).2 ⟨by ring_nf; exact le_refl n, hm⟩, rfl⟩)
lemma z152 (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, z2 c⁻¹ 0 f n = 0)
    (h1 : ∀ n : ℤ, z2 c⁻¹ 0 (z5 1 f) n = 0) (m n : ℤ) :
    z35 c (z5 1 f) h1 m n =
      -(((c⁻¹ : Kˣ) : K)) * z35 c f h0 (m + 1) (n - (m + 1)) := by
  let h := z114 c f h0
  let h' := z114 c (z5 1 f) h1
  let g := z35 c f h0
  let g' := z35 c (z5 1 f) h1
  let v : ℤ -> ℤ -> K := fun a b => ((c⁻¹ : Kˣ) : K) * g (a + 1) (b - (a + 1))
  let u : ℤ -> ℤ -> K := fun a b => g' a b + v a b
  let Nu : ℤ := min (h'.minSlope 0) (h.minSlope 1)
  let Bm1 : ℤ := min (h'.minSlope (-1)) (h.minSlope 0 + 1)
  have hvN : ∀ a b, v a b ≠ 0 -> h.minSlope 1 ≤ b := by
    intro a b hab
    have hgnz : g (a + 1) (b - (a + 1)) ≠ 0 := fun h0' => hab (by simp [v, h0'])
    have hs := (z38 c f h0 hgnz).2.1
    linarith
  have hvBm1 : ∀ a b, v a b ≠ 0 -> h.minSlope 0 + 1 ≤ b - a := by
    intro a b hab
    have hgnz : g (a + 1) (b - (a + 1)) ≠ 0 := fun h0' => hab (by simp [v, h0'])
    have hs := (z38 c f h0 hgnz).1
    linarith
  have huN : ∀ a b, u a b ≠ 0 -> Nu ≤ b := by
    intro a b hab
    by_cases h1' : g' a b ≠ 0
    . exact le_trans (min_le_left _ _) (z38 c (z5 1 f) h1 h1').1
    . push Not at h1'
      have h2' : v a b ≠ 0 := fun h0' => hab (by simp [u, h1', h0'])
      exact le_trans (min_le_right _ _) (hvN a b h2')
  have hum1 : ∀ a b, u a b ≠ 0 -> Bm1 ≤ b - a := by
    intro a b hab
    by_cases h1' : g' a b ≠ 0
    . exact le_trans (min_le_left _ _) (z38 c (z5 1 f) h1 h1').2.2
    . push Not at h1'
      have h2' : v a b ≠ 0 := fun h0' => hab (by simp [u, h1', h0'])
      exact le_trans (min_le_right _ _) (hvBm1 a b h2')
  have hzero : ∀ a b, z128 (z6 c) u Nu a b = 0 := by
    intro a b
    let S1 := ((z6 c).finite_below 0 (b - Nu)).toFinset
    let S2 := ((z6 c).finite_below 1 (b - a - h.minSlope 0 + 1)).toFinset
    let S := S1 ∪ (((z6 c).finite_below 0 (b - h'.minSlope 0)).toFinset ∪
      ((z6 c).finite_below 0 (b - h.minSlope 1)).toFinset)
    have hsplit : z128 (z6 c) u Nu a b =
        z128 (z6 c) g' (h'.minSlope 0) a b + z128 (z6 c) v (h.minSlope 1) a b := by
      rw [z56 (z6 c) u Nu a b huN S
          (fun p hf hg => mem_union_left _ ((mtf _).2 ⟨by simp; linarith [huN _ _ hg], hf⟩)),
        z56 (z6 c) g' (h'.minSlope 0) a b (fun x y hxy => (z38 _ _ _ hxy).1) S
          (fun p hf hg => mem_union_right _ (mem_union_left _ ((mtf _).2 ⟨by simp; linarith [(z38 _ _ _ hg).1], hf⟩))),
        z56 (z6 c) v (h.minSlope 1) a b hvN S
          (fun p hf hg => mem_union_right _ (mem_union_right _ ((mtf _).2 ⟨by simp; linarith [hvN _ _ hg], hf⟩))),
        <- sum_add_distrib]
      refine sum_congr rfl fun p _ => by simp only [u]; ring
    rw [hsplit, z106]
    have hshift : ∀ p1 p2 : ℤ, (z6 c).coeff p1 p2 = -(c : K) * (z6 c).coeff (p1 - 1) (p2 - (p1 - 1)) := by
      intro p1 p2
      have hJ := congrArg (fun x : TS K => x.coeff p1 p2) (z95 c)
      rw [monomial_mul_coeff, shiftZ_coeff, neg_coeff] at hJ
      calc (z6 c).coeff p1 p2
          = -(-((z6 c).coeff p1 p2)) := by ring
        _ = -((c : K) * (z6 c).coeff (p1 - 1) (p2 - 0 - 1 * (p1 - 1))) := by rw [<- hJ]
        _ = -(c : K) * (z6 c).coeff (p1 - 1) (p2 - (p1 - 1)) := by ring_nf
    let T := ((z6 c).finite_below 0 (b - a - h.minSlope 0)).toFinset
    let T' := T.image (fun p : ℤ × ℤ => (p.1 + 1, p.2 + p.1))
    have hv_eq : z128 (z6 c) v (h.minSlope 1) a b =
        -(z128 (z6 c) g (h.minSlope 0) a (b - a)) := by
      rw [z56 (z6 c) v (h.minSlope 1) a b hvN T',
        z56 (z6 c) g (h.minSlope 0) a (b - a) (fun x y hxy => (z38 _ _ _ hxy).1) T
          (fun p hf hg => (mtf _).2 ⟨by simp; linarith [(z38 _ _ _ hg).1], hf⟩),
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
        calc -(c : K) * (z6 c).coeff p.1 p.2 * (((c⁻¹ : Kˣ) : K) * g (a - p.1) (b - a - p.2))
            = -(((c : K) * ((c⁻¹ : Kˣ) : K)) * ((z6 c).coeff p.1 p.2 * g (a - p.1) (b - a - p.2))) := by ring
          _ = -((z6 c).coeff p.1 p.2 * g (a - p.1) (b - a - p.2)) := by rw [Units.mul_inv, one_mul]
      . intro p hf hg
        have hgnz : g (a - p.1 + 1) (b - p.2 - (a - p.1 + 1)) ≠ 0 := fun h0' => hg (by simp [v, h0'])
        have hbg := (z38 c f h0 hgnz).1
        have hf' : (z6 c).coeff (p.1 - 1) (p.2 - (p.1 - 1)) ≠ 0 := by
          intro h0'; apply hf; rw [hshift p.1 p.2, h0', mul_zero]
        refine mem_image.2 ⟨(p.1 - 1, p.2 - (p.1 - 1)), ?_, Prod.ext (by ring) (by ring)⟩
        exact (mtf _).2 ⟨by simp; linarith, hf'⟩
    rw [hv_eq, z106, shiftZ_coeff]
    have : b - 1 * a = b - a := by ring
    rw [this]; ring
  have hu0 := z180 c u Nu Bm1 huN hum1 hzero m n
  have := eq_neg_of_add_eq_zero_left hu0
  simpa [g', v, neg_mul] using this
lemma z184 (c : Kˣ) (f : TS K)
    (h0 : ∀ n : ℤ, z2 c⁻¹ 0 f n = 0)
    (hm1 : ∀ n : ℤ, z2 c⁻¹ 0 (z5 (-1) f) n = 0) (m n : ℤ) :
    z35 c (z5 (-1) f) hm1 m n =
      -(c : K) * z35 c f h0 (m - 1) (n + m) := by
  have h0' : ∀ k : ℤ, z2 c⁻¹ 0 (z5 1 (z5 (-1) f)) k = 0 := by
    intro k; rw [z86]; simpa [z178] using h0 k
  have hstep := z152 c (z5 (-1) f) hm1 h0' (m - 1) (n + m)
  have hfeq : z5 1 (z5 (-1) f) = f := by rw [z86]; simp [z178]
  have hsub : m - 1 + 1 = m := by ring
  have hsub2 : n + m - m = n := by ring
  rw [hsub, hsub2] at hstep
  have hraw : z35 c (z5 1 (z5 (-1) f)) h0' (m - 1) (n + m) =
      z35 c f h0 (m - 1) (n + m) := by
    congr 1
  rw [hraw] at hstep
  calc z35 c (z5 (-1) f) hm1 m n
      = ((c : K) * ((c⁻¹ : Kˣ) : K)) * z35 c (z5 (-1) f) hm1 m n := by rw [Units.mul_inv, one_mul]
    _ = -(c : K) * (-(((c⁻¹ : Kˣ) : K)) * z35 c (z5 (-1) f) hm1 m n) := by ring
    _ = -(c : K) * z35 c f h0 (m - 1) (n + m) := by rw [<- hstep]
lemma z134 (c : Kˣ) :
    ∀ k : ℕ, ∀ (f : TS K) (h : ∀ j n : ℤ, z2 c⁻¹ j f n = 0),
      (∃ B : ℤ, ∀ m n : ℤ, z35 c f (h 0) m n ≠ 0 -> B ≤ n + (k : ℤ) * m) /\
      (∃ B : ℤ, ∀ m n : ℤ, z35 c f (h 0) m n ≠ 0 -> B ≤ n - (k : ℤ) * m) := by
  intro k
  induction k with
  | zero =>
    intro f h
    exact ⟨⟨(z114 c f (h 0)).minSlope 0, fun m n hne => by
      simpa using (z38 c f (h 0) hne).1⟩,
      ⟨(z114 c f (h 0)).minSlope 0, fun m n hne => by
      simpa using (z38 c f (h 0) hne).1⟩⟩
  | succ k ih =>
    intro f h
    have h1 : ∀ j n : ℤ, z2 c⁻¹ j (z5 1 f) n = 0 := fun j n => by
      rw [z36]; exact h (j + 1) n
    have hm1 : ∀ j n : ℤ, z2 c⁻¹ j (z5 (-1) f) n = 0 := fun j n => by
      rw [z36]; exact h (j + -1) n
    obtain ⟨B1, hB1⟩ := (ih (z5 1 f) h1).1
    obtain ⟨B2, hB2⟩ := (ih (z5 (-1) f) hm1).2
    refine ⟨⟨B1 + (k : ℤ), fun m n hne => ?_⟩, ⟨B2 + (k : ℤ) + 1, fun m n hne => ?_⟩⟩
    . have heq := z152 c f (h 0) (h1 0) (m - 1) (n + m)
      have hsub1 : m - 1 + 1 = m := by ring
      have hsub2 : n + m - m = n := by ring
      rw [hsub1, hsub2] at heq
      have hne' : z35 c (z5 1 f) (h1 0) (m - 1) (n + m) ≠ 0 := by
        rw [heq]; intro h0'
        have := congrArg (fun x => -((c : K) * x)) h0'
        simp only [mul_zero, neg_zero] at this
        apply hne
        calc z35 c f (h 0) m n
            = ((c : K) * ((c⁻¹ : Kˣ) : K)) * z35 c f (h 0) m n := by rw [Units.mul_inv, one_mul]
          _ = -((c : K) * (-(((c⁻¹ : Kˣ) : K)) * z35 c f (h 0) m n)) := by ring
          _ = 0 := this
      have hb := hB1 (m - 1) (n + m) hne'
      push_cast; linarith
    . have heq := z184 c f (h 0) (hm1 0) (m + 1) (n - (m + 1))
      have hsub1 : m + 1 - 1 = m := by ring
      have hsub2 : n - (m + 1) + (m + 1) = n := by ring
      rw [hsub1, hsub2] at heq
      have hne' : z35 c (z5 (-1) f) (hm1 0) (m + 1) (n - (m + 1)) ≠ 0 := by
        rw [heq]; intro h0'
        have := congrArg (fun x => -(((c⁻¹ : Kˣ) : K) * x)) h0'
        simp only [mul_zero, neg_zero] at this
        apply hne
        calc z35 c f (h 0) m n
            = (((c⁻¹ : Kˣ) : K) * (c : K)) * z35 c f (h 0) m n := by rw [Units.inv_mul, one_mul]
          _ = -(((c⁻¹ : Kˣ) : K) * (-(c : K) * z35 c f (h 0) m n)) := by ring
          _ = 0 := this
      have hb := hB2 (m + 1) (n - (m + 1)) hne'
      push_cast; linarith
noncomputable def z253 (c : Kˣ) (f : TS K)
    (h : ∀ j n : ℤ, z2 c⁻¹ j f n = 0) : TS K where
  coeff := z35 c f (h 0)
  finite_below := fun r N => by
    have hslope : ∀ s : ℤ, ∃ B : ℤ, ∀ m n : ℤ, z35 c f (h 0) m n ≠ 0 -> B ≤ n + s * m := by
      intro s
      by_cases hs : 0 ≤ s
      . obtain ⟨B, hB⟩ := (z134 c s.toNat f h).1
        refine ⟨B, fun m n hne => ?_⟩
        have hs' : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs
        rw [<- hs']; exact hB m n hne
      . obtain ⟨B, hB⟩ := (z134 c (-s).toNat f h).2
        refine ⟨B, fun m n hne => ?_⟩
        have hs' : ((-s).toNat : ℤ) = -s := Int.toNat_of_nonneg (by omega)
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
theorem z188 (c : Kˣ) (f : TS K)
    (h : ∀ j n : ℤ, z2 c⁻¹ j f n = 0) :
    z6 c * z253 c f h = f := by
  classical
  apply z21; intro m n
  let g := z253 c f h
  let N0 := (z114 c f (h 0)).minSlope 0
  let S := ((z6 c).finite_below 0 (n - min (g.minSlope 0) N0)).toFinset
  change (mul (z6 c) g).coeff m n = f.coeff m n
  rw [z10 (z6 c) g m n S]
  . rw [<- z106 c f (h 0) m n]
    symm
    exact z56 (z6 c) (z35 c f (h 0)) N0 m n
      (fun a b hab => (z38 c f (h 0) hab).1) S
      (fun p hf hg => (mtf _).2 ⟨by simp; linarith [(z38 c f (h 0) hg).1, min_le_right (g.minSlope 0) N0], hf⟩)
  . intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (mtf _).2 ⟨by simp; linarith [min_le_left (g.minSlope 0) N0], hf⟩
lemma z201 (c : Kˣ) {g : TS K} (h : z6 c * g = 0) : g = 0 := by
  apply z21; intro m n
  refine z183 c g.coeff (g.minSlope 0) (g.minSlope 1)
    (fun a b hab => by simpa using g.minSlope_le 0 hab)
    (fun a b hab => by simpa using g.minSlope_le 1 hab) ?_ m n
  intro a b
  have hcoeff : (mul (z6 c) g).coeff a b = 0 := congrArg (fun x : TS K => x.coeff a b) h
  rw [<- hcoeff]
  let S := ((z6 c).finite_below 0 (b - g.minSlope 0)).toFinset
  rw [z56 (z6 c) g.coeff (g.minSlope 0) a b
      (fun x y hxy => by simpa using g.minSlope_le 0 hxy) S
      (fun p hf hg => (mtf _).2 ⟨by simp; linarith [show g.minSlope 0 ≤ b - p.2 by simpa using g.minSlope_le 0 hg], hf⟩),
    z10 (z6 c) g a b S
      (fun p hf hg => (mtf _).2 ⟨by simp; linarith [show g.minSlope 0 ≤ b - p.2 by simpa using g.minSlope_le 0 hg], hf⟩)]
open ThetaSeries
noncomputable def z9 : (LP ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [<- LaurentPolynomial.T_add]; simp
  inv_val := by rw [<- LaurentPolynomial.T_add]; simp
noncomputable def z90 {K : Type*} [CommRing K] (a : Kˣ) :
    LP ℤ →+* K :=
  (AddMonoidAlgebra.lift ℤ K ℤ
    { toFun := fun x => ((a ^ (Multiplicative.toAdd x) : Kˣ) : K)
      map_one' := by simp
      map_mul' := fun x y => by simp [zpow_add] }).toRingHom
lemma z211 {K : Type*} [CommRing K] (a : Kˣ) (n : ℤ) :
    z90 a (LaurentPolynomial.T n) = ((a ^ n : Kˣ) : K) := by
  unfold z90
  have hT : LaurentPolynomial.T n = AddMonoidAlgebra.single n (1 : ℤ) := rfl
  rw [hT]
  change (AddMonoidAlgebra.lift ℤ K ℤ _) (AddMonoidAlgebra.single n (1 : ℤ)) = _
  rw [AddMonoidAlgebra.lift_single]
  simp
lemma z204 {K : Type*} [CommRing K] (a : Kˣ) :
    Units.map (z90 a).toMonoidHom z9 = a := by
  ext
  change z90 a (LaurentPolynomial.T 1) = (a : K)
  rw [z211, zpow_one]
lemma z199 : (1 : LP ℤ) - (z9 : LP ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (z90 (-1 : ℤˣ)) h
  rw [map_sub, map_one, map_zero] at hc
  have ht : z90 (-1 : ℤˣ) (z9 : LP ℤ) = (-1 : ℤ) := by
    change z90 (-1 : ℤˣ) (LaurentPolynomial.T 1) = (-1 : ℤ)
    rw [z211, zpow_one]; rfl
  rw [ht] at hc; norm_num at hc
variable {R S : Type*} [CommRing R] [CommRing S]
lemma z165 (φ : R →+* S) (a : PS R) :
    z15 φ (z3 a) = z3 (pF φ a) := by
  classical
  apply z21; intro m n
  simp only [z34, embedPS_coeff]
  split_ifs with h
  . rw [coeff_map]
  . simp
lemma z93 (φ : R →+* S) (a b : ℤ) (c : R) :
    z15 φ (z0 a b c) = z0 a b (φ c) := by
  classical
  apply z21; intro m n
  simp only [z34, z0]; split_ifs <;> simp
lemma z159 (φ : R →+* S) (c : Rˣ) :
    z15 φ (z6 c) = z6 (Units.map φ.toMonoidHom c) := by
  have hqp : ∀ r : R, z15 φ (z12 r) = z12 (φ r) := by
    intro r; apply z21; intro m n
    let N : ℕ := (max 0 n).toNat + 2
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    rw [z34, z20 r hlt, z20 (φ r) hlt]
    have hfin : z110 φ (z8 r N) = z8 (φ r) N := by
      rw [z8, z8, map_prod]
      refine prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]; exact congrArg (1 - ·) (z93 φ 1 (k : ℤ) r)
    exact congrArg (fun g : TS S => g.coeff m n) hfin
  have hqn : ∀ r : R, z15 φ (z16 r) = z16 (φ r) := by
    intro r; unfold z16
    have : ∀ f : TS R, z15 φ (z100 (z5 1 f)) = z100 (z5 1 (z15 φ f)) :=
      fun _ => z21 fun _ _ => rfl
    rw [this, hqp]
  rw [z6, z6, z248, hqp, hqn]
  rfl
lemma z292 (φ : R →+* S) (c : Rˣ) (k : ℤ) (f : TS R) :
    pF φ (z4 c k f) = z4 (Units.map φ.toMonoidHom c) k (z15 φ f) := by
  classical
  ext n
  rw [coeff_map, evalZPS_coeff, evalZPS_coeff]
  let S_fin := (f.finite_below k (n : ℤ)).toFinset.image Prod.fst
  rw [z1 c k f (n : ℤ) S_fin,
    z1 (Units.map φ.toMonoidHom c) k (z15 φ f) (n : ℤ) S_fin, map_sum]
  . refine sum_congr rfl fun m _ => ?_
    rw [map_mul, z34]
    congr 1
    have : ((Units.map φ.toMonoidHom c ^ m : Sˣ) : S) = φ ((c ^ m : Rˣ) : R) := by
      rw [<- map_zpow (Units.map φ.toMonoidHom)]; rfl
    exact this.symm
  . intro m hm
    have hm' : f.coeff m ((n : ℤ) - k * m) ≠ 0 := fun h0 => hm (by simp [z34, h0])
    exact mem_image.2 ⟨(m, (n : ℤ) - k * m),
      (mtf _).2 ⟨by ring_nf; exact le_refl _, hm'⟩, rfl⟩
  . intro m hm
    exact mem_image.2 ⟨(m, (n : ℤ) - k * m),
      (mtf _).2 ⟨by ring_nf; exact le_refl _, hm⟩, rfl⟩
variable {K : Type*} [CommRing K]
lemma z26 {f : TS K} (h : ∀ m n, f.coeff m n ≠ 0 -> 0 ≤ n) :
    0 ≤ f.minSlope 0 := by
  unfold minSlope; split_ifs with hs
  . rw [Finset.le_inf'_iff]; intro p hp
    have hne := ((mtf _).1 hp).2
    simpa using h p.1 p.2 hne
  . exact le_refl 0
lemma z71 (c : Kˣ) : 0 ≤ (z6 c).minSlope 0 :=
  z26 fun _ _ h => z13 c h
lemma z233 (c : Kˣ) : 0 ≤ (z62 c).minSlope 0 :=
  z26 fun m _n h => le_trans (abs_nonneg m) (z74 c h).1
lemma z91 (c a : Kˣ) (f : TS K) :
    z4 a 0 (z45 c f) = z4 (c * a) 0 f := by
  classical
  ext n
  rw [evalZPS_coeff, evalZPS_coeff]
  let S := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  rw [z1 a 0 (z45 c f) (n : ℤ) S, z1 (c * a) 0 f (n : ℤ) S]
  . refine sum_congr rfl fun m _ => ?_
    rw [scaleZ_coeff, mul_zpow, val_mul]; ring
  . intro m hm
    exact mem_image.2 ⟨(m, (n : ℤ) - 0 * m), (mtf _).2 ⟨by simp, hm⟩, rfl⟩
  . intro m hm
    simp only [zero_mul, sub_zero, scaleZ_coeff] at hm
    have hm' : f.coeff m (n : ℤ) ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
    exact mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, hm'⟩, rfl⟩
lemma z99 (c : Kˣ) : z45 c (z6 (1 : Kˣ)) = z6 c := by
  have h1 := z72 (K := K) (1 : Kˣ)
  have h2 := z72 (K := K) c
  have hsc := congrArg (z179 c) h1
  rw [map_mul] at hsc
  have hsc_e : z45 c (z3 (eulerProd (K := K))) = z3 (eulerProd (K := K)) := by
    classical apply z21; intro m n
    simp only [scaleZ_coeff, embedPS_coeff]
    by_cases h : m = 0 /\ 0 ≤ n
    . rcases h with ⟨rfl, hn⟩; simp [hn]
    . simp [h]
  change z45 c (z3 eulerProd) * z45 c (z6 1) = z45 c (z45 1 z33) at hsc
  have hsc1 : z45 (1 : Kˣ) (z33 (K := K)) = z33 := by
    apply z21; intro m n; simp [scaleZ_coeff]
  rw [hsc_e, hsc1, <- h2] at hsc
  have hu : IsUnit (eulerProd (K := K)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [z112]; exact isUnit_one)
  rcases hu with ⟨u, hu⟩
  have hinv : z3 ((u⁻¹ : (PS K)ˣ) : PS K) * z3 (eulerProd (K := K)) = 1 := by
    rw [<- z157, <- hu, Units.inv_mul]; exact map_one z273
  calc z45 c (z6 1)
      = z3 ((u⁻¹ : (PS K)ˣ) : PS K) * (z3 eulerProd * z45 c (z6 1)) := by
          rw [<- mul_assoc, hinv, one_mul]
    _ = z3 ((u⁻¹ : (PS K)ˣ) : PS K) * (z3 eulerProd * z6 c) := by rw [hsc]
    _ = z6 c := by rw [<- mul_assoc, hinv, one_mul]
lemma z264 :
    z100 (z6 (1 : Kˣ)) = -z0 (-1) 0 (1 : K) * z6 (1 : Kˣ) := by
  have h1 : z100 (z6 (1 : Kˣ)) = z100 (z12 (1 : K)) * z5 1 (z12 (1 : K)) := by
    rw [z6, z200, val_one, inv_one, val_one]
    unfold z16
    congr 1
    apply z21; intro m n; simp [flipZ_coeff]
  have h2 : z100 (z12 (1 : K)) = (1 - z0 (-1) 0 (1 : K)) * z16 (1 : K) := by
    rw [<- z144 (1 : K), z200]
    congr 1
    change z295 (1 - z0 1 0 (1 : K)) = _
    rw [map_sub, map_one]; exact congrArg (1 - ·) (z225 1 0 1)
  rw [h1, h2]
  have hkey : (1 - z0 (-1) 0 (1 : K)) = -z0 (-1) 0 (1 : K) * (1 - z0 1 0 (1 : K)) := by
    rw [mul_sub, mul_one, neg_mul, z7]
    have : z0 (-1 + 1) (0 + 0) ((1 : K) * 1) = 1 := by simp; rfl
    rw [this]; ring
  calc (1 - z0 (-1) 0 (1 : K)) * z16 1 * z5 1 (z12 1)
      = -z0 (-1) 0 (1 : K) * ((1 - z0 1 0 (1 : K)) * (z5 1 (z12 1) * z16 1)) := by
          rw [hkey]; ring
    _ = -z0 (-1) 0 (1 : K) * z6 1 := by
          have hJ1 := z39 (1 : Kˣ)
          simp only [z62, val_one, inv_one] at hJ1
          rw [hJ1]
lemma z156 (a : Kˣ) :
    z4 a⁻¹ 0 (z6 (1 : Kˣ)) = -(pC ((a⁻¹ : Kˣ) : K) * z4 a 0 (z6 (1 : Kˣ))) := by
  have hflip : ∀ f : TS K, z4 a⁻¹ 0 f = z4 a 0 (z100 f) := by
    intro f; classical ext n
    rw [evalZPS_coeff, evalZPS_coeff]
    let S := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    let S' := S.image Neg.neg
    rw [z1 a⁻¹ 0 f (n : ℤ) S
        (fun m hm => mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩),
      z1 a 0 (z100 f) (n : ℤ) S'
        (fun m hm => by
          rw [flipZ_coeff] at hm
          exact mem_image.2 ⟨-m, mem_image.2 ⟨(-m, (n : ℤ)),
            (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩, by ring⟩)]
    symm
    rw [sum_image (by intro x _ y _ h; exact neg_inj.1 h)]
    refine sum_congr rfl fun m _ => ?_
    simp [flipZ_coeff, zpow_neg]
  rw [hflip, z264]
  have hmin1 : 0 ≤ (-z0 (-1) 0 (1 : K)).minSlope 0 :=
    z26 fun m n h => by
      by_contra hlt; apply h
      change -(if m = -1 /\ n = 0 then (1 : K) else 0) = 0
      rw [if_neg (by omega), neg_zero]
  rw [z30 a 0 hmin1 (z71 1), <- neg_mul]
  congr 1
  ext n
  rw [evalZPS_coeff, z1 a 0 _ (n : ℤ) {-1}]
  . rw [sum_singleton, neg_coeff, zpow_neg, zpow_one]
    by_cases hn : n = 0
    . subst hn; simp [z0]
    . rw [map_neg, coeff_C, if_neg hn, neg_zero]
      change -(if (-1 : ℤ) = -1 /\ (n : ℤ) = 0 then (1 : K) else 0) * ((a⁻¹ : Kˣ) : K) = 0
      rw [if_neg (by omega), neg_zero, zero_mul]
  . intro m hm
    rw [mem_singleton]; by_contra hne
    exact hm (by change -(if m = -1 /\ _ then (1 : K) else 0) = 0; rw [if_neg (fun h => hne h.1), neg_zero])
lemma z101 : z4 (1 : Kˣ) 0 (z6 (1 : Kˣ)) = 0 := by
  rw [<- z39 (1 : Kˣ), val_one]
  have hmin1 : 0 ≤ (1 - z0 1 0 (1 : K)).minSlope 0 :=
    z26 fun m n h => by
      by_contra hlt; apply h
      rw [sub_coeff]; change (if m = 0 /\ n = 0 then (1 : K) else 0) - (if m = 1 /\ n = 0 then 1 else 0) = 0
      rw [if_neg (by omega), if_neg (by omega), sub_zero]
  rw [z30 (1 : Kˣ) 0 hmin1 (z233 1)]
  have h0 : z4 (1 : Kˣ) 0 (1 - z0 1 0 (1 : K)) = 0 := by
    ext n; rw [evalZPS_coeff, map_zero, z1 (1 : Kˣ) 0 _ (n : ℤ) {0, 1}]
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
lemma z166 :
    z4 (1 : Kˣ) 0 (z5 1 (z12 (1 : K))) = eulerProd (K := K) := by
  ext n
  rw [evalZPS_coeff, eulerProd, z43 (z107 (K := K)) (lt_succ_self n)]
  have hfin : ∀ M : ℕ, z4 (1 : Kˣ) 0 (z5 1 (z8 (1 : K) M)) =
      ∏ k ∈ range (M + 1), if k = 0 then (1 : PS K) else 1 - X ^ k := by
    intro M; induction M with
    | zero =>
      simp only [z8, range_zero, prod_empty, Nat.zero_add,
        prod_range_one, ↓reduceIte, z193]
      ext t; rw [evalZPS_coeff, z1 (1 : Kˣ) 0 1 (t : ℤ) {0}, sum_singleton,
        zpow_zero, val_one, mul_one, mul_zero, sub_zero, coeff_one]
      . by_cases ht : t = 0
        . subst ht; change (if (0 : ℤ) = 0 /\ (0 : ℤ) = 0 then (1 : K) else 0) = 1; simp
        . rw [if_neg ht]; change (if (0 : ℤ) = 0 /\ (t : ℤ) = 0 then (1 : K) else 0) = 0; simp [ht]
      . intro m hm; rw [mem_singleton]; by_contra hne
        exact hm (by change (if m = 0 /\ _ then (1 : K) else 0) = 0; simp [hne])
    | succ M ih =>
      have hstep : z8 (1 : K) (M + 1) = z8 (1 : K) M * (1 - z0 1 (M : ℤ) 1) :=
        prod_range_succ _ M
      rw [hstep, z23]
      have hminA : 0 ≤ (z5 1 (z8 (1 : K) M)).minSlope 0 :=
        z26 fun a b hab => by
          rw [shiftZ_coeff] at hab; obtain ⟨h1, _, h3⟩ := z28 (1 : K) M hab
          have : 0 ≤ a * (a - 1) := by
            by_cases h0 : a = 0
            . simp [h0]
            . have : 1 ≤ a := by omega
              nlinarith
          omega
      have hminB : 0 ≤ (z5 1 (1 - z0 1 (M : ℤ) (1 : K))).minSlope 0 :=
        z26 fun a b hab => by
          rw [z192, z193, z25, sub_coeff] at hab
          by_contra hlt; apply hab
          change (if a = 0 /\ b = 0 then (1 : K) else 0) - (if a = 1 /\ b = (M : ℤ) + 1 * 1 then 1 else 0) = 0
          rw [if_neg (by omega), if_neg (by omega), sub_zero]
      rw [z30 (1 : Kˣ) 0 hminA hminB, ih, prod_range_succ _ (M + 1), if_neg (Nat.succ_ne_zero M)]
      congr 1
      rw [z192, z193, z25]
      ext t; rw [evalZPS_coeff, map_sub, coeff_one, coeff_X_pow]
      rw [z1 (1 : Kˣ) 0 _ (t : ℤ) {0, 1}, sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      . simp only [zpow_zero, zpow_one, val_one, mul_one, mul_zero, sub_zero, sub_coeff]
        have h0 : (1 : TS K).coeff 0 (t : ℤ) - (z0 1 ((M : ℤ) + 1) (1 : K)).coeff 0 (t : ℤ) =
            if t = 0 then 1 else 0 := by
          by_cases ht : t = 0
          . subst ht; change (1 : K) - 0 = 1; ring
          . rw [if_neg ht]
            change (if (0:ℤ)=0 /\ (t:ℤ)=0 then (1:K) else 0) - (if (0:ℤ)=1 /\ (t:ℤ)=(M:ℤ)+1 then 1 else 0) = 0
            simp [ht]
        have h1 : (1 : TS K).coeff 1 (t : ℤ) - (z0 1 ((M : ℤ) + 1) (1 : K)).coeff 1 (t : ℤ) =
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
  rw [z1 (1 : Kˣ) 0 _ (n : ℤ) S, z1 (1 : Kˣ) 0 _ (n : ℤ) S]
  . refine sum_congr rfl fun m hm => ?_
    have hm' := mem_Icc.1 hm
    simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, shiftZ_coeff]
    by_cases hm0 : m = 0
    . subst hm0; simp only [mul_zero, sub_zero]
      have h1 : (z12 (1 : K)).coeff 0 (n : ℤ) = (z8 (1 : K) (n + 1)).coeff 0 (n : ℤ) :=
        z20 (1 : K) (by omega)
      have h2 : (z8 (1 : K) (n + 1)).coeff 0 (n : ℤ) = (z8 (1 : K) n).coeff 0 (n : ℤ) := by
        have hstep : z8 (1 : K) (n + 1) = z8 1 n * (1 - z0 1 (n : ℤ) 1) :=
          prod_range_succ _ n
        rw [hstep, mul_sub, mul_one, mul_comm _ (z0 1 (n : ℤ) 1), sub_coeff, monomial_mul_coeff]
        have hneg : (z8 (1 : K) n).coeff (-1) 0 = 0 := by
          by_contra hne; have := (z28 (1 : K) n hne).1; omega
        rw [zero_sub, sub_self, hneg, mul_zero, sub_zero]
      rw [h1, h2]
    . exact z20 (1 : K) (by omega)
  . intro m hm; rw [shiftZ_coeff] at hm
    obtain ⟨h1, _, h3⟩ := z28 (1 : K) n hm
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      . simp [h0]
      . have : 1 ≤ m := by omega
        nlinarith
    exact mem_Icc.2 ⟨h1, by omega⟩
  . intro m hm; rw [shiftZ_coeff] at hm
    obtain ⟨h1, h3⟩ := z31 (1 : K) hm
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      . simp [h0]
      . have : 1 ≤ m := by omega
        nlinarith
    exact mem_Icc.2 ⟨h1, by omega⟩
lemma z216 : z4 (1 : Kˣ) 0 (z62 (1 : Kˣ)) = eulerProd (K := K) ^ 2 := by
  have hmin1 : 0 ≤ (z5 1 (z12 (1 : K))).minSlope 0 :=
    z26 fun a b hab => by
      rw [shiftZ_coeff] at hab; obtain ⟨h1, h3⟩ := z31 (1 : K) hab
      have : 0 ≤ a * (a - 1) := by
        by_cases h0 : a = 0
        . simp [h0]
        . have : 1 ≤ a := by omega
          nlinarith
      omega
  have hmin2 : 0 ≤ (z16 (1 : K)).minSlope 0 :=
    z26 fun a b hab => by
      obtain ⟨h1, h3⟩ := z52 (1 : K) hab
      have : 0 ≤ (-a) * (-a + 1) := by nlinarith
      omega
  have hflip : z4 (1 : Kˣ) 0 (z16 (1 : K)) = z4 (1 : Kˣ) 0 (z5 1 (z12 (1 : K))) := by
    unfold z16
    classical ext n; rw [evalZPS_coeff, evalZPS_coeff]
    let S := ((z5 1 (z12 (1 : K))).finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    rw [z1 (1 : Kˣ) 0 _ (n : ℤ) (S.image Neg.neg),
      z1 (1 : Kˣ) 0 _ (n : ℤ) S, sum_image (by intro x _ y _ h; omega)]
    . refine sum_congr rfl fun m _ => by simp [flipZ_coeff]
    . intro m hm
      exact mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩
    . intro m hm
      rw [flipZ_coeff] at hm
      exact mem_image.2 ⟨-m, mem_image.2 ⟨(-m, (n : ℤ)),
        (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩, by ring⟩
  rw [z62, val_one, inv_one, val_one, z30 (1 : Kˣ) 0 hmin1 hmin2,
    hflip, z166, sq]
lemma z232 (a : Kˣ) (f g : TS K) :
    z4 a 0 (f + g) = z4 a 0 f + z4 a 0 g := by
  classical ext n; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff]
  let Sf := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  let Sg := (g.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  let S := Sf ∪ Sg
  rw [z1 a 0 (f + g) (n : ℤ) S, z1 a 0 f (n : ℤ) S,
    z1 a 0 g (n : ℤ) S, <- sum_add_distrib]
  . refine sum_congr rfl fun m _ => by rw [add_coeff]; ring
  . intro m hm; exact mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
  . intro m hm; exact mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
  . intro m hm; simp only [add_coeff, zero_mul, sub_zero] at hm
    by_cases hf : f.coeff m (n : ℤ) ≠ 0
    . exact mem_union_left _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, hf⟩, rfl⟩)
    . push Not at hf
      have hg : g.coeff m (n : ℤ) ≠ 0 := fun h0 => hm (by rw [hf, h0, add_zero])
      exact mem_union_right _ (mem_image.2 ⟨(m, (n : ℤ)), (mtf _).2 ⟨by simp, hg⟩, rfl⟩)
lemma z123 (a : Kˣ) (p : PS K) : z4 a 0 (z3 p) = p := by
  classical ext n; rw [evalZPS_coeff, z1 a 0 (z3 p) (n : ℤ) {0}]
  . simp [embedPS_coeff]
  . intro m hm; rw [mem_singleton]; by_contra hne
    exact hm (by rw [embedPS_coeff, if_neg (fun h => hne h.1)])
lemma z85 (p : PS K) : 0 ≤ (z3 p).minSlope 0 :=
  z26 fun m n h => by
    by_contra hlt; exact h (by rw [embedPS_coeff, if_neg (fun h' => hlt h'.2)])
lemma z18 {f g : TS K}
    (hf : ∀ m n, f.coeff m n ≠ 0 -> 0 ≤ n) (hg : ∀ m n, g.coeff m n ≠ 0 -> 0 ≤ n) :
    ∀ m n, (f * g).coeff m n ≠ 0 -> 0 ≤ n := by
  classical intro m n h
  change (mul f g).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (z17 f g m n).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨h1, h2⟩ := (mtf _).1 hp
  have := hf p.1 p.2 h1; have := hg (m - p.1) (n - p.2) h2; omega
variable {K : Type*} [CommRing K]
noncomputable def z277 (a : K) : PS K :=
  z146 (fun k => if k = 0 then 1 else 1 - pC a * X ^ k)
lemma z284 (a : K) (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n ((if k = 0 then (1 : PS K) else 1 - pC a * X ^ k) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  have hsub : (1 : PS K) - pC a * X ^ k - 1 = -(pC a * X ^ k) := by ring
  rw [hsub, map_neg, coeff_C_mul, coeff_X_pow, if_neg (ne_of_lt h), mul_zero, neg_zero]
lemma z259 : z277 (1 : K) = eulerProd (K := K) := by
  unfold z277 eulerProd; congr 1; funext k; split_ifs <;> simp
noncomputable def z98 (a : K) (m : ℕ) : PS K :=
  ∏ j ∈ range m, (1 - pC a * X ^ (j + 1))
lemma z260 (a : K) (m : ℕ) :
    z98 a (m + 1) = z98 a m * (1 - pC a * X ^ (m + 1)) :=
  prod_range_succ _ m
lemma z122 (a : K) {n M : ℕ} (hM : n < M) :
    PowerSeries.coeff n (z98 a M) = PowerSeries.coeff n (z277 a) := by
  rw [z277, z43 (z284 a) (N := M + 1) (by omega),
    Finset.prod_range_succ', if_pos rfl, mul_one, z98]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
open ThetaSeries
variable {K : Type*} [CommRing K]
lemma z138 (c : Kˣ) {m n : ℤ} (h : (z62 c).coeff m n ≠ 0) :
    m * m ≤ 2 * n := by
  classical
  change (mul (z5 1 (z12 (c : K))) (z16 ((c⁻¹ : Kˣ) : K))).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (z17 (z5 1 (z12 (c : K)))
      (z16 ((c⁻¹ : Kˣ) : K)) m n).toFinset,
      (z5 1 (z12 (c : K))).coeff p.1 p.2 *
        (z16 ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (mtf _).1 hp
  rw [shiftZ_coeff] at hf
  obtain ⟨ha1, hb1⟩ := z31 (c : K) hf
  obtain ⟨ha2, hb2⟩ := z52 ((c⁻¹ : Kˣ) : K) hg
  have h1 : p.1 * p.1 ≤ 2 * p.2 := by
    have h2 : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
      rcases z59 p.1 with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
    linarith
  have h2 : (m - p.1) * (m - p.1) ≤ 2 * (n - p.2) := by
    have he : (-(m - p.1)) * (-(m - p.1) + 1) = 2 * ((-(m - p.1)) * (-(m - p.1) + 1) / 2) := by
      rcases z59 (-(m - p.1) + 1) with ⟨t, ht⟩
      have : -(m - p.1) + 1 - 1 = -(m - p.1) := by ring
      rw [this] at ht
      have hcomm : (-(m - p.1)) * (-(m - p.1) + 1) = 2 * t := by linarith
      rw [hcomm, mul_ediv_cancel_left _ (by norm_num)]
    nlinarith
  have hcross : 2 * p.1 * (m - p.1) ≤ 0 := by nlinarith
  nlinarith
lemma z96 (c : Kˣ) (n m k : ℤ) (h : (JDiv c n).coeff m k ≠ 0) :
    (m - n) * (m - n) + 2 * n * (m - n) + n * (n - 1) ≤ 2 * k := by
  unfold JDiv at h
  rw [monomial_mul_coeff, shiftZ_coeff] at h
  have hnz : (z62 c).coeff (m - n) (k - n * (n - 1) / 2 - n * (m - n)) ≠ 0 :=
    fun h0 => h (by simp [h0])
  have hsq := z138 c hnz
  have htri : n * (n - 1) = 2 * (n * (n - 1) / 2) := by
    rcases z59 n with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by norm_num)]
  linarith
lemma z247 (c : Kˣ) : z45 c (z62 (1 : Kˣ)) = z62 c := by
  have h1 := congrArg (z179 c) (z39 (1 : Kˣ))
  rw [map_mul, map_sub, map_one] at h1
  have hsc : z45 c (z0 1 0 (1 : K)) = z0 1 0 (c : K) := by
    rw [z121]; simp
  change (1 - z45 c (z0 1 0 (1 : K))) * z45 c (z62 1) = z45 c (z6 1) at h1
  rw [hsc, z99, <- z39 c] at h1
  have hdiff : (1 - z0 1 0 (c : K)) * (z45 c (z62 1) - z62 c) = 0 := by
    rw [mul_sub, h1, sub_self]
  exact sub_eq_zero.1 (z63 (a := 1) (b := 0) (by norm_num) (c : K) hdiff)
lemma z24 (a : Kˣ) (d s : ℤ) (r : K) (f : TS K) (k : ℤ) :
    z2 a 0 (z0 d s r * f) k =
      r * ((a ^ d : Kˣ) : K) * z2 a 0 f (k - s) := by
  classical
  let S := (f.finite_below 0 (k - s)).toFinset.image Prod.fst
  rw [z1 a 0 (z0 d s r * f) k (S.image (· + d))
      (fun m hm => by
        simp only [zero_mul, sub_zero, monomial_mul_coeff] at hm
        have hnz : f.coeff (m - d) (k - s) ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
        exact mem_image.2 ⟨m - d, mem_image.2 ⟨(m - d, k - s),
          (mtf _).2 ⟨by simp, hnz⟩, rfl⟩, by ring⟩),
    z1 a 0 f (k - s) S
      (fun m hm => mem_image.2 ⟨(m, k - s), (mtf _).2 ⟨by simp, by simpa using hm⟩, rfl⟩),
    sum_image (by intro x _ y _ h; linarith), mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [zero_mul, sub_zero, monomial_mul_coeff, add_sub_cancel_right, zpow_add, val_mul]
  ring
lemma z170 (c : Kˣ) (n k : ℤ) :
    z2 c⁻¹ 0 (JDiv c n) k =
      if n = 0 then (if 0 ≤ k then PowerSeries.coeff k.toNat (eulerProd (K := K) ^ 2) else 0) else 0 := by
  by_cases hn : n = 0
  . subst hn; rw [if_pos rfl]
    have h0 : JDiv c 0 = z62 c := by
      unfold JDiv; simp [z178]; change z0 0 0 1 * z62 c = z62 c; exact one_mul _
    rw [h0]
    by_cases hk : 0 ≤ k
    . lift k to ℕ using hk
      rw [if_pos (natCast_nonneg k), Int.toNat_natCast, <- evalZPS_coeff, <- z247 c,
        z91, mul_inv_cancel, z216]
    . rw [if_neg hk]; classical
      rw [z1 c⁻¹ 0 (z62 c) k ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        have := le_trans (abs_nonneg m) (z74 c hm).1; omega
  . rw [if_neg hn]
    have hJ0 : ∀ j : ℤ, z2 c⁻¹ 0 (z6 c) j = 0 := by
      intro j
      by_cases hj : 0 ≤ j
      . lift j to ℕ using hj
        rw [<- evalZPS_coeff, <- z99 c, z91, mul_inv_cancel, z101, map_zero]
      . classical rw [z1 c⁻¹ 0 (z6 c) j ∅]
        . simp
        . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (z13 c hm) hj
    have hstep : ∀ j : ℤ, z2 c⁻¹ 0 (JDiv c n) j = z2 c⁻¹ 0 (JDiv c n) (j - n) := by
      intro j
      have h1 := congrArg (fun g => z2 c⁻¹ 0 g j) (z136 c n)
      rw [sub_mul, one_mul, hJ0 j] at h1
      have hsub : z2 c⁻¹ 0 (JDiv c n - z0 1 n (c : K) * JDiv c n) j =
          z2 c⁻¹ 0 (JDiv c n) j - z2 c⁻¹ 0 (z0 1 n (c : K) * JDiv c n) j := by
        classical
        let f1 := JDiv c n
        let f2 := z0 1 n (c : K) * JDiv c n
        let S := ((f1.finite_below 0 j).toFinset ∪ (f2.finite_below 0 j).toFinset).image Prod.fst
        rw [z1 c⁻¹ 0 (f1 - f2) j S, z1 c⁻¹ 0 f1 j S,
          z1 c⁻¹ 0 f2 j S, <- sum_sub_distrib]
        . refine sum_congr rfl fun m _ => by rw [sub_coeff]; ring
        . intro m hm; exact mem_image.2 ⟨(m, j), mem_union_right _ ((mtf _).2 ⟨by simp, by simpa using hm⟩), rfl⟩
        . intro m hm; exact mem_image.2 ⟨(m, j), mem_union_left _ ((mtf _).2 ⟨by simp, by simpa using hm⟩), rfl⟩
        . intro m hm; simp only [sub_coeff, zero_mul, sub_zero] at hm
          by_cases h1' : f1.coeff m j ≠ 0
          . exact mem_image.2 ⟨(m, j), mem_union_left _ ((mtf _).2 ⟨by simp, h1'⟩), rfl⟩
          . push Not at h1'
            have h2' : f2.coeff m j ≠ 0 := fun h0 => hm (by rw [h1', h0, sub_zero])
            exact mem_image.2 ⟨(m, j), mem_union_right _ ((mtf _).2 ⟨by simp, h2'⟩), rfl⟩
      rw [hsub, z24, zpow_one, Units.mul_inv, one_mul] at h1
      exact sub_eq_zero.1 h1
    have hlow : ∀ j : ℤ, j < (JDiv c n).minSlope 0 -> z2 c⁻¹ 0 (JDiv c n) j = 0 := by
      intro j hj; classical
      rw [z1 c⁻¹ 0 (JDiv c n) j ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        have := (JDiv c n).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
    have hstep_abs : ∀ j : ℤ, z2 c⁻¹ 0 (JDiv c n) j = z2 c⁻¹ 0 (JDiv c n) (j - |n|) := by
      intro j
      by_cases hpos : 0 < n
      . rw [abs_of_pos hpos]; exact hstep j
      . have hneg : n < 0 := lt_of_le_of_ne (not_lt.1 hpos) hn
        rw [abs_of_neg hneg]
        have := (hstep (j + n)).symm
        have hsub : j + n - n = j := by ring
        have hadd : j - -n = j + n := by ring
        rw [hsub] at this; rwa [hadd]
    have hiter : ∀ t : ℕ, z2 c⁻¹ 0 (JDiv c n) k = z2 c⁻¹ 0 (JDiv c n) (k - (t : ℤ) * |n|) := by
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
noncomputable def z14 (d : ℤ) (w₀ : Kˣ) (t : ℤ) : TS K where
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
noncomputable def z37 (w₀ : Kˣ) (t : ℤ) : TS K := z14 0 w₀ t
lemma z44 (d : ℤ) (w₀ : Kˣ) (t m k B : ℤ) (hB : |k| + |t| + 2 ≤ B) :
    (z14 d w₀ t).coeff m k =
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
lemma z82 (d : ℤ) (w₀ : Kˣ) (t s : ℤ) :
    z5 s (z14 d w₀ t) = z14 d w₀ (t + s * d) := by
  apply z21; intro m k
  let B : ℤ := |k - s * m| + |k| + |t| + |t + s * d| + 4
  rw [shiftZ_coeff, z44 d w₀ t m (k - s * m) B (by dsimp [B]; linarith [abs_nonneg k, abs_nonneg (t + s * d)]),
    z44 d w₀ (t + s * d) m k B (by dsimp [B]; linarith [abs_nonneg (k - s * m), abs_nonneg t])]
  refine sum_congr rfl fun n _ => ?_
  have hiff : (m = d * n /\ k - s * m = n * (3 * n + 1) / 2 + t * n) ↔
      (m = d * n /\ k = n * (3 * n + 1) / 2 + (t + s * d) * n) := by
    constructor
    . rintro ⟨rfl, h⟩; exact ⟨rfl, by linarith⟩
    . rintro ⟨rfl, h⟩; exact ⟨rfl, by linarith⟩
  by_cases h : m = d * n /\ k = n * (3 * n + 1) / 2 + (t + s * d) * n
  . rw [if_pos (hiff.2 h), if_pos h]
  . rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
lemma z185 (d : ℤ) (w₀ : Kˣ) (t : ℤ) :
    z14 d w₀ (t - 3) = -(z0 d (t - 1) (w₀ : K) * z14 d w₀ t) := by
  apply z21; intro m k
  let B : ℤ := |k| + |k - (t - 1)| + |t| + |t - 3| + 6
  rw [neg_coeff, monomial_mul_coeff,
    z44 d w₀ (t - 3) m k (B + 1) (by dsimp [B]; linarith [abs_nonneg (k - (t - 1)), abs_nonneg t]),
    z44 d w₀ t (m - d) (k - (t - 1)) B (by dsimp [B]; linarith [abs_nonneg k, abs_nonneg (t - 3)])]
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
noncomputable def z42 (c w₀ : Kˣ) (s : ℤ) : TS K where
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
    have hsq := z96 c n m (k - n * (3 * n + 1) / 2 - s * n) hjnz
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
lemma z113 (c w₀ : Kˣ) (s m k B : ℤ) (hB : |k| + |s| + 2 ≤ B) :
    (z42 c w₀ s).coeff m k =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) := by
  change ∑ n ∈ Icc (-(|k| + |s| + 2)) (|k| + |s| + 2), _ = _
  refine sum_subset (Icc_subset_Icc (by omega) hB) fun n _ hnot => ?_
  by_contra hne
  have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := fun h0 => hne (by simp [h0])
  have hsq := z96 c n m (k - n * (3 * n + 1) / 2 - s * n) hjnz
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
theorem z288 (c w₀ : Kˣ) (s : ℤ) :
    -(z0 1 (s - 1) ((c * w₀ : Kˣ) : K) * z5 1 (z42 c w₀ s)) +
      z0 3 0 ((c ^ 3 : Kˣ) : K) * z42 c w₀ s =
    -(z6 c * (z37 w₀ (s - 3) + z0 1 0 (c : K) * z37 w₀ (s - 2) +
      z0 2 0 ((c ^ 2 : Kˣ) : K) * z37 w₀ (s - 1))) := by
  apply z21; intro m k
  let B : ℤ := |k| + |k - (s - 1) - (m - 1)| + (|s| + 6) * (|s| + 6) + |m| + 20
  have hB_s : |s| ≤ (|s| + 6) * (|s| + 6) := by nlinarith [abs_nonneg s]
  have hL1 : (-(z0 1 (s - 1) ((c * w₀ : Kˣ) : K) * z5 1 (z42 c w₀ s))).coeff m k =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (-((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n))) := by
    rw [neg_coeff, monomial_mul_coeff, shiftZ_coeff,
      z113 c w₀ s (m - 1) (k - (s - 1) - 1 * (m - 1)) (B + 1)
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
        (z290 c (n - 1))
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
      have hsq := z96 c j (m - 1) (k - (s - 1) - 1 * (m - 1) - j * (3 * j + 1) / 2 - s * j) hjnz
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
  have hL2 : (z0 3 0 ((c ^ 3 : Kˣ) : K) * z42 c w₀ s).coeff m k =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (((c ^ 3 : Kˣ) : K) * (JDiv c n).coeff (m - 3) (k - n * (3 * n + 1) / 2 - s * n)) := by
    rw [monomial_mul_coeff, sub_zero,
      z113 c w₀ s (m - 3) k B
        (by dsimp [B]; linarith [abs_nonneg (k - (s - 1) - (m - 1)), abs_nonneg m, hB_s]),
      mul_sum]
    refine sum_congr rfl fun n _ => by ring
  have hterm : ∀ n : ℤ,
      -((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n)) +
        ((c ^ 3 : Kˣ) : K) * (JDiv c n).coeff (m - 3) (k - n * (3 * n + 1) / 2 - s * n) =
      -((z6 c).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n) +
        (c : K) * (z6 c).coeff (m - 1) (k - n * (3 * n + 1) / 2 - (s - 2) * n) +
        ((c ^ 2 : Kˣ) : K) * (z6 c).coeff (m - 2) (k - n * (3 * n + 1) / 2 - (s - 1) * n)) := by
    intro n
    have hpoly : (z0 3 (3 * n) ((c ^ 3 : Kˣ) : K) - 1) * JDiv c n =
        -((1 + z0 1 n (c : K) + z0 2 (2 * n) ((c ^ 2 : Kˣ) : K)) * z6 c) := by
      have hfac : z0 3 (3 * n) ((c ^ 3 : Kˣ) : K) - 1 =
          -((1 + z0 1 n (c : K) + z0 2 (2 * n) ((c ^ 2 : Kˣ) : K)) * (1 - z0 1 n (c : K))) := by
        have hm1 : z0 1 n (c : K) * z0 1 n (c : K) = z0 2 (2 * n) ((c ^ 2 : Kˣ) : K) := by
          rw [z7, sq]; congr 1; ring
        have hm2 : z0 2 (2 * n) ((c ^ 2 : Kˣ) : K) * z0 1 n (c : K) = z0 3 (3 * n) ((c ^ 3 : Kˣ) : K) := by
          have hc : ((c ^ 2 : Kˣ) : K) * (c : K) = ((c ^ 3 : Kˣ) : K) := by rw [<- val_mul, <- pow_succ]
          rw [z7, hc]; congr 1; ring
        calc z0 3 (3 * n) ((c ^ 3 : Kˣ) : K) - 1
            = z0 2 (2 * n) ((c ^ 2 : Kˣ) : K) * z0 1 n (c : K) - 1 := by rw [hm2]
          _ = -((1 + z0 1 n (c : K) + z0 2 (2 * n) ((c ^ 2 : Kˣ) : K)) * (1 - z0 1 n (c : K))) := by
                have : (1 + z0 1 n (c : K) + z0 2 (2 * n) ((c ^ 2 : Kˣ) : K)) * (1 - z0 1 n (c : K)) =
                    1 - z0 2 (2 * n) ((c ^ 2 : Kˣ) : K) * z0 1 n (c : K) +
                      (z0 2 (2 * n) ((c ^ 2 : Kˣ) : K) - z0 1 n (c : K) * z0 1 n (c : K)) := by ring
                rw [this, hm1, sub_self, add_zero]; ring
      rw [hfac, neg_mul, mul_assoc, z136]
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
      (z6 c * (z0 a 0 r * z37 w₀ t)).coeff m k =
        ∑ n ∈ Icc (-B) B,
          (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
            (r * (z6 c).coeff (m - a) (k - n * (3 * n + 1) / 2 - t * n)) := by
    intro a r t ht; classical
    have hcomm : z6 c * (z0 a 0 r * z37 w₀ t) = z37 w₀ t * (z0 a 0 r * z6 c) := by ring
    rw [hcomm]
    change (mul (z37 w₀ t) (z0 a 0 r * z6 c)).coeff m k = _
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
    rw [z10 (z37 w₀ t) (z0 a 0 r * z6 c) m k T0]
    . rw [sum_image (by intro x _ y _ h; exact congrArg Prod.snd h)]
      have hth : ∀ y ∈ Kset, (z37 w₀ t).coeff 0 y =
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
        rw [z37, z44 0 w₀ t 0 y B hyB]
        refine sum_congr rfl fun n _ => by simp
      calc ∑ y ∈ Kset, (z37 w₀ t).coeff 0 y * (z0 a 0 r * z6 c).coeff (m - 0) (k - y)
          = ∑ y ∈ Kset, ∑ n ∈ Icc (-B) B,
              (if y = n * (3 * n + 1) / 2 + t * n
                then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0) *
                (r * (z6 c).coeff (m - a) (k - y)) := by
              refine sum_congr rfl fun y hy => ?_
              rw [hth y hy, sum_mul, sub_zero, monomial_mul_coeff, sub_zero]
        _ = ∑ n ∈ Icc (-B) B, ∑ y ∈ Kset,
              (if y = n * (3 * n + 1) / 2 + t * n
                then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) * (r * (z6 c).coeff (m - a) (k - y)) else 0) := by
              rw [sum_comm]
              refine sum_congr rfl fun n _ => sum_congr rfl fun y _ => by split_ifs <;> ring
        _ = ∑ n ∈ Icc (-B) B,
              (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
                (r * (z6 c).coeff (m - a) (k - n * (3 * n + 1) / 2 - t * n)) := by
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
                have hj0 : (z6 c).coeff (m - a) (k - n * (3 * n + 1) / 2 - t * n) = 0 := by
                  by_contra hne; have := z13 c hne; omega
                rw [hj0, mul_zero, mul_zero]
    . intro p hf hg
      rw [monomial_mul_coeff, sub_zero] at hg
      have hjnz : (z6 c).coeff (m - p.1 - a) (k - p.2) ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      have hkn : 0 ≤ k - p.2 := z13 c hjnz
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
  have hm0 : z0 0 0 (1 : K) * z37 w₀ (s - 3) = z37 w₀ (s - 3) := one_mul _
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
          (-((z6 c).coeff m (k - n * (3 * n + 1) / 2 - (s - 3) * n) +
            (c : K) * (z6 c).coeff (m - 1) (k - n * (3 * n + 1) / 2 - (s - 2) * n) +
            ((c ^ 2 : Kˣ) : K) * (z6 c).coeff (m - 2) (k - n * (3 * n + 1) / 2 - (s - 1) * n))) := by rw [ht]
    _ = _ := by rw [sub_zero, one_mul]; ring
lemma z217 (c w₀ : Kˣ) (s k : ℤ) :
    z2 c⁻¹ 0 (z42 c w₀ s) k =
      if 0 ≤ k then PowerSeries.coeff k.toNat (eulerProd (K := K) ^ 2) else 0 := by
  classical
  let B : ℤ := |k| + |s| + 2
  let M : ℤ := |k| + |s| + 4
  let S : Finset ℤ := Icc (-M) M
  have hmemS : ∀ m : ℤ, (z42 c w₀ s).coeff m (k - 0 * m) ≠ 0 -> m ∈ S := by
    intro m hm; simp only [zero_mul, sub_zero] at hm
    have hex : ∃ n ∈ Icc (-B) B, (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
        (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (sum_eq_zero hall)
    rcases hex with ⟨n, _, hn⟩
    have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := fun h0 => hn (by simp [h0])
    have hsq := z96 c n m (k - n * (3 * n + 1) / 2 - s * n) hjnz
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
  rw [z1 c⁻¹ 0 (z42 c w₀ s) k S hmemS]
  have hswap : ∑ m ∈ S, (z42 c w₀ s).coeff m (k - 0 * m) * (((c⁻¹ ^ m : Kˣ) : K)) =
      ∑ n ∈ Icc (-B) B, (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
        z2 c⁻¹ 0 (JDiv c n) (k - n * (3 * n + 1) / 2 - s * n) := by
    have h1 : ∑ m ∈ S, (z42 c w₀ s).coeff m (k - 0 * m) * (((c⁻¹ ^ m : Kˣ) : K)) =
        ∑ m ∈ S, ∑ n ∈ Icc (-B) B,
          (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
            ((JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) * (((c⁻¹ ^ m : Kˣ) : K))) := by
      refine sum_congr rfl fun m _ => ?_
      rw [zero_mul, sub_zero, z113 c w₀ s m k B (le_refl B), sum_mul]
      refine sum_congr rfl fun n _ => by ring
    rw [h1, sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [<- mul_sum]
    congr 1
    rw [z1 c⁻¹ 0 (JDiv c n) (k - n * (3 * n + 1) / 2 - s * n) S]
    . refine sum_congr rfl fun m _ => by rw [zero_mul, sub_zero]
    . intro m hm
      simp only [zero_mul, sub_zero] at hm
      have hsq := z96 c n m (k - n * (3 * n + 1) / 2 - s * n) hm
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
  . rw [z170, if_pos rfl]; simp
  . intro n _ hn; rw [z170, if_neg hn, mul_zero]
  . intro hnot; exact absurd h0mem hnot
noncomputable def z54 (r : ℤ) : TS (LP ℤ) :=
  let b : (LP ℤ)ˣ := z9
  let Jb : PS (LP ℤ) := z4 b⁻¹ 0 (z6 1)
  z0 (r - 2) 0 1 * z3 Jb * z14 2 b⁻¹ (r - 2) +
    -(z0 (-1) 0 1 * z6 b⁻¹ * z14 (-1) b⁻¹ (r - 2)) +
    z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1 * z14 (-1) (b ^ 2) (r - 2)
private lemma z57 : z0 0 0 (1 : K) = 1 := rfl
private lemma z109 :
    z5 1 (z6 (1 : (LP ℤ)ˣ)) = -(z0 (-1) 0 (1 : LP ℤ) * z6 1) := by
  have h0 := z95 (1 : (LP ℤ)ˣ); rw [val_one] at h0
  calc z5 1 (z6 (1 : (LP ℤ)ˣ))
      = z0 (-1) 0 (1 : LP ℤ) * (z0 1 0 (1 : LP ℤ) * z5 1 (z6 1)) := by
          rw [<- mul_assoc, z7, mul_one, show (-1 : ℤ) + 1 = 0 by norm_num,
            show (0 : ℤ) + 0 = 0 by norm_num, z57, one_mul]
    _ = z0 (-1) 0 (1 : LP ℤ) * (-z6 1) := by rw [h0]
    _ = -(z0 (-1) 0 (1 : LP ℤ) * z6 1) := by ring
lemma z208 :
    z5 1 (z54 1) = -(z0 (-1) (-1) (z9 : LP ℤ) * z54 0) := by
  let b : (LP ℤ)ˣ := z9
  have hJb : z5 1 (z3 (z4 b⁻¹ 0 (z6 (1 : (LP ℤ)ˣ)))) =
      z3 (z4 b⁻¹ 0 (z6 1)) := z69 1 _
  have hJ1 := z109
  have hJb' : z5 1 (z6 b⁻¹) = -(z0 (-1) 0 (b : LP ℤ) * z6 b⁻¹) := by
    have h0 := z95 b⁻¹
    calc z5 1 (z6 b⁻¹) = z0 (-1) 0 (b : LP ℤ) *
            (z0 1 0 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z5 1 (z6 b⁻¹)) := by
            rw [<- mul_assoc, z7, Units.mul_inv, show (-1 : ℤ) + 1 = 0 by norm_num,
              show (0 : ℤ) + 0 = 0 by norm_num, z57, one_mul]
      _ = z0 (-1) 0 (b : LP ℤ) * (-z6 b⁻¹) := by rw [h0]
      _ = -(z0 (-1) 0 (b : LP ℤ) * z6 b⁻¹) := by ring
  have hth1 : z14 2 b⁻¹ 1 = -(z0 (-2) 0 (b : LP ℤ) * z14 2 b⁻¹ (-2)) := by
    have hst := z185 (K := LP ℤ) 2 b⁻¹ 1
    rw [show (1 : ℤ) - 3 = -2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num] at hst
    calc z14 2 b⁻¹ 1 = z0 (-2) 0 (b : LP ℤ) *
            (z0 2 0 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z14 2 b⁻¹ 1) := by
            rw [<- mul_assoc, z7, Units.mul_inv, show (-2 : ℤ) + 2 = 0 by norm_num,
              show (0 : ℤ) + 0 = 0 by norm_num, z57, one_mul]
      _ = z0 (-2) 0 (b : LP ℤ) * (-z14 2 b⁻¹ (-2)) := by rw [hst, neg_neg]
      _ = -(z0 (-2) 0 (b : LP ℤ) * z14 2 b⁻¹ (-2)) := by ring
  dsimp only [z54]
  rw [z126, z126, z115, z23, z23, z23, z23,
    z23, z23, z25, z25, z25,
    hJb, hJ1, hJb', z82, z82, z82]
  rw [show (1 : ℤ) - 2 + 1 * 2 = 1 by norm_num, show (1 : ℤ) - 2 + 1 * (-1) = -2 by norm_num,
    show (0 : ℤ) - 2 = -2 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, hth1]
  have hm1 : z0 (-1) (0 + 1 * -1) (1 : LP ℤ) * z0 (-2) 0 (b : LP ℤ) =
      z0 (-1) (-1) (b : LP ℤ) * z0 (-2) 0 1 := by
    rw [z7, z7]; congr 1; ring
  have hm2 : z0 (-1) (0 + 1 * -1) (1 : LP ℤ) * z0 (-1) 0 (b : LP ℤ) =
      z0 (-1) (-1) (b : LP ℤ) * z0 (-1) 0 1 := by
    rw [z7, z7]; congr 1; ring
  have hm3 : z0 (-1) (0 + 1 * -1) ((b ^ (-1 : ℤ) : (LP ℤ)ˣ) : LP ℤ) * z0 (-1) 0 1 =
      z0 (-1) (-1) (b : LP ℤ) *
        z0 (-1) 0 ((b ^ (-2 : ℤ) : (LP ℤ)ˣ) : LP ℤ) := by
    rw [z7, z7, mul_one]
    have hb : (b : LP ℤ) * ((b ^ (-2 : ℤ) : (LP ℤ)ˣ) : LP ℤ) =
        ((b ^ (-1 : ℤ) : (LP ℤ)ˣ) : LP ℤ) := by
      have : (b : (LP ℤ)ˣ) * b ^ (-2 : ℤ) = b ^ (-1 : ℤ) := by
        rw [show (-1 : ℤ) = 1 + (-2) by norm_num, zpow_add, zpow_one]
      exact congrArg Units.val this
    rw [hb]; congr 1
  calc z0 (-1) (0 + 1 * -1) 1 * z3 (z4 b⁻¹ 0 (z6 1)) * -(z0 (-2) 0 ↑b * z14 2 b⁻¹ (-2)) +
        -(z0 (-1) (0 + 1 * -1) 1 * -(z0 (-1) 0 ↑b * z6 b⁻¹) * z14 (-1) b⁻¹ (-2)) +
        z0 (-1) (0 + 1 * -1) ↑(b ^ (-1 : ℤ)) * -(z0 (-1) 0 1 * z6 1) * z14 (-1) (b ^ 2) (-2)
      = -((z0 (-1) (0 + 1 * -1) 1 * z0 (-2) 0 ↑b) * z3 (z4 b⁻¹ 0 (z6 1)) * z14 2 b⁻¹ (-2) -
          (z0 (-1) (0 + 1 * -1) 1 * z0 (-1) 0 ↑b) * z6 b⁻¹ * z14 (-1) b⁻¹ (-2) +
          (z0 (-1) (0 + 1 * -1) ↑(b ^ (-1 : ℤ)) * z0 (-1) 0 1) * z6 1 * z14 (-1) (b ^ 2) (-2)) := by ring
    _ = _ := by rw [hm1, hm2, hm3]; ring
lemma z174 :
    z5 1 (z54 2) = -(z0 (-1) (-1) (z9 : LP ℤ) * z54 1) := by
  let b : (LP ℤ)ˣ := z9
  have hJb : z5 1 (z3 (z4 b⁻¹ 0 (z6 (1 : (LP ℤ)ˣ)))) =
      z3 (z4 b⁻¹ 0 (z6 1)) := z69 1 _
  have hJ1 := z109
  have hJb' : z5 1 (z6 b⁻¹) = -(z0 (-1) 0 (b : LP ℤ) * z6 b⁻¹) := by
    have h0 := z95 b⁻¹
    calc z5 1 (z6 b⁻¹) = z0 (-1) 0 (b : LP ℤ) *
            (z0 1 0 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z5 1 (z6 b⁻¹)) := by
            rw [<- mul_assoc, z7, Units.mul_inv, show (-1 : ℤ) + 1 = 0 by norm_num,
              show (0 : ℤ) + 0 = 0 by norm_num, z57, one_mul]
      _ = z0 (-1) 0 (b : LP ℤ) * (-z6 b⁻¹) := by rw [h0]
      _ = -(z0 (-1) 0 (b : LP ℤ) * z6 b⁻¹) := by ring
  have hth2 : z14 2 b⁻¹ 2 = -(z0 (-2) (-1) (b : LP ℤ) * z14 2 b⁻¹ (-1)) := by
    have hst := z185 (K := LP ℤ) 2 b⁻¹ 2
    rw [show (2 : ℤ) - 3 = -1 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at hst
    calc z14 2 b⁻¹ 2 = z0 (-2) (-1) (b : LP ℤ) *
            (z0 2 1 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z14 2 b⁻¹ 2) := by
            rw [<- mul_assoc, z7, Units.mul_inv, show (-2 : ℤ) + 2 = 0 by norm_num,
              show (-1 : ℤ) + 1 = 0 by norm_num, z57, one_mul]
      _ = z0 (-2) (-1) (b : LP ℤ) * (-z14 2 b⁻¹ (-1)) := by rw [hst, neg_neg]
      _ = -(z0 (-2) (-1) (b : LP ℤ) * z14 2 b⁻¹ (-1)) := by ring
  dsimp only [z54]
  rw [z126, z126, z115, z23, z23, z23, z23,
    z23, z23, z25, z25, z25,
    hJb, hJ1, hJb', z82, z82, z82]
  rw [show (2 : ℤ) - 2 + 1 * 2 = 2 by norm_num, show (2 : ℤ) - 2 + 1 * (-1) = -1 by norm_num,
    show (2 : ℤ) - 2 = 0 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, hth2]
  have hm1 : z0 0 (0 + 1 * 0) (1 : LP ℤ) * z0 (-2) (-1) (b : LP ℤ) =
      z0 (-1) (-1) (b : LP ℤ) * z0 (-1) 0 1 := by
    rw [z7, z7]; congr 1; ring
  have hm2 : z0 (-1) (0 + 1 * -1) (1 : LP ℤ) * z0 (-1) 0 (b : LP ℤ) =
      z0 (-1) (-1) (b : LP ℤ) * z0 (-1) 0 1 := by
    rw [z7, z7]; congr 1; ring
  have hm3 : z0 (-1) (0 + 1 * -1) ((b ^ (0 : ℤ) : (LP ℤ)ˣ) : LP ℤ) * z0 (-1) 0 1 =
      z0 (-1) (-1) (b : LP ℤ) *
        z0 (-1) 0 ((b ^ (-1 : ℤ) : (LP ℤ)ˣ) : LP ℤ) := by
    rw [z7, z7, mul_one, zpow_zero, val_one]
    have hb : (b : LP ℤ) * ((b ^ (-1 : ℤ) : (LP ℤ)ˣ) : LP ℤ) = 1 := by
      rw [zpow_neg, zpow_one]; exact Units.mul_inv b
    rw [hb]; congr 1
  calc z0 0 (0 + 1 * 0) 1 * z3 (z4 b⁻¹ 0 (z6 1)) * -(z0 (-2) (-1) ↑b * z14 2 b⁻¹ (-1)) +
        -(z0 (-1) (0 + 1 * -1) 1 * -(z0 (-1) 0 ↑b * z6 b⁻¹) * z14 (-1) b⁻¹ (-1)) +
        z0 (-1) (0 + 1 * -1) ↑(b ^ (0 : ℤ)) * -(z0 (-1) 0 1 * z6 1) * z14 (-1) (b ^ 2) (-1)
      = -((z0 0 (0 + 1 * 0) 1 * z0 (-2) (-1) ↑b) * z3 (z4 b⁻¹ 0 (z6 1)) * z14 2 b⁻¹ (-1) -
          (z0 (-1) (0 + 1 * -1) 1 * z0 (-1) 0 ↑b) * z6 b⁻¹ * z14 (-1) b⁻¹ (-1) +
          (z0 (-1) (0 + 1 * -1) ↑(b ^ (0 : ℤ)) * z0 (-1) 0 1) * z6 1 * z14 (-1) (b ^ 2) (-1)) := by ring
    _ = _ := by rw [hm1, hm2, hm3]; ring
lemma z175 :
    z5 1 (z54 0) = z0 (-2) (-2) 1 * z54 2 := by
  let b : (LP ℤ)ˣ := z9
  have hJb : z5 1 (z3 (z4 b⁻¹ 0 (z6 (1 : (LP ℤ)ˣ)))) =
      z3 (z4 b⁻¹ 0 (z6 1)) := z69 1 _
  have hJ1 := z109
  have hJb' : z5 1 (z6 b⁻¹) = -(z0 (-1) 0 (b : LP ℤ) * z6 b⁻¹) := by
    have h0 := z95 b⁻¹
    calc z5 1 (z6 b⁻¹) = z0 (-1) 0 (b : LP ℤ) *
            (z0 1 0 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z5 1 (z6 b⁻¹)) := by
            rw [<- mul_assoc, z7, Units.mul_inv, show (-1 : ℤ) + 1 = 0 by norm_num,
              show (0 : ℤ) + 0 = 0 by norm_num, z57, one_mul]
      _ = z0 (-1) 0 (b : LP ℤ) * (-z6 b⁻¹) := by rw [h0]
      _ = -(z0 (-1) 0 (b : LP ℤ) * z6 b⁻¹) := by ring
  have hthA : z14 (-1) b⁻¹ (-3) = -(z0 (-1) (-1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z14 (-1) b⁻¹ 0) := by
    have h := z185 (K := LP ℤ) (-1) b⁻¹ 0
    rw [show (0 : ℤ) - 3 = -3 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num] at h; exact h
  have hthB : z14 (-1) (b ^ 2) (-3) = -(z0 (-1) (-1) ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) * z14 (-1) (b ^ 2) 0) := by
    have h := z185 (K := LP ℤ) (-1) (b ^ 2) 0
    rw [show (0 : ℤ) - 3 = -3 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num] at h; exact h
  dsimp only [z54]
  rw [z126, z126, z115, z23, z23, z23, z23,
    z23, z23, z25, z25, z25,
    hJb, hJ1, hJb', z82, z82, z82]
  rw [show (0 : ℤ) - 2 + 1 * 2 = 0 by norm_num, show (0 : ℤ) - 2 + 1 * (-1) = -3 by norm_num,
    show (2 : ℤ) - 2 = 0 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num, hthA, hthB]
  have hm1 : z0 (-2) (0 + 1 * -2) (1 : LP ℤ) =
      z0 (-2) (-2) 1 * z0 0 0 1 := by rw [z7]; congr 1; ring
  have hm2 : z0 (-1) (0 + 1 * -1) (1 : LP ℤ) * z0 (-1) 0 (b : LP ℤ) *
        z0 (-1) (-1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) =
      z0 (-2) (-2) 1 * z0 (-1) 0 1 := by
    rw [z7, z7, z7, one_mul, one_mul, Units.mul_inv]; congr 1; ring
  have hm3 : z0 (-1) (0 + 1 * -1) ((b ^ (-2 : ℤ) : (LP ℤ)ˣ) : LP ℤ) *
        z0 (-1) 0 1 * z0 (-1) (-1) ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) =
      z0 (-2) (-2) 1 * z0 (-1) 0 ((b ^ (0 : ℤ) : (LP ℤ)ˣ) : LP ℤ) := by
    rw [z7, z7, z7, mul_one, zpow_zero, val_one]
    have hb : ((b ^ (-2 : ℤ) : (LP ℤ)ˣ) : LP ℤ) *
        ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) = 1 := by
      have : b ^ (-2 : ℤ) * b ^ (2 : ℤ) = 1 := by rw [<- zpow_add]; simp
      exact congrArg Units.val this
    rw [hb]; congr 1; ring
  calc z0 (-2) (0 + 1 * -2) 1 * z3 (z4 b⁻¹ 0 (z6 1)) * z14 2 b⁻¹ 0 +
        -(z0 (-1) (0 + 1 * -1) 1 * -(z0 (-1) 0 ↑b * z6 b⁻¹) * -(z0 (-1) (-1) ↑b⁻¹ * z14 (-1) b⁻¹ 0)) +
        z0 (-1) (0 + 1 * -1) ↑(b ^ (-2 : ℤ)) * -(z0 (-1) 0 1 * z6 1) * -(z0 (-1) (-1) ↑(b ^ 2) * z14 (-1) (b ^ 2) 0)
      = z0 (-2) (0 + 1 * -2) 1 * z3 (z4 b⁻¹ 0 (z6 1)) * z14 2 b⁻¹ 0 -
        (z0 (-1) (0 + 1 * -1) 1 * z0 (-1) 0 ↑b * z0 (-1) (-1) ↑b⁻¹) * z6 b⁻¹ * z14 (-1) b⁻¹ 0 +
        (z0 (-1) (0 + 1 * -1) ↑(b ^ (-2 : ℤ)) * z0 (-1) 0 1 * z0 (-1) (-1) ↑(b ^ 2)) * z6 1 * z14 (-1) (b ^ 2) 0 := by ring
    _ = _ := by rw [hm1, hm2, hm3]; ring
lemma z58 (a : Kˣ) (k : ℤ) (f g : TS K) (n : ℤ) :
    z2 a k (f + g) n = z2 a k f n + z2 a k g n := by
  classical
  let S := ((f.finite_below k n).toFinset ∪ (g.finite_below k n).toFinset).image Prod.fst
  rw [z1 a k (f + g) n S, z1 a k f n S, z1 a k g n S,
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
lemma z92 (a : Kˣ) (k : ℤ) (f : TS K) (n : ℤ) :
    z2 a k (-f) n = -z2 a k f n := by
  have h := z58 a k f (-f) n
  rw [add_neg_cancel] at h
  have hz : z2 a k (0 : TS K) n = 0 := by
    classical rw [z1 a k 0 n ∅]
    . simp
    . intro m hm; exact absurd rfl hm
  rw [hz] at h; exact eq_neg_of_add_eq_zero_right h.symm
lemma z50 (a : Kˣ) (f g : TS K) (n : ℤ) :
    z2 a 0 (f * g) n =
      ∑ j ∈ Icc (f.minSlope 0) (n - g.minSlope 0),
        z2 a 0 f j * z2 a 0 g (n - j) := by
  classical
  let Sf := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  let Sg := (g.finite_below 0 (n - f.minSlope 0)).toFinset
  let Sm : Finset ℤ := (Sf.image Prod.fst) ∪ (Sg.image Prod.fst) ∪
    ((Sf ×ˢ Sg).image fun p => p.1.1 + p.2.1)
  have hL : z2 a 0 (f * g) n =
      ∑ p ∈ Sf ×ˢ Sg, if p.1.2 + p.2.2 = n then
        (f.coeff p.1.1 p.1.2 * (((a ^ p.1.1 : Kˣ) : K))) *
          (g.coeff p.2.1 p.2.2 * (((a ^ p.2.1 : Kˣ) : K))) else 0 := by
    rw [z1 a 0 (f * g) n Sm]
    . have h1 : ∀ m ∈ Sm, (f * g).coeff m (n - 0 * m) * (((a ^ m : Kˣ) : K)) =
          ∑ p ∈ Sf, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) * (((a ^ m : Kˣ) : K)) := by
        intro m _
        change (mul f g).coeff m (n - 0 * m) * _ = _
        rw [zero_mul, sub_zero, z10 f g m n Sf (fun p hf hg => by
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
      have hex : ∃ p ∈ (z17 f g m n).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) ≠ 0 := by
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
      z2 a 0 f j * z2 a 0 g (n - j) =
      ∑ p ∈ Sf ×ˢ Sg, if p.1.2 = j /\ p.2.2 = n - j then
        (f.coeff p.1.1 p.1.2 * (((a ^ p.1.1 : Kˣ) : K))) *
          (g.coeff p.2.1 p.2.2 * (((a ^ p.2.1 : Kˣ) : K))) else 0 := by
    intro j hj
    have hj' := mem_Icc.1 hj
    rw [z1 a 0 f j (Sf.image Prod.fst) (fun m hm => by
        simp only [zero_mul, sub_zero] at hm
        exact mem_image.2 ⟨(m, j), (mtf _).2 ⟨by simp; omega, hm⟩, rfl⟩),
      z1 a 0 g (n - j) (Sg.image Prod.fst) (fun m hm => by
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
lemma z64 (a : Kˣ) (d : ℤ) (w₀ : Kˣ) (t k : ℤ) :
    z2 a 0 (z14 d w₀ t) k = (z37 (w₀ * a ^ d) t).coeff 0 k := by
  classical
  let B : ℤ := |k| + |t| + 2
  let S : Finset ℤ := (Icc (-B) B).image (d * ·)
  rw [z1 a 0 (z14 d w₀ t) k S]
  . have h1 : ∀ m ∈ S, (z14 d w₀ t).coeff m (k - 0 * m) * (((a ^ m : Kˣ) : K)) =
        ∑ n ∈ Icc (-B) B,
          if m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
          then (if Even n then (1 : K) else -1) * (((w₀ * a ^ d) ^ n : Kˣ) : K) else 0 := by
      intro m _
      rw [zero_mul, sub_zero, z44 d w₀ t m k B (le_refl B), sum_mul]
      refine sum_congr rfl fun n _ => ?_
      by_cases h : m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
      . rw [if_pos h, if_pos h, h.1, mul_zpow, <- zpow_mul, val_mul]; ring
      . rw [if_neg h, if_neg h, zero_mul]
    rw [sum_congr rfl h1, sum_comm, z37, z44 0 (w₀ * a ^ d) t 0 k B (le_refl B)]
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
lemma z102 (a : Kˣ) (p : PS K) (k : ℤ) :
    z2 a 0 (z3 p) k = if 0 ≤ k then PowerSeries.coeff k.toNat p else 0 := by
  classical
  rw [z1 a 0 (z3 p) k {0}, sum_singleton, zpow_zero, val_one, mul_one,
    zero_mul, sub_zero, embedPS_coeff]
  . simp
  . intro m hm; rw [mem_singleton]; by_contra hne
    exact hm (by rw [embedPS_coeff, if_neg (fun h => hne h.1)])
lemma z94 (r : ℤ) :
    (∀ k : ℤ, z2 (1 : (LP ℤ)ˣ) 0 (z54 r) k = 0) /\
    (∀ k : ℤ, z2 z9 0 (z54 r) k = 0) := by
  let b : (LP ℤ)ˣ := z9
  let Jb : PS (LP ℤ) := z4 b⁻¹ 0 (z6 1)
  have hJ1_at1 : ∀ j : ℤ, z2 (1 : (LP ℤ)ˣ) 0 (z6 1) j = 0 := by
    intro j
    by_cases hj : 0 ≤ j
    . lift j to ℕ using hj; rw [<- evalZPS_coeff, z101, map_zero]
    . classical rw [z1 1 0 (z6 1) j ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (z13 1 hm) hj
  have hJb_atb : ∀ j : ℤ, z2 b 0 (z6 b⁻¹) j = 0 := by
    intro j
    by_cases hj : 0 ≤ j
    . lift j to ℕ using hj
      rw [<- evalZPS_coeff, <- z99 b⁻¹, z91, inv_mul_cancel, z101, map_zero]
    . classical rw [z1 b 0 (z6 b⁻¹) j ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (z13 b⁻¹ hm) hj
  constructor
  . intro k
    dsimp only [z54]
    rw [z58, z58, z92, z50, z50,
      z50]
    have h3 : ∑ j ∈ Icc ((z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1).minSlope 0)
        (k - (z14 (-1) (b ^ 2) (r - 2)).minSlope 0),
        z2 1 0 (z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1) j *
          z2 1 0 (z14 (-1) (b ^ 2) (r - 2)) (k - j) = 0 :=
      sum_eq_zero fun j _ => by rw [z24, sub_zero, hJ1_at1 j, mul_zero, zero_mul]
    rw [h3, add_zero]
    have h1eq : ∀ j : ℤ,
        z2 1 0 (z0 (r - 2) 0 1 * z3 Jb) j =
          z2 1 0 (z0 (-1) 0 1 * z6 b⁻¹) j := by
      intro j
      simp only [z24, sub_zero, one_zpow, val_one, one_mul, z102]
      by_cases hj : 0 ≤ j
      . lift j to ℕ using hj
        rw [if_pos (natCast_nonneg j), Int.toNat_natCast, <- evalZPS_coeff, <- z99 b⁻¹,
          z91, mul_one]
      . rw [if_neg hj]; symm; classical rw [z1 1 0 (z6 b⁻¹) j ∅]
        . simp
        . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (z13 b⁻¹ hm) hj
    have hth_eq : ∀ j : ℤ, z2 (1 : (LP ℤ)ˣ) 0 (z14 2 b⁻¹ (r - 2)) j =
        z2 1 0 (z14 (-1) b⁻¹ (r - 2)) j := fun j => by
      simp only [z64, one_zpow, mul_one]
    let Lo := min ((z0 (r - 2) 0 1 * z3 Jb).minSlope 0) ((z0 (-1) 0 1 * z6 b⁻¹).minSlope 0)
    let Hi := max (k - (z14 2 b⁻¹ (r - 2)).minSlope 0) (k - (z14 (-1) b⁻¹ (r - 2)).minSlope 0)
    have hS1 : ∑ j ∈ Icc ((z0 (r - 2) 0 1 * z3 Jb).minSlope 0) (k - (z14 2 b⁻¹ (r - 2)).minSlope 0),
        z2 1 0 (z0 (r - 2) 0 1 * z3 Jb) j * z2 1 0 (z14 2 b⁻¹ (r - 2)) (k - j) =
        ∑ j ∈ Icc Lo Hi,
        z2 1 0 (z0 (r - 2) 0 1 * z3 Jb) j * z2 1 0 (z14 2 b⁻¹ (r - 2)) (k - j) := by
      refine sum_subset (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)) fun j _ hnot => ?_
      rw [mem_Icc] at hnot
      by_cases hlt : j < (z0 (r - 2) 0 1 * z3 Jb).minSlope 0
      . have : z2 (1 : (LP ℤ)ˣ) 0 (z0 (r - 2) 0 1 * z3 Jb) j = 0 := by
          classical rw [z1 1 0 _ j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm
            have := (z0 (r - 2) 0 1 * z3 Jb).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
        rw [this, zero_mul]
      . have hgt : k - j < (z14 2 b⁻¹ (r - 2)).minSlope 0 := by omega
        have : z2 (1 : (LP ℤ)ˣ) 0 (z14 2 b⁻¹ (r - 2)) (k - j) = 0 := by
          classical rw [z1 1 0 _ (k - j) ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm
            have := (z14 2 b⁻¹ (r - 2)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
        rw [this, mul_zero]
    have hS2 : ∑ j ∈ Icc ((z0 (-1) 0 1 * z6 b⁻¹).minSlope 0) (k - (z14 (-1) b⁻¹ (r - 2)).minSlope 0),
        z2 1 0 (z0 (-1) 0 1 * z6 b⁻¹) j * z2 1 0 (z14 (-1) b⁻¹ (r - 2)) (k - j) =
        ∑ j ∈ Icc Lo Hi,
        z2 1 0 (z0 (r - 2) 0 1 * z3 Jb) j * z2 1 0 (z14 2 b⁻¹ (r - 2)) (k - j) := by
      rw [sum_subset (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _))]
      . refine sum_congr rfl fun j _ => by rw [h1eq j, hth_eq (k - j)]
      . intro j _ hnot; rw [mem_Icc] at hnot
        by_cases hlt : j < (z0 (-1) 0 1 * z6 b⁻¹).minSlope 0
        . have : z2 (1 : (LP ℤ)ˣ) 0 (z0 (-1) 0 1 * z6 b⁻¹) j = 0 := by
            classical rw [z1 1 0 _ j ∅]
            . simp
            . intro m hm; simp only [zero_mul, sub_zero] at hm
              have := (z0 (-1) 0 1 * z6 b⁻¹).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
          rw [this, zero_mul]
        . have hgt : k - j < (z14 (-1) b⁻¹ (r - 2)).minSlope 0 := by omega
          have : z2 (1 : (LP ℤ)ˣ) 0 (z14 (-1) b⁻¹ (r - 2)) (k - j) = 0 := by
            classical rw [z1 1 0 _ (k - j) ∅]
            . simp
            . intro m hm; simp only [zero_mul, sub_zero] at hm
              have := (z14 (-1) b⁻¹ (r - 2)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
          rw [this, mul_zero]
    rw [hS1, hS2, add_neg_cancel]
  . intro k
    dsimp only [z54]
    rw [z58, z58, z92, z50, z50,
      z50]
    have h2 : ∑ j ∈ Icc ((z0 (-1) 0 1 * z6 b⁻¹).minSlope 0)
        (k - (z14 (-1) b⁻¹ (r - 2)).minSlope 0),
        z2 b 0 (z0 (-1) 0 1 * z6 b⁻¹) j *
          z2 b 0 (z14 (-1) b⁻¹ (r - 2)) (k - j) = 0 :=
      sum_eq_zero fun j _ => by rw [z24, sub_zero, hJb_atb j, mul_zero, zero_mul]
    rw [h2, neg_zero, add_zero]
    have h13 : ∀ j : ℤ,
        z2 b 0 (z0 (r - 2) 0 1 * z3 Jb) j =
          -(z2 b 0 (z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1) j) := by
      intro j
      simp only [z24, sub_zero, one_mul, z102]
      by_cases hj : 0 ≤ j
      . lift j to ℕ using hj
        rw [if_pos (natCast_nonneg j), Int.toNat_natCast, <- evalZPS_coeff]
        have hinv := congrArg (PowerSeries.coeff j) (z156 b)
        rw [map_neg, coeff_C_mul] at hinv
        change ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * PowerSeries.coeff j (z4 b⁻¹ 0 (z6 1)) = _
        rw [hinv, zpow_neg, zpow_one]; ring
      . rw [if_neg hj, mul_zero]; symm; rw [neg_eq_zero]
        have : z2 b 0 (z6 (1 : (LP ℤ)ˣ)) j = 0 := by
          classical rw [z1 b 0 (z6 1) j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (z13 1 hm) hj
        rw [this, mul_zero]
    have hth_eq : ∀ j : ℤ, z2 b 0 (z14 2 b⁻¹ (r - 2)) j =
        z2 b 0 (z14 (-1) (b ^ 2) (r - 2)) j := fun j => by
      rw [z64, z64]
      have hw : b⁻¹ * b ^ (2 : ℤ) = b ^ 2 * b ^ (-1 : ℤ) := by
        rw [zpow_neg, zpow_one]; group
      rw [hw]
    let Lo := min ((z0 (r - 2) 0 1 * z3 Jb).minSlope 0)
      ((z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1).minSlope 0)
    let Hi := max (k - (z14 2 b⁻¹ (r - 2)).minSlope 0) (k - (z14 (-1) (b ^ 2) (r - 2)).minSlope 0)
    have hS1 : ∑ j ∈ Icc ((z0 (r - 2) 0 1 * z3 Jb).minSlope 0) (k - (z14 2 b⁻¹ (r - 2)).minSlope 0),
        z2 b 0 (z0 (r - 2) 0 1 * z3 Jb) j * z2 b 0 (z14 2 b⁻¹ (r - 2)) (k - j) =
        ∑ j ∈ Icc Lo Hi,
        -(z2 b 0 (z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1) j *
          z2 b 0 (z14 (-1) (b ^ 2) (r - 2)) (k - j)) := by
      rw [sum_subset (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))]
      . refine sum_congr rfl fun j _ => by rw [h13 j, hth_eq (k - j)]; ring
      . intro j _ hnot; rw [mem_Icc] at hnot
        by_cases hlt : j < (z0 (r - 2) 0 1 * z3 Jb).minSlope 0
        . have : z2 b 0 (z0 (r - 2) 0 1 * z3 Jb) j = 0 := by
            classical rw [z1 b 0 _ j ∅]
            . simp
            . intro m hm; simp only [zero_mul, sub_zero] at hm
              have := (z0 (r - 2) 0 1 * z3 Jb).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
          rw [this, zero_mul]
        . have hgt : k - j < (z14 2 b⁻¹ (r - 2)).minSlope 0 := by omega
          have : z2 b 0 (z14 2 b⁻¹ (r - 2)) (k - j) = 0 := by
            classical rw [z1 b 0 _ (k - j) ∅]
            . simp
            . intro m hm; simp only [zero_mul, sub_zero] at hm
              have := (z14 2 b⁻¹ (r - 2)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
          rw [this, mul_zero]
    have hS3 : ∑ j ∈ Icc ((z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1).minSlope 0)
          (k - (z14 (-1) (b ^ 2) (r - 2)).minSlope 0),
        z2 b 0 (z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1) j *
          z2 b 0 (z14 (-1) (b ^ 2) (r - 2)) (k - j) =
        ∑ j ∈ Icc Lo Hi,
        z2 b 0 (z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1) j *
          z2 b 0 (z14 (-1) (b ^ 2) (r - 2)) (k - j) := by
      refine sum_subset (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)) fun j _ hnot => ?_
      rw [mem_Icc] at hnot
      by_cases hlt : j < (z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1).minSlope 0
      . have : z2 b 0 (z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1) j = 0 := by
          classical rw [z1 b 0 _ j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm
            have := (z0 (-1) 0 ((b ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) * z6 1).minSlope_le 0 hm
            simp only [zero_mul, add_zero] at this; omega
        rw [this, zero_mul]
      . have hgt : k - j < (z14 (-1) (b ^ 2) (r - 2)).minSlope 0 := by omega
        have : z2 b 0 (z14 (-1) (b ^ 2) (r - 2)) (k - j) = 0 := by
          classical rw [z1 b 0 _ (k - j) ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm
            have := (z14 (-1) (b ^ 2) (r - 2)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
        rw [this, mul_zero]
    rw [hS1, hS3, sum_neg_distrib, neg_add_cancel]
theorem z209 : z54 0 = 0 /\ z54 1 = 0 /\ z54 2 = 0 := by
  let b : (LP ℤ)ˣ := z9
  have hvan_all : ∀ a : (LP ℤ)ˣ,
      (∀ k, z2 a 0 (z54 0) k = 0) ->
      (∀ k, z2 a 0 (z54 1) k = 0) ->
      (∀ k, z2 a 0 (z54 2) k = 0) ->
      ∀ j k : ℤ, z2 a j (z54 0) k = 0 /\ z2 a j (z54 1) k = 0 /\ z2 a j (z54 2) k = 0 := by
    intro a h0 h1 h2 j
    have hstep_pos : ∀ s : ℤ,
        (∀ k, z2 a s (z54 0) k = 0) ->
        (∀ k, z2 a s (z54 1) k = 0) ->
        (∀ k, z2 a s (z54 2) k = 0) ->
        (∀ k, z2 a (s + 1) (z54 0) k = 0) /\
        (∀ k, z2 a (s + 1) (z54 1) k = 0) /\
        (∀ k, z2 a (s + 1) (z54 2) k = 0) := by
      intro s hs0 hs1 hs2
      have hsh0 : z5 (s + 1) (z54 0) = z0 (-2) (-2 + s * -2) 1 * z5 s (z54 2) := by
        rw [<- z86, z175, z23, z25]
      have hsh1 : z5 (s + 1) (z54 1) = -(z0 (-1) (-1 + s * -1) (b : LP ℤ) * z5 s (z54 0)) := by
        rw [<- z86, z208, z115, z23, z25]
      have hsh2 : z5 (s + 1) (z54 2) = -(z0 (-1) (-1 + s * -1) (b : LP ℤ) * z5 s (z54 1)) := by
        rw [<- z86, z174, z115, z23, z25]
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
      . rw [<- zero_add (s + 1), <- z36, hsh0, z24, z36, zero_add, hs2, mul_zero]
      . rw [<- zero_add (s + 1), <- z36, hsh1, z92, z24, z36, zero_add, hs0, mul_zero, neg_zero]
      . rw [<- zero_add (s + 1), <- z36, hsh2, z92, z24, z36, zero_add, hs1, mul_zero, neg_zero]
    have hstep_neg : ∀ s : ℤ,
        (∀ k, z2 a s (z54 0) k = 0) ->
        (∀ k, z2 a s (z54 1) k = 0) ->
        (∀ k, z2 a s (z54 2) k = 0) ->
        (∀ k, z2 a (s - 1) (z54 0) k = 0) /\
        (∀ k, z2 a (s - 1) (z54 1) k = 0) /\
        (∀ k, z2 a (s - 1) (z54 2) k = 0) := by
      intro s hs0 hs1 hs2
      have hsh0 : z5 (s - 1) (z54 0) = -(z0 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z5 s (z54 1)) := by
        have h := congrArg (z5 (s - 1)) z208
        rw [z86, show (s - 1) + 1 = s by ring, z115, z23, z25] at h
        calc z5 (s - 1) (z54 0)
            = z0 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) *
              (z0 (-1) (-1 + (s - 1) * -1) (b : LP ℤ) * z5 (s - 1) (z54 0)) := by
                rw [<- mul_assoc, z7, Units.inv_mul]
                have : (1 : ℤ) + (s - 1) * 1 + (-1 + (s - 1) * -1) = 0 := by ring
                rw [add_neg_cancel, this]; exact (one_mul _).symm
          _ = z0 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * (-z5 s (z54 1)) := by
                rw [h, neg_neg]
          _ = _ := by ring
      have hsh1 : z5 (s - 1) (z54 1) = -(z0 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z5 s (z54 2)) := by
        have h := congrArg (z5 (s - 1)) z174
        rw [z86, show (s - 1) + 1 = s by ring, z115, z23, z25] at h
        calc z5 (s - 1) (z54 1)
            = z0 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) *
              (z0 (-1) (-1 + (s - 1) * -1) (b : LP ℤ) * z5 (s - 1) (z54 1)) := by
                rw [<- mul_assoc, z7, Units.inv_mul]
                have : (1 : ℤ) + (s - 1) * 1 + (-1 + (s - 1) * -1) = 0 := by ring
                rw [add_neg_cancel, this]; exact (one_mul _).symm
          _ = z0 1 (1 + (s - 1) * 1) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * (-z5 s (z54 2)) := by
                rw [h, neg_neg]
          _ = _ := by ring
      have hsh2 : z5 (s - 1) (z54 2) = z0 2 (2 + (s - 1) * 2) 1 * z5 s (z54 0) := by
        have h := congrArg (z5 (s - 1)) z175
        rw [z86, show (s - 1) + 1 = s by ring, z23, z25] at h
        calc z5 (s - 1) (z54 2)
            = z0 2 (2 + (s - 1) * 2) 1 * (z0 (-2) (-2 + (s - 1) * -2) 1 * z5 (s - 1) (z54 2)) := by
                rw [<- mul_assoc, z7, mul_one]
                have : (2 : ℤ) + (s - 1) * 2 + (-2 + (s - 1) * -2) = 0 := by ring
                rw [add_neg_cancel, this]; exact (one_mul _).symm
          _ = z0 2 (2 + (s - 1) * 2) 1 * z5 s (z54 0) := by rw [<- h]
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
      . rw [<- zero_add (s - 1), <- z36, hsh0, z92, z24, z36, zero_add, hs1, mul_zero, neg_zero]
      . rw [<- zero_add (s - 1), <- z36, hsh1, z92, z24, z36, zero_add, hs2, mul_zero, neg_zero]
      . rw [<- zero_add (s - 1), <- z36, hsh2, z24, z36, zero_add, hs0, mul_zero]
    have hmain : (∀ k, z2 a j (z54 0) k = 0) /\ (∀ k, z2 a j (z54 1) k = 0) /\ (∀ k, z2 a j (z54 2) k = 0) := by
      refine Int.induction_on j ⟨h0, h1, h2⟩ ?_ ?_
      . intro n ⟨ih0, ih1, ih2⟩; exact hstep_pos (n : ℤ) ih0 ih1 ih2
      . intro n ⟨ih0, ih1, ih2⟩; exact hstep_neg (-(n : ℤ)) ih0 ih1 ih2
    intro k; exact ⟨hmain.1 k, hmain.2.1 k, hmain.2.2 k⟩
  have hvan1 : ∀ j k : ℤ, z2 (1 : (LP ℤ)ˣ)⁻¹ j (z54 0) k = 0 := fun j k => by
    rw [inv_one]
    exact (hvan_all 1 (z94 0).1 (z94 1).1 (z94 2).1 j k).1
  have hvanb : ∀ j k : ℤ, z2 b j (z54 0) k = 0 := fun j k =>
    (hvan_all b (z94 0).2 (z94 1).2 (z94 2).2 j k).1
  let E0 := z253 (1 : (LP ℤ)ˣ) (z54 0) hvan1
  have hE0 : z6 1 * E0 = z54 0 := z188 1 (z54 0) hvan1
  have hE0_vanb : ∀ j k : ℤ, z2 (b⁻¹)⁻¹ j E0 k = 0 := by
    rw [inv_inv]; intro j
    have hsh := congrArg (z5 j) hE0
    rw [z23] at hsh
    let Mj : TS (LP ℤ) :=
      z0 j (j * (j - 1) / 2) (if Even j then (1 : LP ℤ) else -1)
    have hprod : z6 1 * z5 j E0 = Mj * z5 j (z54 0) := by
      have hJsh := z150 (1 : (LP ℤ)ˣ) j
      simp only [one_zpow, val_one, mul_one] at hJsh
      calc z6 1 * z5 j E0 = (Mj * z5 j (z6 1)) * z5 j E0 := by rw [hJsh]
        _ = Mj * (z5 j (z6 1) * z5 j E0) := by ring
        _ = Mj * z5 j (z54 0) := by rw [hsh]
    have hRHS0 : ∀ k : ℤ, z2 b 0 (z6 1 * z5 j E0) k = 0 := by
      intro k; rw [hprod, z24, z36, zero_add, hvanb j, mul_zero]
    have hJb0 : z2 b 0 (z6 (1 : (LP ℤ)ˣ)) 0 = 1 - (b : LP ℤ) := by
      rw [z1 b 0 (z6 1) 0 {0, 1}, sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      . simp only [zero_mul, sub_zero, zpow_zero, zpow_one, val_one]
        have hj0 : (z6 (1 : (LP ℤ)ˣ)).coeff 0 0 = 1 := z125
        have hj1 : (z6 (1 : (LP ℤ)ˣ)).coeff 1 0 = -1 := by
          rw [<- z39, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero, sub_self,
            z105]
          have h10 : (z62 (1 : (LP ℤ)ˣ)).coeff 1 0 = 0 := by
            by_contra hne; have := (z74 1 hne).2 rfl; omega
          rw [h10]; simp
        rw [hj0, hj1]; ring
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        rw [<- z39, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hm
        by_cases h0 : m = 0
        . simp [h0]
        . by_cases h1 : m = 1
          . simp [h1]
          . exfalso; apply hm
            have ha0 : (z62 (1 : (LP ℤ)ˣ)).coeff m 0 = 0 := by
              by_contra hne; exact h0 ((z74 1 hne).2 rfl)
            have ha1 : (z62 (1 : (LP ℤ)ˣ)).coeff (m - 1) 0 = 0 := by
              by_contra hne; have := (z74 1 hne).2 rfl; omega
            rw [ha0, ha1, mul_zero, sub_zero]
    have h0_below : ∀ k : ℤ, k < (z5 j E0).minSlope 0 -> z2 b 0 (z5 j E0) k = 0 := by
      intro k hk; classical rw [z1 b 0 _ k ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm
        have := (z5 j E0).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
    have hind : ∀ d : ℕ, z2 b 0 (z5 j E0) ((z5 j E0).minSlope 0 + (d : ℤ)) = 0 := by
      intro d; induction d using Nat.strongRecOn with
      | ind d ih =>
        have hz := hRHS0 ((z5 j E0).minSlope 0 + (d : ℤ))
        rw [z50] at hz
        have hJmin : (z6 (1 : (LP ℤ)ˣ)).minSlope 0 = 0 := by
          apply le_antisymm
          . have := (z6 (1 : (LP ℤ)ˣ)).minSlope_le 0 (m := 0) (n := 0) (by rw [z125]; exact one_ne_zero)
            simpa using this
          . exact z71 1
        rw [hJmin] at hz
        have hsub : (z5 j E0).minSlope 0 + (d : ℤ) - (z5 j E0).minSlope 0 = (d : ℤ) := by ring
        rw [hsub] at hz
        have h0mem : (0 : ℤ) ∈ Icc (0 : ℤ) (d : ℤ) := mem_Icc.2 ⟨le_refl 0, natCast_nonneg d⟩
        rw [sum_eq_single (0 : ℤ)] at hz
        . rw [hJb0, sub_zero] at hz
          rcases mul_eq_zero.1 hz with hb0 | he0
          . exact absurd hb0 z199
          . exact he0
        . intro t ht ht0
          have ht' := mem_Icc.1 ht
          have htpos : 0 < t := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
          lift t to ℕ using ht'.1
          have hlt : d - t < d := by omega
          have heq : (z5 j E0).minSlope 0 + (d : ℤ) - (t : ℤ) = (z5 j E0).minSlope 0 + ((d - t : ℕ) : ℤ) := by omega
          rw [heq, ih (d - t) hlt, mul_zero]
        . intro hnot; exact absurd h0mem hnot
    intro k
    rw [<- zero_add j, <- z36]
    by_cases hk : (z5 j E0).minSlope 0 ≤ k
    . obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = (z5 j E0).minSlope 0 + (d : ℤ) := ⟨(k - (z5 j E0).minSlope 0).toNat, by omega⟩
      exact hind d
    . exact h0_below k (not_le.1 hk)
  let K0 := z253 b⁻¹ E0 hE0_vanb
  have hK0 : z6 1 * z6 b⁻¹ * K0 = z54 0 := by
    rw [mul_assoc, z188, hE0]
  have hD0_sh3 : z5 3 (z54 0) = z0 (-4) (-9) ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) * z54 0 := by
    have h1 : z5 2 (z54 0) = -(z0 (-3) (-5) (b : LP ℤ) * z54 1) := by
      have h := congrArg (z5 1) z175
      rw [z86, z23, z25, z174] at h
      rw [show (1 : ℤ) + 1 = 2 by norm_num] at h
      rw [h, mul_neg, <- mul_assoc, z7, one_mul]
      congr 2; · norm_num; · rfl
    have h2 := congrArg (z5 1) h1
    rw [z86, z115, z23, z25, z208] at h2
    rw [show (1 : ℤ) + 2 = 3 by norm_num] at h2
    rw [h2, mul_neg, neg_neg, <- mul_assoc, z7]
    have hb : (z9 : LP ℤ) * (b : LP ℤ) =
        ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) := by rw [sq, val_mul]
    rw [hb]
    congr 1
  have hJJ_sh3 : z5 3 (z6 (1 : (LP ℤ)ˣ) * z6 b⁻¹) =
      z0 (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) * (z6 1 * z6 b⁻¹) := by
    have h1 := z150 (1 : (LP ℤ)ˣ) 3
    have h2 := z150 b⁻¹ 3
    have h3even : ¬ Even (3 : ℤ) := by rintro ⟨t, ht⟩; omega
    simp only [h3even, ↓reduceIte, one_zpow, val_one, mul_one] at h1
    simp only [h3even, ↓reduceIte, neg_one_mul] at h2
    have hprod := congrArg₂ (· * ·) h1 h2
    have hm : z0 3 (3 * (3 - 1) / 2) (-1 : LP ℤ) *
        z0 3 (3 * (3 - 1) / 2) (-((b⁻¹ ^ (3 : ℤ) : (LP ℤ)ˣ) : LP ℤ)) =
        z0 6 6 (((b ^ 3)⁻¹ : (LP ℤ)ˣ) : LP ℤ) := by
      rw [z7, neg_mul_neg, one_mul, inv_zpow]; rfl
    have hJ3 : z0 6 6 (((b ^ 3)⁻¹ : (LP ℤ)ˣ) : LP ℤ) *
        z5 3 (z6 1 * z6 b⁻¹) = z6 1 * z6 b⁻¹ := by
      rw [z23, <- hm]
      calc (z0 3 (3 * (3 - 1) / 2) (-1) * z0 3 (3 * (3 - 1) / 2) (-((b⁻¹ ^ (3 : ℤ) : (LP ℤ)ˣ) : LP ℤ))) *
            (z5 3 (z6 1) * z5 3 (z6 b⁻¹))
          = (z0 3 (3 * (3 - 1) / 2) (-1) * z5 3 (z6 1)) *
            (z0 3 (3 * (3 - 1) / 2) (-((b⁻¹ ^ (3 : ℤ) : (LP ℤ)ˣ) : LP ℤ)) * z5 3 (z6 b⁻¹)) := by ring
        _ = z6 1 * z6 b⁻¹ := hprod
    calc z5 3 (z6 1 * z6 b⁻¹)
        = z0 (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
          (z0 6 6 (((b ^ 3)⁻¹ : (LP ℤ)ˣ) : LP ℤ) * z5 3 (z6 1 * z6 b⁻¹)) := by
            rw [<- mul_assoc, z7, Units.mul_inv, show (-6 : ℤ) + 6 = 0 by norm_num,
              z57, one_mul]
      _ = _ := by rw [hJ3]
  have hK0_sh3 : z5 3 K0 = z0 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * K0 := by
    have h0 : z6 1 * (z6 b⁻¹ * (z5 3 K0 - z0 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * K0)) = 0 := by
      have hmul := congrArg (z5 3) hK0
      rw [z23, hJJ_sh3, hD0_sh3, <- hK0] at hmul
      have hcancel : z0 (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
          (z6 1 * z6 b⁻¹ * (z5 3 K0 - z0 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * K0)) = 0 := by
        have hm : z0 (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
            z0 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) =
            z0 (-4) (-9) ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) := by
          rw [z7]
          have hb : ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) * ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) =
              ((b ^ 2 : (LP ℤ)ˣ) : LP ℤ) := by
            have : b ^ 3 * b⁻¹ = b ^ 2 := by rw [pow_succ, mul_assoc, mul_inv_cancel, mul_one]
            exact congrArg Units.val this
          rw [hb]; congr 1
        calc z0 (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
              (z6 1 * z6 b⁻¹ * (z5 3 K0 - z0 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * K0))
            = z0 (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) * (z6 1 * z6 b⁻¹) * z5 3 K0 -
              (z0 (-6) (-6) ((b ^ 3 : (LP ℤ)ˣ) : LP ℤ) *
                z0 2 (-3) ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ)) * (z6 1 * z6 b⁻¹ * K0) := by ring
          _ = 0 := by rw [hm, hmul, sub_self]
      have hinv := congrArg (z0 6 6 (((b ^ 3)⁻¹ : (LP ℤ)ˣ) : LP ℤ) * ·) hcancel
      rw [mul_zero, <- mul_assoc, z7, Units.inv_mul] at hinv
      have h1 : z0 (6 + -6) (6 + -6) (1 : LP ℤ) = 1 := by
        rw [show (6 : ℤ) + -6 = 0 by norm_num]; exact z57
      rw [h1, one_mul, mul_assoc] at hinv
      exact hinv
    exact sub_eq_zero.1 (z201 b⁻¹ (z201 1 h0))
  have hK0_zero : K0 = 0 :=
    z236 (r := 3) (d := 2) (s := -3) (c := ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ))
      (by norm_num) (by norm_num) hK0_sh3
  have hD0_zero : z54 0 = 0 := by rw [<- hK0, hK0_zero, mul_zero]
  have hsz : z5 1 (0 : TS (LP ℤ)) = 0 := by apply z21; intro m n; simp [z5]
  have hD2_zero : z54 2 = 0 := by
    have h := z175
    rw [hD0_zero, hsz] at h
    have h1 := congrArg (z0 2 2 (1 : LP ℤ) * ·) h.symm
    rw [mul_zero, <- mul_assoc, z7, mul_one] at h1
    have : z0 (2 + -2) (2 + -2) (1 : LP ℤ) = 1 := by
      rw [show (2 : ℤ) + -2 = 0 by norm_num]; exact z57
    rwa [this, one_mul] at h1
  have hD1_zero : z54 1 = 0 := by
    have h := z174
    rw [hD2_zero, hsz] at h
    have h1 := congrArg (fun x => z0 1 1 ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * (-x)) h.symm
    rw [neg_zero, mul_zero, neg_neg, <- mul_assoc, z7] at h1
    have hinv_b : ((b⁻¹ : (LP ℤ)ˣ) : LP ℤ) * (z9 : LP ℤ) = 1 :=
      Units.inv_mul b
    rw [hinv_b, show (1 : ℤ) + -1 = 0 by norm_num, z57, one_mul] at h1
    exact h1
  exact ⟨hD0_zero, hD1_zero, hD2_zero⟩
private lemma z130 (a : Kˣ) (f₁ f₂ g₁ g₂ : TS K) (r : K)
    (hf : ∀ j, z2 a 0 f₁ j = r * z2 a 0 f₂ j)
    (hg : ∀ j, z2 a 0 g₁ j = z2 a 0 g₂ j) (k : ℤ) :
    z2 a 0 (f₁ * g₁) k = r * z2 a 0 (f₂ * g₂) k := by
  rw [z50, z50, mul_sum]
  let Lo := min (f₁.minSlope 0) (f₂.minSlope 0)
  let Hi := max (k - g₁.minSlope 0) (k - g₂.minSlope 0)
  have hzero : ∀ (h : TS K) (j : ℤ), j < h.minSlope 0 -> z2 a 0 h j = 0 := fun h j hlt => by
    classical rw [z1 a 0 h j ∅]
    . simp
    . intro m hm; simp only [zero_mul, sub_zero] at hm
      have := h.minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
  have h1 : ∑ j ∈ Icc (f₁.minSlope 0) (k - g₁.minSlope 0), z2 a 0 f₁ j * z2 a 0 g₁ (k - j) =
      ∑ j ∈ Icc Lo Hi, z2 a 0 f₁ j * z2 a 0 g₁ (k - j) := by
    refine sum_subset (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)) fun j _ hnot => ?_
    rw [mem_Icc] at hnot
    by_cases hlt : j < f₁.minSlope 0
    . rw [hzero f₁ j hlt, zero_mul]
    . rw [hzero g₁ (k - j) (by omega), mul_zero]
  have h2 : ∑ j ∈ Icc (f₂.minSlope 0) (k - g₂.minSlope 0), r * (z2 a 0 f₂ j * z2 a 0 g₂ (k - j)) =
      ∑ j ∈ Icc Lo Hi, r * (z2 a 0 f₂ j * z2 a 0 g₂ (k - j)) := by
    refine sum_subset (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)) fun j _ hnot => ?_
    rw [mem_Icc] at hnot
    by_cases hlt : j < f₂.minSlope 0
    . rw [hzero f₂ j hlt, zero_mul, mul_zero]
    . rw [hzero g₂ (k - j) (by omega), mul_zero, mul_zero]
  rw [h1, h2]
  exact sum_congr rfl fun j _ => by rw [hf j, hg (k - j)]; ring
theorem z207 (a₁ a₂ a₃ : Kˣ) (r : ℤ) (hr : r = 0 \/ r = 1 \/ r = 2) :
    let w₀ : Kˣ := (a₁ * a₂ * a₃)⁻¹
    let J12 : TS K := z3 (z4 (a₁ * a₂⁻¹) 0 (z6 1))
    let J23 : TS K := z3 (z4 (a₂ * a₃⁻¹) 0 (z6 1))
    let J31 : TS K := z3 (z4 (a₃ * a₁⁻¹) 0 (z6 1))
    C (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * J23 * z37 (w₀ * a₁ ^ 3) (r - 2) +
    C (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * J31 * z37 (w₀ * a₂ ^ 3) (r - 2) +
    C (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * J12 * z37 (w₀ * a₃ ^ 3) (r - 2) = 0 := by
  intro w₀ J12 J23 J31
  have hDr0 : z54 r = 0 := by
    rcases hr with rfl | rfl | rfl
    . exact z209.1
    . exact z209.2.1
    . exact z209.2.2
  let bK : Kˣ := a₃ * a₂⁻¹
  let zK : Kˣ := a₁ * a₂⁻¹
  let φ := z90 bK
  have hmap : z15 φ (z54 r) = 0 := by rw [hDr0]; exact map_zero (z110 φ)
  have hth_map : ∀ (d : ℤ) (u : (LP ℤ)ˣ) (t : ℤ),
      z15 φ (z14 d u t) = z14 d (Units.map φ.toMonoidHom u) t := by
    intro d u t; apply z21; intro m k
    simp only [z34, z14, map_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : m = d * n /\ k = n * (3 * n + 1) / 2 + t * n
    . rw [if_pos h, if_pos h, map_mul]
      congr 1
      . split_ifs <;> simp
      . exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) u n)
    . rw [if_neg h, if_neg h, map_zero]
  have heval0 : ∀ k : ℤ, z2 zK 0 (z15 φ (z54 r)) k = 0 := by
    intro k; rw [hmap]; classical rw [z1 zK 0 0 k ∅]
    . simp
    . intro m hm; exact absurd rfl hm
  have hcoeff_m0 : ∀ (p : PS K) (u : Kˣ) (t : ℤ) (m k : ℤ),
      (z3 p * z37 u t).coeff m k =
        if m = 0 then z2 zK 0 (z3 p * z37 u t) k else 0 := by
    intro p u t m k
    have hsupp : ∀ a b, (z3 p * z37 u t).coeff a b ≠ 0 -> a = 0 := by
      classical intro a b hne
      change (mul (z3 p) (z37 u t)).coeff a b ≠ 0 at hne
      have hex : ∃ q ∈ (z17 (z3 p) (z37 u t) a b).toFinset,
          (z3 p).coeff q.1 q.2 * (z37 u t).coeff (a - q.1) (b - q.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨q, hq, _⟩
      have ⟨h1, h2⟩ := (mtf _).1 hq
      have hq1 : q.1 = 0 := by by_contra h'; exact h1 (by rw [embedPS_coeff, if_neg (fun h => h' h.1)])
      have hq2 : a - q.1 = 0 := by
        by_contra h'; apply h2; unfold z37 z14; dsimp only
        refine sum_eq_zero fun n _ => by rw [if_neg (fun h => h' (by simpa using h.1))]
      omega
    by_cases hm : m = 0
    . subst hm; rw [if_pos rfl]; symm; classical
      rw [z1 zK 0 (z3 p * z37 u t) k {0}, sum_singleton, zpow_zero,
        val_one, mul_one, zero_mul, sub_zero]
      intro a ha; rw [mem_singleton]; exact hsupp a _ ha
    . rw [if_neg hm]; by_contra hne; exact hm (hsupp m k hne)
  have hscale_ev : ∀ k : ℤ,
      z2 zK 0 (C (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * J23 * z37 (w₀ * a₁ ^ 3) (r - 2) +
        C (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * J31 * z37 (w₀ * a₂ ^ 3) (r - 2) +
        C (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * J12 * z37 (w₀ * a₃ ^ 3) (r - 2)) k =
      ((a₂ ^ (r - 3) : Kˣ) : K) * z2 zK 0 (z15 φ (z54 r)) k := by
    intro k
    have hmap_exp : z15 φ (z54 r) =
        z0 (r - 2) 0 1 * J23 * z14 2 bK⁻¹ (r - 2) +
        -(z0 (-1) 0 1 * z6 bK⁻¹ * z14 (-1) bK⁻¹ (r - 2)) +
        z0 (-1) 0 ((bK ^ (r - 2) : Kˣ) : K) * z6 1 * z14 (-1) (bK ^ 2) (r - 2) := by
      dsimp only [z54]
      change z110 φ _ = _
      simp only [map_add, map_neg, map_mul]
      change z15 φ (z0 (r - 2) 0 1) * z15 φ (z3 _) * z15 φ (z14 2 z9⁻¹ (r - 2)) +
        -(z15 φ (z0 (-1) 0 1) * z15 φ (z6 z9⁻¹) * z15 φ (z14 (-1) z9⁻¹ (r - 2))) +
        z15 φ (z0 (-1) 0 _) * z15 φ (z6 1) * z15 φ (z14 (-1) (z9 ^ 2) (r - 2)) = _
      rw [z93, z93, z93, z165,
        z292, z159, z159, hth_map, hth_map, hth_map]
      simp only [map_one, map_inv, map_pow]
      have hlt : Units.map φ.toMonoidHom z9 = bK := z204 bK
      rw [hlt]
      have hJb_eq : bK⁻¹ = a₂ * a₃⁻¹ := by dsimp [bK]; rw [mul_inv, inv_inv]; exact mul_comm _ _
      have hbpow : φ ((z9 ^ (r - 2) : (LP ℤ)ˣ) : LP ℤ) = ((bK ^ (r - 2) : Kˣ) : K) := by
        have := congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) z9 (r - 2))
        rw [hlt] at this; exact this
      rw [hJb_eq, hbpow]
    rw [hmap_exp, z58, z58, z58, z58, z92,
      mul_add, mul_add, mul_neg]
    have ht1 : z2 zK 0 (C (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * J23 * z37 (w₀ * a₁ ^ 3) (r - 2)) k =
        ((a₂ ^ (r - 3) : Kˣ) : K) * z2 zK 0 (z0 (r - 2) 0 1 * J23 * z14 2 bK⁻¹ (r - 2)) k := by
      have hmul1 : C (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * J23 * z37 (w₀ * a₁ ^ 3) (r - 2) =
          z0 0 0 (((a₁ * a₂⁻¹ * a₁ ^ (r - 3) : Kˣ) : K)) * (J23 * z37 (w₀ * a₁ ^ 3) (r - 2)) := by
        rw [mul_assoc]; rfl
      have hmul2 : z0 (r - 2) 0 (1 : K) * J23 * z14 2 bK⁻¹ (r - 2) =
          z0 (r - 2) 0 1 * (J23 * z14 2 bK⁻¹ (r - 2)) := by ring
      rw [hmul1, hmul2]; simp only [z24, sub_zero, zpow_zero, val_one, mul_one, one_mul]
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
      have hth : ∀ j, z2 zK 0 (z37 (w₀ * a₁ ^ 3) (r - 2)) j =
          z2 zK 0 (z14 2 bK⁻¹ (r - 2)) j := fun j => by
        rw [z37, z64, z64, zpow_zero, mul_one, hw]
      rw [hcoef, mul_assoc]
      congr 1
      simpa [one_mul] using z130 zK J23 J23 (z37 (w₀ * a₁ ^ 3) (r - 2)) (z14 2 bK⁻¹ (r - 2)) 1
        (fun j => by rw [one_mul]) hth k
    have ht2 : z2 zK 0 (C (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * J31 * z37 (w₀ * a₂ ^ 3) (r - 2)) k =
        -(((a₂ ^ (r - 3) : Kˣ) : K) * z2 zK 0 (z0 (-1) 0 1 * z6 bK⁻¹ * z14 (-1) bK⁻¹ (r - 2)) k) := by
      have hmul1 : C (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * J31 * z37 (w₀ * a₂ ^ 3) (r - 2) =
          z0 0 0 (((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K)) * (J31 * z37 (w₀ * a₂ ^ 3) (r - 2)) := by
        rw [mul_assoc]; rfl
      have hmul2 : z0 (-1) 0 (1 : K) * z6 bK⁻¹ * z14 (-1) bK⁻¹ (r - 2) =
          z0 (-1) 0 1 * (z6 bK⁻¹ * z14 (-1) bK⁻¹ (r - 2)) := by ring
      rw [hmul1, hmul2]; simp only [z24, sub_zero, zpow_zero, val_one, mul_one, one_mul]
      have hJeq : ∀ j : ℤ, z2 zK 0 (z6 bK⁻¹) j =
          -(((a₁ * a₃⁻¹ : Kˣ) : K)) * z2 zK 0 J31 j := by
        intro j
        rw [z102]
        by_cases hj : 0 ≤ j
        . lift j to ℕ using hj
          rw [if_pos (natCast_nonneg j), Int.toNat_natCast, <- evalZPS_coeff, <- z99 bK⁻¹,
            z91]
          have hinv := congrArg (PowerSeries.coeff j) (z156 (a₃ * a₁⁻¹))
          rw [map_neg, coeff_C_mul] at hinv
          have hu : bK⁻¹ * zK = (a₃ * a₁⁻¹)⁻¹ := by
            dsimp [bK, zK]; rw [mul_inv, inv_inv, mul_inv, inv_inv]
            calc a₃⁻¹ * a₂ * (a₁ * a₂⁻¹) = (a₂ * a₂⁻¹) * (a₃⁻¹ * a₁) := by ac_rfl
              _ = a₃⁻¹ * a₁ := by rw [mul_inv_cancel, one_mul]
          have hu2 : ((a₃ * a₁⁻¹)⁻¹ : Kˣ) = a₁ * a₃⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
          rw [hu, hinv, hu2]; ring
        . rw [if_neg hj, mul_zero]
          classical rw [z1 zK 0 (z6 bK⁻¹) j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (z13 bK⁻¹ hm) hj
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
      have hth : ∀ j, z2 zK 0 (z14 (-1) bK⁻¹ (r - 2)) j =
          z2 zK 0 (z37 (w₀ * a₂ ^ 3) (r - 2)) j := fun j => by
        rw [z37, z64, z64, zpow_zero, mul_one, hw]
      have hcoef : ((a₂ * a₃⁻¹ * a₂ ^ (r - 3) : Kˣ) : K) =
          ((a₂ ^ (r - 3) : Kˣ) : K) * ((zK ^ (-1 : ℤ) : Kˣ) : K) * ((a₁ * a₃⁻¹ : Kˣ) : K) := by
        have : a₂ * a₃⁻¹ * a₂ ^ (r - 3) = a₂ ^ (r - 3) * (a₁ * a₂⁻¹) ^ (-1 : ℤ) * (a₁ * a₃⁻¹) := by
          rw [zpow_neg, zpow_one, mul_inv, inv_inv]
          calc a₂ * a₃⁻¹ * a₂ ^ (r - 3)
              = (a₁⁻¹ * a₁) * (a₂ * a₃⁻¹ * a₂ ^ (r - 3)) := by rw [inv_mul_cancel, one_mul]
            _ = a₂ ^ (r - 3) * (a₁⁻¹ * a₂) * (a₁ * a₃⁻¹) := by ac_rfl
        exact congrArg Units.val this
      have hmc := z130 zK (z6 bK⁻¹) J31 (z14 (-1) bK⁻¹ (r - 2)) (z37 (w₀ * a₂ ^ 3) (r - 2))
        (-(((a₁ * a₃⁻¹ : Kˣ) : K))) hJeq hth k
      rw [hmc, hcoef]; ring
    have ht3 : z2 zK 0 (C (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * J12 * z37 (w₀ * a₃ ^ 3) (r - 2)) k =
        ((a₂ ^ (r - 3) : Kˣ) : K) * z2 zK 0 (z0 (-1) 0 ((bK ^ (r - 2) : Kˣ) : K) * z6 1 * z14 (-1) (bK ^ 2) (r - 2)) k := by
      have hmul1 : C (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * J12 * z37 (w₀ * a₃ ^ 3) (r - 2) =
          z0 0 0 (((a₃ * a₁⁻¹ * a₃ ^ (r - 3) : Kˣ) : K)) * (J12 * z37 (w₀ * a₃ ^ 3) (r - 2)) := by
        rw [mul_assoc]; rfl
      have hmul2 : z0 (-1) 0 ((bK ^ (r - 2) : Kˣ) : K) * z6 1 * z14 (-1) (bK ^ 2) (r - 2) =
          z0 (-1) 0 ((bK ^ (r - 2) : Kˣ) : K) * (z6 1 * z14 (-1) (bK ^ 2) (r - 2)) := by ring
      rw [hmul1, hmul2]; simp only [z24, sub_zero, zpow_zero, val_one, mul_one]
      have hJeq : ∀ j : ℤ, z2 zK 0 J12 j = 1 * z2 zK 0 (z6 (1 : Kˣ)) j := by
        intro j; rw [one_mul, z102]
        by_cases hj : 0 ≤ j
        . lift j to ℕ using hj; rw [if_pos (natCast_nonneg j), Int.toNat_natCast, <- evalZPS_coeff]
        . rw [if_neg hj]; symm; classical rw [z1 zK 0 (z6 1) j ∅]
          . simp
          . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (z13 1 hm) hj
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
      have hth : ∀ j, z2 zK 0 (z37 (w₀ * a₃ ^ 3) (r - 2)) j =
          z2 zK 0 (z14 (-1) (bK ^ 2) (r - 2)) j := fun j => by
        rw [z37, z64, z64, zpow_zero, mul_one, hw]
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
      have hmc := z130 zK J12 (z6 1) (z37 (w₀ * a₃ ^ 3) (r - 2)) (z14 (-1) (bK ^ 2) (r - 2))
        1 hJeq hth k
      rw [one_mul] at hmc
      rw [hmc, hcoef]; ring
    rw [ht1, ht2, ht3]
  apply z21; intro m k
  have hzero_coeff : (0 : TS K).coeff m k = 0 := rfl
  rw [hzero_coeff]
  have hCmul : ∀ (c : K) (p : PS K) (u : Kˣ) (t : ℤ),
      C c * z3 p * z37 u t = z3 (pC c * p) * z37 u t := by
    intro c p u t; congr 1; classical apply z21; intro a b
    change (z0 0 0 c * z3 p).coeff a b = (z3 (pC c * p)).coeff a b
    rw [monomial_mul_coeff, sub_zero, sub_zero, embedPS_coeff, embedPS_coeff]
    split_ifs with h
    . rw [coeff_C_mul]
    . simp
  rw [hCmul, hCmul, hCmul]
  rw [add_coeff, add_coeff, hcoeff_m0, hcoeff_m0, hcoeff_m0]
  by_cases hm : m = 0
  . subst hm; simp only [↓reduceIte]
    have hsum := hscale_ev k
    rw [hCmul, hCmul, hCmul, z58, z58, heval0 k, mul_zero] at hsum
    exact hsum
  . simp [hm]
theorem z227 (a₁ a₂ a₃ : Kˣ) :
    let w₀ : Kˣ := (a₁ * a₂ * a₃)⁻¹
    let J12 : TS K := z3 (z4 (a₁ * a₂⁻¹) 0 (z6 1))
    let J23 : TS K := z3 (z4 (a₂ * a₃⁻¹) 0 (z6 1))
    let J31 : TS K := z3 (z4 (a₃ * a₁⁻¹) 0 (z6 1))
    C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 * z42 a₁ (w₀ * a₁ ^ 3) 1 * z6 a₂ * z6 a₃ +
    C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 * z42 a₂ (w₀ * a₂ ^ 3) 1 * z6 a₃ * z6 a₁ +
    C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 * z42 a₃ (w₀ * a₃ ^ 3) 1 * z6 a₁ * z6 a₂ =
    -(z3 (eulerProd (K := K) ^ 2) * J12 * J23 * J31) := by
  intro w₀ J12 J23 J31
  let L : TS K :=
    C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 * z42 a₁ (w₀ * a₁ ^ 3) 1 * z6 a₂ * z6 a₃ +
    C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 * z42 a₂ (w₀ * a₂ ^ 3) 1 * z6 a₃ * z6 a₁ +
    C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 * z42 a₃ (w₀ * a₃ ^ 3) 1 * z6 a₁ * z6 a₂
  let M : TS K := L + z3 (eulerProd (K := K) ^ 2) * J12 * J23 * J31
  have hshiftL : z5 1 L = L := by
    have hcyc : ∀ (c₁ c₂ c₃ : Kˣ), c₁ * c₂ * c₃ = w₀⁻¹ ->
        z0 3 0 (1 : K) * (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃ -
            z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃)) =
          -(z6 c₁ * z6 c₂ * z6 c₃) *
            (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * z37 (w₀ * c₁ ^ 3) (-2) +
              z0 1 0 1 * (C (((c₁ ^ (-2 : ℤ) : Kˣ) : K)) * z37 (w₀ * c₁ ^ 3) (-1)) +
              z0 2 0 1 * (C (((c₁ ^ (-1 : ℤ) : Kˣ) : K)) * z37 (w₀ * c₁ ^ 3) 0)) := by
      intro c₁ c₂ c₃ hprod
      have hS := z288 c₁ (w₀ * c₁ ^ 3) 1
      rw [show (1 : ℤ) - 1 = 0 by norm_num, show (1 : ℤ) - 3 = -2 by norm_num,
        show (1 : ℤ) - 2 = -1 by norm_num] at hS
      have hJ2 := z95 c₂
      have hJ3 := z95 c₃
      have hmon : z0 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) *
            z0 1 0 (c₂ : K) * z0 1 0 (c₃ : K) =
          z0 3 0 ((c₁ ^ 3 : Kˣ) : K) := by
        rw [z7, z7]
        have hu : c₁ * (w₀ * c₁ ^ 3) * c₂ * c₃ = c₁ ^ 3 := by
          have : c₁ * (w₀ * c₁ ^ 3) * c₂ * c₃ = (c₁ * c₂ * c₃) * w₀ * c₁ ^ 3 := Units.ext (by push_cast; ring)
          rw [this, hprod, inv_mul_cancel, one_mul]
        have hu' : ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * (c₂ : K) * (c₃ : K) = ((c₁ ^ 3 : Kˣ) : K) := by
          exact congrArg Units.val hu
        rw [hu']; congr 1
      have hmulJ : z0 3 0 ((c₁ ^ 3 : Kˣ) : K) *
            (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃ -
              z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃)) =
          -(z6 c₁ * z6 c₂ * z6 c₃) *
            (z37 (w₀ * c₁ ^ 3) (-2) + z0 1 0 (c₁ : K) * z37 (w₀ * c₁ ^ 3) (-1) +
              z0 2 0 ((c₁ ^ 2 : Kˣ) : K) * z37 (w₀ * c₁ ^ 3) 0) := by
        have hstep1 : -(z0 3 0 ((c₁ ^ 3 : Kˣ) : K) * z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃)) =
            -(z0 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1)) * z6 c₂ * z6 c₃ := by
          rw [<- hmon, z23, z23]
          calc -(z0 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * z0 1 0 (c₂ : K) * z0 1 0 (c₃ : K) *
                (z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1) * z5 1 (z6 c₂) * z5 1 (z6 c₃)))
              = -(z0 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1)) *
                (z0 1 0 (c₂ : K) * z5 1 (z6 c₂)) * (z0 1 0 (c₃ : K) * z5 1 (z6 c₃)) := by ring
            _ = -(z0 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1)) *
                (-z6 c₂) * (-z6 c₃) := by rw [hJ2, hJ3]
            _ = _ := by ring
        calc z0 3 0 ((c₁ ^ 3 : Kˣ) : K) *
              (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃ -
                z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃))
            = (-(z0 3 0 ((c₁ ^ 3 : Kˣ) : K) * z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃))) +
              (z0 3 0 ((c₁ ^ 3 : Kˣ) : K) * z42 c₁ (w₀ * c₁ ^ 3) 1) * z6 c₂ * z6 c₃ := by ring
          _ = (-(z0 1 0 ((c₁ * (w₀ * c₁ ^ 3) : Kˣ) : K) * z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1)) +
                z0 3 0 ((c₁ ^ 3 : Kˣ) : K) * z42 c₁ (w₀ * c₁ ^ 3) 1) * z6 c₂ * z6 c₃ := by
                rw [hstep1]; ring
          _ = _ := by rw [hS]; ring
      have hsc := congrArg (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * ·) hmulJ
      have hcL : C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * z0 3 0 ((c₁ ^ 3 : Kˣ) : K) = z0 3 0 (1 : K) := by
        change z0 0 0 _ * z0 3 0 _ = _
        rw [z7, zero_add, zero_add]
        have : c₁ ^ (-3 : ℤ) * c₁ ^ 3 = 1 := by
          have h3 : c₁ ^ (3 : ℕ) = c₁ ^ (3 : ℤ) := rfl
          rw [h3, <- zpow_add]; simp
        exact congrArg (z0 3 0) (congrArg Units.val this)
      have hc1 : C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * z0 1 0 (c₁ : K) =
          z0 1 0 1 * C (((c₁ ^ (-2 : ℤ) : Kˣ) : K)) := by
        change z0 0 0 _ * z0 1 0 _ = z0 1 0 1 * z0 0 0 _
        simp only [z7, zero_add, add_zero, one_mul]
        have : c₁ ^ (-3 : ℤ) * c₁ = c₁ ^ (-2 : ℤ) := by
          rw [show (-2 : ℤ) = (-3) + 1 by norm_num, zpow_add, zpow_one]
        exact congrArg (z0 1 0) (congrArg Units.val this)
      have hc2 : C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * z0 2 0 ((c₁ ^ 2 : Kˣ) : K) =
          z0 2 0 1 * C (((c₁ ^ (-1 : ℤ) : Kˣ) : K)) := by
        change z0 0 0 _ * z0 2 0 _ = z0 2 0 1 * z0 0 0 _
        simp only [z7, zero_add, add_zero, one_mul]
        have : c₁ ^ (-3 : ℤ) * c₁ ^ 2 = c₁ ^ (-1 : ℤ) := by
          have h2 : c₁ ^ (2 : ℕ) = c₁ ^ (2 : ℤ) := rfl
          rw [h2, <- zpow_add]; norm_num
        exact congrArg (z0 2 0) (congrArg Units.val this)
      calc z0 3 0 (1 : K) * (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃ -
              z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃))
          = C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * (z0 3 0 ((c₁ ^ 3 : Kˣ) : K) *
              (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃ -
                z5 1 (z42 c₁ (w₀ * c₁ ^ 3) 1 * z6 c₂ * z6 c₃))) := by rw [<- mul_assoc, hcL]
        _ = C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * (-(z6 c₁ * z6 c₂ * z6 c₃) *
              (z37 (w₀ * c₁ ^ 3) (-2) + z0 1 0 (c₁ : K) * z37 (w₀ * c₁ ^ 3) (-1) +
                z0 2 0 ((c₁ ^ 2 : Kˣ) : K) * z37 (w₀ * c₁ ^ 3) 0)) := hsc
        _ = -(z6 c₁ * z6 c₂ * z6 c₃) *
              (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * z37 (w₀ * c₁ ^ 3) (-2) +
                (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * z0 1 0 (c₁ : K)) * z37 (w₀ * c₁ ^ 3) (-1) +
                (C (((c₁ ^ (-3 : ℤ) : Kˣ) : K)) * z0 2 0 ((c₁ ^ 2 : Kˣ) : K)) * z37 (w₀ * c₁ ^ 3) 0) := by ring
        _ = _ := by rw [hc1, hc2]; ring
    have hshC : ∀ c : K, z5 1 (C c) = C c := fun c => by
      apply z21; intro m n; rw [shiftZ_coeff]
      by_cases hm : m = 0
      . subst hm; simp
      . change (if m = 0 /\ n - 1 * m = 0 then c else 0) = if m = 0 /\ n = 0 then c else 0; simp [hm]
    have hCmulC : ∀ u v : Kˣ, C (u : K) * C (v : K) = C ((u * v : Kˣ) : K) := fun u v => by
      change z0 0 0 _ * z0 0 0 _ = z0 0 0 _
      rw [z7, zero_add]; rfl
    have hcyc1 := hcyc a₁ a₂ a₃ (by dsimp [w₀]; exact (inv_inv _).symm)
    have hcyc2 := hcyc a₂ a₃ a₁ (by dsimp [w₀]; rw [inv_inv]; exact Units.ext (by push_cast; ring))
    have hcyc3 := hcyc a₃ a₁ a₂ (by dsimp [w₀]; rw [inv_inv]; exact Units.ext (by push_cast; ring))
    have hD0 := z207 a₁ a₂ a₃ 0 (Or.inl rfl)
    have hD1 := z207 a₁ a₂ a₃ 1 (Or.inr (Or.inl rfl))
    have hD2 := z207 a₁ a₂ a₃ 2 (Or.inr (Or.inr rfl))
    rw [show (0 : ℤ) - 3 = -3 by norm_num, show (0 : ℤ) - 2 = -2 by norm_num] at hD0
    rw [show (1 : ℤ) - 3 = -2 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num] at hD1
    rw [show (2 : ℤ) - 3 = -1 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num] at hD2
    have hLdiff : z0 3 0 (1 : K) * (L - z5 1 L) = 0 := by
      have hshL_exp : z5 1 L =
          C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 * z5 1 (z42 a₁ (w₀ * a₁ ^ 3) 1 * z6 a₂ * z6 a₃) +
          C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 * z5 1 (z42 a₂ (w₀ * a₂ ^ 3) 1 * z6 a₃ * z6 a₁) +
          C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 * z5 1 (z42 a₃ (w₀ * a₃ ^ 3) 1 * z6 a₁ * z6 a₂) := by
        dsimp only [L, J12, J23, J31]
        simp only [z126, z23, hshC, z69]; ring
      calc z0 3 0 (1 : K) * (L - z5 1 L)
          = C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 *
              (z0 3 0 (1 : K) * (z42 a₁ (w₀ * a₁ ^ 3) 1 * z6 a₂ * z6 a₃ -
                z5 1 (z42 a₁ (w₀ * a₁ ^ 3) 1 * z6 a₂ * z6 a₃))) +
            C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 *
              (z0 3 0 (1 : K) * (z42 a₂ (w₀ * a₂ ^ 3) 1 * z6 a₃ * z6 a₁ -
                z5 1 (z42 a₂ (w₀ * a₂ ^ 3) 1 * z6 a₃ * z6 a₁))) +
            C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 *
              (z0 3 0 (1 : K) * (z42 a₃ (w₀ * a₃ ^ 3) 1 * z6 a₁ * z6 a₂ -
                z5 1 (z42 a₃ (w₀ * a₃ ^ 3) 1 * z6 a₁ * z6 a₂))) := by
              rw [hshL_exp]; dsimp only [L]; ring
        _ = -(z6 a₁ * z6 a₂ * z6 a₃) *
              ((C (((a₁ * a₂⁻¹ * a₁ ^ (-3 : ℤ) : Kˣ) : K)) * J23 * z37 (w₀ * a₁ ^ 3) (-2) +
                C (((a₂ * a₃⁻¹ * a₂ ^ (-3 : ℤ) : Kˣ) : K)) * J31 * z37 (w₀ * a₂ ^ 3) (-2) +
                C (((a₃ * a₁⁻¹ * a₃ ^ (-3 : ℤ) : Kˣ) : K)) * J12 * z37 (w₀ * a₃ ^ 3) (-2)) +
              z0 1 0 1 *
                (C (((a₁ * a₂⁻¹ * a₁ ^ (-2 : ℤ) : Kˣ) : K)) * J23 * z37 (w₀ * a₁ ^ 3) (-1) +
                C (((a₂ * a₃⁻¹ * a₂ ^ (-2 : ℤ) : Kˣ) : K)) * J31 * z37 (w₀ * a₂ ^ 3) (-1) +
                C (((a₃ * a₁⁻¹ * a₃ ^ (-2 : ℤ) : Kˣ) : K)) * J12 * z37 (w₀ * a₃ ^ 3) (-1)) +
              z0 2 0 1 *
                (C (((a₁ * a₂⁻¹ * a₁ ^ (-1 : ℤ) : Kˣ) : K)) * J23 * z37 (w₀ * a₁ ^ 3) 0 +
                C (((a₂ * a₃⁻¹ * a₂ ^ (-1 : ℤ) : Kˣ) : K)) * J31 * z37 (w₀ * a₂ ^ 3) 0 +
                C (((a₃ * a₁⁻¹ * a₃ ^ (-1 : ℤ) : Kˣ) : K)) * J12 * z37 (w₀ * a₃ ^ 3) 0)) := by
              rw [hcyc1, hcyc2, hcyc3]
              simp only [<- hCmulC]; ring
        _ = 0 := by rw [hD0, hD1, hD2]; ring
    have hinv := congrArg (z0 (-3) 0 (1 : K) * ·) hLdiff
    rw [mul_zero, <- mul_assoc, z7, mul_one] at hinv
    have h1 : z0 (-3 + 3) (0 + 0) (1 : K) = 1 := rfl
    rw [h1, one_mul] at hinv
    exact (sub_eq_zero.1 hinv).symm
  have hshiftM : z5 1 M = M := by
    dsimp only [M]
    rw [z126, z23, z23, z23, z69, z69,
      z69, z69, hshiftL]
  have hconst : ∀ m k : ℤ, m ≠ 0 -> M.coeff m k = 0 := fun m k hm => z262 (by norm_num : (1 : ℤ) ≠ 0) hshiftM hm
  have hevalM : ∀ k : ℤ, z2 a₁⁻¹ 0 M k = 0 := by
    have hST_nn : ∀ (c u : Kˣ) (m k : ℤ), (z42 c u 1).coeff m k ≠ 0 -> 0 ≤ k := by
      intro c u m k hne
      have hex : ∃ n ∈ Icc (-(|k| + |(1 : ℤ)| + 2)) (|k| + |(1 : ℤ)| + 2),
          (if Even n then (1 : K) else -1) * ((u ^ n : Kˣ) : K) *
            (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨n, _, hn⟩
      have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
      have hsq := z96 c n m (k - n * (3 * n + 1) / 2 - 1 * n) hjnz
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
      by_contra hlt; apply h; simp [C, z0, show k ≠ 0 by omega]
    have hE_nn : ∀ (p : PS K) (m k : ℤ), (z3 p).coeff m k ≠ 0 -> 0 ≤ k := fun p m k h => by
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
            (z18 (z18 (z18 (z18 (hC_nn _) (hE_nn _)) (hST_nn _ _))
              (fun _ _ h => z13 a₂ h)) (fun _ _ h => z13 a₃ h))
            (z18 (z18 (z18 (z18 (hC_nn _) (hE_nn _)) (hST_nn _ _))
              (fun _ _ h => z13 a₃ h)) (fun _ _ h => z13 a₁ h)))
          (z18 (z18 (z18 (z18 (hC_nn _) (hE_nn _)) (hST_nn _ _))
            (fun _ _ h => z13 a₁ h)) (fun _ _ h => z13 a₂ h)))
        (z18 (z18 (z18 (hE_nn _) (hE_nn _)) (hE_nn _)) (hE_nn _))
    have hevalPS : z4 a₁⁻¹ 0 M = 0 := by
      have hJa1 : z4 a₁⁻¹ 0 (z6 a₁) = 0 := by
        rw [<- z99 a₁, z91, mul_inv_cancel, z101]
      have hJa2 : z4 a₁⁻¹ 0 (z6 a₂) = -(pC (((a₂ * a₁⁻¹ : Kˣ) : K)) * z4 (a₁ * a₂⁻¹) 0 (z6 1)) := by
        rw [<- z99 a₂, z91]
        have hu : a₂ * a₁⁻¹ = (a₁ * a₂⁻¹)⁻¹ := by group
        rw [hu, z156, <- hu]
      have hJa3 : z4 a₁⁻¹ 0 (z6 a₃) = z4 (a₃ * a₁⁻¹) 0 (z6 1) := by
        rw [<- z99 a₃, z91]
      have hST1 : z4 a₁⁻¹ 0 (z42 a₁ (w₀ * a₁ ^ 3) 1) = eulerProd ^ 2 := by
        ext n; rw [evalZPS_coeff, z217, if_pos (natCast_nonneg n), Int.toNat_natCast]
      have hCe : ∀ r : K, z4 a₁⁻¹ 0 (C r) = pC r := fun r => by
        classical ext n; rw [evalZPS_coeff, z1 a₁⁻¹ 0 (C r) (n : ℤ) {0},
          sum_singleton, zpow_zero, val_one, mul_one, zero_mul, sub_zero, coeff_C]
        . by_cases hn : n = 0
          . subst hn; simp [C, z0]
          . rw [if_neg hn]; simp [C, z0, hn]
        . intro m hm; rw [mem_singleton]; by_contra hne; exact hm (by simp [C, z0, hne])
      dsimp only [M, L]
      rw [z232, z232, z232]
      have hmC : ∀ r : K, 0 ≤ (C r).minSlope 0 := fun r => z26 (hC_nn r)
      have hmS : ∀ (c u : Kˣ), 0 ≤ (z42 c u 1).minSlope 0 := fun c u => z26 (hST_nn c u)
      have hmM : ∀ {f g : TS K}, (∀ m k, f.coeff m k ≠ 0 -> 0 ≤ k) -> (∀ m k, g.coeff m k ≠ 0 -> 0 ≤ k) ->
          0 ≤ (f * g).minSlope 0 := fun hf hg => z26 (z18 hf hg)
      have hT1 : z4 a₁⁻¹ 0 (C (((a₁ * a₂⁻¹ : Kˣ) : K)) * J23 * z42 a₁ (w₀ * a₁ ^ 3) 1 * z6 a₂ * z6 a₃) =
          -(eulerProd ^ 2 * z4 (a₁ * a₂⁻¹) 0 (z6 1) * z4 (a₂ * a₃⁻¹) 0 (z6 1) * z4 (a₃ * a₁⁻¹) 0 (z6 1)) := by
        rw [z30 a₁⁻¹ 0 (hmM (z18 (z18 (hC_nn _) (hE_nn _)) (hST_nn _ _)) (fun _ _ h => z13 a₂ h)) (z71 a₃),
          z30 a₁⁻¹ 0 (hmM (z18 (hC_nn _) (hE_nn _)) (hST_nn _ _)) (z71 a₂),
          z30 a₁⁻¹ 0 (hmM (hC_nn _) (hE_nn _)) (hmS _ _),
          z30 a₁⁻¹ 0 (hmC _) (z85 _),
          hCe, z123, hST1, hJa2, hJa3]
        have hc1 : pC (((a₁ * a₂⁻¹ : Kˣ) : K)) * pC (((a₂ * a₁⁻¹ : Kˣ) : K)) = 1 := by
          rw [<- map_mul]; have : (a₁ * a₂⁻¹) * (a₂ * a₁⁻¹) = 1 := by group
          exact (congrArg pC (congrArg Units.val this)).trans (map_one pC)
        calc pC (((a₁ * a₂⁻¹ : Kˣ) : K)) * z4 (a₂ * a₃⁻¹) 0 (z6 1) * eulerProd ^ 2 *
              -(pC (((a₂ * a₁⁻¹ : Kˣ) : K)) * z4 (a₁ * a₂⁻¹) 0 (z6 1)) * z4 (a₃ * a₁⁻¹) 0 (z6 1)
            = -((pC (((a₁ * a₂⁻¹ : Kˣ) : K)) * pC (((a₂ * a₁⁻¹ : Kˣ) : K))) *
                (eulerProd ^ 2 * z4 (a₁ * a₂⁻¹) 0 (z6 1) * z4 (a₂ * a₃⁻¹) 0 (z6 1) * z4 (a₃ * a₁⁻¹) 0 (z6 1))) := by ring
          _ = _ := by rw [hc1, one_mul]
      have hT2 : z4 a₁⁻¹ 0 (C (((a₂ * a₃⁻¹ : Kˣ) : K)) * J31 * z42 a₂ (w₀ * a₂ ^ 3) 1 * z6 a₃ * z6 a₁) = 0 := by
        rw [z30 a₁⁻¹ 0 (hmM (z18 (z18 (hC_nn _) (hE_nn _)) (hST_nn _ _)) (fun _ _ h => z13 a₃ h)) (z71 a₁),
          hJa1, mul_zero]
      have hT3 : z4 a₁⁻¹ 0 (C (((a₃ * a₁⁻¹ : Kˣ) : K)) * J12 * z42 a₃ (w₀ * a₃ ^ 3) 1 * z6 a₁ * z6 a₂) = 0 := by
        rw [z30 a₁⁻¹ 0 (hmM (z18 (z18 (hC_nn _) (hE_nn _)) (hST_nn _ _)) (fun _ _ h => z13 a₁ h)) (z71 a₂),
          z30 a₁⁻¹ 0 (hmM (z18 (hC_nn _) (hE_nn _)) (hST_nn _ _)) (z71 a₁),
          hJa1, mul_zero, zero_mul]
      have hT4 : z4 a₁⁻¹ 0 (z3 (eulerProd (K := K) ^ 2) * J12 * J23 * J31) =
          eulerProd ^ 2 * z4 (a₁ * a₂⁻¹) 0 (z6 1) * z4 (a₂ * a₃⁻¹) 0 (z6 1) * z4 (a₃ * a₁⁻¹) 0 (z6 1) := by
        rw [z30 a₁⁻¹ 0 (hmM (z18 (hE_nn _) (hE_nn _)) (hE_nn _)) (z85 _),
          z30 a₁⁻¹ 0 (hmM (hE_nn _) (hE_nn _)) (z85 _),
          z30 a₁⁻¹ 0 (z85 _) (z85 _),
          z123, z123, z123, z123]
      rw [hT1, hT2, hT3, hT4]; ring
    intro k
    by_cases hk : 0 ≤ k
    . lift k to ℕ using hk
      have := congrArg (PowerSeries.coeff k) hevalPS
      simpa [evalZPS_coeff] using this
    . classical rw [z1 a₁⁻¹ 0 M k ∅]
      . simp
      . intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (hM_nn m k hm) hk
  have hM0 : M = 0 := by
    apply z21; intro m k
    by_cases hm : m = 0
    . subst hm
      have he := hevalM k
      rw [z1 a₁⁻¹ 0 M k {0}, sum_singleton, zpow_zero, val_one, mul_one,
        zero_mul, sub_zero] at he
      . exact he
      . intro a ha; rw [mem_singleton]; by_contra hne; exact ha (hconst a _ hne)
    . exact hconst m k hm
  exact eq_neg_of_add_eq_zero_left hM0
lemma z75 {K : Type*} [Zero K] (f : TS K) (r B : ℤ)
    (hB0 : B ≤ 0) (h : ∀ m n, f.coeff m n ≠ 0 -> B ≤ n + r * m) : B ≤ f.minSlope r := by
  classical
  unfold minSlope
  split_ifs with hs
  . exact Finset.le_inf' hs _ fun p hp => h p.1 p.2 ((mtf _).1 hp).2
  . exact hB0
private lemma z79 (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
  have h2 : 2 ∣ x * (x - 1) := by
    rcases even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    . exact ⟨t * (x - 1), by rw [hx]; ring⟩
    . exact ⟨x * t, by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, mul_ediv_cancel_left _ (by decide)]
private lemma z168 (x : ℤ) : 2 * (x * (x + 1) / 2) = x * (x + 1) := by
  have h2 : 2 ∣ x * (x + 1) := by
    rcases even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    . exact ⟨t * (x + 1), by rw [hx]; ring⟩
    . exact ⟨x * (t + 1), by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, mul_ediv_cancel_left _ (by decide)]
private lemma z234 (x : ℤ) : 2 * (x * (3 * x + 1) / 2) = x * (3 * x + 1) := by
  have h2 : 2 ∣ x * (3 * x + 1) := by
    rcases even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    . exact ⟨t * (3 * x + 1), by rw [hx]; ring⟩
    . exact ⟨x * (3 * t + 2), by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, mul_ediv_cancel_left _ (by decide)]
private lemma z215 {K : Type*} [CommRing K] (m n : ℤ) :
    (1 : TS K).coeff m n = if m = 0 /\ n = 0 then 1 else 0 := rfl
private lemma z189 {K : Type*} [CommRing K] (a b : ℤ) (c : K) (m n : ℤ) :
    (z0 a b c).coeff m n = if m = a /\ n = b then c else 0 := rfl
private noncomputable def z129 {K : Type*} [CommRing K] (f : TS K) : TS K :=
  powQ 3 (by decide : 0 < 3) f
private lemma z53 {K : Type*} [CommRing K] (f : TS K) (m n : ℤ) :
    (z129 f).coeff m n = if (3 : ℤ) ∣ n then f.coeff m (n / 3) else 0 := by
  unfold z129; simpa using z41 3 (by decide : 0 < 3) f m n
private lemma z286 {K : Type*} [CommRing K] (f g : TS K) :
    z129 (f * g) = z129 f * z129 g :=
  z252 3 (by decide : 0 < 3) f g
private lemma z231 {K : Type*} [CommRing K] (r : ℤ) {f g : TS K}
    (hf : 0 ≤ f.minSlope r) (hg : 0 ≤ g.minSlope r) : 0 ≤ (f * g).minSlope r :=
  z75 _ r 0 (le_refl 0) fun m k hne => by
    classical
    change (mul f g).coeff m k ≠ 0 at hne
    have hex : ∃ p ∈ (z17 f g m k).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (k - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
    rcases hex with ⟨p, hp, _⟩
    have ⟨hfp, hgp⟩ := (mtf _).1 hp
    have h1 := f.minSlope_le r hfp
    have h2 := g.minSlope_le r hgp
    linarith
private lemma z147 {K : Type*} [CommRing K] (r : ℤ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (n : ℕ) :
    ∀ m ≤ n, PowerSeries.coeff m (z4 (1 : Kˣ) r (z129 (z12 (1 : K)))) =
      PowerSeries.coeff m (∏ j ∈ range (n + 1), (1 - X ^ (3 * j + r.toNat))) := by
  have hfin : ∀ M : ℕ, z4 (1 : Kˣ) r (z129 (z8 (1 : K) M)) =
      ∏ j ∈ range M, (1 - X ^ (3 * j + r.toNat)) := fun M => by
    induction M with
    | zero =>
      rw [range_zero, prod_empty, z8, range_zero, prod_empty]
      ext k; rw [evalZPS_coeff, coeff_one]
      classical
      rw [z1 1 r (z129 1) k {0}]
      . simp only [sum_singleton, mul_zero, sub_zero, z53, z215, val_one, zpow_zero, mul_one, true_and]
        by_cases hk : k = 0
        . subst hk; simp
        . rw [if_neg hk]; split_ifs with hd h0
          . exfalso; rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at h0; omega
          . rfl
          . rfl
      . intro s hs; rw [z53] at hs; split_ifs at hs with hd
        . rw [z215] at hs; split_ifs at hs with h
          . exact mem_singleton.2 h.1
          . exact absurd rfl hs
        . exact absurd rfl hs
    | succ M ih =>
      have hstep : z8 (1 : K) (M + 1) = z8 (1 : K) M * (1 - z0 1 (M : ℤ) (1 : K)) := by
        rw [z8, z8, prod_range_succ]
      rw [hstep, z286, prod_range_succ]
      have hm1 : 0 ≤ (z129 (z8 (1 : K) M)).minSlope r :=
        z75 _ r 0 (le_refl 0) fun s k hne => by
          rw [z53] at hne; split_ifs at hne with hd
          . obtain ⟨hs0, _, htri⟩ := z28 (1 : K) M hne
            have h2 := z79 s
            have hnn : 0 ≤ s * (s - 1) := by
              by_cases h0 : s = 0
              . simp [h0]
              . have : 1 ≤ s := by omega
                nlinarith
            rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at htri
            nlinarith
          . exact absurd rfl hne
      have hm2 : 0 ≤ (z129 (1 - z0 1 (M : ℤ) (1 : K))).minSlope r :=
        z75 _ r 0 (le_refl 0) fun s k hne => by
          rw [z53] at hne; split_ifs at hne with hd
          . rw [sub_coeff, z215, z189] at hne
            rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at hne
            by_cases h1 : s = 0 /\ c = 0
            . nlinarith
            . by_cases h2 : s = 1 /\ c = (M : ℤ)
              . nlinarith
              . rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
          . exact absurd rfl hne
      rw [z30 1 r hm1 hm2, ih]; congr 1
      ext k; rw [evalZPS_coeff, map_sub, coeff_one, coeff_X_pow]
      classical
      rw [z1 1 r (z129 (1 - z0 1 (M : ℤ) (1 : K))) k {0, 1}]
      . simp only [sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), sum_singleton,
          mul_zero, mul_one, sub_zero, z53, sub_coeff, z215, z189, val_one, zpow_zero, zpow_one]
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
      . intro s hs; rw [z53] at hs; split_ifs at hs with hd
        . rw [sub_coeff, z215, z189] at hs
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
  rw [z1 1 r (z129 (z12 1)) m S, z1 1 r (z129 (z8 1 (n + 1))) m S]
  . refine sum_congr rfl fun s hs => ?_
    have hs' := mem_Icc.1 hs
    rw [z53, z53]; split_ifs with hd
    . have hle : ((m : ℤ) - r * s) / 3 ≤ (m : ℤ) := by rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)]; nlinarith
      rw [z20 (1 : K) (N := n + 1) (by omega)]
    . rfl
  . intro s hs; rw [z53] at hs; split_ifs at hs with hd
    . obtain ⟨h1, _, htri⟩ := z28 (1 : K) (n + 1) hs
      have h2 := z79 s
      have hnn : 0 ≤ s * (s - 1) := by
        by_cases h0 : s = 0
        . simp [h0]
        . have : 1 ≤ s := by omega
          nlinarith
      rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at htri
      exact mem_Icc.2 ⟨h1, by nlinarith⟩
    . exact absurd rfl hs
  . intro s hs; rw [z53] at hs; split_ifs at hs with hd
    . obtain ⟨h1, htri⟩ := z31 (1 : K) hs
      have h2 := z79 s
      have hnn : 0 ≤ s * (s - 1) := by
        by_cases h0 : s = 0
        . simp [h0]
        . have : 1 ≤ s := by omega
          nlinarith
      rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at htri
      exact mem_Icc.2 ⟨h1, by nlinarith⟩
    . exact absurd rfl hs
theorem z171 {K : Type*} [CommRing K] :
    z37 (1 : Kˣ) 0 = z3 (eulerProd (K := K)) := by
  have hjtp : z33 (K := K) = z3 eulerProd * z6 (1 : Kˣ) := by
    have h := z72 (1 : Kˣ) (K := K)
    have h1 : z45 (1 : Kˣ) (z33 (K := K)) = z33 := by
      apply z21; intro m k; rw [scaleZ_coeff]; simp
    rw [h1] at h; exact h.symm
  have hpow := congrArg (z4 (1 : Kˣ) 1 ∘ z129) hjtp
  dsimp only [Function.comp_apply] at hpow
  have hLHS : ∀ n : ℕ, PowerSeries.coeff n (z4 (1 : Kˣ) 1 (z129 (z33 (K := K)))) =
      (z37 (1 : Kˣ) 0).coeff 0 (n : ℤ) := fun n => by
    classical
    rw [evalZPS_coeff]
    let B : ℤ := (n : ℤ) + 2
    rw [z1 1 1 (z129 z33) (n : ℤ) (Icc (-B) B)]
    . rw [z37, z44 0 1 0 0 (n : ℤ) B (by dsimp [B]; rw [abs_zero, abs_of_nonneg (natCast_nonneg n)]; omega)]
      simp only [val_one, one_zpow, mul_one, zero_mul, add_zero]
      refine sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
      . intro m hm; have := mem_Icc.1 hm; exact mem_Icc.2 ⟨by omega, by omega⟩
      . intro _ _ _ _ h; omega
      . intro r hr; have := mem_Icc.1 hr; exact ⟨-r, mem_Icc.2 ⟨by omega, by omega⟩, neg_neg r⟩
      . intro m _
        rw [z53]
        simp only [one_mul, true_and]
        have htri : (n : ℤ) - m = 3 * (m * (m - 1) / 2) ↔ (n : ℤ) = (-m) * (3 * (-m) + 1) / 2 := by
          have h1 := z79 m
          have h2 := z234 (-m)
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
      rw [one_mul, z53] at hm
      split_ifs at hm with hd
      . change (if ((n : ℤ) - m) / 3 = m * (m - 1) / 2 then (if Even m then (1 : K) else -1) else 0) ≠ 0 at hm
        by_cases heq : ((n : ℤ) - m) / 3 = m * (m - 1) / 2
        . rcases hd with ⟨c, hc⟩
          rw [hc, mul_ediv_cancel_left _ (by decide)] at heq
          have h2 := z79 m
          have hnm : 2 * (n : ℤ) = 3 * m ^ 2 - m := by linarith
          exact mem_Icc.2 ⟨by dsimp [B]; nlinarith, by dsimp [B]; nlinarith⟩
        . rw [if_neg heq] at hm; exact absurd rfl hm
      . exact absurd rfl hm
  have hRHS : z4 (1 : Kˣ) 1 (z129 (z3 eulerProd * z6 (1 : Kˣ))) = eulerProd := by
    have hp_mul : ∀ f g : TS K, z129 (f * g) = z129 f * z129 g := fun f g =>
      z286 f g
    rw [hp_mul, z6, hp_mul]
    have hms1 : 0 ≤ (z129 (z3 (eulerProd (K := K)))).minSlope 1 :=
      z75 _ 1 0 (le_refl 0) fun m k hne => by
        rw [z53] at hne; split_ifs at hne with hd
        . rw [embedPS_coeff] at hne; split_ifs at hne with h
          . rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at h; rw [h.1]; linarith [h.2]
          . exact absurd rfl hne
        . exact absurd rfl hne
    have hms2 : 0 ≤ (z129 (z12 (1 : K))).minSlope 1 :=
      z75 _ 1 0 (le_refl 0) fun m k hne => by
        rw [z53] at hne; split_ifs at hne with hd
        . obtain ⟨hm0, hge⟩ := z31 (1 : K) hne
          have h2 := z79 m
          have hnn : 0 ≤ m * (m - 1) := by
            by_cases h0 : m = 0
            . simp [h0]
            . have : 1 ≤ m := by omega
              nlinarith
          rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at hge; nlinarith
        . exact absurd rfl hne
    have hms3 : 0 ≤ (z129 (z16 (1 : K))).minSlope 1 :=
      z75 _ 1 0 (le_refl 0) fun m k hne => by
        rw [z53] at hne; split_ifs at hne with hd
        . obtain ⟨hm0, hge⟩ := z52 (1 : K) hne
          have h2 := z168 (-m)
          have hnn : 2 * (-m) ≤ (-m) * (-m + 1) := by
            by_cases h0 : m = 0
            . simp [h0]
            . have : 1 ≤ -m := by omega
              nlinarith
          rcases hd with ⟨c, hc⟩; rw [hc, mul_ediv_cancel_left _ (by decide)] at hge; nlinarith
        . exact absurd rfl hne
    have hms23 : 0 ≤ (z129 (z12 (1 : K)) * z129 (z16 (1 : K))).minSlope 1 :=
      z231 1 hms2 hms3
    rw [val_one, inv_one, val_one, z30 1 1 hms1 hms23, z30 1 1 hms2 hms3]
    have hneg_eq : z4 (1 : Kˣ) 1 (z129 (z16 (1 : K))) = z4 (1 : Kˣ) 2 (z129 (z12 (1 : K))) := by
      ext k; rw [evalZPS_coeff, evalZPS_coeff]
      let S1 := Icc (-(k : ℤ)) 0
      let S2 := Icc (0 : ℤ) (k : ℤ)
      rw [z1 1 1 _ (k : ℤ) S1, z1 1 2 _ (k : ℤ) S2]
      . refine sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
        . intro m hm; have := mem_Icc.1 hm; exact mem_Icc.2 ⟨by omega, by omega⟩
        . intro _ _ _ _ h; omega
        . intro m hm; have := mem_Icc.1 hm; exact ⟨-m, mem_Icc.2 ⟨by omega, by omega⟩, neg_neg m⟩
        . intro m _
          simp only [one_zpow, val_one, mul_one, z53, z16, flipZ_coeff, shiftZ_coeff]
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
      . intro m hm; rw [z53] at hm; split_ifs at hm with hd
        . obtain ⟨h1, h3⟩ := z31 (1 : K) hm
          have h2 := z79 m
          have hnn : 0 ≤ m * (m - 1) := by
            by_cases h0 : m = 0
            . simp [h0]
            . have : 1 ≤ m := by omega
              nlinarith
          rcases hd with ⟨b, hb⟩; rw [hb, mul_ediv_cancel_left _ (by decide)] at h3
          exact mem_Icc.2 ⟨h1, by nlinarith⟩
        . exact absurd rfl hm
      . intro m hm; rw [z53] at hm; split_ifs at hm with hd
        . obtain ⟨h1, h3⟩ := z52 (1 : K) hm
          have h2 := z168 (-m)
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
    have hE3 : ∀ m ≤ n, PowerSeries.coeff m (z4 (1 : Kˣ) 1 (z129 (z3 eulerProd))) =
        PowerSeries.coeff m (∏ j ∈ range (n + 1), (1 - X ^ (3 * (j + 1)))) := fun m hm => by
      have hf : z4 (1 : Kˣ) 1 (z129 (z3 (eulerProd (K := K)))) =
          PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) eulerProd else 0 := by
        ext k; rw [evalZPS_coeff, coeff_mk]
        classical
        rw [z1 1 1 (z129 (z3 eulerProd)) k {0}]
        . simp only [sum_singleton, mul_zero, sub_zero, z53, embedPS_coeff, val_one, zpow_zero, mul_one, true_and]
          by_cases h3 : 3 ∣ k
          . have h3z : (3 : ℤ) ∣ (k : ℤ) := by rcases h3 with ⟨c, hc⟩; exact ⟨c, by omega⟩
            rw [if_pos h3z, if_pos (ediv_nonneg (natCast_nonneg k) (by decide)), if_pos h3]
            have : ((k : ℤ) / 3).toNat = k / 3 := by omega
            rw [this]
          . have h3z : ¬ (3 : ℤ) ∣ (k : ℤ) := fun ⟨c, hc⟩ => h3 ⟨c.toNat, by omega⟩
            rw [if_neg h3z, if_neg h3]
        . intro r hr; rw [z53] at hr; split_ifs at hr with hd
          . rw [embedPS_coeff] at hr; split_ifs at hr with h
            . exact mem_singleton.2 h.1
            . exact absurd rfl hr
          . exact absurd rfl hr
      rw [hf, coeff_mk]
      have hprod : ∏ j ∈ range (n + 1), (1 - (X : PS K) ^ (3 * (j + 1))) =
          PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) (z98 (1 : K) (n + 1)) else 0 := by
        have hind : ∀ M : ℕ, ∏ j ∈ range M, (1 - (X : PS K) ^ (3 * (j + 1))) =
            PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) (z98 (1 : K) M) else 0 := fun M => by
          induction M with
          | zero =>
            ext k; simp only [range_zero, prod_empty, z98, coeff_mk, coeff_one]
            by_cases hk : k = 0
            . subst hk; simp
            . rw [if_neg hk]; by_cases h3 : 3 ∣ k
              . rw [if_pos h3, if_neg (by rcases h3 with ⟨c, hc⟩; omega)]
              . rw [if_neg h3]
          | succ M ih =>
            rw [prod_range_succ, ih, z260]
            ext k; rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mk,
              mul_comm _ (X ^ _), PowerSeries.coeff_X_pow_mul', coeff_mk]
            have hq : PowerSeries.coeff (k / 3) (z98 (1 : K) M * (1 - pC 1 * X ^ (M + 1))) =
                PowerSeries.coeff (k / 3) (z98 (1 : K) M) -
                if M + 1 ≤ k / 3 then PowerSeries.coeff (k / 3 - (M + 1)) (z98 (1 : K) M) else 0 := by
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
      . rw [<- z259, z122 (1 : K) (by omega)]
      . rfl
    have hP1 := z147 (K := K) 1 (by decide) (by decide) n
    have hP2 := z147 (K := K) 2 (by decide) (by decide) n
    have hcomb : (∏ j ∈ range (n + 1), (1 - (X : PS K) ^ (3 * (j + 1)))) *
        ((∏ j ∈ range (n + 1), (1 - X ^ (3 * j + 1))) *
          (∏ j ∈ range (n + 1), (1 - X ^ (3 * j + 2)))) =
        z98 (1 : K) (3 * (n + 1)) := by
      rw [<- Finset.prod_mul_distrib, <- Finset.prod_mul_distrib]
      unfold z98
      have htri : ∀ M : ℕ, ∏ j ∈ range M,
            ((1 - (X : PS K) ^ (3 * (j + 1))) *
              ((1 - X ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2)))) =
          ∏ j ∈ range (3 * M), (1 - pC (1 : K) * X ^ (j + 1)) := fun M => by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [prod_range_succ, ih, show 3 * (M + 1) = 3 * M + 3 by omega,
            prod_range_succ, prod_range_succ, prod_range_succ]
          simp only [map_one, one_mul, show 3 * M + 2 + 1 = 3 * (M + 1) by omega]; ring
      exact htri (n + 1)
    rw [z78]
    have hstep1 : ∑ i ∈ range (n + 1),
        PowerSeries.coeff i (z4 (1 : Kˣ) 1 (z129 (z3 eulerProd))) *
        PowerSeries.coeff (n - i) (z4 (1 : Kˣ) 1 (z129 (z12 1)) * z4 (1 : Kˣ) 2 (z129 (z12 1))) =
        PowerSeries.coeff n ((∏ j ∈ range (n + 1), (1 - X ^ (3 * (j + 1)))) *
          ((∏ j ∈ range (n + 1), (1 - X ^ (3 * j + 1))) *
            (∏ j ∈ range (n + 1), (1 - X ^ (3 * j + 2))))) := by
      rw [z78]
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := le_of_lt_succ (mem_range.1 hi)
      rw [hE3 i hi', z78, z78]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n - i := le_of_lt_succ (mem_range.1 hj)
      rw [hP1 j (by omega), hP2 (n - i - j) (by omega)]; rfl
    rw [hstep1, hcomb, <- z259, z122 (1 : K) (by omega)]
  rw [hRHS] at hpow
  apply z21; intro m k
  by_cases hm : m = 0
  . subst hm
    by_cases hk : 0 ≤ k
    . have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      rw [embedPS_coeff, if_pos ⟨rfl, hk⟩, <- hk', <- hLHS k.toNat, hpow, Int.toNat_natCast]
    . push Not at hk
      rw [embedPS_coeff, if_neg (by omega)]
      rw [z37, z44 0 1 0 0 k (|k| + 2) (by simp only [abs_zero]; omega)]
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
    rw [z37, z44 0 1 0 m k (|k| + 2) (by simp only [abs_zero]; omega)]
    refine sum_eq_zero fun r _ => by simp [hm]
lemma eu_pent_eq_eulerProd :
    (PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
    eulerProd (K := ℤ) := by
  have heul_pent : ∀ n : ℕ, PowerSeries.coeff n (eulerProd (K := ℤ)) =
      ∑ k ∈ Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if k * (3 * k + 1) / 2 = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0 := fun n => by
    have h1 := congrArg (fun f : TS ℤ => f.coeff 0 (n : ℤ)) (z171 (K := ℤ))
    rw [embedPS_coeff, if_pos ⟨rfl, natCast_nonneg n⟩, Int.toNat_natCast] at h1
    rw [<- h1]
    change (z14 0 (1 : ℤˣ) 0).coeff 0 (n : ℤ) = _
    rw [z44 0 (1 : ℤˣ) 0 0 (n : ℤ) ((n : ℤ) + 2) (by simp)]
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
noncomputable def z298 (r : ℕ) (f : PS K) : PS K :=
  PowerSeries.mk fun n => PowerSeries.coeff (5 * n + r) f
@[simp] lemma dissect5_coeff (r : ℕ) (f : PS K) (n : ℕ) :
    PowerSeries.coeff n (z298 r f) = PowerSeries.coeff (5 * n + r) f :=
  coeff_mk n _
noncomputable def z29 (k : ℕ) (hk : 0 < k) (f : TS K) : TS K where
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
    (z29 k hk f).coeff m n = if (k : ℤ) ∣ n then f.coeff m (n / (k : ℤ)) else 0 := rfl
lemma z256 (k : ℕ) (hk : 0 < k) (f g : TS K) :
    z29 k hk (f + g) = z29 k hk f + z29 k hk g := by
  apply z21; intro m n; simp only [substQTheta_coeff, add_coeff]; split_ifs <;> simp
lemma z255 (k : ℕ) (hk : 0 < k) (f g : TS K) :
    z29 k hk (f * g) = z29 k hk f * z29 k hk g := by
  classical
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply z21; intro m n
  rw [substQTheta_coeff]
  by_cases hkn : (k : ℤ) ∣ n
  . rw [if_pos hkn]
    rcases hkn with ⟨d, rfl⟩
    rw [mul_ediv_cancel_left _ (ne_of_gt hkZ)]
    have hf_supp := (z17 f g m d)
    have hsf_supp := (z17 (z29 k hk f) (z29 k hk g) m ((k : ℤ) * d))
    let P := hf_supp.toFinset ∪ (hsf_supp.toFinset.image fun p => (p.1, p.2 / (k : ℤ)))
    let Q := hsf_supp.toFinset ∪ (P.image fun p => (p.1, (k : ℤ) * p.2))
    change (mul f g).coeff m d = (mul (z29 k hk f) (z29 k hk g)).coeff m ((k : ℤ) * d)
    rw [z10 f g m d P (fun p h1 h2 =>
      mem_union_left _ ((mtf _).2 ⟨h1, h2⟩))]
    rw [z10 (z29 k hk f) (z29 k hk g) m ((k : ℤ) * d) Q (fun p h1 h2 =>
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
    have hsf := z17 (z29 k hk f) (z29 k hk g) m n
    change (0 : K) = (mul (z29 k hk f) (z29 k hk g)).coeff m n
    rw [z10 (z29 k hk f) (z29 k hk g) m n hsf.toFinset
      (fun p h1 h2 => (mtf _).2 ⟨h1, h2⟩)]
    refine (sum_eq_zero fun p _ => ?_).symm
    by_cases h1 : (k : ℤ) ∣ p.2
    . have h2 : ¬((k : ℤ) ∣ n - p.2) := by
        intro h2; apply hkn
        rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact ⟨a + b, by linarith⟩
      rw [substQTheta_coeff, substQTheta_coeff, if_neg h2, mul_zero]
    . rw [substQTheta_coeff, if_neg h1, zero_mul]
lemma z177 (k : ℕ) (hk : 0 < k) (a : PS K) :
    z29 k hk (z3 a) = z3 (z87 k a) := by
  apply z21; intro m n
  simp only [substQTheta_coeff, embedPS_coeff, psPow_coeff]
  by_cases hm : m = 0
  . subst hm; simp only [true_and]
    by_cases hn : 0 ≤ n
    . have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
      lift n to ℕ using hn
      simp only [natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Int.ofNat_dvd]
      by_cases hd : k ∣ n
      . rcases hd with ⟨m, rfl⟩
        rw [if_pos (dvd_mul_right k m), if_pos (dvd_mul_right k m), Nat.cast_mul,
          mul_ediv_cancel_left _ (ne_of_gt hkZ), if_pos (natCast_nonneg m),
          Int.toNat_natCast, Nat.mul_div_cancel_left _ hk]
      . simp [hd]
    . rw [if_neg hn]
      split_ifs with hd hpos
      . exfalso; have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
        rcases hd with ⟨d, rfl⟩
        rw [mul_ediv_cancel_left _ (ne_of_gt hkZ)] at hpos
        exact hn (mul_nonneg (le_of_lt hkZ) hpos)
      . rfl
      . rfl
  . simp [hm]
lemma z169 (k : ℕ) (hk : 0 < k) (a b : ℤ) (c : K) :
    z29 k hk (z0 a b c) = z0 a ((k : ℤ) * b) c := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply z21; intro m n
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
lemma z275 (k : ℕ) (hk : 0 < k) (c : K) :
    z29 k hk (C c) = C c := by
  simpa [C] using z169 k hk 0 0 c
lemma z254 (k : ℕ) (hk : 0 < k) :
    z29 k hk (1 : TS K) = 1 := by
  change z29 k hk (C (1 : K)) = C (1 : K)
  exact z275 k hk (1 : K)
lemma z241 (k : ℕ) (hk : 0 < k) (f : TS K) :
    z29 k hk (z100 f) = z100 (z29 k hk f) := by
  apply z21; intro m n; simp only [substQTheta_coeff, flipZ_coeff]
lemma z186 (k : ℕ) (hk : 0 < k) (r : ℤ) (f : TS K) :
    z29 k hk (z5 r f) = z5 ((k : ℤ) * r) (z29 k hk f) := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply z21; intro m n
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
noncomputable def z11 : TS K →+* TS K where
  toFun := z29 5 (by omega)
  map_one' := z254 5 (by omega)
  map_mul' := z255 5 (by omega)
  map_zero' := by apply z21; intro m n; simp [substQTheta_coeff]
  map_add' := z256 5 (by omega)
end Dissect5
def z66 (f : TS (LP ℤ)) : Prop :=
  ∀ r N : ℤ, {p : ℤ × ℤ × ℤ | 5 * p.2.1 + p.2.2 + r * p.1 ≤ N /\ (f.coeff p.1 p.2.1).coeff p.2.2 ≠ 0}.Finite
lemma z66.mono {f : TS (LP ℤ)} (hf : z66 f)
    {g : TS (LP ℤ)}
    (hsub : ∀ m k j, (g.coeff m k).coeff j ≠ 0 -> (f.coeff m k).coeff j ≠ 0) :
    z66 g := fun r N => (hf r N).subset fun _ hp => ⟨hp.1, hsub _ _ _ hp.2⟩
lemma z202 (a b j : ℤ) (c : ℤ) :
    z66 (z0 a b (AddMonoidAlgebra.single j c : LP ℤ)) := fun r N => by
  refine ({(a, b, j)} : Set (ℤ × ℤ × ℤ)).toFinite.subset ?_
  rintro ⟨m, k, l⟩ ⟨_, hne⟩
  change (if m = a /\ k = b then AddMonoidAlgebra.single j c else (0 : LP ℤ)).coeff l ≠ 0 at hne
  split_ifs at hne with h
  . simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨h.1, h.2, ?_⟩
    by_contra hlj; apply hne
    change (Finsupp.single j c) l = 0; exact Finsupp.single_eq_of_ne hlj
  . exact absurd (by simp) hne
lemma z222 (p : LP ℤ) : z66 (C p) := fun r N => by
  refine (p.coeff.support.image fun j => ((0 : ℤ), (0 : ℤ), j)).finite_toSet.subset ?_
  rintro ⟨m, k, l⟩ ⟨_, hne⟩
  change (if m = 0 /\ k = 0 then p else (0 : LP ℤ)).coeff l ≠ 0 at hne
  split_ifs at hne with h
  . simp only [mem_coe, mem_image, Finsupp.mem_support_iff]
    exact ⟨l, hne, Prod.ext h.1.symm (Prod.ext h.2.symm rfl)⟩
  . exact absurd (by simp) hne
lemma z163 {f g : TS (LP ℤ)} (hf : z66 f) (hg : z66 g) :
    z66 (f + g) := fun r N => ((hf r N).union (hg r N)).subset fun p hp => by
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
  have h1 := hnot.1 hp.1; have h2 := hnot.2 hp.1
  apply hp.2; simp [add_coeff, h1, h2]
lemma z220 {f : TS (LP ℤ)} (hf : z66 f) :
    z66 (-f) := fun r N => (hf r N).subset fun p hp => by
  refine ⟨hp.1, fun h0 => hp.2 ?_⟩
  simp [neg_coeff, h0]
lemma z66.exists_min_bound {f : TS (LP ℤ)} (hf : z66 f) (r : ℤ) :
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
lemma z22 {f g : TS (LP ℤ)} (hf : z66 f) (hg : z66 g) :
    z66 (f * g) := fun r N => by
  classical
  obtain ⟨Bf, hBf⟩ := hf.exists_min_bound r
  obtain ⟨Bg, hBg⟩ := hg.exists_min_bound r
  let Sf := (hf r (N - Bg)).toFinset
  let Sg := (hg r (N - Bf)).toFinset
  refine ((Sf ×ˢ Sg).image fun pq =>
    (pq.1.1 + pq.2.1, pq.1.2.1 + pq.2.2.1, pq.1.2.2 + pq.2.2.2)).finite_toSet.subset ?_
  rintro ⟨m, k, j⟩ ⟨hle, hne⟩
  have hsupp := z17 f g m k
  change ((mul f g).coeff m k).coeff j ≠ 0 at hne
  rw [z10 f g m k hsupp.toFinset (fun p h1 h2 => (mtf _).2 ⟨h1, h2⟩)] at hne
  have hex : ∃ p ∈ hsupp.toFinset, ((f.coeff p.1 p.2) * (g.coeff (m - p.1) (k - p.2))).coeff j ≠ 0 := by
    by_contra hall; push Not at hall; apply hne
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; exact sum_eq_zero hall
  rcases hex with ⟨⟨a, b⟩, _, hmulne⟩
  rw [AddMonoidAlgebra.coeff_mul] at hmulne
  have hex2 : ∃ j1 ∈ (f.coeff a b).coeff.support, ∃ j2 ∈ (g.coeff (m - a) (k - b)).coeff.support,
      j1 + j2 = j := by
    by_contra hall; push Not at hall; apply hmulne
    rw [Finsupp.sum]
    refine sum_eq_zero fun j1 hj1 => ?_
    rw [Finsupp.sum]
    refine sum_eq_zero fun j2 hj2 => ?_
    rw [if_neg (hall j1 hj1 j2 hj2)]
  rcases hex2 with ⟨j1, hj1, j2, hj2, hjj⟩
  have hf1 : (f.coeff a b).coeff j1 ≠ 0 := Finsupp.mem_support_iff.1 hj1
  have hg2 : (g.coeff (m - a) (k - b)).coeff j2 ≠ 0 := Finsupp.mem_support_iff.1 hj2
  have hbf := hBf a b j1 hf1
  have hbg := hBg (m - a) (k - b) j2 hg2
  have hsum_eq : (5 * b + j1 + r * a) + (5 * (k - b) + j2 + r * (m - a)) = 5 * k + j + r * m := by
    linarith
  simp only [mem_coe, mem_image, mem_product, Sf, Sg,
    mtf, Set.mem_ofPred_eq]
  refine ⟨((a, b, j1), (m - a, k - b, j2)), ⟨⟨by linarith, hf1⟩, ⟨by linarith, hg2⟩⟩, ?_⟩
  ext <;> dsimp <;> omega
noncomputable def z46 (f : TS (LP ℤ)) (hf : z66 f) : TS ℤ where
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
lemma z40 {f : TS (LP ℤ)} (hf : z66 f)
    (m n : ℤ) (S : Finset (ℤ × ℤ))
    (hS : ∀ k j, 5 * k + j = n -> (f.coeff m k).coeff j ≠ 0 -> (k, j) ∈ S) :
    (z46 f hf).coeff m n =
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
lemma z238 {f : TS (LP ℤ)} (h1 h2 : z66 f) :
    z46 f h1 = z46 f h2 := rfl
lemma z218 {f g : TS (LP ℤ)} (h : f = g)
    (hf : z66 f) (hg : z66 g) : z46 f hf = z46 g hg := by
  subst h; exact z238 hf hg
lemma z272 {f g : TS (LP ℤ)} (hf : z66 f) (hg : z66 g) :
    z46 (f + g) (z163 hf hg) = z46 f hf + z46 g hg := by
  classical
  apply z21; intro m n
  let S := ((hf 0 n).toFinset ∪ (hg 0 n).toFinset).image fun p => (p.2.1, p.2.2)
  have hSf : ∀ k j, 5 * k + j = n -> (f.coeff m k).coeff j ≠ 0 -> (k, j) ∈ S := fun k j hkj hne =>
    mem_image.2 ⟨(m, k, j), mem_union_left _ ((mtf _).2 ⟨by linarith, hne⟩), rfl⟩
  have hSg : ∀ k j, 5 * k + j = n -> (g.coeff m k).coeff j ≠ 0 -> (k, j) ∈ S := fun k j hkj hne =>
    mem_image.2 ⟨(m, k, j), mem_union_right _ ((mtf _).2 ⟨by linarith, hne⟩), rfl⟩
  rw [add_coeff, z40 hf m n S hSf, z40 hg m n S hSg,
    z40 (z163 hf hg) m n S (fun k j hkj hne => by
      by_cases h1 : (f.coeff m k).coeff j = 0
      . apply hSg k j hkj; intro h2; apply hne; simp [add_coeff, h1, h2]
      . exact hSf k j hkj h1), <- sum_add_distrib]
  refine sum_congr rfl fun kj _ => ?_
  split_ifs <;> simp [add_coeff]
lemma z296 {f : TS (LP ℤ)} (hf : z66 f) :
    z46 (-f) (z220 hf) = -z46 f hf := by
  classical
  apply z21; intro m n
  let S := (hf 0 n).toFinset.image fun p => (p.2.1, p.2.2)
  have hSf : ∀ k j, 5 * k + j = n -> (f.coeff m k).coeff j ≠ 0 -> (k, j) ∈ S := fun k j hkj hne =>
    mem_image.2 ⟨(m, k, j), (mtf _).2 ⟨by linarith, hne⟩, rfl⟩
  rw [neg_coeff, z40 hf m n S hSf,
    z40 (z220 hf) m n S (fun k j hkj hne => hSf k j hkj (by intro h0; apply hne; simp [neg_coeff, h0])),
    <- sum_neg_distrib]
  refine sum_congr rfl fun kj _ => ?_
  split_ifs <;> simp [neg_coeff]
lemma z265 (a b j c : ℤ) :
    z46 (z0 a b (AddMonoidAlgebra.single j c : LP ℤ)) (z202 a b j c) =
      z0 a (5 * b + j) c := by
  classical
  apply z21; intro m n
  rw [z40 _ m n {(b, j)} (fun k l _ hne => by
    change (if m = a /\ k = b then AddMonoidAlgebra.single j c else (0 : LP ℤ)).coeff l ≠ 0 at hne
    split_ifs at hne with h
    . have hlj : l = j := by
        by_contra hne'; apply hne; change (Finsupp.single j c) l = 0
        exact Finsupp.single_eq_of_ne hne'
      simp [h.2, hlj]
    . exact absurd (by simp) hne)]
  rw [sum_singleton]
  change (if 5 * b + j = n then (if m = a /\ b = b then AddMonoidAlgebra.single j c else (0 : LP ℤ)).coeff j else 0) =
    if m = a /\ n = 5 * b + j then c else 0
  by_cases h1 : m = a /\ n = 5 * b + j
  . rcases h1 with ⟨rfl, rfl⟩
    rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
    change (Finsupp.single j c) j = c; exact Finsupp.single_eq_same
  . rw [if_neg h1]
    split_ifs with h2 h3
    . exfalso; exact h1 ⟨h3.1, h2.symm⟩
    . simp
    . rfl
lemma z206 (a : ℤ) :
    z46 (C (((z9 ^ a : (LP ℤ)ˣ) : LP ℤ)))
      (z222 _) = z0 0 a 1 := by
  have hT : (((z9 ^ a : (LP ℤ)ˣ) : LP ℤ)) =
      AddMonoidAlgebra.single a (1 : ℤ) := by
    have : (z9 : (LP ℤ)ˣ) ^ a =
        ⟨AddMonoidAlgebra.single a 1, AddMonoidAlgebra.single (-a) 1,
          by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel]; rfl,
          by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel]; rfl⟩ := by
      induction a with
      | zero => apply Units.ext; rfl
      | succ k ih =>
        apply Units.ext
        rw [zpow_add_one, val_mul, congrArg Units.val ih]
        change AddMonoidAlgebra.single (k : ℤ) (1 : ℤ) * AddMonoidAlgebra.single 1 1 = AddMonoidAlgebra.single ((k : ℤ) + 1) 1
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
      | pred k ih =>
        apply Units.ext
        rw [zpow_sub_one, val_mul, congrArg Units.val ih]
        change AddMonoidAlgebra.single (-(k : ℤ)) (1 : ℤ) * AddMonoidAlgebra.single (-1) 1 = AddMonoidAlgebra.single (-(k : ℤ) - 1) 1
        rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl
    exact congrArg Units.val this
  have hEq : C (((z9 ^ a : (LP ℤ)ˣ) : LP ℤ)) =
      z0 0 0 (AddMonoidAlgebra.single a 1) := by rw [C, hT]
  rw [z218 hEq _ (z202 0 0 a 1), z265]; simp
lemma z80 {f g : TS (LP ℤ)} (hf : z66 f) (hg : z66 g) :
    z46 (f * g) (z22 hf hg) = z46 f hf * z46 g hg := by
  classical
  apply z21; intro m n
  obtain ⟨Bf, hBf⟩ := hf.exists_min_bound 0
  obtain ⟨Bg, hBg⟩ := hg.exists_min_bound 0
  let Sf := (hf 0 (n - Bg)).toFinset
  let Sg := (hg 0 (n - Bf)).toFinset
  let Qpairs := (Sf ×ˢ Sg).image fun pq => (pq.1.1, 5 * pq.1.2.1 + pq.1.2.2)
  have hQcover : ∀ p : ℤ × ℤ, (z46 f hf).coeff p.1 p.2 * (z46 g hg).coeff (m - p.1) (n - p.2) ≠ 0 -> p ∈ Qpairs := by
    intro ⟨a, n1⟩ hne
    have hfne : (z46 f hf).coeff a n1 ≠ 0 := left_ne_zero_of_mul hne
    have hgne : (z46 g hg).coeff (m - a) (n - n1) ≠ 0 := right_ne_zero_of_mul hne
    have hex1 : ∃ p1 ∈ (hf 0 n1).toFinset.filter (fun p => p.1 = a /\ 5 * p.2.1 + p.2.2 = n1),
        (f.coeff p1.1 p1.2.1).coeff p1.2.2 ≠ 0 := by
      by_contra h; push Not at h; exact hfne (sum_eq_zero h)
    have hex2 : ∃ p2 ∈ (hg 0 (n - n1)).toFinset.filter (fun p => p.1 = m - a /\ 5 * p.2.1 + p.2.2 = n - n1),
        (g.coeff p2.1 p2.2.1).coeff p2.2.2 ≠ 0 := by
      by_contra h; push Not at h; exact hgne (sum_eq_zero h)
    rcases hex1 with ⟨⟨a1, k1, j1⟩, h1, h1ne⟩
    rcases hex2 with ⟨⟨a2, k2, j2⟩, h2, h2ne⟩
    simp only [mem_filter] at h1 h2
    rcases h1.2 with ⟨rfl, rfl⟩; rcases h2.2 with ⟨_, h2eq⟩
    have h1b := hBf a1 k1 j1 h1ne; have h2b := hBg a2 k2 j2 h2ne
    simp only [zero_mul, add_zero] at h1b h2b
    refine mem_image.2 ⟨((a1, k1, j1), (a2, k2, j2)), mem_product.2 ⟨?_, ?_⟩, rfl⟩
    . exact (mtf _).2 ⟨by linarith, h1ne⟩
    . exact (mtf _).2 ⟨by linarith, h2ne⟩
  change (z46 (f * g) (z22 hf hg)).coeff m n = (mul (z46 f hf) (z46 g hg)).coeff m n
  rw [z10 (z46 f hf) (z46 g hg) m n Qpairs (fun p h1 h2 => hQcover p (mul_ne_zero h1 h2))]
  have hRHS : ∑ p ∈ Qpairs, (z46 f hf).coeff p.1 p.2 * (z46 g hg).coeff (m - p.1) (n - p.2) =
      ∑ pq ∈ Sf ×ˢ Sg,
        if pq.1.1 + pq.2.1 = m /\ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
        then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2
        else 0 := by
    have hstep : ∀ p ∈ Qpairs,
        (z46 f hf).coeff p.1 p.2 * (z46 g hg).coeff (m - p.1) (n - p.2) =
        ∑ pq ∈ (Sf ×ˢ Sg).filter (fun pq => pq.1.1 = p.1 /\ 5 * pq.1.2.1 + pq.1.2.2 = p.2),
          if pq.1.1 + pq.2.1 = m /\ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
          then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2
          else 0 := by
      intro ⟨a, n1⟩ hp
      have hn1_le : n1 ≤ n - Bg := by
        rcases mem_image.1 hp with ⟨⟨p1, p2⟩, hp12, heq⟩
        simp only [mem_product, Sf, mtf, Set.mem_ofPred_eq] at hp12
        simp only [Prod.mk.injEq] at heq
        linarith [hp12.1.1]
      have hn2_le : n - n1 ≤ n - Bf := by
        rcases mem_image.1 hp with ⟨⟨p1, p2⟩, hp12, heq⟩
        simp only [mem_product, Sf, mtf, Set.mem_ofPred_eq] at hp12
        simp only [Prod.mk.injEq] at heq
        have := hBf p1.1 p1.2.1 p1.2.2 hp12.1.2
        simp only [zero_mul, add_zero] at this
        linarith
      rw [z40 hf a n1 (Sf.image fun q => (q.2.1, q.2.2)) (fun k j hkj hne =>
        mem_image.2 ⟨(a, k, j), (mtf _).2 ⟨by linarith, hne⟩, rfl⟩)]
      rw [z40 hg (m - a) (n - n1) (Sg.image fun q => (q.2.1, q.2.2)) (fun k j hkj hne =>
        mem_image.2 ⟨(m - a, k, j), (mtf _).2 ⟨by linarith, hne⟩, rfl⟩)]
      have hf_eq : (∑ kj ∈ Sf.image fun q => (q.2.1, q.2.2), if 5 * kj.1 + kj.2 = n1 then (f.coeff a kj.1).coeff kj.2 else 0) =
          ∑ p1 ∈ Sf.filter (fun q => q.1 = a /\ 5 * q.2.1 + q.2.2 = n1), (f.coeff p1.1 p1.2.1).coeff p1.2.2 := by
        rw [<- Finset.sum_filter]
        refine (Finset.sum_bij_ne_zero (fun p1 _ _ => (p1.2.1, p1.2.2)) ?_ ?_ ?_ ?_).symm
        . intro p1 hp1 hne; simp only [mem_filter] at hp1 ⊢
          exact ⟨mem_image.2 ⟨p1, hp1.1, rfl⟩, hp1.2.2⟩
        . intro p1 hp1 _ p2 hp2 _ heq; simp only [mem_filter] at hp1 hp2
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (Prod.ext heq.1 heq.2)
        . intro kj hkj hne; simp only [mem_filter] at hkj
          refine ⟨(a, kj.1, kj.2), ?_, hne, rfl⟩
          simp only [mem_filter, Sf, mtf]
          exact ⟨⟨by change 5 * kj.1 + kj.2 + 0 * a ≤ n - Bg; linarith [hkj.2], hne⟩, trivial, hkj.2⟩
        . intro p1 hp1 _; simp only [mem_filter] at hp1; rw [hp1.2.1]
      have hg_eq : (∑ kj ∈ Sg.image fun q => (q.2.1, q.2.2), if 5 * kj.1 + kj.2 = n - n1 then (g.coeff (m - a) kj.1).coeff kj.2 else 0) =
          ∑ p2 ∈ Sg.filter (fun q => q.1 = m - a /\ 5 * q.2.1 + q.2.2 = n - n1), (g.coeff p2.1 p2.2.1).coeff p2.2.2 := by
        rw [<- Finset.sum_filter]
        refine (Finset.sum_bij_ne_zero (fun p2 _ _ => (p2.2.1, p2.2.2)) ?_ ?_ ?_ ?_).symm
        . intro p2 hp2 hne; simp only [mem_filter] at hp2 ⊢
          exact ⟨mem_image.2 ⟨p2, hp2.1, rfl⟩, hp2.2.2⟩
        . intro p1 hp1 _ p2 hp2 _ heq; simp only [mem_filter] at hp1 hp2
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (Prod.ext heq.1 heq.2)
        . intro kj hkj hne; simp only [mem_filter] at hkj
          refine ⟨(m - a, kj.1, kj.2), ?_, hne, rfl⟩
          simp only [mem_filter, Sg, mtf]
          exact ⟨⟨by change 5 * kj.1 + kj.2 + 0 * (m - a) ≤ n - Bf; linarith [hkj.2], hne⟩, trivial, hkj.2⟩
        . intro p2 hp2 _; simp only [mem_filter] at hp2; rw [hp2.2.1]
      rw [hf_eq, hg_eq, Finset.sum_mul_sum, <- Finset.sum_product', <- Finset.sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext ⟨p1, p2⟩
      simp only [mem_product, mem_filter]
      constructor
      . rintro ⟨⟨hp1, ha1, hn1'⟩, ⟨hp2, ha2, hn2'⟩⟩
        exact ⟨⟨⟨hp1, hp2⟩, ha1, hn1'⟩, by omega, by linarith⟩
      . rintro ⟨⟨⟨hp1, hp2⟩, ha1, hn1'⟩, hma, hmn⟩
        exact ⟨⟨hp1, ha1, hn1'⟩, ⟨hp2, by omega, by linarith⟩⟩
    rw [sum_congr rfl hstep]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Sf ×ˢ Sg) (t := Qpairs)
      (g := fun pq => (pq.1.1, 5 * pq.1.2.1 + pq.1.2.2))
      (fun pq hpq => mem_image.2 ⟨pq, hpq, rfl⟩)
      (f := fun pq => if pq.1.1 + pq.2.1 = m /\ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
        then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2 else 0)
    simpa only [Prod.ext_iff] using hfib
  rw [hRHS]
  let Skj := (Sf ×ˢ Sg).image fun pq => (pq.1.2.1 + pq.2.2.1, pq.1.2.2 + pq.2.2.2)
  rw [z40 (z22 hf hg) m n Skj (fun k j hkj hne => by
    have hsupp := z17 f g m k
    change ((mul f g).coeff m k).coeff j ≠ 0 at hne
    rw [z10 f g m k hsupp.toFinset (fun p h1 h2 => (mtf _).2 ⟨h1, h2⟩)] at hne
    have hex : ∃ p ∈ hsupp.toFinset, ((f.coeff p.1 p.2) * (g.coeff (m - p.1) (k - p.2))).coeff j ≠ 0 := by
      by_contra hall; push Not at hall; apply hne
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; exact sum_eq_zero hall
    rcases hex with ⟨⟨a, b⟩, _, hmulne⟩
    rw [AddMonoidAlgebra.coeff_mul] at hmulne
    have hex2 : ∃ j1 ∈ (f.coeff a b).coeff.support, ∃ j2 ∈ (g.coeff (m - a) (k - b)).coeff.support, j1 + j2 = j := by
      by_contra hall; push Not at hall; apply hmulne
      rw [Finsupp.sum]
      refine sum_eq_zero fun j1 hj1 => ?_
      rw [Finsupp.sum]
      refine sum_eq_zero fun j2 hj2 => ?_
      rw [if_neg (hall j1 hj1 j2 hj2)]
    rcases hex2 with ⟨j1, hj1, j2, hj2, hjj⟩
    have hf1 := Finsupp.mem_support_iff.1 hj1
    have hg2 := Finsupp.mem_support_iff.1 hj2
    have h1b := hBf a b j1 hf1; have h2b := hBg (m - a) (k - b) j2 hg2
    simp only [zero_mul, add_zero] at h1b h2b
    refine mem_image.2 ⟨((a, b, j1), (m - a, k - b, j2)), mem_product.2 ⟨?_, ?_⟩, ?_⟩
    . exact (mtf _).2 ⟨by linarith, hf1⟩
    . exact (mtf _).2 ⟨by linarith, hg2⟩
    . ext <;> dsimp <;> omega)]
  rw [<- Finset.sum_fiberwise_of_maps_to (s := Sf ×ˢ Sg) (t := Skj)
    (g := fun pq => (pq.1.2.1 + pq.2.2.1, pq.1.2.2 + pq.2.2.2))
    (fun pq hpq => mem_image.2 ⟨pq, hpq, rfl⟩)]
  refine sum_congr rfl fun ⟨k, j⟩ _ => ?_
  by_cases hkj : 5 * k + j = n
  . rw [if_pos hkj]
    let Pab := (z17 f g m k).toFinset ∪ (Sf.image fun q => (q.1, q.2.1))
    change ((mul f g).coeff m k).coeff j = _
    rw [z10 f g m k Pab (fun p h1 h2 => mem_union_left _ ((mtf _).2 ⟨h1, h2⟩))]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ Pab,
        ((f.coeff p.1 p.2) * (g.coeff (m - p.1) (k - p.2))).coeff j =
        ∑ pq ∈ ((Sf ×ˢ Sg).filter (fun pq => pq.1.2.1 + pq.2.2.1 = k /\ pq.1.2.2 + pq.2.2.2 = j)).filter
          (fun pq => pq.1.1 = p.1 /\ pq.1.2.1 = p.2),
          if pq.1.1 + pq.2.1 = m /\ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
          then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2
          else 0 := by
      intro ⟨a, b⟩ _
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      have hLHS : ∑ j1 ∈ (f.coeff a b).coeff.support,
          ((g.coeff (m - a) (k - b)).coeff.sum fun j2 c2 =>
            if j1 + j2 = j then (f.coeff a b).coeff j1 * c2 else 0) =
          ∑ j1 ∈ (f.coeff a b).coeff.support,
            (f.coeff a b).coeff j1 * (g.coeff (m - a) (k - b)).coeff (j - j1) := by
        refine sum_congr rfl fun j1 _ => ?_
        rw [Finsupp.sum]
        by_cases hmem : j - j1 ∈ (g.coeff (m - a) (k - b)).coeff.support
        . rw [sum_eq_single (j - j1)]
          . rw [if_pos (by omega)]
          . intro j2 _ hne; rw [if_neg (by omega)]
          . intro habs; exact absurd hmem habs
        . have hg0 : (g.coeff (m - a) (k - b)).coeff (j - j1) = 0 :=
            Finsupp.notMem_support_iff.1 hmem
          rw [hg0, mul_zero]
          refine sum_eq_zero fun j2 hj2 => ?_
          rw [if_neg]
          intro heq; apply hmem; have : j2 = j - j1 := by omega
          exact this ▸ hj2
      rw [hLHS]
      rw [<- Finset.sum_filter]
      refine Finset.sum_bij_ne_zero (fun j1 _ _ => ((a, b, j1), (m - a, k - b, j - j1))) ?_ ?_ ?_ ?_
      . intro j1 hj1 hne
        have hf1 : (f.coeff a b).coeff j1 ≠ 0 := left_ne_zero_of_mul hne
        have hg2 : (g.coeff (m - a) (k - b)).coeff (j - j1) ≠ 0 := right_ne_zero_of_mul hne
        have h1b := hBf a b j1 hf1; have h2b := hBg (m - a) (k - b) (j - j1) hg2
        simp only [zero_mul, add_zero] at h1b h2b
        simp only [mem_filter, mem_product, Sf, Sg, mtf, Set.mem_ofPred_eq]
        refine ⟨⟨⟨⟨⟨by linarith, hf1⟩, ⟨by linarith, hg2⟩⟩, by omega, by omega⟩, trivial, trivial⟩, by omega, by omega⟩
      . intro j1 _ _ j2 _ _ heq
        simp only [Prod.mk.injEq] at heq; exact heq.1.2.2
      . intro ⟨⟨a1, k1, j1⟩, ⟨a2, k2, j2⟩⟩ hmem hne
        simp only [mem_filter, mem_product] at hmem
        rcases hmem with ⟨⟨⟨_, hk12, hj12⟩, ha1, hk1⟩, ham, _⟩
        subst ha1; subst hk1
        have ha2 : a2 = m - a1 := by omega
        have hk2 : k2 = k - k1 := by omega
        have hj2 : j2 = j - j1 := by omega
        subst ha2; subst hk2; subst hj2
        refine ⟨j1, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hne), hne, rfl⟩
      . intro _ _ _; rfl
    rw [sum_congr rfl hterm]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Sf ×ˢ Sg).filter (fun pq => pq.1.2.1 + pq.2.2.1 = k /\ pq.1.2.2 + pq.2.2.2 = j))
      (t := Pab) (g := fun pq => (pq.1.1, pq.1.2.1))
      (fun pq hpq => by
        simp only [mem_filter, mem_product] at hpq
        exact mem_union_right _ (mem_image.2 ⟨pq.1, hpq.1.1, rfl⟩))
      (f := fun pq => if pq.1.1 + pq.2.1 = m /\ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
        then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2 else 0)
    simpa only [Prod.ext_iff] using hfib
  . rw [if_neg hkj]
    refine (sum_eq_zero fun pq hpq => ?_).symm
    simp only [mem_filter, Prod.mk.injEq] at hpq
    rw [if_neg]; rintro ⟨_, heq⟩
    rw [hpq.2.1, hpq.2.2] at heq; exact hkj heq
private lemma z223 (c : ℤ) :
    Int.castRingHom (LP ℤ) c = AddMonoidAlgebra.single (0 : ℤ) c := by
  change (c : LP ℤ) = AddMonoidAlgebra.single (0 : ℤ) c
  rw [show (AddMonoidAlgebra.single (0 : ℤ) c : LP ℤ) =
      c • (1 : LP ℤ) by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
    zsmul_eq_mul, mul_one]
lemma z155 (a : ℤ) :
    (((z9 ^ a : (LP ℤ)ˣ) : LP ℤ)) =
      AddMonoidAlgebra.single a (1 : ℤ) := by
  have : (z9 : (LP ℤ)ˣ) ^ a =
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
private lemma z61 (a c j : ℤ) :
    ((((z9 ^ a : (LP ℤ)ˣ) : LP ℤ) *
      Int.castRingHom (LP ℤ) c)).coeff j =
      if j = a then c else 0 := by
  rw [z155, z223,
    AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  change (Finsupp.single a c) j = _
  rw [Finsupp.single_apply]
  by_cases h : a = j
  . subst h; simp
  . rw [if_neg h, if_neg (Ne.symm h)]
lemma z194 {K : Type*} [CommRing K] (f : TS K) :
    z45 (1 : Kˣ) f = f := by
  apply z21; intro m n; simp [scaleZ_coeff]
lemma z77 (a : ℤ) (f : TS ℤ) :
    z66 (z45 (z9 ^ a) (z15 (Int.castRingHom (LP ℤ)) f)) := fun r N => by
  classical
  let q_lo : ℤ := (r + a) / 5 - 1
  let q_hi : ℤ := (r + a) / 5 + 1
  let M : ℤ := N / 5 + 1
  let S1 := (f.finite_below q_lo M).toFinset.image fun p => (p.1, p.2, a * p.1)
  let S2 := (f.finite_below q_hi M).toFinset.image fun p => (p.1, p.2, a * p.1)
  refine (S1 ∪ S2).finite_toSet.subset ?_
  rintro ⟨m, k, j⟩ ⟨hle, hne⟩
  dsimp only at hle hne
  rw [scaleZ_coeff, z34, <- zpow_mul, z61] at hne
  have hja : j = a * m := by by_contra h; exact hne (if_neg h)
  rw [if_pos hja] at hne
  have hlo : 5 * q_lo ≤ r + a := by omega
  have hhi : r + a ≤ 5 * q_hi := by omega
  have hM : N < 5 * M := by omega
  simp only [mem_coe, Finset.mem_union, S1, S2, mem_image, mtf]
  by_cases hm : 0 ≤ m
  . left; refine ⟨(m, k), ⟨?_, hne⟩, by simp [hja]⟩
    change k + q_lo * m ≤ M
    have : 5 * (k + q_lo * m) < 5 * M := by nlinarith
    omega
  . right; refine ⟨(m, k), ⟨?_, hne⟩, by simp [hja]⟩
    change k + q_hi * m ≤ M
    have : 5 * (k + q_hi * m) < 5 * M := by nlinarith
    omega
lemma z118 (a : ℤ) (f : TS ℤ) :
    z46 (z45 (z9 ^ a) (z15 (Int.castRingHom (LP ℤ)) f))
      (z77 a f) = z5 a (z11 f) := by
  classical
  apply z21; intro m n
  rw [z40 _ m n {((n - a * m) / 5, a * m)} (fun k j hkj hne => by
    rw [scaleZ_coeff, z34, <- zpow_mul, z61] at hne
    have hja : j = a * m := by by_contra h; exact hne (if_neg h)
    simp only [mem_singleton, Prod.mk.injEq]
    exact ⟨by omega, hja⟩)]
  rw [sum_singleton, scaleZ_coeff, z34, <- zpow_mul, z61,
    if_pos rfl, shiftZ_coeff]
  change (if 5 * ((n - a * m) / 5) + a * m = n then f.coeff m ((n - a * m) / 5) else 0) =
    if (5 : ℤ) ∣ n - a * m then f.coeff m ((n - a * m) / 5) else 0
  have hiff : 5 * ((n - a * m) / 5) + a * m = n ↔ (5 : ℤ) ∣ n - a * m := by
    constructor
    . intro h; exact ⟨(n - a * m) / 5, by linarith⟩
    . rintro ⟨d, hd⟩; rw [hd, mul_ediv_cancel_left _ (by norm_num)]; linarith
  by_cases hd : (5 : ℤ) ∣ n - a * m
  . rw [if_pos (hiff.2 hd), if_pos hd]
  . rw [if_neg (fun h => hd (hiff.1 h)), if_neg hd]
lemma z153 (p : PS ℤ) :
    z66 (z3 (pF (Int.castRingHom (LP ℤ)) p)) := by
  have hEq : z3 (pF (Int.castRingHom (LP ℤ)) p) =
      z45 (z9 ^ (0 : ℤ)) (z15 (Int.castRingHom (LP ℤ)) (z3 p)) := by
    rw [zpow_zero, z194, z165]
  rw [hEq]; exact z77 0 (z3 p)
lemma z224 (p : PS ℤ) :
    z46 (z3 (pF (Int.castRingHom (LP ℤ)) p))
      (z153 p) = z3 (z87 5 p) := by
  have hEq : z3 (pF (Int.castRingHom (LP ℤ)) p) =
      z45 (z9 ^ (0 : ℤ)) (z15 (Int.castRingHom (LP ℤ)) (z3 p)) := by
    rw [zpow_zero, z194, z165]
  rw [z218 hEq _ (z77 0 (z3 p)), z118, z178]
  exact z177 5 (by omega) p
lemma z73 (d : ℤ) (f : TS ℤ)
    (_hf0 : ∀ m k, f.coeff m k ≠ 0 -> 0 ≤ k) :
    z66 (z3 (z4 (z9 ^ d) 0 (z15 (Int.castRingHom (LP ℤ)) f))) := fun r N => by
  classical
  let q_lo : ℤ := d / 5 - 1
  let q_hi : ℤ := d / 5 + 1
  let M : ℤ := N / 5 + 1
  let S1 := (f.finite_below q_lo M).toFinset.image fun p => ((0 : ℤ), p.2, d * p.1)
  let S2 := (f.finite_below q_hi M).toFinset.image fun p => ((0 : ℤ), p.2, d * p.1)
  refine (S1 ∪ S2).finite_toSet.subset ?_
  rintro ⟨m, k, j⟩ ⟨hle, hne⟩
  dsimp only at hle hne
  rw [embedPS_coeff] at hne
  have hmk : m = 0 /\ 0 ≤ k := by by_contra h; exact hne (by rw [if_neg h]; rfl)
  rcases hmk with ⟨rfl, hk0⟩
  rw [if_pos ⟨rfl, hk0⟩, evalZPS_coeff, Int.toNat_of_nonneg hk0] at hne
  let Sm := ((z15 (Int.castRingHom (LP ℤ)) f).finite_below 0 k).toFinset.image Prod.fst
  rw [z1 (z9 ^ d) 0 _ k Sm (fun x hx =>
    mem_image.2 ⟨(x, k), (mtf _).2 ⟨by simp, by simpa using hx⟩, rfl⟩)] at hne
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  have hex : ∃ x ∈ Sm, ((z15 (Int.castRingHom (LP ℤ)) f).coeff x (k - 0 * x) *
      ((((z9 ^ d) ^ x : (LP ℤ)ˣ) : LP ℤ))).coeff j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
  rcases hex with ⟨x, _, hxne⟩
  rw [zero_mul, sub_zero, z34, mul_comm, <- zpow_mul, z61] at hxne
  have hjd : j = d * x := by by_contra h; exact hxne (if_neg h)
  rw [if_pos hjd] at hxne
  have hlo : 5 * q_lo ≤ d := by omega
  have hhi : d ≤ 5 * q_hi := by omega
  have hM : N < 5 * M := by omega
  simp only [mem_coe, Finset.mem_union, S1, S2, mem_image, mtf]
  by_cases hx : 0 ≤ x
  . left; refine ⟨(x, k), ⟨?_, hxne⟩, by simp [hjd]⟩
    change k + q_lo * x ≤ M
    have : 5 * (k + q_lo * x) < 5 * M := by nlinarith
    omega
  . right; refine ⟨(x, k), ⟨?_, hxne⟩, by simp [hjd]⟩
    change k + q_hi * x ≤ M
    have : 5 * (k + q_hi * x) < 5 * M := by nlinarith
    omega
lemma z173 (d : ℤ) (f : TS ℤ)
    (hf0 : ∀ m k, f.coeff m k ≠ 0 -> 0 ≤ k) (m n : ℤ) :
    (z46 (z3 (z4 (z9 ^ d) 0 (z15 (Int.castRingHom (LP ℤ)) f)))
      (z73 d f hf0)).coeff m n =
      if m = 0 then z2 (1 : ℤˣ) d (z11 f) n else 0 := by
  classical
  by_cases hm : m = 0
  . subst hm; rw [if_pos rfl]
    let Sf := ((z11 f).finite_below d n).toFinset
    let Sm := Sf.image Prod.fst
    rw [z1 (1 : ℤˣ) d (z11 f) n Sm (fun x hx =>
      mem_image.2 ⟨(x, n - d * x), (mtf _).2 ⟨by dsimp; omega, hx⟩, rfl⟩)]
    let Skj := Sm.image fun x => ((n - d * x) / 5, d * x)
    rw [z40 _ 0 n Skj (fun k j hkj hne => by
      rw [embedPS_coeff] at hne
      have hk0 : 0 ≤ k := by by_contra h; exact hne (by rw [if_neg (by tauto)]; rfl)
      rw [if_pos ⟨rfl, hk0⟩, evalZPS_coeff, Int.toNat_of_nonneg hk0] at hne
      let Sm0 := ((z15 (Int.castRingHom (LP ℤ)) f).finite_below 0 k).toFinset.image Prod.fst
      rw [z1 (z9 ^ d) 0 _ k Sm0 (fun x hx =>
        mem_image.2 ⟨(x, k), (mtf _).2 ⟨by simp, by simpa using hx⟩, rfl⟩),
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
      have hex : ∃ x ∈ Sm0, ((z15 (Int.castRingHom (LP ℤ)) f).coeff x (k - 0 * x) *
          ((((z9 ^ d) ^ x : (LP ℤ)ˣ) : LP ℤ))).coeff j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨x, _, hxne⟩
      rw [zero_mul, sub_zero, z34, mul_comm, <- zpow_mul, z61] at hxne
      have hjd : j = d * x := by by_contra h; exact hxne (if_neg h)
      rw [if_pos hjd] at hxne
      refine mem_image.2 ⟨x, mem_image.2 ⟨(x, 5 * k), (mtf _).2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
      . dsimp; linarith
      . change (if (5 : ℤ) ∣ 5 * k then f.coeff x ((5 * k) / 5) else 0) ≠ 0
        rw [if_pos (dvd_mul_right 5 k), mul_ediv_cancel_left _ (by norm_num)]; exact hxne
      . ext <;> dsimp <;> omega)]
    have hLHS : ∑ kj ∈ Skj, (if 5 * kj.1 + kj.2 = n then
          (z3 (z4 (z9 ^ d) 0 (z15 (Int.castRingHom (LP ℤ)) f))).coeff 0 kj.1 |>.coeff kj.2
        else 0) =
        ∑ kj ∈ Skj, ∑ x ∈ Sm,
          if 5 * kj.1 + kj.2 = n /\ kj.2 = d * x /\ 0 ≤ kj.1 then f.coeff x kj.1 else 0 := by
      refine sum_congr rfl fun ⟨k, j⟩ _ => ?_
      by_cases hkj : 5 * k + j = n
      . rw [if_pos hkj, embedPS_coeff]
        by_cases hk0 : 0 ≤ k
        . rw [if_pos ⟨rfl, hk0⟩, evalZPS_coeff, Int.toNat_of_nonneg hk0]
          let Sm' := Sm ∪ (((z15 (Int.castRingHom (LP ℤ)) f).finite_below 0 k).toFinset.image Prod.fst)
          rw [z1 (z9 ^ d) 0 _ k Sm' (fun x hx =>
            mem_union_right _ (mem_image.2 ⟨(x, k), (mtf _).2 ⟨by simp, by simpa using hx⟩, rfl⟩)),
            AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          rw [<- sum_subset (Finset.subset_union_left (s₁ := Sm))]
          . refine sum_congr rfl fun x _ => ?_
            rw [zero_mul, sub_zero, z34, mul_comm, <- zpow_mul, z61]
            by_cases hjd : j = d * x
            . rw [if_pos hjd, if_pos ⟨hkj, hjd, hk0⟩]
            . rw [if_neg hjd, if_neg (by tauto)]
          . intro x _ hxnot
            rw [zero_mul, sub_zero, z34, mul_comm, <- zpow_mul, z61]
            by_cases hjd : j = d * x
            . rw [if_pos hjd]; by_contra hfne; apply hxnot
              refine mem_image.2 ⟨(x, 5 * k), (mtf _).2 ⟨by dsimp; linarith, ?_⟩, rfl⟩
              change (if (5 : ℤ) ∣ 5 * k then f.coeff x ((5 * k) / 5) else 0) ≠ 0
              rw [if_pos (dvd_mul_right 5 k), mul_ediv_cancel_left _ (by norm_num)]; exact hfne
            . rw [if_neg hjd]
        . rw [if_neg (by tauto)]
          exact (sum_eq_zero fun x _ => by rw [if_neg (by tauto)]).symm
      . rw [if_neg hkj]
        exact (sum_eq_zero fun x _ => by rw [if_neg (by tauto)]).symm
    rw [hLHS, sum_comm]
    refine sum_congr rfl fun x hx => ?_
    simp only [one_zpow, val_one, mul_one]
    change (∑ kj ∈ Skj, if 5 * kj.1 + kj.2 = n /\ kj.2 = d * x /\ 0 ≤ kj.1 then f.coeff x kj.1 else 0) =
      if (5 : ℤ) ∣ n - d * x then f.coeff x ((n - d * x) / 5) else 0
    by_cases hd5 : (5 : ℤ) ∣ n - d * x
    . rw [if_pos hd5]
      rw [sum_eq_single ((n - d * x) / 5, d * x)]
      . have h5 : 5 * ((n - d * x) / 5) + d * x = n := by
          rcases hd5 with ⟨q, hq⟩; rw [hq, mul_ediv_cancel_left _ (by norm_num)]; linarith
        by_cases hq0 : 0 ≤ (n - d * x) / 5
        . rw [if_pos ⟨h5, rfl, hq0⟩]
        . rw [if_neg (by tauto)]; symm; by_contra hne; exact hq0 (hf0 _ _ hne)
      . intro ⟨k, j⟩ _ hne; rw [if_neg]; rintro ⟨h1, rfl, _⟩; apply hne
        exact Prod.ext (by omega) rfl
      . intro hnot; exact absurd (mem_image.2 ⟨x, hx, rfl⟩) hnot
    . rw [if_neg hd5]
      refine sum_eq_zero fun kj _ => ?_
      rw [if_neg]; rintro ⟨h1, h2, _⟩; exact hd5 ⟨kj.1, by linarith⟩
  . rw [if_neg hm]
    rw [z40 _ m n ∅ (fun k j _ hne => by
      rw [embedPS_coeff, if_neg (by tauto)] at hne; exact absurd rfl hne)]
    simp
private lemma z133 {K : Type*} [Zero K] (f : TS K) (r : ℤ)
    (h : ∀ m n, f.coeff m n ≠ 0 -> 0 ≤ n + r * m) : 0 ≤ f.minSlope r := by
  classical
  unfold ThetaSeries.minSlope
  split_ifs with hs
  . exact (Finset.le_inf'_iff hs _).2 fun p hp => h p.1 p.2 ((mtf _).1 hp).2
  . exact le_rfl
private lemma z213 {K : Type*} [CommRing K] (a : Kˣ) (s : ℤ)
    (p : PS K) (n : ℕ) :
    z2 a s (z3 p) (n : ℤ) = PowerSeries.coeff n p := by
  rw [z1 a s (z3 p) (n : ℤ) {0} (fun m hm => by
    rw [embedPS_coeff] at hm
    by_cases h0 : m = 0
    . simp [h0]
    . exact absurd (if_neg (by tauto)) hm)]
  rw [sum_singleton, mul_zero, sub_zero, zpow_zero, val_one, mul_one,
    embedPS_coeff, if_pos ⟨rfl, natCast_nonneg n⟩, Int.toNat_natCast]
private lemma z120 (m : ℤ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  rcases even_or_odd m with ⟨u, rfl⟩ | ⟨u, rfl⟩
  . rw [show (u + u) * (u + u - 1) = 2 * (u * (2 * u - 1)) by ring, mul_ediv_cancel_left _ (by norm_num)]
  . rw [show (2 * u + 1) * (2 * u + 1 - 1) = 2 * ((2 * u + 1) * u) by ring, mul_ediv_cancel_left _ (by norm_num)]
private lemma z228 (m : ℤ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  have h := z120 (m + 1)
  rw [show (m + 1) * (m + 1 - 1) = m * (m + 1) by ring] at h; exact h
noncomputable def E5Z : PS ℤ := z87 5 (eulerProd (K := ℤ))
noncomputable def P1Z : PS ℤ := z4 (1 : ℤˣ) 1 (z11 (z6 (1 : ℤˣ)))
noncomputable def P2Z : PS ℤ := z4 (1 : ℤˣ) 2 (z11 (z6 (1 : ℤˣ)))
lemma z245 : constantCoeff E5Z = 1 := by
  rw [<- coeff_zero_eq_constantCoeff, E5Z, psPow_coeff, if_pos (dvd_zero 5),
    Nat.zero_div, coeff_zero_eq_constantCoeff, z112]
lemma z244 : IsUnit E5Z :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by rw [z245]; exact isUnit_one)
lemma z164 {K : Type*} [CommRing K] (c : Kˣ) (s : ℤ) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    0 ≤ (z11 (z6 c)).minSlope s := by
  refine z133 _ _ fun m n hne => ?_
  change (if (5 : ℤ) ∣ n then (z6 c).coeff m (n / 5) else 0) ≠ 0 at hne
  have hd : (5 : ℤ) ∣ n := by by_contra h; exact hne (if_neg h)
  rw [if_pos hd] at hne
  rcases hd with ⟨k, rfl⟩
  rw [mul_ediv_cancel_left _ (by norm_num)] at hne
  have hJ : m * (m - 1) / 2 ≤ k := by
    have hmul := z17 (z12 (c : K)) (z16 ((c⁻¹ : Kˣ) : K)) m k
    have hex : ∃ p ∈ hmul.toFinset, (z12 (c : K)).coeff p.1 p.2 ≠ 0 /\
        (z16 ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (k - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; apply hne
      change (mul (z12 (c : K)) (z16 ((c⁻¹ : Kˣ) : K))).coeff m k = 0
      rw [z10 _ _ m k hmul.toFinset (fun p h1 h2 => (mtf _).2 ⟨h1, h2⟩)]
      exact sum_eq_zero fun p hp => by
        by_cases h1 : (z12 (c : K)).coeff p.1 p.2 = 0
        . simp [h1]
        . rw [hall p hp h1, mul_zero]
    rcases hex with ⟨⟨a, b⟩, _, h1, h2⟩
    have h1' : 0 ≤ a /\ a * (a - 1) / 2 ≤ b := by
      have hb0 : 0 ≤ b := by by_contra h; exact h1 (by simp [z12, h])
      rw [z12] at h1; dsimp only at h1; rw [if_pos hb0] at h1
      have hs := z28 (c : K) (b.toNat + 1) h1
      exact ⟨hs.1, hs.2.2⟩
    have h2' : m - a ≤ 0 /\ (a - m) * (a - m + 1) / 2 ≤ k - b := by
      rw [z16, flipZ_coeff, shiftZ_coeff] at h2
      have hb2 : 0 ≤ k - b - 1 * -(m - a) := by
        by_contra h; rw [z12] at h2; dsimp only at h2; rw [if_neg h] at h2; exact h2 rfl
      rw [z12] at h2; dsimp only at h2; rw [if_pos hb2] at h2
      have hs := z28 ((c⁻¹ : Kˣ) : K) ((k - b - 1 * -(m - a)).toNat + 1) h2
      have hneg : -(m - a) = a - m := by ring
      rw [hneg] at hs
      have htri : (a - m) * (a - m - 1) / 2 + (a - m) = (a - m) * (a - m + 1) / 2 := by
        have : (a - m) * (a - m - 1) + 2 * (a - m) = (a - m) * (a - m + 1) := by ring
        omega
      refine ⟨by linarith [hs.1], by linarith [hs.2.2]⟩
    set d := a - m
    have h2a := z120 a
    have h2d := z228 d
    have h2m := z120 m
    have had : 0 ≤ 2 * a * d := by nlinarith [h1'.1, h2'.1]
    have halg : m * (m - 1) + 2 * a * d = a * (a - 1) + d * (d + 1) := by dsimp [d]; ring
    linarith [h1'.2, h2'.2]
  have h2m := z120 m
  have hquad : 0 ≤ 5 * m * m + (2 * s - 5) * m := by
    rcases le_or_gt 0 m with hm | hm
    . by_cases hm0 : m = 0
      . subst hm0; norm_num
      . have : 1 ≤ m := by omega
        nlinarith
    . nlinarith
  linarith
lemma z151 (a : ℤˣ) (s : ℤ) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    E5Z * z4 a s (z11 (z6 (1 : ℤˣ))) =
      z4 a s (z11 (z33 (K := ℤ))) := by
  have hjtp := congrArg z11 (z72 (1 : ℤˣ) (K := ℤ))
  rw [map_mul, z194] at hjtp
  change z29 5 (by omega) (z3 eulerProd) * z11 (z6 1) = z11 z33 at hjtp
  rw [z177] at hjtp
  have heval := congrArg (z4 a s) hjtp
  rw [z30 a s (by
    refine z133 _ _ fun m n hne => ?_
    rw [embedPS_coeff] at hne
    by_cases h : m = 0 /\ 0 ≤ n
    . simp [h.1, h.2]
    . exact absurd (if_neg h) hne) (z164 1 s hs1 hs4)] at heval
  have hemb : z4 a s (z3 E5Z) = E5Z := by
    ext n; rw [evalZPS_coeff, z213]
  rw [show z87 5 (eulerProd (K := ℤ)) = E5Z from rfl, hemb] at heval
  exact heval
lemma z270 : E5Z * P1Z = z4 (1 : ℤˣ) 1 (z11 (z33 (K := ℤ))) :=
  z151 1 1 (by omega) (by omega)
lemma z269 : E5Z * P2Z = z4 (1 : ℤˣ) 2 (z11 (z33 (K := ℤ))) :=
  z151 1 2 (by omega) (by omega)
lemma z117 (a : ℤˣ) (s : ℤ) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (n : ℕ) :
    PowerSeries.coeff n (z4 a s (z11 (z33 (K := ℤ)))) =
      ∑ m ∈ Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (m * (m - 1) / 2) + s * m = (n : ℤ)
        then (if Even m then (1 : ℤ) else -1) * ((a ^ m : ℤˣ) : ℤ) else 0 := by
  rw [evalZPS_coeff]
  rw [z1 a s (z11 (z33 (K := ℤ))) (n : ℤ) (Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2))]
  . refine sum_congr rfl fun m _ => ?_
    change (if (5 : ℤ) ∣ (n : ℤ) - s * m then (z33 (K := ℤ)).coeff m (((n : ℤ) - s * m) / 5) else 0) * ((a ^ m : ℤˣ) : ℤ) = _
    by_cases heq : 5 * (m * (m - 1) / 2) + s * m = (n : ℤ)
    . have hd : (5 : ℤ) ∣ (n : ℤ) - s * m := ⟨m * (m - 1) / 2, by linarith⟩
      rw [if_pos hd, if_pos heq, show ((n : ℤ) - s * m) / 5 = m * (m - 1) / 2 by omega]
      simp [z33]
    . rw [if_neg heq]
      split_ifs with hd
      . have hne : ((n : ℤ) - s * m) / 5 ≠ m * (m - 1) / 2 := by
          intro h; apply heq; rcases hd with ⟨q, hq⟩
          rw [hq, mul_ediv_cancel_left _ (by norm_num)] at h; linarith
        simp [z33, hne]
      . simp
  . intro m hne
    change (if (5 : ℤ) ∣ (n : ℤ) - s * m then (z33 (K := ℤ)).coeff m (((n : ℤ) - s * m) / 5) else 0) ≠ 0 at hne
    have hd : (5 : ℤ) ∣ (n : ℤ) - s * m := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne
    have hk : ((n : ℤ) - s * m) / 5 = m * (m - 1) / 2 := by
      by_contra h; exact hne (by simp [z33, h])
    have heq : 5 * (m * (m - 1) / 2) + s * m = (n : ℤ) := by
      rcases hd with ⟨q, hq⟩; rw [hq, mul_ediv_cancel_left _ (by norm_num)] at hk; linarith
    have h2m := z120 m
    simp only [mem_Icc]
    constructor <;> nlinarith
open scoped BigOperators
lemma z276 {K : Type*} [CommRing K] (c : Kˣ) (k : ℤ) (f : TS K) :
    z45 c (z5 k f) = z5 k (z45 c f) := by
  apply z21; intro m d
  simp only [scaleZ_coeff, shiftZ_coeff]
lemma z291 {K : Type*} [CommRing K] (c : Kˣ) (n : ℤ) :
    z45 c (JDiv (1 : Kˣ) n) = JDiv c n := by
  unfold JDiv
  rw [z195, z121, z276, z247]
  simp only [one_zpow, val_one, mul_comm]
  rw [one_mul]
private lemma mapTheta_shiftZ' {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (k : ℤ) (f : TS K) :
    z15 φ (z5 k f) = z5 k (z15 φ f) := by
  apply z21; intro m d; simp only [z34, shiftZ_coeff]
lemma z267 {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) :
    z15 φ (z62 (1 : Kˣ)) = z62 (1 : Lˣ) := by
  have h1 := congrArg (z110 φ) (z39 (1 : Kˣ))
  rw [map_mul, map_sub, map_one] at h1
  change (1 - z15 φ (z0 1 0 (1 : K))) * z15 φ (z62 (1 : Kˣ)) =
    z15 φ (z6 (1 : Kˣ)) at h1
  rw [z93, map_one, z159, map_one] at h1
  have h2 := z39 (1 : Lˣ)
  rw [val_one] at h2
  have hdiff : (1 - z0 1 0 (1 : L)) * (z15 φ (z62 (1 : Kˣ)) - z62 (1 : Lˣ)) = 0 := by
    rw [mul_sub, h1, h2, sub_self]
  exact sub_eq_zero.1 (z63 (a := 1) (b := 0) (by norm_num) (1 : L) hdiff)
lemma z279 {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (n : ℤ) :
    z15 φ (JDiv (1 : Kˣ) n) = JDiv (1 : Lˣ) n := by
  unfold JDiv
  simp only [one_zpow, val_one, mul_one]
  change z110 φ (z0 n (n * (n - 1) / 2) (if Even n then (1 : K) else -1) *
    z5 n (z62 (1 : Kˣ))) = _
  rw [map_mul]
  change z15 φ (z0 n (n * (n - 1) / 2) _) * z15 φ (z5 n (z62 (1 : Kˣ))) = _
  rw [z93, mapTheta_shiftZ', z267]
  by_cases h : Even n <;> simp [h]
private lemma z111 (n e1 e2 c j : ℤ) :
    ((if Even n then (1 : LP ℤ) else -1) *
      (((z9 ^ e1 : (LP ℤ)ˣ) : LP ℤ)) *
      (LaurentPolynomial.T e2 * (c : LP ℤ))).coeff j =
    if e1 + e2 = j then (if Even n then (1 : ℤ) else -1) * c else 0 := by
  rw [z155]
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
lemma z182 (a n m k : ℤ) :
    (JDiv (z9 ^ a) n).coeff m k =
      LaurentPolynomial.T (a * m) * ((JDiv (1 : ℤˣ) n).coeff m k : LP ℤ) := by
  let φ : ℤ →+* LP ℤ := Int.castRingHom (LP ℤ)
  rw [<- z291 (z9 ^ a) n, <- z279 φ n, scaleZ_coeff, z34]
  change (((z9 ^ a) ^ m : (LP ℤ)ˣ) : LP ℤ) * _ = _
  rw [<- zpow_mul, z155]; rfl
private lemma z104 {K : Type*} [CommRing K] (c : Kˣ) (n m k : ℤ)
    (h : (JDiv c n).coeff m k ≠ 0) : m * m - n ≤ 2 * k := by
  have hsq := z96 c n m k h
  linarith
private lemma two_mul_pent_div' (n : ℤ) : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  rcases even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
  . have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
    rw [this, mul_ediv_cancel_left _ (by norm_num)]
  . have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
    rw [this, mul_ediv_cancel_left _ (by norm_num)]
lemma z51 (a u : ℤ) :
    z66 (z42 (z9 ^ a) (z9 ^ u) 1) := by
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
  have hst : (z42 (z9 ^ a) (z9 ^ u) 1).coeff m k =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : LP ℤ) else -1) *
          (((z9 ^ u) ^ n : (LP ℤ)ˣ) : LP ℤ) *
          (JDiv (z9 ^ a) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) := rfl
  rw [hst, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  have hex : ∃ n ∈ Icc (-B) B,
      (((if Even n then (1 : LP ℤ) else -1) *
          (((z9 ^ u) ^ n : (LP ℤ)ˣ) : LP ℤ) *
          (JDiv (z9 ^ a) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n))).coeff j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
  rcases hex with ⟨n, _, hn⟩
  rw [z182 a n m (k - n * (3 * n + 1) / 2 - 1 * n), <- zpow_mul, z111] at hn
  have hj_eq : j = u * n + a * m := by
    by_contra hne'; exact hn (if_neg (Ne.symm hne'))
  rw [if_pos hj_eq.symm] at hn
  have hjdiv_ne : (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 := by
    intro h0; exact hn (by rw [h0, mul_zero])
  have hsq := z104 (1 : ℤˣ) n m (k - n * (3 * n + 1) / 2 - 1 * n) hjdiv_ne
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
lemma z142 (a u m d B : ℤ) (hB : |d| + |a| + |u| + 10 ≤ B) :
    (z46 (z42 (z9 ^ a) (z9 ^ u) 1) (z51 a u)).coeff m d =
      ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : ℤ) else -1) *
          (z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m (d - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) := by
  let K : ℤ := |d| + (|u| + |a| + 20) * (B + |m| + 2) + 3 * B * B + 20
  have hK_pos : 0 ≤ K := by
    have hB0 : 0 ≤ B := by linarith [abs_nonneg d, abs_nonneg a, abs_nonneg u]
    dsimp [K]
    nlinarith [abs_nonneg d, abs_nonneg u, abs_nonneg a, abs_nonneg m, mul_self_nonneg B]
  have hn_bound : ∀ k n : ℤ,
      (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) ≠ 0 ->
      5 * k + u * n + a * m = d -> |n| ≤ B /\ |k| ≤ K := fun k n hnz h5 => by
    have hsq := z104 (1 : ℤˣ) n m (k - n * (3 * n + 1) / 2 - 1 * n) hnz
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
  rw [z40 (z51 a u) m d
    ((Icc (-K) K).image fun k => (k, d - 5 * k)) (fun k j hkj hne => by
      have hj_def : j = d - 5 * k := by omega
      subst hj_def
      let B' : ℤ := |k| + |(1 : ℤ)| + 2
      have hst : (z42 (z9 ^ a) (z9 ^ u) 1).coeff m k =
          ∑ n ∈ Icc (-B') B',
            (if Even n then (1 : LP ℤ) else -1) *
              (((z9 ^ u) ^ n : (LP ℤ)ˣ) : LP ℤ) *
              (JDiv (z9 ^ a) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n) := rfl
      rw [hst, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
      have hex : ∃ n ∈ Icc (-B') B',
          (((if Even n then (1 : LP ℤ) else -1) *
              (((z9 ^ u) ^ n : (LP ℤ)ˣ) : LP ℤ) *
              (JDiv (z9 ^ a) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n))).coeff (d - 5 * k) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
      rcases hex with ⟨n, _, hn⟩
      rw [z182, <- zpow_mul, z111] at hn
      have h5 : 5 * k + u * n + a * m = d := by
        by_contra hne'; exact hn (if_neg (by omega))
      rw [if_pos (by omega)] at hn
      exact mem_image.2 ⟨k, mem_Icc.2 (abs_le.1 (hn_bound k n (fun h0 => hn (by rw [h0, mul_zero])) h5).2), rfl⟩),
    sum_image (by intro x _ y _ h; exact congrArg Prod.fst h)]
  have hclean : ∑ k ∈ Icc (-K) K,
        (if 5 * k + (d - 5 * k) = d then ((z42 (z9 ^ a) (z9 ^ u) 1).coeff m k).coeff (d - 5 * k) else 0) =
      ∑ k ∈ Icc (-K) K, ((z42 (z9 ^ a) (z9 ^ u) 1).coeff m k).coeff (d - 5 * k) :=
    sum_congr rfl fun k _ => if_pos (by ring)
  rw [hclean]
  let B2 : ℤ := K + B + 5
  have hB0 : 0 ≤ B := by linarith [abs_nonneg d, abs_nonneg a, abs_nonneg u]
  have hstep1 : ∀ k ∈ Icc (-K) K,
      ((z42 (z9 ^ a) (z9 ^ u) 1).coeff m k).coeff (d - 5 * k) =
      ∑ n ∈ Icc (-B2) B2,
        if u * n + a * m = d - 5 * k then
          (if Even n then (1 : ℤ) else -1) * (JDiv (1 : ℤˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 1 * n)
        else 0 := fun k hk => by
    have hk_abs : |k| ≤ K := abs_le.2 (mem_Icc.1 hk)
    rw [z113 (z9 ^ a) (z9 ^ u) 1 m k B2 (by dsimp [B2]; norm_num; linarith),
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl fun n _ => ?_
    rw [z182, <- zpow_mul, z111]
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
private lemma evalZCoeff_monomial_mul' (a d : ℤ) (F : TS ℤ) (q : ℤ) :
    z2 (1 : ℤˣ) 0 (z0 a d (1 : ℤ) * F) q = z2 (1 : ℤˣ) 0 F (q - d) := by
  classical
  let S1 := ((z0 a d (1 : ℤ) * F).finite_below 0 q).toFinset.image Prod.fst
  let S2 := (F.finite_below 0 (q - d)).toFinset.image Prod.fst
  let S := S2 ∪ S1.image (· - a)
  rw [z1 (1 : ℤˣ) 0 (z0 a d 1 * F) q (S.image (· + a)) (fun m hm =>
    mem_image.2 ⟨m - a, mem_union_right _ (mem_image.2 ⟨m,
      mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩, rfl⟩), sub_add_cancel m a⟩),
    z1 (1 : ℤˣ) 0 F (q - d) S (fun m hm =>
    mem_union_left _ (mem_image.2 ⟨(m, q - d),
      (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩)),
    sum_image (by intro x _ y _ h; dsimp at h; omega)]
  refine sum_congr rfl fun m _ => ?_
  simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, monomial_mul_coeff, add_sub_cancel_right, one_mul]
private lemma z283 : (2 : TS ℤ) = C (2 : ℤ) := by
  rw [show (2 : TS ℤ) = 1 + 1 by norm_num]
  apply z21; intro m d
  rw [add_coeff]
  change (if m = 0 /\ d = 0 then (1 : ℤ) else 0) + (if m = 0 /\ d = 0 then 1 else 0) =
    if m = 0 /\ d = 0 then 2 else 0
  split_ifs <;> norm_num
private lemma shiftZ_shiftZ' (a b : ℤ) (f : TS ℤ) :
    z5 a (z5 b f) = z5 (a + b) f := by
  apply z21; intro m d; simp only [shiftZ_coeff]; congr 1; ring
private lemma z187 (p : PS ℤ) :
    z11 (z3 p) = z3 (z87 5 p) := by
  apply z21; intro m d
  change (if (5 : ℤ) ∣ d then (z3 p).coeff m (d / 5) else 0) = (z3 (z87 5 p)).coeff m d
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
private lemma evalZCoeff_shiftZ' (a : ℤ) (f : TS ℤ) (q : ℤ) :
    z2 (1 : ℤˣ) 0 (z5 a f) q = z2 (1 : ℤˣ) a f q := by
  classical
  let S1 := ((z5 a f).finite_below 0 q).toFinset.image Prod.fst
  let S2 := (f.finite_below a q).toFinset.image Prod.fst
  rw [z1 (1 : ℤˣ) 0 (z5 a f) q (S1 ∪ S2) (fun m hm =>
    mem_union_left _ (mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩)),
    z1 (1 : ℤˣ) a f q (S1 ∪ S2) (fun m hm =>
    mem_union_right _ (mem_image.2 ⟨(m, q - a * m), (mtf _).2 ⟨by dsimp; omega, hm⟩, rfl⟩))]
  refine sum_congr rfl fun m _ => by simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, shiftZ_coeff]
private lemma z250 (f : TS ℤ) (q : ℤ) :
    z2 (1 : ℤˣ) 0 (z100 f) q = z2 (1 : ℤˣ) 0 f q := by
  classical
  let S1 := ((z100 f).finite_below 0 q).toFinset.image Prod.fst
  let S2 := (f.finite_below 0 q).toFinset.image Prod.fst
  let S := S2 ∪ S1.image (- ·)
  rw [z1 (1 : ℤˣ) 0 (z100 f) q (S.image (- ·)) (fun m hm =>
    mem_image.2 ⟨-m, mem_union_right _ (mem_image.2 ⟨m,
      mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩, rfl⟩), neg_neg m⟩),
    z1 (1 : ℤˣ) 0 f q S (fun m hm =>
    mem_union_left _ (mem_image.2 ⟨(m, q), (mtf _).2 ⟨by dsimp; omega, by simpa using hm⟩, rfl⟩)),
    sum_image (by intro x _ y _ h; exact neg_inj.1 h)]
  refine sum_congr rfl fun m _ => by simp only [one_zpow, val_one, mul_one, zero_mul, sub_zero, flipZ_coeff, neg_neg]
private lemma z237 (f : TS ℤ) :
    z4 (1 : ℤˣ) 0 (z100 f) = z4 (1 : ℤˣ) 0 f := by
  ext n; rw [evalZPS_coeff, evalZPS_coeff, z250]
private lemma z49 (f g : TS ℤ) :
    z4 (1 : ℤˣ) 0 (f + g) = z4 (1 : ℤˣ) 0 f + z4 (1 : ℤˣ) 0 g := by
  ext n; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, z58]
private lemma z137 (f : TS ℤ) :
    z4 (1 : ℤˣ) 0 (-f) = -z4 (1 : ℤˣ) 0 f := by
  ext n; rw [map_neg, evalZPS_coeff, evalZPS_coeff, z92]
private lemma z76 (p : PS ℤ) :
    z4 (1 : ℤˣ) 0 (z3 p) = p := by
  ext n; rw [evalZPS_coeff, z1 (1 : ℤˣ) 0 (z3 p) (n : ℤ) {0} (fun m hm => by
    rw [zero_mul, sub_zero, embedPS_coeff] at hm
    by_cases h0 : m = 0; simp [h0]; exact absurd (if_neg (by tauto)) hm)]
  rw [sum_singleton, zero_mul, sub_zero, zpow_zero, val_one, mul_one,
    embedPS_coeff, if_pos ⟨rfl, natCast_nonneg n⟩, Int.toNat_natCast]
private lemma z67 (f : TS ℤ) (hf : ∀ m q, f.coeff m q ≠ 0 -> 0 ≤ q) :
    0 ≤ f.minSlope 0 := by
  classical unfold ThetaSeries.minSlope; split_ifs with hne
  . refine (Finset.le_inf'_iff hne _).2 fun p hp => ?_
    have h := hf p.1 p.2 ((mtf _).1 hp).2
    linarith
  . exact le_rfl
private lemma z47 (f g : TS ℤ) (hf : 0 ≤ f.minSlope 0) (hg : 0 ≤ g.minSlope 0) :
    0 ≤ (f * g).minSlope 0 := by
  refine z67 _ fun m q hne => ?_
  classical
  change (mul f g).coeff m q ≠ 0 at hne
  let S := (z17 f g m q).toFinset
  rw [z10 f g m q S (fun p h1 h2 => (mtf _).2 ⟨h1, h2⟩)] at hne
  have hex : ∃ p ∈ S, f.coeff p.1 p.2 * g.coeff (m - p.1) (q - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
  rcases hex with ⟨p, _, hp⟩
  have h1 := le_trans hf (ThetaSeries.minSlope_le f 0 (left_ne_zero_of_mul hp))
  have h2 := le_trans hg (ThetaSeries.minSlope_le g 0 (right_ne_zero_of_mul hp))
  linarith
private lemma z203 (f : TS ℤ) (hf : 0 ≤ f.minSlope 0) : 0 ≤ (-f).minSlope 0 :=
  z67 _ fun m q hne => by
    rw [neg_coeff, neg_ne_zero] at hne
    have := le_trans hf (ThetaSeries.minSlope_le f 0 hne); linarith
private lemma z27 (f : TS ℤ) (hf : 0 ≤ f.minSlope 0) :
    0 ≤ (z19 f).minSlope 0 :=
  z67 _ fun m q hne => by
    rw [z103] at hne
    have := le_trans hf (ThetaSeries.minSlope_le f 0 (fun h0 => hne (by rw [h0, mul_zero]))); linarith
private lemma z48 (p : PS ℤ) : 0 ≤ (z3 p).minSlope 0 :=
  z67 _ fun m q hne => by
    rw [embedPS_coeff] at hne
    by_contra hlt; exact hne (if_neg (by omega))
private lemma z235 (a b c : ℤ) (hb : 0 ≤ b) : 0 ≤ (z0 a b c : TS ℤ).minSlope 0 :=
  z67 _ fun m q hne => by
    change (if m = a /\ q = b then c else 0) ≠ 0 at hne
    by_contra hlt; exact hne (if_neg (by omega))
private lemma z172 (f : TS ℤ) (hf : 0 ≤ f.minSlope 0) (r : ℤ) (hr : r < 0) :
    z2 (1 : ℤˣ) 0 f r = 0 := by
  rw [z1 (1 : ℤˣ) 0 f r ∅ (fun m hm => by
    have := le_trans hf (ThetaSeries.minSlope_le f 0 (by simpa using hm)); linarith)]
  simp
lemma z139 :
    z100 (z5 5 (z11 (z6 (1 : ℤˣ)))) = z11 (z6 (1 : ℤˣ)) /\
    z0 1 0 (1 : ℤ) * z5 5 (z11 (z6 (1 : ℤˣ))) = -z11 (z6 (1 : ℤˣ)) := by
  constructor
  . have hJ_sym : z100 (z5 1 (z6 (1 : ℤˣ))) = z6 (1 : ℤˣ) := by
      have hinv : z100 (z5 1 (z16 (1 : ℤ))) = z12 (1 : ℤ) := by
        apply z21; intro m d
        rw [flipZ_coeff, shiftZ_coeff, z16, flipZ_coeff, shiftZ_coeff, neg_neg]; congr 1; ring
      rw [z6, val_one, inv_one, val_one, z23, z200, hinv, mul_comm]; rfl
    have h1 := congrArg z11 hJ_sym
    change z29 5 (by omega) (z100 (z5 1 (z6 (1 : ℤˣ)))) = _ at h1
    rw [z241, z186, mul_one, show ((5 : ℕ) : ℤ) = 5 by rfl] at h1
    exact h1
  . have h1 := congrArg z11 (z95 (1 : ℤˣ))
    rw [map_mul, map_neg, val_one] at h1
    change z29 5 (by omega) (z0 1 0 (1 : ℤ)) *
      z29 5 (by omega) (z5 1 (z6 (1 : ℤˣ))) = _ at h1
    rw [z169, z186, mul_zero, mul_one, show ((5 : ℕ) : ℤ) = 5 by rfl] at h1
    exact h1
lemma z242 (s : ℤ) :
    z5 (5 - s) (z11 (z6 (1 : ℤˣ))) = z100 (z5 s (z11 (z6 (1 : ℤˣ)))) := by
  have h1 := z139.1
  apply z21; intro m d
  rw [shiftZ_coeff, flipZ_coeff, shiftZ_coeff]
  have h2 := congrArg (fun f : TS ℤ => f.coeff m (d - (5 - s) * m)) h1.symm
  rw [flipZ_coeff, shiftZ_coeff] at h2
  rw [h2]; congr 1; ring
lemma z88 (a : ℤ) :
    z0 0 (-a) (1 : ℤ) * z5 a (z11 (z6 (1 : ℤˣ))) =
      -(z0 1 0 (1 : ℤ) * z5 (a + 5) (z11 (z6 (1 : ℤˣ)))) := by
  have h1 := congrArg (z5 a) z139.2
  rw [z23, z25, z115, shiftZ_shiftZ', zero_add, mul_one] at h1
  have h2 := congrArg (fun x => z0 0 (-a) (1 : ℤ) * x) h1
  rw [<- mul_assoc, z7, mul_neg, zero_add, neg_add_cancel, mul_one] at h2
  linear_combination h2
lemma z108 (a u sh : ℤ) (ha : |a| ≤ 2) (hu : |u + 5| ≤ 11) (hsh : 4 ≤ sh) :
    0 ≤ (z0 0 sh (1 : ℤ) * z46 (z42 (z9 ^ a) (z9 ^ u) 1) (z51 a u)).minSlope 0 := by
  refine z67 _ fun m q hne => ?_
  rw [monomial_mul_coeff, sub_zero, one_mul] at hne
  let B : ℤ := |q - sh| + |a| + |u| + 10
  rw [z142 a u m (q - sh) B le_rfl] at hne
  have hex : ∃ n ∈ Icc (-B) B,
      (if Even n then (1 : ℤ) else -1) *
        (z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m (q - sh - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (sum_eq_zero hall)
  rcases hex with ⟨n, _, hn⟩
  have hnz : (z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m (q - sh - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) ≠ 0 :=
    fun h0 => hn (by rw [h0, mul_zero])
  rw [shiftZ_coeff] at hnz
  change (if (5 : ℤ) ∣ _ then (JDiv (1 : ℤˣ) n).coeff m (_ / 5) else 0) ≠ 0 at hnz
  have h5 : (5 : ℤ) ∣ q - sh - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n - a * m := by
    by_contra hc; exact hnz (if_neg hc)
  rw [if_pos h5] at hnz; rcases h5 with ⟨k, hk⟩
  rw [hk, mul_ediv_cancel_left _ (by norm_num)] at hnz
  have hsq := z104 (1 : ℤˣ) n m k hnz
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
private lemma z135 (f : TS ℤ) (m k : ℤ) :
    (z11 f).coeff m k = if (5 : ℤ) ∣ k then f.coeff m (k / 5) else 0 :=
  substQTheta_coeff 5 (by decide) f m k
private lemma z249 {K : Type*} [CommRing K] (m n : ℤ) :
    (z33 (K := K)).coeff m n = if n = m * (m - 1) / 2 then (if Even m then (1 : K) else -1) else 0 := by
  classical rfl
private lemma z158 (r : ℕ) (f : TS ℤ) (m n : ℤ) :
    (z19^[r] f).coeff m n = m ^ r * f.coeff m n := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', z103, ih, Int.cast_id]; ring
private lemma z149 (r : ℕ) (p : PS ℤ) (f : TS ℤ) :
    z19^[r] (z3 p * f) = z3 p * z19^[r] f := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, z221, z116, zero_mul, zero_add]
private lemma z161 (r : ℕ) (f : TS ℤ) (hf : 0 ≤ f.minSlope 0) :
    0 ≤ (z19^[r] f).minSlope 0 := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact z27 _ ih
private lemma z65 (r : ℕ) (a : ℤ) (ha : |a| ≤ 2)
    (hnn : 0 ≤ (z0 0 (if a < 0 then -a else 0) (1 : ℤ) * z5 a (z11 (z6 (1 : ℤˣ)))).minSlope 0) :
    E5Z * z4 (1 : ℤˣ) 0 (z19^[r] (z0 0 (if a < 0 then -a else 0) (1 : ℤ) * z5 a (z11 (z6 (1 : ℤˣ))))) =
      PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
        if (if a < 0 then -a else 0) + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then
          (if Even k then (1 : ℤ) else -1) * k ^ r else 0 := by
  let sha : ℤ := if a < 0 then -a else 0
  have hprod : z3 E5Z * (z0 0 sha (1 : ℤ) * z5 a (z11 (z6 (1 : ℤˣ)))) =
      z0 0 sha (1 : ℤ) * z5 a (z11 (z33 (K := ℤ))) := by
    have hE : z3 E5Z = z5 a (z11 (z3 (eulerProd (K := ℤ)))) := by
      rw [z187, z69]; rfl
    have hjtp := z72 (1 : ℤˣ) (K := ℤ)
    rw [z194] at hjtp
    calc z3 E5Z * (z0 0 sha (1 : ℤ) * z5 a (z11 (z6 (1 : ℤˣ))))
        = z0 0 sha (1 : ℤ) * (z3 E5Z * z5 a (z11 (z6 (1 : ℤˣ)))) := by ring
      _ = z0 0 sha (1 : ℤ) * z5 a (z11 (z3 (eulerProd (K := ℤ)) * z6 (1 : ℤˣ))) := by
          rw [hE, <- z23, <- map_mul]
      _ = z0 0 sha (1 : ℤ) * z5 a (z11 (z33 (K := ℤ))) := by rw [hjtp]
  have hmul : E5Z * z4 (1 : ℤˣ) 0 (z19^[r] (z0 0 sha (1 : ℤ) * z5 a (z11 (z6 (1 : ℤˣ))))) =
      z4 (1 : ℤˣ) 0 (z19^[r] (z0 0 sha (1 : ℤ) * z5 a (z11 (z33 (K := ℤ))))) := by
    rw [<- z76 E5Z, <- z30 (1 : ℤˣ) 0 (z48 E5Z) (z161 r _ hnn),
      <- z149, hprod]
  rw [hmul]; ext n
  rw [evalZPS_coeff, coeff_mk]
  have hcoeff : ∀ k : ℤ, (z19^[r] (z0 0 sha (1 : ℤ) * z5 a (z11 (z33 (K := ℤ))))).coeff k (n : ℤ) =
      if sha + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) * k ^ r else 0 := fun k => by
    rw [z158, monomial_mul_coeff, sub_zero, one_mul, shiftZ_coeff, z135]
    by_cases h5 : 5 ∣ ((n : ℤ) - sha - a * k)
    . rw [if_pos h5, z249]
      have hiff : ((n : ℤ) - sha - a * k) / 5 = k * (k - 1) / 2 ↔ sha + 5 * (k * (k - 1) / 2) + a * k = (n : ℤ) := by
        rcases h5 with ⟨t, ht⟩; rw [ht, mul_ediv_cancel_left _ (by decide)]; omega
      by_cases h1 : ((n : ℤ) - sha - a * k) / 5 = k * (k - 1) / 2
      . rw [if_pos h1, if_pos (hiff.1 h1)]; ring
      . rw [if_neg h1, mul_zero, if_neg (fun h => h1 (hiff.2 h))]
    . rw [if_neg h5, mul_zero, if_neg]; intro heq; apply h5; exact ⟨k * (k - 1) / 2, by linarith⟩
  rw [z1 (1 : ℤˣ) 0 _ (n : ℤ) (Icc (-(n : ℤ) - 5) ((n : ℤ) + 5))]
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
private noncomputable def Fval (m k : ℤ) : ℤ :=
  if k < 0 then 0 else ∑ t ∈ Icc (-k) m, if t * (t - 1) / 2 = k then (if Even t then 1 else -1) else 0
private lemma z55 (t : ℤ) : 2 * (t * (t - 1) / 2) = t * (t - 1) := by
  rcases even_or_odd t with ⟨j, rfl⟩ | ⟨j, rfl⟩
  . have : (j + j) * (j + j - 1) = 2 * (j * (j + j - 1)) := by ring
    rw [this, mul_ediv_cancel_left _ (by decide)]
  . have : (2 * j + 1) * (2 * j + 1 - 1) = 2 * ((2 * j + 1) * j) := by ring
    rw [this, mul_ediv_cancel_left _ (by decide)]
private lemma z219 {m k : ℤ} (h : Fval m k ≠ 0) : 0 ≤ k /\ |m| ≤ k := by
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
      rw [mem_Icc] at ht hnot; have h2 := z55 t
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
private noncomputable def z289 : TS ℤ where
  coeff := Fval
  finite_below := fun r N => by
    let B : ℤ := (|r| + 1) * (max 0 N + 2) + 5
    refine ((Icc (-B) B) ×ˢ (Icc 0 (max 0 N + |r| * B + 5))).finite_toSet.subset ?_
    rintro ⟨m, k⟩ ⟨hle, hne⟩
    have ⟨hk0, hmk⟩ := z219 hne
    have h2 : |m| ≤ k := hmk
    have hm_le : |m| ≤ B := by
      have hrb : -( |r| * |m| ) ≤ r * m := by have := neg_abs_le (r * m); rw [abs_mul] at this; linarith
      by_cases hkr : k = 0
      . subst hkr; have : m = 0 := abs_eq_zero.1 (le_antisymm hmk (abs_nonneg m))
        subst this; simp [B]; nlinarith [abs_nonneg r, le_max_left (0 : ℤ) N]
      . -- From z219 we actually have m^2 ≤ 2*k? Let's prove |m| ≤ B using t^2!
        -- Wait: for r ≠ 0 we need quadratic bound m^2 ≤ 2*k! Let's prove m^2 ≤ 2*k directly!
        have hsq : m * m ≤ 2 * k := by
          dsimp only [Fval] at hne; rw [if_neg (not_lt.2 hk0)] at hne
          have hex : ∃ t ∈ Icc (-k) m, t * (t - 1) / 2 = k := by
            by_contra hall; push Not at hall
            exact hne (sum_eq_zero fun t ht => if_neg (hall t ht))
          rcases hex with ⟨t, ht, htk⟩
          have h2t := z55 t
          -- Either t ≤ 0 (then 1-t ≥ 1 and m < 1-t else sum cancels!) or t ≥ 1 (then m ≥ t, impossible since then 1-t ≤ m too!)
          have hm_lt : ∀ t0 : ℤ, t0 * (t0 - 1) / 2 = k -> 1 ≤ t0 -> m < t0 := by
            intro t0 ht0 h1; by_contra hge; push Not at hge
            have h1mt : 1 - t0 ≤ m := by omega
            have hsub : ∑ u ∈ Icc (-k) m, (if u * (u - 1) / 2 = k then (if Even u then (1 : ℤ) else -1) else 0) =
                ∑ u ∈ Icc (1 - t0) t0, (if u * (u - 1) / 2 = k then (if Even u then (1 : ℤ) else -1) else 0) := by
              have h20 := z55 t0
              have hlo : -k ≤ 1 - t0 := by nlinarith
              symm; refine sum_subset (Icc_subset_Icc hlo hge) fun u hu hnot => ?_
              rw [mem_Icc] at hu hnot; refine if_neg ?_; intro hu0; have h2u := z55 u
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
private lemma z97 :
    z3 (eulerProd (K := ℤ)) * z62 (1 : ℤˣ) = z289 := by
  have hmul : (1 - z0 1 0 (1 : ℤ)) * z289 = z33 (K := ℤ) := by
    apply z21; intro m k
    rw [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero, one_mul]
    change Fval m k - Fval (m - 1) k = z33.coeff m k
    rw [z249]; simp only [eq_comm (a := k)]
    dsimp only [Fval]
    by_cases hk : k < 0
    . rw [if_pos hk, if_pos hk, sub_self, if_neg]
      have h2 := z55 m; intro heq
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
        have h2 := z55 m; intro heq; nlinarith
  have hjtp := z72 (1 : ℤˣ) (K := ℤ)
  rw [z194] at hjtp
  have h1m : (1 - z0 1 0 (1 : ℤ)) * z62 (1 : ℤˣ) = z6 (1 : ℤˣ) := by
    simpa only [val_one] using z39 (1 : ℤˣ)
  have hdiff : (1 - z0 1 0 (1 : ℤ)) * (z3 (eulerProd (K := ℤ)) * z62 (1 : ℤˣ) - z289) = 0 := by
    rw [mul_sub, show (1 - z0 1 0 (1 : ℤ)) * (z3 (eulerProd (K := ℤ)) * z62 (1 : ℤˣ)) =
      z3 (eulerProd (K := ℤ)) * ((1 - z0 1 0 (1 : ℤ)) * z62 (1 : ℤˣ)) by ring,
      h1m, hjtp, hmul, sub_self]
  exact sub_eq_zero.1 (z63 (a := 1) (b := 0) (by norm_num) (1 : ℤ) hdiff)
set_option maxHeartbeats 600000 in
private lemma z119 (r : ℕ) (a u : ℤ) (ha : |a| ≤ 2) (hu : |u + 5| ≤ 11) :
    E5Z * z4 (1 : ℤˣ) 0 (z19^[r] (z0 0 (4 + (if a < 0 then -a else 0)) (1 : ℤ) *
      z46 (z42 (z9 ^ a) (z9 ^ u) 1) (z51 a u))) =
      PowerSeries.mk fun q => ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
        ∑ m ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
          let e := (q : ℤ) - (4 + (if a < 0 then -a else 0)) - u * n - a * m
          if 5 ∣ e then m ^ r * Fval (m - n) (e / 5 - n * (n + m + 1)) else 0 := by
  let sha : ℤ := if a < 0 then -a else 0
  let S0 : TS ℤ := z0 0 (4 + sha) (1 : ℤ) * z46 (z42 (z9 ^ a) (z9 ^ u) 1) (z51 a u)
  have hsha0 : 0 ≤ sha := by dsimp only [sha]; split_ifs <;> omega
  have hnnS : 0 ≤ S0.minSlope 0 := z108 a u (4 + sha) ha hu (by omega)
  have hmul : E5Z * z4 (1 : ℤˣ) 0 (z19^[r] S0) = z4 (1 : ℤˣ) 0 (z19^[r] (z3 E5Z * S0)) := by
    conv_lhs => rw [<- z76 E5Z]
    rw [<- z30 (1 : ℤˣ) 0 (z48 E5Z) (z161 r _ hnnS),
      <- z149]
  -- Exact (m, q)-th coeff of z3 E5Z * S0!
  have hES_coeff : ∀ (m : ℤ) (q : ℕ),
      (z3 E5Z * S0).coeff m (q : ℤ) =
        ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15),
          let e := (q : ℤ) - (4 + sha) - u * n - a * m
          if 5 ∣ e then Fval (m - n) (e / 5 - n * (n + m + 1)) else 0 := fun m q => by
    classical
    let B : ℤ := (q : ℤ) + |a| + |u| + 25
    have hB_ge : (q : ℤ) + 15 ≤ B := by dsimp [B]; linarith [abs_nonneg a, abs_nonneg u]
    have hmul_c : (z3 E5Z * S0).coeff m (q : ℤ) =
        ∑ j ∈ range (q + 1), PowerSeries.coeff j E5Z * S0.coeff m ((q : ℤ) - (j : ℤ)) := by
      change (mul (z3 E5Z) S0).coeff m (q : ℤ) = _
      let T : Finset (ℤ × ℤ) := (range (q + 1)).image (fun (j : ℕ) => ((0 : ℤ), (j : ℤ)))
      rw [z10 (z3 E5Z) S0 m (q : ℤ) T]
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
            (z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m
              ((q : ℤ) - (j : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n) := fun j hj => by
      rw [mem_range] at hj
      dsimp only [S0]; rw [monomial_mul_coeff, sub_zero, one_mul]
      have hd_abs : |(q : ℤ) - (j : ℤ) - (4 + sha)| + |a| + |u| + 10 ≤ B := by
        have ha_bd := abs_le.1 ha; have hsha2 : sha ≤ 2 := by dsimp only [sha]; split_ifs <;> omega
        have hab : |(q : ℤ) - (j : ℤ) - (4 + sha)| ≤ (q : ℤ) + 6 := abs_le.2 ⟨by omega, by omega⟩
        dsimp [B]; linarith
      exact z142 a u m ((q : ℤ) - (j : ℤ) - (4 + sha)) B hd_abs
    rw [hmul_c]
    trans (∑ j ∈ range (q + 1), ∑ n ∈ Icc (-B) B,
        (if Even n then (1 : ℤ) else -1) *
          (PowerSeries.coeff j E5Z *
            (z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m
              ((q : ℤ) - (j : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n)))
    . refine sum_congr rfl fun j hj => ?_
      rw [hterm_j j hj, mul_sum]
      refine sum_congr rfl fun n _ => by ring
    rw [sum_comm]
    -- For each n, ∑_j coeff j E5Z * (z5 a (z11 (JDiv 1 n))).coeff m (D - j) = (z3 E5Z * z5 a (z11 (JDiv 1 n))).coeff m D!
    have hinner : ∀ n ∈ Icc (-B) B,
        (∑ j ∈ range (q + 1), (if Even n then (1 : ℤ) else -1) *
          (PowerSeries.coeff j E5Z *
            (z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m
              ((q : ℤ) - (j : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n))) =
        (let e := (q : ℤ) - (4 + sha) - u * n - a * m
         if 5 ∣ e then Fval (m - n) (e / 5 - n * (n + m + 1)) else 0) := fun n _ => by
      rw [<- mul_sum]
      let D : ℤ := (q : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n
      have hsub_eq : ∀ j : ℕ, (q : ℤ) - (j : ℤ) - (4 + sha) - 5 * (n * (3 * n + 1) / 2) - (u + 5) * n = D - (j : ℤ) := fun j => by
        dsimp [D]; ring
      simp_rw [hsub_eq]
      -- Compute `(z3 E5Z * z5 a (z11 (JDiv 1 n))).coeff m D` two ways!
      have hprod_n : z3 E5Z * z5 a (z11 (JDiv (1 : ℤˣ) n)) =
          z5 a (z11 (z0 n (n * (n - 1) / 2) (if Even n then (1 : ℤ) else -1) * z5 n z289)) := by
        have hE : z3 E5Z = z5 a (z11 (z3 (eulerProd (K := ℤ)))) := by
          rw [z187, z69]; rfl
        rw [hE, <- z23, <- map_mul]; congr 2
        rw [JDiv, one_zpow, val_one, mul_one,
          show z3 (eulerProd (K := ℤ)) * (z0 n (n * (n - 1) / 2) (if Even n then (1 : ℤ) else -1) * z5 n (z62 (1 : ℤˣ))) =
            z0 n (n * (n - 1) / 2) (if Even n then (1 : ℤ) else -1) * (z5 n (z3 (eulerProd (K := ℤ)) * z62 (1 : ℤˣ))) by
            rw [z23, z69]; ring,
          z97]
      have hnn_j : ∀ j : ℤ, 0 ≤ j -> (z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m (D - j) ≠ 0 -> j ≤ (q : ℤ) := by
        intro j hj0 hnz
        rw [shiftZ_coeff, z135] at hnz
        have h5d : 5 ∣ (D - j - a * m) := by by_contra hnd; exact hnz (if_neg hnd)
        rw [if_pos h5d] at hnz
        have hsq := z104 (1 : ℤˣ) n m ((D - j - a * m) / 5) hnz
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
            (z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m (D - (j : ℤ))) =
          (z3 E5Z * z5 a (z11 (JDiv (1 : ℤˣ) n))).coeff m D := by
        symm; change (mul (z3 E5Z) _).coeff m D = _
        let T : Finset (ℤ × ℤ) := (range (q + 1)).image (fun (j : ℕ) => ((0 : ℤ), (j : ℤ)))
        rw [z10 _ _ m D T]
        . dsimp only [T]; rw [sum_image (fun i _ j _ h => Int.natCast_inj.1 (Prod.mk.inj h).2)]
          refine sum_congr rfl fun j _ => ?_
          rw [embedPS_coeff, if_pos ⟨rfl, natCast_nonneg j⟩, Int.toNat_natCast, sub_zero]
        . rintro ⟨p1, p2⟩ hf hg
          rw [embedPS_coeff] at hf
          have hp : p1 = 0 /\ 0 ≤ p2 := by by_contra hnot; exact hf (if_neg hnot)
          rw [hp.1, sub_zero] at hg
          have hp2_le := hnn_j p2 hp.2 hg
          refine mem_image.2 ⟨p2.toNat, mem_range.2 (by omega), Prod.ext hp.1.symm (Int.toNat_of_nonneg hp.2)⟩
      rw [hconv, hprod_n, shiftZ_coeff, z135]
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
        have h1 := two_mul_pent_div' n; have h2 := z55 n
        rw [hdiv]; linarith [show n * (3 * n + 1) + 2 * n + n * (n - 1) + 2 * (n * (m - n)) = 2 * (n * (n + m + 1)) by ring]
      . rw [if_neg (fun h => h5 (h5iff.1 h)), if_neg h5, mul_zero]
    rw [sum_congr rfl hinner]
    -- Shrink n-sum from [-B, B] to [-q-15, q+15]
    symm; refine sum_subset (Icc_subset_Icc (by omega) hB_ge) fun n _ hnot => ?_
    dsimp only; split_ifs with h5
    . by_contra hnz
      have ⟨hk0, hmk⟩ := z219 hnz
      -- Also use z289 = z3 eulerProd * z62 1 -> (m - n)^2 ≤ 2 * k!
      have hsq : (m - n) * (m - n) ≤ 2 * (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1)) := by
        have hnz' : (z3 (eulerProd (K := ℤ)) * z62 (1 : ℤˣ)).coeff (m - n) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1)) ≠ 0 := by
          rw [z97]; exact hnz
        -- From mul support: exists j ≥ 0 with (z62 1).coeff (m-n) (k - j) ≠ 0, and z138 gives (m-n)^2 ≤ 2*(k-j) ≤ 2*k!
        have hex : ∃ p ∈ (z17 (z3 (eulerProd (K := ℤ))) (z62 (1 : ℤˣ)) (m - n) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1))).toFinset,
            (z3 (eulerProd (K := ℤ))).coeff p.1 p.2 * (z62 (1 : ℤˣ)).coeff (m - n - p.1) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1) - p.2) ≠ 0 := by
          by_contra hall; push Not at hall; exact hnz' (sum_eq_zero hall)
        rcases hex with ⟨⟨p1, p2⟩, hp, _⟩
        have ⟨hf, hg⟩ := (mtf _).1 hp
        rw [embedPS_coeff] at hf
        have hp12 : p1 = 0 /\ 0 ≤ p2 := by by_contra hbad; exact hf (if_neg hbad)
        rw [hp12.1, sub_zero] at hg
        have hJsq := z138 (1 : ℤˣ) hg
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
  -- Now evaluate z4 1 0 (z19^[r] (z3 E5Z * S0))!
  rw [hmul]; ext q; rw [evalZPS_coeff, coeff_mk]
  rw [z1 (1 : ℤˣ) 0 _ (q : ℤ) (Icc (-(q : ℤ) - 15) ((q : ℤ) + 15))]
  . rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [zero_mul, sub_zero, one_zpow, val_one, mul_one, z158, hES_coeff, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    dsimp only [sha]; rw [mul_ite, mul_zero]
  . -- Support bound |m| ≤ q + 15
    intro m hm; rw [zero_mul, sub_zero, z158, hES_coeff] at hm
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
      have hnz' : (z3 (eulerProd (K := ℤ)) * z62 (1 : ℤˣ)).coeff (m - n) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1)) ≠ 0 := by
        rw [z97]; exact hn
      have hex2 : ∃ p ∈ (z17 (z3 (eulerProd (K := ℤ))) (z62 (1 : ℤˣ)) (m - n) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1))).toFinset,
          (z3 (eulerProd (K := ℤ))).coeff p.1 p.2 * (z62 (1 : ℤˣ)).coeff (m - n - p.1) (((q : ℤ) - (4 + sha) - u * n - a * m) / 5 - n * (n + m + 1) - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hnz' (sum_eq_zero hall)
      rcases hex2 with ⟨⟨p1, p2⟩, hp, _⟩
      have ⟨hf, hg⟩ := (mtf _).1 hp
      rw [embedPS_coeff] at hf
      have hp12 : p1 = 0 /\ 0 ≤ p2 := by by_contra hbad; exact hf (if_neg hbad)
      rw [hp12.1, sub_zero] at hg
      have hJsq := z138 (1 : ℤˣ) hg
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
private lemma z240 : (2 : TS ℤ) = z3 (pC 2) := by
  rw [z283]; apply z21; intro m d
  rw [embedPS_coeff]; change (if m = 0 /\ d = 0 then (2 : ℤ) else 0) = _
  by_cases h : m = 0 /\ d = 0
  . rw [if_pos h, if_pos ⟨h.1, by omega⟩, h.2]; simp only [Int.toNat_zero, coeff_C, ↓reduceIte]
  . rw [if_neg h]; split_ifs with h2
    . rw [coeff_C, if_neg (by omega)]
    . rfl
private lemma z83 (k : ℕ) (p : PS ℤ) :
    z0 0 (k : ℤ) (1 : ℤ) * z3 p = z3 (X ^ k * p) := by
  apply z21; intro m d
  rw [monomial_mul_coeff, sub_zero, one_mul, embedPS_coeff, embedPS_coeff]
  by_cases hm : m = 0
  . subst hm
    by_cases hk : (k : ℤ) ≤ d
    . rw [if_pos ⟨rfl, by omega⟩, if_pos ⟨rfl, by omega⟩, PowerSeries.coeff_X_pow_mul',
        if_pos (by omega : k ≤ d.toNat)]
      have hsub : (d - (k : ℤ)).toNat = d.toNat - k := by omega
      rw [hsub]
    . rw [if_neg (fun h => hk (by omega))]
      by_cases hd0 : 0 ≤ d
      . rw [if_pos ⟨rfl, hd0⟩, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
      . rw [if_neg (fun h => hd0 h.2)]
  . rw [if_neg (fun h => hm h.1), if_neg (fun h => hm h.1)]
private lemma z243 {K : Type*} [CommRing K] :
    pF (Int.castRingHom K) (eulerProd (K := ℤ)) = eulerProd (K := K) := by
  let φ : ℤ →+* K := Int.castRingHom K
  have hfin : ∀ N : ℕ, (pF φ) (∏ k ∈ range N,
      if k = 0 then (1 : PS ℤ) else 1 - X ^ k) =
      ∏ k ∈ range N, if k = 0 then (1 : PS K) else 1 - X ^ k := by
    intro N; rw [map_prod]
    refine prod_congr rfl fun k _ => by split_ifs <;> simp
  ext n
  rw [coeff_map, eulerProd, eulerProd,
    z43 (z107 (K := ℤ)) (lt_succ_self n),
    z43 (z107 (K := K)) (lt_succ_self n),
    <- coeff_map, hfin]
private def shZ (x : ℤ) : ℤ := if x < 0 then -x else 0
private noncomputable def pVal (d : ℤ) : PS ℤ :=
  if d = 1 \/ d = 4 then P1Z
  else if d = 2 \/ d = 3 then P2Z
  else if d = -1 \/ d = -4 then -P1Z
  else -P2Z
private noncomputable def JJ (a : ℤ) : TS ℤ :=
  z0 0 (shZ a) (1 : ℤ) * z5 a (z11 (z6 (1 : ℤˣ)))
private noncomputable def SS (a u : ℤ) : TS ℤ :=
  z0 0 (4 + shZ a) (1 : ℤ) *
    z46 (z42 (z9 ^ a) (z9 ^ u) 1) (z51 a u)
private lemma z263 : z4 (1 : ℤˣ) 0 (z0 1 0 (1 : ℤ)) = 1 := by
  ext n; rw [evalZPS_coeff, z1 (1 : ℤˣ) 0 _ (n : ℤ) {1} (fun m hm => by
    change (if m = 1 /\ (n : ℤ) - 0 * m = 0 then (1 : ℤ) else 0) ≠ 0 at hm
    by_cases h1 : m = 1; simp [h1]; exact absurd (if_neg (by tauto)) hm)]
  rw [sum_singleton, zpow_one, val_one, mul_one, zero_mul, sub_zero, coeff_one]
  change (if (1 : ℤ) = 1 /\ (n : ℤ) = 0 then (1 : ℤ) else 0) = if n = 0 then 1 else 0
  by_cases hn : n = 0 <;> simp [hn]
private lemma z68 (a : ℤ) (ha : |a| ≤ 2) : 0 ≤ (JJ a).minSlope 0 := by
  have hnn_j : ∀ m q : ℤ, (JJ a).coeff m q ≠ 0 -> 0 ≤ q := by
    intro m q hne; by_contra hlt; push Not at hlt
    dsimp only [JJ] at hne; rw [monomial_mul_coeff, sub_zero, one_mul, shiftZ_coeff, z135] at hne
    have h5 : 5 ∣ (q - shZ a - a * m) := by by_contra hnd; exact hne (if_neg hnd)
    rw [if_pos h5] at hne
    have hJtri : ∀ {x y : ℤ}, (z6 (1 : ℤˣ)).coeff x y ≠ 0 -> x * (x - 1) ≤ 2 * y := by
      intro x y hxy
      classical
      change (mul (z12 (1 : ℤ)) (z16 (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ))).coeff x y ≠ 0 at hxy
      have hex : ∃ p ∈ (z17 (z12 (1 : ℤ)) (z16 (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ)) x y).toFinset,
          (z12 (1 : ℤ)).coeff p.1 p.2 * (z16 (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ)).coeff (x - p.1) (y - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hxy (sum_eq_zero hall)
      rcases hex with ⟨⟨p1, p2⟩, hp, _⟩
      have ⟨hf, hg⟩ := (mtf _).1 hp
      have ⟨hp1, hp2⟩ := z31 (1 : ℤ) hf
      have ⟨hq1, hq2⟩ := z52 (((1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) hg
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
    have h5eq : 5 * ((q - shZ a - a * m) / 5) = q - shZ a - a * m := Int.mul_ediv_cancel' h5
    have htri := hJtri hne
    have ha_bd := abs_le.1 ha
    have hcases : a = -2 \/ a = -1 \/ a = 0 \/ a = 1 \/ a = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    . dsimp only [shZ] at h5eq htri; norm_num at h5eq htri
      have hm_cases : m ≤ 0 \/ 1 ≤ m := by omega
      rcases hm_cases with h | h <;> nlinarith
  exact z67 _ hnn_j
set_option maxHeartbeats 600000 in
private lemma z162 (d : ℤ) (hd1 : 1 ≤ |d|) (hd4 : |d| ≤ 4) :
    0 ≤ (JJ d).minSlope 0 /\ z4 (1 : ℤˣ) 0 (JJ d) = pVal d := by
  have hd_bd := abs_le.1 hd4
  have hcases : d = -4 \/ d = -3 \/ d = -2 \/ d = -1 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 := by
    by_cases h0 : 0 ≤ d
    . rw [abs_of_nonneg h0] at hd1; omega
    . rw [abs_of_neg (by omega)] at hd1; omega
  have hmon0 : (z0 0 0 (1 : ℤ) : TS ℤ) = 1 := rfl
  have hnn_mon : 0 ≤ (z0 1 0 (1 : ℤ) : TS ℤ).minSlope 0 := z235 1 0 1 le_rfl
  have hJ1_val : z4 (1 : ℤˣ) 0 (JJ 1) = P1Z := by
    apply z244.mul_left_cancel
    change E5Z * z4 (1 : ℤˣ) 0 (z19^[0] (JJ 1)) = E5Z * P1Z; dsimp only [JJ, shZ]
    rw [z65 0 1 (by norm_num) (z68 1 (by norm_num)), z270]
    ext n; rw [coeff_mk, z117 1 1 (by omega) (by omega) n]
    simp only [pow_zero, mul_one, one_zpow, val_one, show (if (1 : ℤ) < 0 then -(1 : ℤ) else 0) = 0 by decide, zero_add]
    symm; refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun k _ hnot => if_neg ?_
    intro hk; apply hnot; refine mem_Icc.2 ?_; have h2 := z55 k; constructor <;> nlinarith
  have hJ2_val : z4 (1 : ℤˣ) 0 (JJ 2) = P2Z := by
    apply z244.mul_left_cancel
    change E5Z * z4 (1 : ℤˣ) 0 (z19^[0] (JJ 2)) = E5Z * P2Z; dsimp only [JJ, shZ]
    rw [z65 0 2 (by norm_num) (z68 2 (by norm_num)), z269]
    ext n; rw [coeff_mk, z117 1 2 (by omega) (by omega) n]
    simp only [pow_zero, mul_one, one_zpow, val_one, show (if (2 : ℤ) < 0 then -(2 : ℤ) else 0) = 0 by decide, zero_add]
    symm; refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun k _ hnot => if_neg ?_
    intro hk; apply hnot; refine mem_Icc.2 ?_; have h2 := z55 k; constructor <;> nlinarith
  have hJJ_pos : ∀ k : ℤ, 0 ≤ k -> JJ k = z5 k (z11 (z6 (1 : ℤˣ))) := fun k hk => by
    dsimp only [JJ, shZ]; rw [if_neg (not_lt.2 hk), hmon0, one_mul]
  have hnn1 : 0 ≤ (z5 1 (z11 (z6 (1 : ℤˣ)))).minSlope 0 := by rw [<- hJJ_pos 1 (by omega)]; exact z68 1 (by norm_num)
  have hnn2 : 0 ≤ (z5 2 (z11 (z6 (1 : ℤˣ)))).minSlope 0 := by rw [<- hJJ_pos 2 (by omega)]; exact z68 2 (by norm_num)
  have hval1 : z4 (1 : ℤˣ) 0 (z5 1 (z11 (z6 (1 : ℤˣ)))) = P1Z := by rw [<- hJJ_pos 1 (by omega)]; exact hJ1_val
  have hval2 : z4 (1 : ℤˣ) 0 (z5 2 (z11 (z6 (1 : ℤˣ)))) = P2Z := by rw [<- hJJ_pos 2 (by omega)]; exact hJ2_val
  have hflip_ev : ∀ s : ℤ, (s = 1 \/ s = 2) ->
      0 ≤ (z5 (5 - s) (z11 (z6 (1 : ℤˣ)))).minSlope 0 /\
      z4 (1 : ℤˣ) 0 (z5 (5 - s) (z11 (z6 (1 : ℤˣ)))) = (if s = 1 then P1Z else P2Z) := fun s hs => by
    have hnn_s : 0 ≤ (z5 s (z11 (z6 (1 : ℤˣ)))).minSlope 0 := by rcases hs with rfl | rfl; exact hnn1; exact hnn2
    have hval_s : z4 (1 : ℤˣ) 0 (z5 s (z11 (z6 (1 : ℤˣ)))) = (if s = 1 then P1Z else P2Z) := by rcases hs with rfl | rfl <;> [exact hval1; exact hval2]
    rw [z242 s]
    exact ⟨z67 _ fun m q hne => by rw [flipZ_coeff] at hne; have := (z5 s (z11 (z6 (1 : ℤˣ)))).minSlope_le 0 hne; simp only [zero_mul, add_zero] at this; exact le_trans hnn_s this,
      by rw [z237, hval_s]⟩
  have hneg_ev : ∀ s : ℤ, (s = 1 \/ s = 2) ->
      0 ≤ (JJ (-s)).minSlope 0 /\ z4 (1 : ℤˣ) 0 (JJ (-s)) = -(if s = 1 then P1Z else P2Z) := fun s hs => by
    have hrel : JJ (-s) = -(z0 1 0 (1 : ℤ) * z5 (5 - s) (z11 (z6 (1 : ℤˣ)))) := by
      have h := z88 (-s)
      rw [neg_neg, show -s + 5 = 5 - s by ring] at h
      have hif : shZ (-s) = s := by rcases hs with rfl | rfl <;> decide
      dsimp only [JJ]; rw [hif]; exact h
    obtain ⟨hnn_5, hval_5⟩ := hflip_ev s hs
    rw [hrel]
    exact ⟨z203 _ (z47 _ _ hnn_mon hnn_5), by rw [z137, z30 (1 : ℤˣ) 0 hnn_mon hnn_5, z263, one_mul, hval_5]⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  . have hrel : JJ (-4) = -(z0 1 0 (1 : ℤ) * z5 1 (z11 (z6 (1 : ℤˣ)))) := by
      have h4 := z88 (-4)
      rw [show -(-4 : ℤ) = 4 by decide, show (-4 + 5 : ℤ) = 1 by decide] at h4
      dsimp only [JJ]; rw [show shZ (-4) = 4 by decide]; exact h4
    rw [hrel]; refine ⟨z203 _ (z47 _ _ hnn_mon hnn1), ?_⟩
    rw [z137, z30 (1 : ℤˣ) 0 hnn_mon hnn1, z263, one_mul, hval1]
    dsimp only [pVal]; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  . have hrel : JJ (-3) = -(z0 1 0 (1 : ℤ) * z5 2 (z11 (z6 (1 : ℤˣ)))) := by
      have h3 := z88 (-3)
      rw [show -(-3 : ℤ) = 3 by decide, show (-3 + 5 : ℤ) = 2 by decide] at h3
      dsimp only [JJ]; rw [show shZ (-3) = 3 by decide]; exact h3
    rw [hrel]; refine ⟨z203 _ (z47 _ _ hnn_mon hnn2), ?_⟩
    rw [z137, z30 (1 : ℤˣ) 0 hnn_mon hnn2, z263, one_mul, hval2]
    dsimp only [pVal]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  . obtain ⟨h1, h2⟩ := hneg_ev 2 (Or.inr rfl); refine ⟨h1, h2.trans ?_⟩
    dsimp only [pVal]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  . obtain ⟨h1, h2⟩ := hneg_ev 1 (Or.inl rfl); refine ⟨h1, h2.trans ?_⟩
    dsimp only [pVal]; rw [if_pos rfl, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  . refine ⟨z68 1 (by norm_num), hJ1_val.trans ?_⟩
    dsimp only [pVal]; rw [if_pos (by decide)]
  . refine ⟨z68 2 (by norm_num), hJ2_val.trans ?_⟩
    dsimp only [pVal]; rw [if_neg (by decide), if_pos (by decide)]
  . obtain ⟨h1, h2⟩ := hflip_ev 2 (Or.inr rfl); rw [hJJ_pos 3 (by omega)]
    rw [show (5 - 2 : ℤ) = 3 by decide] at h1 h2
    refine ⟨h1, h2.trans ?_⟩
    dsimp only [pVal]; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  . obtain ⟨h1, h2⟩ := hflip_ev 1 (Or.inl rfl); rw [hJJ_pos 4 (by omega)]
    rw [show (5 - 1 : ℤ) = 4 by decide] at h1 h2
    refine ⟨h1, h2.trans ?_⟩
    dsimp only [pVal]; rw [if_pos rfl, if_pos (by decide)]
private lemma z127 (d : ℤ) (hd1 : 1 ≤ |d|) (hd4 : |d| ≤ 4) :
    z0 0 (shZ d) (1 : ℤ) *
      z46 (z3 (z4 (z9 ^ d) 0 (z15 (Int.castRingHom (LP ℤ)) (z6 (1 : ℤˣ)))))
        (z73 d (z6 (1 : ℤˣ)) (fun _ _ h => z13 _ h)) =
    z3 (pVal d) := by
  obtain ⟨hnn, hev⟩ := z162 d hd1 hd4
  apply z21; intro m n
  rw [monomial_mul_coeff, sub_zero, one_mul,
    z173 d (z6 (1 : ℤˣ)) (fun _ _ h => z13 _ h),
    embedPS_coeff]
  by_cases hm : m = 0
  . subst hm; rw [if_pos rfl]
    have hc : z2 (1 : ℤˣ) d (z11 (z6 (1 : ℤˣ))) (n - shZ d) =
        z2 (1 : ℤˣ) 0 (JJ d) n := by
      rw [JJ, evalZCoeff_monomial_mul', evalZCoeff_shiftZ']
    rw [hc]
    by_cases hn0 : 0 ≤ n
    . rw [if_pos ⟨rfl, hn0⟩, <- hev, evalZPS_coeff, Int.toNat_of_nonneg hn0]
    . rw [if_neg (fun h => hn0 h.2)]
      exact z172 _ hnn n (by omega)
  . rw [if_neg hm, if_neg (fun h => hm h.1)]
private lemma z124 (a₁ a₂ a₃ : ℤ)
    (ha₁ : |a₁| ≤ 2) (ha₂ : |a₂| ≤ 2) (ha₃ : |a₃| ≤ 2)
    (h12_1 : 1 ≤ |a₁ - a₂|) (h12_4 : |a₁ - a₂| ≤ 4)
    (h23_1 : 1 ≤ |a₂ - a₃|) (h23_4 : |a₂ - a₃| ≤ 4)
    (h31_1 : 1 ≤ |a₃ - a₁|) (h31_4 : |a₃ - a₁| ≤ 4) :
    let u₁ : ℤ := 2 * a₁ - a₂ - a₃
    let u₂ : ℤ := 2 * a₂ - a₃ - a₁
    let u₃ : ℤ := 2 * a₃ - a₁ - a₂
    let e₁ : ℕ := (20 + (a₁ - a₂) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₂ - a₃)).toNat
    let e₂ : ℕ := (20 + (a₂ - a₃) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₃ - a₁)).toNat
    let e₃ : ℕ := (20 + (a₃ - a₁) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₁ - a₂)).toNat
    let eR : ℕ := (24 - shZ (a₁ - a₂) - shZ (a₂ - a₃) - shZ (a₃ - a₁)).toNat
    z3 (X ^ e₁ * pVal (a₂ - a₃)) * SS a₁ u₁ * JJ a₂ * JJ a₃ +
    z3 (X ^ e₂ * pVal (a₃ - a₁)) * SS a₂ u₂ * JJ a₃ * JJ a₁ +
    z3 (X ^ e₃ * pVal (a₁ - a₂)) * SS a₃ u₃ * JJ a₁ * JJ a₂ =
    -(z3 (X ^ eR * E5Z ^ 2 * pVal (a₁ - a₂) * pVal (a₂ - a₃) * pVal (a₃ - a₁))) := by
  intro u₁ u₂ u₃ e₁ e₂ e₃ eR
  have hsh_bd : ∀ x : ℤ, 0 ≤ shZ x /\ shZ x ≤ |x| := fun x => by
    dsimp [shZ]; split_ifs with h
    . rw [abs_of_neg h]; omega
    . exact ⟨le_rfl, abs_nonneg x⟩
  have he₁_eq : (e₁ : ℤ) = 20 + (a₁ - a₂) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₂ - a₃) := by
    have := abs_le.1 ha₁; have := abs_le.1 ha₂; have := abs_le.1 ha₃
    have := hsh_bd a₁; have := hsh_bd a₂; have := hsh_bd a₃; have := hsh_bd (a₂ - a₃)
    dsimp [e₁]; exact Int.toNat_of_nonneg (by omega)
  have he₂_eq : (e₂ : ℤ) = 20 + (a₂ - a₃) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₃ - a₁) := by
    have := abs_le.1 ha₁; have := abs_le.1 ha₂; have := abs_le.1 ha₃
    have := hsh_bd a₁; have := hsh_bd a₂; have := hsh_bd a₃; have := hsh_bd (a₃ - a₁)
    dsimp [e₂]; exact Int.toNat_of_nonneg (by omega)
  have he₃_eq : (e₃ : ℤ) = 20 + (a₃ - a₁) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₁ - a₂) := by
    have := abs_le.1 ha₁; have := abs_le.1 ha₂; have := abs_le.1 ha₃
    have := hsh_bd a₁; have := hsh_bd a₂; have := hsh_bd a₃; have := hsh_bd (a₁ - a₂)
    dsimp [e₃]; exact Int.toNat_of_nonneg (by omega)
  have heR_eq : (eR : ℤ) = 24 - shZ (a₁ - a₂) - shZ (a₂ - a₃) - shZ (a₃ - a₁) := by
    have := hsh_bd (a₁ - a₂); have := hsh_bd (a₂ - a₃); have := hsh_bd (a₃ - a₁)
    dsimp [eR]; exact Int.toNat_of_nonneg (by omega)
  let φ : ℤ →+* LP ℤ := Int.castRingHom (LP ℤ)
  have hT_sub : ∀ x y : ℤ, z9 ^ x * (z9 ^ y)⁻¹ = z9 ^ (x - y) := fun x y => by
    rw [<- zpow_sub]
  have hT_w : ∀ x y z : ℤ, (z9 ^ x * z9 ^ y * z9 ^ z)⁻¹ * (z9 ^ x) ^ (3 : ℕ) =
      z9 ^ (2 * x - y - z) := fun x y z => by
    rw [<- zpow_add, <- zpow_add, <- zpow_neg, show (z9 ^ x) ^ (3 : ℕ) = (z9 ^ x) ^ (3 : ℤ) from rfl,
      <- zpow_mul, <- zpow_add]; congr 1; ring
  have hJ1_map : z6 (1 : (LP ℤ)ˣ) = z15 φ (z6 (1 : ℤˣ)) := by
    rw [z159, map_one]
  have hJa_map : ∀ a : ℤ, z6 (z9 ^ a) = z45 (z9 ^ a) (z15 φ (z6 (1 : ℤˣ))) := fun a => by
    rw [<- hJ1_map, z99]
  have heul2_map : z3 (eulerProd (K := LP ℤ) ^ 2) =
      z3 (pF φ (eulerProd (K := ℤ) ^ 2)) := by
    rw [map_pow, z243]
  have hU := z227 (z9 ^ a₁) (z9 ^ a₂) (z9 ^ a₃)
  dsimp only at hU
  have hw1 : (z9 ^ a₁ * z9 ^ a₂ * z9 ^ a₃)⁻¹ * (z9 ^ a₁) ^ (3 : ℕ) = z9 ^ u₁ := hT_w a₁ a₂ a₃
  have hw2 : (z9 ^ a₁ * z9 ^ a₂ * z9 ^ a₃)⁻¹ * (z9 ^ a₂) ^ (3 : ℕ) = z9 ^ u₂ := by
    have hcomm : z9 ^ a₁ * z9 ^ a₂ * z9 ^ a₃ = z9 ^ a₂ * z9 ^ a₃ * z9 ^ a₁ :=
      Units.ext (by push_cast; ring)
    rw [hcomm]; exact hT_w a₂ a₃ a₁
  have hw3 : (z9 ^ a₁ * z9 ^ a₂ * z9 ^ a₃)⁻¹ * (z9 ^ a₃) ^ (3 : ℕ) = z9 ^ u₃ := by
    have hcomm : z9 ^ a₁ * z9 ^ a₂ * z9 ^ a₃ = z9 ^ a₃ * z9 ^ a₁ * z9 ^ a₂ :=
      Units.ext (by push_cast; ring)
    rw [hcomm]; exact hT_w a₃ a₁ a₂
  rw [hT_sub, hT_sub, hT_sub, hw1, hw2, hw3, hJ1_map, hJa_map a₁, hJa_map a₂, hJa_map a₃, heul2_map] at hU
  have bC12 := z222 (((z9 ^ (a₁ - a₂) : (LP ℤ)ˣ) : LP ℤ))
  have bC23 := z222 (((z9 ^ (a₂ - a₃) : (LP ℤ)ˣ) : LP ℤ))
  have bC31 := z222 (((z9 ^ (a₃ - a₁) : (LP ℤ)ˣ) : LP ℤ))
  have bJ12 := z73 (a₁ - a₂) (z6 (1 : ℤˣ)) (fun _ _ h => z13 _ h)
  have bJ23 := z73 (a₂ - a₃) (z6 (1 : ℤˣ)) (fun _ _ h => z13 _ h)
  have bJ31 := z73 (a₃ - a₁) (z6 (1 : ℤˣ)) (fun _ _ h => z13 _ h)
  have bS1 := z51 a₁ u₁
  have bS2 := z51 a₂ u₂
  have bS3 := z51 a₃ u₃
  have bJa1 := z77 a₁ (z6 (1 : ℤˣ))
  have bJa2 := z77 a₂ (z6 (1 : ℤˣ))
  have bJa3 := z77 a₃ (z6 (1 : ℤˣ))
  have bE := z153 (eulerProd (K := ℤ) ^ 2)
  have bT1 := z22 (z22 (z22 (z22 bC12 bJ23) bS1) bJa2) bJa3
  have bT2 := z22 (z22 (z22 (z22 bC23 bJ31) bS2) bJa3) bJa1
  have bT3 := z22 (z22 (z22 (z22 bC31 bJ12) bS3) bJa1) bJa2
  have bR0 := z22 (z22 (z22 bE bJ12) bJ23) bJ31
  have hQ := z218 hU (z163 (z163 bT1 bT2) bT3) (z220 bR0)
  rw [z272 (z163 bT1 bT2) bT3, z272 bT1 bT2, z296 bR0,
    z80 (z22 (z22 (z22 bC12 bJ23) bS1) bJa2) bJa3,
    z80 (z22 (z22 bC12 bJ23) bS1) bJa2,
    z80 (z22 bC12 bJ23) bS1, z80 bC12 bJ23,
    z80 (z22 (z22 (z22 bC23 bJ31) bS2) bJa3) bJa1,
    z80 (z22 (z22 bC23 bJ31) bS2) bJa3,
    z80 (z22 bC23 bJ31) bS2, z80 bC23 bJ31,
    z80 (z22 (z22 (z22 bC31 bJ12) bS3) bJa1) bJa2,
    z80 (z22 (z22 bC31 bJ12) bS3) bJa1,
    z80 (z22 bC31 bJ12) bS3, z80 bC31 bJ12,
    z80 (z22 (z22 bE bJ12) bJ23) bJ31,
    z80 (z22 bE bJ12) bJ23, z80 bE bJ12,
    z206 (a₁ - a₂), z206 (a₂ - a₃), z206 (a₃ - a₁),
    z118 a₁ (z6 (1 : ℤˣ)), z118 a₂ (z6 (1 : ℤˣ)),
    z118 a₃ (z6 (1 : ℤˣ)), z224 (eulerProd (K := ℤ) ^ 2)] at hQ
  have hsc := congrArg (z0 0 (24 : ℤ) (1 : ℤ) * ·) hQ
  rw [mul_add, mul_add, mul_neg] at hsc
  have hM : ∀ d1 d2 : ℤ, z0 0 d1 (1 : ℤ) * z0 0 d2 (1 : ℤ) = z0 0 (d1 + d2) (1 : ℤ) := fun d1 d2 => by
    rw [z7, zero_add, mul_one]
  have hterm1 : z0 0 24 (1 : ℤ) *
        (z0 0 (a₁ - a₂) 1 *
          z46 (z3 (z4 (z9 ^ (a₂ - a₃)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ23 *
          z46 (z42 (z9 ^ a₁) (z9 ^ u₁) 1) bS1 *
          z5 a₂ (z11 (z6 (1 : ℤˣ))) *
          z5 a₃ (z11 (z6 (1 : ℤˣ)))) =
      z3 (X ^ e₁ * pVal (a₂ - a₃)) * SS a₁ u₁ * JJ a₂ * JJ a₃ := by
    have hsp : z0 0 24 (1 : ℤ) * z0 0 (a₁ - a₂) 1 =
        z0 0 (e₁ : ℤ) 1 * z0 0 (shZ (a₂ - a₃)) 1 * z0 0 (4 + shZ a₁) 1 *
          z0 0 (shZ a₂) 1 * z0 0 (shZ a₃) 1 := by
      simp only [hM]; congr 1; linarith [he₁_eq]
    rw [<- mul_assoc, <- mul_assoc, <- mul_assoc, <- mul_assoc, hsp]
    calc z0 0 (e₁ : ℤ) 1 * z0 0 (shZ (a₂ - a₃)) 1 * z0 0 (4 + shZ a₁) 1 *
            z0 0 (shZ a₂) 1 * z0 0 (shZ a₃) 1 *
            z46 (z3 (z4 (z9 ^ (a₂ - a₃)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ23 *
            z46 (z42 (z9 ^ a₁) (z9 ^ u₁) 1) bS1 *
            z5 a₂ (z11 (z6 (1 : ℤˣ))) * z5 a₃ (z11 (z6 (1 : ℤˣ)))
        = (z0 0 (e₁ : ℤ) 1 * (z0 0 (shZ (a₂ - a₃)) 1 *
            z46 (z3 (z4 (z9 ^ (a₂ - a₃)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ23)) *
          (z0 0 (4 + shZ a₁) 1 * z46 (z42 (z9 ^ a₁) (z9 ^ u₁) 1) bS1) *
          (z0 0 (shZ a₂) 1 * z5 a₂ (z11 (z6 (1 : ℤˣ)))) *
          (z0 0 (shZ a₃) 1 * z5 a₃ (z11 (z6 (1 : ℤˣ)))) := by ring
      _ = z3 (X ^ e₁ * pVal (a₂ - a₃)) * SS a₁ u₁ * JJ a₂ * JJ a₃ := by
          rw [z127 (a₂ - a₃) h23_1 h23_4, z83]; rfl
  have hterm2 : z0 0 24 (1 : ℤ) *
        (z0 0 (a₂ - a₃) 1 *
          z46 (z3 (z4 (z9 ^ (a₃ - a₁)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ31 *
          z46 (z42 (z9 ^ a₂) (z9 ^ u₂) 1) bS2 *
          z5 a₃ (z11 (z6 (1 : ℤˣ))) *
          z5 a₁ (z11 (z6 (1 : ℤˣ)))) =
      z3 (X ^ e₂ * pVal (a₃ - a₁)) * SS a₂ u₂ * JJ a₃ * JJ a₁ := by
    have hsp : z0 0 24 (1 : ℤ) * z0 0 (a₂ - a₃) 1 =
        z0 0 (e₂ : ℤ) 1 * z0 0 (shZ (a₃ - a₁)) 1 * z0 0 (4 + shZ a₂) 1 *
          z0 0 (shZ a₃) 1 * z0 0 (shZ a₁) 1 := by
      simp only [hM]; congr 1; linarith [he₂_eq]
    rw [<- mul_assoc, <- mul_assoc, <- mul_assoc, <- mul_assoc, hsp]
    calc z0 0 (e₂ : ℤ) 1 * z0 0 (shZ (a₃ - a₁)) 1 * z0 0 (4 + shZ a₂) 1 *
            z0 0 (shZ a₃) 1 * z0 0 (shZ a₁) 1 *
            z46 (z3 (z4 (z9 ^ (a₃ - a₁)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ31 *
            z46 (z42 (z9 ^ a₂) (z9 ^ u₂) 1) bS2 *
            z5 a₃ (z11 (z6 (1 : ℤˣ))) * z5 a₁ (z11 (z6 (1 : ℤˣ)))
        = (z0 0 (e₂ : ℤ) 1 * (z0 0 (shZ (a₃ - a₁)) 1 *
            z46 (z3 (z4 (z9 ^ (a₃ - a₁)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ31)) *
          (z0 0 (4 + shZ a₂) 1 * z46 (z42 (z9 ^ a₂) (z9 ^ u₂) 1) bS2) *
          (z0 0 (shZ a₃) 1 * z5 a₃ (z11 (z6 (1 : ℤˣ)))) *
          (z0 0 (shZ a₁) 1 * z5 a₁ (z11 (z6 (1 : ℤˣ)))) := by ring
      _ = z3 (X ^ e₂ * pVal (a₃ - a₁)) * SS a₂ u₂ * JJ a₃ * JJ a₁ := by
          rw [z127 (a₃ - a₁) h31_1 h31_4, z83]; rfl
  have hterm3 : z0 0 24 (1 : ℤ) *
        (z0 0 (a₃ - a₁) 1 *
          z46 (z3 (z4 (z9 ^ (a₁ - a₂)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ12 *
          z46 (z42 (z9 ^ a₃) (z9 ^ u₃) 1) bS3 *
          z5 a₁ (z11 (z6 (1 : ℤˣ))) *
          z5 a₂ (z11 (z6 (1 : ℤˣ)))) =
      z3 (X ^ e₃ * pVal (a₁ - a₂)) * SS a₃ u₃ * JJ a₁ * JJ a₂ := by
    have hsp : z0 0 24 (1 : ℤ) * z0 0 (a₃ - a₁) 1 =
        z0 0 (e₃ : ℤ) 1 * z0 0 (shZ (a₁ - a₂)) 1 * z0 0 (4 + shZ a₃) 1 *
          z0 0 (shZ a₁) 1 * z0 0 (shZ a₂) 1 := by
      simp only [hM]; congr 1; linarith [he₃_eq]
    rw [<- mul_assoc, <- mul_assoc, <- mul_assoc, <- mul_assoc, hsp]
    calc z0 0 (e₃ : ℤ) 1 * z0 0 (shZ (a₁ - a₂)) 1 * z0 0 (4 + shZ a₃) 1 *
            z0 0 (shZ a₁) 1 * z0 0 (shZ a₂) 1 *
            z46 (z3 (z4 (z9 ^ (a₁ - a₂)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ12 *
            z46 (z42 (z9 ^ a₃) (z9 ^ u₃) 1) bS3 *
            z5 a₁ (z11 (z6 (1 : ℤˣ))) * z5 a₂ (z11 (z6 (1 : ℤˣ)))
        = (z0 0 (e₃ : ℤ) 1 * (z0 0 (shZ (a₁ - a₂)) 1 *
            z46 (z3 (z4 (z9 ^ (a₁ - a₂)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ12)) *
          (z0 0 (4 + shZ a₃) 1 * z46 (z42 (z9 ^ a₃) (z9 ^ u₃) 1) bS3) *
          (z0 0 (shZ a₁) 1 * z5 a₁ (z11 (z6 (1 : ℤˣ)))) *
          (z0 0 (shZ a₂) 1 * z5 a₂ (z11 (z6 (1 : ℤˣ)))) := by ring
      _ = z3 (X ^ e₃ * pVal (a₁ - a₂)) * SS a₃ u₃ * JJ a₁ * JJ a₂ := by
          rw [z127 (a₁ - a₂) h12_1 h12_4, z83]; rfl
  have hrhs : z0 0 24 (1 : ℤ) *
        (z3 (z87 5 (eulerProd (K := ℤ) ^ 2)) *
          z46 (z3 (z4 (z9 ^ (a₁ - a₂)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ12 *
          z46 (z3 (z4 (z9 ^ (a₂ - a₃)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ23 *
          z46 (z3 (z4 (z9 ^ (a₃ - a₁)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ31) =
      z3 (X ^ eR * E5Z ^ 2 * pVal (a₁ - a₂) * pVal (a₂ - a₃) * pVal (a₃ - a₁)) := by
    have hsp : z0 0 24 (1 : ℤ) =
        z0 0 (eR : ℤ) 1 * z0 0 (shZ (a₁ - a₂)) 1 *
          z0 0 (shZ (a₂ - a₃)) 1 * z0 0 (shZ (a₃ - a₁)) 1 := by
      simp only [hM]; congr 1; linarith [heR_eq]
    have he5 : z87 5 (eulerProd (K := ℤ) ^ 2) = E5Z ^ 2 := by
      rw [sq, z261 (by omega), <- sq]; rfl
    rw [hsp, he5]
    calc z0 0 (eR : ℤ) 1 * z0 0 (shZ (a₁ - a₂)) 1 * z0 0 (shZ (a₂ - a₃)) 1 *
            z0 0 (shZ (a₃ - a₁)) 1 *
            (z3 (E5Z ^ 2) *
              z46 (z3 (z4 (z9 ^ (a₁ - a₂)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ12 *
              z46 (z3 (z4 (z9 ^ (a₂ - a₃)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ23 *
              z46 (z3 (z4 (z9 ^ (a₃ - a₁)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ31)
        = (z0 0 (eR : ℤ) 1 * z3 (E5Z ^ 2)) *
          (z0 0 (shZ (a₁ - a₂)) 1 * z46 (z3 (z4 (z9 ^ (a₁ - a₂)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ12) *
          (z0 0 (shZ (a₂ - a₃)) 1 * z46 (z3 (z4 (z9 ^ (a₂ - a₃)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ23) *
          (z0 0 (shZ (a₃ - a₁)) 1 * z46 (z3 (z4 (z9 ^ (a₃ - a₁)) 0 (z15 φ (z6 (1 : ℤˣ))))) bJ31) := by ring
      _ = z3 (X ^ eR * E5Z ^ 2) * z3 (pVal (a₁ - a₂)) *
            z3 (pVal (a₂ - a₃)) * z3 (pVal (a₃ - a₁)) := by
          rw [z83, z127 (a₁ - a₂) h12_1 h12_4,
            z127 (a₂ - a₃) h23_1 h23_4, z127 (a₃ - a₁) h31_1 h31_4]
      _ = z3 (X ^ eR * E5Z ^ 2 * pVal (a₁ - a₂) * pVal (a₂ - a₃) * pVal (a₃ - a₁)) := by
          simp only [<- z157]
  rw [hterm1, hterm2, hterm3, hrhs] at hsc
  exact hsc
private lemma z141 (a u : ℤ) (ha : |a| ≤ 2) (hu : |u + 5| ≤ 11) :
    0 ≤ (SS a u).minSlope 0 := by
  have hsh : 0 ≤ shZ a := by dsimp [shZ]; split_ifs <;> omega
  exact z108 a u (4 + shZ a) ha hu (by linarith)
lemma z297 (a₁ a₂ a₃ : ℤ)
    (ha₁ : |a₁| ≤ 2) (ha₂ : |a₂| ≤ 2) (ha₃ : |a₃| ≤ 2)
    (h12_1 : 1 ≤ |a₁ - a₂|) (h12_4 : |a₁ - a₂| ≤ 4)
    (h23_1 : 1 ≤ |a₂ - a₃|) (h23_4 : |a₂ - a₃| ≤ 4)
    (h31_1 : 1 ≤ |a₃ - a₁|) (h31_4 : |a₃ - a₁| ≤ 4)
    (hu₁ : |2 * a₁ - a₂ - a₃ + 5| ≤ 11)
    (hu₂ : |2 * a₂ - a₃ - a₁ + 5| ≤ 11)
    (hu₃ : |2 * a₃ - a₁ - a₂ + 5| ≤ 11) :
    let u₁ : ℤ := 2 * a₁ - a₂ - a₃
    let u₂ : ℤ := 2 * a₂ - a₃ - a₁
    let u₃ : ℤ := 2 * a₃ - a₁ - a₂
    let e₁ : ℕ := (20 + (a₁ - a₂) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₂ - a₃)).toNat
    let e₂ : ℕ := (20 + (a₂ - a₃) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₃ - a₁)).toNat
    let e₃ : ℕ := (20 + (a₃ - a₁) - shZ a₁ - shZ a₂ - shZ a₃ - shZ (a₁ - a₂)).toNat
    let eR : ℕ := (24 - shZ (a₁ - a₂) - shZ (a₂ - a₃) - shZ (a₃ - a₁)).toNat
    (X ^ e₁ * pVal (a₂ - a₃) * z4 (1 : ℤˣ) 0 (SS a₁ u₁) * z4 (1 : ℤˣ) 0 (JJ a₂) * z4 (1 : ℤˣ) 0 (JJ a₃) +
     X ^ e₂ * pVal (a₃ - a₁) * z4 (1 : ℤˣ) 0 (SS a₂ u₂) * z4 (1 : ℤˣ) 0 (JJ a₃) * z4 (1 : ℤˣ) 0 (JJ a₁) +
     X ^ e₃ * pVal (a₁ - a₂) * z4 (1 : ℤˣ) 0 (SS a₃ u₃) * z4 (1 : ℤˣ) 0 (JJ a₁) * z4 (1 : ℤˣ) 0 (JJ a₂) =
     -(X ^ eR * E5Z ^ 2 * pVal (a₁ - a₂) * pVal (a₂ - a₃) * pVal (a₃ - a₁))) /\
    (X ^ e₁ * pVal (a₂ - a₃) *
        (z4 (1 : ℤˣ) 0 (z19 (SS a₁ u₁)) * z4 (1 : ℤˣ) 0 (JJ a₂) * z4 (1 : ℤˣ) 0 (JJ a₃) +
         z4 (1 : ℤˣ) 0 (SS a₁ u₁) * z4 (1 : ℤˣ) 0 (z19 (JJ a₂)) * z4 (1 : ℤˣ) 0 (JJ a₃) +
         z4 (1 : ℤˣ) 0 (SS a₁ u₁) * z4 (1 : ℤˣ) 0 (JJ a₂) * z4 (1 : ℤˣ) 0 (z19 (JJ a₃))) +
     X ^ e₂ * pVal (a₃ - a₁) *
        (z4 (1 : ℤˣ) 0 (z19 (SS a₂ u₂)) * z4 (1 : ℤˣ) 0 (JJ a₃) * z4 (1 : ℤˣ) 0 (JJ a₁) +
         z4 (1 : ℤˣ) 0 (SS a₂ u₂) * z4 (1 : ℤˣ) 0 (z19 (JJ a₃)) * z4 (1 : ℤˣ) 0 (JJ a₁) +
         z4 (1 : ℤˣ) 0 (SS a₂ u₂) * z4 (1 : ℤˣ) 0 (JJ a₃) * z4 (1 : ℤˣ) 0 (z19 (JJ a₁))) +
     X ^ e₃ * pVal (a₁ - a₂) *
        (z4 (1 : ℤˣ) 0 (z19 (SS a₃ u₃)) * z4 (1 : ℤˣ) 0 (JJ a₁) * z4 (1 : ℤˣ) 0 (JJ a₂) +
         z4 (1 : ℤˣ) 0 (SS a₃ u₃) * z4 (1 : ℤˣ) 0 (z19 (JJ a₁)) * z4 (1 : ℤˣ) 0 (JJ a₂) +
         z4 (1 : ℤˣ) 0 (SS a₃ u₃) * z4 (1 : ℤˣ) 0 (JJ a₁) * z4 (1 : ℤˣ) 0 (z19 (JJ a₂))) = 0) := by
  intro u₁ u₂ u₃ e₁ e₂ e₃ eR
  have hbase := z124 a₁ a₂ a₃ ha₁ ha₂ ha₃ h12_1 h12_4 h23_1 h23_4 h31_1 h31_4
  dsimp only at hbase
  have hS1 := z141 a₁ u₁ ha₁ hu₁
  have hS2 := z141 a₂ u₂ ha₂ hu₂
  have hS3 := z141 a₃ u₃ ha₃ hu₃
  have hJ1 := z68 a₁ ha₁
  have hJ2 := z68 a₂ ha₂
  have hJ3 := z68 a₃ ha₃
  have hev4 : ∀ (c : PS ℤ) (A B C : TS ℤ),
      0 ≤ A.minSlope 0 -> 0 ≤ B.minSlope 0 -> 0 ≤ C.minSlope 0 ->
      z4 (1 : ℤˣ) 0 (z3 c * A * B * C) =
        c * z4 (1 : ℤˣ) 0 A * z4 (1 : ℤˣ) 0 B * z4 (1 : ℤˣ) 0 C := fun c A B C hA hB hC => by
    rw [z30 (1 : ℤˣ) 0 (z47 _ _ (z47 _ _ (z48 c) hA) hB) hC,
      z30 (1 : ℤˣ) 0 (z47 _ _ (z48 c) hA) hB,
      z30 (1 : ℤˣ) 0 (z48 c) hA, z76]
  have hd4 : ∀ (c : PS ℤ) (A B C : TS ℤ),
      0 ≤ A.minSlope 0 -> 0 ≤ B.minSlope 0 -> 0 ≤ C.minSlope 0 ->
      z4 (1 : ℤˣ) 0 (z19 (z3 c * A * B * C)) =
        c * (z4 (1 : ℤˣ) 0 (z19 A) * z4 (1 : ℤˣ) 0 B * z4 (1 : ℤˣ) 0 C +
             z4 (1 : ℤˣ) 0 A * z4 (1 : ℤˣ) 0 (z19 B) * z4 (1 : ℤˣ) 0 C +
             z4 (1 : ℤˣ) 0 A * z4 (1 : ℤˣ) 0 B * z4 (1 : ℤˣ) 0 (z19 C)) := by
    intro c A B C hA hB hC
    have hD : z19 (z3 c * A * B * C) =
        z3 c * z19 A * B * C + z3 c * A * z19 B * C + z3 c * A * B * z19 C := by
      simp only [z221, z116, zero_mul, zero_add]; ring
    rw [hD, z49, z49,
      hev4 c (z19 A) B C (z27 _ hA) hB hC,
      hev4 c A (z19 B) C hA (z27 _ hB) hC,
      hev4 c A B (z19 C) hA hB (z27 _ hC)]
    ring
  constructor
  . have h0 := congrArg (z4 (1 : ℤˣ) 0) hbase
    rw [z49, z49, z137, z76,
      hev4 _ _ _ _ hS1 hJ2 hJ3, hev4 _ _ _ _ hS2 hJ3 hJ1, hev4 _ _ _ _ hS3 hJ1 hJ2] at h0
    exact h0
  . have h1 := congrArg (fun x => z4 (1 : ℤˣ) 0 (z19 x)) hbase
    rw [z143, z143, z274, z116, neg_zero,
      z49, z49,
      show z4 (1 : ℤˣ) 0 (0 : TS ℤ) = 0 from by
        ext n; rw [evalZPS_coeff, map_zero, z1 (1 : ℤˣ) 0 0 (n : ℤ) ∅ (fun _ h => absurd rfl h), sum_empty],
      hd4 _ _ _ _ hS1 hJ2 hJ3, hd4 _ _ _ _ hS2 hJ3 hJ1, hd4 _ _ _ _ hS3 hJ1 hJ2] at h1
    exact h1
lemma z266 (a₂ a₃ : ℤ)
    (ha₂ : |a₂| ≤ 2) (ha₃ : |a₃| ≤ 2)
    (h12_1 : 1 ≤ |0 - a₂|) (h12_4 : |0 - a₂| ≤ 4)
    (h23_1 : 1 ≤ |a₂ - a₃|) (h23_4 : |a₂ - a₃| ≤ 4)
    (h31_1 : 1 ≤ |a₃ - 0|) (h31_4 : |a₃ - 0| ≤ 4)
    (hu₁ : |2 * 0 - a₂ - a₃ + 5| ≤ 11)
    (hu₂ : |2 * a₂ - a₃ - 0 + 5| ≤ 11)
    (hu₃ : |2 * a₃ - 0 - a₂ + 5| ≤ 11) :
    let u₁ : ℤ := 2 * 0 - a₂ - a₃
    let u₂ : ℤ := 2 * a₂ - a₃ - 0
    let u₃ : ℤ := 2 * a₃ - 0 - a₂
    let e₁ : ℕ := (20 + (0 - a₂) - shZ 0 - shZ a₂ - shZ a₃ - shZ (a₂ - a₃)).toNat
    let e₂ : ℕ := (20 + (a₂ - a₃) - shZ 0 - shZ a₂ - shZ a₃ - shZ (a₃ - 0)).toNat
    let e₃ : ℕ := (20 + (a₃ - 0) - shZ 0 - shZ a₂ - shZ a₃ - shZ (0 - a₂)).toNat
    X ^ e₁ * pVal (a₂ - a₃) *
        (z4 (1 : ℤˣ) 0 (z19 (z19 (SS 0 u₁))) * z4 (1 : ℤˣ) 0 (JJ a₂) * z4 (1 : ℤˣ) 0 (JJ a₃) +
         z4 (1 : ℤˣ) 0 (SS 0 u₁) * z4 (1 : ℤˣ) 0 (z19 (z19 (JJ a₂))) * z4 (1 : ℤˣ) 0 (JJ a₃) +
         z4 (1 : ℤˣ) 0 (SS 0 u₁) * z4 (1 : ℤˣ) 0 (JJ a₂) * z4 (1 : ℤˣ) 0 (z19 (z19 (JJ a₃))) +
         2 * (z4 (1 : ℤˣ) 0 (z19 (SS 0 u₁)) * z4 (1 : ℤˣ) 0 (z19 (JJ a₂)) * z4 (1 : ℤˣ) 0 (JJ a₃)) +
         2 * (z4 (1 : ℤˣ) 0 (z19 (SS 0 u₁)) * z4 (1 : ℤˣ) 0 (JJ a₂) * z4 (1 : ℤˣ) 0 (z19 (JJ a₃))) +
         2 * (z4 (1 : ℤˣ) 0 (SS 0 u₁) * z4 (1 : ℤˣ) 0 (z19 (JJ a₂)) * z4 (1 : ℤˣ) 0 (z19 (JJ a₃)))) +
    X ^ e₂ * pVal (a₃ - 0) *
        (z4 (1 : ℤˣ) 0 (SS a₂ u₂) * z4 (1 : ℤˣ) 0 (JJ a₃) * z4 (1 : ℤˣ) 0 (z19 (z19 (JJ 0))) +
         2 * (z4 (1 : ℤˣ) 0 (z19 (SS a₂ u₂)) * z4 (1 : ℤˣ) 0 (JJ a₃) * z4 (1 : ℤˣ) 0 (z19 (JJ 0))) +
         2 * (z4 (1 : ℤˣ) 0 (SS a₂ u₂) * z4 (1 : ℤˣ) 0 (z19 (JJ a₃)) * z4 (1 : ℤˣ) 0 (z19 (JJ 0)))) +
    X ^ e₃ * pVal (0 - a₂) *
        (z4 (1 : ℤˣ) 0 (SS a₃ u₃) * z4 (1 : ℤˣ) 0 (z19 (z19 (JJ 0))) * z4 (1 : ℤˣ) 0 (JJ a₂) +
         2 * (z4 (1 : ℤˣ) 0 (z19 (SS a₃ u₃)) * z4 (1 : ℤˣ) 0 (z19 (JJ 0)) * z4 (1 : ℤˣ) 0 (JJ a₂)) +
         2 * (z4 (1 : ℤˣ) 0 (SS a₃ u₃) * z4 (1 : ℤˣ) 0 (z19 (JJ 0)) * z4 (1 : ℤˣ) 0 (z19 (JJ a₂)))) = 0 := by
  intro u₁ u₂ u₃ e₁ e₂ e₃
  have hbase := z124 0 a₂ a₃ (by norm_num) ha₂ ha₃ h12_1 h12_4 h23_1 h23_4 h31_1 h31_4
  dsimp only at hbase
  have hS1 := z141 0 u₁ (by norm_num) hu₁
  have hS2 := z141 a₂ u₂ ha₂ hu₂
  have hS3 := z141 a₃ u₃ ha₃ hu₃
  have hJ1 := z68 0 (by norm_num)
  have hJ2 := z68 a₂ ha₂
  have hJ3 := z68 a₃ ha₃
  have hJ0_val : z4 (1 : ℤˣ) 0 (JJ 0) = 0 := by
    apply z244.mul_left_cancel
    rw [mul_zero]; change E5Z * z4 (1 : ℤˣ) 0 (z19^[0] (JJ 0)) = 0; dsimp only [JJ, shZ]
    rw [z65 0 0 (by norm_num) (z68 0 (by norm_num))]
    ext n; rw [coeff_mk, map_zero]
    have hsub : ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
        (if (if (0 : ℤ) < 0 then -(0 : ℤ) else 0) + 5 * (k * (k - 1) / 2) + 0 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) * k ^ 0 else 0) =
      ∑ k ∈ Icc (-(n : ℤ) - 4) ((n : ℤ) + 5),
        (if 5 * (k * (k - 1) / 2) = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) := by
      simp only [show (if (0 : ℤ) < 0 then -(0 : ℤ) else 0) = 0 by decide, zero_add, zero_mul, add_zero, pow_zero, mul_one]
      symm; refine sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun k _ hnot => if_neg ?_
      intro hk; apply hnot; refine mem_Icc.2 ?_; have h2 := z55 k; constructor <;> nlinarith
    rw [hsub]
    have hneg : ∑ k ∈ Icc (-(n : ℤ) - 4) ((n : ℤ) + 5), (if 5 * (k * (k - 1) / 2) = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
        -(∑ k ∈ Icc (-(n : ℤ) - 4) ((n : ℤ) + 5), (if 5 * (k * (k - 1) / 2) = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0)) := by
      rw [<- sum_neg_distrib]
      refine sum_bij (fun k _ => 1 - k) (fun k hk => mem_Icc.2 (by rw [mem_Icc] at hk; omega))
        (fun _ _ _ _ h => by omega) (fun k hk => ⟨1 - k, mem_Icc.2 (by rw [mem_Icc] at hk; omega), by ring⟩) fun k _ => ?_
      have htri : (1 - k) * (1 - k - 1) / 2 = k * (k - 1) / 2 := by rw [show (1 - k) * (1 - k - 1) = k * (k - 1) by ring]
      have hev : Even (1 - k) ↔ ¬Even k := by
        rcases even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        . exact ⟨fun ⟨a, ha⟩ => by omega, fun hnt => absurd ⟨j, rfl⟩ hnt⟩
        . exact ⟨fun _ ⟨a, ha⟩ => by omega, fun _ => ⟨-j, by ring⟩⟩
      rw [htri]
      by_cases h1 : 5 * (k * (k - 1) / 2) = (n : ℤ)
      . rw [if_pos h1, if_pos h1]
        by_cases h2 : Even k
        . rw [if_pos h2, if_neg (fun h => (hev.1 h) h2)]; rfl
        . rw [if_neg h2, if_pos (hev.2 h2)]
      . rw [if_neg h1, if_neg h1, neg_zero]
    omega
  have hev4 : ∀ (c : PS ℤ) (A B C : TS ℤ),
      0 ≤ A.minSlope 0 -> 0 ≤ B.minSlope 0 -> 0 ≤ C.minSlope 0 ->
      z4 (1 : ℤˣ) 0 (z3 c * A * B * C) =
        c * z4 (1 : ℤˣ) 0 A * z4 (1 : ℤˣ) 0 B * z4 (1 : ℤˣ) 0 C := fun c A B C hA hB hC => by
    rw [z30 (1 : ℤˣ) 0 (z47 _ _ (z47 _ _ (z48 c) hA) hB) hC,
      z30 (1 : ℤˣ) 0 (z47 _ _ (z48 c) hA) hB,
      z30 (1 : ℤˣ) 0 (z48 c) hA, z76]
  have hd2_4 : ∀ (c : PS ℤ) (A B C : TS ℤ),
      0 ≤ A.minSlope 0 -> 0 ≤ B.minSlope 0 -> 0 ≤ C.minSlope 0 ->
      z4 (1 : ℤˣ) 0 (z19 (z19 (z3 c * A * B * C))) =
        c * (z4 (1 : ℤˣ) 0 (z19 (z19 A)) * z4 (1 : ℤˣ) 0 B * z4 (1 : ℤˣ) 0 C +
             z4 (1 : ℤˣ) 0 A * z4 (1 : ℤˣ) 0 (z19 (z19 B)) * z4 (1 : ℤˣ) 0 C +
             z4 (1 : ℤˣ) 0 A * z4 (1 : ℤˣ) 0 B * z4 (1 : ℤˣ) 0 (z19 (z19 C)) +
             2 * (z4 (1 : ℤˣ) 0 (z19 A) * z4 (1 : ℤˣ) 0 (z19 B) * z4 (1 : ℤˣ) 0 C) +
             2 * (z4 (1 : ℤˣ) 0 (z19 A) * z4 (1 : ℤˣ) 0 B * z4 (1 : ℤˣ) 0 (z19 C)) +
             2 * (z4 (1 : ℤˣ) 0 A * z4 (1 : ℤˣ) 0 (z19 B) * z4 (1 : ℤˣ) 0 (z19 C))) := by
    intro c A B C hA hB hC
    have hD1 : z19 (z3 c * A * B * C) =
        z3 c * z19 A * B * C + z3 c * A * z19 B * C + z3 c * A * B * z19 C := by
      simp only [z221, z116, zero_mul, zero_add]; ring
    have hD2 : z19 (z19 (z3 c * A * B * C)) =
        z3 c * z19 (z19 A) * B * C +
        z3 c * A * z19 (z19 B) * C +
        z3 c * A * B * z19 (z19 C) +
        z3 (pC 2) * (z3 c * z19 A * z19 B * C) +
        z3 (pC 2) * (z3 c * z19 A * B * z19 C) +
        z3 (pC 2) * (z3 c * A * z19 B * z19 C) := by
      rw [hD1, z143, z143]
      simp only [z221, z116, zero_mul, zero_add]
      rw [<- z240]; ring
    have hev2 : ∀ (X : TS ℤ), 0 ≤ X.minSlope 0 ->
        z4 (1 : ℤˣ) 0 (z3 (pC 2) * X) = 2 * z4 (1 : ℤˣ) 0 X := fun X hX => by
      rw [z30 (1 : ℤˣ) 0 (z48 _) hX, z76, map_ofNat]
    rw [hD2, z49, z49, z49, z49, z49,
      hev2 _ (z47 _ _ (z47 _ _ (z47 _ _ (z48 c) (z27 _ hA)) (z27 _ hB)) hC),
      hev2 _ (z47 _ _ (z47 _ _ (z47 _ _ (z48 c) (z27 _ hA)) hB) (z27 _ hC)),
      hev2 _ (z47 _ _ (z47 _ _ (z47 _ _ (z48 c) hA) (z27 _ hB)) (z27 _ hC)),
      hev4 c (z19 (z19 A)) B C (z27 _ (z27 _ hA)) hB hC,
      hev4 c A (z19 (z19 B)) C hA (z27 _ (z27 _ hB)) hC,
      hev4 c A B (z19 (z19 C)) hA hB (z27 _ (z27 _ hC)),
      hev4 c (z19 A) (z19 B) C (z27 _ hA) (z27 _ hB) hC,
      hev4 c (z19 A) B (z19 C) (z27 _ hA) hB (z27 _ hC),
      hev4 c A (z19 B) (z19 C) hA (z27 _ hB) (z27 _ hC)]
    ring
  have h2 := congrArg (fun x => z4 (1 : ℤˣ) 0 (z19 (z19 x))) hbase
  rw [z143, z143, z274, z116, neg_zero,
    z143, z143, show z19 (0 : TS ℤ) = 0 from by
      apply z21; intro m d; rw [z103]; simp,
    z49, z49,
    show z4 (1 : ℤˣ) 0 (0 : TS ℤ) = 0 from by
      ext n; rw [evalZPS_coeff, map_zero, z1 (1 : ℤˣ) 0 0 (n : ℤ) ∅ (fun _ h => absurd rfl h), sum_empty],
    hd2_4 _ _ _ _ hS1 hJ2 hJ3, hd2_4 _ _ _ _ hS2 hJ3 hJ1, hd2_4 _ _ _ _ hS3 hJ1 hJ2] at h2
  rw [hJ0_val] at h2
  linear_combination h2
lemma scaled_P01 (a b c : ℤ)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2)
    (h12_1 : 1 ≤ |a - b|) (h12_4 : |a - b| ≤ 4)
    (h23_1 : 1 ≤ |b - c|) (h23_4 : |b - c| ≤ 4)
    (h31_1 : 1 ≤ |c - a|) (h31_4 : |c - a| ≤ 4)
    (hu1 : |2 * a - b - c + 5| ≤ 11) (hu2 : |2 * b - c - a + 5| ≤ 11) (hu3 : |2 * c - a - b + 5| ≤ 11) :
    let sg (k : ℤ) : ℤ := if Even k then 1 else -1
    let sh (x : ℤ) : ℤ := if x < 0 then -x else 0
    let J (r : ℕ) (x : ℤ) : PS ℤ := PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if sh x + 5 * (k * (k - 1) / 2) + x * k = (n : ℤ) then sg k * k ^ r else 0
    let S (r : ℕ) (x u : ℤ) : PS ℤ := PowerSeries.mk fun q => ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), ∑ m ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), let e := (q : ℤ) - (4 + sh x) - u * n - x * m; if 5 ∣ e then m ^ r * Fval (m - n) (e / 5 - n * (n + m + 1)) else 0
    let j (d : ℤ) := if d = 1 \/ d = 4 then J 0 1 else if d = 2 \/ d = 3 then J 0 2 else if d = -1 \/ d = -4 then -J 0 1 else -J 0 2
    let w x y z := X ^ (20 + (x - y) - sh x - sh y - sh z - sh (y - z)).toNat * j (y - z)
    let t0 x y z := w x y z * S 0 x (2 * x - y - z) * J 0 y * J 0 z
    let t1 x y z := let u := 2 * x - y - z; w x y z * (S 1 x u * J 0 y * J 0 z + S 0 x u * (J 1 y * J 0 z + J 0 y * J 1 z))
    t0 a b c + t0 b c a + t0 c a b = -(X ^ (24 - sh (a - b) - sh (b - c) - sh (c - a)).toNat * E5Z ^ 3 * j (a - b) * j (b - c) * j (c - a)) /\ t1 a b c + t1 b c a + t1 c a b = 0 := by
  intro sg sh J S j w t0 t1
  have hbase := z297 a b c ha hb hc h12_1 h12_4 h23_1 h23_4 h31_1 h31_4 hu1 hu2 hu3
  dsimp only at hbase
  have hJ_eq : ∀ r x, |x| ≤ 2 -> J r x = E5Z * z4 (1 : ℤˣ) 0 (z19^[r] (JJ x)) := fun r x hx =>
    (z65 r x hx (z68 x hx)).symm
  have hS_eq : ∀ r x u, |x| ≤ 2 -> |u + 5| ≤ 11 -> S r x u = E5Z * z4 (1 : ℤˣ) 0 (z19^[r] (SS x u)) := fun r x u hx hu =>
    (z119 r x u hx hu).symm
  have hj_eq : ∀ d : ℤ, j d = E5Z * pVal d := fun d => by
    dsimp only [j, pVal]
    have h1 : J 0 1 = E5Z * P1Z := by rw [hJ_eq 0 1 (by norm_num)]; simpa [pVal] using congrArg (E5Z * ·) (z162 1 (by norm_num) (by norm_num)).2
    have h2 : J 0 2 = E5Z * P2Z := by rw [hJ_eq 0 2 (by norm_num)]; simpa [pVal] using congrArg (E5Z * ·) (z162 2 (by norm_num) (by norm_num)).2
    split_ifs
    . exact h1
    . exact h2
    . rw [mul_neg, h1]
    . rw [mul_neg, h2]
  have he2 : 20 + (b - c) - sh b - sh c - sh a - sh (c - a) = 20 + (b - c) - sh a - sh b - sh c - sh (c - a) := by ring
  have he3 : 20 + (c - a) - sh c - sh a - sh b - sh (a - b) = 20 + (c - a) - sh a - sh b - sh c - sh (a - b) := by ring
  dsimp only [t0, t1, w]
  rw [he2, he3, hj_eq, hj_eq, hj_eq,
      hS_eq 0 a _ ha hu1, hS_eq 0 b _ hb hu2, hS_eq 0 c _ hc hu3,
      hS_eq 1 a _ ha hu1, hS_eq 1 b _ hb hu2, hS_eq 1 c _ hc hu3,
      hJ_eq 0 a ha, hJ_eq 0 b hb, hJ_eq 0 c hc,
      hJ_eq 1 a ha, hJ_eq 1 b hb, hJ_eq 1 c hc]
  simp only [Function.iterate_zero, Function.iterate_one, id_eq]
  have hsh_eq : sh = shZ := rfl; rw [hsh_eq]
  exact ⟨by linear_combination E5Z ^ 4 * hbase.1, by linear_combination E5Z ^ 4 * hbase.2⟩
lemma scaled_Q (b c : ℤ)
    (hb : |b| ≤ 2) (hc : |c| ≤ 2)
    (h12_1 : 1 ≤ |0 - b|) (h12_4 : |0 - b| ≤ 4)
    (h23_1 : 1 ≤ |b - c|) (h23_4 : |b - c| ≤ 4)
    (h31_1 : 1 ≤ |c - 0|) (h31_4 : |c - 0| ≤ 4)
    (hu1 : |2 * 0 - b - c + 5| ≤ 11) (hu2 : |2 * b - c - 0 + 5| ≤ 11) (hu3 : |2 * c - 0 - b + 5| ≤ 11) :
    let sg (k : ℤ) : ℤ := if Even k then 1 else -1
    let sh (x : ℤ) : ℤ := if x < 0 then -x else 0
    let J (r : ℕ) (x : ℤ) : PS ℤ := PowerSeries.mk fun n => ∑ k ∈ Icc (-(n : ℤ) - 5) ((n : ℤ) + 5), if sh x + 5 * (k * (k - 1) / 2) + x * k = (n : ℤ) then sg k * k ^ r else 0
    let S (r : ℕ) (x u : ℤ) : PS ℤ := PowerSeries.mk fun q => ∑ n ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), ∑ m ∈ Icc (-(q : ℤ) - 15) ((q : ℤ) + 15), let e := (q : ℤ) - (4 + sh x) - u * n - x * m; if 5 ∣ e then m ^ r * Fval (m - n) (e / 5 - n * (n + m + 1)) else 0
    let j (d : ℤ) := if d = 1 \/ d = 4 then J 0 1 else if d = 2 \/ d = 3 then J 0 2 else if d = -1 \/ d = -4 then -J 0 1 else -J 0 2
    let w e d := X ^ (e - sh b - sh c - sh d).toNat * j d
    let s := S 0 0 (-b - c); let s1 := S 1 0 (-b - c); let g a d u := S 0 a u * J 0 d * J 2 0 + 2 * (S 1 a u * J 0 d + S 0 a u * J 1 d) * J 1 0
    w (20 - b) (b - c) * (S 2 0 (-b - c) * J 0 b * J 0 c + s * (J 2 b * J 0 c + J 0 b * J 2 c) + 2 * (s1 * (J 1 b * J 0 c + J 0 b * J 1 c) + s * J 1 b * J 1 c)) +
    w (20 + b - c) c * g b c (2 * b - c) + w (20 + c) (-b) * g c b (2 * c - b) = 0 := by
  intro sg sh J S j w s s1 g
  have hbase := z266 b c hb hc h12_1 h12_4 h23_1 h23_4 h31_1 h31_4 hu1 hu2 hu3
  dsimp only at hbase
  have hJ_eq : ∀ r x, |x| ≤ 2 -> J r x = E5Z * z4 (1 : ℤˣ) 0 (z19^[r] (JJ x)) := fun r x hx =>
    (z65 r x hx (z68 x hx)).symm
  have hS_eq : ∀ r x u, |x| ≤ 2 -> |u + 5| ≤ 11 -> S r x u = E5Z * z4 (1 : ℤˣ) 0 (z19^[r] (SS x u)) := fun r x u hx hu =>
    (z119 r x u hx hu).symm
  have hj_eq : ∀ d : ℤ, j d = E5Z * pVal d := fun d => by
    dsimp only [j, pVal]
    have h1 : J 0 1 = E5Z * P1Z := by rw [hJ_eq 0 1 (by norm_num)]; simpa [pVal] using congrArg (E5Z * ·) (z162 1 (by norm_num) (by norm_num)).2
    have h2 : J 0 2 = E5Z * P2Z := by rw [hJ_eq 0 2 (by norm_num)]; simpa [pVal] using congrArg (E5Z * ·) (z162 2 (by norm_num) (by norm_num)).2
    split_ifs
    . exact h1
    . exact h2
    . rw [mul_neg, h1]
    . rw [mul_neg, h2]
  have hsh0 : sh 0 = 0 := rfl
  have he1 : 20 + (0 - b) - sh 0 - sh b - sh c - sh (b - c) = 20 - b - sh b - sh c - sh (b - c) := by rw [hsh0]; ring
  have he2 : 20 + (b - c) - sh 0 - sh b - sh c - sh (c - 0) = 20 + b - c - sh b - sh c - sh c := by simp only [hsh0, sub_zero]; ring
  have he3 : 20 + (c - 0) - sh 0 - sh b - sh c - sh (0 - b) = 20 + c - sh b - sh c - sh (-b) := by simp only [hsh0, sub_zero, zero_sub]
  have hu1' : 2 * 0 - b - c = -b - c := by ring
  have hu2' : 2 * b - c - 0 = 2 * b - c := by ring
  have hu3' : 2 * c - 0 - b = 2 * c - b := by ring
  dsimp only [shZ] at hbase
  rw [he1, he2, he3, hu1', hu2', hu3', sub_zero, zero_sub] at hbase
  dsimp only [w, s, s1, g]
  rw [hj_eq, hj_eq, hj_eq,
      hS_eq 0 0 _ (by norm_num) (by simpa [hu1'] using hu1), hS_eq 1 0 _ (by norm_num) (by simpa [hu1'] using hu1), hS_eq 2 0 _ (by norm_num) (by simpa [hu1'] using hu1),
      hS_eq 0 b _ hb (by simpa [hu2'] using hu2), hS_eq 1 b _ hb (by simpa [hu2'] using hu2),
      hS_eq 0 c _ hc (by simpa [hu3'] using hu3), hS_eq 1 c _ hc (by simpa [hu3'] using hu3),
      hJ_eq 1 0 (by norm_num), hJ_eq 2 0 (by norm_num),
      hJ_eq 0 b hb, hJ_eq 1 b hb, hJ_eq 2 b hb,
      hJ_eq 0 c hc, hJ_eq 1 c hc, hJ_eq 2 c hc]
  simp only [Function.iterate_zero, Function.iterate_succ, Function.comp_apply, id_eq]
  linear_combination E5Z ^ 4 * hbase
end LeafASD3

theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_arxiv_2005_01272_R2_H2_R1_H3_R1.H3]
  have heu : (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
      LeafASD3.eulerProd (K := ℤ) := LeafASD3.eu_pent_eq_eulerProd
  have hE5 : (PowerSeries.mk fun n => if 5 ∣ n then PowerSeries.coeff (n / 5) LeafASD3.eulerProd else 0) =
      LeafASD3.E5Z := by
    ext n; rw [PowerSeries.coeff_mk, LeafASD3.E5Z, LeafASD3.psPow_coeff]
  simp only [heu, hE5]
  refine ⟨LeafASD3.scaled_P01 1 (-2) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    LeafASD3.scaled_P01 1 2 (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    LeafASD3.scaled_P01 0 (-2) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    LeafASD3.scaled_P01 0 2 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    LeafASD3.scaled_Q (-2) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    LeafASD3.scaled_Q 2 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    LeafASD3.scaled_Q 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    LeafASD3.scaled_Q 2 (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
