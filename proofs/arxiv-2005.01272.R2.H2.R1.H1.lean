import OMAReductions.R_arxiv_2005_01272_R2_H2_R1

namespace LeafMod5Base
open OMA.S_arxiv_2005_01272

lemma tri_even_dvd (m : ℤ) : (2 : ℤ) ∣ m * (m - 1) := by
  rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t * (m - 1), by rw [ht]; ring⟩
  · exact ⟨m * t, by rw [ht]; ring⟩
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
  coeff : ℤ → ℤ → K
  finite_below : ∀ r N : ℤ, { p : ℤ × ℤ | p.2 + r * p.1 ≤ N ∧ coeff p.1 p.2 ≠ 0 }.Finite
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
  · by_cases hle : n + r * m ≤ 0
    · have hmem : (m, n) ∈ (f.finite_below r 0).toFinset :=
        (Set.Finite.mem_toFinset _).2 ⟨by dsimp only; exact hle, h⟩
      exact Finset.inf'_le (fun p : ℤ × ℤ => p.2 + r * p.1) hmem
    · obtain ⟨p, hp⟩ := hs
      have hp0 : p.2 + r * p.1 ≤ 0 := ((Set.Finite.mem_toFinset _).1 hp).1
      exact le_trans (Finset.inf'_le (fun p : ℤ × ℤ => p.2 + r * p.1) hp) (le_trans hp0 (by omega))
  · by_contra hlt
    push Not at hlt
    have hmem : (m, n) ∈ (f.finite_below r 0).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨by dsimp only; exact le_of_lt hlt, h⟩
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
  coeff := fun m n => by classical exact if m = a ∧ n = b then c else 0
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
    · right; refine ⟨hle, ?_⟩; intro hg; apply hne; simp [hf, hg]
    · left; exact ⟨hle, hf⟩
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
    { p : ℤ × ℤ | f.coeff p.1 p.2 ≠ 0 ∧ g.coeff (m - p.1) (n - p.2) ≠ 0 }.Finite := by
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
      exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨⟨m1, n1⟩, hp, _⟩
    have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
    have hbf : f.minSlope r ≤ n1 + r * m1 := f.minSlope_le r hf
    have hbg : g.minSlope r ≤ (n - n1) + r * (m - m1) := g.minSlope_le r hg
    have hsum : (n1 + r * m1) + ((n - n1) + r * (m - m1)) = n + r * m := by ring
    have h1 : n1 + r * m1 ≤ N - g.minSlope r := by linarith
    have h2 : (n - n1) + r * (m - m1) ≤ N - f.minSlope r := by linarith
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨((m1, n1), (m - m1, n - n1)), ?_, by simp⟩)
    exact Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨by dsimp only; exact h1, hf⟩,
      (Set.Finite.mem_toFinset _).2 ⟨by dsimp only; exact h2, hg⟩⟩
lemma mul_coeff_eq_sum [Semiring K] (f g : ThetaSeries K) (m n : ℤ)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 → g.coeff (m - p.1) (n - p.2) ≠ 0 → p ∈ S) :
    (mul f g).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) := by
  classical
  change ∑ p ∈ (mul_support_finite f g m n).toFinset, _ = _
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact hS p hf hg
  · intro p _ hp
    rw [Set.Finite.mem_toFinset] at hp
    change ¬ (f.coeff p.1 p.2 ≠ 0 ∧ g.coeff (m - p.1) (n - p.2) ≠ 0) at hp
    by_cases hf : f.coeff p.1 p.2 = 0
    · simp [hf]
    · have hg : g.coeff (m - p.1) (n - p.2) = 0 := by tauto
      simp [hg]
lemma mul_coeff_eq_sum_pairs [Semiring K] (f g : ThetaSeries K) (m n : ℤ)
    (Sf Sg : Finset (ℤ × ℤ))
    (hSf : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 → g.coeff (m - p.1) (n - p.2) ≠ 0 → p ∈ Sf)
    (hSg : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 → g.coeff (m - p.1) (n - p.2) ≠ 0 →
      (m - p.1, n - p.2) ∈ Sg) :
    (mul f g).coeff m n =
      ∑ p ∈ Sf, ∑ q ∈ Sg, if p.1 + q.1 = m ∧ p.2 + q.2 = n then f.coeff p.1 p.2 * g.coeff q.1 q.2 else 0 := by
  classical
  rw [mul_coeff_eq_sum f g m n Sf hSf]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hfg : f.coeff p.1 p.2 ≠ 0 ∧ g.coeff (m - p.1) (n - p.2) ≠ 0
  · have hmem : (m - p.1, n - p.2) ∈ Sg := hSg p hfg.1 hfg.2
    rw [Finset.sum_eq_single (m - p.1, n - p.2)]
    · simp
    · intro q _ hne
      have : ¬ (p.1 + q.1 = m ∧ p.2 + q.2 = n) := by
        rintro ⟨h1, h2⟩; apply hne; ext <;> omega
      simp [this]
    · intro hnot; exact absurd hmem hnot
  · have hzero : f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) = 0 := by
      by_cases hf : f.coeff p.1 p.2 = 0
      · simp [hf]
      · have hg : g.coeff (m - p.1) (n - p.2) = 0 := by tauto
        simp [hg]
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with heq
    · have hq1 : q.1 = m - p.1 := by omega
      have hq2 : q.2 = n - p.2 := by omega
      rw [hq1, hq2, hzero]
    · rfl
lemma mul_comm_aux [CommSemiring K] (f g : ThetaSeries K) : mul f g = mul g f := by
  classical
  apply eq_iff; intro m n
  let sf := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  let sg := (g.finite_below 0 (n - f.minSlope 0)).toFinset
  have hL := mul_coeff_eq_sum_pairs f g m n sf sg
    (fun p hf hg => by
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩)
    (fun p hf hg => by
      have hbf := f.minSlope_le 0 hf; simp only [zero_mul, add_zero] at hbf
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hg⟩)
  have hR := mul_coeff_eq_sum_pairs g f m n sg sf
    (fun q hg hf => by
      have hbf := f.minSlope_le 0 hf; simp only [zero_mul, add_zero] at hbf
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hg⟩)
    (fun q hg hf => by
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩)
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.1 + q.1 = m ∧ p.2 + q.2 = n
  · have h' : q.1 + p.1 = m ∧ q.2 + p.2 = n := ⟨by omega, by omega⟩
    simp [h, h', mul_comm]
  · have h' : ¬ (q.1 + p.1 = m ∧ q.2 + p.2 = n) := by rintro ⟨h1, h2⟩; exact h ⟨by omega, by omega⟩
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
        if p.1 + q.1 + r.1 = m ∧ p.2 + q.2 + r.2 = n
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
    rw [mul_coeff_eq_sum_pairs (mul f g) h m n sfg sh]
    · have hstep : ∀ u ∈ sfg, ∀ r ∈ sh,
          (if u.1 + r.1 = m ∧ u.2 + r.2 = n then (mul f g).coeff u.1 u.2 * h.coeff r.1 r.2 else 0) =
          ∑ p ∈ sf, ∑ q ∈ sg,
            if (p.1 + q.1 = u.1 ∧ p.2 + q.2 = u.2) ∧ (u.1 + r.1 = m ∧ u.2 + r.2 = n)
            then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
        intro u _ r hr
        by_cases hur : u.1 + r.1 = m ∧ u.2 + r.2 = n
        · have hrle : h.minSlope 0 ≤ r.2 := by
            have hr' := ((Set.Finite.mem_toFinset _).1 hr).2
            have := h.minSlope_le 0 hr'; simp only [zero_mul, add_zero] at this; exact this
          rw [if_pos hur]
          rw [mul_coeff_eq_sum_pairs f g u.1 u.2 sf sg]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hpq : p.1 + q.1 = u.1 ∧ p.2 + q.2 = u.2
            · simp [hpq, hur]
            · simp [hpq]
          · intro p hf hg
            have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
            exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
          · intro p hf hg
            have hbf := f.minSlope_le 0 hf; simp only [zero_mul, add_zero] at hbf
            exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hg⟩
        · rw [if_neg hur]
          symm
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
          simp [hur]
      trans ∑ u ∈ sfg, ∑ r ∈ sh, ∑ p ∈ sf, ∑ q ∈ sg,
        if (p.1 + q.1 = u.1 ∧ p.2 + q.2 = u.2) ∧ (u.1 + r.1 = m ∧ u.2 + r.2 = n)
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0
      · exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun r hr => hstep u hu r hr
      · trans ∑ p ∈ sf, ∑ q ∈ sg, ∑ r ∈ sh, ∑ u ∈ sfg,
          if (p.1 + q.1 = u.1 ∧ p.2 + q.2 = u.2) ∧ (u.1 + r.1 = m ∧ u.2 + r.2 = n)
          then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0
        · rw [Finset.sum_comm]
          trans ∑ r ∈ sh, ∑ p ∈ sf, ∑ q ∈ sg, ∑ u ∈ sfg,
            if (p.1 + q.1 = u.1 ∧ p.2 + q.2 = u.2) ∧ (u.1 + r.1 = m ∧ u.2 + r.2 = n)
            then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq =>
            Finset.sum_congr rfl fun r _ => ?_
          have hmem : (p.1 + q.1, p.2 + q.2) ∈ sfg :=
            Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩
          rw [Finset.sum_eq_single (p.1 + q.1, p.2 + q.2)]
          · simp
          · intro u _ hne
            have : ¬ ((p.1 + q.1 = u.1 ∧ p.2 + q.2 = u.2) ∧ (u.1 + r.1 = m ∧ u.2 + r.2 = n)) := by
              rintro ⟨⟨h1, h2⟩, _⟩; apply hne; ext <;> omega
            simp [this]
          · intro hnot; exact absurd hmem hnot
    · intro u hfg hh
      have hex : ∃ p ∈ (mul_support_finite f g u.1 u.2).toFinset,
          f.coeff p.1 p.2 * g.coeff (u.1 - p.1) (u.2 - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hfg (Finset.sum_eq_zero hall)
      rcases hex with ⟨p, hp, _⟩
      have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
      have hbf := f.minSlope_le 0 hf; have hbg := g.minSlope_le 0 hg; have hbh := h.minSlope_le 0 hh
      simp only [zero_mul, add_zero] at hbf hbg hbh
      refine Finset.mem_image.2 ⟨(p, (u.1 - p.1, u.2 - p.2)), Finset.mem_product.2 ⟨?_, ?_⟩, by simp⟩
      · exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
      · exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hg⟩
    · intro u hfg hh
      have hex : ∃ p ∈ (mul_support_finite f g u.1 u.2).toFinset,
          f.coeff p.1 p.2 * g.coeff (u.1 - p.1) (u.2 - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hfg (Finset.sum_eq_zero hall)
      rcases hex with ⟨p, hp, _⟩
      have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
      have hbf := f.minSlope_le 0 hf; have hbg := g.minSlope_le 0 hg
      simp only [zero_mul, add_zero] at hbf hbg
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hh⟩
  have hRHS : (mul f (mul g h)).coeff m n =
      ∑ p ∈ sf, ∑ q ∈ sg, ∑ r ∈ sh,
        if p.1 + q.1 + r.1 = m ∧ p.2 + q.2 + r.2 = n
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
    rw [mul_coeff_eq_sum_pairs f (mul g h) m n sf sgh]
    · have hstep : ∀ p ∈ sf, ∀ v ∈ sgh,
          (if p.1 + v.1 = m ∧ p.2 + v.2 = n then f.coeff p.1 p.2 * (mul g h).coeff v.1 v.2 else 0) =
          ∑ q ∈ sg, ∑ r ∈ sh,
            if (q.1 + r.1 = v.1 ∧ q.2 + r.2 = v.2) ∧ (p.1 + v.1 = m ∧ p.2 + v.2 = n)
            then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0 := by
        intro p hp v _
        by_cases hpv : p.1 + v.1 = m ∧ p.2 + v.2 = n
        · have hple : f.minSlope 0 ≤ p.2 := by
            have hp' := ((Set.Finite.mem_toFinset _).1 hp).2
            have := f.minSlope_le 0 hp'; simp only [zero_mul, add_zero] at this; exact this
          rw [if_pos hpv]
          rw [mul_coeff_eq_sum_pairs g h v.1 v.2 sg sh]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hqr : q.1 + r.1 = v.1 ∧ q.2 + r.2 = v.2
            · simp [hqr, hpv, mul_assoc]
            · simp [hqr]
          · intro q hg hh
            have hbh := h.minSlope_le 0 hh; simp only [zero_mul, add_zero] at hbh
            exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hg⟩
          · intro q hg hh
            have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
            exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hh⟩
        · rw [if_neg hpv]
          symm
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
          simp [hpv]
      refine Finset.sum_congr rfl fun p hp => ?_
      trans ∑ v ∈ sgh, ∑ q ∈ sg, ∑ r ∈ sh,
        if (q.1 + r.1 = v.1 ∧ q.2 + r.2 = v.2) ∧ (p.1 + v.1 = m ∧ p.2 + v.2 = n)
        then f.coeff p.1 p.2 * g.coeff q.1 q.2 * h.coeff r.1 r.2 else 0
      · exact Finset.sum_congr rfl fun v hv => hstep p hp v hv
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hmem : (q.1 + r.1, q.2 + r.2) ∈ sgh :=
          Finset.mem_image.2 ⟨(q, r), Finset.mem_product.2 ⟨hq, hr⟩, rfl⟩
        rw [Finset.sum_eq_single (q.1 + r.1, q.2 + r.2)]
        · have heq : (p.1 + (q.1 + r.1) = m ∧ p.2 + (q.2 + r.2) = n) ↔
              (p.1 + q.1 + r.1 = m ∧ p.2 + q.2 + r.2 = n) := by omega
          simp [heq]
        · intro v _ hne
          have : ¬ ((q.1 + r.1 = v.1 ∧ q.2 + r.2 = v.2) ∧ (p.1 + v.1 = m ∧ p.2 + v.2 = n)) := by
            rintro ⟨⟨h1, h2⟩, _⟩; apply hne; ext <;> omega
          simp [this]
        · intro hnot; exact absurd hmem hnot
    · intro p hf hgh
      have hex : ∃ q ∈ (mul_support_finite g h (m - p.1) (n - p.2)).toFinset,
          g.coeff q.1 q.2 * h.coeff (m - p.1 - q.1) (n - p.2 - q.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hgh (Finset.sum_eq_zero hall)
      rcases hex with ⟨q, hq, _⟩
      have ⟨hg, hh⟩ := (Set.Finite.mem_toFinset _).1 hq
      have hbg := g.minSlope_le 0 hg; have hbh := h.minSlope_le 0 hh
      simp only [zero_mul, add_zero] at hbg hbh
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
    · intro p hf hgh
      have hex : ∃ q ∈ (mul_support_finite g h (m - p.1) (n - p.2)).toFinset,
          g.coeff q.1 q.2 * h.coeff (m - p.1 - q.1) (n - p.2 - q.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hgh (Finset.sum_eq_zero hall)
      rcases hex with ⟨q, hq, _⟩
      have ⟨hg, hh⟩ := (Set.Finite.mem_toFinset _).1 hq
      have hbf := f.minSlope_le 0 hf; have hbg := g.minSlope_le 0 hg; have hbh := h.minSlope_le 0 hh
      simp only [zero_mul, add_zero] at hbf hbg hbh
      refine Finset.mem_image.2 ⟨(q, (m - p.1 - q.1, n - p.2 - q.2)),
        Finset.mem_product.2 ⟨?_, ?_⟩, by ext <;> simp⟩
      · exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hg⟩
      · exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hh⟩
  rw [hLHS, hRHS]
lemma left_distrib_aux [Semiring K] (f g h : ThetaSeries K) :
    mul f (add g h) = add (mul f g) (mul f h) := by
  classical
  apply eq_iff; intro m n
  let S := (f.finite_below 0 (n - min (g.minSlope 0) (h.minSlope 0))).toFinset
  have hL : (mul f (add g h)).coeff m n =
      ∑ p ∈ S, f.coeff p.1 p.2 * (g.coeff (m - p.1) (n - p.2) + h.coeff (m - p.1) (n - p.2)) := by
    refine mul_coeff_eq_sum f (add g h) m n S fun p hf hgh => ?_
    have : g.coeff (m - p.1) (n - p.2) ≠ 0 ∨ h.coeff (m - p.1) (n - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; apply hgh; change _ + _ = 0; simp [hall.1, hall.2]
    rcases this with hg | hh
    · have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
    · have hbh := h.minSlope_le 0 hh; simp only [zero_mul, add_zero] at hbh
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
  have h1 : (mul f g).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) := by
    refine mul_coeff_eq_sum f g m n S fun p hf hg => ?_
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
  have h2 : (mul f h).coeff m n = ∑ p ∈ S, f.coeff p.1 p.2 * h.coeff (m - p.1) (n - p.2) := by
    refine mul_coeff_eq_sum f h m n S fun p hf hh => ?_
    have hbh := h.minSlope_le 0 hh; simp only [zero_mul, add_zero] at hbh
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
  change (mul f (add g h)).coeff m n = (mul f g).coeff m n + (mul f h).coeff m n
  rw [hL, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => mul_add _ _ _
lemma mul_monomial_left [Semiring K] (a b : ℤ) (c : K) (f : ThetaSeries K) (m n : ℤ) :
    (mul (monomial a b c) f).coeff m n = c * f.coeff (m - a) (n - b) := by
  classical
  rw [mul_coeff_eq_sum (monomial a b c) f m n {(a, b)}]
  · simp [monomial]
  · intro p hp _
    simp only [Finset.mem_singleton]
    by_contra hne
    apply hp
    change (if p.1 = a ∧ p.2 = b then c else 0) ≠ 0 at hp
    have : ¬ (p.1 = a ∧ p.2 = b) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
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
    · simp
    · intro _ hp _; exact absurd rfl hp
  mul_zero := fun f => by
    change mul f zero = zero
    rw [mul_comm_aux]
    exact eq_iff fun m n => by
      change (mul zero f).coeff m n = 0
      rw [mul_coeff_eq_sum zero f m n ∅]
      · simp
      · intro _ hp _; exact absurd rfl hp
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
  · rfl
  · omega
  · omega
  · simp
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
  · rfl
  · rcases h1 with ⟨rfl, h1b⟩; omega
  · rcases h2 with ⟨rfl, h2b⟩; omega
  · rfl
lemma shiftZ_mul [CommRing K] (r : ℤ) (f g : ThetaSeries K) :
    shiftZ r (f * g) = shiftZ r f * shiftZ r g := by
  classical
  apply eq_iff; intro m n
  let sf := (f.finite_below r (n - g.minSlope r)).toFinset
  let sf' := sf.image (fun p : ℤ × ℤ => (p.1, p.2 + r * p.1))
  change (mul f g).coeff m (n - r * m) = (mul (shiftZ r f) (shiftZ r g)).coeff m n
  rw [mul_coeff_eq_sum f g m (n - r * m) sf]
  · rw [mul_coeff_eq_sum (shiftZ r f) (shiftZ r g) m n sf']
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp only [shiftZ_coeff]
        congr 2
        · ring
        · ring
      · intro p1 _ p2 _ heq
        simp only [Prod.mk.injEq] at heq
        have h1 : p1.1 = p2.1 := heq.1
        have h2 : p1.2 = p2.2 := by have := heq.2; rw [h1] at this; omega
        exact Prod.ext h1 h2
    · intro p hf hg
      have hbg := g.minSlope_le r hg
      have hsum : (p.2 - r * p.1 + r * p.1) + ((n - p.2 - r * (m - p.1)) + r * (m - p.1)) = n := by ring
      have hle : (p.2 - r * p.1) + r * p.1 ≤ n - g.minSlope r := by linarith
      refine Finset.mem_image.2 ⟨(p.1, p.2 - r * p.1), ?_, by simp⟩
      exact (Set.Finite.mem_toFinset _).2 ⟨by dsimp only; exact hle, hf⟩
  · intro p hf hg
    have hbg := g.minSlope_le r hg
    have hsum : (p.2 + r * p.1) + ((n - r * m - p.2) + r * (m - p.1)) = n := by ring
    exact (Set.Finite.mem_toFinset _).2 ⟨by linarith, hf⟩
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
  have hinf : ({ p : ℤ × ℤ | p.2 + 0 * p.1 ≤ n ∧ f.coeff p.1 p.2 ≠ 0 }).Infinite := by
    let g : ℕ → ℤ × ℤ := fun k =>
      if 0 < r * m then (m, n - (k : ℤ) * (r * m)) else (m, n - (-(k : ℤ)) * (r * m))
    refine Set.infinite_of_injective_forall_mem (f := g) ?_ ?_
    · intro k1 k2 heq
      dsimp only [g] at heq
      split_ifs at heq with hpos
      · have h2 : n - (k1 : ℤ) * (r * m) = n - (k2 : ℤ) * (r * m) := congrArg Prod.snd heq
        have h3 : ((k1 : ℤ) - (k2 : ℤ)) * (r * m) = 0 := by linarith
        have h4 : (k1 : ℤ) = (k2 : ℤ) := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hrm)
        exact Int.ofNat.inj h4
      · have h2 : n - (-(k1 : ℤ)) * (r * m) = n - (-(k2 : ℤ)) * (r * m) := congrArg Prod.snd heq
        have h3 : ((k2 : ℤ) - (k1 : ℤ)) * (r * m) = 0 := by linarith
        have h4 : (k2 : ℤ) = (k1 : ℤ) := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hrm)
        exact (Int.ofNat.inj h4).symm
    · intro k
      dsimp only [g]
      split_ifs with hpos
      · refine ⟨?_, ?_⟩
        · simp only [zero_mul, add_zero]
          have : (0 : ℤ) ≤ (k : ℤ) * (r * m) := mul_nonneg (Int.natCast_nonneg k) (le_of_lt hpos)
          linarith
        · rw [hstep (k : ℤ)]; exact hne
      · refine ⟨?_, ?_⟩
        · simp only [zero_mul, add_zero]
          have hneg : r * m < 0 := lt_of_le_of_ne (not_lt.1 hpos) hrm
          have : (0 : ℤ) ≤ (-(k : ℤ)) * (r * m) :=
            mul_nonneg_of_nonpos_of_nonpos (by omega) (le_of_lt hneg)
          linarith
        · rw [hstep (-(k : ℤ))]; exact hne
  exact hinf (f.finite_below 0 n)
theorem liouville_zero_pos [CommRing K] {r d s : ℤ} (hr : 0 < r) (hd : 0 < d) (c : K)
    {f : ThetaSeries K} (h : shiftZ r f = monomial d s c * f) : f = 0 := by
  apply eq_iff; intro m0 n0
  rw [zero_coeff]
  by_contra hne
  have hstep : ∀ m n : ℤ, f.coeff m n ≠ 0 → f.coeff (m - d) (n + r * m - s) ≠ 0 := by
    intro m n hmn
    have heq : (shiftZ r f).coeff m (n + r * m) = (monomial d s c * f).coeff m (n + r * m) := by rw [h]
    simp only [shiftZ_coeff, monomial_mul_coeff, add_sub_cancel_right] at heq
    intro h0
    apply hmn
    rw [heq, h0, mul_zero]
  let mk : ℕ → ℤ := fun k => m0 - (k : ℤ) * d
  let nk : ℕ → ℤ := fun k =>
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
    have ht0 : 0 ≤ t := Int.natCast_nonneg _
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
  have hinf : ({ p : ℤ × ℤ | p.2 + 0 * p.1 ≤ n0 ∧ f.coeff p.1 p.2 ≠ 0 }).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (mk (k + K0), nk (k + K0))) ?_ ?_
    · intro k1 k2 heq
      have h1 : mk (k1 + K0) = mk (k2 + K0) := congrArg Prod.fst heq
      dsimp [mk] at h1
      have h1' : ((k1 + K0 : ℕ) : ℤ) * d = ((k2 + K0 : ℕ) : ℤ) * d := by
        push_cast at h1 ⊢; linarith
      have : ((k1 + K0 : ℕ) : ℤ) = ((k2 + K0 : ℕ) : ℤ) := mul_right_cancel₀ (ne_of_gt hd) h1'
      omega
    · intro k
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
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h3
    exact h3
noncomputable def jTheta [CommRing K] : ThetaSeries K where
  coeff := fun m n => by
    classical
    exact if n = m * (m - 1) / 2 then (if Even m then 1 else -1) else 0
  finite_below := fun r N => by
    let B : ℤ := 2 * |r| + |N| + 4
    refine ((Finset.Icc (-B) B).image (fun m => (m, m * (m - 1) / 2))).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hn : n = m * (m - 1) / 2 := by
      by_contra h; exact hne (by classical simp [h])
    subst hn
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ?_, rfl⟩)
    have h2 : m * (m - 1) = 2 * (m * (m - 1) / 2) := by
      rcases tri_even_dvd m with ⟨t, ht⟩
      rw [ht, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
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
    rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · constructor
      · rintro ⟨s, hs⟩; omega
      · intro h; exact absurd ⟨t, ht⟩ h
    · constructor
      · intro _ ⟨s, hs⟩; omega
      · intro _; exact ⟨t, by omega⟩
  by_cases h1 : n = m * (m - 1) / 2
  · have h2 : n - (m - 1) = (m - 1) * (m - 1 - 1) / 2 := heq.2 h1
    rw [if_pos h2, if_pos h1]
    by_cases hm : Even m
    · have hnm : ¬ Even (m - 1) := fun h => (hev.1 h) hm
      simp [hm, hnm]
    · have hnm : Even (m - 1) := hev.2 hm
      simp [hm, hnm]
  · have h2 : ¬ (n - (m - 1) = (m - 1) * (m - 1 - 1) / 2) := fun h => h1 (heq.1 h)
    rw [if_neg h2, if_neg h1, neg_zero]
noncomputable def embedPS [CommRing K] (f : PowerSeries K) : ThetaSeries K where
  coeff := fun m n => by
    classical exact if m = 0 ∧ 0 ≤ n then PowerSeries.coeff n.toNat f else 0
  finite_below := fun r N => by
    refine ((Finset.Icc (0 : ℤ) (max 0 N)).image (fun n => ((0 : ℤ), n))).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hmn : m = 0 ∧ 0 ≤ n := by
      by_contra h; exact hne (by classical simp [h])
    rcases hmn with ⟨rfl, hn0⟩
    simp only [mul_zero, add_zero] at hle
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨hn0, le_trans hle (le_max_right _ _)⟩, rfl⟩)
@[simp] lemma embedPS_coeff [CommRing K] (f : PowerSeries K) (m n : ℤ) :
    (embedPS f).coeff m n = if m = 0 ∧ 0 ≤ n then PowerSeries.coeff n.toNat f else 0 := rfl
lemma embedPS_add [CommRing K] (f g : PowerSeries K) :
    embedPS (f + g) = embedPS f + embedPS g := by
  classical
  apply eq_iff; intro m n
  simp only [embedPS_coeff, add_coeff, map_add]
  split_ifs <;> simp
lemma embedPS_mul [CommRing K] (f g : PowerSeries K) :
    embedPS (f * g) = embedPS f * embedPS g := by
  classical
  apply eq_iff; intro m n
  change (embedPS (f * g)).coeff m n = (mul (embedPS f) (embedPS g)).coeff m n
  by_cases hmn : m = 0 ∧ 0 ≤ n
  · rcases hmn with ⟨rfl, hn0⟩
    lift n to ℕ using hn0
    simp only [embedPS_coeff, Int.natCast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast,
      PowerSeries.coeff_mul]
    let S : Finset (ℤ × ℤ) := (Finset.range (n + 1)).image (fun k : ℕ => ((0 : ℤ), (k : ℤ)))
    rw [mul_coeff_eq_sum (embedPS f) (embedPS g) 0 (n : ℤ) S]
    · rw [Finset.sum_image (by intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Int.ofNat.inj h.2)]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hsub : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := (Int.ofNat_sub hkn).symm
      simp [hsub]
    · intro p hf hg
      have hp1 : p.1 = 0 ∧ 0 ≤ p.2 := by
        by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
      have hp2 : 0 - p.1 = 0 ∧ 0 ≤ (n : ℤ) - p.2 := by
        by_contra h; exact hg (by rw [embedPS_coeff, if_neg h])
      rcases hp1 with ⟨hp10, hp20⟩
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hp20
      refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), ?_⟩
      exact Prod.ext hp10.symm hk.symm
  · rw [embedPS_coeff, if_neg hmn]
    rw [mul_coeff_eq_sum (embedPS f) (embedPS g) m n ∅]
    · simp
    · intro p hf hg
      have hp1 : p.1 = 0 ∧ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
      have hp2 : m - p.1 = 0 ∧ 0 ≤ n - p.2 := by by_contra h; exact hg (by rw [embedPS_coeff, if_neg h])
      exact absurd ⟨by omega, by omega⟩ hmn
noncomputable def embedPSHom [CommRing K] : PowerSeries K →+* ThetaSeries K where
  toFun := embedPS
  map_one' := by
    classical
    apply eq_iff; intro m n
    change (embedPS 1).coeff m n = (monomial 0 0 (1 : K)).coeff m n
    simp only [embedPS_coeff, monomial]
    by_cases hm : m = 0
    · subst hm
      by_cases hn : n = 0
      · subst hn; simp
      · by_cases h0 : 0 ≤ n
        · have hne : n.toNat ≠ 0 := by omega
          simp [h0, hn, PowerSeries.coeff_one, hne]
        · simp [h0, hn]
    · simp [hm]
  map_mul' := embedPS_mul
  map_zero' := by
    classical
    apply eq_iff; intro m n; simp
  map_add' := embedPS_add
lemma shiftZ_embedPS [CommRing K] (r : ℤ) (f : PowerSeries K) :
    shiftZ r (embedPS f) = embedPS f := by
  classical
  apply eq_iff; intro m n
  simp only [shiftZ_coeff, embedPS_coeff]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]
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
  rw [mul_coeff_eq_sum f g m n S, mul_coeff_eq_sum (scaleZ a f) (scaleZ a g) m n S, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [scaleZ_coeff]
    have hpow : ((a ^ m : Kˣ) : K) = ((a ^ p.1 : Kˣ) : K) * ((a ^ (m - p.1) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
    rw [hpow]; ring
  · intro p hf hg
    have hf' : f.coeff p.1 p.2 ≠ 0 := fun h => hf (by simp [h])
    have hg' : g.coeff (m - p.1) (n - p.2) ≠ 0 := fun h => hg (by simp [h])
    have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf'⟩
  · intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
noncomputable def scaleZHom [CommRing K] (a : Kˣ) : ThetaSeries K →+* ThetaSeries K where
  toFun := scaleZ a
  map_one' := by
    classical
    apply eq_iff; intro m n
    change ((a ^ m : Kˣ) : K) * (monomial 0 0 (1 : K)).coeff m n = (monomial 0 0 (1 : K)).coeff m n
    simp only [monomial]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp
  map_mul' := scaleZ_mul a
  map_zero' := eq_iff fun _ _ => by simp
  map_add' := fun _ _ => eq_iff fun _ _ => by simp [mul_add]
lemma scaleZ_monomial [CommRing K] (a : Kˣ) (x y : ℤ) (c : K) :
    scaleZ a (monomial x y c) = monomial x y (((a ^ x : Kˣ) : K) * c) := by
  classical
  apply eq_iff; intro m n
  simp only [scaleZ_coeff, monomial]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · simp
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
  · rw [Finset.sum_image (by intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [flipZ_coeff, neg_neg]
    congr 2; ring
  · intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    refine Finset.mem_image.2 ⟨(-p.1, p.2), ?_, by simp⟩
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
  · intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
noncomputable def flipZHom [CommRing K] : ThetaSeries K →+* ThetaSeries K where
  toFun := flipZ
  map_one' := by
    classical
    apply eq_iff; intro m n
    change (monomial 0 0 (1 : K)).coeff (-m) n = (monomial 0 0 (1 : K)).coeff m n
    simp only [monomial]
    split_ifs with h1 h2 h2 <;> try rfl
    · omega
    · omega
  map_mul' := flipZ_mul
  map_zero' := eq_iff fun _ _ => rfl
  map_add' := fun _ _ => eq_iff fun _ _ => rfl
lemma flipZ_monomial [CommRing K] (a b : ℤ) (c : K) :
    flipZ (monomial a b c) = monomial (-a) b c := by
  classical
  apply eq_iff; intro m n
  simp only [flipZ_coeff, monomial]
  split_ifs with h1 h2 h2 <;> try rfl
  · omega
  · omega
lemma flipZ_shiftZ [CommRing K] (r : ℤ) (f : ThetaSeries K) :
    flipZ (shiftZ r f) = shiftZ (-r) (flipZ f) := by
  apply eq_iff; intro m n
  simp only [flipZ_coeff, shiftZ_coeff]
  congr 1; ring
noncomputable def powBoth [CommRing K] (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => by
    classical exact if (k : ℤ) ∣ m ∧ (k : ℤ) ∣ n then f.coeff (m / (k : ℤ)) (n / (k : ℤ)) else 0
  finite_below := fun r N => by
    have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
    have h := (f.finite_below r (max 0 N)).image (fun p : ℤ × ℤ => ((k : ℤ) * p.1, (k : ℤ) * p.2))
    refine h.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hdvd : (k : ℤ) ∣ m ∧ (k : ℤ) ∣ n := by
      by_contra h; exact hne (by classical simp [h])
    rcases hdvd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have ha : (k : ℤ) * a / (k : ℤ) = a := Int.mul_ediv_cancel_left a (ne_of_gt hk0)
    have hb : (k : ℤ) * b / (k : ℤ) = b := Int.mul_ediv_cancel_left b (ne_of_gt hk0)
    have hf : f.coeff a b ≠ 0 := by
      intro h0; apply hne
      classical simp [ha, hb, h0]
    refine ⟨(a, b), ⟨?_, hf⟩, rfl⟩
    dsimp only
    have hmul : (k : ℤ) * (b + r * a) ≤ N := by linarith
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
    by_cases hpos : b + r * a ≤ 0
    · exact le_trans hpos (le_max_left 0 N)
    · push Not at hpos
      have : b + r * a ≤ (k : ℤ) * (b + r * a) := by nlinarith
      exact le_trans (le_trans this hmul) (le_max_right 0 N)
lemma powBoth_coeff [CommRing K] (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) (m n : ℤ) :
    (powBoth k hk f).coeff m n =
      if (k : ℤ) ∣ m ∧ (k : ℤ) ∣ n then f.coeff (m / (k : ℤ)) (n / (k : ℤ)) else 0 := rfl
lemma powBoth_mul [CommRing K] (k : ℕ) (hk : 0 < k) (f g : ThetaSeries K) :
    powBoth k hk (f * g) = powBoth k hk f * powBoth k hk g := by
  classical
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  have hkne : (k : ℤ) ≠ 0 := ne_of_gt hk0
  apply eq_iff; intro m n
  change (powBoth k hk (mul f g)).coeff m n = (mul (powBoth k hk f) (powBoth k hk g)).coeff m n
  by_cases hdvd : (k : ℤ) ∣ m ∧ (k : ℤ) ∣ n
  · rcases hdvd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have ha : (k : ℤ) * a / (k : ℤ) = a := Int.mul_ediv_cancel_left a hkne
    have hb : (k : ℤ) * b / (k : ℤ) = b := Int.mul_ediv_cancel_left b hkne
    rw [powBoth_coeff, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩, ha, hb]
    let sf := (f.finite_below 0 (b - g.minSlope 0)).toFinset
    let sf' := sf.image (fun p : ℤ × ℤ => ((k : ℤ) * p.1, (k : ℤ) * p.2))
    rw [mul_coeff_eq_sum f g a b sf, mul_coeff_eq_sum (powBoth k hk f) (powBoth k hk g) ((k : ℤ) * a) ((k : ℤ) * b) sf']
    · rw [Finset.sum_image (by
        intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (mul_left_cancel₀ hkne h.1) (mul_left_cancel₀ hkne h.2))]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : (k : ℤ) * a - (k : ℤ) * p.1 = (k : ℤ) * (a - p.1) := by ring
      have h2 : (k : ℤ) * b - (k : ℤ) * p.2 = (k : ℤ) * (b - p.2) := by ring
      rw [powBoth_coeff, powBoth_coeff, h1, h2]
      simp [Int.mul_ediv_cancel_left _ hkne]
    · intro p hf hg
      have hp : (k : ℤ) ∣ p.1 ∧ (k : ℤ) ∣ p.2 := by
        by_contra h; exact hf (by rw [powBoth_coeff, if_neg h])
      rcases hp with ⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩
      have hf' : f.coeff p1 p2 ≠ 0 := by
        rw [powBoth_coeff, hp1, hp2, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩,
          Int.mul_ediv_cancel_left _ hkne, Int.mul_ediv_cancel_left _ hkne] at hf
        exact hf
      have hg' : g.coeff (a - p1) (b - p2) ≠ 0 := by
        have h1 : (k : ℤ) * a - p.1 = (k : ℤ) * (a - p1) := by rw [hp1]; ring
        have h2 : (k : ℤ) * b - p.2 = (k : ℤ) * (b - p2) := by rw [hp2]; ring
        rw [powBoth_coeff, h1, h2, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩,
          Int.mul_ediv_cancel_left _ hkne, Int.mul_ediv_cancel_left _ hkne] at hg
        exact hg
      have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
      refine Finset.mem_image.2 ⟨(p1, p2), ?_, Prod.ext hp1.symm hp2.symm⟩
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf'⟩
    · intro p hf hg
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
  · rw [powBoth_coeff, if_neg hdvd]
    rw [mul_coeff_eq_sum (powBoth k hk f) (powBoth k hk g) m n ∅]
    · simp
    · intro p hf hg
      have hp1 : (k : ℤ) ∣ p.1 ∧ (k : ℤ) ∣ p.2 := by
        by_contra h; exact hf (by rw [powBoth_coeff, if_neg h])
      have hp2 : (k : ℤ) ∣ m - p.1 ∧ (k : ℤ) ∣ n - p.2 := by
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
    by_cases h0 : m = 0 ∧ n = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp [monomial]
    · split_ifs with hd
      · rcases hd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        rw [Int.mul_ediv_cancel_left _ hkne, Int.mul_ediv_cancel_left _ hkne]
        have hab : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; exact h0 ⟨by simp, by simp⟩
        change (if a = 0 ∧ b = 0 then (1 : K) else 0) = if (k : ℤ) * a = 0 ∧ (k : ℤ) * b = 0 then (1 : K) else 0
        rw [if_neg hab, if_neg h0]
      · change (0 : K) = if m = 0 ∧ n = 0 then (1 : K) else 0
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
    · have ha1 : 1 ≤ a := by omega
      have hb : -|b| ≤ b := neg_abs_le b
      have : |b| ≤ |b| * a := by nlinarith [abs_nonneg b]
      linarith
    · have ha1 : a ≤ -1 := by omega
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
  have hinf : ({ p : ℤ × ℤ | p.2 + r * p.1 ≤ n + r * m ∧ f.coeff p.1 p.2 ≠ 0 }).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (m - (k : ℤ) * a, n - (k : ℤ) * b)) ?_ ?_
    · intro k1 k2 heq
      have h1 : m - (k1 : ℤ) * a = m - (k2 : ℤ) * a := congrArg Prod.fst heq
      have : ((k1 : ℤ) - (k2 : ℤ)) * a = 0 := by linarith
      have : (k1 : ℤ) = (k2 : ℤ) := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ha)
      exact Int.ofNat.inj this
    · intro k
      refine ⟨?_, hne_k k⟩
      dsimp only
      have hmul : 0 ≤ (k : ℤ) * (b + r * a) := mul_nonneg (Int.natCast_nonneg k) hr
      linarith
  exact hinf (f.finite_below r (n + r * m))
noncomputable def evalZCoeff [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℤ) : K := by
  classical
  exact ∑ m ∈ (f.finite_at_slope_eq s n).toFinset, f.coeff m (n - s * m) * ((a ^ m : Kˣ) : K)
lemma evalZCoeff_eq_sum [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℤ)
    (S : Finset ℤ) (hS : ∀ m : ℤ, f.coeff m (n - s * m) ≠ 0 → m ∈ S) :
    evalZCoeff a s f n = ∑ m ∈ S, f.coeff m (n - s * m) * ((a ^ m : Kˣ) : K) := by
  classical
  unfold evalZCoeff
  refine Finset.sum_subset ?_ ?_
  · intro m hm; exact hS m ((Set.Finite.mem_toFinset _).1 hm)
  · intro m _ hm
    rw [Set.Finite.mem_toFinset] at hm
    change ¬ (f.coeff m (n - s * m) ≠ 0) at hm
    push Not at hm
    simp [hm]
lemma evalZCoeff_add [CommRing K] (a : Kˣ) (s : ℤ) (f g : ThetaSeries K) (n : ℤ) :
    evalZCoeff a s (f + g) n = evalZCoeff a s f n + evalZCoeff a s g n := by
  classical
  let S := (f.finite_at_slope_eq s n).toFinset ∪ (g.finite_at_slope_eq s n).toFinset
  rw [evalZCoeff_eq_sum a s (f + g) n S, evalZCoeff_eq_sum a s f n S, evalZCoeff_eq_sum a s g n S,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun m _ => by simp [add_mul]
  · intro m hm; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hm)
  · intro m hm; exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hm)
  · intro m hm
    by_cases hf : f.coeff m (n - s * m) = 0
    · refine Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ?_)
      intro hg; apply hm; simp [hf, hg]
    · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hf)
lemma evalZCoeff_embedPS [CommRing K] (a : Kˣ) (s : ℤ) (f : PowerSeries K) (n : ℕ) :
    evalZCoeff a s (embedPS f) (n : ℤ) = PowerSeries.coeff n f := by
  classical
  rw [evalZCoeff_eq_sum a s (embedPS f) (n : ℤ) {0}]
  · simp
  · intro m hm
    rw [Finset.mem_singleton]
    by_contra hne
    exact hm (by simp [hne])
noncomputable def evalZPS [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => evalZCoeff a s f (n : ℤ)
@[simp] lemma evalZPS_coeff [CommRing K] (a : Kˣ) (s : ℤ) (f : ThetaSeries K) (n : ℕ) :
    PowerSeries.coeff n (evalZPS a s f) = evalZCoeff a s f (n : ℤ) :=
  PowerSeries.coeff_mk n _
lemma evalZPS_mul [CommRing K] (a : Kˣ) (s : ℤ) {f g : ThetaSeries K}
    (hf0 : 0 ≤ f.minSlope s) (hg0 : 0 ≤ g.minSlope s) :
    evalZPS a s (f * g) = evalZPS a s f * evalZPS a s g := by
  classical
  ext n
  rw [evalZPS_coeff, PowerSeries.coeff_mul]
  let sf := (f.finite_below s (n : ℤ)).toFinset
  let sg := (g.finite_below s (n : ℤ)).toFinset
  let Sm : Finset ℤ := (sf ×ˢ sg).image (fun pq => pq.1.1 + pq.2.1)
  rw [evalZCoeff_eq_sum a s (f * g) (n : ℤ) Sm]
  ·
    have hmul : ∀ m ∈ Sm,
        (f * g).coeff m ((n : ℤ) - s * m) * ((a ^ m : Kˣ) : K) =
        ∑ p ∈ sf, ∑ q ∈ sg,
          if p.1 + q.1 = m ∧ p.2 + q.2 = (n : ℤ) - s * m
          then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
          else 0 := by
      intro m _
      change (mul f g).coeff m ((n : ℤ) - s * m) * _ = _
      rw [mul_coeff_eq_sum_pairs f g m ((n : ℤ) - s * m) sf sg]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with heq
        · have hm : ((a ^ m : Kˣ) : K) = ((a ^ p.1 : Kˣ) : K) * ((a ^ q.1 : Kˣ) : K) := by
            rw [← heq.1, zpow_add, Units.val_mul]
          rw [hm]; ring
        · simp
      · intro p hp hq
        have hbg := g.minSlope_le s hq
        have hsum : (p.2 + s * p.1) + (((n : ℤ) - s * m - p.2) + s * (m - p.1)) = (n : ℤ) := by ring
        exact (Set.Finite.mem_toFinset _).2 ⟨by linarith, hp⟩
      · intro p hp hq
        have hbf := f.minSlope_le s hp
        have hsum : (p.2 + s * p.1) + (((n : ℤ) - s * m - p.2) + s * (m - p.1)) = (n : ℤ) := by ring
        exact (Set.Finite.mem_toFinset _).2 ⟨by linarith, hq⟩
    trans ∑ m ∈ Sm, ∑ p ∈ sf, ∑ q ∈ sg,
      if p.1 + q.1 = m ∧ p.2 + q.2 = (n : ℤ) - s * m
      then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
      else 0
    · exact Finset.sum_congr rfl hmul
    · rw [Finset.sum_comm]
      trans ∑ p ∈ sf, ∑ q ∈ sg, ∑ m ∈ Sm,
        if p.1 + q.1 = m ∧ p.2 + q.2 = (n : ℤ) - s * m
        then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
        else 0
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      ·
        have hcol : ∀ p ∈ sf, ∀ q ∈ sg,
            (∑ m ∈ Sm, if p.1 + q.1 = m ∧ p.2 + q.2 = (n : ℤ) - s * m
              then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
              else 0) =
            if (p.2 + s * p.1) + (q.2 + s * q.1) = (n : ℤ)
            then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
            else 0 := by
          intro p hp q hq
          have hmem : p.1 + q.1 ∈ Sm := Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩
          rw [Finset.sum_eq_single (p.1 + q.1)]
          · have heq : (p.2 + q.2 = (n : ℤ) - s * (p.1 + q.1)) ↔
                ((p.2 + s * p.1) + (q.2 + s * q.1) = (n : ℤ)) := by
              constructor <;> intro h <;> linarith
            simp [heq]
          · intro m _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hmem hnot
        trans ∑ p ∈ sf, ∑ q ∈ sg,
          if (p.2 + s * p.1) + (q.2 + s * q.1) = (n : ℤ)
          then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
          else 0
        · exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hcol p hp q hq
        ·
          symm
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
            PowerSeries.coeff i (evalZPS a s f) * PowerSeries.coeff j (evalZPS a s g)) n]
          have hslice : ∀ (h : ThetaSeries K) (k : ℕ), k ≤ n →
              PowerSeries.coeff k (evalZPS a s h) =
              ∑ p ∈ (h.finite_below s (n : ℤ)).toFinset,
                if p.2 + s * p.1 = (k : ℤ) then h.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K) else 0 := by
            intro h k hk
            rw [evalZPS_coeff, evalZCoeff, ← Finset.sum_filter]
            refine Finset.sum_bij (fun m _ => (m, (k : ℤ) - s * m)) ?_ ?_ ?_ ?_
            · intro m hm
              have hne : h.coeff m ((k : ℤ) - s * m) ≠ 0 := (Set.Finite.mem_toFinset _).1 hm
              exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨by dsimp only; omega, hne⟩, by ring⟩
            · intro _ _ _ _ heq; exact congrArg Prod.fst heq
            · intro p hp
              rcases Finset.mem_filter.1 hp with ⟨hps, hpk⟩
              have hne : h.coeff p.1 p.2 ≠ 0 := ((Set.Finite.mem_toFinset _).1 hps).2
              have hp2 : p.2 = (k : ℤ) - s * p.1 := by linarith
              refine ⟨p.1, (Set.Finite.mem_toFinset _).2 ?_, Prod.ext rfl hp2.symm⟩
              show h.coeff p.1 ((k : ℤ) - s * p.1) ≠ 0
              rwa [← hp2]
            · intro _ _; rfl
          trans ∑ k ∈ Finset.range (n + 1), ∑ p ∈ sf, ∑ q ∈ sg,
            if p.2 + s * p.1 = (k : ℤ) ∧ q.2 + s * q.1 = ((n - k : ℕ) : ℤ)
            then (f.coeff p.1 p.2 * ((a ^ p.1 : Kˣ) : K)) * (g.coeff q.1 q.2 * ((a ^ q.1 : Kˣ) : K))
            else 0
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
            rw [hslice f k hkn, hslice g (n - k) (Nat.sub_le n k), Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hp : p.2 + s * p.1 = (k : ℤ) <;> by_cases hq : q.2 + s * q.1 = ((n - k : ℕ) : ℤ) <;> simp [hp, hq]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hp0 : 0 ≤ p.2 + s * p.1 := le_trans hf0 (f.minSlope_le s ((Set.Finite.mem_toFinset _).1 hp).2)
            have hpn : p.2 + s * p.1 ≤ (n : ℤ) := ((Set.Finite.mem_toFinset _).1 hp).1
            let k0 : ℕ := (p.2 + s * p.1).toNat
            have hk0_eq : (k0 : ℤ) = p.2 + s * p.1 := Int.toNat_of_nonneg hp0
            have hk0_mem : k0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
            rw [Finset.sum_eq_single k0]
            · have hsub : ((n - k0 : ℕ) : ℤ) = (n : ℤ) - (k0 : ℤ) := Int.ofNat_sub (by omega)
              have hiff : (p.2 + s * p.1 = (k0 : ℤ) ∧ q.2 + s * q.1 = ((n - k0 : ℕ) : ℤ)) ↔
                  (p.2 + s * p.1) + (q.2 + s * q.1) = (n : ℤ) := by
                rw [hsub, hk0_eq]; constructor <;> intro h <;> omega
              simp [hiff]
            · intro k _ hne
              have : p.2 + s * p.1 ≠ (k : ℤ) := by omega
              simp [this]
            · intro hnot; exact absurd hk0_mem hnot
  · intro m hm
    change (mul f g).coeff m ((n : ℤ) - s * m) ≠ 0 at hm
    have hex : ∃ p ∈ (mul_support_finite f g m ((n : ℤ) - s * m)).toFinset,
        f.coeff p.1 p.2 * g.coeff (m - p.1) ((n : ℤ) - s * m - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (Finset.sum_eq_zero hall)
    rcases hex with ⟨p, hp, _⟩
    have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
    have hbf := f.minSlope_le s hf; have hbg := g.minSlope_le s hg
    have hsum : (p.2 + s * p.1) + (((n : ℤ) - s * m - p.2) + s * (m - p.1)) = (n : ℤ) := by ring
    refine Finset.mem_image.2 ⟨(p, (m - p.1, (n : ℤ) - s * m - p.2)),
      Finset.mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨by linarith, hf⟩,
        (Set.Finite.mem_toFinset _).2 ⟨by linarith, hg⟩⟩, by simp⟩
end ThetaSeries

open ThetaSeries

open ThetaSeries
variable {K : Type*} [CommRing K]
lemma ps_coeff_mul (f g : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n]
def mapTheta {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : ThetaSeries R) :
    ThetaSeries S where
  coeff := fun m n => φ (f.coeff m n)
  finite_below := fun r N => by
    refine (f.finite_below r N).subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    exact ⟨hle, fun h => hne (by simp [h])⟩
lemma mapTheta_coeff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : ThetaSeries R)
    (m n : ℤ) : (mapTheta φ f).coeff m n = φ (f.coeff m n) := rfl
lemma mapTheta_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : ThetaSeries R) :
    mapTheta φ (f * g) = mapTheta φ f * mapTheta φ g := by
  classical
  apply eq_iff; intro m n
  let S_fin := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  change φ ((mul f g).coeff m n) = (mul (mapTheta φ f) (mapTheta φ g)).coeff m n
  rw [mul_coeff_eq_sum f g m n S_fin, mul_coeff_eq_sum (mapTheta φ f) (mapTheta φ g) m n S_fin,
    map_sum]
  · refine Finset.sum_congr rfl fun p _ => map_mul φ _ _
  · intro p hf hg
    have hf' : f.coeff p.1 p.2 ≠ 0 := fun h => hf (by simp [mapTheta_coeff, h])
    have hg' : g.coeff (m - p.1) (n - p.2) ≠ 0 := fun h => hg (by simp [mapTheta_coeff, h])
    have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf'⟩
  · intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
noncomputable def mapThetaHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    ThetaSeries R →+* ThetaSeries S where
  toFun := mapTheta φ
  map_one' := by
    classical
    apply eq_iff; intro m n
    change φ ((monomial 0 0 (1 : R)).coeff m n) = (monomial 0 0 (1 : S)).coeff m n
    simp only [monomial]; split_ifs <;> simp
  map_mul' := mapTheta_mul φ
  map_zero' := eq_iff fun _ _ => map_zero φ
  map_add' := fun _ _ => eq_iff fun _ _ => map_add φ _ _
noncomputable def infProdPS (f : ℕ → PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => PowerSeries.coeff n (∏ k ∈ Finset.range (n + 1), f k)
lemma infProdPS_coeff_eq {f : ℕ → PowerSeries K}
    (hf : ∀ k n, n < k → PowerSeries.coeff n (f k - 1) = 0) {n N : ℕ} (hN : n < N) :
    PowerSeries.coeff n (infProdPS f) = PowerSeries.coeff n (∏ k ∈ Finset.range N, f k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hN)
  rw [infProdPS, PowerSeries.coeff_mk]
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∀ g : PowerSeries K,
        PowerSeries.coeff n (g * f (n + 1 + d)) = PowerSeries.coeff n g := by
      intro g
      have hsub : g * f (n + 1 + d) - g = g * (f (n + 1 + d) - 1) := by ring
      have h0 : PowerSeries.coeff n (g * (f (n + 1 + d) - 1)) = 0 := by
        rw [ps_coeff_mul]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : n - k < n + 1 + d := by omega
        rw [hf (n + 1 + d) (n - k) hkn, mul_zero]
      have h1 : PowerSeries.coeff n (g * f (n + 1 + d)) - PowerSeries.coeff n g = 0 := by
        rw [← map_sub, hsub, h0]
      exact sub_eq_zero.1 h1
    have hadd : n.succ + (d + 1) = (n + 1 + d) + 1 := by omega
    have hadd2 : n.succ + d = n + 1 + d := by omega
    calc PowerSeries.coeff n (∏ k ∈ Finset.range (n + 1), f k)
        = PowerSeries.coeff n (∏ k ∈ Finset.range (n.succ + d), f k) := ih (by omega)
      _ = PowerSeries.coeff n (∏ k ∈ Finset.range (n + 1 + d), f k) := by rw [hadd2]
      _ = PowerSeries.coeff n ((∏ k ∈ Finset.range (n + 1 + d), f k) * f (n + 1 + d)) := (hstep _).symm
      _ = PowerSeries.coeff n (∏ k ∈ Finset.range (n.succ + (d + 1)), f k) := by
          rw [hadd, Finset.prod_range_succ]
lemma infProdPS_mul {f g : ℕ → PowerSeries K}
    (hf : ∀ k n, n < k → PowerSeries.coeff n (f k - 1) = 0)
    (hg : ∀ k n, n < k → PowerSeries.coeff n (g k - 1) = 0) :
    infProdPS f * infProdPS g = infProdPS (fun k => f k * g k) := by
  have hfg : ∀ k n, n < k → PowerSeries.coeff n (f k * g k - 1) = 0 := by
    intro k n hnk
    have hsplit : f k * g k - 1 = (f k - 1) * g k + (g k - 1) := by ring
    rw [hsplit, map_add, hg k n hnk, add_zero, ps_coeff_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j < k := by have := Finset.mem_range.1 hj; omega
    rw [hf k j hjk, zero_mul]
  ext n
  rw [ps_coeff_mul, infProdPS_coeff_eq hfg (Nat.lt_succ_self n), Finset.prod_mul_distrib, ps_coeff_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : k < n + 1 := Finset.mem_range.1 hk
  have hk2 : n - k < n + 1 := by omega
  rw [infProdPS_coeff_eq hf hk1, infProdPS_coeff_eq hg hk2]
noncomputable def eulerProd : PowerSeries K :=
  infProdPS (fun k => if k = 0 then 1 else 1 - PowerSeries.X ^ k)
lemma eulerProd_cond (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n ((if k = 0 then (1 : PowerSeries K) else 1 - PowerSeries.X ^ k) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  have hsub : (1 : PowerSeries K) - PowerSeries.X ^ k - 1 = -(PowerSeries.X ^ k) := by ring
  rw [hsub, map_neg, PowerSeries.coeff_X_pow, if_neg (ne_of_lt h), neg_zero]
lemma eulerProd_constantCoeff : PowerSeries.constantCoeff (eulerProd (K := K)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, eulerProd,
    infProdPS_coeff_eq (eulerProd_cond (K := K)) (Nat.zero_lt_one)]
  simp
noncomputable def psPow (k : ℕ) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) f else 0
lemma psPow_coeff (k : ℕ) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (psPow k f) = if k ∣ n then PowerSeries.coeff (n / k) f else 0 :=
  PowerSeries.coeff_mk n _
lemma psPow_mul {k : ℕ} (hk : 0 < k) (f g : PowerSeries K) :
    psPow k (f * g) = psPow k f * psPow k g := by
  ext n
  rw [psPow_coeff, ps_coeff_mul (psPow k f) (psPow k g) n]
  by_cases hd : k ∣ n
  · rcases hd with ⟨m, rfl⟩
    rw [if_pos (dvd_mul_right k m), Nat.mul_div_cancel_left m hk, ps_coeff_mul]
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.range (m + 1)).image (fun i => k * i))]
    · rw [Finset.sum_image (by intro a _ b _ h; exact mul_left_cancel₀ (ne_of_gt hk) h)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hsub : k * m - k * i = k * (m - i) := (Nat.mul_sub_left_distrib k m i).symm
      rw [hsub, psPow_coeff, psPow_coeff, if_pos (dvd_mul_right k i), if_pos (dvd_mul_right k (m - i)),
        Nat.mul_div_cancel_left i hk, Nat.mul_div_cancel_left (m - i) hk]
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact Finset.mem_range.2 (by nlinarith)
    · intro x hx hnot
      rw [psPow_coeff]
      by_cases hdx : k ∣ x
      · rcases hdx with ⟨i, rfl⟩
        exfalso; apply hnot
        have hxle : k * i ≤ k * m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
        have him : i ≤ m := le_of_mul_le_mul_left hxle hk
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le him), rfl⟩
      · simp [hdx]
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [psPow_coeff, psPow_coeff]
    by_cases h1 : k ∣ j
    · by_cases h2 : k ∣ n - j
      · exfalso; apply hd
        have : j + (n - j) = n := Nat.add_sub_of_le hjn
        rw [← this]; exact dvd_add h1 h2
      · simp [h2]
    · simp [h1]
lemma psPow_one {k : ℕ} (hk : 0 < k) : psPow k (1 : PowerSeries K) = 1 := by
  ext n
  rw [psPow_coeff]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [PowerSeries.coeff_one (R := K) (n := n), if_neg hn]
    split_ifs with hd
    · rcases hd with ⟨m, rfl⟩
      have hm : m ≠ 0 := by intro h; subst h; exact hn (mul_zero k)
      rw [Nat.mul_div_cancel_left m hk, PowerSeries.coeff_one, if_neg hm]
    · rfl
lemma eq_one_of_sq_eq_psPow2_sq {u : PowerSeries ℤ} (hu0 : PowerSeries.constantCoeff u = 1)
    (hsq : u * u = psPow 2 u * psPow 2 u) : u = 1 := by
  have h0 : PowerSeries.coeff 0 u = 1 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hu0
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n u = if n = 0 then 1 else 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n = 0
      · subst hn; simpa using h0
      · rw [if_neg hn]
        have heq := congrArg (PowerSeries.coeff n) hsq
        rw [ps_coeff_mul, ps_coeff_mul] at heq
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hLHS : ∑ k ∈ Finset.range (m.succ + 1),
            PowerSeries.coeff k u * PowerSeries.coeff (m.succ - k) u =
            2 * PowerSeries.coeff m.succ u := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          have hmid : ∑ k ∈ Finset.range m,
              PowerSeries.coeff (k + 1) u * PowerSeries.coeff (m.succ - (k + 1)) u = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [ih (k + 1) (Nat.succ_lt_succ (Finset.mem_range.1 hk)), if_neg (Nat.succ_ne_zero k), zero_mul]
          rw [hmid, zero_add, Nat.sub_zero, Nat.sub_self, h0]; ring
        have hRHS : ∑ k ∈ Finset.range (m.succ + 1),
            PowerSeries.coeff k (psPow 2 u) * PowerSeries.coeff (m.succ - k) (psPow 2 u) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkle : k ≤ m.succ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hpos : 0 < k ∨ 0 < m.succ - k := by omega
          rcases hpos with h1 | h2
          · have : PowerSeries.coeff k (psPow 2 u) = 0 := by
              rw [psPow_coeff]
              split_ifs with hd
              · have hlt : k / 2 < m.succ := by omega
                have hne : k / 2 ≠ 0 := by rcases hd with ⟨t, ht⟩; omega
                rw [ih (k / 2) hlt, if_neg hne]
              · rfl
            rw [this, zero_mul]
          · have : PowerSeries.coeff (m.succ - k) (psPow 2 u) = 0 := by
              rw [psPow_coeff]
              split_ifs with hd
              · have hlt : (m.succ - k) / 2 < m.succ := by omega
                have hne : (m.succ - k) / 2 ≠ 0 := by rcases hd with ⟨t, ht⟩; omega
                rw [ih ((m.succ - k) / 2) hlt, if_neg hne]
              · rfl
            rw [this, mul_zero]
        rw [hLHS, hRHS] at heq
        omega
  ext n
  rw [hcoeff n, PowerSeries.coeff_one]
variable {K : Type*} [CommRing K]
noncomputable def qpochZPosFin (c : K) (N : ℕ) : ThetaSeries K :=
  ∏ k ∈ Finset.range N, (1 - monomial 1 (k : ℤ) c)
lemma qpochZPosFin_support (c : K) (N : ℕ) {m n : ℤ}
    (h : (qpochZPosFin c N).coeff m n ≠ 0) :
    0 ≤ m ∧ m ≤ (N : ℤ) ∧ m * (m - 1) / 2 ≤ n := by
  induction N generalizing m n with
  | zero =>
    simp only [qpochZPosFin, Finset.range_zero, Finset.prod_empty] at h
    have hmn : m = 0 ∧ n = 0 := by
      by_contra hne
      apply h
      change (if m = 0 ∧ n = 0 then (1 : K) else 0) = 0
      rw [if_neg hne]
    rcases hmn with ⟨rfl, rfl⟩; norm_num
  | succ N ih =>
    rw [qpochZPosFin, Finset.prod_range_succ, mul_sub, mul_one, mul_comm _ (monomial 1 (N : ℤ) c),
      sub_coeff, monomial_mul_coeff] at h
    by_cases h1 : (qpochZPosFin c N).coeff m n ≠ 0
    · obtain ⟨h0, hle, htri⟩ := ih h1
      exact ⟨h0, by omega, htri⟩
    · push Not at h1
      have h2 : (qpochZPosFin c N).coeff (m - 1) (n - (N : ℤ)) ≠ 0 := by
        intro h0; apply h
        change (qpochZPosFin c N).coeff m n - c * (qpochZPosFin c N).coeff (m - 1) (n - (N : ℤ)) = 0
        rw [h1, h0, mul_zero, sub_zero]
      obtain ⟨h0, hle, htri⟩ := ih h2
      have htp := tri_pred m
      refine ⟨by omega, by omega, ?_⟩
      have : (m - 1) * (m - 2) / 2 ≤ n - (N : ℤ) := by
        have hsub : m - 1 - 1 = m - 2 := by ring
        rwa [← hsub]
      omega
lemma qpochZPosFin_stable (c : K) {m n : ℤ} {N : ℕ} (hN : n < (N : ℤ)) :
    (qpochZPosFin c (N + 1)).coeff m n = (qpochZPosFin c N).coeff m n := by
  rw [qpochZPosFin, Finset.prod_range_succ, mul_sub, mul_one, mul_comm _ (monomial 1 (N : ℤ) c),
    sub_coeff, monomial_mul_coeff]
  have h0 : (qpochZPosFin c N).coeff (m - 1) (n - (N : ℤ)) = 0 := by
    by_contra hne
    obtain ⟨hm0, _, htri⟩ := qpochZPosFin_support c N hne
    have htri0 : 0 ≤ (m - 1) * (m - 1 - 1) / 2 := by
      have : 0 ≤ (m - 1) * (m - 1 - 1) := by
        by_cases h1 : m - 1 = 0
        · simp [h1]
        · have : 1 ≤ m - 1 := by omega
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
    rw [← add_assoc, qpochZPosFin_stable c (by omega), ih (by omega)]
noncomputable def qpochZPos (c : K) : ThetaSeries K where
  coeff := fun m n => if 0 ≤ n then (qpochZPosFin c (n.toNat + 1)).coeff m n else 0
  finite_below := fun r N => by
    let B : ℤ := 2 * |r| + |N| + 4
    let S : Finset (ℤ × ℤ) :=
      (Finset.Icc (0 : ℤ) B) ×ˢ (Finset.Icc (0 : ℤ) (N + |r| * B))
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
        rw [ht, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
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
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hm0, hmle⟩, Finset.mem_Icc.2 ⟨hn0, hnle⟩⟩)
lemma qpochZPos_coeff_eq (c : K) {m n : ℤ} {N : ℕ} (hN : n < (N : ℤ)) :
    (qpochZPos c).coeff m n = (qpochZPosFin c N).coeff m n := by
  change (if 0 ≤ n then (qpochZPosFin c (n.toNat + 1)).coeff m n else 0) = _
  by_cases hn0 : 0 ≤ n
  · rw [if_pos hn0]
    have hle : n.toNat + 1 ≤ N := by omega
    exact (qpochZPosFin_stable_ge c (by omega) hle).symm
  · rw [if_neg hn0]
    symm
    by_contra hne
    obtain ⟨hm0, _, htri⟩ := qpochZPosFin_support c N hne
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      · simp [h0]
      · have : 1 ≤ m := by omega
        nlinarith
    omega
lemma qpochZPos_support (c : K) {m n : ℤ} (h : (qpochZPos c).coeff m n ≠ 0) :
    0 ≤ m ∧ m * (m - 1) / 2 ≤ n := by
  have h' : (qpochZPosFin c (max 0 n).toNat.succ).coeff m n ≠ 0 := by
    rwa [← qpochZPos_coeff_eq c (by omega)]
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
    refine Finset.prod_congr rfl fun k _ => ?_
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
    rw [qpochZPosFin, qpochZPosFin, qpochZPosFin, ← Finset.prod_mul_distrib,
      map_prod (powBothHom 2 (by norm_num))]
    refine Finset.prod_congr rfl fun k _ => ?_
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
        _ = 1 - monomial 2 (2 * (k : ℤ)) (c * c) := by rw [← hneg]; ring
    rw [h1, map_sub, map_one]
    congr 1
    classical
    apply eq_iff; intro a b
    change (monomial 2 (2 * (k : ℤ)) (c * c)).coeff a b =
      (powBoth 2 (by norm_num) (monomial 1 (k : ℤ) (c * c))).coeff a b
    rw [powBoth_coeff]
    simp only [monomial]
    by_cases h2 : a = 2 ∧ b = 2 * (k : ℤ)
    · rcases h2 with ⟨rfl, rfl⟩
      have hd : ((2 : ℕ) : ℤ) ∣ 2 ∧ ((2 : ℕ) : ℤ) ∣ 2 * (k : ℤ) := ⟨dvd_refl _, dvd_mul_right _ _⟩
      rw [if_pos ⟨rfl, rfl⟩, if_pos hd]
      have hdiv1 : (2 : ℤ) / ((2 : ℕ) : ℤ) = 1 := by norm_num
      have hdiv2 : 2 * (k : ℤ) / ((2 : ℕ) : ℤ) = (k : ℤ) :=
        Int.mul_ediv_cancel_left (k : ℤ) (by norm_num : (2 : ℤ) ≠ 0)
      rw [hdiv1, hdiv2, if_pos ⟨rfl, rfl⟩]
    · rw [if_neg h2]
      split_ifs with hd h3
      · rcases hd with ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
        rw [Int.mul_ediv_cancel_left a' (by norm_num : ((2 : ℕ) : ℤ) ≠ 0),
          Int.mul_ediv_cancel_left b' (by norm_num : ((2 : ℕ) : ℤ) ≠ 0)] at h3
        rcases h3 with ⟨rfl, rfl⟩
        exact absurd ⟨by norm_num, by ring⟩ h2
      · rfl
      · rfl
  apply eq_iff; intro m n
  let N : ℕ := (max 0 n).toNat + 2
  have hLHS : (qpochZPos c * qpochZPos (-c)).coeff m n =
      (qpochZPosFin c N * qpochZPosFin (-c) N).coeff m n := by
    let S : Finset (ℤ × ℤ) := (Finset.Icc (0 : ℤ) (N : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (N : ℤ))
    have hnonneg : ∀ a : ℤ, 0 ≤ a → 0 ≤ a * (a - 1) / 2 := by
      intro a ha
      have : 0 ≤ a * (a - 1) := by
        by_cases h0 : a = 0
        · simp [h0]
        · have : 1 ≤ a := by omega
          nlinarith
      omega
    have hmem : ∀ (f g : ThetaSeries K),
        (∀ a b, f.coeff a b ≠ 0 → 0 ≤ a ∧ a * (a - 1) / 2 ≤ b) →
        (∀ a b, g.coeff a b ≠ 0 → 0 ≤ a ∧ a * (a - 1) / 2 ≤ b) →
        ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 → g.coeff (m - p.1) (n - p.2) ≠ 0 → p ∈ S := by
      intro f g hf hg p hp hq
      obtain ⟨ha1, hb1⟩ := hf p.1 p.2 hp
      obtain ⟨ha2, hb2⟩ := hg (m - p.1) (n - p.2) hq
      have h01 : 0 ≤ p.2 := le_trans (hnonneg p.1 ha1) hb1
      have h02 : 0 ≤ n - p.2 := le_trans (hnonneg (m - p.1) ha2) hb2
      have hp1le : p.1 ≤ (N : ℤ) := by
        by_contra hgt; push Not at hgt
        have h2 : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
          rcases tri_even_dvd p.1 with ⟨t, ht⟩
          rw [ht, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
        have hN2 : (2 : ℤ) ≤ (N : ℤ) := by dsimp [N]; omega
        have : 2 * (N : ℤ) < p.1 * (p.1 - 1) := by nlinarith
        have : p.2 ≤ (N : ℤ) := by dsimp [N]; omega
        omega
      exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨ha1, hp1le⟩, Finset.mem_Icc.2 ⟨h01, by dsimp [N] at *; omega⟩⟩
    change (mul (qpochZPos c) (qpochZPos (-c))).coeff m n =
      (mul (qpochZPosFin c N) (qpochZPosFin (-c) N)).coeff m n
    rw [mul_coeff_eq_sum _ _ m n S (hmem _ _ (fun _ _ h => qpochZPos_support c h) (fun _ _ h => qpochZPos_support (-c) h)),
      mul_coeff_eq_sum _ _ m n S (hmem _ _
        (fun _ _ h => let ⟨h1, _, h3⟩ := qpochZPosFin_support c N h; ⟨h1, h3⟩)
        (fun _ _ h => let ⟨h1, _, h3⟩ := qpochZPosFin_support (-c) N h; ⟨h1, h3⟩))]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 := Finset.mem_Icc.1 (Finset.mem_product.1 hp).2
    by_cases hle : p.2 ≤ n
    · have h1 : p.2 < (N : ℤ) := by dsimp [N]; omega
      have h2 : n - p.2 < (N : ℤ) := by dsimp [N]; omega
      rw [qpochZPos_coeff_eq c h1, qpochZPos_coeff_eq (-c) h2]
    · have h0a : (qpochZPos (-c)).coeff (m - p.1) (n - p.2) = 0 := by
        by_contra hne; obtain ⟨ha, hb⟩ := qpochZPos_support (-c) hne
        have := hnonneg (m - p.1) ha; omega
      have h0b : (qpochZPosFin (-c) N).coeff (m - p.1) (n - p.2) = 0 := by
        by_contra hne; obtain ⟨ha, _, hb⟩ := qpochZPosFin_support (-c) N hne
        have := hnonneg (m - p.1) ha; omega
      rw [h0a, h0b, mul_zero, mul_zero]
  rw [hLHS, hfin N, powBoth_coeff, powBoth_coeff]
  split_ifs with hd
  · have hlt : n / ((2 : ℕ) : ℤ) < (N : ℤ) := by dsimp [N]; omega
    exact (qpochZPos_coeff_eq (c * c) hlt).symm
  · rfl
noncomputable def qpochZNeg (c : K) : ThetaSeries K :=
  flipZ (shiftZ 1 (qpochZPos c))
lemma qpochZNeg_shift (c : K) :
    shiftZ 1 (qpochZNeg c) = (1 - monomial (-1) 0 c) * qpochZNeg c := by
  unfold qpochZNeg
  have h2 : flipZ (1 - monomial 1 0 c) * flipZ (shiftZ 1 (qpochZPos c)) = flipZ (qpochZPos c) := by
    rw [← flipZ_mul, qpochZPos_shift]
  have h3 : flipZ (1 - monomial 1 0 c) = 1 - monomial (-1) 0 c := by
    change flipZHom (1 - monomial 1 0 c) = _
    rw [map_sub, map_one]; exact congrArg (1 - ·) (flipZ_monomial 1 0 c)
  rw [h3] at h2
  have h4 : shiftZ 1 (flipZ (shiftZ 1 (qpochZPos c))) = flipZ (qpochZPos c) := by
    rw [flipZ_shiftZ, shiftZ_comp]
    apply eq_iff; intro m n; simp [shiftZ_coeff]
  rw [h4, h2]
noncomputable def JProd (c : Kˣ) : ThetaSeries K :=
  qpochZPos (c : K) * qpochZNeg ((c⁻¹ : Kˣ) : K)
lemma JProd_shift (c : Kˣ) :
    monomial 1 0 (c : K) * shiftZ 1 (JProd c) = -JProd c := by
  have h1 : (1 - monomial 1 0 (c : K)) * shiftZ 1 (JProd c) =
      qpochZPos (c : K) * ((1 - monomial (-1) 0 ((c⁻¹ : Kˣ) : K)) * qpochZNeg ((c⁻¹ : Kˣ) : K)) := by
    rw [JProd, shiftZ_mul, ← mul_assoc, qpochZPos_shift, qpochZNeg_shift]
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
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]
      change 1 - scaleZ (-1 : Kˣ) (monomial 1 (k : ℤ) (1 : K)) = 1 - monomial 1 (k : ℤ) (-1 : K)
      rw [scaleZ_monomial]; simp
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    simp only [scaleZ_coeff]
    rw [qpochZPos_coeff_eq (1 : K) hlt, qpochZPos_coeff_eq (-1 : K) hlt]
    exact congrArg (fun g : ThetaSeries K => g.coeff m n) (hfin N)
  have hs2 : scaleZ (-1 : Kˣ) (qpochZNeg (1 : K)) = qpochZNeg (-1 : K) := by
    unfold qpochZNeg
    have hcomm : ∀ f : ThetaSeries K, scaleZ (-1 : Kˣ) (flipZ (shiftZ 1 f)) =
        flipZ (shiftZ 1 (scaleZ (-1 : Kˣ) f)) := by
      intro f; apply eq_iff; intro m n
      simp only [scaleZ_coeff, flipZ_coeff, shiftZ_coeff]
      have hinv : ((((-1 : Kˣ) ^ m : Kˣ) : K)) = ((((-1 : Kˣ) ^ (-m) : Kˣ) : K)) := by
        rw [zpow_neg]
        have : ((-1 : Kˣ)⁻¹ : Kˣ) = (-1 : Kˣ) := by ext; simp
        rw [← inv_zpow, this]
      rw [hinv]
    rw [hcomm, hs1]
  have hneg : qpochZNeg (1 : K) * qpochZNeg (-1 : K) =
      powBoth 2 (by norm_num) (qpochZNeg (1 : K)) := by
    unfold qpochZNeg
    rw [← flipZ_mul, ← shiftZ_mul, qpochZPos_mul_neg]
    simp only [mul_one]
    apply eq_iff; intro m n
    rw [flipZ_coeff, shiftZ_coeff, powBoth_coeff, powBoth_coeff]
    by_cases hm : ((2 : ℕ) : ℤ) ∣ m
    · rcases hm with ⟨a, rfl⟩
      have h1 : ((2 : ℕ) : ℤ) ∣ -(((2 : ℕ) : ℤ) * a) := ⟨-a, by ring⟩
      have h2 : ((2 : ℕ) : ℤ) ∣ (n - 1 * -(((2 : ℕ) : ℤ) * a)) ↔ ((2 : ℕ) : ℤ) ∣ n := by
        constructor
        · rintro ⟨b, hb⟩; exact ⟨b - a, by linarith⟩
        · rintro ⟨b, hb⟩; exact ⟨b + a, by linarith⟩
      by_cases hn : ((2 : ℕ) : ℤ) ∣ n
      · rcases hn with ⟨b, rfl⟩
        rw [if_pos ⟨h1, h2.2 ⟨b, rfl⟩⟩, if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩]
        have hd1 : (-(((2 : ℕ) : ℤ) * a)) / ((2 : ℕ) : ℤ) = -a := by
          have : -(((2 : ℕ) : ℤ) * a) = ((2 : ℕ) : ℤ) * (-a) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
        have hd2 : (((2 : ℕ) : ℤ) * b - 1 * -(((2 : ℕ) : ℤ) * a)) / ((2 : ℕ) : ℤ) = b + a := by
          have : ((2 : ℕ) : ℤ) * b - 1 * -(((2 : ℕ) : ℤ) * a) = ((2 : ℕ) : ℤ) * (b + a) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
        have hd3 : (((2 : ℕ) : ℤ) * a) / ((2 : ℕ) : ℤ) = a := Int.mul_ediv_cancel_left _ (by norm_num)
        have hd4 : (((2 : ℕ) : ℤ) * b) / ((2 : ℕ) : ℤ) = b := Int.mul_ediv_cancel_left _ (by norm_num)
        rw [hd1, hd2, hd3, hd4, flipZ_coeff, shiftZ_coeff]
        congr 1; ring
      · rw [if_neg (fun h => hn (h2.1 h.2)), if_neg (fun h => hn h.2)]
    · rw [if_neg (fun h => hm (by rcases h.1 with ⟨a, ha⟩; exact ⟨-a, by linarith⟩)),
        if_neg (fun h => hm h.1)]
  rw [JProd, scaleZ_mul, Units.val_one, inv_one, Units.val_one, hs1, hs2]
  have hr : qpochZPos (1 : K) * qpochZNeg (1 : K) * (qpochZPos (-1 : K) * qpochZNeg (-1 : K)) =
      (qpochZPos (1 : K) * qpochZPos (-1 : K)) * (qpochZNeg (1 : K) * qpochZNeg (-1 : K)) := by ring
  rw [hr, qpochZPos_mul_neg, hneg, ← powBoth_mul]
  simp
noncomputable def powQ (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) : ThetaSeries K where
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
      classical simp [Int.mul_ediv_cancel_left b hkne, h0]
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
    by_cases hm : 0 ≤ m
    · left
      refine ⟨(m, b), ⟨?_, hf⟩, rfl⟩
      dsimp only
      have hmul : (k : ℤ) * (b + r1 * m) ≤ N := by nlinarith
      by_cases h0 : b + r1 * m ≤ 0
      · exact le_trans h0 (le_max_left 0 N)
      · push Not at h0
        have : b + r1 * m ≤ (k : ℤ) * (b + r1 * m) := by nlinarith
        exact le_trans (le_trans this hmul) (le_max_right 0 N)
    · right
      refine ⟨(m, b), ⟨?_, hf⟩, rfl⟩
      dsimp only
      have hmul : (k : ℤ) * (b + r2 * m) ≤ N := by nlinarith
      by_cases h0 : b + r2 * m ≤ 0
      · exact le_trans h0 (le_max_left 0 N)
      · push Not at h0
        have : b + r2 * m ≤ (k : ℤ) * (b + r2 * m) := by nlinarith
        exact le_trans (le_trans this hmul) (le_max_right 0 N)
lemma powQ_coeff (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) (m n : ℤ) :
    (powQ k hk f).coeff m n = if (k : ℤ) ∣ n then f.coeff m (n / (k : ℤ)) else 0 := rfl
lemma powQ_mul (k : ℕ) (hk : 0 < k) (f g : ThetaSeries K) :
    powQ k hk (f * g) = powQ k hk f * powQ k hk g := by
  classical
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  have hkne : (k : ℤ) ≠ 0 := ne_of_gt hk0
  apply eq_iff; intro m n
  change (powQ k hk (mul f g)).coeff m n = (mul (powQ k hk f) (powQ k hk g)).coeff m n
  by_cases hd : (k : ℤ) ∣ n
  · rcases hd with ⟨b, rfl⟩
    rw [powQ_coeff, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left b hkne]
    let sf := (f.finite_below 0 (b - g.minSlope 0)).toFinset
    let sf' := sf.image (fun p : ℤ × ℤ => (p.1, (k : ℤ) * p.2))
    rw [mul_coeff_eq_sum f g m b sf, mul_coeff_eq_sum (powQ k hk f) (powQ k hk g) m ((k : ℤ) * b) sf']
    · rw [Finset.sum_image (by
        intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (mul_left_cancel₀ hkne h.2))]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h2 : (k : ℤ) * b - (k : ℤ) * p.2 = (k : ℤ) * (b - p.2) := by ring
      rw [powQ_coeff, powQ_coeff, h2]
      simp [Int.mul_ediv_cancel_left _ hkne]
    · intro p hf hg
      have hp : (k : ℤ) ∣ p.2 := by by_contra h; exact hf (by rw [powQ_coeff, if_neg h])
      rcases hp with ⟨p2, hp2⟩
      have hf' : f.coeff p.1 p2 ≠ 0 := by
        rw [powQ_coeff, hp2, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hkne] at hf; exact hf
      have hg' : g.coeff (m - p.1) (b - p2) ≠ 0 := by
        have h2 : (k : ℤ) * b - p.2 = (k : ℤ) * (b - p2) := by rw [hp2]; ring
        rw [powQ_coeff, h2, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hkne] at hg; exact hg
      have hbg := g.minSlope_le 0 hg'; simp only [zero_mul, add_zero] at hbg
      refine Finset.mem_image.2 ⟨(p.1, p2), ?_, Prod.ext rfl hp2.symm⟩
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf'⟩
    · intro p hf hg
      have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
      exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
  · rw [powQ_coeff, if_neg hd]
    rw [mul_coeff_eq_sum (powQ k hk f) (powQ k hk g) m n ∅]
    · simp
    · intro p hf hg
      have hp1 : (k : ℤ) ∣ p.2 := by by_contra h; exact hf (by rw [powQ_coeff, if_neg h])
      have hp2 : (k : ℤ) ∣ n - p.2 := by by_contra h; exact hg (by rw [powQ_coeff, if_neg h])
      exfalso; apply hd
      have hn : p.2 + (n - p.2) = n := by ring
      exact hn ▸ dvd_add hp1 hp2
noncomputable def theta4 : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ v ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      if (n : ℤ) = v * v then (if Even v then (1 : K) else -1) else 0
lemma theta4_coeff (n : ℕ) :
    PowerSeries.coeff n (theta4 (K := K)) =
      ∑ v ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        if (n : ℤ) = v * v then (if Even v then (1 : K) else -1) else 0 :=
  PowerSeries.coeff_mk n _
lemma theta4_eq_evalZPS_powQ2_jTheta :
    evalZPS (1 : Kˣ) 1 (powQ 2 (by norm_num) (jTheta (K := K))) = theta4 := by
  classical
  ext n
  rw [evalZPS_coeff, theta4_coeff]
  rw [evalZCoeff_eq_sum (1 : Kˣ) 1 (powQ 2 (by norm_num) jTheta) (n : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [one_zpow, Units.val_one, mul_one, powQ_coeff]
    have h2 : v * (v - 1) = 2 * (v * (v - 1) / 2) := by
      rcases tri_even_dvd v with ⟨t, ht⟩
      rw [ht, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    have hiff : ((2 : ℤ) ∣ (n : ℤ) - v ∧ ((n : ℤ) - v) / (2 : ℤ) = v * (v - 1) / 2) ↔ (n : ℤ) = v * v := by
      constructor
      · rintro ⟨⟨b, hb⟩, hdiv⟩
        rw [hb, Int.mul_ediv_cancel_left b (by norm_num : (2 : ℤ) ≠ 0)] at hdiv
        linarith
      · intro hnv
        have hsub : (n : ℤ) - v = 2 * (v * (v - 1) / 2) := by linarith
        exact ⟨⟨v * (v - 1) / 2, hsub⟩, by rw [hsub, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]⟩
    by_cases hnv : (n : ℤ) = v * v
    · have ⟨hd, hdiv⟩ := hiff.2 hnv
      have hd' : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * v := by simpa using hd
      have hdiv' : ((n : ℤ) - 1 * v) / ((2 : ℕ) : ℤ) = v * (v - 1) / 2 := by simpa using hdiv
      rw [if_pos hd', if_pos hnv]
      change (if ((n : ℤ) - 1 * v) / ((2 : ℕ) : ℤ) = v * (v - 1) / 2 then (if Even v then (1 : K) else -1) else 0) = _
      rw [if_pos hdiv']
    · rw [if_neg hnv]
      by_cases hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * v
      · rw [if_pos hd]
        have hndiv : ((n : ℤ) - 1 * v) / ((2 : ℕ) : ℤ) ≠ v * (v - 1) / 2 := by
          intro hdiv; apply hnv; exact hiff.1 ⟨by simpa using hd, by simpa using hdiv⟩
        change (if ((n : ℤ) - 1 * v) / ((2 : ℕ) : ℤ) = v * (v - 1) / 2 then (if Even v then (1 : K) else -1) else 0) = 0
        rw [if_neg hndiv]
      · rw [if_neg hd]
  · intro m hm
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
      rw [ht, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    rcases hd with ⟨b, hb⟩
    rw [hb, Int.mul_ediv_cancel_left b (by norm_num : ((2 : ℕ) : ℤ) ≠ 0)] at hdiv
    have hnm : (n : ℤ) = m * m := by push_cast at hb; linarith
    have habs : |m| ≤ (n : ℤ) := by
      have hm2 : m * m = |m| * |m| := (abs_mul_abs_self m).symm
      have h0 : 0 ≤ |m| := abs_nonneg m
      by_cases hm0 : |m| = 0
      · omega
      · have hm1 : 1 ≤ |m| := by omega
        have : |m| ≤ |m| * |m| := by nlinarith
        linarith
    exact Finset.mem_Icc.2 (abs_le.1 habs)
lemma jTheta_mul_neg :
    jTheta (K := K) * scaleZ (-1 : Kˣ) (jTheta (K := K)) =
      embedPS (theta4 (K := K)) * powBoth 2 (by norm_num) (jTheta (K := K)) := by
  classical
  apply eq_iff; intro m n
  let B : ℤ := |m| + |n| + 4
  let S : Finset (ℤ × ℤ) := (Finset.Icc (-B) B).image (fun a => (a, a * (a - 1) / 2))
  have hLHS : (jTheta (K := K) * scaleZ (-1 : Kˣ) jTheta).coeff m n =
      ∑ a ∈ Finset.Icc (-B) B,
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0 := by
    change (mul jTheta (scaleZ (-1 : Kˣ) jTheta)).coeff m n = _
    rw [mul_coeff_eq_sum jTheta (scaleZ (-1 : Kˣ) jTheta) m n S]
    · rw [Finset.sum_image (by intro a _ b _ h; exact congrArg Prod.fst h)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [scaleZ_coeff, jTheta, ↓reduceIte]
      have hsign : ((((-1 : Kˣ) ^ (m - a) : Kˣ) : K) * (if Even (m - a) then (1 : K) else -1)) = 1 := by
        have hunit : ((((-1 : Kˣ) ^ (m - a) : Kˣ) : K)) = if Even (m - a) then (1 : K) else -1 := by
          rcases Int.even_or_odd (m - a) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [if_pos ⟨t, ht⟩, ht]
            have : t + t = 2 * t := by ring
            rw [this, zpow_mul]
            have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by ext; norm_num
            rw [hsq, one_zpow, Units.val_one]
          · have hnot : ¬ Even (m - a) := by
              rintro ⟨s, hs⟩; omega
            rw [if_neg hnot, ht, zpow_add, zpow_mul]
            have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by ext; norm_num
            rw [hsq, one_zpow, one_mul, zpow_one]; simp
        rw [hunit]
        split_ifs <;> ring
      have heq : (n - a * (a - 1) / 2 = (m - a) * (m - a - 1) / 2) ↔
          (n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2) := by omega
      by_cases h : n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
      · rw [if_pos (heq.2 h), if_pos h]
        have : (if Even a then (1 : K) else -1) *
            ((((-1 : Kˣ) ^ (m - a) : Kˣ) : K) * (if Even (m - a) then 1 else -1)) =
            (if Even a then (1 : K) else -1) := by rw [hsign, mul_one]
        exact this
      · rw [if_neg (fun h' => h (heq.1 h')), if_neg h, mul_zero, mul_zero]
    · intro p hf hg
      have hp2 : p.2 = p.1 * (p.1 - 1) / 2 := by
        by_contra h; exact hf (by simp [jTheta, h])
      have hq2 : n - p.2 = (m - p.1) * (m - p.1 - 1) / 2 := by
        by_contra h; exact hg (by simp only [scaleZ_coeff, jTheta, if_neg h, mul_zero])
      have htri_nn : ∀ x : ℤ, 0 ≤ x * (x - 1) / 2 := by
        intro x
        have : 0 ≤ x * (x - 1) := by
          by_cases hx : 0 ≤ x
          · by_cases hx0 : x = 0
            · simp [hx0]
            · have : 1 ≤ x := by omega
              nlinarith
          · nlinarith
        omega
      have hbound : p.1 * (p.1 - 1) / 2 ≤ n := by linarith [htri_nn (m - p.1)]
      have habs : |p.1| ≤ B := by
        by_contra hgt; push Not at hgt
        have h2 : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
          rcases tri_even_dvd p.1 with ⟨t, ht⟩
          rw [ht, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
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
      exact Finset.mem_image.2 ⟨p.1, Finset.mem_Icc.2 (abs_le.1 habs), Prod.ext rfl hp2.symm⟩
  rw [hLHS]
  by_cases hm : Even m
  · rcases hm with ⟨u, rfl⟩
    have h2 : ((2 : ℕ) : ℤ) ∣ u + u := ⟨u, by push_cast; ring⟩
    have hdiv : (u + u) / ((2 : ℕ) : ℤ) = u := by
      have : u + u = ((2 : ℕ) : ℤ) * u := by push_cast; ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hRHS : (embedPS (theta4 (K := K)) * powBoth 2 (by norm_num) jTheta).coeff (u + u) n =
        if 0 ≤ n - 2 * (u * (u - 1) / 2) then
          (if Even u then (1 : K) else -1) *
            PowerSeries.coeff (n - 2 * (u * (u - 1) / 2)).toNat (theta4 (K := K))
        else 0 := by
      change (mul (embedPS theta4) (powBoth 2 (by norm_num) jTheta)).coeff (u + u) n = _
      rw [mul_coeff_eq_sum _ _ (u + u) n {(0, n - 2 * (u * (u - 1) / 2))}]
      · simp only [Finset.sum_singleton, embedPS_coeff, sub_zero, powBoth_coeff, true_and]
        have hsub : n - (n - 2 * (u * (u - 1) / 2)) = ((2 : ℕ) : ℤ) * (u * (u - 1) / 2) := by
          push_cast; ring
        rw [hsub]
        have hd2 : ((2 : ℕ) : ℤ) ∣ u + u ∧ ((2 : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) * (u * (u - 1) / 2) :=
          ⟨h2, dvd_mul_right _ _⟩
        have hj : (powBoth 2 (by norm_num) (jTheta (K := K))).coeff (u + u)
            (((2 : ℕ) : ℤ) * (u * (u - 1) / 2)) = if Even u then (1 : K) else -1 := by
          rw [powBoth_coeff, if_pos hd2, hdiv, Int.mul_ediv_cancel_left _ (by norm_num)]
          simp [jTheta]
        rw [← powBoth_coeff 2 (by norm_num) (jTheta (K := K)), hj]
        split_ifs <;> ring
      · intro p hf hg
        have hp1 : p.1 = 0 ∧ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [powBoth_coeff] at hg
        have hd : ((2 : ℕ) : ℤ) ∣ u + u - p.1 ∧ ((2 : ℕ) : ℤ) ∣ n - p.2 := by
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
        rw [ht, Int.mul_ediv_cancel_left t (by norm_num)] at hj
        have hp2 : p.2 = n - 2 * (u * (u - 1) / 2) := by push_cast at ht; linarith
        exact Finset.mem_singleton.2 (Prod.ext hp1.1 hp2)
    rw [hRHS]
    have hquad : ∀ a : ℤ,
        a * (a - 1) / 2 + (u + u - a) * (u + u - a - 1) / 2 =
          2 * (u * (u - 1) / 2) + (a - u) * (a - u) := by
      intro a
      have h1 : a * (a - 1) = 2 * (a * (a - 1) / 2) := by
        rcases tri_even_dvd a with ⟨t, ht⟩; rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
      have h2' : (u + u - a) * (u + u - a - 1) = 2 * ((u + u - a) * (u + u - a - 1) / 2) := by
        rcases tri_even_dvd (u + u - a) with ⟨t, ht⟩; rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
      have h3 : u * (u - 1) = 2 * (u * (u - 1) / 2) := by
        rcases tri_even_dvd u with ⟨t, ht⟩; rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
      linarith
    by_cases hnn : 0 ≤ n - 2 * (u * (u - 1) / 2)
    · rw [if_pos hnn, theta4_coeff, Finset.mul_sum]
      set d : ℕ := (n - 2 * (u * (u - 1) / 2)).toNat
      have hd_eq : (d : ℤ) = n - 2 * (u * (u - 1) / 2) := Int.toNat_of_nonneg hnn
      have hsum_eq :
          (∑ a ∈ Finset.Icc (-B) B,
            if n = a * (a - 1) / 2 + (u + u - a) * (u + u - a - 1) / 2
            then (if Even a then (1 : K) else -1) else 0) =
          ∑ v ∈ Finset.Icc (-(B + |u|)) (B + |u|),
            if (d : ℤ) = v * v then (if Even u then (1 : K) else -1) * (if Even v then 1 else -1) else 0 := by
        symm
        rw [← Finset.sum_subset (s₁ := (Finset.Icc (-B) B).image (fun a => a - u))]
        · rw [Finset.sum_image (by intro x _ y _ h; linarith)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hquad a]
          have hiff : (n = 2 * (u * (u - 1) / 2) + (a - u) * (a - u)) ↔ ((d : ℤ) = (a - u) * (a - u)) := by
            omega
          by_cases he : (d : ℤ) = (a - u) * (a - u)
          · rw [if_pos (hiff.2 he), if_pos he]
            rcases Int.even_or_odd u with ⟨tu, htu⟩ | ⟨tu, htu⟩ <;>
            rcases Int.even_or_odd (a - u) with ⟨tv, htv⟩ | ⟨tv, htv⟩
            · have ha : Even a := ⟨tu + tv, by linarith⟩
              have hu : Even u := ⟨tu, htu⟩
              have hv : Even (a - u) := ⟨tv, htv⟩
              simp [ha, hu, hv]
            · have ha : ¬ Even a := by rintro ⟨s, hs⟩; omega
              have hu : Even u := ⟨tu, htu⟩
              have hnv : ¬ Even (a - u) := by rintro ⟨s, hs⟩; omega
              simp [ha, hu, hnv]
            · have ha : ¬ Even a := by rintro ⟨s, hs⟩; omega
              have hnu : ¬ Even u := by rintro ⟨s, hs⟩; omega
              have hv : Even (a - u) := ⟨tv, htv⟩
              simp [ha, hnu, hv]
            · have ha : Even a := ⟨tu + tv + 1, by linarith⟩
              have hnu : ¬ Even u := by rintro ⟨s, hs⟩; omega
              have hnv : ¬ Even (a - u) := by rintro ⟨s, hs⟩; omega
              simp [ha, hnu, hnv]
          · rw [if_neg (fun h => he (hiff.1 h)), if_neg he]
        · intro v hv
          rcases Finset.mem_image.1 hv with ⟨a, ha, rfl⟩
          have ha' := Finset.mem_Icc.1 ha
          have hu1 := le_abs_self u
          have hu2 := neg_abs_le u
          exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
        · intro v _ hnot
          by_cases hv : (d : ℤ) = v * v
          · exfalso; apply hnot
            refine Finset.mem_image.2 ⟨u + v, Finset.mem_Icc.2 ?_, by ring⟩
            have htri_u : 0 ≤ u * (u - 1) / 2 := by
              have : 0 ≤ u * (u - 1) := by
                by_cases hu0 : 0 ≤ u
                · by_cases h0 : u = 0
                  · simp [h0]
                  · have : 1 ≤ u := by omega
                    nlinarith
                · nlinarith
              omega
            have hvv : v * v ≤ n := by linarith
            have hvle : |v| ≤ |n| + 1 := by
              have hv2 : v * v = |v| * |v| := (abs_mul_abs_self v).symm
              have hv0 : 0 ≤ |v| := abs_nonneg v
              by_cases h0 : |v| = 0
              · linarith [abs_nonneg n]
              · have h1 : 1 ≤ |v| := by omega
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
          · rw [if_neg hv]
      rw [hsum_eq]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(d : ℤ)) (d : ℤ)) (s₂ := Finset.Icc (-(B + |u|)) (B + |u|))]
      · refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      · intro v hv
        have hv' := Finset.mem_Icc.1 hv
        have htri_u : 0 ≤ u * (u - 1) / 2 := by
          have : 0 ≤ u * (u - 1) := by
            by_cases hu0 : 0 ≤ u
            · by_cases h0 : u = 0
              · simp [h0]
              · have : 1 ≤ u := by omega
                nlinarith
            · nlinarith
          omega
        have hdle : (d : ℤ) ≤ |n| := by
          have : n ≤ |n| := le_abs_self n
          omega
        have : (d : ℤ) ≤ B + |u| := by dsimp [B]; linarith [abs_nonneg (u + u), abs_nonneg u]
        exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
      · intro v _ hnot
        by_cases hv : (d : ℤ) = v * v
        · exfalso; apply hnot
          have hvle : |v| ≤ (d : ℤ) := by
            have hv2 : v * v = |v| * |v| := (abs_mul_abs_self v).symm
            have hv0 : 0 ≤ |v| := abs_nonneg v
            by_cases h0 : |v| = 0
            · omega
            · have h1 : 1 ≤ |v| := by omega
              have : |v| ≤ |v| * |v| := by nlinarith
              linarith
          exact Finset.mem_Icc.2 (abs_le.1 hvle)
        · rw [if_neg hv]
    · rw [if_neg hnn]
      refine Finset.sum_eq_zero fun a _ => ?_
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
      · simp
      · intro p hf hg
        have hp1 : p.1 = 0 ∧ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [powBoth_coeff] at hg
        have hd : ((2 : ℕ) : ℤ) ∣ m - p.1 ∧ ((2 : ℕ) : ℤ) ∣ n - p.2 := by
          by_contra h; exact hg (if_neg h)
        rw [hp1.1, sub_zero] at hd
        exact absurd hd.1 hndvd
    rw [hRHS0]
    let B' : ℤ := B + |m|
    have hgrow : (∑ a ∈ Finset.Icc (-B) B,
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0) =
        ∑ a ∈ Finset.Icc (-B') B',
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0 := by
      refine Finset.sum_subset (fun a ha => Finset.mem_Icc.2
        ⟨by linarith [(Finset.mem_Icc.1 ha).1, abs_nonneg m],
         by linarith [(Finset.mem_Icc.1 ha).2, abs_nonneg m]⟩) ?_
      intro a _ hnot
      by_cases he : n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
      · exfalso; apply hnot
        have htri_nn : ∀ x : ℤ, 0 ≤ x * (x - 1) / 2 := by
          intro x
          have : 0 ≤ x * (x - 1) := by
            by_cases hx : 0 ≤ x
            · by_cases hx0 : x = 0
              · simp [hx0]
              · have : 1 ≤ x := by omega
                nlinarith
            · nlinarith
          omega
        have hbound : a * (a - 1) / 2 ≤ n := by linarith [htri_nn (m - a)]
        have habs : |a| ≤ B := by
          by_contra hgt; push Not at hgt
          have h2 : a * (a - 1) = 2 * (a * (a - 1) / 2) := by
            rcases tri_even_dvd a with ⟨t, ht⟩; rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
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
        exact Finset.mem_Icc.2 (abs_le.1 habs)
      · rw [if_neg he]
    rw [hgrow]
    let Ssym : Finset ℤ := Finset.Icc (-B' - |m|) (B' + |m| + |m|)
    let R_end : ℤ := B' + |m|
    let L_end : ℤ := m - R_end
    have hgrow2 : (∑ a ∈ Finset.Icc (-B') B',
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0) =
        ∑ a ∈ Finset.Icc L_end R_end,
        if n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
        then (if Even a then (1 : K) else -1) else 0 := by
      refine Finset.sum_subset (fun a ha => Finset.mem_Icc.2
        ⟨by dsimp [L_end, R_end]; linarith [(Finset.mem_Icc.1 ha).1, le_abs_self m],
         by dsimp [R_end]; linarith [(Finset.mem_Icc.1 ha).2, abs_nonneg m]⟩) ?_
      intro a _ hnot
      by_cases he : n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
      · exfalso; apply hnot
        have htri_nn : ∀ x : ℤ, 0 ≤ x * (x - 1) / 2 := by
          intro x
          have : 0 ≤ x * (x - 1) := by
            by_cases hx : 0 ≤ x
            · by_cases hx0 : x = 0
              · simp [hx0]
              · have : 1 ≤ x := by omega
                nlinarith
            · nlinarith
          omega
        have hbound : a * (a - 1) / 2 ≤ n := by linarith [htri_nn (m - a)]
        have habs : |a| ≤ B' := by
          have habs0 : |a| ≤ B := by
            by_contra hgt; push Not at hgt
            have h2 : a * (a - 1) = 2 * (a * (a - 1) / 2) := by
              rcases tri_even_dvd a with ⟨t, ht⟩; rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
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
        exact Finset.mem_Icc.2 (abs_le.1 habs)
      · rw [if_neg he]
    rw [hgrow2]
    refine Finset.sum_involution (fun a _ => m - a) ?_ ?_ ?_ ?_
    · intro a _
      have hev : Even (m - a) ↔ ¬ Even a := by
        rcases Int.even_or_odd a with ⟨t, ht⟩ | ⟨t, ht⟩
        · constructor
          · rintro ⟨s, hs⟩; exfalso; apply hm; exact ⟨s + t, by linarith⟩
          · intro h; exact absurd ⟨t, ht⟩ h
        · constructor
          · intro _ ⟨s, hs⟩; omega
          · intro _
            rcases Int.even_or_odd m with hm' | ⟨s, hs⟩
            · exact absurd hm' hm
            · exact ⟨s - t, by linarith⟩
      have hcomm : (m - a) * (m - a - 1) / 2 + (m - (m - a)) * (m - (m - a) - 1) / 2 =
          a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2 := by
        have : m - (m - a) = a := by ring
        rw [this, add_comm]
      rw [hcomm]
      by_cases he : n = a * (a - 1) / 2 + (m - a) * (m - a - 1) / 2
      · rw [if_pos he, if_pos he]
        by_cases ha : Even a
        · rw [if_pos ha, if_neg (fun h => (hev.1 h) ha)]; ring
        · rw [if_neg ha, if_pos (hev.2 ha)]; ring
      · rw [if_neg he, if_neg he, add_zero]
    · intro a _ _ h; apply hm; exact ⟨a, by linarith⟩
    · intro a ha
      have ha' := Finset.mem_Icc.1 ha
      exact Finset.mem_Icc.2 ⟨by dsimp [L_end, R_end] at *; linarith, by dsimp [L_end, R_end] at *; linarith⟩
    · intro a _; ring
lemma qpochZNeg_support (c : K) {m n : ℤ} (h : (qpochZNeg c).coeff m n ≠ 0) :
    m ≤ 0 ∧ (-m) * (-m + 1) / 2 ≤ n := by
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
    by_contra hall; push Not at hall; exact h (Finset.sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
  obtain ⟨ha1, hb1⟩ := qpochZPos_support (c : K) hf
  obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
  have h1 : 0 ≤ p.1 * (p.1 - 1) / 2 := by
    have : 0 ≤ p.1 * (p.1 - 1) := by
      by_cases h0 : p.1 = 0
      · simp [h0]
      · have : 1 ≤ p.1 := by omega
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
  · simp only [Finset.sum_singleton, sub_zero, inv_one, Units.val_one]
    have h1 : (qpochZPos (1 : K)).coeff 0 0 = 1 := by
      rw [qpochZPos_coeff_eq (1 : K) (N := 1) (by norm_num)]
      rw [qpochZPosFin, Finset.prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 ∧ (0 : ℤ) = 0 then (1 : K) else 0) = 1
      simp
    have h2 : (qpochZNeg (1 : K)).coeff 0 0 = 1 := by
      unfold qpochZNeg; rw [flipZ_coeff, shiftZ_coeff]; simp [h1]
    rw [h1, h2, mul_one]
  · intro p hf hg
    obtain ⟨ha1, hb1⟩ := qpochZPos_support (1 : K) hf
    obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((1⁻¹ : Kˣ) : K) hg
    have h01 : 0 ≤ p.2 := by
      have : 0 ≤ p.1 * (p.1 - 1) := by
        by_cases h0 : p.1 = 0
        · simp [h0]
        · have : 1 ≤ p.1 := by omega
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
    exact Finset.mem_singleton.2 (Prod.ext hp1 hp2)
lemma embedPS_mul_jTheta_coeff_zero (a : PowerSeries K) (n : ℤ) :
    (embedPS a * jTheta).coeff 0 n = if 0 ≤ n then PowerSeries.coeff n.toNat a else 0 := by
  classical
  change (mul (embedPS a) jTheta).coeff 0 n = _
  rw [mul_coeff_eq_sum (embedPS a) jTheta 0 n {(0, n)}]
  · simp [embedPS_coeff, jTheta]
  · intro p hf hg
    have hp1 : p.1 = 0 ∧ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
    rw [hp1.1, sub_zero] at hg
    have hp2 : n - p.2 = 0 := by by_contra h; exact hg (by simp [jTheta, h])
    exact Finset.mem_singleton.2 (Prod.ext hp1.1 (by omega))
lemma JProd_eq_embedPS_mul_jTheta :
    let a : PowerSeries K := PowerSeries.mk fun n => (JProd (1 : Kˣ)).coeff 0 (n : ℤ)
    JProd (1 : Kˣ) = embedPS a * jTheta := by
  intro a
  have hdiff : JProd (1 : Kˣ) - embedPS a * jTheta = 0 := by
    refine liouville_theta1_eq_zero (1 : Kˣ) ?_ ?_
    · rw [shiftZ_sub, shiftZ_mul, shiftZ_embedPS, mul_sub, JProd_shift, Units.val_one]
      have h2 : monomial 1 0 (1 : K) * (embedPS a * shiftZ 1 jTheta) =
          embedPS a * (monomial 1 0 (1 : K) * shiftZ 1 jTheta) := by ring
      rw [h2, jTheta_shiftZ]; ring
    · intro n
      rw [sub_coeff, embedPS_mul_jTheta_coeff_zero]
      by_cases hn : 0 ≤ n
      · lift n to ℕ using hn
        simp [a]
      · rw [if_neg hn, sub_zero]
        by_contra hne
        exact hn (JProd_support_nonneg (1 : Kˣ) hne)
  exact sub_eq_zero.1 hdiff
noncomputable def oddEulerProd : PowerSeries K :=
  infProdPS (fun k => if k = 0 then 1 else if Odd k then 1 - PowerSeries.X ^ k else 1)
lemma oddEulerProd_cond (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n
      ((if k = 0 then (1 : PowerSeries K) else if Odd k then 1 - PowerSeries.X ^ k else 1) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  split_ifs with ho
  · have hsub : (1 : PowerSeries K) - PowerSeries.X ^ k - 1 = -(PowerSeries.X ^ k) := by ring
    rw [hsub, map_neg, PowerSeries.coeff_X_pow, if_neg (ne_of_lt h), neg_zero]
  · simp
lemma oddEulerProd_mul_psPow2_eulerProd :
    oddEulerProd (K := K) * psPow 2 (eulerProd (K := K)) = eulerProd (K := K) := by
  have heven : psPow 2 (eulerProd (K := K)) =
      infProdPS (fun k => if k = 0 then 1 else if Even k then 1 - PowerSeries.X ^ k else 1) := by
    have hcond : ∀ k n, n < k →
        PowerSeries.coeff n ((if k = 0 then (1 : PowerSeries K) else if Even k then 1 - PowerSeries.X ^ k else 1) - 1) = 0 := by
      intro k n hnk
      have hk : k ≠ 0 := by omega
      rw [if_neg hk]
      split_ifs with he
      · have hsub : (1 : PowerSeries K) - PowerSeries.X ^ k - 1 = -(PowerSeries.X ^ k) := by ring
        rw [hsub, map_neg, PowerSeries.coeff_X_pow, if_neg (ne_of_lt hnk), neg_zero]
      · simp
    ext n
    rw [infProdPS_coeff_eq hcond (n := n) (N := 2 * (n + 1)) (by omega)]
    rw [psPow_coeff]
    have hfin : ∀ M : ℕ, psPow 2 (∏ j ∈ Finset.range M, if j = 0 then (1 : PowerSeries K) else 1 - PowerSeries.X ^ j) =
        ∏ k ∈ Finset.range (2 * M), if k = 0 then (1 : PowerSeries K) else if Even k then 1 - PowerSeries.X ^ k else 1 := by
      intro M
      induction M with
      | zero => simp [psPow_one (by norm_num : 0 < 2)]
      | succ M ih =>
        rw [Finset.prod_range_succ, psPow_mul (by norm_num : 0 < 2), ih]
        have h2M : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
        rw [h2M, Finset.prod_range_succ, Finset.prod_range_succ]
        have hodd : ¬ Even (2 * M + 1) := by rintro ⟨t, ht⟩; omega
        have hev : Even (2 * M) := ⟨M, by omega⟩
        have h2M1 : 2 * M + 1 ≠ 0 := by omega
        rw [if_neg h2M1, if_neg hodd, mul_one]
        congr 1
        by_cases hM : M = 0
        · subst hM; simp [psPow_one (by norm_num : 0 < 2)]
        · rw [if_neg hM, if_neg (by omega), if_pos hev]
          ext t
          rw [psPow_coeff, map_sub, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            PowerSeries.coeff_X_pow]
          by_cases ht0 : t = 0
          · subst ht0; simp [hM, Ne.symm hM]
          · rw [PowerSeries.coeff_one, if_neg ht0]
            by_cases h2t : 2 ∣ t
            · rcases h2t with ⟨s, rfl⟩
              have hs0 : s ≠ 0 := by omega
              rw [if_pos (dvd_mul_right 2 s), Nat.mul_div_cancel_left s (by norm_num),
                if_neg hs0]
              have hiff : s = M ↔ 2 * s = 2 * M := by omega
              by_cases hsm : s = M
              · rw [if_pos hsm, if_pos (hiff.1 hsm)]
              · rw [if_neg hsm, if_neg (fun h => hsm (hiff.2 h))]
            · rw [if_neg h2t]
              have hne : 2 * M ≠ t := by intro h; exact h2t ⟨M, h.symm⟩
              rw [if_neg (Ne.symm hne), sub_self]
    have hmul : PowerSeries.coeff n (psPow 2 (∏ j ∈ Finset.range (n + 1),
        if j = 0 then (1 : PowerSeries K) else 1 - PowerSeries.X ^ j)) =
        if 2 ∣ n then PowerSeries.coeff (n / 2) (eulerProd (K := K)) else 0 := by
      rw [psPow_coeff]
      split_ifs with hd
      · exact (infProdPS_coeff_eq (eulerProd_cond (K := K)) (by omega)).symm
      · rfl
    rw [← hmul, hfin (n + 1)]
  rw [oddEulerProd, heven, infProdPS_mul oddEulerProd_cond]
  · rw [eulerProd]
    congr 1; funext k
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg hk, if_neg hk, if_neg hk]
      rcases Nat.even_or_odd k with he | ho
      · have hno : ¬ Odd k := Nat.not_odd_iff_even.2 he
        rw [if_neg hno, if_pos he, one_mul]
      · have hne : ¬ Even k := Nat.not_even_iff_odd.2 ho
        rw [if_pos ho, if_neg hne, mul_one]
  · intro k n hnk
    have hk : k ≠ 0 := by omega
    rw [if_neg hk]
    split_ifs with he
    · have hsub : (1 : PowerSeries K) - PowerSeries.X ^ k - 1 = -(PowerSeries.X ^ k) := by ring
      rw [hsub, map_neg, PowerSeries.coeff_X_pow, if_neg (ne_of_lt hnk), neg_zero]
    · simp
lemma evalZPS_powQ2_qpochZPos :
    evalZPS (1 : Kˣ) 1 (powQ 2 (by norm_num) (qpochZPos (1 : K))) = oddEulerProd (K := K) := by
  ext n
  rw [evalZPS_coeff, oddEulerProd, infProdPS_coeff_eq oddEulerProd_cond (n := n) (N := 2 * (n + 1)) (by omega)]
  have hfin : ∀ M : ℕ, evalZPS (1 : Kˣ) 1 (powQ 2 (by norm_num) (qpochZPosFin (1 : K) M)) =
      ∏ k ∈ Finset.range (2 * M), if k = 0 then (1 : PowerSeries K) else if Odd k then 1 - PowerSeries.X ^ k else 1 := by
    intro M
    induction M with
    | zero =>
      simp only [qpochZPosFin, Finset.range_zero, Finset.prod_empty, mul_zero]
      ext t; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : Kˣ) 1 _ (t : ℤ) {0}]
      · rw [Finset.sum_singleton, one_zpow, Units.val_one, mul_one, powQ_coeff, PowerSeries.coeff_one]
        by_cases ht : t = 0
        · subst ht
          simp only [↓reduceIte, mul_zero, sub_zero]
          change (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (1 : K) else 0) = 1
          simp
        · rw [if_neg ht]
          split_ifs with hd
          · rcases hd with ⟨b, hb⟩
            have hb0 : b ≠ 0 := by intro h; subst h; omega
            change (if (0 : ℤ) = 0 ∧ ((t : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ) = 0 then (1 : K) else 0) = 0
            rw [hb, Int.mul_ediv_cancel_left b (by norm_num)]; simp [hb0]
          · rfl
      · intro m hm
        rw [powQ_coeff] at hm
        have hd : ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
        rw [if_pos hd] at hm
        rw [Finset.mem_singleton]
        by_contra hne
        exact hm (by change (if m = 0 ∧ _ then (1 : K) else 0) = 0; simp [hne])
    | succ M ih =>
      have hmin1 : ∀ f : ThetaSeries K,
          (∀ a b, f.coeff a b ≠ 0 → 0 ≤ a ∧ a * (a - 1) / 2 ≤ b) →
          0 ≤ (powQ 2 (by norm_num) f).minSlope 1 := by
        intro f hf
        unfold minSlope
        split_ifs with hs
        · rw [Finset.le_inf'_iff]; intro p hp
          have hne := ((Set.Finite.mem_toFinset _).1 hp).2
          rw [powQ_coeff] at hne
          have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
          rw [if_pos hd] at hne
          obtain ⟨ha, hb⟩ := hf p.1 (p.2 / ((2 : ℕ) : ℤ)) hne
          rcases hd with ⟨b, hb2⟩
          rw [hb2, Int.mul_ediv_cancel_left b (by norm_num)] at hb
          have h0 : 0 ≤ p.1 * (p.1 - 1) / 2 := by
            have : 0 ≤ p.1 * (p.1 - 1) := by
              by_cases h : p.1 = 0
              · simp [h]
              · have : 1 ≤ p.1 := by omega
                nlinarith
            omega
          push_cast at hb2; omega
        · exact le_refl 0
      have hmin_fac : 0 ≤ (powQ 2 (by norm_num) (1 - monomial 1 (M : ℤ) (1 : K))).minSlope 1 := by
        refine hmin1 _ fun a b hab => ?_
        by_cases h0 : a = 0 ∧ b = 0
        · rcases h0 with ⟨rfl, rfl⟩; norm_num
        · by_cases h1 : a = 1 ∧ b = (M : ℤ)
          · rcases h1 with ⟨rfl, rfl⟩; simp
          · exfalso; apply hab
            rw [sub_coeff]
            change (if a = 0 ∧ b = 0 then (1 : K) else 0) - (if a = 1 ∧ b = (M : ℤ) then (1 : K) else 0) = 0
            rw [if_neg h0, if_neg h1, sub_zero]
      have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) (1 : K)) :=
        Finset.prod_range_succ _ M
      rw [hstep, powQ_mul,
        evalZPS_mul (1 : Kˣ) 1 (hmin1 _ (fun _ _ h => let ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) M h; ⟨h1, h3⟩)) hmin_fac,
        ih]
      have h2M : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
      rw [h2M, Finset.prod_range_succ, Finset.prod_range_succ]
      have hev : ¬ Odd (2 * M) := Nat.not_odd_iff_even.2 ⟨M, by omega⟩
      have hodd : Odd (2 * M + 1) := ⟨M, by omega⟩
      have hfac1 : (if 2 * M = 0 then (1 : PowerSeries K) else if Odd (2 * M) then 1 - PowerSeries.X ^ (2 * M) else 1) = 1 := by
        split_ifs <;> tauto
      rw [hfac1, mul_one, if_neg (by omega), if_pos hodd]
      congr 1
      ext t
      rw [evalZPS_coeff, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      rw [evalZCoeff_eq_sum (1 : Kˣ) 1 _ (t : ℤ) {0, 1}]
      · rw [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
        simp only [zpow_zero, zpow_one, Units.val_one, mul_one, powQ_coeff, sub_coeff]
        have ht0 : (if ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 * 0 then
            (1 : ThetaSeries K).coeff 0 (((t : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ)) -
              (monomial 1 (M : ℤ) (1 : K)).coeff 0 (((t : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ)) else 0) =
            if t = 0 then 1 else 0 := by
          by_cases h : t = 0
          · subst h
            simp only [mul_zero, sub_zero, ↓reduceIte]
            change (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (1 : K) else 0) -
              (if (0 : ℤ) = 1 ∧ (0 : ℤ) = (M : ℤ) then (1 : K) else 0) = 1
            simp
          · rw [if_neg h]
            split_ifs with hd
            · rcases hd with ⟨b, hb⟩
              have hb0 : b ≠ 0 := by intro hb'; subst hb'; omega
              rw [hb, Int.mul_ediv_cancel_left b (by norm_num)]
              change (if (0 : ℤ) = 0 ∧ b = 0 then (1 : K) else 0) - (if (0 : ℤ) = 1 ∧ b = (M : ℤ) then (1 : K) else 0) = 0
              simp [hb0]
            · rfl
        have ht1 : (if ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 then
            (1 : ThetaSeries K).coeff 1 (((t : ℤ) - 1) / ((2 : ℕ) : ℤ)) -
              (monomial 1 (M : ℤ) (1 : K)).coeff 1 (((t : ℤ) - 1) / ((2 : ℕ) : ℤ)) else 0) =
            -(if t = 2 * M + 1 then (1 : K) else 0) := by
          by_cases h : t = 2 * M + 1
          · subst h
            have hd : ((2 : ℕ) : ℤ) ∣ (((2 * M + 1 : ℕ) : ℤ) - 1) :=
              ⟨(M : ℤ), by push_cast; ring⟩
            rw [if_pos hd, if_pos rfl]
            have hdiv : (((2 * M + 1 : ℕ) : ℤ) - 1) / ((2 : ℕ) : ℤ) = (M : ℤ) := by
              have : (((2 * M + 1 : ℕ) : ℤ) - 1) = ((2 : ℕ) : ℤ) * (M : ℤ) := by push_cast; ring
              rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
            rw [hdiv]
            change (if (1 : ℤ) = 0 ∧ (M : ℤ) = 0 then (1 : K) else 0) -
              (if (1 : ℤ) = 1 ∧ (M : ℤ) = (M : ℤ) then (1 : K) else 0) = -1
            simp
          · rw [if_neg h, neg_zero]
            split_ifs with hd
            · rcases hd with ⟨b, hb⟩
              have hbM : b ≠ (M : ℤ) := by intro hb'; subst hb'; push_cast at hb; omega
              rw [hb, Int.mul_ediv_cancel_left b (by norm_num)]
              change (if (1 : ℤ) = 0 ∧ b = 0 then (1 : K) else 0) -
                (if (1 : ℤ) = 1 ∧ b = (M : ℤ) then (1 : K) else 0) = 0
              simp [hbM]
            · rfl
        rw [ht0, ht1]; ring
      · intro m hm
        rw [powQ_coeff] at hm
        have hd : ((2 : ℕ) : ℤ) ∣ (t : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
        rw [if_pos hd, sub_coeff] at hm
        by_contra hnot
        have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
        have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
        exact hm (by change (if m = 0 ∧ _ then (1 : K) else 0) - (if m = 1 ∧ _ then (1 : K) else 0) = 0; simp [hm0, hm1])
  rw [← hfin (n + 1), evalZPS_coeff]
  let S : Finset ℤ := Finset.Icc (0 : ℤ) (n : ℤ)
  rw [evalZCoeff_eq_sum (1 : Kˣ) 1 _ (n : ℤ) S, evalZCoeff_eq_sum (1 : Kˣ) 1 _ (n : ℤ) S]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.1 hm
    rw [powQ_coeff, powQ_coeff]
    split_ifs with hd
    · congr 1
      exact qpochZPos_coeff_eq (1 : K) (by omega)
    · rfl
  · intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) (n + 1) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        · simp [h]
        · have : 1 ≤ m := by omega
          nlinarith
      omega
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        · simp [h]
        · have : 1 ≤ m := by omega
          nlinarith
      omega
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
lemma evalZPS_powQ2_qpochZNeg :
    evalZPS (1 : Kˣ) 1 (powQ 2 (by norm_num) (qpochZNeg (1 : K))) = oddEulerProd (K := K) := by
  rw [← evalZPS_powQ2_qpochZPos]
  ext n
  rw [evalZPS_coeff, evalZPS_coeff]
  let S1 : Finset ℤ := Finset.Icc (-(n : ℤ)) 0
  let S2 : Finset ℤ := Finset.Icc 0 (n : ℤ)
  rw [evalZCoeff_eq_sum (1 : Kˣ) 1 _ (n : ℤ) S1, evalZCoeff_eq_sum (1 : Kˣ) 1 _ (n : ℤ) S2]
  · refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
    · intro m hm; have := Finset.mem_Icc.1 hm; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro m hm; have := Finset.mem_Icc.1 hm; exact ⟨-m, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by ring⟩
    · intro m _
      simp only [one_zpow, Units.val_one, mul_one, powQ_coeff, qpochZNeg, flipZ_coeff, shiftZ_coeff]
      have hiff : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m ↔ ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * -m := by
        constructor
        · rintro ⟨b, hb⟩; exact ⟨b + m, by push_cast at hb ⊢; linarith⟩
        · rintro ⟨b, hb⟩; exact ⟨b - m, by push_cast at hb ⊢; linarith⟩
      by_cases hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m
      · rw [if_pos hd, if_pos (hiff.1 hd)]
        congr 1
        rcases hd with ⟨b, hb⟩
        have hb' : (n : ℤ) - 1 * -m = ((2 : ℕ) : ℤ) * (b + m) := by push_cast at hb ⊢; linarith
        rw [hb, hb', Int.mul_ediv_cancel_left b (by norm_num), Int.mul_ediv_cancel_left (b + m) (by norm_num)]
        ring
      · rw [if_neg hd, if_neg (fun h => hd (hiff.2 h))]
  · intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
    have h0 : 0 ≤ m * (m - 1) / 2 := by
      have : 0 ≤ m * (m - 1) := by
        by_cases h : m = 0
        · simp [h]
        · have : 1 ≤ m := by omega
          nlinarith
      omega
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · intro m hm
    rw [powQ_coeff] at hm
    have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
    rw [if_pos hd] at hm
    obtain ⟨h1, h3⟩ := qpochZNeg_support (1 : K) hm
    have h0 : 0 ≤ (-m) * (-m + 1) / 2 := by
      have : 0 ≤ (-m) * (-m + 1) := by nlinarith
      omega
    rcases hd with ⟨b, hb⟩
    rw [hb, Int.mul_ediv_cancel_left b (by norm_num)] at h3
    have hge : -m ≤ (-m) * (-m + 1) / 2 := by
      have : 2 * (-m) ≤ (-m) * (-m + 1) := by
        by_cases hm0 : m = 0
        · simp [hm0]
        · have : 1 ≤ -m := by omega
          nlinarith
      omega
    push_cast at hb
    exact Finset.mem_Icc.2 ⟨by omega, h1⟩
theorem jacobi_triple_product_int :
    embedPS (eulerProd (K := ℤ)) * JProd (1 : ℤˣ) = jTheta (K := ℤ) := by
  let a : PowerSeries ℤ := PowerSeries.mk fun n => (JProd (1 : ℤˣ)).coeff 0 (n : ℤ)
  have hJ : JProd (1 : ℤˣ) = embedPS a * jTheta := JProd_eq_embedPS_mul_jTheta
  have h1 : psPow 2 a = a * a * theta4 := by
    have hmul : JProd (1 : ℤˣ) * scaleZ (-1 : ℤˣ) (JProd (1 : ℤˣ)) =
        powBoth 2 (by norm_num) (JProd (1 : ℤˣ)) := JProd_mul_neg
    rw [hJ, scaleZ_mul, powBoth_mul] at hmul
    have hsc_a : scaleZ (-1 : ℤˣ) (embedPS a) = embedPS a := by
      classical
      apply eq_iff; intro m n
      simp only [scaleZ_coeff, embedPS_coeff]
      by_cases h : m = 0 ∧ 0 ≤ n
      · rcases h with ⟨rfl, hn⟩; simp [hn]
      · simp [h]
    have hpow_a : powBoth 2 (by norm_num) (embedPS a) = embedPS (psPow 2 a) := by
      classical
      apply eq_iff; intro m n
      rw [powBoth_coeff]
      by_cases h : m = 0 ∧ 0 ≤ n
      · rcases h with ⟨rfl, hn⟩
        lift n to ℕ using hn
        have hrhs : (embedPS (psPow 2 a)).coeff 0 (n : ℤ) =
            if 2 ∣ n then PowerSeries.coeff (n / 2) a else 0 := by
          rw [embedPS_coeff, if_pos ⟨rfl, Int.natCast_nonneg n⟩, Int.toNat_natCast, psPow_coeff]
        rw [hrhs]
        have hiff : ((2 : ℕ) : ℤ) ∣ (n : ℤ) ↔ 2 ∣ n := Int.ofNat_dvd
        by_cases hd : 2 ∣ n
        · rcases hd with ⟨k, rfl⟩
          rw [if_pos ⟨dvd_zero _, hiff.2 ⟨k, rfl⟩⟩, if_pos ⟨k, rfl⟩,
            Nat.mul_div_cancel_left k (by norm_num), embedPS_coeff]
          have hdiv : (((2 * k : ℕ) : ℤ)) / ((2 : ℕ) : ℤ) = (k : ℤ) := by
            push_cast; exact Int.mul_ediv_cancel_left (k : ℤ) (by norm_num)
          rw [Int.zero_ediv, hdiv, if_pos ⟨rfl, Int.natCast_nonneg k⟩, Int.toNat_natCast]
        · rw [if_neg (fun h => hd (hiff.1 h.2)), if_neg hd]
      · rw [embedPS_coeff (psPow 2 a), if_neg h]
        by_cases hd : ((2 : ℕ) : ℤ) ∣ m ∧ ((2 : ℕ) : ℤ) ∣ n
        · rw [if_pos hd, embedPS_coeff]
          rcases hd with ⟨⟨m', rfl⟩, ⟨n', rfl⟩⟩
          rw [Int.mul_ediv_cancel_left m' (by norm_num), Int.mul_ediv_cancel_left n' (by norm_num)]
          have h' : ¬ (m' = 0 ∧ 0 ≤ n') := by
            rintro ⟨rfl, hn'⟩; apply h; exact ⟨by simp, by push_cast; omega⟩
          rw [if_neg h']
        · rw [if_neg hd]
    rw [hsc_a, hpow_a] at hmul
    have hL : embedPS a * jTheta * (embedPS a * scaleZ (-1 : ℤˣ) jTheta) =
        embedPS (a * a * theta4) * powBoth 2 (by norm_num) jTheta := by
      calc embedPS a * jTheta * (embedPS a * scaleZ (-1 : ℤˣ) jTheta)
          = (embedPS a * embedPS a) * (jTheta * scaleZ (-1 : ℤˣ) jTheta) := by ring
        _ = embedPS (a * a) * (embedPS theta4 * powBoth 2 (by norm_num) jTheta) := by
            rw [← embedPS_mul, jTheta_mul_neg]
        _ = embedPS (a * a * theta4) * powBoth 2 (by norm_num) jTheta := by
            rw [← mul_assoc, ← embedPS_mul]
    rw [hL] at hmul
    ext n
    have heq := congrArg (fun g : ThetaSeries ℤ => g.coeff 0 (n : ℤ)) hmul
    have h0 : ∀ f : PowerSeries ℤ, (embedPS f * powBoth 2 (by norm_num) jTheta).coeff 0 (n : ℤ) =
        PowerSeries.coeff n f := by
      intro f
      classical
      change (mul (embedPS f) (powBoth 2 (by norm_num) jTheta)).coeff 0 (n : ℤ) = _
      rw [mul_coeff_eq_sum _ _ 0 (n : ℤ) {(0, (n : ℤ))}]
      · simp [embedPS_coeff, powBoth_coeff, jTheta]
      · intro p hf hg
        have hp1 : p.1 = 0 ∧ 0 ≤ p.2 := by by_contra h; exact hf (by rw [embedPS_coeff, if_neg h])
        rw [powBoth_coeff, hp1.1, sub_zero] at hg
        have hd : ((2 : ℕ) : ℤ) ∣ (0 : ℤ) ∧ ((2 : ℕ) : ℤ) ∣ (n : ℤ) - p.2 := by
          by_contra h; exact hg (if_neg h)
        rw [if_pos hd] at hg
        have hj : ((n : ℤ) - p.2) / ((2 : ℕ) : ℤ) = 0 := by
          by_contra h
          exact hg (by
            change (if ((n : ℤ) - p.2) / ((2 : ℕ) : ℤ) = (0 / ((2 : ℕ) : ℤ)) * ((0 / ((2 : ℕ) : ℤ)) - 1) / 2
              then (if Even (0 / ((2 : ℕ) : ℤ)) then (1 : ℤ) else -1) else 0) = 0
            simp only [Int.zero_ediv, zero_mul, if_neg h])
        rcases hd.2 with ⟨b, hb⟩
        rw [hb, Int.mul_ediv_cancel_left b (by norm_num)] at hj
        subst hj
        exact Finset.mem_singleton.2 (Prod.ext hp1.1 (by omega))
    rw [h0, h0] at heq
    exact heq.symm
  have h2 : psPow 2 a * theta4 = oddEulerProd * oddEulerProd := by
    have hpow := congrArg (powQ 2 (by norm_num)) hJ
    rw [powQ_mul, JProd, powQ_mul] at hpow
    simp only [Units.val_one, inv_one] at hpow
    have hmin_pos : 0 ≤ (powQ 2 (by norm_num) (qpochZPos (1 : ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      · rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((Set.Finite.mem_toFinset _).1 hp).2
        rw [powQ_coeff] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        obtain ⟨ha, hb⟩ := qpochZPos_support (1 : ℤ) hne
        rcases hd with ⟨b, hb2⟩
        rw [hb2, Int.mul_ediv_cancel_left b (by norm_num)] at hb
        have h0 : 0 ≤ p.1 * (p.1 - 1) / 2 := by
          have : 0 ≤ p.1 * (p.1 - 1) := by
            by_cases h : p.1 = 0
            · simp [h]
            · have : 1 ≤ p.1 := by omega
              nlinarith
          omega
        push_cast at hb2; omega
      · exact le_refl 0
    have hmin_neg : 0 ≤ (powQ 2 (by norm_num) (qpochZNeg (1 : ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      · rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((Set.Finite.mem_toFinset _).1 hp).2
        rw [powQ_coeff] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        obtain ⟨ha, hb⟩ := qpochZNeg_support (1 : ℤ) hne
        rcases hd with ⟨b, hb2⟩
        rw [hb2, Int.mul_ediv_cancel_left b (by norm_num)] at hb
        have hge : -p.1 ≤ (-p.1) * (-p.1 + 1) / 2 := by
          have : 2 * (-p.1) ≤ (-p.1) * (-p.1 + 1) := by
            by_cases h : p.1 = 0
            · simp [h]
            · have : 1 ≤ -p.1 := by omega
              nlinarith
          omega
        push_cast at hb2; omega
      · exact le_refl 0
    have hmin_a : 0 ≤ (powQ 2 (by norm_num) (embedPS a)).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      · rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((Set.Finite.mem_toFinset _).1 hp).2
        rw [powQ_coeff] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        have hp1 : p.1 = 0 ∧ 0 ≤ p.2 / ((2 : ℕ) : ℤ) := by
          by_contra h; exact hne (by rw [embedPS_coeff, if_neg h])
        rcases hd with ⟨b, hb2⟩
        rw [hb2, Int.mul_ediv_cancel_left b (by norm_num)] at hp1
        rw [hp1.1, hb2]; push_cast; omega
      · exact le_refl 0
    have hmin_j : 0 ≤ (powQ 2 (by norm_num) (jTheta (K := ℤ))).minSlope 1 := by
      unfold minSlope; split_ifs with hs
      · rw [Finset.le_inf'_iff]; intro p hp
        have hne := ((Set.Finite.mem_toFinset _).1 hp).2
        rw [powQ_coeff] at hne
        have hd : ((2 : ℕ) : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
        rw [if_pos hd] at hne
        have hj : p.2 / ((2 : ℕ) : ℤ) = p.1 * (p.1 - 1) / 2 := by
          by_contra h
          exact hne (by
            change (if p.2 / ((2 : ℕ) : ℤ) = p.1 * (p.1 - 1) / 2 then (if Even p.1 then (1 : ℤ) else -1) else 0) = 0
            rw [if_neg h])
        rcases hd with ⟨b, hb2⟩
        rw [hb2, Int.mul_ediv_cancel_left b (by norm_num)] at hj
        have h2' : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
          rcases tri_even_dvd p.1 with ⟨t, ht⟩; rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
        have hsq : 0 ≤ p.1 * p.1 := mul_self_nonneg p.1
        push_cast at hb2; linarith
      · exact le_refl 0
    have heval := congrArg (evalZPS (1 : ℤˣ) 1) hpow
    rw [evalZPS_mul (1 : ℤˣ) 1 hmin_pos hmin_neg, evalZPS_mul (1 : ℤˣ) 1 hmin_a hmin_j] at heval
    rw [evalZPS_powQ2_qpochZPos, evalZPS_powQ2_qpochZNeg, theta4_eq_evalZPS_powQ2_jTheta] at heval
    have hea : evalZPS (1 : ℤˣ) 1 (powQ 2 (by norm_num) (embedPS a)) = psPow 2 a := by
      ext n
      rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) 1 _ (n : ℤ) {0}]
      · rw [Finset.sum_singleton, zpow_zero, Units.val_one, mul_one, powQ_coeff, psPow_coeff]
        have hiff : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * 0 ↔ 2 ∣ n := by
          rw [mul_zero, sub_zero]; exact Int.ofNat_dvd
        by_cases hd : 2 ∣ n
        · rcases hd with ⟨k, rfl⟩
          rw [if_pos (hiff.2 ⟨k, rfl⟩), if_pos ⟨k, rfl⟩, Nat.mul_div_cancel_left k (by norm_num)]
          have hdiv : (((2 * k : ℕ) : ℤ) - 1 * 0) / ((2 : ℕ) : ℤ) = (k : ℤ) := by
            rw [mul_zero, sub_zero]; push_cast; exact Int.mul_ediv_cancel_left _ (by norm_num)
          rw [hdiv]; simp [embedPS_coeff]
        · rw [if_neg (fun h => hd (hiff.1 h)), if_neg hd]
      · intro m hm
        rw [powQ_coeff] at hm
        have hd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) - 1 * m := by by_contra h; exact hm (if_neg h)
        rw [if_pos hd] at hm
        rw [Finset.mem_singleton]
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
      _ = (a * a) * (psPow 2 a * theta4) * (psPow 2 eulerProd * psPow 2 eulerProd) := by rw [← h2]
      _ = (a * a * theta4) * psPow 2 a * (psPow 2 eulerProd * psPow 2 eulerProd) := by ring
      _ = (psPow 2 a * psPow 2 a) * (psPow 2 eulerProd * psPow 2 eulerProd) := by rw [← h1]
      _ = psPow 2 a * psPow 2 eulerProd * (psPow 2 a * psPow 2 eulerProd) := by ring
  have hu0 : PowerSeries.constantCoeff (a * eulerProd) = 1 := by
    rw [map_mul, eulerProd_constantCoeff, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff]
    dsimp [a]; rw [PowerSeries.coeff_mk]; exact JProd_coeff_zero_zero
  have hu : a * eulerProd = 1 := eq_one_of_sq_eq_psPow2_sq hu0 hu_sq
  calc embedPS eulerProd * JProd (1 : ℤˣ)
      = embedPS eulerProd * (embedPS a * jTheta) := by rw [hJ]
    _ = (embedPS (a * eulerProd)) * jTheta := by rw [← mul_assoc, ← embedPS_mul, mul_comm a eulerProd]
    _ = embedPS 1 * jTheta := by rw [hu]
    _ = jTheta := by rw [show embedPS (1 : PowerSeries ℤ) = 1 from map_one embedPSHom, one_mul]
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
      · have hfin : ∀ N : ℕ, (PowerSeries.map φ) (∏ k ∈ Finset.range N,
            if k = 0 then (1 : PowerSeries ℤ) else 1 - PowerSeries.X ^ k) =
            ∏ k ∈ Finset.range N, if k = 0 then (1 : PowerSeries K) else 1 - PowerSeries.X ^ k := by
          intro N; rw [map_prod]
          refine Finset.prod_congr rfl fun k _ => by split_ifs <;> simp
        rw [eulerProd, eulerProd, infProdPS_coeff_eq (eulerProd_cond (K := ℤ)) (Nat.lt_succ_self _),
          infProdPS_coeff_eq (eulerProd_cond (K := K)) (Nat.lt_succ_self _),
          ← PowerSeries.coeff_map, hfin]
      · simp
    have hqp : mapTheta φ (qpochZPos (1 : ℤ)) = qpochZPos (1 : K) := by
      apply eq_iff; intro m n
      let N : ℕ := (max 0 n).toNat + 2
      have hlt : n < (N : ℤ) := by dsimp [N]; omega
      rw [mapTheta_coeff, qpochZPos_coeff_eq (1 : ℤ) hlt, qpochZPos_coeff_eq (1 : K) hlt]
      have hfin : mapThetaHom φ (qpochZPosFin (1 : ℤ) N) = qpochZPosFin (1 : K) N := by
        rw [qpochZPosFin, qpochZPosFin, map_prod]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [map_sub, map_one]
        congr 1; classical apply eq_iff; intro a b; simp [mapThetaHom, mapTheta_coeff, monomial]
      exact congrArg (fun g : ThetaSeries K => g.coeff m n) hfin
    have hqn : mapTheta φ (qpochZNeg (1 : ℤ)) = qpochZNeg (1 : K) := by
      unfold qpochZNeg
      have : ∀ f : ThetaSeries ℤ, mapTheta φ (flipZ (shiftZ 1 f)) = flipZ (shiftZ 1 (mapTheta φ f)) :=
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
    by_cases h : m = 0 ∧ 0 ≤ n
    · rcases h with ⟨rfl, hn⟩; simp [hn]
    · simp [h]
  have hsc_p : scaleZ c (qpochZPos (1 : K)) = qpochZPos (c : K) := by
    apply eq_iff; intro m n
    let N : ℕ := (max 0 n).toNat + 2
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    simp only [scaleZ_coeff]
    rw [qpochZPos_coeff_eq (1 : K) hlt, qpochZPos_coeff_eq (c : K) hlt]
    have hfin : scaleZHom c (qpochZPosFin (1 : K) N) = qpochZPosFin (c : K) N := by
      rw [qpochZPosFin, qpochZPosFin, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]; change 1 - scaleZ c (monomial 1 (k : ℤ) 1) = _; rw [scaleZ_monomial]; simp
    exact congrArg (fun g : ThetaSeries K => g.coeff m n) hfin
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
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [map_sub, map_one]; change 1 - scaleZ c⁻¹ (monomial 1 (k : ℤ) 1) = _; rw [scaleZ_monomial]; simp
      exact congrArg (fun g : ThetaSeries K => g.coeff m n) hfin
    rw [hfin_inv]
  have hsc_J : scaleZ c (JProd (1 : Kˣ)) = JProd c := by
    rw [JProd, JProd, scaleZ_mul, Units.val_one, inv_one, Units.val_one, hsc_p, hsc_n]
  change scaleZ c (embedPS eulerProd) * scaleZ c (JProd 1) = scaleZ c jTheta at hsc
  rwa [hsc_e, hsc_J] at hsc

section LocalK
variable {K : Type*} [CommRing K]

def deltaZ (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => (m : K) * f.coeff m n
  finite_below := fun r N =>
    (f.finite_below r N).subset fun ⟨m, n⟩ ⟨hle, hne⟩ =>
      ⟨hle, fun h => hne (by simp [h])⟩
def deltaQ (f : ThetaSeries K) : ThetaSeries K where
  coeff := fun m n => (n : K) * f.coeff m n
  finite_below := fun r N =>
    (f.finite_below r N).subset fun ⟨m, n⟩ ⟨hle, hne⟩ =>
      ⟨hle, fun h => hne (by simp [h])⟩
lemma deltaZ_coeff (f : ThetaSeries K) (m n : ℤ) :
    (deltaZ f).coeff m n = (m : K) * f.coeff m n := rfl

lemma shiftZ_zero (f : ThetaSeries K) : shiftZ 0 f = f := by
  apply eq_iff; intro m n; simp [shiftZ_coeff]

end LocalK

open ThetaSeries
noncomputable def laurentT : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp
noncomputable def laurentEvalHom {K : Type*} [CommRing K] (a : Kˣ) :
    LaurentPolynomial ℤ →+* K :=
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
lemma laurentT_one_sub_ne_zero : (1 : LaurentPolynomial ℤ) - (laurentT : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (laurentEvalHom (-1 : ℤˣ)) h
  rw [map_sub, map_one, map_zero] at hc
  have ht : laurentEvalHom (-1 : ℤˣ) (laurentT : LaurentPolynomial ℤ) = (-1 : ℤ) := by
    change laurentEvalHom (-1 : ℤˣ) (LaurentPolynomial.T 1) = (-1 : ℤ)
    rw [laurentEvalHom_T, zpow_one]; rfl
  rw [ht] at hc; norm_num at hc
variable {R S : Type*} [CommRing R] [CommRing S]
lemma mapTheta_embedPS (φ : R →+* S) (a : PowerSeries R) :
    mapTheta φ (embedPS a) = embedPS (PowerSeries.map φ a) := by
  classical
  apply eq_iff; intro m n
  simp only [mapTheta_coeff, embedPS_coeff]
  split_ifs with h
  · rw [PowerSeries.coeff_map]
  · simp

variable {K : Type*} [CommRing K]
noncomputable def qpochPS (a : K) : PowerSeries K :=
  infProdPS (fun k => if k = 0 then 1 else 1 - PowerSeries.C a * PowerSeries.X ^ k)
lemma qpochPS_cond (a : K) (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n ((if k = 0 then (1 : PowerSeries K) else 1 - PowerSeries.C a * PowerSeries.X ^ k) - 1) = 0 := by
  have hk : k ≠ 0 := by omega
  rw [if_neg hk]
  have hsub : (1 : PowerSeries K) - PowerSeries.C a * PowerSeries.X ^ k - 1 = -(PowerSeries.C a * PowerSeries.X ^ k) := by ring
  rw [hsub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (ne_of_lt h), mul_zero, neg_zero]
lemma qpochPS_one : qpochPS (1 : K) = eulerProd (K := K) := by
  unfold qpochPS eulerProd; congr 1; funext k; split_ifs <;> simp
lemma qpochPS_constantCoeff (a : K) : PowerSeries.constantCoeff (qpochPS a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, qpochPS, infProdPS_coeff_eq (qpochPS_cond a) Nat.zero_lt_one]
  simp
noncomputable def qpochPSFin (a : K) (m : ℕ) : PowerSeries K :=
  ∏ j ∈ Finset.range m, (1 - PowerSeries.C a * PowerSeries.X ^ (j + 1))
lemma qpochPSFin_constantCoeff (a : K) (m : ℕ) :
    PowerSeries.constantCoeff (qpochPSFin a m) = 1 := by
  rw [qpochPSFin, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  simp [map_sub, map_mul, PowerSeries.constantCoeff_X]
lemma qpochPSFin_isUnit (a : K) (m : ℕ) : IsUnit (qpochPSFin a m) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by rw [qpochPSFin_constantCoeff]; exact isUnit_one)
noncomputable def qpochPSFinInv (a : K) (m : ℕ) : PowerSeries K :=
  ((qpochPSFin_isUnit a m).unit⁻¹ : (PowerSeries K)ˣ)
lemma qpochPSFin_mul_inv (a : K) (m : ℕ) : qpochPSFin a m * qpochPSFinInv a m = 1 :=
  (congrArg (· * qpochPSFinInv a m) (qpochPSFin_isUnit a m).unit_spec.symm).trans
    (Units.mul_inv (qpochPSFin_isUnit a m).unit)
lemma qpochPSFin_succ (a : K) (m : ℕ) :
    qpochPSFin a (m + 1) = qpochPSFin a m * (1 - PowerSeries.C a * PowerSeries.X ^ (m + 1)) :=
  Finset.prod_range_succ _ m
lemma qpochPSFin_coeff_eq_qpochPS (a : K) {n M : ℕ} (hM : n < M) :
    PowerSeries.coeff n (qpochPSFin a M) = PowerSeries.coeff n (qpochPS a) := by
  rw [qpochPS, infProdPS_coeff_eq (qpochPS_cond a) (N := M + 1) (by omega),
    Finset.prod_range_succ', if_pos rfl, mul_one, qpochPSFin]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

section LocalK2
variable {K : Type*} [CommRing K]

noncomputable def theta3Z (d : ℤ) (w₀ : Kˣ) (t : ℤ) : ThetaSeries K where
  coeff := fun m k =>
    let B : ℤ := |k| + |t| + 2
    ∑ n ∈ Finset.Icc (-B) B,
      if m = d * n ∧ k = n * (3 * n + 1) / 2 + t * n
      then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0
  finite_below := fun r N => by
    let C0 : ℤ := |2 * t + 1 + 2 * r * d| + 2 * |N| + 4
    let S : Finset (ℤ × ℤ) :=
      (Finset.Icc (-C0) C0).image fun n => (d * n, n * (3 * n + 1) / 2 + t * n)
    refine S.finite_toSet.subset ?_
    rintro ⟨m, k⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hex : ∃ n ∈ Finset.Icc (-(|k| + |t| + 2)) (|k| + |t| + 2),
        (if m = d * n ∧ k = n * (3 * n + 1) / 2 + t * n
          then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨n, _, hn⟩
    have hmk : m = d * n ∧ k = n * (3 * n + 1) / 2 + t * n := by
      by_contra h; exact hn (if_neg h)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 (abs_le.1 ?_), Prod.ext hmk.1.symm hmk.2.symm⟩)
    by_contra hgt; push Not at hgt
    have h2 : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
      rcases Int.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      · have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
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
noncomputable def theta3 (w₀ : Kˣ) (t : ℤ) : ThetaSeries K := theta3Z 0 w₀ t
lemma theta3Z_coeff_eq_sum (d : ℤ) (w₀ : Kˣ) (t m k B : ℤ) (hB : |k| + |t| + 2 ≤ B) :
    (theta3Z d w₀ t).coeff m k =
      ∑ n ∈ Finset.Icc (-B) B,
        if m = d * n ∧ k = n * (3 * n + 1) / 2 + t * n
        then (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) else 0 := by
  change ∑ n ∈ Finset.Icc (-(|k| + |t| + 2)) (|k| + |t| + 2), _ = _
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) hB) fun n _ hnot => ?_
  rw [if_neg]; rintro ⟨_, hk⟩
  apply hnot; refine Finset.mem_Icc.2 (abs_le.1 ?_)
  by_contra hgt; push Not at hgt
  have h2 : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
    rcases Int.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    · have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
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

lemma evalZCoeff_neg (a : Kˣ) (k : ℤ) (f : ThetaSeries K) (n : ℤ) :
    evalZCoeff a k (-f) n = -evalZCoeff a k f n := by
  have h := evalZCoeff_add a k f (-f) n
  rw [add_neg_cancel] at h
  have hz : evalZCoeff a k (0 : ThetaSeries K) n = 0 := by
    classical rw [evalZCoeff_eq_sum a k 0 n ∅]
    · simp
    · intro m hm; exact absurd rfl hm
  rw [hz] at h; exact eq_neg_of_add_eq_zero_right h.symm

end LocalK2

lemma minSlope_ge_of_bound {K : Type*} [Zero K] (f : ThetaSeries K) (r B : ℤ)
    (hB0 : B ≤ 0) (h : ∀ m n, f.coeff m n ≠ 0 → B ≤ n + r * m) : B ≤ f.minSlope r := by
  classical
  unfold minSlope
  split_ifs with hs
  · exact Finset.le_inf' hs _ fun p hp => h p.1 p.2 ((Set.Finite.mem_toFinset _).1 hp).2
  · exact hB0
lemma evalZCoeff_sub {K : Type*} [CommRing K] (a : Kˣ) (s : ℤ) (f g : ThetaSeries K) (n : ℤ) :
    evalZCoeff a s (f - g) n = evalZCoeff a s f n - evalZCoeff a s g n := by
  rw [sub_eq_add_neg, evalZCoeff_add, evalZCoeff_neg, sub_eq_add_neg]

private lemma two_mul_tri_div_e (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
  have h2 : 2 ∣ x * (x - 1) := by
    rcases Int.even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    · exact ⟨t * (x - 1), by rw [hx]; ring⟩
    · exact ⟨x * t, by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, Int.mul_ediv_cancel_left _ (by decide)]
private lemma two_mul_tri_plus_div (x : ℤ) : 2 * (x * (x + 1) / 2) = x * (x + 1) := by
  have h2 : 2 ∣ x * (x + 1) := by
    rcases Int.even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    · exact ⟨t * (x + 1), by rw [hx]; ring⟩
    · exact ⟨x * (t + 1), by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, Int.mul_ediv_cancel_left _ (by decide)]
private lemma two_mul_pent_div_e (x : ℤ) : 2 * (x * (3 * x + 1) / 2) = x * (3 * x + 1) := by
  have h2 : 2 ∣ x * (3 * x + 1) := by
    rcases Int.even_or_odd x with ⟨t, hx⟩ | ⟨t, hx⟩
    · exact ⟨t * (3 * x + 1), by rw [hx]; ring⟩
    · exact ⟨x * (3 * t + 2), by rw [hx]; ring⟩
  rcases h2 with ⟨u, hu⟩
  rw [hu, Int.mul_ediv_cancel_left _ (by decide)]
private lemma one_coeff {K : Type*} [CommRing K] (m n : ℤ) :
    (1 : ThetaSeries K).coeff m n = if m = 0 ∧ n = 0 then 1 else 0 := rfl
private lemma monomial_coeff {K : Type*} [CommRing K] (a b : ℤ) (c : K) (m n : ℤ) :
    (monomial a b c).coeff m n = if m = a ∧ n = b then c else 0 := rfl
private lemma C_coeff {K : Type*} [CommRing K] (c : K) (m n : ℤ) :
    (C c).coeff m n = if m = 0 ∧ n = 0 then c else 0 := rfl
private noncomputable def powQ3 {K : Type*} [CommRing K] (f : ThetaSeries K) : ThetaSeries K :=
  powQ 3 (by decide : 0 < 3) f
private lemma powQ3_coeff {K : Type*} [CommRing K] (f : ThetaSeries K) (m n : ℤ) :
    (powQ3 f).coeff m n = if (3 : ℤ) ∣ n then f.coeff m (n / 3) else 0 := by
  unfold powQ3; simpa using powQ_coeff 3 (by decide : 0 < 3) f m n
private lemma powQ3_mul {K : Type*} [CommRing K] (f g : ThetaSeries K) :
    powQ3 (f * g) = powQ3 f * powQ3 g :=
  powQ_mul 3 (by decide : 0 < 3) f g
private lemma minSlope_mul_nonneg {K : Type*} [CommRing K] (r : ℤ) {f g : ThetaSeries K}
    (hf : 0 ≤ f.minSlope r) (hg : 0 ≤ g.minSlope r) : 0 ≤ (f * g).minSlope r :=
  minSlope_ge_of_bound _ r 0 (le_refl 0) fun m k hne => by
    classical
    change (mul f g).coeff m k ≠ 0 at hne
    have hex : ∃ p ∈ (mul_support_finite f g m k).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (k - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨p, hp, _⟩
    have ⟨hfp, hgp⟩ := (Set.Finite.mem_toFinset _).1 hp
    have h1 := f.minSlope_le r hfp
    have h2 := g.minSlope_le r hgp
    linarith
private lemma evalZPS_powQ3_qpochZPos {K : Type*} [CommRing K] (r : ℤ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (n : ℕ) :
    ∀ m ≤ n, PowerSeries.coeff m (evalZPS (1 : Kˣ) r (powQ3 (qpochZPos (1 : K)))) =
      PowerSeries.coeff m (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (3 * j + r.toNat))) := by
  have hfin : ∀ M : ℕ, evalZPS (1 : Kˣ) r (powQ3 (qpochZPosFin (1 : K) M)) =
      ∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (3 * j + r.toNat)) := fun M => by
    induction M with
    | zero =>
      rw [Finset.range_zero, Finset.prod_empty, qpochZPosFin, Finset.range_zero, Finset.prod_empty]
      ext k; rw [evalZPS_coeff, PowerSeries.coeff_one]
      classical
      rw [evalZCoeff_eq_sum 1 r (powQ3 1) k {0}]
      · simp only [Finset.sum_singleton, mul_zero, sub_zero, powQ3_coeff, one_coeff, Units.val_one, zpow_zero, mul_one, true_and]
        by_cases hk : k = 0
        · subst hk; simp
        · rw [if_neg hk]; split_ifs with hd h0
          · exfalso; rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at h0; omega
          · rfl
          · rfl
      · intro s hs; rw [powQ3_coeff] at hs; split_ifs at hs with hd
        · rw [one_coeff] at hs; split_ifs at hs with h
          · exact Finset.mem_singleton.2 h.1
          · exact absurd rfl hs
        · exact absurd rfl hs
    | succ M ih =>
      have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) (1 : K)) := by
        rw [qpochZPosFin, qpochZPosFin, Finset.prod_range_succ]
      rw [hstep, powQ3_mul, Finset.prod_range_succ]
      have hm1 : 0 ≤ (powQ3 (qpochZPosFin (1 : K) M)).minSlope r :=
        minSlope_ge_of_bound _ r 0 (le_refl 0) fun s k hne => by
          rw [powQ3_coeff] at hne; split_ifs at hne with hd
          · obtain ⟨hs0, _, htri⟩ := qpochZPosFin_support (1 : K) M hne
            have h2 := two_mul_tri_div_e s
            have hnn : 0 ≤ s * (s - 1) := by
              by_cases h0 : s = 0
              · simp [h0]
              · have : 1 ≤ s := by omega
                nlinarith
            rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at htri
            nlinarith
          · exact absurd rfl hne
      have hm2 : 0 ≤ (powQ3 (1 - monomial 1 (M : ℤ) (1 : K))).minSlope r :=
        minSlope_ge_of_bound _ r 0 (le_refl 0) fun s k hne => by
          rw [powQ3_coeff] at hne; split_ifs at hne with hd
          · rw [sub_coeff, one_coeff, monomial_coeff] at hne
            rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at hne
            by_cases h1 : s = 0 ∧ c = 0
            · nlinarith
            · by_cases h2 : s = 1 ∧ c = (M : ℤ)
              · nlinarith
              · rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
          · exact absurd rfl hne
      rw [evalZPS_mul 1 r hm1 hm2, ih]; congr 1
      ext k; rw [evalZPS_coeff, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      classical
      rw [evalZCoeff_eq_sum 1 r (powQ3 (1 - monomial 1 (M : ℤ) (1 : K))) k {0, 1}]
      · simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
          mul_zero, mul_one, sub_zero, powQ3_coeff, sub_coeff, one_coeff, monomial_coeff, Units.val_one, zpow_zero, zpow_one]
        have hiff : (3 : ℤ) ∣ (k : ℤ) - r ∧ ((k : ℤ) - r) / 3 = (M : ℤ) ↔ k = 3 * M + r.toNat := by
          constructor
          · rintro ⟨⟨c, hc⟩, heq⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at heq; omega
          · intro hk; refine ⟨⟨M, by omega⟩, by omega⟩
        have h0 : (if (3 : ℤ) ∣ (k : ℤ) then (if True ∧ (k : ℤ) / 3 = 0 then (1 : K) else 0) -
            (if (0 : ℤ) = 1 ∧ (k : ℤ) / 3 = (M : ℤ) then 1 else 0) else 0) = if k = 0 then 1 else 0 := by
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [if_neg hk0]; split_ifs with hd h1 h2
            · exfalso; rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at h1; omega
            · exfalso; rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at h1; omega
            · exfalso; omega
            · exact sub_self _
            · rfl
        have h1 : (if (3 : ℤ) ∣ (k : ℤ) - r then (if (1 : ℤ) = 0 ∧ ((k : ℤ) - r) / 3 = 0 then (1 : K) else 0) -
            (if True ∧ ((k : ℤ) - r) / 3 = (M : ℤ) then 1 else 0) else 0) =
            -(if k = 3 * M + r.toNat then (1 : K) else 0) := by
          by_cases hk : k = 3 * M + r.toNat
          · rw [if_pos hk, if_pos (hiff.2 hk).1, if_neg (by omega), if_pos ⟨trivial, (hiff.2 hk).2⟩, zero_sub]
          · rw [if_neg hk, neg_zero]
            by_cases hd : (3 : ℤ) ∣ (k : ℤ) - r
            · rw [if_pos hd, if_neg (by omega), if_neg (fun h => hk (hiff.1 ⟨hd, h.2⟩)), sub_self]
            · rw [if_neg hd]
        rw [h0, h1]; ring
      · intro s hs; rw [powQ3_coeff] at hs; split_ifs at hs with hd
        · rw [sub_coeff, one_coeff, monomial_coeff] at hs
          by_cases h1 : s = 0 ∧ ((k : ℤ) - r * s) / 3 = 0
          · rw [h1.1]; exact Finset.mem_insert_self _ _
          · by_cases h2 : s = 1 ∧ ((k : ℤ) - r * s) / 3 = (M : ℤ)
            · rw [h2.1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 rfl)
            · rw [if_neg h1, if_neg h2, sub_self] at hs; exact absurd rfl hs
        · exact absurd rfl hs
  intro m hm
  rw [← hfin (n + 1), evalZPS_coeff, evalZPS_coeff]
  classical
  let S := Finset.Icc (0 : ℤ) (m : ℤ)
  rw [evalZCoeff_eq_sum 1 r (powQ3 (qpochZPos 1)) m S, evalZCoeff_eq_sum 1 r (powQ3 (qpochZPosFin 1 (n + 1))) m S]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_Icc.1 hs
    rw [powQ3_coeff, powQ3_coeff]; split_ifs with hd
    · have hle : ((m : ℤ) - r * s) / 3 ≤ (m : ℤ) := by rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)]; nlinarith
      rw [qpochZPos_coeff_eq (1 : K) (N := n + 1) (by omega)]
    · rfl
  · intro s hs; rw [powQ3_coeff] at hs; split_ifs at hs with hd
    · obtain ⟨h1, _, htri⟩ := qpochZPosFin_support (1 : K) (n + 1) hs
      have h2 := two_mul_tri_div_e s
      have hnn : 0 ≤ s * (s - 1) := by
        by_cases h0 : s = 0
        · simp [h0]
        · have : 1 ≤ s := by omega
          nlinarith
      rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at htri
      exact Finset.mem_Icc.2 ⟨h1, by nlinarith⟩
    · exact absurd rfl hs
  · intro s hs; rw [powQ3_coeff] at hs; split_ifs at hs with hd
    · obtain ⟨h1, htri⟩ := qpochZPos_support (1 : K) hs
      have h2 := two_mul_tri_div_e s
      have hnn : 0 ≤ s * (s - 1) := by
        by_cases h0 : s = 0
        · simp [h0]
        · have : 1 ≤ s := by omega
          nlinarith
      rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at htri
      exact Finset.mem_Icc.2 ⟨h1, by nlinarith⟩
    · exact absurd rfl hs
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
    rw [evalZCoeff_eq_sum 1 1 (powQ3 jTheta) (n : ℤ) (Finset.Icc (-B) B)]
    · rw [theta3, theta3Z_coeff_eq_sum 0 1 0 0 (n : ℤ) B (by dsimp [B]; rw [abs_zero, abs_of_nonneg (Int.natCast_nonneg n)]; omega)]
      simp only [Units.val_one, one_zpow, mul_one, zero_mul, add_zero]
      refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
      · intro m hm; have := Finset.mem_Icc.1 hm; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro _ _ _ _ h; omega
      · intro r hr; have := Finset.mem_Icc.1 hr; exact ⟨-r, Finset.mem_Icc.2 ⟨by omega, by omega⟩, neg_neg r⟩
      · intro m _
        rw [powQ3_coeff]
        simp only [one_mul, true_and]
        have htri : (n : ℤ) - m = 3 * (m * (m - 1) / 2) ↔ (n : ℤ) = (-m) * (3 * (-m) + 1) / 2 := by
          have h1 := two_mul_tri_div_e m
          have h2 := two_mul_pent_div_e (-m)
          have hpol : (-m) * (3 * (-m) + 1) = 3 * (m * (m - 1)) + 2 * m := by ring
          omega
        by_cases hd : (3 : ℤ) ∣ ((n : ℤ) - m)
        · rw [if_pos hd]; change (if ((n : ℤ) - m) / 3 = m * (m - 1) / 2 then _ else 0) = _
          have hiff : ((n : ℤ) - m) / 3 = m * (m - 1) / 2 ↔ (n : ℤ) = (-m) * (3 * (-m) + 1) / 2 := by
            rw [← htri]; rcases hd with ⟨c, hc⟩
            rw [hc, Int.mul_ediv_cancel_left _ (by decide)]; omega
          by_cases h1 : ((n : ℤ) - m) / 3 = m * (m - 1) / 2
          · rw [if_pos h1, if_pos (hiff.1 h1)]; simp [even_neg]
          · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.2 h2))]
        · rw [if_neg hd, if_neg]
          intro h2; exact hd (by rw [htri.2 h2]; exact dvd_mul_right _ _)
    · intro m hm
      rw [one_mul, powQ3_coeff] at hm
      split_ifs at hm with hd
      · change (if ((n : ℤ) - m) / 3 = m * (m - 1) / 2 then (if Even m then (1 : K) else -1) else 0) ≠ 0 at hm
        by_cases heq : ((n : ℤ) - m) / 3 = m * (m - 1) / 2
        · rcases hd with ⟨c, hc⟩
          rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at heq
          have h2 := two_mul_tri_div_e m
          have hnm : 2 * (n : ℤ) = 3 * m ^ 2 - m := by linarith
          exact Finset.mem_Icc.2 ⟨by dsimp [B]; nlinarith, by dsimp [B]; nlinarith⟩
        · rw [if_neg heq] at hm; exact absurd rfl hm
      · exact absurd rfl hm
  have hRHS : evalZPS (1 : Kˣ) 1 (powQ3 (embedPS eulerProd * JProd (1 : Kˣ))) = eulerProd := by
    have hp_mul : ∀ f g : ThetaSeries K, powQ3 (f * g) = powQ3 f * powQ3 g := fun f g =>
      powQ3_mul f g
    rw [hp_mul, JProd, hp_mul]
    have hms1 : 0 ≤ (powQ3 (embedPS (eulerProd (K := K)))).minSlope 1 :=
      minSlope_ge_of_bound _ 1 0 (le_refl 0) fun m k hne => by
        rw [powQ3_coeff] at hne; split_ifs at hne with hd
        · rw [embedPS_coeff] at hne; split_ifs at hne with h
          · rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at h; rw [h.1]; linarith [h.2]
          · exact absurd rfl hne
        · exact absurd rfl hne
    have hms2 : 0 ≤ (powQ3 (qpochZPos (1 : K))).minSlope 1 :=
      minSlope_ge_of_bound _ 1 0 (le_refl 0) fun m k hne => by
        rw [powQ3_coeff] at hne; split_ifs at hne with hd
        · obtain ⟨hm0, hge⟩ := qpochZPos_support (1 : K) hne
          have h2 := two_mul_tri_div_e m
          have hnn : 0 ≤ m * (m - 1) := by
            by_cases h0 : m = 0
            · simp [h0]
            · have : 1 ≤ m := by omega
              nlinarith
          rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at hge; nlinarith
        · exact absurd rfl hne
    have hms3 : 0 ≤ (powQ3 (qpochZNeg (1 : K))).minSlope 1 :=
      minSlope_ge_of_bound _ 1 0 (le_refl 0) fun m k hne => by
        rw [powQ3_coeff] at hne; split_ifs at hne with hd
        · obtain ⟨hm0, hge⟩ := qpochZNeg_support (1 : K) hne
          have h2 := two_mul_tri_plus_div (-m)
          have hnn : 2 * (-m) ≤ (-m) * (-m + 1) := by
            by_cases h0 : m = 0
            · simp [h0]
            · have : 1 ≤ -m := by omega
              nlinarith
          rcases hd with ⟨c, hc⟩; rw [hc, Int.mul_ediv_cancel_left _ (by decide)] at hge; nlinarith
        · exact absurd rfl hne
    have hms23 : 0 ≤ (powQ3 (qpochZPos (1 : K)) * powQ3 (qpochZNeg (1 : K))).minSlope 1 :=
      minSlope_mul_nonneg 1 hms2 hms3
    rw [Units.val_one, inv_one, Units.val_one, evalZPS_mul 1 1 hms1 hms23, evalZPS_mul 1 1 hms2 hms3]
    have hneg_eq : evalZPS (1 : Kˣ) 1 (powQ3 (qpochZNeg (1 : K))) = evalZPS (1 : Kˣ) 2 (powQ3 (qpochZPos (1 : K))) := by
      ext k; rw [evalZPS_coeff, evalZPS_coeff]
      let S1 := Finset.Icc (-(k : ℤ)) 0
      let S2 := Finset.Icc (0 : ℤ) (k : ℤ)
      rw [evalZCoeff_eq_sum 1 1 _ (k : ℤ) S1, evalZCoeff_eq_sum 1 2 _ (k : ℤ) S2]
      · refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
        · intro m hm; have := Finset.mem_Icc.1 hm; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro _ _ _ _ h; omega
        · intro m hm; have := Finset.mem_Icc.1 hm; exact ⟨-m, Finset.mem_Icc.2 ⟨by omega, by omega⟩, neg_neg m⟩
        · intro m _
          simp only [one_zpow, Units.val_one, mul_one, powQ3_coeff, qpochZNeg, flipZ_coeff, shiftZ_coeff]
          have hiff : (3 : ℤ) ∣ (k : ℤ) - 1 * m ↔ (3 : ℤ) ∣ (k : ℤ) - 2 * -m := by
            constructor
            · rintro ⟨b, hb⟩; exact ⟨b + m, by linarith⟩
            · rintro ⟨b, hb⟩; exact ⟨b - m, by linarith⟩
          by_cases hd : (3 : ℤ) ∣ (k : ℤ) - 1 * m
          · rw [if_pos hd, if_pos (hiff.1 hd)]
            congr 1; rcases hd with ⟨b, hb⟩
            have hb' : (k : ℤ) - 2 * -m = (3 : ℤ) * (b + m) := by linarith
            rw [hb, hb', Int.mul_ediv_cancel_left b (by decide), Int.mul_ediv_cancel_left (b + m) (by decide)]
            ring
          · rw [if_neg hd, if_neg (fun h => hd (hiff.2 h))]
      · intro m hm; rw [powQ3_coeff] at hm; split_ifs at hm with hd
        · obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
          have h2 := two_mul_tri_div_e m
          have hnn : 0 ≤ m * (m - 1) := by
            by_cases h0 : m = 0
            · simp [h0]
            · have : 1 ≤ m := by omega
              nlinarith
          rcases hd with ⟨b, hb⟩; rw [hb, Int.mul_ediv_cancel_left _ (by decide)] at h3
          exact Finset.mem_Icc.2 ⟨h1, by nlinarith⟩
        · exact absurd rfl hm
      · intro m hm; rw [powQ3_coeff] at hm; split_ifs at hm with hd
        · obtain ⟨h1, h3⟩ := qpochZNeg_support (1 : K) hm
          have h2 := two_mul_tri_plus_div (-m)
          have hnn : 2 * (-m) ≤ (-m) * (-m + 1) := by
            by_cases h0 : m = 0
            · simp [h0]
            · have : 1 ≤ -m := by omega
              nlinarith
          rcases hd with ⟨b, hb⟩; rw [hb, Int.mul_ediv_cancel_left _ (by decide)] at h3
          exact Finset.mem_Icc.2 ⟨by nlinarith, h1⟩
        · exact absurd rfl hm
    rw [hneg_eq]
    ext n
    have hE3 : ∀ m ≤ n, PowerSeries.coeff m (evalZPS (1 : Kˣ) 1 (powQ3 (embedPS eulerProd))) =
        PowerSeries.coeff m (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (3 * (j + 1)))) := fun m hm => by
      have hf : evalZPS (1 : Kˣ) 1 (powQ3 (embedPS (eulerProd (K := K)))) =
          PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) eulerProd else 0 := by
        ext k; rw [evalZPS_coeff, PowerSeries.coeff_mk]
        classical
        rw [evalZCoeff_eq_sum 1 1 (powQ3 (embedPS eulerProd)) k {0}]
        · simp only [Finset.sum_singleton, mul_zero, sub_zero, powQ3_coeff, embedPS_coeff, Units.val_one, zpow_zero, mul_one, true_and]
          by_cases h3 : 3 ∣ k
          · have h3z : (3 : ℤ) ∣ (k : ℤ) := by rcases h3 with ⟨c, hc⟩; exact ⟨c, by omega⟩
            rw [if_pos h3z, if_pos (Int.ediv_nonneg (Int.natCast_nonneg k) (by decide)), if_pos h3]
            have : ((k : ℤ) / 3).toNat = k / 3 := by omega
            rw [this]
          · have h3z : ¬ (3 : ℤ) ∣ (k : ℤ) := fun ⟨c, hc⟩ => h3 ⟨c.toNat, by omega⟩
            rw [if_neg h3z, if_neg h3]
        · intro r hr; rw [powQ3_coeff] at hr; split_ifs at hr with hd
          · rw [embedPS_coeff] at hr; split_ifs at hr with h
            · exact Finset.mem_singleton.2 h.1
            · exact absurd rfl hr
          · exact absurd rfl hr
      rw [hf, PowerSeries.coeff_mk]
      have hprod : ∏ j ∈ Finset.range (n + 1), (1 - (PowerSeries.X : PowerSeries K) ^ (3 * (j + 1))) =
          PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) (qpochPSFin (1 : K) (n + 1)) else 0 := by
        have hind : ∀ M : ℕ, ∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries K) ^ (3 * (j + 1))) =
            PowerSeries.mk fun k => if 3 ∣ k then PowerSeries.coeff (k / 3) (qpochPSFin (1 : K) M) else 0 := fun M => by
          induction M with
          | zero =>
            ext k; simp only [Finset.range_zero, Finset.prod_empty, qpochPSFin, PowerSeries.coeff_mk, PowerSeries.coeff_one]
            by_cases hk : k = 0
            · subst hk; simp
            · rw [if_neg hk]; by_cases h3 : 3 ∣ k
              · rw [if_pos h3, if_neg (by rcases h3 with ⟨c, hc⟩; omega)]
              · rw [if_neg h3]
          | succ M ih =>
            rw [Finset.prod_range_succ, ih, qpochPSFin_succ]
            ext k; rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
              mul_comm _ (PowerSeries.X ^ _), PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
            have hq : PowerSeries.coeff (k / 3) (qpochPSFin (1 : K) M * (1 - PowerSeries.C 1 * PowerSeries.X ^ (M + 1))) =
                PowerSeries.coeff (k / 3) (qpochPSFin (1 : K) M) -
                if M + 1 ≤ k / 3 then PowerSeries.coeff (k / 3 - (M + 1)) (qpochPSFin (1 : K) M) else 0 := by
              rw [map_one, one_mul, mul_sub, mul_one, map_sub, mul_comm _ (PowerSeries.X ^ _), PowerSeries.coeff_X_pow_mul']
            by_cases h3 : 3 ∣ k
            · rw [if_pos h3, if_pos h3, hq]
              by_cases hle : 3 * (M + 1) ≤ k
              · have h3' : 3 ∣ k - 3 * (M + 1) := by rcases h3 with ⟨c, hc⟩; exact ⟨c - (M + 1), by omega⟩
                rw [if_pos hle, if_pos h3', if_pos (by omega), show (k - 3 * (M + 1)) / 3 = k / 3 - (M + 1) by omega]
              · rw [if_neg hle, if_neg (by omega)]
            · rw [if_neg h3, if_neg h3]
              by_cases hle : 3 * (M + 1) ≤ k
              · have h3' : ¬ 3 ∣ k - 3 * (M + 1) := fun ⟨c, hc⟩ => h3 ⟨c + (M + 1), by omega⟩
                rw [if_pos hle, if_neg h3', sub_self]
              · rw [if_neg hle, sub_self]
        exact hind (n + 1)
      rw [hprod, PowerSeries.coeff_mk]
      split_ifs with hd
      · rw [← qpochPS_one, qpochPSFin_coeff_eq_qpochPS (1 : K) (by omega)]
      · rfl
    have hP1 := evalZPS_powQ3_qpochZPos (K := K) 1 (by decide) (by decide) n
    have hP2 := evalZPS_powQ3_qpochZPos (K := K) 2 (by decide) (by decide) n
    have hcomb : (∏ j ∈ Finset.range (n + 1), (1 - (PowerSeries.X : PowerSeries K) ^ (3 * (j + 1)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (3 * j + 1))) *
          (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (3 * j + 2)))) =
        qpochPSFin (1 : K) (3 * (n + 1)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      unfold qpochPSFin
      have htri : ∀ M : ℕ, ∏ j ∈ Finset.range M,
            ((1 - (PowerSeries.X : PowerSeries K) ^ (3 * (j + 1))) *
              ((1 - PowerSeries.X ^ (3 * j + 1)) * (1 - PowerSeries.X ^ (3 * j + 2)))) =
          ∏ j ∈ Finset.range (3 * M), (1 - PowerSeries.C (1 : K) * PowerSeries.X ^ (j + 1)) := fun M => by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.prod_range_succ, ih, show 3 * (M + 1) = 3 * M + 3 by omega,
            Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
          simp only [map_one, one_mul, show 3 * M + 2 + 1 = 3 * (M + 1) by omega]; ring
      exact htri (n + 1)
    rw [ps_coeff_mul]
    have hstep1 : ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (evalZPS (1 : Kˣ) 1 (powQ3 (embedPS eulerProd))) *
        PowerSeries.coeff (n - i) (evalZPS (1 : Kˣ) 1 (powQ3 (qpochZPos 1)) * evalZPS (1 : Kˣ) 2 (powQ3 (qpochZPos 1))) =
        PowerSeries.coeff n ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (3 * (j + 1)))) *
          ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (3 * j + 1))) *
            (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (3 * j + 2))))) := by
      rw [ps_coeff_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
      rw [hE3 i hi', ps_coeff_mul, ps_coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n - i := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
      rw [hP1 j (by omega), hP2 (n - i - j) (by omega)]; rfl
    rw [hstep1, hcomb, ← qpochPS_one, qpochPSFin_coeff_eq_qpochPS (1 : K) (by omega)]
  rw [hRHS] at hpow
  apply eq_iff; intro m k
  by_cases hm : m = 0
  · subst hm
    by_cases hk : 0 ≤ k
    · have hk' : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      rw [embedPS_coeff, if_pos ⟨rfl, hk⟩, ← hk', ← hLHS k.toNat, hpow, Int.toNat_natCast]
    · push Not at hk
      rw [embedPS_coeff, if_neg (by omega)]
      rw [theta3, theta3Z_coeff_eq_sum 0 1 0 0 k (|k| + 2) (by simp only [abs_zero]; omega)]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]; intro h
      have hnn : 0 ≤ r * (3 * r + 1) / 2 := by
        have : 0 ≤ r * (3 * r + 1) := by
          rcases le_or_gt 0 r with hr | hr
          · nlinarith
          · have : r ≤ -1 := by omega
            nlinarith
        exact Int.ediv_nonneg this (by decide)
      omega
  · rw [embedPS_coeff, if_neg (by intro h; exact hm h.1)]
    rw [theta3, theta3Z_coeff_eq_sum 0 1 0 m k (|k| + 2) (by simp only [abs_zero]; omega)]
    refine Finset.sum_eq_zero fun r _ => by simp [hm]

section Dissect5
variable {K : Type*} [CommRing K]
noncomputable def dissect5 (r : ℕ) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => PowerSeries.coeff (5 * n + r) f
@[simp] lemma dissect5_coeff (r : ℕ) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (dissect5 r f) = PowerSeries.coeff (5 * n + r) f :=
  PowerSeries.coeff_mk n _
lemma dissect5_add (r : ℕ) (f g : PowerSeries K) :
    dissect5 r (f + g) = dissect5 r f + dissect5 r g := by
  ext n; simp
lemma dissect5_sub (r : ℕ) (f g : PowerSeries K) :
    dissect5 r (f - g) = dissect5 r f - dissect5 r g := by
  ext n; simp
lemma dissect5_neg (r : ℕ) (f : PowerSeries K) :
    dissect5 r (-f) = -dissect5 r f := by
  ext n; simp
lemma dissect5_C_mul (r : ℕ) (c : K) (f : PowerSeries K) :
    dissect5 r (PowerSeries.C c * f) = PowerSeries.C c * dissect5 r f := by
  ext n; simp
lemma eq_of_dissect5_eq {f g : PowerSeries K}
    (h : ∀ r < 5, dissect5 r f = dissect5 r g) : f = g := by
  ext n
  have hr : n % 5 < 5 := Nat.mod_lt n (by omega)
  have h1 := congrArg (PowerSeries.coeff (n / 5)) (h (n % 5) hr)
  simp only [dissect5_coeff, Nat.div_add_mod] at h1
  exact h1
lemma psPow_add {k : ℕ} (f g : PowerSeries K) :
    psPow k (f + g) = psPow k f + psPow k g := by
  ext n; simp only [psPow_coeff, map_add]; split_ifs <;> simp
lemma psPow_sub {k : ℕ} (f g : PowerSeries K) :
    psPow k (f - g) = psPow k f - psPow k g := by
  ext n; simp only [psPow_coeff, map_sub]; split_ifs <;> simp
lemma psPow_neg {k : ℕ} (f : PowerSeries K) :
    psPow k (-f) = -psPow k f := by
  ext n; simp only [psPow_coeff, map_neg]; split_ifs <;> simp
lemma psPow_C {k : ℕ} (hk : 0 < k) (c : K) :
    psPow k (PowerSeries.C c) = PowerSeries.C c := by
  ext n; rw [psPow_coeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst hn; simp [dvd_zero]
  · rw [if_neg hn]; split_ifs with h1 h2
    · exfalso; rcases h1 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left _ hk] at h2; subst h2; exact hn (mul_zero k)
    · rfl
    · rfl
lemma psPow_X {k : ℕ} (hk : 0 < k) :
    psPow k (PowerSeries.X (R := K)) = PowerSeries.X ^ k := by
  ext n; rw [psPow_coeff, PowerSeries.coeff_X_pow]
  split_ifs with h1 h2 h3
  · rw [h2, Nat.div_self hk, PowerSeries.coeff_X]; simp
  · have : n / k ≠ 1 := by
      rcases h1 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left _ hk]; intro hm; subst hm; exact h2 (mul_one k)
    rw [PowerSeries.coeff_X, if_neg this]
  · exact absurd (h3 ▸ dvd_refl k) h1
  · rfl
lemma psPow_pow {k : ℕ} (hk : 0 < k) (f : PowerSeries K) (m : ℕ) :
    psPow k (f ^ m) = psPow k f ^ m := by
  induction m with
  | zero => simp [psPow_one hk]
  | succ m ih => rw [pow_succ, pow_succ, psPow_mul hk, ih]
lemma psPow_C_mul {k : ℕ} (hk : 0 < k) (c : K) (f : PowerSeries K) :
    psPow k (PowerSeries.C c * f) = PowerSeries.C c * psPow k f := by
  rw [psPow_mul hk, psPow_C hk]
lemma psPow_comp {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (f : PowerSeries K) :
    psPow k (psPow l f) = psPow (k * l) f := by
  ext n; simp only [psPow_coeff]
  by_cases hkl : k * l ∣ n
  · rcases hkl with ⟨m, rfl⟩
    have hk' : k ∣ k * l * m := ⟨l * m, by ring⟩
    have hl' : l ∣ (k * l * m) / k := by
      rw [show k * l * m = k * (l * m) by ring, Nat.mul_div_cancel_left _ hk]; exact ⟨m, rfl⟩
    rw [if_pos hk', if_pos hl', if_pos ⟨m, rfl⟩]
    rw [show k * l * m = k * (l * m) by ring, Nat.mul_div_cancel_left _ hk,
      Nat.mul_div_cancel_left _ hl, show k * (l * m) = (k * l) * m by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hk hl)]
  · rw [if_neg hkl]
    split_ifs with h1 h2
    · exfalso; apply hkl
      rcases h1 with ⟨a, rfl⟩
      rw [Nat.mul_div_cancel_left _ hk] at h2
      rcases h2 with ⟨b, rfl⟩
      exact ⟨b, by ring⟩
    · rfl
    · rfl
lemma psPow_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) (f : PowerSeries R) :
    PowerSeries.map φ (psPow k f) = psPow k (PowerSeries.map φ f) := by
  ext n; simp only [PowerSeries.coeff_map, psPow_coeff]; split_ifs <;> simp
lemma dissect5_psPow5_mul (r : ℕ) (hr : r < 5) (a b : PowerSeries K) :
    dissect5 r (psPow 5 a * b) = a * dissect5 r b := by
  ext n
  rw [dissect5_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (psPow 5 a) * PowerSeries.coeff j b)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i a * PowerSeries.coeff j (dissect5 r b))]
  have hzero : ∀ i ∈ Finset.range (5 * n + r + 1), ¬(5 ∣ i) →
      PowerSeries.coeff i (psPow 5 a) * PowerSeries.coeff (5 * n + r - i) b = 0 := by
    intro i _ hnd; rw [psPow_coeff, if_neg hnd, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun i => 5 ∣ i) (by
    intro i hi hne; by_contra hnd; exact hne (hzero i hi hnd))]
  refine Finset.sum_bij (fun i _ => i / 5) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter] at hi₁ hi₂
    rcases hi₁.2 with ⟨m₁, rfl⟩; rcases hi₂.2 with ⟨m₂, rfl⟩
    simp only [Nat.mul_div_cancel_left _ (by omega : 0 < 5)] at heq
    rw [heq]
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨5 * k, ?_, Nat.mul_div_cancel_left _ (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, dvd_mul_right 5 k⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi.2 with ⟨k, rfl⟩
    rw [psPow_coeff, if_pos (dvd_mul_right 5 k), Nat.mul_div_cancel_left _ (by omega), dissect5_coeff]
    have h1 : 5 * n + r - 5 * k = 5 * (n - k) + r := by omega
    rw [h1]
lemma dissect5_X_pow_mul_psPow5 (r j : ℕ) (hr : r < 5) (hj : j < 5) (a : PowerSeries K) :
    dissect5 r (PowerSeries.X ^ j * psPow 5 a) =
      if r = j then a else 0 := by
  ext n
  rw [dissect5_coeff, PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h3
  · rw [psPow_coeff]
    have hd : 5 ∣ 5 * n + r - j := ⟨n, by omega⟩
    rw [if_pos hd, show (5 * n + r - j) / 5 = n by omega]
  · rw [psPow_coeff]
    have hnd : ¬(5 ∣ 5 * n + r - j) := by omega
    rw [if_neg hnd, map_zero]
  · omega
  · simp
lemma dissect5_X_mul (r : ℕ) (f : PowerSeries K) :
    dissect5 r (PowerSeries.X * f) =
      if r = 0 then PowerSeries.X * dissect5 4 f else dissect5 (r - 1) f := by
  ext n
  have hX : PowerSeries.X * f = PowerSeries.X ^ 1 * f := by rw [pow_one]
  rw [dissect5_coeff, hX, PowerSeries.coeff_X_pow_mul']
  by_cases hr : r = 0
  · subst hr; rw [if_pos rfl]
    have hX2 : PowerSeries.X * dissect5 4 f = PowerSeries.X ^ 1 * dissect5 4 f := by rw [pow_one]
    rw [hX2, PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero => simp
    | succ m =>
      rw [if_pos (by omega), if_pos (by omega), dissect5_coeff]
      have : 5 * (m + 1) + 0 - 1 = 5 * (m + 1 - 1) + 4 := by omega
      rw [this]
  · rw [if_neg hr, if_pos (by omega), dissect5_coeff]
    have : 5 * n + r - 1 = 5 * n + (r - 1) := by omega
    rw [this]
lemma dissect5_X_pow_mul_of_lt (r j : ℕ) (hr : r < 5) (hj : j < 5) (f : PowerSeries K) :
    dissect5 r (PowerSeries.X ^ j * f) =
      if j ≤ r then dissect5 (r - j) f else PowerSeries.X * dissect5 (r + 5 - j) f := by
  ext n
  rw [dissect5_coeff, PowerSeries.coeff_X_pow_mul']
  by_cases hjr : j ≤ r
  · rw [if_pos hjr, if_pos (by omega), dissect5_coeff]
    have : 5 * n + r - j = 5 * n + (r - j) := by omega
    rw [this]
  · rw [if_neg hjr]
    have hX : PowerSeries.X * dissect5 (r + 5 - j) f = PowerSeries.X ^ 1 * dissect5 (r + 5 - j) f := by rw [pow_one]
    rw [hX, PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero => rw [if_neg (by omega), if_neg (by omega)]
    | succ m =>
      rw [if_pos (by omega), if_pos (by omega), dissect5_coeff]
      have : 5 * (m + 1) + r - j = 5 * (m + 1 - 1) + (r + 5 - j) := by omega
      rw [this]
lemma dissect5_reconstruct (f : PowerSeries K) :
    f = psPow 5 (dissect5 0 f) + PowerSeries.X * psPow 5 (dissect5 1 f) +
      PowerSeries.X ^ 2 * psPow 5 (dissect5 2 f) + PowerSeries.X ^ 3 * psPow 5 (dissect5 3 f) +
      PowerSeries.X ^ 4 * psPow 5 (dissect5 4 f) := by
  apply eq_of_dissect5_eq; intro r hr
  have h0 : dissect5 r (psPow 5 (dissect5 0 f)) = if r = 0 then dissect5 0 f else 0 := by
    simpa using dissect5_X_pow_mul_psPow5 r 0 hr (by omega) (dissect5 0 f)
  have h1 : dissect5 r (PowerSeries.X * psPow 5 (dissect5 1 f)) = if r = 1 then dissect5 1 f else 0 := by
    simpa using dissect5_X_pow_mul_psPow5 r 1 hr (by omega) (dissect5 1 f)
  have h2 := dissect5_X_pow_mul_psPow5 r 2 hr (by omega) (dissect5 2 f)
  have h3 := dissect5_X_pow_mul_psPow5 r 3 hr (by omega) (dissect5 3 f)
  have h4 := dissect5_X_pow_mul_psPow5 r 4 hr (by omega) (dissect5 4 f)
  simp only [dissect5_add, h0, h1, h2, h3, h4]
  interval_cases r <;> simp
lemma eulerProd_isUnit : IsUnit (eulerProd (K := K)) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by rw [eulerProd_constantCoeff]; exact isUnit_one)
noncomputable def substQTheta (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) : ThetaSeries K where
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
    rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)] at hne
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
    simp only [Finset.mem_coe, Finset.mem_union, S1, S2, Finset.mem_image,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_cases hm : 0 ≤ m
    · left
      refine ⟨(m, d), ⟨?_, hne⟩, rfl⟩
      have hrm : (k : ℤ) * q_lo * m ≤ r * m := mul_le_mul_of_nonneg_right hdiv_lo hm
      have hkm : (k : ℤ) * (d + q_lo * m) < (k : ℤ) * M := by nlinarith
      exact le_of_lt (lt_of_mul_lt_mul_left hkm (le_of_lt hkZ))
    · right
      refine ⟨(m, d), ⟨?_, hne⟩, rfl⟩
      have hrm : (k : ℤ) * q_hi * m ≤ r * m := mul_le_mul_of_nonpos_right hdiv_hi (by omega)
      have hkm : (k : ℤ) * (d + q_hi * m) < (k : ℤ) * M := by nlinarith
      exact le_of_lt (lt_of_mul_lt_mul_left hkm (le_of_lt hkZ))
@[simp] lemma substQTheta_coeff (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) (m n : ℤ) :
    (substQTheta k hk f).coeff m n = if (k : ℤ) ∣ n then f.coeff m (n / (k : ℤ)) else 0 := rfl
lemma substQTheta_add (k : ℕ) (hk : 0 < k) (f g : ThetaSeries K) :
    substQTheta k hk (f + g) = substQTheta k hk f + substQTheta k hk g := by
  apply eq_iff; intro m n; simp only [substQTheta_coeff, add_coeff]; split_ifs <;> simp
lemma substQTheta_sub (k : ℕ) (hk : 0 < k) (f g : ThetaSeries K) :
    substQTheta k hk (f - g) = substQTheta k hk f - substQTheta k hk g := by
  apply eq_iff; intro m n; simp only [substQTheta_coeff, sub_coeff]; split_ifs <;> simp
lemma substQTheta_neg (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) :
    substQTheta k hk (-f) = -substQTheta k hk f := by
  apply eq_iff; intro m n; simp only [substQTheta_coeff, neg_coeff]; split_ifs <;> simp
lemma substQTheta_mul (k : ℕ) (hk : 0 < k) (f g : ThetaSeries K) :
    substQTheta k hk (f * g) = substQTheta k hk f * substQTheta k hk g := by
  classical
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply eq_iff; intro m n
  rw [substQTheta_coeff]
  by_cases hkn : (k : ℤ) ∣ n
  · rw [if_pos hkn]
    rcases hkn with ⟨d, rfl⟩
    rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)]
    have hf_supp := (mul_support_finite f g m d)
    have hsf_supp := (mul_support_finite (substQTheta k hk f) (substQTheta k hk g) m ((k : ℤ) * d))
    let P := hf_supp.toFinset ∪ (hsf_supp.toFinset.image fun p => (p.1, p.2 / (k : ℤ)))
    let Q := hsf_supp.toFinset ∪ (P.image fun p => (p.1, (k : ℤ) * p.2))
    change (mul f g).coeff m d = (mul (substQTheta k hk f) (substQTheta k hk g)).coeff m ((k : ℤ) * d)
    rw [mul_coeff_eq_sum f g m d P (fun p h1 h2 =>
      Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩))]
    rw [mul_coeff_eq_sum (substQTheta k hk f) (substQTheta k hk g) m ((k : ℤ) * d) Q (fun p h1 h2 =>
      Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩))]
    conv_rhs =>
      rw [← Finset.sum_filter_of_ne (p := fun p : ℤ × ℤ => (k : ℤ) ∣ p.2) (by
        intro p _ hne
        by_contra hnd; apply hne
        rw [substQTheta_coeff, if_neg hnd, zero_mul])]
    refine (Finset.sum_bij (fun p _ => (p.1, p.2 / (k : ℤ))) ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rcases hp.2 with ⟨b, hb⟩
      by_cases hmem : p ∈ hsf_supp.toFinset
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hmem, rfl⟩)
      · simp only [Q, Finset.mem_union, Finset.mem_image] at hp
        rcases hp.1 with h1 | ⟨q, hq, hqp⟩
        · exact absurd h1 hmem
        · have hq2 : (p.1, p.2 / (k : ℤ)) = q := by
            rcases q with ⟨qa, qb⟩
            have h1 : qa = p.1 := congrArg Prod.fst hqp
            have h2 : (k : ℤ) * qb = p.2 := congrArg Prod.snd hqp
            rw [← h1, ← h2, Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)]
          rw [hq2]; exact hq
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      rcases hp₁.2 with ⟨b₁, hb₁⟩; rcases hp₂.2 with ⟨b₂, hb₂⟩
      have h1 : p₁.1 = p₂.1 := congrArg Prod.fst (a₁ := (p₁.1, p₁.2 / (k : ℤ))) (a₂ := (p₂.1, p₂.2 / (k : ℤ))) heq
      have h2 : p₁.2 / (k : ℤ) = p₂.2 / (k : ℤ) := congrArg Prod.snd (a₁ := (p₁.1, p₁.2 / (k : ℤ))) (a₂ := (p₂.1, p₂.2 / (k : ℤ))) heq
      rw [hb₁, hb₂, Int.mul_ediv_cancel_left _ (ne_of_gt hkZ),
        Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)] at h2
      exact Prod.ext h1 (by rw [hb₁, hb₂, h2])
    · intro q hq
      refine ⟨(q.1, (k : ℤ) * q.2), ?_, Prod.ext rfl (Int.mul_ediv_cancel_left _ (ne_of_gt hkZ))⟩
      simp only [Finset.mem_filter]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hq, rfl⟩), dvd_mul_right (k : ℤ) q.2⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rcases hp.2 with ⟨b, hb⟩
      rw [hb, substQTheta_coeff, substQTheta_coeff, if_pos (dvd_mul_right (k : ℤ) b)]
      have hd2 : (k : ℤ) ∣ (k : ℤ) * d - (k : ℤ) * b := ⟨d - b, by ring⟩
      rw [if_pos hd2, Int.mul_ediv_cancel_left _ (ne_of_gt hkZ),
        show (k : ℤ) * d - (k : ℤ) * b = (k : ℤ) * (d - b) by ring,
        Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)]
  · rw [if_neg hkn]
    have hsf := mul_support_finite (substQTheta k hk f) (substQTheta k hk g) m n
    change (0 : K) = (mul (substQTheta k hk f) (substQTheta k hk g)).coeff m n
    rw [mul_coeff_eq_sum (substQTheta k hk f) (substQTheta k hk g) m n hsf.toFinset
      (fun p h1 h2 => (Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩)]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    by_cases h1 : (k : ℤ) ∣ p.2
    · have h2 : ¬((k : ℤ) ∣ n - p.2) := by
        intro h2; apply hkn
        rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
        exact ⟨a + b, by linarith⟩
      rw [substQTheta_coeff, substQTheta_coeff, if_neg h2, mul_zero]
    · rw [substQTheta_coeff, if_neg h1, zero_mul]
lemma substQTheta_embedPS (k : ℕ) (hk : 0 < k) (a : PowerSeries K) :
    substQTheta k hk (embedPS a) = embedPS (psPow k a) := by
  apply eq_iff; intro m n
  simp only [substQTheta_coeff, embedPS_coeff, psPow_coeff]
  by_cases hm : m = 0
  · subst hm; simp only [true_and]
    by_cases hn : 0 ≤ n
    · have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
      lift n to ℕ using hn
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Int.ofNat_dvd]
      by_cases hd : k ∣ n
      · rcases hd with ⟨m, rfl⟩
        rw [if_pos (dvd_mul_right k m), if_pos (dvd_mul_right k m), Nat.cast_mul,
          Int.mul_ediv_cancel_left _ (ne_of_gt hkZ), if_pos (Int.natCast_nonneg m),
          Int.toNat_natCast, Nat.mul_div_cancel_left _ hk]
      · simp [hd]
    · rw [if_neg hn]
      split_ifs with hd hpos
      · exfalso; have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
        rcases hd with ⟨d, rfl⟩
        rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)] at hpos
        exact hn (mul_nonneg (le_of_lt hkZ) hpos)
      · rfl
      · rfl
  · simp [hm]
lemma substQTheta_deltaZ (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) :
    substQTheta k hk (deltaZ f) = deltaZ (substQTheta k hk f) := by
  apply eq_iff; intro m n
  simp only [substQTheta_coeff, deltaZ_coeff]; split_ifs <;> simp
lemma substQTheta_monomial (k : ℕ) (hk : 0 < k) (a b : ℤ) (c : K) :
    substQTheta k hk (monomial a b c) = monomial a ((k : ℤ) * b) c := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply eq_iff; intro m n
  simp only [substQTheta_coeff]
  change (if (k : ℤ) ∣ n then if m = a ∧ n / (k : ℤ) = b then c else 0 else 0) =
    if m = a ∧ n = (k : ℤ) * b then c else 0
  by_cases h : m = a ∧ n = (k : ℤ) * b
  · rcases h with ⟨rfl, rfl⟩
    rw [if_pos (dvd_mul_right (k : ℤ) b), Int.mul_ediv_cancel_left _ (ne_of_gt hkZ), if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
  · rw [if_neg h]
    split_ifs with hd h1
    · exfalso; apply h; refine ⟨h1.1, ?_⟩
      rcases hd with ⟨d, rfl⟩; rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)] at h1; rw [h1.2]
    · rfl
    · rfl
lemma substQTheta_C (k : ℕ) (hk : 0 < k) (c : K) :
    substQTheta k hk (C c) = C c := by
  simpa [C] using substQTheta_monomial k hk 0 0 c
lemma substQTheta_one (k : ℕ) (hk : 0 < k) :
    substQTheta k hk (1 : ThetaSeries K) = 1 := by
  change substQTheta k hk (C (1 : K)) = C (1 : K)
  exact substQTheta_C k hk (1 : K)
lemma substQTheta_scaleZ (k : ℕ) (hk : 0 < k) (a : Kˣ) (f : ThetaSeries K) :
    substQTheta k hk (scaleZ a f) = scaleZ a (substQTheta k hk f) := by
  apply eq_iff; intro m n; simp only [substQTheta_coeff, scaleZ_coeff]; split_ifs <;> simp
lemma substQTheta_flipZ (k : ℕ) (hk : 0 < k) (f : ThetaSeries K) :
    substQTheta k hk (flipZ f) = flipZ (substQTheta k hk f) := by
  apply eq_iff; intro m n; simp only [substQTheta_coeff, flipZ_coeff]
lemma substQTheta_shiftZ (k : ℕ) (hk : 0 < k) (r : ℤ) (f : ThetaSeries K) :
    substQTheta k hk (shiftZ r f) = shiftZ ((k : ℤ) * r) (substQTheta k hk f) := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
  apply eq_iff; intro m n
  simp only [substQTheta_coeff, shiftZ_coeff]
  have hd_iff : (k : ℤ) ∣ n ↔ (k : ℤ) ∣ n - (k : ℤ) * r * m := by
    constructor <;> rintro ⟨d, hd⟩
    · exact ⟨d - r * m, by linarith⟩
    · exact ⟨d + r * m, by linarith⟩
  by_cases hkn : (k : ℤ) ∣ n
  · rw [if_pos hkn, if_pos (hd_iff.1 hkn)]
    rcases hkn with ⟨d, rfl⟩
    rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ),
      show (k : ℤ) * d - (k : ℤ) * r * m = (k : ℤ) * (d - r * m) by ring,
      Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)]
  · rw [if_neg hkn, if_neg (fun h => hkn (hd_iff.2 h))]
noncomputable def substQ5Hom : ThetaSeries K →+* ThetaSeries K where
  toFun := substQTheta 5 (by omega)
  map_one' := substQTheta_one 5 (by omega)
  map_mul' := substQTheta_mul 5 (by omega)
  map_zero' := by apply eq_iff; intro m n; simp [substQTheta_coeff]
  map_add' := substQTheta_add 5 (by omega)
end Dissect5
section EvalQ5
def Bounded5 (f : ThetaSeries (LaurentPolynomial ℤ)) : Prop :=
  ∀ r N : ℤ, {p : ℤ × ℤ × ℤ | 5 * p.2.1 + p.2.2 + r * p.1 ≤ N ∧ (f.coeff p.1 p.2.1).coeff p.2.2 ≠ 0}.Finite
lemma Bounded5.mono {f : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f)
    {g : ThetaSeries (LaurentPolynomial ℤ)}
    (hsub : ∀ m k j, (g.coeff m k).coeff j ≠ 0 → (f.coeff m k).coeff j ≠ 0) :
    Bounded5 g := fun r N => (hf r N).subset fun _ hp => ⟨hp.1, hsub _ _ _ hp.2⟩
lemma Bounded5_zero : Bounded5 (0 : ThetaSeries (LaurentPolynomial ℤ)) := fun _ _ => by
  simp [Set.finite_empty]
lemma Bounded5_monomial (a b j : ℤ) (c : ℤ) :
    Bounded5 (monomial a b (AddMonoidAlgebra.single j c : LaurentPolynomial ℤ)) := fun r N => by
  refine ({(a, b, j)} : Set (ℤ × ℤ × ℤ)).toFinite.subset ?_
  rintro ⟨m, k, l⟩ ⟨_, hne⟩
  change (if m = a ∧ k = b then AddMonoidAlgebra.single j c else (0 : LaurentPolynomial ℤ)).coeff l ≠ 0 at hne
  split_ifs at hne with h
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    refine ⟨h.1, h.2, ?_⟩
    by_contra hlj; apply hne
    change (Finsupp.single j c) l = 0; exact Finsupp.single_eq_of_ne hlj
  · exact absurd (by simp) hne
lemma Bounded5_C (p : LaurentPolynomial ℤ) : Bounded5 (C p) := fun r N => by
  refine (p.coeff.support.image fun j => ((0 : ℤ), (0 : ℤ), j)).finite_toSet.subset ?_
  rintro ⟨m, k, l⟩ ⟨_, hne⟩
  change (if m = 0 ∧ k = 0 then p else (0 : LaurentPolynomial ℤ)).coeff l ≠ 0 at hne
  split_ifs at hne with h
  · simp only [Finset.mem_coe, Finset.mem_image, Finsupp.mem_support_iff]
    exact ⟨l, hne, Prod.ext h.1.symm (Prod.ext h.2.symm rfl)⟩
  · exact absurd (by simp) hne
lemma Bounded5_add {f g : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) (hg : Bounded5 g) :
    Bounded5 (f + g) := fun r N => ((hf r N).union (hg r N)).subset fun p hp => by
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnot
  have h1 := hnot.1 hp.1; have h2 := hnot.2 hp.1
  apply hp.2; simp [add_coeff, h1, h2]
lemma Bounded5_neg {f : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) :
    Bounded5 (-f) := fun r N => (hf r N).subset fun p hp => by
  refine ⟨hp.1, fun h0 => hp.2 ?_⟩
  simp [neg_coeff, h0]
lemma Bounded5_sub {f g : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) (hg : Bounded5 g) :
    Bounded5 (f - g) := by
  rw [sub_eq_add_neg]; exact Bounded5_add hf (Bounded5_neg hg)
lemma Bounded5_deltaZ {f : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) :
    Bounded5 (deltaZ f) := fun r N => (hf r N).subset fun p hp => by
  refine ⟨hp.1, fun h0 => hp.2 ?_⟩
  rw [deltaZ_coeff, show ((p.1 : LaurentPolynomial ℤ) * f.coeff p.1 p.2.1) =
    p.1 • f.coeff p.1 p.2.1 by simp [zsmul_eq_mul], AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h0, smul_zero]
lemma Bounded5.exists_min_bound {f : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) (r : ℤ) :
    ∃ B : ℤ, ∀ m k j, (f.coeff m k).coeff j ≠ 0 → B ≤ 5 * k + j + r * m := by
  classical
  let S := (hf r 0).toFinset
  by_cases hne : S.Nonempty
  · obtain ⟨p0, hp0, hmin⟩ := S.exists_min_image (fun p => 5 * p.2.1 + p.2.2 + r * p.1) hne
    refine ⟨min 0 (5 * p0.2.1 + p0.2.2 + r * p0.1), fun m k j hcoeff => ?_⟩
    by_cases h0 : 5 * k + j + r * m ≤ 0
    · have hmem : (m, k, j) ∈ S := (Set.Finite.mem_toFinset _).2 ⟨h0, hcoeff⟩
      exact le_trans (min_le_right _ _) (hmin _ hmem)
    · exact le_trans (min_le_left _ _) (by omega)
  · refine ⟨0, fun m k j hcoeff => ?_⟩
    by_contra hlt
    have hmem : (m, k, j) ∈ S := (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hcoeff⟩
    exact hne ⟨(m, k, j), hmem⟩
lemma Bounded5_mul {f g : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) (hg : Bounded5 g) :
    Bounded5 (f * g) := fun r N => by
  classical
  obtain ⟨Bf, hBf⟩ := hf.exists_min_bound r
  obtain ⟨Bg, hBg⟩ := hg.exists_min_bound r
  let Sf := (hf r (N - Bg)).toFinset
  let Sg := (hg r (N - Bf)).toFinset
  refine ((Sf ×ˢ Sg).image fun pq =>
    (pq.1.1 + pq.2.1, pq.1.2.1 + pq.2.2.1, pq.1.2.2 + pq.2.2.2)).finite_toSet.subset ?_
  rintro ⟨m, k, j⟩ ⟨hle, hne⟩
  have hsupp := mul_support_finite f g m k
  change ((mul f g).coeff m k).coeff j ≠ 0 at hne
  rw [mul_coeff_eq_sum f g m k hsupp.toFinset (fun p h1 h2 => (Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩)] at hne
  have hex : ∃ p ∈ hsupp.toFinset, ((f.coeff p.1 p.2) * (g.coeff (m - p.1) (k - p.2))).coeff j ≠ 0 := by
    by_contra hall; push Not at hall; apply hne
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero hall
  rcases hex with ⟨⟨a, b⟩, _, hmulne⟩
  rw [AddMonoidAlgebra.coeff_mul] at hmulne
  have hex2 : ∃ j1 ∈ (f.coeff a b).coeff.support, ∃ j2 ∈ (g.coeff (m - a) (k - b)).coeff.support,
      j1 + j2 = j := by
    by_contra hall; push Not at hall; apply hmulne
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun j1 hj1 => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun j2 hj2 => ?_
    rw [if_neg (hall j1 hj1 j2 hj2)]
  rcases hex2 with ⟨j1, hj1, j2, hj2, hjj⟩
  have hf1 : (f.coeff a b).coeff j1 ≠ 0 := Finsupp.mem_support_iff.1 hj1
  have hg2 : (g.coeff (m - a) (k - b)).coeff j2 ≠ 0 := Finsupp.mem_support_iff.1 hj2
  have hbf := hBf a b j1 hf1
  have hbg := hBg (m - a) (k - b) j2 hg2
  have hsum_eq : (5 * b + j1 + r * a) + (5 * (k - b) + j2 + r * (m - a)) = 5 * k + j + r * m := by
    linarith
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Sf, Sg,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨((a, b, j1), (m - a, k - b, j2)), ⟨⟨by linarith, hf1⟩, ⟨by linarith, hg2⟩⟩, ?_⟩
  ext <;> dsimp <;> omega
noncomputable def evalQ5 (f : ThetaSeries (LaurentPolynomial ℤ)) (hf : Bounded5 f) : ThetaSeries ℤ where
  coeff := fun m n =>
    ∑ p ∈ (hf 0 n).toFinset.filter (fun p => p.1 = m ∧ 5 * p.2.1 + p.2.2 = n),
      (f.coeff p.1 p.2.1).coeff p.2.2
  finite_below := fun r N => by
    classical
    refine ((hf r N).toFinset.image fun p => (p.1, 5 * p.2.1 + p.2.2)).finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hex : ∃ p ∈ (hf 0 n).toFinset.filter (fun p => p.1 = m ∧ 5 * p.2.1 + p.2.2 = n),
        (f.coeff p.1 p.2.1).coeff p.2.2 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨⟨pm, pk, pj⟩, hmem, hpne⟩
    simp only [Finset.mem_filter] at hmem
    rcases hmem.2 with ⟨rfl, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨(pm, pk, pj), ⟨hle, hpne⟩, rfl⟩
lemma evalQ5_coeff_eq_sum {f : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f)
    (m n : ℤ) (S : Finset (ℤ × ℤ))
    (hS : ∀ k j, 5 * k + j = n → (f.coeff m k).coeff j ≠ 0 → (k, j) ∈ S) :
    (evalQ5 f hf).coeff m n =
      ∑ kj ∈ S, if 5 * kj.1 + kj.2 = n then (f.coeff m kj.1).coeff kj.2 else 0 := by
  classical
  change ∑ p ∈ (hf 0 n).toFinset.filter (fun p => p.1 = m ∧ 5 * p.2.1 + p.2.2 = n),
      (f.coeff p.1 p.2.1).coeff p.2.2 = _
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun p _ _ => (p.2.1, p.2.2)) ?_ ?_ ?_ ?_
  · intro p hp hne
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp ⊢
    rcases hp.2 with ⟨rfl, rfl⟩
    exact ⟨hS p.2.1 p.2.2 rfl hne, rfl⟩
  · intro p1 hp1 _ p2 hp2 _ heq
    simp only [Finset.mem_filter] at hp1 hp2
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (Prod.ext heq.1 heq.2)
  · intro kj hkj hne
    simp only [Finset.mem_filter] at hkj
    refine ⟨(m, kj.1, kj.2), ?_, hne, rfl⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨by change 5 * kj.1 + kj.2 + 0 * m ≤ n; linarith [hkj.2], hne⟩, trivial, hkj.2⟩
  · intro p hp _
    simp only [Finset.mem_filter] at hp
    simp [hp.2.1]
lemma evalQ5_proof_irrel {f : ThetaSeries (LaurentPolynomial ℤ)} (h1 h2 : Bounded5 f) :
    evalQ5 f h1 = evalQ5 f h2 := rfl
lemma evalQ5_congr {f g : ThetaSeries (LaurentPolynomial ℤ)} (h : f = g)
    (hf : Bounded5 f) (hg : Bounded5 g) : evalQ5 f hf = evalQ5 g hg := by
  subst h; exact evalQ5_proof_irrel hf hg
lemma evalQ5_add {f g : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) (hg : Bounded5 g) :
    evalQ5 (f + g) (Bounded5_add hf hg) = evalQ5 f hf + evalQ5 g hg := by
  classical
  apply eq_iff; intro m n
  let S := ((hf 0 n).toFinset ∪ (hg 0 n).toFinset).image fun p => (p.2.1, p.2.2)
  have hSf : ∀ k j, 5 * k + j = n → (f.coeff m k).coeff j ≠ 0 → (k, j) ∈ S := fun k j hkj hne =>
    Finset.mem_image.2 ⟨(m, k, j), Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨by linarith, hne⟩), rfl⟩
  have hSg : ∀ k j, 5 * k + j = n → (g.coeff m k).coeff j ≠ 0 → (k, j) ∈ S := fun k j hkj hne =>
    Finset.mem_image.2 ⟨(m, k, j), Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨by linarith, hne⟩), rfl⟩
  rw [add_coeff, evalQ5_coeff_eq_sum hf m n S hSf, evalQ5_coeff_eq_sum hg m n S hSg,
    evalQ5_coeff_eq_sum (Bounded5_add hf hg) m n S (fun k j hkj hne => by
      by_cases h1 : (f.coeff m k).coeff j = 0
      · apply hSg k j hkj; intro h2; apply hne; simp [add_coeff, h1, h2]
      · exact hSf k j hkj h1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun kj _ => ?_
  split_ifs <;> simp [add_coeff]
lemma evalQ5_neg {f : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) :
    evalQ5 (-f) (Bounded5_neg hf) = -evalQ5 f hf := by
  classical
  apply eq_iff; intro m n
  let S := (hf 0 n).toFinset.image fun p => (p.2.1, p.2.2)
  have hSf : ∀ k j, 5 * k + j = n → (f.coeff m k).coeff j ≠ 0 → (k, j) ∈ S := fun k j hkj hne =>
    Finset.mem_image.2 ⟨(m, k, j), (Set.Finite.mem_toFinset _).2 ⟨by linarith, hne⟩, rfl⟩
  rw [neg_coeff, evalQ5_coeff_eq_sum hf m n S hSf,
    evalQ5_coeff_eq_sum (Bounded5_neg hf) m n S (fun k j hkj hne => hSf k j hkj (by intro h0; apply hne; simp [neg_coeff, h0])),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun kj _ => ?_
  split_ifs <;> simp [neg_coeff]
lemma evalQ5_sub {f g : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) (hg : Bounded5 g) :
    evalQ5 (f - g) (Bounded5_sub hf hg) = evalQ5 f hf - evalQ5 g hg := by
  have h1 : evalQ5 (f + -g) (Bounded5_add hf (Bounded5_neg hg)) = evalQ5 f hf - evalQ5 g hg := by
    rw [evalQ5_add hf (Bounded5_neg hg), evalQ5_neg hg, sub_eq_add_neg]
  exact (evalQ5_congr (sub_eq_add_neg f g) _ _).trans h1
lemma evalQ5_deltaZ {f : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) :
    evalQ5 (deltaZ f) (Bounded5_deltaZ hf) = deltaZ (evalQ5 f hf) := by
  classical
  apply eq_iff; intro m n
  let S := (hf 0 n).toFinset.image fun p => (p.2.1, p.2.2)
  have hSf : ∀ k j, 5 * k + j = n → (f.coeff m k).coeff j ≠ 0 → (k, j) ∈ S := fun k j hkj hne =>
    Finset.mem_image.2 ⟨(m, k, j), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; linarith, hne⟩, rfl⟩
  have hcz : ∀ k j, ((deltaZ f).coeff m k).coeff j = m * (f.coeff m k).coeff j := fun k j => by
    rw [deltaZ_coeff, show ((m : LaurentPolynomial ℤ) * f.coeff m k) = m • f.coeff m k by simp [zsmul_eq_mul],
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [deltaZ_coeff, evalQ5_coeff_eq_sum hf m n S hSf,
    evalQ5_coeff_eq_sum (Bounded5_deltaZ hf) m n S (fun k j hkj hne =>
      hSf k j hkj (by intro h0; apply hne; rw [hcz, h0, mul_zero])),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun kj _ => ?_
  split_ifs <;> simp [hcz]
lemma evalQ5_monomial (a b j c : ℤ) :
    evalQ5 (monomial a b (AddMonoidAlgebra.single j c : LaurentPolynomial ℤ)) (Bounded5_monomial a b j c) =
      monomial a (5 * b + j) c := by
  classical
  apply eq_iff; intro m n
  rw [evalQ5_coeff_eq_sum _ m n {(b, j)} (fun k l _ hne => by
    change (if m = a ∧ k = b then AddMonoidAlgebra.single j c else (0 : LaurentPolynomial ℤ)).coeff l ≠ 0 at hne
    split_ifs at hne with h
    · have hlj : l = j := by
        by_contra hne'; apply hne; change (Finsupp.single j c) l = 0
        exact Finsupp.single_eq_of_ne hne'
      simp [h.2, hlj]
    · exact absurd (by simp) hne)]
  rw [Finset.sum_singleton]
  change (if 5 * b + j = n then (if m = a ∧ b = b then AddMonoidAlgebra.single j c else (0 : LaurentPolynomial ℤ)).coeff j else 0) =
    if m = a ∧ n = 5 * b + j then c else 0
  by_cases h1 : m = a ∧ n = 5 * b + j
  · rcases h1 with ⟨rfl, rfl⟩
    rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
    change (Finsupp.single j c) j = c; exact Finsupp.single_eq_same
  · rw [if_neg h1]
    split_ifs with h2 h3
    · exfalso; exact h1 ⟨h3.1, h2.symm⟩
    · simp
    · rfl
lemma evalQ5_C_Tpow (a : ℤ) :
    evalQ5 (C (((laurentT ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)))
      (Bounded5_C _) = monomial 0 a 1 := by
  have hT : (((laurentT ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
      AddMonoidAlgebra.single a (1 : ℤ) := by
    have : (laurentT : (LaurentPolynomial ℤ)ˣ) ^ a =
        ⟨AddMonoidAlgebra.single a 1, AddMonoidAlgebra.single (-a) 1,
          by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel]; rfl,
          by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel]; rfl⟩ := by
      induction a with
      | zero => apply Units.ext; rfl
      | succ k ih =>
        apply Units.ext
        rw [zpow_add_one, Units.val_mul, congrArg Units.val ih]
        change AddMonoidAlgebra.single (k : ℤ) (1 : ℤ) * AddMonoidAlgebra.single 1 1 = AddMonoidAlgebra.single ((k : ℤ) + 1) 1
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
      | pred k ih =>
        apply Units.ext
        rw [zpow_sub_one, Units.val_mul, congrArg Units.val ih]
        change AddMonoidAlgebra.single (-(k : ℤ)) (1 : ℤ) * AddMonoidAlgebra.single (-1) 1 = AddMonoidAlgebra.single (-(k : ℤ) - 1) 1
        rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl
    exact congrArg Units.val this
  have hEq : C (((laurentT ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
      monomial 0 0 (AddMonoidAlgebra.single a 1) := by rw [C, hT]
  rw [evalQ5_congr hEq _ (Bounded5_monomial 0 0 a 1), evalQ5_monomial]; simp
lemma evalQ5_mul {f g : ThetaSeries (LaurentPolynomial ℤ)} (hf : Bounded5 f) (hg : Bounded5 g) :
    evalQ5 (f * g) (Bounded5_mul hf hg) = evalQ5 f hf * evalQ5 g hg := by
  classical
  apply eq_iff; intro m n
  obtain ⟨Bf, hBf⟩ := hf.exists_min_bound 0
  obtain ⟨Bg, hBg⟩ := hg.exists_min_bound 0
  let Sf := (hf 0 (n - Bg)).toFinset
  let Sg := (hg 0 (n - Bf)).toFinset
  let Qpairs := (Sf ×ˢ Sg).image fun pq => (pq.1.1, 5 * pq.1.2.1 + pq.1.2.2)
  have hQcover : ∀ p : ℤ × ℤ, (evalQ5 f hf).coeff p.1 p.2 * (evalQ5 g hg).coeff (m - p.1) (n - p.2) ≠ 0 → p ∈ Qpairs := by
    intro ⟨a, n1⟩ hne
    have hfne : (evalQ5 f hf).coeff a n1 ≠ 0 := left_ne_zero_of_mul hne
    have hgne : (evalQ5 g hg).coeff (m - a) (n - n1) ≠ 0 := right_ne_zero_of_mul hne
    have hex1 : ∃ p1 ∈ (hf 0 n1).toFinset.filter (fun p => p.1 = a ∧ 5 * p.2.1 + p.2.2 = n1),
        (f.coeff p1.1 p1.2.1).coeff p1.2.2 ≠ 0 := by
      by_contra h; push Not at h; exact hfne (Finset.sum_eq_zero h)
    have hex2 : ∃ p2 ∈ (hg 0 (n - n1)).toFinset.filter (fun p => p.1 = m - a ∧ 5 * p.2.1 + p.2.2 = n - n1),
        (g.coeff p2.1 p2.2.1).coeff p2.2.2 ≠ 0 := by
      by_contra h; push Not at h; exact hgne (Finset.sum_eq_zero h)
    rcases hex1 with ⟨⟨a1, k1, j1⟩, h1, h1ne⟩
    rcases hex2 with ⟨⟨a2, k2, j2⟩, h2, h2ne⟩
    simp only [Finset.mem_filter] at h1 h2
    rcases h1.2 with ⟨rfl, rfl⟩; rcases h2.2 with ⟨_, h2eq⟩
    have h1b := hBf a1 k1 j1 h1ne; have h2b := hBg a2 k2 j2 h2ne
    simp only [zero_mul, add_zero] at h1b h2b
    refine Finset.mem_image.2 ⟨((a1, k1, j1), (a2, k2, j2)), Finset.mem_product.2 ⟨?_, ?_⟩, rfl⟩
    · exact (Set.Finite.mem_toFinset _).2 ⟨by linarith, h1ne⟩
    · exact (Set.Finite.mem_toFinset _).2 ⟨by linarith, h2ne⟩
  change (evalQ5 (f * g) (Bounded5_mul hf hg)).coeff m n = (mul (evalQ5 f hf) (evalQ5 g hg)).coeff m n
  rw [mul_coeff_eq_sum (evalQ5 f hf) (evalQ5 g hg) m n Qpairs (fun p h1 h2 => hQcover p (mul_ne_zero h1 h2))]
  have hRHS : ∑ p ∈ Qpairs, (evalQ5 f hf).coeff p.1 p.2 * (evalQ5 g hg).coeff (m - p.1) (n - p.2) =
      ∑ pq ∈ Sf ×ˢ Sg,
        if pq.1.1 + pq.2.1 = m ∧ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
        then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2
        else 0 := by
    have hstep : ∀ p ∈ Qpairs,
        (evalQ5 f hf).coeff p.1 p.2 * (evalQ5 g hg).coeff (m - p.1) (n - p.2) =
        ∑ pq ∈ (Sf ×ˢ Sg).filter (fun pq => pq.1.1 = p.1 ∧ 5 * pq.1.2.1 + pq.1.2.2 = p.2),
          if pq.1.1 + pq.2.1 = m ∧ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
          then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2
          else 0 := by
      intro ⟨a, n1⟩ hp
      have hn1_le : n1 ≤ n - Bg := by
        rcases Finset.mem_image.1 hp with ⟨⟨p1, p2⟩, hp12, heq⟩
        simp only [Finset.mem_product, Sf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp12
        simp only [Prod.mk.injEq] at heq
        linarith [hp12.1.1]
      have hn2_le : n - n1 ≤ n - Bf := by
        rcases Finset.mem_image.1 hp with ⟨⟨p1, p2⟩, hp12, heq⟩
        simp only [Finset.mem_product, Sf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp12
        simp only [Prod.mk.injEq] at heq
        have := hBf p1.1 p1.2.1 p1.2.2 hp12.1.2
        simp only [zero_mul, add_zero] at this
        linarith
      rw [evalQ5_coeff_eq_sum hf a n1 (Sf.image fun q => (q.2.1, q.2.2)) (fun k j hkj hne =>
        Finset.mem_image.2 ⟨(a, k, j), (Set.Finite.mem_toFinset _).2 ⟨by linarith, hne⟩, rfl⟩)]
      rw [evalQ5_coeff_eq_sum hg (m - a) (n - n1) (Sg.image fun q => (q.2.1, q.2.2)) (fun k j hkj hne =>
        Finset.mem_image.2 ⟨(m - a, k, j), (Set.Finite.mem_toFinset _).2 ⟨by linarith, hne⟩, rfl⟩)]
      have hf_eq : (∑ kj ∈ Sf.image fun q => (q.2.1, q.2.2), if 5 * kj.1 + kj.2 = n1 then (f.coeff a kj.1).coeff kj.2 else 0) =
          ∑ p1 ∈ Sf.filter (fun q => q.1 = a ∧ 5 * q.2.1 + q.2.2 = n1), (f.coeff p1.1 p1.2.1).coeff p1.2.2 := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij_ne_zero (fun p1 _ _ => (p1.2.1, p1.2.2)) ?_ ?_ ?_ ?_).symm
        · intro p1 hp1 hne; simp only [Finset.mem_filter] at hp1 ⊢
          exact ⟨Finset.mem_image.2 ⟨p1, hp1.1, rfl⟩, hp1.2.2⟩
        · intro p1 hp1 _ p2 hp2 _ heq; simp only [Finset.mem_filter] at hp1 hp2
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (Prod.ext heq.1 heq.2)
        · intro kj hkj hne; simp only [Finset.mem_filter] at hkj
          refine ⟨(a, kj.1, kj.2), ?_, hne, rfl⟩
          simp only [Finset.mem_filter, Sf, Set.Finite.mem_toFinset]
          exact ⟨⟨by change 5 * kj.1 + kj.2 + 0 * a ≤ n - Bg; linarith [hkj.2], hne⟩, trivial, hkj.2⟩
        · intro p1 hp1 _; simp only [Finset.mem_filter] at hp1; rw [hp1.2.1]
      have hg_eq : (∑ kj ∈ Sg.image fun q => (q.2.1, q.2.2), if 5 * kj.1 + kj.2 = n - n1 then (g.coeff (m - a) kj.1).coeff kj.2 else 0) =
          ∑ p2 ∈ Sg.filter (fun q => q.1 = m - a ∧ 5 * q.2.1 + q.2.2 = n - n1), (g.coeff p2.1 p2.2.1).coeff p2.2.2 := by
        rw [← Finset.sum_filter]
        refine (Finset.sum_bij_ne_zero (fun p2 _ _ => (p2.2.1, p2.2.2)) ?_ ?_ ?_ ?_).symm
        · intro p2 hp2 hne; simp only [Finset.mem_filter] at hp2 ⊢
          exact ⟨Finset.mem_image.2 ⟨p2, hp2.1, rfl⟩, hp2.2.2⟩
        · intro p1 hp1 _ p2 hp2 _ heq; simp only [Finset.mem_filter] at hp1 hp2
          simp only [Prod.mk.injEq] at heq
          exact Prod.ext (hp1.2.1.trans hp2.2.1.symm) (Prod.ext heq.1 heq.2)
        · intro kj hkj hne; simp only [Finset.mem_filter] at hkj
          refine ⟨(m - a, kj.1, kj.2), ?_, hne, rfl⟩
          simp only [Finset.mem_filter, Sg, Set.Finite.mem_toFinset]
          exact ⟨⟨by change 5 * kj.1 + kj.2 + 0 * (m - a) ≤ n - Bf; linarith [hkj.2], hne⟩, trivial, hkj.2⟩
        · intro p2 hp2 _; simp only [Finset.mem_filter] at hp2; rw [hp2.2.1]
      rw [hf_eq, hg_eq, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ⟨p1, p2⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp1, ha1, hn1'⟩, ⟨hp2, ha2, hn2'⟩⟩
        exact ⟨⟨⟨hp1, hp2⟩, ha1, hn1'⟩, by omega, by linarith⟩
      · rintro ⟨⟨⟨hp1, hp2⟩, ha1, hn1'⟩, hma, hmn⟩
        exact ⟨⟨hp1, ha1, hn1'⟩, ⟨hp2, by omega, by linarith⟩⟩
    rw [Finset.sum_congr rfl hstep]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Sf ×ˢ Sg) (t := Qpairs)
      (g := fun pq => (pq.1.1, 5 * pq.1.2.1 + pq.1.2.2))
      (fun pq hpq => Finset.mem_image.2 ⟨pq, hpq, rfl⟩)
      (f := fun pq => if pq.1.1 + pq.2.1 = m ∧ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
        then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2 else 0)
    simpa only [Prod.ext_iff] using hfib
  rw [hRHS]
  let Skj := (Sf ×ˢ Sg).image fun pq => (pq.1.2.1 + pq.2.2.1, pq.1.2.2 + pq.2.2.2)
  rw [evalQ5_coeff_eq_sum (Bounded5_mul hf hg) m n Skj (fun k j hkj hne => by
    have hsupp := mul_support_finite f g m k
    change ((mul f g).coeff m k).coeff j ≠ 0 at hne
    rw [mul_coeff_eq_sum f g m k hsupp.toFinset (fun p h1 h2 => (Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩)] at hne
    have hex : ∃ p ∈ hsupp.toFinset, ((f.coeff p.1 p.2) * (g.coeff (m - p.1) (k - p.2))).coeff j ≠ 0 := by
      by_contra hall; push Not at hall; apply hne
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero hall
    rcases hex with ⟨⟨a, b⟩, _, hmulne⟩
    rw [AddMonoidAlgebra.coeff_mul] at hmulne
    have hex2 : ∃ j1 ∈ (f.coeff a b).coeff.support, ∃ j2 ∈ (g.coeff (m - a) (k - b)).coeff.support, j1 + j2 = j := by
      by_contra hall; push Not at hall; apply hmulne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun j1 hj1 => ?_
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun j2 hj2 => ?_
      rw [if_neg (hall j1 hj1 j2 hj2)]
    rcases hex2 with ⟨j1, hj1, j2, hj2, hjj⟩
    have hf1 := Finsupp.mem_support_iff.1 hj1
    have hg2 := Finsupp.mem_support_iff.1 hj2
    have h1b := hBf a b j1 hf1; have h2b := hBg (m - a) (k - b) j2 hg2
    simp only [zero_mul, add_zero] at h1b h2b
    refine Finset.mem_image.2 ⟨((a, b, j1), (m - a, k - b, j2)), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · exact (Set.Finite.mem_toFinset _).2 ⟨by linarith, hf1⟩
    · exact (Set.Finite.mem_toFinset _).2 ⟨by linarith, hg2⟩
    · ext <;> dsimp <;> omega)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Sf ×ˢ Sg) (t := Skj)
    (g := fun pq => (pq.1.2.1 + pq.2.2.1, pq.1.2.2 + pq.2.2.2))
    (fun pq hpq => Finset.mem_image.2 ⟨pq, hpq, rfl⟩)]
  refine Finset.sum_congr rfl fun ⟨k, j⟩ _ => ?_
  by_cases hkj : 5 * k + j = n
  · rw [if_pos hkj]
    let Pab := (mul_support_finite f g m k).toFinset ∪ (Sf.image fun q => (q.1, q.2.1))
    change ((mul f g).coeff m k).coeff j = _
    rw [mul_coeff_eq_sum f g m k Pab (fun p h1 h2 => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩))]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ Pab,
        ((f.coeff p.1 p.2) * (g.coeff (m - p.1) (k - p.2))).coeff j =
        ∑ pq ∈ ((Sf ×ˢ Sg).filter (fun pq => pq.1.2.1 + pq.2.2.1 = k ∧ pq.1.2.2 + pq.2.2.2 = j)).filter
          (fun pq => pq.1.1 = p.1 ∧ pq.1.2.1 = p.2),
          if pq.1.1 + pq.2.1 = m ∧ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
          then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2
          else 0 := by
      intro ⟨a, b⟩ _
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      have hLHS : ∑ j1 ∈ (f.coeff a b).coeff.support,
          ((g.coeff (m - a) (k - b)).coeff.sum fun j2 c2 =>
            if j1 + j2 = j then (f.coeff a b).coeff j1 * c2 else 0) =
          ∑ j1 ∈ (f.coeff a b).coeff.support,
            (f.coeff a b).coeff j1 * (g.coeff (m - a) (k - b)).coeff (j - j1) := by
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finsupp.sum]
        by_cases hmem : j - j1 ∈ (g.coeff (m - a) (k - b)).coeff.support
        · rw [Finset.sum_eq_single (j - j1)]
          · rw [if_pos (by omega)]
          · intro j2 _ hne; rw [if_neg (by omega)]
          · intro habs; exact absurd hmem habs
        · have hg0 : (g.coeff (m - a) (k - b)).coeff (j - j1) = 0 :=
            Finsupp.notMem_support_iff.1 hmem
          rw [hg0, mul_zero]
          refine Finset.sum_eq_zero fun j2 hj2 => ?_
          rw [if_neg]
          intro heq; apply hmem; have : j2 = j - j1 := by omega
          exact this ▸ hj2
      rw [hLHS]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij_ne_zero (fun j1 _ _ => ((a, b, j1), (m - a, k - b, j - j1))) ?_ ?_ ?_ ?_
      · intro j1 hj1 hne
        have hf1 : (f.coeff a b).coeff j1 ≠ 0 := left_ne_zero_of_mul hne
        have hg2 : (g.coeff (m - a) (k - b)).coeff (j - j1) ≠ 0 := right_ne_zero_of_mul hne
        have h1b := hBf a b j1 hf1; have h2b := hBg (m - a) (k - b) (j - j1) hg2
        simp only [zero_mul, add_zero] at h1b h2b
        simp only [Finset.mem_filter, Finset.mem_product, Sf, Sg, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        refine ⟨⟨⟨⟨⟨by linarith, hf1⟩, ⟨by linarith, hg2⟩⟩, by omega, by omega⟩, trivial, trivial⟩, by omega, by omega⟩
      · intro j1 _ _ j2 _ _ heq
        simp only [Prod.mk.injEq] at heq; exact heq.1.2.2
      · intro ⟨⟨a1, k1, j1⟩, ⟨a2, k2, j2⟩⟩ hmem hne
        simp only [Finset.mem_filter, Finset.mem_product] at hmem
        rcases hmem with ⟨⟨⟨_, hk12, hj12⟩, ha1, hk1⟩, ham, _⟩
        subst ha1; subst hk1
        have ha2 : a2 = m - a1 := by omega
        have hk2 : k2 = k - k1 := by omega
        have hj2 : j2 = j - j1 := by omega
        subst ha2; subst hk2; subst hj2
        refine ⟨j1, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hne), hne, rfl⟩
      · intro _ _ _; rfl
    rw [Finset.sum_congr rfl hterm]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Sf ×ˢ Sg).filter (fun pq => pq.1.2.1 + pq.2.2.1 = k ∧ pq.1.2.2 + pq.2.2.2 = j))
      (t := Pab) (g := fun pq => (pq.1.1, pq.1.2.1))
      (fun pq hpq => by
        simp only [Finset.mem_filter, Finset.mem_product] at hpq
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨pq.1, hpq.1.1, rfl⟩))
      (f := fun pq => if pq.1.1 + pq.2.1 = m ∧ 5 * (pq.1.2.1 + pq.2.2.1) + (pq.1.2.2 + pq.2.2.2) = n
        then (f.coeff pq.1.1 pq.1.2.1).coeff pq.1.2.2 * (g.coeff pq.2.1 pq.2.2.1).coeff pq.2.2.2 else 0)
    simpa only [Prod.ext_iff] using hfib
  · rw [if_neg hkj]
    refine (Finset.sum_eq_zero fun pq hpq => ?_).symm
    simp only [Finset.mem_filter, Prod.mk.injEq] at hpq
    rw [if_neg]; rintro ⟨_, heq⟩
    rw [hpq.2.1, hpq.2.2] at heq; exact hkj heq
private lemma intCast_LP_eq_single (c : ℤ) :
    Int.castRingHom (LaurentPolynomial ℤ) c = AddMonoidAlgebra.single (0 : ℤ) c := by
  change (c : LaurentPolynomial ℤ) = AddMonoidAlgebra.single (0 : ℤ) c
  rw [show (AddMonoidAlgebra.single (0 : ℤ) c : LaurentPolynomial ℤ) =
      c • (1 : LaurentPolynomial ℤ) by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one],
    zsmul_eq_mul, mul_one]
lemma laurentT_zpow_val (a : ℤ) :
    (((laurentT ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
      AddMonoidAlgebra.single a (1 : ℤ) := by
  have : (laurentT : (LaurentPolynomial ℤ)ˣ) ^ a =
      ⟨AddMonoidAlgebra.single a 1, AddMonoidAlgebra.single (-a) 1,
        by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel]; rfl,
        by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel]; rfl⟩ := by
    induction a with
    | zero => apply Units.ext; rfl
    | succ k ih =>
      apply Units.ext
      rw [zpow_add_one, Units.val_mul, congrArg Units.val ih]
      change AddMonoidAlgebra.single (k : ℤ) (1 : ℤ) * AddMonoidAlgebra.single 1 1 =
        AddMonoidAlgebra.single ((k : ℤ) + 1) 1
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
    | pred k ih =>
      apply Units.ext
      rw [zpow_sub_one, Units.val_mul, congrArg Units.val ih]
      change AddMonoidAlgebra.single (-(k : ℤ)) (1 : ℤ) * AddMonoidAlgebra.single (-1) 1 =
        AddMonoidAlgebra.single (-(k : ℤ) - 1) 1
      rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl
  exact congrArg Units.val this
private lemma Tpow_mul_intCast_coeff (a c j : ℤ) :
    ((((laurentT ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) *
      Int.castRingHom (LaurentPolynomial ℤ) c)).coeff j =
      if j = a then c else 0 := by
  rw [laurentT_zpow_val, intCast_LP_eq_single,
    AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  change (Finsupp.single a c) j = _
  rw [Finsupp.single_apply]
  by_cases h : a = j
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
lemma scaleZ_one {K : Type*} [CommRing K] (f : ThetaSeries K) :
    scaleZ (1 : Kˣ) f = f := by
  apply eq_iff; intro m n; simp [scaleZ_coeff]
lemma Bounded5_scaleZ_Tpow (a : ℤ) (f : ThetaSeries ℤ) :
    Bounded5 (scaleZ (laurentT ^ a) (mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f)) := fun r N => by
  classical
  let q_lo : ℤ := (r + a) / 5 - 1
  let q_hi : ℤ := (r + a) / 5 + 1
  let M : ℤ := N / 5 + 1
  let S1 := (f.finite_below q_lo M).toFinset.image fun p => (p.1, p.2, a * p.1)
  let S2 := (f.finite_below q_hi M).toFinset.image fun p => (p.1, p.2, a * p.1)
  refine (S1 ∪ S2).finite_toSet.subset ?_
  rintro ⟨m, k, j⟩ ⟨hle, hne⟩
  dsimp only at hle hne
  rw [scaleZ_coeff, mapTheta_coeff, ← zpow_mul, Tpow_mul_intCast_coeff] at hne
  have hja : j = a * m := by by_contra h; exact hne (if_neg h)
  rw [if_pos hja] at hne
  have hlo : 5 * q_lo ≤ r + a := by omega
  have hhi : r + a ≤ 5 * q_hi := by omega
  have hM : N < 5 * M := by omega
  simp only [Finset.mem_coe, Finset.mem_union, S1, S2, Finset.mem_image, Set.Finite.mem_toFinset]
  by_cases hm : 0 ≤ m
  · left; refine ⟨(m, k), ⟨?_, hne⟩, by simp [hja]⟩
    change k + q_lo * m ≤ M
    have : 5 * (k + q_lo * m) < 5 * M := by nlinarith
    omega
  · right; refine ⟨(m, k), ⟨?_, hne⟩, by simp [hja]⟩
    change k + q_hi * m ≤ M
    have : 5 * (k + q_hi * m) < 5 * M := by nlinarith
    omega
lemma evalQ5_scaleZ_Tpow (a : ℤ) (f : ThetaSeries ℤ) :
    evalQ5 (scaleZ (laurentT ^ a) (mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f))
      (Bounded5_scaleZ_Tpow a f) = shiftZ a (substQ5Hom f) := by
  classical
  apply eq_iff; intro m n
  rw [evalQ5_coeff_eq_sum _ m n {((n - a * m) / 5, a * m)} (fun k j hkj hne => by
    rw [scaleZ_coeff, mapTheta_coeff, ← zpow_mul, Tpow_mul_intCast_coeff] at hne
    have hja : j = a * m := by by_contra h; exact hne (if_neg h)
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨by omega, hja⟩)]
  rw [Finset.sum_singleton, scaleZ_coeff, mapTheta_coeff, ← zpow_mul, Tpow_mul_intCast_coeff,
    if_pos rfl, shiftZ_coeff]
  change (if 5 * ((n - a * m) / 5) + a * m = n then f.coeff m ((n - a * m) / 5) else 0) =
    if (5 : ℤ) ∣ n - a * m then f.coeff m ((n - a * m) / 5) else 0
  have hiff : 5 * ((n - a * m) / 5) + a * m = n ↔ (5 : ℤ) ∣ n - a * m := by
    constructor
    · intro h; exact ⟨(n - a * m) / 5, by linarith⟩
    · rintro ⟨d, hd⟩; rw [hd, Int.mul_ediv_cancel_left _ (by norm_num)]; linarith
  by_cases hd : (5 : ℤ) ∣ n - a * m
  · rw [if_pos (hiff.2 hd), if_pos hd]
  · rw [if_neg (fun h => hd (hiff.1 h)), if_neg hd]
lemma Bounded5_embedPS_const (p : PowerSeries ℤ) :
    Bounded5 (embedPS (PowerSeries.map (Int.castRingHom (LaurentPolynomial ℤ)) p)) := by
  have hEq : embedPS (PowerSeries.map (Int.castRingHom (LaurentPolynomial ℤ)) p) =
      scaleZ (laurentT ^ (0 : ℤ)) (mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) (embedPS p)) := by
    rw [zpow_zero, scaleZ_one, mapTheta_embedPS]
  rw [hEq]; exact Bounded5_scaleZ_Tpow 0 (embedPS p)
lemma evalQ5_embedPS_const (p : PowerSeries ℤ) :
    evalQ5 (embedPS (PowerSeries.map (Int.castRingHom (LaurentPolynomial ℤ)) p))
      (Bounded5_embedPS_const p) = embedPS (psPow 5 p) := by
  have hEq : embedPS (PowerSeries.map (Int.castRingHom (LaurentPolynomial ℤ)) p) =
      scaleZ (laurentT ^ (0 : ℤ)) (mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) (embedPS p)) := by
    rw [zpow_zero, scaleZ_one, mapTheta_embedPS]
  rw [evalQ5_congr hEq _ (Bounded5_scaleZ_Tpow 0 (embedPS p)), evalQ5_scaleZ_Tpow, shiftZ_zero]
  exact substQTheta_embedPS 5 (by omega) p
lemma Bounded5_embedPS_evalZPS (d : ℤ) (f : ThetaSeries ℤ)
    (_hf0 : ∀ m k, f.coeff m k ≠ 0 → 0 ≤ k) :
    Bounded5 (embedPS (evalZPS (laurentT ^ d) 0 (mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f))) := fun r N => by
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
  have hmk : m = 0 ∧ 0 ≤ k := by by_contra h; exact hne (by rw [if_neg h]; rfl)
  rcases hmk with ⟨rfl, hk0⟩
  rw [if_pos ⟨rfl, hk0⟩, evalZPS_coeff, Int.toNat_of_nonneg hk0] at hne
  let Sm := ((mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f).finite_below 0 k).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum (laurentT ^ d) 0 _ k Sm (fun x hx =>
    Finset.mem_image.2 ⟨(x, k), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hx⟩, rfl⟩)] at hne
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
  have hex : ∃ x ∈ Sm, ((mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f).coeff x (k - 0 * x) *
      ((((laurentT ^ d) ^ x : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))).coeff j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
  rcases hex with ⟨x, _, hxne⟩
  rw [zero_mul, sub_zero, mapTheta_coeff, mul_comm, ← zpow_mul, Tpow_mul_intCast_coeff] at hxne
  have hjd : j = d * x := by by_contra h; exact hxne (if_neg h)
  rw [if_pos hjd] at hxne
  have hlo : 5 * q_lo ≤ d := by omega
  have hhi : d ≤ 5 * q_hi := by omega
  have hM : N < 5 * M := by omega
  simp only [Finset.mem_coe, Finset.mem_union, S1, S2, Finset.mem_image, Set.Finite.mem_toFinset]
  by_cases hx : 0 ≤ x
  · left; refine ⟨(x, k), ⟨?_, hxne⟩, by simp [hjd]⟩
    change k + q_lo * x ≤ M
    have : 5 * (k + q_lo * x) < 5 * M := by nlinarith
    omega
  · right; refine ⟨(x, k), ⟨?_, hxne⟩, by simp [hjd]⟩
    change k + q_hi * x ≤ M
    have : 5 * (k + q_hi * x) < 5 * M := by nlinarith
    omega
lemma evalQ5_embedPS_evalZPS_coeff (d : ℤ) (f : ThetaSeries ℤ)
    (hf0 : ∀ m k, f.coeff m k ≠ 0 → 0 ≤ k) (m n : ℤ) :
    (evalQ5 (embedPS (evalZPS (laurentT ^ d) 0 (mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f)))
      (Bounded5_embedPS_evalZPS d f hf0)).coeff m n =
      if m = 0 then evalZCoeff (1 : ℤˣ) d (substQ5Hom f) n else 0 := by
  classical
  by_cases hm : m = 0
  · subst hm; rw [if_pos rfl]
    let Sf := ((substQ5Hom f).finite_below d n).toFinset
    let Sm := Sf.image Prod.fst
    rw [evalZCoeff_eq_sum (1 : ℤˣ) d (substQ5Hom f) n Sm (fun x hx =>
      Finset.mem_image.2 ⟨(x, n - d * x), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hx⟩, rfl⟩)]
    let Skj := Sm.image fun x => ((n - d * x) / 5, d * x)
    rw [evalQ5_coeff_eq_sum _ 0 n Skj (fun k j hkj hne => by
      rw [embedPS_coeff] at hne
      have hk0 : 0 ≤ k := by by_contra h; exact hne (by rw [if_neg (by tauto)]; rfl)
      rw [if_pos ⟨rfl, hk0⟩, evalZPS_coeff, Int.toNat_of_nonneg hk0] at hne
      let Sm0 := ((mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f).finite_below 0 k).toFinset.image Prod.fst
      rw [evalZCoeff_eq_sum (laurentT ^ d) 0 _ k Sm0 (fun x hx =>
        Finset.mem_image.2 ⟨(x, k), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hx⟩, rfl⟩),
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
      have hex : ∃ x ∈ Sm0, ((mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f).coeff x (k - 0 * x) *
          ((((laurentT ^ d) ^ x : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))).coeff j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
      rcases hex with ⟨x, _, hxne⟩
      rw [zero_mul, sub_zero, mapTheta_coeff, mul_comm, ← zpow_mul, Tpow_mul_intCast_coeff] at hxne
      have hjd : j = d * x := by by_contra h; exact hxne (if_neg h)
      rw [if_pos hjd] at hxne
      refine Finset.mem_image.2 ⟨x, Finset.mem_image.2 ⟨(x, 5 * k), (Set.Finite.mem_toFinset _).2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · dsimp; linarith
      · change (if (5 : ℤ) ∣ 5 * k then f.coeff x ((5 * k) / 5) else 0) ≠ 0
        rw [if_pos (dvd_mul_right 5 k), Int.mul_ediv_cancel_left _ (by norm_num)]; exact hxne
      · ext <;> dsimp <;> omega)]
    have hLHS : ∑ kj ∈ Skj, (if 5 * kj.1 + kj.2 = n then
          (embedPS (evalZPS (laurentT ^ d) 0 (mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f))).coeff 0 kj.1 |>.coeff kj.2
        else 0) =
        ∑ kj ∈ Skj, ∑ x ∈ Sm,
          if 5 * kj.1 + kj.2 = n ∧ kj.2 = d * x ∧ 0 ≤ kj.1 then f.coeff x kj.1 else 0 := by
      refine Finset.sum_congr rfl fun ⟨k, j⟩ _ => ?_
      by_cases hkj : 5 * k + j = n
      · rw [if_pos hkj, embedPS_coeff]
        by_cases hk0 : 0 ≤ k
        · rw [if_pos ⟨rfl, hk0⟩, evalZPS_coeff, Int.toNat_of_nonneg hk0]
          let Sm' := Sm ∪ (((mapTheta (Int.castRingHom (LaurentPolynomial ℤ)) f).finite_below 0 k).toFinset.image Prod.fst)
          rw [evalZCoeff_eq_sum (laurentT ^ d) 0 _ k Sm' (fun x hx =>
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, k), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hx⟩, rfl⟩)),
            AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := Sm))]
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [zero_mul, sub_zero, mapTheta_coeff, mul_comm, ← zpow_mul, Tpow_mul_intCast_coeff]
            by_cases hjd : j = d * x
            · rw [if_pos hjd, if_pos ⟨hkj, hjd, hk0⟩]
            · rw [if_neg hjd, if_neg (by tauto)]
          · intro x _ hxnot
            rw [zero_mul, sub_zero, mapTheta_coeff, mul_comm, ← zpow_mul, Tpow_mul_intCast_coeff]
            by_cases hjd : j = d * x
            · rw [if_pos hjd]; by_contra hfne; apply hxnot
              refine Finset.mem_image.2 ⟨(x, 5 * k), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; linarith, ?_⟩, rfl⟩
              change (if (5 : ℤ) ∣ 5 * k then f.coeff x ((5 * k) / 5) else 0) ≠ 0
              rw [if_pos (dvd_mul_right 5 k), Int.mul_ediv_cancel_left _ (by norm_num)]; exact hfne
            · rw [if_neg hjd]
        · rw [if_neg (by tauto)]
          exact (Finset.sum_eq_zero fun x _ => by rw [if_neg (by tauto)]).symm
      · rw [if_neg hkj]
        exact (Finset.sum_eq_zero fun x _ => by rw [if_neg (by tauto)]).symm
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [one_zpow, Units.val_one, mul_one]
    change (∑ kj ∈ Skj, if 5 * kj.1 + kj.2 = n ∧ kj.2 = d * x ∧ 0 ≤ kj.1 then f.coeff x kj.1 else 0) =
      if (5 : ℤ) ∣ n - d * x then f.coeff x ((n - d * x) / 5) else 0
    by_cases hd5 : (5 : ℤ) ∣ n - d * x
    · rw [if_pos hd5]
      rw [Finset.sum_eq_single ((n - d * x) / 5, d * x)]
      · have h5 : 5 * ((n - d * x) / 5) + d * x = n := by
          rcases hd5 with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]; linarith
        by_cases hq0 : 0 ≤ (n - d * x) / 5
        · rw [if_pos ⟨h5, rfl, hq0⟩]
        · rw [if_neg (by tauto)]; symm; by_contra hne; exact hq0 (hf0 _ _ hne)
      · intro ⟨k, j⟩ _ hne; rw [if_neg]; rintro ⟨h1, rfl, _⟩; apply hne
        exact Prod.ext (by omega) rfl
      · intro hnot; exact absurd (Finset.mem_image.2 ⟨x, hx, rfl⟩) hnot
    · rw [if_neg hd5]
      refine Finset.sum_eq_zero fun kj _ => ?_
      rw [if_neg]; rintro ⟨h1, h2, _⟩; exact hd5 ⟨kj.1, by linarith⟩
  · rw [if_neg hm]
    rw [evalQ5_coeff_eq_sum _ m n ∅ (fun k j _ hne => by
      rw [embedPS_coeff, if_neg (by tauto)] at hne; exact absurd rfl hne)]
    simp
end EvalQ5
section Mod5Products
private lemma minSlope_nonneg_of_forall {K : Type*} [Zero K] (f : ThetaSeries K) (r : ℤ)
    (h : ∀ m n, f.coeff m n ≠ 0 → 0 ≤ n + r * m) : 0 ≤ f.minSlope r := by
  classical
  unfold ThetaSeries.minSlope
  split_ifs with hs
  · exact (Finset.le_inf'_iff hs _).2 fun p hp => h p.1 p.2 ((Set.Finite.mem_toFinset _).1 hp).2
  · exact le_rfl
private lemma evalZCoeff_embedPS_gen {K : Type*} [CommRing K] (a : Kˣ) (s : ℤ)
    (p : PowerSeries K) (n : ℕ) :
    evalZCoeff a s (embedPS p) (n : ℤ) = PowerSeries.coeff n p := by
  rw [evalZCoeff_eq_sum a s (embedPS p) (n : ℤ) {0} (fun m hm => by
    rw [embedPS_coeff] at hm
    by_cases h0 : m = 0
    · simp [h0]
    · exact absurd (if_neg (by tauto)) hm)]
  rw [Finset.sum_singleton, mul_zero, sub_zero, zpow_zero, Units.val_one, mul_one,
    embedPS_coeff, if_pos ⟨rfl, Int.natCast_nonneg n⟩, Int.toNat_natCast]
private lemma embedPS_one_eq {K : Type*} [CommRing K] :
    embedPS (1 : PowerSeries K) = (1 : ThetaSeries K) := by
  apply eq_iff; intro m n
  rw [embedPS_coeff]
  change (if m = 0 ∧ 0 ≤ n then PowerSeries.coeff n.toNat (1 : PowerSeries K) else 0) =
    if m = 0 ∧ n = 0 then (1 : K) else 0
  by_cases hm : m = 0
  · subst hm
    by_cases hn : n = 0
    · subst hn; simp
    · have hnot : ¬((0 : ℤ) = 0 ∧ n = 0) := by tauto
      rw [if_neg hnot]
      split_ifs with h0
      · rw [PowerSeries.coeff_one, if_neg (by omega)]
      · rfl
  · rw [if_neg (by tauto), if_neg (by tauto)]
private lemma two_mul_tri_div (m : ℤ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  rcases Int.even_or_odd m with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [show (u + u) * (u + u - 1) = 2 * (u * (2 * u - 1)) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
  · rw [show (2 * u + 1) * (2 * u + 1 - 1) = 2 * ((2 * u + 1) * u) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
private lemma two_mul_tri_add_div (m : ℤ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  have h := two_mul_tri_div (m + 1)
  rw [show (m + 1) * (m + 1 - 1) = m * (m + 1) by ring] at h; exact h
private lemma two_mul_pent_div (k : ℤ) : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
  rcases Int.even_or_odd k with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [show (u + u) * (3 * (u + u) + 1) = 2 * (u * (6 * u + 1)) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
  · rw [show (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
private lemma two_mul_pent_neg_div (k : ℤ) : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := by
  have := two_mul_pent_div (-k)
  rw [show -k * (3 * -k + 1) = k * (3 * k - 1) by ring] at this; exact this
private lemma tri_nonneg (u : ℤ) : 0 ≤ u * (u - 1) := by
  rcases le_or_gt 0 u with hu | hu
  · by_cases h0 : u = 0
    · rw [h0]; norm_num
    · have : 1 ≤ u := by omega
      nlinarith
  · nlinarith
private lemma neg_one_zpow_int (k : ℤ) : (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) = if Even k then 1 else -1 := by
  by_cases hk : Even k
  · rw [if_pos hk]
    rcases hk with ⟨u, rfl⟩
    rw [show u + u = 2 * u by ring, zpow_mul]; simp
  · rw [if_neg hk]
    rcases Int.even_or_odd k with h' | ⟨u, rfl⟩
    · exact absurd h' hk
    · rw [zpow_add_one, zpow_mul]; simp
private lemma pent_emod5 (k : ℤ) :
    (k * (3 * k + 1)) % 5 =
      if k % 5 = 0 ∨ k % 5 = 3 then 0 else if k % 5 = 4 then 2 else 4 := by
  have hm : k = 5 * (k / 5) + k % 5 := (Int.mul_ediv_add_emod k 5).symm
  have hlt : 0 ≤ k % 5 ∧ k % 5 < 5 := ⟨Int.emod_nonneg k (by norm_num), Int.emod_lt_of_pos k (by norm_num)⟩
  have hcong : (k * (3 * k + 1)) % 5 = ((k % 5) * (3 * (k % 5) + 1)) % 5 := by
    have hpoly : k * (3 * k + 1) =
        (k % 5) * (3 * (k % 5) + 1) + 5 * ((k / 5) * (15 * (k / 5) + 6 * (k % 5) + 1)) := by
      conv_lhs => rw [hm]
      ring
    rw [hpoly, Int.add_mul_emod_self_left]
  rw [hcong]
  have hcases : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h <;> simp [h]
noncomputable def E5Z : PowerSeries ℤ := psPow 5 (eulerProd (K := ℤ))
noncomputable def P1Z : PowerSeries ℤ := evalZPS (1 : ℤˣ) 1 (substQ5Hom (JProd (1 : ℤˣ)))
noncomputable def P2Z : PowerSeries ℤ := evalZPS (1 : ℤˣ) 2 (substQ5Hom (JProd (1 : ℤˣ)))
lemma E5Z_constantCoeff : PowerSeries.constantCoeff E5Z = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, E5Z, psPow_coeff, if_pos (dvd_zero 5),
    Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff, eulerProd_constantCoeff]
lemma E5Z_isUnit : IsUnit E5Z :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by rw [E5Z_constantCoeff]; exact isUnit_one)
lemma substQ5_jTheta_minSlope_nonneg {K : Type*} [CommRing K] (s : ℤ) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    0 ≤ (substQ5Hom (jTheta (K := K))).minSlope s := by
  refine minSlope_nonneg_of_forall _ _ fun m n hne => ?_
  change (if (5 : ℤ) ∣ n then (jTheta (K := K)).coeff m (n / 5) else 0) ≠ 0 at hne
  have hd : (5 : ℤ) ∣ n := by by_contra h; exact hne (if_neg h)
  rw [if_pos hd] at hne
  rcases hd with ⟨k, rfl⟩
  rw [Int.mul_ediv_cancel_left _ (by norm_num)] at hne
  have hk : k = m * (m - 1) / 2 := by
    by_contra h; exact hne (by simp [jTheta, h])
  subst hk
  have h2 := two_mul_tri_div m
  have hquad : 0 ≤ 5 * m * m + (2 * s - 5) * m := by
    rcases le_or_gt 0 m with hm | hm
    · by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have : 1 ≤ m := by omega
        nlinarith
    · nlinarith
  linarith
lemma substQ5_JProd_minSlope_nonneg {K : Type*} [CommRing K] (c : Kˣ) (s : ℤ) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    0 ≤ (substQ5Hom (JProd c)).minSlope s := by
  refine minSlope_nonneg_of_forall _ _ fun m n hne => ?_
  change (if (5 : ℤ) ∣ n then (JProd c).coeff m (n / 5) else 0) ≠ 0 at hne
  have hd : (5 : ℤ) ∣ n := by by_contra h; exact hne (if_neg h)
  rw [if_pos hd] at hne
  rcases hd with ⟨k, rfl⟩
  rw [Int.mul_ediv_cancel_left _ (by norm_num)] at hne
  have hJ : m * (m - 1) / 2 ≤ k := by
    have hmul := mul_support_finite (qpochZPos (c : K)) (qpochZNeg ((c⁻¹ : Kˣ) : K)) m k
    have hex : ∃ p ∈ hmul.toFinset, (qpochZPos (c : K)).coeff p.1 p.2 ≠ 0 ∧
        (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (k - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; apply hne
      change (mul (qpochZPos (c : K)) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff m k = 0
      rw [mul_coeff_eq_sum _ _ m k hmul.toFinset (fun p h1 h2 => (Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩)]
      exact Finset.sum_eq_zero fun p hp => by
        by_cases h1 : (qpochZPos (c : K)).coeff p.1 p.2 = 0
        · simp [h1]
        · rw [hall p hp h1, mul_zero]
    rcases hex with ⟨⟨a, b⟩, _, h1, h2⟩
    have h1' : 0 ≤ a ∧ a * (a - 1) / 2 ≤ b := by
      have hb0 : 0 ≤ b := by by_contra h; exact h1 (by simp [qpochZPos, h])
      rw [qpochZPos] at h1; dsimp only at h1; rw [if_pos hb0] at h1
      have hs := qpochZPosFin_support (c : K) (b.toNat + 1) h1
      exact ⟨hs.1, hs.2.2⟩
    have h2' : m - a ≤ 0 ∧ (a - m) * (a - m + 1) / 2 ≤ k - b := by
      rw [qpochZNeg, flipZ_coeff, shiftZ_coeff] at h2
      have hb2 : 0 ≤ k - b - 1 * -(m - a) := by
        by_contra h; rw [qpochZPos] at h2; dsimp only at h2; rw [if_neg h] at h2; exact h2 rfl
      rw [qpochZPos] at h2; dsimp only at h2; rw [if_pos hb2] at h2
      have hs := qpochZPosFin_support ((c⁻¹ : Kˣ) : K) ((k - b - 1 * -(m - a)).toNat + 1) h2
      have hneg : -(m - a) = a - m := by ring
      rw [hneg] at hs
      have htri : (a - m) * (a - m - 1) / 2 + (a - m) = (a - m) * (a - m + 1) / 2 := by
        have : (a - m) * (a - m - 1) + 2 * (a - m) = (a - m) * (a - m + 1) := by ring
        omega
      refine ⟨by linarith [hs.1], by linarith [hs.2.2]⟩
    set d := a - m
    have h2a := two_mul_tri_div a
    have h2d := two_mul_tri_add_div d
    have h2m := two_mul_tri_div m
    have had : 0 ≤ 2 * a * d := by nlinarith [h1'.1, h2'.1]
    have halg : m * (m - 1) + 2 * a * d = a * (a - 1) + d * (d + 1) := by dsimp [d]; ring
    linarith [h1'.2, h2'.2]
  have h2m := two_mul_tri_div m
  have hquad : 0 ≤ 5 * m * m + (2 * s - 5) * m := by
    rcases le_or_gt 0 m with hm | hm
    · by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have : 1 ≤ m := by omega
        nlinarith
    · nlinarith
  linarith
lemma substQ5_jTheta_eval_eq (a : ℤˣ) (s : ℤ) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    E5Z * evalZPS a s (substQ5Hom (JProd (1 : ℤˣ))) =
      evalZPS a s (substQ5Hom (jTheta (K := ℤ))) := by
  have hjtp := congrArg substQ5Hom (jacobi_triple_product (1 : ℤˣ) (K := ℤ))
  rw [map_mul, scaleZ_one] at hjtp
  change substQTheta 5 (by omega) (embedPS eulerProd) * substQ5Hom (JProd 1) = substQ5Hom jTheta at hjtp
  rw [substQTheta_embedPS] at hjtp
  have heval := congrArg (evalZPS a s) hjtp
  rw [evalZPS_mul a s (by
    refine minSlope_nonneg_of_forall _ _ fun m n hne => ?_
    rw [embedPS_coeff] at hne
    by_cases h : m = 0 ∧ 0 ≤ n
    · simp [h.1, h.2]
    · exact absurd (if_neg h) hne) (substQ5_JProd_minSlope_nonneg 1 s hs1 hs4)] at heval
  have hemb : evalZPS a s (embedPS E5Z) = E5Z := by
    ext n; rw [evalZPS_coeff, evalZCoeff_embedPS_gen]
  rw [show psPow 5 (eulerProd (K := ℤ)) = E5Z from rfl, hemb] at heval
  exact heval
lemma E5Z_mul_P1Z_eq : E5Z * P1Z = evalZPS (1 : ℤˣ) 1 (substQ5Hom (jTheta (K := ℤ))) :=
  substQ5_jTheta_eval_eq 1 1 (by omega) (by omega)
lemma E5Z_mul_P2Z_eq : E5Z * P2Z = evalZPS (1 : ℤˣ) 2 (substQ5Hom (jTheta (K := ℤ))) :=
  substQ5_jTheta_eval_eq 1 2 (by omega) (by omega)
lemma evalZPS_substQ5_jTheta_coeff (a : ℤˣ) (s : ℤ) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (n : ℕ) :
    PowerSeries.coeff n (evalZPS a s (substQ5Hom (jTheta (K := ℤ)))) =
      ∑ m ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (m * (m - 1) / 2) + s * m = (n : ℤ)
        then (if Even m then (1 : ℤ) else -1) * ((a ^ m : ℤˣ) : ℤ) else 0 := by
  rw [evalZPS_coeff]
  rw [evalZCoeff_eq_sum a s (substQ5Hom (jTheta (K := ℤ))) (n : ℤ) (Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2))]
  · refine Finset.sum_congr rfl fun m _ => ?_
    change (if (5 : ℤ) ∣ (n : ℤ) - s * m then (jTheta (K := ℤ)).coeff m (((n : ℤ) - s * m) / 5) else 0) * ((a ^ m : ℤˣ) : ℤ) = _
    by_cases heq : 5 * (m * (m - 1) / 2) + s * m = (n : ℤ)
    · have hd : (5 : ℤ) ∣ (n : ℤ) - s * m := ⟨m * (m - 1) / 2, by linarith⟩
      rw [if_pos hd, if_pos heq, show ((n : ℤ) - s * m) / 5 = m * (m - 1) / 2 by omega]
      simp [jTheta]
    · rw [if_neg heq]
      split_ifs with hd
      · have hne : ((n : ℤ) - s * m) / 5 ≠ m * (m - 1) / 2 := by
          intro h; apply heq; rcases hd with ⟨q, hq⟩
          rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at h; linarith
        simp [jTheta, hne]
      · simp
  · intro m hne
    change (if (5 : ℤ) ∣ (n : ℤ) - s * m then (jTheta (K := ℤ)).coeff m (((n : ℤ) - s * m) / 5) else 0) ≠ 0 at hne
    have hd : (5 : ℤ) ∣ (n : ℤ) - s * m := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne
    have hk : ((n : ℤ) - s * m) / 5 = m * (m - 1) / 2 := by
      by_contra h; exact hne (by simp [jTheta, h])
    have heq : 5 * (m * (m - 1) / 2) + s * m = (n : ℤ) := by
      rcases hd with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hk; linarith
    have h2m := two_mul_tri_div m
    simp only [Finset.mem_Icc]
    constructor <;> nlinarith
lemma P1Z_constantCoeff : PowerSeries.constantCoeff P1Z = 1 := by
  have h := congrArg PowerSeries.constantCoeff E5Z_mul_P1Z_eq
  rw [map_mul, E5Z_constantCoeff, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    evalZPS_substQ5_jTheta_coeff 1 1 (by omega) (by omega) 0] at h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, h]; decide
lemma P2Z_constantCoeff : PowerSeries.constantCoeff P2Z = 1 := by
  have h := congrArg PowerSeries.constantCoeff E5Z_mul_P2Z_eq
  rw [map_mul, E5Z_constantCoeff, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    evalZPS_substQ5_jTheta_coeff 1 2 (by omega) (by omega) 0] at h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, h]; decide
lemma P1Z_isUnit : IsUnit P1Z :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by rw [P1Z_constantCoeff]; exact isUnit_one)
lemma P2Z_isUnit : IsUnit P2Z :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by rw [P2Z_constantCoeff]; exact isUnit_one)
lemma evalZPS_substQ_qpochZPos_coeff {K : Type*} [CommRing K] (k : ℕ) (hk : 0 < k)
    (a : Kˣ) (c : K) (s : ℤ) (hs : 1 ≤ s) (n : ℕ) :
    PowerSeries.coeff n (evalZPS a s (substQTheta k hk (qpochZPos c))) =
      PowerSeries.coeff n (∏ j ∈ Finset.range (n + 1),
        (1 - PowerSeries.C ((a : K) * c) * PowerSeries.X ^ (k * j + s.toNat))) := by
  have hsN : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hfin : ∀ m d : ℤ, d + s * m ≤ (n : ℤ) →
      (substQTheta k hk (qpochZPos c)).coeff m d =
      (substQTheta k hk (qpochZPosFin c (n + 1))).coeff m d := by
    intro m d hle
    simp only [substQTheta_coeff]
    by_cases hd : (k : ℤ) ∣ d
    · rw [if_pos hd, if_pos hd]
      rcases hd with ⟨q, rfl⟩
      have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
      rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)]
      by_cases hq : 0 ≤ q
      · rw [qpochZPos]; dsimp only; rw [if_pos hq]
        by_cases hm : 0 ≤ m
        · have hqn : q ≤ (n : ℤ) := by nlinarith
          have hqN : q.toNat + 1 ≤ n + 1 := by omega
          have hstab : ∀ M, q.toNat + 1 ≤ M → (qpochZPosFin c M).coeff m q = (qpochZPosFin c (q.toNat + 1)).coeff m q := by
            intro M hM
            induction M, hM using Nat.le_induction with
            | base => rfl
            | succ M hM ih =>
              have hstep : qpochZPosFin c (M + 1) = qpochZPosFin c M * (1 - monomial 1 (M : ℤ) c) :=
                Finset.prod_range_succ _ M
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
        · have h0a : (qpochZPosFin c (q.toNat + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support c _ hne).1
          have h0b : (qpochZPosFin c (n + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support c _ hne).1
          rw [h0a, h0b]
      · rw [qpochZPos]; dsimp only; rw [if_neg hq]
        symm; by_contra hne
        have hs' := qpochZPosFin_support c (n + 1) hne
        have : 0 ≤ m * (m - 1) / 2 := by have := tri_nonneg m; omega
        omega
    · rw [if_neg hd, if_neg hd]
  have hprod : evalZPS a s (substQTheta k hk (qpochZPosFin c (n + 1))) =
      ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C ((a : K) * c) * PowerSeries.X ^ (k * j + s.toNat)) := by
    have hnn : ∀ N : ℕ, 0 ≤ (substQTheta k hk (qpochZPosFin c N)).minSlope s := fun N => by
      refine minSlope_nonneg_of_forall _ _ fun m d hne => ?_
      rw [substQTheta_coeff] at hne
      have hd : (k : ℤ) ∣ d := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨q, rfl⟩
      have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
      rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)] at hne
      have hs' := qpochZPosFin_support c N hne
      have : 0 ≤ q := by have := tri_nonneg m; omega
      nlinarith [hs'.1]
    have hfac : ∀ j : ℕ, 0 ≤ (1 - monomial 1 ((k : ℤ) * (j : ℤ)) c : ThetaSeries K).minSlope s := fun j => by
      refine minSlope_nonneg_of_forall _ _ fun m d hne => ?_
      rw [sub_coeff] at hne
      change (if m = 0 ∧ d = 0 then (1 : K) else 0) - (if m = 1 ∧ d = (k : ℤ) * (j : ℤ) then c else 0) ≠ 0 at hne
      by_cases h1 : m = 0 ∧ d = 0
      · rcases h1 with ⟨rfl, rfl⟩; norm_num
      · by_cases h2 : m = 1 ∧ d = (k : ℤ) * (j : ℤ)
        · rcases h2 with ⟨rfl, rfl⟩; nlinarith
        · rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
    have hind : ∀ N : ℕ, evalZPS a s (substQTheta k hk (qpochZPosFin c N)) =
        ∏ j ∈ Finset.range N, (1 - PowerSeries.C ((a : K) * c) * PowerSeries.X ^ (k * j + s.toNat)) := by
      intro N; induction N with
      | zero =>
        rw [qpochZPosFin, Finset.prod_range_zero, Finset.prod_range_zero, substQTheta_one]
        ext r; rw [evalZPS_coeff, ← embedPS_one_eq, evalZCoeff_embedPS_gen]
      | succ M ih =>
        have hstep : qpochZPosFin c (M + 1) = qpochZPosFin c M * (1 - monomial 1 (M : ℤ) c) :=
          Finset.prod_range_succ _ M
        rw [hstep, substQTheta_mul, substQTheta_sub, substQTheta_one,
          substQTheta_monomial, evalZPS_mul a s (hnn M) (hfac M), ih, Finset.prod_range_succ]
        congr 1
        ext r
        rw [evalZPS_coeff, evalZCoeff_sub, map_sub]
        have h1 : evalZCoeff a s (1 : ThetaSeries K) (r : ℤ) = PowerSeries.coeff r (1 : PowerSeries K) := by
          rw [← embedPS_one_eq]; exact evalZCoeff_embedPS_gen a s 1 r
        have h2 : evalZCoeff a s (monomial 1 ((k : ℤ) * (M : ℤ)) c) (r : ℤ) =
            PowerSeries.coeff r (PowerSeries.C ((a : K) * c) * PowerSeries.X ^ (k * M + s.toNat)) := by
          rw [evalZCoeff_eq_sum a s _ (r : ℤ) {1} (fun m hne => by
            change (if m = 1 ∧ (r : ℤ) - s * m = (k : ℤ) * (M : ℤ) then c else 0) ≠ 0 at hne
            split_ifs at hne with h
            · simp [h.1]
            · exact absurd rfl hne)]
          rw [Finset.sum_singleton, zpow_one, PowerSeries.coeff_C_mul_X_pow]
          change (if (1 : ℤ) = 1 ∧ (r : ℤ) - s * 1 = (k : ℤ) * (M : ℤ) then c else 0) * (a : K) = _
          by_cases hr : r = k * M + s.toNat
          · subst hr; rw [if_pos ⟨rfl, by push_cast; linarith⟩, if_pos rfl]; ring
          · rw [if_neg (by intro h; apply hr; omega), if_neg hr, zero_mul]
        rw [h1, h2]
    exact hind (n + 1)
  rw [← hprod, evalZPS_coeff, evalZPS_coeff]
  let S1 := ((substQTheta k hk (qpochZPos c)).finite_below s (n : ℤ)).toFinset.image Prod.fst
  let S2 := ((substQTheta k hk (qpochZPosFin c (n + 1))).finite_below s (n : ℤ)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum a s _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (n : ℤ) - s * m), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hm⟩, rfl⟩)),
    evalZCoeff_eq_sum a s _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, (n : ℤ) - s * m), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hm⟩, rfl⟩))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hfin m ((n : ℤ) - s * m) (by omega)]
lemma evalZPS_substQ_qpochZNeg_coeff {K : Type*} [CommRing K] (k : ℕ) (hk : 0 < k)
    (a : Kˣ) (c : K) (s : ℤ) (hs : s < (k : ℤ)) (n : ℕ) :
    PowerSeries.coeff n (evalZPS a s (substQTheta k hk (qpochZNeg c))) =
      PowerSeries.coeff n (∏ j ∈ Finset.range (n + 1),
        (1 - PowerSeries.C (((a⁻¹ : Kˣ) : K) * c) * PowerSeries.X ^ (k * j + ((k : ℤ) - s).toNat))) := by
  have heq : evalZPS a s (substQTheta k hk (qpochZNeg c)) =
      evalZPS a⁻¹ ((k : ℤ) - s) (substQTheta k hk (qpochZPos c)) := by
    ext r; rw [evalZPS_coeff, evalZPS_coeff]
    have h1 : substQTheta k hk (qpochZNeg c) = flipZ (shiftZ (k : ℤ) (substQTheta k hk (qpochZPos c))) := by
      rw [qpochZNeg, substQTheta_flipZ, substQTheta_shiftZ, mul_one]
    rw [h1]
    let S1 := ((flipZ (shiftZ (k : ℤ) (substQTheta k hk (qpochZPos c)))).finite_below s (r : ℤ)).toFinset.image Prod.fst
    let S2 := ((substQTheta k hk (qpochZPos c)).finite_below ((k : ℤ) - s) (r : ℤ)).toFinset.image Prod.fst
    let S := S2 ∪ S1.image (- ·)
    rw [evalZCoeff_eq_sum a s _ (r : ℤ) (S.image (- ·)) (fun m hm =>
      Finset.mem_image.2 ⟨-m, Finset.mem_union_right _ (Finset.mem_image.2 ⟨m,
        Finset.mem_image.2 ⟨(m, (r : ℤ) - s * m), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hm⟩, rfl⟩, rfl⟩), neg_neg m⟩)]
    rw [evalZCoeff_eq_sum a⁻¹ ((k : ℤ) - s) _ (r : ℤ) S (fun m hm =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (r : ℤ) - ((k : ℤ) - s) * m),
        (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hm⟩, rfl⟩))]
    rw [Finset.sum_image (by intro x _ y _ h; exact neg_inj.1 h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [flipZ_coeff, shiftZ_coeff, neg_neg, inv_zpow, zpow_neg]
    congr 2; ring
  rw [heq]
  exact evalZPS_substQ_qpochZPos_coeff k hk a⁻¹ c ((k : ℤ) - s) (by omega) n
lemma evalZPS_substQ_JProd_coeff {K : Type*} [CommRing K] (k : ℕ) (hk : 0 < k)
    (a : Kˣ) (s : ℤ) (hs1 : 1 ≤ s) (hsk : s < (k : ℤ)) (n : ℕ) :
    PowerSeries.coeff n (evalZPS a s (substQTheta k hk (JProd (1 : Kˣ)))) =
      PowerSeries.coeff n ((∏ j ∈ Finset.range (n + 1),
          (1 - PowerSeries.C (a : K) * PowerSeries.X ^ (k * j + s.toNat))) *
        (∏ j ∈ Finset.range (n + 1),
          (1 - PowerSeries.C ((a⁻¹ : Kˣ) : K) * PowerSeries.X ^ (k * j + ((k : ℤ) - s).toNat)))) := by
  have h1 : 0 ≤ (substQTheta k hk (qpochZPos (1 : K))).minSlope s := by
    refine minSlope_nonneg_of_forall _ _ fun m d hne => ?_
    rw [substQTheta_coeff] at hne
    have hd : (k : ℤ) ∣ d := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne; rcases hd with ⟨q, rfl⟩
    have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
    rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)] at hne
    have hq0 : 0 ≤ q := by by_contra h; exact hne (by simp [qpochZPos, h])
    rw [qpochZPos] at hne; dsimp only at hne; rw [if_pos hq0] at hne
    have hm0 := (qpochZPosFin_support (1 : K) _ hne).1
    nlinarith
  have h2 : 0 ≤ (substQTheta k hk (qpochZNeg (1 : K))).minSlope s := by
    refine minSlope_nonneg_of_forall _ _ fun m d hne => ?_
    rw [substQTheta_coeff] at hne
    have hd : (k : ℤ) ∣ d := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne; rcases hd with ⟨q, rfl⟩
    have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
    rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ)] at hne
    rw [qpochZNeg, flipZ_coeff, shiftZ_coeff] at hne
    have hq0 : 0 ≤ q - 1 * -m := by
      by_contra h; rw [qpochZPos] at hne; dsimp only at hne; rw [if_neg h] at hne; exact hne rfl
    rw [qpochZPos] at hne; dsimp only at hne; rw [if_pos hq0] at hne
    have hm0 := (qpochZPosFin_support (1 : K) _ hne).1
    nlinarith
  rw [JProd, Units.val_one, inv_one, Units.val_one, substQTheta_mul, evalZPS_mul a s h1 h2]
  rw [ps_coeff_mul, ps_coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj' : n - i ≤ n := Nat.sub_le n i
  have htrim : ∀ (c : K) (t : ℕ) (ht : 1 ≤ t) (r M : ℕ), r ≤ M →
      PowerSeries.coeff r (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) =
      PowerSeries.coeff r (∏ j ∈ Finset.range (r + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) := by
    intro c t ht r M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub]
      have h0 : PowerSeries.coeff r ((∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) *
          (PowerSeries.C c * PowerSeries.X ^ (k * (M + 1) + t))) = 0 := by
        rw [show (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) *
            (PowerSeries.C c * PowerSeries.X ^ (k * (M + 1) + t)) =
            PowerSeries.X ^ (k * (M + 1) + t) * (PowerSeries.C c * ∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) by ring,
          PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith)]
      rw [h0, sub_zero]; exact ih
  rw [evalZPS_substQ_qpochZPos_coeff k hk a 1 s hs1 i,
    evalZPS_substQ_qpochZNeg_coeff k hk a 1 s hsk (n - i), mul_one, mul_one,
    htrim (a : K) s.toNat (by omega) i n hi',
    htrim ((a⁻¹ : Kˣ) : K) ((k : ℤ) - s).toNat (by omega) (n - i) n hj']
lemma eulerProd_coeff_eq_finProd {K : Type*} [CommRing K] (n : ℕ) :
    PowerSeries.coeff n (eulerProd (K := K)) =
      PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 n, (1 - PowerSeries.X ^ m)) := by
  have h := infProdPS_coeff_eq (eulerProd_cond (K := K)) (Nat.lt_succ_self n)
  rw [eulerProd, h]
  have hprod : ∏ k ∈ Finset.range (n + 1), (if k = 0 then (1 : PowerSeries K) else 1 - PowerSeries.X ^ k) =
      ∏ m ∈ Finset.Icc 1 n, (1 - PowerSeries.X ^ m) := by
    rw [Finset.prod_range_succ']
    simp only [↓reduceIte, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro j _; rfl
  rw [hprod]
private lemma finProd_coeff_subset_eq {K : Type*} [CommRing K] (n : ℕ) (S T : Finset ℕ)
    (hsub : S ⊆ T) (hgt : ∀ m ∈ T, m ∉ S → n < m) :
    PowerSeries.coeff n (∏ m ∈ T, (1 - PowerSeries.X ^ m : PowerSeries K)) =
    PowerSeries.coeff n (∏ m ∈ S, (1 - PowerSeries.X ^ m : PowerSeries K)) := by
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∀ U : Finset ℕ, (∀ m ∈ U, n < m) →
      ∀ f : PowerSeries K, PowerSeries.coeff n ((∏ m ∈ U, (1 - PowerSeries.X ^ m)) * f) = PowerSeries.coeff n f := by
    intro U hU
    induction U using Finset.induction_on with
    | empty => intro f; simp
    | insert a U ha ih =>
      intro f
      rw [Finset.prod_insert ha, mul_assoc, sub_mul, one_mul, map_sub,
        PowerSeries.coeff_X_pow_mul', if_neg (by have := hU a (Finset.mem_insert_self a U); omega),
        sub_zero]
      exact ih (fun m hm => hU m (Finset.mem_insert_of_mem hm)) f
  exact h1 (T \ S) (fun m hm => hgt m (Finset.mem_sdiff.1 hm).1 (Finset.mem_sdiff.1 hm).2) _
theorem E5Z_mul_P1Z_mul_P2Z : E5Z * P1Z * P2Z = eulerProd (K := ℤ) := by
  ext n
  rw [eulerProd_coeff_eq_finProd n]
  have hE5 : ∀ r ≤ n, PowerSeries.coeff r E5Z =
      PowerSeries.coeff r (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * (j + 1)) : PowerSeries ℤ)) := by
    intro r hr
    have hps : PowerSeries.coeff r E5Z = PowerSeries.coeff r (psPow 5 (∏ m ∈ Finset.Icc 1 r, (1 - PowerSeries.X ^ m))) := by
      rw [E5Z, psPow_coeff, psPow_coeff]
      split_ifs with hd
      · rw [eulerProd_coeff_eq_finProd (r / 5)]
        exact (finProd_coeff_subset_eq (r / 5) (Finset.Icc 1 (r / 5)) (Finset.Icc 1 r)
          (Finset.Icc_subset_Icc_right (Nat.div_le_self r 5))
          (fun m hm hnot => by simp only [Finset.mem_Icc] at hm hnot; omega)).symm
      · rfl
    rw [hps]
    have hpow : psPow 5 (∏ m ∈ Finset.Icc 1 r, (1 - PowerSeries.X ^ m : PowerSeries ℤ)) =
        ∏ j ∈ Finset.range r, (1 - PowerSeries.X ^ (5 * (j + 1))) := by
      have h1 : ∀ S : Finset ℕ, psPow 5 (∏ m ∈ S, (1 - PowerSeries.X ^ m : PowerSeries ℤ)) =
          ∏ m ∈ S, (1 - PowerSeries.X ^ (5 * m)) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [psPow_one]
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, psPow_mul (by omega), ih,
            psPow_sub, psPow_one (by omega), psPow_pow (by omega), psPow_X (by omega), ← pow_mul]
      rw [h1]
      refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; simp only [Finset.mem_Icc] at hm; congr 2; omega
    rw [hpow]
    have hinc : ∀ M, r ≤ M →
        PowerSeries.coeff r (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (5 * (j + 1)) : PowerSeries ℤ)) =
        PowerSeries.coeff r (∏ j ∈ Finset.range r, (1 - PowerSeries.X ^ (5 * (j + 1)) : PowerSeries ℤ)) := by
      intro M hM; induction M, hM using Nat.le_induction with
      | base => rfl
      | succ M hM ih =>
        rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub,
          show (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (5 * (j + 1)) : PowerSeries ℤ)) * PowerSeries.X ^ (5 * (M + 1)) =
            PowerSeries.X ^ (5 * (M + 1)) * ∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (5 * (j + 1)) : PowerSeries ℤ) by ring,
          PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]
        exact ih
    exact (hinc (n + 1) (by omega)).symm
  let F0 : PowerSeries ℤ := ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 5))
  let F1 : PowerSeries ℤ := ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 1))
  let F2 : PowerSeries ℤ := ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 2))
  let F3 : PowerSeries ℤ := ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 3))
  let F4 : PowerSeries ℤ := ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 4))
  have hgen : ∀ (t : ℕ), 1 ≤ t → ∀ u M, u ≤ M →
      PowerSeries.coeff u (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ)) =
      PowerSeries.coeff u (∏ j ∈ Finset.range (u + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ)) := by
    intro t ht u M hM; induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub,
        show (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ)) * PowerSeries.X ^ (5 * (M + 1) + t) =
          PowerSeries.X ^ (5 * (M + 1) + t) * ∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ) by ring,
        PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]; exact ih
  have hP1 : ∀ r ≤ n, PowerSeries.coeff r P1Z = PowerSeries.coeff r (F1 * F4) := by
    intro r hr
    have h := evalZPS_substQ_JProd_coeff 5 (by omega) (1 : ℤˣ) 1 (by omega) (by omega) r
    simp only [Units.val_one, inv_one, map_one, one_mul] at h
    change PowerSeries.coeff r P1Z = _ at h
    rw [h, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : r - i ≤ r := Nat.sub_le r i
    rw [show (1 : ℤ).toNat = 1 by rfl, show ((5 : ℕ) - 1 : ℤ).toNat = 4 by rfl,
      hgen 1 (by omega) i r hi', ← hgen 1 (by omega) i n (by omega),
      hgen 4 (by omega) (r - i) r hj', ← hgen 4 (by omega) (r - i) n (by omega)]
  have hP2 : ∀ r ≤ n, PowerSeries.coeff r P2Z = PowerSeries.coeff r (F2 * F3) := by
    intro r hr
    have h := evalZPS_substQ_JProd_coeff 5 (by omega) (1 : ℤˣ) 2 (by omega) (by omega) r
    simp only [Units.val_one, inv_one, map_one, one_mul] at h
    change PowerSeries.coeff r P2Z = _ at h
    rw [h, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : r - i ≤ r := Nat.sub_le r i
    rw [show (2 : ℤ).toNat = 2 by rfl, show ((5 : ℕ) - 2 : ℤ).toNat = 3 by rfl,
      hgen 2 (by omega) i r hi', ← hgen 2 (by omega) i n (by omega),
      hgen 3 (by omega) (r - i) r hj', ← hgen 3 (by omega) (r - i) n (by omega)]
  have hLHS : PowerSeries.coeff n (E5Z * P1Z * P2Z) = PowerSeries.coeff n (F0 * (F1 * F4) * (F2 * F3)) := by
    have hmul_eq : ∀ f1 g1 f2 g2 : PowerSeries ℤ,
        (∀ r ≤ n, PowerSeries.coeff r f1 = PowerSeries.coeff r f2) →
        (∀ r ≤ n, PowerSeries.coeff r g1 = PowerSeries.coeff r g2) →
        ∀ r ≤ n, PowerSeries.coeff r (f1 * g1) = PowerSeries.coeff r (f2 * g2) := by
      intro f1 g1 f2 g2 hf hg r hr
      rw [ps_coeff_mul, ps_coeff_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [hf i (by omega), hg (r - i) (by omega)]
    have hE5' : ∀ r ≤ n, PowerSeries.coeff r E5Z = PowerSeries.coeff r F0 := fun r hr => by
      rw [hE5 r hr]
      have hprod : (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * (j + 1)) : PowerSeries ℤ)) = F0 :=
        Finset.prod_congr rfl fun j _ => by rw [show 5 * (j + 1) = 5 * j + 5 by omega]
      rw [hprod]
    exact hmul_eq (E5Z * P1Z) P2Z (F0 * (F1 * F4)) (F2 * F3)
      (hmul_eq E5Z P1Z F0 (F1 * F4) hE5' hP1) hP2 n le_rfl
  rw [hLHS]
  have hmerge : F0 * (F1 * F4) * (F2 * F3) = ∏ m ∈ Finset.Icc 1 (5 * n + 5), (1 - PowerSeries.X ^ m) := by
    have h1 : ∀ (t : ℕ), 1 ≤ t → t ≤ 5 →
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ)) =
        ∏ m ∈ (Finset.Icc 1 (5 * n + 5)).filter (fun m => (m - 1) % 5 = t - 1), (1 - PowerSeries.X ^ m) := by
      intro t ht1 ht5
      refine Finset.prod_bij (fun j _ => 5 * j + t) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro a _ b _ h; omega
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        exact ⟨(m - 1) / 5, Finset.mem_range.2 (by omega), by omega⟩
      · intro j _; rfl
    rw [show F0 = ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 5)) from rfl,
      show F1 = ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 1)) from rfl,
      show F2 = ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 2)) from rfl,
      show F3 = ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 3)) from rfl,
      show F4 = ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 4)) from rfl,
      h1 5 (by omega) (by omega), h1 1 (by omega) (by omega), h1 2 (by omega) (by omega),
      h1 3 (by omega) (by omega), h1 4 (by omega) (by omega)]
    let S := Finset.Icc 1 (5 * n + 5)
    have hpart : ∏ r ∈ Finset.range 5, ∏ m ∈ S.filter (fun m => (m - 1) % 5 = r), (1 - PowerSeries.X ^ m : PowerSeries ℤ) =
        ∏ m ∈ S, (1 - PowerSeries.X ^ m) :=
      Finset.prod_fiberwise_of_maps_to (fun m _ => Finset.mem_range.2 (Nat.mod_lt _ (by omega))) _
    rw [← hpart]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.reduceSub]
    ring
  rw [hmerge]
  exact finProd_coeff_subset_eq n (Finset.Icc 1 n) (Finset.Icc 1 (5 * n + 5))
    (Finset.Icc_subset_Icc_right (by omega))
    (fun m hm hnot => by simp only [Finset.mem_Icc] at hm hnot; omega)
noncomputable def qpiTheta2 : ThetaSeries ℤ where
  coeff := fun m n =>
    if m % 2 = 0 ∧ n = (m / 2) ^ 2 then (if Even (m / 2) then 1 else -1) else 0
  finite_below := fun r N => by
    let B : ℤ := 2 * |r| + |N| + 4
    let S : Finset (ℤ × ℤ) := (Finset.Icc (-B) B).image fun k => (2 * k, k ^ 2)
    refine S.finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hcond : m % 2 = 0 ∧ n = (m / 2) ^ 2 := by by_contra h; exact hne (if_neg h)
    rcases hcond with ⟨hm2, rfl⟩
    set k := m / 2
    have hmk : m = 2 * k := by omega
    have hkB : |k| ≤ B := by
      have h1 : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
      have h2 : -(2 * |r| * |k|) ≤ r * (2 * k) := by
        have := neg_abs_le (r * (2 * k))
        rw [abs_mul, abs_mul, show |(2 : ℤ)| = 2 by norm_num] at this; linarith
      have h3 : |k| * |k| - 2 * |r| * |k| ≤ N := by rw [hmk] at hle; linarith
      by_contra hgt; push Not at hgt
      have : (|k| - 2 * |r|) * |k| ≥ (|N| + 4) * 1 := by nlinarith [abs_nonneg r, abs_nonneg N]
      nlinarith [le_abs_self N]
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_Icc]
    exact ⟨k, ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, Prod.ext hmk.symm rfl⟩
noncomputable def qpiRHS : ThetaSeries ℤ :=
  theta3Z (-3) (-1 : ℤˣ) 0 - monomial 1 0 1 * theta3Z 3 (-1 : ℤˣ) 0
theorem watson_quintuple_product :
    jTheta (K := ℤ) * qpiTheta2 = embedPS (psPow 2 (eulerProd (K := ℤ))) * qpiRHS := by
  classical
  have hpent : ∀ d : ℤ,
      (embedPS (eulerProd (K := ℤ))).coeff 0 d =
      ∑ r ∈ Finset.Icc (-(|d| + 2)) (|d| + 2),
        if d = r * (3 * r + 1) / 2 then (if Even r then (1 : ℤ) else -1) else 0 := by
    intro d
    rw [← theta3_one_zero_eq_eulerProd (K := ℤ)]
    change (theta3Z 0 (1 : ℤˣ) 0).coeff 0 d = _
    rw [theta3Z_coeff_eq_sum 0 (1 : ℤˣ) 0 0 d (|d| + 2) (by simp)]
    refine Finset.sum_congr rfl fun r _ => by simp
  apply eq_iff; intro m d
  let B : ℤ := 3 * |m| + |d| + 10
  have hLHS : (jTheta (K := ℤ) * qpiTheta2).coeff m d =
      ∑ k ∈ Finset.Icc (-B) B,
        if (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 = d
        then (if Even (m - k) then (1 : ℤ) else -1) else 0 := by
    change (mul (jTheta (K := ℤ)) qpiTheta2).coeff m d = _
    let S := (Finset.Icc (-B) B).image fun k => (m - 2 * k, d - k ^ 2)
    rw [mul_coeff_eq_sum _ _ m d S (fun ⟨a, b⟩ h1 h2 => by
      dsimp only at h1 h2
      have hq : (m - a) % 2 = 0 ∧ d - b = ((m - a) / 2) ^ 2 := by
        by_contra h; exact h2 (if_neg h)
      set k := (m - a) / 2
      have hma : a = m - 2 * k := by omega
      have hdb : b = d - k ^ 2 := by omega
      have hj : b = a * (a - 1) / 2 := by by_contra h; exact h1 (by simp [jTheta, h])
      have h2a := two_mul_tri_div a
      have hbound := tri_nonneg a
      have hk2 : k ^ 2 ≤ d := by linarith
      have hkB : |k| ≤ B := by
        have hksq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt
        nlinarith [abs_nonneg m, abs_nonneg d, le_abs_self d]
      refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩,
        Prod.ext hma.symm hdb.symm⟩)]
    rw [Finset.sum_image (by intro x _ y _ h; have := congrArg Prod.fst h; dsimp at this; omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hq2 : qpiTheta2.coeff (m - (m - 2 * k)) (d - (d - k ^ 2)) = if Even k then 1 else -1 := by
      have h1 : m - (m - 2 * k) = 2 * k := by ring
      have h2 : d - (d - k ^ 2) = k ^ 2 := by ring
      rw [h1, h2]
      have hdiv : (2 * k) / 2 = k := by omega
      simp only [qpiTheta2, Int.mul_emod_right, hdiv, and_self, ↓reduceIte]
    rw [hq2]
    change (if d - k ^ 2 = (m - 2 * k) * (m - 2 * k - 1) / 2 then if Even (m - 2 * k) then (1 : ℤ) else -1 else 0) *
      (if Even k then 1 else -1) = _
    by_cases heq : (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 = d
    · rw [if_pos (by omega), if_pos heq]
      have hev : Even (m - 2 * k) ↔ Even m := by
        constructor <;> rintro ⟨u, hu⟩
        · exact ⟨u + k, by linarith⟩
        · exact ⟨u - k, by linarith⟩
      by_cases hm_ev : Even m <;> by_cases hk_ev : Even k
      · have hmk : Even (m - k) := hm_ev.sub hk_ev
        simp [hev.2 hm_ev, hk_ev, hmk]
      · have hmk : ¬Even (m - k) := fun h => hk_ev (by
          have := hm_ev.sub h; rwa [sub_sub_cancel] at this)
        simp [hev.2 hm_ev, hk_ev, hmk]
      · have hmk : ¬Even (m - k) := fun h => hm_ev (by
          have := h.add hk_ev; rwa [sub_add_cancel] at this)
        simp [show ¬Even (m - 2 * k) from fun h => hm_ev (hev.1 h), hk_ev, hmk]
      · have hmk : Even (m - k) := by
          rcases Int.even_or_odd m with hm' | ⟨u, rfl⟩
          · exact absurd hm' hm_ev
          · rcases Int.even_or_odd k with hk' | ⟨v, rfl⟩
            · exact absurd hk' hk_ev
            · exact ⟨u - v, by ring⟩
        simp [show ¬Even (m - 2 * k) from fun h => hm_ev (hev.1 h), hk_ev, hmk]
    · rw [if_neg (by omega), if_neg heq, zero_mul]
  rw [hLHS]
  have hRHS : (embedPS (psPow 2 (eulerProd (K := ℤ))) * qpiRHS).coeff m d =
      ∑ k ∈ Finset.Icc (-B) B,
        if (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 = d
        then (if Even (m - k) then (1 : ℤ) else -1) else 0 := by
    have hq_embed : ∀ (n0 d0 : ℤ) (c0 : ℤ),
        (∀ x : ℤ, qpiRHS.coeff m x = if x = d0 then c0 else 0) →
        (embedPS (psPow 2 (eulerProd (K := ℤ))) * qpiRHS).coeff m d =
          c0 * (if 2 ∣ d - d0 then (embedPS (eulerProd (K := ℤ))).coeff 0 ((d - d0) / 2) else 0) := by
      intro n0 d0 c0 hq
      change (mul (embedPS (psPow 2 (eulerProd (K := ℤ)))) qpiRHS).coeff m d = _
      rw [mul_coeff_eq_sum _ _ m d {(0, d - d0)} (fun ⟨a, b⟩ h1 h2 => by
        dsimp only at h1 h2
        have ha : a = 0 := by by_contra h; exact h1 (by simp [embedPS_coeff, h])
        have hbd : d - b = d0 := by by_contra h; rw [ha, sub_zero, hq, if_neg h] at h2; exact h2 rfl
        simp [ha, show b = d - d0 by omega])]
      rw [Finset.sum_singleton, sub_zero, sub_sub_cancel, hq d0, if_pos rfl, mul_comm]
      congr 1
      dsimp only
      rw [← substQTheta_embedPS 2 (by omega) (eulerProd (K := ℤ)), substQTheta_coeff]
      norm_cast
    have hqpi_coeff : ∀ x : ℤ, qpiRHS.coeff m x =
        (if m % 3 = 0 ∧ x = (-m / 3) * (3 * (-m / 3) + 1) / 2 then (1 : ℤ) else 0) -
        (if (m - 1) % 3 = 0 ∧ x = ((m - 1) / 3) * (3 * ((m - 1) / 3) + 1) / 2 then (1 : ℤ) else 0) := by
      intro x
      rw [qpiRHS, sub_coeff, monomial_mul_coeff, one_mul, sub_zero]
      have hA : (theta3Z (-3) (-1 : ℤˣ) 0).coeff m x =
          if m % 3 = 0 ∧ x = (-m / 3) * (3 * (-m / 3) + 1) / 2 then 1 else 0 := by
        rw [theta3Z_coeff_eq_sum (-3) (-1 : ℤˣ) 0 m x (|x| + |m| + 2) (by simp only [abs_zero]; linarith [abs_nonneg m])]
        by_cases hcond : m % 3 = 0 ∧ x = (-m / 3) * (3 * (-m / 3) + 1) / 2
        · rw [if_pos hcond]
          set n := -m / 3
          have hmn : m = -3 * n := by omega
          rw [Finset.sum_eq_single n]
          · rw [if_pos ⟨hmn, by simp [hcond.2]⟩, neg_one_zpow_int]
            by_cases hn : Even n <;> simp [hn]
          · intro n' _ hne; rw [if_neg]; rintro ⟨h1, _⟩; omega
          · intro hnot; exfalso; apply hnot; simp only [Finset.mem_Icc]
            have hnm : |n| ≤ |m| := by
              rw [hmn, abs_mul, show |(-3 : ℤ)| = 3 by norm_num]; linarith [abs_nonneg n]
            constructor <;> linarith [neg_abs_le n, le_abs_self n, abs_nonneg x]
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun n' _ => ?_
          rw [if_neg]; rintro ⟨h1, h2⟩; apply hcond
          refine ⟨by omega, ?_⟩
          have : n' = -m / 3 := by omega
          subst this; simpa using h2
      have hB : (theta3Z 3 (-1 : ℤˣ) 0).coeff (m - 1) x =
          if (m - 1) % 3 = 0 ∧ x = ((m - 1) / 3) * (3 * ((m - 1) / 3) + 1) / 2 then 1 else 0 := by
        rw [theta3Z_coeff_eq_sum 3 (-1 : ℤˣ) 0 (m - 1) x (|x| + |m| + 3) (by simp only [abs_zero]; linarith [abs_nonneg m])]
        by_cases hcond : (m - 1) % 3 = 0 ∧ x = ((m - 1) / 3) * (3 * ((m - 1) / 3) + 1) / 2
        · rw [if_pos hcond]
          set n := (m - 1) / 3
          have hmn : m - 1 = 3 * n := by omega
          rw [Finset.sum_eq_single n]
          · rw [if_pos ⟨hmn, by simp [hcond.2]⟩, neg_one_zpow_int]
            by_cases hn : Even n <;> simp [hn]
          · intro n' _ hne; rw [if_neg]; rintro ⟨h1, _⟩; omega
          · intro hnot; exfalso; apply hnot; simp only [Finset.mem_Icc]
            have hnm : |n| ≤ |m| + 1 := by
              have h1 : |m - 1| ≤ |m| + 1 := by
                have := abs_sub m 1; rw [show |(1 : ℤ)| = 1 by norm_num] at this; exact this
              rw [hmn, abs_mul, show |(3 : ℤ)| = 3 by norm_num] at h1; linarith [abs_nonneg n]
            constructor <;> linarith [neg_abs_le n, le_abs_self n, abs_nonneg x]
        · rw [if_neg hcond]
          refine Finset.sum_eq_zero fun n' _ => ?_
          rw [if_neg]; rintro ⟨h1, h2⟩; apply hcond
          refine ⟨by omega, ?_⟩
          have : n' = (m - 1) / 3 := by omega
          subst this; simpa using h2
      rw [hA, hB]
    have hmod3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hmod3 with h0 | h1 | h2
    ·
      set n := m / 3
      have hmn : m = 3 * n := by omega
      have hnm : -m / 3 = -n := by omega
      have hd0 : (-m / 3) * (3 * (-m / 3) + 1) / 2 = n * (3 * n - 1) / 2 := by
        rw [hnm]; congr 1; ring
      have hq0 : ∀ x : ℤ, qpiRHS.coeff m x = if x = n * (3 * n - 1) / 2 then 1 else 0 := fun x => by
        have hnot1 : ¬((m - 1) % 3 = 0 ∧ x = (m - 1) / 3 * (3 * ((m - 1) / 3) + 1) / 2) := fun h => by omega
        rw [hqpi_coeff x, hd0, if_neg hnot1, sub_zero]
        by_cases hx : x = n * (3 * n - 1) / 2
        · rw [if_pos ⟨h0, hx⟩, if_pos hx]
        · rw [if_neg (fun h => hx h.2), if_neg hx]
      rw [hq_embed n (n * (3 * n - 1) / 2) 1 hq0, one_mul]
      set d0 := n * (3 * n - 1) / 2
      have h2d0 : 2 * d0 = n * (3 * n - 1) := two_mul_pent_neg_div n
      have halg : ∀ r : ℤ, (m - 2 * (n + r)) * (m - 2 * (n + r) - 1) / 2 + (n + r) ^ 2 =
          d0 + 2 * (r * (3 * r + 1) / 2) := fun r => by
        have h2a := two_mul_tri_div (m - 2 * (n + r))
        have h2r := two_mul_pent_div r
        have hpoly : (m - 2 * (n + r)) * (m - 2 * (n + r) - 1) + 2 * (n + r) ^ 2 =
            n * (3 * n - 1) + 2 * (r * (3 * r + 1)) := by rw [hmn]; ring
        linarith
      by_cases h2div : 2 ∣ d - d0
      · rw [if_pos h2div, hpent ((d - d0) / 2)]
        have hdd0 : d = d0 + 2 * ((d - d0) / 2) := by rcases h2div with ⟨q, hq⟩; omega
        refine Finset.sum_bij_ne_zero (fun r _ _ => n + r) ?_ ?_ ?_ ?_
        · intro r _ hne
          have hr_eq : (d - d0) / 2 = r * (3 * r + 1) / 2 := by by_contra h; exact hne (if_neg h)
          have hk_eq : (m - 2 * (n + r)) * (m - 2 * (n + r) - 1) / 2 + (n + r) ^ 2 = d := by
            rw [halg r, ← hr_eq, ← hdd0]
          have h2a : 0 ≤ (m - 2 * (n + r)) * (m - 2 * (n + r) - 1) / 2 := by
            have := tri_nonneg (m - 2 * (n + r)); omega
          have hsq : (n + r) ^ 2 ≤ d := by linarith
          have hle : |n + r| ≤ B := by
            have : (n + r) ^ 2 = |n + r| * |n + r| := by rw [sq, abs_mul_abs_self]
            by_contra hgt; push Not at hgt
            nlinarith [abs_nonneg m, abs_nonneg d, le_abs_self d]
          exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le (n + r)], by linarith [le_abs_self (n + r)]⟩
        · intro r1 _ _ r2 _ _ h; omega
        · intro k _ hne
          have hk_eq : (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 = d := by by_contra h; exact hne (if_neg h)
          refine ⟨k - n, ?_, ?_, by ring⟩
          · have hr_eq : (d - d0) / 2 = (k - n) * (3 * (k - n) + 1) / 2 := by
              have h1 := halg (k - n); rw [show n + (k - n) = k by ring] at h1; omega
            have h2r := two_mul_pent_div (k - n)
            have habs : |k - n| ≤ |(d - d0) / 2| + 2 := by
              by_contra hgt; push Not at hgt
              have hsq : (k - n) ^ 2 = |k - n| * |k - n| := by rw [sq, abs_mul_abs_self]
              have h3 : 3 * (k - n) ^ 2 + (k - n) = 2 * ((d - d0) / 2) := by nlinarith
              nlinarith [abs_nonneg ((d - d0) / 2), le_abs_self ((d - d0) / 2), neg_abs_le (k - n), le_abs_self (k - n)]
            exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le (k - n)], by linarith [le_abs_self (k - n)]⟩
          · have hr_eq : (d - d0) / 2 = (k - n) * (3 * (k - n) + 1) / 2 := by
              have h1 := halg (k - n); rw [show n + (k - n) = k by ring] at h1; omega
            rw [if_pos hr_eq]; split_ifs <;> norm_num
        · intro r _ hne
          have hr_eq : (d - d0) / 2 = r * (3 * r + 1) / 2 := by by_contra h; exact hne (if_neg h)
          have hkeq : (m - 2 * (n + r)) * (m - 2 * (n + r) - 1) / 2 + (n + r) ^ 2 = d := by
            rw [halg r, ← hr_eq, ← hdd0]
          rw [if_pos hr_eq, if_pos hkeq]
          have hev : Even (m - (n + r)) ↔ Even r := by
            rw [hmn, show 3 * n - (n + r) = 2 * n - r by ring]
            constructor <;> rintro ⟨u, hu⟩
            · exact ⟨n - u, by linarith⟩
            · exact ⟨n - u, by linarith⟩
          by_cases hr : Even r <;> simp [hr, hev]
      · rw [if_neg h2div]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        rw [if_neg]; intro hk_eq
        have h1 := halg (k - n); rw [show n + (k - n) = k by ring] at h1
        exact h2div ⟨(k - n) * (3 * (k - n) + 1) / 2, by linarith⟩
    ·
      set n := (m - 1) / 3
      have hmn : m = 3 * n + 1 := by omega
      have hq1 : ∀ x : ℤ, qpiRHS.coeff m x = if x = n * (3 * n + 1) / 2 then -1 else 0 := fun x => by
        have hnot0 : ¬(m % 3 = 0 ∧ x = -m / 3 * (3 * (-m / 3) + 1) / 2) := fun h => by omega
        rw [hqpi_coeff x, if_neg hnot0, zero_sub]
        by_cases hx : x = n * (3 * n + 1) / 2
        · rw [if_pos ⟨by omega, hx⟩, if_pos hx]
        · rw [if_neg (fun h => hx h.2), if_neg hx, neg_zero]
      rw [hq_embed n (n * (3 * n + 1) / 2) (-1) hq1]
      set d0 := n * (3 * n + 1) / 2
      have h2d0 : 2 * d0 = n * (3 * n + 1) := two_mul_pent_div n
      have halg : ∀ r : ℤ, (m - 2 * (n - r)) * (m - 2 * (n - r) - 1) / 2 + (n - r) ^ 2 =
          d0 + 2 * (r * (3 * r + 1) / 2) := fun r => by
        have h2a := two_mul_tri_div (m - 2 * (n - r))
        have h2r := two_mul_pent_div r
        have hpoly : (m - 2 * (n - r)) * (m - 2 * (n - r) - 1) + 2 * (n - r) ^ 2 =
            n * (3 * n + 1) + 2 * (r * (3 * r + 1)) := by rw [hmn]; ring
        linarith
      by_cases h2div : 2 ∣ d - d0
      · rw [if_pos h2div, hpent ((d - d0) / 2), neg_one_mul, ← Finset.sum_neg_distrib]
        have hdd0 : d = d0 + 2 * ((d - d0) / 2) := by rcases h2div with ⟨q, hq⟩; omega
        refine Finset.sum_bij_ne_zero (fun r _ _ => n - r) ?_ ?_ ?_ ?_
        · intro r _ hne
          have hr_eq : (d - d0) / 2 = r * (3 * r + 1) / 2 := by by_contra h; exact hne (by simp [if_neg h])
          have hk_eq : (m - 2 * (n - r)) * (m - 2 * (n - r) - 1) / 2 + (n - r) ^ 2 = d := by
            rw [halg r, ← hr_eq, ← hdd0]
          have h2a : 0 ≤ (m - 2 * (n - r)) * (m - 2 * (n - r) - 1) / 2 := by
            have := tri_nonneg (m - 2 * (n - r)); omega
          have hsq : (n - r) ^ 2 ≤ d := by linarith
          have hle : |n - r| ≤ B := by
            have : (n - r) ^ 2 = |n - r| * |n - r| := by rw [sq, abs_mul_abs_self]
            by_contra hgt; push Not at hgt
            nlinarith [abs_nonneg m, abs_nonneg d, le_abs_self d]
          exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le (n - r)], by linarith [le_abs_self (n - r)]⟩
        · intro r1 _ _ r2 _ _ h; omega
        · intro k _ hne
          have hk_eq : (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 = d := by by_contra h; exact hne (if_neg h)
          refine ⟨n - k, ?_, ?_, by ring⟩
          · have hr_eq : (d - d0) / 2 = (n - k) * (3 * (n - k) + 1) / 2 := by
              have h1 := halg (n - k); rw [show n - (n - k) = k by ring] at h1; omega
            have h2r := two_mul_pent_div (n - k)
            have habs : |n - k| ≤ |(d - d0) / 2| + 2 := by
              by_contra hgt; push Not at hgt
              have hsq : (n - k) ^ 2 = |n - k| * |n - k| := by rw [sq, abs_mul_abs_self]
              have h3 : 3 * (n - k) ^ 2 + (n - k) = 2 * ((d - d0) / 2) := by nlinarith
              nlinarith [abs_nonneg ((d - d0) / 2), le_abs_self ((d - d0) / 2), neg_abs_le (n - k), le_abs_self (n - k)]
            exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le (n - k)], by linarith [le_abs_self (n - k)]⟩
          · have hr_eq : (d - d0) / 2 = (n - k) * (3 * (n - k) + 1) / 2 := by
              have h1 := halg (n - k); rw [show n - (n - k) = k by ring] at h1; omega
            rw [if_pos hr_eq]; split_ifs <;> norm_num
        · intro r _ hne
          have hr_eq : (d - d0) / 2 = r * (3 * r + 1) / 2 := by by_contra h; exact hne (by simp [if_neg h])
          have hkeq : (m - 2 * (n - r)) * (m - 2 * (n - r) - 1) / 2 + (n - r) ^ 2 = d := by
            rw [halg r, ← hr_eq, ← hdd0]
          rw [if_pos hr_eq, if_pos hkeq]
          have hev : Even (m - (n - r)) ↔ ¬Even r := by
            rw [hmn, show 3 * n + 1 - (n - r) = 2 * n + 1 + r by ring]
            constructor
            · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
            · intro hnot
              rcases Int.even_or_odd r with hr | ⟨v, rfl⟩
              · exact absurd hr hnot
              · exact ⟨n + v + 1, by ring⟩
          by_cases hr : Even r <;> simp [hr, hev]
      · rw [if_neg h2div, mul_zero]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        rw [if_neg]; intro hk_eq
        have h1 := halg (n - k); rw [show n - (n - k) = k by ring] at h1
        exact h2div ⟨(n - k) * (3 * (n - k) + 1) / 2, by linarith⟩
    ·
      set n := m / 3
      have hmn : m = 3 * n + 2 := by omega
      have hq2 : ∀ x : ℤ, qpiRHS.coeff m x = if x = 0 then 0 else 0 := fun x => by
        have hnot0 : ¬(m % 3 = 0 ∧ x = -m / 3 * (3 * (-m / 3) + 1) / 2) := fun h => by omega
        have hnot1 : ¬((m - 1) % 3 = 0 ∧ x = (m - 1) / 3 * (3 * ((m - 1) / 3) + 1) / 2) := fun h => by omega
        rw [hqpi_coeff x, if_neg hnot0, if_neg hnot1, sub_self]; simp
      rw [hq_embed n 0 0 hq2, zero_mul]
      let f : ℤ → ℤ := fun k =>
        if (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 = d
        then (if Even (m - k) then (1 : ℤ) else -1) else 0
      change 0 = ∑ k ∈ Finset.Icc (-B) B, f k
      have hinv : ∀ k : ℤ, f (2 * n + 1 - k) = -f k := fun k => by
        dsimp only [f]
        have heq_e : (m - 2 * (2 * n + 1 - k)) * (m - 2 * (2 * n + 1 - k) - 1) / 2 + (2 * n + 1 - k) ^ 2 =
            (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 := by
          have h2a := two_mul_tri_div (m - 2 * (2 * n + 1 - k))
          have h2b := two_mul_tri_div (m - 2 * k)
          have hpoly : (m - 2 * (2 * n + 1 - k)) * (m - 2 * (2 * n + 1 - k) - 1) + 2 * (2 * n + 1 - k) ^ 2 =
              (m - 2 * k) * (m - 2 * k - 1) + 2 * k ^ 2 := by rw [hmn]; ring
          linarith
        rw [heq_e]
        by_cases hd' : (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 = d
        · rw [if_pos hd', if_pos hd']
          have hev : Even (m - (2 * n + 1 - k)) ↔ ¬Even (m - k) := by
            constructor
            · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
            · intro hnot
              rcases Int.even_or_odd (m - k) with h1' | ⟨v, hv⟩
              · exact absurd h1' hnot
              · exact ⟨2 * n + 1 - v, by omega⟩
          by_cases hk : Even (m - k) <;> simp [hk, hev]
        · rw [if_neg hd', if_neg hd', neg_zero]
      have hsym : ∑ k ∈ Finset.Icc (-B) B, f k = ∑ k ∈ Finset.Icc (-B) B, f (2 * n + 1 - k) := by
        refine Finset.sum_bij_ne_zero (fun k _ _ => 2 * n + 1 - k) ?_ ?_ ?_ ?_
        · intro k _ hne
          have hd' : (m - 2 * k) * (m - 2 * k - 1) / 2 + k ^ 2 = d := by by_contra h; exact hne (if_neg h)
          have h2a : 0 ≤ (m - 2 * k) * (m - 2 * k - 1) / 2 := by
            have := tri_nonneg (m - 2 * k); omega
          have hsq : k ^ 2 ≤ d := by linarith
          have hkd : |k| ≤ |d| + 1 := by
            have : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
            by_contra hgt; push Not at hgt; nlinarith [abs_nonneg d, le_abs_self d]
          have hnB : |2 * n + 1| ≤ 2 * |m| + 2 := by
            have hn_le : |n| ≤ |m| := by
              have h1 := abs_sub m 2
              rw [show |(2 : ℤ)| = 2 by norm_num] at h1
              have : 3 * |n| ≤ |m| + 2 := by
                have h2 : |m - 2| = 3 * |n| := by
                  rw [show m - 2 = 3 * n by omega, abs_mul, show |(3 : ℤ)| = 3 by norm_num]
                linarith
              by_cases h0 : n = 0
              · rw [h0, abs_zero]; exact abs_nonneg m
              · have : 1 ≤ |n| := by
                  rcases lt_or_gt_of_ne h0 with hlt | hgt
                  · rw [abs_of_neg hlt]; omega
                  · rw [abs_of_pos hgt]; omega
                linarith
            have h2 := abs_add_le (2 * n) 1
            rw [abs_mul, show |(2 : ℤ)| = 2 by norm_num, show |(1 : ℤ)| = 1 by norm_num] at h2
            linarith
          have hle : |2 * n + 1 - k| ≤ B := by
            have := abs_sub (2 * n + 1) k
            dsimp only [B]; linarith [abs_nonneg m]
          exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le (2 * n + 1 - k)], by linarith [le_abs_self (2 * n + 1 - k)]⟩
        · intro k1 _ _ k2 _ _ h; omega
        · intro k _ hne
          have hne' : f (2 * n + 1 - k) ≠ 0 := hne
          have hd' : (m - 2 * (2 * n + 1 - k)) * (m - 2 * (2 * n + 1 - k) - 1) / 2 + (2 * n + 1 - k) ^ 2 = d := by
            by_contra h; exact hne' (if_neg h)
          have h2a : 0 ≤ (m - 2 * (2 * n + 1 - k)) * (m - 2 * (2 * n + 1 - k) - 1) / 2 := by
            have := tri_nonneg (m - 2 * (2 * n + 1 - k)); omega
          have hsq : (2 * n + 1 - k) ^ 2 ≤ d := by linarith
          have hkd : |2 * n + 1 - k| ≤ |d| + 1 := by
            have : (2 * n + 1 - k) ^ 2 = |2 * n + 1 - k| * |2 * n + 1 - k| := by rw [sq, abs_mul_abs_self]
            by_contra hgt; push Not at hgt; nlinarith [abs_nonneg d, le_abs_self d]
          refine ⟨2 * n + 1 - k, Finset.mem_Icc.2 ⟨?_, ?_⟩, hne', by ring⟩
          · linarith [neg_abs_le (2 * n + 1 - k), abs_nonneg m]
          · linarith [le_abs_self (2 * n + 1 - k), abs_nonneg m]
        · intro k _ _; rw [hinv, hinv, neg_neg]
      have hneg : ∑ k ∈ Finset.Icc (-B) B, f k = -(∑ k ∈ Finset.Icc (-B) B, f k) := by
        conv_lhs => rw [hsym]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => hinv k
      omega
  exact hRHS.symm
lemma eulerProd_coeff_pent (n : ℕ) :
    PowerSeries.coeff n (eulerProd (K := ℤ)) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if k * (3 * k + 1) / 2 = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0 := by
  have h1 := congrArg (fun f : ThetaSeries ℤ => f.coeff 0 (n : ℤ)) (theta3_one_zero_eq_eulerProd (K := ℤ))
  rw [embedPS_coeff, if_pos ⟨rfl, Int.natCast_nonneg n⟩, Int.toNat_natCast] at h1
  rw [← h1]
  change (theta3Z 0 (1 : ℤˣ) 0).coeff 0 (n : ℤ) = _
  rw [theta3Z_coeff_eq_sum 0 (1 : ℤˣ) 0 0 (n : ℤ) ((n : ℤ) + 2) (by simp)]
  refine Finset.sum_congr rfl fun k _ => by simp [eq_comm]
private lemma eulerProd_dissect5_1 : dissect5 1 (eulerProd (K := ℤ)) = -E5Z := by
  ext n; rw [dissect5_coeff, eulerProd_coeff_pent (5 * n + 1), map_neg, E5Z, psPow_coeff]
  by_cases h5 : 5 ∣ n
  · rcases h5 with ⟨m, rfl⟩
    rw [if_pos (dvd_mul_right 5 m), Nat.mul_div_cancel_left _ (by omega), eulerProd_coeff_pent m, ← Finset.sum_neg_distrib]
    have hcast : ((5 * (5 * m) + 1 : ℕ) : ℤ) = 5 * (5 * (m : ℤ)) + 1 := by push_cast; ring
    rw [hcast]
    refine (Finset.sum_bij_ne_zero (fun r _ _ => -(5 * r + 1)) ?_ ?_ ?_ ?_).symm
    · intro r _ hne
      have hr : r * (3 * r + 1) / 2 = (m : ℤ) := by by_contra h; exact hne (by simp [if_neg h])
      have h2r := two_mul_pent_div r
      have hle : |r| ≤ (m : ℤ) := by
        by_cases hr0 : r = 0
        · rw [hr0, abs_zero]; exact Int.natCast_nonneg m
        · have h1 : 1 ≤ |r| := Int.one_le_abs hr0
          have hsq : r ^ 2 = |r| * |r| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le r, le_abs_self r]
      exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le r, le_abs_self r, Int.natCast_nonneg m],
        by linarith [neg_abs_le r, le_abs_self r, Int.natCast_nonneg m]⟩
    · intro r1 _ _ r2 _ _ h; omega
    · intro k _ hne
      have hk : k * (3 * k + 1) / 2 = 5 * (5 * (m : ℤ)) + 1 := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hkmod : (k + 1) % 5 = 0 := by
        have hrem : (k * (3 * k + 1)) % 5 = 2 := by omega
        have hp := pent_emod5 k
        split_ifs at hp with h1' h2' <;> omega
      set r := -(k + 1) / 5
      have hkr : k = -(5 * r + 1) := by omega
      have hr_eq : r * (3 * r + 1) / 2 = (m : ℤ) := by
        have h2r := two_mul_pent_div r
        have hpoly : (-(5 * r + 1)) * (3 * (-(5 * r + 1)) + 1) = 25 * (r * (3 * r + 1)) + 2 := by ring
        rw [hkr] at hk h2k; linarith
      refine ⟨r, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_, hkr.symm⟩
      · have h2r := two_mul_pent_div r
        have hsq : r ^ 2 = |r| * |r| := by rw [sq, abs_mul_abs_self]
        by_contra hlt; push Not at hlt; nlinarith [neg_abs_le r, le_abs_self r]
      · have h2r := two_mul_pent_div r
        have hsq : r ^ 2 = |r| * |r| := by rw [sq, abs_mul_abs_self]
        by_contra hlt; push Not at hlt; nlinarith [neg_abs_le r, le_abs_self r]
      · rw [if_pos hr_eq]; split_ifs <;> norm_num
    · intro r _ hne
      have hr : r * (3 * r + 1) / 2 = (m : ℤ) := by by_contra h; exact hne (by simp [if_neg h])
      have h2r := two_mul_pent_div r
      have hk : (-(5 * r + 1)) * (3 * (-(5 * r + 1)) + 1) / 2 = 5 * (5 * (m : ℤ)) + 1 := by
        have hpoly : (-(5 * r + 1)) * (3 * (-(5 * r + 1)) + 1) = 25 * (r * (3 * r + 1)) + 2 := by ring
        omega
      rw [if_pos hr, if_pos hk]
      have hev : Even (-(5 * r + 1)) ↔ ¬Even r := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot
          rcases Int.even_or_odd r with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨-(5 * v + 3), by ring⟩
      by_cases hre : Even r
      · rw [if_pos hre, if_neg (mt hev.1 (not_not.2 hre))]
      · rw [if_neg hre, if_pos (hev.2 hre)]; norm_num
  · rw [if_neg h5, neg_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro hk
    have h2k := two_mul_pent_div k
    have hkmod : (k + 1) % 5 = 0 := by
      have hrem : (k * (3 * k + 1)) % 5 = 2 := by omega
      have hp := pent_emod5 k
      split_ifs at hp with h1' h2' <;> omega
    set r := -(k + 1) / 5
    have hkr : k = -(5 * r + 1) := by omega
    have hpoly : (-(5 * r + 1)) * (3 * (-(5 * r + 1)) + 1) = 25 * (r * (3 * r + 1)) + 2 := by ring
    have h2r := two_mul_pent_div r
    have hcast : ((5 * n + 1 : ℕ) : ℤ) = 5 * (n : ℤ) + 1 := by push_cast; ring
    rw [hkr] at hk h2k
    have hdiv5 : (5 : ℤ) ∣ (n : ℤ) := ⟨r * (3 * r + 1) / 2, by linarith⟩
    exact h5 (Int.ofNat_dvd.1 hdiv5)
private lemma eulerProd_dissect5_34 : ∀ r ∈ ({3, 4} : Finset ℕ), dissect5 r (eulerProd (K := ℤ)) = 0 := by
  intro r hr; ext n; rw [dissect5_coeff, eulerProd_coeff_pent (5 * n + r), map_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [if_neg]; intro hk
  have h2k := two_mul_pent_div k
  have hp := pent_emod5 k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> split_ifs at hp with h1' h2' <;> omega
private lemma qpi_eval_mod5 (s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    evalZPS (-1 : ℤˣ) s (substQ5Hom (jTheta (K := ℤ))) *
      evalZPS (-1 : ℤˣ) s (substQ5Hom qpiTheta2) =
    psPow 10 (eulerProd (K := ℤ)) *
      evalZPS (-1 : ℤˣ) s (substQ5Hom qpiRHS) := by
  have hq := congrArg (evalZPS (-1 : ℤˣ) s ∘ substQ5Hom) watson_quintuple_product
  simp only [Function.comp_apply, map_mul] at hq
  have hmin_jT : 0 ≤ (substQ5Hom (jTheta (K := ℤ))).minSlope s :=
    substQ5_jTheta_minSlope_nonneg s hs1 (by omega)
  have hmin_q2 : 0 ≤ (substQ5Hom qpiTheta2).minSlope s := by
    refine minSlope_nonneg_of_forall _ _ fun m n hne => ?_
    change (if (5 : ℤ) ∣ n then qpiTheta2.coeff m (n / 5) else 0) ≠ 0 at hne
    have hd : (5 : ℤ) ∣ n := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne; rcases hd with ⟨d, rfl⟩
    rw [Int.mul_ediv_cancel_left _ (by norm_num)] at hne
    have hc : m % 2 = 0 ∧ d = (m / 2) ^ 2 := by by_contra h; exact hne (if_neg h)
    rcases hc with ⟨hm2, rfl⟩; set k := m / 2
    have hmk : m = 2 * k := by omega
    rw [hmk]
    rcases le_or_gt 0 k with hk | hk
    · nlinarith
    · have : k ≤ -1 := by omega
      nlinarith
  have hmin_e2 : 0 ≤ (substQ5Hom (embedPS (psPow 2 (eulerProd (K := ℤ))))).minSlope s := by
    change 0 ≤ (substQTheta 5 (by omega) (embedPS (psPow 2 (eulerProd (K := ℤ))))).minSlope s
    rw [substQTheta_embedPS, psPow_comp (by omega) (by omega)]
    refine minSlope_nonneg_of_forall _ _ fun m n hne => ?_
    rw [embedPS_coeff] at hne
    by_cases h : m = 0 ∧ 0 ≤ n
    · simp [h.1, h.2]
    · exact absurd (if_neg h) hne
  have hmin_rhs : 0 ≤ (substQ5Hom qpiRHS).minSlope s := by
    refine minSlope_nonneg_of_forall _ _ fun m n hne => ?_
    change (if (5 : ℤ) ∣ n then qpiRHS.coeff m (n / 5) else 0) ≠ 0 at hne
    have hd : (5 : ℤ) ∣ n := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne; rcases hd with ⟨d, rfl⟩
    rw [Int.mul_ediv_cancel_left _ (by norm_num)] at hne
    rw [qpiRHS, sub_coeff, monomial_mul_coeff, one_mul, sub_zero] at hne
    have hor : (theta3Z (-3) (-1 : ℤˣ) 0).coeff m d ≠ 0 ∨ (theta3Z 3 (-1 : ℤˣ) 0).coeff (m - 1) d ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by rw [hall.1, hall.2, sub_self])
    rcases hor with hA | hB
    · rw [theta3Z_coeff_eq_sum (-3) (-1 : ℤˣ) 0 m d (|d| + |m| + 2) (by simp only [abs_zero]; linarith [abs_nonneg m])] at hA
      have hex : ∃ k ∈ Finset.Icc (-(|d| + |m| + 2)) (|d| + |m| + 2),
          m = -3 * k ∧ d = k * (3 * k + 1) / 2 := by
        by_contra hall; push Not at hall; apply hA
        exact Finset.sum_eq_zero fun k hk => by rw [if_neg]; rintro ⟨h1', h2'⟩; exact hall k hk h1' (by simpa using h2')
      rcases hex with ⟨k, _, rfl, rfl⟩
      have h2k := two_mul_pent_div k
      have : 0 ≤ 15 * k ^ 2 + (5 - 6 * s) * k := by
        rcases le_or_gt 0 k with hk | hk
        · by_cases h0' : k = 0
          · rw [h0']; norm_num
          · have : 1 ≤ k := by omega
            nlinarith
        · nlinarith
      linarith
    · rw [theta3Z_coeff_eq_sum 3 (-1 : ℤˣ) 0 (m - 1) d (|d| + |m| + 3) (by simp only [abs_zero]; linarith [abs_nonneg m])] at hB
      have hex : ∃ k ∈ Finset.Icc (-(|d| + |m| + 3)) (|d| + |m| + 3),
          m - 1 = 3 * k ∧ d = k * (3 * k + 1) / 2 := by
        by_contra hall; push Not at hall; apply hB
        exact Finset.sum_eq_zero fun k hk => by rw [if_neg]; rintro ⟨h1', h2'⟩; exact hall k hk h1' (by simpa using h2')
      rcases hex with ⟨k, _, hm1, rfl⟩
      have hm' : m = 3 * k + 1 := by omega
      have h2k := two_mul_pent_div k
      have : 0 ≤ 15 * k ^ 2 + (5 + 6 * s) * k + 2 * s := by
        rcases le_or_gt 0 k with hk | hk
        · nlinarith
        · by_cases hm1' : k = -1
          · rw [hm1']; nlinarith
          · have : k ≤ -2 := by omega
            nlinarith
      rw [hm']; linarith
  rw [evalZPS_mul (-1 : ℤˣ) s hmin_jT hmin_q2, evalZPS_mul (-1 : ℤˣ) s hmin_e2 hmin_rhs] at hq
  have he10 : evalZPS (-1 : ℤˣ) s (substQ5Hom (embedPS (psPow 2 (eulerProd (K := ℤ))))) =
      psPow 10 (eulerProd (K := ℤ)) := by
    change evalZPS (-1 : ℤˣ) s (substQTheta 5 (by omega) (embedPS (psPow 2 (eulerProd (K := ℤ))))) = _
    rw [substQTheta_embedPS, psPow_comp (by omega) (by omega)]
    ext n; rw [evalZPS_coeff, evalZCoeff_embedPS_gen]
  rw [he10] at hq; exact hq
private lemma qpi_q2_prod (s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    evalZPS (-1 : ℤˣ) s (substQ5Hom qpiTheta2) =
      psPow 10 (eulerProd (K := ℤ)) * evalZPS (1 : ℤˣ) (5 - 2 * s) (substQTheta 10 (by omega) (JProd (1 : ℤˣ))) := by
  have hj10 : psPow 10 (eulerProd (K := ℤ)) * evalZPS (1 : ℤˣ) (5 - 2 * s) (substQTheta 10 (by omega) (JProd (1 : ℤˣ))) =
      evalZPS (1 : ℤˣ) (5 - 2 * s) (substQTheta 10 (by omega) (jTheta (K := ℤ))) := by
    have hjtp := congrArg (substQTheta 10 (by omega)) (jacobi_triple_product (1 : ℤˣ) (K := ℤ))
    rw [substQTheta_mul, substQTheta_embedPS, scaleZ_one] at hjtp
    have hmin1 : 0 ≤ (embedPS (psPow 10 (eulerProd (K := ℤ)))).minSlope (5 - 2 * s) := by
      refine minSlope_nonneg_of_forall _ _ fun m n hne => ?_
      rw [embedPS_coeff] at hne; by_cases h : m = 0 ∧ 0 ≤ n
      · simp [h.1, h.2]
      · exact absurd (if_neg h) hne
    have hmin2 : 0 ≤ (substQTheta 10 (by omega) (JProd (1 : ℤˣ))).minSlope (5 - 2 * s) := by
      refine minSlope_nonneg_of_forall _ _ fun m n hne => ?_
      rw [substQTheta_coeff] at hne
      push_cast at hne
      have hd : (10 : ℤ) ∣ n := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨k, rfl⟩
      rw [Int.mul_ediv_cancel_left _ (by norm_num)] at hne
      have h1 := ThetaSeries.minSlope_le (substQ5Hom (JProd (1 : ℤˣ))) 1 (m := m) (n := 5 * k) (by
        change (if (5 : ℤ) ∣ 5 * k then (JProd (1 : ℤˣ)).coeff m ((5 * k) / 5) else 0) ≠ 0
        rw [if_pos (dvd_mul_right 5 k), Int.mul_ediv_cancel_left _ (by norm_num)]; exact hne)
      have h4 := ThetaSeries.minSlope_le (substQ5Hom (JProd (1 : ℤˣ))) 4 (m := m) (n := 5 * k) (by
        change (if (5 : ℤ) ∣ 5 * k then (JProd (1 : ℤˣ)).coeff m ((5 * k) / 5) else 0) ≠ 0
        rw [if_pos (dvd_mul_right 5 k), Int.mul_ediv_cancel_left _ (by norm_num)]; exact hne)
      have h1' := le_trans (substQ5_JProd_minSlope_nonneg (1 : ℤˣ) 1 (by omega) (by omega)) h1
      have h4' := le_trans (substQ5_JProd_minSlope_nonneg (1 : ℤˣ) 4 (by omega) (by omega)) h4
      have hk0 : 0 ≤ k := JProd_support_nonneg (1 : ℤˣ) hne
      have : s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl <;> linarith
    have hev := congrArg (evalZPS (1 : ℤˣ) (5 - 2 * s)) hjtp
    rw [evalZPS_mul (1 : ℤˣ) (5 - 2 * s) hmin1 hmin2] at hev
    have hemb : evalZPS (1 : ℤˣ) (5 - 2 * s) (embedPS (psPow 10 (eulerProd (K := ℤ)))) =
        psPow 10 (eulerProd (K := ℤ)) := by ext n; rw [evalZPS_coeff, evalZCoeff_embedPS_gen]
    rw [hemb] at hev; exact hev
  rw [hj10]
  ext n; rw [evalZPS_coeff, evalZPS_coeff]
  let B : ℤ := (n : ℤ) + 4
  rw [evalZCoeff_eq_sum (-1 : ℤˣ) s (substQ5Hom qpiTheta2) (n : ℤ) ((Finset.Icc (-B) B).image (2 * ·)) (fun m hne => by
    change (if (5 : ℤ) ∣ (n : ℤ) - s * m then qpiTheta2.coeff m (((n : ℤ) - s * m) / 5) else 0) ≠ 0 at hne
    have hd : (5 : ℤ) ∣ (n : ℤ) - s * m := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne
    have hc : m % 2 = 0 ∧ ((n : ℤ) - s * m) / 5 = (m / 2) ^ 2 := by by_contra h; exact hne (if_neg h)
    set k := m / 2; have hmk : m = 2 * k := by omega
    have heq : 5 * k ^ 2 + 2 * s * k = (n : ℤ) := by
      rcases hd with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hc
      rw [hmk] at hq; linarith [hc.2]
    have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
    have hkB : |k| ≤ B := by
      by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
    exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, hmk.symm⟩)]
  rw [evalZCoeff_eq_sum (1 : ℤˣ) (5 - 2 * s) (substQTheta 10 (by omega) (jTheta (K := ℤ))) (n : ℤ) (Finset.Icc (-B) B) (fun k hne => by
    rw [substQTheta_coeff] at hne
    push_cast at hne
    have hd : (10 : ℤ) ∣ (n : ℤ) - (5 - 2 * s) * k := by by_contra h; exact hne (if_neg h)
    rw [if_pos hd] at hne
    have hk : ((n : ℤ) - (5 - 2 * s) * k) / 10 = k * (k - 1) / 2 := by by_contra h; exact hne (by simp [jTheta, h])
    have h2k := two_mul_tri_div k
    have heq : 5 * k ^ 2 - 2 * s * k = (n : ℤ) := by
      rcases hd with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hk; linarith
    have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
    have hkB : |k| ≤ B := by
      by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
    exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩)]
  rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
  refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro a _ b _ h; exact neg_inj.1 h
  · intro k hk; exact ⟨-k, by simp only [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩
  · intro k _
    have h1_sign : ((-1 : ℤˣ) ^ (2 * k) : ℤˣ) = 1 := by
      rw [zpow_mul]; simp
    rw [h1_sign, Units.val_one, mul_one, one_zpow, Units.val_one, mul_one]
    change (if (5 : ℤ) ∣ (n : ℤ) - s * (2 * k) then qpiTheta2.coeff (2 * k) (((n : ℤ) - s * (2 * k)) / 5) else 0) =
      if (10 : ℤ) ∣ (n : ℤ) - (5 - 2 * s) * (-k) then (jTheta (K := ℤ)).coeff (-k) (((n : ℤ) - (5 - 2 * s) * (-k)) / 10) else 0
    have heq_iff : (5 * k ^ 2 + 2 * s * k = (n : ℤ)) ↔
        ((10 : ℤ) ∣ (n : ℤ) - (5 - 2 * s) * (-k) ∧ ((n : ℤ) - (5 - 2 * s) * (-k)) / 10 = (-k) * (-k - 1) / 2) := by
      have h2k := two_mul_tri_div (-k)
      constructor
      · intro hn
        have hsub : (n : ℤ) - (5 - 2 * s) * (-k) = 10 * ((-k) * (-k - 1) / 2) := by linarith
        refine ⟨⟨(-k) * (-k - 1) / 2, hsub⟩, ?_⟩
        rw [hsub, Int.mul_ediv_cancel_left _ (by norm_num)]
      · rintro ⟨⟨q, hq⟩, hq2⟩
        rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hq2; linarith
    by_cases hn : 5 * k ^ 2 + 2 * s * k = (n : ℤ)
    · have h5 : (5 : ℤ) ∣ (n : ℤ) - s * (2 * k) := ⟨k ^ 2, by linarith⟩
      have hR := heq_iff.1 hn
      have hdiv2 : (2 * k) / 2 = k := by omega
      have hdiv5 : ((n : ℤ) - s * (2 * k)) / 5 = k ^ 2 := by
        rw [show (n : ℤ) - s * (2 * k) = 5 * k ^ 2 by linarith, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [if_pos h5, if_pos hR.1, hdiv5]
      simp only [qpiTheta2, Int.mul_emod_right, hdiv2, and_self, ↓reduceIte,
        jTheta, hR.2, even_neg]
    · have hL0 : (if (5 : ℤ) ∣ (n : ℤ) - s * (2 * k) then qpiTheta2.coeff (2 * k) (((n : ℤ) - s * (2 * k)) / 5) else 0) = 0 := by
        split_ifs with h5
        · have hdiv2 : (2 * k) / 2 = k := by omega
          simp only [qpiTheta2, Int.mul_emod_right, hdiv2, true_and]
          rw [if_neg]; intro hsq; apply hn; rcases h5 with ⟨q, hq⟩
          rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hsq; linarith
        · rfl
      have hR0 : (if (10 : ℤ) ∣ (n : ℤ) - (5 - 2 * s) * (-k) then (jTheta (K := ℤ)).coeff (-k) (((n : ℤ) - (5 - 2 * s) * (-k)) / 10) else 0) = 0 := by
        split_ifs with h10
        · simp only [jTheta]; rw [if_neg]; intro hq; exact hn (heq_iff.2 ⟨h10, hq⟩)
        · rfl
      rw [hL0, hR0]
private lemma qpi_prod_merge (s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    evalZPS (-1 : ℤˣ) s (substQ5Hom (JProd (1 : ℤˣ))) *
      evalZPS (1 : ℤˣ) s (substQ5Hom (JProd (1 : ℤˣ))) *
      evalZPS (1 : ℤˣ) (5 - 2 * s) (substQTheta 10 (by omega) (JProd (1 : ℤˣ))) =
    evalZPS (1 : ℤˣ) (if s = 1 then 2 else 1) (substQ5Hom (JProd (1 : ℤˣ))) := by
  ext n
  have htrim : ∀ (k t : ℕ) (c : ℤ), 0 < k → 1 ≤ t → ∀ u M, u ≤ M →
      PowerSeries.coeff u (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) =
      PowerSeries.coeff u (∏ j ∈ Finset.range (u + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) := by
    intro k t c hk ht u M hM; induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub,
        show (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) *
            (PowerSeries.C c * PowerSeries.X ^ (k * (M + 1) + t)) =
          PowerSeries.X ^ (k * (M + 1) + t) * (PowerSeries.C c * ∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.C c * PowerSeries.X ^ (k * j + t))) by ring,
        PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith), sub_zero]; exact ih
  have hJ_trunc : ∀ (k : ℕ) (hk : 0 < k) (a : ℤˣ) (t : ℤ), 1 ≤ t → t < (k : ℤ) → ∀ r ≤ n,
      PowerSeries.coeff r (evalZPS a t (substQTheta k hk (JProd (1 : ℤˣ)))) =
      PowerSeries.coeff r ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (a : ℤ) * PowerSeries.X ^ (k * j + t.toNat))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C ((a⁻¹ : ℤˣ) : ℤ) * PowerSeries.X ^ (k * j + ((k : ℤ) - t).toNat)))) := by
    intro k hk a t ht1 htk r hr
    rw [evalZPS_substQ_JProd_coeff k hk a t ht1 htk r, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : r - i ≤ r := Nat.sub_le r i
    rw [htrim k t.toNat (a : ℤ) hk (by omega) i r hi',
      ← htrim k t.toNat (a : ℤ) hk (by omega) i n (by omega),
      htrim k ((k : ℤ) - t).toNat ((a⁻¹ : ℤˣ) : ℤ) hk (by omega) (r - i) r hj',
      ← htrim k ((k : ℤ) - t).toNat ((a⁻¹ : ℤˣ) : ℤ) hk (by omega) (r - i) n (by omega)]
  have hmul_eq : ∀ f1 g1 f2 g2 : PowerSeries ℤ,
      (∀ r ≤ n, PowerSeries.coeff r f1 = PowerSeries.coeff r f2) →
      (∀ r ≤ n, PowerSeries.coeff r g1 = PowerSeries.coeff r g2) →
      ∀ r ≤ n, PowerSeries.coeff r (f1 * g1) = PowerSeries.coeff r (f2 * g2) := by
    intro f1 g1 f2 g2 hf hg r hr
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hf i (by omega), hg (r - i) (by omega)]
  have hLHS_trunc := hmul_eq _ _ _ _
    (hmul_eq _ _ _ _
      (hJ_trunc 5 (by omega) (-1 : ℤˣ) s hs1 (by omega))
      (hJ_trunc 5 (by omega) (1 : ℤˣ) s hs1 (by omega)))
    (hJ_trunc 10 (by omega) (1 : ℤˣ) (5 - 2 * s) (by omega) (by omega)) n le_rfl
  change PowerSeries.coeff n (evalZPS (-1 : ℤˣ) s (substQTheta 5 (by omega) (JProd (1 : ℤˣ))) *
      evalZPS (1 : ℤˣ) s (substQTheta 5 (by omega) (JProd (1 : ℤˣ))) *
      evalZPS (1 : ℤˣ) (5 - 2 * s) (substQTheta 10 (by omega) (JProd (1 : ℤˣ)))) =
    PowerSeries.coeff n (evalZPS (1 : ℤˣ) (if s = 1 then 2 else 1) (substQTheta 5 (by omega) (JProd (1 : ℤˣ))))
  rw [hLHS_trunc, hJ_trunc 5 (by omega) (1 : ℤˣ) (if s = 1 then 2 else 1) (by split_ifs <;> omega) (by split_ifs <;> omega) n le_rfl]
  have hpair : ∀ (t : ℕ),
      (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + t))) *
      (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (1 : ℤ) * PowerSeries.X ^ (5 * j + t))) =
      ∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 2 * t)) := fun t => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
    have hdiff : (1 + PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ) * (1 - PowerSeries.X ^ (5 * j + t)) =
        1 - (PowerSeries.X ^ (5 * j + t)) ^ 2 := by ring
    rw [hdiff, ← pow_mul, show (5 * j + t) * 2 = 10 * j + 2 * t by omega]
  have hmod10_to_5 : ∀ (a : ℕ), 1 ≤ a → a ≤ 4 → ∀ r ≤ n,
      PowerSeries.coeff r ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + a) : PowerSeries ℤ)) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + (a + 5)) : PowerSeries ℤ))) =
      PowerSeries.coeff r (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + a) : PowerSeries ℤ)) := by
    intro a ha1 ha4 r hr
    have hL : (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + a) : PowerSeries ℤ)) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + (a + 5)) : PowerSeries ℤ)) =
        ∏ j ∈ Finset.range (2 * (n + 1)), (1 - PowerSeries.X ^ (5 * j + a)) := by
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * (n + 1))) (fun j => Even j)
        (fun j => (1 - PowerSeries.X ^ (5 * j + a) : PowerSeries ℤ))
      rw [← hsplit]; congr 1
      · refine Finset.prod_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢; exact ⟨by omega, ⟨j, by omega⟩⟩
        · intro x _ y _ h; omega
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
          rcases hj.2 with ⟨u, rfl⟩; exact ⟨u, Finset.mem_range.2 (by omega), by omega⟩
        · intro j _; congr 2; omega
      · refine Finset.prod_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
          exact ⟨by omega, by rintro ⟨u, hu⟩; omega⟩
        · intro x _ y _ h; omega
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj
          refine ⟨j / 2, Finset.mem_range.2 (by omega), ?_⟩
          have : j % 2 = 1 := by
            by_contra h; apply hj.2; exact ⟨j / 2, by omega⟩
          omega
        · intro j _; congr 2; omega
    rw [hL]
    have hinc : ∀ M, n + 1 ≤ M →
        PowerSeries.coeff r (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (5 * j + a) : PowerSeries ℤ)) =
        PowerSeries.coeff r (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + a) : PowerSeries ℤ)) := by
      intro M hM; induction M, hM using Nat.le_induction with
      | base => rfl
      | succ M hM ih =>
        rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub,
          show (∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (5 * j + a) : PowerSeries ℤ)) * PowerSeries.X ^ (5 * M + a) =
            PowerSeries.X ^ (5 * M + a) * ∏ j ∈ Finset.range M, (1 - PowerSeries.X ^ (5 * j + a) : PowerSeries ℤ) by ring,
          PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]; exact ih
    exact hinc (2 * (n + 1)) (by omega)
  have hs12 : s = 1 ∨ s = 2 := by omega
  rcases hs12 with rfl | rfl
  · simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, map_one, one_mul, ↓reduceIte]
    have hA : ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 1))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 4)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 1))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 4)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 3))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 7)))) =
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 2))) *
         (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 7)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 3))) *
         (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 8)))) := by
      have hp1 := hpair 1; have hp4 := hpair 4
      simp only [map_one, one_mul] at hp1 hp4
      calc _ = ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 1))) *
                (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 1)))) *
               ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 4))) *
                (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 4)))) *
               ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 3))) *
                (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 7)))) := by ring
        _ = _ := by rw [hp1, hp4]; ring
    change PowerSeries.coeff n (((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 1))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 4)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 1))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 4)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 3))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 7))))) =
      PowerSeries.coeff n ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 2))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 3))))
    rw [hA, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hmod10_to_5 2 (by omega) (by omega) i hi',
      hmod10_to_5 3 (by omega) (by omega) (n - i) (by omega)]
  · simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, map_one, one_mul, OfNat.ofNat_ne_one, ↓reduceIte]
    have hA : ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 2))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 3)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 2))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 3)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 1))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 9)))) =
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 1))) *
         (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 6)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 4))) *
         (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 9)))) := by
      have hp2 := hpair 2; have hp3 := hpair 3
      simp only [map_one, one_mul] at hp2 hp3
      calc _ = ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 2))) *
                (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 2)))) *
               ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 3))) *
                (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 3)))) *
               ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 1))) *
                (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 9)))) := by ring
        _ = _ := by rw [hp2, hp3]; ring
    change PowerSeries.coeff n (((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 2))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (-1 : ℤ) * PowerSeries.X ^ (5 * j + 3)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 2))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 3)))) *
        ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 1))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (10 * j + 9))))) =
      PowerSeries.coeff n ((∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 1))) *
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.X ^ (5 * j + 4))))
    rw [hA, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [hmod10_to_5 1 (by omega) (by omega) i hi',
      hmod10_to_5 4 (by omega) (by omega) (n - i) (by omega)]
private lemma qpi_rhs_coeff (s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (n : ℕ) :
    PowerSeries.coeff n (evalZPS (-1 : ℤˣ) s (substQ5Hom qpiRHS)) =
      (∑ k ∈ Finset.Icc (-((n : ℤ) + 3)) ((n : ℤ) + 3),
        if 5 * (k * (3 * k + 1) / 2) - 3 * s * k = (n : ℤ)
        then (if Even k then (1 : ℤ) else -1) else 0) +
      (∑ k ∈ Finset.Icc (-((n : ℤ) + 3)) ((n : ℤ) + 3),
        if 5 * (k * (3 * k + 1) / 2) + s * (3 * k + 1) = (n : ℤ)
        then (if Even k then (1 : ℤ) else -1) else 0) := by
  rw [evalZPS_coeff, qpiRHS, map_sub]
  have hsplit : evalZCoeff (-1 : ℤˣ) s (substQ5Hom (theta3Z (-3) (-1 : ℤˣ) 0) -
        substQ5Hom (monomial 1 0 1 * theta3Z 3 (-1 : ℤˣ) 0)) (n : ℤ) =
      evalZCoeff (-1 : ℤˣ) s (substQ5Hom (theta3Z (-3) (-1 : ℤˣ) 0)) (n : ℤ) -
      evalZCoeff (-1 : ℤˣ) s (substQ5Hom (monomial 1 0 1 * theta3Z 3 (-1 : ℤˣ) 0)) (n : ℤ) :=
    evalZCoeff_sub _ _ _ _ _
  rw [hsplit]
  let I := Finset.Icc (-((n : ℤ) + 3)) ((n : ℤ) + 3)
  have hA : evalZCoeff (-1 : ℤˣ) s (substQ5Hom (theta3Z (-3) (-1 : ℤˣ) 0)) (n : ℤ) =
      ∑ k ∈ I, if 5 * (k * (3 * k + 1) / 2) - 3 * s * k = (n : ℤ)
        then (if Even k then (1 : ℤ) else -1) else 0 := by
    rw [evalZCoeff_eq_sum (-1 : ℤˣ) s _ (n : ℤ) (I.image fun k => -3 * k) (fun m hne => by
      change (if (5 : ℤ) ∣ (n : ℤ) - s * m then (theta3Z (-3) (-1 : ℤˣ) 0).coeff m (((n : ℤ) - s * m) / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ (n : ℤ) - s * m := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne
      rw [theta3Z_coeff_eq_sum (-3) (-1 : ℤˣ) 0 m (((n : ℤ) - s * m) / 5) (|((n : ℤ) - s * m) / 5| + |m| + 2) (by simp only [abs_zero]; linarith [abs_nonneg m])] at hne
      have hex : ∃ k ∈ Finset.Icc (-(|((n : ℤ) - s * m) / 5| + |m| + 2)) (|((n : ℤ) - s * m) / 5| + |m| + 2),
          m = -3 * k ∧ ((n : ℤ) - s * m) / 5 = k * (3 * k + 1) / 2 := by
        by_contra hall; push Not at hall; apply hne
        exact Finset.sum_eq_zero fun k hk => by rw [if_neg]; rintro ⟨h1', h2'⟩; exact hall k hk h1' (by simpa using h2')
      rcases hex with ⟨k, _, rfl, hk⟩
      have heq : 5 * (k * (3 * k + 1) / 2) - 3 * s * k = (n : ℤ) := by
        rcases hd with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hk; linarith
      have h2k := two_mul_pent_div k
      have hkB : |k| ≤ (n : ℤ) + 3 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, rfl⟩)]
    rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (if (5 : ℤ) ∣ (n : ℤ) - s * (-3 * k) then (theta3Z (-3) (-1 : ℤˣ) 0).coeff (-3 * k) (((n : ℤ) - s * (-3 * k)) / 5) else 0) *
      (((-1 : ℤˣ) ^ (-3 * k) : ℤˣ) : ℤ) = _
    have hsign : (((-1 : ℤˣ) ^ (-3 * k) : ℤˣ) : ℤ) = if Even k then 1 else -1 := by
      rw [neg_one_zpow_int]
      have hev : Even (-3 * k) ↔ Even k := by
        constructor <;> rintro ⟨u, hu⟩
        · exact ⟨-u - k, by omega⟩
        · exact ⟨-3 * u, by omega⟩
      by_cases hk : Even k
      · rw [if_pos (hev.2 hk), if_pos hk]
      · rw [if_neg (mt hev.1 hk), if_neg hk]
    have hθ : ∀ d : ℤ, (theta3Z (-3) (-1 : ℤˣ) 0).coeff (-3 * k) d =
        if d = k * (3 * k + 1) / 2 then 1 else 0 := fun d => by
      rw [theta3Z_coeff_eq_sum (-3) (-1 : ℤˣ) 0 (-3 * k) d (|d| + |k| + 3) (by simp only [abs_zero]; linarith [abs_nonneg k])]
      rw [Finset.sum_eq_single k]
      · simp only [zero_mul, add_zero, true_and]
        by_cases hd : d = k * (3 * k + 1) / 2
        · rw [if_pos hd, if_pos hd, neg_one_zpow_int]; by_cases hk : Even k <;> simp [hk]
        · rw [if_neg hd, if_neg hd]
      · intro j _ hne; rw [if_neg]; rintro ⟨h1', _⟩; omega
      · intro hnot; exfalso; apply hnot; exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, abs_nonneg d], by linarith [le_abs_self k, abs_nonneg d]⟩
    by_cases heq : 5 * (k * (3 * k + 1) / 2) - 3 * s * k = (n : ℤ)
    · have hd5 : (5 : ℤ) ∣ (n : ℤ) - s * (-3 * k) := ⟨k * (3 * k + 1) / 2, by linarith⟩
      have hdiv5 : ((n : ℤ) - s * (-3 * k)) / 5 = k * (3 * k + 1) / 2 := by
        rw [show (n : ℤ) - s * (-3 * k) = 5 * (k * (3 * k + 1) / 2) by linarith, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [if_pos hd5, if_pos heq, hθ, if_pos hdiv5, one_mul, hsign]
    · rw [if_neg heq]
      split_ifs with hd5
      · rw [hθ, if_neg (by intro h; apply heq; rcases hd5 with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at h; linarith), zero_mul]
      · simp
  have hB : -evalZCoeff (-1 : ℤˣ) s (substQ5Hom (monomial 1 0 1 * theta3Z 3 (-1 : ℤˣ) 0)) (n : ℤ) =
      ∑ k ∈ I, if 5 * (k * (3 * k + 1) / 2) + s * (3 * k + 1) = (n : ℤ)
        then (if Even k then (1 : ℤ) else -1) else 0 := by
    rw [evalZCoeff_eq_sum (-1 : ℤˣ) s _ (n : ℤ) (I.image fun k => 3 * k + 1) (fun m hne => by
      change (if (5 : ℤ) ∣ (n : ℤ) - s * m then (monomial 1 0 1 * theta3Z 3 (-1 : ℤˣ) 0).coeff m (((n : ℤ) - s * m) / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ (n : ℤ) - s * m := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, monomial_mul_coeff, one_mul, sub_zero] at hne
      rw [theta3Z_coeff_eq_sum 3 (-1 : ℤˣ) 0 (m - 1) (((n : ℤ) - s * m) / 5) (|((n : ℤ) - s * m) / 5| + |m| + 3) (by simp only [abs_zero]; linarith [abs_nonneg m])] at hne
      have hex : ∃ k ∈ Finset.Icc (-(|((n : ℤ) - s * m) / 5| + |m| + 3)) (|((n : ℤ) - s * m) / 5| + |m| + 3),
          m - 1 = 3 * k ∧ ((n : ℤ) - s * m) / 5 = k * (3 * k + 1) / 2 := by
        by_contra hall; push Not at hall; apply hne
        exact Finset.sum_eq_zero fun k hk => by rw [if_neg]; rintro ⟨h1', h2'⟩; exact hall k hk h1' (by simpa using h2')
      rcases hex with ⟨k, _, hm1, hk⟩
      have hm' : m = 3 * k + 1 := by omega
      have heq : 5 * (k * (3 * k + 1) / 2) + s * (3 * k + 1) = (n : ℤ) := by
        rcases hd with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hk; rw [hm'] at hq; linarith
      have h2k := two_mul_pent_div k
      have hkB : |k| ≤ (n : ℤ) + 3 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, hm'.symm⟩)]
    rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change -((if (5 : ℤ) ∣ (n : ℤ) - s * (3 * k + 1) then (monomial 1 0 1 * theta3Z 3 (-1 : ℤˣ) 0).coeff (3 * k + 1) (((n : ℤ) - s * (3 * k + 1)) / 5) else 0) *
      (((-1 : ℤˣ) ^ (3 * k + 1) : ℤˣ) : ℤ)) = _
    have hsign : -((((-1 : ℤˣ) ^ (3 * k + 1) : ℤˣ) : ℤ)) = if Even k then 1 else -1 := by
      rw [neg_one_zpow_int]
      have hev : Even (3 * k + 1) ↔ ¬Even k := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot; rcases Int.even_or_odd k with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨3 * v + 2, by ring⟩
      by_cases hk : Even k
      · rw [if_neg (mt hev.1 (not_not.2 hk)), if_pos hk]; norm_num
      · rw [if_pos (hev.2 hk), if_neg hk]
    have hθ : ∀ d : ℤ, (monomial 1 0 1 * theta3Z 3 (-1 : ℤˣ) 0).coeff (3 * k + 1) d =
        if d = k * (3 * k + 1) / 2 then 1 else 0 := fun d => by
      rw [monomial_mul_coeff, one_mul, sub_zero, show 3 * k + 1 - 1 = 3 * k by ring]
      rw [theta3Z_coeff_eq_sum 3 (-1 : ℤˣ) 0 (3 * k) d (|d| + |k| + 3) (by simp only [abs_zero]; linarith [abs_nonneg k])]
      rw [Finset.sum_eq_single k]
      · simp only [zero_mul, add_zero, true_and]
        by_cases hd : d = k * (3 * k + 1) / 2
        · rw [if_pos hd, if_pos hd, neg_one_zpow_int]; by_cases hk : Even k <;> simp [hk]
        · rw [if_neg hd, if_neg hd]
      · intro j _ hne; rw [if_neg]; rintro ⟨h1', _⟩; omega
      · intro hnot; exfalso; apply hnot; exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, abs_nonneg d], by linarith [le_abs_self k, abs_nonneg d]⟩
    by_cases heq : 5 * (k * (3 * k + 1) / 2) + s * (3 * k + 1) = (n : ℤ)
    · have hd5 : (5 : ℤ) ∣ (n : ℤ) - s * (3 * k + 1) := ⟨k * (3 * k + 1) / 2, by linarith⟩
      have hdiv5 : ((n : ℤ) - s * (3 * k + 1)) / 5 = k * (3 * k + 1) / 2 := by
        rw [show (n : ℤ) - s * (3 * k + 1) = 5 * (k * (3 * k + 1) / 2) by linarith, Int.mul_ediv_cancel_left _ (by norm_num)]
      rw [if_pos hd5, if_pos heq, hθ, if_pos hdiv5, one_mul, hsign]
    · rw [if_neg heq]
      split_ifs with hd5
      · rw [hθ, if_neg (by intro h; apply heq; rcases hd5 with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at h; linarith), zero_mul, neg_zero]
      · simp
  rw [sub_eq_add_neg, hA, hB]
private lemma qpi_rhs_0 : evalZPS (-1 : ℤˣ) 1 (substQ5Hom qpiRHS) = dissect5 0 (eulerProd (K := ℤ)) := by
  ext n; rw [qpi_rhs_coeff 1 (by omega) (by omega) n, dissect5_coeff, add_zero, eulerProd_coeff_pent (5 * n)]
  have hcast0 : ((5 * n : ℕ) : ℤ) = 5 * (n : ℤ) := by push_cast; rfl
  rw [hcast0]
  let J := Finset.Icc (-((5 * n : ℤ) + 2)) ((5 * n : ℤ) + 2)
  have hpart : ∑ r ∈ J, (if r * (3 * r + 1) / 2 = (5 * n : ℤ) then (if Even r then (1 : ℤ) else -1) else 0) =
      (∑ r ∈ J.filter (fun r => r % 5 = 0), if r * (3 * r + 1) / 2 = (5 * n : ℤ) then (if Even r then (1 : ℤ) else -1) else 0) +
      (∑ r ∈ J.filter (fun r => r % 5 = 3), if r * (3 * r + 1) / 2 = (5 * n : ℤ) then (if Even r then (1 : ℤ) else -1) else 0) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
    symm; refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    intro r hr hnot; rw [if_neg]; intro heq
    have h2r := two_mul_pent_div r
    have hp := pent_emod5 r
    have hrem : (r * (3 * r + 1)) % 5 = 0 := by omega
    have hor : r % 5 = 0 ∨ r % 5 = 3 := by split_ifs at hp with h1' h2' <;> omega
    rcases hor with h | h
    · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hr, h⟩))
    · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, h⟩))
  rw [hpart]; congr 1
  · refine Finset.sum_bij_ne_zero (fun k _ _ => -5 * k) ?_ ?_ ?_ ?_
    · intro k _ hne
      have hk : 5 * (k * (3 * k + 1) / 2) - 3 * 1 * k = (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 : 1 ≤ |k| := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro r hr hne
      have hr0 : r % 5 = 0 := (Finset.mem_filter.1 hr).2
      have hreq : r * (3 * r + 1) / 2 = (5 * n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2r := two_mul_pent_div r
      set k := -r / 5; have hrk : r = -5 * k := by omega
      have h2k := two_mul_pent_div k
      have hkeq : 5 * (k * (3 * k + 1) / 2) - 3 * 1 * k = (n : ℤ) := by
        have : (-5 * k) * (3 * (-5 * k) + 1) = 5 * (5 * (k * (3 * k + 1)) - 6 * k) := by ring
        rw [hrk] at hreq h2r; linarith
      have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
      have hle : |k| ≤ (n : ℤ) + 3 := by by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hrk.symm⟩
      rw [if_pos hkeq]; split_ifs <;> norm_num
    · intro k _ hne
      have hk : 5 * (k * (3 * k + 1) / 2) - 3 * 1 * k = (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hr : (-5 * k) * (3 * (-5 * k) + 1) / 2 = (5 * n : ℤ) := by
        have : (-5 * k) * (3 * (-5 * k) + 1) = 5 * (5 * (k * (3 * k + 1)) - 6 * k) := by ring
        omega
      rw [if_pos hk, if_pos hr]
      have hev : Even (-5 * k) ↔ Even k := by
        constructor <;> rintro ⟨u, hu⟩
        · exact ⟨-u - 2 * k, by omega⟩
        · exact ⟨-5 * u, by omega⟩
      by_cases hke : Even k
      · rw [if_pos hke, if_pos (hev.2 hke)]
      · rw [if_neg hke, if_neg (mt hev.1 hke)]
  · refine Finset.sum_bij_ne_zero (fun k _ _ => -(5 * k + 2)) ?_ ?_ ?_ ?_
    · intro k _ hne
      have hk : 5 * (k * (3 * k + 1) / 2) + 1 * (3 * k + 1) = (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 : 1 ≤ |k| := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro r hr hne
      have hr3 : r % 5 = 3 := (Finset.mem_filter.1 hr).2
      have hreq : r * (3 * r + 1) / 2 = (5 * n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2r := two_mul_pent_div r
      set k := -(r + 2) / 5; have hrk : r = -(5 * k + 2) := by omega
      have h2k := two_mul_pent_div k
      have hkeq : 5 * (k * (3 * k + 1) / 2) + 1 * (3 * k + 1) = (n : ℤ) := by
        have : (-(5 * k + 2)) * (3 * (-(5 * k + 2)) + 1) = 5 * (5 * (k * (3 * k + 1)) + 2 * (3 * k + 1)) := by ring
        rw [hrk] at hreq h2r; linarith
      have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
      have hle : |k| ≤ (n : ℤ) + 3 := by by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hrk.symm⟩
      rw [if_pos hkeq]; split_ifs <;> norm_num
    · intro k _ hne
      have hk : 5 * (k * (3 * k + 1) / 2) + 1 * (3 * k + 1) = (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hr : (-(5 * k + 2)) * (3 * (-(5 * k + 2)) + 1) / 2 = (5 * n : ℤ) := by
        have : (-(5 * k + 2)) * (3 * (-(5 * k + 2)) + 1) = 5 * (5 * (k * (3 * k + 1)) + 2 * (3 * k + 1)) := by ring
        omega
      rw [if_pos hk, if_pos hr]
      have hev : Even (-(5 * k + 2)) ↔ Even k := by
        constructor <;> rintro ⟨u, hu⟩
        · exact ⟨-u - 2 * k - 1, by omega⟩
        · exact ⟨-5 * u - 1, by omega⟩
      by_cases hke : Even k
      · rw [if_pos hke, if_pos (hev.2 hke)]
      · rw [if_neg hke, if_neg (mt hev.1 hke)]
private lemma qpi_rhs_2 : evalZPS (-1 : ℤˣ) 2 (substQ5Hom qpiRHS) = -dissect5 2 (eulerProd (K := ℤ)) := by
  ext n; rw [qpi_rhs_coeff 2 (by omega) (by omega) n, map_neg, dissect5_coeff, eulerProd_coeff_pent (5 * n + 2)]
  have hcast2 : ((5 * n + 2 : ℕ) : ℤ) = 5 * (n : ℤ) + 2 := by push_cast; rfl
  rw [hcast2]
  let J := Finset.Icc (-((5 * n + 2 : ℤ) + 2)) ((5 * n + 2 : ℤ) + 2)
  have hpart : -(∑ r ∈ J, if r * (3 * r + 1) / 2 = (5 * n + 2 : ℤ) then (if Even r then (1 : ℤ) else -1) else 0) =
      (∑ r ∈ J.filter (fun r => r % 5 = 1), -(if r * (3 * r + 1) / 2 = (5 * n + 2 : ℤ) then (if Even r then (1 : ℤ) else -1) else 0)) +
      (∑ r ∈ J.filter (fun r => r % 5 = 2), -(if r * (3 * r + 1) / 2 = (5 * n + 2 : ℤ) then (if Even r then (1 : ℤ) else -1) else 0)) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega), Finset.sum_neg_distrib]
    congr 1; symm
    refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    intro r hr hnot; rw [if_neg]; intro heq
    have h2r := two_mul_pent_div r
    have hp := pent_emod5 r
    have hrem : (r * (3 * r + 1)) % 5 = 4 := by omega
    have hor : r % 5 = 1 ∨ r % 5 = 2 := by split_ifs at hp with h1' h2' <;> omega
    rcases hor with h | h
    · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hr, h⟩))
    · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, h⟩))
  rw [hpart]; congr 1
  · refine Finset.sum_bij_ne_zero (fun k _ _ => -5 * k + 1) ?_ ?_ ?_ ?_
    · intro k _ hne
      have hk : 5 * (k * (3 * k + 1) / 2) - 3 * 2 * k = (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 : 1 ≤ |k| := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro r hr hne
      have hr1 : r % 5 = 1 := (Finset.mem_filter.1 hr).2
      have hreq : r * (3 * r + 1) / 2 = (5 * n + 2 : ℤ) := by by_contra h; exact hne (by simp [if_neg h])
      have h2r := two_mul_pent_div r
      set k := -(r - 1) / 5; have hrk : r = -5 * k + 1 := by omega
      have h2k := two_mul_pent_div k
      have hkeq : 5 * (k * (3 * k + 1) / 2) - 3 * 2 * k = (n : ℤ) := by
        have : (-5 * k + 1) * (3 * (-5 * k + 1) + 1) = 4 + 5 * (5 * (k * (3 * k + 1)) - 12 * k) := by ring
        rw [hrk] at hreq h2r; linarith
      have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
      have hle : |k| ≤ (n : ℤ) + 3 := by by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hrk.symm⟩
      rw [if_pos hkeq]; split_ifs <;> norm_num
    · intro k _ hne
      have hk : 5 * (k * (3 * k + 1) / 2) - 3 * 2 * k = (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hr : (-5 * k + 1) * (3 * (-5 * k + 1) + 1) / 2 = (5 * n + 2 : ℤ) := by
        have : (-5 * k + 1) * (3 * (-5 * k + 1) + 1) = 4 + 5 * (5 * (k * (3 * k + 1)) - 12 * k) := by ring
        omega
      rw [if_pos hk, if_pos hr]
      have hev : Even (-5 * k + 1) ↔ ¬Even k := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot; rcases Int.even_or_odd k with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨-5 * v - 2, by ring⟩
      by_cases hke : Even k
      · rw [if_pos hke, if_neg (mt hev.1 (not_not.2 hke))]; norm_num
      · rw [if_neg hke, if_pos (hev.2 hke)]
  · refine Finset.sum_bij_ne_zero (fun k _ _ => -(5 * k + 3)) ?_ ?_ ?_ ?_
    · intro k _ hne
      have hk : 5 * (k * (3 * k + 1) / 2) + 2 * (3 * k + 1) = (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · by_cases hk1 : k = -1
          · rw [hk1] at hk h2k ⊢; norm_num at hk ⊢; omega
          · have h2 : 2 ≤ |k| ∨ k = 1 := by
              rcases lt_or_gt_of_ne hk0 with hlt | hgt
              · left; rw [abs_of_neg hlt]; omega
              · by_cases h1 : k = 1
                · right; exact h1
                · left; rw [abs_of_pos hgt]; omega
            rcases h2 with h2 | rfl
            · have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
              nlinarith [neg_abs_le k, le_abs_self k]
            · norm_num at hk ⊢; omega
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro r hr hne
      have hr2 : r % 5 = 2 := (Finset.mem_filter.1 hr).2
      have hreq : r * (3 * r + 1) / 2 = (5 * n + 2 : ℤ) := by by_contra h; exact hne (by simp [if_neg h])
      have h2r := two_mul_pent_div r
      set k := -(r + 3) / 5; have hrk : r = -(5 * k + 3) := by omega
      have h2k := two_mul_pent_div k
      have hkeq : 5 * (k * (3 * k + 1) / 2) + 2 * (3 * k + 1) = (n : ℤ) := by
        have : (-(5 * k + 3)) * (3 * (-(5 * k + 3)) + 1) = 4 + 5 * (5 * (k * (3 * k + 1)) + 4 * (3 * k + 1)) := by ring
        rw [hrk] at hreq h2r; linarith
      have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
      have hle : |k| ≤ (n : ℤ) + 3 := by by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hrk.symm⟩
      rw [if_pos hkeq]; split_ifs <;> norm_num
    · intro k _ hne
      have hk : 5 * (k * (3 * k + 1) / 2) + 2 * (3 * k + 1) = (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2k := two_mul_pent_div k
      have hr : (-(5 * k + 3)) * (3 * (-(5 * k + 3)) + 1) / 2 = (5 * n + 2 : ℤ) := by
        have : (-(5 * k + 3)) * (3 * (-(5 * k + 3)) + 1) = 4 + 5 * (5 * (k * (3 * k + 1)) + 4 * (3 * k + 1)) := by ring
        omega
      rw [if_pos hk, if_pos hr]
      have hev : Even (-(5 * k + 3)) ↔ ¬Even k := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot; rcases Int.even_or_odd k with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨-5 * v - 4, by ring⟩
      by_cases hke : Even k
      · rw [if_pos hke, if_neg (mt hev.1 (not_not.2 hke))]; norm_num
      · rw [if_neg hke, if_pos (hev.2 hke)]
theorem eulerProd_dissect5 :
    P1Z * dissect5 0 (eulerProd (K := ℤ)) = E5Z * P2Z ∧
    dissect5 1 (eulerProd (K := ℤ)) = -E5Z ∧
    P2Z * dissect5 2 (eulerProd (K := ℤ)) = -(E5Z * P1Z) ∧
    dissect5 3 (eulerProd (K := ℤ)) = 0 ∧
    dissect5 4 (eulerProd (K := ℤ)) = 0 := by
  have hE10_u : IsUnit (psPow 10 (eulerProd (K := ℤ))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, psPow_coeff, if_pos (dvd_zero 10),
        Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff, eulerProd_constantCoeff]; exact isUnit_one)
  have h0 : P1Z * dissect5 0 (eulerProd (K := ℤ)) = E5Z * P2Z := by
    have hmain := qpi_eval_mod5 1 (by omega) (by omega)
    rw [qpi_q2_prod 1 (by omega) (by omega), qpi_rhs_0,
      ← substQ5_jTheta_eval_eq (-1 : ℤˣ) 1 (by omega) (by omega)] at hmain
    have hm := congrArg (P1Z * ·) hmain
    have hL : P1Z * (E5Z * evalZPS (-1 : ℤˣ) 1 (substQ5Hom (JProd (1 : ℤˣ))) *
        (psPow 10 (eulerProd (K := ℤ)) * evalZPS (1 : ℤˣ) (5 - 2 * 1) (substQTheta 10 (by omega) (JProd (1 : ℤˣ))))) =
        psPow 10 (eulerProd (K := ℤ)) * (E5Z * (evalZPS (-1 : ℤˣ) 1 (substQ5Hom (JProd (1 : ℤˣ))) * P1Z *
          evalZPS (1 : ℤˣ) (5 - 2 * 1) (substQTheta 10 (by omega) (JProd (1 : ℤˣ))))) := by ring
    rw [hL, show P1Z = evalZPS (1 : ℤˣ) 1 (substQ5Hom (JProd (1 : ℤˣ))) from rfl,
      qpi_prod_merge 1 (by omega) (by omega)] at hm
    simp only [↓reduceIte] at hm
    have hR' : evalZPS (1 : ℤˣ) 1 (substQ5Hom (JProd (1 : ℤˣ))) *
        (psPow 10 (eulerProd (K := ℤ)) * dissect5 0 (eulerProd (K := ℤ))) =
        psPow 10 (eulerProd (K := ℤ)) * (P1Z * dissect5 0 (eulerProd (K := ℤ))) := by
      change P1Z * _ = _; ring
    rw [hR'] at hm
    exact (hE10_u.mul_left_cancel hm).symm
  have h2 : P2Z * dissect5 2 (eulerProd (K := ℤ)) = -(E5Z * P1Z) := by
    have hmain := qpi_eval_mod5 2 (by omega) (by omega)
    rw [qpi_q2_prod 2 (by omega) (by omega), qpi_rhs_2,
      ← substQ5_jTheta_eval_eq (-1 : ℤˣ) 2 (by omega) (by omega)] at hmain
    have hm := congrArg (P2Z * ·) hmain
    have hL : P2Z * (E5Z * evalZPS (-1 : ℤˣ) 2 (substQ5Hom (JProd (1 : ℤˣ))) *
        (psPow 10 (eulerProd (K := ℤ)) * evalZPS (1 : ℤˣ) (5 - 2 * 2) (substQTheta 10 (by omega) (JProd (1 : ℤˣ))))) =
        psPow 10 (eulerProd (K := ℤ)) * (E5Z * (evalZPS (-1 : ℤˣ) 2 (substQ5Hom (JProd (1 : ℤˣ))) * P2Z *
          evalZPS (1 : ℤˣ) (5 - 2 * 2) (substQTheta 10 (by omega) (JProd (1 : ℤˣ))))) := by ring
    rw [hL, show P2Z = evalZPS (1 : ℤˣ) 2 (substQ5Hom (JProd (1 : ℤˣ))) from rfl,
      qpi_prod_merge 2 (by omega) (by omega)] at hm
    simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hm
    have hR' : evalZPS (1 : ℤˣ) 2 (substQ5Hom (JProd (1 : ℤˣ))) *
        (psPow 10 (eulerProd (K := ℤ)) * -dissect5 2 (eulerProd (K := ℤ))) =
        psPow 10 (eulerProd (K := ℤ)) * -(P2Z * dissect5 2 (eulerProd (K := ℤ))) := by
      change P2Z * _ = _; ring
    rw [hR'] at hm
    have hneg := hE10_u.mul_left_cancel hm
    change E5Z * P1Z = -(P2Z * dissect5 2 (eulerProd (K := ℤ))) at hneg
    linear_combination hneg
  exact ⟨h0, eulerProd_dissect5_1, h2, eulerProd_dissect5_34 3 (by simp), eulerProd_dissect5_34 4 (by simp)⟩
end Mod5Products


lemma eu_pent_eq_eulerProd :
    (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
    eulerProd (K := ℤ) := by
  ext n; rw [PowerSeries.coeff_mk, eulerProd_coeff_pent n]
  have h2 : ∀ k : ℤ, 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := fun k => by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have : (t + t) * (3 * (t + t) + 1) = 2 * (t * (3 * (t + t) + 1)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    · have : (2 * t + 1) * (3 * (2 * t + 1) + 1) = 2 * ((2 * t + 1) * (3 * t + 2)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  have hsub : ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      (if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
    ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
      (if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hnot => ?_
    rw [if_neg]; intro hk
    apply hnot; refine Finset.mem_Icc.2 ?_
    have hsq : k * (3 * k - 1) = 3 * |k| * |k| - k := by
      have : 3 * k * k = 3 * |k| * |k| := by rw [mul_assoc, ← abs_mul_abs_self k, mul_assoc]
      linarith [show k * (3 * k - 1) = 3 * k * k - k by ring]
    have hle : |k| ≤ (n : ℤ) + 1 := by
      by_contra hgt; push Not at hgt; nlinarith [le_abs_self k, neg_abs_le k]
    have hab := abs_le.1 hle; exact ⟨by linarith, by linarith⟩
  rw [hsub]
  refine Finset.sum_bij (fun k _ => -k)
    (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h => by omega)
    (fun k hk => ⟨-k, by simp only [Finset.mem_Icc] at hk ⊢; omega, neg_neg k⟩) ?_
  intro k _
  have hiff : k * (3 * k - 1) = 2 * (n : ℤ) ↔ (-k) * (3 * (-k) + 1) / 2 = (n : ℤ) := by
    have hk := h2 (-k); have hp : (-k) * (3 * (-k) + 1) = k * (3 * k - 1) := by ring
    omega
  by_cases h : k * (3 * k - 1) = 2 * (n : ℤ)
  · rw [if_pos h, if_pos (hiff.1 h)]; simp [even_neg]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

lemma J_eq_E5Z_mul_PZ (s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
      if 5 * (k * (k - 1) / 2) + s * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
    evalZPS (1 : ℤˣ) s (substQ5Hom (jTheta (K := ℤ))) := by
  ext n; rw [PowerSeries.coeff_mk, evalZPS_substQ5_jTheta_coeff 1 s hs1 (by omega) n]
  simp only [one_zpow, Units.val_one, mul_one]
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hnot => ?_
  rw [if_neg]; intro hk
  apply hnot; refine Finset.mem_Icc.2 ?_
  have h2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have : (t + t) * (t + t - 1) = 2 * (t * (t + t - 1)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
    · have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  constructor <;> nlinarith

end LeafMod5Base

theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H2_R1.H1 := by
  dsimp only [OMA.R_arxiv_2005_01272_R2_H2_R1.H1]
  have heu : (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
      LeafMod5Base.eulerProd (K := ℤ) := LeafMod5Base.eu_pent_eq_eulerProd
  have hE5 : (PowerSeries.mk fun n => if 5 ∣ n then PowerSeries.coeff (n / 5) LeafMod5Base.eulerProd else 0) =
      LeafMod5Base.E5Z := by
    ext n; rw [PowerSeries.coeff_mk, LeafMod5Base.E5Z, LeafMod5Base.psPow_coeff]
  have hJ1 : (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
      if 5 * (k * (k - 1) / 2) + k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
      LeafMod5Base.E5Z * LeafMod5Base.P1Z := by
    rw [LeafMod5Base.E5Z_mul_P1Z_eq, ← LeafMod5Base.J_eq_E5Z_mul_PZ 1 (by omega) (by omega)]
    ext n; simp only [PowerSeries.coeff_mk, one_mul]
  have hJ2 : (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
      if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
      LeafMod5Base.E5Z * LeafMod5Base.P2Z := by
    rw [LeafMod5Base.E5Z_mul_P2Z_eq]; exact LeafMod5Base.J_eq_E5Z_mul_PZ 2 (by omega) (by omega)
  have hP1 : Ring.inverse LeafMod5Base.E5Z * (LeafMod5Base.E5Z * LeafMod5Base.P1Z) = LeafMod5Base.P1Z := by
    rw [← mul_assoc, Ring.inverse_mul_cancel _ LeafMod5Base.E5Z_isUnit, one_mul]
  have hP2 : Ring.inverse LeafMod5Base.E5Z * (LeafMod5Base.E5Z * LeafMod5Base.P2Z) = LeafMod5Base.P2Z := by
    rw [← mul_assoc, Ring.inverse_mul_cancel _ LeafMod5Base.E5Z_isUnit, one_mul]
  simp only [heu]
  simp only [hE5, hJ1, hJ2]
  simp only [hP1, hP2]
  obtain ⟨h0, h1, h2, h3, h4⟩ := LeafMod5Base.eulerProd_dissect5
  exact ⟨LeafMod5Base.E5Z_mul_P1Z_mul_P2Z, h0, h1, h2, h3, h4⟩
