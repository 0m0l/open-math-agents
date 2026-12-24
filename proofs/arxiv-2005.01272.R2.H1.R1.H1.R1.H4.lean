import OMAReductions.R_arxiv_2005_01272_R2_H1_R1_H1_R1

namespace LeafAgH0R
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

open ThetaSeries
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
lemma deltaQ_coeff (f : ThetaSeries K) (m n : ℤ) :
    (deltaQ f).coeff m n = (n : K) * f.coeff m n := rfl
lemma deltaZ_add (f g : ThetaSeries K) : deltaZ (f + g) = deltaZ f + deltaZ g := by
  apply eq_iff; intro m n; simp only [deltaZ_coeff, add_coeff]; ring
lemma deltaZ_sub (f g : ThetaSeries K) : deltaZ (f - g) = deltaZ f - deltaZ g := by
  apply eq_iff; intro m n; simp only [deltaZ_coeff, sub_coeff]; ring
lemma deltaZ_neg (f : ThetaSeries K) : deltaZ (-f) = -deltaZ f := by
  apply eq_iff; intro m n; simp only [deltaZ_coeff, neg_coeff]; ring
lemma deltaZ_monomial (a b : ℤ) (c : K) :
    deltaZ (monomial a b c) = monomial a b ((a : K) * c) := by
  classical
  apply eq_iff; intro m n
  simp only [deltaZ_coeff, monomial]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rfl
  · simp
lemma deltaZ_mul (f g : ThetaSeries K) : deltaZ (f * g) = deltaZ f * g + f * deltaZ g := by
  classical
  apply eq_iff; intro m n
  let S := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  have hmem : ∀ (u v : ThetaSeries K),
      (∀ a b, u.coeff a b ≠ 0 → f.coeff a b ≠ 0) →
      (∀ a b, v.coeff a b ≠ 0 → g.coeff a b ≠ 0) →
      ∀ p : ℤ × ℤ, u.coeff p.1 p.2 ≠ 0 → v.coeff (m - p.1) (n - p.2) ≠ 0 → p ∈ S := by
    intro u v hu hv p hp hq
    have hbg := g.minSlope_le 0 (hv _ _ hq); simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hu _ _ hp⟩
  have h1 := mul_coeff_eq_sum f g m n S (hmem f g (fun _ _ h => h) (fun _ _ h => h))
  have h2 := mul_coeff_eq_sum (deltaZ f) g m n S
    (hmem (deltaZ f) g (fun _ _ h h0 => h (by simp [deltaZ_coeff, h0])) (fun _ _ h => h))
  have h3 := mul_coeff_eq_sum f (deltaZ g) m n S
    (hmem f (deltaZ g) (fun _ _ h => h) (fun _ _ h h0 => h (by simp [deltaZ_coeff, h0])))
  change (m : K) * (mul f g).coeff m n = (mul (deltaZ f) g).coeff m n + (mul f (deltaZ g)).coeff m n
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [deltaZ_coeff, Int.cast_sub]
  ring
lemma deltaQ_add (f g : ThetaSeries K) : deltaQ (f + g) = deltaQ f + deltaQ g := by
  apply eq_iff; intro m n; simp only [deltaQ_coeff, add_coeff]; ring
lemma deltaQ_sub (f g : ThetaSeries K) : deltaQ (f - g) = deltaQ f - deltaQ g := by
  apply eq_iff; intro m n; simp only [deltaQ_coeff, sub_coeff]; ring
lemma deltaQ_neg (f : ThetaSeries K) : deltaQ (-f) = -deltaQ f := by
  apply eq_iff; intro m n; simp only [deltaQ_coeff, neg_coeff]; ring
lemma deltaQ_mul (f g : ThetaSeries K) : deltaQ (f * g) = deltaQ f * g + f * deltaQ g := by
  classical
  apply eq_iff; intro m n
  let S := (f.finite_below 0 (n - g.minSlope 0)).toFinset
  have hmem : ∀ (u v : ThetaSeries K),
      (∀ a b, u.coeff a b ≠ 0 → f.coeff a b ≠ 0) →
      (∀ a b, v.coeff a b ≠ 0 → g.coeff a b ≠ 0) →
      ∀ p : ℤ × ℤ, u.coeff p.1 p.2 ≠ 0 → v.coeff (m - p.1) (n - p.2) ≠ 0 → p ∈ S := by
    intro u v hu hv p hp hq
    have hbg := g.minSlope_le 0 (hv _ _ hq); simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hu _ _ hp⟩
  have h1 := mul_coeff_eq_sum f g m n S (hmem f g (fun _ _ h => h) (fun _ _ h => h))
  have h2 := mul_coeff_eq_sum (deltaQ f) g m n S
    (hmem (deltaQ f) g (fun _ _ h h0 => h (by simp [deltaQ_coeff, h0])) (fun _ _ h => h))
  have h3 := mul_coeff_eq_sum f (deltaQ g) m n S
    (hmem f (deltaQ g) (fun _ _ h => h) (fun _ _ h h0 => h (by simp [deltaQ_coeff, h0])))
  change (n : K) * (mul f g).coeff m n = (mul (deltaQ f) g).coeff m n + (mul f (deltaQ g)).coeff m n
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [deltaQ_coeff, Int.cast_sub]
  ring
lemma deltaZ_shiftZ (k : ℤ) (f : ThetaSeries K) :
    deltaZ (shiftZ k f) = shiftZ k (deltaZ f) := by
  apply eq_iff; intro m n; rfl
lemma deltaZ_scaleZ (c : Kˣ) (f : ThetaSeries K) :
    deltaZ (scaleZ c f) = scaleZ c (deltaZ f) := by
  apply eq_iff; intro m n; simp [deltaZ_coeff, scaleZ_coeff]; ring
lemma deltaZ_embedPS (a : PowerSeries K) : deltaZ (embedPS a) = 0 := by
  classical
  apply eq_iff; intro m n
  simp only [deltaZ_coeff, embedPS_coeff]
  change (m : K) * (if m = 0 ∧ 0 ≤ n then PowerSeries.coeff n.toNat a else 0) = 0
  split_ifs with h
  · simp [h.1]
  · simp
theorem jTheta_heat :
    (2 : ThetaSeries K) * deltaQ (jTheta (K := K)) =
      deltaZ (deltaZ (jTheta (K := K))) - deltaZ (jTheta (K := K)) := by
  classical
  apply eq_iff; intro m n
  have htwo : ((2 : ThetaSeries K) * deltaQ (jTheta (K := K))).coeff m n =
      (2 : K) * ((n : K) * (jTheta (K := K)).coeff m n) := by
    rw [two_mul, add_coeff, deltaQ_coeff]; ring
  rw [htwo, sub_coeff, deltaZ_coeff, deltaZ_coeff]
  by_cases h : n = m * (m - 1) / 2
  · have h2 : 2 * n = m * (m - 1) := by
      rcases tri_even_dvd m with ⟨t, ht⟩
      rw [h, ht, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    have h2K : (2 : K) * (n : K) = (m : K) * ((m : K) - 1) := by
      have h' := congrArg (Int.cast (R := K)) h2
      push_cast at h'
      exact h'
    calc (2 : K) * ((n : K) * (jTheta (K := K)).coeff m n)
        = ((2 : K) * (n : K)) * (jTheta (K := K)).coeff m n := by ring
      _ = ((m : K) * ((m : K) - 1)) * (jTheta (K := K)).coeff m n := by rw [h2K]
      _ = _ := by ring
  · have h0 : (jTheta (K := K)).coeff m n = 0 := by
      change (if n = m * (m - 1) / 2 then _ else 0) = 0; rw [if_neg h]
    rw [h0]; ring
noncomputable def deltaPS (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => (n : K) * PowerSeries.coeff n f
lemma deltaPS_coeff (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (deltaPS f) = (n : K) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _
lemma deltaPS_add (f g : PowerSeries K) : deltaPS (f + g) = deltaPS f + deltaPS g := by
  ext n; simp [deltaPS_coeff, mul_add]
lemma deltaPS_sub (f g : PowerSeries K) : deltaPS (f - g) = deltaPS f - deltaPS g := by
  ext n; simp [deltaPS_coeff, mul_sub]
lemma deltaPS_neg (f : PowerSeries K) : deltaPS (-f) = -deltaPS f := by
  ext n; simp [deltaPS_coeff]
lemma deltaPS_mul (f g : PowerSeries K) : deltaPS (f * g) = deltaPS f * g + f * deltaPS g := by
  ext n
  rw [deltaPS_coeff, map_add, ps_coeff_mul, ps_coeff_mul, ps_coeff_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hcast : (n : K) = (k : K) + ((n - k : ℕ) : K) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hkn]
  rw [deltaPS_coeff, deltaPS_coeff, hcast]; ring
lemma deltaPS_one : deltaPS (1 : PowerSeries K) = 0 := by
  ext n; rw [deltaPS_coeff, PowerSeries.coeff_one]; split_ifs with h <;> simp [h]
lemma deltaPS_C (c : K) : deltaPS (PowerSeries.C c) = 0 := by
  ext n; rw [deltaPS_coeff, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]
lemma deltaPS_X_pow (k : ℕ) :
    deltaPS ((PowerSeries.X : PowerSeries K) ^ k) = PowerSeries.C (k : K) * PowerSeries.X ^ k := by
  ext n
  rw [deltaPS_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp
lemma deltaPS_pow (f : PowerSeries K) (k : ℕ) :
    deltaPS (f ^ k) = PowerSeries.C (k : K) * (f ^ (k - 1) * deltaPS f) := by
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
lemma deltaQ_embedPS (a : PowerSeries K) : deltaQ (embedPS a) = embedPS (deltaPS a) := by
  classical
  apply eq_iff; intro m n
  simp only [deltaQ_coeff, embedPS_coeff]
  split_ifs with h
  · rw [deltaPS_coeff]
    have hn : ((n.toNat : ℕ) : K) = (n : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h.2]
    rw [hn]
  · simp
variable {K : Type*} [CommRing K]
lemma shiftZ_zero (f : ThetaSeries K) : shiftZ 0 f = f := by
  apply eq_iff; intro m n; simp [shiftZ_coeff]
lemma shiftZ_one (k : ℤ) : shiftZ k (1 : ThetaSeries K) = 1 :=
  map_one (shiftZHom k)
noncomputable def JDiv0 (c : Kˣ) : ThetaSeries K :=
  shiftZ 1 (qpochZPos (c : K)) * qpochZNeg ((c⁻¹ : Kˣ) : K)
lemma one_sub_mul_JDiv0 (c : Kˣ) :
    (1 - monomial 1 0 (c : K)) * JDiv0 c = JProd c := by
  rw [JDiv0, JProd, ← mul_assoc, qpochZPos_shift]
lemma JDiv0_support (c : Kˣ) {m n : ℤ} (h : (JDiv0 c).coeff m n ≠ 0) :
    |m| ≤ n ∧ (n = 0 → m = 0) := by
  classical
  change (mul (shiftZ 1 (qpochZPos (c : K))) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (mul_support_finite (shiftZ 1 (qpochZPos (c : K)))
      (qpochZNeg ((c⁻¹ : Kˣ) : K)) m n).toFinset,
      (shiftZ 1 (qpochZPos (c : K))).coeff p.1 p.2 *
        (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (Finset.sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
  rw [shiftZ_coeff] at hf
  obtain ⟨ha1, hb1⟩ := qpochZPos_support (c : K) hf
  obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
  have h1 : p.1 ≤ p.2 := by
    have htri : 0 ≤ p.1 * (p.1 - 1) / 2 := by
      have : 0 ≤ p.1 * (p.1 - 1) := by
        by_cases h0 : p.1 = 0
        · simp [h0]
        · have : 1 ≤ p.1 := by omega
          nlinarith
      omega
    omega
  have h2 : -(m - p.1) ≤ n - p.2 := by
    have htri : -(m - p.1) ≤ (-(m - p.1)) * (-(m - p.1) + 1) / 2 := by
      have : 2 * (-(m - p.1)) ≤ (-(m - p.1)) * (-(m - p.1) + 1) := by
        by_cases h0 : m - p.1 = 0
        · simp [h0]
        · have : 1 ≤ -(m - p.1) := by omega
          nlinarith
      omega
    omega
  refine ⟨?_, ?_⟩
  · have hle1 : m ≤ n := by omega
    have hle2 : -m ≤ n := by omega
    exact abs_le.2 ⟨by omega, hle1⟩
  · intro hn0; subst hn0
    have hp1 : p.1 = 0 := by omega
    have hm : m - p.1 = 0 := by omega
    omega
lemma JDiv0_coeff_zero_zero (c : Kˣ) : (JDiv0 c).coeff 0 0 = 1 := by
  classical
  change (mul (shiftZ 1 (qpochZPos (c : K))) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff 0 0 = 1
  rw [mul_coeff_eq_sum _ _ 0 0 {(0, 0)}]
  · simp only [Finset.sum_singleton, sub_zero, shiftZ_coeff, mul_zero]
    have h1 : (qpochZPos (c : K)).coeff 0 0 = 1 := by
      rw [qpochZPos_coeff_eq (c : K) (N := 1) (by norm_num)]
      rw [qpochZPosFin, Finset.prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 ∧ (0 : ℤ) = 0 then (c : K) else 0) = 1
      simp
    have h2 : (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff 0 0 = 1 := by
      unfold qpochZNeg; rw [flipZ_coeff, shiftZ_coeff]
      simp only [neg_zero, mul_zero, sub_zero]
      rw [qpochZPos_coeff_eq ((c⁻¹ : Kˣ) : K) (N := 1) (by norm_num)]
      rw [qpochZPosFin, Finset.prod_range_one, sub_coeff]
      change (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (1 : K) else 0) -
        (if (0 : ℤ) = 1 ∧ (0 : ℤ) = 0 then ((c⁻¹ : Kˣ) : K) else 0) = 1
      simp
    rw [h1, h2, mul_one]
  · intro p hf hg
    rw [shiftZ_coeff] at hf
    obtain ⟨ha1, hb1⟩ := qpochZPos_support (c : K) hf
    obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
    have h1 : p.1 ≤ p.2 := by
      have : 0 ≤ p.1 * (p.1 - 1) := by
        by_cases h0 : p.1 = 0
        · simp [h0]
        · have : 1 ≤ p.1 := by omega
          nlinarith
      omega
    have h2 : p.1 ≤ 0 - p.2 := by
      have : 2 * p.1 ≤ p.1 * (p.1 + 1) := by
        by_cases h0 : p.1 = 0
        · simp [h0]
        · have : 1 ≤ p.1 := by omega
          nlinarith
      have : -(0 - p.1) = p.1 := by ring
      rw [this] at hb2; omega
    have hp1 : p.1 = 0 := by omega
    have hp2 : p.2 = 0 := by omega
    exact Finset.mem_singleton.2 (Prod.ext hp1 hp2)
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
    rw [hsh, ← hneg, ← mul_assoc, monomial_mul_monomial]
    congr 1
    have htri : (j + 1) * j / 2 = j * (j - 1) / 2 + (0 + j * 1) := by
      have := tri_succ j; omega
    have hsign : (if Even (j + 1) then (1 : K) else -1) * ((c ^ (j + 1) : Kˣ) : K) =
        ((if Even j then (1 : K) else -1) * ((c ^ j : Kˣ) : K)) * -(c : K) := by
      rw [zpow_add, zpow_one, Units.val_mul]
      have hev : Even (j + 1) ↔ ¬ Even j := by
        rcases Int.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
        · constructor
          · rintro ⟨s, hs⟩; omega
          · intro h; exact absurd ⟨t, ht⟩ h
        · constructor
          · intro _ ⟨s, hs⟩; omega
          · intro _; exact ⟨t + 1, by linarith⟩
      by_cases hj : Even j
      · rw [if_pos hj, if_neg (fun h => hev.1 h hj)]; ring
      · rw [if_neg hj, if_pos (hev.2 hj)]; ring
    rw [htri, hsign]
  refine Int.induction_on k ?_ ?_ ?_
  · simp [shiftZ_zero]
    have : monomial 0 0 (1 : K) = 1 := rfl
    rw [this, one_mul]
  · intro n ih
    have h1 := hstep_pos (n : ℤ)
    have : ((n : ℤ) + 1 - 1) = (n : ℤ) := by ring
    rw [this, h1, ih]
  · intro n ih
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
noncomputable def JDiv (c : Kˣ) (n : ℤ) : ThetaSeries K :=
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
lemma JDiv_support (c : Kˣ) (n m k : ℤ) (h : (JDiv c n).coeff m k ≠ 0) :
    n * (n - 1) / 2 + n * (m - n) + |m - n| ≤ k := by
  unfold JDiv at h
  rw [monomial_mul_coeff, shiftZ_coeff] at h
  have hnz : (JDiv0 c).coeff (m - n) (k - n * (n - 1) / 2 - n * (m - n)) ≠ 0 :=
    fun h0 => h (by simp [h0])
  have ⟨hab, _⟩ := JDiv0_support c hnz
  omega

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
lemma mapTheta_deltaZ (φ : R →+* S) (f : ThetaSeries R) :
    mapTheta φ (deltaZ f) = deltaZ (mapTheta φ f) := by
  apply eq_iff; intro m n
  simp only [mapTheta_coeff, deltaZ_coeff, map_mul, map_intCast]
lemma mapTheta_monomial (φ : R →+* S) (a b : ℤ) (c : R) :
    mapTheta φ (monomial a b c) = monomial a b (φ c) := by
  classical
  apply eq_iff; intro m n
  simp only [mapTheta_coeff, monomial]; split_ifs <;> simp
lemma map_eulerProd (φ : R →+* S) :
    PowerSeries.map φ (eulerProd (K := R)) = eulerProd (K := S) := by
  ext n
  rw [PowerSeries.coeff_map, eulerProd, eulerProd,
    infProdPS_coeff_eq (eulerProd_cond (K := R)) (Nat.lt_succ_self n),
    infProdPS_coeff_eq (eulerProd_cond (K := S)) (Nat.lt_succ_self n),
    ← PowerSeries.coeff_map, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ => by split_ifs <;> simp
lemma mapTheta_JProd (φ : R →+* S) (c : Rˣ) :
    mapTheta φ (JProd c) = JProd (Units.map φ.toMonoidHom c) := by
  have hqp : ∀ r : R, mapTheta φ (qpochZPos r) = qpochZPos (φ r) := by
    intro r; apply eq_iff; intro m n
    let N : ℕ := (max 0 n).toNat + 2
    have hlt : n < (N : ℤ) := by dsimp [N]; omega
    rw [mapTheta_coeff, qpochZPos_coeff_eq r hlt, qpochZPos_coeff_eq (φ r) hlt]
    have hfin : mapThetaHom φ (qpochZPosFin r N) = qpochZPosFin (φ r) N := by
      rw [qpochZPosFin, qpochZPosFin, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_sub, map_one]; exact congrArg (1 - ·) (mapTheta_monomial φ 1 (k : ℤ) r)
    exact congrArg (fun g : ThetaSeries S => g.coeff m n) hfin
  have hqn : ∀ r : R, mapTheta φ (qpochZNeg r) = qpochZNeg (φ r) := by
    intro r; unfold qpochZNeg
    have : ∀ f : ThetaSeries R, mapTheta φ (flipZ (shiftZ 1 f)) = flipZ (shiftZ 1 (mapTheta φ f)) :=
      fun _ => eq_iff fun _ _ => rfl
    rw [this, hqp]
  rw [JProd, JProd, mapTheta_mul, hqp, hqn]
  rfl
lemma map_evalZPS (φ : R →+* S) (c : Rˣ) (k : ℤ) (f : ThetaSeries R) :
    PowerSeries.map φ (evalZPS c k f) = evalZPS (Units.map φ.toMonoidHom c) k (mapTheta φ f) := by
  classical
  ext n
  rw [PowerSeries.coeff_map, evalZPS_coeff, evalZPS_coeff]
  let S_fin := (f.finite_below k (n : ℤ)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum c k f (n : ℤ) S_fin,
    evalZCoeff_eq_sum (Units.map φ.toMonoidHom c) k (mapTheta φ f) (n : ℤ) S_fin, map_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, mapTheta_coeff]
    congr 1
    have : ((Units.map φ.toMonoidHom c ^ m : Sˣ) : S) = φ ((c ^ m : Rˣ) : R) := by
      rw [← map_zpow (Units.map φ.toMonoidHom)]; rfl
    exact this.symm
  · intro m hm
    have hm' : f.coeff m ((n : ℤ) - k * m) ≠ 0 := fun h0 => hm (by simp [mapTheta_coeff, h0])
    exact Finset.mem_image.2 ⟨(m, (n : ℤ) - k * m),
      (Set.Finite.mem_toFinset _).2 ⟨by ring_nf; exact le_refl _, hm'⟩, rfl⟩
  · intro m hm
    exact Finset.mem_image.2 ⟨(m, (n : ℤ) - k * m),
      (Set.Finite.mem_toFinset _).2 ⟨by ring_nf; exact le_refl _, hm⟩, rfl⟩
variable {K : Type*} [CommRing K]
lemma minSlope_nonneg_of_support {f : ThetaSeries K} (h : ∀ m n, f.coeff m n ≠ 0 → 0 ≤ n) :
    0 ≤ f.minSlope 0 := by
  unfold minSlope; split_ifs with hs
  · rw [Finset.le_inf'_iff]; intro p hp
    have hne := ((Set.Finite.mem_toFinset _).1 hp).2
    simpa using h p.1 p.2 hne
  · exact le_refl 0
lemma JProd_minSlope_zero (c : Kˣ) : 0 ≤ (JProd c).minSlope 0 :=
  minSlope_nonneg_of_support fun _ _ h => JProd_support_nonneg c h
lemma JDiv0_minSlope_zero (c : Kˣ) : 0 ≤ (JDiv0 c).minSlope 0 :=
  minSlope_nonneg_of_support fun m _n h => le_trans (abs_nonneg m) (JDiv0_support c h).1
lemma deltaZ_minSlope_zero {f : ThetaSeries K} (hf : ∀ m n, f.coeff m n ≠ 0 → 0 ≤ n) :
    0 ≤ (deltaZ f).minSlope 0 :=
  minSlope_nonneg_of_support fun m n h => hf m n fun h0 => h (by simp [deltaZ_coeff, h0])
lemma evalZPS_scaleZ (c a : Kˣ) (f : ThetaSeries K) :
    evalZPS a 0 (scaleZ c f) = evalZPS (c * a) 0 f := by
  classical
  ext n
  rw [evalZPS_coeff, evalZPS_coeff]
  let S := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum a 0 (scaleZ c f) (n : ℤ) S, evalZCoeff_eq_sum (c * a) 0 f (n : ℤ) S]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [scaleZ_coeff, mul_zpow, Units.val_mul]; ring
  · intro m hm
    exact Finset.mem_image.2 ⟨(m, (n : ℤ) - 0 * m), (Set.Finite.mem_toFinset _).2 ⟨by simp, hm⟩, rfl⟩
  · intro m hm
    simp only [zero_mul, sub_zero, scaleZ_coeff] at hm
    have hm' : f.coeff m (n : ℤ) ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
    exact Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, hm'⟩, rfl⟩
lemma scaleZ_JProd (c : Kˣ) : scaleZ c (JProd (1 : Kˣ)) = JProd c := by
  have h1 := jacobi_triple_product (K := K) (1 : Kˣ)
  have h2 := jacobi_triple_product (K := K) c
  have hsc := congrArg (scaleZHom c) h1
  rw [map_mul] at hsc
  have hsc_e : scaleZ c (embedPS (eulerProd (K := K))) = embedPS (eulerProd (K := K)) := by
    classical apply eq_iff; intro m n
    simp only [scaleZ_coeff, embedPS_coeff]
    by_cases h : m = 0 ∧ 0 ≤ n
    · rcases h with ⟨rfl, hn⟩; simp [hn]
    · simp [h]
  change scaleZ c (embedPS eulerProd) * scaleZ c (JProd 1) = scaleZ c (scaleZ 1 jTheta) at hsc
  have hsc1 : scaleZ (1 : Kˣ) (jTheta (K := K)) = jTheta := by
    apply eq_iff; intro m n; simp [scaleZ_coeff]
  rw [hsc_e, hsc1, ← h2] at hsc
  have hu : IsUnit (eulerProd (K := K)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [eulerProd_constantCoeff]; exact isUnit_one)
  rcases hu with ⟨u, hu⟩
  have hinv : embedPS ((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * embedPS (eulerProd (K := K)) = 1 := by
    rw [← embedPS_mul, ← hu, Units.inv_mul]; exact map_one embedPSHom
  calc scaleZ c (JProd 1)
      = embedPS ((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * (embedPS eulerProd * scaleZ c (JProd 1)) := by
          rw [← mul_assoc, hinv, one_mul]
    _ = embedPS ((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * (embedPS eulerProd * JProd c) := by rw [hsc]
    _ = JProd c := by rw [← mul_assoc, hinv, one_mul]
lemma flipZ_JProd_one :
    flipZ (JProd (1 : Kˣ)) = -monomial (-1) 0 (1 : K) * JProd (1 : Kˣ) := by
  have h1 : flipZ (JProd (1 : Kˣ)) = flipZ (qpochZPos (1 : K)) * shiftZ 1 (qpochZPos (1 : K)) := by
    rw [JProd, flipZ_mul, Units.val_one, inv_one, Units.val_one]
    unfold qpochZNeg
    congr 1
    apply eq_iff; intro m n; simp [flipZ_coeff]
  have h2 : flipZ (qpochZPos (1 : K)) = (1 - monomial (-1) 0 (1 : K)) * qpochZNeg (1 : K) := by
    rw [← qpochZPos_shift (1 : K), flipZ_mul]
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
          simp only [JDiv0, Units.val_one, inv_one] at hJ1
          rw [hJ1]
lemma evalZPS_JProd_inv (a : Kˣ) :
    evalZPS a⁻¹ 0 (JProd (1 : Kˣ)) = -(PowerSeries.C ((a⁻¹ : Kˣ) : K) * evalZPS a 0 (JProd (1 : Kˣ))) := by
  have hflip : ∀ f : ThetaSeries K, evalZPS a⁻¹ 0 f = evalZPS a 0 (flipZ f) := by
    intro f; classical ext n
    rw [evalZPS_coeff, evalZPS_coeff]
    let S := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    let S' := S.image Neg.neg
    rw [evalZCoeff_eq_sum a⁻¹ 0 f (n : ℤ) S
        (fun m hm => Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩),
      evalZCoeff_eq_sum a 0 (flipZ f) (n : ℤ) S'
        (fun m hm => by
          rw [flipZ_coeff] at hm
          exact Finset.mem_image.2 ⟨-m, Finset.mem_image.2 ⟨(-m, (n : ℤ)),
            (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩, by ring⟩)]
    symm
    rw [Finset.sum_image (by intro x _ y _ h; exact neg_inj.1 h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [flipZ_coeff, zpow_neg]
  rw [hflip, flipZ_JProd_one]
  have hmin1 : 0 ≤ (-monomial (-1) 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m n h => by
      by_contra hlt; apply h
      change -(if m = -1 ∧ n = 0 then (1 : K) else 0) = 0
      rw [if_neg (by omega), neg_zero]
  rw [evalZPS_mul a 0 hmin1 (JProd_minSlope_zero 1), ← neg_mul]
  congr 1
  ext n
  rw [evalZPS_coeff, evalZCoeff_eq_sum a 0 _ (n : ℤ) {-1}]
  · rw [Finset.sum_singleton, neg_coeff, zpow_neg, zpow_one]
    by_cases hn : n = 0
    · subst hn; simp [monomial]
    · rw [map_neg, PowerSeries.coeff_C, if_neg hn, neg_zero]
      change -(if (-1 : ℤ) = -1 ∧ (n : ℤ) = 0 then (1 : K) else 0) * ((a⁻¹ : Kˣ) : K) = 0
      rw [if_neg (by omega), neg_zero, zero_mul]
  · intro m hm
    rw [Finset.mem_singleton]; by_contra hne
    exact hm (by change -(if m = -1 ∧ _ then (1 : K) else 0) = 0; rw [if_neg (fun h => hne h.1), neg_zero])
lemma evalZPS_one_JProd_one : evalZPS (1 : Kˣ) 0 (JProd (1 : Kˣ)) = 0 := by
  rw [← one_sub_mul_JDiv0 (1 : Kˣ), Units.val_one]
  have hmin1 : 0 ≤ (1 - monomial 1 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m n h => by
      by_contra hlt; apply h
      rw [sub_coeff]; change (if m = 0 ∧ n = 0 then (1 : K) else 0) - (if m = 1 ∧ n = 0 then 1 else 0) = 0
      rw [if_neg (by omega), if_neg (by omega), sub_zero]
  rw [evalZPS_mul (1 : Kˣ) 0 hmin1 (JDiv0_minSlope_zero 1)]
  have h0 : evalZPS (1 : Kˣ) 0 (1 - monomial 1 0 (1 : K)) = 0 := by
    ext n; rw [evalZPS_coeff, map_zero, evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) {0, 1}]
    · rw [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      simp only [zpow_zero, zpow_one, Units.val_one, mul_one, mul_zero, sub_zero, sub_coeff]
      by_cases hn : n = 0
      · subst hn; change ((1 : K) - 0) + (0 - 1) = 0; ring
      · change ((if (0:ℤ)=0 ∧ (n:ℤ)=0 then (1:K) else 0) - (if (0:ℤ)=1 ∧ (n:ℤ)=0 then 1 else 0)) +
          ((if (1:ℤ)=0 ∧ (n:ℤ)=0 then 1 else 0) - (if (1:ℤ)=1 ∧ (n:ℤ)=0 then 1 else 0)) = 0
        simp [hn]
    · intro m hm; by_contra hnot
      have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
      have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
      rw [sub_coeff] at hm
      exact hm (by change (if m = 0 ∧ _ then (1:K) else 0) - (if m = 1 ∧ _ then 1 else 0) = 0; simp [hm0, hm1])
  rw [h0, zero_mul]
lemma evalZPS_one_shiftZ1_qpochZPos :
    evalZPS (1 : Kˣ) 0 (shiftZ 1 (qpochZPos (1 : K))) = eulerProd (K := K) := by
  ext n
  rw [evalZPS_coeff, eulerProd, infProdPS_coeff_eq (eulerProd_cond (K := K)) (Nat.lt_succ_self n)]
  have hfin : ∀ M : ℕ, evalZPS (1 : Kˣ) 0 (shiftZ 1 (qpochZPosFin (1 : K) M)) =
      ∏ k ∈ Finset.range (M + 1), if k = 0 then (1 : PowerSeries K) else 1 - PowerSeries.X ^ k := by
    intro M; induction M with
    | zero =>
      simp only [qpochZPosFin, Finset.range_zero, Finset.prod_empty, Nat.zero_add,
        Finset.prod_range_one, ↓reduceIte, shiftZ_one]
      ext t; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : Kˣ) 0 1 (t : ℤ) {0}, Finset.sum_singleton,
        zpow_zero, Units.val_one, mul_one, mul_zero, sub_zero, PowerSeries.coeff_one]
      · by_cases ht : t = 0
        · subst ht; change (if (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 then (1 : K) else 0) = 1; simp
        · rw [if_neg ht]; change (if (0 : ℤ) = 0 ∧ (t : ℤ) = 0 then (1 : K) else 0) = 0; simp [ht]
      · intro m hm; rw [Finset.mem_singleton]; by_contra hne
        exact hm (by change (if m = 0 ∧ _ then (1 : K) else 0) = 0; simp [hne])
    | succ M ih =>
      have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
        Finset.prod_range_succ _ M
      rw [hstep, shiftZ_mul]
      have hminA : 0 ≤ (shiftZ 1 (qpochZPosFin (1 : K) M)).minSlope 0 :=
        minSlope_nonneg_of_support fun a b hab => by
          rw [shiftZ_coeff] at hab; obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) M hab
          have : 0 ≤ a * (a - 1) := by
            by_cases h0 : a = 0
            · simp [h0]
            · have : 1 ≤ a := by omega
              nlinarith
          omega
      have hminB : 0 ≤ (shiftZ 1 (1 - monomial 1 (M : ℤ) (1 : K))).minSlope 0 :=
        minSlope_nonneg_of_support fun a b hab => by
          rw [shiftZ_sub, shiftZ_one, shiftZ_monomial, sub_coeff] at hab
          by_contra hlt; apply hab
          change (if a = 0 ∧ b = 0 then (1 : K) else 0) - (if a = 1 ∧ b = (M : ℤ) + 1 * 1 then 1 else 0) = 0
          rw [if_neg (by omega), if_neg (by omega), sub_zero]
      rw [evalZPS_mul (1 : Kˣ) 0 hminA hminB, ih, Finset.prod_range_succ _ (M + 1), if_neg (Nat.succ_ne_zero M)]
      congr 1
      rw [shiftZ_sub, shiftZ_one, shiftZ_monomial]
      ext t; rw [evalZPS_coeff, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      rw [evalZCoeff_eq_sum (1 : Kˣ) 0 _ (t : ℤ) {0, 1}, Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      · simp only [zpow_zero, zpow_one, Units.val_one, mul_one, mul_zero, sub_zero, sub_coeff]
        have h0 : (1 : ThetaSeries K).coeff 0 (t : ℤ) - (monomial 1 ((M : ℤ) + 1) (1 : K)).coeff 0 (t : ℤ) =
            if t = 0 then 1 else 0 := by
          by_cases ht : t = 0
          · subst ht; change (1 : K) - 0 = 1; ring
          · rw [if_neg ht]
            change (if (0:ℤ)=0 ∧ (t:ℤ)=0 then (1:K) else 0) - (if (0:ℤ)=1 ∧ (t:ℤ)=(M:ℤ)+1 then 1 else 0) = 0
            simp [ht]
        have h1 : (1 : ThetaSeries K).coeff 1 (t : ℤ) - (monomial 1 ((M : ℤ) + 1) (1 : K)).coeff 1 (t : ℤ) =
            -(if t = M + 1 then (1 : K) else 0) := by
          by_cases ht : t = M + 1
          · subst ht; rw [if_pos rfl]
            change (if (1:ℤ)=0 ∧ ((M+1:ℕ):ℤ)=0 then (1:K) else 0) -
              (if (1:ℤ)=1 ∧ ((M+1:ℕ):ℤ)=(M:ℤ)+1 then 1 else 0) = -1
            have : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by push_cast; ring
            rw [if_neg (by norm_num), if_pos ⟨rfl, this⟩]; ring
          · rw [if_neg ht, neg_zero]
            change (if (1:ℤ)=0 ∧ (t:ℤ)=0 then (1:K) else 0) - (if (1:ℤ)=1 ∧ (t:ℤ)=(M:ℤ)+1 then 1 else 0) = 0
            have : (t : ℤ) ≠ (M : ℤ) + 1 := by omega
            rw [if_neg (by norm_num), if_neg (fun h => this h.2), sub_zero]
        rw [h0, h1]; ring
      · intro m hm; by_contra hnot
        have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
        have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
        rw [sub_coeff] at hm
        exact hm (by change (if m = 0 ∧ _ then (1:K) else 0) - (if m = 1 ∧ _ then 1 else 0) = 0; simp [hm0, hm1])
  rw [← hfin n, evalZPS_coeff]
  let S : Finset ℤ := Finset.Icc 0 (n : ℤ)
  rw [evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) S, evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) S]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.1 hm
    simp only [one_zpow, Units.val_one, mul_one, zero_mul, sub_zero, shiftZ_coeff]
    by_cases hm0 : m = 0
    · subst hm0; simp only [mul_zero, sub_zero]
      have h1 : (qpochZPos (1 : K)).coeff 0 (n : ℤ) = (qpochZPosFin (1 : K) (n + 1)).coeff 0 (n : ℤ) :=
        qpochZPos_coeff_eq (1 : K) (by omega)
      have h2 : (qpochZPosFin (1 : K) (n + 1)).coeff 0 (n : ℤ) = (qpochZPosFin (1 : K) n).coeff 0 (n : ℤ) := by
        have hstep : qpochZPosFin (1 : K) (n + 1) = qpochZPosFin 1 n * (1 - monomial 1 (n : ℤ) 1) :=
          Finset.prod_range_succ _ n
        rw [hstep, mul_sub, mul_one, mul_comm _ (monomial 1 (n : ℤ) 1), sub_coeff, monomial_mul_coeff]
        have hneg : (qpochZPosFin (1 : K) n).coeff (-1) 0 = 0 := by
          by_contra hne; have := (qpochZPosFin_support (1 : K) n hne).1; omega
        rw [zero_sub, sub_self, hneg, mul_zero, sub_zero]
      rw [h1, h2]
    · exact qpochZPos_coeff_eq (1 : K) (by omega)
  · intro m hm; rw [shiftZ_coeff] at hm
    obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) n hm
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      · simp [h0]
      · have : 1 ≤ m := by omega
        nlinarith
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  · intro m hm; rw [shiftZ_coeff] at hm
    obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
    have : 0 ≤ m * (m - 1) := by
      by_cases h0 : m = 0
      · simp [h0]
      · have : 1 ≤ m := by omega
        nlinarith
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
lemma evalZPS_one_JDiv0_one : evalZPS (1 : Kˣ) 0 (JDiv0 (1 : Kˣ)) = eulerProd (K := K) ^ 2 := by
  have hmin1 : 0 ≤ (shiftZ 1 (qpochZPos (1 : K))).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      rw [shiftZ_coeff] at hab; obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hab
      have : 0 ≤ a * (a - 1) := by
        by_cases h0 : a = 0
        · simp [h0]
        · have : 1 ≤ a := by omega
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
      evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) S, Finset.sum_image (by intro x _ y _ h; omega)]
    · refine Finset.sum_congr rfl fun m _ => by simp [flipZ_coeff]
    · intro m hm
      exact Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩
    · intro m hm
      rw [flipZ_coeff] at hm
      exact Finset.mem_image.2 ⟨-m, Finset.mem_image.2 ⟨(-m, (n : ℤ)),
        (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩, by ring⟩
  rw [JDiv0, Units.val_one, inv_one, Units.val_one, evalZPS_mul (1 : Kˣ) 0 hmin1 hmin2,
    hflip, evalZPS_one_shiftZ1_qpochZPos, sq]
lemma evalZPS_one_deltaZ_JProd_one :
    evalZPS (1 : Kˣ) 0 (deltaZ (JProd (1 : Kˣ))) = -(eulerProd (K := K) ^ 2) := by
  have h1 : deltaZ (JProd (1 : Kˣ)) =
      -monomial 1 0 (1 : K) * JDiv0 1 + (1 - monomial 1 0 (1 : K)) * deltaZ (JDiv0 1) := by
    rw [← one_sub_mul_JDiv0 (1 : Kˣ), deltaZ_mul, deltaZ_sub, Units.val_one, deltaZ_monomial]
    have hd1 : deltaZ (1 : ThetaSeries K) = 0 := by
      apply eq_iff; intro m n; rw [deltaZ_coeff]
      by_cases h : m = 0
      · subst h; simp
      · have : (1 : ThetaSeries K).coeff m n = 0 := by
          change (if m = 0 ∧ n = 0 then (1 : K) else 0) = 0; simp [h]
        rw [this, mul_zero]; rfl
    rw [hd1]; simp [zero_sub]
  have hadd : ∀ f g : ThetaSeries K, evalZPS (1 : Kˣ) 0 (f + g) = evalZPS (1 : Kˣ) 0 f + evalZPS (1 : Kˣ) 0 g := by
    intro f g; classical ext n; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff]
    let Sf := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    let Sg := (g.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    let S := Sf ∪ Sg
    rw [evalZCoeff_eq_sum (1 : Kˣ) 0 (f + g) (n : ℤ) S,
      evalZCoeff_eq_sum (1 : Kˣ) 0 f (n : ℤ) S, evalZCoeff_eq_sum (1 : Kˣ) 0 g (n : ℤ) S,
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun m _ => by rw [add_coeff]; ring
    · intro m hm; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
    · intro m hm; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
    · intro m hm; simp only [add_coeff, zero_mul, sub_zero] at hm
      by_cases hf : f.coeff m (n : ℤ) ≠ 0
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, hf⟩, rfl⟩)
      · push Not at hf
        have hg : g.coeff m (n : ℤ) ≠ 0 := fun h0 => hm (by rw [hf, h0, add_zero])
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, hg⟩, rfl⟩)
  rw [h1, hadd]
  have hminA : 0 ≤ (-monomial 1 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m n h => by
      by_contra hlt; apply h; change -(if m = 1 ∧ n = 0 then (1 : K) else 0) = 0; simp [show n ≠ 0 by omega]
  have hminB : 0 ≤ (1 - monomial 1 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m n h => by
      by_contra hlt; apply h; rw [sub_coeff]
      change (if m = 0 ∧ n = 0 then (1 : K) else 0) - (if m = 1 ∧ n = 0 then 1 else 0) = 0
      simp [show n ≠ 0 by omega]
  have hminC : 0 ≤ (deltaZ (JDiv0 (1 : Kˣ))).minSlope 0 :=
    deltaZ_minSlope_zero fun m n h => le_trans (abs_nonneg m) (JDiv0_support 1 h).1
  rw [evalZPS_mul (1 : Kˣ) 0 hminA (JDiv0_minSlope_zero 1), evalZPS_mul (1 : Kˣ) 0 hminB hminC]
  have hzero : evalZPS (1 : Kˣ) 0 (1 - monomial 1 0 (1 : K)) = 0 := by
    ext n; rw [evalZPS_coeff, map_zero, evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) {0, 1},
      Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
    · simp only [zpow_zero, zpow_one, Units.val_one, mul_one, mul_zero, sub_zero, sub_coeff]
      by_cases hn : n = 0
      · subst hn; change ((1 : K) - 0) + (0 - 1) = 0; ring
      · change ((if (0:ℤ)=0 ∧ (n:ℤ)=0 then (1:K) else 0) - (if (0:ℤ)=1 ∧ (n:ℤ)=0 then 1 else 0)) +
          ((if (1:ℤ)=0 ∧ (n:ℤ)=0 then 1 else 0) - (if (1:ℤ)=1 ∧ (n:ℤ)=0 then 1 else 0)) = 0
        simp [hn]
    · intro m hm; by_contra hnot
      have hm0 : m ≠ 0 := fun h => hnot (by simp [h])
      have hm1 : m ≠ 1 := fun h => hnot (by simp [h])
      rw [sub_coeff] at hm
      exact hm (by change (if m = 0 ∧ _ then (1:K) else 0) - (if m = 1 ∧ _ then 1 else 0) = 0; simp [hm0, hm1])
  have hm1 : evalZPS (1 : Kˣ) 0 (-monomial 1 0 (1 : K)) = -1 := by
    ext n; rw [evalZPS_coeff, map_neg, PowerSeries.coeff_one, evalZCoeff_eq_sum (1 : Kˣ) 0 _ (n : ℤ) {1},
      Finset.sum_singleton, zpow_one, Units.val_one, mul_one, zero_mul, sub_zero, neg_coeff]
    · by_cases hn : n = 0
      · subst hn; simp [monomial]
      · rw [if_neg hn, neg_zero]; change -(if (1 : ℤ) = 1 ∧ (n : ℤ) = 0 then (1 : K) else 0) = 0; simp [hn]
    · intro m hm; rw [Finset.mem_singleton]; by_contra hne
      exact hm (by change -(if m = 1 ∧ _ then (1 : K) else 0) = 0; simp [hne])
  rw [hzero, zero_mul, add_zero, hm1, evalZPS_one_JDiv0_one, neg_one_mul]

lemma evalZPS_add (a : Kˣ) (f g : ThetaSeries K) :
    evalZPS a 0 (f + g) = evalZPS a 0 f + evalZPS a 0 g := by
  classical ext n; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff]
  let Sf := (f.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  let Sg := (g.finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  let S := Sf ∪ Sg
  rw [evalZCoeff_eq_sum a 0 (f + g) (n : ℤ) S, evalZCoeff_eq_sum a 0 f (n : ℤ) S,
    evalZCoeff_eq_sum a 0 g (n : ℤ) S, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun m _ => by rw [add_coeff]; ring
  · intro m hm; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
  · intro m hm; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)
  · intro m hm; simp only [add_coeff, zero_mul, sub_zero] at hm
    by_cases hf : f.coeff m (n : ℤ) ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, hf⟩, rfl⟩)
    · push Not at hf
      have hg : g.coeff m (n : ℤ) ≠ 0 := fun h0 => hm (by rw [hf, h0, add_zero])
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, hg⟩, rfl⟩)
lemma evalZPS_sub (a : Kˣ) (f g : ThetaSeries K) :
    evalZPS a 0 (f - g) = evalZPS a 0 f - evalZPS a 0 g := by
  have h1 : evalZPS a 0 (f - g) + evalZPS a 0 g = evalZPS a 0 f := by
    rw [← evalZPS_add, sub_add_cancel]
  exact eq_sub_of_add_eq h1
lemma evalZPS_embedPS (a : Kˣ) (p : PowerSeries K) : evalZPS a 0 (embedPS p) = p := by
  classical ext n; rw [evalZPS_coeff, evalZCoeff_eq_sum a 0 (embedPS p) (n : ℤ) {0}]
  · simp [embedPS_coeff]
  · intro m hm; rw [Finset.mem_singleton]; by_contra hne
    exact hm (by rw [embedPS_coeff, if_neg (fun h => hne h.1)])
lemma embedPS_minSlope_zero (p : PowerSeries K) : 0 ≤ (embedPS p).minSlope 0 :=
  minSlope_nonneg_of_support fun m n h => by
    by_contra hlt; exact h (by rw [embedPS_coeff, if_neg (fun h' => hlt h'.2)])
lemma mul_support_nonneg {f g : ThetaSeries K}
    (hf : ∀ m n, f.coeff m n ≠ 0 → 0 ≤ n) (hg : ∀ m n, g.coeff m n ≠ 0 → 0 ≤ n) :
    ∀ m n, (f * g).coeff m n ≠ 0 → 0 ≤ n := by
  classical intro m n h
  change (mul f g).coeff m n ≠ 0 at h
  have hex : ∃ p ∈ (mul_support_finite f g m n).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) ≠ 0 := by
    by_contra hall; push Not at hall; exact h (Finset.sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hp
  have := hf p.1 p.2 h1; have := hg (m - p.1) (n - p.2) h2; omega
lemma sub_support_nonneg {f g : ThetaSeries K}
    (hf : ∀ m n, f.coeff m n ≠ 0 → 0 ≤ n) (hg : ∀ m n, g.coeff m n ≠ 0 → 0 ≤ n) :
    ∀ m n, (f - g).coeff m n ≠ 0 → 0 ≤ n := by
  intro m n h; rw [sub_coeff] at h
  by_cases h1 : f.coeff m n ≠ 0
  · exact hf m n h1
  · push Not at h1; exact hg m n fun h2 => h (by simp [h1, h2])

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
noncomputable def cauchySumShift (a b : K) (m : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n (qpochPSFin a k * qpochPSFinInv 1 k *
        (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ k)
lemma cauchySumShift_coeff_eq (a b : K) (m n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (cauchySumShift a b m) =
      PowerSeries.coeff n (∑ k ∈ Finset.range N,
        qpochPSFin a k * qpochPSFinInv 1 k * (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ k) := by
  rw [cauchySumShift, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hN)) fun k _ hnot => ?_
  have hgt : n < k := by rw [Finset.mem_range] at hnot; omega
  have hpow : (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ k =
      PowerSeries.C (b ^ k) * PowerSeries.X ^ ((m + 1) * k) := by
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hpow, ← mul_assoc, ps_coeff_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjle : n - j ≤ n := Nat.sub_le n j
  rw [PowerSeries.coeff_X_pow, if_neg (by nlinarith), mul_zero]
lemma cauchySumShift_recurrence (a b : K) (m : ℕ) :
    (1 - PowerSeries.C b * PowerSeries.X ^ (m + 1)) * cauchySumShift a b m =
      (1 - PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2)) * cauchySumShift a b (m + 1) := by
  ext n
  let N := n + 2
  have hL : PowerSeries.coeff n ((1 - PowerSeries.C b * PowerSeries.X ^ (m + 1)) * cauchySumShift a b m) =
      PowerSeries.coeff n ((1 - PowerSeries.C b * PowerSeries.X ^ (m + 1)) *
        ∑ k ∈ Finset.range N, qpochPSFin a k * qpochPSFinInv 1 k * (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ k) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [cauchySumShift_coeff_eq a b m (n - j) N (by omega)]
  have hR : PowerSeries.coeff n ((1 - PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2)) * cauchySumShift a b (m + 1)) =
      PowerSeries.coeff n ((1 - PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2)) *
        ∑ k ∈ Finset.range N, qpochPSFin a k * qpochPSFinInv 1 k * (PowerSeries.C b * PowerSeries.X ^ (m + 2)) ^ k) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [cauchySumShift_coeff_eq a b (m + 1) (n - j) N (by omega)]
  rw [hL, hR]
  let T : ℕ → PowerSeries K := fun k =>
    qpochPSFin a k * qpochPSFinInv 1 k * (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ k
  let U : ℕ → PowerSeries K := fun k =>
    qpochPSFin a k * qpochPSFinInv 1 k * (PowerSeries.C b * PowerSeries.X ^ (m + 2)) ^ k
  have hU_eq : ∀ k : ℕ, U k = T k * PowerSeries.X ^ k := by
    intro k; dsimp only [T, U]
    have hx : PowerSeries.C b * PowerSeries.X ^ (m + 2) = (PowerSeries.C b * PowerSeries.X ^ (m + 1)) * PowerSeries.X := by
      rw [pow_succ]; ring
    rw [hx, mul_pow]; ring
  have hstep : ∀ k : ℕ, T (k + 1) - U (k + 1) =
      PowerSeries.C b * PowerSeries.X ^ (m + 1) * T k - PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * U k := by
    intro k
    rw [hU_eq (k + 1), hU_eq k]
    have hfac : T (k + 1) * (1 - PowerSeries.X ^ (k + 1)) =
        qpochPSFin a (k + 1) * qpochPSFinInv 1 k * (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ (k + 1) := by
      dsimp only [T]
      have hinv : qpochPSFinInv (1 : K) (k + 1) * (1 - PowerSeries.X ^ (k + 1)) = qpochPSFinInv (1 : K) k := by
        have h1 : qpochPSFin (1 : K) (k + 1) = qpochPSFin (1 : K) k * (1 - PowerSeries.X ^ (k + 1)) := by
          simpa using qpochPSFin_succ (1 : K) k
        calc qpochPSFinInv (1 : K) (k + 1) * (1 - PowerSeries.X ^ (k + 1))
            = (qpochPSFin (1 : K) k * qpochPSFinInv (1 : K) k) *
              (qpochPSFinInv (1 : K) (k + 1) * (1 - PowerSeries.X ^ (k + 1))) := by
                rw [qpochPSFin_mul_inv (1 : K) k, one_mul]
          _ = qpochPSFinInv (1 : K) k * (qpochPSFin (1 : K) (k + 1) * qpochPSFinInv (1 : K) (k + 1)) := by
                rw [h1]; ring
          _ = qpochPSFinInv (1 : K) k := by rw [qpochPSFin_mul_inv (1 : K) (k + 1), mul_one]
      calc qpochPSFin a (k + 1) * qpochPSFinInv (1 : K) (k + 1) * (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ (k + 1) *
            (1 - PowerSeries.X ^ (k + 1))
          = qpochPSFin a (k + 1) * (qpochPSFinInv (1 : K) (k + 1) * (1 - PowerSeries.X ^ (k + 1))) *
            (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ (k + 1) := by ring
        _ = _ := by rw [hinv]
    calc T (k + 1) - T (k + 1) * PowerSeries.X ^ (k + 1)
        = T (k + 1) * (1 - PowerSeries.X ^ (k + 1)) := by ring
      _ = qpochPSFin a (k + 1) * qpochPSFinInv (1 : K) k * (PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ (k + 1) := hfac
      _ = (qpochPSFin a k * (1 - PowerSeries.C a * PowerSeries.X ^ (k + 1))) * qpochPSFinInv (1 : K) k *
          ((PowerSeries.C b * PowerSeries.X ^ (m + 1)) ^ k * (PowerSeries.C b * PowerSeries.X ^ (m + 1))) := by
            rw [qpochPSFin_succ a k, pow_succ (PowerSeries.C b * PowerSeries.X ^ (m + 1)) k]
      _ = PowerSeries.C b * PowerSeries.X ^ (m + 1) * T k -
          PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * (T k * PowerSeries.X ^ k) := by
            dsimp only [T]; rw [map_mul, pow_succ (PowerSeries.X : PowerSeries K) (m + 1),
              pow_succ (PowerSeries.X : PowerSeries K) k]; ring
  have hsum : ∑ k ∈ Finset.range (n + 1), (T (k + 1) - U (k + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (PowerSeries.C b * PowerSeries.X ^ (m + 1) * T k - PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * U k) :=
    Finset.sum_congr rfl fun k _ => hstep k
  have hT0 : T 0 = 1 := by simp [T, qpochPSFin, qpochPSFinInv]
  have hU0 : U 0 = 1 := by simp [U, qpochPSFin, qpochPSFinInv]
  have hTsum : ∑ k ∈ Finset.range N, T k = 1 + ∑ k ∈ Finset.range (n + 1), T (k + 1) := by
    dsimp [N]; rw [Finset.sum_range_succ', hT0, add_comm]
  have hUsum : ∑ k ∈ Finset.range N, U k = 1 + ∑ k ∈ Finset.range (n + 1), U (k + 1) := by
    dsimp [N]; rw [Finset.sum_range_succ', hU0, add_comm]
  have hdiff_eq : (1 - PowerSeries.C b * PowerSeries.X ^ (m + 1)) * ∑ k ∈ Finset.range N, T k -
      (1 - PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2)) * ∑ k ∈ Finset.range N, U k =
      -(PowerSeries.C b * PowerSeries.X ^ (m + 1) * T (n + 1)) +
        PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * U (n + 1) := by
    have hsplitT : ∑ k ∈ Finset.range N, T k = (∑ k ∈ Finset.range (n + 1), T k) + T (n + 1) :=
      Finset.sum_range_succ T (n + 1)
    have hsplitU : ∑ k ∈ Finset.range N, U k = (∑ k ∈ Finset.range (n + 1), U k) + U (n + 1) :=
      Finset.sum_range_succ U (n + 1)
    have h1 : (∑ k ∈ Finset.range N, T k) - (∑ k ∈ Finset.range N, U k) =
        PowerSeries.C b * PowerSeries.X ^ (m + 1) * (∑ k ∈ Finset.range (n + 1), T k) -
        PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * (∑ k ∈ Finset.range (n + 1), U k) := by
      rw [hTsum, hUsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← hsum,
        Finset.sum_sub_distrib]; ring
    calc (1 - PowerSeries.C b * PowerSeries.X ^ (m + 1)) * ∑ k ∈ Finset.range N, T k -
          (1 - PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2)) * ∑ k ∈ Finset.range N, U k
        = ((∑ k ∈ Finset.range N, T k) - (∑ k ∈ Finset.range N, U k)) -
          PowerSeries.C b * PowerSeries.X ^ (m + 1) * ∑ k ∈ Finset.range N, T k +
          PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * ∑ k ∈ Finset.range N, U k := by ring
      _ = _ := by rw [h1, hsplitT, hsplitU]; ring
  have hzero_coeff : ∀ f : PowerSeries K, PowerSeries.coeff n (f * PowerSeries.X ^ (n + 1)) = 0 := by
    intro f; rw [ps_coeff_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : n - j ≠ n + 1 := by omega
    rw [PowerSeries.coeff_X_pow, if_neg this, mul_zero]
  have hbound : PowerSeries.coeff n (-(PowerSeries.C b * PowerSeries.X ^ (m + 1) * T (n + 1)) +
      PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * U (n + 1)) = 0 := by
    have hT_fac : PowerSeries.C b * PowerSeries.X ^ (m + 1) * T (n + 1) =
        (PowerSeries.C b * PowerSeries.X ^ (m + 1) * qpochPSFin a (n + 1) * qpochPSFinInv 1 (n + 1) *
          PowerSeries.C (b ^ (n + 1)) * PowerSeries.X ^ (m * (n + 1))) * PowerSeries.X ^ (n + 1) := by
      dsimp only [T]; rw [mul_pow, ← map_pow, ← pow_mul]
      have : (m + 1) * (n + 1) = m * (n + 1) + (n + 1) := by ring
      rw [this, pow_add]; ring
    have hU_fac : PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * U (n + 1) =
        (PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2) * T (n + 1)) * PowerSeries.X ^ (n + 1) := by
      rw [hU_eq]; ring
    rw [hT_fac, hU_fac, map_add, map_neg, hzero_coeff, hzero_coeff, neg_zero, add_zero]
  have hsub0 : PowerSeries.coeff n ((1 - PowerSeries.C b * PowerSeries.X ^ (m + 1)) * ∑ k ∈ Finset.range N, T k) -
      PowerSeries.coeff n ((1 - PowerSeries.C (a * b) * PowerSeries.X ^ (m + 2)) * ∑ k ∈ Finset.range N, U k) = 0 := by
    rw [← map_sub, hdiff_eq, hbound]
  exact sub_eq_zero.1 hsub0
theorem cauchy_qbinomial (a b : K) :
    (1 - PowerSeries.C (a * b) * PowerSeries.X) * qpochPS b * cauchySumShift a b 0 =
      qpochPS (a * b) := by
  have hiter : ∀ M : ℕ,
      (1 - PowerSeries.C (a * b) * PowerSeries.X) * qpochPSFin b M * cauchySumShift a b 0 =
        qpochPSFin (a * b) (M + 1) * cauchySumShift a b M := by
    intro M; induction M with
    | zero => simp [qpochPSFin]
    | succ M ih =>
      rw [qpochPSFin_succ b M, qpochPSFin_succ (a * b) (M + 1)]
      calc (1 - PowerSeries.C (a * b) * PowerSeries.X) *
            (qpochPSFin b M * (1 - PowerSeries.C b * PowerSeries.X ^ (M + 1))) * cauchySumShift a b 0
          = ((1 - PowerSeries.C (a * b) * PowerSeries.X) * qpochPSFin b M * cauchySumShift a b 0) *
            (1 - PowerSeries.C b * PowerSeries.X ^ (M + 1)) := by ring
        _ = (qpochPSFin (a * b) (M + 1) * cauchySumShift a b M) *
            (1 - PowerSeries.C b * PowerSeries.X ^ (M + 1)) := by rw [ih]
        _ = qpochPSFin (a * b) (M + 1) *
            ((1 - PowerSeries.C b * PowerSeries.X ^ (M + 1)) * cauchySumShift a b M) := by ring
        _ = qpochPSFin (a * b) (M + 1) *
            ((1 - PowerSeries.C (a * b) * PowerSeries.X ^ (M + 2)) * cauchySumShift a b (M + 1)) := by
              rw [cauchySumShift_recurrence]
        _ = _ := by ring
  ext n
  have heq := congrArg (PowerSeries.coeff n) (hiter (n + 1))
  have hLHS : PowerSeries.coeff n ((1 - PowerSeries.C (a * b) * PowerSeries.X) * qpochPS b * cauchySumShift a b 0) =
      PowerSeries.coeff n ((1 - PowerSeries.C (a * b) * PowerSeries.X) * qpochPSFin b (n + 1) * cauchySumShift a b 0) := by
    rw [mul_assoc, mul_assoc, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ps_coeff_mul, ps_coeff_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i < n + 1 := by
      have := Finset.mem_range.1 hj; have := Finset.mem_range.1 hi; omega
    rw [qpochPSFin_coeff_eq_qpochPS b this]
  have htail : ∀ j ≤ n, PowerSeries.coeff j (cauchySumShift a b (n + 1)) = if j = 0 then 1 else 0 := by
    intro j hj
    rw [cauchySumShift_coeff_eq a b (n + 1) j (j + 1) (Nat.lt_succ_self j), map_sum, Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range j,
        PowerSeries.coeff j (qpochPSFin a (k + 1) * qpochPSFinInv 1 (k + 1) *
          (PowerSeries.C b * PowerSeries.X ^ (n + 2)) ^ (k + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [mul_pow, ← map_pow, ← pow_mul, ← mul_assoc, ps_coeff_mul]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hjt : j - t ≤ j := Nat.sub_le j t
      have : j - t ≠ (n + 2) * (k + 1) := by nlinarith
      rw [PowerSeries.coeff_X_pow, if_neg this, mul_zero]
    rw [hrest, zero_add]
    simp only [qpochPSFin, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one, one_mul]
    have hinv0 : qpochPSFinInv (1 : K) 0 = 1 := by
      have := qpochPSFin_mul_inv (1 : K) 0
      simpa [qpochPSFin] using this
    rw [hinv0, PowerSeries.coeff_one]
  have hRHS : PowerSeries.coeff n (qpochPSFin (a * b) (n + 2) * cauchySumShift a b (n + 1)) =
      PowerSeries.coeff n (qpochPS (a * b)) := by
    rw [ps_coeff_mul, Finset.sum_range_succ]
    have hrest : ∑ k ∈ Finset.range n,
        PowerSeries.coeff k (qpochPSFin (a * b) (n + 2)) *
          PowerSeries.coeff (n - k) (cauchySumShift a b (n + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkn : k < n := Finset.mem_range.1 hk
      rw [htail (n - k) (by omega), if_neg (by omega), mul_zero]
    rw [hrest, zero_add, Nat.sub_self, htail 0 (Nat.zero_le n), if_pos rfl, mul_one,
      qpochPSFin_coeff_eq_qpochPS (a * b) (by omega)]
  rw [hLHS, heq, hRHS]
noncomputable def shiftedDurfeeV (m : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n (qpochPSFinInv 1 k * qpochPSFin 1 m * qpochPSFinInv 1 (m + k) *
        PowerSeries.X ^ (k * (k + m)))
lemma shiftedDurfeeV_coeff_eq (m n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (shiftedDurfeeV (K := K) m) =
      PowerSeries.coeff n (∑ k ∈ Finset.range N,
        qpochPSFinInv 1 k * qpochPSFin 1 m * qpochPSFinInv 1 (m + k) * PowerSeries.X ^ (k * (k + m))) := by
  rw [shiftedDurfeeV, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hN)) fun k _ hnot => ?_
  have hgt : n < k := by rw [Finset.mem_range] at hnot; omega
  rw [ps_coeff_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjle : n - j ≤ n := Nat.sub_le n j
  have hlt : n - j < k * (k + m) := by nlinarith
  rw [PowerSeries.coeff_X_pow, if_neg (ne_of_lt hlt), mul_zero]
theorem shifted_durfee (m : ℕ) :
    eulerProd (K := K) * shiftedDurfeeV m = qpochPSFin 1 m := by
  have hrec : ∀ j : ℕ, (1 - PowerSeries.X ^ (j + 1)) * shiftedDurfeeV (K := K) j = shiftedDurfeeV (j + 1) := by
    intro j
    ext n
    let N := n + 2
    have hL : PowerSeries.coeff n ((1 - PowerSeries.X ^ (j + 1)) * shiftedDurfeeV (K := K) j) =
        PowerSeries.coeff n ((1 - PowerSeries.X ^ (j + 1)) *
          ∑ k ∈ Finset.range N, qpochPSFinInv 1 k * qpochPSFin 1 j * qpochPSFinInv 1 (j + k) *
            PowerSeries.X ^ (k * (k + j))) := by
      rw [ps_coeff_mul, ps_coeff_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htle : t ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      rw [shiftedDurfeeV_coeff_eq j (n - t) N (by omega)]
    have hR : PowerSeries.coeff n (shiftedDurfeeV (K := K) (j + 1)) =
        PowerSeries.coeff n (∑ k ∈ Finset.range N,
          qpochPSFinInv 1 k * qpochPSFin 1 (j + 1) * qpochPSFinInv 1 (j + 1 + k) *
            PowerSeries.X ^ (k * (k + (j + 1)))) :=
      shiftedDurfeeV_coeff_eq (j + 1) n N (by omega)
    rw [hL, hR]
    let B : ℕ → PowerSeries K := fun k =>
      qpochPSFinInv 1 k * qpochPSFin 1 (j + 1) * qpochPSFinInv 1 (j + 1 + k) *
        PowerSeries.X ^ ((k + 1) * (k + j + 1))
    let A : ℕ → PowerSeries K := fun k =>
      (1 - PowerSeries.X ^ (j + 1)) * (qpochPSFinInv 1 k * qpochPSFin 1 j * qpochPSFinInv 1 (j + k) *
        PowerSeries.X ^ (k * (k + j))) -
      qpochPSFinInv 1 k * qpochPSFin 1 (j + 1) * qpochPSFinInv 1 (j + 1 + k) *
        PowerSeries.X ^ (k * (k + (j + 1)))
    have hA0 : A 0 = -B 0 := by
      dsimp only [A, B]
      have h1 : qpochPSFin (1 : K) (j + 1) = qpochPSFin 1 j * (1 - PowerSeries.X ^ (j + 1)) := by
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
      have hq1 : qpochPSFin (1 : K) (j + 1) = qpochPSFin 1 j * (1 - PowerSeries.X ^ (j + 1)) := by
        simpa using qpochPSFin_succ (1 : K) j
      have hinv_k : qpochPSFinInv (1 : K) (k + 1) * (1 - PowerSeries.X ^ (k + 1)) = qpochPSFinInv 1 k := by
        have h1 : qpochPSFin (1 : K) (k + 1) = qpochPSFin 1 k * (1 - PowerSeries.X ^ (k + 1)) := by
          simpa using qpochPSFin_succ (1 : K) k
        calc qpochPSFinInv (1 : K) (k + 1) * (1 - PowerSeries.X ^ (k + 1))
            = (qpochPSFin (1 : K) k * qpochPSFinInv (1 : K) k) *
              (qpochPSFinInv (1 : K) (k + 1) * (1 - PowerSeries.X ^ (k + 1))) := by
                rw [qpochPSFin_mul_inv (1 : K) k, one_mul]
          _ = qpochPSFinInv (1 : K) k * (qpochPSFin (1 : K) (k + 1) * qpochPSFinInv (1 : K) (k + 1)) := by
                rw [h1]; ring
          _ = qpochPSFinInv (1 : K) k := by rw [qpochPSFin_mul_inv (1 : K) (k + 1), mul_one]
      have hinv_jk : qpochPSFinInv (1 : K) (j + 1 + (k + 1)) * (1 - PowerSeries.X ^ (j + 1 + (k + 1))) =
          qpochPSFinInv (1 : K) (j + 1 + k) := by
        have h1 : qpochPSFin (1 : K) (j + 1 + (k + 1)) =
            qpochPSFin (1 : K) (j + 1 + k) * (1 - PowerSeries.X ^ (j + 1 + (k + 1))) := by
          simpa [add_assoc] using qpochPSFin_succ (1 : K) (j + 1 + k)
        calc qpochPSFinInv (1 : K) (j + 1 + (k + 1)) * (1 - PowerSeries.X ^ (j + 1 + (k + 1)))
            = (qpochPSFin (1 : K) (j + 1 + k) * qpochPSFinInv (1 : K) (j + 1 + k)) *
              (qpochPSFinInv (1 : K) (j + 1 + (k + 1)) * (1 - PowerSeries.X ^ (j + 1 + (k + 1)))) := by
                rw [qpochPSFin_mul_inv (1 : K) (j + 1 + k), one_mul]
          _ = qpochPSFinInv (1 : K) (j + 1 + k) *
              (qpochPSFin (1 : K) (j + 1 + (k + 1)) * qpochPSFinInv (1 : K) (j + 1 + (k + 1))) := by rw [h1]; ring
          _ = qpochPSFinInv (1 : K) (j + 1 + k) := by rw [qpochPSFin_mul_inv (1 : K) (j + 1 + (k + 1)), mul_one]
      have hidx : j + (k + 1) = j + 1 + k := by omega
      rw [hidx, ← hinv_jk]
      have hexp1 : (k + 1) * (k + 1 + j) = (k + 1) * (k + j + 1) := by ring
      have hexp2 : (k + 1) * (k + 1 + (j + 1)) = (k + 1) * (k + j + 1) + (k + 1) := by ring
      have hexp3 : (k + 1 + 1) * (k + 1 + j + 1) = (k + 1) * (k + j + 1) + (k + 1) + (j + 1 + (k + 1)) := by ring
      rw [hexp1, hexp2, hexp3, hq1]
      set u1 := qpochPSFinInv (1 : K) (k + 1)
      set u2 := qpochPSFin (1 : K) j
      set u3 := qpochPSFinInv (1 : K) (j + 1 + (k + 1))
      set x1 := (PowerSeries.X : PowerSeries K) ^ (j + 1)
      set x2 := (PowerSeries.X : PowerSeries K) ^ (k + 1)
      set x3 := (PowerSeries.X : PowerSeries K) ^ (j + 1 + (k + 1))
      set xp := (PowerSeries.X : PowerSeries K) ^ ((k + 1) * (k + j + 1))
      have hp2 : (PowerSeries.X : PowerSeries K) ^ ((k + 1) * (k + j + 1) + (k + 1)) = xp * x2 := pow_add _ _ _
      have hp3 : (PowerSeries.X : PowerSeries K) ^ ((k + 1) * (k + j + 1) + (k + 1) + (j + 1 + (k + 1))) = xp * x2 * x3 := by
        rw [pow_add, pow_add]
      rw [hp2, hp3]
      have hkey : (1 : PowerSeries K) - x3 - x2 = (1 - x2) * (1 - x3) - x2 * x3 := by ring
      calc (1 - x1) * (u1 * u2 * (u3 * (1 - x3)) * xp) - u1 * (u2 * (1 - x1)) * u3 * (xp * x2)
          = u1 * (u2 * (1 - x1)) * u3 * xp * ((1 - x3) - x2) := by ring
        _ = u1 * (u2 * (1 - x1)) * u3 * xp * ((1 - x2) * (1 - x3) - x2 * x3) := by rw [hkey]
        _ = (u1 * (1 - x2)) * (u2 * (1 - x1)) * (u3 * (1 - x3)) * xp -
            u1 * (u2 * (1 - x1)) * u3 * (xp * x2 * x3) := by ring
        _ = qpochPSFinInv (1 : K) k * (u2 * (1 - x1)) * (u3 * (1 - x3)) * xp -
            u1 * (u2 * (1 - x1)) * u3 * (xp * x2 * x3) := by rw [hinv_k]
    have htele : ∀ M : ℕ, ∑ k ∈ Finset.range (M + 1), A k = -B M := by
      intro M; induction M with
      | zero => simp [hA0]
      | succ M ih => rw [Finset.sum_range_succ, ih, hAs]; ring
    have hdiff : (1 - PowerSeries.X ^ (j + 1)) *
        (∑ k ∈ Finset.range N, qpochPSFinInv 1 k * qpochPSFin 1 j * qpochPSFinInv 1 (j + k) * PowerSeries.X ^ (k * (k + j))) -
        (∑ k ∈ Finset.range N, qpochPSFinInv 1 k * qpochPSFin 1 (j + 1) * qpochPSFinInv 1 (j + 1 + k) * PowerSeries.X ^ (k * (k + (j + 1)))) =
        -B (n + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact htele (n + 1)
    have hBn0 : PowerSeries.coeff n (-B (n + 1)) = 0 := by
      dsimp only [B]; rw [map_neg, ps_coeff_mul, Finset.sum_eq_zero, neg_zero]
      intro t ht
      have hnt : n - t ≤ n := Nat.sub_le n t
      have hlt : n - t < (n + 1 + 1) * (n + 1 + j + 1) := by nlinarith
      rw [PowerSeries.coeff_X_pow, if_neg (ne_of_lt hlt), mul_zero]
    exact sub_eq_zero.1 (by rw [← map_sub, hdiff, hBn0])
  have hiter : ∀ M : ℕ, qpochPSFin (1 : K) (m + M) * shiftedDurfeeV m = qpochPSFin 1 m * shiftedDurfeeV (m + M) := by
    intro M; induction M with
    | zero => simp
    | succ M ih =>
      have h1 : m + (M + 1) = (m + M) + 1 := by omega
      rw [h1, qpochPSFin_succ]
      calc qpochPSFin (1 : K) (m + M) * (1 - PowerSeries.C 1 * PowerSeries.X ^ (m + M + 1)) * shiftedDurfeeV m
          = (qpochPSFin 1 (m + M) * shiftedDurfeeV m) * (1 - PowerSeries.X ^ (m + M + 1)) := by simp; ring
        _ = (qpochPSFin 1 m * shiftedDurfeeV (m + M)) * (1 - PowerSeries.X ^ (m + M + 1)) := by rw [ih]
        _ = qpochPSFin 1 m * ((1 - PowerSeries.X ^ (m + M + 1)) * shiftedDurfeeV (m + M)) := by ring
        _ = qpochPSFin 1 m * shiftedDurfeeV (m + M + 1) := by rw [hrec (m + M)]
  ext n
  have heq := congrArg (PowerSeries.coeff n) (hiter (n + 1))
  have hL : PowerSeries.coeff n (eulerProd (K := K) * shiftedDurfeeV m) =
      PowerSeries.coeff n (qpochPSFin 1 (m + (n + 1)) * shiftedDurfeeV m) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j < m + (n + 1) := by have := Finset.mem_range.1 hj; omega
    rw [qpochPSFin_coeff_eq_qpochPS 1 hlt, qpochPS_one]
  have htail : ∀ j ≤ n, PowerSeries.coeff j (shiftedDurfeeV (K := K) (m + (n + 1))) = if j = 0 then 1 else 0 := by
    intro j hj
    rw [shiftedDurfeeV_coeff_eq (m + (n + 1)) j (j + 1) (Nat.lt_succ_self j), map_sum, Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range j,
        PowerSeries.coeff j (qpochPSFinInv (1 : K) (k + 1) * qpochPSFin 1 (m + (n + 1)) *
          qpochPSFinInv 1 (m + (n + 1) + (k + 1)) * PowerSeries.X ^ ((k + 1) * (k + 1 + (m + (n + 1))))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [ps_coeff_mul]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hjt : j - t ≤ j := Nat.sub_le j t
      have hlt : j - t < (k + 1) * (k + 1 + (m + (n + 1))) := by nlinarith
      rw [PowerSeries.coeff_X_pow, if_neg (ne_of_lt hlt), mul_zero]
    rw [hrest, zero_add]
    have h0 : qpochPSFinInv (1 : K) 0 = 1 := by
      have := qpochPSFin_mul_inv (1 : K) 0; simpa [qpochPSFin] using this
    simp only [h0, one_mul, add_zero, zero_mul, pow_zero, mul_one, qpochPSFin_mul_inv, PowerSeries.coeff_one]
  have hR : PowerSeries.coeff n (qpochPSFin (1 : K) m * shiftedDurfeeV (m + (n + 1))) =
      PowerSeries.coeff n (qpochPSFin 1 m) := by
    rw [ps_coeff_mul, Finset.sum_range_succ]
    have hrest : ∑ k ∈ Finset.range n,
        PowerSeries.coeff k (qpochPSFin (1 : K) m) *
          PowerSeries.coeff (n - k) (shiftedDurfeeV (m + (n + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkn : k < n := Finset.mem_range.1 hk
      rw [htail (n - k) (by omega), if_neg (by omega), mul_zero]
    rw [hrest, zero_add, Nat.sub_self, htail 0 (Nat.zero_le n), if_pos rfl, mul_one]
  rw [hL, heq, hR]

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
    by_contra hall; push Not at hall; exact h (Finset.sum_eq_zero hall)
  rcases hex with ⟨p, hp, _⟩
  have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
  rw [shiftZ_coeff] at hf
  obtain ⟨ha1, hb1⟩ := qpochZPos_support (c : K) hf
  obtain ⟨ha2, hb2⟩ := qpochZNeg_support ((c⁻¹ : Kˣ) : K) hg
  have h1 : p.1 * p.1 ≤ 2 * p.2 := by
    have h2 : p.1 * (p.1 - 1) = 2 * (p.1 * (p.1 - 1) / 2) := by
      rcases tri_even_dvd p.1 with ⟨t, ht⟩; rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
    linarith
  have h2 : (m - p.1) * (m - p.1) ≤ 2 * (n - p.2) := by
    have he : (-(m - p.1)) * (-(m - p.1) + 1) = 2 * ((-(m - p.1)) * (-(m - p.1) + 1) / 2) := by
      rcases tri_even_dvd (-(m - p.1) + 1) with ⟨t, ht⟩
      have : -(m - p.1) + 1 - 1 = -(m - p.1) := by ring
      rw [this] at ht
      have hcomm : (-(m - p.1)) * (-(m - p.1) + 1) = 2 * t := by linarith
      rw [hcomm, Int.mul_ediv_cancel_left _ (by norm_num)]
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
    rcases tri_even_dvd n with ⟨t, ht⟩; rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith
lemma scaleZ_JDiv0 (c : Kˣ) : scaleZ c (JDiv0 (1 : Kˣ)) = JDiv0 c := by
  have h1 := congrArg (scaleZHom c) (one_sub_mul_JDiv0 (1 : Kˣ))
  rw [map_mul, map_sub, map_one] at h1
  have hsc : scaleZ c (monomial 1 0 (1 : K)) = monomial 1 0 (c : K) := by
    rw [scaleZ_monomial]; simp
  change (1 - scaleZ c (monomial 1 0 (1 : K))) * scaleZ c (JDiv0 1) = scaleZ c (JProd 1) at h1
  rw [hsc, scaleZ_JProd, ← one_sub_mul_JDiv0 c] at h1
  have hdiff : (1 - monomial 1 0 (c : K)) * (scaleZ c (JDiv0 1) - JDiv0 c) = 0 := by
    rw [mul_sub, h1, sub_self]
  exact sub_eq_zero.1 (one_sub_monomial_mul_eq_zero (a := 1) (b := 0) (by norm_num) (c : K) hdiff)
lemma evalZCoeff_monomial_mul (a : Kˣ) (d s : ℤ) (r : K) (f : ThetaSeries K) (k : ℤ) :
    evalZCoeff a 0 (monomial d s r * f) k =
      r * ((a ^ d : Kˣ) : K) * evalZCoeff a 0 f (k - s) := by
  classical
  let S := (f.finite_below 0 (k - s)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum a 0 (monomial d s r * f) k (S.image (· + d))
      (fun m hm => by
        simp only [zero_mul, sub_zero, monomial_mul_coeff] at hm
        have hnz : f.coeff (m - d) (k - s) ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
        exact Finset.mem_image.2 ⟨m - d, Finset.mem_image.2 ⟨(m - d, k - s),
          (Set.Finite.mem_toFinset _).2 ⟨by simp, hnz⟩, rfl⟩, by ring⟩),
    evalZCoeff_eq_sum a 0 f (k - s) S
      (fun m hm => Finset.mem_image.2 ⟨(m, k - s), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩),
    Finset.sum_image (by intro x _ y _ h; linarith), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [zero_mul, sub_zero, monomial_mul_coeff, add_sub_cancel_right, zpow_add, Units.val_mul]
  ring
lemma evalZCoeff_JDiv_self (c : Kˣ) (n k : ℤ) :
    evalZCoeff c⁻¹ 0 (JDiv c n) k =
      if n = 0 then (if 0 ≤ k then PowerSeries.coeff k.toNat (eulerProd (K := K) ^ 2) else 0) else 0 := by
  by_cases hn : n = 0
  · subst hn; rw [if_pos rfl]
    have h0 : JDiv c 0 = JDiv0 c := by
      unfold JDiv; simp [shiftZ_zero]; change monomial 0 0 1 * JDiv0 c = JDiv0 c; exact one_mul _
    rw [h0]
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      rw [if_pos (Int.natCast_nonneg k), Int.toNat_natCast, ← evalZPS_coeff, ← scaleZ_JDiv0 c,
        evalZPS_scaleZ, mul_inv_cancel, evalZPS_one_JDiv0_one]
    · rw [if_neg hk]; classical
      rw [evalZCoeff_eq_sum c⁻¹ 0 (JDiv0 c) k ∅]
      · simp
      · intro m hm; simp only [zero_mul, sub_zero] at hm
        have := le_trans (abs_nonneg m) (JDiv0_support c hm).1; omega
  · rw [if_neg hn]
    have hJ0 : ∀ j : ℤ, evalZCoeff c⁻¹ 0 (JProd c) j = 0 := by
      intro j
      by_cases hj : 0 ≤ j
      · lift j to ℕ using hj
        rw [← evalZPS_coeff, ← scaleZ_JProd c, evalZPS_scaleZ, mul_inv_cancel, evalZPS_one_JProd_one, map_zero]
      · classical rw [evalZCoeff_eq_sum c⁻¹ 0 (JProd c) j ∅]
        · simp
        · intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg c hm) hj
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
          evalZCoeff_eq_sum c⁻¹ 0 f2 j S, ← Finset.sum_sub_distrib]
        · refine Finset.sum_congr rfl fun m _ => by rw [sub_coeff]; ring
        · intro m hm; exact Finset.mem_image.2 ⟨(m, j), Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩), rfl⟩
        · intro m hm; exact Finset.mem_image.2 ⟨(m, j), Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩), rfl⟩
        · intro m hm; simp only [sub_coeff, zero_mul, sub_zero] at hm
          by_cases h1' : f1.coeff m j ≠ 0
          · exact Finset.mem_image.2 ⟨(m, j), Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨by simp, h1'⟩), rfl⟩
          · push Not at h1'
            have h2' : f2.coeff m j ≠ 0 := fun h0 => hm (by rw [h1', h0, sub_zero])
            exact Finset.mem_image.2 ⟨(m, j), Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨by simp, h2'⟩), rfl⟩
      rw [hsub, evalZCoeff_monomial_mul, zpow_one, Units.mul_inv, one_mul] at h1
      exact sub_eq_zero.1 h1
    have hlow : ∀ j : ℤ, j < (JDiv c n).minSlope 0 → evalZCoeff c⁻¹ 0 (JDiv c n) j = 0 := by
      intro j hj; classical
      rw [evalZCoeff_eq_sum c⁻¹ 0 (JDiv c n) j ∅]
      · simp
      · intro m hm; simp only [zero_mul, sub_zero] at hm
        have := (JDiv c n).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
    have hstep_abs : ∀ j : ℤ, evalZCoeff c⁻¹ 0 (JDiv c n) j = evalZCoeff c⁻¹ 0 (JDiv c n) (j - |n|) := by
      intro j
      by_cases hpos : 0 < n
      · rw [abs_of_pos hpos]; exact hstep j
      · have hneg : n < 0 := lt_of_le_of_ne (not_lt.1 hpos) hn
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
lemma theta3Z_shiftZ (d : ℤ) (w₀ : Kˣ) (t s : ℤ) :
    shiftZ s (theta3Z d w₀ t) = theta3Z d w₀ (t + s * d) := by
  apply eq_iff; intro m k
  let B : ℤ := |k - s * m| + |k| + |t| + |t + s * d| + 4
  rw [shiftZ_coeff, theta3Z_coeff_eq_sum d w₀ t m (k - s * m) B (by dsimp [B]; linarith [abs_nonneg k, abs_nonneg (t + s * d)]),
    theta3Z_coeff_eq_sum d w₀ (t + s * d) m k B (by dsimp [B]; linarith [abs_nonneg (k - s * m), abs_nonneg t])]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hiff : (m = d * n ∧ k - s * m = n * (3 * n + 1) / 2 + t * n) ↔
      (m = d * n ∧ k = n * (3 * n + 1) / 2 + (t + s * d) * n) := by
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by linarith⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by linarith⟩
  by_cases h : m = d * n ∧ k = n * (3 * n + 1) / 2 + (t + s * d) * n
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
lemma theta3Z_step (d : ℤ) (w₀ : Kˣ) (t : ℤ) :
    theta3Z d w₀ (t - 3) = -(monomial d (t - 1) (w₀ : K) * theta3Z d w₀ t) := by
  apply eq_iff; intro m k
  let B : ℤ := |k| + |k - (t - 1)| + |t| + |t - 3| + 6
  rw [neg_coeff, monomial_mul_coeff,
    theta3Z_coeff_eq_sum d w₀ (t - 3) m k (B + 1) (by dsimp [B]; linarith [abs_nonneg (k - (t - 1)), abs_nonneg t]),
    theta3Z_coeff_eq_sum d w₀ t (m - d) (k - (t - 1)) B (by dsimp [B]; linarith [abs_nonneg k, abs_nonneg (t - 3)])]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.Icc (-B) B).image (· + 1)) (s₂ := Finset.Icc (-(B + 1)) (B + 1))]
  · rw [Finset.sum_image (by intro x _ y _ h; linarith)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have htri : (n + 1) * (3 * (n + 1) + 1) / 2 + (t - 3) * (n + 1) =
        n * (3 * n + 1) / 2 + t * n + (t - 1) := by
      have h1 : (n + 1) * (3 * (n + 1) + 1) = n * (3 * n + 1) + 2 * (3 * n + 2) := by ring
      rw [h1, Int.add_mul_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]; ring
    have hiff : (m = d * (n + 1) ∧ k = (n + 1) * (3 * (n + 1) + 1) / 2 + (t - 3) * (n + 1)) ↔
        (m - d = d * n ∧ k - (t - 1) = n * (3 * n + 1) / 2 + t * n) := by
      rw [htri]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)
    by_cases h : m - d = d * n ∧ k - (t - 1) = n * (3 * n + 1) / 2 + t * n
    · rw [if_pos h, if_pos (hiff.2 h), zpow_add, zpow_one, Units.val_mul]
      have hev : Even (n + 1) ↔ ¬ Even n := by
        rcases Int.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · constructor
          · rintro ⟨s, hs⟩; omega
          · intro h'; exact absurd ⟨u, rfl⟩ h'
        · constructor
          · intro _ ⟨s, hs⟩; omega
          · intro _; exact ⟨u + 1, by ring⟩
      by_cases hn : Even n
      · rw [if_pos hn, if_neg (fun h' => hev.1 h' hn)]; ring
      · rw [if_neg hn, if_pos (hev.2 hn)]; ring
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]; ring
  · intro x hx; rcases Finset.mem_image.1 hx with ⟨n, hn, rfl⟩
    have := Finset.mem_Icc.1 hn; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro x hx hnot; rw [if_neg]; rintro ⟨_, hk⟩
    apply hnot; refine Finset.mem_image.2 ⟨x - 1, Finset.mem_Icc.2 (abs_le.1 ?_), by ring⟩
    have h2 : x * (3 * x + 1) = 2 * (x * (3 * x + 1) / 2) := by
      rcases Int.even_or_odd x with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      · have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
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
noncomputable def STilde (c w₀ : Kˣ) (s : ℤ) : ThetaSeries K where
  coeff := fun m k =>
    let B : ℤ := |k| + |s| + 2
    ∑ n ∈ Finset.Icc (-B) B,
      (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
        (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n)
  finite_below := fun r N => by
    let B0 : ℤ := 2 * |r| + |s| + |N| + 4
    let S : Finset (ℤ × ℤ) :=
      (Finset.Icc (-B0) B0) ×ˢ (Finset.Icc (-|s| * |s| - 2) (N + |r| * B0))
    refine S.finite_toSet.subset ?_
    rintro ⟨m, k⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hex : ∃ n ∈ Finset.Icc (-(|k| + |s| + 2)) (|k| + |s| + 2),
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
    rcases hex with ⟨n, _, hn⟩
    have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := fun h0 => hn (by simp [h0])
    have hsq := JDiv_support_sq c n m (k - n * (3 * n + 1) / 2 - s * n) hjnz
    have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
      rcases Int.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      · have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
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
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 hm_bound), Finset.mem_Icc.2 ⟨hk_lo, hk_hi⟩⟩)
lemma STilde_coeff_eq_sum (c w₀ : Kˣ) (s m k B : ℤ) (hB : |k| + |s| + 2 ≤ B) :
    (STilde c w₀ s).coeff m k =
      ∑ n ∈ Finset.Icc (-B) B,
        (if Even n then (1 : K) else -1) * ((w₀ ^ n : Kˣ) : K) *
          (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) := by
  change ∑ n ∈ Finset.Icc (-(|k| + |s| + 2)) (|k| + |s| + 2), _ = _
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) hB) fun n _ hnot => ?_
  by_contra hne
  have hjnz : (JDiv c n).coeff m (k - n * (3 * n + 1) / 2 - s * n) ≠ 0 := fun h0 => hne (by simp [h0])
  have hsq := JDiv_support_sq c n m (k - n * (3 * n + 1) / 2 - s * n) hjnz
  have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
    rcases Int.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    · have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hmain : 3 * (|n| * |n|) + 2 * s * n ≤ 2 * k := by
    have hn2 : n * n = |n| * |n| := (abs_mul_abs_self n).symm
    nlinarith [mul_self_nonneg m]
  apply hnot; refine Finset.mem_Icc.2 (abs_le.1 ?_)
  by_contra hgt; push Not at hgt
  have hsn : -(2 * |s| * |n|) ≤ 2 * s * n := by
    have := neg_abs_le (2 * s * n); rw [abs_mul, abs_mul] at this; norm_num at this; linarith
  have hbig : 2 ≤ |n| := by linarith [abs_nonneg k, abs_nonneg s]
  have hbig2 : 2 * |k| + 4 ≤ 3 * |n| - 2 * |s| := by linarith [abs_nonneg k, abs_nonneg s]
  have hprod : 2 * (2 * |k| + 4) ≤ |n| * (3 * |n| - 2 * |s|) := by nlinarith [abs_nonneg k]
  linarith [le_abs_self k, abs_nonneg k]

section LocalNeg
variable {K : Type*} [CommRing K]

lemma evalZCoeff_neg (a : Kˣ) (k : ℤ) (f : ThetaSeries K) (n : ℤ) :
    evalZCoeff a k (-f) n = -evalZCoeff a k f n := by
  have h := evalZCoeff_add a k f (-f) n
  rw [add_neg_cancel] at h
  have hz : evalZCoeff a k (0 : ThetaSeries K) n = 0 := by
    classical rw [evalZCoeff_eq_sum a k 0 n ∅]
    · simp
    · intro m hm; exact absurd rfl hm
  rw [hz] at h; exact eq_neg_of_add_eq_zero_right h.symm

end LocalNeg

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
    ∑ j ∈ Finset.Icc 1 N, countGe M j = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp [countGe]
  | cons a s ih =>
    have ha : a ≤ N := hM a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, x ≤ N := fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    have hstep : ∀ j, countGe (a ::ₘ s) j = (if j ≤ a then 1 else 0) + countGe s j := fun j => by
      simp only [countGe, Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, ih hs, Multiset.sum_cons]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Finset.Icc 1 N).filter (· ≤ a) = Finset.Icc 1 a := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
def conjM (M : Multiset ℕ) : Multiset ℕ :=
  (Finset.Icc 1 M.sup).val.map (countGe M)
lemma conjM_pos (M : Multiset ℕ) {x : ℕ} (hx : x ∈ conjM M) : 0 < x := by
  rcases Multiset.mem_map.1 hx with ⟨j, hj, rfl⟩
  have hj' := Finset.mem_Icc.1 (show j ∈ Finset.Icc 1 M.sup from hj)
  exact countGe_pos_of_le_sup M hj'.1 hj'.2
lemma conjM_card (M : Multiset ℕ) : (conjM M).card = M.sup := by
  simp [conjM, Nat.card_Icc]
lemma conjM_sum (M : Multiset ℕ) : (conjM M).sum = M.sum := by
  change ∑ j ∈ Finset.Icc 1 M.sup, countGe M j = M.sum
  exact sum_countGe_eq_sum M.sup M fun _ hx => Multiset.le_sup hx
lemma conjM_sup (M : Multiset ℕ) (hpos : ∀ x ∈ M, 0 < x) : (conjM M).sup = M.card := by
  by_cases hM : M = 0
  · subst hM; simp [conjM]
  · have hsup : 1 ≤ M.sup := by
      rcases Multiset.exists_mem_of_ne_zero hM with ⟨x, hx⟩
      exact le_trans (hpos x hx) (Multiset.le_sup hx)
    apply le_antisymm
    · rw [Multiset.sup_le]; intro y hy
      rcases Multiset.mem_map.1 hy with ⟨j, _, rfl⟩
      exact Multiset.card_le_card (Multiset.filter_le _ M)
    · have h1 : countGe M 1 ∈ conjM M :=
        Multiset.mem_map.2 ⟨1, Finset.mem_Icc.2 ⟨le_refl 1, hsup⟩, rfl⟩
      have hc1 : countGe M 1 = M.card := by
        rw [countGe, Multiset.filter_eq_self.2 fun x hx => show 1 ≤ x from hpos x hx]
      rw [← hc1]; exact Multiset.le_sup h1
lemma conjM_countGe_ge_iff (M : Multiset ℕ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ≤ countGe (conjM M) b ↔ b ≤ countGe M a := by
  have hfilt : countGe (conjM M) b = ((Finset.Icc 1 M.sup).filter (fun j => b ≤ countGe M j)).card := by
    simp only [countGe, conjM, Multiset.filter_map, Multiset.card_map]; rfl
  rw [hfilt]
  constructor
  · intro hle
    by_contra hlt; push Not at hlt
    have hsub : (Finset.Icc 1 M.sup).filter (fun j => b ≤ countGe M j) ⊆ Finset.Ico 1 a := by
      intro j hj
      have hj' := Finset.mem_filter.1 hj
      have hj1 := (Finset.mem_Icc.1 hj'.1).1
      refine Finset.mem_Ico.2 ⟨hj1, ?_⟩
      by_contra hge; push Not at hge
      have := countGe_antitone M hge; omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard; omega
  · intro hle
    have hasup : a ≤ M.sup := by
      by_contra hgt; push Not at hgt
      have := countGe_eq_zero_of_sup_lt M hgt; omega
    have hsub : Finset.Icc 1 a ⊆ (Finset.Icc 1 M.sup).filter (fun j => b ≤ countGe M j) := by
      intro j hj; have hj' := Finset.mem_Icc.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj'.1, le_trans hj'.2 hasup⟩,
        le_trans hle (countGe_antitone M hj'.2)⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard; omega
lemma conjM_conjM (M : Multiset ℕ) (hpos : ∀ x ∈ M, 0 < x) : conjM (conjM M) = M := by
  ext x
  by_cases hx : x = 0
  · subst hx
    rw [Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (conjM_pos _ h) rfl,
        Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (hpos 0 h) rfl]
  · have hcg : ∀ j, 1 ≤ j → countGe (conjM (conjM M)) j = countGe M j := fun j hj => by
      apply le_antisymm
      · by_cases h0 : countGe (conjM (conjM M)) j = 0
        · omega
        · have hpos1 : 1 ≤ countGe (conjM (conjM M)) j := by omega
          exact (conjM_countGe_ge_iff M (a := j) (b := countGe (conjM (conjM M)) j) hj hpos1).1
            ((conjM_countGe_ge_iff (conjM M) (a := countGe (conjM (conjM M)) j) (b := j) hpos1 hj).1 (le_refl _))
      · by_cases h0 : countGe M j = 0
        · omega
        · have hpos2 : 1 ≤ countGe M j := by omega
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
      -∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => rank p ≡ (m : ℤ) [ZMOD k]),
        rank p := by
  classical
  have hkm : ((k - m : ℕ) : ℤ) ≡ -(m : ℤ) [ZMOD k] := by
    rw [Int.ModEq, Int.ofNat_sub hm]
    have : ((k : ℤ) - (m : ℤ)) % (k : ℤ) = (-(m : ℤ)) % (k : ℤ) := by
      have : (k : ℤ) - (m : ℤ) = -(m : ℤ) + (k : ℤ) * 1 := by ring
      rw [this, Int.add_mul_emod_self_left]
    exact this
  have h2 : NT (k - m) k n =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => rank p ≡ (m : ℤ) [ZMOD k]),
        (p.parts.sup : ℤ) := by
    unfold NT
    refine Finset.sum_bij (fun p _ => conjugate p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [rank_conjugate]
      have := hp.2.trans hkm
      have hneg := this.neg
      rwa [neg_neg] at hneg
    · intro p₁ _ p₂ _ h
      have := congrArg conjugate h; rwa [conjugate_involutive, conjugate_involutive] at this
    · intro q hq
      refine ⟨conjugate q, ?_, conjugate_involutive q⟩
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [rank_conjugate]
      exact hq.2.neg.trans hkm.symm
    · intro p _
      rw [← sup_conjugate p]
  unfold NT at h2 ⊢
  rw [h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => by simp only [rank]; ring
theorem NT_odd_moment_mod (p a n : ℕ) (hp : Odd p) (ha : 1 ≤ a) :
    2 * ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), ((m : ℤ) ^ (2 * a - 1)) * (NT m p n - NT (p - m) p n) ≡
      -(∑ q : Nat.Partition n, (rank q) ^ (2 * a)) [ZMOD p] := by
  classical
  rcases hp with ⟨h, rfl⟩
  have hpos : 0 < 2 * h + 1 := by omega
  have hhalf : (2 * h + 1 - 1) / 2 = h := by omega
  rw [hhalf]
  have hsplit : ∀ f : Nat.Partition n → ℤ,
      ∑ q : Nat.Partition n, f q =
        ∑ r ∈ Finset.range (2 * h + 1),
          ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (rank q % (2 * h + 1 : ℤ)).toNat = r),
            f q := fun f => by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun q _ => Finset.mem_range.2 ?_) f
    have hnn : 0 ≤ rank q % (2 * h + 1 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : rank q % (2 * h + 1 : ℤ) < (2 * h + 1 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have hfib : ∀ r < 2 * h + 1,
      (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (rank q % (2 * h + 1 : ℤ)).toNat = r) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (r : ℤ) [ZMOD (2 * h + 1 : ℕ)]) := by
    intro r hr; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Int.ModEq]
    have hnn : 0 ≤ rank q % (2 * h + 1 : ℤ) := Int.emod_nonneg _ (by omega)
    have hr' : (r : ℤ) % ((2 * h + 1 : ℕ) : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hr']; push_cast; constructor
    · intro h1; omega
    · intro h1; rw [h1]; exact Int.toNat_natCast r
  have hpow : 2 * a = 1 + (2 * a - 1) := by omega
  have hRHS_mod : ∑ q : Nat.Partition n, (rank q) ^ (2 * a) ≡
      ∑ m ∈ Finset.Icc 1 h,
        2 * ((m : ℤ) ^ (2 * a - 1)) *
          (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            rank q) [ZMOD (2 * h + 1 : ℕ)] := by
    rw [hsplit]
    rw [Finset.sum_range_succ']
    have h0 : ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (rank q % (2 * h + 1 : ℤ)).toNat = 0),
        (rank q) ^ (2 * a) ≡ 0 [ZMOD (2 * h + 1 : ℕ)] := by
      rw [hfib 0 hpos]
      have : ∀ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (0 : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
          (rank q) ^ (2 * a) ≡ 0 [ZMOD (2 * h + 1 : ℕ)] := fun q hq => by
        have hq' := (Finset.mem_filter.1 hq).2
        have hp' := hq'.pow (2 * a)
        rwa [zero_pow (by omega)] at hp'
      simpa using Int.ModEq.sum this
    have hpair : ∑ r ∈ Finset.range (2 * h),
        ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (rank q % (2 * h + 1 : ℤ)).toNat = r + 1),
          (rank q) ^ (2 * a) =
        ∑ m ∈ Finset.Icc 1 h,
          ((∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
              (rank q) ^ (2 * a)) +
           (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ ((2 * h + 1 - m : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
              (rank q) ^ (2 * a))) := by
      have hsplit2 : Finset.range (2 * h) = Finset.range h ∪ (Finset.range h).image (fun j => 2 * h - 1 - j) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
        constructor
        · intro hx
          by_cases hlt : x < h
          · exact Or.inl hlt
          · exact Or.inr ⟨2 * h - 1 - x, by omega, by omega⟩
        · rintro (hx | ⟨j, hj, rfl⟩) <;> omega
      rw [hsplit2, Finset.sum_union]
      · rw [Finset.sum_image (by intro x hx y hy heq; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at heq; omega),
          ← Finset.sum_add_distrib]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro _ _ _ _ h; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          rw [hfib (j + 1) (by omega), hfib (2 * h - 1 - j + 1) (by omega),
            show 2 * h - 1 - j + 1 = 2 * h + 1 - (j + 1) by omega]
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.1 hx2 with ⟨j, hj, rfl⟩
        simp only [Finset.mem_range] at hx1 hj; omega
    rw [hpair]
    have hsum_mod : ∑ m ∈ Finset.Icc 1 h,
        ((∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            (rank q) ^ (2 * a)) +
         (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ ((2 * h + 1 - m : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            (rank q) ^ (2 * a))) ≡
      ∑ m ∈ Finset.Icc 1 h,
        2 * ((m : ℤ) ^ (2 * a - 1)) *
          (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            rank q) [ZMOD (2 * h + 1 : ℕ)] := by
      refine Int.ModEq.sum fun m hm => ?_
      have hm' := Finset.mem_Icc.1 hm
      have hconj_eq :
          ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ ((2 * h + 1 - m : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            (rank q) ^ (2 * a) =
          ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            (rank q) ^ (2 * a) := by
        have hkm : ((2 * h + 1 - m : ℕ) : ℤ) ≡ -(m : ℤ) [ZMOD (2 * h + 1 : ℕ)] := by
          rw [Int.ModEq, Int.ofNat_sub (by omega)]
          have : ((2 * h + 1 : ℕ) : ℤ) - (m : ℤ) = -(m : ℤ) + ((2 * h + 1 : ℕ) : ℤ) * 1 := by ring
          rw [this, Int.add_mul_emod_self_left]
        refine Finset.sum_bij (fun q _ => conjugate q) ?_ ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [rank_conjugate]; have := (hq.2.trans hkm).neg; rwa [neg_neg] at this
        · intro q₁ _ q₂ _ heq; have := congrArg conjugate heq; rwa [conjugate_involutive, conjugate_involutive] at this
        · intro q hq; refine ⟨conjugate q, ?_, conjugate_involutive q⟩
          rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, by rw [rank_conjugate]; exact hq.2.neg.trans hkm.symm⟩
        · intro q _; rw [rank_conjugate, Even.neg_pow ⟨a, by omega⟩]
      rw [hconj_eq, ← two_mul, mul_assoc]
      refine Int.ModEq.mul_left 2 ?_
      rw [Finset.mul_sum]
      refine Int.ModEq.sum fun q hq => ?_
      have hq' := (Finset.mem_filter.1 hq).2
      conv_lhs => rw [hpow, pow_add, pow_one, mul_comm]
      exact (hq'.pow (2 * a - 1)).mul_right (rank q)
    simpa [add_zero] using hsum_mod.add h0
  have hLHS_eq : 2 * ∑ m ∈ Finset.Icc 1 h, ((m : ℤ) ^ (2 * a - 1)) * (NT m (2 * h + 1) n - NT (2 * h + 1 - m) (2 * h + 1) n) =
      -(∑ m ∈ Finset.Icc 1 h, 2 * ((m : ℤ) ^ (2 * a - 1)) *
        (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]), rank q)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.1 hm
    rw [NT_sub_symm m (2 * h + 1) n hpos (by omega)]; ring
  rw [hLHS_eq]
  exact hRHS_mod.symm.neg
private lemma sigma_part_ext {n k a b : ℕ}
    {p₁ : Nat.Partition a} {p₂ : Nat.Partition (n - k - a)}
    {q₁ : Nat.Partition b} {q₂ : Nat.Partition (n - k - b)}
    (h1 : p₁.parts = q₁.parts) (h2 : p₂.parts = q₂.parts) :
    (⟨a, p₁, p₂⟩ : Σ i : ℕ, Nat.Partition i × Nat.Partition (n - k - i)) = ⟨b, q₁, q₂⟩ := by
  have hab : a = b := by rw [← p₁.parts_sum, h1, q₁.parts_sum]
  subst hab
  exact congrArg (Sigma.mk a) (Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2))
variable {K : Type*} [CommRing K]
noncomputable def boundedPartGF (a : K) (d : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, x ≤ d),
      a ^ p.parts.card
lemma boundedPartGF_zero (a : K) : boundedPartGF a 0 = 1 := by
  ext n; rw [boundedPartGF, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn
    have huniq : (Finset.univ : Finset (Nat.Partition 0)).filter (fun p => ∀ x ∈ p.parts, x ≤ 0) =
        {⟨0, fun h => absurd h (Multiset.notMem_zero _), rfl⟩} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; apply Nat.Partition.ext
        by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
        have hpos := p.parts_pos hx
        have hsum := p.parts_sum
        have : x ≤ p.parts.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
        omega
      · rintro rfl x hx; exact absurd hx (Multiset.notMem_zero x)
    rw [huniq, Finset.sum_singleton]; simp
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hle := (Finset.mem_filter.1 hp).2
    have hne : p.parts ≠ 0 := fun h0 => hn (by rw [← p.parts_sum, h0]; rfl)
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
    exact absurd (hle x hx) (by have := p.parts_pos hx; omega)
lemma one_sub_mul_filter_parts (a : K) (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (hm : 0 < m)
    (hPm : ¬ P m) :
    (1 - PowerSeries.C a * PowerSeries.X ^ m) *
      PowerSeries.mk (fun n => ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x ∨ x = m), a ^ p.parts.card) =
    PowerSeries.mk (fun n => ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x), a ^ p.parts.card) := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul]
  have hX : PowerSeries.coeff n (PowerSeries.X ^ m *
      PowerSeries.mk (fun k => ∑ p ∈ (Finset.univ : Finset (Nat.Partition k)).filter (fun p => ∀ x ∈ p.parts, P x ∨ x = m), a ^ p.parts.card)) =
      if m ≤ n then ∑ p ∈ (Finset.univ : Finset (Nat.Partition (n - m))).filter (fun p => ∀ x ∈ p.parts, P x ∨ x = m), a ^ p.parts.card else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  rw [hX]
  let S := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x ∨ x = m)
  have hsplit : ∑ p ∈ S, a ^ p.parts.card =
      (∑ p ∈ S.filter (fun p => m ∉ p.parts), a ^ p.parts.card) +
      (∑ p ∈ S.filter (fun p => m ∈ p.parts), a ^ p.parts.card) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hS1 : S.filter (fun p => m ∉ p.parts) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, P x) := by
    ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ x hx; rcases h1 x hx with hPx | rfl
      · exact hPx
      · exact absurd hx h2
    · intro h1; exact ⟨fun x hx => Or.inl (h1 x hx), fun hmem => hPm (h1 m hmem)⟩
  have hS2 : ∑ p ∈ S.filter (fun p => m ∈ p.parts), a ^ p.parts.card =
      a * (if m ≤ n then ∑ p ∈ (Finset.univ : Finset (Nat.Partition (n - m))).filter (fun p => ∀ x ∈ p.parts, P x ∨ x = m), a ^ p.parts.card else 0) := by
    by_cases hmn : m ≤ n
    · rw [if_pos hmn, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun p hp =>
        ⟨m ::ₘ p.parts, fun hx => by rcases Multiset.mem_cons.1 hx with rfl | hx'; exact hm; exact p.parts_pos hx',
          by rw [Multiset.sum_cons, p.parts_sum]; omega⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨fun x hx => ?_, Multiset.mem_cons_self m p.parts⟩
        rcases Multiset.mem_cons.1 hx with rfl | hx'
        · exact Or.inr rfl
        · exact hp x hx'
      · intro p₁ _ p₂ _ h
        apply Nat.Partition.ext
        have h' := congrArg Nat.Partition.parts h; dsimp only at h'
        exact Multiset.cons_inj_right m |>.1 h'
      · intro q hq; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨⟨q.parts.erase m, fun hx => q.parts_pos (Multiset.mem_of_mem_erase hx), ?_⟩, ?_, ?_⟩
        · have := Multiset.sum_cons m (q.parts.erase m)
          rw [Multiset.cons_erase hq.2, q.parts_sum] at this; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun x hx => hq.1 x (Multiset.mem_of_mem_erase hx)
        · exact Nat.Partition.ext (Multiset.cons_erase hq.2)
      · intro p _; simp [pow_succ']
    · rw [if_neg hmn, mul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hmem := (Finset.mem_filter.1 hp).2
      have hle : m ≤ p.parts.sum := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) m hmem
      rw [p.parts_sum] at hle; exact absurd hle hmn
  rw [hsplit, hS1, hS2]; ring
lemma boundedPartGF_eq_qpochPSFinInv (a : K) (d : ℕ) : boundedPartGF a d = qpochPSFinInv a d := by
  have hmul : qpochPSFin a d * boundedPartGF a d = 1 := by
    induction d with
    | zero => simp [qpochPSFin, boundedPartGF_zero]
    | succ d ih =>
      rw [qpochPSFin_succ, mul_assoc]
      have hstep : (1 - PowerSeries.C a * PowerSeries.X ^ (d + 1)) * boundedPartGF a (d + 1) = boundedPartGF a d := by
        have h := one_sub_mul_filter_parts a (fun x => x ≤ d) (d + 1) (Nat.succ_pos d) (by omega)
        have h1 : boundedPartGF a (d + 1) = PowerSeries.mk fun n =>
            ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, x ≤ d ∨ x = d + 1), a ^ p.parts.card := by
          ext n; simp only [boundedPartGF, PowerSeries.coeff_mk]
          congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h x hx => by have := h x hx; omega, fun h x hx => by rcases h x hx with h1 | rfl <;> omega⟩
        rw [h1]; exact h
      rw [hstep, ih]
  calc boundedPartGF a d = (qpochPSFinInv a d * qpochPSFin a d) * boundedPartGF a d := by
          rw [mul_comm (qpochPSFinInv a d), qpochPSFin_mul_inv, one_mul]
    _ = qpochPSFinInv a d * (qpochPSFin a d * boundedPartGF a d) := by ring
    _ = qpochPSFinInv a d := by rw [hmul, mul_one]
noncomputable def gePartGF (a : K) (k : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, k < x),
      a ^ p.parts.card
lemma qpochPS_mul_gePartGF (a : K) (k : ℕ) : qpochPS a * gePartGF a k = qpochPSFin a k := by
  ext n
  let M := max n k + 1
  have hq : PowerSeries.coeff n (qpochPS a * gePartGF a k) =
      PowerSeries.coeff n (qpochPSFin a M * gePartGF a k) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < M := by have := Finset.mem_range.1 hj; omega
    rw [qpochPSFin_coeff_eq_qpochPS a hjm]
  rw [hq]
  have hrange : ∀ d : ℕ,
      (∏ j ∈ Finset.range d, (1 - PowerSeries.C a * PowerSeries.X ^ (k + j + 1))) *
        PowerSeries.mk (fun m => ∑ p ∈ (Finset.univ : Finset (Nat.Partition m)).filter
          (fun p => ∀ x ∈ p.parts, k < x ∧ x ≤ k + d), a ^ p.parts.card) = 1 := by
    intro d; induction d with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul, add_zero]
      ext m; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
      by_cases hm : m = 0
      · subst hm
        have huniq : (Finset.univ : Finset (Nat.Partition 0)).filter (fun p => ∀ x ∈ p.parts, k < x ∧ x ≤ k) =
            {⟨0, fun h => absurd h (Multiset.notMem_zero _), rfl⟩} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; apply Nat.Partition.ext
            by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
            have := p.parts_pos hx; have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx; rw [p.parts_sum] at this; omega
          · rintro rfl x hx; exact absurd hx (Multiset.notMem_zero x)
        rw [huniq, Finset.sum_singleton]; simp
      · rw [if_neg hm]; refine Finset.sum_eq_zero fun p hp => ?_
        have hne : p.parts ≠ 0 := fun h0 => hm (by rw [← p.parts_sum, h0]; rfl)
        rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
        have := (Finset.mem_filter.1 hp).2 x hx; omega
    | succ d ih =>
      rw [Finset.prod_range_succ, mul_assoc]
      have hstep := one_sub_mul_filter_parts a (fun x => k < x ∧ x ≤ k + d) (k + d + 1) (by omega) (by omega)
      have heq : PowerSeries.mk (fun m => ∑ p ∈ (Finset.univ : Finset (Nat.Partition m)).filter
            (fun p => ∀ x ∈ p.parts, k < x ∧ x ≤ k + (d + 1)), a ^ p.parts.card) =
          PowerSeries.mk (fun m => ∑ p ∈ (Finset.univ : Finset (Nat.Partition m)).filter
            (fun p => ∀ x ∈ p.parts, (k < x ∧ x ≤ k + d) ∨ x = k + d + 1), a ^ p.parts.card) := by
        ext m; simp only [PowerSeries.coeff_mk]; congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h x hx => by have := h x hx; omega, fun h x hx => by rcases h x hx with h1 | rfl <;> omega⟩
      rw [heq, hstep, ih]
  have hM_ge : k ≤ M := by omega
  have hprod_split : qpochPSFin a M =
      qpochPSFin a k * ∏ j ∈ Finset.range (M - k), (1 - PowerSeries.C a * PowerSeries.X ^ (k + j + 1)) := by
    have : M = k + (M - k) := by omega
    conv_lhs => rw [this, qpochPSFin, Finset.prod_range_add]
    rfl
  have hge_eq : ∀ j ≤ n, PowerSeries.coeff j (gePartGF a k) =
      PowerSeries.coeff j (PowerSeries.mk fun m => ∑ p ∈ (Finset.univ : Finset (Nat.Partition m)).filter
        (fun p => ∀ x ∈ p.parts, k < x ∧ x ≤ k + (M - k)), a ^ p.parts.card) := by
    intro j hj; simp only [gePartGF, PowerSeries.coeff_mk]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h x hx => ⟨h x hx, by
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx; rw [p.parts_sum] at this; omega⟩,
      fun h x hx => (h x hx).1⟩
  have hmul_eq : PowerSeries.coeff n (qpochPSFin a M * gePartGF a k) =
      PowerSeries.coeff n (qpochPSFin a M *
        PowerSeries.mk fun m => ∑ p ∈ (Finset.univ : Finset (Nat.Partition m)).filter
          (fun p => ∀ x ∈ p.parts, k < x ∧ x ≤ k + (M - k)), a ^ p.parts.card) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hge_eq (n - j) (Nat.sub_le n j)]
  rw [hmul_eq, hprod_split, mul_assoc, hrange (M - k), mul_one]
noncomputable def noOneBoundedGF (k : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ _p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, 2 ≤ x ∧ x ≤ k),
      (1 : K)
lemma noOneBoundedGF_eq (k : ℕ) (hk : 1 ≤ k) :
    noOneBoundedGF (K := K) k = (1 - PowerSeries.X) * qpochPSFinInv 1 k := by
  have h := one_sub_mul_filter_parts (1 : K) (fun x => 2 ≤ x ∧ x ≤ k) 1 Nat.zero_lt_one (by omega)
  simp only [map_one, one_mul, pow_one, one_pow] at h
  have h1 : PowerSeries.mk (fun n => ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => ∀ x ∈ p.parts, (2 ≤ x ∧ x ≤ k) ∨ x = 1), (1 : K)) = boundedPartGF (1 : K) k := by
    ext n; simp only [boundedPartGF, PowerSeries.coeff_mk, one_pow]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hp x hx => by rcases hp x hx with h1 | rfl <;> omega,
      fun hp x hx => by have := p.parts_pos hx; have := hp x hx; omega⟩
  rw [h1, boundedPartGF_eq_qpochPSFinInv] at h
  exact h.symm
variable {K : Type*} [CommRing K]
noncomputable def rankGF (z : Kˣ) : PowerSeries K :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, ((z ^ rank p : Kˣ) : K)
def durfee {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.Icc 1 p.parts.sup).filter (fun d => d ≤ countGe p.parts d)).sup id
lemma durfee_le_countGe {n : ℕ} (p : Nat.Partition n) : durfee p ≤ countGe p.parts (durfee p) := by
  by_cases h0 : durfee p = 0
  · rw [h0]; exact Nat.zero_le _
  · have hne : ((Finset.Icc 1 p.parts.sup).filter (fun d => d ≤ countGe p.parts d)).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact h0 (by simp [durfee, hempty])
    have hmem : durfee p ∈ (Finset.Icc 1 p.parts.sup).filter (fun d => d ≤ countGe p.parts d) := by
      obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup _ hne id
      rwa [durfee, heq]
    exact (Finset.mem_filter.1 hmem).2
lemma countGe_durfee_succ_le {n : ℕ} (p : Nat.Partition n) :
    countGe p.parts (durfee p + 1) ≤ durfee p := by
  by_contra hgt; push Not at hgt
  have hsup : durfee p + 1 ≤ p.parts.sup := by
    by_contra hlt; push Not at hlt
    have := countGe_eq_zero_of_sup_lt p.parts hlt; omega
  have hmem : durfee p + 1 ∈ (Finset.Icc 1 p.parts.sup).filter (fun d => d ≤ countGe p.parts d) :=
    Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hsup⟩, hgt⟩
  have hle : durfee p + 1 ≤ durfee p := Finset.le_sup (f := id) hmem
  omega
lemma durfee_le_sup {n : ℕ} (p : Nat.Partition n) : durfee p ≤ p.parts.sup := by
  by_cases h0 : durfee p = 0
  · rw [h0]; exact Nat.zero_le _
  · by_contra hgt; push Not at hgt
    have := countGe_eq_zero_of_sup_lt p.parts hgt
    have := durfee_le_countGe p; omega
lemma durfee_le_card {n : ℕ} (p : Nat.Partition n) : durfee p ≤ p.parts.card :=
  le_trans (durfee_le_countGe p) (Multiset.card_le_card (Multiset.filter_le _ _))
lemma durfee_sq_le {n : ℕ} (p : Nat.Partition n) : durfee p * durfee p ≤ n := by
  have hle : ∀ j ∈ Finset.Icc 1 (durfee p), durfee p ≤ countGe p.parts j := fun j hj =>
    le_trans (durfee_le_countGe p) (countGe_antitone p.parts (Finset.mem_Icc.1 hj).2)
  have h1 : durfee p * durfee p = ∑ _j ∈ Finset.Icc 1 (durfee p), durfee p := by
    simp [Nat.card_Icc]
  have h2 : ∑ j ∈ Finset.Icc 1 (durfee p), durfee p ≤ ∑ j ∈ Finset.Icc 1 p.parts.sup, countGe p.parts j :=
    le_trans (Finset.sum_le_sum hle)
      (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (durfee_le_sup p)))
  rw [sum_countGe_eq_sum p.parts.sup p.parts (fun _ hx => Multiset.le_sup hx), p.parts_sum] at h2
  omega
theorem rankGF_eq_durfeeSum (z : Kˣ) :
    rankGF z = PowerSeries.mk fun n =>
      ∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff n (qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
          PowerSeries.X ^ (d * d)) := by
  classical
  ext n
  rw [rankGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hfib : ∑ p : Nat.Partition n, ((z ^ rank p : Kˣ) : K) =
      ∑ d ∈ Finset.range (n + 1),
        ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => durfee p = d),
          ((z ^ rank p : Kˣ) : K) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p _ => Finset.mem_range.2 ?_) _
    have hsq := durfee_sq_le p
    have : durfee p ≤ durfee p * durfee p := Nat.le_mul_self _
    omega
  rw [hfib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← boundedPartGF_eq_qpochPSFinInv (z : K) d, ← boundedPartGF_eq_qpochPSFinInv ((z⁻¹ : Kˣ) : K) d]
  by_cases hdn : d * d ≤ n
  · rw [mul_comm _ (PowerSeries.X ^ (d * d)), PowerSeries.coeff_X_pow_mul', if_pos hdn, ps_coeff_mul]
    simp only [boundedPartGF, PowerSeries.coeff_mk]
    let R := Finset.sigma (Finset.range (n - d * d + 1)) fun a =>
      ((Finset.univ : Finset (Nat.Partition a)).filter (fun p => ∀ x ∈ p.parts, x ≤ d)) ×ˢ
      ((Finset.univ : Finset (Nat.Partition (n - d * d - a))).filter (fun p => ∀ x ∈ p.parts, x ≤ d))
    have hR : ∑ a ∈ Finset.range (n - d * d + 1),
        (∑ p₁ ∈ (Finset.univ : Finset (Nat.Partition a)).filter (fun p => ∀ x ∈ p.parts, x ≤ d), (z : K) ^ p₁.parts.card) *
        (∑ p₂ ∈ (Finset.univ : Finset (Nat.Partition (n - d * d - a))).filter (fun p => ∀ x ∈ p.parts, x ≤ d), ((z⁻¹ : Kˣ) : K) ^ p₂.parts.card) =
        ∑ t ∈ R, (z : K) ^ t.2.1.parts.card * ((z⁻¹ : Kˣ) : K) ^ t.2.2.parts.card := by
      simp only [R, Finset.sum_sigma, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hR]
    refine Finset.sum_bij (fun p hp => by
      have hd : durfee p = d := (Finset.mem_filter.1 hp).2
      let A : Multiset ℕ := (Finset.Icc (d + 1) p.parts.sup).val.map (countGe p.parts)
      let B : Multiset ℕ := p.parts.filter (· < d) + Multiset.replicate (countGe p.parts d - d) d
      have hAsum : A.sum = ∑ j ∈ Finset.Icc (d + 1) p.parts.sup, countGe p.parts j := rfl
      have hBsum : B.sum = (p.parts.filter (· < d)).sum + (countGe p.parts d - d) * d := by
        simp [B, Multiset.sum_add, Multiset.sum_replicate]
      have hA_plus_B : d * d + A.sum + B.sum = n := by
        have htot := sum_countGe_eq_sum p.parts.sup p.parts (fun _ hx => Multiset.le_sup hx)
        rw [p.parts_sum] at htot
        have hdsup : d ≤ p.parts.sup := hd ▸ durfee_le_sup p
        have hpart : Finset.Icc 1 p.parts.sup = Finset.Icc 1 d ∪ Finset.Icc (d + 1) p.parts.sup := by
          ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [hpart, Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 => by
          have := (Finset.mem_Icc.1 h1).2; have := (Finset.mem_Icc.1 h2).1; omega)] at htot
        have hlow : ∑ j ∈ Finset.Icc 1 d, countGe p.parts j =
            (p.parts.filter (· < d)).sum + countGe p.parts d * d := by
          have hdecomp : p.parts = p.parts.filter (· < d) + p.parts.filter (d ≤ ·) := by
            ext x; simp only [Multiset.count_add, Multiset.count_filter]
            by_cases hx : x < d
            · rw [if_pos hx, if_neg (by omega), add_zero]
            · rw [if_neg hx, if_pos (by omega), zero_add]
          have hcg_add : ∀ j ∈ Finset.Icc 1 d,
              countGe p.parts j = countGe (p.parts.filter (· < d)) j + countGe p.parts d := fun j hj => by
            have hjd := (Finset.mem_Icc.1 hj).2
            conv_lhs => rw [hdecomp]
            simp only [countGe, Multiset.filter_add, Multiset.card_add]
            congr 1
            rw [Multiset.filter_eq_self.2 fun x hx => le_trans hjd (Multiset.mem_filter.1 hx).2]
          rw [Finset.sum_congr rfl hcg_add, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
            smul_eq_mul, mul_comm, sum_countGe_eq_sum d _ (fun x hx => by have := (Multiset.mem_filter.1 hx).2; omega)]
          have : d + 1 - 1 = d := by omega
          rw [this]
        have hdc : d ≤ countGe p.parts d := hd ▸ durfee_le_countGe p
        rw [hAsum, hBsum]
        have hsub : (countGe p.parts d - d) * d + d * d = countGe p.parts d * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hdc]
        omega
      exact ⟨A.sum,
        ⟨A, fun hx => by
          rcases Multiset.mem_map.1 hx with ⟨j, hj, rfl⟩
          have hj' := Finset.mem_Icc.1 (show j ∈ Finset.Icc (d + 1) p.parts.sup from hj)
          exact countGe_pos_of_le_sup p.parts (by omega) hj'.2,
          rfl⟩,
        ⟨B, fun hx => by
          rcases Multiset.mem_add.1 hx with h1 | h2
          · exact p.parts_pos (Multiset.mem_of_mem_filter h1)
          · rcases Multiset.mem_replicate.1 h2 with ⟨hne, hxd⟩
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
      have hd : durfee p = d := (Finset.mem_filter.1 hp).2
      simp only [R, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · have htot := sum_countGe_eq_sum p.parts.sup p.parts (fun _ hx => Multiset.le_sup hx)
        rw [p.parts_sum] at htot
        have hdsup : d ≤ p.parts.sup := hd ▸ durfee_le_sup p
        have hpart : Finset.Icc 1 p.parts.sup = Finset.Icc 1 d ∪ Finset.Icc (d + 1) p.parts.sup := by
          ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [hpart, Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 => by
          have := (Finset.mem_Icc.1 h1).2; have := (Finset.mem_Icc.1 h2).1; omega)] at htot
        have hle1 : d * d ≤ ∑ j ∈ Finset.Icc 1 d, countGe p.parts j := by
          calc d * d = ∑ _j ∈ Finset.Icc 1 d, d := by simp [Nat.card_Icc]
            _ ≤ ∑ j ∈ Finset.Icc 1 d, countGe p.parts j :=
                Finset.sum_le_sum fun j hj => le_trans (hd ▸ durfee_le_countGe p) (countGe_antitone p.parts (Finset.mem_Icc.1 hj).2)
        change (∑ j ∈ Finset.Icc (d + 1) p.parts.sup, countGe p.parts j) < n - d * d + 1
        omega
      · intro x hx
        rcases Multiset.mem_map.1 hx with ⟨j, hj, rfl⟩
        exact le_trans (countGe_antitone p.parts (Finset.mem_Icc.1 (show j ∈ Finset.Icc (d + 1) p.parts.sup from hj)).1) (hd ▸ countGe_durfee_succ_le p)
      · intro x hx
        rcases Multiset.mem_add.1 hx with h1 | h2
        · have := (Multiset.mem_filter.1 h1).2; omega
        · rw [(Multiset.mem_replicate.1 h2).2]
    ·
      intro p₁ hp₁ p₂ hp₂ heq
      have hd₁ : durfee p₁ = d := (Finset.mem_filter.1 hp₁).2
      have hd₂ : durfee p₂ = d := (Finset.mem_filter.1 hp₂).2
      have hAeq : ((Finset.Icc (d + 1) p₁.parts.sup).val.map (countGe p₁.parts)) =
          ((Finset.Icc (d + 1) p₂.parts.sup).val.map (countGe p₂.parts)) :=
        congrArg (fun t => t.2.1.parts) heq
      have hBeq : (p₁.parts.filter (· < d) + Multiset.replicate (countGe p₁.parts d - d) d) =
          (p₂.parts.filter (· < d) + Multiset.replicate (countGe p₂.parts d - d) d) :=
        congrArg (fun t => t.2.2.parts) heq
      apply Nat.Partition.ext; ext x
      by_cases hxlt : x < d
      · have hc := congrArg (fun M => M.count x) hBeq
        simp only [Multiset.count_add, Multiset.count_filter, if_pos hxlt, Multiset.count_replicate,
          if_neg (Ne.symm (ne_of_lt hxlt)), add_zero] at hc
        exact hc
      · by_cases hxd : x = d
        · subst hxd
          have hcd : countGe p₁.parts x = countGe p₂.parts x := by
            have hc := congrArg (fun M => M.count x) hBeq
            simp only [Multiset.count_add, Multiset.count_filter, if_neg (lt_irrefl x),
              Multiset.count_replicate_self, zero_add] at hc
            have h1 := hd₁ ▸ durfee_le_countGe p₁; have h2 := hd₂ ▸ durfee_le_countGe p₂; omega
          have hc1 : countGe p₁.parts (x + 1) = countGe p₂.parts (x + 1) := by
            have hsupA := congrArg Multiset.sup hAeq
            have hsup_eq : ∀ (p : Nat.Partition n), durfee p = x →
                ((Finset.Icc (x + 1) p.parts.sup).val.map (countGe p.parts)).sup = countGe p.parts (x + 1) := fun p hp => by
              by_cases hlt : p.parts.sup < x + 1
              · rw [countGe_eq_zero_of_sup_lt p.parts hlt]
                have : Finset.Icc (x + 1) p.parts.sup = ∅ := Finset.Icc_eq_empty (by omega)
                rw [this]; rfl
              · apply le_antisymm
                · rw [Multiset.sup_le]; intro y hy
                  rcases Multiset.mem_map.1 hy with ⟨j, hj, rfl⟩
                  exact countGe_antitone p.parts (Finset.mem_Icc.1 (show j ∈ Finset.Icc (x + 1) p.parts.sup from hj)).1
                · exact Multiset.le_sup (Multiset.mem_map.2 ⟨x + 1, Finset.mem_Icc.2 ⟨le_refl (x + 1), by omega⟩, rfl⟩)
            rw [hsup_eq p₁ hd₁, hsup_eq p₂ hd₂] at hsupA; exact hsupA
          rw [count_eq_countGe_sub, count_eq_countGe_sub, hcd, hc1]
        ·
          have hcg_gt : ∀ j ≥ d + 1, countGe p₁.parts j = countGe p₂.parts j := fun j hj => by
            have hiff : ∀ (p : Nat.Partition n) (k : ℕ), 1 ≤ k →
                (j - d ≤ countGe ((Finset.Icc (d + 1) p.parts.sup).val.map (countGe p.parts)) k ↔
                  k ≤ countGe p.parts j) := fun p k hk => by
              have hfilt : countGe ((Finset.Icc (d + 1) p.parts.sup).val.map (countGe p.parts)) k =
                  ((Finset.Icc (d + 1) p.parts.sup).filter (fun i => k ≤ countGe p.parts i)).card := by
                simp only [countGe, Multiset.filter_map, Multiset.card_map]; rfl
              rw [hfilt]; constructor
              · intro hle; by_contra hlt; push Not at hlt
                have hsub : (Finset.Icc (d + 1) p.parts.sup).filter (fun i => k ≤ countGe p.parts i) ⊆
                    Finset.Ico (d + 1) j := by
                  intro i hi; have hi' := Finset.mem_filter.1 hi
                  refine Finset.mem_Ico.2 ⟨(Finset.mem_Icc.1 hi'.1).1, ?_⟩
                  by_contra hge; push Not at hge
                  have := countGe_antitone p.parts hge; omega
                have hc := Finset.card_le_card hsub; rw [Nat.card_Ico] at hc; omega
              · intro hle
                have hjsup : j ≤ p.parts.sup := by
                  by_contra hgt; push Not at hgt; have := countGe_eq_zero_of_sup_lt p.parts hgt; omega
                have hsub : Finset.Icc (d + 1) j ⊆
                    (Finset.Icc (d + 1) p.parts.sup).filter (fun i => k ≤ countGe p.parts i) := by
                  intro i hi; have hi' := Finset.mem_Icc.1 hi
                  exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hi'.1, le_trans hi'.2 hjsup⟩,
                    le_trans hle (countGe_antitone p.parts hi'.2)⟩
                have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
            apply le_antisymm
            · by_cases h0 : countGe p₁.parts j = 0; · omega
              exact (hiff p₂ _ (by omega)).1 (hAeq ▸ (hiff p₁ _ (by omega)).2 (le_refl _))
            · by_cases h0 : countGe p₂.parts j = 0; · omega
              exact (hiff p₁ _ (by omega)).1 (hAeq.symm ▸ (hiff p₂ _ (by omega)).2 (le_refl _))
          rw [count_eq_countGe_sub, count_eq_countGe_sub, hcg_gt x (by omega), hcg_gt (x + 1) (by omega)]
    ·
      intro t ht
      simp only [R, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases t with ⟨a, p₁, p₂⟩
      dsimp only at ht
      rcases ht with ⟨ha, hp₁_le, hp₂_le⟩
      let top : Multiset ℕ := (Finset.Icc 1 d).val.map (fun i => d + countGe p₁.parts i)
      let P : Multiset ℕ := top + p₂.parts
      have hPpos : ∀ x ∈ P, 0 < x := fun x hx => by
        rcases Multiset.mem_add.1 hx with h1 | h2
        · rcases Multiset.mem_map.1 h1 with ⟨i, hi, rfl⟩
          have hi' := Finset.mem_Icc.1 (show i ∈ Finset.Icc 1 d from hi); omega
        · exact p₂.parts_pos h2
      have hPsum : P.sum = n := by
        have htop : top.sum = d * d + a := by
          change ∑ i ∈ Finset.Icc 1 d, (d + countGe p₁.parts i) = d * d + a
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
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
        have htop_f : (top.filter (j ≤ ·)).card = ((Finset.Icc 1 d).filter (fun i => j - d ≤ countGe p₁.parts i)).card := by
          simp only [top, Multiset.filter_map, Multiset.card_map]
          change ((Finset.Icc 1 d).val.filter (fun i => j ≤ d + countGe p₁.parts i)).card =
            ((Finset.Icc 1 d).val.filter (fun i => j - d ≤ countGe p₁.parts i)).card
          congr 1; exact Multiset.filter_congr fun i _ => by omega
        have hconj_f : (conjM p₁.parts).filter (j - d ≤ ·) =
            ((Finset.Icc 1 p₁.parts.sup).filter (fun i => j - d ≤ countGe p₁.parts i)).val.map (countGe p₁.parts) := by
          simp [conjM, Multiset.filter_map, Finset.filter_val]
        rw [htop_f, hconj_f, Multiset.card_map]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
        have hsup1 : p₁.parts.sup ≤ d := Multiset.sup_le.2 hp₁_le
        constructor
        · rintro ⟨⟨hi1, hid⟩, hle⟩
          refine ⟨⟨hi1, ?_⟩, hle⟩
          by_contra hgt; push Not at hgt; have := countGe_eq_zero_of_sup_lt p₁.parts hgt; omega
        · rintro ⟨⟨hi1, hisup⟩, hle⟩; exact ⟨⟨hi1, le_trans hisup hsup1⟩, hle⟩
      have hq_durfee : durfee q = d := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have h1 : durfee q ≤ countGe P (durfee q) := durfee_le_countGe q
          have h2 := countGe_antitone P (show d + 1 ≤ durfee q by omega)
          have h3 : countGe P (d + 1) ≤ d := by
            rw [hq_cd1 (d + 1) (le_refl _)]
            have hle := Multiset.card_le_card (Multiset.filter_le (d + 1 - d ≤ ·) (conjM p₁.parts))
            rw [conjM_card] at hle
            exact le_trans hle (Multiset.sup_le.2 hp₁_le)
          omega
        · by_cases hd0 : d = 0; · omega
          have hdsup : d ≤ P.sup := by
            have hmem : d + countGe p₁.parts 1 ∈ P :=
              Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨1, Finset.mem_Icc.2 ⟨le_refl 1, by omega⟩, rfl⟩))
            exact le_trans (Nat.le_add_right _ _) (Multiset.le_sup hmem)
          unfold durfee; dsimp only [q]
          exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hdsup⟩, by rw [hq_cd]; omega⟩)
      refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq_durfee⟩, ?_⟩
      have hA_rec : (Finset.Icc (d + 1) P.sup).val.map (countGe P) = p₁.parts := by
        have hPsup : P.sup = d + (conjM p₁.parts).sup := by
          rw [conjM_sup p₁.parts fun _ hx => p₁.parts_pos hx]
          by_cases hd0 : d = 0
          · subst hd0
            have hp10 : p₁.parts = 0 := by
              by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
              have := p₁.parts_pos hx; have := hp₁_le x hx; omega
            have hp20 : p₂.parts = 0 := by
              by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
              have := p₂.parts_pos hx; have := hp₂_le x hx; omega
            simp [P, top, hp10, hp20]
          · apply le_antisymm
            · rw [Multiset.sup_le]; intro x hx
              rcases Multiset.mem_add.1 hx with h1 | h2
              · rcases Multiset.mem_map.1 h1 with ⟨i, _, rfl⟩
                unfold countGe
                have := Multiset.card_le_card (Multiset.filter_le (i ≤ ·) p₁.parts); omega
              · have := hp₂_le x h2; omega
            · have hmem : d + countGe p₁.parts 1 ∈ P :=
                Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨1, Finset.mem_Icc.2 ⟨le_refl 1, by omega⟩, rfl⟩))
              have hc1 : countGe p₁.parts 1 = p₁.parts.card := by
                rw [countGe, Multiset.filter_eq_self.2 fun x hx => show 1 ≤ x from p₁.parts_pos hx]
              rw [← hc1]; exact Multiset.le_sup hmem
        have hmap_eq : (Finset.Icc (d + 1) P.sup).val.map (countGe P) = conjM (conjM p₁.parts) := by
          rw [hPsup]; conv_rhs => rw [conjM]
          have hshift : Finset.Icc (d + 1) (d + (conjM p₁.parts).sup) =
              (Finset.Icc 1 (conjM p₁.parts).sup).image (d + ·) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_image]
            constructor
            · intro hj; exact ⟨j - d, ⟨by omega, by omega⟩, by omega⟩
            · rintro ⟨i, hi, rfl⟩; omega
          rw [hshift, Finset.image_val_of_injOn (fun _ _ _ _ h => by omega), Multiset.map_map]
          refine Multiset.map_congr rfl fun i hi => ?_
          have hi1 := (Finset.mem_Icc.1 (show i ∈ Finset.Icc 1 (conjM p₁.parts).sup from hi)).1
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
        · simp [hx, Multiset.count_replicate, Ne.symm (ne_of_lt hx)]
        · by_cases hxd : x = d
          · subst hxd; simp [Multiset.count_replicate_self]
          · simp only [Multiset.count_add, Multiset.count_filter, if_neg hx, Multiset.count_replicate,
              if_neg (Ne.symm hxd), add_zero]
            symm; exact Multiset.count_eq_zero.2 fun hmem => absurd (hp₂_le x hmem) (by omega)
      exact sigma_part_ext hA_rec hB_rec
    ·
      intro p hp
      have hd : durfee p = d := (Finset.mem_filter.1 hp).2
      have hAcard : ((Finset.Icc (d + 1) p.parts.sup).val.map (countGe p.parts)).card = p.parts.sup - d := by
        simp [Nat.card_Icc]
      have hBcard : (p.parts.filter (· < d) + Multiset.replicate (countGe p.parts d - d) d).card = p.parts.card - d := by
        rw [Multiset.card_add, Multiset.card_replicate]
        have hdecomp : p.parts.card = (p.parts.filter (· < d)).card + countGe p.parts d := by
          rw [countGe, ← Multiset.card_add]
          congr 1; ext x; simp only [Multiset.count_add, Multiset.count_filter]
          by_cases hx : x < d
          · rw [if_pos hx, if_neg (by omega), add_zero]
          · rw [if_neg hx, if_pos (by omega), zero_add]
        have hdc : d ≤ countGe p.parts d := hd ▸ durfee_le_countGe p
        omega
      dsimp only
      rw [hAcard, hBcard]
      have hdsup : d ≤ p.parts.sup := hd ▸ durfee_le_sup p
      have hdcard : d ≤ p.parts.card := hd ▸ durfee_le_card p
      have hrank : rank p = ((p.parts.sup - d : ℕ) : ℤ) - ((p.parts.card - d : ℕ) : ℤ) := by
        simp only [rank, Int.ofNat_sub hdsup, Int.ofNat_sub hdcard]; ring
      rw [hrank, zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
        ← inv_pow, Units.val_pow_eq_pow_val]
  ·
    rw [mul_comm _ (PowerSeries.X ^ (d * d)), PowerSeries.coeff_X_pow_mul', if_neg hdn]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hd : durfee p = d := (Finset.mem_filter.1 hp).2
    have := durfee_sq_le p; rw [hd] at this; exact absurd this hdn
noncomputable def invOneSubPS (a : K) (m : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n => if m = 0 then 0 else if m ∣ n then a ^ (n / m) else 0
lemma one_sub_mul_invOneSubPS (a : K) {m : ℕ} (hm : 0 < m) :
    (1 - PowerSeries.C a * PowerSeries.X ^ m) * invOneSubPS a m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  simp only [invOneSubPS, PowerSeries.coeff_mk, if_neg (Nat.ne_of_gt hm)]
  by_cases hmn : m ≤ n
  · rw [if_pos hmn]
    have hn0 : n ≠ 0 := by omega
    rw [if_neg hn0]
    by_cases hd : m ∣ n
    · have hd' : m ∣ n - m := Nat.dvd_sub hd (dvd_refl m)
      rw [if_pos hd, if_pos hd']
      have hdiv : n / m = (n - m) / m + 1 := by
        rcases hd with ⟨k, rfl⟩
        have hk : 1 ≤ k := by nlinarith
        have hsub : m * k - m = m * (k - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hsub, Nat.mul_div_right _ hm, Nat.mul_div_right _ hm]; omega
      rw [hdiv, pow_succ', sub_self]
    · have hd' : ¬ (m ∣ n - m) := fun h => hd (by
        rcases h with ⟨k, hk⟩; exact ⟨k + 1, by rw [mul_add, mul_one]; omega⟩)
      rw [if_neg hd, if_neg hd', mul_zero, sub_zero]
  · rw [if_neg hmn, mul_zero, sub_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0, if_neg]; intro hd
      rcases hd with ⟨k, rfl⟩
      have hk : k ≠ 0 := fun h0 => hn0 (by simp [h0])
      have : m ≤ m * k := Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hk)
      omega
private noncomputable def pfPolyG' (d : ℕ) : Polynomial (Polynomial ℤ) :=
  let P := Polynomial ℤ
  let q' : P := Polynomial.X
  let qP' : ℕ → P := fun m => ∏ j ∈ Finset.range m, (1 - q' ^ (j + 1))
  let qP_div' : ℕ → ℕ → P := fun a b => ∏ j ∈ Finset.Ico a b, (1 - q' ^ (j + 1))
  let linF' : ℕ → Polynomial P := fun j =>
    Polynomial.C (1 + q' ^ (2 * j)) - Polynomial.C (q' ^ j) * Polynomial.X
  Polynomial.C (qP_div' d (2 * d)) * (∏ j ∈ Finset.Icc 1 d, linF' j) +
  ∑ n ∈ Finset.Icc 1 d,
    Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
      qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
    (Polynomial.C (2 : P) - Polynomial.X) *
    (∏ j ∈ (Finset.Icc 1 d).erase n, linF' j) -
  Polynomial.C (qP' d * qP' (2 * d))
private lemma pfPolyG'_eq_zero (d : ℕ) : pfPolyG' d = 0 := by
  let R := LaurentPolynomial ℤ
  let q : R := (laurentT : R)
  let qP : ℕ → R := fun m => ∏ j ∈ Finset.range m, (1 - q ^ (j + 1))
  let qP_div : ℕ → ℕ → R := fun a b => ∏ j ∈ Finset.Ico a b, (1 - q ^ (j + 1))
  have hqP_split : ∀ a b, a ≤ b → qP b = qP a * qP_div a b := fun a b hab => by
    dsimp [qP, qP_div]
    rw [← Finset.prod_union (Finset.disjoint_left.2 fun x h1 h2 => by
      have := Finset.mem_range.1 h1; have := (Finset.mem_Ico.1 h2).1; omega)]
    congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  let linF : ℕ → Polynomial R := fun j =>
    Polynomial.C (1 + q ^ (2 * j)) - Polynomial.C (q ^ j) * Polynomial.X
  let G : Polynomial R :=
    Polynomial.C (qP_div d (2 * d)) * (∏ j ∈ Finset.Icc 1 d, linF j) +
    ∑ n ∈ Finset.Icc 1 d,
      Polynomial.C ((if Even n then (1 : R) else -1) * q ^ (n * (n + 1) / 2) *
        qP_div (d - n) d * qP_div (d + n) (2 * d) * (1 + q ^ n)) *
      (Polynomial.C (2 : R) - Polynomial.X) *
      (∏ j ∈ (Finset.Icc 1 d).erase n, linF j) -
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
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have := hdeg_prod (Finset.Icc 1 d); rw [Nat.card_Icc] at this; rw [Polynomial.natDegree_C]; omega
    · refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun n hn => ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 : (Polynomial.C ((if Even n then (1 : R) else -1) * q ^ (n * (n + 1) / 2) *
          qP_div (d - n) d * qP_div (d + n) (2 * d) * (1 + q ^ n)) * (Polynomial.C (2 : R) - Polynomial.X)).natDegree ≤ 1 :=
        le_trans Polynomial.natDegree_mul_le (by
          have : (Polynomial.C (2 : R) - Polynomial.X).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1) (by rw [Polynomial.natDegree_X]))
          rw [Polynomial.natDegree_C]; omega)
      have h2 := hdeg_prod ((Finset.Icc 1 d).erase n)
      rw [Finset.card_erase_of_mem hn, Nat.card_Icc] at h2
      have hd1 : 1 ≤ d := by have := Finset.mem_Icc.1 hn; omega
      omega
  let Xk : ℕ → R := fun k => ((laurentT ^ (k : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) +
    ((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R)
  have hlin_eval : ∀ j k : ℕ, Polynomial.eval (Xk k) (linF j) =
      (1 - ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R)) *
      (1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R)) := fun j k => by
    simp only [linF, Xk, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hq_j : q ^ j = ((laurentT ^ (j : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) := by
      rw [zpow_natCast]; simp [q]
    have hq_2j : q ^ (2 * j) = ((laurentT ^ ((2 * j : ℕ) : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) := by
      rw [zpow_natCast]; simp [q]
    have h1 : q ^ j * ((laurentT ^ (k : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) =
        ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R) := by
      rw [hq_j, ← Units.val_mul, ← zpow_add]
    have h2 : q ^ j * ((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R) =
        ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R) := by
      rw [hq_j, ← Units.val_mul, ← zpow_add]; rfl
    have h3 : ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R) *
        ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R) = q ^ (2 * j) := by
      rw [← Units.val_mul, ← zpow_add, hq_2j]
      congr 2; push_cast; ring
    rw [← h3, ← h1, ← h2]; ring
  have hG_eval : ∀ k ∈ Finset.range (d + 1), Polynomial.eval (Xk k) G = 0 := by
    intro k hk; have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    simp only [G, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_finsetSum]
    by_cases hk0 : k = 0
    · subst hk0
      have hX0 : Xk 0 = 2 := by simp [Xk]; ring
      rw [hX0, sub_self]
      have hsum0 : ∑ n ∈ Finset.Icc 1 d,
          ((if Even n then (1 : R) else -1) * q ^ (n * (n + 1) / 2) * qP_div (d - n) d *
            qP_div (d + n) (2 * d) * (1 + q ^ n)) * 0 * ∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval 2 (linF j) = 0 :=
        Finset.sum_eq_zero fun _ _ => by ring
      rw [hsum0, add_zero]
      have hprod0 : ∏ j ∈ Finset.Icc 1 d, Polynomial.eval (2 : R) (linF j) = qP d * qP d := by
        have h1 : ∀ j ∈ Finset.Icc 1 d, Polynomial.eval (2 : R) (linF j) = (1 - q ^ j) * (1 - q ^ j) := fun j _ => by
          simp only [linF, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          rw [mul_comm 2 j, pow_mul]; ring
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
        have hreidx : ∏ j ∈ Finset.Icc 1 d, (1 - q ^ j) = qP d := by
          dsimp [qP]; refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; have := Finset.mem_Icc.1 hj; exact Finset.mem_range.2 (by omega)
          · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Icc.1 hj₁; have := Finset.mem_Icc.1 hj₂; omega
          · intro i hi; have := Finset.mem_range.1 hi; exact ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; have := Finset.mem_Icc.1 hj; congr 2; omega
        rw [hreidx]
      rw [hprod0, ← mul_assoc, mul_comm (qP_div d (2 * d)), ← hqP_split d (2 * d) (by omega), mul_comm, sub_self]
    · have hk1 : 1 ≤ k := by omega
      have hlin_kk : Polynomial.eval (Xk k) (linF k) = 0 := by
        rw [hlin_eval k k, sub_self, zpow_zero, Units.val_one, sub_self, mul_zero]
      have hfirst0 : ∏ j ∈ Finset.Icc 1 d, Polynomial.eval (Xk k) (linF j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨hk1, hkd⟩) hlin_kk
      rw [hfirst0, mul_zero, zero_add]
      rw [Finset.sum_eq_single k]
      ·
        have herase : ∏ j ∈ (Finset.Icc 1 d).erase k, Polynomial.eval (Xk k) (linF j) =
            (∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R))) *
            (∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R))) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => hlin_eval j k
        have hfac1 : (1 + q ^ k) * (2 - Xk k) =
            -((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R) * (1 - q ^ k) * (1 - q ^ (2 * k)) := by
          dsimp [Xk]
          have hq_k : q ^ k = ((laurentT ^ (k : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) := by simp [q, zpow_natCast]
          have hq_2k : q ^ (2 * k) = q ^ k * q ^ k := by rw [two_mul, pow_add]
          have hinv : ((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R) * q ^ k = 1 := by
            rw [hq_k, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
          rw [hq_2k, ← hq_k]
          calc (1 + q ^ k) * (2 - (q ^ k + ((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R)))
              = (1 + q ^ k) * (2 * (((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R) * q ^ k) -
                  q ^ k * (((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R) * q ^ k) -
                  ((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R)) := by rw [hinv]; ring
            _ = _ := by ring
        have hfac2 : (1 - q ^ (2 * k)) *
            ∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R)) =
            qP_div k (d + k) := by
          have h2k : 1 - q ^ (2 * k) = 1 - ((laurentT ^ ((k : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R) := by
            congr 1; simp [q, two_mul, zpow_natCast, pow_add, zpow_add]
          rw [h2k, Finset.mul_prod_erase (Finset.Icc 1 d) (fun j => 1 - ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R))
            (Finset.mem_Icc.2 ⟨hk1, hkd⟩)]
          dsimp [qP_div]
          refine Finset.prod_bij (fun j _ => j + k - 1) ?_ ?_ ?_ ?_
          · intro j hj; have := Finset.mem_Icc.1 hj; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
          · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Icc.1 hj₁; have := Finset.mem_Icc.1 hj₂; omega
          · intro i hi; have := Finset.mem_Ico.1 hi; exact ⟨i + 1 - k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; have := Finset.mem_Icc.1 hj
            congr 1
            have : ((j : ℤ) + k) = ((j + k - 1 + 1 : ℕ) : ℤ) := by omega
            rw [this, zpow_natCast]; simp [q]
        have hfac3 : ∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R)) =
            (if Even (k - 1) then (1 : R) else -1) *
              ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) *
              qP (k - 1) * qP (d - k) := by
          have hsplitE : (Finset.Icc 1 d).erase k = Finset.Ico 1 k ∪ Finset.Icc (k + 1) d := by
            ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
          rw [hsplitE, Finset.prod_union (Finset.disjoint_left.2 fun _ h1 h2 => by
            have := (Finset.mem_Ico.1 h1).2; have := (Finset.mem_Icc.1 h2).1; omega)]
          have hhi : ∏ j ∈ Finset.Icc (k + 1) d, (1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R)) = qP (d - k) := by
            dsimp [qP]; refine Finset.prod_bij (fun j _ => j - k - 1) ?_ ?_ ?_ ?_
            · intro j hj; have := Finset.mem_Icc.1 hj; exact Finset.mem_range.2 (by omega)
            · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Icc.1 hj₁; have := Finset.mem_Icc.1 hj₂; omega
            · intro i hi; have := Finset.mem_range.1 hi; exact ⟨k + i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; have := Finset.mem_Icc.1 hj
              congr 1; have : ((j : ℤ) - k) = ((j - k - 1 + 1 : ℕ) : ℤ) := by omega
              rw [this, zpow_natCast]; simp [q]
          have hlo : ∏ j ∈ Finset.Ico 1 k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R)) =
              (if Even (k - 1) then (1 : R) else -1) *
                ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) * qP (k - 1) := by
            have hterm : ∀ j ∈ Finset.Ico 1 k,
                1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R) =
                  (-((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R)) * (1 - q ^ (k - j)) := fun j hj => by
              have hjk : j < k := (Finset.mem_Ico.1 hj).2
              have hmul : ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R) * q ^ (k - j) = 1 := by
                have : q ^ (k - j) = ((laurentT ^ ((k - j : ℕ) : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) := by simp [q, zpow_natCast]
                rw [this, ← Units.val_mul, ← zpow_add]
                have : (j : ℤ) - k + ((k - j : ℕ) : ℤ) = 0 := by omega
                rw [this, zpow_zero, Units.val_one]
              calc 1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R)
                  = ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R) * q ^ (k - j) -
                    ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R) := by rw [hmul]
                _ = _ := by ring
            rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
            have hneg : ∏ j ∈ Finset.Ico 1 k, (-((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R)) =
                (if Even (k - 1) then (1 : R) else -1) *
                  ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) := by
              have hneg1 : ∀ j ∈ Finset.Ico 1 k, (-((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R)) =
                  (-1 : R) * ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R) := fun _ _ => by ring
              rw [Finset.prod_congr rfl hneg1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
              congr 1
              · by_cases he : Even (k - 1)
                · rw [if_pos he, he.neg_one_pow]
                · rw [if_neg he, (Nat.not_even_iff_odd.1 he).neg_one_pow]
              · have hpu : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
                    ∏ j ∈ s, ((laurentT ^ f j : (LaurentPolynomial ℤ)ˣ) : R) =
                    ((laurentT ^ (∑ j ∈ s, f j) : (LaurentPolynomial ℤ)ˣ) : R) := fun s f => by
                  induction s using Finset.induction_on with
                  | empty => simp
                  | insert a s ha ih =>
                    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Units.val_mul, ← zpow_add]
                rw [hpu]
                congr 2
                have hsum_exp : ∑ j ∈ Finset.Ico 1 k, ((j : ℤ) - k) = -(k * (k - 1) / 2 : ℕ) := by
                  have hnat : ∀ m : ℕ, ∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - (m + 1 : ℕ)) = -(((m + 1) * m / 2 : ℕ) : ℤ) := by
                    intro m; induction m with
                    | zero => simp
                    | succ m ih =>
                      have hI : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
                        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                      rw [hI, Finset.sum_insert (by simp)]
                      have hshift : ∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - (m + 2 : ℕ)) =
                          (∑ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - (m + 1 : ℕ))) - (m : ℤ) := by
                        have hsub : ∀ j ∈ Finset.Ico 1 (m + 1), ((j : ℤ) - (m + 2 : ℕ)) = ((j : ℤ) - (m + 1 : ℕ)) - 1 := fun _ _ => by
                          push_cast; ring
                        rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico]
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
              · intro j hj; have := Finset.mem_Ico.1 hj; exact Finset.mem_range.2 (by omega)
              · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Ico.1 hj₁; have := Finset.mem_Ico.1 hj₂; omega
              · intro i hi; have := Finset.mem_range.1 hi; exact ⟨k - i - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
              · intro j hj; have := Finset.mem_Ico.1 hj; congr 2; omega
            rw [hneg, hqpk]
          rw [hlo, hhi]
        have hsgn : (if Even k then (1 : R) else -1) * (-1 : R) * (if Even (k - 1) then (1 : R) else -1) = 1 := by
          have hev : Even (k - 1) ↔ ¬ Even k := by
            rcases Nat.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
            · constructor
              · rintro ⟨v, hv⟩; omega
              · intro h'; exact absurd ⟨u, hu⟩ h'
            · constructor
              · intro _ ⟨v, hv⟩; omega
              · intro _; exact ⟨u, by omega⟩
          by_cases hk_ev : Even k
          · rw [if_pos hk_ev, if_neg (fun h' => hev.1 h' hk_ev)]; ring
          · rw [if_neg hk_ev, if_pos (hev.2 hk_ev)]; ring
        have hqpow : q ^ (k * (k + 1) / 2) *
            ((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R) *
            ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) = 1 := by
          have hq_tri : q ^ (k * (k + 1) / 2) = ((laurentT ^ ((k * (k + 1) / 2 : ℕ) : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) := by
            rw [zpow_natCast]; simp [q]
          rw [hq_tri, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
          have htri_id : k * (k + 1) / 2 = k + k * (k - 1) / 2 := by
            have : k * (k + 1) = k * (k - 1) + 2 * k := by
              obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
              rw [Nat.add_sub_cancel]; ring
            rw [this, Nat.add_mul_div_left _ _ (by norm_num)]; omega
          have hexp : ((k * (k + 1) / 2 : ℕ) : ℤ) + -(k : ℤ) + -(k * (k - 1) / 2 : ℕ) = 0 := by omega
          rw [hexp, zpow_zero, Units.val_one]
        have hqPk : qP (k - 1) * (1 - q ^ k) = qP k := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          simp [qP, Finset.prod_range_succ]
        have hqP_prod : qP_div (d - k) d * qP_div (d + k) (2 * d) * (1 - q ^ k) * qP_div k (d + k) * qP (k - 1) * qP (d - k) =
            qP d * qP (2 * d) := by
          calc qP_div (d - k) d * qP_div (d + k) (2 * d) * (1 - q ^ k) * qP_div k (d + k) * qP (k - 1) * qP (d - k)
              = (qP (d - k) * qP_div (d - k) d) * ((qP (k - 1) * (1 - q ^ k)) * qP_div k (d + k) * qP_div (d + k) (2 * d)) := by ring
            _ = qP d * (qP k * qP_div k (d + k) * qP_div (d + k) (2 * d)) := by
                  rw [← hqP_split (d - k) d (by omega), hqPk]
            _ = qP d * (qP (d + k) * qP_div (d + k) (2 * d)) := by rw [← hqP_split k (d + k) (by omega)]
            _ = qP d * qP (2 * d) := by rw [← hqP_split (d + k) (2 * d) (by omega)]
        rw [herase]
        calc ((if Even k then (1 : R) else -1) * q ^ (k * (k + 1) / 2) * qP_div (d - k) d *
                qP_div (d + k) (2 * d) * (1 + q ^ k)) * (2 - Xk k) *
              ((∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R))) *
                ∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R))) -
              qP d * qP (2 * d)
            = (if Even k then (1 : R) else -1) * q ^ (k * (k + 1) / 2) * qP_div (d - k) d *
                qP_div (d + k) (2 * d) * ((1 + q ^ k) * (2 - Xk k)) *
                (∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R))) *
                (∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) - k) : (LaurentPolynomial ℤ)ˣ) : R))) -
              qP d * qP (2 * d) := by ring
          _ = ((if Even k then (1 : R) else -1) * (-1) * (if Even (k - 1) then (1 : R) else -1)) *
                (q ^ (k * (k + 1) / 2) * ((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R) *
                  ((laurentT ^ (-(k * (k - 1) / 2 : ℕ) : ℤ) : (LaurentPolynomial ℤ)ˣ) : R)) *
                (qP_div (d - k) d * qP_div (d + k) (2 * d) * (1 - q ^ k) *
                  ((1 - q ^ (2 * k)) * ∏ j ∈ (Finset.Icc 1 d).erase k, (1 - ((laurentT ^ ((j : ℤ) + k) : (LaurentPolynomial ℤ)ˣ) : R))) *
                  qP (k - 1) * qP (d - k)) - qP d * qP (2 * d) := by rw [hfac1, hfac3]; ring
          _ = 1 * 1 * (qP d * qP (2 * d)) - qP d * qP (2 * d) := by rw [hsgn, hqpow, hfac2, hqP_prod]
          _ = 0 := by ring
      · intro n _ hnk
        have hmem : k ∈ (Finset.Icc 1 d).erase n := Finset.mem_erase.2 ⟨Ne.symm hnk, Finset.mem_Icc.2 ⟨hk1, hkd⟩⟩
        rw [Finset.prod_eq_zero hmem hlin_kk, mul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.2 ⟨hk1, hkd⟩) hnot
  have hXk_inj : Set.InjOn Xk (Finset.range (d + 1)) := by
    let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let ψ : R →+* ℚ := laurentEvalHom u2
    have hψ : ∀ k : ℕ, ψ (Xk k) = (2 : ℚ) ^ k + ((2 : ℚ) ^ k)⁻¹ := fun k => by
      dsimp [Xk, ψ]
      rw [map_add]
      have h1 : ψ ((laurentT ^ (k : ℤ) : (LaurentPolynomial ℤ)ˣ) : R) = (2 : ℚ) ^ k := by
        have := congrArg Units.val (map_zpow (Units.map ψ.toMonoidHom) laurentT (k : ℤ))
        rw [laurentEvalHom_laurentT] at this
        simpa [u2, zpow_natCast] using this
      have h2 : ψ ((laurentT ^ (-(k : ℤ)) : (LaurentPolynomial ℤ)ˣ) : R) = ((2 : ℚ) ^ k)⁻¹ := by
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
    exact hstrict.injective (by rw [← hψ a, ← hψ b, hab])
  have hG_zero : G = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' G ((Finset.range (d + 1)).image Xk) ?_ ?_
    · intro x hx; rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩; exact hG_eval k hk
    · rw [Finset.card_image_of_injOn hXk_inj, Finset.card_range]; omega
  let P := Polynomial ℤ
  let q' : P := Polynomial.X
  let qP' : ℕ → P := fun m => ∏ j ∈ Finset.range m, (1 - q' ^ (j + 1))
  let qP_div' : ℕ → ℕ → P := fun a b => ∏ j ∈ Finset.Ico a b, (1 - q' ^ (j + 1))
  let linF' : ℕ → Polynomial P := fun j =>
    Polynomial.C (1 + q' ^ (2 * j)) - Polynomial.C (q' ^ j) * Polynomial.X
  let G' : Polynomial P :=
    Polynomial.C (qP_div' d (2 * d)) * (∏ j ∈ Finset.Icc 1 d, linF' j) +
    ∑ n ∈ Finset.Icc 1 d,
      Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
        qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
      (Polynomial.C (2 : P) - Polynomial.X) *
      (∏ j ∈ (Finset.Icc 1 d).erase n, linF' j) -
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
    have h1 : φ (Polynomial.C (qP_div' d (2 * d)) * (∏ j ∈ Finset.Icc 1 d, linF' j)) =
        Polynomial.C (qP_div d (2 * d)) * (∏ j ∈ Finset.Icc 1 d, linF j) := by
      rw [map_mul, hφC, hqPd_m]; congr 1
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ => hlin_m j
    have h2 : φ (∑ n ∈ Finset.Icc 1 d,
          Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
            qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
          (Polynomial.C (2 : P) - Polynomial.X) *
          (∏ j ∈ (Finset.Icc 1 d).erase n, linF' j)) =
        ∑ n ∈ Finset.Icc 1 d,
          Polynomial.C ((if Even n then (1 : R) else -1) * q ^ (n * (n + 1) / 2) *
            qP_div (d - n) d * qP_div (d + n) (2 * d) * (1 + q ^ n)) *
          (Polynomial.C (2 : R) - Polynomial.X) *
          (∏ j ∈ (Finset.Icc 1 d).erase n, linF j) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_mul, map_sub, hφC, hφC, hφX, map_ofNat]
      congr 1
      · congr 1; congr 1
        simp only [map_mul, map_add, map_one, map_pow, hq', hqPd_m]
        split_ifs
        · simp
        · simp; ring
      · rw [map_prod]; exact Finset.prod_congr rfl fun j _ => hlin_m j
    have h3 : φ (Polynomial.C (qP' d * qP' (2 * d))) = Polynomial.C (qP d * qP (2 * d)) := by
      rw [hφC, map_mul, hqP_m, hqP_m]
    dsimp only [G', G]
    rw [map_sub, map_add, h1, h2, h3]
  show G' = 0
  exact Polynomial.map_injective Polynomial.toLaurent Polynomial.toLaurent_injective (by rw [hmapG', Polynomial.map_zero, hG_zero])
theorem qpochPSFinInv_mul_inv_pf (z : Kˣ) (d : ℕ) :
    qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d =
      qpochPSFinInv 1 d * qpochPSFinInv 1 d +
      ∑ n ∈ Finset.Icc 1 d,
        (if Even n then (1 : PowerSeries K) else -1) * PowerSeries.X ^ (n * (n + 1) / 2) *
          qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (d + n) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by
  let P := Polynomial ℤ
  let q' : P := Polynomial.X
  let qP' : ℕ → P := fun m => ∏ j ∈ Finset.range m, (1 - q' ^ (j + 1))
  let qP_div' : ℕ → ℕ → P := fun a b => ∏ j ∈ Finset.Ico a b, (1 - q' ^ (j + 1))
  let linF' : ℕ → Polynomial P := fun j =>
    Polynomial.C (1 + q' ^ (2 * j)) - Polynomial.C (q' ^ j) * Polynomial.X
  let G' : Polynomial P :=
    Polynomial.C (qP_div' d (2 * d)) * (∏ j ∈ Finset.Icc 1 d, linF' j) +
    ∑ n ∈ Finset.Icc 1 d,
      Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
        qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
      (Polynomial.C (2 : P) - Polynomial.X) *
      (∏ j ∈ (Finset.Icc 1 d).erase n, linF' j) -
    Polynomial.C (qP' d * qP' (2 * d))
  have hG'_zero : G' = 0 := pfPolyG'_eq_zero d
  let evQ : P →+* PowerSeries K := Polynomial.eval₂RingHom (Int.castRingHom (PowerSeries K)) PowerSeries.X
  let zsum : PowerSeries K := PowerSeries.C ((z : K) + ((z⁻¹ : Kˣ) : K))
  have hev0 : Polynomial.eval₂ evQ zsum G' = 0 := by rw [hG'_zero, Polynomial.eval₂_zero]
  have hevQ_X : evQ q' = PowerSeries.X := Polynomial.eval₂_X _ _
  have hev_qP : ∀ m, evQ (qP' m) = qpochPSFin (1 : K) m := fun m => by
    dsimp [qP', qpochPSFin]; simp [map_prod, map_sub, map_one, map_pow, hevQ_X]
  have hev_lin : ∀ j, Polynomial.eval₂ evQ zsum (linF' j) =
      (1 - PowerSeries.C (z : K) * PowerSeries.X ^ j) * (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ j) := fun j => by
    dsimp [linF', zsum]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simp only [map_add, map_one, map_pow, hevQ_X]
    have hmulz : PowerSeries.C (z : K) * PowerSeries.C ((z⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2j : (PowerSeries.X : PowerSeries K) ^ (2 * j) = PowerSeries.X ^ j * PowerSeries.X ^ j := by
      rw [two_mul, pow_add]
    rw [h2j]
    calc 1 + PowerSeries.X ^ j * PowerSeries.X ^ j - PowerSeries.X ^ j * (PowerSeries.C (z : K) + PowerSeries.C ((z⁻¹ : Kˣ) : K))
        = 1 + (PowerSeries.C (z : K) * PowerSeries.C ((z⁻¹ : Kˣ) : K)) * (PowerSeries.X ^ j * PowerSeries.X ^ j) -
            PowerSeries.X ^ j * (PowerSeries.C (z : K) + PowerSeries.C ((z⁻¹ : Kˣ) : K)) := by
              rw [hmulz, one_mul]
      _ = _ := by ring
  have hprod_lin : ∏ j ∈ Finset.Icc 1 d, Polynomial.eval₂ evQ zsum (linF' j) =
      qpochPSFin (z : K) d * qpochPSFin ((z⁻¹ : Kˣ) : K) d := by
    rw [Finset.prod_congr rfl fun j _ => hev_lin j, Finset.prod_mul_distrib]
    have hre : ∀ c : K, ∏ j ∈ Finset.Icc 1 d, (1 - PowerSeries.C c * PowerSeries.X ^ j) = qpochPSFin c d := fun c => by
      dsimp [qpochPSFin]; refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; have := Finset.mem_Icc.1 hj; exact Finset.mem_range.2 (by omega)
      · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_Icc.1 hj₁; have := Finset.mem_Icc.1 hj₂; omega
      · intro i hi; have := Finset.mem_range.1 hi; exact ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; have := Finset.mem_Icc.1 hj; rw [show j - 1 + 1 = j by omega]
    rw [hre, hre]
  have hev_qPd : ∀ a b, a ≤ b → qpochPSFin (1 : K) a * evQ (qP_div' a b) = qpochPSFin (1 : K) b := fun a b hab => by
    rw [← hev_qP a, ← hev_qP b, ← map_mul]; congr 1
    dsimp [qP', qP_div']
    rw [← Finset.prod_union (Finset.disjoint_left.2 fun x h1 h2 => by
      have := Finset.mem_range.1 h1; have := (Finset.mem_Ico.1 h2).1; omega)]
    congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  let M_inv : PowerSeries K :=
    qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
      qpochPSFinInv 1 d * qpochPSFinInv 1 (2 * d)
  let evH : Polynomial P →+* PowerSeries K := Polynomial.eval₂RingHom evQ zsum
  have hmul0 : M_inv * evH G' = 0 := by change M_inv * Polynomial.eval₂ evQ zsum G' = 0; rw [hev0, mul_zero]
  have hdiv_simp : ∀ a b, a ≤ b → qpochPSFinInv (1 : K) b * evQ (qP_div' a b) = qpochPSFinInv 1 a := fun a b hab => by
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
  have hprod_evH : evH (∏ j ∈ Finset.Icc 1 d, linF' j) = qpochPSFin (z : K) d * qpochPSFin ((z⁻¹ : Kˣ) : K) d := by
    rw [map_prod]; exact hprod_lin
  rw [hprod_evH] at hmul0
  have hsum_evH : ∑ n ∈ Finset.Icc 1 d,
      evH (Polynomial.C ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) *
          qP_div' (d - n) d * qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
        (Polynomial.C (2 : P) - Polynomial.X) *
        ∏ j ∈ (Finset.Icc 1 d).erase n, linF' j) =
      ∑ n ∈ Finset.Icc 1 d,
        evQ ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) * qP_div' (d - n) d *
            qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
          (evQ 2 - zsum) * ∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j) := by
    refine Finset.sum_congr rfl fun n _ => ?_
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
  have hT_sum : M_inv * ∑ n ∈ Finset.Icc 1 d,
      evQ ((if Even n then (1 : P) else -1) * q' ^ (n * (n + 1) / 2) * qP_div' (d - n) d *
          qP_div' (d + n) (2 * d) * (1 + q' ^ n)) *
        (evQ 2 - zsum) * ∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j) =
      ∑ n ∈ Finset.Icc 1 d,
        (if Even n then (1 : PowerSeries K) else -1) * PowerSeries.X ^ (n * (n + 1) / 2) *
          qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (d + n) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Icc.1 hn
    have hprod_er : (∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j)) *
        Polynomial.eval₂ evQ zsum (linF' n) = qpochPSFin (z : K) d * qpochPSFin ((z⁻¹ : Kˣ) : K) d := by
      rw [mul_comm, Finset.mul_prod_erase (Finset.Icc 1 d) (fun j => Polynomial.eval₂ evQ zsum (linF' j)) hn, hprod_lin]
    have hinv_er : qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
        (∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j)) =
        invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n := by
      have h1 := one_sub_mul_invOneSubPS (z : K) hn'.1
      have h2 := one_sub_mul_invOneSubPS ((z⁻¹ : Kˣ) : K) hn'.1
      calc qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
            (∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j))
          = qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
            (∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j)) *
            ((1 - PowerSeries.C (z : K) * PowerSeries.X ^ n) * invOneSubPS (z : K) n) *
            ((1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ n) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by
              rw [h1, h2, mul_one, mul_one]
        _ = qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
            ((∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j)) *
              Polynomial.eval₂ evQ zsum (linF' n)) *
            (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by rw [hev_lin n]; ring
        _ = (qpochPSFin (z : K) d * qpochPSFinInv (z : K) d) *
            (qpochPSFin ((z⁻¹ : Kˣ) : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d) *
            (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by rw [hprod_er]; ring
        _ = _ := by rw [qpochPSFin_mul_inv, qpochPSFin_mul_inv, one_mul, one_mul]
    have hcomb : (1 + PowerSeries.X ^ n) * (evQ 2 - zsum) *
        (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n) =
        (1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
          (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n := by
      have h2 : evQ (2 : P) = 2 := map_ofNat evQ 2
      have hnum : (1 + PowerSeries.X ^ n) * (2 - zsum) =
          (1 - PowerSeries.C (z : K)) * (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ n) +
          (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * (1 - PowerSeries.C (z : K) * PowerSeries.X ^ n) := by
        dsimp [zsum]; rw [map_add]
        have hzz : PowerSeries.C (z : K) * PowerSeries.C ((z⁻¹ : Kˣ) : K) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        calc (1 + PowerSeries.X ^ n) * (2 - (PowerSeries.C (z : K) + PowerSeries.C ((z⁻¹ : Kˣ) : K)))
            = (1 + PowerSeries.X ^ n) * (2 - PowerSeries.C (z : K) - PowerSeries.C ((z⁻¹ : Kˣ) : K)) +
              2 * PowerSeries.X ^ n * (PowerSeries.C (z : K) * PowerSeries.C ((z⁻¹ : Kˣ) : K) - 1) := by
                rw [hzz, sub_self, mul_zero, add_zero]; ring
          _ = _ := by ring
      rw [h2, hnum, add_mul]
      have h1 := one_sub_mul_invOneSubPS (z : K) hn'.1
      have h2' := one_sub_mul_invOneSubPS ((z⁻¹ : Kˣ) : K) hn'.1
      calc (1 - PowerSeries.C (z : K)) * (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ n) *
              (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n) +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * (1 - PowerSeries.C (z : K) * PowerSeries.X ^ n) *
              (invOneSubPS (z : K) n * invOneSubPS ((z⁻¹ : Kˣ) : K) n)
          = (1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n *
              ((1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ n) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n *
              ((1 - PowerSeries.C (z : K) * PowerSeries.X ^ n) * invOneSubPS (z : K) n) := by ring
        _ = _ := by rw [h1, h2', mul_one, mul_one]
    have hsgn_ev : evQ (if Even n then (1 : P) else -1) = if Even n then (1 : PowerSeries K) else -1 := by
      split_ifs <;> simp
    simp only [map_mul, map_add, map_one, map_pow, hevQ_X, hsgn_ev]
    calc M_inv *
          (((if Even n then (1 : PowerSeries K) else -1) * PowerSeries.X ^ (n * (n + 1) / 2) *
              evQ (qP_div' (d - n) d) * evQ (qP_div' (d + n) (2 * d)) * (1 + PowerSeries.X ^ n)) *
            (evQ 2 - zsum) * ∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j))
        = (if Even n then (1 : PowerSeries K) else -1) * PowerSeries.X ^ (n * (n + 1) / 2) *
          (qpochPSFinInv 1 d * evQ (qP_div' (d - n) d)) *
          (qpochPSFinInv 1 (2 * d) * evQ (qP_div' (d + n) (2 * d))) *
          ((1 + PowerSeries.X ^ n) * (evQ 2 - zsum) *
            (qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d *
              ∏ j ∈ (Finset.Icc 1 d).erase n, Polynomial.eval₂ evQ zsum (linF' j))) := by
            dsimp only [M_inv]; ring
      _ = _ := by
            rw [hdiv_simp (d - n) d (by omega), hdiv_simp (d + n) (2 * d) (by omega), hinv_er, hcomb]
  rw [mul_sub, mul_add, hT_first, hT_sum, hT_last] at hmul0
  exact (sub_eq_zero.1 hmul0).symm
theorem eulerProd_mul_rankGF (z : Kˣ) :
    eulerProd (K := K) * rankGF z =
      1 + PowerSeries.mk fun m =>
        ∑ n ∈ Finset.Icc 1 m,
          (if Even n then (1 : K) else -1) *
            PowerSeries.coeff m (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n)) := by
  ext m
  rw [rankGF_eq_durfeeSum]
  let N := m + 1
  have hL : PowerSeries.coeff m (eulerProd (K := K) * PowerSeries.mk fun r =>
        ∑ d ∈ Finset.range (r + 1), PowerSeries.coeff r (qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * PowerSeries.X ^ (d * d))) =
      PowerSeries.coeff m (eulerProd (K := K) *
        ∑ d ∈ Finset.range N, qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * PowerSeries.X ^ (d * d)) := by
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1; rw [PowerSeries.coeff_mk, map_sum]
    have hjle : m - j < N := by omega
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hnot => ?_
    have hgt : m - j < d := by rw [Finset.mem_range] at hnot; omega
    rw [mul_comm _ (PowerSeries.X ^ (d * d)), PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith)]
  rw [hL]
  have hpf_sum : ∑ d ∈ Finset.range N, qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * PowerSeries.X ^ (d * d) =
      (∑ d ∈ Finset.range N, qpochPSFinInv 1 d * qpochPSFinInv 1 d * PowerSeries.X ^ (d * d)) +
      ∑ n ∈ Finset.Icc 1 m,
        (if Even n then (1 : PowerSeries K) else -1) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
          PowerSeries.X ^ (n * (3 * n + 1) / 2) *
          (∑ k ∈ Finset.range (N - n), qpochPSFinInv 1 k * qpochPSFinInv 1 (2 * n + k) * PowerSeries.X ^ (k * (k + 2 * n))) := by
    have h1 : ∀ d ∈ Finset.range N,
        qpochPSFinInv (z : K) d * qpochPSFinInv ((z⁻¹ : Kˣ) : K) d * PowerSeries.X ^ (d * d) =
        qpochPSFinInv 1 d * qpochPSFinInv 1 d * PowerSeries.X ^ (d * d) +
        ∑ n ∈ Finset.Icc 1 m, if n ≤ d then
          (if Even n then (1 : PowerSeries K) else -1) * PowerSeries.X ^ (n * (n + 1) / 2) *
            qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (d + n) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
            PowerSeries.X ^ (d * d) else 0 := fun d hd => by
      have hdm : d ≤ m := by have := Finset.mem_range.1 hd; omega
      rw [qpochPSFinInv_mul_inv_pf z d, add_mul, Finset.sum_mul]
      congr 1; symm
      rw [← Finset.sum_filter]
      have hf : (Finset.Icc 1 m).filter (· ≤ d) = Finset.Icc 1 d := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hf]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Icc.1 hn
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d - n) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd; exact Finset.mem_range.2 (by omega)
    · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨k + n, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
    · intro d hd; simp only [Finset.mem_filter] at hd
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
      calc (if Even n then (1 : PowerSeries K) else -1) * PowerSeries.X ^ (n * (n + 1) / 2) *
              qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (2 * n + (d - n)) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
              PowerSeries.X ^ (d * d)
          = (if Even n then (1 : PowerSeries K) else -1) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
              (PowerSeries.X ^ (n * (n + 1) / 2) * PowerSeries.X ^ (d * d)) *
              (qpochPSFinInv 1 (d - n) * qpochPSFinInv 1 (2 * n + (d - n))) := by ring
        _ = _ := by rw [← pow_add, hexp, pow_add]; ring
  rw [hpf_sum, mul_add, map_add]
  have hsd_eval : ∀ (t : ℕ) (r : ℕ) (M : ℕ), r < M →
      PowerSeries.coeff r (eulerProd (K := K) *
        ∑ k ∈ Finset.range M, qpochPSFinInv 1 k * qpochPSFinInv 1 (t + k) * PowerSeries.X ^ (k * (k + t))) =
      PowerSeries.coeff r (1 : PowerSeries K) := fun t r M hM => by
    have hsd : eulerProd (K := K) * (qpochPSFinInv 1 t * shiftedDurfeeV t) = 1 := by
      calc eulerProd (K := K) * (qpochPSFinInv 1 t * shiftedDurfeeV t)
          = qpochPSFinInv 1 t * (eulerProd (K := K) * shiftedDurfeeV t) := by ring
        _ = qpochPSFinInv 1 t * qpochPSFin 1 t := by rw [shifted_durfee t]
        _ = 1 := by rw [mul_comm, qpochPSFin_mul_inv]
    rw [← hsd, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    have hjr : r - j < M := by omega
    have hV : qpochPSFinInv (1 : K) t * shiftedDurfeeV t =
        PowerSeries.mk fun s =>
          ∑ k ∈ Finset.range (s + 1),
            PowerSeries.coeff s (qpochPSFinInv 1 k * qpochPSFinInv 1 (t + k) * PowerSeries.X ^ (k * (k + t))) := by
      ext s; rw [PowerSeries.coeff_mk]
      have h1 : PowerSeries.coeff s (qpochPSFinInv (1 : K) t * shiftedDurfeeV t) =
          PowerSeries.coeff s (qpochPSFinInv (1 : K) t *
            ∑ k ∈ Finset.range (s + 1), qpochPSFinInv 1 k * qpochPSFin 1 t * qpochPSFinInv 1 (t + k) *
              PowerSeries.X ^ (k * (k + t))) := by
        rw [ps_coeff_mul, ps_coeff_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        congr 1; exact shiftedDurfeeV_coeff_eq t (s - i) (s + 1) (by omega)
      rw [h1, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      calc qpochPSFinInv (1 : K) t * (qpochPSFinInv 1 k * qpochPSFin 1 t * qpochPSFinInv 1 (t + k) * PowerSeries.X ^ (k * (k + t)))
          = (qpochPSFin 1 t * qpochPSFinInv 1 t) * (qpochPSFinInv 1 k * qpochPSFinInv 1 (t + k) * PowerSeries.X ^ (k * (k + t))) := by ring
        _ = _ := by rw [qpochPSFin_mul_inv, one_mul]
    rw [hV, PowerSeries.coeff_mk, map_sum]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
    have hgt : r - j < k := by rw [Finset.mem_range] at hnot; omega
    rw [mul_comm _ (PowerSeries.X ^ (k * (k + t))), PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith)]
  have h0 : PowerSeries.coeff m (eulerProd (K := K) *
        ∑ d ∈ Finset.range N, qpochPSFinInv 1 d * qpochPSFinInv 1 d * PowerSeries.X ^ (d * d)) =
      PowerSeries.coeff m (1 : PowerSeries K) := by
    have := hsd_eval 0 m N (by omega)
    simpa [Nat.zero_add, add_zero] using this
  rw [h0, Finset.mul_sum, map_sum, map_add, PowerSeries.coeff_mk]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_Icc.1 hn
  have hassoc : eulerProd (K := K) *
      ((if Even n then (1 : PowerSeries K) else -1) *
        ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
          (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) *
        PowerSeries.X ^ (n * (3 * n + 1) / 2) *
        ∑ k ∈ Finset.range (N - n), qpochPSFinInv 1 k * qpochPSFinInv 1 (2 * n + k) * PowerSeries.X ^ (k * (k + 2 * n))) =
      ((if Even n then (1 : PowerSeries K) else -1) *
        (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) *
      (eulerProd (K := K) *
        ∑ k ∈ Finset.range (N - n), qpochPSFinInv 1 k * qpochPSFinInv 1 (2 * n + k) * PowerSeries.X ^ (k * (k + 2 * n))) := by ring
  rw [hassoc, ps_coeff_mul]
  have hsimp : ∑ j ∈ Finset.range (m + 1),
      PowerSeries.coeff j ((if Even n then (1 : PowerSeries K) else -1) *
        (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) *
      PowerSeries.coeff (m - j) (eulerProd (K := K) *
        ∑ k ∈ Finset.range (N - n), qpochPSFinInv 1 k * qpochPSFinInv 1 (2 * n + k) * PowerSeries.X ^ (k * (k + 2 * n))) =
      ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff j ((if Even n then (1 : PowerSeries K) else -1) *
          (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) *
        PowerSeries.coeff (m - j) (1 : PowerSeries K) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hlt : j < n * (3 * n + 1) / 2
    · have h0' : PowerSeries.coeff j ((if Even n then (1 : PowerSeries K) else -1) *
          (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) = 0 := by
        split_ifs
        · rw [one_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
        · rw [neg_one_mul, map_neg, PowerSeries.coeff_X_pow_mul', if_neg (by omega), neg_zero]
      rw [h0', zero_mul, zero_mul]
    · have hge : n * (3 * n + 1) / 2 ≥ n := by
        have : 2 * n ≤ n * (3 * n + 1) := by nlinarith
        omega
      congr 1; exact hsd_eval (2 * n) (m - j) (N - n) (by omega)
  rw [hsimp, ← ps_coeff_mul, mul_one]
  split_ifs <;> simp
private lemma evalZCoeff_sub_ps (a : Kˣ) (s : ℤ) (f g : ThetaSeries K) (n : ℤ) :
    evalZCoeff a s (f - g) n = evalZCoeff a s f n - evalZCoeff a s g n := by
  classical
  let Sf := (f.finite_below s n).toFinset.image Prod.fst
  let Sg := (g.finite_below s n).toFinset.image Prod.fst
  let S := Sf ∪ Sg
  rw [evalZCoeff_eq_sum a s (f - g) n S, evalZCoeff_eq_sum a s f n S, evalZCoeff_eq_sum a s g n S, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun m _ => by rw [sub_coeff, sub_mul]
  · intro m hm; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, n - s * m), (Set.Finite.mem_toFinset _).2 ⟨by linarith, hm⟩, rfl⟩)
  · intro m hm; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, n - s * m), (Set.Finite.mem_toFinset _).2 ⟨by linarith, hm⟩, rfl⟩)
  · intro m hm; rw [sub_coeff] at hm
    by_cases hf : f.coeff m (n - s * m) ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, n - s * m), (Set.Finite.mem_toFinset _).2 ⟨by linarith, hf⟩, rfl⟩)
    · push Not at hf; rw [hf, zero_sub, neg_ne_zero] at hm
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, n - s * m), (Set.Finite.mem_toFinset _).2 ⟨by linarith, hm⟩, rfl⟩)
private lemma evalZCoeff_one_ps (a : Kˣ) (s k : ℤ) :
    evalZCoeff a s (1 : ThetaSeries K) k = if k = 0 then 1 else 0 := by
  classical
  rw [evalZCoeff_eq_sum a s 1 k {0}]
  · simp only [Finset.sum_singleton, mul_zero, sub_zero, zpow_zero, Units.val_one, mul_one]
    change (if (0 : ℤ) = 0 ∧ k = 0 then (1 : K) else 0) = if k = 0 then 1 else 0
    simp
  · intro m hm
    change (if m = 0 ∧ k - s * m = 0 then (1 : K) else 0) ≠ 0 at hm
    split_ifs at hm with h
    · exact Finset.mem_singleton.2 h.1
    · exact absurd rfl hm
private lemma evalZCoeff_monomial_ps (a : Kˣ) (s m n : ℤ) (c : K) (k : ℤ) :
    evalZCoeff a s (monomial m n c) k = if k = n + s * m then c * ((a ^ m : Kˣ) : K) else 0 := by
  classical
  rw [evalZCoeff_eq_sum a s (monomial m n c) k {m}]
  · simp only [Finset.sum_singleton]
    change (if m = m ∧ k - s * m = n then c else 0) * ((a ^ m : Kˣ) : K) = _
    by_cases h : k = n + s * m
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, zero_mul]
  · intro j hj
    change (if j = m ∧ k - s * j = n then c else 0) ≠ 0 at hj
    split_ifs at hj with h
    · exact Finset.mem_singleton.2 h.1
    · exact absurd rfl hj
lemma evalZPS_shiftZ1_qpochZPos (z : Kˣ) :
    evalZPS z 0 (shiftZ 1 (qpochZPos (1 : K))) = qpochPS (z : K) := by
  have hfin : ∀ M : ℕ, evalZPS z 0 (shiftZ 1 (qpochZPosFin (1 : K) M)) = qpochPSFin (z : K) M := by
    intro M; induction M with
    | zero =>
      ext n; rw [qpochZPosFin, Finset.range_zero, Finset.prod_empty, shiftZ_one, qpochPSFin,
        Finset.range_zero, Finset.prod_empty, evalZPS_coeff, evalZCoeff_one_ps, PowerSeries.coeff_one]
      by_cases hn : n = 0 <;> simp [hn]
    | succ M ih =>
      have hfac_min : 0 ≤ (shiftZ 1 (1 - monomial 1 (M : ℤ) (1 : K))).minSlope 0 :=
        minSlope_nonneg_of_support fun a b hab => by
          rw [shiftZ_coeff, sub_coeff] at hab
          by_cases h1 : (1 : ThetaSeries K).coeff a (b - 1 * a) ≠ 0
          · change (if a = 0 ∧ b - 1 * a = 0 then (1 : K) else 0) ≠ 0 at h1
            split_ifs at h1 with h
            · omega
            · exact absurd rfl h1
          · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hab
            change (if a = 1 ∧ b - 1 * a = (M : ℤ) then (1 : K) else 0) ≠ 0 at hab
            split_ifs at hab with h
            · omega
            · exact absurd rfl hab
      have hM_min : 0 ≤ (shiftZ 1 (qpochZPosFin (1 : K) M)).minSlope 0 :=
        minSlope_nonneg_of_support fun a b hab => by
          rw [shiftZ_coeff] at hab
          obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) M hab
          have : 0 ≤ a * (a - 1) := by
            by_cases h0 : a = 0
            · simp [h0]
            · have : 1 ≤ a := by omega
              nlinarith
          omega
      have hfac_ev : evalZPS z 0 (shiftZ 1 (1 - monomial 1 (M : ℤ) (1 : K))) =
          1 - PowerSeries.C (z : K) * PowerSeries.X ^ (M + 1) := by
        ext n; rw [shiftZ_sub, shiftZ_one, shiftZ_monomial, evalZPS_coeff, evalZCoeff_sub_ps,
          evalZCoeff_one_ps, evalZCoeff_monomial_ps, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow]
        simp only [zpow_one, one_mul, zero_mul, add_zero]
        by_cases h0 : n = 0
        · subst h0
          rw [Nat.cast_zero, if_pos rfl, if_neg (by omega : (0 : ℤ) ≠ (M : ℤ) + 1),
            if_pos rfl, if_neg (by omega : (0 : ℕ) ≠ M + 1)]; ring
        · by_cases h1 : n = M + 1
          · subst h1
            rw [if_neg (by omega), if_pos (by push_cast; ring), if_neg h0, if_pos rfl]; ring
          · have h1z : (n : ℤ) ≠ (M : ℤ) + 1 := by omega
            simp [h0, h1, h1z]
      have hqsucc : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) (1 : K)) := by
        simp only [qpochZPosFin, Finset.prod_range_succ]
      rw [hqsucc, shiftZ_mul, evalZPS_mul z 0 hM_min hfac_min, ih, hfac_ev, qpochPSFin_succ]
  ext n
  rw [← qpochPSFin_coeff_eq_qpochPS (z : K) (M := n + 1) (Nat.lt_succ_self n), ← hfin (n + 1),
    evalZPS_coeff, evalZPS_coeff]
  classical
  let S := Finset.Icc (0 : ℤ) (n : ℤ)
  rw [evalZCoeff_eq_sum z 0 (shiftZ 1 (qpochZPos (1 : K))) (n : ℤ) S,
    evalZCoeff_eq_sum z 0 (shiftZ 1 (qpochZPosFin (1 : K) (n + 1))) (n : ℤ) S]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [zero_mul, sub_zero, shiftZ_coeff, shiftZ_coeff]
    have hmn : m ≤ (n : ℤ) := (Finset.mem_Icc.1 hm).2
    have hm0 : 0 ≤ m := (Finset.mem_Icc.1 hm).1
    congr 1
    exact qpochZPos_coeff_eq (1 : K) (by omega)
  · intro m hm; simp only [zero_mul, sub_zero, shiftZ_coeff] at hm
    obtain ⟨h1, _, h3⟩ := qpochZPosFin_support (1 : K) (n + 1) hm
    have : m ≤ (n : ℤ) := by
      by_cases h0 : m = 0
      · omega
      · have hm1 : 1 ≤ m := by omega
        have hnn : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg (by nlinarith) (by norm_num)
        omega
    exact Finset.mem_Icc.2 ⟨h1, this⟩
  · intro m hm; simp only [zero_mul, sub_zero, shiftZ_coeff] at hm
    obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hm
    have : m ≤ (n : ℤ) := by
      by_cases h0 : m = 0
      · omega
      · have hm1 : 1 ≤ m := by omega
        have hnn : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg (by nlinarith) (by norm_num)
        omega
    exact Finset.mem_Icc.2 ⟨h1, this⟩
lemma evalZPS_qpochZNeg (z : Kˣ) : evalZPS z 0 (qpochZNeg (1 : K)) = qpochPS ((z⁻¹ : Kˣ) : K) := by
  rw [← evalZPS_shiftZ1_qpochZPos z⁻¹]
  unfold qpochZNeg; classical ext n; rw [evalZPS_coeff, evalZPS_coeff]
  let S := ((shiftZ 1 (qpochZPos (1 : K))).finite_below 0 (n : ℤ)).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum z 0 _ (n : ℤ) (S.image Neg.neg),
    evalZCoeff_eq_sum z⁻¹ 0 _ (n : ℤ) S, Finset.sum_image (by intro x _ y _ h; omega)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [zero_mul, sub_zero, flipZ_coeff, neg_neg, zpow_neg, inv_zpow]
  · intro m hm
    exact Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩
  · intro m hm; rw [zero_mul, sub_zero, flipZ_coeff] at hm
    exact Finset.mem_image.2 ⟨-m, Finset.mem_image.2 ⟨(-m, (n : ℤ)),
      (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩, by ring⟩
lemma evalZPS_JDiv0_one (z : Kˣ) :
    evalZPS z 0 (JDiv0 (1 : Kˣ)) = qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) := by
  have hmin1 : 0 ≤ (shiftZ 1 (qpochZPos (1 : K))).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      rw [shiftZ_coeff] at hab; obtain ⟨h1, h3⟩ := qpochZPos_support (1 : K) hab
      have : 0 ≤ a * (a - 1) := by
        by_cases h0 : a = 0
        · simp [h0]
        · have : 1 ≤ a := by omega
          nlinarith
      omega
  have hmin2 : 0 ≤ (qpochZNeg (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      obtain ⟨h1, h3⟩ := qpochZNeg_support (1 : K) hab
      have : 0 ≤ (-a) * (-a + 1) := by nlinarith
      omega
  rw [JDiv0, Units.val_one, inv_one, Units.val_one, evalZPS_mul z 0 hmin1 hmin2,
    evalZPS_shiftZ1_qpochZPos, evalZPS_qpochZNeg]
lemma evalZPS_JProd_one (z : Kˣ) :
    evalZPS z 0 (JProd (1 : Kˣ)) = (1 - PowerSeries.C (z : K)) * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K)) := by
  have hmin1 : 0 ≤ (1 - monomial 1 0 (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      by_contra hlt; apply hab; rw [sub_coeff]
      have h0 : (1 : ThetaSeries K).coeff a b = 0 := by
        change (if a = 0 ∧ b = 0 then (1 : K) else 0) = 0; rw [if_neg (by omega)]
      have h1 : (monomial 1 0 (1 : K)).coeff a b = 0 := by
        change (if a = 1 ∧ b = 0 then (1 : K) else 0) = 0; rw [if_neg (by omega)]
      rw [h0, h1, sub_self]
  have hmin2 : 0 ≤ (JDiv0 (1 : Kˣ)).minSlope 0 := JDiv0_minSlope_zero 1
  have h1 : evalZPS z 0 (1 - monomial 1 0 (1 : K)) = 1 - PowerSeries.C (z : K) := by
    ext n; rw [evalZPS_coeff, evalZCoeff_sub_ps, evalZCoeff_one_ps, evalZCoeff_monomial_ps, map_sub,
      PowerSeries.coeff_one, PowerSeries.coeff_C]
    simp only [zpow_one, one_mul, zero_mul, add_zero]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  rw [← one_sub_mul_JDiv0 (1 : Kˣ), Units.val_one, evalZPS_mul z 0 hmin1 hmin2, h1, evalZPS_JDiv0_one]
theorem eulerProd_mul_qpoch_mul_rankGF (z : Kˣ) :
    eulerProd (K := K) * qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * rankGF z =
      evalZPS z 0 (STilde (1 : Kˣ) (1 : Kˣ) 0) := by
  have hJP_neg : ∀ k : ℤ, k < 0 → evalZCoeff z 0 (JProd (1 : Kˣ)) k = 0 := fun k hk => by
    classical rw [evalZCoeff_eq_sum z 0 (JProd 1) k ∅]
    · simp
    · intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (JProd_support_nonneg 1 hm) (by omega)
  have hJD_rec : ∀ (n k : ℤ),
      evalZCoeff z 0 (JDiv (1 : Kˣ) n) k - (z : K) * evalZCoeff z 0 (JDiv (1 : Kˣ) n) (k - n) =
        evalZCoeff z 0 (JProd (1 : Kˣ)) k := fun n k => by
    have h := congrArg (fun g => evalZCoeff z 0 g k) (one_sub_mul_JDiv (1 : Kˣ) n)
    rw [sub_mul, one_mul, Units.val_one, evalZCoeff_sub_ps, evalZCoeff_monomial_mul,
      zpow_one, one_mul] at h
    exact h
  have hJD_pos_neg : ∀ (n : ℕ), 1 ≤ n → ∀ k : ℤ, k < 0 → evalZCoeff z 0 (JDiv (1 : Kˣ) (n : ℤ)) k = 0 := by
    intro n hn k hk
    have hbelow : ∀ j : ℤ, j < (JDiv (1 : Kˣ) (n : ℤ)).minSlope 0 → evalZCoeff z 0 (JDiv (1 : Kˣ) (n : ℤ)) j = 0 := by
      intro j hj; classical rw [evalZCoeff_eq_sum z 0 _ j ∅]
      · simp
      · intro m hm; simp only [zero_mul, sub_zero] at hm
        have := (JDiv (1 : Kˣ) (n : ℤ)).minSlope_le 0 hm; simp only [zero_mul, add_zero] at this; omega
    let B := (JDiv (1 : Kˣ) (n : ℤ)).minSlope 0
    have hind : ∀ d : ℕ, ∀ j : ℤ, j < 0 → j ≤ B + (d : ℤ) → evalZCoeff z 0 (JDiv (1 : Kˣ) (n : ℤ)) j = 0 := by
      intro d; induction d with
      | zero =>
        intro j hj hle
        by_cases hlt : j < B
        · exact hbelow j hlt
        · have hprev : evalZCoeff z 0 (JDiv (1 : Kˣ) (n : ℤ)) (j - (n : ℤ)) = 0 := hbelow _ (by omega)
          have hr := hJD_rec (n : ℤ) j; rw [hprev, mul_zero, sub_zero, hJP_neg j hj] at hr; exact hr
      | succ d ih =>
        intro j hj hle
        have hprev : evalZCoeff z 0 (JDiv (1 : Kˣ) (n : ℤ)) (j - (n : ℤ)) = 0 := ih (j - (n : ℤ)) (by omega) (by omega)
        have hr := hJD_rec (n : ℤ) j; rw [hprev, mul_zero, sub_zero, hJP_neg j hj] at hr; exact hr
    by_cases hlt : k < B
    · exact hbelow k hlt
    · exact hind (k - B).toNat k hk (by omega)
  have hJD_pos : ∀ (n : ℕ), 1 ≤ n →
      evalZPS z 0 (JDiv (1 : Kˣ) (n : ℤ)) =
        qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * (1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n := fun n hn => by
    have hmul : (1 - PowerSeries.C (z : K) * PowerSeries.X ^ n) * evalZPS z 0 (JDiv (1 : Kˣ) (n : ℤ)) =
        evalZPS z 0 (JProd (1 : Kˣ)) := by
      ext m
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        evalZPS_coeff, evalZPS_coeff]
      have hr := hJD_rec (n : ℤ) (m : ℤ)
      by_cases hnm : n ≤ m
      · rw [if_pos hnm, evalZPS_coeff]
        have : ((m - n : ℕ) : ℤ) = (m : ℤ) - (n : ℤ) := by omega
        rw [this]; exact hr
      · rw [if_neg hnm, mul_zero, sub_zero, evalZPS_coeff]
        have h0 := hJD_pos_neg n hn ((m : ℤ) - (n : ℤ)) (by omega)
        rw [h0, mul_zero, sub_zero] at hr; exact hr
    calc evalZPS z 0 (JDiv (1 : Kˣ) (n : ℤ))
        = invOneSubPS (z : K) n * ((1 - PowerSeries.C (z : K) * PowerSeries.X ^ n) * evalZPS z 0 (JDiv (1 : Kˣ) (n : ℤ))) := by
            rw [← mul_assoc, mul_comm (invOneSubPS (z : K) n), one_sub_mul_invOneSubPS (z : K) hn, one_mul]
      _ = invOneSubPS (z : K) n * evalZPS z 0 (JProd (1 : Kˣ)) := by rw [hmul]
      _ = _ := by rw [evalZPS_JProd_one z]; ring
  have hJD_neg_zero : ∀ (n : ℕ), 1 ≤ n → ∀ k : ℤ, k < (n : ℤ) → evalZCoeff z 0 (JDiv (1 : Kˣ) (-(n : ℤ))) k = 0 := by
    intro n hn k hk
    have hbelow : ∀ j : ℤ, j < 0 → evalZCoeff z 0 (JDiv (1 : Kˣ) (-(n : ℤ))) j = 0 := fun j hj => by
      classical rw [evalZCoeff_eq_sum z 0 _ j ∅]
      · simp
      · intro m hm; simp only [zero_mul, sub_zero] at hm
        have hsq := JDiv_support_sq (1 : Kˣ) (-(n : ℤ)) m j hm
        have : m * m + (n : ℤ) ≤ 2 * j := by nlinarith
        nlinarith [mul_self_nonneg m]
    by_cases hlt : k < 0
    · exact hbelow k hlt
    · have hr := hJD_rec (-(n : ℤ)) (k - (n : ℤ))
      rw [show k - (n : ℤ) - -(n : ℤ) = k by ring, hbelow (k - (n : ℤ)) (by omega), zero_sub,
        hJP_neg (k - (n : ℤ)) (by omega)] at hr
      have hmul := congrArg (((z⁻¹ : Kˣ) : K) * ·) hr
      rw [mul_zero, mul_neg, ← mul_assoc, Units.inv_mul, one_mul, neg_eq_zero] at hmul
      exact hmul
  have hJD_neg : ∀ (n : ℕ), 1 ≤ n →
      evalZPS z 0 (JDiv (1 : Kˣ) (-(n : ℤ))) =
        PowerSeries.X ^ n * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) *
          (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := fun n hn => by
    have hmul : (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ n) * evalZPS z 0 (JDiv (1 : Kˣ) (-(n : ℤ))) =
        -(PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ n * evalZPS z 0 (JProd (1 : Kˣ))) := by
      ext m
      rw [sub_mul, one_mul, map_sub, map_neg, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', evalZPS_coeff]
      by_cases hnm : n ≤ m
      · rw [if_pos hnm, if_pos hnm, evalZPS_coeff, evalZPS_coeff]
        have hr := hJD_rec (-(n : ℤ)) ((m - n : ℕ) : ℤ)
        have h1 : ((m - n : ℕ) : ℤ) - -(n : ℤ) = (m : ℤ) := by omega
        rw [h1] at hr
        have hsc := congrArg (-(((z⁻¹ : Kˣ) : K)) * ·) hr
        rw [mul_sub, neg_mul, neg_mul, sub_neg_eq_add, ← mul_assoc, Units.inv_mul, one_mul, neg_mul] at hsc
        rw [← hsc]; ring
      · simp only [if_neg hnm, mul_zero, neg_zero, sub_zero]
        exact hJD_neg_zero n hn (m : ℤ) (by omega)
    have hC1 : -(PowerSeries.C ((z⁻¹ : Kˣ) : K) * (1 - PowerSeries.C (z : K))) = 1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) := by
      have : PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.C (z : K) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      calc -(PowerSeries.C ((z⁻¹ : Kˣ) : K) * (1 - PowerSeries.C (z : K)))
          = PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.C (z : K) - PowerSeries.C ((z⁻¹ : Kˣ) : K) := by ring
        _ = _ := by rw [this]
    calc evalZPS z 0 (JDiv (1 : Kˣ) (-(n : ℤ)))
        = invOneSubPS ((z⁻¹ : Kˣ) : K) n *
            ((1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ n) * evalZPS z 0 (JDiv (1 : Kˣ) (-(n : ℤ)))) := by
            rw [← mul_assoc, mul_comm (invOneSubPS ((z⁻¹ : Kˣ) : K) n), one_sub_mul_invOneSubPS _ hn, one_mul]
      _ = invOneSubPS ((z⁻¹ : Kˣ) : K) n *
            (-(PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ n *
              ((1 - PowerSeries.C (z : K)) * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K))))) := by
            rw [hmul, evalZPS_JProd_one z]
      _ = PowerSeries.X ^ n * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) *
            (-(PowerSeries.C ((z⁻¹ : Kˣ) : K) * (1 - PowerSeries.C (z : K)))) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by ring
      _ = _ := by rw [hC1]
  have h1 : eulerProd (K := K) * qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * rankGF z =
      qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * (eulerProd (K := K) * rankGF z) := by ring
  rw [h1, eulerProd_mul_rankGF z]
  ext m
  rw [evalZPS_coeff]
  classical
  let B : ℤ := (m : ℤ) + 2
  let M : ℤ := (m : ℤ) + 4
  let S : Finset ℤ := Finset.Icc (-M) M
  have hmemS : ∀ a : ℤ, (STilde (1 : Kˣ) (1 : Kˣ) 0).coeff a ((m : ℤ) - 0 * a) ≠ 0 → a ∈ S := by
    intro a ha; simp only [zero_mul, sub_zero] at ha
    have hex : ∃ n ∈ Finset.Icc (-(|(m : ℤ)| + |(0 : ℤ)| + 2)) (|(m : ℤ)| + |(0 : ℤ)| + 2),
        (if Even n then (1 : K) else -1) * (((1 : Kˣ) ^ n : Kˣ) : K) *
          (JDiv (1 : Kˣ) n).coeff a ((m : ℤ) - n * (3 * n + 1) / 2 - 0 * n) ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (Finset.sum_eq_zero hall)
    rcases hex with ⟨n, _, hn⟩
    have hjnz : (JDiv (1 : Kˣ) n).coeff a ((m : ℤ) - n * (3 * n + 1) / 2 - 0 * n) ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
    have hsq := JDiv_support_sq (1 : Kˣ) n a _ hjnz
    have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
      rcases Int.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      · have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
        rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hmain : 3 * n * n + a * a ≤ 2 * (m : ℤ) := by linarith
    have ha_le : |a| ≤ M := by
      by_contra hgt; push Not at hgt
      have ha2 : a * a = |a| * |a| := (abs_mul_abs_self a).symm
      nlinarith [mul_self_nonneg n]
    exact Finset.mem_Icc.2 (abs_le.1 ha_le)
  rw [evalZCoeff_eq_sum z 0 (STilde (1 : Kˣ) (1 : Kˣ) 0) (m : ℤ) S hmemS]
  have hswap : ∑ a ∈ S, (STilde (1 : Kˣ) (1 : Kˣ) 0).coeff a ((m : ℤ) - 0 * a) * ((z ^ a : Kˣ) : K) =
      ∑ n ∈ Finset.Icc (-B) B, (if Even n then (1 : K) else -1) *
        evalZCoeff z 0 (JDiv (1 : Kˣ) n) ((m : ℤ) - n * (3 * n + 1) / 2) := by
    have h1 : ∑ a ∈ S, (STilde (1 : Kˣ) (1 : Kˣ) 0).coeff a ((m : ℤ) - 0 * a) * ((z ^ a : Kˣ) : K) =
        ∑ a ∈ S, ∑ n ∈ Finset.Icc (-B) B, (if Even n then (1 : K) else -1) *
          ((JDiv (1 : Kˣ) n).coeff a ((m : ℤ) - n * (3 * n + 1) / 2) * ((z ^ a : Kˣ) : K)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [zero_mul, sub_zero, STilde_coeff_eq_sum (1 : Kˣ) (1 : Kˣ) 0 a (m : ℤ) B (by dsimp [B]; simp), Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => by simp only [one_zpow, Units.val_one, mul_one, zero_mul, sub_zero]; ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [evalZCoeff_eq_sum z 0 (JDiv (1 : Kˣ) n) ((m : ℤ) - n * (3 * n + 1) / 2) S]
    · refine Finset.sum_congr rfl fun a _ => by rw [zero_mul, sub_zero]
    · intro a ha; simp only [zero_mul, sub_zero] at ha
      have hsq := JDiv_support_sq (1 : Kˣ) n a _ ha
      have htri : n * (3 * n + 1) = 2 * (n * (3 * n + 1) / 2) := by
        rcases Int.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · have : (u + u) * (3 * (u + u) + 1) = 2 * (u * (3 * (u + u) + 1)) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
        · have : (2 * u + 1) * (3 * (2 * u + 1) + 1) = 2 * ((2 * u + 1) * (3 * u + 2)) := by ring
          rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hmain : 3 * n * n + a * a ≤ 2 * (m : ℤ) := by linarith
      have ha_le : |a| ≤ M := by
        by_contra hgt; push Not at hgt
        have ha2 : a * a = |a| * |a| := (abs_mul_abs_self a).symm
        nlinarith [mul_self_nonneg n]
      exact Finset.mem_Icc.2 (abs_le.1 ha_le)
  rw [hswap]
  have hIcc_split : Finset.Icc (-B) B =
      insert (0 : ℤ) (((Finset.Icc 1 (m + 2)).image (fun n : ℕ => (n : ℤ))) ∪
        ((Finset.Icc 1 (m + 2)).image (fun n : ℕ => -(n : ℤ)))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hx0 : x = 0; · exact Or.inl hx0
      · by_cases hpos : 0 < x
        · exact Or.inr (Or.inl ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inr (Or.inr ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩)
    · rintro (rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> dsimp [B] <;> omega
  rw [hIcc_split, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]; omega),
    Finset.sum_union (Finset.disjoint_left.2 fun x h1 h2 => by
      rcases Finset.mem_image.1 h1 with ⟨a, ha, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨b, hb, hab⟩
      have := (Finset.mem_Icc.1 ha).1; have := (Finset.mem_Icc.1 hb).1; omega),
    Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h),
    Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj (neg_inj.1 h)),
    ← Finset.sum_add_distrib]
  have hterm0 : (if Even (0 : ℤ) then (1 : K) else -1) * evalZCoeff z 0 (JDiv (1 : Kˣ) 0) ((m : ℤ) - 0 * (3 * 0 + 1) / 2) =
      PowerSeries.coeff m (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K)) := by
    have hj0 : JDiv (1 : Kˣ) 0 = JDiv0 (1 : Kˣ) := by unfold JDiv; simp [shiftZ_zero]; exact one_mul _
    have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
    rw [if_pos hev0, one_mul, zero_mul, Int.zero_ediv, sub_zero, hj0, ← evalZPS_coeff, evalZPS_JDiv0_one]
  rw [hterm0, mul_add, mul_one, map_add]
  congr 1
  have hLHS_sum : PowerSeries.coeff m (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) *
        PowerSeries.mk fun r => ∑ n ∈ Finset.Icc 1 r, (if Even n then (1 : K) else -1) *
          PowerSeries.coeff r (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) =
      ∑ n ∈ Finset.Icc 1 (m + 2), (if Even n then (1 : K) else -1) *
        PowerSeries.coeff m (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) *
          PowerSeries.X ^ (n * (3 * n + 1) / 2) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n)) := by
    have hmk : PowerSeries.coeff m (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) *
          PowerSeries.mk fun r => ∑ n ∈ Finset.Icc 1 r, (if Even n then (1 : K) else -1) *
            PowerSeries.coeff r (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) =
        PowerSeries.coeff m (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) *
          ∑ n ∈ Finset.Icc 1 (m + 2), (if Even n then (1 : PowerSeries K) else -1) *
            (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) := by
      rw [ps_coeff_mul, ps_coeff_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1; rw [PowerSeries.coeff_mk, map_sum]
      have hpull : ∑ x ∈ Finset.Icc 1 (m + 2),
          PowerSeries.coeff (m - j) ((if Even x then (1 : PowerSeries K) else -1) *
            (PowerSeries.X ^ (x * (3 * x + 1) / 2) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) x +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) x))) =
          ∑ x ∈ Finset.Icc 1 (m + 2), (if Even x then (1 : K) else -1) *
            PowerSeries.coeff (m - j) (PowerSeries.X ^ (x * (3 * x + 1) / 2) *
              ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) x +
                (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) x)) :=
        Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hpull]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_trans (Nat.sub_le m j) (Nat.le_add_right m 2))) fun n hn hnot => ?_
      have hn' := Finset.mem_Icc.1 hn
      have hgt : m - j < n := by rw [Finset.mem_Icc] at hnot; omega
      have htri_gt : m - j < n * (3 * n + 1) / 2 := by
        have : 2 * n ≤ n * (3 * n + 1) := by nlinarith
        omega
      rw [PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt htri_gt), mul_zero]
    rw [hmk, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have : qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * ((if Even n then (1 : PowerSeries K) else -1) *
          (PowerSeries.X ^ (n * (3 * n + 1) / 2) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n))) =
        (if Even n then (1 : PowerSeries K) else -1) *
          (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ (n * (3 * n + 1) / 2) *
            ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
              (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n)) := by ring
    rw [this]; split_ifs <;> simp
  rw [hLHS_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  have hev1 : Even (n : ℤ) ↔ Even n := Int.even_coe_nat n
  have hev2 : Even (-(n : ℤ)) ↔ Even n := by rw [even_neg]; exact Int.even_coe_nat n
  rw [if_congr hev1 rfl rfl, if_congr hev2 rfl rfl, ← mul_add]
  congr 1
  have hmul_add : qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ (n * (3 * n + 1) / 2) *
        ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
          (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) =
      PowerSeries.X ^ (n * (3 * n + 1) / 2) * evalZPS z 0 (JDiv (1 : Kˣ) (n : ℤ)) +
      PowerSeries.X ^ (n * (3 * n - 1) / 2) * evalZPS z 0 (JDiv (1 : Kˣ) (-(n : ℤ))) := by
    rw [hJD_pos n hn1, hJD_neg n hn1]
    have hexp : n * (3 * n - 1) / 2 + n = n * (3 * n + 1) / 2 := by
      have : n * (3 * n + 1) = n * (3 * n - 1) + 2 * n := by zify [show 1 ≤ 3 * n by omega]; ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    calc qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ (n * (3 * n + 1) / 2) *
          ((1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n +
            (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n)
        = PowerSeries.X ^ (n * (3 * n + 1) / 2) *
            (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * (1 - PowerSeries.C (z : K)) * invOneSubPS (z : K) n) +
          PowerSeries.X ^ (n * (3 * n - 1) / 2 + n) *
            (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K)) * invOneSubPS ((z⁻¹ : Kˣ) : K) n) := by
            rw [hexp]; ring
      _ = _ := by rw [pow_add]; ring
  rw [hmul_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  congr 1
  · have he1 : ((n : ℤ) * (3 * (n : ℤ) + 1) / 2) = ((n * (3 * n + 1) / 2 : ℕ) : ℤ) := by norm_cast
    rw [he1]
    by_cases hle : n * (3 * n + 1) / 2 ≤ m
    · rw [if_pos hle, evalZPS_coeff]; congr 1; omega
    · rw [if_neg hle]; symm; exact hJD_pos_neg n hn1 _ (by omega)
  · have he2 : (-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 = ((n * (3 * n - 1) / 2 : ℕ) : ℤ) := by
      have : (-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) = ((n * (3 * n - 1) : ℕ) : ℤ) := by
        zify [show 1 ≤ 3 * n by omega]; ring
      rw [this]; norm_cast
    rw [he2]
    by_cases hle : n * (3 * n - 1) / 2 ≤ m
    · rw [if_pos hle, evalZPS_coeff]; congr 1; omega
    · rw [if_neg hle]; symm; exact hJD_neg_zero n hn1 _ (by omega)

def sigmaNat (r n : ℕ) : ℕ := ∑ d ∈ n.divisors, d ^ r
noncomputable def sigmaPS (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (sigmaNat r n : ℚ)
@[simp] lemma sigmaPS_coeff (r n : ℕ) :
    PowerSeries.coeff n (sigmaPS r) = if n = 0 then 0 else (sigmaNat r n : ℚ) :=
  PowerSeries.coeff_mk n _
noncomputable def E2 : PowerSeries ℚ := 1 - (24 : ℚ) • sigmaPS 1
noncomputable def E4 : PowerSeries ℚ := 1 + (240 : ℚ) • sigmaPS 3
noncomputable def E6 : PowerSeries ℚ := 1 - (504 : ℚ) • sigmaPS 5
noncomputable def E8 : PowerSeries ℚ := 1 + (480 : ℚ) • sigmaPS 7
noncomputable def E10 : PowerSeries ℚ := 1 - (264 : ℚ) • sigmaPS 9
noncomputable def E12 : PowerSeries ℚ := 1 + (65520 / 691 : ℚ) • sigmaPS 11
noncomputable def E14 : PowerSeries ℚ := 1 - (24 : ℚ) • sigmaPS 13
noncomputable def partGF : PowerSeries ℚ := rankGF (1 : ℚˣ)
noncomputable def DeltaPS : PowerSeries ℚ := PowerSeries.X * (eulerProd (K := ℚ)) ^ 24
lemma partGF_coeff (n : ℕ) :
    PowerSeries.coeff n partGF = (Fintype.card (Nat.Partition n) : ℚ) := by
  simp [partGF, rankGF, PowerSeries.coeff_mk]
lemma C_mul_eq_smul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    PowerSeries.C c * f = c • f := by
  ext n; simp [PowerSeries.coeff_C_mul]
lemma eulerProd_mul_partGF : eulerProd (K := ℚ) * partGF = 1 := by
  have h := eulerProd_mul_rankGF (1 : ℚˣ)
  have h1 : ((1 : ℚˣ) : ℚ) = 1 := rfl
  have h2 : (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = 1 := rfl
  rw [h1, h2, map_one, sub_self] at h
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simpa [partGF] using hn
lemma invOneSubPS_coeff {K : Type*} [CommRing K] (a : K) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    PowerSeries.coeff n (invOneSubPS a m) = if m ∣ n then a ^ (n / m) else 0 := by
  simp [invOneSubPS, Nat.ne_of_gt hm]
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
lemma deltaPS_smul {K : Type*} [CommRing K] (a : K) (f : PowerSeries K) :
    deltaPS (a • f) = a • deltaPS f := by
  ext n; simp [deltaPS_coeff]; ring

noncomputable def expPS (a : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => a ^ k / (k.factorial : ℚ)
@[simp] lemma expPS_coeff (a : ℚ) (k : ℕ) :
    PowerSeries.coeff k (expPS a) = a ^ k / (k.factorial : ℚ) :=
  PowerSeries.coeff_mk k _
lemma expPS_zero : expPS 0 = 1 := by
  ext k; rw [expPS_coeff, PowerSeries.coeff_one]; cases k with
  | zero => simp
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
lemma expPS_add (a b : ℚ) : expPS a * expPS b = expPS (a + b) := by
  ext k
  rw [ps_coeff_mul, expPS_coeff]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (k - i))
  have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [expPS_coeff, expPS_coeff]
  field_simp [hk0, hi0, hki0]
  rw [← hch]; ring
noncomputable def expPSUnit (a : ℚ) : (PowerSeries ℚ)ˣ where
  val := expPS a
  inv := expPS (-a)
  val_inv := by rw [expPS_add, add_neg_cancel, expPS_zero]
  inv_val := by rw [expPS_add, neg_add_cancel, expPS_zero]
lemma expPSUnit_zpow (a : ℚ) (m : ℤ) :
    ((expPSUnit a ^ m : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = expPS ((m : ℚ) * a) := by
  induction m using Int.induction_on with
  | zero => simp [expPS_zero]
  | succ j ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change expPS ((j : ℚ) * a) * expPS a = _
    rw [expPS_add]; congr 1; push_cast; ring
  | pred j ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change expPS ((-(j : ℚ)) * a) * expPS (-a) = _
    rw [expPS_add]; congr 1; push_cast; ring
noncomputable abbrev dPS := PowerSeries.derivative ℚ
lemma dPS_coeff (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (dPS f) = ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) f := by
  rw [dPS, PowerSeries.coeff_derivative]; push_cast; ring
lemma dPS_C (a : ℚ) : dPS (PowerSeries.C a) = 0 := by
  ext k; rw [dPS_coeff, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero k), mul_zero, map_zero]
lemma dPS_mul (f g : PowerSeries ℚ) : dPS (f * g) = dPS f * g + f * dPS g := by
  dsimp only [dPS]; rw [Derivation.leibniz]; simp [smul_eq_mul]; ring
lemma derivative_expPS (a : ℚ) : dPS (expPS a) = PowerSeries.C a * expPS a := by
  ext k
  rw [dPS_coeff, PowerSeries.coeff_C_mul, expPS_coeff, expPS_coeff]
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [hk0, hk1]
noncomputable abbrev embedQ (f : PowerSeries ℚ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.map PowerSeries.C f
noncomputable def derivU (F : PowerSeries (PowerSeries ℚ)) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun n => dPS (PowerSeries.coeff n F)
noncomputable def coeffU (k : ℕ) (F : PowerSeries (PowerSeries ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff k (PowerSeries.coeff n F)
@[simp] lemma coeffU_coeff (k n : ℕ) (F : PowerSeries (PowerSeries ℚ)) :
    PowerSeries.coeff n (coeffU k F) = PowerSeries.coeff k (PowerSeries.coeff n F) :=
  PowerSeries.coeff_mk n _
lemma ext_coeffU {F G : PowerSeries (PowerSeries ℚ)} (h : ∀ k, coeffU k F = coeffU k G) : F = G := by
  ext n k
  have := congrArg (PowerSeries.coeff n) (h k)
  simpa using this
lemma coeffU_zero_s (k : ℕ) : coeffU k (0 : PowerSeries (PowerSeries ℚ)) = 0 := by
  ext n; simp
lemma coeffU_add (k : ℕ) (F G : PowerSeries (PowerSeries ℚ)) :
    coeffU k (F + G) = coeffU k F + coeffU k G := by
  ext n; simp
lemma coeffU_sub (k : ℕ) (F G : PowerSeries (PowerSeries ℚ)) :
    coeffU k (F - G) = coeffU k F - coeffU k G := by
  ext n; simp
lemma coeffU_neg (k : ℕ) (F : PowerSeries (PowerSeries ℚ)) :
    coeffU k (-F) = -coeffU k F := by
  ext n; simp
lemma coeffU_smul (k : ℕ) (c : ℚ) (F : PowerSeries (PowerSeries ℚ)) :
    coeffU k (PowerSeries.C (PowerSeries.C c) * F) = c • coeffU k F := by
  ext n; simp [PowerSeries.coeff_C_mul]
lemma coeffU_mul (k : ℕ) (F G : PowerSeries (PowerSeries ℚ)) :
    coeffU k (F * G) = ∑ i ∈ Finset.range (k + 1), coeffU i F * coeffU (k - i) G := by
  ext n
  rw [coeffU_coeff, ps_coeff_mul, map_sum, map_sum]
  have h1 : ∀ j ∈ Finset.range (n + 1),
      PowerSeries.coeff k (PowerSeries.coeff j F * PowerSeries.coeff (n - j) G) =
      ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i (PowerSeries.coeff j F) *
        PowerSeries.coeff (k - i) (PowerSeries.coeff (n - j) G) := fun j _ => ps_coeff_mul _ _ k
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ps_coeff_mul]
  refine Finset.sum_congr rfl fun j _ => by simp
lemma coeffU_embedQ (k : ℕ) (f : PowerSeries ℚ) :
    coeffU k (embedQ f) = if k = 0 then f else 0 := by
  ext n; rw [coeffU_coeff, PowerSeries.coeff_map, PowerSeries.coeff_C]
  split_ifs <;> simp
lemma coeffU_C (k : ℕ) (p : PowerSeries ℚ) :
    coeffU k (PowerSeries.C p) = PowerSeries.C (PowerSeries.coeff k p) := by
  ext n; rw [coeffU_coeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp
lemma coeffU_deltaPS (k : ℕ) (F : PowerSeries (PowerSeries ℚ)) :
    coeffU k (deltaPS F) = deltaPS (coeffU k F) := by
  ext n
  rw [coeffU_coeff, deltaPS_coeff, deltaPS_coeff, coeffU_coeff]
  have hcast : ((n : PowerSeries ℚ)) = PowerSeries.C (n : ℚ) := by
    rw [← map_natCast PowerSeries.C n]
  rw [hcast, PowerSeries.coeff_C_mul]
lemma coeffU_derivU (k : ℕ) (F : PowerSeries (PowerSeries ℚ)) :
    coeffU k (derivU F) = ((k + 1 : ℚ) • coeffU (k + 1) F) := by
  ext n
  rw [coeffU_coeff, derivU, PowerSeries.coeff_mk, dPS_coeff,
    map_smul, coeffU_coeff, smul_eq_mul]; push_cast; ring
lemma derivU_add (F G : PowerSeries (PowerSeries ℚ)) : derivU (F + G) = derivU F + derivU G := by
  refine PowerSeries.ext fun n => ?_; simp [derivU, map_add]
lemma derivU_sub (F G : PowerSeries (PowerSeries ℚ)) : derivU (F - G) = derivU F - derivU G := by
  refine PowerSeries.ext fun n => ?_; simp [derivU, map_sub]
lemma derivU_neg (F : PowerSeries (PowerSeries ℚ)) : derivU (-F) = -derivU F := by
  refine PowerSeries.ext fun n => ?_; simp [derivU, map_neg]
lemma derivU_mul (F G : PowerSeries (PowerSeries ℚ)) :
    derivU (F * G) = derivU F * G + F * derivU G := by
  refine PowerSeries.ext fun n => ?_
  simp only [derivU, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, map_sum,
    dPS_mul]
  rw [Finset.sum_add_distrib]
lemma derivU_C (p : PowerSeries ℚ) :
    derivU (PowerSeries.C p) = PowerSeries.C (dPS p) := by
  refine PowerSeries.ext fun n => ?_
  rw [derivU, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs
  · rfl
  · exact map_zero dPS
lemma derivU_embedQ (f : PowerSeries ℚ) : derivU (embedQ f) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [derivU, PowerSeries.coeff_mk, PowerSeries.coeff_map, map_zero]; exact dPS_C _
lemma derivU_deltaPS (F : PowerSeries (PowerSeries ℚ)) :
    derivU (deltaPS F) = deltaPS (derivU F) := by
  apply ext_coeffU; intro k
  rw [coeffU_derivU, coeffU_deltaPS, coeffU_deltaPS, coeffU_derivU, deltaPS_smul]
noncomputable def evalU (f : ThetaSeries ℚ) : PowerSeries (PowerSeries ℚ) :=
  evalZPS (expPSUnit 1) 0 (mapTheta PowerSeries.C f)
lemma evalU_add (f g : ThetaSeries ℚ) : evalU (f + g) = evalU f + evalU g := by
  refine PowerSeries.ext fun n => ?_; unfold evalU
  have hm : mapTheta PowerSeries.C (f + g) = mapTheta PowerSeries.C f + mapTheta PowerSeries.C g := by
    change mapThetaHom PowerSeries.C (f + g) = _; exact map_add _ _ _
  rw [hm, map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_add]
lemma evalU_sub (f g : ThetaSeries ℚ) : evalU (f - g) = evalU f - evalU g := by
  refine PowerSeries.ext fun n => ?_; unfold evalU
  have hm : mapTheta PowerSeries.C (f - g) = mapTheta PowerSeries.C f - mapTheta PowerSeries.C g := by
    change mapThetaHom PowerSeries.C (f - g) = _; exact map_sub _ _ _
  rw [hm, map_sub, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_sub]
lemma evalU_neg (f : ThetaSeries ℚ) : evalU (-f) = -evalU f := by
  refine PowerSeries.ext fun n => ?_; unfold evalU
  have hm : mapTheta PowerSeries.C (-f) = -mapTheta PowerSeries.C f := by
    change mapThetaHom PowerSeries.C (-f) = _; exact map_neg _ _
  rw [hm, map_neg, evalZPS_coeff, evalZPS_coeff, evalZCoeff_neg]
lemma evalU_mul {f g : ThetaSeries ℚ} (hf : 0 ≤ f.minSlope 0) (hg : 0 ≤ g.minSlope 0) :
    evalU (f * g) = evalU f * evalU g := by
  unfold evalU
  have hm : mapTheta PowerSeries.C (f * g) = mapTheta PowerSeries.C f * mapTheta PowerSeries.C g := by
    change mapThetaHom PowerSeries.C (f * g) = _; exact map_mul _ _ _
  have hf' : 0 ≤ (mapTheta PowerSeries.C f).minSlope 0 :=
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      have : f.coeff m k ≠ 0 := fun h0 => hne (by simp [mapTheta_coeff, h0])
      have := f.minSlope_le 0 this; linarith
  have hg' : 0 ≤ (mapTheta PowerSeries.C g).minSlope 0 :=
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      have : g.coeff m k ≠ 0 := fun h0 => hne (by simp [mapTheta_coeff, h0])
      have := g.minSlope_le 0 this; linarith
  rw [hm, evalZPS_mul (expPSUnit 1) 0 hf' hg']
lemma evalU_embedPS (a : PowerSeries ℚ) : evalU (embedPS a) = embedQ a := by
  refine PowerSeries.ext fun n => ?_; unfold evalU
  have hm : mapTheta PowerSeries.C (embedPS a) = embedPS (embedQ a) := by
    apply eq_iff; intro m k
    simp only [mapTheta_coeff, embedPS_coeff]
    split_ifs with h
    · rw [PowerSeries.coeff_map]
    · simp
  rw [hm, evalZPS_coeff]
  classical
  rw [evalZCoeff_eq_sum (expPSUnit 1) 0 (embedPS (embedQ a)) n {0}]
  · simp [embedPS_coeff]
  · intro m hm0; simp only [zero_mul, sub_zero, embedPS_coeff] at hm0
    by_contra hne; exact hm0 (by rw [if_neg (fun h => hne (Finset.mem_singleton.2 h.1))])
lemma evalU_deltaZ (f : ThetaSeries ℚ) : evalU (deltaZ f) = derivU (evalU f) := by
  refine PowerSeries.ext fun n => ?_; unfold evalU
  rw [derivU, PowerSeries.coeff_mk, evalZPS_coeff, evalZPS_coeff]
  classical
  let s := ((mapTheta PowerSeries.C f).finite_below 0 n).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum (expPSUnit 1) 0 (mapTheta PowerSeries.C (deltaZ f)) n s,
    evalZCoeff_eq_sum (expPSUnit 1) 0 (mapTheta PowerSeries.C f) n s, map_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [zero_mul, sub_zero, mapTheta_coeff, deltaZ_coeff, map_mul, map_intCast,
      dPS_mul, dPS_C, zero_mul, zero_add]
    rw [expPSUnit_zpow, mul_one, derivative_expPS, map_intCast]
    ring
  · intro m hm; simp only [zero_mul, sub_zero] at hm
    exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, hm⟩, rfl⟩
  · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff, deltaZ_coeff] at hm
    have hf : (mapTheta PowerSeries.C f).coeff m n ≠ 0 := by
      intro h0; apply hm; rw [mapTheta_coeff] at h0
      have : f.coeff m n = 0 := PowerSeries.C_injective (by simpa using h0)
      simp [this]
    exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, hf⟩, rfl⟩
lemma evalU_deltaQ (f : ThetaSeries ℚ) : evalU (deltaQ f) = deltaPS (evalU f) := by
  refine PowerSeries.ext fun n => ?_; unfold evalU
  rw [deltaPS_coeff, evalZPS_coeff, evalZPS_coeff]
  classical
  let s := ((mapTheta PowerSeries.C f).finite_below 0 n).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum (expPSUnit 1) 0 (mapTheta PowerSeries.C (deltaQ f)) n s,
    evalZCoeff_eq_sum (expPSUnit 1) 0 (mapTheta PowerSeries.C f) n s, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [zero_mul, sub_zero, mapTheta_coeff, deltaQ_coeff, map_mul, Int.cast_natCast, map_natCast]
    ring
  · intro m hm; simp only [zero_mul, sub_zero] at hm
    exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, hm⟩, rfl⟩
  · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff, deltaQ_coeff] at hm
    have hf : (mapTheta PowerSeries.C f).coeff m n ≠ 0 := by
      intro h0; apply hm; rw [mapTheta_coeff] at h0
      have : f.coeff m n = 0 := PowerSeries.C_injective (by simpa using h0)
      simp [this]
    exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, hf⟩, rfl⟩
noncomputable def qpochU : PowerSeries (PowerSeries ℚ) :=
  qpochPS (expPS 1) * qpochPS (expPS (-1))
lemma evalU_JProd_one :
    evalU (JProd (1 : ℚˣ)) = PowerSeries.C (1 - expPS 1) * qpochU := by
  unfold evalU qpochU
  have hm : mapTheta PowerSeries.C (JProd (1 : ℚˣ)) = JProd (1 : (PowerSeries ℚ)ˣ) := by
    rw [mapTheta_JProd, map_one]
  rw [hm, evalZPS_JProd_one (expPSUnit 1), map_sub, map_one]
  rfl

lemma qsmul_eq_CC (c : ℚ) (F : PowerSeries (PowerSeries ℚ)) :
    c • F = PowerSeries.C (PowerSeries.C c) * F := by
  ext n k; simp [PowerSeries.coeff_C_mul]
lemma coeff_qsmul (c : ℚ) (n : ℕ) (F : PowerSeries (PowerSeries ℚ)) :
    PowerSeries.coeff n (c • F) = c • PowerSeries.coeff n F := by
  rw [qsmul_eq_CC, PowerSeries.coeff_C_mul, C_mul_eq_smul]

structure Jet5 (K : Type*) where
  c0 : K
  c1 : K
  c2 : K
  c3 : K
  c4 : K
namespace Jet5
variable {K : Type*}
lemma ext_iff {x y : Jet5 K} :
    x = y ↔ x.c0 = y.c0 ∧ x.c1 = y.c1 ∧ x.c2 = y.c2 ∧ x.c3 = y.c3 ∧ x.c4 = y.c4 := by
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
    · show (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring
    · show (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 =
           a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring
    · show (a.c0 * b.c0) * c.c2 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c1 + (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c0 =
           a.c0 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) + a.c1 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c2 * (b.c0 * c.c0); ring
    · show (a.c0 * b.c0) * c.c3 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c2 + (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c1 +
             (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) * c.c0 =
           a.c0 * (b.c0 * c.c3 + b.c1 * c.c2 + b.c2 * c.c1 + b.c3 * c.c0) +
             a.c1 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
             a.c2 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c3 * (b.c0 * c.c0); ring
    · show (a.c0 * b.c0) * c.c4 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c3 + (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) * c.c2 +
             (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) * c.c1 +
             (a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0) * c.c0 =
           a.c0 * (b.c0 * c.c4 + b.c1 * c.c3 + b.c2 * c.c2 + b.c3 * c.c1 + b.c4 * c.c0) +
             a.c1 * (b.c0 * c.c3 + b.c1 * c.c2 + b.c2 * c.c1 + b.c3 * c.c0) +
             a.c2 * (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0) +
             a.c3 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c4 * (b.c0 * c.c0); ring
  one_mul a := by
    apply ext
    · show 1 * a.c0 = a.c0; ring
    · show 1 * a.c1 + 0 * a.c0 = a.c1; ring
    · show 1 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c2; ring
    · show 1 * a.c3 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c3; ring
    · show 1 * a.c4 + 0 * a.c3 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = a.c4; ring
  mul_one a := by
    apply ext
    · show a.c0 * 1 = a.c0; ring
    · show a.c0 * 0 + a.c1 * 1 = a.c1; ring
    · show a.c0 * 0 + a.c1 * 0 + a.c2 * 1 = a.c2; ring
    · show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 1 = a.c3; ring
    · show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 0 + a.c4 * 1 = a.c4; ring
  left_distrib a b c := by
    apply ext
    · show a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring
    · show a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) = (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring
    · show a.c0 * (b.c2 + c.c2) + a.c1 * (b.c1 + c.c1) + a.c2 * (b.c0 + c.c0) =
           (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0); ring
    · show a.c0 * (b.c3 + c.c3) + a.c1 * (b.c2 + c.c2) + a.c2 * (b.c1 + c.c1) + a.c3 * (b.c0 + c.c0) =
           (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) + (a.c0 * c.c3 + a.c1 * c.c2 + a.c2 * c.c1 + a.c3 * c.c0); ring
    · show a.c0 * (b.c4 + c.c4) + a.c1 * (b.c3 + c.c3) + a.c2 * (b.c2 + c.c2) + a.c3 * (b.c1 + c.c1) + a.c4 * (b.c0 + c.c0) =
           (a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0) + (a.c0 * c.c4 + a.c1 * c.c3 + a.c2 * c.c2 + a.c3 * c.c1 + a.c4 * c.c0); ring
  right_distrib a b c := by
    apply ext
    · show (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring
    · show (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 = (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring
    · show (a.c0 + b.c0) * c.c2 + (a.c1 + b.c1) * c.c1 + (a.c2 + b.c2) * c.c0 =
           (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0) + (b.c0 * c.c2 + b.c1 * c.c1 + b.c2 * c.c0); ring
    · show (a.c0 + b.c0) * c.c3 + (a.c1 + b.c1) * c.c2 + (a.c2 + b.c2) * c.c1 + (a.c3 + b.c3) * c.c0 =
           (a.c0 * c.c3 + a.c1 * c.c2 + a.c2 * c.c1 + a.c3 * c.c0) + (b.c0 * c.c3 + b.c1 * c.c2 + b.c2 * c.c1 + b.c3 * c.c0); ring
    · show (a.c0 + b.c0) * c.c4 + (a.c1 + b.c1) * c.c3 + (a.c2 + b.c2) * c.c2 + (a.c3 + b.c3) * c.c1 + (a.c4 + b.c4) * c.c0 =
           (a.c0 * c.c4 + a.c1 * c.c3 + a.c2 * c.c2 + a.c3 * c.c1 + a.c4 * c.c0) + (b.c0 * c.c4 + b.c1 * c.c3 + b.c2 * c.c2 + b.c3 * c.c1 + b.c4 * c.c0); ring
  zero_mul a := by
    apply ext
    · show 0 * a.c0 = 0; ring
    · show 0 * a.c1 + 0 * a.c0 = 0; ring
    · show 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring
    · show 0 * a.c3 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring
    · show 0 * a.c4 + 0 * a.c3 + 0 * a.c2 + 0 * a.c1 + 0 * a.c0 = 0; ring
  mul_zero a := by
    apply ext
    · show a.c0 * 0 = 0; ring
    · show a.c0 * 0 + a.c1 * 0 = 0; ring
    · show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 = 0; ring
    · show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 0 = 0; ring
    · show a.c0 * 0 + a.c1 * 0 + a.c2 * 0 + a.c3 * 0 + a.c4 * 0 = 0; ring
  mul_comm a b := by
    apply ext
    · show a.c0 * b.c0 = b.c0 * a.c0; ring
    · show a.c0 * b.c1 + a.c1 * b.c0 = b.c0 * a.c1 + b.c1 * a.c0; ring
    · show a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 = b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0; ring
    · show a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 = b.c0 * a.c3 + b.c1 * a.c2 + b.c2 * a.c1 + b.c3 * a.c0; ring
    · show a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 = b.c0 * a.c4 + b.c1 * a.c3 + b.c2 * a.c2 + b.c3 * a.c1 + b.c4 * a.c0; ring
def ofRing [CommRing K] : K →+* Jet5 K where
  toFun a := ⟨a, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by
    apply ext
    · show a * b = a * b; rfl
    · show 0 = a * 0 + 0 * b; ring
    · show 0 = a * 0 + 0 * 0 + 0 * b; ring
    · show 0 = a * 0 + 0 * 0 + 0 * 0 + 0 * b; ring
    · show 0 = a * 0 + 0 * 0 + 0 * 0 + 0 * 0 + 0 * b; ring
  map_zero' := rfl
  map_add' a b := by
    apply ext
    · show a + b = a + b; rfl
    · show 0 = 0 + 0; ring
    · show 0 = 0 + 0; ring
    · show 0 = 0 + 0; ring
    · show 0 = 0 + 0; ring
def mapHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : Jet5 R →+* Jet5 S where
  toFun x := ⟨φ x.c0, φ x.c1, φ x.c2, φ x.c3, φ x.c4⟩
  map_one' := by apply ext <;> first | exact map_one φ | exact map_zero φ
  map_mul' x y := by
    apply ext
    · show φ (x.c0 * y.c0) = φ x.c0 * φ y.c0; exact map_mul φ _ _
    · show φ (x.c0 * y.c1 + x.c1 * y.c0) = φ x.c0 * φ y.c1 + φ x.c1 * φ y.c0; simp
    · show φ (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) = φ x.c0 * φ y.c2 + φ x.c1 * φ y.c1 + φ x.c2 * φ y.c0; simp
    · show φ (x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0) = φ x.c0 * φ y.c3 + φ x.c1 * φ y.c2 + φ x.c2 * φ y.c1 + φ x.c3 * φ y.c0; simp
    · show φ (x.c0 * y.c4 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 + x.c4 * y.c0) = φ x.c0 * φ y.c4 + φ x.c1 * φ y.c3 + φ x.c2 * φ y.c2 + φ x.c3 * φ y.c1 + φ x.c4 * φ y.c0; simp
  map_zero' := by apply ext <;> exact map_zero φ
  map_add' x y := by apply ext <;> exact map_add φ _ _
def expVal (a : ℚ) : Jet5 ℚ := ⟨1, a, a ^ 2 / 2, a ^ 3 / 6, a ^ 4 / 24⟩
lemma expVal_zero : expVal 0 = 1 := by
  apply ext <;> (dsimp [expVal, OfNat.ofNat, One.one]; try norm_num)
lemma expVal_mul (a b : ℚ) : expVal a * expVal b = expVal (a + b) := by
  apply ext
  · show 1 * 1 = 1; ring
  · show 1 * b + a * 1 = a + b; ring
  · show 1 * (b ^ 2 / 2) + a * b + (a ^ 2 / 2) * 1 = (a + b) ^ 2 / 2; ring
  · show 1 * (b ^ 3 / 6) + a * (b ^ 2 / 2) + (a ^ 2 / 2) * b + (a ^ 3 / 6) * 1 = (a + b) ^ 3 / 6; ring
  · show 1 * (b ^ 4 / 24) + a * (b ^ 3 / 6) + (a ^ 2 / 2) * (b ^ 2 / 2) + (a ^ 3 / 6) * b + (a ^ 4 / 24) * 1 = (a + b) ^ 4 / 24; ring
def expUnit (a : ℚ) : (Jet5 ℚ)ˣ where
  val := expVal a
  inv := expVal (-a)
  val_inv := by rw [expVal_mul, add_neg_cancel, expVal_zero]
  inv_val := by rw [expVal_mul, neg_add_cancel, expVal_zero]
lemma expUnit_zpow (a : ℚ) (m : ℤ) : ((expUnit a ^ m : (Jet5 ℚ)ˣ) : Jet5 ℚ) = expVal ((m : ℚ) * a) := by
  induction m using Int.induction_on with
  | zero => simp [expVal_zero]
  | succ j ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change expVal ((j : ℚ) * a) * expVal a = _
    rw [expVal_mul]; congr 1; push_cast; ring
  | pred j ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change expVal ((-(j : ℚ)) * a) * expVal (-a) = _
    rw [expVal_mul]; congr 1; push_cast; ring
end Jet5
noncomputable def psJ0 {K : Type*} [CommRing K] (f : PowerSeries (Jet5 K)) : PowerSeries K :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).c0
noncomputable def psJ1 {K : Type*} [CommRing K] (f : PowerSeries (Jet5 K)) : PowerSeries K :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).c1
noncomputable def psJ2 {K : Type*} [CommRing K] (f : PowerSeries (Jet5 K)) : PowerSeries K :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).c2
noncomputable def psJ3 {K : Type*} [CommRing K] (f : PowerSeries (Jet5 K)) : PowerSeries K :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).c3
noncomputable def psJ4 {K : Type*} [CommRing K] (f : PowerSeries (Jet5 K)) : PowerSeries K :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).c4

private lemma two_mul_tri_div (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) := by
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
private lemma two_mul_pent_div (x : ℤ) : 2 * (x * (3 * x + 1) / 2) = x * (3 * x + 1) := by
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
private lemma JDiv_zero {K : Type*} [CommRing K] (c : Kˣ) : JDiv c 0 = JDiv0 c := by
  unfold JDiv
  apply eq_iff; intro m k
  rw [monomial_mul_coeff, shiftZ_coeff]
  simp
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
            have h2 := two_mul_tri_div s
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
      have h2 := two_mul_tri_div s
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
      have h2 := two_mul_tri_div s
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
          have h1 := two_mul_tri_div m
          have h2 := two_mul_pent_div (-m)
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
          have h2 := two_mul_tri_div m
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
          have h2 := two_mul_tri_div m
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
          have h2 := two_mul_tri_div m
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
theorem STilde_zero_sub_eulerProd {K : Type*} [CommRing K] :
    STilde (1 : Kˣ) (1 : Kˣ) 0 - embedPS (eulerProd (K := K)) * JProd (1 : Kˣ) =
      monomial 1 0 (1 : K) * STilde (1 : Kˣ) (1 : Kˣ) 1 := by
  have hsub : ∀ n : ℤ, JDiv (1 : Kˣ) n - JProd (1 : Kˣ) = monomial 1 n (1 : K) * JDiv (1 : Kˣ) n := fun n => by
    have h := one_sub_mul_JDiv (1 : Kˣ) n
    rw [sub_mul, one_mul, Units.val_one] at h
    calc JDiv (1 : Kˣ) n - JProd (1 : Kˣ)
        = JDiv (1 : Kˣ) n - (JDiv (1 : Kˣ) n - monomial 1 n (1 : K) * JDiv (1 : Kˣ) n) := by rw [h]
      _ = monomial 1 n (1 : K) * JDiv (1 : Kˣ) n := by ring
  rw [← theta3_one_zero_eq_eulerProd]
  apply eq_iff; intro m k
  rw [sub_coeff, monomial_mul_coeff, one_mul, sub_zero]
  let B : ℤ := |k| + 4
  have hS0 : (STilde (1 : Kˣ) (1 : Kˣ) 0).coeff m k =
      ∑ n ∈ Finset.Icc (-B) B, (if Even n then (1 : K) else -1) * (JDiv (1 : Kˣ) n).coeff m (k - n * (3 * n + 1) / 2) := by
    rw [STilde_coeff_eq_sum 1 1 0 m k B (by dsimp [B]; simp only [abs_zero]; omega)]
    refine Finset.sum_congr rfl fun n _ => by simp
  have hS1 : (STilde (1 : Kˣ) (1 : Kˣ) 1).coeff (m - 1) k =
      ∑ n ∈ Finset.Icc (-B) B, (if Even n then (1 : K) else -1) * (JDiv (1 : Kˣ) n).coeff (m - 1) (k - n * (3 * n + 1) / 2 - n) := by
    rw [STilde_coeff_eq_sum 1 1 1 (m - 1) k B (by dsimp [B]; simp only [abs_one]; omega)]
    refine Finset.sum_congr rfl fun n _ => by simp
  have hTh : (theta3 (1 : Kˣ) 0 * JProd (1 : Kˣ)).coeff m k =
      ∑ n ∈ Finset.Icc (-B) B, (if Even n then (1 : K) else -1) * (JProd (1 : Kˣ)).coeff m (k - n * (3 * n + 1) / 2) := by
    classical
    let Kset := Finset.Icc (0 : ℤ) (|k| + 2)
    have hmul : (theta3 (1 : Kˣ) 0 * JProd (1 : Kˣ)).coeff m k =
        ∑ y ∈ Kset, (theta3 (1 : Kˣ) 0).coeff 0 y * (JProd (1 : Kˣ)).coeff m (k - y) := by
      let T : Finset (ℤ × ℤ) := ({0} : Finset ℤ) ×ˢ Kset
      change (mul (theta3 (1 : Kˣ) 0) (JProd (1 : Kˣ))).coeff m k = _
      rw [mul_coeff_eq_sum (theta3 1 0) (JProd 1) m k T]
      · rw [Finset.sum_product, Finset.sum_singleton]; simp
      · rintro ⟨a, b⟩ ha hb
        have ha0 : a = 0 := by
          rw [theta3, theta3Z_coeff_eq_sum 0 1 0 a b (|b| + 2) (by simp only [abs_zero]; omega)] at ha
          by_contra hne; exact ha (Finset.sum_eq_zero fun r _ => by simp [hne])
        have hb0 : 0 ≤ b := by
          rw [theta3_one_zero_eq_eulerProd, embedPS_coeff] at ha
          split_ifs at ha with h
          · exact h.2
          · exact absurd rfl ha
        have hkb : 0 ≤ k - b := JProd_support_nonneg 1 hb
        have hkab := le_abs_self k; exact Finset.mem_product.2 ⟨Finset.mem_singleton.2 ha0, Finset.mem_Icc.2 ⟨hb0, by dsimp [Kset]; omega⟩⟩
    rw [hmul]
    have hexp : ∀ y ∈ Kset, (theta3 (1 : Kˣ) 0).coeff 0 y =
        ∑ n ∈ Finset.Icc (-B) B, if n * (3 * n + 1) / 2 = y then (if Even n then (1 : K) else -1) else 0 := fun y hy => by
      have hy' := Finset.mem_Icc.1 hy
      have hy_abs : |y| = y := abs_of_nonneg hy'.1
      rw [theta3, theta3Z_coeff_eq_sum 0 1 0 0 y B (by dsimp [B, Kset] at *; simp only [abs_zero, hy_abs]; omega)]
      refine Finset.sum_congr rfl fun n _ => by simp [eq_comm]
    rw [Finset.sum_congr rfl fun y hy => by rw [hexp y hy, Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hmem : n * (3 * n + 1) / 2 ∈ Kset
    · rw [Finset.sum_eq_single (n * (3 * n + 1) / 2)]
      · rw [if_pos rfl]
      · intro y _ hne; rw [if_neg hne.symm, zero_mul]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero fun y hy => by rw [if_neg (fun h : n * (3 * n + 1) / 2 = y => hmem (h ▸ hy)), zero_mul]]
      have hnn : 0 ≤ n * (3 * n + 1) / 2 := by
        have : 0 ≤ n * (3 * n + 1) := by
          rcases le_or_gt 0 n with hn | hn
          · nlinarith
          · have : n ≤ -1 := by omega
            nlinarith
        exact Int.ediv_nonneg this (by decide)
      have hgt : |k| + 2 < n * (3 * n + 1) / 2 := by
        dsimp [Kset] at hmem; rw [Finset.mem_Icc] at hmem; omega
      have hJ0 : (JProd (1 : Kˣ)).coeff m (k - n * (3 * n + 1) / 2) = 0 := by
        by_contra hne
        have hle := JProd_support_nonneg (1 : Kˣ) hne
        have hab := le_abs_self k
        omega
      rw [hJ0, mul_zero]
  rw [hS0, hTh, hS1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_sub]; congr 1
  have := congrArg (fun g : ThetaSeries K => g.coeff m (k - n * (3 * n + 1) / 2)) (hsub n)
  rw [sub_coeff, monomial_mul_coeff, one_mul] at this
  exact this
lemma JDiv_support_nonneg {K : Type*} [CommRing K] (c : Kˣ) (n : ℤ) {m k : ℤ}
    (h : (JDiv c n).coeff m k ≠ 0) : 0 ≤ k := by
  have hJD0 : ∀ {a b : ℤ}, (JDiv0 c).coeff a b ≠ 0 → a ^ 2 + |a| ≤ 2 * b := by
    intro a b hab
    classical
    change (mul (shiftZ 1 (qpochZPos (c : K))) (qpochZNeg ((c⁻¹ : Kˣ) : K))).coeff a b ≠ 0 at hab
    have hex : ∃ p ∈ (mul_support_finite (shiftZ 1 (qpochZPos (c : K)))
        (qpochZNeg ((c⁻¹ : Kˣ) : K)) a b).toFinset,
        (shiftZ 1 (qpochZPos (c : K))).coeff p.1 p.2 *
          (qpochZNeg ((c⁻¹ : Kˣ) : K)).coeff (a - p.1) (b - p.2) ≠ 0 := by
      by_contra hall; push Not at hall; exact hab (Finset.sum_eq_zero hall)
    rcases hex with ⟨p, hp, _⟩
    have ⟨hf, hg⟩ := (Set.Finite.mem_toFinset _).1 hp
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
    · rw [abs_of_nonneg ha]; nlinarith
    · rw [abs_of_neg ha]; nlinarith
  rw [JDiv, monomial_mul_coeff, shiftZ_coeff] at h
  have h0 : (JDiv0 c).coeff (m - n) (k - n * (n - 1) / 2 - n * (m - n)) ≠ 0 :=
    fun hz => h (by simp [hz])
  have hq := hJD0 h0
  set a := m - n
  have h2t := two_mul_tri_div n
  have hge : 0 ≤ (a + n) ^ 2 + |a| - n := by
    rcases le_or_gt n 0 with hn | hn
    · nlinarith [abs_nonneg a]
    · have habs : -a ≤ |a| := neg_le_abs a
      have hsq : 0 ≤ (a + n) * (a + n - 1) := by
        rcases le_or_gt (a + n) 0 with h1 | h1
        · nlinarith
        · have : 1 ≤ a + n := by omega
          nlinarith
      nlinarith
  linarith
private lemma mapTheta_shiftZ {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : ℤ) (f : ThetaSeries R) :
    mapTheta φ (shiftZ s f) = shiftZ s (mapTheta φ f) := by
  apply eq_iff; intro m n; simp [mapTheta_coeff, shiftZ_coeff]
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
private lemma mapTheta_JDiv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : Rˣ) (n : ℤ) :
    mapTheta φ (JDiv c n) = JDiv (Units.map φ.toMonoidHom c) n := by
  unfold JDiv
  rw [mapTheta_mul, mapTheta_monomial, mapTheta_shiftZ, mapTheta_JDiv0]
  congr 1; apply eq_iff; intro a b; simp only [monomial_coeff]
  by_cases h : a = n ∧ b = n * (n - 1) / 2
  · rw [if_pos h, if_pos h, map_mul]
    congr 1
    · split_ifs <;> simp
    · exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) c n)
  · rw [if_neg h, if_neg h]
noncomputable def R_u : PowerSeries (PowerSeries ℚ) := rankGF (expPSUnit 1)
noncomputable def coshU : PowerSeries ℚ := (1 / 2 : ℚ) • (expPS 1 + expPS (-1))
noncomputable def sinhU : PowerSeries ℚ := (1 / 2 : ℚ) • (expPS 1 - expPS (-1))
private noncomputable def agPhi : Jet5 ℚ →+* Jet5 (PowerSeries ℚ) := Jet5.mapHom PowerSeries.C
private noncomputable def agZJ : (Jet5 (PowerSeries ℚ))ˣ := Units.map Jet5.ofRing.toMonoidHom (expPSUnit 1)
private noncomputable def agEpJ (a : ℚ) : (Jet5 (PowerSeries ℚ))ˣ := Units.map agPhi.toMonoidHom (Jet5.expUnit a)
private noncomputable def agQp (a : ℚ) : PowerSeries (Jet5 (PowerSeries ℚ)) :=
  qpochPS ((agEpJ a * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) *
  qpochPS (((agEpJ a * agZJ)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))
private noncomputable def agHterm (a : ℚ) (n : ℤ) : PowerSeries (Jet5 (PowerSeries ℚ)) :=
  if n = 0 then 0
  else if 0 < n then
    PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) * ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
      PowerSeries.X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
      invOneSubPS ((agEpJ a * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) n.toNat
  else
    -(PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
        ((agEpJ (3 * a) ^ n * (agEpJ a * agZJ)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
      PowerSeries.X ^ ((n * (3 * n + 1) / 2).toNat) *
      invOneSubPS (((agEpJ a * agZJ)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat)
private noncomputable def agHJ (a : ℚ) : PowerSeries (Jet5 (PowerSeries ℚ)) :=
  PowerSeries.mk fun k => ∑ n ∈ Finset.Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), PowerSeries.coeff k (agHterm a n)
private noncomputable def agH0 : PowerSeries (PowerSeries ℚ) := psJ0 (agHJ 0)
private noncomputable def agJb (b : ℚ) : PowerSeries (Jet5 (PowerSeries ℚ)) :=
  PowerSeries.map agPhi (evalZPS (Jet5.expUnit b) 0 (JProd (1 : (Jet5 ℚ)ˣ)))
private noncomputable abbrev agJm1 : PowerSeries (Jet5 (PowerSeries ℚ)) := agJb (-1)
private noncomputable abbrev agJp2 : PowerSeries (Jet5 (PowerSeries ℚ)) := agJb 2
private noncomputable def agOm0 : PowerSeries (Jet5 (PowerSeries ℚ)) :=
  PowerSeries.C (1 - ((agEpJ 0 * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)))
private noncomputable def agOmp : PowerSeries (Jet5 (PowerSeries ℚ)) :=
  PowerSeries.C (1 - ((agEpJ 1 * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)))
private noncomputable def agOmm : PowerSeries (Jet5 (PowerSeries ℚ)) :=
  PowerSeries.C (1 - ((agEpJ (-1) * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)))

private lemma eulerProd_eq_embedQ : eulerProd (K := PowerSeries ℚ) = embedQ eulerProd := by
  apply PowerSeries.ext; intro k
  rw [embedQ, PowerSeries.coeff_map, ← qpochPS_one, ← qpochPS_one,
    ← qpochPSFin_coeff_eq_qpochPS (1 : ℚ) (M := k + 1) (Nat.lt_succ_self k),
    ← qpochPSFin_coeff_eq_qpochPS (1 : PowerSeries ℚ) (M := k + 1) (Nat.lt_succ_self k)]
  have hfin : PowerSeries.map PowerSeries.C (qpochPSFin (1 : ℚ) (k + 1)) = qpochPSFin (1 : PowerSeries ℚ) (k + 1) := by
    unfold qpochPSFin; rw [map_prod]; refine Finset.prod_congr rfl fun j _ => by simp
  have hk := congrArg (PowerSeries.coeff k) hfin
  rw [PowerSeries.coeff_map] at hk
  exact hk.symm
private lemma embedQ_one : embedQ (1 : PowerSeries ℚ) = 1 := map_one _
private lemma embedQ_mul (f g : PowerSeries ℚ) : embedQ (f * g) = embedQ f * embedQ g := map_mul _ f g
private lemma embedQ_pow (f : PowerSeries ℚ) (n : ℕ) : embedQ (f ^ n) = embedQ f ^ n := map_pow _ f n
private lemma embedQ_smul (c : ℚ) (f : PowerSeries ℚ) : embedQ (c • f) = c • embedQ f := by
  apply PowerSeries.ext; intro n
  rw [embedQ, PowerSeries.coeff_map, coeff_qsmul, PowerSeries.coeff_map, map_smul, smul_eq_mul]
  ext k; rw [PowerSeries.coeff_C, map_smul, PowerSeries.coeff_C, smul_eq_mul]; split_ifs <;> simp
private lemma C_C_mul_embedQ (c : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.C (PowerSeries.C c) * embedQ f = c • embedQ f := by
  apply PowerSeries.ext; intro n
  rw [PowerSeries.coeff_C_mul, coeff_qsmul]
  ext k; rw [PowerSeries.coeff_C_mul, map_smul, smul_eq_mul]
private lemma ag_hmin_J (c : (Jet5 ℚ)ˣ) : 0 ≤ (mapTheta agPhi (JProd c)).minSlope 0 :=
  minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
    rw [mapTheta_coeff] at hne
    have h0 : (JProd c).coeff m k ≠ 0 := fun hz => hne (by rw [hz, map_zero])
    linarith [JProd_support_nonneg c h0]
private lemma ag_hmin_S (c w₀ : (Jet5 ℚ)ˣ) : 0 ≤ (mapTheta agPhi (STilde c w₀ 1)).minSlope 0 :=
  minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
    rw [mapTheta_coeff] at hne
    have hne' : (STilde c w₀ 1).coeff m k ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    rw [STilde_coeff_eq_sum c w₀ 1 m k (|k| + 3) (by simp only [abs_one]; omega)] at hne'
    obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    have hjd := JDiv_support_nonneg c n (right_ne_zero_of_mul hn)
    have h2 := two_mul_pent_div n
    have hnn : 0 ≤ n * (3 * n + 3) := by
      rcases le_or_gt 0 n with h1 | h1
      · nlinarith
      · have : n ≤ -1 := by omega
        nlinarith
    linarith
private lemma ag_hmin_emb (p : PowerSeries (Jet5 ℚ)) : 0 ≤ (mapTheta agPhi (embedPS p)).minSlope 0 :=
  minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
    rw [mapTheta_coeff, embedPS_coeff] at hne; split_ifs at hne with h
    · linarith [h.2]
    · exact absurd (map_zero agPhi) hne
private lemma ag_hmin_C (c : Jet5 ℚ) : 0 ≤ (mapTheta agPhi (C c)).minSlope 0 :=
  minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
    rw [mapTheta_coeff, C_coeff] at hne; split_ifs at hne with h
    · rw [h.2]; linarith
    · exact absurd (map_zero agPhi) hne
private lemma ag_hJP_ev (a : ℚ) :
    evalZPS agZJ 0 (mapTheta agPhi (JProd (Jet5.expUnit a))) =
      PowerSeries.C (1 - ((agEpJ a * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) * agQp a := by
  have hm : mapTheta agPhi (JProd (Jet5.expUnit a)) = JProd (agEpJ a) := mapTheta_JProd agPhi (Jet5.expUnit a)
  rw [hm, ← scaleZ_JProd (agEpJ a), evalZPS_scaleZ, evalZPS_JProd_one (agEpJ a * agZJ), map_sub, map_one]; rfl
private lemma ag_psJ_mul (A B : PowerSeries (Jet5 (PowerSeries ℚ))) :
    psJ0 (A * B) = psJ0 A * psJ0 B ∧
    psJ1 (A * B) = psJ0 A * psJ1 B + psJ1 A * psJ0 B ∧
    psJ2 (A * B) = psJ0 A * psJ2 B + psJ1 A * psJ1 B + psJ2 A * psJ0 B ∧
    psJ3 (A * B) = psJ0 A * psJ3 B + psJ1 A * psJ2 B + psJ2 A * psJ1 B + psJ3 A * psJ0 B := by
  have hsum : ∀ (t : Finset (ℕ × ℕ)) (u : ℕ × ℕ → Jet5 (PowerSeries ℚ)),
      (∑ p ∈ t, u p).c0 = ∑ p ∈ t, (u p).c0 ∧ (∑ p ∈ t, u p).c1 = ∑ p ∈ t, (u p).c1 ∧
      (∑ p ∈ t, u p).c2 = ∑ p ∈ t, (u p).c2 ∧ (∑ p ∈ t, u p).c3 = ∑ p ∈ t, (u p).c3 := fun t u => by
    induction t using Finset.induction_on with
    | empty => exact ⟨rfl, rfl, rfl, rfl⟩
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
      exact ⟨congrArg (_ + ·) ih.1, congrArg (_ + ·) ih.2.1, congrArg (_ + ·) ih.2.2.1, congrArg (_ + ·) ih.2.2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply PowerSeries.ext; intro n
    simp only [psJ0, psJ1, psJ2, psJ3, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      ← Finset.sum_add_distrib]
    first | rw [(hsum _ _).1] | rw [(hsum _ _).2.1] | rw [(hsum _ _).2.2.1] | rw [(hsum _ _).2.2.2]
    exact Finset.sum_congr rfl fun p _ => rfl
private lemma ag_evalZPS_one : evalZPS agZJ 0 (1 : ThetaSeries (Jet5 (PowerSeries ℚ))) = 1 := by
  apply PowerSeries.ext; intro k; rw [evalZPS_coeff, PowerSeries.coeff_one]
  classical rw [evalZCoeff_eq_sum agZJ 0 1 k {0}]
  · simp only [Finset.sum_singleton, zero_mul, sub_zero, one_coeff, zpow_zero, Units.val_one, mul_one, true_and]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg (by omega), if_neg hk]
  · intro m hm; simp only [zero_mul, sub_zero, one_coeff] at hm
    split_ifs at hm with h
    · exact Finset.mem_singleton.2 h.1
    · exact absurd rfl hm
private lemma ag_evalZPS_monomial (m₀ : ℤ) (n₀ : ℕ) (c : Jet5 ℚ) :
    evalZPS agZJ 0 (mapTheta agPhi (monomial m₀ (n₀ : ℤ) c)) =
      PowerSeries.C (agPhi c * ((agZJ ^ m₀ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) * PowerSeries.X ^ n₀ := by
  apply PowerSeries.ext; intro k; rw [evalZPS_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  classical rw [evalZCoeff_eq_sum agZJ 0 _ k {m₀}]
  · simp only [Finset.sum_singleton, zero_mul, sub_zero, mapTheta_coeff, monomial_coeff, true_and]
    by_cases hk : k = n₀
    · subst hk; rw [if_pos rfl, if_pos rfl, mul_one]
    · rw [if_neg (by omega), if_neg hk, map_zero, zero_mul, mul_zero]
  · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff, monomial_coeff] at hm
    split_ifs at hm with h
    · exact Finset.mem_singleton.2 h.1
    · exact absurd (map_zero agPhi) hm
private lemma ag_hJD_ev (a : ℚ) (n : ℤ) :
    let cz : (Jet5 (PowerSeries ℚ))ˣ := agEpJ a * agZJ
    evalZPS agZJ 0 (mapTheta agPhi (JDiv (Jet5.expUnit a) n)) =
      agQp a * (if n = 0 then 1
              else if 0 < n then PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) * invOneSubPS (cz : Jet5 (PowerSeries ℚ)) n.toNat
              else -(PowerSeries.C ((1 - (cz : Jet5 (PowerSeries ℚ))) * ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
                PowerSeries.X ^ (-n).toNat * invOneSubPS ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat)) := by
  intro cz
  have hmin2 : 0 ≤ (mapTheta agPhi (JDiv (Jet5.expUnit a) n)).minSlope 0 :=
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      rw [mapTheta_coeff] at hne
      linarith [JDiv_support_nonneg _ _ (fun h0 => hne (by rw [h0, map_zero]))]
  by_cases hn0 : n = 0
  · subst hn0; rw [if_pos rfl, mul_one]
    have hJ0 : mapTheta agPhi (JDiv (Jet5.expUnit a) 0) = scaleZ (agEpJ a) (JDiv0 (1 : (Jet5 (PowerSeries ℚ))ˣ)) := by
      rw [JDiv_zero, mapTheta_JDiv0]; exact (scaleZ_JDiv0 (agEpJ a)).symm
    rw [hJ0, evalZPS_scaleZ, evalZPS_JDiv0_one cz]; rfl
  · rw [if_neg hn0]
    rcases lt_or_gt_of_ne hn0 with hn_neg | hn_pos
    · rw [if_neg (by omega)]
      have ho : (1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) * JDiv (Jet5.expUnit a) n =
          -(monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) * JProd (Jet5.expUnit a)) := by
        have h := congrArg (-(monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) * ·)
          (one_sub_mul_JDiv (Jet5.expUnit a) n)
        have hmul : monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) *
            monomial 1 n ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ) = 1 := by
          rw [monomial_mul_monomial, neg_add_cancel, neg_add_cancel]
          have : ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) * ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ) = 1 := by
            change Jet5.expVal (-a) * Jet5.expVal a = 1; rw [Jet5.expVal_mul, neg_add_cancel, Jet5.expVal_zero]
          rw [this]; rfl
        have hfac : 1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) =
            -(monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) *
              (1 - monomial 1 n ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ)) := by
          calc 1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)
              = monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) *
                  monomial 1 n ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ) -
                monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) := by rw [hmul]
            _ = _ := by ring
        calc (1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) * JDiv (Jet5.expUnit a) n
            = -(monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) *
                ((1 - monomial 1 n ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ)) * JDiv (Jet5.expUnit a) n) := by
              rw [hfac, mul_assoc]
          _ = -(monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) * JProd (Jet5.expUnit a)) := by
              rw [h]; ring
      have ho' := congrArg (evalZPS agZJ 0 ∘ mapTheta agPhi) ho
      dsimp only [Function.comp_apply] at ho'
      have hmin1 : 0 ≤ (mapTheta agPhi (1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ))).minSlope 0 :=
        minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
          rw [mapTheta_coeff, sub_coeff, one_coeff, monomial_coeff] at hne
          split_ifs at hne with h1 h2
          · omega
          · omega
          · omega
          · exact absurd (by simp) hne
      have hminM : 0 ≤ (mapTheta agPhi (monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ))).minSlope 0 :=
        minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
          rw [mapTheta_coeff, monomial_coeff] at hne
          split_ifs at hne with h
          · omega
          · exact absurd (map_zero agPhi) hne
      have hmL : mapTheta agPhi ((1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) * JDiv (Jet5.expUnit a) n) =
          mapTheta agPhi (1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) * mapTheta agPhi (JDiv (Jet5.expUnit a) n) :=
        mapTheta_mul agPhi _ _
      have hmR : mapTheta agPhi (-(monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) * JProd (Jet5.expUnit a))) =
          -(mapTheta agPhi (monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) * mapTheta agPhi (JProd (Jet5.expUnit a))) := by
        change mapThetaHom agPhi _ = -(mapThetaHom agPhi _ * mapThetaHom agPhi _); rw [map_neg, map_mul]
      have hneg : ∀ f : ThetaSeries (Jet5 (PowerSeries ℚ)), evalZPS agZJ 0 (-f) = -evalZPS agZJ 0 f := fun f => by
        apply PowerSeries.ext; intro k; rw [evalZPS_coeff, map_neg, evalZPS_coeff, evalZCoeff_neg]
      rw [hmL, hmR, evalZPS_mul agZJ 0 hmin1 hmin2, hneg, evalZPS_mul agZJ 0 hminM (ag_hmin_J _), ag_hJP_ev a] at ho'
      have hinv_a : agPhi ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) * ((agZJ ^ (-1 : ℤ) : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) =
          ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) := by
        have h1 : (agEpJ a)⁻¹ = Units.map agPhi.toMonoidHom (Jet5.expUnit (-a)) := by
          apply Units.ext
          have hmul : (agEpJ a : Jet5 (PowerSeries ℚ)) * agPhi ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ) = 1 := by
            change agPhi (Jet5.expVal a) * agPhi (Jet5.expVal (-a)) = 1
            rw [← map_mul, Jet5.expVal_mul, add_neg_cancel, Jet5.expVal_zero, map_one]
          have := congrArg (((agEpJ a)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ).val * ·) hmul
          rw [mul_one, ← mul_assoc, Units.inv_mul, one_mul] at this; exact this.symm
        rw [zpow_neg_one, show cz⁻¹ = (agEpJ a)⁻¹ * agZJ⁻¹ by simp [cz, mul_comm], Units.val_mul, h1]; rfl
      have hmn : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      have hevM : evalZPS agZJ 0 (mapTheta agPhi (monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ))) =
          PowerSeries.C ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) * PowerSeries.X ^ (-n).toNat := by
        rw [← hmn, ag_evalZPS_monomial, hinv_a, Int.toNat_natCast]
      have hev1 : evalZPS agZJ 0 (mapTheta agPhi (1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ))) =
          1 - PowerSeries.C ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) * PowerSeries.X ^ (-n).toNat := by
        have h1 : mapTheta agPhi (1 - monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) =
            1 - mapTheta agPhi (monomial (-1) (-n) ((Jet5.expUnit (-a) : (Jet5 ℚ)ˣ) : Jet5 ℚ)) := by
          change mapThetaHom agPhi _ = 1 - mapThetaHom agPhi _; rw [map_sub, map_one]
        rw [h1, evalZPS_sub, ag_evalZPS_one, hevM]
      rw [hev1, hevM] at ho'
      have hcan := one_sub_mul_invOneSubPS ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (by omega : 0 < (-n).toNat)
      have hmul := congrArg (invOneSubPS ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat * ·) ho'
      rw [← mul_assoc, mul_comm (invOneSubPS _ _), hcan, one_mul] at hmul
      rw [hmul, map_mul]; ring
    · rw [if_pos hn_pos]
      have ho := congrArg (evalZPS agZJ 0 ∘ mapTheta agPhi) (one_sub_mul_JDiv (Jet5.expUnit a) n)
      dsimp only [Function.comp_apply] at ho
      have hmin1 : 0 ≤ (mapTheta agPhi (1 - monomial 1 n ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ))).minSlope 0 :=
        minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
          rw [mapTheta_coeff, sub_coeff, one_coeff, monomial_coeff] at hne
          split_ifs at hne with h1 h2
          · omega
          · omega
          · omega
          · exact absurd (by simp) hne
      rw [mapTheta_mul, evalZPS_mul agZJ 0 hmin1 hmin2, ag_hJP_ev a] at ho
      have hmn : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      have hlin : evalZPS agZJ 0 (mapTheta agPhi (1 - monomial 1 n ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ))) =
          1 - PowerSeries.C (cz : Jet5 (PowerSeries ℚ)) * PowerSeries.X ^ n.toNat := by
        have h1 : mapTheta agPhi (1 - monomial 1 n ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ)) =
            1 - mapTheta agPhi (monomial 1 n ((Jet5.expUnit a : (Jet5 ℚ)ˣ) : Jet5 ℚ)) := by
          change mapThetaHom agPhi _ = 1 - mapThetaHom agPhi _; rw [map_sub, map_one]
        rw [h1, evalZPS_sub, ag_evalZPS_one, ← hmn, ag_evalZPS_monomial, zpow_one]
        rfl
      rw [hlin] at ho
      have hcan := one_sub_mul_invOneSubPS (cz : Jet5 (PowerSeries ℚ)) (by omega : 0 < n.toNat)
      have hmul := congrArg (invOneSubPS (cz : Jet5 (PowerSeries ℚ)) n.toNat * ·) ho
      rw [← mul_assoc, mul_comm (invOneSubPS _ _), hcan, one_mul] at hmul
      rw [hmul]; ring
private lemma exists_support_finset {R : Type*} [CommRing R]
    (F : ThetaSeries R) (G : ℤ → ThetaSeries R) (B k : ℤ) (e : ℤ → ℤ) :
    ∃ S : Finset ℤ,
      (∀ m : ℤ, F.coeff m (k - 0 * m) ≠ 0 → m ∈ S) ∧
      (∀ n ∈ Finset.Icc (-B) B, ∀ m : ℤ, (G n).coeff m (e n - 0 * m) ≠ 0 → m ∈ S) := by
  classical
  refine ⟨(F.finite_below 0 k).toFinset.image Prod.fst ∪
    (Finset.Icc (-B) B).biUnion fun n => ((G n).finite_below 0 (e n)).toFinset.image Prod.fst, ?_, ?_⟩
  · intro m hm
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, k - 0 * m),
      (F.finite_below 0 k).mem_toFinset.2 ⟨by dsimp; omega, hm⟩, rfl⟩)
  · intro n hn m hm
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨n, hn,
      Finset.mem_image.2 ⟨(m, e n - 0 * m),
        ((G n).finite_below 0 (e n)).mem_toFinset.2 ⟨by dsimp; omega, hm⟩, rfl⟩⟩)
set_option maxHeartbeats 400000 in
private lemma ag_hST_ev (a : ℚ) :
    evalZPS agZJ 0 (mapTheta agPhi (STilde (Jet5.expUnit a) (Jet5.expUnit (3 * a)) 1)) =
      agQp a * (1 + PowerSeries.C (1 - ((agEpJ a * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) * agHJ a) := by
  let cz : (Jet5 (PowerSeries ℚ))ˣ := agEpJ a * agZJ
  apply PowerSeries.ext; intro k
  rw [evalZPS_coeff, PowerSeries.coeff_mul]
  let B : ℤ := (k : ℤ) + 2
  have hcoeff_ST : evalZCoeff agZJ 0 (mapTheta agPhi (STilde (Jet5.expUnit a) (Jet5.expUnit (3 * a)) 1)) (k : ℤ) =
      ∑ n ∈ Finset.Icc (-B) B,
        (if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
        ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) *
        evalZCoeff agZJ 0 (mapTheta agPhi (JDiv (Jet5.expUnit a) n)) ((k : ℤ) - n * (3 * n + 1) / 2 - n) := by
    classical
    obtain ⟨S, hS1, hS2⟩ := exists_support_finset
      (mapTheta agPhi (STilde (Jet5.expUnit a) (Jet5.expUnit (3 * a)) 1))
      (fun n => mapTheta agPhi (JDiv (Jet5.expUnit a) n)) B (k : ℤ)
      (fun n => (k : ℤ) - n * (3 * n + 1) / 2 - n)
    rw [evalZCoeff_eq_sum agZJ 0 _ (k : ℤ) S hS1]
    have hterm : ∀ m ∈ S,
          (mapTheta agPhi (STilde (Jet5.expUnit a) (Jet5.expUnit (3 * a)) 1)).coeff m k * ((agZJ ^ m : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) =
          ∑ n ∈ Finset.Icc (-B) B,
            (if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
            ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) *
            ((mapTheta agPhi (JDiv (Jet5.expUnit a) n)).coeff m ((k : ℤ) - n * (3 * n + 1) / 2 - n) * ((agZJ ^ m : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) := fun m _ => by
        rw [mapTheta_coeff, STilde_coeff_eq_sum _ _ 1 m k (B + 1) (by dsimp [B]; rw [abs_one, abs_of_nonneg (Int.natCast_nonneg k)]; omega)]
        have hIcc : ∑ n ∈ Finset.Icc (-(B + 1)) (B + 1),
            (if Even n then (1 : Jet5 ℚ) else -1) * ((Jet5.expUnit (3 * a) ^ n : (Jet5 ℚ)ˣ) : Jet5 ℚ) *
            (JDiv (Jet5.expUnit a) n).coeff m ((k : ℤ) - n * (3 * n + 1) / 2 - 1 * n) =
            ∑ n ∈ Finset.Icc (-B) B,
            (if Even n then (1 : Jet5 ℚ) else -1) * ((Jet5.expUnit (3 * a) ^ n : (Jet5 ℚ)ˣ) : Jet5 ℚ) *
            (JDiv (Jet5.expUnit a) n).coeff m ((k : ℤ) - n * (3 * n + 1) / 2 - 1 * n) := by
          symm; refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun n hn hnot => ?_
          have hgt : k < n * (3 * n + 1) / 2 + 1 * n := by
            rw [Finset.mem_Icc] at hn hnot
            have h2 := two_mul_pent_div n
            dsimp [B] at hn hnot; rcases lt_or_ge n (-(↑k + 2)) with hlt | hge; · nlinarith
            · have : (k : ℤ) + 2 < n := by omega
              nlinarith
          have h0 : (JDiv (Jet5.expUnit a) n).coeff m ((k : ℤ) - n * (3 * n + 1) / 2 - 1 * n) = 0 := by
            by_contra hne; have := JDiv_support_nonneg _ _ hne; omega
          rw [h0, mul_zero]
        rw [hIcc, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, map_mul, ← mapTheta_coeff]
        have h1 : agPhi (if Even n then (1 : Jet5 ℚ) else -1) = if Even n then 1 else -1 := by split_ifs <;> simp
        have h2 : agPhi ((Jet5.expUnit (3 * a) ^ n : (Jet5 ℚ)ˣ) : Jet5 ℚ) = ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) := by
          have hu : Units.map agPhi.toMonoidHom (Jet5.expUnit (3 * a) ^ n) = agEpJ (3 * a) ^ n := map_zpow (Units.map agPhi.toMonoidHom) _ _
          exact congrArg Units.val hu
        rw [h1, h2, one_mul]; ring
    simp only [zero_mul, sub_zero]; rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.mul_sum]
    apply congrArg (((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
      ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) * ·)
    symm
    rw [evalZCoeff_eq_sum agZJ 0 (mapTheta agPhi (JDiv (Jet5.expUnit a) n)) ((k : ℤ) - n * (3 * n + 1) / 2 - n) S (hS2 n hn)]
    refine Finset.sum_congr rfl fun m _ => by simp
  rw [hcoeff_ST]
  have hsum_eq : ∑ n ∈ Finset.Icc (-B) B,
      (if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
      ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) *
      evalZCoeff agZJ 0 (mapTheta agPhi (JDiv (Jet5.expUnit a) n)) ((k : ℤ) - n * (3 * n + 1) / 2 - n) =
      PowerSeries.coeff k (agQp a) +
      ∑ n ∈ Finset.Icc (-B) B, PowerSeries.coeff k (agQp a * (PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) * agHterm a n)) := by
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-B) B := Finset.mem_Icc.2 ⟨by dsimp [B]; omega, by dsimp [B]; omega⟩
    have h0rhs : PowerSeries.coeff k (agQp a * (PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) * agHterm a 0)) = 0 := by
      have h0term : agHterm a 0 = 0 := by unfold agHterm; rw [if_pos rfl]
      rw [h0term, mul_zero, mul_zero, map_zero]
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem, h0rhs, zero_add]
    congr 1
    · rw [if_pos Even.zero, zpow_zero, Units.val_one, one_mul, one_mul,
        show (k : ℤ) - 0 * (3 * 0 + 1) / 2 - 0 = (k : ℤ) by norm_num, ← evalZPS_coeff, ag_hJD_ev a 0, if_pos rfl, mul_one]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_erase.1 hn).1
      have hnn : 0 ≤ n * (3 * n + 1) / 2 + n := by
        have h2 := two_mul_pent_div n
        have : 0 ≤ n * (3 * n + 3) := by
          rcases le_or_gt 0 n with h1 | h1
          · nlinarith
          · have : n ≤ -1 := by omega
            nlinarith
        linarith
      by_cases hle : (n * (3 * n + 1) / 2 + n).toNat ≤ k
      · have hsub_eq : ((k - (n * (3 * n + 1) / 2 + n).toNat : ℕ) : ℤ) = (k : ℤ) - n * (3 * n + 1) / 2 - n := by omega
        rw [← hsub_eq, ← evalZPS_coeff, ag_hJD_ev a n, if_neg hn0]
        dsimp only [agHterm]; rw [if_neg hn0]
        by_cases hpos : 0 < n
        · rw [if_pos hpos, if_pos hpos]
          have hre : agQp a * (PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) *
              (PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
                ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
              PowerSeries.X ^ (n * (3 * n + 1) / 2 + n).toNat * invOneSubPS (cz : Jet5 (PowerSeries ℚ)) n.toNat)) =
              PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
                ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
              (PowerSeries.X ^ (n * (3 * n + 1) / 2 + n).toNat *
                (agQp a * (PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) * invOneSubPS (cz : Jet5 (PowerSeries ℚ)) n.toNat))) := by ring
          dsimp only [cz] at hre ⊢
          rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos hle]
        · rw [if_neg hpos, if_neg hpos]
          have hre : agQp a * (PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) *
              -(PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
                ((agEpJ (3 * a) ^ n * cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
              PowerSeries.X ^ (n * (3 * n + 1) / 2).toNat * invOneSubPS ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat)) =
              PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
                ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
              (PowerSeries.X ^ (n * (3 * n + 1) / 2 + n).toNat *
                (agQp a * -(PowerSeries.C ((1 - (cz : Jet5 (PowerSeries ℚ))) * ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
                  PowerSeries.X ^ (-n).toNat * invOneSubPS ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat))) := by
            have hpow : (PowerSeries.X : PowerSeries (Jet5 (PowerSeries ℚ))) ^ (n * (3 * n + 1) / 2).toNat =
                PowerSeries.X ^ (n * (3 * n + 1) / 2 + n).toNat * PowerSeries.X ^ (-n).toNat := by
              rw [← pow_add]; congr 1; omega
            rw [hpow, Units.val_mul (agEpJ (3 * a) ^ n) cz⁻¹, map_mul, map_mul, map_mul, map_mul]; ring
          dsimp only [cz] at hre ⊢
          rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos hle]
      · push Not at hle
        have hneg_k : (k : ℤ) - n * (3 * n + 1) / 2 - n < 0 := by omega
        have hL0 : evalZCoeff agZJ 0 (mapTheta agPhi (JDiv (Jet5.expUnit a) n)) ((k : ℤ) - n * (3 * n + 1) / 2 - n) = 0 := by
          classical rw [evalZCoeff_eq_sum agZJ 0 _ _ ∅]; · simp
          · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff] at hm
            have := JDiv_support_nonneg (Jet5.expUnit a) n (fun h0 => hm (by rw [h0, map_zero])); omega
        rw [hL0, mul_zero]
        dsimp only [agHterm]; rw [if_neg hn0]
        by_cases hpos : 0 < n
        · rw [if_pos hpos]
          have hre : agQp a * (PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) *
              (PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
                ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
              PowerSeries.X ^ (n * (3 * n + 1) / 2 + n).toNat * invOneSubPS (cz : Jet5 (PowerSeries ℚ)) n.toNat)) =
              PowerSeries.X ^ (n * (3 * n + 1) / 2 + n).toNat *
                (agQp a * PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) *
                  PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
                    ((agEpJ (3 * a) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
                  invOneSubPS (cz : Jet5 (PowerSeries ℚ)) n.toNat) := by ring
          dsimp only [cz] at hre ⊢
          rw [hre, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
        · rw [if_neg hpos]
          have hlt2 : k < (n * (3 * n + 1) / 2).toNat := by omega
          have hre : agQp a * (PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) *
              -(PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
                ((agEpJ (3 * a) ^ n * cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
              PowerSeries.X ^ (n * (3 * n + 1) / 2).toNat * invOneSubPS ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat)) =
              PowerSeries.X ^ (n * (3 * n + 1) / 2).toNat *
                -(agQp a * PowerSeries.C (1 - (cz : Jet5 (PowerSeries ℚ))) *
                  PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
                    ((agEpJ (3 * a) ^ n * cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
                  invOneSubPS ((cz⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat) := by ring
          dsimp only [cz] at hre ⊢
          rw [hre, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [hsum_eq, ← PowerSeries.coeff_mul, mul_add, map_add, mul_one]; congr 1
  rw [← map_sum, ← Finset.mul_sum, ← Finset.mul_sum, ps_coeff_mul, ps_coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]; congr 1
  rw [map_sum]; dsimp only [agHJ]; rw [PowerSeries.coeff_mk]
  have hp2 : k - i ≤ k := Nat.sub_le k i
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by dsimp [B]; omega) (by dsimp [B]; omega)) fun n hn hnot => ?_
  have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hnot; intro h; subst h; exact hnot ⟨by omega, by omega⟩
  dsimp only [agHterm]; rw [if_neg hn0]
  have hgt : k - i < (n * (3 * n + 1) / 2 + n).toNat := by
    rw [Finset.mem_Icc] at hnot
    have h2 := two_mul_pent_div n
    have hnn_ki : (0 : ℤ) ≤ ((k - i : ℕ) : ℤ) := Int.natCast_nonneg _
    have hne0 : n ≤ -((k - i : ℕ) : ℤ) - 3 ∨ ((k - i : ℕ) : ℤ) + 3 ≤ n := by omega
    rcases hne0 with hlt | hge
    · have : ((k - i : ℕ) : ℤ) < n * (3 * n + 1) / 2 + n := by nlinarith
      omega
    · have : ((k - i : ℕ) : ℤ) < n * (3 * n + 1) / 2 + n := by nlinarith
      omega
  have hgt2 : k - i < (n * (3 * n + 1) / 2).toNat := by
    rw [Finset.mem_Icc] at hnot
    have h2 := two_mul_pent_div n
    have hnn_ki : (0 : ℤ) ≤ ((k - i : ℕ) : ℤ) := Int.natCast_nonneg _
    have hne0 : n ≤ -((k - i : ℕ) : ℤ) - 3 ∨ ((k - i : ℕ) : ℤ) + 3 ≤ n := by omega
    rcases hne0 with hlt | hge
    · have : ((k - i : ℕ) : ℤ) < n * (3 * n + 1) / 2 := by nlinarith
      omega
    · have : ((k - i : ℕ) : ℤ) < n * (3 * n + 1) / 2 := by nlinarith
      omega
  by_cases hpos : 0 < n
  · rw [if_pos hpos, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (not_le.2 hgt), mul_zero]
  · rw [if_neg hpos, map_neg, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (not_le.2 hgt2), mul_zero, neg_zero]

private lemma ag_hH0_R : PowerSeries.C (expPS 1) * (1 + PowerSeries.C (1 - expPS 1) * agH0) =
      embedQ eulerProd * (R_u - PowerSeries.C (1 - expPS 1)) := by
    have hbr := congrArg (evalU) (STilde_zero_sub_eulerProd (K := ℚ))
    have hminE : 0 ≤ (embedPS (eulerProd (K := ℚ))).minSlope 0 :=
      minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
        rw [embedPS_coeff] at hne; split_ifs at hne with h
        · linarith [h.2]
        · exact absurd rfl hne
    have hminJ : 0 ≤ (JProd (1 : ℚˣ) (K := ℚ)).minSlope 0 :=
      minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by linarith [JProd_support_nonneg (1 : ℚˣ) hne]
    have hminM : 0 ≤ (monomial (1 : ℤ) 0 (1 : ℚ)).minSlope 0 :=
      minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
        rw [monomial_coeff] at hne; split_ifs at hne with h
        · omega
        · exact absurd rfl hne
    have hminS1 : 0 ≤ (STilde (1 : ℚˣ) (1 : ℚˣ) 1).minSlope 0 :=
      minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
        rw [STilde_coeff_eq_sum 1 1 1 m k (|k| + 3) (by simp only [abs_one]; omega)] at hne
        obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hjd := JDiv_support_nonneg (1 : ℚˣ) n (right_ne_zero_of_mul hn)
        have h2 := two_mul_pent_div n
        have : 0 ≤ n * (3 * n + 3) := by
          rcases le_or_gt 0 n with h1 | h1
          · nlinarith
          · have : n ≤ -1 := by omega
            nlinarith
        linarith
    rw [evalU_sub, evalU_mul hminE hminJ, evalU_mul hminM hminS1, evalU_embedPS, evalU_JProd_one] at hbr
    have hM1 : evalU (monomial 1 0 (1 : ℚ)) = PowerSeries.C (expPS 1) := by
      apply PowerSeries.ext; intro k; rw [evalU, evalZPS_coeff, PowerSeries.coeff_C]
      classical rw [evalZCoeff_eq_sum (expPSUnit 1) 0 _ k {1}]
      · simp only [Finset.sum_singleton, zero_mul, sub_zero, mapTheta_coeff, monomial_coeff, zpow_one, true_and]
        by_cases hk : k = 0
        · subst hk; simp [expPSUnit]
        · rw [if_neg (by omega), if_neg hk, map_zero, zero_mul]
      · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff, monomial_coeff] at hm
        split_ifs at hm with h
        · exact Finset.mem_singleton.2 h.1
        · exact absurd (by simp) hm
    have hST0 : evalU (STilde (1 : ℚˣ) (1 : ℚˣ) 0) = embedQ eulerProd * qpochU * R_u := by
      have h := eulerProd_mul_qpoch_mul_rankGF (expPSUnit 1)
      have hm : mapTheta PowerSeries.C (STilde (1 : ℚˣ) (1 : ℚˣ) 0) = STilde (1 : (PowerSeries ℚ)ˣ) (1 : (PowerSeries ℚ)ˣ) 0 := by
        apply eq_iff; intro m k
        rw [mapTheta_coeff, STilde_coeff_eq_sum 1 1 0 m k (|k| + 3) (by simp only [abs_zero]; omega),
          STilde_coeff_eq_sum 1 1 0 m k (|k| + 3) (by simp only [abs_zero]; omega), map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, map_mul]
        have h1 : PowerSeries.C (if Even n then (1 : ℚ) else -1) = if Even n then 1 else -1 := by split_ifs <;> simp
        have h3 : PowerSeries.C ((JDiv (1 : ℚˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 0 * n)) =
            (JDiv (1 : (PowerSeries ℚ)ˣ) n).coeff m (k - n * (3 * n + 1) / 2 - 0 * n) := by
          have hJD : mapTheta PowerSeries.C (JDiv (1 : ℚˣ) n) = JDiv (1 : (PowerSeries ℚ)ˣ) n := by
            rw [mapTheta_JDiv, map_one]
          rw [← mapTheta_coeff, hJD]
        rw [h1, h3, one_zpow, Units.val_one, map_one, one_zpow, Units.val_one]
      change evalZPS (expPSUnit 1) 0 (mapTheta PowerSeries.C (STilde (1 : ℚˣ) (1 : ℚˣ) 0)) = _
      have h1 : ((expPSUnit 1 : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = expPS 1 := rfl
      have h2 : (((expPSUnit 1)⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = expPS (-1) := rfl
      rw [hm, ← h, h1, h2, eulerProd_eq_embedQ]; dsimp only [qpochU, R_u]; ring
    have hST1 : evalU (STilde (1 : ℚˣ) (1 : ℚˣ) 1) = qpochU * (1 + PowerSeries.C (1 - expPS 1) * agH0) := by
      have h0 := congrArg psJ0 (ag_hST_ev 0)
      have hL : psJ0 (evalZPS agZJ 0 (mapTheta agPhi (STilde (Jet5.expUnit 0) (Jet5.expUnit (3 * 0)) 1))) =
          evalU (STilde (1 : ℚˣ) (1 : ℚˣ) 1) := by
        have hu0 : Jet5.expUnit 0 = 1 := Units.ext Jet5.expVal_zero
        rw [mul_zero, hu0]
        apply PowerSeries.ext; intro k; rw [psJ0, PowerSeries.coeff_mk, evalZPS_coeff, evalU, evalZPS_coeff]
        let c0Hom : Jet5 (PowerSeries ℚ) →+* PowerSeries ℚ := {
          toFun := Jet5.c0, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
        have hmap : PowerSeries.map c0Hom (evalZPS agZJ 0 (mapTheta agPhi (STilde (1 : (Jet5 ℚ)ˣ) (1 : (Jet5 ℚ)ˣ) 1))) =
            evalZPS (expPSUnit 1) 0 (mapTheta PowerSeries.C (STilde (1 : ℚˣ) (1 : ℚˣ) 1)) := by
          rw [map_evalZPS]
          have h1 : Units.map c0Hom.toMonoidHom agZJ = expPSUnit 1 := Units.ext rfl
          rw [h1]; congr 1; apply eq_iff; intro m n
          rw [mapTheta_coeff, mapTheta_coeff, mapTheta_coeff,
            STilde_coeff_eq_sum 1 1 1 m n (|n| + 3) (by simp only [abs_one]; omega), STilde_coeff_eq_sum 1 1 1 m n (|n| + 3) (by simp only [abs_one]; omega),
            map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [map_mul, Units.val_one, one_zpow, mul_one]
          have h1' : c0Hom (agPhi (if Even r then (1 : Jet5 ℚ) else -1)) = PowerSeries.C (if Even r then (1 : ℚ) else -1) := by
            split_ifs <;> rfl
          have h2' : c0Hom (agPhi ((JDiv (1 : (Jet5 ℚ)ˣ) r).coeff m (n - r * (3 * r + 1) / 2 - 1 * r))) =
              PowerSeries.C ((JDiv (1 : ℚˣ) r).coeff m (n - r * (3 * r + 1) / 2 - 1 * r)) := by
            have hc0 : mapTheta (c0Hom.comp agPhi) (JDiv (1 : (Jet5 ℚ)ˣ) r) = mapTheta PowerSeries.C (JDiv (1 : ℚˣ) r) := by
              rw [mapTheta_JDiv, mapTheta_JDiv, map_one, map_one]
            simpa [mapTheta_coeff] using congrArg (fun g : ThetaSeries (PowerSeries ℚ) => g.coeff m (n - r * (3 * r + 1) / 2 - 1 * r)) hc0
          rw [h1', h2']
        simpa [c0Hom, PowerSeries.coeff_map] using congrArg (PowerSeries.coeff k) hmap
      have hR : psJ0 (agQp 0 * (1 + PowerSeries.C (1 - ((agEpJ 0 * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) * agHJ 0)) =
          qpochU * (1 + PowerSeries.C (1 - expPS 1) * agH0) := by
        let c0Hom : Jet5 (PowerSeries ℚ) →+* PowerSeries ℚ := {
          toFun := Jet5.c0, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
        have h0map : ∀ f : PowerSeries (Jet5 (PowerSeries ℚ)), psJ0 f = PowerSeries.map c0Hom f := fun f => by
          apply PowerSeries.ext; intro k; simp [psJ0, c0Hom]
        rw [h0map, map_mul, map_add, map_one, map_mul, PowerSeries.map_C]
        have hQ0 : PowerSeries.map c0Hom (agQp 0) = qpochU := by
          dsimp only [agQp, qpochU]; rw [map_mul]
          have hq : ∀ x : Jet5 (PowerSeries ℚ), PowerSeries.map c0Hom (qpochPS x) = qpochPS (c0Hom x) := fun x => by
            apply PowerSeries.ext; intro k; rw [PowerSeries.coeff_map, ← qpochPSFin_coeff_eq_qpochPS x (M := k + 1) (Nat.lt_succ_self k),
              ← qpochPSFin_coeff_eq_qpochPS (c0Hom x) (M := k + 1) (Nat.lt_succ_self k)]
            have hfin : PowerSeries.map c0Hom (qpochPSFin x (k + 1)) = qpochPSFin (c0Hom x) (k + 1) := by
              unfold qpochPSFin; rw [map_prod]; refine Finset.prod_congr rfl fun j _ => by simp
            simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff k) hfin
          rw [hq, hq]
          have h1 : c0Hom ((agEpJ 0 * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) = expPS 1 := by
            change (1 : PowerSeries ℚ) * expPS 1 = expPS 1; exact one_mul _
          have h2 : c0Hom (((agEpJ 0 * agZJ)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) = expPS (-1) := by
            have hu0 : agEpJ 0 = 1 := Units.ext (by change agPhi (Jet5.expVal 0) = 1; rw [Jet5.expVal_zero, map_one])
            rw [hu0, one_mul]; rfl
          rw [h1, h2]
        have hC0 : c0Hom (1 - ((agEpJ 0 * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) = 1 - expPS 1 := by
          rw [map_sub, map_one]; congr 1
          change (1 : PowerSeries ℚ) * expPS 1 = expPS 1; exact one_mul _
        rw [hQ0, hC0, ← h0map]; rfl
      rw [← hL, h0, hR]
    rw [hST0, hM1, hST1] at hbr
    have hqunit : IsUnit qpochU := PowerSeries.isUnit_iff_constantCoeff.2 (by
      unfold qpochU; rw [map_mul, qpochPS_constantCoeff, qpochPS_constantCoeff, mul_one]; exact isUnit_one)
    rcases hqunit with ⟨u, hu⟩
    have heq : qpochU * (PowerSeries.C (expPS 1) * (1 + PowerSeries.C (1 - expPS 1) * agH0)) =
        qpochU * (embedQ eulerProd * (R_u - PowerSeries.C (1 - expPS 1))) := by
      calc qpochU * (PowerSeries.C (expPS 1) * (1 + PowerSeries.C (1 - expPS 1) * agH0))
          = PowerSeries.C (expPS 1) * (qpochU * (1 + PowerSeries.C (1 - expPS 1) * agH0)) := by ring
        _ = embedQ eulerProd * qpochU * R_u - embedQ eulerProd * (PowerSeries.C (1 - expPS 1) * qpochU) := hbr.symm
        _ = qpochU * (embedQ eulerProd * (R_u - PowerSeries.C (1 - expPS 1))) := by ring
    rw [← hu] at heq
    have := congrArg (((u⁻¹ : (PowerSeries (PowerSeries ℚ))ˣ) : PowerSeries (PowerSeries ℚ)) * ·) heq
    rw [← mul_assoc, Units.inv_mul, one_mul, ← mul_assoc, Units.inv_mul, one_mul] at this; exact this


private lemma agH0_eq_direct :
    agH0 = PowerSeries.mk fun k => ∑ n ∈ Finset.Icc (-(k : ℤ) - 2) ((k : ℤ) + 2),
      if n = 0 then 0 else if 0 < n then
        PowerSeries.coeff k (PowerSeries.C (if Even n then (1 : PowerSeries ℚ) else -1) *
          PowerSeries.X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
          (PowerSeries.mk fun j => if n.toNat ∣ j then expPS 1 ^ (j / n.toNat) else 0))
      else -PowerSeries.coeff k (PowerSeries.C ((if Even n then (1 : PowerSeries ℚ) else -1) * expPS (-1)) *
          PowerSeries.X ^ ((n * (3 * n + 1) / 2).toNat) *
          (PowerSeries.mk fun j => if (-n).toNat ∣ j then expPS (-1) ^ (j / (-n).toNat) else 0)) := by
  let c0Hom : Jet5 (PowerSeries ℚ) →+* PowerSeries ℚ :=
    { toFun := Jet5.c0, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  apply PowerSeries.ext; intro k; rw [agH0, psJ0, agHJ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hsum : (∑ n ∈ Finset.Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), PowerSeries.coeff k (agHterm 0 n)).c0 =
      ∑ n ∈ Finset.Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), (PowerSeries.coeff k (agHterm 0 n)).c0 := by
    change c0Hom (∑ n ∈ Finset.Icc (-(k : ℤ) - 2) ((k : ℤ) + 2), PowerSeries.coeff k (agHterm 0 n)) = _
    rw [map_sum]; rfl
  rw [hsum]; refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [agHterm]
  by_cases h0 : n = 0
  · rw [if_pos h0, if_pos h0, map_zero]; rfl
  · rw [if_neg h0, if_neg h0]
    have hep : (agEpJ 0 : (Jet5 (PowerSeries ℚ))ˣ) = 1 := Units.ext (by
      change agPhi (Jet5.expVal 0) = 1; rw [Jet5.expVal_zero, map_one])
    have hep3 : (agEpJ (3 * 0) : (Jet5 (PowerSeries ℚ))ˣ) = 1 := by rw [mul_zero]; exact hep
    by_cases hpos : 0 < n
    · rw [if_pos hpos, if_pos hpos]
      have hm : n.toNat ≠ 0 := by omega
      have hmap : PowerSeries.map c0Hom (PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
            ((agEpJ (3 * 0) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
          PowerSeries.X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
          invOneSubPS ((agEpJ 0 * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) n.toNat) =
          PowerSeries.C (if Even n then (1 : PowerSeries ℚ) else -1) *
            PowerSeries.X ^ ((n * (3 * n + 1) / 2 + n).toNat) *
            (PowerSeries.mk fun j => if n.toNat ∣ j then expPS 1 ^ (j / n.toNat) else 0) := by
        rw [map_mul, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X]
        have hc1 : c0Hom ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
            ((agEpJ (3 * 0) ^ n : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) =
            if Even n then (1 : PowerSeries ℚ) else -1 := by
          rw [hep3, one_zpow, Units.val_one, mul_one]; split_ifs <;> rfl
        have hinv : PowerSeries.map c0Hom (invOneSubPS ((agEpJ 0 * agZJ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) n.toNat) =
            PowerSeries.mk fun j => if n.toNat ∣ j then expPS 1 ^ (j / n.toNat) else 0 := by
          apply PowerSeries.ext; intro j; rw [PowerSeries.coeff_map, invOneSubPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg hm]
          split_ifs with hd
          · rw [map_pow]; congr 1; rw [hep, one_mul]; rfl
          · exact map_zero _
        rw [hc1, hinv]
      have hkc := congrArg (PowerSeries.coeff k) hmap
      rw [PowerSeries.coeff_map] at hkc; exact hkc
    · rw [if_neg hpos, if_neg hpos]
      have hm : (-n).toNat ≠ 0 := by omega
      have hmap : PowerSeries.map c0Hom (-(PowerSeries.C ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
            ((agEpJ (3 * 0) ^ n * (agEpJ 0 * agZJ)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) *
          PowerSeries.X ^ ((n * (3 * n + 1) / 2).toNat) *
          invOneSubPS (((agEpJ 0 * agZJ)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat)) =
          -(PowerSeries.C ((if Even n then (1 : PowerSeries ℚ) else -1) * expPS (-1)) *
            PowerSeries.X ^ ((n * (3 * n + 1) / 2).toNat) *
            (PowerSeries.mk fun j => if (-n).toNat ∣ j then expPS (-1) ^ (j / (-n).toNat) else 0)) := by
        rw [map_neg, map_mul, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X]
        have hc1 : c0Hom ((if Even n then (1 : Jet5 (PowerSeries ℚ)) else -1) *
            ((agEpJ (3 * 0) ^ n * (agEpJ 0 * agZJ)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ))) =
            (if Even n then (1 : PowerSeries ℚ) else -1) * expPS (-1) := by
          rw [hep3, one_zpow, one_mul, hep, one_mul, map_mul]
          congr 1; split_ifs <;> rfl
        have hinv : PowerSeries.map c0Hom (invOneSubPS (((agEpJ 0 * agZJ)⁻¹ : (Jet5 (PowerSeries ℚ))ˣ) : Jet5 (PowerSeries ℚ)) (-n).toNat) =
            PowerSeries.mk fun j => if (-n).toNat ∣ j then expPS (-1) ^ (j / (-n).toNat) else 0 := by
          apply PowerSeries.ext; intro j; rw [PowerSeries.coeff_map, invOneSubPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg hm]
          split_ifs with hd
          · rw [map_pow]; congr 1; rw [hep, one_mul]; rfl
          · exact map_zero _
        rw [hc1, hinv]
      have hkc := congrArg (PowerSeries.coeff k) hmap
      rw [PowerSeries.coeff_map, map_neg] at hkc; exact hkc

end LeafAgH0R

theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1.H4 := by
  dsimp only [OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1.H4]
  have heu : Ring.inverse (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)) = LeafAgH0R.eulerProd := by
    have hP : (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)) = LeafAgH0R.partGF := by
      ext n; simp [LeafAgH0R.partGF_coeff]
    rw [hP]
    have hPu : IsUnit LeafAgH0R.partGF :=
      isUnit_iff_exists_inv.2 ⟨LeafAgH0R.eulerProd, mul_comm LeafAgH0R.eulerProd LeafAgH0R.partGF ▸ LeafAgH0R.eulerProd_mul_partGF⟩
    calc Ring.inverse LeafAgH0R.partGF
        = Ring.inverse LeafAgH0R.partGF * (LeafAgH0R.partGF * LeafAgH0R.eulerProd) := by rw [mul_comm LeafAgH0R.partGF LeafAgH0R.eulerProd, LeafAgH0R.eulerProd_mul_partGF, mul_one]
      _ = (Ring.inverse LeafAgH0R.partGF * LeafAgH0R.partGF) * LeafAgH0R.eulerProd := by ring
      _ = LeafAgH0R.eulerProd := by rw [Ring.inverse_mul_cancel _ hPu, one_mul]
  have hR : (PowerSeries.mk fun n => ∑ p : Nat.Partition n, LeafAgH0R.expPS (OMA.S_arxiv_2005_01272.rank p : ℚ)) = LeafAgH0R.R_u := by
    apply PowerSeries.ext; intro n; rw [LeafAgH0R.R_u, LeafAgH0R.rankGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [LeafAgH0R.expPSUnit_zpow, mul_one]
  have hexp : ∀ c : ℚ, (PowerSeries.mk fun k => c ^ k / (k.factorial : ℚ)) = LeafAgH0R.expPS c := fun _ => rfl
  simp_rw [hexp]
  rw [heu, hR, ← LeafAgH0R.agH0_eq_direct]
  exact LeafAgH0R.ag_hH0_R
