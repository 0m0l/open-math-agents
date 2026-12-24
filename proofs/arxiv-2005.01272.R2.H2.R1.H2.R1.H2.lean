import OMAReductions.R_arxiv_2005_01272_R2_H2_R1_H2_R1

namespace LeafGarvanMao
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

lemma evalZCoeff_shiftZ (c : Kˣ) (k s : ℤ) (f : ThetaSeries K) (n : ℤ) :
    evalZCoeff c k (shiftZ s f) n = evalZCoeff c (k + s) f n := by
  classical
  let S1 := ((shiftZ s f).finite_below k n).toFinset.image Prod.fst
  let S2 := (f.finite_below (k + s) n).toFinset.image Prod.fst
  let S := S1 ∪ S2
  rw [evalZCoeff_eq_sum c k (shiftZ s f) n S, evalZCoeff_eq_sum c (k + s) f n S]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [shiftZ_coeff]; congr 2; ring
  · intro m hm
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, n - (k + s) * m),
      (Set.Finite.mem_toFinset _).2 ⟨by ring_nf; exact le_refl n, hm⟩, rfl⟩)
  · intro m hm
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, n - k * m),
      (Set.Finite.mem_toFinset _).2 ⟨by ring_nf; exact le_refl n, hm⟩, rfl⟩)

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

noncomputable def lambertPS (a : K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc 1 n, PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ m * invOneSubPS a m)

end LocalK2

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


lemma eu_pent_eq_eulerProd :
    (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
    eulerProd (K := ℤ) := by
  have heul_pent : ∀ n : ℕ, PowerSeries.coeff n (eulerProd (K := ℤ)) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if k * (3 * k + 1) / 2 = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0 := fun n => by
    have h1 := congrArg (fun f : ThetaSeries ℤ => f.coeff 0 (n : ℤ)) (theta3_one_zero_eq_eulerProd (K := ℤ))
    rw [embedPS_coeff, if_pos ⟨rfl, Int.natCast_nonneg n⟩, Int.toNat_natCast] at h1
    rw [← h1]
    change (theta3Z 0 (1 : ℤˣ) 0).coeff 0 (n : ℤ) = _
    rw [theta3Z_coeff_eq_sum 0 (1 : ℤˣ) 0 0 (n : ℤ) ((n : ℤ) + 2) (by simp)]
    refine Finset.sum_congr rfl fun k _ => by simp [eq_comm]
  ext n; rw [PowerSeries.coeff_mk, heul_pent n]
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

lemma scaleZ_one {K : Type*} [CommRing K] (f : ThetaSeries K) :
    scaleZ (1 : Kˣ) f = f := by
  apply eq_iff; intro m n; simp [scaleZ_coeff]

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


private abbrev Prem : Prop :=
  E5Z * P1Z * P2Z = eulerProd (K := ℤ) ∧
  P1Z * dissect5 0 (eulerProd (K := ℤ)) = E5Z * P2Z ∧
  dissect5 1 (eulerProd (K := ℤ)) = -E5Z ∧
  P2Z * dissect5 2 (eulerProd (K := ℤ)) = -(E5Z * P1Z) ∧
  dissect5 3 (eulerProd (K := ℤ)) = 0 ∧
  dissect5 4 (eulerProd (K := ℤ)) = 0



lemma dissect5_decomp {K : Type*} [CommRing K] (f : PowerSeries K) :
    f = psPow 5 (dissect5 0 f) +
        PowerSeries.X * psPow 5 (dissect5 1 f) +
        PowerSeries.X ^ 2 * psPow 5 (dissect5 2 f) +
        PowerSeries.X ^ 3 * psPow 5 (dissect5 3 f) +
        PowerSeries.X ^ 4 * psPow 5 (dissect5 4 f) := by
  apply eq_of_dissect5_eq; intro r hr
  have hpow0 : psPow 5 (dissect5 0 f) = PowerSeries.X ^ 0 * psPow 5 (dissect5 0 f) := by simp
  have hpow1 : PowerSeries.X * psPow 5 (dissect5 1 f) = PowerSeries.X ^ 1 * psPow 5 (dissect5 1 f) := by simp
  rw [dissect5_add, dissect5_add, dissect5_add, dissect5_add, hpow0, hpow1,
    dissect5_X_pow_mul_psPow5 r 0 hr (by omega),
    dissect5_X_pow_mul_psPow5 r 1 hr (by omega),
    dissect5_X_pow_mul_psPow5 r 2 hr (by omega),
    dissect5_X_pow_mul_psPow5 r 3 hr (by omega),
    dissect5_X_pow_mul_psPow5 r 4 hr (by omega)]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp
lemma dissect5_X_pow_mul {K : Type*} [CommRing K] (j : ℕ) (hj : j < 5) (r : ℕ) (hr : r < 5)
    (f : PowerSeries K) :
    dissect5 r (PowerSeries.X ^ j * f) =
      if j ≤ r then dissect5 (r - j) f else PowerSeries.X * dissect5 (r + 5 - j) f := by
  ext n
  rw [dissect5_coeff, PowerSeries.coeff_X_pow_mul']
  split_ifs with h1 h2 h3
  · rw [dissect5_coeff]; exact congrArg (fun k => PowerSeries.coeff k f) (by omega)
  · by_cases hn : n = 0
    · subst hn; omega
    · rw [show PowerSeries.X * dissect5 (r + 5 - j) f = PowerSeries.X ^ 1 * dissect5 (r + 5 - j) f by simp,
        PowerSeries.coeff_X_pow_mul', if_pos (by omega), dissect5_coeff]
      exact congrArg (fun k => PowerSeries.coeff k f) (by omega)
  · exfalso; omega
  · rw [show PowerSeries.X * dissect5 (r + 5 - j) f = PowerSeries.X ^ 1 * dissect5 (r + 5 - j) f by simp,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
lemma dissect5_mul {K : Type*} [CommRing K] (f g : PowerSeries K) (r : ℕ) (hr : r < 5) :
    dissect5 r (f * g) =
      (∑ i ∈ Finset.range (r + 1), dissect5 i f * dissect5 (r - i) g) +
      PowerSeries.X * ∑ i ∈ Finset.Icc (r + 1) 4, dissect5 i f * dissect5 (r + 5 - i) g := by
  conv_lhs => rw [dissect5_decomp f]
  have hmul : (psPow 5 (dissect5 0 f) + PowerSeries.X * psPow 5 (dissect5 1 f) +
        PowerSeries.X ^ 2 * psPow 5 (dissect5 2 f) + PowerSeries.X ^ 3 * psPow 5 (dissect5 3 f) +
        PowerSeries.X ^ 4 * psPow 5 (dissect5 4 f)) * g =
      psPow 5 (dissect5 0 f) * (PowerSeries.X ^ 0 * g) +
      psPow 5 (dissect5 1 f) * (PowerSeries.X ^ 1 * g) +
      psPow 5 (dissect5 2 f) * (PowerSeries.X ^ 2 * g) +
      psPow 5 (dissect5 3 f) * (PowerSeries.X ^ 3 * g) +
      psPow 5 (dissect5 4 f) * (PowerSeries.X ^ 4 * g) := by ring
  rw [hmul, dissect5_add, dissect5_add, dissect5_add, dissect5_add,
    dissect5_psPow5_mul r hr, dissect5_psPow5_mul r hr, dissect5_psPow5_mul r hr,
    dissect5_psPow5_mul r hr, dissect5_psPow5_mul r hr,
    dissect5_X_pow_mul 0 (by omega) r hr, dissect5_X_pow_mul 1 (by omega) r hr,
    dissect5_X_pow_mul 2 (by omega) r hr, dissect5_X_pow_mul 3 (by omega) r hr,
    dissect5_X_pow_mul 4 (by omega) r hr]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]; ring
  · simp [Finset.sum_range_succ, show Finset.Icc 2 4 = {2, 3, 4} by decide]; ring
  · simp [Finset.sum_range_succ, show Finset.Icc 3 4 = {3, 4} by decide]; ring
  · simp [Finset.sum_range_succ]; ring
  · simp [Finset.sum_range_succ]
noncomputable abbrev phi5 : Polynomial ℚ :=
  Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
abbrev Q5 : Type := AdjoinRoot phi5
noncomputable def zetaVal : Q5 := AdjoinRoot.root phi5
private lemma phi5_tail_degree_lt :
    (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).degree < (4 : ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.2 (by decide)
      · rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.2 (by decide)
    · rw [Polynomial.degree_X]; exact WithBot.coe_lt_coe.2 (by decide)
  · rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.2 (by decide)
lemma phi5_monic : phi5.Monic := by
  have h4 : (Polynomial.X ^ 4 : Polynomial ℚ).degree = (4 : ℕ) := Polynomial.degree_X_pow 4
  have heq : phi5 = Polynomial.X ^ 4 + (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
    unfold phi5; ring
  rw [heq]
  exact (Polynomial.monic_X_pow 4).add_of_left (by rw [h4]; exact phi5_tail_degree_lt)
lemma phi5_natDegree : phi5.natDegree = 4 := by
  have heq : phi5 = Polynomial.X ^ 4 + (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
    unfold phi5; ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_degree_lt]
  · exact Polynomial.natDegree_X_pow 4
  · rw [Polynomial.degree_X_pow]; exact phi5_tail_degree_lt
lemma zetaVal_sum : 1 + zetaVal + zetaVal ^ 2 + zetaVal ^ 3 + zetaVal ^ 4 = 0 := by
  have h := AdjoinRoot.eval₂_root phi5
  unfold phi5 at h
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at h
  change AdjoinRoot.root phi5 ^ 4 + AdjoinRoot.root phi5 ^ 3 + AdjoinRoot.root phi5 ^ 2 + AdjoinRoot.root phi5 + 1 = 0 at h
  unfold zetaVal
  linear_combination h
lemma zetaVal_pow4 : zetaVal ^ 4 = -(1 + zetaVal + zetaVal ^ 2 + zetaVal ^ 3) := by
  linear_combination zetaVal_sum
lemma zetaVal_pow5 : zetaVal ^ 5 = 1 := by
  linear_combination (zetaVal - 1) * zetaVal_sum
noncomputable def zeta : Q5ˣ where
  val := zetaVal
  inv := zetaVal ^ 4
  val_inv := by rw [← pow_succ', zetaVal_pow5]
  inv_val := by rw [← pow_succ, zetaVal_pow5]
lemma zeta_val : (zeta : Q5) = zetaVal := rfl
lemma zeta_inv_val : ((zeta⁻¹ : Q5ˣ) : Q5) = zetaVal ^ 4 := rfl
lemma zeta_pow5 : zeta ^ 5 = 1 := Units.ext (by simp [zeta_val, zetaVal_pow5])
lemma one_sub_zeta_mul_inv :
    (1 - zetaVal) * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3) = 5 := by
  linear_combination -zetaVal_sum
lemma one_sub_zeta2_mul_inv :
    (1 - zetaVal ^ 2) * (2 - zetaVal + zetaVal ^ 2 - 2 * zetaVal ^ 3) = 5 := by
  linear_combination 2 * zetaVal_pow5 - zetaVal_sum
lemma one_sub_zeta_isUnit : IsUnit (1 - zetaVal) := by
  have h5 : (5 : Q5) * algebraMap ℚ Q5 (1 / 5) = 1 := by
    rw [show (5 : Q5) = algebraMap ℚ Q5 5 from (map_ofNat (algebraMap ℚ Q5) 5).symm, ← map_mul]; norm_num
  refine ⟨⟨1 - zetaVal, algebraMap ℚ Q5 (1 / 5) * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3), ?_, ?_⟩, rfl⟩
  · calc (1 - zetaVal) * (algebraMap ℚ Q5 (1 / 5) * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))
        = ((1 - zetaVal) * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3)) * algebraMap ℚ Q5 (1 / 5) := by ring
      _ = 5 * algebraMap ℚ Q5 (1 / 5) := by rw [one_sub_zeta_mul_inv]
      _ = 1 := h5
  · calc algebraMap ℚ Q5 (1 / 5) * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3) * (1 - zetaVal)
        = ((1 - zetaVal) * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3)) * algebraMap ℚ Q5 (1 / 5) := by ring
      _ = 5 * algebraMap ℚ Q5 (1 / 5) := by rw [one_sub_zeta_mul_inv]
      _ = 1 := h5
lemma one_sub_zeta2_isUnit : IsUnit (1 - zetaVal ^ 2) := by
  have h5 : (5 : Q5) * algebraMap ℚ Q5 (1 / 5) = 1 := by
    rw [show (5 : Q5) = algebraMap ℚ Q5 5 from (map_ofNat (algebraMap ℚ Q5) 5).symm, ← map_mul]; norm_num
  refine ⟨⟨1 - zetaVal ^ 2, algebraMap ℚ Q5 (1 / 5) * (2 - zetaVal + zetaVal ^ 2 - 2 * zetaVal ^ 3), ?_, ?_⟩, rfl⟩
  · calc (1 - zetaVal ^ 2) * (algebraMap ℚ Q5 (1 / 5) * (2 - zetaVal + zetaVal ^ 2 - 2 * zetaVal ^ 3))
        = ((1 - zetaVal ^ 2) * (2 - zetaVal + zetaVal ^ 2 - 2 * zetaVal ^ 3)) * algebraMap ℚ Q5 (1 / 5) := by ring
      _ = 5 * algebraMap ℚ Q5 (1 / 5) := by rw [one_sub_zeta2_mul_inv]
      _ = 1 := h5
  · calc algebraMap ℚ Q5 (1 / 5) * (2 - zetaVal + zetaVal ^ 2 - 2 * zetaVal ^ 3) * (1 - zetaVal ^ 2)
        = ((1 - zetaVal ^ 2) * (2 - zetaVal + zetaVal ^ 2 - 2 * zetaVal ^ 3)) * algebraMap ℚ Q5 (1 / 5) := by ring
      _ = 5 * algebraMap ℚ Q5 (1 / 5) := by rw [one_sub_zeta2_mul_inv]
      _ = 1 := h5
lemma Q5_basis_indep (a b c d : ℚ)
    (h : algebraMap ℚ Q5 a + algebraMap ℚ Q5 b * zetaVal +
         algebraMap ℚ Q5 c * zetaVal ^ 2 + algebraMap ℚ Q5 d * zetaVal ^ 3 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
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
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · simp
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hdeg_ge : 4 ≤ p.natDegree := by
      rw [← phi5_natDegree]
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
lemma Q5_intCast_eq_zero {a : ℤ} (h : (a : Q5) = 0) : a = 0 := by
  have hq : algebraMap ℚ Q5 (a : ℚ) + algebraMap ℚ Q5 0 * zetaVal +
      algebraMap ℚ Q5 0 * zetaVal ^ 2 + algebraMap ℚ Q5 0 * zetaVal ^ 3 = 0 := by
    simp only [map_zero, zero_mul, add_zero]
    have ha : algebraMap ℚ Q5 (a : ℚ) = (a : Q5) := by simp
    rw [ha]; exact h
  exact Int.cast_eq_zero.1 (Q5_basis_indep _ _ _ _ hq).1
lemma Q5_one_ne_zero : (1 : Q5) ≠ 0 := fun h => by
  have := Q5_intCast_eq_zero (a := 1) (by simpa using h); omega
noncomputable def zToQ5 : PowerSeries ℤ →+* PowerSeries Q5 :=
  PowerSeries.map (Int.castRingHom Q5)
lemma zToQ5_coeff (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (zToQ5 f) = ((PowerSeries.coeff n f : ℤ) : Q5) := by
  rw [zToQ5, PowerSeries.coeff_map]; rfl
lemma zToQ5_X : zToQ5 PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
lemma zToQ5_C (c : ℤ) : zToQ5 (PowerSeries.C c) = PowerSeries.C (c : Q5) := PowerSeries.map_C _ _
lemma zToQ5_eulerProd : zToQ5 (eulerProd (K := ℤ)) = eulerProd (K := Q5) :=
  map_eulerProd (Int.castRingHom Q5)
lemma zToQ5_dissect5 (r : ℕ) (f : PowerSeries ℤ) :
    dissect5 r (zToQ5 f) = zToQ5 (dissect5 r f) := by
  ext n; simp [dissect5_coeff, zToQ5_coeff]
lemma zToQ5_psPow (k : ℕ) (f : PowerSeries ℤ) :
    psPow k (zToQ5 f) = zToQ5 (psPow k f) := (psPow_map (Int.castRingHom Q5) k f).symm
lemma Q5_psZ_basis_indep (f0 f1 f2 f3 : PowerSeries ℤ)
    (h : zToQ5 f0 + PowerSeries.C zetaVal * zToQ5 f1 +
         PowerSeries.C (zetaVal ^ 2) * zToQ5 f2 + PowerSeries.C (zetaVal ^ 3) * zToQ5 f3 = 0) :
    f0 = 0 ∧ f1 = 0 ∧ f2 = 0 ∧ f3 = 0 := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n f0 = 0 ∧ PowerSeries.coeff n f1 = 0 ∧
      PowerSeries.coeff n f2 = 0 ∧ PowerSeries.coeff n f3 = 0 := fun n => by
    have hn := congrArg (PowerSeries.coeff n) h
    simp only [map_add, map_zero, PowerSeries.coeff_C_mul, zToQ5_coeff] at hn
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
lemma Q5_psZ_c0_c3_indep (f g : PowerSeries ℤ)
    (h : PowerSeries.C (1 + zetaVal) * zToQ5 f + PowerSeries.C (zetaVal ^ 3) * zToQ5 g = 0) :
    f = 0 ∧ g = 0 := by
  have h4 : zToQ5 f + PowerSeries.C zetaVal * zToQ5 f +
      PowerSeries.C (zetaVal ^ 2) * zToQ5 0 + PowerSeries.C (zetaVal ^ 3) * zToQ5 g = 0 := by
    rw [map_zero, mul_zero, add_zero]
    rw [map_add, map_one, add_mul, one_mul] at h; exact h
  obtain ⟨hf, _, _, hg⟩ := Q5_psZ_basis_indep f f 0 g h4
  exact ⟨hf, hg⟩
lemma Q5_psZ_anti_indep (f g : PowerSeries ℤ)
    (h : PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 f +
         PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 g = 0) :
    f = 0 ∧ g = 0 := by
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
lemma psZ_nsmul_cancel {c : ℤ} (hc : c ≠ 0) {f g : PowerSeries ℤ}
    (h : PowerSeries.C c * f = PowerSeries.C c * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [PowerSeries.coeff_C_mul] at hn
  exact mul_left_cancel₀ hc hn
variable {K : Type*} [CommRing K]
private lemma evalZPS_zero_qpochZPos_coeff (z : Kˣ) (n : ℕ) :
    PowerSeries.coeff n (evalZPS z 0 (qpochZPos (1 : K))) =
      PowerSeries.coeff n ((1 - PowerSeries.C (z : K)) * qpochPS (z : K)) := by
  have hfin : ∀ m d : ℤ, d ≤ (n : ℤ) →
      (qpochZPos (1 : K)).coeff m d = (qpochZPosFin (1 : K) (n + 1)).coeff m d := by
    intro m d hle
    by_cases hd : 0 ≤ d
    · rw [qpochZPos]; dsimp only; rw [if_pos hd]
      have hstab : ∀ M, d.toNat + 1 ≤ M →
          (qpochZPosFin (1 : K) M).coeff m d = (qpochZPosFin (1 : K) (d.toNat + 1)).coeff m d := by
        intro M hM; induction M, hM using Nat.le_induction with
        | base => rfl
        | succ M hM ih =>
          have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
            Finset.prod_range_succ _ M
          rw [hstep, mul_sub, mul_one, sub_coeff]
          have h0 : (qpochZPosFin (1 : K) M * monomial 1 (M : ℤ) 1).coeff m d = 0 := by
            rw [mul_comm, monomial_mul_coeff, one_mul]
            by_contra hne
            have hs := qpochZPosFin_support (1 : K) M hne
            have htri : 0 ≤ (m - 1) * (m - 1 - 1) := by
              rcases le_or_gt 1 m with h1 | h1
              · by_cases hm1 : m = 1
                · rw [hm1]; norm_num
                · have : 2 ≤ m := by omega
                  nlinarith
              · nlinarith [hs.1]
            omega
          rw [h0, sub_zero]; exact ih
      exact (hstab (n + 1) (by omega)).symm
    · rw [qpochZPos]; dsimp only; rw [if_neg hd]
      symm; by_contra hne
      have hs := qpochZPosFin_support (1 : K) (n + 1) hne
      have htri : 0 ≤ m * (m - 1) := by
        rcases eq_or_ne m 0 with rfl | h0
        · norm_num
        · have : 1 ≤ m := by omega
          nlinarith
      omega
  have hprod : evalZPS z 0 (qpochZPosFin (1 : K) (n + 1)) =
      (1 - PowerSeries.C (z : K)) * qpochPSFin (z : K) n := by
    have hnn : ∀ N : ℕ, 0 ≤ (qpochZPosFin (1 : K) N).minSlope 0 := fun N =>
      minSlope_nonneg_of_support fun m d hne => by
        have hs := qpochZPosFin_support (1 : K) N hne
        have htri : 0 ≤ m * (m - 1) := by
          rcases eq_or_ne m 0 with rfl | h0
          · norm_num
          · have : 1 ≤ m := by omega
            nlinarith
        omega
    have hfac : ∀ j : ℕ, 0 ≤ (1 - monomial 1 (j : ℤ) (1 : K) : ThetaSeries K).minSlope 0 := fun j =>
      minSlope_nonneg_of_support fun m d hne => by
        rw [sub_coeff] at hne
        change (if m = 0 ∧ d = 0 then (1 : K) else 0) - (if m = 1 ∧ d = (j : ℤ) then 1 else 0) ≠ 0 at hne
        by_cases h1 : m = 0 ∧ d = 0
        · rcases h1 with ⟨rfl, rfl⟩; norm_num
        · by_cases h2 : m = 1 ∧ d = (j : ℤ)
          · rcases h2 with ⟨rfl, rfl⟩; exact Int.natCast_nonneg j
          · rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
    have hind : ∀ N : ℕ, evalZPS z 0 (qpochZPosFin (1 : K) (N + 1)) =
        (1 - PowerSeries.C (z : K)) * qpochPSFin (z : K) N := by
      intro N; induction N with
      | zero =>
        rw [qpochZPosFin, Finset.prod_range_one, qpochPSFin, Finset.range_zero, Finset.prod_empty, mul_one]
        ext r; rw [evalZPS_coeff, evalZCoeff_sub, map_sub]
        have h1 : evalZCoeff z 0 (1 : ThetaSeries K) (r : ℤ) = PowerSeries.coeff r (1 : PowerSeries K) := by
          rw [evalZCoeff_eq_sum z 0 1 (r : ℤ) {0} (fun m hm => by
            change (if m = 0 ∧ (r : ℤ) - 0 * m = 0 then (1 : K) else 0) ≠ 0 at hm
            by_cases h0 : m = 0
            · simp [h0]
            · exact absurd (if_neg (by tauto)) hm)]
          rw [Finset.sum_singleton, zpow_zero, Units.val_one, mul_one, PowerSeries.coeff_one]
          change (if (0 : ℤ) = 0 ∧ (r : ℤ) - 0 * 0 = 0 then (1 : K) else 0) = _
          by_cases hr : r = 0
          · subst hr; simp
          · rw [if_neg (by omega), if_neg hr]
        have h2 : evalZCoeff z 0 (monomial 1 (0 : ℤ) (1 : K)) (r : ℤ) =
            PowerSeries.coeff r (PowerSeries.C (z : K)) := by
          rw [evalZCoeff_eq_sum z 0 _ (r : ℤ) {1} (fun m hm => by
            change (if m = 1 ∧ (r : ℤ) - 0 * m = 0 then (1 : K) else 0) ≠ 0 at hm
            by_cases h1' : m = 1
            · simp [h1']
            · exact absurd (if_neg (by tauto)) hm)]
          rw [Finset.sum_singleton, zpow_one, PowerSeries.coeff_C]
          change (if (1 : ℤ) = 1 ∧ (r : ℤ) - 0 * 1 = 0 then (1 : K) else 0) * (z : K) = _
          by_cases hr : r = 0
          · subst hr; simp
          · rw [if_neg (by omega), if_neg hr, zero_mul]
        rw [Nat.cast_zero, h1, h2]
      | succ M ih =>
        have hstep : qpochZPosFin (1 : K) (M + 1 + 1) =
            qpochZPosFin (1 : K) (M + 1) * (1 - monomial 1 ((M + 1 : ℕ) : ℤ) 1) :=
          Finset.prod_range_succ _ (M + 1)
        rw [hstep, evalZPS_mul z 0 (hnn (M + 1)) (hfac (M + 1)), ih, qpochPSFin_succ, mul_assoc]
        congr 1; congr 1; ext r
        rw [evalZPS_coeff, evalZCoeff_sub, map_sub]
        have h1 : evalZCoeff z 0 (1 : ThetaSeries K) (r : ℤ) = PowerSeries.coeff r (1 : PowerSeries K) := by
          rw [evalZCoeff_eq_sum z 0 1 (r : ℤ) {0} (fun m hm => by
            change (if m = 0 ∧ (r : ℤ) - 0 * m = 0 then (1 : K) else 0) ≠ 0 at hm
            by_cases h0 : m = 0
            · simp [h0]
            · exact absurd (if_neg (by tauto)) hm)]
          rw [Finset.sum_singleton, zpow_zero, Units.val_one, mul_one, PowerSeries.coeff_one]
          change (if (0 : ℤ) = 0 ∧ (r : ℤ) - 0 * 0 = 0 then (1 : K) else 0) = _
          by_cases hr : r = 0
          · subst hr; simp
          · rw [if_neg (by omega), if_neg hr]
        have h2 : evalZCoeff z 0 (monomial 1 ((M + 1 : ℕ) : ℤ) (1 : K)) (r : ℤ) =
            PowerSeries.coeff r (PowerSeries.C (z : K) * PowerSeries.X ^ (M + 1)) := by
          rw [evalZCoeff_eq_sum z 0 _ (r : ℤ) {1} (fun m hm => by
            change (if m = 1 ∧ (r : ℤ) - 0 * m = ((M + 1 : ℕ) : ℤ) then (1 : K) else 0) ≠ 0 at hm
            by_cases h1' : m = 1
            · simp [h1']
            · exact absurd (if_neg (by tauto)) hm)]
          rw [Finset.sum_singleton, zpow_one, PowerSeries.coeff_C_mul_X_pow]
          change (if (1 : ℤ) = 1 ∧ (r : ℤ) - 0 * 1 = ((M + 1 : ℕ) : ℤ) then (1 : K) else 0) * (z : K) = _
          by_cases hr : r = M + 1
          · subst hr; simp
          · rw [if_neg (by omega), if_neg hr, zero_mul]
        rw [h1, h2]
    exact hind n
  have hev : PowerSeries.coeff n (evalZPS z 0 (qpochZPos (1 : K))) =
      PowerSeries.coeff n (evalZPS z 0 (qpochZPosFin (1 : K) (n + 1))) := by
    classical
    rw [evalZPS_coeff, evalZPS_coeff]
    let S1 := ((qpochZPos (1 : K)).finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    let S2 := ((qpochZPosFin (1 : K) (n + 1)).finite_below 0 (n : ℤ)).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum z 0 _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩)),
      evalZCoeff_eq_sum z 0 _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, (n : ℤ)), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩))]
    refine Finset.sum_congr rfl fun m _ => by
      simp only [zero_mul, sub_zero]; rw [hfin m (n : ℤ) le_rfl]
  rw [hev, hprod, ps_coeff_mul, ps_coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : PowerSeries.coeff (n - i) (qpochPSFin (z : K) n) = PowerSeries.coeff (n - i) (qpochPS (z : K)) := by
    by_cases hlt : n - i < n
    · exact qpochPSFin_coeff_eq_qpochPS (z : K) hlt
    · have hni : n - i = n := by omega
      rw [hni]
      have hst := qpochPSFin_coeff_eq_qpochPS (z : K) (n := n) (M := n + 1) (Nat.lt_succ_self n)
      rw [← hst, qpochPSFin_succ, mul_sub, mul_one, map_sub,
        show qpochPSFin (z : K) n * (PowerSeries.C (z : K) * PowerSeries.X ^ (n + 1)) =
          PowerSeries.X ^ (n + 1) * (PowerSeries.C (z : K) * qpochPSFin (z : K) n) by ring,
        PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]
  rw [h1]
lemma evalZPS_zero_qpochZPos (z : Kˣ) :
    evalZPS z 0 (qpochZPos (1 : K)) = (1 - PowerSeries.C (z : K)) * qpochPS (z : K) :=
  PowerSeries.ext fun n => evalZPS_zero_qpochZPos_coeff z n
lemma evalZPS_zero_qpochZNeg (z : Kˣ) :
    evalZPS z 0 (qpochZNeg (1 : K)) = qpochPS ((z⁻¹ : Kˣ) : K) := by
  ext n
  have h1 := evalZPS_substQ_qpochZNeg_coeff 1 (by omega) z (1 : K) 0 (by omega) n
  have hid : substQTheta 1 (by omega) (qpochZNeg (1 : K)) = qpochZNeg (1 : K) := by
    apply eq_iff; intro m d; rw [substQTheta_coeff]; simp
  rw [hid] at h1; rw [h1]
  simp only [mul_one, one_mul, show ((1 : ℕ) : ℤ) - 0 = 1 by rfl, show (1 : ℤ).toNat = 1 by rfl]
  have heq : (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ (j + 1))) =
      qpochPSFin ((z⁻¹ : Kˣ) : K) (n + 1) := rfl
  rw [heq]
  exact qpochPSFin_coeff_eq_qpochPS ((z⁻¹ : Kˣ) : K) (Nat.lt_succ_self n)
lemma evalZPS_zero_JProd (z : Kˣ) :
    evalZPS z 0 (JProd (1 : Kˣ)) =
      (1 - PowerSeries.C (z : K)) * qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) := by
  have h1 : 0 ≤ (qpochZPos (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m d hne => by
      by_contra hlt; exact hne (by rw [qpochZPos]; dsimp only; rw [if_neg hlt])
  have h2 : 0 ≤ (qpochZNeg (1 : K)).minSlope 0 :=
    minSlope_nonneg_of_support fun m d hne => by
      rw [qpochZNeg, flipZ_coeff, shiftZ_coeff] at hne
      have hd0 : 0 ≤ d - 1 * -m := by
        by_contra hlt; rw [qpochZPos] at hne; dsimp only at hne; rw [if_neg hlt] at hne; exact hne rfl
      rw [qpochZPos] at hne; dsimp only at hne; rw [if_pos hd0] at hne
      have hm0 := (qpochZPosFin_support (1 : K) _ hne).1
      linarith
  rw [JProd, Units.val_one, inv_one, Units.val_one, evalZPS_mul z 0 h1 h2,
    evalZPS_zero_qpochZPos z, evalZPS_zero_qpochZNeg z]
lemma evalZPS_substQ_deltaZ_qpochZPos_coeff (k : ℕ) (hk : 0 < k) (z : Kˣ) (s : ℤ) (hs : 0 ≤ s) (n : ℕ)
    (hpos : 1 ≤ s ∨ s = 0) :
    PowerSeries.coeff n (evalZPS z s (substQTheta k hk (deltaZ (qpochZPos (1 : K))))) =
      PowerSeries.coeff n (
        (if s = 0 then
          -(PowerSeries.C (z : K) * ∏ j ∈ Finset.range n, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1)))) -
          (1 - PowerSeries.C (z : K)) * (∏ j ∈ Finset.range n, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1)))) *
            ∑ j ∈ Finset.range n, PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1)) * invOneSubPS (z : K) (k * (j + 1))
        else
          -(∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat))) *
            ∑ j ∈ Finset.range (n + 1), PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat) * invOneSubPS (z : K) (k * j + s.toNat))) := by
  have hsN : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs
  have hfin : ∀ m d : ℤ, d + s * m ≤ (n : ℤ) →
      (substQTheta k hk (deltaZ (qpochZPos (1 : K)))).coeff m d =
      (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (n + 1)))).coeff m d := by
    intro m d hle
    simp only [substQTheta_coeff]
    split_ifs with hd
    · rcases hd with ⟨q, rfl⟩
      have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.2 hk
      rw [Int.mul_ediv_cancel_left _ (ne_of_gt hkZ), deltaZ_coeff, deltaZ_coeff]
      congr 1
      by_cases hq : 0 ≤ q
      · rw [qpochZPos]; dsimp only; rw [if_pos hq]
        by_cases hm : 0 ≤ m
        · have hqn : q ≤ (n : ℤ) := by nlinarith
          have hstab : ∀ M, q.toNat + 1 ≤ M →
              (qpochZPosFin (1 : K) M).coeff m q = (qpochZPosFin (1 : K) (q.toNat + 1)).coeff m q := by
            intro M hM; induction M, hM using Nat.le_induction with
            | base => rfl
            | succ M hM ih =>
              have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
                Finset.prod_range_succ _ M
              rw [hstep, mul_sub, mul_one, sub_coeff]
              have h0 : (qpochZPosFin (1 : K) M * monomial 1 (M : ℤ) 1).coeff m q = 0 := by
                rw [mul_comm, monomial_mul_coeff, one_mul]
                by_contra hne
                have hs' := qpochZPosFin_support (1 : K) M hne
                have htri : 0 ≤ (m - 1) * (m - 1 - 1) := by
                  rcases le_or_gt 1 m with h1 | h1
                  · by_cases hm1 : m = 1
                    · rw [hm1]; norm_num
                    · have : 2 ≤ m := by omega
                      nlinarith
                  · nlinarith [hs'.1]
                omega
              rw [h0, sub_zero]; exact ih
          exact (hstab (n + 1) (by omega)).symm
        · have h0a : (qpochZPosFin (1 : K) (q.toNat + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support (1 : K) _ hne).1
          have h0b : (qpochZPosFin (1 : K) (n + 1)).coeff m q = 0 := by
            by_contra hne; exact hm (qpochZPosFin_support (1 : K) _ hne).1
          rw [h0a, h0b]
      · rw [qpochZPos]; dsimp only; rw [if_neg hq]
        symm; by_contra hne
        have hs' := qpochZPosFin_support (1 : K) (n + 1) hne
        have htri : 0 ≤ m * (m - 1) := by
          rcases eq_or_ne m 0 with rfl | h0
          · norm_num
          · have : 1 ≤ m := by omega
            nlinarith
        omega
    · rfl
  have hev : PowerSeries.coeff n (evalZPS z s (substQTheta k hk (deltaZ (qpochZPos (1 : K))))) =
      PowerSeries.coeff n (evalZPS z s (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (n + 1))))) := by
    classical
    rw [evalZPS_coeff, evalZPS_coeff]
    let S1 := ((substQTheta k hk (deltaZ (qpochZPos (1 : K)))).finite_below s (n : ℤ)).toFinset.image Prod.fst
    let S2 := ((substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (n + 1)))).finite_below s (n : ℤ)).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum z s _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (n : ℤ) - s * m), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hm⟩, rfl⟩)),
      evalZCoeff_eq_sum z s _ (n : ℤ) (S1 ∪ S2) (fun m hm =>
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨(m, (n : ℤ) - s * m), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hm⟩, rfl⟩))]
    refine Finset.sum_congr rfl fun m _ => by rw [hfin m ((n : ℤ) - s * m) (by omega)]
  rw [hev]
  have hnn_P : ∀ N : ℕ, 0 ≤ (substQTheta k hk (qpochZPosFin (1 : K) N)).minSlope s := fun N => by
    classical
    unfold ThetaSeries.minSlope
    split_ifs with hne_set
    · refine (Finset.le_inf'_iff hne_set _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      rw [substQTheta_coeff] at hne
      have hd : (k : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left _ (ne_of_gt (Int.natCast_pos.2 hk))] at hne
      have hs' := qpochZPosFin_support (1 : K) N hne
      have htri : 0 ≤ p.1 * (p.1 - 1) := by
        rcases eq_or_ne p.1 0 with h0 | h0
        · rw [h0]; norm_num
        · have : 1 ≤ p.1 := by omega
          nlinarith
      have hq0 : 0 ≤ q := by omega
      rw [hq]; nlinarith [hs'.1]
    · exact le_rfl
  have hnn_dP : ∀ N : ℕ, 0 ≤ (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) N))).minSlope s := fun N => by
    classical
    unfold ThetaSeries.minSlope
    split_ifs with hne_set
    · refine (Finset.le_inf'_iff hne_set _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      rw [substQTheta_coeff] at hne
      have hd : (k : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, deltaZ_coeff] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left _ (ne_of_gt (Int.natCast_pos.2 hk))] at hne
      have hne' : (qpochZPosFin (1 : K) N).coeff p.1 q ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have hs' := qpochZPosFin_support (1 : K) N hne'
      have htri : 0 ≤ p.1 * (p.1 - 1) := by
        rcases eq_or_ne p.1 0 with h0 | h0
        · rw [h0]; norm_num
        · have : 1 ≤ p.1 := by omega
          nlinarith
      have hq0 : 0 ≤ q := by omega
      rw [hq]; nlinarith [hs'.1]
    · exact le_rfl
  have hnn_fac : ∀ j : ℕ, 0 ≤ (1 - monomial 1 ((k : ℤ) * (j : ℤ)) (1 : K) : ThetaSeries K).minSlope s := fun j => by
    classical
    unfold ThetaSeries.minSlope
    split_ifs with hne_set
    · refine (Finset.le_inf'_iff hne_set _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      rw [sub_coeff] at hne
      change (if p.1 = 0 ∧ p.2 = 0 then (1 : K) else 0) - (if p.1 = 1 ∧ p.2 = (k : ℤ) * (j : ℤ) then 1 else 0) ≠ 0 at hne
      by_cases h1 : p.1 = 0 ∧ p.2 = 0
      · rw [h1.1, h1.2]; norm_num
      · by_cases h2 : p.1 = 1 ∧ p.2 = (k : ℤ) * (j : ℤ)
        · rw [h2.1, h2.2]; nlinarith
        · rw [if_neg h1, if_neg h2, sub_self] at hne; exact absurd rfl hne
    · exact le_rfl
  have hnn_mon : ∀ j : ℕ, 0 ≤ (monomial 1 ((k : ℤ) * (j : ℤ)) (-1 : K) : ThetaSeries K).minSlope s := fun j => by
    classical
    unfold ThetaSeries.minSlope
    split_ifs with hne_set
    · refine (Finset.le_inf'_iff hne_set _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      change (if p.1 = 1 ∧ p.2 = (k : ℤ) * (j : ℤ) then (-1 : K) else 0) ≠ 0 at hne
      have h2 : p.1 = 1 ∧ p.2 = (k : ℤ) * (j : ℤ) := by by_contra h; exact hne (if_neg h)
      rw [h2.1, h2.2]; nlinarith
    · exact le_rfl
  have hev_mon : ∀ (j : ℕ) (c : K),
      evalZPS z s (monomial 1 ((k : ℤ) * (j : ℤ)) c) =
        PowerSeries.C (c * (z : K)) * PowerSeries.X ^ (k * j + s.toNat) := fun j c => by
    ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum z s _ (r : ℤ) {1} (fun m hm => by
      change (if m = 1 ∧ (r : ℤ) - s * m = (k : ℤ) * (j : ℤ) then c else 0) ≠ 0 at hm
      by_cases h1' : m = 1
      · simp [h1']
      · exact absurd (if_neg (by tauto)) hm)]
    rw [Finset.sum_singleton, zpow_one, PowerSeries.coeff_C_mul_X_pow]
    change (if (1 : ℤ) = 1 ∧ (r : ℤ) - s * 1 = (k : ℤ) * (j : ℤ) then c else 0) * (z : K) = _
    by_cases hr : r = k * j + s.toNat
    · subst hr; rw [if_pos ⟨rfl, by push_cast; linarith⟩, if_pos rfl]
    · rw [if_neg (by intro h; apply hr; omega), if_neg hr, zero_mul]
  have hev_1m : ∀ j : ℕ,
      evalZPS z s (1 - monomial 1 ((k : ℤ) * (j : ℤ)) (1 : K)) =
        1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat) := fun j => by
    ext r; rw [evalZPS_coeff, evalZCoeff_sub, map_sub]
    have h1 : evalZCoeff z s (1 : ThetaSeries K) (r : ℤ) = PowerSeries.coeff r (1 : PowerSeries K) := by
      rw [evalZCoeff_eq_sum z s 1 (r : ℤ) {0} (fun m hm => by
        change (if m = 0 ∧ (r : ℤ) - s * m = 0 then (1 : K) else 0) ≠ 0 at hm
        by_cases h0 : m = 0
        · simp [h0]
        · exact absurd (if_neg (by tauto)) hm)]
      rw [Finset.sum_singleton, zpow_zero, Units.val_one, mul_one, PowerSeries.coeff_one]
      change (if (0 : ℤ) = 0 ∧ (r : ℤ) - s * 0 = 0 then (1 : K) else 0) = _
      by_cases hr : r = 0
      · subst hr; simp
      · rw [if_neg (by omega), if_neg hr]
    have h2 := congrArg (PowerSeries.coeff r) (hev_mon j 1)
    rw [evalZPS_coeff, one_mul] at h2
    rw [h1, h2]
  have hev_add : ∀ f g : ThetaSeries K, evalZPS z s (f + g) = evalZPS z s f + evalZPS z s g := fun f g => by
    ext r; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_add]
  have hev_P : ∀ N : ℕ, evalZPS z s (substQTheta k hk (qpochZPosFin (1 : K) N)) =
      ∏ j ∈ Finset.range N, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat)) := fun N => by
    induction N with
    | zero =>
      rw [qpochZPosFin, Finset.prod_range_zero, Finset.prod_range_zero, substQTheta_one]
      ext r; rw [evalZPS_coeff]
      rw [evalZCoeff_eq_sum z s 1 (r : ℤ) {0} (fun m hm => by
        change (if m = 0 ∧ (r : ℤ) - s * m = 0 then (1 : K) else 0) ≠ 0 at hm
        by_cases h0 : m = 0
        · simp [h0]
        · exact absurd (if_neg (by tauto)) hm)]
      rw [Finset.sum_singleton, zpow_zero, Units.val_one, mul_one, PowerSeries.coeff_one]
      change (if (0 : ℤ) = 0 ∧ (r : ℤ) - s * 0 = 0 then (1 : K) else 0) = _
      by_cases hr : r = 0
      · subst hr; simp
      · rw [if_neg (by omega), if_neg hr]
    | succ M ih =>
      have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
        Finset.prod_range_succ _ M
      rw [hstep, substQTheta_mul, substQTheta_sub, substQTheta_one, substQTheta_monomial,
        evalZPS_mul z s (hnn_P M) (hnn_fac M), ih, hev_1m M, Finset.prod_range_succ]
  have hd_step : ∀ M : ℕ,
      evalZPS z s (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (M + 1)))) =
      evalZPS z s (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) M))) *
        (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * M + s.toNat)) -
      (∏ j ∈ Finset.range M, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat))) *
        (PowerSeries.C (z : K) * PowerSeries.X ^ (k * M + s.toNat)) := fun M => by
    have hstep : qpochZPosFin (1 : K) (M + 1) = qpochZPosFin (1 : K) M * (1 - monomial 1 (M : ℤ) 1) :=
      Finset.prod_range_succ _ M
    have hd1 : deltaZ (1 - monomial 1 (M : ℤ) (1 : K)) = monomial 1 (M : ℤ) (-1 : K) := by
      apply eq_iff; intro m d
      rw [deltaZ_coeff, sub_coeff]
      change (m : K) * ((if m = 0 ∧ d = 0 then (1 : K) else 0) - (if m = 1 ∧ d = (M : ℤ) then 1 else 0)) =
        if m = 1 ∧ d = (M : ℤ) then -1 else 0
      by_cases h1 : m = 1 ∧ d = (M : ℤ)
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · rw [if_neg h1, if_neg h1, sub_zero]
        by_cases h0 : m = 0 ∧ d = 0
        · rcases h0 with ⟨rfl, rfl⟩; simp
        · rw [if_neg h0, mul_zero]
    rw [hstep, deltaZ_mul, hd1, substQTheta_add, substQTheta_mul, substQTheta_mul,
      substQTheta_sub, substQTheta_one, substQTheta_monomial, substQTheta_monomial,
      hev_add, evalZPS_mul z s (hnn_dP M) (hnn_fac M), evalZPS_mul z s (hnn_P M) (hnn_mon M),
      hev_1m M, hev_P M, hev_mon M (-1)]
    rw [neg_one_mul, map_neg]; ring
  have hsub0 : substQTheta k hk (0 : ThetaSeries K) = 0 := by
    apply eq_iff; intro m d; simp [substQTheta_coeff]
  split_ifs with hs0
  ·
    subst hs0
    have h0 : evalZPS z 0 (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) 1))) = -PowerSeries.C (z : K) := by
      have h1 := hd_step 0
      have hd0 : deltaZ (qpochZPosFin (1 : K) 0) = 0 := by
        rw [qpochZPosFin, Finset.prod_range_zero]
        apply eq_iff; intro m d; rw [deltaZ_coeff]
        change (m : K) * (if m = 0 ∧ d = 0 then (1 : K) else 0) = 0
        split_ifs with h
        · rw [h.1]; simp
        · simp
      rw [hd0, hsub0] at h1
      have hz0 : evalZPS z 0 (0 : ThetaSeries K) = 0 := by
        ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum z 0 0 (r : ℤ) ∅ (fun _ h => absurd rfl h)]; simp
      rw [hz0, zero_mul, zero_sub, Finset.prod_range_zero, one_mul, mul_zero,
        show (0 : ℤ).toNat = 0 by rfl, add_zero, pow_zero, mul_one] at h1
      exact h1
    have hind : ∀ N : ℕ, evalZPS z 0 (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) (N + 1)))) =
        -(PowerSeries.C (z : K) * ∏ j ∈ Finset.range N, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1)))) -
        (1 - PowerSeries.C (z : K)) * (∏ j ∈ Finset.range N, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1)))) *
          ∑ j ∈ Finset.range N, PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1)) * invOneSubPS (z : K) (k * (j + 1)) := by
      intro N; induction N with
      | zero => simp [h0]
      | succ M ih =>
        rw [hd_step (M + 1), ih]
        have hs0N : (0 : ℤ).toNat = 0 := rfl
        simp only [hs0N, add_zero]
        have hcan := one_sub_mul_invOneSubPS (z : K) (Nat.mul_pos hk (Nat.succ_pos M))
        have hprod_split : (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * j))) =
            (1 - PowerSeries.C (z : K)) * ∏ j ∈ Finset.range M, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1))) := by
          rw [Finset.prod_range_succ']; simp [mul_comm]
        rw [hprod_split, Finset.prod_range_succ, Finset.sum_range_succ]
        set P := ∏ j ∈ Finset.range M, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1)))
        set F := 1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * (M + 1))
        set S := ∑ j ∈ Finset.range M, PowerSeries.C (z : K) * PowerSeries.X ^ (k * (j + 1)) * invOneSubPS (z : K) (k * (j + 1))
        calc (-(PowerSeries.C (z : K) * P) - (1 - PowerSeries.C (z : K)) * P * S) * F -
              (1 - PowerSeries.C (z : K)) * P * (PowerSeries.C (z : K) * PowerSeries.X ^ (k * (M + 1)))
            = -(PowerSeries.C (z : K) * (P * F)) - (1 - PowerSeries.C (z : K)) * (P * F) * S -
              (1 - PowerSeries.C (z : K)) * P * (F * invOneSubPS (z : K) (k * (M + 1))) *
                (PowerSeries.C (z : K) * PowerSeries.X ^ (k * (M + 1))) := by rw [hcan]; ring
          _ = _ := by ring
    rw [hind n]
  ·
    have hs1 : 1 ≤ s := by rcases hpos with h | h; exact h; exact absurd h hs0
    have hind : ∀ N : ℕ, evalZPS z s (substQTheta k hk (deltaZ (qpochZPosFin (1 : K) N))) =
        -(∏ j ∈ Finset.range N, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat))) *
          ∑ j ∈ Finset.range N, PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat) * invOneSubPS (z : K) (k * j + s.toNat) := by
      intro N; induction N with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, mul_zero, qpochZPosFin, Finset.prod_range_zero]
        have hd0 : deltaZ (1 : ThetaSeries K) = 0 := by
          apply eq_iff; intro m d; rw [deltaZ_coeff]
          change (m : K) * (if m = 0 ∧ d = 0 then (1 : K) else 0) = 0
          split_ifs with h
          · rw [h.1]; simp
          · simp
        rw [hd0, hsub0]
        ext r; rw [evalZPS_coeff, evalZCoeff_eq_sum z s 0 (r : ℤ) ∅ (fun _ h => absurd rfl h)]; simp
      | succ M ih =>
        rw [hd_step M, ih, Finset.prod_range_succ, Finset.sum_range_succ]
        have hcan := one_sub_mul_invOneSubPS (z : K) (show 0 < k * M + s.toNat by omega)
        set P := ∏ j ∈ Finset.range M, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat))
        set F := 1 - PowerSeries.C (z : K) * PowerSeries.X ^ (k * M + s.toNat)
        set S := ∑ j ∈ Finset.range M, PowerSeries.C (z : K) * PowerSeries.X ^ (k * j + s.toNat) * invOneSubPS (z : K) (k * j + s.toNat)
        calc (-P * S) * F - P * (PowerSeries.C (z : K) * PowerSeries.X ^ (k * M + s.toNat))
            = -(P * F) * S - P * (F * invOneSubPS (z : K) (k * M + s.toNat)) *
                (PowerSeries.C (z : K) * PowerSeries.X ^ (k * M + s.toNat)) := by rw [hcan]; ring
          _ = _ := by ring
    rw [hind (n + 1)]
lemma evalZPS_substQ_deltaZ_qpochZNeg_coeff (k : ℕ) (hk : 0 < k) (z : Kˣ) (s : ℤ) (hs : s < (k : ℤ)) (n : ℕ) :
    PowerSeries.coeff n (evalZPS z s (substQTheta k hk (deltaZ (qpochZNeg (1 : K))))) =
      PowerSeries.coeff n (
        (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ (k * j + ((k : ℤ) - s).toNat))) *
          ∑ j ∈ Finset.range (n + 1), PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ (k * j + ((k : ℤ) - s).toNat) *
            invOneSubPS ((z⁻¹ : Kˣ) : K) (k * j + ((k : ℤ) - s).toNat)) := by
  have hd_neg : deltaZ (qpochZNeg (1 : K)) = -flipZ (shiftZ 1 (deltaZ (qpochZPos (1 : K)))) := by
    apply eq_iff; intro m d
    rw [deltaZ_coeff, neg_coeff, flipZ_coeff, shiftZ_coeff, deltaZ_coeff, qpochZNeg, flipZ_coeff, shiftZ_coeff]
    push_cast; ring
  have hev : evalZPS z s (substQTheta k hk (deltaZ (qpochZNeg (1 : K)))) =
      -evalZPS z⁻¹ ((k : ℤ) - s) (substQTheta k hk (deltaZ (qpochZPos (1 : K)))) := by
    rw [hd_neg, substQTheta_neg, substQTheta_flipZ, substQTheta_shiftZ, mul_one]
    ext r; rw [map_neg, evalZPS_coeff, evalZPS_coeff]
    classical
    let F := substQTheta k hk (deltaZ (qpochZPos (1 : K)))
    let S1 := ((flipZ (shiftZ (k : ℤ) F)).finite_below s (r : ℤ)).toFinset.image Prod.fst
    let S2 := (F.finite_below ((k : ℤ) - s) (r : ℤ)).toFinset.image Prod.fst
    let S := S2 ∪ S1.image (- ·)
    rw [evalZCoeff_eq_sum z s (-flipZ (shiftZ (k : ℤ) F)) (r : ℤ) (S.image (- ·)) (fun m hm => by
      rw [neg_coeff, neg_ne_zero] at hm
      exact Finset.mem_image.2 ⟨-m, Finset.mem_union_right _ (Finset.mem_image.2 ⟨m,
        Finset.mem_image.2 ⟨(m, (r : ℤ) - s * m), (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hm⟩, rfl⟩, rfl⟩), neg_neg m⟩),
      evalZCoeff_eq_sum z⁻¹ ((k : ℤ) - s) F (r : ℤ) S (fun m hm =>
      Finset.mem_union_left _ (Finset.mem_image.2 ⟨(m, (r : ℤ) - ((k : ℤ) - s) * m),
        (Set.Finite.mem_toFinset _).2 ⟨by dsimp; omega, hm⟩, rfl⟩)),
      Finset.sum_image (by intro a _ b _ h; exact neg_inj.1 h), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [neg_coeff, flipZ_coeff, shiftZ_coeff, neg_neg, inv_zpow, zpow_neg, neg_mul]
    congr 3; ring
  rw [hev, map_neg, evalZPS_substQ_deltaZ_qpochZPos_coeff k hk z⁻¹ ((k : ℤ) - s) (by omega) n (Or.inl (by omega)),
    if_neg (by omega), neg_mul, map_neg, neg_neg]
theorem J_mul_L_eq (z : Kˣ) :
    (1 - PowerSeries.C (z : K)) * evalZPS z 0 (deltaZ (jTheta (K := K))) +
      PowerSeries.C (z : K) * evalZPS z 0 (jTheta (K := K)) =
    (1 - PowerSeries.C (z : K)) * evalZPS z 0 (jTheta (K := K)) *
      (lambertPS ((z⁻¹ : Kˣ) : K) - lambertPS (z : K)) := by
  have hd_J : evalZPS z 0 (deltaZ (JProd (1 : Kˣ))) =
      (1 - PowerSeries.C (z : K)) * qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) *
        (lambertPS ((z⁻¹ : Kˣ) : K) - lambertPS (z : K)) -
      PowerSeries.C (z : K) * qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) := by
    have hnn1 : 0 ≤ (qpochZPos (1 : K)).minSlope 0 :=
      minSlope_nonneg_of_support fun m d hne => by
        by_contra hlt; exact hne (by rw [qpochZPos]; dsimp only; rw [if_neg hlt])
    have hnn2 : 0 ≤ (qpochZNeg (1 : K)).minSlope 0 :=
      minSlope_nonneg_of_support fun m d hne => by
        rw [qpochZNeg, flipZ_coeff, shiftZ_coeff] at hne
        have hd0 : 0 ≤ d - 1 * -m := by
          by_contra hlt; rw [qpochZPos] at hne; dsimp only at hne; rw [if_neg hlt] at hne; exact hne rfl
        rw [qpochZPos] at hne; dsimp only at hne; rw [if_pos hd0] at hne
        linarith [(qpochZPosFin_support (1 : K) _ hne).1]
    have hnn_d1 : 0 ≤ (deltaZ (qpochZPos (1 : K))).minSlope 0 :=
      deltaZ_minSlope_zero fun m d hne => by
        by_contra hlt; exact hne (by rw [qpochZPos]; dsimp only; rw [if_neg hlt])
    have hnn_d2 : 0 ≤ (deltaZ (qpochZNeg (1 : K))).minSlope 0 :=
      deltaZ_minSlope_zero fun m d hne => by
        rw [qpochZNeg, flipZ_coeff, shiftZ_coeff] at hne
        have hd0 : 0 ≤ d - 1 * -m := by
          by_contra hlt; rw [qpochZPos] at hne; dsimp only at hne; rw [if_neg hlt] at hne; exact hne rfl
        rw [qpochZPos] at hne; dsimp only at hne; rw [if_pos hd0] at hne
        linarith [(qpochZPosFin_support (1 : K) _ hne).1]
    have hd_pos : evalZPS z 0 (deltaZ (qpochZPos (1 : K))) =
        -(PowerSeries.C (z : K) * qpochPS (z : K)) -
        (1 - PowerSeries.C (z : K)) * qpochPS (z : K) * lambertPS (z : K) := by
      ext n
      have h := evalZPS_substQ_deltaZ_qpochZPos_coeff 1 (by omega) z 0 le_rfl n (Or.inr rfl)
      have hid : substQTheta 1 (by omega) (deltaZ (qpochZPos (1 : K))) = deltaZ (qpochZPos (1 : K)) := by
        apply eq_iff; intro m d; rw [substQTheta_coeff]; simp
      rw [hid, if_pos rfl] at h; rw [h]
      simp only [one_mul, map_sub, map_neg]
      have hq_eq : ∀ r ≤ n, PowerSeries.coeff r (∏ j ∈ Finset.range n, (1 - PowerSeries.C (z : K) * PowerSeries.X ^ (j + 1))) =
          PowerSeries.coeff r (qpochPS (z : K)) := fun r hr => by
        change PowerSeries.coeff r (qpochPSFin (z : K) n) = _
        have hst := qpochPSFin_coeff_eq_qpochPS (z : K) (n := r) (M := n + 1) (by omega)
        rw [← hst, qpochPSFin_succ, mul_sub, mul_one, map_sub,
          show qpochPSFin (z : K) n * (PowerSeries.C (z : K) * PowerSeries.X ^ (n + 1)) =
            PowerSeries.X ^ (n + 1) * (PowerSeries.C (z : K) * qpochPSFin (z : K) n) by ring,
          PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]
      have hl_eq : ∀ r ≤ n, PowerSeries.coeff r (∑ j ∈ Finset.range n, PowerSeries.C (z : K) * PowerSeries.X ^ (j + 1) * invOneSubPS (z : K) (j + 1)) =
          PowerSeries.coeff r (lambertPS (z : K)) := fun r hr => by
        rw [lambertPS, PowerSeries.coeff_mk, map_sum]
        have hre : ∑ j ∈ Finset.range n, PowerSeries.coeff r (PowerSeries.C (z : K) * PowerSeries.X ^ (j + 1) * invOneSubPS (z : K) (j + 1)) =
            ∑ l ∈ Finset.Icc 1 n, PowerSeries.coeff r (PowerSeries.C (z : K) * PowerSeries.X ^ l * invOneSubPS (z : K) l) := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro a _ b _ h; omega
          · intro l hl; simp only [Finset.mem_Icc] at hl; exact ⟨l - 1, Finset.mem_range.2 (by omega), by omega⟩
          · intro _ _; rfl
        rw [hre]; symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hr) fun l hl hnot => ?_
        have hgt : r < l := by simp only [Finset.mem_Icc] at hl hnot; omega
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
      congr 1
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hq_eq n le_rfl]
      · rw [ps_coeff_mul, ps_coeff_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [ps_coeff_mul, ps_coeff_mul]
        congr 1
        · refine Finset.sum_congr rfl fun a ha => by
            have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
            rw [hq_eq (i - a) (by omega)]
        · exact hl_eq (n - i) (by omega)
    have hd_neg : evalZPS z 0 (deltaZ (qpochZNeg (1 : K))) =
        qpochPS ((z⁻¹ : Kˣ) : K) * lambertPS ((z⁻¹ : Kˣ) : K) := by
      ext n
      have h := evalZPS_substQ_deltaZ_qpochZNeg_coeff 1 (by omega) z 0 (by omega) n
      have hid : substQTheta 1 (by omega) (deltaZ (qpochZNeg (1 : K))) = deltaZ (qpochZNeg (1 : K)) := by
        apply eq_iff; intro m d; rw [substQTheta_coeff]; simp
      rw [hid] at h; rw [h]
      simp only [one_mul, show ((1 : ℕ) : ℤ) - 0 = 1 by rfl, show (1 : ℤ).toNat = 1 by rfl]
      rw [ps_coeff_mul, ps_coeff_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      congr 1
      · exact qpochPSFin_coeff_eq_qpochPS ((z⁻¹ : Kˣ) : K) (by omega)
      · rw [lambertPS, PowerSeries.coeff_mk, map_sum]
        have hre : ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - i) (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ (j + 1) * invOneSubPS ((z⁻¹ : Kˣ) : K) (j + 1)) =
            ∑ l ∈ Finset.Icc 1 (n + 1), PowerSeries.coeff (n - i) (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X ^ l * invOneSubPS ((z⁻¹ : Kˣ) : K) l) := by
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
          · intro a _ b _ h; omega
          · intro l hl; simp only [Finset.mem_Icc] at hl; exact ⟨l - 1, Finset.mem_range.2 (by omega), by omega⟩
          · intro _ _; rfl
        rw [hre]; symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun l hl hnot => ?_
        have hgt : n - i < l := by simp only [Finset.mem_Icc] at hl hnot; omega
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
    rw [JProd, Units.val_one, inv_one, Units.val_one, deltaZ_mul, evalZPS_add,
      evalZPS_mul z 0 hnn_d1 hnn2, evalZPS_mul z 0 hnn1 hnn_d2,
      hd_pos, hd_neg, evalZPS_zero_qpochZPos z, evalZPS_zero_qpochZNeg z]
    ring
  have hjtp := jacobi_triple_product (1 : Kˣ) (K := K)
  rw [scaleZ_one] at hjtp
  have hJ : evalZPS z 0 (jTheta (K := K)) = eulerProd (K := K) * evalZPS z 0 (JProd (1 : Kˣ)) := by
    rw [← hjtp, evalZPS_mul z 0 (embedPS_minSlope_zero _) (JProd_minSlope_zero 1), evalZPS_embedPS]
  have hdJ : evalZPS z 0 (deltaZ (jTheta (K := K))) = eulerProd (K := K) * evalZPS z 0 (deltaZ (JProd (1 : Kˣ))) := by
    rw [← hjtp, deltaZ_mul, deltaZ_embedPS, zero_mul, zero_add,
      evalZPS_mul z 0 (embedPS_minSlope_zero _) (deltaZ_minSlope_zero fun _ _ h => JProd_support_nonneg 1 h),
      evalZPS_embedPS]
  rw [hJ, hdJ, evalZPS_zero_JProd z, hd_J]; ring
noncomputable def L1Z : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 1) * invOneSubPS (1 : ℤ) (5 * j + 1) -
        PowerSeries.X ^ (5 * j + 4) * invOneSubPS (1 : ℤ) (5 * j + 4))
noncomputable def L2Z : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1),
      PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 2) * invOneSubPS (1 : ℤ) (5 * j + 2) -
        PowerSeries.X ^ (5 * j + 3) * invOneSubPS (1 : ℤ) (5 * j + 3))
noncomputable def dJ1Z : PowerSeries ℤ := evalZPS (1 : ℤˣ) 1 (substQ5Hom (deltaZ (jTheta (K := ℤ))))
noncomputable def dJ2Z : PowerSeries ℤ := evalZPS (1 : ℤˣ) 2 (substQ5Hom (deltaZ (jTheta (K := ℤ))))
private lemma evalZPS_substQ5_deltaZ_JProd_eq (s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (JProd (1 : ℤˣ)))) =
      -(evalZPS (1 : ℤˣ) s (substQ5Hom (JProd (1 : ℤˣ))) * (if s = 1 then L1Z else L2Z)) := by
  have hnn1 : 0 ≤ (substQ5Hom (qpochZPos (1 : ℤ))).minSlope s := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    · refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (qpochZPos (1 : ℤ)).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hne
      have hq0 : 0 ≤ q := by by_contra h; rw [qpochZPos] at hne; dsimp only at hne; rw [if_neg h] at hne; exact hne rfl
      rw [qpochZPos] at hne; dsimp only at hne; rw [if_pos hq0] at hne
      have hm0 := (qpochZPosFin_support (1 : ℤ) _ hne).1
      rw [hq]; nlinarith
    · exact le_rfl
  have hnn2 : 0 ≤ (substQ5Hom (qpochZNeg (1 : ℤ))).minSlope s := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    · refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (qpochZNeg (1 : ℤ)).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num), qpochZNeg, flipZ_coeff, shiftZ_coeff] at hne
      have hq0 : 0 ≤ q - 1 * -p.1 := by by_contra h; rw [qpochZPos] at hne; dsimp only at hne; rw [if_neg h] at hne; exact hne rfl
      rw [qpochZPos] at hne; dsimp only at hne; rw [if_pos hq0] at hne
      have hm0 := (qpochZPosFin_support (1 : ℤ) _ hne).1
      rw [hq]; nlinarith
    · exact le_rfl
  have hnn_d1 : 0 ≤ (substQ5Hom (deltaZ (qpochZPos (1 : ℤ)))).minSlope s := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    · refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (deltaZ (qpochZPos (1 : ℤ))).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, deltaZ_coeff] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hne
      have hne' : (qpochZPos (1 : ℤ)).coeff p.1 q ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have hq0 : 0 ≤ q := by by_contra h; rw [qpochZPos] at hne'; dsimp only at hne'; rw [if_neg h] at hne'; exact hne' rfl
      rw [qpochZPos] at hne'; dsimp only at hne'; rw [if_pos hq0] at hne'
      have hm0 := (qpochZPosFin_support (1 : ℤ) _ hne').1
      rw [hq]; nlinarith
    · exact le_rfl
  have hnn_d2 : 0 ≤ (substQ5Hom (deltaZ (qpochZNeg (1 : ℤ)))).minSlope s := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    · refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (deltaZ (qpochZNeg (1 : ℤ))).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, deltaZ_coeff] at hne; rcases hd with ⟨q, hq⟩
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at hne
      have hne' : (qpochZNeg (1 : ℤ)).coeff p.1 q ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      rw [qpochZNeg, flipZ_coeff, shiftZ_coeff] at hne'
      have hq0 : 0 ≤ q - 1 * -p.1 := by by_contra h; rw [qpochZPos] at hne'; dsimp only at hne'; rw [if_neg h] at hne'; exact hne' rfl
      rw [qpochZPos] at hne'; dsimp only at hne'; rw [if_pos hq0] at hne'
      have hm0 := (qpochZPosFin_support (1 : ℤ) _ hne').1
      rw [hq]; nlinarith
    · exact le_rfl
  let Spos : PowerSeries ℤ := PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.X ^ (5 * j + s.toNat) * invOneSubPS (1 : ℤ) (5 * j + s.toNat))
  let Sneg : PowerSeries ℤ := PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.X ^ (5 * j + (5 - s).toNat) * invOneSubPS (1 : ℤ) (5 * j + (5 - s).toNat))
  have hSdiff : Spos - Sneg = if s = 1 then L1Z else L2Z := by
    have hs12 : s = 1 ∨ s = 2 := by omega
    rcases hs12 with rfl | rfl
    · simp only [↓reduceIte]; ext n
      simp only [Spos, Sneg, L1Z, map_sub, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rfl
    · simp only [OfNat.ofNat_ne_one, ↓reduceIte]; ext n
      simp only [Spos, Sneg, L2Z, map_sub, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rfl
  have htrim_P : ∀ (t : ℕ), 1 ≤ t → ∀ r M, r ≤ M →
      PowerSeries.coeff r (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ)) =
      PowerSeries.coeff r (∏ j ∈ Finset.range (r + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ)) := by
    intro t ht r M hM; induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [Finset.prod_range_succ, mul_sub, mul_one, map_sub,
        show (∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ)) * PowerSeries.X ^ (5 * (M + 1) + t) =
          PowerSeries.X ^ (5 * (M + 1) + t) * ∏ j ∈ Finset.range (M + 1), (1 - PowerSeries.X ^ (5 * j + t) : PowerSeries ℤ) by ring,
        PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]; exact ih
  have htrim_S : ∀ (t : ℕ), 1 ≤ t → ∀ r M, r ≤ M →
      PowerSeries.coeff r (∑ j ∈ Finset.range (M + 1), (PowerSeries.X ^ (5 * j + t) * invOneSubPS (1 : ℤ) (5 * j + t))) =
      PowerSeries.coeff r (∑ j ∈ Finset.range (r + 1), (PowerSeries.X ^ (5 * j + t) * invOneSubPS (1 : ℤ) (5 * j + t))) := by
    intro t ht r M hM; simp only [map_sum]; symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
    have hgt : r < j := by simp only [Finset.mem_range] at hj hnot; omega
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hd_pos : evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (qpochZPos (1 : ℤ)))) =
      -(evalZPS (1 : ℤˣ) s (substQ5Hom (qpochZPos (1 : ℤ))) * Spos) := by
    ext n
    have h := evalZPS_substQ_deltaZ_qpochZPos_coeff 5 (by omega) (1 : ℤˣ) s (by omega) n (Or.inl hs1)
    rw [if_neg (by omega)] at h
    change PowerSeries.coeff n (evalZPS (1 : ℤˣ) s (substQTheta 5 (by omega) (deltaZ (qpochZPos (1 : ℤ))))) = _
    rw [h, map_neg, neg_mul, map_neg]; congr 1
    simp only [Units.val_one, map_one, one_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    congr 1
    · rw [htrim_P s.toNat (by omega) i n hi']
      have hp := evalZPS_substQ_qpochZPos_coeff 5 (by omega) (1 : ℤˣ) 1 s hs1 i
      simp only [Units.val_one, mul_one, map_one, one_mul] at hp; exact hp.symm
    · rw [htrim_S s.toNat (by omega) (n - i) n (by omega), PowerSeries.coeff_mk, map_sum]
  have hd_neg : evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (qpochZNeg (1 : ℤ)))) =
      evalZPS (1 : ℤˣ) s (substQ5Hom (qpochZNeg (1 : ℤ))) * Sneg := by
    ext n
    have h := evalZPS_substQ_deltaZ_qpochZNeg_coeff 5 (by omega) (1 : ℤˣ) s (by omega) n
    change PowerSeries.coeff n (evalZPS (1 : ℤˣ) s (substQTheta 5 (by omega) (deltaZ (qpochZNeg (1 : ℤ))))) = _
    rw [h]
    simp only [inv_one, Units.val_one, map_one, one_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h5s : ((5 : ℕ) : ℤ) - s = 5 - s := rfl
    rw [h5s]
    congr 1
    · rw [htrim_P (5 - s).toNat (by omega) i n hi']
      have hp := evalZPS_substQ_qpochZNeg_coeff 5 (by omega) (1 : ℤˣ) 1 s (by omega) i
      simp only [inv_one, Units.val_one, mul_one, map_one, one_mul] at hp; exact hp.symm
    · rw [htrim_S (5 - s).toNat (by omega) (n - i) n (by omega), PowerSeries.coeff_mk, map_sum]
  have hev_add : ∀ f g : ThetaSeries ℤ, evalZPS (1 : ℤˣ) s (f + g) = evalZPS (1 : ℤˣ) s f + evalZPS (1 : ℤˣ) s g := fun f g => by
    ext r; rw [map_add, evalZPS_coeff, evalZPS_coeff, evalZPS_coeff, evalZCoeff_add]
  rw [JProd, Units.val_one, inv_one, Units.val_one, deltaZ_mul, map_add, map_mul, map_mul, map_mul,
    hev_add, evalZPS_mul (1 : ℤˣ) s hnn_d1 hnn2, evalZPS_mul (1 : ℤˣ) s hnn1 hnn_d2,
    evalZPS_mul (1 : ℤˣ) s hnn1 hnn2, hd_pos, hd_neg, ← hSdiff]
  ring
lemma dJ1Z_eq : dJ1Z = -(E5Z * P1Z * L1Z) := by
  have hjtp := congrArg substQ5Hom (congrArg deltaZ (jacobi_triple_product (1 : ℤˣ) (K := ℤ)))
  rw [scaleZ_one, deltaZ_mul, deltaZ_embedPS, zero_mul, zero_add, map_mul] at hjtp
  change substQTheta 5 (by omega) (embedPS eulerProd) * substQ5Hom (deltaZ (JProd 1)) = substQ5Hom (deltaZ jTheta) at hjtp
  rw [substQTheta_embedPS] at hjtp
  have hmin1 : 0 ≤ (embedPS E5Z).minSlope 1 := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    · refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      rw [embedPS_coeff] at hne
      by_cases h : p.1 = 0 ∧ 0 ≤ p.2
      · rw [h.1]; linarith [h.2]
      · exact absurd (if_neg h) hne
    · exact le_rfl
  have hmin2 : 0 ≤ (substQ5Hom (deltaZ (JProd (1 : ℤˣ)))).minSlope 1 := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    · refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (deltaZ (JProd (1 : ℤˣ))).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, deltaZ_coeff] at hne
      have hne' : (substQ5Hom (JProd (1 : ℤˣ))).coeff p.1 p.2 ≠ 0 := by
        change (if (5 : ℤ) ∣ p.2 then (JProd (1 : ℤˣ)).coeff p.1 (p.2 / 5) else 0) ≠ 0
        rw [if_pos hd]; intro h0; exact hne (by rw [h0, mul_zero])
      exact le_trans (substQ5_JProd_minSlope_nonneg (1 : ℤˣ) 1 (by omega) (by omega))
        (ThetaSeries.minSlope_le (substQ5Hom (JProd (1 : ℤˣ))) 1 hne')
    · exact le_rfl
  have hev := congrArg (evalZPS (1 : ℤˣ) 1) hjtp
  rw [show psPow 5 (eulerProd (K := ℤ)) = E5Z from rfl, evalZPS_mul (1 : ℤˣ) 1 hmin1 hmin2] at hev
  have hemb : evalZPS (1 : ℤˣ) 1 (embedPS E5Z) = E5Z := by
    ext n; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) 1 _ (n : ℤ) {0} (fun m hm => by
      rw [embedPS_coeff] at hm; by_cases h0 : m = 0; simp [h0]; exact absurd (if_neg (by tauto)) hm)]
    rw [Finset.sum_singleton, mul_zero, sub_zero, zpow_zero, Units.val_one, mul_one,
      embedPS_coeff, if_pos ⟨rfl, Int.natCast_nonneg n⟩, Int.toNat_natCast]
  rw [hemb, evalZPS_substQ5_deltaZ_JProd_eq 1 (by omega) (by omega), if_pos rfl] at hev
  change E5Z * -(P1Z * L1Z) = dJ1Z at hev
  linear_combination -hev
lemma dJ2Z_eq : dJ2Z = -(E5Z * P2Z * L2Z) := by
  have hjtp := congrArg substQ5Hom (congrArg deltaZ (jacobi_triple_product (1 : ℤˣ) (K := ℤ)))
  rw [scaleZ_one, deltaZ_mul, deltaZ_embedPS, zero_mul, zero_add, map_mul] at hjtp
  change substQTheta 5 (by omega) (embedPS eulerProd) * substQ5Hom (deltaZ (JProd 1)) = substQ5Hom (deltaZ jTheta) at hjtp
  rw [substQTheta_embedPS] at hjtp
  have hmin1 : 0 ≤ (embedPS E5Z).minSlope 2 := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    · refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      rw [embedPS_coeff] at hne
      by_cases h : p.1 = 0 ∧ 0 ≤ p.2
      · rw [h.1]; linarith [h.2]
      · exact absurd (if_neg h) hne
    · exact le_rfl
  have hmin2 : 0 ≤ (substQ5Hom (deltaZ (JProd (1 : ℤˣ)))).minSlope 2 := by
    classical unfold ThetaSeries.minSlope; split_ifs with hs_ne
    · refine (Finset.le_inf'_iff hs_ne _).2 fun p hp => ?_
      have hne := ((Set.Finite.mem_toFinset _).1 hp).2
      change (if (5 : ℤ) ∣ p.2 then (deltaZ (JProd (1 : ℤˣ))).coeff p.1 (p.2 / 5) else 0) ≠ 0 at hne
      have hd : (5 : ℤ) ∣ p.2 := by by_contra h; exact hne (if_neg h)
      rw [if_pos hd, deltaZ_coeff] at hne
      have hne' : (substQ5Hom (JProd (1 : ℤˣ))).coeff p.1 p.2 ≠ 0 := by
        change (if (5 : ℤ) ∣ p.2 then (JProd (1 : ℤˣ)).coeff p.1 (p.2 / 5) else 0) ≠ 0
        rw [if_pos hd]; intro h0; exact hne (by rw [h0, mul_zero])
      exact le_trans (substQ5_JProd_minSlope_nonneg (1 : ℤˣ) 2 (by omega) (by omega))
        (ThetaSeries.minSlope_le (substQ5Hom (JProd (1 : ℤˣ))) 2 hne')
    · exact le_rfl
  have hev := congrArg (evalZPS (1 : ℤˣ) 2) hjtp
  rw [show psPow 5 (eulerProd (K := ℤ)) = E5Z from rfl, evalZPS_mul (1 : ℤˣ) 2 hmin1 hmin2] at hev
  have hemb : evalZPS (1 : ℤˣ) 2 (embedPS E5Z) = E5Z := by
    ext n; rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) 2 _ (n : ℤ) {0} (fun m hm => by
      rw [embedPS_coeff] at hm; by_cases h0 : m = 0; simp [h0]; exact absurd (if_neg (by tauto)) hm)]
    rw [Finset.sum_singleton, mul_zero, sub_zero, zpow_zero, Units.val_one, mul_one,
      embedPS_coeff, if_pos ⟨rfl, Int.natCast_nonneg n⟩, Int.toNat_natCast]
  rw [hemb, evalZPS_substQ5_deltaZ_JProd_eq 2 (by omega) (by omega), if_neg (by omega)] at hev
  change E5Z * -(P2Z * L2Z) = dJ2Z at hev
  linear_combination -hev
lemma lambertPS_coeff_divSum (a : Q5) (m : ℕ) :
    PowerSeries.coeff m (lambertPS a) =
      ∑ k ∈ (Finset.Icc 1 m).filter (fun k => k ∣ m), a ^ k := by
  rw [lambertPS, PowerSeries.coeff_mk]
  have hterm : ∀ l ∈ Finset.Icc 1 m,
      PowerSeries.coeff m (PowerSeries.C a * PowerSeries.X ^ l * invOneSubPS a l) =
        if l ∣ m then a ^ (m / l) else 0 := fun l hl => by
    have hl0 : 0 < l := (Finset.mem_Icc.1 hl).1
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hlm : l ≤ m := (Finset.mem_Icc.1 hl).2
    rw [if_pos hlm, invOneSubPS_coeff a hl0]
    by_cases h1 : l ∣ m - l
    · have h2 : l ∣ m := by rcases h1 with ⟨q, hq⟩; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
      rw [if_pos h1, if_pos h2, ← pow_succ']
      congr 1; rcases h1 with ⟨q, hq⟩
      have hq' : m = l * (q + 1) := by rw [mul_add, mul_one]; omega
      rw [hq, Nat.mul_div_cancel_left _ hl0, hq', Nat.mul_div_cancel_left _ hl0]
    · have h2 : ¬(l ∣ m) := by
        intro hm; apply h1; rcases hm with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0; have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq; omega
        refine ⟨q - 1, ?_⟩
        have hmq : l * (q - 1) + l = l * q := by rw [← mul_add_one, Nat.sub_add_cancel hq1]
        omega
      rw [if_neg h1, if_neg h2, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_bij (fun l _ => m / l) ?_ ?_ ?_ ?_
  · intro l hl; simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
    rcases hl.2 with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra h0; have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq; omega
    rw [hq, Nat.mul_div_cancel_left _ hl.1.1]
    exact ⟨⟨hq1, by nlinarith⟩, ⟨l, by linarith⟩⟩
  · intro l1 h1 l2 h2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2
    rcases h1.2 with ⟨q1, hq1⟩; rcases h2.2 with ⟨q2, hq2⟩
    have hdiv1 : m / l1 = q1 := by rw [hq1, Nat.mul_div_cancel_left _ h1.1.1]
    have hdiv2 : m / l2 = q2 := by rw [hq2, Nat.mul_div_cancel_left _ h2.1.1]
    rw [hdiv1, hdiv2] at heq
    have hqpos : 0 < q1 := by
      by_contra h0; have hq0 : q1 = 0 := by omega
      rw [hq0, mul_zero] at hq1; omega
    subst heq; exact Nat.eq_of_mul_eq_mul_right hqpos (hq1.symm.trans hq2)
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk.2 with ⟨l, hl⟩
    have hl1 : 1 ≤ l := by
      by_contra h0; have hl0 : l = 0 := by omega
      rw [hl0, mul_zero] at hl; omega
    refine ⟨l, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hl1, by nlinarith⟩, ⟨k, by linarith⟩⟩, ?_⟩
    rw [hl, mul_comm, Nat.mul_div_cancel_left _ hl1]
  · intro _ _; rfl
theorem dissect5_zero_lambert_sub :
    dissect5 0 (lambertPS ((zeta⁻¹ : Q5ˣ) : Q5) - lambertPS (zeta : Q5)) =
      -(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 L1Z +
        PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 L2Z) := by
  have hlam := lambertPS_coeff_divSum
  have h1s : ∀ (r n : ℕ), 1 ≤ r → r ≤ 4 →
      PowerSeries.coeff n (PowerSeries.mk fun m =>
        ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff m ((PowerSeries.X : PowerSeries ℤ) ^ (5 * j + r) * invOneSubPS (1 : ℤ) (5 * j + r))) =
      ((Finset.Icc 1 n).filter (fun k => k ∣ n ∧ k % 5 = r)).card := by
    intro r n hr1 hr4
    rw [PowerSeries.coeff_mk]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        PowerSeries.coeff n (PowerSeries.X ^ (5 * j + r) * invOneSubPS (1 : ℤ) (5 * j + r)) =
          if 5 * j + r ∣ n ∧ 5 * j + r ≤ n then (1 : ℤ) else 0 := fun j _ => by
      rw [PowerSeries.coeff_X_pow_mul']
      by_cases hle : 5 * j + r ≤ n
      · rw [if_pos hle, invOneSubPS_coeff (1 : ℤ) (by omega)]
        by_cases h1 : 5 * j + r ∣ n - (5 * j + r) <;> by_cases h2 : 5 * j + r ∣ n ∧ 5 * j + r ≤ n
        · simp [h1, h2]
        · exfalso; apply h2; rcases h1 with ⟨q, hq⟩; exact ⟨⟨q + 1, by rw [mul_add, mul_one]; omega⟩, hle⟩
        · exfalso; apply h1; rcases h2.1 with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by
            by_contra h0; have hq0 : q = 0 := by omega
            rw [hq0, mul_zero] at hq; omega
          refine ⟨q - 1, ?_⟩
          have hmq : (5 * j + r) * (q - 1) + (5 * j + r) = (5 * j + r) * q := by
            rw [← mul_add_one, Nat.sub_add_cancel hq1]
          omega
        · simp [h1, h2]
      · rw [if_neg hle, if_neg (by tauto)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun j _ => 5 * j + r) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨by omega, hj.2.2⟩, hj.2.1, by omega⟩
    · intro a _ b _ h; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨k / 5, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, by omega⟩, by omega⟩
      rw [show 5 * (k / 5) + r = k by omega]; exact hk.2.1
  ext n
  rw [dissect5_coeff, add_zero, map_sub, hlam _ (5 * n), hlam _ (5 * n), ← Finset.sum_sub_distrib,
    map_neg, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, zToQ5_coeff, zToQ5_coeff]
  have h5_cancel : ∀ k : ℕ, 5 ∣ k → ((zeta⁻¹ : Q5ˣ) : Q5) ^ k - (zeta : Q5) ^ k = 0 := fun k ⟨q, hq⟩ => by
    rw [hq, zeta_val, zeta_inv_val, ← pow_mul, show 4 * (5 * q) = 5 * (4 * q) by ring,
      pow_mul, zetaVal_pow5, one_pow, show zetaVal ^ (5 * q) = (zetaVal ^ 5) ^ q from pow_mul _ _ _,
      zetaVal_pow5, one_pow, sub_self]
  have hpow_mod5 : ∀ k : ℕ, (zeta : Q5) ^ k = zetaVal ^ (k % 5) := fun k => by
    conv_lhs => rw [zeta_val, ← Nat.div_add_mod k 5]
    rw [pow_add, pow_mul, zetaVal_pow5, one_pow, one_mul]
  have hinv_mod5 : ∀ k : ℕ, ((zeta⁻¹ : Q5ˣ) : Q5) ^ k = zetaVal ^ ((4 * (k % 5)) % 5) := fun k => by
    rw [zeta_inv_val, ← pow_mul]
    have h1 := hpow_mod5 (4 * k); rw [zeta_val] at h1; rw [h1]
    congr 1; omega
  let D := (Finset.Icc 1 (5 * n)).filter (fun k => k ∣ 5 * n)
  let D' := (Finset.Icc 1 n).filter (fun k => k ∣ n ∧ k % 5 ≠ 0)
  have hsub : ∑ k ∈ D, (((zeta⁻¹ : Q5ˣ) : Q5) ^ k - (zeta : Q5) ^ k) =
      ∑ k ∈ D', (((zeta⁻¹ : Q5ˣ) : Q5) ^ k - (zeta : Q5) ^ k) := by
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk hnot => ?_)
    · simp only [D, D', Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨hk.1.1, by omega⟩, dvd_mul_of_dvd_right hk.2.1 5⟩
    · simp only [D, D', Finset.mem_filter, Finset.mem_Icc] at hk hnot
      by_cases h5k : k % 5 = 0
      · exact h5_cancel k (Nat.dvd_of_mod_eq_zero h5k)
      · exfalso; apply hnot
        have hcop : Nat.Coprime k 5 := by
          rw [Nat.coprime_comm]
          exact Nat.Prime.coprime_iff_not_dvd (by decide) |>.2 fun h => h5k (Nat.mod_eq_zero_of_dvd h)
        have hd : k ∣ n := hcop.dvd_of_dvd_mul_left hk.2
        have hle : k ≤ n := by
          by_cases hn0 : n = 0
          · subst hn0; omega
          · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
        exact ⟨⟨hk.1.1, hle⟩, hd, h5k⟩
  rw [hsub]
  have hpart : ∑ k ∈ D', (((zeta⁻¹ : Q5ˣ) : Q5) ^ k - (zeta : Q5) ^ k) =
      (∑ k ∈ D'.filter (fun k => k % 5 = 1), (zetaVal ^ 4 - zetaVal)) +
      (∑ k ∈ D'.filter (fun k => k % 5 = 4), (zetaVal - zetaVal ^ 4)) +
      (∑ k ∈ D'.filter (fun k => k % 5 = 2), (zetaVal ^ 3 - zetaVal ^ 2)) +
      (∑ k ∈ D'.filter (fun k => k % 5 = 3), (zetaVal ^ 2 - zetaVal ^ 3)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := D') (t := ({1, 2, 3, 4} : Finset ℕ))
      (g := fun k => k % 5) (fun k hk => by
        have hne := (Finset.mem_filter.1 hk).2.2
        have hlt := Nat.mod_lt k (by omega : 0 < 5)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (f := fun k => ((zeta⁻¹ : Q5ˣ) : Q5) ^ k - (zeta : Q5) ^ k)
    rw [← hfib]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      not_false_eq_true, or_self, Nat.reduceEqDiff]
    have hcongr : ∀ r : ℕ, r ∈ ({1, 2, 3, 4} : Finset ℕ) →
        ∑ k ∈ D'.filter (fun k => k % 5 = r), (((zeta⁻¹ : Q5ˣ) : Q5) ^ k - (zeta : Q5) ^ k) =
        ∑ k ∈ D'.filter (fun k => k % 5 = r), (zetaVal ^ ((4 * r) % 5) - zetaVal ^ r) := fun r _ =>
      Finset.sum_congr rfl fun k hk => by
        rw [hinv_mod5, hpow_mod5, (Finset.mem_filter.1 hk).2]
    rw [hcongr 1 (by simp), hcongr 2 (by simp), hcongr 3 (by simp), hcongr 4 (by simp)]
    norm_num; ring
  rw [hpart]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      (D'.filter (fun k => k % 5 = r)).card = ((Finset.Icc 1 n).filter (fun k => k ∣ n ∧ k % 5 = r)).card := fun r hr1 hr4 => by
    congr 1; ext k; simp only [D', Finset.mem_filter]; constructor
    · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩
  rw [hcard 1 (by omega) (by omega), hcard 2 (by omega) (by omega),
    hcard 3 (by omega) (by omega), hcard 4 (by omega) (by omega)]
  have hL1 : PowerSeries.coeff n L1Z =
      (((Finset.Icc 1 n).filter (fun k => k ∣ n ∧ k % 5 = 1)).card : ℤ) -
      (((Finset.Icc 1 n).filter (fun k => k ∣ n ∧ k % 5 = 4)).card : ℤ) := by
    rw [L1Z, PowerSeries.coeff_mk]
    have hsub1 : (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 1) * invOneSubPS (1 : ℤ) (5 * j + 1) -
          PowerSeries.X ^ (5 * j + 4) * invOneSubPS (1 : ℤ) (5 * j + 4))) =
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 1) * invOneSubPS (1 : ℤ) (5 * j + 1))) -
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 4) * invOneSubPS (1 : ℤ) (5 * j + 4))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => map_sub _ _ _
    rw [hsub1]
    have ha := h1s 1 n (by omega) (by omega); have hb := h1s 4 n (by omega) (by omega)
    rw [PowerSeries.coeff_mk] at ha hb; rw [ha, hb]
  have hL2 : PowerSeries.coeff n L2Z =
      (((Finset.Icc 1 n).filter (fun k => k ∣ n ∧ k % 5 = 2)).card : ℤ) -
      (((Finset.Icc 1 n).filter (fun k => k ∣ n ∧ k % 5 = 3)).card : ℤ) := by
    rw [L2Z, PowerSeries.coeff_mk]
    have hsub2 : (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 2) * invOneSubPS (1 : ℤ) (5 * j + 2) -
          PowerSeries.X ^ (5 * j + 3) * invOneSubPS (1 : ℤ) (5 * j + 3))) =
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 2) * invOneSubPS (1 : ℤ) (5 * j + 2))) -
        (∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 3) * invOneSubPS (1 : ℤ) (5 * j + 3))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => map_sub _ _ _
    rw [hsub2]
    have ha := h1s 2 n (by omega) (by omega); have hb := h1s 3 n (by omega) (by omega)
    rw [PowerSeries.coeff_mk] at ha hb; rw [ha, hb]
  rw [hL1, hL2]; push_cast; ring
private lemma two_mul_tri_div_mc (m : ℤ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  rcases Int.even_or_odd m with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rw [show (u + u) * (u + u - 1) = 2 * (u * (2 * u - 1)) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
  · rw [show (2 * u + 1) * (2 * u + 1 - 1) = 2 * ((2 * u + 1) * u) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
private lemma tri_emod5 (m : ℤ) :
    (m * (m - 1) / 2) % 5 =
      if m % 5 = 0 ∨ m % 5 = 1 then 0
      else if m % 5 = 2 ∨ m % 5 = 4 then 1
      else 3 := by
  have h2 := two_mul_tri_div_mc m
  have hm : m = 5 * (m / 5) + m % 5 := (Int.mul_ediv_add_emod m 5).symm
  have hlt : 0 ≤ m % 5 ∧ m % 5 < 5 := ⟨Int.emod_nonneg m (by norm_num), Int.emod_lt_of_pos m (by norm_num)⟩
  have hpoly : m * (m - 1) = (m % 5) * (m % 5 - 1) + 5 * ((m / 5) * (5 * (m / 5) + 2 * (m % 5) - 1)) := by
    conv_lhs => rw [hm]
    ring
  have hcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have : (m * (m - 1)) % 5 = 0 := by rw [hpoly, h]; norm_num
    simp only [h, true_or, ↓reduceIte]; omega
  · have : (m * (m - 1)) % 5 = 0 := by rw [hpoly, h]; norm_num
    simp only [h, or_true, ↓reduceIte]; omega
  · have : (m * (m - 1)) % 5 = 2 := by rw [hpoly, h]; norm_num
    simp only [h]; norm_num; omega
  · have : (m * (m - 1)) % 5 = 1 := by rw [hpoly, h]; norm_num
    simp only [h]; norm_num; omega
  · have : (m * (m - 1)) % 5 = 2 := by rw [hpoly, h]; norm_num
    simp only [h]; norm_num; omega
private lemma evalZPS_jTheta_coeff_Q5 (z : Q5ˣ) (N : ℕ) :
    PowerSeries.coeff N (evalZPS z 0 (jTheta (K := Q5))) =
      ∑ m ∈ Finset.Icc (-((N : ℤ) + 2)) ((N : ℤ) + 2),
        if m * (m - 1) / 2 = (N : ℤ) then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0 := by
  rw [evalZPS_coeff, evalZCoeff_eq_sum z 0 (jTheta (K := Q5)) (N : ℤ) (Finset.Icc (-((N : ℤ) + 2)) ((N : ℤ) + 2))]
  · refine Finset.sum_congr rfl fun m _ => by
      simp only [zero_mul, sub_zero, jTheta, eq_comm]
      split_ifs <;> simp
  · intro m hm
    simp only [zero_mul, sub_zero, jTheta] at hm
    have htri : (N : ℤ) = m * (m - 1) / 2 := by by_contra h; exact hm (if_neg h)
    have h2m := two_mul_tri_div_mc m
    have hsq : m ^ 2 = |m| * |m| := by rw [sq, abs_mul_abs_self]
    have hle : |m| ≤ (N : ℤ) + 2 := by by_contra hgt; push Not at hgt; nlinarith [neg_abs_le m, le_abs_self m]
    exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le m], by linarith [le_abs_self m]⟩
private lemma jTheta_dissect5_r0 (z : Q5ˣ) (hz5 : z ^ 5 = 1) :
    dissect5 0 (evalZPS z 0 (jTheta (K := Q5))) = PowerSeries.C (1 - (z : Q5)) * zToQ5 (E5Z * P2Z) := by
  have hzpow : ∀ m : ℤ, (z ^ m : Q5ˣ) = z ^ (m % 5) := fun m => by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 5]
    rw [zpow_add, zpow_mul, show (z ^ (5 : ℤ)) = 1 from by exact_mod_cast hz5, one_zpow, one_mul]
  ext n; rw [dissect5_coeff, add_zero, evalZPS_jTheta_coeff_Q5 z (5 * n), PowerSeries.coeff_C_mul, zToQ5_coeff,
    E5Z_mul_P2Z_eq, evalZPS_substQ5_jTheta_coeff 1 2 (by omega) (by omega) n]
  have hcast0 : ((5 * n : ℕ) : ℤ) = 5 * (n : ℤ) := by push_cast; rfl
  rw [hcast0]
  let J := Finset.Icc (-(5 * (n : ℤ) + 2)) (5 * (n : ℤ) + 2)
  have hpart : (∑ m ∈ J, if m * (m - 1) / 2 = 5 * (n : ℤ) then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0) =
      (∑ m ∈ J.filter (fun m => m % 5 = 0), if m * (m - 1) / 2 = 5 * (n : ℤ) then (if Even m then (1 : Q5) else -1) else 0) -
      (z : Q5) * (∑ m ∈ J.filter (fun m => m % 5 = 1), if m * (m - 1) / 2 = 5 * (n : ℤ) then (if Even m then (-1 : Q5) else 1) else 0) := by
    have h1 : (∑ m ∈ J, if m * (m - 1) / 2 = 5 * (n : ℤ) then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0) =
        (∑ m ∈ J.filter (fun m => m % 5 = 0), if m * (m - 1) / 2 = 5 * (n : ℤ) then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0) +
        (∑ m ∈ J.filter (fun m => m % 5 = 1), if m * (m - 1) / 2 = 5 * (n : ℤ) then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
      symm; refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro m hm hnot; rw [if_neg]; intro heq
      have ht := tri_emod5 m; rw [heq, Int.mul_emod_right] at ht
      have hor : m % 5 = 0 ∨ m % 5 = 1 := by split_ifs at ht with h1 h2 <;> omega
      rcases hor with h | h
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hm, h⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hm, h⟩))
    rw [h1, sub_eq_add_neg]; congr 1
    · refine Finset.sum_congr rfl fun m hm => by
        rw [hzpow m, (Finset.mem_filter.1 hm).2, zpow_zero, Units.val_one, mul_one]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => by
        rw [hzpow m, (Finset.mem_filter.1 hm).2, zpow_one]
        split_ifs <;> ring
  rw [hpart, sub_mul, one_mul, Int.cast_sum]; congr 1
  · refine (Finset.sum_bij_ne_zero (fun k _ _ => 5 * k) ?_ ?_ ?_ ?_).symm
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, Int.cast_zero])
      have h2k := two_mul_tri_div_mc k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro m hm hne
      have hm0 : m % 5 = 0 := (Finset.mem_filter.1 hm).2
      have hmeq : m * (m - 1) / 2 = 5 * (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      set k := m / 5; have hmk : m = 5 * k := by omega
      have h2k := two_mul_tri_div_mc k
      have hkeq : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by
        have : (5 * k) * (5 * k - 1) = 5 * (5 * (k * (k - 1)) + 4 * k) := by ring
        rw [hmk] at hmeq h2m; linarith
      have hle : |k| ≤ (n : ℤ) + 2 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hmk.symm⟩
      rw [if_pos hkeq]; simp only [one_zpow, Units.val_one, mul_one]
      split_ifs
      · simpa using Q5_one_ne_zero
      · intro h; exact Q5_one_ne_zero (neg_eq_zero.1 (by simpa using h))
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, Int.cast_zero])
      have h2k := two_mul_tri_div_mc k
      have h2m := two_mul_tri_div_mc (5 * k)
      have hmeq : (5 * k) * (5 * k - 1) / 2 = 5 * (n : ℤ) := by
        have : (5 * k) * (5 * k - 1) = 5 * (5 * (k * (k - 1)) + 4 * k) := by ring
        linarith
      rw [if_pos hk, if_pos hmeq]
      have hev : Even (5 * k) ↔ Even k := by
        constructor <;> rintro ⟨u, hu⟩
        · exact ⟨u - 2 * k, by omega⟩
        · exact ⟨5 * u, by omega⟩
      simp only [one_zpow, Units.val_one, mul_one]
      by_cases hke : Even k
      · rw [if_pos hke, if_pos (hev.2 hke)]; norm_num
      · rw [if_neg hke, if_neg (mt hev.1 hke)]; norm_num
  · congr 1
    refine (Finset.sum_bij_ne_zero (fun k _ _ => -5 * k + 1) ?_ ?_ ?_ ?_).symm
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, Int.cast_zero])
      have h2k := two_mul_tri_div_mc k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro m hm hne
      have hm1 : m % 5 = 1 := (Finset.mem_filter.1 hm).2
      have hmeq : m * (m - 1) / 2 = 5 * (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      set k := -(m - 1) / 5; have hmk : m = -5 * k + 1 := by omega
      have h2k := two_mul_tri_div_mc k
      have hkeq : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by
        have : (-5 * k + 1) * (-5 * k + 1 - 1) = 5 * (5 * (k * (k - 1)) + 4 * k) := by ring
        rw [hmk] at hmeq h2m; linarith
      have hle : |k| ≤ (n : ℤ) + 2 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hmk.symm⟩
      rw [if_pos hkeq]; simp only [one_zpow, Units.val_one, mul_one]
      split_ifs
      · simpa using Q5_one_ne_zero
      · intro h; exact Q5_one_ne_zero (neg_eq_zero.1 (by simpa using h))
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, Int.cast_zero])
      have h2k := two_mul_tri_div_mc k
      have h2m := two_mul_tri_div_mc (-5 * k + 1)
      have hmeq : (-5 * k + 1) * (-5 * k + 1 - 1) / 2 = 5 * (n : ℤ) := by
        have : (-5 * k + 1) * (-5 * k + 1 - 1) = 5 * (5 * (k * (k - 1)) + 4 * k) := by ring
        linarith
      rw [if_pos hk, if_pos hmeq]
      have hev : Even (-5 * k + 1) ↔ ¬Even k := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot; rcases Int.even_or_odd k with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨-5 * v - 2, by ring⟩
      simp only [one_zpow, Units.val_one, mul_one]
      by_cases hke : Even k
      · rw [if_pos hke, if_neg (mt hev.1 (not_not.2 hke))]; norm_num
      · rw [if_neg hke, if_pos (hev.2 hke)]; norm_num
private lemma jTheta_dissect5_r1 (z : Q5ˣ) (hz5 : z ^ 5 = 1) :
    dissect5 1 (evalZPS z 0 (jTheta (K := Q5))) = PowerSeries.C ((z : Q5) ^ 2 - (z : Q5) ^ 4) * zToQ5 (E5Z * P1Z) := by
  have hzpow : ∀ m : ℤ, (z ^ m : Q5ˣ) = z ^ (m % 5) := fun m => by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 5]
    rw [zpow_add, zpow_mul, show (z ^ (5 : ℤ)) = 1 from by exact_mod_cast hz5, one_zpow, one_mul]
  ext n; rw [dissect5_coeff, evalZPS_jTheta_coeff_Q5 z (5 * n + 1), PowerSeries.coeff_C_mul, zToQ5_coeff,
    E5Z_mul_P1Z_eq, evalZPS_substQ5_jTheta_coeff 1 1 (by omega) (by omega) n]
  have hcast1 : ((5 * n + 1 : ℕ) : ℤ) = 5 * (n : ℤ) + 1 := by push_cast; rfl
  rw [hcast1]
  let J := Finset.Icc (-(5 * (n : ℤ) + 1 + 2)) (5 * (n : ℤ) + 1 + 2)
  have hpart : (∑ m ∈ J, if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0) =
      (z : Q5) ^ 2 * (∑ m ∈ J.filter (fun m => m % 5 = 2), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (if Even m then (1 : Q5) else -1) else 0) -
      (z : Q5) ^ 4 * (∑ m ∈ J.filter (fun m => m % 5 = 4), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (if Even m then (-1 : Q5) else 1) else 0) := by
    have h1 : (∑ m ∈ J, if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0) =
        (∑ m ∈ J.filter (fun m => m % 5 = 2), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0) +
        (∑ m ∈ J.filter (fun m => m % 5 = 4), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
      symm; refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro m hm hnot; rw [if_neg]; intro heq
      have ht := tri_emod5 m; rw [heq, Int.mul_add_emod_self_left] at ht
      have hor : m % 5 = 2 ∨ m % 5 = 4 := by split_ifs at ht with h1 h2 <;> omega
      rcases hor with h | h
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hm, h⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hm, h⟩))
    rw [h1, sub_eq_add_neg]; congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => by
        rw [hzpow m, (Finset.mem_filter.1 hm).2]; split_ifs <;> simp [mul_comm]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => by
        rw [hzpow m, (Finset.mem_filter.1 hm).2]; split_ifs <;> simp
  rw [hpart, sub_mul, Int.cast_sum]; congr 1
  · congr 1
    refine (Finset.sum_bij_ne_zero (fun k _ _ => -5 * k + 2) ?_ ?_ ?_ ?_).symm
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, Int.cast_zero])
      have h2k := two_mul_tri_div_mc k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro m hm hne
      have hm2 : m % 5 = 2 := (Finset.mem_filter.1 hm).2
      have hmeq : m * (m - 1) / 2 = 5 * (n : ℤ) + 1 := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      set k := -(m - 2) / 5; have hmk : m = -5 * k + 2 := by omega
      have h2k := two_mul_tri_div_mc k
      have hkeq : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by
        have : (-5 * k + 2) * (-5 * k + 2 - 1) = 2 + 5 * (5 * (k * (k - 1)) + 2 * k) := by ring
        rw [hmk] at hmeq h2m; linarith
      have hle : |k| ≤ (n : ℤ) + 2 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hmk.symm⟩
      rw [if_pos hkeq]; simp only [one_zpow, Units.val_one, mul_one]
      split_ifs
      · simpa using Q5_one_ne_zero
      · intro h; exact Q5_one_ne_zero (neg_eq_zero.1 (by simpa using h))
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, Int.cast_zero])
      have h2k := two_mul_tri_div_mc k
      have h2m := two_mul_tri_div_mc (-5 * k + 2)
      have hmeq : (-5 * k + 2) * (-5 * k + 2 - 1) / 2 = 5 * (n : ℤ) + 1 := by
        have : (-5 * k + 2) * (-5 * k + 2 - 1) = 2 + 5 * (5 * (k * (k - 1)) + 2 * k) := by ring
        linarith
      rw [if_pos hk, if_pos hmeq]
      have hev : Even (-5 * k + 2) ↔ Even k := by
        constructor <;> rintro ⟨u, hu⟩
        · exact ⟨-u - 2 * k + 1, by omega⟩
        · exact ⟨-5 * u + 1, by omega⟩
      simp only [one_zpow, Units.val_one, mul_one]
      by_cases hke : Even k
      · rw [if_pos hke, if_pos (hev.2 hke)]; norm_num
      · rw [if_neg hke, if_neg (mt hev.1 hke)]; norm_num
  · congr 1
    refine (Finset.sum_bij_ne_zero (fun k _ _ => 5 * k - 1) ?_ ?_ ?_ ?_).symm
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, Int.cast_zero])
      have h2k := two_mul_tri_div_mc k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro m hm hne
      have hm4 : m % 5 = 4 := (Finset.mem_filter.1 hm).2
      have hmeq : m * (m - 1) / 2 = 5 * (n : ℤ) + 1 := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      set k := (m + 1) / 5; have hmk : m = 5 * k - 1 := by omega
      have h2k := two_mul_tri_div_mc k
      have hkeq : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by
        have : (5 * k - 1) * (5 * k - 1 - 1) = 2 + 5 * (5 * (k * (k - 1)) + 2 * k) := by ring
        rw [hmk] at hmeq h2m; linarith
      have hle : |k| ≤ (n : ℤ) + 2 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hmk.symm⟩
      rw [if_pos hkeq]; simp only [one_zpow, Units.val_one, mul_one]
      split_ifs
      · simpa using Q5_one_ne_zero
      · intro h; exact Q5_one_ne_zero (neg_eq_zero.1 (by simpa using h))
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, Int.cast_zero])
      have h2k := two_mul_tri_div_mc k
      have h2m := two_mul_tri_div_mc (5 * k - 1)
      have hmeq : (5 * k - 1) * (5 * k - 1 - 1) / 2 = 5 * (n : ℤ) + 1 := by
        have : (5 * k - 1) * (5 * k - 1 - 1) = 2 + 5 * (5 * (k * (k - 1)) + 2 * k) := by ring
        linarith
      rw [if_pos hk, if_pos hmeq]
      have hev : Even (5 * k - 1) ↔ ¬Even k := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot; rcases Int.even_or_odd k with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨5 * v + 2, by ring⟩
      simp only [one_zpow, Units.val_one, mul_one]
      by_cases hke : Even k
      · rw [if_pos hke, if_neg (mt hev.1 (not_not.2 hke))]; norm_num
      · rw [if_neg hke, if_pos (hev.2 hke)]; norm_num
private lemma jTheta_dissect5_r3 (z : Q5ˣ) (hz5 : z ^ 5 = 1) :
    dissect5 3 (evalZPS z 0 (jTheta (K := Q5))) = 0 := by
  have hzpow : ∀ m : ℤ, (z ^ m : Q5ˣ) = z ^ (m % 5) := fun m => by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 5]
    rw [zpow_add, zpow_mul, show (z ^ (5 : ℤ)) = 1 from by exact_mod_cast hz5, one_zpow, one_mul]
  ext n; rw [dissect5_coeff, evalZPS_jTheta_coeff_Q5 z (5 * n + 3), map_zero]
  let B : ℤ := ((5 * n + 3 : ℕ) : ℤ) + 2
  let f : ℤ → Q5 := fun m =>
    if m * (m - 1) / 2 = ((5 * n + 3 : ℕ) : ℤ) then (if Even m then (1 : Q5) else -1) * ((z ^ m : Q5ˣ) : Q5) else 0
  change ∑ m ∈ Finset.Icc (-B) B, f m = 0
  have hinv : ∀ m : ℤ, f (1 - m) = -f m := fun m => by
    dsimp only [f]
    have htri : (1 - m) * (1 - m - 1) / 2 = m * (m - 1) / 2 := by congr 1; ring
    rw [htri]
    by_cases heq : m * (m - 1) / 2 = ((5 * n + 3 : ℕ) : ℤ)
    · rw [if_pos heq, if_pos heq]
      have hm3 : m % 5 = 3 := by
        have ht := tri_emod5 m; rw [heq] at ht
        have hcast : ((5 * n + 3 : ℕ) : ℤ) = 5 * (n : ℤ) + 3 := by push_cast; rfl
        rw [hcast, Int.mul_add_emod_self_left] at ht
        split_ifs at ht with h1 h2 <;> omega
      have hz_eq : (z ^ (1 - m) : Q5ˣ) = z ^ m := by
        rw [hzpow (1 - m), hzpow m]; congr 1; omega
      rw [hz_eq]
      have hev : Even (1 - m) ↔ ¬Even m := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot; rcases Int.even_or_odd m with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨-v, by ring⟩
      by_cases hme : Even m
      · rw [if_pos hme, if_neg (mt hev.1 (not_not.2 hme))]; ring
      · rw [if_neg hme, if_pos (hev.2 hme)]; ring
    · rw [if_neg heq, if_neg heq, neg_zero]
  have hsym : ∑ m ∈ Finset.Icc (-B) B, f m = ∑ m ∈ Finset.Icc (-B) B, f (1 - m) := by
    refine Finset.sum_bij_ne_zero (fun m _ _ => 1 - m) ?_ ?_ ?_ ?_
    · intro m _ hne
      have heq : m * (m - 1) / 2 = ((5 * n + 3 : ℕ) : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      have hsq : m ^ 2 = |m| * |m| := by rw [sq, abs_mul_abs_self]
      have hle : |m| ≤ ((5 * n + 3 : ℕ) : ℤ) + 1 := by
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le m, le_abs_self m]
      exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le m, le_abs_self m], by linarith [neg_abs_le m, le_abs_self m]⟩
    · intro a _ _ b _ _ h; omega
    · intro m _ hne
      have heq : (1 - m) * (1 - m - 1) / 2 = ((5 * n + 3 : ℕ) : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc (1 - m)
      have hsq : (1 - m) ^ 2 = |1 - m| * |1 - m| := by rw [sq, abs_mul_abs_self]
      have hle : |1 - m| ≤ ((5 * n + 3 : ℕ) : ℤ) + 1 := by
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le (1 - m), le_abs_self (1 - m)]
      refine ⟨1 - m, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le (1 - m), le_abs_self (1 - m)],
        by linarith [neg_abs_le (1 - m), le_abs_self (1 - m)]⟩, hne, by ring⟩
    · intro m _ _; rw [hinv, hinv, neg_neg]
  have h2 : (2 : Q5) * (∑ m ∈ Finset.Icc (-B) B, f m) = 0 := by
    calc (2 : Q5) * (∑ m ∈ Finset.Icc (-B) B, f m)
        = (∑ m ∈ Finset.Icc (-B) B, f m) + (∑ m ∈ Finset.Icc (-B) B, f m) := by ring
      _ = (∑ m ∈ Finset.Icc (-B) B, f m) + (∑ m ∈ Finset.Icc (-B) B, f (1 - m)) := by congr 1
      _ = ∑ m ∈ Finset.Icc (-B) B, (f m + f (1 - m)) := (Finset.sum_add_distrib).symm
      _ = 0 := Finset.sum_eq_zero fun m _ => by rw [hinv, add_neg_cancel]
  have h2u : algebraMap ℚ Q5 (1 / 2) * (2 : Q5) = 1 := by
    rw [show (2 : Q5) = algebraMap ℚ Q5 2 from (map_ofNat (algebraMap ℚ Q5) 2).symm, ← map_mul]; norm_num
  calc ∑ m ∈ Finset.Icc (-B) B, f m
      = algebraMap ℚ Q5 (1 / 2) * ((2 : Q5) * ∑ m ∈ Finset.Icc (-B) B, f m) := by
        rw [← mul_assoc, h2u, one_mul]
    _ = 0 := by rw [h2, mul_zero]
theorem jTheta_dissect5 (z : Q5ˣ) (hz5 : z ^ 5 = 1) :
    evalZPS z 0 (jTheta (K := Q5)) =
      PowerSeries.C (1 - (z : Q5)) * psPow 5 (zToQ5 (E5Z * P2Z)) +
      PowerSeries.X * PowerSeries.C ((z : Q5) ^ 2 - (z : Q5) ^ 4) * psPow 5 (zToQ5 (E5Z * P1Z)) := by
  apply eq_of_dissect5_eq; intro r hr
  rw [dissect5_add, dissect5_C_mul, mul_assoc,
    show PowerSeries.X * (PowerSeries.C ((z : Q5) ^ 2 - (z : Q5) ^ 4) * psPow 5 (zToQ5 (E5Z * P1Z))) =
      PowerSeries.C ((z : Q5) ^ 2 - (z : Q5) ^ 4) * (PowerSeries.X ^ 1 * psPow 5 (zToQ5 (E5Z * P1Z))) by ring,
    dissect5_C_mul,
    show psPow 5 (zToQ5 (E5Z * P2Z)) = PowerSeries.X ^ 0 * psPow 5 (zToQ5 (E5Z * P2Z)) by simp,
    dissect5_X_pow_mul_psPow5 r 0 hr (by omega),
    dissect5_X_pow_mul_psPow5 r 1 hr (by omega)]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte, Nat.zero_ne_one, mul_zero, add_zero]; exact jTheta_dissect5_r0 z hz5
  · simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, zero_add]; exact jTheta_dissect5_r1 z hz5
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, mul_zero, add_zero]
    ext n; rw [dissect5_coeff, evalZPS_jTheta_coeff_Q5 z (5 * n + 2), map_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]; intro heq
    have ht := tri_emod5 m; rw [heq] at ht
    have hcast : ((5 * n + 2 : ℕ) : ℤ) = 5 * (n : ℤ) + 2 := by push_cast; rfl
    rw [hcast, Int.mul_add_emod_self_left] at ht
    split_ifs at ht with h1 h2 <;> omega
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, mul_zero, add_zero]; exact jTheta_dissect5_r3 z hz5
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, mul_zero, add_zero]
    ext n; rw [dissect5_coeff, evalZPS_jTheta_coeff_Q5 z (5 * n + 4), map_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]; intro heq
    have ht := tri_emod5 m; rw [heq] at ht
    have hcast : ((5 * n + 4 : ℕ) : ℤ) = 5 * (n : ℤ) + 4 := by push_cast; rfl
    rw [hcast, Int.mul_add_emod_self_left] at ht
    split_ifs at ht with h1 h2 <;> omega
private lemma evalZPS_deltaZ_jTheta_coeff_Q5 (N : ℕ) :
    PowerSeries.coeff N (evalZPS zeta 0 (deltaZ (jTheta (K := Q5)))) =
      ∑ m ∈ Finset.Icc (-((N : ℤ) + 2)) ((N : ℤ) + 2),
        if m * (m - 1) / 2 = (N : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0 := by
  rw [evalZPS_coeff, evalZCoeff_eq_sum zeta 0 (deltaZ (jTheta (K := Q5))) (N : ℤ) (Finset.Icc (-((N : ℤ) + 2)) ((N : ℤ) + 2))]
  · refine Finset.sum_congr rfl fun m _ => by
      simp only [zero_mul, sub_zero, deltaZ_coeff, jTheta, eq_comm]
      split_ifs <;> simp
  · intro m hm
    simp only [zero_mul, sub_zero, deltaZ_coeff, jTheta] at hm
    have htri : (N : ℤ) = m * (m - 1) / 2 := by by_contra h; exact hm (by rw [if_neg h, mul_zero])
    have h2m := two_mul_tri_div_mc m
    have hsq : m ^ 2 = |m| * |m| := by rw [sq, abs_mul_abs_self]
    have hle : |m| ≤ (N : ℤ) + 2 := by by_contra hgt; push Not at hgt; nlinarith [neg_abs_le m, le_abs_self m]
    exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le m], by linarith [le_abs_self m]⟩
private lemma evalZPS_substQ5_deltaZ_jTheta_coeff (s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (n : ℕ) :
    PowerSeries.coeff n (evalZPS (1 : ℤˣ) s (substQ5Hom (deltaZ (jTheta (K := ℤ))))) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + s * k = (n : ℤ) then k * (if Even k then (1 : ℤ) else -1) else 0 := by
  rw [evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) s _ (n : ℤ) (Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [one_zpow, Units.val_one, mul_one]
    change (if (5 : ℤ) ∣ (n : ℤ) - s * k then (deltaZ (jTheta (K := ℤ))).coeff k (((n : ℤ) - s * k) / 5) else 0) = _
    by_cases heq : 5 * (k * (k - 1) / 2) + s * k = (n : ℤ)
    · have hd : (5 : ℤ) ∣ (n : ℤ) - s * k := ⟨k * (k - 1) / 2, by linarith⟩
      rw [if_pos hd, if_pos heq, deltaZ_coeff,
        show ((n : ℤ) - s * k) / 5 = k * (k - 1) / 2 by
          rw [show (n : ℤ) - s * k = 5 * (k * (k - 1) / 2) by linarith, Int.mul_ediv_cancel_left _ (by norm_num)]]
      simp [jTheta]
    · rw [if_neg heq]; split_ifs with hd
      · rw [deltaZ_coeff]
        have hne : ((n : ℤ) - s * k) / 5 ≠ k * (k - 1) / 2 := by
          intro h; apply heq; rcases hd with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at h; linarith
        simp [jTheta, hne]
      · rfl
  · intro k hk
    change (if (5 : ℤ) ∣ (n : ℤ) - s * k then (deltaZ (jTheta (K := ℤ))).coeff k (((n : ℤ) - s * k) / 5) else 0) ≠ 0 at hk
    have hd : (5 : ℤ) ∣ (n : ℤ) - s * k := by by_contra h; exact hk (if_neg h)
    rw [if_pos hd, deltaZ_coeff] at hk
    have htri : ((n : ℤ) - s * k) / 5 = k * (k - 1) / 2 := by by_contra h; exact hk (by simp [jTheta, h])
    have heq : 5 * (k * (k - 1) / 2) + s * k = (n : ℤ) := by
      rcases hd with ⟨q, hq⟩; rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)] at htri; linarith
    have h2k := two_mul_tri_div_mc k
    have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
    have hle : |k| ≤ (n : ℤ) + 2 := by by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
    exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩
private lemma deltaZ_jTheta_dissect5_r0 :
    dissect5 0 (evalZPS zeta 0 (deltaZ (jTheta (K := Q5)))) =
      PowerSeries.C (5 * (1 + zetaVal)) * zToQ5 dJ2Z - PowerSeries.C zetaVal * zToQ5 (E5Z * P2Z) := by
  have hzpow : ∀ m : ℤ, (zeta ^ m : Q5ˣ) = zeta ^ (m % 5) := fun m => by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 5]
    rw [zpow_add, zpow_mul, show (zeta ^ (5 : ℤ)) = 1 from by exact_mod_cast zeta_pow5, one_zpow, one_mul]
  ext n; rw [dissect5_coeff, add_zero, evalZPS_deltaZ_jTheta_coeff_Q5 (5 * n), map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, zToQ5_coeff, zToQ5_coeff,
    dJ2Z, evalZPS_substQ5_deltaZ_jTheta_coeff 2 (by omega) (by omega) n, E5Z_mul_P2Z_eq,
    evalZPS_substQ5_jTheta_coeff 1 2 (by omega) (by omega) n]
  have hcast0 : ((5 * n : ℕ) : ℤ) = 5 * (n : ℤ) := by push_cast; rfl
  rw [hcast0]
  let J := Finset.Icc (-(5 * (n : ℤ) + 2)) (5 * (n : ℤ) + 2)
  have hpart : (∑ m ∈ J, if m * (m - 1) / 2 = 5 * (n : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) =
      (∑ m ∈ J.filter (fun m => m % 5 = 0), if m * (m - 1) / 2 = 5 * (n : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) else 0) +
      zetaVal * (∑ m ∈ J.filter (fun m => m % 5 = 1), if m * (m - 1) / 2 = 5 * (n : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) else 0) := by
    have h1 : (∑ m ∈ J, if m * (m - 1) / 2 = 5 * (n : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) =
        (∑ m ∈ J.filter (fun m => m % 5 = 0), if m * (m - 1) / 2 = 5 * (n : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) +
        (∑ m ∈ J.filter (fun m => m % 5 = 1), if m * (m - 1) / 2 = 5 * (n : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
      symm; refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro m hm hnot; rw [if_neg]; intro heq
      have ht := tri_emod5 m; rw [heq, Int.mul_emod_right] at ht
      have hor : m % 5 = 0 ∨ m % 5 = 1 := by split_ifs at ht with h1 h2 <;> omega
      rcases hor with h | h
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hm, h⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hm, h⟩))
    rw [h1, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun m hm => by
        rw [hzpow m, (Finset.mem_filter.1 hm).2, zpow_zero, Units.val_one, mul_one]
    · refine Finset.sum_congr rfl fun m hm => by
        rw [hzpow m, (Finset.mem_filter.1 hm).2, zpow_one, zeta_val]
        split_ifs <;> ring
  rw [hpart]
  have hA : (∑ m ∈ J.filter (fun m => m % 5 = 0), if m * (m - 1) / 2 = 5 * (n : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) else 0) =
      5 * (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (k : Q5) * (if Even k then (1 : Q5) else -1) else 0) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij_ne_zero (fun k _ _ => 5 * k) ?_ ?_ ?_ ?_).symm
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, mul_zero])
      have h2k := two_mul_tri_div_mc k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro m hm hne
      have hm0 : m % 5 = 0 := (Finset.mem_filter.1 hm).2
      have hmeq : m * (m - 1) / 2 = 5 * (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      set k := m / 5; have hmk : m = 5 * k := by omega
      have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hmk; rw [hmk] at hne; simp at hne
      have h2k := two_mul_tri_div_mc k
      have hkeq : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by
        have : (5 * k) * (5 * k - 1) = 5 * (5 * (k * (k - 1)) + 4 * k) := by ring
        rw [hmk] at hmeq h2m; linarith
      have hle : |k| ≤ (n : ℤ) + 2 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hmk.symm⟩
      rw [if_pos hkeq]; intro hz
      have h5k : ((5 * k : ℤ) : Q5) = 0 := by
        push_cast
        by_cases hke : Even k
        · rw [if_pos hke, mul_one] at hz; exact hz
        · rw [if_neg hke, mul_neg_one, mul_neg, neg_eq_zero] at hz; exact hz
      have := Q5_intCast_eq_zero h5k; omega
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h, mul_zero])
      have h2k := two_mul_tri_div_mc k
      have h2m := two_mul_tri_div_mc (5 * k)
      have hmeq : (5 * k) * (5 * k - 1) / 2 = 5 * (n : ℤ) := by
        have : (5 * k) * (5 * k - 1) = 5 * (5 * (k * (k - 1)) + 4 * k) := by ring
        linarith
      rw [if_pos hk, if_pos hmeq]
      have hev : Even (5 * k) ↔ Even k := by
        constructor <;> rintro ⟨u, hu⟩
        · exact ⟨u - 2 * k, by omega⟩
        · exact ⟨5 * u, by omega⟩
      by_cases hke : Even k
      · rw [if_pos hke, if_pos (hev.2 hke)]; push_cast; ring
      · rw [if_neg hke, if_neg (mt hev.1 hke)]; push_cast; ring
  have hB : (∑ m ∈ J.filter (fun m => m % 5 = 1), if m * (m - 1) / 2 = 5 * (n : ℤ) then (m : Q5) * (if Even m then (1 : Q5) else -1) else 0) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then ((5 * k - 1 : ℤ) : Q5) * (if Even k then (1 : Q5) else -1) else 0 := by
    refine (Finset.sum_bij_ne_zero (fun k _ _ => -5 * k + 1) ?_ ?_ ?_ ?_).symm
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h])
      have h2k := two_mul_tri_div_mc k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro m hm hne
      have hm1 : m % 5 = 1 := (Finset.mem_filter.1 hm).2
      have hmeq : m * (m - 1) / 2 = 5 * (n : ℤ) := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      set k := -(m - 1) / 5; have hmk : m = -5 * k + 1 := by omega
      have h2k := two_mul_tri_div_mc k
      have hkeq : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by
        have : (-5 * k + 1) * (-5 * k + 1 - 1) = 5 * (5 * (k * (k - 1)) + 4 * k) := by ring
        rw [hmk] at hmeq h2m; linarith
      have hle : |k| ≤ (n : ℤ) + 2 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hmk.symm⟩
      rw [if_pos hkeq]; intro hz
      have h5k : ((5 * k - 1 : ℤ) : Q5) = 0 := by
        by_cases hke : Even k
        · rw [if_pos hke, mul_one] at hz; exact hz
        · rw [if_neg hke, mul_neg_one, neg_eq_zero] at hz; exact hz
      have := Q5_intCast_eq_zero h5k; omega
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h])
      have h2k := two_mul_tri_div_mc k
      have h2m := two_mul_tri_div_mc (-5 * k + 1)
      have hmeq : (-5 * k + 1) * (-5 * k + 1 - 1) / 2 = 5 * (n : ℤ) := by
        have : (-5 * k + 1) * (-5 * k + 1 - 1) = 5 * (5 * (k * (k - 1)) + 4 * k) := by ring
        linarith
      rw [if_pos hk, if_pos hmeq]
      have hev : Even (-5 * k + 1) ↔ ¬Even k := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot; rcases Int.even_or_odd k with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨-5 * v - 2, by ring⟩
      by_cases hke : Even k
      · rw [if_pos hke, if_neg (mt hev.1 (not_not.2 hke))]; push_cast; ring
      · rw [if_neg hke, if_pos (hev.2 hke)]; push_cast; ring
  rw [hA, hB]
  have hsplitB : (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then ((5 * k - 1 : ℤ) : Q5) * (if Even k then (1 : Q5) else -1) else 0) =
      5 * (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (k : Q5) * (if Even k then (1 : Q5) else -1) else 0) -
      (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : Q5) else -1) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> push_cast <;> ring
  rw [hsplitB, Int.cast_sum, Int.cast_sum]
  have hcast_dJ : (∑ x ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        (((if 5 * (x * (x - 1) / 2) + 2 * x = (n : ℤ) then x * (if Even x then (1 : ℤ) else -1) else 0) : ℤ) : Q5)) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (k : Q5) * (if Even k then (1 : Q5) else -1) else 0 :=
    Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have hcast_J : (∑ x ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        (((if 5 * (x * (x - 1) / 2) + 2 * x = (n : ℤ) then (if Even x then (1 : ℤ) else -1) * (((1 : ℤˣ) ^ x : ℤˣ) : ℤ) else 0) : ℤ) : Q5)) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : Q5) else -1) else 0 :=
    Finset.sum_congr rfl fun k _ => by simp only [one_zpow, Units.val_one]; split_ifs <;> simp
  rw [hcast_dJ, hcast_J]; ring
private lemma deltaZ_jTheta_dissect5_r1 :
    dissect5 1 (evalZPS zeta 0 (deltaZ (jTheta (K := Q5)))) =
      PowerSeries.C (2 * zetaVal ^ 2 + zetaVal ^ 4) * zToQ5 (E5Z * P1Z) -
        PowerSeries.C (5 * (zetaVal ^ 2 + zetaVal ^ 4)) * zToQ5 dJ1Z := by
  have hzpow : ∀ m : ℤ, (zeta ^ m : Q5ˣ) = zeta ^ (m % 5) := fun m => by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 5]
    rw [zpow_add, zpow_mul, show (zeta ^ (5 : ℤ)) = 1 from by exact_mod_cast zeta_pow5, one_zpow, one_mul]
  ext n; rw [dissect5_coeff, evalZPS_deltaZ_jTheta_coeff_Q5 (5 * n + 1), map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, zToQ5_coeff, zToQ5_coeff,
    dJ1Z, evalZPS_substQ5_deltaZ_jTheta_coeff 1 (by omega) (by omega) n, E5Z_mul_P1Z_eq,
    evalZPS_substQ5_jTheta_coeff 1 1 (by omega) (by omega) n]
  have hcast1 : ((5 * n + 1 : ℕ) : ℤ) = 5 * (n : ℤ) + 1 := by push_cast; rfl
  rw [hcast1]
  let J := Finset.Icc (-(5 * (n : ℤ) + 1 + 2)) (5 * (n : ℤ) + 1 + 2)
  have hpart : (∑ m ∈ J, if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) =
      zetaVal ^ 2 * (∑ m ∈ J.filter (fun m => m % 5 = 2), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (m : Q5) * (if Even m then (1 : Q5) else -1) else 0) +
      zetaVal ^ 4 * (∑ m ∈ J.filter (fun m => m % 5 = 4), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (m : Q5) * (if Even m then (1 : Q5) else -1) else 0) := by
    have h1 : (∑ m ∈ J, if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) =
        (∑ m ∈ J.filter (fun m => m % 5 = 2), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) +
        (∑ m ∈ J.filter (fun m => m % 5 = 4), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega)]
      symm; refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      intro m hm hnot; rw [if_neg]; intro heq
      have ht := tri_emod5 m; rw [heq, Int.mul_add_emod_self_left] at ht
      have hor : m % 5 = 2 ∨ m % 5 = 4 := by split_ifs at ht with h1 h2 <;> omega
      rcases hor with h | h
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hm, h⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hm, h⟩))
    rw [h1, Finset.mul_sum, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun m hm => by
        rw [hzpow m, (Finset.mem_filter.1 hm).2]; split_ifs <;> simp [zeta_val] <;> ring
    · refine Finset.sum_congr rfl fun m hm => by
        rw [hzpow m, (Finset.mem_filter.1 hm).2]; split_ifs <;> simp [zeta_val] <;> ring
  rw [hpart]
  have hA : (∑ m ∈ J.filter (fun m => m % 5 = 2), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (m : Q5) * (if Even m then (1 : Q5) else -1) else 0) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then ((-5 * k + 2 : ℤ) : Q5) * (if Even k then (1 : Q5) else -1) else 0 := by
    refine (Finset.sum_bij_ne_zero (fun k _ _ => -5 * k + 2) ?_ ?_ ?_ ?_).symm
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h])
      have h2k := two_mul_tri_div_mc k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro m hm hne
      have hm2 : m % 5 = 2 := (Finset.mem_filter.1 hm).2
      have hmeq : m * (m - 1) / 2 = 5 * (n : ℤ) + 1 := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      set k := -(m - 2) / 5; have hmk : m = -5 * k + 2 := by omega
      have h2k := two_mul_tri_div_mc k
      have hkeq : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by
        have : (-5 * k + 2) * (-5 * k + 2 - 1) = 2 + 5 * (5 * (k * (k - 1)) + 2 * k) := by ring
        rw [hmk] at hmeq h2m; linarith
      have hle : |k| ≤ (n : ℤ) + 2 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hmk.symm⟩
      rw [if_pos hkeq]; intro hz
      have h5k : ((-5 * k + 2 : ℤ) : Q5) = 0 := by
        by_cases hke : Even k
        · rw [if_pos hke, mul_one] at hz; exact hz
        · rw [if_neg hke, mul_neg_one, neg_eq_zero] at hz; exact hz
      have := Q5_intCast_eq_zero h5k; omega
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h])
      have h2k := two_mul_tri_div_mc k
      have h2m := two_mul_tri_div_mc (-5 * k + 2)
      have hmeq : (-5 * k + 2) * (-5 * k + 2 - 1) / 2 = 5 * (n : ℤ) + 1 := by
        have : (-5 * k + 2) * (-5 * k + 2 - 1) = 2 + 5 * (5 * (k * (k - 1)) + 2 * k) := by ring
        linarith
      rw [if_pos hk, if_pos hmeq]
      have hev : Even (-5 * k + 2) ↔ Even k := by
        constructor <;> rintro ⟨u, hu⟩
        · exact ⟨-u - 2 * k + 1, by omega⟩
        · exact ⟨-5 * u + 1, by omega⟩
      by_cases hke : Even k
      · rw [if_pos hke, if_pos (hev.2 hke)]
      · rw [if_neg hke, if_neg (mt hev.1 hke)]
  have hB : (∑ m ∈ J.filter (fun m => m % 5 = 4), if m * (m - 1) / 2 = 5 * (n : ℤ) + 1 then (m : Q5) * (if Even m then (1 : Q5) else -1) else 0) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then ((-5 * k + 1 : ℤ) : Q5) * (if Even k then (1 : Q5) else -1) else 0 := by
    refine (Finset.sum_bij_ne_zero (fun k _ _ => 5 * k - 1) ?_ ?_ ?_ ?_).symm
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h])
      have h2k := two_mul_tri_div_mc k
      have hle : |k| ≤ (n : ℤ) := by
        by_cases hk0 : k = 0
        · rw [hk0, abs_zero]; exact Int.natCast_nonneg n
        · have h1 := Int.one_le_abs hk0
          have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le k, le_abs_self k]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k, le_abs_self k],
        by linarith [neg_abs_le k, le_abs_self k]⟩, by omega⟩
    · intro a _ _ b _ _ h; omega
    · intro m hm hne
      have hm4 : m % 5 = 4 := (Finset.mem_filter.1 hm).2
      have hmeq : m * (m - 1) / 2 = 5 * (n : ℤ) + 1 := by by_contra h; exact hne (if_neg h)
      have h2m := two_mul_tri_div_mc m
      set k := (m + 1) / 5; have hmk : m = 5 * k - 1 := by omega
      have h2k := two_mul_tri_div_mc k
      have hkeq : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by
        have : (5 * k - 1) * (5 * k - 1 - 1) = 2 + 5 * (5 * (k * (k - 1)) + 2 * k) := by ring
        rw [hmk] at hmeq h2m; linarith
      have hle : |k| ≤ (n : ℤ) + 2 := by
        have hsq : k ^ 2 = |k| * |k| := by rw [sq, abs_mul_abs_self]
        by_contra hgt; push Not at hgt; nlinarith [neg_abs_le k, le_abs_self k]
      refine ⟨k, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le k], by linarith [le_abs_self k]⟩, ?_, hmk.symm⟩
      rw [if_pos hkeq]; intro hz
      have h5k : ((-5 * k + 1 : ℤ) : Q5) = 0 := by
        by_cases hke : Even k
        · rw [if_pos hke, mul_one] at hz; exact hz
        · rw [if_neg hke, mul_neg_one, neg_eq_zero] at hz; exact hz
      have := Q5_intCast_eq_zero h5k; omega
    · intro k _ hne
      have hk : 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) := by by_contra h; exact hne (by rw [if_neg h])
      have h2k := two_mul_tri_div_mc k
      have h2m := two_mul_tri_div_mc (5 * k - 1)
      have hmeq : (5 * k - 1) * (5 * k - 1 - 1) / 2 = 5 * (n : ℤ) + 1 := by
        have : (5 * k - 1) * (5 * k - 1 - 1) = 2 + 5 * (5 * (k * (k - 1)) + 2 * k) := by ring
        linarith
      rw [if_pos hk, if_pos hmeq]
      have hev : Even (5 * k - 1) ↔ ¬Even k := by
        constructor
        · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
        · intro hnot; rcases Int.even_or_odd k with h' | ⟨v, rfl⟩
          · exact absurd h' hnot
          · exact ⟨5 * v + 2, by ring⟩
      by_cases hke : Even k
      · rw [if_pos hke, if_neg (mt hev.1 (not_not.2 hke))]; push_cast; ring
      · rw [if_neg hke, if_pos (hev.2 hke)]; push_cast; ring
  rw [hA, hB, Int.cast_sum, Int.cast_sum]
  have hsplitA : (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then ((-5 * k + 2 : ℤ) : Q5) * (if Even k then (1 : Q5) else -1) else 0) =
      2 * (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (if Even k then (1 : Q5) else -1) else 0) -
      5 * (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (k : Q5) * (if Even k then (1 : Q5) else -1) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> push_cast <;> ring
  have hsplitB : (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then ((-5 * k + 1 : ℤ) : Q5) * (if Even k then (1 : Q5) else -1) else 0) =
      (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (if Even k then (1 : Q5) else -1) else 0) -
      5 * (∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (k : Q5) * (if Even k then (1 : Q5) else -1) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> push_cast <;> ring
  have hcast_dJ : (∑ x ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        (((if 5 * (x * (x - 1) / 2) + 1 * x = (n : ℤ) then x * (if Even x then (1 : ℤ) else -1) else 0) : ℤ) : Q5)) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (k : Q5) * (if Even k then (1 : Q5) else -1) else 0 :=
    Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have hcast_J : (∑ x ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        (((if 5 * (x * (x - 1) / 2) + 1 * x = (n : ℤ) then (if Even x then (1 : ℤ) else -1) * (((1 : ℤˣ) ^ x : ℤˣ) : ℤ) else 0) : ℤ) : Q5)) =
      ∑ k ∈ Finset.Icc (-((n : ℤ) + 2)) ((n : ℤ) + 2),
        if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (if Even k then (1 : Q5) else -1) else 0 :=
    Finset.sum_congr rfl fun k _ => by simp only [one_zpow, Units.val_one]; split_ifs <;> simp
  rw [hsplitA, hsplitB, hcast_dJ, hcast_J]; ring
private lemma deltaZ_jTheta_dissect5_r3 :
    dissect5 3 (evalZPS zeta 0 (deltaZ (jTheta (K := Q5)))) =
      -(PowerSeries.C (5 * zetaVal ^ 3) * zToQ5 (E5Z ^ 3)) := by
  have hzpow : ∀ m : ℤ, (zeta ^ m : Q5ˣ) = zeta ^ (m % 5) := fun m => by
    conv_lhs => rw [← Int.mul_ediv_add_emod m 5]
    rw [zpow_add, zpow_mul, show (zeta ^ (5 : ℤ)) = 1 from by exact_mod_cast zeta_pow5, one_zpow, one_mul]
  have hjacobi_cube : ∀ t : ℕ, PowerSeries.coeff t (eulerProd (K := ℤ) ^ 3) =
      -(∑ j ∈ Finset.Icc (-((t : ℤ) + 2)) ((t : ℤ) + 2),
        if j * (j - 1) / 2 = (t : ℤ) then j * (if Even j then (1 : ℤ) else -1) else 0) := fun t => by
    have hjtp := congrArg deltaZ (jacobi_triple_product (1 : ℤˣ) (K := ℤ))
    rw [scaleZ_one, deltaZ_mul, deltaZ_embedPS, zero_mul, zero_add] at hjtp
    have hev := congrArg (evalZPS (1 : ℤˣ) 0) hjtp
    rw [evalZPS_mul (1 : ℤˣ) 0 (embedPS_minSlope_zero _) (deltaZ_minSlope_zero fun _ _ h => JProd_support_nonneg 1 h),
      evalZPS_embedPS, evalZPS_one_deltaZ_JProd_one] at hev
    have hcube : evalZPS (1 : ℤˣ) 0 (deltaZ (jTheta (K := ℤ))) = -(eulerProd (K := ℤ) ^ 3) := by
      rw [← hev]; ring
    have hc := congrArg (PowerSeries.coeff t) hcube
    rw [map_neg, evalZPS_coeff, evalZCoeff_eq_sum (1 : ℤˣ) 0 _ (t : ℤ) (Finset.Icc (-((t : ℤ) + 2)) ((t : ℤ) + 2))] at hc
    · have hsum : (∑ j ∈ Finset.Icc (-((t : ℤ) + 2)) ((t : ℤ) + 2),
            (deltaZ (jTheta (K := ℤ))).coeff j ((t : ℤ) - 0 * j) * (((1 : ℤˣ) ^ j : ℤˣ) : ℤ)) =
          ∑ j ∈ Finset.Icc (-((t : ℤ) + 2)) ((t : ℤ) + 2),
            if j * (j - 1) / 2 = (t : ℤ) then j * (if Even j then (1 : ℤ) else -1) else 0 :=
        Finset.sum_congr rfl fun j _ => by
          simp only [zero_mul, sub_zero, one_zpow, Units.val_one, mul_one, deltaZ_coeff, jTheta, eq_comm]
          split_ifs <;> simp
      rw [hsum] at hc; linarith
    · intro j hj
      simp only [zero_mul, sub_zero, deltaZ_coeff, jTheta] at hj
      have htri : (t : ℤ) = j * (j - 1) / 2 := by by_contra h; exact hj (by rw [if_neg h, mul_zero])
      have h2j := two_mul_tri_div_mc j
      have hsq : j ^ 2 = |j| * |j| := by rw [sq, abs_mul_abs_self]
      have hle : |j| ≤ (t : ℤ) + 2 := by by_contra hgt; push Not at hgt; nlinarith [neg_abs_le j, le_abs_self j]
      exact Finset.mem_Icc.2 ⟨by linarith [neg_abs_le j], by linarith [le_abs_self j]⟩
  ext n; rw [dissect5_coeff, evalZPS_deltaZ_jTheta_coeff_Q5 (5 * n + 3), map_neg, PowerSeries.coeff_C_mul, zToQ5_coeff,
    E5Z, ← psPow_pow (by omega), psPow_coeff]
  have hcast3 : ((5 * n + 3 : ℕ) : ℤ) = 5 * (n : ℤ) + 3 := by push_cast; rfl
  rw [hcast3]
  by_cases h5 : 5 ∣ n
  · rcases h5 with ⟨t, rfl⟩
    rw [if_pos (dvd_mul_right 5 t), Nat.mul_div_cancel_left _ (by omega), hjacobi_cube t]
    push_cast; rw [mul_neg, neg_neg]
    let B : ℤ := 5 * (5 * (t : ℤ)) + 3 + 2
    let Bt : ℤ := (t : ℤ) + 2
    let g : ℤ → Q5 := fun j =>
      if j * (j - 1) / 2 = (t : ℤ) then ((5 * j - 2 : ℤ) : Q5) * (if Even j then (1 : Q5) else -1) else 0
    let h : ℤ → Q5 := fun j =>
      if j * (j - 1) / 2 = (t : ℤ) then (j : Q5) * (if Even j then (1 : Q5) else -1) else 0
    have hLHS_g : (∑ m ∈ Finset.Icc (-B) B,
          if m * (m - 1) / 2 = 5 * (5 * (t : ℤ)) + 3 then (m : Q5) * (if Even m then (1 : Q5) else -1) * ((zeta ^ m : Q5ˣ) : Q5) else 0) =
        zetaVal ^ 3 * ∑ j ∈ Finset.Icc (-Bt) Bt, g j := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij_ne_zero (fun j _ _ => 5 * j - 2) ?_ ?_ ?_ ?_).symm
      · intro j _ hne
        have hj : j * (j - 1) / 2 = (t : ℤ) := by by_contra h'; exact hne (by dsimp [g]; rw [if_neg h', mul_zero])
        have h2j := two_mul_tri_div_mc j
        have hj_lo : -(t : ℤ) ≤ j := by
          by_cases hneg : j ≤ -1
          · nlinarith
          · linarith [Int.natCast_nonneg t]
        have hj_hi : j ≤ (t : ℤ) + 1 := by
          by_cases hbig : 2 ≤ j
          · nlinarith
          · linarith [Int.natCast_nonneg t]
        exact Finset.mem_Icc.2 ⟨by dsimp [B]; linarith [Int.natCast_nonneg t],
          by dsimp [B]; linarith [Int.natCast_nonneg t]⟩
      · intro a _ _ b _ _ h'; omega
      · intro m _ hne
        have hmeq : m * (m - 1) / 2 = 5 * (5 * (t : ℤ)) + 3 := by by_contra h'; exact hne (if_neg h')
        have hm3 : m % 5 = 3 := by
          have ht := tri_emod5 m; rw [hmeq, Int.mul_add_emod_self_left] at ht
          split_ifs at ht with h1 h2 <;> omega
        set j := (m + 2) / 5; have hmj : m = 5 * j - 2 := by omega
        have h2m := two_mul_tri_div_mc m
        have h2j := two_mul_tri_div_mc j
        have hjeq : j * (j - 1) / 2 = (t : ℤ) := by
          have : (5 * j - 2) * (5 * j - 2 - 1) = 6 + 25 * (j * (j - 1)) := by ring
          rw [hmj] at hmeq h2m; linarith
        have hle : |j| ≤ Bt := by
          by_contra hgt; push Not at hgt
          have hsq : j ^ 2 = |j| * |j| := by rw [sq, abs_mul_abs_self]
          dsimp [Bt] at hgt; nlinarith [neg_abs_le j, le_abs_self j]
        refine ⟨j, Finset.mem_Icc.2 ⟨by linarith [neg_abs_le j], by linarith [le_abs_self j]⟩, ?_, hmj.symm⟩
        dsimp only [g]; rw [if_pos hjeq]; intro hz
        have hq : algebraMap ℚ Q5 0 + algebraMap ℚ Q5 0 * zetaVal +
            algebraMap ℚ Q5 0 * zetaVal ^ 2 + algebraMap ℚ Q5 ((5 * j - 2 : ℤ) : ℚ) * zetaVal ^ 3 = 0 := by
          simp only [map_zero, zero_mul, zero_add]
          have hc : algebraMap ℚ Q5 ((5 * j - 2 : ℤ) : ℚ) = ((5 * j - 2 : ℤ) : Q5) := by rw [map_intCast]
          rw [hc]
          by_cases hje : Even j
          · rw [if_pos hje, mul_one] at hz; linear_combination hz
          · rw [if_neg hje, mul_neg_one, mul_neg, neg_eq_zero] at hz; linear_combination hz
        have hj0' := Int.cast_eq_zero.1 (Q5_basis_indep _ _ _ _ hq).2.2.2; omega
      · intro j _ hne
        have hj : j * (j - 1) / 2 = (t : ℤ) := by by_contra h'; exact hne (by dsimp [g]; rw [if_neg h', mul_zero])
        have h2j := two_mul_tri_div_mc j
        have h2m := two_mul_tri_div_mc (5 * j - 2)
        have hmeq : (5 * j - 2) * (5 * j - 2 - 1) / 2 = 5 * (5 * (t : ℤ)) + 3 := by
          have : (5 * j - 2) * (5 * j - 2 - 1) = 6 + 25 * (j * (j - 1)) := by ring
          linarith
        dsimp only [g]; rw [if_pos hj, if_pos hmeq, hzpow (5 * j - 2), show (5 * j - 2) % 5 = 3 by omega]
        have hev : Even (5 * j - 2) ↔ Even j := by
          constructor <;> rintro ⟨u, hu⟩
          · exact ⟨u - 2 * j + 1, by omega⟩
          · exact ⟨5 * u - 1, by omega⟩
        by_cases hje : Even j
        · rw [if_pos hje, if_pos (hev.2 hje)]; simp [zeta_val]; ring
        · rw [if_neg hje, if_neg (mt hev.1 hje)]; simp [zeta_val]; ring
    have hsym_g : ∑ j ∈ Finset.Icc (-Bt) Bt, g j = ∑ j ∈ Finset.Icc (-Bt) Bt, g (1 - j) := by
      refine Finset.sum_bij_ne_zero (fun j _ _ => 1 - j) ?_ ?_ ?_ ?_
      · intro j _ hne
        have hj : j * (j - 1) / 2 = (t : ℤ) := by by_contra h'; exact hne (by dsimp [g]; rw [if_neg h'])
        have h2j := two_mul_tri_div_mc j
        have hle : |j| ≤ (t : ℤ) + 1 := by
          by_contra hgt; push Not at hgt
          have hsq : j ^ 2 = |j| * |j| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le j, le_abs_self j]
        exact Finset.mem_Icc.2 ⟨by dsimp [Bt]; linarith [neg_abs_le j, le_abs_self j],
          by dsimp [Bt]; linarith [neg_abs_le j, le_abs_self j]⟩
      · intro a _ _ b _ _ h'; omega
      · intro j _ hne
        have hj : (1 - j) * (1 - j - 1) / 2 = (t : ℤ) := by by_contra h'; exact hne (by dsimp [g]; rw [if_neg h'])
        have h2j := two_mul_tri_div_mc (1 - j)
        have hle : |1 - j| ≤ (t : ℤ) + 1 := by
          by_contra hgt; push Not at hgt
          have hsq : (1 - j) ^ 2 = |1 - j| * |1 - j| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le (1 - j), le_abs_self (1 - j)]
        refine ⟨1 - j, Finset.mem_Icc.2 ⟨by dsimp [Bt]; linarith [neg_abs_le (1 - j), le_abs_self (1 - j)],
          by dsimp [Bt]; linarith [neg_abs_le (1 - j), le_abs_self (1 - j)]⟩, hne, by ring⟩
      · intro j _ _; simp [sub_sub_cancel]
    have hsym_h : ∑ j ∈ Finset.Icc (-Bt) Bt, h j = ∑ j ∈ Finset.Icc (-Bt) Bt, h (1 - j) := by
      refine Finset.sum_bij_ne_zero (fun j _ _ => 1 - j) ?_ ?_ ?_ ?_
      · intro j _ hne
        have hj : j * (j - 1) / 2 = (t : ℤ) := by by_contra h'; exact hne (by dsimp [h]; rw [if_neg h'])
        have h2j := two_mul_tri_div_mc j
        have hle : |j| ≤ (t : ℤ) + 1 := by
          by_contra hgt; push Not at hgt
          have hsq : j ^ 2 = |j| * |j| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le j, le_abs_self j]
        exact Finset.mem_Icc.2 ⟨by dsimp [Bt]; linarith [neg_abs_le j, le_abs_self j],
          by dsimp [Bt]; linarith [neg_abs_le j, le_abs_self j]⟩
      · intro a _ _ b _ _ h'; omega
      · intro j _ hne
        have hj : (1 - j) * (1 - j - 1) / 2 = (t : ℤ) := by by_contra h'; exact hne (by dsimp [h]; rw [if_neg h'])
        have h2j := two_mul_tri_div_mc (1 - j)
        have hle : |1 - j| ≤ (t : ℤ) + 1 := by
          by_contra hgt; push Not at hgt
          have hsq : (1 - j) ^ 2 = |1 - j| * |1 - j| := by rw [sq, abs_mul_abs_self]
          nlinarith [neg_abs_le (1 - j), le_abs_self (1 - j)]
        refine ⟨1 - j, Finset.mem_Icc.2 ⟨by dsimp [Bt]; linarith [neg_abs_le (1 - j), le_abs_self (1 - j)],
          by dsimp [Bt]; linarith [neg_abs_le (1 - j), le_abs_self (1 - j)]⟩, hne, by ring⟩
      · intro j _ _; simp [sub_sub_cancel]
    have h2eq : (2 : Q5) * ∑ j ∈ Finset.Icc (-Bt) Bt, g j = (2 : Q5) * (5 * ∑ j ∈ Finset.Icc (-Bt) Bt, h j) := by
      have hL : (2 : Q5) * ∑ j ∈ Finset.Icc (-Bt) Bt, g j = ∑ j ∈ Finset.Icc (-Bt) Bt, (g j + g (1 - j)) := by
        rw [Finset.sum_add_distrib, ← hsym_g]; ring
      have hR : (2 : Q5) * (5 * ∑ j ∈ Finset.Icc (-Bt) Bt, h j) = ∑ j ∈ Finset.Icc (-Bt) Bt, 5 * (h j + h (1 - j)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hsym_h]; ring
      rw [hL, hR]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g, h]
      have htri : (1 - j) * (1 - j - 1) / 2 = j * (j - 1) / 2 := by congr 1; ring
      rw [htri]
      by_cases hj : j * (j - 1) / 2 = (t : ℤ)
      · simp only [if_pos hj]
        have hev : Even (1 - j) ↔ ¬Even j := by
          constructor
          · rintro ⟨u, hu⟩ ⟨v, hv⟩; omega
          · intro hnot; rcases Int.even_or_odd j with h' | ⟨v, rfl⟩
            · exact absurd h' hnot
            · exact ⟨-v, by ring⟩
        by_cases hje : Even j
        · simp only [if_pos hje, if_neg (mt hev.1 (not_not.2 hje))]; push_cast; ring
        · simp only [if_neg hje, if_pos (hev.2 hje)]; push_cast; ring
      · simp only [if_neg hj]; ring
    have hgh : ∑ j ∈ Finset.Icc (-Bt) Bt, g j = 5 * ∑ j ∈ Finset.Icc (-Bt) Bt, h j := by
      have h2u : algebraMap ℚ Q5 (1 / 2) * (2 : Q5) = 1 := by
        rw [show (2 : Q5) = algebraMap ℚ Q5 2 from (map_ofNat (algebraMap ℚ Q5) 2).symm, ← map_mul]; norm_num
      calc ∑ j ∈ Finset.Icc (-Bt) Bt, g j
          = algebraMap ℚ Q5 (1 / 2) * ((2 : Q5) * ∑ j ∈ Finset.Icc (-Bt) Bt, g j) := by
            rw [← mul_assoc, h2u, one_mul]
        _ = algebraMap ℚ Q5 (1 / 2) * ((2 : Q5) * (5 * ∑ j ∈ Finset.Icc (-Bt) Bt, h j)) := by rw [h2eq]
        _ = 5 * ∑ j ∈ Finset.Icc (-Bt) Bt, h j := by rw [← mul_assoc, h2u, one_mul]
    rw [hLHS_g, hgh]; dsimp only [Bt, h]; ring
  · rw [if_neg h5, Int.cast_zero, mul_zero, neg_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]; intro hmeq
    have hm3 : m % 5 = 3 := by
      have ht := tri_emod5 m; rw [hmeq, Int.mul_add_emod_self_left] at ht
      split_ifs at ht with h1 h2 <;> omega
    set j := (m + 2) / 5; have hmj : m = 5 * j - 2 := by omega
    have h2m := two_mul_tri_div_mc m
    have h2j := two_mul_tri_div_mc j
    have : (5 * j - 2) * (5 * j - 2 - 1) = 6 + 25 * (j * (j - 1)) := by ring
    rw [hmj] at hmeq h2m
    have hdiv : (5 : ℤ) ∣ (n : ℤ) := ⟨j * (j - 1) / 2, by linarith⟩
    exact h5 (Int.ofNat_dvd.1 hdiv)
theorem deltaZ_jTheta_dissect5 :
    evalZPS zeta 0 (deltaZ (jTheta (K := Q5))) =
      psPow 5 (PowerSeries.C (5 * (1 + zetaVal)) * zToQ5 dJ2Z - PowerSeries.C zetaVal * zToQ5 (E5Z * P2Z)) +
      PowerSeries.X * psPow 5 (PowerSeries.C (2 * zetaVal ^ 2 + zetaVal ^ 4) * zToQ5 (E5Z * P1Z) -
        PowerSeries.C (5 * (zetaVal ^ 2 + zetaVal ^ 4)) * zToQ5 dJ1Z) -
      PowerSeries.X ^ 3 * psPow 5 (PowerSeries.C (5 * zetaVal ^ 3) * zToQ5 (E5Z ^ 3)) := by
  apply eq_of_dissect5_eq; intro r hr
  have h0w : psPow 5 (PowerSeries.C (5 * (1 + zetaVal)) * zToQ5 dJ2Z - PowerSeries.C zetaVal * zToQ5 (E5Z * P2Z)) =
      PowerSeries.X ^ 0 * psPow 5 (PowerSeries.C (5 * (1 + zetaVal)) * zToQ5 dJ2Z - PowerSeries.C zetaVal * zToQ5 (E5Z * P2Z)) := by simp
  have h1w : PowerSeries.X * psPow 5 (PowerSeries.C (2 * zetaVal ^ 2 + zetaVal ^ 4) * zToQ5 (E5Z * P1Z) -
        PowerSeries.C (5 * (zetaVal ^ 2 + zetaVal ^ 4)) * zToQ5 dJ1Z) =
      PowerSeries.X ^ 1 * psPow 5 (PowerSeries.C (2 * zetaVal ^ 2 + zetaVal ^ 4) * zToQ5 (E5Z * P1Z) -
        PowerSeries.C (5 * (zetaVal ^ 2 + zetaVal ^ 4)) * zToQ5 dJ1Z) := by simp
  rw [dissect5_sub, dissect5_add, h0w, h1w,
    dissect5_X_pow_mul_psPow5 r 0 hr (by omega),
    dissect5_X_pow_mul_psPow5 r 1 hr (by omega),
    dissect5_X_pow_mul_psPow5 r 3 hr (by omega)]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte, Nat.zero_ne_one, OfNat.zero_ne_ofNat, add_zero, sub_zero]
    exact deltaZ_jTheta_dissect5_r0
  · simp only [Nat.one_ne_zero, OfNat.one_ne_ofNat, ↓reduceIte, zero_add, sub_zero]
    exact deltaZ_jTheta_dissect5_r1
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero]
    ext n; rw [dissect5_coeff, evalZPS_deltaZ_jTheta_coeff_Q5 (5 * n + 2), map_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]; intro heq
    have ht := tri_emod5 m; rw [heq] at ht
    have hcast : ((5 * n + 2 : ℕ) : ℤ) = 5 * (n : ℤ) + 2 := by push_cast; rfl
    rw [hcast, Int.mul_add_emod_self_left] at ht
    split_ifs at ht with h1 h2 <;> omega
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, zero_add, zero_sub]
    exact deltaZ_jTheta_dissect5_r3
  · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero]
    ext n; rw [dissect5_coeff, evalZPS_deltaZ_jTheta_coeff_Q5 (5 * n + 4), map_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg]; intro heq
    have ht := tri_emod5 m; rw [heq] at ht
    have hcast : ((5 * n + 4 : ℕ) : ℤ) = 5 * (n : ℤ) + 4 := by push_cast; rfl
    rw [hcast, Int.mul_add_emod_self_left] at ht
    split_ifs at ht with h1 h2 <;> omega
lemma eulerProd_mul_qpochPS_zeta :
    eulerProd (K := Q5) * qpochPS (zeta : Q5) * qpochPS ((zeta⁻¹ : Q5ˣ) : Q5) *
      qpochPS ((zeta ^ 2 : Q5ˣ) : Q5) * qpochPS (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5) =
    psPow 5 (eulerProd (K := Q5)) := by
  have hfac : ∀ m : ℕ, (1 - PowerSeries.X ^ m : PowerSeries Q5) *
      (1 - PowerSeries.C (zeta : Q5) * PowerSeries.X ^ m) *
      (1 - PowerSeries.C ((zeta⁻¹ : Q5ˣ) : Q5) * PowerSeries.X ^ m) *
      (1 - PowerSeries.C ((zeta ^ 2 : Q5ˣ) : Q5) * PowerSeries.X ^ m) *
      (1 - PowerSeries.C (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5) * PowerSeries.X ^ m) =
      1 - PowerSeries.X ^ (5 * m) := fun m => by
    have hz1 : (zeta : Q5) = zetaVal := rfl
    have hz4 : ((zeta⁻¹ : Q5ˣ) : Q5) = zetaVal ^ 4 := rfl
    have hz2 : ((zeta ^ 2 : Q5ˣ) : Q5) = zetaVal ^ 2 := by simp [zeta_val]
    have hz3 : (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5) = zetaVal ^ 3 := by
      have : (zeta ^ 2)⁻¹ = zeta ^ 3 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add]; exact zeta_pow5
      rw [this]; simp [zeta_val]
    rw [hz1, hz4, hz2, hz3]
    have hpoly : ∀ t : PowerSeries Q5,
        (1 - t) * (1 - PowerSeries.C zetaVal * t) * (1 - PowerSeries.C (zetaVal ^ 4) * t) *
        (1 - PowerSeries.C (zetaVal ^ 2) * t) * (1 - PowerSeries.C (zetaVal ^ 3) * t) =
        1 - t ^ 5 := fun t => by
      simp only [map_pow]
      set z : PowerSeries Q5 := PowerSeries.C zetaVal
      have h1 : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
        have := congrArg PowerSeries.C zetaVal_sum
        simp only [map_add, map_pow, map_one, map_zero] at this; exact this
      have h5 : z ^ 5 = 1 := by
        have := congrArg PowerSeries.C zetaVal_pow5
        simp only [map_pow, map_one] at this; exact this
      have h14 : (1 - z * t) * (1 - z ^ 4 * t) = 1 - (z + z ^ 4) * t + t ^ 2 := by
        linear_combination t ^ 2 * h5
      have h23 : (1 - z ^ 2 * t) * (1 - z ^ 3 * t) = 1 - (z ^ 2 + z ^ 3) * t + t ^ 2 := by
        linear_combination t ^ 2 * h5
      have hp : (1 - (z + z ^ 4) * t + t ^ 2) * (1 - (z ^ 2 + z ^ 3) * t + t ^ 2) =
          1 + t + t ^ 2 + t ^ 3 + t ^ 4 := by
        have hsum : (z + z ^ 4) + (z ^ 2 + z ^ 3) = -1 := by linear_combination h1
        have hmul : (z + z ^ 4) * (z ^ 2 + z ^ 3) = -1 := by
          linear_combination h1 + (z + z ^ 2) * h5
        linear_combination (-t - t ^ 3) * hsum + t ^ 2 * hmul
      calc (1 - t) * (1 - z * t) * (1 - z ^ 4 * t) * (1 - z ^ 2 * t) * (1 - z ^ 3 * t)
          = (1 - t) * ((1 - z * t) * (1 - z ^ 4 * t)) * ((1 - z ^ 2 * t) * (1 - z ^ 3 * t)) := by ring
        _ = (1 - t) * ((1 - (z + z ^ 4) * t + t ^ 2) * (1 - (z ^ 2 + z ^ 3) * t + t ^ 2)) := by
            rw [h14, h23]; ring
        _ = (1 - t) * (1 + t + t ^ 2 + t ^ 3 + t ^ 4) := by rw [hp]
        _ = 1 - t ^ 5 := by ring
    rw [hpoly (PowerSeries.X ^ m), ← pow_mul, mul_comm]
  ext n
  have hmul_eq : ∀ f1 g1 f2 g2 : PowerSeries Q5,
      (∀ r ≤ n, PowerSeries.coeff r f1 = PowerSeries.coeff r f2) →
      (∀ r ≤ n, PowerSeries.coeff r g1 = PowerSeries.coeff r g2) →
      ∀ r ≤ n, PowerSeries.coeff r (f1 * g1) = PowerSeries.coeff r (f2 * g2) := by
    intro f1 g1 f2 g2 hf hg r hr
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun i hi => by
      have hi' : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [hf i (by omega), hg (r - i) (by omega)]
  have hq : ∀ (a : Q5) (r : ℕ), r ≤ n →
      PowerSeries.coeff r (qpochPS a) = PowerSeries.coeff r (qpochPSFin a (n + 1)) := fun a r hr =>
    (qpochPSFin_coeff_eq_qpochPS a (by omega)).symm
  have he : ∀ r ≤ n, PowerSeries.coeff r (eulerProd (K := Q5)) = PowerSeries.coeff r (qpochPSFin (1 : Q5) (n + 1)) := fun r hr => by
    rw [← qpochPS_one]; exact hq 1 r hr
  have hLHS := hmul_eq _ _ _ _
    (hmul_eq _ _ _ _
      (hmul_eq _ _ _ _
        (hmul_eq _ _ _ _ he (hq (zeta : Q5)))
        (hq ((zeta⁻¹ : Q5ˣ) : Q5)))
      (hq ((zeta ^ 2 : Q5ˣ) : Q5)))
    (hq (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5)) n le_rfl
  rw [hLHS]
  have hprod : qpochPSFin (1 : Q5) (n + 1) * qpochPSFin (zeta : Q5) (n + 1) *
      qpochPSFin ((zeta⁻¹ : Q5ˣ) : Q5) (n + 1) * qpochPSFin ((zeta ^ 2 : Q5ˣ) : Q5) (n + 1) *
      qpochPSFin (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5) (n + 1) =
      psPow 5 (qpochPSFin (1 : Q5) (n + 1)) := by
    unfold qpochPSFin
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hps : ∀ S : Finset ℕ, psPow 5 (∏ j ∈ S, (1 - PowerSeries.C (1 : Q5) * PowerSeries.X ^ (j + 1))) =
        ∏ j ∈ S, (1 - PowerSeries.X ^ (5 * (j + 1)) : PowerSeries Q5) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp [psPow_one]
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, psPow_mul (by omega), ih,
          map_one, one_mul, psPow_sub, psPow_one (by omega), psPow_pow (by omega), psPow_X (by omega), ← pow_mul]
    rw [hps]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [map_one, one_mul]
    exact hfac (j + 1)
  rw [hprod, psPow_coeff, psPow_coeff]
  split_ifs with h5
  · exact (he (n / 5) (Nat.div_le_self n 5)).symm
  · rfl
noncomputable def AZ : PowerSeries ℤ := E5Z * P2Z * ((P1Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2
noncomputable def BZ : PowerSeries ℤ := E5Z * ((P1Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
noncomputable def CZ : PowerSeries ℤ := E5Z * ((P2Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
noncomputable def DZ : PowerSeries ℤ := E5Z * P1Z * ((P2Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2
lemma P1Z_sq_mul_AZ : P1Z ^ 2 * AZ = E5Z * P2Z := by
  unfold AZ
  have h1 : P1Z * ((P1Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := P1Z_isUnit.mul_val_inv
  calc P1Z ^ 2 * (E5Z * P2Z * (↑P1Z_isUnit.unit⁻¹) ^ 2)
      = E5Z * P2Z * (P1Z * ↑P1Z_isUnit.unit⁻¹) ^ 2 := by ring
    _ = E5Z * P2Z := by rw [h1, one_pow, mul_one]
lemma P1Z_mul_BZ : P1Z * BZ = E5Z := by
  unfold BZ
  have h1 : P1Z * ((P1Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := P1Z_isUnit.mul_val_inv
  calc P1Z * (E5Z * ↑P1Z_isUnit.unit⁻¹) = E5Z * (P1Z * ↑P1Z_isUnit.unit⁻¹) := by ring
    _ = E5Z := by rw [h1, mul_one]
lemma P2Z_mul_CZ : P2Z * CZ = E5Z := by
  unfold CZ
  have h1 : P2Z * ((P2Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := P2Z_isUnit.mul_val_inv
  calc P2Z * (E5Z * ↑P2Z_isUnit.unit⁻¹) = E5Z * (P2Z * ↑P2Z_isUnit.unit⁻¹) := by ring
    _ = E5Z := by rw [h1, mul_one]
lemma P2Z_sq_mul_DZ : P2Z ^ 2 * DZ = E5Z * P1Z := by
  unfold DZ
  have h1 : P2Z * ((P2Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := P2Z_isUnit.mul_val_inv
  calc P2Z ^ 2 * (E5Z * P1Z * (↑P2Z_isUnit.unit⁻¹) ^ 2)
      = E5Z * P1Z * (P2Z * ↑P2Z_isUnit.unit⁻¹) ^ 2 := by ring
    _ = E5Z * P1Z := by rw [h1, one_pow, mul_one]

section WithPrem
variable [Fact Prem]

private lemma E5Z_mul_P1Z_mul_P2Z : E5Z * P1Z * P2Z = eulerProd (K := ℤ) :=
  (Fact.out : Prem).1

private lemma eulerProd_dissect5 :
    P1Z * dissect5 0 (eulerProd (K := ℤ)) = E5Z * P2Z ∧
    dissect5 1 (eulerProd (K := ℤ)) = -E5Z ∧
    P2Z * dissect5 2 (eulerProd (K := ℤ)) = -(E5Z * P1Z) ∧
    dissect5 3 (eulerProd (K := ℤ)) = 0 ∧
    dissect5 4 (eulerProd (K := ℤ)) = 0 :=
  (Fact.out : Prem).2

theorem garvan_crank_dissect5_direct :
    qpochPS (zeta : Q5) * qpochPS ((zeta⁻¹ : Q5ˣ) : Q5) *
      (psPow 5 (zToQ5 AZ) +
       PowerSeries.X * psPow 5 (PowerSeries.C (zetaVal + zetaVal ^ 4 - 1) * zToQ5 BZ) +
       PowerSeries.X ^ 2 * psPow 5 (PowerSeries.C (zetaVal ^ 2 + zetaVal ^ 3) * zToQ5 CZ) -
       PowerSeries.X ^ 3 * psPow 5 (PowerSeries.C (zetaVal + zetaVal ^ 4) * zToQ5 DZ)) =
    eulerProd (K := Q5) := by
  let G : PowerSeries Q5 :=
    psPow 5 (zToQ5 AZ) +
    PowerSeries.X * psPow 5 (PowerSeries.C (zetaVal + zetaVal ^ 4 - 1) * zToQ5 BZ) +
    PowerSeries.X ^ 2 * psPow 5 (PowerSeries.C (zetaVal ^ 2 + zetaVal ^ 3) * zToQ5 CZ) -
    PowerSeries.X ^ 3 * psPow 5 (PowerSeries.C (zetaVal + zetaVal ^ 4) * zToQ5 DZ)
  have hJ2 : evalZPS (zeta ^ 2) 0 (jTheta (K := Q5)) =
      (1 - PowerSeries.C (zetaVal ^ 2)) * eulerProd (K := Q5) *
        qpochPS ((zeta ^ 2 : Q5ˣ) : Q5) * qpochPS (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5) := by
    have hjtp := jacobi_triple_product (1 : Q5ˣ) (K := Q5)
    rw [scaleZ_one] at hjtp
    rw [← hjtp, evalZPS_mul (zeta ^ 2) 0 (embedPS_minSlope_zero _) (JProd_minSlope_zero 1),
      evalZPS_embedPS, evalZPS_zero_JProd (zeta ^ 2)]
    have hz2 : ((zeta ^ 2 : Q5ˣ) : Q5) = zetaVal ^ 2 := by simp [zeta_val]
    rw [hz2]; ring
  have hE_dis : eulerProd (K := Q5) =
      psPow 5 (zToQ5 (dissect5 0 (eulerProd (K := ℤ)))) -
      PowerSeries.X * psPow 5 (zToQ5 E5Z) +
      PowerSeries.X ^ 2 * psPow 5 (zToQ5 (dissect5 2 (eulerProd (K := ℤ)))) := by
    have hd := eulerProd_dissect5
    have hps0 : psPow 5 (0 : PowerSeries ℤ) = 0 := by ext n; simp [psPow_coeff]
    rw [← zToQ5_eulerProd]
    conv_lhs => rw [dissect5_decomp (eulerProd (K := ℤ))]
    rw [hd.2.1, hd.2.2.2.1, hd.2.2.2.2, hps0]
    simp only [map_add, map_neg, map_mul, map_pow, zToQ5_X, zToQ5_psPow, psPow_neg, mul_zero, add_zero]
    ring
  have hJ2_dis := jTheta_dissect5 (zeta ^ 2) (by rw [← pow_mul, mul_comm, pow_mul, zeta_pow5, one_pow])
  have hz2_pow : ((zeta ^ 2 : Q5ˣ) : Q5) = zetaVal ^ 2 := by simp [zeta_val]
  have hz2_fac : ((zeta ^ 2 : Q5ˣ) : Q5) ^ 2 - ((zeta ^ 2 : Q5ˣ) : Q5) ^ 4 =
      (1 - zetaVal ^ 2) * (zetaVal + zetaVal ^ 4) := by
    rw [hz2_pow]
    have h8 : zetaVal ^ 8 = zetaVal ^ 3 := by
      calc zetaVal ^ 8 = zetaVal ^ 5 * zetaVal ^ 3 := by ring
        _ = zetaVal ^ 3 := by rw [zetaVal_pow5, one_mul]
    rw [show (zetaVal ^ 2) ^ 2 = zetaVal ^ 4 by ring, show (zetaVal ^ 2) ^ 4 = zetaVal ^ 8 by ring, h8]
    linear_combination zetaVal * zetaVal_pow5
  rw [hz2_fac, hz2_pow, map_mul] at hJ2_dis
  have hE5_fac : psPow 5 (eulerProd (K := Q5)) = psPow 5 (zToQ5 (E5Z * P1Z * P2Z)) := by
    rw [E5Z_mul_P1Z_mul_P2Z, zToQ5_eulerProd]
  have hprod_eq : eulerProd (K := Q5) * evalZPS (zeta ^ 2) 0 (jTheta (K := Q5)) =
      (1 - PowerSeries.C (zetaVal ^ 2)) * psPow 5 (eulerProd (K := Q5)) * G := by
    dsimp only [G]
    rw [hE5_fac, hE_dis, hJ2_dis]
    have hE0 := eulerProd_dissect5.1
    have hE2 := eulerProd_dissect5.2.2.1
    have hE0_eq : dissect5 0 (eulerProd (K := ℤ)) = P1Z * AZ := by
      apply P1Z_isUnit.mul_left_cancel; rw [hE0, ← mul_assoc, ← sq, P1Z_sq_mul_AZ]
    have hE2_eq : dissect5 2 (eulerProd (K := ℤ)) = -(P2Z * DZ) := by
      apply P2Z_isUnit.mul_left_cancel; rw [hE2, mul_neg, ← mul_assoc, ← sq, P2Z_sq_mul_DZ]
    have hB_eq : P1Z * BZ = E5Z := P1Z_mul_BZ
    have hC_eq : P2Z * CZ = E5Z := P2Z_mul_CZ
    have hz_id : zetaVal ^ 2 + zetaVal ^ 3 = -(1 + zetaVal + zetaVal ^ 4) := by linear_combination zetaVal_sum
    have hrel0 : E5Z * P1Z * P2Z * AZ = dissect5 0 (eulerProd (K := ℤ)) * (E5Z * P2Z) := by rw [hE0_eq]; ring
    have hrel1a : E5Z * P1Z * P2Z * BZ = dissect5 0 (eulerProd (K := ℤ)) * (E5Z * P1Z) := by
      calc E5Z * P1Z * P2Z * BZ = (E5Z * P2Z) * (P1Z * BZ) := by ring
        _ = (P1Z * dissect5 0 (eulerProd (K := ℤ))) * E5Z := by rw [← hE0, hB_eq]
        _ = dissect5 0 (eulerProd (K := ℤ)) * (E5Z * P1Z) := by ring
    have hrel1b : E5Z * P1Z * P2Z * BZ = E5Z * (E5Z * P2Z) := by
      calc E5Z * P1Z * P2Z * BZ = E5Z * (P1Z * BZ) * P2Z := by ring
        _ = E5Z * (E5Z * P2Z) := by rw [hB_eq]; ring
    have hrel2a : E5Z * P1Z * P2Z * CZ = E5Z * (E5Z * P1Z) := by
      calc E5Z * P1Z * P2Z * CZ = E5Z * P1Z * (P2Z * CZ) := by ring
        _ = E5Z * (E5Z * P1Z) := by rw [hC_eq]; ring
    have hrel2b : E5Z * P1Z * P2Z * CZ = -(dissect5 2 (eulerProd (K := ℤ)) * (E5Z * P2Z)) := by
      calc E5Z * P1Z * P2Z * CZ = E5Z * P1Z * E5Z := by rw [mul_assoc (E5Z * P1Z), hC_eq]
        _ = -(P2Z * dissect5 2 (eulerProd (K := ℤ))) * E5Z := by rw [hE2]; ring
        _ = -(dissect5 2 (eulerProd (K := ℤ)) * (E5Z * P2Z)) := by ring
    have hrel3 : E5Z * P1Z * P2Z * DZ = -(dissect5 2 (eulerProd (K := ℤ)) * (E5Z * P1Z)) := by rw [hE2_eq]; ring
    have hmap : ∀ f g : PowerSeries ℤ, f = g → psPow 5 (zToQ5 f) = psPow 5 (zToQ5 g) := fun _ _ h => by rw [h]
    have hm0 := hmap _ _ hrel0; have hm1a := hmap _ _ hrel1a; have hm1b := hmap _ _ hrel1b
    have hm2a := hmap _ _ hrel2a; have hm2b := hmap _ _ hrel2b; have hm3 := hmap _ _ hrel3
    have h05 : (0 : ℕ) < 5 := by omega
    rw [hz_id]
    simp only [psPow_mul h05, psPow_neg, psPow_C h05, map_mul, map_neg] at hm0 hm1a hm1b hm2a hm2b hm3 ⊢
    have h1m : 1 - PowerSeries.C (zetaVal ^ 2) = PowerSeries.C (1 - zetaVal ^ 2) := by simp
    have hC_m1 : PowerSeries.C (zetaVal + zetaVal ^ 4 - 1) = PowerSeries.C (zetaVal + zetaVal ^ 4) - 1 := by simp
    have hC_n1 : PowerSeries.C (1 + zetaVal + zetaVal ^ 4) = 1 + PowerSeries.C (zetaVal + zetaVal ^ 4) := by
      rw [show 1 + zetaVal + zetaVal ^ 4 = 1 + (zetaVal + zetaVal ^ 4) by ring, map_add, map_one]
    rw [h1m, hC_m1, hC_n1]
    linear_combination
      PowerSeries.C (1 - zetaVal ^ 2) * (-hm0) +
      PowerSeries.C (1 - zetaVal ^ 2) * PowerSeries.X * (PowerSeries.C (zetaVal + zetaVal ^ 4) * (-hm1a) + hm1b) +
      PowerSeries.C (1 - zetaVal ^ 2) * PowerSeries.X ^ 2 * (PowerSeries.C (zetaVal + zetaVal ^ 4) * hm2a + hm2b) +
      PowerSeries.C (1 - zetaVal ^ 2) * PowerSeries.X ^ 3 * PowerSeries.C (zetaVal + zetaVal ^ 4) * hm3
  have hkey : ((1 - PowerSeries.C (zetaVal ^ 2)) * eulerProd (K := Q5) *
        qpochPS ((zeta ^ 2 : Q5ˣ) : Q5) * qpochPS (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5)) *
      (qpochPS (zeta : Q5) * qpochPS ((zeta⁻¹ : Q5ˣ) : Q5) * G) =
      ((1 - PowerSeries.C (zetaVal ^ 2)) * eulerProd (K := Q5) *
        qpochPS ((zeta ^ 2 : Q5ˣ) : Q5) * qpochPS (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5)) *
      eulerProd (K := Q5) := by
    calc ((1 - PowerSeries.C (zetaVal ^ 2)) * eulerProd (K := Q5) *
            qpochPS ((zeta ^ 2 : Q5ˣ) : Q5) * qpochPS (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5)) *
          (qpochPS (zeta : Q5) * qpochPS ((zeta⁻¹ : Q5ˣ) : Q5) * G)
        = (1 - PowerSeries.C (zetaVal ^ 2)) *
            (eulerProd (K := Q5) * qpochPS (zeta : Q5) * qpochPS ((zeta⁻¹ : Q5ˣ) : Q5) *
              qpochPS ((zeta ^ 2 : Q5ˣ) : Q5) * qpochPS (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5)) * G := by ring
      _ = (1 - PowerSeries.C (zetaVal ^ 2)) * psPow 5 (eulerProd (K := Q5)) * G := by rw [← eulerProd_mul_qpochPS_zeta]
      _ = eulerProd (K := Q5) * evalZPS (zeta ^ 2) 0 (jTheta (K := Q5)) := hprod_eq.symm
      _ = ((1 - PowerSeries.C (zetaVal ^ 2)) * eulerProd (K := Q5) *
            qpochPS ((zeta ^ 2 : Q5ˣ) : Q5) * qpochPS (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5)) *
          eulerProd (K := Q5) := by rw [hJ2]; ring
  have hu1 : IsUnit (1 - PowerSeries.C (zetaVal ^ 2) : PowerSeries Q5) := by
    rw [show (1 - PowerSeries.C (zetaVal ^ 2) : PowerSeries Q5) = PowerSeries.C (1 - zetaVal ^ 2) by simp]
    exact one_sub_zeta2_isUnit.map PowerSeries.C
  have hu2 : IsUnit (eulerProd (K := Q5)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [eulerProd_constantCoeff]; exact isUnit_one)
  have hu3 : IsUnit (qpochPS ((zeta ^ 2 : Q5ˣ) : Q5)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [qpochPS_constantCoeff]; exact isUnit_one)
  have hu4 : IsUnit (qpochPS (((zeta ^ 2)⁻¹ : Q5ˣ) : Q5)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [qpochPS_constantCoeff]; exact isUnit_one)
  exact (((hu1.mul hu2).mul hu3).mul hu4).mul_left_cancel hkey


end WithPrem

theorem lambert_dissect5_and_mao :
    P2Z ^ 3 * (L1Z - 3 * L2Z) = PowerSeries.X * E5Z ^ 2 * P1Z ^ 2 ∧
    P1Z ^ 3 * (3 * L1Z + L2Z + 1) = E5Z ^ 2 * P2Z ^ 2 ∧
    lambertPS ((zeta⁻¹ : Q5ˣ) : Q5) - lambertPS (zeta : Q5) =
      psPow 5 (-(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 L1Z +
          PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 L2Z)) -
      PowerSeries.X * psPow 5 (PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 (E5Z * AZ)) -
      PowerSeries.X ^ 2 * psPow 5 (PowerSeries.C ((zetaVal - zetaVal ^ 4) + (zetaVal ^ 2 - zetaVal ^ 3)) * zToQ5 (E5Z * BZ)) -
      PowerSeries.X ^ 3 * psPow 5 (PowerSeries.C ((zetaVal - zetaVal ^ 4) - (zetaVal ^ 2 - zetaVal ^ 3)) * zToQ5 (E5Z * CZ)) -
      PowerSeries.X ^ 4 * psPow 5 (PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 (E5Z * DZ)) := by
  let L := lambertPS ((zeta⁻¹ : Q5ˣ) : Q5) - lambertPS (zeta : Q5)
  have hL_anti : ∀ r : ℕ, ∃ a b : PowerSeries ℤ,
      dissect5 r L = PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 a +
        PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 b := fun r => by
    have hlam := lambertPS_coeff_divSum
    let a : PowerSeries ℤ := PowerSeries.mk fun n =>
      (((Finset.Icc 1 (5 * n + r)).filter (fun k => k ∣ 5 * n + r ∧ k % 5 = 4)).card : ℤ) -
      (((Finset.Icc 1 (5 * n + r)).filter (fun k => k ∣ 5 * n + r ∧ k % 5 = 1)).card : ℤ)
    let b : PowerSeries ℤ := PowerSeries.mk fun n =>
      (((Finset.Icc 1 (5 * n + r)).filter (fun k => k ∣ 5 * n + r ∧ k % 5 = 3)).card : ℤ) -
      (((Finset.Icc 1 (5 * n + r)).filter (fun k => k ∣ 5 * n + r ∧ k % 5 = 2)).card : ℤ)
    refine ⟨a, b, ?_⟩
    ext n
    rw [dissect5_coeff, map_sub, hlam _ (5 * n + r), hlam _ (5 * n + r), ← Finset.sum_sub_distrib,
      map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, zToQ5_coeff, zToQ5_coeff]
    have hpow_mod5 : ∀ k : ℕ, (zeta : Q5) ^ k = zetaVal ^ (k % 5) := fun k => by
      rw [zeta_val, ← Nat.div_add_mod k 5, pow_add, pow_mul, zetaVal_pow5, one_pow, one_mul, Nat.div_add_mod]
    have hinv_mod5 : ∀ k : ℕ, ((zeta⁻¹ : Q5ˣ) : Q5) ^ k = zetaVal ^ ((4 * (k % 5)) % 5) := fun k => by
      rw [zeta_inv_val, ← pow_mul]
      have h1 := hpow_mod5 (4 * k); rw [zeta_val] at h1; rw [h1]
      congr 1; omega
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.Icc 1 (5 * n + r)).filter (fun k => k ∣ 5 * n + r))
      (t := ({0, 1, 2, 3, 4} : Finset ℕ))
      (g := fun k => k % 5) (fun k _ => by have := Nat.mod_lt k (by omega : 0 < 5); simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (f := fun k => ((zeta⁻¹ : Q5ˣ) : Q5) ^ k - (zeta : Q5) ^ k)
    rw [← hfib]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      not_false_eq_true, or_self, Nat.reduceEqDiff]
    have hconst : ∀ rem : ℕ, rem < 5 →
        ∑ k ∈ ((Finset.Icc 1 (5 * n + r)).filter (fun k => k ∣ 5 * n + r)).filter (fun k => k % 5 = rem),
          (((zeta⁻¹ : Q5ˣ) : Q5) ^ k - (zeta : Q5) ^ k) =
        ∑ _k ∈ (Finset.Icc 1 (5 * n + r)).filter (fun k => k ∣ 5 * n + r ∧ k % 5 = rem),
          (zetaVal ^ ((4 * rem) % 5) - zetaVal ^ rem) := fun rem _ => by
      rw [Finset.filter_filter]
      refine Finset.sum_congr rfl fun k hk => by
        rw [hinv_mod5 k, hpow_mod5 k, (Finset.mem_filter.1 hk).2.2]
    rw [hconst 0 (by omega), hconst 1 (by omega), hconst 2 (by omega), hconst 3 (by omega), hconst 4 (by omega)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, Nat.zero_mod, pow_zero, sub_self, zero_add]
    dsimp only [a, b]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    push_cast; norm_num; ring
  obtain ⟨a1, b1, hL1⟩ := hL_anti 1
  obtain ⟨a2, b2, hL2⟩ := hL_anti 2
  obtain ⟨a3, b3, hL3⟩ := hL_anti 3
  obtain ⟨a4, b4, hL4⟩ := hL_anti 4
  have hL0 : dissect5 0 L = PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 (-L1Z) +
      PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 (-L2Z) := by
    rw [dissect5_zero_lambert_sub]; simp only [map_neg]; ring
  let inv5 : Q5 := algebraMap ℚ Q5 (1 / 5)
  have h5_inv5 : (5 : Q5) * inv5 = 1 := by
    dsimp only [inv5]
    rw [show (5 : Q5) = algebraMap ℚ Q5 5 from (map_ofNat (algebraMap ℚ Q5) 5).symm, ← map_mul]; norm_num
  have hJL : evalZPS zeta 0 (jTheta (K := Q5)) * L =
      evalZPS zeta 0 (deltaZ (jTheta (K := Q5))) +
        PowerSeries.C (zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))) *
          evalZPS zeta 0 (jTheta (K := Q5)) := by
    have h := J_mul_L_eq zeta
    have hu : IsUnit (1 - PowerSeries.C (zetaVal : Q5) : PowerSeries Q5) := by
      rw [show (1 - PowerSeries.C (zetaVal : Q5) : PowerSeries Q5) = PowerSeries.C (1 - zetaVal) by simp]
      exact one_sub_zeta_isUnit.map PowerSeries.C
    apply hu.mul_left_cancel
    have hinv : (1 - PowerSeries.C zetaVal) * PowerSeries.C (zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))) =
        PowerSeries.C zetaVal := by
      rw [show (1 - PowerSeries.C zetaVal : PowerSeries Q5) = PowerSeries.C (1 - zetaVal) by simp, ← map_mul]
      congr 1
      calc (1 - zetaVal) * (zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3)))
          = zetaVal * ((1 - zetaVal) * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3) * inv5) := by ring
        _ = zetaVal * (5 * inv5) := by rw [one_sub_zeta_mul_inv]
        _ = zetaVal := by rw [h5_inv5, mul_one]
    dsimp only [L]; rw [zeta_val] at h ⊢
    rw [← mul_assoc, ← h, mul_add, ← mul_assoc, hinv]
  let J1 := E5Z * P1Z
  let J2 := E5Z * P2Z
  have hJ_dis : ∀ r < 5, dissect5 r (evalZPS zeta 0 (jTheta (K := Q5))) =
      if r = 0 then PowerSeries.C (1 - zetaVal) * zToQ5 J2
      else if r = 1 then PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 4) * zToQ5 J1
      else 0 := fun r hr => by
    rw [jTheta_dissect5 zeta zeta_pow5, dissect5_add, dissect5_C_mul, mul_assoc,
      show PowerSeries.X * (PowerSeries.C ((zeta : Q5) ^ 2 - (zeta : Q5) ^ 4) * psPow 5 (zToQ5 (E5Z * P1Z))) =
        PowerSeries.C ((zeta : Q5) ^ 2 - (zeta : Q5) ^ 4) * (PowerSeries.X ^ 1 * psPow 5 (zToQ5 (E5Z * P1Z))) by ring,
      dissect5_C_mul,
      show psPow 5 (zToQ5 (E5Z * P2Z)) = PowerSeries.X ^ 0 * psPow 5 (zToQ5 (E5Z * P2Z)) by simp,
      dissect5_X_pow_mul_psPow5 r 0 hr (by omega),
      dissect5_X_pow_mul_psPow5 r 1 hr (by omega)]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [zeta_val, J1, J2]
  have hdJ_dis : ∀ r < 5, dissect5 r (evalZPS zeta 0 (deltaZ (jTheta (K := Q5)))) =
      if r = 0 then PowerSeries.C (5 * (1 + zetaVal)) * zToQ5 dJ2Z - PowerSeries.C zetaVal * zToQ5 J2
      else if r = 1 then PowerSeries.C (2 * zetaVal ^ 2 + zetaVal ^ 4) * zToQ5 J1 -
        PowerSeries.C (5 * (zetaVal ^ 2 + zetaVal ^ 4)) * zToQ5 dJ1Z
      else if r = 3 then -(PowerSeries.C (5 * zetaVal ^ 3) * zToQ5 (E5Z ^ 3))
      else 0 := fun r hr => by
    have h0w : psPow 5 (PowerSeries.C (5 * (1 + zetaVal)) * zToQ5 dJ2Z - PowerSeries.C zetaVal * zToQ5 (E5Z * P2Z)) =
        PowerSeries.X ^ 0 * psPow 5 (PowerSeries.C (5 * (1 + zetaVal)) * zToQ5 dJ2Z - PowerSeries.C zetaVal * zToQ5 (E5Z * P2Z)) := by simp
    have h1w : PowerSeries.X * psPow 5 (PowerSeries.C (2 * zetaVal ^ 2 + zetaVal ^ 4) * zToQ5 (E5Z * P1Z) -
          PowerSeries.C (5 * (zetaVal ^ 2 + zetaVal ^ 4)) * zToQ5 dJ1Z) =
        PowerSeries.X ^ 1 * psPow 5 (PowerSeries.C (2 * zetaVal ^ 2 + zetaVal ^ 4) * zToQ5 (E5Z * P1Z) -
          PowerSeries.C (5 * (zetaVal ^ 2 + zetaVal ^ 4)) * zToQ5 dJ1Z) := by simp
    rw [deltaZ_jTheta_dissect5, dissect5_sub, dissect5_add, h0w, h1w,
      dissect5_X_pow_mul_psPow5 r 0 hr (by omega),
      dissect5_X_pow_mul_psPow5 r 1 hr (by omega),
      dissect5_X_pow_mul_psPow5 r 3 hr (by omega)]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [J1, J2]
  have hq5_u0E1 : (1 - zetaVal) * (zetaVal - zetaVal ^ 4) = 2 * (1 + zetaVal) + zetaVal ^ 3 := by
    linear_combination zetaVal_pow5 - zetaVal_sum
  have hq5_u0E2 : (1 - zetaVal) * (zetaVal ^ 2 - zetaVal ^ 3) = -(1 + zetaVal) - 3 * zetaVal ^ 3 := by
    linear_combination zetaVal_sum
  have hq5_u1E1 : (zetaVal ^ 2 - zetaVal ^ 4) * (zetaVal - zetaVal ^ 4) = -(1 + zetaVal) + 2 * zetaVal ^ 3 := by
    linear_combination (zetaVal ^ 3 - zetaVal - 1) * zetaVal_pow5
  have hq5_u1E2 : (zetaVal ^ 2 - zetaVal ^ 4) * (zetaVal ^ 2 - zetaVal ^ 3) = -2 * (1 + zetaVal) - zetaVal ^ 3 := by
    linear_combination (zetaVal ^ 2 - zetaVal - 1) * zetaVal_pow5 + zetaVal_sum
  have hq5_rhs0 : (zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))) * (1 - zetaVal) = zetaVal := by
    calc _ = zetaVal * ((1 - zetaVal) * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3) * inv5) := by ring
      _ = zetaVal * (5 * inv5) := by rw [one_sub_zeta_mul_inv]
      _ = zetaVal := by rw [h5_inv5, mul_one]
  have hq5_rhs1 : (2 * zetaVal ^ 2 + zetaVal ^ 4) +
      (zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))) * (zetaVal ^ 2 - zetaVal ^ 4) =
      -2 * (1 + zetaVal) - zetaVal ^ 3 := by
    have hfac : (1 - zetaVal) * (zetaVal ^ 2 * (1 + zetaVal)) = zetaVal ^ 2 - zetaVal ^ 4 := by ring
    have hinv : (zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))) * (zetaVal ^ 2 - zetaVal ^ 4) =
        zetaVal ^ 3 * (1 + zetaVal) := by
      rw [← hfac]; calc _ = ((zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))) * (1 - zetaVal)) * (zetaVal ^ 2 * (1 + zetaVal)) := by ring
        _ = zetaVal * (zetaVal ^ 2 * (1 + zetaVal)) := by rw [hq5_rhs0]
        _ = zetaVal ^ 3 * (1 + zetaVal) := by ring
    rw [hinv]; linear_combination 2 * zetaVal_sum
  have hq5_z2z4 : zetaVal ^ 2 + zetaVal ^ 4 = -(1 + zetaVal) - zetaVal ^ 3 := by
    linear_combination zetaVal_sum
  have hextract : ∀ (ar br ap bp rhs0 rhs3 : PowerSeries ℤ),
      PowerSeries.C (1 - zetaVal) * zToQ5 J2 * (PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 ar + PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 br) +
      PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 4) * zToQ5 J1 * (PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 ap + PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 bp) =
      PowerSeries.C (1 + zetaVal) * zToQ5 rhs0 + PowerSeries.C (zetaVal ^ 3) * zToQ5 rhs3 →
      J2 * (2 * ar - br) - J1 * (ap + 2 * bp) = rhs0 ∧ J2 * (ar - 3 * br) + J1 * (2 * ap - bp) = rhs3 := by
    intro ar br ap bp rhs0 rhs3 h
    have h0 : PowerSeries.C (1 + zetaVal) * zToQ5 (J2 * (2 * ar - br) - J1 * (ap + 2 * bp) - rhs0) +
        PowerSeries.C (zetaVal ^ 3) * zToQ5 (J2 * (ar - 3 * br) + J1 * (2 * ap - bp) - rhs3) = 0 := by
      have hC1 : PowerSeries.C (1 - zetaVal) * PowerSeries.C (zetaVal - zetaVal ^ 4) =
          2 * PowerSeries.C (1 + zetaVal) + PowerSeries.C (zetaVal ^ 3) := by
        rw [← map_mul, hq5_u0E1, map_add, map_mul, map_ofNat]
      have hC2 : PowerSeries.C (1 - zetaVal) * PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) =
          -PowerSeries.C (1 + zetaVal) - 3 * PowerSeries.C (zetaVal ^ 3) := by
        rw [← map_mul, hq5_u0E2, map_sub, map_neg, map_mul, map_ofNat]
      have hC3 : PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 4) * PowerSeries.C (zetaVal - zetaVal ^ 4) =
          -PowerSeries.C (1 + zetaVal) + 2 * PowerSeries.C (zetaVal ^ 3) := by
        rw [← map_mul, hq5_u1E1, map_add, map_neg, map_mul, map_ofNat]
      have hC4 : PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 4) * PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) =
          -2 * PowerSeries.C (1 + zetaVal) - PowerSeries.C (zetaVal ^ 3) := by
        rw [← map_mul, hq5_u1E2, map_sub, map_mul, map_neg, map_ofNat]
      simp only [map_sub, map_add, map_mul, map_ofNat] at h hC1 hC2 hC3 hC4 ⊢
      linear_combination h + zToQ5 J2 * zToQ5 ar * (-hC1) + zToQ5 J2 * zToQ5 br * (-hC2) +
        zToQ5 J1 * zToQ5 ap * (-hC3) + zToQ5 J1 * zToQ5 bp * (-hC4)
    obtain ⟨h1, h2⟩ := Q5_psZ_c0_c3_indep _ _ h0
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩
  have heq0 : J2 * (-2 * L1Z + L2Z) - J1 * (PowerSeries.X * a4 + 2 * (PowerSeries.X * b4)) = -5 * (J2 * L2Z) ∧
      J2 * (-L1Z + 3 * L2Z) + J1 * (2 * (PowerSeries.X * a4) - PowerSeries.X * b4) = 0 := by
    have h := congrArg (dissect5 0) hJL
    rw [dissect5_mul _ _ 0 (by omega), dissect5_add, dissect5_C_mul] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, OfNat.ofNat_ne_zero, one_ne_zero,
      not_false_eq_true, or_self, Nat.reduceEqDiff, Nat.reduceSub,
      hJ_dis 0 (by omega), hJ_dis 1 (by omega), hJ_dis 2 (by omega), hJ_dis 3 (by omega), hJ_dis 4 (by omega),
      hdJ_dis 0 (by omega), ↓reduceIte, zero_mul, add_zero, hL0, hL4] at h
    have hex0 := hextract (-L1Z) (-L2Z) (PowerSeries.X * a4) (PowerSeries.X * b4) (-5 * (J2 * L2Z)) 0 (by
      have hd2 : dJ2Z = -(J2 * L2Z) := dJ2Z_eq
      have hC0 : PowerSeries.C (zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))) *
          PowerSeries.C (1 - zetaVal) = PowerSeries.C zetaVal := by rw [← map_mul, hq5_rhs0]
      rw [hd2] at h
      simp only [map_neg, map_mul, map_ofNat, map_zero, mul_zero, add_zero, zToQ5_X] at h hC0 ⊢
      linear_combination h + zToQ5 J2 * hC0)
    exact ⟨by linear_combination hex0.1, by linear_combination hex0.2⟩
  have heq1 : J2 * (2 * a1 - b1) - J1 * (-L1Z + 2 * (-L2Z)) = -2 * J1 - 5 * (J1 * L1Z) ∧
      J2 * (a1 - 3 * b1) + J1 * (2 * (-L1Z) - (-L2Z)) = -J1 - 5 * (J1 * L1Z) := by
    have h := congrArg (dissect5 1) hJL
    rw [dissect5_mul _ _ 1 (by omega), dissect5_add, dissect5_C_mul] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show Finset.Icc 2 4 = {2, 3, 4} by decide, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, OfNat.ofNat_ne_zero, one_ne_zero,
      not_false_eq_true, or_self, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
      hJ_dis 0 (by omega), hJ_dis 1 (by omega), hJ_dis 2 (by omega), hJ_dis 3 (by omega), hJ_dis 4 (by omega),
      hdJ_dis 1 (by omega), ↓reduceIte, zero_mul, mul_zero, add_zero, hL0, hL1] at h
    refine hextract a1 b1 (-L1Z) (-L2Z) (-2 * J1 - 5 * (J1 * L1Z)) (-J1 - 5 * (J1 * L1Z)) ?_
    have hd1 : dJ1Z = -(J1 * L1Z) := dJ1Z_eq
    have hC1 : PowerSeries.C (2 * zetaVal ^ 2 + zetaVal ^ 4) +
        PowerSeries.C (zetaVal * (inv5 * (4 + 3 * zetaVal + 2 * zetaVal ^ 2 + zetaVal ^ 3))) *
          PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 4) =
        -2 * PowerSeries.C (1 + zetaVal) - PowerSeries.C (zetaVal ^ 3) := by
      rw [← map_mul, ← map_add, hq5_rhs1, map_sub, map_mul, map_neg, map_ofNat]
    have hC2 : PowerSeries.C (5 * (zetaVal ^ 2 + zetaVal ^ 4)) =
        -5 * PowerSeries.C (1 + zetaVal) - 5 * PowerSeries.C (zetaVal ^ 3) := by
      rw [hq5_z2z4]; simp only [map_mul, map_sub, map_neg, map_ofNat]; ring
    rw [hd1] at h
    simp only [map_sub, map_neg, map_mul, map_ofNat] at h hC1 hC2 ⊢
    linear_combination h + zToQ5 J1 * hC1 + zToQ5 J1 * zToQ5 L1Z * hC2
  have heq2 : J2 * (2 * a2 - b2) - J1 * (a1 + 2 * b1) = 0 ∧
      J2 * (a2 - 3 * b2) + J1 * (2 * a1 - b1) = 0 := by
    have h := congrArg (dissect5 2) hJL
    rw [dissect5_mul _ _ 2 (by omega), dissect5_add, dissect5_C_mul] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_insert,
      Finset.mem_singleton, Finset.sum_singleton, OfNat.ofNat_ne_zero, one_ne_zero,
      not_false_eq_true, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
      hJ_dis 0 (by omega), hJ_dis 1 (by omega), hJ_dis 2 (by omega), hJ_dis 3 (by omega), hJ_dis 4 (by omega),
      hdJ_dis 2 (by omega), ↓reduceIte, zero_mul, mul_zero, add_zero, hL1, hL2] at h
    refine hextract a2 b2 a1 b1 0 0 ?_
    simp only [map_zero, mul_zero, add_zero]; exact h
  have heq3 : J2 * (2 * a3 - b3) - J1 * (a2 + 2 * b2) = 0 ∧
      J2 * (a3 - 3 * b3) + J1 * (2 * a2 - b2) = -(5 * E5Z ^ 3) := by
    have h := congrArg (dissect5 3) hJL
    rw [dissect5_mul _ _ 3 (by omega), dissect5_add, dissect5_C_mul] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show Finset.Icc 4 4 = {4} by decide, Finset.sum_singleton, OfNat.ofNat_ne_zero, one_ne_zero,
      Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
      hJ_dis 0 (by omega), hJ_dis 1 (by omega), hJ_dis 2 (by omega), hJ_dis 3 (by omega), hJ_dis 4 (by omega),
      hdJ_dis 3 (by omega), ↓reduceIte, zero_mul, mul_zero, add_zero, hL2, hL3] at h
    refine hextract a3 b3 a2 b2 0 (-(5 * E5Z ^ 3)) ?_
    simp only [map_zero, mul_zero, zero_add, map_neg, map_mul, map_ofNat] at h ⊢
    linear_combination h
  have heq4 : J2 * (2 * a4 - b4) - J1 * (a3 + 2 * b3) = 0 ∧
      J2 * (a4 - 3 * b4) + J1 * (2 * a3 - b3) = 0 := by
    have h := congrArg (dissect5 4) hJL
    rw [dissect5_mul _ _ 4 (by omega), dissect5_add, dissect5_C_mul] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show Finset.Icc 5 4 = ∅ by decide, Finset.sum_empty, OfNat.ofNat_ne_zero, one_ne_zero,
      Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
      hJ_dis 0 (by omega), hJ_dis 1 (by omega), hJ_dis 2 (by omega), hJ_dis 3 (by omega), hJ_dis 4 (by omega),
      hdJ_dis 4 (by omega), ↓reduceIte, zero_mul, mul_zero, add_zero, hL3, hL4] at h
    refine hextract a4 b4 a3 b3 0 0 ?_
    simp only [map_zero, mul_zero, add_zero]; exact h
  have hJ1u : IsUnit J1 := E5Z_isUnit.mul P1Z_isUnit
  have hJ2u : IsUnit J2 := E5Z_isUnit.mul P2Z_isUnit
  have h5nz : (5 : ℤ) ≠ 0 := by norm_num
  have hX_cancel : ∀ f : PowerSeries ℤ, PowerSeries.X * f = 0 → f = 0 := fun f hf => by
    ext n; have h := congrArg (PowerSeries.coeff (n + 1)) hf
    rw [show PowerSeries.X * f = PowerSeries.X ^ 1 * f by simp, PowerSeries.coeff_X_pow_mul',
      if_pos (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, map_zero] at h
    rw [map_zero]; exact h
  have ha4 : a4 = 0 := by
    have h0 : PowerSeries.C (5 : ℤ) * (J1 * (PowerSeries.X * a4)) = PowerSeries.C (5 : ℤ) * 0 := by
      simp only [map_ofNat, mul_zero]; linear_combination 2 * heq0.2 - heq0.1
    have h1 := psZ_nsmul_cancel h5nz h0
    rw [← mul_zero J1] at h1
    exact hX_cancel a4 (hJ1u.mul_left_cancel h1)
  have hb1 : b1 = 0 := by
    have h0 : PowerSeries.C (5 : ℤ) * (J2 * b1) = PowerSeries.C (5 : ℤ) * 0 := by
      simp only [map_ofNat, mul_zero]; linear_combination heq1.1 - 2 * heq1.2
    have h1 := psZ_nsmul_cancel h5nz h0
    rw [← mul_zero J2] at h1
    exact hJ2u.mul_left_cancel h1
  have ha2_eq_b2 : a2 = b2 := by
    have h0 : PowerSeries.C (5 : ℤ) * (J2 * (a2 - b2)) = PowerSeries.C (5 : ℤ) * 0 := by
      simp only [map_ofNat, mul_zero]; rw [hb1] at heq2; linear_combination 2 * heq2.1 + heq2.2
    have h1 := psZ_nsmul_cancel h5nz h0
    rw [← mul_zero J2] at h1
    exact sub_eq_zero.1 (hJ2u.mul_left_cancel h1)
  have hJ2a2 : J2 * a2 = J1 * a1 := by
    rw [ha2_eq_b2] at heq2 ⊢; rw [hb1] at heq2; linear_combination heq2.1
  have hb3_eq_neg : b3 = -a3 := by
    have h0 : PowerSeries.C (5 : ℤ) * (J1 * (a3 + b3)) = PowerSeries.C (5 : ℤ) * 0 := by
      simp only [map_ofNat, mul_zero]; rw [ha4] at heq4; linear_combination heq4.2 - 3 * heq4.1
    have h1 := psZ_nsmul_cancel h5nz h0
    rw [← mul_zero J1] at h1
    exact eq_neg_of_add_eq_zero_right (hJ1u.mul_left_cancel h1)
  have hJ1a3 : J1 * a3 = J2 * b4 := by
    rw [ha4, hb3_eq_neg] at heq4; linear_combination heq4.1
  have hJ2a3 : J2 * a3 = -(E5Z ^ 3) := by
    have h0 : PowerSeries.C (5 : ℤ) * (J2 * a3) = PowerSeries.C (5 : ℤ) * (-(E5Z ^ 3)) := by
      simp only [map_ofNat]; rw [ha2_eq_b2, hb3_eq_neg] at heq3
      have h3 : PowerSeries.C (3 : ℤ) * (J2 * a3 - J1 * b2) = PowerSeries.C (3 : ℤ) * 0 := by
        simp only [map_ofNat, mul_zero]; linear_combination heq3.1
      have h3' := sub_eq_zero.1 (psZ_nsmul_cancel (by norm_num : (3 : ℤ) ≠ 0) h3)
      linear_combination heq3.2 + h3'
    exact psZ_nsmul_cancel h5nz h0
  have hJ1a2 : J1 * a2 = -(E5Z ^ 3) := by
    rw [ha2_eq_b2, hb3_eq_neg] at heq3
    have h3 : PowerSeries.C (3 : ℤ) * (J2 * a3 - J1 * b2) = PowerSeries.C (3 : ℤ) * 0 := by
      simp only [map_ofNat, mul_zero]; linear_combination heq3.1
    have h3' := sub_eq_zero.1 (psZ_nsmul_cancel (by norm_num : (3 : ℤ) ≠ 0) h3)
    rw [ha2_eq_b2]; linear_combination -h3' + hJ2a3
  have ha3_eq : a3 = -(E5Z * CZ) := by
    apply hJ2u.mul_left_cancel; rw [hJ2a3]; dsimp only [J2]
    calc -(E5Z ^ 3) = -(E5Z * E5Z * E5Z) := by ring
      _ = -(E5Z * E5Z * (P2Z * CZ)) := by rw [P2Z_mul_CZ]
      _ = E5Z * P2Z * -(E5Z * CZ) := by ring
  have hb3_eq : b3 = E5Z * CZ := by rw [hb3_eq_neg, ha3_eq, neg_neg]
  have hb4_eq : b4 = -(E5Z * DZ) := by
    apply hJ2u.mul_left_cancel; rw [← hJ1a3, ha3_eq]; dsimp only [J1, J2]
    calc E5Z * P1Z * -(E5Z * CZ) = -(E5Z ^ 2 * P1Z * CZ) := by ring
      _ = -(E5Z * P2Z * (E5Z * DZ)) := by
        apply P2Z_isUnit.mul_left_cancel
        calc P2Z * -(E5Z ^ 2 * P1Z * CZ) = -(E5Z ^ 2 * P1Z * (P2Z * CZ)) := by ring
          _ = -(E5Z ^ 2 * P1Z * E5Z) := by rw [P2Z_mul_CZ]
          _ = -(E5Z ^ 2 * (P2Z ^ 2 * DZ)) := by rw [P2Z_sq_mul_DZ]; ring
          _ = P2Z * -(E5Z * P2Z * (E5Z * DZ)) := by ring
      _ = E5Z * P2Z * -(E5Z * DZ) := by ring
  have ha2_eq : a2 = -(E5Z * BZ) := by
    apply hJ1u.mul_left_cancel; rw [hJ1a2]; dsimp only [J1]
    calc -(E5Z ^ 3) = -(E5Z * E5Z * E5Z) := by ring
      _ = -(E5Z * E5Z * (P1Z * BZ)) := by rw [P1Z_mul_BZ]
      _ = E5Z * P1Z * -(E5Z * BZ) := by ring
  have hb2_eq : b2 = -(E5Z * BZ) := by rw [← ha2_eq_b2, ha2_eq]
  have ha1_eq : a1 = -(E5Z * AZ) := by
    apply hJ1u.mul_left_cancel; rw [← hJ2a2, ha2_eq]; dsimp only [J1, J2]
    calc E5Z * P2Z * -(E5Z * BZ) = -(E5Z ^ 2 * P2Z * BZ) := by ring
      _ = E5Z * P1Z * -(E5Z * AZ) := by
        apply P1Z_isUnit.mul_left_cancel
        calc P1Z * -(E5Z ^ 2 * P2Z * BZ) = -(E5Z ^ 2 * P2Z * (P1Z * BZ)) := by ring
          _ = -(E5Z ^ 2 * P2Z * E5Z) := by rw [P1Z_mul_BZ]
          _ = -(E5Z ^ 2 * (P1Z ^ 2 * AZ)) := by rw [P1Z_sq_mul_AZ]; ring
          _ = P1Z * (E5Z * P1Z * -(E5Z * AZ)) := by ring
  have hmao1 : P2Z ^ 3 * (L1Z - 3 * L2Z) = PowerSeries.X * E5Z ^ 2 * P1Z ^ 2 := by
    have h0 := heq0.2; rw [ha4, hb4_eq] at h0
    apply E5Z_isUnit.mul_left_cancel
    calc E5Z * (P2Z ^ 3 * (L1Z - 3 * L2Z))
        = P2Z ^ 2 * (J2 * (L1Z - 3 * L2Z)) := by dsimp only [J2]; ring
      _ = P2Z ^ 2 * (J1 * (PowerSeries.X * (E5Z * DZ))) := by
          have : J2 * (L1Z - 3 * L2Z) = J1 * (PowerSeries.X * (E5Z * DZ)) := by linear_combination -h0
          rw [this]
      _ = PowerSeries.X * E5Z ^ 2 * P1Z * (P2Z ^ 2 * DZ) := by dsimp only [J1]; ring
      _ = E5Z * (PowerSeries.X * E5Z ^ 2 * P1Z ^ 2) := by rw [P2Z_sq_mul_DZ]; ring
  have hmao2 : P1Z ^ 3 * (3 * L1Z + L2Z + 1) = E5Z ^ 2 * P2Z ^ 2 := by
    have h1 := heq1.2; rw [hb1, ha1_eq] at h1
    apply E5Z_isUnit.mul_left_cancel
    calc E5Z * (P1Z ^ 3 * (3 * L1Z + L2Z + 1))
        = P1Z ^ 2 * (J1 * (3 * L1Z + L2Z + 1)) := by dsimp only [J1]; ring
      _ = P1Z ^ 2 * (J2 * (E5Z * AZ)) := by
          have : J1 * (3 * L1Z + L2Z + 1) = J2 * (E5Z * AZ) := by linear_combination h1
          rw [this]
      _ = E5Z ^ 2 * P2Z * (P1Z ^ 2 * AZ) := by dsimp only [J2]; ring
      _ = E5Z * (E5Z ^ 2 * P2Z ^ 2) := by rw [P1Z_sq_mul_AZ]; ring
  have hL_full : L =
      psPow 5 (-(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 L1Z +
          PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 L2Z)) -
      PowerSeries.X * psPow 5 (PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 (E5Z * AZ)) -
      PowerSeries.X ^ 2 * psPow 5 (PowerSeries.C ((zetaVal - zetaVal ^ 4) + (zetaVal ^ 2 - zetaVal ^ 3)) * zToQ5 (E5Z * BZ)) -
      PowerSeries.X ^ 3 * psPow 5 (PowerSeries.C ((zetaVal - zetaVal ^ 4) - (zetaVal ^ 2 - zetaVal ^ 3)) * zToQ5 (E5Z * CZ)) -
      PowerSeries.X ^ 4 * psPow 5 (PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 (E5Z * DZ)) := by
    conv_lhs => rw [dissect5_decomp L]
    rw [hL0, hL1, hL2, hL3, hL4, ha1_eq, hb1, ha2_eq, hb2_eq, ha3_eq, hb3_eq, ha4, hb4_eq]
    simp only [map_neg, map_zero, mul_zero, add_zero, zero_add, psPow_neg]
    have h2 : PowerSeries.C (zetaVal - zetaVal ^ 4) * -zToQ5 (E5Z * BZ) +
        PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * -zToQ5 (E5Z * BZ) =
        -(PowerSeries.C ((zetaVal - zetaVal ^ 4) + (zetaVal ^ 2 - zetaVal ^ 3)) * zToQ5 (E5Z * BZ)) := by
      simp only [map_add, map_sub]; ring
    have h3 : PowerSeries.C (zetaVal - zetaVal ^ 4) * -zToQ5 (E5Z * CZ) +
        PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 (E5Z * CZ) =
        -(PowerSeries.C ((zetaVal - zetaVal ^ 4) - (zetaVal ^ 2 - zetaVal ^ 3)) * zToQ5 (E5Z * CZ)) := by
      simp only [map_sub]; ring
    rw [h2, h3, show PowerSeries.C (zetaVal - zetaVal ^ 4) * -zToQ5 (E5Z * AZ) =
      -(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 (E5Z * AZ)) by ring,
      show PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * -zToQ5 (E5Z * DZ) =
      -(PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 (E5Z * DZ)) by ring,
      show PowerSeries.C (zetaVal - zetaVal ^ 4) * -zToQ5 L1Z + PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * -zToQ5 L2Z =
      -(PowerSeries.C (zetaVal - zetaVal ^ 4) * zToQ5 L1Z + PowerSeries.C (zetaVal ^ 2 - zetaVal ^ 3) * zToQ5 L2Z) by ring]
    simp only [psPow_neg]; ring
  exact ⟨hmao1, hmao2, hL_full⟩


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

lemma lambertPS_eq_divisors (a : Q5) :
    (PowerSeries.mk fun n => ∑ d ∈ n.divisors, a ^ d) = lambertPS a := by
  ext n; rw [PowerSeries.coeff_mk, lambertPS_coeff_divSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl; ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, hn0⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0), Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd⟩, hd⟩
  · rintro ⟨⟨hd1, hdn⟩, hd⟩
    exact ⟨hd, by omega⟩

private lemma coeff_X_pow_invOneSubPS_one (m n : ℕ) (hm : 0 < m) :
    PowerSeries.coeff n (PowerSeries.X ^ m * invOneSubPS (1 : ℤ) m) =
      if m ∣ n ∧ m ≤ n then (1 : ℤ) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : m ≤ n
  · rw [if_pos hle, invOneSubPS_coeff (1 : ℤ) hm, one_pow]
    have hiff : m ∣ (n - m) ↔ m ∣ n := by
      constructor
      · rintro ⟨t, ht⟩; exact ⟨t + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      · rintro ⟨t, ht⟩; exact ⟨t - 1, by cases t with | zero => simp at ht; omega | succ t' => rw [Nat.add_sub_cancel, Nat.mul_add, mul_one] at *; omega⟩
    simp only [hiff, hle, and_true]
  · rw [if_neg hle, if_neg (by tauto)]

lemma L1Z_eq_divisors :
    (PowerSeries.mk fun n => ∑ d ∈ n.divisors, if d % 5 = 1 then (1 : ℤ) else if d % 5 = 4 then -1 else 0) = L1Z := by
  ext n; rw [PowerSeries.coeff_mk, L1Z, PowerSeries.coeff_mk]
  have hr : ∀ j : ℕ, PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 1) * invOneSubPS (1 : ℤ) (5 * j + 1) -
        PowerSeries.X ^ (5 * j + 4) * invOneSubPS (1 : ℤ) (5 * j + 4)) =
      (if (5 * j + 1) ∣ n ∧ 5 * j + 1 ≤ n then (1 : ℤ) else 0) -
      (if (5 * j + 4) ∣ n ∧ 5 * j + 4 ≤ n then (1 : ℤ) else 0) := fun j => by
    rw [map_sub, coeff_X_pow_invOneSubPS_one _ _ (by omega), coeff_X_pow_invOneSubPS_one _ _ (by omega)]
  simp_rw [hr, Finset.sum_sub_distrib]
  have hpart : ∀ r ∈ ({1, 4} : Finset ℕ),
      (∑ d ∈ n.divisors, if d % 5 = r then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range (n + 1), if (5 * j + r) ∣ n ∧ 5 * j + r ≤ n then (1 : ℤ) else 0 := fun r hr5 => by
    have hr1 : 1 ≤ r ∧ r < 5 := by simp at hr5; rcases hr5 with rfl | rfl <;> omega
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ => d / 5) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ h => ?_) (fun j hj => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range] at hd ⊢
      have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
      have hdeq : 5 * (d / 5) + r = d := by omega
      exact ⟨by omega, hdeq.symm ▸ hd.1.1, by omega⟩
    · simp only [Finset.mem_filter] at hd₁ hd₂; omega
    · simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hj ⊢
      refine ⟨5 * j + r, ⟨⟨hj.2.1, by omega⟩, by omega⟩, by omega⟩
  have h1 := hpart 1 (by simp); have h4 := hpart 4 (by simp)
  rw [← h1, ← h4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => by split_ifs <;> omega

lemma L2Z_eq_divisors :
    (PowerSeries.mk fun n => ∑ d ∈ n.divisors, if d % 5 = 2 then (1 : ℤ) else if d % 5 = 3 then -1 else 0) = L2Z := by
  ext n; rw [PowerSeries.coeff_mk, L2Z, PowerSeries.coeff_mk]
  have hr : ∀ j : ℕ, PowerSeries.coeff n (PowerSeries.X ^ (5 * j + 2) * invOneSubPS (1 : ℤ) (5 * j + 2) -
        PowerSeries.X ^ (5 * j + 3) * invOneSubPS (1 : ℤ) (5 * j + 3)) =
      (if (5 * j + 2) ∣ n ∧ 5 * j + 2 ≤ n then (1 : ℤ) else 0) -
      (if (5 * j + 3) ∣ n ∧ 5 * j + 3 ≤ n then (1 : ℤ) else 0) := fun j => by
    rw [map_sub, coeff_X_pow_invOneSubPS_one _ _ (by omega), coeff_X_pow_invOneSubPS_one _ _ (by omega)]
  simp_rw [hr, Finset.sum_sub_distrib]
  have hpart : ∀ r ∈ ({2, 3} : Finset ℕ),
      (∑ d ∈ n.divisors, if d % 5 = r then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range (n + 1), if (5 * j + r) ∣ n ∧ 5 * j + r ≤ n then (1 : ℤ) else 0 := fun r hr5 => by
    have hr1 : 1 ≤ r ∧ r < 5 := by simp at hr5; rcases hr5 with rfl | rfl <;> omega
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ => d / 5) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ h => ?_) (fun j hj => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range] at hd ⊢
      have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
      have hdeq : 5 * (d / 5) + r = d := by omega
      exact ⟨by omega, hdeq.symm ▸ hd.1.1, by omega⟩
    · simp only [Finset.mem_filter] at hd₁ hd₂; omega
    · simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors] at hj ⊢
      refine ⟨5 * j + r, ⟨⟨hj.2.1, by omega⟩, by omega⟩, by omega⟩
  have h2 := hpart 2 (by simp); have h3 := hpart 3 (by simp)
  rw [← h2, ← h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => by split_ifs <;> omega
end LeafGarvanMao

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_arxiv_2005_01272_R2_H2_R1_H2_R1.H2]
  intro hprem
  have heu : (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if k * (3 * k - 1) = 2 * (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
      LeafGarvanMao.eulerProd (K := ℤ) := LeafGarvanMao.eu_pent_eq_eulerProd
  have hE5 : (PowerSeries.mk fun n => if 5 ∣ n then PowerSeries.coeff (n / 5) LeafGarvanMao.eulerProd else 0) =
      LeafGarvanMao.E5Z := by
    ext n; rw [PowerSeries.coeff_mk, LeafGarvanMao.E5Z, LeafGarvanMao.psPow_coeff]
  have hJ1 : (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
      if 5 * (k * (k - 1) / 2) + 1 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
      LeafGarvanMao.E5Z * LeafGarvanMao.P1Z := by
    rw [LeafGarvanMao.E5Z_mul_P1Z_eq]; exact LeafGarvanMao.J_eq_E5Z_mul_PZ 1 (by omega) (by omega)
  have hJ2 : (PowerSeries.mk fun n => ∑ k ∈ Finset.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5),
      if 5 * (k * (k - 1) / 2) + 2 * k = (n : ℤ) then (if Even k then (1 : ℤ) else -1) else 0) =
      LeafGarvanMao.E5Z * LeafGarvanMao.P2Z := by
    rw [LeafGarvanMao.E5Z_mul_P2Z_eq]; exact LeafGarvanMao.J_eq_E5Z_mul_PZ 2 (by omega) (by omega)
  have hP1 : Ring.inverse LeafGarvanMao.E5Z * (LeafGarvanMao.E5Z * LeafGarvanMao.P1Z) = LeafGarvanMao.P1Z := by
    rw [← mul_assoc, Ring.inverse_mul_cancel _ LeafGarvanMao.E5Z_isUnit, one_mul]
  have hP2 : Ring.inverse LeafGarvanMao.E5Z * (LeafGarvanMao.E5Z * LeafGarvanMao.P2Z) = LeafGarvanMao.P2Z := by
    rw [← mul_assoc, Ring.inverse_mul_cancel _ LeafGarvanMao.E5Z_isUnit, one_mul]
  have hP1inv : Ring.inverse LeafGarvanMao.P1Z = ((LeafGarvanMao.P1Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
    apply LeafGarvanMao.P1Z_isUnit.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ LeafGarvanMao.P1Z_isUnit, LeafGarvanMao.P1Z_isUnit.mul_val_inv]
  have hP2inv : Ring.inverse LeafGarvanMao.P2Z = ((LeafGarvanMao.P2Z_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
    apply LeafGarvanMao.P2Z_isUnit.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ LeafGarvanMao.P2Z_isUnit, LeafGarvanMao.P2Z_isUnit.mul_val_inv]
  have hp5 : ∀ f : PowerSeries LeafGarvanMao.Q5,
      (PowerSeries.mk fun n => if 5 ∣ n then PowerSeries.coeff (n / 5) f else 0) = LeafGarvanMao.psPow 5 f := fun f => by
    ext n; rw [PowerSeries.coeff_mk, LeafGarvanMao.psPow_coeff]
  have hqp : ∀ a : LeafGarvanMao.Q5,
      (PowerSeries.mk fun n => PowerSeries.coeff n (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C a * PowerSeries.X ^ (j + 1)))) =
      LeafGarvanMao.qpochPS a := fun a => by
    ext n; rw [PowerSeries.coeff_mk, ← LeafGarvanMao.qpochPSFin_coeff_eq_qpochPS a (M := n + 1) (Nat.lt_succ_self n)]; rfl
  have hlam : ∀ a : LeafGarvanMao.Q5, (PowerSeries.mk fun n => ∑ d ∈ n.divisors, a ^ d) = LeafGarvanMao.lambertPS a :=
    LeafGarvanMao.lambertPS_eq_divisors
  have hL1 := LeafGarvanMao.L1Z_eq_divisors
  have hL2 := LeafGarvanMao.L2Z_eq_divisors
  simp only [heu] at hprem ⊢
  simp only [hE5, hJ1, hJ2] at hprem ⊢
  simp only [hP1, hP2] at hprem ⊢
  have : Fact LeafGarvanMao.Prem := ⟨hprem⟩
  simp only [hP1inv, hP2inv, hL1, hL2, hp5, hqp, hlam]
  have hG := LeafGarvanMao.garvan_crank_dissect5_direct
  have hLM := LeafGarvanMao.lambert_dissect5_and_mao
  rw [← LeafGarvanMao.zToQ5_eulerProd] at hG
  exact ⟨hG, hLM.1, hLM.2.1, hLM.2.2⟩
