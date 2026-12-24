import OMAReductions.R_arxiv_2005_01272_R2_H1_R1_H1_R1

namespace LeafODE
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
noncomputable def divOneSub (c : Kˣ) (f : ThetaSeries K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) : ThetaSeries K where
  coeff := fun m n =>
    let S := (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m)
    ∑ p ∈ S, (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n
  finite_below := fun r N => by
    classical
    have halt : ∀ m n : ℤ,
        (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) =
        -(∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ m < p.1),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) := by
      intro m n
      let F := (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n)
      have htot : ∑ p ∈ F, (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n = 0 := by
        have hF : ∑ p ∈ F, (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n =
            ((c ^ m : Kˣ) : K) * ∑ j ∈ F.image Prod.fst, (((c⁻¹ ^ j : Kˣ) : K)) * f.coeff j n := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp; exact Finset.mem_image.2 ⟨p, hp, rfl⟩
          · intro p1 hp1 p2 hp2 h1
            have hp1' := (Finset.mem_filter.1 hp1).2
            have hp2' := (Finset.mem_filter.1 hp2).2
            exact Prod.ext h1 (by rw [hp1', hp2'])
          · intro j hj; rcases Finset.mem_image.1 hj with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
          · intro p _
            rw [zpow_sub, ← inv_zpow, Units.val_mul]; ring
        rw [hF]
        have heval : ∑ j ∈ F.image Prod.fst, (((c⁻¹ ^ j : Kˣ) : K)) * f.coeff j n =
            evalZCoeff c⁻¹ 0 f n := by
          symm
          rw [evalZCoeff_eq_sum c⁻¹ 0 f n (F.image Prod.fst)]
          · refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
          · intro j hj
            simp only [zero_mul, sub_zero] at hj
            exact Finset.mem_image.2 ⟨(j, n),
              Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨by simp, hj⟩, rfl⟩, rfl⟩
        rw [heval, h0 n, mul_zero]
      have hpart : F.filter (fun p => p.1 ≤ m) ∪ F.filter (fun p => m < p.1) = F := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt p.1 m with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      have hdisj : Disjoint (F.filter (fun p => p.1 ≤ m)) (F.filter (fun p => m < p.1)) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have := (Finset.mem_filter.1 hp1).2; have := (Finset.mem_filter.1 hp2).2; omega
      have hsum : ∑ p ∈ F.filter (fun p => p.1 ≤ m), (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n +
          ∑ p ∈ F.filter (fun p => m < p.1), (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n = 0 := by
        rw [← Finset.sum_union hdisj, hpart, htot]
      have hfilt1 : (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m) =
          F.filter (fun p => p.1 ≤ m) := by ext p; simp [F, and_assoc]
      have hfilt2 : (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ m < p.1) =
          F.filter (fun p => m < p.1) := by ext p; simp [F, and_assoc]
      rw [hfilt1, hfilt2]
      exact eq_neg_of_add_eq_zero_left hsum
    let B_fin := (f.finite_below r N).toFinset
    have hfold_props : ∀ s : Finset (ℤ × ℤ),
        0 ≤ s.fold max 0 (fun p => |p.1| + |p.2|) ∧
        ∀ p ∈ s, |p.1| + |p.2| ≤ s.fold max 0 (fun q => |q.1| + |q.2|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨le_refl 0, fun p hp => by simp at hp⟩
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        refine ⟨le_trans ih.1 (le_max_right _ _), fun p hp => ?_⟩
        rcases Finset.mem_insert.1 hp with rfl | hps
        · exact le_max_left _ _
        · exact le_trans (ih.2 p hps) (le_max_right _ _)
    let M0 : ℤ := B_fin.fold max 0 (fun p => |p.1| + |p.2|)
    have hM0_nn : 0 ≤ M0 := (hfold_props B_fin).1
    have hM0_le : ∀ p ∈ B_fin, |p.1| + |p.2| ≤ M0 := (hfold_props B_fin).2
    let M : ℤ := M0 + |N| + 2
    have hM_nn : 0 ≤ M := by dsimp [M]; linarith [abs_nonneg N]
    let Sbox : Finset (ℤ × ℤ) :=
      (Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M - |r| * M) (N + |r| * M))
    refine Sbox.finite_toSet.subset ?_
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    dsimp only at hle hne
    have hrm_lo : -(|r| * M) ≤ r * m → n ≤ N + |r| * M := fun h => by linarith
    by_cases hr0 : r = 0
    · subst hr0; simp only [zero_mul, add_zero] at hle
      have hexL : ∃ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
      have hne' : (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ m < p.1),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) ≠ 0 := by
        rw [halt m n] at hne; exact neg_ne_zero.1 hne
      have hexR : ∃ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ m < p.1),
          (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n ≠ 0 := by
        by_contra hall; push Not at hall; exact hne' (Finset.sum_eq_zero hall)
      rcases hexL with ⟨p1, hp1, h1⟩
      rcases hexR with ⟨p2, hp2, h2⟩
      have hp1m := Finset.mem_filter.1 hp1
      have hp2m := Finset.mem_filter.1 hp2
      have hf1 : f.coeff p1.1 p1.2 ≠ 0 := by rw [hp1m.2.1]; intro h0; exact h1 (by simp [h0])
      have hf2 : f.coeff p2.1 p2.2 ≠ 0 := by rw [hp2m.2.1]; intro h0; exact h2 (by simp [h0])
      have hB1 : p1 ∈ B_fin := (Set.Finite.mem_toFinset _).2 ⟨by simp [hp1m.2.1, hle], hf1⟩
      have hB2 : p2 ∈ B_fin := (Set.Finite.mem_toFinset _).2 ⟨by simp [hp2m.2.1, hle], hf2⟩
      have hb1 := hM0_le p1 hB1
      have hb2 := hM0_le p2 hB2
      have habs_p1 : -M0 ≤ p1.1 := by linarith [neg_abs_le p1.1, abs_nonneg p1.2]
      have habs_p2 : p2.1 ≤ M0 := by linarith [le_abs_self p2.1, abs_nonneg p2.2]
      have habs_n : -M0 ≤ n := by rw [← hp1m.2.1]; linarith [neg_abs_le p1.2, abs_nonneg p1.1]
      exact Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ⟨by dsimp [M]; linarith [hp1m.2.2, abs_nonneg N],
            by dsimp [M]; linarith [hp2m.2.2, abs_nonneg N]⟩,
         Finset.mem_Icc.2 ⟨by simp; dsimp [M]; linarith [abs_nonneg N], by simp; linarith⟩⟩)
    · by_cases hrp : 0 < r
      · have hexL : ∃ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m),
            (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
        rcases hexL with ⟨p1, hp1, h1⟩
        have hp1m := Finset.mem_filter.1 hp1
        have hf1 : f.coeff p1.1 p1.2 ≠ 0 := by rw [hp1m.2.1]; intro h0; exact h1 (by simp [h0])
        have hle1 : p1.2 + r * p1.1 ≤ N := by rw [hp1m.2.1]; nlinarith [hp1m.2.2]
        have hB1 : p1 ∈ B_fin := (Set.Finite.mem_toFinset _).2 ⟨hle1, hf1⟩
        have hb1 := hM0_le p1 hB1
        have hm_lo : -M ≤ m := by dsimp [M]; linarith [neg_abs_le p1.1, abs_nonneg p1.2, hp1m.2.2, abs_nonneg N]
        have hn_lo : -M0 ≤ n := by rw [← hp1m.2.1]; linarith [neg_abs_le p1.2, abs_nonneg p1.1]
        have hm_hi : m ≤ M := by
          by_cases hm0 : 0 ≤ m
          · have : m ≤ r * m := by nlinarith
            have : N ≤ |N| := le_abs_self N
            dsimp [M]; linarith
          · linarith
        have hn_hi : n ≤ N + |r| * M := by
          have : -(|r| * M) ≤ r * m := by
            have h1' : |r| = r := abs_of_pos hrp
            rw [h1']; nlinarith
          linarith
        exact Finset.mem_coe.2 (Finset.mem_product.2
          ⟨Finset.mem_Icc.2 ⟨hm_lo, hm_hi⟩,
           Finset.mem_Icc.2 ⟨by dsimp [M]; nlinarith [abs_nonneg N, abs_nonneg r], hn_hi⟩⟩)
      · have hrn : r < 0 := lt_of_le_of_ne (not_lt.1 hrp) hr0
        have hne' : (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ m < p.1),
            (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) ≠ 0 := by
          rw [halt m n] at hne; exact neg_ne_zero.1 hne
        have hexR : ∃ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ m < p.1),
            (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n ≠ 0 := by
          by_contra hall; push Not at hall; exact hne' (Finset.sum_eq_zero hall)
        rcases hexR with ⟨p2, hp2, h2⟩
        have hp2m := Finset.mem_filter.1 hp2
        have hf2 : f.coeff p2.1 p2.2 ≠ 0 := by rw [hp2m.2.1]; intro h0; exact h2 (by simp [h0])
        have hle2 : p2.2 + r * p2.1 ≤ N := by rw [hp2m.2.1]; nlinarith [hp2m.2.2]
        have hB2 : p2 ∈ B_fin := (Set.Finite.mem_toFinset _).2 ⟨hle2, hf2⟩
        have hb2 := hM0_le p2 hB2
        have hm_hi : m ≤ M := by dsimp [M]; linarith [le_abs_self p2.1, abs_nonneg p2.2, hp2m.2.2, abs_nonneg N]
        have hn_lo : -M0 ≤ n := by rw [← hp2m.2.1]; linarith [neg_abs_le p2.2, abs_nonneg p2.1]
        have hm_lo : -M ≤ m := by
          by_cases hm0 : m ≤ 0
          · have : -m ≤ r * m := by nlinarith
            have : N ≤ |N| := le_abs_self N
            dsimp [M]; linarith
          · linarith
        have hn_hi : n ≤ N + |r| * M := by
          have : -(|r| * M) ≤ r * m := by
            have h1' : |r| = -r := abs_of_neg hrn
            rw [h1']; nlinarith
          linarith
        exact Finset.mem_coe.2 (Finset.mem_product.2
          ⟨Finset.mem_Icc.2 ⟨hm_lo, hm_hi⟩,
           Finset.mem_Icc.2 ⟨by dsimp [M]; nlinarith [abs_nonneg N, abs_nonneg r], hn_hi⟩⟩)
lemma one_sub_mul_divOneSub (c : Kˣ) (f : ThetaSeries K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) :
    (1 - monomial 1 0 (c : K)) * divOneSub c f h0 = f := by
  classical
  apply eq_iff; intro m n
  rw [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero]
  change (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m),
      (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n) -
    (c : K) * (∑ p ∈ (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m - 1),
      (((c ^ (m - 1 - p.1) : Kˣ) : K)) * f.coeff p.1 n) = f.coeff m n
  let S1 := (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m - 1)
  let S2 := (f.finite_below 0 n).toFinset.filter (fun p => p.2 = n ∧ p.1 ≤ m)
  rw [Finset.mul_sum]
  have hmul : ∑ p ∈ S1, (c : K) * ((((c ^ (m - 1 - p.1) : Kˣ) : K)) * f.coeff p.1 n) =
      ∑ p ∈ S1, (((c ^ (m - p.1) : Kˣ) : K)) * f.coeff p.1 n := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hexp : m - p.1 = 1 + (m - 1 - p.1) := by ring
    rw [hexp, zpow_add, zpow_one, Units.val_mul]; ring
  rw [hmul]
  have hsub : S1 ⊆ S2 := fun p hp => by
    have hp' := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨hp'.1, hp'.2.1, by omega⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  by_cases hfnz : f.coeff m n = 0
  · rw [hfnz]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).2
    have hp2 := (Finset.mem_sdiff.1 hp).2
    have hpm : p.1 = m := by
      by_contra hne
      apply hp2
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).1, hp1.1, by omega⟩
    rw [hpm, hfnz, mul_zero]
  · have hmem : (m, n) ∈ S2 \ S1 := by
      refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
      · exact Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨by simp, hfnz⟩, rfl, le_refl m⟩
      · intro h; have := (Finset.mem_filter.1 h).2.2; omega
    have hsing : S2 \ S1 = {(m, n)} := by
      ext p; simp only [S1, S2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hpF, hp2, hle⟩, hnot⟩
        have hpm : p.1 = m := by
          by_contra hne; exact hnot ⟨hpF, hp2, by omega⟩
        exact Prod.ext hpm hp2
      · rintro rfl; exact ⟨⟨(Set.Finite.mem_toFinset _).2 ⟨by simp, hfnz⟩, rfl, le_refl m⟩,
          fun h => by omega⟩
    rw [hsing, Finset.sum_singleton, sub_self, zpow_zero, Units.val_one, one_mul]
noncomputable def divJDiv0Nat (c : Kˣ) (h : ThetaSeries K) : ℕ → ℤ → K
  | d, m =>
    h.coeff m (h.minSlope 0 + (d : ℤ)) -
      ∑ j ∈ Finset.Icc 1 d,
        ∑ a ∈ Finset.Icc (-(j : ℤ)) (j : ℤ),
          (JDiv0 c).coeff a (j : ℤ) *
            if _hj : 1 ≤ j ∧ j ≤ d then divJDiv0Nat c h (d - j) (m - a) else 0
termination_by d => d
decreasing_by omega
noncomputable def divJDiv0Raw (c : Kˣ) (h : ThetaSeries K) (m n : ℤ) : K :=
  if h.minSlope 0 ≤ n then divJDiv0Nat c h (n - h.minSlope 0).toNat m else 0
lemma divJDiv0Nat_eq (c : Kˣ) (h : ThetaSeries K) (d : ℕ) (m : ℤ) :
    divJDiv0Nat c h d m =
      h.coeff m (h.minSlope 0 + (d : ℤ)) -
        ∑ j ∈ Finset.Icc 1 d,
          ∑ a ∈ Finset.Icc (-(j : ℤ)) (j : ℤ),
            (JDiv0 c).coeff a (j : ℤ) * divJDiv0Nat c h (d - j) (m - a) := by
  rw [divJDiv0Nat]
  congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun a _ => ?_
  have hj' := Finset.mem_Icc.1 hj
  rw [dif_pos hj']
lemma divJDiv0Nat_slopes (c : Kˣ) (h : ThetaSeries K) (d : ℕ) (m : ℤ)
    (hne : divJDiv0Nat c h d m ≠ 0) :
    h.minSlope 1 ≤ (h.minSlope 0 + (d : ℤ)) + m ∧
      h.minSlope (-1) ≤ (h.minSlope 0 + (d : ℤ)) - m := by
  induction d using Nat.strongRecOn generalizing m with
  | ind d ih =>
    rw [divJDiv0Nat_eq] at hne
    by_cases hh : h.coeff m (h.minSlope 0 + (d : ℤ)) ≠ 0
    · have h1 := h.minSlope_le 1 hh
      have h2 := h.minSlope_le (-1) hh
      exact ⟨by linarith, by linarith⟩
    · push Not at hh
      rw [hh, zero_sub, neg_ne_zero] at hne
      have hex : ∃ j ∈ Finset.Icc 1 d,
          ∑ a ∈ Finset.Icc (-(j : ℤ)) (j : ℤ),
            (JDiv0 c).coeff a (j : ℤ) * divJDiv0Nat c h (d - j) (m - a) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
      rcases hex with ⟨j, hj, hjnz⟩
      have hex2 : ∃ a ∈ Finset.Icc (-(j : ℤ)) (j : ℤ),
          (JDiv0 c).coeff a (j : ℤ) * divJDiv0Nat c h (d - j) (m - a) ≠ 0 := by
        by_contra hall; push Not at hall; exact hjnz (Finset.sum_eq_zero hall)
      rcases hex2 with ⟨a, ha, hanz⟩
      have hj' := Finset.mem_Icc.1 hj
      have ha' := Finset.mem_Icc.1 ha
      have hgnz : divJDiv0Nat c h (d - j) (m - a) ≠ 0 := fun h0 => hanz (by simp [h0])
      obtain ⟨ih1, ih2⟩ := ih (d - j) (by omega) (m - a) hgnz
      have hsub : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := Nat.cast_sub hj'.2
      rw [hsub] at ih1 ih2
      exact ⟨by omega, by omega⟩
noncomputable def rawConv (f : ThetaSeries K) (g : ℤ → ℤ → K)
    (Ng : ℤ) (m n : ℤ) : K :=
  ∑ p ∈ (f.finite_below 0 (n - Ng)).toFinset, f.coeff p.1 p.2 * g (m - p.1) (n - p.2)
lemma rawConv_eq_sum (f : ThetaSeries K) (g : ℤ → ℤ → K) (Ng m n : ℤ)
    (hgN : ∀ a b, g a b ≠ 0 → Ng ≤ b) (S : Finset (ℤ × ℤ))
    (hS : ∀ p : ℤ × ℤ, f.coeff p.1 p.2 ≠ 0 → g (m - p.1) (n - p.2) ≠ 0 → p ∈ S) :
    rawConv f g Ng m n = ∑ p ∈ S, f.coeff p.1 p.2 * g (m - p.1) (n - p.2) := by
  classical
  unfold rawConv
  let T := (f.finite_below 0 (n - Ng)).toFinset
  rw [← Finset.sum_subset (s₁ := T ∩ S) (s₂ := T) Finset.inter_subset_left,
    Finset.sum_subset (s₁ := T ∩ S) (s₂ := S) Finset.inter_subset_right]
  · intro p hp hnot
    by_contra hne
    have hf : f.coeff p.1 p.2 ≠ 0 := fun h => hne (by simp [h])
    have hg : g (m - p.1) (n - p.2) ≠ 0 := fun h => hne (by simp [h])
    have hbg := hgN (m - p.1) (n - p.2) hg
    have hpT : p ∈ T := (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩
    exact hnot (Finset.mem_inter.2 ⟨hpT, hp⟩)
  · intro p hp hnot
    by_contra hne
    have hf : f.coeff p.1 p.2 ≠ 0 := fun h => hne (by simp [h])
    have hg : g (m - p.1) (n - p.2) ≠ 0 := fun h => hne (by simp [h])
    exact hnot (Finset.mem_inter.2 ⟨hp, hS p hf hg⟩)
lemma rawConv_JDiv0_divJDiv0Raw (c : Kˣ) (h : ThetaSeries K) (m n : ℤ) :
    rawConv (JDiv0 c) (divJDiv0Raw c h) (h.minSlope 0) m n = h.coeff m n := by
  have hgN : ∀ a b, divJDiv0Raw c h a b ≠ 0 → h.minSlope 0 ≤ b := by
    intro a b hab; by_contra hlt; exact hab (by unfold divJDiv0Raw; rw [if_neg hlt])
  by_cases hn : h.minSlope 0 ≤ n
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, n = h.minSlope 0 + (d : ℤ) := ⟨(n - h.minSlope 0).toNat, by omega⟩
    subst hd
    let S : Finset (ℤ × ℤ) :=
      (Finset.Icc (0 : ℕ) d).biUnion fun j =>
        (Finset.Icc (-(j : ℤ)) (j : ℤ)).image fun a => (a, (j : ℤ))
    rw [rawConv_eq_sum (JDiv0 c) (divJDiv0Raw c h) _ _ _ hgN S]
    · rw [Finset.sum_biUnion]
      · have hsplit : Finset.Icc (0 : ℕ) d = insert 0 (Finset.Icc 1 d) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h0 : ∑ p ∈ (Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).image (fun a => (a, ((0 : ℕ) : ℤ))),
            (JDiv0 c).coeff p.1 p.2 * divJDiv0Raw c h (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) =
            divJDiv0Nat c h d m := by
          have : (Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).image (fun a => (a, ((0 : ℕ) : ℤ))) = {(0, 0)} := by
            ext p; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero, neg_zero]
            constructor
            · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; have : a = 0 := by omega
              subst this; rfl
            · rintro rfl; exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
          rw [this, Finset.sum_singleton, JDiv0_coeff_zero_zero, one_mul, sub_zero, sub_zero]
          unfold divJDiv0Raw
          rw [if_pos (by omega)]
          have : (h.minSlope 0 + (d : ℤ) - h.minSlope 0).toNat = d := by omega
          rw [this]
        have hrest : ∑ j ∈ Finset.Icc 1 d,
            ∑ p ∈ (Finset.Icc (-(j : ℤ)) (j : ℤ)).image (fun a => (a, (j : ℤ))),
              (JDiv0 c).coeff p.1 p.2 * divJDiv0Raw c h (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) =
            ∑ j ∈ Finset.Icc 1 d, ∑ a ∈ Finset.Icc (-(j : ℤ)) (j : ℤ),
              (JDiv0 c).coeff a (j : ℤ) * divJDiv0Nat c h (d - j) (m - a) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_Icc.1 hj
          rw [Finset.sum_image (by intro a _ b _ heq; exact congrArg Prod.fst heq)]
          refine Finset.sum_congr rfl fun a _ => ?_
          congr 1
          unfold divJDiv0Raw
          rw [if_pos (by omega)]
          have : (h.minSlope 0 + (d : ℤ) - (j : ℤ) - h.minSlope 0).toNat = d - j := by omega
          rw [this]
        rw [h0, hrest, divJDiv0Nat_eq]; ring
      · intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.mem_image.1 hp1 with ⟨a1, _, rfl⟩
        rcases Finset.mem_image.1 hp2 with ⟨a2, _, heq⟩
        exact hne (Int.ofNat.inj (congrArg Prod.snd heq).symm)
    · intro p hf hg
      obtain ⟨hab, _⟩ := JDiv0_support c hf
      have hge := hgN (m - p.1) (h.minSlope 0 + (d : ℤ) - p.2) hg
      have hp2_nn : 0 ≤ p.2 := le_trans (abs_nonneg p.1) hab
      obtain ⟨j, hj⟩ : ∃ j : ℕ, p.2 = (j : ℤ) := ⟨p.2.toNat, by omega⟩
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨Nat.zero_le j, by omega⟩, ?_⟩
      refine Finset.mem_image.2 ⟨p.1, Finset.mem_Icc.2 (abs_le.1 (by omega)), Prod.ext rfl hj.symm⟩
  · have hh0 : h.coeff m n = 0 := by
      by_contra hne; have := h.minSlope_le 0 hne; simp only [zero_mul, add_zero] at this; omega
    rw [hh0, rawConv_eq_sum (JDiv0 c) (divJDiv0Raw c h) _ _ _ hgN ∅]
    · simp
    · intro p hf hg
      obtain ⟨hab, _⟩ := JDiv0_support c hf
      have hge := hgN (m - p.1) (n - p.2) hg
      have hp2_nn : 0 ≤ p.2 := le_trans (abs_nonneg p.1) hab
      omega
lemma rawConv_JProd_eq_zero_rec (c : Kˣ) (u : ℤ → ℤ → K) (Nu : ℤ)
    (huN : ∀ m n, u m n ≠ 0 → Nu ≤ n)
    (hzero : ∀ m n, rawConv (JProd c) u Nu m n = 0)
    (d : ℕ) (ih : ∀ k < d, ∀ a, u a (Nu + (k : ℤ)) = 0) (a : ℤ) :
    u a (Nu + (d : ℤ)) = (c : K) * u (a - 1) (Nu + (d : ℤ)) := by
  have hz := hzero a (Nu + (d : ℤ))
  rw [rawConv_eq_sum (JProd c) u Nu a (Nu + (d : ℤ)) huN {(0, 0), (1, 0)}] at hz
  · rw [Finset.sum_pair (by intro h; injection h; omega)] at hz
    have hj0 : (JProd c).coeff 0 0 = 1 := by
      rw [← one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero,
        zero_sub, JDiv0_coeff_zero_zero]
      have hneg : (JDiv0 c).coeff (-1) 0 = 0 := by
        by_contra hne; have := (JDiv0_support c hne).2 rfl; omega
      rw [hneg, mul_zero, sub_zero]
    have hj1 : (JProd c).coeff 1 0 = -(c : K) := by
      rw [← one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero,
        sub_self, JDiv0_coeff_zero_zero]
      have h10 : (JDiv0 c).coeff 1 0 = 0 := by
        by_contra hne; have := (JDiv0_support c hne).2 rfl; omega
      rw [h10]; ring
    rw [hj0, hj1, sub_zero, sub_zero, one_mul] at hz
    calc u a (Nu + (d : ℤ))
        = u a (Nu + (d : ℤ)) - (u a (Nu + (d : ℤ)) + -(c : K) * u (a - 1) (Nu + (d : ℤ))) := by rw [hz, sub_zero]
      _ = (c : K) * u (a - 1) (Nu + (d : ℤ)) := by ring
  · intro p hf hg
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
    rw [← one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hf
    by_cases h0 : p.1 = 0
    · exact Finset.mem_insert.2 (Or.inl (Prod.ext h0 hp2_0))
    · by_cases h1 : p.1 = 1
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Prod.ext h1 hp2_0)))
      · exfalso; apply hf
        have ha0 : (JDiv0 c).coeff p.1 0 = 0 := by
          by_contra hne; exact h0 ((JDiv0_support c hne).2 rfl)
        have ha1 : (JDiv0 c).coeff (p.1 - 1) 0 = 0 := by
          by_contra hne; have := (JDiv0_support c hne).2 rfl; omega
        rw [ha0, ha1, mul_zero, sub_zero]
lemma rawConv_JProd_eq_zero_left (c : Kˣ) (u : ℤ → ℤ → K) (Nu B1 : ℤ)
    (huN : ∀ m n, u m n ≠ 0 → Nu ≤ n)
    (hu1 : ∀ m n, u m n ≠ 0 → B1 ≤ n + m)
    (hzero : ∀ m n, rawConv (JProd c) u Nu m n = 0) :
    ∀ m n, u m n = 0 := by
  intro m n
  by_cases hn : Nu ≤ n
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = Nu + (d : ℤ) := ⟨(n - Nu).toNat, by omega⟩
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
          rw [this, pow_succ, Units.val_mul]; ring
      let k : ℕ := (max 0 (m - (B1 - (Nu + (d : ℤ))) + 1)).toNat
      rw [hstep k m]
      have hzero_lo : u (m - (k : ℤ)) (Nu + (d : ℤ)) = 0 := by
        by_contra hne
        have := hu1 (m - (k : ℤ)) (Nu + (d : ℤ)) hne
        dsimp [k] at this; omega
      rw [hzero_lo, mul_zero]
  · by_contra hne; exact hn (huN m n hne)
lemma rawConv_JProd_eq_zero_right (c : Kˣ) (u : ℤ → ℤ → K) (Nu Bm1 : ℤ)
    (huN : ∀ m n, u m n ≠ 0 → Nu ≤ n)
    (hum1 : ∀ m n, u m n ≠ 0 → Bm1 ≤ n - m)
    (hzero : ∀ m n, rawConv (JProd c) u Nu m n = 0) :
    ∀ m n, u m n = 0 := by
  intro m n
  by_cases hn : Nu ≤ n
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = Nu + (d : ℤ) := ⟨(n - Nu).toNat, by omega⟩
    clear hn
    induction d using Nat.strongRecOn generalizing m with
    | ind d ih =>
      have hrec0 := rawConv_JProd_eq_zero_rec c u Nu huN hzero d ih
      have hrec : ∀ a : ℤ, u a (Nu + (d : ℤ)) = ((c⁻¹ : Kˣ) : K) * u (a + 1) (Nu + (d : ℤ)) := by
        intro a
        have h1 := hrec0 (a + 1)
        rw [add_sub_cancel_right] at h1
        rw [h1, ← mul_assoc, Units.inv_mul, one_mul]
      have hstep : ∀ k : ℕ, ∀ a : ℤ,
          u a (Nu + (d : ℤ)) = (((c⁻¹) ^ k : Kˣ) : K) * u (a + (k : ℤ)) (Nu + (d : ℤ)) := by
        intro k; induction k with
        | zero => intro a; simp
        | succ k ihk =>
          intro a
          rw [ihk a, hrec (a + (k : ℤ))]
          have : a + (k : ℤ) + 1 = a + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, pow_succ, Units.val_mul]; ring
      let k : ℕ := (max 0 ((Nu + (d : ℤ) - Bm1) - m + 1)).toNat
      rw [hstep k m]
      have hzero_hi : u (m + (k : ℤ)) (Nu + (d : ℤ)) = 0 := by
        by_contra hne
        have := hum1 (m + (k : ℤ)) (Nu + (d : ℤ)) hne
        dsimp [k] at this; omega
      rw [hzero_hi, mul_zero]
  · by_contra hne; exact hn (huN m n hne)
noncomputable def divJProdRaw (c : Kˣ) (f : ThetaSeries K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) : ℤ → ℤ → K :=
  divJDiv0Raw c (divOneSub c f h0)
lemma divJProdRaw_slopes (c : Kˣ) (f : ThetaSeries K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) {a b : ℤ}
    (hab : divJProdRaw c f h0 a b ≠ 0) :
    (divOneSub c f h0).minSlope 0 ≤ b ∧
      (divOneSub c f h0).minSlope 1 ≤ b + a ∧
      (divOneSub c f h0).minSlope (-1) ≤ b - a := by
  let h := divOneSub c f h0
  have hge : h.minSlope 0 ≤ b := by
    by_contra hlt; exact hab (by unfold divJProdRaw divJDiv0Raw; rw [if_neg hlt])
  have hab' : divJDiv0Nat c h (b - h.minSlope 0).toNat a ≠ 0 := by
    unfold divJProdRaw divJDiv0Raw at hab; rwa [if_pos hge] at hab
  obtain ⟨s1, s2⟩ := divJDiv0Nat_slopes c h (b - h.minSlope 0).toNat a hab'
  have heq : h.minSlope 0 + ((b - h.minSlope 0).toNat : ℤ) = b := by omega
  rw [heq] at s1 s2; exact ⟨hge, s1, s2⟩
lemma rawConv_JProd_divJProdRaw (c : Kˣ) (f : ThetaSeries K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0) (m n : ℤ) :
    let h := divOneSub c f h0
    rawConv (JProd c) (divJProdRaw c f h0) (h.minSlope 0) m n = f.coeff m n := by
  classical
  intro h
  set g : ℤ → ℤ → K := divJDiv0Raw c h
  have hgN : ∀ a b, g a b ≠ 0 → h.minSlope 0 ≤ b :=
    fun a b hab => (divJProdRaw_slopes c f h0 hab).1
  let S := ((JDiv0 c).finite_below 0 (n - h.minSlope 0)).toFinset
  let S1 := S.image (fun p => (p.1 + 1, p.2))
  let Sf := S ∪ S1
  change rawConv (JProd c) g (h.minSlope 0) m n = f.coeff m n
  rw [rawConv_eq_sum (JProd c) g _ m n hgN Sf]
  · have hstep : ∀ p : ℤ × ℤ,
        (JProd c).coeff p.1 p.2 = (JDiv0 c).coeff p.1 p.2 - (c : K) * (JDiv0 c).coeff (p.1 - 1) p.2 := by
      intro p
      rw [← one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero]
    simp_rw [hstep, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ p ∈ Sf, (JDiv0 c).coeff p.1 p.2 * g (m - p.1) (n - p.2) =
        rawConv (JDiv0 c) g (h.minSlope 0) m n := by
      symm
      exact rawConv_eq_sum (JDiv0 c) g _ m n hgN Sf fun p hf hg =>
        Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [hgN _ _ hg], hf⟩)
    have h2 : ∑ p ∈ Sf, (c : K) * (JDiv0 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) =
        (c : K) * rawConv (JDiv0 c) g (h.minSlope 0) (m - 1) n := by
      rw [rawConv_eq_sum (JDiv0 c) g _ (m - 1) n hgN S
        (fun p hf hg => (Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [hgN _ _ hg], hf⟩), Finset.mul_sum]
      have hsub : ∑ p ∈ S1, (c : K) * (JDiv0 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) =
          ∑ p ∈ Sf, (c : K) * (JDiv0 c).coeff (p.1 - 1) p.2 * g (m - p.1) (n - p.2) := by
        refine Finset.sum_subset Finset.subset_union_right fun p _ hnot => ?_
        by_contra hne
        have hf : (JDiv0 c).coeff (p.1 - 1) p.2 ≠ 0 := fun h0 => hne (by simp [h0])
        have hg : g (m - p.1) (n - p.2) ≠ 0 := fun h0 => hne (by simp [h0])
        have hbg := hgN _ _ hg
        exact hnot (Finset.mem_image.2 ⟨(p.1 - 1, p.2),
          (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, hf⟩, Prod.ext (by ring) rfl⟩)
      rw [← hsub, Finset.sum_image (by
        intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext (by omega) heq.2)]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hm1 : m - (p.1 + 1) = m - 1 - p.1 := by ring
      rw [add_sub_cancel_right, hm1]; ring
    rw [h1, h2, rawConv_JDiv0_divJDiv0Raw, rawConv_JDiv0_divJDiv0Raw]
    have hEq := congrArg (fun x : ThetaSeries K => x.coeff m n) (one_sub_mul_divOneSub c f h0)
    rw [sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hEq
    exact hEq
  · intro p hf hg
    have hbg := hgN _ _ hg
    rw [← one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hf
    by_cases h1 : (JDiv0 c).coeff p.1 p.2 ≠ 0
    · exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨by simp; omega, h1⟩)
    · push Not at h1
      have h2 : (JDiv0 c).coeff (p.1 - 1) p.2 ≠ 0 := fun h0 => hf (by simp [h1, h0])
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p.1 - 1, p.2),
        (Set.Finite.mem_toFinset _).2 ⟨by simp; omega, h2⟩, Prod.ext (by ring) rfl⟩)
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
lemma divJProdRaw_shiftZ_one (c : Kˣ) (f : ThetaSeries K)
    (h0 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 f n = 0)
    (h1 : ∀ n : ℤ, evalZCoeff c⁻¹ 0 (shiftZ 1 f) n = 0) (m n : ℤ) :
    divJProdRaw c (shiftZ 1 f) h1 m n =
      -(((c⁻¹ : Kˣ) : K)) * divJProdRaw c f h0 (m + 1) (n - (m + 1)) := by
  let h := divOneSub c f h0
  let h' := divOneSub c (shiftZ 1 f) h1
  let g := divJProdRaw c f h0
  let g' := divJProdRaw c (shiftZ 1 f) h1
  let v : ℤ → ℤ → K := fun a b => ((c⁻¹ : Kˣ) : K) * g (a + 1) (b - (a + 1))
  let u : ℤ → ℤ → K := fun a b => g' a b + v a b
  let Nu : ℤ := min (h'.minSlope 0) (h.minSlope 1)
  let Bm1 : ℤ := min (h'.minSlope (-1)) (h.minSlope 0 + 1)
  have hvN : ∀ a b, v a b ≠ 0 → h.minSlope 1 ≤ b := by
    intro a b hab
    have hgnz : g (a + 1) (b - (a + 1)) ≠ 0 := fun h0' => hab (by simp [v, h0'])
    have hs := (divJProdRaw_slopes c f h0 hgnz).2.1
    linarith
  have hvBm1 : ∀ a b, v a b ≠ 0 → h.minSlope 0 + 1 ≤ b - a := by
    intro a b hab
    have hgnz : g (a + 1) (b - (a + 1)) ≠ 0 := fun h0' => hab (by simp [v, h0'])
    have hs := (divJProdRaw_slopes c f h0 hgnz).1
    linarith
  have huN : ∀ a b, u a b ≠ 0 → Nu ≤ b := by
    intro a b hab
    by_cases h1' : g' a b ≠ 0
    · exact le_trans (min_le_left _ _) (divJProdRaw_slopes c (shiftZ 1 f) h1 h1').1
    · push Not at h1'
      have h2' : v a b ≠ 0 := fun h0' => hab (by simp [u, h1', h0'])
      exact le_trans (min_le_right _ _) (hvN a b h2')
  have hum1 : ∀ a b, u a b ≠ 0 → Bm1 ≤ b - a := by
    intro a b hab
    by_cases h1' : g' a b ≠ 0
    · exact le_trans (min_le_left _ _) (divJProdRaw_slopes c (shiftZ 1 f) h1 h1').2.2
    · push Not at h1'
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
          (fun p hf hg => Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [huN _ _ hg], hf⟩)),
        rawConv_eq_sum (JProd c) g' (h'.minSlope 0) a b (fun x y hxy => (divJProdRaw_slopes _ _ _ hxy).1) S
          (fun p hf hg => Finset.mem_union_right _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [(divJProdRaw_slopes _ _ _ hg).1], hf⟩))),
        rawConv_eq_sum (JProd c) v (h.minSlope 1) a b hvN S
          (fun p hf hg => Finset.mem_union_right _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [hvN _ _ hg], hf⟩))),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by simp only [u]; ring
    rw [hsplit, rawConv_JProd_divJProdRaw]
    have hshift : ∀ p1 p2 : ℤ, (JProd c).coeff p1 p2 = -(c : K) * (JProd c).coeff (p1 - 1) (p2 - (p1 - 1)) := by
      intro p1 p2
      have hJ := congrArg (fun x : ThetaSeries K => x.coeff p1 p2) (JProd_shift c)
      rw [monomial_mul_coeff, shiftZ_coeff, neg_coeff] at hJ
      calc (JProd c).coeff p1 p2
          = -(-((JProd c).coeff p1 p2)) := by ring
        _ = -((c : K) * (JProd c).coeff (p1 - 1) (p2 - 0 - 1 * (p1 - 1))) := by rw [← hJ]
        _ = -(c : K) * (JProd c).coeff (p1 - 1) (p2 - (p1 - 1)) := by ring_nf
    let T := ((JProd c).finite_below 0 (b - a - h.minSlope 0)).toFinset
    let T' := T.image (fun p : ℤ × ℤ => (p.1 + 1, p.2 + p.1))
    have hv_eq : rawConv (JProd c) v (h.minSlope 1) a b =
        -(rawConv (JProd c) g (h.minSlope 0) a (b - a)) := by
      rw [rawConv_eq_sum (JProd c) v (h.minSlope 1) a b hvN T',
        rawConv_eq_sum (JProd c) g (h.minSlope 0) a (b - a) (fun x y hxy => (divJProdRaw_slopes _ _ _ hxy).1) T
          (fun p hf hg => (Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [(divJProdRaw_slopes _ _ _ hg).1], hf⟩),
        Finset.sum_image (by
          intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by omega) (by omega)), ← Finset.sum_neg_distrib]
      · refine Finset.sum_congr rfl fun p _ => ?_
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
      · intro p hf hg
        have hgnz : g (a - p.1 + 1) (b - p.2 - (a - p.1 + 1)) ≠ 0 := fun h0' => hg (by simp [v, h0'])
        have hbg := (divJProdRaw_slopes c f h0 hgnz).1
        have hf' : (JProd c).coeff (p.1 - 1) (p.2 - (p.1 - 1)) ≠ 0 := by
          intro h0'; apply hf; rw [hshift p.1 p.2, h0', mul_zero]
        refine Finset.mem_image.2 ⟨(p.1 - 1, p.2 - (p.1 - 1)), ?_, Prod.ext (by ring) (by ring)⟩
        exact (Set.Finite.mem_toFinset _).2 ⟨by simp; linarith, hf'⟩
    rw [hv_eq, rawConv_JProd_divJProdRaw, shiftZ_coeff]
    have : b - 1 * a = b - a := by ring
    rw [this]; ring
  have hu0 := rawConv_JProd_eq_zero_right c u Nu Bm1 huN hum1 hzero m n
  have := eq_neg_of_add_eq_zero_left hu0
  simpa [g', v, neg_mul] using this
lemma divJProdRaw_shiftZ_neg_one (c : Kˣ) (f : ThetaSeries K)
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
    _ = -(c : K) * divJProdRaw c f h0 (m - 1) (n + m) := by rw [← hstep]
lemma divJProdRaw_slope_bounded (c : Kˣ) :
    ∀ k : ℕ, ∀ (f : ThetaSeries K) (h : ∀ j n : ℤ, evalZCoeff c⁻¹ j f n = 0),
      (∃ B : ℤ, ∀ m n : ℤ, divJProdRaw c f (h 0) m n ≠ 0 → B ≤ n + (k : ℤ) * m) ∧
      (∃ B : ℤ, ∀ m n : ℤ, divJProdRaw c f (h 0) m n ≠ 0 → B ≤ n - (k : ℤ) * m) := by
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
    · have heq := divJProdRaw_shiftZ_one c f (h 0) (h1 0) (m - 1) (n + m)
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
    · have heq := divJProdRaw_shiftZ_neg_one c f (h 0) (hm1 0) (m + 1) (n - (m + 1))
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
noncomputable def divJProd (c : Kˣ) (f : ThetaSeries K)
    (h : ∀ j n : ℤ, evalZCoeff c⁻¹ j f n = 0) : ThetaSeries K where
  coeff := divJProdRaw c f (h 0)
  finite_below := fun r N => by
    have hslope : ∀ s : ℤ, ∃ B : ℤ, ∀ m n : ℤ, divJProdRaw c f (h 0) m n ≠ 0 → B ≤ n + s * m := by
      intro s
      by_cases hs : 0 ≤ s
      · obtain ⟨B, hB⟩ := (divJProdRaw_slope_bounded c s.toNat f h).1
        refine ⟨B, fun m n hne => ?_⟩
        have hs' : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs
        rw [← hs']; exact hB m n hne
      · obtain ⟨B, hB⟩ := (divJProdRaw_slope_bounded c (-s).toNat f h).2
        refine ⟨B, fun m n hne => ?_⟩
        have hs' : ((-s).toNat : ℤ) = -s := Int.toNat_of_nonneg (by omega)
        have := hB m n hne; rw [hs'] at this; linarith
    obtain ⟨Bp, hBp⟩ := hslope (r + 1)
    obtain ⟨Bm, hBm⟩ := hslope (r - 1)
    let M : ℤ := max (N - Bm) (Bp - N)
    let Sbox : Finset (ℤ × ℤ) :=
      (Finset.Icc (Bp - N) (N - Bm)) ×ˢ (Finset.Icc (Bp - (|r| + 1) * (|Bp - N| + |N - Bm|)) (N + |r| * (|Bp - N| + |N - Bm|)))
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
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hm_lo, hm_hi⟩, Finset.mem_Icc.2 ⟨hn_lo, hn_hi⟩⟩)
theorem JProd_mul_divJProd (c : Kˣ) (f : ThetaSeries K)
    (h : ∀ j n : ℤ, evalZCoeff c⁻¹ j f n = 0) :
    JProd c * divJProd c f h = f := by
  classical
  apply eq_iff; intro m n
  let g := divJProd c f h
  let N0 := (divOneSub c f (h 0)).minSlope 0
  let S := ((JProd c).finite_below 0 (n - min (g.minSlope 0) N0)).toFinset
  change (mul (JProd c) g).coeff m n = f.coeff m n
  rw [mul_coeff_eq_sum (JProd c) g m n S]
  · rw [← rawConv_JProd_divJProdRaw c f (h 0) m n]
    symm
    exact rawConv_eq_sum (JProd c) (divJProdRaw c f (h 0)) N0 m n
      (fun a b hab => (divJProdRaw_slopes c f (h 0) hab).1) S
      (fun p hf hg => (Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [(divJProdRaw_slopes c f (h 0) hg).1, min_le_right (g.minSlope 0) N0], hf⟩)
  · intro p hf hg
    have hbg := g.minSlope_le 0 hg; simp only [zero_mul, add_zero] at hbg
    exact (Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [min_le_left (g.minSlope 0) N0], hf⟩
lemma JProd_mul_eq_zero (c : Kˣ) {g : ThetaSeries K} (h : JProd c * g = 0) : g = 0 := by
  apply eq_iff; intro m n
  refine rawConv_JProd_eq_zero_left c g.coeff (g.minSlope 0) (g.minSlope 1)
    (fun a b hab => by simpa using g.minSlope_le 0 hab)
    (fun a b hab => by simpa using g.minSlope_le 1 hab) ?_ m n
  intro a b
  have hcoeff : (mul (JProd c) g).coeff a b = 0 := congrArg (fun x : ThetaSeries K => x.coeff a b) h
  rw [← hcoeff]
  let S := ((JProd c).finite_below 0 (b - g.minSlope 0)).toFinset
  rw [rawConv_eq_sum (JProd c) g.coeff (g.minSlope 0) a b
      (fun x y hxy => by simpa using g.minSlope_le 0 hxy) S
      (fun p hf hg => (Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [show g.minSlope 0 ≤ b - p.2 by simpa using g.minSlope_le 0 hg], hf⟩),
    mul_coeff_eq_sum (JProd c) g a b S
      (fun p hf hg => (Set.Finite.mem_toFinset _).2 ⟨by simp; linarith [show g.minSlope 0 ≤ b - p.2 by simpa using g.minSlope_le 0 hg], hf⟩)]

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
variable {K : Type*} [CommRing K]
noncomputable def WNum (c : Kˣ) : ThetaSeries K :=
  JProd c * deltaZ (deltaZ (JProd c)) - deltaZ (JProd c) * deltaZ (JProd c)
lemma WNum_shift (c : Kˣ) :
    monomial 2 0 ((c ^ 2 : Kˣ) : K) * shiftZ 1 (WNum c) = WNum c := by
  have hJ := JProd_shift c
  have h1 : monomial 1 0 (c : K) * shiftZ 1 (deltaZ (JProd c)) =
      -(deltaZ (JProd c) - JProd c) := by
    have hd := congrArg deltaZ hJ
    rw [deltaZ_mul, deltaZ_monomial, deltaZ_shiftZ, deltaZ_neg] at hd
    simp only [Int.cast_one, one_mul] at hd
    calc monomial 1 0 (c : K) * shiftZ 1 (deltaZ (JProd c))
        = (monomial 1 0 (c : K) * shiftZ 1 (JProd c) + monomial 1 0 (c : K) * shiftZ 1 (deltaZ (JProd c))) -
            monomial 1 0 (c : K) * shiftZ 1 (JProd c) := by ring
      _ = -deltaZ (JProd c) - (-JProd c) := by rw [hd, hJ]
      _ = -(deltaZ (JProd c) - JProd c) := by ring
  have h2 : monomial 1 0 (c : K) * shiftZ 1 (deltaZ (deltaZ (JProd c))) =
      -(deltaZ (deltaZ (JProd c)) - 2 * deltaZ (JProd c) + JProd c) := by
    have hd := congrArg deltaZ h1
    rw [deltaZ_mul, deltaZ_monomial, deltaZ_shiftZ, deltaZ_neg, deltaZ_sub] at hd
    simp only [Int.cast_one, one_mul] at hd
    calc monomial 1 0 (c : K) * shiftZ 1 (deltaZ (deltaZ (JProd c)))
        = (monomial 1 0 (c : K) * shiftZ 1 (deltaZ (JProd c)) +
            monomial 1 0 (c : K) * shiftZ 1 (deltaZ (deltaZ (JProd c)))) -
            monomial 1 0 (c : K) * shiftZ 1 (deltaZ (JProd c)) := by ring
      _ = -(deltaZ (deltaZ (JProd c)) - deltaZ (JProd c)) - (-(deltaZ (JProd c) - JProd c)) := by
            rw [hd, h1]
      _ = -(deltaZ (deltaZ (JProd c)) - 2 * deltaZ (JProd c) + JProd c) := by ring
  have hsq : monomial 2 0 ((c ^ 2 : Kˣ) : K) = monomial 1 0 (c : K) * monomial 1 0 (c : K) := by
    rw [monomial_mul_monomial, sq]; rfl
  rw [WNum, shiftZ_sub, shiftZ_mul, shiftZ_mul, hsq]
  calc monomial 1 0 (c : K) * monomial 1 0 (c : K) *
        (shiftZ 1 (JProd c) * shiftZ 1 (deltaZ (deltaZ (JProd c))) -
          shiftZ 1 (deltaZ (JProd c)) * shiftZ 1 (deltaZ (JProd c)))
      = (monomial 1 0 (c : K) * shiftZ 1 (JProd c)) *
          (monomial 1 0 (c : K) * shiftZ 1 (deltaZ (deltaZ (JProd c)))) -
        (monomial 1 0 (c : K) * shiftZ 1 (deltaZ (JProd c))) *
          (monomial 1 0 (c : K) * shiftZ 1 (deltaZ (JProd c))) := by ring
    _ = (-JProd c) * (-(deltaZ (deltaZ (JProd c)) - 2 * deltaZ (JProd c) + JProd c)) -
        (-(deltaZ (JProd c) - JProd c)) * (-(deltaZ (JProd c) - JProd c)) := by rw [hJ, h1, h2]
    _ = JProd c * deltaZ (deltaZ (JProd c)) - deltaZ (JProd c) * deltaZ (JProd c) := by ring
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
lemma WNum_support_nonneg (c : Kˣ) : ∀ m n, (WNum c).coeff m n ≠ 0 → 0 ≤ n :=
  sub_support_nonneg
    (mul_support_nonneg (fun _ _ h => JProd_support_nonneg c h)
      (fun m n h => JProd_support_nonneg c (m := m) fun h0 => h (by simp [deltaZ_coeff, h0])))
    (mul_support_nonneg
      (fun m n h => JProd_support_nonneg c (m := m) fun h0 => h (by simp [deltaZ_coeff, h0]))
      (fun m n h => JProd_support_nonneg c (m := m) fun h0 => h (by simp [deltaZ_coeff, h0])))
lemma evalZCoeff_zero_of_shiftZ_mul_eq {f : ThetaSeries K} {a : Kˣ} {d : ℤ}
    (hshift : monomial d 0 (a : K) * shiftZ 1 f = f)
    (h0 : ∀ n : ℤ, evalZCoeff (1 : Kˣ) 0 f n = 0) :
    ∀ j n : ℤ, evalZCoeff (1 : Kˣ) j f n = 0 := by
  have hstep : ∀ g : ThetaSeries K, (∀ n, evalZCoeff (1 : Kˣ) 0 g n = 0) →
      ∀ n, evalZCoeff (1 : Kˣ) 0 (monomial d 0 (a : K) * g) n = 0 := by
    intro g hg n; classical
    let S := (g.finite_below 0 n).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum (1 : Kˣ) 0 (monomial d 0 (a : K) * g) n (S.image (· + d)),
      Finset.sum_image (by intro x _ y _ h; linarith)]
    · have hsum : ∑ m ∈ S, (monomial d 0 (a : K) * g).coeff (m + d) (n - 0 * (m + d)) * (((1 : Kˣ) ^ (m + d) : Kˣ) : K) =
          (a : K) * evalZCoeff (1 : Kˣ) 0 g n := by
        rw [evalZCoeff_eq_sum (1 : Kˣ) 0 g n S (fun m hm => Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [monomial_mul_coeff]
      rw [hsum, hg n, mul_zero]
    · intro m hm; simp only [zero_mul, sub_zero, monomial_mul_coeff] at hm
      have hgnz : g.coeff (m - d) n ≠ 0 := fun h' => hm (by rw [h', mul_zero])
      exact Finset.mem_image.2 ⟨m - d, Finset.mem_image.2 ⟨(m - d, n),
        (Set.Finite.mem_toFinset _).2 ⟨by simp, hgnz⟩, rfl⟩, by ring⟩
  have hstep_inv : ∀ g : ThetaSeries K, (∀ n, evalZCoeff (1 : Kˣ) 0 (monomial d 0 (a : K) * g) n = 0) →
      ∀ n, evalZCoeff (1 : Kˣ) 0 g n = 0 := by
    intro g hg n
    have hinv : monomial (-d) 0 ((a⁻¹ : Kˣ) : K) * (monomial d 0 (a : K) * g) = g := by
      rw [← mul_assoc, monomial_mul_monomial]
      have h1 : monomial (-d + d) (0 + 0) (((a⁻¹ : Kˣ) : K) * (a : K)) = 1 := by
        rw [neg_add_cancel, add_zero, Units.inv_mul]; rfl
      rw [h1, one_mul]
    rw [← hinv]
    classical
    let u := monomial d 0 (a : K) * g
    let S := (u.finite_below 0 n).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum (1 : Kˣ) 0 (monomial (-d) 0 ((a⁻¹ : Kˣ) : K) * u) n (S.image (· + -d)),
      Finset.sum_image (by intro x _ y _ h; linarith)]
    · have hsum : ∑ m ∈ S, (monomial (-d) 0 ((a⁻¹ : Kˣ) : K) * u).coeff (m + -d) (n - 0 * (m + -d)) * (((1 : Kˣ) ^ (m + -d) : Kˣ) : K) =
          ((a⁻¹ : Kˣ) : K) * evalZCoeff (1 : Kˣ) 0 u n := by
        rw [evalZCoeff_eq_sum (1 : Kˣ) 0 u n S (fun m hm => Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hm⟩, rfl⟩),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [monomial_mul_coeff]
      rw [hsum, hg n, mul_zero]
    · intro m hm; simp only [zero_mul, sub_zero, monomial_mul_coeff] at hm
      have hunz : u.coeff (m - -d) n ≠ 0 := fun h' => hm (by rw [h', mul_zero])
      exact Finset.mem_image.2 ⟨m - -d, Finset.mem_image.2 ⟨(m - -d, n),
        (Set.Finite.mem_toFinset _).2 ⟨by simp, hunz⟩, rfl⟩, by ring⟩
  intro j
  refine Int.induction_on j h0 ?_ ?_
  · intro k ih n
    have heq : evalZCoeff (1 : Kˣ) ((k : ℤ) + 1) f n = evalZCoeff (1 : Kˣ) 0 (shiftZ 1 (shiftZ (k : ℤ) f)) n := by
      rw [evalZCoeff_shiftZ, evalZCoeff_shiftZ]; congr 1; ring
    rw [heq]
    refine hstep_inv (shiftZ 1 (shiftZ (k : ℤ) f)) (fun m => ?_) n
    have hsh : monomial d 0 (a : K) * shiftZ 1 (shiftZ (k : ℤ) f) =
        monomial 0 (-(k : ℤ) * d) (1 : K) * shiftZ (k : ℤ) f := by
      have h1 := congrArg (shiftZ (k : ℤ)) hshift
      rw [shiftZ_mul, shiftZ_monomial, shiftZ_comp, add_comm (k : ℤ) 1, ← shiftZ_comp] at h1
      calc monomial d 0 (a : K) * shiftZ 1 (shiftZ (k : ℤ) f)
          = monomial 0 (-(k : ℤ) * d) (1 : K) * (monomial d (0 + (k : ℤ) * d) (a : K) * shiftZ 1 (shiftZ (k : ℤ) f)) := by
              rw [← mul_assoc, monomial_mul_monomial, zero_add, one_mul]
              congr 2; ring
        _ = monomial 0 (-(k : ℤ) * d) (1 : K) * shiftZ (k : ℤ) f := by rw [h1]
    rw [hsh]
    classical
    let g := shiftZ (k : ℤ) f
    let s := -(k : ℤ) * d
    let S := (g.finite_below 0 (m - s)).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum (1 : Kˣ) 0 (monomial 0 s (1 : K) * g) m S]
    · have hsum : ∑ x ∈ S, (monomial 0 s (1 : K) * g).coeff x (m - 0 * x) * (((1 : Kˣ) ^ x : Kˣ) : K) =
          evalZCoeff (1 : Kˣ) 0 g (m - s) := by
        rw [evalZCoeff_eq_sum (1 : Kˣ) 0 g (m - s) S (fun x hx => Finset.mem_image.2 ⟨(x, m - s),
          (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hx⟩, rfl⟩)]
        refine Finset.sum_congr rfl fun x _ => by simp [monomial_mul_coeff]
      rw [hsum, evalZCoeff_shiftZ, zero_add]; exact ih (m - s)
    · intro x hx; rw [monomial_mul_coeff] at hx
      have hgnz : g.coeff x (m - s) ≠ 0 := fun h' => hx (by simp [h'])
      exact Finset.mem_image.2 ⟨(x, m - s), (Set.Finite.mem_toFinset _).2 ⟨by simp, hgnz⟩, rfl⟩
  · intro k ih n
    have heq : evalZCoeff (1 : Kˣ) (-(k : ℤ) - 1) f n = evalZCoeff (1 : Kˣ) 0 (shiftZ (-(k : ℤ) - 1) f) n := by
      rw [evalZCoeff_shiftZ, zero_add]
    rw [heq]
    have hsh : shiftZ (-(k : ℤ) - 1) f =
        monomial 0 ((-(k : ℤ) - 1) * d) (1 : K) * (monomial d 0 (a : K) * shiftZ (-(k : ℤ)) f) := by
      have h1 := congrArg (shiftZ (-(k : ℤ) - 1)) hshift
      rw [shiftZ_mul, shiftZ_monomial, shiftZ_comp] at h1
      have hadd : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      rw [hadd] at h1
      rw [← h1, ← mul_assoc, monomial_mul_monomial]; congr 2 <;> ring
    rw [hsh]
    classical
    let g := monomial d 0 (a : K) * shiftZ (-(k : ℤ)) f
    let s := (-(k : ℤ) - 1) * d
    let S := (g.finite_below 0 (n - s)).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum (1 : Kˣ) 0 (monomial 0 s (1 : K) * g) n S]
    · have hsum : ∑ x ∈ S, (monomial 0 s (1 : K) * g).coeff x (n - 0 * x) * (((1 : Kˣ) ^ x : Kˣ) : K) =
          evalZCoeff (1 : Kˣ) 0 g (n - s) := by
        rw [evalZCoeff_eq_sum (1 : Kˣ) 0 g (n - s) S (fun x hx => Finset.mem_image.2 ⟨(x, n - s),
          (Set.Finite.mem_toFinset _).2 ⟨by simp, by simpa using hx⟩, rfl⟩)]
        refine Finset.sum_congr rfl fun x _ => by simp [monomial_mul_coeff]
      rw [hsum]
      exact hstep (shiftZ (-(k : ℤ)) f) (fun m => by rw [evalZCoeff_shiftZ, zero_add]; exact ih m) (n - s)
    · intro x hx; rw [monomial_mul_coeff] at hx
      have hgnz : g.coeff x (n - s) ≠ 0 := fun h' => hx (by simp [h'])
      exact Finset.mem_image.2 ⟨(x, n - s), (Set.Finite.mem_toFinset _).2 ⟨by simp, hgnz⟩, rfl⟩
lemma divJProd_support_nonneg (c : Kˣ) (f : ThetaSeries K)
    (h : ∀ j n : ℤ, evalZCoeff c⁻¹ j f n = 0)
    (hf : ∀ m n, f.coeff m n ≠ 0 → 0 ≤ n) :
    ∀ m n, (divJProd c f h).coeff m n ≠ 0 → 0 ≤ n := by
  intro m n hne
  have h1 := (divJProdRaw_slopes c f (h 0) hne).1
  have h0 : 0 ≤ (divOneSub c f (h 0)).minSlope 0 :=
    minSlope_nonneg_of_support fun a b hab => by
      classical
      have hex : ∃ p ∈ (f.finite_below 0 b).toFinset.filter (fun p => p.2 = b ∧ p.1 ≤ a),
          (((c ^ (a - p.1) : Kˣ) : K)) * f.coeff p.1 b ≠ 0 := by
        by_contra hall; push Not at hall; exact hab (Finset.sum_eq_zero hall)
      rcases hex with ⟨p, _, hp⟩
      exact hf p.1 b fun h0 => hp (by simp [h0])
  omega
theorem weierstrass_diff_universal :
    let a : (LaurentPolynomial ℤ)ˣ := laurentT
    let J_a : PowerSeries (LaurentPolynomial ℤ) := evalZPS a 0 (JProd 1)
    let W_a : PowerSeries (LaurentPolynomial ℤ) := evalZPS a 0 (WNum 1)
    embedPS (J_a ^ 2) * WNum 1 - embedPS W_a * (JProd 1) ^ 2 =
      C (a : LaurentPolynomial ℤ) * embedPS (eulerProd ^ 4) * JProd a * JProd a⁻¹ := by
  intro a J_a W_a
  let H : ThetaSeries (LaurentPolynomial ℤ) :=
    embedPS (J_a ^ 2) * WNum 1 - embedPS W_a * (JProd 1) ^ 2 -
      C (a : LaurentPolynomial ℤ) * embedPS (eulerProd ^ 4) * JProd a * JProd a⁻¹
  have hshiftH : monomial 2 0 (1 : LaurentPolynomial ℤ) * shiftZ 1 H = H := by
    have h1 : monomial 2 0 (1 : LaurentPolynomial ℤ) * shiftZ 1 (WNum 1) = WNum 1 := by
      simpa using WNum_shift (1 : (LaurentPolynomial ℤ)ˣ)
    have h2 : monomial 2 0 (1 : LaurentPolynomial ℤ) * shiftZ 1 ((JProd (1 : (LaurentPolynomial ℤ)ˣ)) ^ 2) =
        (JProd (1 : (LaurentPolynomial ℤ)ˣ)) ^ 2 := by
      have hJ := JProd_shift (1 : (LaurentPolynomial ℤ)ˣ)
      rw [Units.val_one] at hJ
      have hsq : monomial 2 0 (1 : LaurentPolynomial ℤ) = monomial 1 0 (1 : LaurentPolynomial ℤ) * monomial 1 0 (1 : LaurentPolynomial ℤ) := by
        rw [monomial_mul_monomial, mul_one]; rfl
      rw [sq, shiftZ_mul, hsq]
      calc monomial 1 0 (1 : LaurentPolynomial ℤ) * monomial 1 0 (1 : LaurentPolynomial ℤ) *
            (shiftZ 1 (JProd (1 : (LaurentPolynomial ℤ)ˣ)) * shiftZ 1 (JProd (1 : (LaurentPolynomial ℤ)ˣ)))
          = (monomial 1 0 (1 : LaurentPolynomial ℤ) * shiftZ 1 (JProd (1 : (LaurentPolynomial ℤ)ˣ))) *
            (monomial 1 0 (1 : LaurentPolynomial ℤ) * shiftZ 1 (JProd (1 : (LaurentPolynomial ℤ)ˣ))) := by ring
        _ = (-JProd (1 : (LaurentPolynomial ℤ)ˣ)) * (-JProd (1 : (LaurentPolynomial ℤ)ˣ)) := by rw [hJ]
        _ = JProd (1 : (LaurentPolynomial ℤ)ˣ) * JProd (1 : (LaurentPolynomial ℤ)ˣ) := by ring
    have h3 : monomial 2 0 (1 : LaurentPolynomial ℤ) * shiftZ 1 (JProd a * JProd a⁻¹) = JProd a * JProd a⁻¹ := by
      have hJa := JProd_shift a
      have hJai := JProd_shift a⁻¹
      have hsq : monomial 2 0 (1 : LaurentPolynomial ℤ) =
          monomial 1 0 (a : LaurentPolynomial ℤ) * monomial 1 0 ((a⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
        rw [monomial_mul_monomial, Units.mul_inv]; rfl
      rw [shiftZ_mul, hsq]
      calc monomial 1 0 (a : LaurentPolynomial ℤ) * monomial 1 0 ((a⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) *
            (shiftZ 1 (JProd a) * shiftZ 1 (JProd a⁻¹))
          = (monomial 1 0 (a : LaurentPolynomial ℤ) * shiftZ 1 (JProd a)) *
            (monomial 1 0 ((a⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * shiftZ 1 (JProd a⁻¹)) := by ring
        _ = (-JProd a) * (-JProd a⁻¹) := by rw [hJa, hJai]
        _ = JProd a * JProd a⁻¹ := by ring
    have hC : shiftZ 1 (C (a : LaurentPolynomial ℤ)) = C (a : LaurentPolynomial ℤ) := by
      apply eq_iff; intro m n
      rw [shiftZ_coeff]
      by_cases hm : m = 0
      · subst hm; simp
      · change (if m = 0 ∧ n - 1 * m = 0 then (a : LaurentPolynomial ℤ) else 0) =
          if m = 0 ∧ n = 0 then (a : LaurentPolynomial ℤ) else 0
        simp [hm]
    dsimp only [H]
    rw [shiftZ_sub, shiftZ_sub, shiftZ_mul, shiftZ_mul, shiftZ_mul, shiftZ_mul, shiftZ_mul,
      shiftZ_embedPS, shiftZ_embedPS, shiftZ_embedPS, hC]
    calc monomial 2 0 1 * (embedPS (J_a ^ 2) * shiftZ 1 (WNum 1) - embedPS W_a * shiftZ 1 ((JProd 1) ^ 2) -
          C (a : LaurentPolynomial ℤ) * embedPS (eulerProd ^ 4) * shiftZ 1 (JProd a) * shiftZ 1 (JProd a⁻¹))
        = embedPS (J_a ^ 2) * (monomial 2 0 1 * shiftZ 1 (WNum 1)) -
          embedPS W_a * (monomial 2 0 1 * shiftZ 1 ((JProd 1) ^ 2)) -
          C (a : LaurentPolynomial ℤ) * embedPS (eulerProd ^ 4) *
            (monomial 2 0 1 * shiftZ 1 (JProd a * JProd a⁻¹)) := by rw [shiftZ_mul]; ring
      _ = _ := by rw [h1, h2, h3]; ring
  have hH_nn : ∀ m n, H.coeff m n ≠ 0 → 0 ≤ n := by
    have hC_nn : ∀ m n, (C (a : LaurentPolynomial ℤ)).coeff m n ≠ 0 → 0 ≤ n := by
      intro m n h; by_contra hlt; apply h; simp [C, monomial, show n ≠ 0 by omega]
    have hE_nn : ∀ p : PowerSeries (LaurentPolynomial ℤ), ∀ m n, (embedPS p).coeff m n ≠ 0 → 0 ≤ n := by
      intro p m n h; by_contra hlt; exact h (by rw [embedPS_coeff, if_neg (fun h' => hlt h'.2)])
    exact sub_support_nonneg
      (sub_support_nonneg (mul_support_nonneg (hE_nn _) (WNum_support_nonneg 1))
        (mul_support_nonneg (hE_nn _) (by rw [sq]; exact mul_support_nonneg (fun _ _ h => JProd_support_nonneg 1 h) (fun _ _ h => JProd_support_nonneg 1 h))))
      (mul_support_nonneg (mul_support_nonneg (mul_support_nonneg hC_nn (hE_nn _)) (fun _ _ h => JProd_support_nonneg a h))
        (fun _ _ h => JProd_support_nonneg a⁻¹ h))
  have hH1 : evalZPS (1 : (LaurentPolynomial ℤ)ˣ) 0 H = 0 := by
    dsimp only [H]
    rw [evalZPS_sub, evalZPS_sub]
    have hm_W : 0 ≤ (WNum (1 : (LaurentPolynomial ℤ)ˣ)).minSlope 0 := minSlope_nonneg_of_support (WNum_support_nonneg 1)
    have hm_J2 : 0 ≤ ((JProd (1 : (LaurentPolynomial ℤ)ˣ)) ^ 2).minSlope 0 := by
      rw [sq]; exact minSlope_nonneg_of_support (mul_support_nonneg (fun _ _ h => JProd_support_nonneg 1 h) (fun _ _ h => JProd_support_nonneg 1 h))
    have hm_C : 0 ≤ (C (a : LaurentPolynomial ℤ)).minSlope 0 :=
      minSlope_nonneg_of_support fun m n h => by by_contra hlt; exact h (by simp [C, monomial, show n ≠ 0 by omega])
    have hm_CE : 0 ≤ (C (a : LaurentPolynomial ℤ) * embedPS (eulerProd ^ 4)).minSlope 0 :=
      minSlope_nonneg_of_support (mul_support_nonneg (fun m n h => by by_contra hlt; exact h (by simp [C, monomial, show n ≠ 0 by omega]))
        (fun m n h => by by_contra hlt; exact h (by rw [embedPS_coeff, if_neg (fun h' => hlt h'.2)])))
    have hm_CEJ : 0 ≤ (C (a : LaurentPolynomial ℤ) * embedPS (eulerProd ^ 4) * JProd a).minSlope 0 :=
      minSlope_nonneg_of_support (mul_support_nonneg (mul_support_nonneg
        (fun m n h => by by_contra hlt; exact h (by simp [C, monomial, show n ≠ 0 by omega]))
        (fun m n h => by by_contra hlt; exact h (by rw [embedPS_coeff, if_neg (fun h' => hlt h'.2)])))
        (fun _ _ h => JProd_support_nonneg a h))
    rw [evalZPS_mul 1 0 (embedPS_minSlope_zero _) hm_W, evalZPS_mul 1 0 (embedPS_minSlope_zero _) hm_J2,
      evalZPS_mul 1 0 hm_CEJ (JProd_minSlope_zero a⁻¹), evalZPS_mul 1 0 hm_CE (JProd_minSlope_zero a),
      evalZPS_mul 1 0 hm_C (embedPS_minSlope_zero _), evalZPS_embedPS, evalZPS_embedPS, evalZPS_embedPS]
    have hW1 : evalZPS (1 : (LaurentPolynomial ℤ)ˣ) 0 (WNum 1) = -(eulerProd ^ 4) := by
      rw [WNum, evalZPS_sub,
        evalZPS_mul 1 0 (JProd_minSlope_zero 1) (deltaZ_minSlope_zero (fun m n h => JProd_support_nonneg (K := LaurentPolynomial ℤ) 1 (m := m) fun h0 => h (by rw [deltaZ_coeff, h0, mul_zero]))),
        evalZPS_mul 1 0 (deltaZ_minSlope_zero (fun _ _ h => JProd_support_nonneg 1 h)) (deltaZ_minSlope_zero (fun _ _ h => JProd_support_nonneg 1 h)),
        evalZPS_one_JProd_one, evalZPS_one_deltaZ_JProd_one]
      ring
    have hJ12 : evalZPS (1 : (LaurentPolynomial ℤ)ˣ) 0 ((JProd 1) ^ 2) = 0 := by
      rw [sq, evalZPS_mul 1 0 (JProd_minSlope_zero 1) (JProd_minSlope_zero 1), evalZPS_one_JProd_one, mul_zero]
    have hCa : evalZPS (1 : (LaurentPolynomial ℤ)ˣ) 0 (C (a : LaurentPolynomial ℤ)) = PowerSeries.C (a : LaurentPolynomial ℤ) := by
      classical ext n; rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 _ (n : ℤ) {0}, Finset.sum_singleton,
        zpow_zero, Units.val_one, mul_one, mul_zero, sub_zero, PowerSeries.coeff_C]
      · by_cases hn : n = 0
        · subst hn; simp [C, monomial]
        · rw [if_neg hn]; simp [C, monomial, hn]
      · intro m hm; rw [Finset.mem_singleton]; by_contra hne; exact hm (by simp [C, monomial, hne])
    have hJa1 : evalZPS (1 : (LaurentPolynomial ℤ)ˣ) 0 (JProd a) = J_a := by
      rw [← scaleZ_JProd a, evalZPS_scaleZ, mul_one]
    have hJai1 : evalZPS (1 : (LaurentPolynomial ℤ)ˣ) 0 (JProd a⁻¹) = -(PowerSeries.C ((a⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * J_a) := by
      rw [← scaleZ_JProd a⁻¹, evalZPS_scaleZ, mul_one, evalZPS_JProd_inv]
    rw [hW1, hJ12, hCa, hJa1, hJai1]
    have haa : PowerSeries.C (a : LaurentPolynomial ℤ) * PowerSeries.C ((a⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc J_a ^ 2 * -(eulerProd ^ 4) - W_a * 0 -
          PowerSeries.C (a : LaurentPolynomial ℤ) * eulerProd ^ 4 * J_a *
            -(PowerSeries.C ((a⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * J_a)
        = -(J_a ^ 2 * eulerProd ^ 4) +
          (PowerSeries.C (a : LaurentPolynomial ℤ) * PowerSeries.C ((a⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) *
            (J_a ^ 2 * eulerProd ^ 4) := by ring
      _ = 0 := by rw [haa, one_mul]; ring
  have hH_vanish : ∀ j n : ℤ, evalZCoeff (1 : (LaurentPolynomial ℤ)ˣ)⁻¹ j H n = 0 := by
    rw [inv_one]
    refine evalZCoeff_zero_of_shiftZ_mul_eq (a := 1) (d := 2) hshiftH fun n => ?_
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn
      have := congrArg (PowerSeries.coeff n) hH1
      simpa [evalZPS_coeff] using this
    · classical
      rw [evalZCoeff_eq_sum 1 0 H n ∅]
      · simp
      · intro m hm; simp only [zero_mul, sub_zero] at hm; exact absurd (hH_nn m n hm) hn
  let H1 := divJProd (1 : (LaurentPolynomial ℤ)ˣ) H hH_vanish
  have hH1_eq : JProd 1 * H1 = H := JProd_mul_divJProd 1 H hH_vanish
  have hH1_shift : monomial 1 0 (1 : LaurentPolynomial ℤ) * shiftZ 1 H1 = -H1 := by
    have h0 : JProd 1 * (monomial 1 0 1 * shiftZ 1 H1 + H1) = 0 := by
      have hJ := JProd_shift (1 : (LaurentPolynomial ℤ)ˣ)
      rw [Units.val_one] at hJ
      have hsq : monomial 2 0 (1 : LaurentPolynomial ℤ) = monomial 1 0 1 * monomial 1 0 1 := by
        rw [monomial_mul_monomial, mul_one]; rfl
      calc JProd 1 * (monomial 1 0 1 * shiftZ 1 H1 + H1)
          = -((-JProd 1) * (monomial 1 0 1 * shiftZ 1 H1)) + JProd 1 * H1 := by ring
        _ = -((monomial 1 0 1 * shiftZ 1 (JProd 1)) * (monomial 1 0 1 * shiftZ 1 H1)) + H := by
              rw [hJ, hH1_eq]
        _ = -(monomial 2 0 1 * shiftZ 1 (JProd 1 * H1)) + H := by rw [hsq, shiftZ_mul]; ring
        _ = -(monomial 2 0 1 * shiftZ 1 H) + H := by rw [hH1_eq]
        _ = 0 := by rw [hshiftH]; ring
    exact eq_neg_of_add_eq_zero_left (JProd_mul_eq_zero 1 h0)
  let b : PowerSeries (LaurentPolynomial ℤ) := PowerSeries.mk fun n => H1.coeff 0 (n : ℤ)
  have hH1_b : H1 = embedPS b * jTheta := by
    refine sub_eq_zero.1 (liouville_theta1_eq_zero (1 : (LaurentPolynomial ℤ)ˣ) ?_ ?_)
    · rw [shiftZ_sub, shiftZ_mul, shiftZ_embedPS, mul_sub, Units.val_one, hH1_shift]
      have : monomial 1 0 (1 : LaurentPolynomial ℤ) * (embedPS b * shiftZ 1 jTheta) =
          embedPS b * (monomial 1 0 1 * shiftZ 1 jTheta) := by ring
      rw [this, jTheta_shiftZ]; ring
    · intro n; rw [sub_coeff, embedPS_mul_jTheta_coeff_zero]
      by_cases hn : 0 ≤ n
      · lift n to ℕ using hn; simp [b]
      · rw [if_neg hn, sub_zero]
        by_contra hne; exact hn (divJProd_support_nonneg 1 H hH_vanish hH_nn 0 n hne)
  have hH_fac : H = embedPS (b * eulerProd) * (JProd 1) ^ 2 := by
    have hjtp := jacobi_triple_product (K := LaurentPolynomial ℤ) 1
    have hsc1 : scaleZ (1 : (LaurentPolynomial ℤ)ˣ) (jTheta (K := LaurentPolynomial ℤ)) = jTheta := by
      apply eq_iff; intro m n; simp [scaleZ_coeff]
    rw [hsc1] at hjtp
    calc H = JProd 1 * (embedPS b * jTheta) := by rw [← hH1_eq, hH1_b]
      _ = JProd 1 * (embedPS b * (embedPS eulerProd * JProd 1)) := by rw [← hjtp]
      _ = embedPS (b * eulerProd) * (JProd 1) ^ 2 := by rw [embedPS_mul, sq]; ring
  have hHa : evalZPS a 0 H = 0 := by
    dsimp only [H]
    rw [evalZPS_sub, evalZPS_sub]
    have hm_W : 0 ≤ (WNum (1 : (LaurentPolynomial ℤ)ˣ)).minSlope 0 := minSlope_nonneg_of_support (WNum_support_nonneg 1)
    have hm_J2 : 0 ≤ ((JProd (1 : (LaurentPolynomial ℤ)ˣ)) ^ 2).minSlope 0 := by
      rw [sq]; exact minSlope_nonneg_of_support (mul_support_nonneg (fun _ _ h => JProd_support_nonneg 1 h) (fun _ _ h => JProd_support_nonneg 1 h))
    have hm_CEJ : 0 ≤ (C (a : LaurentPolynomial ℤ) * embedPS (eulerProd ^ 4) * JProd a).minSlope 0 :=
      minSlope_nonneg_of_support (mul_support_nonneg (mul_support_nonneg
        (fun m n h => by by_contra hlt; exact h (by simp [C, monomial, show n ≠ 0 by omega]))
        (fun m n h => by by_contra hlt; exact h (by rw [embedPS_coeff, if_neg (fun h' => hlt h'.2)])))
        (fun _ _ h => JProd_support_nonneg a h))
    rw [evalZPS_mul a 0 (embedPS_minSlope_zero _) hm_W, evalZPS_mul a 0 (embedPS_minSlope_zero _) hm_J2,
      evalZPS_mul a 0 hm_CEJ (JProd_minSlope_zero a⁻¹), evalZPS_embedPS, evalZPS_embedPS]
    have hJ2a : evalZPS a 0 ((JProd 1) ^ 2) = J_a ^ 2 := by
      rw [sq, sq, evalZPS_mul a 0 (JProd_minSlope_zero 1) (JProd_minSlope_zero 1)]
    have hJaia : evalZPS a 0 (JProd a⁻¹) = 0 := by
      rw [← scaleZ_JProd a⁻¹, evalZPS_scaleZ, inv_mul_cancel, evalZPS_one_JProd_one]
    rw [hJ2a, hJaia, mul_zero, sub_zero]; ring
  have hb_eq : b * eulerProd * J_a ^ 2 = 0 := by
    have he := congrArg (evalZPS a 0) hH_fac
    have hm_J2 : 0 ≤ ((JProd (1 : (LaurentPolynomial ℤ)ˣ)) ^ 2).minSlope 0 := by
      rw [sq]; exact minSlope_nonneg_of_support (mul_support_nonneg (fun _ _ h => JProd_support_nonneg 1 h) (fun _ _ h => JProd_support_nonneg 1 h))
    rw [hHa, evalZPS_mul a 0 (embedPS_minSlope_zero _) hm_J2, evalZPS_embedPS,
      sq, evalZPS_mul a 0 (JProd_minSlope_zero 1) (JProd_minSlope_zero 1), ← sq] at he
    exact he.symm
  have heul_nz : (eulerProd (K := LaurentPolynomial ℤ)) ≠ 0 := by
    intro h0; have := congrArg PowerSeries.constantCoeff h0
    rw [eulerProd_constantCoeff, map_zero] at this; exact one_ne_zero this
  have hJa_nz : J_a ≠ 0 := by
    intro h0; have hc := congrArg (PowerSeries.coeff 0) h0
    rw [map_zero] at hc
    have hc0 : PowerSeries.coeff 0 J_a = 1 - (a : LaurentPolynomial ℤ) := by
      dsimp only [J_a]
      rw [evalZPS_coeff, Nat.cast_zero, evalZCoeff_eq_sum a 0 (JProd 1) 0 {0, 1}, Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
      · simp only [zero_mul, sub_zero, zpow_zero, zpow_one, Units.val_one]
        have hj0 : (JProd (1 : (LaurentPolynomial ℤ)ˣ)).coeff 0 0 = 1 := JProd_coeff_zero_zero
        have hj1 : (JProd (1 : (LaurentPolynomial ℤ)ˣ)).coeff 1 0 = -1 := by
          rw [← one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero, sub_self,
            JDiv0_coeff_zero_zero]
          have h10 : (JDiv0 (1 : (LaurentPolynomial ℤ)ˣ)).coeff 1 0 = 0 := by
            by_contra hne; have := (JDiv0_support 1 hne).2 rfl; omega
          rw [h10]; simp
        rw [hj0, hj1]; ring
      · intro m hm; simp only [zero_mul, sub_zero] at hm
        rw [← one_sub_mul_JDiv0, sub_mul, one_mul, sub_coeff, monomial_mul_coeff, sub_zero] at hm
        by_cases h0 : m = 0
        · simp [h0]
        · by_cases h1 : m = 1
          · simp [h1]
          · exfalso; apply hm
            have ha0 : (JDiv0 (1 : (LaurentPolynomial ℤ)ˣ)).coeff m 0 = 0 := by
              by_contra hne; exact h0 ((JDiv0_support 1 hne).2 rfl)
            have ha1 : (JDiv0 (1 : (LaurentPolynomial ℤ)ˣ)).coeff (m - 1) 0 = 0 := by
              by_contra hne; have := (JDiv0_support 1 hne).2 rfl; omega
            rw [ha0, ha1, mul_zero, sub_zero]
    rw [hc0] at hc; exact laurentT_one_sub_ne_zero hc
  have hb0 : b = 0 := by
    rcases mul_eq_zero.1 hb_eq with h1 | h2
    · rcases mul_eq_zero.1 h1 with hb | he
      · exact hb
      · exact absurd he heul_nz
    · exact absurd (eq_zero_of_pow_eq_zero h2) hJa_nz
  have hH0 : H = 0 := by
    rw [hH_fac, hb0, zero_mul]
    have : embedPS (0 : PowerSeries (LaurentPolynomial ℤ)) = 0 := map_zero embedPSHom
    rw [this, zero_mul]
  exact sub_eq_zero.1 hH0
theorem weierstrass_diff (a : Kˣ) :
    let J_a : PowerSeries K := evalZPS a 0 (JProd 1)
    let W_a : PowerSeries K := evalZPS a 0 (WNum 1)
    embedPS (J_a ^ 2) * WNum 1 - embedPS W_a * (JProd 1) ^ 2 =
      C (a : K) * embedPS (eulerProd ^ 4) * JProd a * JProd a⁻¹ := by
  let φ := laurentEvalHom a
  have hmap := congrArg (mapThetaHom φ) weierstrass_diff_universal
  have hW : mapTheta φ (WNum (1 : (LaurentPolynomial ℤ)ˣ)) = WNum (1 : Kˣ) := by
    change mapThetaHom φ (JProd 1 * deltaZ (deltaZ (JProd 1)) - deltaZ (JProd 1) * deltaZ (JProd 1)) = _
    rw [map_sub, map_mul, map_mul]
    change mapTheta φ (JProd 1) * mapTheta φ (deltaZ (deltaZ (JProd 1))) -
      mapTheta φ (deltaZ (JProd 1)) * mapTheta φ (deltaZ (JProd 1)) = _
    rw [mapTheta_deltaZ, mapTheta_deltaZ, mapTheta_JProd, map_one]; rfl
  have hJa : PowerSeries.map φ (evalZPS laurentT 0 (JProd 1)) = evalZPS a 0 (JProd (1 : Kˣ)) := by
    rw [map_evalZPS, laurentEvalHom_laurentT, mapTheta_JProd, map_one]
  have hWa : PowerSeries.map φ (evalZPS laurentT 0 (WNum 1)) = evalZPS a 0 (WNum (1 : Kˣ)) := by
    rw [map_evalZPS, laurentEvalHom_laurentT, hW]
  have hJ1 : mapTheta φ (JProd (1 : (LaurentPolynomial ℤ)ˣ)) = JProd (1 : Kˣ) := by
    rw [mapTheta_JProd, map_one]
  have hJa' : mapTheta φ (JProd laurentT) = JProd a := by
    rw [mapTheta_JProd, laurentEvalHom_laurentT]
  have hJai' : mapTheta φ (JProd laurentT⁻¹) = JProd a⁻¹ := by
    rw [mapTheta_JProd, map_inv, laurentEvalHom_laurentT]
  have hC : mapTheta φ (C (laurentT : LaurentPolynomial ℤ)) = C (a : K) := by
    have := mapTheta_monomial φ 0 0 (laurentT : LaurentPolynomial ℤ)
    have ht : φ (laurentT : LaurentPolynomial ℤ) = (a : K) := by
      change laurentEvalHom a (LaurentPolynomial.T 1) = (a : K)
      rw [laurentEvalHom_T, zpow_one]
    simpa [C, ht] using this
  simp only [map_sub, map_mul, map_pow] at hmap
  change mapTheta φ (embedPS _) * mapTheta φ (WNum 1) - mapTheta φ (embedPS _) * mapTheta φ (JProd 1) ^ 2 =
    mapTheta φ (C _) * mapTheta φ (embedPS _) * mapTheta φ (JProd laurentT) * mapTheta φ (JProd laurentT⁻¹) at hmap
  rw [mapTheta_embedPS, mapTheta_embedPS, mapTheta_embedPS, map_pow, map_pow,
    hJa, hWa, map_eulerProd, hW, hJ1, hC, hJa', hJai'] at hmap
  exact hmap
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

section LocalK
variable {K : Type*} [CommRing K]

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

noncomputable def lambertPS (a : K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc 1 n, PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ m * invOneSubPS a m)

end LocalK


private lemma gePartGF_one_zero_eq_partGF :
    gePartGF (1 : ℚ) 0 = PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ) := by
  ext n; rw [gePartGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hfilt : (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, 0 < x) = Finset.univ := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro x hx; exact p.parts_pos hx
  rw [hfilt]; simp

private lemma eulerProd_mul_partGF_direct :
    eulerProd (K := ℚ) * (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)) = 1 := by
  have h := qpochPS_mul_gePartGF (1 : ℚ) 0
  rw [qpochPS_one, gePartGF_one_zero_eq_partGF] at h
  simpa [qpochPSFin] using h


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
noncomputable def partGF : PowerSeries ℚ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
noncomputable def DeltaPS : PowerSeries ℚ := PowerSeries.X * (eulerProd (K := ℚ)) ^ 24
lemma partGF_coeff (n : ℕ) :
    PowerSeries.coeff n partGF = (Fintype.card (Nat.Partition n) : ℚ) :=
  PowerSeries.coeff_mk n _
lemma C_mul_eq_smul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    PowerSeries.C c * f = c • f := by
  ext n; simp [PowerSeries.coeff_C_mul]
lemma eulerProd_mul_partGF : eulerProd (K := ℚ) * partGF = 1 := eulerProd_mul_partGF_direct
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
lemma evalZCoeff_neg {K : Type*} [CommRing K] (a : Kˣ) (k : ℤ) (f : ThetaSeries K) (n : ℤ) :
    evalZCoeff a k (-f) n = -evalZCoeff a k f n := by
  have h := evalZCoeff_add a k f (-f) n
  rw [add_neg_cancel] at h
  have hz : evalZCoeff a k (0 : ThetaSeries K) n = 0 := by
    classical rw [evalZCoeff_eq_sum a k 0 n ∅]
    · simp
    · intro m hm; exact absurd rfl hm
  rw [hz] at h; exact eq_neg_of_add_eq_zero_right h.symm
lemma evalZCoeff_sub {K : Type*} [CommRing K] (a : Kˣ) (s : ℤ) (f g : ThetaSeries K) (n : ℤ) :
    evalZCoeff a s (f - g) n = evalZCoeff a s f n - evalZCoeff a s g n := by
  rw [sub_eq_add_neg, evalZCoeff_add, evalZCoeff_neg, sub_eq_add_neg]
lemma deltaPS_smul {K : Type*} [CommRing K] (a : K) (f : PowerSeries K) :
    deltaPS (a • f) = a • deltaPS f := by
  ext n; simp [deltaPS_coeff]; ring
private lemma deltaPS_qpochPSFin_one (M : ℕ) :
    deltaPS (qpochPSFin (1 : ℚ) M) =
      -(qpochPSFin (1 : ℚ) M *
        ∑ j ∈ Finset.range M, ((j + 1 : ℚ) • PowerSeries.X ^ (j + 1)) * invOneSubPS (1 : ℚ) (j + 1)) := by
  induction M with
  | zero => simp [qpochPSFin, deltaPS_one]
  | succ M ih =>
    rw [qpochPSFin_succ, deltaPS_mul, ih, deltaPS_sub, deltaPS_one, map_one, one_mul,
      deltaPS_X_pow, zero_sub, Finset.sum_range_succ, mul_add]
    have hcan : (1 - PowerSeries.C (1 : ℚ) * PowerSeries.X ^ (M + 1)) * invOneSubPS (1 : ℚ) (M + 1) = 1 :=
      one_sub_mul_invOneSubPS (1 : ℚ) (Nat.succ_pos M)
    rw [map_one, one_mul] at hcan
    have hsm : PowerSeries.C ((M + 1 : ℕ) : ℚ) * PowerSeries.X ^ (M + 1) =
        ((M + 1 : ℚ) • (PowerSeries.X : PowerSeries ℚ) ^ (M + 1)) := by
      rw [C_mul_eq_smul]; push_cast; rfl
    rw [hsm]
    calc -(qpochPSFin (1 : ℚ) M * ∑ j ∈ Finset.range M, ((j + 1 : ℚ) • PowerSeries.X ^ (j + 1)) * invOneSubPS (1 : ℚ) (j + 1)) *
            (1 - PowerSeries.X ^ (M + 1)) +
          qpochPSFin (1 : ℚ) M * -(((M + 1 : ℚ) • PowerSeries.X ^ (M + 1)))
        = -(qpochPSFin (1 : ℚ) M * (1 - PowerSeries.X ^ (M + 1)) *
            ∑ j ∈ Finset.range M, ((j + 1 : ℚ) • PowerSeries.X ^ (j + 1)) * invOneSubPS (1 : ℚ) (j + 1)) +
          -(qpochPSFin (1 : ℚ) M * ((1 - PowerSeries.X ^ (M + 1)) * invOneSubPS (1 : ℚ) (M + 1)) *
            (((M + 1 : ℚ) • PowerSeries.X ^ (M + 1)))) := by
          rw [hcan]; ring
      _ = _ := by ring
private lemma coeff_lambert_sigma1 (n : ℕ) :
    PowerSeries.coeff n (∑ j ∈ Finset.range n,
      ((j + 1 : ℚ) • PowerSeries.X ^ (j + 1)) * invOneSubPS (1 : ℚ) (j + 1)) =
    PowerSeries.coeff n (sigmaPS 1) := by
  rw [map_sum, sigmaPS_coeff]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, sigmaNat, pow_one, Nat.cast_sum]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        PowerSeries.coeff (k + 1) (((j + 1 : ℚ) • PowerSeries.X ^ (j + 1)) * invOneSubPS (1 : ℚ) (j + 1)) =
        if (j + 1) ∣ (k + 1) then (j + 1 : ℚ) else 0 := fun j hj => by
      have hle : j + 1 ≤ k + 1 := Finset.mem_range.1 hj
      rw [smul_mul_assoc, map_smul, PowerSeries.coeff_X_pow_mul', if_pos hle, smul_eq_mul,
        invOneSubPS_coeff (1 : ℚ) (Nat.succ_pos j)]
      have hdvd : (j + 1) ∣ (k + 1 - (j + 1)) ↔ (j + 1) ∣ (k + 1) := by
        constructor
        · rintro ⟨c, hc⟩; exact ⟨c + 1, by rw [mul_add_one]; omega⟩
        · rintro ⟨c, hc⟩; exact ⟨c - 1, by
            have hc1 : 1 ≤ c := by nlinarith
            have : (j + 1) * (c - 1) + (j + 1) = (j + 1) * c := by
              rw [← mul_add_one, Nat.sub_add_cancel hc1]
            omega⟩
      simp only [hdvd]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.1 hj
      exact Nat.mem_divisors.2 ⟨hj'.2, Nat.succ_ne_zero k⟩
    · intro _ _ _ _ h; omega
    · intro d hd
      have hd' := Nat.mem_divisors.1 hd
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (Nat.succ_pos k)
      have hle : d ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hd'.1
      exact ⟨d - 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rw [Nat.sub_add_cancel hpos]; exact hd'.1⟩,
        Nat.sub_add_cancel hpos⟩
    · intro j _; push_cast; rfl
theorem deltaPS_eulerProd : deltaPS (eulerProd (K := ℚ)) = -sigmaPS 1 * eulerProd := by
  ext n
  rw [deltaPS_coeff, ← qpochPS_one, ← qpochPSFin_coeff_eq_qpochPS (1 : ℚ) (M := n + 1) (Nat.lt_succ_self n)]
  have hc := congrArg (PowerSeries.coeff n) (deltaPS_qpochPSFin_one (n + 1))
  rw [deltaPS_coeff] at hc
  rw [hc, neg_mul, map_neg, map_neg]; refine congrArg Neg.neg ?_
  rw [ps_coeff_mul, ps_coeff_mul]
  rw [← Finset.sum_range_reflect (fun i => PowerSeries.coeff i (sigmaPS 1) * PowerSeries.coeff (n - i) (qpochPS 1))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < n + 1 := Finset.mem_range.1 hi
  rw [Nat.add_sub_cancel, show n - (n - i) = i by omega,
    qpochPSFin_coeff_eq_qpochPS (1 : ℚ) (M := n + 1) hlt, mul_comm]
  refine congrArg (· * PowerSeries.coeff i (qpochPS 1)) ?_
  have hsub : PowerSeries.coeff (n - i) (∑ j ∈ Finset.range (n + 1),
        ((j + 1 : ℚ) • PowerSeries.X ^ (j + 1)) * invOneSubPS (1 : ℚ) (j + 1)) =
      PowerSeries.coeff (n - i) (∑ j ∈ Finset.range (n - i),
        ((j + 1 : ℚ) • PowerSeries.X ^ (j + 1)) * invOneSubPS (1 : ℚ) (j + 1)) := by
    rw [map_sum, map_sum]; symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
    have hgt : n - i < j + 1 := by rw [Finset.mem_range] at hnot; omega
    rw [smul_mul_assoc, map_smul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]
  rw [hsub, coeff_lambert_sigma1]
theorem deltaPS_partGF : deltaPS partGF = sigmaPS 1 * partGF := by
  have h := congrArg deltaPS eulerProd_mul_partGF
  rw [deltaPS_mul, deltaPS_eulerProd, deltaPS_one] at h
  have hmul := congrArg (partGF * ·) h
  rw [mul_zero, mul_add] at hmul
  have heu : partGF * eulerProd (K := ℚ) = 1 := by rw [mul_comm]; exact eulerProd_mul_partGF
  have h1 : partGF * (-sigmaPS 1 * eulerProd * partGF) = -sigmaPS 1 * partGF := by
    calc partGF * (-sigmaPS 1 * eulerProd * partGF)
        = -sigmaPS 1 * (partGF * eulerProd) * partGF := by ring
      _ = -sigmaPS 1 * partGF := by rw [heu, mul_one]
  have h2 : partGF * (eulerProd * deltaPS partGF) = deltaPS partGF := by
    rw [← mul_assoc, heu, one_mul]
  rw [h1, h2] at hmul
  calc deltaPS partGF = (-sigmaPS 1 * partGF + deltaPS partGF) + sigmaPS 1 * partGF := by ring
    _ = sigmaPS 1 * partGF := by rw [hmul, zero_add]
theorem deltaPS_DeltaPS : deltaPS DeltaPS = E2 * DeltaPS := by
  unfold DeltaPS E2
  rw [deltaPS_mul, deltaPS_pow, deltaPS_eulerProd, show (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 by simp,
    deltaPS_X_pow 1, pow_one, Nat.cast_one, map_one, one_mul]
  rw [← C_mul_eq_smul]
  have h24 : (eulerProd (K := ℚ)) ^ 24 = (eulerProd (K := ℚ)) ^ 23 * eulerProd := by ring
  rw [h24]; push_cast; ring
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
private lemma derivU_qpochPS_exp (a : ℚ) :
    derivU (qpochPS (expPS a)) =
      -(PowerSeries.C (PowerSeries.C a) * qpochPS (expPS a) * lambertPS (expPS a)) := by
  have hd1 : derivU (1 : PowerSeries (PowerSeries ℚ)) = 0 := by
    refine PowerSeries.ext fun n => ?_
    rw [derivU, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    split_ifs
    · rw [show (1 : PowerSeries ℚ) = PowerSeries.C 1 from (map_one PowerSeries.C).symm]; exact dPS_C 1
    · exact map_zero dPS
  have hfin : ∀ M : ℕ, derivU (qpochPSFin (expPS a) M) =
      -(PowerSeries.C (PowerSeries.C a) * qpochPSFin (expPS a) M *
        ∑ j ∈ Finset.range M, PowerSeries.C (expPS a) * PowerSeries.X ^ (j + 1) * invOneSubPS (expPS a) (j + 1)) := by
    intro M; induction M with
    | zero =>
      simp only [qpochPSFin, Finset.range_zero, Finset.prod_empty, Finset.sum_empty, mul_zero, neg_zero]
      exact hd1
    | succ M ih =>
      rw [qpochPSFin_succ, derivU_mul, ih, derivU_sub, derivU_mul, derivU_C, derivative_expPS]
      have hdX : derivU ((PowerSeries.X : PowerSeries (PowerSeries ℚ)) ^ (M + 1)) = 0 := by
        refine PowerSeries.ext fun n => ?_
        rw [derivU, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_zero]
        split_ifs
        · rw [show (1 : PowerSeries ℚ) = PowerSeries.C 1 from (map_one PowerSeries.C).symm]; exact dPS_C 1
        · exact map_zero dPS
      rw [hd1, hdX, mul_zero, add_zero, zero_sub, Finset.sum_range_succ, mul_add]
      have hcan := one_sub_mul_invOneSubPS (expPS a) (Nat.succ_pos M)
      rw [map_mul]
      calc -(PowerSeries.C (PowerSeries.C a) * qpochPSFin (expPS a) M *
              ∑ j ∈ Finset.range M, PowerSeries.C (expPS a) * PowerSeries.X ^ (j + 1) * invOneSubPS (expPS a) (j + 1)) *
              (1 - PowerSeries.C (expPS a) * PowerSeries.X ^ (M + 1)) +
            qpochPSFin (expPS a) M * -(PowerSeries.C (PowerSeries.C a) * PowerSeries.C (expPS a) * PowerSeries.X ^ (M + 1))
          = -(PowerSeries.C (PowerSeries.C a) * qpochPSFin (expPS a) M * (1 - PowerSeries.C (expPS a) * PowerSeries.X ^ (M + 1)) *
              ∑ j ∈ Finset.range M, PowerSeries.C (expPS a) * PowerSeries.X ^ (j + 1) * invOneSubPS (expPS a) (j + 1)) +
            -(PowerSeries.C (PowerSeries.C a) * qpochPSFin (expPS a) M *
              ((1 - PowerSeries.C (expPS a) * PowerSeries.X ^ (M + 1)) * invOneSubPS (expPS a) (M + 1)) *
              (PowerSeries.C (expPS a) * PowerSeries.X ^ (M + 1))) := by rw [hcan]; ring
        _ = _ := by ring
  refine PowerSeries.ext fun j => ?_
  rw [derivU, PowerSeries.coeff_mk, ← qpochPSFin_coeff_eq_qpochPS (expPS a) (M := j + 1) (Nat.lt_succ_self j)]
  have hc := congrArg (PowerSeries.coeff j) (hfin (j + 1))
  rw [derivU, PowerSeries.coeff_mk] at hc
  rw [hc, map_neg, map_neg]; refine congrArg Neg.neg ?_
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  refine congrArg (PowerSeries.C a * ·) ?_
  rw [ps_coeff_mul, ps_coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < j + 1 := Finset.mem_range.1 hi
  rw [qpochPSFin_coeff_eq_qpochPS (expPS a) hlt]
  refine congrArg (PowerSeries.coeff i (qpochPS (expPS a)) * ·) ?_
  rw [lambertPS, PowerSeries.coeff_mk, map_sum]
  have hre : ∑ l ∈ Finset.range (j + 1),
        PowerSeries.coeff (j - i) (PowerSeries.C (expPS a) * PowerSeries.X ^ (l + 1) * invOneSubPS (expPS a) (l + 1)) =
      ∑ l ∈ Finset.Icc 1 (j + 1),
        PowerSeries.coeff (j - i) (PowerSeries.C (expPS a) * PowerSeries.X ^ l * invOneSubPS (expPS a) l) := by
    refine Finset.sum_bij (fun l _ => l + 1) ?_ ?_ ?_ ?_
    · intro l hl; exact Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hl; omega⟩
    · intro _ _ _ _ h; omega
    · intro l hl; have := Finset.mem_Icc.1 hl; exact ⟨l - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro _ _; rfl
  rw [hre]; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun l hl hnot => ?_
  have hgt : j - i < l := by rw [Finset.mem_Icc] at hnot; have := Finset.mem_Icc.1 hl; omega
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
lemma coeffU_lambert_sub (k : ℕ) :
    coeffU k (lambertPS (expPS 1) - lambertPS (expPS (-1))) =
      if Odd k then ((2 : ℚ) / (k.factorial : ℚ)) • sigmaPS k else 0 := by
  ext n
  rw [coeffU_sub, map_sub, coeffU_coeff, coeffU_coeff, lambertPS, lambertPS,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum, map_sum, ← Finset.sum_sub_distrib]
  cases n with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    split_ifs <;> simp
  | succ m =>
    have hterm : ∀ l ∈ Finset.Icc 1 (m + 1),
        PowerSeries.coeff k (PowerSeries.coeff (m + 1) (PowerSeries.C (expPS 1) * PowerSeries.X ^ l * invOneSubPS (expPS 1) l)) -
        PowerSeries.coeff k (PowerSeries.coeff (m + 1) (PowerSeries.C (expPS (-1)) * PowerSeries.X ^ l * invOneSubPS (expPS (-1)) l)) =
        if l ∣ (m + 1) then
          (if Odd k then ((2 : ℚ) / (k.factorial : ℚ)) * (((m + 1) / l : ℕ) : ℚ) ^ k else 0)
        else 0 := fun l hl => by
      have hl' := Finset.mem_Icc.1 hl
      rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', if_pos hl'.2, if_pos hl'.2,
        invOneSubPS_coeff (expPS 1) (by omega), invOneSubPS_coeff (expPS (-1)) (by omega)]
      have hdvd : l ∣ (m + 1 - l) ↔ l ∣ (m + 1) := by
        constructor
        · rintro ⟨c, hc⟩; exact ⟨c + 1, by rw [mul_add_one]; omega⟩
        · rintro ⟨c, hc⟩; exact ⟨c - 1, by
            have hc1 : 1 ≤ c := by nlinarith
            have : l * (c - 1) + l = l * c := by rw [← mul_add_one, Nat.sub_add_cancel hc1]
            omega⟩
      simp only [hdvd]
      by_cases h1 : l ∣ m + 1
      · rw [if_pos h1, if_pos h1, if_pos h1]
        have hq : (m + 1 - l) / l + 1 = (m + 1) / l := by
          rcases h1 with ⟨c, hc⟩
          have hc1 : 1 ≤ c := by nlinarith
          have hsub : m + 1 - l = l * (c - 1) := by
            have : l * (c - 1) + l = l * c := by rw [← mul_add_one, Nat.sub_add_cancel hc1]
            omega
          rw [hsub, hc, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
          omega
        have hp1 : expPS 1 * expPS 1 ^ ((m + 1 - l) / l) = expPS (((m + 1) / l : ℕ) : ℚ) := by
          have : expPS 1 * expPS 1 ^ ((m + 1 - l) / l) = expPS 1 ^ ((m + 1 - l) / l + 1) := by ring
          rw [this, hq]
          have hpow : ∀ r : ℕ, expPS 1 ^ r = expPS (r : ℚ) := fun r => by
            induction r with
            | zero => simp [expPS_zero]
            | succ r ih => rw [pow_succ, ih, expPS_add]; push_cast; rfl
          exact hpow _
        have hp2 : expPS (-1) * expPS (-1) ^ ((m + 1 - l) / l) = expPS (-(((m + 1) / l : ℕ) : ℚ)) := by
          have : expPS (-1) * expPS (-1) ^ ((m + 1 - l) / l) = expPS (-1) ^ ((m + 1 - l) / l + 1) := by ring
          rw [this, hq]
          have hpow : ∀ r : ℕ, expPS (-1) ^ r = expPS (-(r : ℚ)) := fun r => by
            induction r with
            | zero => simp [expPS_zero]
            | succ r ih => rw [pow_succ, ih, expPS_add]; push_cast; congr 1; ring
          exact hpow _
        rw [hp1, hp2, expPS_coeff, expPS_coeff]
        split_ifs with hodd
        · rw [Odd.neg_pow hodd]; ring
        · have heven : Even k := Nat.not_odd_iff_even.1 hodd
          rw [Even.neg_pow heven, sub_self]
      · rw [if_neg h1, if_neg h1, if_neg h1]; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    split_ifs with hodd
    · simp only [map_smul, sigmaPS_coeff, Nat.succ_ne_zero, ↓reduceIte, sigmaNat, smul_eq_mul,
        Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
      refine Finset.sum_bij (fun l _ => (m + 1) / l) ?_ ?_ ?_ ?_
      · intro l hl
        have hl' := Finset.mem_filter.1 hl
        exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hl'.2, Nat.succ_ne_zero m⟩
      · intro l₁ hl₁ l₂ hl₂ heq
        have h1 := (Finset.mem_filter.1 hl₁).2
        have h2 := (Finset.mem_filter.1 hl₂).2
        have hm1 : l₁ * ((m + 1) / l₁) = m + 1 := Nat.mul_div_cancel' h1
        have hm2 : l₂ * ((m + 1) / l₂) = m + 1 := Nat.mul_div_cancel' h2
        have hpos : 0 < (m + 1) / l₁ := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) h1) (Finset.mem_Icc.1 (Finset.mem_filter.1 hl₁).1).1
        rw [heq] at hm1; exact Nat.eq_of_mul_eq_mul_right (by omega) (hm1.trans hm2.symm)
      · intro d hd
        have hd' := Nat.mem_divisors.1 hd
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (Nat.succ_pos m)
        have hle : d ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hd'.1
        refine ⟨(m + 1) / d, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.div_pos hle hpos, Nat.div_le_self _ _⟩,
          Nat.div_dvd_of_dvd hd'.1⟩, Nat.div_div_self hd'.1 (Nat.succ_ne_zero m)⟩
      · intro _ _; rfl
    · simp
lemma derivU_qpochU :
    derivU qpochU = -qpochU * (lambertPS (expPS 1) - lambertPS (expPS (-1))) := by
  unfold qpochU
  rw [derivU_mul, derivU_qpochPS_exp 1, derivU_qpochPS_exp (-1)]
  simp only [map_one, map_neg, one_mul, neg_mul, neg_neg]
  ring
noncomputable def S_u : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.C (expPS (-1 / 2)) * (-evalU (JProd (1 : ℚˣ))) * embedQ (partGF ^ 2)
noncomputable def twoSinhHalf : PowerSeries ℚ := expPS (1 / 2) - expPS (-1 / 2)
private lemma twoSinhHalf_coeff_zero : PowerSeries.coeff 0 twoSinhHalf = 0 := by
  rw [twoSinhHalf, map_sub, expPS_coeff, expPS_coeff]; norm_num
private lemma twoSinhHalf_coeff_one : PowerSeries.coeff 1 twoSinhHalf = 1 := by
  rw [twoSinhHalf, map_sub, expPS_coeff, expPS_coeff]; norm_num
lemma S_u_eq : S_u = PowerSeries.C twoSinhHalf * qpochU * embedQ (partGF ^ 2) := by
  unfold S_u twoSinhHalf
  rw [evalU_JProd_one]
  calc PowerSeries.C (expPS (-1 / 2)) * -(PowerSeries.C (1 - expPS 1) * qpochU) * embedQ (partGF ^ 2)
      = (PowerSeries.C (expPS (-1 / 2)) * PowerSeries.C (-(1 - expPS 1))) * qpochU * embedQ (partGF ^ 2) := by
        rw [map_neg]; ring
    _ = _ := by
        rw [← map_mul, neg_sub, mul_sub, mul_one, expPS_add, show (-1 / 2 : ℚ) + 1 = 1 / 2 by ring]
lemma derivU_S_u_mul :
    PowerSeries.C twoSinhHalf * derivU S_u =
      PowerSeries.C (dPS twoSinhHalf) * S_u -
      PowerSeries.C twoSinhHalf * S_u * (lambertPS (expPS 1) - lambertPS (expPS (-1))) := by
  rw [S_u_eq, derivU_mul, derivU_mul, derivU_C, derivU_qpochU, derivU_embedQ, mul_zero, add_zero]
  ring
private def bernCoeff : ℕ → ℚ
  | 0 => 1
  | 2 => 1 / 12
  | 4 => -1 / 720
  | 6 => 1 / 30240
  | 8 => -1 / 1209600
  | 10 => 1 / 47900160
  | 12 => -691 / 1307674368000
  | 14 => 1 / 74724249600
  | _ => 0
private lemma twoSinhHalf_mul_bern (m : ℕ) (hm : m ≤ 15) :
    ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i twoSinhHalf * bernCoeff (m - i) =
      if m = 0 then 0 else PowerSeries.coeff (m - 1) (dPS twoSinhHalf) := by
  have hcoeff : ∀ j, PowerSeries.coeff j twoSinhHalf =
      ((1 / 2 : ℚ) ^ j - (-1 / 2 : ℚ) ^ j) / (j.factorial : ℚ) := fun j => by
    simp [twoSinhHalf, expPS_coeff, sub_div]
  have hder : ∀ j, PowerSeries.coeff j (dPS twoSinhHalf) =
      ((1 / 2 : ℚ) ^ (j + 1) - (-1 / 2 : ℚ) ^ (j + 1)) / (j.factorial : ℚ) := fun j => by
    rw [dPS_coeff, hcoeff (j + 1), Nat.factorial_succ]
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    have hj1 : ((j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    push_cast; field_simp [hj0, hj1]
  interval_cases m <;>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hcoeff, hder,
      bernCoeff, Nat.factorial] <;> norm_num
noncomputable def eSer : ℕ → PowerSeries ℚ
  | 2 => (1 / 12 : ℚ) • E2
  | 4 => (-1 / 720 : ℚ) • E4
  | 6 => (1 / 30240 : ℚ) • E6
  | 8 => (-1 / 1209600 : ℚ) • E8
  | 10 => (1 / 47900160 : ℚ) • E10
  | 12 => (-691 / 1307674368000 : ℚ) • E12
  | 14 => (1 / 74724249600 : ℚ) • E14
  | _ => 0
private lemma bernCoeff_sub_sigma (r : ℕ) (hr : 1 ≤ r) (hr14 : r ≤ 14) :
    PowerSeries.C (bernCoeff r) - (if Odd (r - 1) then ((2 : ℚ) / ((r - 1).factorial : ℚ)) • sigmaPS (r - 1) else 0) =
      eSer r := by
  interval_cases r <;>
    simp only [bernCoeff, eSer, E2, E4, E6, E8, E10, E12, E14, Nat.factorial,
      show ¬ Odd (0 : ℕ) by decide, show Odd (1 : ℕ) by decide, show ¬ Odd (2 : ℕ) by decide,
      show Odd (3 : ℕ) by decide, show ¬ Odd (4 : ℕ) by decide, show Odd (5 : ℕ) by decide,
      show ¬ Odd (6 : ℕ) by decide, show Odd (7 : ℕ) by decide, show ¬ Odd (8 : ℕ) by decide,
      show Odd (9 : ℕ) by decide, show ¬ Odd (10 : ℕ) by decide, show Odd (11 : ℕ) by decide,
      show ¬ Odd (12 : ℕ) by decide, show Odd (13 : ℕ) by decide,
      ↓reduceIte, sub_zero, map_zero] <;>
    (ext n; simp [PowerSeries.coeff_C, PowerSeries.coeff_one]; split_ifs <;> ring)
theorem coeffU_S_u_rec (j : ℕ) (hj : j ≤ 15) :
    ((j : ℚ) - 1) • coeffU j S_u = ∑ r ∈ Finset.Icc 1 j, eSer r * coeffU (j - r) S_u := by
  let B : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.C (PowerSeries.mk fun m => bernCoeff m) -
      PowerSeries.C PowerSeries.X * (lambertPS (expPS 1) - lambertPS (expPS (-1)))
  have hB_eq : ∀ m ≤ 15, coeffU m (PowerSeries.C twoSinhHalf * PowerSeries.C (PowerSeries.mk fun k => bernCoeff k)) =
      coeffU m (PowerSeries.C PowerSeries.X * PowerSeries.C (dPS twoSinhHalf)) := by
    intro m hm
    rw [← map_mul, ← map_mul, coeffU_C, coeffU_C]; congr 1
    rw [ps_coeff_mul]
    simp_rw [PowerSeries.coeff_mk]
    rw [twoSinhHalf_mul_bern m hm]
    cases m with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k => simp [PowerSeries.coeff_succ_X_mul]
  have hzero : ∀ m ≤ 16, coeffU m (PowerSeries.C twoSinhHalf * (PowerSeries.C PowerSeries.X * derivU S_u - B * S_u)) = 0 := by
    intro m hm
    have hrew : PowerSeries.C twoSinhHalf * (PowerSeries.C PowerSeries.X * derivU S_u - B * S_u) =
        (PowerSeries.C PowerSeries.X * PowerSeries.C (dPS twoSinhHalf) -
          PowerSeries.C twoSinhHalf * PowerSeries.C (PowerSeries.mk fun k => bernCoeff k)) * S_u := by
      have h1 := congrArg (PowerSeries.C PowerSeries.X * ·) derivU_S_u_mul
      dsimp only [B]
      calc PowerSeries.C twoSinhHalf *
              (PowerSeries.C PowerSeries.X * derivU S_u -
                (PowerSeries.C (PowerSeries.mk fun k => bernCoeff k) -
                  PowerSeries.C PowerSeries.X * (lambertPS (expPS 1) - lambertPS (expPS (-1)))) * S_u)
          = PowerSeries.C PowerSeries.X * (PowerSeries.C twoSinhHalf * derivU S_u) -
            PowerSeries.C twoSinhHalf * PowerSeries.C (PowerSeries.mk fun k => bernCoeff k) * S_u +
            PowerSeries.C PowerSeries.X * (PowerSeries.C twoSinhHalf * S_u *
              (lambertPS (expPS 1) - lambertPS (expPS (-1)))) := by ring
        _ = _ := by rw [derivU_S_u_mul]; ring
    rw [hrew, coeffU_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    by_cases h16 : i ≤ 15
    · rw [coeffU_sub, hB_eq i h16, sub_self, zero_mul]
    · have him : m - i = 0 := by omega
      rw [him]
      have hS0 : coeffU 0 S_u = 0 := by
        rw [S_u_eq, coeffU_mul, Finset.sum_range_one, coeffU_mul, Finset.sum_range_one, coeffU_C]
        have h0 : PowerSeries.coeff 0 twoSinhHalf = 0 := twoSinhHalf_coeff_zero
        rw [h0, map_zero, zero_mul, zero_mul]
      rw [hS0, mul_zero]
  let D := PowerSeries.C PowerSeries.X * derivU S_u - B * S_u
  have hD : ∀ k ≤ 15, coeffU k D = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hz := hzero (k + 1) (by omega)
      change coeffU (k + 1) (PowerSeries.C twoSinhHalf * D) = 0 at hz
      rw [coeffU_mul, Finset.sum_range_succ'] at hz
      have h0 : coeffU 0 (PowerSeries.C twoSinhHalf) = 0 := by
        rw [coeffU_C, twoSinhHalf_coeff_zero, map_zero]
      rw [h0, zero_mul, add_zero] at hz
      rw [Finset.sum_range_succ'] at hz
      have h1 : coeffU 1 (PowerSeries.C twoSinhHalf) = 1 := by
        rw [coeffU_C, twoSinhHalf_coeff_one, map_one]
      have hrest : ∑ x ∈ Finset.range k, coeffU (x + 2) (PowerSeries.C twoSinhHalf) * coeffU (k + 1 - (x + 2)) D = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hlt : k + 1 - (x + 2) < k := by have := Finset.mem_range.1 hx; omega
        rw [ih _ hlt (by omega), mul_zero]
      rw [h1, one_mul, Nat.add_sub_add_right, hrest, zero_add] at hz
      exact hz
  have hDj := hD j hj
  dsimp only [D] at hDj
  rw [coeffU_sub, coeffU_mul, coeffU_mul] at hDj
  have hL : ∑ i ∈ Finset.range (j + 1), coeffU i (PowerSeries.C PowerSeries.X) * coeffU (j - i) (derivU S_u) =
      (j : ℚ) • coeffU j S_u := by
    cases j with
    | zero =>
      rw [zero_add, Finset.sum_range_one, coeffU_C, PowerSeries.coeff_zero_X, map_zero, zero_mul,
        Nat.cast_zero, zero_smul]
    | succ k =>
      rw [Finset.sum_eq_single 1]
      · rw [coeffU_C, PowerSeries.coeff_one_X, map_one, one_mul, Nat.succ_sub_one, coeffU_derivU]
        push_cast; rfl
      · intro i _ hi
        rw [coeffU_C, PowerSeries.coeff_X, if_neg hi, map_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
  have hB0 : coeffU 0 B = 1 := by
    dsimp only [B]
    rw [coeffU_sub, coeffU_C, PowerSeries.coeff_mk, coeffU_mul, Finset.sum_range_one, coeffU_C]
    simp [bernCoeff]
  have hBr : ∀ r, 1 ≤ r → r ≤ 14 → coeffU r B = eSer r := fun r hr1 hr14 => by
    dsimp only [B]
    rw [coeffU_sub, coeffU_C, PowerSeries.coeff_mk, coeffU_mul]
    have hX : ∑ i ∈ Finset.range (r + 1), coeffU i (PowerSeries.C PowerSeries.X) *
        coeffU (r - i) (lambertPS (expPS 1) - lambertPS (expPS (-1))) =
        coeffU (r - 1) (lambertPS (expPS 1) - lambertPS (expPS (-1))) := by
      rw [Finset.sum_eq_single 1]
      · rw [coeffU_C, PowerSeries.coeff_one_X, map_one, one_mul]
      · intro i _ hi; rw [coeffU_C, PowerSeries.coeff_X, if_neg hi, map_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.2 (by omega)) hnot
    rw [hX, coeffU_lambert_sub, bernCoeff_sub_sigma r hr1 hr14]
  rw [hL, Finset.sum_range_succ', hB0, one_mul, Nat.sub_zero] at hDj
  have hsum : ∑ x ∈ Finset.range j, coeffU (x + 1) B * coeffU (j - (x + 1)) S_u =
      ∑ r ∈ Finset.Icc 1 j, eSer r * coeffU (j - r) S_u := by
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx; exact Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hx; omega⟩
    · intro _ _ _ _ h; omega
    · intro r hr; have := Finset.mem_Icc.1 hr; exact ⟨r - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro x hx
      by_cases h14 : x + 1 ≤ 14
      · rw [hBr (x + 1) (by omega) h14]
      · have hj15 : j = 15 := by have := Finset.mem_range.1 hx; omega
        have hx14 : x = 14 := by have := Finset.mem_range.1 hx; omega
        subst hj15 hx14
        have hS0 : coeffU 0 S_u = 0 := by
          rw [S_u_eq, coeffU_mul, Finset.sum_range_one, coeffU_mul, Finset.sum_range_one, coeffU_C,
            twoSinhHalf_coeff_zero, map_zero, zero_mul, zero_mul]
        simp [hS0]
  rw [hsum] at hDj
  have hsub : ((j : ℚ) - 1) • coeffU j S_u = (j : ℚ) • coeffU j S_u - coeffU j S_u := by
    rw [sub_smul, one_smul]
  rw [hsub]
  have := sub_eq_zero.1 hDj
  calc (j : ℚ) • coeffU j S_u - coeffU j S_u
      = (∑ r ∈ Finset.Icc 1 j, eSer r * coeffU (j - r) S_u + coeffU j S_u) - coeffU j S_u := by rw [this]
    _ = ∑ r ∈ Finset.Icc 1 j, eSer r * coeffU (j - r) S_u := by ring
lemma coeffU_S_u_zero : coeffU 0 S_u = 0 := by
  rw [S_u_eq, coeffU_mul, Finset.sum_range_one, coeffU_mul, Finset.sum_range_one, coeffU_C,
    twoSinhHalf_coeff_zero, map_zero, zero_mul, zero_mul]
lemma coeffU_S_u_one : coeffU 1 S_u = 1 := by
  have hq0 : coeffU 0 qpochU = eulerProd ^ 2 := by
    unfold qpochU
    rw [coeffU_mul, Finset.sum_range_one]
    have hq : ∀ a : ℚ, coeffU 0 (qpochPS (expPS a)) = eulerProd := fun a => by
      ext n
      rw [coeffU_coeff, ← qpochPSFin_coeff_eq_qpochPS (expPS a) (M := n + 1) (Nat.lt_succ_self n),
        ← qpochPS_one, ← qpochPSFin_coeff_eq_qpochPS (1 : ℚ) (M := n + 1) (Nat.lt_succ_self n)]
      have hmap : PowerSeries.map (PowerSeries.constantCoeff) (qpochPSFin (expPS a) (n + 1)) = qpochPSFin (1 : ℚ) (n + 1) := by
        unfold qpochPSFin; rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_sub, map_one, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X]
        have : PowerSeries.constantCoeff (expPS a) = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, expPS_coeff]; simp
        rw [this]
      simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hmap
    rw [hq 1, hq (-1), sq]
  rw [S_u_eq, coeffU_mul, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, coeffU_embedQ, one_ne_zero, ↓reduceIte, mul_zero, zero_add]
  rw [coeffU_mul, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : coeffU 0 (PowerSeries.C twoSinhHalf) = 0 := by
    rw [coeffU_C, twoSinhHalf_coeff_zero, map_zero]
  have h1 : coeffU 1 (PowerSeries.C twoSinhHalf) = 1 := by
    rw [coeffU_C, twoSinhHalf_coeff_one, map_one]
  rw [h0, zero_mul, zero_add, h1, one_mul, hq0]
  calc eulerProd ^ 2 * partGF ^ 2 = (eulerProd * partGF) ^ 2 := by ring
    _ = 1 := by rw [eulerProd_mul_partGF, one_pow]
lemma coeffU_S_u_even : ∀ k ≤ 7, coeffU (2 * k) S_u = 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact coeffU_S_u_zero
    | succ m =>
      have hrec := coeffU_S_u_rec (2 * (m + 1)) (by omega)
      have hsum0 : ∑ r ∈ Finset.Icc 1 (2 * (m + 1)), eSer r * coeffU (2 * (m + 1) - r) S_u = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr' := Finset.mem_Icc.1 hr
        rcases Nat.even_or_odd r with ⟨t, ht⟩ | hodd
        · have ht1 : 1 ≤ t := by omega
          have hlt : m + 1 - t < m + 1 := by omega
          have heq : 2 * (m + 1) - r = 2 * (m + 1 - t) := by omega
          rw [heq, ih (m + 1 - t) hlt (by omega), mul_zero]
        · have he0 : eSer r = 0 := by
            rcases hodd with ⟨t, rfl⟩
            have ht6 : t ≤ 6 := by omega
            interval_cases t <;> rfl
          rw [he0, zero_mul]
      rw [hsum0] at hrec
      have hc0 : (((2 * (m + 1) : ℕ) : ℚ) - 1) ≠ 0 := by push_cast; linarith
      exact (smul_eq_zero.1 hrec).resolve_left hc0
lemma qsmul_eq_CC (c : ℚ) (F : PowerSeries (PowerSeries ℚ)) :
    c • F = PowerSeries.C (PowerSeries.C c) * F := by
  ext n k; simp [PowerSeries.coeff_C_mul]
lemma coeff_qsmul (c : ℚ) (n : ℕ) (F : PowerSeries (PowerSeries ℚ)) :
    PowerSeries.coeff n (c • F) = c • PowerSeries.coeff n F := by
  rw [qsmul_eq_CC, PowerSeries.coeff_C_mul, C_mul_eq_smul]
private lemma sum_Icc_1_step {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 1 (n + 1), f r = (∑ r ∈ Finset.Icc 1 n, f r) + f (n + 1) :=
  Finset.sum_Icc_succ_top (by omega) f
private lemma sum_Icc_1_3 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 3, f r = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = Finset.Icc 1 (2 + 1) from rfl, sum_Icc_1_step _ 2 (by omega),
      show Finset.Icc 1 2 = Finset.Icc 1 (1 + 1) from rfl, sum_Icc_1_step _ 1 (by omega),
      Finset.Icc_self, Finset.sum_singleton]
private lemma sum_Icc_1_5 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 5, f r = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc 1 5 = Finset.Icc 1 (4 + 1) from rfl, sum_Icc_1_step _ 4 (by omega),
      show Finset.Icc 1 4 = Finset.Icc 1 (3 + 1) from rfl, sum_Icc_1_step _ 3 (by omega), sum_Icc_1_3]
private lemma sum_Icc_1_7 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 7, f r = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show Finset.Icc 1 7 = Finset.Icc 1 (6 + 1) from rfl, sum_Icc_1_step _ 6 (by omega),
      show Finset.Icc 1 6 = Finset.Icc 1 (5 + 1) from rfl, sum_Icc_1_step _ 5 (by omega), sum_Icc_1_5]
private lemma sum_Icc_1_9 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 9, f r = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [show Finset.Icc 1 9 = Finset.Icc 1 (8 + 1) from rfl, sum_Icc_1_step _ 8 (by omega),
      show Finset.Icc 1 8 = Finset.Icc 1 (7 + 1) from rfl, sum_Icc_1_step _ 7 (by omega), sum_Icc_1_7]
private lemma sum_Icc_1_11 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 11, f r = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [show Finset.Icc 1 11 = Finset.Icc 1 (10 + 1) from rfl, sum_Icc_1_step _ 10 (by omega),
      show Finset.Icc 1 10 = Finset.Icc 1 (9 + 1) from rfl, sum_Icc_1_step _ 9 (by omega), sum_Icc_1_9]
private lemma sum_Icc_1_13 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 13, f r = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [show Finset.Icc 1 13 = Finset.Icc 1 (12 + 1) from rfl, sum_Icc_1_step _ 12 (by omega),
      show Finset.Icc 1 12 = Finset.Icc 1 (11 + 1) from rfl, sum_Icc_1_step _ 11 (by omega), sum_Icc_1_11]
private lemma sum_Icc_1_15 {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ r ∈ Finset.Icc 1 15, f r = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [show Finset.Icc 1 15 = Finset.Icc 1 (14 + 1) from rfl, sum_Icc_1_step _ 14 (by omega),
      show Finset.Icc 1 14 = Finset.Icc 1 (13 + 1) from rfl, sum_Icc_1_step _ 13 (by omega), sum_Icc_1_13]
private lemma coeffU_S_u_odd_step (j : ℕ) (hj2 : 2 ≤ j) (hj15 : j ≤ 15) :
    coeffU j S_u = (((j : ℚ) - 1)⁻¹) • ∑ r ∈ Finset.Icc 1 j, eSer r * coeffU (j - r) S_u := by
  have hrec := coeffU_S_u_rec j hj15
  have hne : ((j : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj2
    linarith
  rw [← hrec, inv_smul_smul₀ hne]
lemma coeffU_S_u_3 : coeffU 3 S_u = (1 / 24 : ℚ) • E2 := by
  rw [coeffU_S_u_odd_step 3 (by omega) (by omega)]
  simp only [sum_Icc_1_3, Nat.reduceSub, eSer, coeffU_S_u_one, coeffU_S_u_zero, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  push_cast; rw [smul_smul]; norm_num
lemma coeffU_S_u_5 : coeffU 5 S_u = (1 / 1152 : ℚ) • (E2 ^ 2) - (1 / 2880 : ℚ) • E4 := by
  rw [coeffU_S_u_odd_step 5 (by omega) (by omega)]
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  simp only [sum_Icc_1_5, Nat.reduceSub, eSer, coeffU_S_u_3, coeffU_S_u_one, coeffU_S_u_zero, h2, h4,
    mul_zero, add_zero, zero_add, mul_one]
  simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  ext n; simp only [map_add, map_sub, map_smul, smul_eq_mul]; push_cast; ring
lemma coeffU_S_u_7 :
    coeffU 7 S_u = (1 / 82944 : ℚ) • (E2 ^ 3) - (1 / 69120 : ℚ) • (E2 * E4) + (1 / 181440 : ℚ) • E6 := by
  rw [coeffU_S_u_odd_step 7 (by omega) (by omega)]
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  simp only [sum_Icc_1_7, Nat.reduceSub, eSer, coeffU_S_u_5, coeffU_S_u_3, coeffU_S_u_one, coeffU_S_u_zero, h2, h4, h6,
    mul_zero, add_zero, zero_add, mul_one]
  simp only [mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
    show E2 * E2 ^ 2 = E2 ^ 3 by ring, show E4 * E2 = E2 * E4 by ring]
  ext n; simp only [map_add, map_sub, map_smul, smul_eq_mul]; push_cast; ring
theorem heat_S_u :
    let F := embedQ (eulerProd ^ 3) * S_u
    (2 : ℚ) • deltaPS F = derivU (derivU F) - (1 / 4 : ℚ) • F := by
  intro F
  have hF : F = PowerSeries.C (expPS (-1 / 2)) * (-evalU (jTheta (K := ℚ))) := by
    have hjtp : jTheta (K := ℚ) = embedPS eulerProd * JProd (1 : ℚˣ) := by
      have h := jacobi_triple_product (1 : ℚˣ) (K := ℚ)
      have h1 : scaleZ (1 : ℚˣ) (jTheta (K := ℚ)) = jTheta := by
        apply eq_iff; intro m k; rw [scaleZ_coeff]; simp
      rw [h1] at h; exact h.symm
    have hminE : 0 ≤ (embedPS (eulerProd (K := ℚ))).minSlope 0 :=
      minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
        rw [embedPS_coeff] at hne; split_ifs at hne with h
        · simp [h.1, h.2]
        · exact absurd rfl hne
    have hminJ : 0 ≤ (JProd (1 : ℚˣ) (K := ℚ)).minSlope 0 :=
      minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by linarith [JProd_support_nonneg (1 : ℚˣ) hne]
    rw [hjtp, evalU_mul hminE hminJ, evalU_embedPS]
    dsimp only [F, S_u]
    have heu : embedQ (eulerProd ^ 3) * embedQ (partGF ^ 2) = embedQ eulerProd := by
      rw [← map_mul]; congr 1
      calc eulerProd ^ 3 * partGF ^ 2 = eulerProd * (eulerProd * partGF) ^ 2 := by ring
        _ = eulerProd := by rw [eulerProd_mul_partGF, one_pow, mul_one]
    calc embedQ (eulerProd ^ 3) * (PowerSeries.C (expPS (-1 / 2)) * -evalU (JProd 1) * embedQ (partGF ^ 2))
        = PowerSeries.C (expPS (-1 / 2)) * -(embedQ (eulerProd ^ 3) * embedQ (partGF ^ 2) * evalU (JProd 1)) := by ring
      _ = _ := by rw [heu]
  have hheat := congrArg evalU (jTheta_heat (K := ℚ))
  have h2 : evalU ((2 : ThetaSeries ℚ) * deltaQ jTheta) = (2 : ℚ) • deltaPS (evalU jTheta) := by
    rw [two_mul, evalU_add, evalU_deltaQ, two_smul]
  rw [h2, evalU_sub, evalU_deltaZ, evalU_deltaZ] at hheat
  have hF_q : (2 : ℚ) • deltaPS F = PowerSeries.C (expPS (-1 / 2)) * -((2 : ℚ) • deltaPS (evalU jTheta)) := by
    rw [hF, deltaPS_mul, deltaPS_C, zero_mul, zero_add, deltaPS_neg, mul_neg, smul_neg, ← mul_smul_comm, mul_neg]
  have hF_u1 : derivU F =
      PowerSeries.C (expPS (-1 / 2)) * ((1 / 2 : ℚ) • evalU jTheta - derivU (evalU jTheta)) := by
    rw [hF, derivU_mul, derivU_C, derivative_expPS, derivU_neg, map_mul, qsmul_eq_CC]
    have hneg : PowerSeries.C (PowerSeries.C (-1 / 2 : ℚ)) = -PowerSeries.C (PowerSeries.C (1 / 2 : ℚ)) := by
      rw [← map_neg, ← map_neg]; norm_num
    rw [hneg]; ring
  have hF_u2 : derivU (derivU F) =
      PowerSeries.C (expPS (-1 / 2)) * (-(1 / 4 : ℚ) • evalU jTheta + derivU (evalU jTheta) - derivU (derivU (evalU jTheta))) := by
    rw [hF_u1, derivU_mul, derivU_C, derivative_expPS, derivU_sub, map_mul]
    have hsm : derivU ((1 / 2 : ℚ) • evalU jTheta) = (1 / 2 : ℚ) • derivU (evalU jTheta) := by
      refine PowerSeries.ext fun n => ?_; simp [derivU]
    rw [hsm, qsmul_eq_CC, qsmul_eq_CC, qsmul_eq_CC]
    have h4 : PowerSeries.C (PowerSeries.C (-1 / 2 : ℚ)) * PowerSeries.C (PowerSeries.C (1 / 2 : ℚ)) =
        PowerSeries.C (PowerSeries.C (-1 / 4 : ℚ)) := by
      rw [← map_mul, ← map_mul]; norm_num
    have h2 : PowerSeries.C (PowerSeries.C (-1 / 2 : ℚ)) - PowerSeries.C (PowerSeries.C (1 / 2 : ℚ)) = -1 := by
      rw [← map_sub, ← map_sub, show (-1 / 2 : ℚ) - 1 / 2 = -1 by norm_num, map_neg, map_one, map_neg, map_one]
    calc PowerSeries.C (PowerSeries.C (-1 / 2)) * PowerSeries.C (expPS (-1 / 2)) *
            (PowerSeries.C (PowerSeries.C (1 / 2)) * evalU jTheta - derivU (evalU jTheta)) +
          PowerSeries.C (expPS (-1 / 2)) * (PowerSeries.C (PowerSeries.C (1 / 2)) * derivU (evalU jTheta) - derivU (derivU (evalU jTheta)))
        = PowerSeries.C (expPS (-1 / 2)) *
            ((PowerSeries.C (PowerSeries.C (-1 / 2)) * PowerSeries.C (PowerSeries.C (1 / 2))) * evalU jTheta -
             (PowerSeries.C (PowerSeries.C (-1 / 2)) - PowerSeries.C (PowerSeries.C (1 / 2))) * derivU (evalU jTheta) -
             derivU (derivU (evalU jTheta))) := by ring
      _ = _ := by rw [h4, h2]; ring_nf
  have hneg4 : PowerSeries.C (PowerSeries.C (-(1 / 4 : ℚ))) = -PowerSeries.C (PowerSeries.C (1 / 4 : ℚ)) := by
    rw [← map_neg, ← map_neg]
  rw [hF_q, hheat, hF_u2, hF, qsmul_eq_CC, qsmul_eq_CC, hneg4]; ring
theorem heat_S_u_clean :
    (8 : ℚ) • deltaPS S_u + embedQ E2 * S_u = (4 : ℚ) • derivU (derivU S_u) := by
  have h := heat_S_u
  dsimp only at h
  have hdeu3 : deltaPS (embedQ (eulerProd ^ 3)) = embedQ ((1 / 8 : ℚ) • ((E2 - 1) * eulerProd ^ 3)) := by
    have he : deltaPS (eulerProd (K := ℚ) ^ 3) = (1 / 8 : ℚ) • ((E2 - 1) * eulerProd ^ 3) := by
      rw [deltaPS_pow, deltaPS_eulerProd]
      have hE2 : -sigmaPS 1 = (1 / 24 : ℚ) • (E2 - 1) := by
        unfold E2; ext n; simp []
      rw [hE2]
      rw [C_mul_eq_smul, show (3 - 1 : ℕ) = 2 by rfl, smul_mul_assoc, mul_smul_comm, smul_smul,
        show ((3 : ℕ) : ℚ) * (1 / 24 : ℚ) = 1 / 8 by norm_num]
      congr 1; ring
    have hcomm : deltaPS (embedQ (eulerProd ^ 3)) = embedQ (deltaPS (eulerProd ^ 3)) := by
      ext n k; rw [deltaPS_coeff, PowerSeries.coeff_map, PowerSeries.coeff_map, deltaPS_coeff,
        PowerSeries.coeff_C]
      have hn : ((n : PowerSeries ℚ)) = PowerSeries.C (n : ℚ) := by rw [← map_natCast PowerSeries.C n]
      rw [hn, PowerSeries.coeff_C_mul, PowerSeries.coeff_C]; split_ifs <;> simp
    rw [hcomm, he]
  rw [deltaPS_mul, hdeu3, derivU_mul, derivU_embedQ, zero_mul, zero_add,
    derivU_mul, derivU_embedQ, zero_mul, zero_add] at h
  have hmul := congrArg (fun x => (4 : ℚ) • (embedQ (partGF ^ 3) * x)) h
  have hcan : embedQ (partGF ^ 3) * embedQ (eulerProd ^ 3) = 1 := by
    rw [← map_mul]; calc embedQ (partGF ^ 3 * eulerProd ^ 3) = embedQ ((eulerProd * partGF) ^ 3) := by congr 1; ring
      _ = 1 := by rw [eulerProd_mul_partGF, one_pow]; exact map_one (PowerSeries.map PowerSeries.C)
  have hE8 : embedQ ((1 / 8 : ℚ) • ((E2 - 1) * eulerProd ^ 3)) =
      (1 / 8 : ℚ) • ((embedQ E2 - 1) * embedQ (eulerProd ^ 3)) := by
    have hsm : embedQ ((1 / 8 : ℚ) • ((E2 - 1) * eulerProd ^ 3)) =
        (1 / 8 : ℚ) • embedQ ((E2 - 1) * eulerProd ^ 3) := by
      refine PowerSeries.ext fun n => PowerSeries.ext fun k => ?_
      rw [coeff_qsmul, map_smul, PowerSeries.coeff_map, PowerSeries.coeff_map, map_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
      split_ifs <;> simp
    rw [hsm]; congr 1
    dsimp only [embedQ]; rw [map_mul, map_sub, map_one]
  rw [hE8] at hmul
  have hL : (4 : ℚ) • (embedQ (partGF ^ 3) * ((2 : ℚ) • ((1 / 8 : ℚ) • ((embedQ E2 - 1) * embedQ (eulerProd ^ 3)) * S_u + embedQ (eulerProd ^ 3) * deltaPS S_u))) =
      (8 : ℚ) • deltaPS S_u + (embedQ E2 - 1) * S_u := by
    rw [mul_smul_comm, smul_smul, show (4 : ℚ) * 2 = 8 by norm_num, mul_add, smul_add,
      smul_mul_assoc, mul_smul_comm, smul_smul, show (8 : ℚ) * (1 / 8) = 1 by norm_num, one_smul]
    calc embedQ (partGF ^ 3) * ((embedQ E2 - 1) * embedQ (eulerProd ^ 3) * S_u) +
          (8 : ℚ) • (embedQ (partGF ^ 3) * (embedQ (eulerProd ^ 3) * deltaPS S_u))
        = (embedQ (partGF ^ 3) * embedQ (eulerProd ^ 3)) * ((embedQ E2 - 1) * S_u) +
          (8 : ℚ) • ((embedQ (partGF ^ 3) * embedQ (eulerProd ^ 3)) * deltaPS S_u) := by ring_nf
      _ = (8 : ℚ) • deltaPS S_u + (embedQ E2 - 1) * S_u := by rw [hcan, one_mul, one_mul]; ring
  have hR : (4 : ℚ) • (embedQ (partGF ^ 3) * (embedQ (eulerProd ^ 3) * derivU (derivU S_u) - (1 / 4 : ℚ) • (embedQ (eulerProd ^ 3) * S_u))) =
      (4 : ℚ) • derivU (derivU S_u) - S_u := by
    rw [mul_sub, smul_sub, mul_smul_comm, smul_smul, show (4 : ℚ) * (1 / 4) = 1 by norm_num, one_smul,
      ← mul_assoc, ← mul_assoc, hcan, one_mul, one_mul]
  rw [hL, hR] at hmul
  calc (8 : ℚ) • deltaPS S_u + embedQ E2 * S_u
      = ((8 : ℚ) • deltaPS S_u + (embedQ E2 - 1) * S_u) + S_u := by ring
    _ = ((4 : ℚ) • derivU (derivU S_u) - S_u) + S_u := by rw [hmul]
    _ = (4 : ℚ) • derivU (derivU S_u) := by ring
lemma coeffU_qsmul (c : ℚ) (k : ℕ) (F : PowerSeries (PowerSeries ℚ)) :
    coeffU k (c • F) = c • coeffU k F := by
  ext n; simp [coeffU_coeff]
private lemma coeffU_heat_S_u (k : ℕ) :
    (8 : ℚ) • deltaPS (coeffU k S_u) + E2 * coeffU k S_u =
      ((4 * (k + 1) * (k + 2) : ℚ)) • coeffU (k + 2) S_u := by
  have h := congrArg (coeffU k) heat_S_u_clean
  rw [coeffU_add, coeffU_mul, coeffU_qsmul, coeffU_deltaPS, coeffU_qsmul] at h
  have hL2 : ∑ i ∈ Finset.range (k + 1), coeffU i (embedQ E2) * coeffU (k - i) S_u = E2 * coeffU k S_u := by
    rw [Finset.sum_eq_single 0]
    · simp [coeffU_embedQ]
    · intro i _ hi; simp [coeffU_embedQ, hi]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos k)) h0
  have hR : (4 : ℚ) • coeffU k (derivU (derivU S_u)) = ((4 * (k + 1) * (k + 2) : ℚ)) • coeffU (k + 2) S_u := by
    rw [coeffU_derivU, coeffU_derivU, smul_smul, smul_smul]; congr 1; push_cast; ring
  rw [hL2, hR] at h; exact h
theorem ramanujan_E2 : (12 : ℚ) • deltaPS E2 = E2 ^ 2 - E4 := by
  have h := coeffU_heat_S_u 3
  rw [coeffU_S_u_3, coeffU_S_u_5, deltaPS_smul] at h
  ext n; have hn := congrArg (PowerSeries.coeff n) h
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hn ⊢
  have hmul : PowerSeries.coeff n (E2 * ((1 / 24 : ℚ) • E2)) = (1 / 24 : ℚ) * PowerSeries.coeff n (E2 ^ 2) := by
    rw [mul_smul_comm, map_smul, smul_eq_mul, sq]
  rw [hmul] at hn; linarith
theorem ramanujan_E4 : (3 : ℚ) • deltaPS E4 = E2 * E4 - E6 := by
  have hd2 : deltaPS E2 = (1 / 12 : ℚ) • (E2 ^ 2 - E4) := by
    rw [← ramanujan_E2, smul_smul]; norm_num
  have hlin := coeffU_heat_S_u 5
  rw [coeffU_S_u_5, coeffU_S_u_7, deltaPS_sub, deltaPS_smul, deltaPS_smul, deltaPS_pow, hd2,
    C_mul_eq_smul, show (2 - 1 : ℕ) = 1 by rfl, pow_one] at hlin
  simp only [mul_sub, smul_add, smul_sub, mul_smul_comm, smul_smul,
    show E2 * E2 ^ 2 = E2 ^ 3 by ring] at hlin
  ext n; have hn := congrArg (PowerSeries.coeff n) hlin
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hn ⊢
  push_cast at hn; linarith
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
lemma evalZPS_exp5_jet {f : ThetaSeries ℚ} (a : ℚ) :
    let E := evalZPS (Jet5.expUnit a) 0 (mapTheta Jet5.ofRing f)
    psJ0 E = evalZPS 1 0 f ∧
    psJ1 E = a • evalZPS 1 0 (deltaZ f) ∧
    psJ2 E = (a ^ 2 / 2) • evalZPS 1 0 (deltaZ (deltaZ f)) ∧
    psJ3 E = (a ^ 3 / 6) • evalZPS 1 0 (deltaZ (deltaZ (deltaZ f))) ∧
    psJ4 E = (a ^ 4 / 24) • evalZPS 1 0 (deltaZ (deltaZ (deltaZ (deltaZ f)))) := by
  intro E
  have hcoeff : ∀ (r : ℕ) (g : ThetaSeries ℚ) (n : ℕ),
      let s := (f.finite_below 0 n).toFinset.image Prod.fst
      evalZCoeff (Jet5.expUnit a) 0 (mapTheta Jet5.ofRing f) n =
        ∑ m ∈ s, Jet5.ofRing (f.coeff m n) * Jet5.expVal ((m : ℚ) * a) := fun _ _ n => by
    classical
    let s := (f.finite_below 0 n).toFinset.image Prod.fst
    rw [evalZCoeff_eq_sum (Jet5.expUnit a) 0 (mapTheta Jet5.ofRing f) n s]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [zero_mul, sub_zero, mapTheta_coeff, Jet5.expUnit_zpow]
    · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff] at hm
      have hne : f.coeff m n ≠ 0 := fun h0 => hm (by simp [h0])
      exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, hne⟩, rfl⟩
  have hsum_c : ∀ (n : ℕ),
      let s := (f.finite_below 0 n).toFinset.image Prod.fst
      (PowerSeries.coeff n E).c0 = ∑ m ∈ s, f.coeff m n ∧
      (PowerSeries.coeff n E).c1 = a * ∑ m ∈ s, (m : ℚ) * f.coeff m n ∧
      (PowerSeries.coeff n E).c2 = (a ^ 2 / 2) * ∑ m ∈ s, (m : ℚ) ^ 2 * f.coeff m n ∧
      (PowerSeries.coeff n E).c3 = (a ^ 3 / 6) * ∑ m ∈ s, (m : ℚ) ^ 3 * f.coeff m n ∧
      (PowerSeries.coeff n E).c4 = (a ^ 4 / 24) * ∑ m ∈ s, (m : ℚ) ^ 4 * f.coeff m n := fun n => by
    classical
    let s := (f.finite_below 0 n).toFinset.image Prod.fst
    have hE := hcoeff 0 f n
    have hproj : ∀ (t : Finset ℤ) (g : ℤ → Jet5 ℚ),
        (∑ m ∈ t, g m).c0 = ∑ m ∈ t, (g m).c0 ∧
        (∑ m ∈ t, g m).c1 = ∑ m ∈ t, (g m).c1 ∧
        (∑ m ∈ t, g m).c2 = ∑ m ∈ t, (g m).c2 ∧
        (∑ m ∈ t, g m).c3 = ∑ m ∈ t, (g m).c3 ∧
        (∑ m ∈ t, g m).c4 = ∑ m ∈ t, (g m).c4 := fun t g => by
      induction t using Finset.induction_on with
      | empty => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | insert x t hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx,
          Finset.sum_insert hx, Finset.sum_insert hx]
        exact ⟨by dsimp [HAdd.hAdd, Add.add]; rw [ih.1], by dsimp [HAdd.hAdd, Add.add]; rw [ih.2.1],
          by dsimp [HAdd.hAdd, Add.add]; rw [ih.2.2.1], by dsimp [HAdd.hAdd, Add.add]; rw [ih.2.2.2.1],
          by dsimp [HAdd.hAdd, Add.add]; rw [ih.2.2.2.2]⟩
    have hp := hproj s (fun m => Jet5.ofRing (f.coeff m n) * Jet5.expVal ((m : ℚ) * a))
    simp only [E, evalZPS_coeff]
    rw [hE]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hp.1]; refine Finset.sum_congr rfl fun m _ => by change f.coeff m n * 1 = _; ring
    · rw [hp.2.1, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
        change f.coeff m n * ((m : ℚ) * a) + 0 * 1 = _; ring
    · rw [hp.2.2.1, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
        change f.coeff m n * (((m : ℚ) * a) ^ 2 / 2) + 0 * ((m : ℚ) * a) + 0 * 1 = _; ring
    · rw [hp.2.2.2.1, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
        change f.coeff m n * (((m : ℚ) * a) ^ 3 / 6) + 0 * (((m : ℚ) * a) ^ 2 / 2) + 0 * ((m : ℚ) * a) + 0 * 1 = _; ring
    · rw [hp.2.2.2.2, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
        change f.coeff m n * (((m : ℚ) * a) ^ 4 / 24) + 0 * (((m : ℚ) * a) ^ 3 / 6) + 0 * (((m : ℚ) * a) ^ 2 / 2) + 0 * ((m : ℚ) * a) + 0 * 1 = _; ring
  have hev : ∀ (n : ℕ),
      let s := (f.finite_below 0 n).toFinset.image Prod.fst
      PowerSeries.coeff n (evalZPS 1 0 f) = ∑ m ∈ s, f.coeff m n ∧
      PowerSeries.coeff n (evalZPS 1 0 (deltaZ f)) = ∑ m ∈ s, (m : ℚ) * f.coeff m n ∧
      PowerSeries.coeff n (evalZPS 1 0 (deltaZ (deltaZ f))) = ∑ m ∈ s, (m : ℚ) ^ 2 * f.coeff m n ∧
      PowerSeries.coeff n (evalZPS 1 0 (deltaZ (deltaZ (deltaZ f)))) = ∑ m ∈ s, (m : ℚ) ^ 3 * f.coeff m n ∧
      PowerSeries.coeff n (evalZPS 1 0 (deltaZ (deltaZ (deltaZ (deltaZ f))))) = ∑ m ∈ s, (m : ℚ) ^ 4 * f.coeff m n := fun n => by
    classical
    let s := (f.finite_below 0 n).toFinset.image Prod.fst
    have hmem : ∀ m, f.coeff m n ≠ 0 → m ∈ s := fun m hm =>
      Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, hm⟩, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 f n s]
      · refine Finset.sum_congr rfl fun m _ => by simp
      · intro m hm; simp only [zero_mul, sub_zero] at hm; exact hmem m hm
    · rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 (deltaZ f) n s]
      · refine Finset.sum_congr rfl fun m _ => by simp [deltaZ_coeff]
      · intro m hm; simp only [zero_mul, sub_zero, deltaZ_coeff] at hm; exact hmem m (right_ne_zero_of_mul hm)
    · rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 (deltaZ (deltaZ f)) n s]
      · refine Finset.sum_congr rfl fun m _ => by simp [deltaZ_coeff]; ring
      · intro m hm; simp only [zero_mul, sub_zero, deltaZ_coeff] at hm
        exact hmem m (right_ne_zero_of_mul (right_ne_zero_of_mul hm))
    · rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 (deltaZ (deltaZ (deltaZ f))) n s]
      · refine Finset.sum_congr rfl fun m _ => by simp [deltaZ_coeff]; ring
      · intro m hm; simp only [zero_mul, sub_zero, deltaZ_coeff] at hm
        exact hmem m (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hm)))
    · rw [evalZPS_coeff, evalZCoeff_eq_sum 1 0 (deltaZ (deltaZ (deltaZ (deltaZ f)))) n s]
      · refine Finset.sum_congr rfl fun m _ => by simp [deltaZ_coeff]; ring
      · intro m hm; simp only [zero_mul, sub_zero, deltaZ_coeff] at hm
        exact hmem m (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hm))))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext n; rw [psJ0, PowerSeries.coeff_mk, (hsum_c n).1, (hev n).1]
  · ext n; rw [psJ1, PowerSeries.coeff_mk, map_smul, smul_eq_mul, (hsum_c n).2.1, (hev n).2.1]
  · ext n; rw [psJ2, PowerSeries.coeff_mk, map_smul, smul_eq_mul, (hsum_c n).2.2.1, (hev n).2.2.1]
  · ext n; rw [psJ3, PowerSeries.coeff_mk, map_smul, smul_eq_mul, (hsum_c n).2.2.2.1, (hev n).2.2.2.1]
  · ext n; rw [psJ4, PowerSeries.coeff_mk, map_smul, smul_eq_mul, (hsum_c n).2.2.2.2, (hev n).2.2.2.2]
def tsJ0 (f : ThetaSeries (Jet5 ℚ)) : ThetaSeries ℚ where
  coeff m n := (f.coeff m n).c0
  finite_below r N := (f.finite_below r N).subset fun p hp => ⟨hp.1, fun h0 => hp.2 (by rw [h0]; rfl)⟩
def tsJ1 (f : ThetaSeries (Jet5 ℚ)) : ThetaSeries ℚ where
  coeff m n := (f.coeff m n).c1
  finite_below r N := (f.finite_below r N).subset fun p hp => ⟨hp.1, fun h0 => hp.2 (by rw [h0]; rfl)⟩
def tsJ2 (f : ThetaSeries (Jet5 ℚ)) : ThetaSeries ℚ where
  coeff m n := (f.coeff m n).c2
  finite_below r N := (f.finite_below r N).subset fun p hp => ⟨hp.1, fun h0 => hp.2 (by rw [h0]; rfl)⟩
def tsJ3 (f : ThetaSeries (Jet5 ℚ)) : ThetaSeries ℚ where
  coeff m n := (f.coeff m n).c3
  finite_below r N := (f.finite_below r N).subset fun p hp => ⟨hp.1, fun h0 => hp.2 (by rw [h0]; rfl)⟩
def tsJ4 (f : ThetaSeries (Jet5 ℚ)) : ThetaSeries ℚ where
  coeff m n := (f.coeff m n).c4
  finite_below r N := (f.finite_below r N).subset fun p hp => ⟨hp.1, fun h0 => hp.2 (by rw [h0]; rfl)⟩
lemma tsJ4_mul (f g : ThetaSeries (Jet5 ℚ)) :
    tsJ4 (f * g) = tsJ0 f * tsJ4 g + tsJ1 f * tsJ3 g + tsJ2 f * tsJ2 g + tsJ3 f * tsJ1 g + tsJ4 f * tsJ0 g := by
  classical
  apply eq_iff; intro m n
  let Mg := min (g.minSlope 0) (min ((tsJ0 g).minSlope 0) (min ((tsJ1 g).minSlope 0) (min ((tsJ2 g).minSlope 0) (min ((tsJ3 g).minSlope 0) ((tsJ4 g).minSlope 0)))))
  let T : Finset (ℤ × ℤ) := (f.finite_below 0 (n - Mg)).toFinset
  have hsub : ∀ (h : ThetaSeries ℚ) (hsub : ∀ a b, h.coeff a b ≠ 0 → f.coeff a b ≠ 0)
      (k : ThetaSeries ℚ) (hkg : ∀ a b, k.coeff a b ≠ 0 → g.coeff a b ≠ 0),
      (h * k).coeff m n = ∑ p ∈ T, h.coeff p.1 p.2 * k.coeff (m - p.1) (n - p.2) := by
    intro h hsub k hkg
    change (h.mul k).coeff m n = _; rw [mul_coeff_eq_sum h k m n T]
    rintro ⟨a, b⟩ ha hb
    refine (Set.Finite.mem_toFinset _).2 ⟨?_, hsub a b ha⟩
    have hgb : g.coeff (m - a) (n - b) ≠ 0 := hkg _ _ hb
    have hle := g.minSlope_le 0 hgb
    simp only [zero_mul, add_zero] at hle ⊢
    have hmg : Mg ≤ g.minSlope 0 := min_le_left _ _
    linarith
  have hfg : (f * g).coeff m n = ∑ p ∈ T, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) := by
    change (f.mul g).coeff m n = _; rw [mul_coeff_eq_sum f g m n T]
    rintro ⟨a, b⟩ ha hb
    refine (Set.Finite.mem_toFinset _).2 ⟨?_, ha⟩
    have hle := g.minSlope_le 0 hb
    simp only [zero_mul, add_zero] at hle ⊢
    have hmg : Mg ≤ g.minSlope 0 := min_le_left _ _
    linarith
  change ((f * g).coeff m n).c4 = _
  rw [hfg, add_coeff, add_coeff, add_coeff, add_coeff]
  rw [hsub (tsJ0 f) (fun _ _ h0 h => h0 (congrArg Jet5.c0 h)) (tsJ4 g) (fun _ _ h0 h => h0 (congrArg Jet5.c4 h)),
    hsub (tsJ1 f) (fun _ _ h0 h => h0 (congrArg Jet5.c1 h)) (tsJ3 g) (fun _ _ h0 h => h0 (congrArg Jet5.c3 h)),
    hsub (tsJ2 f) (fun _ _ h0 h => h0 (congrArg Jet5.c2 h)) (tsJ2 g) (fun _ _ h0 h => h0 (congrArg Jet5.c2 h)),
    hsub (tsJ3 f) (fun _ _ h0 h => h0 (congrArg Jet5.c3 h)) (tsJ1 g) (fun _ _ h0 h => h0 (congrArg Jet5.c1 h)),
    hsub (tsJ4 f) (fun _ _ h0 h => h0 (congrArg Jet5.c4 h)) (tsJ0 g) (fun _ _ h0 h => h0 (congrArg Jet5.c0 h))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hc4sum : ∀ (t : Finset (ℤ × ℤ)) (u : ℤ × ℤ → Jet5 ℚ), (∑ p ∈ t, u p).c4 = ∑ p ∈ t, (u p).c4 := fun t u => by
    induction t using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
  rw [hc4sum]
  refine Finset.sum_congr rfl fun p _ => rfl
private lemma tsJ123_mul (f g : ThetaSeries (Jet5 ℚ)) :
    tsJ1 (f * g) = tsJ0 f * tsJ1 g + tsJ1 f * tsJ0 g ∧
    tsJ2 (f * g) = tsJ0 f * tsJ2 g + tsJ1 f * tsJ1 g + tsJ2 f * tsJ0 g ∧
    tsJ3 (f * g) = tsJ0 f * tsJ3 g + tsJ1 f * tsJ2 g + tsJ2 f * tsJ1 g + tsJ3 f * tsJ0 g := by
  classical
  let Mg := min (g.minSlope 0) (min ((tsJ0 g).minSlope 0) (min ((tsJ1 g).minSlope 0) (min ((tsJ2 g).minSlope 0) ((tsJ3 g).minSlope 0))))
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply eq_iff; intro m n
    let T : Finset (ℤ × ℤ) := (f.finite_below 0 (n - Mg)).toFinset
    have hfg : (f * g).coeff m n = ∑ p ∈ T, f.coeff p.1 p.2 * g.coeff (m - p.1) (n - p.2) := by
      change (f.mul g).coeff m n = _; rw [mul_coeff_eq_sum f g m n T]; rintro ⟨a, b⟩ ha hb
      refine (Set.Finite.mem_toFinset _).2 ⟨?_, ha⟩
      have := g.minSlope_le 0 hb; simp only [zero_mul, add_zero] at this ⊢
      have : Mg ≤ g.minSlope 0 := min_le_left _ _; linarith
    have hsub : ∀ (h : ThetaSeries ℚ) (hsub : ∀ a b, h.coeff a b ≠ 0 → f.coeff a b ≠ 0)
        (k : ThetaSeries ℚ) (hkg : ∀ a b, k.coeff a b ≠ 0 → g.coeff a b ≠ 0),
        (h * k).coeff m n = ∑ p ∈ T, h.coeff p.1 p.2 * k.coeff (m - p.1) (n - p.2) := fun h hsub k hkg => by
      change (h.mul k).coeff m n = _; rw [mul_coeff_eq_sum h k m n T]; rintro ⟨a, b⟩ ha hb
      refine (Set.Finite.mem_toFinset _).2 ⟨?_, hsub a b ha⟩
      have := g.minSlope_le 0 (hkg _ _ hb); simp only [zero_mul, add_zero] at this ⊢
      have : Mg ≤ g.minSlope 0 := min_le_left _ _; linarith
    have hsum_proj : ∀ (t : Finset (ℤ × ℤ)) (u : ℤ × ℤ → Jet5 ℚ),
        (∑ p ∈ t, u p).c1 = ∑ p ∈ t, (u p).c1 ∧
        (∑ p ∈ t, u p).c2 = ∑ p ∈ t, (u p).c2 ∧
        (∑ p ∈ t, u p).c3 = ∑ p ∈ t, (u p).c3 := fun t u => by
      induction t using Finset.induction_on with
      | empty => exact ⟨rfl, rfl, rfl⟩
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
        exact ⟨congrArg (_ + ·) ih.1, congrArg (_ + ·) ih.2.1, congrArg (_ + ·) ih.2.2⟩
    simp only [add_coeff]
    first
    | (change ((f * g).coeff m n).c1 = _; rw [hfg,
          hsub (tsJ0 f) (fun _ _ h0 h => h0 (congrArg Jet5.c0 h)) (tsJ1 g) (fun _ _ h0 h => h0 (congrArg Jet5.c1 h)),
          hsub (tsJ1 f) (fun _ _ h0 h => h0 (congrArg Jet5.c1 h)) (tsJ0 g) (fun _ _ h0 h => h0 (congrArg Jet5.c0 h))])
    | (change ((f * g).coeff m n).c2 = _; rw [hfg,
          hsub (tsJ0 f) (fun _ _ h0 h => h0 (congrArg Jet5.c0 h)) (tsJ2 g) (fun _ _ h0 h => h0 (congrArg Jet5.c2 h)),
          hsub (tsJ1 f) (fun _ _ h0 h => h0 (congrArg Jet5.c1 h)) (tsJ1 g) (fun _ _ h0 h => h0 (congrArg Jet5.c1 h)),
          hsub (tsJ2 f) (fun _ _ h0 h => h0 (congrArg Jet5.c2 h)) (tsJ0 g) (fun _ _ h0 h => h0 (congrArg Jet5.c0 h))])
    | (change ((f * g).coeff m n).c3 = _; rw [hfg,
          hsub (tsJ0 f) (fun _ _ h0 h => h0 (congrArg Jet5.c0 h)) (tsJ3 g) (fun _ _ h0 h => h0 (congrArg Jet5.c3 h)),
          hsub (tsJ1 f) (fun _ _ h0 h => h0 (congrArg Jet5.c1 h)) (tsJ2 g) (fun _ _ h0 h => h0 (congrArg Jet5.c2 h)),
          hsub (tsJ2 f) (fun _ _ h0 h => h0 (congrArg Jet5.c2 h)) (tsJ1 g) (fun _ _ h0 h => h0 (congrArg Jet5.c1 h)),
          hsub (tsJ3 f) (fun _ _ h0 h => h0 (congrArg Jet5.c3 h)) (tsJ0 g) (fun _ _ h0 h => h0 (congrArg Jet5.c0 h))])
    first | rw [(hsum_proj T _).1] | rw [(hsum_proj T _).2.1] | rw [(hsum_proj T _).2.2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => rfl
private lemma tsJ_JProd_exp (a : ℚ) :
    let J := JProd (1 : ℚˣ) (K := ℚ)
    let Ja := JProd (Jet5.expUnit a)
    tsJ0 Ja = J ∧ tsJ1 Ja = C a * deltaZ J ∧
    tsJ2 Ja = C (a ^ 2 / 2) * deltaZ (deltaZ J) ∧
    tsJ3 Ja = C (a ^ 3 / 6) * deltaZ (deltaZ (deltaZ J)) ∧
    tsJ4 Ja = C (a ^ 4 / 24) * deltaZ (deltaZ (deltaZ (deltaZ J))) := by
  intro J Ja
  have hsc : Ja = scaleZ (Jet5.expUnit a) (mapTheta Jet5.ofRing J) := by
    have hm : mapTheta Jet5.ofRing J = JProd (1 : (Jet5 ℚ)ˣ) := by rw [mapTheta_JProd, map_one]
    rw [hm]; dsimp only [Ja]; exact (scaleZ_JProd (Jet5.expUnit a)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply eq_iff; intro m n; rw [hsc]; change ((scaleZ (Jet5.expUnit a) (mapTheta Jet5.ofRing J)).coeff m n).c0 = _
    simp only [scaleZ_coeff, mapTheta_coeff, Jet5.expUnit_zpow]
    change 1 * J.coeff m n = _; ring
  · apply eq_iff; intro m n; rw [hsc]; change ((scaleZ (Jet5.expUnit a) (mapTheta Jet5.ofRing J)).coeff m n).c1 = _
    simp only [scaleZ_coeff, mapTheta_coeff, Jet5.expUnit_zpow, C_mul_coeff, deltaZ_coeff]
    change 1 * 0 + ((m : ℚ) * a) * J.coeff m n = _; ring
  · apply eq_iff; intro m n; rw [hsc]; change ((scaleZ (Jet5.expUnit a) (mapTheta Jet5.ofRing J)).coeff m n).c2 = _
    simp only [scaleZ_coeff, mapTheta_coeff, Jet5.expUnit_zpow, C_mul_coeff, deltaZ_coeff]
    change 1 * 0 + ((m : ℚ) * a) * 0 + (((m : ℚ) * a) ^ 2 / 2) * J.coeff m n = _; ring
  · apply eq_iff; intro m n; rw [hsc]; change ((scaleZ (Jet5.expUnit a) (mapTheta Jet5.ofRing J)).coeff m n).c3 = _
    simp only [scaleZ_coeff, mapTheta_coeff, Jet5.expUnit_zpow, C_mul_coeff, deltaZ_coeff]
    change 1 * 0 + ((m : ℚ) * a) * 0 + (((m : ℚ) * a) ^ 2 / 2) * 0 + (((m : ℚ) * a) ^ 3 / 6) * J.coeff m n = _; ring
  · apply eq_iff; intro m n; rw [hsc]; change ((scaleZ (Jet5.expUnit a) (mapTheta Jet5.ofRing J)).coeff m n).c4 = _
    simp only [scaleZ_coeff, mapTheta_coeff, Jet5.expUnit_zpow, C_mul_coeff, deltaZ_coeff]
    change 1 * 0 + ((m : ℚ) * a) * 0 + (((m : ℚ) * a) ^ 2 / 2) * 0 + (((m : ℚ) * a) ^ 3 / 6) * 0 + (((m : ℚ) * a) ^ 4 / 24) * J.coeff m n = _; ring
private lemma evalZPS_one_eq_coeffU_zero (f : ThetaSeries ℚ) :
    evalZPS 1 0 f = coeffU 0 (evalU f) := by
  ext n; rw [coeffU_coeff, evalU, evalZPS_coeff, evalZPS_coeff]
  classical
  let s := (f.finite_below 0 n).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum (expPSUnit 1) 0 (mapTheta PowerSeries.C f) n s,
    evalZCoeff_eq_sum 1 0 f n s, map_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp [mapTheta_coeff, expPSUnit_zpow, PowerSeries.coeff_C_mul, expPS_coeff]
  · intro m hm; simp only [zero_mul, sub_zero] at hm
    exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, hm⟩, rfl⟩
  · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff] at hm
    have hne : f.coeff m n ≠ 0 := fun h0 => hm (by simp [h0])
    exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, hne⟩, rfl⟩
private lemma evalZPS_deltaZ_iter (f : ThetaSeries ℚ) (k : ℕ) :
    evalZPS 1 0 ((deltaZ^[k]) f) = (k.factorial : ℚ) • coeffU k (evalU f) := by
  have hsub : ∀ r (F : PowerSeries (PowerSeries ℚ)),
      coeffU 0 ((derivU^[r]) F) = (r.factorial : ℚ) • coeffU r F := fun r => by
    induction r with
    | zero => intro F; simp
    | succ r ihr =>
      intro F
      rw [Function.iterate_succ_apply, ihr, coeffU_derivU, smul_smul, Nat.factorial_succ]
      push_cast; ring_nf
  have hiter : evalU ((deltaZ^[k]) f) = (derivU^[k]) (evalU f) := by
    induction k with
    | zero => rfl
    | succ t iht => rw [Function.iterate_succ_apply', evalU_deltaZ, iht, Function.iterate_succ_apply']
  rw [evalZPS_one_eq_coeffU_zero, hiter, hsub k]
private lemma evalU_C_mul (c : ℚ) (f : ThetaSeries ℚ) : evalU (C c * f) = c • evalU f := by
  refine PowerSeries.ext fun n => ?_
  rw [evalU, evalU, coeff_qsmul, evalZPS_coeff, evalZPS_coeff]
  classical
  let s := (f.finite_below 0 n).toFinset.image Prod.fst
  rw [evalZCoeff_eq_sum (expPSUnit 1) 0 (mapTheta PowerSeries.C (C c * f)) n s,
    evalZCoeff_eq_sum (expPSUnit 1) 0 (mapTheta PowerSeries.C f) n s, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [zero_mul, sub_zero, mapTheta_coeff, C_mul_coeff, map_mul, C_mul_eq_smul, smul_mul_assoc]
  · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff] at hm
    exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, fun h0 => hm (by simp [h0])⟩, rfl⟩
  · intro m hm; simp only [zero_mul, sub_zero, mapTheta_coeff, C_mul_coeff] at hm
    exact Finset.mem_image.2 ⟨(m, n), (Set.Finite.mem_toFinset _).2 ⟨by simp, fun h0 => hm (by simp [h0])⟩, rfl⟩
private lemma evalU_JProd_eq :
    evalU (JProd (1 : ℚˣ)) = PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2) * S_u := by
  dsimp only [S_u]
  have hexp : expPS (1 / 2) * expPS (-1 / 2) = 1 := by
    rw [expPS_add]; norm_num; exact expPS_zero
  have heu : embedQ (eulerProd ^ 2) * embedQ (partGF ^ 2) = 1 := by
    rw [← map_mul]; calc embedQ (eulerProd ^ 2 * partGF ^ 2) = embedQ ((eulerProd * partGF) ^ 2) := by congr 1; ring
      _ = 1 := by rw [eulerProd_mul_partGF, one_pow]; exact map_one (PowerSeries.map PowerSeries.C)
  calc evalU (JProd (1 : ℚˣ))
      = (PowerSeries.C (expPS (1 / 2)) * PowerSeries.C (expPS (-1 / 2))) *
        (embedQ (eulerProd ^ 2) * embedQ (partGF ^ 2)) * evalU (JProd (1 : ℚˣ)) := by
        rw [← map_mul, hexp, map_one, heu, one_mul, one_mul]
    _ = PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2) *
        (PowerSeries.C (expPS (-1 / 2)) * -evalU (JProd (1 : ℚˣ)) * embedQ (partGF ^ 2)) := by
        rw [map_neg]; ring
private lemma derivU_smul_q (c : ℚ) (F : PowerSeries (PowerSeries ℚ)) :
    derivU (c • F) = c • derivU F := by
  refine PowerSeries.ext fun n => ?_; simp [derivU]
private lemma derivU_JProd_iter :
    let A := PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2)
    let J := JProd (1 : ℚˣ) (K := ℚ)
    let S1 := derivU S_u; let S2 := derivU S1; let S3 := derivU S2; let S4 := derivU S3
    derivU (evalU J) = A * (S1 + (1 / 2 : ℚ) • S_u) ∧
    derivU (derivU (evalU J)) = A * (S2 + S1 + (1 / 4 : ℚ) • S_u) ∧
    derivU (derivU (derivU (evalU J))) = A * (S3 + (3 / 2 : ℚ) • S2 + (3 / 4 : ℚ) • S1 + (1 / 8 : ℚ) • S_u) ∧
    derivU (derivU (derivU (derivU (evalU J)))) =
      A * (S4 + (2 : ℚ) • S3 + (3 / 2 : ℚ) • S2 + (1 / 2 : ℚ) • S1 + (1 / 16 : ℚ) • S_u) := by
  intro A J S1 S2 S3 S4
  have hA_d : derivU A = (1 / 2 : ℚ) • A := by
    dsimp only [A]; rw [derivU_mul, derivU_C, map_neg, derivative_expPS, derivU_embedQ, mul_zero, add_zero]
    rw [map_neg, map_mul, qsmul_eq_CC, map_neg]; ring
  have hd_AS : ∀ F : PowerSeries (PowerSeries ℚ), derivU (A * F) = A * (derivU F + (1 / 2 : ℚ) • F) := fun F => by
    rw [derivU_mul, hA_d, smul_mul_assoc, mul_add, mul_smul_comm]; ring
  have h1 : derivU (evalU J) = A * (S1 + (1 / 2 : ℚ) • S_u) := by rw [evalU_JProd_eq]; exact hd_AS S_u
  have h2 : derivU (derivU (evalU J)) = A * (S2 + S1 + (1 / 4 : ℚ) • S_u) := by
    rw [h1, hd_AS, derivU_add, derivU_smul_q]; congr 1
    simp only [smul_add, smul_smul]; ext n k; simp; ring
  have h3 : derivU (derivU (derivU (evalU J))) = A * (S3 + (3 / 2 : ℚ) • S2 + (3 / 4 : ℚ) • S1 + (1 / 8 : ℚ) • S_u) := by
    rw [h2, hd_AS, derivU_add, derivU_add, derivU_smul_q]; congr 1
    simp only [smul_add, smul_smul]; ext n k; simp; ring
  have h4 : derivU (derivU (derivU (derivU (evalU J)))) =
      A * (S4 + (2 : ℚ) • S3 + (3 / 2 : ℚ) • S2 + (1 / 2 : ℚ) • S1 + (1 / 16 : ℚ) • S_u) := by
    rw [h3, hd_AS, derivU_add, derivU_add, derivU_add, derivU_smul_q, derivU_smul_q, derivU_smul_q]; congr 1
    simp only [smul_add, smul_smul]; ext n k; simp; ring
  exact ⟨h1, h2, h3, h4⟩
private lemma evalU_WNum_eq :
    evalU (WNum (1 : ℚˣ)) = PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * (S_u * derivU (derivU S_u) - derivU S_u ^ 2) := by
  let J : ThetaSeries ℚ := JProd (1 : ℚˣ)
  have hminJ : 0 ≤ J.minSlope 0 :=
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by linarith [JProd_support_nonneg (1 : ℚˣ) hne]
  have hminDZ : ∀ f : ThetaSeries ℚ, 0 ≤ f.minSlope 0 → 0 ≤ (deltaZ f).minSlope 0 := fun f hf =>
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      rw [deltaZ_coeff] at hne; linarith [f.minSlope_le 0 (right_ne_zero_of_mul hne)]
  have hWdef : evalU (WNum (1 : ℚˣ)) = evalU J * derivU (derivU (evalU J)) - derivU (evalU J) * derivU (evalU J) := by
    change evalU (J * deltaZ (deltaZ J) - deltaZ J * deltaZ J) = _
    rw [evalU_sub, evalU_mul hminJ (hminDZ _ (hminDZ _ hminJ)),
      evalU_mul (hminDZ _ hminJ) (hminDZ _ hminJ), evalU_deltaZ, evalU_deltaZ]
  obtain ⟨hd1, hd2, _, _⟩ := derivU_JProd_iter
  rw [hWdef, hd2, hd1, evalU_JProd_eq]
  have he1 : PowerSeries.C (-expPS (1 / 2)) * PowerSeries.C (-expPS (1 / 2)) = PowerSeries.C (expPS 1) := by
    rw [← map_mul, neg_mul_neg, expPS_add]; norm_num
  have heu4 : embedQ (eulerProd ^ 2) * embedQ (eulerProd ^ 2) = embedQ (eulerProd ^ 4) := by
    rw [← map_mul]; congr 1; ring
  have hfac : ∀ X Y : PowerSeries (PowerSeries ℚ),
      (PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2) * X) *
      (PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2) * Y) =
      PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * (X * Y) := fun X Y => by
    calc _ = (PowerSeries.C (-expPS (1 / 2)) * PowerSeries.C (-expPS (1 / 2))) *
              (embedQ (eulerProd ^ 2) * embedQ (eulerProd ^ 2)) * (X * Y) := by ring
      _ = _ := by rw [he1, heu4]
  rw [hfac, hfac, ← mul_sub]
  congr 1
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, sq]
  ext n k; simp; ring_nf
private lemma evalZPS_Jv_Wv_jets :
    let Jv := evalZPS (Jet5.expUnit 1) 0 (JProd (1 : (Jet5 ℚ)ˣ))
    let Wv := evalZPS (Jet5.expUnit 1) 0 (WNum (1 : (Jet5 ℚ)ˣ))
    psJ4 (Jv ^ 2) = (2 : ℚ) • (eulerProd ^ 4 * coeffU 3 S_u) + (1 / 2 : ℚ) • eulerProd ^ 4 ∧
    psJ4 Wv = (-1 / 24 : ℚ) • eulerProd ^ 4 + eulerProd ^ 4 * ((10 : ℚ) • coeffU 5 S_u - (3 : ℚ) • coeffU 3 S_u ^ 2) := by
  intro Jv Wv
  let J : ThetaSeries ℚ := JProd (1 : ℚˣ)
  let W : ThetaSeries ℚ := WNum (1 : ℚˣ)
  have hJ_map : JProd (1 : (Jet5 ℚ)ˣ) = mapTheta Jet5.ofRing J := by rw [mapTheta_JProd, map_one]
  have hW_map : WNum (1 : (Jet5 ℚ)ˣ) = mapTheta Jet5.ofRing W := by
    dsimp only [WNum, W, J]
    have hm_sub : ∀ f g : ThetaSeries ℚ, mapTheta Jet5.ofRing (f - g) = mapTheta Jet5.ofRing f - mapTheta Jet5.ofRing g := fun f g =>
      map_sub (mapThetaHom Jet5.ofRing) f g
    have hm_mul : ∀ f g : ThetaSeries ℚ, mapTheta Jet5.ofRing (f * g) = mapTheta Jet5.ofRing f * mapTheta Jet5.ofRing g := fun f g =>
      map_mul (mapThetaHom Jet5.ofRing) f g
    rw [hm_sub, hm_mul, hm_mul, mapTheta_deltaZ, mapTheta_deltaZ, ← hJ_map]
  have hJv := evalZPS_exp5_jet (f := J) 1
  have hWv := evalZPS_exp5_jet (f := W) 1
  have hJv_c : psJ0 Jv = 0 ∧ psJ1 Jv = -eulerProd ^ 2 ∧ psJ2 Jv = (-1 / 2 : ℚ) • eulerProd ^ 2 ∧
      psJ3 Jv = (-1 / 8 : ℚ) • eulerProd ^ 2 - eulerProd ^ 2 * coeffU 3 S_u := by
    have h0 : evalZPS 1 0 J = 0 := by
      have := evalZPS_deltaZ_iter J 0
      rw [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_smul] at this
      rw [this, evalU_JProd_eq, coeffU_mul, Finset.sum_range_one, coeffU_S_u_zero, mul_zero]
    have hA_c : ∀ k : ℕ, coeffU k (PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2)) =
        (-((1 / 2 : ℚ) ^ k / (k.factorial : ℚ))) • eulerProd ^ 2 := fun k => by
      rw [coeffU_mul, Finset.sum_eq_single k]
      · rw [Nat.sub_self, coeffU_embedQ, if_pos rfl, coeffU_C, map_neg, expPS_coeff, C_mul_eq_smul]
      · intro j hj hne; rw [coeffU_embedQ, if_neg (by have := Finset.mem_range.1 hj; omega), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hnot
    have h1 : evalZPS 1 0 (deltaZ J) = -eulerProd ^ 2 := by
      have := evalZPS_deltaZ_iter J 1
      rw [Function.iterate_one, Nat.factorial_one, Nat.cast_one, one_smul] at this
      rw [this, evalU_JProd_eq, coeffU_mul, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_self, Nat.sub_zero,
        coeffU_S_u_zero, coeffU_S_u_one, mul_zero, add_zero, mul_one, hA_c 0]
      simp [Nat.factorial]
    have h2 : evalZPS 1 0 (deltaZ (deltaZ J)) = -eulerProd ^ 2 := by
      have := evalZPS_deltaZ_iter J 2
      rw [Function.iterate_succ_apply', Function.iterate_one] at this
      have hS2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
      rw [this, evalU_JProd_eq, coeffU_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.reduceSub, coeffU_S_u_zero, coeffU_S_u_one, hS2, mul_zero, zero_add, add_zero, mul_one,
        hA_c 1, Nat.factorial, smul_smul]; norm_num
    have h3 : evalZPS 1 0 (deltaZ (deltaZ (deltaZ J))) = (-3 / 4 : ℚ) • eulerProd ^ 2 - (6 : ℚ) • (eulerProd ^ 2 * coeffU 3 S_u) := by
      have := evalZPS_deltaZ_iter J 3
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one] at this
      have hS2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
      rw [this, evalU_JProd_eq, coeffU_mul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Nat.reduceSub, coeffU_S_u_zero, coeffU_S_u_one, hS2, mul_zero, add_zero, mul_one,
        hA_c 0, hA_c 2, Nat.factorial, smul_add, smul_mul_assoc, smul_smul]
      ext n; simp only [map_add, map_sub, map_smul, smul_eq_mul]; norm_num; ring
    have hJv' : Jv = evalZPS (Jet5.expUnit 1) 0 (mapTheta Jet5.ofRing J) := by rw [← hJ_map]
    rw [hJv']
    refine ⟨by rw [hJv.1, h0], by rw [hJv.2.1, one_smul, h1],
      by rw [hJv.2.2.1, h2]; ext n; simp; ring,
      by rw [hJv.2.2.2.1, h3]; ext n; simp; ring⟩
  constructor
  · ext n; rw [sq, psJ4, PowerSeries.coeff_mk, ps_coeff_mul]
    have hc4 : ∀ (t : Finset ℕ) (u : ℕ → Jet5 ℚ), (∑ i ∈ t, u i).c4 = ∑ i ∈ t, (u i).c4 := fun t u => by
      induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
    rw [hc4]
    have hsum : ∑ i ∈ Finset.range (n + 1), (PowerSeries.coeff i Jv * PowerSeries.coeff (n - i) Jv).c4 =
        PowerSeries.coeff n (psJ0 Jv * psJ4 Jv + psJ1 Jv * psJ3 Jv + psJ2 Jv * psJ2 Jv + psJ3 Jv * psJ1 Jv + psJ4 Jv * psJ0 Jv) := by
      simp only [map_add, ps_coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [psJ0, psJ1, psJ2, psJ3, psJ4, PowerSeries.coeff_mk]; rfl
    rw [hsum, hJv_c.1, hJv_c.2.1, hJv_c.2.2.1, hJv_c.2.2.2]
    have hfold : (0 : PowerSeries ℚ) * psJ4 Jv + -eulerProd ^ 2 * ((-1 / 8 : ℚ) • eulerProd ^ 2 - eulerProd ^ 2 * coeffU 3 S_u) +
        (-1 / 2 : ℚ) • eulerProd ^ 2 * ((-1 / 2 : ℚ) • eulerProd ^ 2) +
        ((-1 / 8 : ℚ) • eulerProd ^ 2 - eulerProd ^ 2 * coeffU 3 S_u) * -eulerProd ^ 2 + psJ4 Jv * 0 =
        (2 : ℚ) • (eulerProd ^ 4 * coeffU 3 S_u) + (1 / 2 : ℚ) • eulerProd ^ 4 := by
      simp only [zero_mul, mul_zero, zero_add, add_zero, neg_mul, mul_neg, mul_sub, sub_mul,
        smul_mul_assoc, mul_smul_comm, smul_smul, neg_sub]
      have hp4 : eulerProd (K := ℚ) ^ 2 * eulerProd ^ 2 = eulerProd ^ 4 := by ring
      have hp4c : eulerProd (K := ℚ) ^ 2 * (eulerProd ^ 2 * coeffU 3 S_u) = eulerProd ^ 4 * coeffU 3 S_u := by ring
      have hp4c' : eulerProd (K := ℚ) ^ 2 * coeffU 3 S_u * eulerProd ^ 2 = eulerProd ^ 4 * coeffU 3 S_u := by ring
      rw [hp4, hp4c, hp4c']; ext m; simp; ring
    rw [hfold]
  · let WS := S_u * derivU (derivU S_u) - derivU S_u ^ 2
    have hWS : coeffU 0 WS = -1 ∧ coeffU 1 WS = 0 ∧ coeffU 2 WS = 0 ∧ coeffU 3 WS = 0 ∧
        coeffU 4 WS = (10 : ℚ) • coeffU 5 S_u - (3 : ℚ) • coeffU 3 S_u ^ 2 := by
      have h0 := coeffU_S_u_zero; have h1 := coeffU_S_u_one
      have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
      have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
      have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [WS, sq, coeffU_sub, coeffU_mul, coeffU_derivU, h0, h1]
      · simp [WS, sq, coeffU_sub, coeffU_mul, coeffU_derivU, Finset.sum_range_succ, h0, h1, h2]
      · simp only [WS, sq, coeffU_sub, coeffU_mul, coeffU_derivU, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, Nat.reduceSub, h0, h1, h2, h4, mul_zero, add_zero, zero_add, smul_zero,
          mul_smul_comm, smul_mul_assoc, smul_smul, one_mul, mul_one]
        ext m; simp; ring
      · simp [WS, sq, coeffU_sub, coeffU_mul, coeffU_derivU, Finset.sum_range_succ, Nat.reduceSub, h0, h1, h2, h4]
      · simp only [WS, sq, coeffU_sub, coeffU_mul, coeffU_derivU, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, Nat.reduceSub, h0, h1, h2, h4, h6, mul_zero, add_zero, zero_add, smul_zero,
          mul_smul_comm, smul_mul_assoc, smul_smul, one_mul, mul_one]
        ext m; simp; ring
    have hcW : coeffU 4 (evalU W) =
        ∑ i ∈ Finset.range 5, ((1 / (i.factorial : ℚ)) • eulerProd ^ 4) * coeffU (4 - i) WS := by
      rw [evalU_WNum_eq, coeffU_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : coeffU i (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4)) = (1 / (i.factorial : ℚ)) • eulerProd ^ 4 := by
        rw [coeffU_mul, Finset.sum_eq_single i]
        · rw [Nat.sub_self, coeffU_embedQ, if_pos rfl, coeffU_C, expPS_coeff, one_pow, C_mul_eq_smul]
        · intro j hj hne; rw [coeffU_embedQ, if_neg (by have := Finset.mem_range.1 hj; omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self i)) hnot
      rw [he]
    have hWv' : Wv = evalZPS (Jet5.expUnit 1) 0 (mapTheta Jet5.ofRing W) := by rw [← hW_map]
    rw [hWv', hWv.2.2.2.2, show deltaZ (deltaZ (deltaZ (deltaZ W))) = (deltaZ^[4]) W from rfl,
      evalZPS_deltaZ_iter W 4, hcW]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub,
      hWS.1, hWS.2.1, hWS.2.2.1, hWS.2.2.2.1, hWS.2.2.2.2, Nat.factorial, mul_zero, zero_add,
      mul_neg, mul_one, smul_mul_assoc, smul_smul, smul_add, smul_neg]
    ext m; simp; ring
private lemma weierstrass_tsJ4 :
    let J : ThetaSeries ℚ := JProd (1 : ℚˣ)
    let J1 := deltaZ J; let J2 := deltaZ J1; let J3 := deltaZ J2; let J4 := deltaZ J3
    let W : ThetaSeries ℚ := WNum (1 : ℚˣ)
    let Jv := evalZPS (Jet5.expUnit 1) 0 (JProd (1 : (Jet5 ℚ)ˣ))
    let Wv := evalZPS (Jet5.expUnit 1) 0 (WNum (1 : (Jet5 ℚ)ˣ))
    embedPS (psJ4 (Jv ^ 2)) * W - embedPS (psJ4 Wv) * J ^ 2 =
      embedPS (eulerProd ^ 4) *
        (C (1 / 24 : ℚ) * (J * J) + C (1 / 2 : ℚ) * (J * J2 - J1 * J1) +
          C (1 / 12 : ℚ) * (J * J4 - C (4 : ℚ) * (J1 * J3) + C (3 : ℚ) * (J2 * J2))) := by
  intro J J1 J2 J3 J4 W Jv Wv
  have hw4 := congrArg tsJ4 (weierstrass_diff (Jet5.expUnit 1))
  have hJ_map : JProd (1 : (Jet5 ℚ)ˣ) = mapTheta Jet5.ofRing J := by rw [mapTheta_JProd, map_one]
  have hW_map : WNum (1 : (Jet5 ℚ)ˣ) = mapTheta Jet5.ofRing W := by
    dsimp only [WNum, W, J]
    have hm_sub : ∀ f g : ThetaSeries ℚ, mapTheta Jet5.ofRing (f - g) = mapTheta Jet5.ofRing f - mapTheta Jet5.ofRing g := fun f g =>
      map_sub (mapThetaHom Jet5.ofRing) f g
    have hm_mul : ∀ f g : ThetaSeries ℚ, mapTheta Jet5.ofRing (f * g) = mapTheta Jet5.ofRing f * mapTheta Jet5.ofRing g := fun f g =>
      map_mul (mapThetaHom Jet5.ofRing) f g
    rw [hm_sub, hm_mul, hm_mul, mapTheta_deltaZ, mapTheta_deltaZ, ← hJ_map]
  have hts_embed4 : ∀ p : PowerSeries (Jet5 ℚ), tsJ4 (embedPS p) = embedPS (psJ4 p) := fun p => by
    apply eq_iff; intro m n; change ((embedPS p).coeff m n).c4 = _; simp only [embedPS_coeff]; split_ifs
    · simp [psJ4]
    · rfl
  have hts_of : ∀ g : ThetaSeries ℚ,
      tsJ0 (mapTheta Jet5.ofRing g) = g ∧ tsJ1 (mapTheta Jet5.ofRing g) = 0 ∧
      tsJ2 (mapTheta Jet5.ofRing g) = 0 ∧ tsJ3 (mapTheta Jet5.ofRing g) = 0 ∧
      tsJ4 (mapTheta Jet5.ofRing g) = 0 := fun g => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (apply eq_iff; intro m n; rfl)
  have hts_sub : ∀ f g : ThetaSeries (Jet5 ℚ), tsJ4 (f - g) = tsJ4 f - tsJ4 g := fun f g => by
    apply eq_iff; intro m n; rfl
  have hLHS4 : tsJ4 (embedPS (Jv ^ 2) * WNum 1 - embedPS Wv * (JProd 1) ^ 2) =
      embedPS (psJ4 (Jv ^ 2)) * W - embedPS (psJ4 Wv) * J ^ 2 := by
    rw [hts_sub, tsJ4_mul, tsJ4_mul, hW_map, show (JProd (1 : (Jet5 ℚ)ˣ)) ^ 2 = mapTheta Jet5.ofRing (J ^ 2) by
      rw [sq, sq, hJ_map]; exact (map_mul (mapThetaHom Jet5.ofRing) J J).symm]
    rw [(hts_of W).1, (hts_of W).2.1, (hts_of W).2.2.1, (hts_of W).2.2.2.1, (hts_of W).2.2.2.2,
      (hts_of (J ^ 2)).1, (hts_of (J ^ 2)).2.1, (hts_of (J ^ 2)).2.2.1, (hts_of (J ^ 2)).2.2.2.1, (hts_of (J ^ 2)).2.2.2.2,
      hts_embed4 (Jv ^ 2), hts_embed4 Wv]
    simp
  have hRHS4 : tsJ4 (C ((Jet5.expUnit 1 : (Jet5 ℚ)ˣ) : Jet5 ℚ) * embedPS (eulerProd ^ 4) *
      JProd (Jet5.expUnit 1) * JProd (Jet5.expUnit (-1))) =
      embedPS (eulerProd ^ 4) *
        (C (1 / 24 : ℚ) * (J * J) + C (1 / 2 : ℚ) * (J * J2 - J1 * J1) +
          C (1 / 12 : ℚ) * (J * J4 - C (4 : ℚ) * (J1 * J3) + C (3 : ℚ) * (J2 * J2))) := by
    have heu : embedPS (eulerProd (K := Jet5 ℚ) ^ 4) = mapTheta Jet5.ofRing (embedPS (eulerProd ^ 4)) := by
      apply eq_iff; intro m n
      simp only [embedPS_coeff, mapTheta_coeff]
      split_ifs with h
      · have hm : PowerSeries.map Jet5.ofRing (eulerProd (K := ℚ) ^ 4) = eulerProd (K := Jet5 ℚ) ^ 4 := by
          rw [map_pow, map_eulerProd]
        rw [← hm, PowerSeries.coeff_map]
      · simp
    have hassoc : C ((Jet5.expUnit 1 : (Jet5 ℚ)ˣ) : Jet5 ℚ) * embedPS (eulerProd ^ 4) *
        JProd (Jet5.expUnit 1) * JProd (Jet5.expUnit (-1)) =
        embedPS (eulerProd ^ 4) * (C ((Jet5.expUnit 1 : (Jet5 ℚ)ˣ) : Jet5 ℚ) *
          (JProd (Jet5.expUnit 1) * JProd (Jet5.expUnit (-1)))) := by ring
    rw [hassoc, heu, tsJ4_mul, (hts_of _).1, (hts_of _).2.1, (hts_of _).2.2.1, (hts_of _).2.2.2.1, (hts_of _).2.2.2.2]
    simp only [zero_mul, add_zero]; congr 1
    let P := JProd (Jet5.expUnit 1) * JProd (Jet5.expUnit (-1))
    have hJp := tsJ_JProd_exp 1
    have hJm := tsJ_JProd_exp (-1)
    have hP0 : tsJ0 P = J * J := by
      let c0Hom : Jet5 ℚ →+* ℚ := {
        toFun := Jet5.c0, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
      apply eq_iff; intro m n
      change (mapThetaHom c0Hom (JProd _ * JProd _)).coeff m n = _
      rw [map_mul]; change (tsJ0 (JProd (Jet5.expUnit 1)) * tsJ0 (JProd (Jet5.expUnit (-1)))).coeff m n = _
      rw [hJp.1, hJm.1]
    have htsC : ∀ (g : ThetaSeries (Jet5 ℚ)),
        tsJ4 (C ((Jet5.expUnit 1 : (Jet5 ℚ)ˣ) : Jet5 ℚ) * g) =
          tsJ4 g + tsJ3 g + C (1 / 2 : ℚ) * tsJ2 g + C (1 / 6 : ℚ) * tsJ1 g + C (1 / 24 : ℚ) * tsJ0 g := fun g => by
      apply eq_iff; intro m n
      change ((C ((Jet5.expUnit 1 : (Jet5 ℚ)ˣ) : Jet5 ℚ) * g).coeff m n).c4 = _
      rw [C_mul_coeff]; simp only [add_coeff, C_mul_coeff]
      change 1 * (g.coeff m n).c4 + 1 * (g.coeff m n).c3 + (1 ^ 2 / 2) * (g.coeff m n).c2 +
          (1 ^ 3 / 6) * (g.coeff m n).c1 + (1 ^ 4 / 24) * (g.coeff m n).c0 =
        (g.coeff m n).c4 + (g.coeff m n).c3 + (1 / 2) * (g.coeff m n).c2 + (1 / 6) * (g.coeff m n).c1 + (1 / 24) * (g.coeff m n).c0
      ring
    have hP123 := tsJ123_mul (JProd (Jet5.expUnit 1)) (JProd (Jet5.expUnit (-1)))
    have hP4 := tsJ4_mul (JProd (Jet5.expUnit 1)) (JProd (Jet5.expUnit (-1)))
    rw [htsC P, hP0, hP123.1, hP123.2.1, hP123.2.2, hP4,
      hJp.1, hJp.2.1, hJp.2.2.1, hJp.2.2.2.1, hJp.2.2.2.2,
      hJm.1, hJm.2.1, hJm.2.2.1, hJm.2.2.2.1, hJm.2.2.2.2]
    apply eq_iff; intro m n
    simp only [add_coeff, sub_coeff, C_mul_coeff]
    have hCL : ∀ (a : ℚ) (f g : ThetaSeries ℚ), (C a * f * g).coeff m n = a * (f * g).coeff m n := fun a f g => by
      rw [mul_assoc, C_mul_coeff]
    have hCR : ∀ (a : ℚ) (f g : ThetaSeries ℚ), (f * (C a * g)).coeff m n = a * (f * g).coeff m n := fun a f g => by
      rw [← mul_assoc, mul_comm f (C a), mul_assoc, C_mul_coeff]
    have hcm : ∀ (f g : ThetaSeries ℚ), (f * g).coeff m n = (g * f).coeff m n := fun f g => by rw [mul_comm]
    simp only [hCL, hCR]
    dsimp only [J4, J3, J2, J1, J]
    rw [hcm (deltaZ (JProd 1)) (JProd 1), hcm (deltaZ (deltaZ (JProd 1))) (JProd 1),
      hcm (deltaZ (deltaZ (deltaZ (JProd 1)))) (JProd 1),
      hcm (deltaZ (deltaZ (deltaZ (deltaZ (JProd 1))))) (JProd 1),
      hcm (deltaZ (deltaZ (deltaZ (JProd 1)))) (deltaZ (JProd 1))]
    ring_nf
  have hinv_u : (Jet5.expUnit 1)⁻¹ = Jet5.expUnit (-1) := rfl
  rw [hinv_u, hLHS4, hRHS4] at hw4
  exact hw4
set_option maxHeartbeats 800000 in
theorem weierstrass_ode_S_u :
    let S1 := derivU S_u
    let S2 := derivU S1
    let S3 := derivU S2
    let S4 := derivU S3
    let s3 := coeffU 3 S_u
    let s5 := coeffU 5 S_u
    S_u * S4 - (4 : ℚ) • (S1 * S3) + (3 : ℚ) • (S2 ^ 2) =
      (24 : ℚ) • (embedQ s3 * (S_u * S2 - S1 ^ 2)) -
      (12 : ℚ) • (embedQ ((10 : ℚ) • s5 - (3 : ℚ) • s3 ^ 2) * S_u ^ 2) := by
  intro S1 S2 S3 S4 s3 s5
  let J : ThetaSeries ℚ := JProd (1 : ℚˣ)
  let J1 := deltaZ J; let J2 := deltaZ J1; let J3 := deltaZ J2; let J4 := deltaZ J3
  let W : ThetaSeries ℚ := WNum (1 : ℚˣ)
  have hwU := congrArg evalU weierstrass_tsJ4
  have hminE : ∀ p : PowerSeries ℚ, 0 ≤ (embedPS p).minSlope 0 := fun p =>
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      rw [embedPS_coeff] at hne; by_cases h : m = 0 ∧ 0 ≤ k
      · rw [h.1]; linarith [h.2]
      · rw [if_neg h] at hne; exact absurd rfl hne
  have hminJ : 0 ≤ J.minSlope 0 :=
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by linarith [JProd_support_nonneg (1 : ℚˣ) hne]
  have hminDZ : ∀ f : ThetaSeries ℚ, 0 ≤ f.minSlope 0 → 0 ≤ (deltaZ f).minSlope 0 := fun f hf =>
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      rw [deltaZ_coeff] at hne; linarith [f.minSlope_le 0 (right_ne_zero_of_mul hne)]
  have hminMul : ∀ f g : ThetaSeries ℚ, 0 ≤ f.minSlope 0 → 0 ≤ g.minSlope 0 → 0 ≤ (f * g).minSlope 0 := fun f g hf hg =>
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      classical
      change (f.mul g).coeff m k ≠ 0 at hne
      have hex : ∃ p ∈ (mul_support_finite f g m k).toFinset, f.coeff p.1 p.2 * g.coeff (m - p.1) (k - p.2) ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finset.sum_eq_zero hall)
      rcases hex with ⟨p, hp, _⟩
      have ⟨hfp, hgp⟩ := (Set.Finite.mem_toFinset _).1 hp
      have h1 := f.minSlope_le 0 hfp; have h2 := g.minSlope_le 0 hgp
      simp only [zero_mul, add_zero] at h1 h2 ⊢; linarith
  have hminAdd : ∀ f g : ThetaSeries ℚ, 0 ≤ f.minSlope 0 → 0 ≤ g.minSlope 0 → 0 ≤ (f + g).minSlope 0 := fun f g hf hg =>
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      rw [add_coeff] at hne
      by_cases hf0 : f.coeff m k ≠ 0
      · linarith [f.minSlope_le 0 hf0]
      · push Not at hf0; rw [hf0, zero_add] at hne; linarith [g.minSlope_le 0 hne]
  have hminSub : ∀ f g : ThetaSeries ℚ, 0 ≤ f.minSlope 0 → 0 ≤ g.minSlope 0 → 0 ≤ (f - g).minSlope 0 := fun f g hf hg =>
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      rw [sub_coeff] at hne
      by_cases hf0 : f.coeff m k ≠ 0
      · linarith [f.minSlope_le 0 hf0]
      · push Not at hf0; rw [hf0, zero_sub, neg_ne_zero] at hne; linarith [g.minSlope_le 0 hne]
  have hminC : ∀ (c : ℚ) (f : ThetaSeries ℚ), 0 ≤ f.minSlope 0 → 0 ≤ (C c * f).minSlope 0 := fun c f hf =>
    minSlope_ge_of_bound _ 0 0 (le_refl 0) fun m k hne => by
      rw [C_mul_coeff] at hne; linarith [f.minSlope_le 0 (right_ne_zero_of_mul hne)]
  have hminJ1 := hminDZ _ hminJ; have hminJ2 := hminDZ _ hminJ1
  have hminJ3 := hminDZ _ hminJ2; have hminJ4 := hminDZ _ hminJ3
  have hminW : 0 ≤ W.minSlope 0 := hminSub _ _ (hminMul _ _ hminJ hminJ2) (hminMul _ _ hminJ1 hminJ1)
  rw [evalU_sub, evalU_mul (hminE _) hminW, evalU_mul (hminE _) (by rw [sq]; exact hminMul _ _ hminJ hminJ),
    evalU_mul (hminE _) (hminAdd _ _ (hminAdd _ _ (hminC _ _ (hminMul _ _ hminJ hminJ))
      (hminC _ _ (hminSub _ _ (hminMul _ _ hminJ hminJ2) (hminMul _ _ hminJ1 hminJ1))))
      (hminC _ _ (hminAdd _ _ (hminSub _ _ (hminMul _ _ hminJ hminJ4) (hminC _ _ (hminMul _ _ hminJ1 hminJ3)))
        (hminC _ _ (hminMul _ _ hminJ2 hminJ2)))))] at hwU
  obtain ⟨hJv2_4, hWv4⟩ := evalZPS_Jv_Wv_jets
  rw [hJv2_4, hWv4] at hwU
  simp only [evalU_embedPS, evalU_add, evalU_sub, evalU_C_mul, sq] at hwU
  have hJJ : evalU (JProd (1 : ℚˣ) * JProd (1 : ℚˣ)) = evalU (JProd (1 : ℚˣ)) * evalU (JProd (1 : ℚˣ)) :=
    evalU_mul hminJ hminJ
  simp only [hJJ, evalU_mul hminJ hminJ, evalU_mul hminJ hminJ2, evalU_mul hminJ1 hminJ1,
    evalU_mul hminJ hminJ4, evalU_mul hminJ1 hminJ3, evalU_mul hminJ2 hminJ2,
    evalU_deltaZ] at hwU
  obtain ⟨hJ1U, hJ2U, hJ3U, hJ4U⟩ := derivU_JProd_iter
  rw [hJ4U, hJ3U, hJ2U, hJ1U, evalU_WNum_eq, evalU_JProd_eq] at hwU
  let A := PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2)
  have hA2 : A * A = PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) := by
    dsimp only [A]
    have he1 : PowerSeries.C (-expPS (1 / 2)) * PowerSeries.C (-expPS (1 / 2)) = PowerSeries.C (expPS 1) := by
      rw [← map_mul, neg_mul_neg, expPS_add]; norm_num
    have heu4 : embedQ (eulerProd ^ 2) * embedQ (eulerProd ^ 2) = embedQ (eulerProd ^ 4) := by
      rw [← map_mul]; congr 1; ring
    calc PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2) * (PowerSeries.C (-expPS (1 / 2)) * embedQ (eulerProd ^ 2))
        = (PowerSeries.C (-expPS (1 / 2)) * PowerSeries.C (-expPS (1 / 2))) *
          (embedQ (eulerProd ^ 2) * embedQ (eulerProd ^ 2)) := by ring
      _ = _ := by rw [he1, heu4]
  let Uinv := (12 : ℚ) • (PowerSeries.C (expPS (-1)) * embedQ (partGF ^ 8))
  have hinv : PowerSeries.C (expPS (-1)) * embedQ (partGF ^ 8) * (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * embedQ (eulerProd ^ 4)) = 1 := by
    have he : PowerSeries.C (expPS (-1)) * PowerSeries.C (expPS 1) = 1 := by
      rw [← map_mul, expPS_add, neg_add_cancel, expPS_zero, map_one]
    have hu : embedQ (partGF ^ 8) * embedQ (eulerProd ^ 4) * embedQ (eulerProd ^ 4) = 1 := by
      have hu_ps : partGF ^ 8 * eulerProd ^ 4 * eulerProd ^ 4 = (1 : PowerSeries ℚ) := by
        calc partGF ^ 8 * eulerProd ^ 4 * eulerProd ^ 4 = (eulerProd * partGF) ^ 8 := by ring
          _ = 1 := by rw [eulerProd_mul_partGF, one_pow]
      rw [← map_mul, ← map_mul, hu_ps]; exact map_one (PowerSeries.map PowerSeries.C)
    calc PowerSeries.C (expPS (-1)) * embedQ (partGF ^ 8) * (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * embedQ (eulerProd ^ 4))
        = (PowerSeries.C (expPS (-1)) * PowerSeries.C (expPS 1)) * (embedQ (partGF ^ 8) * embedQ (eulerProd ^ 4) * embedQ (eulerProd ^ 4)) := by ring
      _ = 1 := by rw [he, hu, one_mul]
  have h12 := congrArg (Uinv * ·) hwU
  have hem_sm : ∀ (c : ℚ) (f : PowerSeries ℚ), embedQ (c • f) = c • embedQ f := fun c f => by
    refine PowerSeries.ext fun n => PowerSeries.ext fun k => ?_
    rw [coeff_qsmul, map_smul, PowerSeries.coeff_map, PowerSeries.coeff_map, map_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  simp only [map_add, map_sub, map_mul, hem_sm, qsmul_eq_CC] at h12 ⊢
  have hfac : ∀ X Y : PowerSeries (PowerSeries ℚ), A * X * (A * Y) = (A * A) * (X * Y) := fun _ _ => by ring
  have hL_eq : Uinv * (((PowerSeries.C (PowerSeries.C 2) * (embedQ (eulerProd ^ 4) * embedQ s3) +
        PowerSeries.C (PowerSeries.C (1 / 2)) * embedQ (eulerProd ^ 4)) *
        (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * (S_u * S2 - S1 * S1))) -
      ((PowerSeries.C (PowerSeries.C (-1 / 24)) * embedQ (eulerProd ^ 4) +
        embedQ (eulerProd ^ 4) * (PowerSeries.C (PowerSeries.C 10) * embedQ s5 -
          PowerSeries.C (PowerSeries.C 3) * (embedQ s3 * embedQ s3))) * (A * S_u * (A * S_u)))) =
      PowerSeries.C (PowerSeries.C 24) * (embedQ s3 * (S_u * S2 - S1 * S1)) -
      PowerSeries.C (PowerSeries.C 12) * ((PowerSeries.C (PowerSeries.C 10) * embedQ s5 -
        PowerSeries.C (PowerSeries.C 3) * (embedQ s3 * embedQ s3)) * (S_u * S_u)) +
      PowerSeries.C (PowerSeries.C 6) * (S_u * S2 - S1 * S1) + PowerSeries.C (PowerSeries.C (1 / 2)) * (S_u * S_u) := by
    rw [hfac, hA2]; dsimp only [Uinv]; rw [qsmul_eq_CC]
    calc PowerSeries.C (PowerSeries.C 12) * (PowerSeries.C (expPS (-1)) * embedQ (partGF ^ 8)) *
          ((PowerSeries.C (PowerSeries.C 2) * (embedQ (eulerProd ^ 4) * embedQ s3) +
            PowerSeries.C (PowerSeries.C (1 / 2)) * embedQ (eulerProd ^ 4)) *
            (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * (S_u * S2 - S1 * S1)) -
          (PowerSeries.C (PowerSeries.C (-1 / 24)) * embedQ (eulerProd ^ 4) +
            embedQ (eulerProd ^ 4) * (PowerSeries.C (PowerSeries.C 10) * embedQ s5 -
              PowerSeries.C (PowerSeries.C 3) * (embedQ s3 * embedQ s3))) *
            (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * (S_u * S_u)))
        = (PowerSeries.C (expPS (-1)) * embedQ (partGF ^ 8) *
            (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * embedQ (eulerProd ^ 4))) *
          (PowerSeries.C (PowerSeries.C 12) *
            ((PowerSeries.C (PowerSeries.C 2) * embedQ s3 + PowerSeries.C (PowerSeries.C (1 / 2))) * (S_u * S2 - S1 * S1) -
            (PowerSeries.C (PowerSeries.C (-1 / 24)) +
              (PowerSeries.C (PowerSeries.C 10) * embedQ s5 -
                PowerSeries.C (PowerSeries.C 3) * (embedQ s3 * embedQ s3))) * (S_u * S_u))) := by ring
      _ = _ := by
        rw [hinv, one_mul]
        simp only [← qsmul_eq_CC, mul_add, add_mul, mul_sub, sub_mul,
          smul_mul_assoc, mul_smul_comm, smul_smul]
        norm_num
        simp only [qsmul_eq_CC]; ring
  have hR_eq : Uinv * (embedQ (eulerProd ^ 4) *
      (PowerSeries.C (PowerSeries.C (1 / 24)) * (A * S_u * (A * S_u)) +
        PowerSeries.C (PowerSeries.C (1 / 2)) * (A * S_u * (A * (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u)) -
          A * (S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u) * (A * (S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u))) +
        PowerSeries.C (PowerSeries.C (1 / 12)) *
          (A * S_u * (A * (S4 + PowerSeries.C (PowerSeries.C 2) * S3 + PowerSeries.C (PowerSeries.C (3 / 2)) * S2 +
            PowerSeries.C (PowerSeries.C (1 / 2)) * S1 + PowerSeries.C (PowerSeries.C (1 / 16)) * S_u)) -
          PowerSeries.C (PowerSeries.C 4) * (A * (S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u) *
            (A * (S3 + PowerSeries.C (PowerSeries.C (3 / 2)) * S2 + PowerSeries.C (PowerSeries.C (3 / 4)) * S1 +
              PowerSeries.C (PowerSeries.C (1 / 8)) * S_u))) +
          PowerSeries.C (PowerSeries.C 3) * (A * (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u) *
            (A * (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u)))))) =
      S_u * S4 - PowerSeries.C (PowerSeries.C 4) * (S1 * S3) + PowerSeries.C (PowerSeries.C 3) * (S2 * S2) +
      PowerSeries.C (PowerSeries.C 6) * (S_u * S2 - S1 * S1) + PowerSeries.C (PowerSeries.C (1 / 2)) * (S_u * S_u) := by
    simp only [hfac, hA2]; dsimp only [Uinv]; rw [qsmul_eq_CC]
    calc PowerSeries.C (PowerSeries.C 12) * (PowerSeries.C (expPS (-1)) * embedQ (partGF ^ 8)) *
          (embedQ (eulerProd ^ 4) *
            (PowerSeries.C (PowerSeries.C (1 / 24)) * (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * (S_u * S_u)) +
              PowerSeries.C (PowerSeries.C (1 / 2)) *
                (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * (S_u * (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u)) -
                  PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * ((S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u) * (S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u))) +
              PowerSeries.C (PowerSeries.C (1 / 12)) *
                (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * (S_u * (S4 + PowerSeries.C (PowerSeries.C 2) * S3 + PowerSeries.C (PowerSeries.C (3 / 2)) * S2 +
                  PowerSeries.C (PowerSeries.C (1 / 2)) * S1 + PowerSeries.C (PowerSeries.C (1 / 16)) * S_u)) -
                PowerSeries.C (PowerSeries.C 4) * (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * ((S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u) *
                  (S3 + PowerSeries.C (PowerSeries.C (3 / 2)) * S2 + PowerSeries.C (PowerSeries.C (3 / 4)) * S1 +
                    PowerSeries.C (PowerSeries.C (1 / 8)) * S_u))) +
                PowerSeries.C (PowerSeries.C 3) * (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * ((S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u) *
                  (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u))))))
        = (PowerSeries.C (expPS (-1)) * embedQ (partGF ^ 8) *
            (PowerSeries.C (expPS 1) * embedQ (eulerProd ^ 4) * embedQ (eulerProd ^ 4))) *
          (PowerSeries.C (PowerSeries.C 12) *
            (PowerSeries.C (PowerSeries.C (1 / 24)) * (S_u * S_u) +
              PowerSeries.C (PowerSeries.C (1 / 2)) * (S_u * (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u) -
                (S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u) * (S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u)) +
              PowerSeries.C (PowerSeries.C (1 / 12)) *
                (S_u * (S4 + PowerSeries.C (PowerSeries.C 2) * S3 + PowerSeries.C (PowerSeries.C (3 / 2)) * S2 +
                  PowerSeries.C (PowerSeries.C (1 / 2)) * S1 + PowerSeries.C (PowerSeries.C (1 / 16)) * S_u) -
                PowerSeries.C (PowerSeries.C 4) * ((S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u) *
                  (S3 + PowerSeries.C (PowerSeries.C (3 / 2)) * S2 + PowerSeries.C (PowerSeries.C (3 / 4)) * S1 +
                    PowerSeries.C (PowerSeries.C (1 / 8)) * S_u)) +
                PowerSeries.C (PowerSeries.C 3) * ((S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u) *
                  (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u))))) := by ring
      _ = _ := by
        rw [hinv, one_mul]
        have h16 : (16 : ℚ) • (PowerSeries.C (PowerSeries.C 12) *
            (PowerSeries.C (PowerSeries.C (1 / 24)) * (S_u * S_u) +
              PowerSeries.C (PowerSeries.C (1 / 2)) * (S_u * (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u) -
                (S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u) * (S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u)) +
              PowerSeries.C (PowerSeries.C (1 / 12)) *
                (S_u * (S4 + PowerSeries.C (PowerSeries.C 2) * S3 + PowerSeries.C (PowerSeries.C (3 / 2)) * S2 +
                  PowerSeries.C (PowerSeries.C (1 / 2)) * S1 + PowerSeries.C (PowerSeries.C (1 / 16)) * S_u) -
                PowerSeries.C (PowerSeries.C 4) * ((S1 + PowerSeries.C (PowerSeries.C (1 / 2)) * S_u) *
                  (S3 + PowerSeries.C (PowerSeries.C (3 / 2)) * S2 + PowerSeries.C (PowerSeries.C (3 / 4)) * S1 +
                    PowerSeries.C (PowerSeries.C (1 / 8)) * S_u)) +
                PowerSeries.C (PowerSeries.C 3) * ((S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u) *
                  (S2 + S1 + PowerSeries.C (PowerSeries.C (1 / 4)) * S_u))))) =
          (16 : ℚ) • (S_u * S4 - PowerSeries.C (PowerSeries.C 4) * (S1 * S3) + PowerSeries.C (PowerSeries.C 3) * (S2 * S2) +
            PowerSeries.C (PowerSeries.C 6) * (S_u * S2 - S1 * S1) + PowerSeries.C (PowerSeries.C (1 / 2)) * (S_u * S_u)) := by
          simp only [← qsmul_eq_CC, mul_add, add_mul, mul_sub, smul_add, smul_sub,
            smul_mul_assoc, mul_smul_comm, smul_smul]
          norm_num
          simp only [qsmul_eq_CC, map_ofNat]; ring
        have hcan := congrArg ((16 : ℚ)⁻¹ • ·) h16
        rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, one_smul] at hcan
  dsimp only [A, S4, S3, S2, S1, s3, s5] at hL_eq hR_eq ⊢
  simp only [sq] at h12 hL_eq hR_eq ⊢
  rw [hL_eq, hR_eq] at h12
  calc S_u * S4 - PowerSeries.C (PowerSeries.C 4) * (S1 * S3) + PowerSeries.C (PowerSeries.C 3) * (S2 * S2)
      = (S_u * S4 - PowerSeries.C (PowerSeries.C 4) * (S1 * S3) + PowerSeries.C (PowerSeries.C 3) * (S2 * S2) +
          PowerSeries.C (PowerSeries.C 6) * (S_u * S2 - S1 * S1) + PowerSeries.C (PowerSeries.C (1 / 2)) * (S_u * S_u)) -
        PowerSeries.C (PowerSeries.C 6) * (S_u * S2 - S1 * S1) - PowerSeries.C (PowerSeries.C (1 / 2)) * (S_u * S_u) := by ring
    _ = _ := by rw [← h12]; dsimp only [S4, S3, S2, S1, s3, s5, embedQ]; rw [map_mul]; ring
private lemma coeffU_weierstrass_ode (n : ℕ) :
    let s := fun k => coeffU k S_u
    let c1 := fun k => (((k + 1 : ℕ) : ℚ) • s (k + 1))
    let c2 := fun k => ((((k + 1 : ℕ) * (k + 2 : ℕ) : ℕ) : ℚ) • s (k + 2))
    let c3 := fun k => ((((k + 1 : ℕ) * (k + 2 : ℕ) * (k + 3 : ℕ) : ℕ) : ℚ) • s (k + 3))
    let c4 := fun k => ((((k + 1 : ℕ) * (k + 2 : ℕ) * (k + 3 : ℕ) * (k + 4 : ℕ) : ℕ) : ℚ) • s (k + 4))
    ∑ i ∈ Finset.range (n + 1), (s i * c4 (n - i) - (4 : ℚ) • (c1 i * c3 (n - i)) + (3 : ℚ) • (c2 i * c2 (n - i))) =
      (24 : ℚ) • (s 3 * ∑ i ∈ Finset.range (n + 1), (s i * c2 (n - i) - c1 i * c1 (n - i))) -
      (12 : ℚ) • (((10 : ℚ) • s 5 - (3 : ℚ) • s 3 ^ 2) * ∑ i ∈ Finset.range (n + 1), s i * s (n - i)) := by
  have h := congrArg (coeffU n) weierstrass_ode_S_u
  have hc_d1 : ∀ k, coeffU k (derivU S_u) = (((k + 1 : ℕ) : ℚ) • coeffU (k + 1) S_u) := fun k => by
    rw [coeffU_derivU]; push_cast; rfl
  have hc_d2 : ∀ k, coeffU k (derivU (derivU S_u)) = ((((k + 1 : ℕ) * (k + 2 : ℕ) : ℕ) : ℚ) • coeffU (k + 2) S_u) := fun k => by
    rw [coeffU_derivU, coeffU_derivU, smul_smul]; congr 1; push_cast; ring
  have hc_d3 : ∀ k, coeffU k (derivU (derivU (derivU S_u))) = ((((k + 1 : ℕ) * (k + 2 : ℕ) * (k + 3 : ℕ) : ℕ) : ℚ) • coeffU (k + 3) S_u) := fun k => by
    rw [coeffU_derivU, hc_d2, smul_smul]; congr 1; push_cast; ring
  have hc_d4 : ∀ k, coeffU k (derivU (derivU (derivU (derivU S_u)))) =
      ((((k + 1 : ℕ) * (k + 2 : ℕ) * (k + 3 : ℕ) * (k + 4 : ℕ) : ℕ) : ℚ) • coeffU (k + 4) S_u) := fun k => by
    rw [coeffU_derivU, hc_d3, smul_smul]; congr 1; push_cast; ring
  have hc_em : ∀ (f : PowerSeries ℚ) (G : PowerSeries (PowerSeries ℚ)),
      coeffU n (embedQ f * G) = f * coeffU n G := fun f G => by
    rw [coeffU_mul, Finset.sum_eq_single 0]
    · simp [coeffU_embedQ]
    · intro i _ hi; simp [coeffU_embedQ, hi]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h0
  simp only [sq, coeffU_add, coeffU_sub, coeffU_qsmul, hc_em, coeffU_mul, hc_d1, hc_d2, hc_d3, hc_d4] at h ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum] at h ⊢
  exact h
private lemma qsmul_int_eq (z : ℤ) (f : PowerSeries ℚ) : (z : ℚ) • f = (z : PowerSeries ℚ) * f := by
  rw [← C_mul_eq_smul, map_intCast]
private lemma ps_int_mul_cancel {z : ℤ} (hz : z ≠ 0) {f : PowerSeries ℚ} (h : (z : PowerSeries ℚ) * f = 0) : f = 0 := by
  rw [← qsmul_int_eq] at h
  exact (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 hz)
theorem E8_eq : E8 = E4 ^ 2 := by
  have hrec9 := coeffU_S_u_odd_step 9 (by omega) (by omega)
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  have h8 : coeffU 8 S_u = 0 := coeffU_S_u_even 4 (by omega)
  have hode6 := congrArg ((1393459200 : ℚ) • ·) (coeffU_weierstrass_ode 6)
  simp only [sum_Icc_1_9, Nat.reduceSub,
    eSer, coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, coeffU_S_u_3, coeffU_S_u_5, coeffU_S_u_7,
    mul_zero, add_zero, zero_add, mul_one] at hrec9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.reduceAdd,
    coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, coeffU_S_u_3, coeffU_S_u_5, coeffU_S_u_7, hrec9,
    zero_mul, mul_zero, add_zero, zero_add, smul_zero, sub_zero] at hode6
  simp only [mul_add, add_mul, mul_sub, sub_mul, sq, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at hode6
  norm_num at hode6
  simp only [← C_mul_eq_smul, map_ofNat] at hode6
  have hdiff : (145152 : PowerSeries ℚ) * (E8 - E4 ^ 2) = 0 := by linear_combination -hode6
  exact sub_eq_zero.1 (ps_int_mul_cancel (z := 145152) (by decide) (by simpa using hdiff))
theorem ramanujan_E6 : (2 : ℚ) • deltaPS E6 = E2 * E6 - E4 ^ 2 := by
  have hrec9 := coeffU_S_u_odd_step 9 (by omega) (by omega)
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  have h8 : coeffU 8 S_u = 0 := coeffU_S_u_even 4 (by omega)
  simp only [sum_Icc_1_9, Nat.reduceSub,
    eSer, coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, coeffU_S_u_3, coeffU_S_u_5, coeffU_S_u_7, E8_eq,
    mul_zero, add_zero, zero_add, mul_one] at hrec9
  have h := congrArg ((1393459200 : ℚ) • ·) (coeffU_heat_S_u 7)
  have hd2 : deltaPS E2 = (1 / 12 : ℚ) • (E2 ^ 2 - E4) := by rw [← ramanujan_E2, smul_smul]; norm_num
  have hd4 : deltaPS E4 = (1 / 3 : ℚ) • (E2 * E4 - E6) := by rw [← ramanujan_E4, smul_smul]; norm_num
  rw [coeffU_S_u_7, hrec9, deltaPS_add, deltaPS_sub, deltaPS_smul, deltaPS_smul, deltaPS_smul,
    deltaPS_pow, deltaPS_mul, hd2, hd4, C_mul_eq_smul, show (3 - 1 : ℕ) = 2 by rfl] at h
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at h
  norm_num at h
  simp only [← C_mul_eq_smul, map_ofNat] at h ⊢
  have hdiff : (30720 : PowerSeries ℚ) * ((2 : PowerSeries ℚ) * deltaPS E6 - (E2 * E6 - E4 ^ 2)) = 0 := by
    linear_combination h
  exact sub_eq_zero.1 (ps_int_mul_cancel (z := 30720) (by decide) (by simpa using hdiff))
lemma coeffU_S_u_9 :
    coeffU 9 S_u = (1 / 7962624 : ℚ) • E2 ^ 4 - (1 / 3317760 : ℚ) • (E2 ^ 2 * E4) +
      (1 / 4354560 : ℚ) • (E2 * E6) - (1 / 23224320 : ℚ) • E4 ^ 2 := by
  have hrec := congrArg ((1393459200 : ℚ) • ·) (coeffU_S_u_odd_step 9 (by omega) (by omega))
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  have h8 : coeffU 8 S_u = 0 := coeffU_S_u_even 4 (by omega)
  simp only [sum_Icc_1_9, Nat.reduceSub,
    eSer, coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, coeffU_S_u_3, coeffU_S_u_5, coeffU_S_u_7, E8_eq,
    mul_zero, add_zero, zero_add, mul_one] at hrec
  simp only [mul_add, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at hrec
  norm_num at hrec
  have heq : (1393459200 : PowerSeries ℚ) * (coeffU 9 S_u -
      ((1 / 7962624 : ℚ) • E2 ^ 4 - (1 / 3317760 : ℚ) • (E2 ^ 2 * E4) +
        (1 / 4354560 : ℚ) • (E2 * E6) - (1 / 23224320 : ℚ) • E4 ^ 2)) = 0 := by
    rw [← map_ofNat PowerSeries.C 1393459200, C_mul_eq_smul, smul_sub, hrec]
    simp only [smul_add, smul_sub, smul_smul]; norm_num
    simp only [← C_mul_eq_smul, map_ofNat]; ring
  exact sub_eq_zero.1 (ps_int_mul_cancel (z := 1393459200) (by decide) (by simpa using heq))
theorem E10_eq : E10 = E4 * E6 := by
  have hrec11 := coeffU_S_u_odd_step 11 (by omega) (by omega)
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  have h8 : coeffU 8 S_u = 0 := coeffU_S_u_even 4 (by omega)
  have h10 : coeffU 10 S_u = 0 := coeffU_S_u_even 5 (by omega)
  have hode8 := congrArg ((1839366144000 : ℚ) • ·) (coeffU_weierstrass_ode 8)
  simp only [sum_Icc_1_11, Nat.reduceSub,
    eSer, coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, h10, coeffU_S_u_3, coeffU_S_u_5,
    coeffU_S_u_7, coeffU_S_u_9, E8_eq, mul_zero, add_zero, zero_add, mul_one] at hrec11
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.reduceAdd,
    coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, h10, coeffU_S_u_3, coeffU_S_u_5,
    coeffU_S_u_7, coeffU_S_u_9, hrec11, zero_mul, mul_zero, add_zero, zero_add, smul_zero, sub_zero] at hode8
  simp only [mul_add, add_mul, mul_sub, sub_mul, sq, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at hode8
  norm_num at hode8
  simp only [← C_mul_eq_smul, map_ofNat] at hode8
  have hdiff : (15206400 : PowerSeries ℚ) * (E10 - E4 * E6) = 0 := by linear_combination hode8
  exact sub_eq_zero.1 (ps_int_mul_cancel (z := 15206400) (by decide) (by simpa using hdiff))
lemma coeffU_S_u_11 :
    coeffU 11 S_u = (1 / 955514880 : ℚ) • E2 ^ 5 - (1 / 238878720 : ℚ) • (E2 ^ 3 * E4) +
      (1 / 209018880 : ℚ) • (E2 ^ 2 * E6) - (1 / 557383680 : ℚ) • (E2 * E4 ^ 2) +
      (1 / 5748019200 : ℚ) • (E4 * E6) := by
  have hrec := congrArg ((1839366144000 : ℚ) • ·) (coeffU_S_u_odd_step 11 (by omega) (by omega))
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  have h8 : coeffU 8 S_u = 0 := coeffU_S_u_even 4 (by omega)
  have h10 : coeffU 10 S_u = 0 := coeffU_S_u_even 5 (by omega)
  simp only [sum_Icc_1_11, Nat.reduceSub,
    eSer, coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, h10, coeffU_S_u_3, coeffU_S_u_5,
    coeffU_S_u_7, coeffU_S_u_9, E8_eq, E10_eq, mul_zero, add_zero, zero_add, mul_one] at hrec
  simp only [mul_add, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at hrec
  norm_num at hrec
  have heq : (1839366144000 : PowerSeries ℚ) * (coeffU 11 S_u -
      ((1 / 955514880 : ℚ) • E2 ^ 5 - (1 / 238878720 : ℚ) • (E2 ^ 3 * E4) +
        (1 / 209018880 : ℚ) • (E2 ^ 2 * E6) - (1 / 557383680 : ℚ) • (E2 * E4 ^ 2) +
        (1 / 5748019200 : ℚ) • (E4 * E6))) = 0 := by
    rw [← map_ofNat PowerSeries.C 1839366144000, C_mul_eq_smul, smul_sub, hrec]
    simp only [smul_add, smul_sub, smul_smul]; norm_num
    simp only [← C_mul_eq_smul, map_ofNat]; ring
  exact sub_eq_zero.1 (ps_int_mul_cancel (z := 1839366144000) (by decide) (by simpa using heq))
theorem E12_eq : (691 : ℚ) • E12 = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 := by
  have hrec13 := coeffU_S_u_odd_step 13 (by omega) (by omega)
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  have h8 : coeffU 8 S_u = 0 := coeffU_S_u_even 4 (by omega)
  have h10 : coeffU 10 S_u = 0 := coeffU_S_u_even 5 (by omega)
  have h12 : coeffU 12 S_u = 0 := coeffU_S_u_even 6 (by omega)
  have hode10 := congrArg ((24103053950976000 : ℚ) • ·) (coeffU_weierstrass_ode 10)
  simp only [sum_Icc_1_13, Nat.reduceSub,
    eSer, coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, h10, h12, coeffU_S_u_3, coeffU_S_u_5,
    coeffU_S_u_7, coeffU_S_u_9, coeffU_S_u_11, E8_eq, E10_eq, mul_zero, add_zero, zero_add, mul_one] at hrec13
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.reduceAdd,
    coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, h10, h12, coeffU_S_u_3, coeffU_S_u_5,
    coeffU_S_u_7, coeffU_S_u_9, coeffU_S_u_11, hrec13, zero_mul, mul_zero, add_zero, zero_add, smul_zero, sub_zero] at hode10
  simp only [mul_add, add_mul, mul_sub, sub_mul, sq, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at hode10
  norm_num at hode10
  simp only [← C_mul_eq_smul, map_ofNat] at hode10 ⊢
  have hdiff : (15814656 : PowerSeries ℚ) * (691 * E12 - (441 * E4 ^ 3 + 250 * E6 ^ 2)) = 0 := by linear_combination -hode10
  exact sub_eq_zero.1 (ps_int_mul_cancel (z := 15814656) (by decide) (by simpa using hdiff))
lemma coeffU_S_u_13 :
    coeffU 13 S_u = (1 / 137594142720 : ℚ) • E2 ^ 6 - (1 / 22932357120 : ℚ) • (E2 ^ 4 * E4) +
      (1 / 15049359360 : ℚ) • (E2 ^ 3 * E6) - (1 / 26754416640 : ℚ) • (E2 ^ 2 * E4 ^ 2) +
      (1 / 137952460800 : ℚ) • (E2 * E4 * E6) + (23 / 28694111846400 : ℚ) • E4 ^ 3 -
      (1 / 1345036492800 : ℚ) • E6 ^ 2 := by
  have hrec := congrArg ((24103053950976000 : ℚ) • ·) (coeffU_S_u_odd_step 13 (by omega) (by omega))
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  have h8 : coeffU 8 S_u = 0 := coeffU_S_u_even 4 (by omega)
  have h10 : coeffU 10 S_u = 0 := coeffU_S_u_even 5 (by omega)
  have h12 : coeffU 12 S_u = 0 := coeffU_S_u_even 6 (by omega)
  have hE12 : E12 = (441 / 691 : ℚ) • E4 ^ 3 + (250 / 691 : ℚ) • E6 ^ 2 := by
    have := congrArg ((691 : ℚ)⁻¹ • ·) E12_eq
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_add, smul_smul, smul_smul] at this
    simpa [div_eq_inv_mul] using this
  simp only [sum_Icc_1_13, Nat.reduceSub,
    eSer, coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, h10, h12, coeffU_S_u_3, coeffU_S_u_5,
    coeffU_S_u_7, coeffU_S_u_9, coeffU_S_u_11, E8_eq, E10_eq, hE12, mul_zero, add_zero, zero_add, mul_one] at hrec
  simp only [mul_add, mul_sub, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at hrec
  norm_num at hrec
  have heq : (24103053950976000 : PowerSeries ℚ) * (coeffU 13 S_u -
      ((1 / 137594142720 : ℚ) • E2 ^ 6 - (1 / 22932357120 : ℚ) • (E2 ^ 4 * E4) +
        (1 / 15049359360 : ℚ) • (E2 ^ 3 * E6) - (1 / 26754416640 : ℚ) • (E2 ^ 2 * E4 ^ 2) +
        (1 / 137952460800 : ℚ) • (E2 * E4 * E6) + (23 / 28694111846400 : ℚ) • E4 ^ 3 -
        (1 / 1345036492800 : ℚ) • E6 ^ 2)) = 0 := by
    rw [← map_ofNat PowerSeries.C 24103053950976000, C_mul_eq_smul, smul_sub, hrec]
    simp only [smul_add, smul_sub, smul_smul]; norm_num
    simp only [← C_mul_eq_smul, map_ofNat]; ring
  exact sub_eq_zero.1 (ps_int_mul_cancel (z := 24103053950976000) (by decide) (by simpa using heq))
theorem E14_eq : E14 = E4 ^ 2 * E6 := by
  have hrec15 := coeffU_S_u_odd_step 15 (by omega) (by omega)
  have h2 : coeffU 2 S_u = 0 := coeffU_S_u_even 1 (by omega)
  have h4 : coeffU 4 S_u = 0 := coeffU_S_u_even 2 (by omega)
  have h6 : coeffU 6 S_u = 0 := coeffU_S_u_even 3 (by omega)
  have h8 : coeffU 8 S_u = 0 := coeffU_S_u_even 4 (by omega)
  have h10 : coeffU 10 S_u = 0 := coeffU_S_u_even 5 (by omega)
  have h12 : coeffU 12 S_u = 0 := coeffU_S_u_even 6 (by omega)
  have h14 : coeffU 14 S_u = 0 := coeffU_S_u_even 7 (by omega)
  have hE12 : E12 = (441 / 691 : ℚ) • E4 ^ 3 + (250 / 691 : ℚ) • E6 ^ 2 := by
    have := congrArg ((691 : ℚ)⁻¹ • ·) E12_eq
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_add, smul_smul, smul_smul] at this
    simpa [div_eq_inv_mul] using this
  have hode12 := congrArg ((4049313063763968000 : ℚ) • ·) (coeffU_weierstrass_ode 12)
  simp only [sum_Icc_1_15, Nat.reduceSub,
    eSer, coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, h10, h12, h14, coeffU_S_u_3, coeffU_S_u_5,
    coeffU_S_u_7, coeffU_S_u_9, coeffU_S_u_11, coeffU_S_u_13, E8_eq, E10_eq, hE12,
    mul_zero, add_zero, zero_add, mul_one] at hrec15
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.reduceSub, Nat.reduceAdd,
    coeffU_S_u_zero, coeffU_S_u_one, h2, h4, h6, h8, h10, h12, h14, coeffU_S_u_3, coeffU_S_u_5,
    coeffU_S_u_7, coeffU_S_u_9, coeffU_S_u_11, coeffU_S_u_13, hrec15,
    zero_mul, mul_zero, add_zero, zero_add, smul_zero, sub_zero] at hode12
  simp only [mul_add, add_mul, mul_sub, sub_mul, sq, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at hode12
  norm_num at hode12
  simp only [← C_mul_eq_smul, map_ofNat] at hode12
  have hdiff : (84536524800 : PowerSeries ℚ) * (E14 - E4 ^ 2 * E6) = 0 := by linear_combination hode12
  exact sub_eq_zero.1 (ps_int_mul_cancel (z := 84536524800) (by decide) (by simpa using hdiff))
theorem DeltaPS_eq : (1728 : ℚ) • DeltaPS = E4 ^ 3 - E6 ^ 2 := by
  let H := E4 ^ 3 - E6 ^ 2 - (1728 : ℚ) • DeltaPS
  have hode : deltaPS H = E2 * H := by
    dsimp only [H]
    rw [deltaPS_sub, deltaPS_sub, deltaPS_pow, deltaPS_pow, deltaPS_smul, deltaPS_DeltaPS]
    have h3 : PowerSeries.C ((3 : ℕ) : ℚ) * (E4 ^ (3 - 1) * deltaPS E4) = E4 ^ 2 * ((3 : ℚ) • deltaPS E4) := by
      rw [C_mul_eq_smul]; push_cast; rw [mul_smul_comm]
    have h2 : PowerSeries.C ((2 : ℕ) : ℚ) * (E6 ^ (2 - 1) * deltaPS E6) = E6 * ((2 : ℚ) • deltaPS E6) := by
      rw [C_mul_eq_smul, show (2 - 1 : ℕ) = 1 by rfl, pow_one]; push_cast; rw [mul_smul_comm]
    rw [h3, h2, ramanujan_E4, ramanujan_E6]
    simp only [Algebra.smul_def]; ring
  have h0 : PowerSeries.coeff 0 H = 0 := by
    have he4_0 : PowerSeries.coeff 0 E4 = 1 := by rw [E4, map_add, PowerSeries.coeff_one, if_pos rfl, map_smul, sigmaPS_coeff, if_pos rfl, smul_zero, add_zero]
    have he6_0 : PowerSeries.coeff 0 E6 = 1 := by rw [E6, map_sub, PowerSeries.coeff_one, if_pos rfl, map_smul, sigmaPS_coeff, if_pos rfl, smul_zero, sub_zero]
    have h3 : PowerSeries.coeff 0 (E4 ^ 3) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, he4_0, one_pow]
    have h2 : PowerSeries.coeff 0 (E6 ^ 2) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, he6_0, one_pow]
    have hd0 : PowerSeries.coeff 0 DeltaPS = 0 := by rw [DeltaPS, PowerSeries.coeff_zero_X_mul]
    dsimp only [H]; rw [map_sub, map_sub, map_smul, h3, h2, hd0, smul_zero, sub_self, sub_zero]
  have h1 : PowerSeries.coeff 1 H = 0 := by
    have he4_0 : PowerSeries.coeff 0 E4 = 1 := by rw [E4, map_add, PowerSeries.coeff_one, if_pos rfl, map_smul, sigmaPS_coeff, if_pos rfl, smul_zero, add_zero]
    have he4_1 : PowerSeries.coeff 1 E4 = 240 := by
      simp [E4, sigmaNat, show Nat.divisors 1 = {1} by decide]
    have he6_0 : PowerSeries.coeff 0 E6 = 1 := by rw [E6, map_sub, PowerSeries.coeff_one, if_pos rfl, map_smul, sigmaPS_coeff, if_pos rfl, smul_zero, sub_zero]
    have he6_1 : PowerSeries.coeff 1 E6 = -504 := by
      simp [E6, sigmaNat, show Nat.divisors 1 = {1} by decide]
    have hd1 : PowerSeries.coeff 1 DeltaPS = 1 := by
      rw [DeltaPS, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← qpochPS_one, qpochPS_constantCoeff, one_pow]
    have hpow3 : PowerSeries.coeff 1 (E4 ^ 3) = 3 * 240 := by
      rw [show E4 ^ 3 = E4 * (E4 * E4) by ring, ps_coeff_mul, Finset.sum_range_succ, Finset.sum_range_one,
        ps_coeff_mul, Finset.sum_range_succ, Finset.sum_range_one, ps_coeff_mul, Finset.sum_range_one,
        he4_0, he4_1]; norm_num
    have hpow2 : PowerSeries.coeff 1 (E6 ^ 2) = 2 * (-504) := by
      rw [sq, ps_coeff_mul, Finset.sum_range_succ, Finset.sum_range_one, he6_0, he6_1]; norm_num
    simp [H, hpow3, hpow2, hd1]; norm_num
  have hall : ∀ n, PowerSeries.coeff n H = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | k
      · exact h0
      · exact h1
      · have hn := congrArg (PowerSeries.coeff (k + 2)) hode
        rw [deltaPS_coeff, ps_coeff_mul, Finset.sum_range_succ'] at hn
        have he20 : PowerSeries.coeff 0 E2 = 1 := by rw [E2, map_sub, PowerSeries.coeff_one, if_pos rfl, map_smul, sigmaPS_coeff, if_pos rfl, smul_zero, sub_zero]
        have hrest : ∑ i ∈ Finset.range (k + 2), PowerSeries.coeff (i + 1) E2 * PowerSeries.coeff (k + 2 - (i + 1)) H = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [ih _ (by have := Finset.mem_range.1 hi; omega), mul_zero]
        rw [he20, Nat.sub_zero, one_mul, hrest, zero_add] at hn
        have hne : ((k + 2 : ℕ) : ℚ) - 1 ≠ 0 := by push_cast; linarith
        have : (((k + 2 : ℕ) : ℚ) - 1) * PowerSeries.coeff (k + 2) H = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hne
  have hH0 : H = 0 := by ext n; exact hall n
  exact (sub_eq_zero.1 hH0).symm

end LeafODE


theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1.H1]
  have hS : ∀ r : ℕ, (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else ∑ d ∈ n.divisors, (d : ℚ) ^ r) = LeafODE.sigmaPS r := fun r => by
    ext n; simp [LeafODE.sigmaPS, LeafODE.sigmaNat]
  simp_rw [hS]
  have hE12 : (691 : ℚ) • (1 : PowerSeries ℚ) + (65520 : ℚ) • LeafODE.sigmaPS 11 =
      (441 : ℚ) • LeafODE.E4 ^ 3 + (250 : ℚ) • LeafODE.E6 ^ 2 := by
    have h := LeafODE.E12_eq
    unfold LeafODE.E12 at h
    rw [smul_add, smul_smul, show (691 : ℚ) * (65520 / 691 : ℚ) = 65520 by norm_num] at h
    exact h
  have hDel : LeafODE.partGF ^ 24 * (LeafODE.E4 ^ 3 - LeafODE.E6 ^ 2) = (1728 : ℚ) • PowerSeries.X := by
    rw [← LeafODE.DeltaPS_eq, LeafODE.DeltaPS, mul_smul_comm]
    congr 1
    calc LeafODE.partGF ^ 24 * (PowerSeries.X * LeafODE.eulerProd ^ 24)
        = PowerSeries.X * (LeafODE.eulerProd * LeafODE.partGF) ^ 24 := by ring
      _ = PowerSeries.X := by rw [LeafODE.eulerProd_mul_partGF, one_pow, mul_one]
  exact ⟨LeafODE.deltaPS_partGF, LeafODE.ramanujan_E2, LeafODE.ramanujan_E4, LeafODE.ramanujan_E6,
    LeafODE.E8_eq, LeafODE.E10_eq, hE12, LeafODE.E14_eq, hDel⟩
