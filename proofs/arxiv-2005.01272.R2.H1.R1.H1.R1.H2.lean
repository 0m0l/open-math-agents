import OMAReductions.R_arxiv_2005_01272_R2_H1_R1_H1_R1

namespace LeafPGExp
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

variable {K : Type*} [CommRing K]
noncomputable def crankGF (z : Kˣ) : PowerSeries K :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, ((z ^ crank p : Kˣ) : K)
noncomputable def MωGF (z : Kˣ) : PowerSeries K :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, (numOnes p : K) * ((z ^ crank p : Kˣ) : K)
noncomputable def crankSliceGF (z : Kˣ) (k : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => numOnes p = k),
      ((z ^ crank p : Kˣ) : K)
lemma crankSliceGF_pos (z : Kˣ) {k : ℕ} (hk : 1 ≤ k) :
    qpochPS (z : K) * crankSliceGF z k =
      (1 - PowerSeries.X) * qpochPSFin (z : K) k * qpochPSFinInv 1 k *
        (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k := by
  have hslice : crankSliceGF z k =
      noOneBoundedGF (K := K) k * gePartGF (z : K) k *
        (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k := by
    classical ext n
    rw [crankSliceGF, PowerSeries.coeff_mk, mul_pow, ← map_pow, ← mul_assoc, mul_comm _ (PowerSeries.X ^ k),
      PowerSeries.coeff_X_pow_mul']
    by_cases hkn : k ≤ n
    · rw [if_pos hkn, mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul, ps_coeff_mul]
      simp only [noOneBoundedGF, gePartGF, PowerSeries.coeff_mk]
      let R := Finset.sigma (Finset.range (n - k + 1)) fun a =>
        ((Finset.univ : Finset (Nat.Partition a)).filter (fun p => ∀ x ∈ p.parts, 2 ≤ x ∧ x ≤ k)) ×ˢ
        ((Finset.univ : Finset (Nat.Partition (n - k - a))).filter (fun p => ∀ x ∈ p.parts, k < x))
      have hR : ((z⁻¹ : Kˣ) : K) ^ k *
          ∑ a ∈ Finset.range (n - k + 1),
            (∑ _p₁ ∈ (Finset.univ : Finset (Nat.Partition a)).filter (fun p => ∀ x ∈ p.parts, 2 ≤ x ∧ x ≤ k), (1 : K)) *
            (∑ p₂ ∈ (Finset.univ : Finset (Nat.Partition (n - k - a))).filter (fun p => ∀ x ∈ p.parts, k < x), (z : K) ^ p₂.parts.card) =
          ∑ t ∈ R, ((z⁻¹ : Kˣ) : K) ^ k * (z : K) ^ t.2.2.parts.card := by
        rw [Finset.mul_sum]; simp only [R, Finset.sum_sigma, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by rw [one_mul, Finset.mul_sum]
      rw [hR]
      refine Finset.sum_bij (fun p hp => by
        have h1 : numOnes p = k := (Finset.mem_filter.1 hp).2
        let P1 := p.parts.filter (fun x => 2 ≤ x ∧ x ≤ k)
        let P2 := p.parts.filter (fun x => k < x)
        have hdec : p.parts = Multiset.replicate k 1 + P1 + P2 := by
          ext x; simp only [P1, P2, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
          by_cases hx0 : x = 0
          · subst hx0; rw [Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (p.parts_pos h) rfl]; simp
          · by_cases hx1 : x = 1
            · subst hx1; simp only [numOnes] at h1; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]; omega
            · by_cases hxk : x ≤ k
              · rw [if_neg (Ne.symm hx1), if_pos (by omega), if_neg (by omega)]; omega
              · rw [if_neg (Ne.symm hx1), if_neg (by omega), if_pos (by omega)]; omega
        have hsum : k + P1.sum + P2.sum = n := by
          have := congrArg Multiset.sum hdec; rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add,
            Multiset.sum_replicate, smul_eq_mul, mul_one] at this; omega
        exact ⟨P1.sum, ⟨P1, fun hx => p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩,
          ⟨P2, fun hx => p.parts_pos (Multiset.mem_of_mem_filter hx), by omega⟩⟩) ?_ ?_ ?_ ?_
      · intro p hp
        have h1 : numOnes p = k := (Finset.mem_filter.1 hp).2
        simp only [R, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun x hx => (Multiset.mem_filter.1 hx).2, fun x hx => (Multiset.mem_filter.1 hx).2⟩
        have hsum : (p.parts.filter (fun x => 2 ≤ x ∧ x ≤ k)).sum + k ≤ p.parts.sum := by
          have hsub : p.parts.filter (fun x => 2 ≤ x ∧ x ≤ k) + Multiset.replicate k 1 ≤ p.parts := by
            rw [Multiset.le_iff_count]; intro x
            simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
            by_cases hx1 : x = 1
            · subst hx1; simp only [numOnes] at h1; rw [if_neg (by omega), if_pos rfl]; omega
            · rw [if_neg (Ne.symm hx1), add_zero]; split_ifs <;> omega
          rcases Multiset.le_iff_exists_add.1 hsub with ⟨u, hu⟩
          have := congrArg Multiset.sum hu
          simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; omega
        rw [p.parts_sum] at hsum; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : numOnes p₁ = k := (Finset.mem_filter.1 hp₁).2
        have h2 : numOnes p₂ = k := (Finset.mem_filter.1 hp₂).2
        have hP1 : p₁.parts.filter (fun x => 2 ≤ x ∧ x ≤ k) = p₂.parts.filter (fun x => 2 ≤ x ∧ x ≤ k) :=
          congrArg (fun t => t.2.1.parts) heq
        have hP2 : p₁.parts.filter (fun x => k < x) = p₂.parts.filter (fun x => k < x) :=
          congrArg (fun t => t.2.2.parts) heq
        apply Nat.Partition.ext; ext x
        by_cases hx0 : x = 0
        · subst hx0; rw [Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (p₁.parts_pos h) rfl,
            Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (p₂.parts_pos h) rfl]
        · by_cases hx1 : x = 1
          · subst hx1; exact h1.trans h2.symm
          · by_cases hxk : x ≤ k
            · have := congrArg (fun M => M.count x) hP1
              simpa [Multiset.count_filter, show 2 ≤ x ∧ x ≤ k by omega] using this
            · have := congrArg (fun M => M.count x) hP2
              simpa [Multiset.count_filter, show k < x by omega] using this
      · intro t ht
        simp only [R, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rcases t with ⟨a, p₁, p₂⟩; dsimp only at ht; rcases ht with ⟨ha, hp₁, hp₂⟩
        let P := Multiset.replicate k 1 + p₁.parts + p₂.parts
        have hPpos : ∀ x ∈ P, 0 < x := fun x hx => by
          rcases Multiset.mem_add.1 hx with h12 | h3
          · rcases Multiset.mem_add.1 h12 with h1 | h2
            · rw [(Multiset.mem_replicate.1 h1).2]; omega
            · exact p₁.parts_pos h2
          · exact p₂.parts_pos h3
        have hPsum : P.sum = n := by
          simp only [P, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, p₁.parts_sum, p₂.parts_sum]; omega
        let q : Nat.Partition n := ⟨P, fun hx => hPpos _ hx, hPsum⟩
        have hq1 : numOnes q = k := by
          simp only [numOnes, q, P, Multiset.count_add, Multiset.count_replicate_self]
          have c1 : p₁.parts.count 1 = 0 := Multiset.count_eq_zero.2 fun h => by have := (hp₁ 1 h).1; omega
          have c2 : p₂.parts.count 1 = 0 := Multiset.count_eq_zero.2 fun h => by have := hp₂ 1 h; omega
          omega
        have hP1 : P.filter (fun x => 2 ≤ x ∧ x ≤ k) = p₁.parts := by
          ext x; simp only [P, Multiset.count_filter, Multiset.count_add, Multiset.count_replicate]
          by_cases hx : 2 ≤ x ∧ x ≤ k
          · have hc2 : p₂.parts.count x = 0 := Multiset.count_eq_zero.2 fun h => by have := hp₂ x h; omega
            rw [if_pos hx, if_neg (by omega), zero_add, hc2, add_zero]
          · rw [if_neg hx]; symm; exact Multiset.count_eq_zero.2 fun h => hx (hp₁ x h)
        have hP2 : P.filter (fun x => k < x) = p₂.parts := by
          ext x; simp only [P, Multiset.count_filter, Multiset.count_add, Multiset.count_replicate]
          by_cases hx : k < x
          · have hc1 : p₁.parts.count x = 0 := Multiset.count_eq_zero.2 fun h => by have := (hp₁ x h).2; omega
            rw [if_pos hx, if_neg (by omega), zero_add, hc1, zero_add]
          · rw [if_neg hx]; symm; exact Multiset.count_eq_zero.2 fun h => hx (hp₂ x h)
        refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq1⟩, ?_⟩
        exact sigma_part_ext hP1 hP2
      · intro p hp
        have h1 : numOnes p = k := (Finset.mem_filter.1 hp).2
        have hcr : crank p = ((p.parts.filter (k < ·)).card : ℤ) - (k : ℤ) := by
          unfold crank; rw [h1, if_neg (by omega)]
        rw [hcr, zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
          ← inv_pow, Units.val_pow_eq_pow_val, mul_comm]
    · rw [if_neg hkn]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h1 : numOnes p = k := (Finset.mem_filter.1 hp).2
      have hle : k ≤ p.parts.sum := by
        have hsub : Multiset.replicate k 1 ≤ p.parts := by
          rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
          split_ifs with hx
          · subst hx; exact le_of_eq h1.symm
          · exact Nat.zero_le _
        rcases Multiset.le_iff_exists_add.1 hsub with ⟨u, hu⟩
        have := congrArg Multiset.sum hu
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; omega
      rw [p.parts_sum] at hle; exact absurd hle hkn
  rw [hslice, noOneBoundedGF_eq k hk]
  calc qpochPS (z : K) * ((1 - PowerSeries.X) * qpochPSFinInv 1 k * gePartGF (z : K) k *
          (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k)
      = (1 - PowerSeries.X) * (qpochPS (z : K) * gePartGF (z : K) k) * qpochPSFinInv 1 k *
          (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k := by ring
    _ = _ := by rw [qpochPS_mul_gePartGF]
lemma crankSliceGF_zero (z : Kˣ) :
    qpochPS (z : K) * (crankSliceGF z 0 + (PowerSeries.C (z : K) - 1) * PowerSeries.X) = 1 - PowerSeries.X := by
  have hcs : crankSliceGF z 0 + (PowerSeries.C (z : K) - 1) * PowerSeries.X =
      (1 - PowerSeries.X) * cauchySumShift (0 : K) (z : K) 0 := by
    classical ext n
    have hRHS : PowerSeries.coeff n ((1 - PowerSeries.X) * cauchySumShift (0 : K) (z : K) 0) =
        PowerSeries.coeff n ((1 - PowerSeries.X) *
          ∑ m ∈ Finset.range (n + 1), qpochPSFinInv 1 m * (PowerSeries.C (z : K) * PowerSeries.X) ^ m) := by
      rw [ps_coeff_mul, ps_coeff_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1; rw [cauchySumShift_coeff_eq 0 (z : K) 0 (n - j) (n + 1) (by omega)]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      have hq0 : qpochPSFin (0 : K) m = 1 := by simp [qpochPSFin]
      rw [hq0, one_mul, pow_one]
    rw [hRHS, Finset.mul_sum, map_sum]
    by_cases hn0 : n = 0
    · subst hn0
      rw [show (0 : ℕ) + 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        map_add, crankSliceGF, PowerSeries.coeff_mk, mul_comm _ PowerSeries.X]
      have hX0 : PowerSeries.coeff 0 (PowerSeries.X * (PowerSeries.C (z : K) - 1)) = 0 := by
        rw [← pow_one (PowerSeries.X : PowerSeries K), PowerSeries.coeff_X_pow_mul', if_neg (by norm_num)]
      rw [hX0, add_zero]
      have hinv0 : qpochPSFinInv (1 : K) 0 = 1 := by
        have := qpochPSFin_mul_inv (1 : K) 0; simpa [qpochPSFin] using this
      rw [hinv0, mul_one, map_sub, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_X, if_neg (by norm_num), sub_zero]
      have huniq : (Finset.univ : Finset (Nat.Partition 0)).filter (fun p => numOnes p = 0) =
          {⟨0, fun h => absurd h (Multiset.notMem_zero _), rfl⟩} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; apply Nat.Partition.ext
          by_contra hne; rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
          have := p.parts_pos hx; have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx; rw [p.parts_sum] at this; omega
        · rintro rfl; simp [numOnes]
      rw [huniq, Finset.sum_singleton]; simp [crank, numOnes]
    · by_cases hn1 : n = 1
      · subst hn1
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have hinv0 : qpochPSFinInv (1 : K) 0 = 1 := by
          have := qpochPSFin_mul_inv (1 : K) 0; simpa [qpochPSFin] using this
        have hinv1 : (1 - PowerSeries.X) * qpochPSFinInv (1 : K) 1 = 1 := by
          simpa [qpochPSFin] using qpochPSFin_mul_inv (1 : K) 1
        rw [hinv0, pow_zero, mul_one, mul_one, ← mul_assoc, hinv1, one_mul, pow_one]
        have h0_cr : PowerSeries.coeff 1 (crankSliceGF z 0) = 0 := by
          rw [crankSliceGF, PowerSeries.coeff_mk]
          refine Finset.sum_eq_zero fun p hp => ?_
          have h1 : numOnes p = 0 := (Finset.mem_filter.1 hp).2
          have hne : p.parts ≠ 0 := fun h0 => by have := p.parts_sum; rw [h0] at this; simp at this
          rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
          have hpos := p.parts_pos hx
          have hle := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
          rw [p.parts_sum] at hle
          have hx1 : x = 1 := by omega
          subst hx1; exact absurd hx (Multiset.count_eq_zero.1 h1)
        simp only [map_add, h0_cr, zero_add, mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul,
          map_sub, PowerSeries.coeff_C, PowerSeries.coeff_one, PowerSeries.coeff_X,
          if_neg (by norm_num : (1 : ℕ) ≠ 0)]
        ring
      ·
        have hn2 : 2 ≤ n := by omega
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [map_add, crankSliceGF, PowerSeries.coeff_mk, mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul,
          map_sub, PowerSeries.coeff_C, PowerSeries.coeff_one, if_neg (by omega), if_neg (by omega), sub_zero, add_zero]
        have hsplit : Finset.range (n' + 1 + 1) = {0, 1} ∪ Finset.Icc 2 (n' + 1) := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1; have := (Finset.mem_Icc.1 h2).1; omega)]
        have h01 : ∑ m ∈ ({0, 1} : Finset ℕ), PowerSeries.coeff (n' + 1) ((1 - PowerSeries.X) * (qpochPSFinInv 1 m * (PowerSeries.C (z : K) * PowerSeries.X) ^ m)) = 0 := by
          rw [Finset.sum_pair (by norm_num)]
          have hinv0 : qpochPSFinInv (1 : K) 0 = 1 := by have := qpochPSFin_mul_inv (1 : K) 0; simpa [qpochPSFin] using this
          have hinv1 : (1 - PowerSeries.X) * qpochPSFinInv (1 : K) 1 = 1 := by simpa [qpochPSFin] using qpochPSFin_mul_inv (1 : K) 1
          rw [hinv0, pow_zero, mul_one, mul_one, ← mul_assoc, hinv1, one_mul, pow_one]
          simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_C, show n' ≠ 0 by omega]
        rw [h01, zero_add]
        have hfib : ∑ p ∈ (Finset.univ : Finset (Nat.Partition (n' + 1))).filter (fun p => numOnes p = 0), ((z ^ crank p : Kˣ) : K) =
            ∑ m ∈ Finset.Icc 2 (n' + 1),
              ∑ p ∈ ((Finset.univ : Finset (Nat.Partition (n' + 1))).filter (fun p => numOnes p = 0)).filter (fun p => p.parts.sup = m),
                ((z ^ crank p : Kˣ) : K) := by
          symm; refine Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_Icc.2 ?_) _
          have h1 : numOnes p = 0 := (Finset.mem_filter.1 hp).2
          have hne : p.parts ≠ 0 := fun h0 => by have := p.parts_sum; rw [h0] at this; simp at this
          rcases Multiset.exists_mem_of_ne_zero hne with ⟨x, hx⟩
          have hx1 : x ≠ 1 := fun h => by subst h; exact absurd hx (Multiset.count_eq_zero.1 h1)
          have hx2 : 2 ≤ x := by have := p.parts_pos hx; omega
          have hle : p.parts.sup ≤ n' + 1 := Multiset.sup_le.2 fun y hy => by
            have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y hy; rw [p.parts_sum] at this; exact this
          exact ⟨le_trans hx2 (Multiset.le_sup hx), hle⟩
        rw [hfib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' := Finset.mem_Icc.1 hm
        rw [← mul_assoc, ← noOneBoundedGF_eq m (by omega), mul_pow, ← map_pow, ← mul_assoc,
          mul_comm _ (PowerSeries.X ^ m), PowerSeries.coeff_X_pow_mul', if_pos hm'.2,
          mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul, noOneBoundedGF, PowerSeries.coeff_mk, Finset.mul_sum]
        refine Finset.sum_bij (fun p hp => by
          have hmem : m ∈ p.parts := by
            have hsup : p.parts.sup = m := (Finset.mem_filter.1 hp).2
            have hne : p.parts ≠ 0 := fun h0 => by rw [h0] at hsup; simp at hsup; omega
            have hmem' : p.parts.sup ∈ p.parts := by
              by_contra hnot
              have hle : p.parts.sup ≤ p.parts.sup - 1 := Multiset.sup_le.2 fun y hy => by
                have := Multiset.le_sup hy
                have : y ≠ p.parts.sup := fun heq => hnot (heq ▸ hy)
                omega
              omega
            rwa [hsup] at hmem'
          exact ⟨p.parts.erase m, fun hx => p.parts_pos (Multiset.mem_of_mem_erase hx), by
            have := Multiset.sum_cons m (p.parts.erase m); rw [Multiset.cons_erase hmem, p.parts_sum] at this; omega⟩) ?_ ?_ ?_ ?_
        · intro p hp
          have hp1 := Finset.mem_filter.1 hp
          have h1 : numOnes p = 0 := (Finset.mem_filter.1 hp1.1).2
          have hsup : p.parts.sup = m := hp1.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro x hx; have hx' := Multiset.mem_of_mem_erase hx
          have hx1 : x ≠ 1 := fun h => by subst h; exact absurd hx' (Multiset.count_eq_zero.1 h1)
          exact ⟨by have := p.parts_pos hx'; omega, hsup ▸ Multiset.le_sup hx'⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hm1 : m ∈ p₁.parts := by
            have hsup : p₁.parts.sup = m := (Finset.mem_filter.1 hp₁).2
            by_contra hnot
            have : p₁.parts.sup ≤ m - 1 := Multiset.sup_le.2 fun y hy => by
              have := Multiset.le_sup hy; have : y ≠ m := fun he => hnot (he ▸ hy); omega
            omega
          have hm2 : m ∈ p₂.parts := by
            have hsup : p₂.parts.sup = m := (Finset.mem_filter.1 hp₂).2
            by_contra hnot
            have : p₂.parts.sup ≤ m - 1 := Multiset.sup_le.2 fun y hy => by
              have := Multiset.le_sup hy; have : y ≠ m := fun he => hnot (he ▸ hy); omega
            omega
          have her := congrArg Nat.Partition.parts heq; dsimp only at her
          apply Nat.Partition.ext
          rw [← Multiset.cons_erase hm1, ← Multiset.cons_erase hm2, her]
        · intro q hq
          have hq' := (Finset.mem_filter.1 hq).2
          let P := m ::ₘ q.parts
          let p : Nat.Partition (n' + 1) := ⟨P, fun hx => by rcases Multiset.mem_cons.1 hx with rfl | hx'; omega; exact q.parts_pos hx',
            by simp only [P, Multiset.sum_cons, q.parts_sum]; omega⟩
          have hp1 : numOnes p = 0 := by
            simp only [numOnes, p, P, Multiset.count_cons, if_neg (by omega : 1 ≠ m), add_zero]
            exact Multiset.count_eq_zero.2 fun h => by have := (hq' 1 h).1; omega
          have hpsup : p.parts.sup = m := by
            apply le_antisymm
            · rw [Multiset.sup_le]; intro x hx; rcases Multiset.mem_cons.1 hx with rfl | hx'
              · exact le_refl _
              · exact (hq' x hx').2
            · exact Multiset.le_sup (Multiset.mem_cons_self m q.parts)
          refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp1⟩, hpsup⟩, ?_⟩
          exact Nat.Partition.ext (Multiset.erase_cons_head m q.parts)
        · intro p hp
          have hp1 := Finset.mem_filter.1 hp
          have h1 : numOnes p = 0 := (Finset.mem_filter.1 hp1.1).2
          have hsup : p.parts.sup = m := hp1.2
          rw [crank, if_pos h1, hsup, zpow_natCast, Units.val_pow_eq_pow_val, mul_one]
  rw [hcs]
  have hcb := cauchy_qbinomial (0 : K) (z : K)
  simp only [zero_mul, map_zero, zero_mul, sub_zero, one_mul] at hcb
  have hq0 : qpochPS (0 : K) = 1 := by
    ext n; rw [qpochPS, infProdPS_coeff_eq (qpochPS_cond (0 : K)) (N := n + 1) (Nat.lt_succ_self n)]
    have hprod : ∏ k ∈ Finset.range (n + 1), (if k = 0 then (1 : PowerSeries K) else 1 - PowerSeries.C 0 * PowerSeries.X ^ k) = 1 :=
      Finset.prod_eq_one fun k _ => by split_ifs <;> simp
    rw [hprod]
  rw [hq0] at hcb
  calc qpochPS (z : K) * ((1 - PowerSeries.X) * cauchySumShift (0 : K) (z : K) 0)
      = (1 - PowerSeries.X) * (qpochPS (z : K) * cauchySumShift (0 : K) (z : K) 0) := by ring
    _ = 1 - PowerSeries.X := by rw [hcb, mul_one]
theorem crankGF_eq (z : Kˣ) :
    qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * (crankGF z + (PowerSeries.C (z : K) - 1) * PowerSeries.X) =
      eulerProd (K := K) := by
  have h1 : qpochPS (z : K) * (crankGF z + (PowerSeries.C (z : K) - 1) * PowerSeries.X) =
      (1 - PowerSeries.X) * cauchySumShift (z : K) ((z⁻¹ : Kˣ) : K) 0 := by
    ext n
    have hsum_crank : ∀ r ≤ n, PowerSeries.coeff r (crankGF z) =
        PowerSeries.coeff r (∑ k ∈ Finset.range (n + 1), crankSliceGF z k) := fun r hr => by
      rw [crankGF, PowerSeries.coeff_mk, map_sum]
      simp only [crankSliceGF, PowerSeries.coeff_mk]
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p _ => Finset.mem_range.2 ?_) _
      have hle : numOnes p ≤ p.parts.sum := by
        have hsub : Multiset.replicate (numOnes p) 1 ≤ p.parts := by
          rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
          split_ifs with hx
          · subst hx; exact le_refl _
          · exact Nat.zero_le _
        rcases Multiset.le_iff_exists_add.1 hsub with ⟨u, hu⟩
        have := congrArg Multiset.sum hu
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; omega
      rw [p.parts_sum] at hle; omega
    have hL : PowerSeries.coeff n (qpochPS (z : K) * (crankGF z + (PowerSeries.C (z : K) - 1) * PowerSeries.X)) =
        PowerSeries.coeff n (qpochPS (z : K) * ((crankSliceGF z 0 + (PowerSeries.C (z : K) - 1) * PowerSeries.X) +
          ∑ k ∈ Finset.Icc 1 n, crankSliceGF z k)) := by
      rw [ps_coeff_mul, ps_coeff_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      rw [map_add, map_add, map_add, hsum_crank (n - j) (Nat.sub_le n j)]
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), map_add]; ring
    rw [hL, mul_add, crankSliceGF_zero z, Finset.mul_sum]
    have hpos_sum : ∑ k ∈ Finset.Icc 1 n, qpochPS (z : K) * crankSliceGF z k =
        (1 - PowerSeries.X) * ∑ k ∈ Finset.Icc 1 n,
          qpochPSFin (z : K) k * qpochPSFinInv 1 k * (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [crankSliceGF_pos z (Finset.mem_Icc.1 hk).1]; ring
    rw [hpos_sum]
    have h0term : (1 - PowerSeries.X : PowerSeries K) =
        (1 - PowerSeries.X) * (qpochPSFin (z : K) 0 * qpochPSFinInv 1 0 * (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ 0) := by
      have hinv0 : qpochPSFinInv (1 : K) 0 = 1 := by have := qpochPSFin_mul_inv (1 : K) 0; simpa [qpochPSFin] using this
      simp [qpochPSFin, hinv0]
    have hsum_all : (1 - PowerSeries.X : PowerSeries K) + (1 - PowerSeries.X) * ∑ k ∈ Finset.Icc 1 n,
          qpochPSFin (z : K) k * qpochPSFinInv 1 k * (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k =
        (1 - PowerSeries.X) * ∑ k ∈ Finset.range (n + 1),
          qpochPSFin (z : K) k * qpochPSFinInv 1 k * (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k := by
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), mul_add, ← h0term]
    rw [hsum_all, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1; symm
    have h := cauchySumShift_coeff_eq (z : K) ((z⁻¹ : Kˣ) : K) 0 (n - j) (n + 1) (by omega)
    simpa [pow_one] using h
  have hcb := cauchy_qbinomial (z : K) ((z⁻¹ : Kˣ) : K)
  rw [Units.mul_inv, map_one, one_mul, qpochPS_one] at hcb
  calc qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * (crankGF z + (PowerSeries.C (z : K) - 1) * PowerSeries.X)
      = qpochPS ((z⁻¹ : Kˣ) : K) * (qpochPS (z : K) * (crankGF z + (PowerSeries.C (z : K) - 1) * PowerSeries.X)) := by ring
    _ = (1 - PowerSeries.X) * qpochPS ((z⁻¹ : Kˣ) : K) * cauchySumShift (z : K) ((z⁻¹ : Kˣ) : K) 0 := by rw [h1]; ring
    _ = eulerProd (K := K) := hcb
noncomputable def lambertPS (a : K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc 1 n, PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ m * invOneSubPS a m)
noncomputable def lambertPSShift1 : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc 2 n, PowerSeries.coeff n (PowerSeries.X ^ m * invOneSubPS (1 : K) m)
lemma lambertPS_one_sub_shift1 :
    (1 - PowerSeries.X) * (lambertPS (1 : K) - lambertPSShift1 (K := K)) = PowerSeries.X := by
  have hdiff : lambertPS (1 : K) - lambertPSShift1 (K := K) = PowerSeries.X * invOneSubPS 1 1 := by
    ext n; rw [map_sub, lambertPS, lambertPSShift1, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hI : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp)]
      have hsub : ∑ m ∈ Finset.Icc 2 n, PowerSeries.coeff n (PowerSeries.C (1 : K) * PowerSeries.X ^ m * invOneSubPS 1 m) =
          ∑ m ∈ Finset.Icc 2 n, PowerSeries.coeff n (PowerSeries.X ^ m * invOneSubPS 1 m) := by
        refine Finset.sum_congr rfl fun m _ => by simp
      rw [hsub, add_sub_cancel_right, map_one, one_mul, pow_one]
  rw [hdiff]
  have h1 := one_sub_mul_invOneSubPS (1 : K) Nat.zero_lt_one
  simp only [map_one, one_mul, pow_one] at h1
  calc (1 - PowerSeries.X : PowerSeries K) * (PowerSeries.X * invOneSubPS (1 : K) 1)
      = PowerSeries.X * ((1 - PowerSeries.X : PowerSeries K) * invOneSubPS (1 : K) 1) := by ring
    _ = PowerSeries.X := by rw [h1, mul_one]
theorem MωGF_eq (z : Kˣ) :
    qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * MωGF z =
      eulerProd (K := K) * (lambertPS ((z⁻¹ : Kˣ) : K) - lambertPSShift1 (K := K)) := by
  let fstH : TrivSqZeroExt K K →+* K := TrivSqZeroExt.fstHom K K K
  let psSnd : PowerSeries (TrivSqZeroExt K K) → PowerSeries K :=
    fun f => PowerSeries.mk fun n => TrivSqZeroExt.snd (PowerSeries.coeff n f)
  have hfst_add : ∀ x y : TrivSqZeroExt K K, (x + y).fst = x.fst + y.fst := fun _ _ => rfl
  have hsnd_add : ∀ x y : TrivSqZeroExt K K, (x + y).snd = x.snd + y.snd := fun _ _ => rfl
  have hsnd_sub : ∀ x y : TrivSqZeroExt K K, (x - y).snd = x.snd - y.snd := fun _ _ => rfl
  have hfst_mul : ∀ x y : TrivSqZeroExt K K, (x * y).fst = x.fst * y.fst := fun _ _ => rfl
  have hsnd_mul : ∀ x y : TrivSqZeroExt K K, (x * y).snd = x.fst * y.snd + x.snd * y.fst := fun x y => by
    rw [TrivSqZeroExt.snd_mul]; simp only [smul_eq_mul, op_smul_eq_mul]
  have hsnd_sum : ∀ (s : Finset ℕ) (f : ℕ → TrivSqZeroExt K K), (∑ k ∈ s, f k).snd = ∑ k ∈ s, (f k).snd := fun s f => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hsnd_add, ih]
  have hSnd_add : ∀ f g : PowerSeries (TrivSqZeroExt K K), psSnd (f + g) = psSnd f + psSnd g := fun f g => by
    ext n; dsimp only [psSnd]; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_add, hsnd_add]
  have hSnd_sub : ∀ f g : PowerSeries (TrivSqZeroExt K K), psSnd (f - g) = psSnd f - psSnd g := fun f g => by
    ext n; dsimp only [psSnd]; rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sub, hsnd_sub]
  have hSnd_mul : ∀ f g : PowerSeries (TrivSqZeroExt K K),
      psSnd (f * g) = PowerSeries.map fstH f * psSnd g + psSnd f * PowerSeries.map fstH g := fun f g => by
    ext n; dsimp only [psSnd]
    rw [map_add, PowerSeries.coeff_mk, ps_coeff_mul, ps_coeff_mul, ps_coeff_mul, hsnd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, hsnd_mul]
    rfl
  have hFst_C : ∀ d : TrivSqZeroExt K K, PowerSeries.map fstH (PowerSeries.C d) = PowerSeries.C d.fst := fun d => by
    ext n; simp only [PowerSeries.coeff_map, PowerSeries.coeff_C]; split_ifs <;> rfl
  have hSnd_C : ∀ d : TrivSqZeroExt K K, psSnd (PowerSeries.C d) = PowerSeries.C d.snd := fun d => by
    ext n; dsimp only [psSnd]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C]; split_ifs <;> rfl
  have hFst_X : PowerSeries.map fstH PowerSeries.X = PowerSeries.X := PowerSeries.map_X fstH
  have hSnd_X : psSnd PowerSeries.X = 0 := by
    ext n; dsimp only [psSnd]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]; split_ifs <;> rfl
  have hSnd_1 : psSnd (1 : PowerSeries (TrivSqZeroExt K K)) = 0 := by
    ext n; dsimp only [psSnd]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]; split_ifs <;> rfl
  have hSnd_X_pow : ∀ m : ℕ, psSnd (PowerSeries.X ^ m) = 0 := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact hSnd_1
    | succ m ih => rw [pow_succ, hSnd_mul, ih, hSnd_X, mul_zero, zero_mul, add_zero]
  have hFst_qpochFin : ∀ (d : TrivSqZeroExt K K) (m : ℕ),
      PowerSeries.map fstH (qpochPSFin d m) = qpochPSFin d.fst m := fun d m => by
    simp [qpochPSFin, map_prod, hFst_C, hFst_X]
  have hFst_qpochFinInv : ∀ (d : TrivSqZeroExt K K) (m : ℕ),
      PowerSeries.map fstH (qpochPSFinInv d m) = qpochPSFinInv d.fst m := fun d m => by
    have h1 := congrArg (PowerSeries.map fstH) (qpochPSFin_mul_inv d m)
    rw [map_mul, map_one, hFst_qpochFin] at h1
    calc PowerSeries.map fstH (qpochPSFinInv d m)
        = qpochPSFinInv d.fst m * (qpochPSFin d.fst m * PowerSeries.map fstH (qpochPSFinInv d m)) := by
            rw [← mul_assoc, mul_comm (qpochPSFinInv d.fst m), qpochPSFin_mul_inv, one_mul]
      _ = qpochPSFinInv d.fst m := by rw [h1, mul_one]
  have hSnd_qpochFin_inl : ∀ (c : K) (m : ℕ), psSnd (qpochPSFin (TrivSqZeroExt.inl c : TrivSqZeroExt K K) m) = 0 := fun c m => by
    induction m with
    | zero => simp only [qpochPSFin, Finset.range_zero, Finset.prod_empty]; exact hSnd_1
    | succ m ih =>
      rw [qpochPSFin_succ, hSnd_mul, ih, zero_mul, add_zero, hSnd_sub, hSnd_mul, hSnd_C, hSnd_X_pow, hSnd_1]
      have h0 : (TrivSqZeroExt.inl c : TrivSqZeroExt K K).snd = 0 := rfl
      rw [h0, map_zero, zero_mul, mul_zero, add_zero, sub_self, mul_zero]
  have hSnd_qpochFinInv_inl : ∀ (c : K) (m : ℕ),
      psSnd (qpochPSFinInv (TrivSqZeroExt.inl c : TrivSqZeroExt K K) m) = 0 := fun c m => by
    have h1 := congrArg psSnd (qpochPSFin_mul_inv (TrivSqZeroExt.inl c : TrivSqZeroExt K K) m)
    rw [hSnd_mul, hSnd_1, hSnd_qpochFin_inl, zero_mul, add_zero, hFst_qpochFin] at h1
    have hfst : (TrivSqZeroExt.inl c : TrivSqZeroExt K K).fst = c := rfl
    rw [hfst] at h1
    have hmul := congrArg (qpochPSFinInv c m * ·) h1
    rw [mul_zero, ← mul_assoc, mul_comm (qpochPSFinInv c m), qpochPSFin_mul_inv, one_mul] at hmul
    exact hmul
  have hFst_qpoch : ∀ d : TrivSqZeroExt K K, PowerSeries.map fstH (qpochPS d) = qpochPS d.fst := fun d => by
    ext n; rw [PowerSeries.coeff_map, ← qpochPSFin_coeff_eq_qpochPS d (M := n + 1) (Nat.lt_succ_self n),
      ← qpochPSFin_coeff_eq_qpochPS d.fst (M := n + 1) (Nat.lt_succ_self n), ← PowerSeries.coeff_map, hFst_qpochFin]
  have hSnd_qpoch_diag : ∀ c : K,
      psSnd (qpochPS (TrivSqZeroExt.inl c + TrivSqZeroExt.inr c : TrivSqZeroExt K K)) = -(qpochPS c * lambertPS c) := by
    intro c
    let dc : TrivSqZeroExt K K := TrivSqZeroExt.inl c + TrivSqZeroExt.inr c
    have hd_fst : dc.fst = c := by dsimp only [dc]; rw [hfst_add]; exact add_zero c
    have hd_snd : dc.snd = c := by dsimp only [dc]; rw [hsnd_add]; exact zero_add c
    have hfin : ∀ M : ℕ, psSnd (qpochPSFin dc M) =
        -(qpochPSFin c M * ∑ j ∈ Finset.range M, PowerSeries.C c * PowerSeries.X ^ (j + 1) * invOneSubPS c (j + 1)) := by
      intro M; induction M with
      | zero =>
        simp only [qpochPSFin, Finset.range_zero, Finset.prod_empty, Finset.sum_empty, mul_zero, neg_zero]
        exact hSnd_1
      | succ M ih =>
        rw [qpochPSFin_succ, hSnd_mul, ih, hFst_qpochFin, hSnd_sub, hSnd_mul, hSnd_C, hSnd_X_pow, hSnd_1]
        have hFst_fac : PowerSeries.map fstH (1 - PowerSeries.C dc * PowerSeries.X ^ (M + 1)) =
            1 - PowerSeries.C c * PowerSeries.X ^ (M + 1) := by
          rw [map_sub, map_one, map_mul, map_pow, hFst_C, hFst_X, hd_fst]
        rw [hd_fst, hd_snd, hFst_fac, map_pow, hFst_X, mul_zero, zero_add, zero_sub, qpochPSFin_succ, Finset.sum_range_succ, mul_add]
        have hcan := one_sub_mul_invOneSubPS c (Nat.succ_pos M)
        calc qpochPSFin c M * -(PowerSeries.C c * PowerSeries.X ^ (M + 1)) +
              -(qpochPSFin c M * ∑ j ∈ Finset.range M, PowerSeries.C c * PowerSeries.X ^ (j + 1) * invOneSubPS c (j + 1)) *
                (1 - PowerSeries.C c * PowerSeries.X ^ (M + 1))
            = -(qpochPSFin c M * ((1 - PowerSeries.C c * PowerSeries.X ^ (M + 1)) * invOneSubPS c (M + 1)) *
                (PowerSeries.C c * PowerSeries.X ^ (M + 1))) +
              -(qpochPSFin c M * (1 - PowerSeries.C c * PowerSeries.X ^ (M + 1)) *
                ∑ j ∈ Finset.range M, PowerSeries.C c * PowerSeries.X ^ (j + 1) * invOneSubPS c (j + 1)) := by
                rw [hcan]; ring
          _ = _ := by ring
    ext n
    dsimp only [psSnd]
    rw [PowerSeries.coeff_mk, ← qpochPSFin_coeff_eq_qpochPS dc (M := n + 1) (Nat.lt_succ_self n)]
    have hcoeff := congrArg (PowerSeries.coeff n) (hfin (n + 1))
    dsimp only [psSnd] at hcoeff; rw [PowerSeries.coeff_mk] at hcoeff
    rw [hcoeff, map_neg, map_neg]; congr 1
    rw [ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < n + 1 := Finset.mem_range.1 hj
    rw [qpochPSFin_coeff_eq_qpochPS c hjlt]
    congr 1; rw [lambertPS, PowerSeries.coeff_mk, map_sum]
    have hre : ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) (PowerSeries.C c * PowerSeries.X ^ (i + 1) * invOneSubPS c (i + 1)) =
        ∑ m ∈ Finset.Icc 1 (n + 1), PowerSeries.coeff (n - j) (PowerSeries.C c * PowerSeries.X ^ m * invOneSubPS c m) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hi; omega⟩
      · intro _ _ _ _ h; omega
      · intro m hm; have := Finset.mem_Icc.1 hm; exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro _ _; rfl
    rw [hre]; symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnot => ?_
    have hgt : n - j < m := by rw [Finset.mem_Icc] at hnot; have := Finset.mem_Icc.1 hm; omega
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
  let aD : TrivSqZeroExt K K := TrivSqZeroExt.inl (z : K)
  let bD : TrivSqZeroExt K K := TrivSqZeroExt.inl ((z⁻¹ : Kˣ) : K) + TrivSqZeroExt.inr ((z⁻¹ : Kˣ) : K)
  have haD_fst : aD.fst = (z : K) := rfl
  have haD_snd : aD.snd = 0 := rfl
  have hbD_fst : bD.fst = ((z⁻¹ : Kˣ) : K) := add_zero _
  have hbD_snd : bD.snd = ((z⁻¹ : Kˣ) : K) := zero_add _
  have hab : aD * bD = TrivSqZeroExt.inl (1 : K) + TrivSqZeroExt.inr (1 : K) := by
    apply TrivSqZeroExt.ext
    · rw [hfst_mul, haD_fst, hbD_fst, Units.mul_inv]; exact (add_zero (1 : K)).symm
    · rw [hsnd_mul, haD_fst, haD_snd, hbD_fst, hbD_snd, Units.mul_inv, zero_mul, add_zero]
      exact (zero_add (1 : K)).symm
  have hcbD := cauchy_qbinomial aD bD
  rw [hab] at hcbD
  have hFst_cs : PowerSeries.map fstH (cauchySumShift aD bD 0) = cauchySumShift (z : K) ((z⁻¹ : Kˣ) : K) 0 := by
    ext n; rw [PowerSeries.coeff_map, cauchySumShift_coeff_eq aD bD 0 n (n + 1) (Nat.lt_succ_self n),
      cauchySumShift_coeff_eq (z : K) ((z⁻¹ : Kˣ) : K) 0 n (n + 1) (Nat.lt_succ_self n),
      ← PowerSeries.coeff_map, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one, pow_one, map_mul, map_mul, map_pow, map_mul,
      hFst_qpochFin, hFst_qpochFinInv, hFst_C, hFst_X, haD_fst, hbD_fst]
    rfl
  have hSnd_cs : (1 - PowerSeries.X) * psSnd (cauchySumShift aD bD 0) = qpochPS (z : K) * MωGF z := by
    have hb_pow : ∀ k : ℕ, bD ^ k =
        TrivSqZeroExt.inl (((z⁻¹ : Kˣ) : K) ^ k) + TrivSqZeroExt.inr ((k : K) * ((z⁻¹ : Kˣ) : K) ^ k) := fun k => by
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul]
        apply TrivSqZeroExt.ext
        · exact (add_zero (1 : K)).symm
        · exact (zero_add (0 : K)).symm
      | succ k ih =>
        rw [pow_succ, ih]
        apply TrivSqZeroExt.ext
        · rw [hfst_mul, hbD_fst, hfst_add, hfst_add]
          change (((z⁻¹ : Kˣ) : K) ^ k + 0) * ((z⁻¹ : Kˣ) : K) = ((z⁻¹ : Kˣ) : K) ^ (k + 1) + 0
          rw [add_zero, add_zero, pow_succ]
        · rw [hsnd_mul, hbD_fst, hbD_snd, hfst_add, hsnd_add, hsnd_add]
          change (((z⁻¹ : Kˣ) : K) ^ k + 0) * ((z⁻¹ : Kˣ) : K) + (0 + (k : K) * ((z⁻¹ : Kˣ) : K) ^ k) * ((z⁻¹ : Kˣ) : K) =
            0 + ((k + 1 : ℕ) : K) * ((z⁻¹ : Kˣ) : K) ^ (k + 1)
          rw [pow_succ, Nat.cast_succ]; ring
    have hSnd_cs_coeff : ∀ r : ℕ, PowerSeries.coeff r (psSnd (cauchySumShift aD bD 0)) =
        PowerSeries.coeff r (∑ k ∈ Finset.range (r + 1),
          PowerSeries.C (k : K) * (qpochPSFin (z : K) k * qpochPSFinInv 1 k *
            (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k)) := fun r => by
      have h1 : PowerSeries.coeff r (psSnd (cauchySumShift aD bD 0)) =
          PowerSeries.coeff r (psSnd (∑ k ∈ Finset.range (r + 1),
            qpochPSFin aD k * qpochPSFinInv 1 k * (PowerSeries.C bD * PowerSeries.X ^ (0 + 1)) ^ k)) := by
        dsimp only [psSnd]
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, cauchySumShift_coeff_eq aD bD 0 r (r + 1) (Nat.lt_succ_self r)]
      rw [h1]
      have hSnd_sum : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries (TrivSqZeroExt K K)),
          psSnd (∑ k ∈ s, f k) = ∑ k ∈ s, psSnd (f k) := fun s f => by
        induction s using Finset.induction_on with
        | empty => ext m; dsimp only [psSnd]; simp only [Finset.sum_empty, PowerSeries.coeff_mk, map_zero]; rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, hSnd_add, ih, Finset.sum_insert ha]
      rw [hSnd_sum]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      have hSnd_qp : psSnd (qpochPSFin aD k * qpochPSFinInv 1 k) = 0 := by
        rw [hSnd_mul, show aD = TrivSqZeroExt.inl (z : K) from rfl, hSnd_qpochFin_inl,
          show (1 : TrivSqZeroExt K K) = TrivSqZeroExt.inl (1 : K) from rfl, hSnd_qpochFinInv_inl,
          mul_zero, zero_mul, add_zero]
      rw [show (0 : ℕ) + 1 = 1 from rfl, pow_one, mul_pow, ← map_pow, hSnd_mul, hSnd_qp,
        zero_mul, add_zero, hSnd_mul, hSnd_X_pow, mul_zero, zero_add,
        hSnd_C, hb_pow k, map_mul, hFst_qpochFin, hFst_qpochFinInv, map_pow, hFst_X, haD_fst]
      have h1f : (1 : TrivSqZeroExt K K).fst = 1 := rfl
      have hks : (TrivSqZeroExt.inl (((z⁻¹ : Kˣ) : K) ^ k) + TrivSqZeroExt.inr ((k : K) * ((z⁻¹ : Kˣ) : K) ^ k)).snd =
          (k : K) * ((z⁻¹ : Kˣ) : K) ^ k := zero_add _
      rw [h1f, hks, mul_pow, ← map_pow, map_mul]; ring
    ext n
    have hL : PowerSeries.coeff n ((1 - PowerSeries.X) * psSnd (cauchySumShift aD bD 0)) =
        PowerSeries.coeff n ((1 - PowerSeries.X) *
          ∑ k ∈ Finset.range (n + 1), PowerSeries.C (k : K) *
            (qpochPSFin (z : K) k * qpochPSFinInv 1 k * (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k)) := by
      rw [ps_coeff_mul, ps_coeff_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      congr 1; rw [hSnd_cs_coeff (n - j), map_sum, map_sum]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
      have hgt : n - j < k := by rw [Finset.mem_range] at hnot; omega
      rw [mul_pow, ← map_pow, ← mul_assoc, ← mul_assoc, mul_comm _ (PowerSeries.X ^ k),
        PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    rw [hL, Finset.mul_sum]
    have h0drop : ∑ k ∈ Finset.range (n + 1),
        (1 - PowerSeries.X) * (PowerSeries.C (k : K) * (qpochPSFin (z : K) k * qpochPSFinInv 1 k *
          (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k)) =
        qpochPS (z : K) * ∑ k ∈ Finset.Icc 1 n, PowerSeries.C (k : K) * crankSliceGF z k := by
      have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, map_zero, zero_mul, mul_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      calc (1 - PowerSeries.X) * (PowerSeries.C (k : K) * (qpochPSFin (z : K) k * qpochPSFinInv 1 k *
              (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k))
          = PowerSeries.C (k : K) * ((1 - PowerSeries.X) * qpochPSFin (z : K) k * qpochPSFinInv 1 k *
              (PowerSeries.C ((z⁻¹ : Kˣ) : K) * PowerSeries.X) ^ k) := by ring
        _ = PowerSeries.C (k : K) * (qpochPS (z : K) * crankSliceGF z k) := by rw [crankSliceGF_pos z (Finset.mem_Icc.1 hk).1]
        _ = _ := by ring
    rw [h0drop, ps_coeff_mul, ps_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1; rw [MωGF, PowerSeries.coeff_mk, map_sum]
    simp only [PowerSeries.coeff_C_mul, crankSliceGF, PowerSeries.coeff_mk]
    have hfib : ∑ p : Nat.Partition (n - j), (numOnes p : K) * ((z ^ crank p : Kˣ) : K) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ p ∈ (Finset.univ : Finset (Nat.Partition (n - j))).filter (fun p => numOnes p = k),
            (numOnes p : K) * ((z ^ crank p : Kˣ) : K) := by
      symm; refine Finset.sum_fiberwise_of_maps_to (fun p _ => Finset.mem_range.2 ?_) _
      have hle : numOnes p ≤ p.parts.sum := by
        have hsub : Multiset.replicate (numOnes p) 1 ≤ p.parts := by
          rw [Multiset.le_iff_count]; intro x; rw [Multiset.count_replicate]
          split_ifs with hx
          · subst hx; exact le_refl _
          · exact Nat.zero_le _
        rcases Multiset.le_iff_exists_add.1 hsub with ⟨u, hu⟩
        have := congrArg Multiset.sum hu
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this; omega
      rw [p.parts_sum] at hle; omega
    rw [hfib]
    have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have h0z : ∑ p ∈ (Finset.univ : Finset (Nat.Partition (n - j))).filter (fun p => numOnes p = 0),
        (numOnes p : K) * ((z ^ crank p : Kˣ) : K) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.1 hp).2]; simp
    rw [h0z, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have hSnd_eq := congrArg psSnd hcbD
  have hFst_1sub : PowerSeries.map fstH (1 - PowerSeries.C (TrivSqZeroExt.inl (1 : K) + TrivSqZeroExt.inr (1 : K)) * PowerSeries.X) =
      1 - PowerSeries.X := by
    rw [map_sub, map_one, map_mul, hFst_C, hFst_X]
    have : (TrivSqZeroExt.inl (1 : K) + TrivSqZeroExt.inr (1 : K)).fst = 1 := add_zero 1
    rw [this, map_one, one_mul]
  have h1snd : (TrivSqZeroExt.inl (1 : K) + TrivSqZeroExt.inr (1 : K)).snd = 1 := zero_add 1
  rw [hSnd_mul, hSnd_mul, map_mul, hFst_1sub, hFst_qpoch, hbD_fst, hSnd_sub, hSnd_mul, hSnd_C, h1snd,
    map_one, hSnd_X, mul_zero, zero_add, hSnd_1, zero_sub, hFst_X, one_mul,
    hSnd_qpoch_diag 1, hSnd_qpoch_diag ((z⁻¹ : Kˣ) : K), hFst_cs, qpochPS_one] at hSnd_eq
  have hcbK : (1 - PowerSeries.X) * qpochPS ((z⁻¹ : Kˣ) : K) * cauchySumShift (z : K) ((z⁻¹ : Kˣ) : K) 0 = eulerProd (K := K) := by
    have := cauchy_qbinomial (z : K) ((z⁻¹ : Kˣ) : K)
    simpa [Units.mul_inv, qpochPS_one] using this
  have hmul := congrArg ((1 - PowerSeries.X) * ·) hSnd_eq
  have hclean : (1 - PowerSeries.X) * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * MωGF z) =
      (1 - PowerSeries.X) * (eulerProd (K := K) * (lambertPS ((z⁻¹ : Kˣ) : K) - lambertPSShift1 (K := K))) := by
    have hL : (1 - PowerSeries.X) *
        ((1 - PowerSeries.X) * qpochPS ((z⁻¹ : Kˣ) : K) * psSnd (cauchySumShift aD bD 0) +
          ((1 - PowerSeries.X) * -(qpochPS ((z⁻¹ : Kˣ) : K) * lambertPS ((z⁻¹ : Kˣ) : K)) +
            -PowerSeries.X * qpochPS ((z⁻¹ : Kˣ) : K)) * cauchySumShift (z : K) ((z⁻¹ : Kˣ) : K) 0) =
        (1 - PowerSeries.X) * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * MωGF z) -
        (1 - PowerSeries.X) * (eulerProd (K := K) * lambertPS ((z⁻¹ : Kˣ) : K)) -
        PowerSeries.X * eulerProd (K := K) := by
      calc (1 - PowerSeries.X) *
            ((1 - PowerSeries.X) * qpochPS ((z⁻¹ : Kˣ) : K) * psSnd (cauchySumShift aD bD 0) +
              ((1 - PowerSeries.X) * -(qpochPS ((z⁻¹ : Kˣ) : K) * lambertPS ((z⁻¹ : Kˣ) : K)) +
                -PowerSeries.X * qpochPS ((z⁻¹ : Kˣ) : K)) * cauchySumShift (z : K) ((z⁻¹ : Kˣ) : K) 0)
          = (1 - PowerSeries.X) * qpochPS ((z⁻¹ : Kˣ) : K) * ((1 - PowerSeries.X) * psSnd (cauchySumShift aD bD 0)) -
            (1 - PowerSeries.X) * ((1 - PowerSeries.X) * qpochPS ((z⁻¹ : Kˣ) : K) * cauchySumShift (z : K) ((z⁻¹ : Kˣ) : K) 0) *
              lambertPS ((z⁻¹ : Kˣ) : K) -
            PowerSeries.X * ((1 - PowerSeries.X) * qpochPS ((z⁻¹ : Kˣ) : K) * cauchySumShift (z : K) ((z⁻¹ : Kˣ) : K) 0) := by ring
        _ = _ := by rw [hSnd_cs, hcbK]; ring
    rw [hL] at hmul
    have hshift := lambertPS_one_sub_shift1 (K := K)
    calc (1 - PowerSeries.X) * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * MωGF z)
        = ((1 - PowerSeries.X) * (qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * MωGF z) -
            (1 - PowerSeries.X) * (eulerProd (K := K) * lambertPS ((z⁻¹ : Kˣ) : K)) -
            PowerSeries.X * eulerProd (K := K)) +
          (1 - PowerSeries.X) * (eulerProd (K := K) * lambertPS ((z⁻¹ : Kˣ) : K)) +
          PowerSeries.X * eulerProd (K := K) := by ring
      _ = (1 - PowerSeries.X) * -(eulerProd (K := K) * lambertPS 1) +
          (1 - PowerSeries.X) * (eulerProd (K := K) * lambertPS ((z⁻¹ : Kˣ) : K)) +
          ((1 - PowerSeries.X) * (lambertPS (1 : K) - lambertPSShift1 (K := K))) * eulerProd (K := K) := by
          rw [hmul, hshift]
      _ = _ := by ring
  have h1 := one_sub_mul_invOneSubPS (1 : K) Nat.zero_lt_one
  simp only [map_one, one_mul, pow_one] at h1
  have hfin := congrArg (invOneSubPS (1 : K) 1 * ·) hclean
  rw [← mul_assoc (invOneSubPS (1 : K) 1) (1 - PowerSeries.X),
      ← mul_assoc (invOneSubPS (1 : K) 1) (1 - PowerSeries.X),
      mul_comm (invOneSubPS (1 : K) 1) (1 - PowerSeries.X), h1, one_mul, one_mul] at hfin
  exact hfin
theorem MωGF_sub_inv (z : Kˣ) :
    qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * (MωGF z - MωGF z⁻¹) =
      eulerProd (K := K) * (lambertPS ((z⁻¹ : Kˣ) : K) - lambertPS (z : K)) := by
  have h1 := MωGF_eq z
  have h2 := MωGF_eq z⁻¹
  rw [inv_inv, mul_comm (qpochPS ((z⁻¹ : Kˣ) : K)) (qpochPS (z : K))] at h2
  calc qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * (MωGF z - MωGF z⁻¹)
      = qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * MωGF z -
        qpochPS (z : K) * qpochPS ((z⁻¹ : Kˣ) : K) * MωGF z⁻¹ := by ring
    _ = eulerProd (K := K) * (lambertPS ((z⁻¹ : Kˣ) : K) - lambertPSShift1 (K := K)) -
        eulerProd (K := K) * (lambertPS (z : K) - lambertPSShift1 (K := K)) := by rw [h1, h2]
    _ = _ := by ring
noncomputable def crankAlgCoeff (r : ℤ) (n : ℕ) : ℤ :=
  (PowerSeries.coeff n (crankGF laurentT + (PowerSeries.C (laurentT : LaurentPolynomial ℤ) - 1) * PowerSeries.X)).coeff r
noncomputable def crankAlgMod (m k n : ℕ) : ℤ :=
  ∑ r ∈ (Finset.Icc (-(n : ℤ) - 2) ((n : ℤ) + 2)).filter (fun r => r ≡ (m : ℤ) [ZMOD k]),
    crankAlgCoeff r n
private noncomputable def laurentDeriv (p : LaurentPolynomial ℤ) : LaurentPolynomial ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.coeff.support (fun r => r * p.coeff r)
    (fun r hr => Finsupp.mem_support_iff.2 fun h => hr (by rw [h, mul_zero])))
private lemma laurentDeriv_coeff (p : LaurentPolynomial ℤ) (r : ℤ) :
    (laurentDeriv p).coeff r = r * p.coeff r := rfl
private lemma laurentDeriv_zero : laurentDeriv 0 = 0 := by
  ext r; rw [laurentDeriv_coeff]; simp
private lemma laurentDeriv_single (a c : ℤ) :
    laurentDeriv (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single a (a * c) := by
  ext r; rw [laurentDeriv_coeff]
  change r * (Finsupp.single a c) r = (Finsupp.single a (a * c)) r
  simp only [Finsupp.single_apply]; split_ifs with h
  · subst h; rfl
  · simp
private lemma laurentDeriv_add (a b : LaurentPolynomial ℤ) :
    laurentDeriv (a + b) = laurentDeriv a + laurentDeriv b := by
  ext r
  rw [laurentDeriv_coeff, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, Finsupp.add_apply, laurentDeriv_coeff, laurentDeriv_coeff]; ring
private lemma laurentDeriv_sub (a b : LaurentPolynomial ℤ) :
    laurentDeriv (a - b) = laurentDeriv a - laurentDeriv b := by
  ext r
  rw [laurentDeriv_coeff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, Finsupp.sub_apply, laurentDeriv_coeff, laurentDeriv_coeff]; ring
private lemma laurentDeriv_mul (a b : LaurentPolynomial ℤ) :
    laurentDeriv (a * b) = laurentDeriv a * b + a * laurentDeriv b := by
  rcases a with ⟨fa⟩
  induction fa using Finsupp.induction_linear with
  | zero =>
    change laurentDeriv (0 * b) = laurentDeriv 0 * b + 0 * laurentDeriv b
    rw [zero_mul, laurentDeriv_zero, zero_mul, zero_mul, add_zero]
  | add f g hf hg =>
    change laurentDeriv ((AddMonoidAlgebra.ofCoeff f + AddMonoidAlgebra.ofCoeff g) * b) =
      laurentDeriv (AddMonoidAlgebra.ofCoeff f + AddMonoidAlgebra.ofCoeff g) * b +
      (AddMonoidAlgebra.ofCoeff f + AddMonoidAlgebra.ofCoeff g) * laurentDeriv b
    rw [add_mul, laurentDeriv_add, hf, hg, laurentDeriv_add, add_mul, add_mul]; ring
  | single k₁ c₁ =>
    rcases b with ⟨fb⟩
    induction fb using Finsupp.induction_linear with
    | zero =>
      change laurentDeriv ((AddMonoidAlgebra.ofCoeff (Finsupp.single k₁ c₁)) * 0) =
        laurentDeriv (AddMonoidAlgebra.ofCoeff (Finsupp.single k₁ c₁)) * 0 +
        (AddMonoidAlgebra.ofCoeff (Finsupp.single k₁ c₁)) * laurentDeriv 0
      rw [mul_zero, laurentDeriv_zero, mul_zero, mul_zero, add_zero]
    | add f g hf hg =>
      change laurentDeriv ((AddMonoidAlgebra.ofCoeff (Finsupp.single k₁ c₁)) *
          (AddMonoidAlgebra.ofCoeff f + AddMonoidAlgebra.ofCoeff g)) =
        laurentDeriv (AddMonoidAlgebra.ofCoeff (Finsupp.single k₁ c₁)) *
          (AddMonoidAlgebra.ofCoeff f + AddMonoidAlgebra.ofCoeff g) +
        (AddMonoidAlgebra.ofCoeff (Finsupp.single k₁ c₁)) *
          laurentDeriv (AddMonoidAlgebra.ofCoeff f + AddMonoidAlgebra.ofCoeff g)
      rw [mul_add, laurentDeriv_add, hf, hg, laurentDeriv_add, mul_add, mul_add]; ring
    | single k₂ c₂ =>
      change laurentDeriv (AddMonoidAlgebra.single k₁ c₁ * AddMonoidAlgebra.single k₂ c₂) =
        laurentDeriv (AddMonoidAlgebra.single k₁ c₁) * AddMonoidAlgebra.single k₂ c₂ +
        AddMonoidAlgebra.single k₁ c₁ * laurentDeriv (AddMonoidAlgebra.single k₂ c₂)
      rw [AddMonoidAlgebra.single_mul_single, laurentDeriv_single, laurentDeriv_single, laurentDeriv_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.single_add]
      congr 1; ring
private lemma laurentDeriv_C (c : ℤ) : laurentDeriv (LaurentPolynomial.C c) = 0 := by
  change laurentDeriv (AddMonoidAlgebra.single 0 c) = 0
  rw [laurentDeriv_single, zero_mul, AddMonoidAlgebra.single_zero]
private noncomputable def laurentPSDeriv (f : PowerSeries (LaurentPolynomial ℤ)) :
    PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun j => laurentDeriv (PowerSeries.coeff j f)
private lemma laurentPSDeriv_mul (f g : PowerSeries (LaurentPolynomial ℤ)) :
    laurentPSDeriv (f * g) = laurentPSDeriv f * g + f * laurentPSDeriv g :=
  PowerSeries.ext fun j => by
    dsimp only [laurentPSDeriv]
    rw [map_add, PowerSeries.coeff_mk, ps_coeff_mul, ps_coeff_mul, ps_coeff_mul, ← Finset.sum_add_distrib]
    have hsum : ∀ (s : Finset ℕ) (u : ℕ → LaurentPolynomial ℤ),
        laurentDeriv (∑ i ∈ s, u i) = ∑ i ∈ s, laurentDeriv (u i) := fun s u => by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact laurentDeriv_zero
      | insert a s ha ih => rw [Finset.sum_insert ha, laurentDeriv_add, ih, Finset.sum_insert ha]
    rw [hsum]; refine Finset.sum_congr rfl fun i _ => by simp only [PowerSeries.coeff_mk]; exact laurentDeriv_mul _ _
private lemma laurentPSDeriv_sub (f g : PowerSeries (LaurentPolynomial ℤ)) :
    laurentPSDeriv (f - g) = laurentPSDeriv f - laurentPSDeriv g :=
  PowerSeries.ext fun j => by
    dsimp only [laurentPSDeriv]
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sub, laurentDeriv_sub]
private lemma laurentPSDeriv_C (c : LaurentPolynomial ℤ) :
    laurentPSDeriv (PowerSeries.C c) = PowerSeries.C (laurentDeriv c) :=
  PowerSeries.ext fun j => by
    dsimp only [laurentPSDeriv]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C]; split_ifs
    · rfl
    · exact laurentDeriv_zero
private lemma laurentPSDeriv_one : laurentPSDeriv 1 = 0 :=
  PowerSeries.ext fun j => by
    dsimp only [laurentPSDeriv]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]; split_ifs
    · exact laurentDeriv_C 1
    · exact laurentDeriv_zero
private lemma laurentPSDeriv_X_pow (j : ℕ) : laurentPSDeriv (PowerSeries.X ^ j) = 0 :=
  PowerSeries.ext fun i => by
    dsimp only [laurentPSDeriv]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_zero]; split_ifs
    · exact laurentDeriv_C 1
    · exact laurentDeriv_zero
private lemma laurentPSDeriv_qpochFin (u : LaurentPolynomial ℤ) (s : ℤ)
    (hdu : laurentDeriv u = (s : LaurentPolynomial ℤ) * u) (M : ℕ) :
    laurentPSDeriv (qpochPSFin u M) =
      -(PowerSeries.C (s : LaurentPolynomial ℤ) * qpochPSFin u M *
        ∑ j ∈ Finset.range M, PowerSeries.C u * PowerSeries.X ^ (j + 1) * invOneSubPS u (j + 1)) := by
  induction M with
  | zero =>
    simp only [qpochPSFin, Finset.range_zero, Finset.prod_empty, Finset.sum_empty, mul_zero, neg_zero]
    exact laurentPSDeriv_one
  | succ M ih =>
    rw [qpochPSFin_succ, laurentPSDeriv_mul, ih, laurentPSDeriv_sub, laurentPSDeriv_mul,
      laurentPSDeriv_C, laurentPSDeriv_X_pow, hdu, map_mul,
      laurentPSDeriv_one, mul_zero, add_zero, zero_sub, Finset.sum_range_succ, mul_add]
    have hcan := one_sub_mul_invOneSubPS u (Nat.succ_pos M)
    calc -(PowerSeries.C (s : LaurentPolynomial ℤ) * qpochPSFin u M *
            ∑ j ∈ Finset.range M, PowerSeries.C u * PowerSeries.X ^ (j + 1) * invOneSubPS u (j + 1)) *
            (1 - PowerSeries.C u * PowerSeries.X ^ (M + 1)) +
          qpochPSFin u M * -(PowerSeries.C (s : LaurentPolynomial ℤ) * PowerSeries.C u * PowerSeries.X ^ (M + 1))
        = -(PowerSeries.C (s : LaurentPolynomial ℤ) * qpochPSFin u M * (1 - PowerSeries.C u * PowerSeries.X ^ (M + 1)) *
            ∑ j ∈ Finset.range M, PowerSeries.C u * PowerSeries.X ^ (j + 1) * invOneSubPS u (j + 1)) +
          -(PowerSeries.C (s : LaurentPolynomial ℤ) * qpochPSFin u M *
            ((1 - PowerSeries.C u * PowerSeries.X ^ (M + 1)) * invOneSubPS u (M + 1)) *
            (PowerSeries.C u * PowerSeries.X ^ (M + 1))) := by rw [hcan]; ring
      _ = _ := by ring
private lemma laurentPSDeriv_qpoch (u : LaurentPolynomial ℤ) (s : ℤ)
    (hdu : laurentDeriv u = (s : LaurentPolynomial ℤ) * u) :
    laurentPSDeriv (qpochPS u) = -((PowerSeries.C (s : LaurentPolynomial ℤ)) * qpochPS u * lambertPS u) := by
  refine PowerSeries.ext fun j => ?_
  dsimp only [laurentPSDeriv]
  rw [PowerSeries.coeff_mk, ← qpochPSFin_coeff_eq_qpochPS u (M := j + 1) (Nat.lt_succ_self j)]
  have hc := congrArg (PowerSeries.coeff j) (laurentPSDeriv_qpochFin u s hdu (j + 1))
  dsimp only [laurentPSDeriv] at hc; rw [PowerSeries.coeff_mk] at hc
  rw [hc, map_neg, map_neg]
  refine congrArg Neg.neg ?_
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  refine congrArg ((s : LaurentPolynomial ℤ) * ·) ?_
  rw [ps_coeff_mul, ps_coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [qpochPSFin_coeff_eq_qpochPS u (Finset.mem_range.1 hi)]
  refine congrArg ((PowerSeries.coeff i (qpochPS u)) * ·) ?_
  rw [lambertPS, PowerSeries.coeff_mk, map_sum]
  have hre : ∑ l ∈ Finset.range (j + 1), PowerSeries.coeff (j - i) (PowerSeries.C u * PowerSeries.X ^ (l + 1) * invOneSubPS u (l + 1)) =
      ∑ l ∈ Finset.Icc 1 (j + 1), PowerSeries.coeff (j - i) (PowerSeries.C u * PowerSeries.X ^ l * invOneSubPS u l) := by
    refine Finset.sum_bij (fun l _ => l + 1) ?_ ?_ ?_ ?_
    · intro l hl; exact Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hl; omega⟩
    · intro _ _ _ _ h; omega
    · intro l hl; have := Finset.mem_Icc.1 hl; exact ⟨l - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro _ _; rfl
  rw [hre]; symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun l hl hnot => ?_
  have hgt : j - i < l := by rw [Finset.mem_Icc] at hnot; have := Finset.mem_Icc.1 hl; omega
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
theorem Mω_sub_mod_eq (m k n : ℕ) (_hk : 0 < k) (hm : m ≤ k) :
    Mω m k n - Mω (k - m) k n ≡ -(m : ℤ) * crankAlgMod m k n [ZMOD k] := by
  classical
  let t : (LaurentPolynomial ℤ)ˣ := laurentT
  have hdT_t : laurentDeriv (t : LaurentPolynomial ℤ) = (t : LaurentPolynomial ℤ) := by
    change laurentDeriv (AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1
    rw [laurentDeriv_single, one_mul]
  have hdT_tinv : laurentDeriv ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      -((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
    have h0 := congrArg laurentDeriv (Units.mul_inv t)
    have h1 : laurentDeriv (1 : LaurentPolynomial ℤ) = 0 := laurentDeriv_C 1
    rw [laurentDeriv_mul, hdT_t, h1] at h0
    have hmul := congrArg (((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * ·) h0
    rw [mul_zero, mul_add, ← mul_assoc, Units.inv_mul, one_mul, ← mul_assoc, Units.inv_mul, one_mul] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  let Calg := crankGF t + (PowerSeries.C (t : LaurentPolynomial ℤ) - 1) * PowerSeries.X
  have hcr := crankGF_eq t
  have hd_cr := congrArg laurentPSDeriv hcr
  have hd_eu : laurentPSDeriv (eulerProd (K := LaurentPolynomial ℤ)) = 0 := by
    rw [← qpochPS_one]
    have h1 : laurentDeriv (1 : LaurentPolynomial ℤ) = (0 : ℤ) * (1 : LaurentPolynomial ℤ) := by
      rw [Int.cast_zero, zero_mul]; exact laurentDeriv_C 1
    have := laurentPSDeriv_qpoch (1 : LaurentPolynomial ℤ) 0 h1
    simpa using this
  rw [laurentPSDeriv_mul, laurentPSDeriv_mul, laurentPSDeriv_qpoch (t : LaurentPolynomial ℤ) 1 (by simp [hdT_t]),
    laurentPSDeriv_qpoch ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) (-1) (by simp [hdT_tinv]), hd_eu] at hd_cr
  have hunit : IsUnit (qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by
      rw [map_mul, qpochPS_constantCoeff, qpochPS_constantCoeff, mul_one]; exact isUnit_one)
  have hMω_dPS : MωGF t - MωGF t⁻¹ = -laurentPSDeriv Calg := by
    have hprod_eq : qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * (MωGF t - MωGF t⁻¹) =
        qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * (-laurentPSDeriv Calg) := by
      rw [MωGF_sub_inv t, ← hcr]
      have h0 : qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * (-laurentPSDeriv Calg) -
          qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * Calg *
            (lambertPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) - lambertPS (t : LaurentPolynomial ℤ)) = 0 := by
        have hcr' : (-(PowerSeries.C (1 : LaurentPolynomial ℤ) * qpochPS (t : LaurentPolynomial ℤ) * lambertPS (t : LaurentPolynomial ℤ)) *
              qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) +
            qpochPS (t : LaurentPolynomial ℤ) * -(PowerSeries.C ((-1 : ℤ) : LaurentPolynomial ℤ) *
              qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) *
              lambertPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))) * Calg +
            qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * laurentPSDeriv Calg = 0 := by
          simpa only [Int.cast_one] using hd_cr
        calc qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * (-laurentPSDeriv Calg) -
              qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * Calg *
                (lambertPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) - lambertPS (t : LaurentPolynomial ℤ))
            = -((-(PowerSeries.C (1 : LaurentPolynomial ℤ) * qpochPS (t : LaurentPolynomial ℤ) * lambertPS (t : LaurentPolynomial ℤ)) *
                  qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) +
                qpochPS (t : LaurentPolynomial ℤ) * -(PowerSeries.C ((-1 : ℤ) : LaurentPolynomial ℤ) *
                  qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) *
                  lambertPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ))) * Calg +
                qpochPS (t : LaurentPolynomial ℤ) * qpochPS ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * laurentPSDeriv Calg) := by
                simp only [Int.cast_neg, Int.cast_one, map_neg, map_one]; ring
          _ = 0 := by rw [hcr', neg_zero]
      exact (sub_eq_zero.1 h0).symm
    rcases hunit with ⟨u, hu⟩
    rw [← hu] at hprod_eq
    have := congrArg ((((u⁻¹ : (PowerSeries (LaurentPolynomial ℤ))ˣ) : PowerSeries (LaurentPolynomial ℤ))) * ·) hprod_eq
    rwa [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, one_mul] at this
  have hcoeff_CT : ∀ (c : ℤ) (a r : ℤ),
      (LaurentPolynomial.C c * LaurentPolynomial.T a).coeff r = if a = r then c else 0 := fun c a r => by
    change (AddMonoidAlgebra.single (0 : ℤ) c * AddMonoidAlgebra.single a (1 : ℤ)).coeff r = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    exact Finsupp.single_apply
  have hcoeff_sum : ∀ (s : Finset (Nat.Partition n)) (f : Nat.Partition n → LaurentPolynomial ℤ) (r : ℤ),
      (∑ x ∈ s, f x).coeff r = ∑ x ∈ s, (f x).coeff r := fun s f r => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  have hT_mul : ∀ a b : ℤ, (LaurentPolynomial.T a : LaurentPolynomial ℤ) * LaurentPolynomial.T b = LaurentPolynomial.T (a + b) := fun a b => by
    change AddMonoidAlgebra.single a (1 : ℤ) * AddMonoidAlgebra.single b (1 : ℤ) = AddMonoidAlgebra.single (a + b) 1
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
  have htpow_all : ∀ a : ℤ, ((t ^ a : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T a := fun a => by
    induction a using Int.induction_on with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ j ih => rw [zpow_add_one, Units.val_mul, ih, show (t : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 from rfl, hT_mul]
    | pred j ih =>
      have hinv : ((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-1) := by
        have : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
          rw [hT_mul]; simp [LaurentPolynomial.T_zero]
        have hmul := congrArg (((t⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * ·) this
        rw [mul_one, ← mul_assoc, show (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) = (t : LaurentPolynomial ℤ) from rfl] at hmul
        simpa [Units.inv_mul] using hmul.symm
      rw [zpow_sub_one, Units.val_mul, ih, hinv, hT_mul]; rfl
  have hcoeff_r : ∀ r : ℤ,
      (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p = r), (numOnes p : ℤ)) -
      (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p = -r), (numOnes p : ℤ)) =
      -(r * crankAlgCoeff r n) := fun r => by
    have hq := congrArg (fun f => (PowerSeries.coeff n f).coeff r) hMω_dPS
    dsimp only [laurentPSDeriv] at hq
    rw [map_sub, map_neg, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
      Finsupp.sub_apply, Finsupp.neg_apply, laurentDeriv_coeff] at hq
    have hL1 : (PowerSeries.coeff n (MωGF t)).coeff r =
        ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p = r), (numOnes p : ℤ) := by
      rw [MωGF, PowerSeries.coeff_mk, hcoeff_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [htpow_all (crank p)]
      have hC : ((numOnes p : LaurentPolynomial ℤ)) = LaurentPolynomial.C (numOnes p : ℤ) := by
        rw [← Int.cast_natCast (R := LaurentPolynomial ℤ)]; rfl
      rw [hC, hcoeff_CT]
    have hL2 : (PowerSeries.coeff n (MωGF t⁻¹)).coeff r =
        ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p = -r), (numOnes p : ℤ) := by
      rw [MωGF, PowerSeries.coeff_mk, hcoeff_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [inv_zpow, ← zpow_neg, htpow_all (-crank p)]
      have hC : ((numOnes p : LaurentPolynomial ℤ)) = LaurentPolynomial.C (numOnes p : ℤ) := by
        rw [← Int.cast_natCast (R := LaurentPolynomial ℤ)]; rfl
      rw [hC, hcoeff_CT]
      have hiff : (-crank p = r) ↔ (crank p = -r) := by omega
      simp only [hiff]
    rw [hL1, hL2] at hq
    exact hq
  have hcr_bnd : ∀ p : Nat.Partition n, -(n : ℤ) - 2 ≤ crank p ∧ crank p ≤ (n : ℤ) + 2 := fun p => by
    have hsup : p.parts.sup ≤ n := Multiset.sup_le.2 fun x hx => by
      have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx; rw [p.parts_sum] at this; exact this
    have hcard : p.parts.card ≤ n := by
      have hle : ∀ M : Multiset ℕ, (∀ x ∈ M, 0 < x) → M.card ≤ M.sum := fun M => by
        induction M using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hpos; simp only [Multiset.card_cons, Multiset.sum_cons]
          have h1 := hpos a (Multiset.mem_cons_self _ _)
          have h2 := ih fun x hx => hpos x (Multiset.mem_cons_of_mem hx); omega
      exact (hle p.parts fun x hx => p.parts_pos hx).trans_eq p.parts_sum
    unfold crank; split_ifs
    · omega
    · have h1 : (p.parts.filter (fun x => numOnes p < x)).card ≤ p.parts.card :=
        Multiset.card_le_card (Multiset.filter_le _ _)
      have h2 : numOnes p ≤ p.parts.card := Multiset.count_le_card 1 p.parts
      omega
  let Rset := (Finset.Icc (-(n : ℤ) - 2) ((n : ℤ) + 2)).filter (fun r => r ≡ (m : ℤ) [ZMOD k])
  have hM1 : Mω m k n = ∑ r ∈ Rset, ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p = r), (numOnes p : ℤ) := by
    unfold Mω
    symm
    have := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p ≡ (m : ℤ) [ZMOD k]))
      (t := Rset) (g := crank) (fun p hp => by
        have hcr := (Finset.mem_filter.1 hp).2
        have hb := hcr_bnd p
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 hb, hcr⟩) (fun p => (numOnes p : ℤ))
    rw [← this]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := (Finset.mem_filter.1 hr).2
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hr', h⟩, fun h => h.2⟩
  have hkm : ((k - m : ℕ) : ℤ) ≡ -(m : ℤ) [ZMOD k] := by
    rw [Int.ModEq, Int.ofNat_sub hm]
    have : (k : ℤ) - (m : ℤ) = -(m : ℤ) + (k : ℤ) * 1 := by ring
    rw [this, Int.add_mul_emod_self_left]
  have hM2 : Mω (k - m) k n = ∑ r ∈ Rset, ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p = -r), (numOnes p : ℤ) := by
    unfold Mω
    symm
    have := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p ≡ ((k - m : ℕ) : ℤ) [ZMOD k]))
      (t := Rset) (g := fun p => -crank p) (fun p hp => by
        have hcr := (Finset.mem_filter.1 hp).2
        have hb := hcr_bnd p
        have hneg : -crank p ≡ (m : ℤ) [ZMOD k] := by
          have := (hcr.trans hkm).neg; rwa [neg_neg] at this
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hneg⟩) (fun p => (numOnes p : ℤ))
    rw [← this]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := (Finset.mem_filter.1 hr).2
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; refine ⟨?_, by omega⟩
      rw [h]; exact hr'.neg.trans hkm.symm
    · intro h; omega
  rw [hM1, hM2, ← Finset.sum_sub_distrib]
  have hsum_eq : ∑ r ∈ Rset,
      ((∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p = r), (numOnes p : ℤ)) -
        (∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => crank p = -r), (numOnes p : ℤ))) =
      ∑ r ∈ Rset, -(r * crankAlgCoeff r n) :=
    Finset.sum_congr rfl fun r _ => hcoeff_r r
  rw [hsum_eq, crankAlgMod, Finset.mul_sum]
  refine Int.ModEq.sum fun r hr => ?_
  have hr' : r ≡ (m : ℤ) [ZMOD k] := (Finset.mem_filter.1 hr).2
  simpa [neg_mul] using (hr'.neg).mul_right (crankAlgCoeff r n)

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

noncomputable def qpochU : PowerSeries (PowerSeries ℚ) :=
  qpochPS (expPS 1) * qpochPS (expPS (-1))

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


private lemma eulerProd_eq_embedQ_loc : eulerProd (K := PowerSeries ℚ) = embedQ eulerProd := by
  have hfin : ∀ N : ℕ, (PowerSeries.map (PowerSeries.C (R := ℚ))) (∏ k ∈ Finset.range N,
      if k = 0 then (1 : PowerSeries ℚ) else 1 - PowerSeries.X ^ k) =
      ∏ k ∈ Finset.range N, if k = 0 then (1 : PowerSeries (PowerSeries ℚ)) else 1 - PowerSeries.X ^ k := by
    intro N; rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => by split_ifs <;> simp
  apply PowerSeries.ext; intro n
  rw [embedQ, PowerSeries.coeff_map, eulerProd, eulerProd,
    infProdPS_coeff_eq (eulerProd_cond (K := PowerSeries ℚ)) (Nat.lt_succ_self n),
    infProdPS_coeff_eq (eulerProd_cond (K := ℚ)) (Nat.lt_succ_self n),
    ← PowerSeries.coeff_map, hfin]

private lemma qpochU_coeff0 : coeffU 0 qpochU = eulerProd ^ 2 := by
  unfold qpochU; rw [coeffU_mul, Finset.sum_range_one]
  have hq : ∀ c : ℚ, coeffU 0 (qpochPS (expPS c)) = eulerProd := fun c => by
    ext n; rw [coeffU_coeff, ← qpochPSFin_coeff_eq_qpochPS (expPS c) (M := n + 1) (Nat.lt_succ_self n),
      ← qpochPS_one, ← qpochPSFin_coeff_eq_qpochPS (1 : ℚ) (M := n + 1) (Nat.lt_succ_self n)]
    have hmap : PowerSeries.map PowerSeries.constantCoeff (qpochPSFin (expPS c) (n + 1)) = qpochPSFin (1 : ℚ) (n + 1) := by
      unfold qpochPSFin; rw [map_prod]; refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, map_one, map_mul, PowerSeries.map_C, map_pow, PowerSeries.map_X]
      have : PowerSeries.constantCoeff (expPS c) = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff, expPS_coeff]; simp
      rw [this]
    simpa [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hmap
  rw [hq 1, hq (-1), sq]

private lemma coeffU_R_u_odd (a : ℕ) : coeffU (2 * a + 1) (rankGF (expPSUnit 1)) = 0 := by
  ext n
  rw [coeffU_coeff, rankGF, PowerSeries.coeff_mk, map_sum, map_zero]
  have hterm : ∀ p : Nat.Partition n,
      PowerSeries.coeff (2 * a + 1) (((expPSUnit 1 ^ rank p : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) =
      (rank p : ℚ) ^ (2 * a + 1) / ((2 * a + 1).factorial : ℚ) := fun p => by
    rw [expPSUnit_zpow, mul_one, expPS_coeff]
  simp_rw [hterm]
  have hpair : ∑ p : Nat.Partition n, (rank p : ℚ) ^ (2 * a + 1) / ((2 * a + 1).factorial : ℚ) =
      ∑ p : Nat.Partition n, -((rank p : ℚ) ^ (2 * a + 1) / ((2 * a + 1).factorial : ℚ)) := by
    refine Finset.sum_bij (fun p _ => conjugate p) (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => by have := congrArg conjugate h; simpa [conjugate_involutive] using this)
      (fun q _ => ⟨conjugate q, Finset.mem_univ _, conjugate_involutive q⟩) fun p _ => ?_
    rw [rank_conjugate, Int.cast_neg, Odd.neg_pow (by exact ⟨a, rfl⟩), neg_div, neg_neg]
  rw [Finset.sum_neg_distrib] at hpair; linarith

end LeafPGExp

theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_arxiv_2005_01272_R2_H1_R1_H1_R1.H2]
  have hS : ∀ r : ℕ, (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else ∑ d ∈ n.divisors, (d : ℚ) ^ r) = LeafPGExp.sigmaPS r := fun r => by
    ext n; simp [LeafPGExp.sigmaPS, LeafPGExp.sigmaNat]
  have heu : Ring.inverse (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)) = LeafPGExp.eulerProd := by
    have hP : (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)) = LeafPGExp.partGF := by
      ext n; simp [LeafPGExp.partGF_coeff]
    rw [hP]
    have hPu : IsUnit LeafPGExp.partGF :=
      isUnit_iff_exists_inv.2 ⟨LeafPGExp.eulerProd, mul_comm LeafPGExp.eulerProd LeafPGExp.partGF ▸ LeafPGExp.eulerProd_mul_partGF⟩
    calc Ring.inverse LeafPGExp.partGF
        = Ring.inverse LeafPGExp.partGF * (LeafPGExp.partGF * LeafPGExp.eulerProd) := by rw [mul_comm LeafPGExp.partGF LeafPGExp.eulerProd, LeafPGExp.eulerProd_mul_partGF, mul_one]
      _ = (Ring.inverse LeafPGExp.partGF * LeafPGExp.partGF) * LeafPGExp.eulerProd := by ring
      _ = LeafPGExp.eulerProd := by rw [Ring.inverse_mul_cancel _ hPu, one_mul]
  have hqp : ∀ a : PowerSeries ℚ,
      (PowerSeries.mk fun n => PowerSeries.coeff n (∏ j ∈ Finset.range (n + 1), (1 - PowerSeries.C a * PowerSeries.X ^ (j + 1)))) =
      LeafPGExp.qpochPS a := fun a => by
    ext n; rw [PowerSeries.coeff_mk, ← LeafPGExp.qpochPSFin_coeff_eq_qpochPS a (M := n + 1) (Nat.lt_succ_self n)]; rfl
  have hR : (PowerSeries.mk fun n => ∑ p : Nat.Partition n, LeafPGExp.expPS (OMA.S_arxiv_2005_01272.rank p : ℚ)) = LeafPGExp.rankGF (LeafPGExp.expPSUnit 1) := by
    apply PowerSeries.ext; intro n; rw [LeafPGExp.rankGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [LeafPGExp.expPSUnit_zpow, mul_one]
  have hCu : (PowerSeries.mk fun n => ∑ p : Nat.Partition n, LeafPGExp.expPS (OMA.S_arxiv_2005_01272.crank p : ℚ)) + (PowerSeries.C (LeafPGExp.expPS 1) - 1) * PowerSeries.X =
      LeafPGExp.crankGF (LeafPGExp.expPSUnit 1) + (PowerSeries.C (LeafPGExp.expPS 1) - 1) * PowerSeries.X := by
    congr 1; apply PowerSeries.ext; intro n; rw [LeafPGExp.crankGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [LeafPGExp.expPSUnit_zpow, mul_one]
  have hMw : ∀ s : ℚ,
      (PowerSeries.mk fun n => ∑ p : Nat.Partition n, ((OMA.S_arxiv_2005_01272.numOnes p : ℕ) : PowerSeries ℚ) * LeafPGExp.expPS (s * (OMA.S_arxiv_2005_01272.crank p : ℚ))) =
      LeafPGExp.MωGF (LeafPGExp.expPSUnit s) := fun s => by
    apply PowerSeries.ext; intro n; rw [LeafPGExp.MωGF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun p _ => ?_; rw [LeafPGExp.expPSUnit_zpow, mul_comm (s : ℚ), mul_comm]
  have hlam : ∀ a : PowerSeries ℚ,
      (PowerSeries.mk fun n => ∑ m ∈ Finset.Icc 1 n, PowerSeries.coeff n (PowerSeries.C a * PowerSeries.X ^ m *
        (PowerSeries.mk fun k => if m ∣ k then a ^ (k / m) else 0))) = LeafPGExp.lambertPS a := fun a => by
    apply PowerSeries.ext; intro n; rw [LeafPGExp.lambertPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.1 hm).1; omega
    congr 1; congr 1; apply PowerSeries.ext; intro k; rw [LeafPGExp.invOneSubPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg hm0]
  have h1 : LeafPGExp.qpochU * (LeafPGExp.crankGF (LeafPGExp.expPSUnit 1) + (PowerSeries.C (LeafPGExp.expPS 1) - 1) * PowerSeries.X) =
      LeafPGExp.embedQ LeafPGExp.eulerProd := by
    have h := LeafPGExp.crankGF_eq (LeafPGExp.expPSUnit 1)
    rw [LeafPGExp.eulerProd_eq_embedQ_loc] at h; exact h
  have h2 : LeafPGExp.qpochU * (LeafPGExp.MωGF (LeafPGExp.expPSUnit 1) - LeafPGExp.MωGF (LeafPGExp.expPSUnit (-1))) =
      LeafPGExp.embedQ LeafPGExp.eulerProd * (LeafPGExp.lambertPS (LeafPGExp.expPS (-1)) - LeafPGExp.lambertPS (LeafPGExp.expPS 1)) := by
    have h := LeafPGExp.MωGF_sub_inv (LeafPGExp.expPSUnit 1)
    have hinv : (LeafPGExp.expPSUnit 1)⁻¹ = LeafPGExp.expPSUnit (-1) := Units.ext rfl
    rw [hinv, LeafPGExp.eulerProd_eq_embedQ_loc] at h; exact h
  have hDu_eq : ∀ f : PowerSeries (PowerSeries ℚ), (PowerSeries.mk fun n => PowerSeries.mk fun k =>
      ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) (PowerSeries.coeff n f)) = LeafPGExp.derivU f := fun f => by
    apply PowerSeries.ext; intro n; apply PowerSeries.ext; intro k; simp [LeafPGExp.derivU, LeafPGExp.dPS, PowerSeries.coeff_derivative]; ring
  have hcU_eq : ∀ (k : ℕ) (f : PowerSeries (PowerSeries ℚ)),
      (PowerSeries.mk fun n => PowerSeries.coeff k (PowerSeries.coeff n f)) = LeafPGExp.coeffU k f := fun _ _ => rfl
  have hqU_eq : LeafPGExp.qpochPS (LeafPGExp.expPS 1) * LeafPGExp.qpochPS (LeafPGExp.expPS (-1)) = LeafPGExp.qpochU := rfl
  have hemb_eq : ∀ f : PowerSeries ℚ, PowerSeries.map PowerSeries.C f = LeafPGExp.embedQ f := fun _ => rfl
  have hexp : ∀ c : ℚ, (PowerSeries.mk fun k => c ^ k / (k.factorial : ℚ)) = LeafPGExp.expPS c := fun _ => rfl
  simp_rw [hexp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hqp, hqp, hqU_eq, hCu, heu, hemb_eq]; exact h1
  · rw [hqp, hqp, hqU_eq, hMw 1, hMw (-1), heu, hemb_eq, hlam, hlam]; exact h2
  · intro a; rw [hcU_eq, hR]; exact LeafPGExp.coeffU_R_u_odd a
  · rw [hDu_eq, hqp, hqp, hqU_eq, hlam, hlam]; exact LeafPGExp.derivU_qpochU
  · intro k; rw [hcU_eq, hlam, hlam, hS]; exact LeafPGExp.coeffU_lambert_sub k
  · rw [hcU_eq, hqp, hqp, hqU_eq, heu]; exact LeafPGExp.qpochU_coeff0
