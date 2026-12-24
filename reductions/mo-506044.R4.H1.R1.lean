import OMAReductions.R_mo_506044_R4
import Mathlib

/-!
# The sparse fourth moment from an off-diagonal product bound

Credit: @a458312. Source: https://mathoverflow.net/questions/506044
The incidence calculation adapts @xor2k's proof of R2.H2, cited below.
The aim is the linear threshold v-2 ≥ 1024(k-2), leaving H1.

For the sparse range, normalize block sums by the size of one pair star.
H2 bounds the squared error when multiplying two scores and keeping only
the diagonal. It gives a rough global bound and forces a contender to have
a large edge coefficient. Testing H2 against the corresponding unit vector
also bounds the variance on that star. Subtract the projection onto the star,
then absorb the cubic and quartic errors by the rough bound on the residual.
-/

open Finset
namespace LinearSlice

section Mean
variable {ι : Type*} (μ : (ι → ℝ) →ₗ[ℝ] ℝ)

lemma mean_add (x y : ι → ℝ) :
    μ (fun t => x t + y t) = μ x + μ y := μ.map_add x y

lemma mean_scale (a : ℝ) (x : ι → ℝ) :
    μ (fun t => a * x t) = a * μ x := μ.map_smul a x

lemma rough_bound (pos : ∀ h : ι → ℝ, (∀ t, 0 ≤ h t) → 0 ≤ μ h)
    (f d : ι → ℝ) {W H : ℝ} (hw : 0 ≤ W) (hH : H ≤ W)
    (hl : 500 * W ≤ 501 * μ (fun t => f t ^ 2))
    (hd : μ (fun t => d t ^ 2) ≤ H * W + W ^ 2 / 1024)
    (ho : 32 * μ (fun t => (f t * f t - d t) ^ 2) ≤ μ (fun t => f t ^ 2) ^ 2) :
    μ (fun t => f t ^ 4) ≤ 7 / 5 * μ (fun t => f t ^ 2) ^ 2 ∧
    (μ (fun t => f t ^ 2) ^ 2 < μ (fun t => f t ^ 4) →
       2 * μ (fun t => f t ^ 2) ≤ 3 * H) := by
  let G := μ (fun t => f t ^ 2)
  have hn := pos (fun t => f t ^ 2) fun _ => sq_nonneg _
  change 0 ≤ G at hn
  change 500 * W ≤ 501 * G at hl
  have he := pos (fun t => 6 / 5 * d t ^ 2 + 6 * (f t*f t - d t)^2 +
      (-1) * f t ^ 4) (by
    intro t
    nlinarith only [sq_nonneg (5 * f t ^ 2 - 6 * d t)])
  rw [mean_add, mean_add, mean_scale, mean_scale, mean_scale] at he
  have hw2 : W ^ 2 ≤ (501 / 500 * G) ^ 2 :=
    pow_le_pow_left₀ hw (by linarith only [hl]) _
  change _ ≤ G ^ 2 at ho
  change μ (fun t => f t ^ 4) ≤ 7 / 5 * G ^ 2 ∧ (G ^ 2 < _ → 2 * G ≤ 3 * H)
  constructor
  · have hh := mul_le_mul_of_nonneg_right hH hw
    linarith only [he, hd, ho, hw2, hh, sq_nonneg G]
  · intro hm
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right h.le hw
    have hgw := mul_le_mul_of_nonneg_left hl hn
    linarith only [he, hd, ho, hw2, hh, hgw, hm, sq_nonneg G]

lemma orthogonal_part (pos : ∀ h : ι → ℝ, (∀ t, 0 ≤ h t) → 0 ≤ μ h)
    (I f g : ι → ℝ) (hi : ∀ t, I t = 0 ∨ I t = 1) (hm : μ I = 1)
    (a b : ℝ) (ha : μ (fun t => I t * f t) = a)
    (hg : ∀ t, g t = f t - a * I t)
    (hc : 2 * μ (fun t => f t ^ 2) ≤ 3 * b ^ 2)
    (hf : 32 * μ (fun t => I t * (f t - b) ^ 2) ≤ μ (fun t => f t ^ 2))
    (hs : 32 * μ (fun t => I t * (g t - (b-a)) ^ 2) ≤ μ (fun t => g t ^ 2))
    (hu : μ (fun t => g t ^ 4) ≤ 7 / 5 * μ (fun t => g t ^ 2) ^ 2) :
    μ (fun t => f t ^ 4) ≤ μ (fun t => f t ^ 2) ^ 2 := by
  have hz : μ (fun t => I t * g t) = 0 := by
    have he : (fun t => I t * g t) = (fun t => I t * f t + (-a) * I t) := by
      funext t
      rcases hi t with h|h <;> rw [hg, h] <;> ring
    rw [he, mean_add, mean_scale, hm, ha]
    ring
  have hp : μ (fun t => f t ^ 2) = μ (fun t => g t ^ 2) + a ^ 2 := by
    have he : (fun t => f t ^ 2) =
        (fun t => g t ^ 2 + (2*a) * (I t * g t) + a ^ 2 * I t) := by
      funext t
      rw [hg]
      rcases hi t with h|h <;> rw [h] <;> ring
    rw [he, mean_add, mean_add, mean_scale, mean_scale, hm, hz]
    ring
  have hvar (c : ℝ) : μ (fun t => I t * (g t - c)^2) =
      μ (fun t => I t * g t ^ 2) + c ^ 2 := by
    have he : (fun t => I t * (g t - c)^2) =
        (fun t => I t * g t ^ 2 + (-2*c) * (I t * g t) + c ^ 2 * I t) := by
      funext t
      ring
    rw [he, mean_add, mean_add, mean_scale, mean_scale, hm, hz]
    ring
  have he : (fun t => I t * (f t - b)^2) = (fun t => I t * (g t - (b-a))^2) := by
    funext t
    rw [hg]
    rcases hi t with h|h <;> rw [h] <;> ring
  rw [he, hvar, hp] at hf
  rw [hvar] at hs
  rw [hp] at hc ⊢
  have hn := pos (fun t => I t * g t ^ 2) fun t =>
    mul_nonneg (by rcases hi t with h|h <;> simp [h]) (sq_nonneg _)
  have hr : 2 * μ (fun t => g t ^ 2) ≤ 3 * a ^ 2 := by
    nlinarith only [hf, hc, hn, sq_nonneg (4*a - 3*b), sq_nonneg a]
  have h4 := pos (fun t => a^4 * I t + (4*a^3) * (I t * g t) +
      (16*a^2) * (I t * g t ^ 2) + 7/5 * g t ^ 4 + (-1) * f t ^ 4) (by
    intro t
    have hfg : f t = g t + a * I t := by rw [hg]; ring
    rw [hfg]
    rcases hi t with h|h
    · rw [h]
      nlinarith only [sq_nonneg (g t ^ 2)]
    · rw [h]
      nlinarith only [sq_nonneg (5*a*g t - g t^2)])
  rw [mean_add, mean_add, mean_add, mean_add, mean_scale, mean_scale, mean_scale,
      mean_scale, mean_scale, hz, hm] at h4
  have hs' : 32 * μ (fun t => I t * g t ^ 2) ≤ μ (fun t => g t ^ 2) := by
    linarith only [hs, sq_nonneg (b - a)]
  have hn' := pos (fun t => g t ^ 2) fun _ => sq_nonneg _
  linarith only [h4, hu, mul_le_mul_of_nonneg_left hs' (sq_nonneg a),
    mul_le_mul_of_nonneg_right hr hn', mul_nonneg (sq_nonneg a) hn']

end Mean
end LinearSlice

open Finset
namespace LinearSlice

/-- Abstract incidence estimate. The bilinear error also controls the
variance left on a column after orthogonal projection onto it. -/
lemma sharp_of_product {ι κ : Type*} [DecidableEq κ]
    (μ : (ι → ℝ) →ₗ[ℝ] ℝ)
    (pos : ∀ h : ι → ℝ, (∀ t, 0 ≤ h t) → 0 ≤ μ h)
    (E : Finset κ) (ne : E.Nonempty)
    (I : κ → ι → ℝ) (hi : ∀ e t, I e t = 0 ∨ I e t = 1)
    (hm : ∀ e ∈ E, μ (I e) = 1)
    (L : (κ → ℝ) → ι → ℝ) (hL : ∀ x t, L x t = ∑ e ∈ E, I e t * x e)
    (lower : ∀ x : κ → ℝ, 500 * (∑ e ∈ E, x e ^ 2) ≤ 501 * μ (fun t => L x t ^ 2))
    (diag : ∀ (x : κ → ℝ) (H : ℝ), (∀ e ∈ E, x e ^ 2 ≤ H) →
      μ (fun t => L (fun e => x e ^ 2) t ^ 2) ≤
        H * (∑ e ∈ E, x e ^ 2) + (∑ e ∈ E, x e ^ 2)^2 / 1024)
    (prod : ∀ x y, 32 * μ (fun t =>
        (L x t * L y t - L (fun e => x e * y e) t) ^ 2) ≤
      μ (fun t => L x t ^ 2) * μ (fun t => L y t ^ 2)) (w : κ → ℝ) :
    μ (fun t => L w t ^ 4) ≤ μ (fun t => L w t ^ 2) ^ 2 := by
  have rough (x : κ → ℝ) (e : κ) (he : e ∈ E) (hh : ∀ i ∈ E, x i ^ 2 ≤ x e ^ 2) :
      μ (fun t => L x t ^ 4) ≤ 7/5 * μ (fun t => L x t ^ 2) ^ 2 ∧
      (μ (fun t => L x t ^ 2) ^ 2 < μ (fun t => L x t ^ 4) →
       2 * μ (fun t => L x t ^ 2) ≤ 3 * x e ^ 2) := by
    refine rough_bound μ pos (L x) (L (fun i => x i ^ 2))
      (sum_nonneg fun _ _ => sq_nonneg _) (single_le_sum (f := fun i => x i ^ 2)
        (fun _ _ => sq_nonneg _) he) (lower x) (diag x _ hh) ?_
    simpa only [pow_two] using prod x x
  obtain ⟨e, he, hh⟩ := E.exists_max_image (fun i => w i ^ 2) ne
  let δ : κ → ℝ := fun i => if i = e then 1 else 0
  have col (t : ι) : L δ t = I e t := by simp [hL, δ, he, mul_ite]
  have restrict (x : κ → ℝ) :
      32 * μ (fun t => I e t * (L x t - x e)^2) ≤ μ (fun t => L x t ^ 2) := by
    have hδ : (fun t => L δ t ^ 2) = I e := by
      funext t
      rw [col]
      rcases hi e t with h|h <;> simp [h]
    have hprod : (fun t => (L x t * L δ t - L (fun i => x i * δ i) t) ^ 2) =
        (fun t => I e t * (L x t - x e)^2) := by
      funext t
      rw [col, hL (fun i => x i * δ i)]
      simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq' E e, if_pos he]
      rcases hi e t with h|h <;> simp [h]
    have hh' := prod x δ
    rwa [hprod, hδ, hm e he, mul_one] at hh'
  by_contra! h
  let a := μ (fun t => I e t * L w t)
  let y : κ → ℝ := fun i => w i - a * δ i
  have hy : ∀ t, L y t = L w t - a * I e t := by
    intro t
    rw [← col, hL, hL, hL, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [y]
    ring
  obtain ⟨j, hj, hj'⟩ := E.exists_max_image (fun i => y i ^ 2) ne
  have hf := restrict y
  have hye : y e = w e - a := by simp [δ, y]
  rw [hye] at hf
  exact h.not_ge (orthogonal_part μ pos (I e) (L w) (L y) (hi e) (hm e he) a (w e)
    rfl hy ((rough w e he hh).2 h) (restrict w) hf (rough y j hj hj').1)

end LinearSlice

open Finset OMA.S_mo_506044
namespace LinearSlice

-- The second-moment calculation through second_bound is adapted from @xor2k.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/529587bf8e4709df09af8afc91b1d3c47f683c26/proofs/mo-506044.R2.H2.lean (via LTS Wiki)
lemma sum_overlap {ι ι' : Type*} [DecidableEq ι'] (B : Finset ι) (E : Finset ι')
    (I : ι → Finset ι') (hI : ∀ t ∈ B, I t ⊆ E) (g : ι' → ι' → ℝ) :
    (∑ t ∈ B, ∑ e ∈ I t, ∑ f ∈ I t, g e f) =
      ∑ e ∈ E, ∑ f ∈ E, (((B.filter fun t => e ∈ I t ∧ f ∈ I t).card) : ℝ) * g e f := by
  calc
    _ = ∑ t ∈ B, ∑ e ∈ E, ∑ f ∈ E, if e ∈ I t ∧ f ∈ I t then g e f else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_subset (hI t ht) (f := fun e => ∑ f ∈ E,
        if e ∈ I t ∧ f ∈ I t then g e f else 0) (by intro e _ he; simp [he])]
      apply sum_congr rfl
      intro e he
      simp only [he, true_and]
      rw [← sum_filter]
      rw [filter_mem_eq_inter, inter_eq_right.mpr (hI t ht)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      rw [← sum_filter]
      simp

lemma union_star_card {v k : ℕ} (s : Finset (Fin v)) :
    (((univ : Finset (Fin v)).powersetCard k).filter (s ⊆ ·)).card =
      if s.card ≤ k then (v - s.card).choose (k - s.card) else 0 := by
  classical
  split_ifs with h
  · simpa using card_filter_powersetCard_subset s univ k (subset_univ s) h
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    exact h ((card_le_card hs).trans_eq (mem_powersetCard.mp ht).2)

lemma overlap_union {v k : ℕ} {e f : Finset (Fin v)}
    (he : e.card = 2) (hf : f.card = 2) :
    (((((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2).card) : ℝ) = (((univ : Finset (Fin v)).powersetCard k).filter (e ∪ f ⊆ ·)).card := by
  classical
  have h : (((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2) =
      ((univ : Finset (Fin v)).powersetCard k).filter (e ∪ f ⊆ ·) := by
    ext t
    simp [mem_powersetCard, he, hf, union_subset_iff]
  rw [h]

lemma inter_card_lt_two {α : Type*} [DecidableEq α] {e f : Finset α}
    (he : e.card = 2) (hf : f.card = 2) (hne : e ≠ f) : (e ∩ f).card < 2 := by
  by_contra! h
  exact hne ((eq_of_subset_of_card_le inter_subset_left (he ▸ h)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (hf ▸ h)))

lemma overlap_eq {v k : ℕ} (hk : 3 ≤ k)
    {e f : Finset (Fin v)} (he : e.card = 2) (hf : f.card = 2) :
    let N : ℝ := (v-2).choose (k-2)
    let c₃ : ℝ := (v-3).choose (k-3)
    let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    (((((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2).card) : ℝ) =
      (N - 2 * c₃ + c₄) * (if e = f then 1 else 0) +
        (c₃ - c₄) * ((e ∩ f).card : ℝ) + c₄ := by
  classical
  dsimp only
  rw [overlap_union he hf, union_star_card]
  by_cases h : e = f
  · subst f
    simp [he, show 2 ≤ k by omega]
    ring
  have hint := inter_card_lt_two he hf h
  have hu := card_union_add_card_inter e f
  rw [he, hf] at hu
  rcases (show (e ∩ f).card = 0 ∨ (e ∩ f).card = 1 by omega) with hi | hi
  · have hcard : (e ∪ f).card = 4 := by omega
    rw [hcard, hi]
    simp [h]
  · have hcard : (e ∪ f).card = 3 := by omega
    simp [hcard, hi, h, hk]

lemma overlap_bound {v k : ℕ} (hk : 3 ≤ k)
    {e f : Finset (Fin v)} (he : e.card = 2) (hf : f.card = 2) (hne : e ≠ f)
    (h₄ : (if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0) ≤ ((v-3).choose (k-3) : ℝ)) :
    (((((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2).card) : ℝ) ≤ ((v-3).choose (k-3) : ℝ) := by
  have hi := inter_card_lt_two he hf hne
  rw [overlap_eq hk he hf, if_neg hne]
  rcases (show (e ∩ f).card = 0 ∨ (e ∩ f).card = 1 by omega) with hh | hh
  · simpa [hh] using h₄
  · simp [hh]

lemma intersection_form {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (w : Finset α → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, ((e ∩ f).card : ℝ) * (w e * w f)) =
      ∑ x : α, (∑ e ∈ E, if x ∈ e then w e else 0)^2 := by
  symm
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  calc
    _ = ∑ x : α, if x ∈ e ∩ f then w e * w f else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases he : x ∈ e <;> by_cases hf : x ∈ f <;> simp [he, hf]
    _ = _ := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp

lemma sum_diagonal {α : Type*} [DecidableEq α] (E : Finset α)
    (g : α → α → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, if e = f then g e f else 0) = ∑ e ∈ E, g e e := by
  apply sum_congr rfl
  intro e he
  simp [he]

/-- The vertex and constant parts of the pair incidence form are nonnegative. -/
lemma second_bound {v k : ℕ} (hk : 3 ≤ k) (w : Finset (Fin v) → ℝ) :
    let E := (univ : Finset (Fin v)).powersetCard 2
    let N : ℝ := (v-2).choose (k-2)
    let c₃ : ℝ := (v-3).choose (k-3)
    let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    c₄ ≤ c₃ →
    (N - 2*c₃) * (∑ e ∈ E, w e ^ 2) ≤ moment k 2 w := by
  classical
  dsimp only
  intro h₄
  let E := (univ : Finset (Fin v)).powersetCard 2
  let N : ℝ := (v-2).choose (k-2)
  let c₃ : ℝ := (v-3).choose (k-3)
  let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
  have hI (t : Finset (Fin v)) (_ : t ∈ (univ : Finset (Fin v)).powersetCard k) : t.powersetCard 2 ⊆ E :=
    powersetCard_mono (subset_univ _)
  have hc (e : Finset (Fin v)) (he : e ∈ E) : e.card = 2 :=
    (mem_powersetCard.mp he).2
  change (N - 2*c₃) * (∑ e ∈ E, w e ^ 2) ≤ ∑ t ∈ (univ : Finset (Fin v)).powersetCard k, (∑ e ∈ t.powersetCard 2, w e)^2
  simp only [pow_two, sum_mul_sum] at ⊢
  rw [sum_overlap ((univ : Finset (Fin v)).powersetCard k) E (fun t : Finset (Fin v) => t.powersetCard 2) hI (fun i j => w i * w j)]
  have hform :
      (∑ e ∈ E, ∑ f ∈ E, (((((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2).card) : ℝ) * (w e * w f)) =
        (N - 2*c₃ + c₄) * (∑ e ∈ E, w e * w e) +
          (c₃-c₄) * (∑ x : Fin v, (∑ e ∈ E, if x ∈ e then w e else 0)^2) +
          c₄ * (∑ e ∈ E, w e)^2 := by
    calc
      _ = ∑ e ∈ E, ∑ f ∈ E,
          ((N - 2*c₃ + c₄) * (if e = f then 1 else 0) +
            (c₃-c₄) * ((e ∩ f).card : ℝ) + c₄) * (w e * w f) := by
        apply sum_congr rfl
        intro e he
        apply sum_congr rfl
        intro f hf
        rw [overlap_eq hk (hc e he) (hc f hf)]
      _ = _ := by
        simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
        rw [intersection_form]
        simp only [ite_mul, one_mul, zero_mul, sum_diagonal, pow_two, sum_mul_sum]
        simp only [mul_sum]
  rw [hform]
  have hc₄ : 0 ≤ c₄ := by dsimp [c₄]; split <;> positivity
  have hS : 0 ≤ ∑ e ∈ E, w e * w e := sum_nonneg fun e _ => mul_self_nonneg (w e)
  have hV : 0 ≤ ∑ x : Fin v, (∑ e ∈ E, if x ∈ e then w e else 0)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  change c₄ ≤ c₃ at h₄
  nlinarith only [mul_nonneg hc₄ hS, mul_nonneg (sub_nonneg.mpr h₄) hV,
    mul_nonneg hc₄ (sq_nonneg (∑ e ∈ E, w e))]


lemma diag_bound {v k : ℕ} (hk : 3 ≤ k) (w : Finset (Fin v) → ℝ) (H : ℝ)
    (hh : ∀ e ∈ (univ : Finset (Fin v)).powersetCard 2, w e ^ 2 ≤ H) :
    let E := (univ : Finset (Fin v)).powersetCard 2
    let N : ℝ := (v-2).choose (k-2)
    let c₃ : ℝ := (v-3).choose (k-3)
    let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    c₄ ≤ c₃ →
    moment k 2 (fun i => w i ^ 2) ≤ N * H * (∑ e ∈ E, w e ^ 2) + c₃ * (∑ e ∈ E, w e ^ 2)^2 := by
  classical
  intro E N c₃ c₄ h₄
  let B := (univ : Finset (Fin v)).powersetCard k
  let J := fun t : Finset (Fin v) => t.powersetCard 2
  let K := fun e f => (((B.filter fun t => e ∈ J t ∧ f ∈ J t).card) : ℝ)
  have he (t : Finset (Fin v)) (_ : t ∈ B) : J t ⊆ E := powersetCard_mono (subset_univ _)
  have hc : ∀ e ∈ E, e.card = 2 := fun _ h => (mem_powersetCard.mp h).2
  change (∑ t ∈ B, (∑ e ∈ J t, w e ^ 2) ^ 2) ≤ _
  simp only [sq (∑ _ ∈ _, _), sum_mul_sum]
  rw [sum_overlap B E J he]
  calc
    _ ≤ ∑ e ∈ E, ∑ f ∈ E, ((if e = f then N * H * w e ^ 2 else 0) +
        c₃ * (w e ^ 2 * w f ^ 2)) := by
      refine sum_le_sum fun e he' => sum_le_sum fun f hf => ?_
      by_cases h : e = f
      · subst f
        have hK : K e e = N := by
          simp only [K, and_self, B, J]
          have heq : (((univ : Finset (Fin v)).powersetCard k).filter
              fun t => e ∈ t.powersetCard 2) =
              (((univ : Finset (Fin v)).powersetCard k).filter (e ⊆ ·)) := by
            ext t; simp [hc e he']
          rw [heq, McKayPrior.cardinal_star e (hc e he') (by omega)]
        change K e e * _ ≤ _
        rw [hK, if_pos rfl]
        have hn : 0 ≤ N := by dsimp [N]; positivity
        have ht : 0 ≤ c₃ := by dsimp [c₃]; positivity
        nlinarith only [mul_le_mul_of_nonneg_left (hh e he') (mul_nonneg hn (sq_nonneg (w e))),
          mul_nonneg ht (mul_nonneg (sq_nonneg (w e)) (sq_nonneg (w e)))]
      · rw [if_neg h, zero_add]
        exact mul_le_mul_of_nonneg_right (overlap_bound hk (hc e he') (hc f hf) h h₄) (by positivity)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      congr 1
      simp [sum_ite_eq, mul_sum]

end LinearSlice

namespace OMA.R_mo_506044_R4_H1_R1

open Finset OMA.S_mo_506044 LinearSlice

/-- Only the part with a bounded vertex-to-block size ratio remains. -/
def H1 : Prop := ∀ v k : ℕ, 3 ≤ k → 2*k < v → v - 2 < 1024 * (k - 2) →
    ∃ (A : Finset (Fin v)) (u t z : ℝ),
      let w := fun e : Finset (Fin v) => if e ⊆ A then u else if Disjoint e A then z else t
      0 < moment k 2 w ∧ IsLeast (admissible v k) (moment k 4 w / moment k 2 w ^ 2)

/-- The mixed products of distinct edges are small in the second moment.
The block sum is normalized so every pair indicator has squared norm one. -/
def H2 : Prop := ∀ v k : ℕ, 3 ≤ k → k ≤ v → 1024 * (k - 2) ≤ v - 2 →
    ∀ x y : Finset (Fin v) → ℝ,
      let N : ℝ := (v-2).choose (k-2)
      let L := fun (w : Finset (Fin v) → ℝ) (t : Finset (Fin v)) =>
        ∑ e ∈ t.powersetCard 2, w e
      32 * ((∑ t ∈ (univ : Finset (Fin v)).powersetCard k,
        (L x t * L y t - L (fun e => x e * y e) t)^2) / N) ≤
          (moment k 2 x / N) * (moment k 2 y / N)

lemma sparse_count {v k : ℕ} (hk : 3 ≤ k) (hs : 1024 * (k - 2) ≤ v - 2) :
    let N : ℝ := (v-2).choose (k-2)
    let c₃ : ℝ := (v-3).choose (k-3)
    let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    1024 * c₃ ≤ N ∧ c₄ ≤ c₃ := by
  intro N c₃ c₄
  have he : (((v-2 : ℕ) : ℝ)) * c₃ = N * ((k-2 : ℕ) : ℝ) := by
    dsimp only [N, c₃]
    exact_mod_cast (show (v-2) * (v-3).choose (k-3) = (v-2).choose (k-2) * (k-2) by
      simpa only [show v-3+1=v-2 by omega, show k-3+1=k-2 by omega]
        using Nat.add_one_mul_choose_eq (v-3) (k-3))
  have hc : 0 ≤ c₃ := by dsimp [c₃]; positivity
  constructor
  · have hp : (0 : ℝ) < ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-2 by omega)
    have ht : 1024 * ((k-2 : ℕ) : ℝ) ≤ ((v-2 : ℕ) : ℝ) := by exact_mod_cast hs
    apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [he, mul_le_mul_of_nonneg_right ht hc]
  · by_cases h : 4 ≤ k
    · simp only [c₄, c₃, if_pos h, ← show v-4+1=v-3 by omega, ← show k-4+1=k-3 by omega,
        Nat.choose_succ_succ', Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)
    · simpa only [c₄, if_neg h] using hc

theorem single_edge_bound (mix : H2) {v k : ℕ} (hk : 3 ≤ k) (hv : k ≤ v)
    (hs : 1024 * (k - 2) ≤ v - 2) :
    (1 / ((v-2).choose (k-2) : ℝ)) ∈ admissible v k := by
  classical
  let B := (univ : Finset (Fin v)).powersetCard k
  let E := (univ : Finset (Fin v)).powersetCard 2
  let N : ℝ := (v-2).choose (k-2)
  let c : ℝ := (v-3).choose (k-3)
  have hp : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)
  let μ : (Finset (Fin v) → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => (∑ t ∈ B, f t) / N
    map_add' := by intro f g; simp [sum_add_distrib, add_div]
    map_smul' := by intro a f; simp [← mul_sum, mul_div_assoc] }
  have hm (f : Finset (Fin v) → ℝ) : μ f = (∑ t ∈ B, f t) / N := rfl
  have pos : ∀ h : Finset (Fin v) → ℝ, (∀ t, 0 ≤ h t) → 0 ≤ μ h :=
    fun h hh => div_nonneg (sum_nonneg fun t _ => hh t) hp.le
  let I := fun (e t : Finset (Fin v)) => if e ⊆ t then (1:ℝ) else 0
  let L := fun (x : Finset (Fin v) → ℝ) (t : Finset (Fin v)) => ∑ e ∈ t.powersetCard 2, x e
  have nonempty : E.Nonempty := by
    rw [← card_pos, show E = (univ : Finset (Fin v)).powersetCard 2 from rfl, card_powersetCard,
      card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  have col (e : Finset (Fin v)) (he : e ∈ E) : μ (I e) = 1 := by
    have hc : e.card = 2 := (mem_powersetCard.mp he).2
    rw [hm]
    simp only [I, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, B,
      McKayPrior.cardinal_star e hc (show 2 ≤ k by omega)]
    exact div_self hp.ne'
  have score (x : Finset (Fin v) → ℝ) (t : Finset (Fin v)) :
      L x t = ∑ e ∈ E, I e t * x e := by
    have ht : E.filter (· ⊆ t) = t.powersetCard 2 := by ext; simp [E, and_comm]
    simp only [I, ite_mul, one_mul, zero_mul, ← sum_filter, ht, L]
  obtain ⟨hc, h₄⟩ := sparse_count hk hs
  change 1024 * c ≤ N at hc
  have lower (x : Finset (Fin v) → ℝ) :
      500 * (∑ e ∈ E, x e ^ 2) ≤ 501 * μ (fun t => L x t ^ 2) := by
    change _ ≤ 501 * (moment k 2 x / N)
    rw [← mul_div_assoc, le_div_iff₀ hp]
    have h := second_bound hk x h₄
    change (N - 2*c) * (∑ e ∈ E, x e ^ 2) ≤ moment k 2 x at h
    have hw : 0 ≤ ∑ e ∈ E, x e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hn : 0 ≤ c := by dsimp [c]; positivity
    linarith only [h, mul_le_mul_of_nonneg_right hc hw, mul_nonneg hn hw]
  have diag (x : Finset (Fin v) → ℝ) (H : ℝ) (hh : ∀ e ∈ E, x e ^ 2 ≤ H) :
      μ (fun t => L (fun e => x e ^ 2) t ^ 2) ≤
        H * (∑ e ∈ E, x e ^ 2) + (∑ e ∈ E, x e ^ 2)^2 / 1024 := by
    change moment k 2 (fun e => x e ^ 2) / N ≤ _
    rw [div_le_iff₀ hp]
    have h := diag_bound hk x H hh h₄
    change _ ≤ N * H * (∑ e ∈ E, x e ^ 2) + c * (∑ e ∈ E, x e ^ 2)^2 at h
    linarith only [h, mul_le_mul_of_nonneg_right hc (sq_nonneg (∑ e ∈ E, x e ^ 2))]
  intro w
  have h := sharp_of_product μ pos E nonempty I (by intro e t; dsimp only [I]; split <;> simp)
    col L score lower diag (mix v k hk hv hs) w
  change moment k 4 w / N ≤ (moment k 2 w / N) ^ 2 at h
  change moment k 4 w ≤ 1 / N * moment k 2 w ^ 2
  field_simp at h ⊢
  exact h

theorem main : H1 → H2 → OMA.R_mo_506044_R4.H1 := by
  intro small mix v k hk hv
  by_cases hs : v - 2 < 1024 * (k - 2)
  · exact small v k hk hv hs
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin v))) (n := 2) (by simp; omega)
  have hh : 2 ≤ k := by omega
  have hp : 0 < moment k 2 (twoClass A 0 0) := by
    rw [McKayPrior.single_moment A ha hh 2 (by decide)]
    exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)
  refine ⟨A, 1, 0, 0, hp, McKayPrior.achieve (w := twoClass A 0 0)
    (single_edge_bound mix hk (by omega : k ≤ v) (le_of_not_gt hs)) hp ?_⟩
  rw [McKayPrior.single_moment A ha hh 2 (by decide),
    McKayPrior.single_moment A ha hh 4 (by decide)]
  rw [McKayPrior.single_moment A ha hh 2 (by decide)] at hp
  field_simp
  exact le_rfl

end OMA.R_mo_506044_R4_H1_R1
