import OMAReductions.R_mo_506044_R3
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Transfer for two-class pair scores

For Brendan McKay's proposed family in https://mathoverflow.net/questions/506044,
we prove the complementary-slice step of @balacccpbule-ux's reduction R3.
Replacing a set by its complement preserves the family with three free weights.
Normalization requires extra work for a pure cut. In that case, assuming every
normalized choice does worse forces stationarity under constant shifts. The
stationarity identity bounds the ratio by that of a single edge.
-/

namespace SliceTransfer

open OMA.S_mo_506044
open Finset

variable {v k : ℕ}

noncomputable def tri (A : Finset (Fin v)) (a b c : ℝ) (e : Finset (Fin v)) : ℝ :=
  if e ⊆ A then a else if e ⊆ Aᶜ then c else b

noncomputable def score (w : Finset (Fin v) → ℝ) (s : Finset (Fin v)) :=
  ∑ e ∈ s.powersetCard 2, w e

lemma tri_one (A : Finset (Fin v)) (b c : ℝ) : tri A 1 b c = twoClass A b c := by
  funext e
  simp [tri, twoClass, subset_compl_iff_disjoint_right]

lemma sides (s A : Finset (Fin v)) :
    ((s ∩ A).card : ℝ) + ((s ∩ Aᶜ).card : ℝ) = s.card := by
  have h : s ∩ Aᶜ = s \ A := by ext; simp
  rw [h, ← Nat.cast_add, card_inter_add_card_sdiff]

lemma twice (n : ℕ) : 2 * (n.choose 2 : ℝ) = n * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ i =>
    have h : (i+1).choose 2 * 2 = (i+1) * i := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd, Nat.add_sub_cancel]
    have g := congrArg (fun j : ℕ => (j : ℝ)) h
    push_cast at g ⊢
    linarith

lemma separated {A e : Finset (Fin v)} (he : e.card = 2) (h : e ⊆ A) : ¬ e ⊆ Aᶜ := by
  intro hc
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < e.card)
  exact (mem_compl.mp (hc hi)) (h hi)

lemma inside (s A : Finset (Fin v)) (a : ℝ) :
    (∑ e ∈ s.powersetCard 2, if e ⊆ A then a else 0) =
      ((s ∩ A).card.choose 2 : ℝ) * a := by
  have h : (s.powersetCard 2).filter (· ⊆ A) = (s ∩ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  rw [← sum_filter, h, sum_const, nsmul_eq_mul, card_powersetCard]

noncomputable def Q (a b c x y : ℝ) := a*x*(x-1) + 2*b*x*y + c*y*(y-1)

lemma count_score (s A : Finset (Fin v)) (a b c : ℝ) :
    2 * score (tri A a b c) s = Q a b c (s ∩ A).card (s ∩ Aᶜ).card := by
  have h : score (tri A a b c) s = ∑ e ∈ s.powersetCard 2,
      (b + (if e ⊆ A then a-b else 0) + (if e ⊆ Aᶜ then c-b else 0)) := by
    apply sum_congr rfl
    intro e he
    by_cases ha : e ⊆ A
    · simp [tri, ha, separated (mem_powersetCard.mp he).2 ha]
    · by_cases hc : e ⊆ Aᶜ <;> simp [tri, ha, hc]
  rw [h, sum_add_distrib, sum_add_distrib, inside, inside, sum_const,
    nsmul_eq_mul, card_powersetCard]
  simp only [mul_add, ← mul_assoc, twice, ← sides s A, Q]
  ring

/-- Reflect the two intersection counts. Absorb linear and constant terms
using the fixed total x+y=t. -/
lemma reflect (a b c m n t : ℝ) (ht : 2 ≤ t) :
    ∃ r s u : ℝ, ∀ x y : ℝ, x+y=t → Q r s u x y = Q a b c (m-x) (n-y) := by
  let d := Q a b c m n / t / (t-1)
  let i := (a*(m-1) + b*n) / (t-1)
  let j := (c*(n-1) + b*m) / (t-1)
  refine ⟨a+d-2*i, b+d-i-j, c+d-2*j, ?_⟩
  intro x y he
  have hd : d*t*(t-1) = Q a b c m n := by
    have ht0 : 0 < t := by linarith
    have ht1 : 0 < t-1 := by linarith
    dsimp [d]
    field_simp
  have hi : i*(t-1) = a*(m-1) + b*n := div_mul_cancel₀ _ (by linarith)
  have hj : j*(t-1) = c*(n-1) + b*m := div_mul_cancel₀ _ (by linarith)
  subst t
  unfold Q at *
  linear_combination hd - 2*x*hi - 2*y*hj

lemma transfer (hk : 2 ≤ k) (hv : k ≤ v) (A : Finset (Fin v)) (a b : ℝ) :
    ∃ r s u : ℝ, ∀ p : ℕ, moment k p (tri A r s u) = moment (v-k) p (twoClass A a b) := by
  obtain ⟨r,s,u,h⟩ := reflect 1 a b A.card Aᶜ.card k (by exact_mod_cast hk)
  refine ⟨r,s,u, fun p => ?_⟩
  rw [← tri_one]
  unfold moment
  apply sum_nbij' (fun W => Wᶜ) (fun W => Wᶜ)
  · intro W hW
    simp [card_compl, (mem_powersetCard.mp hW).2]
  · intro W hW
    simp [card_compl, (mem_powersetCard.mp hW).2, Nat.sub_sub_self hv]
  · simp
  · simp
  intro W hW
  have hw := (mem_powersetCard.mp hW).2
  have hc (B : Finset (Fin v)) :
      (B.card : ℝ) - (W ∩ B).card = (Wᶜ ∩ B).card := by
    rw [inter_comm W, inter_comm Wᶜ]
    linarith [sides B W]
  have e := h (W ∩ A).card (W ∩ Aᶜ).card (by rw [sides, hw])
  rw [hc, hc, ← count_score, ← count_score] at e
  exact congrArg (fun z : ℝ => z ^ p) (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) e)

lemma scale (w z : Finset (Fin v) → ℝ) (a : ℝ)
    (h : ∀ e : Finset (Fin v), e.card = 2 → w e = a * z e) (k p : ℕ) :
    moment k p w = a^p * moment k p z := by
  unfold moment
  rw [mul_sum]
  apply sum_congr rfl
  intro W _
  rw [← mul_pow, mul_sum]
  congr 1
  exact sum_congr rfl fun e he => h e (mem_powersetCard.mp he).2

lemma normalized (A : Finset (Fin v)) (a b c : ℝ) (h : a ≠ 0 ∨ c ≠ 0) :
    ∃ (B : Finset (Fin v)) (x y t : ℝ), t ≠ 0 ∧
      ∀ e : Finset (Fin v), e.card = 2 → tri A a b c e = t * twoClass B x y e := by
  rcases h with ha | hc
  · refine ⟨A, b/a, c/a, a, ha, ?_⟩
    intro e he
    rw [← tri_one]
    simp only [tri]
    split_ifs <;> field_simp
  · refine ⟨Aᶜ, b/c, a/c, c, hc, ?_⟩
    intro e he
    rw [← tri_one]
    simp only [tri, compl_compl]
    by_cases hA : e ⊆ A
    · simp [hA, separated he hA]
      field_simp
    · by_cases hB : e ⊆ Aᶜ <;> simp [hA, hB]
      field_simp

lemma zero_four (w : Finset (Fin v) → ℝ) (h : ¬0 < moment k 2 w) :
    moment k 4 w = 0 := by
  unfold moment at *
  apply sum_eq_zero
  intro W hW
  have he := single_le_sum (f := fun S : Finset (Fin v) => (score w S)^2)
    (fun S _ => sq_nonneg _) hW
  have he' : score w W ^ 2 ≤ 0 := he.trans (le_of_not_gt h)
  change score w W ^ 4 = 0
  nlinarith [sq_nonneg (score w W), pow_nonneg (sq_nonneg (score w W)) 2,
    mul_nonpos_of_nonpos_of_nonneg he' (sq_nonneg (score w W))]

lemma strict_transfer (C : ℝ)
    (h : ∀ (B : Finset (Fin v)) (x y : ℝ), 0 < moment k 2 (twoClass B x y) →
      moment k 4 (twoClass B x y) < C * moment k 2 (twoClass B x y)^2)
    (A : Finset (Fin v)) (a b c : ℝ) (ha : a ≠ 0 ∨ c ≠ 0)
    (hp : 0 < moment k 2 (tri A a b c)) :
    moment k 4 (tri A a b c) < C * moment k 2 (tri A a b c)^2 := by
  obtain ⟨B,x,y,t,ht,he⟩ := normalized A a b c ha
  rw [scale _ _ _ he k 2] at hp
  have hb := h B x y (pos_of_mul_pos_right hp (sq_nonneg t))
  rw [scale _ _ _ he k 4, scale _ _ _ he k 2]
  exact (mul_lt_mul_of_pos_left hb (by positivity : 0 < t^4)).trans_eq (by ring)

lemma deriv_shift (A : Finset (Fin v)) (k p : ℕ) :
    HasDerivAt (fun t => moment k p (tri A t (1+t) t))
      (p * (k.choose 2 : ℝ) * moment k (p-1) (tri A 0 1 0)) 0 := by
  unfold moment
  rw [mul_sum]
  refine HasDerivAt.fun_sum (A := fun W t => score (tri A t (1+t) t) W ^ p) ?_
  intro W hW
  have e : (fun t : ℝ => score (tri A t (1+t) t) W ^ p) =
      fun t => (score (tri A 0 1 0) W + k.choose 2 * t)^p := by
    funext t
    have eh (f : Finset (Fin v)) : tri A t (1+t) t f = tri A 0 1 0 f + t := by
      simp only [tri]; split_ifs <;> ring
    simp [score, eh, sum_add_distrib, card_powersetCard, (mem_powersetCard.mp hW).2]
  rw [e]
  have hh := (((hasDerivAt_id' (0 : ℝ)).const_mul (k.choose 2 : ℝ)).const_add
    (score (tri A 0 1 0) W)).pow p
  simpa [score, mul_comm, mul_assoc, mul_left_comm] using! hh

/-- Differentiate the difference of the two sides of the moment inequality.
A constant edge shift increments every score by the same positive multiple. -/
lemma stationary (A : Finset (Fin v)) (hk : 2 ≤ k) (C : ℝ)
    (he : moment k 4 (tri A 0 1 0) = C * moment k 2 (tri A 0 1 0)^2)
    (hl : ∀ t : ℝ, moment k 4 (tri A t (1+t) t) ≤ C * moment k 2 (tri A t (1+t) t)^2) :
    moment k 3 (tri A 0 1 0) = C * moment k 2 (tri A 0 1 0) * moment k 1 (tri A 0 1 0) := by
  have hmax : IsLocalMax (fun t => moment k 4 (tri A t (1+t) t) -
      C * moment k 2 (tri A t (1+t) t)^2) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [add_zero, he, sub_self] using (sub_nonpos.mpr (hl t))
  have h := hmax.hasDerivAt_eq_zero ((deriv_shift A k 4).sub
    (((deriv_shift A k 2).pow 2).const_mul C))
  norm_num at h
  apply mul_left_cancel₀ (show (k.choose 2 : ℝ) ≠ 0 by exact_mod_cast (Nat.choose_pos hk).ne')
  linear_combination h / 4

lemma edge_count (e : Finset (Fin v)) (he : e.card = 2) (hk : 2 ≤ k) :
    (∑ W ∈ (univ : Finset (Fin v)).powersetCard k, if e ⊆ W then (1 : ℝ) else 0) =
      ((v-2).choose (k-2) : ℝ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    card_filter_powersetCard_subset e univ k (subset_univ _) (by omega), he,
    card_univ, Fintype.card_fin]

lemma single_edge (e : Finset (Fin v)) (he : e.card = 2) (hk : 2 ≤ k)
    (p : ℕ) (hp : p ≠ 0) :
    moment k p (twoClass e 0 0) = ((v-2).choose (k-2) : ℝ) := by
  rw [← edge_count e he hk]
  apply sum_congr rfl
  intro W _
  have h : ∑ f ∈ W.powersetCard 2, twoClass e 0 0 f =
      ∑ f ∈ W.powersetCard 2, if e = f then (1 : ℝ) else 0 := by
    apply sum_congr rfl
    intro f hf
    have hh := (mem_powersetCard.mp hf).2
    have hiff : f ⊆ e ↔ e = f := ⟨fun h => (eq_of_subset_of_card_le h (by omega)).symm,
      fun h => h ▸ Subset.rfl⟩
    simp [twoClass, hiff]
  rw [h]
  simp [sum_ite_eq, mem_powersetCard, he, ite_pow, zero_pow hp]

lemma total_score (w : Finset (Fin v) → ℝ) (hk : 2 ≤ k) :
    moment k 1 w = ((v-2).choose (k-2) : ℝ) * score w univ := by
  have h (W : Finset (Fin v)) : score w W =
      ∑ e ∈ (univ : Finset (Fin v)).powersetCard 2, (if e ⊆ W then (1 : ℝ) else 0) * w e := by
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
    have hset : ((univ : Finset (Fin v)).powersetCard 2).filter (· ⊆ W) = W.powersetCard 2 := by
      ext; simp [and_comm]
    rw [hset]; rfl
  change (∑ W ∈ (univ : Finset (Fin v)).powersetCard k, (score w W)^1) = _
  simp only [pow_one]
  conv_rhs => unfold score
  simp_rw [h]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro e he
  rw [← sum_mul, edge_count e (mem_powersetCard.mp he).2 hk]

/-- For the unweighted cut, every score is between zero and the total T.
Thus M₃ ≤ T M₂. Since M₁ counts each edge equally often, stationarity
implies C is at most the reciprocal of this multiplicity. -/
lemma cut_bound (A : Finset (Fin v)) (hk : 2 ≤ k) (C : ℝ)
    (hp : 0 < moment k 2 (tri A 0 1 0))
    (hst : moment k 3 (tri A 0 1 0) =
      C * moment k 2 (tri A 0 1 0) * moment k 1 (tri A 0 1 0)) :
    C * ((v-2).choose (k-2) : ℝ) ≤ 1 := by
  let w := tri A 0 1 0
  have hn (e : Finset (Fin v)) : 0 ≤ w e := by
    simp only [w, tri]
    split_ifs <;> norm_num
  have hW (W : Finset (Fin v)) : score w W ≤ score w univ := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro e he
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp he).2⟩
    · exact fun e _ _ => hn e
  have hpos : 0 < score w univ := by
    by_contra! h
    have he (W : Finset (Fin v)) : score w W = 0 :=
      le_antisymm ((hW W).trans h) (sum_nonneg fun e _ => hn e)
    change 0 < ∑ W ∈ (univ : Finset (Fin v)).powersetCard k, score w W ^ 2 at hp
    simp [he] at hp
  have hu : moment k 3 w ≤ score w univ * moment k 2 w := by
    unfold moment
    rw [mul_sum]
    apply sum_le_sum
    intro W _
    change score w W ^ 3 ≤ score w univ * score w W ^ 2
    exact (show score w W ^ 3 = score w W * score w W ^ 2 by ring).le.trans
      (mul_le_mul_of_nonneg_right (hW W) (sq_nonneg _))
  change moment k 3 w = C * moment k 2 w * moment k 1 w at hst
  rw [hst, total_score w hk] at hu
  apply le_of_mul_le_mul_right _ (mul_pos hp hpos)
  change C * _ * (moment k 2 w * score w univ) ≤ 1 * (moment k 2 w * score w univ)
  linarith only [hu]

lemma better_than_edge (hk : 2 ≤ k) (hv : k ≤ v) (C : ℝ)
    (h : ∀ (B : Finset (Fin v)) (x y : ℝ), 0 < moment k 2 (twoClass B x y) →
      moment k 4 (twoClass B x y) < C * moment k 2 (twoClass B x y)^2) :
    1 < C * ((v-2).choose (k-2) : ℝ) := by
  obtain ⟨e, hem⟩ := card_pos.mp (show 0 < ((univ : Finset (Fin v)).powersetCard 2).card by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega))
  have he := (mem_powersetCard.mp hem).2
  have hn : 0 < ((v-2).choose (k-2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k-2 ≤ v-2)
  have hm := h e 0 0 (by rwa [single_edge e he hk 2 (by decide)])
  rw [single_edge e he hk 4 (by decide), single_edge e he hk 2 (by decide)] at hm
  apply lt_of_mul_lt_mul_right _ hn.le
  linarith only [hm]

/-- A positive-energy three-weight score cannot beat every normalized score. -/
lemma no_gap (A : Finset (Fin v)) (hk : 2 ≤ k) (hv : k ≤ v) (C : ℝ)
    (h : ∀ (B : Finset (Fin v)) (x y : ℝ), 0 < moment k 2 (twoClass B x y) →
      moment k 4 (twoClass B x y) < C * moment k 2 (twoClass B x y)^2)
    (r s u : ℝ) (hp : 0 < moment k 2 (tri A r s u))
    (he : moment k 4 (tri A r s u) = C * moment k 2 (tri A r s u)^2) : False := by
  by_cases ha : r ≠ 0 ∨ u ≠ 0
  · exact (strict_transfer C h A r s u ha hp).ne he
  push Not at ha
  obtain ⟨rfl, rfl⟩ := ha
  have hs (e : Finset (Fin v)) (_ : e.card = 2) :
      tri A 0 s 0 e = s * tri A 0 1 0 e := by
    simp only [tri]; split_ifs <;> ring
  rw [scale _ _ _ hs k 2] at hp
  have hp' := pos_of_mul_pos_right hp (sq_nonneg s)
  have hs' : s ≠ 0 := by intro hz; simp [hz] at hp
  rw [scale _ _ _ hs k 4, scale _ _ _ hs k 2] at he
  have he' : moment k 4 (tri A 0 1 0) = C * moment k 2 (tri A 0 1 0)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hs')
    exact he.trans (by ring)
  apply (better_than_edge hk hv C h).not_ge
  apply cut_bound A hk C hp'
  apply stationary A hk C he'
  intro t
  by_cases ht : t = 0
  · simpa [ht] using he'.le
  by_cases hpos : 0 < moment k 2 (tri A t (1+t) t)
  · exact (strict_transfer C h A _ _ _ (.inl ht) hpos).le
  · have hzero : moment k 2 (tri A t (1+t) t) = 0 :=
      le_antisymm (le_of_not_gt hpos) (sum_nonneg fun _ _ => sq_nonneg _)
    rw [zero_four _ hpos, hzero]
    simp

end SliceTransfer

open SliceTransfer OMA.S_mo_506044

theorem OMA.solution : OMA.R_mo_506044_R3.H2 := by
  intro v k hsmall hlt hv A a b hp
  have hk : 2 ≤ k := by omega
  obtain ⟨r,s,u,hm⟩ := transfer hk hv A a b
  let C := moment (v-k) 4 (twoClass A a b) / moment (v-k) 2 (twoClass A a b)^2
  by_contra! hn
  apply no_gap A hk hv C _ r s u (by rwa [hm])
  · rw [hm, hm]
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')).symm
  · intro B x y hx
    exact (div_lt_iff₀ (sq_pos_of_pos hx)).mp (hn B x y hx)

