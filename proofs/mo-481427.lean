import OMAStatements.S_mo_481427
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Disproof of Jafari's Theorem 2.3 rectangle reduction on the bidisc (MathOverflow 481427)

We construct a finite positive Borel measure `μ` supported on the open bidisc `𝔻²` that satisfies
Chang's full open-set Carleson measure condition `μ(S(V)) ≤ C |V|` for all open subsets `V ⊆ 𝕋²`,
together with a sequence of connected open sets `V_k ⊆ 𝕋²` with `|V_k| → 0` and
`μ(S(V_k)) > (1 / 2) |V_k|` for every `k`, while `μ(S(R_j)) / |R_j| → 0` along every sequence of
product arc rectangles `R_j = I_{1,j} × I_{2,j} ⊆ 𝕋²` with `|R_j| → 0`.

The construction places extremal-subfamily normalized Carleson dyadic quilts inside pairwise
disjoint boundary squares `B_k ⊂ (0, 1/4)²`:
1. Iterating the two-scale dyadic quilt step produces finite families `Q_m` of dyadic rectangles in
   `[0, 1)²` with total area `1`, dyadic packing constant `1`, and union area `α_m ≤ 4 / (m + 4)`.
2. Every open rectangle `J₁ × J₂` admits packing bound `≤ 16 |J₁| |J₂|` for each `Q_m`.
3. Passing to a nonempty subfamily `G_k ⊆ Q_{4(k+1)}` maximizing total area over union area at
   ratio `M_k > k + 1` gives `∑_{R ∈ G_k} |R| / M_k = |⋃ G_k|` and `∑_{R ∈ H} |R| / M_k ≤ |⋃ H|`
   for all `H ⊆ G_k`.
4. The iterated one-dimensional Hardy–Littlewood maximal operator is bounded on `L²(ℝ²)`, which
   upgrades the subfamily subadditivity to Chang's uniform Carleson bound over all open `V ⊆ 𝕋²`,
   while thin open spine-and-stem neighborhoods of `⋃ G_k` produce connected open witnesses `V_k`
   and the `16 / (k + 1)` rectangle decay forces `μ(S(R_j)) / |R_j| → 0` as `|R_j| → 0`.
-/

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace Mathoverflow481427

/-! ### Section 1: Carleson dyadic quilts -/

private structure DRect where
  k₁ : ℕ
  a₁ : ℕ
  k₂ : ℕ
  a₂ : ℕ
  deriving DecidableEq

private def DRect.wf (R : DRect) : Prop :=
  R.a₁ < 2 ^ R.k₁ ∧ R.a₂ < 2 ^ R.k₂

private noncomputable def DRect.area (R : DRect) : ℝ :=
  (1 : ℝ) / 2 ^ (R.k₁ + R.k₂)

private def dSub (q b k a : ℕ) : Prop :=
  q ≤ k ∧ a / 2 ^ (k - q) = b

private instance (q b k a : ℕ) : Decidable (dSub q b k a) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def DRect.sub (R Q : DRect) : Prop :=
  dSub Q.k₁ Q.a₁ R.k₁ R.a₁ ∧ dSub Q.k₂ Q.a₂ R.k₂ R.a₂

private instance (R Q : DRect) : Decidable (R.sub Q) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def mapX (N j : ℕ) (R : DRect) : DRect :=
  ⟨R.k₁ + N + 1, j * 2 ^ (R.k₁ + 1) + R.a₁, R.k₂, R.a₂⟩

private def mapY (N j : ℕ) (R : DRect) : DRect :=
  ⟨R.k₁, R.a₁, R.k₂ + N + 1, j * 2 ^ (R.k₂ + 1) + R.a₂⟩

private lemma mul_add_div_eq {m : ℕ} (hm : 0 < m) (x y : ℕ) :
    (x * m + y) / m = x + y / m := by
  rw [add_comm, Nat.add_mul_div_right _ _ hm, add_comm]

private lemma two_pow_lt_succ (k : ℕ) : 2 ^ k < 2 ^ (k + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)

private lemma mapX_injective (N j : ℕ) : Function.Injective (mapX N j) := by
  intro R S h
  cases R; cases S
  simp only [mapX, DRect.mk.injEq] at h
  obtain ⟨hk₁, ha₁, hk₂, ha₂⟩ := h
  have hk : _ = _ := Nat.add_right_cancel (Nat.add_right_cancel hk₁); subst hk; subst hk₂; subst ha₂
  congr 1; exact Nat.add_left_cancel ha₁

private lemma mapY_injective (N j : ℕ) : Function.Injective (mapY N j) := by
  intro R S h
  cases R; cases S
  simp only [mapY, DRect.mk.injEq] at h
  obtain ⟨hk₁, ha₁, hk₂, ha₂⟩ := h
  have hk : _ = _ := Nat.add_right_cancel (Nat.add_right_cancel hk₂); subst hk₁; subst ha₁; subst hk
  congr 1; exact Nat.add_left_cancel ha₂

private lemma mapX_wf {N j : ℕ} {R : DRect} (hj : j < 2 ^ N) (hR : R.wf) :
    (mapX N j R).wf := by
  refine ⟨?_, hR.2⟩
  dsimp [mapX]
  have ha : R.a₁ < 2 ^ (R.k₁ + 1) := lt_trans hR.1 (two_pow_lt_succ _)
  calc j * 2 ^ (R.k₁ + 1) + R.a₁
      < j * 2 ^ (R.k₁ + 1) + 2 ^ (R.k₁ + 1) := by omega
    _ = (j + 1) * 2 ^ (R.k₁ + 1) := by ring
    _ ≤ 2 ^ N * 2 ^ (R.k₁ + 1) := Nat.mul_le_mul_right _ hj
    _ = 2 ^ (R.k₁ + N + 1) := by rw [← pow_add]; congr 1; omega

private lemma mapY_wf {N j : ℕ} {R : DRect} (hj : j < 2 ^ N) (hR : R.wf) :
    (mapY N j R).wf := by
  refine ⟨hR.1, ?_⟩
  dsimp [mapY]
  have ha : R.a₂ < 2 ^ (R.k₂ + 1) := lt_trans hR.2 (two_pow_lt_succ _)
  calc j * 2 ^ (R.k₂ + 1) + R.a₂
      < j * 2 ^ (R.k₂ + 1) + 2 ^ (R.k₂ + 1) := by omega
    _ = (j + 1) * 2 ^ (R.k₂ + 1) := by ring
    _ ≤ 2 ^ N * 2 ^ (R.k₂ + 1) := Nat.mul_le_mul_right _ hj
    _ = 2 ^ (R.k₂ + N + 1) := by rw [← pow_add]; congr 1; omega

private lemma mapX_area (N j : ℕ) (R : DRect) :
    (mapX N j R).area = (1 / 2 ^ (N + 1) : ℝ) * R.area := by
  simp only [DRect.area, mapX, one_div, ← mul_inv, ← pow_add]
  exact congrArg (fun t => ((2 : ℝ) ^ t)⁻¹) (by omega)

private lemma mapY_area (N j : ℕ) (R : DRect) :
    (mapY N j R).area = (1 / 2 ^ (N + 1) : ℝ) * R.area := by
  simp only [DRect.area, mapY, one_div, ← mul_inv, ← pow_add]
  exact congrArg (fun t => ((2 : ℝ) ^ t)⁻¹) (by omega)

private lemma mapX_disj {N j₁ j₂ : ℕ} {F : Finset DRect}
    (hF : ∀ R ∈ F, R.wf) (hne : j₁ ≠ j₂) :
    Disjoint (F.image (mapX N j₁)) (F.image (mapX N j₂)) := by
  rw [Finset.disjoint_left]
  intro S h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨R₁, hR₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨R₂, hR₂, hEq⟩
  simp only [mapX, DRect.mk.injEq] at hEq
  have hk : R₂.k₁ = R₁.k₁ := by omega
  rw [hk] at hEq
  have hp : 0 < 2 ^ (R₁.k₁ + 1) := by positivity
  have ha₁ : R₁.a₁ < 2 ^ (R₁.k₁ + 1) := lt_trans (hF R₁ hR₁).1 (by omega)
  have ha₂ : R₂.a₁ < 2 ^ (R₁.k₁ + 1) := by
    have := (hF R₂ hR₂).1; rw [hk] at this; exact lt_trans this (by omega)
  have hd := congrArg (· / 2 ^ (R₁.k₁ + 1)) hEq.2.1
  rw [mul_add_div_eq hp, mul_add_div_eq hp, Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂] at hd
  exact hne (by omega)

private lemma mapY_disj {N j₁ j₂ : ℕ} {F : Finset DRect}
    (hF : ∀ R ∈ F, R.wf) (hne : j₁ ≠ j₂) :
    Disjoint (F.image (mapY N j₁)) (F.image (mapY N j₂)) := by
  rw [Finset.disjoint_left]
  intro S h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨R₁, hR₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨R₂, hR₂, hEq⟩
  simp only [mapY, DRect.mk.injEq] at hEq
  have hk : R₂.k₂ = R₁.k₂ := by omega
  rw [hk] at hEq
  have hp : 0 < 2 ^ (R₁.k₂ + 1) := by positivity
  have ha₁ : R₁.a₂ < 2 ^ (R₁.k₂ + 1) := lt_trans (hF R₁ hR₁).2 (by omega)
  have ha₂ : R₂.a₂ < 2 ^ (R₁.k₂ + 1) := by
    have := (hF R₂ hR₂).2; rw [hk] at this; exact lt_trans this (by omega)
  have hd := congrArg (· / 2 ^ (R₁.k₂ + 1)) hEq.2.2.2
  rw [mul_add_div_eq hp, mul_add_div_eq hp, Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂] at hd
  exact hne (by omega)

private def stepX (N : ℕ) (F : Finset DRect) : Finset DRect :=
  (Finset.range (2 ^ N)).biUnion fun j => F.image (mapX N j)

private def stepY (N : ℕ) (F : Finset DRect) : Finset DRect :=
  (Finset.range (2 ^ N)).biUnion fun j => F.image (mapY N j)

private def quiltStep (N : ℕ) (F : Finset DRect) : Finset DRect :=
  stepX N F ∪ stepY N F

private lemma stepX_stepY_disj {N : ℕ} {F : Finset DRect}
    (hN : ∀ R ∈ F, R.k₁ ≤ N ∧ R.k₂ ≤ N) :
    Disjoint (stepX N F) (stepY N F) := by
  rw [Finset.disjoint_left]
  intro S hX hY
  rcases Finset.mem_biUnion.mp hX with ⟨j₁, _, h₁⟩
  rcases Finset.mem_image.mp h₁ with ⟨R₁, _, rfl⟩
  rcases Finset.mem_biUnion.mp hY with ⟨j₂, _, h₂⟩
  rcases Finset.mem_image.mp h₂ with ⟨R₂, hR₂, hEq⟩
  have hle := (hN R₂ hR₂).1
  have hk : R₂.k₁ = R₁.k₁ + N + 1 := congrArg DRect.k₁ hEq
  omega

private def IsQuilt (N : ℕ) (F : Finset DRect) : Prop :=
  (∀ R ∈ F, R.wf ∧ R.k₁ ≤ N ∧ R.k₂ ≤ N) ∧
    ∑ R ∈ F, R.area = 1 ∧
    ∀ Q : DRect, Q.wf → ∑ R ∈ F with R.sub Q, R.area ≤ Q.area

private lemma dSub_mapX_high {N j q b k a : ℕ} (ha : a < 2 ^ k) (hq : N + 1 ≤ q)
    (h : dSub q b (k + N + 1) (j * 2 ^ (k + 1) + a)) :
    j = b / 2 ^ (q - N) ∧ b % 2 ^ (q - N) < 2 ^ (q - (N + 1)) ∧
      dSub (q - (N + 1)) (b % 2 ^ (q - N)) k a := by
  rcases h with ⟨hle, hdiv⟩
  set q' := q - (N + 1)
  have hk' : q' ≤ k := by omega
  have he1 : k + N + 1 - q = k - q' := by omega
  have he2 : q - N = q' + 1 := by omega
  rw [he1] at hdiv
  have hmul : j * 2 ^ (k + 1) = (j * 2 ^ (q' + 1)) * 2 ^ (k - q') := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [hmul, mul_add_div_eq (by positivity)] at hdiv
  have hrem : a / 2 ^ (k - q') < 2 ^ q' := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    convert ha using 2; omega
  have hrem' : a / 2 ^ (k - q') < 2 ^ (q' + 1) := lt_trans hrem (two_pow_lt_succ _)
  rw [he2, ← hdiv, mul_add_div_eq (by positivity), Nat.div_eq_of_lt hrem', add_zero,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem']
  exact ⟨rfl, hrem, hk', rfl⟩

private lemma dSub_mapX_low {N j q b k a : ℕ} (ha : a < 2 ^ k) (hq : q ≤ N)
    (h : dSub q b (k + N + 1) (j * 2 ^ (k + 1) + a)) :
    j / 2 ^ (N - q) = b := by
  rcases h with ⟨_, hdiv⟩
  have he : k + N + 1 - q = (k + 1) + (N - q) := by omega
  have ha' : a < 2 ^ (k + 1) := lt_trans ha (two_pow_lt_succ _)
  have h1 : (j * 2 ^ (k + 1) + a) / 2 ^ ((k + 1) + (N - q)) = j / 2 ^ (N - q) := by
    rw [pow_add (a := 2) (k + 1) (N - q), ← Nat.div_div_eq_div_mul,
      mul_add_div_eq (by positivity), Nat.div_eq_of_lt ha', add_zero]
  rw [← hdiv, he, h1]

private lemma card_filter_div_eq {N q b : ℕ} (hq : q ≤ N) (hb : b < 2 ^ q) :
    ((Finset.range (2 ^ N)).filter fun j => j / 2 ^ (N - q) = b).card = 2 ^ (N - q) := by
  set s := 2 ^ (N - q)
  have hs : 0 < s := by positivity
  have hEq : ((Finset.range (2 ^ N)).filter fun j => j / s = b) =
      (Finset.range s).image (fun r => b * s + r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, rfl⟩
      exact ⟨j % s, Nat.mod_lt j hs, by rw [mul_comm, Nat.div_add_mod]⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨?_, by rw [mul_add_div_eq hs, Nat.div_eq_of_lt hr, add_zero]⟩
      calc b * s + r < b * s + s := by omega
        _ = (b + 1) * s := by ring
        _ ≤ 2 ^ q * 2 ^ (N - q) := Nat.mul_le_mul_right _ hb
        _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),
    Finset.card_range]

private lemma sum_stepX_filter {N : ℕ} {F : Finset DRect} (hF : ∀ R ∈ F, R.wf)
    (P : DRect → Prop) [DecidablePred P] :
    ∑ S ∈ stepX N F with P S, S.area =
      (1 / 2 ^ (N + 1) : ℝ) *
        ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with P (mapX N j R), R.area := by
  rw [stepX, Finset.filter_biUnion, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_image, Finset.sum_image (fun _ _ _ _ h => mapX_injective N j h),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun R _ => mapX_area N j R
  · intro j₁ _ j₂ _ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (mapX_disj hF hne)

private lemma sum_stepY_filter {N : ℕ} {F : Finset DRect} (hF : ∀ R ∈ F, R.wf)
    (P : DRect → Prop) [DecidablePred P] :
    ∑ S ∈ stepY N F with P S, S.area =
      (1 / 2 ^ (N + 1) : ℝ) *
        ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with P (mapY N j R), R.area := by
  rw [stepY, Finset.filter_biUnion, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.filter_image, Finset.sum_image (fun _ _ _ _ h => mapY_injective N j h),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun R _ => mapY_area N j R
  · intro j₁ _ j₂ _ hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (mapY_disj hF hne)

private lemma quiltStep_isQuilt {N : ℕ} {F : Finset DRect} (h : IsQuilt N F) :
    IsQuilt (2 * N + 1) (quiltStep N F) := by
  rcases h with ⟨hF, hsum, hpack⟩
  have hwf : ∀ R ∈ F, R.wf := fun R hR => (hF R hR).1
  have hsc : ∀ R ∈ F, R.k₁ ≤ N ∧ R.k₂ ≤ N := fun R hR => (hF R hR).2
  have hdisj := stepX_stepY_disj hsc
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with hX | hY
    · rcases Finset.mem_biUnion.mp hX with ⟨j, hj, h₁⟩
      rcases Finset.mem_image.mp h₁ with ⟨R, hR, rfl⟩
      obtain ⟨hrw, hk₁, hk₂⟩ := hF R hR
      exact ⟨mapX_wf (Finset.mem_range.mp hj) hrw, by dsimp [mapX]; omega,
        by dsimp [mapX]; omega⟩
    · rcases Finset.mem_biUnion.mp hY with ⟨j, hj, h₁⟩
      rcases Finset.mem_image.mp h₁ with ⟨R, hR, rfl⟩
      obtain ⟨hrw, hk₁, hk₂⟩ := hF R hR
      exact ⟨mapY_wf (Finset.mem_range.mp hj) hrw, by dsimp [mapY]; omega,
        by dsimp [mapY]; omega⟩
  · rw [quiltStep, Finset.sum_union hdisj]
    have hX := sum_stepX_filter (N := N) hwf (fun _ => True)
    have hY := sum_stepY_filter (N := N) hwf (fun _ => True)
    simp only [Finset.filter_true, hsum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at hX hY
    rw [hX, hY]
    have h2 : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 := by ring
    rw [h2]; field_simp; norm_num
  · intro Q hQ
    rw [quiltStep, Finset.filter_union,
      Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj),
      sum_stepX_filter hwf, sum_stepY_filter hwf]
    by_cases hq₁ : N + 1 ≤ Q.k₁
    · have hY0 : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapY N j R).sub Q, R.area = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun R hR => ?_
        rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
        have := (hsc R hRF).1; have := hsub.1.1; dsimp [mapY] at this; omega
      rw [hY0, mul_zero, add_zero]
      set j₀ := Q.a₁ / 2 ^ (Q.k₁ - N)
      set b' := Q.a₁ % 2 ^ (Q.k₁ - N)
      set q' := Q.k₁ - (N + 1)
      by_cases hb' : b' < 2 ^ q'
      · have hXle : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapX N j R).sub Q, R.area ≤
            ∑ R ∈ F with R.sub ⟨q', b', Q.k₂, Q.a₂⟩, R.area := by
          have hsingle : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapX N j R).sub Q, R.area =
              ∑ j ∈ (Finset.range (2 ^ N)).filter (· = j₀),
                ∑ R ∈ F with (mapX N j R).sub Q, R.area := by
            refine (Finset.sum_filter_of_ne fun j _ hne => ?_).symm
            obtain ⟨R, hR, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
            exact (dSub_mapX_high (hwf R hRF).1 hq₁ hsub.1).1
          calc ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapX N j R).sub Q, R.area
              ≤ ∑ j ∈ ({j₀} : Finset ℕ), ∑ R ∈ F with (mapX N j R).sub Q, R.area := by
                rw [hsingle]
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j hj => Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => by unfold DRect.area; positivity)
            _ = ∑ R ∈ F with (mapX N j₀ R).sub Q, R.area := Finset.sum_singleton _ _
            _ ≤ ∑ R ∈ F with R.sub ⟨q', b', Q.k₂, Q.a₂⟩, R.area := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun R hR => ?_)
                  (fun _ _ _ => by unfold DRect.area; positivity)
                rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
                exact Finset.mem_filter.mpr
                  ⟨hRF, (dSub_mapX_high (hwf R hRF).1 hq₁ hsub.1).2.2, hsub.2⟩
        have hQ' := hpack ⟨q', b', Q.k₂, Q.a₂⟩ ⟨hb', hQ.2⟩
        calc (1 / 2 ^ (N + 1) : ℝ) *
              ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapX N j R).sub Q, R.area
            ≤ (1 / 2 ^ (N + 1) : ℝ) * (⟨q', b', Q.k₂, Q.a₂⟩ : DRect).area :=
              mul_le_mul_of_nonneg_left (hXle.trans hQ') (by positivity)
          _ = Q.area := by
              simp only [DRect.area, one_div, ← mul_inv, ← pow_add]
              exact congrArg (fun t => ((2 : ℝ) ^ t)⁻¹) (by omega)
      · have hX0 : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapX N j R).sub Q, R.area = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun R hR => ?_
          rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
          exact (hb' (dSub_mapX_high (hwf R hRF).1 hq₁ hsub.1).2.1).elim
        rw [hX0, mul_zero]; unfold DRect.area; positivity
    · by_cases hq₂ : N + 1 ≤ Q.k₂
      · have hX0 : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapX N j R).sub Q, R.area = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun R hR => ?_
          rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
          have := (hsc R hRF).2; have := hsub.2.1; dsimp [mapX] at this; omega
        rw [hX0, mul_zero, zero_add]
        set j₀ := Q.a₂ / 2 ^ (Q.k₂ - N)
        set b' := Q.a₂ % 2 ^ (Q.k₂ - N)
        set q' := Q.k₂ - (N + 1)
        by_cases hb' : b' < 2 ^ q'
        · have hYle : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapY N j R).sub Q, R.area ≤
              ∑ R ∈ F with R.sub ⟨Q.k₁, Q.a₁, q', b'⟩, R.area := by
            have hsingle : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapY N j R).sub Q, R.area =
                ∑ j ∈ (Finset.range (2 ^ N)).filter (· = j₀),
                  ∑ R ∈ F with (mapY N j R).sub Q, R.area := by
              refine (Finset.sum_filter_of_ne fun j _ hne => ?_).symm
              obtain ⟨R, hR, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
              exact (dSub_mapX_high (hwf R hRF).2 hq₂ hsub.2).1
            calc ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapY N j R).sub Q, R.area
                ≤ ∑ j ∈ ({j₀} : Finset ℕ), ∑ R ∈ F with (mapY N j R).sub Q, R.area := by
                  rw [hsingle]
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (fun j hj => Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2)
                    (fun _ _ _ => Finset.sum_nonneg fun _ _ => by unfold DRect.area; positivity)
              _ = ∑ R ∈ F with (mapY N j₀ R).sub Q, R.area := Finset.sum_singleton _ _
              _ ≤ ∑ R ∈ F with R.sub ⟨Q.k₁, Q.a₁, q', b'⟩, R.area := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (fun R hR => ?_)
                    (fun _ _ _ => by unfold DRect.area; positivity)
                  rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
                  exact Finset.mem_filter.mpr
                    ⟨hRF, hsub.1, (dSub_mapX_high (hwf R hRF).2 hq₂ hsub.2).2.2⟩
          have hQ' := hpack ⟨Q.k₁, Q.a₁, q', b'⟩ ⟨hQ.1, hb'⟩
          calc (1 / 2 ^ (N + 1) : ℝ) *
                ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapY N j R).sub Q, R.area
              ≤ (1 / 2 ^ (N + 1) : ℝ) * (⟨Q.k₁, Q.a₁, q', b'⟩ : DRect).area :=
                mul_le_mul_of_nonneg_left (hYle.trans hQ') (by positivity)
            _ = Q.area := by
                simp only [DRect.area, one_div, ← mul_inv, ← pow_add]
                exact congrArg (fun t => ((2 : ℝ) ^ t)⁻¹) (by omega)
        · have hY0 :
              ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapY N j R).sub Q, R.area = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun R hR => ?_
            rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
            exact (hb' (dSub_mapX_high (hwf R hRF).2 hq₂ hsub.2).2.1).elim
          rw [hY0, mul_zero]; unfold DRect.area; positivity
      · have hle₁ : Q.k₁ ≤ N := by omega
        have hle₂ : Q.k₂ ≤ N := by omega
        have hXle : (1 / 2 ^ (N + 1) : ℝ) *
            ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapX N j R).sub Q, R.area ≤
            Q.area / 2 := by
          set J₁ := (Finset.range (2 ^ N)).filter fun j => j / 2 ^ (N - Q.k₁) = Q.a₁
          have h1 : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapX N j R).sub Q, R.area ≤
              ∑ _j ∈ J₁, (⟨0, 0, Q.k₂, Q.a₂⟩ : DRect).area := by
            rw [← Finset.sum_filter_of_ne (p := fun j => j / 2 ^ (N - Q.k₁) = Q.a₁)]
            · refine Finset.sum_le_sum fun j _ => ?_
              refine (Finset.sum_le_sum_of_subset_of_nonneg (fun R hR => ?_)
                (fun _ _ _ => by unfold DRect.area; positivity)).trans
                (hpack ⟨0, 0, Q.k₂, Q.a₂⟩ ⟨by norm_num, hQ.2⟩)
              rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
              refine Finset.mem_filter.mpr ⟨hRF, ⟨Nat.zero_le _, ?_⟩, hsub.2⟩
              simpa using Nat.div_eq_of_lt (hwf R hRF).1
            · intro j _ hne
              obtain ⟨R, hR, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
              exact dSub_mapX_low (hwf R hRF).1 hle₁ hsub.1
          rw [Finset.sum_const, card_filter_div_eq hle₁ hQ.1, nsmul_eq_mul] at h1
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
          simp only [DRect.area, zero_add, Nat.cast_pow, Nat.cast_ofNat]
          have hN : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ (N - Q.k₁) * (2 : ℝ) ^ Q.k₁ * 2 := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          rw [hN, pow_add]; field_simp
        have hYle : (1 / 2 ^ (N + 1) : ℝ) *
            ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapY N j R).sub Q, R.area ≤
            Q.area / 2 := by
          set J₂ := (Finset.range (2 ^ N)).filter fun j => j / 2 ^ (N - Q.k₂) = Q.a₂
          have h1 : ∑ j ∈ Finset.range (2 ^ N), ∑ R ∈ F with (mapY N j R).sub Q, R.area ≤
              ∑ _j ∈ J₂, (⟨Q.k₁, Q.a₁, 0, 0⟩ : DRect).area := by
            rw [← Finset.sum_filter_of_ne (p := fun j => j / 2 ^ (N - Q.k₂) = Q.a₂)]
            · refine Finset.sum_le_sum fun j _ => ?_
              refine (Finset.sum_le_sum_of_subset_of_nonneg (fun R hR => ?_)
                (fun _ _ _ => by unfold DRect.area; positivity)).trans
                (hpack ⟨Q.k₁, Q.a₁, 0, 0⟩ ⟨hQ.1, by norm_num⟩)
              rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
              refine Finset.mem_filter.mpr ⟨hRF, hsub.1, Nat.zero_le _, ?_⟩
              simpa using Nat.div_eq_of_lt (hwf R hRF).2
            · intro j _ hne
              obtain ⟨R, hR, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
              rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
              exact dSub_mapX_low (hwf R hRF).2 hle₂ hsub.2
          rw [Finset.sum_const, card_filter_div_eq hle₂ hQ.2, nsmul_eq_mul] at h1
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
          simp only [DRect.area, add_zero, Nat.cast_pow, Nat.cast_ofNat]
          have hN : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ (N - Q.k₂) * (2 : ℝ) ^ Q.k₂ * 2 := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          rw [hN, pow_add]; field_simp
        linarith

private def pixMem (N : ℕ) (R : DRect) (p : Fin (2 ^ N) × Fin (2 ^ N)) : Prop :=
  p.1.1 / 2 ^ (N - R.k₁) = R.a₁ ∧ p.2.1 / 2 ^ (N - R.k₂) = R.a₂

private instance (N : ℕ) (R : DRect) (p : Fin (2 ^ N) × Fin (2 ^ N)) :
    Decidable (pixMem N R p) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def pixSet (N : ℕ) (F : Finset DRect) : Finset (Fin (2 ^ N) × Fin (2 ^ N)) :=
  Finset.univ.filter fun p => ∃ R ∈ F, pixMem N R p

private noncomputable def pixDensity (N : ℕ) (F : Finset DRect) : ℝ :=
  ((pixSet N F).card : ℝ) / (2 : ℝ) ^ (2 * N)

private def splitCoord (N : ℕ) :
    Fin (2 ^ N) × Fin 2 × Fin (2 ^ N) ≃ Fin (2 ^ (2 * N + 1)) where
  toFun t := ⟨(2 * t.1.1 + t.2.1.1) * 2 ^ N + t.2.2.1, by
    have h1 : 2 * t.1.1 + t.2.1.1 < 2 ^ (N + 1) := by
      have := t.1.2; have := t.2.1.2; rw [pow_succ]; omega
    calc (2 * t.1.1 + t.2.1.1) * 2 ^ N + t.2.2.1
        < (2 * t.1.1 + t.2.1.1) * 2 ^ N + 2 ^ N := Nat.add_lt_add_left t.2.2.2 _
      _ = (2 * t.1.1 + t.2.1.1 + 1) * 2 ^ N := by ring
      _ ≤ 2 ^ (N + 1) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * N + 1) := by rw [← pow_add]; congr 1; omega⟩
  invFun i :=
    (⟨(i.1 / 2 ^ N) / 2, by
        rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
        convert i.2 using 1; rw [← pow_succ, ← pow_add]; congr 1; omega⟩,
     ⟨(i.1 / 2 ^ N) % 2, Nat.mod_lt _ (by norm_num)⟩,
     ⟨i.1 % 2 ^ N, Nat.mod_lt _ (by positivity)⟩)
  left_inv t := by
    rcases t with ⟨j, e, r⟩
    have hN : 0 < 2 ^ N := by positivity
    have hd : ((2 * j.1 + e.1) * 2 ^ N + r.1) / 2 ^ N = 2 * j.1 + e.1 := by
      rw [mul_add_div_eq hN, Nat.div_eq_of_lt r.2, add_zero]
    have hd2 : (2 * j.1 + e.1) / 2 = j.1 := by
      rw [mul_comm 2 j.1, mul_add_div_eq (by norm_num), Nat.div_eq_of_lt e.2, add_zero]
    have hm2 : (2 * j.1 + e.1) % 2 = e.1 := by
      rw [mul_comm 2 j.1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt e.2]
    have hmr : ((2 * j.1 + e.1) * 2 ^ N + r.1) % 2 ^ N = r.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
    ext <;> simp [hd, hd2, hm2, hmr]
  right_inv i := by
    ext; dsimp
    rw [Nat.div_add_mod, mul_comm _ (2 ^ N), Nat.div_add_mod]

private lemma pixMem_stepX_iff {N : ℕ} {F : Finset DRect}
    (hF : ∀ R ∈ F, R.wf ∧ R.k₁ ≤ N ∧ R.k₂ ≤ N)
    (t₁ t₂ : Fin (2 ^ N) × Fin 2 × Fin (2 ^ N)) :
    (∃ S ∈ stepX N F, pixMem (2 * N + 1) S (splitCoord N t₁, splitCoord N t₂)) ↔
      t₁.2.1 = 0 ∧ (t₁.2.2, t₂.1) ∈ pixSet N F := by
  rcases t₁ with ⟨j₁, e₁, r₁⟩; rcases t₂ with ⟨j₂, e₂, r₂⟩
  have hpix : ∀ p, p ∈ pixSet N F ↔ ∃ R ∈ F, pixMem N R p := fun p => by
    simp [pixSet]
  rw [hpix]
  simp only [stepX, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, pixMem,
    splitCoord, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨_, ⟨j, _, R, hRF, rfl⟩, h₁, h₂⟩
    obtain ⟨hwf, hk₁, hk₂⟩ := hF R hRF
    dsimp [mapX] at h₁ h₂
    have he1 : 2 * N + 1 - (R.k₁ + N + 1) = N - R.k₁ := by omega
    rw [he1] at h₁
    have hm1 : (2 * j₁.1 + e₁.1) * 2 ^ N = ((2 * j₁.1 + e₁.1) * 2 ^ R.k₁) * 2 ^ (N - R.k₁) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    rw [hm1, mul_add_div_eq (by positivity)] at h₁
    have hr₁ : r₁.1 / 2 ^ (N - R.k₁) < 2 ^ R.k₁ := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      convert r₁.2 using 2; omega
    have hpow : j * 2 ^ (R.k₁ + 1) = (2 * j) * 2 ^ R.k₁ := by ring
    rw [hpow] at h₁
    have hq := congrArg (· / 2 ^ R.k₁) h₁
    have hrm := congrArg (· % 2 ^ R.k₁) h₁
    have hp : 0 < 2 ^ R.k₁ := by positivity
    rw [mul_add_div_eq hp, mul_add_div_eq hp, Nat.div_eq_of_lt hr₁,
      Nat.div_eq_of_lt hwf.1] at hq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
      Nat.mod_eq_of_lt hwf.1] at hrm
    have he0 : e₁ = 0 := by ext; have := e₁.2; dsimp; omega
    have he2 : 2 * N + 1 - R.k₂ = (N + 1) + (N - R.k₂) := by omega
    rw [he2, pow_add, ← Nat.div_div_eq_div_mul] at h₂
    have hmid : ((2 * j₂.1 + e₂.1) * 2 ^ N + r₂.1) / 2 ^ (N + 1) = j₂.1 := by
      have hrew : (2 * j₂.1 + e₂.1) * 2 ^ N + r₂.1 =
          j₂.1 * 2 ^ (N + 1) + (e₂.1 * 2 ^ N + r₂.1) := by ring
      have hlt : e₂.1 * 2 ^ N + r₂.1 < 2 ^ (N + 1) := by
        have := e₂.2; have := r₂.2; rw [pow_succ]; nlinarith
      rw [hrew, mul_add_div_eq (by positivity), Nat.div_eq_of_lt hlt, add_zero]
    rw [hmid] at h₂
    exact ⟨he0, R, hRF, hrm, h₂⟩
  · rintro ⟨he0, R, hRF, h₁, h₂⟩
    obtain ⟨_, hk₁, hk₂⟩ := hF R hRF
    refine ⟨mapX N j₁.1 R, ⟨j₁.1, j₁.2, R, hRF, rfl⟩, ?_, ?_⟩
    · dsimp [mapX]
      have he1 : 2 * N + 1 - (R.k₁ + N + 1) = N - R.k₁ := by omega
      have hm1 : ∀ x : ℕ, 2 * x * 2 ^ N = (x * 2 ^ (R.k₁ + 1)) * 2 ^ (N - R.k₁) := fun x => by
        have hp : 2 ^ N = 2 ^ R.k₁ * 2 ^ (N - R.k₁) := by rw [← pow_add]; congr 1; omega
        rw [hp]; ring
      rw [he0]; simp only [Fin.val_zero, add_zero]
      rw [he1, hm1 j₁.1, mul_add_div_eq (by positivity), h₁]
    · dsimp [mapX]
      have he2 : 2 * N + 1 - R.k₂ = (N + 1) + (N - R.k₂) := by omega
      have hmid : ((2 * j₂.1 + e₂.1) * 2 ^ N + r₂.1) / 2 ^ (N + 1) = j₂.1 := by
        have hrew : (2 * j₂.1 + e₂.1) * 2 ^ N + r₂.1 =
            j₂.1 * 2 ^ (N + 1) + (e₂.1 * 2 ^ N + r₂.1) := by ring
        have hlt : e₂.1 * 2 ^ N + r₂.1 < 2 ^ (N + 1) := by
          have := e₂.2; have := r₂.2; rw [pow_succ]; nlinarith
        rw [hrew, mul_add_div_eq (by positivity), Nat.div_eq_of_lt hlt, add_zero]
      rw [he2, pow_add, ← Nat.div_div_eq_div_mul, hmid, h₂]

private lemma pixMem_stepY_iff {N : ℕ} {F : Finset DRect}
    (hF : ∀ R ∈ F, R.wf ∧ R.k₁ ≤ N ∧ R.k₂ ≤ N)
    (t₁ t₂ : Fin (2 ^ N) × Fin 2 × Fin (2 ^ N)) :
    (∃ S ∈ stepY N F, pixMem (2 * N + 1) S (splitCoord N t₁, splitCoord N t₂)) ↔
      t₂.2.1 = 0 ∧ (t₁.1, t₂.2.2) ∈ pixSet N F := by
  let swapR : DRect → DRect := fun R => ⟨R.k₂, R.a₂, R.k₁, R.a₁⟩
  have hF' : ∀ R ∈ F.image swapR, R.wf ∧ R.k₁ ≤ N ∧ R.k₂ ≤ N := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨R₀, hR₀, rfl⟩
    obtain ⟨⟨ha₁, ha₂⟩, hk₁, hk₂⟩ := hF R₀ hR₀
    exact ⟨⟨ha₂, ha₁⟩, hk₂, hk₁⟩
  have hiff := pixMem_stepX_iff hF' t₂ t₁
  have hleft : (∃ S ∈ stepY N F, pixMem (2 * N + 1) S (splitCoord N t₁, splitCoord N t₂)) ↔
      (∃ S ∈ stepX N (F.image swapR),
        pixMem (2 * N + 1) S (splitCoord N t₂, splitCoord N t₁)) := by
    simp only [stepX, stepY, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, pixMem]
    constructor
    · rintro ⟨_, ⟨j, hj, R, hR, rfl⟩, h₁, h₂⟩
      exact ⟨mapX N j (swapR R), ⟨j, hj, swapR R, ⟨R, hR, rfl⟩, rfl⟩, h₂, h₁⟩
    · rintro ⟨_, ⟨j, hj, _, ⟨R, hR, rfl⟩, rfl⟩, h₂, h₁⟩
      exact ⟨mapY N j R, ⟨j, hj, R, hR, rfl⟩, h₁, h₂⟩
  have hright : (t₂.2.2, t₁.1) ∈ pixSet N (F.image swapR) ↔ (t₁.1, t₂.2.2) ∈ pixSet N F := by
    have hp1 : ∀ G : Finset DRect, ∀ p, p ∈ pixSet N G ↔ ∃ R ∈ G, pixMem N R p :=
      fun G p => by simp [pixSet]
    rw [hp1, hp1]
    constructor
    · rintro ⟨_, hR, h₂, h₁⟩
      rcases Finset.mem_image.mp hR with ⟨R, hRF, rfl⟩
      exact ⟨R, hRF, h₁, h₂⟩
    · rintro ⟨R, hRF, h₁, h₂⟩
      exact ⟨swapR R, Finset.mem_image_of_mem _ hRF, h₂, h₁⟩
  rw [hleft, hiff, hright]

private lemma pixDensity_quiltStep {N : ℕ} {F : Finset DRect}
    (hF : ∀ R ∈ F, R.wf ∧ R.k₁ ≤ N ∧ R.k₂ ≤ N) :
    pixDensity (2 * N + 1) (quiltStep N F) = pixDensity N F - pixDensity N F ^ 2 / 4 := by
  let T := Fin (2 ^ N) × Fin 2 × Fin (2 ^ N)
  let e : T × T ≃ Fin (2 ^ (2 * N + 1)) × Fin (2 ^ (2 * N + 1)) :=
    Equiv.prodCongr (splitCoord N) (splitCoord N)
  set P := pixSet N F
  set A : Finset (T × T) := Finset.univ.filter fun t => t.1.2.1 = 0 ∧ (t.1.2.2, t.2.1) ∈ P
  set B : Finset (T × T) := Finset.univ.filter fun t => t.2.2.1 = 0 ∧ (t.1.1, t.2.2.2) ∈ P
  have hcardU : (pixSet (2 * N + 1) (quiltStep N F)).card = (A ∪ B).card := by
    symm
    refine Finset.card_bij' (fun t _ => e t) (fun p _ => e.symm p)
      (fun t ht => ?_) (fun p hp => ?_) (fun t _ => e.symm_apply_apply t)
      (fun p _ => e.apply_symm_apply p)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp ht with hA | hB
      · rcases (pixMem_stepX_iff hF t.1 t.2).mpr (Finset.mem_filter.mp hA).2 with ⟨S, hS, hm⟩
        exact ⟨S, Finset.mem_union_left _ hS, hm⟩
      · rcases (pixMem_stepY_iff hF t.1 t.2).mpr (Finset.mem_filter.mp hB).2 with ⟨S, hS, hm⟩
        exact ⟨S, Finset.mem_union_right _ hS, hm⟩
    · rcases (Finset.mem_filter.mp hp).2 with ⟨S, hS, hm⟩
      rcases Finset.mem_union.mp hS with hSX | hSY
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (pixMem_stepX_iff hF _ _).mp ⟨S, hSX, by simpa [e] using hm⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (pixMem_stepY_iff hF _ _).mp ⟨S, hSY, by simpa [e] using hm⟩⟩)
  have hcardA : A.card = P.card * 2 ^ (2 * N + 1) := by
    have hbij : A.card = (P ×ˢ (Finset.univ :
        Finset (Fin (2 ^ N) × Fin 2 × Fin (2 ^ N)))).card := by
      refine Finset.card_bij
        (fun t _ => ((t.1.2.2, t.2.1), (t.1.1, t.2.2.1, t.2.2.2)))
        (fun t ht => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ht).2.2, Finset.mem_univ _⟩)
        (fun t₁ ht₁ t₂ ht₂ h => ?_)
        (fun u hu => ⟨((u.2.1, 0, u.1.1), (u.1.2, u.2.2.1, u.2.2.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_product.mp hu).1⟩, rfl⟩)
      have he₁ := (Finset.mem_filter.mp ht₁).2.1
      have he₂ := (Finset.mem_filter.mp ht₂).2.1
      rcases t₁ with ⟨⟨a₁, b₁, c₁⟩, ⟨d₁, g₁, k₁⟩⟩
      rcases t₂ with ⟨⟨a₂, b₂, c₂⟩, ⟨d₂, g₂, k₂⟩⟩
      dsimp at he₁ he₂ h; subst he₁; subst he₂
      cases h; rfl
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    congr 1; ring
  have hcardB : B.card = P.card * 2 ^ (2 * N + 1) := by
    have hbij : B.card = (P ×ˢ (Finset.univ :
        Finset (Fin (2 ^ N) × Fin 2 × Fin (2 ^ N)))).card := by
      refine Finset.card_bij
        (fun t _ => ((t.1.1, t.2.2.2), (t.1.2.2, t.1.2.1, t.2.1)))
        (fun t ht => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ht).2.2, Finset.mem_univ _⟩)
        (fun t₁ ht₁ t₂ ht₂ h => ?_)
        (fun u hu => ⟨((u.1.1, u.2.2.1, u.2.1), (u.2.2.2, 0, u.1.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_product.mp hu).1⟩, rfl⟩)
      have he₁ := (Finset.mem_filter.mp ht₁).2.1
      have he₂ := (Finset.mem_filter.mp ht₂).2.1
      rcases t₁ with ⟨⟨a₁, b₁, c₁⟩, ⟨d₁, g₁, k₁⟩⟩
      rcases t₂ with ⟨⟨a₂, b₂, c₂⟩, ⟨d₂, g₂, k₂⟩⟩
      dsimp at he₁ he₂ h; subst he₁; subst he₂
      cases h; rfl
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    congr 1; ring
  have hcardAB : (A ∩ B).card = P.card * P.card := by
    have hbij : (A ∩ B).card = (P ×ˢ P).card := by
      refine Finset.card_bij
        (fun t _ => ((t.1.2.2, t.2.1), (t.1.1, t.2.2.2)))
        (fun t ht => by
          rcases Finset.mem_inter.mp ht with ⟨hA, hB⟩
          exact Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp hA).2.2, (Finset.mem_filter.mp hB).2.2⟩)
        (fun t₁ ht₁ t₂ ht₂ h => ?_)
        (fun u hu => by
          rcases Finset.mem_product.mp hu with ⟨hu₁, hu₂⟩
          exact ⟨((u.2.1, 0, u.1.1), (u.1.2, 0, u.2.2)),
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hu₁⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hu₂⟩⟩, rfl⟩)
      rcases Finset.mem_inter.mp ht₁ with ⟨hA₁, hB₁⟩
      rcases Finset.mem_inter.mp ht₂ with ⟨hA₂, hB₂⟩
      have he₁ := (Finset.mem_filter.mp hA₁).2.1
      have hf₁ := (Finset.mem_filter.mp hB₁).2.1
      have he₂ := (Finset.mem_filter.mp hA₂).2.1
      have hf₂ := (Finset.mem_filter.mp hB₂).2.1
      rcases t₁ with ⟨⟨a₁, b₁, c₁⟩, ⟨d₁, g₁, k₁⟩⟩
      rcases t₂ with ⟨⟨a₂, b₂, c₂⟩, ⟨d₂, g₂, k₂⟩⟩
      dsimp at he₁ hf₁ he₂ hf₂ h; subst he₁; subst hf₁; subst he₂; subst hf₂
      cases h; rfl
    rw [hbij, Finset.card_product]
  have hinc : ((A ∪ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) - ((A ∩ B).card : ℝ) := by
    have := Finset.card_union_add_card_inter A B
    exact eq_sub_of_add_eq (by exact_mod_cast this)
  simp only [pixDensity, hcardU, hinc, hcardA, hcardB, hcardAB, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ (2 * (2 * N + 1)) = (2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (2 * N) * 4 := by
    have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [this, ← pow_add, ← pow_add]; congr 1; omega
  have hpow2 : (2 : ℝ) ^ (2 * N + 1) = (2 : ℝ) ^ (2 * N) * 2 := by rw [pow_succ]
  rw [hpow, hpow2]; field_simp; ring

private def qScale : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * qScale m + 1

private def quilt : ℕ → Finset DRect
  | 0 => {⟨0, 0, 0, 0⟩}
  | m + 1 => quiltStep (qScale m) (quilt m)

private lemma quilt_isQuilt (m : ℕ) : IsQuilt (qScale m) (quilt m) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro R hR; rw [Finset.mem_singleton.mp hR]; simp [DRect.wf, qScale]
    · simp [quilt, DRect.area]
    · intro Q hQ
      calc ∑ R ∈ quilt 0 with R.sub Q, R.area
          ≤ ∑ R ∈ ({⟨0, 0, 0, 0⟩} : Finset DRect) with R.sub Q, R.area := le_rfl
        _ ≤ Q.area := by
            by_cases hs : (⟨0, 0, 0, 0⟩ : DRect).sub Q
            · rw [Finset.filter_true_of_mem (fun R hR => by rwa [Finset.mem_singleton.mp hR]),
                Finset.sum_singleton]
              have hk₁ : Q.k₁ = 0 := Nat.eq_zero_of_le_zero hs.1.1
              have hk₂ : Q.k₂ = 0 := Nat.eq_zero_of_le_zero hs.2.1
              simp [DRect.area, hk₁, hk₂]
            · rw [Finset.filter_false_of_mem (fun R hR => by rwa [Finset.mem_singleton.mp hR]),
                Finset.sum_empty]
              unfold DRect.area; positivity
  | succ m ih => exact quiltStep_isQuilt ih

private lemma quilt_pixDensity (m : ℕ) :
    0 < pixDensity (qScale m) (quilt m) ∧
      pixDensity (qScale m) (quilt m) ≤ 4 / ((m : ℝ) + 4) := by
  induction m with
  | zero =>
    have hcard : (pixSet 0 (quilt 0)).card = 1 := by
      have : pixSet 0 (quilt 0) = Finset.univ := by
        ext p; simp [pixSet, quilt, pixMem]
      rw [this, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
    simp [pixDensity, qScale, hcard]
  | succ m ih =>
    rw [qScale, quilt, pixDensity_quiltStep (quilt_isQuilt m).1]
    set a := pixDensity (qScale m) (quilt m)
    set b := 4 / ((m : ℝ) + 4)
    have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_one (by positivity)]; linarith
    have ha1 : a ≤ 1 := ih.2.trans hb1
    refine ⟨by nlinarith [ih.1], ?_⟩
    have hmono : a - a ^ 2 / 4 ≤ b - b ^ 2 / 4 := by
      have : (b - b ^ 2 / 4) - (a - a ^ 2 / 4) = (b - a) * (1 - (a + b) / 4) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr ih.2) (show 0 ≤ 1 - (a + b) / 4 by linarith)]
    refine hmono.trans ?_
    dsimp [b]
    rw [Nat.cast_succ]
    have hm4 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
    have hm5 : (0 : ℝ) < (m : ℝ) + 1 + 4 := by positivity
    rw [show 4 / ((m : ℝ) + 4) - (4 / ((m : ℝ) + 4)) ^ 2 / 4 =
      4 * ((m : ℝ) + 3) / ((m : ℝ) + 4) ^ 2 by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) hm5]
    nlinarith

/-! ### Section 2: General open-rectangle packing and pixel-area identity -/

private lemma dyadic_cover_Ioo {u v : ℝ} (huv : u < v) :
    ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, p.2 < 2 ^ p.1) ∧
      (∑ p ∈ S, (1 : ℝ) / 2 ^ p.1 ≤ 4 * (v - u)) ∧
      ∀ k a : ℕ, a < 2 ^ k → u ≤ (a : ℝ) / 2 ^ k → ((a : ℝ) + 1) / 2 ^ k ≤ v →
        ∃ p ∈ S, dSub p.1 p.2 k a := by
  by_cases h1 : 1 ≤ v - u
  · refine ⟨{(0, 0)}, by simp, by simp; linarith, fun k a ha _ _ => ?_⟩
    exact ⟨(0, 0), Finset.mem_singleton_self _, Nat.zero_le _, by simpa using Nat.div_eq_of_lt ha⟩
  · push Not at h1
    have hex : ∃ q : ℕ, (1 : ℝ) / 2 ^ (q + 1) < v - u := by
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (v - u))
      refine ⟨M, ?_⟩
      have hlt : (M : ℝ) < (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast lt_trans (Nat.lt_two_pow_self (n := M)) (two_pow_lt_succ _)
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (sub_pos.mpr huv)).mp (lt_trans hM hlt)
      linarith
    classical
    set q := Nat.find hex
    have hq_gt : (1 : ℝ) / 2 ^ (q + 1) < v - u := Nat.find_spec hex
    have hq_le : v - u ≤ (1 : ℝ) / 2 ^ q := by
      rcases Nat.eq_zero_or_pos q with h0 | hpos
      · simp [h0, h1.le]
      · have hmin := Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
        rw [Nat.sub_add_cancel hpos] at hmin
        exact not_lt.mp hmin
    set b₀ : ℤ := ⌊u * (2 : ℝ) ^ q⌋
    set S : Finset (ℕ × ℕ) :=
      (({b₀.toNat, (b₀ + 1).toNat} : Finset ℕ).filter (· < 2 ^ q)).image (fun b => (q, b))
    refine ⟨S, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
      exact (Finset.mem_filter.mp hb).2
    · have hcard : S.card ≤ 2 :=
        (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (Finset.card_le_two)
      calc ∑ p ∈ S, (1 : ℝ) / 2 ^ p.1
          = ∑ _p ∈ S, (1 : ℝ) / 2 ^ q := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; rfl
        _ = (S.card : ℝ) * ((1 : ℝ) / 2 ^ q) := by simp
        _ ≤ 2 * (2 * ((1 : ℝ) / 2 ^ (q + 1))) := by
            have hc : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
            have h2 : (1 : ℝ) / 2 ^ q = 2 * ((1 : ℝ) / 2 ^ (q + 1)) := by
              rw [pow_succ]; field_simp
            rw [h2]; exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ 4 * (v - u) := by linarith
    · intro k a ha hu hv
      have hlen : (1 : ℝ) / 2 ^ k ≤ (1 : ℝ) / 2 ^ q := by
        have : (1 : ℝ) / 2 ^ k ≤ v - u := by
          have : ((a : ℝ) + 1) / 2 ^ k - (a : ℝ) / 2 ^ k = (1 : ℝ) / 2 ^ k := by ring
          linarith
        exact this.trans hq_le
      have hqk : q ≤ k := by
        rw [one_div_le_one_div (by positivity) (by positivity)] at hlen
        exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlen
      set b := a / 2 ^ (k - q)
      have hb_lt : b < 2 ^ q := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        convert ha using 2; omega
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ q * (2 : ℝ) ^ (k - q) := by
        rw [← pow_add]; congr 1; omega
      have hblo : (b₀ : ℝ) < (b : ℝ) + 1 := by
        have h1' : a < (b + 1) * 2 ^ (k - q) :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self b)
        have h1r : (a : ℝ) < ((b : ℝ) + 1) * (2 : ℝ) ^ (k - q) := by exact_mod_cast h1'
        have hu' : u * (2 : ℝ) ^ q * (2 : ℝ) ^ (k - q) ≤ (a : ℝ) := by
          rw [mul_assoc, ← hpow]; exact (le_div_iff₀ (by positivity)).mp hu
        have : u * (2 : ℝ) ^ q < (b : ℝ) + 1 :=
          lt_of_mul_lt_mul_right (lt_of_le_of_lt hu' h1r) (by positivity)
        exact lt_of_le_of_lt (Int.floor_le _) this
      have hbhi : (b : ℝ) < (b₀ : ℝ) + 2 := by
        have h2' : b * 2 ^ (k - q) ≤ a := Nat.div_mul_le_self _ _
        have h2r : (b : ℝ) * (2 : ℝ) ^ (k - q) < (a : ℝ) + 1 := by
          have : (b : ℝ) * (2 : ℝ) ^ (k - q) ≤ (a : ℝ) := by exact_mod_cast h2'
          linarith
        have hv' : (a : ℝ) + 1 ≤ v * (2 : ℝ) ^ q * (2 : ℝ) ^ (k - q) := by
          rw [mul_assoc, ← hpow]; exact (div_le_iff₀ (by positivity)).mp hv
        have hbv : (b : ℝ) < v * (2 : ℝ) ^ q :=
          lt_of_mul_lt_mul_right (lt_of_lt_of_le h2r hv') (by positivity)
        have hvu : (v - u) * (2 : ℝ) ^ q ≤ 1 := (le_div_iff₀ (by positivity)).mp hq_le
        have hub : u * (2 : ℝ) ^ q < (b₀ : ℝ) + 1 := Int.lt_floor_add_one _
        linarith
      have hbi : (b : ℤ) = b₀ ∨ (b : ℤ) = b₀ + 1 := by
        have hlo' : b₀ < (b : ℤ) + 1 := by exact_mod_cast hblo
        have hhi' : (b : ℤ) < b₀ + 2 := by exact_mod_cast hbhi
        omega
      have hmem : b ∈ ({b₀.toNat, (b₀ + 1).toNat} : Finset ℕ) := by
        rcases hbi with h0 | h1'
        · have : b₀.toNat = b := by rw [← h0]; exact Int.toNat_natCast b
          exact Finset.mem_insert.mpr (Or.inl this.symm)
        · have : (b₀ + 1).toNat = b := by rw [← h1']; exact Int.toNat_natCast b
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr this.symm))
      exact ⟨(q, b), Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hmem, hb_lt⟩, rfl⟩,
        hqk, rfl⟩

private lemma vol_prod (A B : Set ℝ) : volume (A ×ˢ B) = volume A * volume B := by
  rw [← Measure.prod_prod]; rfl

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ b ∈ t a ∪ s.biUnion t, f b
        ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
          have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
          have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
          linarith
      _ ≤ (∑ b ∈ t a, f b) + ∑ x ∈ s, ∑ b ∈ t x, f b := add_le_add_right ih _

private def rectOpen (p s : ℝ) (R : DRect) : Set (ℝ × ℝ) :=
  Ioo (p + s * ((R.a₁ : ℝ) / 2 ^ R.k₁)) (p + s * (((R.a₁ : ℝ) + 1) / 2 ^ R.k₁)) ×ˢ
    Ioo (p + s * ((R.a₂ : ℝ) / 2 ^ R.k₂)) (p + s * (((R.a₂ : ℝ) + 1) / 2 ^ R.k₂))

private lemma rectOpen_nonempty {p s : ℝ} (hs : 0 < s) (R : DRect) :
    (rectOpen p s R).Nonempty := by
  have h1 : (R.a₁ : ℝ) / 2 ^ R.k₁ < ((R.a₁ : ℝ) + 1) / 2 ^ R.k₁ :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have h2 : (R.a₂ : ℝ) / 2 ^ R.k₂ < ((R.a₂ : ℝ) + 1) / 2 ^ R.k₂ :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  exact (nonempty_Ioo.mpr (by nlinarith)).prod (nonempty_Ioo.mpr (by nlinarith))

private lemma rectOpen_subset_box {p s : ℝ} (hs : 0 < s) {R : DRect} (hR : R.wf) :
    rectOpen p s R ⊆ Ioo p (p + s) ×ˢ Ioo p (p + s) := by
  have h1 : ((R.a₁ : ℝ) + 1) / 2 ^ R.k₁ ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hR.1
  have h2 : ((R.a₂ : ℝ) + 1) / 2 ^ R.k₂ ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hR.2
  have h10 : 0 ≤ (R.a₁ : ℝ) / 2 ^ R.k₁ := by positivity
  have h20 : 0 ≤ (R.a₂ : ℝ) / 2 ^ R.k₂ := by positivity
  exact prod_mono (Ioo_subset_Ioo (by nlinarith) (by nlinarith))
    (Ioo_subset_Ioo (by nlinarith) (by nlinarith))

private lemma volume_rectOpen {p s : ℝ} (hs : 0 < s) (R : DRect) :
    volume (rectOpen p s R) = ENNReal.ofReal (s ^ 2 * R.area) := by
  rw [rectOpen, vol_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by
      have : (R.a₁ : ℝ) / 2 ^ R.k₁ < ((R.a₁ : ℝ) + 1) / 2 ^ R.k₁ :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      nlinarith)]
  congr 1
  simp only [DRect.area, pow_add]; field_simp; ring

private lemma quilt_rect_packing {N : ℕ} {F : Finset DRect} (hQ : IsQuilt N F)
    {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ < v₁) (h₂ : u₂ < v₂)
    [DecidablePred fun R : DRect => rectOpen 0 1 R ⊆ Ioo u₁ v₁ ×ˢ Ioo u₂ v₂] :
    ∑ R ∈ F with rectOpen 0 1 R ⊆ Ioo u₁ v₁ ×ˢ Ioo u₂ v₂, R.area ≤
      16 * ((v₁ - u₁) * (v₂ - u₂)) := by
  obtain ⟨S₁, hS₁w, hS₁s, hS₁c⟩ := dyadic_cover_Ioo h₁
  obtain ⟨S₂, hS₂w, hS₂s, hS₂c⟩ := dyadic_cover_Ioo h₂
  calc ∑ R ∈ F with rectOpen 0 1 R ⊆ Ioo u₁ v₁ ×ˢ Ioo u₂ v₂, R.area
      ≤ ∑ R ∈ (S₁ ×ˢ S₂).biUnion
          (fun pq => F.filter (·.sub ⟨pq.1.1, pq.1.2, pq.2.1, pq.2.2⟩)), R.area := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun R hR => ?_)
          (fun _ _ _ => by unfold DRect.area; positivity)
        rcases Finset.mem_filter.mp hR with ⟨hRF, hsub⟩
        have hwf := (hQ.1 R hRF).1
        have hne := rectOpen_nonempty (p := 0) zero_lt_one R
        have hs1 : Ioo ((R.a₁ : ℝ) / 2 ^ R.k₁) (((R.a₁ : ℝ) + 1) / 2 ^ R.k₁) ⊆ Ioo u₁ v₁ := by
          intro x hx
          rcases hne with ⟨⟨_, y⟩, _, hy⟩
          have hx' : x ∈ Ioo (0 + 1 * ((R.a₁ : ℝ) / 2 ^ R.k₁))
              (0 + 1 * (((R.a₁ : ℝ) + 1) / 2 ^ R.k₁)) := by simpa using hx
          exact (hsub (mk_mem_prod hx' hy)).1
        have hs2 : Ioo ((R.a₂ : ℝ) / 2 ^ R.k₂) (((R.a₂ : ℝ) + 1) / 2 ^ R.k₂) ⊆ Ioo u₂ v₂ := by
          intro y hy
          rcases hne with ⟨⟨x, _⟩, hx, _⟩
          have hy' : y ∈ Ioo (0 + 1 * ((R.a₂ : ℝ) / 2 ^ R.k₂))
              (0 + 1 * (((R.a₂ : ℝ) + 1) / 2 ^ R.k₂)) := by simpa using hy
          exact (hsub (mk_mem_prod hx hy')).2
        have hl1 := Ioo_subset_Ioo_iff
          (div_lt_div_of_pos_right (by linarith) (by positivity)) |>.mp hs1
        have hl2 := Ioo_subset_Ioo_iff
          (div_lt_div_of_pos_right (by linarith) (by positivity)) |>.mp hs2
        obtain ⟨p₁, hp₁, hd₁⟩ := hS₁c R.k₁ R.a₁ hwf.1 hl1.1 hl1.2
        obtain ⟨p₂, hp₂, hd₂⟩ := hS₂c R.k₂ R.a₂ hwf.2 hl2.1 hl2.2
        exact Finset.mem_biUnion.mpr
          ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, Finset.mem_filter.mpr ⟨hRF, hd₁, hd₂⟩⟩
    _ ≤ ∑ pq ∈ S₁ ×ˢ S₂, ∑ R ∈ F with R.sub ⟨pq.1.1, pq.1.2, pq.2.1, pq.2.2⟩, R.area :=
        sum_biUnion_le_nonneg _ _ _ (fun _ => by unfold DRect.area; positivity)
    _ ≤ ∑ pq ∈ S₁ ×ˢ S₂, (⟨pq.1.1, pq.1.2, pq.2.1, pq.2.2⟩ : DRect).area := by
        refine Finset.sum_le_sum fun pq hpq => ?_
        rcases Finset.mem_product.mp hpq with ⟨hp₁, hp₂⟩
        exact hQ.2.2 _ ⟨hS₁w _ hp₁, hS₂w _ hp₂⟩
    _ = (∑ p₁ ∈ S₁, (1 : ℝ) / 2 ^ p₁.1) * (∑ p₂ ∈ S₂, (1 : ℝ) / 2 ^ p₂.1) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        simp only [DRect.area, one_div, pow_add, mul_inv]
    _ ≤ (4 * (v₁ - u₁)) * (4 * (v₂ - u₂)) :=
        mul_le_mul hS₁s hS₂s (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
    _ = 16 * ((v₁ - u₁) * (v₂ - u₂)) := by ring

private lemma volume_biUnion_rectOpen {N : ℕ} {H : Finset DRect}
    (hH : ∀ R ∈ H, R.wf ∧ R.k₁ ≤ N ∧ R.k₂ ≤ N) {p s : ℝ} (hs : 0 < s) :
    volume (⋃ R ∈ H, rectOpen p s R) = ENNReal.ofReal (s ^ 2 * pixDensity N H) := by
  let cellO (q : Fin (2 ^ N) × Fin (2 ^ N)) : Set (ℝ × ℝ) :=
    Ioo (p + s * ((q.1.1 : ℝ) / 2 ^ N)) (p + s * (((q.1.1 : ℝ) + 1) / 2 ^ N)) ×ˢ
      Ioo (p + s * ((q.2.1 : ℝ) / 2 ^ N)) (p + s * (((q.2.1 : ℝ) + 1) / 2 ^ N))
  let cellC (q : Fin (2 ^ N) × Fin (2 ^ N)) : Set (ℝ × ℝ) :=
    Ico (p + s * ((q.1.1 : ℝ) / 2 ^ N)) (p + s * (((q.1.1 : ℝ) + 1) / 2 ^ N)) ×ˢ
      Ico (p + s * ((q.2.1 : ℝ) / 2 ^ N)) (p + s * (((q.2.1 : ℝ) + 1) / 2 ^ N))
  have hvolO : ∀ q, volume (cellO q) = ENNReal.ofReal (s ^ 2 / (2 : ℝ) ^ (2 * N)) := by
    intro q
    rw [vol_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by
        have : (q.1.1 : ℝ) / 2 ^ N < ((q.1.1 : ℝ) + 1) / 2 ^ N :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        nlinarith)]
    congr 1
    rw [show 2 * N = N + N by ring, pow_add]; field_simp; ring
  have hvolC : ∀ q, volume (cellC q) = ENNReal.ofReal (s ^ 2 / (2 : ℝ) ^ (2 * N)) := by
    intro q
    rw [vol_prod, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by
        have : (q.1.1 : ℝ) / 2 ^ N < ((q.1.1 : ℝ) + 1) / 2 ^ N :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        nlinarith)]
    congr 1
    rw [show 2 * N = N + N by ring, pow_add]; field_simp; ring
  have hsubO : (⋃ q ∈ pixSet N H, cellO q) ⊆ ⋃ R ∈ H, rectOpen p s R := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨q, hq, hxq⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨R, hR, hd₁, hd₂⟩
    obtain ⟨_, hk₁, hk₂⟩ := hH R hR
    refine mem_iUnion₂.mpr ⟨R, hR, ?_⟩
    have hlo₁ : (R.a₁ : ℝ) / 2 ^ R.k₁ ≤ (q.1.1 : ℝ) / 2 ^ N := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : R.a₁ * 2 ^ (N - R.k₁) ≤ q.1.1 := by rw [← hd₁]; exact Nat.div_mul_le_self _ _
      have h1r : (R.a₁ : ℝ) * (2 : ℝ) ^ (N - R.k₁) ≤ (q.1.1 : ℝ) := by exact_mod_cast h1
      have hp : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - R.k₁) * (2 : ℝ) ^ R.k₁ := by
        rw [← pow_add]; congr 1; omega
      rw [hp]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ R.k₁ by positivity]
    have hhi₁ : ((q.1.1 : ℝ) + 1) / 2 ^ N ≤ ((R.a₁ : ℝ) + 1) / 2 ^ R.k₁ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : q.1.1 + 1 ≤ (R.a₁ + 1) * 2 ^ (N - R.k₁) := by
        rw [← hd₁]
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
      have h1r : (q.1.1 : ℝ) + 1 ≤ ((R.a₁ : ℝ) + 1) * (2 : ℝ) ^ (N - R.k₁) := by
        exact_mod_cast h1
      have hp : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - R.k₁) * (2 : ℝ) ^ R.k₁ := by
        rw [← pow_add]; congr 1; omega
      rw [hp]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ R.k₁ by positivity]
    have hlo₂ : (R.a₂ : ℝ) / 2 ^ R.k₂ ≤ (q.2.1 : ℝ) / 2 ^ N := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : R.a₂ * 2 ^ (N - R.k₂) ≤ q.2.1 := by rw [← hd₂]; exact Nat.div_mul_le_self _ _
      have h1r : (R.a₂ : ℝ) * (2 : ℝ) ^ (N - R.k₂) ≤ (q.2.1 : ℝ) := by exact_mod_cast h1
      have hp : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - R.k₂) * (2 : ℝ) ^ R.k₂ := by
        rw [← pow_add]; congr 1; omega
      rw [hp]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ R.k₂ by positivity]
    have hhi₂ : ((q.2.1 : ℝ) + 1) / 2 ^ N ≤ ((R.a₂ : ℝ) + 1) / 2 ^ R.k₂ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : q.2.1 + 1 ≤ (R.a₂ + 1) * 2 ^ (N - R.k₂) := by
        rw [← hd₂]
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
      have h1r : (q.2.1 : ℝ) + 1 ≤ ((R.a₂ : ℝ) + 1) * (2 : ℝ) ^ (N - R.k₂) := by
        exact_mod_cast h1
      have hp : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - R.k₂) * (2 : ℝ) ^ R.k₂ := by
        rw [← pow_add]; congr 1; omega
      rw [hp]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ R.k₂ by positivity]
    exact ⟨⟨by nlinarith [hxq.1.1], by nlinarith [hxq.1.2]⟩,
      ⟨by nlinarith [hxq.2.1], by nlinarith [hxq.2.2]⟩⟩
  have hsubC : (⋃ R ∈ H, rectOpen p s R) ⊆ ⋃ q ∈ pixSet N H, cellC q := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨R, hR, hxR⟩
    obtain ⟨hwf, hk₁, hk₂⟩ := hH R hR
    have hxB := rectOpen_subset_box hs hwf hxR
    set t₁ := (x.1 - p) / s
    set t₂ := (x.2 - p) / s
    have ht₁ : 0 < t₁ ∧ t₁ < 1 :=
      ⟨div_pos (by linarith [hxB.1.1]) hs, (div_lt_one hs).mpr (by linarith [hxB.1.2])⟩
    have ht₂ : 0 < t₂ ∧ t₂ < 1 :=
      ⟨div_pos (by linarith [hxB.2.1]) hs, (div_lt_one hs).mpr (by linarith [hxB.2.2])⟩
    have ht₁0 : 0 < t₁ := ht₁.1
    have ht₂0 : 0 < t₂ := ht₂.1
    set i₁ := ⌊t₁ * (2 : ℝ) ^ N⌋₊
    set i₂ := ⌊t₂ * (2 : ℝ) ^ N⌋₊
    have hi₁ : i₁ < 2 ^ N := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      simpa using mul_lt_of_lt_one_left (show (0 : ℝ) < (2 : ℝ) ^ N by positivity) ht₁.2
    have hi₂ : i₂ < 2 ^ N := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      simpa using mul_lt_of_lt_one_left (show (0 : ℝ) < (2 : ℝ) ^ N by positivity) ht₂.2
    let q : Fin (2 ^ N) × Fin (2 ^ N) := (⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩)
    have hd₁ : i₁ / 2 ^ (N - R.k₁) = R.a₁ := by
      have hp : (2 : ℝ) ^ N = (2 : ℝ) ^ R.k₁ * (2 : ℝ) ^ (N - R.k₁) := by
        rw [← pow_add]; congr 1; omega
      have hlo : R.a₁ * 2 ^ (N - R.k₁) ≤ i₁ := by
        refine Nat.le_floor ?_
        have : (R.a₁ : ℝ) / 2 ^ R.k₁ < t₁ := by
          dsimp [t₁]; rw [lt_div_iff₀ hs]; linarith [hxR.1.1]
        have := (div_lt_iff₀ (by positivity)).mp this
        push_cast; rw [hp]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (N - R.k₁) by positivity]
      have hhi : i₁ < (R.a₁ + 1) * 2 ^ (N - R.k₁) := by
        have hfl : (i₁ : ℝ) ≤ t₁ * (2 : ℝ) ^ N := Nat.floor_le (by positivity)
        have : t₁ < ((R.a₁ : ℝ) + 1) / 2 ^ R.k₁ := by
          dsimp [t₁]; rw [div_lt_iff₀ hs]; linarith [hxR.1.2]
        have := (lt_div_iff₀ (by positivity)).mp this
        have hlt : (i₁ : ℝ) < ((R.a₁ : ℝ) + 1) * (2 : ℝ) ^ (N - R.k₁) := by
          rw [hp] at hfl; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (N - R.k₁) by positivity]
        exact_mod_cast hlt
      exact Nat.div_eq_of_lt_le hlo hhi
    have hd₂ : i₂ / 2 ^ (N - R.k₂) = R.a₂ := by
      have hp : (2 : ℝ) ^ N = (2 : ℝ) ^ R.k₂ * (2 : ℝ) ^ (N - R.k₂) := by
        rw [← pow_add]; congr 1; omega
      have hlo : R.a₂ * 2 ^ (N - R.k₂) ≤ i₂ := by
        refine Nat.le_floor ?_
        have : (R.a₂ : ℝ) / 2 ^ R.k₂ < t₂ := by
          dsimp [t₂]; rw [lt_div_iff₀ hs]; linarith [hxR.2.1]
        have := (div_lt_iff₀ (by positivity)).mp this
        push_cast; rw [hp]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (N - R.k₂) by positivity]
      have hhi : i₂ < (R.a₂ + 1) * 2 ^ (N - R.k₂) := by
        have hfl : (i₂ : ℝ) ≤ t₂ * (2 : ℝ) ^ N := Nat.floor_le (by positivity)
        have : t₂ < ((R.a₂ : ℝ) + 1) / 2 ^ R.k₂ := by
          dsimp [t₂]; rw [div_lt_iff₀ hs]; linarith [hxR.2.2]
        have := (lt_div_iff₀ (by positivity)).mp this
        have hlt : (i₂ : ℝ) < ((R.a₂ : ℝ) + 1) * (2 : ℝ) ^ (N - R.k₂) := by
          rw [hp] at hfl; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (N - R.k₂) by positivity]
        exact_mod_cast hlt
      exact Nat.div_eq_of_lt_le hlo hhi
    refine mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, hR, hd₁, hd₂⟩, ?_⟩
    have h1a : (i₁ : ℝ) / 2 ^ N ≤ t₁ :=
      (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
    have h1b : t₁ < ((i₁ : ℝ) + 1) / 2 ^ N :=
      (lt_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _)
    have h2a : (i₂ : ℝ) / 2 ^ N ≤ t₂ :=
      (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
    have h2b : t₂ < ((i₂ : ℝ) + 1) / 2 ^ N :=
      (lt_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _)
    have hx1 : p + s * t₁ = x.1 := by dsimp [t₁]; field_simp; ring
    have hx2 : p + s * t₂ = x.2 := by dsimp [t₂]; field_simp; ring
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hdisjO : Set.Pairwise (pixSet N H : Set _) (Disjoint on cellO) := by
    intro q₁ _ q₂ _ hne
    change Disjoint (cellO q₁) (cellO q₂); rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have he1 : q₁.1 = q₂.1 := by
      ext; by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hr : ((q₁.1.1 : ℝ) + 1) / 2 ^ N ≤ (q₂.1.1 : ℝ) / 2 ^ N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
        nlinarith [hx₁.1.2, hx₂.1.1]
      · have hr : ((q₂.1.1 : ℝ) + 1) / 2 ^ N ≤ (q₁.1.1 : ℝ) / 2 ^ N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) (by positivity)
        nlinarith [hx₂.1.2, hx₁.1.1]
    have he2 : q₁.2 = q₂.2 := by
      ext; by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hr : ((q₁.2.1 : ℝ) + 1) / 2 ^ N ≤ (q₂.2.1 : ℝ) / 2 ^ N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
        nlinarith [hx₁.2.2, hx₂.2.1]
      · have hr : ((q₂.2.1 : ℝ) + 1) / 2 ^ N ≤ (q₁.2.1 : ℝ) / 2 ^ N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) (by positivity)
        nlinarith [hx₂.2.2, hx₁.2.1]
    exact Prod.ext he1 he2
  have hsumEq : ∑ _q ∈ pixSet N H, ENNReal.ofReal (s ^ 2 / (2 : ℝ) ^ (2 * N)) =
      ENNReal.ofReal (s ^ 2 * pixDensity N H) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; unfold pixDensity; ring
  apply le_antisymm
  · calc volume (⋃ R ∈ H, rectOpen p s R)
        ≤ volume (⋃ q ∈ pixSet N H, cellC q) := measure_mono hsubC
      _ ≤ ∑ q ∈ pixSet N H, volume (cellC q) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (s ^ 2 * pixDensity N H) := by simp_rw [hvolC]; exact hsumEq
  · calc ENNReal.ofReal (s ^ 2 * pixDensity N H)
        = ∑ q ∈ pixSet N H, volume (cellO q) := by simp_rw [hvolO]; exact hsumEq.symm
      _ = volume (⋃ q ∈ pixSet N H, cellO q) :=
          (measure_biUnion_finset hdisjO fun _ _ => (isOpen_Ioo.prod isOpen_Ioo).measurableSet).symm
      _ ≤ volume (⋃ R ∈ H, rectOpen p s R) := measure_mono hsubO

/-! ### Section 3: Extremal subfamily extraction at each scale `k` -/

private lemma exists_quilt (m : ℕ) :
    ∃ (N : ℕ) (F : Finset DRect), IsQuilt N F ∧
      0 < pixDensity N F ∧ pixDensity N F ≤ 4 / ((m : ℝ) + 4) :=
  ⟨qScale m, quilt m, quilt_isQuilt m, (quilt_pixDensity m).1, (quilt_pixDensity m).2⟩

private lemma exists_extremal_subfamily (k : ℕ) :
    ∃ (N : ℕ) (F G : Finset DRect) (M : ℝ),
      IsQuilt N F ∧ G ⊆ F ∧ G.Nonempty ∧ (k : ℝ) + 1 < M ∧ 0 < pixDensity N G ∧
      (∑ R ∈ G, R.area / M = pixDensity N G) ∧
      (∀ H : Finset DRect, H ⊆ G → ∑ R ∈ H, R.area / M ≤ pixDensity N H) := by
  set m := 4 * (k + 1)
  obtain ⟨N, F, hQ, hd_pos, hd_le⟩ := exists_quilt m
  have hFne : (F).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hQ.2.1; simp [h] at this
  let subs : Finset (Finset DRect) := (F).powerset.filter Finset.Nonempty
  have hFmem : F ∈ subs :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hFne⟩
  let ratio : Finset DRect → ℝ := fun H => (∑ R ∈ H, R.area) / pixDensity N H
  obtain ⟨G, hGs, hGmax⟩ := subs.exists_max_image ratio ⟨F, hFmem⟩
  rcases Finset.mem_filter.mp hGs with ⟨hGsub', hGne⟩
  have hGsub : G ⊆ F := Finset.mem_powerset.mp hGsub'
  have hdens_pos : ∀ H : Finset DRect, H ⊆ F → H.Nonempty → 0 < pixDensity N H := by
    intro H hHs ⟨R, hR⟩
    have hvol := volume_biUnion_rectOpen (N := N) (p := 0) (fun S hS => hQ.1 S (hHs hS)) zero_lt_one
    have hle : volume (rectOpen 0 1 R) ≤ volume (⋃ S ∈ H, rectOpen 0 1 S) :=
      measure_mono (subset_biUnion_of_mem hR)
    rw [volume_rectOpen zero_lt_one, hvol, one_pow, one_mul, one_mul] at hle
    have hpos : 0 < R.area := by unfold DRect.area; positivity
    have hnn : 0 ≤ pixDensity N H := by unfold pixDensity; positivity
    exact lt_of_lt_of_le hpos ((ENNReal.ofReal_le_ofReal_iff hnn).mp hle)
  have hGd : 0 < pixDensity N G := hdens_pos G hGsub hGne
  set M := ratio G
  have hMk : (k : ℝ) + 1 < M := by
    have h1 : ratio (F) ≤ M := hGmax (F) hFmem
    have h2 : (k : ℝ) + 1 < ratio (F) := by
      dsimp [ratio]; rw [hQ.2.1, lt_div_iff₀ hd_pos]
      have hlt : 4 / ((m : ℝ) + 4) < 1 / ((k : ℝ) + 1) := by
        dsimp [m]; push_cast
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have := mul_lt_mul_of_pos_left (lt_of_le_of_lt hd_le hlt)
        (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
      rw [mul_one_div_cancel (show (k : ℝ) + 1 ≠ 0 by positivity)] at this; linarith
    exact lt_of_lt_of_le h2 h1
  have hMpos : 0 < M := by linarith
  refine ⟨N, F, G, M, hQ, hGsub, hGne, hMk, hGd, ?_, ?_⟩
  · rw [← Finset.sum_div, div_eq_iff hMpos.ne', mul_comm]
    exact (div_mul_cancel₀ _ hGd.ne').symm
  · intro H hHG
    by_cases hHne : H.Nonempty
    · have hHd := hdens_pos H (hHG.trans hGsub) hHne
      have hle : ratio H ≤ M :=
        hGmax H (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hHG.trans hGsub), hHne⟩)
      rw [← Finset.sum_div, div_le_iff₀ hMpos, mul_comm]
      exact (div_le_iff₀ hHd).mp hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hHne, Finset.sum_empty]
      unfold pixDensity; positivity

/-! ### Section 4: Centered Hardy–Littlewood and iterated strong maximal `L²` bounds -/

private lemma emul_le {a b : ENNReal} (h : a ≤ b) (c : ENNReal) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h bot_le

private lemma mul_div_cancel_left_ennreal {a : ENNReal} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (b : ENNReal) : a * b / a = b := by
  rw [mul_comm, ENNReal.mul_div_cancel_right ha0 hat]

private lemma zpow_two_succ (n : ℤ) : (2 : ENNReal) ^ n = 2 * (2 : ENNReal) ^ (n - 1) := by
  have h : n = 1 + (n - 1) := by ring
  conv_lhs => rw [h]
  rw [ENNReal.zpow_add (by norm_num) ENNReal.ofNat_ne_top, zpow_one]

private noncomputable def hlAvg (f : ℝ → ENNReal) (r x : ℝ) : ENNReal :=
  (∫⁻ u in Ioo (x - r) (x + r), f u) / ENNReal.ofReal (2 * r)

private noncomputable def hlMax (f : ℝ → ENNReal) (x : ℝ) : ENNReal :=
  ⨆ q : {q : ℚ // 0 < q}, hlAvg f (q.1 : ℝ) x

private lemma hlAvg_le_hlMax (f : ℝ → ENNReal) (q : ℚ) (hq : 0 < q) (x : ℝ) :
    hlAvg f (q : ℝ) x ≤ hlMax f x :=
  le_iSup (fun r : {r : ℚ // 0 < r} => hlAvg f (r.1 : ℝ) x) ⟨q, hq⟩

private lemma isOpen_lt_hlMax {f : ℝ → ENNReal} (hf : Measurable f) (t : ENNReal) :
    IsOpen {x : ℝ | t < hlMax f x} := by
  have hEq : {x : ℝ | t < hlMax f x} =
      ⋃ q : {q : ℚ // 0 < q}, {x : ℝ | t < hlAvg f (q.1 : ℝ) x} := by
    ext x; simp [hlMax, lt_iSup_iff]
  rw [hEq]
  refine isOpen_iUnion fun q => ?_
  set r : ℝ := (q.1 : ℝ)
  have hr : 0 < r := Rat.cast_pos.mpr q.2
  have hc0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hct : ENNReal.ofReal (2 * r) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  dsimp [hlAvg] at hx₀
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct)] at hx₀
  have hsup : (⨆ n : ℕ,
      ∫⁻ u in Ioo (x₀ - r + r / ((n : ℝ) + 2)) (x₀ + r - r / ((n : ℝ) + 2)), f u) =
      ∫⁻ u in Ioo (x₀ - r) (x₀ + r), f u := by
    let s : ℕ → Set ℝ := fun n => Ioo (x₀ - r + r / ((n : ℝ) + 2)) (x₀ + r - r / ((n : ℝ) + 2))
    have hmono : Monotone s := by
      intro a b hab
      have hd : r / ((b : ℝ) + 2) ≤ r / ((a : ℝ) + 2) :=
        div_le_div_of_nonneg_left hr.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hab 2)
      exact Ioo_subset_Ioo (by linarith) (by linarith)
    have hunion : (⋃ n, s n) = Ioo (x₀ - r) (x₀ + r) := by
      ext u; simp only [s, mem_iUnion, mem_Ioo]
      constructor
      · rintro ⟨n, h1, h2⟩
        have hp : 0 < r / ((n : ℝ) + 2) := by positivity
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        set δ := min (u - (x₀ - r)) ((x₀ + r) - u)
        have hδ : 0 < δ := lt_min (by linarith) (by linarith)
        obtain ⟨n, hn⟩ := exists_nat_gt (r / δ)
        have hlt : r / ((n : ℝ) + 2) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hδ).mp (lt_trans hn (by linarith : (n : ℝ) < (n : ℝ) + 2))
          linarith
        exact ⟨n, by linarith [min_le_left (u - (x₀ - r)) ((x₀ + r) - u)],
          by linarith [min_le_right (u - (x₀ - r)) ((x₀ + r) - u)]⟩
    have hind : ∀ w : Set ℝ, MeasurableSet w → ∫⁻ u in w, f u = ∫⁻ u, w.indicator f u :=
      fun w hw => (lintegral_indicator hw f).symm
    simp_rw [hind _ measurableSet_Ioo]
    have hsup_pt : (fun u => (Ioo (x₀ - r) (x₀ + r)).indicator f u) =
        fun u => ⨆ n, (s n).indicator f u := by
      funext u
      by_cases hu : u ∈ Ioo (x₀ - r) (x₀ + r)
      · rw [indicator_of_mem hu]; symm; apply le_antisymm
        · exact iSup_le fun n => indicator_le_self _ _ u
        · rw [← hunion] at hu; rcases mem_iUnion.mp hu with ⟨n, hn⟩
          exact le_trans (by simp [hn]) (le_iSup (fun k => (s k).indicator f u) n)
      · have hnot : ∀ n, u ∉ s n := fun n hn => hu (hunion ▸ mem_iUnion.mpr ⟨n, hn⟩)
        simp [hu, hnot]
    rw [hsup_pt]
    exact (lintegral_iSup (fun _ => hf.indicator measurableSet_Ioo)
      (fun _ _ hab u => indicator_le_indicator_of_subset (hmono hab) (fun _ => bot_le) u)).symm
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hsup.symm ▸ hx₀)
  set δ := r / ((n : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  refine ⟨Ioo (x₀ - δ) (x₀ + δ), ?_, isOpen_Ioo, by linarith, by linarith⟩
  intro x hx
  dsimp [hlAvg]
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct)]
  exact lt_of_lt_of_le hn
    (lintegral_mono_set (Ioo_subset_Ioo (by linarith [hx.2]) (by linarith [hx.1])))

private lemma measurable_hlMax {f : ℝ → ENNReal} (hf : Measurable f) : Measurable (hlMax f) :=
  measurable_of_Ioi fun t => (isOpen_lt_hlMax hf t).measurableSet

private lemma measurable_hlMax_snd {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    Measurable (fun p : ℝ × ℝ => hlMax (fun v => F (p.1, v)) p.2) := by
  refine Measurable.iSup fun q => ?_
  refine Measurable.div_const ?_ _
  have h1 : Measurable (fun pv : (ℝ × ℝ) × ℝ =>
      (Ioo (-(q.1 : ℝ)) (q.1 : ℝ)).indicator (fun w => F (pv.1.1, pv.1.2 + w)) pv.2) := by
    refine Measurable.indicator ?_ (measurableSet_Ioo.preimage measurable_snd)
    exact hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
  have hEq : (fun p : ℝ × ℝ => ∫⁻ v in Ioo (p.2 - (q.1 : ℝ)) (p.2 + (q.1 : ℝ)), F (p.1, v)) =
      fun p : ℝ × ℝ =>
        ∫⁻ w, (Ioo (-(q.1 : ℝ)) (q.1 : ℝ)).indicator (fun w => F (p.1, p.2 + w)) w := by
    funext p
    rw [← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_left_eq_self _ p.2]
    congr 1; funext w
    by_cases hw : w ∈ Ioo (-(q.1 : ℝ)) (q.1 : ℝ)
    · have hw' : p.2 + w ∈ Ioo (p.2 - (q.1 : ℝ)) (p.2 + (q.1 : ℝ)) :=
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      simp [hw, hw']
    · have hw' : p.2 + w ∉ Ioo (p.2 - (q.1 : ℝ)) (p.2 + (q.1 : ℝ)) := fun h =>
        hw ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [hw, hw']
  rw [hEq]
  exact h1.lintegral_prod_right'

private lemma finite_vitali (B : Finset (ℝ × ℝ)) (hB : ∀ p ∈ B, 0 < p.2) :
    ∃ G ⊆ B,
      Set.Pairwise (G : Set (ℝ × ℝ)) (fun p q =>
        Disjoint (Ioo (p.1 - p.2) (p.1 + p.2)) (Ioo (q.1 - q.2) (q.1 + q.2))) ∧
      (⋃ p ∈ B, Ioo (p.1 - p.2) (p.1 + p.2)) ⊆
        ⋃ p ∈ G, Ioo (p.1 - 3 * p.2) (p.1 + 3 * p.2) := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | h n ih =>
    by_cases hne : B.Nonempty
    · obtain ⟨p, hpB, hpmax⟩ := B.exists_max_image Prod.snd hne
      let B' := B.filter fun q =>
        Disjoint (Ioo (p.1 - p.2) (p.1 + p.2)) (Ioo (q.1 - q.2) (q.1 + q.2))
      have hpnot : p ∉ B' := by
        intro hm
        have hd := (Finset.mem_filter.mp hm).2
        have hpos := hB p hpB
        have hpm : p.1 ∈ Ioo (p.1 - p.2) (p.1 + p.2) := ⟨by linarith, by linarith⟩
        exact Set.disjoint_left.mp hd hpm hpm
      have hlt : B'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hpnot (h hpB)⟩
      obtain ⟨G', hG'sub, hG'disj, hG'cov⟩ :=
        ih B'.card hlt B' (fun q hq => hB q (Finset.filter_subset _ _ hq)) rfl
      refine ⟨insert p G',
        Finset.insert_subset_iff.mpr ⟨hpB, hG'sub.trans (Finset.filter_subset _ _)⟩,
        ?_, ?_⟩
      · rw [Finset.coe_insert]
        rw [Set.pairwise_insert]
        exact ⟨hG'disj, fun q hq _ =>
          ⟨(Finset.mem_filter.mp (hG'sub hq)).2, (Finset.mem_filter.mp (hG'sub hq)).2.symm⟩⟩
      · intro x hx
        rcases mem_iUnion₂.mp hx with ⟨q, hqB, hxq⟩
        by_cases hq' : q ∈ B'
        · have := hG'cov (mem_iUnion₂.mpr ⟨q, hq', hxq⟩)
          rcases mem_iUnion₂.mp this with ⟨g, hg, hxg⟩
          exact mem_iUnion₂.mpr ⟨g, Finset.mem_insert_of_mem hg, hxg⟩
        · have hnd : ¬ Disjoint (Ioo (p.1 - p.2) (p.1 + p.2)) (Ioo (q.1 - q.2) (q.1 + q.2)) :=
            fun hd => hq' (Finset.mem_filter.mpr ⟨hqB, hd⟩)
          obtain ⟨y, hyp, hyq⟩ := Set.not_disjoint_iff.mp hnd
          have hrle : q.2 ≤ p.2 := hpmax q hqB
          exact mem_iUnion₂.mpr ⟨p, Finset.mem_insert_self _ _,
            by linarith [hxq.1, hyp.1, hyq.2], by linarith [hxq.2, hyp.2, hyq.1]⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, Subset.rfl, by simp, by simp⟩

private lemma hlMax_weak_one {f : ℝ → ENNReal} (hf : Measurable f) {t : ENNReal}
    (ht0 : 0 < t) (htt : t ≠ ⊤) :
    volume {x : ℝ | t < hlMax f x} ≤ 3 * (∫⁻ u, f u) / t := by
  classical
  set U := {x : ℝ | t < hlMax f x}
  have hUopen : IsOpen U := isOpen_lt_hlMax hf t
  have hcpt : ∀ K : Set ℝ, IsCompact K → K ⊆ U → volume K ≤ 3 * (∫⁻ u, f u) / t := by
    intro K hK hKU
    have hcov : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ (x ∈ K → t < hlAvg f r x) := by
      intro x
      by_cases hx : x ∈ K
      · have hU : t < hlMax f x := hKU hx
        obtain ⟨q, hq⟩ := lt_iSup_iff.mp hU
        exact ⟨(q.1 : ℝ), Rat.cast_pos.mpr q.2, fun _ => hq⟩
      · exact ⟨1, zero_lt_one, fun h => (hx h).elim⟩
    choose r hrpos hravg using hcov
    obtain ⟨F, hFK, hFcov⟩ := hK.elim_nhds_subcover (fun x => Ioo (x - r x) (x + r x))
      (fun x _ => isOpen_Ioo.mem_nhds (show x ∈ Ioo (x - r x) (x + r x) from
        ⟨by linarith [hrpos x], by linarith [hrpos x]⟩))
    let B : Finset (ℝ × ℝ) := F.image fun x => (x, r x)
    have hBpos : ∀ p ∈ B, 0 < p.2 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      exact hrpos x
    have hBavg : ∀ p ∈ B,
        t * ENNReal.ofReal (2 * p.2) ≤ ∫⁻ u in Ioo (p.1 - p.2) (p.1 + p.2), f u := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      have hc0 : ENNReal.ofReal (2 * r x) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by linarith [hrpos x])).ne'
      exact ((ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)).mp
        (hravg x (hFK x hx))).le
    obtain ⟨G, hGB, hGdisj, hGcov⟩ := finite_vitali B hBpos
    have hKB : K ⊆ ⋃ p ∈ G, Ioo (p.1 - 3 * p.2) (p.1 + 3 * p.2) := by
      refine hFcov.trans (Subset.trans (fun y hy => ?_) hGcov)
      rcases mem_iUnion₂.mp hy with ⟨x, hxF, hyx⟩
      exact mem_iUnion₂.mpr ⟨(x, r x), Finset.mem_image_of_mem _ hxF, hyx⟩
    calc volume K
        ≤ ∑ p ∈ G, volume (Ioo (p.1 - 3 * p.2) (p.1 + 3 * p.2)) :=
          (measure_mono hKB).trans (measure_biUnion_finset_le _ _)
      _ = 3 * ∑ p ∈ G, ENNReal.ofReal (2 * p.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Real.volume_Ioo, show p.1 + 3 * p.2 - (p.1 - 3 * p.2) = 3 * (2 * p.2) by ring,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ = 3 * (t * ∑ p ∈ G, ENNReal.ofReal (2 * p.2)) / t := by
          rw [← mul_assoc, mul_comm 3 t, mul_assoc, mul_div_cancel_left_ennreal ht0.ne' htt]
      _ ≤ 3 * (∑ p ∈ G, ∫⁻ u in Ioo (p.1 - p.2) (p.1 + p.2), f u) / t := by
          rw [Finset.mul_sum]
          exact ENNReal.div_le_div_right
            (emul_le (Finset.sum_le_sum fun p hp => hBavg p (hGB hp)) _) _
      _ = 3 * (∫⁻ u in ⋃ p ∈ G, Ioo (p.1 - p.2) (p.1 + p.2), f u) / t := by
          rw [lintegral_biUnion_finset hGdisj fun _ _ => measurableSet_Ioo]
      _ ≤ 3 * (∫⁻ u, f u) / t :=
          ENNReal.div_le_div_right (emul_le (setLIntegral_le_lintegral _ _) _) _
  let K : ℕ → Set ℝ := fun n =>
    {x ∈ Icc (-(n : ℝ)) n | ∀ y, y ∉ U → (1 : ℝ) / ((n : ℝ) + 1) ≤ |x - y|}
  have hKmono : Monotone K := by
    intro a b hab x hx
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    refine ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, fun y hy =>
      le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) (hx.2 y hy)⟩
  have hKunion : (⋃ n, K n) = U := by
    ext x; simp only [K, mem_iUnion]
    constructor
    · rintro ⟨n, _, h2⟩
      by_contra hx
      have := h2 x hx
      rw [sub_self, abs_zero] at this
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUopen x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (max |x| (1 / ε))
      have hxabs : |x| < n := lt_of_le_of_lt (le_max_left _ _) hn
      have hεn : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp
          (lt_of_le_of_lt (le_max_right _ _) (lt_trans hn (by linarith : (n : ℝ) < (n : ℝ) + 1)))
        linarith
      refine ⟨n, (abs_le.mp hxabs.le), fun y hy => ?_⟩
      by_contra hlt; push Not at hlt
      exact hy (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; linarith))
  have hKcpt : ∀ n, IsCompact (K n) := by
    intro n
    refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h => h.1)
    have hEq : K n = Icc (-(n : ℝ)) n ∩
        ⋂ y, ⋂ (_ : y ∉ U), {x : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x - y|} := by
      ext x; simp [K]
    rw [hEq]
    exact isClosed_Icc.inter (isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  rw [← hKunion, hKmono.measure_iUnion]
  exact iSup_le fun n => hcpt (K n) (hKcpt n) ((subset_iUnion K n).trans hKunion.le)

private lemma exists_dyadic_bracket {a : ENNReal} (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    ∃ n : ℤ, (2 : ENNReal) ^ (n - 1) < a ∧ a ≤ (2 : ENNReal) ^ n := by
  set r := a.toReal
  have hr : 0 < r := ENNReal.toReal_pos ha0 hat
  obtain ⟨M, hM⟩ := exists_nat_gt r
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / r)
  have htwo_eq : ∀ z : ℤ, ENNReal.ofReal ((2 : ℝ) ^ z) = (2 : ENNReal) ^ z := by
    intro z
    cases z with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast,
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    | negSucc m =>
      rw [zpow_negSucc, zpow_negSucc, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hex : ∃ k : ℕ, r ≤ (2 : ℝ) ^ (-(L : ℤ) + (k : ℤ)) := by
    refine ⟨L + M, ?_⟩
    have : -(L : ℤ) + ((L + M : ℕ) : ℤ) = (M : ℤ) := by push_cast; ring
    rw [this, zpow_natCast]
    exact hM.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le)
  classical
  set k := Nat.find hex
  have hk_le : r ≤ (2 : ℝ) ^ (-(L : ℤ) + (k : ℤ)) := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, Nat.cast_zero, add_zero, zpow_neg, zpow_natCast, ← one_div] at hk_le
    have hL2 : (1 : ℝ) / r < (2 : ℝ) ^ L :=
      lt_trans hL (by exact_mod_cast Nat.lt_two_pow_self (n := L))
    have : (1 : ℝ) / (2 : ℝ) ^ L < r := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hr).mp hL2; linarith
    linarith
  have hk_gt : (2 : ℝ) ^ (-(L : ℤ) + (k : ℤ) - 1) < r := by
    have hmin := not_le.mp (Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos))
    have he : -(L : ℤ) + ((k - 1 : ℕ) : ℤ) = -(L : ℤ) + (k : ℤ) - 1 := by omega
    rwa [he] at hmin
  refine ⟨-(L : ℤ) + (k : ℤ), ?_, ?_⟩
  · rw [← htwo_eq, ← ENNReal.ofReal_toReal hat]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hk_gt
  · rw [← htwo_eq, ← ENNReal.ofReal_toReal hat]
    exact ENNReal.ofReal_le_ofReal hk_le

private lemma dyadic_sq_le (a : ENNReal) :
    a ^ 2 ≤ 4 * ∑' n : ℤ, ((2 : ENNReal) ^ n) ^ 2 * (if (2 : ENNReal) ^ n < a then 1 else 0) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hat : a = ⊤
  · subst hat
    have hge : (⊤ : ENNReal) ≤
        ∑' n : ℤ, ((2 : ENNReal) ^ n) ^ 2 *
          (if (2 : ENNReal) ^ n < ⊤ then (1 : ENNReal) else 0) := by
      calc (⊤ : ENNReal) = ∑' _k : ℕ, (1 : ENNReal) :=
            (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
        _ ≤ ∑' k : ℕ, ((2 : ENNReal) ^ (k : ℤ)) ^ 2 *
              (if (2 : ENNReal) ^ (k : ℤ) < ⊤ then (1 : ENNReal) else 0) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            have hlt : (2 : ENNReal) ^ (k : ℤ) < ⊤ :=
              (ENNReal.zpow_ne_top (by norm_num) ENNReal.ofNat_ne_top _).lt_top
            rw [if_pos hlt, mul_one, zpow_natCast]
            exact one_le_pow₀ (one_le_pow₀ (by norm_num))
        _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (Nat.cast_injective (R := ℤ)) _
    rw [top_unique hge]; simp
  · obtain ⟨n, hgt, hle⟩ := exists_dyadic_bracket ha0 hat
    have hterm : ((2 : ENNReal) ^ (n - 1)) ^ 2 ≤
        ∑' m : ℤ, ((2 : ENNReal) ^ m) ^ 2 * (if (2 : ENNReal) ^ m < a then 1 else 0) := by
      calc ((2 : ENNReal) ^ (n - 1)) ^ 2
          = ((2 : ENNReal) ^ (n - 1)) ^ 2 * (if (2 : ENNReal) ^ (n - 1) < a then 1 else 0) := by
            simp [hgt]
        _ ≤ _ := ENNReal.le_tsum (n - 1)
    have h2 : (2 : ENNReal) ^ n = 2 * (2 : ENNReal) ^ (n - 1) := zpow_two_succ n
    calc a ^ 2 ≤ ((2 : ENNReal) ^ n) ^ 2 := pow_le_pow_left' hle 2
      _ = 4 * ((2 : ENNReal) ^ (n - 1)) ^ 2 := by rw [h2, mul_pow]; ring
      _ ≤ _ := emul_le hterm 4

private lemma dyadic_tail_le (b : ENNReal) :
    ∑' n : ℤ, (2 : ENNReal) ^ n * (if (2 : ENNReal) ^ (n - 1) < b then 1 else 0) ≤ 4 * b := by
  by_cases hb0 : b = 0
  · simp [hb0]
  by_cases hbt : b = ⊤
  · simp [hbt]
  obtain ⟨N, hgt, hle⟩ := exists_dyadic_bracket hb0 hbt
  let g : ℤ → ENNReal := fun n =>
    (2 : ENNReal) ^ n * (if (2 : ENNReal) ^ (n - 1) < b then 1 else 0)
  have hre : ∑' n : ℤ, g n = ∑' z : ℤ, g (N - z) :=
    ((Equiv.subLeft N).tsum_eq g).symm
  have hsplit : ∑' z : ℤ, g (N - z) ≤ ∑' k : ℕ, g (N - (k : ℤ)) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    let Spos : Finset ℤ := S.filter (0 ≤ ·)
    have hsum1 : ∑ z ∈ S, g (N - z) = ∑ z ∈ Spos, g (N - z) := by
      refine (Finset.sum_filter_of_ne (p := (0 ≤ ·)) fun z _ hgz => ?_).symm
      by_contra hneg
      have hlt : (2 : ENNReal) ^ (N - z - 1) < (2 : ENNReal) ^ N := by
        by_contra hge
        have : ¬ (2 : ENNReal) ^ (N - z - 1) < b := fun h => hge (lt_of_lt_of_le h hle)
        exact hgz (by simp [g, this])
      have hk : 0 ≤ N - z - 1 - N := by omega
      have hmono : (2 : ENNReal) ^ N ≤ (2 : ENNReal) ^ (N - z - 1) := by
        have he : N - z - 1 = N + (N - z - 1 - N) := by ring
        rw [he, ENNReal.zpow_add (by norm_num) ENNReal.ofNat_ne_top]
        lift (N - z - 1 - N) to ℕ using hk with m
        rw [zpow_natCast]
        exact le_mul_of_one_le_right' (one_le_pow₀ (by norm_num))
      exact not_le_of_gt hlt hmono
    rw [hsum1]
    have hsum2 : ∑ z ∈ Spos, g (N - z) = ∑ k ∈ Spos.image Int.toNat, g (N - (k : ℤ)) := by
      refine Finset.sum_bij (fun z _ => z.toNat) (fun z hz => Finset.mem_image_of_mem _ hz)
        (fun z₁ hz₁ z₂ hz₂ h => ?_) (fun k hk => ?_) (fun z hz => ?_)
      · have h1 := (Finset.mem_filter.mp hz₁).2; have h2 := (Finset.mem_filter.mp hz₂).2; omega
      · rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
      · rw [Int.toNat_of_nonneg (Finset.mem_filter.mp hz).2]
    rw [hsum2]
    exact ENNReal.sum_le_tsum _
  change ∑' n : ℤ, g n ≤ 4 * b
  rw [hre]; refine hsplit.trans ?_
  calc ∑' k : ℕ, g (N - (k : ℤ))
      ≤ ∑' k : ℕ, (2 : ENNReal) ^ N * ((2 : ENNReal)⁻¹) ^ k := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have h1 : g (N - (k : ℤ)) ≤ (2 : ENNReal) ^ (N - (k : ℤ)) := by
          dsimp [g]; split_ifs <;> simp
        refine h1.trans_eq ?_
        rw [sub_eq_add_neg, ENNReal.zpow_add (by norm_num) ENNReal.ofNat_ne_top,
          ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]
    _ = (2 : ENNReal) ^ N * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          show (1 : ENNReal) - 2⁻¹ = 2⁻¹ by norm_num, inv_inv]
    _ = 4 * (2 : ENNReal) ^ (N - 1) := by
        rw [zpow_two_succ N]; ring
    _ ≤ 4 * b := emul_le hgt.le 4

private lemma hlMax_sub_trunc (f : ℝ → ENNReal) {s : ENNReal} (hst : s ≠ ⊤)
    {x : ℝ} (hx : 2 * s < hlMax f x) :
    s < hlMax ({u : ℝ | s < f u}.indicator f) x := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.mp hx
  refine lt_iSup_iff.mpr ⟨q, ?_⟩
  set r : ℝ := (q.1 : ℝ)
  have hr : 0 < r := Rat.cast_pos.mpr q.2
  have hc0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hct : ENNReal.ofReal (2 * r) ≠ ⊤ := ENNReal.ofReal_ne_top
  let g := {u : ℝ | s < f u}.indicator f
  have hpw : ∀ u, f u ≤ s + g u := by
    intro u; dsimp [g]
    by_cases hu : s < f u
    · rw [indicator_of_mem (show u ∈ {v | s < f v} from hu)]; exact le_add_self
    · rw [indicator_of_notMem (show u ∉ {v | s < f v} from hu), add_zero]; exact not_lt.mp hu
  have hint : ∫⁻ u in Ioo (x - r) (x + r), f u ≤
      s * ENNReal.ofReal (2 * r) + ∫⁻ u in Ioo (x - r) (x + r), g u := by
    calc ∫⁻ u in Ioo (x - r) (x + r), f u
        ≤ ∫⁻ u in Ioo (x - r) (x + r), (s + g u) := lintegral_mono hpw
      _ = (∫⁻ _u in Ioo (x - r) (x + r), s) + ∫⁻ u in Ioo (x - r) (x + r), g u :=
          lintegral_add_left measurable_const g
      _ = s * ENNReal.ofReal (2 * r) + ∫⁻ u in Ioo (x - r) (x + r), g u := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Real.volume_Ioo, show x + r - (x - r) = 2 * r by ring]
  dsimp [hlAvg] at hq ⊢
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hct)] at hq ⊢
  have hlt := lt_of_lt_of_le hq hint
  rw [two_mul, add_mul] at hlt
  have hfin : s * ENNReal.ofReal (2 * r) ≠ ⊤ := ENNReal.mul_ne_top hst hct
  exact (ENNReal.add_lt_add_iff_left hfin).mp hlt

private lemma hlMax_l2 {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ x, hlMax f x ^ 2 ≤ ((96 : ℕ) : ENNReal) * ∫⁻ u, f u ^ 2 := by
  have h20 : ∀ n : ℤ, (2 : ENNReal) ^ n ≠ 0 := by
    intro n; cases n <;> simp
  have h2t : ∀ n : ℤ, (2 : ENNReal) ^ n ≠ ⊤ :=
    ENNReal.zpow_ne_top (by norm_num) ENNReal.ofNat_ne_top
  have h2s : ∀ n : ℤ, (2 : ENNReal) ^ n = 2 * (2 : ENNReal) ^ (n - 1) := zpow_two_succ
  have hmM : Measurable (hlMax f) := measurable_hlMax hf
  calc ∫⁻ x, hlMax f x ^ 2
      ≤ ∫⁻ x, 4 * ∑' n : ℤ, ((2 : ENNReal) ^ n) ^ 2 *
          (if (2 : ENNReal) ^ n < hlMax f x then 1 else 0) :=
        lintegral_mono fun x => dyadic_sq_le (hlMax f x)
    _ = 4 * ∑' n : ℤ, ((2 : ENNReal) ^ n) ^ 2 * volume {x : ℝ | (2 : ENNReal) ^ n < hlMax f x} := by
        rw [lintegral_const_mul' 4 _ ENNReal.ofNat_ne_top,
          lintegral_tsum (f := fun n x => ((2 : ENNReal) ^ n) ^ 2 *
            (if (2 : ENNReal) ^ n < hlMax f x then (1 : ENNReal) else 0))
            (fun n => (measurable_const.mul
              (Measurable.ite (measurableSet_lt measurable_const hmM)
                measurable_const measurable_const)).aemeasurable)]
        refine congrArg (4 * ·) (tsum_congr fun n => ?_)
        rw [lintegral_const_mul _ (Measurable.ite (measurableSet_lt measurable_const hmM)
          measurable_const measurable_const)]
        have : (fun x : ℝ => if (2 : ENNReal) ^ n < hlMax f x then (1 : ENNReal) else 0) =
            {x : ℝ | (2 : ENNReal) ^ n < hlMax f x}.indicator 1 := by
          funext x; simp [Set.indicator_apply]
        rw [this, lintegral_indicator_one (isOpen_lt_hlMax hf _).measurableSet]
    _ ≤ 4 * ∑' n : ℤ, 6 * (2 : ENNReal) ^ n *
          ∫⁻ u, {u : ℝ | (2 : ENNReal) ^ (n - 1) < f u}.indicator f u := by
        refine emul_le (ENNReal.tsum_le_tsum fun n => ?_) 4
        have hsub : {x : ℝ | (2 : ENNReal) ^ n < hlMax f x} ⊆
            {x : ℝ | (2 : ENNReal) ^ (n - 1) <
              hlMax ({u : ℝ | (2 : ENNReal) ^ (n - 1) < f u}.indicator f) x} := fun x hx =>
          hlMax_sub_trunc f (h2t _) (by rwa [← h2s n])
        have hw := (measure_mono hsub).trans
          (hlMax_weak_one (hf.indicator (measurableSet_lt measurable_const hf))
            (pos_iff_ne_zero.mpr (h20 _)) (h2t _))
        calc ((2 : ENNReal) ^ n) ^ 2 * volume {x : ℝ | (2 : ENNReal) ^ n < hlMax f x}
            ≤ ((2 : ENNReal) ^ n) ^ 2 *
                (3 * (∫⁻ u, {u : ℝ | (2 : ENNReal) ^ (n - 1) < f u}.indicator f u) /
                  (2 : ENNReal) ^ (n - 1)) := emul_le hw _
          _ = 6 * (2 : ENNReal) ^ n *
                ∫⁻ u, {u : ℝ | (2 : ENNReal) ^ (n - 1) < f u}.indicator f u := by
              set s := (2 : ENNReal) ^ (n - 1)
              set I := ∫⁻ u, {u : ℝ | s < f u}.indicator f u
              have hcan : s * (3 * I / s) = 3 * I :=
                ENNReal.mul_div_cancel (h20 _) (h2t _)
              rw [h2s n, show (2 * s) ^ 2 = 4 * s * s by ring, mul_assoc (4 * s) s, hcan]
              ring
    _ = 24 * ∫⁻ u, f u *
          ∑' n : ℤ, (2 : ENNReal) ^ n * (if (2 : ENNReal) ^ (n - 1) < f u then 1 else 0) := by
        have hstep : ∀ n : ℤ, 6 * (2 : ENNReal) ^ n *
            (∫⁻ u, {u : ℝ | (2 : ENNReal) ^ (n - 1) < f u}.indicator f u) =
            6 * ∫⁻ u, f u * ((2 : ENNReal) ^ n *
              (if (2 : ENNReal) ^ (n - 1) < f u then 1 else 0)) := by
          intro n
          rw [mul_assoc,
            ← lintegral_const_mul _ (hf.indicator (measurableSet_lt measurable_const hf))]
          refine congrArg (6 * ·) (lintegral_congr fun u => ?_)
          by_cases hu : (2 : ENNReal) ^ (n - 1) < f u
          · simp [hu, mul_comm]
          · simp [hu]
        simp_rw [hstep]
        rw [ENNReal.tsum_mul_left, ← mul_assoc, show (4 : ENNReal) * 6 = 24 by norm_num]
        refine congrArg (24 * ·) ?_
        have hts := lintegral_tsum (μ := volume)
          (f := fun (n : ℤ) (u : ℝ) => f u * ((2 : ENNReal) ^ n *
            (if (2 : ENNReal) ^ (n - 1) < f u then (1 : ENNReal) else 0)))
          (fun n => (hf.mul (measurable_const.mul
            (Measurable.ite (measurableSet_lt measurable_const hf)
              measurable_const measurable_const))).aemeasurable)
        rw [← hts]
        exact lintegral_congr fun u => by rw [ENNReal.tsum_mul_left]
    _ ≤ 24 * ∫⁻ u, f u * (4 * f u) :=
        emul_le (lintegral_mono fun u => emul_le (dyadic_tail_le (f u)) _) 24
    _ = ((96 : ℕ) : ENNReal) * ∫⁻ u, f u ^ 2 := by
        have : (fun u => f u * (4 * f u)) = fun u => 4 * f u ^ 2 := by funext u; ring
        rw [this, lintegral_const_mul _ (hf.pow_const 2), ← mul_assoc]; norm_num

private noncomputable def strongMax (E : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ENNReal :=
  hlMax (fun u => hlMax (fun v => E.indicator (fun _ => (1 : ENNReal)) (u, v)) p.2) p.1

private lemma iterated_l2 {F : ℝ × ℝ → ENNReal} (hF : Measurable F) :
    let G : ℝ × ℝ → ENNReal := fun p => hlMax (fun v => F (p.1, v)) p.2
    ∫⁻ y, ∫⁻ x, hlMax (fun u => G (u, y)) x ^ 2 ≤
      ((96 : ℕ) : ENNReal) * ((96 : ℕ) : ENNReal) * ∫⁻ u, ∫⁻ v, F (u, v) ^ 2 := by
  intro G
  have hG : Measurable G := measurable_hlMax_snd hF
  have h1 : ∫⁻ y, ∫⁻ x, hlMax (fun u => G (u, y)) x ^ 2 ≤
      ((96 : ℕ) : ENNReal) * ∫⁻ y, ∫⁻ u, G (u, y) ^ 2 := by
    rw [← lintegral_const_mul _ (hG.pow_const 2).lintegral_prod_left']
    exact lintegral_mono fun y => hlMax_l2 (hG.comp (measurable_id.prodMk measurable_const))
  have h2 : ∫⁻ y, ∫⁻ u, G (u, y) ^ 2 = ∫⁻ u, ∫⁻ y, G (u, y) ^ 2 :=
    (lintegral_lintegral_swap (hG.pow_const 2).aemeasurable).symm
  have h3 : ∫⁻ u, ∫⁻ y, G (u, y) ^ 2 ≤
      ((96 : ℕ) : ENNReal) * ∫⁻ u, ∫⁻ v, F (u, v) ^ 2 := by
    rw [← lintegral_const_mul _ (hF.pow_const 2).lintegral_prod_right']
    exact lintegral_mono fun u => hlMax_l2 (hF.comp (measurable_const.prodMk measurable_id))
  rw [h2] at h1
  exact h1.trans ((emul_le h3 _).trans_eq (mul_assoc _ _ _).symm)

private lemma lintegral_prod_eq_iter {H : ℝ × ℝ → ENNReal} (hH : Measurable H) :
    ∫⁻ p : ℝ × ℝ, H p = ∫⁻ y : ℝ, ∫⁻ x : ℝ, H (x, y) :=
  lintegral_prod_symm H hH.aemeasurable

private lemma lintegral_indicator_sq {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ∫⁻ u : ℝ, ∫⁻ v : ℝ, E.indicator (fun _ => (1 : ENNReal)) (u, v) ^ 2 = volume E := by
  let F : ℝ × ℝ → ENNReal := E.indicator (fun _ => (1 : ENNReal))
  have hF : Measurable F := measurable_const.indicator hE
  have h1 : ∫⁻ u : ℝ, ∫⁻ v : ℝ, F (u, v) = ∫⁻ p : ℝ × ℝ, F p :=
    (lintegral_prod F hF.aemeasurable).symm
  have h2 : ∀ u v : ℝ, F (u, v) ^ 2 = F (u, v) := fun u v => by
    dsimp only [F]
    by_cases h : (u, v) ∈ E
    · rw [indicator_of_mem h, one_pow]
    · rw [indicator_of_notMem h, zero_pow two_ne_zero]
  calc ∫⁻ u : ℝ, ∫⁻ v : ℝ, F (u, v) ^ 2
      = ∫⁻ u : ℝ, ∫⁻ v : ℝ, F (u, v) := lintegral_congr fun u => lintegral_congr fun v => h2 u v
    _ = volume E := by rw [h1, lintegral_indicator hE, setLIntegral_one]

private lemma measurable_hlMax_fst {G : ℝ × ℝ → ENNReal} (hG : Measurable G) :
    Measurable (fun p : ℝ × ℝ => hlMax (fun u => G (u, p.2)) p.1) := by
  refine Measurable.iSup fun q => Measurable.div_const ?_ _
  have h1 : Measurable (fun pw : (ℝ × ℝ) × ℝ =>
      (Ioo (-(q.1 : ℝ)) (q.1 : ℝ)).indicator (fun w => G (pw.1.1 + w, pw.1.2)) pw.2) :=
    (hG.comp ((measurable_fst.fst.add measurable_snd).prodMk measurable_fst.snd)).indicator
      (measurableSet_Ioo.preimage measurable_snd)
  have hEq : (fun p : ℝ × ℝ => ∫⁻ u in Ioo (p.1 - (q.1 : ℝ)) (p.1 + (q.1 : ℝ)), G (u, p.2)) =
      fun p : ℝ × ℝ =>
        ∫⁻ w, (Ioo (-(q.1 : ℝ)) (q.1 : ℝ)).indicator (fun w => G (p.1 + w, p.2)) w := by
    funext p
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_add_left_eq_self _ p.1]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ Ioo (-(q.1 : ℝ)) (q.1 : ℝ)
    · have hw' : p.1 + w ∈ Ioo (p.1 - (q.1 : ℝ)) (p.1 + (q.1 : ℝ)) :=
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rw [indicator_of_mem hw', indicator_of_mem hw]
    · have hw' : p.1 + w ∉ Ioo (p.1 - (q.1 : ℝ)) (p.1 + (q.1 : ℝ)) := fun h =>
        hw ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hw', indicator_of_notMem hw]
  rw [hEq]
  exact h1.lintegral_prod_right'

private lemma strongMax_l2 {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    Measurable (strongMax E) ∧
      ∫⁻ p, strongMax E p ^ 2 ≤ ((96 : ℕ) : ENNReal) * ((96 : ℕ) : ENNReal) * volume E := by
  have hF : Measurable (E.indicator (fun _ => (1 : ENNReal))) := measurable_const.indicator hE
  have hH : Measurable (strongMax E) := measurable_hlMax_fst (measurable_hlMax_snd hF)
  refine ⟨hH, ?_⟩
  have h1 := lintegral_prod_eq_iter (H := fun p => strongMax E p ^ 2) (hH.pow_const 2)
  have h2 := iterated_l2 hF
  have h3 := lintegral_indicator_sq hE
  exact h1.trans_le (h2.trans_eq (congrArg (((96 : ℕ) : ENNReal) * ((96 : ℕ) : ENNReal) * ·) h3))

private lemma strongMax_meas_ge {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    volume {p : ℝ × ℝ | ((25 : ℕ) : ENNReal)⁻¹ ≤ strongMax E p} ≤
      ((5760000 : ℕ) : ENNReal) * volume E := by
  obtain ⟨hH, hint⟩ := strongMax_l2 hE
  let c625 : ENNReal := ((625 : ℕ) : ENNReal)⁻¹
  have hsq : c625 = (((25 : ℕ) : ENNReal)⁻¹) ^ 2 := by
    have h25 : ((25 : ℕ) : ENNReal) ^ 2 = ((625 : ℕ) : ENNReal) := by
      rw [sq, ← Nat.cast_mul]
    rw [← ENNReal.inv_pow, h25]
  have hsub : {p : ℝ × ℝ | ((25 : ℕ) : ENNReal)⁻¹ ≤ strongMax E p} ⊆
      {p : ℝ × ℝ | c625 ≤ strongMax E p ^ 2} :=
    fun _ hp => hsq.trans_le (pow_le_pow_left' hp 2)
  have hmarkov : c625 * volume {p | c625 ≤ strongMax E p ^ 2} ≤ ∫⁻ p, strongMax E p ^ 2 :=
    mul_meas_ge_le_lintegral₀ (hH.pow_const 2).aemeasurable c625
  have hmul : c625 * volume {p | ((25 : ℕ) : ENNReal)⁻¹ ≤ strongMax E p} ≤
      ((96 : ℕ) : ENNReal) * ((96 : ℕ) : ENNReal) * volume E :=
    (emul_le (measure_mono hsub) c625).trans (hmarkov.trans hint)
  have hc625 : ((625 : ℕ) : ENNReal) * c625 = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by decide)) (ENNReal.natCast_ne_top 625)
  have hprod : ((625 : ℕ) : ENNReal) * (((96 : ℕ) : ENNReal) * ((96 : ℕ) : ENNReal)) =
      ((5760000 : ℕ) : ENNReal) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
  calc volume {p | ((25 : ℕ) : ENNReal)⁻¹ ≤ strongMax E p}
      = ((625 : ℕ) : ENNReal) *
          (c625 * volume {p | ((25 : ℕ) : ENNReal)⁻¹ ≤ strongMax E p}) := by
        rw [← mul_assoc, hc625, one_mul]
    _ ≤ ((625 : ℕ) : ENNReal) * (((96 : ℕ) : ENNReal) * ((96 : ℕ) : ENNReal) * volume E) :=
        emul_le hmul _
    _ = ((5760000 : ℕ) : ENNReal) * volume E := by rw [← mul_assoc, hprod]

/-! ### Section 5: Distinguished-boundary geometry and torus area -/

private noncomputable def eI (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private noncomputable def torusMap (θ : ℝ × ℝ) : ℂ × ℂ :=
  (eI θ.1, eI θ.2)

private lemma norm_eI (θ : ℝ) : ‖eI θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma eI_eq_iff (a b : ℝ) : eI a = eI b ↔ ∃ m : ℤ, a = b + m * (2 * Real.pi) := by
  simp only [eI, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : ((a : ℂ) - (b + m * (2 * Real.pi) : ℝ)) * Complex.I = 0 := by
      push_cast; linear_combination hm
    rcases mul_eq_zero.mp this with h0 | hI
    · exact sub_eq_zero.mp (Complex.ofReal_injective (by simpa using h0))
    · exact (Complex.I_ne_zero hI).elim
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

private lemma eI_add_int_two_pi (θ : ℝ) (m : ℤ) : eI (θ + m * (2 * Real.pi)) = eI θ :=
  (eI_eq_iff _ _).mpr ⟨m, rfl⟩

private lemma torusArc_pos_le {I : Set ℂ} {δ : ℝ} (h : OMA.S_mo_481427.IsTorusArc I δ) :
    0 < δ ∧ δ ≤ 2 * Real.pi := by
  rcases h with ⟨h1, h2, _⟩ | ⟨rfl, _⟩
  · exact ⟨h1, h2⟩
  · exact ⟨by positivity, le_rfl⟩

private lemma torusArc_nonempty {I : Set ℂ} {δ : ℝ} (h : OMA.S_mo_481427.IsTorusArc I δ) :
    I.Nonempty := by
  rcases h with ⟨h1, _, θ₀, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨eI θ₀, θ₀, by simp [h1], rfl⟩
  · exact ⟨1, norm_one⟩

private lemma volume_preimage_torusArc {I : Set ℂ} {δ : ℝ} (h : OMA.S_mo_481427.IsTorusArc I δ) :
    volume {θ ∈ Ico 0 (2 * Real.pi) | eI θ ∈ I} = ENNReal.ofReal δ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rcases h with ⟨hδ0, hδpi, θ₀, rfl⟩ | ⟨rfl, rfl⟩
  · have hper : ∀ a : ℝ, volume {θ ∈ Ico a (a + 2 * Real.pi) | eI θ ∈
        {w | ∃ t : ℝ, |t - θ₀| < δ / 2 ∧ w = eI t}} =
        volume {θ ∈ Ico 0 (2 * Real.pi) | eI θ ∈
          {w | ∃ t : ℝ, |t - θ₀| < δ / 2 ∧ w = eI t}} := by
      intro a
      let A : Set ℂ := {w | ∃ t : ℝ, |t - θ₀| < δ / 2 ∧ w = eI t}
      let S : Set ℝ := {θ | eI θ ∈ A}
      have hS : ∀ θ : ℝ, ∀ m : ℤ, θ + m * (2 * Real.pi) ∈ S ↔ θ ∈ S := fun θ m => by
        show eI (θ + m * (2 * Real.pi)) ∈ A ↔ eI θ ∈ A
        rw [eI_add_int_two_pi]
      set m : ℤ := ⌊a / (2 * Real.pi)⌋
      set r := a - m * (2 * Real.pi)
      have hr0 : 0 ≤ r := by
        dsimp [r]; linarith [(le_div_iff₀ hpi).mp (Int.floor_le (a / (2 * Real.pi)))]
      have hr1 : r < 2 * Real.pi := by
        dsimp [r]; linarith [(div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (a / (2 * Real.pi)))]
      have hshift :
          volume (Ico a (a + 2 * Real.pi) ∩ S) = volume (Ico r (r + 2 * Real.pi) ∩ S) := by
        rw [← measure_preimage_add_right volume (m * (2 * Real.pi))]
        congr 1; ext θ
        simp only [mem_preimage, mem_inter_iff, mem_Ico, hS]
        exact and_congr_left' ⟨fun ⟨h1, h2⟩ => ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩,
          fun ⟨h1, h2⟩ => ⟨by dsimp [r] at h1; linarith, by dsimp [r] at h2; linarith⟩⟩
      have hsplit1 : Ico r (r + 2 * Real.pi) ∩ S =
          (Ico r (2 * Real.pi) ∩ S) ∪ (Ico (2 * Real.pi) (r + 2 * Real.pi) ∩ S) := by
        rw [← union_inter_distrib_right, Ico_union_Ico_eq_Ico hr1.le (by linarith)]
      have hsplit2 : Ico 0 (2 * Real.pi) ∩ S = (Ico 0 r ∩ S) ∪ (Ico r (2 * Real.pi) ∩ S) := by
        rw [← union_inter_distrib_right, Ico_union_Ico_eq_Ico hr0 hr1.le]
      have hmeasS : MeasurableSet S := by
        have hopen : IsOpen S := by
          rw [isOpen_iff_forall_mem_open]
          intro θ ⟨t, ht, hEq⟩
          rcases (eI_eq_iff θ t).mp hEq with ⟨k, rfl⟩
          set η := δ / 2 - |t - θ₀|
          refine ⟨Ioo (t + k * (2 * Real.pi) - η) (t + k * (2 * Real.pi) + η), ?_, isOpen_Ioo,
            by dsimp [η]; linarith, by dsimp [η]; linarith⟩
          intro u hu
          refine ⟨u - k * (2 * Real.pi), ?_, ?_⟩
          · have habs : |u - k * (2 * Real.pi) - t| < δ / 2 - |t - θ₀| :=
              abs_lt.mpr ⟨by dsimp [η] at hu; linarith [hu.1], by dsimp [η] at hu; linarith [hu.2]⟩
            have htri := abs_add_le (u - k * (2 * Real.pi) - t) (t - θ₀)
            rw [sub_add_sub_cancel] at htri
            linarith
          · have := eI_add_int_two_pi (u - k * (2 * Real.pi)) k
            rw [sub_add_cancel] at this; exact this
        exact hopen.measurableSet
      have htail : volume (Ico (2 * Real.pi) (r + 2 * Real.pi) ∩ S) = volume (Ico 0 r ∩ S) := by
        rw [← measure_preimage_add_right volume (2 * Real.pi)]
        congr 1; ext θ
        have := hS θ 1; simp only [Int.cast_one, one_mul] at this
        simp only [mem_preimage, mem_inter_iff, mem_Ico, this]
        exact and_congr_left' ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
      change volume (Ico a (a + 2 * Real.pi) ∩ S) = volume (Ico 0 (2 * Real.pi) ∩ S)
      rw [hshift, hsplit1, hsplit2,
        measure_union (Disjoint.mono inter_subset_left inter_subset_left
          (by rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]))
          (measurableSet_Ico.inter hmeasS),
        measure_union (Disjoint.mono inter_subset_left inter_subset_left
          (by rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]))
          (measurableSet_Ico.inter hmeasS),
        htail, add_comm]
    change volume {θ ∈ Ico 0 (2 * Real.pi) | eI θ ∈ {w | ∃ t : ℝ, |t - θ₀| < δ / 2 ∧ w = eI t}} = _
    rw [← hper (θ₀ - Real.pi)]
    have hEq : {θ ∈ Ico (θ₀ - Real.pi) (θ₀ - Real.pi + 2 * Real.pi) |
        eI θ ∈ {w | ∃ t : ℝ, |t - θ₀| < δ / 2 ∧ w = eI t}} =
        Ioo (θ₀ - δ / 2) (θ₀ + δ / 2) := by
      ext θ; simp only [mem_Ico, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, t, ht, hEq⟩
        rcases (eI_eq_iff θ t).mp hEq with ⟨m, rfl⟩
        rw [abs_lt] at ht
        have hm0 : m = 0 := by
          have hlo : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
          have hhi : (m : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) := by linarith
          have hmlo : (-1 : ℤ) < m := by exact_mod_cast lt_of_mul_lt_mul_right hlo hpi.le
          have hmhi : m < (1 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right hhi hpi.le
          omega
        subst hm0; simp; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by linarith, by linarith⟩, θ, abs_lt.mpr ⟨by linarith, by linarith⟩, rfl⟩
    have hvol : volume {θ ∈ Ico (θ₀ - Real.pi) (θ₀ - Real.pi + 2 * Real.pi) |
        eI θ ∈ {w | ∃ t : ℝ, |t - θ₀| < δ / 2 ∧ w = eI t}} = ENNReal.ofReal δ := by
      rw [hEq, Real.volume_Ioo]; congr 1; ring
    exact hvol
  · have : {θ ∈ Ico 0 (2 * Real.pi) | eI θ ∈ {w : ℂ | ‖w‖ = 1}} = Ico 0 (2 * Real.pi) := by
      ext θ; simp [norm_eI]
    rw [this, Real.volume_Ico, sub_zero]

private lemma torusArea_arcRect {I₁ I₂ : Set ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : OMA.S_mo_481427.IsTorusArc I₁ δ₁) (h₂ : OMA.S_mo_481427.IsTorusArc I₂ δ₂) :
    OMA.S_mo_481427.torusArea (I₁ ×ˢ I₂) = ENNReal.ofReal (δ₁ * δ₂) := by
  have hEq : {θ : ℝ × ℝ | θ.1 ∈ Ico 0 (2 * Real.pi) ∧ θ.2 ∈ Ico 0 (2 * Real.pi) ∧
      (eI θ.1, eI θ.2) ∈ I₁ ×ˢ I₂} =
      {t ∈ Ico 0 (2 * Real.pi) | eI t ∈ I₁} ×ˢ {t ∈ Ico 0 (2 * Real.pi) | eI t ∈ I₂} := by
    ext θ; simp [mem_prod]; tauto
  unfold OMA.S_mo_481427.torusArea
  change volume {θ : ℝ × ℝ | θ.1 ∈ Ico 0 (2 * Real.pi) ∧ θ.2 ∈ Ico 0 (2 * Real.pi) ∧
    (eI θ.1, eI θ.2) ∈ I₁ ×ˢ I₂} = ENNReal.ofReal (δ₁ * δ₂)
  rw [hEq, vol_prod, volume_preimage_torusArc h₁,
    volume_preimage_torusArc h₂, ← ENNReal.ofReal_mul (torusArc_pos_le h₁).1.le]

private lemma bidiscCarlesonRegion_arcRect_subset {I₁ I₂ : Set ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : OMA.S_mo_481427.IsTorusArc I₁ δ₁) (h₂ : OMA.S_mo_481427.IsTorusArc I₂ δ₂) :
    OMA.S_mo_481427.bidiscCarlesonRegion (I₁ ×ˢ I₂) ⊆
      OMA.S_mo_481427.arcCarlesonBox I₁ δ₁ ×ˢ OMA.S_mo_481427.arcCarlesonBox I₂ δ₂ := by
  rintro z ⟨J₁, J₂, η₁, η₂, hJ₁, hJ₂, hsub, hz₁, hz₂⟩
  obtain ⟨w₁, hw₁⟩ := torusArc_nonempty hJ₁
  obtain ⟨w₂, hw₂⟩ := torusArc_nonempty hJ₂
  have hsub₁ : J₁ ⊆ I₁ := fun u hu => (hsub (mk_mem_prod hu hw₂)).1
  have hsub₂ : J₂ ⊆ I₂ := fun v hv => (hsub (mk_mem_prod hw₁ hv)).2
  have hle₁ : η₁ ≤ δ₁ := by
    have hm : volume {θ ∈ Ico 0 (2 * Real.pi) | eI θ ∈ J₁} ≤
        volume {θ ∈ Ico 0 (2 * Real.pi) | eI θ ∈ I₁} :=
      measure_mono fun θ hθ => ⟨hθ.1, hsub₁ hθ.2⟩
    rw [volume_preimage_torusArc hJ₁, volume_preimage_torusArc h₁] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (torusArc_pos_le h₁).1.le).mp hm
  have hle₂ : η₂ ≤ δ₂ := by
    have hm : volume {θ ∈ Ico 0 (2 * Real.pi) | eI θ ∈ J₂} ≤
        volume {θ ∈ Ico 0 (2 * Real.pi) | eI θ ∈ I₂} :=
      measure_mono fun θ hθ => ⟨hθ.1, hsub₂ hθ.2⟩
    rw [volume_preimage_torusArc hJ₂, volume_preimage_torusArc h₂] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (torusArc_pos_le h₂).1.le).mp hm
  exact ⟨⟨hz₁.1, by linarith [hz₁.2.1], hz₁.2.2.imp id (fun h => hsub₁ h)⟩,
    ⟨hz₂.1, by linarith [hz₂.2.1], hz₂.2.2.imp id (fun h => hsub₂ h)⟩⟩

private def periodicLift (V : Set (ℂ × ℂ)) : Set (ℝ × ℝ) :=
  {θ : ℝ × ℝ | θ.1 ∈ Ico (-(6 * Real.pi)) (6 * Real.pi) ∧
    θ.2 ∈ Ico (-(6 * Real.pi)) (6 * Real.pi) ∧ torusMap θ ∈ V}

private lemma measurableSet_periodicLift {V : Set (ℂ × ℂ)}
    (hopen : IsOpen ((Subtype.val : OMA.S_mo_481427.unitTorus → ℂ × ℂ) ⁻¹' V)) :
    MeasurableSet (periodicLift V) := by
  let f : ℝ × ℝ → OMA.S_mo_481427.unitTorus := fun θ =>
    ⟨torusMap θ, norm_eI θ.1, norm_eI θ.2⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    unfold torusMap eI
    fun_prop
  have hpre : IsOpen (f ⁻¹' ((Subtype.val : OMA.S_mo_481427.unitTorus → ℂ × ℂ) ⁻¹' V)) :=
    hopen.preimage hf
  have hpm : MeasurableSet {θ : ℝ × ℝ | torusMap θ ∈ V} := hpre.measurableSet
  have hEq : periodicLift V = ({θ : ℝ × ℝ | θ.1 ∈ Ico (-(6 * Real.pi)) (6 * Real.pi)} ∩
      {θ : ℝ × ℝ | θ.2 ∈ Ico (-(6 * Real.pi)) (6 * Real.pi)}) ∩ {θ : ℝ × ℝ | torusMap θ ∈ V} := by
    ext θ; simp only [periodicLift, mem_inter_iff]; exact and_assoc.symm
  rw [hEq]
  exact ((measurableSet_Ico.preimage measurable_fst).inter
    (measurableSet_Ico.preimage measurable_snd)).inter hpm

private lemma volume_periodicLift (V : Set (ℂ × ℂ)) :
    volume (periodicLift V) = ((36 : ℕ) : ENNReal) * OMA.S_mo_481427.torusArea V := by
  let idx : Finset ℤ := Finset.Ico (-3) 3
  let tile (m : ℤ × ℤ) : Set (ℝ × ℝ) :=
    {θ : ℝ × ℝ | θ.1 ∈ Ico ((m.1 : ℝ) * (2 * Real.pi)) (((m.1 : ℝ) + 1) * (2 * Real.pi)) ∧
      θ.2 ∈ Ico ((m.2 : ℝ) * (2 * Real.pi)) (((m.2 : ℝ) + 1) * (2 * Real.pi)) ∧ torusMap θ ∈ V}
  have hpi : 0 < 2 * Real.pi := by positivity
  have hunion : periodicLift V = ⋃ m ∈ idx ×ˢ idx, tile m := by
    ext θ; simp only [periodicLift, tile, idx, mem_iUnion, Finset.mem_product,
      Finset.mem_Ico, mem_Ico]
    constructor
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, hV⟩
      set m₁ : ℤ := ⌊θ.1 / (2 * Real.pi)⌋
      set m₂ : ℤ := ⌊θ.2 / (2 * Real.pi)⌋
      have hm1lo : (-3 : ℤ) ≤ m₁ := Int.le_floor.mpr (by rw [le_div_iff₀ hpi]; push_cast; linarith)
      have hm1hi : m₁ < 3 := Int.floor_lt.mpr (by rw [div_lt_iff₀ hpi]; push_cast; linarith)
      have hm2lo : (-3 : ℤ) ≤ m₂ := Int.le_floor.mpr (by rw [le_div_iff₀ hpi]; push_cast; linarith)
      have hm2hi : m₂ < 3 := Int.floor_lt.mpr (by rw [div_lt_iff₀ hpi]; push_cast; linarith)
      refine ⟨(m₁, m₂), ⟨⟨hm1lo, hm1hi⟩, ⟨hm2lo, hm2hi⟩⟩,
        ⟨(le_div_iff₀ hpi).mp (Int.floor_le _), (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)⟩,
        ⟨(le_div_iff₀ hpi).mp (Int.floor_le _), (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)⟩,
        hV⟩
    · rintro ⟨⟨m₁, m₂⟩, ⟨⟨hm1a, hm1b⟩, ⟨hm2a, hm2b⟩⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, hV⟩
      have h1a' : (-3 : ℝ) ≤ m₁ := by exact_mod_cast hm1a
      have h1b' : (m₁ : ℝ) + 1 ≤ 3 := by exact_mod_cast hm1b
      have h2a' : (-3 : ℝ) ≤ m₂ := by exact_mod_cast hm2a
      have h2b' : (m₂ : ℝ) + 1 ≤ 3 := by exact_mod_cast hm2b
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, hV⟩
  have hvol : ∀ m : ℤ × ℤ, volume (tile m) = OMA.S_mo_481427.torusArea V := by
    intro m
    let sh : ℝ × ℝ := ((m.1 : ℝ) * (2 * Real.pi), (m.2 : ℝ) * (2 * Real.pi))
    change (volume.prod volume) (tile m) = (volume.prod volume) _
    rw [← measure_preimage_add_right (volume.prod volume) sh]
    congr 1; ext θ
    have h1 : (θ + sh).1 = θ.1 + (m.1 : ℝ) * (2 * Real.pi) := rfl
    have h2 : (θ + sh).2 = θ.2 + (m.2 : ℝ) * (2 * Real.pi) := rfl
    have ht : torusMap (θ + sh) =
        (Complex.exp (θ.1 * Complex.I), Complex.exp (θ.2 * Complex.I)) := by
      simp only [torusMap, h1, h2, eI_add_int_two_pi]; rfl
    change ((θ + sh).1 ∈ _ ∧ (θ + sh).2 ∈ _ ∧ torusMap (θ + sh) ∈ V) ↔
      (θ.1 ∈ _ ∧ θ.2 ∈ _ ∧ _ ∈ V)
    rw [h1, h2, ht, mem_Ico, mem_Ico, mem_Ico, mem_Ico]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, e⟩,
      fun ⟨⟨a, b⟩, ⟨c, d⟩, e⟩ => ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, e⟩⟩
  have hle : volume (periodicLift V) ≤ 36 * OMA.S_mo_481427.torusArea V := by
    rw [hunion]
    refine (measure_biUnion_finset_le _ _).trans_eq ?_
    rw [Finset.sum_congr rfl fun m _ => hvol m, Finset.sum_const, Finset.card_product,
      nsmul_eq_mul]
    have hc : idx.card = 6 := by decide
    rw [hc]; norm_num
  have hge : 36 * OMA.S_mo_481427.torusArea V ≤ volume (periodicLift V) := by
    let box (m : ℤ × ℤ) : Set (ℝ × ℝ) :=
      Ico ((m.1 : ℝ) * (2 * Real.pi)) (((m.1 : ℝ) + 1) * (2 * Real.pi)) ×ˢ
        Ico ((m.2 : ℝ) * (2 * Real.pi)) (((m.2 : ℝ) + 1) * (2 * Real.pi))
    have hdisj : Set.Pairwise ((idx ×ˢ idx : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) (Disjoint on box) := by
      intro m₁ _ m₂ _ hne
      change Disjoint (box m₁) (box m₂); rw [Set.disjoint_left]
      intro θ h₁ h₂; apply hne
      have he1 : m₁.1 = m₂.1 := by
        by_contra h
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have : (m₁.1 : ℝ) + 1 ≤ m₂.1 := by exact_mod_cast hlt
          nlinarith [h₁.1.2, h₂.1.1]
        · have : (m₂.1 : ℝ) + 1 ≤ m₁.1 := by exact_mod_cast hgt
          nlinarith [h₂.1.2, h₁.1.1]
      have he2 : m₁.2 = m₂.2 := by
        by_contra h
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have : (m₁.2 : ℝ) + 1 ≤ m₂.2 := by exact_mod_cast hlt
          nlinarith [h₁.2.2, h₂.2.1]
        · have : (m₂.2 : ℝ) + 1 ≤ m₁.2 := by exact_mod_cast hgt
          nlinarith [h₂.2.2, h₁.2.1]
      exact Prod.ext he1 he2
    have hsum : ∑ m ∈ idx ×ˢ idx, volume (periodicLift V ∩ box m) =
        volume (periodicLift V) := by
      have hm := (measure_biUnion_finset (μ := volume.restrict (periodicLift V))
        (s := idx ×ˢ idx) (f := box) hdisj
        (fun _ _ => measurableSet_Ico.prod measurableSet_Ico)).symm
      have hrest : ∀ m, (volume.restrict (periodicLift V)) (box m) =
          volume (periodicLift V ∩ box m) := fun m => by
        rw [Measure.restrict_apply (show MeasurableSet (box m) from
          measurableSet_Ico.prod measurableSet_Ico), inter_comm]
      calc ∑ m ∈ idx ×ˢ idx, volume (periodicLift V ∩ box m)
          = ∑ m ∈ idx ×ˢ idx, (volume.restrict (periodicLift V)) (box m) :=
            Finset.sum_congr rfl fun m _ => (hrest m).symm
        _ = (volume.restrict (periodicLift V)) (⋃ m ∈ idx ×ˢ idx, box m) := hm
        _ = volume (periodicLift V) := by
            have hbm : MeasurableSet (⋃ m ∈ idx ×ˢ idx, box m) :=
              Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico.prod measurableSet_Ico
            rw [Measure.restrict_apply hbm]
            congr 1; ext θ
            refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
            rw [hunion] at h
            rcases mem_iUnion₂.mp h with ⟨m, hm', ht⟩
            exact mem_iUnion₂.mpr ⟨m, hm', ht.1, ht.2.1⟩
    have heq : ∀ m ∈ idx ×ˢ idx, periodicLift V ∩ box m = tile m := by
      intro m hm'; ext θ
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.1, h2.2, h1.2.2⟩,
        fun ht => ⟨by rw [hunion]; exact mem_iUnion₂.mpr ⟨m, hm', ht⟩, ht.1, ht.2.1⟩⟩
    rw [← hsum]
    have : ∑ m ∈ idx ×ˢ idx, volume (periodicLift V ∩ box m) =
        ∑ m ∈ idx ×ˢ idx, volume (tile m) :=
      Finset.sum_congr rfl fun m hm' => by rw [heq m hm']
    rw [this, Finset.sum_congr rfl fun m _ => hvol m, Finset.sum_const, Finset.card_product,
      nsmul_eq_mul]
    have hc : idx.card = 6 := by decide
    rw [hc]; norm_num
  exact le_antisymm hle hge

private lemma isOpen_restrictPreimage_torusImage {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : U ⊆ Ioo 0 (1 / 4) ×ˢ Ioo 0 (1 / 4)) :
    IsOpen ((Subtype.val : OMA.S_mo_481427.unitTorus → ℂ × ℂ) ⁻¹' (torusMap '' U)) := by
  let W : Set (ℂ × ℂ) :=
    {ζ | 0 < ζ.1.re ∧ 0 < ζ.2.re ∧ (Complex.arg ζ.1, Complex.arg ζ.2) ∈ U}
  have hWopen : IsOpen W := by
    rw [isOpen_iff_forall_mem_open]
    intro ζ ⟨hr₁, hr₂, harg⟩
    have hc₁ : ContinuousAt Complex.arg ζ.1 :=
      Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hr₁))
    have hc₂ : ContinuousAt Complex.arg ζ.2 :=
      Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hr₂))
    have hc : ContinuousAt (fun z : ℂ × ℂ => (Complex.arg z.1, Complex.arg z.2)) ζ :=
      (hc₁.comp continuousAt_fst).prodMk (hc₂.comp continuousAt_snd)
    have hev : ∀ᶠ z : ℂ × ℂ in nhds ζ, z ∈ W :=
      ((Complex.continuous_re.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hr₁)).and
        (((Complex.continuous_re.comp continuous_snd).continuousAt.eventually
          (lt_mem_nhds hr₂)).and (hc.eventually (hU.mem_nhds harg)))
    obtain ⟨O, hOW, hOo, hζO⟩ := mem_nhds_iff.mp hev
    exact ⟨O, hOW, hOo, hζO⟩
  have hEq : (Subtype.val : OMA.S_mo_481427.unitTorus → ℂ × ℂ) ⁻¹' (torusMap '' U) =
      (Subtype.val : OMA.S_mo_481427.unitTorus → ℂ × ℂ) ⁻¹' W := by
    ext ⟨ζ, hζ₁, hζ₂⟩
    simp only [mem_preimage, mem_image, W]
    have hpi2 : (1 / 4 : ℝ) < Real.pi / 2 := by linarith [Real.two_le_pi]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hB := hsub hθ
      have hre₁ : 0 < (eI θ.1).re := by
        rw [eI, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hB.1.1], by linarith [hB.1.2]⟩
      have hre₂ : 0 < (eI θ.2).re := by
        rw [eI, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hB.2.1], by linarith [hB.2.2]⟩
      have ha₁ : Complex.arg (eI θ.1) = θ.1 := by
        rw [eI, Complex.exp_mul_I]
        simpa using Complex.arg_cos_add_sin_mul_I ⟨by linarith [hB.1.1], by linarith [hB.1.2]⟩
      have ha₂ : Complex.arg (eI θ.2) = θ.2 := by
        rw [eI, Complex.exp_mul_I]
        simpa using Complex.arg_cos_add_sin_mul_I ⟨by linarith [hB.2.1], by linarith [hB.2.2]⟩
      exact ⟨hre₁, hre₂, by dsimp [torusMap]; rwa [ha₁, ha₂]⟩
    · rintro ⟨_, _, harg⟩
      refine ⟨(Complex.arg ζ.1, Complex.arg ζ.2), harg, Prod.ext ?_ ?_⟩
      · have := Complex.norm_mul_exp_arg_mul_I ζ.1; dsimp [torusMap]; simpa [eI, hζ₁] using this
      · have := Complex.norm_mul_exp_arg_mul_I ζ.2; dsimp [torusMap]; simpa [eI, hζ₂] using this
  rw [hEq]
  exact hWopen.preimage continuous_subtype_val

private lemma torusArea_torusImage {U : Set (ℝ × ℝ)}
    (hsub : U ⊆ Ioo 0 (1 / 4) ×ˢ Ioo 0 (1 / 4)) :
    OMA.S_mo_481427.torusArea (torusMap '' U) = volume U := by
  have hpi : (1 / 4 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  unfold OMA.S_mo_481427.torusArea
  congr 1; ext θ
  simp only [mem_image]
  constructor
  · rintro ⟨h1, h2, φ, hφ, hEq⟩
    have hB := hsub hφ
    rcases (eI_eq_iff θ.1 φ.1).mp (congrArg Prod.fst hEq).symm with ⟨m₁, hm₁⟩
    rcases (eI_eq_iff θ.2 φ.2).mp (congrArg Prod.snd hEq).symm with ⟨m₂, hm₂⟩
    have hz₁ : m₁ = 0 := by
      have hp : 0 < 2 * Real.pi := by positivity
      have hlo : (-1 : ℤ) < m₁ := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (show (-1 : ℝ) * (2 * Real.pi) < m₁ * (2 * Real.pi) by linarith [h1.1, hB.1.2]) hp.le
      have hhi : m₁ < 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (show (m₁ : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) by linarith [h1.2, hB.1.1]) hp.le
      omega
    have hz₂ : m₂ = 0 := by
      have hp : 0 < 2 * Real.pi := by positivity
      have hlo : (-1 : ℤ) < m₂ := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (show (-1 : ℝ) * (2 * Real.pi) < m₂ * (2 * Real.pi) by linarith [h2.1, hB.2.2]) hp.le
      have hhi : m₂ < 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (show (m₂ : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) by linarith [h2.2, hB.2.1]) hp.le
      omega
    have hθφ : θ = φ := Prod.ext (by simp [hm₁, hz₁]) (by simp [hm₂, hz₂])
    rwa [hθφ]
  · intro hθ
    have hB := hsub hθ
    exact ⟨⟨by linarith [hB.1.1], by linarith [hB.1.2]⟩,
      ⟨by linarith [hB.2.1], by linarith [hB.2.2]⟩, θ, hθ, rfl⟩

/-! ### Section 6: The counterexample Carleson measure and disproof -/

private noncomputable def pBlk (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 3)

private noncomputable def sBlk (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 4)

private def blkBox (k : ℕ) : Set (ℝ × ℝ) :=
  Ioo (pBlk k) (pBlk k + sBlk k) ×ˢ Ioo (pBlk k) (pBlk k + sBlk k)

private lemma sBlk_pos (k : ℕ) : 0 < sBlk k := by unfold sBlk; positivity

private lemma sBlk_le (k : ℕ) : sBlk k ≤ 1 / 16 := by
  unfold sBlk
  calc (1 / 2 : ℝ) ^ (k + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 16 := by norm_num

private lemma blkBox_subset (k : ℕ) : blkBox k ⊆ Ioo 0 (1 / 4) ×ˢ Ioo 0 (1 / 4) := by
  have hp0 : 0 < pBlk k := by unfold pBlk; positivity
  have hp1 : pBlk k ≤ 1 / 8 := by
    unfold pBlk
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (show 3 ≤ k + 3 by omega)).trans_eq (by norm_num)
  have hs1 := sBlk_le k
  exact prod_mono (Ioo_subset_Ioo hp0.le (by linarith)) (Ioo_subset_Ioo hp0.le (by linarith))

private lemma blkBox_pairwise_disjoint : Pairwise (Disjoint on blkBox) := by
  have hlt : ∀ a b : ℕ, a < b → pBlk b + sBlk b ≤ pBlk a := by
    intro a b hab
    unfold pBlk sBlk
    have h1 : (1 / 2 : ℝ) ^ (b + 3) + (1 / 2 : ℝ) ^ (b + 4) =
        (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (b + 2) := by rw [pow_succ, pow_succ]; ring
    have h2 : (1 / 2 : ℝ) ^ (b + 2) ≤ (1 / 2 : ℝ) ^ (a + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (0 : ℝ) < (1 / 2 : ℝ) ^ (b + 2) := by positivity
    linarith
  intro a b hne
  change Disjoint (blkBox a) (blkBox b); rw [Set.disjoint_left]
  intro x hxa hxb
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [hlt a b h, hxa.1.1, hxb.1.2]
  · linarith [hlt b a h, hxb.1.1, hxa.1.2]

private noncomputable def cCoord (k kᵢ aᵢ : ℕ) : ℝ :=
  pBlk k + sBlk k * (((aᵢ : ℝ) + 1 / 2) / 2 ^ kᵢ)

private noncomputable def dCoord (k kᵢ : ℕ) : ℝ :=
  sBlk k / 2 ^ kᵢ

private noncomputable def tentPt (k : ℕ) (R : DRect) : ℂ × ℂ :=
  ((((1 - 7 * dCoord k R.k₁ / 8 : ℝ) : ℂ) * eI (cCoord k R.k₁ R.a₁)),
   (((1 - 7 * dCoord k R.k₂ / 8 : ℝ) : ℂ) * eI (cCoord k R.k₂ R.a₂)))

private lemma dCoord_bounds (k kᵢ : ℕ) : 0 < dCoord k kᵢ ∧ dCoord k kᵢ ≤ 1 / 16 := by
  refine ⟨by unfold dCoord; exact div_pos (sBlk_pos k) (by positivity), ?_⟩
  unfold dCoord
  exact (div_le_self (sBlk_pos k).le (one_le_pow₀ (by norm_num))).trans (sBlk_le k)

private lemma norm_tentCoord (k kᵢ aᵢ : ℕ) :
    ‖((1 - 7 * dCoord k kᵢ / 8 : ℝ) : ℂ) * eI (cCoord k kᵢ aᵢ)‖ = 1 - 7 * dCoord k kᵢ / 8 := by
  obtain ⟨hd0, hd1⟩ := dCoord_bounds k kᵢ
  rw [norm_mul, norm_eI, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private lemma tentCoord_in_box {k kᵢ aᵢ : ℕ} {I : Set ℂ} {δ : ℝ}
    (_hI : OMA.S_mo_481427.IsTorusArc I δ)
    (hz : ((1 - 7 * dCoord k kᵢ / 8 : ℝ) : ℂ) * eI (cCoord k kᵢ aᵢ) ∈
      OMA.S_mo_481427.arcCarlesonBox I δ) :
    dCoord k kᵢ < 8 * δ / 7 ∧ eI (cCoord k kᵢ aᵢ) ∈ I := by
  obtain ⟨hd0, hd1⟩ := dCoord_bounds k kᵢ
  rcases hz with ⟨_, hrad, h0 | hmem⟩
  · rw [norm_tentCoord] at hrad
    have hrpos : (0 : ℝ) < 1 - 7 * dCoord k kᵢ / 8 := by linarith
    exfalso
    have := congrArg norm h0
    rw [norm_tentCoord, norm_zero] at this; linarith
  · rw [norm_tentCoord] at hrad hmem
    have hrne : ((1 - 7 * dCoord k kᵢ / 8 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith)
    rw [mul_div_cancel_left₀ _ hrne] at hmem
    exact ⟨by linarith, hmem⟩

private lemma tentPt_mem_own (k : ℕ) (R : DRect) :
    let c₁ := cCoord k R.k₁ R.a₁
    let d₁ := dCoord k R.k₁
    let c₂ := cCoord k R.k₂ R.a₂
    let d₂ := dCoord k R.k₂
    let I₁ := {w : ℂ | ∃ θ : ℝ, |θ - c₁| < d₁ / 2 ∧ w = eI θ}
    let I₂ := {w : ℂ | ∃ θ : ℝ, |θ - c₂| < d₂ / 2 ∧ w = eI θ}
    OMA.S_mo_481427.IsTorusArc I₁ d₁ ∧ OMA.S_mo_481427.IsTorusArc I₂ d₂ ∧
      I₁ ×ˢ I₂ = torusMap '' rectOpen (pBlk k) (sBlk k) R ∧
      tentPt k R ∈ OMA.S_mo_481427.arcCarlesonBox I₁ d₁ ×ˢ
        OMA.S_mo_481427.arcCarlesonBox I₂ d₂ := by
  intro c₁ d₁ c₂ d₂ I₁ I₂
  obtain ⟨hd₁0, hd₁1⟩ := dCoord_bounds k R.k₁
  obtain ⟨hd₂0, hd₂1⟩ := dCoord_bounds k R.k₂
  have hpi : (1 / 16 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hint : ∀ kᵢ aᵢ x, |x - cCoord k kᵢ aᵢ| < dCoord k kᵢ / 2 ↔
      x ∈ Ioo (pBlk k + sBlk k * ((aᵢ : ℝ) / 2 ^ kᵢ))
        (pBlk k + sBlk k * (((aᵢ : ℝ) + 1) / 2 ^ kᵢ)) := by
    intro kᵢ aᵢ x
    have hlo : cCoord k kᵢ aᵢ - dCoord k kᵢ / 2 = pBlk k + sBlk k * ((aᵢ : ℝ) / 2 ^ kᵢ) := by
      unfold cCoord dCoord; ring
    have hhi : cCoord k kᵢ aᵢ + dCoord k kᵢ / 2 =
        pBlk k + sBlk k * (((aᵢ : ℝ) + 1) / 2 ^ kᵢ) := by
      unfold cCoord dCoord; ring
    rw [abs_lt, mem_Ioo, ← hlo, ← hhi]
    exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
  refine ⟨Or.inl ⟨hd₁0, hd₁1.trans hpi, c₁, rfl⟩, Or.inl ⟨hd₂0, hd₂1.trans hpi, c₂, rfl⟩, ?_,
    ?_, ?_⟩
  · ext ζ
    constructor
    · rintro ⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩
      exact ⟨(x, y), ⟨(hint R.k₁ R.a₁ x).mp hx, (hint R.k₂ R.a₂ y).mp hy⟩,
        Prod.ext h1.symm h2.symm⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, (hint R.k₁ R.a₁ x).mpr hx, rfl⟩, ⟨y, (hint R.k₂ R.a₂ y).mpr hy, rfl⟩⟩
  · dsimp [tentPt]
    refine ⟨by rw [norm_tentCoord]; linarith, by rw [norm_tentCoord]; linarith, Or.inr ?_⟩
    rw [norm_tentCoord, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
    exact ⟨c₁, by rw [sub_self, abs_zero]; linarith, rfl⟩
  · dsimp [tentPt]
    refine ⟨by rw [norm_tentCoord]; linarith, by rw [norm_tentCoord]; linarith, Or.inr ?_⟩
    rw [norm_tentCoord, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
    exact ⟨c₂, by rw [sub_self, abs_zero]; linarith, rfl⟩

private lemma arc_lift_cover {k kᵢ aᵢ : ℕ} (ha : aᵢ < 2 ^ kᵢ) {I : Set ℂ} {δ : ℝ}
    (hI : OMA.S_mo_481427.IsTorusArc I δ)
    (hz : ((1 - 7 * dCoord k kᵢ / 8 : ℝ) : ℂ) * eI (cCoord k kᵢ aᵢ) ∈
      OMA.S_mo_481427.arcCarlesonBox I δ) :
    ∃ θ₁ : ℝ, Ioo (θ₁ - δ / 2) (θ₁ + δ / 2) ⊆ Ico (-(6 * Real.pi)) (6 * Real.pi) ∧
      (∀ u ∈ Ioo (θ₁ - δ / 2) (θ₁ + δ / 2), eI u ∈ I) ∧
      ∀ x ∈ Ioo (pBlk k + sBlk k * ((aᵢ : ℝ) / 2 ^ kᵢ))
        (pBlk k + sBlk k * (((aᵢ : ℝ) + 1) / 2 ^ kᵢ)),
        ∀ u ∈ Ioo (θ₁ - δ / 2) (θ₁ + δ / 2), |u - x| < 2 * δ := by
  obtain ⟨hd, hmem⟩ := tentCoord_in_box hI hz
  have hc_mem : cCoord k kᵢ aᵢ ∈ Ioo (pBlk k + sBlk k * ((aᵢ : ℝ) / 2 ^ kᵢ))
      (pBlk k + sBlk k * (((aᵢ : ℝ) + 1) / 2 ^ kᵢ)) := by
    have hs := sBlk_pos k
    have hp : (0 : ℝ) < (2 : ℝ) ^ kᵢ := by positivity
    have h1 : (aᵢ : ℝ) / 2 ^ kᵢ < ((aᵢ : ℝ) + 1 / 2) / 2 ^ kᵢ :=
      div_lt_div_of_pos_right (by linarith) hp
    have h2 : ((aᵢ : ℝ) + 1 / 2) / 2 ^ kᵢ < ((aᵢ : ℝ) + 1) / 2 ^ kᵢ :=
      div_lt_div_of_pos_right (by linarith) hp
    unfold cCoord; exact ⟨by nlinarith, by nlinarith⟩
  have hc_box : cCoord k kᵢ aᵢ ∈ Ioo 0 (1 / 4) := by
    have hle : ((aᵢ : ℝ) + 1) / 2 ^ kᵢ ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast ha
    have h0 : 0 ≤ (aᵢ : ℝ) / 2 ^ kᵢ := by positivity
    have hs := sBlk_pos k
    have hB : cCoord k kᵢ aᵢ ∈ Ioo (pBlk k) (pBlk k + sBlk k) :=
      ⟨by nlinarith [hc_mem.1], by nlinarith [hc_mem.2]⟩
    exact ((blkBox_subset k) (mk_mem_prod hB hB)).1
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  rcases hI with ⟨hδ0, hδpi, θ₀, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hmem with ⟨t, ht, hEq⟩
    rcases (eI_eq_iff (cCoord k kᵢ aᵢ) t).mp hEq with ⟨m, hm⟩
    refine ⟨θ₀ + m * (2 * Real.pi), ?_, ?_, ?_⟩
    · intro u hu
      have hct : |cCoord k kᵢ aᵢ - (θ₀ + m * (2 * Real.pi))| < δ / 2 := by
        convert ht using 2; linarith
      rw [abs_lt] at hct
      exact ⟨by linarith [hu.1, hc_box.1], by linarith [hu.2, hc_box.2]⟩
    · intro u hu
      refine ⟨u - m * (2 * Real.pi), abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      have := eI_add_int_two_pi (u - m * (2 * Real.pi)) m
      rw [sub_add_cancel] at this; exact this
    · intro x hx u hu
      have hxc : |x - cCoord k kᵢ aᵢ| < dCoord k kᵢ / 2 := by
        have hlo : cCoord k kᵢ aᵢ - dCoord k kᵢ / 2 = pBlk k + sBlk k * ((aᵢ : ℝ) / 2 ^ kᵢ) := by
          unfold cCoord dCoord; ring
        have hhi : cCoord k kᵢ aᵢ + dCoord k kᵢ / 2 =
            pBlk k + sBlk k * (((aᵢ : ℝ) + 1) / 2 ^ kᵢ) := by
          unfold cCoord dCoord; ring
        exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hct : |cCoord k kᵢ aᵢ - (θ₀ + m * (2 * Real.pi))| < δ / 2 := by
        convert ht using 2; linarith
      have hu' : |u - (θ₀ + m * (2 * Real.pi))| < δ / 2 :=
        abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [abs_lt] at hxc hct hu' ⊢
      constructor <;> linarith
  · refine ⟨0, fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      fun u _ => norm_eI u, fun x hx u hu => ?_⟩
    have hxB : x ∈ Ioo 0 (1 / 4) := by
      have hle : ((aᵢ : ℝ) + 1) / 2 ^ kᵢ ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast ha
      have h0 : 0 ≤ (aᵢ : ℝ) / 2 ^ kᵢ := by positivity
      have hs := sBlk_pos k
      have hB : x ∈ Ioo (pBlk k) (pBlk k + sBlk k) := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      exact ((blkBox_subset k) (mk_mem_prod hB hB)).1
    exact abs_lt.mpr ⟨by linarith [hu.1, hxB.2], by linarith [hu.2, hxB.1]⟩

private lemma rectOpen_subset_strongMax {k : ℕ} {R : DRect} (hR : R.wf) {V : Set (ℂ × ℂ)}
    (hz : tentPt k R ∈ OMA.S_mo_481427.bidiscCarlesonRegion V) :
    rectOpen (pBlk k) (sBlk k) R ⊆
      {p : ℝ × ℝ | ((25 : ℕ) : ENNReal)⁻¹ ≤ strongMax (periodicLift V) p} := by
  rcases hz with ⟨I₁, I₂, δ₁, δ₂, hI₁, hI₂, hsub, hz₁, hz₂⟩
  have hδ₁ := (torusArc_pos_le hI₁).1
  have hδ₂ := (torusArc_pos_le hI₂).1
  obtain ⟨θ₁, hθ₁in, hθ₁I, hθ₁d⟩ := arc_lift_cover hR.1 hI₁ hz₁
  obtain ⟨θ₂, hθ₂in, hθ₂I, hθ₂d⟩ := arc_lift_cover hR.2 hI₂ hz₂
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show 2 * δ₁ < 5 * δ₁ / 2 by linarith)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show 2 * δ₂ < 5 * δ₂ / 2 by linarith)
  have hq₁p : 0 < q₁ := by exact_mod_cast (show (0 : ℝ) < q₁ by linarith)
  have hq₂p : 0 < q₂ := by exact_mod_cast (show (0 : ℝ) < q₂ by linarith)
  intro p hp
  have hg : ∀ u ∈ Ioo (θ₁ - δ₁ / 2) (θ₁ + δ₁ / 2),
      ((5 : ℕ) : ENNReal)⁻¹ ≤
        hlMax (fun v => (periodicLift V).indicator (fun _ => (1 : ENNReal)) (u, v)) p.2 := by
    intro u hu
    refine le_trans ?_ (hlAvg_le_hlMax _ q₂ hq₂p p.2)
    have hJ : Ioo (θ₂ - δ₂ / 2) (θ₂ + δ₂ / 2) ⊆ Ioo (p.2 - (q₂ : ℝ)) (p.2 + (q₂ : ℝ)) := by
      intro v hv
      have := abs_lt.mp (lt_trans (hθ₂d p.2 hp.2 v hv) hq₂a)
      exact ⟨by linarith, by linarith⟩
    have h1 : ENNReal.ofReal δ₂ ≤
        ∫⁻ v in Ioo (p.2 - (q₂ : ℝ)) (p.2 + (q₂ : ℝ)),
          (periodicLift V).indicator (fun _ => (1 : ENNReal)) (u, v) := by
      calc ENNReal.ofReal δ₂
          = ∫⁻ _v in Ioo (θ₂ - δ₂ / 2) (θ₂ + δ₂ / 2), (1 : ENNReal) := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul,
              Real.volume_Ioo]
            congr 1; ring
        _ ≤ ∫⁻ v in Ioo (θ₂ - δ₂ / 2) (θ₂ + δ₂ / 2),
              (periodicLift V).indicator (fun _ => (1 : ENNReal)) (u, v) := by
            refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
            have hmem : (u, v) ∈ periodicLift V :=
              ⟨hθ₁in hu, hθ₂in hv, hsub ⟨hθ₁I u hu, hθ₂I v hv⟩⟩
            simp [hmem]
        _ ≤ _ := lintegral_mono_set hJ
    dsimp [hlAvg]
    calc ((5 : ℕ) : ENNReal)⁻¹
        = ENNReal.ofReal δ₂ / ENNReal.ofReal (5 * δ₂) := by
          rw [← ENNReal.ofReal_div_of_pos (by linarith),
            show δ₂ / (5 * δ₂) = ((5 : ℕ) : ℝ)⁻¹ by push_cast; field_simp,
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal δ₂ / ENNReal.ofReal (2 * (q₂ : ℝ)) :=
          ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (by linarith)) _
      _ ≤ _ := ENNReal.div_le_div_right h1 _
  refine le_trans ?_ (hlAvg_le_hlMax _ q₁ hq₁p p.1)
  have hJ : Ioo (θ₁ - δ₁ / 2) (θ₁ + δ₁ / 2) ⊆ Ioo (p.1 - (q₁ : ℝ)) (p.1 + (q₁ : ℝ)) := by
    intro u hu
    have := abs_lt.mp (lt_trans (hθ₁d p.1 hp.1 u hu) hq₁a)
    exact ⟨by linarith, by linarith⟩
  have h1 : ((5 : ℕ) : ENNReal)⁻¹ * ENNReal.ofReal δ₁ ≤
      ∫⁻ u in Ioo (p.1 - (q₁ : ℝ)) (p.1 + (q₁ : ℝ)),
        hlMax (fun v => (periodicLift V).indicator (fun _ => (1 : ENNReal)) (u, v)) p.2 := by
    calc ((5 : ℕ) : ENNReal)⁻¹ * ENNReal.ofReal δ₁
        = ∫⁻ _u in Ioo (θ₁ - δ₁ / 2) (θ₁ + δ₁ / 2), ((5 : ℕ) : ENNReal)⁻¹ := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Real.volume_Ioo]
          congr 2; ring
      _ ≤ ∫⁻ u in Ioo (θ₁ - δ₁ / 2) (θ₁ + δ₁ / 2),
            hlMax (fun v => (periodicLift V).indicator (fun _ => (1 : ENNReal)) (u, v)) p.2 :=
          setLIntegral_mono' measurableSet_Ioo hg
      _ ≤ _ := lintegral_mono_set hJ
  dsimp [hlAvg]
  have h5_25 : ((5 : ℕ) : ENNReal)⁻¹ * ((5 : ℕ) : ENNReal)⁻¹ = ((25 : ℕ) : ENNReal)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by decide)))
      (Or.inl (ENNReal.natCast_ne_top 5)), ← Nat.cast_mul]
  have hd1_5 : ENNReal.ofReal δ₁ / ENNReal.ofReal (5 * δ₁) = ((5 : ℕ) : ENNReal)⁻¹ := by
    rw [← ENNReal.ofReal_div_of_pos (by linarith),
      show δ₁ / (5 * δ₁) = ((5 : ℕ) : ℝ)⁻¹ by push_cast; field_simp,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_natCast]
  calc ((25 : ℕ) : ENNReal)⁻¹
      = ((5 : ℕ) : ENNReal)⁻¹ * (ENNReal.ofReal δ₁ / ENNReal.ofReal (5 * δ₁)) := by
        rw [hd1_5, h5_25]
    _ ≤ ((5 : ℕ) : ENNReal)⁻¹ * (ENNReal.ofReal δ₁ / ENNReal.ofReal (2 * (q₁ : ℝ))) :=
        emul_le
          (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (by linarith)) _) _
    _ = (((5 : ℕ) : ENNReal)⁻¹ * ENNReal.ofReal δ₁) / ENNReal.ofReal (2 * (q₁ : ℝ)) := by
        rw [mul_div_assoc]
    _ ≤ _ := ENNReal.div_le_div_right h1 _

private lemma arc_single_interval {I : Set ℂ} {δ : ℝ} (hI : OMA.S_mo_481427.IsTorusArc I δ) :
    ∃ a b : ℝ, a < b ∧ b - a ≤ 3 * δ ∧
      ∀ k kᵢ aᵢ : ℕ, aᵢ < 2 ^ kᵢ →
        ((1 - 7 * dCoord k kᵢ / 8 : ℝ) : ℂ) * eI (cCoord k kᵢ aᵢ) ∈
          OMA.S_mo_481427.arcCarlesonBox I δ →
        Ioo (pBlk k + sBlk k * ((aᵢ : ℝ) / 2 ^ kᵢ))
          (pBlk k + sBlk k * (((aᵢ : ℝ) + 1) / 2 ^ kᵢ)) ⊆ Ioo a b := by
  have hδ0 := (torusArc_pos_le hI).1
  by_cases hδ1 : 1 < δ
  · refine ⟨0, 1 / 4, by norm_num, by linarith, fun k kᵢ aᵢ ha _ x hx => ?_⟩
    have hle : ((aᵢ : ℝ) + 1) / 2 ^ kᵢ ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast ha
    have h0 : 0 ≤ (aᵢ : ℝ) / 2 ^ kᵢ := by positivity
    have hs := sBlk_pos k
    have hB : x ∈ Ioo (pBlk k) (pBlk k + sBlk k) := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    exact ((blkBox_subset k) (mk_mem_prod hB hB)).1
  · push Not at hδ1
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    rcases hI with ⟨_, _, θ₀, rfl⟩ | ⟨hEq, _⟩
    · let good (m : ℤ) : Prop :=
        ∃ t : ℝ, |t - θ₀| < δ / 2 ∧ t + m * (2 * Real.pi) ∈ Ioo (0 : ℝ) (1 / 4)
      have huniq : ∀ m₁ m₂ : ℤ, good m₁ → good m₂ → m₁ = m₂ := by
        rintro m₁ m₂ ⟨t₁, ht₁, hc₁⟩ ⟨t₂, ht₂, hc₂⟩
        rw [abs_lt] at ht₁ ht₂
        have hc₁a : 0 < t₁ + m₁ * (2 * Real.pi) := hc₁.1
        have hc₁b : t₁ + m₁ * (2 * Real.pi) < 1 / 4 := hc₁.2
        have hc₂a : 0 < t₂ + m₂ * (2 * Real.pi) := hc₂.1
        have hc₂b : t₂ + m₂ * (2 * Real.pi) < 1 / 4 := hc₂.2
        have hd : |(m₁ : ℝ) - (m₂ : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
          have habs : |((m₁ : ℝ) - (m₂ : ℝ)) * (2 * Real.pi)| < 2 * Real.pi := by
            have hsub : ((m₁ : ℝ) - (m₂ : ℝ)) * (2 * Real.pi) =
                (t₁ + m₁ * (2 * Real.pi)) - (t₂ + m₂ * (2 * Real.pi)) - (t₁ - θ₀) + (t₂ - θ₀) := by
              ring
            rw [hsub]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
          rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)] at habs
          linarith
        have hltR : |((m₁ - m₂ : ℤ) : ℝ)| < (1 : ℝ) := by
          push_cast; exact lt_of_mul_lt_mul_right hd (by positivity)
        have hlt : |m₁ - m₂| < (1 : ℤ) := by exact_mod_cast hltR
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _)))
      by_cases hex : ∃ m : ℤ, good m
      · obtain ⟨m₀, hm₀⟩ := hex
        set c₀ := θ₀ + m₀ * (2 * Real.pi)
        refine ⟨c₀ - 3 * δ / 2, c₀ + 3 * δ / 2, by linarith, by linarith,
          fun k kᵢ aᵢ ha hz x hx => ?_⟩
        obtain ⟨hd, t, ht, hEq⟩ := tentCoord_in_box (Or.inl ⟨hδ0, by linarith, θ₀, rfl⟩) hz
        rcases (eI_eq_iff (cCoord k kᵢ aᵢ) t).mp hEq with ⟨m, hm⟩
        have hc_box : cCoord k kᵢ aᵢ ∈ Ioo 0 (1 / 4) := by
          have hle : ((aᵢ : ℝ) + 1) / 2 ^ kᵢ ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast ha
          have h0 : 0 ≤ (aᵢ : ℝ) / 2 ^ kᵢ := by positivity
          have hs := sBlk_pos k
          have hp : (0 : ℝ) < (2 : ℝ) ^ kᵢ := by positivity
          have h1 : (aᵢ : ℝ) / 2 ^ kᵢ < ((aᵢ : ℝ) + 1 / 2) / 2 ^ kᵢ :=
            div_lt_div_of_pos_right (by linarith) hp
          have h2 : ((aᵢ : ℝ) + 1 / 2) / 2 ^ kᵢ < ((aᵢ : ℝ) + 1) / 2 ^ kᵢ :=
            div_lt_div_of_pos_right (by linarith) hp
          have hB : cCoord k kᵢ aᵢ ∈ Ioo (pBlk k) (pBlk k + sBlk k) := by
            unfold cCoord; exact ⟨by nlinarith, by nlinarith⟩
          exact ((blkBox_subset k) (mk_mem_prod hB hB)).1
        have hmm : m = m₀ := huniq m m₀ ⟨t, ht, hm ▸ hc_box⟩ hm₀
        subst hmm
        have hxc : |x - cCoord k kᵢ aᵢ| < dCoord k kᵢ / 2 := by
          have hlo : cCoord k kᵢ aᵢ - dCoord k kᵢ / 2 =
              pBlk k + sBlk k * ((aᵢ : ℝ) / 2 ^ kᵢ) := by unfold cCoord dCoord; ring
          have hhi : cCoord k kᵢ aᵢ + dCoord k kᵢ / 2 =
              pBlk k + sBlk k * (((aᵢ : ℝ) + 1) / 2 ^ kᵢ) := by unfold cCoord dCoord; ring
          exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [abs_lt] at hxc ht
        exact ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith⟩
      · refine ⟨0, 3 * δ, by linarith, by linarith, fun k kᵢ aᵢ ha hz => ?_⟩
        exfalso
        obtain ⟨_, t, ht, hEq⟩ := tentCoord_in_box (Or.inl ⟨hδ0, by linarith, θ₀, rfl⟩) hz
        rcases (eI_eq_iff (cCoord k kᵢ aᵢ) t).mp hEq with ⟨m, hm⟩
        have hc_box : cCoord k kᵢ aᵢ ∈ Ioo 0 (1 / 4) := by
          have hle : ((aᵢ : ℝ) + 1) / 2 ^ kᵢ ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast ha
          have h0 : 0 ≤ (aᵢ : ℝ) / 2 ^ kᵢ := by positivity
          have hs := sBlk_pos k
          have hp : (0 : ℝ) < (2 : ℝ) ^ kᵢ := by positivity
          have h1 : (aᵢ : ℝ) / 2 ^ kᵢ < ((aᵢ : ℝ) + 1 / 2) / 2 ^ kᵢ :=
            div_lt_div_of_pos_right (by linarith) hp
          have h2 : ((aᵢ : ℝ) + 1 / 2) / 2 ^ kᵢ < ((aᵢ : ℝ) + 1) / 2 ^ kᵢ :=
            div_lt_div_of_pos_right (by linarith) hp
          have hB : cCoord k kᵢ aᵢ ∈ Ioo (pBlk k) (pBlk k + sBlk k) := by
            unfold cCoord; exact ⟨by nlinarith, by nlinarith⟩
          exact ((blkBox_subset k) (mk_mem_prod hB hB)).1
        exact hex ⟨m, t, ht, hm ▸ hc_box⟩
    · linarith

private lemma connected_witness (k : ℕ) {G : Finset DRect} (_hGne : G.Nonempty)
    (hGwf : ∀ R ∈ G, R.wf) {α : ℝ} (hα : 0 < α)
    (hvol : volume (⋃ R ∈ G, rectOpen (pBlk k) (sBlk k) R) =
      ENNReal.ofReal (sBlk k ^ 2 * α)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ IsConnected U ∧ U ⊆ blkBox k ∧
      (∀ R ∈ G, rectOpen (pBlk k) (sBlk k) R ⊆ U) ∧
      volume U ≤ ENNReal.ofReal ((5 / 4 : ℝ) * sBlk k ^ 2 * α) := by
  set p := pBlk k
  set s := sBlk k
  have hs : 0 < s := sBlk_pos k
  set γ := min (s / 2) (s * α / (8 * ((G.card : ℝ) + 1)))
  have hγ : 0 < γ := lt_min (by linarith) (by positivity)
  have hγs : γ < s := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let spine : Set (ℝ × ℝ) := Ioo p (p + s) ×ˢ Ioo p (p + γ)
  let u₁ (R : DRect) : ℝ := p + s * ((R.a₁ : ℝ) / 2 ^ R.k₁)
  let v₁ (R : DRect) : ℝ := p + s * (((R.a₁ : ℝ) + 1) / 2 ^ R.k₁)
  let v₂ (R : DRect) : ℝ := p + s * (((R.a₂ : ℝ) + 1) / 2 ^ R.k₂)
  let stem (R : DRect) : Set (ℝ × ℝ) := Ioo (u₁ R) (min (v₁ R) (u₁ R + γ)) ×ˢ Ioo p (v₂ R)
  let branch (R : DRect) : Set (ℝ × ℝ) := stem R ∪ rectOpen p s R
  let U : Set (ℝ × ℝ) := spine ∪ ⋃ R ∈ G, branch R
  have hsp_conn : IsConnected spine :=
    ((convex_Ioo p (p + s)).prod (convex_Ioo p (p + γ))).isConnected
      ((nonempty_Ioo.mpr (by linarith)).prod (nonempty_Ioo.mpr (by linarith)))
  have hbr : ∀ R ∈ G, IsConnected (branch R) ∧ (spine ∩ branch R).Nonempty ∧
      stem R ⊆ blkBox k ∧ volume (stem R) ≤ ENNReal.ofReal (s * γ) := by
    intro R hR
    have hwf := hGwf R hR
    have hu₁v₁ : u₁ R < v₁ R := by
      have : (R.a₁ : ℝ) / 2 ^ R.k₁ < ((R.a₁ : ℝ) + 1) / 2 ^ R.k₁ :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      dsimp [u₁, v₁]; nlinarith
    have hpu₁ : p ≤ u₁ R := le_add_of_nonneg_right (by positivity)
    have hv₁ps : v₁ R ≤ p + s := by
      have : ((R.a₁ : ℝ) + 1) / 2 ^ R.k₁ ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hwf.1
      dsimp [v₁]; nlinarith
    set u₂ := p + s * ((R.a₂ : ℝ) / 2 ^ R.k₂)
    have hpu₂ : p ≤ u₂ := le_add_of_nonneg_right (by positivity)
    have hu₂v₂ : u₂ < v₂ R := by
      have : (R.a₂ : ℝ) / 2 ^ R.k₂ < ((R.a₂ : ℝ) + 1) / 2 ^ R.k₂ :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      dsimp [u₂, v₂]; nlinarith
    have hv₂ps : v₂ R ≤ p + s := by
      have : ((R.a₂ : ℝ) + 1) / 2 ^ R.k₂ ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hwf.2
      dsimp [v₂]; nlinarith
    set w₁ := min (v₁ R) (u₁ R + γ)
    have hu₁w₁ : u₁ R < w₁ := lt_min hu₁v₁ (by linarith)
    have hw₁v₁ : w₁ ≤ v₁ R := min_le_left _ _
    have hst_conn : IsConnected (stem R) :=
      ((convex_Ioo (u₁ R) w₁).prod (convex_Ioo p (v₂ R))).isConnected
        ((nonempty_Ioo.mpr hu₁w₁).prod (nonempty_Ioo.mpr (by linarith)))
    have hrc_conn : IsConnected (rectOpen p s R) :=
      ((convex_Ioo _ _).prod (convex_Ioo _ _)).isConnected (rectOpen_nonempty hs R)
    have hmeet_rc : (stem R ∩ rectOpen p s R).Nonempty :=
      ⟨((u₁ R + w₁) / 2, (u₂ + v₂ R) / 2),
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    set w₂ := min (p + γ) (v₂ R)
    have hpw₂ : p < w₂ := lt_min (by linarith) (by linarith)
    have hmeet_sp : (spine ∩ branch R).Nonempty :=
      ⟨((u₁ R + w₁) / 2, (p + w₂) / 2),
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [min_le_left (p + γ) (v₂ R)]⟩⟩,
        Or.inl ⟨⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith [min_le_right (p + γ) (v₂ R)]⟩⟩⟩
    have hst_sub : stem R ⊆ blkBox k :=
      prod_mono (Ioo_subset_Ioo hpu₁ (hw₁v₁.trans hv₁ps)) (Ioo_subset_Ioo le_rfl hv₂ps)
    have hst_vol : volume (stem R) ≤ ENNReal.ofReal (s * γ) := by
      rw [vol_prod, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : w₁ - u₁ R ≤ γ := by linarith [min_le_right (v₁ R) (u₁ R + γ)]
      have h2 : v₂ R - p ≤ s := by linarith
      nlinarith
    exact ⟨IsConnected.union (H := hmeet_rc) hst_conn hrc_conn, hmeet_sp, hst_sub, hst_vol⟩
  refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_biUnion fun R _ =>
      (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo))
  · have hconn : ∀ H : Finset DRect, H ⊆ G → IsConnected (spine ∪ ⋃ R ∈ H, branch R) := by
      classical
      intro H
      induction H using Finset.induction_on with
      | empty => intro _; simpa using hsp_conn
      | @insert R H _ ih =>
        intro hsub
        have hRG : R ∈ G := hsub (Finset.mem_insert_self R H)
        have hHG : H ⊆ G := (Finset.subset_insert R H).trans hsub
        have hEq : (spine ∪ ⋃ S ∈ insert R H, branch S) =
            (spine ∪ ⋃ S ∈ H, branch S) ∪ branch R := by
          ext x; simp only [mem_union, mem_iUnion, Finset.mem_insert]
          constructor
          · rintro (hs | ⟨S, rfl | hS, hx⟩)
            · exact Or.inl (Or.inl hs)
            · exact Or.inr hx
            · exact Or.inl (Or.inr ⟨S, hS, hx⟩)
          · rintro ((hs | ⟨S, hS, hx⟩) | hx)
            · exact Or.inl hs
            · exact Or.inr ⟨S, Or.inr hS, hx⟩
            · exact Or.inr ⟨R, Or.inl rfl, hx⟩
        rw [hEq]
        have hmeet : ((spine ∪ ⋃ S ∈ H, branch S) ∩ branch R).Nonempty := by
          rcases (hbr R hRG).2.1 with ⟨x, hxs, hxb⟩
          exact ⟨x, Or.inl hxs, hxb⟩
        exact IsConnected.union (H := hmeet) (ih hHG) (hbr R hRG).1
    exact hconn G Subset.rfl
  · refine union_subset (prod_mono Subset.rfl (Ioo_subset_Ioo le_rfl (by linarith))) ?_
    exact iUnion₂_subset fun R hR =>
      union_subset (hbr R hR).2.2.1 (rectOpen_subset_box hs (hGwf R hR))
  · intro R hR x hx
    exact Or.inr (mem_iUnion₂.mpr ⟨R, hR, Or.inr hx⟩)
  · have hUsub : U ⊆ (spine ∪ ⋃ R ∈ G, stem R) ∪ ⋃ R ∈ G, rectOpen p s R := by
      intro x hx
      rcases hx with hsp | hbu
      · exact Or.inl (Or.inl hsp)
      · rcases mem_iUnion₂.mp hbu with ⟨R, hR, hst | hrc⟩
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨R, hR, hst⟩))
        · exact Or.inr (mem_iUnion₂.mpr ⟨R, hR, hrc⟩)
    have hγ_le : γ ≤ s * α / (8 * ((G.card : ℝ) + 1)) := min_le_right _ _
    have hsp_vol : volume spine ≤ ENNReal.ofReal (s ^ 2 * α / 8) := by
      rw [vol_prod, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : s * α / (8 * ((G.card : ℝ) + 1)) ≤ s * α / 8 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num)
          (by linarith [show (0 : ℝ) ≤ (G.card : ℝ) by positivity])
      have := mul_le_mul_of_nonneg_left (hγ_le.trans h1) hs.le
      nlinarith
    have hst_sum : volume (⋃ R ∈ G, stem R) ≤ ENNReal.ofReal (s ^ 2 * α / 8) := by
      calc volume (⋃ R ∈ G, stem R)
          ≤ ∑ R ∈ G, volume (stem R) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _R ∈ G, ENNReal.ofReal (s * γ) := Finset.sum_le_sum fun R hR => (hbr R hR).2.2.2
        _ = ENNReal.ofReal ((G.card : ℝ) * (s * γ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (s ^ 2 * α / 8) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (G.card : ℝ) * (s * γ) ≤
                (G.card : ℝ) * (s * (s * α / (8 * ((G.card : ℝ) + 1)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ_le hs.le)
                (Nat.cast_nonneg _)
            refine h1.trans ?_
            have hden : (0 : ℝ) < (G.card : ℝ) + 1 := by positivity
            rw [show (G.card : ℝ) * (s * (s * α / (8 * ((G.card : ℝ) + 1)))) =
              (s ^ 2 * α / 8) * ((G.card : ℝ) / ((G.card : ℝ) + 1)) by field_simp]
            refine mul_le_of_le_one_right (by positivity) ((div_le_one hden).mpr ?_)
            linarith [show (0 : ℝ) ≤ (G.card : ℝ) by positivity]
    calc volume U
        ≤ volume spine + volume (⋃ R ∈ G, stem R) +
            volume (⋃ R ∈ G, rectOpen p s R) :=
          (measure_mono hUsub).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
      _ ≤ ENNReal.ofReal (s ^ 2 * α / 8) + ENNReal.ofReal (s ^ 2 * α / 8) +
            ENNReal.ofReal (s ^ 2 * α) := add_le_add (add_le_add hsp_vol hst_sum) hvol.le
      _ = ENNReal.ofReal ((5 / 4 : ℝ) * s ^ 2 * α) := by
          have hsa : 0 ≤ s ^ 2 * α := mul_nonneg (sq_nonneg s) hα.le
          have hsa8 : 0 ≤ s ^ 2 * α / 8 := div_nonneg hsa (by norm_num)
          rw [← ENNReal.ofReal_add hsa8 hsa8,
            ← ENNReal.ofReal_add (add_nonneg hsa8 hsa8) hsa]
          congr 1; ring

/-- Jafari's Theorem 2.3 rectangle-reduction claim fails for finite Carleson measures on `𝔻²`. -/
private lemma measure_sum_le {α : Type*} [MeasurableSpace α] (m : ℕ → Measure α) (S : Set α) :
    Measure.sum m S ≤ ∑' k, m k S := by
  let T : Set α := ⋂ k, toMeasurable (m k) S
  have hTm : MeasurableSet T := MeasurableSet.iInter fun k => measurableSet_toMeasurable (m k) S
  have hST : S ⊆ T := subset_iInter fun k => subset_toMeasurable (m k) S
  calc Measure.sum m S ≤ Measure.sum m T := measure_mono hST
    _ = ∑' k, m k T := Measure.sum_apply m hTm
    _ ≤ ∑' k, m k S := ENNReal.tsum_le_tsum fun k =>
        (measure_mono (iInter_subset _ k)).trans_eq (measure_toMeasurable S)

lemma counterexample : ¬ (type_of% @OMA.S_mo_481427.main) := by
  intro hmain
  classical
  choose Nq Fq G M hFq hGsub hGne hMk hGd hGeq hGpack using exists_extremal_subfamily
  have hMpos : ∀ k, 0 < M k := fun k => lt_trans (by positivity) (hMk k)
  have hGinfo : ∀ k, ∀ R ∈ G k, R.wf ∧ R.k₁ ≤ Nq k ∧ R.k₂ ≤ Nq k :=
    fun k R hR => (hFq k).1 R (hGsub k hR)
  let wt (k : ℕ) (R : DRect) : ENNReal := ENNReal.ofReal (sBlk k ^ 2 * (R.area / M k))
  let μBlk (k : ℕ) : Measure (ℂ × ℂ) := ∑ R ∈ G k, wt k R • Measure.dirac (tentPt k R)
  let μ : Measure (ℂ × ℂ) := Measure.sum μBlk
  have hμBlk_apply : ∀ k (S : Set (ℂ × ℂ)), MeasurableSet S →
      μBlk k S = ENNReal.ofReal (sBlk k ^ 2 * ∑ R ∈ G k with tentPt k R ∈ S, R.area / M k) := by
    intro k S hS
    simp only [μBlk, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply' _ hS,
      smul_eq_mul, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    have hnn : ∀ R ∈ (G k).filter (fun R => tentPt k R ∈ S), 0 ≤ R.area / M k :=
      fun R _ => div_nonneg (by unfold DRect.area; positivity) (hMpos k).le
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (fun R hR => mul_nonneg (sq_nonneg _) (hnn R hR))]
  have hμBlk_le : ∀ k (S : Set (ℂ × ℂ)),
      μBlk k S ≤ ENNReal.ofReal (sBlk k ^ 2 * ∑ R ∈ G k with tentPt k R ∈ S, R.area / M k) := by
    intro k S
    let T : Set (ℂ × ℂ) := ⋃ R ∈ (G k).filter (fun R => tentPt k R ∈ S), {tentPt k R}
    have hTm : MeasurableSet T :=
      Finset.measurableSet_biUnion _ fun _ _ => measurableSet_singleton _
    have hle : μBlk k S ≤ μBlk k T := by
      simp only [μBlk, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
      refine Finset.sum_le_sum fun R hR => emul_le ?_ _
      by_cases hm : tentPt k R ∈ S
      · have hRT : tentPt k R ∈ T :=
          mem_iUnion₂.mpr ⟨R, Finset.mem_filter.mpr ⟨hR, hm⟩, rfl⟩
        rw [Measure.dirac_apply_of_mem hRT]
        exact (measure_mono (subset_univ S)).trans_eq (by simp)
      · have hsub0 : S ⊆ ({tentPt k R} : Set (ℂ × ℂ))ᶜ := fun x hx hEq =>
          hm (by rwa [← mem_singleton_iff.mp hEq])
        have h0 : Measure.dirac (tentPt k R) S = 0 :=
          measure_mono_null hsub0
            (by rw [Measure.dirac_apply' _ (measurableSet_singleton (tentPt k R)).compl]; simp)
        simp [h0]
    have hsub : (G k).filter (fun R => tentPt k R ∈ T) ⊆
        (G k).filter (fun R => tentPt k R ∈ S) := by
      intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRG, hRT⟩
      rcases mem_iUnion₂.mp hRT with ⟨R', hR', hEq⟩
      have hRS : tentPt k R ∈ S := by
        rw [mem_singleton_iff.mp hEq]; exact (Finset.mem_filter.mp hR').2
      exact Finset.mem_filter.mpr ⟨hRG, hRS⟩
    refine hle.trans ((hμBlk_apply k T hTm).le.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        div_nonneg (by unfold DRect.area; positivity) (hMpos k).le) (sq_nonneg _))))
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hle : ∑' k, μBlk k univ ≤ ∑' k, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [hμBlk_apply k univ MeasurableSet.univ]
      simp only [mem_univ, Finset.filter_true, hGeq k]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd1 : pixDensity (Nq k) (G k) ≤ 1 := by
        unfold pixDensity
        rw [div_le_one (by positivity)]
        have := Finset.card_le_univ (pixSet (Nq k) (G k))
        rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, ← two_mul] at this
        exact_mod_cast this
      have hs : sBlk k ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
        unfold sBlk
        rw [← pow_mul, show (k + 4) * 2 = 2 * k + 8 by ring]
        calc (1 / 2 : ℝ) ^ (2 * k + 8) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (1 / 4 : ℝ) ^ k := by rw [pow_mul]; norm_num
      exact (mul_le_of_le_one_right (sq_nonneg _) hd1).trans hs
    refine lt_of_le_of_lt hle ?_
    have : (fun k : ℕ => ENNReal.ofReal ((1 / 4 : ℝ) ^ k)) =
        fun k : ℕ => (ENNReal.ofReal (1 / 4)) ^ k :=
      funext fun k => ENNReal.ofReal_pow (by norm_num) k
    rw [this, ENNReal.tsum_geometric]
    have hlt : ENNReal.ofReal (1 / 4) < 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt)
  have hcarl : OMA.S_mo_481427.IsBidiscCarlesonMeasure μ := by
    refine ⟨?_, ((207360000 : ℕ) : ENNReal), ENNReal.natCast_ne_top 207360000, ?_⟩
    · have hout_m : MeasurableSet {z : ℂ × ℂ | 1 ≤ ‖z.1‖ ∨ 1 ≤ ‖z.2‖} :=
        (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).union
          (isClosed_le continuous_const (continuous_norm.comp continuous_snd)) |>.measurableSet
      rw [Measure.sum_apply _ hout_m]
      refine ENNReal.tsum_eq_zero.mpr fun k => ?_
      rw [hμBlk_apply k _ hout_m]
      rw [Finset.sum_eq_zero (fun R hR => by
        simp only [Finset.mem_filter] at hR
        obtain ⟨hd₁, _⟩ := dCoord_bounds k R.k₁
        obtain ⟨hd₂, _⟩ := dCoord_bounds k R.k₂
        rcases hR.2 with h1 | h2
        · dsimp [tentPt] at h1; rw [norm_tentCoord] at h1; linarith
        · dsimp [tentPt] at h2; rw [norm_tentCoord] at h2; linarith),
        mul_zero, ENNReal.ofReal_zero]
    · intro V _ hVopen
      let W : Set (ℝ × ℝ) := {p | ((25 : ℕ) : ENNReal)⁻¹ ≤ strongMax (periodicLift V) p}
      have hblk : ∀ k, μBlk k (OMA.S_mo_481427.bidiscCarlesonRegion V) ≤
          volume (W ∩ blkBox k) := by
        intro k
        set H := (G k).filter fun R => tentPt k R ∈ OMA.S_mo_481427.bidiscCarlesonRegion V
        have hsub : (⋃ R ∈ H, rectOpen (pBlk k) (sBlk k) R) ⊆ W ∩ blkBox k := by
          refine iUnion₂_subset fun R hR => ?_
          rcases Finset.mem_filter.mp hR with ⟨hRG, hRV⟩
          have hwf := (hGinfo k R hRG).1
          exact subset_inter (rectOpen_subset_strongMax hwf hRV)
            (rectOpen_subset_box (sBlk_pos k) hwf)
        calc μBlk k (OMA.S_mo_481427.bidiscCarlesonRegion V)
            ≤ ENNReal.ofReal (sBlk k ^ 2 * ∑ R ∈ H, R.area / M k) := hμBlk_le k _
          _ ≤ ENNReal.ofReal (sBlk k ^ 2 * pixDensity (Nq k) H) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (hGpack k H (Finset.filter_subset _ _)) (sq_nonneg _))
          _ = volume (⋃ R ∈ H, rectOpen (pBlk k) (sBlk k) R) :=
              (volume_biUnion_rectOpen
                (fun R hR => hGinfo k R (Finset.filter_subset _ _ hR)) (sBlk_pos k)).symm
          _ ≤ volume (W ∩ blkBox k) := measure_mono hsub
      have hsumW : ∑' k, volume (W ∩ blkBox k) ≤ volume W := by
        have hm := measure_iUnion (μ := volume.restrict W) blkBox_pairwise_disjoint
          (fun _ => (isOpen_Ioo.prod isOpen_Ioo).measurableSet)
        have hr : ∀ k, (volume.restrict W) (blkBox k) = volume (W ∩ blkBox k) := fun k => by
          rw [Measure.restrict_apply (show MeasurableSet (blkBox k) from
            (isOpen_Ioo.prod isOpen_Ioo).measurableSet), inter_comm]
        simp_rw [hr] at hm; rw [← hm]
        exact ((measure_mono (subset_univ _)).trans_eq (by
          rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]))
      calc μ (OMA.S_mo_481427.bidiscCarlesonRegion V)
          ≤ ∑' k, μBlk k (OMA.S_mo_481427.bidiscCarlesonRegion V) :=
            measure_sum_le μBlk _
        _ ≤ ∑' k, volume (W ∩ blkBox k) := ENNReal.tsum_le_tsum hblk
        _ ≤ volume W := hsumW
        _ ≤ ((5760000 : ℕ) : ENNReal) * volume (periodicLift V) :=
            strongMax_meas_ge (measurableSet_periodicLift hVopen)
        _ = ((207360000 : ℕ) : ENNReal) * OMA.S_mo_481427.torusArea V := by
            rw [volume_periodicLift, ← mul_assoc, ← Nat.cast_mul]
  have hwit : ∀ k, ∃ U : Set (ℝ × ℝ), IsOpen U ∧ IsConnected U ∧ U ⊆ blkBox k ∧
      (∀ R ∈ G k, rectOpen (pBlk k) (sBlk k) R ⊆ U) ∧
      volume U ≤ ENNReal.ofReal ((5 / 4 : ℝ) * sBlk k ^ 2 *
        pixDensity (Nq k) (G k)) :=
    fun k => connected_witness k (hGne k) (fun R hR => (hGinfo k R hR).1) (hGd k)
      (volume_biUnion_rectOpen (hGinfo k) (sBlk_pos k))
  choose U hUopen hUconn hUbox hUrect hUvol using hwit
  let V : ℕ → Set (ℂ × ℂ) := fun k => torusMap '' U k
  have hVsub : ∀ k, V k ⊆ OMA.S_mo_481427.unitTorus := by
    rintro k _ ⟨θ, _, rfl⟩; exact ⟨norm_eI θ.1, norm_eI θ.2⟩
  have hVopen : ∀ k, IsOpen ((Subtype.val : OMA.S_mo_481427.unitTorus → ℂ × ℂ) ⁻¹' V k) :=
    fun k => isOpen_restrictPreimage_torusImage (hUopen k) ((hUbox k).trans (blkBox_subset k))
  have hVconn : ∀ k, IsConnected (V k) := by
    intro k
    refine (hUconn k).image torusMap ?_
    have hc : Continuous torusMap := by unfold torusMap eI; fun_prop
    exact hc.continuousOn
  have hVarea : ∀ k, OMA.S_mo_481427.torusArea (V k) = volume (U k) :=
    fun k => torusArea_torusImage ((hUbox k).trans (blkBox_subset k))
  have hVtend : Tendsto (fun k => OMA.S_mo_481427.torusArea (V k)) atTop (nhds 0) := by
    have hupper : ∀ k, OMA.S_mo_481427.torusArea (V k) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
      intro k
      calc OMA.S_mo_481427.torusArea (V k)
          = volume (U k) := hVarea k
        _ ≤ volume (blkBox k) := measure_mono (hUbox k)
        _ = ENNReal.ofReal (sBlk k ^ 2) := by
            rw [blkBox, vol_prod, Real.volume_Ioo, add_sub_cancel_left,
              ← ENNReal.ofReal_mul (sBlk_pos k).le, sq]
        _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            unfold sBlk
            rw [← pow_mul, show (k + 4) * 2 = 2 * k + 8 by ring]
            exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (show 2 * k ≤ 2 * k + 8 by omega)).trans_eq
              (by rw [pow_mul]; norm_num)
    have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 4 : ℝ) ^ k)) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) hupper
  have hVlarge : ∀ k, ENNReal.ofReal (1 / 2) * OMA.S_mo_481427.torusArea (V k) <
      μ (OMA.S_mo_481427.bidiscCarlesonRegion (V k)) := by
    intro k
    set α := pixDensity (Nq k) (G k)
    have hmem : ∀ R ∈ G k, tentPt k R ∈ OMA.S_mo_481427.bidiscCarlesonRegion (V k) := by
      intro R hR
      obtain ⟨hI₁, hI₂, hEq, hz⟩ := tentPt_mem_own k R
      exact ⟨_, _, _, _, hI₁, hI₂, hEq.trans_subset (image_mono (hUrect k R hR)), hz⟩
    have hlow : ENNReal.ofReal (sBlk k ^ 2 * α) ≤
        μ (OMA.S_mo_481427.bidiscCarlesonRegion (V k)) := by
      let T : Set (ℂ × ℂ) := ⋃ R ∈ G k, {tentPt k R}
      have hTm : MeasurableSet T :=
        Finset.measurableSet_biUnion _ fun _ _ => measurableSet_singleton _
      have hTS : T ⊆ OMA.S_mo_481427.bidiscCarlesonRegion (V k) :=
        iUnion₂_subset fun R hR _ hx => mem_singleton_iff.mp hx ▸ hmem R hR
      calc ENNReal.ofReal (sBlk k ^ 2 * α)
          = μBlk k T := by
            rw [hμBlk_apply k T hTm, Finset.filter_true_of_mem
              (fun R hR => mem_iUnion₂.mpr ⟨R, hR, rfl⟩), hGeq k]
        _ ≤ μ T := by
            rw [Measure.sum_apply _ hTm]; exact ENNReal.le_tsum k
        _ ≤ μ (OMA.S_mo_481427.bidiscCarlesonRegion (V k)) := measure_mono hTS
    calc ENNReal.ofReal (1 / 2) * OMA.S_mo_481427.torusArea (V k)
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((5 / 4 : ℝ) * sBlk k ^ 2 * α) :=
          emul_le ((hVarea k).trans_le (hUvol k)) _
      _ = ENNReal.ofReal ((5 / 8 : ℝ) * (sBlk k ^ 2 * α)) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ < ENNReal.ofReal (sBlk k ^ 2 * α) := by
          have hpos := mul_pos (sq_pos_of_pos (sBlk_pos k)) (hGd k)
          refine (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ?_
          nlinarith [mul_pos (sq_pos_of_pos (sBlk_pos k)) (hGd k)]
      _ ≤ μ (OMA.S_mo_481427.bidiscCarlesonRegion (V k)) := hlow
  obtain ⟨ε', Rseq, hε', hRrect, hRtend, hRlarge⟩ :=
    hmain μ hfin hcarl (1 / 2) V (by norm_num) hVsub hVopen hVconn hVtend hVlarge
  obtain ⟨K, hK⟩ := exists_nat_gt (288 / ε')
  have hKbound : 144 / ((K : ℝ) + 1) ≤ ε' / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε').mp (lt_trans hK (by linarith : (K : ℝ) < (K : ℝ) + 1))
    linarith
  let headAreas : Finset ℝ :=
    (Finset.range K).biUnion fun k => (G k).image fun R => sBlk k ^ 2 * R.area
  have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ k < K, ∀ R ∈ G k, η ≤ sBlk k ^ 2 * R.area := by
    by_cases hne : headAreas.Nonempty
    · obtain ⟨η, hηm, hηmin⟩ := headAreas.exists_min_image id hne
      rcases Finset.mem_biUnion.mp hηm with ⟨k₀, _, h₁⟩
      rcases Finset.mem_image.mp h₁ with ⟨R₀, _, rfl⟩
      refine ⟨sBlk k₀ ^ 2 * R₀.area,
        mul_pos (sq_pos_of_pos (sBlk_pos k₀)) (by unfold DRect.area; positivity),
        fun k hk R hR => hηmin _ (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_range.mpr hk, Finset.mem_image_of_mem _ hR⟩)⟩
    · refine ⟨1, zero_lt_one, fun k hk R hR => ?_⟩
      exact (hne ⟨_, Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hk, Finset.mem_image_of_mem _ hR⟩⟩).elim
  obtain ⟨η, hη0, hηle⟩ := hη_ex
  have hηpos : (0 : ENNReal) < ENNReal.ofReal (η / 9) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨j, hj⟩ := (hRtend.eventually (gt_mem_nhds hηpos)).exists
  specialize hRlarge j
  obtain ⟨I₁, I₂, δ₁, δ₂, hI₁, hI₂, hRj⟩ := hRrect j
  rw [hRj] at hj hRlarge
  have hδ₁ := (torusArc_pos_le hI₁).1
  have hδ₂ := (torusArc_pos_le hI₂).1
  rw [torusArea_arcRect hI₁ hI₂] at hj hRlarge
  have hsmall : 9 * (δ₁ * δ₂) < η := by
    have := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < η / 9)).mp hj
    linarith
  obtain ⟨a₁, b₁, hab₁, hlen₁, hcov₁⟩ := arc_single_interval hI₁
  obtain ⟨a₂, b₂, hab₂, hlen₂, hcov₂⟩ := arc_single_interval hI₂
  let J : Set (ℝ × ℝ) := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hJvol : volume J ≤ ENNReal.ofReal (9 * (δ₁ * δ₂)) := by
    rw [vol_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul hlen₁ hlen₂ (by linarith) (by linarith)
    linarith
  have hcovR : ∀ k, ∀ R ∈ G k,
      tentPt k R ∈ OMA.S_mo_481427.bidiscCarlesonRegion (I₁ ×ˢ I₂) →
      rectOpen (pBlk k) (sBlk k) R ⊆ J := by
    intro k R hRG hz
    have hbox := bidiscCarlesonRegion_arcRect_subset hI₁ hI₂ hz
    have hwf := (hGinfo k R hRG).1
    exact prod_mono (hcov₁ k R.k₁ R.a₁ hwf.1 hbox.1) (hcov₂ k R.k₂ R.a₂ hwf.2 hbox.2)
  have hblk_rect : ∀ k, μBlk k (OMA.S_mo_481427.bidiscCarlesonRegion (I₁ ×ˢ I₂)) ≤
      if k < K then 0
      else ENNReal.ofReal (16 / ((K : ℝ) + 1)) * volume (J ∩ blkBox k) := by
    intro k
    split_ifs with hk
    · refine le_trans (hμBlk_le k _) ?_
      rw [Finset.filter_false_of_mem, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero]
      intro R hRG hz
      have hsub := hcovR k R hRG hz
      have hv : volume (rectOpen (pBlk k) (sBlk k) R) ≤ ENNReal.ofReal (9 * (δ₁ * δ₂)) :=
        (measure_mono hsub).trans hJvol
      rw [volume_rectOpen (sBlk_pos k)] at hv
      have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv
      linarith [hηle k hk R hRG]
    · set H := (G k).filter fun R =>
        tentPt k R ∈ OMA.S_mo_481427.bidiscCarlesonRegion (I₁ ×ˢ I₂)
      by_cases hHne : H.Nonempty
      · obtain ⟨R₀, hR₀⟩ := hHne
        rcases Finset.mem_filter.mp hR₀ with ⟨hR₀G, hR₀z⟩
        obtain ⟨pt, hpt⟩ := rectOpen_nonempty (sBlk_pos k) R₀
        have hptJ := hcovR k R₀ hR₀G hR₀z hpt
        have hptB := rectOpen_subset_box (sBlk_pos k) (hGinfo k R₀ hR₀G).1 hpt
        set u₁ := max a₁ (pBlk k)
        set v₁ := min b₁ (pBlk k + sBlk k)
        set u₂ := max a₂ (pBlk k)
        set v₂ := min b₂ (pBlk k + sBlk k)
        have hu₁v₁ : u₁ < v₁ :=
          lt_of_le_of_lt (max_le hptJ.1.1.le hptB.1.1.le) (lt_min hptJ.1.2 hptB.1.2)
        have hu₂v₂ : u₂ < v₂ :=
          lt_of_le_of_lt (max_le hptJ.2.1.le hptB.2.1.le) (lt_min hptJ.2.2 hptB.2.2)
        have hs := sBlk_pos k
        set u₁' := (u₁ - pBlk k) / sBlk k
        set v₁' := (v₁ - pBlk k) / sBlk k
        set u₂' := (u₂ - pBlk k) / sBlk k
        set v₂' := (v₂ - pBlk k) / sBlk k
        have h1' : u₁' < v₁' := div_lt_div_of_pos_right (by linarith) hs
        have h2' : u₂' < v₂' := div_lt_div_of_pos_right (by linarith) hs
        have hpack := quilt_rect_packing (hFq k) h1' h2'
        have hHsub : H ⊆ (Fq k).filter
            (fun R => rectOpen 0 1 R ⊆ Ioo u₁' v₁' ×ˢ Ioo u₂' v₂') := by
          intro R hR
          rcases Finset.mem_filter.mp hR with ⟨hRG, hRz⟩
          refine Finset.mem_filter.mpr ⟨hGsub k hRG, fun q hq => ?_⟩
          simp only [rectOpen, zero_add, one_mul, mem_prod, mem_Ioo] at hq
          have hmem : (pBlk k + sBlk k * q.1, pBlk k + sBlk k * q.2) ∈
              rectOpen (pBlk k) (sBlk k) R :=
            ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩,
              ⟨by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩⟩
          have hJ' := hcovR k R hRG hRz hmem
          have hB' := rectOpen_subset_box hs (hGinfo k R hRG).1 hmem
          have hi₁ : pBlk k + sBlk k * q.1 ∈ Ioo u₁ v₁ :=
            ⟨max_lt hJ'.1.1 hB'.1.1, lt_min hJ'.1.2 hB'.1.2⟩
          have hi₂ : pBlk k + sBlk k * q.2 ∈ Ioo u₂ v₂ :=
            ⟨max_lt hJ'.2.1 hB'.2.1, lt_min hJ'.2.2 hB'.2.2⟩
          exact ⟨⟨by dsimp [u₁']; rw [div_lt_iff₀ hs]; linarith [hi₁.1],
              by dsimp [v₁']; rw [lt_div_iff₀ hs]; linarith [hi₁.2]⟩,
            ⟨by dsimp [u₂']; rw [div_lt_iff₀ hs]; linarith [hi₂.1],
              by dsimp [v₂']; rw [lt_div_iff₀ hs]; linarith [hi₂.2]⟩⟩
        have hsum_le : sBlk k ^ 2 * ∑ R ∈ H, R.area / M k ≤
            (16 / ((K : ℝ) + 1)) * ((v₁ - u₁) * (v₂ - u₂)) := by
          have h1 : ∑ R ∈ H, R.area ≤ 16 * ((v₁' - u₁') * (v₂' - u₂')) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hHsub
              (fun _ _ _ => by unfold DRect.area; positivity)).trans hpack
          have hKM : (K : ℝ) + 1 ≤ M k := by
            have : (K : ℝ) ≤ k := by exact_mod_cast not_lt.mp hk
            linarith [hMk k]
          rw [← Finset.sum_div]
          have h2 : (∑ R ∈ H, R.area) / M k ≤ (16 * ((v₁' - u₁') * (v₂' - u₂'))) / ((K : ℝ) + 1) :=
            div_le_div₀ (by positivity) h1 (by positivity) hKM
          refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
          dsimp [u₁', v₁', u₂', v₂']; field_simp; ring
        have hinter : J ∩ blkBox k = Ioo u₁ v₁ ×ˢ Ioo u₂ v₂ := by
          ext q; simp [J, blkBox, u₁, v₁, u₂, v₂, mem_prod, mem_Ioo]
          tauto
        calc μBlk k (OMA.S_mo_481427.bidiscCarlesonRegion (I₁ ×ˢ I₂))
            ≤ ENNReal.ofReal (sBlk k ^ 2 * ∑ R ∈ H, R.area / M k) := hμBlk_le k _
          _ ≤ ENNReal.ofReal ((16 / ((K : ℝ) + 1)) * ((v₁ - u₁) * (v₂ - u₂))) :=
              ENNReal.ofReal_le_ofReal hsum_le
          _ = ENNReal.ofReal (16 / ((K : ℝ) + 1)) * volume (J ∩ blkBox k) := by
              rw [hinter, vol_prod, Real.volume_Ioo, Real.volume_Ioo,
                ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by positivity)]
      · have hemp : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hHne
        refine (hμBlk_le k _).trans ?_
        change ENNReal.ofReal (sBlk k ^ 2 * ∑ R ∈ H, R.area / M k) ≤ _
        rw [hemp, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
  have hsumJ : ∑' k, volume (J ∩ blkBox k) ≤ volume J := by
    have hm := measure_iUnion (μ := volume.restrict J) blkBox_pairwise_disjoint
      (fun _ => (isOpen_Ioo.prod isOpen_Ioo).measurableSet)
    have hr : ∀ k, (volume.restrict J) (blkBox k) = volume (J ∩ blkBox k) := fun k => by
      rw [Measure.restrict_apply (show MeasurableSet (blkBox k) from
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet), inter_comm]
    simp_rw [hr] at hm; rw [← hm]
    exact (measure_mono (subset_univ _)).trans_eq (by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter])
  have hupper : μ (OMA.S_mo_481427.bidiscCarlesonRegion (I₁ ×ˢ I₂)) ≤
      ENNReal.ofReal (ε' / 2) * ENNReal.ofReal (δ₁ * δ₂) := by
    calc μ (OMA.S_mo_481427.bidiscCarlesonRegion (I₁ ×ˢ I₂))
        ≤ ∑' k, μBlk k (OMA.S_mo_481427.bidiscCarlesonRegion (I₁ ×ˢ I₂)) :=
          measure_sum_le μBlk _
      _ ≤ ∑' k, ENNReal.ofReal (16 / ((K : ℝ) + 1)) * volume (J ∩ blkBox k) := by
          refine ENNReal.tsum_le_tsum fun k => (hblk_rect k).trans ?_
          split_ifs <;> simp
      _ = ENNReal.ofReal (16 / ((K : ℝ) + 1)) * ∑' k, volume (J ∩ blkBox k) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (16 / ((K : ℝ) + 1)) * ENNReal.ofReal (9 * (δ₁ * δ₂)) :=
          emul_le (hsumJ.trans hJvol) _
      _ = ENNReal.ofReal (144 / ((K : ℝ) + 1)) * ENNReal.ofReal (δ₁ * δ₂) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (ε' / 2) * ENNReal.ofReal (δ₁ * δ₂) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hKbound) (bot_le)
  have hstrict : ENNReal.ofReal (ε' / 2) * ENNReal.ofReal (δ₁ * δ₂) <
      ENNReal.ofReal ε' * ENNReal.ofReal (δ₁ * δ₂) := by
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hε'.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε' (mul_pos hδ₁ hδ₂))).mpr
      (by nlinarith [mul_pos hδ₁ hδ₂])
  exact not_lt_of_ge hupper (lt_trans hstrict hRlarge)

end Mathoverflow481427

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481427.main) :=
  Mathoverflow481427.counterexample
