import OMAReductions.R_Green23_green_23_R2

/-
Green 23, ratio formulation. Based on Frantzikinakis, Klurman and Moreira,
Partition regularity of Pythagorean pairs, arXiv:2309.10636, Sections 2 and 4.

We use a three-parameter box so that three Cauchy-Schwarz steps leave just
a one-variable multiplicative function evaluated on an additive cube.
The other input concerns only the change of a single progression under
dilation. Both inputs are pointwise in the function. Neither involves a
colouring, a spectral measure, or a pair of quadratic forms.

The finite torus Fourier construction below is adapted from the repository
proof of Green23.green_23.R1.H1. Its boundary estimate is also used a second
time, now for cancellation in the modulus. We work directly on the compact
torus and use three successive limsup sets, so there is no need to assume
existence of any correlation limits on the pretentious side.
-/

namespace OMA.R_Green23_green_23_R2_H1_R1

open Filter MeasureTheory
open scoped BigOperators Topology

/-- A box version of order-three uniformity for aperiodic functions.
The three coordinates have coefficients 1, 1 and 2.

A route to this input is Frantzikinakis and Host, arXiv:1403.0945,
Theorem 2.5 and Proposition A.5. Work modulo 2Q(a+6)(N+1)+1, so both
Q and 2 are units and the sampled arguments do not wrap. Freeze the
second copy of each coordinate. Of the eight factors only the vertex
using all three first copies depends on all three remaining variables.
Box Cauchy-Schwarz on the cyclic group bounds the average by the Gowers
U³ norm with a bounded loss for the three interval restrictions. -/
def H1 : Prop :=
  ∀ f : ℕ → ℂ, (∀ n, 0 < n → ‖f n‖ = 1) →
    (∀ m n, 0 < m → 0 < n → f (m*n) = f m * f n) →
    (∀ q : ℕ, 0 < q → ∀ b : ℕ, Tendsto
      (fun N : ℕ => 𝔼 i : Fin (N+1), f (q * (i.val+1) + b)) atTop (𝓝 0)) →
    ∀ Q : ℕ, 0 < Q → ∀ a : ℕ,
      let D := fun {X Y Z : Type} (F : X → Y → Z → ℂ) (y : Y) (z : Z) (p : X × X) =>
        F p.1 y z * star (F p.2 y z)
      Tendsto (fun N : ℕ =>
        let F := fun i j l : Fin (N+1) =>
          f (Q * (a * (N+1) + i.val + j.val + 2*l.val + 1) + 1)
        𝔼 x, 𝔼 y, 𝔼 z, D (D (D F)) x y z) atTop (𝓝 0)

/-- A one-dimensional consequence of pretentious concentration
(FKM Proposition 2.5 and the divisible modulus variant following it).
The model g is a unit phase continuous in the relative scale. In the usual
application g(r) = r^(it). The common phase of concentration cancels
on comparing the progressions with steps Q and rQ.

More explicitly, use Frantzikinakis and Host, Proposition 2.4, then
Klurman, Mangerel, Pohoata and Teräväinen, arXiv:1911.06265, Lemma 2.5.
Apply concentration at step Q on the single interval up to rM with
mean error below ε/(2r). Both sums of errors at indices t and rt are
bounded by the full sum, and the model phases differ by the factor g(r).
This allows the threshold for M to depend on Q. -/
def H2 : Prop :=
  ∀ f : ℕ → ℂ, (∀ n, 0 < n → ‖f n‖ = 1) →
    (∀ m n, 0 < m → 0 < n → f (m*n) = f m * f n) →
    ¬ (∀ q : ℕ, 0 < q → ∀ b : ℕ, Tendsto
      (fun N : ℕ => 𝔼 i : Fin (N+1), f (q * (i.val+1) + b)) atTop (𝓝 0)) →
    ∃ g : ℕ → ℂ, (∀ r, 0 < r → ‖g r‖ = 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r s : ℕ, 0 < r → 0 < s →
        |(r : ℝ) - s| < δ * s → ‖g r - g s‖ < ε) ∧
      ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧
        ∀ Q : ℕ, 0 < Q → d ∣ Q → ∀ᶠ M : ℕ in atTop,
          (∑ t ∈ Finset.Icc 1 M, ‖f (r * Q * t + 1) - g r * f (Q * t + 1)‖) ≤ ε * M

open scoped ENNReal

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

private abbrev Space := ℕ → Circle

section

/- Prime-factorization model of a finite multiplicative color space. -/

open Filter
open scoped BigOperators Topology

private abbrev Torus (m : ℕ) := Fin m → ZMod m

private def translation (m r : ℕ) : Torus m :=
  fun i => (r.factorization i.val : ZMod m)

private noncomputable def decode (m : ℕ) (x : Torus m) : ℕ :=
  ∏ i : Fin m, if i.val.Prime then i.val ^ (x i).val else 1

@[simp] private theorem translation_one (m : ℕ) : translation m 1 = 0 := by
  funext i
  simp [translation]

private theorem translation_mul (m : ℕ) {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    translation m (r * s) = translation m r + translation m s := by
  funext i
  simp [translation, Nat.factorization_mul hr hs]

private theorem decode_pos (m : ℕ) (x : Torus m) : 0 < decode m x := by
  unfold decode
  apply Finset.prod_pos
  intro i hi
  split_ifs with hp
  · exact pow_pos hp.pos _
  · exact Nat.one_pos

private theorem factorization_range {m r : ℕ} (hr : 0 < r) (hm : r < m) :
    (∏ i : Fin m, if i.val.Prime then i.val ^ (r.factorization i.val) else 1) = r := by
  rw [Fin.prod_univ_eq_prod_range
    (fun p : ℕ => if p.Prime then p ^ r.factorization p else 1) m]
  have hsupport : r.factorization.support ⊆ Finset.range m := by
    intro p hp
    have hp' := Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hp)
    exact Finset.mem_range.mpr ((Nat.le_of_dvd hr hp').trans_lt hm)
  calc
    (∏ p ∈ Finset.range m, if p.Prime then p ^ r.factorization p else 1)
        = ∏ p ∈ Finset.range m, p ^ r.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      by_cases h : p.Prime
      · simp [h]
      · simp [h, Nat.factorization_eq_zero_of_not_prime r h]
    _ = r := by
      rw [← r.factorization.prod_of_support_subset hsupport (fun p k => p ^ k)
        (fun p _ => pow_zero p), Nat.prod_factorization_pow_eq_self hr.ne']

private theorem decode_add_translation {m r : ℕ} [NeZero m] (x : Torus m)
    (hr : 0 < r) (hm : r < m)
    (hw : ∀ i : Fin m, (x i).val + r.factorization i.val < m) :
    decode m (x + translation m r) = decode m x * r := by
  have hval (i : Fin m) :
      ((x + translation m r) i).val = (x i).val + r.factorization i.val := by
    have hlt : r.factorization i.val < m := by have := hw i; omega
    change (x i + (r.factorization i.val : ZMod m)).val = _
    rw [ZMod.val_add, ZMod.val_natCast_of_lt hlt, Nat.mod_eq_of_lt (hw i)]
  calc
    decode m (x + translation m r) =
        ∏ i : Fin m,
          (if i.val.Prime then i.val ^ (x i).val else 1) *
          (if i.val.Prime then i.val ^ r.factorization i.val else 1) := by
      unfold decode
      apply Finset.prod_congr rfl
      intro i hi
      by_cases hp : i.val.Prime
      · simp only [hp, if_true]
        rw [hval i, pow_add]
      · simp [hp]
    _ = decode m x * r := by
      rw [Finset.prod_mul_distrib, factorization_range hr hm]
      rfl

private noncomputable def coincidences {α : Type*} (c : ℕ → α)
    (m : ℕ) [NeZero m] (r s : ℕ) : Finset (Torus m) := by
  classical
  exact Finset.univ.filter fun x =>
    c (decode m (x + translation m r)) = c (decode m (x + translation m s))

private noncomputable def overlapRatio {α : Type*} (c : ℕ → α) (m r s : ℕ) : ℝ :=
  if hm : m = 0 then 0 else
    letI : NeZero m := ⟨hm⟩
    ((coincidences c m r s).card : ℝ) / Fintype.card (Torus m)

private theorem overlapRatio_eq {α : Type*} (c : ℕ → α) (m r s : ℕ) [NeZero m] :
    overlapRatio c m r s = ((coincidences c m r s).card : ℝ) / Fintype.card (Torus m) := by
  simp [overlapRatio, NeZero.ne m]

private theorem overlapRatio_nonneg {α : Type*} (c : ℕ → α) (m r s : ℕ) :
    0 ≤ overlapRatio c m r s := by
  by_cases hm : m = 0
  · simp [overlapRatio, hm]
  · let _ : NeZero m := ⟨hm⟩
    rw [overlapRatio_eq]
    positivity

private def wrapBudget (r s : ℕ) : ℕ :=
  ∑ p ∈ Finset.range (max r s + 1), (r.factorization p + s.factorization p)

private theorem wrapBudget_eq {m r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hm : max r s < m) :
    (∑ i : Fin m, (r.factorization i.val + s.factorization i.val)) = wrapBudget r s := by
  rw [Fin.sum_univ_eq_sum_range
    (fun p : ℕ => r.factorization p + s.factorization p) m, wrapBudget]
  symm
  apply Finset.sum_subset (Finset.range_mono hm)
  intro p hp hnot
  have hmp : max r s < p := by
    have : ¬ p < max r s + 1 := fun h => hnot (Finset.mem_range.mpr h)
    omega
  have hzero (t : ℕ) (ht : 0 < t) (hlt : t < p) : t.factorization p = 0 := by
    by_contra hn
    exact (not_le_of_gt hlt) (Nat.le_of_dvd ht (Nat.dvd_of_factorization_pos hn))
  rw [hzero r hr ((le_max_left r s).trans_lt hmp),
    hzero s hs ((le_max_right r s).trans_lt hmp), Nat.add_zero]

private def wrapAt (m : ℕ) [NeZero m] (i : Fin m) (e : ℕ) : Finset (Torus m) :=
  Finset.univ.filter fun x => m ≤ (x i).val + e

private theorem card_wrapAt_le {m : ℕ} [NeZero m] (i : Fin m) (e : ℕ) :
    (wrapAt m i e).card ≤ e * m ^ (m - 1) := by
  classical
  let B : Finset (ZMod m) := Finset.univ.filter fun z => m ≤ z.val + e
  have hB : B.card ≤ e := by
    rw [← Finset.card_range e]
    apply Finset.card_le_card_of_injOn (fun z : ZMod m => m - 1 - z.val)
    · intro z hz
      have hz' : m ≤ z.val + e := (Finset.mem_filter.mp hz).2
      apply Finset.mem_range.mpr
      change m - 1 - z.val < e
      have := ZMod.val_lt z
      omega
    · intro z hz w hw he
      apply ZMod.val_injective m
      change m - 1 - z.val = m - 1 - w.val at he
      have hz' := ZMod.val_lt z
      have hw' := ZMod.val_lt w
      omega
  let C : Fin m → Finset (ZMod m) := fun j => if j = i then B else Finset.univ
  have hC : wrapAt m i e = Fintype.piFinset C := by
    ext x
    rw [Fintype.mem_piFinset]
    constructor
    · intro hx j
      by_cases hj : j = i
      · subst j
        simpa [C, B, wrapAt] using hx
      · simp [C, hj]
    · intro hx
      have hi := hx i
      simpa [C, B, wrapAt] using hi
  have hprod : (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, (C j).card) =
      m ^ (m - 1) := by
    calc
      _ = ∏ _ ∈ (Finset.univ : Finset (Fin m)).erase i, m := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [C, (Finset.mem_erase.mp hj).1]
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [hC, Fintype.card_piFinset,
    ← Finset.mul_prod_erase Finset.univ (fun j => (C j).card) (Finset.mem_univ i), hprod]
  simpa [C] using Nat.mul_le_mul_right (m ^ (m - 1)) hB

private theorem boundary {r s m : ℕ} [NeZero m]
    (hr : 0 < r) (hs : 0 < s) (hm : max r s < m)
    (B : Finset (Torus m))
    (h : ∀ x ∈ B, ¬ (decode m (x + translation m r) = decode m x * r ∧
      decode m (x + translation m s) = decode m x * s)) :
    (B.card : ℝ) / Fintype.card (Torus m) ≤ (wrapBudget r s : ℝ) / m := by
  classical
  have hm0 : 0 < m := by omega
  let e : Fin m → ℕ := fun i => r.factorization i.val + s.factorization i.val
  have hsub : B ⊆ Finset.univ.biUnion (fun i => wrapAt m i (e i)) := by
    intro x hx
    by_contra hn
    have hgood (i : Fin m) : (x i).val + e i < m := by
      by_contra! hi
      exact hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hi⟩⟩)
    have hwr (i : Fin m) : (x i).val + r.factorization i.val < m := by
      have hi := hgood i
      dsimp [e] at hi
      omega
    have hws (i : Fin m) : (x i).val + s.factorization i.val < m := by
      have hi := hgood i
      dsimp [e] at hi
      omega
    exact h x hx ⟨decode_add_translation x hr ((le_max_left r s).trans_lt hm) hwr,
      decode_add_translation x hs ((le_max_right r s).trans_lt hm) hws⟩
  have hcard : B.card ≤ wrapBudget r s * m ^ (m - 1) := by
    calc
      _ ≤ (Finset.univ.biUnion (fun i => wrapAt m i (e i))).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin m, (wrapAt m i (e i)).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin m, e i * m ^ (m - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact card_wrapAt_le i (e i)
      _ = _ := by rw [← Finset.sum_mul, wrapBudget_eq hr hs hm]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hpR : 0 < (m : ℝ) ^ (m - 1) := pow_pos hmR _
  have hexp : (m : ℝ) ^ m = (m : ℝ) ^ (m - 1) * m := by
    have hpow := pow_succ (m : ℝ) (m - 1)
    rwa [show (m - 1) + 1 = m by omega] at hpow
  have hcast : (B.card : ℝ) ≤
      (wrapBudget r s : ℝ) * (m : ℝ) ^ (m - 1) := by exact_mod_cast hcard
  rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow, hexp]
  calc
    _ ≤ ((wrapBudget r s : ℝ) * (m : ℝ) ^ (m - 1)) /
        ((m : ℝ) ^ (m - 1) * m) := div_le_div_of_nonneg_right hcast (mul_pos hpR hmR).le
    _ = _ := by field_simp [hpR.ne', hmR.ne']

private theorem overlap_le {α : Type*} (c : ℕ → α) {r s m : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hm : max r s < m)
    (h : ∀ d, 0 < d → c (d * r) ≠ c (d * s)) :
    overlapRatio c m r s ≤ (wrapBudget r s : ℝ) / m := by
  classical
  have hm0 : 0 < m := by omega
  let _ : NeZero m := ⟨hm0.ne'⟩
  rw [overlapRatio_eq]
  apply boundary hr hs hm
  rintro x hx ⟨hrx, hsx⟩
  have heq := (Finset.mem_filter.mp hx).2
  rw [hrx, hsx] at heq
  exact h (decode m x) (decode_pos m x) heq

private theorem overlap_tendsto_zero {α : Type*} (c : ℕ → α) {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (h : ∀ d, 0 < d → c (d * r) ≠ c (d * s)) :
    Tendsto (fun n : ℕ => overlapRatio c (n + 2) r s) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun n : ℕ => (wrapBudget r s : ℝ) / (n + 2 : ℕ))
    (Eventually.of_forall fun n => overlapRatio_nonneg c (n+2) r s) ?_ ?_
  · filter_upwards [eventually_ge_atTop (max r s)] with n hn
    exact overlap_le c hr hs (by omega) h
  · exact (tendsto_const_div_atTop_nhds_zero_nat (wrapBudget r s : ℝ)).comp
      (tendsto_add_atTop_nat 2)

end

section

/-
The prime coordinates of a finite torus character determine its completely
multiplicative extension. Each evaluation of the extension is continuous in
the product topology on the prime coordinates.
-/

open scoped BigOperators

noncomputable section

/-- The value of the finite torus character on each prime generator. -/
private def characterPoint (m : ℕ) [NeZero m] (χ : AddChar (Torus m) ℂ) : ℕ → Circle :=
  fun p => ⟨χ (translation m p), mem_sphere_zero_iff_norm.2 (χ.norm_apply _)⟩

/-- Extend values on the primes by multiplying over the prime factorization. -/
private def extendCharacter (θ : ℕ → Circle) (r : ℕ) : ℂ :=
  r.factorization.prod (fun p e => (θ p : ℂ) ^ e)

private theorem characterPoint_one (m : ℕ) [NeZero m] :
    characterPoint m 1 = fun _ => 1 := by
  funext p
  apply Circle.ext
  change (1 : AddChar (Torus m) ℂ) (translation m p) = 1
  exact AddChar.one_apply _

private theorem extendCharacter_one : extendCharacter (fun _ => 1) = fun _ => 1 := by
  funext r
  simp [extendCharacter, Finsupp.prod]

private theorem extendCharacter_norm (θ : ℕ → Circle) (r : ℕ) (_hr : 0 < r) :
    ‖extendCharacter θ r‖ = 1 := by
  rw [extendCharacter, Finsupp.prod, Complex.norm_prod]
  simp only [norm_pow, Circle.norm_coe, one_pow, Finset.prod_const_one]

private theorem extendCharacter_mul (θ : ℕ → Circle) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) :
    extendCharacter θ (r * s) = extendCharacter θ r * extendCharacter θ s := by
  simp only [extendCharacter, Nat.factorization_mul hr.ne' hs.ne']
  exact Finsupp.prod_add_index' (fun p => pow_zero (θ p : ℂ))
    (fun p e f => pow_add (θ p : ℂ) e f)

private theorem extendCharacter_prime (θ : ℕ → Circle) {p : ℕ} (hp : p.Prime) :
    extendCharacter θ p = (θ p : ℂ) := by
  rw [extendCharacter, hp.factorization]
  simpa only [pow_one] using
    (Finsupp.prod_single_index (a := p) (b := (1 : ℕ))
      (h := fun q e => (θ q : ℂ) ^ e) (pow_zero _))

private theorem extend_characterPoint (m : ℕ) [NeZero m] (χ : AddChar (Torus m) ℂ)
    (r : ℕ) (hr : 0 < r) :
    extendCharacter (characterPoint m χ) r = χ (translation m r) := by
  revert hr
  induction r using Nat.recOnMul with
  | zero =>
      intro hr
      exact (Nat.lt_irrefl _ hr).elim
  | one =>
      intro _
      have hz : translation m 1 = 0 := by
        funext i
        simp [translation]
      simp [extendCharacter, hz]
  | prime p hp =>
      intro _
      exact extendCharacter_prime _ hp
  | mul a b ha hb =>
      intro hab
      have ha0 : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hab.ne')
      have hb0 : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hab.ne')
      rw [extendCharacter_mul _ _ _ ha0 hb0, ha ha0, hb hb0,
        translation_mul m ha0.ne' hb0.ne', AddChar.map_add_eq_mul]

private theorem continuous_extendCharacter : Continuous extendCharacter := by
  refine continuous_pi fun r => ?_
  change Continuous (fun θ : ℕ → Circle =>
    ∏ p ∈ r.factorization.support, (θ p : ℂ) ^ r.factorization p)
  exact continuous_finsetProd _ fun p _ =>
    ((continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).comp
      (continuous_apply p)).pow _

end

end

section

open scoped BigOperators

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}

private noncomputable def amplitude (b : G → Fin k) (a : Fin k) (ψ : AddChar G ℂ) : ℂ :=
  ∑ x, if b x = a then ψ x else 0

/-- The spectral energy of all color indicators at one character. -/
private noncomputable def spectralWeight (b : G → Fin k) (ψ : AddChar G ℂ) : ℝ :=
  (∑ a, Complex.normSq (amplitude b a ψ)) / (Fintype.card G : ℝ)^2

private lemma spectralWeight_nonneg (b : G → Fin k) (ψ : AddChar G ℂ) :
    0 ≤ spectralWeight b ψ :=
  div_nonneg (sum_nonneg fun _ _ => Complex.normSq_nonneg _) (sq_nonneg _)

/-- Normalized torus overlap after the two translations. -/
private noncomputable def finiteOverlap (b : G → Fin k) (u v : G) : ℝ :=
  ((univ.filter fun x => b (x+u) = b (x+v)).card : ℝ) / Fintype.card G

private lemma star_char (ψ : AddChar G ℂ) (x : G) : star (ψ x) = ψ (-x) :=
  (ψ.map_neg_eq_conj x).symm

private lemma mul_star_char (ψ : AddChar G ℂ) (x y : G) :
    ψ x * star (ψ y) = ψ (x-y) := by
  rw [star_char, sub_eq_add_neg, AddChar.map_add_eq_mul]

private lemma spectralWeight_complex (b : G → Fin k) (ψ : AddChar G ℂ) :
    (spectralWeight b ψ : ℂ) =
      (∑ x : G, ∑ y : G, if b x = b y then ψ (x-y) else 0) / (Fintype.card G : ℂ)^2 := by
  classical
  have hproduct (a : Fin k) :
      (Complex.normSq (amplitude b a ψ) : ℂ) =
        ∑ x : G, ∑ y : G, if b x = a ∧ b y = a then ψ (x-y) else 0 := by
    rw [← Complex.mul_conj]
    change amplitude b a ψ * star (amplitude b a ψ) = _
    unfold amplitude
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : b x = a <;> by_cases hy : b y = a <;>
      simp [hx, hy]
    exact mul_star_char ψ x y
  unfold spectralWeight
  push_cast
  simp_rw [hproduct]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : b x = b y
  · simp [h]
  · have ha (a : Fin k) : ¬(b x = a ∧ b y = a) := fun ha => h (ha.1.trans ha.2.symm)
    simp [ha, h]

/-- Fourier orthogonality turns spectral energy into a color-overlap count. -/
private lemma spectralWeight_correlation (b : G → Fin k) (u v : G) :
    (∑ ψ : AddChar G ℂ, (spectralWeight b ψ : ℂ) * (ψ u * star (ψ v))) =
      (finiteOverlap b u v : ℂ) := by
  classical
  let N : ℂ := Fintype.card G
  have hN : N ≠ 0 := by
    dsimp [N]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (∑ ψ : AddChar G ℂ, ∑ x : G, ∑ y : G,
        if b x = b y then ψ (x-y+(u-v)) else 0) / N^2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [spectralWeight_complex, mul_star_char, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : b x = b y <;> simp [h, AddChar.map_add_eq_mul]
    _ = (∑ x : G, ∑ y : G, if b x = b y ∧ y = x + (u-v) then N else 0) / N^2 := by
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hz : x-y+(u-v) = 0 ↔ y = x+(u-v) := by
        rw [show x-y+(u-v) = x+(u-v)-y by abel, sub_eq_zero, eq_comm]
      by_cases h : b x = b y <;> simp [h, AddChar.sum_apply_eq_ite, hz, N]
    _ = (∑ x : G, if b x = b (x+(u-v)) then N else 0) / N^2 := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x+(u-v))]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    _ = (∑ x : G, if b (x+u) = b (x+v) then N else 0) / N^2 := by
      congr 1
      rw [← (Equiv.addRight v).sum_comp Finset.univ
        (fun x : G => if b x = b (x+(u-v)) then N else 0) (by intro x _; exact Finset.mem_univ x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (if b (x+v) = b (x+v+(u-v)) then N else 0) = _
      rw [show x+v+(u-v) = x+u by abel]
      by_cases h : b (x+v) = b (x+u)
      · simp only [if_pos h, if_pos h.symm]
      · simp only [if_neg h, if_neg (Ne.symm h)]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, finiteOverlap, Complex.ofReal_div,
        Complex.ofReal_natCast]
      change _ * N / N^2 = _ / N
      field_simp

private lemma spectralWeight_sum (b : G → Fin k) : (∑ ψ, spectralWeight b ψ) = 1 := by
  apply Complex.ofReal_injective
  push_cast
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [finiteOverlap, hN] using spectralWeight_correlation b 0 0

private lemma spectralWeight_one_ge (b : G → Fin k) (hk : 0 < k) :
    1 / (k : ℝ) ≤ spectralWeight b 1 := by
  classical
  let B (a : Fin k) := (univ.filter fun x => b x = a).card
  have hamp (a : Fin k) : amplitude b a 1 = (B a : ℂ) := by
    simp only [amplitude, AddChar.one_apply]
    rw [← Finset.sum_filter]
    simp [B]
  have hB : (∑ a, (B a : ℝ)) = Fintype.card G := by
    have hB' : (∑ a, B a) = Fintype.card G := by
      simp only [B, Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    exact_mod_cast hB'
  have hCS :=
    Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k)) (fun _ => (1 : ℝ)) (fun a => (B a : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin, hB] at hCS
  unfold spectralWeight
  simp_rw [hamp, Complex.normSq_natCast, ← pow_two]
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hNr : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  apply (div_le_div_iff₀ hkr (sq_pos_of_pos hNr)).2
  linarith

end

section

open scoped BigOperators Topology ENNReal

noncomputable section

open Filter Finset MeasureTheory Set

private noncomputable def spectralLaw {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (b : G → Fin k) {X : Type*} [MeasurableSpace X]
    (point : AddChar G ℂ → X) : ProbabilityMeasure X :=
  ⟨∑ ψ, ENNReal.ofReal (spectralWeight b ψ) • Measure.dirac (point ψ), ⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ψ _ => spectralWeight_nonneg b ψ),
      spectralWeight_sum, ENNReal.ofReal_one]⟩⟩

private lemma spectralLaw_atom {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (b : G → Fin k) (hk : 0 < k) {X : Type*} [MeasurableSpace X]
    (point : AddChar G ℂ → X) (x : X) (hx : point 1 = x) :
    ENNReal.ofReal (1 / (k : ℝ)) ≤ (spectralLaw b point : Measure X) {x} := by
  refine (ENNReal.ofReal_le_ofReal (spectralWeight_one_ge b hk)).trans ?_
  change _ ≤ (∑ ψ, ENNReal.ofReal (spectralWeight b ψ) • Measure.dirac (point ψ)) {x}
  rw [Measure.finsetSum_apply]
  calc
    _ = (ENNReal.ofReal (spectralWeight b 1) • Measure.dirac (point 1)) {x} := by
      simp [Measure.smul_apply, hx, Measure.dirac_apply_of_mem]
    _ ≤ _ := Finset.single_le_sum
      (f := fun ψ : AddChar G ℂ =>
        (ENNReal.ofReal (spectralWeight b ψ) • Measure.dirac (point ψ)) {x})
      (fun _ _ => by positivity) (Finset.mem_univ 1)

private lemma spectralLaw_integral {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (b : G → Fin k) {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (point : AddChar G ℂ → X) (F : X → ℂ) :
    (∫ θ, F θ ∂(spectralLaw b point : Measure X)) =
      ∑ ψ, (spectralWeight b ψ : ℂ) * F (point ψ) := by
  change (∫ θ, F θ ∂(∑ ψ, ENNReal.ofReal (spectralWeight b ψ) • Measure.dirac (point ψ))) = _
  rw [integral_finsetSum_measure (fun ψ _ =>
    (integrable_dirac (a := point ψ) (f := F) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (spectralWeight_nonneg b ψ)]
  exact Complex.real_smul

private noncomputable def law {k : ℕ} (c : ℕ → Fin k) (i : ℕ) : ProbabilityMeasure Space :=
  let m := i+2
  letI : NeZero m := ⟨by omega⟩
  spectralLaw (fun x : Torus m => c (decode m x)) (characterPoint m)

private lemma law_atom {k : ℕ} (c : ℕ → Fin k) (hk : 0 < k) (i : ℕ) :
    ENNReal.ofReal (1 / (k : ℝ)) ≤ (law c i : Measure Space) {fun _ => 1} := by
  let _ : NeZero (i+2) := ⟨by omega⟩
  exact spectralLaw_atom (fun x : Torus (i+2) => c (decode (i+2) x)) hk
    (characterPoint (i+2)) (fun _ => 1) (characterPoint_one (i+2))

private noncomputable def correlation (r s : ℕ) (θ : Space) : ℂ :=
  extendCharacter θ r * star (extendCharacter θ s)

private lemma continuous_correlation (r s : ℕ) : Continuous (correlation r s) :=
  ((continuous_apply r).comp continuous_extendCharacter).mul
    ((continuous_apply s).comp continuous_extendCharacter).star

private noncomputable def correlationTest (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : BoundedContinuousFunction Space ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (correlation r s) (continuous_correlation r s) 1 (fun θ => by
      rw [correlation, norm_mul, norm_star, extendCharacter_norm θ r hr,
        extendCharacter_norm θ s hs, one_mul])

private lemma law_correlation {k : ℕ} (c : ℕ → Fin k) (i r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (∫ θ, correlation r s θ ∂(law c i : Measure Space)) =
      (overlapRatio c (i+2) r s : ℂ) := by
  let _ : NeZero (i+2) := ⟨by omega⟩
  change (∫ θ, correlation r s θ ∂
    (spectralLaw (fun x : Torus (i+2) => c (decode (i+2) x)) (characterPoint (i+2)) :
      Measure Space)) = _
  rw [spectralLaw_integral]
  simp_rw [correlation, extend_characterPoint (i+2) _ r hr, extend_characterPoint (i+2) _ s hs]
  rw [spectralWeight_correlation, finiteOverlap, overlapRatio_eq, coincidences]
  apply congrArg Complex.ofReal
  refine congrArg (fun S : Finset (Torus (i+2)) =>
    (S.card : ℝ) / Fintype.card (Torus (i+2))) ?_
  ext x
  simp

private theorem spectral_correspondence :
    ∀ (k : ℕ) (c : ℕ → Fin k), ∃ μ : ProbabilityMeasure Space,
      0 < (μ : Measure Space) {fun _ => 1} ∧
      ∀ r s : ℕ, 0 < r → 0 < s → (∀ d, 0 < d → c (d * r) ≠ c (d * s)) →
        (∫ θ, correlation r s θ ∂(μ : Measure Space)) = 0 := by
  classical
  intro k c
  have hk : 0 < k := Nat.zero_lt_of_lt (c 0).isLt
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨μ, -, hμ⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure Space))).ultrafilter_le_nhds
      (Ultrafilter.map (law c) L) (by simp)
  have hlimit : Tendsto (law c) (L : Filter ℕ) (𝓝 μ) := by
    simpa only [Ultrafilter.coe_map, Filter.Tendsto] using hμ
  have hatom : ENNReal.ofReal (1/(k : ℝ)) ≤ (μ : Measure Space) {fun _ => 1} :=
    (le_limsup_of_frequently_le' (Frequently.of_forall (law_atom c hk))).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlimit isClosed_singleton)
  have μpos : 0 < (μ : Measure Space) {fun _ => 1} :=
    (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (by exact_mod_cast hk))).trans_le hatom
  have limit (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
      Tendsto (fun i : ℕ => (overlapRatio c (i+2) r s : ℂ)) (L : Filter ℕ)
        (𝓝 (∫ θ, correlation r s θ ∂(μ : Measure Space))) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      hlimit (correlationTest r s hr hs)
    change Tendsto (fun i : ℕ => ∫ θ, correlation r s θ ∂(law c i : Measure Space))
      (L : Filter ℕ) (𝓝 (∫ θ, correlation r s θ ∂(μ : Measure Space))) at h
    simpa only [law_correlation c _ r s hr hs] using h
  refine ⟨μ, μpos, ?_⟩
  intro r s hr hs hnone
  have hv := (overlap_tendsto_zero c hr hs hnone).mono_left hL
  simpa using tendsto_nhds_unique (limit r s hr hs)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hv)

end
end

/- Cauchy-Schwarz on a three-dimensional box. -/

open Finset

private def diff {X Y Z : Type} (F : X → Y → Z → ℂ) (y : Y) (z : Z) (p : X × X) :=
  F p.1 y z * star (F p.2 y z)

private def box {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (F : X → Y → Z → ℂ) : ℂ :=
  𝔼 x, 𝔼 y, 𝔼 z, F x y z

private lemma unit_cancel {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  change a * (starRingEnd ℂ) a = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  norm_num

private lemma avg_bound {X : Type} [Fintype X] [Nonempty X]
    {f : X → ℂ} {b : ℝ} (h : ∀ x, ‖f x‖ ≤ b) : ‖𝔼 x, f x‖ ≤ b :=
  (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty (fun x _ => h x))

private lemma avg_prod {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℂ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ, expect_product]

private lemma avg_star {X : Type} [Fintype X] (f : X → ℂ) :
    star (𝔼 x, f x) = 𝔼 x, star (f x) := by
  simp only [Fintype.expect_eq_sum_div_card, star_div₀, star_sum, star_natCast]

private lemma avg_energy {X : Type} [Fintype X] (f : X → ℂ) :
    ((‖𝔼 x, f x‖ ^ 2 : ℝ) : ℂ) = 𝔼 p : X × X, f p.1 * star (f p.2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, avg_prod]
  change (𝔼 x, f x) * star (𝔼 x, f x) = _
  rw [avg_star, expect_mul_expect]

private lemma avg_sq {X : Type} [Fintype X] [Nonempty X] (f : X → ℂ) :
    ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun x => ‖f x‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, expect_const univ_nonempty] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans h

section
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Nonempty X] [Nonempty Y] [Nonempty Z]

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
private lemma rotate (F : X → Y → Z → ℂ) :
    box F = box (fun y z x => F x y z) := by
  unfold box
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

omit [Nonempty X] in
private lemma cs_one (F : X → Y → Z → ℂ) (A : Y → Z → ℂ)
    (hA : ∀ y z, ‖A y z‖ = 1) :
    ‖box (fun x y z => F x y z * A y z)‖ ^ 2 ≤ ‖box (diff F)‖ := by
  let g := fun p : Y × Z => 𝔼 x, F x p.1 p.2 * A p.1 p.2
  have he : box (fun x y z => F x y z * A y z) = 𝔼 p, g p := by
    rw [rotate, avg_prod]
    rfl
  rw [he]
  refine (avg_sq g).trans ?_
  have eq : ((𝔼 p, ‖g p‖ ^ 2 : ℝ) : ℂ) = box (diff F) := by
    rw [Complex.ofReal_expect, avg_prod]
    unfold box
    refine expect_congr rfl fun y _ => expect_congr rfl fun z _ => ?_
    simp only [g, ← expect_mul, norm_mul, hA, mul_one]
    exact avg_energy (fun x => F x y z)
  rw [← eq, Complex.norm_real]
  exact le_abs_self _

omit [Nonempty X] in
private lemma cs_step (F : X → Y → Z → ℂ)
    (A : Y → Z → ℂ) (B : Z → X → ℂ) (C : X → Y → ℂ)
    (hA : ∀ y z, ‖A y z‖ = 1) :
    ‖box (fun x y z => F x y z * (A y z * (B z x * C x y)))‖ ^ 2 ≤
      ‖box (fun y z p => diff F y z p *
        ((B z p.1 * star (B z p.2)) * ((C p.1 y * star (C p.2 y)) * 1)))‖ := by
  let G := fun x y z => F x y z * (B z x * C x y)
  have h := cs_one G A hA
  have e : (fun x y z => F x y z * (A y z * (B z x * C x y))) =
      (fun x y z => G x y z * A y z) := by
    funext x y z
    dsimp [G]
    ring
  rw [e]
  refine h.trans_eq ?_
  congr 2
  funext y z p
  simp only [G, diff, star_mul]
  ring

private lemma box_ineq (F : X → Y → Z → ℂ)
    (A : Y → Z → ℂ) (B : Z → X → ℂ) (C : X → Y → ℂ)
    (hA : ∀ y z, ‖A y z‖ = 1) (hB : ∀ z x, ‖B z x‖ = 1)
    (hC : ∀ x y, ‖C x y‖ = 1) :
    ‖box (fun x y z => F x y z * (A y z * (B z x * C x y)))‖ ^ 8 ≤
      ‖box (diff (diff (diff F)))‖ := by
  let B' := fun z (p : X × X) => B z p.1 * star (B z p.2)
  let C' := fun (p : X × X) y => C p.1 y * star (C p.2 y)
  let C'' := fun p (q : Y × Y) => C' p q.1 * star (C' p q.2)
  have u := cs_step F A B C hA
  have v := cs_step (diff F) B' C' (fun _ _ => 1)
    (by intros; simp [B', hB])
  have w := cs_step (diff (diff F)) C'' (fun _ _ => 1) (fun _ _ => 1)
    (by intros; simp [C'', C', hC])
  simp only [star_one, mul_one] at u v w
  rw [show (8 : ℕ) = 2 * 2 * 2 by decide, pow_mul, pow_mul]
  have uv := (pow_le_pow_left₀ (sq_nonneg _) u 2).trans v
  exact (pow_le_pow_left₀ (sq_nonneg _) uv 2).trans w

end

/- The slanted box. For fixed j and l, each of m, m+n, m+2n runs
through consecutive integers. The forms n, m+n, m+2n omit i, j, l
respectively. The shift by one is applied after multiplying m by Q. -/

private abbrev Idx (N : ℕ) := Fin (N+1)

private def mVal (a N : ℕ) (i j l : Idx N) : ℕ :=
  a * (N+1) + i.val + j.val + 2*l.val + 1

private def nVal (b N : ℕ) (j l : Idx N) : ℕ :=
  b * (N+1) + (N-j.val) + (N-l.val) + 1

private def term (f : ℕ → ℂ) (Q m n : ℕ) : ℂ :=
  let u := Q*n
  let v := Q*m+1
  f (v * (v + 2*u)) * star (f (2 * (u+v) * u))

private def sample (f : ℕ → ℂ) (a b Q N : ℕ) : ℂ :=
  box (fun i j l => term f Q (mVal a N i j l) (nVal b N j l))

private def unitPhase (f : ℕ → ℂ) := ∀ n, 0 < n → ‖f n‖ = 1

private def multPhase (f : ℕ → ℂ) :=
  ∀ m n, 0 < m → 0 < n → f (m*n) = f m * f n

private def aperiodic (f : ℕ → ℂ) :=
  ∀ q : ℕ, 0 < q → ∀ b : ℕ, Tendsto
    (fun N : ℕ => 𝔼 i : Fin (N+1), f (q * (i.val+1) + b)) atTop (𝓝 0)

private lemma term_norm {f : ℕ → ℂ} (hf : unitPhase f)
    {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n) (m : ℕ) : ‖term f Q m n‖ = 1 := by
  unfold term
  dsimp only
  rw [norm_mul, norm_star, hf _ (by positivity), hf _ (by positivity), one_mul]

private lemma sample_bound {f : ℕ → ℂ} (hf : unitPhase f) (a b N : ℕ)
    {Q : ℕ} (hQ : 0 < Q) : ‖sample f a b Q N‖ ≤ 1 :=
  avg_bound fun _ => avg_bound fun _ => avg_bound fun _ =>
    (term_norm hf hQ (Nat.succ_pos _) _).le

private lemma factor {f : ℕ → ℂ} (hm : multPhase f)
    {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n) (m : ℕ) :
    term f Q m n =
      f (Q*m+1) * (star (f (2*Q*n)) *
        (star (f (Q*(m+n)+1)) * f (Q*(m+2*n)+1))) := by
  unfold term
  dsimp only
  rw [show 2 * (Q*n+(Q*m+1)) * (Q*n) = (Q*(m+n)+1)*(2*Q*n) by ring,
    show Q*m+1+2*(Q*n) = Q*(m+2*n)+1 by ring,
    hm _ _ (by positivity) (by positivity), hm (Q*(m+n)+1) _ (by positivity) (by positivity),
    star_mul]
  ring

private lemma aperiodic_small (h : H1) {f : ℕ → ℂ} (hf : unitPhase f)
    (hm : multPhase f) (ha : aperiodic f) (a b : ℕ) {Q : ℕ} (hQ : 0 < Q)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N in atTop, ‖sample f a b Q N‖ ≤ ε := by
  let F := fun N i j l => f (Q * mVal a N i j l + 1)
  have lim : Tendsto (fun N => box (diff (diff (diff (F N))))) atTop (𝓝 0) :=
    h f hf hm ha Q hQ a
  filter_upwards [lim.norm.eventually_lt_const
    (show ‖(0 : ℂ)‖ < ε^8 by rw [norm_zero]; positivity)] with N hN
  let A := fun j l => star (f (2*Q*nVal b N j l))
  let B := fun (l i : Idx N) => star (f (Q*((a+b)*(N+1) + i.val + l.val + 2*N + 2)+1))
  let C := fun (i j : Idx N) => f (Q*((a+2*b)*(N+1) + i.val + (N-j.val) + 3*N + 3)+1)
  have eq : sample f a b Q N =
      box (fun i j l => F N i j l * (A j l * (B l i * C i j))) := by
    unfold sample
    congr 1
    funext i j l
    have h1 : mVal a N i j l + nVal b N j l =
        (a+b)*(N+1) + i.val + l.val + 2*N + 2 := by
      simp only [mVal, nVal, add_mul]
      omega
    have h2 : mVal a N i j l + 2*nVal b N j l =
        (a+2*b)*(N+1) + i.val + (N-j.val) + 3*N + 3 := by
      simp only [mVal, nVal, add_mul, mul_assoc]
      omega
    rw [factor hm hQ (show 0 < nVal b N j l from Nat.succ_pos _), h1, h2]
  have e := box_ineq (F N) A B C
    (by intros; dsimp only [A, nVal]; rw [norm_star]; apply hf; positivity)
    (by intros; dsimp only [B]; rw [norm_star]; apply hf; positivity)
    (by intros; apply hf; positivity)
  rw [eq]
  exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : (8 : ℕ) ≠ 0)).mp
    (e.trans_lt hN)).le

/- From a change of step on one progression to a change of modulus
on the entire box. The loss is linear in its distance from the origin. -/

private def deviation (f : ℕ → ℂ) (r Q : ℕ) (z : ℂ) (t : ℕ) : ℝ :=
  ‖f (r * Q * t + 1) - z * f (Q * t + 1)‖

private lemma triple {a b c d x y z : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖a * (d * (star b * c)) - x * (d * (star y * z))‖ ≤
      ‖a-x‖ + ‖b-y‖ + ‖c-z‖ := by
  rw [show a * (d * (star b * c)) - x * (d * (star y * z)) =
    (a-x) * d * star b * c + x * d * star (b-y) * c + x * d * star y * (c-z)
      by rw [star_sub]; ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  simp only [norm_mul, norm_star, hb, hc, hd, hx, hy, one_mul, mul_one, le_refl]

private lemma term_shift {f : ℕ → ℂ} (hf : unitPhase f) (hm : multPhase f)
    {r Q n : ℕ} (hr : 0 < r) (hQ : 0 < Q) (hn : 0 < n) {z : ℂ} (hz : ‖z‖ = 1)
    (m : ℕ) :
    ‖term f (r*Q) m n - z * star (f r) * term f Q m n‖ ≤
      deviation f r Q z m + deviation f r Q z (m+n) + deviation f r Q z (m+2*n) := by
  have swap : f (2*(r*Q)*n) = f r * f (2*Q*n) := by
    rw [show 2*(r*Q)*n = r*(2*Q*n) by ring, hm _ _ hr (by positivity)]
  have e : z * star (f r) * term f Q m n =
      (z * f (Q*m+1)) * (star (f (2*(r*Q)*n)) *
        (star (z * f (Q*(m+n)+1)) * (z * f (Q*(m+2*n)+1)))) := by
    rw [factor hm hQ hn, swap, star_mul, star_mul]
    conv_lhs => rw [← one_mul (z * star (f r) * _), ← unit_cancel hz]
    ring
  rw [e, factor hm (Nat.mul_pos hr hQ) hn]
  unfold deviation
  exact triple (hf _ (by positivity)) (hf _ (by positivity))
    (by rw [norm_star]; apply hf; positivity)
    (by rw [norm_mul, hz, hf _ (by positivity), one_mul])
    (by rw [norm_mul, hz, hf _ (by positivity), one_mul])

private lemma on_interval {N M : ℕ} {E : ℕ → ℝ} (hE : ∀ t, 0 ≤ E t)
    {b : ℝ} (h : ∑ t ∈ Icc 1 M, E t ≤ b * (N+1 : ℕ))
    (p : Idx N → ℕ) (hin : ∀ i, 1 ≤ p i ∧ p i ≤ M) (hi : Function.Injective p) :
    (𝔼 i, E (p i)) ≤ b := by
  rw [Fintype.expect_eq_sum_div_card, show Fintype.card (Idx N) = N+1 from Fintype.card_fin _,
    div_le_iff₀ (by positivity)]
  rw [← sum_image hi.injOn]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hE i)) h
  exact image_subset_iff.mpr fun i _ => mem_Icc.mpr (hin i)

private lemma sample_shift {f : ℕ → ℂ} (hf : unitPhase f) (hm : multPhase f)
    {r Q : ℕ} (hr : 0 < r) (hQ : 0 < Q) {z : ℂ} (hz : ‖z‖ = 1)
    (a b N : ℕ) {η : ℝ}
    (hs : (∑ t ∈ Icc 1 ((a+2*b+10)*(N+1)), deviation f r Q z t) ≤
      η * (N+1 : ℕ)) :
    ‖sample f a b (r*Q) N - z * star (f r) * sample f a b Q N‖ ≤ η + η + η := by
  unfold sample
  rw [rotate, rotate (fun i j l => term f Q (mVal a N i j l) (nVal b N j l))]
  simp only [box, mul_expect, ← expect_sub_distrib]
  refine avg_bound fun j => avg_bound fun l => ?_
  let n := nVal b N j l
  let m := fun i => mVal a N i j l
  let E := deviation f r Q z
  have bound (w : ℕ) (hw : w ≤ 2*n) : (𝔼 i, E (m i+w)) ≤ η := by
    refine on_interval (fun t => norm_nonneg _) hs (fun i => m i+w) ?_ ?_
    · intro i
      simp only [m, mVal, n, nVal, add_mul, mul_assoc, Nat.succ_mul, Nat.mul_succ] at hw ⊢
      omega
    · intro i i' he
      apply Fin.ext
      simp only [m, mVal] at he
      omega
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  have hsum := add_le_add (add_le_add (bound 0 (by omega)) (bound n (by omega)))
    (bound (2*n) le_rfl)
  simp only [Nat.add_zero, ← expect_add_distrib] at hsum
  exact (expect_le_expect fun i _ => term_shift hf hm hr hQ
    (show 0 < n from Nat.succ_pos _) hz (m i)).trans hsum

private lemma change_step {f : ℕ → ℂ} (hf : unitPhase f) (hm : multPhase f)
    {r : ℕ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧
      ∀ Q : ℕ, 0 < Q → d ∣ Q → ∀ᶠ M : ℕ in atTop,
        (∑ t ∈ Icc 1 M, deviation f r Q z t) ≤ ε * M)
    (a b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ Q : ℕ, 0 < Q → d ∣ Q → ∀ᶠ N in atTop,
      ‖sample f a b (r*Q) N - z * star (f r) * sample f a b Q N‖ ≤ ε := by
  let L := a+2*b+10
  have hL : 0 < L := by unfold L; omega
  obtain ⟨d, hd, hs⟩ := h (ε / 3 / L) (by positivity)
  refine ⟨d, hd, fun Q hQ hdQ => ?_⟩
  have ht : Tendsto (fun N : ℕ => L*(N+1)) atTop atTop :=
    tendsto_atTop_mono (fun N => show N ≤ L*(N+1) from
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hL)) tendsto_id
  filter_upwards [ht.eventually (hs Q hQ hdQ)] with N hN
  have he : ε / 3 / L * ((L*(N+1) : ℕ) : ℝ) = ε / 3 * (N+1 : ℕ) := by
    rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rw [he] at hN
  exact (sample_shift hf hm hr hQ hz a b N hN).trans (by linarith)

/- A multiplicative Følner average. Multiplication by r translates the
prime exponent torus except at the same boundary as in the Fourier proof.
The factorial forces every fixed divisibility constraint eventually. -/

private def modulus (K : ℕ) (x : Torus (K+1)) := (K+1).factorial * decode (K+1) x

private lemma mod_pos (K : ℕ) (x : Torus (K+1)) : 0 < modulus K x :=
  Nat.mul_pos (Nat.factorial_pos _) (decode_pos _ _)

private def combined (f : ℕ → ℂ) (a b K N : ℕ) : ℂ :=
  𝔼 x, sample f a b (modulus K x) N

private lemma translate_estimate {K r : ℕ} (hr : 0 < r) (hK : max r 1 < K+1)
    (F : ℕ → ℂ) (hF : ∀ Q : ℕ, 0 < Q → ‖F Q‖ ≤ 1) :
    ‖(𝔼 x, F (modulus K x)) - (𝔼 x, F (r * modulus K x))‖ ≤
      2 * ((wrapBudget r 1 : ℝ) / (K+1 : ℕ)) := by
  classical
  let e := Equiv.addRight (translation (K+1) r)
  let B := univ.filter fun x : Torus (K+1) => decode (K+1) (e x) ≠ decode (K+1) x * r
  have hb : (B.card : ℝ) / Fintype.card (Torus (K+1)) ≤
      (wrapBudget r 1 : ℝ) / (K+1 : ℕ) := by
    apply boundary hr one_pos hK
    exact fun x hx h => (mem_filter.mp hx).2 h.1
  have he : (𝔼 x, F (modulus K x)) = 𝔼 x, F (modulus K (e x)) :=
    (Fintype.expect_equiv e _ (fun x => F (modulus K x)) fun _ => rfl).symm
  rw [he, ← expect_sub_distrib]
  let w := fun x => if x ∈ B then (2 : ℝ) else 0
  have hp (x : Torus (K+1)) : ‖F (modulus K (e x)) - F (r * modulus K x)‖ ≤ w x := by
    unfold w
    split_ifs with h
    · exact (norm_sub_le _ _).trans ((add_le_add (hF _ (mod_pos _ _))
        (hF _ (Nat.mul_pos hr (mod_pos _ _)))).trans (by norm_num))
    · have hd : decode (K+1) (e x) = decode (K+1) x * r :=
        Classical.byContradiction fun hne => h (mem_filter.mpr ⟨mem_univ _, hne⟩)
      have hx : modulus K (e x) = r * modulus K x := by unfold modulus; rw [hd]; ring
      rw [hx, sub_self, norm_zero]
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    ((expect_le_expect (fun x _ => hp x)).trans ?_)
  have hw : (𝔼 x, w x) = 2 * ((B.card : ℝ) / Fintype.card (Torus (K+1))) := by
    rw [Fintype.expect_eq_sum_div_card]
    have hB : univ.filter (fun x => x ∈ B) = B := by ext; simp
    simp only [w, ← sum_filter, hB, sum_const, nsmul_eq_mul]
    ring
  rw [hw]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

private lemma cancel_moduli {f : ℕ → ℂ} (hf : unitPhase f)
    {r : ℕ} (hr : 0 < r) {w : ℂ} (hne : w ≠ 1) (a b : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ ∀ Q : ℕ, 0 < Q → d ∣ Q →
      ∀ᶠ N in atTop, ‖sample f a b (r*Q) N - w * sample f a b Q N‖ ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∀ᶠ N in atTop, ‖combined f a b K N‖ ≤ ε := by
  have hn : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let η := ‖1 - w‖ * ε / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d, hd, hstep⟩ := h η hη
  have hl : Tendsto (fun K : ℕ => 2 * ((wrapBudget r 1 : ℝ) / (K+1 : ℕ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat (wrapBudget r 1 : ℝ)).comp
        (tendsto_add_atTop_nat 1)).const_mul 2
  filter_upwards [eventually_ge_atTop d, eventually_ge_atTop (max r 1),
    hl.eventually_lt_const hη] with K hKd hKr hKb
  have hev : ∀ᶠ N in atTop, ∀ x : Torus (K+1),
      ‖sample f a b (r * modulus K x) N - w * sample f a b (modulus K x) N‖ ≤ η :=
    eventually_all.mpr fun x => hstep _ (mod_pos K x)
      (dvd_mul_of_dvd_left (Nat.dvd_factorial hd (by omega : d ≤ K+1)) _)
  filter_upwards [hev] with N hN
  let Y := 𝔼 x, sample f a b (r * modulus K x) N
  have h1 : ‖combined f a b K N - Y‖ ≤ η :=
    (translate_estimate hr (by omega : max r 1 < K+1) (fun Q => sample f a b Q N)
      (fun _ hQ => sample_bound hf a b N hQ)).trans hKb.le
  have h2 : ‖Y - w * combined f a b K N‖ ≤ η := by
    unfold Y combined
    rw [mul_expect, ← expect_sub_distrib]
    exact avg_bound hN
  apply le_of_mul_le_mul_left _ hn
  rw [← norm_mul, sub_mul, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ Y _).trans
    ((add_le_add h1 h2).trans (by unfold η; linarith))

/- The continuous phases. At slope √2, the two legs coincide in
the real parametrization. The error below is uniform in both of the
inner scales, even for a box with only one point. -/

private def slope (b : ℕ) := ⌊Real.sqrt 2 * b⌋₊

private lemma close_legs {δ T U V b a : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (hU : 0 < U) (hV : 0 < V) (hb : 8 < δ*b)
    (ha : a ≤ Real.sqrt 2 * b) (ha' : Real.sqrt 2 * b < a+1)
    (hu : b*T ≤ U) (hu' : U ≤ (b+3)*T)
    (hv : a*T ≤ V) (hv' : V ≤ (a+6)*T) :
    |V * (V+2*U) - 2*(U+V)*U| < δ * (2*(U+V)*U) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith
  have he : |V - Real.sqrt 2 * U| ≤ 8*T := by
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hu' hp,
        mul_le_mul_of_nonneg_right ha'.le hT.le, mul_le_mul_of_nonneg_right hs2 hT.le]
    · linarith [mul_le_mul_of_nonneg_left hu hp, mul_le_mul_of_nonneg_right ha hT.le]
  have he' : V + Real.sqrt 2 * U ≤ 2*(U+V) := by
    linarith [mul_le_mul_of_nonneg_right hs2 hU.le]
  have he'' : 8*T < δ*U := by
    linarith [mul_lt_mul_of_pos_right hb hT, mul_le_mul_of_nonneg_left hu hδ.le]
  rw [show V * (V+2*U) - 2*(U+V)*U =
    (V - Real.sqrt 2 * U) * (V + Real.sqrt 2 * U) by
      linear_combination U^2 * hs, abs_mul, abs_of_pos (show 0 < V + Real.sqrt 2 * U by positivity)]
  calc
    _ ≤ 8*T * (2*(U+V)) := mul_le_mul he he' (by positivity) (by positivity)
    _ < δ*U * (2*(U+V)) := mul_lt_mul_of_pos_right he'' (by positivity)
    _ = _ := by ring

private lemma box_close {δ : ℝ} (hδ : 0 < δ) {b : ℕ} (hb : 8 < δ*b)
    {Q : ℕ} (hQ : 0 < Q) (N : ℕ) (i j l : Idx N) :
    let u := Q*nVal b N j l
    let v := Q*mVal (slope b) N i j l+1
    |((v * (v+2*u) : ℕ) : ℝ) - ((2*(u+v)*u : ℕ) : ℝ)| <
      δ * ((2*(u+v)*u : ℕ) : ℝ) := by
  let a := slope b
  let u := Q*nVal b N j l
  let v := Q*mVal a N i j l+1
  have hu : 0 < u := by unfold u nVal; positivity
  have hv : 0 < v := Nat.succ_pos _
  have h1 : b * (Q*(N+1)) ≤ u := by
    unfold u
    rw [show b * (Q*(N+1)) = Q * (b*(N+1)) by ring]
    apply Nat.mul_le_mul_left
    unfold nVal
    omega
  have h2 : u ≤ (b+3) * (Q*(N+1)) := by
    unfold u
    rw [show (b+3) * (Q*(N+1)) = Q * ((b+3)*(N+1)) by ring]
    apply Nat.mul_le_mul_left
    simp only [nVal, add_mul]
    omega
  have h3 : a * (Q*(N+1)) ≤ v := by
    unfold v
    rw [show a * (Q*(N+1)) = Q * (a*(N+1)) by ring]
    apply le_trans _ (Nat.le_succ _)
    apply Nat.mul_le_mul_left
    unfold mVal
    omega
  have h4 : v ≤ (a+6) * (Q*(N+1)) := by
    have h : mVal a N i j l + 1 ≤ (a+6)*(N+1) := by
      simp only [mVal, add_mul]
      omega
    have ht := Nat.mul_le_mul_left Q h
    rw [Nat.mul_add Q (mVal a N i j l), Nat.mul_one] at ht
    unfold v
    rw [show (a+6) * (Q*(N+1)) = Q * ((a+6)*(N+1)) by ring]
    omega
  change |((v * (v+2*u) : ℕ) : ℝ) - ((2*(u+v)*u : ℕ) : ℝ)| <
    δ * ((2*(u+v)*u : ℕ) : ℝ)
  push_cast
  apply close_legs (a := (a : ℝ)) (T := (Q : ℝ)*(N+1)) hδ (by positivity)
    (by positivity) (by positivity) hb
  · exact Nat.floor_le (by positivity)
  · exact Nat.lt_floor_add_one _
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

private lemma continuous_positive {f : ℕ → ℂ} (hf : unitPhase f)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ r s : ℕ, 0 < r → 0 < s → |(r : ℝ) - s| < δ * s → ‖f r - f s‖ < 1)
    {b : ℕ} (hb : 8 < δ*b) (K N : ℕ) : 0 ≤ (combined f (slope b) b K N).re := by
  simp only [combined, sample, box, Complex.re_expect]
  refine le_expect univ_nonempty fun x _ => le_expect univ_nonempty fun i _ =>
    le_expect univ_nonempty fun j _ => le_expect univ_nonempty fun l _ => ?_
  let Q := modulus K x
  let u := Q*nVal b N j l
  let v := Q*mVal (slope b) N i j l+1
  let r := v * (v+2*u)
  let s := 2*(u+v)*u
  have hQ : 0 < Q := mod_pos _ _
  have hu : 0 < u := Nat.mul_pos hQ (Nat.succ_pos _)
  have hv : 0 < v := Nat.succ_pos _
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hd := h r s hr hs (box_close hδ hb hQ N i j l)
  change 0 ≤ (f r * star (f s)).re
  have he : ‖f r * star (f s) - 1‖ < 1 := by
    rw [show f r * star (f s) - 1 = (f r - f s) * star (f s) by
      rw [sub_mul, unit_cancel (hf s hs)], norm_mul, norm_star, hf s hs, mul_one]
    exact hd
  have ht := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt he)).1
  rw [Complex.sub_re, Complex.one_re] at ht
  linarith

private lemma lower_re {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ‖w‖ ≤ ε / 2) :
    -ε < w.re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1
  linarith

/-- This conclusion uses only iterated eventual bounds. In particular,
no interchange of two asymptotic scales or choice of a common subsequence
for all characters is involved. -/
private theorem pointwise (h1 : H1) (h2 : H2) {f : ℕ → ℂ}
    (hf : unitPhase f) (hm : multPhase f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ᶠ K in atTop, ∀ᶠ N in atTop,
      -ε < (combined f (slope b) b K N).re := by
  by_cases ha : aperiodic f
  · refine Eventually.of_forall fun b => Eventually.of_forall fun K => ?_
    have hs : ∀ᶠ N in atTop, ∀ x : Torus (K+1),
        ‖sample f (slope b) b (modulus K x) N‖ ≤ ε / 2 :=
      eventually_all.mpr fun x => aperiodic_small h1 hf hm ha _ _ (mod_pos K x) (by positivity)
    exact hs.mono fun _ hN => lower_re hε (avg_bound hN)
  obtain ⟨g, hg, hc, hs⟩ := h2 f hf hm ha
  by_cases he : ∀ r : ℕ, 0 < r → g r = f r
  · obtain ⟨δ, hδ, hd⟩ := hc 1 one_pos
    have hd' : ∀ r s : ℕ, 0 < r → 0 < s → |(r : ℝ) - s| < δ*s → ‖f r - f s‖ < 1 := by
      intro r s hr ht
      rw [← he r hr, ← he s ht]
      exact hd r s hr ht
    obtain ⟨B, hB⟩ := exists_nat_gt (8/δ)
    filter_upwards [eventually_ge_atTop B] with b hb
    have h' : 8 < δ*b := by
      rw [mul_comm]
      exact (div_lt_iff₀ hδ).mp (hB.trans_le (by exact_mod_cast hb))
    exact Eventually.of_forall fun K => Eventually.of_forall fun N =>
      (neg_neg_of_pos hε).trans_le (continuous_positive hf hδ hd' h' K N)
  push Not at he
  obtain ⟨r, hr, hne⟩ := he
  have hphase : g r * star (f r) ≠ 1 := by
    intro h
    have hn : star (f r) ≠ 0 := norm_pos_iff.mp (by rw [norm_star, hf _ hr]; norm_num)
    exact hne (mul_right_cancel₀ hn (h.trans (unit_cancel (hf _ hr)).symm))
  refine Eventually.of_forall fun b => ?_
  have h := cancel_moduli hf hr hphase (slope b) b
    (fun _ hη => change_step hf hm hr (hg _ hr) (hs r hr) _ _ hη)
    (show 0 < ε/2 by positivity)
  exact h.mono fun _ hK => hK.mono fun _ hN => lower_re hε hN

/- Spectral positivity from pointwise iterated bounds. -/

private def centered (μ : Measure Space) (F : Space → ℂ) : Prop :=
  Continuous F ∧ (∀ x, ‖F x‖ ≤ 1) ∧ F (fun _ => 1) = 1 ∧ (∫ x, F x ∂μ) = 0

private lemma int_center {μ : Measure Space} [IsFiniteMeasure μ] {F : Space → ℂ}
    (h : centered μ F) : Integrable F μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) h.1.measurable.aestronglyMeasurable
    (Eventually.of_forall h.2.1)

private lemma center_avg {μ : Measure Space} [IsFiniteMeasure μ] {X : Type}
    [Fintype X] [Nonempty X] {F : X → Space → ℂ} (h : ∀ i, centered μ (F i)) :
    centered μ (fun x => 𝔼 i, F i x) := by
  refine ⟨?_, fun x => avg_bound fun i => (h i).2.1 x, ?_, ?_⟩
  · simp only [Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ (fun i _ => (h i).1)).div_const _
  · exact (expect_congr rfl (fun i _ => (h i).2.2.1)).trans (Fintype.expect_const 1)
  · simp only [Fintype.expect_eq_sum_div_card]
    rw [integral_div, integral_finsetSum _ (fun i _ => int_center (h i))]
    simp [fun i => (h i).2.2.2]

private def test (b K N : ℕ) (θ : Space) :=
  combined (extendCharacter θ) (slope b) b K N

private lemma centered_test {μ : Measure Space} [IsFiniteMeasure μ]
    (hz : ∀ u v : ℕ, 0 < u → 0 < v →
      (∫ θ, correlation (v*(v+2*u)) (2*(u+v)*u) θ ∂μ) = 0)
    (b K N : ℕ) : centered μ (test b K N) := by
  unfold test combined sample box
  refine center_avg fun x => center_avg fun i => center_avg fun j => center_avg fun l => ?_
  let u := modulus K x * nVal b N j l
  let v := modulus K x * mVal (slope b) N i j l + 1
  have hu : 0 < u := Nat.mul_pos (mod_pos _ _) (Nat.succ_pos _)
  have hv : 0 < v := Nat.succ_pos _
  change centered μ (correlation (v*(v+2*u)) (2*(u+v)*u))
  refine ⟨continuous_correlation _ _, ?_, ?_, hz u v hu hv⟩
  · intro θ
    rw [correlation, norm_mul, norm_star, extendCharacter_norm _ _ (by positivity),
      extendCharacter_norm _ _ (by positivity), one_mul]
  · simp [correlation, extendCharacter_one]

private lemma bad_mass {μ : Measure Space} [IsProbabilityMeasure μ]
    {F : Space → ℂ} (h : centered μ F) {ε : ℝ} (hε : 0 < ε)
    (hp : 2 * ε ≤ μ.real {fun _ => 1}) :
    ENNReal.ofReal ε ≤ μ {x | (F x).re ≤ -ε} := by
  let B : Set Space := {x | (F x).re ≤ -ε}
  let P : Set Space := {fun _ => 1}
  have hB : MeasurableSet B := (Complex.continuous_re.comp h.1).measurable measurableSet_Iic
  have hP : MeasurableSet P := measurableSet_singleton _
  have ht : Integrable (fun x => (F x).re) μ := (int_center h).re
  have he : (∫ x, (F x).re ∂μ) = 0 := by
    change (∫ x, RCLike.re (F x) ∂μ) = 0
    rw [integral_re (int_center h), h.2.2.2, map_zero]
  have hb : Integrable (B.indicator (1 : Space → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have hpt (x : Space) :
      P.indicator (1 : Space → ℝ) x ≤ (F x).re + ε + B.indicator (1 : Space → ℝ) x := by
    have hn := (abs_le.mp ((Complex.abs_re_le_norm _).trans (h.2.1 x))).1
    have hnon : 0 ≤ B.indicator (1 : Space → ℝ) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hx : x ∈ P
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hx' : F x = 1 := (congrArg F (Set.mem_singleton_iff.mp hx)).trans h.2.2.1
      rw [hx', Complex.one_re]
      linarith
    rw [Set.indicator_of_notMem hx]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Pi.one_apply]
      linarith
    · have hh : -ε < (F x).re := lt_of_not_ge hxB
      linarith
  have hi := integral_mono ((integrable_const (1 : ℝ)).indicator hP)
    ((ht.add (integrable_const ε)).add hb) hpt
  change (∫ x, P.indicator (1 : Space → ℝ) x ∂μ) ≤
    (∫ x, (F x).re + ε + B.indicator (1 : Space → ℝ) x ∂μ) at hi
  have ht' : Integrable (fun x => (F x).re + ε) μ := ht.add (integrable_const ε)
  rw [integral_indicator_one hP, integral_add ht' hb,
    integral_indicator_one hB, integral_add ht (integrable_const ε), he, integral_const,
    probReal_univ, one_smul] at hi
  change 2 * ε ≤ μ.real P at hp
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ B)).mpr
  change ε ≤ μ.real B
  linarith

private lemma limsup_mass {μ : Measure Space} [IsFiniteMeasure μ] {s : ℕ → Set Space}
    {t : ℝ≥0∞} (hs : ∀ n, MeasurableSet (s n)) (hm : ∀ n, t ≤ μ (s n)) :
    t ≤ μ (limsup s atTop) := by
  let T := fun n : ℕ => ⋃ m ≥ n, s m
  have ha : Antitone T := by
    intro i j hij x hx
    obtain ⟨m, h, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨m, hij.trans h, hx⟩
  have ht : ∀ n, MeasurableSet (T n) :=
    fun _ => .iUnion fun m => .iUnion fun _ => hs m
  have he : limsup s atTop = ⋂ n, T n := by
    rw [limsup_eq_iInf_iSup_of_nat]
    rfl
  rw [he, ha.measure_iInter (fun n => (ht n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
  exact le_iInf fun n => (hm n).trans (measure_mono (fun x hx => Set.mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩))

private theorem spectral_hit (h1 : H1) (h2 : H2)
    (μ : Measure Space) [IsProbabilityMeasure μ] (hp : 0 < μ {fun _ => 1}) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      (∫ θ, correlation (v*(v+2*u)) (2*(u+v)*u) θ ∂μ) ≠ 0 := by
  by_contra! hz
  let ε := μ.real {fun _ => 1} / 2
  have hpos : 0 < μ.real {fun _ => 1} :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hε : 0 < ε := half_pos hpos
  let B := fun b K N => {θ : Space | (test b K N θ).re ≤ -ε}
  have hB : ∀ b K N, MeasurableSet (B b K N) := fun b K N =>
    (Complex.continuous_re.comp (centered_test hz b K N).1).measurable measurableSet_Iic
  let S := fun b K => limsup (B b K) atTop
  let T := fun b => limsup (S b) atTop
  have hS : ∀ b K, MeasurableSet (S b K) := fun b K =>
    MeasurableSet.measurableSet_limsup (hB b K)
  have hT : ∀ b, MeasurableSet (T b) := fun b => MeasurableSet.measurableSet_limsup (hS b)
  have hmass : ENNReal.ofReal ε ≤ μ (limsup T atTop) :=
    limsup_mass hT fun b => limsup_mass (hS b) fun K => limsup_mass (hB b K)
      fun N => bad_mass (centered_test hz b K N) hε (by unfold ε; linarith)
  have hempty : limsup T atTop = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun θ hθ => ?_
    have good := pointwise h1 h2 (extendCharacter_norm θ) (extendCharacter_mul θ) hε
    obtain ⟨b, hb, gb⟩ := ((mem_limsup_iff_frequently_mem.mp hθ).and_eventually good).exists
    obtain ⟨K, hK, gK⟩ := ((mem_limsup_iff_frequently_mem.mp hb).and_eventually gb).exists
    obtain ⟨N, hN, gN⟩ := ((mem_limsup_iff_frequently_mem.mp hK).and_eventually gK).exists
    exact (not_le_of_gt gN) hN
  rw [hempty, measure_empty] at hmass
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hε)) hmass

theorem main : H1 → H2 → OMA.R_Green23_green_23_R2.H1 := by
  intro h1 h2 k c
  obtain ⟨μ, hp, hz⟩ := spectral_correspondence k c
  obtain ⟨u, v, hu, hv, hit⟩ := spectral_hit h1 h2 (μ : Measure Space) hp
  let r := v*(v+2*u)
  let s := 2*(u+v)*u
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have h : ∃ d, 0 < d ∧ c (d*r) = c (d*s) := by
    by_contra! hnone
    exact hit (hz r s hr hs hnone)
  obtain ⟨d, hd, hc⟩ := h
  refine ⟨d*r, d*s, Nat.mul_pos hd hr, Nat.mul_pos hd hs, hc, u, v, hu, hv, ?_⟩
  change d * r * s = d * s * r
  ring

end

end OMA.R_Green23_green_23_R2_H1_R1
