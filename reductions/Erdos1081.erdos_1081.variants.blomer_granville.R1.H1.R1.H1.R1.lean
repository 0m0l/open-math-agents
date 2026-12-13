import OMAReductions.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1

-- Credit: @FransDevelopment
/-!
Count representations in the dyadic family after restricting the number
of distinct prime factors. Keep the prime as part of the image so collisions
between different forms never enter the second moment. The second estimate
includes the diagonal. Each logarithmic loss is allowed a fixed power.

The cutoff a = 2^(-1/3) balances the predicted logarithmic losses. For g
the exponent of log x in y, both g/2 + 1 - a + a log a and
2g + 1 - a + a log(a/2) equal 1 - a. The proof below assumes only the
two explicit counting estimates, independent of this heuristic.
-/

namespace OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1_H1_R1
open Filter Finset
open scoped Classical

variable {X Y : Type*} [DecidableEq Y]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/Erdos604.erdos_604.variants.average.R2.lean#L140-L171 (via LTS Wiki)
private theorem card_filter_eq_sum_ones (s : Finset X) (p : X → Prop)
    [DecidablePred p] : (s.filter p).card = ∑ x ∈ s, if p x then (1 : ℕ) else 0 := by
  simpa only [Nat.cast_id] using Finset.natCast_card_filter (R := ℕ) p s

private theorem square_card_le_card_image_mul_equal_pairs (B : Finset X) (f : X → Y) :
    B.card ^ 2 ≤ (B.image f).card *
      ((B ×ˢ B).filter fun p => f p.1 = f p.2).card := by
  classical
  let fiberSize := fun r : Y => (B.filter fun x => f x = r).card
  have hfirst : B.card = ∑ r ∈ B.image f, fiberSize r :=
    Finset.card_eq_sum_card_image f B
  have hmaps : (B : Set X).MapsTo f (B.image f) :=
    fun _ hx => Finset.mem_image_of_mem f (Finset.mem_coe.mp hx)
  have hsecond : (∑ r ∈ B.image f, fiberSize r ^ 2) =
      ((B ×ˢ B).filter fun p => f p.1 = f p.2).card := by
    calc
      (∑ r ∈ B.image f, fiberSize r ^ 2) =
          ∑ r ∈ B.image f, ∑ u ∈ B.filter (fun u => f u = r), fiberSize (f u) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_two]
        exact (Finset.sum_const_nat fun u hu =>
          congrArg (fiberSize) (Finset.mem_filter.mp hu).2).symm
      _ = ∑ u ∈ B, fiberSize (f u) := Finset.sum_fiberwise_of_maps_to hmaps _
      _ = ((B ×ˢ B).filter fun p => f p.1 = f p.2).card := by
        simp only [fiberSize, card_filter_eq_sum_ones]
        simpa only [eq_comm] using
          (Finset.sum_product B B (fun p => if f p.1 = f p.2 then (1 : ℕ) else 0)).symm
  calc
    B.card ^ 2 = (∑ r ∈ B.image f, fiberSize r) ^ 2 := congrArg (· ^ 2) hfirst
    _ ≤ (B.image f).card * (∑ r ∈ B.image f, fiberSize r ^ 2) :=
      sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [hsecond]

private lemma compare_counts {L Z b s e : ℝ} {c d : ℕ} (hl : 0 < L) (hz : 0 < Z)
    (hb : L / Z^c ≤ b) (he : e ≤ L * Z^d) (hs : 0 ≤ s) (h : b^2 ≤ s*e) :
    L / Z^(2*c+d) ≤ s := by
  have h' : (L / Z^c)^2 ≤ s * (L * Z^d) :=
    (pow_le_pow_left₀ (by positivity) hb 2).trans (h.trans (mul_le_mul_of_nonneg_left he hs))
  rw [pow_add, Nat.mul_comm 2 c, pow_mul, div_le_iff₀ (by positivity)]
  rw [div_pow, div_le_iff₀ (by positivity)] at h'
  apply le_of_mul_le_mul_left _ hl
  convert h' using 1 <;> ring

private lemma counted {L Z : ℝ} {c d : ℕ} (B : Finset X) (G : X → Y)
    (hl : 0 < L) (hz : 0 < Z) (hb : L / Z^c ≤ (B.card : ℝ))
    (he : (((B ×ˢ B).filter fun w => G w.1 = G w.2).card : ℝ) ≤ L * Z^d) :
    L / Z^(2*c+d) ≤ ((B.image G).card : ℝ) := by
  apply compare_counts hl hz hb he (by positivity)
  exact_mod_cast square_card_le_card_image_mul_equal_pairs B G

/-- Total number of selected triples, with multiplicity. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    let y := Real.log x ^ ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log 2 / 3)
    let P := (Icc (1 : ℕ) ⌊2*y⌋₊).filter fun p : ℕ =>
      p.Prime ∧ p % 4 = 3 ∧ y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*y
    let I := Icc 1 ⌊x⌋₊
    let F := fun t : ℕ × ℕ × ℕ => t.2.1^2 + t.1^3 * t.2.2^2
    let B := (P ×ˢ (I ×ˢ I)).filter fun t =>
      F t ∈ I ∧ ¬ t.1 ∣ t.2.1 ∧
      ((F t).primeFactors.card : ℝ) ≤ (2:ℝ)^(-(1:ℝ)/3) * Real.log (Real.log x)
    x / Real.log x ^ Erdos1081.alpha / Real.log (Real.log x) ^ C ≤ (B.card : ℝ)

/-- Second moment of the same triples, restricted to equal primes and equal values. -/
def H2 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ x : ℝ in atTop,
    let y := Real.log x ^ ((2 : ℝ) ^ ((2 : ℝ) / 3) * Real.log 2 / 3)
    let P := (Icc (1 : ℕ) ⌊2*y⌋₊).filter fun p : ℕ =>
      p.Prime ∧ p % 4 = 3 ∧ y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*y
    let I := Icc 1 ⌊x⌋₊
    let F := fun t : ℕ × ℕ × ℕ => t.2.1^2 + t.1^3 * t.2.2^2
    let B := (P ×ˢ (I ×ˢ I)).filter fun t =>
      F t ∈ I ∧ ¬ t.1 ∣ t.2.1 ∧
      ((F t).primeFactors.card : ℝ) ≤ (2:ℝ)^(-(1:ℝ)/3) * Real.log (Real.log x)
    let G := fun t : ℕ × ℕ × ℕ => (t.1, F t)
    (((B ×ˢ B).filter fun w => G w.1 = G w.2).card : ℝ) ≤
      x / Real.log x ^ Erdos1081.alpha * Real.log (Real.log x) ^ D

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1.H1 := by
  rintro ⟨C,hC,hm⟩ ⟨D,hD,he⟩
  refine ⟨((2*C+D : ℕ) : ℝ), by positivity, ?_⟩
  filter_upwards [hm, he, eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)] with x hm he hx hl
  intro y S
  let P := (Icc (1 : ℕ) ⌊2*y⌋₊).filter fun p : ℕ =>
    p.Prime ∧ p % 4 = 3 ∧ y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*y
  let I := Icc 1 ⌊x⌋₊
  let F := fun t : ℕ × ℕ × ℕ => t.2.1^2 + t.1^3 * t.2.2^2
  let B := (P ×ˢ (I ×ˢ I)).filter fun t =>
    F t ∈ I ∧ ¬ t.1 ∣ t.2.1 ∧
    ((F t).primeFactors.card : ℝ) ≤ (2:ℝ)^(-(1:ℝ)/3) * Real.log (Real.log x)
  let G := fun t : ℕ × ℕ × ℕ => (t.1, F t)
  refine ⟨P,fun p hp => (mem_filter.mp hp).2,?_⟩
  have him : B.image G ⊆ P.biUnion (fun p => (S p).image (Prod.mk p)) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨hmem,hF,-⟩ := mem_filter.mp ht
    obtain ⟨hp,hij⟩ := mem_product.mp hmem
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    refine mem_biUnion.mpr ⟨t.1,hp,mem_image.mpr ⟨F t,?_,rfl⟩⟩
    exact mem_filter.mpr ⟨hF,t.2.1,t.2.2,(mem_Icc.mp hi).1,(mem_Icc.mp hj).1,rfl⟩
  have hcard : (B.image G).card ≤ ∑ p ∈ P, (S p).card :=
    (card_le_card him).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have hle : ((B.image G).card : ℝ) ≤ ∑ p ∈ P, ((S p).card : ℝ) := by
    exact_mod_cast hcard
  rw [Real.rpow_natCast]
  have hx' := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  exact (counted (L := x / Real.log x ^ Erdos1081.alpha) (c := C) (d := D)
    B G (by positivity) (Real.log_pos hl) hm he).trans hle

end OMA.R_Erdos1081_erdos_1081_variants_blomer_granville_R1_H1_R1_H1_R1
