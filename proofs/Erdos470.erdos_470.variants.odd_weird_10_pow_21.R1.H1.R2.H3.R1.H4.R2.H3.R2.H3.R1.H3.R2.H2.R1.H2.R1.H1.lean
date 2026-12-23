import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Forall2
import Mathlib.Data.Finset.Sort

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H1
-- Credit: @NotAnonymous33

/- This proof joins the cases with initial factors 3, 5², 7ᵉ. It
uses only the supplied ≥25 and ≥103 closures. The estimates also
cover 97 directly. Adapted from our H3 and H4 proofs with the original
wiki sources retained. See Fang, arXiv:2207.12906, for the small
excess strategy in the search for odd weird numbers. -/

namespace Weird525Join
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L6-L7 (via LTS Wiki)
def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L9-L12 (via LTS Wiki)
lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L14-L15 (via LTS Wiki)
lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L17-L22 (via LTS Wiki)
lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L24-L28 (via LTS Wiki)
lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L581-L585 (via LTS Wiki)
lemma properDivisors_sum_add (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have h1 : insert n n.properDivisors = n.divisors := Nat.insert_self_properDivisors (by omega)
  have hnot : n ∉ n.properDivisors := by rw [Nat.mem_properDivisors]; omega
  rw [← h1, Finset.sum_insert hnot, add_comm]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L587-L611 (via LTS Wiki)
lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := properDivisors_sum_add n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L107-L112 (via LTS Wiki)
lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1
/-- Build an exact description by inserting one divisor. -/
lemma insert_step {a : ℕ} {S : Finset ℕ} {P : ℕ → Prop} {t : ℕ}
    (hn : a ∉ S) (prev : ∀ u, P u → isSubsetSum S u)
    (h : P t ∨ (a ≤ t ∧ P (t-a))) : isSubsetSum (insert a S) t := by
  rcases h with h | ⟨ha,h⟩
  · exact isSubsetSum_mono (subset_insert _ _) (prev t h)
  obtain ⟨U, hU, hu⟩ := prev (t-a) h
  exact ⟨insert a U, insert_subset_insert a hU, by rw [sum_insert (fun hf => hn (hU hf)), hu]; omega⟩

lemma seed1 : ∀ t : ℕ, (t ≤ 1) →
    isSubsetSum {1} t := by
  intro t ht
  interval_cases t
  · exact isSubsetSum_zero _
  · exact ⟨{1}, Subset.rfl, by simp⟩

lemma seed3 : ∀ t : ℕ, (t ≤ 4 ∧ t ≠ 2) →
    isSubsetSum {3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed1
  omega

lemma seed5 : ∀ t : ℕ, (t ≤ 9 ∧ t ≠ 2 ∧ t ≠ 7) →
    isSubsetSum {5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed3
  omega

lemma seed7 : ∀ t : ℕ, (t ≤ 16 ∧ t ≠ 2 ∧ t ≠ 14) →
    isSubsetSum {7, 5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed5
  omega

lemma seed15 : ∀ t : ℕ, (t ≤ 31 ∧ t ≠ 2 ∧ t ≠ 14 ∧ t ≠ 17 ∧ t ≠ 29) →
    isSubsetSum {15, 7, 5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed7
  omega

lemma seed21 : ∀ t : ℕ, (t ≤ 52 ∧ t ≠ 2 ∧ t ≠ 14 ∧ t ≠ 17 ∧ t ≠ 35 ∧ t ≠ 38 ∧ t ≠ 50) →
    isSubsetSum {21, 15, 7, 5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed15
  omega

lemma seed25 : ∀ t : ℕ, (t ≤ 77 ∧ t ≠ 2 ∧ t ≠ 14 ∧ t ≠ 17 ∧ t ≠ 60 ∧ t ≠ 63 ∧ t ≠ 75) →
    isSubsetSum {25, 21, 15, 7, 5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed21
  omega

lemma seed35 : ∀ t : ℕ, (t ≤ 112 ∧ t ≠ 2 ∧ t ≠ 14 ∧ t ≠ 17 ∧ t ≠ 95 ∧ t ≠ 98 ∧ t ≠ 110) →
    isSubsetSum {35, 25, 21, 15, 7, 5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed25
  omega

lemma seed75 : ∀ t : ℕ, (t ≤ 187 ∧ t ≠ 2 ∧ t ≠ 14 ∧ t ≠ 17 ∧ t ≠ 170 ∧ t ≠ 173 ∧ t ≠ 185) →
    isSubsetSum {75, 35, 25, 21, 15, 7, 5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed35
  omega

lemma seed105 : ∀ t : ℕ, (t ≤ 292 ∧ t ≠ 2 ∧ t ≠ 14 ∧ t ≠ 17 ∧ t ≠ 275 ∧ t ≠ 278 ∧ t ≠ 290) →
    isSubsetSum {105, 75, 35, 25, 21, 15, 7, 5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed75
  omega

lemma seed175 : ∀ t : ℕ, (t ≤ 467 ∧ t ≠ 2 ∧ t ≠ 14 ∧ t ≠ 17 ∧ t ≠ 450 ∧ t ≠ 453 ∧ t ≠ 465) →
    isSubsetSum {175, 105, 75, 35, 25, 21, 15, 7, 5, 3, 1} t := by
  intro t ht
  apply insert_step (by decide) seed105
  omega


def base : Finset ℕ := {175, 105, 75, 35, 25, 21, 15, 7, 5, 3, 1}

lemma base_dvd : ∀ d ∈ base, d ∣ 525 := by decide

lemma approx_base (q : ℕ) (hq : q ≤ 467) :
    ∃ v : ℕ, v ≤ q ∧ q ≤ v + 1 ∧ isSubsetSum base v := by
  by_cases h : q ≠ 2 ∧ q ≠ 14 ∧ q ≠ 17 ∧ q ≠ 450 ∧ q ≠ 453 ∧ q ≠ 465
  · exact ⟨q, le_rfl, by omega, seed175 q ⟨hq,h⟩⟩
  exact ⟨q - 1, by omega, by omega, seed175 _ (by omega)⟩

/-- No multiplicative gap between consecutive divisors is greater than 200. -/
def Dense (m : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → s ≤ m → ∃ d : ℕ, d ∣ m ∧ d ≤ s ∧ s < 200*d

lemma dense_one : Dense 1 := by
  intro s h _
  exact ⟨1, dvd_refl _, h, by omega⟩

lemma dense_mul {m p : ℕ} (hm : Dense m) (hp : 0 < p) (hle : p ≤ 200*m) :
    Dense (m*p) := by
  intro s hs hsp
  by_cases h : s ≤ m
  · obtain ⟨d, hd, hl, hu⟩ := hm s hs h
    exact ⟨d, dvd_mul_of_dvd_left hd _, hl, hu⟩
  by_cases h' : s < p
  · exact ⟨m, dvd_mul_right _ _, by omega, by omega⟩
  obtain ⟨d, hd, hl, hu⟩ := hm (s/p) (Nat.div_pos (by omega) hp)
    (le_trans (Nat.div_le_div_right hsp) (by rw [Nat.mul_div_cancel _ hp]))
  exact ⟨d*p, Nat.mul_dvd_mul hd (dvd_refl _), (Nat.le_div_iff_mul_le hp).mp hl,
    by rw [← mul_assoc]; exact (Nat.div_lt_iff_lt_mul hp).mp hu⟩

lemma dense_pow {m p : ℕ} (hm : Dense m) (hp : 0 < p) (hle : p ≤ 200*m) (a : ℕ) :
    Dense (m*p^a) := by
  induction a with
  | zero => simpa using hm
  | succ a ih =>
    rw [pow_succ, ← mul_assoc]
    exact dense_mul ih hp (hle.trans (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_right _ (pow_pos hp _))))

/-- The layers up to multiplier y. Coprimality makes each new layer disjoint. -/
def layers (m y : ℕ) : Finset ℕ :=
  (525*m).divisors.filter fun d => ∀ a ∈ m.divisors, a ∣ d → a ≤ y

lemma new_layer {m y : ℕ} (hm : 0 < m) (hc : m.Coprime 525)
    (hy : 0 < y) (hyd : y ∣ m) : base.image (y * ·) ⊆ layers m y := by
  intro d hd
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
  have hb' := base_dvd b hb
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩
  · rw [mul_comm y]
    exact Nat.mul_dvd_mul hb' hyd
  · intro a ha had
    have cab := hc.of_dvd (Nat.mem_divisors.mp ha).1 hb'
    exact Nat.le_of_dvd hy (cab.dvd_of_dvd_mul_right had)

lemma base_layer {m : ℕ} (hm : 0 < m) (hc : m.Coprime 525) :
    base ⊆ layers m 1 := by
  simpa using new_layer hm hc (by decide : 0 < 1) (one_dvd _)

lemma layers_step {m y z : ℕ} (hm : 0 < m) (hc : m.Coprime 525)
    (hz : z < y) (hyd : y ∣ m) {t v : ℕ}
    (ht : isSubsetSum (layers m z) t) (hv : isSubsetSum base v) :
    isSubsetSum (layers m y) (t + y*v) := by
  have hy : 0 < y := by omega
  have hdis : Disjoint (layers m z) (base.image (y * ·)) := by
    rw [disjoint_left]
    intro d hd h
    obtain ⟨b, _, rfl⟩ := mem_image.mp h
    exact hz.not_ge ((mem_filter.mp hd).2 y (Nat.mem_divisors.mpr ⟨hyd, hm.ne'⟩)
      (dvd_mul_right _ _))
  have inc : layers m z ⊆ layers m y := by
    intro d hd
    obtain ⟨h, hh⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨h, fun a ha had => (hh a ha had).trans hz.le⟩
  exact isSubsetSum_mono (union_subset inc (new_layer hm hc hy hyd))
    (isSubsetSum_add_disj hdis ht (isSubsetSum_image_mul hy hv))

/-- Use a near approximation in the last layer and absorb the remainder in
an earlier layer. A predecessor within a factor 200 is enough. -/
lemma bridge {m : ℕ} (hm : 0 < m) (hc : m.Coprime 525) (hD : Dense m)
    (y : ℕ) (hy : 0 < y) (hyd : y ∣ m)
    (t : ℕ) (hl : 18 ≤ t) (hu : t + 18 ≤ 467*y) :
    isSubsetSum (layers m y) t := by
  induction y using Nat.strong_induction_on generalizing t with
  | h y ih =>
    by_cases he : y = 1
    · subst y
      exact isSubsetSum_mono (base_layer hm hc) (seed175 t (by omega))
    obtain ⟨z, hzd, hz, hzy⟩ :=
      hD (y-1) (by omega) (le_trans (Nat.sub_le y _) (Nat.le_of_dvd hm hyd))
    have hz0 : 0 < z := by omega
    have hlt : z < y := by omega
    let q := (t-18)/y
    have hq : q ≤ 467 := by
      apply Nat.le_of_lt_succ
      exact (Nat.div_lt_iff_lt_mul hy).mpr (by omega)
    obtain ⟨v, hv, hvq, hv'⟩ := approx_base q hq
    have hvl : v*y ≤ t-18 := (Nat.le_div_iff_mul_le hy).mp hv
    have hvu : t-18 < (v+2)*y :=
      (Nat.div_lt_iff_lt_mul hy).mp (show q < v+2 by omega)
    rw [add_mul, mul_comm v] at hvu
    rw [mul_comm v] at hvl
    have rest := ih z hlt hz0 hzd (t-y*v) (by omega) (by omega)
    have h := layers_step hm hc hlt hyd rest hv'
    rwa [Nat.sub_add_cancel (by omega : y*v ≤ t)] at h

theorem small_excess {m : ℕ} (hm : 0 < m) (hc : m.Coprime 525) (hD : Dense m)
    (hw : (525*m).Weird) (hu : ∑ d ∈ (525*m).divisors, d < 1400*m)
    (he : 2 ∣ ∑ d ∈ (525*m).divisors, d) :
    (∑ d ∈ (525*m).divisors, d) = 2*(525*m) + 2 ∨
    (∑ d ∈ (525*m).divisors, d) = 2*(525*m) + 14 := by
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  by_contra h
  apply not_weird_of_subsetSum_excess _ (by positivity) hw (by omega)
  let t := (∑ d ∈ (525*m).divisors, d) - 2*(525*m)
  by_cases hs : t < 18
  · have sub : base ⊆ (525*m).divisors :=
      (base_layer hm hc).trans (filter_subset _ _)
    exact isSubsetSum_mono sub (seed175 t (by unfold t at hs ⊢; omega))
  · apply isSubsetSum_mono (show layers m m ⊆ (525*m).divisors from filter_subset _ _)
    exact bridge hm hc hD m hm (dvd_refl _) t (by omega) (by unfold t; omega)

abbrev Row := List (ℕ × ℕ)

def wt (l : Row) := (l.map fun x => x.1 ^ x.2).prod
def primeProd (l : Row) := (l.map Prod.fst).prod

def Tail (l : Row) : Prop :=
  (∀ x ∈ l, x.1.Prime ∧ 71 ≤ x.1 ∧ 0 < x.2) ∧ l.Pairwise (fun x y => x.1 < y.1)

lemma tail_cons {x : ℕ × ℕ} {l : Row} (h : Tail (x::l)) :
    x.1.Prime ∧ 71 ≤ x.1 ∧ 0 < x.2 ∧ (∀ y ∈ l, x.1 < y.1) ∧ Tail l := by
  obtain ⟨a,b,c⟩ := h.1 x (List.mem_cons_self ..)
  obtain ⟨d,e⟩ := List.pairwise_cons.mp h.2
  exact ⟨a,b,c,d,fun y hy => h.1 y (List.mem_cons_of_mem _ hy),e⟩

lemma tail_power {l : Row} (h : Tail l) (r : ℕ) (hr : ∀ x ∈ l, r ≤ x.1) :
    r ^ l.length ≤ wt l := by
  induction l with
  | nil => simp [wt]
  | cons x l ih =>
    obtain ⟨_, hx, he, _, ht⟩ := tail_cons h
    rw [List.length_cons, pow_succ']
    exact Nat.mul_le_mul ((hr _ (List.mem_cons_self ..)).trans
      (Nat.le_self_pow (by omega : x.2 ≠ 0) _))
      (ih ht (fun z hz => hr z (List.mem_cons_of_mem _ hz)))

lemma tail_pos {l : Row} (h : Tail l) : 0 < wt l :=
  lt_of_lt_of_le (by positivity : 0 < (71:ℕ)^l.length)
    (tail_power h 71 fun x hx => (h.1 x hx).2.1)

/-- Append the primes one at a time. If the next prime is too large for
density, all remaining primes are that large and the size bound fails. -/
lemma dense_tail {l : Row} (h : Tail l) (len : l.length ≤ 5)
    (m : ℕ) (hm : Dense m) (lo : 19 * 71^(5-l.length) ≤ m)
    (hi : 525*(m*wt l) < 10^21) : Dense (m * wt l) := by
  induction l generalizing m with
  | nil => simpa [wt] using hm
  | cons x l ih =>
    obtain ⟨hp,hx,he,hl,ht⟩ := tail_cons h
    have hpow : x.1 ^ (x::l).length ≤ wt (x::l) := by
      apply tail_power h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_rfl
      · exact (hl _ hz).le
    have upper : x.1 ≤ 200*m := by
      by_contra! hbig
      let d := 19 * 71^(5-(x::l).length)
      have lower : 10^21 ≤ 525 * (d * (200*d) ^ (x::l).length) := by
        unfold d
        simp only [List.length_cons] at len ⊢
        have ll : l.length ≤ 4 := by omega
        interval_cases l.length <;> decide
      have le : 200*d ≤ x.1 := (Nat.mul_le_mul_left 200 lo).trans hbig.le
      exact hi.not_ge (lower.trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul lo ((Nat.pow_le_pow_left le _).trans hpow))))
    have q : 19 * 71^(5-l.length) ≤ m * x.1 ^ x.2 := by
      rw [show 5-l.length = 5-(x::l).length + 1 by simp only [List.length_cons] at *; omega,
        pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul lo (hx.trans (Nat.le_self_pow (by omega : x.2 ≠ 0) _))
    change 525 * (m * (x.1 ^ x.2 * wt l)) < 10^21 at hi
    rw [← mul_assoc m] at hi
    change Dense (m * (x.1 ^ x.2 * wt l))
    rw [← mul_assoc]
    exact ih ht (by simp only [List.length_cons] at len; omega) _
      (dense_pow hm hp.pos upper _) q hi

lemma tail_dense {l : Row} {p : ℕ} (hp : p = 19 ∨ p = 23) (h : Tail l) (len : l.length = 5) {e : ℕ} (he : 0 < e)
    (hi : 525 * (p^e * wt l) < 10^21) : Dense (p^e * wt l) := by
  have hpos : 0 < p := by omega
  have hd : Dense (p^e) := by
    simpa only [one_mul] using dense_pow dense_one hpos (by omega) e
  apply dense_tail h len.le _ hd _ hi
  rw [len, Nat.sub_self, pow_zero, mul_one]
  exact le_trans (by omega : 19 ≤ p) (Nat.le_self_pow he.ne' _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L32-L34 (via LTS Wiki)
def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L36-L39 (via LTS Wiki)
lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L41-L44 (via LTS Wiki)
lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L46-L50 (via LTS Wiki)
lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L52-L54 (via LTS Wiki)
lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L56-L64 (via LTS Wiki)
lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L114-L124 (via LTS Wiki)
lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean#L126-L139 (via LTS Wiki)
lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]
def value (l : Row) : ℕ := (l.map fun x => sigmaPE x.1 x.2).prod

lemma sum_tail {l : Row} (h : Tail l) : ∑ d ∈ (wt l).divisors, d = value l := by
  exact sum_divisors_eq_prod_sigmaPE _ (fun x hx => (h.1 x hx).1) h.2

lemma coprime_tail {l : Row} (h : Tail l) {p : ℕ} (hp : p.Prime)
    (hl : p < 71) : p.Coprime (wt l) := by
  exact coprime_prod_prime_pow hp fun x hx => ⟨(h.1 x hx).1, hl.trans_le (h.1 x hx).2.1⟩

lemma coprime_rest {l : Row} {p : ℕ} (hp : p = 19 ∨ p = 23) (h : Tail l) (a : ℕ) : (p^a * wt l).Coprime 525 := by
  have c3 := coprime_tail h (p := 3) (by decide) (by decide)
  have c5 := coprime_tail h (p := 5) (by decide) (by decide)
  have c7 := coprime_tail h (p := 7) (by decide) (by decide)
  have c := (c3.mul_left ((c5.pow_left 2).mul_left c7)).symm
  exact ((by rcases hp with rfl | rfl <;> decide : Nat.Coprime p 525).pow_left a).mul_left c

lemma sum525 {m : ℕ} (hc : m.Coprime 525) :
    (∑ d ∈ (525*m).divisors, d) = 992 * ∑ d ∈ m.divisors, d := by
  rw [sum_divisors_mul_coprime hc.symm]
  have h : (∑ d ∈ (525:ℕ).divisors, d) = 992 := by
    rw [show (525:ℕ) = 3^1 * (5^2 * 7^1) by decide,
      sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    decide
  rw [h]

lemma upper525 {m : ℕ} (hm : 0 < m) (hc : m.Coprime 525)
    (hmin : ∀ d ∈ (525*m).properDivisors, d.Deficient) :
    (∑ d ∈ (525*m).divisors, d) < 1400*m := by
  have H := hmin (175*m) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul (by decide) (dvd_refl _), by omega⟩)
  have hcop : Nat.Coprime 3 (175*m) := (by decide : Nat.Coprime 3 175).mul_right
    (hc.symm.of_dvd_left (by decide))
  have h : (∑ d ∈ (175*m).divisors, d) < 2*(175*m) := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at H
    omega
  have h3 : (∑ d ∈ (3:ℕ).divisors, d) = 4 := by
    simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE Nat.prime_three 1
  rw [show 525*m = 3*(175*m) by ring, sum_divisors_mul_coprime hcop, h3]
  omega

theorem residual {l : Row} {p : ℕ} (hp : p = 19 ∨ p = 23) (h : Tail l) (len : l.length = 5) {a : ℕ} (ha : 0 < a)
    (bound : 525 * (p^a * wt l) < 10^21)
    (hw : (525 * (p^a * wt l)).Weird)
    (hmin : ∀ d ∈ (525 * (p^a * wt l)).properDivisors, d.Deficient) :
    ∃ E : ℕ, (E = 2 ∨ E = 14) ∧
      992 * (sigmaPE p a * value l) = 2 * (525 * (p^a * wt l)) + E := by
  have hc := coprime_rest hp h a
  have hpr : p.Prime := by rcases hp with rfl | rfl <;> decide
  have hm := Nat.mul_pos (pow_pos hpr.pos a : 0 < p^a) (tail_pos h)
  have he : 2 ∣ ∑ d ∈ (525 * (p^a * wt l)).divisors, d := by
    rw [sum525 hc]
    exact dvd_mul_of_dvd_left (by decide) _
  have hr := small_excess hm hc (tail_dense hp h len ha bound) hw (upper525 hm hc hmin) he
  rw [sum525 hc, sum_divisors_mul_coprime ((coprime_tail h (p := p)
    hpr (by omega)).pow_left a), sum_divisors_prime_pow_eq_sigmaPE hpr,
    sum_tail h] at hr
  exact hr.elim (fun e => ⟨2, Or.inl rfl, e⟩) (fun e => ⟨14, Or.inr rfl, e⟩)

/-- For up to four equal weights the AM-GM remainder factors as
(r*u-v)^2 times a polynomial with positive coefficients. -/
lemma one_out (r u v : ℕ) (hr : r ≤ 4) :
    (r+1)^(r+1)*u*v^r ≤ r^r*(u+v)^(r+1) := by
  have ez : ((r:ℤ)+1)^(r+1)*(u:ℤ)*(v:ℤ)^r ≤ (r:ℤ)^r*((u:ℤ)+(v:ℤ))^(r+1) := by
    interval_cases r
    · simp
    · norm_num; linarith only [sq_nonneg ((u : ℤ) - v)]
    · have p : 0 ≤ (u : ℤ) + 4*v := by positivity
      norm_num; linarith only [mul_nonneg (sq_nonneg (2*(u : ℤ)-v)) p]
    · have p : 0 ≤ 3*(u : ℤ)^2 + 14*u*v + 27*(v : ℤ)^2 := by positivity
      norm_num; linarith only [mul_nonneg (sq_nonneg (3*(u : ℤ)-v)) p]
    · have p : 0 ≤ 16*(u : ℤ)^3 + 88*(u : ℤ)^2*v + 203*u*(v : ℤ)^2 + 256*(v : ℤ)^3 := by
        positivity
      norm_num; linarith only [mul_nonneg (sq_nonneg (4*(u : ℤ)-v)) p]
  exact_mod_cast ez

def raised (s : List ℕ) := (s.map (·+1)).prod

lemma raised_ge (s : List ℕ) : s.prod ≤ raised s := by
  induction s with
  | nil => exact le_rfl
  | cons x s ih => exact Nat.mul_le_mul (Nat.le_succ x) ih

lemma raised_pos (s : List ℕ) : 0 < raised s := by
  unfold raised
  exact List.prod_pos fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    omega

lemma split_fit {a b x : ℕ} {s : List ℕ}
    (h : b * raised (x::s) ≤ a * (x::s).prod) :
    (b*(x+1)) * raised s ≤ (a*x) * s.prod := by
  change b * ((x+1)*raised s) ≤ a * (x*s.prod) at h
  rwa [← mul_assoc, ← mul_assoc] at h

/-- A reciprocal budget controls the product of up to five remaining
primes. All comparisons are integral, including the inductive step. -/
lemma mean_bound (s : List ℕ) (len : s.length ≤ 5) (hp : 0 < s.prod)
    (a b : ℕ) (h : b*raised s ≤ a*s.prod) :
    (s.length*b)^s.length ≤ (a-b)^s.length * s.prod := by
  induction s generalizing a b with
  | nil => simp
  | cons x xs ih =>
    let r := xs.length
    have r4 : r ≤ 4 := by change r+1 ≤ 5 at len; omega
    rw [List.prod_cons] at hp
    have hx : 0 < x := Nat.pos_of_mul_pos_right hp
    have hs : 0 < xs.prod := Nat.pos_of_mul_pos_left hp
    have h' := split_fit h
    have hb : b*(x+1) ≤ a*x :=
      Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (raised_ge xs)).trans h') hs
    have hab : b ≤ a := Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left b (Nat.le_succ x)).trans hb) hx
    let v := a*x - b*(x+1)
    have hv : b+v = (a-b)*x := by
      unfold v
      rw [Nat.sub_mul]
      rw [mul_add, mul_one] at hb ⊢
      omega
    have rec' : (r*b*x)^r ≤ v^r * xs.prod := by
      refine le_trans ?_ (ih (by change xs.length + 1 ≤ 5 at len; omega) hs (a*x) (b*(x+1)) h')
      apply Nat.pow_le_pow_left
      rw [mul_assoc]
      exact Nat.mul_le_mul_left r (Nat.mul_le_mul_left _ (Nat.le_succ x))
    have pos : 0 < (r*x)^r := by
      by_cases h0 : r = 0
      · simp [h0]
      · exact pow_pos (Nat.mul_pos (by omega) hx) _
    change ((r+1)*b)^(r+1) ≤ (a-b)^(r+1)*(x*xs.prod)
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ((r+1)^(r+1)*b) * (r*b*x)^r := by
        rw [mul_pow (r+1), mul_pow r, mul_pow (r*b), mul_pow r b, pow_succ b r]
        ring
      _ ≤ ((r+1)^(r+1)*b) * (v^r * xs.prod) := Nat.mul_le_mul_left _ rec'
      _ ≤ (r^r*(b+v)^(r+1))*xs.prod := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (one_out r b v r4)
      _ = _ := by rw [hv, mul_pow, mul_pow, pow_succ x r]; ring

def extra (l : Row) : ℕ := (l.map fun x => x.1 ^ (x.2 - 1)).prod

lemma extra_pos {l : Row} (h : Tail l) : 0 < extra l := by
  apply List.prod_pos
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact pow_pos (h.1 x hx).1.pos _

lemma primes_pos {l : Row} (h : Tail l) : 0 < primeProd l := by
  apply List.prod_pos
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact (h.1 x hx).1.pos

lemma extract {l : Row} (h : Tail l) :
    wt l = extra l * primeProd l ∧ extra l * raised (l.map Prod.fst) ≤ value l := by
  induction l with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons x l ih =>
    obtain ⟨hp,_,he,_,ht⟩ := tail_cons h
    obtain ⟨hw, hv⟩ := ih ht
    have eq : x.1 ^ x.2 = x.1 ^ (x.2-1) * x.1 := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    constructor
    · change x.1 ^ x.2 * wt l = (x.1 ^ (x.2-1) * extra l) * (x.1 * primeProd l)
      rw [hw, eq]
      ring
    · have lo : x.1 ^ (x.2-1) * (x.1+1) ≤ sigmaPE x.1 x.2 := by
        have e : sigmaPE x.1 x.2 = sigmaPE x.1 (x.2-1) + x.1 ^ x.2 := by
          conv => lhs; rw [← Nat.sub_add_cancel he, sigmaPE]
          rw [Nat.sub_add_cancel he]
        rw [e, eq, mul_add, mul_one, add_comm]
        exact Nat.add_le_add_right (sigmaPE_ge_pow _ _) _
      change (x.1 ^ (x.2-1) * extra l) * ((x.1+1)*raised (l.map Prod.fst)) ≤
        sigmaPE x.1 x.2 * value l
      rw [mul_mul_mul_comm]
      exact Nat.mul_le_mul lo hv

lemma sigma23_mod (b : ℕ) :
    sigmaPE 23 (2*b) % 3 = 1 ∧ sigmaPE 23 (2*b+1) % 3 = 0 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 2*(b+1) = 2*b+1+1 by omega, sigmaPE_succ_eq _ (2*b+1),
      sigmaPE_succ_eq _ (2*b+1+1), sigmaPE_succ_eq _ (2*b+1)]
    omega

lemma sigma23_lower (b : ℕ) : 553 * 23^b ≤ sigmaPE 23 (2+b) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 2+(b+1) = (2+b)+1 by omega, sigmaPE_succ_eq, pow_succ']
    linarith


lemma value_mod {l : Row} (h : Tail l) (hex : extra l ≤ 12) (h3 : ¬3 ∣ value l) :
    value l % 3 = 2^l.length % 3 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hp,hl,he,_,ht⟩ := tail_cons h
    change x.1^(x.2-1)*extra l ≤ 12 at hex
    have he1 : x.2 = 1 := by
      by_contra hh
      have := (hl.trans (Nat.le_self_pow (by omega : x.2-1 ≠ 0) _)).trans
        (Nat.le_mul_of_pos_right _ (extra_pos ht))
      omega
    rw [he1, Nat.sub_self, pow_zero, one_mul] at hex
    have v : value (x::l) = (x.1+1)*value l := by
      change sigmaPE x.1 x.2 * value l = _
      rw [he1, sigmaPE, sigmaPE, pow_one, add_comm]
    rw [v] at h3 ⊢
    have hm : x.1%3 ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h1 | h2 <;> omega
    have hnt : ¬3 ∣ value l := fun hh => h3 (dvd_mul_of_dvd_right hh _)
    have hnh : ¬3 ∣ x.1+1 := fun hh => h3 (dvd_mul_of_dvd_left hh _)
    have h2 : (x.1+1)%3 = 2 := by omega
    rw [List.length_cons, pow_succ', Nat.mul_mod, h2, ih ht hex hnt,
      Nat.mul_mod 2 (2^l.length)]

/-- If the first tail prime is below 103, the other four have product at least 4·10^12. -/
lemma tight_budget {l : Row} (first : ∃ x : ℕ, ∃ r : List ℕ,
    l.map Prod.fst = x :: r ∧ 71 ≤ x ∧ x ≤ 102) (h : Tail l) (len : l.length = 5) {a E : ℕ}
    (ha : 0 < a) (bound : 525 * (23^a * wt l) < 10^21)
    (hE : E = 2 ∨ E = 14)
    (eq : 992 * (sigmaPE 23 a * value l) = 2 * (525 * (23^a * wt l)) + E) :
    False := by
  have h3 : ¬ 3 ∣ sigmaPE 23 a := fun hd => by
    have := dvd_mul_of_dvd_left hd (value l)
    omega
  have even : ∃ j : ℕ, a = 2*j := by
    by_cases hs : a % 2 = 0
    · exact ⟨a/2, by omega⟩
    have hz := (sigma23_mod (a/2)).2
    exact (h3 (Nat.dvd_of_mod_eq_zero (by rwa [show 2*(a/2)+1=a by omega] at hz))).elim
  obtain ⟨j,hj⟩ := even
  obtain ⟨b,hb⟩ : ∃ b : ℕ, a = 2 + b := ⟨a-2,by omega⟩
  let M := 23^b * extra l
  let P := primeProd l
  let U := raised (l.map Prod.fst)
  have hm : 0 < M := Nat.mul_pos (pow_pos (by decide) b) (extra_pos h)
  have hu : 0 < U := raised_pos _
  obtain ⟨hw,hv⟩ := extract h
  have eqw : 23^a * wt l = 529 * (M*P) := by
    unfold M P
    rw [hb, hw, pow_add]
    ring
  have low : 553 * (M*U) ≤ sigmaPE 23 a * value l := by
    rw [hb]
    calc
      _ = (553 * 23^b) * (extra l * U) := by unfold M; ring
      _ ≤ _ := Nat.mul_le_mul (sigma23_lower b) hv
  rw [eqw] at eq bound
  have fit : 39183 * U ≤ 39675 * P := by
    have hmu : 0 < M*U := Nat.mul_pos hm hu
    have hh : 39183 * (M*U) ≤ 39675 * (M*P) := by omega
    apply Nat.le_of_mul_le_mul_left _ hm
    rwa [mul_left_comm M, mul_left_comm M]
  obtain ⟨x, s, hs, xl, xu⟩ := first
  have hlen : s.length = 4 := by
    have := congrArg List.length hs
    rw [List.length_map, len, List.length_cons] at this
    omega
  have hP : P = x * s.prod := by unfold P primeProd; rw [hs, List.prod_cons]
  have hsp : 0 < s.prod := by
    have hpp : 0 < P := primes_pos h
    rw [hP] at hpp
    exact Nat.pos_of_mul_pos_left hpp
  unfold U at fit
  rw [hs, hP] at fit
  have weak : (39183*103) * raised s ≤ (39675*102) * s.prod := by
    have v := split_fit fit
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < x)
    calc
      x * (39183*103 * raised s) = 39183 * (x*103) * raised s := by ring
      _ ≤ 39183 * ((x+1)*102) * raised s := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by omega))
      _ = 102 * (39183*(x+1) * raised s) := by ring
      _ ≤ 102 * (39675*x * s.prod) := Nat.mul_le_mul_left _ v
      _ = x * (39675*102 * s.prod) := by ring
  have gm := mean_bound s (by omega) hsp _ _ weak
  rw [hlen] at gm
  have hbig : 4*10^12 ≤ s.prod := by omega
  have hp : 71*(4*10^12) ≤ P := by rw [hP]; exact Nat.mul_le_mul xl hbig
  have mlim : M ≤ 12 := by
    have := Nat.mul_le_mul_left M hp
    omega
  have b0 : b = 0 := by
    by_contra hh
    have lowb : 23 ≤ M := le_trans (Nat.le_self_pow hh _)
      (Nat.le_mul_of_pos_right _ (extra_pos h))
    omega
  have ex : extra l ≤ M := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  rw [show a = 2 by omega, show sigmaPE 23 2 = 553 by decide] at eq
  have hv : value l % 3 = 1 := by omega
  have hv' := value_mod h (ex.trans mlim) (by omega)
  rw [len] at hv'
  omega

lemma sigma19_lower (b : ℕ) : 7240 * 19^b ≤ sigmaPE 19 (3+b) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 3+(b+1) = (3+b)+1 by omega, sigmaPE_succ_eq, pow_succ']
    linarith

/-- The initial prime 19 is impossible. A first power forces 5 ∣ E, a
second power forces 3 ∣ E, and higher powers exceed the size limit. -/
lemma no_nineteen {l : Row} (h : Tail l) (len : l.length = 5) {a E : ℕ}
    (ha : 0 < a) (bound : 525 * (19^a * wt l) < 10^21)
    (hE : E = 2 ∨ E = 14)
    (eq : 992 * (sigmaPE 19 a * value l) = 2 * (525 * (19^a * wt l)) + E) :
    False := by
  have amin : 3 ≤ a := by
    by_contra! hh
    interval_cases a <;> norm_num [sigmaPE] at eq <;> omega
  obtain ⟨b,hb⟩ : ∃ b : ℕ, a = 3 + b := ⟨a-3,by omega⟩
  let M := 19^b * extra l
  let P := primeProd l
  let U := raised (l.map Prod.fst)
  have hm : 0 < M := Nat.mul_pos (pow_pos (by decide) b) (extra_pos h)
  have hu : 0 < U := raised_pos _
  obtain ⟨hw,hv⟩ := extract h
  have eqw : 19^a * wt l = 6859 * (M*P) := by
    unfold M P
    rw [hb, hw, pow_add]
    ring
  have low : 7240 * (M*U) ≤ sigmaPE 19 a * value l := by
    rw [hb]
    calc
      _ = (7240 * 19^b) * (extra l * U) := by unfold M; ring
      _ ≤ _ := Nat.mul_le_mul (sigma19_lower b) hv
  rw [eqw] at eq bound
  have fit : 7182000 * U ≤ 7201950 * P := by
    have hmu : 0 < M*U := Nat.mul_pos hm hu
    have hh : 7182000 * (M*U) ≤ 7201950 * (M*P) := by omega
    apply Nat.le_of_mul_le_mul_left _ hm
    rwa [mul_left_comm M, mul_left_comm M]
  have hlen : (l.map Prod.fst).length = 5 := by simpa using len
  have gm := mean_bound _ hlen.le (primes_pos h) _ _ fit
  rw [hlen] at gm
  have hbig : 10^16 ≤ P := by unfold P primeProd; omega
  have := Nat.le_mul_of_pos_left P hm
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H2.R1.lean#L475-L478 (via LTS Wiki)
private theorem sortedFactorization {n : ℕ} (hn : n ≠ 0) :
    n = (n.primeFactors.sort.map fun p => p ^ n.factorization p).prod := by
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact Nat.prod_primeFactors_pow_factorization hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R1.lean#L107-L110 (via LTS Wiki)
private theorem primeInSort {n p : ℕ} (hp : p ∈ n.primeFactors.sort) :
    p.Prime ∧ p ∣ n := by
  have hm : p ∈ n.primeFactors := by simpa using hp
  exact ⟨Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.lean#L138-L140 (via LTS Wiki)
private theorem sortPairwise {n : ℕ} {ps : List ℕ} (h : n.primeFactors.sort = ps) :
    ps.Pairwise (· < ·) :=
  h ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H2.R1.lean#L495-L497 (via LTS Wiki)
private theorem val_pos_of_sorted_mem {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors.sort) :
    0 < n.factorization p :=
  (primeInSort hp).1.factorization_pos_of_dvd hn (primeInSort hp).2

def Good (l : Row) : Prop :=
  (∀ x ∈ l, x.1.Prime ∧ 2 < x.1 ∧ Odd x.1 ∧ 0 < x.2) ∧
  l.Pairwise (fun x y => x.1 < y.1)

lemma Good.rest {x : ℕ × ℕ} {l : Row} (h : Good (x::l)) : Good l :=
  ⟨fun y hy => h.1 y (List.mem_cons_of_mem _ hy), (List.pairwise_cons.mp h.2).2⟩

lemma Good.first {x : ℕ × ℕ} {l : Row} (h : Good (x::l)) :
    x.1.Prime ∧ 2 < x.1 ∧ Odd x.1 ∧ 0 < x.2 ∧ (∀ y ∈ l, x.1 < y.1) := by
  obtain ⟨a,b,c,d⟩ := h.1 x (List.mem_cons_self ..)
  exact ⟨a,b,c,d,(List.pairwise_cons.mp h.2).1⟩

lemma step_two {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p+2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

def From (b : ℕ) (l : Row) : Prop := ∀ x ∈ l, b ≤ x.1

lemma Good.after {p a : ℕ} {l : Row} (h : Good ((p,a)::l)) : From (p+2) l :=
  fun x hx => step_two h.first.2.2.1 (h.rest.1 x hx).2.2.1 (h.first.2.2.2.2 x hx)

lemma Good.lower {p a b : ℕ} {l : Row} (h : Good ((p,a)::l))
    (hl : b ≤ p) : From b ((p,a)::l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact hl
  exact hl.trans (h.first.2.2.2.2 x hmem).le

lemma Good.toTail {l : Row} (h : Good l) (hlo : From 71 l) : Tail l :=
  ⟨fun x hx => ⟨(h.1 x hx).1, hlo x hx, (h.1 x hx).2.2.2⟩, h.2⟩

lemma Good.fold {l : Row} {b : ℕ} (h : Good l) (hb : From b l) :
    l.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1+2))
      (fun _ : ℕ => True) b := by
  induction l generalizing b with
  | nil => exact True.intro
  | cons x l ih =>
    obtain ⟨p,a⟩ := x
    obtain ⟨hp, h2, ho, he, _⟩ := h.first
    exact ⟨hb _ (List.mem_cons_self ..), h2, hp, ho, he, ih h.rest h.after⟩

lemma pop {p : ℕ} {ps : List ℕ} (hs : ps.Pairwise (· < ·))
    (hp : p ∈ ps) (hl : ∀ q ∈ ps, p ≤ q) : ∃ t, ps = p :: t := by
  cases ps with
  | nil => simp at hp
  | cons q t =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨_,rfl⟩
    exact ((List.pairwise_cons.mp hs).1 p h |>.not_ge (hl q (List.mem_cons_self ..))).elim

lemma decompose {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 9)
    (hf3 : n.factorization 3 = 1) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (hf5 : n.factorization 5 = 2) :
    ∃ e p a q b : ℕ, ∃ l : Row,
      l.length = 4 ∧
      Good ((3,1)::(5,2)::(7,e)::(p,a)::(q,b)::l) ∧
      n = 75 * (7^e * (p^a * (q^b * wt l))) := by
  have hn : n ≠ 0 := by rintro rfl; exact ho.not_two_dvd_nat (dvd_zero _)
  have ht (p : ℕ) (h : p ∈ n.primeFactors.sort) : 2 < p ∧ Odd p := by
    obtain ⟨hp, hd⟩ := primeInSort h
    have ne : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hd
    exact ⟨lt_of_le_of_ne hp.two_le (Ne.symm ne), hp.odd_of_ne_two ne⟩
  have mem (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort :=
    by simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have ord := sortPairwise (n:=n) rfl
  have m5 := mem 5 (by decide) h5
  have m7 := mem 7 (by decide) h7
  obtain ⟨s,hs⟩ := pop ord (mem 3 (by decide) h3) (fun p hp => (ht p hp).1)
  rw [hs] at m5 m7 ord ht
  obtain ⟨gt3,os⟩ := List.pairwise_cons.mp ord
  obtain ⟨t,hts⟩ := pop os (p:=5) (by simpa using m5) (by
    intro p hp
    exact step_two (by decide : Odd 3) (ht p (List.mem_cons_of_mem _ hp)).2 (gt3 _ hp))
  rw [hts] at hs m7 os ht
  obtain ⟨gt5,ot⟩ := List.pairwise_cons.mp os
  obtain ⟨u,hu⟩ := pop ot (p:=7) (by simpa using m7) (by
    intro p hp
    exact step_two (by decide : Odd 5) (ht p (by simp [hp])).2 (gt5 _ hp))
  rw [hu] at hs
  have len : n.primeFactors.sort.length = 9 := by simpa using hc
  rw [hs] at len
  obtain _ | ⟨p,u⟩ := u
  · simp at len
  obtain _ | ⟨q,v⟩ := u
  · simp at len
  let F := fun r : ℕ => (r, n.factorization r)
  have good : Good (n.primeFactors.sort.map F) := by
    constructor
    · intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      have hpr := primeInSort hr
      have ne : r ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hpr.2
      exact ⟨hpr.1,lt_of_le_of_ne hpr.1.two_le (Ne.symm ne),hpr.1.odd_of_ne_two ne,
        val_pos_of_sorted_mem hn hr⟩
    · exact List.pairwise_map.mpr (sortPairwise (n:=n) rfl)
  refine ⟨n.factorization 7,p,n.factorization p,q,n.factorization q,v.map F,?_,?_,?_⟩
  · simpa using len
  · simpa only [hs,List.map_cons,F,hf3,hf5] using good
  · have z := sortedFactorization hn
    simp only [hs,List.map_cons,List.prod_cons,hf3,hf5,wt,List.map_map,F,
      Function.comp_def] at z ⊢
    rw [← mul_assoc (3^1)] at z
    exact z

lemma Good.pos {l : Row} (h : Good l) : 0 < wt l := by
  apply List.prod_pos
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact pow_pos (h.1 _ hx).1.pos _

lemma Good.large {l : Row} (h : Good l) (hn : 0 < l.length) : 1 < wt l := by
  cases l with
  | nil => simp at hn
  | cons x l =>
    change 1 < x.1 ^ x.2 * wt l
    exact lt_of_lt_of_le h.first.1.one_lt ((Nat.le_self_pow h.first.2.2.2.1.ne' _).trans
      (Nat.le_mul_of_pos_right _ h.rest.pos))

lemma deficit {d u v : ℕ} (hu : 0 < u) (hv : 1 < v) (hd : d ∣ u)
    (hm : ∀ k ∈ (u*v).properDivisors, k.Deficient) :
    (∑ k ∈ d.divisors, k) < 2*d := by
  have lt := (Nat.le_of_dvd hu hd).trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left hv hu)
  have h := hm d (Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,lt⟩)
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma prefix7 {e p a r u : ℕ} (hp : p.Prime) (lp : 7 < p) (ha : 0 < a)
    (hr : 1 < r) (he : u ≤ e)
    (hm : ∀ k ∈ (75 * (7^e * (p^a * r))).properDivisors, k.Deficient) :
    124 * sigmaPE 7 u * (1+p) < 2 * (75 * 7^u * p) := by
  rw [← mul_assoc (7^e), ← mul_assoc 75, ← mul_assoc 75] at hm
  have hd : 75 * 7^u * p ∣ 75 * 7^e * p^a :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ he)) (dvd_pow_self _ ha.ne')
  have h := deficit (by have := hp.pos; positivity) hr hd hm
  have z := sum_divisors_eq_prod_sigmaPE [(3,1),(5,2),(7,u),(p,1)]
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro x (rfl|rfl|rfl|rfl)
        <;> first | exact hp | exact (by decide : Nat.Prime 7) | decide)
    (by simp; omega)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at z
  rw [← mul_assoc (3^1),← mul_assoc (3^1 * 5^2),pow_one p] at z
  change (∑ k ∈ (75 * 7^u * p).divisors, k) = _ at z
  rw [z] at h
  simp only [show sigmaPE 3 1 = 4 by decide,show sigmaPE 5 2 = 31 by decide,
    show sigmaPE p 1 = 1+p by simp [sigmaPE]] at h
  linarith only [h]

lemma prefix525 {p a q b r : ℕ} (hp : p.Prime) (lp : 7 < p) (ha : 0 < a)
    (hq : q.Prime) (lq : p < q) (hb : 0 < b) (hr : 1 < r)
    (hm : ∀ k ∈ (525 * (p^a * (q^b * r))).properDivisors, k.Deficient) :
    992 * (1+p) * (1+q) < 2 * (525 * p * q) := by
  rw [← mul_assoc (p^a), ← mul_assoc 525, ← mul_assoc 525] at hm
  have hd : 525 * p * q ∣ 525 * p^a * q^b :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (dvd_pow_self _ ha.ne')) (dvd_pow_self _ hb.ne')
  have h := deficit (by have := hp.pos; have := hq.pos; positivity) hr hd hm
  have cop {x : ℕ} (hp : x.Prime) (h : 7 < x) : (525:ℕ).Coprime x := by
    rw [show 525 = 3*(5^2*7) by decide]
    exact ((Nat.coprime_primes (by decide) hp).mpr (by omega)).mul_left
      ((((Nat.coprime_primes (by decide) hp).mpr (by omega)).pow_left 2).mul_left
        ((Nat.coprime_primes (by decide) hp).mpr (by omega)))
  have hcp := cop hp lp
  have hcq := cop hq (lp.trans lq)
  have sp (x : ℕ) (h : x.Prime) : ∑ u ∈ x.divisors, u = 1+x := by
    simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE h 1
  rw [mul_assoc 525, sum525 (hcp.mul_right hcq).symm,
    sum_divisors_mul_coprime ((Nat.coprime_primes hp hq).mpr (by omega)),
    sp p hp,sp q hq,← mul_assoc 992,← mul_assoc 525] at h
  exact h

end Weird525Join

open Weird525Join

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro hcl n bound ho hab hmin h3 hc hf3 h5 h7 _h11 hf5
  by_contra hn
  have hw : n.Weird := ⟨hab,hn⟩
  obtain ⟨e,p,a,q,b,l,len,G,eqn⟩ := decompose ho h3 hc hf3 h5 h7 hf5
  rw [eqn] at bound hw hmin
  have gp := G.rest.rest.rest
  have gq := gp.rest
  have gl := gq.rest
  have he : 0 < e := G.rest.rest.first.2.2.2.1
  have hp : p.Prime := gp.first.1
  have pl : 7 < p := G.rest.rest.first.2.2.2.2 (p,a) (List.mem_cons_self ..)
  have ha : 0 < a := gp.first.2.2.2.1
  have hq : q.Prime := gq.first.1
  have ql : p < q := gp.first.2.2.2.2 (q,b) (List.mem_cons_self ..)
  have hb : 0 < b := gq.first.2.2.2.1
  have hlen : ((q,b)::l).length = 5 := by simp [len]
  by_cases h25 : 25 ≤ p
  · rw [show 75 = 3^1 * 5^2 by decide,mul_assoc (3^1)] at bound hw hmin
    refine hcl.1 [(3,1),(5,2),(7,e)] ((p,a)::(q,b)::l)
      ⟨?_, gp.fold (gp.lower h25), by simp [len]⟩ ⟨?_,G.2⟩ bound hw hmin
    · exact .cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨(by decide : Nat.Prime 7),rfl,he,by simp⟩ .nil))
    · exact fun x hx => (G.1 _ hx).1
  have hr : 1 < q^b * wt l := gq.large (by omega)
  have h1 := prefix7 hp pl ha hr (u:=1) he hmin
  rw [show sigmaPE 7 1 = 8 by decide] at h1
  have pval : p = 19 ∨ p = 23 := by
    have hlo : 18 ≤ p := by omega
    interval_cases p <;> first | omega | exact ((by decide : ¬ Nat.Prime _) hp).elim
  have e1 : e = 1 := by
    by_contra hh
    have h2 := prefix7 hp pl ha hr (u:=2) (by omega) hmin
    rw [show sigmaPE 7 2 = 57 by decide] at h2
    omega
  subst e
  rw [← mul_assoc 75,show 75*7^1=525 by decide] at bound hw hmin
  have start := prefix525 hp pl ha hq ql hb (gl.large (by omega)) hmin
  have qmin : 71 ≤ q := by
    have hlo : 70 ≤ q := by rcases pval with rfl|rfl <;> omega
    by_contra! h
    exact (by decide : ¬ Nat.Prime 70) (by rwa [show 70 = q by omega])
  have h := gq.toTail (gq.lower qmin)
  rcases pval with rfl | rfl
  · obtain ⟨E,hE,r⟩ := residual (Or.inl rfl) h hlen ha bound hw hmin
    exact no_nineteen h hlen ha bound hE r
  by_cases h103 : 103 ≤ q
  · rw [show 525 = 3^1 * (5^2 * 7^1) by decide,
      mul_assoc (3^1),mul_assoc (5^2)] at bound hw hmin
    refine hcl.2.1 [(3,1),(5,2),(7,1),(23,a)] ((q,b)::l)
      ⟨?_, gq.fold (gq.lower h103), hlen⟩ ⟨?_,G.2⟩ bound hw hmin
    · exact .cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
        (.cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
          (.cons ⟨hp,rfl,ha,by simp⟩ .nil)))
    · exact fun x hx => (G.1 _ hx).1
  obtain ⟨E,hE,r⟩ := residual (Or.inr rfl) h hlen ha bound hw hmin
  exact tight_budget ⟨q,l.map Prod.fst,rfl,qmin,by omega⟩ h hlen ha bound hE r
