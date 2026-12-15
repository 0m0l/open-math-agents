import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1
import Mathlib

/-!
# Interpolation from cumulative counts of marks

The density requirement in H1 is on a sum. A row can contain just one mark
and need not make any positive difference. H2 only asks for a simultaneous
recurrence lemma for two coordinates of a triangular array.

For each j take a longest row i ≤ j. On that row, numbered from 0 to m,
keep precisely the indices from floor(m/(j+2)) to floor(m/(j+1)), inclusive.
If different destinations choose the same source, the two slices can share
an endpoint but never a pair. Translate the chosen slice by 2^j. The total
prefix size is bounded by (j+1)^4 times the number of retained marks.

Source: https://www.erdosproblems.com/1191, second question.
The cumulative packing problem remains open.
-/
namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1_H1_R2
open Finset Filter

/-- Finite families of rulers with square-root density in aggregate. -/
def H1 : Prop :=
  ∃ d J : ℕ, ∀ N : ℕ, ∃ (m : ℕ → ℕ) (p : ℕ → ℕ → ℕ),
    (∀ i ≤ N, ∀ a ≤ m i, p i a < 2^i) ∧
    (∀ i ≤ N, StrictMonoOn (p i) (Set.Iic (m i))) ∧
    (∀ i ≤ N, ∀ j ≤ N, ∀ a ≤ m i, ∀ b < a, ∀ u ≤ m j, ∀ v < u,
      p i a - p i b = p j u - p j v → i = j ∧ a = u ∧ b = v) ∧
    ∀ j ≤ N, J ≤ j → 2^j ≤ (∑ k ∈ range (j+1), (m k + 1))^2 * (j+1)^(2*d)

/-- Two chosen entries can be realized together arbitrarily far down the array. -/
def H2 : Prop :=
  ∀ (V : ℕ → Finset ℕ) (W : ℕ → ℕ → Finset ℕ), (∀ n i, i ≤ n → W n i ⊆ V i) →
    ∃ B : ℕ → Finset ℕ, ∀ i j n : ℕ, ∃ N ≥ n, W N i = B i ∧ W N j = B j



lemma slice_size (m j : ℕ) :
    m+1 ≤ ((Icc (m/(j+2)) (m/(j+1))).card) * ((j+1)*(j+2)) := by
  let a := m/(j+1)
  let b := m/(j+2)
  have ba : b ≤ a := Nat.div_le_div_left (by omega) (by omega)
  have ha : m < (a+1)*(j+1) := Nat.lt_mul_div_succ m (by omega : 0 < j+1) |>.trans_eq (mul_comm ..)
  have hb : b*(j+2) ≤ m := Nat.div_mul_le_self ..
  rw [Nat.card_Icc]
  change m+1 ≤ (a+1-b)*((j+1)*(j+2))
  have h := Nat.sub_add_cancel (show b ≤ a+1 by omega)
  have he : (a+1-b)*((j+1)*(j+2)) + b*(j+2)*(j+1) = (a+1)*(j+1)*(j+2) := by
    linear_combination (j+1)*(j+2)*h
  nlinarith only [he, Nat.mul_le_mul_right (j+2) ha, Nat.mul_le_mul_right (j+1) hb, Nat.zero_le j]

lemma separate {i j m x y : ℕ} (lt : i < j)
    (hy : y ∈ Icc (m/(i+2)) (m/(i+1))) (hx : x ∈ Icc (m/(j+2)) (m/(j+1))) : x ≤ y :=
  (mem_Icc.mp hx).2.trans ((Nat.div_le_div_left (show i+2 ≤ j+1 by omega) (by omega)).trans (mem_Icc.mp hy).1)

lemma spread (s : ℕ → ℕ) (j : ℕ) (hj : 1 ≤ j) :
    ∃ i ≤ j, (∑ k ∈ range (j+1), (s k + 1)) ≤
      (Icc (s i/(j+2)) (s i/(j+1))).card * (j+1)^4 := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (j+1)) (fun k => s k + 1) (by simp)
  refine ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), ?_⟩
  have hsum := sum_le_card_nsmul (range (j+1)) (fun k => s k + 1) _ h
  simp only [card_range, smul_eq_mul] at hsum
  have hstep : j+2 ≤ (j+1)^2 := by nlinarith
  calc
    _ ≤ (j+1)*(s i+1) := hsum
    _ ≤ (j+1)*((Icc (s i/(j+2)) (s i/(j+1))).card * ((j+1)*(j+2))) :=
      Nat.mul_le_mul_left _ (slice_size ..)
    _ ≤ (j+1)*((Icc (s i/(j+2)) (s i/(j+1))).card * ((j+1)*(j+1)^2)) := by gcongr
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1.H1 := by
  rintro ⟨d,J,h⟩ compact
  choose m p loc mono diff dens using h
  have pick (n j : ℕ) : ∃ i ≤ j, 1 ≤ j → (∑ k ∈ range (j+1), (m n k + 1)) ≤
      (Icc (m n i/(j+2)) (m n i/(j+1))).card * (j+1)^4 := by
    by_cases hj : 1 ≤ j
    · obtain ⟨i,hi,hs⟩ := spread (m n) j hj
      exact ⟨i,hi,fun _ => hs⟩
    · exact ⟨0, Nat.zero_le _, fun hh => (hj hh).elim⟩
  choose q leq size using pick
  let S (n j : ℕ) := Icc (m n (q n j)/(j+2)) (m n (q n j)/(j+1))
  let W (n j : ℕ) := (S n j).image fun a => 2^j + p n (q n j) a
  have small {n j a : ℕ} (ha : a ∈ S n j) : a ≤ m n (q n j) :=
    (mem_Icc.mp ha).2.trans (Nat.div_le_self ..)
  have inside (n j : ℕ) (hj : j ≤ n) : W n j ⊆ Ico (2^j) (2^(j+1)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have hp := (loc n _ ((leq n j).trans hj) a (small ha)).trans_le
      (Nat.pow_le_pow_right (by decide) (leq n j))
    rw [mem_Ico,pow_succ]; omega
  obtain ⟨B,hB⟩ := compact _ W inside
  have unique (i j : ℕ) (hij : i ≤ j) :
      ∀ x ∈ B i, ∀ y ∈ B i, ∀ z ∈ B j, ∀ w ∈ B j,
        y < x → w < z → x-y=z-w → i=j ∧ x=z ∧ y=w := by
    obtain ⟨n,hn,hi,hj⟩ := hB i j j
    rw [← hi,← hj]
    intro x hx y hy z hz w hw hxy hzw he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have qi := (leq n i).trans (hij.trans hn)
    have qj := (leq n j).trans hn
    have hab : b < a := ((mono n _ qi).lt_iff_lt (small hb) (small ha)).mp (by omega)
    have huv : v < u := ((mono n _ qj).lt_iff_lt (small hv) (small hu)).mp (by omega)
    obtain ⟨same,rfl,rfl⟩ := diff n _ qi _ qj a (small ha) b hab u (small hu) v huv (by omega)
    have eq : i = j := by
      by_contra ne
      unfold S at hb ha hu hv
      rw [same] at ha hb
      exact (not_le_of_gt huv) (separate (lt_of_le_of_ne hij ne) hb hu)
    subst j
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨d+3,max J 1,B,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨n,hn,hi,_⟩ := hB i i i
    rw [← hi]; exact inside n i hn
  · intro i a ha b hb u hu v hv ab uv eq
    exact (unique i i le_rfl a ha b hb u hu v hv ab uv eq).2
  · intro i j hij a ha b hb u hu v hv ab uv eq
    exact hij.ne (unique i j hij.le a ha b hb u hu v hv ab uv eq).1
  · intro j hj
    obtain ⟨n,hn,hi,_⟩ := hB j j j
    have card : (W n j).card = (S n j).card := by
      apply card_image_of_injOn
      intro a ha b hb he
      exact (mono n _ ((leq n j).trans hn)).injOn (small ha) (small hb) (Nat.add_left_cancel he)
    rw [← hi,card]
    calc
      _ ≤ _ := dens n j hn (le_of_max_le_left hj)
      _ ≤ ((S n j).card * (j+1)^4)^2 * (j+1)^(2*d) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (size n j (le_of_max_le_right hj)) _)
      _ = _ := by ring

end OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1_H1_R2

