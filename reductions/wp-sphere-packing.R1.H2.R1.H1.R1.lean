import OMAReductions.R_wp_sphere_packing_R1_H2_R1

/-!
# Five-dimensional periodic packings via parity and cyclic projection

Credit: @Sovexe

The target is the integer torus step of @MatthewTomas. We first prove it
unconditionally for at most nine centers per period, at every mesh.

A sliding half-circle cut gives binary words. Each coordinate has d
disagreements over the shifts, where d is twice the circular distance.
Append the parity bit and write p for its disagreements. If T is the
sum of the five d values, the parity constraint on each triple gives

  49 ∑ d² ≤ 98 m² + max(5 T + 2 p - 10 m, 0)².

We prove this by comparing sums of positive parts at every integer
level. Binary Plotkin counting on subsets of sizes 3, 5, 7 and 9 bounds
the score 5 T + 2 p of at least one pair in each subset. In particular,
nine or more centers require 784 q² ≤ 123 m².

For ten or more centers take the first cardinality at which the bound would
fail. Order by one coordinate and keep only the four remaining coordinates
modulo m. A forward arc of height h has horizontal squared separation
at least s = max(4 q² - h², 0). When s is positive, H1 and replication in
all four directions bound its size by 2 m⁴ / s². Thus each ordered pair
has an integer lower bound on its height gap, computed from its horizontal
distance and arc size alone. The minimum exists since h = 2q works.
Only the 81 shifts with entries in {-1,0,1} occur in the test.

H2 asks for a permutation whose total cost is larger than m times its
number of descents. The actual heights would telescope over every such
permutation. The test involves a finite list of four-dimensional labels,
allows repetitions, and requires no proposed fifth coordinates.

H1 is motivated by the finite enlarged-ball bound in K. Li, The sphere
packing problem in dimension 4, Thm 1.1(a), https://hexagonmath.org/2612.02146v1,
and M. Jaswal, same title, Cor. 2.10, doi:10.5281/zenodo.25255648.
At spacing √s the enlarged radius is √(s/2), and the volume per site
is at least s²/2. Neither preprint is used as an axiom. The box estimate
and permutation obstruction are the two remaining hypotheses.
-/

namespace OMA.R_wp_sphere_packing_R1_H2_R1_H1_R1
open Finset

/-- Four-dimensional box estimate with a boundary allowance. Here s is
    the squared spacing. In particular it need not be a perfect square. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ B : ℕ, ∀ (L : ℕ) (P : Finset (Fin 4 → ℤ)),
    (∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ L) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (s : ℤ) ≤ ∑ i, (x i - y i)^2) →
    P.card * s^2 ≤ 2 * (L+B)^4

/-- Four-dimensional cyclic lists. A forward arc has a cost depending on
    the two endpoint projections and the number of points along the arc.
    A permutation is an obstruction if this cost, summed on its arrows,
    exceeds one period per descent. Equal projections are allowed. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] [LinearOrder α] (q m : ℕ),
    2 ≤ q → 0 < m → 784 * q^2 ≤ 123 * m^2 → 10 ≤ Fintype.card α →
    128 * (Fintype.card α - 1)^2 * q^10 ≤ m^10 →
    m^10 < 128 * (Fintype.card α)^2 * q^10 →
    ∀ p : α → Fin 4 → ℤ, (∀ i a, 0 ≤ p i a ∧ p i a < m) →
    let arc := fun i j : α => univ.filter (fun x => if j < i then i ≤ x ∨ x ≤ j else i ≤ x ∧ x ≤ j)
    let cost := fun i j : α => if i = j then 0 else sInf {h : ℕ |
      (∀ k : Fin 4 → Fin 3, 4 * (q : ℤ)^2 ≤ (h : ℤ)^2 +
        ∑ a, (p i a - p j a + (m : ℤ) * ((k a : ℤ) - 1))^2) ∧
      (arc i j).card * (4 * q^2 - h^2)^2 ≤ 2 * m^4}
    ∃ σ : Equiv.Perm α, m * (univ.filter fun i => σ i < i).card < ∑ i, cost i (σ i)

lemma square_by_levels (N : ℕ) (x : ℤ) (hx : 0 ≤ x) (hxN : x ≤ N) :
    (∑ t ∈ range N, max (2*x - (2*(t : ℤ)+1)) 0) = x^2 := by
  induction N with
  | zero =>
    have : x = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_or_gt x (n : ℤ) with h|h
    · rw [ih h, max_eq_right (by omega : 2*x - (2*(n : ℤ)+1) ≤ 0), add_zero]
    have e : x = n+1 := by omega
    subst x
    have he : (∑ t ∈ range n, max (2*((n : ℤ)+1) - (2*(t : ℤ)+1)) 0) =
        (∑ t ∈ range n, (2*((n : ℤ)+1) - (2*(t : ℤ)+1))) := by
      apply sum_congr rfl
      intro t ht
      simp only [mem_range] at ht
      omega
    rw [he, max_eq_left (by omega : 0 ≤ 2*((n : ℤ)+1) - (2*(n : ℤ)+1))]
    have es : 2 * (∑ t ∈ range n, (t : ℤ)) = n*((n : ℤ)-1) := by
      clear he h ih hx hxN
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        push_cast
        linarith
    rw [sum_sub_distrib, sum_add_distrib, sum_const, ← mul_sum, es]
    simp only [sum_const, card_range, nsmul_eq_mul]
    ring

/-- Testing positive parts proves a sum of squares bound without sorting. -/
lemma four_term_bound {ι : Type} [Fintype ι] (d : ι → ℤ) (m a b : ℤ)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ m)
    (hfull : 2 * (∑ i, d i) ≤ 4*m+a+b)
    (htriple : ∀ S : Finset ι, S.card = 3 → 2 * (∑ i ∈ S, d i) ≤ 4*m+a) :
    4 * (∑ i, (d i)^2) ≤ 8*m^2 + a^2 + b^2 := by
  classical
  have lev (u : ℤ) (hu : 0 ≤ u) :
      (∑ i, max (2*(2*d i)-u) 0) ≤
        2*max (2*(2*m)-u) 0 + max (2*a-u) 0 + max (2*b-u) 0 := by
    let S := univ.filter fun i => 0 < 2*(2*d i)-u
    have eq : (∑ i, max (2*(2*d i)-u) 0) =
        4*(∑ i ∈ S, d i) - S.card*u := by
      have e : (∑ i, max (2*(2*d i)-u) 0) = ∑ i ∈ S, (2*(2*d i)-u) := by
        dsimp [S]
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        split_ifs <;> omega
      rw [e, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    rw [eq]
    rcases lt_trichotomy S.card 3 with h|h|h
    · have he : (∑ i ∈ S, d i) ≤ S.card*m := by
        simpa using sum_le_sum (s := S) (fun i _ => (hd i).2)
      have h1 : (S.card : ℤ)*(4*m-u) ≤ 2*max (2*(2*m)-u) 0 := by
        apply le_trans (mul_le_mul_of_nonneg_left (show 4*m-u ≤ max (2*(2*m)-u) 0 by omega)
          (Int.natCast_nonneg S.card))
        exact mul_le_mul_of_nonneg_right (by omega) (le_max_right _ _)
      linarith [le_max_right (2*a-u) 0, le_max_right (2*b-u) 0]
    · have he := htriple S h
      rw [h]
      push_cast
      omega
    · have he : (∑ i ∈ S, d i) ≤ ∑ i, d i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => (hd i).1)
      have h1 : 4*u ≤ (S.card : ℤ)*u := mul_le_mul_of_nonneg_right (by omega) hu
      linarith [le_max_left (2*(2*m)-u) 0, le_max_left (2*a-u) 0, le_max_left (2*b-u) 0]
  let N := (2*m+a+b).toNat
  have hN : (N : ℤ) = 2*m+a+b := Int.toNat_of_nonneg (by omega)
  have h := sum_le_sum (s := range N) (fun t _ => lev (2*(t : ℤ)+1) (by omega))
  rw [sum_comm, sum_add_distrib, sum_add_distrib, ← mul_sum] at h
  have he (i : ι) : (∑ t ∈ range N, max (2*(2*d i)-(2*(t : ℤ)+1)) 0) = 4*(d i)^2 := by
    rw [square_by_levels N _ (by have := hd i; omega) (by have := hd i; omega)]
    ring
  simp_rw [he] at h
  rw [← mul_sum, square_by_levels N (2*m) (by omega) (by omega),
      square_by_levels N a ha (by omega), square_by_levels N b hb (by omega)] at h
  linarith only [h]

/- Each half-circle cut is a binary word. As the cut moves through m positions,
   the number of disagreements equals twice the shortest circular distance.
   The factor of two keeps the construction integral even for odd periods. -/
lemma step_weight (a : ℤ) (m : ℕ) (ha : 0 ≤ a) (ham : a ≤ m) :
    (∑ t ∈ range m, if (t : ℤ) < a then (1 : ℤ) else 0) = a := by
  rw [sum_boole]
  have e : (range m).filter (fun t : ℕ => (t : ℤ) < a) = range a.toNat := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  rw [e, card_range, Int.toNat_of_nonneg ha]

lemma step_distance (a b : ℤ) (m : ℕ) (ha : 0 ≤ a) (ham : a ≤ m)
    (hb : 0 ≤ b) (hbm : b ≤ m) :
    (∑ t ∈ range m, ((if (t : ℤ) < a then (1 : ℤ) else 0) -
      (if (t : ℤ) < b then (1 : ℤ) else 0)) ^ 2) = |a - b| := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ = ∑ t ∈ range m, ((if (t : ℤ) < a then (1 : ℤ) else 0) -
            (if (t : ℤ) < b then (1 : ℤ) else 0)) := by
              apply sum_congr rfl
              intro t _
              split_ifs <;> norm_num
              omega
      _ = _ := by rw [sum_sub_distrib, step_weight a m ha ham, step_weight b m hb hbm]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      _ = ∑ t ∈ range m, ((if (t : ℤ) < b then (1 : ℤ) else 0) -
            (if (t : ℤ) < a then (1 : ℤ) else 0)) := by
              apply sum_congr rfl
              intro t _
              split_ifs <;> norm_num
              omega
      _ = _ := by rw [sum_sub_distrib, step_weight b m hb hbm, step_weight a m ha ham]

set_option maxHeartbeats 800000 in
lemma circle_cuts (m : ℕ) (hm : 0 < m) :
    ∃ b : ℕ → ℤ → ℤ, (∀ t x, b t x = 0 ∨ b t x = 1) ∧
      ∀ x y, ∃ k : ℤ, (∑ t ∈ range m, (b t x - b t y)^2)^2 =
        4 * (x - y + (m : ℤ) * k)^2 := by
  have hp : (0 : ℤ) < m := by omega
  let r := fun x : ℤ => x % (m : ℤ)
  let a := fun x : ℤ => if 2 * r x < m then 2 * r x else 2 * r x - m
  let w := fun (t : ℕ) (x : ℤ) => if (t : ℤ) < a x then (1 : ℤ) else 0
  let b := fun (t : ℕ) (x : ℤ) => if 2 * r x < m then w t x else 1 - w t x
  have bounds (x : ℤ) : 0 ≤ a x ∧ a x ≤ m := by
    have hl : 0 ≤ r x := Int.emod_nonneg x hp.ne'
    have hu : r x < m := Int.emod_lt_of_pos x hp
    dsimp [a]
    split <;> omega
  refine ⟨b, ?_, ?_⟩
  · intro t x
    dsimp [b,w]
    split_ifs <;> simp
  intro x y
  have hw := step_distance (a x) (a y) m (bounds x).1 (bounds x).2 (bounds y).1 (bounds y).2
  change (∑ t ∈ range m, (w t x - w t y)^2) = |a x - a y| at hw
  have hs : (∑ t ∈ range m, (b t x - b t y)^2) =
      if (2 * r x < m ↔ 2 * r y < m) then |a x - a y| else m - |a x - a y| := by
    rw [← hw]
    by_cases hx : 2 * r x < m <;> by_cases hy : 2 * r y < m <;>
      simp only [b, hx, hy, if_true, if_false, iff_true, iff_false, not_true_eq_false]
    all_goals
      first
      | apply sum_congr rfl; intro t _; ring
      | skip
    all_goals
      have e : (m : ℤ) = ∑ _t ∈ range m, (1 : ℤ) := by simp
      conv_rhs => lhs; rw [e]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro t _
      dsimp [w]
      split_ifs <;> norm_num
  let k := y / (m : ℤ) - x / (m : ℤ)
  have ek : x - y + (m : ℤ) * k = r x - r y := by
    dsimp [k,r]
    linarith [Int.emod_add_mul_ediv x (m : ℤ), Int.emod_add_mul_ediv y (m : ℤ)]
  rw [hs]
  by_cases h : 2 * r x < m ↔ 2 * r y < m
  · refine ⟨k, ?_⟩
    rw [if_pos h, ek, sq_abs]
    have e : a x - a y = 2 * (r x - r y) := by
      dsimp [a]
      split_ifs <;> omega
    rw [e]
    ring
  · rw [if_neg h]
    have alternatives :
        (m : ℤ) - |a x - a y| = 2 * (r x - r y) ∨
        (m : ℤ) - |a x - a y| = -(2 * (r x - r y)) ∨
        (m : ℤ) - |a x - a y| = 2 * (r x - r y + m) ∨
        (m : ℤ) - |a x - a y| = -(2 * (r x - r y - m)) := by
      rcases le_total (a x) (a y) with hxy | hxy
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        dsimp [a] at hxy ⊢
        split_ifs at hxy ⊢ <;> omega
      · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
        dsimp [a] at hxy ⊢
        split_ifs at hxy ⊢ <;> omega
    rcases alternatives with h1 | h1 | h1 | h1
    · exact ⟨k, by rw [h1, ek]; ring⟩
    · exact ⟨k, by rw [h1, ek]; ring⟩
    · refine ⟨k+1, ?_⟩
      rw [h1, ← ek]; ring
    · refine ⟨k-1, ?_⟩
      rw [h1, ← ek]; ring

/- Appending the parity bit makes every Hamming distance even. The proof
   uses the integer identity for the number of bits gained and lost. -/
lemma parity_distance {ι : Type} [Fintype ι] (u v : ι → ℤ)
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hv : ∀ i, v i = 0 ∨ v i = 1) :
    let h := ∑ i, (u i - v i)^2
    let p := ((∑ i, u i) % 2 - (∑ i, v i) % 2)^2
    h = 0 ∨ (1 ≤ h ∧ 2 ≤ h + p ∧ h ≤ 2) ∨ 4 ≤ h + p := by
  have e : (∑ i, (u i - v i)^2) =
      (∑ i, u i) + (∑ i, v i) - 2 * ∑ i, u i * v i := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases hu i with ha|ha <;> rcases hv i with hb|hb <;> norm_num [ha,hb]
  have hn : 0 ≤ ∑ i, (u i - v i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hp : (∑ i, u i) % 2 = 0 ∨ (∑ i, u i) % 2 = 1 := by omega
  have hq : (∑ i, v i) % 2 = 0 ∨ (∑ i, v i) % 2 = 1 := by omega
  dsimp only
  rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    rw [hp, hq] <;> norm_num <;> omega

lemma parity_triple {ι : Type} [Fintype ι] (u v : ι → ℤ)
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hv : ∀ i, v i = 0 ∨ v i = 1)
    (S : Finset ι) (hS : S.card = 3) :
    2 * (∑ i ∈ S, (u i-v i)^2) ≤ 2 + (∑ i, (u i-v i)^2) +
      ((∑ i, u i) % 2 - (∑ i, v i) % 2)^2 := by
  have h1 : (∑ i ∈ S, (u i-v i)^2) ≤ ∑ i, (u i-v i)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _)
  have h2 : (∑ i ∈ S, (u i-v i)^2) ≤ 3 := by
    calc
      _ ≤ ∑ _i ∈ S, (1 : ℤ) := by
        apply sum_le_sum
        intro i _
        rcases hu i with h|h <;> rcases hv i with k|k <;> norm_num [h,k]
      _ = 3 := by simp [hS]
  have h3 := sq_nonneg ((∑ i, u i) % 2 - (∑ i, v i) % 2)
  have h4 := parity_distance u v hu hv
  dsimp only at h4
  omega

/-- A weighted Hamming score bounds the sum of squared distances. -/
lemma parity_sharp {ι : Type} [Fintype ι] (m : ℕ) (u v : ℕ → ι → ℤ)
    (hu : ∀ t i, u t i = 0 ∨ u t i = 1) (hv : ∀ t i, v t i = 0 ∨ v t i = 1) :
    let d := fun i => ∑ t ∈ range m, (u t i - v t i)^2
    let p := ∑ t ∈ range m, ((∑ i, u t i) % 2 - (∑ i, v t i) % 2)^2
    49 * (∑ i, (d i)^2) ≤ 98 * (m : ℤ)^2 +
      (max (5 * (∑ i, d i) + 2*p - 10 * (m : ℤ)) 0)^2 := by
  intro d p
  have hp : 0 ≤ p := sum_nonneg (fun _ _ => sq_nonneg _)
  have hm : 0 ≤ (m : ℤ) := by omega
  have hd (i : ι) : 0 ≤ d i ∧ d i ≤ m := by
    refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
    calc
      _ ≤ ∑ _t ∈ range m, (1 : ℤ) := by
        refine sum_le_sum fun t _ => ?_
        rcases hu t i with h|h <;> rcases hv t i with k|k <;> norm_num [h,k]
      _ = _ := by simp
  let s := max ((∑ i, d i) - 2 * (m : ℤ)) 0
  let e := min s p
  have hs : 0 ≤ s := le_max_right _ _
  have he : 0 ≤ e := le_min hs hp
  have hes : e ≤ s := min_le_left _ _
  have hse : 5*s+2*e ≤ max (5*(∑ i, d i)+2*p-10*(m : ℤ)) 0 := by
    dsimp only [e,s]
    omega
  have ht (S : Finset ι) (hS : S.card = 3) :
      2 * (∑ i ∈ S, d i) ≤ 4*(m : ℤ)+(s+e) := by
    have hsub : (∑ i ∈ S, d i) ≤ ∑ i, d i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => (hd i).1)
    have hcut := sum_le_sum (s := range m) (fun t _ =>
      parity_triple (u t) (v t) (hu t) (hv t) S hS)
    rw [← mul_sum, sum_comm, sum_add_distrib, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, sum_comm (s := range m) (t := univ)] at hcut
    change 2 * (∑ i ∈ S, d i) ≤ (m : ℤ)*2 + (∑ i, d i) + p at hcut
    dsimp only [e,s]
    omega
  have hf : 2 * (∑ i, d i) ≤ 4*(m : ℤ)+(s+e)+(s-e) := by dsimp only [s]; omega
  have hq := four_term_bound d m (s+e) (s-e) hm (by omega) (by omega) hd hf ht
  have hx : 49*(s^2+e^2) ≤ 2*(5*s+2*e)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hes) (show 0 ≤ s+41*e by omega)]
  have hy := pow_le_pow_left₀ (by omega : 0 ≤ 5*s+2*e) hse 2
  linarith only [hq,hx,hy]

lemma binary_budget {α : Type} (F : Finset α) (b : α → ℤ)
    (hb : ∀ x, b x = 0 ∨ b x = 1) :
    (∑ x ∈ F, ∑ y ∈ F, (b x - b y)^2) ≤ (F.card : ℤ)^2 / 2 := by
  have e (x y : α) : (b x - b y)^2 = b x + b y - 2 * b x * b y := by
    rcases hb x with h|h <;> rcases hb y with k|k <;> norm_num [h,k]
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  have h := sq_nonneg ((F.card : ℤ) - 2 * ∑ x ∈ F, b x)
  rw [Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)]
  nlinarith

lemma cut_budget {α : Type} (F : Finset α) (m : ℕ) (b : ℕ → α → ℤ)
    (hb : ∀ t x, b t x = 0 ∨ b t x = 1) :
    (∑ x ∈ F, ∑ y ∈ F, ∑ t ∈ range m, (b t x - b t y)^2) ≤
      (m : ℤ) * ((F.card : ℤ)^2 / 2) := by
  calc
    _ = ∑ t ∈ range m, ∑ x ∈ F, ∑ y ∈ F, (b t x - b t y)^2 := by
      conv_lhs => arg 2; ext x; rw [sum_comm]
      rw [sum_comm]
    _ ≤ ∑ _t ∈ range m, (F.card : ℤ)^2 / 2 :=
      sum_le_sum fun t _ => binary_budget F (b t) (hb t)
    _ = _ := by simp

lemma off_diag {α : Type} [DecidableEq α] (F : Finset α) (c : ℤ)
    (g : α → α → ℤ) (h : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → c ≤ g x y)
    (h0 : ∀ x, 0 ≤ g x x) :
    (F.card : ℤ) * ((F.card : ℤ) - 1) * c ≤ ∑ x ∈ F, ∑ y ∈ F, g x y := by
  have row (x : α) (hx : x ∈ F) : ((F.card : ℤ)-1) * c ≤ ∑ y ∈ F, g x y := by
    calc
      _ = ∑ y ∈ F, (c - if y = x then c else 0) := by
        rw [sum_sub_distrib, sum_const, sum_ite_eq', if_pos hx, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun y hy => ?_
        by_cases he : y = x
        · simpa only [he,if_true,sub_self] using h0 x
        · rw [if_neg he, sub_zero]
          exact h x hx y hy (Ne.symm he)
  simpa only [sum_const,nsmul_eq_mul, mul_assoc] using sum_le_sum (s := F) row

/- Plotkin counting produces one pair whose weighted Hamming score is
    at most the average. The parameters A/B allow exact rational bounds. -/
set_option maxHeartbeats 600000 in
lemma plotkin (q m : ℕ) (hm : 0 < m) (F : Finset (Fin 5 → ℤ))
    (hs : ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 5 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ)^2 ≤ ∑ i, (x i - y i + (m : ℤ)*k i)^2)
    (hN : 2 ≤ F.card) (A B : ℤ) (ha : 0 ≤ A) (hb₀ : 0 < B)
    (hAB : 27 * B * ((F.card : ℤ)^2/2) ≤
      F.card * ((F.card : ℤ)-1) * (10*B+A)) :
    784 * B^2 * (q : ℤ)^2 ≤ (98*B^2+A^2) * (m : ℤ)^2 := by
  obtain ⟨b,hb,hb'⟩ := circle_cuts m hm
  let c := fun (t : ℕ) (x : Fin 5 → ℤ) => (∑ i, b t (x i)) % 2
  have hc (t : ℕ) (x : Fin 5 → ℤ) : c t x = 0 ∨ c t x = 1 := by dsimp [c]; omega
  let d := fun (i : Fin 5) (x y : Fin 5 → ℤ) => ∑ t ∈ range m, (b t (x i) - b t (y i))^2
  let p := fun x y => ∑ t ∈ range m, (c t x - c t y)^2
  let score := fun x y => 5*(∑ i, d i x y) + 2*p x y
  let cap := (m : ℤ) * ((F.card : ℤ)^2 / 2)
  have hp : (∑ x ∈ F, ∑ y ∈ F, p x y) ≤ cap := cut_budget F m c hc
  have hd : (∑ x ∈ F, ∑ y ∈ F, ∑ i, d i x y) ≤ 5 * cap := by
    conv_lhs => arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    have hi (i : Fin 5) : (∑ x ∈ F, ∑ y ∈ F, d i x y) ≤ cap :=
      cut_budget F m (fun t x => b t (x i)) (fun t x => hb t (x i))
    simpa using sum_le_sum (s := univ) (fun i _ => hi i)
  have hex : ∃ x ∈ F, ∃ y ∈ F, x ≠ y ∧ B * score x y ≤ (10*B+A)*m := by
    by_contra! h
    have h0 (x : Fin 5 → ℤ) : 0 ≤ B * score x x := by simp [score,p,d]
    have hlo := off_diag F ((10*B+A)*m + 1) (fun x y => B * score x y)
      (fun x hx y hy hxy => by have := h x hx y hy hxy; omega) h0
    simp only [score, ← mul_sum, sum_add_distrib] at hlo
    have hhi := mul_le_mul_of_nonneg_left (show
        5*(∑ x ∈ F, ∑ y ∈ F, ∑ i, d i x y) + 2*(∑ x ∈ F, ∑ y ∈ F, p x y) ≤
        27*cap by linarith only [hd,hp]) hb₀.le
    have hpos : 0 < (F.card : ℤ)*((F.card : ℤ)-1) := mul_pos (by omega) (by omega)
    dsimp only [cap] at hhi
    linarith only [hlo,hhi,hpos,mul_le_mul_of_nonneg_right hAB (Int.natCast_nonneg m)]
  obtain ⟨x,hx,y,hy,hxy,hsc⟩ := hex
  have h (i : Fin 5) : ∃ k : ℤ, (d i x y)^2 = 4 * (x i - y i + (m : ℤ)*k)^2 :=
    hb' (x i) (y i)
  choose k hk using h
  have hq : 16 * (q : ℤ)^2 ≤ ∑ i, (d i x y)^2 := by
    simp_rw [hk]
    rw [← mul_sum]
    linarith only [hs x hx y hy k (Or.inl hxy)]
  have hsharp : 49*(∑ i, (d i x y)^2) ≤ 98*(m : ℤ)^2 +
      (max (score x y - 10*m) 0)^2 :=
    parity_sharp m (fun t i => b t (x i)) (fun t i => b t (y i))
      (fun t i => hb t (x i)) (fun t i => hb t (y i))
  have hu : B * max (score x y - 10*m) 0 ≤ A*m := by
    rw [mul_max_of_nonneg _ _ hb₀.le, mul_zero]
    exact max_le (by linarith only [hsc]) (mul_nonneg ha (Int.natCast_nonneg _))
  have hsq := pow_le_pow_left₀ (mul_nonneg hb₀.le (le_max_right _ _)) hu 2
  linarith only [hsq, mul_le_mul_of_nonneg_left hq (sq_nonneg B),
    mul_le_mul_of_nonneg_left hsharp (sq_nonneg B)]

lemma subset_bound (q m n : ℕ) (hm : 0 < m) (F : Finset (Fin 5 → ℤ))
    (hs : ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 5 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ)^2 ≤ ∑ i, (x i - y i + (m : ℤ)*k i)^2)
    (hn : n ≤ F.card) (hn' : 2 ≤ n) (A B : ℤ) (ha : 0 ≤ A) (hb : 0 < B)
    (hAB : 27 * B * ((n : ℤ)^2/2) ≤ n * ((n : ℤ)-1) * (10*B+A)) :
    784 * B^2 * (q : ℤ)^2 ≤ (98*B^2+A^2) * (m : ℤ)^2 := by
  obtain ⟨G,hG,hcard⟩ := exists_subset_card_eq hn
  exact plotkin q m hm G (fun x hx y hy => hs x (hG hx) y (hG hy))
    (by omega) A B ha hb (by rwa [hcard])

lemma from_ratio (n m q a b : ℕ) (hb : 0 < b)
    (h : a * q^2 ≤ b * m^2) (hc : 128 * n^2 * b^5 ≤ a^5) :
    128 * n^2 * q^10 ≤ m^10 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b^5 by positivity)
  calc
    _ = 128 * n^2 * b^5 * q^10 := by ring
    _ ≤ a^5 * q^10 := Nat.mul_le_mul_right _ hc
    _ = (a * q^2)^5 := by ring
    _ ≤ (b * m^2)^5 := Nat.pow_le_pow_left h 5
    _ = _ := by ring

lemma period_lower (q m : ℕ) (F : Finset (Fin 5 → ℤ)) (hne : F.Nonempty)
    (hs : ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 5 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ)^2 ≤ ∑ i, (x i - y i + (m : ℤ) * k i)^2) :
    4 * q^2 ≤ m^2 := by
  obtain ⟨x,hx⟩ := hne
  let k : Fin 5 → ℤ := fun i => if i = 0 then 1 else 0
  have hk : k ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [k] at this
  have h := hs x hx x hx k (Or.inr hk)
  simp [k] at h
  exact_mod_cast h

/-- Up to nine orbits the desired five-dimensional bound holds for every
    radius and every positive period, including all odd periods. -/
lemma nine_orbits (q m : ℕ) (hm : 0 < m) (F : Finset (Fin 5 → ℤ))
    (hs : ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 5 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ)^2 ≤ ∑ i, (x i - y i + (m : ℤ) * k i)^2)
    (hn : F.card ≤ 9) : 128 * F.card^2 * q^10 ≤ m^10 := by
  rcases F.eq_empty_or_nonempty with h|hne
  · simp [h]
  have bound (n a b : ℕ) (hN : F.card ≤ n) (hb : 0 < b)
      (hab : a * (q : ℤ)^2 ≤ b * (m : ℤ)^2) (hc : 128 * n^2 * b^5 ≤ a^5) :
      128 * F.card^2 * q^10 ≤ m^10 := by
    apply from_ratio _ _ _ a b hb (by exact_mod_cast hab)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2))).trans hc
  by_cases h2 : F.card ≤ 2
  · apply bound 2 4 1 h2 (by decide) _ (by decide)
    simpa using (show 4 * (q : ℤ)^2 ≤ (m : ℤ)^2 by exact_mod_cast period_lower q m F hne hs)
  by_cases h4 : F.card ≤ 4
  · apply bound 4 784 162 h4 (by decide) _ (by decide)
    have h := subset_bound q m 3 hm F hs (by omega) (by decide) 8 1 (by decide) (by decide) (by decide)
    norm_num at h ⊢
    exact h
  by_cases h6 : F.card ≤ 6
  · apply bound 6 19600 3411 h6 (by decide) _ (by decide)
    have h := subset_bound q m 5 hm F hs (by omega) (by decide) 31 5 (by decide) (by decide) (by decide)
    norm_num at h ⊢
    exact h
  by_cases h8 : F.card ≤ 8
  · apply bound 8 38416 6246 h8 (by decide) _ (by decide)
    have h := subset_bound q m 7 hm F hs (by omega) (by decide) 38 7 (by decide) (by decide) (by decide)
    norm_num at h ⊢
    exact h
  apply bound 9 784 123 hn (by decide) _ (by decide)
  have h := subset_bound q m 9 hm F hs (by omega) (by decide) 5 1 (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Uniformly exclude shorter periods once there are at least nine points. -/
lemma period_for_nine (q m : ℕ) (hm : 0 < m) (F : Finset (Fin 5 → ℤ))
    (hs : ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 5 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ)^2 ≤ ∑ i, (x i - y i + (m : ℤ)*k i)^2)
    (hN : 9 ≤ F.card) : 784 * q^2 ≤ 123 * m^2 := by
  have h := subset_bound q m 9 hm F hs hN (by decide) 5 1 (by decide) (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

lemma cancel_boundary (D m B : ℕ)
    (h : ∀ N : ℕ, D * N^4 ≤ 2 * (m*N + B)^4) : D ≤ 2 * m^4 := by
  by_contra! hg
  let N := 2 * (m+B)^4 + 1
  have hn : 1 ≤ N := by dsimp [N]; omega
  have hc : 2 * (m+B)^4 < N := Nat.lt_succ_self _
  have h0 : 0 < N := hn
  have h1 : N ≤ N^3 := by simpa using Nat.pow_le_pow_right h0 (show 1 ≤ 3 by decide)
  have h2 : N^2 ≤ N^3 := Nat.pow_le_pow_right h0 (by decide)
  have h3 : 1 ≤ N^3 := hn.trans h1
  have e : 2 * (m*N + B)^4 ≤ 2 * m^4 * N^4 + 2 * (m+B)^4 * N^3 := by
    linarith only [Nat.mul_le_mul_left (8*m*B^3) h1,
      Nat.mul_le_mul_left (12*m^2*B^2) h2, Nat.mul_le_mul_left (2*B^4) h3,
      Nat.zero_le (2*m^4*N^3)]
  have h4 := Nat.mul_lt_mul_of_pos_right hc (show 0 < N^3 by positivity)
  linarith only [e,h4,h N,Nat.mul_le_mul_right (N^4) (show 2*m^4+1 ≤ D from hg)]

/-- Replicate in all four directions before applying the box estimate.
    This counts lifts, even when many project to nearby residues. -/
lemma four_torus (hbox : H1) {α : Type} (T : Finset α) (p : α → Fin 4 → ℤ)
    (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (hp : ∀ i a, 0 ≤ p i a ∧ p i a < m)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, ∀ k : Fin 4 → ℤ, (i ≠ j ∨ k ≠ 0) →
      (s : ℤ) ≤ ∑ a, (p i a - p j a + (m : ℤ) * k a)^2) :
    T.card * s^2 ≤ 2 * m^4 := by
  classical
  obtain ⟨B,hB⟩ := hbox s hs
  apply cancel_boundary _ _ B
  intro N
  let U := T ×ˢ (univ : Finset (Fin 4 → Fin N))
  let f := fun (x : α × (Fin 4 → Fin N)) (a : Fin 4) => p x.1 a + (m : ℤ) * x.2 a
  have hdist (x) (hx : x ∈ U) (y) (hy : y ∈ U) (hne : x ≠ y) :
      (s : ℤ) ≤ ∑ a, (f x a - f y a)^2 := by
    let k := fun a => (x.2 a : ℤ) - (y.2 a : ℤ)
    have hn : x.1 ≠ y.1 ∨ k ≠ 0 := by
      by_contra! h
      apply hne
      refine Prod.ext h.1 (funext fun a => Fin.ext ?_)
      have h0 := congrFun h.2 a
      change (x.2 a : ℤ) - (y.2 a : ℤ) = 0 at h0
      omega
    apply le_of_le_of_eq (hsep x.1 (mem_product.mp hx).1 y.1 (mem_product.mp hy).1 k hn)
    apply sum_congr rfl
    intro a _
    dsimp [f,k]
    ring
  have hinj : Set.InjOn f (↑U : Set _) := by
    intro x hx y hy he
    by_contra hn
    have h := hdist x hx y hy hn
    simp [he] at h
    omega
  have hb (z) (hz : z ∈ U.image f) (a) : 0 ≤ z a ∧ z a ≤ (↑(m*N : ℕ) : ℤ) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨h0,h1⟩ := hp x.1 a
    have h2 : (x.2 a : ℤ) + 1 ≤ N := by omega
    dsimp only [f]
    push_cast
    exact ⟨add_nonneg h0 (by positivity), by
      linarith only [h1, mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg m)]⟩
  have hh := hB (m*N) (U.image f) hb (by
    intro u hu v hv hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact hdist x hx y hy (fun e => hne (congrArg f e)))
  rw [card_image_of_injOn hinj] at hh
  have hU : U.card = T.card * N^4 := by simp [U]
  rw [hU] at hh
  convert hh using 1
  ring

/-- Unwrap a forward arc at its initial point. Points at the same height
    can be placed in either order. -/
lemma unwrap_arc {α : Type} [LinearOrder α] [Fintype α]
    (m : ℕ) (z : α → ℤ) (hz : ∀ x, 0 ≤ z x ∧ z x < m) (hmono : Monotone z)
    (i j : α) :
    let T := univ.filter (fun x => if j < i then i ≤ x ∨ x ≤ j else i ≤ x ∧ x ≤ j)
    let d := z j - z i + if j < i then (m : ℤ) else 0
    0 ≤ d ∧ i ∈ T ∧ j ∈ T ∧ ∀ u ∈ T, ∀ v ∈ T, ∃ l : ℤ,
      (z u - z v + (m : ℤ)*l)^2 ≤ d^2 := by
  intro T d
  let b := fun u => if u < i then (1 : ℤ) else 0
  have hT : i ∈ T ∧ j ∈ T := by
    dsimp only [T]
    by_cases h : j < i
    · simp [h]
    · simp [h,le_of_not_gt h]
  have h (u : α) (hu : u ∈ T) :
      z i ≤ z u + (m : ℤ) * b u ∧ z u + (m : ℤ) * b u ≤ z i + d := by
    obtain ⟨hu0,hu1⟩ := hz u
    obtain ⟨hi0,hi1⟩ := hz i
    obtain ⟨hj0,hj1⟩ := hz j
    by_cases hji : j < i
    · have hu : i ≤ u ∨ u ≤ j := by simpa [T,hji] using hu
      dsimp only [b,d]
      rw [if_pos hji]
      rcases hu with hiu | huj
      · rw [if_neg (not_lt.mpr hiu),mul_zero]
        constructor <;> linarith [hmono hiu]
      · rw [if_pos (lt_of_le_of_lt huj hji),mul_one]
        constructor <;> linarith [hmono huj]
    · obtain ⟨h1,h2⟩ : i ≤ u ∧ u ≤ j := by simpa [T,hji] using hu
      dsimp only [b,d]
      rw [if_neg hji, if_neg (not_lt.mpr h1),mul_zero]
      constructor <;> linarith [hmono h1,hmono h2]
  refine ⟨by linarith [(h i hT.1).1,(h i hT.1).2],hT.1,hT.2,?_⟩
  intro u hu v hv
  refine ⟨b u - b v, ?_⟩
  have hl : 0 ≤ d + (z u - z v + (m : ℤ) * (b u - b v)) := by
    linarith only [(h u hu).1,(h v hv).2]
  have hr : 0 ≤ d - (z u - z v + (m : ℤ) * (b u - b v)) := by
    linarith only [(h u hu).2,(h v hv).1]
  linarith only [mul_nonneg hl hr]

/-- The actual fifth-coordinate gaps give a potential. Subtracting the
    potential at the two ends of each arrow cancels over a permutation. -/
lemma no_overrun {α : Type} [Fintype α] [LinearOrder α] (m : ℕ)
    (z : α → ℤ) (cost : α → α → ℕ)
    (h : ∀ i j, (cost i j : ℤ) ≤ z j - z i + if j < i then (m : ℤ) else 0)
    (σ : Equiv.Perm α) : (∑ i, cost i (σ i)) ≤ m * (univ.filter fun i => σ i < i).card := by
  have aux := sum_le_sum (s := univ) (fun i _ => h i (σ i))
  have e : (∑ i, if σ i < i then (m : ℤ) else 0) =
      (m : ℤ) * (univ.filter fun i => σ i < i).card := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [sum_add_distrib, sum_sub_distrib, Equiv.sum_comp σ z, sub_self, zero_add, e] at aux
  exact_mod_cast aux

set_option maxHeartbeats 800000 in
lemma obstruction (hb : H1) (hw : H2) {α : Type} [Fintype α] [LinearOrder α]
    (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m)
    (hr : 784 * q^2 ≤ 123 * m^2) (hn : 10 ≤ Fintype.card α)
    (hprev : 128 * (Fintype.card α - 1)^2 * q^10 ≤ m^10)
    (hbad : m^10 < 128 * (Fintype.card α)^2 * q^10)
    (p : α → Fin 4 → ℤ) (hp : ∀ i a, 0 ≤ p i a ∧ p i a < m)
    (z : α → ℤ) (hz : ∀ x, 0 ≤ z x ∧ z x < m) (hmono : Monotone z)
    (hs : ∀ i j, ∀ k : Fin 4 → ℤ, ∀ l : ℤ, i ≠ j ∨ k ≠ 0 →
      4 * (q : ℤ)^2 ≤ (z i - z j + (m : ℤ)*l)^2 +
        ∑ a, (p i a - p j a + (m : ℤ)*k a)^2) : False := by
  let arc := fun i j : α => univ.filter (fun x => if j < i then i ≤ x ∨ x ≤ j else i ≤ x ∧ x ≤ j)
  let cost := fun i j : α => if i = j then 0 else sInf {h : ℕ |
    (∀ k : Fin 4 → Fin 3, 4 * (q : ℤ)^2 ≤ (h : ℤ)^2 +
      ∑ a, (p i a - p j a + (m : ℤ) * ((k a : ℤ) - 1))^2) ∧
    (arc i j).card * (4 * q^2 - h^2)^2 ≤ 2 * m^4}
  obtain ⟨σ,hσ⟩ := hw α q m hq hm hr hn hprev hbad p hp
  refine not_lt_of_ge (no_overrun m z cost ?_ σ) hσ
  intro i j
  let d := z j - z i + if j < i then (m : ℤ) else 0
  obtain ⟨hd,hi,hj,harc⟩ := unwrap_arc m z hz hmono i j
  change 0 ≤ d at hd
  have hslab (u) (hu : u ∈ arc i j) (v) (hv : v ∈ arc i j)
      (k : Fin 4 → ℤ) (hne : u ≠ v ∨ k ≠ 0) :
      4 * (q : ℤ)^2 ≤ d^2 + ∑ a, (p u a - p v a + (m : ℤ) * k a)^2 := by
    obtain ⟨l,hl⟩ := harc u hu v hv
    exact (hs u v k l hne).trans (add_le_add_left hl _)
  by_cases he : i = j
  · simpa only [cost, if_pos he, Nat.cast_zero] using hd
  dsimp only [cost]
  rw [if_neg he]
  apply (Int.le_toNat hd).mp
  apply Nat.sInf_le
  constructor
  · intro k
    rw [Int.toNat_of_nonneg hd]
    exact hslab i hi j hj (fun a => (k a : ℤ) - 1) (Or.inl he)
  let s := 4*q^2 - d.toNat^2
  change (arc i j).card * s^2 ≤ 2 * m^4
  rcases Nat.eq_zero_or_pos s with h0 | hs'
  · simp [h0]
  apply four_torus hb (arc i j) p m s hm hs' hp
  intro u hu v hv k hne
  have hle : d.toNat^2 ≤ 4*q^2 := by dsimp [s] at hs'; omega
  dsimp only [s]
  rw [Int.natCast_sub hle]
  push_cast
  rw [Int.toNat_of_nonneg hd]
  linarith only [hslab u hu v hv k hne]

/-- Remainders give a presentation in a fundamental cube. The first
    coordinate supplies the cyclic order and the remaining four the labels. -/
lemma ranked_projection (hb : H1) (hw : H2) (q m : ℕ) (hq : 2 ≤ q)
    (hm : 0 < m) (F : Finset (Fin 5 → ℤ))
    (hs : ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 5 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ)^2 ≤ ∑ i, (x i - y i + (m : ℤ) * k i)^2)
    (hr : 784 * q^2 ≤ 123 * m^2) (hn : 10 ≤ F.card)
    (hprev : 128 * (F.card - 1)^2 * q^10 ≤ m^10)
    (hbad : m^10 < 128 * F.card^2 * q^10) : False := by
  classical
  have hpos : (0 : ℤ) < m := by omega
  let r := fun (x : ↥F) (a : Fin 5) => x.val a % (m : ℤ)
  let b := fun (x : ↥F) (a : Fin 5) => x.val a / (m : ℤ)
  let z := fun x => r x 0
  let p := fun x (a : Fin 4) => r x a.succ
  have hrange (x : ↥F) (a : Fin 5) : 0 ≤ r x a ∧ r x a < m :=
    ⟨Int.emod_nonneg _ hpos.ne',Int.emod_lt_of_pos _ hpos⟩
  let key := fun x : ↥F => toLex (z x, F.equivFin x)
  have hi : Function.Injective key := by
    intro x y h
    exact F.equivFin.injective (congrArg Prod.snd (toLex.injective h))
  let ord : LinearOrder ↥F := LinearOrder.lift' key hi
  refine @obstruction hb hw ↥F _ ord q m hq hm hr (by simpa using hn)
    (by simpa using hprev) (by simpa using hbad) p
    (fun x a => hrange x a.succ) z (fun x => hrange x 0) ?_ ?_
  · intro x y h
    change toLex (z x, F.equivFin x) ≤ toLex (z y, F.equivFin y) at h
    exact (Prod.Lex.toLex_le_toLex.mp h).elim le_of_lt (fun h => le_of_eq h.1)
  intro x y k l hne
  let v : Fin 5 → ℤ := Fin.cases l k
  let w := fun a => v a - b x a + b y a
  have hxy : x.val ≠ y.val ∨ w ≠ 0 := by
    by_cases h : x = y
    · subst y
      right
      intro hw0
      apply hne.resolve_left (not_not.mpr rfl)
      funext a
      have ha := congrFun hw0 a.succ
      simpa [w,v] using ha
    · exact Or.inl (fun he => h (Subtype.ext he))
  have h := hs x x.property y y.property w hxy
  have e (a : Fin 5) : x.val a - y.val a + (m : ℤ) * w a =
      r x a - r y a + (m : ℤ) * v a := by
    dsimp [w,b,r]
    linarith only [Int.emod_add_mul_ediv (x.val a) (m : ℤ),
      Int.emod_add_mul_ediv (y.val a) (m : ℤ)]
  simp_rw [e] at h
  rw [Fin.sum_univ_succ] at h
  simpa only [v,Fin.cases_zero,Fin.cases_succ,z,p] using h

/-- Take a smallest cardinality violating the target for the given period
    and radius. The small cases and short periods were excluded above. -/
theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R1_H2_R1.H1 := by
  intro hb hw q m F hq hm hs
  by_contra! hbad
  have h : ∃ n : ℕ, m^10 < 128 * n^2 * q^10 := ⟨F.card,hbad⟩
  let n := Nat.find h
  have hn : n ≤ F.card := Nat.find_min' h hbad
  have hn' : m^10 < 128 * n^2 * q^10 := Nat.find_spec h
  obtain ⟨G,hG,hcard⟩ := exists_subset_card_eq hn
  have hg : ∀ x ∈ G, ∀ y ∈ G, ∀ k : Fin 5 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ)^2 ≤ ∑ i, (x i - y i + (m : ℤ) * k i)^2 :=
    fun x hx y hy => hs x (hG hx) y (hG hy)
  have hb' : m^10 < 128 * G.card^2 * q^10 := by rwa [hcard]
  have h10 : 10 ≤ G.card := by
    by_contra! hsmall
    exact not_lt_of_ge (nine_orbits q m hm G hg (by omega)) hb'
  apply ranked_projection hb hw q m hq hm G hg (period_for_nine q m hm G hg (by omega)) h10 _ hb'
  rw [hcard]
  exact le_of_not_gt (Nat.find_min h (show n-1 < n by omega))

end OMA.R_wp_sphere_packing_R1_H2_R1_H1_R1
