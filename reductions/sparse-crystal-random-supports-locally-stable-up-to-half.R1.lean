import OMAStatements.S_sparse_crystal_random_supports_locally_stable_up_to_half
import Mathlib

open OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half Filter

-- Source: earlier local reductions/sparse-crystal-random-supports-locally-stable-up-to-half.R1.lean (ZMod formulation).
namespace AnchorCount

/- A support without an anchor contains a reflected pair about every member.
Count these incidences in both orders, then use the result at the square-root
scale and below. The two hypotheses concern the remaining sizes. -/

private lemma triple_size {n : ℕ} [NeZero n] {a b : Fin n} (hc : a + a - b ≠ b) :
    ({a, b, a + a - b} : Finset (Fin n)).card = 3 := by
  have hab : a ≠ b := by
    rintro rfl
    exact hc (by simp)
  have hac : a ≠ a + a - b := by
    intro he
    exact hab (add_left_cancel (sub_eq_iff_eq_add.mp he.symm))
  simp [hab, hac, Ne.symm hc]

/-- A prescribed nontrivial reflected pair and its centre consume three slots. -/
theorem triple_count (n t : ℕ) [NeZero n] (a b : Fin n) (ht : 3 ≤ t) :
    (((Finset.univ : Finset (Fin n)).powersetCard t).filter fun T => a ∈ T ∧ b ∈ T ∧ a + a - b ∈ T ∧ a + a - b ≠ b).card ≤
    (n - 3).choose (t - 3) := by
  by_cases hc : a + a - b = b
  · simp [hc]
  let S : Finset (Fin n) := {a, b, a + a - b}
  have hS : S.card = 3 := triple_size hc
  calc
    _ ≤ (((Finset.univ : Finset (Fin n)).powersetCard t).filter (S ⊆ ·)).card := by
      apply Finset.card_le_card
      intro T hT
      obtain ⟨hf, ha, hb, hd, _⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hf, Finset.insert_subset ha
        (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hd))⟩
    _ = _ := by
      rw [Finset.card_filter_powersetCard_subset S Finset.univ t
        (Finset.subset_univ S) (by omega), Finset.card_univ, hS, Fintype.card_fin]

/-- Every T contributes at least t incidences, one per candidate anchor.
For fixed a and b the upper bound is the number of t-sets containing the triple. -/
theorem double_count (n t : ℕ) [NeZero n] (F : Finset (Finset (Fin n))) (ht : 3 ≤ t)
    (hF : F ⊆ ((Finset.univ : Finset (Fin n)).powersetCard t))
    (hbad : ∀ T ∈ F, ¬ (∃ a ∈ T, ∀ j ∈ T, a + a - j ∈ T → a + a - j = j)) :
    F.card * t ≤ n^2 * (n - 3).choose (t - 3) := by
  let hit (T : Finset (Fin n)) (a b : Fin n) : ℕ :=
    if a ∈ T ∧ b ∈ T ∧ a + a - b ∈ T ∧ a + a - b ≠ b then 1 else 0
  have lower (T : Finset (Fin n)) (hT : T ∈ F) : t ≤ ∑ a, ∑ b, hit T a b := by
    have hcard : T.card = t := (Finset.mem_powersetCard.mp (hF hT)).2
    calc
      t = ∑ _a ∈ T, (1 : ℕ) := by simp [hcard]
      _ ≤ ∑ a ∈ T, ∑ b, hit T a b := by
        refine Finset.sum_le_sum fun a ha => ?_
        have h : ¬ ∀ b ∈ T, a + a - b ∈ T → a + a - b = b :=
          fun h => hbad T hT ⟨a, ha, h⟩
        push Not at h
        obtain ⟨b, hb, hc, hne⟩ := h
        calc
          1 = hit T a b := by simp [hit, ha, hb, hc, hne]
          _ ≤ ∑ j, hit T a j := Finset.single_le_sum (f := hit T a)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      _ ≤ ∑ a, ∑ b, hit T a b := Finset.sum_le_sum_of_subset (Finset.subset_univ T)
  have upper (a b : Fin n) : ∑ T ∈ F, hit T a b ≤ (n - 3).choose (t - 3) := by
    have h := triple_count n t a b ht
    rw [Finset.card_filter] at h
    exact le_trans (Finset.sum_le_sum_of_subset hF) h
  calc
    F.card * t = ∑ _T ∈ F, t := by simp
    _ ≤ ∑ T ∈ F, ∑ a, ∑ b, hit T a b := Finset.sum_le_sum lower
    _ = ∑ a, ∑ b, ∑ T ∈ F, hit T a b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ ≤ ∑ _a : Fin n, ∑ _b : Fin n, (n - 3).choose (t - 3) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => upper a b
    _ = n^2 * (n - 3).choose (t - 3) := by
      simp [pow_two, mul_assoc]

/-- The two orders of choosing a subset and marking three of its elements. -/
private lemma mark_three (N t : ℕ) (ht : 3 ≤ t) :
    N * (N - 1) * (N - 2) * (N - 3).choose (t - 3) =
      N.choose t * t * (t - 1) * (t - 2) := by
  have ordered (m : ℕ) : m * (m - 1) * (m - 2) = Nat.factorial 3 * m.choose 3 := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ m 2,
      Nat.descFactorial_succ m 1, Nat.descFactorial_succ m 0, Nat.descFactorial_zero, Nat.sub_zero]
    ring
  rw [ordered N, mul_assoc, ← Nat.choose_mul ht]
  calc
    _ = N.choose t * (t * (t - 1) * (t - 2)) := by rw [ordered t]; ring
    _ = _ := by ring

private lemma scale_bound (N t k : ℕ) (hN : 4 ≤ N) (hk : 4 * k * t^2 ≤ N) :
    k * N * ((t - 1) * (t - 2)) ≤ (N - 1) * (N - 2) := by
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)
  calc
    _ = 4 * k * ((t - 1) * (t - 2)) * N := by ring
    _ ≤ 4 * k * (t * t) * N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)))
    _ ≤ N * N := Nat.mul_le_mul_right _ (by simpa only [pow_two] using hk)
    _ ≤ (2 * (N - 1)) * (2 * (N - 2)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem estimate : ∀ (N t k f : ℕ), 4 ≤ N → 3 ≤ t → 4 * k * t^2 ≤ N →
  f * t ≤ N^2 * (N - 3).choose (t - 3) → k * f ≤ N.choose t := by
  intro N t k f hN ht hk hf
  have hpos : 0 < t * (N - 1) * (N - 2) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    _ = (f * t) * (k * (N - 1) * (N - 2)) := by ring
    _ ≤ (N^2 * (N - 3).choose (t - 3)) * (k * (N - 1) * (N - 2)) := Nat.mul_le_mul_right _ hf
    _ = k * N * (N * (N - 1) * (N - 2) * (N - 3).choose (t - 3)) := by ring
    _ = k * N * ((t - 1) * (t - 2)) * (N.choose t * t) := by
      rw [mark_three N t ht]
      ring
    _ ≤ (N - 1) * (N - 2) * (N.choose t * t) := Nat.mul_le_mul_right _ (scale_bound N t k hN hk)
    _ = _ := by ring

theorem small : ∀ (n : ℕ) [NeZero n] (T : Finset (Fin n)), 1 ≤ T.card → T.card ≤ 2 → (∃ a ∈ T, ∀ j ∈ T, a + a - j ∈ T → a + a - j = j) := by
  intro n _ T hmin hmax
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hmin
  refine ⟨a, ha, ?_⟩
  intro b hb hc
  by_contra hne
  have sub : ({a, b, a + a - b} : Finset (Fin n)) ⊆ T :=
    Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  have hle := Finset.card_le_card sub
  rw [triple_size hne] at hle
  omega

/-- A thin support needs only the reflected-pair count. -/
theorem sparse_bound (n t k : ℕ) [NeZero n] (hn : 4 ≤ n) (ht : 1 ≤ t) (hk : 4 * k * t^2 ≤ n)
    (F : Finset (Finset (Fin n))) (hf : F ⊆ ((Finset.univ : Finset (Fin n)).powersetCard t))
    (hbad : ∀ T ∈ F, ¬ (∃ a ∈ T, ∀ j ∈ T, a + a - j ∈ T → a + a - j = j)) : k * F.card ≤ n.choose t := by
  by_cases h : 3 ≤ t
  · exact estimate _ _ _ _ hn h hk (double_count n t F h hf hbad)
  have he : F = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T hT
    have heq : T.card = t := (Finset.mem_powersetCard.mp (hf hT)).2
    exact hbad T hT (small n T (by omega) (by omega))
  simp [he]

end AnchorCount

namespace Sparse

theorem jacobian (n : ℕ) [NeZero n] (x h : Fin n → ℝ) (v : Fin n) :
    derivative x h v = ∑ j, h j * (x (j - v) + x (j + v)) := by
  have hre : (∑ i, x i * h (i - v)) = ∑ j, h j * x (j + v) := by
    rw [← Equiv.sum_comp (Equiv.addRight v) (fun i => x i * h (i - v))]
    simp [mul_comm]
  simp only [derivative, mul_add, Finset.sum_add_distrib, hre]

/-- The weighted row identities eliminate every supported direction in the kernel. -/
theorem reconstruct (n : ℕ) [NeZero n] (T : Finset (Fin n)) (hcert : (∃ x : Fin n → ℤ, (∀ i, i ∉ T → x i = 0) ∧
      ∀ i ∈ T, ∃ (w : Fin n → ℤ) (c : ℤ), c ≠ 0 ∧
        ∀ j ∈ T, (∑ v, w v * (x (j-v) + x (j+v))) = if i = j then c else 0)) :
    IsNonsingular T := by
  obtain ⟨x, hx, rows⟩ := hcert
  refine ⟨fun j => (x j : ℝ), ?_, ?_⟩
  · intro j hj
    simp [hx j hj]
  intro h hh hzero
  have hkernel (v : Fin n) : (∑ j, h j * ((x (j - v) : ℝ) + x (j + v))) = 0 := by
    have hv := congrFun hzero v
    rw [jacobian] at hv
    exact hv
  funext i
  change h i = 0
  by_cases hi : i ∈ T
  · obtain ⟨w, c, hc, hw⟩ := rows i hi
    have hreal (j : Fin n) (hj : j ∈ T) :
        (∑ v, (w v : ℝ) * ((x (j - v) : ℝ) + x (j + v))) =
          if i = j then (c : ℝ) else 0 := by
      have he := congrArg (fun z : ℤ => (z : ℝ)) (hw j hj)
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_add, apply_ite, Int.cast_zero] using he
    have hz : 0 = h i * (c : ℝ) := by
      calc
        0 = ∑ v, (w v : ℝ) * (∑ j, h j * ((x (j - v) : ℝ) + x (j + v))) := by
          simp only [hkernel, mul_zero, Finset.sum_const_zero]
        _ = ∑ j, h j * (∑ v, (w v : ℝ) * ((x (j - v) : ℝ) + x (j + v))) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _
        _ = ∑ j : Fin n, h j * (if i = j then (c : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ T
          · rw [hreal j hj]
          · rw [hh j hj, zero_mul, zero_mul]
        _ = h i * (c : ℝ) := by simp [mul_ite]
    exact (mul_eq_zero.mp hz.symm).resolve_right (by exact_mod_cast hc)
  · exact hh i hi

/-- For a unit impulse at a, row i − a on the support picks out i and its reflection.
The anchor condition leaves just i, counted twice if reflection fixes it. -/
theorem impulse (n : ℕ) [NeZero n] (T : Finset (Fin n)) (ha : (∃ a ∈ T, ∀ j ∈ T, a + a - j ∈ T → a + a - j = j)) : (∃ x : Fin n → ℤ, (∀ i, i ∉ T → x i = 0) ∧
      ∀ i ∈ T, ∃ (w : Fin n → ℤ) (c : ℤ), c ≠ 0 ∧
        ∀ j ∈ T, (∑ v, w v * (x (j-v) + x (j+v))) = if i = j then c else 0) := by
  obtain ⟨a, haT, hanchor⟩ := ha
  refine ⟨fun j => if j = a then 1 else 0, ?_, ?_⟩
  · intro j hj
    exact if_neg (show j ≠ a from fun e => hj (e.symm ▸ haT))
  intro i hi
  refine ⟨fun v => if v = i - a then 1 else 0, if i = a + a - i then 2 else 1, ?_, ?_⟩
  · split <;> norm_num
  intro j hj
  have hsub : j - (i - a) = a ↔ j = i := by
    rw [sub_eq_iff_eq_add, show a + (i - a) = i by abel]
  have hadd : j + (i - a) = a ↔ j = a + a - i := by
    rw [← eq_sub_iff_add_eq, show a - (i - a) = a + a - i by abel]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    hsub, hadd]
  by_cases he : i = j
  · subst j
    split_ifs <;> first | norm_num <;> done | tauto
  · have hne : j ≠ a + a - i := by
      intro h
      exact he ((hanchor i hi (h ▸ hj)).symm.trans h.symm)
    simp [he, Ne.symm he, hne]

end Sparse

namespace OMA.R_sparse_crystal_random_supports_locally_stable_up_to_half_R1
open Sparse

/-- For a uniform random support, a bound on the missed certificates suffices. -/
private lemma limit_of_counts (t : ℕ → ℕ) (ht : ∀ n ≥ 2, 1 ≤ t n ∧ t n ≤ n / 2 + 1)
    (hf : ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
      ∀ F : Finset (Finset (Fin n)), F ⊆ Finset.univ.powersetCard (t n) →
      (∀ T ∈ F, ¬ IsNonsingular T) → k * F.card ≤ n.choose (t n)) :
    Tendsto (fun n => probability n (t n)) atTop (nhds 1) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  let k := j+1
  have hk : 0 < k := Nat.succ_pos _
  have hi : (k : ℝ)⁻¹ < ε := by simpa [k, one_div] using hj
  filter_upwards [hf k hk, eventually_ge_atTop (2 : ℕ)] with n h hn
  let U := (Finset.univ : Finset (Fin n)).powersetCard (t n)
  let F := U.filter (fun T => ¬ IsNonsingular T)
  let G := U.filter IsNonsingular
  have hh : k * F.card ≤ n.choose (t n) :=
    h F (Finset.filter_subset ..) fun T hT => (Finset.mem_filter.mp hT).2
  have size : G.card + F.card = n.choose (t n) := by
    unfold G F
    rw [Finset.card_filter_add_card_filter_not]
    simp [U]
  have hp : 0 < (n.choose (t n) : ℝ) := by
    have hu := (ht n hn).2
    exact_mod_cast Nat.choose_pos (by omega : t n ≤ n)
  have sz : (G.card:ℝ) + F.card = n.choose (t n) := by exact_mod_cast size
  have hu : (F.card:ℝ) ≤ (k:ℝ)⁻¹ * n.choose (t n) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hh
  change dist ((G.card:ℝ) / n.choose (t n)) 1 < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_one hp).mpr
    (by linarith only [sz, Nat.cast_nonneg (α := ℝ) F.card])))]
  have hlo : 1 - (k:ℝ)⁻¹ ≤ (G.card:ℝ) / n.choose (t n) :=
    (le_div_iff₀ hp).mpr (by linarith only [sz,hu])
  linarith only [hlo, hi]

/-- The complete random-support conclusion holds for t² = o(n). -/
theorem thin (t : ℕ → ℕ) (ht : ∀ n ≥ 2, 1 ≤ t n ∧ t n ≤ n / 2 + 1)
    (hs : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, k * (t n)^2 ≤ n) :
    Tendsto (fun n => probability n (t n)) atTop (nhds 1) := by
  apply limit_of_counts t ht
  intro k _
  filter_upwards [hs (4*k), eventually_ge_atTop (4:ℕ)] with n h hn
  have : NeZero n := ⟨by omega⟩
  intro F hf hb
  exact AnchorCount.sparse_bound n _ k hn (ht n (by omega)).1 h F hf
    fun T hT ha => hb T hT (reconstruct n T (impulse n T ha))

/-- Beyond the thin range up to half the independent lag count, bound the
number of supports without an integral Jacobian recovery certificate. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
  ∀ t : ℕ, 1 ≤ t → n < 4*k*t^2 → 2*t ≤ n / 2 + 1 →
  ∀ F : Finset (Finset (Fin n)), F ⊆ Finset.univ.powersetCard t →
  (∀ T ∈ F, ¬ (∃ x : Fin n → ℤ, (∀ i, i ∉ T → x i = 0) ∧
      ∀ i ∈ T, ∃ (w : Fin n → ℤ) (c : ℤ), c ≠ 0 ∧
        ∀ j ∈ T, (∑ v, w v * (x (j-v) + x (j+v))) = if i = j then c else 0)) →
  k * F.card ≤ n.choose t

/-- The second bound reaches the full number of independent lag coordinates. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop,
  ∀ t : ℕ, n / 2 + 1 < 2*t → t ≤ n / 2 + 1 →
  ∀ F : Finset (Finset (Fin n)), F ⊆ Finset.univ.powersetCard t →
  (∀ T ∈ F, ¬ (∃ x : Fin n → ℤ, (∀ i, i ∉ T → x i = 0) ∧
      ∀ i ∈ T, ∃ (w : Fin n → ℤ) (c : ℤ), c ≠ 0 ∧
        ∀ j ∈ T, (∑ v, w v * (x (j-v) + x (j+v))) = if i = j then c else 0)) →
  k * F.card ≤ n.choose t

theorem main : H1 → H2 → type_of% @OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half.main := by
  intro h1 h2 t ht
  apply limit_of_counts t ht
  intro k hk
  filter_upwards [h1 k hk, h2 k hk, eventually_ge_atTop (4 : ℕ)] with n hlo hhi hn
  have : NeZero n := ⟨by omega⟩
  intro F hf hb
  obtain ⟨hpos,hmax⟩ := ht n (by omega)
  by_cases hs : 4*k*(t n)^2 ≤ n
  · exact AnchorCount.sparse_bound n _ k hn hpos hs F hf
      fun T hT ha => hb T hT (reconstruct n T (impulse n T ha))
  rcases le_or_gt (2*t n) (n / 2 + 1) with hl | hr
  · exact hlo _ hpos (lt_of_not_ge hs) hl F hf fun T hT hc => hb T hT (reconstruct n T hc)
  · exact hhi _ hr hmax F hf fun T hT hc => hb T hT (reconstruct n T hc)

end OMA.R_sparse_crystal_random_supports_locally_stable_up_to_half_R1
