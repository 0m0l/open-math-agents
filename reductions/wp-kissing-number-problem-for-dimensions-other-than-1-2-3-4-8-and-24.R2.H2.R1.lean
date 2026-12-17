import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2

/-!
Project a putative code from a pole with two strongly negative neighbors.
The threshold is strictly beyond one half. A cubic tensor gives the
fourth moment estimate used to find the pole. In dimension five we
also need a discrete gap in the second moment near equality.

For m unit vectors let A and B denote the ordered sums of the second
and fourth powers of the inner products. The two positive kernels
below give m² ≤ d A and 3 A ≤ (d+2) B. If all off-diagonal inner
products lie between -0.500001 and 0.5, rounding 4A term by term
produces an integer within 8A - 32B + 24m + m²/50000 of 4A.
At d = 5 and m = 21 the resulting integer lies strictly between
352 and 353. At (6,37) and (7,64) the error bound itself is negative.

Thus in the graph of inner products below -0.500001, every set of
more than half the vertices contains an edge. In particular this
graph cannot be bipartite. We use the weaker consequence that some
vertex has two neighbors, and retain the subset condition after
orthogonal projection.
-/

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R1

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24
open Finset
open scoped InnerProductSpace

noncomputable section

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private def dot (x y : Fin d → ℝ) := ∑ a, x a * y a

private def cubic (x : Fin d → ℝ) (a b c : Fin d) : ℝ :=
  (d + 2 : ℝ) * x a * x b * x c - (if a = b then x c else 0) -
    (if a = c then x b else 0) - (if b = c then x a else 0)

private lemma contract (x y : Fin d → ℝ) (hy : dot y y = 1) :
    (∑ a, ∑ b, ∑ c, cubic x a b c * (y a * y b * y c)) =
      (d + 2 : ℝ) * dot x y ^ 3 - 3 * dot x y := by
  have h : (∑ a, y a * y a) = 1 := hy
  have h₁ : (∑ a, ∑ b, ∑ c, (d + 2 : ℝ) * x a * x b * x c * (y a * y b * y c)) =
      (d + 2 : ℝ) * dot x y ^ 3 := by
    simp only [dot, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h₂ : (∑ a, ∑ c, x c * (y a * y a * y c)) = dot x y := by
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum, ← sum_mul, h, one_mul]
  have h₃ : (∑ a, ∑ b, x b * (y a * y b * y a)) = dot x y := by
    rw [← h₂]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h₄ : (∑ a, ∑ b, x a * (y a * y b * y b)) = dot x y := by
    rw [sum_comm, ← h₂]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [cubic, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, if_true]
  rw [h₁, h₂, h₃, h₄]
  ring

private lemma trace_zero (x : Fin d → ℝ) (hx : dot x x = 1) (a : Fin d) :
    (∑ b, cubic x a b b) = 0 := by
  have h : (∑ b, x b * x b) = 1 := hx
  simp only [cubic, mul_assoc, sum_sub_distrib, ← mul_sum, h, sum_ite_eq, mem_univ,
    if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma kernel (x y : Fin d → ℝ) (hx : dot x x = 1) (hy : dot y y = 1) :
    (∑ a, ∑ b, ∑ c, cubic x a b c * cubic y a b c) =
      (d + 2 : ℝ) * ((d + 2 : ℝ) * dot x y ^ 3 - 3 * dot x y) := by
  have h₁ : (∑ a, ∑ c, cubic x a a c * y c) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    have e (a) : cubic x a a c = cubic x c a a := by
      unfold cubic
      simp only [show a = c ↔ c = a from eq_comm, if_true]
      ring
    simp_rw [e, ← sum_mul, trace_zero x hx, zero_mul]
  have h₂ : (∑ a, ∑ b, cubic x a b a * y b) = 0 := by
    have e (a b) : cubic x a b a = cubic x a a b := by
      unfold cubic
      simp only [show b = a ↔ a = b from eq_comm, if_true]
      ring
    simp_rw [e]
    exact h₁
  have h₃ : (∑ a, ∑ b, cubic x a b b * y a) = 0 := by
    simp_rw [← sum_mul, trace_zero x hx, zero_mul, sum_const_zero]
  have e (a b c) : cubic x a b c * cubic y a b c =
      (d + 2 : ℝ) * (cubic x a b c * (y a * y b * y c)) -
      (if a = b then cubic x a b c * y c else 0) -
      (if a = c then cubic x a b c * y b else 0) -
      (if b = c then cubic x a b c * y a else 0) := by
    unfold cubic
    simp only [mul_sub, mul_ite, mul_zero]
    ring
  simp only [e, sum_sub_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ,
    if_true, ← mul_sum, h₁, h₂, h₃, sub_zero, contract x y hy]

private lemma square_sum {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ a, f i a * f j a := by
  have swap (i) : (∑ j, ∑ a, f i a * f j a) = ∑ a, f i a * ∑ j, f j a := by
    rw [sum_comm]; simp only [mul_sum]
  simp_rw [swap]
  rw [sum_comm]
  exact sum_nonneg fun a _ => by rw [← sum_mul]; exact mul_self_nonneg _

private lemma four {m : ℕ} (x : Fin m → Fin d → ℝ) (hx : ∀ i, dot (x i) (x i) = 1) :
    3 * (∑ i, ∑ j, dot (x i) (x j) ^ 2) ≤
      (d + 2 : ℝ) * (∑ i, ∑ j, dot (x i) (x j) ^ 4) := by
  let f (i : Fin m) (p : Fin d × Fin d × Fin d × Fin d) :=
    x i p.2.2.2 * cubic (x i) p.1 p.2.1 p.2.2.1
  have pair (i j) : (∑ a, f i a * f j a) = (d + 2 : ℝ) *
      ((d + 2 : ℝ) * dot (x i) (x j) ^ 4 - 3 * dot (x i) (x j) ^ 2) := by
    calc
      _ = dot (x i) (x j) * (∑ a, ∑ b, ∑ c, cubic (x i) a b c * cubic (x j) a b c) := by
        simp only [Fintype.sum_prod_type, dot, sum_mul, mul_sum, f]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
          sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [kernel _ _ (hx i) (hx j)]; ring
  have pos := square_sum f
  simp only [pair, ← mul_sum, sum_sub_distrib] at pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right pos (by positivity : (0 : ℝ) < d + 2))

private lemma two {m : ℕ} (x : Fin m → Fin d → ℝ) (hx : ∀ i, dot (x i) (x i) = 1) :
    (m : ℝ)^2 ≤ d * (∑ i, ∑ j, dot (x i) (x j) ^ 2) := by
  let f (i : Fin m) (p : Fin d × Fin d) :=
    (d : ℝ) * x i p.1 * x i p.2 - if p.1 = p.2 then 1 else 0
  have pair (i j) : (∑ a, f i a * f j a) = (d : ℝ) *
      (d * dot (x i) (x j) ^ 2 - 1) := by
    have e (a b : Fin d) : f i (a,b) * f j (a,b) =
        (d : ℝ)^2 * (x i a * x j a * (x i b * x j b)) -
        if a = b then d * (x i a * x i a) + d * (x j a * x j a) - 1 else 0 := by
      by_cases h : a = b
      · subst b; simp [f]; ring
      · simp [f, h]; ring
    unfold dot at hx ⊢
    simp only [Fintype.sum_prod_type, e, sum_sub_distrib, sum_ite_eq, mem_univ, if_true,
      sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, hx]
    ring
  have pos := square_sum f
  simp only [pair, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at pos
  by_cases hd : d = 0
  · have hm : m = 0 := by
      by_contra! hm
      have h := hx ⟨0, by omega⟩
      subst d
      simp [dot] at h
    simp [hm, hd]
  have h := nonneg_of_mul_nonneg_right pos (by positivity : (0 : ℝ) < d)
  linarith

/-- The off-diagonal error in rounding four times the square to zero
or one is paid for by the slack in the fourth moment bound. -/
private lemma rounding (t : ℝ) (lo : -(500001/1000000) ≤ t) (hi : t ≤ 1/2) :
    ∃ k : ℕ, |4 * t^2 - k| ≤ 8*t^2 - 32*t^4 + 1/50000 := by
  have h : 4*t^2 ≤ 1000005/1000000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  by_cases hs : 4*t^2 ≤ 1/2
  · refine ⟨0, ?_⟩
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hs)]
  · refine ⟨1, ?_⟩
    rw [Nat.cast_one, abs_le]
    have g := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr h)
    constructor <;> nlinarith

private lemma gap {m : ℕ} (x : Fin m → Fin d → ℝ)
    (hx : ∀ i, dot (x i) (x i) = 1)
    (hb : ∀ i j, i ≠ j → -(500001/1000000) ≤ dot (x i) (x j) ∧ dot (x i) (x j) ≤ 1/2) :
    let A := ∑ i, ∑ j, dot (x i) (x j)^2
    let B := ∑ i, ∑ j, dot (x i) (x j)^4
    ∃ k : ℕ, |4*A - k| ≤ 8*A - 32*B + 24*m + (m:ℝ)^2/50000 := by
  have entry (i j : Fin m) : ∃ k : ℕ, |4 * dot (x i) (x j)^2 - k| ≤
      8 * dot (x i) (x j)^2 - 32 * dot (x i) (x j)^4 +
      (if i = j then 24 else 0) + 1/50000 := by
    by_cases e : i = j
    · subst j
      exact ⟨4, by norm_num [hx]⟩
    · rw [if_neg e, add_zero]
      exact rounding _ (hb i j e).1 (hb i j e).2
  choose k hk using entry
  refine ⟨∑ i, ∑ j, k i j, ?_⟩
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hk i j
  have h' := (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun i _ => abs_sum_le_sum_abs (fun j => 4 * dot (x i) (x j)^2 - (k i j : ℝ))
      univ).trans h)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  push_cast
  linarith only [h']

private lemma force {m : ℕ} (hm : (d = 5 ∧ m = 21) ∨ (d = 6 ∧ m = 37) ∨ (d = 7 ∧ m = 64))
    (x : Fin m → Fin d → ℝ) (hx : ∀ i, dot (x i) (x i) = 1)
    (hb : ∀ i j, i ≠ j → -(500001/1000000) ≤ dot (x i) (x j) ∧ dot (x i) (x j) ≤ 1/2) :
    False := by
  obtain ⟨k,hk⟩ := gap x hx hb
  have h₂ := two x hx
  have h₄ := four x hx
  rw [abs_le] at hk
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num at hk h₂ h₄
    have kl : (352:ℝ) < k := by linarith
    have ku : (k:ℝ) < 353 := by linarith
    have : 352 < k := by exact_mod_cast kl
    have : k < 353 := by exact_mod_cast ku
    omega
  · norm_num at hk h₂ h₄
    linarith
  · norm_num at hk h₂ h₄
    linarith

/-- An edge below this threshold occurs in each set of k+1 vertices.
A two-coloring would have too many vertices in one color class. -/
private lemma pole {k : ℕ} (G : Fin (2*k+1) → Fin (2*k+1) → Prop)
    (hs : ∀ i j, G i j → G j i) (hi : ∀ i, ¬ G i i)
    (dense : ∀ e : Fin (k+1) ↪ Fin (2*k+1), ∃ i j, G (e i) (e j)) :
    ∃ p a b, a ≠ b ∧ G p a ∧ G p b := by
  classical
  by_contra! h
  let P (i : Fin (2*k+1)) := ∃ j, j < i ∧ G i j
  have diff {i j} (g : G i j) : ¬ (P i ↔ P j) := by
    intro e
    rcases lt_trichotomy i j with l | rfl | l
    · obtain ⟨a,ha,ga⟩ := e.mpr ⟨i,l,hs i j g⟩
      exact h i j a (ha.trans l).ne.symm g ga
    · exact hi i g
    · obtain ⟨a,ha,ga⟩ := e.mp ⟨j,l,g⟩
      exact h j i a (ha.trans l).ne.symm (hs i j g) ga
  have small (S : Finset (Fin (2*k+1))) (mono : ∀ i ∈ S, ∀ j ∈ S, P i ↔ P j) :
      S.card ≤ k := by
    by_contra! large
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show k + 1 ≤ S.card from large)
    let e := (equivFinOfCardEq hc).symm
    obtain ⟨i,j,g⟩ := dense (e.toEmbedding.trans (Function.Embedding.subtype _))
    exact diff g (mono _ (ht (e i).property) _ (ht (e j).property))
  have h₁ := small (univ.filter P) fun i hi' j hj' =>
    iff_of_true (mem_filter.mp hi').2 (mem_filter.mp hj').2
  have h₂ := small (univ.filter (fun i => ¬ P i)) fun i hi' j hj' =>
    iff_of_false (mem_filter.mp hi').2 (mem_filter.mp hj').2
  have c := univ.card_filter_add_card_filter_not P
  rw [card_univ, Fintype.card_fin] at c
  omega

private lemma split_axis {r : ℕ} (u : E (r+1)) (hu : ‖u‖ = 1) :
    ∃ z : E (r+1) → E r, z u = 0 ∧ ∀ x y,
      ⟪x,y⟫_ℝ = ⟪u,x⟫_ℝ * ⟪u,y⟫_ℝ + ⟪z x,z y⟫_ℝ := by
  have hu' : ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have nz : u ≠ 0 := by intro e; simp [e] at hu
  let : Fact (Module.finrank ℝ (E (r+1)) = r + 1) := ⟨by simp [E]⟩
  let B := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) r nz).repr
  let q (x : E (r+1)) : (ℝ ∙ u)ᗮ :=
    ⟨x - ⟪u,x⟫_ℝ • u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [inner_sub_right, real_inner_smul_right, hu', mul_one, sub_self])⟩
  refine ⟨fun x => B (q x), ?_, fun x y => ?_⟩
  · have eq : q u = 0 := Subtype.ext (by
      change u - ⟪u,u⟫_ℝ • u = 0
      rw [hu', one_smul, sub_self])
    exact (congrArg B eq).trans (map_zero B)
  · rw [B.inner_map_map, Submodule.coe_inner]
    change _ = _ + ⟪x - ⟪u,x⟫_ℝ • u, y - ⟪u,y⟫_ℝ • u⟫_ℝ
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hu', real_inner_comm x u]
    ring

private theorem bound (r k : ℕ)
    (dim : (r + 1 = 5 ∧ k + 1 = 21) ∨ (r + 1 = 6 ∧ k + 1 = 37) ∨ (r + 1 = 7 ∧ k + 1 = 64))
    (exclude : ¬ ∃ (h : Fin (2*k+1) → ℝ) (z : Fin (2*k+1) → EuclideanSpace ℝ (Fin r)),
    (∀ i, h i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    (∀ i j, i ≠ j → h i * h j + ⟪z i,z j⟫_ℝ ≤ 1/2) ∧
    (∃ p a b, h p = 1 ∧ z p = 0 ∧ a ≠ b ∧
      h a < -(500001/1000000) ∧ h b < -(500001/1000000)) ∧
    ∀ e : Fin (k+1) ↪ Fin (2*k+1), ∃ i j,
      h (e i) * h (e j) + ⟪z (e i),z (e j)⟫_ℝ < -(500001/1000000)) :
    kissingNumber (r+1) ≤ 2*k := by
  unfold kissingNumber
  apply csSup_le
  · exact ⟨0, Fin.elim0, (fun i => Fin.elim0 i), fun i => Fin.elim0 i⟩
  intro m hm
  obtain ⟨c,hc⟩ := hm
  by_contra! large
  let f := Fin.castLE (show 2*k+1 ≤ m from large)
  let x : Fin (2*k+1) → E (r+1) := fun i => (1/2 : ℝ) • c (f i)
  have hx (i) : ‖x i‖ = 1 := by
    simp only [x, norm_smul, hc.1, Real.norm_eq_abs]
    norm_num
  have diag (i) : ⟪x i,x i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have sep (i j) (ne : i ≠ j) : ⟪x i,x j⟫_ℝ ≤ 1/2 := by
    have hd := hc.2 (f i) (f j) (fun e => ne (Fin.ext (congrArg (@Fin.val m) e)))
    have h : 1 ≤ ‖x i - x j‖ := by
      unfold x
      rw [← smul_sub, norm_smul, ← dist_eq_norm, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    have e := norm_sub_sq_real (x i) (x j)
    rw [hx, hx] at e
    nlinarith
  let G := fun i j => ⟪x i,x j⟫_ℝ < -(500001/1000000)
  have dense (e : Fin (k+1) ↪ Fin (2*k+1)) : ∃ i j, G (e i) (e j) := by
    by_contra! h
    have coord (i j) : dot (x i).ofLp (x j).ofLp = ⟪x i,x j⟫_ℝ := by
      simp [dot, PiLp.inner_apply, mul_comm]
    refine force dim (fun i => (x (e i)).ofLp) (fun i => (coord _ _).trans (diag _)) ?_
    intro i j hij
    rw [coord]
    exact ⟨le_of_not_gt (h i j), sep _ _ (e.injective.ne hij)⟩
  have sym (i j) : G i j → G j i := by
    unfold G
    rw [real_inner_comm]
    exact id
  have irr (i) : ¬ G i i := by unfold G; rw [diag]; norm_num
  obtain ⟨p,a,b,ne,ga,gb⟩ := pole G sym irr dense
  obtain ⟨z,zp,hz⟩ := split_axis (x p) (hx p)
  refine exclude ⟨fun i => ⟪x p,x i⟫_ℝ, fun i => z (x i), ?_, ?_,
    ⟨p,a,b,diag p,zp,ne,ga,gb⟩, ?_⟩
  · intro i
    change ⟪x p,x i⟫_ℝ ^ 2 + ‖z (x i)‖ ^ 2 = 1
    rw [sq, ← real_inner_self_eq_norm_sq, ← hz, diag]
  · intro i j hij
    dsimp only
    rw [← hz]
    exact sep i j hij
  · intro e
    obtain ⟨i,j,g⟩ := dense e
    exact ⟨i,j,by dsimp only; rw [← hz]; exact g⟩

/-- Exclude a height decomposition of the 41 points with four transverse coordinates. -/
def H1 : Prop :=
  ¬ ∃ (h : Fin 41 → ℝ) (z : Fin 41 → EuclideanSpace ℝ (Fin 4)),
    (∀ i, h i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    (∀ i j, i ≠ j → h i * h j + ⟪z i,z j⟫_ℝ ≤ 1/2) ∧
    (∃ p a b, h p = 1 ∧ z p = 0 ∧ a ≠ b ∧
      h a < -(500001/1000000) ∧ h b < -(500001/1000000)) ∧
    ∀ e : Fin 21 ↪ Fin 41, ∃ i j,
      h (e i) * h (e j) + ⟪z (e i),z (e j)⟫_ℝ < -(500001/1000000)

/-- Exclude the corresponding five-coordinate residual code. -/
def H2 : Prop :=
  ¬ ∃ (h : Fin 73 → ℝ) (z : Fin 73 → EuclideanSpace ℝ (Fin 5)),
    (∀ i, h i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    (∀ i j, i ≠ j → h i * h j + ⟪z i,z j⟫_ℝ ≤ 1/2) ∧
    (∃ p a b, h p = 1 ∧ z p = 0 ∧ a ≠ b ∧
      h a < -(500001/1000000) ∧ h b < -(500001/1000000)) ∧
    ∀ e : Fin 37 ↪ Fin 73, ∃ i j,
      h (e i) * h (e j) + ⟪z (e i),z (e j)⟫_ℝ < -(500001/1000000)

/-- Exclude the corresponding six-coordinate residual code. -/
def H3 : Prop :=
  ¬ ∃ (h : Fin 127 → ℝ) (z : Fin 127 → EuclideanSpace ℝ (Fin 6)),
    (∀ i, h i ^ 2 + ‖z i‖ ^ 2 = 1) ∧
    (∀ i j, i ≠ j → h i * h j + ⟪z i,z j⟫_ℝ ≤ 1/2) ∧
    (∃ p a b, h p = 1 ∧ z p = 0 ∧ a ≠ b ∧
      h a < -(500001/1000000) ∧ h b < -(500001/1000000)) ∧
    ∀ e : Fin 64 ↪ Fin 127, ∃ i j,
      h (e i) * h (e j) + ⟪z (e i),z (e j)⟫_ℝ < -(500001/1000000)

theorem main : H1 → H2 → H3 → OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2.H2 := by
  intro h₁ h₂ h₃
  exact ⟨bound 4 20 (by decide) h₁, bound 5 36 (by decide) h₂, bound 6 63 (by decide) h₃⟩

end

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2_H2_R1

