import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

-- Step mo-297054.R1.H2.R1.H2.R1.H1. Credit: @wanghaozong88.
-- For prior results on gaps in the Krzyż conjecture, see Instanes, Llinares
-- and Vukotić, https://arxiv.org/abs/2610.23817 , Theorem 2 and §4, and
-- Martín, Sawyer, Uriarte-Tuero and Vukotić, https://arxiv.org/abs/1311.7668 .
-- The exponential coefficient expansion already appears in the literature.
-- Here every active path leading to n has at most three steps. Its intermediate
-- vertices split into two orthogonal families. This realizes the quadratic
-- and cubic sums by two projections and a bilinear form. A pair of scalar
-- weights bounds its norm at every mass. The result allows nonconsecutive gaps.

section

namespace KrzyzLayers
open Finset
open scoped ComplexConjugate InnerProductSpace

def pair (q : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k < r ∧ q k ≠ 0 ∧ q (r-k) ≠ 0

abbrev Sparse3 (q : ℕ → ℂ) (n : ℕ) :=
  ∀ l : List ℕ, l.sum = n → (∀ k ∈ l, 0 < k ∧ q k ≠ 0) → l.length ≤ 3

/-- Vanishing of the first quarter of the positive moments is sufficient. -/
theorem sparse3_of_first_quarter (q : ℕ → ℂ) (n : ℕ)
    (gap : ∀ k, 0 < k → k ≤ n/4 → q k = 0) : Sparse3 q n := by
  intro l hsum active
  have floor_sum (v : List ℕ) (h : ∀ k ∈ v, n/4+1 ≤ k) :
      v.length*(n/4+1) ≤ v.sum := by
    induction v with
    | nil => simp
    | cons x xs ih =>
      have hx := h x (by simp)
      have rest := ih (fun k hk => h k (by simp [hk]))
      simp only [List.length_cons, Nat.succ_mul, List.sum_cons]
      omega
  have large := floor_sum l (fun k hk => by
    have hh := active k hk
    by_contra! small
    exact hh.2 (gap k hh.1 (by omega)))
  by_contra! four
  have h := Nat.mul_le_mul_right (n/4+1) (show 4 ≤ l.length by omega)
  omega

/-- A rank-one vertex can be reached directly, cannot be reached in two
steps, and can reach the target in one or two steps. -/
noncomputable def L (q : ℕ → ℂ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 n).filter (fun i => q i ≠ 0 ∧ ¬pair q i ∧ (q (n-i) ≠ 0 ∨ pair q (n-i)))

/-- A rank-two vertex can be reached in two steps and finishes in one. -/
noncomputable def R (q : ℕ → ℂ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 n).filter (fun i => pair q i ∧ q (n-i) ≠ 0)

theorem inL {q : ℕ → ℂ} {n i : ℕ} :
    i ∈ L q n ↔ (1 ≤ i ∧ i < n) ∧ q i ≠ 0 ∧ ¬pair q i ∧ (q (n-i) ≠ 0 ∨ pair q (n-i)) := by
  classical
  simp [L]

theorem inR {q : ℕ → ℂ} {n i : ℕ} :
    i ∈ R q n ↔ (1 ≤ i ∧ i < n) ∧ pair q i ∧ q (n-i) ≠ 0 := by
  classical
  simp [R]

private theorem blocked {q : ℕ → ℂ} {n i j : ℕ} (hs : Sparse3 q n) (hi : pair q i)
    (hij : i < j) (hjn : j < n) (hr : q (n-j) ≠ 0 ∨ pair q (n-j)) : q (j-i) = 0 := by
  by_contra h
  obtain ⟨a,ha,hai,hqa,hqia⟩ := hi
  rcases hr with hr|⟨b,hb,hbn,hqb,hqnb⟩
  · have bad := hs [a,i-a,j-i,n-j] (by simp; omega) (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl <;> exact ⟨by omega, by assumption⟩)
    simp at bad
  · have bad := hs [a,i-a,j-i,b,n-j-b] (by simp; omega) (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by omega, by assumption⟩)
    simp at bad

theorem left_off {q : ℕ → ℂ} {n i j : ℕ} (hi : i ∈ L q n) (hj : j ∈ L q n)
    (hij : i < j) : q (j-i) = 0 := by
  by_contra h
  exact (inL.mp hj).2.2.1 ⟨i,(inL.mp hi).1.1,hij,(inL.mp hi).2.1,h⟩

theorem right_off {q : ℕ → ℂ} {n i j : ℕ} (hs : Sparse3 q n)
    (hi : i ∈ R q n) (hj : j ∈ R q n) (hij : i < j) : q (j-i) = 0 :=
  blocked hs (inR.mp hi).2.1 hij (inR.mp hj).1.2 (Or.inl (inR.mp hj).2.2)

theorem reverse_off {q : ℕ → ℂ} {n i j : ℕ} (hs : Sparse3 q n)
    (hi : i ∈ L q n) (hj : j ∈ R q n) (hji : j < i) : q (i-j) = 0 :=
  blocked hs (inR.mp hj).2.1 hji (inL.mp hi).1.2 (inL.mp hi).2.2.2

theorem disjoint_vertices {q : ℕ → ℂ} {n i : ℕ} (hi : i ∈ L q n) (hj : i ∈ R q n) : False :=
  (inL.mp hi).2.2.1 (inR.mp hj).2.1

theorem triple_vertices {q : ℕ → ℂ} {n i j : ℕ} (hs : Sparse3 q n)
    (hi : 0 < i) (hij : i < j) (hjn : j < n)
    (h1 : q i ≠ 0) (h2 : q (j-i) ≠ 0) (h3 : q (n-j) ≠ 0) :
    i ∈ L q n ∧ j ∈ R q n := by
  have no : ¬pair q i := fun h => h2 (blocked hs h hij hjn (Or.inl h3))
  have p2 : pair q (n-i) := ⟨j-i,by omega,by omega,h2,by rwa [show n-i-(j-i)=n-j by omega]⟩
  exact ⟨inL.mpr ⟨⟨hi,by omega⟩,h1,no,Or.inr p2⟩,
    inR.mpr ⟨⟨by omega,hjn⟩,⟨i,hi,hij,h1,h2⟩,h3⟩⟩

theorem split_quadratic (q : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ L q n, q i*q (n-i)) + (∑ i ∈ R q n, q i*q (n-i)) =
    ∑ i ∈ Ico 1 n, q i*q (n-i) := by
  classical
  unfold L R
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases h1 : q i = 0
  · simp [h1]
  by_cases h2 : q (n-i) = 0
  · simp [h2]
  by_cases hp : pair q i <;> simp [hp,h1,h2]

theorem split_cubic (q : ℕ → ℂ) (n : ℕ) (hs : Sparse3 q n) :
    (∑ i ∈ L q n, ∑ j ∈ R q n, if i < j then q i*q (j-i)*q (n-j) else 0) =
    ∑ i ∈ Ico 1 n, ∑ k ∈ Ico 1 (n-i), q i*q k*q (n-i-k) := by
  classical
  let f (i j : ℕ) : ℂ := if i < j then q i*q (j-i)*q (n-j) else 0
  have full : (∑ i ∈ L q n, ∑ j ∈ R q n, f i j) =
      ∑ i ∈ Ico 1 n, ∑ j ∈ Ico 1 n, f i j := by
    have subL : L q n ⊆ Ico 1 n := fun _ h => mem_Ico.mpr (inL.mp h).1
    have subR : R q n ⊆ Ico 1 n := fun _ h => mem_Ico.mpr (inR.mp h).1
    trans ∑ i ∈ L q n, ∑ j ∈ Ico 1 n, f i j
    · apply sum_congr rfl
      intro i hi
      apply sum_subset subR
      intro j hj hr
      dsimp [f]
      split_ifs with hij
      · by_contra hnz
        simp only [mul_eq_zero,not_or] at hnz
        exact hr (triple_vertices hs (inL.mp hi).1.1 hij (mem_Ico.mp hj).2 hnz.1.1 hnz.1.2 hnz.2).2
      · rfl
    · apply sum_subset subL
      intro i hi hl
      apply sum_eq_zero
      intro j hj
      dsimp [f]
      split_ifs with hij
      · by_contra hnz
        simp only [mul_eq_zero,not_or] at hnz
        exact hl (triple_vertices hs (mem_Ico.mp hi).1 hij (mem_Ico.mp hj).2 hnz.1.1 hnz.1.2 hnz.2).1
      · rfl
  change (∑ i ∈ L q n, ∑ j ∈ R q n, f i j) = _
  rw [full]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_Ico.mp hi
  have cut : (Ico 1 n).filter (fun j => i < j) = Ico (i+1) n := by
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  change (∑ j ∈ Ico 1 n, if i < j then _ else _) = _
  rw [← sum_filter, cut]
  symm
  apply sum_bij' (fun k _ => i+k) (fun j _ => j-i)
  · intro k hk
    have := mem_Ico.mp hk
    apply mem_Ico.mpr
    omega
  · intro j hj
    have := mem_Ico.mp hj
    apply mem_Ico.mpr
    omega
  · intro k _; omega
  · intro j hj; have := mem_Ico.mp hj; omega
  · intro k hk; have := mem_Ico.mp hk
    rw [show i+k-i = k by omega, show n-(i+k)=n-i-k by omega]

end KrzyzLayers

end

section

namespace KrzyzLayers
open Finset
open scoped ComplexConjugate InnerProductSpace

private theorem proj_ortho {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : ℕ → V) (s : Finset ℕ) (t : ℝ) (ht : 0 < t)
    (diag : ∀ i, inner ℂ (v i) (v i) = (t : ℂ))
    (off : ∀ i ∈ s, ∀ j ∈ s, i < j → inner ℂ (v i) (v j) = 0) (x : V) :
    let p := ∑ i ∈ s, (inner ℂ (v i) x / (t : ℂ)) • v i
    inner ℂ p (x-p) = 0 := by
  classical
  intro p
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have same {i} (hi : i ∈ s) : inner ℂ (v i) p = inner ℂ (v i) x := by
    simp only [p, inner_sum, inner_smul_right]
    rw [sum_eq_single i]
    · rw [diag, div_mul_cancel₀ _ hc]
    · intro j hj hji
      rcases lt_or_gt_of_ne hji with h|h
      · rw [← inner_conj_symm (v i) (v j), off j hj i hi h]; simp
      · rw [off i hi j hj h, mul_zero]
    · exact fun h => (h hi).elim
  change inner ℂ (∑ i ∈ s, (inner ℂ (v i) x / (t : ℂ)) • v i) (x-p) = 0
  rw [sum_inner]
  apply sum_eq_zero
  intro j hj
  rw [inner_smul_left, inner_sub_right, same hj, sub_self, mul_zero]

/-- The linear, quadratic and cubic moment sums are matrix coefficients of
two orthogonal decompositions of the endpoint monomials. -/
theorem decompose {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ) (t : ℝ) (q : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖ = 1) (ht : 0 < t) (hmass : ∑ i, w i = t)
    (hq : ∀ j, q j = ∑ i, (w i : ℂ) * u i ^ j) (hs : Sparse3 q n) :
    ∃ x y p r : EuclideanSpace ℂ (Fin m),
      ‖x‖^2 = t ∧ ‖y‖^2 = t ∧ inner ℂ p (x-p) = 0 ∧ inner ℂ r (y-r) = 0 ∧
      inner ℂ x y = q n ∧
      (t : ℂ)*(inner ℂ p y + inner ℂ x r) = ∑ j ∈ Ico 1 n, q j*q (n-j) ∧
      (t : ℂ)^2 * inner ℂ p r = ∑ i ∈ Ico 1 n, ∑ k ∈ Ico 1 (n-i), q i*q k*q (n-i-k) := by
  classical
  let v (j : ℕ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2
    (fun i => (Real.sqrt (w i) : ℂ) * u i ^ j)
  have ip {a b : ℕ} (hab : a ≤ b) : inner ℂ (v a) (v b) = q (b-a) :=
    (KrzyzSparse.weighted_monomial_inner w u hw hu a b hab).trans (hq _).symm
  have q0 : q 0 = t := by simp [hq, ← hmass]
  have diag (i : ℕ) : inner ℂ (v i) (v i) = t := by simpa [q0] using ip (le_refl i)
  have nv (i : ℕ) : ‖v i‖^2 = t := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),diag]
    exact Complex.ofReal_re t
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let p := ∑ i ∈ L q n, (inner ℂ (v i) (v 0) / (t : ℂ)) • v i
  let r := ∑ j ∈ R q n, (inner ℂ (v j) (v n) / (t : ℂ)) • v j
  have px := proj_ortho v (L q n) t ht diag
    (fun _ hi _ hj h => (ip h.le).trans (left_off hi hj h)) (v 0)
  have ry := proj_ortho v (R q n) t ht diag
    (fun _ hi _ hj h => (ip h.le).trans (right_off hs hi hj h)) (v n)
  refine ⟨v 0,v n,p,r,nv 0,nv n,px,ry,by simpa using ip (Nat.zero_le n),?_,?_⟩
  · have pl : inner ℂ p (v n) = (∑ i ∈ L q n, q i*q (n-i)) / (t : ℂ) := by
      rw [sum_div]
      change inner ℂ (∑ i ∈ L q n, _) _ = _
      rw [sum_inner]
      apply sum_congr rfl
      intro i hi
      rw [inner_smul_left, map_div₀, inner_conj_symm, ip (Nat.zero_le _), Nat.sub_zero,
        Complex.conj_ofReal, ip (inL.mp hi).1.2.le]
      ring
    have pr : inner ℂ (v 0) r = (∑ j ∈ R q n, q j*q (n-j)) / (t : ℂ) := by
      rw [sum_div]
      change inner ℂ _ (∑ j ∈ R q n, _) = _
      rw [inner_sum]
      apply sum_congr rfl
      intro j hj
      rw [inner_smul_right, ip (inR.mp hj).1.2.le, ip (Nat.zero_le _), Nat.sub_zero]
      ring
    rw [pl,pr, ← add_div, ← split_quadratic]
    field_simp
  · rw [← split_cubic q n hs]
    change (t : ℂ)^2 * inner ℂ (∑ i ∈ L q n, _) (∑ j ∈ R q n, _) = _
    rw [sum_inner, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [inner_sum, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [inner_smul_right, inner_smul_left, map_div₀, inner_conj_symm, ip (Nat.zero_le _),
      Nat.sub_zero, Complex.conj_ofReal, ip (inR.mp hj).1.2.le]
    split_ifs with hij
    · rw [ip hij.le]
      field_simp
    · have hji : j < i := by
        by_contra! h
        have eq : i=j := by omega
        exact disjoint_vertices hi (eq ▸ hj)
      rw [← inner_conj_symm (v i) (v j), ip hji.le, reverse_off hs hi hj hji]
      simp

theorem cubic_of_bilinear {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ) (t : ℝ) (q : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖ = 1) (ht : 0 < t) (hmass : ∑ i, w i = t)
    (hq : ∀ j, q j = ∑ i, (w i : ℂ) * u i ^ j) (hs : Sparse3 q n)
    (bound : ∀ x y p r : EuclideanSpace ℂ (Fin m),
      ‖x‖^2 = t → ‖y‖^2 = t → inner ℂ p (x-p) = 0 → inner ℂ r (y-r) = 0 →
      ‖inner ℂ x y - (t : ℂ)*(inner ℂ p y + inner ℂ x r) +
        (2/3 : ℂ)*(t : ℂ)^2*inner ℂ p r‖ ≤ Real.exp (t-1)) :
    Real.exp (-t) * ‖-2*q n + 2*(∑ j ∈ Ico 1 n, q j*q (n-j)) -
      (4/3 : ℂ)*(∑ j ∈ Ico 1 n, ∑ k ∈ Ico 1 (n-j), q j*q k*q (n-j-k))‖ ≤ 2 / Real.exp 1 := by
  obtain ⟨x,y,p,r,hx,hy,hpx,hry,hq1,hq2,hq3⟩ := decompose w u t q hw hu ht hmass hq hs
  have hh := bound x y p r hx hy hpx hry
  rw [← hq1, ← hq2, ← hq3]
  let z := inner ℂ x y - (t : ℂ)*(inner ℂ p y + inner ℂ x r) +
      (2/3 : ℂ)*(t : ℂ)^2*inner ℂ p r
  have eq : -2*inner ℂ x y + 2*((t : ℂ)*(inner ℂ p y + inner ℂ x r)) -
      (4/3 : ℂ)*((t : ℂ)^2*inner ℂ p r) = (-2 : ℂ) * z := by dsimp [z]; ring
  rw [eq, norm_mul]
  norm_num only [norm_neg, Complex.norm_ofNat]
  calc
    Real.exp (-t) * (2 * ‖z‖) ≤ Real.exp (-t) * (2 * Real.exp (t-1)) :=
      mul_le_mul_of_nonneg_left (by exact mul_le_mul_of_nonneg_left hh (by norm_num))
        (Real.exp_pos _).le
    _ = 2 / Real.exp 1 := by
      rw [mul_left_comm, ← Real.exp_add, show -t+(t-1) = -1 by ring, Real.exp_neg, div_eq_mul_inv]

end KrzyzLayers

end

section

namespace KrzyzCubic

theorem middle_poly (t : ℝ) (hlo : 3/2 ≤ t) (hhi : t ≤ 3) :
    0 ≤ -3*t^2*(t - 1)^2 + (-t^2 + 6*t - 6)*(2*t + (2*t - 2)^5/120 + (2*t - 2)^4/24 + (2*t - 2)^3/6 + (2*t - 2)^2/2 - 1) := by
  have hx : 0 ≤ t-(3/2:ℝ) := by linarith
  have hy : 0 ≤ (3:ℝ)-t := by linarith
  have h : 0 ≤ 224*((3)-t)^7 + 4652*(t-(3/2))^1*((3)-t)^6 + 24696*(t-(3/2))^2*((3)-t)^5 + 63880*(t-(3/2))^3*((3)-t)^4 + 102400*(t-(3/2))^4*((3)-t)^3 + 110016*(t-(3/2))^5*((3)-t)^2 + 67328*(t-(3/2))^6*((3)-t)^1 + 13184*(t-(3/2))^7 := by positivity
  linarith only [show (10935:ℝ)*(-3*t^2*(t - 1)^2 + (-t^2 + 6*t - 6)*(2*t + (2*t - 2)^5/120 + (2*t - 2)^4/24 + (2*t - 2)^3/6 + (2*t - 2)^2/2 - 1)) = 224*((3)-t)^7 + 4652*(t-(3/2))^1*((3)-t)^6 + 24696*(t-(3/2))^2*((3)-t)^5 + 63880*(t-(3/2))^3*((3)-t)^4 + 102400*(t-(3/2))^4*((3)-t)^3 + 110016*(t-(3/2))^5*((3)-t)^2 + 67328*(t-(3/2))^6*((3)-t)^1 + 13184*(t-(3/2))^7 by ring, h]

theorem large_near_poly (t : ℝ) (hlo : 3 ≤ t) (hhi : t ≤ 4) :
    0 ≤ -2*t*(t^2/3 - t + 1) + t + (t - 1)^7/5040 + (t - 1)^6/720 + (t - 1)^5/120 + (t - 1)^4/24 + (t - 1)^3/6 + (t - 1)^2/2 := by
  have hx : 0 ≤ t-(3:ℝ) := by linarith
  have hy : 0 ≤ (4:ℝ)-t := by linarith
  have h : 0 ≤ 6960*((4)-t)^7 + 45472*(t-(3))^1*((4)-t)^6 + 124824*(t-(3))^2*((4)-t)^5 + 188160*(t-(3))^3*((4)-t)^4 + 171570*(t-(3))^4*((4)-t)^3 + 98280*(t-(3))^5*((4)-t)^2 + 34503*(t-(3))^6*((4)-t)^1 + 5946*(t-(3))^7 := by positivity
  linarith only [show (5040:ℝ)*(-2*t*(t^2/3 - t + 1) + t + (t - 1)^7/5040 + (t - 1)^6/720 + (t - 1)^5/120 + (t - 1)^4/24 + (t - 1)^3/6 + (t - 1)^2/2) = 6960*((4)-t)^7 + 45472*(t-(3))^1*((4)-t)^6 + 124824*(t-(3))^2*((4)-t)^5 + 188160*(t-(3))^3*((4)-t)^4 + 171570*(t-(3))^4*((4)-t)^3 + 98280*(t-(3))^5*((4)-t)^2 + 34503*(t-(3))^6*((4)-t)^1 + 5946*(t-(3))^7 by ring, h]

theorem large_far_poly (t : ℝ) (hlo : 4 ≤ t) :
    0 ≤ -2*t*(t^2/3 - t + 1) + t + (t - 1)^7/5040 + (t - 1)^6/720 + (t - 1)^5/120 + (t - 1)^4/24 + (t - 1)^3/6 + (t - 1)^2/2 := by
  have hx : 0 ≤ t-(4:ℝ) := by linarith
  have h : 0 ≤ 5946 + 7119*(t-(4))^1 + 16128*(t-(4))^2 + 10395*(t-(4))^3 + 2730*(t-(4))^4 + 357*(t-(4))^5 + 28*(t-(4))^6 + 1*(t-(4))^7 := by positivity
  linarith only [show (5040:ℝ)*(-2*t*(t^2/3 - t + 1) + t + (t - 1)^7/5040 + (t - 1)^6/720 + (t - 1)^5/120 + (t - 1)^4/24 + (t - 1)^3/6 + (t - 1)^2/2) = 5946 + 7119*(t-(4))^1 + 16128*(t-(4))^2 + 10395*(t-(4))^3 + 2730*(t-(4))^4 + 357*(t-(4))^5 + 28*(t-(4))^6 + 1*(t-(4))^7 by ring, h]

end KrzyzCubic

end

section

namespace KrzyzCubic

private theorem exp_large (t : ℝ) (ht : 3 ≤ t) :
    2*t*(1-t+t^2/3) ≤ Real.exp (t-1) := by
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ t-1 by linarith) 8
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  by_cases ht' : t ≤ 4
  · linarith only [large_near_poly t ht ht', he]
  · linarith only [large_far_poly t (le_of_not_ge ht'), he]

private theorem exp_middle (t : ℝ) (hlo : 3/2 ≤ t) (hhi : t ≤ 3) :
    3*t^2*(t-1)^2 ≤ Real.exp (t-1)^2 * (-t^2+6*t-6) := by
  have hd : 0 ≤ -t^2+6*t-6 := by nlinarith [mul_nonneg (show 0 ≤ t-3/2 by linarith) (show 0 ≤ 3-t by linarith)]
  have he := Real.sum_le_exp_of_nonneg (show 0 ≤ 2*(t-1) by linarith) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hexp : Real.exp (2*(t-1)) = Real.exp (t-1)^2 := by rw [two_mul, Real.exp_add, sq]
  rw [hexp] at he
  linarith only [middle_poly t hlo hhi, mul_le_mul_of_nonneg_right he hd]

/-- The two weights majorize the absolute value of the cubic alternating
form after splitting the two orthogonal pairs into sums and differences. -/
theorem mass_weights (t : ℝ) (ht : 0 < t) :
    let a := 1-t
    let b := t*Real.sqrt 3/3
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 1 ≤ U*V ∧
      t*(U+V) ≤ 2*Real.exp (t-1) ∧
      t*(U*(a+b)^2+V*(a-b)^2) ≤ 2*Real.exp (t-1) := by
  intro a b
  let h : ℝ := Real.sqrt 3
  have hh : h^2 = 3 := Real.sq_sqrt (by norm_num)
  have hh0 : 0 < h := Real.sqrt_pos.2 (by norm_num)
  have he := Real.add_one_le_exp (t-1)
  have hlin : t ≤ Real.exp (t-1) := by linarith
  by_cases hs : t ≤ 3/2
  · refine ⟨1, 1, by norm_num, by norm_num, by norm_num, by linarith, ?_⟩
    have hid : (1:ℝ)*(a+b)^2+1*(a-b)^2 = 2*(1-2*t+4*t^2/3) := by
      change 1*((1-t)+t*h/3)^2+1*((1-t)-t*h/3)^2 = _
      linear_combination (2*t^2/9)*hh
    rw [hid]
    nlinarith only [hlin, mul_nonneg (sq_nonneg t) (show 0 ≤ 3/2-t by linarith)]
  by_cases hl : 3 ≤ t
  · refine ⟨2+h, 2-h, by positivity, by nlinarith, by nlinarith, ?_, ?_⟩
    · have hm := exp_large t hl
      nlinarith only [hm, mul_nonneg (sq_nonneg t) (show 0 ≤ t-3 by linarith)]
    · have hid : (2+h)*(a+b)^2+(2-h)*(a-b)^2 = 4*(1-t+t^2/3) := by
        change (2+h)*((1-t)+t*h/3)^2+(2-h)*((1-t)-t*h/3)^2 = _
        linear_combination (4*t^2/9+4*(1-t)*t/3)*hh
      rw [hid]
      linarith only [exp_large t hl]
  let r := (2*t-3)/((t-1)*h)
  let E := Real.exp (t-1)
  have hpos : 0 < t-1 := by linarith
  have hfrac : r*((t-1)*h) = 2*t-3 := div_mul_cancel₀ _ (mul_pos hpos hh0).ne'
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (mul_pos hpos hh0).le
  have hr1 : r ≤ 1 := by
    apply (div_le_one (mul_pos hpos hh0)).2
    have hge : 3/2 ≤ h := by nlinarith
    nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr hge), show t ≤ 3 by linarith]
  have hdelta : 3*(t-1)^2*(1-r^2) = -t^2+6*t-6 := by
    have hsq : 3*((t-1)*r)^2 = (2*t-3)^2 := by
      rw [← hfrac, ← hh]; ring
    nlinarith only [hsq]
  have hscale : t^2 ≤ E^2*(1-r^2) := by
    apply (le_of_mul_le_mul_left (a := 3*(t-1)^2) _ (by positivity))
    calc 3*(t-1)^2*t^2 ≤ E^2*(-t^2+6*t-6) := by
           linarith only [exp_middle t (le_of_not_ge hs) (le_of_not_ge hl)]
         _ = 3*(t-1)^2*(E^2*(1-r^2)) := by rw [← hdelta]; ring
  have hE : 0 < E := Real.exp_pos _
  refine ⟨E/t*(1+r), E/t*(1-r), by positivity,
    mul_nonneg (div_pos hE ht).le (sub_nonneg.mpr hr1), ?_, ?_, ?_⟩
  · apply (le_of_mul_le_mul_left (a := t^2) _ (sq_pos_of_pos ht))
    calc t^2*1 ≤ E^2*(1-r^2) := by simpa using hscale
         _ = t^2*(E/t*(1+r)*(E/t*(1-r))) := by field_simp; ring
  · change t*(E/t*(1+r)+E/t*(1-r)) ≤ 2*E
    apply le_of_eq; field_simp; ring
  · have hid : (1+r)*(a+b)^2+(1-r)*(a-b)^2 = 2 := by
      change (1+r)*((1-t)+t*h/3)^2+(1-r)*((1-t)-t*h/3)^2 = _
      linear_combination (2*t^2/9)*hh - (4*t/3)*hfrac
    calc t * (E/t*(1+r)*(a+b)^2+E/t*(1-r)*(a-b)^2) =
            E*((1+r)*(a+b)^2+(1-r)*(a-b)^2) := by field_simp
         _ ≤ 2*Real.exp (t-1) := by rw [hid]; change E*2 ≤ 2*E; linarith

end KrzyzCubic

end

section

namespace KrzyzCubic
open scoped ComplexConjugate InnerProductSpace

private def mix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℝ) (x p : H) : H := (x-p) + (k : ℂ) • p

private theorem mix_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℝ) (x p : H) (h : inner ℂ p (x-p) = 0) :
    ‖mix k x p‖^2 = ‖x-p‖^2 + k^2*‖p‖^2 := by
  have orth : inner ℂ ((k : ℂ) • p) (x-p) = 0 := by rw [inner_smul_left,h,mul_zero]
  have py := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  rw [add_comm ((k:ℂ) • p) (x-p)] at py
  simpa [mix, ← sq, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, add_comm (k^2*‖p‖^2)] using py

private theorem weighted_young (U V x y : ℝ) (hu : 0 ≤ U) (huv : 1 ≤ U*V) :
    2*x*y ≤ U*x^2 + V*y^2 := by
  have hu' : 0 < U := by
    by_contra! h
    have h0 : U = 0 := by linarith
    norm_num [h0] at huv
  apply le_of_mul_le_mul_left (a := U) _ hu'
  nlinarith only [sq_nonneg (U*x-y), mul_nonneg (sub_nonneg.mpr huv) (sq_nonneg y)]

theorem bilinear_of_weights {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t : ℝ) (ht : 0 < t)
    (weights : let a := 1-t
               let b := t*Real.sqrt 3/3
               ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ 1 ≤ U*V ∧
                 t*(U+V) ≤ 2*Real.exp (t-1) ∧
                 t*(U*(a+b)^2+V*(a-b)^2) ≤ 2*Real.exp (t-1))
    (x y p r : H) (hx : ‖x‖^2=t) (hy : ‖y‖^2=t)
    (hpx : inner ℂ p (x-p)=0) (hry : inner ℂ r (y-r)=0) :
    ‖inner ℂ x y - (t : ℂ)*(inner ℂ p y + inner ℂ x r) +
      (2/3 : ℂ)*(t : ℂ)^2*inner ℂ p r‖ ≤ Real.exp (t-1) := by
  let a := 1-t
  let b := t*Real.sqrt 3/3
  let z := inner ℂ x y - (t : ℂ)*(inner ℂ p y + inner ℂ x r) +
    (2/3 : ℂ)*(t : ℂ)^2*inner ℂ p r
  obtain ⟨U,V,hU,hV,hUV,h0,h1⟩ := weights
  change t*(U*(a+b)^2+V*(a-b)^2) ≤ _ at h1
  have budget (x p : H) (hn : ‖x‖^2=t) (ho : inner ℂ p (x-p)=0) :
      U*‖mix (a+b) x p‖^2 + V*‖mix (a-b) x p‖^2 ≤ 2*Real.exp (t-1) := by
    have split : ‖p‖^2 + ‖x-p‖^2 = t := by
      simpa [← sq,hn] using (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho).symm
    rw [mix_sq _ _ _ ho, mix_sq _ _ _ ho]
    apply le_of_mul_le_mul_left (a := t) _ ht
    nlinarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖x-p‖),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖p‖),
      congrArg (fun s => s*(2*Real.exp (t-1))) split]
  have form : inner ℂ (mix (a+b) x p) (mix (a-b) y r) +
      inner ℂ (mix (a-b) x p) (mix (a+b) y r) = (2 : ℂ)*z := by
    have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    simp only [mix,z,a,b,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_smul_right,Complex.ofReal_add,Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,Complex.ofReal_ofNat]
    simp only [map_add,map_sub,map_mul,map_div₀,map_one,map_ofNat,Complex.conj_ofReal]
    linear_combination (-2/9 : ℂ)*(t : ℂ)^2*inner ℂ p r*hs
  have hn := norm_add_le (inner ℂ (mix (a+b) x p) (mix (a-b) y r))
    (inner ℂ (mix (a-b) x p) (mix (a+b) y r))
  rw [form,norm_mul] at hn
  norm_num only [Complex.norm_ofNat] at hn
  have hA := norm_inner_le_norm (𝕜 := ℂ) (mix (a+b) x p) (mix (a-b) y r)
  have hB := norm_inner_le_norm (𝕜 := ℂ) (mix (a-b) x p) (mix (a+b) y r)
  have hC := weighted_young U V ‖mix (a+b) x p‖ ‖mix (a-b) y r‖ hU hUV
  have hD := weighted_young U V ‖mix (a+b) y r‖ ‖mix (a-b) x p‖ hU hUV
  change ‖z‖ ≤ _
  nlinarith only [hn,hA,hB,hC,hD,budget x p hx hpx,budget y r hy hry]

end KrzyzCubic

end

theorem OMA.solution : OMA.R_mo_297054_R1_H2_R1_H2_R1.H1 := by
  intro n m _ _ w u hw hu t q hmass _ hs
  have ht : 0 < t := by
    have hn : 0 ≤ t := Finset.sum_nonneg (fun i _ => hw i)
    by_contra! hh
    have hz := le_antisymm hh hn
    rw [hz, zero_mul] at hmass
    exact (Real.exp_pos _).not_gt hmass
  exact KrzyzLayers.cubic_of_bilinear w u t q hw hu ht rfl (fun _ => rfl) hs
    (KrzyzCubic.bilinear_of_weights t ht (KrzyzCubic.mass_weights t ht))
