import OMAStatements.S_oeis_a341672
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A341672. Recover individual layers using one-sided regularity.
namespace OMA.R_oeis_a341672_R1
open OMA.S_oeis_a341672 Finset Filter
open scoped Topology Classical
noncomputable section

/-- Quadratic volume growth of reachable balls. No shortest paths occur here. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
    |({c : ℤ × ℤ | ∃ j < n, R j c}.ncard : ℝ) - 2 * (n:ℝ)^2| ≤ e * (n:ℝ)^2

/-- Short multiplicative windows have no large downward jumps.
This condition does not specify the leading constant. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, |(m:ℝ) - n| ≤ r*n →
      (n ≤ m → (a n:ℝ) ≤ a m + e*n) ∧ (m ≤ n → (a m:ℝ) ≤ a n + e*n)

lemma radius {n : ℕ} {c : ℤ × ℤ} (h : R n c) :
    c ∈ Set.Icc (-(n:ℤ), -(n:ℤ)) ((n:ℤ), (n:ℤ)) := by
  induction n generalizing c with
  | zero => simp [R] at h; simp [h]
  | succ n ih =>
    rw [R] at h
    obtain ⟨d,hu,_,hr⟩ := h
    have w := ih hr
    rw [Set.mem_Icc] at w ⊢
    unfold adj at hu
    change ((-(n:ℤ) ≤ d.1 ∧ -(n:ℤ) ≤ d.2) ∧ d.1 ≤ n ∧ d.2 ≤ n) at w
    change ((-((n+1:ℕ):ℤ) ≤ c.1 ∧ -((n+1:ℕ):ℤ) ≤ c.2) ∧
      c.1 ≤ ((n+1:ℕ):ℤ) ∧ c.2 ≤ ((n+1:ℕ):ℤ))
    omega

lemma volume (n : ℕ) :
    ({c : ℤ × ℤ | ∃ j < n, R j c}.ncard : ℝ) = ∑ j ∈ range n, (a j:ℝ) := by
  let B (k : ℕ) := {c : ℤ × ℤ | ∃ j < k, R j c}
  have fin (k : ℕ) : (B k).Finite := by
    apply (Set.finite_Icc (-(k:ℤ), -(k:ℤ)) ((k:ℤ),(k:ℤ))).subset
    rintro c ⟨j,hj,hr⟩
    have w := Set.mem_Icc.mp (radius hr)
    exact Set.mem_Icc.mpr ⟨le_trans (show (-(k:ℤ),-(k:ℤ)) ≤ (-(j:ℤ),-(j:ℤ))
      from ⟨by dsimp; omega,by dsimp; omega⟩) w.1,le_trans w.2 ⟨by dsimp; omega, by dsimp; omega⟩⟩
  change ((B n).ncard:ℝ) = _
  induction n with
  | zero => simp [B]
  | succ n ih =>
    let D := {c : ℤ × ℤ | R n c ∧ ∀ m < n, ¬ R m c}
    have e : B (n+1) = B n ∪ D := by
      ext c
      simp only [B,D,Set.mem_union,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j,hj,h⟩
        by_cases t : ∃ m < n, R m c
        · exact Or.inl t
        right
        have : j = n := by
          by_contra hn
          exact t ⟨j,by omega,h⟩
        exact ⟨this ▸ h,fun m hm hr => t ⟨m,hm,hr⟩⟩
      · rintro (⟨j,hj,h⟩|h)
        · exact ⟨j,by omega,h⟩
        · exact ⟨n,by omega,h.1⟩
    have hd : Disjoint (B n) D := by
      rw [Set.disjoint_left]
      rintro c ⟨j,hj,h⟩ u
      exact u.2 j hj h
    have fd : D.Finite := (fin (n+1)).subset (by rw [e]; exact Set.subset_union_right)
    rw [e,Set.ncard_union_eq hd (fin n) fd,Nat.cast_add,ih,sum_range_succ]
    rfl

lemma trap (x k y A B C e d : ℝ) (hx : 0 < x) (he : 0 < e) (hd : 0 < d)
    (hk : d*x/2 ≤ k) (ks : k ≤ e*x/8) (kx : k ≤ x)
    (ha : |A - 2*(x-k)^2| ≤ d*e/64 * (x-k)^2)
    (hb : |B - 2*x^2| ≤ d*e/64 * x^2)
    (hc : |C - 2*(x+k)^2| ≤ d*e/64 * (x+k)^2)
    (hu : k*(y-e/4*x) ≤ C-B) (hl : B-A ≤ k*(y+e/4*x)) :
    |y/x - 4| < e := by
  have pk : 0 < k := lt_of_lt_of_le (by positivity) hk
  have ma := mul_le_mul_of_nonneg_left (show (x-k)^2 ≤ x^2 by nlinarith)
    (show 0 ≤ d*e/64 by positivity)
  have mc := mul_le_mul_of_nonneg_left (show (x+k)^2 ≤ 4*x^2 by nlinarith)
    (show 0 ≤ d*e/64 by positivity)
  have s := mul_le_mul_of_nonneg_right ks pk.le
  have t := mul_le_mul_of_nonneg_right hk (show 0 ≤ e*x by positivity)
  have p : 0 < e*x*k := by positivity
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hx,div_lt_iff₀ hx]
  constructor
  · apply lt_of_mul_lt_mul_left _ pk.le
    linarith only [ma,(abs_le.mp ha).2,(abs_le.mp hb).1,hl,s,t,p]
  · apply lt_of_mul_lt_mul_left _ pk.le
    linarith only [mc,(abs_le.mp hc).2,(abs_le.mp hb).1,hu,s,t,p]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341672.main := by
  intro grow slow
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨r,hr,reg⟩ := slow (e/4) (by positivity)
  let d := min (min r (e/8)) (1/2)
  have hd : 0 < d := by unfold d; positivity
  have dr : d ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have de : d ≤ e/8 := (min_le_left _ _).trans (min_le_right _ _)
  have dh : d ≤ 1/2 := min_le_right _ _
  obtain ⟨N,hN⟩ := eventually_atTop.1 (grow (d*e/64) (by positivity))
  let S (n : ℕ) := ∑ i ∈ range n, (a i : ℝ)
  have approx (m : ℕ) (hm : N ≤ m) :
      |S m - 2*(m:ℝ)^2| ≤ d*e/64 * (m:ℝ)^2 := by
    have h := hN m hm
    rw [volume] at h
    exact h
  filter_upwards [reg,eventually_ge_atTop (2*N+1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/d))] with n h hn ht
  rw [Real.dist_eq]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let k := ⌊d*n⌋₊
  have ks : (k:ℝ) ≤ d*n := Nat.floor_le (by positivity)
  have kl : d*n/2 ≤ (k:ℝ) := by
    change 2/d ≤ (n:ℝ) at ht
    change d*n/2 ≤ (⌊d*n⌋₊:ℝ)
    linarith [(div_le_iff₀ hd).mp ht,Nat.lt_floor_add_one (d*n)]
  have kh : 2*k ≤ n := by
    have : 2*(k:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have kr : (k:ℝ) ≤ r*n := ks.trans (mul_le_mul_of_nonneg_right dr hn'.le)
  have sub : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub (by omega)
  apply trap n k (a n) (S (n-k)) (S n) (S (n+k)) e d hn' he hd kl
  · nlinarith
  · exact_mod_cast (show k ≤ n by omega)
  · rw [← sub]; exact approx _ (by omega)
  · exact approx _ (by omega)
  · simpa only [Nat.cast_add] using approx (n+k) (by omega)
  · have hh : ∑ _i ∈ Ico n (n+k), ((a n:ℝ)-e/4*n) ≤
        ∑ i ∈ Ico n (n+k), (a i:ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨p,q⟩ := mem_Ico.mp hi
      have l : (n:ℝ) ≤ i := by exact_mod_cast p
      have u : (i:ℝ) < (n:ℝ)+k := by exact_mod_cast q
      exact sub_le_iff_le_add.mpr ((h i (abs_le.mpr (by constructor <;> linarith))).1 p)
    rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,
      sum_Ico_eq_sub _ (by omega)] at hh
    exact hh
  · have hh : ∑ i ∈ Ico (n-k) n, (a i:ℝ) ≤
        ∑ _i ∈ Ico (n-k) n, ((a n:ℝ)+e/4*n) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨p,q⟩ := mem_Ico.mp hi
      have l : ((n-k:ℕ):ℝ) ≤ i := by exact_mod_cast p
      have u : (i:ℝ) < n := by exact_mod_cast q
      exact (h i (abs_le.mpr (by constructor <;> linarith))).2 q.le
    rw [sum_const,Nat.card_Ico,show n-(n-k) = k by omega,nsmul_eq_mul,
      sum_Ico_eq_sub _ (by omega)] at hh
    exact hh

end
end OMA.R_oeis_a341672_R1
