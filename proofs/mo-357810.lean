import OMAStatements.S_mo_357810
import Mathlib.Analysis.Normed.Group.Tannery

namespace OMA.S_mo_357810

open Filter Finset

noncomputable section

lemma sum_cons (N : ℕ) (φ : (Fin (N+1) → Bool) → ℝ) :
    ∑ a, φ a = ∑ a : Fin N → Bool, φ (Fin.cons true a) + ∑ a : Fin N → Bool, φ (Fin.cons false a) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

lemma upCount_eq (N : ℕ) (a : Fin N → Bool) (l : ℕ) :
    upCount N a l = ∑ i : Fin N, if (i.val < l ∧ a i = true) then 1 else 0 := by
  unfold upCount
  rw [Finset.card_filter]

lemma upCount_cons (N : ℕ) (b : Bool) (a : Fin N → Bool) (l : ℕ) :
    upCount (N+1) (Fin.cons b a) (l+1) = (if b then 1 else 0) + upCount N a l := by
  rw [upCount_eq, upCount_eq, Fin.sum_univ_succ]
  congr 1
  · cases b <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    simp

lemma upCount_zero (N : ℕ) (a : Fin N → Bool) : upCount N a 0 = 0 := by
  rw [upCount_eq]; simp

lemma upCount_le (N : ℕ) (a : Fin N → Bool) (l : ℕ) : upCount N a l ≤ N := by
  unfold upCount
  exact (Finset.card_filter_le _ _).trans (by simp)

def pos (N : ℕ) (a : Fin N → Bool) (l : ℕ) : ℤ := 2 * (upCount N a l : ℤ) - (l : ℤ)

def wt (p : ℝ) (N : ℕ) (a : Fin N → Bool) : ℝ :=
  p ^ upCount N a N * (1-p) ^ (N - upCount N a N)

lemma pos_cons_true (N : ℕ) (a : Fin N → Bool) (l : ℕ) :
    pos (N+1) (Fin.cons true a) (l+1) = pos N a l + 1 := by
  unfold pos; rw [upCount_cons]; simp; ring

lemma pos_cons_false (N : ℕ) (a : Fin N → Bool) (l : ℕ) :
    pos (N+1) (Fin.cons false a) (l+1) = pos N a l - 1 := by
  unfold pos; rw [upCount_cons]; simp; ring

lemma pos_zero (N : ℕ) (a : Fin N → Bool) : pos N a 0 = 0 := by
  unfold pos; rw [upCount_zero]; simp

lemma wt_cons_true (p : ℝ) (N : ℕ) (a : Fin N → Bool) :
    wt p (N+1) (Fin.cons true a) = p * wt p N a := by
  unfold wt; rw [upCount_cons]; simp
  rw [show N + 1 - (1 + upCount N a N) = N - upCount N a N by omega]; ring

lemma wt_cons_false (p : ℝ) (N : ℕ) (a : Fin N → Bool) :
    wt p (N+1) (Fin.cons false a) = (1-p) * wt p N a := by
  unfold wt; rw [upCount_cons]; simp
  have := upCount_le N a N
  rw [show N + 1 - upCount N a N = (N - upCount N a N) + 1 by omega]; ring

lemma wt_sum (p : ℝ) (N : ℕ) : ∑ a : Fin N → Bool, wt p N a = 1 := by
  induction N with
  | zero => simp [wt, upCount_zero]
  | succ N ih =>
    rw [sum_cons]
    simp only [wt_cons_true, wt_cons_false, ← Finset.mul_sum, ih]
    ring

lemma wt_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) (a : Fin N → Bool) : 0 ≤ wt p N a := by
  unfold wt; have : 0 ≤ 1 - p := by linarith
  positivity

open Classical in
def K (p : ℝ) (x : ℤ) (N n m : ℕ) : ℝ :=
  ∑ a : Fin N → Bool, wt p N a * (if ∃ j ≤ m, 0 ≤ x + pos N a (n+j) then 1 else 0)

lemma K_succ (p : ℝ) (x : ℤ) (N n m : ℕ) :
    K p x (N+1) (n+1) m = p * K p (x+1) N n m + (1-p) * K p (x-1) N n m := by
  unfold K
  rw [sum_cons]
  have h1 : ∀ a : Fin N → Bool, (∃ j ≤ m, 0 ≤ x + pos (N+1) (Fin.cons true a) (n+1+j)) ↔
      (∃ j ≤ m, 0 ≤ (x+1) + pos N a (n+j)) := fun a => exists_congr fun j => and_congr_right fun _ => by
    rw [show n+1+j = (n+j)+1 by omega, pos_cons_true]; constructor <;> intro h <;> linarith
  have h2 : ∀ a : Fin N → Bool, (∃ j ≤ m, 0 ≤ x + pos (N+1) (Fin.cons false a) (n+1+j)) ↔
      (∃ j ≤ m, 0 ≤ (x-1) + pos N a (n+j)) := fun a => exists_congr fun j => and_congr_right fun _ => by
    rw [show n+1+j = (n+j)+1 by omega, pos_cons_false]; constructor <;> intro h <;> linarith
  simp only [h1, h2, wt_cons_true, wt_cons_false, Finset.mul_sum, mul_assoc]

lemma K_zero_zero (p : ℝ) (x : ℤ) (N : ℕ) : K p x N 0 0 = if 0 ≤ x then 1 else 0 := by
  unfold K
  have h : ∀ a : Fin N → Bool, (∃ j ≤ 0, 0 ≤ x + pos N a (0+j)) ↔ 0 ≤ x := fun a => by
    constructor
    · rintro ⟨j, hj, h⟩
      obtain rfl : j = 0 := by omega
      simpa [pos_zero] using h
    · intro h; exact ⟨0, le_refl _, by simpa [pos_zero] using h⟩
  simp only [h]
  split_ifs
  · simp [wt_sum]
  · simp

lemma K_zero_succ (p : ℝ) (x : ℤ) (N m : ℕ) :
    K p x (N+1) 0 (m+1) = if 0 ≤ x then 1 else p * K p (x+1) N 0 m + (1-p) * K p (x-1) N 0 m := by
  split_ifs with hx
  · unfold K
    have h : ∀ a : Fin (N+1) → Bool, (∃ j ≤ m+1, 0 ≤ x + pos (N+1) a (0+j)) :=
      fun a => ⟨0, by omega, by simpa [pos_zero] using hx⟩
    simp only [h, if_true, mul_one, wt_sum]
  · unfold K
    rw [sum_cons]
    have h1 : ∀ a : Fin N → Bool, (∃ j ≤ m+1, 0 ≤ x + pos (N+1) (Fin.cons true a) (0+j)) ↔
        (∃ j ≤ m, 0 ≤ (x+1) + pos N a (0+j)) := fun a => by
      constructor
      · rintro ⟨j, hj, h⟩
        rcases j with _ | j
        · simp [pos_zero] at h; omega
        · refine ⟨j, by omega, ?_⟩
          rw [show 0 + (j+1) = (0+j)+1 by omega, pos_cons_true] at h; linarith
      · rintro ⟨j, hj, h⟩
        refine ⟨j+1, by omega, ?_⟩
        rw [show 0 + (j+1) = (0+j)+1 by omega, pos_cons_true]; linarith
    have h2 : ∀ a : Fin N → Bool, (∃ j ≤ m+1, 0 ≤ x + pos (N+1) (Fin.cons false a) (0+j)) ↔
        (∃ j ≤ m, 0 ≤ (x-1) + pos N a (0+j)) := fun a => by
      constructor
      · rintro ⟨j, hj, h⟩
        rcases j with _ | j
        · simp [pos_zero] at h; omega
        · refine ⟨j, by omega, ?_⟩
          rw [show 0 + (j+1) = (0+j)+1 by omega, pos_cons_false] at h; linarith
      · rintro ⟨j, hj, h⟩
        refine ⟨j+1, by omega, ?_⟩
        rw [show 0 + (j+1) = (0+j)+1 by omega, pos_cons_false]; linarith
    simp only [h1, h2, wt_cons_true, wt_cons_false, Finset.mul_sum, mul_assoc]

lemma K_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : ℤ) (N n m : ℕ) : 0 ≤ K p x N n m := by
  unfold K
  apply Finset.sum_nonneg; intro a _
  apply mul_nonneg (wt_nonneg p hp hp1 N a); split_ifs <;> norm_num

lemma K_le_one (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : ℤ) (N n m : ℕ) : K p x N n m ≤ 1 := by
  unfold K
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (wt_sum p N).le
  have := wt_nonneg p hp hp1 N a
  split_ifs <;> nlinarith

lemma finiteHit_eq (p : ℝ) (n m : ℕ) : finiteHit p n m = K p 0 (n+m) n m := by
  unfold finiteHit K
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  have h : (∃ j, j ≤ m ∧ n + j ≤ 2 * upCount (n+m) a (n+j)) ↔
      (∃ j ≤ m, (0:ℤ) ≤ 0 + pos (n+m) a (n+j)) := by
    apply exists_congr; intro j; apply and_congr_right; intro _
    unfold pos; push_cast; omega
  by_cases hc : (∃ j, j ≤ m ∧ n + j ≤ 2 * upCount (n+m) a (n+j))
  · rw [if_pos hc, if_pos (h.mp hc)]; unfold wt; ring
  · rw [if_neg hc, if_neg (fun h' => hc (h.mpr h'))]; ring

def Lf (r : ℝ) (x : ℤ) : ℝ := if 0 ≤ x then 1 else r ^ (-x).toNat

lemma Lf_neg (r : ℝ) (n : ℕ) : Lf r (-(n:ℤ)) = r ^ n := by
  unfold Lf
  rcases n with _ | n
  · simp
  · rw [if_neg (by omega)]; congr 1

lemma H_bound (p : ℝ) (hp : 0 ≤ p) (hp2 : p < 1/2) (m : ℕ) (x : ℤ) :
    0 ≤ Lf (p/(1-p)) x - K p x m 0 m ∧
    Lf (p/(1-p)) x - K p x m 0 m ≤ (2*p*(1-p) + 1/2)^m * (1/(2*(1-p)))^((-x).toNat) := by
  have hq : 0 < 1 - p := by linarith
  have hv : 0 < 1/(2*(1-p)) := by positivity
  have hq0 : 1 - p ≠ 0 := hq.ne'
  have hθ : 0 ≤ 2*p*(1-p) + 1/2 := by nlinarith
  have hr : 0 ≤ p/(1-p) := by positivity
  have hrv : p/(1-p) ≤ 1/(2*(1-p)) := by
    rw [div_le_div_iff₀ hq (by positivity)]; nlinarith
  induction m generalizing x with
  | zero =>
    rw [K_zero_zero]
    unfold Lf
    split_ifs with hx
    · refine ⟨by simp, ?_⟩; simp only [sub_self, pow_zero, one_mul]; exact pow_nonneg hv.le _
    · simp only [pow_zero, one_mul, sub_zero]
      exact ⟨by positivity, pow_le_pow_left₀ hr hrv _⟩
  | succ m ih =>
    rw [K_zero_succ]
    by_cases hx : 0 ≤ x
    · rw [if_pos hx]; unfold Lf; rw [if_pos hx, sub_self]
      exact ⟨le_refl _, mul_nonneg (pow_nonneg hθ _) (pow_nonneg hv.le _)⟩
    · rw [if_neg hx]
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = -((n:ℤ)+1) := ⟨(-x-1).toNat, by omega⟩
      have e0 : Lf (p/(1-p)) (-((n:ℤ)+1)) = (p/(1-p))^(n+1) := by
        rw [← Lf_neg]; push_cast; rfl
      have e1 : Lf (p/(1-p)) (-((n:ℤ)+1) + 1) = (p/(1-p))^n := by
        rw [← Lf_neg]; congr 1; ring
      have e2 : Lf (p/(1-p)) (-((n:ℤ)+1) - 1) = (p/(1-p))^(n+2) := by
        rw [← Lf_neg]; congr 1
      obtain ⟨a1, b1⟩ := ih (-((n:ℤ)+1) + 1)
      obtain ⟨a2, b2⟩ := ih (-((n:ℤ)+1) - 1)
      rw [e1] at a1 b1; rw [e2] at a2 b2; rw [e0]
      have t0 : (-(-((n:ℤ)+1))).toNat = n+1 := by omega
      have t1 : (-(-((n:ℤ)+1) + 1)).toNat = n := by omega
      have t2 : (-(-((n:ℤ)+1) - 1)).toNat = n+2 := by omega
      rw [t1] at b1; rw [t2] at b2; rw [t0]
      have hr' : p/(1-p) * (1-p) = p := div_mul_cancel₀ _ hq0
      have hv' : 1/(2*(1-p)) * (2*(1-p)) = 1 := div_mul_cancel₀ _ (by positivity)
      have harm : (p/(1-p))^(n+1) = p * (p/(1-p))^n + (1-p) * (p/(1-p))^(n+2) := by
        linear_combination ((p/(1-p))^n * (1 - p/(1-p))) * hr'
      have ev : (2*p*(1-p) + 1/2)^(m+1) * (1/(2*(1-p)))^(n+1) =
          p * ((2*p*(1-p) + 1/2)^m * (1/(2*(1-p)))^n) +
          (1-p) * ((2*p*(1-p) + 1/2)^m * (1/(2*(1-p)))^(n+2)) := by
        linear_combination ((2*p*(1-p) + 1/2)^m * (1/(2*(1-p)))^n * (p - (1/(2*(1-p)))/2)) * hv'
      constructor
      · nlinarith [mul_nonneg hp a1, mul_nonneg hq.le a2]
      · nlinarith [mul_le_mul_of_nonneg_left b1 hp, mul_le_mul_of_nonneg_left b2 hq.le]

lemma H_tendsto (p : ℝ) (hp : 0 ≤ p) (hp2 : p < 1/2) (x : ℤ) :
    Tendsto (fun m => K p x m 0 m) atTop (nhds (Lf (p/(1-p)) x)) := by
  have hθ0 : 0 ≤ 2*p*(1-p) + 1/2 := by nlinarith
  have hθ1 : 2*p*(1-p) + 1/2 < 1 := by nlinarith
  have hD : Tendsto (fun m => Lf (p/(1-p)) x - K p x m 0 m) atTop (nhds 0) := by
    apply squeeze_zero (fun m => (H_bound p hp hp2 m x).1) (fun m => (H_bound p hp hp2 m x).2)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const
      ((1/(2*(1-p)))^((-x).toNat))
  have := (tendsto_const_nhds (x := Lf (p/(1-p)) x)).sub hD
  simpa using this

def Bs (p : ℝ) (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * p^k * (1-p)^(n-k) * f k

lemma Bs_succ (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    Bs p (n+1) f = p * Bs p n (fun k => f (k+1)) + (1-p) * Bs p n f := by
  have hsplit : ∀ k ∈ range (n+1), ((n+1).choose (k+1) : ℝ) * p^(k+1) * (1-p)^(n+1-(k+1)) * f (k+1)
      = p * ((n.choose k : ℝ) * p^k * (1-p)^(n-k) * f (k+1)) +
        (n.choose (k+1) : ℝ) * p^(k+1) * (1-p)^(n-k) * f (k+1) := by
    intro k _
    rw [Nat.choose_succ_succ, show n+1-(k+1) = n-k by omega]; push_cast; ring
  have hL : Bs p (n+1) f = p * Bs p n (fun k => f (k+1)) +
      ∑ k ∈ range n, (n.choose (k+1) : ℝ) * p^(k+1) * (1-p)^(n-k) * f (k+1) + (1-p)^(n+1) * f 0 := by
    unfold Bs
    rw [sum_range_succ', sum_congr rfl hsplit, sum_add_distrib, ← mul_sum,
      sum_range_succ (fun k => (n.choose (k+1) : ℝ) * p^(k+1) * (1-p)^(n-k) * f (k+1)),
      Nat.choose_succ_self]
    simp
  have hR : Bs p n f = ∑ k ∈ range n, (n.choose (k+1) : ℝ) * p^(k+1) * (1-p)^(n-(k+1)) * f (k+1)
      + (1-p)^n * f 0 := by
    unfold Bs
    rw [sum_range_succ']
    simp
  have h2 : ∑ k ∈ range n, (n.choose (k+1) : ℝ) * p^(k+1) * (1-p)^(n-k) * f (k+1) =
      (1-p) * ∑ k ∈ range n, (n.choose (k+1) : ℝ) * p^(k+1) * (1-p)^(n-(k+1)) * f (k+1) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    rw [show n - k = n - (k+1) + 1 by omega]; ring
  rw [hL, hR, h2]; ring

def Phi (p : ℝ) (n : ℕ) (x : ℤ) : ℝ :=
  Bs p n (fun k => Lf (p/(1-p)) (x + 2*(k:ℤ) - (n:ℤ)))

lemma Phi_zero (p : ℝ) (x : ℤ) : Phi p 0 x = Lf (p/(1-p)) x := by
  simp [Phi, Bs]

lemma Phi_succ (p : ℝ) (n : ℕ) (x : ℤ) :
    Phi p (n+1) x = p * Phi p n (x+1) + (1-p) * Phi p n (x-1) := by
  unfold Phi
  rw [Bs_succ]
  congr 3
  · funext k; congr 1; push_cast; ring
  · funext k; congr 1; push_cast; ring

lemma K_tendsto (p : ℝ) (hp : 0 ≤ p) (hp2 : p < 1/2) (n : ℕ) (x : ℤ) :
    Tendsto (fun m => K p x (n+m) n m) atTop (nhds (Phi p n x)) := by
  induction n generalizing x with
  | zero =>
    rw [Phi_zero]; simpa using H_tendsto p hp hp2 x
  | succ n ih =>
    have e : (fun m => K p x (n+1+m) (n+1) m) =
        fun m => p * K p (x+1) (n+m) n m + (1-p) * K p (x-1) (n+m) n m := by
      funext m; rw [show n+1+m = (n+m)+1 by omega, K_succ]
    rw [e, Phi_succ]
    exact ((ih (x+1)).const_mul p).add ((ih (x-1)).const_mul (1-p))

lemma Phi_endpoint (p : ℝ) (_hp : 0 ≤ p) (hp2 : p < 1/2) (n : ℕ) :
    Phi p n 0 = endpointExpression p n := by
  have hq0 : 1 - p ≠ 0 := by intro h; linarith
  set T : ℕ → ℝ := fun k => (n.choose k : ℝ) * p^k * (1-p)^(n-k) with hT
  have hPhi : Phi p n 0 = ∑ k ∈ range (n+1),
      ((if n ≤ 2*k then T k else 0) + (if 2*k < n then T k * (p/(1-p))^(n-2*k) else 0)) := by
    unfold Phi Bs
    apply sum_congr rfl; intro k _
    dsimp only [Lf]
    by_cases h : n ≤ 2*k
    · rw [if_pos (by omega), if_pos h, if_neg (by omega)]; simp [hT]
    · rw [if_neg (by omega), if_neg h, if_pos (by omega)]
      rw [show (-(0 + 2*(k:ℤ) - (n:ℤ))).toNat = n - 2*k by omega]
      simp only [hT]; ring
  have hrefl : ∑ k ∈ range (n+1), (if 2*k < n then T k * (p/(1-p))^(n-2*k) else 0) =
      ∑ k ∈ range (n+1), (if n < 2*k then T k else 0) := by
    rw [← sum_range_reflect (fun k => if n < 2*k then T k else 0) (n+1)]
    apply sum_congr rfl; intro k hk
    rw [mem_range] at hk
    simp only [Nat.add_sub_cancel]
    by_cases h : 2*k < n
    · rw [if_pos h, if_pos (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, n = 2*k + d := ⟨n - 2*k, by omega⟩
      simp only [hT]
      rw [Nat.choose_symm (by omega), show n - (n-k) = k by omega, show n - 2*k = d by omega,
        show n - k = k + d by omega, pow_add, pow_add, div_pow]
      field_simp
    · rw [if_neg h, if_neg (by omega)]
  rw [hPhi, sum_add_distrib, hrefl, ← sum_add_distrib]
  unfold endpointExpression
  apply sum_congr rfl; intro k _
  simp only [hT]
  by_cases h1 : n = 2*k
  · rw [if_pos h1, if_pos (by omega), if_neg (by omega)]; ring
  · by_cases h2 : n < 2*k
    · rw [if_neg h1, if_pos h2, if_pos (by omega), if_pos h2]; ring
    · rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg h2]; ring

end

end OMA.S_mo_357810

theorem OMA.solution : type_of% @OMA.S_mo_357810.main := by
  intro p t hp hp2 ht
  open OMA.S_mo_357810 in
  apply tendsto_tsum_of_dominated_convergence (bound := fun n => poissonMass t n)
  · have : (fun n => poissonMass t n) = fun n => Real.exp (-t) * (t^n / (n.factorial : ℝ)) := by
      funext n; unfold poissonMass; ring
    rw [this]; exact (Real.summable_pow_div_factorial t).mul_left _
  · intro n
    have e : (fun m => poissonMass t n * finiteHit p n m) =
        fun m => poissonMass t n * K p 0 (n+m) n m := by
      funext m; rw [finiteHit_eq]
    rw [e, ← Phi_endpoint p hp hp2 n]
    exact (K_tendsto p hp hp2 n 0).const_mul _
  · refine Filter.Eventually.of_forall fun m n => ?_
    have h0 : 0 ≤ poissonMass t n := by unfold poissonMass; positivity
    rw [finiteHit_eq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (K_nonneg p hp (by linarith) _ _ _ _))]
    exact mul_le_of_le_one_right h0 (K_le_one p hp (by linarith) _ _ _ _)
