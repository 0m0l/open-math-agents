import OMAStatements.S_finance_gambler_ruin_scaling_conjecture
/-!
# Scaling in the three-player gambler's ruin problem

Diaconis and Ethier, Gambler's Ruin and the ICM, Conjecture 4.2(a).
https://arxiv.org/abs/2011.07610
Statement by @SkylerIreland. Proof by @brownjasonlee with Codex.

Relabel by elimination order. Compare the discrete Dirichlet problem with a
scale-invariant angular function corrected by the imaginary parts of powers
6, 12 and 18. Sixth roots of unity give an exact formula for its mean defect.
On the half of the triangle where the first stake exceeds the second, the
error lies between -8 and 388 millionths. Reflection handles the other half.
This proves the uniform claim for all integer stakes, independently of any
asymptotic approximation or convergence rate.
-/

noncomputable section
namespace Ruin

def mean (f : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) : ℝ :=
 (f (a+1) b (c-1) + f (a-1) b (c+1) + f a (b+1) (c-1) + f a (b-1) (c+1)
    + f (a+1) (b-1) c + f (a-1) (b+1) c) / 6

def ω : ℂ := (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
def z (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * ω
def U (a b : ℝ) : ℝ := a^2 + a*b + b^2
def R (a b : ℝ) : ℝ := (z a b ^ 6).re
def J (a b : ℝ) : ℝ := (z a b ^ 6).im
def poly (w : ℂ) (N : ℝ) : ℝ :=
 (0.05986035 * (w^6).im / N^6 - 0.00113615 * (w^12).im / N^12 +
    0.00002737 * (w^18).im / N^18) / Real.sqrt 3
def H (a b N : ℝ) : ℝ := 3 * (z a b).arg / Real.pi - b / N + poly (z a b) N
def alpha (n : ℕ) : ℝ := if n ≤ 8 then 0 else if n ≤ 11 then 1/5 else 5/4

end Ruin
end

noncomputable section
namespace Ruin

def delta (F : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
 (F (a+1) b + F (a-1) b + F a (b+1) + F a (b-1) + F (a+1) (b-1) + F (a-1) (b+1))/6 - F a b

def D0 (a b : ℝ) := delta (fun x y => 3 * (z x y).arg / Real.pi) a b
def DP (a b N : ℝ) := delta (fun x y => poly (z x y) N) a b

end Ruin
end

noncomputable section

namespace Ruin
open OMA.S_finance_gambler_ruin_scaling_conjecture
open Filter Topology

private theorem win2_bounds (t y z : ℕ) :
    0 ≤ win2 t y z ∧ win2 t y z ≤ 1 := by
  induction t generalizing y z with
  | zero => rw [win2]; split <;> norm_num
  | succ t ih =>
    rw [win2]
    split
    · norm_num
    split
    · norm_num
    have a := ih (y - 1) (z + 1)
    have b := ih (y + 1) (z - 1)
    constructor <;> linarith

private theorem win2_incr (t y z : ℕ) :
    win2 t y z ≤ win2 (t+1) y z := by
  induction t generalizing y z with
  | zero =>
    rw [win2]
    split
    · rename_i h
      simp [win2, h]
    · exact (win2_bounds _ _ _).1
  | succ t ih =>
    simp only [win2]
    split
    · exact le_rfl
    split
    · exact le_rfl
    exact div_le_div_of_nonneg_right (add_le_add (ih _ _) (ih _ _)) (by norm_num)

private noncomputable def Win (y z : ℕ) : ℝ := ⨆ t, win2 t y z

private theorem win2_limit (y z : ℕ) :
    Tendsto (fun t => win2 t y z) atTop (𝓝 (Win y z)) := by
  apply tendsto_atTop_ciSup
  · exact monotone_nat_of_le_succ (fun t => win2_incr t y z)
  · exact ⟨1, by rintro _ ⟨t, rfl⟩; exact (win2_bounds t y z).2⟩

private theorem Win_step (y z : ℕ) (hy : y ≠ 0) (hz : z ≠ 0) :
    Win y z = (Win (y-1) (z+1) + Win (y+1) (z-1)) / 2 := by
  have lim := (win2_limit y z).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique lim
  simpa only [Function.comp_def, win2, if_neg hy, if_neg hz] using
    ((win2_limit (y-1) (z+1)).add (win2_limit (y+1) (z-1))).div_const 2

private theorem Win_zero_left (z : ℕ) : Win 0 z = 1 := by
  have lim := (win2_limit 0 z).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique lim (by simpa only [Function.comp_def, win2, if_true]
    using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))

private theorem Win_zero_right (y : ℕ) (hy : y ≠ 0) : Win y 0 = 0 := by
  have lim := (win2_limit y 0).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique lim (by simpa only [Function.comp_def, win2, if_neg hy, if_true]
    using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

private theorem Win_delta (y z : ℕ) :
    Win (y+1) z - Win y (z+1) = Win 1 (y+z) - 1 := by
  induction y generalizing z with
  | zero => simp [Win_zero_left]
  | succ y ih =>
    have step := Win_step (y+1) (z+1) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    rw [Nat.succ_sub_one, Nat.succ_sub_one] at step
    rw [show y + 1 + z = y + (z + 1) by omega]
    linarith [ih (z+1)]

private theorem Win_linear (y z : ℕ) :
    Win y z = 1 + y * (Win 1 (y+z-1) - 1) := by
  induction y generalizing z with
  | zero => simp [Win_zero_left]
  | succ y ih =>
    have h := ih (z+1)
    rw [show y + (z+1) - 1 = y + z by omega] at h
    rw [show y + 1 + z - 1 = y + z by omega, Nat.cast_succ]
    linarith [Win_delta y z]

private theorem Win_eval (y z : ℕ) (h : 0 < y+z) :
    Win y z = (z : ℝ) / (y + z) := by
  have he := Win_linear (y+z) 0
  rw [Win_zero_right _ (by omega), Nat.add_zero, Nat.cast_add] at he
  have hpos : (0 : ℝ) < y + z := by exact_mod_cast h
  rw [Win_linear, eq_div_iff hpos.ne']
  linear_combination -(y : ℝ) * he

private def arrange (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℕ) (i : Fin 3) : ℕ :=
  x (σ.symm i)

private def aux (σ : Equiv.Perm (Fin 3)) (t a b c : ℕ) : ℝ :=
  order3 σ t (arrange σ ![a, b, c])

def p (σ : Equiv.Perm (Fin 3)) (a b c : ℕ) : ℝ := ⨆ t, aux σ t a b c

theorem pP (σ : Equiv.Perm (Fin 3)) (A B C : ℕ) :
    p σ (![A,B,C] (σ 0)) (![A,B,C] (σ 1)) (![A,B,C] (σ 2)) = P A B C σ := by
  have key (x : Fin 3 → ℕ) : arrange σ ![x (σ 0), x (σ 1), x (σ 2)] = x := by
    funext i
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j <;> simp [arrange]
  simp only [p, aux, key, P]

private theorem rearrange_sum (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, f (σ i) (σ j) := by
  rw [← Equiv.sum_comp σ (fun i => ∑ j, f i j)]
  exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp σ (f (σ i))).symm

private def tick (x : Fin 3 → ℕ) (i j l : Fin 3) : ℕ :=
  if l = i then x l - 1 else if l = j then x l + 1 else x l

private theorem tick_aux (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℕ)
    (t : ℕ) (i j : Fin 3) :
    order3 σ t (tick (arrange σ x) (σ i) (σ j)) =
      aux σ t (tick x i j 0) (tick x i j 1) (tick x i j 2) := by
  unfold aux
  congr 1
  funext l
  obtain ⟨k,rfl⟩ := σ.surjective l
  fin_cases k <;> simp [arrange, tick]

private theorem aux_zero (σ : Equiv.Perm (Fin 3)) (a b c : ℕ) :
    aux σ 0 a b c = 0 := by simp [aux, order3]

private theorem aux_step (σ : Equiv.Perm (Fin 3)) (t a b c : ℕ) :
    aux σ (t+1) a b c =
      if a = 0 then win2 t b c
      else if b = 0 ∨ c = 0 then 0
      else mean (aux σ t) a b c := by
  rw [aux, order3]
  have he (i : Fin 3) : arrange σ ![a,b,c] (σ i) = ![a,b,c] i := by simp [arrange]
  have v0 : ![a,b,c] (0 : Fin 3) = a := rfl
  have v1 : ![a,b,c] (1 : Fin 3) = b := rfl
  have v2 : ![a,b,c] (2 : Fin 3) = c := rfl
  simp only [he, v0, v1, v2]
  split
  · rfl
  split
  · rfl
  change (∑ i, ∑ j, if i = j then (0:ℝ) else
    order3 σ t (tick (arrange σ ![a,b,c]) i j) / 6) = _
  rw [rearrange_sum σ]
  simp only [tick_aux, Equiv.apply_eq_iff_eq, Fin.sum_univ_three]
  have u : (0 : Fin 3) ≠ 1 := by decide
  have v : (0 : Fin 3) ≠ 2 := by decide
  have w : (1 : Fin 3) ≠ 2 := by decide
  simp only [tick, if_true, if_neg u, if_neg v, if_neg w, if_neg u.symm, if_neg v.symm,
    if_neg w.symm, v0, v1, v2, zero_add, add_zero, mean, add_div]
  ac_rfl

private theorem mean_mono {f g : ℕ → ℕ → ℕ → ℝ} (a b c : ℕ)
    (h : ∀ i j k, f i j k ≤ g i j k) :
    mean f a b c ≤ mean g a b c := by
  unfold mean
  gcongr <;> apply h

private theorem mean_const (a b c : ℕ) (x : ℝ) :
    mean (fun _ _ _ => x) a b c = x := by unfold mean; ring

private theorem aux_bounds (σ : Equiv.Perm (Fin 3)) (t a b c : ℕ) :
    0 ≤ aux σ t a b c ∧ aux σ t a b c ≤ 1 := by
  induction t generalizing a b c with
  | zero => simp [aux_zero]
  | succ t ih =>
    rw [aux_step]
    split
    · exact win2_bounds t b c
    split
    · norm_num
    constructor
    · rw [← mean_const a b c 0]
      exact mean_mono _ _ _ fun i j k => (ih i j k).1
    · rw [← mean_const a b c 1]
      exact mean_mono _ _ _ fun i j k => (ih i j k).2

private theorem aux_incr (σ : Equiv.Perm (Fin 3)) (t a b c : ℕ) :
    aux σ t a b c ≤ aux σ (t+1) a b c := by
  induction t generalizing a b c with
  | zero => rw [aux_zero]; exact (aux_bounds _ _ _ _ _).1
  | succ t ih =>
    rw [aux_step σ (t+1), aux_step σ t]
    split
    · exact win2_incr t b c
    split
    · exact le_rfl
    exact mean_mono _ _ _ ih

private theorem aux_limit (σ : Equiv.Perm (Fin 3)) (a b c : ℕ) :
    Tendsto (fun t => aux σ t a b c) atTop (𝓝 (p σ a b c)) := by
  apply tendsto_atTop_ciSup
  · exact monotone_nat_of_le_succ (fun t => aux_incr σ t a b c)
  · exact ⟨1, by rintro _ ⟨t, rfl⟩; exact (aux_bounds σ t a b c).2⟩

theorem pMean (σ : Equiv.Perm (Fin 3)) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : p σ a b c = mean (p σ) a b c := by
  have lim := (aux_limit σ a b c).comp (tendsto_add_atTop_nat 1)
  have hz : ¬(b = 0 ∨ c = 0) := by omega
  apply tendsto_nhds_unique lim
  simp only [Function.comp_def, aux_step, if_neg ha.ne', if_neg hz, mean]
  exact (((((aux_limit σ _ _ _).add (aux_limit σ _ _ _)).add (aux_limit σ _ _ _)).add
    (aux_limit σ _ _ _)).add (aux_limit σ _ _ _) |>.add (aux_limit σ _ _ _)).div_const 6

theorem pLeft (σ : Equiv.Perm (Fin 3)) {b c : ℕ} (hb : 0 < b)
    (hc : 0 < c) : p σ 0 b c = (c : ℝ) / (b + c) := by
  have lim := (aux_limit σ 0 b c).comp (tendsto_add_atTop_nat 1)
  rw [← Win_eval b c (by omega)]
  apply tendsto_nhds_unique lim
  simpa only [Function.comp_def, aux_step, if_true] using win2_limit b c

theorem pBottom (σ : Equiv.Perm (Fin 3)) {a c : ℕ} (ha : 0 < a)
    (_hc : 0 < c) : p σ a 0 c = 0 := by
  have lim := (aux_limit σ a 0 c).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique lim
  simp only [Function.comp_def, aux_step, if_neg ha.ne', true_or, if_true]
  exact tendsto_const_nhds

theorem pRight (σ : Equiv.Perm (Fin 3)) {a b : ℕ} (ha : 0 < a)
    (_hb : 0 < b) : p σ a b 0 = 0 := by
  have lim := (aux_limit σ a b 0).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique lim
  simp only [Function.comp_def, aux_step, if_neg ha.ne', or_true, if_true]
  exact tendsto_const_nhds

/-- No positive maximum can occur: propagate an interior maximum towards a = 0. -/
private theorem harmonic_nonpos (N : ℕ) (f : ℕ → ℕ → ℕ → ℝ)
    (edge : ∀ i j k, i+j+k = N → 0 < i+j → 0 < i+k → 0 < j+k →
      (i = 0 ∨ j = 0 ∨ k = 0) → f i j k = 0)
    (step : ∀ i j k, i+j+k = N → 0 < i → 0 < j → 0 < k → f i j k = mean f i j k)
    (a b c : ℕ) (h : a+b+c=N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    f a b c ≤ 0 := by
  let D := Finset.range (N+1)
  let S := (D ×ˢ D ×ˢ D).filter (fun t => t.1+t.2.1+t.2.2=N ∧
    0 < t.1+t.2.1 ∧ 0 < t.1+t.2.2 ∧ 0 < t.2.1+t.2.2)
  have mem (i j k : ℕ) : (i,j,k) ∈ S ↔
      i+j+k=N ∧ 0 < i+j ∧ 0 < i+k ∧ 0 < j+k := by
    simp only [S, D, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hS : S.Nonempty := ⟨(a,b,c), (mem a b c).2 (by omega)⟩
  obtain ⟨⟨x,y,z⟩, xyz, maxim⟩ := Finset.exists_max_image S
    (fun t => f t.1 t.2.1 t.2.2) hS
  let M := f x y z
  have ml (i j k : ℕ) (hi : i+j+k=N) (hj : 0 < i+j) (hk : 0 < i+k)
      (hl : 0 < j+k) : f i j k ≤ M :=
    maxim (i,j,k) ((mem i j k).2 ⟨hi,hj,hk,hl⟩)
  have deduce (i j k : ℕ) (hin : (i,j,k) ∈ S) (eq : f i j k = M) : M ≤ 0 := by
    rw [mem] at hin
    induction i generalizing j k with
    | zero =>
      rw [← eq, edge _ _ _ hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 (by simp)]
    | succ i ih =>
      by_cases hzero : j = 0 ∨ k = 0
      · rw [← eq, edge _ _ _ hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 (Or.inr hzero)]
      have hm := step (i+1) j k hin.1 (by omega) (by omega) (by omega)
      unfold mean at hm
      rw [Nat.succ_sub_one] at hm
      apply ih j (k+1) (by omega)
      apply le_antisymm
      · apply ml <;> omega
      have a1 : f (i+1+1) j (k-1) ≤ M := by apply ml <;> omega
      have a2 : f (i+1) (j+1) (k-1) ≤ M := by apply ml <;> omega
      have a3 : f (i+1) (j-1) (k+1) ≤ M := by apply ml <;> omega
      have a4 : f (i+1+1) (j-1) k ≤ M := by apply ml <;> omega
      have a5 : f i (j+1) k ≤ M := by apply ml <;> omega
      linarith only [hm, eq, a1, a2, a3, a4, a5]
  exact le_trans (ml _ _ _ h (by omega) (by omega) (by omega)) (deduce x y z xyz rfl)

/-- Swapping the first two elimination labels partitions all ways for the third to win. -/
theorem pSwap (σ : Equiv.Perm (Fin 3)) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : p σ a b c + p σ b a c = (c : ℝ) / (a + b + c) := by
  let N := a + b + c
  let f : ℕ → ℕ → ℕ → ℝ := fun i j k => p σ i j k + p σ j i k - (k : ℝ) / N
  have edge (i j k : ℕ) (h : i+j+k=N) (hi : 0 < i+j) (hj : 0 < i+k)
      (hk : 0 < j+k) (hz : i=0 ∨ j=0 ∨ k=0) : f i j k = 0 := by
    unfold f
    rw [← h]
    rcases hz with rfl | rfl | rfl
    · rw [pLeft σ (by omega) (by omega), pBottom σ (by omega) (by omega)]
      simp
    · rw [pBottom σ (by omega) (by omega), pLeft σ (by omega) (by omega)]
      simp
    · rw [pRight σ (by omega) (by omega), pRight σ (by omega) (by omega)]
      simp
  have step (i j k : ℕ) (_h : i+j+k=N) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
      f i j k = mean f i j k := by
    change p σ i j k + p σ j i k - (k : ℝ) / N = _
    rw [pMean σ hi hj hk, pMean σ hj hi hk]
    simp only [mean, f, Nat.cast_add, Nat.cast_sub (Nat.succ_le_iff.mpr hk), Nat.cast_one]
    ring
  have negEdge (i j k : ℕ) (h : i+j+k=N) (hi : 0 < i+j) (hj : 0 < i+k)
      (hk : 0 < j+k) (hz : i=0 ∨ j=0 ∨ k=0) : -f i j k = 0 := by
    rw [edge i j k h hi hj hk hz, neg_zero]
  have negStep (i j k : ℕ) (h : i+j+k=N) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
      -f i j k = mean (fun x y z => -f x y z) i j k := by
    rw [step i j k h hi hj hk]
    unfold mean
    ring
  have upper := harmonic_nonpos N f edge step a b c rfl ha hb hc
  have lower := harmonic_nonpos N (fun i j k => -f i j k) negEdge negStep a b c rfl ha hb hc
  have result : f a b c = 0 := le_antisymm upper (neg_nonpos.mp lower)
  simpa only [f, N, Nat.cast_add, sub_eq_zero] using result

end Ruin
end

noncomputable section
namespace Ruin

private def roof (s : ℝ) : ℝ := 387 / 1000000 - (3/50) / s^4

private theorem roof_nonneg {s : ℝ} (hs : 6 ≤ s) : 0 ≤ roof s := by
  have h : (6:ℝ)^4 ≤ s^4 := by gcongr
  unfold roof
  rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < s^4)]
  linarith

private theorem roof_limit (s : ℝ) : roof s ≤ 387 / 1000000 :=
  sub_le_self _ (by positivity)

private theorem roof_curve {s : ℝ} (hs : 7 ≤ s) :
    (2/5) / s^6 < (2 * roof s - roof (s-1) - roof (s+1)) / 3 := by
  have hp : 0 < s := by linarith
  have hm : 0 < s-1 := by linarith
  have hc : 0 < 5*s^2 - 8 := by nlinarith
  have hd : 0 < 78*s^2 - 20 := by nlinarith
  rw [← sub_pos]
  convert (show 0 < (14 * s^4 * (5*s^2-8) + (78*s^2-20)) /
      (50 * s^6 * (s-1)^4 * (s+1)^4) from by positivity) using 1
  unfold roof
  field_simp
  ring

private theorem three_prod_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x+y+z)^3 := by
  have hh : 0 ≤ (x+y-2*z)^2 * (4*x+4*y+z) + 27*z*(x-y)^2 := by positivity
  linarith only [hh]

private def patch (a b : ℕ) : ℝ :=
  if (a,b) = (2,1) then 386 / 1000000
  else if (a,b) = (3,1) then 171 / 1000000
  else if (a,b) = (3,2) then 83 / 1000000
  else if (a,b) = (4,1) then 121 / 1000000
  else if (a,b) = (4,2) then 193 / 1000000
  else if (a,b) = (5,1) then 179 / 1000000
  else 0

private def cap (a b : ℕ) : ℝ :=
  if 7 ≤ a+b then roof (a+b : ℕ) else patch a b

private theorem cap_nonneg (a b : ℕ) : 0 ≤ cap a b := by
  unfold cap
  split
  · exact roof_nonneg (by exact_mod_cast (show 6 ≤ a+b by omega))
  · unfold patch
    split_ifs <;> norm_num

private theorem cap_bound (a b : ℕ) : cap a b ≤ 387 / 1000000 := by
  unfold cap
  split
  · exact roof_limit _
  · unfold patch
    split_ifs <;> norm_num

private theorem cap_le_roof {a b : ℕ} (hs : 6 ≤ a+b) :
    cap a b ≤ roof (a+b : ℕ) := by
  unfold cap
  split
  · exact le_rfl
  · have h : a+b = 6 := by omega
    have h' : (a,b) ≠ (2,1) := by simp; omega
    rw [h]
    unfold patch roof
    rw [if_neg h']
    split_ifs <;> norm_num

private def topB (a b : ℕ) : ℝ :=
  if b=0 ∨ a=b then 0 else if a<b then -cap b a else cap a b

private theorem topB_le_roof {a b : ℕ} (hs : 6 ≤ a+b) :
    topB a b ≤ roof (a+b : ℕ) := by
  have h := roof_nonneg (by exact_mod_cast hs : (6:ℝ) ≤ ↑(a+b : ℕ))
  unfold topB
  split_ifs
  · exact h
  · exact (neg_nonpos.mpr (cap_nonneg _ _)).trans h
  · exact cap_le_roof hs

private theorem peak {N : ℕ} (F : ℕ → ℕ → ℕ → ℝ)
    {x y z : ℕ} (hxy : y ≤ x) (hsum : x+y+z=N) :
    ∃ a b c : ℕ, b ≤ a ∧ a+b+c=N ∧ F x y z ≤ F a b c ∧
      ∀ i j k : ℕ, j ≤ i → i+j+k=N → F i j k ≤ F a b c := by
  let box := Finset.range (N+1)
  let S := (box ×ˢ box ×ˢ box).filter (fun p => p.2.1 ≤ p.1 ∧ p.1+p.2.1+p.2.2=N)
  have hm (i j k : ℕ) (hj : j ≤ i) (h : i+j+k=N) : (i,j,k) ∈ S := by
    simp [S, box]
    omega
  obtain ⟨⟨a,b,c⟩, habc, hm'⟩ := S.exists_max_image
      (fun p => F p.1 p.2.1 p.2.2) ⟨_,hm x y z hxy hsum⟩
  have hp : b ≤ a ∧ a+b+c=N := (Finset.mem_filter.mp habc).2
  exact ⟨a,b,c,hp.1,hp.2,hm' _ (hm _ _ _ hxy hsum),fun i j k hj h => hm' _ (hm i j k hj h)⟩

private theorem strictMP {N : ℕ} (F : ℕ → ℕ → ℕ → ℝ)
    (boundary : ∀ a b c : ℕ, b ≤ a → a+b+c=N → 0 < a → 0 < b+c →
      (b=0 ∨ c=0 ∨ b=a) → F a b c ≤ 0)
    (flip : ∀ a b c : ℕ, b < a → 0 < b → 0 < c → a+b+c=N →
      F a b c + F b a c ≤ 0)
    (law : ∀ a b c : ℕ, b < a → 0 < b → 0 < c → a+b+c=N → F a b c < mean F a b c)
    {x y v : ℕ} (hx : 0 < x) (hyv : 0 < y+v) (hxy : y ≤ x) (hsum : x+y+v=N) :
    F x y v ≤ 0 := by
  by_contra! hpos
  let G := fun a b c => if 0 < a ∧ 0 < b+c then F a b c else 0
  obtain ⟨a,b,c,hab,hs,hv,hm⟩ := peak G hxy hsum
  have hp : 0 < G a b c := (show 0 < G x y v from by simpa only [G,if_pos (And.intro hx hyv)] using hpos).trans_le hv
  have hp' : 0 < a ∧ 0 < b+c := by
    by_contra h
    simp only [G,if_neg h,lt_self_iff_false] at hp
  have hFa : G a b c = F a b c := if_pos hp'
  rw [hFa] at hp
  have hn : ¬ (b=0 ∨ c=0 ∨ b=a) := fun h =>
    (not_lt.mpr (boundary a b c hab hs hp'.1 hp'.2 h)) hp
  have hba : b < a := by omega
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hmax (i j k : ℕ) (hi : 0 < i) (hk : 0 < j+k) (hj : j ≤ i)
      (hn' : i+j+k=N) : F i j k ≤ F a b c := by
    have h := hm i j k hj hn'
    rw [hFa] at h
    simpa only [G,if_pos (And.intro hi hk)] using h
  have h1 := hmax (a+1) b (c-1) (by omega) (by omega) (by omega) (by omega)
  have h2 := hmax (a-1) b (c+1) (by omega) (by omega) (by omega) (by omega)
  have h3 := hmax a (b+1) (c-1) (by omega) (by omega) (by omega) (by omega)
  have h4 := hmax a (b-1) (c+1) (by omega) (by omega) (by omega) (by omega)
  have h5 := hmax (a+1) (b-1) c (by omega) (by omega) (by omega) (by omega)
  have h6 : F (a-1) (b+1) c ≤ F a b c := by
    by_cases h : b+1 ≤ a-1
    · exact hmax (a-1) (b+1) c (by omega) (by omega) h (by omega)
    rw [show a-1=b by omega,show b+1=a by omega]
    linarith only [flip a b c hba hb hc hs,hp]
  have hl := law a b c hba hb hc hs
  unfold mean at hl
  linarith only [h1,h2,h3,h4,h5,h6,hl]

private theorem top_large {a b : ℕ} (c : ℕ) (hb : 0 < b) (hba : b < a)
    (hs : 7 ≤ a+b) :
    (2/5) / (↑(a+b : ℕ) : ℝ)^6 < topB a b - mean (fun i j _ => topB i j) a b c := by
  have hh := roof_curve (show (7:ℝ) ≤ ↑(a+b : ℕ) by exact_mod_cast hs)
  have h1 := topB_le_roof (a:=a+1) (b:=b) (by omega)
  have h2 := topB_le_roof (a:=a-1) (b:=b) (by omega)
  have h3 := topB_le_roof (a:=a) (b:=b+1) (by omega)
  have h4 := topB_le_roof (a:=a) (b:=b-1) (by omega)
  have h5 := topB_le_roof (a:=a+1) (b:=b-1) (by omega)
  have h6 := topB_le_roof (a:=a-1) (b:=b+1) (by omega)
  rw [show a+1+b=a+b+1 by omega, Nat.cast_add (a+b) 1, Nat.cast_one] at h1
  rw [show a-1+b=a+b-1 by omega, Nat.cast_sub (by omega : 1 ≤ a+b), Nat.cast_one] at h2
  rw [show a+(b+1)=a+b+1 by omega, Nat.cast_add (a+b) 1, Nat.cast_one] at h3
  rw [show a+(b-1)=a+b-1 by omega, Nat.cast_sub (by omega : 1 ≤ a+b), Nat.cast_one] at h4
  rw [show a+1+(b-1)=a+b by omega] at h5
  rw [show a-1+(b+1)=a+b by omega] at h6
  have htop : topB a b = roof (a+b : ℕ) := by
    rw [topB, if_neg (by omega), if_neg (by omega), cap, if_pos hs]
  rw [htop]
  unfold mean
  linarith only [h1,h2,h3,h4,h5,h6,hh]

private theorem sqrt3_up : Real.sqrt 3 < 1.732051 := by
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith

private theorem angle_bound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt 3 * x / (2 * Real.pi * y) < 1.732051 * x / (2 * 3.14159 * y) := by
  have ht : 3.14159 < Real.pi := by linarith only [Real.pi_gt_d6]
  have h1 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right sqrt3_up hx)
    (show 0 < 2 * Real.pi * y by positivity)
  exact h1.trans_le (by gcongr)

private def Jr (a b : ℝ) : ℝ :=
  (6*(2*a+b)^5*b - 60*(2*a+b)^3*b^3 + 54*(2*a+b)*b^5) / 64

private def Rr (a b : ℝ) : ℝ :=
  ((2*a+b)^6 - 45*(2*a+b)^4*b^2 + 135*(2*a+b)^2*b^4 - 27*b^6) / 64

private theorem expand_six (a b : ℝ) :
    R a b = Rr a b ∧ J a b = Real.sqrt 3 * Jr a b := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hx : (z a b).re = (2*a+b)/2 ∧ (z a b).im = b * Real.sqrt 3 / 2 := by
    unfold z ω
    constructor <;> simp [Complex.mul_re,Complex.mul_im,div_eq_mul_inv] <;> ring
  have he : z a b ^ 6 = (z a b ^ 3)^2 := by ring
  unfold R J Jr Rr
  rw [he]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hx.1, hx.2]
  constructor <;> ring_nf <;> simp only [show Real.sqrt 3 ^ 6 = 27 by rw [show (6:ℕ)=2*3 by decide, pow_mul,h3]; norm_num,
    show Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 by rw [show (5:ℕ)=2*2+1 by decide,pow_succ,pow_mul,h3];ring,
    show Real.sqrt 3 ^ 4 = 9 by rw [show (4:ℕ)=2*2 by decide,pow_mul,h3]; norm_num,
    show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [show (3:ℕ)=2+1 by decide,pow_succ,h3],h3] <;> ring

set_option maxHeartbeats 1200000 in
private theorem top_small {a b : ℕ} (c : ℕ) (hb : 0 < b) (hba : b < a)
    (hs : a+b < 7) :
    J a b / (2 * Real.pi * (U a b ^ 6 - R a b)) <
    topB a b - mean (fun i j _ => topB i j) a b c := by
  rw [(expand_six a b).1, (expand_six a b).2]
  have hc : (a=2 ∧ b=1) ∨ (a=3 ∧ b=1) ∨ (a=3 ∧ b=2) ∨
      (a=4 ∧ b=1) ∨ (a=4 ∧ b=2) ∨ (a=5 ∧ b=1) := by omega
  
  rcases hc with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  all_goals
    refine (angle_bound _ _ ?_ ?_).trans_le ?_
    all_goals norm_num [Rr,Jr,U,mean,topB,cap,roof,patch]

private def cubic (n a b c : ℕ) : ℝ :=
  3 * (alpha n + 0.001) * a * b * c / (n : ℝ)^7

private theorem alpha0 (n : ℕ) : 0 ≤ alpha n := by
  unfold alpha
  split_ifs <;> norm_num

private theorem cubic_nonneg (n a b c : ℕ) : 0 ≤ cubic n a b c := by
  have h := alpha0 n
  unfold cubic
  positivity

private theorem alpha_bound {n : ℕ} (hn : 4 ≤ n) :
    alpha n + 0.001 ≤ 0.000007 * 9 * (n : ℝ)^4 := by
  unfold alpha
  split_ifs
  · have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have h' : (4 : ℝ)^4 ≤ (n : ℝ)^4 := by gcongr
    linarith only [h']
  · have h : (9 : ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n by omega)
    have h' : (9 : ℝ)^4 ≤ (n : ℝ)^4 := by gcongr
    linarith only [h']
  · have h : (12 : ℝ) ≤ n := by exact_mod_cast (show 12 ≤ n by omega)
    have h' : (12 : ℝ)^4 ≤ (n : ℝ)^4 := by gcongr
    linarith only [h']

private theorem cubic_bound {n a b c : ℕ} (hn : 4 ≤ n) (hs : a+b+c=n) :
    cubic n a b c ≤ 0.000007 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs' : (a:ℝ)+b+c=n := by exact_mod_cast hs
  have hp := three_prod_le (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg b) (Nat.cast_nonneg c)
  rw [hs'] at hp
  unfold cubic
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^7)]
  have h1 := mul_le_mul_of_nonneg_right (alpha_bound hn) (show 0 ≤ (3:ℝ)*a*b*c by positivity)
  have h2 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 0.000007*(n:ℝ)^4 by positivity)
  linarith only [h1,h2]

private theorem cubic_defect {n a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c=n) :
    alpha n / (n:ℝ)^6 < cubic n a b c - mean (cubic n) a b c := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs' : (a:ℝ)+b+c=n := by exact_mod_cast hs
  have hh : cubic n a b c - mean (cubic n) a b c = (alpha n + 0.001) / (n:ℝ)^6 := by
    unfold cubic mean
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub ha,Nat.cast_sub hb,Nat.cast_sub hc]
    field_simp
    rw [←hs']
    ring
  rw [hh]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private theorem comparison (E B : ℕ → ℕ → ℕ → ℝ) {n : ℕ}
    (swap : ∀ a b c : ℕ, 0 < a → 0 < b → E a b c = -E b a c)
    (base : ∀ a c : ℕ, 0 < a → 0 < c → E a 0 c = 0)
    (edge : ∀ a b : ℕ, b ≤ a → 0 < b → |E a b 0| ≤ 0.000001)
    (pos : ∀ a b c : ℕ, b ≤ a → 0 ≤ B a b c)
    (mirror : ∀ a b c : ℕ, b < a → 0 < b → 0 ≤ B a b c + B b a c)
    (law : ∀ a b c : ℕ, b < a → 0 < b → 0 < c → a+b+c=n →
      E a b c - mean E a b c < B a b c - mean B a b c)
    {x y v : ℕ} (hxy : y < x) (hy : 0 < y) (hv : 0 < v) (hsum : x+y+v=n) :
    E x y v ≤ B x y v + 0.000001 := by
  let F := fun a b c => E a b c - B a b c - 0.000001
  have hz : F x y v ≤ 0 := by
    refine strictMP F ?_ ?_ ?_ (by omega) (by omega) hxy.le hsum
    · intro a b c hba _ ha he h
      have hE : E a b c ≤ 0.000001 := by
        rcases h with h|h|h
        · subst b; rw [base _ _ ha (by omega)]; norm_num
        · subst c; exact (abs_le.mp (edge a b hba (by omega))).2
        · subst b; linarith only [swap a a c ha ha]
      dsimp [F]
      linarith only [pos a b c hba, hE]
    · intro a b c hba hb _ _
      dsimp [F]
      linarith only [swap a b c (by omega) hb,mirror a b c hba hb]
    · intro a b c hba hb hc hs
      have h := law a b c hba hb hc hs
      unfold mean at h ⊢
      dsimp [F]
      linarith only [h]
  dsimp [F] at hz
  linarith only [hz]

theorem barrier (E : ℕ → ℕ → ℕ → ℝ)
    (swap : ∀ a b c : ℕ, 0 < a → 0 < b → E a b c = -E b a c)
    (base : ∀ a c : ℕ, 0 < a → 0 < c → E a 0 c = 0)
    (edge : ∀ a b : ℕ, b ≤ a → 0 < b → |E a b 0| ≤ 0.000001)
    (defect : ∀ a b c : ℕ, b < a → 0 < b → 0 < c →
      -alpha (a+b+c) / (↑(a+b+c : ℕ) : ℝ)^6 ≤ E a b c - mean E a b c ∧
      E a b c - mean E a b c ≤ (2/5) / (↑(a+b : ℕ) : ℝ)^6 ∧
      E a b c - mean E a b c ≤ J a b / (2 * Real.pi * (U a b ^ 6 - R a b)))
    (a b c : ℕ) (hab : b < a) (hb : 0 < b) (hc : 0 < c) :
    -0.000008 ≤ E a b c ∧ E a b c ≤ 0.000388 := by
  constructor
  · let n := a+b+c
    have hn : 4 ≤ n := by unfold n; omega
    let G := fun i j k => -E i j k
    have hi : G a b c ≤ cubic n a b c + 0.000001 := by
      refine comparison G (cubic n) ?_ ?_ ?_ ?_ ?_ ?_ hab hb hc rfl
      · intro x y v hx hy
        dsimp [G]
        rw [swap x y v hx hy]
      · intro x v hx hv
        dsimp [G]
        rw [base x v hx hv,neg_zero]
      · intro x y hxy hy
        dsimp [G]
        rw [abs_neg]
        exact edge x y hxy hy
      · intro x y v _
        exact cubic_nonneg _ _ _ _
      · intro x y v _ _
        exact add_nonneg (cubic_nonneg _ _ _ _) (cubic_nonneg _ _ _ _)
      · intro x y v hyx hy hv hs
        have hd := (defect x y v hyx hy hv).1
        rw [hs,neg_div] at hd
        have hh := cubic_defect (by omega : 0 < x) hy hv hs
        have hG : G x y v - mean G x y v = -(E x y v - mean E x y v) := by
          unfold mean
          dsimp [G]
          ring
        rw [hG]
        linarith only [hd,hh]
    dsimp [G] at hi
    linarith only [hi,cubic_bound (a:=a) (b:=b) (c:=c) hn rfl]
  · have hu : E a b c ≤ topB a b + 0.000001 := by
      refine comparison E (fun i j _ => topB i j) swap base edge ?_ ?_ ?_ hab hb hc rfl
      · intro x y v h
        rw [topB]
        split_ifs
        · exact le_rfl
        · omega
        · exact cap_nonneg _ _
      · intro x y v hxy hy
        rw [topB, if_neg (by omega),if_neg (by omega),topB,if_neg (by omega),if_pos hxy]
        simp
      · intro x y v hxy hy hv _
        by_cases hs : 7 ≤ x+y
        · exact (defect x y v hxy hy hv).2.1.trans_lt (top_large v hy hxy hs)
        · exact (defect x y v hxy hy hv).2.2.trans_lt (top_small v hy hxy (by omega))
    rw [topB,if_neg (by omega),if_neg (by omega)] at hu
    linarith only [hu,cap_bound a b]

end Ruin
end

namespace Ruin

noncomputable def edgeR (u : ℝ) : ℝ :=
  1730104800 * u + 1054779600 * u^2 + 758908800 * u^3 + 616962000 * u^4 + 511964700 * u^5 + 258646500 * u^6 + 39412800 * u^7 + 1231650 * u^8

noncomputable def edgeR' (u : ℝ) : ℝ :=
  1730104800 + 2109559200 * u + 2276726400 * u^2 + 2467848000 * u^3 + 2559823500 * u^4 + 1551879000 * u^5 + 275889600 * u^6 + 9853200 * u^7

noncomputable def edgeD (u : ℝ) : ℝ :=
  38231 - 1174400 * u + 114194400 * u^3 - 388617300 * u^4 - 1165851900 * u^5 + 3262425000 * u^6 + 5276388600 * u^7 + 1130654700 * u^8 + 41876100 * u^9

set_option maxHeartbeats 500000 in
lemma edgeR_deriv (u : ℝ) : HasDerivAt edgeR (edgeR' u) u := by
  have h := ((hasDerivAt_id' u).const_mul (1730104800 : ℝ))
    |>.add (((hasDerivAt_id' u).pow 2).const_mul (1054779600 : ℝ))
    |>.add (((hasDerivAt_id' u).pow 3).const_mul (758908800 : ℝ))
    |>.add (((hasDerivAt_id' u).pow 4).const_mul (616962000 : ℝ))
    |>.add (((hasDerivAt_id' u).pow 5).const_mul (511964700 : ℝ))
    |>.add (((hasDerivAt_id' u).pow 6).const_mul (258646500 : ℝ))
    |>.add (((hasDerivAt_id' u).pow 7).const_mul (39412800 : ℝ))
    |>.add (((hasDerivAt_id' u).pow 8).const_mul (1231650 : ℝ))
  unfold edgeR edgeR'
  convert h using 1 <;> first | rfl | ring

lemma edge_D_id (u : ℝ) : edgeD u = 8269933431 +
    (1-u) * (-10000000000 + -2 * edgeR u + (1 - 4*u) * edgeR' u) := by
  unfold edgeD edgeR edgeR'
  ring

set_option maxHeartbeats 2500000 in
lemma edgeBernLo (u : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ 1 - 4*u) :
    0 ≤ 39900 * (1-u) + edgeD u := by
  have e : 67108864 * (39900 * (1-u) + edgeD u) =
      5243282653184 * (1-4*u)^13 +
      191160404410368 * u^1 * (1-4*u)^12 +
      2632082660524032 * u^2 * (1-4*u)^11 +
      17582752148750336 * u^3 * (1-4*u)^10 +
      92805716414300160 * u^4 * (1-4*u)^9 +
      1084190984704622592 * u^5 * (1-4*u)^8 +
      12313117550312423424 * u^6 * (1-4*u)^7 +
      82214371291400503296 * u^7 * (1-4*u)^6 +
      322857812884967129088 * u^8 * (1-4*u)^5 +
      740968750892963594240 * u^9 * (1-4*u)^4 +
      907202480756829978624 * u^10 * (1-4*u)^3 +
      437298276550582468608 * u^11 * (1-4*u)^2 +
      44741832383053955072 * u^12 * (1-4*u)^1 +
      172162584902658686976 * u^13 := by
    unfold edgeD
    ring
  have h : 0 ≤ 67108864 * (39900 * (1-u) + edgeD u) := by
    rw [e]
    positivity
  linarith only [h]

set_option maxHeartbeats 2500000 in
lemma edgeBernHi (u : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ 1 - 4*u) :
    0 ≤ 39900 * (1-u) - edgeD u := by
  have e : 67108864 * (39900 * (1-u) - edgeD u) =
      112004694016 * (1-4*u)^13 +
      81959250296832 * u^1 * (1-4*u)^12 +
      3794262156115968 * u^2 * (1-4*u)^11 +
      74785244015755264 * u^3 * (1-4*u)^10 +
      812023633768611840 * u^4 * (1-4*u)^9 +
      5294855934084907008 * u^5 * (1-4*u)^8 +
      20984602536418738176 * u^6 * (1-4*u)^7 +
      48081055134938824704 * u^7 * (1-4*u)^6 +
      59342104632294899712 * u^8 * (1-4*u)^5 +
      89061373008161013760 * u^9 * (1-4*u)^4 +
      389960875665392664576 * u^10 * (1-4*u)^3 +
      944096466652303982592 * u^11 * (1-4*u)^2 +
      853726293277359996928 * u^12 * (1-4*u)^1 +
      97377852795465498624 * u^13 := by
    unfold edgeD
    ring
  have h : 0 ≤ 67108864 * (39900 * (1-u) - edgeD u) := by
    rw [e]
    positivity
  linarith only [h]


lemma edge_g :
    |(3 * Real.sqrt 3 / (2 * Real.pi)) * 10000000000 - 8269933431| ≤ 10 := by
  have h1 : (1.7320508075 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 3 < (1.7320508076 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hp : 0 < 2 * Real.pi := by positivity
  rw [div_mul_eq_mul_div, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp]
    linarith only [Real.pi_lt_d20,h1]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    linarith only [Real.pi_gt_d20,h2]

noncomputable def edgeFun (t : ℝ) : ℝ :=
  3 * Real.arctan (Real.sqrt 3 * t / (2-t)) / Real.pi - t +
  (1 - 2*t) * edgeR (t*(1-t)) / 10000000000

noncomputable def edgeFun' (t : ℝ) : ℝ :=
  (edgeD (t*(1-t)) + (3 * Real.sqrt 3 / (2 * Real.pi) * 10000000000 - 8269933431)) /
    (10000000000 * (1-t*(1-t)))

set_option maxHeartbeats 600000 in
lemma edge_atan_deriv (t : ℝ) (ht : t ≤ 1/2) :
    HasDerivAt (fun x => Real.arctan (Real.sqrt 3 * x / (2-x)))
      (Real.sqrt 3 / (2 * (1-t*(1-t)))) t := by
  have h : 0 < 2 - t := by linarith
  have k : 0 < 1-t*(1-t) := by nlinarith [sq_nonneg (2*t-1)]
  have hi := hasDerivAt_id' t
  have hh := ((hi.const_mul (Real.sqrt 3)).fun_div (hi.const_sub 2) h.ne').arctan
  convert hh using 1
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hm : 0 < 1 + (Real.sqrt 3 * t / (2-t)) ^ 2 := by positivity
  field_simp
  ring_nf
  rw [h3]
  ring

set_option maxHeartbeats 600000 in
lemma edge_deriv (t : ℝ) (ht : t ≤ 1/2) :
    HasDerivAt edgeFun (edgeFun' t) t := by
  have hi := hasDerivAt_id' t
  have ha := ((edge_atan_deriv t ht).const_mul 3).div_const Real.pi
  have hu := hi.mul (hi.const_sub 1)
  have hr := (edgeR_deriv (t*(1-t))).comp t hu
  have hb := (((hi.const_mul 2).const_sub 1).mul hr).div_const 10000000000
  have hk : 0 < 1-t*(1-t) := by nlinarith [sq_nonneg (2*t-1)]
  unfold edgeFun edgeFun'
  convert (ha.sub hi).add hb using 1 <;> try rfl
  rw [edge_D_id]
  simp only [Function.comp_apply, Pi.mul_apply]
  have hp := Real.pi_pos
  field_simp
  ring

lemma edge_deriv_bound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
    ‖edgeFun' t‖ ≤ 0.000004 := by
  have hu : 0 ≤ t*(1-t) := mul_nonneg ht.1 (by linarith [ht.2])
  have hv : 0 ≤ 1-4*(t*(1-t)) := by nlinarith [sq_nonneg (2*t-1)]
  have hk : 0 < 10000000000 * (1-t*(1-t)) := by linarith only [hv]
  rw [Real.norm_eq_abs, edgeFun', abs_div, abs_of_pos hk, div_le_iff₀ hk, abs_le]
  have hg := abs_le.mp edge_g
  constructor
  · linarith only [edgeBernLo _ hu hv, hg.1, hv]
  · linarith only [edgeBernHi _ hu hv, hg.2, hv]

lemma edge_half : edgeFun (1/2) = 0 := by
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have h : Real.sqrt 3 * (1 / 2) / (2 - 1 / 2) = (Real.sqrt 3)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  unfold edgeFun
  rw [h, Real.arctan_inv_sqrt_three]
  have hp := Real.pi_pos
  field_simp
  ring

lemma edge_zero : edgeFun 0 = 0 := by
  simp [edgeFun, edgeR]

lemma edge_fun_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) : |edgeFun t| ≤ 0.000001 := by
  have hb : ∀ x ∈ Set.Icc (0:ℝ) (1/2), HasDerivWithinAt edgeFun (edgeFun' x)
      (Set.Icc (0:ℝ) (1/2)) x := fun x hx => (edge_deriv x hx.2).hasDerivWithinAt
  have h {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2)) := (convex_Icc (0:ℝ) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hb edge_deriv_bound hx hy
  by_cases hm : t ≤ 1/4
  · have hp := h (x := 0) (y := t) (by norm_num) ⟨ht,ht'⟩
    rw [edge_zero, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at hp
    linarith
  · have hp := h (x := 1/2) (y := t) (by norm_num) ⟨ht,ht'⟩
    rw [edge_half, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith : t - 1/2 ≤ 0)] at hp
    linarith

lemma edge_z_re (t : ℝ) : (z (1-t) t).re = 1 - t/2 := by
  simp [z, ω, Complex.mul_re]
  ring

lemma edge_z_im (t : ℝ) : (z (1-t) t).im = Real.sqrt 3 * t / 2 := by
  simp [z, ω, Complex.mul_im]
  ring

lemma edge_arg (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    (z (1-t) t).arg = Real.arctan (Real.sqrt 3 * t / (2-t)) := by
  have hr : 0 < (z (1-t) t).re := by rw [edge_z_re]; linarith
  have hi : 0 ≤ (z (1-t) t).im := by rw [edge_z_im]; positivity
  have hl := Complex.arg_nonneg_iff.mpr hi
  have hu := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have h := Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2) < (z (1-t) t).arg) hu
  rw [Complex.tan_arg, edge_z_re, edge_z_im] at h
  rw [← h]
  congr 1
  have h1 : 0 < 1 - t/2 := by linarith
  have h2 : 0 < 2 - t := by linarith
  field_simp

lemma edge_cube (w : ℂ) :
    (w^3).re = w.re * (w.re^2 - 3 * w.im^2) ∧
    (w^3).im = w.im * (3 * w.re^2 - w.im^2) := by
  rw [show w^3 = w*w*w by ring]
  simp only [Complex.mul_re, Complex.mul_im]
  constructor <;> ring

lemma edge_six (t : ℝ) :
    (z (1-t) t ^ 6).re = 1 - 3*(t*(1-t)) - 21/2*(t*(1-t))^2 - (t*(1-t))^3 ∧
    (z (1-t) t ^ 6).im = Real.sqrt 3 * (1-2*t) * (3*(t*(1-t)) + 3/2*(t*(1-t))^2) := by
  have hr := (edge_cube (z (1-t) t)).1
  have hi := (edge_cube (z (1-t) t)).2
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h2 : (z (1-t) t).im^2 = 3*t^2/4 := by
    rw [edge_z_im, div_pow, mul_pow, hs]
    ring
  rw [h2, edge_z_re] at hr
  rw [h2, edge_z_re, edge_z_im] at hi
  rw [show z (1-t) t ^ 6 = z (1-t) t ^ 3 * z (1-t) t ^ 3 by ring]
  rw [Complex.mul_re, Complex.mul_im, hr, hi]
  constructor
  · ring_nf
    rw [hs]
    ring
  · ring

lemma edge_poly_aux (w : ℂ) (u t : ℝ) (hu : u = t*(1-t))
    (hr : (w^6).re = 1 - 3*u - 21/2*u^2 - u^3)
    (hi : (w^6).im = Real.sqrt 3 * (1-2*t) * (3*u + 3/2*u^2)) :
    poly w 1 = (1 - 2*t) * edgeR u / 10000000000 := by
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hi2 : (w^6).im^2 = 3 * (1 - 4*u) * (3*u + 3/2*u^2)^2 := by
    rw [hi, mul_pow, mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
        show (1-2*t)^2 = 1-4*u by rw [hu]; ring]
  have hl : (w^12).im = 2 * (w^6).re * (w^6).im := by
    rw [show w^12 = w^6*w^6 by ring, Complex.mul_im]
    ring
  have hk : (w^18).im = (w^6).im * (3*(w^6).re^2 - (w^6).im^2) := by
    rw [show w^18 = (w^6)^3 by ring]
    exact (edge_cube (w^6)).2
  unfold poly edgeR
  rw [hl,hk,hi2,hi,hr]
  field_simp
  ring

lemma edge_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) : |H (1-t) t 1| ≤ 0.000001 := by
  unfold H
  rw [edge_arg t ht ht', div_one,
      edge_poly_aux _ (t*(1-t)) t rfl (edge_six t).1 (edge_six t).2]
  exact edge_fun_bound t ht ht'

end Ruin

namespace Ruin

lemma H_scale (a b N s : ℝ) (hs : 0 < s) :
    H (s*a) (s*b) (s*N) = H a b N := by
  have hz : z (s*a) (s*b) = (s:ℂ) * z a b := by
    unfold z
    push_cast
    ring
  have hp (k : ℕ) :
      (((s:ℂ) * z a b)^k).im / (s*N)^k = (z a b ^ k).im / N^k := by
    rw [mul_pow, mul_pow, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_div_mul_left _ _ (pow_ne_zero k hs.ne')]
  unfold H poly
  rw [hz, Complex.arg_real_mul _ hs, mul_div_mul_left _ _ hs.ne']
  simp only [mul_div_assoc, hp]

lemma H_zero (a N : ℝ) (ha : 0 < a) : H a 0 N = 0 := by
  have he : z a 0 = (a:ℂ) := by simp [z]
  have hq : (a:ℂ).arg = 0 := by simpa using Complex.arg_real_mul 1 ha
  simp [H,he,hq,poly,← Complex.ofReal_pow]

lemma omega_sq_edge : ω^2 = ω - 1 := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold ω
  linear_combination (Complex.I^2/4) * h + (3/4) * Complex.I_sq

lemma omega_arg_edge : ω.arg = Real.pi/3 := by
  have hr : ω.re = 1/2 := by simp [ω]
  have hi : ω.im = Real.sqrt 3/2 := by simp [ω]
  have hl : 0 ≤ ω.arg := Complex.arg_nonneg_iff.mpr (by rw [hi]; positivity)
  have hu := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < ω.re by rw [hr]; norm_num))
  have h := Real.arctan_tan (by linarith [Real.pi_pos] : -(Real.pi/2) < ω.arg) hu
  rw [Complex.tan_arg, hr, hi, show Real.sqrt 3 / 2 / (1/2) = Real.sqrt 3 by ring,
      Real.arctan_sqrt_three] at h
  exact h.symm

lemma edge_args (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (z a b).arg + (z b a).arg = Real.pi / 3 := by
  have good : ∀ x y : ℝ, 0 < x → 0 < y → z x y ≠ 0 ∧
      0 ≤ (z x y).arg ∧ (z x y).arg < Real.pi/2 := by
    intro x y hx hy
    have hr : 0 < (z x y).re := by simp [z,ω]; positivity
    have hi : 0 ≤ (z x y).im := by simp [z,ω]; positivity
    exact ⟨fun h => by simp [h] at hr, Complex.arg_nonneg_iff.mpr hi,
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)⟩
  obtain ⟨h1,h2,h3⟩ := good a b ha hb
  obtain ⟨h4,h5,h6⟩ := good b a hb ha
  have hp : z a b * z b a = (↑(a^2 + a*b + b^2 : ℝ) : ℂ) * ω := by
    unfold z
    push_cast
    linear_combination ((a:ℂ)*b) * omega_sq_edge
  rw [← Complex.arg_mul h1 h4 ⟨by linarith [Real.pi_pos], by linarith⟩, hp,
      Complex.arg_real_mul _ (by positivity : (0:ℝ) < a^2 + a*b + b^2), omega_arg_edge]

lemma edge_swap_im (a b : ℝ) (k : ℕ) : (z b a ^ (6*k)).im = -(z a b ^ (6*k)).im := by
  have hw : ω^3 = -1 := by
    linear_combination (ω+1) * omega_sq_edge
  have hs : ω^6 = 1 := by
    rw [show ω^6 = (ω^3)^2 by ring, hw]
    norm_num
  have hc : starRingEnd ℂ ω = 1 - ω := by
    have h2 : starRingEnd ℂ 2 = 2 := by rw [show (2:ℂ)=1+1 by norm_num, map_add, map_one]
    unfold ω
    simp [h2]
    ring
  have hz : z b a = ω * starRingEnd ℂ (z a b) := by
    unfold z
    rw [map_add, map_mul, hc, Complex.conj_ofReal, Complex.conj_ofReal]
    linear_combination (b:ℂ) * omega_sq_edge
  rw [hz, mul_pow, pow_mul ω, hs, one_pow, one_mul, ← map_pow, Complex.conj_im]

lemma H_swap (a b N : ℝ) (ha : 0 < a) (hb : 0 < b) :
    H a b N + H b a N = 1 - (a+b)/N := by
  have h : (z b a ^ 6).im = -(z a b ^ 6).im := edge_swap_im a b 1
  have h' : (z b a ^ 12).im = -(z a b ^ 12).im := edge_swap_im a b 2
  have h'' : (z b a ^ 18).im = -(z a b ^ 18).im := edge_swap_im a b 3
  have harg : 3 * (z a b).arg / Real.pi + 3 * (z b a).arg / Real.pi = 1 := by
    rw [← add_div, ← mul_add, edge_args _ _ ha hb]
    field_simp [Real.pi_ne_zero]
  unfold H poly
  rw [h,h',h'']
  linear_combination harg

end Ruin

noncomputable section
namespace Ruin
open Real

private theorem z_coords (a b : ℝ) :
    (z a b).re = a + b/2 ∧ (z a b).im = b*√3/2 := by
  simp [z, ω, Complex.mul_re, Complex.mul_im]
  constructor <;> ring

private theorem angle_calc {w : ℂ} (h : 0 < w.re) :
    w.arg = Real.arctan (w.im/w.re) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [← Complex.tan_arg, Real.arctan_tan hl hr]

theorem sectorR {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    z a b ≠ 0 ∧ 0 ≤ (z a b).arg ∧ (z a b).arg ≤ π/3 := by
  obtain ⟨hr,hi⟩ := z_coords a b
  have h : 0 < (z a b).re := by linarith
  refine ⟨fun e => by rw [e, Complex.zero_re] at h; linarith, ?_, ?_⟩
  · rw [Complex.arg_nonneg_iff, hi]
    positivity
  · rw [angle_calc h, ← Real.arctan_sqrt_three, Real.arctan_le_arctan_iff]
    apply (div_le_iff₀ h).mpr
    rw [hr,hi]
    nlinarith [mul_nonneg ha.le (Real.sqrt_nonneg 3)]

theorem smallSectorR {a b : ℝ} (ha : b < a) (hb : 0 < b) :
    0 < (z a b).arg ∧ (z a b).arg < π/6 := by
  obtain ⟨hr,hi⟩ := z_coords a b
  have h : 0 < (z a b).re := by linarith
  rw [angle_calc h, ← Real.arctan_inv_sqrt_three, Real.arctan_lt_arctan_iff]
  refine ⟨Real.arctan_pos.mpr (div_pos (by rw [hi]; positivity) h), ?_⟩
  rw [← one_div, div_lt_div_iff₀ h (by positivity), hi, hr]
  nlinarith [congrArg (fun x : ℝ => b*x) (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

theorem normZR (a b : ℝ) : Complex.normSq (z a b) = U a b := by
  obtain ⟨hr,hi⟩ := z_coords a b
  rw [Complex.normSq_apply, hr, hi]
  unfold U
  linear_combination b^2/4 * (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))

private theorem omega_rel_R : ω^2 = ω - 1 := by
  rw [pow_two]
  apply Complex.ext
  · simp [ω, Complex.mul_re, Complex.mul_im]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · simp [ω, Complex.mul_re, Complex.mul_im]
    ring

theorem sixth_imR {a b : ℝ} (ha : b < a) (hb : 0 < b) : 0 ≤ J a b := by
  have h : (z a b ^ 3).re = (a-b)*(2*a+b)*(a+2*b)/2 ∧
      (z a b ^ 3).im = 3*√3*a*b*(a+b)/2 := by
    obtain ⟨hr,hi⟩ := z_coords a b
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hr, hi]
    constructor
    · linear_combination (-3*b^2*(a+b/2)/4) * (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))
    · linear_combination (-b^3*√3/8) * (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))
  have ha' : 0 < a := by linarith
  have hab : 0 < a-b := by linarith
  unfold J
  rw [show z a b ^ 6 = z a b ^ 3 * z a b ^ 3 by ring, Complex.mul_im, h.1, h.2]
  positivity

theorem prodR (a b : ℝ) :
    z (a+1) b * z (a-1) b * z a (b+1) * z a (b-1) *
      z (a+1) (b-1) * z (a-1) (b+1) = z a b ^ 6 - 1 := by
  have main (w : ℂ) : (w+1)*(w-1)*(w+ω)*(w-ω)*(w+(1-ω))*(w-(1-ω)) = w^6-1 := by
    calc
      _ = (w^2 - 1)*(w^2 - ω^2)*(w^2 - (1-ω)^2) := by ring
      _ = w^6 - 1 := by
        rw [show (1-ω)^2 = -ω by linear_combination omega_rel_R, omega_rel_R]
        linear_combination (1-w^2) * omega_rel_R
  rw [← main (z a b)]
  simp only [z, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
  ring

end Ruin
end

noncomputable section
namespace Ruin
open Real

private theorem sixAngleR (x : ℝ) :
    (↑(6*x) : Real.Angle) = (6:ℕ) • (x : Real.Angle) := by
  rw [show 6*x = x+x+x+x+x+x by ring]
  simp only [Real.Angle.coe_add]
  abel

private theorem windingR {a b : ℝ} (hh : (a : Real.Angle) = (b : Real.Angle))
    (hlo : -(2*π) < a-b) (hhi : a-b < 2*π) : a = b := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hh
  rcases lt_trichotomy k 0 with h|h|h
  · have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  · rw [h,Int.cast_zero,mul_zero] at hk
    exact sub_eq_zero.mp hk
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [Real.pi_pos]

set_option maxHeartbeats 1000000 in
private theorem sixPhaseR (x y w t r s v : ℂ)
    (hx : x ≠ 0 ∧ 0 ≤ x.arg ∧ x.arg ≤ π/3)
    (hy : y ≠ 0 ∧ 0 ≤ y.arg ∧ y.arg ≤ π/3)
    (hw : w ≠ 0 ∧ 0 ≤ w.arg ∧ w.arg ≤ π/3)
    (ht : t ≠ 0 ∧ 0 ≤ t.arg ∧ t.arg ≤ π/3)
    (hr : r ≠ 0 ∧ 0 ≤ r.arg ∧ r.arg ≤ π/3)
    (hs : s ≠ 0 ∧ 0 ≤ s.arg ∧ s.arg ≤ π/3)
    (hv : v ≠ 0) (hv' : 0 < v.arg ∧ v.arg < π/6)
    (hprod : x*y*w*t*r*s = v^6 - 1)
    (hphi : 0 ≤ ((v^6 - 1)/v^6).arg) :
    x.arg + y.arg + w.arg + t.arg + r.arg + s.arg - 6*v.arg = ((v^6-1)/v^6).arg := by
  have hxy := mul_ne_zero hx.1 hy.1
  have hxyw := mul_ne_zero hxy hw.1
  have hxywt := mul_ne_zero hxyw ht.1
  have hxywtr := mul_ne_zero hxywt hr.1
  have hnum : v^6 - 1 ≠ 0 := hprod ▸ mul_ne_zero hxywtr hs.1
  apply windingR
  · rw [Real.Angle.coe_sub, sixAngleR, Complex.arg_div_coe_angle hnum (pow_ne_zero _ hv),
        Complex.arg_pow_coe_angle, ← hprod, Complex.arg_mul_coe_angle hxywtr hs.1,
        Complex.arg_mul_coe_angle hxywt hr.1, Complex.arg_mul_coe_angle hxyw ht.1,
        Complex.arg_mul_coe_angle hxy hw.1, Complex.arg_mul_coe_angle hx.1 hy.1]
    simp only [Real.Angle.coe_add]
  · linarith only [hx.2.1,hy.2.1,hw.2.1,ht.2.1,hr.2.1,hs.2.1,hv'.2,
        Complex.arg_le_pi ((v^6-1)/v^6)]
  · linarith only [hx.2.2,hy.2.2,hw.2.2,ht.2.2,hr.2.2,hs.2.2,hv'.1,hphi]

private theorem ratioPhaseR (w : ℂ) (h : w ≠ 0) (hl : w.re < Complex.normSq w) :
    ((w-1)/w).arg = Real.arctan (w.im / (Complex.normSq w - w.re)) := by
  have hn := Complex.normSq_pos.mpr h
  have hr : ((w-1)/w).re = (Complex.normSq w - w.re) / Complex.normSq w := by
    simp only [Complex.div_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero, ← add_div, Complex.normSq_apply]
    ring
  have hi : ((w-1)/w).im = w.im / Complex.normSq w := by
    simp only [Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero, ← sub_div]
    ring
  obtain ⟨h1,h2⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < ((w-1)/w).re from hr.symm ▸ div_pos (sub_pos.mpr hl) hn)))
  rw [← Real.arctan_tan h1 h2, Complex.tan_arg, hr, hi, div_div_div_cancel_right₀ hn.ne']

theorem angleR {a b : ℝ} (ha : b+1 ≤ a) (hb : 1 ≤ b) (hl : R a b < U a b ^ 6) :
    D0 a b = Real.arctan (J a b / (U a b ^ 6 - R a b)) / (2*π) := by
  have hb' : 0 < b := by linarith
  have hab : b < a := by linarith
  have hv := (sectorR (a:=a) (b:=b) (by linarith) hb'.le).1
  have hn : Complex.normSq (z a b ^ 6) = U a b ^ 6 := by rw [map_pow,normZR]
  have hr := ratioPhaseR _ (pow_ne_zero 6 hv) (by rw [hn];exact hl)
  rw [hn] at hr
  change _ = Real.arctan (J a b / (U a b ^ 6 - R a b)) at hr
  have hphi : 0 ≤ ((z a b ^ 6 - 1)/z a b ^ 6).arg := by
    rw [hr]
    exact Real.arctan_nonneg.mpr (div_nonneg (sixth_imR hab hb') (sub_pos.mpr hl).le)
  have hsum := sixPhaseR _ _ _ _ _ _ _ (sectorR (by linarith) (by linarith))
    (sectorR (by linarith) (by linarith)) (sectorR (by linarith) (by linarith))
    (sectorR (by linarith) (by linarith)) (sectorR (by linarith) (by linarith))
    (sectorR (by linarith) (by linarith)) hv (smallSectorR hab hb') (prodR a b) hphi
  rw [hr] at hsum
  unfold D0 delta
  rw [← hsum]
  ring

end Ruin
end

noncomputable section
namespace Ruin

/-- Elementary two-sided bound at the very small angles arising from the lattice defect. -/
private theorem small_angle {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/342) :
    t / 1.01 ≤ Real.arctan t ∧ Real.arctan t ≤ t := by
  have hp : 0 ≤ Real.arctan t := by simpa using Real.arctan_mono ht
  have hq : Real.sqrt (1+t^2) ≤ 1.01 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    have h : t^2 ≤ (1/342 : ℝ)^2 := by gcongr
    linarith only [h]
  constructor
  · have h := Real.sin_le hp
    rw [Real.sin_arctan] at h
    exact le_trans (div_le_div_of_nonneg_left ht (by positivity) hq) h
  · have h := Real.le_tan hp (Real.arctan_lt_pi_div_two _)
    simpa using h

/-- Convert the defect of the angular term to upper and lower estimates.
Here u = |z|², r + ij = z⁶ and s is the sum of the two active coordinates. -/
theorem angScalar {u j r s : ℝ} (hu : 7 ≤ u) (hs : 0 < s) (hU : 3*s^2/4 ≤ u)
    (hj : 0 ≤ j) (hj' : j ≤ u^3) (hr : |r| ≤ u^3) :
    let d := Real.arctan (j/(u^6-r))/(2*Real.pi)
    3/20*j/u^6 ≤ d ∧ d ≤ (2/5)/s^6 ∧ d ≤ j/(2*Real.pi*(u^6-r)) := by
  have hp : 0 < u := by linarith only [hu]
  have hm : 343 ≤ u^3 := by
    calc (343:ℝ) = 7^3 := by norm_num
      _ ≤ u^3 := by gcongr
  have hmul : 343*u^3 ≤ u^6 := by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ u^3 by positivity)]
  obtain ⟨hr1,hr2⟩ := abs_le.mp hr
  have hd : 0 < u^6-r := by linarith only [hr2,hm,hmul]
  have hpi : 0 < 2*Real.pi := by positivity
  have h0 : 0 ≤ j/(u^6-r) := div_nonneg hj hd.le
  have h1 : j/(u^6-r) ≤ 1/342 := by
    rw [div_le_iff₀ hd]
    linarith only [hj',hr2,hmul]
  obtain ⟨hlo,hhi⟩ := small_angle h0 h1
  have hhi' : Real.arctan (j/(u^6-r))/(2*Real.pi) ≤ j/(2*Real.pi*(u^6-r)) := by
    have h := div_le_div_of_nonneg_right hhi hpi.le
    rwa [show j/(u^6-r)/(2*Real.pi) = j/(2*Real.pi*(u^6-r)) by field_simp] at h
  refine ⟨?_,hhi'.trans ?_,hhi'⟩
  · refine le_trans ?_ (div_le_div_of_nonneg_right hlo hpi.le)
    rw [show j/(u^6-r)/1.01/(2*Real.pi) = j/((u^6-r)*1.01*(2*Real.pi)) by field_simp]
    have hh : 3/20 * ((u^6-r) * 1.01 * (2 * Real.pi)) ≤ u^6 := by
      have h := mul_le_mul_of_nonneg_left Real.pi_lt_d2.le hd.le
      linarith only [h,hr1,hmul,hm]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh hj]
  · have hs6 : (3*s^2/4)^3 ≤ u^3 := by gcongr
    have h1' := mul_le_mul_of_nonneg_right hj' (show 0 ≤ s^6 by positivity)
    have h2' := mul_le_mul_of_nonneg_left hs6 (show 0 ≤ u^3 by positivity)
    have h3' := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hd.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h1',h2',h3',hmul,hr2,hm]

end Ruin
end

noncomputable section
namespace Ruin

theorem angEst {a b : ℝ} (ha : b+1 ≤ a) (hb : 1 ≤ b) :
    0 ≤ J a b ∧ J a b ≤ (U a b)^3 ∧ |R a b| ≤ (U a b)^3 ∧
    3/20 * J a b / (U a b)^6 ≤ D0 a b ∧
    D0 a b ≤ (2/5) / (a+b)^6 ∧
    D0 a b ≤ J a b / (2 * Real.pi * (U a b ^ 6 - R a b)) := by
  have hu : 7 ≤ U a b := by
    unfold U
    nlinarith [show 2 ≤ a by linarith]
  have hu' : 3 * (a+b)^2/4 ≤ U a b := by
    unfold U
    nlinarith [sq_nonneg (a-b)]
  have hn : ‖z a b ^ 6‖ = U a b ^ 3 := by
    rw [Complex.norm_pow, show 6 = 2*3 by rfl, pow_mul, Complex.sq_norm, normZR]
  have hr : |R a b| ≤ U a b ^ 3 := by
    rw [← hn]; exact Complex.abs_re_le_norm _
  have hj : J a b ≤ U a b ^ 3 := by
    rw [← hn]; exact le_trans (le_abs_self _) (Complex.abs_im_le_norm _)
  have hj0 := sixth_imR (show b < a by linarith) (show 0 < b by linarith)
  have h3 : 343 ≤ U a b ^ 3 := by
    calc
      (343:ℝ) = (7:ℝ)^3 := by norm_num
      _ ≤ U a b ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
  have h6 : R a b < U a b ^ 6 := by
    rw [show U a b ^ 6 = (U a b ^ 3)^2 by ring]
    nlinarith [(abs_le.mp hr).2]
  rw [angleR ha hb h6]
  exact ⟨hj0,hj,hr,angScalar hu (by linarith) hu' hj0 hj hr⟩

end Ruin
end

noncomputable section
namespace Ruin

private theorem dpRoot : ω^2 = ω - 1 := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  unfold ω
  linear_combination (Complex.I^2 / 4) * h + (3/4) * Complex.I_sq

private def powers (x w : ℂ) (n : ℕ) :=
  (x+1)^n + (x-1)^n + (x+w)^n + (x-w)^n + (x-w^2)^n + (x+w^2)^n

set_option maxHeartbeats 3000000 in
private theorem dpPowers (x w : ℂ) (hw : w ^ 2 = w - 1) :
    powers x w 6 = 6 * (x^6 + 1) ∧
    powers x w 12 = 6 * (x^12 + 924 * x^6 + 1) ∧
    powers x w 18 = 6 * (x^18 + 18564 * x^12 + 18564 * x^6 + 1) := by
  have h4 : w^4 = -w^2 - 1 := by linear_combination (w^2 + w + 1) * hw
  have h6 : w^6 = 1 := by linear_combination (w^2 - 1) * h4
  have h8 : w^8 = w^2 := by
    rw [show w^8 = (w^6)^1 * w^2 by ring, h6, one_pow, one_mul]
  have h10 : w^10 = -w^2 - 1 := by
    rw [show w^10 = (w^6)^1 * w^4 by ring, h6, one_pow, one_mul, h4]
  have h12 : w^12 = 1 := by
    rw [show w^12 = (w^6)^2 by ring, h6, one_pow]
  have h14 : w^14 = w^2 := by
    rw [show w^14 = (w^6)^2 * w^2 by ring, h6, one_pow, one_mul]
  have h16 : w^16 = -w^2 - 1 := by
    rw [show w^16 = (w^6)^2 * w^4 by ring, h6, one_pow, one_mul, h4]
  have h18 : w^18 = 1 := by
    rw [show w^18 = (w^6)^3 by ring, h6, one_pow]
  have h20 : w^20 = w^2 := by
    rw [show w^20 = (w^6)^3 * w^2 by ring, h6, one_pow, one_mul]
  have h24 : w^24 = 1 := by
    rw [show w^24 = (w^6)^4 by ring, h6, one_pow]
  have h28 : w^28 = -w^2 - 1 := by
    rw [show w^28 = (w^6)^4 * w^4 by ring, h6, one_pow, one_mul, h4]
  have h32 : w^32 = w^2 := by
    rw [show w^32 = (w^6)^5 * w^2 by ring, h6, one_pow, one_mul]
  have h36 : w^36 = 1 := by
    rw [show w^36 = (w^6)^6 by ring, h6, one_pow]
  refine ⟨?_, ?_, ?_⟩ <;> unfold powers <;> ring_nf <;>
    simp only [h4, h6, h8, h10, h12, h14, h16, h18, h20, h24, h28, h32, h36] <;> ring

private def coeff (x N : ℝ) : ℝ :=
  (-0.00113615 * 924 + 0.00002737 * (37128*x+18564) / N^6) / Real.sqrt 3

set_option maxHeartbeats 2200000 in
private theorem dpIdentity (x w : ℂ) (N : ℝ) (hw : w^2 = w-1) :
    (poly (x+1) N + poly (x-1) N + poly (x+w) N + poly (x-w) N +
      poly (x-w^2) N + poly (x+w^2) N) / 6 - poly x N =
      (x^6).im / N^12 * coeff (x^6).re N := by
  obtain ⟨h6, h12, h18⟩ := dpPowers x w hw
  have im6 := congrArg Complex.im h6
  have im12 := congrArg Complex.im h12
  have im18 := congrArg Complex.im h18
  simp only [powers, Complex.add_im, Complex.mul_im, 
    (show (6:ℂ).re = 6 by norm_num), (show (6:ℂ).im = 0 by norm_num),
    (show (924:ℂ).re = 924 by norm_num), (show (924:ℂ).im = 0 by norm_num),
    (show (18564:ℂ).re = 18564 by norm_num), (show (18564:ℂ).im = 0 by norm_num),
    Complex.one_im, zero_mul, add_zero] at im6 im12 im18
  have sq : (x^12).im = 2 * (x^6).re * (x^6).im := by
    rw [show x^12 = x^6 * x^6 by ring, Complex.mul_im]
    ring
  rw [sq] at im18
  unfold poly coeff
  linear_combination (0.05986035 / N^6 / Real.sqrt 3 / 6) * im6 -
    (0.00113615 / N^12 / Real.sqrt 3 / 6) * im12 +
    (0.00002737 / N^18 / Real.sqrt 3 / 6) * im18

private theorem dpExact (a b N : ℝ) : DP a b N = J a b / N^12 * coeff (R a b) N := by
  have m1 : z (a+1) b = z a b + 1 := by unfold z; push_cast; ring
  have m2 : z (a-1) b = z a b - 1 := by unfold z; push_cast; ring
  have m3 : z a (b+1) = z a b + ω := by unfold z; push_cast; ring
  have m4 : z a (b-1) = z a b - ω := by unfold z; push_cast; ring
  have m5 : z (a+1) (b-1) = z a b - ω^2 := by rw [dpRoot]; unfold z; push_cast; ring
  have m6 : z (a-1) (b+1) = z a b + ω^2 := by rw [dpRoot]; unfold z; push_cast; ring
  unfold DP delta
  simp only [m1,m2,m3,m4,m5,m6]
  exact dpIdentity _ _ _ dpRoot

private theorem coeff_bounds {x N : ℝ} (hn : 4 ≤ N) (hx : |x| ≤ N^6) :
    -(5/4) ≤ coeff x N ∧ coeff x N ≤ 0 := by
  obtain ⟨hx1,hx2⟩ := abs_le.mp hx
  have h6 : 4096 ≤ N^6 := by
    exact le_trans (show (4096 : ℝ) ≤ 4^6 by norm_num) (by gcongr)
  have hroot : (17/10 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hq : -(26/25 : ℝ) ≤ 0.00002737 * (37128*x+18564) / N^6 ∧
      0.00002737 * (37128*x+18564) / N^6 ≤ 26/25 := by
    rw [le_div_iff₀ (by linarith : 0 < N^6), div_le_iff₀ (by linarith : 0 < N^6)]
    constructor <;> linarith
  unfold coeff
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 3), div_le_iff₀ (by positivity : 0 < Real.sqrt 3)]
  constructor <;> linarith

/-- Split the cost of the polynomial correction between the angular term and
the lower barrier. Here u is squared radius and j is the sixth-power imaginary part. -/
private theorem dpLowKey {u j N θ coeff' α : ℝ}
    (hu : 0 < u) (hn : 0 < N) (hj : 0 ≤ j) (hj' : j ≤ u^3)
    (ho : 3/20 * j / u^6 ≤ θ) (hcost : -(5/4) ≤ coeff')
    (q k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) (hsum : k+l=5/4)
    (hr : u ≤ q*N^2) (h1 : k*q^6 ≤ 3/20) (h2 : l*q^3 ≤ α) :
    -α / N^6 ≤ θ + j / N^12 * coeff' := by
  have price : k*j / N^12 ≤ θ := by
    apply le_trans _ ho
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ k*j * (q*N^2)^6 := by gcongr
      _ = k*q^6 * (j*N^12) := by ring
      _ ≤ 3/20 * (j*N^12) := by gcongr
      _ = _ := by ring
  have reserve : l*j / N^12 ≤ α / N^6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ l * (q*N^2)^3 * N^6 := by
        have ht : j ≤ (q*N^2)^3 := hj'.trans (by gcongr)
        gcongr
      _ = l*q^3 * N^12 := by ring
      _ ≤ α * N^12 := by gcongr
  have loss := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ j / N^12)
  rw [← hsum] at loss
  calc
    -α / N^6 ≤ -(l*j / N^12) := by rw [neg_div]; exact neg_le_neg reserve
    _ = k*j/N^12 + j/N^12 * -(k+l) := by ring
    _ ≤ _ := add_le_add price loss

private theorem dpLower {u j θ coeff' : ℝ} {n : ℕ}
    (hu : 0 < u) (hn : 4 ≤ n) (hj : 0 ≤ j) (hj' : j ≤ u^3)
    (ho : 3/20 * j / u^6 ≤ θ) (hcost : -(5/4) ≤ coeff')
    (hr : u ≤ (n:ℝ)^2 - 3*(n:ℝ) + 3) :
    -alpha n / (n:ℝ)^6 ≤ θ + j / (n:ℝ)^12 * coeff' := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  unfold alpha
  split
  · rename_i h8
    have h8' : (n:ℝ) ≤ 8 := by exact_mod_cast h8
    apply dpLowKey hu hp hj hj' ho hcost (11/16) (5/4) 0
    all_goals first | norm_num1; done | nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr h8')]
  split
  · rename_i h11
    have h11' : (n:ℝ) ≤ 11 := by exact_mod_cast h11
    apply dpLowKey hu hp hj hj' ho hcost (91/121) (79/100) (46/100)
    all_goals first | norm_num1; done | nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr h11')]
  · apply dpLowKey hu hp hj hj' ho hcost 1 0 (5/4)
    all_goals first | norm_num1; done | linarith

private theorem dpSplit (a b N : ℝ) :
    delta (fun x y => H x y N) a b = D0 a b + DP a b N := by
  simp only [delta, D0, DP, H]
  ring

private theorem dpRadius {a b N : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : a+b+1 ≤ N) : U a b ≤ N^2 - 3*N + 3 := by
  have h1 : 0 ≤ (a-1)*(b-1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (N-1-(a+b))*(N-2+(a+b)) := mul_nonneg (by linarith) (by linarith)
  unfold U
  linarith only [h1, h2]

theorem defectEst (a b c : ℕ) (ha : b < a) (hb : 0 < b) (hc : 0 < c) :
    let N := (↑(a+b+c : ℕ) : ℝ)
    let d := delta (fun x y => H x y N) a b;
    -alpha (a+b+c) / N^6 ≤ d ∧ d ≤ (2/5) / (↑(a+b : ℕ) : ℝ)^6 ∧
    d ≤ J a b / (2 * Real.pi * (U a b ^ 6 - R a b)) := by
  let n := a+b+c
  have hn : 4 ≤ n := by unfold n; omega
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ha' : (b : ℝ)+1 ≤ a := by exact_mod_cast ha
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hab : (a:ℝ)+b+1 ≤ n := by
    exact_mod_cast (show a+b+1 ≤ n by unfold n; omega)
  have hu : 0 < U a b := by
    unfold U
    have : (0:ℝ) < b := by linarith
    positivity
  have hrad := dpRadius (show (1:ℝ) ≤ a by linarith) hb' hab
  obtain ⟨hj,hj',hr,hlo,hhi,htop⟩ := angEst ha' hb'
  have hx : |R a b| ≤ (n:ℝ)^6 := by
    apply hr.trans
    rw [show (n:ℝ)^6 = ((n:ℝ)^2)^3 by ring]
    gcongr
    linarith
  obtain ⟨hcost,hneg⟩ := coeff_bounds hn' hx
  dsimp only
  rw [dpSplit, dpExact, Nat.cast_add a b]
  have hsign : J a b / (n:ℝ)^12 * coeff (R a b) n ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  have hupper := add_le_of_nonpos_right (a := D0 a b) hsign
  exact ⟨dpLower hu hn hj hj' hlo hcost hrad, hupper.trans hhi, hupper.trans htop⟩

end Ruin
end

noncomputable section
namespace Ruin

def residual (σ : Equiv.Perm (Fin 3)) (a b c : ℕ) : ℝ :=
  p σ a b c - H a b (a+b+c : ℕ)

lemma residual_swap (σ : Equiv.Perm (Fin 3)) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    residual σ a b c = -residual σ b a c := by
  have hp : p σ a b c + p σ b a c = (c:ℝ) / (a+b+c) := by
    by_cases hc : c = 0
    · subst c
      rw [pRight σ ha hb, pRight σ hb ha]
      simp
    exact pSwap σ ha hb (by omega)
  have hs := H_swap a b ((a:ℝ)+b+c) (by positivity) (by positivity)
  have hn : 0 < (a:ℝ) + b + c := by positivity
  have he : 1 - ((a:ℝ)+b)/(a+b+c) = (c:ℝ)/(a+b+c) := by
    field_simp
    ring
  unfold residual
  rw [Nat.add_comm b a]
  push_cast
  linarith only [hp,hs,he]

lemma residual_base (σ : Equiv.Perm (Fin 3)) (a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    residual σ a 0 c = 0 := by
  simp [residual, pBottom σ ha hc, H_zero a _ (by positivity)]

lemma residual_edge (σ : Equiv.Perm (Fin 3)) (a b : ℕ) (hab : b ≤ a) (hb : 0 < b) :
    |residual σ a b 0| ≤ 0.000001 := by
  have ha : 0 < a := by omega
  have hn : 0 < (a:ℝ)+b := by positivity
  let t := (b:ℝ)/(a+b)
  have hs := H_scale (1-t) t 1 ((a:ℝ)+b) hn
  have h1 : ((a:ℝ)+b) * (1-t) = a := by
    dsimp [t]
    field_simp
    ring
  have h2 : ((a:ℝ)+b) * t = b := by
    dsimp [t]
    field_simp
  rw [h1,h2,mul_one] at hs
  have hu : t ≤ 1/2 := by
    dsimp [t]
    rw [div_le_iff₀ hn]
    linarith [show (b:ℝ) ≤ a by exact_mod_cast hab]
  unfold residual
  rw [pRight σ ha hb, zero_sub, abs_neg, Nat.add_zero, Nat.cast_add, hs]
  exact edge_bound _ (by unfold t; positivity) hu

lemma residual_mean (σ : Equiv.Perm (Fin 3)) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    residual σ a b c - mean (residual σ) a b c =
      delta (fun x y => H x y (a+b+c : ℕ)) a b := by
  have hp := pMean σ ha hb hc
  unfold mean at hp
  unfold mean residual delta
  rw [show a+1+b+(c-1)=a+b+c by omega, show a-1+b+(c+1)=a+b+c by omega,
      show a+(b+1)+(c-1)=a+b+c by omega, show a+(b-1)+(c+1)=a+b+c by omega,
      show a+1+(b-1)+c=a+b+c by omega, show a-1+(b+1)+c=a+b+c by omega]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub ha,Nat.cast_sub hb]
  linear_combination hp

def defectClosure : Prop := ∀ (a b c : ℕ), b < a → 0 < b → 0 < c →
    let N := (↑(a+b+c : ℕ) : ℝ)
    let d := delta (fun x y => H x y N) a b;
    -alpha (a+b+c) / N^6 ≤ d ∧ d ≤ (2/5) / (↑(a+b : ℕ) : ℝ)^6 ∧
    d ≤ J a b / (2 * Real.pi * (U a b ^ 6 - R a b))

lemma residual_bound (hd : defectClosure) (σ : Equiv.Perm (Fin 3))
    (a b c : ℕ) (hab : b < a) (hb : 0 < b) (hc : 0 < c) :
    -0.000008 ≤ residual σ a b c ∧ residual σ a b c ≤ 0.000388 := by
  refine barrier (residual σ) (residual_swap σ) (residual_base σ)
    (residual_edge σ) ?_ a b c hab hb hc
  intro x y w hxy hy hw
  rw [residual_mean σ x y w (by omega) hy hw]
  exact hd x y w hxy hy hw

lemma residual_diff (hd : defectClosure) (σ : Equiv.Perm (Fin 3))
    (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n) :
    |residual σ (n*a) (n*b) (n*c) - residual σ a b c| < 0.0004 := by
  have hna : 0 < n*a := by positivity
  have hnb : 0 < n*b := by positivity
  have hnc : 0 < n*c := by positivity
  rcases lt_trichotomy b a with h|h|h
  · have e := residual_bound hd σ a b c h hb hc
    have f := residual_bound hd σ (n*a) (n*b) (n*c) (Nat.mul_lt_mul_of_pos_left h hn) hnb hnc
    rw [abs_lt]
    constructor <;> linarith only [e.1,e.2,f.1,f.2]
  · subst b
    have e := residual_swap σ a a c ha ha
    have f := residual_swap σ (n*a) (n*a) (n*c) hna hna
    rw [abs_lt]
    constructor <;> linarith only [e,f]
  · have e := residual_bound hd σ b a c h ha hc
    have f := residual_bound hd σ (n*b) (n*a) (n*c) (Nat.mul_lt_mul_of_pos_left h hn) hna hnc
    rw [residual_swap σ _ _ _ hna hnb, residual_swap σ _ _ _ ha hb, abs_lt]
    constructor <;> linarith only [e.1,e.2,f.1,f.2]

lemma p_scale (hd : defectClosure) (σ : Equiv.Perm (Fin 3))
    (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n) :
    |p σ (n*a) (n*b) (n*c) - p σ a b c| < 0.0004 := by
  have h := residual_diff hd σ a b c n ha hb hc hn
  unfold residual at h
  rw [← Nat.mul_add, ← Nat.mul_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      H_scale _ _ _ _ (by positivity), sub_sub_sub_cancel_right] at h
  exact h

lemma solution_of_defect (hd : defectClosure) :
    type_of% @OMA.S_finance_gambler_ruin_scaling_conjecture.main := by
  intro A B C hA hB hC n hn σ
  have pos (i : Fin 3) : 0 < ![A,B,C] i := by
    fin_cases i <;> simp <;> omega
  have mul (i : Fin 3) : ![n*A,n*B,n*C] i = n * ![A,B,C] i := by
    fin_cases i <;> rfl
  rw [← pP, ← pP, mul, mul, mul]
  exact p_scale hd σ _ _ _ _ (pos _) (pos _) (pos _) (by omega)

end Ruin
end

theorem OMA.solution : type_of% @OMA.S_finance_gambler_ruin_scaling_conjecture.main := by
  exact Ruin.solution_of_defect Ruin.defectEst
