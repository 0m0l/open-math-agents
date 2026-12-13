import OMAStatements.S_oeis_a088519

/-!
# The bounded-error conjecture for the 2-Golomb sequence
Benoit Cloitre posed the question in 2003. Sudharsan Rajendiran registered this statement.
The finite seed lies between 2^54 and 2^90. Transfer through the two cumulative sums
reverses its sign, and the width invariant permits indefinite propagation.
https://github.com/Mapika/open-math-agents/blob/d2a5df505e575dd4a09f848a3e52e0fc5406f90a/research/two-golomb-error/disproof.md
-/

namespace GolombBand
noncomputable section
open OMA.S_oeis_a088519
def r : ℝ := Real.sqrt 2 - 1
def p : ℝ := 2 + r
def K : ℝ := c/(2 + Real.sqrt 2)
def M (x : ℝ) : ℝ := c*x^r
def cut (δ L : ℝ) : ℝ := L*(64/δ)^(5/7:ℝ)
def nextL (δ L : ℝ) : ℝ := K*(2*cut δ L)^p
def nextU (U : ℝ) : ℝ := K*(U/2)^p
def Low (a : ℕ → ℕ) (δ L U : ℝ) : Prop :=
  ∀ i : ℕ, L ≤ (i:ℝ) → (i:ℝ) ≤ U → (a i:ℝ) ≤ (1-δ)*M (i:ℝ)
def High (a : ℕ → ℕ) (δ L U : ℝ) : Prop :=
  ∀ i : ℕ, L ≤ (i:ℝ) → (i:ℝ) ≤ U → (1+δ)*M (i:ℝ) ≤ (a i:ℝ)
end
end GolombBand

namespace GolombBand
open Finset OMA.S_oeis_a088519
theorem run_inverse {a : ℕ → ℕ} (ha : IsGolomb2 a) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    a n ≤ m ↔ n ≤ B a m := by
  have bm : Monotone (B a) := fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) (by simp)
  have hb : n ≤ B a n := by
    calc
      n = ∑ _j ∈ Icc 1 n, 1 := by simp
      _ ≤ _ := sum_le_sum fun j hj => by
        rw [← ha.1]
        exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl,(mem_Icc.mp hj).1⟩)
  let H : ∃ k, n ≤ B a k := ⟨n,hb⟩
  let k := Nat.find H
  have hk : n ≤ B a k := Nat.find_spec H
  have hpos : 0 < k := by
    by_contra! h
    have z : k = 0 := by omega
    simp [z,B] at hk
    omega
  have hlt : B a (k-1) < n := lt_of_not_ge (Nat.find_min H (show k-1<k by omega))
  rw [ha.2.2 k n hpos hlt hk]
  exact ⟨fun h => hk.trans (bm h),fun h => Nat.find_min' H h⟩

theorem run_mono {a : ℕ → ℕ} (ha : IsGolomb2 a) {i j : ℕ} (hi : 0 < i) (hij : i≤j) : a i≤a j :=
  (run_inverse ha hi _).2 <| hij.trans <| (run_inverse ha (hi.trans_le hij) _).1 le_rfl
end GolombBand

namespace GolombBand
noncomputable section
open Finset OMA.S_oeis_a088519
theorem r_bounds : 2/5 < r ∧ r < 1/2 := by
  have h := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have q := Real.sqrt_nonneg 2
  unfold r
  constructor <;> nlinarith
theorem p_bounds : 2 < p ∧ p < 5/2 := by unfold p; constructor <;> linarith [r_bounds.1,r_bounds.2]
theorem d_eq : (1+r)*(2+r)=2+Real.sqrt 2 := by
  unfold r
  nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
theorem c_pos : 0 < c := by unfold c; positivity
theorem K_pos : 0<K := div_pos c_pos (by positivity)
theorem shifted_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    ∑ i ∈ Icc 1 m, f i = ∑ i ∈ range m, f (i+1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]
theorem power_sum (q : ℝ) (hq : 0 ≤ q) (n : ℕ) :
    (n:ℝ)^(q+1)/(q+1) ≤ ∑ i ∈ range n, ((i:ℝ)+1)^q ∧
    ∑ i ∈ range n, ((i:ℝ)+1)^q ≤ ((n:ℝ)+1)^(q+1)/(q+1) := by
  have mo (t : ℝ) (ht : 0≤t) : MonotoneOn (fun x : ℝ => x^q) (Set.Icc t (t + n)) :=
    fun _ hx _ _ h => Real.rpow_le_rpow (ht.trans hx.1) h hq
  have h := (mo 0 le_rfl).integral_le_sum
  have e := (mo 1 (by norm_num)).sum_le_integral
  simp only [zero_add,Nat.cast_add,Nat.cast_one,integral_rpow (Or.inl (show -1<q by linarith)),
    Real.zero_rpow (show q+1≠0 by linarith),sub_zero] at h
  simp only [integral_rpow (Or.inl (show -1<q by linarith)),Real.one_rpow] at e
  constructor
  · exact h
  · simp_rw [add_comm (1:ℝ)] at e
    exact e.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
def modelSum (m : ℕ) : ℝ := ∑ j ∈ range m, ∑ i ∈ range (j+1), ((i:ℝ)+1)^r

theorem model_bounds (m : ℕ) :
    (m:ℝ)^p/(2+Real.sqrt 2) ≤ modelSum m ∧ modelSum m ≤ ((m:ℝ)+2)^p/(2+Real.sqrt 2) := by
  have hr : 0 ≤ r := by linarith [r_bounds.1]
  have hq : 0 ≤ r+1 := by linarith
  have hqp : r+1+1=p := by unfold p; ring
  have den : (2+Real.sqrt 2) = p*(r+1) := by rw [← d_eq]; unfold p; ring
  have aux (n : ℕ) := power_sum (r+1) hq n
  constructor
  · rw [den,← div_div]
    calc
      _ ≤ (∑ j ∈ range m, ((j:ℝ)+1)^(r+1))/(r+1) := by
        apply div_le_div_of_nonneg_right _ hq
        simpa only [hqp] using (aux m).1
      _ ≤ _ := by
        rw [sum_div]
        exact sum_le_sum fun j _ => by simpa using (power_sum r hr (j+1)).1
  · calc
      _ ≤ (∑ j ∈ range m, (((j:ℝ)+1)+1)^(r+1))/(r+1) := by
        rw [sum_div]
        exact sum_le_sum fun j _ => by simpa using (power_sum r hr (j+1)).2
      _ ≤ (∑ j ∈ range (m+1), ((j:ℝ)+1)^(r+1))/(r+1) := by
        apply div_le_div_of_nonneg_right _ hq
        rw [sum_range_succ' (f:=fun j:ℕ => ((j:ℝ)+1)^(r+1))]
        push_cast
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := by
        rw [den,← div_div]
        apply div_le_div_of_nonneg_right _ hq
        simpa only [Nat.cast_add,Nat.cast_one,hqp,show (m:ℝ)+1+1=m+2 by ring] using (aux (m+1)).2
end
end GolombBand

namespace GolombBand
noncomputable section
open Finset OMA.S_oeis_a088519
private theorem Bexpand (a : ℕ → ℕ) (m : ℕ) :
    (B a m : ℝ) = ∑ j ∈ range m, ∑ i ∈ range (j+1), (a (i+1):ℝ) := by
  simp only [B,A,shifted_sum,Nat.cast_sum]
private def err (L : ℝ) (i : ℕ) := if i < ⌊L⌋₊ then 2*c*L^r else 0
private theorem err_nonneg (L : ℝ) (hL : 0 ≤ L) (i : ℕ) : 0 ≤ err L i := by
  unfold err
  split <;> positivity [c_pos]
private theorem err_sum (L : ℝ) (hL : 0 ≤ L) (m : ℕ) :
    ∑ j ∈ range m, ∑ i ∈ range (j+1), err L i ≤ (m:ℝ)*L*(2*c*L^r) := by
  have bound (j : ℕ) : ∑ i ∈ range j, err L i ≤ L*(2*c*L^r) := by
    calc
      _ = ∑ _i ∈ (range j).filter (· < ⌊L⌋₊), 2*c*L^r := by rw [sum_filter]; rfl
      _ = (((range j).filter (· < ⌊L⌋₊)).card:ℝ)*(2*c*L^r) := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity [c_pos])
        refine le_trans ?_ (Nat.floor_le hL)
        exact_mod_cast (show ((range j).filter (· < ⌊L⌋₊)).card ≤ ⌊L⌋₊ from
          (card_le_card (show (range j).filter (· < ⌊L⌋₊) ⊆ range ⌊L⌋₊ from fun i hi =>
            mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range _))
  calc
    _ ≤ ∑ _j ∈ range m, L*(2*c*L^r) := sum_le_sum fun j _ => bound (j+1)
    _ = _ := by simp [mul_assoc]
private theorem early {L : ℝ} {i : ℕ} (h : (i:ℝ)+1 < L) : i < ⌊L⌋₊ :=
  Nat.lt_of_succ_le <| Nat.le_floor (by exact_mod_cast (show ((i+1:ℕ):ℝ) ≤ L by push_cast; linarith))
private theorem ceil_power {L : ℝ} (hL : 1 ≤ L) : (⌈L⌉₊:ℝ)^r ≤ 2*L^r := by
  have hr : 0 ≤ r := by linarith [r_bounds.1]
  have he := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
  calc
    _ ≤ (2*L)^r := Real.rpow_le_rpow (by positivity) (by linarith) hr
    _ = (2:ℝ)^r * L^r := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa using (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (show r ≤ 1 by linarith [r_bounds.2]))

theorem low_sum {a : ℕ → ℕ} (ha : IsGolomb2 a) {δ L U : ℝ} (hd : 0 ≤ δ) (he : δ ≤ 1)
    (hL : 1 ≤ L) (hc : (⌈L⌉₊:ℝ) ≤ U) (H : Low a δ L U) (m : ℕ) (hm : (m:ℝ) ≤ U) :
    (B a m:ℝ) ≤ (1-δ)*c*modelSum m + (m:ℝ)*L*(2*c*L^r) := by
  have pt (i : ℕ) (hi : (i:ℝ)+1 ≤ U) :
      (a (i+1):ℝ) ≤ (1-δ)*c*((i:ℝ)+1)^r + err L i := by
    by_cases h : L ≤ (i:ℝ)+1
    · exact (by simpa [M,mul_assoc] using H (i+1) (by simpa) (by simpa) :
        (a (i+1):ℝ) ≤ (1-δ)*c*((i:ℝ)+1)^r).trans (le_add_of_nonneg_right (err_nonneg _ (by linarith) _))
    · rw [err,if_pos (early (lt_of_not_ge h))]
      have hiL : i+1 ≤ ⌈L⌉₊ := by
        exact_mod_cast (show ((i+1:ℕ):ℝ) ≤ (⌈L⌉₊:ℝ) by push_cast; linarith [Nat.le_ceil L])
      have h1 : (a (i+1):ℝ) ≤ (a ⌈L⌉₊:ℝ) := by exact_mod_cast run_mono ha (by omega : 0 < i+1) hiL
      have h2 := H ⌈L⌉₊ (Nat.le_ceil L) hc
      have h3 := mul_le_mul_of_nonneg_left (ceil_power hL) c_pos.le
      have epos : 0 ≤ (1-δ)*c*((i:ℝ)+1)^r := by positivity [c_pos,sub_nonneg.mpr he]
      unfold M at h2
      have cp : 0 ≤ c*(⌈L⌉₊:ℝ)^r := by positivity [c_pos]
      nlinarith [mul_nonneg hd cp]
  rw [Bexpand]
  calc
    _ ≤ ∑ j ∈ range m, ∑ i ∈ range (j+1), ((1-δ)*c*((i:ℝ)+1)^r + err L i) := by
      apply sum_le_sum; intro j hj; apply sum_le_sum; intro i hi
      exact pt i ((by exact_mod_cast (show i+1 ≤ m by simp at hj hi; omega) : (i:ℝ)+1 ≤ m).trans hm)
    _ = (1-δ)*c*modelSum m + ∑ j ∈ range m, ∑ i ∈ range (j+1), err L i := by
      simp [modelSum,sum_add_distrib,mul_sum]
    _ ≤ _ := add_le_add le_rfl (err_sum L (by linarith) m)

theorem high_sum {a : ℕ → ℕ} {δ L U : ℝ} (_hd : 0 ≤ δ) (he : δ ≤ 1)
    (hL : 1 ≤ L) (H : High a δ L U) (m : ℕ) (hm : (m:ℝ) ≤ U) :
    (1+δ)*c*modelSum m ≤ (B a m:ℝ) + (m:ℝ)*L*(2*c*L^r) := by
  have pt (i : ℕ) (hi : (i:ℝ)+1 ≤ U) :
      (1+δ)*c*((i:ℝ)+1)^r ≤ (a (i+1):ℝ) + err L i := by
    by_cases h : L ≤ (i:ℝ)+1
    · exact (by simpa [M,mul_assoc] using H (i+1) (by simpa) (by simpa) :
        (1+δ)*c*((i:ℝ)+1)^r ≤ (a (i+1):ℝ)).trans (le_add_of_nonneg_right (err_nonneg _ (by linarith) _))
    · rw [err,if_pos (early (lt_of_not_ge h))]
      have q := Real.rpow_le_rpow (show 0 ≤ (i:ℝ)+1 by positivity) (le_of_not_ge h) (show 0 ≤ r by linarith [r_bounds.1])
      have hc := mul_le_mul_of_nonneg_left q c_pos.le
      have b : 0 ≤ c*((i:ℝ)+1)^r := by positivity [c_pos]
      nlinarith [mul_nonneg (sub_nonneg.mpr he) b]
  rw [Bexpand]
  calc
    _ = ∑ j ∈ range m, ∑ i ∈ range (j+1), (1+δ)*c*((i:ℝ)+1)^r := by simp [modelSum,mul_sum]
    _ ≤ ∑ j ∈ range m, ∑ i ∈ range (j+1), ((a (i+1):ℝ) + err L i) := by
      apply sum_le_sum; intro j hj; apply sum_le_sum; intro i hi
      exact pt i ((by exact_mod_cast (show i+1 ≤ m by simp at hj hi; omega) : (i:ℝ)+1 ≤ m).trans hm)
    _ = (∑ j ∈ range m, ∑ i ∈ range (j+1), (a (i+1):ℝ)) + ∑ j ∈ range m, ∑ i ∈ range (j+1), err L i := by simp [sum_add_distrib]
    _ ≤ _ := add_le_add le_rfl (err_sum L (by linarith) m)
end
end GolombBand

namespace GolombBand
noncomputable section
open OMA.S_oeis_a088519
theorem cut_ge {δ L : ℝ} (hd : 0 < δ) (he : δ ≤ 1/10000) (hl : 0 ≤ L) : L ≤ cut δ L := by
  have hb : 1 ≤ 64/δ := (le_div_iff₀ hd).2 (by linarith)
  exact le_mul_of_one_le_right hl (Real.one_le_rpow hb (by norm_num))
theorem tail_bound {δ L m : ℝ} (hd : 0 < δ) (he : δ ≤ 1/10000) (hl : 0 < L)
    (hm : cut δ L ≤ m) : m*L*(2*c*L^r) ≤ (δ/8)*(K*m^p) := by
  have hml := (cut_ge hd he hl.le).trans hm
  have hm0 := hl.trans_le hml
  have hr : 0 < r+1 := by linarith [r_bounds.1]
  have hb : 0 < 64/δ := by positivity
  have q : (64/δ)^(5/7:ℝ) ≤ m/L := (le_div_iff₀ hl).2 (by simpa [cut,mul_comm] using hm)
  have q1 : 1 ≤ m/L := (le_div_iff₀ hl).2 (by linarith)
  have q2 := Real.rpow_le_rpow (Real.rpow_nonneg hb.le _) q (show 0 ≤ (7/5:ℝ) by norm_num)
  rw [← Real.rpow_mul hb.le,show (5/7:ℝ)*(7/5)=1 by norm_num,Real.rpow_one] at q2
  have q3 := q2.trans (Real.rpow_le_rpow_of_exponent_le q1 (show (7/5:ℝ) ≤ r+1 by linarith [r_bounds.1]))
  rw [Real.div_rpow hm0.le hl.le] at q3
  have q4 := (le_div_iff₀ (Real.rpow_pos_of_pos hl _)).1 q3
  have q5 : 64*L^(r+1) ≤ δ*m^(r+1) := by
    calc
      _ = δ*((64/δ)*L^(r+1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left q4 hd.le
  have hD : 0 < 2+Real.sqrt 2 := by positivity
  have hD4 : 2+Real.sqrt 2 ≤ 4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  have h1 : m*L*(2*c*L^r) = 2*c*m*L^(r+1) := by rw [Real.rpow_add_one hl.ne']; ring
  have h2 : m^p = m*m^(r+1) := by
    rw [show p=r+1+1 by unfold p; ring,Real.rpow_add_one hm0.ne']; ring
  rw [h1,h2,K]
  have hK : c=(c/(2+Real.sqrt 2))*(2+Real.sqrt 2) := by field_simp
  calc
    _ = (c/(2+Real.sqrt 2))*m*(2*(2+Real.sqrt 2)*L^(r+1)) := by
      calc
        _ = 2*((c/(2+Real.sqrt 2))*(2+Real.sqrt 2))*m*L^(r+1) := by rw [← hK]
        _ = _ := by ring
    _ ≤ (c/(2+Real.sqrt 2))*m*(8*L^(r+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity [c_pos])
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hl.le _)
    _ ≤ (c/(2+Real.sqrt 2))*m*((δ/8)*m^(r+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity [c_pos])
      linarith
    _ = _ := by ring

theorem shift_bound {m : ℝ} (hm : 10 ≤ m) : (m+2)^p ≤ (1+10/m)*m^p := by
  have hm0 : 0 < m := by linarith
  have hy : 0 ≤ 2/m := by positivity
  have hys : 2/m ≤ 1/5 := (div_le_iff₀ hm0).2 (by linarith)
  have hq : (1+2/m)^p ≤ (1+2/m)^3 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+2/m by linarith) (show p ≤ (3:ℝ) by linarith [p_bounds.2]))
  have e := mul_le_mul_of_nonneg_right hys hy
  have f := mul_le_mul_of_nonneg_right e hy
  have hq2 : (1+2/m)^3 ≤ 1+5*(2/m) := by nlinarith
  calc
    _ = (1+2/m)^p*m^p := by rw [← Real.mul_rpow (by positivity) hm0.le]; congr 1; field_simp
    _ ≤ (1+5*(2/m))*m^p := mul_le_mul_of_nonneg_right (hq.trans hq2) (Real.rpow_nonneg hm0.le _)
    _ = _ := by ring
end
end GolombBand

namespace GolombBand
noncomputable section
open OMA.S_oeis_a088519
theorem model_identity {x : ℝ} (hx : 0 ≤ x) : K*(M x)^p=x := by
  have hd : 0 < 2+Real.sqrt 2 := by positivity
  have hrp : r*p=1 := by
    unfold p r
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  have hcp : c^(p+1) = 2+Real.sqrt 2 := by
    unfold c
    rw [← Real.rpow_mul hd.le,show 1/(2+Real.sqrt 2)*(p+1) = 1 by unfold p r; field_simp; ring,Real.rpow_one]
  rw [Real.rpow_add_one c_pos.ne'] at hcp
  unfold M K
  rw [Real.mul_rpow c_pos.le (Real.rpow_nonneg hx _),← Real.rpow_mul hx,hrp,Real.rpow_one]
  field_simp
  nlinarith [congrArg (fun t : ℝ => t*x) hcp]
private theorem margin_hi {δ : ℝ} (hd : 0 < δ) (he : δ ≤ 1/10000) :
    (1-δ/2)*(1+δ/8)^p < 1 := by
  have hα : (1+δ/8)^p ≤ (1+δ/8)^3 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+δ/8 by linarith) (show p ≤ (3:ℝ) by linarith [p_bounds.2]))
  have a : δ/8 ≤ 1/8 := by linarith
  have q := mul_le_mul_of_nonneg_right a (show 0≤δ/8 by positivity)
  have w := mul_le_mul_of_nonneg_right q (show 0≤δ/8 by positivity)
  have h3 : (1+δ/8)^3 ≤ 1+δ/2 := by nlinarith
  calc
    _ ≤ (1-δ/2)*(1+δ/2) := mul_le_mul_of_nonneg_left (hα.trans h3) (by linarith)
    _ < 1 := by nlinarith [sq_pos_of_pos hd]
private theorem margin_lo {δ : ℝ} (hd : 0 < δ) (he : δ ≤ 1/10000) :
    1 < (1+δ/2)*(1-δ/6)^p := by
  have h := one_add_mul_self_le_rpow_one_add (s:= -(δ/6)) (by linarith) (p:=p) (by linarith [p_bounds.1])
  rw [← sub_eq_add_neg] at h
  have q := mul_le_mul_of_nonneg_right (le_of_lt p_bounds.2) hd.le
  have h' : 1-(5/2)*(δ/6) ≤ (1-δ/6)^p := by linarith
  have b := mul_le_mul_of_nonneg_right he hd.le
  calc
    1 < (1+δ/2)*(1-(5/2)*(δ/6)) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by linarith)

theorem invert_bounds {a : ℕ → ℕ} (ha : IsGolomb2 a) {δ L U : ℝ}
    (hd : 0<δ) (he : δ ≤ 1/10000) (hl : 100/δ ≤ L) (hu : (⌈L⌉₊:ℝ) ≤ U) :
    ((∀ m : ℕ, cut δ L ≤ (m:ℝ) → (m:ℝ) ≤ U →
      (B a m:ℝ) ≤ (1-δ/2)*(K*(m:ℝ)^p)) → High a (δ/8) (nextL δ L) (nextU U)) ∧
    ((∀ m : ℕ, cut δ L ≤ (m:ℝ) → (m:ℝ) ≤ U →
      (1+δ/2)*(K*(m:ℝ)^p) ≤ (B a m:ℝ)) → Low a (δ/8) (nextL δ L) (nextU U)) := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hu0 : 0 ≤ U := (Nat.cast_nonneg _).trans hu
  let b := cut δ L
  have hb : L ≤ b := cut_ge hd he hL.le
  have hb0 := hL.trans_le hb
  have hbig : 100 ≤ δ*b := by
    have t := (div_le_iff₀ hd).1 (hl.trans hb)
    linarith
  have info (n : ℕ) (hnl : nextL δ L ≤ (n:ℝ)) (hnu : (n:ℝ) ≤ nextU U) :
      2*b ≤ M n ∧ M n ≤ U/2 ∧ 0<n := by
    have hMn : 0 ≤ M n := mul_nonneg c_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hlow : K*(2*b)^p ≤ K*(M n)^p := by rw [model_identity (Nat.cast_nonneg _)]; exact hnl
    have hupp : K*(M n)^p ≤ K*(U/2)^p := by rw [model_identity (Nat.cast_nonneg _)]; exact hnu
    have hp := p_bounds.1
    have bi := (Real.rpow_le_rpow_iff (by positivity : 0 ≤ 2*b) hMn (by linarith : 0<p)).1 ((le_of_mul_le_mul_left hlow K_pos))
    refine ⟨bi,(Real.rpow_le_rpow_iff hMn (by positivity) (by linarith : 0<p)).1 (le_of_mul_le_mul_left hupp K_pos),?_⟩
    by_contra! ht
    have hz : n=0 := by omega
    simp only [hz,Nat.cast_zero,M,Real.zero_rpow (show r ≠ 0 by linarith [r_bounds.1]),mul_zero] at bi
    linarith
  constructor
  · intro H n hnl hnu
    obtain ⟨h1,h2,hn⟩ := info n hnl hnu
    let x := M n
    let m := ⌊(1+δ/8)*x⌋₊
    have hx : 0 < x := by dsimp [x]; linarith
    have hh : 0 ≤ (1+δ/8)*x := by positivity
    have floor1 : (m:ℝ) ≤ (1+δ/8)*x := Nat.floor_le hh
    have floor2 : (1+δ/8)*x < (m:ℝ)+1 := Nat.lt_floor_add_one _
    have b1 : 1 ≤ b := by nlinarith [mul_le_mul_of_nonneg_right he hb0.le]
    change 2*b ≤ x at h1
    change x ≤ U/2 at h2
    have mb : b ≤ (m:ℝ) := by nlinarith [mul_nonneg hd.le hx.le]
    have mu : (m:ℝ) ≤ U := by nlinarith [mul_le_mul_of_nonneg_right he hx.le]
    have hpow := Real.rpow_le_rpow (show (0:ℝ) ≤ m by positivity) floor1 (show 0≤p by linarith [p_bounds.1])
    rw [Real.mul_rpow (by positivity) hx.le] at hpow
    have hbnd : (B a m:ℝ) < n := by
      calc
        _ ≤ (1-δ/2)*(K*(m:ℝ)^p) := H m mb mu
        _ ≤ (1-δ/2)*(K*((1+δ/8)^p*x^p)) := by gcongr <;> first | exact K_pos.le | linarith
        _ = ((1-δ/2)*(1+δ/8)^p)*(K*x^p) := by ring
        _ < 1*(K*x^p) := mul_lt_mul_of_pos_right (margin_hi hd he) (mul_pos K_pos (Real.rpow_pos_of_pos hx _))
        _ = _ := by rw [one_mul,model_identity (Nat.cast_nonneg _)]
    have hi : m < a n := lt_of_not_ge (fun hh => (by exact_mod_cast hbnd : B a m < n).not_ge ((run_inverse ha hn m).1 hh))
    exact le_trans (le_of_lt floor2) (by exact_mod_cast hi : (m:ℝ)+1 ≤ (a n:ℝ))
  · intro H n hnl hnu
    obtain ⟨h1,h2,hn⟩ := info n hnl hnu
    let x := M n
    change 2*b ≤ x at h1
    change x ≤ U/2 at h2
    let m := ⌊(1-δ/8)*x⌋₊
    have hx : 0 < x := by linarith
    have hh : 0 ≤ (1-δ/8)*x := mul_nonneg (by linarith) hx.le
    have floor1 : (m:ℝ) ≤ (1-δ/8)*x := Nat.floor_le hh
    have floor2 : (1-δ/8)*x < (m:ℝ)+1 := Nat.lt_floor_add_one _
    have bm := mul_le_mul_of_nonneg_left h1 hd.le
    have mlo : (1-δ/6)*x ≤ (m:ℝ) := by nlinarith
    have mb : b ≤ (m:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right he hx.le]
    have mu : (m:ℝ) ≤ U := by nlinarith [mul_nonneg hd.le hx.le]
    have hpos : 0 ≤ 1-δ/6 := by linarith
    have hpow := Real.rpow_le_rpow (mul_nonneg hpos hx.le) mlo (show 0≤p by linarith [p_bounds.1])
    rw [Real.mul_rpow hpos hx.le] at hpow
    have hbnd : (n:ℝ) < B a m := by
      calc
        _ = 1*(K*x^p) := by rw [one_mul,model_identity (Nat.cast_nonneg _)]
        _ < ((1+δ/2)*(1-δ/6)^p)*(K*x^p) := mul_lt_mul_of_pos_right (margin_lo hd he) (mul_pos K_pos (Real.rpow_pos_of_pos hx _))
        _ = (1+δ/2)*(K*((1-δ/6)^p*x^p)) := by ring
        _ ≤ (1+δ/2)*(K*(m:ℝ)^p) := by gcongr; exact K_pos.le
        _ ≤ _ := H m mb mu
    have hi := (run_inverse ha hn m).2 (by exact_mod_cast hbnd.le)
    exact (by exact_mod_cast hi : (a n:ℝ) ≤ (m:ℝ)).trans floor1
end
end GolombBand

namespace GolombBand
noncomputable section
open OMA.S_oeis_a088519
theorem transfer {a : ℕ → ℕ} (ha : IsGolomb2 a) {δ L U : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ 1/10000) (hL : 100/δ ≤ L) (hceil : (⌈L⌉₊ : ℝ) ≤ U) :
    (Low a δ L U → High a (δ/8) (nextL δ L) (nextU U)) ∧
    (High a δ L U → Low a (δ/8) (nextL δ L) (nextU U)) := by
  have h1 : 100 ≤ L*δ := (div_le_iff₀ hδ).1 hL
  have hL0 : 0<L := lt_of_lt_of_le (by positivity) hL
  have hL10 : 10 ≤ L := by nlinarith [mul_le_mul_of_nonneg_left hd hL0.le]
  have he : δ ≤ 1 := by linarith
  have inv := invert_bounds ha hδ hd hL hceil
  constructor
  · intro H
    apply inv.1
    intro m mb mu
    have hLm := (cut_ge hδ hd hL0.le).trans mb
    have m0 : 0<(m:ℝ) := hL0.trans_le hLm
    have t := tail_bound hδ hd hL0 mb
    have g := shift_bound (hL10.trans hLm)
    have h10 : 10/(m:ℝ) ≤ δ/10 := (div_le_iff₀ m0).2 (by nlinarith [mul_le_mul_of_nonneg_right hLm hδ.le])
    let E := K*(m:ℝ)^p
    have e0 : 0 ≤ E := mul_nonneg K_pos.le (Real.rpow_nonneg m0.le _)
    have main : (1-δ)*c*modelSum m ≤ (1-δ)*(1+δ/10)*E := by
      calc
        _ ≤ (1-δ)*c*(((m:ℝ)+2)^p/(2+Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left (model_bounds m).2 (mul_nonneg (by linarith) c_pos.le)
        _ = (1-δ)*K*((m:ℝ)+2)^p := by unfold K; ring
        _ ≤ (1-δ)*K*((1+10/(m:ℝ))*(m:ℝ)^p) := mul_le_mul_of_nonneg_left g (mul_nonneg (by linarith) K_pos.le)
        _ = (1-δ)*(1+10/(m:ℝ))*E := by unfold E; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) e0
    have sc : (1-δ)*(1+δ/10)+δ/8 ≤ 1-δ/2 := by nlinarith [sq_nonneg δ]
    exact (low_sum ha hδ.le he (by linarith) hceil H m mu).trans <|
      (add_le_add main t).trans <| by
        change _ ≤ (1-δ/2)*E
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right sc e0
  · intro H
    apply inv.2
    intro m mb mu
    have t := tail_bound hδ hd hL0 mb
    let E := K*(m:ℝ)^p
    have e0 : 0 ≤ E := mul_nonneg K_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hh := high_sum hδ.le he (by linarith) H m mu
    have main : (1+δ)*E ≤ (1+δ)*c*modelSum m := by
      calc
        _ = (1+δ)*c*((m:ℝ)^p/(2+Real.sqrt 2)) := by unfold E K; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (model_bounds m).1 (mul_nonneg (by linarith) c_pos.le)
    change _ ≤ (δ/8)*E at t
    change (1+δ/2)*E ≤ _
    nlinarith [(main.trans hh),mul_nonneg hδ.le e0]
end
end GolombBand

namespace GolombConstruction
open Finset OMA.S_oeis_a088519
private theorem Bmono (a : ℕ → ℕ) : Monotone (B a) := by
  intro n m h
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
  simp
private noncomputable def pick (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, n ≤ k ∨ n ≤ B a k from ⟨n,Or.inl le_rfl⟩)
private theorem pick_le (a : ℕ → ℕ) (n k : ℕ) : pick a n ≤ k ↔ n ≤ k ∨ n ≤ B a k := by
  constructor
  · intro h
    have s : n ≤ pick a n ∨ n ≤ B a (pick a n) := by unfold pick; exact Nat.find_spec (p := fun k => n ≤ k ∨ n ≤ B a k) _
    exact s.imp (fun t => t.trans h) (fun t => t.trans (Bmono a h))
  · intro h
    unfold pick
    exact Nat.find_min' _ h
noncomputable def seq (n : ℕ) : ℕ :=
  pick (fun i => if _h : i < n then seq i else 0) n
termination_by n

private theorem seq_pos {n : ℕ} (hn : 0 < n) : 0 < seq n := by
  have ne : ¬seq n≤0 := by
    rw [seq,pick_le]
    simp [B,Nat.not_le.mpr hn]
  omega
private theorem Apos {n : ℕ} (hn : 0<n) : 1 ≤ A seq n := by
  exact (show 1 ≤ seq 1 from seq_pos (n:=1) (by decide)).trans
    (Finset.single_le_sum (f := seq) (fun i _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩))
private theorem lower (k : ℕ) : k ≤ B seq k := by
  calc
    k = ∑ _i ∈ Icc 1 k, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => Apos (Finset.mem_Icc.mp hi).1
private theorem agree (n k : ℕ) (hk : k<n) :
    B (fun i => if _h : i<n then seq i else 0) k = B seq k := by
  unfold B
  apply sum_congr rfl
  intro j hj
  unfold A
  apply sum_congr rfl
  intro i hi
  simp [(Finset.mem_Icc.mp hi).2.trans_lt ((Finset.mem_Icc.mp hj).2.trans_lt hk)]
theorem inverse (n k : ℕ) : seq n ≤ k ↔ n ≤ B seq k := by
  conv_lhs => lhs; rw [seq]
  rw [pick_le]
  by_cases h : k<n
  · rw [agree n k h]
    simp [Nat.not_le.mpr h]
  · have t : n≤k := by omega
    simp [t,t.trans (lower k)]

theorem valid_sequence : IsGolomb2 seq := by
  have h1 : seq 1=1 := by
    have p := seq_pos (n:=1) (by decide)
    have q := (inverse 1 1).2 (lower 1)
    omega
  have h2 : seq 2=2 := by
    have u := (inverse 2 2).2 (lower 2)
    have v : ¬ seq 2 ≤ 1 := by rw [inverse]; simp [B,A,h1]
    omega
  refine ⟨h1,h2,?_⟩
  intro n m hn hl hu
  have upper := (inverse m n).2 hu
  have lower : ¬seq m ≤ n-1 := by rw [inverse]; omega
  omega
end GolombConstruction
namespace GolombLadder
open GolombBand Real Filter Topology OMA.S_oeis_a088519
noncomputable section
def two (x : ℝ) := (2:ℝ)^x
private theorem two_pos (x : ℝ) : 0 < two x := Real.rpow_pos_of_pos (by norm_num) _
private theorem two_mono {x y : ℝ} (h : x ≤ y) : two x ≤ two y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h
private theorem two_add (x y : ℝ) : two (x+y) = two x * two y := Real.rpow_add (by norm_num) _ _
private theorem two_pow (x y : ℝ) : (two x)^y = two (x*y) := (Real.rpow_mul (by norm_num) _ _).symm
private theorem sq2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
private theorem rlo : (1:ℝ)/3 ≤ r := by unfold r; nlinarith [sq2,Real.sqrt_nonneg 2]
private theorem plo : (12:ℝ)/5 ≤ p := by unfold p r; nlinarith [sq2,Real.sqrt_nonneg 2]
private theorem c1 : 1 ≤ c := Real.one_le_rpow (by linarith [Real.sqrt_nonneg 2]) (by positivity)
private theorem kpos : 0<K := by unfold K c; positivity
private theorem klo : (1:ℝ)/4 ≤ K := by
  unfold K
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq2,c1,Real.sqrt_nonneg 2]
def δ (j : ℕ) := 1/(10000 * two (3*(j:ℝ)))
def floorSize (j : ℕ) := two (48+12*(j:ℝ))
def width (j : ℕ) := two (34+6*(j:ℝ))
private theorem dp (j : ℕ) : 0 < δ j := by unfold δ; exact one_div_pos.mpr (mul_pos (by norm_num) (two_pos _))
private theorem dsucc (j : ℕ) : δ (j+1) = δ j / 8 := by
  unfold δ
  rw [show 3*((j+1:ℕ):ℝ) = 3*(j:ℝ)+3 by push_cast; ring,two_add]
  norm_num [two]; ring
private theorem dsmall (j : ℕ) : δ j ≤ 1/10000 := by
  have hh := two_mono (x:=0) (y:=3*(j:ℝ)) (by positivity)
  norm_num [two] at hh
  unfold δ two
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)
private theorem need_size (j : ℕ) : 100 / δ j ≤ floorSize j := by
  unfold δ floorSize
  have hh := two_mono (y:=48+12*(j:ℝ)) (x:=20+3*(j:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  rw [two_add] at hh
  rw [div_div_eq_mul_div,div_one]
  norm_num [two] at hh ⊢
  linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (3*(j:ℝ))]
private theorem cut_hi (j : ℕ) {L : ℝ} (hl : 0 ≤ L) :
    cut (δ j) L ≤ L*two (15+3*(j:ℝ)) := by
  unfold cut
  apply mul_le_mul_of_nonneg_left _ hl
  have a : 64/δ j ≤ two (21+3*(j:ℝ)) := by
    rw [δ,two_add,div_div_eq_mul_div,div_one]
    norm_num [two]; linarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (3*(j:ℝ))]
  calc
    _ ≤ (two (21+3*(j:ℝ)))^((5:ℝ)/7) := Real.rpow_le_rpow (div_nonneg (by norm_num) (dp j).le) a (by norm_num)
    _ = _ := two_pow _ _
    _ ≤ _ := two_mono (by linarith [Nat.cast_nonneg (α:=ℝ) j])
private theorem next_size (j : ℕ) {L : ℝ} (hl : floorSize j ≤ L) :
    floorSize (j+1) ≤ nextL (δ j) L := by
  have base : 1 ≤ floorSize j := by
    have := two_mono (y:=48+12*(j:ℝ)) (x:=0) (by positivity)
    simpa [two,floorSize] using this
  have cL : L ≤ cut (δ j) L := by
    unfold cut
    calc
      L = L*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow ((le_div_iff₀ (dp j)).mpr (by linarith [dsmall j])) (by norm_num)) (by linarith)
  have gr : L^2 ≤ nextL (δ j) L := by
    have raise := Real.rpow_le_rpow_of_exponent_le (x:=2*cut (δ j) L) (by linarith) (show (2:ℝ) ≤ p by linarith [plo])
    rw [Real.rpow_two] at raise
    have sq := pow_le_pow_left₀ (by linarith : 0≤2*L) (by linarith : 2*L ≤ 2*cut (δ j) L) 2
    calc
      L^2 = (1/4:ℝ)*(2*L)^2 := by ring
      _ ≤ K*(2*cut (δ j) L)^p := mul_le_mul klo (sq.trans raise) (by positivity) kpos.le
  apply le_trans _ gr
  have up := pow_le_pow_left₀ (by linarith : 0 ≤ floorSize j) hl 2
  apply le_trans _ up
  unfold floorSize
  rw [←Real.rpow_two,two_pow]
  apply two_mono
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) j]
private theorem advance_width (j : ℕ) {L U : ℝ} (hl : 0<L) (hw : width j * L ≤ U) :
    width (j+1) * nextL (δ j) L ≤ nextU U := by
  let v := two (17+3*(j:ℝ))
  have vpos : 0<v := two_pos _
  have cutpos : 0<cut (δ j) L := by unfold cut; exact mul_pos hl (Real.rpow_pos_of_pos (div_pos (by norm_num) (dp j)) _)
  have part : (2*cut (δ j) L) * v ≤ U/2 := by
    have h := mul_le_mul_of_nonneg_right (cut_hi j hl.le) vpos.le
    have b : two (15+3*(j:ℝ))*v*4 = width j := by
      change two _*two _*4 = two _
      rw [←two_add,show (4:ℝ)=two 2 by norm_num [two],←two_add]
      congr 1 <;> ring
    linarith only [show (2*cut (δ j) L)*v ≤ 2*(L*two (15+3*(j:ℝ))*v) by linarith only [h],
      show 4*(L*two (15+3*(j:ℝ))*v) ≤ U by convert hw using 1; rw [←b]; ring]
  have wle : width (j+1) ≤ v ^ p := by
    rw [show v ^ p = two ((17+3*(j:ℝ))*p) from two_pow _ _]
    apply two_mono
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) j, mul_nonneg (show (0:ℝ) ≤ j by positivity)
      (show 0≤p-12/5 by linarith [plo]),plo]
  have raised := Real.rpow_le_rpow (mul_nonneg (by positivity) vpos.le) part (show (0:ℝ)≤p by linarith [plo])
  rw [Real.mul_rpow (by positivity) vpos.le] at raised
  unfold nextU nextL
  calc
    _ ≤ (v^p) * (K*(2*cut (δ j) L)^p) := mul_le_mul_of_nonneg_right wle (mul_nonneg kpos.le (Real.rpow_nonneg (by positivity) _))
    _ = K*((2*cut (δ j) L)^p*v^p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left raised kpos.le

abbrev TransferFor (a : ℕ → ℕ) : Prop :=
  ∀ (j : ℕ) (L U : ℝ), 100 / δ j ≤ L → (⌈L⌉₊:ℝ) ≤ U →
    (Low a (δ j) L U → High a (δ j / 8) (nextL (δ j) L) (nextU U)) ∧
    (High a (δ j) L U → Low a (δ j / 8) (nextL (δ j) L) (nextU U))

private theorem ceiling_ok (j : ℕ) {L U : ℝ} (hl : floorSize j ≤ L) (hw : width j * L ≤ U) :
    (⌈L⌉₊:ℝ) ≤ U := by
  have l : 1≤L := (show 1≤floorSize j by
    have h := two_mono (x:=0) (y:=48+12*(j:ℝ)) (by positivity)
    simpa [floorSize,two] using h).trans hl
  have w : 2≤width j := by
    have h := two_mono (x:=1) (y:=34+6*(j:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    simpa [two,width] using h
  have e := Nat.ceil_lt_add_one (by linarith : 0≤L)
  nlinarith [mul_nonneg (sub_nonneg.mpr w) (by linarith : 0≤L)]
theorem bands (a : ℕ → ℕ) (seed : High a (1/10000) (2^54) (2^90)) (H : TransferFor a) (j : ℕ) :
    ∃ L U : ℝ, floorSize j ≤ L ∧ width j * L ≤ U ∧ (Low a (δ j) L U ∨ High a (δ j) L U) := by
  induction j with
  | zero =>
    refine ⟨2^54,2^90,?_,?_,Or.inr ?_⟩
    · norm_num [floorSize,two]
    · norm_num [width,two]
    · simpa [δ,two] using seed
  | succ j ih =>
    obtain ⟨L,U,hl,hw,b⟩ := ih
    have hp := (two_pos _).trans_le hl
    have h := H j L U ((need_size j).trans hl) (ceiling_ok j hl hw)
    refine ⟨_,_,next_size j hl,advance_width j hp hw,?_⟩
    rw [dsucc]
    exact b.elim (fun e => Or.inr (h.1 e)) (fun e => Or.inl (h.2 e))

private theorem lower_error (j : ℕ) {n : ℕ} (h : floorSize j ≤ (n:ℝ)) :
    two j ≤ δ j * M n := by
  have nn := (two_pos _).trans_le h
  have ed : two (16+4*(j:ℝ)) ≤ (n:ℝ)^r := by
    apply le_trans _ (Real.rpow_le_rpow (two_pos _).le h (by linarith [rlo]))
    rw [two_pow]
    apply two_mono
    nlinarith [mul_nonneg (show 0 ≤ (j:ℝ) by positivity) (show 0 ≤ r-1/3 by linarith [rlo]),rlo]
  have m := mul_le_mul_of_nonneg_right c1 ((two_pos _).le.trans ed)
  unfold δ M
  have e : two j*(10000*two (3*(j:ℝ))) ≤ two (16+4*(j:ℝ)) := by
    rw [two_add]
    have f : two j*two (3*(j:ℝ))=two (4*(j:ℝ)) := by rw [←two_add];congr 1;ring
    have t : (10000:ℝ) ≤ two 16 := by norm_num [two]
    nlinarith only [f,mul_nonneg (sub_nonneg.mpr t) (two_pos (4*(j:ℝ))).le]
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (mul_pos (by norm_num) (two_pos _))]
  exact e.trans (ed.trans (by simpa using m))

theorem contradicts (a : ℕ → ℕ) (seed : High a (1/10000) (2^54) (2^90)) (H : TransferFor a) :
    ¬ Asymptotics.IsBigO atTop (fun n : ℕ => (a n:ℝ)-c*(n:ℝ)^(Real.sqrt 2-1)) (fun _ : ℕ => (1:ℝ)) := by
  intro hb
  obtain ⟨C,hC⟩ := hb.bound
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  obtain ⟨j,hj⟩ := exists_nat_gt (max C (N:ℝ))
  obtain ⟨L,U,hL,hU,b⟩ := bands a seed H j
  let n := ⌈L⌉₊
  have ln : L ≤ (n:ℝ) := Nat.le_ceil L
  have un : (n:ℝ) ≤ U := ceiling_ok j hL hU
  have powj : (j:ℝ) ≤ two j := by
    unfold two
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n:=j)))
  have jn : two j ≤ (n:ℝ) := by
    exact (two_mono (by linarith [Nat.cast_nonneg (α:=ℝ) j] : (j:ℝ) ≤ 48+12*j)).trans (hL.trans ln)
  have huse := hN n (show N≤n by exact_mod_cast (show (N:ℝ) ≤ n by linarith [le_max_right C (N:ℝ)]))
  simp only [Real.norm_eq_abs,abs_one,mul_one] at huse
  change |(a n:ℝ)-M n| ≤ C at huse
  have big := lower_error j (hL.trans ln)
  obtain ⟨left,right⟩ := abs_le.mp huse
  rcases b with low|high
  · have := low n ln un
    nlinarith [le_max_left C (N:ℝ)]
  · have := high n ln un
    nlinarith [le_max_left C (N:ℝ)]
end
end GolombLadder
namespace GolombCap
open GolombBand GolombLadder GolombConstruction OMA.S_oeis_a088519
/-- The analytic and infinite parts are unconditional. A single finite seed on the constructed sequence suffices. -/
theorem disproof_of_seed
    (seed : High seq (1/10000) (2^54) (2^90)) :
    ¬ (type_of% @OMA.S_oeis_a088519.main) := by
  have hseq := GolombConstruction.valid_sequence
  have tr : TransferFor seq := by
    intro j L U hL hU
    apply transfer hseq _ _ hL hU
    · unfold GolombLadder.δ GolombLadder.two; positivity
    · unfold GolombLadder.δ GolombLadder.two
      apply one_div_le_one_div_of_le (by norm_num)
      have h := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) (by positivity : (0:ℝ) ≤ 3*(j:ℝ))
      linarith
  exact fun h => GolombLadder.contradicts seq seed tr (h seq hseq)
end GolombCap
namespace GolombSeedCompare
open GolombBand OMA.S_oeis_a088519 Real
theorem r_range : (408:ℝ)/985 < r ∧ r < (577:ℝ)/1393 := by
  unfold r
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
private theorem invD : (1:ℝ)/(2+√2) = (1-r)/2 := by
  unfold r
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
private theorem c_rat : ((3:ℚ)+577/1393)^577 < ((143284:ℚ)/100000)^1970 := by decide +kernel
theorem c_bound : c < (143284:ℝ)/100000 := by
  unfold c
  calc
    _ ≤ (3+577/1393:ℝ)^(1/(2+√2):ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      linarith [r_range.2,show r = √2-1 by rfl]
    _ ≤ (3+577/1393:ℝ)^((577:ℝ)/1970) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [invD]
      linarith [r_range.1]
    _ < _ := by
      apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (1970:ℕ)≠0)).mp
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num only [Nat.cast_ofNat,show (577/1970:ℝ)*1970=577 by norm_num,Real.rpow_natCast]
      have h := (Rat.cast_lt (K := ℝ)).mpr c_rat
      push_cast at h
      convert h using 1 <;> norm_num
/-- Exact integer powers suffice for the entire real comparison, without approximating each term. -/
theorem from_integer {n k : ℕ} (hn : 1≤n)
    (h : (10001*143284:ℕ)^1393*n^577 ≤ (10000*100000*k)^1393) :
    (1+1/10000)*M n ≤ (k:ℝ) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have q := Real.rpow_le_rpow_of_exponent_le h0 r_range.2.le
  have h1 : (1+1/10000:ℝ)* c * (n:ℝ)^r ≤
      (1+1/10000:ℝ)*(143284/100000)*(n:ℝ)^((577:ℝ)/1393) := by
    exact mul_le_mul (by gcongr; exact c_bound.le) q (Real.rpow_nonneg npos.le _) (by norm_num)
  unfold M
  rw [←mul_assoc]
  apply h1.trans
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (1393:ℕ)≠0)).mp
  rw [mul_pow,←Real.rpow_mul_natCast npos.le]
  norm_num only [Nat.cast_ofNat,show (577/1393:ℝ)*1393=577 by norm_num,Real.rpow_natCast]
  have hh : (10001*143284:ℝ)^1393*(n:ℝ)^577 ≤ (10000*100000*k:ℝ)^1393 := by exact_mod_cast h
  rw [show (358245821/250000000:ℝ) = (10001*143284)/(10000*100000) by norm_num,div_pow,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [Real.rpow_ofNat]
  exact hh.trans_eq ((mul_pow (10000*100000:ℝ) (k:ℝ) 1393).trans (mul_comm _ _))
end GolombSeedCompare
namespace GolombSeed
open OMA.S_oeis_a088519 Finset

theorem A_succ (a : ℕ → ℕ) (n : ℕ) : A a (n+1) = A a n + a (n+1) := by
  unfold A
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]

theorem B_succ (a : ℕ → ℕ) (n : ℕ) : B a (n+1) = B a n + A a (n+1) := by
  unfold B
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]

def tri (t : ℕ) := t*(t+1)/2
private theorem tri_succ (t : ℕ) : tri (t+1)=tri t+(t+1) := by
  unfold tri
  rw [show (t+1)*(t+1+1)=t*(t+1)+2*(t+1) by ring]
  omega

/-- First and second cumulative sums at an arbitrary offset into the next run. -/
theorem in_run {a : ℕ → ℕ} (ha : IsGolomb2 a) (j t : ℕ) (h : t ≤ A a (j+1)) :
    A a (B a j+t)=A a (B a j)+(j+1)*t ∧
    B a (B a j+t)=B a (B a j)+A a (B a j)*t+(j+1)*tri t := by
  induction t with
  | zero => simp [tri]
  | succ t ih =>
    obtain ⟨am,bm⟩ := ih (by omega)
    have eqn : a (B a j+t+1)=j+1 := ha.2.2 (j+1) _ (by omega)
      (by simp) (by rw [B_succ a j]; omega)
    rw [←Nat.add_assoc,A_succ,B_succ,A_succ,am,bm,eqn,tri_succ]
    constructor <;> ring

/-- A cursor stores the sums at i and at its right endpoint B(i). -/
structure Cursor where
  i : ℕ
  mass : ℕ
  endpoint : ℕ
  outerMass : ℕ
  outerEndpoint : ℕ
deriving DecidableEq, Repr, Inhabited

def Cursor.Valid (s : Cursor) (a : ℕ → ℕ) : Prop :=
  s.mass=A a s.i ∧ s.endpoint=B a s.i ∧
  s.outerMass=A a s.endpoint ∧ s.outerEndpoint=B a s.endpoint

def origin : Cursor := ⟨0,0,0,0,0⟩
theorem origin_valid (a : ℕ → ℕ) : origin.Valid a := by simp [Cursor.Valid,origin,A,B]

def advance (s : Cursor) (v : ℕ) : Cursor :=
  let t:=s.mass+v
  let j:=s.i+1
  ⟨j,t,s.endpoint+t,s.outerMass+j*t,s.outerEndpoint+s.outerMass*t+j*tri t⟩

theorem advance_valid {a : ℕ → ℕ} (ha : IsGolomb2 a) {s : Cursor} (hs : s.Valid a) :
    (advance s (a (s.i+1))).Valid a := by
  obtain ⟨m,b,p,q⟩ := hs
  have h := in_run ha s.i (A a (s.i+1)) le_rfl
  simp only [Cursor.Valid,advance,m,b,p,q,←A_succ,←B_succ]
  rw [←B_succ a s.i] at h
  exact ⟨True.intro,True.intro,h.1.symm,h.2.symm⟩

def advanceN (s : Cursor) (v : ℕ) : ℕ → Cursor
  | 0 => s
  | n+1 => advance (advanceN s v n) v

theorem advanceN_i (s : Cursor) (v n : ℕ) : (advanceN s v n).i=s.i+n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [advanceN,advance,ih,Nat.add_assoc]

theorem advanceN_valid {a : ℕ → ℕ} (ha : IsGolomb2 a) {s : Cursor} (hs : s.Valid a)
    (v n : ℕ) (h : ∀ k : ℕ, s.i < k → k ≤ s.i+n → a k=v) : (advanceN s v n).Valid a := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    have H := advance_valid ha (ih (fun k hl hu => h k hl (by omega)))
    rw [advanceN]
    simpa only [advanceN_i,h (s.i+n+1) (by omega) (by omega)] using H
end GolombSeed

namespace GolombSeed
def smallData : Array (ℕ × ℕ × ℕ) := #[
(0,0,0),
(1,1,1),
(2,3,4),
(2,5,9),
(2,7,16),
(3,10,26),
(3,13,39),
(3,16,55),
(3,19,74),
(3,22,96),
(4,26,122),
(4,30,152),
(4,34,186),
(4,38,224),
(4,42,266),
(4,46,312),
(4,50,362),
(5,55,417),
(5,60,477),
(5,65,542),
(5,70,612),
(5,75,687),
(5,80,767),
(5,85,852),
(5,90,942),
(5,95,1037),
(5,100,1137),
(6,106,1243),
(6,112,1355),
(6,118,1473),
(6,124,1597),
(6,130,1727),
(6,136,1863),
(6,142,2005),
(6,148,2153),
(6,154,2307),
(6,160,2467),
(6,166,2633),
(6,172,2805),
(6,178,2983),
(7,185,3168),
(7,192,3360),
(7,199,3559),
(7,206,3765),
(7,213,3978),
(7,220,4198),
(7,227,4425),
(7,234,4659),
(7,241,4900),
(7,248,5148),
(7,255,5403),
(7,262,5665),
(7,269,5934),
(7,276,6210),
(7,283,6493),
(7,290,6783),
(8,298,7081),
(8,306,7387),
(8,314,7701),
(8,322,8023),
(8,330,8353),
(8,338,8691),
(8,346,9037),
(8,354,9391),
(8,362,9753),
(8,370,10123),
(8,378,10501),
(8,386,10887),
(8,394,11281),
(8,402,11683),
(8,410,12093),
(8,418,12511),
(8,426,12937),
(8,434,13371),
(8,442,13813),
(9,451,14264),
(9,460,14724),
(9,469,15193),
(9,478,15671),
(9,487,16158),
(9,496,16654),
(9,505,17159),
(9,514,17673),
(9,523,18196),
(9,532,18728),
(9,541,19269),
(9,550,19819),
(9,559,20378),
(9,568,20946),
(9,577,21523),
(9,586,22109),
(9,595,22704),
(9,604,23308),
(9,613,23921),
(9,622,24543),
(9,631,25174),
(9,640,25814),
(10,650,26464),
(10,660,27124),
(10,670,27794),
(10,680,28474),
(10,690,29164),
(10,700,29864),
(10,710,30574),
(10,720,31294),
(10,730,32024),
(10,740,32764),
(10,750,33514),
(10,760,34274),
(10,770,35044),
(10,780,35824),
(10,790,36614),
(10,800,37414),
(10,810,38224),
(10,820,39044),
(10,830,39874),
(10,840,40714),
(10,850,41564),
(10,860,42424),
(10,870,43294),
(10,880,44174),
(10,890,45064),
(10,900,45964),
(11,911,46875),
(11,922,47797),
(11,933,48730),
(11,944,49674),
(11,955,50629),
(11,966,51595),
(11,977,52572),
(11,988,53560),
(11,999,54559),
(11,1010,55569),
(11,1021,56590),
(11,1032,57622),
(11,1043,58665),
(11,1054,59719),
(11,1065,60784),
(11,1076,61860),
(11,1087,62947),
(11,1098,64045),
(11,1109,65154),
(11,1120,66274),
(11,1131,67405),
(11,1142,68547),
(11,1153,69700),
(11,1164,70864),
(11,1175,72039),
(11,1186,73225),
(11,1197,74422)
]
def pointsPart0 : Array Cursor := #[
⟨0,0,0,0,0⟩,
⟨1,1,1,1,1⟩,
⟨4,7,16,50,362⟩,
⟨9,22,96,640,25814⟩,
⟨16,50,362,4210,633337⟩,
⟨26,100,1137,21285,10036087⟩,
⟨39,178,2983,83295,102980276⟩,
⟨55,290,6783,266175,748100672⟩,
⟨74,442,13813,727685,4164376615⟩,
⟨96,640,25814,1761740,18840929242⟩,
⟨122,900,45964,3982790,75844716017⟩,
⟨152,1230,78079,8423325,272494810995⟩,
⟨186,1638,127039,16761315,882260372424⟩,
⟨224,2132,198916,31591442,2603700509373⟩,
⟨266,2720,301102,56764492,7081663356024⟩,
⟨312,3410,442437,97802587,17928209143004⟩,
⟨362,4210,633337,162397937,42612930486109⟩,
⟨417,5145,891067,263148257,97147251048721⟩,
⟨477,6225,1232707,416356067,212637878698405⟩,
⟨542,7460,1678087,643934587,447681649693789⟩,
⟨612,8860,2249987,974778387,908648074507789⟩,
⟨687,10435,2974337,1446344037,1782243999391709⟩,
⟨767,12195,3880417,2106455757,3386339005080341⟩,
⟨852,14150,5001057,3015351067,6247305779464565⟩,
⟨942,16310,6372837,4247981437,11215056088334324⟩,
⟨1021,18285,7740327,5591883617,17930714253812144⟩,
⟨1024,18360,7795332,5648153782,18239842738169399⟩,
⟨1027,18435,7850562,5704819812,18553354454445149⟩,
⟨1030,18510,7906017,5761883057,18871296803387144⟩,
⟨1033,18585,7961697,5819344867,19193717528575634⟩,
⟨1036,18660,8017602,5877206592,19520664717638369⟩,
⟨1037,18685,8036287,5896582937,19630661356001224⟩
]
def pointsPart1 : Array Cursor := #[
⟨1040,18763,8092498,5954986218,19963754959939055⟩,
⟨1043,18841,8148943,6013801960,20301543405692757⟩,
⟨1046,18919,8205622,6073031567,20644077540155755⟩,
⟨1049,18997,8262535,6132676443,20991408580167752⟩,
⟨1052,19075,8319682,6192737992,21343588113828873⟩,
⟨1055,19153,8377063,6253217618,21700668101813809⟩,
⟨1058,19231,8434678,6314116725,22062700878685961⟩,
⟨1061,19309,8492527,6375436717,22429739154211584⟩,
⟨1064,19387,8550610,6437178998,22801836014673931⟩,
⟨1067,19465,8608927,6499344972,23179044924187397⟩,
⟨1070,19543,8667478,6561936043,23561419726011663⟩,
⟨1073,19621,8726263,6624953615,23949014643865840⟩,
⟨1076,19699,8785282,6688399092,24341884283242613⟩,
⟨1079,19777,8844535,6752273878,24740083632722385⟩,
⟨1082,19855,8904022,6816579377,25143668065287421⟩,
⟨1085,19933,8963743,6881316993,25552693339635992⟩,
⟨1088,20011,9023698,6946488130,25967215601496519⟩,
⟨1091,20089,9083887,7012094192,26387291384941717⟩,
⟨1094,20167,9144310,7078136583,26812977613702739⟩,
⟨1097,20245,9204967,7144616707,27244331602483320⟩,
⟨1100,20323,9265858,7211535968,27681411058273921⟩,
⟨1103,20401,9326983,7278895770,28124274081665873⟩,
⟨1106,20479,9388342,7346697517,28572979168165521⟩,
⟨1109,20557,9449935,7414942613,29027585209508368⟩,
⟨1112,20635,9511762,7483632462,29488151494973219⟩,
⟨1115,20713,9573823,7552768468,29954737712696325⟩,
⟨1118,20791,9636118,7622352035,30427403950985527⟩,
⟨1121,20869,9698647,7692384567,30906210699634400⟩,
⟨1125,20973,9782383,7786462093,31554276907475136⟩,
⟨1129,21077,9866535,7881343603,32213513334396440⟩,
⟨1133,21181,9951103,7977032425,32884066719290856⟩,
⟨1137,21285,10036087,8073531887,33566085089326384⟩
]
def pointsPart2 : Array Cursor := #[
⟨1141,21393,10121497,8170856717,34259799473679436⟩,
⟨1145,21501,10207339,8269017179,34965413047487680⟩,
⟨1149,21609,10293613,8368016729,35683082502678988⟩,
⟨1153,21717,10380319,8467858823,36412965916055728⟩,
⟨1157,21825,10467457,8568546917,37155222755266732⟩,
⟨1161,21933,10555027,8670084467,37910013884779264⟩,
⟨1165,22041,10643029,8772474929,38677501571850988⟩,
⟨1169,22149,10731463,8875721759,39457849492501936⟩,
⟨1173,22257,10820329,8979828413,40251222737486476⟩,
⟨1177,22365,10909627,9084798347,41057787818265280⟩,
⟨1181,22473,10999357,9190635017,41877712672977292⟩,
⟨1185,22581,11089519,9297341879,42711166672411696⟩,
⟨1189,22689,11180113,9404922389,43558320625979884⟩,
⟨1193,22797,11271139,9513380003,44419346787687424⟩,
⟨1197,22905,11362597,9622718177,45294418862106028⟩,
⟨1201,23013,11454487,9732940367,46183712010345520⟩,
⟨1205,23121,11546809,9844050029,47087402856025804⟩,
⟨1209,23229,11639563,9956050619,48005669491248832⟩,
⟨1213,23337,11732749,10068945593,48938691482570572⟩,
⟨1217,23445,11826367,10182738407,49886649876972976⟩,
⟨1221,23553,11920417,10297432517,50849727207835948⟩,
⟨1225,23661,12014899,10413031379,51828107500909312⟩,
⟨1229,23769,12109813,10529538449,52821976280284780⟩,
⟨1233,23877,12205159,10646957183,53831520574367920⟩,
⟨1237,23985,12300937,10765291037,54856928921850124⟩,
⟨1241,24093,12397147,10884543467,55898391377680576⟩,
⟨1243,24147,12445414,10944515228,56425202704469419⟩,
⟨1247,24259,12542282,11065164462,57491216658587383⟩,
⟨1251,24371,12639598,11186760944,58573947946292899⟩,
⟨1255,24483,12737362,11309308258,59673597875489647⟩,
⟨1259,24595,12835574,11432809988,60790369381582875⟩,
⟨1263,24707,12934234,11557269718,61924467033901927⟩
]
def pointsPart3 : Array Cursor := #[
⟨1267,24819,13033342,11682691032,63076097042122771⟩,
⟨1271,24931,13132898,11809077514,64245467262690527⟩,
⟨1275,25043,13232902,11936432748,65432787205241995⟩,
⟨1279,25155,13333354,12064760318,66638268039028183⟩,
⟨1283,25267,13434254,12194063808,67862122599336835⟩,
⟨1287,25379,13535602,12324346802,69104565393914959⟩,
⟨1291,25491,13637398,12455612884,70365812609391355⟩,
⟨1295,25603,13739642,12587865638,71646082117699143⟩,
⟨1299,25715,13842334,12721108648,72945593482498291⟩,
⟨1303,25827,13945474,12855345498,74264567965598143⟩,
⟨1307,25939,14049062,12990579772,75603228533379947⟩,
⟨1311,26051,14153098,13126815054,76961799863219383⟩,
⟨1315,26163,14257582,13264054928,78340508349909091⟩,
⟨1319,26275,14362514,13402302978,79739582112081199⟩,
⟨1323,26387,14467894,13541562788,81159250998629851⟩,
⟨1327,26499,14573722,13681837942,82599746595133735⟩,
⟨1331,26611,14679998,13823132024,84061302230278611⟩,
⟨1335,26723,14786722,13965448618,85544152982279839⟩,
⟨1339,26835,14893894,14108791308,87048535685304907⟩,
⟨1343,26947,15001514,14253163678,88574688935895959⟩,
⟨1347,27059,15109582,14398569312,90122853099392323⟩,
⟨1351,27171,15218098,14545011794,91693270316353039⟩,
⟨1355,27283,15327062,14692494708,93286184508979387⟩,
⟨1359,27399,15436484,14841035218,94901989797417701⟩,
⟨1363,27515,15546370,14990645152,96541028113378591⟩,
⟨1367,27631,15656720,15141328222,98203556014283369⟩,
⟨1371,27747,15767534,15293088140,99889831960116675⟩,
⟨1375,27863,15878812,15445928618,101600116320315949⟩,
⟨1379,27979,15990554,15599853368,103334671380660903⟩,
⟨1383,28095,16102760,15754866102,105093761350162993⟩,
⟨1387,28211,16215430,15910970532,106877652367954891⟩,
⟨1391,28327,16328564,16068170370,108686612510179957⟩
]
def pointsPart4 : Array Cursor := #[
⟨1395,28443,16442162,16226469328,110520911796881711⟩,
⟨1399,28559,16556224,16385871118,112380822198893305⟩,
⟨1403,28675,16670750,16546379452,114266617644726995⟩,
⟨1408,28820,16814560,16748576602,116660683288372933⟩,
⟨1413,28965,16959095,16952515777,119096168727706346⟩,
⟨1418,29110,17104355,17158204227,121573621984264984⟩,
⟨1423,29255,17250340,17365649202,124093595934766597⟩,
⟨1428,29400,17397050,17574857952,126656648332133935⟩,
⟨1433,29545,17544485,17785837727,129263341826519748⟩,
⟨1438,29690,17692645,17998595777,131914243986331786⟩,
⟨1443,29835,17841530,18213139352,134609927319257799⟩,
⟨1448,29980,17991140,18429475702,137350969293290537⟩,
⟨1453,30125,18141475,18647612077,140137952357752750⟩,
⟨1458,30270,18292535,18867555727,142971463964322188⟩,
⟨1463,30415,18444320,19089313902,145852096588056601⟩,
⟨1468,30560,18596830,19312893852,148780447748418739⟩,
⟨1473,30705,18750065,19538302827,151757120030301352⟩,
⟨1478,30855,18904040,19765570227,154783017587371327⟩,
⟨1483,31005,19058765,19994718252,157858963443483427⟩,
⟨1488,31155,19214240,20225754402,160985592882963277⟩,
⟨1493,31305,19370465,20458686177,164163546601667752⟩,
⟨1498,31455,19527440,20693521077,167393470729484977⟩,
⟨1503,31605,19685165,20930266602,170676016852834327⟩,
⟨1508,31755,19843640,21168930252,174011842037166427⟩,
⟨1513,31905,20002865,21409519527,177401608849463152⟩,
⟨1518,32055,20162840,21652041927,180845985380737627⟩,
⟨1523,32205,20323565,21896504952,184345645268534227⟩,
⟨1528,32355,20485040,22142916102,187901267719428577⟩,
⟨1533,32505,20647265,22391282877,191513537531527552⟩,
⟨1538,32655,20810240,22641612777,195183145116969277⟩,
⟨1543,32805,20973965,22893913302,198910786524423127⟩,
⟨1548,32955,21138440,23148191952,202697163461589727⟩
]
def pointsPart5 : Array Cursor := #[
⟨1553,33105,21303665,23404456227,206542983317700952⟩,
⟨1558,33255,21469640,23662713627,210448959186019927⟩,
⟨1563,33405,21636365,23922971652,214415809886341027⟩,
⟨1568,33555,21803840,24185237802,218444259987489877⟩,
⟨1573,33705,21972065,24449519577,222535039829823352⟩,
⟨1578,33855,22141040,24715824477,226688885547729577⟩,
⟨1583,34005,22310765,24984160002,230906539092127927⟩,
⟨1588,34155,22481240,25254533652,235188748252969027⟩,
⟨1593,34305,22652465,25526952927,239536266681734752⟩,
⟨1597,34425,22789985,25746366237,243061814307239872⟩,
⟨1602,34580,22962575,26022510547,247529197752476560⟩,
⟨1607,34735,23135940,26300761682,252064697914435623⟩,
⟨1612,34890,23310080,26581127392,256669112006408311⟩,
⟨1617,35045,23484995,26863615427,261343243504654624⟩,
⟨1622,35200,23660685,27148233537,266087902172428312⟩,
⟨1627,35355,23837150,27434989472,270903904084001875⟩,
⟨1632,35510,24014390,27723890982,275792071648691563⟩,
⟨1637,35665,24192405,28014945817,280753233634882376⟩,
⟨1642,35820,24371195,28308161727,285788225194053064⟩,
⟨1647,35975,24550760,28603546462,290897887884801127⟩,
⟨1652,36130,24731100,28901107772,296083069696867815⟩,
⟨1657,36285,24912215,29200853407,301344625075163128⟩,
⟨1662,36440,25094105,29502791117,306683414943790816⟩,
⟨1667,36595,25276770,29806928652,312100306730073379⟩,
⟨1672,36750,25460210,30113273762,317596174388577067⟩,
⟨1677,36905,25644425,30421834197,323171898425136880⟩,
⟨1682,37060,25829415,30732617707,328828365920881568⟩,
⟨1688,37246,26052426,31108503290,335723967049982091⟩,
⟨1694,37432,26276553,31487614653,342738682883897536⟩,
⟨1700,37618,26501796,31869965188,349874084090607143⟩,
⟨1706,37804,26728155,32255568287,357131755191819528⟩,
⟨1712,37990,26955630,32644437342,364513294622754571⟩
]
def pointsPart6 : Array Cursor := #[
⟨1718,38176,27184221,33036585745,372020314791925304⟩,
⟨1724,38362,27413928,33432026888,379654442140919799⟩,
⟨1727,38455,27529200,33630986422,383519683122728135⟩,
⟨1733,38647,27760602,34031428143,391348266320831155⟩,
⟨1739,38839,27993156,34435258724,399309341182062339⟩,
⟨1745,39031,28226862,34842491989,407404627839121295⟩,
⟨1751,39223,28461720,35253141762,415635861407172655⟩,
⟨1757,39415,28697730,35667221867,424004792047547067⟩,
⟨1763,39607,28934892,36084746128,432513185031442187⟩,
⟨1769,39799,29173206,36505728369,441162820803623671⟩,
⟨1775,39991,29412672,36930182414,449955495046126167⟩,
⟨1781,40183,29653290,37358122087,458893018741954307⟩,
⟨1787,40375,29895060,37789561212,467977218238783699⟩,
⟨1793,40567,30137982,38224513613,477209935312661919⟩,
⟨1799,40759,30382056,38662993114,486593027231709503⟩,
⟨1805,40951,30627282,39105013539,496128366819820939⟩,
⟨1811,41143,30873660,39550588712,505817842520365659⟩,
⟨1817,41335,31121190,39999732457,515663358459889031⟩,
⟨1823,41527,31369872,40452458598,525666834511813351⟩,
⟨1829,41719,31619706,40908780959,535830206360138835⟩,
⟨1835,41911,31870692,41368713364,546155425563144611⟩,
⟨1841,42103,32122830,41832269637,556644459617089711⟩,
⟨1847,42295,32376120,42299463602,567299292019914063⟩,
⟨1853,42487,32630562,42770309083,578121922334939483⟩,
⟨1859,42679,32886156,43244819904,589114366254570667⟩,
⟨1863,42807,33057192,43563203578,596538005824240127⟩,
⟨1869,43005,33314727,44043893233,607818920662263044⟩,
⟨1875,43203,33573450,44528352628,619276726948369145⟩,
⟨1881,43401,33833361,45016596019,630913552927803566⟩,
⟨1887,43599,34094460,45508637662,642731544028796339⟩,
⟨1893,43797,34356747,46004491813,654732862930306904⟩,
⟨1899,43995,34620222,46504172728,666919689629768621⟩
]
def pointsPart7 : Array Cursor := #[
⟨1905,44193,34884885,47007694663,679294221510833282⟩,
⟨1911,44391,35150736,47515071874,691858673411115623⟩,
⟨1917,44589,35417775,48026318617,704615277689937836⟩,
⟨1923,44787,35686002,48541449148,717566284296074081⟩,
⟨1929,44985,35955417,49060477723,730713960835494998⟩,
⟨1935,45183,36226020,49583418598,744060592639112219⟩,
⟨1941,45381,36497811,50110286029,757608482830522880⟩,
⟨1947,45579,36770790,50641094272,771359952393754133⟩,
⟨1953,45777,37044957,51175857583,785317340241007658⟩,
⟨1959,45975,37320312,51714590218,799483003280404175⟩,
⟨1965,46173,37596855,52257306433,813859316483727956⟩,
⟨1972,46404,37920990,52895529172,830901113951044193⟩,
⟨1979,46635,38246742,53539216048,848236719198636293⟩,
⟨1986,46866,38574111,54188389699,865869997565930078⟩,
⟨1993,47097,38903097,54843072763,883804848401373494⟩,
⟨2000,47328,39233700,55503287878,902045205208859195⟩,
⟨2005,47493,39470835,55978269613,915263272520975072⟩,
⟨2012,47731,39804238,56648077192,934038190289267541⟩,
⟨2019,47969,40139307,57323577248,953132310612885377⟩,
⟨2026,48207,40476042,58004793105,972549795554434253⟩,
⟨2033,48445,40814443,58691748087,992294843578671488⟩,
⟨2040,48683,41154510,59384465518,1012371689707937183⟩,
⟨2047,48921,41496243,60082968722,1032784605677585357⟩,
⟨2054,49159,41839642,60787281023,1053537900091415083⟩,
⟨2061,49397,42184707,61497425745,1074635918577101624⟩,
⟨2068,49635,42531438,62213426212,1096083043941627569⟩,
⟨2075,49873,42879835,62935305748,1117883696326713969⟩,
⟨2082,50111,43229898,63663087677,1140042333364251473⟩,
⟨2089,50349,43581627,64396795323,1162563450331731464⟩,
⟨2096,50587,43935022,65136452010,1185451580307677195⟩,
⟨2103,50825,44290083,65882081062,1208711294327074925⟩,
⟨2110,51063,44646810,66633705803,1232347201536805055⟩
]
def pointsPart8 : Array Cursor := #[
⟨2117,51301,45005203,67391349557,1256363949351073264⟩,
⟨2124,51539,45365262,68155035648,1280766223606841645⟩,
⟨2131,51777,45726987,68924787400,1305558748719259841⟩,
⟨2138,52015,46090378,69700628137,1330746287837096181⟩,
⟨2145,52253,46455435,70482581183,1356333642998168816⟩,
⟨2152,52491,46822158,71270669862,1382325655284776855⟩,
⟨2153,52525,46874683,71383756187,1386072117205431880⟩,
⟨2160,52770,47243338,72178946002,1412534593929993135⟩,
⟨2167,53015,47613708,72980427662,1439415854557680755⟩,
⟨2174,53260,47985793,73788225177,1466720982944752220⟩,
⟨2181,53505,48359593,74602362557,1494455104355711260⟩,
⟨2188,53750,48735108,75422863812,1522623385628016455⟩,
⟨2195,53995,49112338,76249752952,1551231035336789835⟩,
⟨2202,54240,49491283,77083053987,1580283303959525480⟩,
⟨2209,54485,49871943,77922790927,1609785484040798120⟩,
⟨2216,54730,50254318,78768987782,1639742910356971735⟩,
⟨2223,54975,50638408,79621668562,1670160960080908155⟩,
⟨2230,55220,51024213,80480857277,1701045052946675660⟩,
⟨2237,55465,51411733,81346577937,1732400651414257580⟩,
⟨2244,55710,51800968,82218854552,1764233260834260895⟩,
⟨2252,55990,52247908,83223800612,1801204600396942855⟩,
⟨2260,56270,52697088,84237376752,1838814574321325135⟩,
⟨2268,56550,53148508,85259618812,1877071607970728055⟩,
⟨2276,56830,53602168,86290562632,1915984201082206335⟩,
⟨2284,57110,54058068,87330244052,1955560928087675495⟩,
⟨2292,57390,54516208,88378698912,1995810438435038255⟩,
⟨2300,57670,54976588,89435963052,2036741456909310935⟩,
⟨2307,57915,55381258,90368323712,2073122064162080155⟩,
⟨2315,58203,55845874,91442285108,2115357981949601299⟩,
⟨2323,58491,56312794,92525307560,2158306913603685259⟩,
⟨2331,58779,56782018,93617427932,2201978089121846275⟩,
⟨2339,59067,57253546,94718683088,2246380818641427835⟩
]
def pointsPart9 : Array Cursor := #[
⟨2347,59355,57727378,95829109892,2291524492779341299⟩,
⟨2355,59643,58203514,96948745208,2337418582971804523⟩,
⟨2363,59931,58681954,98077625900,2384072641814080483⟩,
⟨2371,60219,59162698,99215788832,2431496303400215899⟩,
⟨2379,60507,59645746,100363270868,2479699283662779859⟩,
⟨2387,60795,60131098,101520108872,2528691380712602443⟩,
⟨2395,61083,60618754,102686339708,2578482475178513347⟩,
⟨2403,61371,61108714,103862000240,2629082530547080507⟩,
⟨2411,61659,61600978,105047127332,2680501593502348723⟩,
⟨2419,61947,62095546,106241757848,2732749794265578283⟩,
⟨2427,62235,62592418,107445928652,2785837346934983587⟩,
⟨2435,62523,63091594,108659676608,2839774549825471771⟩,
⟨2443,62811,63593074,109883038580,2894571785808381331⟩,
⟨2451,63099,64096858,111116051432,2950239522651220747⟩,
⟨2459,63387,64602946,112358752028,3006788313357407107⟩,
⟨2467,63675,65111338,113611177232,3064228796506004731⟩,
⟨2475,63971,65622070,114873452924,3122575832020787407⟩,
⟨2483,64267,66135170,116145685928,3181843619957577315⟩,
⟨2491,64563,66650638,117427914132,3242043304466353591⟩,
⟨2499,64859,67168474,118720175424,3303186120188188363⟩,
⟨2507,65155,67688678,120022507692,3365283392614121887⟩,
⟨2515,65451,68211250,121334948824,3428346538444037683⟩,
⟨2523,65747,68736190,122657536708,3492387065945537671⟩,
⟨2532,66080,69329578,124157623792,3565615383103587547⟩,
⟨2541,66413,69925963,125670654757,3640112039348648986⟩,
⟨2550,66746,70525345,127196683549,3715893839478647362⟩,
⟨2559,67079,71127724,128735764114,3792977737408393897⟩,
⟨2568,67412,71733100,130287950398,3871380836816290309⟩,
⟨2577,67745,72341473,131853296347,3951120391791033460⟩,
⟨2586,68078,72952843,133431855907,4032213807478320004⟩,
⟨2595,68411,73567210,135023683024,4114678640727551035⟩,
⟨2604,68744,74184574,136628831644,4198532600738536735⟩
]
def pointsPart10 : Array Cursor := #[
⟨2613,69077,74804935,138247355713,4283793549708201022⟩,
⟨2622,69410,75428293,139879309177,4370479503477286198⟩,
⟨2631,69743,76054648,141524745982,4458608632177057597⟩,
⟨2633,69817,76194245,141892235103,4478390710079148400⟩,
⟨2642,70159,76824308,143554343577,4568315080703183341⟩,
⟨2651,70501,77457449,145230270084,4659735474141563359⟩,
⟨2660,70843,78093668,146920070028,4752670973771627959⟩,
⟨2669,71185,78732965,148623798813,4847140826241844624⟩,
⟨2678,71527,79375340,150341511843,4943164442153942863⟩,
⟨2687,71869,80020793,152073264522,5040761396745048259⟩,
⟨2696,72211,80669324,153819112254,5139951430569816517⟩,
⟨2705,72553,81320933,155579110443,5240754450182567512⟩,
⟨2714,72895,81975620,157353314493,5343190528819419337⟩,
⟨2723,73237,82633385,159141779808,5447279907080422351⟩,
⟨2732,73579,83294228,160944561792,5553042993611693227⟩,
⟨2741,73921,83958149,162761715849,5660500365787549000⟩,
⟨2750,74263,84625148,164593297383,5769672770392641115⟩,
⟨2759,74605,85295225,166439361798,5880581124304089475⟩,
⟨2768,74947,85968380,168299964498,5993246515173616489⟩,
⟨2777,75289,86644613,170175160887,6107690202109681120⟩,
⟨2786,75631,87323924,172065006369,6223933616359612933⟩,
⟨2795,75973,88006313,173969556348,6341998361991746143⟩,
⟨2804,76315,88691780,175888866228,6461906216577553663⟩,
⟨2805,76353,88768133,176103036393,6475344035555049352⟩,
⟨2815,76743,89533808,178254969198,6611005085934074263⟩,
⟨2825,77133,90303383,180425558703,6749020382047022224⟩,
⟨2835,77523,91076858,182614882908,6889421242362402235⟩,
⟨2845,77913,91854233,184823019813,7032239264723663296⟩,
⟨2855,78303,92635508,187050047418,7177506327565994407⟩,
⟨2865,78693,93420683,189296043723,7325254591133124568⟩,
⟨2875,79083,94209758,191561086728,7475516498694122779⟩,
⟨2885,79473,95002733,193845254433,7628324777760198040⟩
]
def pointsPart11 : Array Cursor := #[
⟨2895,79863,95799608,196148624838,7783712441301499351⟩,
⟨2905,80253,96600383,198471275943,7941712788963915712⟩,
⟨2915,80643,97405058,200813285748,8102359408285876123⟩,
⟨2925,81033,98213633,203174732253,8265686175915149584⟩,
⟨2935,81423,99026108,205555693458,8431727258825645095⟩,
⟨2945,81813,99842483,207956247363,8600517115534211656⟩,
⟨2955,82203,100662758,210376471968,8772090497317438267⟩,
⟨2965,82593,101486933,212816445273,8946482449428453928⟩,
⟨2975,82983,102315008,215276245278,9123728312313727639⟩,
⟨2983,83295,102980276,217258412922,9267603756356600743⟩,
⟨2993,83695,103815426,219754261997,9450088749917187243⟩,
⟨3003,84095,104654576,222270456572,9635550691527043243⟩,
⟨3013,84495,105497726,224807076647,9824026817368733743⟩,
⟨3023,84895,106344876,227364202222,10015554676022823743⟩,
⟨3033,85295,107196026,229941913297,10210172129747878243⟩,
⟨3043,85695,108051176,232540289872,10407917355760462243⟩,
⟨3053,86095,108910326,235159411947,10608828847515140743⟩,
⟨3063,86495,109773476,237799359522,10812945415984478743⟩,
⟨3073,86895,110640626,240460212597,11020306190939041243⟩,
⟨3083,87295,111511776,243142051172,11230950622227393243⟩,
⟨3094,87735,112474661,246116407337,11466499596264979408⟩,
⟨3105,88175,113442386,249116359237,11706123310926372283⟩,
⟨3116,88615,114414951,252142013352,11949875627115438583⟩,
⟨3127,89055,115392356,255193476162,12197810882233246423⟩,
⟨3138,89495,116374601,258270854147,12449983892239518118⟩,
⟨3149,89935,117361686,261374253787,12706449953714082983⟩,
⟨3160,90375,118353611,264503781562,12967264845918330133⟩,
⟨3168,90695,119078051,266796273622,13159712008644805993⟩,
⟨3179,91146,120078402,269971392206,13428189136143643140⟩,
⟨3190,91597,121083714,273173315436,13701203165135486818⟩,
⟨3201,92048,122093987,276402152454,13978812867221818873⟩,
⟨3212,92499,123109221,279658012402,14261077524554516990⟩
]
def pointsPart12 : Array Cursor := #[
⟨3223,92950,124129416,282941004422,14548056932001668541⟩,
⟨3234,93401,125154572,286251237656,14839811399313384433⟩,
⟨3245,93852,126184689,289588821246,15136401753287612956⟩,
⟨3256,94303,127219767,292953864334,15437889339935953631⟩,
⟨3267,94754,128259806,296346476062,15744336026649471058⟩,
⟨3278,95205,129304806,299766765572,16055804204364508764⟩,
⟨3289,95656,130354767,303214842006,16372356789728503051⟩,
⟨3300,96107,131409689,306690814506,16694057227265796844⟩,
⟨3311,96558,132469572,310194792214,17020969491543453539⟩,
⟨3322,97009,133534416,313726884272,17353158089337070851⟩,
⟨3333,97460,134604221,317287199822,17690688061796594662⟩,
⟨3344,97911,135678987,320875848006,18033624986612132869⟩,
⟨3355,98362,136758714,324492937966,18382034980179769232⟩,
⟨3360,98567,137251139,326146501526,18542230447009544665⟩,
⟨3372,99071,138437219,330139445852,18931432870224473975⟩,
⟨3384,99575,139629347,334167056306,19327400651842476093⟩,
⟨3396,100079,140827523,338229478040,19730223923187688363⟩,
⟨3408,100583,142031747,342326856206,20139993620678815553⟩,
⟨3420,101087,143242019,346459335956,20556801489340647039⟩,
⟨3432,101591,144458339,350627062442,20980740086315573989⟩,
⟨3444,102095,145680707,354830180816,21411902784375106547⟩,
⟨3456,102599,146909123,359068836230,21850383775431391017⟩,
⟨3468,103103,148143587,363343173836,22296278074048727047⟩,
⟨3480,103607,149384099,367653338786,22749681520955084813⟩,
⟨3492,104111,150630659,371999476232,23210690786553622203⟩,
⟨3504,104615,151883267,376381731326,23679403374434202001⟩,
⟨3516,105119,153141923,380800249220,24155917624884909071⟩,
⟨3528,105623,154406627,385255175066,24640332718403567541⟩,
⟨3540,106127,155677379,389746654016,25132748679209257987⟩,
⟨3552,106631,156954179,394274831222,25633266378753834617⟩,
⟨3559,106925,157701772,396933273106,25929016880883881063⟩,
⟨3571,107441,158988226,401520130992,26442602027465881907⟩
]
def pointsPart13 : Array Cursor := #[
⟨3583,107957,160280872,406144578206,26964612648293026223⟩,
⟨3595,108473,161579710,410806763356,27495154698646877915⟩,
⟨3607,108989,162884740,415506835050,28034335027386527159⟩,
⟨3619,109505,164195962,420244941896,28582261380629313347⟩,
⟨3631,110021,165513376,425021232502,29139042405431548031⟩,
⟨3643,110537,166836982,429835855476,29704787653469237867⟩,
⟨3656,111096,168277876,435095126402,30327922351321464791⟩,
⟨3669,111655,169726037,440399747971,30961848861869002167⟩,
⟨3682,112214,171181465,445749909125,31606710094896341339⟩,
⟨3695,112773,172644160,451145798806,32262650227301422655⟩,
⟨3708,113332,174114122,456587605956,32929814708587801523⟩,
⟨3721,113891,175591351,462075519517,33608350266356814467⟩,
⟨3734,114450,177075847,467609728431,34298404911799745183⟩,
⟨3747,115009,178567610,473190421640,35000127945189990595⟩,
⟨3760,115568,180066640,478817788086,35713669961375226911⟩,
⟨3765,115783,180645125,480994627571,35991288371241382423⟩,
⟨3778,116355,182154308,486687273855,36721490458774706894⟩,
⟨3791,116927,183670927,492427684778,37463960159304904703⟩,
⟨3804,117499,185194982,498216053676,38218855432190608679⟩,
⟨3817,118071,186726473,504052573885,38986335600572832183⟩,
⟨3830,118643,188265400,509937438741,39766561357125555092⟩,
⟨3843,119215,189811763,515870841580,40559694769806309783⟩,
⟨3856,119787,191365562,521852975738,41365899287606767117⟩,
⟨3869,120359,192926797,527884034551,42185339746303322423⟩,
⟨3882,120931,194495468,533964211355,43018182374207681482⟩,
⟨3895,121503,196071575,540093699486,43864594797917446511⟩,
⟨3908,122075,197655118,546272692280,44724746048066702147⟩,
⟨3921,122647,199246097,552501383073,45598806565076601431⟩,
⟨3935,123263,200967775,559265005106,46555854993735947615⟩,
⟨3949,123879,202698077,566086730751,47529450701664823031⟩,
⟨3963,124495,204437003,572966801480,48519812096561641255⟩,
⟨3977,125111,206184553,579905458765,49527159514489540919⟩
]
def pointsPart14 : Array Cursor := #[
⟨3978,125155,206309708,580403325355,49599768737676743514⟩,
⟨3992,125785,208066603,587405440615,50625623849373151444⟩,
⟨4006,126415,209832318,594467427995,51669045560191197059⟩,
⟨4020,127045,211606853,601589534455,52730264379627745139⟩,
⟨4034,127675,213390208,608772006955,53809512845080587264⟩,
⟨4048,128305,215182383,616015092455,54907025530561190614⟩,
⟨4062,128935,216983378,623319037915,56023039055407446769⟩,
⟨4076,129565,218793193,630684090295,57157792092996420509⟩,
⟨4090,130195,220611828,638110496555,58311525379457098614⟩,
⟨4104,130825,222439283,645598503655,59484481722383138664⟩,
⟨4118,131455,224275558,653148358555,60676906009545617839⟩,
⟨4132,132085,226120653,660760308215,61889045217605781719⟩,
⟨4146,132715,227974568,668434599595,63121148420827793084⟩,
⟨4160,133345,229837303,676171479655,64373466799791480714⟩,
⟨4174,133975,231708858,683971195355,65646253650105088189⟩,
⟨4188,134605,233589233,691833993655,66939764391118022689⟩,
⟨4198,135055,234937758,697489036955,67876531313594330739⟩,
⟨4212,135699,236833358,705460993220,69206243185391015563⟩,
⟨4227,136389,238874363,714074047200,70654877063306471707⟩,
⟨4242,137079,240925718,722761548505,72128601772677058801⟩,
⟨4257,137769,242987423,731523807635,73627750182485406220⟩,
⟨4272,138459,245059478,740361135090,75152658121497174589⟩,
⟨4287,139149,247141883,749273841370,76703664391115755783⟩,
⟨4302,139839,249234638,758262236975,78281110778236972927⟩,
⟨4317,140529,251337743,767326632405,79885342068103780396⟩,
⟨4332,141219,253451198,776467338160,81516706057160963815⟩,
⟨4347,141909,255575003,785684664740,83175553565909840059⟩,
⟨4362,142599,257709158,794978922645,84862238451762957253⟩,
⟨4377,143289,259853663,804350422375,86577117621898794772⟩,
⟨4392,143979,262008518,813799474430,88320551046116463241⟩,
⟨4407,144669,264173723,823326389310,90092901769690404535⟩,
⟨4422,145359,266349278,832931477515,91894535926225091779⟩
]
def pointsPart15 : Array Cursor := #[
⟨4425,145497,266785631,834861903279,92258409207423122116⟩,
⟨4440,146202,268973726,844561741574,94095772494271346937⟩,
⟨4455,146907,271172396,854341438894,95963430211237150133⟩,
⟨4470,147612,273381641,864201312489,97861765132724659204⟩,
⟨4485,148317,275601461,874141679609,99791163275935842900⟩,
⟨4501,149069,277980925,884833817073,101883865197266925412⟩,
⟨4517,149821,280372421,895618284265,104012829646056473588⟩,
⟨4533,150573,282775949,906495466209,106178537408221820932⟩,
⟨4549,151325,285191509,917465747929,108381473539411649428⟩,
⟨4565,152077,287619101,928529514449,110622127383536424612⟩,
⟨4581,152829,290058725,939687150793,112900992591298830644⟩,
⟨4597,153581,292510381,950939041985,115218567138724205380⟩,
⟨4613,154333,294974069,962285573049,117575353345690975444⟩,
⟨4629,155085,297449789,973727129009,119971857894461091300⟩,
⟨4645,155837,299937541,985264094889,122408591848210462324⟩,
⟨4659,156495,302124194,995437508664,124574139855160228777⟩,
⟨4675,157263,304634642,1007155041024,127087833721311152185⟩,
⟨4691,158031,307157378,1018970291400,129643514933088797641⟩,
⟨4707,158799,309692402,1030883653008,132241720876848332377⟩,
⟨4723,159567,312239714,1042895519064,134882993550113458153⟩,
⟨4739,160335,314799314,1055006282784,137567879580903764089⟩,
⟨4755,161103,317371202,1067216337384,140296930247062079497⟩,
⟨4771,161871,319955378,1079526076080,143070701495581826713⟩,
⟨4788,162687,322714529,1092714837444,146067461098941532849⟩,
⟨4805,163503,325487552,1106017048359,149116017294703085317⟩,
⟨4822,164319,328274447,1119433180473,152217054394293996358⟩,
⟨4839,165135,331075214,1132963705434,155371262761248498229⟩,
⟨4856,165951,333889853,1146609094890,158579338837378347427⟩,
⟨4873,166767,336718364,1160369820489,161841985168943628913⟩,
⟨4890,167583,339560747,1174246353879,165159910432823560336⟩,
⟨4900,168063,341239217,1182463307724,167137741345547619625⟩,
⟨4917,168896,344103785,1196525492028,170545117362068919133⟩
]
def pointsPart16 : Array Cursor := #[
⟨4934,169729,346982514,1210706131074,174009989411335857499⟩,
⟨4951,170562,349875404,1225005706336,177533100812368165696⟩,
⟨4968,171395,352782455,1239424699288,181115201326395082228⟩,
⟨4985,172228,355703667,1253963591404,184757047184127966386⟩,
⟨5002,173061,358639040,1268622864158,188459401113032911504⟩,
⟨5019,173894,361588574,1283402999024,192223032364603358215⟩,
⟨5036,174727,364552269,1298304477476,196048716741632707707⟩,
⟨5053,175560,367530125,1313327780988,199937236625486934979⟩,
⟨5071,176442,370698584,1329368128416,204123858440511969238⟩,
⟨5089,177324,373882919,1345546166124,208382754890632213912⟩,
⟨5107,178206,377083130,1361862465648,212714879026643111677⟩,
⟨5125,179088,380299217,1378317598524,217121192308972818985⟩,
⟨5143,179970,383531180,1394912136288,221602664643977028208⟩,
⟨5148,180215,384431765,1399546547188,222860988108602044711⟩,
⟨5166,181115,387684185,1416320927563,227440164144743270971⟩,
⟨5184,182015,390952805,1433237694598,232097210328652616761⟩,
⟨5202,182915,394237625,1450297431493,236833141128535538881⟩,
⟨5220,183815,397538645,1467500721448,241648979871915794131⟩,
⟨5238,184715,400855865,1484848147663,246545758783426799311⟩,
⟨5256,185615,404189285,1502340293338,251524519022602991221⟩,
⟨5274,186515,407538905,1519977741673,256586310721671186661⟩,
⟨5292,187415,410904725,1537761075868,261732193023341942431⟩,
⟨5310,188315,414286745,1555690879123,266963234118600915331⟩,
⟨5328,189215,417684965,1573767734638,272280511284500222161⟩,
⟨5347,190165,421289550,1593009037868,277987948805093138031⟩,
⟨5366,191115,424912185,1612415522063,283793969693863923471⟩,
⟨5385,192065,428552870,1631987873123,289699874162781574456⟩,
⟨5403,192965,432018590,1650683723888,295388266514530463911⟩,
⟨5422,193934,435694615,1670582076283,301492773244475168513⟩,
⟨5441,194903,439389051,1690650281705,307701680617566575605⟩,
⟨5460,195872,443101898,1710889039772,314016356394119622335⟩,
⟨5479,196841,446833156,1731299050102,320438180345717746083⟩
]
def pointsPart17 : Array Cursor := #[
⟨5498,197810,450582825,1751881012313,326968544306735552453⟩,
⟨5517,198779,454350905,1772635626023,333608852225861483265⟩,
⟨5536,199748,458137396,1793563590850,340360520217620484547⟩,
⟨5555,200717,461942298,1814665606412,347224976613896674527⟩,
⟨5574,201686,465765611,1835942372327,354203662015456011625⟩,
⟨5593,202655,469607335,1857394588213,361298029343468962445⟩,
⟨5612,203624,473467470,1879022953688,368509543891033169767⟩,
⟨5632,204644,477550660,1901980723378,376228794386693836899⟩,
⟨5652,205664,481654250,1925135263868,384081223849770092031⟩,
⟨5665,206327,484332523,1940291620057,389257550360770780373⟩,
⟨5685,207367,488469983,1963773808867,397333979187694518621⟩,
⟨5705,208407,492628243,1987457213277,405549073408145175269⟩,
⟨5725,209447,496807303,2011342665287,413904656695577910317⟩,
⟨5745,210487,501007163,2035430996897,422402568799543243765⟩,
⟨5765,211527,505227823,2059723040107,431044665614909455613⟩,
⟨5785,212567,509469283,2084219626917,439832819251084985861⟩,
⟨5805,213607,513731543,2108921589327,448768918101240834509⟩,
⟨5825,214647,518014603,2133829759337,457854866911532961557⟩,
⟨5845,215687,522318463,2158944968947,467092586850324687005⟩,
⟨5865,216727,526643123,2184268050157,476484015577409090853⟩,
⟨5885,217767,530988583,2209799834967,486031107313231413101⟩,
⟨5906,218859,535573702,2236833736631,496225242657002733812⟩,
⟨5927,219951,540181753,2264099614438,506595470809873018973⟩,
⟨5934,220315,541722866,2273239957097,510091745956837300942⟩,
⟨5955,221428,546361724,2300818008717,520700911091400796631⟩,
⟨5976,222541,551023955,2328632919673,531492657968574598737⟩,
⟨5997,223654,555709559,2356685671631,542469393415067049757⟩,
⟨6018,224767,560418536,2384977246257,553633545522985607981⟩,
⟨6039,225880,565150886,2413508625217,564987563741614765164⟩,
⟨6060,226993,569906609,2442280790177,576533918969193964198⟩,
⟨6081,228106,574685705,2471294722803,588275103644695516784⟩,
⟨6102,229219,579488174,2500551404761,600213631839602521104⟩
]
def pointsPart18 : Array Cursor := #[
⟨6123,230332,584314016,2530051817717,612352039349686779493⟩,
⟨6144,231445,589163231,2559796943337,624692883786786716111⟩,
⟨6165,232558,594035819,2589787763287,637238744670585294615⟩,
⟨6187,233724,599165504,2621471309621,650604755293140377173⟩,
⟨6209,234890,604320841,2653426712947,664201645157920663952⟩,
⟨6210,234943,604555784,2654885708977,664825220581322207133⟩,
⟨6232,236131,609738192,2687128108166,678667419031794719253⟩,
⟨6254,237319,614946736,2719647700447,692748084263153660699⟩,
⟨6276,238507,620181416,2752445635804,707070362919343129279⟩,
⟨6298,239695,625442232,2785523064221,721637429473401380017⟩,
⟨6320,240883,630729184,2818881135682,736452486347684752449⟩,
⟨6342,242071,636042272,2852521000171,751518764034091597919⟩,
⟨6364,243259,641381496,2886443807672,766839521214286206875⟩,
⟨6386,244447,646746856,2920650708169,782418044879922736165⟩,
⟨6408,245635,652138352,2955142851646,798257650452869136333⟩,
⟨6430,246823,657555984,2989921388087,814361681905431078915⟩,
⟨6452,248011,662999752,3024987467476,830733511880575883735⟩,
⟨6475,249253,668718909,3061956152972,848139542433609828567⟩,
⟨6493,250225,673214697,3091109116421,861970950724296147384⟩,
⟨6516,251490,678985052,3128645331356,879915982632793881019⟩,
⟨6539,252755,684784502,3166504196616,898170120774225075799⟩,
⟨6562,254020,690613047,3204687050571,916737443247523231984⟩,
⟨6585,255285,696470687,3243195231591,935622064212254926984⟩,
⟨6608,256550,702357422,3282030078046,954828134044379315959⟩,
⟨6631,257815,708273252,3321192928306,974359839492007632419⟩,
⟨6654,259080,714218177,3360685120741,994221403831162688824⟩,
⟨6677,260345,720192197,3400507993721,1014417087021538377184⟩,
⟨6700,261610,726195312,3440662885616,1034951185862259169659⟩,
⟨6723,262875,732227522,3481151134796,1055828034147639619159⟩,
⟨6747,264195,738553022,3523756603296,1077982726232723071159⟩,
⟨6771,265515,744910202,3566728024756,1100520389101039323319⟩,
⟨6783,266175,748100672,3588351443046,1111934412198262657459⟩
]
def pointsPart19 : Array Cursor := #[
⟨6807,267519,754505672,3631876684946,1135057110894418234299⟩,
⟨6831,268863,760942928,3675775616638,1158577642495967696387⟩,
⟨6855,270207,767412440,3720049786410,1182501249551828147851⟩,
⟨6879,271551,773914208,3764700742550,1206833220913652224851⟩,
⟨6903,272895,780448232,3809730033346,1231578891935594406491⟩,
⟨6927,274239,787014512,3855139207086,1256743644674077325731⟩,
⟨6951,275583,793613048,3900929812058,1282332908087558080299⟩,
⟨6975,276927,800243840,3947103396550,1308352158236294543603⟩,
⟨6999,278271,806906888,3993661508850,1334806918482111675643⟩,
⟨7023,279615,813602192,4040605697246,1361702759688167833923⟩,
⟨7048,281015,820610767,4089918103746,1390194350467363450513⟩,
⟨7073,282415,827654342,4139652859621,1419177047448653827103⟩,
⟨7081,282863,829915678,4155657467513,1428556286037789923287⟩,
⟨7106,284288,837005778,4205954711013,1458198514755956882347⟩,
⟨7131,285713,844131503,4256682821388,1488349623082747103907⟩,
⟨7156,287138,851292853,4307843579888,1519016302007686275467⟩,
⟨7181,288563,858489828,4359438767763,1550205301483994615777⟩,
⟨7206,289988,865722428,4411470166263,1581923430682414999837⟩,
⟨7231,291413,872990653,4463939556638,1614177558245041083897⟩,
⟨7256,292838,880294503,4516848720138,1646974612539145430457⟩,
⟨7281,294263,887633978,4570199438013,1680321581911007633267⟩,
⟨7307,295745,895304823,4626154500228,1715593357449731667707⟩,
⟨7333,297227,903014200,4682591077919,1751475543423378653797⟩,
⟨7359,298709,910762109,4739511174750,1787976209000387512633⟩,
⟨7385,300191,918548550,4796916794385,1825103494727679420703⟩,
⟨7387,300305,919149103,4801352779148,1827985629478411407139⟩,
⟨7413,301813,926977391,4859286109317,1865798628667545332506⟩,
⟨7439,303321,934844887,4917714153186,1904258750012700439207⟩,
⟨7465,304829,942751591,4976638949571,1943374475418927347386⟩,
⟨7491,306337,950697503,5036062537288,1983154361301640292771⟩,
⟨7517,307845,958682623,5095986955153,2023607038906368717586⟩,
⟨7543,309353,966706951,5156414241982,2064741214628508861463⟩
]
def pointsPart20 : Array Cursor := #[
⟨7569,310861,974770487,5217346436591,2106565670333075352354⟩,
⟨7596,312427,983185658,5281158773288,2150738869542527455623⟩,
⟨7623,313993,991643111,5345520085622,2195676027354188417175⟩,
⟨7650,315559,1000142846,5410432656821,2241387239049106217595⟩,
⟨7677,317125,1008684863,5475898770113,2287882689191874048690⟩,
⟨7701,318517,1016313263,5534557418613,2329878655033437816250⟩,
⟨7728,320110,1024935524,5601078258870,2377885666629830678395⟩,
⟨7755,321703,1033600796,5668164891336,2426711026515055470943⟩,
⟨7782,323296,1042309079,5735819638605,2476365418463387396218⟩,
⟨7809,324889,1051060373,5804044823271,2526859619730516332878⟩,
⟨7836,326482,1059854678,5872842767928,2578204501453135198051⟩,
⟨7863,328075,1068691994,5942215795170,2630411029048528309471⟩,
⟨7891,329727,1077902048,6014768103348,2685473065103529447319⟩,
⟨7919,331379,1087158358,6087943969846,2741486092872170116759⟩,
⟨7947,333031,1096460924,6161745985000,2798462665887739730207⟩,
⟨7975,334683,1105809746,6236176739146,2856415448609786707055⟩,
⟨8003,336335,1115204824,6311238822620,2915357216903392801735⟩,
⟨8023,337515,1121943914,6365242559570,2958071115886399665087⟩,
⟨8051,339195,1131418694,6441396213440,3018740949182050663947⟩,
⟨8079,340875,1140940514,6518194562270,3080440183258732370487⟩,
⟨8107,342555,1150509374,6595640240300,3143182194567491889027⟩,
⟨8135,344235,1160125274,6673735881770,3206980476055189469487⟩,
⟨8164,345975,1170134189,6755308660820,3274185316965400623987⟩,
⟨8193,347715,1180193564,6837584410745,3342553077123534032937⟩,
⟨8222,349455,1190303399,6920566058225,3412099146027753186702⟩,
⟨8251,351195,1200463694,7004256529940,3482839049549405212947⟩,
⟨8280,352935,1210674449,7088658752570,3554788450523741967837⟩,
⟨8309,354675,1220935664,7173775652795,3627963149340641127237⟩,
⟨8338,356415,1231247339,7259610157295,3702379084535327277912⟩,
⟨8353,357315,1236600764,7304289859145,3741362422115702185737⟩,
⟨8382,359084,1246989434,7391222373535,3817695575185296531555⟩,
⟨8411,360853,1257429405,7478886933852,3895317067110883600395⟩
]
def pointsPart21 : Array Cursor := #[
⟨8441,362683,1268283360,7570347922757,3976988631922421146373⟩,
⟨8471,364513,1279192215,7662598792162,4060075338259582873201⟩,
⟨8501,366343,1290155970,7755642836067,4144595950001924103879⟩,
⟨8531,368173,1301174625,7849483348472,4230569397689028981407⟩,
⟨8561,370003,1312248180,7944123623377,4318014779243872868785⟩,
⟨8591,371833,1323376635,8039566954782,4406951360696184749013⟩,
⟨8621,373663,1334559990,8135816636687,4497398576905809625091⟩,
⟨8651,375493,1345798245,8232875963092,4589376032286070920019⟩,
⟨8681,377323,1357091400,8330748227997,4682903501527132876797⟩,
⟨8691,377933,1360867985,8363553538632,4714427214595559107023⟩,
⟨8722,379855,1372614660,8465831991617,4813271519695219762625⟩,
⟨8753,381777,1384420917,8568995219043,4913829934036877694900⟩,
⟨8784,383699,1396286756,8673046914994,5016125218736185561689⟩,
⟨8815,385621,1408212177,8777990773554,5120180337442346530515⟩,
⟨8846,387543,1420197180,8883830488807,5226018457218517930135⟩,
⟨8877,389465,1432241765,8990569754837,5333662949422214902092⟩,
⟨8908,391387,1444345932,9098212265728,5443137390585714052267⟩,
⟨8939,393309,1456509681,9206761715564,5554465563296457102431⟩,
⟨8970,395231,1468733012,9316221798429,5667671457077454541797⟩,
⟨9002,397215,1481413140,9430171937837,5786524364849082298517⟩,
⟨9034,399199,1494156756,9545100407869,5907430724398551550789⟩,
⟨9037,399385,1495354725,9555925255877,5918871942391732327916⟩,
⟨9069,401401,1508168309,9671933210485,6042060394842791155532⟩,
⟨9101,403417,1521046405,9788937323557,6167369432569934912172⟩,
⟨9133,405433,1533989013,9906941723861,6294827007232519561228⟩,
⟨9165,407449,1546996133,10025950540165,6424461317385339004780⟩,
⟨9197,409465,1560067765,10145967901237,6556300809544045408460⟩,
⟨9229,411481,1573203909,10266997935845,6690374179250569526316⟩,
⟨9261,413497,1586404565,10389044772757,6826710372138541025676⟩,
⟨9294,415576,1600085309,10515974904085,6969707969234625498572⟩,
⟨9327,417655,1613834660,10643995299742,7115175378644852334427⟩,
⟨9360,419734,1627652618,10773110487790,7263145188245156655903⟩
]
def pointsPart22 : Array Cursor := #[
⟨9391,421687,1640695620,10895401830782,7404455974041755599323⟩,
⟨9424,423799,1654647195,11026658439870,7557379073332120382461⟩,
⟨9457,425911,1668668466,11159033450869,7712914332417596147891⟩,
⟨9490,428023,1682759433,11292531463715,7871095917114080710830⟩,
⟨9523,430135,1696920096,11427157078344,8031958292700929880415⟩,
⟨9557,432311,1711582766,11567046490919,8200535893573699254151⟩,
⟨9591,434487,1726319420,11708142794082,8372034484503998461843⟩,
⟨9625,436663,1741130058,11850451018745,8546492765983145457291⟩,
⟨9659,438839,1756014680,11993976195820,8723949781815771907447⟩,
⟨9693,441015,1770973286,12138723356219,8904444920608651166047⟩,
⟨9727,443191,1786005876,12284697530854,9088017917259526247243⟩,
⟨9753,444855,1797551306,12397155885369,9230498934376757030923⟩,
⟨9787,447065,1812715051,12545313468604,9419608905997899170083⟩,
⟨9821,449275,1827953936,12694723329299,9611923257755173388733⟩,
⟨9856,451550,1843719511,12849841053774,9813284906289997960933⟩,
⟨9891,453825,1859564711,13006296790624,10018132012364405739383⟩,
⟨9926,456100,1875489536,13164096113599,10226510736971719932833⟩,
⟨9961,458375,1891493986,13323244596449,10438467650593487781283⟩,
⟨9996,460650,1907578061,13483747812924,10654049734974719930983⟩,
⟨10031,462925,1923741761,13645611336774,10873304384899129809433⟩,
⟨10066,465200,1939985086,13808840741749,11096279409964373000383⟩,
⟨10101,467475,1956308036,13973441601599,11323023036357286618833⟩,
⟨10123,468905,1966608931,14077609459844,11467498308091032650923⟩,
⟨10159,471281,1983533467,14249249898098,11707206925006462384687⟩,
⟨10195,473657,2000543539,14422370162288,11951059218528151165579⟩,
⟨10231,476033,2017639147,14596976411006,12199110029230229172415⟩,
⟨10267,478409,2034820291,14773074802844,12451414684023828346315⟩,
⟨10303,480785,2052086971,14950671496394,12708028998264207691951⟩,
⟨10339,483161,2069439187,15129772650248,12969009277857878578795⟩,
⟨10375,485537,2086876939,15310384422998,13234412321369730042367⟩,
⟨10412,487979,2104888206,15497593810584,13511856682791825354047⟩,
⟨10449,490421,2122989827,15686412097623,13794096201419775518486⟩
]
def pointsPart23 : Array Cursor := #[
⟨10486,492863,2141181802,15876845970311,14081194182683971735553⟩,
⟨10501,493853,2148582667,15954510666101,14198983901177577427342⟩,
⟨10538,496332,2166902329,16147233792947,14493029421283631826922⟩,
⟨10575,498811,2185313714,16341603066998,14792110618775348167647⟩,
⟨10612,501290,2203816822,16537625275756,15096293520511633669771⟩,
⟨10649,503769,2222411653,16735307206723,15405644733466383477274⟩,
⟨10687,506315,2241604522,16940066635806,15728807087227877311951⟩,
⟨10725,508861,2260894139,17146591226373,16057565197351483487182⟩,
⟨10763,511407,2280280504,17354888331272,16391993146021609043887⟩,
⟨10801,513953,2299763617,17564965303351,16732165672073619248362⟩,
⟨10839,516499,2319343478,17776829495458,17078158173839330945495⟩,
⟨10877,519045,2339020087,17990488260441,17430046711992505911982⟩,
⟨10887,519715,2344214222,18047013440106,17523638514210749039431⟩,
⟨10925,522299,2364013780,18262957630159,17883097962867389342401⟩,
⟨10964,524951,2384436481,18486484428524,18258358041880928233651⟩,
⟨11003,527603,2404962610,18711943765380,18640126541451903997963⟩,
⟨11042,530255,2425592167,18939343708111,19028489849875061052028⟩,
⟨11081,532907,2446325152,19168692324101,19423535123593458503749⟩,
⟨11120,535559,2467161565,19399997680734,19825350290536043721649⟩,
⟨11159,538211,2488101406,19633267845394,20234024053455225904279⟩,
⟨11198,540863,2509144675,19868510885465,20649645893264449649626⟩,
⟨11237,543515,2530291372,20105734868331,21072306072375768524521⟩,
⟨11277,546235,2552087732,20351107753471,21513210443009886555617⟩,
⟨11281,546507,2554273352,20375760454601,21557717170375883968029⟩,
⟨11321,549267,2576190212,20623454215661,22007002594359020451633⟩,
⟨11361,552027,2598217472,20873276752721,22464030619258154148837⟩,
⟨11401,554787,2620355132,21125236897781,22928903394670609027641⟩,
⟨11441,557547,2642603192,21379343482841,23401723973201765376045⟩,
⟨11481,560307,2664961652,21635605339901,23882596314365271002049⟩,
⟨11522,563136,2687993648,21900519753953,24383956432637926685301⟩,
⟨11563,565965,2711141633,22167717340868,24894000048736788246675⟩,
⟨11604,568794,2734405607,22437207611744,25412842108015954025691⟩
]
def pointsPart24 : Array Cursor := #[
⟨11645,571623,2757785570,22709000077679,25940598574322227429647⟩,
⟨11683,574245,2779558373,22962969253568,26437800469752009528567⟩,
⟨11724,577115,2803162688,23239234558128,26983084253615094680067⟩,
⟨11765,579985,2826884673,23517849673753,27537667757627119664872⟩,
⟨11807,582925,2851307253,23805706844858,28115547343818874520027⟩,
⟨11849,585865,2875853313,24096050347503,28703444939455016028192⟩,
⟨11891,588805,2900522853,24388890554008,29301493405243634215927⟩,
⟨11933,591745,2925315873,24684237836693,29909826782011773104192⟩,
⟨11975,594685,2950232373,24982102567878,30528580295828527002747⟩,
⟨12017,597625,2975272353,25282495119883,31157890363128136804552⟩,
⟨12059,600565,3000435813,25585425865028,31797894595833086280167⟩,
⟨12093,602945,3020896673,25832521669893,32323921123817428250592⟩,
⟨12136,605998,3046890474,26147437039170,32999497055444836172919⟩,
⟨12179,609051,3073015554,26465066231972,33686747539712906639735⟩,
⟨12222,612104,3099271913,26785420538293,34385827019657568502080⟩,
⟨12265,615157,3125659551,27108511248127,35096891307258349604080⟩,
⟨12308,618210,3152178468,27434349651468,35820097589366933272251⟩,
⟨12351,621263,3178828664,27762947038310,36555604433635714804803⟩,
⟨12395,624387,3206234526,28102053975512,37321115935473903657143⟩,
⟨12439,627511,3233777844,28444073630522,38099847142586627867411⟩,
⟨12483,630635,3261458618,28789018099468,38891972473470728775831⟩,
⟨12511,632623,3279145224,29010056587670,39403106475186526942019⟩,
⟨12555,635791,3307051916,29359825622692,40217558783761020687615⟩,
⟨12599,638959,3335098000,29712575755042,41045930666854484865611⟩,
⟨12643,642127,3363283476,30068319251216,41888404246391996222695⟩,
⟨12688,645367,3392253711,30435256794206,42764802509042351042293⟩,
⟨12733,648607,3421369746,30805351261571,43656341175549819029491⟩,
⟨12778,651847,3450631581,31178615775311,44563220274409231099414⟩,
⟨12823,655087,3480039216,31555063457426,45485641603710907662187⟩,
⟨12868,658327,3509592651,31934707429916,46423808738793409022935⟩,
⟨12913,661567,3539291886,32317560814781,47377927039896285781783⟩,
⟨12937,663295,3555191094,32523066110585,47893383842475702674559⟩
]
def pointsPart25 : Array Cursor := #[
⟨12983,666653,3585781577,32919534657354,48894340640359813014085⟩,
⟨13029,670011,3616526528,33319419454383,49912593718038997037101⟩,
⟨13075,673369,3647425947,33722734712728,50948371866143608126511⟩,
⟨13121,676727,3678479834,34129494643445,52001905903009292422243⟩,
⟨13167,680085,3709688189,34539713457590,53073428683457602414081⟩,
⟨13214,683516,3741734528,34962437346643,54187069406154988816105⟩,
⟨13261,686947,3773942124,35388802133795,55319987494982241312969⟩,
⟨13308,690378,3806310977,35818822977204,56472437968249870432015⟩,
⟨13355,693809,3838841087,36252515035028,57644678102392386716203⟩,
⟨13371,694977,3849951959,36400995197820,58048299864781589881843⟩,
⟨13418,698455,3882699350,36839647140217,59247515642574477104447⟩,
⟨13465,701933,3915610207,37282035519963,60467215451797961303026⟩,
⟨13513,705485,3949390015,37737708921667,61734287171434595746114⟩,
⟨13561,709037,3983340319,38197311843755,63023291082794920850962⟩,
⟨13609,712589,4017461119,38660860653843,64334517594215790281314⟩,
⟨13657,716141,4051752415,39128371719547,65668259689389264528946⟩,
⟨13705,719693,4086214207,39599861408483,67024812938525063143810⟩,
⟨13753,723245,4120846495,40075346088267,68404475509513016964178⟩,
⟨13802,726871,4156376150,40564874400057,69837029963826229441663⟩,
⟨13813,727685,4164376615,40675344828917,70162009670959753052194⟩,
⟨13862,731360,4200125055,41170032476637,71624926735029819526434⟩,
⟨13911,735035,4236053570,41668972499442,73113062682911035341679⟩,
⟨13960,738710,4272162160,42172182544682,74626750307720402209379⟩,
⟨14009,742385,4308450825,42679680259707,76166325344979794249734⟩,
⟨14059,746135,4345665700,43201973203832,77764357076163798339359⟩,
⟨14109,749885,4383068075,43728767735457,79390059335678753785234⟩,
⟨14159,753635,4420657950,44260082604582,81043798393650026212359⟩,
⟨14209,757385,4458435325,44795936561207,82725943765945168745734⟩,
⟨14259,761135,4496400200,45336348355332,84436868228236422010359⟩,
⟨14264,761510,4500207000,45390640937682,84609557973887200726259⟩,
⟨14314,765310,4538379400,45936106238832,86352632467172548585364⟩,
⟨14365,769186,4577510986,46497254021872,88161157955174532535836⟩
]
def pointsPart26 : Array Cursor := #[
⟨14416,773062,4616840248,47063242271114,90000984019910593648903⟩,
⟨14467,776938,4656367186,47634091149510,91872525196088377123037⟩,
⟨14518,780814,4696091800,48209820820012,93776199695891601846222⟩,
⟨14569,784690,4736014090,48790451445572,95712429424922987194162⟩,
⟨14621,788642,4776922698,49387533923824,97720584534870867061916⟩,
⟨14673,792594,4818036810,49989753769532,99763481681192926581590⟩,
⟨14724,796470,4858559880,50585403215262,101801281768553544864725⟩,
⟨14776,800474,4900082426,51197882431936,103914424880596071476747⟩,
⟨14828,804478,4941813180,51815602819922,106063832543260481908537⟩,
⟨14880,808482,4983752142,52438586032852,108249981156920422292511⟩,
⟨14933,812563,5026711875,53078987727637,110516476406802872194629⟩,
⟨14986,816644,5069887901,53724902031551,112822151937225101519951⟩,
⟨15039,820725,5113280220,54376351871652,115167525671243283717671⟩,
⟨15092,824806,5156888832,55033360174998,117553120116185511110861⟩,
⟨15145,828887,5200713737,55695949868647,119979462383487643520447⟩,
⟨15193,832583,5240590865,56300866671167,122212511720191124946983⟩,
⟨15247,836795,5285666177,56986936480628,124765744117085256391103⟩,
⟨15301,841007,5330968937,57678914511413,127363074648923888082065⟩,
⟨15355,845219,5376499145,58376825327906,130005086311223315119757⟩,
⟨15409,849431,5422256801,59080693494491,132692367263328516649475⟩,
⟨15464,853721,5469095626,59803745517096,135476560928807469152427⟩,
⟨15519,858011,5516170401,60533029012476,138308964068320640844279⟩,
⟨15574,862301,5563481126,61268569935131,141190214789381260629156⟩,
⟨15629,866591,5611027801,62010394239561,144120956853686683894933⟩,
⟨15671,869867,5647495057,62581125510888,146392707625185654477243⟩,
⟨15726,874212,5695459402,63334118857983,149412418195577254732116⟩,
⟨15782,878636,5744541358,64107381689555,152539946018607981723684⟩,
⟨15838,883060,5793871058,64887310067175,155721569389652665761492⟩,
⟨15894,887484,5843448502,65673931738171,158958004250498304792420⟩,
⟨15950,891908,5893273690,66467274449871,162249972889806202250196⟩,
⟨16006,896332,5943346622,67267365949603,165598203970608903167524⟩,
⟨16063,900835,5994568133,68088704097300,169064762727977912327427⟩
]
def pointsPart27 : Array Cursor := #[
⟨16120,905338,6046046315,68917092220856,172591154803727204221523⟩,
⟨16158,908340,6080507698,69473282072775,174975712891942895180244⟩,
⟨16215,912900,6132415318,70313511951955,178603699990540398924334⟩,
⟨16272,917460,6184582858,71160922705955,182293873682557743026834⟩,
⟨16330,922100,6237932418,72030601858655,186113462346209816738784⟩,
⟨16388,926740,6291551098,72907777954475,189999150758602189454294⟩,
⟨16446,931380,6345438898,73792482211335,193951813867623429342324⟩,
⟨16504,936020,6399595818,74684745847155,197972334377162547887034⟩,
⟨16562,940660,6454021858,75584600079855,202061602780714466409384⟩,
⟨16621,945380,6509662398,76507789288335,206292838901376681675324⟩,
⟨16654,948020,6540904818,77027600911655,208691244792604267105284⟩,
⟨16713,952799,6596981368,77963183457765,213036903571299587395250⟩,
⟨16772,957578,6653339879,78906795393348,217457367173883657125314⟩,
⟨16831,962357,6709980351,79858469989802,221953621189793666393312⟩,
⟨16891,967217,6767870001,80834577780872,226604836585338351900538⟩,
⟨16951,972077,6826051251,81819093260342,231336516614397394723164⟩,
⟨17011,976937,6884524101,82812051420212,236149725638410075957190⟩,
⟨17071,981797,6943288551,83813487252482,241045537445452624218616⟩,
⟨17131,986657,7002344601,84823435749152,246025035291052884443442⟩,
⟨17159,988925,7030003883,85297668116670,248377747301471672284132⟩,
⟨17220,993927,7090483370,86337312048820,253567926489188345570356⟩,
⟨17281,998929,7151267979,87385908889299,258847756742515045924645⟩,
⟨17342,1003931,7212357710,88443495862991,264218423296497122816500⟩,
⟨17403,1008933,7273752563,89510110194780,269681121883821288904660⟩,
⟨17465,1014017,7336466555,90603498916455,275328923289395131919989⟩,
⟨17527,1019101,7399495755,91706290942406,281074322873284274210004⟩,
⟨17589,1024185,7462840163,92818525358425,286918609772879205387169⟩,
⟨17651,1029269,7526499779,93940241250304,292863084524227359015148⟩,
⟨17673,1031073,7549164443,94340555950815,294996744087721706673973⟩,
⟨17736,1036302,7614289370,95493594512406,301178189422854369094918⟩,
⟨17799,1041531,7679743724,96656589203334,307466700009748519052842⟩,
⟨17862,1046760,7745527505,97829581531401,313863695128253250579313⟩
]
def pointsPart28 : Array Cursor := #[
⟨17925,1051989,7811640713,99012613004409,320370606662395748288593⟩,
⟨17989,1057301,7879140649,100224744917849,327094836823292075011153⟩,
⟨18053,1062613,7946980553,101447323560505,333935519167106117064785⟩,
⟨18117,1067925,8015160425,102680392448281,340894195156398845348945⟩,
⟨18181,1073237,8083680265,103923995097081,347972419912285946890321⟩,
⟨18196,1074482,8099788780,104216992899656,349648840703148856361902⟩,
⟨18260,1079858,8168730348,105473696106504,356877017808527758105550⟩,
⟨18325,1085318,8239101298,106760993816774,364344569368266806818199⟩,
⟨18390,1090778,8309827148,108059380892994,371941219079739810922173⟩,
⟨18455,1096238,8380907898,109368903472164,379668674481288371808472⟩,
⟨18520,1101698,8452343548,110689607691284,387528658238489633833096⟩,
⟨18586,1107242,8525241340,112042118887166,395646954556386343453871⟩,
⟨18652,1112786,8598505036,113406254286848,403905515580209888212338⟩,
⟨18718,1118330,8672134636,114782062189658,412306193003950003428337⟩,
⟨18728,1119170,8683322556,114991539216708,413591537236113018041648⟩,
⟨18794,1124780,8757375711,116380889520203,422158436246476223861648⟩,
⟨18861,1130475,8832929601,117803420291053,431005172174085090953018⟩,
⟨18928,1136170,8908865056,119238222843208,440005072500109482608148⟩,
⟨18995,1141865,8985182076,120685348306378,449160165978126242957018⟩,
⟨19062,1147560,9061880661,122144847810273,458472499359999287211158⟩,
⟨19130,1153340,9140114151,123638835878803,468086722365602789883368⟩,
⟨19198,1159120,9218740681,125145676239733,477867218794710925469298⟩,
⟨19266,1164900,9297760251,126665422346503,487816185785732120122868⟩,
⟨19269,1165155,9301255461,126732768052953,488259025727584058076398⟩,
⟨19337,1171003,9380687757,128266091631731,498386562433421214986896⟩,
⟨19406,1176937,9461694654,129835359594235,508840523547510656436981⟩,
⟨19475,1182871,9543110997,131418177072318,519475639217389203962144⟩,
⟨19544,1188805,9624936786,133014600569528,530294311061431185698038⟩,
⟨19613,1194739,9707172021,134624686589413,541298962022681072743410⟩,
⟨19683,1200759,9791017461,136272126174918,552655652253666625749032⟩,
⟨19753,1206779,9875284301,137933744317123,564208841948990897016704⟩,
⟨19819,1212455,9955121861,139513452257978,575284160502367652088428⟩
]
def pointsPart29 : Array Cursor := #[
⟨19889,1218545,10040209906,141202835333673,587226918334110193446941⟩,
⟨19960,1224722,10126948973,142931113837988,599549630655927157319380⟩,
⟨20031,1230899,10214126607,144674320401792,612085966340748186699340⟩,
⟨20102,1237076,10301742808,146432517301599,624838758533166110931937⟩,
⟨20173,1243253,10389797576,148205766813923,637810865543349185090985⟩,
⟨20245,1249517,10479540428,150019427686943,651192606977342847115209⟩,
⟨20317,1255781,10569734288,151848697164059,664805883873776542739913⟩,
⟨20378,1261088,10646501446,153410756940213,676522804297660773318957⟩,
⟨20450,1267424,10737531046,155269083446037,690572255789126731391805⟩,
⟨20523,1273848,10830290686,157169453042973,705063046540255729367385⟩,
⟨20596,1280272,10923519278,159086235746749,719805029966411150532505⟩,
⟨20669,1286696,11017216822,161019500024357,734801537201518425637845⟩,
⟨20742,1293120,11111383318,162969314342789,750055928965839149477733⟩,
⟨20816,1299632,11207318398,164962800308749,765785969048943363776913⟩,
⟨20890,1306144,11303735366,166973434522037,781788054399586936898861⟩,
⟨20946,1311072,11377019878,168506437873749,794080768712644997353245⟩,
⟨21020,1317658,11474286181,170547428347612,810569968425805744884313⟩,
⟨21095,1324333,11573364181,172633815999962,827570762748755869288583⟩,
⟨21170,1331008,11672942806,174738214210437,844866115352418074327853⟩,
⟨21245,1337683,11773022056,176860698072787,862459930486645035127123⟩,
⟨21320,1344358,11873601931,179001342680762,880356147060207111967643⟩,
⟨21396,1351122,11976033553,181189131734424,898803527883702328647765⟩,
⟨21472,1357886,12078979239,183395724296166,917569679831659529074551⟩,
⟨21523,1362425,12148349439,184887045839216,930343584098747673323481⟩,
⟨21599,1369265,12252157079,187125297560826,949652377573216717566101⟩,
⟨21676,1376195,12357860754,189412517103896,969553021284679636053261⟩,
⟨21753,1383125,12464098039,191719463171091,989798162282868578537756⟩,
⟨21830,1390055,12570868934,194046217938351,1010392362662476733296831⟩,
⟨21907,1396985,12678173439,196392863581616,1031340224980632323256281⟩,
⟨21985,1404005,12787415559,198790349326751,1052925473407973942951956⟩,
⟨22063,1411025,12897205239,201208415692466,1074883263278555971640181⟩,
⟨22109,1415165,12962209679,202644136986201,1088009351603613429969676⟩
]
def pointsPart30 : Array Cursor := #[
⟨22187,1422263,13072872920,205095165377584,1110570148358056072587793⟩,
⟨22266,1429452,13185519257,207598959248363,1133814305555851422138640⟩,
⟨22345,1436641,13298733525,210124320448651,1157460338857788511439648⟩,
⟨22424,1443830,13412515724,212671338711546,1181513563555882579683925⟩,
⟨22504,1451110,13528316964,215272759549586,1206291702786410921956293⟩,
⟨22584,1458390,13644700604,217896574403626,1231498524411859562407861⟩,
⟨22664,1465670,13761666644,220542876457666,1257139696394026743854629⟩,
⟨22704,1469310,13820368064,221874489304686,1270124948717140640731213⟩,
⟨22785,1476762,13939687706,224588418635736,1296760749803188401942832⟩,
⟨22866,1484214,14059610960,227325790905300,1323858164012264131255858⟩,
⟨22947,1491666,14180137826,230086703898522,1351423313207289083494867⟩,
⟨23028,1499118,14301268304,232871255400546,1379462373635799183951163⟩,
⟨23110,1506662,14424509056,235714362155336,1408336691808172199241712⟩,
⟨23192,1514206,14548368416,238581896354902,1437709602508933046495945⟩,
⟨23274,1521750,14672846384,241473959450956,1467587685373972771740326⟩,
⟨23308,1524878,14724640624,242680325292986,1480125879390858023047135⟩,
⟨23391,1532597,14851529696,245643189554892,1511107226861939868837725⟩,
⟨23474,1540316,14979059445,248631598593915,1542624484223189525684361⟩,
⟨23557,1548035,15107229871,251645658762437,1574684745213434577665451⟩,
⟨23641,1555847,15237596821,254722258191767,1607691446718779113368325⟩,
⟨23725,1563659,15368619979,257825349747065,1641269129676782487318071⟩,
⟨23809,1571471,15500299345,260955043671275,1675425344968790668962945⟩,
⟨23894,1579376,15634214295,264149187817485,1710584871413500763362979⟩,
⟨23921,1581887,15676892601,265169540909667,1721880080659472313586697⟩,
⟨24006,1589877,15811696566,268399987936907,1757843596005811440628058⟩,
⟨24091,1597867,15947179681,271658226179522,1794427850571154375083919⟩,
⟨24177,1605951,16084947897,274983198170339,1832082621479654994488969⟩,
⟨24263,1614035,16223411337,278336856900624,1870389783222916597148285⟩,
⟨24349,1622119,16362570001,281719321948905,1909357979266909787821307⟩,
⟨24435,1630203,16502423889,285130712893710,1948995929756957306912243⟩,
⟨24522,1638381,16644611382,288611325692449,1989785254250580984610646⟩,
⟨24543,1640355,16679039097,289455940896924,1999736019733972632898193⟩
]
def pointsPart31 : Array Cursor := #[
⟨24630,1648620,16822113642,292973719947299,2041401300705562956222298⟩,
⟨24717,1656885,16965907242,296521688446159,2083783984300166653516578⟩,
⟨24805,1665245,17112085142,300141277911299,2127393297338853033727298⟩,
⟨24893,1673605,17258998722,303792012311799,2171756139955509779802818⟩,
⟨24981,1681965,17406647982,307474021127339,2216882468859509608335778⟩,
⟨25070,1690420,17556723342,311229812666999,2263308402135000678036298⟩,
⟨25159,1698875,17707551197,315017859825624,2310536030006747359432793⟩,
⟨25174,1700300,17733045722,315659480562899,2318575438808949995721818⟩,
⟨25263,1708844,17884756902,319485490450359,2366754564640279321901192⟩,
⟨25353,1717484,18038945982,323387790612819,2416316406239283919816166⟩,
⟨25443,1726124,18193912662,327323717666079,2466735527191561780714940⟩,
⟨25533,1734764,18349656942,331293411578139,2518023270589031087941514⟩,
⟨25624,1743500,18507922322,335341687760999,2570775709326549390598388⟩,
⟨25715,1752236,18666982678,339424773127359,2624439814235054271003276⟩,
⟨25806,1760972,18826838010,343542812362851,2679027625540210688870946⟩,
⟨25814,1761740,18840929242,343906514110419,2683871129383874985535962⟩,
⟨25906,1770664,19003424288,348108723541153,2740095450912025147920232⟩,
⟨25998,1779588,19166740342,352347189726239,2797293094330103875455006⟩,
⟨26090,1788512,19330877404,356622063731149,2855476952964841326034620⟩,
⟨26183,1797533,19497633007,360980561427894,2915308866721008687701190⟩,
⟨26276,1806554,19665227563,365376573132908,2976175399799224959704580⟩,
⟨26369,1815575,19833661072,369810254891449,3038090228568182648801424⟩,
⟨26463,1824693,20004758227,374330049599634,3101750143791459431900082⟩,
⟨26464,1824790,20006583017,374378340842194,3102433261583380749179422⟩,
⟨26558,1834002,20178550847,378937472749574,3167206072841547550577180⟩,
⟨26652,1843214,20351384605,383535808080378,3233096400127358632486758⟩,
⟨26747,1852524,20526936815,388223059088498,3300838143535929435150926⟩,
⟨26842,1861834,20703373475,392950686394318,3369751740387246867138844⟩,
⟨26937,1871144,20880694585,397718858043338,3439852692126984645237762⟩,
⟨27033,1880552,21060780697,402578579043274,3511913659654077106099170⟩,
⟨27124,1889470,21232321157,407223729313034,3581370366777699783160646⟩,
⟨27220,1898974,21414171221,412165057475354,3655873053912818682884614⟩
]
def pointsPart32 : Array Cursor := #[
⟨27317,1908577,21598842246,417200859184831,3732452705240787429792949⟩,
⟨27414,1918180,21784444762,422280065166439,3810357312663030436064365⟩,
⟨27511,1927783,21970978769,427402856129432,3889604411431163178212066⟩,
⟨27609,1937485,22160381752,432622904806429,3971049840786860732810517⟩,
⟨27707,1947187,22350735531,437887812566926,4053902047261100599527878⟩,
⟨27794,1955800,22520519772,442599500470849,4128648273374904206448733⟩,
⟨27893,1965700,22714638972,448004563560649,4215089636744317223124433⟩,
⟨27992,1975600,22909738272,453456231385549,4303026507789373770117583⟩,
⟨28091,1985500,23105817672,458954698005349,4392478684430255365928083⟩,
⟨28191,1995500,23304872672,464556412620349,4484393106338515916780583⟩,
⟨28291,2005500,23504927672,470206274235349,4577894747517875640133083⟩,
⟨28392,2015600,23707998272,475961709765549,4673963850577431551447583⟩,
⟨28474,2023800,23873617772,480670856412849,4753182166817813027201733⟩,
⟨28575,2034001,24078541823,486516323638474,4852281770913144761982517⟩,
⟨28677,2044303,24286540478,492470606066807,4954095385533332033464943⟩,
⟨28779,2054605,24495589937,498476292380664,5057673470617345397470491⟩,
⟨28881,2064907,24705690200,504533596944061,5163039416218245603804241⟩,
⟨28984,2075310,24918916577,510702884906054,5271276624424733135401589⟩,
⟨29087,2085713,25133214463,516925247520202,5381385498474600562268469⟩,
⟨29164,2093490,25294117667,521611718081744,5464937294997493486934447⟩,
⟨29268,2104098,25512397547,527989101756224,5579490252607535426879039⟩,
⟨29372,2114706,25731780659,534421533852080,5696027311263102597577103⟩,
⟨29476,2125314,25952267003,540909243841568,5814574765864693795402655⟩,
⟨29581,2136024,26175992603,547515646922888,5936328583813870336768907⟩,
⟨29686,2146734,26400842753,554178866106908,6060186229733431471894409⟩,
⟨29792,2157546,26628974999,560963415159560,6187385726670919374881951⟩,
⟨29864,2164890,26784586367,565605072021944,6275039013129965630011727⟩,
⟨29970,2175808,27014648820,572487975681549,6405954784786929936678896⟩,
⟨30077,2186829,27248055410,579495785653743,6540394599799964904353828⟩,
⟨30184,2197850,27482641247,586564102022424,6677164676529539470142735⟩,
⟨30291,2208871,27718406331,593693177146450,6816295909224969544058319⟩,
⟨30399,2219995,27957570657,600950749012684,6959153499182131355243631⟩
]
def pointsPart33 : Array Cursor := #[
⟨30507,2231119,28197936375,608270737217398,7104480674629275731995335⟩,
⟨30574,2238020,28347655982,612843326315759,7195892908350900216635276⟩,
⟨30683,2249356,28592223642,620334200396539,7346690036132867133825102⟩,
⟨30792,2260692,28838026926,627889712962771,7500098255910827626731174⟩,
⟨30901,2272028,29085065834,635510133380487,7656152160826308265690220⟩,
⟨31011,2283468,29335623834,643266543641867,7816355448722135008455286⟩,
⟨31121,2294908,29587440234,651089609366847,7979324920886986124368952⟩,
⟨31232,2306452,29842821486,659051642512291,8146617074260410173535918⟩,
⟨31294,2312900,29986024622,663528675819599,8241315792935208642173948⟩,
⟨31405,2324555,30243409202,671597694368399,8413135650225529568104668⟩,
⟨31517,2336315,30504423802,679809617498439,8589503533886001841350788⟩,
⟨31629,2348075,30766755522,688092360351999,8768924930961917955263148⟩,
⟨31741,2359835,31030404362,696446217963959,8951440277306115034203988⟩,
⟨31854,2371700,31297742022,704947033500999,9138762200653387653290148⟩,
⟨31967,2383565,31566420427,713520842707314,9329317364202313769298788⟩,
⟨32024,2389550,31702457197,717873476820174,9426678406240493720929548⟩,
⟨32138,2401634,31975560727,726635060803834,9623927888107812783415842⟩,
⟨32252,2413718,32250041833,735472130338022,9824587571896954027555908⟩,
⟨32367,2425908,32528326423,744463518874302,10030508472486726809088312⟩,
⟨32482,2438098,32808012863,753532365124682,10239992290862548140141266⟩,
⟨32598,2450394,33091551547,762758869458274,10454955124389300992569218⟩,
⟨32714,2462690,33376516567,772064843420794,10673639874489531166736802⟩,
⟨32764,2467990,33499786217,776100631230694,10769060719303881554392132⟩,
⟨32881,2480509,33789279668,785602689052873,10995111344069926560675007⟩,
⟨32998,2493028,34080237842,795186865584439,11225082339881408649787111⟩,
⟨33115,2505547,34372660739,804853503570574,11459025726247103181332260⟩,
⟨33233,2518173,34669066532,814686632199769,11699045401513115783293855⟩,
⟨33351,2530799,34966962193,824604338142928,11943213362544677046126600⟩,
⟨33470,2543532,35268891254,834692105024939,12193707367103039032826927⟩,
⟨33514,2548240,35380912592,838443980447069,12287420792591823868880807⟩,
⟨33633,2561092,35684924272,848650883756749,12543868148126705801777695⟩,
⟨33753,2574052,35993039392,859032376103389,12806948715116659979623223⟩
]
def pointsPart34 : Array Cursor := #[
⟨33873,2587012,36302709712,869503429019629,13074585874184579493318351⟩,
⟨33993,2599972,36613935232,880064415753469,13346839986777484479567079⟩,
⟨34114,2613040,36929328992,890804850799469,13626099542054235873321247⟩,
⟨34235,2626108,37246303980,901637486957329,13910178223276493532068037⟩,
⟨34274,2630320,37348806432,905148708984109,14002778196815632611348031⟩,
⟨34396,2643618,37670523299,916195034963832,14295755646141966992175177⟩,
⟨34518,2656916,37993862522,927336512733199,14593797612417220989412173⟩,
⟨34641,2670323,38321494424,938666040806117,14899477495111178411657079⟩,
⟨34764,2683730,38650775387,950093094966864,15210442597376918325730065⟩,
⟨34888,2697246,38984402657,961712182402894,15529356635015276940393735⟩,
⟨35012,2710762,39319705911,973431216099196,15853785412576516975483141⟩,
⟨35044,2714250,39406507847,976471758011724,15938413069087950151207413⟩,
⟨35169,2728000,39746655347,988413334196724,16272587239911894653797413⟩,
⟨35294,2741750,40088521597,1000457983819224,16612550012186487792168663⟩,
⟨35420,2755610,40434862207,1012703740272924,16961168582554817712355653⟩,
⟨35546,2769470,40782949177,1025055102608544,17315825961019731754316943⟩,
⟨35672,2783330,41132782507,1037512510908804,17676602124376699217741493⟩,
⟨35799,2797300,41487159497,1050176545799124,18046515277365857724539013⟩,
⟨35824,2800050,41557127747,1052682248911124,18120081942115847226487013⟩,
⟨35951,2814147,41913636305,1065476646986996,18497651483878869276298733⟩,
⟨36079,2828355,42274763537,1078482844208564,18884771171189135630824301⟩,
⟨36207,2842563,42637709393,1091600997152372,19278581234863736596773101⟩,
⟨36336,2856882,43005330755,1104935379050516,19682326629296908693404389⟩,
⟨36465,2871201,43374799268,1118384422247909,20093048492398184670994586⟩,
⟨36595,2885631,43749000563,1132054202975954,20514105499480148153617589⟩,
⟨36614,2887740,43803848642,1134061916971019,20576251552716198710572142⟩,
⟨36744,2902300,44180208522,1147866629693599,21005663195304917114209464⟩,
⟨36875,2916972,44561378174,1161897505564679,21445867605139797845080424⟩,
⟨37006,2931644,44944469858,1176049316444283,21893689995693493903439462⟩,
⟨37138,2946428,45332430002,1190431990347859,22352738554432187824677362⟩,
⟨37270,2961212,45722341634,1204938479125739,22819728286694154785302622⟩,
⟨37403,2976108,46117180862,1219680613338279,23298393924262981200283448⟩
]
def pointsPart35 : Array Cursor := #[
⟨37414,2977340,46149925442,1220905555343819,23338351907812511797443662⟩,
⟨37547,2992369,46546918605,1235785278238968,23825994893416566402378776⟩,
⟨37681,3007511,46948918136,1250906312253985,24325817515513041579824420⟩,
⟨37815,3022653,47352946695,1266157806969614,24834298587288386138450194⟩,
⟨37950,3037908,47762042190,1281655594773959,25355446196988643926404098⟩,
⟨38085,3053163,48173197110,1297286905689779,25885616744040437496894502⟩,
⟨38221,3068531,48589479986,1313169578085175,26428958946556807963982066⟩,
⟨38224,3068870,48598686257,1313521469381834,26441049961346276944799786⟩,
⟨38360,3084374,49017114601,1329544160639994,26994014764524934185770538⟩,
⟨38497,3099992,49440751481,1345824126728066,27560705052771941027496102⟩,
⟨38634,3115610,49866528027,1362244649427654,28137219068136017562685432⟩,
⟨38771,3131228,50294444239,1378806315007242,28723687050526343022599762⟩,
⟨38909,3146960,50727647077,1395632154801954,29324632201995613912945722⟩,
⟨39044,3162350,51153533197,1412231941473474,29922545334329722391931378⟩,
⟨39183,3178335,51594218797,1429468943767724,30548691414746826180891678⟩,
⟨39322,3194320,52037126312,1446854418189869,31185661758898001620074473⟩,
⟨39462,3210420,52485466162,1464515672026319,31838301028699870490883873⟩,
⟨39602,3226520,52936060012,1482328799696769,32502213658025516583816273⟩,
⟨39743,3242735,53392150597,1500423308338324,33182413790873626394425278⟩,
⟨39874,3257800,53817943172,1517373706499449,33824889592702892358862753⟩,
⟨40016,3274272,54281728520,1535899871795061,34532918822053171900948107⟩,
⟨40158,3290744,54747852892,1554585660234689,35253191565038311669821069⟩,
⟨40301,3307332,55219623620,1573565024888081,35991073875923753450995613⟩,
⟨40444,3323920,55693766432,1592707620902909,36741703904982106125354455⟩,
⟨40588,3340624,56173621952,1612149715942109,37510635383941501494088487⟩,
⟨40714,3355240,56595468692,1629298438028969,38194330683861353451231977⟩,
⟨40859,3372205,57083216937,1649192255420464,38993866850396007924250455⟩,
⟨41004,3389170,57573425107,1669257485957584,39807229534352818649978083⟩,
⟨41150,3406252,58069499454,1689635010288379,40640356741274408753246719⟩,
⟨41296,3423334,58568067773,1710187771728578,41487875681821576498145053⟩,
⟨41443,3440533,59072570597,1731059084527124,42355931942603308683452099⟩,
⟨41564,3454690,59489738667,1748373245375944,43081684222819513577826667⟩
]
def pointsPart36 : Array Cursor := #[
⟨41712,3472154,60002333855,1769716971987648,43983359040536947678897467⟩,
⟨41860,3489618,60517513715,1791244567083704,44900623600889801847392187⟩,
⟨42009,3507200,61038785447,1813104129691824,45840042771097977150398955⟩,
⟨42159,3524900,61566201797,1835300216259424,46802153345900812773068715⟩,
⟨42309,3542600,62096273147,1857687547877024,47780923338711702807600975⟩,
⟨42424,3556170,62504459207,1874981181635184,48542733413099328670773291⟩,
⟨42575,3574139,63042806521,1897860976621284,49558279487422643394762507⟩,
⟨42727,3592227,63587459381,1921091272903496,50598277362529886948176595⟩,
⟨42879,3610315,64134861617,1944522039336044,51656296252469681901729659⟩,
⟨43032,3628522,64688641751,1968310254287936,52739716738521294031730123⟩,
⟨43185,3646729,65245207556,1992303285091469,53841883820616188970587828⟩,
⟨43294,3659700,65643414422,2009521762818599,54638659485718787798259968⟩,
⟨43448,3678180,66208440422,2034027824498699,55781010713372881022046218⟩,
⟨43603,3696780,66780009122,2058905960972099,56950702915284246622501418⟩,
⟨43758,3715380,67354460822,2083998622916999,58140647943623759675184368⟩,
⟨43914,3734100,67935529622,2109470683330799,59358990643299168744219668⟩,
⟨44070,3752820,68519518742,2135161862654999,60598395822563742188925848⟩,
⟨44174,3765300,68910467222,2152411498211399,61436504642235648952514768⟩,
⟨44331,3784297,69503120085,2178638204377576,62719904550102147498295986⟩,
⟨44489,3803415,70102558892,2205259621286069,64033839060486540822346742⟩,
⟨44647,3822533,70705018343,2232110375098182,65370502027711200527739020⟩,
⟨44806,3841772,71314340210,2259363554773651,66738873748822206970398596⟩,
⟨44966,3861132,71930582210,2287024542606371,68139706332603685100642612⟩,
⟨45064,3872990,72309560117,2304084432068294,69009669594819048597723512⟩,
⟨45224,3892510,72930809877,2332130483499654,70449788150826237470990456⟩,
⟨45385,3912152,73559094989,2360594982925534,71923967627556322411089908⟩,
⟨45547,3931916,74194474379,2389483503183190,73433013163219212073106288⟩,
⟨45709,3951680,74833055537,2418621046773214,74968190143988994289370480⟩,
⟨45872,3971566,75478810029,2448190834743990,76539567297093889284124568⟩,
⟨45964,3982790,75844716017,2464992696769694,77438447907917423009813072⟩,
⟨46128,4002962,76499557767,2495145912621564,79062494971257235853380668⟩,
⟨46292,4023134,77157707725,2525559396466218,80714677545781255240465024⟩
]
def pointsPart37 : Array Cursor := #[
⟨46457,4043429,77823209320,2556422078976933,82405704845091886097458475⟩,
⟨46622,4063724,78492059590,2587550416585323,84125972390396393148612051⟩,
⟨46788,4084142,79168342677,2619136603190034,85886563249241060400886912⟩,
⟨46875,4094843,79524133875,2635799023323534,86821392252597549376940208⟩,
⟨47042,4115551,80209712128,2667993140631553,88639467994798771535296831⟩,
⟨47210,4136383,80902885000,2700660000978989,90500163626692190859829619⟩,
⟨47378,4157215,81599557648,2733608834524953,92393110061806294810316007⟩,
⟨47547,4178171,82303908243,2767039476690718,94330295530642594313664144⟩,
⟨47716,4199127,83011800402,2800757845883486,96300988507373519729350758⟩,
⟨47797,4209171,83352341493,2817021072257093,97257530005605795893172294⟩,
⟨47967,4230421,84069717438,2851370877118868,99290706730974644580089064⟩,
⟨48138,4251796,84794957679,2886220898503391,101371265457192811279615440⟩,
⟨48309,4273171,85523853045,2921371200717125,103487821370988363339672390⟩,
⟨48481,4294671,86260698207,2957031243757571,105653549789877760389674196⟩,
⟨48654,4316296,87005557665,2993207631846465,107869587643507923292106170⟩,
⟨48730,4325796,87333961911,3009198460166695,108855194784005158185121640⟩,
⟨48904,4347720,88088568765,3046036535574265,111139847442733429141959725⟩,
⟨49078,4369644,88846990395,3083192804172835,113464109155836599723896190⟩,
⟨49253,4391694,89613618495,3120884897609035,115842210735633982422225470⟩,
⟨49428,4413744,90384105345,3158901545546485,118261448516180709303567875⟩,
⟨49604,4435920,91162886865,3197464137923365,120736549685479621723887995⟩,
⟨49674,4444740,91473714375,3212893463706775,121732806867784442427289472⟩,
⟨49851,4467219,92262433986,3252142576394144,124282348047773596015117607⟩,
⟨50029,4489825,93059622205,3291954614330605,126890777213603745093371544⟩,
⟨50207,4512431,93860834292,3332110221998406,129544408097783615252842715⟩,
⟨50386,4535164,94670605411,3372839340667859,132259135571926142934023416⟩,
⟨50565,4557897,95484445737,3413918805660145,135020794423566281536785968⟩,
⟨50629,4566025,95776415305,3428691738650705,136019710991345526986278384⟩,
⟨50809,4589065,96600384925,3470483127998375,138862056054397816010481946⟩,
⟨50990,4612233,97433113978,3512869100044715,141769665739211805610017583⟩,
⟨51172,4635529,98274671968,3555857208813684,144744026550408305323403435⟩,
⟨51354,4658825,99120469830,3599215831815105,147769888441040649119009099⟩
]
def pointsPart38 : Array Cursor := #[
⟨51537,4682249,99975189813,3643187821429099,150864990864269026828044806⟩,
⟨51595,4689673,100246979263,3657203054183100,151857075117780101119947755⟩,
⟨51779,4713409,101112074675,3701917740256040,155040234460653139266781991⟩,
⟨51963,4737145,101981537511,3747018148718804,158278509331164924566259971⟩,
⟨52148,4761010,102860128781,3792754163932904,161590686496918560805631867⟩,
⟨52334,4785004,103747920080,3839133782252315,164978436137405865670890469⟩,
⟨52520,4808998,104640174263,3885912507604250,168424776230976279987136185⟩,
⟨52572,4815706,104890419921,3899062042583324,169398853999129856210317567⟩,
⟨52759,4840016,105793242083,3946610145406556,172940464661299350137189195⟩,
⟨52947,4864456,106705474671,3994824902478324,176562669547488545538382067⟩,
⟨53136,4889026,107627191005,4043714653403052,180267282772399287527628083⟩,
⟨53325,4913596,108553551069,4093025799106536,184036044960236631554005901⟩,
⟨53515,4938296,109489493159,4143024367829156,187890264094152991322913971⟩,
⟨53560,4944146,109711851029,4154928964459916,188812821523002784088668331⟩,
⟨53751,4969167,110658584931,4205726994769468,192770465477028601936830795⟩,
⟨53942,4994188,111610097844,4256963186659619,196796630560060347572575990⟩,
⟨54134,5019340,112571409108,4308911082664131,200913851485150876377739190⟩,
⟨54327,5044623,113542594179,4361579498727964,205124161821243557972979531⟩,
⟨54521,5070037,114523728906,4414977345382233,209429638610883225424243862⟩,
⟨54559,5075015,114716487383,4425490489695656,210281676051238390501076795⟩,
⟨54753,5100623,115703537073,4479439251390231,214676464371257820226437763⟩,
⟨54948,5126363,116700681078,4534133678769966,219170363319887603015201001⟩,
⟨55144,5152235,117707996618,4589582956465316,223765577521800493568916719⟩,
⟨55340,5178107,118720383070,4645509797862666,228440302175544371056794149⟩,
⟨55537,5204111,119743044545,4702205211472127,233220059016550555796041123⟩,
⟨55569,5208335,119909645793,4711460494262991,234004223170026667208250339⟩,
⟨55767,5234669,120943516356,4769014603730340,238904997597405038030343855⟩,
⟨55966,5261136,121987862187,4827359159611917,243915945977397342225346857⟩,
⟨56165,5287603,123037474951,4886206836179441,249013669134838607395744805⟩,
⟨56365,5314203,124097668851,4945859264724341,254225598654129417365499585⟩,
⟨56566,5340936,125168523687,5006326243895017,259554252437267502019139997⟩,
⟨56590,5344128,125296746051,5013580873069541,260196640493245077444059025⟩
]
def pointsPart39 : Array Cursor := #[
⟨56792,5371196,126379007309,5074935979215415,265655826247032766560210730⟩,
⟨56994,5398264,127466736303,5136820780773521,271209618284902903395858735⟩,
⟨57197,5425466,128565358499,5199547807088005,276887479845864947111312353⟩,
⟨57401,5452802,129674955503,5263127255417673,282692135367523328092513171⟩,
⟨57606,5480272,130795609323,5327569428882893,288626366261594384352887829⟩,
⟨57622,5482416,130883311899,5332622368993405,289093829392045227606051533⟩,
⟨57827,5510091,132010057704,5397663867504880,295138960206082964680302848⟩,
⟨58033,5537901,133148014785,5463586388528863,301318756295439476576643701⟩,
⟨58240,5565846,134297266572,5530400539451962,307636163074202454822312320⟩,
⟨58448,5593926,135457896900,5598117036859378,314094187228091754056714336⟩,
⟨58656,5622006,136624367868,5666416929448618,320664039563896353858573248⟩,
⟨58665,5623221,136674971997,5669385418267987,320950858764162142577231645⟩,
⟨58874,5651645,137853209706,5738630551889277,327671511886653054884957954⟩,
⟨59084,5680205,139043068236,5808807918015032,334541396192956199647762640⟩,
⟨59295,5708901,140244633267,5879928658662082,341563759371059755917130358⟩,
⟨59506,5737597,141452253154,5951662594031929,348707766174927918398654706⟩,
⟨59718,5766429,142671694326,6024356638880827,356009765369237659508682146⟩,
⟨59719,5766565,142677460891,6024701012376062,356044506206305191786487906⟩,
⟨59932,5795746,143908861603,6098370901695808,363508658985105300778918740⟩,
⟨60146,5825064,145152302932,6173026609253121,371138012827687584497343968⟩,
⟨60360,5854382,146402018313,6248326446847022,378899562959992844911793486⟩,
⟨60575,5883837,147663891583,6324629513198042,386832272956977117978327262⟩,
⟨60784,5912470,148896619981,6399431576612802,394674902212597077177560162⟩,
⟨61001,5942416,150182890085,6477756539563778,402956643343312512753480442⟩,
⟨61218,5972362,151475658471,6556757733140342,411381917111568191056283556⟩,
⟨61436,6002446,152780927585,6636806743869338,419992462268953849474821986⟩,
⟨61655,6032668,154098787679,6717915882001922,428792258581449656367743406⟩,
⟨61860,6060958,155338398489,6794471865477482,437167283291637583233726418⟩,
⟨62080,6091538,156675188339,6877313524213692,446305402500759228108117710⟩,
⟨62301,6122257,158024828046,6961249092258059,455643905752566709181734069⟩,
⟨62523,6153115,159387409767,7046291350651206,465187080687552268257239762⟩,
⟨62746,6184112,160763026076,7132453206616989,474939301649790847087492661⟩
]
def pointsPart40 : Array Cursor := #[
⟨62947,6212051,162008854427,7210749875053586,483873860174669086067076242⟩,
⟨63171,6243411,163403881851,7298719738021314,493994377857221944234328306⟩,
⟨63396,6274911,164812208826,7387844435195214,504336082917186606523391456⟩,
⟨63622,6306551,166233929852,7478137361363711,514903684296534694346099567⟩,
⟨63849,6338331,167669139849,7569612042195823,525701985520480885248850224⟩,
⟨64045,6365771,168914155565,7649227772537033,535175807577803649726974732⟩,
⟨64273,6397919,170369232299,7742584907514563,546373901613372112143283902⟩,
⟨64502,6430208,171838068985,7837160505155661,557815911252658701198533576⟩,
⟨64732,6462638,173320762490,7932968595674546,569507003113345418574279564⟩,
⟨64963,6495209,174817410104,8030023344979598,581452446895281074076503816⟩,
⟨65154,6522140,176060580399,8110902843072243,591485382282634924162840230⟩,
⟨65386,6555084,177577554855,8209916672064667,603864470946202979934266250⟩,
⟨65619,6588170,179108760489,8310215384389633,616512285062646824794929441⟩,
⟨65853,6621398,180654296559,8411813667871783,629434488016242203932803660⟩,
⟨66088,6654768,182214262749,8514726350961013,642636855432813147726279579⟩,
⟨66274,6681180,183454519119,8596808454055763,653248176612105567014397078⟩,
⟨66510,6714928,185035276737,8701759060841733,666920548659972145838027206⟩,
⟨66747,6748819,186630747702,8808063854401192,680888705418594827652428045⟩,
⟨66985,6782853,188241033687,8915738202866183,695158849018238649902835246⟩,
⟨67224,6817030,189866236794,9024797620043938,709737303694004053051624133⟩,
⟨67405,6842913,191102474577,9108015037067173,720945514702541703413827334⟩,
⟨67645,6877473,192748938177,9219193480774093,736033001343877429448683358⟩,
⟨67886,6912177,194410608354,9331798389956035,751445760864588383705274041⟩,
⟨68128,6947025,196087589220,9445845836267482,767190579189644333939227517⟩,
⟨68371,6982017,197779985319,9561352042208200,783274374961841933235681437⟩,
⟨68547,7007361,199011063255,9645631087586992,795096999308614824598362869⟩,
⟨68791,7042741,200725193389,9763339722352730,811731690433118610427547467⟩,
⟨69036,7078266,202455034509,9882550170992460,828723763428705181120458917⟩,
⟨69282,7113936,204200693190,10003279232421917,846080636323207712296451669⟩,
⟨69529,7149751,205962276442,10125543861693689,863809871273231960966128873⟩,
⟨69700,7174546,207187016233,10210804182661304,876263217225969016213343617⟩,
⟨69948,7210754,208970811537,10335356983440504,894588224369046070816820633⟩
]
def pointsPart41 : Array Cursor := #[
⟨70197,7247108,210770833533,10461490112595212,913305548248791910741321955⟩,
⟨70447,7283608,212587191283,10589221120570712,932423290763322971621177605⟩,
⟨70698,7320254,214419994287,10718567719363504,951949710199232632998848333⟩,
⟨70864,7344490,215637180157,10804722016672824,965048611776683759154969317⟩,
⟨71117,7381681,217500059384,10936969874253575,985299611703814286329230376⟩,
⟨71370,7418872,219372347934,11070359398086569,1005901573104595348100019432⟩,
⟨71624,7456210,221261502017,11205429392874284,1026942696237390310520169701⟩,
⟨71879,7493695,223167633647,11342198352708764,1048431992243975803030788693⟩,
⟨72039,7517215,224368518207,11428613455378124,1062104531175961818656036437⟩,
⟨72296,7555251,226305349106,11568390877047300,1084375105124449596072180521⟩,
⟨72554,7593435,228259548692,11709924970966609,1107120260616076725639094358⟩,
⟨72813,7631767,230231231517,11853234979694789,1130349715600304938140479857⟩,
⟨73073,7670247,232220512577,11998340319462359,1154073373358461575333115841⟩,
⟨73225,7692743,233388111065,12083749608370739,1168132461984775841651776673⟩,
⟨73486,7731632,235401011447,12231408149552621,1192604369029959608031350555⟩,
⟨73748,7770670,237431832528,12380912343790258,1217595888640783449748855299⟩,
⟨73959,7802109,239074776432,12502250439514964,1238036661483413883351292777⟩
]
def pointsPart : ℕ → Array Cursor
  | 0 => pointsPart0
  | 1 => pointsPart1
  | 2 => pointsPart2
  | 3 => pointsPart3
  | 4 => pointsPart4
  | 5 => pointsPart5
  | 6 => pointsPart6
  | 7 => pointsPart7
  | 8 => pointsPart8
  | 9 => pointsPart9
  | 10 => pointsPart10
  | 11 => pointsPart11
  | 12 => pointsPart12
  | 13 => pointsPart13
  | 14 => pointsPart14
  | 15 => pointsPart15
  | 16 => pointsPart16
  | 17 => pointsPart17
  | 18 => pointsPart18
  | 19 => pointsPart19
  | 20 => pointsPart20
  | 21 => pointsPart21
  | 22 => pointsPart22
  | 23 => pointsPart23
  | 24 => pointsPart24
  | 25 => pointsPart25
  | 26 => pointsPart26
  | 27 => pointsPart27
  | 28 => pointsPart28
  | 29 => pointsPart29
  | 30 => pointsPart30
  | 31 => pointsPart31
  | 32 => pointsPart32
  | 33 => pointsPart33
  | 34 => pointsPart34
  | 35 => pointsPart35
  | 36 => pointsPart36
  | 37 => pointsPart37
  | 38 => pointsPart38
  | 39 => pointsPart39
  | 40 => pointsPart40
  | 41 => pointsPart41
  | _ => #[]
def points (i : ℕ) : Cursor := (pointsPart (i/32)).getD (i%32) default
def labelsPart0 : Array ℕ := #[
1,
2,
3,
4,
5,
6,
7,
8,
9,
10,
11,
12,
13,
14,
15,
16,
17,
18,
19,
20,
21,
22,
23,
24,
25,
25,
25,
25,
25,
25,
25,
26
]
def labelsPart1 : Array ℕ := #[
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
26,
27
]
def labelsPart2 : Array ℕ := #[
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
27,
28,
28,
28,
28,
28,
28
]
def labelsPart3 : Array ℕ := #[
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
28,
29,
29,
29,
29,
29,
29,
29,
29,
29,
29
]
def labelsPart4 : Array ℕ := #[
29,
29,
29,
29,
29,
29,
29,
29,
29,
29,
29,
29,
29,
29,
29,
29,
30,
30,
30,
30,
30,
30,
30,
30,
30,
30,
30,
30,
30,
30,
30,
30
]
def labelsPart5 : Array ℕ := #[
30,
30,
30,
30,
30,
30,
30,
30,
30,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31,
31
]
def labelsPart6 : Array ℕ := #[
31,
31,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
32,
33,
33,
33,
33,
33,
33,
33
]
def labelsPart7 : Array ℕ := #[
33,
33,
33,
33,
33,
33,
33,
33,
33,
33,
33,
33,
33,
33,
33,
33,
34,
34,
34,
34,
34,
34,
34,
34,
34,
34,
34,
34,
34,
34,
34,
34
]
def labelsPart8 : Array ℕ := #[
34,
34,
34,
34,
34,
34,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
35,
36,
36,
36,
36,
36
]
def labelsPart9 : Array ℕ := #[
36,
36,
36,
36,
36,
36,
36,
36,
36,
36,
36,
36,
36,
36,
36,
37,
37,
37,
37,
37,
37,
37,
37,
37,
37,
37,
37,
37,
37,
37,
37,
37
]
def labelsPart10 : Array ℕ := #[
37,
37,
37,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
38,
39,
39,
39,
39,
39,
39,
39,
39,
39
]
def labelsPart11 : Array ℕ := #[
39,
39,
39,
39,
39,
39,
39,
39,
39,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
40,
41,
41,
41,
41,
41
]
def labelsPart12 : Array ℕ := #[
41,
41,
41,
41,
41,
41,
41,
41,
41,
41,
41,
41,
41,
42,
42,
42,
42,
42,
42,
42,
42,
42,
42,
42,
42,
42,
42,
42,
42,
42,
43,
43
]
def labelsPart13 : Array ℕ := #[
43,
43,
43,
43,
43,
43,
43,
43,
43,
43,
43,
43,
43,
43,
43,
44,
44,
44,
44,
44,
44,
44,
44,
44,
44,
44,
44,
44,
44,
44,
44,
44
]
def labelsPart14 : Array ℕ := #[
45,
45,
45,
45,
45,
45,
45,
45,
45,
45,
45,
45,
45,
45,
45,
45,
46,
46,
46,
46,
46,
46,
46,
46,
46,
46,
46,
46,
46,
46,
46,
46
]
def labelsPart15 : Array ℕ := #[
47,
47,
47,
47,
47,
47,
47,
47,
47,
47,
47,
47,
47,
47,
47,
48,
48,
48,
48,
48,
48,
48,
48,
48,
48,
48,
48,
48,
48,
48,
49,
49
]
def labelsPart16 : Array ℕ := #[
49,
49,
49,
49,
49,
49,
49,
49,
49,
49,
49,
49,
49,
50,
50,
50,
50,
50,
50,
50,
50,
50,
50,
50,
50,
50,
50,
51,
51,
51,
51,
51
]
def labelsPart17 : Array ℕ := #[
51,
51,
51,
51,
51,
51,
51,
51,
51,
52,
52,
52,
52,
52,
52,
52,
52,
52,
52,
52,
52,
52,
52,
53,
53,
53,
53,
53,
53,
53,
53,
53
]
def labelsPart18 : Array ℕ := #[
53,
53,
53,
53,
53,
54,
54,
54,
54,
54,
54,
54,
54,
54,
54,
54,
54,
54,
55,
55,
55,
55,
55,
55,
55,
55,
55,
55,
55,
55,
55,
56
]
def labelsPart19 : Array ℕ := #[
56,
56,
56,
56,
56,
56,
56,
56,
56,
56,
56,
56,
57,
57,
57,
57,
57,
57,
57,
57,
57,
57,
57,
57,
57,
58,
58,
58,
58,
58,
58,
58
]
def labelsPart20 : Array ℕ := #[
58,
58,
58,
58,
58,
59,
59,
59,
59,
59,
59,
59,
59,
59,
59,
59,
59,
60,
60,
60,
60,
60,
60,
60,
60,
60,
60,
60,
60,
61,
61,
61
]
def labelsPart21 : Array ℕ := #[
61,
61,
61,
61,
61,
61,
61,
61,
61,
62,
62,
62,
62,
62,
62,
62,
62,
62,
62,
62,
62,
63,
63,
63,
63,
63,
63,
63,
63,
63,
63,
63
]
def labelsPart22 : Array ℕ := #[
64,
64,
64,
64,
64,
64,
64,
64,
64,
64,
64,
65,
65,
65,
65,
65,
65,
65,
65,
65,
65,
65,
66,
66,
66,
66,
66,
66,
66,
66,
66,
66
]
def labelsPart23 : Array ℕ := #[
66,
67,
67,
67,
67,
67,
67,
67,
67,
67,
67,
67,
68,
68,
68,
68,
68,
68,
68,
68,
68,
68,
68,
69,
69,
69,
69,
69,
69,
69,
69,
69
]
def labelsPart24 : Array ℕ := #[
69,
70,
70,
70,
70,
70,
70,
70,
70,
70,
70,
71,
71,
71,
71,
71,
71,
71,
71,
71,
71,
72,
72,
72,
72,
72,
72,
72,
72,
72,
72,
73
]
def labelsPart25 : Array ℕ := #[
73,
73,
73,
73,
73,
73,
73,
73,
73,
74,
74,
74,
74,
74,
74,
74,
74,
74,
74,
75,
75,
75,
75,
75,
75,
75,
75,
75,
75,
76,
76,
76
]
def labelsPart26 : Array ℕ := #[
76,
76,
76,
76,
76,
76,
77,
77,
77,
77,
77,
77,
77,
77,
77,
78,
78,
78,
78,
78,
78,
78,
78,
78,
79,
79,
79,
79,
79,
79,
79,
79
]
def labelsPart27 : Array ℕ := #[
79,
80,
80,
80,
80,
80,
80,
80,
80,
80,
81,
81,
81,
81,
81,
81,
81,
81,
81,
82,
82,
82,
82,
82,
82,
82,
82,
82,
83,
83,
83,
83
]
def labelsPart28 : Array ℕ := #[
83,
83,
83,
83,
83,
84,
84,
84,
84,
84,
84,
84,
84,
84,
85,
85,
85,
85,
85,
85,
85,
85,
85,
86,
86,
86,
86,
86,
86,
86,
86,
87
]
def labelsPart29 : Array ℕ := #[
87,
87,
87,
87,
87,
87,
87,
88,
88,
88,
88,
88,
88,
88,
88,
89,
89,
89,
89,
89,
89,
89,
89,
90,
90,
90,
90,
90,
90,
90,
90,
91
]
def labelsPart30 : Array ℕ := #[
91,
91,
91,
91,
91,
91,
91,
92,
92,
92,
92,
92,
92,
92,
92,
93,
93,
93,
93,
93,
93,
93,
93,
94,
94,
94,
94,
94,
94,
94,
94,
95
]
def labelsPart31 : Array ℕ := #[
95,
95,
95,
95,
95,
95,
95,
96,
96,
96,
96,
96,
96,
96,
96,
97,
97,
97,
97,
97,
97,
97,
97,
98,
98,
98,
98,
98,
98,
98,
99,
99
]
def labelsPart32 : Array ℕ := #[
99,
99,
99,
99,
99,
100,
100,
100,
100,
100,
100,
100,
101,
101,
101,
101,
101,
101,
101,
102,
102,
102,
102,
102,
102,
102,
103,
103,
103,
103,
103,
103
]
def labelsPart33 : Array ℕ := #[
103,
104,
104,
104,
104,
104,
104,
104,
105,
105,
105,
105,
105,
105,
105,
106,
106,
106,
106,
106,
106,
106,
107,
107,
107,
107,
107,
107,
107,
108,
108,
108
]
def labelsPart34 : Array ℕ := #[
108,
108,
108,
108,
109,
109,
109,
109,
109,
109,
109,
110,
110,
110,
110,
110,
110,
110,
111,
111,
111,
111,
111,
111,
111,
112,
112,
112,
112,
112,
112,
112
]
def labelsPart35 : Array ℕ := #[
113,
113,
113,
113,
113,
113,
113,
114,
114,
114,
114,
114,
114,
115,
115,
115,
115,
115,
115,
116,
116,
116,
116,
116,
116,
117,
117,
117,
117,
117,
117,
118
]
def labelsPart36 : Array ℕ := #[
118,
118,
118,
118,
118,
119,
119,
119,
119,
119,
119,
120,
120,
120,
120,
120,
120,
121,
121,
121,
121,
121,
121,
122,
122,
122,
122,
122,
122,
123,
123,
123
]
def labelsPart37 : Array ℕ := #[
123,
123,
123,
124,
124,
124,
124,
124,
124,
125,
125,
125,
125,
125,
125,
126,
126,
126,
126,
126,
126,
127,
127,
127,
127,
127,
127,
128,
128,
128,
128,
128
]
def labelsPart38 : Array ℕ := #[
128,
129,
129,
129,
129,
129,
129,
130,
130,
130,
130,
130,
130,
131,
131,
131,
131,
131,
131,
132,
132,
132,
132,
132,
132,
133,
133,
133,
133,
133,
133,
134
]
def labelsPart39 : Array ℕ := #[
134,
134,
134,
134,
134,
135,
135,
135,
135,
135,
135,
136,
136,
136,
136,
136,
136,
137,
137,
137,
137,
137,
138,
138,
138,
138,
138,
139,
139,
139,
139,
139
]
def labelsPart40 : Array ℕ := #[
140,
140,
140,
140,
140,
141,
141,
141,
141,
141,
142,
142,
142,
142,
142,
143,
143,
143,
143,
143,
144,
144,
144,
144,
144,
145,
145,
145,
145,
145,
146,
146
]
def labelsPart41 : Array ℕ := #[
146,
146,
146,
147,
147,
147,
147,
147,
148,
148,
148,
148,
148,
149,
149,
149
]
def labelsPart : ℕ → Array ℕ
  | 0 => labelsPart0
  | 1 => labelsPart1
  | 2 => labelsPart2
  | 3 => labelsPart3
  | 4 => labelsPart4
  | 5 => labelsPart5
  | 6 => labelsPart6
  | 7 => labelsPart7
  | 8 => labelsPart8
  | 9 => labelsPart9
  | 10 => labelsPart10
  | 11 => labelsPart11
  | 12 => labelsPart12
  | 13 => labelsPart13
  | 14 => labelsPart14
  | 15 => labelsPart15
  | 16 => labelsPart16
  | 17 => labelsPart17
  | 18 => labelsPart18
  | 19 => labelsPart19
  | 20 => labelsPart20
  | 21 => labelsPart21
  | 22 => labelsPart22
  | 23 => labelsPart23
  | 24 => labelsPart24
  | 25 => labelsPart25
  | 26 => labelsPart26
  | 27 => labelsPart27
  | 28 => labelsPart28
  | 29 => labelsPart29
  | 30 => labelsPart30
  | 31 => labelsPart31
  | 32 => labelsPart32
  | 33 => labelsPart33
  | 34 => labelsPart34
  | 35 => labelsPart35
  | 36 => labelsPart36
  | 37 => labelsPart37
  | 38 => labelsPart38
  | 39 => labelsPart39
  | 40 => labelsPart40
  | 41 => labelsPart41
  | _ => #[]
def labels (i : ℕ) : ℕ := (labelsPart (i/32)).getD (i%32) default
def capsPart0 : Array ℕ := #[
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
0,
7739406,
7794398,
7849614,
7905055,
7960721,
8016612,
8035293
]
def capsPart1 : Array ℕ := #[
8091490,
8147921,
8204586,
8261484,
8318617,
8375984,
8433584,
8491419,
8549487,
8607789,
8666326,
8725096,
8784100,
8843338,
8902810,
8962516,
9022455,
9082629,
9143037,
9203678,
9264554,
9325663,
9387006,
9448583,
9510394,
9572439,
9634718,
9697231,
9780946,
9865076,
9949622,
10034584
]
def capsPart2 : Array ℕ := #[
10119972,
10205791,
10292043,
10378726,
10465841,
10553388,
10641367,
10729778,
10818621,
10907895,
10997601,
11087740,
11178310,
11269311,
11360745,
11452611,
11544908,
11637638,
11730799,
11824392,
11918416,
12012873,
12107762,
12203082,
12298834,
12395018,
12443272,
12540114,
12637404,
12735141,
12833327,
12931960
]
def capsPart3 : Array ℕ := #[
13031041,
13130570,
13230547,
13330971,
13431844,
13533164,
13634932,
13737148,
13839812,
13942924,
14046483,
14150491,
14254946,
14359849,
14465200,
14570999,
14677245,
14783940,
14891082,
14998672,
15106710,
15215196,
15324129,
15433521,
15543376,
15653695,
15764478,
15875725,
15987436,
16099610,
16212248,
16325351
]
def capsPart4 : Array ℕ := #[
16438917,
16552946,
16667440,
16811209,
16955704,
17100922,
17246866,
17393534,
17540927,
17689045,
17837887,
17987455,
18137747,
18288763,
18440505,
18592971,
18746162,
18900092,
19054773,
19210203,
19366383,
19523312,
19680991,
19839420,
19998599,
20158528,
20319206,
20480634,
20642811,
20805739,
20969416,
21133843
]
def capsPart5 : Array ℕ := #[
21299019,
21464945,
21631621,
21799047,
21967222,
22136147,
22305822,
22476247,
22647421,
22784900,
22957439,
23130753,
23304841,
23479704,
23655341,
23831754,
24008941,
24186902,
24365639,
24545150,
24725436,
24906496,
25088332,
25270942,
25454327,
25638486,
25823420,
26046364,
26270423,
26495598,
26721888,
26949294
]
def capsPart6 : Array ℕ := #[
27177815,
27407452,
27522689,
27754021,
27986504,
28220138,
28454924,
28690862,
28927951,
29166192,
29405584,
29646128,
29887824,
30130671,
30374670,
30619820,
30866122,
31113575,
31362180,
31611937,
31862845,
32114904,
32368115,
32622478,
32877993,
33048975,
33306430,
33565072,
33824902,
34085919,
34348124,
34611516
]
def capsPart7 : Array ℕ := #[
34876096,
35141863,
35408819,
35676961,
35946291,
36216809,
36488514,
36761407,
37035488,
37310756,
37587211,
37911243,
38236892,
38564157,
38893039,
39223537,
39460596,
39793893,
40128855,
40465483,
40803776,
41143735,
41485359,
41828648,
42173602,
42520222,
42868508,
43218459,
43570075,
43923356,
44278303,
44634916
]
def capsPart8 : Array ℕ := #[
44993193,
45353136,
45714745,
46078019,
46442958,
46809563,
46862071,
47230607,
47600857,
47972822,
48346501,
48721894,
49099002,
49477824,
49858361,
50240612,
50624578,
51010257,
51397652,
51786760,
52233555,
52682589,
53133862,
53587374,
54043126,
54501117,
54961346,
55365885,
55830349,
56297117,
56766187,
57237561
]
def capsPart9 : Array ℕ := #[
57711239,
58187219,
58665503,
59146089,
59628979,
60114172,
60601669,
61091468,
61583571,
62077977,
62574686,
63073699,
63575014,
64078633,
64584555,
65092780,
65603344,
66116276,
66631574,
67149240,
67669273,
68191674,
68716441,
69309634,
69905823,
70505008,
71107189,
71712366,
72320539,
72931708,
73545872,
74163033
]
def capsPart10 : Array ℕ := #[
74783190,
75406343,
76032492,
76172043,
76801898,
77434831,
78070840,
78709926,
79352090,
79997330,
80645648,
81297042,
81951513,
82609062,
83269687,
83933389,
84600169,
85270025,
85942958,
86618968,
87298056,
87980220,
88665461,
88741789,
89507211,
90276533,
91049753,
91826872,
92607890,
93392806,
94181621,
94974335
]
def capsPart11 : Array ℕ := #[
95770948,
96571459,
97375869,
98184178,
98996386,
99812492,
100632497,
101456401,
102284203,
102949252,
103784127,
104623001,
105465874,
106312745,
107163615,
108018484,
108877351,
109740218,
110607083,
111477946,
112440515,
113407922,
114380167,
115357251,
116339173,
117325934,
118317533,
119041735,
120041758,
121046739,
122056681,
123071581
]
def capsPart12 : Array ℕ := #[
124091442,
125116261,
126146040,
127180779,
128220476,
129265134,
130314750,
131369326,
132428862,
133493356,
134562811,
135637224,
136716597,
137208861,
138394552,
139586289,
140784073,
141987902,
143197778,
144413699,
145635667,
146863681,
148097741,
149337846,
150583998,
151836196,
153094440,
154358730,
155629066,
156905448,
157652797,
158938830
]
def capsPart13 : Array ℕ := #[
160231053,
161529466,
162834069,
164144862,
165461845,
166785018,
168225441,
169673128,
171128080,
172590297,
174059778,
175536524,
177020535,
178511810,
180010350,
180588645,
182097335,
183613458,
185137015,
186668005,
188206429,
189752287,
191305578,
192866303,
194434461,
196010053,
197593078,
199183537,
200904653,
202634389,
204372747,
206119726
]
def capsPart14 : Array ℕ := #[
206244840,
208001161,
209766299,
211540254,
213323026,
215114615,
216915022,
218724245,
220542286,
222369144,
224204819,
226049311,
227902620,
229764746,
231635690,
233515450,
234863534,
236758515,
238798853,
240849538,
242910569,
244981947,
247063671,
249155742,
251258160,
253370924,
255494035,
257627493,
259771297,
261925448,
264089945,
266264789
]
def capsPart15 : Array ℕ := #[
266700999,
268888379,
271086330,
273294853,
275513948,
277892634,
280283348,
282686091,
285100862,
287527660,
289966487,
292417342,
294880224,
297355135,
299842074,
302028012,
304537640,
307059551,
309593747,
312140226,
314698990,
317270037,
319853369,
322611618,
325383735,
328169720,
330969572,
333783291,
336610878,
339452332,
341130254,
343993886
]
def capsPart16 : Array ℕ := #[
346871674,
349763619,
352669721,
355589978,
358524393,
361472963,
364435691,
367412574,
370579999,
373763294,
376962460,
380177497,
383408405,
384308696,
387560054,
390827608,
394111356,
397411298,
400727436,
404059769,
407408296,
410773018,
414153935,
417551047,
421154456,
424775910,
428415408,
431879999,
435554826,
439248058,
442959695,
446689738
]
def capsPart17 : Array ℕ := #[
450438185,
454205038,
457990296,
461793959,
465616028,
469456502,
473315380,
477397242,
481499497,
484176899,
488313013,
492469921,
496647623,
500846118,
505065407,
509305489,
513566364,
517848033,
522150496,
526473752,
530817802,
535401433,
540007990,
541548603,
546185957,
550846676,
555530761,
560238213,
564969029,
569723212,
574500761,
579301675
]
def capsPart18 : Array ℕ := #[
584125956,
588973602,
593844614,
598972640,
604126310,
604361178,
609541911,
614748772,
619981761,
625240879,
630526124,
635837498,
641174999,
646538629,
651928387,
657344273,
662786287,
668503601,
672997942,
678766439,
684564022,
690390692,
696246449,
702131291,
708045220,
713988235,
719960336,
725961524,
731991797,
738315268,
744670409,
747859855
]
def capsPart19 : Array ℕ := #[
754262802,
760697995,
767165434,
773665120,
780197053,
786761231,
793357656,
799986328,
806647245,
813340410,
820346746,
827388071,
829648685,
836736522,
843859973,
851019038,
858213718,
865444013,
872709922,
880011445,
887348583,
895016986,
902723910,
910469354,
918253319,
918853681,
926679481,
934544477,
942448669,
950392058,
958374643,
966396425
]
def capsPart20 : Array ℕ := #[
974457403,
982869905,
991324677,
999821718,
1008361029,
1015987013,
1024606544,
1033269073,
1041974601,
1050723127,
1059514651,
1068349174,
1077556317,
1086809703,
1096109332,
1105455202,
1114847315,
1121584278,
1131056070,
1140574887,
1150140730,
1159753600,
1169759361,
1179815568,
1189922220,
1200079316,
1210286858,
1220544845,
1230853276,
1236205018,
1246590422,
1257027111
]
def capsPart21 : Array ℕ := #[
1267877656,
1278783084,
1289743396,
1300758592,
1311828671,
1322953634,
1334133481,
1345368211,
1356657826,
1360433227,
1372176220,
1383978777,
1395840899,
1407762585,
1419743835,
1431784650,
1443885029,
1456044972,
1468264480,
1480940642,
1493680274,
1494877868,
1507687447,
1520561518,
1533500083,
1546503140,
1559570690,
1572702733,
1585899269,
1599575743,
1613320805,
1627134453
]
def capsPart22 : Array ℕ := #[
1640173387,
1654120612,
1668137512,
1682224088,
1696380339,
1711038442,
1725770506,
1740576533,
1755456521,
1770410472,
1785438384,
1796980223,
1812139251,
1827373397,
1843134071,
1858974346,
1874894222,
1890893699,
1906972778,
1923131459,
1939369740,
1955687623,
1965985321,
1982904605,
1999909400,
2016999706,
2034175522,
2051436849,
2068783686,
2086216035,
2104221721,
2122317735
]
def capsPart23 : Array ℕ := #[
2140504077,
2147902650,
2166216641,
2184622327,
2203119710,
2221708788,
2240895721,
2260179373,
2279559745,
2299036837,
2318610648,
2338281178,
2343473709,
2363267152,
2383683547,
2404203341,
2424826531,
2445553120,
2466383106,
2487316490,
2508353272,
2529493451,
2551283095,
2553468042,
2575378150,
2597398627,
2619529471,
2641770684,
2664122264,
2687147175,
2710288041,
2733544862
]
def capsPart24 : Array ℕ := #[
2756917639,
2778683751,
2802280815,
2825995515,
2850410596,
2874949122,
2899611093,
2924396507,
2949305366,
2974337670,
2999493418,
3019948008,
3045933847,
3072050927,
3098299248,
3124678811,
3151189615,
3177831661,
3205229144,
3232764044,
3260436360,
3278117564,
3306015734,
3334053256,
3362230131,
3391191528,
3420298684,
3449551599,
3478950272,
3508494703,
3538184894,
3554079261
]
def capsPart25 : Array ℕ := #[
3584660433,
3615396029,
3646286050,
3677330495,
3708529365,
3740565967,
3772763781,
3805122807,
3837643044,
3848750544,
3881488002,
3914388879,
3948158448,
3982098465,
4016208930,
4050489844,
4084941206,
4119563016,
4155081926,
4163079972,
4198817606,
4234735264,
4270832948,
4307110656,
4344314300,
4381705391,
4419283930,
4457049917,
4495003351,
4498809005,
4536969907,
4576089711
]
def capsPart26 : Array ℕ := #[
4615407136,
4654922183,
4694634851,
4734545140,
4775441455,
4816543218,
4857054121,
4898564205,
4940282440,
4982208825,
5025155680,
5068318768,
5111698090,
5155293645,
5199105434,
5238970632,
5284032463,
5329321680,
5374838282,
5420582270,
5467407110,
5514467835,
5561764444,
5609296939,
5645753323,
5693703373,
5742770707,
5792085717,
5841648403,
5891458765,
5941516803,
5992723084
]
def capsPart27 : Array ℕ := #[
6044185966,
6078637110,
6130529312,
6182681363,
6236015089,
6289617861,
6343489680,
6397630545,
6452040456,
6507664514,
6538897682,
6594957630,
6651299462,
6707923178,
6765795709,
6823959760,
6882415332,
6941162424,
7000201035,
7027852152,
7088313791,
7149080468,
7210152184,
7271528938,
7334224450,
7397235083,
7460560838,
7524201715,
7546859710,
7611965476,
7677400580,
7743165021
]
def capsPart28 : Array ℕ := #[
7809258799,
7876738905,
7944558886,
8012718743,
8081218475,
8097322264,
8166243609,
8236593924,
8307299044,
8378358966,
8449773693,
8522650140,
8595892393,
8669500450,
8680685097,
8754716594,
8830248395,
8906161658,
8982456383,
9059132569,
9137343220,
9215946805,
9294943323,
9298437514,
9377846647,
9458829930,
9540222549,
9622024504,
9704235794,
9788056829,
9872299151,
9952113489
]
def capsPart29 : Array ℕ := #[
10037176795,
10123890652,
10211042958,
10298633713,
10386662917,
10476379726,
10566547421,
10643292317,
10734295528,
10827028289,
10920229876,
11013900289,
11108039530,
11203946853,
11300335936,
11373599260,
11470837451,
11569886828,
11669436696,
11769487056,
11870037909,
11972439986,
12075355991,
12144706197,
12248483927,
12354157159,
12460363861,
12567104031,
12674377671,
12783588381,
12893346508,
12958332272
]
def capsPart30 : Array ℕ := #[
13068963730,
13181577728,
13294759509,
13408509071,
13524277111,
13640627398,
13757559932,
13816244543,
13935530028,
14055418968,
14175911364,
14297007214,
14420212751,
14544036736,
14668479168,
14720258627,
14847111499,
14974604883,
15102738778,
15233068589,
15364054438,
15495696327,
15629573182,
15672239351,
15807004993,
15942449611,
16080178700,
16218602836,
16357722017,
16497536245,
16639683437,
16674101397
]
def capsPart31 : Array ℕ := #[
16817135415,
16960888305,
17107024842,
17253896872,
17401504395,
17551537355,
17702322619,
17727809948,
17879478314,
18033623905,
18188546899,
18344247298,
18502468111,
18661483700,
18821294066,
18835381336,
18997830700,
19161100867,
19325191837,
19491900638,
19659448184,
19827834473,
19998883688,
20000707967,
20172627641,
20345413028,
20520916134,
20697303471,
20874575038,
21054610864,
21226103451,
21407902794
]
def capsPart32 : Array ℕ := #[
21592522340,
21778073148,
21964555218,
22153905495,
22344206335,
22513943384,
22708008657,
22903053790,
23099078784,
23298078584,
23498078140,
23701092494,
23866666146,
24071533498,
24279474639,
24488466328,
24698508566,
24911676090,
25125914863,
25286773706,
25504993438,
25724316134,
25944741796,
26168405861,
26393194203,
26621263778,
26776832419,
27006831735,
27240174311,
27474695849,
27710396352,
27949495205
]
def capsPart33 : Array ℕ := #[
28189795163,
28339473829,
28583974646,
28829710791,
29076682265,
29327171913,
29578919660,
29834231331,
29977395469,
30234709991,
30495653590,
30757913995,
31021491208,
31288756284,
31557361788,
31693361664,
31966391162,
32240797911,
32519007161,
32798617931,
33082079952,
33366967972,
33490204329,
33779619629,
34070499308,
34362843366,
34659169299,
34956984750,
35258832568,
35370823777,
35674753727,
35982786069
]
def capsPart34 : Array ℕ := #[
36292373248,
36603515265,
36918824459,
37235714514,
37338189513,
37659820252,
37983072971,
38310617280,
38639810268,
38973348463,
39308562255,
39395341041,
39735397864,
40077173042,
40423421452,
40771415820,
41121156149,
41475438994,
41545388664,
41901802591,
42262834032,
42625683684,
42993207671,
43362578389,
43736680707,
43791514284,
44167774698,
44548843685,
44931834269,
45319692104,
45709500987,
46104236243
]
def capsPart35 : Array ℕ := #[
46136972204,
46533860911,
46935754748,
47339677158,
47748665254,
48159712315,
48575886069,
48585089928,
49003408672,
49426934674,
49852599867,
50280404252,
50713493968,
51139268963,
51579839664,
52022631792,
52470854932,
52921331578,
53377303624,
53802985619,
54266650613,
54732654123,
55204302624,
55678322695,
56158054097,
56579791807,
57067414088,
57557495764,
58053442211,
58551882095,
59056255065,
59473315843
]
def capsPart36 : Array ℕ := #[
59985779299,
60500826877,
61021964879,
61549246040,
62079181639,
62487263244,
63025472902,
63569986617,
64117249131,
64670888042,
65227312042,
65625417528,
66190299790,
66761723221,
67336029054,
67916950442,
68500791547,
68891641016,
69484143901,
70083431155,
70685738434,
71294906542,
71910993185,
72289875624,
72910969008,
73539096125,
74174315892,
74812736779,
75458329358,
75824143672,
76478821484,
77136806840
]
def capsPart37 : Array ℕ := #[
77802142161,
78470825487,
79146939944,
79502642494,
80188050062,
80881050535,
81577550090,
82281725864,
82989442503,
83329899222,
84047097568,
84772158449,
85500873739,
86237537052,
86982212876,
87310536220,
88064957320,
88823192455,
89589632243,
90359930035,
91138520666,
91449272046,
92237798623,
93034791947,
93835808367,
94645381945,
95459023953,
95750922426,
96574691558,
97407218214,
98248571888,
99094164632
]
def capsPart38 : Array ℕ := #[
99948677563,
100220401221,
101085287375,
101954540132,
102832919355,
103720496628,
104612535952,
104862721393,
105765326465,
106677339950,
107598835156,
108524973231,
109460691294,
109682995978,
110629503591,
111580789336,
112541871358,
113512825101,
114493726403,
114686439052,
115673254237,
116670161617,
117677238399,
118689385174,
119711804825,
119878366704,
120911993129,
121956092642,
123005458142,
124065402583,
125136005753,
125264198003
]
def capsPart39 : Array ℕ := #[
126346205259,
127433679275,
128532044252,
129641381783,
130761773864,
130849455969,
131975938959,
133113630936,
134262615316,
135422975924,
136589176150,
136639768541,
137817733131,
139007316192,
140208603393,
141415944399,
142635104314,
142640869550,
143871986606,
145115141870,
146364570107,
147626153809,
148858599683,
150144575364,
151437048220,
152742019332,
154059578939,
155298907459,
156635393272,
157984726421,
159346999051,
160722303723
]
def capsPart40 : Array ℕ := #[
161967850195,
163362562379,
164770571533,
166191972144,
167626859120,
168871594973,
170326345037,
171794852410,
173277213949,
174773526930,
176016419615,
177533055743,
179063920347,
180609112673,
182168732393,
183408713645,
184989121053,
186584239047,
188194169287,
189819013862,
191054979263,
192701080549,
194362385592,
196038998489,
197731023774,
198961832310,
200675587807,
202405051409,
204150329679,
205911529615,
207136003239,
208919411365
]
def capsPart41 : Array ℕ := #[
210719043242,
212535007922,
214367414892,
215584338080,
217446815783,
219318701394,
221207449527,
223113172186,
224313799410,
226250215790,
228203997789,
230175259946,
232164117247,
233331467321,
235343939978,
237374330208
]
def capsPart : ℕ → Array ℕ
  | 0 => capsPart0
  | 1 => capsPart1
  | 2 => capsPart2
  | 3 => capsPart3
  | 4 => capsPart4
  | 5 => capsPart5
  | 6 => capsPart6
  | 7 => capsPart7
  | 8 => capsPart8
  | 9 => capsPart9
  | 10 => capsPart10
  | 11 => capsPart11
  | 12 => capsPart12
  | 13 => capsPart13
  | 14 => capsPart14
  | 15 => capsPart15
  | 16 => capsPart16
  | 17 => capsPart17
  | 18 => capsPart18
  | 19 => capsPart19
  | 20 => capsPart20
  | 21 => capsPart21
  | 22 => capsPart22
  | 23 => capsPart23
  | 24 => capsPart24
  | 25 => capsPart25
  | 26 => capsPart26
  | 27 => capsPart27
  | 28 => capsPart28
  | 29 => capsPart29
  | 30 => capsPart30
  | 31 => capsPart31
  | 32 => capsPart32
  | 33 => capsPart33
  | 34 => capsPart34
  | 35 => capsPart35
  | 36 => capsPart36
  | 37 => capsPart37
  | 38 => capsPart38
  | 39 => capsPart39
  | 40 => capsPart40
  | 41 => capsPart41
  | _ => #[]
def caps (i : ℕ) : ℕ := (capsPart (i/32)).getD (i%32) default
def firstGrid : ℕ := 25
def finalGrid : ℕ := 1328
def smallLen : ℕ := 150
end GolombSeed

namespace GolombSeed

def move (k : ℕ) : Prop :=
  let s := points k
  let t := points (k+1)
  let v := labels k
  s.i < t.i ∧ 0<v ∧ v<smallLen ∧ (smallData.getD (v-1) default).2.2 ≤ s.i ∧
     t.i ≤ (smallData.getD v default).2.2 ∧ advanceN s v (t.i-s.i)=t

def slope (k : ℕ) : Prop :=
  let s := points k
  let t := points (k+1)
  let u := caps k
  0 < s.outerEndpoint ∧ s.outerEndpoint < t.outerEndpoint ∧ s.endpoint < t.endpoint ∧
  (10001*143284)^1393*s.outerEndpoint^577 ≤ (10000*100000*u)^1393 ∧ u ≤ s.endpoint ∧
  u*(1393*s.outerEndpoint+577*(t.outerEndpoint-s.outerEndpoint)) ≤ t.endpoint*(1393*s.outerEndpoint)

instance (k : ℕ) : Decidable (move k) := by unfold move; infer_instance
instance (k : ℕ) : Decidable (slope k) := by unfold slope; infer_instance

def test (k : ℕ) : Bool := decide (move k) && (k<firstGrid || decide (slope k))

def batch (i : ℕ) (n : ℕ) : Bool := (List.range n).all fun j => test (i+j)

theorem of_batch {i n : ℕ} (hb : batch i n = true) {k : ℕ} (hlo : i≤k) (hhi : k < i+n) :
    test k = true := by
  have h := List.all_eq_true.mp hb (k-i) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hlo] using h
end GolombSeed

namespace GolombSeed
open OMA.S_oeis_a088519

def val (j : ℕ) := (smallData.getD j default).1
def mass (j : ℕ) := (smallData.getD j default).2.1
def ep (j : ℕ) := (smallData.getD j default).2.2

private def SmallRow (j : ℕ) : Prop :=
  mass j = mass (j-1)+val j ∧ ep j=ep (j-1)+mass j ∧
  (j ≤ 2 ∨ (0<val j ∧ val j<j ∧ ep (val j-1)<j ∧ j≤ep (val j)))
private instance (j : ℕ) : Decidable (SmallRow j) := by unfold SmallRow; infer_instance
private theorem small_checks : ∀ j : Fin smallLen, SmallRow j := by decide +kernel

theorem small_valid {a : ℕ → ℕ} (ha : IsGolomb2 a) (j : ℕ) (hj : j<smallLen) :
    mass j=A a j ∧ ep j=B a j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      have hm : mass 0=0 := by decide +kernel
      have he : ep 0=0 := by decide +kernel
      simp [hm,he,A,B]
    | succ i =>
      obtain ⟨hm,he,hv⟩ := small_checks ⟨i+1,hj⟩
      change mass (i+1)=mass i+val (i+1) at hm
      change ep (i+1)=ep i+mass (i+1) at he
      have prev := ih i (by omega) (by omega)
      have value : a (i+1)=val (i+1) := by
        rcases hv with low|⟨hp,ht,l,h⟩
        · change i+1 ≤ 2 at low
          have : i ≤ 1 := by omega
          interval_cases i
          · exact ha.1.trans (by decide +kernel)
          · exact ha.2.1.trans (by decide +kernel)
        · change val (i+1) < i+1 at ht
          change 0<val (i+1) at hp
          change ep (val (i+1)-1) < i+1 at l
          change i+1≤ep (val (i+1)) at h
          obtain ⟨_,lo⟩ := ih (val (i+1)-1) (by omega) (by omega)
          obtain ⟨_,hi⟩ := ih (val (i+1)) ht (by omega)
          exact ha.2.2 _ _ hp (lo ▸ l) (hi ▸ h)
      simp only [A_succ,B_succ,hm,he,prev.1,prev.2,value,and_self]
end GolombSeed

namespace GolombSeed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked0 : batch 0 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked1 : batch 16 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked2 : batch 32 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked3 : batch 48 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked4 : batch 64 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked5 : batch 80 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked6 : batch 96 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked7 : batch 112 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked8 : batch 128 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked9 : batch 144 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked10 : batch 160 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked11 : batch 176 16 = true := by decide +kernel
end GolombSeed

namespace GolombSeed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked12 : batch 192 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked13 : batch 208 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked14 : batch 224 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked15 : batch 240 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked16 : batch 256 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked17 : batch 272 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked18 : batch 288 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked19 : batch 304 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked20 : batch 320 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked21 : batch 336 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked22 : batch 352 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked23 : batch 368 16 = true := by decide +kernel
end GolombSeed

namespace GolombSeed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked24 : batch 384 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked25 : batch 400 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked26 : batch 416 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked27 : batch 432 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked28 : batch 448 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked29 : batch 464 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked30 : batch 480 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked31 : batch 496 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked32 : batch 512 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked33 : batch 528 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked34 : batch 544 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked35 : batch 560 16 = true := by decide +kernel
end GolombSeed

namespace GolombSeed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked36 : batch 576 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked37 : batch 592 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked38 : batch 608 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked39 : batch 624 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked40 : batch 640 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked41 : batch 656 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked42 : batch 672 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked43 : batch 688 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked44 : batch 704 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked45 : batch 720 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked46 : batch 736 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked47 : batch 752 16 = true := by decide +kernel
end GolombSeed

namespace GolombSeed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked48 : batch 768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked49 : batch 784 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked50 : batch 800 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked51 : batch 816 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked52 : batch 832 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked53 : batch 848 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked54 : batch 864 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked55 : batch 880 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked56 : batch 896 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked57 : batch 912 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked58 : batch 928 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked59 : batch 944 16 = true := by decide +kernel
end GolombSeed

namespace GolombSeed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked60 : batch 960 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked61 : batch 976 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked62 : batch 992 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked63 : batch 1008 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked64 : batch 1024 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked65 : batch 1040 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked66 : batch 1056 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked67 : batch 1072 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked68 : batch 1088 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked69 : batch 1104 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked70 : batch 1120 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked71 : batch 1136 16 = true := by decide +kernel
end GolombSeed

namespace GolombSeed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked72 : batch 1152 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked73 : batch 1168 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked74 : batch 1184 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked75 : batch 1200 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked76 : batch 1216 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked77 : batch 1232 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked78 : batch 1248 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked79 : batch 1264 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked80 : batch 1280 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked81 : batch 1296 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem checked82 : batch 1312 16 = true := by decide +kernel
end GolombSeed

namespace GolombSeed
private theorem blocks : ∀ i : ℕ, i < 83 → batch (16*i) 16=true
  | 0, _ => checked0
  | 1, _ => checked1
  | 2, _ => checked2
  | 3, _ => checked3
  | 4, _ => checked4
  | 5, _ => checked5
  | 6, _ => checked6
  | 7, _ => checked7
  | 8, _ => checked8
  | 9, _ => checked9
  | 10, _ => checked10
  | 11, _ => checked11
  | 12, _ => checked12
  | 13, _ => checked13
  | 14, _ => checked14
  | 15, _ => checked15
  | 16, _ => checked16
  | 17, _ => checked17
  | 18, _ => checked18
  | 19, _ => checked19
  | 20, _ => checked20
  | 21, _ => checked21
  | 22, _ => checked22
  | 23, _ => checked23
  | 24, _ => checked24
  | 25, _ => checked25
  | 26, _ => checked26
  | 27, _ => checked27
  | 28, _ => checked28
  | 29, _ => checked29
  | 30, _ => checked30
  | 31, _ => checked31
  | 32, _ => checked32
  | 33, _ => checked33
  | 34, _ => checked34
  | 35, _ => checked35
  | 36, _ => checked36
  | 37, _ => checked37
  | 38, _ => checked38
  | 39, _ => checked39
  | 40, _ => checked40
  | 41, _ => checked41
  | 42, _ => checked42
  | 43, _ => checked43
  | 44, _ => checked44
  | 45, _ => checked45
  | 46, _ => checked46
  | 47, _ => checked47
  | 48, _ => checked48
  | 49, _ => checked49
  | 50, _ => checked50
  | 51, _ => checked51
  | 52, _ => checked52
  | 53, _ => checked53
  | 54, _ => checked54
  | 55, _ => checked55
  | 56, _ => checked56
  | 57, _ => checked57
  | 58, _ => checked58
  | 59, _ => checked59
  | 60, _ => checked60
  | 61, _ => checked61
  | 62, _ => checked62
  | 63, _ => checked63
  | 64, _ => checked64
  | 65, _ => checked65
  | 66, _ => checked66
  | 67, _ => checked67
  | 68, _ => checked68
  | 69, _ => checked69
  | 70, _ => checked70
  | 71, _ => checked71
  | 72, _ => checked72
  | 73, _ => checked73
  | 74, _ => checked74
  | 75, _ => checked75
  | 76, _ => checked76
  | 77, _ => checked77
  | 78, _ => checked78
  | 79, _ => checked79
  | 80, _ => checked80
  | 81, _ => checked81
  | 82, _ => checked82
  | n+83,h => by omega
theorem all_tests (k : ℕ) (hk : k<finalGrid) : test k=true := by
  change k<1328 at hk
  apply of_batch (blocks (k/16) (by omega)) <;> omega

theorem points_valid {a : ℕ→ℕ} (ha : OMA.S_oeis_a088519.IsGolomb2 a) (k : ℕ)
    (hk : k ≤ finalGrid) : (points k).Valid a := by
  induction k with
  | zero =>
    have e : points 0=origin := by decide +kernel
    rw [e]; exact origin_valid a
  | succ k ih =>
    have b := (Bool.and_eq_true_iff.mp (all_tests k (by omega))).1
    have ok : move k := of_decide_eq_true b
    obtain ⟨inc,hp,hv,lo,hi,step⟩ := ok
    rw [←step]
    apply advanceN_valid ha (ih (by omega))
    intro j hl hj
    apply ha.2.2 _ _ hp
    · rw [←(small_valid ha (labels k-1) (by omega)).2]; exact lo.trans_lt hl
    · rw [←(small_valid ha (labels k) hv).2]; exact (show j ≤ (points (k+1)).i by omega).trans hi

theorem slope_valid (k : ℕ) (hl : firstGrid ≤ k) (hk : k<finalGrid) : slope k := by
  have h := (Bool.and_eq_true_iff.mp (all_tests k hk)).2
  simpa [Nat.not_lt.mpr hl] using h
end GolombSeed

namespace GolombSeed
open OMA.S_oeis_a088519 GolombBand Finset Real

private theorem amono (a : ℕ → ℕ) : Monotone (A a) := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) (by simp)
private theorem bmono (a : ℕ → ℕ) : Monotone (B a) := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) (by simp)

private theorem sandwich (a : ℕ → ℕ) (x t : ℕ) :
    B a x+t*A a x ≤ B a (x+t) ∧ B a (x+t) ≤ B a x+t*A a (x+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,B_succ]
    have a₀ := amono a (show x ≤ x+t+1 by omega)
    have a₁ := Nat.mul_le_mul_left t (amono a (show x+t ≤ x+t+1 by omega))
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2]

private theorem convex_B (a : ℕ → ℕ) (x k y : ℕ) (hx : x≤k) (hy : k≤y) :
    ((y:ℝ)-x)*((B a k:ℝ)-B a x) ≤ ((k:ℝ)-x)*((B a y:ℝ)-B a x) := by
  have l := (sandwich a x (k-x)).2
  have u := (sandwich a k (y-k)).1
  rw [Nat.add_sub_of_le hx] at l
  rw [Nat.add_sub_of_le hy] at u
  have l' : (B a k:ℝ) ≤ B a x+((k:ℝ)-x)*A a k := by exact_mod_cast l
  have u' : (B a k:ℝ)+((y:ℝ)-k)*A a k ≤ B a y := by exact_mod_cast u
  have xy : (x:ℝ)≤k := by exact_mod_cast hx
  have yz : (k:ℝ)≤y := by exact_mod_cast hy
  nlinarith [mul_nonneg (sub_nonneg.mpr yz) (sub_nonneg.mpr l'),
    mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr u')]

private theorem select {a : ℕ→ℕ} (ha : IsGolomb2 a) (x y n : ℕ) (l : B a x<n) (h:n≤B a y) :
    ∃ k, a n=k ∧ x<k ∧ k≤y ∧ n≤B a k := by
  let H : ∃ k, n≤B a k := ⟨y,h⟩
  let k := Nat.find H
  have hk : n≤B a k := Nat.find_spec H
  have kx : x<k := lt_of_not_ge fun h => Nat.not_lt.mpr (hk.trans (bmono a h)) l
  have hp : 1≤k := by omega
  have lo : B a (k-1)<n := Nat.lt_of_not_ge (Nat.find_min H (show k-1<k by omega))
  exact ⟨k,ha.2.2 _ _ hp lo hk,kx,Nat.find_min' H h,hk⟩

private theorem real_frame {b d x y k n u : ℝ} (hb : 0<b) (hn : b≤n) (hd : b≤d)
    (hxy : x<y) (hx : x≤k) (hy : k≤y) (hu : 0≤u)
    (chord : (y-x)*(n-b) ≤ (k-x)*(d-b))
    (cap : (1+1/10000)*M b ≤ u) (left : u≤x)
    (right : u*(1393*b+577*(d-b)) ≤ y*(1393*b)) :
    (1+1/10000)*M n ≤ k := by
  let f := (n-b)/b
  let g := (d-b)/b
  let w := (k-x)/(y-x)
  have hden : 0<y-x := by linarith
  have f0 : 0≤f := div_nonneg (sub_nonneg.mpr hn) hb.le
  have g0 : 0≤g := div_nonneg (sub_nonneg.mpr hd) hb.le
  have w0 : 0≤w := div_nonneg (sub_nonneg.mpr hx) hden.le
  have w1 : w≤1 := (div_le_one hden).mpr (by linarith)
  have fg : f ≤ w*g := by
    dsimp [f,w,g]; field_simp
    nlinarith only [chord]
  have nr : n^r ≤ b^r*(1+(577/1393)*f) := by
    have eq : n=b*(1+f) := by dsimp [f]; field_simp; ring
    rw [eq,Real.mul_rpow hb.le (by linarith)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hb.le r)
    calc
      _ ≤ 1+r*f := rpow_one_add_le_one_add_mul_self (by linarith) (by linarith [GolombSeedCompare.r_range.1]) (by linarith [GolombSeedCompare.r_range.2])
      _ ≤ _ := by gcongr; exact GolombSeedCompare.r_range.2.le
  have endcap : u*(1+(577/1393)*g) ≤ y := by
    dsimp [g]; field_simp
    nlinarith only [right]
  have wc : (1-w)*x+w*y=k := by dsimp [w]; field_simp; ring
  have cc : 0≤c := by unfold c; positivity
  calc
    (1+1/10000)*M n ≤ ((1+1/10000)*M b)*(1+(577/1393)*f) := by
      unfold M
      rw [←mul_assoc]
      calc
        _ ≤ ((1+1/10000)*c)*(b^r*(1+(577/1393)*f)) :=
          mul_le_mul_of_nonneg_left nr (by positivity)
        _ = _ := by ring
    _ ≤ u*(1+(577/1393)*f) := mul_le_mul_of_nonneg_right cap (by positivity)
    _ ≤ u*(1+(577/1393)*(w*g)) := by gcongr
    _ = (1-w)*u+w*(u*(1+(577/1393)*g)) := by ring
    _ ≤ (1-w)*x+w*y := add_le_add (mul_le_mul_of_nonneg_left left (by linarith))
      (mul_le_mul_of_nonneg_left endcap w0)
    _ = k := wc

theorem segment {a : ℕ→ℕ} (ha : IsGolomb2 a) (x y u n : ℕ)
    (hb : 0<B a x) (hxy : x<y) (lo : B a x<n) (hi : n≤B a y)
    (num : (10001*143284)^1393*(B a x)^577 ≤ (10000*100000*u)^1393)
    (left : u≤x) (right : u*(1393*B a x+577*(B a y-B a x)) ≤ y*(1393*B a x)) :
    (1+1/10000)*M n ≤ (a n:ℝ) := by
  obtain ⟨k,hv,hx,hy,hk⟩ := select ha x y n lo hi
  rw [hv]
  have b := bmono a hxy.le
  have right' : (u:ℝ)*(1393*(B a x:ℝ)+577*((B a y:ℝ)-B a x)) ≤ y*(1393*(B a x:ℝ)) := by exact_mod_cast right
  apply real_frame (b:=(B a x:ℝ)) (d:=(B a y:ℝ)) (x:=x) (y:=y) (u:=u)
      (by exact_mod_cast hb) (by exact_mod_cast lo.le) (by exact_mod_cast b)
      (by exact_mod_cast hxy) (by exact_mod_cast hx.le) (by exact_mod_cast hy) (by positivity) _
      (GolombSeedCompare.from_integer hb num) (by exact_mod_cast left) right'
  have c := convex_B a x k y hx.le hy
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast hk) _) (sub_nonneg.mpr (by exact_mod_cast hxy.le) : (0:ℝ) ≤ y-x)).trans c

end GolombSeed

namespace GolombSeed
open OMA.S_oeis_a088519 GolombBand

theorem initial_band (a : ℕ→ℕ) (ha : IsGolomb2 a) :
    High a (1/10000) (2^54) (2^90) := by
  intro n lower upper
  have lo : 2^54≤n := by exact_mod_cast lower
  have hi : n≤2^90 := by exact_mod_cast upper
  have first : (points firstGrid).outerEndpoint < 2^54 := by decide +kernel
  have last : 2^90 ≤ (points finalGrid).outerEndpoint := by decide +kernel
  have bound : firstGrid≤finalGrid := by decide +kernel
  let H : ∃ k, firstGrid≤k ∧ n≤(points k).outerEndpoint := ⟨finalGrid,bound,hi.trans last⟩
  let k := Nat.find H
  have spec : firstGrid≤k ∧ n≤(points k).outerEndpoint := Nat.find_spec H
  have kmax : k≤finalGrid := Nat.find_min' H ⟨bound,hi.trans last⟩
  have strict : firstGrid<k := by
    rcases eq_or_lt_of_le spec.1 with eq|lt
    · exfalso; rw [←eq] at spec; omega
    · exact lt
  have prev : (points (k-1)).outerEndpoint < n := by
    have h := Nat.find_min H (show k-1<k by omega)
    by_contra! bad
    exact h ⟨by omega,bad⟩
  have slope := slope_valid (k-1) (by omega) (by omega)
  dsimp only [GolombSeed.slope] at slope
  rw [show k-1+1=k by omega] at slope
  obtain ⟨pos,_,inc,number,base,endpoint⟩ := slope
  have p := (points_valid ha (k-1) (by omega)).2.2.2
  have q := (points_valid ha k kmax).2.2.2
  have finish := spec.2
  rw [p] at prev pos
  rw [p,q] at endpoint
  rw [p] at number
  rw [q] at finish
  exact segment ha _ _ _ n pos inc prev finish number base endpoint
end GolombSeed

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088519.main) := by
  apply GolombCap.disproof_of_seed
  apply GolombSeed.initial_band
  exact GolombConstruction.valid_sequence
