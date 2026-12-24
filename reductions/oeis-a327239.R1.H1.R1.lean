import OMAReductions.R_oeis_a327239_R1
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A327239: an opposite-bias criterion. Neither parity needs a limiting mean.
namespace OMA.R_oeis_a327239_R1_H1_R1
open OMA.S_oeis_a327239 Finset Filter
open scoped Topology
noncomputable section

/-- Exclude simultaneous high even-index and low odd-index run lengths. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    2*((∑ i ∈ range m, kolakoski (2*i) : ℕ):ℝ) ≤ 3*m + δ*m ∨
    3*(m:ℝ) ≤ 2*((∑ i ∈ range m, kolakoski (2*i+1) : ℕ):ℝ) + δ*m

/-- Exclude the reverse orientation. Both allow arbitrary common drift. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    2*((∑ i ∈ range m, kolakoski (2*i+1) : ℕ):ℝ) ≤ 3*m + δ*m ∨
    3*(m:ℝ) ≤ 2*((∑ i ∈ range m, kolakoski (2*i) : ℕ):ℝ) + δ*m

lemma block_count (k : ℕ) :
    let C := Nat.count (fun i => kolakoski i = 1)
    let S (j : ℕ) := ∑ i ∈ range j, kolakoski i
    C (S (k+1)) = C (S k) + if k%2 = 0 then kolakoski k else 0 := by
  intro C S
  have step (j : ℕ) : C (j+1) = C j + if kolakoski j = 1 then 1 else 0 :=
    Nat.count_succ ..
  have b := OMA.R_oeis_a327239_R1.H2_holds k
  have first := b.2 0 (by rcases b.1 with h|h <;> omega)
  change kolakoski (S k + 0) = _ at first
  rw [add_zero] at first
  have e : S (k+1) = S k + kolakoski k := sum_range_succ ..
  rw [e]
  rcases b.1 with h|h
  · rw [h,step,first]
    by_cases a : k%2=0 <;> simp [a]
  · have second := b.2 1 (by omega)
    change kolakoski (S k + 1) = _ at second
    rw [h,show S k + 2 = S k + 1 + 1 by omega,step,step,second,first]
    by_cases a : k%2=0 <;> simp [a]

lemma bridge (m : ℕ) :
    let C := Nat.count (fun i => kolakoski i = 1)
    let E := ∑ i ∈ range m, kolakoski (2*i)
    let O := ∑ i ∈ range m, kolakoski (2*i+1)
    C (E+O) = E ∧ C (2*m) + E + O = 4*m ∧ 2*m ≤ E+O ∧ E+O ≤ 4*m := by
  let C := Nat.count (fun i => kolakoski i = 1)
  let S (j : ℕ) := ∑ i ∈ range j, kolakoski i
  have e (j : ℕ) : S (j+1) = S j + kolakoski j := sum_range_succ ..
  have f (j : ℕ) : C (S (j+1)) = C (S j) + if j%2 = 0 then kolakoski j else 0 :=
    block_count j
  have aux : S (2*m) = (∑ i ∈ range m, kolakoski (2*i)) +
      ∑ i ∈ range m, kolakoski (2*i+1) ∧
      C (S (2*m)) = ∑ i ∈ range m, kolakoski (2*i) := by
    induction m with
    | zero => simp [S,C]
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega, sum_range_succ, sum_range_succ,
        f,f,e,e,if_neg (by omega : ¬ (2*m+1)%2=0),if_pos (by omega : (2*m)%2=0)]
      omega
  have b : S (2*m) + C (2*m) = 2*(2*m) := OMA.R_oeis_a327239_R1.total OMA.R_oeis_a327239_R1.H2_holds (2*m)
  have u : C (2*m) ≤ 2*m := Nat.count_le _
  intro _F E O
  change C (E+O) = E ∧ C (2*m) + E + O = 4*m ∧ 2*m ≤ E+O ∧ E+O ≤ 4*m
  change S (2*m) = E+O ∧ C (S (2*m)) = E at aux
  rw [← aux.1]
  exact ⟨aux.2, by omega, by omega, by omega⟩

set_option maxHeartbeats 950000 in
lemma improve (h : H1) (g : H2) (c : ℝ) (cp : 0 < c)
    (prev : ∀ᶠ n : ℕ in atTop, |2*(Nat.count (fun i => kolakoski i = 1) n : ℝ)-n| ≤ c*n) :
    ∀ᶠ n : ℕ in atTop, |2*(Nat.count (fun i => kolakoski i = 1) n : ℝ)-n| ≤ c*(3/4)*n := by
  let C := Nat.count (fun i => kolakoski i = 1)
  let E (m : ℕ) := ∑ i ∈ range m, kolakoski (2*i)
  let O (m : ℕ) := ∑ i ∈ range m, kolakoski (2*i+1)
  let S (m : ℕ) := E m + O m
  have inc (m : ℕ) : 1 ≤ S (m+1)-S m ∧ S (m+1) ≤ S m + 4 ∧ E (m+1) ≤ E m+2 := by
    have a := (OMA.R_oeis_a327239_R1.H2_holds (2*m)).1
    have b := (OMA.R_oeis_a327239_R1.H2_holds (2*m+1)).1
    unfold S E O
    rw [sum_range_succ,sum_range_succ]
    omega
  have cover (n : ℕ) : ∃ m, S m ≤ n ∧ n < S (m+1) := by
    induction n with
    | zero =>
      have a : S 0 = 0 := by simp [S,E,O]
      exact ⟨0,by omega,by have := inc 0; omega⟩
    | succ n ih =>
      obtain ⟨m,a,b⟩ := ih
      by_cases e : n+1 < S (m+1)
      · exact ⟨m,by omega,e⟩
      · have := inc (m+1)
        exact ⟨m+1,by omega,by omega⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((h (c/4) (by positivity)).and (g (c/4) (by positivity))).and prev)
  obtain ⟨N,hN⟩ := exists_nat_gt (32/c)
  rw [div_lt_iff₀ cp] at hN
  filter_upwards [eventually_ge_atTop (4*M+4),eventually_ge_atTop N] with n hn hn'
  obtain ⟨m,s,t⟩ := cover n
  have a := bridge m
  have b := (bridge (m+1)).1
  change C (S m) = E m ∧ C (2*m)+E m+O m=4*m ∧ 2*m ≤ S m ∧ S m ≤ 4*m at a
  change C (S (m+1)) = E (m+1) at b
  have step := inc m
  have lo : C (S m) ≤ C n := Nat.count_monotone _ s
  have hi : C n ≤ C (S (m+1)) := Nat.count_monotone _ t.le
  have x : (n:ℝ) ≤ E m + (O m:ℝ) + 4 := by
    exact_mod_cast (show n ≤ E m + O m + 4 by change n ≤ S m + 4; omega)
  have y : (E m:ℝ) + O m ≤ n := by exact_mod_cast s
  have l : (E m:ℝ) ≤ C n := by exact_mod_cast (show E m ≤ C n by omega)
  have r : (C n:ℝ) ≤ E m + (2:ℝ) := by exact_mod_cast (show C n ≤ E m+2 by omega)
  have u : (C (2*m):ℝ) + E m + O m = 4*m := by exact_mod_cast a.2.1
  have v : c*(2*m) ≤ c*n := mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show 2*m ≤ n by omega)) cp.le
  have large : 32 < (n:ℝ)*c := hN.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hn') cp.le)
  have old := (hM (2*m) (by omega)).2
  rw [abs_le] at old
  push_cast at old
  change -(c*(2*(m:ℝ))) ≤ 2*(C (2*m):ℝ)-2*m ∧ _ at old
  have p := (hM m (by omega)).1
  change (2*(E m:ℝ) ≤ 3*m+c/4*m ∨ 3*(m:ℝ) ≤ 2*(O m:ℝ)+c/4*m) ∧
    (2*(O m:ℝ) ≤ 3*m+c/4*m ∨ 3*(m:ℝ) ≤ 2*(E m:ℝ)+c/4*m) at p
  change |2*(C n:ℝ)-n| ≤ _
  rw [abs_le]
  constructor
  · rcases p.2 with z|z <;> linarith only [z,old,u,v,large,l,x]
  · rcases p.1 with z|z <;> linarith only [z,old,u,v,large,r,y]

theorem main : H1 → H2 → OMA.R_oeis_a327239_R1.H1 := by
  intro h g
  let C := Nat.count (fun i => kolakoski i = 1)
  have iter (k : ℕ) : ∀ᶠ n : ℕ in atTop, |2*(C n:ℝ)-n| ≤ (3/4:ℝ)^k*n := by
    induction k with
    | zero =>
      filter_upwards with n
      have a : (C n:ℝ) ≤ n := by exact_mod_cast (show C n ≤ n from Nat.count_le _)
      have b : (0:ℝ) ≤ C n := by positivity
      rw [pow_zero,one_mul,abs_le]
      constructor <;> linarith
    | succ k ih =>
      rw [pow_succ]
      exact improve h g _ (by positivity) ih
  rw [OMA.R_oeis_a327239_R1.H1,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).eventually (gt_mem_nhds he) |>.exists
  filter_upwards [iter k,eventually_gt_atTop 0] with n a hn
  have p : (0:ℝ) < n := by positivity
  have b := a.trans_lt (mul_lt_mul_of_pos_right hk p)
  change dist ((C n:ℝ)/n) (1/2) < ε
  rw [Real.dist_eq,abs_lt]
  rw [abs_lt] at b
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ p]; nlinarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ p]; nlinarith

end
end OMA.R_oeis_a327239_R1_H1_R1
