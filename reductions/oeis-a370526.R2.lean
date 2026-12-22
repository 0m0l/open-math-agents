import OMAStatements.S_oeis_a370526

/-! Group the 3-free Fibonacci recurrence at divisions. The two estimates
below distinguish the frequency of an extra addition from the strength of
the following division. The height 4x+7y contracts if both estimates hold
at a common long prefix of an escaping orbit. -/
namespace OMA.R_oeis_a370526_R2
open Finset Filter OMA.S_oeis_a370526

private theorem geo {r : ℝ} (h : 0 ≤ r) (h' : r < 1) :
    HasSum (fun k : ℕ => r^(k+1)) (r/(1-r)) := by
  simpa [pow_succ,div_eq_mul_inv,mul_comm] using
    (hasSum_geometric_of_lt_one h h').mul_left r

/-- Exact mass and first scalar moment for either branch, indexed by exponent k+1. -/
theorem branch_weights :
    HasSum (fun k : ℕ => (1/3 : ℝ)^(k+1)) (1/2) ∧
    HasSum (fun k : ℕ => (1/9 : ℝ)^(k+1)) (1/8) := by
  constructor
  · convert geo (r:=1/3) (by norm_num) (by norm_num) using 1; norm_num
  · convert geo (r:=1/9) (by norm_num) (by norm_num) using 1; norm_num

/-- The mean of the two exact forward maps at their residue-class weights. -/
theorem block_first_moment (x y : ℝ) :
    HasSum (fun k : ℕ => (1/3 : ℝ)^(k+1)*(y+(x+y))) (x/2+y) ∧
    HasSum (fun k : ℕ => (1/3 : ℝ)^(k+1)*
      ((1/3 : ℝ)^(k+1)*(x+y)+(1/3 : ℝ)^(k+1)*(x+2*y))) (x/4+3*y/8) := by
  constructor
  · rw [show x/2+y=(1/2)*(y+(x+y)) by ring]
    exact branch_weights.1.mul_right _
  · rw [show x/4+3*y/8=(1/8)*((x+y)+(x+2*y)) by ring]
    apply (branch_weights.2.mul_right ((x+y)+(x+2*y))).congr
    intro S
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [show (1/9 : ℝ)=(1/3)*(1/3) by norm_num,mul_pow]
    ring

private theorem sum_shift (a : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ range t, a (i+1)) + a 0 = (∑ i ∈ range t, a i)+a t := by
  induction t with
  | zero => simp
  | succ t ih => simp only [sum_range_succ]; omega

/-- The exact drift certificate for a common good prefix. -/
theorem prefix_descent (X Y : ℕ → ℕ) (t : ℕ)
    (step : ∀ i, X (i+1) = if 3 ∣ X i+Y i then Y i else X i+Y i)
    (hA : 25*(∑ i ∈ range t, if 3 ∣ X i+Y i then 0 else 200*X i+91*Y i) ≤
      13*(∑ i ∈ range t, (200*X i+91*Y i)))
    (hB : 50*(∑ i ∈ range t, Y (i+1)) ≤
      13*(∑ i ∈ range t, if 3 ∣ X i+Y i then X i+Y i else X i+2*Y i)) :
    1250*(4*X t+7*Y t) + 125*(∑ i ∈ range t, X i) + 292*(∑ i ∈ range t, Y i) ≤
      1250*(4*X 0+7*Y 0) := by
  let z (i : ℕ) := if 3 ∣ X i+Y i then X i+Y i else X i+2*Y i
  let d (i : ℕ) := if 3 ∣ X i+Y i then 0 else 200*X i+91*Y i
  have split (i : ℕ) : 200*X (i+1)+91*z i = 91*X i+291*Y i+d i := by
    rw [step]; dsimp [d,z]; split <;> omega
  have tall := Finset.sum_congr (s₁:=range t) rfl (fun i _ => split i)
  change 25*(∑ i ∈ range t,d i) ≤ _ at hA
  change _ ≤ 13*(∑ i ∈ range t,z i) at hB
  simp only [sum_add_distrib, ← Finset.mul_sum] at tall hA
  have hx := sum_shift X t
  have hy := sum_shift Y t
  omega

private theorem pair_escape (x y : ℕ → ℕ) (h : Function.Injective (fun j => (x j,y j))) :
    Tendsto (fun i => x i+y i) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have fin : {p : ℕ × ℕ | p.1+p.2<B}.Finite := by
    apply ((Set.finite_lt_nat B).prod (Set.finite_lt_nat B)).subset
    rintro ⟨a,b⟩ hab
    change a+b<B at hab
    exact ⟨by change a<B; omega,by change b<B; omega⟩
  have he := h.tendsto_cofinite (fin.compl_mem_cofinite)
  rw [Nat.cofinite_eq_atTop] at he
  filter_upwards [he] with i hi
  change ¬ x i+y i<B at hi
  omega

private theorem strip_properties (s : ℕ) (hs : 0<s) :
    0<remove3 s ∧ ¬3 ∣ remove3 s := by
  have div : 3^padicValNat 3 s ∣ s := pow_padicValNat_dvd
  have pos : 0<remove3 s := Nat.div_pos (Nat.le_of_dvd hs div) (by positivity)
  refine ⟨pos,?_⟩
  intro dv
  have nonzero := one_le_padicValNat_of_dvd pos.ne' dv
  change 1 ≤ padicValNat 3 (s/3^padicValNat 3 s) at nonzero
  rw [padicValNat.div_pow div,Nat.sub_self] at nonzero
  omega

private theorem shifted (x y j i : ℕ) : b (b x y j) (b x y (j+1)) i = b x y (j+i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [b]
  | one => simp [b]
  | more k h0 h1 => simp only [b,h0,h1]; rfl

/-- On an escaping orbit, delayed blocks eventually use at most 52 percent
of the accumulated weight 200x+91y. The residue-law benchmark is one half. -/
def H1 : Prop := ∀ X Y : ℕ → ℕ,
    (∀ i, 0 < X i ∧ 0 < Y i ∧ ¬3 ∣ X i ∧ ¬3 ∣ Y i) →
    (∀ i, X (i+1) = (if 3 ∣ X i+Y i then Y i else X i+Y i) ∧
      Y (i+1) = remove3 (if 3 ∣ X i+Y i then X i+Y i else X i+2*Y i)) →
    Tendsto (fun i => X i+Y i) atTop atTop →
    ∀ᶠ t in atTop, 25*(∑ i ∈ range t, if 3 ∣ X i+Y i then 0 else 200*X i+91*Y i) ≤
      13*(∑ i ∈ range t, (200*X i+91*Y i))

/-- Infinitely often on an escaping orbit, the sum after the divisions is
at most 26 percent of the sum before them. The residue-law benchmark is one quarter. -/
def H2 : Prop := ∀ X Y : ℕ → ℕ,
    (∀ i, 0 < X i ∧ 0 < Y i ∧ ¬3 ∣ X i ∧ ¬3 ∣ Y i) →
    (∀ i, X (i+1) = (if 3 ∣ X i+Y i then Y i else X i+Y i) ∧
      Y (i+1) = remove3 (if 3 ∣ X i+Y i then X i+Y i else X i+2*Y i)) →
    Tendsto (fun i => X i+Y i) atTop atTop →
    ∃ᶠ t in atTop, 50*(∑ i ∈ range t, Y (i+1)) ≤
      13*(∑ i ∈ range t, if 3 ∣ X i+Y i then X i+Y i else X i+2*Y i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370526.main := by
  intro h1 h2 n k hn hk
  let a := b n k
  have pos (i : ℕ) : 0<a i := by
    induction i using Nat.twoStepInduction with
    | zero => exact hn
    | one => exact hk
    | more j h0 h1 => exact (strip_properties _ (add_pos h0 h1)).1
  have unit (j : ℕ) : ¬3 ∣ a (j+2) := (strip_properties _ (add_pos (pos j) (pos (j+1)))).2
  by_contra cyc
  have inj : Function.Injective (fun i => (a i,a (i+1))) := by
    have noeq (i j : ℕ) (lt : i<j) (eq : (a i,a (i+1))=(a j,a (j+1))) : False := by
      apply cyc
      refine ⟨i,j-i,by omega,?_⟩
      intro t ht
      have eq' := congrArg (fun z : ℕ × ℕ => b z.1 z.2 (t-i)) eq
      change b (b n k i) (b n k (i+1)) (t-i) = b (b n k j) (b n k (j+1)) (t-i) at eq'
      rw [shifted,shifted,show i+(t-i)=t by omega,show j+(t-i)=t+(j-i) by omega] at eq'
      exact eq'.symm
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact (noeq _ _ h eq).elim
    · exact h
    · exact (noeq _ _ h eq.symm).elim
  let tau : ℕ → ℕ := Nat.rec 2 (fun _ j => if 3 ∣ a j+a (j+1) then j+1 else j+2)
  have next (i : ℕ) : tau (i+1) = if 3 ∣ a (tau i)+a (tau i+1) then tau i+1 else tau i+2 := rfl
  have inc : StrictMono tau := strictMono_nat_of_lt_succ fun i => by rw [next]; split <;> omega
  have lo (i : ℕ) : 2 ≤ tau i := inc.monotone (Nat.zero_le i)
  let X (i : ℕ) := a (tau i)
  let Y (i : ℕ) := a (tau i+1)
  have uu (i : ℕ) : 0<X i ∧ 0<Y i ∧ ¬3 ∣ X i ∧ ¬3 ∣ Y i := by
    have := lo i
    exact ⟨pos _,pos _,by simpa [X,show tau i-2+2=tau i by omega] using unit (tau i-2),
      by simpa [Y,show tau i-1+2=tau i+1 by omega] using unit (tau i-1)⟩
  have step (i : ℕ) : X (i+1) = (if 3 ∣ X i+Y i then Y i else X i+Y i) ∧
      Y (i+1) = remove3 (if 3 ∣ X i+Y i then X i+Y i else X i+2*Y i) := by
    dsimp only [X,Y]
    rw [next]
    split
    · exact ⟨rfl,rfl⟩
    · rename_i nd
      have fx : remove3 (a (tau i)+a (tau i+1))=a (tau i)+a (tau i+1) := by
        simp [remove3,padicValNat.eq_zero_of_not_dvd nd]
      have two : a (tau i+2)=a (tau i)+a (tau i+1) := fx
      refine ⟨two,?_⟩
      change remove3 (a (tau i+1)+a (tau i+2)) = _
      rw [two]; congr 1; omega
  have esc : Tendsto (fun i => X i+Y i) atTop atTop := pair_escape X Y (inj.comp inc.injective)
  have good := ((h2 X Y uu step esc).and_eventually (h1 X Y uu step esc)).and_eventually
    (esc.eventually_gt_atTop (4*X 0+7*Y 0))
  obtain ⟨t,⟨hb,ha⟩,big⟩ := good.exists
  have := prefix_descent X Y t (fun i => (step i).1) ha hb
  omega

end OMA.R_oeis_a370526_R2
