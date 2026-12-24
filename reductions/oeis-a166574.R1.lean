import OMAStatements.S_oeis_a166574
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A166574. An exact count on each doubled prime gap, including (4,6].
namespace OMA.R_oeis_a166574_R1
open OMA.S_oeis_a166574 Filter Finset Asymptotics
open scoped Topology Classical
noncomputable section

/-- Cancellation of symmetric second differences of the ordinary
prime counting function, on the mesh of doubled consecutive primes. -/
def H1 : Prop :=
  let P := Nat.nth Nat.Prime
  let C (x : ℕ) : ℝ := Nat.primeCounting x
  Tendsto (fun m : ℕ => (∑ j ∈ range m, (2*C (P j+P (j+1)) -
    C (2*P j) - C (2*P (j+1)))) / m) atTop (𝓝 0)

/-- Only the doubling estimate along primes is needed for interpolation. -/
def H2 : Prop :=
  Tendsto (fun m : ℕ => (Nat.primeCounting (2*Nat.nth Nat.Prime m):ℝ)/m)
    atTop (𝓝 2)

/-- The exact cell identity, proved below. -/
def H3 : Prop :=
  ∀ j : ℕ, let p := Nat.nth Nat.Prime j
           let q := Nat.nth Nat.Prime (j+1)
           A (2*q) + Nat.primeCounting (2*p) = A (2*p) + Nat.primeCounting (p+q)

lemma count_eq (x : ℕ) : A x = ((range (x+1)).filter IsTerm).card := by
  have e : {r : ℕ | r ≤ x ∧ IsTerm r} = ↑((range (x+1)).filter IsTerm) := by
    ext
    simp
  rw [A,e,Set.ncard_coe_finset]

lemma count_P (x : ℕ) :
    Nat.primeCounting x = ((range (x+1)).filter Nat.Prime).card :=
  Nat.count_eq_card_filter_range Nat.Prime (x+1)

lemma step_count (F : ℕ → Prop) [DecidablePred F] (a b : ℕ) (le : a ≤ b) :
    ((range (b+1)).filter F).card = ((range (a+1)).filter F).card +
      ((Ioc a b).filter F).card := by
  let U := (range (a+1)).filter F
  let V := (Ioc a b).filter F
  have dis : Disjoint U V := disjoint_left.mpr fun k u v =>
    ((mem_Ioc.mp (mem_filter.mp v).1).1).not_ge
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp u).1))
  have e : (range (b+1)).filter F = U ∪ V := by
    ext k
    simp only [U,V,mem_union,mem_filter,mem_Ioc,mem_range]
    by_cases h : F k <;> simp [h]
    omega
  rw [e,card_union_of_disjoint dis]

theorem H3_holds : H3 := by
  intro j p q
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pp : p.Prime := Nat.prime_nth_prime j
  have pq : q.Prime := Nat.prime_nth_prime (j+1)
  have lt : p < q := inc (Nat.lt_succ_self j)
  have gap (k : ℕ) (l : p < k) (u : k < q) (a : k.Prime) : False := by
    have r := Nat.nth_count a
    rw [← r] at l u
    have i : j < Nat.count Nat.Prime k := inc.lt_iff_lt.mp l
    have t : Nat.count Nat.Prime k < j+1 := inc.lt_iff_lt.mp u
    omega
  have e : (Ioc (2*p) (2*q)).filter IsTerm = (Ioc (2*p) (p+q)).filter Nat.Prime := by
    ext r
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨l,u⟩,a,b,k,pa,pb,ab,empty,ak,kb,eq,pr⟩
      have first : a = p := by
        rcases lt_trichotomy a p with h|h|h
        · have : b ≤ p := by by_contra! v; exact empty p h v pp
          omega
        · exact h
        · have : q ≤ a := by by_contra! v;exact gap a h v pa
          omega
      have last : b ≤ q := by by_contra! v;exact empty q (by omega) v pq
      exact ⟨⟨l,by omega⟩,pr⟩
    · rintro ⟨⟨l,u⟩,pr⟩
      exact ⟨⟨l,by omega⟩,p,q,r-p,pp,pq,lt,gap,by omega,by omega,by omega,pr⟩
  rw [count_eq,count_eq,count_P,count_P,step_count IsTerm (2*p) (2*q) (by omega),
    step_count Nat.Prime (2*p) (p+q) (by omega),e]
  omega

lemma shift (f : ℕ → ℕ) (D : ℕ → ℕ) (c : ℝ)
    (h : Tendsto (fun m : ℕ => (f (D m):ℝ)/m) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => (f (D (m+1)):ℝ)/m) atTop (𝓝 c) := by
  have u := (tendsto_add_atTop_iff_nat 1).mpr h
  have t := u.mul ((tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop)
  rw [add_zero,mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.inv_apply,Nat.cast_add,Nat.cast_one]
  field_simp

lemma interpolate (D : ℕ → ℕ) (hd : StrictMono D)
    (h : Tendsto (fun m : ℕ => (A (D m):ℝ)/m) atTop (𝓝 1))
    (g : Tendsto (fun m : ℕ => (Nat.primeCounting (D m):ℝ)/m) atTop (𝓝 2)) :
    Tendsto (fun x : ℕ => (A x:ℝ) / (Nat.primeCounting x / 2 : ℝ)) atTop (𝓝 1) := by
  let C := Nat.primeCounting
  have am : Monotone A := by
    intro x y le
    rw [count_eq,count_eq]
    exact card_le_card (filter_subset_filter _ (range_mono (by omega)))
  have cm : Monotone C := by
    intro x y le
    unfold C
    rw [count_P,count_P]
    exact card_le_card (filter_subset_filter _ (range_mono (by omega)))
  have lo := h.div ((shift C D 2 g).div_const 2) (by norm_num)
  have hi := (shift A D 1 h).div (g.div_const 2) (by norm_num)
  norm_num only [show (2:ℝ)/2=1 by norm_num,div_one] at lo hi
  rw [Metric.tendsto_nhds] at lo hi ⊢
  intro ε he
  have pos := g.eventually_const_lt (show (0:ℝ)<2 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((lo ε he).and (hi ε he)).and
    (pos.and (eventually_gt_atTop 0)))
  filter_upwards [eventually_ge_atTop (D N)] with x hx
  have ex : ∃ n, x < D n := (hd.tendsto_atTop.eventually (eventually_gt_atTop x)).exists
  obtain ⟨m,l,u⟩ : ∃ m, D m ≤ x ∧ x < D (m+1) := by
    have gt := Nat.find_spec ex
    have a : N < Nat.find ex := hd.lt_iff_lt.mp (hx.trans_lt gt)
    refine ⟨Nat.find ex - 1,not_lt.mp (Nat.find_min ex (by omega)),?_⟩
    rwa [Nat.sub_add_cancel (by omega)]
  have nm : N ≤ m := by
    have : N < m+1 := hd.lt_iff_lt.mp (hx.trans_lt u)
    omega
  obtain ⟨⟨ll,uu⟩,pp,mp⟩ := hN m nm
  have cp : 0 < (C (D m):ℝ) := (div_pos_iff_of_pos_right (by positivity : (0:ℝ) < m)).mp pp
  have bound (a b : ℕ) :
      (a:ℝ)/m / ((b:ℝ)/m/2) = a / ((b:ℝ)/2) := by
    rw [div_right_comm (b:ℝ) (m:ℝ) 2,div_div_div_cancel_right₀ (by positivity : (m:ℝ) ≠ 0)]
  simp only [Pi.div_apply] at ll uu
  rw [Real.dist_eq,bound,abs_lt] at ll uu
  rw [Real.dist_eq,abs_lt]
  have c1 : (C (D m):ℝ) ≤ C x := by exact_mod_cast cm l
  have c2 : (C x:ℝ) ≤ C (D (m+1)) := by exact_mod_cast cm u.le
  have a1 : (A (D m):ℝ) ≤ A x := by exact_mod_cast am l
  have a2 : (A x:ℝ) ≤ A (D (m+1)) := by exact_mod_cast am u.le
  change -ε < (A x:ℝ)/(C x/2:ℝ)-1 ∧ (A x:ℝ)/(C x/2:ℝ)-1 < ε
  constructor
  · apply ll.1.trans_le
    gcongr
    linarith
  · apply lt_of_le_of_lt _ uu.2
    gcongr

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a166574.main := by
  intro balance doubling formula
  let P := Nat.nth Nat.Prime
  let C (x : ℕ) : ℝ := Nat.primeCounting x
  let D (m : ℕ) := 2*P m
  let B (j : ℕ) := 2*C (P j+P (j+1)) - C (D j) - C (D (j+1))
  let K : ℝ := 2*(A (D 0):ℝ) - C (D 0)
  have identity (m : ℕ) : (∑ j ∈ range m, B j) + K = 2*(A (D m):ℝ) - C (D m) := by
    induction m with
    | zero => simp [K]
    | succ m ih =>
      rw [sum_range_succ]
      have f : (A (D (m+1)):ℝ) + C (D m) = (A (D m):ℝ) + C (P m + P (m+1)) := by
        unfold C
        exact_mod_cast formula m
      rw [show B m = 2*C (P m+P (m+1)) - C (D m) - C (D (m+1)) from rfl]
      linarith
  have a : Tendsto (fun m : ℕ => (A (D m):ℝ)/m) atTop (𝓝 1) := by
    change Tendsto (fun m : ℕ => (∑ j ∈ range m, B j) / m) atTop (𝓝 0) at balance
    change Tendsto (fun m : ℕ => C (D m)/m) atTop (𝓝 2) at doubling
    have van := (tendsto_const_nhds (x:=K)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    have t := ((balance.add van).add doubling).div_const 2
    norm_num at t
    apply t.congr'
    filter_upwards with m
    rw [← add_div,identity]
    ring
  have inc : StrictMono D := fun _ _ h =>
    Nat.mul_lt_mul_of_pos_left ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) h) (by decide)
  refine (isEquivalent_iff_tendsto_one ?_).mpr (interpolate D inc a doubling)
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with x hx
  exact (by positivity : 0 < (Nat.primeCounting x:ℝ)/2).ne'

end
end OMA.R_oeis_a166574_R1
