import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Acelogic
namespace StripSignPacking
open Finset Polynomial
open scoped BigOperators
noncomputable section

abbrev Word (n : ℕ) := Fin n → Fin 7
private def c := Real.cos (Real.pi/7)
private def β := 1/(2*c)
private def A := (2*β-1)/(1+2*β)
private def B := (1-2*β^2)/(1+2*β^2)

private theorem c_pos : 0<c := Real.cos_pos_of_mem_Ioo
  ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
private def P (x : ℝ) := 8*x^3-4*x^2-4*x+1

private theorem c_cubic : 8*c^3-4*c^2-4*c+1=0 := by
  let u := Real.pi/7
  have e : Real.cos (3*u) = -Real.cos (2*(2*u)) := by
    rw [show 3*u=Real.pi-2*(2*u) by dsimp [u]; ring,Real.cos_pi_sub]
  rw [Real.cos_three_mul,Real.cos_two_mul,Real.cos_two_mul] at e
  have r : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by dsimp [c,u] at *; linear_combination e
  exact (mul_eq_zero.mp r).resolve_left (by linarith [c_pos])

private theorem mono {x y : ℝ} (hx : 7/10≤x) (xy : x≤y) : P x≤P y := by
  have hy := hx.trans xy
  have factor : 0≤8*x^2+8*x*y+8*y^2-4*x-4*y-4 := by
    nlinarith [sq_nonneg (x-7/10),sq_nonneg (y-7/10),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have h := mul_nonneg (sub_nonneg.mpr xy) factor
  unfold P
  nlinarith only [h]

private theorem c_interval : 90096886/100000000 < c ∧ c < 90096888/100000000 := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (x:=Real.pi/7) (y:=Real.pi/4)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_four] at hcos
  have root : P c=0 := c_cubic
  have lo : 7/10 ≤ c := by
    have sr : 7/10 ≤ Real.sqrt 2 / 2 := by
      nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    exact sr.trans hcos
  constructor
  · by_contra! bad
    have h := mono lo bad
    norm_num [root,P] at h
    linarith [c_cubic]
  · by_contra! bad
    have h := mono (by norm_num : (7/10:ℝ)≤90096888/100000000) bad
    norm_num [root,P] at h
    linarith [c_cubic]

private theorem beta_interval : 5549581/10000000 < β ∧ β < 5549582/10000000 := by
  have pos : 0<2*c := by linarith [c_pos]
  rw [β,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor <;> linarith [c_interval.1,c_interval.2]


private theorem strip_margins : 1/25+1/90 ≤ A ∧ 23/100 ≤ B := by
  obtain ⟨lo,hi⟩ := beta_interval
  have bp : 0≤β := by linarith
  have sqhi := pow_le_pow_left₀ bp hi.le 2
  have ap : 0<1+2*β := by linarith
  have bpos : 0<1+2*β^2 := by positivity
  unfold A B
  rw [le_div_iff₀ ap,le_div_iff₀ bpos]
  constructor <;> linarith

private def miss (a y : Fin 7) (s : Bool) : ℕ :=
  if y=a ∨ y=(if s then a+1 else a-1) then 0 else 1

private def misses {n} (a y : Word n) (s : Fin n → Bool) := ∑ i, miss (a i) (y i) (s i)
private def endpoints {n} (a y : Word n) := #{i | a i ≠ y i}

private theorem letter_triangle : ∀ a x y : Fin 7, ∀ s : Bool,
    (if x-y=2 ∨ x-y= -2 then 1 else 0) ≤ miss a x s + miss a y s := by decide

private lemma natfilter {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  simp only [Finset.card_filter]

private theorem opposite_bound {n} (a x y : Word n) (s : Fin n → Bool) :
    #{i | x i-y i=2 ∨ x i-y i= -2} ≤ misses a x s + misses a y s := by
  unfold misses
  rw [←sum_add_distrib,natfilter]
  exact sum_le_sum fun i _ => letter_triangle (a i) (x i) (y i) (s i)

private theorem two_sides : ∀ a y : Fin 7, a≠y → (a=y+1 ∨ a=y-1) →
    (miss a y false=0 ∧ miss a y true=1) ∨ (miss a y false=1 ∧ miss a y true=0) := by decide

private theorem letter_sum (a y : Fin 7) (h : a=y ∨ a=y+1 ∨ a=y-1) :
    (∑ s : Bool, (X:ℕ[X])^(miss a y s)) = if a=y then C 2 else 1+X := by
  by_cases eq : a=y
  · subst y; simp [miss]
  · rw [if_neg eq,Fintype.sum_bool]
    rcases two_sides a y eq (h.resolve_left eq) with ⟨hf,ht⟩ | ⟨hf,ht⟩ <;> simp [hf,ht,add_comm]

private theorem face_enumerator {n} (a y : Word n) (near : ∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1) :
    (∑ s : Fin n → Bool, (X:ℕ[X])^(misses a y s)) =
      C (2^(n-endpoints a y)) * (1+X)^(endpoints a y) := by
  classical
  have step (i : Fin n) := letter_sum (a i) (y i) (near i)
  simp_rw [misses,←Finset.prod_pow_eq_pow_sum]
  rw [←Fintype.prod_sum (fun i (s : Bool) => (X:ℕ[X])^(miss (a i) (y i) s))]
  simp_rw [step]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const,←map_pow]
  have partition := Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Fin n))) (fun i => a i=y i)
  simp only [card_univ,Fintype.card_fin] at partition
  unfold endpoints
  have part : (univ.filter fun i => a i=y i).card + (univ.filter fun i => a i≠y i).card = n := partition
  rw [Nat.eq_sub_of_add_eq part]

theorem ball_volume {n} (a y : Word n) (near : ∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1) (t : ℕ) :
    (univ.filter fun s : Fin n → Bool => misses a y s ≤ t).card =
      2^(n-endpoints a y)*∑ k∈range (t+1), (endpoints a y).choose k := by
  have poly := face_enumerator a y near
  have coeff (k : ℕ) := congrArg (fun P : ℕ[X] => P.coeff k) poly
  have row (k : ℕ) : (∑ s : Fin n → Bool, if k=misses a y s then 1 else 0) =
      2^(n-endpoints a y)*(endpoints a y).choose k := by
    simpa only [finsetSum_coeff,coeff_X_pow,coeff_C_mul,coeff_one_add_X_pow,Nat.cast_id] using coeff k
  rw [mul_sum]
  simp_rw [←row]
  rw [sum_comm,natfilter]
  apply sum_congr rfl
  intro s _
  simp [Finset.sum_ite_eq']

theorem budgets {n} (a : Word n) (T : Finset (Word n))
    (inside : ∀ y∈T,∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1)
    (strip : ∀ u∈T,∀ v∈T,u≠v →
      |(#{i | u i-v i=2 ∨ u i-v i= -2}:ℝ)-A*n-B*#{i | u i=v i}| < (n:ℝ)/90)
    (U : Finset (Word n)) (sub : U⊆T) (r : Word n → ℕ)
    (safe : ∀ x∈U,∀ y∈U,x≠y → (r x+r y:ℝ) ≤ (n:ℝ)/25+23/100*#{i | x i=y i}) :
    ∑ y∈U, 2^(n-endpoints a y)*∑ l∈range (r y+1), (endpoints a y).choose l ≤ 2^n := by
  classical
  let ball (y : Word n) := univ.filter fun s : Fin n → Bool => misses a y s ≤ r y
  have volume : ∀ y∈U,(ball y).card = 2^(n-endpoints a y)*∑ l∈range (r y+1), (endpoints a y).choose l :=
    fun y hy => ball_volume a y (inside y (sub hy)) (r y)
  have disj : (U:Set (Word n)).PairwiseDisjoint ball := by
    intro x hx y hy ne
    rw [Function.onFun,Finset.disjoint_left]
    intro s hs hs'
    have hxball := (mem_filter.mp hs).2
    have hyball := (mem_filter.mp hs').2
    have tri := opposite_bound a x y s
    have le : #{i | x i-y i=2 ∨ x i-y i= -2} ≤ r x+r y := by omega
    have limit := safe x hx y hy ne
    have lower := (abs_lt.mp (strip x (sub hx) y (sub hy) ne)).1
    have am := mul_le_mul_of_nonneg_right strip_margins.1 (Nat.cast_nonneg n : (0:ℝ)≤n)
    have bm := mul_le_mul_of_nonneg_right strip_margins.2 (Nat.cast_nonneg #{i | x i=y i} : (0:ℝ)≤_)
    have radius : (#{i | x i-y i=2 ∨ x i-y i= -2}:ℝ) ≤ r x+r y := by exact_mod_cast le
    linarith
  rw [←sum_congr rfl volume,←card_biUnion disj]
  simpa using card_le_univ (U.biUnion ball)

/-- The overlapping endpoints of two words either agree or are opposite. -/
private theorem endpoint_pair : ∀ a x y : Fin 7,
    (a=x ∨ a=x+1 ∨ a=x-1) → (a=y ∨ a=y+1 ∨ a=y-1) →
    (if a≠x then 1 else 0) + (if a≠y then 1 else 0) ≤
    1+(if x-y=2 ∨ x-y= -2 then 1 else 0)+(if x=y then 1 else 0 : ℕ) := by decide

private theorem endpoints_overlap {n} (a x y : Word n)
    (hx : ∀ i,a i=x i ∨ a i=x i+1 ∨ a i=x i-1)
    (hy : ∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1) :
    endpoints a x + endpoints a y ≤ n + #{i | x i-y i=2 ∨ x i-y i= -2} + #{i | x i=y i} := by
  have point := sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _ =>
    endpoint_pair (a i) (x i) (y i) (hx i) (hy i))
  simpa only [endpoints,natfilter,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_id] using point

private theorem fixed_at_opposite : ∀ a x y : Fin 7, (a=y ∨ a=y+1 ∨ a=y-1) →
    (x-y=2 ∨ x-y= -2) → a≠x := by decide

theorem many_endpoints {n} (a : Word n) (T : Finset (Word n))
    (inside : ∀ y∈T,∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1)
    (strip : ∀ u∈T,∀ v∈T,u≠v →
      |(#{i | u i-v i=2 ∨ u i-v i= -2}:ℝ)-A*n-B*#{i | u i=v i}| < (n:ℝ)/90)
    (u : Word n) (hu : u∈T) (ht : 1<T.card) : n/25 < endpoints a u := by
  obtain ⟨v,hv,ne⟩ := exists_mem_ne ht u
  have lower := (abs_lt.mp (strip u hu v hv ne.symm)).1
  have am := mul_le_mul_of_nonneg_right strip_margins.1 (Nat.cast_nonneg n : (0:ℝ)≤n)
  have bpos : 0≤B := le_trans (by norm_num) strip_margins.2
  have bm := mul_nonneg bpos (Nat.cast_nonneg #{i | u i=v i} : (0:ℝ)≤_)
  have de : #{i | u i-v i=2 ∨ u i-v i= -2} ≤ endpoints a u := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i, fixed_at_opposite (a i) (u i) (v i) (inside v hv i) (mem_filter.mp hi).2⟩
  have dr : (#{i | u i-v i=2 ∨ u i-v i= -2}:ℝ) ≤ endpoints a u := by exact_mod_cast de
  have le : (25:ℝ)*(n/25:ℕ)≤n := by exact_mod_cast Nat.mul_div_le n 25
  have out : (n/25:ℕ) < (endpoints a u:ℝ) := by linarith
  exact_mod_cast out

/-- A single word-dependent radius profile, without separating words by weight. -/
theorem endpoint_radii {n} (a : Word n) (T : Finset (Word n))
    (inside : ∀ y∈T,∀ i,a i=y i ∨ a i=y i+1 ∨ a i=y i-1)
    (strip : ∀ u∈T,∀ v∈T,u≠v →
      |(#{i | u i-v i=2 ∨ u i-v i= -2}:ℝ)-A*n-B*#{i | u i=v i}| < (n:ℝ)/90) :
    ∑ y∈T, 2^(n-endpoints a y)*∑ l∈range (endpoints a y/27+1), (endpoints a y).choose l ≤ 2^n := by
  apply budgets a T inside strip T Subset.rfl (fun y => endpoints a y/27)
  intro u hu v hv ne
  have bp : 0<β := lt_trans (by norm_num) beta_interval.1
  have amax : A≤1/16 := by
    unfold A
    rw [div_le_iff₀ (by linarith : 0<1+2*β)]
    linarith [beta_interval.2]
  have bmax : B≤1 := by
    unfold B
    rw [div_le_iff₀ (by positivity : 0<1+2*β^2)]
    nlinarith [sq_nonneg β]
  have ha := mul_le_mul_of_nonneg_right amax (Nat.cast_nonneg n : (0:ℝ)≤n)
  have hb := mul_le_mul_of_nonneg_right bmax (Nat.cast_nonneg #{i | u i=v i} : (0:ℝ)≤_)
  have z : (0:ℝ)≤#{i | u i=v i} := by positivity
  have upper := (abs_lt.mp (strip u hu v hv ne)).2
  have overlap : (endpoints a u:ℝ)+endpoints a v ≤ (n:ℝ)+#{i | u i-v i=2 ∨ u i-v i= -2}+#{i | u i=v i} :=
    by exact_mod_cast endpoints_overlap a u v (inside u hu) (inside v hv)
  have floor (y : Word n) : (27:ℝ)*(endpoints a y/27:ℕ) ≤ endpoints a y :=
    by exact_mod_cast Nat.mul_div_le (endpoints a y) 27
  linarith [floor u,floor v]

end
end StripSignPacking

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n
  dsimp only
  intro a T inside strip
  refine ⟨StripSignPacking.many_endpoints a T inside strip,StripSignPacking.endpoint_radii a T inside strip,?_⟩
  exact StripSignPacking.budgets a T inside strip
