import OMAStatements.S_mo_82594

/-!
Source: https://mathoverflow.net/questions/82594
Credit: @Cameron-Lyons (Codex)

First check the signs and parity in a signed smooth presentation.
Then show all generators and both closure operations preserve the
conditions. Conversely, reduce the leading coefficient to one using
projective spaces. For dimension at least two, match the leading pair
and force the next pair of the residual polynomial to have the right
signs. In dimension one use a nodal curve and isolated points.
-/

namespace OMA.S_mo_82594
noncomputable section
open Polynomial Finset
open scoped Classical



theorem pure_zero (n : ℕ) (h : ℕ → ℕ → ℕ) (k : ℕ) (hk : 2*n ≤ k) :
    (pureTerm n h).coeff k = if k = 2*n then 1 else 0 := by
  simp only [pureTerm,coeff_add,coeff_X_pow,finsetSum_coeff]
  have diag : (∑ i ∈ range n, (monomial (2*i) (h i i : ℤ)).coeff k) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [coeff_monomial,if_neg (by have := mem_range.mp hi; omega)]
  rw [diag,add_zero]
  suffices (∑ j ∈ range (n+1), ∑ i ∈ range j,
      (monomial (i+j) (2*(h i j : ℤ))).coeff k) = 0 by rw [this,add_zero]
  apply sum_eq_zero
  intro j hj
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hj
  have := mem_range.mp hi
  rw [coeff_monomial,if_neg (by omega)]

theorem pure_even (n : ℕ) (h : ℕ → ℕ → ℕ) (k : ℕ) :
    Even ((pureTerm n h).coeff (2*k+1)) := by
  simp only [pureTerm,coeff_add,coeff_X_pow,finsetSum_coeff]
  apply Even.add
  · apply Even.add
    · rw [if_neg (by omega)]
      exact Even.zero
    · apply even_sum
      intro i hi
      rw [coeff_monomial,if_neg (by omega)]
      exact Even.zero
  · apply even_sum
    intro j hj
    apply even_sum
    intro i hi
    rw [coeff_monomial]
    split
    · exact even_two_mul _
    · exact Even.zero

theorem pure_pos (n : ℕ) (h : ℕ → ℕ → ℕ) (k : ℕ) :
    0 ≤ (pureTerm n h).coeff k := by
  simp only [pureTerm,coeff_add,coeff_X_pow,finsetSum_coeff,coeff_monomial]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · split <;> omega
  · apply sum_nonneg
    intro i _
    split <;> omega
  · apply sum_nonneg
    intro j _
    apply sum_nonneg
    intro i _
    split <;> omega

theorem allowed (P : ℤ[X]) (hP : presented P) : admissible P := by
  rcases hP with rfl|⟨n,m,h,d,z,f,hz,rfl⟩
  · exact Or.inl rfl
  refine Or.inr ⟨n,?_⟩
  have hf (i : Fin m) (j : ℕ) (hj : 2*n ≤ j+1) :
      0 ≤ (C (z i) * pureTerm (d i) (f i)).coeff j := by
    rw [coeff_C_mul]
    obtain ⟨hd,hzd⟩ := hz i
    rcases eq_or_lt_of_le hd with he|he
    · exact mul_nonneg (hzd he) (pure_pos _ _ _)
    rw [pure_zero _ _ _ (by omega),if_neg (by omega),mul_zero]
  refine ⟨?_,?_,?_,?_⟩
  · rw [coeff_add,finsetSum_coeff,pure_zero _ _ _ le_rfl,if_pos rfl]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => hf i _ (by omega))
  · intro j hj
    rw [coeff_add,finsetSum_coeff,pure_zero _ _ _ (le_of_lt hj), if_neg (by omega),zero_add]
    apply sum_eq_zero
    intro i _
    have := (hz i).1
    rw [coeff_C_mul,pure_zero _ _ _ (by omega),if_neg (by omega),mul_zero]
  · intro k
    rw [coeff_add,finsetSum_coeff]
    refine (pure_even _ _ _).add (even_sum _ ?_)
    intro i _
    rw [coeff_C_mul]
    exact (pure_even _ _ _).mul_left _
  · intro k hk
    rw [coeff_add,finsetSum_coeff]
    exact add_nonneg (pure_pos _ _ _) (sum_nonneg fun i _ => hf i _ (by omega))

theorem cone_low (P : ℤ[X]) : (cone P).coeff 0 = 1 ∧ (cone P).coeff 1 = 0 := by
  simp [cone,coeff_X_pow_mul',coeff_one]

theorem cone_high (P : ℤ[X]) (i : ℕ) : (cone P).coeff (i+2) = P.coeff i := by
  rw [cone,coeff_add,coeff_X_pow_mul,coeff_one,if_neg (by omega), zero_add]

theorem oddCone (P : ℤ[X]) (ho : ∀ k, Even (P.coeff (2*k+1))) (k : ℕ) :
    Even ((cone P).coeff (2*k+1)) := by
  cases k with
  | zero => rw [show 2*0+1 = 1 by rfl,(cone_low P).2];exact Even.zero
  | succ j =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega,cone_high]
    exact ho j

theorem cone_shape {n : ℕ} {P : ℤ[X]} (h : shape n P) : shape (n+1) (cone P) := by
  obtain ⟨ht,hz,ho,hn⟩ := h
  refine ⟨?_,?_,oddCone P ho,?_⟩
  · rw [show 2*(n+1) = 2*n+2 by omega,cone_high]; exact ht
  · intro j hj
    rw [show j = j-2+2 by omega,cone_high]
    exact hz _ (by omega)
  · rintro (_|k) he
    · exact le_of_eq (cone_low P).2.symm
    · rw [show 2*(k+1)+1 = 2*k+1+2 by omega,cone_high]
      exact hn k (by omega)

theorem join_le {m n : ℕ} {P Q : ℤ[X]} (hP : shape n P) (hQ : shape m Q)
    (hm : m ≤ n) : shape n (P+Q) := by
  obtain ⟨ht,hz,ho,hn⟩ := hP
  obtain ⟨ht',hz',ho',hn'⟩ := hQ
  refine ⟨?_,?_,?_,?_⟩
  · rw [coeff_add]
    rcases eq_or_lt_of_le hm with e|e
    · subst m;exact add_pos ht ht'
    rw [hz' _ (by omega),add_zero];exact ht
  · intro j hj
    rw [coeff_add,hz _ hj,hz' _ (by omega),add_zero]
  · intro k
    rw [coeff_add]
    exact (ho k).add (ho' k)
  · intro k hk
    rw [coeff_add]
    refine add_nonneg (hn _ hk) ?_
    rcases eq_or_lt_of_le hm with e|e
    · exact hn' _ (by omega)
    rw [hz' _ (by omega)]

theorem point_shape : shape 0 1 := by
  simp only [shape,coeff_one]
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro i hi; exact if_neg (by omega)
  · intro k; rw [if_neg (by omega)];exact Even.zero
  · intro k hk;omega

theorem nodes_normal (g r : ℕ) :
    nodal g r = X^2 + C (2*(g : ℤ))*X^1 + C (1-(r : ℤ)) := by
  rw [nodal,curve,map_sub,map_one];ring

theorem pinch_normal (g m : ℕ) (hm : 2*g+1 ≤ m) :
    pinched g m = X^4 + C (2*(g : ℤ))*X^3 + C (2-(m : ℤ))*X^2 +
      C (2*(1-(g : ℤ)-m))*X^1 + C (1+(m : ℤ)) := by
  unfold pinched curve
  rw [Nat.cast_sub (by omega : 1 ≤ 2*g+m)]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,
    map_mul,map_add,map_sub,map_one,map_zero,map_ofNat]
  ring

theorem nodes_coeff (g r i : ℕ) :
    (nodal g r).coeff i = (if i=2 then 1 else 0) +
      2*(g : ℤ)*(if i=1 then 1 else 0) + (if i=0 then 1-(r : ℤ) else 0) := by
  rw [nodes_normal,coeff_add,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_C]

theorem pinch_coeff (g m : ℕ) (hm : 2*g+1 ≤ m) (i : ℕ) :
    (pinched g m).coeff i = (if i=4 then 1 else 0) +
      2*(g : ℤ)*(if i=3 then 1 else 0) +
      (2-(m : ℤ))*(if i=2 then 1 else 0) +
      2*(1-(g : ℤ)-m)*(if i=1 then 1 else 0) + (if i=0 then 1+(m : ℤ) else 0) := by
  rw [pinch_normal g m hm]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]

theorem nodes_shape (g r : ℕ) : shape 1 (nodal g r) := by
  simp only [shape,nodes_coeff]
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro j hj
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    ring
  · intro k
    rw [if_neg (by omega : 2*k+1 ≠ 2),if_neg (by omega : 2*k+1 ≠ 0),zero_add,add_zero]
    exact (even_two_mul _).mul_right _
  · intro k hk
    have : k = 0 := by omega
    subst k; norm_num

theorem pinch_shape (g m : ℕ) (hm : 2*g+1 ≤ m) : shape 2 (pinched g m) := by
  simp only [shape,pinch_coeff g m hm]
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro j hj
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega)]
    ring
  · intro k
    rw [if_neg (by omega : 2*k+1 ≠ 4),if_neg (by omega : 2*k+1 ≠ 2),
      if_neg (by omega : 2*k+1 ≠ 0),zero_add,mul_zero,add_zero,add_zero]
    exact ((even_two_mul _).mul_right _).add ((even_two_mul _).mul_right _)
  · intro k hk
    have : k = 1 := by omega
    subst k;norm_num

theorem recipe_shape {P : ℤ[X]} (h : Recipe P) : admissible P := by
  induction h with
  | empty => exact .inl rfl
  | point => exact .inr ⟨0,point_shape⟩
  | nodes g r => exact .inr ⟨1,nodes_shape g r⟩
  | surface g m hm => exact .inr ⟨2,pinch_shape g m hm⟩
  | @join P Q _ _ a b =>
    rcases a with rfl|⟨n,hn⟩
    · rwa [zero_add]
    rcases b with rfl|⟨m,hm⟩
    · rw [add_zero];exact .inr ⟨n,hn⟩
    rcases le_total m n with h'|h'
    · exact .inr ⟨n,join_le hn hm h'⟩
    · rw [add_comm];exact .inr ⟨m,join_le hm hn h'⟩
  | vertex _ a =>
    rcases a with rfl|⟨n,hn⟩
    · simpa [cone] using (show admissible 1 from .inr ⟨0,point_shape⟩)
    exact .inr ⟨n+1,cone_shape hn⟩

def tower (P : ℤ[X]) : ℕ → ℤ[X]
  | 0 => P
  | k+1 => cone (tower P k)

theorem tower_recipe {P : ℤ[X]} (hp : Recipe P) (k : ℕ) : Recipe (tower P k) := by
  induction k with
  | zero => exact hp
  | succ k ih => exact .vertex ih

theorem tower_shift {P : ℤ[X]} {n : ℕ} (hp : shape n P) (k : ℕ) :
    shape (k+n) (tower P k) := by
  induction k with
  | zero => simpa [tower] using hp
  | succ k ih => rw [Nat.succ_add];exact cone_shape ih

theorem tower_coeff (P : ℤ[X]) (k i : ℕ) :
    (tower P k).coeff (2*k+i) = P.coeff i := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [tower, show 2*(k+1)+i=2*k+i+2 by omega, cone_high,ih]

theorem space_coeff (n j : ℕ) :
    (tower 1 n).coeff (2*j) = if j ≤ n then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    simp only [tower,coeff_one]
    split <;> split <;> omega
  | succ n ih =>
    cases j with
    | zero => rw [tower,if_pos (by omega)];exact (cone_low _).1
    | succ j =>
      rw [tower,show 2*(j+1)=2*j+2 by omega,cone_high,ih]; simp

theorem space_odd (n j : ℕ) : (tower 1 n).coeff (2*j+1) = 0 := by
  induction n generalizing j with
  | zero => rw [tower,coeff_one,if_neg (by omega)]
  | succ n ih =>
    cases j with
    | zero => exact (cone_low _).2
    | succ j => rw [tower, show 2*(j+1)+1=2*j+1+2 by omega, cone_high,ih]

theorem repeat_recipe {P : ℤ[X]} (h : Recipe P) (a : ℕ) : Recipe (C (a : ℤ) * P) := by
  induction a with
  | zero => simpa using Recipe.empty
  | succ a ih =>
    rw [Nat.cast_succ,map_add,map_one,add_mul,one_mul]
    exact .join ih h

theorem reduce_lead (n : ℕ) (P : ℤ[X]) (h : shape n P) :
    ∃ Q R : ℤ[X], P = Q+R ∧ shape n Q ∧ Q.coeff (2*n) = 1 ∧ Recipe R := by
  let r := (P.coeff (2*n) - 1).toNat
  have he : (r : ℤ) = P.coeff (2*n)-1 := Int.toNat_of_nonneg (by have := h.1; omega)
  let R := C (r : ℤ) * tower 1 n
  have ho (k) : R.coeff (2*k+1) = 0 := by unfold R;rw [coeff_C_mul,space_odd,mul_zero]
  have h1 : (P-R).coeff (2*n) = 1 := by
    unfold R
    rw [coeff_sub,coeff_C_mul,space_coeff,if_pos le_rfl,he]
    ring
  refine ⟨P-R,R,(sub_add_cancel _ _).symm,⟨by omega,?_,?_,?_⟩,h1,
    repeat_recipe (tower_recipe .point n) r⟩
  · intro j hj
    have hh : shape n (tower 1 n) := tower_shift point_shape n
    unfold R
    rw [coeff_sub,coeff_C_mul,h.2.1 _ hj,hh.2.1 _ hj,mul_zero,sub_zero]
  · intro k
    rw [coeff_sub,ho,sub_zero]
    exact h.2.2.1 k
  · intro k he'
    rw [coeff_sub,ho,sub_zero]
    exact h.2.2.2 k he'

theorem how_many (k : ℕ) (P : ℤ[X]) (h : shape (k+1) P) :
    ∃ g : ℕ, P.coeff (2*k+1) = 2*(g : ℤ) := by
  have hp := h.2.2.2 k rfl
  obtain ⟨z,hz⟩ := h.2.2.1 k
  exact ⟨z.toNat,by omega⟩

theorem dimension_zero (P : ℤ[X]) (h : shape 0 P) (h1 : P.coeff (2*0) = 1) :
    Recipe P := by
  have he : P = 1 := by
    ext j
    rw [coeff_one]
    split
    · subst j;exact h1
    · exact h.2.1 j (by omega)
  rw [he];exact .point

theorem dimension_one (P : ℤ[X]) (h : shape 1 P) (h1 : P.coeff (2*1) = 1) :
    Recipe P := by
  obtain ⟨g,hg⟩ := how_many 0 P h
  let a := (P.coeff 0 - 1).toNat
  let r := (1 - P.coeff 0).toNat
  have hs : 1-(r : ℤ) + a = P.coeff 0 := by unfold r a;omega
  have he : P = nodal g r + C (a : ℤ) * 1 := by
    ext j
    rw [coeff_add,mul_one,coeff_C,nodes_coeff]
    match j with
    | 0 => simpa using hs.symm
    | 1 => simpa using hg
    | 2 => simpa using h1
    | i+3 =>
      rw [h.2.1 _ (by omega)]
      simp
  rw [he]
  exact .join (.nodes g r) (repeat_recipe .point a)

theorem peel (k : ℕ) (P : ℤ[X]) (h : shape (k+2) P)
    (h1 : P.coeff (2*(k+2)) = 1) :
    ∃ Q R : ℤ[X], P = Q+R ∧ shape (k+1) Q ∧ Recipe R := by
  obtain ⟨g,hg⟩ := how_many (k+1) P h
  let m := 2*g+3 + (-P.coeff (2*k+2)).toNat + (-P.coeff (2*k+1)).toNat
  have hm : 2*g+1 ≤ m := by unfold m; omega
  let R := tower (pinched g m) k
  have hr : shape (k+2) R := tower_shift (pinch_shape g m hm) k
  refine ⟨P-R,R,(sub_add_cancel _ _).symm,⟨?_,?_,?_,?_⟩,
    tower_recipe (.surface g m hm) k⟩
  · unfold R
    rw [coeff_sub,show 2*(k+1) = 2*k+2 by omega,tower_coeff,pinch_coeff g m hm]
    norm_num
    unfold m
    omega
  · intro j hj
    rw [coeff_sub]
    by_cases ht : 2*(k+2) < j
    · rw [h.2.1 _ ht,hr.2.1 _ ht, sub_zero]
    unfold R
    rcases (show j = 2*k+4 ∨ j = 2*k+3 by omega) with rfl|rfl
    · rw [tower_coeff,pinch_coeff g m hm,show 2*k+4 = 2*(k+2) by omega,h1]
      norm_num
    · rw [tower_coeff,pinch_coeff g m hm,show 2*k+3 = 2*(k+1)+1 by omega,hg]
      norm_num
  · intro i
    rw [coeff_sub]
    exact (h.2.2.1 i).sub (hr.2.2.1 i)
  · intro i hi
    have : i = k := by omega
    subst i
    unfold R
    rw [coeff_sub,tower_coeff,pinch_coeff g m hm]
    norm_num
    unfold m
    omega

theorem build (n : ℕ) (P : ℤ[X]) (h : shape n P) : Recipe P := by
  induction n generalizing P with
  | zero =>
    obtain ⟨Q,R,rfl,hQ,h1,hR⟩ := reduce_lead 0 P h
    exact .join (dimension_zero Q hQ h1) hR
  | succ n ih =>
    obtain ⟨Q,R,rfl,hQ,h1,hR⟩ := reduce_lead (n+1) P h
    refine Recipe.join ?_ hR
    cases n with
    | zero => exact dimension_one Q hQ h1
    | succ k =>
      obtain ⟨A,B,rfl,hA,hB⟩ := peel k Q hQ h1
      exact .join (ih A hA) hB

theorem very_negative (j : ℕ) :
    Recipe (nodal 0 (j+3)) ∧
      (∀ k, (nodal 0 (j+3)).coeff (2*k+1) = 0) ∧
      (nodal 0 (j+3)).eval 1 = -((j : ℤ)+1) := by
  refine ⟨.nodes 0 _,?_,?_⟩
  · intro k
    rw [nodes_coeff,if_neg (by omega : 2*k+1 ≠ 2),if_neg (by omega : 2*k+1 ≠ 0)]
    simp
  · simp [nodal,curve]
    ring

theorem virtualRange :
    (∀ P : ℤ[X], presented P → admissible P) ∧
    (∀ P : ℤ[X], Recipe P ↔ admissible P) ∧
    (∀ P : ℤ[X], presented P → Recipe P) ∧
    (∀ j : ℕ, Recipe (nodal 0 (j+3)) ∧
      (∀ k, (nodal 0 (j+3)).coeff (2*k+1) = 0) ∧
      (nodal 0 (j+3)).eval 1 = -((j : ℤ)+1)) := by
  have hs (P : ℤ[X]) (hp : admissible P) : Recipe P := by
    rcases hp with rfl|⟨n,hn⟩
    · exact .empty
    · exact build n P hn
  exact ⟨allowed,fun P => ⟨recipe_shape,hs P⟩,fun P h => hs P (allowed P h),very_negative⟩

end
end OMA.S_mo_82594

open OMA.S_mo_82594

theorem OMA.solution : type_of% @OMA.S_mo_82594.main := by
  exact virtualRange
