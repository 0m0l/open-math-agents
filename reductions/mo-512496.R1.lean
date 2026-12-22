import OMAStatements.S_mo_512496

/-!
# Spanning trees of the ordered two-label Coxeter graphs
Credit: @Oceanswave

For one generator, its one-letter displacement matrix is a sum of incidence
outer products of its disjoint swaps. On ordered pairs the simultaneous action
subtracts the tensor square of that displacement from the two separate
one-letter actions. The calculation below identifies the resulting full
matrix and transfers its determinant to the smaller matrix in the target.
-/

namespace OMA.R_mo_512496_R1
open OMA.S_mo_512496 Matrix
noncomputable section

private lemma single_swap {V : Type} [DecidableEq V] (a b x y : V) :
    delta x y - delta (Equiv.swap a b x) y =
      incidence (a,b) x * incidence (a,b) y := by
  by_cases hab : a = b
  · subst b; simp [incidence]
  by_cases x₁ : x = a <;> by_cases x₂ : x = b <;>
    by_cases y₁ : y = a <;> by_cases y₂ : y = b <;>
    simp_all [delta, incidence, Equiv.swap_apply_def, eq_comm]

private lemma two_swaps {V : Type} [DecidableEq V] (a b c d x y : V)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    delta x y - delta (applySwaps [(a,b),(c,d)] x) y =
      incidence (a,b) x * incidence (a,b) y + incidence (c,d) x * incidence (c,d) y := by
  have fixed (z : V) (hc : z ≠ c) (hd : z ≠ d) :
      delta (Equiv.swap c d x) z = delta x z := by
    have hz := Equiv.swap_apply_of_ne_of_ne hc hd
    have e : Equiv.swap c d x = z ↔ x = z := by
      conv_lhs => rhs; rw [← hz]
      exact (Equiv.swap c d).injective.eq_iff
    simp only [delta,e]
  have hinc : incidence (a,b) (Equiv.swap c d x) = incidence (a,b) x := by
    simp only [incidence, fixed a hac had, fixed b hbc hbd]
  have h := single_swap a b (Equiv.swap c d x) y
  rw [hinc] at h
  change delta x y - delta (Equiv.swap a b (Equiv.swap c d x)) y = _
  linarith [single_swap c d x y]

private lemma edge_sum {k : ℕ} {fork : Bool} {es : List (Letter k × Letter k)}
    (he : es ∈ signedSwaps k fork) (x y : Letter k) :
    (delta x y - delta (applySwaps es x) y) = (es.map fun a => incidence a x * incidence a y).sum := by
  rcases List.mem_append.mp he with h | h
  · obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp h
    simpa using two_swaps (a,false) (b,false) (a,true) (b,true) x y
      (by simp) (by simp) (by simp) (by simp)
  · simp only [List.mem_singleton] at h
    subst es
    cases fork with
    | false => simpa [applySwaps] using single_swap ((0 : Fin (k+2)),false) (0,true) x y
    | true =>
      simpa using two_swaps ((0 : Fin (k+2)),false) (1,true) (0,true) (1,false) x y
        (by simp) (by simp) (by simp) (by simp)

private lemma sum_rectangle {α β : Type*} (xs : List α) (ys : List β) (f : α → ℚ) (g : β → ℚ) :
    (xs.flatMap fun a => ys.map fun b => f a * g b).sum = (xs.map f).sum * (ys.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,List.sum_map_mul_left,add_mul]

private lemma tensor_block {k : ℕ} {fork : Bool} {es : List (Letter k × Letter k)}
    (he : es ∈ signedSwaps k fork) (x y : Square k) :
    ((es.flatMap fun a => es.map fun b (z : Square k) => incidence a z.1 * incidence b z.2).map fun col => col x * col y).sum =
      (delta x.1 y.1 - delta (applySwaps es x.1) y.1) * (delta x.2 y.2 - delta (applySwaps es x.2) y.2) := by
  rw [edge_sum he, edge_sum he]
  simp only [List.map_flatMap,List.map_map,Function.comp_def]
  convert sum_rectangle es es (fun a => incidence a x.1 * incidence a y.1)
    (fun b => incidence b x.2 * incidence b y.2) using 1
  congr! 4
  funext b
  ring


private lemma expand_pair {k : ℕ} {fork : Bool} (gs : List (List (Letter k × Letter k)))
    (ok : ∀ es ∈ gs, es ∈ signedSwaps k fork) (x y : Square k) :
    ((gs.map fun e => (delta x.1 y.1 - delta (applySwaps e x.1) y.1)).sum * delta x.2 y.2 +
      delta x.1 y.1 * (gs.map fun e => (delta x.2 y.2 - delta (applySwaps e x.2) y.2)).sum) -
      ((gs.flatMap fun es => es.flatMap fun a => es.map fun b (z : Square k) => incidence a z.1 * incidence b z.2).map fun col => col x * col y).sum =
      (gs.map fun es => delta x.1 y.1 * delta x.2 y.2 -
        delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum := by
  induction gs with
  | nil => simp
  | cons es gs ih =>
    have h := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      tensor_block (ok es List.mem_cons_self)]
    linarith only [h]

private lemma columns_sum {k : ℕ} {fork : Bool} (x y : Square k) :
    (∑ j : Fin (columns k fork).length, (columns k fork).get j x * (columns k fork).get j y) =
      ((columns k fork).map fun col => col x * col y).sum := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map (columns k fork) (fun col => col x * col y)

/-- The explicit low-rank update is exactly the stabilized pair-action matrix. -/
theorem pairMatrix_eq (k : ℕ) (fork : Bool) :
    (Matrix.of fun (x y : Square k) =>
  let m : ℚ := 2 * (k + 2 : ℕ)
  ((signedSwaps k fork).map fun es => delta x.1 y.1 * delta x.2 y.2 -
      delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum +
    1 / m^2 + delta x.1 x.2 * delta y.1 y.2 +
      delta x.1 (x.2.1,!x.2.2) * delta y.1 (y.2.1,!y.2.2)) = stabilized k fork +
      updateMatrix k fork * (Matrix.diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1) : Matrix (Column k fork) (Column k fork) ℚ) * (updateMatrix k fork).transpose := by
  apply Matrix.ext
  intro x y
  have h := expand_pair (fork := fork) (signedSwaps k fork) (fun _ h => h) x y
  rw [Matrix.add_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply, Fintype.sum_sum_type, Fintype.sum_bool,updateMatrix]
  simp only [mul_neg_one, neg_mul, Finset.sum_neg_distrib,mul_one,columns_sum]
  simp only [Matrix.of_apply]
  unfold stabilized singleLap
  unfold columns
  linarith only [h]

/-- Replacing the full determinant by the smaller update determinant only needs
invertibility of the stabilized one-particle operator. -/
theorem det_update {k : ℕ} {fork : Bool} (h : IsUnit (stabilized k fork).det) :
    ((Matrix.of fun (x y : Square k) =>
  let m : ℚ := 2 * (k + 2 : ℕ)
  ((signedSwaps k fork).map fun es => delta x.1 y.1 * delta x.2 y.2 -
      delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum +
    1 / m^2 + delta x.1 x.2 * delta y.1 y.2 +
      delta x.1 (x.2.1,!x.2.2) * delta y.1 (y.2.1,!y.2.2))).det = (stabilized k fork).det *
      ((1 : Matrix (Column k fork) (Column k fork) ℚ) + (Matrix.diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1) : Matrix (Column k fork) (Column k fork) ℚ) * (updateMatrix k fork).transpose *
        (stabilized k fork)⁻¹ * updateMatrix k fork).det := by
  let H := stabilized k fork
  let R := updateMatrix k fork
  let J := (Matrix.diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1) : Matrix (Column k fork) (Column k fork) ℚ)
  rw [pairMatrix_eq]
  change (H + R * J * R.transpose).det = H.det * _
  have e : H + R * J * R.transpose = H * (1 + (H⁻¹ * R) * (J * R.transpose)) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv H h, Matrix.one_mul]
  rw [e,Matrix.det_mul,Matrix.det_one_add_mul_comm]
  simp only [Matrix.mul_assoc, H, R, J]


private lemma single_action {k : ℕ} (fork : Bool) (x : Letter k) (f : Letter k → ℚ) :
    ∑ y, singleLap k fork x y * f y =
      ((signedSwaps k fork).map fun e => f x - f (applySwaps e x)).sum := by
  unfold singleLap
  induction signedSwaps k fork with
  | nil => simp
  | cons e gs ih =>
    simp only [List.map_cons,List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih]
    simp only [sub_mul,
      Finset.sum_sub_distrib,delta,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private lemma stabilized_action {k : ℕ} (fork : Bool) (f : Square k → ℚ) (x : Square k) :
    (stabilized k fork *ᵥ f) x =
      (((((signedSwaps k fork).map fun e => (applySwaps e x.1,x.2)) ++
      ((signedSwaps k fork).map fun e => (x.1,applySwaps e x.2)))).map fun y => f x - f y).sum +
        (∑ y, f y) / (2*(k+2:ℕ):ℚ)^2 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [stabilized,add_mul,Finset.sum_add_distrib]
  conv_lhs => lhs; lhs; rw [Fintype.sum_prod_type]
  conv_lhs => lhs; rhs; rw [Fintype.sum_prod_type_right]
  simp only [delta, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    one_mul,Finset.mem_univ,if_true]
  rw [single_action, single_action]
  simp [List.map_map,Function.comp_def,div_eq_inv_mul, Finset.mul_sum]

private lemma letters_connected {k : ℕ} {fork : Bool} {P : Letter k → Prop}
    (step : ∀ x, P x → ∀ e ∈ signedSwaps k fork, P (applySwaps e x)) (start : ∃ x, P x) :
    ∀ x, P x := by
  have adj (i : Fin (k+1)) (s : Bool) : P (i.castSucc,s) ↔ P (i.succ,s) := by
    let e := [((i.castSucc,false),(i.succ,false)),((i.castSucc,true),(i.succ,true))]
    have he : e ∈ signedSwaps k fork := by
      apply List.mem_append_left
      apply List.mem_map.mpr
      exact ⟨(i.castSucc,i.succ),List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
    have ne : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    constructor <;> intro hp
    · have h := step _ hp e he
      cases s <;> simpa [e,applySwaps,Equiv.swap_apply_def,ne,Ne.symm ne] using h
    · have h := step _ hp e he
      cases s <;> simpa [e,applySwaps,Equiv.swap_apply_def,ne,Ne.symm ne] using h
  have atZero (i : Fin (k+2)) (s : Bool) : P (i,s) ↔ P (0,s) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (adj i s).symm.trans ih
  have flip (s : Bool) : P (0,s) → P (0,!s) := by
    intro hp
    let extra : List (Letter k × Letter k) :=
      if fork then [((0,false),(1,true)),((0,true),(1,false))] else [((0,false),(0,true))]
    have he : extra ∈ signedSwaps k fork := List.mem_append_right _ (List.mem_singleton_self _)
    have h := step _ hp extra he
    cases fork <;> cases s
    · simpa [extra,applySwaps,Equiv.swap_apply_def] using h
    · simpa [extra,applySwaps,Equiv.swap_apply_def] using h
    · apply (atZero 1 true).mp
      simpa [extra,applySwaps,Equiv.swap_apply_def] using h
    · apply (atZero 1 false).mp
      simpa [extra,applySwaps,Equiv.swap_apply_def] using h
  obtain ⟨⟨a,s⟩,hs⟩ := start
  rintro ⟨b,t⟩
  apply (atZero b t).mpr
  have hs' := (atZero a s).mp hs
  cases s <;> cases t <;> first | exact hs' | exact flip _ hs'

/-- The maximum principle on the Cartesian square gives invertibility after
the constant mode has been added back. -/
theorem stabilized_unit (k : ℕ) (fork : Bool) : IsUnit (stabilized k fork).det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro singular
  obtain ⟨f,hf,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let M : ℚ := 2*(k+2:ℕ)
  have hM : 0 < M := by dsimp [M]; positivity
  let neighbors (x : Square k) :=
    ((signedSwaps k fork).map fun e => (applySwaps e x.1,x.2)) ++
      ((signedSwaps k fork).map fun e => (x.1,applySwaps e x.2))
  have row (g : Square k → ℚ) (h : stabilized k fork *ᵥ g = 0) (x : Square k) :
      (((neighbors x)).map fun y => g x - g y).sum + (∑ y, g y)/M^2 = 0 := by
    exact (stabilized_action fork g x).symm.trans (congrFun h x)
  have sign (g : Square k → ℚ) (h : stabilized k fork *ᵥ g = 0) : (∑ y, g y)/M^2 ≤ 0 := by
    obtain ⟨x,_,hm⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
    have hn : 0 ≤ (((neighbors x)).map fun y => g x - g y).sum := by
      apply List.sum_nonneg
      intro r hr
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
      exact sub_nonneg.mpr (hm _ (Finset.mem_univ y))
    linarith [row g h x]
  have negKer : stabilized k fork *ᵥ (-f) = 0 := by rw [Matrix.mulVec_neg,hzero,neg_zero]
  have hn := sign (-f) negKer
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,neg_div] at hn
  have total : (∑ y, f y)/M^2 = 0 := by linarith [sign f hzero]
  obtain ⟨x,_,hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have step {z : Square k} (hz : f z = f x) {y : Square k} (hy : y ∈ (neighbors z)) :
      f y = f x := by
    have nonneg : ∀ w ∈ ((neighbors z)).map (fun j => f z - f j), 0 ≤ w := by
      intro w hw
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hw
      rw [hz]
      exact sub_nonneg.mpr (hm _ (Finset.mem_univ a))
    have zero := row f hzero z
    rw [total,add_zero] at zero
    have diff := List.all_zero_of_le_zero_le_of_sum_eq_zero nonneg zero
      (List.mem_map.mpr ⟨y,hy,rfl⟩ : f z - f y ∈ _)
    linarith
  have first (a : Letter k) : f (a,x.2) = f x := by
    apply letters_connected (fork := fork) (P := fun z => f (z,x.2) = f x) _ ⟨x.1,rfl⟩ a
    intro z hz e he
    exact step hz (List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  have all (a b : Letter k) : f (a,b) = f x := by
    apply letters_connected (fork := fork) (P := fun z => f (a,z) = f x) _ ⟨x.2,first a⟩ b
    intro z hz e he
    exact step hz (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))
  have constant : f = fun _ => f x := funext fun z => all z.1 z.2
  have count : (Fintype.card (Square k) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have t := (div_eq_zero_iff.mp total).resolve_right (pow_ne_zero _ hM.ne')
  have tt : (∑ _ : Square k, f x) = 0 := by
    calc
      _ = ∑ y, f y := Finset.sum_congr rfl fun y _ => (all y.1 y.2).symm
      _ = 0 := t
  have fx : f x = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at tt
    exact (mul_eq_zero.mp tt).resolve_left count
  exact hf (constant.trans (by rw [fx]; rfl))


/-- Ratio of the ordered and unordered counts. On the alternating subspace
the Laplacian acts by pairwise sums of the path eigenvalues. -/
def H1 : Prop := ∀ k : ℕ,
  let U : SimpleGraph {p : Fin (k+2) × Fin (k+2) // p.1 < p.2} :=
    SimpleGraph.fromRel fun x y => ∃ e ∈ adjacent k,
      let g := Equiv.swap e.1 e.2
      (g x.val.1,g x.val.2) = y.val ∨ (g x.val.2,g x.val.1) = y.val
  (trees (ordinary k) : ℝ) =
  ((k+2 : ℕ) : ℝ) / 2 * (trees U : ℝ) * quarter (k+2)

/-- Quarter-Aztec-diamond enumeration of the unordered two-token path graph. -/
def H2 : Prop := ∀ k : ℕ,
  let U : SimpleGraph {p : Fin (k+2) × Fin (k+2) // p.1 < p.2} :=
    SimpleGraph.fromRel fun x y => ∃ e ∈ adjacent k,
      let g := Equiv.swap e.1 e.2
      (g x.val.1,g x.val.2) = y.val ∨ (g x.val.2,g x.val.1) = y.val
  (trees U : ℝ) = quarter (k+1)

/-- The matrix-tree identity on the single distinct-index component. -/
def H3 : Prop := ∀ (k : ℕ) (fork : Bool), (fork = true → 2 ≤ k) →
  let V := {p : Square k // p.1.1 ≠ p.2.1}
  let v : V := ⟨((0,false),(1,true)), by simp⟩
  let ι (x : {u : V // u ≠ v}) : V := x.val
  letI := Classical.decRel (signed k fork).Adj
  (trees (signed k fork) : ℚ) = (((signed k fork).lapMatrix ℚ).submatrix ι ι).det

/-- Three-component determinant calculation. The equal and opposite orbits
are the one-letter graphs (tree counts one and four); the remaining cofactor
is that of the distinct-index orbit. No inverse or incidence update appears. -/
def H4 : Prop := ∀ (k : ℕ) (fork : Bool), (fork = true → 2 ≤ k) →
  let m : ℚ := 2 * (k+2 : ℕ)
  let t : ℚ := if fork then 4 else 1
  let V := {p : Square k // p.1.1 ≠ p.2.1}
  let v : V := ⟨((0,false),(1,true)), by simp⟩
  let ι (x : {u : V // u ≠ v}) : V := x.val
  letI := Classical.decRel (signed k fork).Adj
  let L : Matrix (Square k) (Square k) ℚ := fun x y =>
    ((signedSwaps k fork).map fun es => delta x.1 y.1 * delta x.2 y.2 -
      delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum +
      1 / m^2 + delta x.1 x.2 * delta y.1 y.2 +
      delta x.1 (x.2.1,!x.2.2) * delta y.1 (y.2.1,!y.2.2)
  L.det = (m*t)^2 * (m*(m-2))^2 * (((signed k fork).lapMatrix ℚ).submatrix ι ι).det

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_512496.main := by
  intro ordinaryRatio quarterCount matrixTree componentDet
  have signedEq (k : ℕ) (fork : Bool) (hk : fork = true → 2 ≤ k) :
      (trees (signed k fork) : ℚ) = signedCount k fork := by
    rw [matrixTree k fork hk]
    let m : ℚ := 2 * (k+2 : ℕ)
    let t : ℚ := if fork then 4 else 1
    have hm : 2 < m := by dsimp [m]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) k]
    have ht : 0 < t := by cases fork <;> norm_num [t]
    have den : (m*t)^2 * (m*(m-2))^2 ≠ 0 := by positivity
    unfold signedCount
    change _ = (stabilized k fork).det *
      ((1 : Matrix (Column k fork) (Column k fork) ℚ) + (Matrix.diagonal (fun i => match i with | .inl _ => -1 | .inr _ => 1) : Matrix (Column k fork) (Column k fork) ℚ) * (updateMatrix k fork).transpose *
        (stabilized k fork)⁻¹ * updateMatrix k fork).det / ((m*t)^2 * (m*(m-2))^2)
    rw [← det_update (stabilized_unit k fork)]
    exact (eq_div_iff den).mpr ((mul_comm _ _).trans (componentDet k fork hk).symm)
  exact ⟨fun k => (ordinaryRatio k).trans (by rw [quarterCount k]),
    fun k => signedEq k false (by simp), fun k hk => signedEq k true (fun _ => hk)⟩

end
end OMA.R_mo_512496_R1
