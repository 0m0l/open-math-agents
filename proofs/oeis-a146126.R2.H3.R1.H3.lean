import OMAReductions.R_oeis_a146126_R2_H3_R1

-- Step oeis-a146126.R2.H3.R1.H3: hypothesis H3 of reduction oeis-a146126.R2.H3.R1
-- Credit: @treybeathard-jpg

open OMA.S_oeis_a146126 Finset
open scoped Classical

private abbrev Cell (m : ℕ) := Fin (m+4) × Fin (m+4)
private abbrev Grid (m : ℕ) := Fin (m+4) → Fin (m+4) → Bool

private def rot {m : ℕ} (p : Cell m) : Cell m :=
  (p.2, ⟨m+3-p.1.val, by omega⟩)

private def turn {m : ℕ} (x : Grid m) : Grid m :=
  fun r c => x ⟨m+3-c.val, by omega⟩ r

private def innerCells {m : ℕ} (x : Grid m) : Finset (Cell m) :=
  univ.filter fun p : Cell m =>
    3 ≤ p.1.val ∧ p.1.val < m+1 ∧ 3 ≤ p.2.val ∧ p.2.val < m+1 ∧ x p.1 p.2 = true

private def Good {m : ℕ} (x : Grid m) : Prop :=
  BlockSums (m+2) 5 (fun r c => (x r c).toNat) ∧
  (∀ p : Cell m, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2) ∧
  (univ.filter fun p : Cell m =>
    2 ≤ p.1.val ∧ p.1.val < m+2 ∧ 2 ≤ p.2.val ∧ p.2.val < m+2 ∧ x p.1 p.2 = true).card ≤ 3

private def quarterEquiv (m : ℕ) : Cell m ≃ Cell m where
  toFun := rot
  invFun := fun p => (⟨m+3-p.2.val, by omega⟩, p.1)
  left_inv := by
    intro p
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change m+3-(m+3-p.1.val) = p.1.val
    omega
  right_inv := by
    intro p
    refine Prod.ext rfl ?_
    apply Fin.ext
    change m+3-(m+3-p.2.val) = p.2.val
    omega

private theorem quarter_apply {m : ℕ} (p : Cell m) : quarterEquiv m p = rot p := rfl

private theorem turn_mark {m : ℕ} (x : Grid m) (p : Cell m) :
    turn x (rot p).1 (rot p).2 = x p.1 p.2 := by
  change x ((quarterEquiv m).symm (quarterEquiv m p)).1
    ((quarterEquiv m).symm (quarterEquiv m p)).2 = x p.1 p.2
  rw [Equiv.symm_apply_apply]

private theorem turn_good {m : ℕ} {x : Grid m} (hx : Good x) : Good (turn x) := by
  obtain ⟨hs, ha, hb⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · intro r c hr hc
    refine Eq.trans ?_ (hs (2-c) r (by omega) hr)
    symm
    refine Finset.sum_equiv (quarterEquiv m) ?_ ?_
    · intro p
      simp only [mem_filter, mem_univ, true_and, quarter_apply, rot]
      omega
    · intro p _
      simp only [quarter_apply, turn_mark]
  · intro v
    obtain ⟨p, rfl⟩ := (quarterEquiv m).surjective v
    obtain ⟨q, hq, hval⟩ := ha p
    rw [quarter_apply]
    refine ⟨rot q, ?_, ?_⟩
    · simp only [Adj, rot, Fin.ext_iff] at hq ⊢
      omega
    · rw [turn_mark, turn_mark, hval]
  · refine le_trans (le_of_eq ?_) hb
    symm
    refine Finset.card_equiv (quarterEquiv m) ?_
    intro p
    simp only [mem_filter, mem_univ, true_and, quarter_apply, turn_mark]
    simp only [rot]
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h⟩ <;>
      exact ⟨by omega, by omega, by omega, by omega, h⟩

private theorem turn_inner {m : ℕ} {x : Grid m} {p : Cell m} (hp : innerCells x = {p}) :
    innerCells (turn x) = {rot p} := by
  ext v
  obtain ⟨q, rfl⟩ := (quarterEquiv m).surjective v
  have hq : quarterEquiv m q ∈ innerCells (turn x) ↔ q ∈ innerCells x := by
    simp only [innerCells, mem_filter, mem_univ, true_and, quarter_apply, turn_mark]
    simp only [rot]
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h⟩ <;>
      exact ⟨by omega, by omega, by omega, by omega, h⟩
  rw [hq, hp, mem_singleton, mem_singleton]
  exact (quarterEquiv m).injective.eq_iff.symm


-- The top side includes its left corner and omits its right corner.
private def topColumn (m : ℕ) : Option (Fin (m-4)) → ℕ
  | none => 3
  | some j => j.val + 4

private theorem topColumn_range (m : ℕ) (h : 4 ≤ m) (j : Option (Fin (m-4))) :
    3 ≤ topColumn m j ∧ topColumn m j < m := by
  cases j with
  | none => change 3 ≤ 3 ∧ 3 < m; omega
  | some k => change 3 ≤ k.val + 4 ∧ k.val + 4 < m; omega

private theorem topColumn_inj (m : ℕ) : Function.Injective (topColumn m) := by
  intro j k e
  cases j <;> cases k <;> simp [topColumn, Fin.ext_iff] at e ⊢
  omega

private theorem topColumn_exists (m t : ℕ) (lo : 3 ≤ t) (hi : t < m) :
    ∃ j, topColumn m j = t := by
  by_cases h : t = 3
  · exact ⟨none, h.symm⟩
  · refine ⟨some ⟨t-4, by omega⟩, ?_⟩
    change t - 4 + 4 = t
    omega

private def top (m : ℕ) (h : 4 ≤ m) (j : Option (Fin (m-4))) : Cell m :=
  (⟨3, by omega⟩, ⟨topColumn m j, by have := topColumn_range m h j; omega⟩)

private def point (m : ℕ) (h : 4 ≤ m) (i : Fin 4 × Option (Fin (m-4))) : Cell m :=
  (rot^[i.1.val]) (top m h i.2)

private theorem point_coords (m : ℕ) (h : 4 ≤ m) (i : Fin 4 × Option (Fin (m-4))) :
    let p := point m h i
    let t := topColumn m i.2
    (i.1.val = 0 ∧ p.1.val = 3 ∧ p.2.val = t) ∨
    (i.1.val = 1 ∧ p.1.val = t ∧ p.2.val = m) ∨
    (i.1.val = 2 ∧ p.1.val = m ∧ p.2.val = m+3-t) ∨
    (i.1.val = 3 ∧ p.1.val = m+3-t ∧ p.2.val = 3) := by
  rcases i with ⟨a,j⟩
  fin_cases a
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    change m + 3 - 3 = m
    omega
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, rfl⟩))
    change m + 3 - 3 = m
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))
    change m + 3 - (m + 3 - 3) = 3
    omega

private theorem point_inj (m : ℕ) (h : 4 ≤ m) : Function.Injective (point m h) := by
  intro i j e
  have hi := point_coords m h i
  have hj := point_coords m h j
  dsimp only at hi hj
  rw [e] at hi
  have ti := topColumn_range m h i.2
  have tj := topColumn_range m h j.2
  have eqs : i.1.val = j.1.val ∧ topColumn m i.2 = topColumn m j.2 := by
    omega
  exact Prod.ext (Fin.ext eqs.1) (topColumn_inj m eqs.2)

private theorem point_exists (m : ℕ) (h : 4 ≤ m) (x : Grid m) (hx : Good x)
    (hc : (innerCells x).card = 1) : ∃ i, innerCells x = {point m h i} := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
  have hp' : p ∈ innerCells x := by rw [hp]; exact Finset.mem_singleton_self p
  obtain ⟨hr, hr', hs, hs', hv⟩ := (Finset.mem_filter.mp hp').2
  -- Away from the boundary the equal neighbor is another true cell in the inner square.
  have edge : p.1.val = 3 ∨ p.2.val = m ∨ p.1.val = m ∨ p.2.val = 3 := by
    by_contra! he
    obtain ⟨q, hq, hval⟩ := hx.2.1 p
    simp only [Adj, Fin.ext_iff] at hq
    have hq' : q ∈ innerCells x := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, hval.trans hv⟩ <;> omega
    rw [hp, Finset.mem_singleton] at hq'
    subst q
    omega
  suffices ∃ i, p = point m h i by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by rw [hp, hi]⟩
  have side :
      (p.1.val = 3 ∧ p.2.val < m) ∨
      (p.2.val = m ∧ p.1.val < m) ∨
      (p.1.val = m ∧ 3 < p.2.val) ∨
      (p.2.val = 3 ∧ 3 < p.1.val) := by omega
  rcases side with ⟨r,s⟩ | ⟨s,r⟩ | ⟨r,s⟩ | ⟨s,r⟩
  · obtain ⟨j, hj⟩ := topColumn_exists m p.2.val hs s
    exact ⟨(0,j), Prod.ext (Fin.ext r) (Fin.ext hj.symm)⟩
  · obtain ⟨j, hj⟩ := topColumn_exists m p.1.val hr r
    refine ⟨(1,j), Prod.ext (Fin.ext hj.symm) (Fin.ext ?_)⟩
    change p.2.val = m + 3 - 3
    omega
  · obtain ⟨j, hj⟩ := topColumn_exists m (m + 3 - p.2.val) (by omega) (by omega)
    refine ⟨(2,j), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change p.1.val = m + 3 - 3
      omega
    · change p.2.val = m + 3 - topColumn m j
      omega
  · obtain ⟨j, hj⟩ := topColumn_exists m (m + 3 - p.1.val) (by omega) (by omega)
    refine ⟨(3,j), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · change p.1.val = m + 3 - topColumn m j
      omega
    · change p.2.val = m + 3 - (m + 3 - 3)
      omega


private abbrev Fiber {m : ℕ} (p : Cell m) :=
  {x : Grid m // Good x ∧ innerCells x = {p}}

private theorem rot_four {m : ℕ} (p : Cell m) : rot (rot (rot (rot p))) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [rot] <;> omega

private theorem turn_four {m : ℕ} (x : Grid m) : turn (turn (turn (turn x))) = x := by
  funext r c
  simp only [turn]
  congr 1 <;> apply Fin.ext <;> simp only <;> omega

private theorem same_count {m : ℕ} (p : Cell m) :
    Nat.card (Fiber (rot p)) = Nat.card (Fiber p) := by
  let f : Fiber p → Fiber (rot p) := fun x =>
    ⟨turn x.val,turn_good x.property.1,turn_inner x.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y e
      have eq : turn x.val = turn y.val := congrArg Subtype.val e
      apply Subtype.ext
      calc
        x.val = turn (turn (turn (turn x.val))) := (turn_four _).symm
        _ = turn (turn (turn (turn y.val))) := by rw [eq]
        _ = y.val := turn_four _
    · intro y
      have b := turn_inner (turn_inner (turn_inner y.property.2))
      rw [rot_four] at b
      exact ⟨⟨turn (turn (turn y.val)),turn_good (turn_good (turn_good y.property.1)),b⟩,
        Subtype.ext (turn_four _)⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

private theorem same_iterate {m : ℕ} (p : Cell m) (i : ℕ) :
    Nat.card (Fiber ((rot^[i]) p)) = Nat.card (Fiber p) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',same_count,ih]


/- Forgetting the position of the unique true cell is a bijection.
The index includes exactly one corner and m−4 other cells per side. -/
private theorem count_grid (m : ℕ) (h : 4 ≤ m) :
    (Nat.card {x : Grid m // Good x ∧ (innerCells x).card = 1} : ℤ) =
       4 * (∑ j : Fin (m-4), (Nat.card (Fiber (top m h (some j))) : ℤ)) +
       4 * (Nat.card (Fiber (top m h none)) : ℤ) := by
  let I := Fin 4 × Option (Fin (m-4))
  let W := fun i : I => Fiber (point m h i)
  let forget : (Σ i, W i) → {x : Grid m // Good x ∧ (innerCells x).card = 1} :=
    fun z => ⟨z.2.val,z.2.property.1,by rw [z.2.property.2,card_singleton]⟩
  have bij : Function.Bijective forget := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ e
      have eq : x.val = y.val := congrArg Subtype.val e
      have ij : i = j := by
        apply point_inj m h
        apply Finset.singleton_inj.mp
        exact x.property.2.symm.trans ((congrArg innerCells eq).trans y.property.2)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext eq)
    · intro x
      obtain ⟨i,hi⟩ := point_exists m h x.val x.property.1 x.property.2
      exact ⟨⟨i,⟨x.val,x.property.1,hi⟩⟩,rfl⟩
  have eq := (Nat.card_congr (Equiv.ofBijective forget bij)).symm
  rw [Nat.card_sigma] at eq
  rw [eq,Nat.cast_sum]
  change (∑ i : Fin 4 × Option (Fin (m-4)), (Nat.card (Fiber (point m h i)) : ℤ)) = _
  rw [Fintype.sum_prod_type]
  simp only [point,same_iterate,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fintype.sum_option]
  push_cast
  ring

theorem OMA.solution : OMA.R_oeis_a146126_R2_H3_R1.H3 := by
  unfold OMA.R_oeis_a146126_R2_H3_R1.H3
  intro V ic m h
  simpa only [V,ic,Good,innerCells,Fiber,top,topColumn,and_assoc] using count_grid m h

