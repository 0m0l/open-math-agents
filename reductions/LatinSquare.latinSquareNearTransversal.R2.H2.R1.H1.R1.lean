import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1

-- Reduction LatinSquare.latinSquareNearTransversal.R2.H2.R1.H1.R1 of step LatinSquare.latinSquareNearTransversal.R2.H2.R1.H1
-- Credit: @Falcury

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1

open Finset
open scoped Classical


/-- A full list of labels, changed only within a three-element set,
    loses two distinct labels only by concentrating all three at one. -/
theorem concentrate {α : Type} {n : ℕ} (u : Finset α) (R : Finset (Fin n))
    (f g : α → Fin n) (size : u.card=n) (inj : Set.InjOn f u) (three : R.card=3)
    (support : ∀ x, f x = g x ∨ (f x ∈ R ∧ g x ∈ R))
    (few : (u.image g).card < n-1) :
    ∃ r ∈ R, (∀ x ∈ u, f x ∈ R → g x=r) ∧
      (u.filter (fun x => f x ≠ g x)).card = 2 ∧
      ∀ i ∈ R, (u.filter (fun x => g x=i)).card = if i=r then 3 else 0 := by
  have full : u.image f = univ := eq_univ_of_card _ (by rw [card_image_of_injOn inj,size,Fintype.card_fin])
  have mono {x : α} : f x ∈ R ↔ g x ∈ R := by
    rcases support x with e|⟨a,b⟩
    · rw [e]
    · exact iff_of_true a b
  have sub : (univ : Finset (Fin n)) \ R ⊆ u.image g := by
    intro i hi
    obtain ⟨_,out⟩ := mem_sdiff.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show i ∈ u.image f by rw [full]; exact mem_univ _)
    exact mem_image.mpr ⟨x,hx,((support x).resolve_right (fun h => out h.1)).symm⟩
  let V := (u.image g) ∩ R
  have one : V.card ≤ 1 := by
    have low := card_le_card (show (univ : Finset (Fin n)) \ R ⊆ u.image g \ R from
      fun _ hi => mem_sdiff.mpr ⟨sub hi,(mem_sdiff.mp hi).2⟩)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,three] at low
    have e : V.card + (u.image g \ R).card = (u.image g).card :=
      card_inter_add_card_sdiff _ _
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < R.card)
  obtain ⟨x,hx,ex⟩ := mem_image.mp (show i ∈ u.image f by rw [full]; exact mem_univ _)
  let r := g x
  have hr : r ∈ R := mono.mp (ex.symm ▸ hi)
  have rv : r ∈ V := mem_inter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,hr⟩
  have forced : ∀ y ∈ u, f y ∈ R → g y=r :=
    fun y hy h => card_le_one.mp one _ (mem_inter.mpr ⟨mem_image.mpr ⟨y,hy,rfl⟩,mono.mp h⟩) _ rv
  have count (W : Finset (Fin n)) : (u.filter fun y => f y ∈ W).card = W.card := by
    rw [← card_image_of_injOn (f:=f) (inj.mono (show (↑(u.filter fun y => f y ∈ W) : Set α) ⊆ u
      from fun _ h => (mem_filter.mp h).1))]
    congr 1
    ext j
    constructor
    · intro hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hy).2
    · intro hj
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (show j ∈ u.image f by rw [full]; exact mem_univ _)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hj⟩,rfl⟩
  refine ⟨r,hr,forced,?_,?_⟩
  · have eq : u.filter (fun y => f y ≠ g y) = u.filter (fun y => f y ∈ R.erase r) := by
      apply filter_congr
      intro y hy
      rw [mem_erase]
      by_cases h : f y ∈ R
      · rw [forced y hy h]; simp [h]
      · have e := (support y).resolve_right (fun a => h a.1)
        exact iff_of_false (fun ne => ne e) (fun pair => h pair.2)
    rw [eq,count,card_erase_of_mem hr,three]
  intro j hj
  split
  next e =>
    subst j
    have eq : u.filter (fun y => g y=r) = u.filter (fun y => f y ∈ R) := by
      apply filter_congr
      exact fun y hy => ⟨fun h => mono.mpr (h.symm ▸ hr),forced y hy⟩
    rw [eq,count,three]
  next ne =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨h,e⟩ := mem_filter.mp hy
    exact ne (e.symm.trans (forced y h (mono.mpr (e.symm ▸ hj))))

/-- A packing of n disjoint transversals exhausts the board. -/
theorem partition_count {n : ℕ} (s : Fin n → Finset (Fin n × Fin n))
    (size : ∀ b, (s b).card=n)
    (cap : ∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1)
    (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (∑ b, ((s b).filter P).card) = (univ.filter P).card := by
  have tight : ∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) = 1 := by
    have e : (∑ x, ∑ b : Fin n, if x ∈ s b then 1 else 0) =
        ∑ _x : Fin n × Fin n, (1:ℕ) := by
      rw [sum_comm]
      have one (b : Fin n) : (∑ x, if x ∈ s b then 1 else 0) = n := by
        rw [← card_filter]
        simpa using size b
      simp [one]
    exact fun x => (sum_eq_sum_iff_of_le (fun i _ => cap i)).mp e x (mem_univ _)
  have hits (b : Fin n) :
      ((s b).filter P).card = ∑ x ∈ univ.filter P, if x ∈ s b then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [hits]
  rw [sum_comm]
  simp [tight]

/-- Every label appears exactly n times when paired bijectively
    with a second coordinate. -/
theorem balanced {n : ℕ} (g h : Fin n × Fin n → Fin n)
    (inj : Function.Injective fun x => (g x,h x)) (i : Fin n) :
    (univ.filter (fun x => g x=i)).card = n := by
  have sur := Finite.surjective_of_injective inj
  let U := univ.filter (fun x => g x=i)
  have hi : Set.InjOn h U := by
    intro x hx y hy e
    exact inj (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e)
  have full : U.image h = univ := by
    apply eq_univ_of_forall
    intro j
    obtain ⟨x,hx⟩ := sur (i,j)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hx⟩,congrArg Prod.snd hx⟩
  change U.card = _
  rw [← card_image_of_injOn hi,full,card_univ,Fintype.card_fin]

/-- No near transversal forces uniformly sized triples and equal
    edit counts on the three affected lines. -/
theorem uniform_triple {n : ℕ} (s : Fin n → Finset (Fin n × Fin n))
    (R : Finset (Fin n)) (f g h : Fin n × Fin n → Fin n)
    (size : ∀ b, (s b).card=n)
    (cap : ∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1)
    (init : ∀ b, Set.InjOn f (s b)) (three : R.card=3)
    (inj : Function.Injective fun x => (g x,h x))
    (support : ∀ x, f x = g x ∨ (f x ∈ R ∧ g x ∈ R))
    (few : ∀ b, ((s b).image g).card < n-1) :
    3 ∣ n ∧ (univ.filter (fun x => f x ≠ g x)).card = 2*n ∧
    ∃ k : Fin n → Fin n, (∀ b, k b ∈ R ∧ ∀ x ∈ s b, f x ∈ R → g x=k b) ∧
      ∀ i ∈ R, 3 * (univ.filter (fun b => k b=i)).card = n := by
  choose k hk force changes mul using
    fun b => concentrate (s b) R f g (size b) (init b) three support (few b)
  have freq : ∀ i ∈ R, 3 * (univ.filter (fun b => k b=i)).card = n := by
    intro i hi
    have e := partition_count s size cap (fun x => g x=i)
    rw [balanced g h inj i] at e
    simp_rw [fun b => mul b i hi] at e
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm] at e
    simpa only [eq_comm] using e
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < R.card)
  refine ⟨⟨_,(freq i hi).symm⟩,?_,k,fun b => ⟨hk b,force b⟩,freq⟩
  rw [← partition_count s size cap]
  simp_rw [changes]
  simp [mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01235859a26fc1595d9148f92e6753082c6485bc/reductions/LatinSquare.latinSquareNearTransversal.R2.H2.R1.lean#L11-L28 (via LTS Wiki)
private theorem near_of_cells {n : ℕ} (L : LatinSquare n) (s : Finset (Fin n × Fin n))
    (hcard : n - 1 ≤ s.card)
    (hind : ∀ x ∈ s, ∀ y ∈ s,
      x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2 → x = y) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  have hc : Fintype.card (Fin (n - 1)) ≤ Fintype.card ↥s := by
    simpa using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i ↦ (e i).val.1, fun i ↦ (e i).val.2, ?_, ?_, ?_⟩
  · intro i j h
    apply e.injective
    exact Subtype.ext (hind _ (e i).property _ (e j).property (Or.inl h))
  · intro i j h
    apply e.injective
    exact Subtype.ext (hind _ (e i).property _ (e j).property (Or.inr (Or.inl h)))
  · intro i j h
    apply e.injective
    exact Subtype.ext (hind _ (e i).property _ (e j).property (Or.inr (Or.inr h)))

/-- A reindexing which preserves two coordinates of each transversal
    can use at most n-2 different values of the last coordinate. -/
theorem deficient {n : ℕ} (L : LatinSquare n)
    (none : ¬ ∃ ρ σ, IsNearTransversal L ρ σ)
    (s : Finset (Fin n × Fin n)) (g : Fin n × Fin n → Fin n)
    (z : Fin n × Fin n → Fin n × Fin n)
    (strong : ∀ x ∈ s, ∀ y ∈ s, (z x).1 = (z y).1 ∨ (z x).2 = (z y).2 ∨
      L.mat (z x).1 (z x).2 = L.mat (z y).1 (z y).2 → g x=g y) :
    (s.image g).card < n-1 := by
  by_contra! h
  have sur : Set.SurjOn g s (s.image g) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,hx,rfl⟩
  obtain ⟨u,sub,inj,eq⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ sur
  have zi : Set.InjOn z u := by
    intro x hx y hy he
    exact inj hx hy (strong x (sub hx) y (sub hy) (.inl (congrArg Prod.fst he)))
  apply none
  apply near_of_cells L (u.image z)
  · rw [card_image_of_injOn zi,← card_image_of_injOn inj,eq]
    exact h
  intro i hi j hj hit
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact congrArg z (inj hx hy (strong x (sub hx) y (sub hy) hit))

/-- The three statements correspond to changing only three rows, only
    three columns or only cells bearing one of three old symbols. -/
theorem three_lines {n : ℕ} (L T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n))
    (size : ∀ b, (s b).card=n ∧ Function.Injective (fun x : s b => x.val.1) ∧
      Function.Injective (fun x : s b => x.val.2) ∧
      Function.Injective (fun x : s b => T.mat x.val.1 x.val.2))
    (cap : ∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1)
    (none : ¬ ∃ ρ σ, IsNearTransversal L ρ σ)
    (R : Finset (Fin n)) (three : R.card=3)
    (cover : (∀ i j, L.mat i j ≠ T.mat i j → i ∈ R) ∨
             (∀ i j, L.mat i j ≠ T.mat i j → j ∈ R) ∨
             (∀ i j, L.mat i j ≠ T.mat i j → T.mat i j ∈ R)) :
    3 ∣ n ∧ (univ.filter (fun x : Fin n × Fin n => L.mat x.1 x.2 ≠ T.mat x.1 x.2)).card = 2*n := by
  have hi {b} {f : Fin n × Fin n → Fin n} (i : Function.Injective fun x : s b => f x.val) :
      Set.InjOn f (s b) := fun x hx y hy e =>
    congrArg Subtype.val (i (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) e)
  have row (b : Fin n) : Set.InjOn (fun x : Fin n × Fin n => x.1) (↑(s b) : Set (Fin n × Fin n)) := hi (size b).2.1
  have col (b : Fin n) : Set.InjOn (fun x : Fin n × Fin n => x.2) (↑(s b) : Set (Fin n × Fin n)) := hi (size b).2.2.1
  have sym (b : Fin n) : Set.InjOn (fun x : Fin n × Fin n => T.mat x.1 x.2) (↑(s b) : Set (Fin n × Fin n)) := hi (f:=fun x => T.mat x.1 x.2) (size b).2.2.2
  have apply_three (f g h : Fin n × Fin n → Fin n) (init : ∀ b, Set.InjOn f (s b))
      (inj : Function.Injective fun x => (g x,h x))
      (compat : ∀ x, f x=g x ↔ L.mat x.1 x.2=T.mat x.1 x.2)
      (supp : ∀ x, f x ≠ g x → f x ∈ R ∧ g x ∈ R)
      (lost : ∀ b, ((s b).image g).card < n-1) :
      3 ∣ n ∧ (univ.filter (fun x : Fin n × Fin n => L.mat x.1 x.2 ≠ T.mat x.1 x.2)).card = 2*n := by
    obtain ⟨dv,diff,_⟩ := uniform_triple s R f g h (fun b => (size b).1) cap init three inj
      (fun x => or_iff_not_imp_left.mpr (supp x)) lost
    refine ⟨dv,?_⟩
    simpa only [ne_eq,compat] using diff
  rcases cover with cr|cc|cs

  · have move (x : Fin n × Fin n) : ∃ v, L.mat v x.2 = T.mat x.1 x.2 :=
      Finite.surjective_of_injective (L.col_injective x.2) _
    choose g hg using move
    have eq (x) : x.1=g x ↔ L.mat x.1 x.2=T.mat x.1 x.2 :=
      ⟨fun h => by rw [← hg x,h],fun h => L.col_injective x.2 (h.trans (hg x).symm)⟩
    apply apply_three Prod.fst g Prod.snd row _ eq
    · intro x hn
      refine ⟨cr _ _ (mt (eq x).mpr hn),cr (g x) x.2 ?_⟩
      intro bad
      exact hn (T.col_injective x.2 ((hg x).symm.trans bad))
    · intro b
      apply deficient L none (s b) g (fun x => (g x,x.2))
      intro x hx y hy e
      rcases e with e|e|e
      · exact e
      · exact congrArg g (col b hx hy e)
      · exact congrArg g (sym b hx hy ((hg x).symm.trans (e.trans (hg y))))
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      obtain ⟨e,rfl⟩ := Prod.mk.inj h
      exact Prod.ext (T.col_injective b ((hg (a,b)).symm.trans
        ((congrArg (fun i => L.mat i b) e).trans (hg (c,b))))) rfl
  · have move (x : Fin n × Fin n) : ∃ v, L.mat x.1 v = T.mat x.1 x.2 :=
      Finite.surjective_of_injective (L.row_injective x.1) _
    choose g hg using move
    have eq (x) : x.2=g x ↔ L.mat x.1 x.2=T.mat x.1 x.2 :=
      ⟨fun h => by rw [← hg x,h],fun h => L.row_injective x.1 (h.trans (hg x).symm)⟩
    apply apply_three Prod.snd g Prod.fst col _ eq
    · intro x hn
      refine ⟨cc _ _ (mt (eq x).mpr hn),cc x.1 (g x) ?_⟩
      intro bad
      exact hn (T.row_injective x.1 ((hg x).symm.trans bad))
    · intro b
      apply deficient L none (s b) g (fun x => (x.1,g x))
      intro x hx y hy e
      rcases e with e|e|e
      · exact congrArg g (row b hx hy e)
      · exact e
      · exact congrArg g (sym b hx hy ((hg x).symm.trans (e.trans (hg y))))
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      obtain ⟨e,rfl⟩ := Prod.mk.inj h
      exact Prod.ext rfl (T.row_injective a ((hg (a,b)).symm.trans
        ((congrArg (fun j => L.mat a j) e).trans (hg (a,d)))))
  · let g (x : Fin n × Fin n) := L.mat x.1 x.2
    apply apply_three (fun x => T.mat x.1 x.2) g Prod.fst sym _ (fun x => eq_comm)
    · intro x hn
      refine ⟨cs _ _ (Ne.symm hn),?_⟩
      obtain ⟨j,hj⟩ := Finite.surjective_of_injective (T.row_injective x.1) (g x)
      rw [← hj]
      apply cs
      intro bad
      have e : j = x.2 := L.row_injective x.1 (bad.trans hj)
      exact hn (e ▸ hj)
    · intro b
      apply deficient L none (s b) g id
      intro x hx y hy e
      rcases e with e|e|e
      · exact congrArg g (row b hx hy e)
      · exact congrArg g (col b hx hy e)
      · exact e
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      obtain ⟨e,rfl⟩ := Prod.mk.inj h
      exact Prod.ext rfl (L.row_injective a e)

/-- A Hall-type necessary condition for a blocked partial transversal.
    A family of k independent new cells must touch at least k surviving
    cells if the starting transversal lost exactly two. -/
theorem no_exchange {n : ℕ} (L T : LatinSquare n)
    (none : ¬ ∃ ρ σ, IsNearTransversal L ρ σ) (s : Finset (Fin n × Fin n))
    (size : s.card=n ∧ Function.Injective (fun x : s => x.val.1) ∧
      Function.Injective (fun x : s => x.val.2) ∧
      Function.Injective (fun x : s => T.mat x.val.1 x.val.2))
    (E : Finset (Fin n × Fin n))
    (good : ∀ x ∈ E, ∀ y ∈ E, x.1=y.1 ∨ x.2=y.2 ∨ L.mat x.1 x.2=L.mat y.1 y.2 → x=y) :
    let D := univ.filter (fun x : Fin n × Fin n => L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    E.card+2 ≤ (s ∩ D).card + ((s \ D).filter (fun y =>
      ∃ x ∈ E, x.1=y.1 ∨ x.2=y.2 ∨ L.mat x.1 x.2=L.mat y.1 y.2)).card := by
  intro D
  let hit (x y : Fin n × Fin n) := x.1=y.1 ∨ x.2=y.2 ∨ L.mat x.1 x.2=L.mat y.1 y.2
  let U := s \ D
  let H := U.filter fun y => ∃ x ∈ E, hit x y
  let V := U \ H
  have clean {x y} (hx : x ∈ E) (hy : y ∈ V) : ¬ hit x y := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hy
    exact fun h => hn (mem_filter.mpr ⟨hu,x,hx,h⟩)
  have dis : Disjoint E V := disjoint_left.mpr fun _ h h' => clean h h' (.inl rfl)
  have keep (x) (hx : x ∈ V) : x ∈ s ∧ L.mat x.1 x.2 = T.mat x.1 x.2 := by
    obtain ⟨mem,notD⟩ := mem_sdiff.mp (mem_sdiff.mp hx).1
    exact ⟨mem,Classical.byContradiction fun ne => notD (mem_filter.mpr ⟨mem_univ _,ne⟩)⟩
  change E.card+2 ≤ (s ∩ D).card + H.card
  by_contra! h
  apply none
  apply near_of_cells L (E ∪ V)
  · have c := card_inter_add_card_sdiff s D
    change (s ∩ D).card + U.card = s.card at c
    have d : V.card = U.card-H.card := card_sdiff_of_subset (filter_subset _ _)
    rw [card_union_of_disjoint dis]
    have := size.1
    omega
  intro x hx y hy e
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact good x hx y hy e
  · exact (clean hx hy e).elim
  · exact (clean hy hx (by unfold hit; rcases e with e|e|e <;> simp [e])).elim
  · obtain ⟨xs,xe⟩ := keep x hx
    obtain ⟨ys,ye⟩ := keep y hy
    rw [xe,ye] at e
    rcases e with e|e|e
    · exact congrArg Subtype.val (size.2.1 (a₁:=⟨x,xs⟩) (a₂:=⟨y,ys⟩) e)
    · exact congrArg Subtype.val (size.2.2.1 (a₁:=⟨x,xs⟩) (a₂:=⟨y,ys⟩) e)
    · exact congrArg Subtype.val (size.2.2.2 (a₁:=⟨x,xs⟩) (a₂:=⟨y,ys⟩) e)

/-- Three parallel lines, at the forced exact distance and order, with
    no successful exchange inserting at most three cells. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n)), 2 ≤ n →
    let D := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    (∀ b, (s b).card = n ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
      Function.Injective (fun x : s b ↦ x.val.2) ∧
      Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) →
    (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) →
    (∀ b, 2 ≤ (s b ∩ D).card) → D.card < 3 * n →
    (∀ r t : Fin n, ¬ ∀ x ∈ D, x.1 = r ∨ x.1 = t) →
    3 * n - D.card ≤ ((univ : Finset (Fin n)).filter fun b ↦ (s b ∩ D).card = 2).card →
    (∃ R : Finset (Fin n), R.card = 3 ∧
      ((∀ i j, L.mat i j ≠ T.mat i j → i ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → j ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → T.mat i j ∈ R))) →
    3 ∣ n → D.card = 2 * n →
    (∀ b, ∀ E : Finset (Fin n × Fin n), E.card ≤ 3 →
      (∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2 → x = y) →
      E.card + 2 ≤ (s b ∩ D).card + ((s b \ D).filter (fun y =>
        ∃ x ∈ E, x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2)).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

/-- The remaining supports with no such short exchange. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L T : LatinSquare n) (s : Fin n → Finset (Fin n × Fin n)), 2 ≤ n →
    let D := univ.filter (fun x : Fin n × Fin n ↦ L.mat x.1 x.2 ≠ T.mat x.1 x.2)
    (∀ b, (s b).card = n ∧ Function.Injective (fun x : s b ↦ x.val.1) ∧
      Function.Injective (fun x : s b ↦ x.val.2) ∧
      Function.Injective (fun x : s b ↦ T.mat x.val.1 x.val.2)) →
    (∀ x, (∑ b : Fin n, if x ∈ s b then 1 else 0) ≤ 1) →
    (∀ b, 2 ≤ (s b ∩ D).card) → D.card < 3 * n →
    (∀ r t : Fin n, ¬ ∀ x ∈ D, x.1 = r ∨ x.1 = t) →
    3 * n - D.card ≤ ((univ : Finset (Fin n)).filter fun b ↦ (s b ∩ D).card = 2).card →
    (¬ ∃ R : Finset (Fin n), R.card = 3 ∧
      ((∀ i j, L.mat i j ≠ T.mat i j → i ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → j ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → T.mat i j ∈ R))) →
    (∀ b, ∀ E : Finset (Fin n × Fin n), E.card ≤ 3 →
      (∀ x ∈ E, ∀ y ∈ E, x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2 → x = y) →
      E.card + 2 ≤ (s b ∩ D).card + ((s b \ D).filter (fun y =>
        ∃ x ∈ E, x.1 = y.1 ∨ x.2 = y.2 ∨ L.mat x.1 x.2 = L.mat y.1 y.2)).card) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1.H1 := by
  intro narrow wide n L T s hn D size cap hits lim rows num _
  by_contra none
  apply none
  by_cases h : ∃ R : Finset (Fin n), R.card = 3 ∧
      ((∀ i j, L.mat i j ≠ T.mat i j → i ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → j ∈ R) ∨
       (∀ i j, L.mat i j ≠ T.mat i j → T.mat i j ∈ R))
  · obtain ⟨R,three,cover⟩ := h
    obtain ⟨div,count⟩ := three_lines L T s size cap none R three cover
    exact narrow n L T s hn size cap hits lim rows num ⟨R,three,cover⟩ div count
      (fun b E _ hE => no_exchange L T none (s b) (size b) E hE)
  · exact wide n L T s hn size cap hits lim rows num h
      (fun b E _ hE => no_exchange L T none (s b) (size b) E hE)

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H2_R1_H1_R1
