import OMAStatements.S_mo_501115

/-!
# Proof of MathOverflow 501115: Compact Quantum Groups in the Locally Compact Framework

Zero-`Classical.choice` constructive proof of all 7 parts of `OMA.S_mo_501115.main`.
-/

namespace OMA.P_mo_501115

open OMA.S_mo_501115

/-! ## Section 1: Basic algebraic lemmas for OrderedField, StarField, VecSpace, StarAlg -/

private theorem of_add_zero (O : OrderedField) (a : O.R) : O.add a O.zero = a := by
  rw [O.add_comm, O.zero_add]

private theorem of_mul_one (O : OrderedField) (a : O.R) : O.mul a O.one = a := by
  rw [O.mul_comm, O.one_mul]

private theorem of_add_le_add_right (O : OrderedField) {a b : O.R} (c : O.R)
    (h : O.le a b) : O.le (O.add a c) (O.add b c) := by
  rw [O.add_comm a c, O.add_comm b c]
  exact O.add_le_add_left a b c h

private theorem of_add_le_add (O : OrderedField) {a b c d : O.R}
    (h1 : O.le a b) (h2 : O.le c d) : O.le (O.add a c) (O.add b d) :=
  O.le_trans _ _ _ (of_add_le_add_right O c h1) (O.add_le_add_left c d b h2)

private theorem of_mul_le_mul_of_nonneg_right (O : OrderedField) {a b c : O.R}
    (hc : O.le O.zero c) (h : O.le a b) : O.le (O.mul a c) (O.mul b c) := by
  rw [O.mul_comm a c, O.mul_comm b c]
  exact O.mul_le_mul_of_nonneg_left a b c hc h

private theorem of_le_of_lt (O : OrderedField) {a b : O.R} (h : O.lt a b) : O.le a b :=
  ((O.lt_iff a b).mp h).1

private theorem of_two_pos (O : OrderedField) : O.lt O.zero (O.add O.one O.one) :=
  O.pos_add O.one O.one O.zero_lt_one O.zero_lt_one

private theorem of_half_pos (O : OrderedField) {ε : O.R} (hε : O.lt O.zero ε) :
    O.lt O.zero (O.mul ε (O.inv (O.add O.one O.one))) :=
  O.pos_mul ε _ hε (O.pos_inv _ (of_two_pos O))

private theorem of_half_add_half (O : OrderedField) (ε : O.R) :
    O.add (O.mul ε (O.inv (O.add O.one O.one))) (O.mul ε (O.inv (O.add O.one O.one))) = ε := by
  have h2 := of_two_pos O
  have h1 : O.add (O.mul ε (O.inv (O.add O.one O.one))) (O.mul ε (O.inv (O.add O.one O.one))) =
      O.mul (O.mul ε (O.inv (O.add O.one O.one))) (O.add O.one O.one) := by
    rw [O.left_distrib, of_mul_one]
  rw [h1, O.mul_assoc, O.mul_comm (O.inv _) _, O.mul_inv_cancel _ h2, of_mul_one]

private theorem of_add_one_pos (O : OrderedField) {x : O.R} (hx : O.le O.zero x) :
    O.lt O.zero (O.add x O.one) := by
  have hle : O.le O.one (O.add x O.one) := by
    have h := of_add_le_add_right O O.one hx
    rw [O.zero_add] at h
    exact h
  have h0le : O.le O.zero (O.add x O.one) := O.le_trans _ _ _ (of_le_of_lt O O.zero_lt_one) hle
  refine (O.lt_iff _ _).mpr ⟨h0le, ?_⟩
  intro heq
  rw [← heq] at hle
  exact ((O.lt_iff _ _).mp O.zero_lt_one).2 (O.le_antisymm _ _ (of_le_of_lt O O.zero_lt_one) hle)

private theorem of_le_add_one (O : OrderedField) (x : O.R) : O.le x (O.add x O.one) := by
  have h := O.add_le_add_left O.zero O.one x (of_le_of_lt O O.zero_lt_one)
  rw [of_add_zero] at h
  exact h

private theorem of_mul_div_add_one_le (O : OrderedField) {x ε : O.R}
    (hx : O.le O.zero x) (hε : O.lt O.zero ε) :
    O.le (O.mul x (O.mul ε (O.inv (O.add x O.one)))) ε := by
  have hpos : O.lt O.zero (O.add x O.one) := of_add_one_pos O hx
  have hinv_nn : O.le O.zero (O.inv (O.add x O.one)) := of_le_of_lt O (O.pos_inv _ hpos)
  have hmul_nn : O.le O.zero (O.mul ε (O.inv (O.add x O.one))) :=
    of_le_of_lt O (O.pos_mul _ _ hε (O.pos_inv _ hpos))
  have hstep := of_mul_le_mul_of_nonneg_right O hmul_nn (of_le_add_one O x)
  have hrhs : O.mul (O.add x O.one) (O.mul ε (O.inv (O.add x O.one))) = ε := by
    rw [O.mul_comm ε _, ← O.mul_assoc, O.mul_inv_cancel _ hpos, O.one_mul]
  rw [hrhs] at hstep
  exact hstep

private theorem sf_add_zero (F : StarField) (a : F.K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem sf_add_right_neg (F : StarField) (a : F.K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem sf_add_left_cancel (F : StarField) {a b c : F.K}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem sf_mul_one (F : StarField) (a : F.K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem sf_right_distrib (F : StarField) (a b c : F.K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem sf_mul_zero (F : StarField) (a : F.K) : F.mul a F.zero = F.zero := by
  apply sf_add_left_cancel F (a := F.mul a F.zero)
  rw [← F.left_distrib, F.zero_add, sf_add_zero]

private theorem sf_zero_mul (F : StarField) (a : F.K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, sf_mul_zero]

private theorem vs_add_zero {F : StarField} (M : VecSpace F) (x : M.V) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem vs_add_right_neg {F : StarField} (M : VecSpace F) (x : M.V) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem vs_add_left_cancel {F : StarField} (M : VecSpace F) {x y z : M.V}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem vs_add_left_comm {F : StarField} (M : VecSpace F) (x y z : M.V) :
    M.add x (M.add y z) = M.add y (M.add x z) := by
  rw [← M.add_assoc, M.add_comm x y, M.add_assoc]

private theorem vs_zero_smul {F : StarField} (M : VecSpace F) (x : M.V) :
    M.smul F.zero x = M.zero := by
  apply vs_add_left_cancel M (x := M.smul F.zero x)
  rw [← M.add_smul, F.zero_add, vs_add_zero]

private theorem vs_smul_zero {F : StarField} (M : VecSpace F) (c : F.K) :
    M.smul c M.zero = M.zero := by
  apply vs_add_left_cancel M (x := M.smul c M.zero)
  rw [← M.smul_add, M.zero_add, vs_add_zero]

private theorem vs_neg_unique {F : StarField} (M : VecSpace F) {x y : M.V}
    (h : M.add x y = M.zero) : y = M.neg x := by
  apply vs_add_left_cancel M (x := x)
  rw [h, vs_add_right_neg]

private theorem vs_neg_smul {F : StarField} (M : VecSpace F) (c : F.K) (x : M.V) :
    M.smul (F.neg c) x = M.neg (M.smul c x) := by
  apply vs_neg_unique M
  rw [← M.add_smul, sf_add_right_neg, vs_zero_smul]

private theorem vs_smul_neg {F : StarField} (M : VecSpace F) (c : F.K) (x : M.V) :
    M.smul c (M.neg x) = M.neg (M.smul c x) := by
  apply vs_neg_unique M
  rw [← M.smul_add, vs_add_right_neg, vs_smul_zero]

private theorem vs_neg_add {F : StarField} (M : VecSpace F) (x y : M.V) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply vs_neg_unique M
  rw [M.add_assoc, vs_add_left_comm M y (M.neg x) (M.neg y), vs_add_right_neg,
      vs_add_zero, vs_add_right_neg]

private theorem vs_neg_eq_smul {F : StarField} (M : VecSpace F) (x : M.V) :
    M.neg x = M.smul (F.neg F.one) x := by
  rw [vs_neg_smul, M.one_smul]

private theorem sa_mul_zero {F : StarField} (A : StarAlg F) (a : A.V) :
    A.mul a A.zero = A.zero := by
  apply vs_add_left_cancel A.toVecSpace (x := A.mul a A.zero)
  rw [← A.left_distrib, A.zero_add, vs_add_zero]

private theorem sa_zero_mul {F : StarField} (A : StarAlg F) (a : A.V) :
    A.mul A.zero a = A.zero := by
  apply vs_add_left_cancel A.toVecSpace (x := A.mul A.zero a)
  rw [← A.right_distrib, A.zero_add, vs_add_zero]

private theorem sa_mul_neg {F : StarField} (A : StarAlg F) (a b : A.V) :
    A.mul a (A.neg b) = A.neg (A.mul a b) := by
  apply vs_neg_unique A.toVecSpace
  rw [← A.left_distrib, vs_add_right_neg, sa_mul_zero]

private theorem sa_neg_mul {F : StarField} (A : StarAlg F) (a b : A.V) :
    A.mul (A.neg a) b = A.neg (A.mul a b) := by
  apply vs_neg_unique A.toVecSpace
  rw [← A.right_distrib, vs_add_right_neg, sa_zero_mul]

private theorem sa_star_zero {F : StarField} (A : StarAlg F) :
    A.star A.zero = A.zero := by
  apply vs_add_left_cancel A.toVecSpace (x := A.star A.zero)
  rw [← A.star_add, A.zero_add, vs_add_zero]

private theorem sa_star_neg {F : StarField} (A : StarAlg F) (a : A.V) :
    A.star (A.neg a) = A.neg (A.star a) := by
  apply vs_neg_unique A.toVecSpace
  rw [← A.star_add, vs_add_right_neg, sa_star_zero]

private abbrev scalarVecSpace (F : StarField) : VecSpace F where
  V := F.K
  zero := F.zero
  add := F.add
  neg := F.neg
  smul := F.mul
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_left_neg := F.add_left_neg
  smul_add := F.left_distrib
  add_smul := sf_right_distrib F
  mul_smul := F.mul_assoc
  one_smul := F.one_mul

/-! ## Section 2: Foldr, eval2, and eval3 lemmas -/

private theorem foldr_add_hom {α : Type} {F : StarField} {M₁ M₂ : VecSpace F}
    (f : M₁.V → M₂.V) (hf0 : f M₁.zero = M₂.zero)
    (hfa : ∀ x y, f (M₁.add x y) = M₂.add (f x) (f y))
    (g : α → M₁.V) : ∀ l : List α,
    f (l.foldr (fun x acc => M₁.add (g x) acc) M₁.zero) =
    l.foldr (fun x acc => M₂.add (f (g x)) acc) M₂.zero
  | [] => hf0
  | x :: xs => by
      simp only [List.foldr]
      rw [hfa, foldr_add_hom f hf0 hfa g xs]

private theorem foldr_add_append {α : Type} {F : StarField} (M : VecSpace F)
    (g : α → M.V) : ∀ l₁ l₂ : List α,
    (l₁ ++ l₂).foldr (fun x acc => M.add (g x) acc) M.zero =
    M.add (l₁.foldr (fun x acc => M.add (g x) acc) M.zero)
          (l₂.foldr (fun x acc => M.add (g x) acc) M.zero)
  | [], l₂ => by simp only [List.nil_append, List.foldr, M.zero_add]
  | x :: xs, l₂ => by
      simp only [List.cons_append, List.foldr]
      rw [foldr_add_append M g xs l₂, M.add_assoc]

private theorem foldr_add_map {α β : Type} {F : StarField} (M : VecSpace F)
    (f : α → β) (g : β → M.V) : ∀ l : List α,
    (l.map f).foldr (fun y acc => M.add (g y) acc) M.zero =
    l.foldr (fun x acc => M.add (g (f x)) acc) M.zero
  | [] => rfl
  | x :: xs => by
      simp only [List.map, List.foldr]
      rw [foldr_add_map M f g xs]

private theorem foldr_add_flatMap {α β : Type} {F : StarField} (M : VecSpace F)
    (f : α → List β) (g : β → M.V) : ∀ l : List α,
    (l.flatMap f).foldr (fun y acc => M.add (g y) acc) M.zero =
    l.foldr (fun x acc => M.add ((f x).foldr (fun y acc2 => M.add (g y) acc2) M.zero) acc) M.zero
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, List.foldr]
      rw [foldr_add_append M g (f x) (xs.flatMap f), foldr_add_flatMap M f g xs]

private theorem foldr_add_swap {α β : Type} {F : StarField} (M : VecSpace F)
    (g : α → β → M.V) : ∀ (l₁ : List α) (l₂ : List β),
    l₁.foldr (fun x acc1 => M.add (l₂.foldr (fun y acc2 => M.add (g x y) acc2) M.zero) acc1) M.zero =
    l₂.foldr (fun y acc2 => M.add (l₁.foldr (fun x acc1 => M.add (g x y) acc1) M.zero) acc2) M.zero
  | [], l₂ => by
      induction l₂ with
      | nil => rfl
      | cons y ys ih => dsimp only [List.foldr]; rw [M.zero_add]; exact ih
  | x :: xs, l₂ => by
      simp only [List.foldr]
      rw [foldr_add_swap M g xs l₂]
      induction l₂ with
      | nil => simp only [List.foldr, M.zero_add]
      | cons y ys ih =>
          simp only [List.foldr]
          rw [← ih, M.add_assoc, M.add_assoc]; congr 1; exact vs_add_left_comm M _ _ _

private theorem eval2_eq_foldr {F : StarField} {A M : VecSpace F} (B : BilinMap F A M) :
    ∀ l : List (A.V × A.V),
      eval2 B l = l.foldr (fun p acc => M.add (B.fn p.1 p.2) acc) M.zero
  | [] => rfl
  | (_, _) :: xs => by simp only [eval2, List.foldr, eval2_eq_foldr B xs]

private theorem eval3_eq_foldr {F : StarField} {A M : VecSpace F} (T : TrilinMap F A M) :
    ∀ l : List (A.V × A.V × A.V),
      eval3 T l = l.foldr (fun p acc => M.add (T.fn p.1 p.2.1 p.2.2) acc) M.zero
  | [] => rfl
  | (_, _, _) :: xs => by simp only [eval3, List.foldr, eval3_eq_foldr T xs]

private theorem eval2_append {F : StarField} {A M : VecSpace F} (B : BilinMap F A M)
    (l₁ l₂ : List (A.V × A.V)) :
    eval2 B (l₁ ++ l₂) = M.add (eval2 B l₁) (eval2 B l₂) := by
  rw [eval2_eq_foldr, eval2_eq_foldr, eval2_eq_foldr, foldr_add_append]

private theorem eval2_flatMap {α : Type} {F : StarField} {A M : VecSpace F}
    (B : BilinMap F A M) (f : α → List (A.V × A.V)) (l : List α) :
    eval2 B (l.flatMap f) =
    l.foldr (fun x acc => M.add (eval2 B (f x)) acc) M.zero := by
  rw [eval2_eq_foldr, foldr_add_flatMap]
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr, eval2_eq_foldr, ih]

private theorem eval3_flatMap {α : Type} {F : StarField} {A M : VecSpace F}
    (T : TrilinMap F A M) (f : α → List (A.V × A.V × A.V)) (l : List α) :
    eval3 T (l.flatMap f) =
    l.foldr (fun x acc => M.add (eval3 T (f x)) acc) M.zero := by
  rw [eval3_eq_foldr, foldr_add_flatMap]
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr, eval3_eq_foldr, ih]

/-! ## Section 3: Haar Antipode Invariance and Strong Invariance -/

private theorem haar_S_inv {F : StarField} (G : HopfStarHaarAlg F) (a : G.V) :
    G.h (G.S a) = G.h a := by
  -- Step 1: Apply h ∘ S to h_left_inv a
  have h1 : (G.delta a).foldr (fun p acc => F.add (F.mul (G.h p.2) (G.h (G.S p.1))) acc) F.zero =
      G.h a := by
    have hS0 : G.h (G.S G.zero) = F.zero := by
      have h0 : G.S G.zero = G.zero := by
        apply vs_add_left_cancel G.toVecSpace (x := G.S G.zero)
        rw [← G.S_add, G.zero_add, vs_add_zero]
      rw [h0, G.h_zero]
    have hSa : ∀ x y, G.h (G.S (G.add x y)) = F.add (G.h (G.S x)) (G.h (G.S y)) := fun x y => by
      rw [G.S_add, G.h_add]
    have hstep := congrArg (fun z => G.h (G.S z)) (G.h_left_inv a)
    rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := scalarVecSpace F)
          (fun z => G.h (G.S z)) hS0 hSa (fun p => G.smul (G.h p.2) p.1) (G.delta a)] at hstep
    simp only [scalarVecSpace, G.S_smul, G.h_smul, G.S_one, G.h_one, sf_mul_one] at hstep
    exact hstep
  -- Step 2: From h_left_inv (S z) and delta_S z: ∑ h(S z₁) • S z₂ = h(S z) • 1
  have h2 : ∀ z, (G.delta z).foldr (fun p acc => G.add (G.smul (G.h (G.S p.1)) (G.S p.2)) acc) G.zero =
      G.smul (G.h (G.S z)) G.one := by
    intro z
    let B : BilinMap F G.toVecSpace G.toVecSpace := {
      fn := fun u v => G.smul (G.h v) u
      map_add_left := fun x y w => G.smul_add (G.h w) x y
      map_smul_left := fun c x w => by rw [← G.mul_smul, F.mul_comm, G.mul_smul]
      map_add_right := fun x y w => by rw [G.h_add, G.add_smul]
      map_smul_right := fun c x y => by rw [G.h_smul, G.mul_smul]
    }
    have hds := G.delta_S z G.toVecSpace B
    rw [eval2_eq_foldr, eval2_eq_foldr, foldr_add_map] at hds
    have hli := G.h_left_inv (G.S z)
    rw [← hds]
    exact hli
  -- Step 3: Evaluate T(x, y, z) = h(S x) • (S y * z) on coassoc a
  let T : TrilinMap F G.toVecSpace G.toVecSpace := {
    fn := fun x y z => G.smul (G.h (G.S x)) (G.mul (G.S y) z)
    map_add_1 := fun x₁ x₂ y z => by rw [G.S_add, G.h_add, G.add_smul]
    map_smul_1 := fun c x y z => by rw [G.S_smul, G.h_smul, G.mul_smul]
    map_add_2 := fun x y₁ y₂ z => by rw [G.S_add, G.right_distrib, G.smul_add]
    map_smul_2 := fun c x y z => by
      rw [G.S_smul, G.smul_mul, ← G.mul_smul, F.mul_comm, G.mul_smul]
    map_add_3 := fun x y z₁ z₂ => by rw [G.left_distrib, G.smul_add]
    map_smul_3 := fun c x y z => by
      rw [G.mul_smul_right, ← G.mul_smul, F.mul_comm, G.mul_smul]
  }
  have hco := G.coassoc a G.toVecSpace T
  -- Simplify LHS of hco: ∑_a (∑_{a₁} h(S a₁₁) • S a₁₂) * a₂ = ∑_a h(S a₁) • a₂
  have hLHS : eval3 T ((G.delta a).flatMap (fun p => (G.delta p.1).map (fun q => (q.1, q.2, p.2)))) =
      (G.delta a).foldr (fun p acc => G.add (G.smul (G.h (G.S p.1)) p.2) acc) G.zero := by
    rw [eval3_flatMap]
    induction (G.delta a) with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldr]
        rw [ih, eval3_eq_foldr, foldr_add_map]
        have hinner : (G.delta p.1).foldr
            (fun q acc => G.add (G.smul (G.h (G.S q.1)) (G.mul (G.S q.2) p.2)) acc) G.zero =
            G.mul ((G.delta p.1).foldr
              (fun q acc => G.add (G.smul (G.h (G.S q.1)) (G.S q.2)) acc) G.zero) p.2 := by
          rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
                (fun w => G.mul w p.2) (sa_zero_mul G.toStarAlg p.2)
                (fun u v => G.right_distrib u v p.2)]
          induction (G.delta p.1) with
          | nil => rfl
          | cons q qs ihq => simp only [List.foldr, G.smul_mul, ihq]
        change G.add ((G.delta p.1).foldr
          (fun q acc => G.add (G.smul (G.h (G.S q.1)) (G.mul (G.S q.2) p.2)) acc) G.zero) _ = _
        rw [hinner, h2 p.1, G.smul_mul, G.one_mul]
  -- Simplify RHS of hco: ∑_a h(S a₁) • (∑_{a₂} S a₂₁ * a₂₂) = h(S a) • 1
  have hRHS : eval3 T ((G.delta a).flatMap (fun p => (G.delta p.2).map (fun q => (p.1, q.1, q.2)))) =
      G.smul (G.h (G.S a)) G.one := by
    rw [eval3_flatMap]
    have hstep1 : (G.delta a).foldr
        (fun p acc => G.add (eval3 T ((G.delta p.2).map (fun q => (p.1, q.1, q.2)))) acc) G.zero =
        (G.delta a).foldr
        (fun p acc => G.add (G.smul (F.mul (G.h (G.S p.1)) (G.eps p.2)) G.one) acc) G.zero := by
      induction (G.delta a) with
      | nil => rfl
      | cons p ps ih =>
          simp only [List.foldr]
          rw [ih, eval3_eq_foldr, foldr_add_map]
          have hinner : (G.delta p.2).foldr
              (fun q acc => G.add (G.smul (G.h (G.S p.1)) (G.mul (G.S q.1) q.2)) acc) G.zero =
              G.smul (G.h (G.S p.1)) ((G.delta p.2).foldr
                (fun q acc => G.add (G.mul (G.S q.1) q.2) acc) G.zero) := by
            rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
                  (G.smul (G.h (G.S p.1))) (vs_smul_zero G.toVecSpace _)
                  (G.smul_add _)]
          change G.add ((G.delta p.2).foldr
            (fun q acc => G.add (G.smul (G.h (G.S p.1)) (G.mul (G.S q.1) q.2)) acc) G.zero) _ = _
          rw [hinner, G.antipode_left p.2, G.mul_smul]
    rw [hstep1]
    have hS0 : G.smul (G.h (G.S G.zero)) G.one = G.zero := by
      have h0 : G.S G.zero = G.zero := by
        apply vs_add_left_cancel G.toVecSpace (x := G.S G.zero)
        rw [← G.S_add, G.zero_add, vs_add_zero]
      rw [h0, G.h_zero, vs_zero_smul]
    have hSa : ∀ x y, G.smul (G.h (G.S (G.add x y))) G.one =
        G.add (G.smul (G.h (G.S x)) G.one) (G.smul (G.h (G.S y)) G.one) := fun x y => by
      rw [G.S_add, G.h_add, G.add_smul]
    have hcr := congrArg (fun z => G.smul (G.h (G.S z)) G.one) (G.counit_right a)
    rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
          (fun z => G.smul (G.h (G.S z)) G.one) hS0 hSa] at hcr
    rw [← hcr]
    induction (G.delta a) with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldr]
        rw [G.S_smul, G.h_smul, F.mul_comm (G.eps p.2), ih]
  -- Step 4: Apply h to hLHS = hRHS and compare with h1
  have hmid : (G.delta a).foldr (fun p acc => G.add (G.smul (G.h (G.S p.1)) p.2) acc) G.zero =
      G.smul (G.h (G.S a)) G.one := by
    rw [← hLHS, hco, hRHS]
  have h3 := congrArg G.h hmid
  rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := scalarVecSpace F)
        G.h G.h_zero G.h_add] at h3
  simp only [scalarVecSpace, G.h_smul, G.h_one, sf_mul_one] at h3
  rw [← h3, ← h1]
  induction (G.delta a) with
  | nil => rfl
  | cons p ps ih => simp only [List.foldr, F.mul_comm (G.h (G.S p.1)) (G.h p.2), ih]

private theorem strong_invariance {F : StarField} (G : HopfStarHaarAlg F) (a b : G.V) :
    (G.delta a).foldr
      (fun p acc => G.add (G.smul (haarInner G p.1 b) (G.star p.2)) acc) G.zero =
    (G.delta b).foldr
      (fun q acc => G.add (G.smul (haarInner G a q.1) (G.S q.2)) acc) G.zero := by
  -- Define trilinear map T(x, y, z) = ∑_{(a₁,a₂)∈Δ(a)} h(a₁* x) • (a₂* y S(z))
  let T : TrilinMap F G.toVecSpace G.toVecSpace := {
    fn := fun x y z =>
      (G.delta a).foldr
        (fun p acc => G.add (G.smul (G.h (G.mul (G.star p.1) x))
          (G.mul (G.star p.2) (G.mul y (G.S z)))) acc) G.zero
    map_add_1 := fun x₁ x₂ y z => by
      induction (G.delta a) with
      | nil => symm; exact G.zero_add G.zero
      | cons p ps ih =>
          dsimp only [List.foldr]
          rw [ih, G.left_distrib, G.h_add, G.add_smul,
              G.add_assoc, G.add_assoc, vs_add_left_comm G.toVecSpace (G.smul (G.h (G.mul (G.star p.1) x₂)) _)]
    map_smul_1 := fun c x y z => by
      rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
            (G.smul c) (vs_smul_zero G.toVecSpace c) (G.smul_add c)]
      induction (G.delta a) with
      | nil => rfl
      | cons p ps ih =>
          dsimp only [List.foldr]
          rw [ih]; congr 1; rw [G.mul_smul_right, G.h_smul, G.mul_smul]
    map_add_2 := fun x y₁ y₂ z => by
      induction (G.delta a) with
      | nil => symm; exact G.zero_add G.zero
      | cons p ps ih =>
          dsimp only [List.foldr]
          rw [ih, G.right_distrib, G.left_distrib, G.smul_add,
              G.add_assoc, G.add_assoc, vs_add_left_comm G.toVecSpace (G.smul _ (G.mul (G.star p.2) (G.mul y₂ (G.S z))))]
    map_smul_2 := fun c x y z => by
      rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
            (G.smul c) (vs_smul_zero G.toVecSpace c) (G.smul_add c)]
      induction (G.delta a) with
      | nil => rfl
      | cons p ps ih =>
          dsimp only [List.foldr]
          rw [ih]; congr 1; rw [G.smul_mul, G.mul_smul_right, ← G.mul_smul, F.mul_comm, G.mul_smul]
    map_add_3 := fun x y z₁ z₂ => by
      induction (G.delta a) with
      | nil => symm; exact G.zero_add G.zero
      | cons p ps ih =>
          dsimp only [List.foldr]
          rw [ih, G.S_add, G.left_distrib, G.left_distrib, G.smul_add,
              G.add_assoc, G.add_assoc, vs_add_left_comm G.toVecSpace (G.smul _ (G.mul (G.star p.2) (G.mul y (G.S z₂))))]
    map_smul_3 := fun c x y z => by
      rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
            (G.smul c) (vs_smul_zero G.toVecSpace c) (G.smul_add c)]
      induction (G.delta a) with
      | nil => rfl
      | cons p ps ih =>
          dsimp only [List.foldr]
          rw [ih]; congr 1; rw [G.S_smul, G.mul_smul_right, G.mul_smul_right, ← G.mul_smul, F.mul_comm, G.mul_smul]
  }
  have hco := G.coassoc b G.toVecSpace T
  -- Evaluate RHS of hco (coassoc on b): equals LHS of strong_invariance
  have hRHS : eval3 T ((G.delta b).flatMap (fun p => (G.delta p.2).map (fun q => (p.1, q.1, q.2)))) =
      (G.delta a).foldr
        (fun p acc => G.add (G.smul (haarInner G p.1 b) (G.star p.2)) acc) G.zero := by
    rw [eval3_flatMap]
    have hinner : ∀ b₁ b₂,
        eval3 T ((G.delta b₂).map (fun q => (b₁, q.1, q.2))) =
        (G.delta a).foldr
          (fun p acc => G.add (G.smul (G.h (G.mul (G.star p.1) (G.smul (G.eps b₂) b₁))) (G.star p.2)) acc) G.zero := by
      intro b₁ b₂
      rw [eval3_eq_foldr, foldr_add_map]
      change (G.delta b₂).foldr (fun q acc1 =>
        G.add ((G.delta a).foldr (fun p acc2 =>
          G.add (G.smul (G.h (G.mul (G.star p.1) b₁))
            (G.mul (G.star p.2) (G.mul q.1 (G.S q.2)))) acc2) G.zero) acc1) G.zero = _
      rw [foldr_add_swap]
      induction (G.delta a) with
      | nil => rfl
      | cons p ps ih =>
          simp only [List.foldr]
          rw [ih]
          have hf : (G.delta b₂).foldr (fun q acc =>
              G.add (G.smul (G.h (G.mul (G.star p.1) b₁))
                (G.mul (G.star p.2) (G.mul q.1 (G.S q.2)))) acc) G.zero =
              G.smul (G.h (G.mul (G.star p.1) b₁))
                (G.mul (G.star p.2)
                  ((G.delta b₂).foldr (fun q acc => G.add (G.mul q.1 (G.S q.2)) acc) G.zero)) := by
            rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
                  (fun w => G.smul (G.h (G.mul (G.star p.1) b₁)) (G.mul (G.star p.2) w))
                  (by rw [sa_mul_zero, vs_smul_zero])
                  (fun u v => by rw [G.left_distrib, G.smul_add])]
          rw [hf, G.antipode_right b₂, G.mul_smul_right, G.mul_one,
              ← G.mul_smul, F.mul_comm, G.mul_smul_right, G.h_smul]
    have hsum : (G.delta b).foldr
        (fun q acc => G.add (eval3 T ((G.delta q.2).map (fun r => (q.1, r.1, r.2)))) acc) G.zero =
        (G.delta a).foldr
        (fun p acc => G.add ((G.delta b).foldr (fun q acc2 =>
          G.add (G.smul (G.h (G.mul (G.star p.1) (G.smul (G.eps q.2) q.1))) (G.star p.2)) acc2) G.zero) acc) G.zero := by
      have hrep : (G.delta b).foldr
          (fun q acc => G.add (eval3 T ((G.delta q.2).map (fun r => (q.1, r.1, r.2)))) acc) G.zero =
          (G.delta b).foldr
          (fun q acc => G.add ((G.delta a).foldr
            (fun p acc2 => G.add (G.smul (G.h (G.mul (G.star p.1) (G.smul (G.eps q.2) q.1))) (G.star p.2)) acc2) G.zero) acc) G.zero := by
        induction (G.delta b) with
        | nil => rfl
        | cons q qs ih => simp only [List.foldr]; rw [hinner, ih]
      rw [hrep, foldr_add_swap]
    rw [hsum]
    induction (G.delta a) with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldr]
        rw [ih]
        have hcr := congrArg (fun w => G.smul (G.h (G.mul (G.star p.1) w)) (G.star p.2)) (G.counit_right b)
        rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
              (fun w => G.smul (G.h (G.mul (G.star p.1) w)) (G.star p.2))
              (by rw [sa_mul_zero, G.h_zero, vs_zero_smul])
              (fun u v => by rw [G.left_distrib, G.h_add, G.add_smul])] at hcr
        rw [hcr]
        rfl
  -- Evaluate LHS of hco: equals RHS of strong_invariance
  have hLHS : eval3 T ((G.delta b).flatMap (fun p => (G.delta p.1).map (fun q => (q.1, q.2, p.2)))) =
      (G.delta b).foldr
        (fun q acc => G.add (G.smul (haarInner G a q.1) (G.S q.2)) acc) G.zero := by
    rw [eval3_flatMap]
    induction (G.delta b) with
    | nil => rfl
    | cons q qs ih =>
        simp only [List.foldr]
        rw [ih, eval3_eq_foldr, foldr_add_map]
        -- Inner sum: ∑_{(b₁₁,b₁₂)∈Δ(q.1)} ∑_{(a₁,a₂)∈Δ(a)} h(a₁* b₁₁) • (a₂* b₁₂ S(q.2))
        let Bq : BilinMap F G.toVecSpace G.toVecSpace := {
          fn := fun u v => G.smul (G.h u) (G.mul v (G.S q.2))
          map_add_left := fun x y w => by rw [G.h_add, G.add_smul]
          map_smul_left := fun c x w => by rw [G.h_smul, G.mul_smul]
          map_add_right := fun x y w => by rw [G.right_distrib, G.smul_add]
          map_smul_right := fun c x y => by
            rw [G.smul_mul, ← G.mul_smul, F.mul_comm, G.mul_smul]
        }
        have hstep1 : (G.delta q.1).foldr (fun r acc1 =>
            G.add ((G.delta a).foldr (fun p acc2 =>
              G.add (G.smul (G.h (G.mul (G.star p.1) r.1))
                (G.mul (G.star p.2) (G.mul r.2 (G.S q.2)))) acc2) G.zero) acc1) G.zero =
            eval2 Bq (tMul G.toStarAlg (tStar G.toStarAlg (G.delta a)) (G.delta q.1)) := by
          rw [foldr_add_swap]
          unfold tMul tStar
          rw [eval2_flatMap, foldr_add_map]
          induction (G.delta a) with
          | nil => rfl
          | cons p ps ihp =>
              simp only [List.foldr]
              rw [ihp, eval2_eq_foldr, foldr_add_map]
              congr 1
              induction (G.delta q.1) with
              | nil => rfl
              | cons r rs ihr =>
                  simp only [List.foldr]
                  rw [ihr]
                  change G.add (G.smul _ (G.mul (G.star p.2) (G.mul r.2 (G.S q.2)))) _ =
                         G.add (G.smul _ (G.mul (G.mul (G.star p.2) r.2) (G.S q.2))) _
                  rw [G.mul_assoc]
        -- Replace tStar (delta a) with delta (star a) inside tMul
        have hstep2 : eval2 Bq (tMul G.toStarAlg (tStar G.toStarAlg (G.delta a)) (G.delta q.1)) =
            eval2 Bq (tMul G.toStarAlg (G.delta (G.star a)) (G.delta q.1)) := by
          let Bleft : BilinMap F G.toVecSpace G.toVecSpace := {
            fn := fun u v =>
              (G.delta q.1).foldr (fun r acc => G.add (Bq.fn (G.mul u r.1) (G.mul v r.2)) acc) G.zero
            map_add_left := fun x y w => by
              induction (G.delta q.1) with
              | nil => symm; exact G.zero_add G.zero
              | cons r rs ihr =>
                  simp only [List.foldr]
                  rw [G.right_distrib, Bq.map_add_left, ihr,
                      G.add_assoc, G.add_assoc, vs_add_left_comm G.toVecSpace (Bq.fn (G.mul y r.1) _)]
            map_smul_left := fun c x w => by
              rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
                    (G.smul c) (vs_smul_zero G.toVecSpace c) (G.smul_add c)]
              induction (G.delta q.1) with
              | nil => rfl
              | cons r rs _ => simp only [List.foldr, G.smul_mul, Bq.map_smul_left]
            map_add_right := fun x y w => by
              induction (G.delta q.1) with
              | nil => symm; exact G.zero_add G.zero
              | cons r rs ihr =>
                  simp only [List.foldr]
                  rw [G.right_distrib, Bq.map_add_right, ihr,
                      G.add_assoc, G.add_assoc, vs_add_left_comm G.toVecSpace (Bq.fn _ (G.mul w r.2))]
            map_smul_right := fun c x y => by
              rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
                    (G.smul c) (vs_smul_zero G.toVecSpace c) (G.smul_add c)]
              induction (G.delta q.1) with
              | nil => rfl
              | cons r rs _ => simp only [List.foldr, G.smul_mul, Bq.map_smul_right]
          }
          have heval : ∀ l, eval2 Bq (tMul G.toStarAlg l (G.delta q.1)) = eval2 Bleft l := by
            intro l
            unfold tMul
            rw [eval2_flatMap, eval2_eq_foldr]
            induction l with
            | nil => rfl
            | cons p ps ihp =>
                simp only [List.foldr]
                rw [ihp, eval2_eq_foldr, foldr_add_map]
          rw [heval, heval, G.delta_star a G.toVecSpace Bleft]
        -- Replace tMul (delta (star a)) (delta q.1) with delta (star a * q.1)
        have hstep3 : eval2 Bq (tMul G.toStarAlg (G.delta (G.star a)) (G.delta q.1)) =
            eval2 Bq (G.delta (G.mul (G.star a) q.1)) :=
          (G.delta_mul (G.star a) q.1 G.toVecSpace Bq).symm
        -- Evaluate eval2 Bq (delta (star a * q.1)) using h_right_inv
        have hstep4 : eval2 Bq (G.delta (G.mul (G.star a) q.1)) =
            G.smul (haarInner G a q.1) (G.S q.2) := by
          rw [eval2_eq_foldr]
          have hmul : (G.delta (G.mul (G.star a) q.1)).foldr
              (fun p acc => G.add (G.smul (G.h p.1) (G.mul p.2 (G.S q.2))) acc) G.zero =
              G.mul ((G.delta (G.mul (G.star a) q.1)).foldr
                (fun p acc => G.add (G.smul (G.h p.1) p.2) acc) G.zero) (G.S q.2) := by
            rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := G.toVecSpace)
                  (fun w => G.mul w (G.S q.2)) (sa_zero_mul G.toStarAlg _)
                  (fun u v => G.right_distrib u v _)]
            induction (G.delta (G.mul (G.star a) q.1)) with
            | nil => rfl
            | cons p ps ihp => simp only [List.foldr, G.smul_mul, ihp]
          change (G.delta (G.mul (G.star a) q.1)).foldr
            (fun p acc => G.add (G.smul (G.h p.1) (G.mul p.2 (G.S q.2))) acc) G.zero = _
          rw [hmul, G.h_right_inv, G.smul_mul, G.one_mul]
          rfl
        change G.add ((G.delta q.1).foldr (fun r acc1 =>
          G.add ((G.delta a).foldr (fun p acc2 =>
            G.add (G.smul (G.h (G.mul (G.star p.1) r.1))
              (G.mul (G.star p.2) (G.mul r.2 (G.S q.2)))) acc2) G.zero) acc1) G.zero) _ = _
        rw [hstep1, hstep2, hstep3, hstep4]
  rw [← hRHS, ← hco, hLHS]

/-! ## Section 4: Unitarity, Algebraic Inverse/Adjoint, and Pentagonal Law of W -/

private theorem tensorInner_append_left {F : StarField} (G : HopfStarHaarAlg F)
    (u₁ u₂ v : List (G.V × G.V)) :
    tensorInner G (u₁ ++ u₂) v = F.add (tensorInner G u₁ v) (tensorInner G u₂ v) := by
  unfold tensorInner
  exact foldr_add_append (scalarVecSpace F) _ u₁ u₂

private theorem tensorInner_append_right {F : StarField} (G : HopfStarHaarAlg F)
    (u v₁ v₂ : List (G.V × G.V)) :
    tensorInner G u (v₁ ++ v₂) = F.add (tensorInner G u v₁) (tensorInner G u v₂) := by
  unfold tensorInner
  induction u with
  | nil => symm; exact F.zero_add F.zero
  | cons p ps ih =>
      simp only [List.foldr]
      rw [foldr_add_append (scalarVecSpace F) _ v₁ v₂, ih]
      simp only [scalarVecSpace]
      rw [F.add_assoc, F.add_assoc, ← F.add_assoc (List.foldr _ _ v₂),
          F.add_comm (List.foldr _ _ v₂), F.add_assoc]

private theorem tensorInner_respects_right {F : StarField} (G : HopfStarHaarAlg F)
    (u : List (G.V × G.V)) {v₁ v₂ : List (G.V × G.V)}
    (hv : TensorEq2 G.toVecSpace v₁ v₂) :
    tensorInner G u v₁ = tensorInner G u v₂ := by
  let B : BilinMap F G.toVecSpace (scalarVecSpace F) := {
    fn := fun c d =>
      u.foldr (fun p acc => F.add (F.mul (haarInner G p.1 c) (haarInner G p.2 d)) acc) F.zero
    map_add_left := fun x y z => by
      induction u with
      | nil => symm; exact F.zero_add F.zero
      | cons p ps ih =>
          dsimp only [List.foldr, scalarVecSpace]
          rw [ih]
          dsimp only [scalarVecSpace]
          have hstep : F.mul (haarInner G p.1 (G.add x y)) (haarInner G p.2 z) =
              F.add (F.mul (haarInner G p.1 x) (haarInner G p.2 z))
                    (F.mul (haarInner G p.1 y) (haarInner G p.2 z)) := by
            unfold haarInner; rw [G.left_distrib, G.h_add, sf_right_distrib]
          rw [hstep, F.add_assoc, F.add_assoc, ← F.add_assoc (F.mul (haarInner G p.1 y) _),
              F.add_comm (F.mul (haarInner G p.1 y) _), F.add_assoc]
    map_smul_left := fun c x z => by
      dsimp only [scalarVecSpace]
      rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
            (F.mul c) (sf_mul_zero F c) (F.left_distrib c)]
      induction u with
      | nil => rfl
      | cons p ps ih =>
          dsimp only [List.foldr]
          rw [ih]
          congr 1
          unfold haarInner
          rw [G.mul_smul_right, G.h_smul, F.mul_assoc]
    map_add_right := fun x y z => by
      induction u with
      | nil => symm; exact F.zero_add F.zero
      | cons p ps ih =>
          dsimp only [List.foldr, scalarVecSpace]
          rw [ih]
          dsimp only [scalarVecSpace]
          have hstep : F.mul (haarInner G p.1 x) (haarInner G p.2 (G.add y z)) =
              F.add (F.mul (haarInner G p.1 x) (haarInner G p.2 y))
                    (F.mul (haarInner G p.1 x) (haarInner G p.2 z)) := by
            unfold haarInner; rw [G.left_distrib, G.h_add, F.left_distrib]
          rw [hstep, F.add_assoc, F.add_assoc, ← F.add_assoc (F.mul _ (haarInner G p.2 z)),
              F.add_comm (F.mul _ (haarInner G p.2 z)), F.add_assoc]
    map_smul_right := fun c x y => by
      dsimp only [scalarVecSpace]
      rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
            (F.mul c) (sf_mul_zero F c) (F.left_distrib c)]
      induction u with
      | nil => rfl
      | cons p ps ih =>
          dsimp only [List.foldr]
          rw [ih]
          congr 1
          unfold haarInner
          rw [G.mul_smul_right, G.h_smul, ← F.mul_assoc, F.mul_comm _ c, F.mul_assoc]
  }
  have heq : ∀ v, tensorInner G u v = eval2 B v := fun v => by
    unfold tensorInner
    rw [foldr_add_swap (scalarVecSpace F), eval2_eq_foldr]
  rw [heq v₁, heq v₂]
  exact hv (scalarVecSpace F) B

private theorem W_op_pure_isometry {F : StarField} (G : HopfStarHaarAlg F) (a b c d : G.V) :
    tensorInner G (W_op G [(a, b)]) (W_op G [(c, d)]) = tensorInner G [(a, b)] [(c, d)] := by
  -- Expand LHS: ∑_{(a₁,a₂)∈Δ(a)} ∑_{(c₁,c₂)∈Δ(c)} h(a₁* c₁) * h(b* (a₂* c₂) d)
  let B : BilinMap F G.toVecSpace (scalarVecSpace F) := {
    fn := fun x y => F.mul (G.h x) (G.h (G.mul (G.star b) (G.mul y d)))
    map_add_left := fun x₁ x₂ y => by
      simp only [scalarVecSpace]; rw [G.h_add, sf_right_distrib]
    map_smul_left := fun k x y => by
      simp only [scalarVecSpace]; rw [G.h_smul, F.mul_assoc]
    map_add_right := fun x y₁ y₂ => by
      simp only [scalarVecSpace]; rw [G.right_distrib, G.left_distrib, G.h_add, F.left_distrib]
    map_smul_right := fun k x y => by
      simp only [scalarVecSpace]
      rw [G.smul_mul, G.mul_smul_right, G.h_smul, ← F.mul_assoc, F.mul_comm (G.h x) k, F.mul_assoc]
  }
  have h1 : tensorInner G (W_op G [(a, b)]) (W_op G [(c, d)]) =
      eval2 B (tMul G.toStarAlg (tStar G.toStarAlg (G.delta a)) (G.delta c)) := by
    unfold tensorInner W_op tMul tStar
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [foldr_add_map (scalarVecSpace F), eval2_flatMap, foldr_add_map (scalarVecSpace F)]
    induction (G.delta a) with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldr, scalarVecSpace]
        rw [ih, foldr_add_map (scalarVecSpace F), eval2_eq_foldr, foldr_add_map (scalarVecSpace F)]
        congr 1
        induction (G.delta c) with
        | nil => rfl
        | cons q qs ihq =>
            dsimp only [List.foldr]
            rw [ihq]
            congr 1
            unfold haarInner
            rw [G.star_mul, G.mul_assoc, ← G.mul_assoc (G.star p.2) q.2 d]
  have h2 : eval2 B (tMul G.toStarAlg (tStar G.toStarAlg (G.delta a)) (G.delta c)) =
      eval2 B (tMul G.toStarAlg (G.delta (G.star a)) (G.delta c)) := by
    let Bl : BilinMap F G.toVecSpace (scalarVecSpace F) := {
      fn := fun x y =>
        (G.delta c).foldr (fun q acc => F.add (B.fn (G.mul x q.1) (G.mul y q.2)) acc) F.zero
      map_add_left := fun x₁ x₂ y => by
        induction (G.delta c) with
        | nil => symm; exact F.zero_add F.zero
        | cons q qs ih =>
            simp only [List.foldr, scalarVecSpace]
            rw [G.right_distrib, B.map_add_left, ih]
            simp only [scalarVecSpace]
            rw [F.add_assoc, F.add_assoc, ← F.add_assoc (B.fn (G.mul x₂ q.1) _),
                F.add_comm (B.fn (G.mul x₂ q.1) _), F.add_assoc]
      map_smul_left := fun k x y => by
        dsimp only [scalarVecSpace]
        rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
              (F.mul k) (sf_mul_zero F k) (F.left_distrib k)]
        induction (G.delta c) with
        | nil => rfl
        | cons q qs ih => dsimp only [List.foldr]; rw [ih, G.smul_mul, B.map_smul_left]
      map_add_right := fun x y₁ y₂ => by
        induction (G.delta c) with
        | nil => symm; exact F.zero_add F.zero
        | cons q qs ih =>
            simp only [List.foldr, scalarVecSpace]
            rw [G.right_distrib, B.map_add_right, ih]
            simp only [scalarVecSpace]
            rw [F.add_assoc, F.add_assoc, ← F.add_assoc (B.fn _ (G.mul y₂ q.2)),
                F.add_comm (B.fn _ (G.mul y₂ q.2)), F.add_assoc]
      map_smul_right := fun k x y => by
        dsimp only [scalarVecSpace]
        rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
              (F.mul k) (sf_mul_zero F k) (F.left_distrib k)]
        induction (G.delta c) with
        | nil => rfl
        | cons q qs ih => dsimp only [List.foldr]; rw [ih, G.smul_mul, B.map_smul_right]
    }
    have hev : ∀ l, eval2 B (tMul G.toStarAlg l (G.delta c)) = eval2 Bl l := fun l => by
      unfold tMul
      rw [eval2_flatMap, eval2_eq_foldr]
      induction l with
      | nil => rfl
      | cons p ps ih => dsimp only [List.foldr]; rw [ih]; congr 1; rw [eval2_eq_foldr, foldr_add_map (scalarVecSpace F)]
    rw [hev, hev, G.delta_star a (scalarVecSpace F) Bl]
  have h3 : eval2 B (tMul G.toStarAlg (G.delta (G.star a)) (G.delta c)) =
      eval2 B (G.delta (G.mul (G.star a) c)) :=
    (G.delta_mul (G.star a) c (scalarVecSpace F) B).symm
  have h4 : eval2 B (G.delta (G.mul (G.star a) c)) =
      F.mul (haarInner G a c) (haarInner G b d) := by
    rw [eval2_eq_foldr]
    have hf := congrArg (fun w => G.h (G.mul (G.star b) (G.mul w d)))
      (G.h_right_inv (G.mul (G.star a) c))
    rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := scalarVecSpace F)
          (fun w => G.h (G.mul (G.star b) (G.mul w d)))
          (by rw [sa_zero_mul, sa_mul_zero, G.h_zero])
          (fun u v => by rw [G.right_distrib, G.left_distrib, G.h_add])] at hf
    simp only [scalarVecSpace, G.smul_mul, G.mul_smul_right, G.h_smul, G.one_mul] at hf
    exact hf
  rw [h1, h2, h3, h4]
  unfold tensorInner
  simp only [List.foldr, sf_add_zero]

private theorem W_op_isometry {F : StarField} (G : HopfStarHaarAlg F)
    (u v : List (G.V × G.V)) :
    tensorInner G (W_op G u) (W_op G v) = tensorInner G u v := by
  induction u with
  | nil => simp only [W_op, List.flatMap_nil, tensorInner, List.foldr]
  | cons p ps ihu =>
      have hu : W_op G (p :: ps) = W_op G [p] ++ W_op G ps := by
        unfold W_op; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hu' : p :: ps = [p] ++ ps := rfl
      rw [hu, tensorInner_append_left, ihu, hu', tensorInner_append_left]
      congr 1
      clear hu hu' ihu ps
      induction v with
      | nil =>
          unfold W_op tensorInner
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldr, F.zero_add]
          induction (G.delta p.1) with
          | nil => rfl
          | cons q qs ihq => simp only [List.map, List.foldr]; exact ihq
      | cons q qs ihv =>
          have hv : W_op G (q :: qs) = W_op G [q] ++ W_op G qs := by
            unfold W_op; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hv' : q :: qs = [q] ++ qs := rfl
          rw [hv, tensorInner_append_right, ihv, hv', tensorInner_append_right]
          congr 1
          exact W_op_pure_isometry G p.1 p.2 q.1 q.2

private theorem W_op_W_adj {F : StarField} (G : HopfStarHaarAlg F) (u : List (G.V × G.V)) :
    TensorEq2 G.toVecSpace (W_op G (W_adj G u)) u := by
  intro M B
  induction u with
  | nil => rfl
  | cons p ps ih =>
      have h1 : W_op G (W_adj G (p :: ps)) = W_op G (W_adj G [p]) ++ W_op G (W_adj G ps) := by
        unfold W_op W_adj
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append]
      rw [h1, eval2_append, ih]
      change M.add (eval2 B (W_op G (W_adj G [p]))) _ = M.add (B.fn p.1 p.2) _
      congr 1
      -- Pure tensor p = (a, b)
      let T : TrilinMap F G.toVecSpace M := {
        fn := fun x y z => B.fn x (G.mul y (G.mul (G.S z) p.2))
        map_add_1 := fun x₁ x₂ y z => B.map_add_left x₁ x₂ _
        map_smul_1 := fun c x y z => B.map_smul_left c x _
        map_add_2 := fun x y₁ y₂ z => by rw [G.right_distrib, B.map_add_right]
        map_smul_2 := fun c x y z => by rw [G.smul_mul, B.map_smul_right]
        map_add_3 := fun x y z₁ z₂ => by
          rw [G.S_add, G.right_distrib, G.left_distrib, B.map_add_right]
        map_smul_3 := fun c x y z => by
          rw [G.S_smul, G.smul_mul, G.mul_smul_right, B.map_smul_right]
      }
      have hco := G.coassoc p.1 M T
      have hL : eval2 B (W_op G (W_adj G [p])) =
          eval3 T ((G.delta p.1).flatMap (fun r => (G.delta r.1).map (fun q => (q.1, q.2, r.2)))) := by
        unfold W_op W_adj
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [eval2_flatMap, eval3_flatMap, foldr_add_map M]
        induction (G.delta p.1) with
        | nil => rfl
        | cons r rs ihr =>
            simp only [List.foldr]
            rw [ihr, eval2_eq_foldr, eval3_eq_foldr, foldr_add_map M, foldr_add_map M]
      rw [hL, hco, eval3_flatMap]
      have hR : (G.delta p.1).foldr
          (fun r acc => M.add (eval3 T ((G.delta r.2).map (fun q => (r.1, q.1, q.2)))) acc) M.zero =
          (G.delta p.1).foldr (fun r acc => M.add (B.fn (G.smul (G.eps r.2) r.1) p.2) acc) M.zero := by
        induction (G.delta p.1) with
        | nil => rfl
        | cons r rs ihr =>
            simp only [List.foldr]
            rw [ihr, eval3_eq_foldr, foldr_add_map M]
            have h0 : B.fn r.1 (G.mul G.zero p.2) = M.zero := by
              rw [sa_zero_mul, ← vs_zero_smul G.toVecSpace G.zero, B.map_smul_right, vs_zero_smul]
            have hinner : (G.delta r.2).foldr
                (fun q acc => M.add (B.fn r.1 (G.mul q.1 (G.mul (G.S q.2) p.2))) acc) M.zero =
                B.fn r.1 (G.mul ((G.delta r.2).foldr
                  (fun q acc => G.add (G.mul q.1 (G.S q.2)) acc) G.zero) p.2) := by
              rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := M)
                    (fun w => B.fn r.1 (G.mul w p.2)) h0
                    (fun x y => by rw [G.right_distrib, B.map_add_right])]
              induction (G.delta r.2) with
              | nil => rfl
              | cons q qs ihq => simp only [List.foldr, G.mul_assoc, ihq]
            change M.add ((G.delta r.2).foldr
              (fun q acc => M.add (B.fn r.1 (G.mul q.1 (G.mul (G.S q.2) p.2))) acc) M.zero) _ = _
            rw [hinner, G.antipode_right r.2, G.smul_mul, G.one_mul,
                B.map_smul_right, B.map_smul_left]
      rw [hR]
      have hB0 : B.fn G.zero p.2 = M.zero := by
        rw [← vs_zero_smul G.toVecSpace G.zero, B.map_smul_left, vs_zero_smul]
      have hcr := congrArg (fun w => B.fn w p.2) (G.counit_right p.1)
      rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := M) (fun w => B.fn w p.2) hB0
            (fun x y => B.map_add_left x y p.2)] at hcr
      exact hcr

private theorem W_adj_W_op {F : StarField} (G : HopfStarHaarAlg F) (u : List (G.V × G.V)) :
    TensorEq2 G.toVecSpace (W_adj G (W_op G u)) u := by
  intro M B
  induction u with
  | nil => rfl
  | cons p ps ih =>
      have h1 : W_adj G (W_op G (p :: ps)) = W_adj G (W_op G [p]) ++ W_adj G (W_op G ps) := by
        unfold W_op W_adj
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append]
      rw [h1, eval2_append, ih]
      change M.add (eval2 B (W_adj G (W_op G [p]))) _ = M.add (B.fn p.1 p.2) _
      congr 1
      let T : TrilinMap F G.toVecSpace M := {
        fn := fun x y z => B.fn x (G.mul (G.S y) (G.mul z p.2))
        map_add_1 := fun x₁ x₂ y z => B.map_add_left x₁ x₂ _
        map_smul_1 := fun c x y z => B.map_smul_left c x _
        map_add_2 := fun x y₁ y₂ z => by rw [G.S_add, G.right_distrib, B.map_add_right]
        map_smul_2 := fun c x y z => by rw [G.S_smul, G.smul_mul, B.map_smul_right]
        map_add_3 := fun x y z₁ z₂ => by
          rw [G.right_distrib, G.left_distrib, B.map_add_right]
        map_smul_3 := fun c x y z => by
          rw [G.smul_mul, G.mul_smul_right, B.map_smul_right]
      }
      have hco := G.coassoc p.1 M T
      have hL : eval2 B (W_adj G (W_op G [p])) =
          eval3 T ((G.delta p.1).flatMap (fun r => (G.delta r.1).map (fun q => (q.1, q.2, r.2)))) := by
        unfold W_op W_adj
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [eval2_flatMap, eval3_flatMap, foldr_add_map M]
        induction (G.delta p.1) with
        | nil => rfl
        | cons r rs ihr =>
            simp only [List.foldr]
            rw [ihr, eval2_eq_foldr, eval3_eq_foldr, foldr_add_map M, foldr_add_map M]
      rw [hL, hco, eval3_flatMap]
      have hR : (G.delta p.1).foldr
          (fun r acc => M.add (eval3 T ((G.delta r.2).map (fun q => (r.1, q.1, q.2)))) acc) M.zero =
          (G.delta p.1).foldr (fun r acc => M.add (B.fn (G.smul (G.eps r.2) r.1) p.2) acc) M.zero := by
        induction (G.delta p.1) with
        | nil => rfl
        | cons r rs ihr =>
            simp only [List.foldr]
            rw [ihr, eval3_eq_foldr, foldr_add_map M]
            have h0 : B.fn r.1 (G.mul G.zero p.2) = M.zero := by
              rw [sa_zero_mul, ← vs_zero_smul G.toVecSpace G.zero, B.map_smul_right, vs_zero_smul]
            have hinner : (G.delta r.2).foldr
                (fun q acc => M.add (B.fn r.1 (G.mul (G.S q.1) (G.mul q.2 p.2))) acc) M.zero =
                B.fn r.1 (G.mul ((G.delta r.2).foldr
                  (fun q acc => G.add (G.mul (G.S q.1) q.2) acc) G.zero) p.2) := by
              rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := M)
                    (fun w => B.fn r.1 (G.mul w p.2)) h0
                    (fun x y => by rw [G.right_distrib, B.map_add_right])]
              induction (G.delta r.2) with
              | nil => rfl
              | cons q qs ihq => simp only [List.foldr, G.mul_assoc, ihq]
            change M.add ((G.delta r.2).foldr
              (fun q acc => M.add (B.fn r.1 (G.mul (G.S q.1) (G.mul q.2 p.2))) acc) M.zero) _ = _
            rw [hinner, G.antipode_left r.2, G.smul_mul, G.one_mul,
                B.map_smul_right, B.map_smul_left]
      rw [hR]
      have hB0 : B.fn G.zero p.2 = M.zero := by
        rw [← vs_zero_smul G.toVecSpace G.zero, B.map_smul_left, vs_zero_smul]
      have hcr := congrArg (fun w => B.fn w p.2) (G.counit_right p.1)
      rw [foldr_add_hom (M₁ := G.toVecSpace) (M₂ := M) (fun w => B.fn w p.2) hB0
            (fun x y => B.map_add_left x y p.2)] at hcr
      exact hcr

private theorem W_op_adjoint {F : StarField} (G : HopfStarHaarAlg F)
    (u v : List (G.V × G.V)) :
    tensorInner G (W_op G u) v = tensorInner G u (W_adj G v) := by
  rw [← tensorInner_respects_right G (W_op G u) (W_op_W_adj G v), W_op_isometry]

private theorem W_pentagon {F : StarField} (G : HopfStarHaarAlg F)
    (t : List (G.V × G.V × G.V)) :
    TensorEq3 G.toVecSpace (W12 G (W13 G (W23 G t))) (W23 G (W12 G t)) := by
  intro M T
  induction t with
  | nil => rfl
  | cons p ps ih =>
      have hL : W12 G (W13 G (W23 G (p :: ps))) =
          W12 G (W13 G (W23 G [p])) ++ W12 G (W13 G (W23 G ps)) := by
        unfold W12 W13 W23
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append]
      have hR : W23 G (W12 G (p :: ps)) =
          W23 G (W12 G [p]) ++ W23 G (W12 G ps) := by
        unfold W12 W23
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append]
      have he3app : ∀ l₁ l₂, eval3 T (l₁ ++ l₂) = M.add (eval3 T l₁) (eval3 T l₂) := fun l₁ l₂ => by
        rw [eval3_eq_foldr, eval3_eq_foldr, eval3_eq_foldr, foldr_add_append M]
      rw [hL, hR, he3app, he3app, ih]
      congr 1
      rcases p with ⟨a, b, c⟩
      -- Trilinear map U(x, y, z) = ∑_{(b₁,b₂)∈Δ(b)} T(x, y * b₁, z * (b₂ * c))
      let U : TrilinMap F G.toVecSpace M := {
        fn := fun x y z =>
          (G.delta b).foldr (fun q acc => M.add (T.fn x (G.mul y q.1) (G.mul z (G.mul q.2 c))) acc) M.zero
        map_add_1 := fun x₁ x₂ y z => by
          induction (G.delta b) with
          | nil => symm; exact M.zero_add M.zero
          | cons q qs ih =>
              simp only [List.foldr]
              rw [T.map_add_1, ih, M.add_assoc, M.add_assoc,
                  vs_add_left_comm M (T.fn x₂ (G.mul y q.1) _)]
        map_smul_1 := fun k x y z => by
          rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul k) (vs_smul_zero M k) (M.smul_add k)]
          induction (G.delta b) with
          | nil => rfl
          | cons q qs _ => simp only [List.foldr, T.map_smul_1]
        map_add_2 := fun x y₁ y₂ z => by
          induction (G.delta b) with
          | nil => symm; exact M.zero_add M.zero
          | cons q qs ih =>
              simp only [List.foldr]
              rw [G.right_distrib, T.map_add_2, ih, M.add_assoc, M.add_assoc,
                  vs_add_left_comm M (T.fn x (G.mul y₂ q.1) _)]
        map_smul_2 := fun k x y z => by
          rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul k) (vs_smul_zero M k) (M.smul_add k)]
          induction (G.delta b) with
          | nil => rfl
          | cons q qs _ => simp only [List.foldr, G.smul_mul, T.map_smul_2]
        map_add_3 := fun x y z₁ z₂ => by
          induction (G.delta b) with
          | nil => symm; exact M.zero_add M.zero
          | cons q qs ih =>
              simp only [List.foldr]
              rw [G.right_distrib, T.map_add_3, ih, M.add_assoc, M.add_assoc,
                  vs_add_left_comm M (T.fn x _ (G.mul z₂ _))]
        map_smul_3 := fun k x y z => by
          rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul k) (vs_smul_zero M k) (M.smul_add k)]
          induction (G.delta b) with
          | nil => rfl
          | cons q qs _ => simp only [List.foldr, G.smul_mul, T.map_smul_3]
      }
      -- Show LHS = eval3 U (left-associated coassoc of a)
      have hLeft : eval3 T (W12 G (W13 G (W23 G [(a, b, c)]))) =
          eval3 U ((G.delta a).flatMap (fun p => (G.delta p.1).map (fun q => (q.1, q.2, p.2)))) := by
        unfold W12 W13 W23
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hstep1 : (G.delta b).foldr (fun qb acc =>
            M.add (eval3 T ((G.delta a).flatMap (fun pa =>
              (G.delta pa.1).map (fun qa => (qa.1, G.mul qa.2 qb.1, G.mul pa.2 (G.mul qb.2 c)))))) acc) M.zero =
            (G.delta a).foldr (fun pa acc =>
              M.add ((G.delta pa.1).foldr (fun qa acc2 =>
                M.add ((G.delta b).foldr (fun qb acc3 =>
                  M.add (T.fn qa.1 (G.mul qa.2 qb.1) (G.mul pa.2 (G.mul qb.2 c))) acc3) M.zero) acc2) M.zero) acc) M.zero := by
          have hrewrite : ∀ qb : G.V × G.V,
              eval3 T ((G.delta a).flatMap (fun pa =>
                (G.delta pa.1).map (fun qa => (qa.1, G.mul qa.2 qb.1, G.mul pa.2 (G.mul qb.2 c))))) =
              (G.delta a).foldr (fun pa acc =>
                M.add ((G.delta pa.1).foldr (fun qa acc2 =>
                  M.add (T.fn qa.1 (G.mul qa.2 qb.1) (G.mul pa.2 (G.mul qb.2 c))) acc2) M.zero) acc) M.zero := by
            intro qb
            rw [eval3_flatMap]
            induction (G.delta a) with
            | nil => rfl
            | cons pa pas _ =>
                simp only [List.foldr, eval3_eq_foldr, foldr_add_map M]
          have h1' : (G.delta b).foldr (fun qb acc =>
              M.add (eval3 T ((G.delta a).flatMap (fun pa =>
                (G.delta pa.1).map (fun qa => (qa.1, G.mul qa.2 qb.1, G.mul pa.2 (G.mul qb.2 c)))))) acc) M.zero =
              (G.delta b).foldr (fun qb acc =>
                M.add ((G.delta a).foldr (fun pa acc2 =>
                  M.add ((G.delta pa.1).foldr (fun qa acc3 =>
                    M.add (T.fn qa.1 (G.mul qa.2 qb.1) (G.mul pa.2 (G.mul qb.2 c))) acc3) M.zero) acc2) M.zero) acc) M.zero := by
            induction (G.delta b) with
            | nil => rfl
            | cons qb qbs ihqb => simp only [List.foldr]; rw [hrewrite, ihqb]
          rw [h1', foldr_add_swap M]
          induction (G.delta a) with
          | nil => rfl
          | cons pa pas ihpa =>
              simp only [List.foldr]
              rw [ihpa, foldr_add_swap M]
        have hflat : (G.delta b).foldr (fun qb acc =>
            M.add (eval3 T (((G.delta a).map (fun pa => (pa.1, qb.1, G.mul pa.2 (G.mul qb.2 c)))).flatMap
              (fun p => (G.delta p.1).map (fun q => (q.1, G.mul q.2 p.2.1, p.2.2))))) acc) M.zero =
            (G.delta b).foldr (fun qb acc =>
              M.add (eval3 T ((G.delta a).flatMap (fun pa =>
                (G.delta pa.1).map (fun qa => (qa.1, G.mul qa.2 qb.1, G.mul pa.2 (G.mul qb.2 c)))))) acc) M.zero := by
          induction (G.delta b) with
          | nil => rfl
          | cons qb qbs ihqb =>
              simp only [List.foldr]
              rw [ihqb, List.flatMap_map]
        have hLHS_clean : (G.delta b).foldr (fun qb acc =>
            M.add (eval3 T ((((G.delta a).map (fun pa => (pa.1, qb.1, G.mul pa.2 (G.mul qb.2 c))))).flatMap
              (fun p => (G.delta p.1).map (fun q => (q.1, G.mul q.2 p.2.1, p.2.2))))) acc) M.zero =
            (G.delta a).foldr (fun pa acc =>
              M.add (eval3 U ((G.delta pa.1).map (fun qa => (qa.1, qa.2, pa.2)))) acc) M.zero := by
          rw [hflat, hstep1]
          induction (G.delta a) with
          | nil => rfl
          | cons pa pas ihpa =>
              simp only [List.foldr, eval3_eq_foldr, foldr_add_map M, ihpa]
              rfl
        have hsimp : eval3 T (((G.delta b).map (fun q => (a, q.1, G.mul q.2 c))).flatMap
            (fun p => (G.delta p.1).map (fun q => (q.1, p.2.1, G.mul q.2 p.2.2))) |>.flatMap
            (fun p => (G.delta p.1).map (fun q => (q.1, G.mul q.2 p.2.1, p.2.2)))) =
            (G.delta b).foldr (fun qb acc =>
              M.add (eval3 T (((G.delta a).map (fun pa => (pa.1, qb.1, G.mul pa.2 (G.mul qb.2 c)))).flatMap
                (fun p => (G.delta p.1).map (fun q => (q.1, G.mul q.2 p.2.1, p.2.2))))) acc) M.zero := by
          rw [List.flatMap_assoc, eval3_flatMap, foldr_add_map M]
        have h0 : eval3 T ((((G.delta b).map (fun q => (a, q.1, G.mul q.2 c))).flatMap
            (fun p => (G.delta p.1).map (fun q => (q.1, p.2.1, G.mul q.2 p.2.2)))).flatMap
            (fun p => (G.delta p.1).map (fun q => (q.1, G.mul q.2 p.2.1, p.2.2)))) =
            (G.delta a).foldr (fun pa acc =>
              M.add (eval3 U ((G.delta pa.1).map (fun qa => (qa.1, qa.2, pa.2)))) acc) M.zero :=
          hsimp.trans hLHS_clean
        exact h0.trans (eval3_flatMap U (fun p : G.V × G.V => (G.delta p.1).map (fun q => (q.1, q.2, p.2))) (G.delta a)).symm
      -- Show RHS = eval3 U (right-associated coassoc of a)
      have hRight : eval3 T (W23 G (W12 G [(a, b, c)])) =
          eval3 U ((G.delta a).flatMap (fun p => (G.delta p.2).map (fun q => (p.1, q.1, q.2)))) := by
        unfold W12 W23
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [eval3_flatMap, eval3_flatMap, foldr_add_map M]
        induction (G.delta a) with
        | nil => rfl
        | cons pa pas ihpa =>
            simp only [List.foldr]
            rw [ihpa]
            congr 1
            let Ba : BilinMap F G.toVecSpace M := {
              fn := fun x y => T.fn pa.1 x (G.mul y c)
              map_add_left := fun x₁ x₂ y => T.map_add_2 pa.1 x₁ x₂ _
              map_smul_left := fun k x y => T.map_smul_2 k pa.1 x _
              map_add_right := fun x y₁ y₂ => by rw [G.right_distrib, T.map_add_3]
              map_smul_right := fun k x y => by rw [G.smul_mul, T.map_smul_3]
            }
            have h1 : eval3 T ((G.delta (G.mul pa.2 b)).map (fun q => (pa.1, q.1, G.mul q.2 c))) =
                eval2 Ba (G.delta (G.mul pa.2 b)) := by
              rw [eval3_eq_foldr, foldr_add_map M, eval2_eq_foldr]
            rw [h1, G.delta_mul pa.2 b M Ba]
            unfold tMul
            rw [eval2_flatMap, eval3_eq_foldr, foldr_add_map M]
            induction (G.delta pa.2) with
            | nil => rfl
            | cons qa qas ihqa =>
                simp only [List.foldr]
                rw [ihqa, eval2_eq_foldr, foldr_add_map M]
                congr 1
                dsimp only [U, Ba]
                induction (G.delta b) with
                | nil => rfl
                | cons qb qbs ihqb =>
                    simp only [List.foldr]
                    rw [ihqb]
                    rw [G.mul_assoc]
      rw [hLeft, G.coassoc a M U, ← hRight]

/-! ## Section 5: Explicit Action, Exact Involution Formula, and Algebra Closure of Â₀(W) -/

private theorem sliceVec_action {F : StarField} (M : CQGFramework F) (x y a b : M.G.V) :
    M.matCoeff (M.sliceVec x y) a b = haarInner M.G a (fourierSliceAlg M.G x y b) := by
  rw [M.sliceVec_spec, W_op_adjoint]
  unfold tensorInner W_adj fourierSliceAlg
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldr, sf_add_zero]
  rw [foldr_add_map (scalarVecSpace F)]
  rw [foldr_add_hom (M₁ := M.G.toVecSpace) (M₂ := scalarVecSpace F)
        (haarInner M.G a)
        (by unfold haarInner; rw [sa_mul_zero, M.G.h_zero])
        (fun u v => by unfold haarInner; rw [M.G.left_distrib, M.G.h_add])]
  induction (M.G.delta b) with
  | nil => rfl
  | cons p ps ih =>
      dsimp only [List.foldr]
      rw [ih]
      congr 1
      unfold haarInner
      rw [M.G.mul_smul_right, M.G.h_smul, F.mul_comm (M.G.h (M.G.mul (M.G.star a) p.1))]

private theorem sliceVec_star {F : StarField} (M : CQGFramework F) (x y : M.G.V) :
    M.B.star (M.sliceVec x y) = M.sliceVec (M.G.star (M.G.S x)) (M.G.S (M.G.star y)) := by
  apply M.matCoeff_ext
  intro a b
  rw [M.matCoeff_star, M.sliceVec_spec, sliceVec_action]
  unfold tensorInner W_op fourierSliceAlg
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [foldr_add_map (scalarVecSpace F)]
  rw [foldr_add_hom (M₁ := M.G.toVecSpace) (M₂ := scalarVecSpace F)
        (haarInner M.G a)
        (by unfold haarInner; rw [sa_mul_zero, M.G.h_zero])
        (fun u v => by unfold haarInner; rw [M.G.left_distrib, M.G.h_add])]
  simp only [List.foldr, sf_add_zero]
  induction (M.G.delta b) with
  | nil => exact F.conj_zero
  | cons p ps ih =>
      dsimp only [List.foldr]
      rw [F.conj_add, ih]
      congr 1
      rw [F.conj_mul]
      unfold haarInner
      rw [M.G.mul_smul_right, M.G.h_smul, M.G.star_star,
          ← M.G.h_star, ← M.G.h_star, M.G.star_mul, M.G.star_star,
          M.G.star_mul, M.G.star_star,
          ← M.G.S_mul (M.G.star y) p.2, ← M.G.S_mul (M.G.mul (M.G.star y) p.2) x,
          haar_S_inv M.G, M.G.mul_assoc, F.mul_comm (M.G.h (M.G.mul (M.G.star a) p.1))]

private theorem Ahat0_zero {F : StarField} (M : CQGFramework F) : Ahat0 M M.B.zero :=
  ⟨[], rfl⟩

private theorem Ahat0_add {F : StarField} (M : CQGFramework F) {T U : M.B.V}
    (hT : Ahat0 M T) (hU : Ahat0 M U) : Ahat0 M (M.B.add T U) := by
  rcases hT with ⟨l₁, rfl⟩
  rcases hU with ⟨l₂, rfl⟩
  refine ⟨l₁ ++ l₂, ?_⟩
  rw [foldr_add_append M.B.toVecSpace]

private theorem Ahat0_smul {F : StarField} (M : CQGFramework F) (c : F.K) {T : M.B.V}
    (hT : Ahat0 M T) : Ahat0 M (M.B.smul c T) := by
  rcases hT with ⟨l, rfl⟩
  refine ⟨l.map (fun t => (F.mul c t.1, t.2.1, t.2.2)), ?_⟩
  rw [foldr_add_hom (M₁ := M.B.toVecSpace) (M₂ := M.B.toVecSpace)
        (M.B.smul c) (vs_smul_zero M.B.toVecSpace c) (M.B.smul_add c)]
  rw [foldr_add_map M.B.toVecSpace]
  induction l with
  | nil => rfl
  | cons t ts ih => simp only [List.foldr, M.B.mul_smul, ih]

private theorem Ahat0_neg {F : StarField} (M : CQGFramework F) {T : M.B.V}
    (hT : Ahat0 M T) : Ahat0 M (M.B.neg T) := by
  rw [vs_neg_eq_smul M.B.toVecSpace]
  exact Ahat0_smul M (F.neg F.one) hT

private theorem Ahat0_star {F : StarField} (M : CQGFramework F) (T : M.B.V)
    (hT : Ahat0 M T) : Ahat0 M (M.B.star T) := by
  rcases hT with ⟨l, rfl⟩
  refine ⟨l.map (fun t => (F.conj t.1, M.G.star (M.G.S t.2.1), M.G.S (M.G.star t.2.2))), ?_⟩
  rw [foldr_add_hom (M₁ := M.B.toVecSpace) (M₂ := M.B.toVecSpace)
        M.B.star (sa_star_zero M.B.toStarAlg) M.B.star_add]
  rw [foldr_add_map M.B.toVecSpace]
  induction l with
  | nil => rfl
  | cons t ts _ => simp only [List.foldr, M.B.star_smul, sliceVec_star]

private theorem fourierSlice_comp_coeff {F : StarField} (G : HopfStarHaarAlg F)
    (u v x y z : G.V) :
    (G.delta z).foldr (fun q acc =>
      F.add (F.mul (G.h (G.mul (G.star u) (G.mul (G.S q.1) v)))
                   (G.h (G.mul (G.star x) (G.mul (G.S q.2) y)))) acc) F.zero =
    (G.delta x).foldr (fun px acc1 =>
      F.add ((G.delta y).foldr (fun py acc2 =>
        F.add (F.mul (haarInner G (G.mul (G.S px.2) u) (G.mul (G.S py.2) v))
                     (G.h (G.mul (G.star px.1) (G.mul (G.S z) py.1)))) acc2) F.zero) acc1) F.zero := by
  -- Step 1: Rewrite LHS as tensorInner [(x, u)] (tMul (delta (S z)) [(y, v)])
  let Bz : BilinMap F G.toVecSpace (scalarVecSpace F) := {
    fn := fun w₁ w₂ =>
      F.mul (G.h (G.mul (G.star x) (G.mul w₁ y)))
            (G.h (G.mul (G.star u) (G.mul w₂ v)))
    map_add_left := fun a₁ a₂ w => by
      simp only [scalarVecSpace]; rw [G.right_distrib, G.left_distrib, G.h_add, sf_right_distrib]
    map_smul_left := fun c a w => by
      simp only [scalarVecSpace]; rw [G.smul_mul, G.mul_smul_right, G.h_smul, F.mul_assoc]
    map_add_right := fun a w₁ w₂ => by
      simp only [scalarVecSpace]; rw [G.right_distrib, G.left_distrib, G.h_add, F.left_distrib]
    map_smul_right := fun c a w => by
      simp only [scalarVecSpace]
      rw [G.smul_mul, G.mul_smul_right, G.h_smul, ← F.mul_assoc, F.mul_comm _ c, F.mul_assoc]
  }
  have h1 : (G.delta z).foldr (fun q acc =>
      F.add (F.mul (G.h (G.mul (G.star u) (G.mul (G.S q.1) v)))
                   (G.h (G.mul (G.star x) (G.mul (G.S q.2) y)))) acc) F.zero =
      eval2 Bz (G.delta (G.S z)) := by
    rw [G.delta_S z (scalarVecSpace F) Bz, eval2_eq_foldr, foldr_add_map (scalarVecSpace F)]
    induction (G.delta z) with
    | nil => rfl
    | cons q qs ih =>
        simp only [List.foldr, scalarVecSpace]
        rw [ih, F.mul_comm (G.h (G.mul (G.star u) (G.mul (G.S q.1) v)))]
  have h2 : eval2 Bz (G.delta (G.S z)) =
      tensorInner G [(x, u)] (tMul G.toStarAlg (G.delta (G.S z)) [(y, v)]) := by
    unfold tensorInner tMul
    simp only [List.foldr, sf_add_zero]
    rw [eval2_eq_foldr, foldr_add_flatMap (scalarVecSpace F)]
    induction (G.delta (G.S z)) with
    | nil => rfl
    | cons q qs ih =>
        simp only [List.map, List.foldr, sf_add_zero, scalarVecSpace, haarInner]
        rw [ih]
  -- Step 2: Show tMul (delta (S z)) [(y, v)] ≡ W_op (tMul [(S z, 1)] (W_adj [(y, v)]))
  have h3 : TensorEq2 G.toVecSpace
      (W_op G (tMul G.toStarAlg [(G.S z, G.one)] (W_adj G [(y, v)])))
      (tMul G.toStarAlg (G.delta (G.S z)) [(y, v)]) := by
    intro M B
    -- First show W_op (tMul [(S z, 1)] l) ≡ tMul (delta (S z)) (W_op l) for any l
    have hW_left : ∀ l : List (G.V × G.V),
        eval2 B (W_op G (tMul G.toStarAlg [(G.S z, G.one)] l)) =
        eval2 B (tMul G.toStarAlg (G.delta (G.S z)) (W_op G l)) := by
      intro l
      induction l with
      | nil =>
          unfold W_op tMul
          simp only [List.flatMap_nil, List.map_nil, List.flatMap_cons, List.append_nil]
          rw [eval2_flatMap]
          induction (G.delta (G.S z)) with
          | nil => rfl
          | cons q qs ihq => dsimp only [List.foldr]; rw [← ihq]; exact (M.zero_add _).symm
      | cons p ps ih =>
          have hl1 : W_op G (tMul G.toStarAlg [(G.S z, G.one)] (p :: ps)) =
              W_op G (tMul G.toStarAlg [(G.S z, G.one)] [p]) ++
              W_op G (tMul G.toStarAlg [(G.S z, G.one)] ps) := by
            unfold W_op tMul
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
                       List.map_nil]
          have hl2 : eval2 B (tMul G.toStarAlg (G.delta (G.S z)) (W_op G (p :: ps))) =
              M.add (eval2 B (tMul G.toStarAlg (G.delta (G.S z)) (W_op G [p])))
                    (eval2 B (tMul G.toStarAlg (G.delta (G.S z)) (W_op G ps))) := by
            have hw : W_op G (p :: ps) = W_op G [p] ++ W_op G ps := by
              unfold W_op; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rw [hw]
            unfold tMul
            rw [eval2_flatMap, eval2_flatMap, eval2_flatMap]
            induction (G.delta (G.S z)) with
            | nil => symm; exact M.zero_add M.zero
            | cons q qs ihq =>
                dsimp only [List.foldr]
                rw [List.map_append, eval2_append, ihq]
                exact (M.add_assoc _ _ _).trans
                  ((congrArg (M.add _) (vs_add_left_comm M (eval2 B ((W_op G ps).map _)) _ _)).trans
                    (M.add_assoc _ _ _).symm)
          rw [hl1, eval2_append, ih, hl2]
          congr 1
          clear hl1 hl2 ih ps
          unfold W_op tMul
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
                     List.map_nil, G.one_mul]
          let Bp : BilinMap F G.toVecSpace M := {
            fn := fun a₁ a₂ => B.fn a₁ (G.mul a₂ p.2)
            map_add_left := fun a₁ a₂ w => B.map_add_left a₁ a₂ _
            map_smul_left := fun c a w => B.map_smul_left c a _
            map_add_right := fun a w₁ w₂ => by rw [G.right_distrib, B.map_add_right]
            map_smul_right := fun c a w => by rw [G.smul_mul, B.map_smul_right]
          }
          have hL' : eval2 B ((G.delta (G.mul (G.S z) p.1)).map (fun q => (q.1, G.mul q.2 p.2))) =
              eval2 Bp (G.delta (G.mul (G.S z) p.1)) := by
            rw [eval2_eq_foldr, eval2_eq_foldr, foldr_add_map M]
          rw [hL', G.delta_mul (G.S z) p.1 M Bp]
          unfold tMul
          rw [eval2_flatMap, eval2_flatMap]
          induction (G.delta (G.S z)) with
          | nil => rfl
          | cons q qs ihq =>
              simp only [List.foldr]
              rw [ihq, eval2_eq_foldr, eval2_eq_foldr, foldr_add_map M, foldr_add_map M]
              congr 1
              induction (G.delta p.1) with
              | nil => rfl
              | cons r rs ihr =>
                  simp only [List.foldr]
                  rw [ihr]
                  change M.add (B.fn (G.mul q.1 r.1) (G.mul (G.mul q.2 r.2) p.2)) _ =
                         M.add (B.fn (G.mul q.1 r.1) (G.mul q.2 (G.mul r.2 p.2))) _
                  rw [G.mul_assoc]
    rw [hW_left]
    -- Now use W_op (W_adj [(y, v)]) ≡ [(y, v)] inside tMul (delta (S z)) _
    let Bleft : BilinMap F G.toVecSpace M := {
      fn := fun a₁ a₂ =>
        (G.delta (G.S z)).foldr (fun q acc => M.add (B.fn (G.mul q.1 a₁) (G.mul q.2 a₂)) acc) M.zero
      map_add_left := fun a₁ a₂ w => by
        induction (G.delta (G.S z)) with
        | nil => symm; exact M.zero_add M.zero
        | cons q qs ihq =>
            simp only [List.foldr]
            rw [G.left_distrib, B.map_add_left, ihq, M.add_assoc, M.add_assoc,
                vs_add_left_comm M (B.fn (G.mul q.1 a₂) _)]
      map_smul_left := fun c a w => by
        rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul c) (vs_smul_zero M c) (M.smul_add c)]
        induction (G.delta (G.S z)) with
        | nil => rfl
        | cons q qs _ => simp only [List.foldr, G.mul_smul_right, B.map_smul_left]
      map_add_right := fun a w₁ w₂ => by
        induction (G.delta (G.S z)) with
        | nil => symm; exact M.zero_add M.zero
        | cons q qs ihq =>
            simp only [List.foldr]
            rw [G.left_distrib, B.map_add_right, ihq, M.add_assoc, M.add_assoc,
                vs_add_left_comm M (B.fn _ (G.mul q.2 w₂))]
      map_smul_right := fun c a w => by
        rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul c) (vs_smul_zero M c) (M.smul_add c)]
        induction (G.delta (G.S z)) with
        | nil => rfl
        | cons q qs _ => simp only [List.foldr, G.mul_smul_right, B.map_smul_right]
    }
    have hswap : ∀ l, eval2 B (tMul G.toStarAlg (G.delta (G.S z)) l) = eval2 Bleft l := fun l => by
      unfold tMul
      rw [eval2_flatMap, eval2_eq_foldr]
      have h1' : (G.delta (G.S z)).foldr (fun q acc =>
          M.add (eval2 B (l.map (fun r => (G.mul q.1 r.1, G.mul q.2 r.2)))) acc) M.zero =
          (G.delta (G.S z)).foldr (fun q acc =>
            M.add (l.foldr (fun r acc2 => M.add (B.fn (G.mul q.1 r.1) (G.mul q.2 r.2)) acc2) M.zero) acc) M.zero := by
        induction (G.delta (G.S z)) with
        | nil => rfl
        | cons q qs _ => simp only [List.foldr, eval2_eq_foldr, foldr_add_map M]
      rw [h1', foldr_add_swap M]
    rw [hswap, hswap, W_op_W_adj G [(y, v)] M Bleft]
  -- Step 3: Apply tensorInner_respects_right + W_op_adjoint
  rw [h1, h2, ← tensorInner_respects_right G [(x, u)] h3]
  -- Wait: tensorInner [(x, u)] (W_op w) = conj (tensorInner (W_op w) [(x, u)]) = tensorInner (W_adj [(x, u)]) w
  have hadj_rev : ∀ w, tensorInner G [(x, u)] (W_op G w) = tensorInner G (W_adj G [(x, u)]) w := by
    intro w
    have hconj : ∀ l₁ l₂, tensorInner G l₁ l₂ = F.conj (tensorInner G l₂ l₁) := by
      intro l₁ l₂
      unfold tensorInner
      rw [foldr_add_swap (scalarVecSpace F)]
      rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
            F.conj F.conj_zero F.conj_add]
      induction l₂ with
      | nil => rfl
      | cons q qs ihq =>
          dsimp only [List.foldr]
          rw [ihq]
          congr 1
          clear ihq
          rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
                F.conj F.conj_zero F.conj_add]
          induction l₁ with
          | nil => rfl
          | cons p ps ihp =>
              dsimp only [List.foldr]
              rw [ihp]
              congr 1
              rw [F.conj_mul]
              unfold haarInner
              rw [← G.h_star, ← G.h_star, G.star_mul, G.star_star, G.star_mul, G.star_star]
    rw [hconj [(x, u)] (W_op G w), W_op_adjoint G w [(x, u)], ← hconj]
  rw [hadj_rev]
  -- Expand tensorInner (W_adj [(x, u)]) (tMul [(S z, 1)] (W_adj [(y, v)]))
  unfold tensorInner W_adj tMul
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
  rw [foldr_add_map (scalarVecSpace F)]
  induction (G.delta x) with
  | nil => rfl
  | cons px pxs ihx =>
      simp only [List.foldr, scalarVecSpace]
      rw [ihx, foldr_add_map (scalarVecSpace F)]
      congr 1
      induction (G.delta y) with
      | nil => rfl
      | cons py pys ihy =>
          dsimp only [List.foldr]
          rw [ihy]
          congr 1
          dsimp only [Function.comp]
          rw [G.one_mul, F.mul_comm (haarInner G px.1 _)]
          rfl

private theorem sliceVec_mul {F : StarField} (M : CQGFramework F) (u v x y : M.G.V) :
    M.B.mul (M.sliceVec u v) (M.sliceVec x y) =
    ((M.G.delta x).flatMap (fun px =>
      (M.G.delta y).map (fun py =>
        (haarInner M.G (M.G.mul (M.G.S px.2) u) (M.G.mul (M.G.S py.2) v), px.1, py.1)))).foldr
      (fun t acc => M.B.add (M.B.smul t.1 (M.sliceVec t.2.1 t.2.2)) acc) M.B.zero := by
  apply M.matCoeff_ext
  intro a b
  -- LHS via matCoeff_mul_of_alg + sliceVec_action
  rw [M.matCoeff_mul_of_alg (M.sliceVec u v) (M.sliceVec x y) a b (fourierSliceAlg M.G x y b)
        (fun w => sliceVec_action M x y w b)]
  rw [sliceVec_action M u v a (fourierSliceAlg M.G x y b)]
  -- Expand fourierSliceAlg u v (fourierSliceAlg x y b) using coassoc b
  let T : TrilinMap F M.G.toVecSpace M.G.toVecSpace := {
    fn := fun w₁ w₂ w₃ =>
      M.G.smul (F.mul (M.G.h (M.G.mul (M.G.star u) (M.G.mul (M.G.S w₂) v)))
                      (M.G.h (M.G.mul (M.G.star x) (M.G.mul (M.G.S w₃) y)))) w₁
    map_add_1 := fun a₁ a₂ w₂ w₃ => M.G.smul_add _ a₁ a₂
    map_smul_1 := fun c a₁ w₂ w₃ => by rw [← M.G.mul_smul, F.mul_comm, M.G.mul_smul]
    map_add_2 := fun w₁ a₁ a₂ w₃ => by rw [M.G.S_add, M.G.right_distrib, M.G.left_distrib, M.G.h_add, sf_right_distrib, M.G.add_smul]
    map_smul_2 := fun c w₁ a₁ w₃ => by
      rw [M.G.S_smul, M.G.smul_mul, M.G.mul_smul_right, M.G.h_smul, F.mul_assoc, M.G.mul_smul]
    map_add_3 := fun w₁ w₂ a₁ a₂ => by rw [M.G.S_add, M.G.right_distrib, M.G.left_distrib, M.G.h_add, F.left_distrib, M.G.add_smul]
    map_smul_3 := fun c w₁ w₂ a₁ => by
      rw [M.G.S_smul, M.G.smul_mul, M.G.mul_smul_right, M.G.h_smul, ← F.mul_assoc, F.mul_comm _ c, F.mul_assoc, M.G.mul_smul]
  }
  have hcomp : fourierSliceAlg M.G u v (fourierSliceAlg M.G x y b) =
      eval3 T ((M.G.delta b).flatMap (fun p => (M.G.delta p.1).map (fun q => (q.1, q.2, p.2)))) := by
    have hlin_add : ∀ w₁ w₂, fourierSliceAlg M.G u v (M.G.add w₁ w₂) =
        M.G.add (fourierSliceAlg M.G u v w₁) (fourierSliceAlg M.G u v w₂) := by
      intro w₁ w₂
      let B : BilinMap F M.G.toVecSpace M.G.toVecSpace := {
        fn := fun z₁ z₂ => M.G.smul (M.G.h (M.G.mul (M.G.star u) (M.G.mul (M.G.S z₂) v))) z₁
        map_add_left := fun a₁ a₂ z => M.G.smul_add _ a₁ a₂
        map_smul_left := fun c a₁ z => by rw [← M.G.mul_smul, F.mul_comm, M.G.mul_smul]
        map_add_right := fun z a₁ a₂ => by
          rw [M.G.S_add, M.G.right_distrib, M.G.left_distrib, M.G.h_add, M.G.add_smul]
        map_smul_right := fun c z a₁ => by
          rw [M.G.S_smul, M.G.smul_mul, M.G.mul_smul_right, M.G.h_smul, M.G.mul_smul]
      }
      have hf : ∀ w, fourierSliceAlg M.G u v w = eval2 B (M.G.delta w) := fun w => by
        unfold fourierSliceAlg; rw [eval2_eq_foldr]
      rw [hf, hf, hf, M.G.delta_add w₁ w₂ M.G.toVecSpace B, eval2_append]
    have hlin_zero : fourierSliceAlg M.G u v M.G.zero = M.G.zero := by
      let B : BilinMap F M.G.toVecSpace M.G.toVecSpace := {
        fn := fun z₁ z₂ => M.G.smul (M.G.h (M.G.mul (M.G.star u) (M.G.mul (M.G.S z₂) v))) z₁
        map_add_left := fun a₁ a₂ z => M.G.smul_add _ a₁ a₂
        map_smul_left := fun c a₁ z => by rw [← M.G.mul_smul, F.mul_comm, M.G.mul_smul]
        map_add_right := fun z a₁ a₂ => by
          rw [M.G.S_add, M.G.right_distrib, M.G.left_distrib, M.G.h_add, M.G.add_smul]
        map_smul_right := fun c z a₁ => by
          rw [M.G.S_smul, M.G.smul_mul, M.G.mul_smul_right, M.G.h_smul, M.G.mul_smul]
      }
      have hf : fourierSliceAlg M.G u v M.G.zero = eval2 B (M.G.delta M.G.zero) := by
        unfold fourierSliceAlg; rw [eval2_eq_foldr]
      rw [hf, M.G.delta_zero M.G.toVecSpace B]; rfl
    have hlin_smul : ∀ c w, fourierSliceAlg M.G u v (M.G.smul c w) =
        M.G.smul c (fourierSliceAlg M.G u v w) := by
      intro c w
      let B : BilinMap F M.G.toVecSpace M.G.toVecSpace := {
        fn := fun z₁ z₂ => M.G.smul (M.G.h (M.G.mul (M.G.star u) (M.G.mul (M.G.S z₂) v))) z₁
        map_add_left := fun a₁ a₂ z => M.G.smul_add _ a₁ a₂
        map_smul_left := fun k a₁ z => by rw [← M.G.mul_smul, F.mul_comm, M.G.mul_smul]
        map_add_right := fun z a₁ a₂ => by
          rw [M.G.S_add, M.G.right_distrib, M.G.left_distrib, M.G.h_add, M.G.add_smul]
        map_smul_right := fun k z a₁ => by
          rw [M.G.S_smul, M.G.smul_mul, M.G.mul_smul_right, M.G.h_smul, M.G.mul_smul]
      }
      have hf : ∀ z, fourierSliceAlg M.G u v z = eval2 B (M.G.delta z) := fun z => by
        unfold fourierSliceAlg; rw [eval2_eq_foldr]
      rw [hf, hf, M.G.delta_smul c w M.G.toVecSpace B, eval2_eq_foldr, eval2_eq_foldr,
          foldr_add_map M.G.toVecSpace,
          foldr_add_hom (M₁ := M.G.toVecSpace) (M₂ := M.G.toVecSpace)
            (M.G.smul c) (vs_smul_zero M.G.toVecSpace c) (M.G.smul_add c)]
      induction (M.G.delta w) with
      | nil => rfl
      | cons p ps _ => simp only [List.foldr, B.map_smul_left]
    change fourierSliceAlg M.G u v ((M.G.delta b).foldr
      (fun p acc => M.G.add (M.G.smul (M.G.h (M.G.mul (M.G.star x) (M.G.mul (M.G.S p.2) y))) p.1) acc) M.G.zero) = _
    rw [foldr_add_hom (M₁ := M.G.toVecSpace) (M₂ := M.G.toVecSpace)
          (fourierSliceAlg M.G u v) hlin_zero hlin_add, eval3_flatMap]
    induction (M.G.delta b) with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldr]
        rw [ih, hlin_smul, eval3_eq_foldr, foldr_add_map M.G.toVecSpace]
        congr 1
        unfold fourierSliceAlg
        rw [foldr_add_hom (M₁ := M.G.toVecSpace) (M₂ := M.G.toVecSpace)
              (M.G.smul _) (vs_smul_zero M.G.toVecSpace _) (M.G.smul_add _)]
        induction (M.G.delta p.1) with
        | nil => rfl
        | cons q qs ihq =>
            simp only [List.foldr]
            rw [ihq, ← M.G.mul_smul, F.mul_comm (M.G.h (M.G.mul (M.G.star x) _))]
  rw [hcomp, M.G.coassoc b M.G.toVecSpace T, eval3_flatMap]
  -- Evaluate matCoeff on RHS
  rw [foldr_add_hom (M₁ := M.B.toVecSpace) (M₂ := scalarVecSpace F)
        (fun W => M.matCoeff W a b) (M.matCoeff_zero a b) (fun W₁ W₂ => M.matCoeff_add W₁ W₂ a b)]
  rw [foldr_add_flatMap (scalarVecSpace F)]
  -- Also pull haarInner M.G a through LHS
  rw [foldr_add_hom (M₁ := M.G.toVecSpace) (M₂ := scalarVecSpace F)
        (haarInner M.G a)
        (by unfold haarInner; rw [sa_mul_zero, M.G.h_zero])
        (fun w₁ w₂ => by unfold haarInner; rw [M.G.left_distrib, M.G.h_add])]
  -- Rewrite each summand of LHS using fourierSlice_comp_coeff
  have hL_rew : (M.G.delta b).foldr (fun p acc =>
      F.add (haarInner M.G a (eval3 T ((M.G.delta p.2).map (fun q => (p.1, q.1, q.2))))) acc) F.zero =
      (M.G.delta b).foldr (fun p acc =>
        F.add ((M.G.delta x).foldr (fun px acc1 =>
          F.add ((M.G.delta y).foldr (fun py acc2 =>
            F.add (F.mul (haarInner M.G (M.G.mul (M.G.S px.2) u) (M.G.mul (M.G.S py.2) v))
                         (F.mul (M.G.h (M.G.mul (M.G.star px.1) (M.G.mul (M.G.S p.2) py.1)))
                                (haarInner M.G a p.1))) acc2) F.zero) acc1) F.zero) acc) F.zero := by
    induction (M.G.delta b) with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldr]
        rw [ih]
        congr 1
        rw [eval3_eq_foldr, foldr_add_map M.G.toVecSpace]
        rw [foldr_add_hom (M₁ := M.G.toVecSpace) (M₂ := scalarVecSpace F)
              (haarInner M.G a)
              (by unfold haarInner; rw [sa_mul_zero, M.G.h_zero])
              (fun w₁ w₂ => by unfold haarInner; rw [M.G.left_distrib, M.G.h_add])]
        have hpull : (M.G.delta p.2).foldr (fun q acc =>
            F.add (haarInner M.G a (T.fn p.1 q.1 q.2)) acc) F.zero =
            F.mul ((M.G.delta p.2).foldr (fun q acc =>
              F.add (F.mul (M.G.h (M.G.mul (M.G.star u) (M.G.mul (M.G.S q.1) v)))
                           (M.G.h (M.G.mul (M.G.star x) (M.G.mul (M.G.S q.2) y)))) acc) F.zero)
              (haarInner M.G a p.1) := by
          rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
                (fun c => F.mul c (haarInner M.G a p.1)) (sf_zero_mul F _)
                (fun c d => sf_right_distrib F c d _)]
          induction (M.G.delta p.2) with
          | nil => rfl
          | cons q qs ihq =>
              simp only [List.foldr, scalarVecSpace]
              rw [ihq]
              congr 1
              unfold haarInner
              change M.G.h (M.G.mul (M.G.star a) (M.G.smul _ p.1)) = _
              rw [M.G.mul_smul_right, M.G.h_smul]
        rw [hpull, fourierSlice_comp_coeff M.G u v x y p.2]
        rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
              (fun c => F.mul c (haarInner M.G a p.1)) (sf_zero_mul F _)
              (fun c d => sf_right_distrib F c d _)]
        induction (M.G.delta x) with
        | nil => rfl
        | cons px pxs ihx =>
            simp only [List.foldr, scalarVecSpace]
            rw [ihx]
            congr 1
            rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
                  (fun c => F.mul c (haarInner M.G a p.1)) (sf_zero_mul F _)
                  (fun c d => sf_right_distrib F c d _)]
            induction (M.G.delta y) with
            | nil => rfl
            | cons py pys _ =>
                simp only [List.foldr, F.mul_assoc]
  rw [hL_rew, foldr_add_swap (scalarVecSpace F)]
  induction (M.G.delta x) with
  | nil => rfl
  | cons px pxs ihx =>
      simp only [List.foldr, scalarVecSpace]
      rw [ihx, foldr_add_map (scalarVecSpace F), foldr_add_swap (scalarVecSpace F)]
      congr 1
      induction (M.G.delta y) with
      | nil => rfl
      | cons py pys ihy =>
          simp only [List.foldr, scalarVecSpace]
          rw [ihy, M.matCoeff_smul, sliceVec_action M px.1 py.1 a b]
          congr 1
          unfold fourierSliceAlg
          rw [foldr_add_hom (M₁ := M.G.toVecSpace) (M₂ := scalarVecSpace F)
                (haarInner M.G a)
                (by unfold haarInner; rw [sa_mul_zero, M.G.h_zero])
                (fun w₁ w₂ => by unfold haarInner; rw [M.G.left_distrib, M.G.h_add])]
          rw [foldr_add_hom (M₁ := scalarVecSpace F) (M₂ := scalarVecSpace F)
                (F.mul _) (sf_mul_zero F _) (F.left_distrib _)]
          induction (M.G.delta b) with
          | nil => rfl
          | cons p ps ihb =>
              dsimp only [List.foldr]
              rw [ihb]
              congr 1
              unfold haarInner
              rw [M.G.mul_smul_right, M.G.h_smul]

private theorem Ahat0_mul {F : StarField} (M : CQGFramework F) (T U : M.B.V)
    (hT : Ahat0 M T) (hU : Ahat0 M U) : Ahat0 M (M.B.mul T U) := by
  rcases hT with ⟨l₁, rfl⟩
  induction l₁ with
  | nil =>
      simp only [List.foldr]
      rw [sa_zero_mul M.B.toStarAlg]
      exact Ahat0_zero M
  | cons t ts iht =>
      simp only [List.foldr]
      rw [M.B.right_distrib, M.B.smul_mul]
      refine Ahat0_add M (Ahat0_smul M t.1 ?_) iht
      clear iht
      rcases hU with ⟨l₂, rfl⟩
      induction l₂ with
      | nil =>
          simp only [List.foldr]
          rw [sa_mul_zero M.B.toStarAlg]
          exact Ahat0_zero M
      | cons s ss ihs =>
          simp only [List.foldr]
          rw [M.B.left_distrib, M.B.mul_smul_right]
          refine Ahat0_add M (Ahat0_smul M s.1 ?_) ihs
          exact ⟨_, sliceVec_mul M t.2.1 t.2.2 s.2.1 s.2.2⟩

/-! ## Section 6: Norm-Closure Equivalence and C*-Subalgebra Theorem -/

private theorem Ahat0_sub_Ahat {F : StarField} (M : CQGFramework F) {U : M.B.V}
    (hU : Ahat0 M U) : M.Ahat U := by
  rcases hU with ⟨l, rfl⟩
  induction l with
  | nil => exact M.Ahat_zero
  | cons t ts ih =>
      simp only [List.foldr]
      exact M.Ahat_add _ _ (M.Ahat_smul t.1 _ (M.sliceVec_mem_Ahat t.2.1 t.2.2)) ih

private theorem normClosure_mono {F : StarField} (B : CStarOpAlg F)
    {S₁ S₂ : B.V → Prop} (hsub : ∀ x, S₁ x → S₂ x) {T : B.V}
    (hT : normClosure B S₁ T) : normClosure B S₂ T := by
  intro ε hε
  rcases hT ε hε with ⟨U, hU, hle⟩
  exact ⟨U, hsub U hU, hle⟩

private theorem normClosure_idem {F : StarField} (B : CStarOpAlg F)
    (S : B.V → Prop) {T : B.V} (hT : normClosure B (normClosure B S) T) :
    normClosure B S T := by
  intro ε hε
  let hε2 := of_half_pos F.base hε
  rcases hT _ hε2 with ⟨U, hU, hle1⟩
  rcases hU _ hε2 with ⟨V, hV, hle2⟩
  refine ⟨V, hV, ?_⟩
  have hsplit : B.add T (B.neg V) = B.add (B.add T (B.neg U)) (B.add U (B.neg V)) := by
    rw [B.add_assoc, ← B.add_assoc (B.neg U) U (B.neg V), B.add_left_neg, B.zero_add]
  rw [hsplit]
  refine F.base.le_trans _ _ _ (B.norm_add_le _ _) ?_
  have hsum := of_add_le_add F.base hle1 hle2
  rw [of_half_add_half F.base ε] at hsum
  exact hsum

private theorem normClosure_Ahat_iff {F : StarField} (M : CQGFramework F) (T : M.B.V) :
    normClosure M.B M.Ahat T ↔ normClosure M.B (Ahat0 M) T := by
  constructor
  · intro hT
    apply normClosure_idem M.B (Ahat0 M)
    exact normClosure_mono M.B (fun U hU => M.Ahat_in_closure U hU) hT
  · exact normClosure_mono M.B (fun U hU => Ahat0_sub_Ahat M hU)

private theorem normClosure_self {F : StarField} (B : CStarOpAlg F)
    {S : B.V → Prop} {T : B.V} (hT : S T) : normClosure B S T := by
  intro ε hε
  refine ⟨T, hT, ?_⟩
  rw [vs_add_right_neg B.toVecSpace, B.norm_zero]
  exact of_le_of_lt F.base hε

private theorem normClosure_cstar_subalgebra {F : StarField} (M : CQGFramework F) :
    IsCStarSubalgebra M.B (normClosure M.B M.Ahat) := by
  have heq := normClosure_Ahat_iff M
  refine {
    zero_mem := (heq _).mpr (normClosure_self M.B (Ahat0_zero M))
    add_mem := fun T U hT hU => by
      rw [heq] at hT hU ⊢
      intro ε hε
      let hε2 := of_half_pos F.base hε
      rcases hT _ hε2 with ⟨T₀, hT₀, hle1⟩
      rcases hU _ hε2 with ⟨U₀, hU₀, hle2⟩
      refine ⟨M.B.add T₀ U₀, Ahat0_add M hT₀ hU₀, ?_⟩
      have hsplit : M.B.add (M.B.add T U) (M.B.neg (M.B.add T₀ U₀)) =
          M.B.add (M.B.add T (M.B.neg T₀)) (M.B.add U (M.B.neg U₀)) := by
        rw [vs_neg_add M.B.toVecSpace, M.B.add_assoc, M.B.add_assoc,
            vs_add_left_comm M.B.toVecSpace U (M.B.neg T₀) (M.B.neg U₀), ← M.B.add_assoc]
      rw [hsplit]
      refine F.base.le_trans _ _ _ (M.B.norm_add_le _ _) ?_
      have hsum := of_add_le_add F.base hle1 hle2
      rw [of_half_add_half F.base ε] at hsum
      exact hsum
    neg_mem := fun T hT => by
      rw [heq] at hT ⊢
      intro ε hε
      rcases hT ε hε with ⟨T₀, hT₀, hle⟩
      refine ⟨M.B.neg T₀, Ahat0_neg M hT₀, ?_⟩
      rw [← vs_neg_add M.B.toVecSpace, M.B.norm_neg]
      exact hle
    smul_mem := fun c T hT => by
      rw [heq] at hT ⊢
      intro ε hε
      have hpos : F.base.lt F.base.zero (F.base.add (F.abs c) F.base.one) :=
        of_add_one_pos F.base (F.abs_nonneg c)
      have hδ : F.base.lt F.base.zero (F.base.mul ε (F.base.inv (F.base.add (F.abs c) F.base.one))) :=
        F.base.pos_mul _ _ hε (F.base.pos_inv _ hpos)
      rcases hT _ hδ with ⟨T₀, hT₀, hle⟩
      refine ⟨M.B.smul c T₀, Ahat0_smul M c hT₀, ?_⟩
      rw [← vs_smul_neg M.B.toVecSpace, ← M.B.smul_add]
      refine F.base.le_trans _ _ _ (M.B.norm_smul_le c _) ?_
      refine F.base.le_trans _ _ _ (F.base.mul_le_mul_of_nonneg_left _ _ _ (F.abs_nonneg c) hle) ?_
      exact of_mul_div_add_one_le F.base (F.abs_nonneg c) hε
    mul_mem := fun T U hT hU => by
      rw [heq] at hT hU ⊢
      intro ε hε
      let ε2 := F.base.mul ε (F.base.inv (F.base.add F.base.one F.base.one))
      have hε2 : F.base.lt F.base.zero ε2 := of_half_pos F.base hε
      have hposU : F.base.lt F.base.zero (F.base.add (M.B.norm U) F.base.one) :=
        of_add_one_pos F.base (M.B.norm_nonneg U)
      have hδ1 : F.base.lt F.base.zero (F.base.mul ε2 (F.base.inv (F.base.add (M.B.norm U) F.base.one))) :=
        F.base.pos_mul _ _ hε2 (F.base.pos_inv _ hposU)
      rcases hT _ hδ1 with ⟨T₀, hT₀, hle1⟩
      have hposT₀ : F.base.lt F.base.zero (F.base.add (M.B.norm T₀) F.base.one) :=
        of_add_one_pos F.base (M.B.norm_nonneg T₀)
      have hδ2 : F.base.lt F.base.zero (F.base.mul ε2 (F.base.inv (F.base.add (M.B.norm T₀) F.base.one))) :=
        F.base.pos_mul _ _ hε2 (F.base.pos_inv _ hposT₀)
      rcases hU _ hδ2 with ⟨U₀, hU₀, hle2⟩
      refine ⟨M.B.mul T₀ U₀, Ahat0_mul M T₀ U₀ hT₀ hU₀, ?_⟩
      have hsplit : M.B.add (M.B.mul T U) (M.B.neg (M.B.mul T₀ U₀)) =
          M.B.add (M.B.mul (M.B.add T (M.B.neg T₀)) U)
                  (M.B.mul T₀ (M.B.add U (M.B.neg U₀))) := by
        rw [M.B.right_distrib, M.B.left_distrib, sa_neg_mul M.B.toStarAlg,
            sa_mul_neg M.B.toStarAlg, M.B.add_assoc,
            ← M.B.add_assoc (M.B.neg (M.B.mul T₀ U)) (M.B.mul T₀ U),
            M.B.add_left_neg, M.B.zero_add]
      rw [hsplit]
      refine F.base.le_trans _ _ _ (M.B.norm_add_le _ _) ?_
      have hb1 : F.base.le (M.B.norm (M.B.mul (M.B.add T (M.B.neg T₀)) U)) ε2 := by
        refine F.base.le_trans _ _ _ (M.B.norm_mul_le _ _) ?_
        refine F.base.le_trans _ _ _ (of_mul_le_mul_of_nonneg_right F.base (M.B.norm_nonneg U) hle1) ?_
        rw [F.base.mul_comm _ (M.B.norm U)]
        exact of_mul_div_add_one_le F.base (M.B.norm_nonneg U) hε2
      have hb2 : F.base.le (M.B.norm (M.B.mul T₀ (M.B.add U (M.B.neg U₀)))) ε2 := by
        refine F.base.le_trans _ _ _ (M.B.norm_mul_le _ _) ?_
        refine F.base.le_trans _ _ _ (F.base.mul_le_mul_of_nonneg_left _ _ _ (M.B.norm_nonneg T₀) hle2) ?_
        exact of_mul_div_add_one_le F.base (M.B.norm_nonneg T₀) hε2
      have hsum := of_add_le_add F.base hb1 hb2
      rw [of_half_add_half F.base ε] at hsum
      exact hsum
    star_mem := fun T hT => by
      rw [heq] at hT ⊢
      intro ε hε
      rcases hT ε hε with ⟨T₀, hT₀, hle⟩
      refine ⟨M.B.star T₀, Ahat0_star M T₀ hT₀, ?_⟩
      rw [← sa_star_neg M.B.toStarAlg, ← M.B.star_add, M.B.norm_star]
      exact hle
    norm_closed := fun T hT => normClosure_idem M.B M.Ahat hT
  }

/-! ## Section 7: Constructive Non-Vacuity Witnesses (ℚ, C(S₃), and CQGFramework) -/

private abbrev QRaw := Int × Nat

private def qDen (p : QRaw) : Int := (p.2 : Int) + 1

private theorem qDen_pos (p : QRaw) : (0 : Int) < qDen p := by
  unfold qDen; omega

private def qRel (p q : QRaw) : Prop := p.1 * qDen q = q.1 * qDen p

private theorem qRel_refl (p : QRaw) : qRel p p := rfl

private theorem qRel_symm {p q : QRaw} (h : qRel p q) : qRel q p := h.symm

private theorem qRel_trans {p q r : QRaw} (h1 : qRel p q) (h2 : qRel q r) : qRel p r := by
  unfold qRel at *
  have hdq : qDen q ≠ 0 := by have := qDen_pos q; omega
  have hmul : (p.1 * qDen r) * qDen q = (r.1 * qDen p) * qDen q := by
    calc (p.1 * qDen r) * qDen q = (p.1 * qDen q) * qDen r := by
          rw [Int.mul_assoc, Int.mul_comm (qDen r) (qDen q), ← Int.mul_assoc]
      _ = (q.1 * qDen p) * qDen r := by rw [h1]
      _ = (q.1 * qDen r) * qDen p := by
          rw [Int.mul_assoc, Int.mul_comm (qDen p) (qDen r), ← Int.mul_assoc]
      _ = (r.1 * qDen q) * qDen p := by rw [h2]
      _ = (r.1 * qDen p) * qDen q := by
          rw [Int.mul_assoc, Int.mul_comm (qDen q) (qDen p), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hdq hmul

private def qSetoid : Setoid QRaw where
  r := qRel
  iseqv := ⟨qRel_refl, qRel_symm, qRel_trans⟩

private def Q : Type := Quotient qSetoid

private def qMk (n : Int) (d : Nat) : Q := Quotient.mk qSetoid (n, d)

private def qZero : Q := qMk 0 0
private def qOne : Q := qMk 1 0

private def qAddRaw (p q : QRaw) : QRaw :=
  (p.1 * qDen q + q.1 * qDen p, (p.2 + 1) * (q.2 + 1) - 1)

private theorem qDen_addRaw (p q : QRaw) : qDen (qAddRaw p q) = qDen p * qDen q := by
  unfold qAddRaw qDen
  have h1 : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : (((p.2 + 1) * (q.2 + 1) - 1 : Nat) : Int) + 1 = ((p.2 + 1) * (q.2 + 1) : Nat) := by
    omega
  rw [h2, Int.natCast_mul, Int.natCast_add, Int.natCast_add]
  rfl

private def qMulRaw (p q : QRaw) : QRaw :=
  (p.1 * q.1, (p.2 + 1) * (q.2 + 1) - 1)

private theorem qDen_mulRaw (p q : QRaw) : qDen (qMulRaw p q) = qDen p * qDen q := by
  unfold qMulRaw qDen
  have h1 : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have h2 : (((p.2 + 1) * (q.2 + 1) - 1 : Nat) : Int) + 1 = ((p.2 + 1) * (q.2 + 1) : Nat) := by
    omega
  rw [h2, Int.natCast_mul, Int.natCast_add, Int.natCast_add]
  rfl

private def qAdd : Q → Q → Q :=
  Quotient.lift₂ (fun p q => Quotient.mk qSetoid (qAddRaw p q)) fun p₁ q₁ p₂ q₂ hp hq => by
    apply Quotient.sound
    show qRel (qAddRaw p₁ q₁) (qAddRaw p₂ q₂)
    change qRel _ _ at hp; change qRel _ _ at hq; unfold qRel at hp hq ⊢
    rw [qDen_addRaw, qDen_addRaw]
    unfold qAddRaw
    simp only
    rw [Int.add_mul, Int.add_mul]
    have hA : p₁.1 * qDen q₁ * (qDen p₂ * qDen q₂) = p₂.1 * qDen q₂ * (qDen p₁ * qDen q₁) := by
      calc p₁.1 * qDen q₁ * (qDen p₂ * qDen q₂)
          = (p₁.1 * qDen p₂) * (qDen q₁ * qDen q₂) := by
            rw [Int.mul_assoc, Int.mul_left_comm (qDen q₁) (qDen p₂), ← Int.mul_assoc]
        _ = (p₂.1 * qDen p₁) * (qDen q₁ * qDen q₂) := by rw [hp]
        _ = p₂.1 * qDen q₂ * (qDen p₁ * qDen q₁) := by
            rw [Int.mul_comm (qDen q₁) (qDen q₂), Int.mul_assoc p₂.1 (qDen p₁),
                Int.mul_left_comm (qDen p₁) (qDen q₂), ← Int.mul_assoc]
    have hB : q₁.1 * qDen p₁ * (qDen p₂ * qDen q₂) = q₂.1 * qDen p₂ * (qDen p₁ * qDen q₁) := by
      calc q₁.1 * qDen p₁ * (qDen p₂ * qDen q₂)
          = (q₁.1 * qDen q₂) * (qDen p₁ * qDen p₂) := by
            rw [Int.mul_assoc, Int.mul_comm (qDen p₂) (qDen q₂),
                Int.mul_left_comm (qDen p₁) (qDen q₂), ← Int.mul_assoc]
        _ = (q₂.1 * qDen q₁) * (qDen p₁ * qDen p₂) := by rw [hq]
        _ = q₂.1 * qDen p₂ * (qDen p₁ * qDen q₁) := by
            rw [Int.mul_assoc, Int.mul_comm (qDen p₁) (qDen p₂),
                Int.mul_left_comm (qDen q₁) (qDen p₂), ← Int.mul_assoc,
                Int.mul_comm (qDen q₁) (qDen p₁)]
    rw [hA, hB]

private def qNeg : Q → Q :=
  Quotient.lift (fun p => Quotient.mk qSetoid (-p.1, p.2)) fun p₁ p₂ hp => by
    apply Quotient.sound
    show (-p₁.1) * qDen p₂ = (-p₂.1) * qDen p₁
    rw [Int.neg_mul, Int.neg_mul]
    exact congrArg Neg.neg hp

private def qMul : Q → Q → Q :=
  Quotient.lift₂ (fun p q => Quotient.mk qSetoid (qMulRaw p q)) fun p₁ q₁ p₂ q₂ hp hq => by
    apply Quotient.sound
    show qRel (qMulRaw p₁ q₁) (qMulRaw p₂ q₂)
    change qRel _ _ at hp; change qRel _ _ at hq; unfold qRel at hp hq ⊢
    rw [qDen_mulRaw, qDen_mulRaw]
    unfold qMulRaw
    simp only
    calc p₁.1 * q₁.1 * (qDen p₂ * qDen q₂)
        = (p₁.1 * qDen p₂) * (q₁.1 * qDen q₂) := by
          rw [Int.mul_assoc, Int.mul_left_comm q₁.1 (qDen p₂), ← Int.mul_assoc]
      _ = (p₂.1 * qDen p₁) * (q₂.1 * qDen q₁) := by rw [hp, hq]
      _ = p₂.1 * q₂.1 * (qDen p₁ * qDen q₁) := by
          rw [Int.mul_assoc, Int.mul_left_comm (qDen p₁) q₂.1, ← Int.mul_assoc]

private def qInvRaw (p : QRaw) : QRaw :=
  if 0 < p.1 then (qDen p, p.1.toNat - 1)
  else if p.1 < 0 then (-qDen p, (-p.1).toNat - 1)
  else (0, 0)

private theorem qInvRaw_pos_den (p : QRaw) (hp : 0 < p.1) : qDen (qInvRaw p) = p.1 := by
  unfold qInvRaw
  rw [if_pos hp]
  unfold qDen
  omega

private theorem qInvRaw_neg_den (p : QRaw) (hp : p.1 < 0) : qDen (qInvRaw p) = -p.1 := by
  unfold qInvRaw
  have h1 : ¬ (0 < p.1) := by omega
  rw [if_neg h1, if_pos hp]
  unfold qDen
  omega

private def qInv : Q → Q :=
  Quotient.lift (fun p => Quotient.mk qSetoid (qInvRaw p)) fun p₁ p₂ hp => by
    apply Quotient.sound
    show qRel (qInvRaw p₁) (qInvRaw p₂)
    change qRel _ _ at hp; unfold qRel at hp ⊢
    have hd1 := qDen_pos p₁
    have hd2 := qDen_pos p₂
    by_cases h1 : 0 < p₁.1
    · have h2 : 0 < p₂.1 := by
        have hm : 0 < p₁.1 * qDen p₂ := Int.mul_pos h1 hd2
        rw [hp] at hm
        exact Int.pos_of_mul_pos_left hm (by omega)
      rw [qInvRaw_pos_den p₁ h1, qInvRaw_pos_den p₂ h2]
      unfold qInvRaw; rw [if_pos h1, if_pos h2]; simp only
      rw [Int.mul_comm (qDen p₁) p₂.1, Int.mul_comm (qDen p₂) p₁.1]
      exact hp.symm
    · by_cases h1n : p₁.1 < 0
      · have h2n : p₂.1 < 0 := by
          have hm : 0 < (-p₁.1) * qDen p₂ := Int.mul_pos (by omega) hd2
          have hp' : (-p₁.1) * qDen p₂ = (-p₂.1) * qDen p₁ := by
            rw [Int.neg_mul, Int.neg_mul, hp]
          rw [hp'] at hm
          have hpos : 0 < -p₂.1 := Int.pos_of_mul_pos_left hm (by omega)
          omega
        have h2 : ¬ (0 < p₂.1) := by omega
        rw [qInvRaw_neg_den p₁ h1n, qInvRaw_neg_den p₂ h2n]
        unfold qInvRaw; rw [if_neg h1, if_pos h1n, if_neg h2, if_pos h2n]; simp only
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.mul_comm (qDen p₁) p₂.1, Int.mul_comm (qDen p₂) p₁.1]
        exact hp.symm
      · have h1z : p₁.1 = 0 := by omega
        have h2z : p₂.1 = 0 := by
          rw [h1z, Int.zero_mul] at hp
          by_cases h2z : p₂.1 = 0
          · exact h2z
          · exfalso
            by_cases hpos : 0 < p₂.1
            · have hm := Int.mul_pos hpos hd1; omega
            · have hneg : 0 < -p₂.1 := by omega
              have hm := Int.mul_pos hneg hd1
              rw [Int.neg_mul] at hm; omega
        unfold qInvRaw
        rw [if_neg h1, if_neg h1n, if_neg (by omega), if_neg (by omega)]

private def qLe : Q → Q → Prop :=
  Quotient.lift₂ (fun p q => p.1 * qDen q ≤ q.1 * qDen p) fun p₁ q₁ p₂ q₂ hp hq => by
    apply propext
    change qRel _ _ at hp; change qRel _ _ at hq; unfold qRel at hp hq
    have hd1 := qDen_pos p₁
    have hd2 := qDen_pos q₁
    have hd3 := qDen_pos p₂
    have hd4 := qDen_pos q₂
    constructor
    · intro hle
      have hmul : (p₁.1 * qDen q₁) * (qDen p₂ * qDen q₂) ≤
                  (q₁.1 * qDen p₁) * (qDen p₂ * qDen q₂) :=
        Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos hd3 hd4))
      have hL : (p₁.1 * qDen q₁) * (qDen p₂ * qDen q₂) =
                (p₂.1 * qDen q₂) * (qDen p₁ * qDen q₁) := by
        calc (p₁.1 * qDen q₁) * (qDen p₂ * qDen q₂)
            = (p₁.1 * qDen p₂) * (qDen q₁ * qDen q₂) := by
              rw [Int.mul_assoc, Int.mul_left_comm (qDen q₁) (qDen p₂), ← Int.mul_assoc]
          _ = (p₂.1 * qDen p₁) * (qDen q₁ * qDen q₂) := by rw [hp]
          _ = (p₂.1 * qDen q₂) * (qDen p₁ * qDen q₁) := by
              rw [Int.mul_comm (qDen q₁) (qDen q₂), Int.mul_assoc p₂.1 (qDen p₁),
                  Int.mul_left_comm (qDen p₁) (qDen q₂), ← Int.mul_assoc]
      have hR : (q₁.1 * qDen p₁) * (qDen p₂ * qDen q₂) =
                (q₂.1 * qDen p₂) * (qDen p₁ * qDen q₁) := by
        calc (q₁.1 * qDen p₁) * (qDen p₂ * qDen q₂)
            = (q₁.1 * qDen q₂) * (qDen p₁ * qDen p₂) := by
              rw [Int.mul_assoc, Int.mul_comm (qDen p₂) (qDen q₂),
                  Int.mul_left_comm (qDen p₁) (qDen q₂), ← Int.mul_assoc]
          _ = (q₂.1 * qDen q₁) * (qDen p₁ * qDen p₂) := by rw [hq]
          _ = (q₂.1 * qDen p₂) * (qDen p₁ * qDen q₁) := by
              rw [Int.mul_assoc, Int.mul_comm (qDen p₁) (qDen p₂),
                  Int.mul_left_comm (qDen q₁) (qDen p₂), ← Int.mul_assoc,
                  Int.mul_comm (qDen q₁) (qDen p₁)]
      rw [hL, hR] at hmul
      exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd1 hd2)
    · intro hle
      have hmul : (p₂.1 * qDen q₂) * (qDen p₁ * qDen q₁) ≤
                  (q₂.1 * qDen p₂) * (qDen p₁ * qDen q₁) :=
        Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos hd1 hd2))
      have hL : (p₂.1 * qDen q₂) * (qDen p₁ * qDen q₁) =
                (p₁.1 * qDen q₁) * (qDen p₂ * qDen q₂) := by
        calc (p₂.1 * qDen q₂) * (qDen p₁ * qDen q₁)
            = (p₂.1 * qDen p₁) * (qDen q₂ * qDen q₁) := by
              rw [Int.mul_assoc, Int.mul_left_comm (qDen q₂) (qDen p₁), ← Int.mul_assoc]
          _ = (p₁.1 * qDen p₂) * (qDen q₂ * qDen q₁) := by rw [hp]
          _ = (p₁.1 * qDen q₁) * (qDen p₂ * qDen q₂) := by
              rw [Int.mul_assoc, Int.mul_comm (qDen q₂) (qDen q₁),
                  Int.mul_left_comm (qDen p₂) (qDen q₁), ← Int.mul_assoc]
      have hR : (q₂.1 * qDen p₂) * (qDen p₁ * qDen q₁) =
                (q₁.1 * qDen p₁) * (qDen p₂ * qDen q₂) := by
        calc (q₂.1 * qDen p₂) * (qDen p₁ * qDen q₁)
            = (q₂.1 * qDen q₁) * (qDen p₂ * qDen p₁) := by
              rw [Int.mul_assoc, Int.mul_comm (qDen p₁) (qDen q₁),
                  Int.mul_left_comm (qDen p₂) (qDen q₁), ← Int.mul_assoc]
          _ = (q₁.1 * qDen q₂) * (qDen p₂ * qDen p₁) := by rw [hq]
          _ = (q₁.1 * qDen p₁) * (qDen p₂ * qDen q₂) := by
              rw [Int.mul_assoc, Int.mul_comm (qDen p₂) (qDen p₁),
                  Int.mul_left_comm (qDen q₂) (qDen p₁), ← Int.mul_assoc,
                  Int.mul_comm (qDen q₂) (qDen p₂)]
      rw [hL, hR] at hmul
      exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos hd3 hd4)

private def qLt (a b : Q) : Prop := qLe a b ∧ a ≠ b

private def qAbs : Q → Q :=
  Quotient.lift (fun p => Quotient.mk qSetoid (Int.ofNat p.1.natAbs, p.2)) fun p₁ p₂ hp => by
    apply Quotient.sound
    show (Int.ofNat p₁.1.natAbs) * qDen p₂ = (Int.ofNat p₂.1.natAbs) * qDen p₁
    have hd1 := qDen_pos p₁
    have hd2 := qDen_pos p₂
    have hnat : (p₁.1 * qDen p₂).natAbs = (p₂.1 * qDen p₁).natAbs := congrArg Int.natAbs hp
    rw [Int.natAbs_mul, Int.natAbs_mul] at hnat
    have h1 : (qDen p₂).natAbs = p₂.2 + 1 := by unfold qDen; omega
    have h2 : (qDen p₁).natAbs = p₁.2 + 1 := by unfold qDen; omega
    rw [h1, h2] at hnat
    have hcast : ((p₁.1.natAbs * (p₂.2 + 1) : Nat) : Int) = ((p₂.1.natAbs * (p₁.2 + 1) : Nat) : Int) :=
      congrArg Int.ofNat hnat
    rw [Int.natCast_mul, Int.natCast_mul] at hcast
    unfold qDen
    exact hcast

private theorem qLt_zero_iff (p : QRaw) : qLt qZero (Quotient.mk qSetoid p) ↔ 0 < p.1 := by
  unfold qLt qZero qMk qLe
  change (0 * qDen p ≤ p.1 * qDen (0, 0) ∧ Quotient.mk qSetoid (0, 0) ≠ Quotient.mk qSetoid p) ↔ 0 < p.1
  rw [Int.zero_mul]
  have hd : qDen (0, 0) = 1 := rfl
  rw [hd, Int.mul_one]
  constructor
  · intro ⟨hle, hne⟩
    have hne0 : p.1 ≠ 0 := by
      intro hz
      apply hne
      apply Quotient.sound
      show 0 * qDen p = p.1 * 1
      rw [hz, Int.zero_mul, Int.zero_mul]
    omega
  · intro hpos
    refine ⟨by omega, ?_⟩
    intro heq
    have hrel := Quotient.exact heq
    show False
    have : 0 * qDen p = p.1 * qDen (0, 0) := hrel
    rw [Int.zero_mul, hd, Int.mul_one] at this
    omega

private def ratOrderedField : OrderedField where
  R := Q
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt := qLt
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    show qRel (qAddRaw (qAddRaw p q) r) (qAddRaw p (qAddRaw q r))
    unfold qRel; rw [qDen_addRaw, qDen_addRaw, qDen_addRaw, qDen_addRaw]
    unfold qAddRaw; simp only
    change ((p.1 * qDen q + q.1 * qDen p) * qDen r + r.1 * qDen (qAddRaw p q)) * (qDen p * (qDen q * qDen r)) =
      (p.1 * qDen (qAddRaw q r) + (q.1 * qDen r + r.1 * qDen q) * qDen p) * (qDen p * qDen q * qDen r)
    rw [qDen_addRaw, qDen_addRaw]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · rw [Int.mul_assoc p.1 (qDen q) (qDen r), Int.mul_assoc (qDen p) (qDen q) (qDen r)]
    · congr 1
      · rw [Int.mul_assoc q.1 (qDen p) (qDen r), Int.mul_comm (qDen p) (qDen r),
            ← Int.mul_assoc q.1 (qDen r) (qDen p), Int.mul_assoc (qDen p) (qDen q) (qDen r)]
      · rw [Int.mul_comm (qDen p) (qDen q), ← Int.mul_assoc r.1 (qDen q) (qDen p),
            Int.mul_assoc (qDen q) (qDen p) (qDen r), Int.mul_left_comm (qDen p) (qDen q)]
  add_comm := fun a b => Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    show qRel (qAddRaw p q) (qAddRaw q p)
    unfold qRel; rw [qDen_addRaw, qDen_addRaw]
    unfold qAddRaw; simp only
    rw [Int.add_comm (p.1 * qDen q), Int.mul_comm (qDen q) (qDen p)]
  zero_add := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    show qRel (qAddRaw (0, 0) p) p
    unfold qRel; rw [qDen_addRaw]
    unfold qAddRaw; simp only
    have h0 : qDen (0, 0) = 1 := rfl
    rw [h0, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    show qRel (qAddRaw (-p.1, p.2) p) (0, 0)
    unfold qRel; rw [qDen_addRaw]
    unfold qAddRaw; simp only
    have h0 : qDen (0, 0) = 1 := rfl
    have hdn : qDen (-p.1, p.2) = qDen p := rfl
    rw [h0, hdn, Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    show qRel (qMulRaw (qMulRaw p q) r) (qMulRaw p (qMulRaw q r))
    unfold qRel; rw [qDen_mulRaw, qDen_mulRaw, qDen_mulRaw, qDen_mulRaw]
    unfold qMulRaw; simp only
    rw [Int.mul_assoc p.1, Int.mul_assoc (qDen p)]
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    show qRel (qMulRaw p q) (qMulRaw q p)
    unfold qRel; rw [qDen_mulRaw, qDen_mulRaw]
    unfold qMulRaw; simp only
    rw [Int.mul_comm p.1 q.1, Int.mul_comm (qDen p) (qDen q)]
  one_mul := fun a => Quotient.inductionOn a fun p => by
    apply Quotient.sound
    show qRel (qMulRaw (1, 0) p) p
    unfold qRel; rw [qDen_mulRaw]
    unfold qMulRaw; simp only
    have h1 : qDen (1, 0) = 1 := rfl
    rw [h1, Int.one_mul, Int.one_mul]
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun p q r => by
    apply Quotient.sound
    show qRel (qMulRaw p (qAddRaw q r)) (qAddRaw (qMulRaw p q) (qMulRaw p r))
    unfold qRel
    rw [qDen_mulRaw, qDen_addRaw, qDen_addRaw, qDen_mulRaw, qDen_mulRaw]
    unfold qMulRaw qAddRaw; simp only
    change (p.1 * (q.1 * qDen r + r.1 * qDen q)) * (qDen p * qDen q * (qDen p * qDen r)) =
      (p.1 * q.1 * qDen (qMulRaw p r) + p.1 * r.1 * qDen (qMulRaw p q)) * (qDen p * (qDen q * qDen r))
    rw [qDen_mulRaw, qDen_mulRaw, Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · rw [← Int.mul_assoc p.1 q.1, Int.mul_assoc (p.1 * q.1) (qDen r),
          Int.mul_assoc (p.1 * q.1) (qDen p * qDen r)]
      congr 1
      rw [Int.mul_comm (qDen r), Int.mul_assoc (qDen p * qDen q),
          Int.mul_comm (qDen p * qDen q), Int.mul_assoc (qDen p * qDen r),
          Int.mul_assoc (qDen p), ← Int.mul_assoc (qDen p) (qDen r),
          Int.mul_comm (qDen r) (qDen p * qDen q), Int.mul_assoc (qDen p) (qDen q) (qDen r)]
    · rw [← Int.mul_assoc p.1 r.1, Int.mul_assoc (p.1 * r.1) (qDen q),
          Int.mul_assoc (p.1 * r.1) (qDen p * qDen q)]
      congr 1
      rw [Int.mul_comm (qDen q), Int.mul_assoc (qDen p * qDen q),
          Int.mul_assoc (qDen p), ← Int.mul_assoc (qDen p) (qDen q),
          Int.mul_assoc (qDen p) (qDen r) (qDen q), Int.mul_comm (qDen r) (qDen q)]
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun p hp => by
    have hpos : 0 < p.1 := (qLt_zero_iff p).mp hp
    unfold qMul qInv qOne qMk
    apply Quotient.sound
    show qRel (qMulRaw p (qInvRaw p)) (1, 0)
    unfold qRel; rw [qDen_mulRaw, qInvRaw_pos_den p hpos]
    unfold qMulRaw qInvRaw; rw [if_pos hpos]; simp only
    have h1 : qDen (1, 0) = 1 := rfl
    rw [h1, Int.mul_one, Int.one_mul, Int.mul_comm]) ha
  le_refl := fun a => Quotient.inductionOn a fun p => Int.le_refl _
  le_trans := fun a b c h1 h2 => Quotient.inductionOn₃ a b c (fun p q r hpq hqr => by
    have hdq := qDen_pos q
    have h1' : p.1 * qDen q * qDen r ≤ q.1 * qDen p * qDen r :=
      Int.mul_le_mul_of_nonneg_right hpq (Int.le_of_lt (qDen_pos r))
    have h2' : q.1 * qDen r * qDen p ≤ r.1 * qDen q * qDen p :=
      Int.mul_le_mul_of_nonneg_right hqr (Int.le_of_lt (qDen_pos p))
    have hm1 : q.1 * qDen p * qDen r = q.1 * qDen r * qDen p := by
      rw [Int.mul_assoc, Int.mul_comm (qDen p), ← Int.mul_assoc]
    rw [hm1] at h1'
    have ht := Int.le_trans h1' h2'
    have hl : p.1 * qDen q * qDen r = (p.1 * qDen r) * qDen q := by
      rw [Int.mul_assoc, Int.mul_comm (qDen q), ← Int.mul_assoc]
    have hr : r.1 * qDen q * qDen p = (r.1 * qDen p) * qDen q := by
      rw [Int.mul_assoc, Int.mul_comm (qDen q), ← Int.mul_assoc]
    rw [hl, hr] at ht
    exact Int.le_of_mul_le_mul_right ht hdq) h1 h2
  le_antisymm := fun a b h1 h2 => Quotient.inductionOn₂ a b (fun p q hpq hqp => by
    apply Quotient.sound
    exact Int.le_antisymm hpq hqp) h1 h2
  lt_iff := fun _ _ => Iff.rfl
  zero_lt_one := (qLt_zero_iff (1, 0)).mpr (by decide)
  add_le_add_left := fun a b c hab => Quotient.inductionOn₃ a b c (fun p q r hle => by
    show (r.1 * qDen p + p.1 * qDen r) * qDen (qAddRaw r q) ≤
         (r.1 * qDen q + q.1 * qDen r) * qDen (qAddRaw r p)
    rw [qDen_addRaw, qDen_addRaw, Int.add_mul, Int.add_mul]
    have hsame : r.1 * qDen p * (qDen r * qDen q) = r.1 * qDen q * (qDen r * qDen p) := by
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (qDen p) (qDen r),
          Int.mul_left_comm (qDen q) (qDen r), Int.mul_comm (qDen p) (qDen q)]
    rw [hsame]
    have hmul : (p.1 * qDen q) * (qDen r * qDen r) ≤ (q.1 * qDen p) * (qDen r * qDen r) :=
      Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos (qDen_pos r) (qDen_pos r)))
    have hL : p.1 * qDen r * (qDen r * qDen q) = (p.1 * qDen q) * (qDen r * qDen r) := by
      rw [Int.mul_assoc, Int.mul_comm (qDen r) (qDen q),
          Int.mul_left_comm (qDen r) (qDen q), ← Int.mul_assoc]
    have hR : q.1 * qDen r * (qDen r * qDen p) = (q.1 * qDen p) * (qDen r * qDen r) := by
      rw [Int.mul_assoc, Int.mul_comm (qDen r) (qDen p),
          Int.mul_left_comm (qDen r) (qDen p), ← Int.mul_assoc]
    rw [hL, hR]
    exact Int.add_le_add_left hmul _) hab
  mul_le_mul_of_nonneg_left := fun a b c hc hab => Quotient.inductionOn₃ a b c (fun p q r hcr hle => by
    have hrnn : 0 ≤ r.1 := by
      have : 0 * qDen r ≤ r.1 * qDen (0, 0) := hcr
      have h0 : qDen (0, 0) = 1 := rfl
      rw [Int.zero_mul, h0, Int.mul_one] at this
      exact this
    show (r.1 * p.1) * qDen (qMulRaw r q) ≤ (r.1 * q.1) * qDen (qMulRaw r p)
    rw [qDen_mulRaw, qDen_mulRaw]
    have hmul := Int.mul_le_mul_of_nonneg_left hle (Int.mul_nonneg hrnn (Int.le_of_lt (qDen_pos r)))
    have hL : r.1 * p.1 * (qDen r * qDen q) = r.1 * qDen r * (p.1 * qDen q) := by
      rw [Int.mul_assoc, Int.mul_left_comm p.1 (qDen r), ← Int.mul_assoc]
    have hR : r.1 * q.1 * (qDen r * qDen p) = r.1 * qDen r * (q.1 * qDen p) := by
      rw [Int.mul_assoc, Int.mul_left_comm q.1 (qDen r), ← Int.mul_assoc]
    rw [hL, hR]
    exact hmul) hc hab
  pos_inv := fun a ha => Quotient.inductionOn a (fun p hp => by
    have hpos : 0 < p.1 := (qLt_zero_iff p).mp hp
    unfold qInv
    apply (qLt_zero_iff (qInvRaw p)).mpr
    unfold qInvRaw; rw [if_pos hpos]; exact qDen_pos p) ha
  pos_add := fun a b ha hb => Quotient.inductionOn₂ a b (fun p q hp hq => by
    have hp' := (qLt_zero_iff p).mp hp
    have hq' := (qLt_zero_iff q).mp hq
    apply (qLt_zero_iff (qAddRaw p q)).mpr
    unfold qAddRaw; simp only
    exact Int.add_pos (Int.mul_pos hp' (qDen_pos q)) (Int.mul_pos hq' (qDen_pos p))) ha hb
  pos_mul := fun a b ha hb => Quotient.inductionOn₂ a b (fun p q hp hq => by
    have hp' := (qLt_zero_iff p).mp hp
    have hq' := (qLt_zero_iff q).mp hq
    apply (qLt_zero_iff (qMulRaw p q)).mpr
    unfold qMulRaw; simp only
    exact Int.mul_pos hp' hq') ha hb

private def ratStarField : StarField where
  base := ratOrderedField
  K := Q
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  conj := id
  abs := qAbs
  add_assoc := ratOrderedField.add_assoc
  add_comm := ratOrderedField.add_comm
  zero_add := ratOrderedField.zero_add
  add_left_neg := ratOrderedField.add_left_neg
  mul_assoc := ratOrderedField.mul_assoc
  mul_comm := ratOrderedField.mul_comm
  one_mul := ratOrderedField.one_mul
  left_distrib := ratOrderedField.left_distrib
  conj_conj := fun _ => rfl
  conj_zero := rfl
  conj_one := rfl
  conj_add := fun _ _ => rfl
  conj_mul := fun _ _ => rfl
  abs_nonneg := fun a => Quotient.inductionOn a fun p => by
    show 0 * qDen (Int.ofNat p.1.natAbs, p.2) ≤ Int.ofNat p.1.natAbs * qDen (0, 0)
    have h0 : qDen (0, 0) = 1 := rfl
    rw [Int.zero_mul, h0, Int.mul_one]
    exact Int.natCast_nonneg _
  abs_zero := rfl
  abs_conj := fun _ => rfl

private theorem qAbs_eq_zero (a : Q) (h : qAbs a = qZero) : a = qZero := by
  refine Quotient.inductionOn a (fun p hp => ?_) h
  have hrel := Quotient.exact hp
  have h1 : (Int.ofNat p.1.natAbs) * qDen (0, 0) = 0 * qDen (Int.ofNat p.1.natAbs, p.2) := hrel
  have h0 : qDen (0, 0) = 1 := rfl
  rw [h0, Int.mul_one, Int.zero_mul] at h1
  have hz : p.1 = 0 := Int.natAbs_eq_zero.mp (Int.ofNat.inj h1)
  apply Quotient.sound
  show p.1 * qDen (0, 0) = 0 * qDen p
  rw [hz, Int.zero_mul, Int.zero_mul]

private theorem qAbs_neg (a : Q) : qAbs (qNeg a) = qAbs a :=
  Quotient.inductionOn a fun p => by
    apply Quotient.sound
    show (Int.ofNat (-p.1).natAbs) * qDen p = (Int.ofNat p.1.natAbs) * qDen p
    rw [Int.natAbs_neg]

private theorem qAbs_add_le (a b : Q) : qLe (qAbs (qAdd a b)) (qAdd (qAbs a) (qAbs b)) :=
  Quotient.inductionOn₂ a b fun p q => by
    show Int.ofNat (p.1 * qDen q + q.1 * qDen p).natAbs * qDen (qAddRaw (Int.ofNat p.1.natAbs, p.2) (Int.ofNat q.1.natAbs, q.2)) ≤
         (Int.ofNat p.1.natAbs * qDen q + Int.ofNat q.1.natAbs * qDen p) * qDen (Int.ofNat (p.1 * qDen q + q.1 * qDen p).natAbs, (p.2 + 1) * (q.2 + 1) - 1)
    have hdn : qDen (qAddRaw (Int.ofNat p.1.natAbs, p.2) (Int.ofNat q.1.natAbs, q.2)) =
               qDen (Int.ofNat (p.1 * qDen q + q.1 * qDen p).natAbs, (p.2 + 1) * (q.2 + 1) - 1) := rfl
    rw [hdn]
    refine Int.mul_le_mul_of_nonneg_right ?_ (Int.le_of_lt (qDen_pos _))
    have htri : (p.1 * qDen q + q.1 * qDen p).natAbs ≤
        (p.1 * qDen q).natAbs + (q.1 * qDen p).natAbs := Int.natAbs_add_le _ _
    have hcast : Int.ofNat (p.1 * qDen q + q.1 * qDen p).natAbs ≤
        Int.ofNat (p.1 * qDen q).natAbs + Int.ofNat (q.1 * qDen p).natAbs := by
      change (((p.1 * qDen q + q.1 * qDen p).natAbs : Nat) : Int) ≤
        (((p.1 * qDen q).natAbs : Nat) : Int) + (((q.1 * qDen p).natAbs : Nat) : Int)
      rw [← Int.natCast_add]; exact Int.ofNat_le.mpr htri
    have h1 : Int.ofNat (p.1 * qDen q).natAbs = Int.ofNat p.1.natAbs * qDen q := by
      rw [Int.natAbs_mul]
      change ((p.1.natAbs * (qDen q).natAbs : Nat) : Int) = ((p.1.natAbs : Nat) : Int) * qDen q
      rw [Int.natCast_mul]
      have : ((qDen q).natAbs : Int) = qDen q := by unfold qDen; omega
      rw [this]
    have h2 : Int.ofNat (q.1 * qDen p).natAbs = Int.ofNat q.1.natAbs * qDen p := by
      rw [Int.natAbs_mul]
      change ((q.1.natAbs * (qDen p).natAbs : Nat) : Int) = ((q.1.natAbs : Nat) : Int) * qDen p
      rw [Int.natCast_mul]
      have : ((qDen p).natAbs : Int) = qDen p := by unfold qDen; omega
      rw [this]
    rw [h1, h2] at hcast
    exact hcast

private theorem qAbs_mul (a b : Q) : qAbs (qMul a b) = qMul (qAbs a) (qAbs b) :=
  Quotient.inductionOn₂ a b fun p q => by
    apply Quotient.sound
    show Int.ofNat (p.1 * q.1).natAbs * qDen (qMulRaw (Int.ofNat p.1.natAbs, p.2) (Int.ofNat q.1.natAbs, q.2)) =
         (Int.ofNat p.1.natAbs * Int.ofNat q.1.natAbs) * qDen (Int.ofNat (p.1 * q.1).natAbs, (p.2 + 1) * (q.2 + 1) - 1)
    have hnm : Int.ofNat (p.1 * q.1).natAbs = Int.ofNat p.1.natAbs * Int.ofNat q.1.natAbs := by
      rw [Int.natAbs_mul]
      exact Int.natCast_mul p.1.natAbs q.1.natAbs
    rw [hnm]
    rfl

/-! ### Non-cocommutative Hopf *-algebra C(S₃) over ℚ (with S ≠ id) -/

private def s3Mul (g k : Fin 6) : Fin 6 :=
  match g.1, k.1 with
  | 0, _ => k
  | _, 0 => g
  | 1, 1 => ⟨0, by decide⟩
  | 1, 2 => ⟨4, by decide⟩
  | 1, 3 => ⟨5, by decide⟩
  | 1, 4 => ⟨2, by decide⟩
  | 1, 5 => ⟨3, by decide⟩
  | 2, 1 => ⟨5, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨4, by decide⟩
  | 2, 4 => ⟨3, by decide⟩
  | 2, 5 => ⟨1, by decide⟩
  | 3, 1 => ⟨4, by decide⟩
  | 3, 2 => ⟨5, by decide⟩
  | 3, 3 => ⟨0, by decide⟩
  | 3, 4 => ⟨1, by decide⟩
  | 3, 5 => ⟨2, by decide⟩
  | 4, 1 => ⟨3, by decide⟩
  | 4, 2 => ⟨1, by decide⟩
  | 4, 3 => ⟨2, by decide⟩
  | 4, 4 => ⟨5, by decide⟩
  | 4, 5 => ⟨0, by decide⟩
  | 5, 1 => ⟨2, by decide⟩
  | 5, 2 => ⟨3, by decide⟩
  | 5, 3 => ⟨1, by decide⟩
  | 5, 4 => ⟨0, by decide⟩
  | 5, 5 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

private def s3Inv (g : Fin 6) : Fin 6 :=
  match g.1 with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨3, by decide⟩
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩

private theorem s3_assoc : ∀ a b c : Fin 6, s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) := by
  decide

private theorem s3_one_mul : ∀ a : Fin 6, s3Mul ⟨0, by decide⟩ a = a := by decide
private theorem s3_mul_one : ∀ a : Fin 6, s3Mul a ⟨0, by decide⟩ = a := by decide
private theorem s3_inv_mul : ∀ a : Fin 6, s3Mul (s3Inv a) a = ⟨0, by decide⟩ := by decide
private theorem s3_mul_inv : ∀ a : Fin 6, s3Mul a (s3Inv a) = ⟨0, by decide⟩ := by decide
private theorem s3_inv_inv : ∀ a : Fin 6, s3Inv (s3Inv a) = a := by decide
private theorem s3_inv_mul_rev : ∀ a b : Fin 6, s3Inv (s3Mul a b) = s3Mul (s3Inv b) (s3Inv a) := by
  decide

private def s3Basis (g : Fin 6) : Fin 6 → ratStarField.K :=
  fun k => if k = g then ratStarField.one else ratStarField.zero

private def s3FinList : List (Fin 6) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩]

private def s3Sum {M : VecSpace ratStarField} (f : Fin 6 → M.V) : M.V :=
  s3FinList.foldr (fun g acc => M.add (f g) acc) M.zero

private abbrev s3VecSpace : VecSpace ratStarField where
  V := Fin 6 → ratStarField.K
  zero := fun _ => ratStarField.zero
  add := fun f g x => ratStarField.add (f x) (g x)
  neg := fun f x => ratStarField.neg (f x)
  smul := fun c f x => ratStarField.mul c (f x)
  add_assoc := fun f g h => funext fun x => ratStarField.add_assoc (f x) (g x) (h x)
  add_comm := fun f g => funext fun x => ratStarField.add_comm (f x) (g x)
  zero_add := fun f => funext fun x => ratStarField.zero_add (f x)
  add_left_neg := fun f => funext fun x => ratStarField.add_left_neg (f x)
  smul_add := fun c f g => funext fun x => ratStarField.left_distrib c (f x) (g x)
  add_smul := fun c d f => funext fun x => sf_right_distrib ratStarField c d (f x)
  mul_smul := fun c d f => funext fun x => ratStarField.mul_assoc c d (f x)
  one_smul := fun f => funext fun x => ratStarField.one_mul (f x)

private theorem q_mul_smul_right (c a b : ratStarField.K) :
    ratStarField.mul a (ratStarField.mul c b) = ratStarField.mul c (ratStarField.mul a b) := by
  rw [← ratStarField.mul_assoc, ratStarField.mul_comm a c, ratStarField.mul_assoc]

private abbrev s3StarAlg : StarAlg ratStarField where
  toVecSpace := s3VecSpace
  one := fun _ => ratStarField.one
  mul := fun f g x => ratStarField.mul (f x) (g x)
  star := id
  mul_assoc := fun f g h => funext fun x => ratStarField.mul_assoc (f x) (g x) (h x)
  one_mul := fun f => funext fun x => ratStarField.one_mul (f x)
  mul_one := fun f => funext fun x => sf_mul_one ratStarField (f x)
  left_distrib := fun f g h => funext fun x => ratStarField.left_distrib (f x) (g x) (h x)
  right_distrib := fun f g h => funext fun x => sf_right_distrib ratStarField (f x) (g x) (h x)
  smul_mul := fun c f g => funext fun x => ratStarField.mul_assoc c (f x) (g x)
  mul_smul_right := fun c f g => funext fun x =>
    q_mul_smul_right c (f x) (g x)
  star_star := fun _ => rfl
  star_one := rfl
  star_add := fun _ _ => rfl
  star_smul := fun _ _ => rfl
  star_mul := fun f g => funext fun x => ratStarField.mul_comm (f x) (g x)

private theorem fin6_cases {P : Fin 6 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) :
    ∀ x : Fin 6, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5

private theorem s3_expand (f : Fin 6 → ratStarField.K) :
    f = s3Sum (M := s3VecSpace) (fun g => s3VecSpace.smul (f g) (s3Basis g)) := by
  funext x
  revert x; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [s3Sum, s3FinList, s3VecSpace, s3Basis,
          sf_mul_one, sf_mul_zero, ratStarField.zero_add, sf_add_zero]

private theorem s3_sum_left_mul {M : VecSpace ratStarField} (k : Fin 6) (f : Fin 6 → M.V) :
    s3Sum (M := M) (fun g => f (s3Mul k g)) = s3Sum (M := M) f := by
  revert k; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [s3Sum, s3FinList, List.foldr, s3Mul, vs_add_zero]
  -- k = 1: (1, 0, 4, 5, 2, 3) vs (0, 1, 2, 3, 4, 5)
  · rw [vs_add_left_comm M (f ⟨1, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1; congr 1
    rw [vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨2, by decide⟩)]
    congr 1
    rw [M.add_comm (f ⟨5, by decide⟩) (f ⟨3, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨3, by decide⟩)]
  -- k = 2: (2, 5, 0, 4, 3, 1)
  · rw [vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1
    rw [M.add_comm (f ⟨3, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨1, by decide⟩)]
    congr 1; congr 1
    rw [M.add_comm (f ⟨4, by decide⟩) (f ⟨3, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨3, by decide⟩),
        M.add_comm (f ⟨5, by decide⟩) (f ⟨4, by decide⟩)]
  -- k = 3: (3, 4, 5, 0, 1, 2)
  · rw [vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨1, by decide⟩)]
    congr 1
    rw [M.add_comm (f ⟨5, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨2, by decide⟩)]
  -- k = 4: (4, 3, 1, 2, 5, 0)
  · rw [M.add_comm (f ⟨5, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨1, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨1, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨2, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨3, by decide⟩)]
  -- k = 5: (5, 2, 3, 1, 0, 4)
  · rw [vs_add_left_comm M (f ⟨1, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨1, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨2, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨3, by decide⟩)]
    congr 1
    rw [M.add_comm]

private theorem s3_sum_right_mul {M : VecSpace ratStarField} (k : Fin 6) (f : Fin 6 → M.V) :
    s3Sum (M := M) (fun g => f (s3Mul g k)) = s3Sum (M := M) f := by
  revert k; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [s3Sum, s3FinList, List.foldr, s3Mul, vs_add_zero]
  -- k = 1: (1, 0, 5, 4, 3, 2)
  · rw [vs_add_left_comm M (f ⟨1, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1; congr 1
    rw [M.add_comm (f ⟨3, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨2, by decide⟩)]
    congr 1
    rw [M.add_comm (f ⟨4, by decide⟩) (f ⟨3, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨3, by decide⟩),
        M.add_comm (f ⟨5, by decide⟩) (f ⟨4, by decide⟩)]
  -- k = 2: (2, 4, 0, 5, 1, 3)
  · rw [vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨1, by decide⟩)]
    congr 1; congr 1
    rw [M.add_comm (f ⟨5, by decide⟩) (f ⟨3, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨3, by decide⟩)]
  -- k = 3: (3, 5, 4, 0, 2, 1)
  · rw [vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1
    rw [M.add_comm (f ⟨2, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨1, by decide⟩)]
    congr 1
    rw [M.add_comm (f ⟨4, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨2, by decide⟩)]
    congr 1; congr 1
    rw [M.add_comm]
  -- k = 4: (4, 2, 3, 1, 5, 0)
  · rw [M.add_comm (f ⟨5, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨1, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨1, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨2, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨4, by decide⟩) (f ⟨3, by decide⟩)]
  -- k = 5: (5, 3, 1, 2, 0, 4)
  · rw [vs_add_left_comm M (f ⟨2, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨1, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨0, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨0, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨1, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨1, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨3, by decide⟩) (f ⟨2, by decide⟩),
        vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨2, by decide⟩)]
    congr 1
    rw [vs_add_left_comm M (f ⟨5, by decide⟩) (f ⟨3, by decide⟩)]
    congr 1
    rw [M.add_comm]

private theorem s3_sum_inv {M : VecSpace ratStarField} (f : Fin 6 → M.V) :
    s3Sum (M := M) (fun g => f (s3Inv g)) = s3Sum (M := M) f := by
  simp only [s3Sum, s3FinList, List.foldr, s3Inv, vs_add_zero]
  congr 1; congr 1; congr 1; congr 1
  exact M.add_comm _ _

private theorem s3_bilin_eval (M : VecSpace ratStarField) (B : BilinMap ratStarField s3VecSpace M)
    (f g : Fin 6 → ratStarField.K) :
    B.fn f g = s3Sum (M := M) (fun x => s3Sum (M := M) (fun y =>
      M.smul (ratStarField.mul (f x) (g y)) (B.fn (s3Basis x) (s3Basis y)))) := by
  have hfg : B.fn f g =
      B.fn (s3Sum (M := s3VecSpace) (fun x => s3VecSpace.smul (f x) (s3Basis x)))
           (s3Sum (M := s3VecSpace) (fun y => s3VecSpace.smul (g y) (s3Basis y))) := by
    rw [← s3_expand f, ← s3_expand g]
  rw [hfg]
  unfold s3Sum
  rw [foldr_add_hom (M₁ := s3VecSpace) (M₂ := M) (fun u => B.fn u _)
        (by rw [← vs_zero_smul s3VecSpace s3VecSpace.zero, B.map_smul_left, vs_zero_smul])
        (fun u v => B.map_add_left u v _)]
  have hx : ∀ l : List (Fin 6),
      l.foldr (fun x acc => M.add (B.fn (s3VecSpace.smul (f x) (s3Basis x))
        (s3FinList.foldr (fun y acc2 => s3VecSpace.add (s3VecSpace.smul (g y) (s3Basis y)) acc2) s3VecSpace.zero)) acc) M.zero =
      l.foldr (fun x acc => M.add (s3FinList.foldr (fun y acc2 =>
        M.add (M.smul (ratStarField.mul (f x) (g y)) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero) acc) M.zero := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ihx =>
        simp only [List.foldr]
        rw [ihx, B.map_smul_left]
        congr 1
        rw [foldr_add_hom (M₁ := s3VecSpace) (M₂ := M) (fun v => B.fn (s3Basis x) v)
              (by rw [← vs_zero_smul s3VecSpace s3VecSpace.zero, B.map_smul_right, vs_zero_smul])
              (fun u v => B.map_add_right _ u v)]
        rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (f x)) (vs_smul_zero M _) (M.smul_add _)]
        have hy : ∀ l2 : List (Fin 6),
            l2.foldr (fun y acc2 => M.add (M.smul (f x) (B.fn (s3Basis x) (s3VecSpace.smul (g y) (s3Basis y)))) acc2) M.zero =
            l2.foldr (fun y acc2 => M.add (M.smul (ratStarField.mul (f x) (g y)) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero := by
          intro l2
          induction l2 with
          | nil => rfl
          | cons y ys _ => simp only [List.foldr, B.map_smul_right, M.mul_smul]
        exact hy s3FinList
  exact hx s3FinList

private theorem s3_trilin_eval (M : VecSpace ratStarField) (T : TrilinMap ratStarField s3VecSpace M)
    (f g h : Fin 6 → ratStarField.K) :
    T.fn f g h = s3Sum (M := M) (fun x => s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
      M.smul (ratStarField.mul (f x) (ratStarField.mul (g y) (h z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))) := by
  have hfgh : T.fn f g h =
      T.fn (s3Sum (M := s3VecSpace) (fun x => s3VecSpace.smul (f x) (s3Basis x)))
           (s3Sum (M := s3VecSpace) (fun y => s3VecSpace.smul (g y) (s3Basis y)))
           (s3Sum (M := s3VecSpace) (fun z => s3VecSpace.smul (h z) (s3Basis z))) := by
    rw [← s3_expand f, ← s3_expand g, ← s3_expand h]
  rw [hfgh]
  unfold s3Sum
  rw [foldr_add_hom (M₁ := s3VecSpace) (M₂ := M) (fun u => T.fn u _ _)
        (by rw [← vs_zero_smul s3VecSpace s3VecSpace.zero, T.map_smul_1, vs_zero_smul])
        (fun u v => T.map_add_1 u v _ _)]
  have hx : ∀ l : List (Fin 6),
      l.foldr (fun x acc => M.add (T.fn (s3VecSpace.smul (f x) (s3Basis x))
        (s3FinList.foldr (fun y acc2 => s3VecSpace.add (s3VecSpace.smul (g y) (s3Basis y)) acc2) s3VecSpace.zero)
        (s3FinList.foldr (fun z acc3 => s3VecSpace.add (s3VecSpace.smul (h z) (s3Basis z)) acc3) s3VecSpace.zero)) acc) M.zero =
      l.foldr (fun x acc => M.add (s3FinList.foldr (fun y acc2 => M.add (s3FinList.foldr (fun z acc3 =>
        M.add (M.smul (ratStarField.mul (f x) (ratStarField.mul (g y) (h z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))) acc3) M.zero) acc2) M.zero) acc) M.zero := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ihx =>
        simp only [List.foldr]
        rw [ihx, T.map_smul_1]
        congr 1
        rw [foldr_add_hom (M₁ := s3VecSpace) (M₂ := M) (fun v => T.fn (s3Basis x) v _)
              (by rw [← vs_zero_smul s3VecSpace s3VecSpace.zero, T.map_smul_2, vs_zero_smul])
              (fun u v => T.map_add_2 _ u v _)]
        rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (f x)) (vs_smul_zero M _) (M.smul_add _)]
        have hy : ∀ l2 : List (Fin 6),
            l2.foldr (fun y acc2 => M.add (M.smul (f x) (T.fn (s3Basis x) (s3VecSpace.smul (g y) (s3Basis y))
              (s3FinList.foldr (fun z acc3 => s3VecSpace.add (s3VecSpace.smul (h z) (s3Basis z)) acc3) s3VecSpace.zero))) acc2) M.zero =
            l2.foldr (fun y acc2 => M.add (s3FinList.foldr (fun z acc3 =>
              M.add (M.smul (ratStarField.mul (f x) (ratStarField.mul (g y) (h z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))) acc3) M.zero) acc2) M.zero := by
          intro l2
          induction l2 with
          | nil => rfl
          | cons y ys ihy =>
              simp only [List.foldr]
              rw [ihy, T.map_smul_2]
              congr 1
              rw [foldr_add_hom (M₁ := s3VecSpace) (M₂ := M) (fun w => T.fn (s3Basis x) (s3Basis y) w)
                    (by rw [← vs_zero_smul s3VecSpace s3VecSpace.zero, T.map_smul_3, vs_zero_smul])
                    (fun u v => T.map_add_3 _ _ u v)]
              rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (g y)) (vs_smul_zero M _) (M.smul_add _)]
              rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (f x)) (vs_smul_zero M _) (M.smul_add _)]
              have hz : ∀ l3 : List (Fin 6),
                  l3.foldr (fun z acc3 => M.add (M.smul (f x) (M.smul (g y) (T.fn (s3Basis x) (s3Basis y) (s3VecSpace.smul (h z) (s3Basis z))))) acc3) M.zero =
                  l3.foldr (fun z acc3 => M.add (M.smul (ratStarField.mul (f x) (ratStarField.mul (g y) (h z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))) acc3) M.zero := by
                intro l3
                induction l3 with
                | nil => rfl
                | cons z zs _ => simp only [List.foldr, T.map_smul_3, M.mul_smul]
              exact hz s3FinList
        exact hy s3FinList
  exact hx s3FinList

private theorem s3_sum_delta {M : VecSpace ratStarField} (a : Fin 6) (F : Fin 6 → M.V) :
    s3Sum (M := M) (fun x => M.smul (s3Basis a x) (F x)) = F a := by
  revert a; refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [s3Sum, s3FinList, s3Basis, M.one_smul, vs_zero_smul, M.zero_add, vs_add_zero]

private def s3Delta (f : s3VecSpace.V) : List (s3VecSpace.V × s3VecSpace.V) :=
  s3FinList.map (fun g => ((s3Basis g : s3VecSpace.V), (fun k => f (s3Mul g k) : s3VecSpace.V)))

private theorem s3_eval2_delta (M : VecSpace ratStarField) (B : BilinMap ratStarField s3VecSpace M)
    (f : Fin 6 → ratStarField.K) :
    eval2 B (s3Delta f) = s3Sum (M := M) (fun x => s3Sum (M := M) (fun y =>
      M.smul (f (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y)))) := by
  unfold s3Delta
  rw [eval2_eq_foldr, foldr_add_map M]
  have hpt : ∀ x : Fin 6,
      B.fn (s3Basis x) (fun k => f (s3Mul x k)) =
      s3Sum (M := M) (fun y => M.smul (f (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y))) := by
    intro x
    rw [s3_bilin_eval M B (s3Basis x) (fun k => f (s3Mul x k))]
    have h1 : s3Sum (M := M) (fun x' => s3Sum (M := M) (fun y =>
        M.smul (ratStarField.mul (s3Basis x x') (f (s3Mul x y))) (B.fn (s3Basis x') (s3Basis y)))) =
        s3Sum (M := M) (fun x' => M.smul (s3Basis x x') (s3Sum (M := M) (fun y =>
          M.smul (f (s3Mul x y)) (B.fn (s3Basis x') (s3Basis y))))) := by
      congr 1; funext x'
      unfold s3Sum
      rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (s3Basis x x')) (vs_smul_zero M _) (M.smul_add _)]
      have hy : ∀ l : List (Fin 6),
          l.foldr (fun y acc => M.add (M.smul (ratStarField.mul (s3Basis x x') (f (s3Mul x y))) (B.fn (s3Basis x') (s3Basis y))) acc) M.zero =
          l.foldr (fun y acc => M.add (M.smul (s3Basis x x') (M.smul (f (s3Mul x y)) (B.fn (s3Basis x') (s3Basis y)))) acc) M.zero := by
        intro l
        induction l with
        | nil => rfl
        | cons y ys _ => simp only [List.foldr, M.mul_smul]
      exact hy s3FinList
    rw [h1, s3_sum_delta]
  have hx_l : ∀ l : List (Fin 6),
      l.foldr (fun x acc => M.add (B.fn (s3Basis x) (fun k => f (s3Mul x k))) acc) M.zero =
      l.foldr (fun x acc => M.add (s3Sum (M := M) (fun y => M.smul (f (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y)))) acc) M.zero := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ihx => simp only [List.foldr]; rw [hpt x, ihx]
  exact hx_l s3FinList

private def qSixth : ratStarField.K := qMk 1 5

private theorem qSixth_mul_six :
    ratStarField.mul qSixth
      (ratStarField.add ratStarField.one
        (ratStarField.add ratStarField.one
          (ratStarField.add ratStarField.one
            (ratStarField.add ratStarField.one
              (ratStarField.add ratStarField.one ratStarField.one))))) = ratStarField.one := by
  apply Quotient.sound
  show qRel (qMulRaw (1, 5) (qAddRaw (1, 0) (qAddRaw (1, 0) (qAddRaw (1, 0) (qAddRaw (1, 0) (qAddRaw (1, 0) (1, 0))))))) (1, 0)
  rfl

private theorem qSixth_mul_eq_zero (y : ratStarField.K)
    (hy : ratStarField.mul qSixth y = ratStarField.zero) : y = ratStarField.zero := by
  let six : ratStarField.K :=
    ratStarField.add ratStarField.one
      (ratStarField.add ratStarField.one
        (ratStarField.add ratStarField.one
          (ratStarField.add ratStarField.one
            (ratStarField.add ratStarField.one ratStarField.one))))
  have h6 : ratStarField.mul six (ratStarField.mul qSixth y) = ratStarField.zero := by
    rw [hy, sf_mul_zero]
  rw [← ratStarField.mul_assoc, ratStarField.mul_comm six qSixth, qSixth_mul_six,
      ratStarField.one_mul] at h6
  exact h6

private def s3HopfAlg : HopfStarHaarAlg ratStarField where
  toStarAlg := s3StarAlg
  delta := s3Delta
  eps := fun f => f ⟨0, by decide⟩
  S := fun f g => f (s3Inv g)
  h := fun f => qMul qSixth (s3Sum (M := scalarVecSpace ratStarField) f)
  coassoc := fun f M T => by
    rw [eval3_flatMap, eval3_flatMap]
    unfold s3Delta
    rw [foldr_add_map M, foldr_add_map M]
    -- Expand both sides via s3_trilin_eval
    have hL : s3FinList.foldr (fun g acc =>
        M.add (eval3 T ((s3FinList.map (fun h => (s3Basis h, fun k => s3Basis g (s3Mul h k)))).map
          (fun q => (q.1, q.2, fun k => f (s3Mul g k))))) acc) M.zero =
        s3Sum (M := M) (fun x => s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
          M.smul (f (s3Mul (s3Mul x y) z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))) := by
      have h1 : s3FinList.foldr (fun g acc =>
          M.add (eval3 T ((s3FinList.map (fun h => (s3Basis h, fun k => s3Basis g (s3Mul h k)))).map
            (fun q => (q.1, q.2, fun k => f (s3Mul g k))))) acc) M.zero =
          s3Sum (M := M) (fun g => s3Sum (M := M) (fun x => s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
            M.smul (s3Basis g (s3Mul x y))
              (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))))) := by
        have h1_g : ∀ g : Fin 6,
            eval3 T ((s3FinList.map (fun h => (s3Basis h, fun k => s3Basis g (s3Mul h k)))).map
              (fun q => (q.1, q.2, fun k => f (s3Mul g k)))) =
            s3Sum (M := M) (fun x => s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
              M.smul (s3Basis g (s3Mul x y))
                (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z)))))) := by
          intro g
          rw [eval3_eq_foldr, foldr_add_map M, foldr_add_map M]
          have h1_x : ∀ x : Fin 6,
              T.fn (s3Basis x) (fun k => s3Basis g (s3Mul x k)) (fun k => f (s3Mul g k)) =
              s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
                M.smul (s3Basis g (s3Mul x y))
                  (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))) := by
            intro x
            rw [s3_trilin_eval M T (s3Basis x) (fun k => s3Basis g (s3Mul x k)) (fun k => f (s3Mul g k))]
            have hpull : s3Sum (M := M) (fun x' => s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
                M.smul (ratStarField.mul (s3Basis x x') (ratStarField.mul (s3Basis g (s3Mul x y)) (f (s3Mul g z))))
                  (T.fn (s3Basis x') (s3Basis y) (s3Basis z))))) =
                s3Sum (M := M) (fun x' => M.smul (s3Basis x x')
                  (s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
                    M.smul (s3Basis g (s3Mul x y))
                      (M.smul (f (s3Mul g z)) (T.fn (s3Basis x') (s3Basis y) (s3Basis z))))))) := by
              congr 1; funext x'
              unfold s3Sum
              rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (s3Basis x x')) (vs_smul_zero M _) (M.smul_add _)]
              have hy_l : ∀ l : List (Fin 6),
                  l.foldr (fun y acc => M.add (s3FinList.foldr (fun z acc2 =>
                    M.add (M.smul (ratStarField.mul (s3Basis x x') (ratStarField.mul (s3Basis g (s3Mul x y)) (f (s3Mul g z))))
                      (T.fn (s3Basis x') (s3Basis y) (s3Basis z))) acc2) M.zero) acc) M.zero =
                  l.foldr (fun y acc => M.add (M.smul (s3Basis x x') (s3FinList.foldr (fun z acc2 =>
                    M.add (M.smul (s3Basis g (s3Mul x y))
                      (M.smul (f (s3Mul g z)) (T.fn (s3Basis x') (s3Basis y) (s3Basis z)))) acc2) M.zero)) acc) M.zero := by
                intro l
                induction l with
                | nil => rfl
                | cons y ys ihy =>
                    simp only [List.foldr]
                    rw [ihy, foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (s3Basis x x')) (vs_smul_zero M _) (M.smul_add _)]
                    congr 1
                    have hz_l : ∀ l2 : List (Fin 6),
                        l2.foldr (fun z acc2 =>
                          M.add (M.smul (ratStarField.mul (s3Basis x x') (ratStarField.mul (s3Basis g (s3Mul x y)) (f (s3Mul g z))))
                            (T.fn (s3Basis x') (s3Basis y) (s3Basis z))) acc2) M.zero =
                        l2.foldr (fun z acc2 =>
                          M.add (M.smul (s3Basis x x') (M.smul (s3Basis g (s3Mul x y))
                            (M.smul (f (s3Mul g z)) (T.fn (s3Basis x') (s3Basis y) (s3Basis z))))) acc2) M.zero := by
                      intro l2
                      induction l2 with
                      | nil => rfl
                      | cons z zs _ => simp only [List.foldr, M.mul_smul]
                    exact hz_l s3FinList
              exact hy_l s3FinList
            rw [hpull, s3_sum_delta]
          have hx_l : ∀ l : List (Fin 6),
              l.foldr (fun x acc => M.add (T.fn (s3Basis x) (fun k => s3Basis g (s3Mul x k)) (fun k => f (s3Mul g k))) acc) M.zero =
              l.foldr (fun x acc => M.add (s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
                M.smul (s3Basis g (s3Mul x y))
                  (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z)))))) acc) M.zero := by
            intro l
            induction l with
            | nil => rfl
            | cons x xs ihx => simp only [List.foldr]; rw [h1_x x, ihx]
          exact hx_l s3FinList
        have hg_l : ∀ l : List (Fin 6),
            l.foldr (fun g acc => M.add (eval3 T ((s3FinList.map (fun h => (s3Basis h, fun k => s3Basis g (s3Mul h k)))).map
              (fun q => (q.1, q.2, fun k => f (s3Mul g k))))) acc) M.zero =
            l.foldr (fun g acc => M.add (s3Sum (M := M) (fun x => s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
              M.smul (s3Basis g (s3Mul x y))
                (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))))) acc) M.zero := by
          intro l
          induction l with
          | nil => rfl
          | cons g gs ihg => simp only [List.foldr]; rw [h1_g g, ihg]
        exact hg_l s3FinList
      rw [h1]
      refine (foldr_add_swap M _ s3FinList s3FinList).trans ?_
      change s3Sum (M := M) (fun x => s3Sum (M := M) (fun g => s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
        M.smul (s3Basis g (s3Mul x y)) (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))))) = _
      congr 1; funext x
      refine (foldr_add_swap M _ s3FinList s3FinList).trans ?_
      change s3Sum (M := M) (fun y => s3Sum (M := M) (fun g => s3Sum (M := M) (fun z =>
        M.smul (s3Basis g (s3Mul x y)) (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z)))))) = _
      congr 1; funext y
      refine (foldr_add_swap M _ s3FinList s3FinList).trans ?_
      change s3Sum (M := M) (fun z => s3Sum (M := M) (fun g =>
        M.smul (s3Basis g (s3Mul x y)) (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))) = _
      congr 1; funext z
      have hsym : ∀ g, s3Basis g (s3Mul x y) = s3Basis (s3Mul x y) g := fun g => by
        unfold s3Basis; by_cases h : s3Mul x y = g
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      have hfn : (fun g => M.smul (s3Basis g (s3Mul x y))
          (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z)))) =
          (fun g => M.smul (s3Basis (s3Mul x y) g)
          (M.smul (f (s3Mul g z)) (T.fn (s3Basis x) (s3Basis y) (s3Basis z)))) := by
        funext g; rw [hsym g]
      exact (congrArg (s3Sum (M := M)) hfn).trans (s3_sum_delta (M := M) (s3Mul x y) _)
    have hR : s3FinList.foldr (fun x acc =>
        M.add (eval3 T ((s3FinList.map (fun y => (s3Basis y, fun z => f (s3Mul x (s3Mul y z))))).map
          (fun q => (s3Basis x, q.1, q.2)))) acc) M.zero =
        s3Sum (M := M) (fun x => s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
          M.smul (f (s3Mul x (s3Mul y z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))) := by
      have hR_pt : ∀ x : Fin 6,
          eval3 T ((s3FinList.map (fun y => (s3Basis y, fun z => f (s3Mul x (s3Mul y z))))).map
            (fun q => (s3Basis x, q.1, q.2))) =
          s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
            M.smul (f (s3Mul x (s3Mul y z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z)))) := by
        intro x
        rw [eval3_eq_foldr, foldr_add_map M, foldr_add_map M]
        have hR_y : ∀ y : Fin 6,
            T.fn (s3Basis x) (s3Basis y) (fun z => f (s3Mul x (s3Mul y z))) =
            s3Sum (M := M) (fun z =>
              M.smul (f (s3Mul x (s3Mul y z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))) := by
          intro y
          rw [s3_trilin_eval M T (s3Basis x) (s3Basis y) (fun z => f (s3Mul x (s3Mul y z)))]
          have hpull1 : s3Sum (M := M) (fun x' => s3Sum (M := M) (fun y' => s3Sum (M := M) (fun z =>
              M.smul (ratStarField.mul (s3Basis x x') (ratStarField.mul (s3Basis y y') (f (s3Mul x (s3Mul y z)))))
                (T.fn (s3Basis x') (s3Basis y') (s3Basis z))))) =
              s3Sum (M := M) (fun x' => M.smul (s3Basis x x')
                (s3Sum (M := M) (fun y' => M.smul (s3Basis y y')
                  (s3Sum (M := M) (fun z =>
                    M.smul (f (s3Mul x (s3Mul y z))) (T.fn (s3Basis x') (s3Basis y') (s3Basis z))))))) := by
            congr 1; funext x'
            unfold s3Sum
            rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (s3Basis x x')) (vs_smul_zero M _) (M.smul_add _)]
            have hy_l : ∀ l : List (Fin 6),
                l.foldr (fun y' acc => M.add (s3FinList.foldr (fun z acc2 =>
                  M.add (M.smul (ratStarField.mul (s3Basis x x') (ratStarField.mul (s3Basis y y') (f (s3Mul x (s3Mul y z)))))
                    (T.fn (s3Basis x') (s3Basis y') (s3Basis z))) acc2) M.zero) acc) M.zero =
                l.foldr (fun y' acc => M.add (M.smul (s3Basis x x') (M.smul (s3Basis y y')
                  (s3FinList.foldr (fun z acc2 =>
                    M.add (M.smul (f (s3Mul x (s3Mul y z))) (T.fn (s3Basis x') (s3Basis y') (s3Basis z))) acc2) M.zero))) acc) M.zero := by
              intro l
              induction l with
              | nil => rfl
              | cons y' ys' ihy' =>
                  simp only [List.foldr]
                  rw [ihy', foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (s3Basis y y')) (vs_smul_zero M _) (M.smul_add _),
                      foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (s3Basis x x')) (vs_smul_zero M _) (M.smul_add _)]
                  congr 1
                  have hz_l : ∀ l2 : List (Fin 6),
                      l2.foldr (fun z acc2 =>
                        M.add (M.smul (ratStarField.mul (s3Basis x x') (ratStarField.mul (s3Basis y y') (f (s3Mul x (s3Mul y z)))))
                          (T.fn (s3Basis x') (s3Basis y') (s3Basis z))) acc2) M.zero =
                      l2.foldr (fun z acc2 =>
                        M.add (M.smul (s3Basis x x') (M.smul (s3Basis y y')
                          (M.smul (f (s3Mul x (s3Mul y z))) (T.fn (s3Basis x') (s3Basis y') (s3Basis z))))) acc2) M.zero := by
                    intro l2
                    induction l2 with
                    | nil => rfl
                    | cons z zs _ => simp only [List.foldr, M.mul_smul]
                  exact hz_l s3FinList
            exact hy_l s3FinList
          rw [hpull1, s3_sum_delta, s3_sum_delta]
        have hy_out : ∀ l : List (Fin 6),
            l.foldr (fun y acc => M.add (T.fn (s3Basis x) (s3Basis y) (fun z => f (s3Mul x (s3Mul y z)))) acc) M.zero =
            l.foldr (fun y acc => M.add (s3Sum (M := M) (fun z =>
              M.smul (f (s3Mul x (s3Mul y z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z)))) acc) M.zero := by
          intro l
          induction l with
          | nil => rfl
          | cons y ys ihy => simp only [List.foldr]; rw [hR_y y, ihy]
        exact hy_out s3FinList
      have hx_out : ∀ l : List (Fin 6),
          l.foldr (fun x acc =>
            M.add (eval3 T ((s3FinList.map (fun y => (s3Basis y, fun z => f (s3Mul x (s3Mul y z))))).map
              (fun q => (s3Basis x, q.1, q.2)))) acc) M.zero =
          l.foldr (fun x acc => M.add (s3Sum (M := M) (fun y => s3Sum (M := M) (fun z =>
            M.smul (f (s3Mul x (s3Mul y z))) (T.fn (s3Basis x) (s3Basis y) (s3Basis z))))) acc) M.zero := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ihx => simp only [List.foldr]; rw [hR_pt x, ihx]
      exact hx_out s3FinList
    rw [hL, hR]
    congr 1; funext x; congr 1; funext y; congr 1; funext z; rw [s3_assoc]
  delta_one := fun M B => by
    rw [s3_eval2_delta, eval2, eval2, vs_add_zero, s3_bilin_eval]
    congr 1
  delta_zero := fun M B => by
    rw [s3_eval2_delta, eval2]
    unfold s3Sum
    have houter : ∀ l : List (Fin 6),
        l.foldr (fun x acc => M.add (s3FinList.foldr (fun y acc2 =>
          M.add (M.smul ratStarField.zero (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero) acc) M.zero = M.zero := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ihx =>
          simp only [List.foldr]
          rw [ihx]
          have h0 : ∀ l2 : List (Fin 6),
              l2.foldr (fun y acc2 => M.add (M.smul ratStarField.zero (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero = M.zero := by
            intro l2
            induction l2 with
            | nil => rfl
            | cons y ys ihy => dsimp only [List.foldr]; rw [vs_zero_smul, M.zero_add]; exact ihy
          rw [h0 s3FinList, M.zero_add]
    exact houter s3FinList
  delta_add := fun a b M B => by
    rw [eval2_append, s3_eval2_delta, s3_eval2_delta, s3_eval2_delta]
    unfold s3Sum
    have houter : ∀ l : List (Fin 6),
        l.foldr (fun x acc => M.add (s3FinList.foldr (fun y acc2 =>
          M.add (M.smul (ratStarField.add (a (s3Mul x y)) (b (s3Mul x y))) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero) acc) M.zero =
        M.add (l.foldr (fun x acc => M.add (s3FinList.foldr (fun y acc2 =>
          M.add (M.smul (a (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero) acc) M.zero)
              (l.foldr (fun x acc => M.add (s3FinList.foldr (fun y acc2 =>
          M.add (M.smul (b (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero) acc) M.zero) := by
      intro l
      induction l with
      | nil => symm; exact M.zero_add M.zero
      | cons x xs ihx =>
          simp only [List.foldr]
          rw [ihx]
          have hinner : ∀ l2 : List (Fin 6),
              l2.foldr (fun y acc2 =>
                M.add (M.smul (ratStarField.add (a (s3Mul x y)) (b (s3Mul x y))) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero =
              M.add (l2.foldr (fun y acc2 => M.add (M.smul (a (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero)
                    (l2.foldr (fun y acc2 => M.add (M.smul (b (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero) := by
            intro l2
            induction l2 with
            | nil => symm; exact M.zero_add M.zero
            | cons y ys ihy =>
                simp only [List.foldr]
                rw [M.add_smul, ihy]
                exact (M.add_assoc _ _ _).trans
                  ((congrArg (M.add _) (vs_add_left_comm M (M.smul (b (s3Mul x y)) _) _ _)).trans
                    (M.add_assoc _ _ _).symm)
          rw [hinner s3FinList]
          exact (M.add_assoc _ _ _).trans
            ((congrArg (M.add _) (vs_add_left_comm M (s3FinList.foldr (fun y acc2 =>
              M.add (M.smul (b (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero) _ _)).trans
              (M.add_assoc _ _ _).symm)
    exact houter s3FinList
  delta_smul := fun c a M B => by
    rw [s3_eval2_delta, eval2_eq_foldr, foldr_add_map M]
    have hmap : (s3Delta a).foldr (fun p acc => M.add (B.fn (s3StarAlg.smul c p.1) p.2) acc) M.zero =
        M.smul c (eval2 B (s3Delta a)) := by
      rw [eval2_eq_foldr, foldr_add_hom (M₁ := M) (M₂ := M) (M.smul c) (vs_smul_zero M c) (M.smul_add c)]
      induction (s3Delta a) with
      | nil => rfl
      | cons p ps _ => simp only [List.foldr, B.map_smul_left]
    rw [hmap, s3_eval2_delta]
    unfold s3Sum
    rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul c) (vs_smul_zero M c) (M.smul_add c)]
    have houter : ∀ l : List (Fin 6),
        l.foldr (fun x acc => M.add (s3FinList.foldr (fun y acc2 =>
          M.add (M.smul (ratStarField.mul c (a (s3Mul x y))) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero) acc) M.zero =
        l.foldr (fun x acc => M.add (M.smul c (s3FinList.foldr (fun y acc2 =>
          M.add (M.smul (a (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero)) acc) M.zero := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ihx =>
          simp only [List.foldr]
          rw [ihx, foldr_add_hom (M₁ := M) (M₂ := M) (M.smul c) (vs_smul_zero M c) (M.smul_add c)]
          congr 1
          have hinner : ∀ l2 : List (Fin 6),
              l2.foldr (fun y acc2 =>
                M.add (M.smul (ratStarField.mul c (a (s3Mul x y))) (B.fn (s3Basis x) (s3Basis y))) acc2) M.zero =
              l2.foldr (fun y acc2 =>
                M.add (M.smul c (M.smul (a (s3Mul x y)) (B.fn (s3Basis x) (s3Basis y)))) acc2) M.zero := by
            intro l2
            induction l2 with
            | nil => rfl
            | cons y ys _ => simp only [List.foldr, M.mul_smul]
          exact hinner s3FinList
    exact houter s3FinList
  delta_mul := fun a b M B => by
    refine (s3_eval2_delta M B (s3StarAlg.mul a b)).trans ?_
    unfold tMul s3Delta
    rw [eval2_flatMap, foldr_add_map M]
    have houter : ∀ l : List (Fin 6),
        l.foldr (fun x acc => M.add (s3Sum (M := M) (fun y =>
          M.smul (ratStarField.mul (a (s3Mul x y)) (b (s3Mul x y))) (B.fn (s3Basis x) (s3Basis y)))) acc) M.zero =
        l.foldr (fun x acc => M.add (eval2 B ((s3FinList.map (fun g =>
          ((s3Basis g : s3VecSpace.V), (fun k => b (s3Mul g k) : s3VecSpace.V)))).map (fun q =>
          (s3StarAlg.mul (s3Basis x) q.1, s3StarAlg.mul (fun k => a (s3Mul x k)) q.2)))) acc) M.zero := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ihx =>
          simp only [List.foldr]
          rw [ihx, eval2_eq_foldr, foldr_add_map M, foldr_add_map M]
          congr 1
          have hdiag : s3FinList.foldr (fun x' acc =>
              M.add (B.fn (s3StarAlg.mul (s3Basis x) (s3Basis x'))
                (s3StarAlg.mul (fun k => a (s3Mul x k)) (fun k => b (s3Mul x' k)))) acc) M.zero =
              B.fn (s3Basis x) (fun k => ratStarField.mul (a (s3Mul x k)) (b (s3Mul x k))) := by
            have hbasis_mul : ∀ x', s3StarAlg.mul (s3Basis x) (s3Basis x') =
                s3VecSpace.smul (s3Basis x x') (s3Basis x') := fun x' => by
              funext k
              change ratStarField.mul (s3Basis x k) (s3Basis x' k) = ratStarField.mul (s3Basis x x') (s3Basis x' k)
              simp only [s3Basis]
              by_cases h1 : k = x'
              · subst h1
                by_cases h2 : k = x
                · subst h2; rfl
                · rw [if_neg h2, if_pos rfl]
              · rw [if_neg h1, sf_mul_zero, sf_mul_zero]
            have hrew : ∀ l2 : List (Fin 6),
                l2.foldr (fun x' acc =>
                  M.add (B.fn (s3StarAlg.mul (s3Basis x) (s3Basis x'))
                    (s3StarAlg.mul (fun k => a (s3Mul x k)) (fun k => b (s3Mul x' k)))) acc) M.zero =
                l2.foldr (fun x' acc => M.add (M.smul (s3Basis x x')
                  (B.fn (s3Basis x') (fun k => ratStarField.mul (a (s3Mul x k)) (b (s3Mul x' k))))) acc) M.zero := by
              intro l2
              induction l2 with
              | nil => rfl
              | cons x' xs' ihx' =>
                  dsimp only [List.foldr]
                  rw [ihx']
                  exact congrArg (fun u => M.add u _)
                    ((congrArg (fun u => B.fn u _) (hbasis_mul x')).trans (B.map_smul_left _ _ _))
            exact (hrew s3FinList).trans (s3_sum_delta (M := M) x
              (fun x' => B.fn (s3Basis x') (fun k => ratStarField.mul (a (s3Mul x k)) (b (s3Mul x' k)))))
          rw [hdiag, s3_bilin_eval M B (s3Basis x) (fun k => ratStarField.mul (a (s3Mul x k)) (b (s3Mul x k)))]
          have hpull : ∀ l2 : List (Fin 6),
              l2.foldr (fun x' acc => M.add (s3Sum (M := M) (fun y =>
                M.smul (ratStarField.mul (s3Basis x x') (ratStarField.mul (a (s3Mul x y)) (b (s3Mul x y))))
                  (B.fn (s3Basis x') (s3Basis y)))) acc) M.zero =
              l2.foldr (fun x' acc => M.add (M.smul (s3Basis x x') (s3Sum (M := M) (fun y =>
                M.smul (ratStarField.mul (a (s3Mul x y)) (b (s3Mul x y))) (B.fn (s3Basis x') (s3Basis y))))) acc) M.zero := by
            intro l2
            induction l2 with
            | nil => rfl
            | cons x' xs' ihx' =>
                simp only [List.foldr]
                rw [ihx']
                congr 1
                unfold s3Sum
                rw [foldr_add_hom (M₁ := M) (M₂ := M) (M.smul (s3Basis x x'))
                      (vs_smul_zero M _) (M.smul_add _)]
                have hin : ∀ l3 : List (Fin 6),
                    l3.foldr (fun y acc3 =>
                      M.add (M.smul (ratStarField.mul (s3Basis x x') (ratStarField.mul (a (s3Mul x y)) (b (s3Mul x y))))
                        (B.fn (s3Basis x') (s3Basis y))) acc3) M.zero =
                    l3.foldr (fun y acc3 =>
                      M.add (M.smul (s3Basis x x') (M.smul (ratStarField.mul (a (s3Mul x y)) (b (s3Mul x y)))
                        (B.fn (s3Basis x') (s3Basis y)))) acc3) M.zero := by
                  intro l3
                  induction l3 with
                  | nil => rfl
                  | cons y ys _ => simp only [List.foldr, M.mul_smul]
                exact hin s3FinList
          exact ((hpull s3FinList).trans (s3_sum_delta (M := M) x (fun x' => s3Sum (M := M) (fun y =>
            M.smul (ratStarField.mul (a (s3Mul x y)) (b (s3Mul x y))) (B.fn (s3Basis x') (s3Basis y)))))).symm
    exact houter s3FinList
  delta_star := fun a M B => by
    unfold tStar s3Delta
    simp only [s3StarAlg, id, List.map_map]
    rfl
  eps_one := rfl
  eps_add := fun _ _ => rfl
  eps_smul := fun _ _ => rfl
  eps_mul := fun _ _ => rfl
  eps_star := fun _ => rfl
  counit_left := fun f => by
    have hgo : ∀ (g0 : Fin 6 → ratStarField.K),
        (s3Delta g0).foldr (fun p acc => s3VecSpace.add (s3VecSpace.smul (p.1 ⟨0, by decide⟩) p.2) acc) s3VecSpace.zero = g0 := by
      intro g0
      unfold s3Delta
      rw [foldr_add_map s3VecSpace]
      have h0 : s3FinList.foldr (fun g acc =>
          s3VecSpace.add (s3VecSpace.smul (s3Basis g ⟨0, by decide⟩) (fun k => g0 (s3Mul g k))) acc)
          s3VecSpace.zero =
          s3Sum (M := s3VecSpace) (fun g => s3VecSpace.smul (s3Basis ⟨0, by decide⟩ g) (fun k => g0 (s3Mul g k))) := by
        unfold s3Sum
        induction s3FinList with
        | nil => rfl
        | cons g gs ih =>
            simp only [List.foldr]
            have hsym : s3Basis g ⟨0, by decide⟩ = s3Basis ⟨0, by decide⟩ g := by
              unfold s3Basis; by_cases h : (⟨0, by decide⟩ : Fin 6) = g
              · rw [if_pos h, if_pos h.symm]
              · rw [if_neg h, if_neg (Ne.symm h)]
            rw [hsym, ih]
      exact h0.trans ((s3_sum_delta (M := s3VecSpace) ⟨0, by decide⟩ (fun g => (fun k => g0 (s3Mul g k) : s3VecSpace.V))).trans
        (funext fun k => congrArg g0 (s3_one_mul k)))
    exact hgo f
  counit_right := fun f => by
    have hgo : ∀ (g0 : Fin 6 → ratStarField.K),
        (s3Delta g0).foldr (fun p acc => s3VecSpace.add (s3VecSpace.smul (p.2 ⟨0, by decide⟩) p.1) acc) s3VecSpace.zero = g0 := by
      intro g0
      unfold s3Delta
      rw [foldr_add_map s3VecSpace]
      have hrew : s3FinList.foldr (fun g acc =>
          s3VecSpace.add (s3VecSpace.smul (g0 (s3Mul g ⟨0, by decide⟩)) (s3Basis g)) acc) s3VecSpace.zero =
          s3Sum (M := s3VecSpace) (fun g => s3VecSpace.smul (g0 g) (s3Basis g)) := by
        unfold s3Sum
        induction s3FinList with
        | nil => rfl
        | cons g gs _ => simp only [List.foldr, s3_mul_one]
      rw [hrew, ← s3_expand]
    exact hgo f
  S_one := rfl
  S_add := fun _ _ => rfl
  S_smul := fun _ _ => rfl
  S_mul := fun _ _ => funext fun x => ratStarField.mul_comm _ _
  S_star_inv := fun f => funext fun x => by simp only [id, s3_inv_inv]
  delta_S := fun f M B => by
    have hgo : ∀ (g0 : Fin 6 → ratStarField.K),
        eval2 B (s3Delta (fun g => g0 (s3Inv g))) =
        eval2 B ((s3Delta g0).map (fun p => ((fun g => p.2 (s3Inv g)), (fun g => p.1 (s3Inv g))))) := by
      intro g0
      refine (s3_eval2_delta M B (fun g => g0 (s3Inv g))).trans ?_
      rw [eval2_eq_foldr, foldr_add_map M]
      unfold s3Delta
      rw [foldr_add_map M]
      have hR_pt : ∀ g : Fin 6,
          B.fn (fun k => g0 (s3Mul g (s3Inv k))) (fun k => s3Basis g (s3Inv k)) =
          s3Sum (M := M) (fun x => M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis (s3Inv g)))) := by
        intro g
        rw [s3_bilin_eval M B (fun k => g0 (s3Mul g (s3Inv k))) (fun k => s3Basis g (s3Inv k))]
        have hinner : ∀ l : List (Fin 6),
            l.foldr (fun x acc => M.add (s3Sum (M := M) (fun y =>
              M.smul (ratStarField.mul (g0 (s3Mul g (s3Inv x))) (s3Basis g (s3Inv y)))
                (B.fn (s3Basis x) (s3Basis y)))) acc) M.zero =
            l.foldr (fun x acc => M.add
              (M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis (s3Inv g)))) acc) M.zero := by
          intro l
          induction l with
          | nil => rfl
          | cons x xs ihx =>
              simp only [List.foldr]
              rw [ihx]
              congr 1
              have hinvb : ∀ y, s3Basis g (s3Inv y) = s3Basis (s3Inv g) y := fun y => by
                unfold s3Basis
                by_cases h : s3Inv y = g
                · have h' : y = s3Inv g := by rw [← h, s3_inv_inv]
                  rw [if_pos h, if_pos h']
                · have h' : y ≠ s3Inv g := fun heq => h (by rw [heq, s3_inv_inv])
                  rw [if_neg h, if_neg h']
              have hrew : ∀ l2 : List (Fin 6),
                  l2.foldr (fun y acc =>
                    M.add (M.smul (ratStarField.mul (g0 (s3Mul g (s3Inv x))) (s3Basis g (s3Inv y)))
                      (B.fn (s3Basis x) (s3Basis y))) acc) M.zero =
                  l2.foldr (fun y acc =>
                    M.add (M.smul (s3Basis (s3Inv g) y)
                      (M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis y)))) acc) M.zero := by
                intro l2
                induction l2 with
                | nil => rfl
                | cons y ys ihy =>
                    simp only [List.foldr]
                    rw [hinvb y, ratStarField.mul_comm (g0 _), M.mul_smul, ihy]
              exact (hrew s3FinList).trans (s3_sum_delta (M := M) (s3Inv g)
                (fun y => M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis y))))
        exact hinner s3FinList
      have hR : ∀ l : List (Fin 6),
          l.foldr (fun g acc =>
            M.add (B.fn (fun k => g0 (s3Mul g (s3Inv k))) (fun k => s3Basis g (s3Inv k))) acc) M.zero =
          l.foldr (fun g acc => M.add (s3Sum (M := M) (fun x =>
            M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis (s3Inv g))))) acc) M.zero := by
        intro l
        induction l with
        | nil => rfl
        | cons g gs ihg => simp only [List.foldr]; rw [hR_pt g, ihg]
      rw [hR s3FinList]
      change s3Sum (M := M) (fun x => s3Sum (M := M) (fun y =>
          M.smul (g0 (s3Inv (s3Mul x y))) (B.fn (s3Basis x) (s3Basis y)))) =
        s3Sum (M := M) (fun g => s3Sum (M := M) (fun x =>
          M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis (s3Inv g)))))
      symm
      refine (foldr_add_swap M
        (fun g x => M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis (s3Inv g))))
        s3FinList s3FinList).trans ?_
      have houter : ∀ l : List (Fin 6),
          l.foldr (fun x acc => M.add (s3Sum (M := M) (fun g =>
            M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis (s3Inv g))))) acc) M.zero =
          l.foldr (fun x acc => M.add (s3Sum (M := M) (fun y =>
            M.smul (g0 (s3Inv (s3Mul x y))) (B.fn (s3Basis x) (s3Basis y)))) acc) M.zero := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ihx =>
            simp only [List.foldr]
            rw [ihx]
            congr 1
            have hsub := s3_sum_inv (M := M) (fun y => M.smul (g0 (s3Inv (s3Mul x y))) (B.fn (s3Basis x) (s3Basis y)))
            have hinv_eq : ∀ g : Fin 6, s3Mul g (s3Inv x) = s3Inv (s3Mul x (s3Inv g)) := fun g => by
              rw [s3_inv_mul_rev, s3_inv_inv]
            have hfn : (fun g => M.smul (g0 (s3Mul g (s3Inv x))) (B.fn (s3Basis x) (s3Basis (s3Inv g)))) =
                (fun g => M.smul (g0 (s3Inv (s3Mul x (s3Inv g)))) (B.fn (s3Basis x) (s3Basis (s3Inv g)))) := by
              funext g; rw [hinv_eq g]
            exact (congrArg (s3Sum (M := M)) hfn).trans hsub
      exact houter s3FinList
    exact hgo f
  antipode_left := fun f => by
    have hgo : ∀ (g0 : Fin 6 → ratStarField.K),
        (s3Delta g0).foldr (fun p acc =>
          s3VecSpace.add (s3StarAlg.mul (fun k => p.1 (s3Inv k)) p.2) acc) s3VecSpace.zero =
        s3VecSpace.smul (g0 ⟨0, by decide⟩) s3StarAlg.one := by
      intro g0
      refine (foldr_add_map s3VecSpace
        (fun g => ((s3Basis g : s3VecSpace.V), (fun k => g0 (s3Mul g k) : s3VecSpace.V)))
        (fun p => s3StarAlg.mul (fun k => p.1 (s3Inv k)) p.2) s3FinList).trans ?_
      funext x
      have hpt : ∀ l : List (Fin 6),
          (l.foldr (fun g acc =>
            s3VecSpace.add (s3StarAlg.mul (fun k => s3Basis g (s3Inv k)) (fun k => g0 (s3Mul g k))) acc)
            s3VecSpace.zero) x =
          l.foldr (fun g acc =>
            ratStarField.add (ratStarField.mul (s3Basis (s3Inv x) g) (g0 (s3Mul g x))) acc) ratStarField.zero := by
        intro l
        induction l with
        | nil => rfl
        | cons g gs ih =>
            dsimp only [List.foldr]
            change ratStarField.add (ratStarField.mul (s3Basis g (s3Inv x)) (g0 (s3Mul g x)))
              ((gs.foldr (fun g acc =>
                s3VecSpace.add (s3StarAlg.mul (fun k => s3Basis g (s3Inv k)) (fun k => g0 (s3Mul g k))) acc)
                s3VecSpace.zero) x) = _
            rw [ih]
            have hsym : s3Basis g (s3Inv x) = s3Basis (s3Inv x) g := by
              unfold s3Basis; by_cases h : s3Inv x = g
              · rw [if_pos h, if_pos h.symm]
              · rw [if_neg h, if_neg (Ne.symm h)]
            exact congrArg (fun u => ratStarField.add (ratStarField.mul u (g0 (s3Mul g x))) _) hsym
      rw [hpt s3FinList]
      change s3Sum (M := scalarVecSpace ratStarField)
          (fun g => (scalarVecSpace ratStarField).smul (s3Basis (s3Inv x) g) (g0 (s3Mul g x))) =
        ratStarField.mul (g0 ⟨0, by decide⟩) ratStarField.one
      exact (s3_sum_delta (M := scalarVecSpace ratStarField) (s3Inv x) (fun g => g0 (s3Mul g x))).trans
        ((congrArg g0 (s3_inv_mul x)).trans (sf_mul_one ratStarField _).symm)
    exact hgo f
  antipode_right := fun f => by
    have hgo : ∀ (g0 : Fin 6 → ratStarField.K),
        (s3Delta g0).foldr (fun p acc =>
          s3VecSpace.add (s3StarAlg.mul p.1 (fun k => p.2 (s3Inv k))) acc) s3VecSpace.zero =
        s3VecSpace.smul (g0 ⟨0, by decide⟩) s3StarAlg.one := by
      intro g0
      refine (foldr_add_map s3VecSpace
        (fun g => ((s3Basis g : s3VecSpace.V), (fun k => g0 (s3Mul g k) : s3VecSpace.V)))
        (fun p => s3StarAlg.mul p.1 (fun k => p.2 (s3Inv k))) s3FinList).trans ?_
      funext x
      have hpt : ∀ l : List (Fin 6),
          (l.foldr (fun g acc =>
            s3VecSpace.add (s3StarAlg.mul (s3Basis g) (fun k => g0 (s3Mul g (s3Inv k)))) acc)
            s3VecSpace.zero) x =
          l.foldr (fun g acc =>
            ratStarField.add (ratStarField.mul (s3Basis x g) (g0 (s3Mul g (s3Inv x)))) acc) ratStarField.zero := by
        intro l
        induction l with
        | nil => rfl
        | cons g gs ih =>
            dsimp only [List.foldr]
            change ratStarField.add (ratStarField.mul (s3Basis g x) (g0 (s3Mul g (s3Inv x))))
              ((gs.foldr (fun g acc =>
                s3VecSpace.add (s3StarAlg.mul (s3Basis g) (fun k => g0 (s3Mul g (s3Inv k)))) acc)
                s3VecSpace.zero) x) = _
            rw [ih]
            have hsym : s3Basis g x = s3Basis x g := by
              unfold s3Basis; by_cases h : x = g
              · rw [if_pos h, if_pos h.symm]
              · rw [if_neg h, if_neg (Ne.symm h)]
            exact congrArg (fun u => ratStarField.add (ratStarField.mul u (g0 (s3Mul g (s3Inv x)))) _) hsym
      rw [hpt s3FinList]
      change s3Sum (M := scalarVecSpace ratStarField)
          (fun g => (scalarVecSpace ratStarField).smul (s3Basis x g) (g0 (s3Mul g (s3Inv x)))) =
        ratStarField.mul (g0 ⟨0, by decide⟩) ratStarField.one
      exact (s3_sum_delta (M := scalarVecSpace ratStarField) x (fun g => g0 (s3Mul g (s3Inv x)))).trans
        ((congrArg g0 (s3_mul_inv x)).trans (sf_mul_one ratStarField _).symm)
    exact hgo f
  h_zero := by
    have h0 : ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) (fun _ => ratStarField.zero)) =
        ratStarField.zero := by
      simp only [s3Sum, s3FinList, List.foldr, scalarVecSpace, ratStarField.zero_add]
      exact sf_mul_zero ratStarField qSixth
    exact h0
  h_one := by
    have h1 : ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) (fun _ => ratStarField.one)) =
        ratStarField.one := by
      simp only [s3Sum, s3FinList, List.foldr, scalarVecSpace, sf_add_zero]
      exact qSixth_mul_six
    exact h1
  h_add := fun a b => by
    have hsum : ∀ (f g : Fin 6 → ratStarField.K),
        s3Sum (M := scalarVecSpace ratStarField) (fun x => ratStarField.add (f x) (g x)) =
        ratStarField.add (s3Sum (M := scalarVecSpace ratStarField) f)
                         (s3Sum (M := scalarVecSpace ratStarField) g) := by
      intro f g
      unfold s3Sum
      induction s3FinList with
      | nil => symm; exact ratStarField.zero_add ratStarField.zero
      | cons x xs ih =>
          dsimp only [List.foldr]
          rw [ih]
          exact (ratStarField.add_assoc (f x) (g x) _).trans
            ((congrArg (ratStarField.add (f x)) (vs_add_left_comm (scalarVecSpace ratStarField) (g x) _ _)).trans
              (ratStarField.add_assoc (f x) _ _).symm)
    have hstep : ∀ (f g : Fin 6 → ratStarField.K),
        ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) (fun x => ratStarField.add (f x) (g x))) =
        ratStarField.add (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) f))
                         (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) g)) := by
      intro f g
      exact (congrArg (ratStarField.mul qSixth) (hsum f g)).trans (ratStarField.left_distrib qSixth _ _)
    exact hstep a b
  h_smul := fun c a => by
    have hsum : ∀ (k : ratStarField.K) (f : Fin 6 → ratStarField.K),
        s3Sum (M := scalarVecSpace ratStarField) (fun x => ratStarField.mul k (f x)) =
        ratStarField.mul k (s3Sum (M := scalarVecSpace ratStarField) f) := by
      intro k f
      unfold s3Sum
      exact (foldr_add_hom (M₁ := scalarVecSpace ratStarField) (M₂ := scalarVecSpace ratStarField)
            (ratStarField.mul k) (sf_mul_zero ratStarField k) (ratStarField.left_distrib k) f s3FinList).symm
    have hstep : ∀ (k : ratStarField.K) (f : Fin 6 → ratStarField.K),
        ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) (fun x => ratStarField.mul k (f x))) =
        ratStarField.mul k (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) f)) := by
      intro k f
      exact (congrArg (ratStarField.mul qSixth) (hsum k f)).trans
        ((ratStarField.mul_assoc qSixth k _).symm.trans
          ((congrArg (fun u => ratStarField.mul u _) (ratStarField.mul_comm qSixth k)).trans
            (ratStarField.mul_assoc k qSixth _)))
    exact hstep c a
  h_star := fun _ => rfl
  h_left_inv := fun f => by
    have hli : ∀ (g0 : Fin 6 → ratStarField.K),
        (s3Delta g0).foldr (fun p acc => s3VecSpace.add
          (s3VecSpace.smul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) p.2)) p.1) acc)
          s3VecSpace.zero =
        s3VecSpace.smul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) g0)) s3StarAlg.one := by
      intro g0
      unfold s3Delta
      rw [foldr_add_map s3VecSpace]
      funext x
      have hpt : ∀ l : List (Fin 6),
          (l.foldr (fun g acc =>
            s3VecSpace.add (s3VecSpace.smul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField)
              (fun k => g0 (s3Mul g k)))) (s3Basis g)) acc) s3VecSpace.zero) x =
          l.foldr (fun g acc =>
            ratStarField.add (ratStarField.mul (s3Basis x g)
              (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) g0))) acc) ratStarField.zero := by
        intro l
        induction l with
        | nil => rfl
        | cons g gs ih =>
            dsimp only [List.foldr]
            change ratStarField.add (ratStarField.mul (ratStarField.mul qSixth
                (s3Sum (M := scalarVecSpace ratStarField) (fun k => g0 (s3Mul g k)))) (s3Basis g x))
              ((gs.foldr (fun g acc =>
                s3VecSpace.add (s3VecSpace.smul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField)
                  (fun k => g0 (s3Mul g k)))) (s3Basis g)) acc) s3VecSpace.zero) x) = _
            rw [ih]
            have hlm : s3Sum (M := scalarVecSpace ratStarField) (fun k => g0 (s3Mul g k)) =
                s3Sum (M := scalarVecSpace ratStarField) g0 :=
              s3_sum_left_mul (M := scalarVecSpace ratStarField) g g0
            have hsym : s3Basis g x = s3Basis x g := by
              unfold s3Basis; by_cases h : x = g
              · rw [if_pos h, if_pos h.symm]
              · rw [if_neg h, if_neg (Ne.symm h)]
            exact congrArg (fun u => ratStarField.add u _)
              ((congrArg (fun s => ratStarField.mul (ratStarField.mul qSixth s) (s3Basis g x)) hlm).trans
                ((congrArg (fun b => ratStarField.mul (ratStarField.mul qSixth _) b) hsym).trans
                  (ratStarField.mul_comm _ (s3Basis x g))))
      rw [hpt s3FinList]
      exact (s3_sum_delta (M := scalarVecSpace ratStarField) x (fun _ => ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) g0))).trans (sf_mul_one ratStarField _).symm
    exact hli f
  h_right_inv := fun f => by
    have hri : ∀ (g0 : Fin 6 → ratStarField.K),
        (s3Delta g0).foldr (fun p acc => s3VecSpace.add
          (s3VecSpace.smul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) p.1)) p.2) acc)
          s3VecSpace.zero =
        s3VecSpace.smul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) g0)) s3StarAlg.one := by
      intro g0
      unfold s3Delta
      rw [foldr_add_map s3VecSpace]
      funext x
      have hbasis_sum : ∀ g : Fin 6, s3Sum (M := scalarVecSpace ratStarField) (s3Basis g) = ratStarField.one := by
        intro g
        have h := s3_sum_delta (M := scalarVecSpace ratStarField) g (fun _ => ratStarField.one)
        have heq : (fun k => (scalarVecSpace ratStarField).smul (s3Basis g k) ratStarField.one) = s3Basis g := by
          funext k; exact sf_mul_one ratStarField (s3Basis g k)
        exact (congrArg (s3Sum (M := scalarVecSpace ratStarField)) heq.symm).trans h
      have hpt : ∀ l : List (Fin 6),
          (l.foldr (fun g acc =>
            s3VecSpace.add (s3VecSpace.smul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField)
              (s3Basis g))) (fun k => g0 (s3Mul g k))) acc) s3VecSpace.zero) x =
          ratStarField.mul qSixth (l.foldr (fun g acc => ratStarField.add (g0 (s3Mul g x)) acc) ratStarField.zero) := by
        intro l
        induction l with
        | nil => exact (sf_mul_zero ratStarField qSixth).symm
        | cons g gs ih =>
            dsimp only [List.foldr]
            change ratStarField.add (ratStarField.mul (ratStarField.mul qSixth
                (s3Sum (M := scalarVecSpace ratStarField) (s3Basis g))) (g0 (s3Mul g x)))
              ((gs.foldr (fun g acc =>
                s3VecSpace.add (s3VecSpace.smul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField)
                  (s3Basis g))) (fun k => g0 (s3Mul g k))) acc) s3VecSpace.zero) x) = _
            rw [ih]
            have h1 : ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) (s3Basis g)) = qSixth :=
              (congrArg (ratStarField.mul qSixth) (hbasis_sum g)).trans (sf_mul_one ratStarField qSixth)
            exact (congrArg (fun u => ratStarField.add (ratStarField.mul u (g0 (s3Mul g x))) _) h1).trans
              (ratStarField.left_distrib qSixth (g0 (s3Mul g x)) _).symm
      rw [hpt s3FinList]
      change ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) (fun g => g0 (s3Mul g x))) = _
      rw [s3_sum_right_mul (M := scalarVecSpace ratStarField) x g0]
      show ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) g0) =
           ratStarField.mul (ratStarField.mul qSixth (s3Sum (M := scalarVecSpace ratStarField) g0)) ratStarField.one
      exact (sf_mul_one ratStarField _).symm
    exact hri f
  h_faithful := fun f hf => by
    funext x
    have hx : ratStarField.mul qSixth
        (s3Sum (M := scalarVecSpace ratStarField) (fun k => ratStarField.mul (s3Basis x k) (f k))) =
        ratStarField.zero := hf (s3Basis x)
    have hsum : s3Sum (M := scalarVecSpace ratStarField) (fun k => ratStarField.mul (s3Basis x k) (f k)) = f x :=
      s3_sum_delta (M := scalarVecSpace ratStarField) x f
    rw [hsum] at hx
    exact qSixth_mul_eq_zero (f x) hx
private theorem s3HopfAlg_S_ne_id : ∃ a : s3HopfAlg.V, s3HopfAlg.S a ≠ a := by
  refine ⟨s3Basis ⟨4, by decide⟩, ?_⟩
  intro heq
  have h5 := congrFun heq ⟨5, by decide⟩
  change s3Basis ⟨4, by decide⟩ (s3Inv ⟨5, by decide⟩) = s3Basis ⟨4, by decide⟩ ⟨5, by decide⟩ at h5
  have hL : s3Basis ⟨4, by decide⟩ (s3Inv ⟨5, by decide⟩) = qOne := rfl
  have hR : s3Basis ⟨4, by decide⟩ ⟨5, by decide⟩ = qZero := rfl
  rw [hL, hR] at h5
  exact ((ratOrderedField.lt_iff qZero qOne).mp ratOrderedField.zero_lt_one).2 h5.symm

/-! ### Complete 1-dimensional CQGFramework witness over ℚ -/

private theorem q_matCoeff_ext (T U : ratStarField.K)
    (h : ratStarField.mul ratStarField.one (ratStarField.mul T ratStarField.one) =
         ratStarField.mul ratStarField.one (ratStarField.mul U ratStarField.one)) : T = U := by
  rw [ratStarField.one_mul, sf_mul_one, ratStarField.one_mul, sf_mul_one] at h
  exact h

private theorem q_matCoeff_zero (a b : ratStarField.K) :
    ratStarField.mul a (ratStarField.mul ratStarField.zero b) = ratStarField.zero := by
  rw [sf_zero_mul, sf_mul_zero]

private theorem q_matCoeff_add (T U a b : ratStarField.K) :
    ratStarField.mul a (ratStarField.mul (ratStarField.add T U) b) =
    ratStarField.add (ratStarField.mul a (ratStarField.mul T b))
                     (ratStarField.mul a (ratStarField.mul U b)) := by
  rw [sf_right_distrib, ratStarField.left_distrib]

private theorem q_matCoeff_smul (c T a b : ratStarField.K) :
    ratStarField.mul a (ratStarField.mul (ratStarField.mul c T) b) =
    ratStarField.mul c (ratStarField.mul a (ratStarField.mul T b)) := by
  rw [ratStarField.mul_assoc c T b, ← ratStarField.mul_assoc a c,
      ratStarField.mul_comm a c, ratStarField.mul_assoc]

private theorem q_matCoeff_star (T a b : ratStarField.K) :
    ratStarField.mul a (ratStarField.mul T b) = ratStarField.mul b (ratStarField.mul T a) := by
  rw [ratStarField.mul_comm T b, ← ratStarField.mul_assoc a b T,
      ratStarField.mul_comm a b, ratStarField.mul_assoc b a T, ratStarField.mul_comm a T]

private theorem q_matCoeff_mul (T U a b u_b : ratStarField.K)
    (h1 : ratStarField.mul ratStarField.one (ratStarField.mul U b) =
          ratStarField.mul ratStarField.one u_b) :
    ratStarField.mul a (ratStarField.mul (ratStarField.mul T U) b) =
    ratStarField.mul a (ratStarField.mul T u_b) := by
  rw [ratStarField.one_mul, ratStarField.one_mul] at h1
  rw [ratStarField.mul_assoc T U b, h1]

private theorem q_sliceVec_spec (x y a b : ratStarField.K) :
    ratStarField.mul a (ratStarField.mul (ratStarField.mul x y) b) =
    ratStarField.add (ratStarField.add
      (ratStarField.mul (ratStarField.mul a b)
        (ratStarField.mul (ratStarField.mul ratStarField.one x) y))
      ratStarField.zero) ratStarField.zero := by
  rw [sf_add_zero, sf_add_zero, ratStarField.one_mul,
      ratStarField.mul_comm (ratStarField.mul x y) b,
      ← ratStarField.mul_assoc a b (ratStarField.mul x y)]

private theorem q_self_span (T : ratStarField.K) :
    T = ratStarField.add (ratStarField.mul T (ratStarField.mul ratStarField.one ratStarField.one))
                         ratStarField.zero := by
  rw [ratStarField.one_mul, sf_mul_one, sf_add_zero]

private def c1StarAlg : StarAlg ratStarField where
  toVecSpace := scalarVecSpace ratStarField
  one := ratStarField.one
  mul := ratStarField.mul
  star := id
  mul_assoc := ratStarField.mul_assoc
  one_mul := ratStarField.one_mul
  mul_one := sf_mul_one ratStarField
  left_distrib := ratStarField.left_distrib
  right_distrib := sf_right_distrib ratStarField
  smul_mul := ratStarField.mul_assoc
  mul_smul_right := fun c a b => q_mul_smul_right c a b
  star_star := fun _ => rfl
  star_one := rfl
  star_add := fun _ _ => rfl
  star_smul := fun _ _ => rfl
  star_mul := fun a b => ratStarField.mul_comm a b

private def c1HopfAlg : HopfStarHaarAlg ratStarField where
  toStarAlg := c1StarAlg
  delta := fun a => [(a, c1StarAlg.one)]
  eps := id
  S := id
  h := id
  coassoc := fun _ _ _ => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
               eval3, vs_add_zero]
  delta_one := fun _ _ => rfl
  delta_zero := fun M B => by
    simp only [eval2, vs_add_zero]
    rw [← vs_zero_smul c1StarAlg.toVecSpace c1StarAlg.zero, B.map_smul_left, vs_zero_smul]
  delta_add := fun a b _ B => by
    simp only [eval2, List.cons_append, List.nil_append, vs_add_zero]
    exact B.map_add_left a b c1StarAlg.one
  delta_smul := fun _ _ _ _ => rfl
  delta_mul := fun a b _ B => by
    unfold tMul
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
               eval2, vs_add_zero, c1StarAlg.one_mul]
  delta_star := fun _ _ _ => rfl
  eps_one := rfl
  eps_add := fun _ _ => rfl
  eps_smul := fun _ _ => rfl
  eps_mul := fun _ _ => rfl
  eps_star := fun _ => rfl
  counit_left := fun a => by
    simp only [List.foldr, vs_add_zero c1StarAlg.toVecSpace]
    exact sf_mul_one ratStarField a
  counit_right := fun a => by
    simp only [List.foldr, vs_add_zero c1StarAlg.toVecSpace]
    exact ratStarField.one_mul a
  S_one := rfl
  S_add := fun _ _ => rfl
  S_smul := fun _ _ => rfl
  S_mul := fun a b => ratStarField.mul_comm a b
  S_star_inv := fun _ => rfl
  delta_S := fun a M B => by
    simp only [List.map_cons, List.map_nil, eval2, vs_add_zero, id]
    have ha : a = c1StarAlg.smul a c1StarAlg.one := (sf_mul_one ratStarField a).symm
    calc B.fn a c1StarAlg.one = B.fn (c1StarAlg.smul a c1StarAlg.one) c1StarAlg.one :=
            congrArg (fun x => B.fn x c1StarAlg.one) ha
      _ = M.smul a (B.fn c1StarAlg.one c1StarAlg.one) := B.map_smul_left a c1StarAlg.one c1StarAlg.one
      _ = B.fn c1StarAlg.one (c1StarAlg.smul a c1StarAlg.one) :=
            (B.map_smul_right a c1StarAlg.one c1StarAlg.one).symm
      _ = B.fn c1StarAlg.one a := congrArg (B.fn c1StarAlg.one) ha.symm
  antipode_left := fun _ => by
    simp only [List.foldr, vs_add_zero c1StarAlg.toVecSpace]
    rfl
  antipode_right := fun _ => by
    simp only [List.foldr, vs_add_zero c1StarAlg.toVecSpace]
    rfl
  h_zero := rfl
  h_one := rfl
  h_add := fun _ _ => rfl
  h_smul := fun _ _ => rfl
  h_star := fun _ => rfl
  h_left_inv := fun a => by
    simp only [List.foldr, vs_add_zero c1StarAlg.toVecSpace]
    exact ratStarField.mul_comm ratStarField.one a
  h_right_inv := fun _ => by
    simp only [List.foldr, vs_add_zero c1StarAlg.toVecSpace]
  h_faithful := fun a ha => by
    have h1 := ha c1StarAlg.one
    rw [c1StarAlg.star_one, c1StarAlg.one_mul] at h1
    exact h1
private def c1CStarOpAlg : CStarOpAlg ratStarField where
  toStarAlg := c1StarAlg
  norm := qAbs
  norm_nonneg := ratStarField.abs_nonneg
  norm_zero := rfl
  norm_eq_zero := qAbs_eq_zero
  norm_neg := qAbs_neg
  norm_add_le := qAbs_add_le
  norm_smul_le := fun c T => by
    have h : qAbs (qMul c T) = qMul (qAbs c) (qAbs T) := qAbs_mul c T
    exact h ▸ ratOrderedField.le_refl (qAbs (qMul c T))
  norm_mul_le := fun T U => by
    have h : qAbs (qMul T U) = qMul (qAbs T) (qAbs U) := qAbs_mul T U
    exact h ▸ ratOrderedField.le_refl (qAbs (qMul T U))
  norm_star := fun _ => rfl
  cstar_identity := fun T => qAbs_mul T T

private def c1CQGFramework : CQGFramework ratStarField where
  G := c1HopfAlg
  B := c1CStarOpAlg
  matCoeff := fun T a b => qMul a (qMul T b)
  matCoeff_ext := fun T U h => q_matCoeff_ext T U (h qOne qOne)
  matCoeff_zero := fun a b => q_matCoeff_zero a b
  matCoeff_add := fun T U a b => q_matCoeff_add T U a b
  matCoeff_smul := fun c T a b => q_matCoeff_smul c T a b
  matCoeff_star := fun T a b => q_matCoeff_star T a b
  matCoeff_mul_of_alg := fun T U a b u_b hu => q_matCoeff_mul T U a b u_b (hu qOne)
  sliceVec := fun x y => qMul x y
  sliceVec_spec := fun x y a b => q_sliceVec_spec x y a b
  Ahat := fun _ => True
  Ahat_zero := trivial
  Ahat_add := fun _ _ _ _ => trivial
  Ahat_smul := fun _ _ _ => trivial
  sliceVec_mem_Ahat := fun _ _ => trivial
  Ahat_in_closure := fun T _ ε hε => by
    refine ⟨T, ⟨[(T, qOne, qOne)], q_self_span T⟩, ?_⟩
    rw [vs_add_right_neg c1CStarOpAlg.toVecSpace, c1CStarOpAlg.norm_zero]
    exact of_le_of_lt ratOrderedField hε
end OMA.P_mo_501115

theorem OMA.solution : type_of% @OMA.S_mo_501115.main := by
  refine ⟨fun F M => ?_, ?_⟩
  · exact ⟨
      OMA.P_mo_501115.haar_S_inv M.G,
      OMA.P_mo_501115.strong_invariance M.G,
      OMA.P_mo_501115.W_op_isometry M.G,
      OMA.P_mo_501115.W_op_W_adj M.G,
      OMA.P_mo_501115.W_adj_W_op M.G,
      OMA.P_mo_501115.W_op_adjoint M.G,
      OMA.P_mo_501115.W_pentagon M.G,
      OMA.P_mo_501115.sliceVec_action M,
      OMA.P_mo_501115.sliceVec_star M,
      OMA.P_mo_501115.Ahat0_mul M,
      OMA.P_mo_501115.Ahat0_star M,
      OMA.P_mo_501115.normClosure_Ahat_iff M,
      OMA.P_mo_501115.normClosure_cstar_subalgebra M⟩
  · exact ⟨OMA.P_mo_501115.ratStarField, OMA.P_mo_501115.s3HopfAlg,
      OMA.P_mo_501115.s3HopfAlg_S_ne_id, ⟨OMA.P_mo_501115.c1CQGFramework⟩⟩
