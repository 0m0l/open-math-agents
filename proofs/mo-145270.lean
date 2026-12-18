import OMAStatements.S_mo_145270

namespace OMA.P_mo_145270

open OMA.S_mo_145270

/-! ## Section 1: Commutative Ring, Finite Basis Sums, and Matrix Algebra -/

private theorem r_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_add_left_cancel (R : CommRingData) {a b c : R.Carrier}
    (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply r_add_left_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, r_add_zero]

private theorem r_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_left_comm (R : CommRingData) (a b c : R.Carrier) :
    R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]

private theorem r_add_left_comm (R : CommRingData) (a b c : R.Carrier) :
    R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

private theorem r_mul_four (R : CommRingData) (a b c d : R.Carrier) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  rw [R.mul_assoc, r_mul_left_comm R b c d, ← R.mul_assoc]

private theorem listSum_zero (R : CommRingData) {α : Type} (l : List α)
    (f : α → R.Carrier) (hf : ∀ x ∈ l, f x = R.zero) :
    listSum R l f = R.zero := by
  induction l with
  | nil => simp only [listSum]
  | cons a l ih =>
      simp only [listSum]
      rw [hf a List.mem_cons_self, R.zero_add]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx))

private theorem listSum_congr (R : CommRingData) {α : Type} (l : List α)
    {f g : α → R.Carrier} (h : ∀ x ∈ l, f x = g x) :
    listSum R l f = listSum R l g := by
  induction l with
  | nil => simp only [listSum]
  | cons a l ih =>
      simp only [listSum]
      rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem listSum_add (R : CommRingData) {α : Type} (l : List α)
    (f g : α → R.Carrier) :
    listSum R l (fun x => R.add (f x) (g x)) = R.add (listSum R l f) (listSum R l g) := by
  induction l with
  | nil => simp only [listSum]; exact (R.zero_add R.zero).symm
  | cons a l ih =>
      simp only [listSum]
      rw [ih, R.add_assoc, R.add_assoc, r_add_left_comm R (g a)]

private theorem listSum_append (R : CommRingData) {α : Type} (l1 l2 : List α)
    (f : α → R.Carrier) :
    listSum R (l1 ++ l2) f = R.add (listSum R l1 f) (listSum R l2 f) := by
  induction l1 with
  | nil => simp only [List.nil_append, listSum]; exact (R.zero_add _).symm
  | cons a l1 ih =>
      simp only [List.cons_append, listSum]
      rw [ih, R.add_assoc]

private theorem listSum_map (R : CommRingData) {α β : Type} (l : List α)
    (g : α → β) (f : β → R.Carrier) :
    listSum R (l.map g) f = listSum R l (fun a => f (g a)) := by
  induction l with
  | nil => simp only [List.map, listSum]
  | cons a l ih => simp only [List.map, listSum]; rw [ih]

private theorem listSum_mul_left (R : CommRingData) {α : Type} (l : List α)
    (c : R.Carrier) (f : α → R.Carrier) :
    R.mul c (listSum R l f) = listSum R l (fun x => R.mul c (f x)) := by
  induction l with
  | nil => simp only [listSum]; exact r_mul_zero R c
  | cons a l ih =>
      simp only [listSum]
      rw [R.left_distrib, ih]

private theorem listSum_mul_right (R : CommRingData) {α : Type} (l : List α)
    (f : α → R.Carrier) (c : R.Carrier) :
    R.mul (listSum R l f) c = listSum R l (fun x => R.mul (f x) c) := by
  rw [R.mul_comm, listSum_mul_left]
  exact listSum_congr R l (fun _ _ => R.mul_comm _ _)

private theorem listSum_swap (R : CommRingData) {α β : Type} (l1 : List α) (l2 : List β)
    (f : α → β → R.Carrier) :
    listSum R l1 (fun a => listSum R l2 (fun b => f a b)) =
    listSum R l2 (fun b => listSum R l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
      simp only [listSum]
      exact (listSum_zero R l2 _ (fun _ _ => rfl)).symm
  | cons a l1 ih =>
      simp only [listSum]
      rw [ih, ← listSum_add]

private theorem listSum_prod (R : CommRingData) {α β : Type} (l1 : List α) (l2 : List β)
    (f : α × β → R.Carrier) :
    listSum R (prodList l1 l2) f =
    listSum R l1 (fun a => listSum R l2 (fun b => f (a, b))) := by
  induction l1 with
  | nil => simp only [prodList, listSum]
  | cons a l1 ih =>
      simp only [prodList, listSum]
      rw [listSum_append, listSum_map, ih]

private theorem listSum_ite_eq (R : CommRingData) {α : Type} (dec : DecidableEq α)
    (l : List α) (hnd : l.Nodup) (a : α) (ha : a ∈ l) (f : α → R.Carrier) :
    listSum R l (fun x => @ite _ (x = a) (dec x a) (f x) R.zero) = f a := by
  induction l with
  | nil => exact nomatch ha
  | cons b l ih =>
      rcases List.pairwise_cons.mp hnd with ⟨hbl, hl⟩
      simp only [listSum]
      cases dec b a with
      | isTrue hba =>
          subst hba
          rw [if_pos rfl]
          have hrest : listSum R l (fun x => @ite _ (x = b) (dec x b) (f x) R.zero) = R.zero :=
            listSum_zero R l _ (fun x hx => by
              have hne : x ≠ b := fun h => hbl x hx h.symm
              exact if_neg hne)
          rw [hrest, r_add_zero]
      | isFalse hba =>
          rw [if_neg hba, R.zero_add]
          cases List.mem_cons.mp ha with
          | inl h => exact absurd h.symm hba
          | inr h => exact ih hl h

private theorem bSum_congr (R : CommRingData) (B : FinBasis)
    {f g : B.Carrier → R.Carrier} (h : ∀ x, f x = g x) :
    bSum R B f = bSum R B g :=
  listSum_congr R B.elems (fun x _ => h x)

private theorem bSum_mul_left (R : CommRingData) (B : FinBasis)
    (c : R.Carrier) (f : B.Carrier → R.Carrier) :
    R.mul c (bSum R B f) = bSum R B (fun x => R.mul c (f x)) :=
  listSum_mul_left R B.elems c f

private theorem bSum_mul_right (R : CommRingData) (B : FinBasis)
    (f : B.Carrier → R.Carrier) (c : R.Carrier) :
    R.mul (bSum R B f) c = bSum R B (fun x => R.mul (f x) c) :=
  listSum_mul_right R B.elems f c

private theorem bSum_swap (R : CommRingData) (B1 B2 : FinBasis)
    (f : B1.Carrier → B2.Carrier → R.Carrier) :
    bSum R B1 (fun a => bSum R B2 (fun b => f a b)) =
    bSum R B2 (fun b => bSum R B1 (fun a => f a b)) :=
  listSum_swap R B1.elems B2.elems f

private theorem bSum_prod (R : CommRingData) (B1 B2 : FinBasis)
    (f : (prodBasis B1 B2).Carrier → R.Carrier) :
    bSum R (prodBasis B1 B2) f =
    bSum R B1 (fun a => bSum R B2 (fun b => f (a, b))) :=
  listSum_prod R B1.elems B2.elems f

private theorem delta_symm (R : CommRingData) (B : FinBasis) (x y : B.Carrier) :
    delta R B x y = delta R B y x := by
  dsimp only [delta]
  cases B.dec x y with
  | isTrue h => subst h; rw [if_pos rfl, if_pos rfl]
  | isFalse h =>
      rw [if_neg h]
      cases B.dec y x with
      | isTrue h2 => exact absurd h2.symm h
      | isFalse h2 => rw [if_neg h2]

private theorem delta_prod (R : CommRingData) (B1 B2 : FinBasis)
    (p q : (prodBasis B1 B2).Carrier) :
    delta R (prodBasis B1 B2) p q = R.mul (delta R B1 p.1 q.1) (delta R B2 p.2 q.2) := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  dsimp only [delta, prodBasis]
  cases B1.dec p1 q1 with
  | isTrue h1 =>
      subst h1
      rw [if_pos rfl, R.one_mul]
      cases B2.dec p2 q2 with
      | isTrue h2 => subst h2; rw [if_pos rfl, if_pos rfl]
      | isFalse h2 =>
          rw [if_neg h2]
          have hne : (p1, p2) ≠ (p1, q2) := fun h => h2 (by injection h)
          rw [if_neg hne]
  | isFalse h1 =>
      rw [if_neg h1, r_zero_mul]
      have hne : (p1, p2) ≠ (q1, q2) := fun h => h1 (by injection h)
      rw [if_neg hne]

private theorem bSum_delta_mul_right (R : CommRingData) (B : FinBasis)
    (a : B.Carrier) (f : B.Carrier → R.Carrier) :
    bSum R B (fun x => R.mul (delta R B x a) (f x)) = f a := by
  have h1 : bSum R B (fun x => R.mul (delta R B x a) (f x)) =
      listSum R B.elems (fun x => @ite _ (x = a) (B.dec x a) (f x) R.zero) :=
    bSum_congr R B (fun x => by
      dsimp only [delta]
      cases B.dec x a with
      | isTrue h => rw [if_pos h, if_pos h, R.one_mul]
      | isFalse h => rw [if_neg h, if_neg h, r_zero_mul])
  rw [h1]
  exact listSum_ite_eq R B.dec B.elems B.nodup a (B.mem a) f

private theorem bSum_delta_mul_left (R : CommRingData) (B : FinBasis)
    (a : B.Carrier) (f : B.Carrier → R.Carrier) :
    bSum R B (fun x => R.mul (f x) (delta R B x a)) = f a := by
  rw [bSum_congr R B (fun x => R.mul_comm _ _)]
  exact bSum_delta_mul_right R B a f

private theorem bSum_delta_symm_mul_right (R : CommRingData) (B : FinBasis)
    (a : B.Carrier) (f : B.Carrier → R.Carrier) :
    bSum R B (fun x => R.mul (delta R B a x) (f x)) = f a := by
  rw [bSum_congr R B (fun x => by rw [delta_symm])]
  exact bSum_delta_mul_right R B a f

private theorem bSum_delta_symm_mul_left (R : CommRingData) (B : FinBasis)
    (a : B.Carrier) (f : B.Carrier → R.Carrier) :
    bSum R B (fun x => R.mul (f x) (delta R B a x)) = f a := by
  rw [bSum_congr R B (fun x => by rw [delta_symm])]
  exact bSum_delta_mul_left R B a f

private theorem matMul_assoc (R : CommRingData) {B1 B2 B3 B4 : FinBasis}
    (h : B3.Carrier → B4.Carrier → R.Carrier)
    (g : B2.Carrier → B3.Carrier → R.Carrier)
    (f : B1.Carrier → B2.Carrier → R.Carrier) :
    matMul R h (matMul R g f) = matMul R (matMul R h g) f := by
  funext x w
  dsimp only [matMul]
  calc bSum R B3 (fun z => R.mul (bSum R B2 (fun y => R.mul (f x y) (g y z))) (h z w))
      = bSum R B3 (fun z => bSum R B2 (fun y => R.mul (R.mul (f x y) (g y z)) (h z w))) :=
        bSum_congr R B3 (fun z => bSum_mul_right R B2 _ _)
    _ = bSum R B2 (fun y => bSum R B3 (fun z => R.mul (f x y) (R.mul (g y z) (h z w)))) := by
        rw [bSum_swap]; exact bSum_congr R B2 (fun y => bSum_congr R B3 (fun z => R.mul_assoc _ _ _))
    _ = bSum R B2 (fun y => R.mul (f x y) (bSum R B3 (fun z => R.mul (g y z) (h z w)))) :=
        bSum_congr R B2 (fun y => (bSum_mul_left R B3 _ _).symm)

private theorem matMul_assocMat_right (R : CommRingData) {B1 B2 B3 B4 : FinBasis}
    (f : (prodBasis B1 (prodBasis B2 B3)).Carrier → B4.Carrier → R.Carrier)
    (p : (prodBasis (prodBasis B1 B2) B3).Carrier) (q : B4.Carrier) :
    matMul R f (assocMat R B1 B2 B3) p q = f (p.1.1, (p.1.2, p.2)) q := by
  dsimp only [matMul, assocMat]
  rw [bSum_prod R B1 (prodBasis B2 B3)]
  have h1 : ∀ a, bSum R (prodBasis B2 B3) (fun bc =>
      R.mul (R.mul (R.mul (delta R B1 p.1.1 a) (delta R B2 p.1.2 bc.1)) (delta R B3 p.2 bc.2)) (f (a, bc) q)) =
      R.mul (delta R B1 p.1.1 a) (f (a, (p.1.2, p.2)) q) := by
    intro a
    rw [bSum_prod R B2 B3]
    have h2 : ∀ b, bSum R B3 (fun c =>
        R.mul (R.mul (R.mul (delta R B1 p.1.1 a) (delta R B2 p.1.2 b)) (delta R B3 p.2 c)) (f (a, (b, c)) q)) =
        R.mul (R.mul (delta R B1 p.1.1 a) (delta R B2 p.1.2 b)) (f (a, (b, p.2)) q) := by
      intro b
      rw [bSum_congr R B3 (fun c => R.mul_assoc _ _ _), ← bSum_mul_left]
      rw [bSum_delta_symm_mul_right R B3 p.2 (fun c => f (a, (b, c)) q)]
    rw [bSum_congr R B2 h2]
    rw [bSum_congr R B2 (fun b => R.mul_assoc _ _ _), ← bSum_mul_left]
    rw [bSum_delta_symm_mul_right R B2 p.1.2 (fun b => f (a, (b, p.2)) q)]
  rw [bSum_congr R B1 h1]
  exact bSum_delta_symm_mul_right R B1 p.1.1 (fun a => f (a, (p.1.2, p.2)) q)

private theorem matMul_assocInvMat_right (R : CommRingData) {B1 B2 B3 B4 : FinBasis}
    (f : (prodBasis (prodBasis B1 B2) B3).Carrier → B4.Carrier → R.Carrier)
    (p : (prodBasis B1 (prodBasis B2 B3)).Carrier) (q : B4.Carrier) :
    matMul R f (assocInvMat R B1 B2 B3) p q = f ((p.1, p.2.1), p.2.2) q := by
  dsimp only [matMul, assocInvMat]
  rw [bSum_prod R (prodBasis B1 B2) B3]
  have h1 : ∀ ab, bSum R B3 (fun c =>
      R.mul (R.mul (R.mul (delta R B1 p.1 ab.1) (delta R B2 p.2.1 ab.2)) (delta R B3 p.2.2 c)) (f (ab, c) q)) =
      R.mul (R.mul (delta R B1 p.1 ab.1) (delta R B2 p.2.1 ab.2)) (f (ab, p.2.2) q) := by
    intro ab
    rw [bSum_congr R B3 (fun c => R.mul_assoc _ _ _), ← bSum_mul_left]
    rw [bSum_delta_symm_mul_right R B3 p.2.2 (fun c => f (ab, c) q)]
  rw [bSum_congr R (prodBasis B1 B2) h1, bSum_prod R B1 B2]
  have h2 : ∀ a, bSum R B2 (fun b =>
      R.mul (R.mul (delta R B1 p.1 a) (delta R B2 p.2.1 b)) (f ((a, b), p.2.2) q)) =
      R.mul (delta R B1 p.1 a) (f ((a, p.2.1), p.2.2) q) := by
    intro a
    rw [bSum_congr R B2 (fun b => R.mul_assoc _ _ _), ← bSum_mul_left]
    rw [bSum_delta_symm_mul_right R B2 p.2.1 (fun b => f ((a, b), p.2.2) q)]
  rw [bSum_congr R B1 h2]
  exact bSum_delta_symm_mul_right R B1 p.1 (fun a => f ((a, p.2.1), p.2.2) q)

private theorem matMul_assocMat_left (R : CommRingData) {B0 B1 B2 B3 : FinBasis}
    (f : B0.Carrier → (prodBasis (prodBasis B1 B2) B3).Carrier → R.Carrier)
    (p : B0.Carrier) (q : (prodBasis B1 (prodBasis B2 B3)).Carrier) :
    matMul R (assocMat R B1 B2 B3) f p q = f p ((q.1, q.2.1), q.2.2) := by
  dsimp only [matMul, assocMat]
  rw [bSum_prod R (prodBasis B1 B2) B3]
  have h1 : ∀ ab, bSum R B3 (fun c =>
      R.mul (f p (ab, c)) (R.mul (R.mul (delta R B1 ab.1 q.1) (delta R B2 ab.2 q.2.1)) (delta R B3 c q.2.2))) =
      R.mul (f p (ab, q.2.2)) (R.mul (delta R B1 ab.1 q.1) (delta R B2 ab.2 q.2.1)) := by
    intro ab
    rw [bSum_congr R B3 (fun c => by rw [R.mul_comm (R.mul _ _), ← R.mul_assoc, R.mul_comm (f p (ab, c)), R.mul_assoc])]
    rw [bSum_delta_mul_right R B3 q.2.2 (fun c => R.mul (f p (ab, c)) (R.mul (delta R B1 ab.1 q.1) (delta R B2 ab.2 q.2.1)))]
  rw [bSum_congr R (prodBasis B1 B2) h1, bSum_prod R B1 B2]
  have h2 : ∀ a, bSum R B2 (fun b =>
      R.mul (f p ((a, b), q.2.2)) (R.mul (delta R B1 a q.1) (delta R B2 b q.2.1))) =
      R.mul (f p ((a, q.2.1), q.2.2)) (delta R B1 a q.1) := by
    intro a
    rw [bSum_congr R B2 (fun b => by rw [R.mul_comm (delta R B1 a q.1), ← R.mul_assoc, R.mul_comm _ (delta R B2 b q.2.1), R.mul_assoc])]
    rw [bSum_delta_mul_right R B2 q.2.1 (fun b => R.mul (f p ((a, b), q.2.2)) (delta R B1 a q.1))]
  rw [bSum_congr R B1 h2]
  exact bSum_delta_mul_left R B1 q.1 (fun a => f p ((a, q.2.1), q.2.2))

private theorem matMul_assocInvMat_left (R : CommRingData) {B0 B1 B2 B3 : FinBasis}
    (f : B0.Carrier → (prodBasis B1 (prodBasis B2 B3)).Carrier → R.Carrier)
    (p : B0.Carrier) (q : (prodBasis (prodBasis B1 B2) B3).Carrier) :
    matMul R (assocInvMat R B1 B2 B3) f p q = f p (q.1.1, (q.1.2, q.2)) := by
  dsimp only [matMul, assocInvMat]
  rw [bSum_prod R B1 (prodBasis B2 B3)]
  have h1 : ∀ a, bSum R (prodBasis B2 B3) (fun bc =>
      R.mul (f p (a, bc)) (R.mul (R.mul (delta R B1 a q.1.1) (delta R B2 bc.1 q.1.2)) (delta R B3 bc.2 q.2))) =
      R.mul (f p (a, (q.1.2, q.2))) (delta R B1 a q.1.1) := by
    intro a
    rw [bSum_prod R B2 B3]
    have h2 : ∀ b, bSum R B3 (fun c =>
        R.mul (f p (a, (b, c))) (R.mul (R.mul (delta R B1 a q.1.1) (delta R B2 b q.1.2)) (delta R B3 c q.2))) =
        R.mul (f p (a, (b, q.2))) (R.mul (delta R B1 a q.1.1) (delta R B2 b q.1.2)) := by
      intro b
      rw [bSum_congr R B3 (fun c => by rw [R.mul_comm (R.mul _ _), ← R.mul_assoc, R.mul_comm _ (delta R B3 c q.2), R.mul_assoc])]
      rw [bSum_delta_mul_right R B3 q.2 (fun c => R.mul (f p (a, (b, c))) (R.mul (delta R B1 a q.1.1) (delta R B2 b q.1.2)))]
    rw [bSum_congr R B2 h2]
    rw [bSum_congr R B2 (fun b => by rw [R.mul_comm (delta R B1 a q.1.1), ← R.mul_assoc, R.mul_comm _ (delta R B2 b q.1.2), R.mul_assoc])]
    rw [bSum_delta_mul_right R B2 q.1.2 (fun b => R.mul (f p (a, (b, q.2))) (delta R B1 a q.1.1))]
  rw [bSum_congr R B1 h1]
  exact bSum_delta_mul_left R B1 q.1.1 (fun a => f p (a, (q.1.2, q.2)))

/-! ## Section 2: Finite-Rank Convolution Algebra & Antipode Identities -/

private structure FinAlg (R : CommRingData) where
  basis : FinBasis
  mul : basis.Carrier → basis.Carrier → basis.Carrier → R.Carrier
  unit : basis.Carrier → R.Carrier
  mul_assoc : ∀ a b c k,
    bSum R basis (fun x => R.mul (mul a b x) (mul x c k)) =
    bSum R basis (fun y => R.mul (mul b c y) (mul a y k))
  unit_mul : ∀ b k, bSum R basis (fun a => R.mul (unit a) (mul a b k)) = delta R basis b k
  mul_unit : ∀ a k, bSum R basis (fun b => R.mul (unit b) (mul a b k)) = delta R basis a k

private def conv {R : CommRingData} (H : FinHopfAlg R) (A : FinAlg R)
    (F G : H.basis.Carrier → A.basis.Carrier → R.Carrier) :
    H.basis.Carrier → A.basis.Carrier → R.Carrier :=
  fun a c =>
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      bSum R A.basis (fun x => bSum R A.basis (fun y =>
        R.mul (R.mul (H.comul a a1 a2) (R.mul (F a1 x) (G a2 y))) (A.mul x y c)))))

private def convUnit {R : CommRingData} (H : FinHopfAlg R) (A : FinAlg R) :
    H.basis.Carrier → A.basis.Carrier → R.Carrier :=
  fun a c => R.mul (H.counit a) (A.unit c)

private theorem conv_unit_left {R : CommRingData} (H : FinHopfAlg R) (A : FinAlg R)
    (F : H.basis.Carrier → A.basis.Carrier → R.Carrier) :
    conv H A (convUnit H A) F = F := by
  funext a c
  dsimp only [conv, convUnit]
  have h1 : ∀ a1 a2,
      bSum R A.basis (fun x => bSum R A.basis (fun y =>
        R.mul (R.mul (H.comul a a1 a2) (R.mul (R.mul (H.counit a1) (A.unit x)) (F a2 y))) (A.mul x y c))) =
      R.mul (R.mul (H.comul a a1 a2) (H.counit a1)) (F a2 c) := by
    intro a1 a2
    rw [bSum_swap]
    have hy : ∀ y, bSum R A.basis (fun x =>
        R.mul (R.mul (H.comul a a1 a2) (R.mul (R.mul (H.counit a1) (A.unit x)) (F a2 y))) (A.mul x y c)) =
        R.mul (R.mul (R.mul (H.comul a a1 a2) (H.counit a1)) (F a2 y)) (delta R A.basis y c) := by
      intro y
      rw [← A.unit_mul y c, bSum_mul_left]
      refine bSum_congr R A.basis (fun x => ?_)
      simp only [R.mul_assoc]
      apply congrArg (R.mul (H.comul a a1 a2))
      apply congrArg (R.mul (H.counit a1))
      rw [r_mul_left_comm R (A.unit x) (F a2 y)]
    rw [bSum_congr R A.basis hy]
    rw [bSum_congr R A.basis (fun y => R.mul_assoc _ _ _), ← bSum_mul_left]
    apply congrArg (R.mul (R.mul (H.comul a a1 a2) (H.counit a1)))
    exact bSum_delta_mul_left R A.basis c (fun y => F a2 y)
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => h1 a1 a2))]
  rw [bSum_swap]
  have ha : ∀ a2, bSum R H.basis (fun a1 => R.mul (R.mul (H.comul a a1 a2) (H.counit a1)) (F a2 c)) =
      R.mul (delta R H.basis a a2) (F a2 c) := by
    intro a2
    rw [← bSum_mul_right, H.counit_left]
  rw [bSum_congr R H.basis ha]
  exact bSum_delta_symm_mul_right R H.basis a (fun a2 => F a2 c)

private theorem conv_unit_right {R : CommRingData} (H : FinHopfAlg R) (A : FinAlg R)
    (F : H.basis.Carrier → A.basis.Carrier → R.Carrier) :
    conv H A F (convUnit H A) = F := by
  funext a c
  dsimp only [conv, convUnit]
  have h1 : ∀ a1 a2,
      bSum R A.basis (fun x => bSum R A.basis (fun y =>
        R.mul (R.mul (H.comul a a1 a2) (R.mul (F a1 x) (R.mul (H.counit a2) (A.unit y)))) (A.mul x y c))) =
      R.mul (R.mul (H.comul a a1 a2) (H.counit a2)) (F a1 c) := by
    intro a1 a2
    have hx : ∀ x, bSum R A.basis (fun y =>
        R.mul (R.mul (H.comul a a1 a2) (R.mul (F a1 x) (R.mul (H.counit a2) (A.unit y)))) (A.mul x y c)) =
        R.mul (R.mul (R.mul (H.comul a a1 a2) (H.counit a2)) (F a1 x)) (delta R A.basis x c) := by
      intro x
      rw [← A.mul_unit x c, bSum_mul_left]
      refine bSum_congr R A.basis (fun y => ?_)
      simp only [R.mul_assoc]
      apply congrArg (R.mul (H.comul a a1 a2))
      rw [r_mul_left_comm R (F a1 x) (H.counit a2)]
    rw [bSum_congr R A.basis hx]
    rw [bSum_congr R A.basis (fun x => R.mul_assoc _ _ _), ← bSum_mul_left]
    apply congrArg (R.mul (R.mul (H.comul a a1 a2) (H.counit a2)))
    exact bSum_delta_mul_left R A.basis c (fun x => F a1 x)
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => h1 a1 a2))]
  have ha : ∀ a1, bSum R H.basis (fun a2 => R.mul (R.mul (H.comul a a1 a2) (H.counit a2)) (F a1 c)) =
      R.mul (delta R H.basis a a1) (F a1 c) := by
    intro a1
    rw [← bSum_mul_right, H.counit_right]
  rw [bSum_congr R H.basis ha]
  exact bSum_delta_symm_mul_right R H.basis a (fun a1 => F a1 c)

private theorem conv_assoc {R : CommRingData} (H : FinHopfAlg R) (A : FinAlg R)
    (F G K : H.basis.Carrier → A.basis.Carrier → R.Carrier) :
    conv H A (conv H A F G) K = conv H A F (conv H A G K) := by
  funext a c
  have hL : conv H A (conv H A F G) K a c =
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 => bSum R H.basis (fun a3 =>
        bSum R A.basis (fun x1 => bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
          R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
            (R.mul (bSum R H.basis (fun u => R.mul (H.comul a u a3) (H.comul u a1 a2)))
                   (bSum R A.basis (fun v => R.mul (A.mul x1 x2 v) (A.mul v x3 c)))))))))) := by
    dsimp only [conv]
    have h1 : ∀ u a3 v x3,
        R.mul (R.mul (H.comul a u a3)
          (R.mul (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R A.basis (fun x1 => bSum R A.basis (fun x2 =>
              R.mul (R.mul (H.comul u a1 a2) (R.mul (F a1 x1) (G a2 x2))) (A.mul x1 x2 v)))))) (K a3 x3)))
          (A.mul v x3 c) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R A.basis (fun x1 => bSum R A.basis (fun x2 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (R.mul (H.comul a u a3) (H.comul u a1 a2))
                     (R.mul (A.mul x1 x2 v) (A.mul v x3 c))))))) := by
      intro u a3 v x3
      rw [bSum_mul_right, bSum_mul_left, bSum_mul_right]
      refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_mul_right, bSum_mul_left, bSum_mul_right]
      refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_mul_right, bSum_mul_left, bSum_mul_right]
      refine bSum_congr R A.basis (fun x1 => ?_)
      rw [bSum_mul_right, bSum_mul_left, bSum_mul_right]
      refine bSum_congr R A.basis (fun x2 => ?_)
      simp only [R.mul_assoc]
      rw [r_mul_left_comm R (H.comul u a1 a2) (F a1 x1)]
      rw [r_mul_left_comm R (H.comul a u a3) (F a1 x1)]
      apply congrArg (R.mul (F a1 x1))
      rw [r_mul_left_comm R (H.comul u a1 a2) (G a2 x2)]
      rw [r_mul_left_comm R (H.comul a u a3) (G a2 x2)]
      apply congrArg (R.mul (G a2 x2))
      rw [r_mul_left_comm R (A.mul x1 x2 v) (K a3 x3)]
      rw [r_mul_left_comm R (H.comul u a1 a2) (K a3 x3)]
      rw [r_mul_left_comm R (H.comul a u a3) (K a3 x3)]
    rw [bSum_congr R H.basis (fun u => bSum_congr R H.basis (fun a3 =>
      bSum_congr R A.basis (fun v => bSum_congr R A.basis (fun x3 => h1 u a3 v x3))))]
    -- Reorder sums: (u, a3, v, x3, a1, a2, x1, x2) -> (a1, a2, a3, x1, x2, x3, u, v)
    -- Step A: bubble v inside, then x3 past a1, a2, x1, x2
    have hA' : ∀ u a3,
        bSum R A.basis (fun v => bSum R A.basis (fun x3 =>
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R A.basis (fun x1 => bSum R A.basis (fun x2 =>
              R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
                (R.mul (R.mul (H.comul a u a3) (H.comul u a1 a2))
                       (R.mul (A.mul x1 x2 v) (A.mul v x3 c))))))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R A.basis (fun x1 => bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (R.mul (H.comul a u a3) (H.comul u a1 a2))
                     (bSum R A.basis (fun v => R.mul (A.mul x1 x2 v) (A.mul v x3 c))))))))) := by
      intro u a3
      -- Bubble v past x3, a1, a2, x1, x2:
      have hv : bSum R A.basis (fun v => bSum R A.basis (fun x3 =>
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R A.basis (fun x1 => bSum R A.basis (fun x2 =>
              R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
                (R.mul (R.mul (H.comul a u a3) (H.comul u a1 a2))
                       (R.mul (A.mul x1 x2 v) (A.mul v x3 c))))))))) =
          bSum R A.basis (fun x3 => bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R A.basis (fun x1 => bSum R A.basis (fun x2 =>
              R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
                (R.mul (R.mul (H.comul a u a3) (H.comul u a1 a2))
                       (bSum R A.basis (fun v => R.mul (A.mul x1 x2 v) (A.mul v x3 c))))))))) := by
        rw [bSum_swap]; refine bSum_congr R A.basis (fun x3 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
        rw [bSum_swap]; refine bSum_congr R A.basis (fun x1 => ?_)
        rw [bSum_swap]; refine bSum_congr R A.basis (fun x2 => ?_)
        rw [← bSum_mul_left, ← bSum_mul_left]
      rw [hv]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_swap]; refine bSum_congr R A.basis (fun x1 => ?_)
      exact bSum_swap R A.basis A.basis _
    rw [bSum_congr R H.basis (fun u => bSum_congr R H.basis (fun a3 => hA' u a3))]
    -- Order: (u, a3, a1, a2, x1, x2, x3) -> bubble u inside, then a3 past a1, a2
    have hU : ∀ a3,
        bSum R H.basis (fun u => bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R A.basis (fun x1 => bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (R.mul (H.comul a u a3) (H.comul u a1 a2))
                     (bSum R A.basis (fun v => R.mul (A.mul x1 x2 v) (A.mul v x3 c)))))))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R A.basis (fun x1 => bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (bSum R H.basis (fun u => R.mul (H.comul a u a3) (H.comul u a1 a2)))
                     (bSum R A.basis (fun v => R.mul (A.mul x1 x2 v) (A.mul v x3 c))))))))) := by
      intro a3
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_swap]; refine bSum_congr R A.basis (fun x1 => ?_)
      rw [bSum_swap]; refine bSum_congr R A.basis (fun x2 => ?_)
      rw [bSum_swap]; refine bSum_congr R A.basis (fun x3 => ?_)
      rw [← bSum_mul_left, ← bSum_mul_right]
    rw [bSum_swap, bSum_congr R H.basis hU]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
    exact bSum_swap R H.basis H.basis _
  have hR' : conv H A F (conv H A G K) a c =
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 => bSum R H.basis (fun a3 =>
        bSum R A.basis (fun x1 => bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
          R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
            (R.mul (bSum R H.basis (fun u => R.mul (H.comul a a1 u) (H.comul u a2 a3)))
                   (bSum R A.basis (fun v => R.mul (A.mul x2 x3 v) (A.mul x1 v c)))))))))) := by
    dsimp only [conv]
    have h1 : ∀ a1 u x1 v,
        R.mul (R.mul (H.comul a a1 u)
          (R.mul (F a1 x1) (bSum R H.basis (fun a2 => bSum R H.basis (fun a3 =>
            bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
              R.mul (R.mul (H.comul u a2 a3) (R.mul (G a2 x2) (K a3 x3))) (A.mul x2 x3 v))))))))
          (A.mul x1 v c) =
        bSum R H.basis (fun a2 => bSum R H.basis (fun a3 =>
          bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (R.mul (H.comul a a1 u) (H.comul u a2 a3))
                     (R.mul (A.mul x2 x3 v) (A.mul x1 v c))))))) := by
      intro a1 u x1 v
      rw [bSum_mul_left, bSum_mul_left, bSum_mul_right]
      refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_mul_left, bSum_mul_left, bSum_mul_right]
      refine bSum_congr R H.basis (fun a3 => ?_)
      rw [bSum_mul_left, bSum_mul_left, bSum_mul_right]
      refine bSum_congr R A.basis (fun x2 => ?_)
      rw [bSum_mul_left, bSum_mul_left, bSum_mul_right]
      refine bSum_congr R A.basis (fun x3 => ?_)
      simp only [R.mul_assoc]
      rw [r_mul_left_comm R (H.comul a a1 u) (F a1 x1)]
      apply congrArg (R.mul (F a1 x1))
      rw [r_mul_left_comm R (H.comul u a2 a3) (G a2 x2)]
      rw [r_mul_left_comm R (H.comul a a1 u) (G a2 x2)]
      apply congrArg (R.mul (G a2 x2))
      rw [r_mul_left_comm R (H.comul u a2 a3) (K a3 x3)]
      rw [r_mul_left_comm R (H.comul a a1 u) (K a3 x3)]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun u =>
      bSum_congr R A.basis (fun x1 => bSum_congr R A.basis (fun v => h1 a1 u x1 v))))]
    refine bSum_congr R H.basis (fun a1 => ?_)
    -- Order: (u, x1, v, a2, a3, x2, x3) -> bubble v inside, then x1 past (a2, a3), then u inside
    have hB : ∀ u x1,
        bSum R A.basis (fun v => bSum R H.basis (fun a2 => bSum R H.basis (fun a3 =>
          bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (R.mul (H.comul a a1 u) (H.comul u a2 a3))
                     (R.mul (A.mul x2 x3 v) (A.mul x1 v c)))))))) =
        bSum R H.basis (fun a2 => bSum R H.basis (fun a3 =>
          bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (R.mul (H.comul a a1 u) (H.comul u a2 a3))
                     (bSum R A.basis (fun v => R.mul (A.mul x2 x3 v) (A.mul x1 v c)))))))) := by
      intro u x1
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a3 => ?_)
      rw [bSum_swap]; refine bSum_congr R A.basis (fun x2 => ?_)
      rw [bSum_swap]; refine bSum_congr R A.basis (fun x3 => ?_)
      rw [← bSum_mul_left, ← bSum_mul_left]
    rw [bSum_congr R H.basis (fun u => bSum_congr R A.basis (fun x1 => hB u x1))]
    -- Order: (u, x1, a2, a3, x2, x3) -> bubble x1 past (a2, a3)
    have hC : ∀ u,
        bSum R A.basis (fun x1 => bSum R H.basis (fun a2 => bSum R H.basis (fun a3 =>
          bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (R.mul (H.comul a a1 u) (H.comul u a2 a3))
                     (bSum R A.basis (fun v => R.mul (A.mul x2 x3 v) (A.mul x1 v c))))))))) =
        bSum R H.basis (fun a2 => bSum R H.basis (fun a3 =>
          bSum R A.basis (fun x1 => bSum R A.basis (fun x2 => bSum R A.basis (fun x3 =>
            R.mul (R.mul (F a1 x1) (R.mul (G a2 x2) (K a3 x3)))
              (R.mul (R.mul (H.comul a a1 u) (H.comul u a2 a3))
                     (bSum R A.basis (fun v => R.mul (A.mul x2 x3 v) (A.mul x1 v c))))))))) := by
      intro u
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      exact bSum_swap R A.basis H.basis _
    rw [bSum_congr R H.basis hC]
    -- Bubble u inside (a2, a3, x1, x2, x3)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a3 => ?_)
    rw [bSum_swap]; refine bSum_congr R A.basis (fun x1 => ?_)
    rw [bSum_swap]; refine bSum_congr R A.basis (fun x2 => ?_)
    rw [bSum_swap]; refine bSum_congr R A.basis (fun x3 => ?_)
    rw [← bSum_mul_left, ← bSum_mul_right]
  rw [hL, hR']
  refine bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_congr R H.basis (fun a3 =>
    bSum_congr R A.basis (fun x1 => bSum_congr R A.basis (fun x2 => bSum_congr R A.basis (fun x3 => ?_))))))
  rw [H.comul_coassoc a a1 a2 a3, A.mul_assoc x1 x2 x3 c]

private def tensorAlg {R : CommRingData} (H : FinHopfAlg R) : FinAlg R where
  basis := prodBasis H.basis H.basis
  mul := fun x y z => R.mul (H.mul x.1 y.1 z.1) (H.mul x.2 y.2 z.2)
  unit := fun z => R.mul (H.unit z.1) (H.unit z.2)
  mul_assoc := fun a b c k => by
    rw [bSum_prod, bSum_prod]
    calc bSum R H.basis (fun x1 => bSum R H.basis (fun x2 =>
            R.mul (R.mul (H.mul a.1 b.1 x1) (H.mul a.2 b.2 x2))
                  (R.mul (H.mul x1 c.1 k.1) (H.mul x2 c.2 k.2))))
        = R.mul (bSum R H.basis (fun x1 => R.mul (H.mul a.1 b.1 x1) (H.mul x1 c.1 k.1)))
                (bSum R H.basis (fun x2 => R.mul (H.mul a.2 b.2 x2) (H.mul x2 c.2 k.2))) := by
          rw [bSum_mul_right]
          refine bSum_congr R H.basis (fun x1 => ?_)
          rw [bSum_mul_left]
          exact bSum_congr R H.basis (fun x2 => r_mul_four R _ _ _ _)
      _ = R.mul (bSum R H.basis (fun y1 => R.mul (H.mul b.1 c.1 y1) (H.mul a.1 y1 k.1)))
                (bSum R H.basis (fun y2 => R.mul (H.mul b.2 c.2 y2) (H.mul a.2 y2 k.2))) := by
          rw [H.mul_assoc, H.mul_assoc]
      _ = bSum R H.basis (fun y1 => bSum R H.basis (fun y2 =>
            R.mul (R.mul (H.mul b.1 c.1 y1) (H.mul b.2 c.2 y2))
                  (R.mul (H.mul a.1 y1 k.1) (H.mul a.2 y2 k.2)))) := by
          rw [bSum_mul_right]
          refine bSum_congr R H.basis (fun y1 => ?_)
          rw [bSum_mul_left]
          exact bSum_congr R H.basis (fun y2 => (r_mul_four R _ _ _ _).symm)
  unit_mul := fun b k => by
    rw [bSum_prod, delta_prod]
    calc bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            R.mul (R.mul (H.unit a1) (H.unit a2)) (R.mul (H.mul a1 b.1 k.1) (H.mul a2 b.2 k.2))))
        = R.mul (bSum R H.basis (fun a1 => R.mul (H.unit a1) (H.mul a1 b.1 k.1)))
                (bSum R H.basis (fun a2 => R.mul (H.unit a2) (H.mul a2 b.2 k.2))) := by
          rw [bSum_mul_right]
          refine bSum_congr R H.basis (fun a1 => ?_)
          rw [bSum_mul_left]
          exact bSum_congr R H.basis (fun a2 => r_mul_four R _ _ _ _)
      _ = R.mul (delta R H.basis b.1 k.1) (delta R H.basis b.2 k.2) := by
          rw [H.unit_mul, H.unit_mul]
  mul_unit := fun a k => by
    rw [bSum_prod, delta_prod]
    calc bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (H.unit b1) (H.unit b2)) (R.mul (H.mul a.1 b1 k.1) (H.mul a.2 b2 k.2))))
        = R.mul (bSum R H.basis (fun b1 => R.mul (H.unit b1) (H.mul a.1 b1 k.1)))
                (bSum R H.basis (fun b2 => R.mul (H.unit b2) (H.mul a.2 b2 k.2))) := by
          rw [bSum_mul_right]
          refine bSum_congr R H.basis (fun b1 => ?_)
          rw [bSum_mul_left]
          exact bSum_congr R H.basis (fun b2 => r_mul_four R _ _ _ _)
      _ = R.mul (delta R H.basis a.1 k.1) (delta R H.basis a.2 k.2) := by
          rw [H.mul_unit, H.mul_unit]

private theorem antipode_counit {R : CommRingData} (H : FinHopfAlg R) (a : H.basis.Carrier) :
    bSum R H.basis (fun s => R.mul (H.antipode a s) (H.counit s)) = H.counit a := by
  have h1 := bSum_congr R H.basis (fun k => congrArg (fun z => R.mul z (H.counit k)) (H.antipode_left a k))
  have hrhs : bSum R H.basis (fun k => R.mul (R.mul (H.counit a) (H.unit k)) (H.counit k)) = H.counit a := by
    rw [bSum_congr R H.basis (fun k => R.mul_assoc _ _ _), ← bSum_mul_left, H.counit_unit, r_mul_one]
  have hlhs : bSum R H.basis (fun k => R.mul (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun s => R.mul (R.mul (H.comul a a1 a2) (H.antipode a1 s)) (H.mul s a2 k))))) (H.counit k)) =
      bSum R H.basis (fun s => R.mul (H.antipode a s) (H.counit s)) := by
    calc bSum R H.basis (fun k => R.mul (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun s => R.mul (R.mul (H.comul a a1 a2) (H.antipode a1 s)) (H.mul s a2 k))))) (H.counit k))
        = bSum R H.basis (fun k => bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun s => R.mul (R.mul (H.comul a a1 a2) (H.antipode a1 s)) (R.mul (H.mul s a2 k) (H.counit k)))))) := by
          refine bSum_congr R H.basis (fun k => ?_)
          rw [bSum_mul_right]; refine bSum_congr R H.basis (fun a1 => ?_)
          rw [bSum_mul_right]; refine bSum_congr R H.basis (fun a2 => ?_)
          rw [bSum_mul_right]; exact bSum_congr R H.basis (fun s => R.mul_assoc _ _ _)
      _ = bSum R H.basis (fun a1 => bSum R H.basis (fun a2 => bSum R H.basis (fun s =>
            R.mul (R.mul (H.comul a a1 a2) (H.antipode a1 s))
              (bSum R H.basis (fun k => R.mul (H.mul s a2 k) (H.counit k)))))) := by
          rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
          rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
          rw [bSum_swap]; exact bSum_congr R H.basis (fun s => (bSum_mul_left R H.basis _ _).symm)
      _ = bSum R H.basis (fun a1 => bSum R H.basis (fun s =>
            R.mul (bSum R H.basis (fun a2 => R.mul (H.comul a a1 a2) (H.counit a2)))
              (R.mul (H.antipode a1 s) (H.counit s)))) := by
          refine bSum_congr R H.basis (fun a1 => ?_)
          rw [bSum_swap]; refine bSum_congr R H.basis (fun s => ?_)
          rw [bSum_mul_right]; refine bSum_congr R H.basis (fun a2 => ?_)
          rw [H.counit_mul]
          simp only [R.mul_assoc]
          apply congrArg (R.mul (H.comul a a1 a2))
          rw [r_mul_left_comm R (H.counit a2) (H.antipode a1 s), R.mul_comm (H.counit s) (H.counit a2)]
      _ = bSum R H.basis (fun a1 => bSum R H.basis (fun s =>
            R.mul (delta R H.basis a a1) (R.mul (H.antipode a1 s) (H.counit s)))) :=
          bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun s => by rw [H.counit_right]))
      _ = bSum R H.basis (fun s => R.mul (H.antipode a s) (H.counit s)) := by
          rw [bSum_swap]
          exact bSum_congr R H.basis (fun s => bSum_delta_symm_mul_right R H.basis a (fun a1 => R.mul (H.antipode a1 s) (H.counit s)))
  rw [← hlhs, h1, hrhs]

private theorem antipode_comul {R : CommRingData} (H : FinHopfAlg R)
    (a c1 c2 : H.basis.Carrier) :
    bSum R H.basis (fun d => R.mul (H.antipode a d) (H.comul d c1 c2)) =
    bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      R.mul (H.comul a a1 a2) (R.mul (H.antipode a2 c1) (H.antipode a1 c2)))) := by
  let A := tensorAlg H
  let F1 : H.basis.Carrier → A.basis.Carrier → R.Carrier :=
    fun x p => bSum R H.basis (fun d => R.mul (H.antipode x d) (H.comul d p.1 p.2))
  let D : H.basis.Carrier → A.basis.Carrier → R.Carrier :=
    fun x p => H.comul x p.1 p.2
  let F2 : H.basis.Carrier → A.basis.Carrier → R.Carrier :=
    fun x p => bSum R H.basis (fun x1 => bSum R H.basis (fun x2 =>
      R.mul (H.comul x x1 x2) (R.mul (H.antipode x2 p.1) (H.antipode x1 p.2))))
  have hL : conv H A F1 D = convUnit H A := by
    funext x p
    dsimp only [conv, convUnit, F1, D, A, tensorAlg]
    have hstep : ∀ a1 a2,
        bSum R (prodBasis H.basis H.basis) (fun u => bSum R (prodBasis H.basis H.basis) (fun v =>
          R.mul (R.mul (H.comul x a1 a2)
            (R.mul (bSum R H.basis (fun d => R.mul (H.antipode a1 d) (H.comul d u.1 u.2)))
                   (H.comul a2 v.1 v.2)))
            (R.mul (H.mul u.1 v.1 p.1) (H.mul u.2 v.2 p.2)))) =
        bSum R H.basis (fun d => R.mul (R.mul (H.comul x a1 a2) (H.antipode a1 d))
          (bSum R H.basis (fun k => R.mul (H.mul d a2 k) (H.comul k p.1 p.2)))) := by
      intro a1 a2
      rw [bSum_prod]

      have hsub' : ∀ u1 u2,
          bSum R (prodBasis H.basis H.basis) (fun v =>
            R.mul (R.mul (H.comul x a1 a2)
              (R.mul (bSum R H.basis (fun d => R.mul (H.antipode a1 d) (H.comul d u1 u2)))
                     (H.comul a2 v.1 v.2)))
              (R.mul (H.mul u1 v.1 p.1) (H.mul u2 v.2 p.2))) =
          bSum R H.basis (fun d => bSum R H.basis (fun v1 => bSum R H.basis (fun v2 =>
            R.mul (R.mul (H.comul x a1 a2) (H.antipode a1 d))
              (R.mul (R.mul (H.comul d u1 u2) (H.comul a2 v1 v2))
                     (R.mul (H.mul u1 v1 p.1) (H.mul u2 v2 p.2)))))) := by
        intro u1 u2
        rw [bSum_prod]
        have hv : ∀ v1 v2,
            R.mul (R.mul (H.comul x a1 a2)
              (R.mul (bSum R H.basis (fun d => R.mul (H.antipode a1 d) (H.comul d u1 u2)))
                     (H.comul a2 v1 v2)))
              (R.mul (H.mul u1 v1 p.1) (H.mul u2 v2 p.2)) =
            bSum R H.basis (fun d =>
              R.mul (R.mul (H.comul x a1 a2) (H.antipode a1 d))
                (R.mul (R.mul (H.comul d u1 u2) (H.comul a2 v1 v2))
                       (R.mul (H.mul u1 v1 p.1) (H.mul u2 v2 p.2)))) := by
          intro v1 v2
          rw [bSum_mul_right, bSum_mul_left, bSum_mul_right]
          refine bSum_congr R H.basis (fun d => ?_)
          simp only [R.mul_assoc]
        rw [bSum_congr R H.basis (fun v1 => bSum_congr R H.basis (fun v2 => hv v1 v2))]
        rw [bSum_congr R H.basis (fun v1 => bSum_swap R H.basis H.basis _)]
        exact bSum_swap R H.basis H.basis _
      rw [bSum_congr R H.basis (fun u1 => bSum_congr R H.basis (fun u2 => hsub' u1 u2))]
      -- Bubble d outside u1, u2
      rw [bSum_congr R H.basis (fun u1 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]
      refine bSum_congr R H.basis (fun d => ?_)
      rw [H.comul_mul d a2 p.1 p.2, bSum_mul_left]
      refine bSum_congr R H.basis (fun u1 => ?_)
      rw [bSum_mul_left]; refine bSum_congr R H.basis (fun u2 => ?_)
      rw [bSum_mul_left]; refine bSum_congr R H.basis (fun v1 => ?_)
      rw [bSum_mul_left]
    -- Apply hstep and then antipode_left + comul_unit!
    have h2 : bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R (prodBasis H.basis H.basis) (fun u => bSum R (prodBasis H.basis H.basis) (fun v =>
          R.mul (R.mul (H.comul x a1 a2)
            (R.mul (bSum R H.basis (fun d => R.mul (H.antipode a1 d) (H.comul d u.1 u.2)))
                   (H.comul a2 v.1 v.2)))
            (R.mul (H.mul u.1 v.1 p.1) (H.mul u.2 v.2 p.2)))))) =
        bSum R H.basis (fun k => R.mul
          (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 => bSum R H.basis (fun d =>
            R.mul (R.mul (H.comul x a1 a2) (H.antipode a1 d)) (H.mul d a2 k)))))
          (H.comul k p.1 p.2)) := by
      rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => hstep a1 a2))]
      rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
        bSum_congr R H.basis (fun d => bSum_mul_left R H.basis _ _)))]
      rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
      rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]
      refine bSum_congr R H.basis (fun k => ?_)
      rw [bSum_mul_right]; refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_mul_right]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_mul_right]; refine bSum_congr R H.basis (fun d => ?_)
      exact (R.mul_assoc _ _ _).symm
    change bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R (prodBasis H.basis H.basis) (fun u => bSum R (prodBasis H.basis H.basis) (fun v =>
          R.mul (R.mul (H.comul x a1 a2)
            (R.mul (bSum R H.basis (fun d => R.mul (H.antipode a1 d) (H.comul d u.1 u.2)))
                   (H.comul a2 v.1 v.2)))
            (R.mul (H.mul u.1 v.1 p.1) (H.mul u.2 v.2 p.2)))))) =
      R.mul (H.counit x) (R.mul (H.unit p.1) (H.unit p.2))
    rw [h2]
    rw [bSum_congr R H.basis (fun k => by rw [H.antipode_left x k, R.mul_assoc])]
    rw [← bSum_mul_left, H.comul_unit]
  have hR : conv H A D F2 = convUnit H A := by
    funext x p
    dsimp only [conv, convUnit, D, F2, A, tensorAlg]
    -- Expand: sum_{a1, a2, u1, u2, v1, v2, b1, b2} comul(x, a1, a2) comul(a1, u1, u2) comul(a2, b1, b2)
    --   S(b2, v1) S(b1, v2) mul(u1, v1, p1) mul(u2, v2, p2)
    -- First collapse a1, a2, u1, u2, b1, b2 using coassoc to (u1, u2, b1, b2) = 4-fold comul of x:
    -- Specifically, sum_{u2, b1, v2} comul(mid, u2, b1) S(b1, v2) mul(u2, v2, p2) = counit(mid) * unit(p2)!
    -- Then counit(mid) collapses to comul(x, u1, b2), and sum_{u1, b2, v1} comul(x, u1, b2) S(b2, v1) mul(u1, v1, p1) = counit(x) * unit(p1)!
    have h1 : ∀ a1 a2,
        bSum R (prodBasis H.basis H.basis) (fun u => bSum R (prodBasis H.basis H.basis) (fun v =>
          R.mul (R.mul (H.comul x a1 a2)
            (R.mul (H.comul a1 u.1 u.2)
              (bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
                R.mul (H.comul a2 b1 b2) (R.mul (H.antipode b2 v.1) (H.antipode b1 v.2)))))))
            (R.mul (H.mul u.1 v.1 p.1) (H.mul u.2 v.2 p.2)))) =
        bSum R H.basis (fun u1 => bSum R H.basis (fun u2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2)))
              (R.mul (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1)))
                     (bSum R H.basis (fun v2 => R.mul (H.antipode b1 v2) (H.mul u2 v2 p.2)))))))) := by
      intro a1 a2
      rw [bSum_prod]; refine bSum_congr R H.basis (fun u1 => bSum_congr R H.basis (fun u2 => ?_))
      rw [bSum_prod]
      have hvv : ∀ v1 v2,
          R.mul (R.mul (H.comul x a1 a2)
            (R.mul (H.comul a1 u1 u2)
              (bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
                R.mul (H.comul a2 b1 b2) (R.mul (H.antipode b2 v1) (H.antipode b1 v2)))))))
            (R.mul (H.mul u1 v1 p.1) (H.mul u2 v2 p.2)) =
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2)))
              (R.mul (R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1))
                     (R.mul (H.antipode b1 v2) (H.mul u2 v2 p.2))))) := by
        intro v1 v2
        rw [bSum_mul_left, bSum_mul_left, bSum_mul_right]
        refine bSum_congr R H.basis (fun b1 => ?_)
        rw [bSum_mul_left, bSum_mul_left, bSum_mul_right]
        refine bSum_congr R H.basis (fun b2 => ?_)
        simp only [R.mul_assoc]
        apply congrArg (R.mul (H.comul x a1 a2))
        apply congrArg (R.mul (H.comul a1 u1 u2))
        apply congrArg (R.mul (H.comul a2 b1 b2))
        rw [← R.mul_assoc (H.antipode b2 v1), ← R.mul_assoc (H.mul u1 v1 p.1)]
        rw [r_mul_four R (H.antipode b2 v1) (H.antipode b1 v2) (H.mul u1 v1 p.1) (H.mul u2 v2 p.2)]
        simp only [R.mul_assoc]
      rw [bSum_congr R H.basis (fun v1 => bSum_congr R H.basis (fun v2 => hvv v1 v2))]
      rw [bSum_congr R H.basis (fun v1 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
      rw [bSum_congr R H.basis (fun v1 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun b2 => ?_)
      rw [bSum_congr R H.basis (fun v1 => (bSum_mul_left R H.basis _ _).symm), ← bSum_mul_left]
      apply congrArg (R.mul _)
      rw [bSum_mul_right]
      refine bSum_congr R H.basis (fun v1 => ?_)
      rw [bSum_mul_left]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => h1 a1 a2))]
    -- Collapse (a1, a2) using comul_coassoc twice:
    -- sum_{a1, a2} comul(x, a1, a2) comul(a1, u1, u2) comul(a2, b1, b2)
    -- = sum_{a1} comul(a1, u1, u2) * sum_{a2} comul(x, a1, a2) comul(a2, b1, b2)
    -- = sum_{a1} comul(a1, u1, u2) * sum_{w} comul(x, w, b2) comul(w, a1, b1)
    -- = sum_{w} comul(x, w, b2) * sum_{a1} comul(w, a1, b1) comul(a1, u1, u2)
    -- = sum_{w} comul(x, w, b2) * sum_{m} comul(w, u1, m) comul(m, u2, b1)
    have hco4 : ∀ u1 u2 b1 b2,
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2)))) =
        bSum R H.basis (fun w => bSum R H.basis (fun m =>
          R.mul (R.mul (H.comul x w b2) (H.comul w u1 m)) (H.comul m u2 b1))) := by
      intro u1 u2 b1 b2
      calc bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
              R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2))))
          = bSum R H.basis (fun a1 => R.mul (H.comul a1 u1 u2)
              (bSum R H.basis (fun a2 => R.mul (H.comul x a1 a2) (H.comul a2 b1 b2)))) := by
            refine bSum_congr R H.basis (fun a1 => ?_)
            rw [bSum_mul_left]
            exact bSum_congr R H.basis (fun a2 => r_mul_left_comm R _ _ _)
        _ = bSum R H.basis (fun a1 => R.mul (H.comul a1 u1 u2)
              (bSum R H.basis (fun w => R.mul (H.comul x w b2) (H.comul w a1 b1)))) := by
            refine bSum_congr R H.basis (fun a1 => ?_)
            rw [← H.comul_coassoc x a1 b1 b2]
        _ = bSum R H.basis (fun w => R.mul (H.comul x w b2)
              (bSum R H.basis (fun a1 => R.mul (H.comul w a1 b1) (H.comul a1 u1 u2)))) := by
            rw [bSum_congr R H.basis (fun a1 => bSum_mul_left R H.basis _ _), bSum_swap]
            refine bSum_congr R H.basis (fun w => ?_)
            rw [bSum_mul_left]
            exact bSum_congr R H.basis (fun a1 => by rw [r_mul_left_comm R (H.comul a1 u1 u2), R.mul_comm (H.comul a1 u1 u2)])
        _ = bSum R H.basis (fun w => R.mul (H.comul x w b2)
              (bSum R H.basis (fun m => R.mul (H.comul w u1 m) (H.comul m u2 b1)))) := by
            refine bSum_congr R H.basis (fun w => ?_)
            rw [H.comul_coassoc w u1 u2 b1]
        _ = bSum R H.basis (fun w => bSum R H.basis (fun m =>
              R.mul (R.mul (H.comul x w b2) (H.comul w u1 m)) (H.comul m u2 b1))) := by
            refine bSum_congr R H.basis (fun w => ?_)
            rw [bSum_mul_left]
            exact bSum_congr R H.basis (fun m => (R.mul_assoc _ _ _).symm)
    -- Swap (a1, a2) inside (u1, u2, b1, b2)
    have hsw : ∀ (P : H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → R.Carrier),
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun u1 => bSum R H.basis (fun u2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              R.mul (R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2))) (P u1 u2 b1 b2))))))) =
        bSum R H.basis (fun u1 => bSum R H.basis (fun b2 =>
          bSum R H.basis (fun w => bSum R H.basis (fun m =>
            R.mul (R.mul (H.comul x w b2) (H.comul w u1 m))
              (bSum R H.basis (fun u2 => bSum R H.basis (fun b1 =>
                R.mul (H.comul m u2 b1) (P u1 u2 b1 b2)))))))) := by
      intro P
      -- First move a2 past u1, u2, b1, b2, then a1 past u1, u2, b1, b2
      have hma : bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun u1 => bSum R H.basis (fun u2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              R.mul (R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2))) (P u1 u2 b1 b2))))))) =
          bSum R H.basis (fun u1 => bSum R H.basis (fun u2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              R.mul (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
                R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2))))) (P u1 u2 b1 b2))))) := by
        have ha2 : ∀ a1, bSum R H.basis (fun a2 =>
            bSum R H.basis (fun u1 => bSum R H.basis (fun u2 =>
              bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
                R.mul (R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2))) (P u1 u2 b1 b2)))))) =
            bSum R H.basis (fun u1 => bSum R H.basis (fun u2 =>
              bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
                bSum R H.basis (fun a2 =>
                  R.mul (R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2))) (P u1 u2 b1 b2)))))) := by
          intro a1
          rw [bSum_swap]; refine bSum_congr R H.basis (fun u1 => ?_)
          rw [bSum_swap]; refine bSum_congr R H.basis (fun u2 => ?_)
          rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
          exact bSum_swap R H.basis H.basis _
        rw [bSum_congr R H.basis ha2]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun u1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun u2 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun b2 => ?_)
        rw [bSum_congr R H.basis (fun a1 => (bSum_mul_right R H.basis _ _).symm), ← bSum_mul_right]
      rw [hma]
      have hco4' : ∀ u1 u2 b1 b2,
          R.mul (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            R.mul (H.comul x a1 a2) (R.mul (H.comul a1 u1 u2) (H.comul a2 b1 b2))))) (P u1 u2 b1 b2) =
          bSum R H.basis (fun w => bSum R H.basis (fun m =>
            R.mul (R.mul (H.comul x w b2) (H.comul w u1 m)) (R.mul (H.comul m u2 b1) (P u1 u2 b1 b2)))) := by
        intro u1 u2 b1 b2
        rw [hco4 u1 u2 b1 b2, bSum_mul_right]
        refine bSum_congr R H.basis (fun w => ?_)
        rw [bSum_mul_right]
        exact bSum_congr R H.basis (fun m => R.mul_assoc _ _ _)
      rw [bSum_congr R H.basis (fun u1 => bSum_congr R H.basis (fun u2 =>
        bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => hco4' u1 u2 b1 b2))))]
      refine bSum_congr R H.basis (fun u1 => ?_)
      rw [bSum_congr R H.basis (fun u2 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun b2 => ?_)
      rw [bSum_congr R H.basis (fun u2 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun w => ?_)
      rw [bSum_congr R H.basis (fun u2 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun m => ?_)
      rw [bSum_congr R H.basis (fun u2 => (bSum_mul_left R H.basis _ _).symm), ← bSum_mul_left]
    rw [hsw]
    -- Now the inner sum over (u2, b1) is:
    -- sum_{u2, b1} comul(m, u2, b1) * (V1 u1 b2 * sum_{v2} S(b1, v2) mul(u2, v2, p2))
    -- = V1 u1 b2 * counit(m) * unit(p2) by H.antipode_right!
    have hmid : ∀ u1 b2 m,
        bSum R H.basis (fun u2 => bSum R H.basis (fun b1 =>
          R.mul (H.comul m u2 b1)
            (R.mul (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1)))
                   (bSum R H.basis (fun v2 => R.mul (H.antipode b1 v2) (H.mul u2 v2 p.2)))))) =
        R.mul (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1)))
              (R.mul (H.counit m) (H.unit p.2)) := by
      intro u1 b2 m
      rw [← H.antipode_right m p.2, bSum_mul_left]
      refine bSum_congr R H.basis (fun u2 => ?_)
      rw [bSum_mul_left]; refine bSum_congr R H.basis (fun b1 => ?_)
      rw [r_mul_left_comm R (H.comul m u2 b1), bSum_mul_left]
      apply congrArg (R.mul _)
      refine bSum_congr R H.basis (fun v2 => ?_)
      exact (R.mul_assoc _ _ _).symm
    rw [bSum_congr R H.basis (fun u1 => bSum_congr R H.basis (fun b2 =>
      bSum_congr R H.basis (fun w => bSum_congr R H.basis (fun m => congrArg (R.mul _) (hmid u1 b2 m)))))]
    -- Collapse m using H.counit_right: sum_m comul(w, u1, m) counit(m) = delta(w, u1)
    have hm : ∀ u1 b2 w,
        bSum R H.basis (fun m =>
          R.mul (R.mul (H.comul x w b2) (H.comul w u1 m))
            (R.mul (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1)))
                   (R.mul (H.counit m) (H.unit p.2)))) =
        R.mul (delta R H.basis w u1)
          (R.mul (R.mul (H.comul x w b2) (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1))))
                 (H.unit p.2)) := by
      intro u1 b2 w
      rw [← H.counit_right w u1, bSum_mul_right]
      refine bSum_congr R H.basis (fun m => ?_)
      simp only [R.mul_assoc]
      rw [r_mul_left_comm R (H.comul x w b2) (H.comul w u1 m)]
      apply congrArg (R.mul (H.comul w u1 m))
      rw [r_mul_left_comm R (bSum R H.basis _) (H.counit m)]
      rw [r_mul_left_comm R (H.comul x w b2) (H.counit m)]
    rw [bSum_congr R H.basis (fun u1 => bSum_congr R H.basis (fun b2 =>
      bSum_congr R H.basis (fun w => hm u1 b2 w)))]
    have hw : ∀ u1 b2,
        bSum R H.basis (fun w => R.mul (delta R H.basis w u1)
          (R.mul (R.mul (H.comul x w b2) (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1))))
                 (H.unit p.2))) =
        R.mul (R.mul (H.comul x u1 b2) (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1))))
              (H.unit p.2) := by
      intro u1 b2
      exact bSum_delta_mul_right R H.basis u1 (fun w =>
        R.mul (R.mul (H.comul x w b2) (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1))))
              (H.unit p.2))
    rw [bSum_congr R H.basis (fun u1 => bSum_congr R H.basis (fun b2 => hw u1 b2))]
    rw [bSum_congr R H.basis (fun u1 => (bSum_mul_right R H.basis _ _).symm), ← bSum_mul_right]
    have hfin : bSum R H.basis (fun u1 => bSum R H.basis (fun b2 =>
        R.mul (H.comul x u1 b2) (bSum R H.basis (fun v1 => R.mul (H.antipode b2 v1) (H.mul u1 v1 p.1))))) =
        R.mul (H.counit x) (H.unit p.1) := by
      rw [← H.antipode_right x p.1]
      refine bSum_congr R H.basis (fun u1 => bSum_congr R H.basis (fun b2 => ?_))
      rw [bSum_mul_left]
      exact bSum_congr R H.basis (fun v1 => (R.mul_assoc _ _ _).symm)
    rw [hfin, R.mul_assoc]
  have heq : F1 = F2 := calc
    F1 = conv H A F1 (convUnit H A) := (conv_unit_right H A F1).symm
    _ = conv H A F1 (conv H A D F2) := by rw [hR]
    _ = conv H A (conv H A F1 D) F2 := (conv_assoc H A F1 D F2).symm
    _ = conv H A (convUnit H A) F2 := by rw [hL]
    _ = F2 := conv_unit_left H A F2
  exact congrFun (congrFun heq a) (c1, c2)


/-! ## Section 3: Part 1 — Coquasitriangular Hopf Algebras & Braided Monoidal Category -/

private theorem tensorCoact_isComod {R : CommRingData} (H : FinHopfAlg R) (V W : RightComod H) :
    IsRightComodCoact H (prodBasis V.basis W.basis) (tensorCoact V W) := by
  constructor
  · intro p q a b
    dsimp only [tensorCoact]
    rw [bSum_prod]
    have h1 : ∀ j1 j2,
        R.mul
          (bSum R H.basis (fun x1 => bSum R H.basis (fun y1 =>
            R.mul (R.mul (V.coact p.1 j1 x1) (W.coact p.2 j2 y1)) (H.mul x1 y1 b))))
          (bSum R H.basis (fun x2 => bSum R H.basis (fun y2 =>
            R.mul (R.mul (V.coact j1 q.1 x2) (W.coact j2 q.2 y2)) (H.mul x2 y2 a)))) =
        bSum R H.basis (fun x1 => bSum R H.basis (fun y1 =>
          bSum R H.basis (fun x2 => bSum R H.basis (fun y2 =>
            R.mul (R.mul (R.mul (V.coact p.1 j1 x1) (V.coact j1 q.1 x2))
                         (R.mul (W.coact p.2 j2 y1) (W.coact j2 q.2 y2)))
                  (R.mul (H.mul x2 y2 a) (H.mul x1 y1 b)))))) := by
      intro j1 j2
      rw [bSum_mul_right]; refine bSum_congr R H.basis (fun x1 => ?_)
      rw [bSum_mul_right]; refine bSum_congr R H.basis (fun y1 => ?_)
      rw [bSum_mul_left]; refine bSum_congr R H.basis (fun x2 => ?_)
      rw [bSum_mul_left]; refine bSum_congr R H.basis (fun y2 => ?_)
      rw [r_mul_four R (R.mul (V.coact p.1 j1 x1) (W.coact p.2 j2 y1)) (H.mul x1 y1 b)
                       (R.mul (V.coact j1 q.1 x2) (W.coact j2 q.2 y2)) (H.mul x2 y2 a)]
      rw [r_mul_four R (V.coact p.1 j1 x1) (W.coact p.2 j2 y1) (V.coact j1 q.1 x2) (W.coact j2 q.2 y2)]
      rw [R.mul_comm (H.mul x1 y1 b) (H.mul x2 y2 a)]
    rw [bSum_congr R V.basis (fun j1 => bSum_congr R W.basis (fun j2 => h1 j1 j2))]
    -- Bubble (j1, j2) inside (x1, y1, x2, y2)
    have hsw : ∀ (P : V.basis.Carrier → W.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → R.Carrier),
        bSum R V.basis (fun j1 => bSum R W.basis (fun j2 =>
          bSum R H.basis (fun x1 => bSum R H.basis (fun y1 =>
            bSum R H.basis (fun x2 => bSum R H.basis (fun y2 => P j1 j2 x1 y1 x2 y2)))))) =
        bSum R H.basis (fun x1 => bSum R H.basis (fun y1 =>
          bSum R H.basis (fun x2 => bSum R H.basis (fun y2 =>
            bSum R V.basis (fun j1 => bSum R W.basis (fun j2 => P j1 j2 x1 y1 x2 y2)))))) := by
      intro P
      have hj2 : ∀ j1,
          bSum R W.basis (fun j2 =>
            bSum R H.basis (fun x1 => bSum R H.basis (fun y1 =>
              bSum R H.basis (fun x2 => bSum R H.basis (fun y2 => P j1 j2 x1 y1 x2 y2))))) =
          bSum R H.basis (fun x1 => bSum R H.basis (fun y1 =>
            bSum R H.basis (fun x2 => bSum R H.basis (fun y2 =>
              bSum R W.basis (fun j2 => P j1 j2 x1 y1 x2 y2))))) := by
        intro j1
        rw [bSum_swap]; refine bSum_congr R H.basis (fun x1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun y1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun x2 => ?_)
        exact bSum_swap R W.basis H.basis _
      rw [bSum_congr R V.basis hj2]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun x1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun y1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun x2 => ?_)
      exact bSum_swap R V.basis H.basis _
    rw [hsw]
    -- Collapse j1, j2 using V.coassoc and W.coassoc
    have hj : ∀ x1 y1 x2 y2,
        bSum R V.basis (fun j1 => bSum R W.basis (fun j2 =>
          R.mul (R.mul (R.mul (V.coact p.1 j1 x1) (V.coact j1 q.1 x2))
                       (R.mul (W.coact p.2 j2 y1) (W.coact j2 q.2 y2)))
                (R.mul (H.mul x2 y2 a) (H.mul x1 y1 b)))) =
        bSum R H.basis (fun u => bSum R H.basis (fun v =>
          R.mul (R.mul (V.coact p.1 q.1 u) (W.coact p.2 q.2 v))
                (R.mul (R.mul (H.comul u x2 x1) (H.comul v y2 y1))
                       (R.mul (H.mul x2 y2 a) (H.mul x1 y1 b))))) := by
      intro x1 y1 x2 y2
      rw [bSum_congr R V.basis (fun j1 => (bSum_mul_right R W.basis _ _).symm), ← bSum_mul_right]
      rw [bSum_congr R V.basis (fun j1 => (bSum_mul_left R W.basis _ _).symm), ← bSum_mul_right]
      rw [V.coassoc p.1 q.1 x2 x1, W.coassoc p.2 q.2 y2 y1]
      rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun u => ?_)
      rw [bSum_mul_left, bSum_mul_right]; refine bSum_congr R H.basis (fun v => ?_)
      rw [r_mul_four R (V.coact p.1 q.1 u) (H.comul u x2 x1) (W.coact p.2 q.2 v) (H.comul v y2 y1)]
      exact R.mul_assoc _ _ _
    rw [bSum_congr R H.basis (fun x1 => bSum_congr R H.basis (fun y1 =>
      bSum_congr R H.basis (fun x2 => bSum_congr R H.basis (fun y2 => hj x1 y1 x2 y2))))]
    -- Bubble (u, v) outside (x1, y1, x2, y2), then reorder (x1, y1, x2, y2) -> (x2, x1, y2, y1) and apply H.comul_mul
    have huv : ∀ (Q : H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → R.Carrier),
        bSum R H.basis (fun x1 => bSum R H.basis (fun y1 =>
          bSum R H.basis (fun x2 => bSum R H.basis (fun y2 =>
            bSum R H.basis (fun u => bSum R H.basis (fun v => Q x1 y1 x2 y2 u v)))))) =
        bSum R H.basis (fun u => bSum R H.basis (fun v =>
          bSum R H.basis (fun x2 => bSum R H.basis (fun x1 =>
            bSum R H.basis (fun y2 => bSum R H.basis (fun y1 => Q x1 y1 x2 y2 u v)))))) := by
      intro Q
      have hv : ∀ x1 y1 x2 y2,
          bSum R H.basis (fun u => bSum R H.basis (fun v => Q x1 y1 x2 y2 u v)) =
          bSum R H.basis (fun u => bSum R H.basis (fun v => Q x1 y1 x2 y2 u v)) := fun _ _ _ _ => rfl
      -- Bubble u outside (x1, y1, x2, y2)
      rw [bSum_congr R H.basis (fun x1 => bSum_congr R H.basis (fun y1 =>
        bSum_congr R H.basis (fun x2 => bSum_swap R H.basis H.basis _)))]
      rw [bSum_congr R H.basis (fun x1 => bSum_congr R H.basis (fun y1 => bSum_swap R H.basis H.basis _))]
      rw [bSum_congr R H.basis (fun x1 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun u => ?_)
      -- Bubble v outside (x1, y1, x2, y2)
      rw [bSum_congr R H.basis (fun x1 => bSum_congr R H.basis (fun y1 =>
        bSum_congr R H.basis (fun x2 => bSum_swap R H.basis H.basis _)))]
      rw [bSum_congr R H.basis (fun x1 => bSum_congr R H.basis (fun y1 => bSum_swap R H.basis H.basis _))]
      rw [bSum_congr R H.basis (fun x1 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun v => ?_)
      -- Reorder (x1, y1, x2, y2) -> (x2, x1, y2, y1)
      rw [bSum_congr R H.basis (fun x1 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun x2 => ?_)
      refine bSum_congr R H.basis (fun x1 => ?_)
      exact bSum_swap R H.basis H.basis _
    rw [huv]
    -- Apply H.comul_mul on RHS:
    symm
    have hr : bSum R H.basis (fun c =>
        R.mul (bSum R H.basis (fun u => bSum R H.basis (fun v =>
          R.mul (R.mul (V.coact p.1 q.1 u) (W.coact p.2 q.2 v)) (H.mul u v c)))) (H.comul c a b)) =
        bSum R H.basis (fun u => bSum R H.basis (fun v =>
          R.mul (R.mul (V.coact p.1 q.1 u) (W.coact p.2 q.2 v))
            (bSum R H.basis (fun c => R.mul (H.mul u v c) (H.comul c a b))))) := by
      have hc : ∀ c,
          R.mul (bSum R H.basis (fun u => bSum R H.basis (fun v =>
            R.mul (R.mul (V.coact p.1 q.1 u) (W.coact p.2 q.2 v)) (H.mul u v c)))) (H.comul c a b) =
          bSum R H.basis (fun u => bSum R H.basis (fun v =>
            R.mul (R.mul (V.coact p.1 q.1 u) (W.coact p.2 q.2 v)) (R.mul (H.mul u v c) (H.comul c a b)))) := by
        intro c
        rw [bSum_mul_right]; refine bSum_congr R H.basis (fun u => ?_)
        rw [bSum_mul_right]; exact bSum_congr R H.basis (fun v => R.mul_assoc _ _ _)
      rw [bSum_congr R H.basis hc]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun u => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun v => ?_)
      exact (bSum_mul_left R H.basis _ _).symm
    rw [hr]
    refine bSum_congr R H.basis (fun u => bSum_congr R H.basis (fun v => ?_))
    rw [H.comul_mul u v a b, bSum_mul_left]
    refine bSum_congr R H.basis (fun x2 => ?_)
    rw [bSum_mul_left]; refine bSum_congr R H.basis (fun x1 => ?_)
    rw [bSum_mul_left]; refine bSum_congr R H.basis (fun y2 => ?_)
    rw [bSum_mul_left]
  · intro p q
    dsimp only [tensorCoact]
    have h1 : ∀ c,
        R.mul (bSum R H.basis (fun a => bSum R H.basis (fun b =>
          R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b)) (H.mul a b c)))) (H.counit c) =
        bSum R H.basis (fun a => bSum R H.basis (fun b =>
          R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b)) (R.mul (H.mul a b c) (H.counit c)))) := by
      intro c
      rw [bSum_mul_right]; refine bSum_congr R H.basis (fun a => ?_)
      rw [bSum_mul_right]; exact bSum_congr R H.basis (fun b => R.mul_assoc _ _ _)
    rw [bSum_congr R H.basis h1]
    rw [bSum_swap]
    have h2 : ∀ a,
        bSum R H.basis (fun c => bSum R H.basis (fun b =>
          R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b)) (R.mul (H.mul a b c) (H.counit c)))) =
        bSum R H.basis (fun b =>
          R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b))
            (bSum R H.basis (fun c => R.mul (H.mul a b c) (H.counit c)))) := by
      intro a
      rw [bSum_swap]
      exact bSum_congr R H.basis (fun b => (bSum_mul_left R H.basis _ _).symm)
    rw [bSum_congr R H.basis h2]
    rw [bSum_congr R H.basis (fun a => bSum_congr R H.basis (fun b => by
      rw [H.counit_mul a b, r_mul_four R (V.coact p.1 q.1 a) (W.coact p.2 q.2 b) (H.counit a) (H.counit b)]))]
    rw [bSum_congr R H.basis (fun a => (bSum_mul_left R H.basis _ _).symm), ← bSum_mul_right]
    rw [V.counit p.1 q.1, W.counit p.2 q.2, ← delta_prod]

private theorem braid_isComodHom {R : CommRingData} {H : FinHopfAlg R}
    (C : Coquasitriangular H) (V W : RightComod H) (p : (prodBasis V.basis W.basis).Carrier)
    (q : (prodBasis W.basis V.basis).Carrier) (c : H.basis.Carrier) :
    bSum R (prodBasis W.basis V.basis) (fun y => R.mul (braidMat C V W p y) (tensorCoact W V y q c)) =
    bSum R (prodBasis V.basis W.basis) (fun x => R.mul (tensorCoact V W p x c) (braidMat C V W x q)) := by
  have hL : bSum R (prodBasis W.basis V.basis) (fun y => R.mul (braidMat C V W p y) (tensorCoact W V y q c)) =
      bSum R H.basis (fun u => bSum R H.basis (fun v =>
        R.mul (R.mul (V.coact p.1 q.2 u) (W.coact p.2 q.1 v))
          (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2))
                    (R.mul (H.mul b1 a1 c) (C.r a2 b2))))))))) := by
    dsimp only [braidMat, tensorCoact]
    rw [bSum_prod]
    have h1 : ∀ y1 y2,
        R.mul
          (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (V.coact p.1 y2 a2) (W.coact p.2 y1 b2)) (C.r a2 b2))))
          (bSum R H.basis (fun b1 => bSum R H.basis (fun a1 =>
            R.mul (R.mul (W.coact y1 q.1 b1) (V.coact y2 q.2 a1)) (H.mul b1 a1 c)))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (V.coact y2 q.2 a1))
                         (R.mul (W.coact p.2 y1 b2) (W.coact y1 q.1 b1)))
                  (R.mul (H.mul b1 a1 c) (C.r a2 b2)))))) := by
      intro y1 y2
      rw [bSum_mul_right]
      have h2 : ∀ a2,
          bSum R H.basis (fun b2 =>
            R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (W.coact p.2 y1 b2)) (C.r a2 b2))
              (bSum R H.basis (fun b1 => bSum R H.basis (fun a1 =>
                R.mul (R.mul (W.coact y1 q.1 b1) (V.coact y2 q.2 a1)) (H.mul b1 a1 c))))) =
          bSum R H.basis (fun a1 => bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (V.coact y2 q.2 a1))
                         (R.mul (W.coact p.2 y1 b2) (W.coact y1 q.1 b1)))
                  (R.mul (H.mul b1 a1 c) (C.r a2 b2))))) := by
        intro a2
        have hb2 : ∀ b2,
            R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (W.coact p.2 y1 b2)) (C.r a2 b2))
              (bSum R H.basis (fun b1 => bSum R H.basis (fun a1 =>
                R.mul (R.mul (W.coact y1 q.1 b1) (V.coact y2 q.2 a1)) (H.mul b1 a1 c)))) =
            bSum R H.basis (fun b1 => bSum R H.basis (fun a1 =>
              R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (V.coact y2 q.2 a1))
                           (R.mul (W.coact p.2 y1 b2) (W.coact y1 q.1 b1)))
                    (R.mul (H.mul b1 a1 c) (C.r a2 b2)))) := by
          intro b2
          rw [bSum_mul_left]; refine bSum_congr R H.basis (fun b1 => ?_)
          rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a1 => ?_)
          rw [r_mul_four R (R.mul (V.coact p.1 y2 a2) (W.coact p.2 y1 b2)) (C.r a2 b2)
                           (R.mul (W.coact y1 q.1 b1) (V.coact y2 q.2 a1)) (H.mul b1 a1 c)]
          rw [R.mul_comm (W.coact y1 q.1 b1) (V.coact y2 q.2 a1)]
          rw [r_mul_four R (V.coact p.1 y2 a2) (W.coact p.2 y1 b2) (V.coact y2 q.2 a1) (W.coact y1 q.1 b1)]
          rw [R.mul_comm (C.r a2 b2) (H.mul b1 a1 c)]
        rw [bSum_congr R H.basis hb2]
        rw [bSum_congr R H.basis (fun b2 => bSum_swap R H.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        exact bSum_swap R H.basis H.basis _
      refine Eq.trans (bSum_congr R H.basis (fun a2 => (bSum_mul_right R H.basis _ _).trans (h2 a2))) ?_
      exact bSum_swap R H.basis H.basis _
    rw [bSum_congr R W.basis (fun y1 => bSum_congr R V.basis (fun y2 => h1 y1 y2))]
    -- Bubble (y1, y2) inside (a1, a2, b1, b2)
    have hsw : ∀ (P : W.basis.Carrier → V.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → R.Carrier),
        bSum R W.basis (fun y1 => bSum R V.basis (fun y2 =>
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P y1 y2 a1 a2 b1 b2)))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            bSum R W.basis (fun y1 => bSum R V.basis (fun y2 => P y1 y2 a1 a2 b1 b2)))))) := by
      intro P
      have hy2 : ∀ y1,
          bSum R V.basis (fun y2 =>
            bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
              bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P y1 y2 a1 a2 b1 b2))))) =
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              bSum R V.basis (fun y2 => P y1 y2 a1 a2 b1 b2))))) := by
        intro y1
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
        exact bSum_swap R V.basis H.basis _
      rw [bSum_congr R W.basis hy2]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
      exact bSum_swap R W.basis H.basis _
    rw [hsw]
    have hy : ∀ a1 a2 b1 b2,
        bSum R W.basis (fun y1 => bSum R V.basis (fun y2 =>
          R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (V.coact y2 q.2 a1))
                       (R.mul (W.coact p.2 y1 b2) (W.coact y1 q.1 b1)))
                (R.mul (H.mul b1 a1 c) (C.r a2 b2)))) =
        bSum R H.basis (fun u => bSum R H.basis (fun v =>
          R.mul (R.mul (V.coact p.1 q.2 u) (W.coact p.2 q.1 v))
                (R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2))
                       (R.mul (H.mul b1 a1 c) (C.r a2 b2))))) := by
      intro a1 a2 b1 b2
      rw [bSum_congr R W.basis (fun y1 => (bSum_mul_right R V.basis _ _).symm), ← bSum_mul_right]
      rw [bSum_congr R W.basis (fun y1 => (bSum_mul_right R V.basis _ _).symm), ← bSum_mul_left]
      rw [V.coassoc p.1 q.2 a1 a2, W.coassoc p.2 q.1 b1 b2]
      rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun u => ?_)
      rw [bSum_mul_left, bSum_mul_right]; refine bSum_congr R H.basis (fun v => ?_)
      rw [r_mul_four R (V.coact p.1 q.2 u) (H.comul u a1 a2) (W.coact p.2 q.1 v) (H.comul v b1 b2)]
      exact R.mul_assoc _ _ _
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => hy a1 a2 b1 b2))))]
    -- Bubble (u, v) outside (a1, a2, b1, b2)
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun u => ?_)
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun v => ?_)
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => (bSum_mul_left R H.basis _ _).symm)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => (bSum_mul_left R H.basis _ _).symm))]
    rw [bSum_congr R H.basis (fun a1 => (bSum_mul_left R H.basis _ _).symm)]
    exact (bSum_mul_left R H.basis _ _).symm
  have hR : bSum R (prodBasis V.basis W.basis) (fun x => R.mul (tensorCoact V W p x c) (braidMat C V W x q)) =
      bSum R H.basis (fun u => bSum R H.basis (fun v =>
        R.mul (R.mul (V.coact p.1 q.2 u) (W.coact p.2 q.1 v))
          (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2))
                    (R.mul (C.r a1 b1) (H.mul a2 b2 c))))))))) := by
    dsimp only [braidMat, tensorCoact]
    rw [bSum_prod]
    have h1 : ∀ x1 x2,
        R.mul
          (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (V.coact p.1 x1 a2) (W.coact p.2 x2 b2)) (H.mul a2 b2 c))))
          (bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
            R.mul (R.mul (V.coact x1 q.2 a1) (W.coact x2 q.1 b1)) (C.r a1 b1)))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (R.mul (V.coact p.1 x1 a2) (V.coact x1 q.2 a1))
                         (R.mul (W.coact p.2 x2 b2) (W.coact x2 q.1 b1)))
                  (R.mul (C.r a1 b1) (H.mul a2 b2 c)))))) := by
      intro x1 x2
      rw [bSum_mul_right]
      have h2 : ∀ a2,
          bSum R H.basis (fun b2 =>
            R.mul (R.mul (R.mul (V.coact p.1 x1 a2) (W.coact p.2 x2 b2)) (H.mul a2 b2 c))
              (bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
                R.mul (R.mul (V.coact x1 q.2 a1) (W.coact x2 q.1 b1)) (C.r a1 b1))))) =
          bSum R H.basis (fun a1 => bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (R.mul (V.coact p.1 x1 a2) (V.coact x1 q.2 a1))
                         (R.mul (W.coact p.2 x2 b2) (W.coact x2 q.1 b1)))
                  (R.mul (C.r a1 b1) (H.mul a2 b2 c))))) := by
        intro a2
        have hb2 : ∀ b2,
            R.mul (R.mul (R.mul (V.coact p.1 x1 a2) (W.coact p.2 x2 b2)) (H.mul a2 b2 c))
              (bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
                R.mul (R.mul (V.coact x1 q.2 a1) (W.coact x2 q.1 b1)) (C.r a1 b1)))) =
            bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
              R.mul (R.mul (R.mul (V.coact p.1 x1 a2) (V.coact x1 q.2 a1))
                           (R.mul (W.coact p.2 x2 b2) (W.coact x2 q.1 b1)))
                    (R.mul (C.r a1 b1) (H.mul a2 b2 c)))) := by
          intro b2
          rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a1 => ?_)
          rw [bSum_mul_left]; refine bSum_congr R H.basis (fun b1 => ?_)
          rw [r_mul_four R (R.mul (V.coact p.1 x1 a2) (W.coact p.2 x2 b2)) (H.mul a2 b2 c)
                           (R.mul (V.coact x1 q.2 a1) (W.coact x2 q.1 b1)) (C.r a1 b1)]
          rw [r_mul_four R (V.coact p.1 x1 a2) (W.coact p.2 x2 b2) (V.coact x1 q.2 a1) (W.coact x2 q.1 b1)]
          rw [R.mul_comm (H.mul a2 b2 c) (C.r a1 b1)]
        rw [bSum_congr R H.basis hb2]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        exact bSum_swap R H.basis H.basis _
      refine Eq.trans (bSum_congr R H.basis (fun a2 => (bSum_mul_right R H.basis _ _).trans (h2 a2))) ?_
      exact bSum_swap R H.basis H.basis _
    rw [bSum_congr R V.basis (fun x1 => bSum_congr R W.basis (fun x2 => h1 x1 x2))]
    have hsw : ∀ (P : V.basis.Carrier → W.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → R.Carrier),
        bSum R V.basis (fun x1 => bSum R W.basis (fun x2 =>
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P x1 x2 a1 a2 b1 b2)))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            bSum R V.basis (fun x1 => bSum R W.basis (fun x2 => P x1 x2 a1 a2 b1 b2)))))) := by
      intro P
      have hx2 : ∀ x1,
          bSum R W.basis (fun x2 =>
            bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
              bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P x1 x2 a1 a2 b1 b2))))) =
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              bSum R W.basis (fun x2 => P x1 x2 a1 a2 b1 b2))))) := by
        intro x1
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
        exact bSum_swap R W.basis H.basis _
      rw [bSum_congr R V.basis hx2]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
      exact bSum_swap R V.basis H.basis _
    rw [hsw]
    have hx : ∀ a1 a2 b1 b2,
        bSum R V.basis (fun x1 => bSum R W.basis (fun x2 =>
          R.mul (R.mul (R.mul (V.coact p.1 x1 a2) (V.coact x1 q.2 a1))
                       (R.mul (W.coact p.2 x2 b2) (W.coact x2 q.1 b1)))
                (R.mul (C.r a1 b1) (H.mul a2 b2 c)))) =
        bSum R H.basis (fun u => bSum R H.basis (fun v =>
          R.mul (R.mul (V.coact p.1 q.2 u) (W.coact p.2 q.1 v))
                (R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2))
                       (R.mul (C.r a1 b1) (H.mul a2 b2 c))))) := by
      intro a1 a2 b1 b2
      rw [bSum_congr R V.basis (fun x1 => (bSum_mul_right R W.basis _ _).symm), ← bSum_mul_right]
      rw [bSum_congr R V.basis (fun x1 => (bSum_mul_left R W.basis _ _).symm), ← bSum_mul_right]
      rw [V.coassoc p.1 q.2 a1 a2, W.coassoc p.2 q.1 b1 b2]
      rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun u => ?_)
      rw [bSum_mul_left, bSum_mul_right]; refine bSum_congr R H.basis (fun v => ?_)
      rw [r_mul_four R (V.coact p.1 q.2 u) (H.comul u a1 a2) (W.coact p.2 q.1 v) (H.comul v b1 b2)]
      exact R.mul_assoc _ _ _
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => hx a1 a2 b1 b2))))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun u => ?_)
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun v => ?_)
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => (bSum_mul_left R H.basis _ _).symm)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => (bSum_mul_left R H.basis _ _).symm))]
    rw [bSum_congr R H.basis (fun a1 => (bSum_mul_left R H.basis _ _).symm)]
    exact (bSum_mul_left R H.basis _ _).symm
  rw [hL, hR]
  refine bSum_congr R H.basis (fun u => bSum_congr R H.basis (fun v => ?_))
  rw [(C.quasi_comm u v c).symm]

private theorem braid_inv_gen {R : CommRingData} {H : FinHopfAlg R}
    (V W : RightComod H) (f g : H.basis.Carrier → H.basis.Carrier → R.Carrier)
    (hfg : ∀ u v,
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2))
                (R.mul (g a1 b1) (f a2 b2)))))) =
      R.mul (H.counit u) (H.counit v)) :
    ∀ p q : (prodBasis V.basis W.basis).Carrier,
      bSum R (prodBasis W.basis V.basis) (fun y =>
        R.mul
          (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (V.coact p.1 y.2 a2) (W.coact p.2 y.1 b2)) (f a2 b2))))
          (bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
            R.mul (R.mul (V.coact y.2 q.1 a1) (W.coact y.1 q.2 b1)) (g a1 b1))))) =
      delta R (prodBasis V.basis W.basis) p q := by
  intro p q
  rw [bSum_prod]
  have h1 : ∀ y1 y2,
      R.mul
        (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (V.coact p.1 y2 a2) (W.coact p.2 y1 b2)) (f a2 b2))))
        (bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
          R.mul (R.mul (V.coact y2 q.1 a1) (W.coact y1 q.2 b1)) (g a1 b1)))) =
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (V.coact y2 q.1 a1))
                       (R.mul (W.coact p.2 y1 b2) (W.coact y1 q.2 b1)))
                (R.mul (g a1 b1) (f a2 b2)))))) := by
    intro y1 y2
    rw [bSum_mul_right]
    have h2 : ∀ a2,
        bSum R H.basis (fun b2 =>
          R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (W.coact p.2 y1 b2)) (f a2 b2))
            (bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
              R.mul (R.mul (V.coact y2 q.1 a1) (W.coact y1 q.2 b1)) (g a1 b1))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (V.coact y2 q.1 a1))
                       (R.mul (W.coact p.2 y1 b2) (W.coact y1 q.2 b1)))
                (R.mul (g a1 b1) (f a2 b2))))) := by
      intro a2
      have hb2 : ∀ b2,
          R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (W.coact p.2 y1 b2)) (f a2 b2))
            (bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
              R.mul (R.mul (V.coact y2 q.1 a1) (W.coact y1 q.2 b1)) (g a1 b1)))) =
          bSum R H.basis (fun a1 => bSum R H.basis (fun b1 =>
            R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (V.coact y2 q.1 a1))
                         (R.mul (W.coact p.2 y1 b2) (W.coact y1 q.2 b1)))
                  (R.mul (g a1 b1) (f a2 b2)))) := by
        intro b2
        rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [bSum_mul_left]; refine bSum_congr R H.basis (fun b1 => ?_)
        rw [r_mul_four R (R.mul (V.coact p.1 y2 a2) (W.coact p.2 y1 b2)) (f a2 b2)
                         (R.mul (V.coact y2 q.1 a1) (W.coact y1 q.2 b1)) (g a1 b1)]
        rw [r_mul_four R (V.coact p.1 y2 a2) (W.coact p.2 y1 b2) (V.coact y2 q.1 a1) (W.coact y1 q.2 b1)]
        rw [R.mul_comm (f a2 b2) (g a1 b1)]
      rw [bSum_congr R H.basis hb2]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      exact bSum_swap R H.basis H.basis _
    refine Eq.trans (bSum_congr R H.basis (fun a2 => (bSum_mul_right R H.basis _ _).trans (h2 a2))) ?_
    exact bSum_swap R H.basis H.basis _
  rw [bSum_congr R W.basis (fun y1 => bSum_congr R V.basis (fun y2 => h1 y1 y2))]
  have hsw : ∀ (P : W.basis.Carrier → V.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → R.Carrier),
      bSum R W.basis (fun y1 => bSum R V.basis (fun y2 =>
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P y1 y2 a1 a2 b1 b2)))))) =
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          bSum R W.basis (fun y1 => bSum R V.basis (fun y2 => P y1 y2 a1 a2 b1 b2)))))) := by
    intro P
    have hy2 : ∀ y1,
        bSum R V.basis (fun y2 =>
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P y1 y2 a1 a2 b1 b2))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            bSum R V.basis (fun y2 => P y1 y2 a1 a2 b1 b2))))) := by
      intro y1
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
      exact bSum_swap R V.basis H.basis _
    rw [bSum_congr R W.basis hy2]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
    exact bSum_swap R W.basis H.basis _
  rw [hsw]
  have hy : ∀ a1 a2 b1 b2,
      bSum R W.basis (fun y1 => bSum R V.basis (fun y2 =>
        R.mul (R.mul (R.mul (V.coact p.1 y2 a2) (V.coact y2 q.1 a1))
                     (R.mul (W.coact p.2 y1 b2) (W.coact y1 q.2 b1)))
              (R.mul (g a1 b1) (f a2 b2)))) =
      bSum R H.basis (fun u => bSum R H.basis (fun v =>
        R.mul (R.mul (V.coact p.1 q.1 u) (W.coact p.2 q.2 v))
              (R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2))
                     (R.mul (g a1 b1) (f a2 b2))))) := by
    intro a1 a2 b1 b2
    rw [bSum_congr R W.basis (fun y1 => (bSum_mul_right R V.basis _ _).symm), ← bSum_mul_right]
    rw [bSum_congr R W.basis (fun y1 => (bSum_mul_right R V.basis _ _).symm), ← bSum_mul_left]
    rw [V.coassoc p.1 q.1 a1 a2, W.coassoc p.2 q.2 b1 b2]
    rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun u => ?_)
    rw [bSum_mul_left, bSum_mul_right]; refine bSum_congr R H.basis (fun v => ?_)
    rw [r_mul_four R (V.coact p.1 q.1 u) (H.comul u a1 a2) (W.coact p.2 q.2 v) (H.comul v b1 b2)]
    exact R.mul_assoc _ _ _
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
    bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => hy a1 a2 b1 b2))))]
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
    bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
  rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
  rw [bSum_swap]
  have huv : ∀ u,
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => bSum R H.basis (fun v =>
          R.mul (R.mul (V.coact p.1 q.1 u) (W.coact p.2 q.2 v))
                (R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2)) (R.mul (g a1 b1) (f a2 b2)))))))) =
      bSum R H.basis (fun v =>
        R.mul (R.mul (V.coact p.1 q.1 u) (W.coact p.2 q.2 v)) (R.mul (H.counit u) (H.counit v))) := by
    intro u
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun v => ?_)
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => (bSum_mul_left R H.basis _ _).symm)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => (bSum_mul_left R H.basis _ _).symm))]
    rw [bSum_congr R H.basis (fun a1 => (bSum_mul_left R H.basis _ _).symm), ← bSum_mul_left]
    rw [hfg u v]
  rw [bSum_congr R H.basis huv]
  rw [bSum_congr R H.basis (fun u => bSum_congr R H.basis (fun v =>
    r_mul_four R (V.coact p.1 q.1 u) (W.coact p.2 q.2 v) (H.counit u) (H.counit v)))]
  rw [bSum_congr R H.basis (fun u => (bSum_mul_left R H.basis _ _).symm), ← bSum_mul_right]
  rw [V.counit p.1 q.1, W.counit p.2 q.2, ← delta_prod]

private theorem braid_inv_left {R : CommRingData} {H : FinHopfAlg R}
    (C : Coquasitriangular H) (V W : RightComod H) :
    matMul R (braidInvMat C V W) (braidMat C V W) = matId R (prodBasis V.basis W.basis) := by
  funext p q
  exact braid_inv_gen V W C.r C.rInv C.r_inv_left p q

private theorem braid_inv_right {R : CommRingData} {H : FinHopfAlg R}
    (C : Coquasitriangular H) (V W : RightComod H) :
    matMul R (braidMat C V W) (braidInvMat C V W) = matId R (prodBasis W.basis V.basis) := by
  funext p q
  have hfg : ∀ u v,
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2))
                (R.mul (C.r b1 a1) (C.rInv b2 a2)))))) =
      R.mul (H.counit u) (H.counit v) := by
    intro u v
    rw [R.mul_comm (H.counit u) (H.counit v), ← C.r_inv_right v u]
    -- LHS has (a1, a2, b1, b2) -> reorder to (b1, b2, a1, a2)
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun b2 => ?_)
    refine bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => ?_))
    rw [R.mul_comm (H.comul u a1 a2) (H.comul v b1 b2)]
  have hmain := braid_inv_gen W V (fun b a => C.rInv a b) (fun b a => C.r a b) hfg p q
  dsimp only [matMul, braidMat, braidInvMat, matId]
  rw [← hmain]
  refine bSum_congr R (prodBasis V.basis W.basis) (fun y => ?_)
  have hl : (bSum R H.basis fun a => bSum R H.basis fun b =>
      R.mul (R.mul (V.coact p.2 y.1 a) (W.coact p.1 y.2 b)) (C.rInv a b)) =
      (bSum R H.basis fun b => bSum R H.basis fun a =>
        R.mul (R.mul (W.coact p.1 y.2 b) (V.coact p.2 y.1 a)) (C.rInv a b)) := by
    rw [bSum_swap]
    exact bSum_congr R H.basis (fun b => bSum_congr R H.basis (fun a => by rw [R.mul_comm (V.coact p.2 y.1 a)]))
  have hr : (bSum R H.basis fun a => bSum R H.basis fun b =>
      R.mul (R.mul (V.coact y.1 q.2 a) (W.coact y.2 q.1 b)) (C.r a b)) =
      (bSum R H.basis fun b => bSum R H.basis fun a =>
        R.mul (R.mul (W.coact y.2 q.1 b) (V.coact y.1 q.2 a)) (C.r a b)) := by
    rw [bSum_swap]
    exact bSum_congr R H.basis (fun b => bSum_congr R H.basis (fun a => by rw [R.mul_comm (V.coact y.1 q.2 a)]))
  rw [hl, hr]

private theorem braid_natural {R : CommRingData} {H : FinHopfAlg R}
    (C : Coquasitriangular H) (V V' W W' : RightComod H)
    (f : V.basis.Carrier → V'.basis.Carrier → R.Carrier)
    (g : W.basis.Carrier → W'.basis.Carrier → R.Carrier)
    (hf : IsComodHom V V' f) (hg : IsComodHom W W' g) :
    matMul R (braidMat C V' W') (tensorMat R f g) =
    matMul R (tensorMat R g f) (braidMat C V W) := by
  funext p q
  dsimp only [matMul, braidMat, tensorMat]
  rw [bSum_prod, bSum_prod]
  calc bSum R V'.basis (fun x1 => bSum R W'.basis (fun x2 =>
          R.mul (R.mul (f p.1 x1) (g p.2 x2))
            (bSum R H.basis (fun a => bSum R H.basis (fun b =>
              R.mul (R.mul (V'.coact x1 q.2 a) (W'.coact x2 q.1 b)) (C.r a b))))))
      = bSum R H.basis (fun a => bSum R H.basis (fun b =>
          R.mul (R.mul (bSum R V'.basis (fun x1 => R.mul (f p.1 x1) (V'.coact x1 q.2 a)))
                       (bSum R W'.basis (fun x2 => R.mul (g p.2 x2) (W'.coact x2 q.1 b)))) (C.r a b))) := by
        have h1 : ∀ x1 x2,
            R.mul (R.mul (f p.1 x1) (g p.2 x2))
              (bSum R H.basis (fun a => bSum R H.basis (fun b =>
                R.mul (R.mul (V'.coact x1 q.2 a) (W'.coact x2 q.1 b)) (C.r a b)))) =
            bSum R H.basis (fun a => bSum R H.basis (fun b =>
              R.mul (R.mul (R.mul (f p.1 x1) (V'.coact x1 q.2 a))
                           (R.mul (g p.2 x2) (W'.coact x2 q.1 b))) (C.r a b))) := by
          intro x1 x2
          rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a => ?_)
          rw [bSum_mul_left]; refine bSum_congr R H.basis (fun b => ?_)
          rw [← R.mul_assoc, r_mul_four R (f p.1 x1) (g p.2 x2) (V'.coact x1 q.2 a) (W'.coact x2 q.1 b)]
        rw [bSum_congr R V'.basis (fun x1 => bSum_congr R W'.basis (fun x2 => h1 x1 x2))]
        rw [bSum_congr R V'.basis (fun x1 => bSum_swap R W'.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a => ?_)
        rw [bSum_congr R V'.basis (fun x1 => bSum_swap R W'.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun b => ?_)
        rw [bSum_congr R V'.basis (fun x1 => (bSum_mul_right R W'.basis _ _).symm), ← bSum_mul_right]
        rw [bSum_congr R V'.basis (fun x1 => (bSum_mul_left R W'.basis _ _).symm), ← bSum_mul_right]
    _ = bSum R H.basis (fun a => bSum R H.basis (fun b =>
          R.mul (R.mul (bSum R V.basis (fun l1 => R.mul (V.coact p.1 l1 a) (f l1 q.2)))
                       (bSum R W.basis (fun l2 => R.mul (W.coact p.2 l2 b) (g l2 q.1)))) (C.r a b))) := by
        refine bSum_congr R H.basis (fun a => bSum_congr R H.basis (fun b => ?_))
        rw [hf p.1 q.2 a, hg p.2 q.1 b]
    _ = bSum R W.basis (fun y1 => bSum R V.basis (fun y2 =>
          R.mul (bSum R H.basis (fun a => bSum R H.basis (fun b =>
            R.mul (R.mul (V.coact p.1 y2 a) (W.coact p.2 y1 b)) (C.r a b))))
            (R.mul (g y1 q.1) (f y2 q.2)))) := by
        symm
        have h2 : ∀ y1 y2,
            R.mul (bSum R H.basis (fun a => bSum R H.basis (fun b =>
              R.mul (R.mul (V.coact p.1 y2 a) (W.coact p.2 y1 b)) (C.r a b))))
              (R.mul (g y1 q.1) (f y2 q.2)) =
            bSum R H.basis (fun a => bSum R H.basis (fun b =>
              R.mul (R.mul (R.mul (V.coact p.1 y2 a) (f y2 q.2))
                           (R.mul (W.coact p.2 y1 b) (g y1 q.1))) (C.r a b))) := by
          intro y1 y2
          rw [bSum_mul_right]; refine bSum_congr R H.basis (fun a => ?_)
          rw [bSum_mul_right]; refine bSum_congr R H.basis (fun b => ?_)
          rw [R.mul_assoc, R.mul_comm (C.r a b), ← R.mul_assoc]
          rw [R.mul_comm (g y1 q.1) (f y2 q.2)]
          rw [r_mul_four R (V.coact p.1 y2 a) (W.coact p.2 y1 b) (f y2 q.2) (g y1 q.1)]
        rw [bSum_congr R W.basis (fun y1 => bSum_congr R V.basis (fun y2 => h2 y1 y2))]
        rw [bSum_congr R W.basis (fun y1 => bSum_swap R V.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a => ?_)
        rw [bSum_congr R W.basis (fun y1 => bSum_swap R V.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun b => ?_)
        rw [bSum_swap]
        rw [bSum_congr R V.basis (fun y2 => (bSum_mul_right R W.basis _ _).symm), ← bSum_mul_right]
        rw [bSum_congr R V.basis (fun y2 => (bSum_mul_left R W.basis _ _).symm), ← bSum_mul_right]

private theorem braid_hex1 {R : CommRingData} {H : FinHopfAlg R}
    (C : Coquasitriangular H) (U V W : RightComod H)
    (p : (prodBasis (prodBasis U.basis V.basis) W.basis).Carrier)
    (q : (prodBasis W.basis (prodBasis U.basis V.basis)).Carrier) :
    bSum R H.basis (fun a => bSum R H.basis (fun b =>
      R.mul (R.mul (tensorCoact U V p.1 q.2 a) (W.coact p.2 q.1 b)) (C.r a b))) =
    matMul R (assocMat R W.basis U.basis V.basis)
      (matMul R (tensorMat R (braidMat C U W) (matId R V.basis))
        (matMul R (assocInvMat R U.basis W.basis V.basis)
          (matMul R (tensorMat R (matId R U.basis) (braidMat C V W))
            (assocMat R U.basis V.basis W.basis)))) p q := by
  -- Simplify RHS using assocMat lemmas
  rw [matMul_assocMat_left]
  have hr1 : matMul R (tensorMat R (braidMat C U W) (matId R V.basis))
      (matMul R (assocInvMat R U.basis W.basis V.basis)
        (matMul R (tensorMat R (matId R U.basis) (braidMat C V W))
          (assocMat R U.basis V.basis W.basis))) p ((q.1, q.2.1), q.2.2) =
      bSum R W.basis (fun w =>
        R.mul (braidMat C V W (p.1.2, p.2) (w, q.2.2)) (braidMat C U W (p.1.1, w) (q.1, q.2.1))) := by
    change bSum R (prodBasis (prodBasis U.basis W.basis) V.basis) (fun y =>
      R.mul (matMul R (assocInvMat R U.basis W.basis V.basis)
        (matMul R (tensorMat R (matId R U.basis) (braidMat C V W))
          (assocMat R U.basis V.basis W.basis)) p y)
        (tensorMat R (braidMat C U W) (matId R V.basis) y ((q.1, q.2.1), q.2.2))) = _
    rw [bSum_congr R (prodBasis (prodBasis U.basis W.basis) V.basis) (fun y => congrArg (fun z => R.mul z _)
      ((matMul_assocInvMat_left R (matMul R (tensorMat R (matId R U.basis) (braidMat C V W)) (assocMat R U.basis V.basis W.basis)) p y).trans
       (matMul_assocMat_right R (tensorMat R (matId R U.basis) (braidMat C V W)) p (y.1.1, (y.1.2, y.2)))))]
    rw [bSum_prod]
    have hre : ∀ (uw : (prodBasis U.basis W.basis).Carrier) (v : V.basis.Carrier),
        R.mul (tensorMat R (matId R U.basis) (braidMat C V W) (p.1.1, (p.1.2, p.2)) (uw.1, (uw.2, v)))
              (tensorMat R (braidMat C U W) (matId R V.basis) (uw, v) ((q.1, q.2.1), q.2.2)) =
        R.mul (R.mul (R.mul (delta R U.basis p.1.1 uw.1) (braidMat C V W (p.1.2, p.2) (uw.2, v)))
                     (braidMat C U W uw (q.1, q.2.1)))
              (delta R V.basis v q.2.2) := by
      intro uw v
      dsimp only [tensorMat, matId]
      exact (R.mul_assoc _ _ _).symm
    rw [bSum_congr R (prodBasis U.basis W.basis) (fun uw => bSum_congr R V.basis (fun v => hre uw v))]
    rw [bSum_congr R (prodBasis U.basis W.basis) (fun uw =>
      bSum_delta_mul_left R V.basis q.2.2 (fun v =>
        R.mul (R.mul (delta R U.basis p.1.1 uw.1) (braidMat C V W (p.1.2, p.2) (uw.2, v)))
              (braidMat C U W uw (q.1, q.2.1))))]
    rw [bSum_prod]
    have hu : ∀ u,
        bSum R W.basis (fun w =>
          R.mul (R.mul (delta R U.basis p.1.1 u) (braidMat C V W (p.1.2, p.2) (w, q.2.2)))
                (braidMat C U W (u, w) (q.1, q.2.1))) =
        R.mul (delta R U.basis p.1.1 u)
          (bSum R W.basis (fun w =>
            R.mul (braidMat C V W (p.1.2, p.2) (w, q.2.2)) (braidMat C U W (u, w) (q.1, q.2.1)))) := by
      intro u
      rw [bSum_congr R W.basis (fun w => R.mul_assoc _ _ _), ← bSum_mul_left]
    rw [bSum_congr R U.basis hu]
    exact bSum_delta_symm_mul_right R U.basis p.1.1 (fun u =>
      bSum R W.basis (fun w =>
        R.mul (braidMat C V W (p.1.2, p.2) (w, q.2.2)) (braidMat C U W (u, w) (q.1, q.2.1))))
  rw [hr1]
  -- Now compare LHS and RHS
  dsimp only [tensorCoact, braidMat]
  calc bSum R H.basis (fun a => bSum R H.basis (fun b =>
          R.mul (R.mul (bSum R H.basis (fun x => bSum R H.basis (fun y =>
            R.mul (R.mul (U.coact p.1.1 q.2.1 x) (V.coact p.1.2 q.2.2 y)) (H.mul x y a)))) (W.coact p.2 q.1 b)) (C.r a b)))
      = bSum R H.basis (fun x => bSum R H.basis (fun y => bSum R H.basis (fun b =>
          R.mul (R.mul (U.coact p.1.1 q.2.1 x) (R.mul (V.coact p.1.2 q.2.2 y) (W.coact p.2 q.1 b)))
            (bSum R H.basis (fun a => R.mul (H.mul x y a) (C.r a b)))))) := by
        have h1 : ∀ a b,
            R.mul (R.mul (bSum R H.basis (fun x => bSum R H.basis (fun y =>
              R.mul (R.mul (U.coact p.1.1 q.2.1 x) (V.coact p.1.2 q.2.2 y)) (H.mul x y a)))) (W.coact p.2 q.1 b)) (C.r a b) =
            bSum R H.basis (fun x => bSum R H.basis (fun y =>
              R.mul (R.mul (U.coact p.1.1 q.2.1 x) (R.mul (V.coact p.1.2 q.2.2 y) (W.coact p.2 q.1 b)))
                    (R.mul (H.mul x y a) (C.r a b)))) := by
          intro a b
          rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun x => ?_)
          rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun y => ?_)
          simp only [R.mul_assoc]
          apply congrArg (R.mul (U.coact p.1.1 q.2.1 x))
          apply congrArg (R.mul (V.coact p.1.2 q.2.2 y))
          rw [r_mul_left_comm R (H.mul x y a) (W.coact p.2 q.1 b)]
        rw [bSum_congr R H.basis (fun a => bSum_congr R H.basis (fun b => h1 a b))]
        rw [bSum_congr R H.basis (fun a => bSum_swap R H.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun x => ?_)
        rw [bSum_congr R H.basis (fun a => bSum_swap R H.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun y => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun b => ?_)
        exact (bSum_mul_left R H.basis _ _).symm
    _ = bSum R H.basis (fun x => bSum R H.basis (fun y =>
          bSum R H.basis (fun c1 => bSum R H.basis (fun c2 =>
            R.mul (R.mul (U.coact p.1.1 q.2.1 x) (V.coact p.1.2 q.2.2 y))
              (R.mul (bSum R H.basis (fun b => R.mul (W.coact p.2 q.1 b) (H.comul b c1 c2)))
                     (R.mul (C.r x c1) (C.r y c2))))))) := by
        refine bSum_congr R H.basis (fun x => bSum_congr R H.basis (fun y => ?_))
        have hb : ∀ b,
            R.mul (R.mul (U.coact p.1.1 q.2.1 x) (R.mul (V.coact p.1.2 q.2.2 y) (W.coact p.2 q.1 b)))
              (bSum R H.basis (fun a => R.mul (H.mul x y a) (C.r a b))) =
            bSum R H.basis (fun c1 => bSum R H.basis (fun c2 =>
              R.mul (R.mul (U.coact p.1.1 q.2.1 x) (V.coact p.1.2 q.2.2 y))
                (R.mul (R.mul (W.coact p.2 q.1 b) (H.comul b c1 c2)) (R.mul (C.r x c1) (C.r y c2))))) := by
          intro b
          rw [C.r_mul_left x y b, bSum_mul_left]
          refine bSum_congr R H.basis (fun c1 => ?_)
          rw [bSum_mul_left]; refine bSum_congr R H.basis (fun c2 => ?_)
          simp only [R.mul_assoc]
        rw [bSum_congr R H.basis hb]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun c1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun c2 => ?_)
        rw [bSum_congr R H.basis (fun b => (R.mul_assoc _ _ _).symm), ← bSum_mul_right]
        rw [← bSum_mul_left, R.mul_assoc]
    _ = bSum R W.basis (fun w =>
          R.mul (bSum R H.basis (fun y => bSum R H.basis (fun c2 =>
                  R.mul (R.mul (V.coact p.1.2 q.2.2 y) (W.coact p.2 w c2)) (C.r y c2))))
                (bSum R H.basis (fun x => bSum R H.basis (fun c1 =>
                  R.mul (R.mul (U.coact p.1.1 q.2.1 x) (W.coact w q.1 c1)) (C.r x c1))))) := by
        symm
        have hw : ∀ w,
            R.mul (bSum R H.basis (fun y => bSum R H.basis (fun c2 =>
                    R.mul (R.mul (V.coact p.1.2 q.2.2 y) (W.coact p.2 w c2)) (C.r y c2))))
                  (bSum R H.basis (fun x => bSum R H.basis (fun c1 =>
                    R.mul (R.mul (U.coact p.1.1 q.2.1 x) (W.coact w q.1 c1)) (C.r x c1)))) =
            bSum R H.basis (fun x => bSum R H.basis (fun y =>
              bSum R H.basis (fun c1 => bSum R H.basis (fun c2 =>
                R.mul (R.mul (U.coact p.1.1 q.2.1 x) (V.coact p.1.2 q.2.2 y))
                  (R.mul (R.mul (W.coact p.2 w c2) (W.coact w q.1 c1)) (R.mul (C.r x c1) (C.r y c2))))))) := by
          intro w
          rw [R.mul_comm, bSum_mul_right]; refine bSum_congr R H.basis (fun x => ?_)
          rw [bSum_mul_right]
          have hc1 : ∀ c1,
              R.mul (R.mul (R.mul (U.coact p.1.1 q.2.1 x) (W.coact w q.1 c1)) (C.r x c1))
                (bSum R H.basis (fun y => bSum R H.basis (fun c2 =>
                  R.mul (R.mul (V.coact p.1.2 q.2.2 y) (W.coact p.2 w c2)) (C.r y c2)))) =
              bSum R H.basis (fun y => bSum R H.basis (fun c2 =>
                R.mul (R.mul (U.coact p.1.1 q.2.1 x) (V.coact p.1.2 q.2.2 y))
                  (R.mul (R.mul (W.coact p.2 w c2) (W.coact w q.1 c1)) (R.mul (C.r x c1) (C.r y c2))))) := by
            intro c1
            rw [bSum_mul_left]; refine bSum_congr R H.basis (fun y => ?_)
            rw [bSum_mul_left]; refine bSum_congr R H.basis (fun c2 => ?_)
            rw [r_mul_four R (R.mul (U.coact p.1.1 q.2.1 x) (W.coact w q.1 c1)) (C.r x c1)
                             (R.mul (V.coact p.1.2 q.2.2 y) (W.coact p.2 w c2)) (C.r y c2)]
            rw [r_mul_four R (U.coact p.1.1 q.2.1 x) (W.coact w q.1 c1) (V.coact p.1.2 q.2.2 y) (W.coact p.2 w c2)]
            rw [R.mul_comm (W.coact w q.1 c1) (W.coact p.2 w c2), R.mul_assoc]
          rw [bSum_congr R H.basis hc1]
          exact bSum_swap R H.basis H.basis _
        rw [bSum_congr R W.basis hw]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun x => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun y => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun c1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun c2 => ?_)
        rw [bSum_congr R W.basis (fun w => (R.mul_assoc _ _ _).symm), ← bSum_mul_right]
        rw [← bSum_mul_left, W.coassoc p.2 q.1 c1 c2, R.mul_assoc]

private theorem braid_hex2 {R : CommRingData} {H : FinHopfAlg R}
    (C : Coquasitriangular H) (U V W : RightComod H)
    (p : (prodBasis U.basis (prodBasis V.basis W.basis)).Carrier)
    (q : (prodBasis (prodBasis V.basis W.basis) U.basis).Carrier) :
    bSum R H.basis (fun a => bSum R H.basis (fun b =>
      R.mul (R.mul (U.coact p.1 q.2 a) (tensorCoact V W p.2 q.1 b)) (C.r a b))) =
    matMul R (assocInvMat R V.basis W.basis U.basis)
      (matMul R (tensorMat R (matId R V.basis) (braidMat C U W))
        (matMul R (assocMat R V.basis U.basis W.basis)
          (matMul R (tensorMat R (braidMat C U V) (matId R W.basis))
            (assocInvMat R U.basis V.basis W.basis)))) p q := by
  rw [matMul_assocInvMat_left]
  have hr1 : matMul R (tensorMat R (matId R V.basis) (braidMat C U W))
      (matMul R (assocMat R V.basis U.basis W.basis)
        (matMul R (tensorMat R (braidMat C U V) (matId R W.basis))
          (assocInvMat R U.basis V.basis W.basis))) p (q.1.1, (q.1.2, q.2)) =
      bSum R U.basis (fun u =>
        R.mul (braidMat C U V (p.1, p.2.1) (q.1.1, u)) (braidMat C U W (u, p.2.2) (q.1.2, q.2))) := by
    change bSum R (prodBasis V.basis (prodBasis U.basis W.basis)) (fun y =>
      R.mul (matMul R (assocMat R V.basis U.basis W.basis)
        (matMul R (tensorMat R (braidMat C U V) (matId R W.basis))
          (assocInvMat R U.basis V.basis W.basis)) p y)
        (tensorMat R (matId R V.basis) (braidMat C U W) y (q.1.1, (q.1.2, q.2)))) = _
    rw [bSum_congr R (prodBasis V.basis (prodBasis U.basis W.basis)) (fun y => congrArg (fun z => R.mul z _)
      ((matMul_assocMat_left R (matMul R (tensorMat R (braidMat C U V) (matId R W.basis)) (assocInvMat R U.basis V.basis W.basis)) p y).trans
       (matMul_assocInvMat_right R (tensorMat R (braidMat C U V) (matId R W.basis)) p ((y.1, y.2.1), y.2.2))))]
    rw [bSum_prod]
    have hv : ∀ v,
        bSum R (prodBasis U.basis W.basis) (fun uw =>
          R.mul (tensorMat R (braidMat C U V) (matId R W.basis) ((p.1, p.2.1), p.2.2) ((v, uw.1), uw.2))
                (tensorMat R (matId R V.basis) (braidMat C U W) (v, uw) (q.1.1, (q.1.2, q.2)))) =
        R.mul (delta R V.basis v q.1.1)
          (bSum R U.basis (fun u =>
            R.mul (braidMat C U V (p.1, p.2.1) (v, u)) (braidMat C U W (u, p.2.2) (q.1.2, q.2)))) := by
      intro v
      rw [bSum_prod]
      have hre : ∀ u w,
          R.mul (tensorMat R (braidMat C U V) (matId R W.basis) ((p.1, p.2.1), p.2.2) ((v, u), w))
                (tensorMat R (matId R V.basis) (braidMat C U W) (v, (u, w)) (q.1.1, (q.1.2, q.2))) =
          R.mul (delta R V.basis v q.1.1)
            (R.mul (R.mul (braidMat C U V (p.1, p.2.1) (v, u)) (delta R W.basis p.2.2 w))
                   (braidMat C U W (u, w) (q.1.2, q.2))) := by
        intro u w
        dsimp only [tensorMat, matId]
        rw [r_mul_left_comm R _ (delta R V.basis v q.1.1)]
      rw [bSum_congr R U.basis (fun u => bSum_congr R W.basis (fun w => hre u w))]
      rw [bSum_congr R U.basis (fun u => (bSum_mul_left R W.basis _ _).symm), ← bSum_mul_left]
      apply congrArg (R.mul (delta R V.basis v q.1.1))
      refine bSum_congr R U.basis (fun u => ?_)
      rw [bSum_congr R W.basis (fun w => R.mul_assoc _ _ _), ← bSum_mul_left]
      apply congrArg (R.mul (braidMat C U V (p.1, p.2.1) (v, u)))
      exact bSum_delta_symm_mul_right R W.basis p.2.2 (fun w => braidMat C U W (u, w) (q.1.2, q.2))
    rw [bSum_congr R V.basis hv]
    exact bSum_delta_mul_right R V.basis q.1.1 (fun v =>
      bSum R U.basis (fun u =>
        R.mul (braidMat C U V (p.1, p.2.1) (v, u)) (braidMat C U W (u, p.2.2) (q.1.2, q.2))))
  rw [hr1]
  dsimp only [tensorCoact, braidMat]
  calc bSum R H.basis (fun a => bSum R H.basis (fun b =>
          R.mul (R.mul (U.coact p.1 q.2 a)
            (bSum R H.basis (fun y => bSum R H.basis (fun z =>
              R.mul (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z)) (H.mul y z b))))) (C.r a b)))
      = bSum R H.basis (fun y => bSum R H.basis (fun z => bSum R H.basis (fun a =>
          R.mul (R.mul (U.coact p.1 q.2 a) (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z)))
            (bSum R H.basis (fun b => R.mul (H.mul y z b) (C.r a b)))))) := by
        have h1 : ∀ a b,
            R.mul (R.mul (U.coact p.1 q.2 a)
              (bSum R H.basis (fun y => bSum R H.basis (fun z =>
                R.mul (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z)) (H.mul y z b))))) (C.r a b) =
            bSum R H.basis (fun y => bSum R H.basis (fun z =>
              R.mul (R.mul (U.coact p.1 q.2 a) (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z)))
                    (R.mul (H.mul y z b) (C.r a b)))) := by
          intro a b
          rw [bSum_mul_left, bSum_mul_right]; refine bSum_congr R H.basis (fun y => ?_)
          rw [bSum_mul_left, bSum_mul_right]; refine bSum_congr R H.basis (fun z => ?_)
          simp only [R.mul_assoc]
        rw [bSum_congr R H.basis (fun a => bSum_congr R H.basis (fun b => h1 a b))]
        rw [bSum_congr R H.basis (fun a => bSum_swap R H.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun y => ?_)
        rw [bSum_congr R H.basis (fun a => bSum_swap R H.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun z => ?_)
        refine bSum_congr R H.basis (fun a => ?_)
        exact (bSum_mul_left R H.basis _ _).symm
    _ = bSum R H.basis (fun y => bSum R H.basis (fun z =>
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            R.mul (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z))
              (R.mul (bSum R H.basis (fun a => R.mul (U.coact p.1 q.2 a) (H.comul a a1 a2)))
                     (R.mul (C.r a1 z) (C.r a2 y))))))) := by
        refine bSum_congr R H.basis (fun y => bSum_congr R H.basis (fun z => ?_))
        have ha : ∀ a,
            R.mul (R.mul (U.coact p.1 q.2 a) (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z)))
              (bSum R H.basis (fun b => R.mul (H.mul y z b) (C.r a b))) =
            bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
              R.mul (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z))
                (R.mul (R.mul (U.coact p.1 q.2 a) (H.comul a a1 a2)) (R.mul (C.r a1 z) (C.r a2 y))))) := by
          intro a
          rw [C.r_mul_right a y z, bSum_mul_left]
          refine bSum_congr R H.basis (fun a1 => ?_)
          rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a2 => ?_)
          rw [R.mul_comm (U.coact p.1 q.2 a), R.mul_assoc, ← R.mul_assoc (U.coact p.1 q.2 a)]
        rw [bSum_congr R H.basis ha]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
        rw [bSum_congr R H.basis (fun a => (R.mul_assoc _ _ _).symm), ← bSum_mul_right]
        rw [← bSum_mul_left, R.mul_assoc]
    _ = bSum R U.basis (fun u =>
          R.mul (bSum R H.basis (fun a2 => bSum R H.basis (fun y =>
                  R.mul (R.mul (U.coact p.1 u a2) (V.coact p.2.1 q.1.1 y)) (C.r a2 y))))
                (bSum R H.basis (fun a1 => bSum R H.basis (fun z =>
                  R.mul (R.mul (U.coact u q.2 a1) (W.coact p.2.2 q.1.2 z)) (C.r a1 z))))) := by
        symm
        have hu : ∀ u,
            R.mul (bSum R H.basis (fun a2 => bSum R H.basis (fun y =>
                    R.mul (R.mul (U.coact p.1 u a2) (V.coact p.2.1 q.1.1 y)) (C.r a2 y))))
                  (bSum R H.basis (fun a1 => bSum R H.basis (fun z =>
                    R.mul (R.mul (U.coact u q.2 a1) (W.coact p.2.2 q.1.2 z)) (C.r a1 z)))) =
            bSum R H.basis (fun y => bSum R H.basis (fun z =>
              bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
                R.mul (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z))
                  (R.mul (R.mul (U.coact p.1 u a2) (U.coact u q.2 a1)) (R.mul (C.r a1 z) (C.r a2 y))))))) := by
          intro u
          rw [bSum_swap]
          rw [bSum_mul_right]; refine bSum_congr R H.basis (fun y => ?_)
          rw [bSum_mul_right]
          have h2 : ∀ a2,
              R.mul (R.mul (R.mul (U.coact p.1 u a2) (V.coact p.2.1 q.1.1 y)) (C.r a2 y))
                (bSum R H.basis (fun a1 => bSum R H.basis (fun z =>
                  R.mul (R.mul (U.coact u q.2 a1) (W.coact p.2.2 q.1.2 z)) (C.r a1 z)))) =
              bSum R H.basis (fun z => bSum R H.basis (fun a1 =>
                R.mul (R.mul (V.coact p.2.1 q.1.1 y) (W.coact p.2.2 q.1.2 z))
                  (R.mul (R.mul (U.coact p.1 u a2) (U.coact u q.2 a1)) (R.mul (C.r a1 z) (C.r a2 y))))) := by
            intro a2
            rw [bSum_swap, bSum_mul_left]; refine bSum_congr R H.basis (fun z => ?_)
            rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a1 => ?_)
            rw [r_mul_four R (R.mul (U.coact p.1 u a2) (V.coact p.2.1 q.1.1 y)) (C.r a2 y)
                             (R.mul (U.coact u q.2 a1) (W.coact p.2.2 q.1.2 z)) (C.r a1 z)]
            rw [r_mul_four R (U.coact p.1 u a2) (V.coact p.2.1 q.1.1 y) (U.coact u q.2 a1) (W.coact p.2.2 q.1.2 z)]
            rw [R.mul_comm (R.mul (U.coact p.1 u a2) (U.coact u q.2 a1)), R.mul_comm (C.r a2 y) (C.r a1 z)]
            exact R.mul_assoc _ _ _
          rw [bSum_congr R H.basis h2]
          rw [bSum_swap]; refine bSum_congr R H.basis (fun z => ?_)
          exact bSum_swap R H.basis H.basis _
        rw [bSum_congr R U.basis hu]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun y => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun z => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
        rw [bSum_congr R U.basis (fun u => (R.mul_assoc _ _ _).symm), ← bSum_mul_right]
        rw [← bSum_mul_left, U.coassoc p.1 q.2 a1 a2, R.mul_assoc]

private theorem braid_yang_baxter {R : CommRingData} {H : FinHopfAlg R}
    (C : Coquasitriangular H) (U V W : RightComod H) :
    matMul R
      (matMul R (tensorMat R (braidMat C V W) (matId R U.basis))
        (matMul R (assocInvMat R V.basis W.basis U.basis)
          (matMul R (tensorMat R (matId R V.basis) (braidMat C U W))
            (assocMat R V.basis U.basis W.basis))))
      (tensorMat R (braidMat C U V) (matId R W.basis)) =
    matMul R (assocInvMat R W.basis V.basis U.basis)
      (matMul R (tensorMat R (matId R W.basis) (braidMat C U V))
        (matMul R (assocMat R W.basis U.basis V.basis)
          (matMul R (tensorMat R (braidMat C U W) (matId R V.basis))
            (matMul R (assocInvMat R U.basis W.basis V.basis)
              (matMul R (tensorMat R (matId R U.basis) (braidMat C V W))
                (assocMat R U.basis V.basis W.basis)))))) := by
  let UV : RightComod H := {
    basis := prodBasis U.basis V.basis
    coact := tensorCoact U V
    coassoc := (tensorCoact_isComod H U V).1
    counit := (tensorCoact_isComod H U V).2
  }
  let VU : RightComod H := {
    basis := prodBasis V.basis U.basis
    coact := tensorCoact V U
    coassoc := (tensorCoact_isComod H V U).1
    counit := (tensorCoact_isComod H V U).2
  }
  have hUV_hom : IsComodHom UV VU (braidMat C U V) := fun p q c => braid_isComodHom C U V p q c
  have hW_id : IsComodHom W W (matId R W.basis) := fun i k a => by
    dsimp only [matId]
    rw [bSum_delta_symm_mul_right R W.basis i (fun j => W.coact j k a)]
    rw [bSum_delta_mul_left R W.basis k (fun l => W.coact i l a)]
  have hnat := braid_natural C UV VU W W (braidMat C U V) (matId R W.basis) hUV_hom hW_id
  have hhex1 : braidMat C UV W =
      matMul R (assocMat R W.basis U.basis V.basis)
        (matMul R (tensorMat R (braidMat C U W) (matId R V.basis))
          (matMul R (assocInvMat R U.basis W.basis V.basis)
            (matMul R (tensorMat R (matId R U.basis) (braidMat C V W))
              (assocMat R U.basis V.basis W.basis)))) := by
    funext p q; exact braid_hex1 C U V W p q
  have hhex2 : braidMat C VU W =
      matMul R (assocMat R W.basis V.basis U.basis)
        (matMul R (tensorMat R (braidMat C V W) (matId R U.basis))
          (matMul R (assocInvMat R V.basis W.basis U.basis)
            (matMul R (tensorMat R (matId R V.basis) (braidMat C U W))
              (assocMat R V.basis U.basis W.basis)))) := by
    funext p q; exact braid_hex1 C V U W p q
  have hL := congrArg (matMul R (assocInvMat R W.basis V.basis U.basis)) hnat
  rw [hhex2, hhex1] at hL
  have hcancel : ∀ {B0 B1 B2 B3 : FinBasis}
      (M : B0.Carrier → (prodBasis (prodBasis B1 B2) B3).Carrier → R.Carrier),
      matMul R (assocInvMat R B1 B2 B3) (matMul R (assocMat R B1 B2 B3) M) = M := by
    intro B0 B1 B2 B3 M
    funext p q
    exact (matMul_assocInvMat_left R (matMul R (assocMat R B1 B2 B3) M) p q).trans
      (matMul_assocMat_left R M p (q.1.1, (q.1.2, q.2)))
  rw [← matMul_assoc, ← matMul_assoc, hcancel] at hL
  rw [matMul_assoc] at hL
  exact hL

/-! ## Section 4: Part 2 — Coribbon Hopf Algebras & Ribbon Category -/

private theorem unitCoact_isComod {R : CommRingData} (H : FinHopfAlg R) :
    IsRightComodCoact H unitBasis (unitCoact H) := by
  constructor
  · intro i k a b
    dsimp only [unitCoact]
    rw [H.comul_unit, R.mul_comm]
    dsimp only [bSum, unitBasis]
    simp only [listSum]
    exact r_add_zero R _
  · intro i j
    cases i; cases j
    dsimp only [unitCoact, delta, unitBasis]
    rw [if_pos rfl, H.counit_unit]

private theorem twist_unit {R : CommRingData} {H : FinHopfAlg R}
    {C : Coquasitriangular H} (K : Coribbon C) :
    twistOfCoact K (unitCoact H) = matId R unitBasis := by
  funext i j
  cases i; cases j
  dsimp only [twistOfCoact, unitCoact, matId, delta, unitBasis]
  rw [if_pos rfl, K.s_unit]

private theorem twist_isComodHom {R : CommRingData} {H : FinHopfAlg R}
    {C : Coquasitriangular H} (K : Coribbon C) (V : RightComod H) :
    IsComodHom V V (twistMat K V) := by
  intro i k a
  dsimp only [twistMat]
  calc bSum R V.basis (fun j => R.mul (bSum R H.basis (fun b => R.mul (V.coact i j b) (K.s b))) (V.coact j k a))
      = bSum R H.basis (fun b => R.mul (bSum R V.basis (fun j => R.mul (V.coact i j b) (V.coact j k a))) (K.s b)) := by
        rw [bSum_congr R V.basis (fun j => bSum_mul_right R H.basis _ _), bSum_swap]
        refine bSum_congr R H.basis (fun b => ?_)
        rw [bSum_mul_right]
        exact bSum_congr R V.basis (fun j => by rw [R.mul_assoc, R.mul_comm (K.s b), ← R.mul_assoc])
    _ = bSum R H.basis (fun c => R.mul (V.coact i k c) (bSum R H.basis (fun b => R.mul (H.comul c a b) (K.s b)))) := by
        rw [bSum_congr R H.basis (fun b => by rw [V.coassoc i k a b, bSum_mul_right])]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun c => ?_)
        rw [bSum_congr R H.basis (fun b => R.mul_assoc _ _ _), ← bSum_mul_left]
    _ = bSum R H.basis (fun c => R.mul (V.coact i k c) (bSum R H.basis (fun b => R.mul (H.comul c b a) (K.s b)))) := by
        refine bSum_congr R H.basis (fun c => congrArg (R.mul _) (K.s_cocentral c a).symm)
    _ = bSum R H.basis (fun b => R.mul (bSum R V.basis (fun l => R.mul (V.coact i l a) (V.coact l k b))) (K.s b)) := by
        rw [bSum_congr R H.basis (fun c => bSum_mul_left R H.basis _ _), bSum_swap]
        refine bSum_congr R H.basis (fun b => ?_)
        rw [bSum_congr R H.basis (fun c => (R.mul_assoc _ _ _).symm), ← bSum_mul_right, V.coassoc i k b a]
    _ = bSum R V.basis (fun l => R.mul (V.coact i l a) (bSum R H.basis (fun b => R.mul (V.coact l k b) (K.s b)))) := by
        rw [bSum_congr R H.basis (fun b => bSum_mul_right R V.basis _ _), bSum_swap]
        refine bSum_congr R V.basis (fun l => ?_)
        rw [bSum_congr R H.basis (fun b => R.mul_assoc _ _ _), ← bSum_mul_left]

private theorem twist_inv_gen {R : CommRingData} {H : FinHopfAlg R}
    (V : RightComod H) (f g : H.basis.Carrier → R.Carrier)
    (hfg : ∀ c, bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
      R.mul (H.comul c a1 a2) (R.mul (g a1) (f a2)))) = H.counit c) :
    matMul R (fun i j => bSum R H.basis (fun a => R.mul (V.coact i j a) (g a)))
             (fun i j => bSum R H.basis (fun a => R.mul (V.coact i j a) (f a))) =
    matId R V.basis := by
  funext i k
  dsimp only [matMul, matId]
  calc bSum R V.basis (fun j =>
          R.mul (bSum R H.basis (fun a2 => R.mul (V.coact i j a2) (f a2)))
                (bSum R H.basis (fun a1 => R.mul (V.coact j k a1) (g a1))))
      = bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          R.mul (bSum R V.basis (fun j => R.mul (V.coact i j a2) (V.coact j k a1)))
                (R.mul (g a1) (f a2)))) := by
        have h1 : ∀ j,
            R.mul (bSum R H.basis (fun a2 => R.mul (V.coact i j a2) (f a2)))
                  (bSum R H.basis (fun a1 => R.mul (V.coact j k a1) (g a1))) =
            bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
              R.mul (R.mul (V.coact i j a2) (V.coact j k a1)) (R.mul (g a1) (f a2)))) := by
          intro j
          rw [bSum_mul_right, bSum_swap]
          have h2 : ∀ a2,
              R.mul (R.mul (V.coact i j a2) (f a2))
                (bSum R H.basis (fun a1 => R.mul (V.coact j k a1) (g a1))) =
              bSum R H.basis (fun a1 => R.mul (R.mul (V.coact i j a2) (V.coact j k a1)) (R.mul (g a1) (f a2))) := by
            intro a2
            rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a1 => ?_)
            rw [r_mul_four R (V.coact i j a2) (f a2) (V.coact j k a1) (g a1), R.mul_comm (f a2) (g a1)]
          rw [bSum_swap, bSum_congr R H.basis h2, bSum_swap]
        rw [bSum_congr R V.basis h1]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
        exact (bSum_mul_right R V.basis _ _).symm
    _ = bSum R H.basis (fun c => R.mul (V.coact i k c)
          (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            R.mul (H.comul c a1 a2) (R.mul (g a1) (f a2)))))) := by
        rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => by
          rw [V.coassoc i k a1 a2, bSum_mul_right]))]
        rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
        rw [bSum_swap]; refine bSum_congr R H.basis (fun c => ?_)
        rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => R.mul_assoc _ _ _))]
        rw [bSum_congr R H.basis (fun a1 => (bSum_mul_left R H.basis _ _).symm), ← bSum_mul_left]
    _ = delta R V.basis i k := by
        rw [bSum_congr R H.basis (fun c => congrArg (R.mul _) (hfg c))]
        exact V.counit i k

private theorem twist_inv_left {R : CommRingData} {H : FinHopfAlg R}
    {C : Coquasitriangular H} (K : Coribbon C) (V : RightComod H) :
    matMul R (twistInvMat K V) (twistMat K V) = matId R V.basis :=
  twist_inv_gen V K.s K.sInv K.s_inv_left

private theorem twist_inv_right {R : CommRingData} {H : FinHopfAlg R}
    {C : Coquasitriangular H} (K : Coribbon C) (V : RightComod H) :
    matMul R (twistMat K V) (twistInvMat K V) = matId R V.basis :=
  twist_inv_gen V K.sInv K.s K.s_inv_right

private theorem dualCoact_isComod {R : CommRingData} {H : FinHopfAlg R} (V : RightComod H) :
    IsRightComodCoact H V.basis (dualCoact V) := by
  constructor
  · intro i k a b
    dsimp only [dualCoact]
    calc bSum R V.basis (fun j =>
            R.mul (bSum R H.basis (fun x => R.mul (V.coact j i x) (H.antipode x b)))
                  (bSum R H.basis (fun y => R.mul (V.coact k j y) (H.antipode y a))))
        = bSum R H.basis (fun x => bSum R H.basis (fun y =>
            R.mul (bSum R V.basis (fun j => R.mul (V.coact k j y) (V.coact j i x)))
                  (R.mul (H.antipode y a) (H.antipode x b)))) := by
          have h1 : ∀ j,
              R.mul (bSum R H.basis (fun x => R.mul (V.coact j i x) (H.antipode x b)))
                    (bSum R H.basis (fun y => R.mul (V.coact k j y) (H.antipode y a))) =
              bSum R H.basis (fun x => bSum R H.basis (fun y =>
                R.mul (R.mul (V.coact k j y) (V.coact j i x)) (R.mul (H.antipode y a) (H.antipode x b)))) := by
            intro j
            rw [bSum_mul_right]; refine bSum_congr R H.basis (fun x => ?_)
            rw [bSum_mul_left]; refine bSum_congr R H.basis (fun y => ?_)
            rw [r_mul_four R (V.coact j i x) (H.antipode x b) (V.coact k j y) (H.antipode y a)]
            rw [R.mul_comm (V.coact j i x) (V.coact k j y), R.mul_comm (H.antipode x b) (H.antipode y a)]
          rw [bSum_congr R V.basis h1]
          rw [bSum_swap]; refine bSum_congr R H.basis (fun x => ?_)
          rw [bSum_swap]; refine bSum_congr R H.basis (fun y => ?_)
          exact (bSum_mul_right R V.basis _ _).symm
      _ = bSum R H.basis (fun u => R.mul (V.coact k i u)
            (bSum R H.basis (fun x => bSum R H.basis (fun y =>
              R.mul (H.comul u x y) (R.mul (H.antipode y a) (H.antipode x b)))))) := by
          rw [bSum_congr R H.basis (fun x => bSum_congr R H.basis (fun y => by
            rw [V.coassoc k i x y, bSum_mul_right]))]
          rw [bSum_congr R H.basis (fun x => bSum_swap R H.basis H.basis _)]
          rw [bSum_swap]; refine bSum_congr R H.basis (fun u => ?_)
          rw [bSum_congr R H.basis (fun x => bSum_congr R H.basis (fun y => R.mul_assoc _ _ _))]
          rw [bSum_congr R H.basis (fun x => (bSum_mul_left R H.basis _ _).symm), ← bSum_mul_left]
      _ = bSum R H.basis (fun u => R.mul (V.coact k i u)
            (bSum R H.basis (fun c => R.mul (H.antipode u c) (H.comul c a b)))) := by
          refine bSum_congr R H.basis (fun u => congrArg (R.mul _) (antipode_comul H u a b).symm)
      _ = bSum R H.basis (fun c =>
            R.mul (bSum R H.basis (fun u => R.mul (V.coact k i u) (H.antipode u c))) (H.comul c a b)) := by
          rw [bSum_congr R H.basis (fun u => bSum_mul_left R H.basis _ _), bSum_swap]
          refine bSum_congr R H.basis (fun c => ?_)
          rw [bSum_congr R H.basis (fun u => (R.mul_assoc _ _ _).symm), ← bSum_mul_right]
  · intro i j
    dsimp only [dualCoact]
    calc bSum R H.basis (fun c => R.mul (bSum R H.basis (fun a => R.mul (V.coact j i a) (H.antipode a c))) (H.counit c))
        = bSum R H.basis (fun a => R.mul (V.coact j i a) (bSum R H.basis (fun c => R.mul (H.antipode a c) (H.counit c)))) := by
          rw [bSum_congr R H.basis (fun c => bSum_mul_right R H.basis _ _), bSum_swap]
          refine bSum_congr R H.basis (fun a => ?_)
          rw [bSum_congr R H.basis (fun c => R.mul_assoc _ _ _), ← bSum_mul_left]
      _ = bSum R H.basis (fun a => R.mul (V.coact j i a) (H.counit a)) :=
          bSum_congr R H.basis (fun a => congrArg (R.mul _) (antipode_counit H a))
      _ = delta R V.basis i j := by rw [V.counit j i, delta_symm]

private theorem twist_dual {R : CommRingData} {H : FinHopfAlg R}
    {C : Coquasitriangular H} (K : Coribbon C) (V : RightComod H) :
    twistOfCoact K (dualCoact V) = matTranspose (twistMat K V) := by
  funext i j
  dsimp only [twistOfCoact, dualCoact, matTranspose, twistMat]
  calc bSum R H.basis (fun c => R.mul (bSum R H.basis (fun a => R.mul (V.coact j i a) (H.antipode a c))) (K.s c))
      = bSum R H.basis (fun a => R.mul (V.coact j i a) (bSum R H.basis (fun c => R.mul (H.antipode a c) (K.s c)))) := by
        rw [bSum_congr R H.basis (fun c => bSum_mul_right R H.basis _ _), bSum_swap]
        refine bSum_congr R H.basis (fun a => ?_)
        rw [bSum_congr R H.basis (fun c => R.mul_assoc _ _ _), ← bSum_mul_left]
    _ = bSum R H.basis (fun a => R.mul (V.coact j i a) (K.s a)) :=
        bSum_congr R H.basis (fun a => congrArg (R.mul _) (K.s_antipode a))

private theorem twist_natural {R : CommRingData} {H : FinHopfAlg R}
    {C : Coquasitriangular H} (K : Coribbon C) (V W : RightComod H)
    (f : V.basis.Carrier → W.basis.Carrier → R.Carrier) (hf : IsComodHom V W f) :
    matMul R (twistMat K W) f = matMul R f (twistMat K V) := by
  funext i k
  dsimp only [matMul, twistMat]
  calc bSum R W.basis (fun j => R.mul (f i j) (bSum R H.basis (fun a => R.mul (W.coact j k a) (K.s a))))
      = bSum R H.basis (fun a => R.mul (bSum R W.basis (fun j => R.mul (f i j) (W.coact j k a))) (K.s a)) := by
        rw [bSum_congr R W.basis (fun j => bSum_mul_left R H.basis _ _), bSum_swap]
        refine bSum_congr R H.basis (fun a => ?_)
        rw [bSum_congr R W.basis (fun j => (R.mul_assoc _ _ _).symm), ← bSum_mul_right]
    _ = bSum R H.basis (fun a => R.mul (bSum R V.basis (fun l => R.mul (V.coact i l a) (f l k))) (K.s a)) :=
        bSum_congr R H.basis (fun a => congrArg (fun z => R.mul z (K.s a)) (hf i k a))
    _ = bSum R V.basis (fun l => R.mul (bSum R H.basis (fun a => R.mul (V.coact i l a) (K.s a))) (f l k)) := by
        rw [bSum_congr R H.basis (fun a => bSum_mul_right R V.basis _ _), bSum_swap]
        refine bSum_congr R V.basis (fun l => ?_)
        rw [bSum_mul_right]
        refine bSum_congr R H.basis (fun a => ?_)
        rw [R.mul_assoc, R.mul_comm (f l k) (K.s a), ← R.mul_assoc]

private theorem braidSq_mat {R : CommRingData} {H : FinHopfAlg R}
    (C : Coquasitriangular H) (V W : RightComod H) (x q : (prodBasis V.basis W.basis).Carrier) :
    matMul R (braidMat C W V) (braidMat C V W) x q =
    bSum R H.basis (fun u => bSum R H.basis (fun v =>
      R.mul (R.mul (V.coact x.1 q.1 u) (W.coact x.2 q.2 v)) (braidSqForm C u v))) := by
  dsimp only [matMul, braidMat, braidSqForm]
  rw [bSum_prod]
  have h1 : ∀ y1 y2,
      R.mul
        (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (V.coact x.1 y2 a2) (W.coact x.2 y1 b2)) (C.r a2 b2))))
        (bSum R H.basis (fun b1 => bSum R H.basis (fun a1 =>
          R.mul (R.mul (W.coact y1 q.2 b1) (V.coact y2 q.1 a1)) (C.r b1 a1)))) =
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (R.mul (V.coact x.1 y2 a2) (V.coact y2 q.1 a1))
                       (R.mul (W.coact x.2 y1 b2) (W.coact y1 q.2 b1)))
                (R.mul (C.r b1 a1) (C.r a2 b2)))))) := by
    intro y1 y2
    rw [bSum_mul_right]
    have h2 : ∀ a2,
        bSum R H.basis (fun b2 =>
          R.mul (R.mul (R.mul (V.coact x.1 y2 a2) (W.coact x.2 y1 b2)) (C.r a2 b2))
            (bSum R H.basis (fun b1 => bSum R H.basis (fun a1 =>
              R.mul (R.mul (W.coact y1 q.2 b1) (V.coact y2 q.1 a1)) (C.r b1 a1))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (R.mul (V.coact x.1 y2 a2) (V.coact y2 q.1 a1))
                       (R.mul (W.coact x.2 y1 b2) (W.coact y1 q.2 b1)))
                (R.mul (C.r b1 a1) (C.r a2 b2))))) := by
      intro a2
      have hb2 : ∀ b2,
          R.mul (R.mul (R.mul (V.coact x.1 y2 a2) (W.coact x.2 y1 b2)) (C.r a2 b2))
            (bSum R H.basis (fun b1 => bSum R H.basis (fun a1 =>
              R.mul (R.mul (W.coact y1 q.2 b1) (V.coact y2 q.1 a1)) (C.r b1 a1)))) =
          bSum R H.basis (fun b1 => bSum R H.basis (fun a1 =>
            R.mul (R.mul (R.mul (V.coact x.1 y2 a2) (V.coact y2 q.1 a1))
                         (R.mul (W.coact x.2 y1 b2) (W.coact y1 q.2 b1)))
                  (R.mul (C.r b1 a1) (C.r a2 b2)))) := by
        intro b2
        rw [bSum_mul_left]; refine bSum_congr R H.basis (fun b1 => ?_)
        rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [r_mul_four R (R.mul (V.coact x.1 y2 a2) (W.coact x.2 y1 b2)) (C.r a2 b2)
                         (R.mul (W.coact y1 q.2 b1) (V.coact y2 q.1 a1)) (C.r b1 a1)]
        rw [R.mul_comm (W.coact y1 q.2 b1) (V.coact y2 q.1 a1)]
        rw [r_mul_four R (V.coact x.1 y2 a2) (W.coact x.2 y1 b2) (V.coact y2 q.1 a1) (W.coact y1 q.2 b1)]
        rw [R.mul_comm (C.r a2 b2) (C.r b1 a1)]
      rw [bSum_congr R H.basis hb2]
      rw [bSum_congr R H.basis (fun b2 => bSum_swap R H.basis H.basis _)]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      exact bSum_swap R H.basis H.basis _
    refine Eq.trans (bSum_congr R H.basis (fun a2 => (bSum_mul_right R H.basis _ _).trans (h2 a2))) ?_
    exact bSum_swap R H.basis H.basis _
  rw [bSum_congr R W.basis (fun y1 => bSum_congr R V.basis (fun y2 => h1 y1 y2))]
  have hsw : ∀ (P : W.basis.Carrier → V.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → R.Carrier),
      bSum R W.basis (fun y1 => bSum R V.basis (fun y2 =>
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P y1 y2 a1 a2 b1 b2)))))) =
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          bSum R W.basis (fun y1 => bSum R V.basis (fun y2 => P y1 y2 a1 a2 b1 b2)))))) := by
    intro P
    have hy2 : ∀ y1,
        bSum R V.basis (fun y2 =>
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P y1 y2 a1 a2 b1 b2))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            bSum R V.basis (fun y2 => P y1 y2 a1 a2 b1 b2))))) := by
      intro y1
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
      exact bSum_swap R V.basis H.basis _
    rw [bSum_congr R W.basis hy2]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
    exact bSum_swap R W.basis H.basis _
  rw [hsw]
  have hy : ∀ a1 a2 b1 b2,
      bSum R W.basis (fun y1 => bSum R V.basis (fun y2 =>
        R.mul (R.mul (R.mul (V.coact x.1 y2 a2) (V.coact y2 q.1 a1))
                     (R.mul (W.coact x.2 y1 b2) (W.coact y1 q.2 b1)))
              (R.mul (C.r b1 a1) (C.r a2 b2)))) =
      bSum R H.basis (fun u => bSum R H.basis (fun v =>
        R.mul (R.mul (V.coact x.1 q.1 u) (W.coact x.2 q.2 v))
              (R.mul (R.mul (H.comul u a1 a2) (H.comul v b1 b2))
                     (R.mul (C.r b1 a1) (C.r a2 b2))))) := by
    intro a1 a2 b1 b2
    rw [bSum_congr R W.basis (fun y1 => (bSum_mul_right R V.basis _ _).symm), ← bSum_mul_right]
    rw [bSum_congr R W.basis (fun y1 => (bSum_mul_right R V.basis _ _).symm), ← bSum_mul_left]
    rw [V.coassoc x.1 q.1 a1 a2, W.coassoc x.2 q.2 b1 b2]
    rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun u => ?_)
    rw [bSum_mul_left, bSum_mul_right]; refine bSum_congr R H.basis (fun v => ?_)
    rw [r_mul_four R (V.coact x.1 q.1 u) (H.comul u a1 a2) (W.coact x.2 q.2 v) (H.comul v b1 b2)]
    exact R.mul_assoc _ _ _
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
    bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => hy a1 a2 b1 b2))))]
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
    bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
  rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
  rw [bSum_swap]; refine bSum_congr R H.basis (fun u => ?_)
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
    bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
  rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
  rw [bSum_swap]; refine bSum_congr R H.basis (fun v => ?_)
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
    bSum_congr R H.basis (fun b1 => (bSum_mul_left R H.basis _ _).symm)))]
  rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => (bSum_mul_left R H.basis _ _).symm))]
  rw [bSum_congr R H.basis (fun a1 => (bSum_mul_left R H.basis _ _).symm)]
  exact (bSum_mul_left R H.basis _ _).symm

private theorem twist_balancing {R : CommRingData} {H : FinHopfAlg R}
    {C : Coquasitriangular H} (K : Coribbon C) (V W : RightComod H) :
    twistOfCoact K (tensorCoact V W) =
    matMul R (matMul R (braidMat C W V) (braidMat C V W))
      (tensorMat R (twistMat K V) (twistMat K W)) := by
  funext p q
  -- Expand LHS
  have hL : twistOfCoact K (tensorCoact V W) p q =
      bSum R H.basis (fun a => bSum R H.basis (fun b =>
        R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b))
          (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
                    (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2))))))))) := by
    dsimp only [twistOfCoact, tensorCoact]
    calc bSum R H.basis (fun k => R.mul (bSum R H.basis (fun a => bSum R H.basis (fun b =>
            R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b)) (H.mul a b k)))) (K.s k))
        = bSum R H.basis (fun a => bSum R H.basis (fun b =>
            R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b))
              (bSum R H.basis (fun k => R.mul (H.mul a b k) (K.s k))))) := by
          have hk : ∀ k,
              R.mul (bSum R H.basis (fun a => bSum R H.basis (fun b =>
                R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b)) (H.mul a b k)))) (K.s k) =
              bSum R H.basis (fun a => bSum R H.basis (fun b =>
                R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b)) (R.mul (H.mul a b k) (K.s k)))) := by
            intro k
            rw [bSum_mul_right]; refine bSum_congr R H.basis (fun a => ?_)
            rw [bSum_mul_right]; exact bSum_congr R H.basis (fun b => R.mul_assoc _ _ _)
          rw [bSum_congr R H.basis hk]
          rw [bSum_swap]; refine bSum_congr R H.basis (fun a => ?_)
          rw [bSum_swap]; refine bSum_congr R H.basis (fun b => ?_)
          exact (bSum_mul_left R H.basis _ _).symm
      _ = _ := by
          refine bSum_congr R H.basis (fun a => bSum_congr R H.basis (fun b => ?_))
          rw [K.s_mul a b]
  -- Expand RHS
  have hR : matMul R (matMul R (braidMat C W V) (braidMat C V W))
        (tensorMat R (twistMat K V) (twistMat K W)) p q =
      bSum R H.basis (fun a => bSum R H.basis (fun b =>
        R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b))
          (bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              R.mul (R.mul (H.comul a a2 a1) (H.comul b b2 b1))
                    (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2))))))))) := by
    change bSum R (prodBasis V.basis W.basis) (fun x =>
      R.mul (tensorMat R (twistMat K V) (twistMat K W) p x)
            (matMul R (braidMat C W V) (braidMat C V W) x q)) = _
    rw [bSum_congr R (prodBasis V.basis W.basis) (fun x => congrArg (R.mul _) (braidSq_mat C V W x q))]
    dsimp only [tensorMat, twistMat]
    rw [bSum_prod]
    have h1 : ∀ x1 x2,
        R.mul
          (R.mul (bSum R H.basis (fun a1 => R.mul (V.coact p.1 x1 a1) (K.s a1)))
                 (bSum R H.basis (fun b1 => R.mul (W.coact p.2 x2 b1) (K.s b1))))
          (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (V.coact x1 q.1 a2) (W.coact x2 q.2 b2)) (braidSqForm C a2 b2)))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (R.mul (V.coact p.1 x1 a1) (V.coact x1 q.1 a2))
                         (R.mul (W.coact p.2 x2 b1) (W.coact x2 q.2 b2)))
                  (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2)))))) := by
      intro x1 x2
      rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun a1 => ?_)
      have hmid : R.mul (R.mul (R.mul (V.coact p.1 x1 a1) (K.s a1)) (bSum R H.basis (fun b1 => R.mul (W.coact p.2 x2 b1) (K.s b1))))
            (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 => R.mul (R.mul (V.coact x1 q.1 a2) (W.coact x2 q.2 b2)) (braidSqForm C a2 b2)))) =
          bSum R H.basis (fun b1 =>
            R.mul (R.mul (R.mul (V.coact p.1 x1 a1) (K.s a1)) (R.mul (W.coact p.2 x2 b1) (K.s b1)))
              (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 => R.mul (R.mul (V.coact x1 q.1 a2) (W.coact x2 q.2 b2)) (braidSqForm C a2 b2))))) := by
        rw [bSum_mul_left (f := fun b1 => R.mul (W.coact p.2 x2 b1) (K.s b1)), bSum_mul_right]
      rw [hmid]
      have hb1 : ∀ b1,
          R.mul (R.mul (R.mul (V.coact p.1 x1 a1) (K.s a1)) (R.mul (W.coact p.2 x2 b1) (K.s b1)))
            (bSum R H.basis (fun a2 => bSum R H.basis (fun b2 =>
              R.mul (R.mul (V.coact x1 q.1 a2) (W.coact x2 q.2 b2)) (braidSqForm C a2 b2)))) =
          bSum R H.basis (fun a2 => bSum R H.basis (fun b2 =>
            R.mul (R.mul (R.mul (V.coact p.1 x1 a1) (V.coact x1 q.1 a2))
                         (R.mul (W.coact p.2 x2 b1) (W.coact x2 q.2 b2)))
                  (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2)))) := by
        intro b1
        rw [bSum_mul_left]; refine bSum_congr R H.basis (fun a2 => ?_)
        rw [bSum_mul_left]; refine bSum_congr R H.basis (fun b2 => ?_)
        rw [r_mul_four R (V.coact p.1 x1 a1) (K.s a1) (W.coact p.2 x2 b1) (K.s b1)]
        rw [r_mul_four R (R.mul (V.coact p.1 x1 a1) (W.coact p.2 x2 b1)) (R.mul (K.s a1) (K.s b1))
                         (R.mul (V.coact x1 q.1 a2) (W.coact x2 q.2 b2)) (braidSqForm C a2 b2)]
        rw [r_mul_four R (V.coact p.1 x1 a1) (W.coact p.2 x2 b1) (V.coact x1 q.1 a2) (W.coact x2 q.2 b2)]
      rw [bSum_congr R H.basis hb1]
      exact bSum_swap R H.basis H.basis _
    rw [bSum_congr R V.basis (fun x1 => bSum_congr R W.basis (fun x2 => h1 x1 x2))]
    have hsw : ∀ (P : V.basis.Carrier → W.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → H.basis.Carrier → R.Carrier),
        bSum R V.basis (fun x1 => bSum R W.basis (fun x2 =>
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P x1 x2 a1 a2 b1 b2)))))) =
        bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
          bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
            bSum R V.basis (fun x1 => bSum R W.basis (fun x2 => P x1 x2 a1 a2 b1 b2)))))) := by
      intro P
      have hx2 : ∀ x1,
          bSum R W.basis (fun x2 =>
            bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
              bSum R H.basis (fun b1 => bSum R H.basis (fun b2 => P x1 x2 a1 a2 b1 b2))))) =
          bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
            bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
              bSum R W.basis (fun x2 => P x1 x2 a1 a2 b1 b2))))) := by
        intro x1
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
        rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
        exact bSum_swap R W.basis H.basis _
      rw [bSum_congr R V.basis hx2]
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a1 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
      rw [bSum_swap]; refine bSum_congr R H.basis (fun b1 => ?_)
      exact bSum_swap R V.basis H.basis _
    rw [hsw]
    have hx : ∀ a1 a2 b1 b2,
        bSum R V.basis (fun x1 => bSum R W.basis (fun x2 =>
          R.mul (R.mul (R.mul (V.coact p.1 x1 a1) (V.coact x1 q.1 a2))
                       (R.mul (W.coact p.2 x2 b1) (W.coact x2 q.2 b2)))
                (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2)))) =
        bSum R H.basis (fun a => bSum R H.basis (fun b =>
          R.mul (R.mul (V.coact p.1 q.1 a) (W.coact p.2 q.2 b))
                (R.mul (R.mul (H.comul a a2 a1) (H.comul b b2 b1))
                       (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2))))) := by
      intro a1 a2 b1 b2
      rw [bSum_congr R V.basis (fun x1 => (bSum_mul_right R W.basis _ _).symm), ← bSum_mul_right]
      rw [bSum_congr R V.basis (fun x1 => (bSum_mul_left R W.basis _ _).symm), ← bSum_mul_right]
      rw [V.coassoc p.1 q.1 a2 a1, W.coassoc p.2 q.2 b2 b1]
      rw [bSum_mul_right, bSum_mul_right]; refine bSum_congr R H.basis (fun a => ?_)
      rw [bSum_mul_left, bSum_mul_right]; refine bSum_congr R H.basis (fun b => ?_)
      rw [r_mul_four R (V.coact p.1 q.1 a) (H.comul a a2 a1) (W.coact p.2 q.2 b) (H.comul b b2 b1)]
      exact R.mul_assoc _ _ _
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => hx a1 a2 b1 b2))))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a => ?_)
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_swap R H.basis H.basis _)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => bSum_swap R H.basis H.basis _))]
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun b => ?_)
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => (bSum_mul_left R H.basis _ _).symm)))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => (bSum_mul_left R H.basis _ _).symm))]
    rw [bSum_congr R H.basis (fun a1 => (bSum_mul_left R H.basis _ _).symm)]
    exact (bSum_mul_left R H.basis _ _).symm
  rw [hL, hR]
  refine bSum_congr R H.basis (fun a => bSum_congr R H.basis (fun b => ?_))
  apply congrArg (R.mul _)
  -- Use K.s_cocentral on a1 and on b1
  have ha1 : ∀ a2 b1 b2,
      bSum R H.basis (fun a1 => R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
        (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2))) =
      bSum R H.basis (fun a1 => R.mul (R.mul (H.comul a a2 a1) (H.comul b b1 b2))
        (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2))) := by
    intro a2 b1 b2
    have hfac : ∀ (f : H.basis.Carrier → R.Carrier),
        bSum R H.basis (fun a1 => R.mul (R.mul (f a1) (H.comul b b1 b2))
          (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2))) =
        R.mul (bSum R H.basis (fun a1 => R.mul (f a1) (K.s a1)))
              (R.mul (H.comul b b1 b2) (R.mul (K.s b1) (braidSqForm C a2 b2))) := by
      intro f
      rw [bSum_mul_right]
      refine bSum_congr R H.basis (fun a1 => ?_)
      simp only [R.mul_assoc]
      apply congrArg (R.mul (f a1))
      rw [r_mul_left_comm R (H.comul b b1 b2) (K.s a1)]
    rw [hfac (fun a1 => H.comul a a1 a2), hfac (fun a1 => H.comul a a2 a1), K.s_cocentral a a2]
  have hstep1 :
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2))
                (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2)))))) =
      bSum R H.basis (fun a1 => bSum R H.basis (fun a2 =>
        bSum R H.basis (fun b1 => bSum R H.basis (fun b2 =>
          R.mul (R.mul (H.comul a a2 a1) (H.comul b b1 b2))
                (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2)))))) := by
    rw [bSum_swap]; symm; rw [bSum_swap]; symm
    refine bSum_congr R H.basis (fun a2 => ?_)
    rw [bSum_swap]; symm; rw [bSum_swap]; symm
    refine bSum_congr R H.basis (fun b1 => ?_)
    rw [bSum_swap]; symm; rw [bSum_swap]; symm
    refine bSum_congr R H.basis (fun b2 => ha1 a2 b1 b2)
  rw [hstep1]
  refine bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => ?_))
  rw [bSum_swap]; symm; rw [bSum_swap]; symm
  refine bSum_congr R H.basis (fun b2 => ?_)
  have hb1 : ∀ (f : H.basis.Carrier → R.Carrier),
      bSum R H.basis (fun b1 => R.mul (R.mul (H.comul a a2 a1) (f b1))
        (R.mul (R.mul (K.s a1) (K.s b1)) (braidSqForm C a2 b2))) =
      R.mul (bSum R H.basis (fun b1 => R.mul (f b1) (K.s b1)))
            (R.mul (H.comul a a2 a1) (R.mul (K.s a1) (braidSqForm C a2 b2))) := by
    intro f
    rw [bSum_mul_right]
    refine bSum_congr R H.basis (fun b1 => ?_)
    simp only [R.mul_assoc]
    rw [r_mul_left_comm R (H.comul a a2 a1) (f b1)]
    apply congrArg (R.mul (f b1))
    rw [r_mul_left_comm R (K.s a1) (K.s b1), r_mul_left_comm R (H.comul a a2 a1) (K.s b1)]
  rw [hb1 (fun b1 => H.comul b b1 b2), hb1 (fun b1 => H.comul b b2 b1), K.s_cocentral b b2]


/-! ## Section 5: Part 3 — Finite-Rank Hopf Algebra Duality `(H, r, s) <-> (H*, R, v)` -/

private def dualHopf {R : CommRingData} (H : FinHopfAlg R) : FinHopfAlg R where
  basis := H.basis
  mul := fun a b c => H.comul c a b
  unit := H.counit
  comul := fun a b c => H.mul b c a
  counit := H.unit
  antipode := fun a b => H.antipode b a
  mul_assoc := fun a b c k => by
    calc bSum R H.basis (fun x => R.mul (H.comul x a b) (H.comul k x c))
        = bSum R H.basis (fun x => R.mul (H.comul k x c) (H.comul x a b)) :=
          bSum_congr R H.basis (fun x => R.mul_comm _ _)
      _ = bSum R H.basis (fun y => R.mul (H.comul k a y) (H.comul y b c)) := H.comul_coassoc k a b c
      _ = bSum R H.basis (fun y => R.mul (H.comul y b c) (H.comul k a y)) :=
          bSum_congr R H.basis (fun y => R.mul_comm _ _)
  unit_mul := fun b k => by
    rw [bSum_congr R H.basis (fun a => R.mul_comm _ _), H.counit_left k b, delta_symm]
  mul_unit := fun a k => by
    rw [bSum_congr R H.basis (fun b => R.mul_comm _ _), H.counit_right k a, delta_symm]
  comul_coassoc := fun a b c d => by
    calc bSum R H.basis (fun x => R.mul (H.mul x d a) (H.mul b c x))
        = bSum R H.basis (fun x => R.mul (H.mul b c x) (H.mul x d a)) :=
          bSum_congr R H.basis (fun x => R.mul_comm _ _)
      _ = bSum R H.basis (fun y => R.mul (H.mul c d y) (H.mul b y a)) := H.mul_assoc b c d a
      _ = bSum R H.basis (fun y => R.mul (H.mul b y a) (H.mul c d y)) :=
          bSum_congr R H.basis (fun y => R.mul_comm _ _)
  counit_left := fun a c => by
    rw [bSum_congr R H.basis (fun b => R.mul_comm _ _), H.unit_mul c a, delta_symm]
  counit_right := fun a b => by
    rw [bSum_congr R H.basis (fun c => R.mul_comm _ _), H.mul_unit b a, delta_symm]
  comul_mul := fun a b c d => by
    rw [bSum_congr R H.basis (fun k => R.mul_comm _ _), H.comul_mul c d a b]
    refine bSum_congr R H.basis (fun a1 => ?_)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => ?_)
    refine bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => ?_))
    exact R.mul_comm _ _
  comul_unit := fun c d => by
    rw [bSum_congr R H.basis (fun k => R.mul_comm _ _)]
    exact H.counit_mul c d
  counit_mul := fun a b => by
    rw [bSum_congr R H.basis (fun k => R.mul_comm _ _)]
    exact H.comul_unit a b
  counit_unit := by
    rw [bSum_congr R H.basis (fun k => R.mul_comm _ _)]
    exact H.counit_unit
  antipode_left := fun a k => by
    rw [R.mul_comm (H.unit a) (H.counit k), ← H.antipode_left k a]
    -- LHS: sum_{a1, a2, s} (mul a1 a2 a * S s a1) * comul k s a2
    -- RHS: sum_{s, a2, a1} (comul k s a2 * S s a1) * mul a1 a2 a
    rw [bSum_congr R H.basis (fun a1 => bSum_swap R H.basis H.basis _)]
    rw [bSum_swap]; refine bSum_congr R H.basis (fun s => ?_)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun a2 => bSum_congr R H.basis (fun a1 => ?_))
    rw [R.mul_comm (H.mul a1 a2 a) (H.antipode s a1), R.mul_assoc, R.mul_comm (H.mul a1 a2 a), ← R.mul_assoc, R.mul_comm (H.antipode s a1)]
  antipode_right := fun a k => by
    rw [R.mul_comm (H.unit a) (H.counit k), ← H.antipode_right k a]
    -- LHS: sum_{a1, a2, s} (mul a1 a2 a * S s a2) * comul k a1 s
    -- RHS: sum_{a1, s, a2} (comul k a1 s * S s a2) * mul a1 a2 a
    refine bSum_congr R H.basis (fun a1 => ?_)
    rw [bSum_swap]; refine bSum_congr R H.basis (fun s => bSum_congr R H.basis (fun a2 => ?_))
    rw [R.mul_comm (H.mul a1 a2 a) (H.antipode s a2), R.mul_assoc, R.mul_comm (H.mul a1 a2 a), ← R.mul_assoc, R.mul_comm (H.antipode s a2)]

private def dualQT {R : CommRingData} {H : FinHopfAlg R} (C : Coquasitriangular H) :
    Quasitriangular (dualHopf H) where
  rmat := C.r
  rmatInv := C.rInv
  rmat_inv_left := fun a b => by
    dsimp only [dualHopf]
    rw [← C.r_inv_left a b]
    refine bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => R.mul_comm _ _))))
  rmat_inv_right := fun a b => by
    dsimp only [dualHopf]
    rw [← C.r_inv_right a b]
    refine bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => R.mul_comm _ _))))
  comul_left := fun a b c => by
    dsimp only [dualHopf]
    rw [bSum_congr R H.basis (fun d => R.mul_comm _ _), C.r_mul_left a b c]
    refine bSum_congr R H.basis (fun c1 => bSum_congr R H.basis (fun c2 => R.mul_comm _ _))
  comul_right := fun a b c => by
    dsimp only [dualHopf]
    rw [bSum_congr R H.basis (fun d => R.mul_comm _ _), C.r_mul_right a b c]
    refine bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => R.mul_comm _ _))
  quasi_cocomm := fun k a b => by
    dsimp only [dualHopf]
    have hl : ∀ a1 a2 b1 b2,
        R.mul (R.mul (C.r a1 b1) (H.mul a2 b2 k)) (R.mul (H.comul a a1 a2) (H.comul b b1 b2)) =
        R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2)) (R.mul (C.r a1 b1) (H.mul a2 b2 k)) :=
      fun _ _ _ _ => R.mul_comm _ _
    have hr : ∀ a1 a2 b1 b2,
        R.mul (R.mul (H.mul b1 a1 k) (C.r a2 b2)) (R.mul (H.comul a a1 a2) (H.comul b b1 b2)) =
        R.mul (R.mul (H.comul a a1 a2) (H.comul b b1 b2)) (R.mul (H.mul b1 a1 k) (C.r a2 b2)) :=
      fun _ _ _ _ => R.mul_comm _ _
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => hl a1 a2 b1 b2))))]
    rw [bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 =>
      bSum_congr R H.basis (fun b1 => bSum_congr R H.basis (fun b2 => hr a1 a2 b1 b2))))]
    exact C.quasi_comm a b k

private def dualRibbon {R : CommRingData} {H : FinHopfAlg R}
    {C : Coquasitriangular H} (K : Coribbon C) :
    RibbonElem (dualQT C) where
  v := K.s
  vInv := K.sInv
  v_inv_left := fun a => by
    dsimp only [dualHopf]
    rw [← K.s_inv_left a]
    refine bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => R.mul_comm _ _))
  v_inv_right := fun a => by
    dsimp only [dualHopf]
    rw [← K.s_inv_right a]
    refine bSum_congr R H.basis (fun a1 => bSum_congr R H.basis (fun a2 => R.mul_comm _ _))
  v_central := fun a c => by
    dsimp only [dualHopf]
    calc bSum R H.basis (fun b => R.mul (K.s b) (H.comul a b c))
        = bSum R H.basis (fun b => R.mul (H.comul a b c) (K.s b)) :=
          bSum_congr R H.basis (fun b => R.mul_comm _ _)
      _ = bSum R H.basis (fun b => R.mul (H.comul a c b) (K.s b)) := K.s_cocentral a c
      _ = bSum R H.basis (fun b => R.mul (K.s b) (H.comul a c b)) :=
          bSum_congr R H.basis (fun b => R.mul_comm _ _)
  v_counit := by
    dsimp only [dualHopf]
    rw [bSum_congr R H.basis (fun a => R.mul_comm _ _)]
    exact K.s_unit
  v_antipode := fun a => by
    dsimp only [dualHopf]
    rw [bSum_congr R H.basis (fun b => R.mul_comm _ _)]
    exact K.s_antipode a
  v_comul := fun a b => by
    dsimp only [dualHopf, dualQT]
    rw [bSum_congr R H.basis (fun k => R.mul_comm _ _), K.s_mul a b]
    rfl

private def comodToLeftMod {R : CommRingData} (H : FinHopfAlg R) (V : RightComod H) :
    LeftMod (dualHopf H) where
  basis := V.basis
  act := fun a i j => V.coact i j a
  act_mul := fun a b i k => by
    dsimp only [dualHopf]
    rw [bSum_congr R H.basis (fun c => R.mul_comm _ _)]
    exact (V.coassoc i k a b).symm
  act_unit := fun i j => by
    dsimp only [dualHopf]
    rw [bSum_congr R H.basis (fun a => R.mul_comm _ _)]
    exact V.counit i j

/-! ## Section 6: Concrete Non-Degenerate Witnesses (`F_5[Z/4]` and Sweedler `H_4`) -/

private def fin4Basis : FinBasis where
  Carrier := Fin 4
  dec := inferInstance
  elems := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  mem := fun x => by
    match x with
    | ⟨0, _⟩ => exact List.mem_cons_self
    | ⟨1, _⟩ => exact List.mem_cons_of_mem _ List.mem_cons_self
    | ⟨2, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | ⟨3, _⟩ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  nodup := by decide

private def z5Ring : CommRingData where
  Carrier := Fin 5
  zero := (0 : Fin 5)
  one := (1 : Fin 5)
  add := fun a b => ⟨(a.1 + b.1) % 5, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(5 - a.1) % 5, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.1 * b.1) % 5, Nat.mod_lt _ (by decide)⟩
  add_assoc := by decide +kernel
  zero_add := by decide +kernel
  add_comm := by decide +kernel
  add_left_neg := by decide +kernel
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_comm := by decide +kernel
  left_distrib := by decide +kernel

private instance : DecidableEq z5Ring.Carrier := inferInstanceAs (DecidableEq (Fin 5))
private instance : DecidableEq fin4Basis.Carrier := inferInstanceAs (DecidableEq (Fin 4))
private instance (p : fin4Basis.Carrier → Prop) [inst : ∀ x : fin4Basis.Carrier, Decidable (p x)] :
    Decidable (∀ x : fin4Basis.Carrier, p x) :=
  match inst (⟨0, by decide⟩ : Fin 4), inst (⟨1, by decide⟩ : Fin 4),
        inst (⟨2, by decide⟩ : Fin 4), inst (⟨3, by decide⟩ : Fin 4) with
  | isTrue h0, isTrue h1, isTrue h2, isTrue h3 =>
      isTrue fun x => match x with
        | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | isFalse h0, _, _, _ => isFalse fun h => h0 (h (⟨0, by decide⟩ : Fin 4))
  | _, isFalse h1, _, _ => isFalse fun h => h1 (h (⟨1, by decide⟩ : Fin 4))
  | _, _, isFalse h2, _ => isFalse fun h => h2 (h (⟨2, by decide⟩ : Fin 4))
  | _, _, _, isFalse h3 => isFalse fun h => h3 (h (⟨3, by decide⟩ : Fin 4))


private def z4Mul (a b c : fin4Basis.Carrier) : z5Ring.Carrier :=
  if (a.1 + b.1) % 4 = c.1 then (1 : Fin 5) else (0 : Fin 5)

private def z4Unit (c : fin4Basis.Carrier) : z5Ring.Carrier :=
  if c.1 = 0 then (1 : Fin 5) else (0 : Fin 5)

private def z4Comul (a b c : fin4Basis.Carrier) : z5Ring.Carrier :=
  if a.1 = b.1 ∧ a.1 = c.1 then (1 : Fin 5) else (0 : Fin 5)

private def z4Counit (_ : fin4Basis.Carrier) : z5Ring.Carrier := (1 : Fin 5)

private def z4Antipode (a b : fin4Basis.Carrier) : z5Ring.Carrier :=
  if (4 - a.1) % 4 = b.1 then (1 : Fin 5) else (0 : Fin 5)

private theorem z4_bSum_comul (a : fin4Basis.Carrier) (f : fin4Basis.Carrier → fin4Basis.Carrier → z5Ring.Carrier) :
    bSum z5Ring fin4Basis (fun x => bSum z5Ring fin4Basis (fun y => z5Ring.mul (z4Comul a x y) (f x y))) = f a a := by
  have hz : (0 : Fin 5) = z5Ring.zero := rfl
  have ho : (1 : Fin 5) = z5Ring.one := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  match a with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [bSum, listSum, fin4Basis, z4Comul, hz, ho, h3, r_zero_mul, z5Ring.one_mul, z5Ring.zero_add, r_add_zero]

private theorem z4_bSum_comul2 (a b : fin4Basis.Carrier) (f : fin4Basis.Carrier → fin4Basis.Carrier → fin4Basis.Carrier → fin4Basis.Carrier → z5Ring.Carrier) :
    bSum z5Ring fin4Basis (fun a1 => bSum z5Ring fin4Basis (fun a2 =>
      bSum z5Ring fin4Basis (fun b1 => bSum z5Ring fin4Basis (fun b2 =>
        z5Ring.mul (z5Ring.mul (z4Comul a a1 a2) (z4Comul b b1 b2)) (f a1 a2 b1 b2))))) =
    f a a b b := by
  have hstep : ∀ a1 a2 : fin4Basis.Carrier,
      bSum z5Ring fin4Basis (fun b1 => bSum z5Ring fin4Basis (fun b2 =>
        z5Ring.mul (z5Ring.mul (z4Comul a a1 a2) (z4Comul b b1 b2)) (f a1 a2 b1 b2))) =
      z5Ring.mul (z4Comul a a1 a2) (f a1 a2 b b) := by
    intro a1 a2
    have hpull : ∀ b1 : fin4Basis.Carrier,
        bSum z5Ring fin4Basis (fun b2 =>
          z5Ring.mul (z5Ring.mul (z4Comul a a1 a2) (z4Comul b b1 b2)) (f a1 a2 b1 b2)) =
        z5Ring.mul (z4Comul a a1 a2)
          (bSum z5Ring fin4Basis (fun b2 => z5Ring.mul (z4Comul b b1 b2) (f a1 a2 b1 b2))) := by
      intro b1
      rw [bSum_mul_left]
      exact bSum_congr z5Ring fin4Basis (fun b2 => z5Ring.mul_assoc _ _ _)
    rw [bSum_congr z5Ring fin4Basis hpull, ← bSum_mul_left, z4_bSum_comul]
  rw [bSum_congr z5Ring fin4Basis (fun a1 => bSum_congr z5Ring fin4Basis (fun a2 => hstep a1 a2))]
  exact z4_bSum_comul a (fun a1 a2 => f a1 a2 b b)

private def z4Hopf : FinHopfAlg z5Ring where
  basis := fin4Basis
  mul := z4Mul
  unit := z4Unit
  comul := z4Comul
  counit := z4Counit
  antipode := z4Antipode
  mul_assoc := by decide +kernel
  unit_mul := by decide +kernel
  mul_unit := by decide +kernel
  comul_coassoc := by decide +kernel
  counit_left := by decide +kernel
  counit_right := by decide +kernel
  comul_mul := by
    intro a b c d
    rw [z4_bSum_comul2 a b (fun a1 a2 b1 b2 => z5Ring.mul (z4Mul a1 b1 c) (z4Mul a2 b2 d))]
    revert a b c d
    decide +kernel
  comul_unit := by decide +kernel
  counit_mul := by decide +kernel
  counit_unit := by decide +kernel
  antipode_left := by decide +kernel
  antipode_right := by decide +kernel

private instance (p : z4Hopf.basis.Carrier → Prop) [inst : ∀ x : z4Hopf.basis.Carrier, Decidable (p x)] :
    Decidable (∀ x : z4Hopf.basis.Carrier, p x) :=
  match inst (⟨0, by decide⟩ : Fin 4), inst (⟨1, by decide⟩ : Fin 4),
        inst (⟨2, by decide⟩ : Fin 4), inst (⟨3, by decide⟩ : Fin 4) with
  | isTrue h0, isTrue h1, isTrue h2, isTrue h3 =>
      isTrue fun x => match x with
        | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | isFalse h0, _, _, _ => isFalse fun h => h0 (h (⟨0, by decide⟩ : Fin 4))
  | _, isFalse h1, _, _ => isFalse fun h => h1 (h (⟨1, by decide⟩ : Fin 4))
  | _, _, isFalse h2, _ => isFalse fun h => h2 (h (⟨2, by decide⟩ : Fin 4))
  | _, _, _, isFalse h3 => isFalse fun h => h3 (h (⟨3, by decide⟩ : Fin 4))

private def z4R (a b : fin4Basis.Carrier) : z5Ring.Carrier :=
  match (a.1 * b.1) % 4 with
  | 0 => (1 : Fin 5)
  | 1 => (2 : Fin 5)
  | 2 => (4 : Fin 5)
  | _ => (3 : Fin 5)

private def z4RInv (a b : fin4Basis.Carrier) : z5Ring.Carrier :=
  match (a.1 * b.1) % 4 with
  | 0 => (1 : Fin 5)
  | 1 => (3 : Fin 5)
  | 2 => (4 : Fin 5)
  | _ => (2 : Fin 5)

private def z4CoQT : Coquasitriangular z4Hopf where
  r := z4R
  rInv := z4RInv
  r_inv_left := by
    dsimp only [z4Hopf]
    intro a b
    rw [z4_bSum_comul2 a b (fun a1 a2 b1 b2 => z5Ring.mul (z4RInv a1 b1) (z4R a2 b2))]
    revert a b
    decide +kernel
  r_inv_right := by
    dsimp only [z4Hopf]
    intro a b
    rw [z4_bSum_comul2 a b (fun a1 a2 b1 b2 => z5Ring.mul (z4R a1 b1) (z4RInv a2 b2))]
    revert a b
    decide +kernel
  r_mul_left := by
    dsimp only [z4Hopf]
    intro a b c
    rw [z4_bSum_comul c (fun c1 c2 => z5Ring.mul (z4R a c1) (z4R b c2))]
    revert a b c
    decide +kernel
  r_mul_right := by
    dsimp only [z4Hopf]
    intro a b c
    rw [z4_bSum_comul a (fun a1 a2 => z5Ring.mul (z4R a1 c) (z4R a2 b))]
    revert a b c
    decide +kernel
  quasi_comm := by
    dsimp only [z4Hopf]
    intro a b k
    rw [z4_bSum_comul2 a b (fun a1 a2 b1 b2 => z5Ring.mul (z4R a1 b1) (z4Mul a2 b2 k)),
        z4_bSum_comul2 a b (fun a1 a2 b1 b2 => z5Ring.mul (z4Mul b1 a1 k) (z4R a2 b2))]
    revert a b k
    decide +kernel

private def z4BraidSq (a b : fin4Basis.Carrier) : z5Ring.Carrier :=
  if (a.1 * b.1) % 2 = 0 then (1 : Fin 5) else (4 : Fin 5)

private theorem z4BraidSq_eq : ∀ a b : z4Hopf.basis.Carrier, braidSqForm z4CoQT a b = z4BraidSq a b := by
  dsimp only [braidSqForm, z4CoQT, z4Hopf]
  intro a b
  rw [z4_bSum_comul2 a b (fun a1 a2 b1 b2 => z5Ring.mul (z4R b1 a1) (z4R a2 b2))]
  revert a b
  decide +kernel

private def z4S1 (a : fin4Basis.Carrier) : z5Ring.Carrier :=
  if a.1 % 2 = 0 then (1 : Fin 5) else (2 : Fin 5)

private def z4S2 (a : fin4Basis.Carrier) : z5Ring.Carrier :=
  if a.1 % 2 = 0 then (1 : Fin 5) else (3 : Fin 5)

private def z4Coribbon1 : Coribbon z4CoQT where
  s := z4S1
  sInv := z4S2
  s_inv_left := by
    dsimp only [z4Hopf]
    intro a
    rw [z4_bSum_comul a (fun a1 a2 => z5Ring.mul (z4S2 a1) (z4S1 a2))]
    revert a
    decide +kernel
  s_inv_right := by
    dsimp only [z4Hopf]
    intro a
    rw [z4_bSum_comul a (fun a1 a2 => z5Ring.mul (z4S1 a1) (z4S2 a2))]
    revert a
    decide +kernel
  s_cocentral := by dsimp only [z4Hopf]; decide +kernel
  s_unit := by dsimp only [z4Hopf]; decide +kernel
  s_antipode := by dsimp only [z4Hopf]; decide +kernel
  s_mul := by
    intro a b
    simp only [z4BraidSq_eq]
    dsimp only [z4Hopf]
    rw [z4_bSum_comul2 a b (fun a1 a2 b1 b2 => z5Ring.mul (z5Ring.mul (z4S1 a1) (z4S1 b1)) (z4BraidSq a2 b2))]
    revert a b
    decide +kernel

private def z4Coribbon2 : Coribbon z4CoQT where
  s := z4S2
  sInv := z4S1
  s_inv_left := by
    dsimp only [z4Hopf]
    intro a
    rw [z4_bSum_comul a (fun a1 a2 => z5Ring.mul (z4S1 a1) (z4S2 a2))]
    revert a
    decide +kernel
  s_inv_right := by
    dsimp only [z4Hopf]
    intro a
    rw [z4_bSum_comul a (fun a1 a2 => z5Ring.mul (z4S2 a1) (z4S1 a2))]
    revert a
    decide +kernel
  s_cocentral := by dsimp only [z4Hopf]; decide +kernel
  s_unit := by dsimp only [z4Hopf]; decide +kernel
  s_antipode := by dsimp only [z4Hopf]; decide +kernel
  s_mul := by
    intro a b
    simp only [z4BraidSq_eq]
    dsimp only [z4Hopf]
    rw [z4_bSum_comul2 a b (fun a1 a2 b1 b2 => z5Ring.mul (z5Ring.mul (z4S2 a1) (z4S2 b1)) (z4BraidSq a2 b2))]
    revert a b
    decide +kernel

private def z4Comod : RightComod z4Hopf where
  basis := unitBasis
  coact := fun _ _ c => if c.1 = 1 then (1 : Fin 5) else (0 : Fin 5)
  coassoc := by
    dsimp only [z4Hopf]
    rintro ⟨⟩ ⟨⟩ a b
    revert a b
    decide +kernel
  counit := by
    rintro ⟨⟩ ⟨⟩
    decide +kernel

private def intRing : CommRingData where
  Carrier := Int
  zero := (0 : Int)
  one := (1 : Int)
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

private instance : DecidableEq intRing.Carrier := inferInstanceAs (DecidableEq Int)
private instance (n : Nat) : OfNat intRing.Carrier n := inferInstanceAs (OfNat Int n)
private instance : Neg intRing.Carrier := inferInstanceAs (Neg Int)

-- Sweedler H_4 basis: 0 = 1, 1 = g, 2 = x, 3 = gx
private def sweedlerMul (a b c : fin4Basis.Carrier) : intRing.Carrier :=
  match a.1, b.1, c.1 with
  | 0, x, y => if x = y then 1 else 0
  | x, 0, y => if x = y then 1 else 0
  | 1, 1, 0 => 1
  | 1, 2, 3 => 1
  | 1, 3, 2 => 1
  | 2, 1, 3 => -1
  | 3, 1, 2 => -1
  | _, _, _ => 0

private def sweedlerUnit (c : fin4Basis.Carrier) : intRing.Carrier :=
  if c.1 = 0 then 1 else 0

private def sweedlerComul (a b c : fin4Basis.Carrier) : intRing.Carrier :=
  match a.1, b.1, c.1 with
  | 0, 0, 0 => 1
  | 1, 1, 1 => 1
  | 2, 2, 0 => 1
  | 2, 1, 2 => 1
  | 3, 3, 1 => 1
  | 3, 0, 3 => 1
  | _, _, _ => 0

private def sweedlerCounit (c : fin4Basis.Carrier) : intRing.Carrier :=
  if c.1 = 0 ∨ c.1 = 1 then 1 else 0

private def sweedlerAntipode (a b : fin4Basis.Carrier) : intRing.Carrier :=
  match a.1, b.1 with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 3 => -1
  | 3, 2 => 1
  | _, _ => 0

private def sweedlerComulEval (a : fin4Basis.Carrier) (f : fin4Basis.Carrier → fin4Basis.Carrier → intRing.Carrier) : intRing.Carrier :=
  match a.1 with
  | 0 => f ⟨0, by decide⟩ ⟨0, by decide⟩
  | 1 => f ⟨1, by decide⟩ ⟨1, by decide⟩
  | 2 => intRing.add (f ⟨2, by decide⟩ ⟨0, by decide⟩) (f ⟨1, by decide⟩ ⟨2, by decide⟩)
  | _ => intRing.add (f ⟨3, by decide⟩ ⟨1, by decide⟩) (f ⟨0, by decide⟩ ⟨3, by decide⟩)

private theorem sweedler_bSum_comul (a : fin4Basis.Carrier) (f : fin4Basis.Carrier → fin4Basis.Carrier → intRing.Carrier) :
    bSum intRing fin4Basis (fun x => bSum intRing fin4Basis (fun y => intRing.mul (sweedlerComul a x y) (f x y))) =
    sweedlerComulEval a f := by
  have hz : (0 : intRing.Carrier) = intRing.zero := rfl
  have ho : (1 : intRing.Carrier) = intRing.one := rfl
  have h3 : (3 : Fin 4).val = 3 := rfl
  match a with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [bSum, listSum, fin4Basis, sweedlerComul, sweedlerComulEval, hz, ho, h3,
          r_zero_mul, intRing.one_mul, intRing.zero_add, r_add_zero]
    try exact intRing.add_comm _ _

private theorem sweedler_bSum_comul2 (a b : fin4Basis.Carrier) (f : fin4Basis.Carrier → fin4Basis.Carrier → fin4Basis.Carrier → fin4Basis.Carrier → intRing.Carrier) :
    bSum intRing fin4Basis (fun a1 => bSum intRing fin4Basis (fun a2 =>
      bSum intRing fin4Basis (fun b1 => bSum intRing fin4Basis (fun b2 =>
        intRing.mul (intRing.mul (sweedlerComul a a1 a2) (sweedlerComul b b1 b2)) (f a1 a2 b1 b2))))) =
    sweedlerComulEval a (fun a1 a2 => sweedlerComulEval b (fun b1 b2 => f a1 a2 b1 b2)) := by
  have hstep : ∀ a1 a2 : fin4Basis.Carrier,
      bSum intRing fin4Basis (fun b1 => bSum intRing fin4Basis (fun b2 =>
        intRing.mul (intRing.mul (sweedlerComul a a1 a2) (sweedlerComul b b1 b2)) (f a1 a2 b1 b2))) =
      intRing.mul (sweedlerComul a a1 a2) (sweedlerComulEval b (fun b1 b2 => f a1 a2 b1 b2)) := by
    intro a1 a2
    have hpull : ∀ b1 : fin4Basis.Carrier,
        bSum intRing fin4Basis (fun b2 =>
          intRing.mul (intRing.mul (sweedlerComul a a1 a2) (sweedlerComul b b1 b2)) (f a1 a2 b1 b2)) =
        intRing.mul (sweedlerComul a a1 a2)
          (bSum intRing fin4Basis (fun b2 => intRing.mul (sweedlerComul b b1 b2) (f a1 a2 b1 b2))) := by
      intro b1
      rw [bSum_mul_left]
      exact bSum_congr intRing fin4Basis (fun b2 => intRing.mul_assoc _ _ _)
    rw [bSum_congr intRing fin4Basis hpull, ← bSum_mul_left, sweedler_bSum_comul]
  rw [bSum_congr intRing fin4Basis (fun a1 => bSum_congr intRing fin4Basis (fun a2 => hstep a1 a2))]
  exact sweedler_bSum_comul a (fun a1 a2 => sweedlerComulEval b (fun b1 b2 => f a1 a2 b1 b2))

private def sweedlerHopf : FinHopfAlg intRing where
  basis := fin4Basis
  mul := sweedlerMul
  unit := sweedlerUnit
  comul := sweedlerComul
  counit := sweedlerCounit
  antipode := sweedlerAntipode
  mul_assoc := by decide +kernel
  unit_mul := by decide +kernel
  mul_unit := by decide +kernel
  comul_coassoc := by decide +kernel
  counit_left := by decide +kernel
  counit_right := by decide +kernel
  comul_mul := by
    intro a b c d
    rw [sweedler_bSum_comul2 a b (fun a1 a2 b1 b2 => intRing.mul (sweedlerMul a1 b1 c) (sweedlerMul a2 b2 d))]
    revert a b c d
    decide +kernel
  comul_unit := by decide +kernel
  counit_mul := by decide +kernel
  counit_unit := by decide +kernel
  antipode_left := by decide +kernel
  antipode_right := by decide +kernel

private instance (p : sweedlerHopf.basis.Carrier → Prop) [inst : ∀ x : sweedlerHopf.basis.Carrier, Decidable (p x)] :
    Decidable (∀ x : sweedlerHopf.basis.Carrier, p x) :=
  match inst (⟨0, by decide⟩ : Fin 4), inst (⟨1, by decide⟩ : Fin 4),
        inst (⟨2, by decide⟩ : Fin 4), inst (⟨3, by decide⟩ : Fin 4) with
  | isTrue h0, isTrue h1, isTrue h2, isTrue h3 =>
      isTrue fun x => match x with
        | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | isFalse h0, _, _, _ => isFalse fun h => h0 (h (⟨0, by decide⟩ : Fin 4))
  | _, isFalse h1, _, _ => isFalse fun h => h1 (h (⟨1, by decide⟩ : Fin 4))
  | _, _, isFalse h2, _ => isFalse fun h => h2 (h (⟨2, by decide⟩ : Fin 4))
  | _, _, _, isFalse h3 => isFalse fun h => h3 (h (⟨3, by decide⟩ : Fin 4))

private def sweedlerR (a b : fin4Basis.Carrier) : intRing.Carrier :=
  match a.1, b.1 with
  | 0, 0 => 1
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => -1
  | 2, 2 => 1
  | 2, 3 => 1
  | 3, 2 => -1
  | 3, 3 => 1
  | _, _ => 0

private def sweedlerRInv (a b : fin4Basis.Carrier) : intRing.Carrier :=
  match a.1, b.1 with
  | 0, 0 => 1
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 1 => -1
  | 2, 2 => 1
  | 2, 3 => -1
  | 3, 2 => 1
  | 3, 3 => 1
  | _, _ => 0

private def sweedlerCoQT : Coquasitriangular sweedlerHopf where
  r := sweedlerR
  rInv := sweedlerRInv
  r_inv_left := by
    dsimp only [sweedlerHopf]
    intro a b
    rw [sweedler_bSum_comul2 a b (fun a1 a2 b1 b2 => intRing.mul (sweedlerRInv a1 b1) (sweedlerR a2 b2))]
    revert a b
    decide +kernel
  r_inv_right := by
    dsimp only [sweedlerHopf]
    intro a b
    rw [sweedler_bSum_comul2 a b (fun a1 a2 b1 b2 => intRing.mul (sweedlerR a1 b1) (sweedlerRInv a2 b2))]
    revert a b
    decide +kernel
  r_mul_left := by
    dsimp only [sweedlerHopf]
    intro a b c
    rw [sweedler_bSum_comul c (fun c1 c2 => intRing.mul (sweedlerR a c1) (sweedlerR b c2))]
    revert a b c
    decide +kernel
  r_mul_right := by
    dsimp only [sweedlerHopf]
    intro a b c
    rw [sweedler_bSum_comul a (fun a1 a2 => intRing.mul (sweedlerR a1 c) (sweedlerR a2 b))]
    revert a b c
    decide +kernel
  quasi_comm := by
    dsimp only [sweedlerHopf]
    intro a b k
    rw [sweedler_bSum_comul2 a b (fun a1 a2 b1 b2 => intRing.mul (sweedlerR a1 b1) (sweedlerMul a2 b2 k)),
        sweedler_bSum_comul2 a b (fun a1 a2 b1 b2 => intRing.mul (sweedlerMul b1 a1 k) (sweedlerR a2 b2))]
    revert a b k
    decide +kernel

private def sweedlerBraidSq (a b : fin4Basis.Carrier) : intRing.Carrier :=
  if (a.1 = 0 ∨ a.1 = 1) ∧ (b.1 = 0 ∨ b.1 = 1) then 1 else 0

private theorem sweedlerBraidSq_eq : ∀ a b : sweedlerHopf.basis.Carrier, braidSqForm sweedlerCoQT a b = sweedlerBraidSq a b := by
  dsimp only [braidSqForm, sweedlerCoQT, sweedlerHopf]
  intro a b
  rw [sweedler_bSum_comul2 a b (fun a1 a2 b1 b2 => intRing.mul (sweedlerR b1 a1) (sweedlerR a2 b2))]
  revert a b
  decide +kernel

private def sweedlerCoribbon : Coribbon sweedlerCoQT where
  s := sweedlerCounit
  sInv := sweedlerCounit
  s_inv_left := by
    dsimp only [sweedlerHopf]
    intro a
    rw [sweedler_bSum_comul a (fun a1 a2 => intRing.mul (sweedlerCounit a1) (sweedlerCounit a2))]
    revert a
    decide +kernel
  s_inv_right := by
    dsimp only [sweedlerHopf]
    intro a
    rw [sweedler_bSum_comul a (fun a1 a2 => intRing.mul (sweedlerCounit a1) (sweedlerCounit a2))]
    revert a
    decide +kernel
  s_cocentral := by dsimp only [sweedlerHopf]; decide +kernel
  s_unit := by dsimp only [sweedlerHopf]; decide +kernel
  s_antipode := by dsimp only [sweedlerHopf]; decide +kernel
  s_mul := by
    intro a b
    simp only [sweedlerBraidSq_eq]
    dsimp only [sweedlerHopf]
    rw [sweedler_bSum_comul2 a b (fun a1 a2 b1 b2 => intRing.mul (intRing.mul (sweedlerCounit a1) (sweedlerCounit b1)) (sweedlerBraidSq a2 b2))]
    revert a b
    decide +kernel

private def sweedlerComod : RightComod sweedlerHopf where
  basis := unitBasis
  coact := fun _ _ c => if c.1 = 1 then (1 : Int) else (0 : Int)
  coassoc := by
    dsimp only [sweedlerHopf]
    rintro ⟨⟩ ⟨⟩ a b
    revert a b
    decide +kernel
  counit := by
    rintro ⟨⟩ ⟨⟩
    decide +kernel

end OMA.P_mo_145270

theorem OMA.solution : type_of% @OMA.S_mo_145270.main := by
  open OMA.S_mo_145270 OMA.P_mo_145270 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Coquasitriangular -> Braided Monoidal Category
    intro R H C
    refine ⟨?_, ?_, ?_⟩
    · intro V W
      exact ⟨tensorCoact_isComod H V W, braid_isComodHom C V W,
             braid_inv_left C V W, braid_inv_right C V W⟩
    · intro V V' W W' f g hf hg
      exact braid_natural C V V' W W' f g hf hg
    · intro U V W
      exact ⟨braid_hex1 C U V W, braid_hex2 C U V W, braid_yang_baxter C U V W⟩
  · -- Part 2: Coribbon -> Ribbon Category
    intro R H C K
    refine ⟨unitCoact_isComod H, twist_unit K, ?_, ?_, ?_⟩
    · intro V
      exact ⟨twist_isComodHom K V, twist_inv_left K V, twist_inv_right K V,
             dualCoact_isComod V, twist_dual K V⟩
    · intro V W f hf
      exact twist_natural K V W f hf
    · intro V W
      exact twist_balancing K V W
  · -- Part 3: Finite-rank Duality (H, r, s) <-> (H*, R, v)
    intro R H C K
    exact ⟨dualHopf H, dualQT C, dualRibbon K, comodToLeftMod H,
           fun _ => rfl, fun _ _ => ⟨HEq.rfl, HEq.rfl⟩⟩
  · -- Part 4a: Witness A (F_5[Z/4])
    refine ⟨z5Ring, z4Hopf, z4CoQT, z4Coribbon1, z4Coribbon2, z4Comod, ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 : (matMul z5Ring (braidMat z4CoQT z4Comod z4Comod) (braidMat z4CoQT z4Comod z4Comod) ((), ()) ((), ()) : Fin 5) =
          (matId z5Ring (prodBasis z4Comod.basis z4Comod.basis) ((), ()) ((), ()) : Fin 5) :=
        congrFun (congrFun h ((), ())) ((), ())
      exact absurd h0 (by decide +kernel)
    · intro h
      have h0 : (twistMat z4Coribbon1 z4Comod () () : Fin 5) = (matId z5Ring z4Comod.basis () () : Fin 5) :=
        congrFun (congrFun h ()) ()
      exact absurd h0 (by decide +kernel)
    · intro h
      have h0 : (twistMat z4Coribbon2 z4Comod () () : Fin 5) = (matId z5Ring z4Comod.basis () () : Fin 5) :=
        congrFun (congrFun h ()) ()
      exact absurd h0 (by decide +kernel)
    · intro h
      have h0 : (twistMat z4Coribbon1 z4Comod () () : Fin 5) = (twistMat z4Coribbon2 z4Comod () () : Fin 5) :=
        congrFun (congrFun h ()) ()
      exact absurd h0 (by decide +kernel)
  · -- Part 4b: Witness B (Sweedler H_4)
    refine ⟨intRing, sweedlerHopf, sweedlerCoQT, sweedlerCoribbon, sweedlerComod, ?_, ?_, ?_, ?_⟩
    · exact ⟨(1 : Fin 4), (2 : Fin 4), (3 : Fin 4), by show (sweedlerMul (1 : Fin 4) (2 : Fin 4) (3 : Fin 4) : Int) ≠ sweedlerMul (2 : Fin 4) (1 : Fin 4) (3 : Fin 4); decide +kernel⟩
    · exact ⟨(2 : Fin 4), (2 : Fin 4), (0 : Fin 4), by show (sweedlerComul (2 : Fin 4) (2 : Fin 4) (0 : Fin 4) : Int) ≠ sweedlerComul (2 : Fin 4) (0 : Fin 4) (2 : Fin 4); decide +kernel⟩
    · exact ⟨(2 : Fin 4), (2 : Fin 4), by
        show (bSum intRing fin4Basis (fun b => intRing.mul (sweedlerAntipode (2 : Fin 4) b) (sweedlerAntipode b (2 : Fin 4))) : Int) ≠
          (delta intRing fin4Basis (2 : Fin 4) (2 : Fin 4) : Int)
        decide +kernel⟩
    · intro h
      have h0 : (braidMat sweedlerCoQT sweedlerComod sweedlerComod ((), ()) ((), ()) : Int) =
          (flipMat intRing sweedlerComod.basis sweedlerComod.basis ((), ()) ((), ()) : Int) :=
        congrFun (congrFun h ((), ())) ((), ())
      exact absurd h0 (by decide +kernel)
