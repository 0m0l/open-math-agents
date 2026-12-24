import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_460734

/-!
Formalization of MathOverflow 460734:
"When does homology preserve inverse limits of Eilenberg-MacLane spaces?"

We formalize inverse limits of graded coalgebras over a commutative ring `R`
(covering both graded abelian groups `R = ℤ` and graded vector spaces `R = k`):
1. Universal property criterion: when `tensorLimCmp S a b` is injective for all `a, b`,
   any compatible graded coalgebra structure `L : LimCoalgStruct S` on `invLimMod S`
   is the categorical limit in graded `R`-coalgebras.
2. Degreewise stabilization sufficient condition: if `S` stabilizes degreewise, then
   `tensorLimCmp S a b` is bijective for all `a, b` and `invLimMod S` canonically
   carries a compatible graded coalgebra structure.
3. Negative answer for vector spaces (surjective Mittag-Leffler counterexample over `𝔽₂`):
   there exists a surjective (hence Mittag-Leffler) inverse system `S` of graded
   `𝔽₂`-vector-space coalgebras modeling `H_{≤ 2}(K(𝔽₂^{2i}, 1); 𝔽₂)` together with a
   compatible element `ω ∈ lim^{Vect}_i S_{i,2}` whose `(1,1)`-comultiplication does
   not lie in the image of `tensorLimCmp S 1 1`, so `LimCoalgStruct S` is empty.
-/

/-- A commutative ring with unity. -/
structure CommRing where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over a commutative ring `R`. -/
structure RMod (R : CommRing) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

/-- A homomorphism of `R`-modules. -/
structure RModHom {R : CommRing} (M N : RMod R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Bilinear equivalence generator on formal sums `List (M × N)` for `M ⊗_R N`. -/
inductive TensorRel {R : CommRing} (M N : RMod R) :
    List (M.carrier × N.carrier) → List (M.carrier × N.carrier) → Prop
  | swap (a b : M.carrier × N.carrier) (l1 l2 : List (M.carrier × N.carrier)) :
      TensorRel M N (l1 ++ a :: b :: l2) (l1 ++ b :: a :: l2)
  | add_left (m1 m2 : M.carrier) (n : N.carrier) (l : List (M.carrier × N.carrier)) :
      TensorRel M N ((M.add m1 m2, n) :: l) ((m1, n) :: (m2, n) :: l)
  | add_right (m : M.carrier) (n1 n2 : N.carrier) (l : List (M.carrier × N.carrier)) :
      TensorRel M N ((m, N.add n1 n2) :: l) ((m, n1) :: (m, n2) :: l)
  | smul_left (r : R.carrier) (m : M.carrier) (n : N.carrier) (l : List (M.carrier × N.carrier)) :
      TensorRel M N ((M.smul r m, n) :: l) ((m, N.smul r n) :: l)
  | zero_left (n : N.carrier) (l : List (M.carrier × N.carrier)) :
      TensorRel M N ((M.zero, n) :: l) l
  | zero_right (m : M.carrier) (l : List (M.carrier × N.carrier)) :
      TensorRel M N ((m, N.zero) :: l) l
  | cong_cons (a : M.carrier × N.carrier) {l1 l2 : List (M.carrier × N.carrier)} :
      TensorRel M N l1 l2 → TensorRel M N (a :: l1) (a :: l2)

/-- The tensor product `M ⊗_R N` of two `R`-modules, equipped with its `R`-module structure. -/
def modTensor {R : CommRing} (M N : RMod R) : RMod R where
  carrier := Quot (TensorRel M N)
  zero := Quot.mk (TensorRel M N) []
  add x y := Quot.liftOn x
    (fun l1 => Quot.liftOn y
      (fun l2 => Quot.mk (TensorRel M N) (l1 ++ l2))
      (fun _ _ h => by
        have happL : ∀ (l0 : List (M.carrier × N.carrier)) {p q},
            TensorRel M N p q → TensorRel M N (l0 ++ p) (l0 ++ q) := by
          intro l0 p q hpq
          induction l0 with
          | nil => exact hpq
          | cons a t ih => exact TensorRel.cong_cons a ih
        exact Quot.sound (happL l1 h)))
    (fun _ _ h => by
      revert y
      refine Quot.ind (fun l2 => ?_)
      have happR : ∀ {p q : List (M.carrier × N.carrier)} (l0 : List (M.carrier × N.carrier)),
          TensorRel M N p q → TensorRel M N (p ++ l0) (q ++ l0) := by
        intro p q l0 hpq
        induction hpq with
        | swap a b u v =>
          simpa [List.append_assoc] using TensorRel.swap (M := M) (N := N) a b u (v ++ l0)
        | add_left m1 m2 n l => exact TensorRel.add_left m1 m2 n (l ++ l0)
        | add_right m n1 n2 l => exact TensorRel.add_right m n1 n2 (l ++ l0)
        | smul_left r m n l => exact TensorRel.smul_left r m n (l ++ l0)
        | zero_left n l => exact TensorRel.zero_left n (l ++ l0)
        | zero_right m l => exact TensorRel.zero_right m (l ++ l0)
        | cong_cons a _ ih => exact TensorRel.cong_cons a ih
      exact Quot.sound (happR l2 h))
  neg := Quot.lift
    (fun l => Quot.mk (TensorRel M N) (l.map (fun p => (M.smul (R.neg R.one) p.1, p.2))))
    (fun _ _ h => by
      have hsz : M.smul (R.neg R.one) M.zero = M.zero := by
        have h1 : M.add (M.smul (R.neg R.one) M.zero) (M.smul (R.neg R.one) M.zero) =
            M.add (M.smul (R.neg R.one) M.zero) M.zero := by
          rw [← M.smul_add, M.zero_add, M.add_comm _ M.zero, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul (R.neg R.one) M.zero))) h1
        rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
          M.zero_add, M.zero_add] at h2
        exact h2
      induction h with
      | swap a b p q =>
        exact Quot.sound (by
          simpa [List.map_append] using TensorRel.swap (M := M) (N := N)
            (M.smul (R.neg R.one) a.1, a.2) (M.smul (R.neg R.one) b.1, b.2)
            (p.map (fun x => (M.smul (R.neg R.one) x.1, x.2)))
            (q.map (fun x => (M.smul (R.neg R.one) x.1, x.2))))
      | add_left m1 m2 n l =>
        exact Quot.sound (by
          simpa [M.smul_add] using TensorRel.add_left (M := M) (N := N)
            (M.smul (R.neg R.one) m1) (M.smul (R.neg R.one) m2) n
            (l.map (fun x => (M.smul (R.neg R.one) x.1, x.2))))
      | add_right m n1 n2 l =>
        exact Quot.sound (TensorRel.add_right (M.smul (R.neg R.one) m) n1 n2 _)
      | smul_left r m n l =>
        exact Quot.sound (by
          have hcomm : M.smul (R.neg R.one) (M.smul r m) = M.smul r (M.smul (R.neg R.one) m) := by
            rw [← M.mul_smul, R.mul_comm (R.neg R.one) r, M.mul_smul]
          simpa [hcomm] using TensorRel.smul_left (M := M) (N := N) r
            (M.smul (R.neg R.one) m) n (l.map (fun x => (M.smul (R.neg R.one) x.1, x.2))))
      | zero_left n l =>
        exact Quot.sound (by
          simpa [hsz] using TensorRel.zero_left (M := M) (N := N) n
            (l.map (fun x => (M.smul (R.neg R.one) x.1, x.2))))
      | zero_right m l =>
        exact Quot.sound (TensorRel.zero_right (M.smul (R.neg R.one) m) _)
      | cong_cons a _ ih =>
        exact congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N) ((M.smul (R.neg R.one) a.1, a.2) :: u))
          (fun _ _ h' => Quot.sound (TensorRel.cong_cons _ h'))) ih)
  smul r := Quot.lift
    (fun l => Quot.mk (TensorRel M N) (l.map (fun p => (M.smul r p.1, p.2))))
    (fun _ _ h => by
      have hsz : M.smul r M.zero = M.zero := by
        have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
          rw [← M.smul_add, M.zero_add, M.add_comm _ M.zero, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
        rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
          M.zero_add, M.zero_add] at h2
        exact h2
      induction h with
      | swap a b p q =>
        exact Quot.sound (by
          simpa [List.map_append] using TensorRel.swap (M := M) (N := N)
            (M.smul r a.1, a.2) (M.smul r b.1, b.2)
            (p.map (fun x => (M.smul r x.1, x.2))) (q.map (fun x => (M.smul r x.1, x.2))))
      | add_left m1 m2 n l =>
        exact Quot.sound (by
          simpa [M.smul_add] using TensorRel.add_left (M := M) (N := N)
            (M.smul r m1) (M.smul r m2) n (l.map (fun x => (M.smul r x.1, x.2))))
      | add_right m n1 n2 l =>
        exact Quot.sound (TensorRel.add_right (M.smul r m) n1 n2 _)
      | smul_left s m n l =>
        exact Quot.sound (by
          have hcomm : M.smul r (M.smul s m) = M.smul s (M.smul r m) := by
            rw [← M.mul_smul, R.mul_comm r s, M.mul_smul]
          simpa [hcomm] using TensorRel.smul_left (M := M) (N := N) s
            (M.smul r m) n (l.map (fun x => (M.smul r x.1, x.2))))
      | zero_left n l =>
        exact Quot.sound (by
          simpa [hsz] using TensorRel.zero_left (M := M) (N := N) n
            (l.map (fun x => (M.smul r x.1, x.2))))
      | zero_right m l =>
        exact Quot.sound (TensorRel.zero_right (M.smul r m) _)
      | cong_cons a _ ih =>
        exact congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N) ((M.smul r a.1, a.2) :: u))
          (fun _ _ h' => Quot.sound (TensorRel.cong_cons _ h'))) ih)
  add_comm x y := by
    revert x y
    have hcons_app : ∀ (a : M.carrier × N.carrier) (l : List (M.carrier × N.carrier)),
        Quot.mk (TensorRel M N) (a :: l) = Quot.mk (TensorRel M N) (l ++ [a]) := by
      intro a l
      induction l with
      | nil => rfl
      | cons b t ih =>
        exact Eq.trans (Quot.sound (TensorRel.swap a b [] t))
          (congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N) (b :: u))
            (fun _ _ h => Quot.sound (TensorRel.cong_cons b h))) ih)
    have happL : ∀ (l0 : List (M.carrier × N.carrier)) {p q},
        TensorRel M N p q → TensorRel M N (l0 ++ p) (l0 ++ q) := by
      intro l0 p q hpq
      induction l0 with
      | nil => exact hpq
      | cons a t ih => exact TensorRel.cong_cons a ih
    have happR : ∀ {p q : List (M.carrier × N.carrier)} (l0 : List (M.carrier × N.carrier)),
        TensorRel M N p q → TensorRel M N (p ++ l0) (q ++ l0) := by
      intro p q l0 hpq
      induction hpq with
      | swap a b u v =>
        simpa [List.append_assoc] using TensorRel.swap (M := M) (N := N) a b u (v ++ l0)
      | add_left m1 m2 n l => exact TensorRel.add_left m1 m2 n (l ++ l0)
      | add_right m n1 n2 l => exact TensorRel.add_right m n1 n2 (l ++ l0)
      | smul_left r m n l => exact TensorRel.smul_left r m n (l ++ l0)
      | zero_left n l => exact TensorRel.zero_left n (l ++ l0)
      | zero_right m l => exact TensorRel.zero_right m (l ++ l0)
      | cong_cons a _ ih => exact TensorRel.cong_cons a ih
    refine Quot.ind (fun l1 => Quot.ind (fun l2 => ?_))
    change Quot.mk (TensorRel M N) (l1 ++ l2) = Quot.mk (TensorRel M N) (l2 ++ l1)
    induction l1 with
    | nil => exact congrArg (Quot.mk (TensorRel M N)) (List.append_nil l2).symm
    | cons a t ih =>
      have h1 : Quot.mk (TensorRel M N) ((a :: t) ++ l2) =
          Quot.mk (TensorRel M N) ((t ++ l2) ++ [a]) := hcons_app a (t ++ l2)
      have h2 : Quot.mk (TensorRel M N) ((t ++ l2) ++ [a]) =
          Quot.mk (TensorRel M N) ((l2 ++ t) ++ [a]) :=
        congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N) (u ++ [a]))
          (fun _ _ h => Quot.sound (happR [a] h))) ih
      have h3 : Quot.mk (TensorRel M N) (l2 ++ a :: t) =
          Quot.mk (TensorRel M N) (l2 ++ (t ++ [a])) :=
        congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N) (l2 ++ u))
          (fun _ _ h => Quot.sound (happL l2 h))) (hcons_app a t)
      rw [h1, h2, h3, List.append_assoc]
  add_assoc x y z := by
    revert x y z
    refine Quot.ind (fun l1 => Quot.ind (fun l2 => Quot.ind (fun l3 =>
      congrArg (Quot.mk (TensorRel M N)) (List.append_assoc l1 l2 l3))))
  zero_add x := by
    revert x
    refine Quot.ind (fun _ => rfl)
  add_neg_cancel x := by
    revert x
    have hcons_app : ∀ (a : M.carrier × N.carrier) (l : List (M.carrier × N.carrier)),
        Quot.mk (TensorRel M N) (a :: l) = Quot.mk (TensorRel M N) (l ++ [a]) := by
      intro a l
      induction l with
      | nil => rfl
      | cons b t ih =>
        exact Eq.trans (Quot.sound (TensorRel.swap a b [] t))
          (congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N) (b :: u))
            (fun _ _ h => Quot.sound (TensorRel.cong_cons b h))) ih)
    have happR : ∀ {p q : List (M.carrier × N.carrier)} (l0 : List (M.carrier × N.carrier)),
        TensorRel M N p q → TensorRel M N (p ++ l0) (q ++ l0) := by
      intro p q l0 hpq
      induction hpq with
      | swap a b u v =>
        simpa [List.append_assoc] using TensorRel.swap (M := M) (N := N) a b u (v ++ l0)
      | add_left m1 m2 n l => exact TensorRel.add_left m1 m2 n (l ++ l0)
      | add_right m n1 n2 l => exact TensorRel.add_right m n1 n2 (l ++ l0)
      | smul_left r m n l => exact TensorRel.smul_left r m n (l ++ l0)
      | zero_left n l => exact TensorRel.zero_left n (l ++ l0)
      | zero_right m l => exact TensorRel.zero_right m (l ++ l0)
      | cong_cons a _ ih => exact TensorRel.cong_cons a ih
    have hzs : ∀ m : M.carrier, M.smul R.zero m = M.zero := by
      intro m
      have h1 : M.add (M.smul R.zero m) (M.smul R.zero m) = M.add (M.smul R.zero m) M.zero := by
        rw [← M.add_smul, R.zero_add, M.add_comm _ M.zero, M.zero_add]
      have h2 := congrArg (M.add (M.neg (M.smul R.zero m))) h1
      rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
        M.zero_add, M.zero_add] at h2
      exact h2
    refine Quot.ind (fun l => ?_)
    induction l with
    | nil => rfl
    | cons p t ih =>
      have h1 : Quot.mk (TensorRel M N) ((p :: t) ++ (M.smul (R.neg R.one) p.1, p.2) ::
          t.map (fun q => (M.smul (R.neg R.one) q.1, q.2))) =
          Quot.mk (TensorRel M N) (p :: (M.smul (R.neg R.one) p.1, p.2) ::
            (t ++ t.map (fun q => (M.smul (R.neg R.one) q.1, q.2)))) := by
        have hstep := hcons_app (M.smul (R.neg R.one) p.1, p.2) t
        have hleft := congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N)
            (p :: (u ++ t.map (fun q => (M.smul (R.neg R.one) q.1, q.2)))))
          (fun _ _ h => Quot.sound (TensorRel.cong_cons p (happR _ h)))) hstep.symm
        simpa [List.append_assoc] using hleft
      have h2 : Quot.mk (TensorRel M N) (p :: (M.smul (R.neg R.one) p.1, p.2) ::
            (t ++ t.map (fun q => (M.smul (R.neg R.one) q.1, q.2)))) =
          Quot.mk (TensorRel M N) ((M.add p.1 (M.smul (R.neg R.one) p.1), p.2) ::
            (t ++ t.map (fun q => (M.smul (R.neg R.one) q.1, q.2)))) :=
        (Quot.sound (TensorRel.add_left p.1 (M.smul (R.neg R.one) p.1) p.2 _)).symm
      have h3 : M.add p.1 (M.smul (R.neg R.one) p.1) = M.zero := by
        have h3a : M.add p.1 (M.smul (R.neg R.one) p.1) =
            M.add (M.smul R.one p.1) (M.smul (R.neg R.one) p.1) := by rw [M.one_smul]
        rw [h3a, ← M.add_smul, R.add_neg_cancel, hzs]
      have h4 : Quot.mk (TensorRel M N) ((M.zero, p.2) ::
            (t ++ t.map (fun q => (M.smul (R.neg R.one) q.1, q.2)))) =
          Quot.mk (TensorRel M N) (t ++ t.map (fun q => (M.smul (R.neg R.one) q.1, q.2))) :=
        Quot.sound (TensorRel.zero_left p.2 _)
      change Quot.mk (TensorRel M N) ((p :: t) ++ (M.smul (R.neg R.one) p.1, p.2) ::
          t.map (fun q => (M.smul (R.neg R.one) q.1, q.2))) = Quot.mk (TensorRel M N) []
      rw [h1, h2, h3, h4]
      exact ih
  smul_add r x y := by
    revert x y
    refine Quot.ind (fun l1 => Quot.ind (fun l2 =>
      congrArg (Quot.mk (TensorRel M N)) List.map_append))
  add_smul r s x := by
    revert x
    have hcons_app : ∀ (a : M.carrier × N.carrier) (l : List (M.carrier × N.carrier)),
        Quot.mk (TensorRel M N) (a :: l) = Quot.mk (TensorRel M N) (l ++ [a]) := by
      intro a l
      induction l with
      | nil => rfl
      | cons b t ih =>
        exact Eq.trans (Quot.sound (TensorRel.swap a b [] t))
          (congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N) (b :: u))
            (fun _ _ h => Quot.sound (TensorRel.cong_cons b h))) ih)
    have happR : ∀ {p q : List (M.carrier × N.carrier)} (l0 : List (M.carrier × N.carrier)),
        TensorRel M N p q → TensorRel M N (p ++ l0) (q ++ l0) := by
      intro p q l0 hpq
      induction hpq with
      | swap a b u v =>
        simpa [List.append_assoc] using TensorRel.swap (M := M) (N := N) a b u (v ++ l0)
      | add_left m1 m2 n l => exact TensorRel.add_left m1 m2 n (l ++ l0)
      | add_right m n1 n2 l => exact TensorRel.add_right m n1 n2 (l ++ l0)
      | smul_left r m n l => exact TensorRel.smul_left r m n (l ++ l0)
      | zero_left n l => exact TensorRel.zero_left n (l ++ l0)
      | zero_right m l => exact TensorRel.zero_right m (l ++ l0)
      | cong_cons a _ ih => exact TensorRel.cong_cons a ih
    refine Quot.ind (fun l => ?_)
    induction l with
    | nil => rfl
    | cons p t ih =>
      have h1 : Quot.mk (TensorRel M N)
          ((M.smul (R.add r s) p.1, p.2) :: t.map (fun q => (M.smul (R.add r s) q.1, q.2))) =
          Quot.mk (TensorRel M N)
            ((M.smul r p.1, p.2) :: (M.smul s p.1, p.2) ::
              t.map (fun q => (M.smul (R.add r s) q.1, q.2))) := by
        rw [M.add_smul]
        exact Quot.sound (TensorRel.add_left (M.smul r p.1) (M.smul s p.1) p.2 _)
      have h2 : Quot.mk (TensorRel M N)
            ((M.smul r p.1, p.2) :: (M.smul s p.1, p.2) ::
              t.map (fun q => (M.smul (R.add r s) q.1, q.2))) =
          Quot.mk (TensorRel M N)
            ((M.smul r p.1, p.2) :: (M.smul s p.1, p.2) ::
              (t.map (fun q => (M.smul r q.1, q.2)) ++ t.map (fun q => (M.smul s q.1, q.2)))) :=
        congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N)
            ((M.smul r p.1, p.2) :: (M.smul s p.1, p.2) :: u))
          (fun _ _ h => Quot.sound (TensorRel.cong_cons _ (TensorRel.cong_cons _ h)))) ih
      have h3 : Quot.mk (TensorRel M N)
            ((M.smul r p.1, p.2) :: (M.smul s p.1, p.2) ::
              (t.map (fun q => (M.smul r q.1, q.2)) ++ t.map (fun q => (M.smul s q.1, q.2)))) =
          Quot.mk (TensorRel M N)
            (((M.smul r p.1, p.2) :: t.map (fun q => (M.smul r q.1, q.2))) ++
              ((M.smul s p.1, p.2) :: t.map (fun q => (M.smul s q.1, q.2)))) := by
        have hstep := hcons_app (M.smul s p.1, p.2) (t.map (fun q => (M.smul r q.1, q.2)))
        have hleft := congrArg (Quot.lift (fun u => Quot.mk (TensorRel M N)
            ((M.smul r p.1, p.2) :: (u ++ t.map (fun q => (M.smul s q.1, q.2)))))
          (fun _ _ h => Quot.sound (TensorRel.cong_cons _ (happR _ h)))) hstep
        simpa [List.append_assoc] using hleft
      exact Eq.trans (Eq.trans h1 h2) h3
  mul_smul r s x := by
    revert x
    refine Quot.ind (fun l => ?_)
    apply congrArg (Quot.mk (TensorRel M N))
    induction l with
    | nil => rfl
    | cons p t ih =>
      exact congrArg₂ List.cons (congrArg (fun u => (u, p.2)) (M.mul_smul r s p.1)) ih
  one_smul x := by
    revert x
    refine Quot.ind (fun l => ?_)
    apply congrArg (Quot.mk (TensorRel M N))
    induction l with
    | nil => rfl
    | cons p t ih =>
      have hp : (M.smul R.one p.1, p.2) = p := by
        cases p
        exact congrArg (fun u => (u, _)) (M.one_smul _)
      exact congrArg₂ List.cons hp ih

/-- Functoriality of the tensor product on `R`-module homomorphisms. -/
def tensorMap {R : CommRing} {M M' N N' : RMod R}
    (f : RModHom M M') (g : RModHom N N') : RModHom (modTensor M N) (modTensor M' N') where
  toFun := Quot.lift
    (fun l => Quot.mk (TensorRel M' N') (l.map (fun p => (f.toFun p.1, g.toFun p.2))))
    (fun _ _ h => by
      have hfz : f.toFun M.zero = M'.zero := by
        have h1 : M'.add (f.toFun M.zero) (f.toFun M.zero) = M'.add (f.toFun M.zero) M'.zero := by
          rw [← f.map_add, M.zero_add, M'.add_comm _ M'.zero, M'.zero_add]
        have h2 := congrArg (M'.add (M'.neg (f.toFun M.zero))) h1
        rw [← M'.add_assoc, ← M'.add_assoc, M'.add_comm (M'.neg _), M'.add_neg_cancel,
          M'.zero_add, M'.zero_add] at h2
        exact h2
      have hgz : g.toFun N.zero = N'.zero := by
        have h1 : N'.add (g.toFun N.zero) (g.toFun N.zero) = N'.add (g.toFun N.zero) N'.zero := by
          rw [← g.map_add, N.zero_add, N'.add_comm _ N'.zero, N'.zero_add]
        have h2 := congrArg (N'.add (N'.neg (g.toFun N.zero))) h1
        rw [← N'.add_assoc, ← N'.add_assoc, N'.add_comm (N'.neg _), N'.add_neg_cancel,
          N'.zero_add, N'.zero_add] at h2
        exact h2
      induction h with
      | swap a b p q =>
        exact Quot.sound (by
          simpa [List.map_append] using TensorRel.swap (M := M') (N := N')
            (f.toFun a.1, g.toFun a.2) (f.toFun b.1, g.toFun b.2)
            (p.map (fun x => (f.toFun x.1, g.toFun x.2)))
            (q.map (fun x => (f.toFun x.1, g.toFun x.2))))
      | add_left m1 m2 n l =>
        exact Quot.sound (by
          simpa [f.map_add] using TensorRel.add_left (M := M') (N := N')
            (f.toFun m1) (f.toFun m2) (g.toFun n)
            (l.map (fun x => (f.toFun x.1, g.toFun x.2))))
      | add_right m n1 n2 l =>
        exact Quot.sound (by
          simpa [g.map_add] using TensorRel.add_right (M := M') (N := N')
            (f.toFun m) (g.toFun n1) (g.toFun n2)
            (l.map (fun x => (f.toFun x.1, g.toFun x.2))))
      | smul_left r m n l =>
        exact Quot.sound (by
          simpa [f.map_smul, g.map_smul] using TensorRel.smul_left (M := M') (N := N')
            r (f.toFun m) (g.toFun n) (l.map (fun x => (f.toFun x.1, g.toFun x.2))))
      | zero_left n l =>
        exact Quot.sound (by
          simpa [hfz] using TensorRel.zero_left (M := M') (N := N') (g.toFun n)
            (l.map (fun x => (f.toFun x.1, g.toFun x.2))))
      | zero_right m l =>
        exact Quot.sound (by
          simpa [hgz] using TensorRel.zero_right (M := M') (N := N') (f.toFun m)
            (l.map (fun x => (f.toFun x.1, g.toFun x.2))))
      | cong_cons a _ ih =>
        exact congrArg (Quot.lift (fun u => Quot.mk (TensorRel M' N') ((f.toFun a.1, g.toFun a.2) :: u))
          (fun _ _ h' => Quot.sound (TensorRel.cong_cons _ h'))) ih)
  map_add x y := by
    revert x y
    refine Quot.ind (fun l1 => Quot.ind (fun l2 =>
      congrArg (Quot.mk (TensorRel M' N')) List.map_append))
  map_smul r x := by
    revert x
    refine Quot.ind (fun l => ?_)
    apply congrArg (Quot.mk (TensorRel M' N'))
    induction l with
    | nil => rfl
    | cons p t ih =>
      exact congrArg₂ List.cons (congrArg (fun u => (u, g.toFun p.2)) (f.map_smul r p.1)) ih

/-- Evaluation of a left counit `ε : C₀ → R` on `C₀ ⊗_R M → M`. -/
def leftCounitAction {R : CommRing} {C0 M : RMod R} (ε : C0.carrier → R.carrier)
    (hadd : ∀ x y, ε (C0.add x y) = R.add (ε x) (ε y))
    (hsmul : ∀ r x, ε (C0.smul r x) = R.mul r (ε x))
    (hzero : ε C0.zero = R.zero) :
    (modTensor C0 M).carrier → M.carrier :=
  Quot.lift
    (fun l => l.foldr (fun p acc => M.add (M.smul (ε p.1) p.2) acc) M.zero)
    (by
      have hzs : ∀ m : M.carrier, M.smul R.zero m = M.zero := by
        intro m
        have h1 : M.add (M.smul R.zero m) (M.smul R.zero m) = M.add (M.smul R.zero m) M.zero := by
          rw [← M.add_smul, R.zero_add, M.add_comm _ M.zero, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul R.zero m))) h1
        rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
          M.zero_add, M.zero_add] at h2
        exact h2
      have hsz : ∀ r : R.carrier, M.smul r M.zero = M.zero := by
        intro r
        have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
          rw [← M.smul_add, M.zero_add, M.add_comm _ M.zero, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
        rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
          M.zero_add, M.zero_add] at h2
        exact h2
      intro l1 l2 h
      induction h with
      | swap a b p q =>
        induction p with
        | nil =>
          simp only [List.nil_append, List.foldr_cons]
          rw [← M.add_assoc, M.add_comm (M.smul (ε a.1) a.2), M.add_assoc]
        | cons x t ih =>
          simp only [List.cons_append, List.foldr_cons]
          exact congrArg (M.add _) ih
      | add_left m1 m2 n l =>
        simp only [List.foldr_cons, hadd, M.add_smul, M.add_assoc]
      | add_right m n1 n2 l =>
        simp only [List.foldr_cons, M.smul_add, M.add_assoc]
      | smul_left r m n l =>
        simp only [List.foldr_cons, hsmul]
        rw [R.mul_comm r, M.mul_smul]
      | zero_left n l =>
        simp only [List.foldr_cons, hzero, hzs, M.zero_add]
      | zero_right m l =>
        simp only [List.foldr_cons, hsz, M.zero_add]
      | cong_cons a _ ih =>
        simp only [List.foldr_cons]
        exact congrArg (M.add _) ih)

/-- Evaluation of a right counit `ε : C₀ → R` on `M ⊗_R C₀ → M`. -/
def rightCounitAction {R : CommRing} {M C0 : RMod R} (ε : C0.carrier → R.carrier)
    (hadd : ∀ x y, ε (C0.add x y) = R.add (ε x) (ε y))
    (hsmul : ∀ r x, ε (C0.smul r x) = R.mul r (ε x))
    (hzero : ε C0.zero = R.zero) :
    (modTensor M C0).carrier → M.carrier :=
  Quot.lift
    (fun l => l.foldr (fun p acc => M.add (M.smul (ε p.2) p.1) acc) M.zero)
    (by
      have hzs : ∀ m : M.carrier, M.smul R.zero m = M.zero := by
        intro m
        have h1 : M.add (M.smul R.zero m) (M.smul R.zero m) = M.add (M.smul R.zero m) M.zero := by
          rw [← M.add_smul, R.zero_add, M.add_comm _ M.zero, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul R.zero m))) h1
        rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
          M.zero_add, M.zero_add] at h2
        exact h2
      have hsz : ∀ r : R.carrier, M.smul r M.zero = M.zero := by
        intro r
        have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
          rw [← M.smul_add, M.zero_add, M.add_comm _ M.zero, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
        rw [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg _), M.add_neg_cancel,
          M.zero_add, M.zero_add] at h2
        exact h2
      intro l1 l2 h
      induction h with
      | swap a b p q =>
        induction p with
        | nil =>
          simp only [List.nil_append, List.foldr_cons]
          rw [← M.add_assoc, M.add_comm (M.smul (ε a.2) a.1), M.add_assoc]
        | cons x t ih =>
          simp only [List.cons_append, List.foldr_cons]
          exact congrArg (M.add _) ih
      | add_left m1 m2 n l =>
        simp only [List.foldr_cons, M.smul_add, M.add_assoc]
      | add_right m n1 n2 l =>
        simp only [List.foldr_cons, hadd, M.add_smul, M.add_assoc]
      | smul_left r m n l =>
        simp only [List.foldr_cons, hsmul, R.mul_comm r, M.mul_smul]
      | zero_left n l =>
        simp only [List.foldr_cons, hsz, M.zero_add]
      | zero_right m l =>
        simp only [List.foldr_cons, hzero, hzs, M.zero_add]
      | cong_cons a _ ih =>
        simp only [List.foldr_cons]
        exact congrArg (M.add _) ih)

/-- A graded `R`-coalgebra `C = ⨁_{d ∈ ℕ} C_d` with graded comultiplication
`Δ_{a,b} : C_{a+b} → C_a ⊗_R C_b` and counit `ε : C₀ → R`. -/
structure GradedCoalg (R : CommRing) where
  deg : Nat → RMod R
  comul : (a b : Nat) → RModHom (deg (a + b)) (modTensor (deg a) (deg b))
  counit : (deg 0).carrier → R.carrier
  counit_add : ∀ x y, counit ((deg 0).add x y) = R.add (counit x) (counit y)
  counit_smul : ∀ r x, counit ((deg 0).smul r x) = R.mul r (counit x)
  counit_zero : counit (deg 0).zero = R.zero
  left_counit : ∀ (d : Nat) (x : (deg d).carrier),
    leftCounitAction counit counit_add counit_smul counit_zero
      ((comul 0 d).toFun ((Nat.zero_add d).symm ▸ x)) = x
  right_counit : ∀ (d : Nat) (x : (deg d).carrier),
    rightCounitAction counit counit_add counit_smul counit_zero
      ((comul d 0).toFun x) = x

/-- A morphism of graded `R`-coalgebras. -/
structure GradedCoalgHom {R : CommRing} (C D : GradedCoalg R) where
  degMap : (d : Nat) → RModHom (C.deg d) (D.deg d)
  map_comul : ∀ a b x,
    (tensorMap (degMap a) (degMap b)).toFun ((C.comul a b).toFun x) =
      (D.comul a b).toFun ((degMap (a + b)).toFun x)
  map_counit : ∀ x, D.counit ((degMap 0).toFun x) = C.counit x

/-- An inverse system `⋯ → C₂ → C₁ → C₀` of graded `R`-coalgebras. -/
structure CoalgInvSys (R : CommRing) where
  obj : Nat → GradedCoalg R
  step : (i : Nat) → GradedCoalgHom (obj (i + 1)) (obj i)

/-- Degreewise inverse limit `lim^{Mod}_i C_{i,d}` as an `R`-module. -/
def invLimMod {R : CommRing} (S : CoalgInvSys R) (d : Nat) : RMod R where
  carrier := { seq : (i : Nat) → ((S.obj i).deg d).carrier //
    ∀ i, ((S.step i).degMap d).toFun (seq (i + 1)) = seq i }
  zero := ⟨fun i => ((S.obj i).deg d).zero, fun i => by
    let M := (S.obj (i + 1)).deg d
    let N := (S.obj i).deg d
    let f := (S.step i).degMap d
    have h1 : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
      rw [← f.map_add, M.zero_add, N.add_comm _ N.zero, N.zero_add]
    have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
    rw [← N.add_assoc, ← N.add_assoc, N.add_comm (N.neg _), N.add_neg_cancel,
      N.zero_add, N.zero_add] at h2
    exact h2⟩
  add x y := ⟨fun i => ((S.obj i).deg d).add (x.1 i) (y.1 i), fun i => by
    rw [((S.step i).degMap d).map_add, x.2 i, y.2 i]⟩
  neg x := ⟨fun i => ((S.obj i).deg d).neg (x.1 i), fun i => by
    let M := (S.obj (i + 1)).deg d
    let N := (S.obj i).deg d
    let f := (S.step i).degMap d
    have h1 : N.add (f.toFun (x.1 (i + 1))) (f.toFun (M.neg (x.1 (i + 1)))) =
        N.add (x.1 i) (N.neg (x.1 i)) := by
      rw [← f.map_add, M.add_neg_cancel, N.add_neg_cancel]
      have h0 : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
        rw [← f.map_add, M.zero_add, N.add_comm _ N.zero, N.zero_add]
      have h0' := congrArg (N.add (N.neg (f.toFun M.zero))) h0
      rw [← N.add_assoc, ← N.add_assoc, N.add_comm (N.neg _), N.add_neg_cancel,
        N.zero_add, N.zero_add] at h0'
      exact h0'
    rw [x.2 i] at h1
    have h2 := congrArg (N.add (N.neg (x.1 i))) h1
    rw [← N.add_assoc, ← N.add_assoc, N.add_comm (N.neg _), N.add_neg_cancel,
      N.zero_add, N.zero_add] at h2
    exact h2⟩
  smul r x := ⟨fun i => ((S.obj i).deg d).smul r (x.1 i), fun i => by
    rw [((S.step i).degMap d).map_smul, x.2 i]⟩
  add_comm x y := Subtype.ext (funext fun i => ((S.obj i).deg d).add_comm (x.1 i) (y.1 i))
  add_assoc x y z := Subtype.ext (funext fun i => ((S.obj i).deg d).add_assoc (x.1 i) (y.1 i) (z.1 i))
  zero_add x := Subtype.ext (funext fun i => ((S.obj i).deg d).zero_add (x.1 i))
  add_neg_cancel x := Subtype.ext (funext fun i => ((S.obj i).deg d).add_neg_cancel (x.1 i))
  smul_add r x y := Subtype.ext (funext fun i => ((S.obj i).deg d).smul_add r (x.1 i) (y.1 i))
  add_smul r s x := Subtype.ext (funext fun i => ((S.obj i).deg d).add_smul r s (x.1 i))
  mul_smul r s x := Subtype.ext (funext fun i => ((S.obj i).deg d).mul_smul r s (x.1 i))
  one_smul x := Subtype.ext (funext fun i => ((S.obj i).deg d).one_smul (x.1 i))

/-- Canonical projection `π_i : lim^{Mod}_j C_{j,d} → C_{i,d}`. -/
def invLimProj {R : CommRing} (S : CoalgInvSys R) (d i : Nat) :
    RModHom (invLimMod S d) ((S.obj i).deg d) where
  toFun x := x.1 i
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Limit of pairwise tensor products `lim_i (C_{i,a} ⊗_R C_{i,b})`. -/
def invLimTensorCarrier {R : CommRing} (S : CoalgInvSys R) (a b : Nat) : Type :=
  { seq : (i : Nat) → (modTensor ((S.obj i).deg a) ((S.obj i).deg b)).carrier //
    ∀ i, (tensorMap ((S.step i).degMap a) ((S.step i).degMap b)).toFun (seq (i + 1)) = seq i }

/-- Canonical tensor-limit comparison map
`Φ : (lim_i C_{i,a}) ⊗_R (lim_i C_{i,b}) → lim_i (C_{i,a} ⊗_R C_{i,b})`. -/
def tensorLimCmp {R : CommRing} (S : CoalgInvSys R) (a b : Nat) :
    (modTensor (invLimMod S a) (invLimMod S b)).carrier → invLimTensorCarrier S a b :=
  fun t =>
    ⟨fun i => (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun t,
      fun i => by
        revert t
        refine Quot.ind (fun l => ?_)
        apply congrArg (Quot.mk (TensorRel ((S.obj i).deg a) ((S.obj i).deg b)))
        induction l with
        | nil => rfl
        | cons p rest ih =>
          exact congrArg₂ List.cons (congrArg₂ Prod.mk (p.1.2 i) (p.2.2 i)) ih⟩

/-- Levelwise comultiplication `Δ_L : lim_i C_{i,a+b} → lim_i (C_{i,a} ⊗_R C_{i,b})`. -/
def invLimComulRaw {R : CommRing} (S : CoalgInvSys R) (a b : Nat)
    (x : (invLimMod S (a + b)).carrier) : invLimTensorCarrier S a b :=
  ⟨fun i => ((S.obj i).comul a b).toFun (x.1 i),
    fun i => by
      rw [(S.step i).map_comul a b (x.1 (i + 1)), x.2 i]⟩

/-- A cone over `S` in the category of graded `R`-coalgebras. -/
structure CoalgCone {R : CommRing} (S : CoalgInvSys R) (D : GradedCoalg R) where
  leg : (i : Nat) → GradedCoalgHom D (S.obj i)
  compat : ∀ i d x, ((S.step i).degMap d).toFun ((leg (i + 1)).degMap d |>.toFun x) =
    ((leg i).degMap d).toFun x

/-- A graded `R`-coalgebra structure on the degreewise module limit `invLimMod S`
that is compatible with every projection `π_i : invLimMod S → S.obj i`. -/
structure LimCoalgStruct {R : CommRing} (S : CoalgInvSys R) where
  comul : (a b : Nat) → RModHom (invLimMod S (a + b)) (modTensor (invLimMod S a) (invLimMod S b))
  counit : (invLimMod S 0).carrier → R.carrier
  counit_add : ∀ x y, counit ((invLimMod S 0).add x y) = R.add (counit x) (counit y)
  counit_smul : ∀ r x, counit ((invLimMod S 0).smul r x) = R.mul r (counit x)
  counit_zero : counit (invLimMod S 0).zero = R.zero
  left_counit : ∀ (d : Nat) (x : (invLimMod S d).carrier),
    leftCounitAction counit counit_add counit_smul counit_zero
      ((comul 0 d).toFun ((Nat.zero_add d).symm ▸ x)) = x
  right_counit : ∀ (d : Nat) (x : (invLimMod S d).carrier),
    rightCounitAction counit counit_add counit_smul counit_zero
      ((comul d 0).toFun x) = x
  compat_comul : ∀ i a b x,
    (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun ((comul a b).toFun x) =
      ((S.obj i).comul a b).toFun (x.1 i)
  compat_counit : ∀ x, counit x = (S.obj 0).counit (x.1 0)

def LimCoalgStruct.toGradedCoalg {R : CommRing} {S : CoalgInvSys R} (L : LimCoalgStruct S) :
    GradedCoalg R where
  deg := invLimMod S
  comul := L.comul
  counit := L.counit
  counit_add := L.counit_add
  counit_smul := L.counit_smul
  counit_zero := L.counit_zero
  left_counit := L.left_counit
  right_counit := L.right_counit

/-- Constructive degreewise stabilization data for an inverse system `S`: in each
degree `d`, for all `i ≥ bound d`, the transition map `S.step i` is an isomorphism of
`R`-modules with explicit inverse `inv d i h`. -/
structure DegreewiseStabilization {R : CommRing} (S : CoalgInvSys R) where
  bound : Nat → Nat
  inv : (d i : Nat) → bound d ≤ i → RModHom ((S.obj i).deg d) ((S.obj (i + 1)).deg d)
  left_inv : ∀ d i (h : bound d ≤ i) x,
    (inv d i h).toFun (((S.step i).degMap d).toFun x) = x
  right_inv : ∀ d i (h : bound d ≤ i) y,
    ((S.step i).degMap d).toFun ((inv d i h).toFun y) = y

/-- The field `𝔽₂ = {false, true}` as a `CommRing`. -/
def f2Ring : CommRing where
  carrier := Bool
  zero := false
  one := true
  add := xor
  neg a := a
  mul := and
  add_comm a b := by cases a <;> cases b <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg_cancel a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Main theorem for MathOverflow 460734:
1. Universal property criterion: for any inverse system `S` of graded `R`-coalgebras
   whose tensor-limit comparison map `tensorLimCmp S a b` is injective for all `a, b`,
   any compatible graded coalgebra structure `L : LimCoalgStruct S` on `invLimMod S`
   satisfies the universal property of the categorical limit in graded `R`-coalgebras.
2. Degreewise stabilization sufficient condition: if `S` stabilizes degreewise, then
   for all `a, b`, `tensorLimCmp S a b` is bijective, and `invLimMod S` canonically
   carries a compatible graded coalgebra structure `LimCoalgStruct S`.
3. Negative answer for vector spaces (surjective Mittag-Leffler counterexample over `𝔽₂`):
   there exists an inverse system `S` of graded `𝔽₂`-vector-space coalgebras whose
   transition maps are surjective in every degree (hence Mittag-Leffler), together with
   a compatible element `ω ∈ lim^{Vect}_i S_{i,2}` whose `(1,1)`-comultiplication
   `invLimComulRaw S 1 1 ω` does NOT lie in the image of `tensorLimCmp S 1 1` (and
   consequently `LimCoalgStruct S` is empty). -/
theorem main :
    (∀ (R : CommRing) (S : CoalgInvSys R) (L : LimCoalgStruct S),
      (∀ a b t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2) →
      ∀ (D : GradedCoalg R) (cone : CoalgCone S D),
        ∃ u : GradedCoalgHom D L.toGradedCoalg,
          (∀ i d x, ((u.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) ∧
          (∀ v : GradedCoalgHom D L.toGradedCoalg,
            (∀ i d x, ((v.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) →
            ∀ d x, (v.degMap d).toFun x = (u.degMap d).toFun x)) ∧
    (∀ (R : CommRing) (S : CoalgInvSys R),
      DegreewiseStabilization S →
      (∀ a b,
        (∀ t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2) ∧
        (∀ y, ∃ t, tensorLimCmp S a b t = y)) ∧
      Nonempty (LimCoalgStruct S)) ∧
    (∃ S : CoalgInvSys f2Ring,
      (∀ i d y, ∃ x, ((S.step i).degMap d).toFun x = y) ∧
      (∃ ω : (invLimMod S 2).carrier,
        ∀ t : (modTensor (invLimMod S 1) (invLimMod S 1)).carrier,
          tensorLimCmp S 1 1 t ≠ invLimComulRaw S 1 1 ω) ∧
      (LimCoalgStruct S → False)) := by
  sorry

end OMA.S_mo_460734
