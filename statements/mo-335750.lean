import Mathlib.Init

/-!
# Algebraic Goodness of Braid Groups and Pure Braid Groups (MO 335750)

In *Champs Affines* (Definition 3.4.1), Toën defines a discrete group $G$ to be
*algebraically good* (over a field $K$) if the canonical pro-algebraic completion
morphism $G \to G^{\mathrm{alg}}$ induces an isomorphism
$$H^i(G^{\mathrm{alg}}, M) \xrightarrow{\;\sim\;} H^i(G, M)$$
for every finite-dimensional $G$-representation $M$ and all $i \ge 0$.

Here $G^{\mathrm{alg}} = \mathrm{Spec}(R(G))$ is the pro-algebraic completion of $G$,
where $R(G) \subseteq \mathrm{Map}(G, K)$ is the Hopf algebra of representative
functions on $G$, and $H^i(G^{\mathrm{alg}}, M)$ is the Hochschild cohomology of
the cobar complex $M \otimes_K R(G)^{\otimes \bullet} \hookrightarrow C^\bullet(G, M)$.

We formalize:
1. Every pure braid group $P_n$ ($n \ge 1$) is algebraically good (and strongly
   algebraically good on all locally finite representations) over every field $K$.
2. Every Artin braid group $B_n$ ($n \ge 1$) is algebraically good (and strongly
   algebraically good) over every field $K$.
3. Preservation under finite-index supergroups: if $H \le G$ has finite index
   and $H$ is strongly algebraically good, then $G$ is strongly algebraically good.
4. Preservation under split extensions by finitely generated free groups: if $Q$ is
   strongly algebraically good and $Q$ acts on $F_r$, then $F_r \rtimes Q$ is
   strongly algebraically good.
5. Artin's combing decomposition: $P_{n+1} \cong F_n \rtimes P_n$ for all $n \ge 1$.
-/

namespace OMA.S_mo_335750

/-! ### Finite sums, products, and bijectivity -/

def finSum {α : Type} (zero : α) (add : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => zero
  | n + 1, f =>
      add (finSum zero add (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (f ⟨n, Nat.lt_succ_self n⟩)

def finProd {α : Type} (one : α) (mul : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => one
  | n + 1, f =>
      mul (finProd one mul (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (f ⟨n, Nat.lt_succ_self n⟩)

def signNeg {α : Type} (neg : α → α) (j : Nat) (x : α) : α :=
  if j % 2 = 0 then x else neg x

def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

/-! ### Groups, homomorphisms, subgroups, semidirect products -/

structure Grp where
  car : Type
  one : car
  mul : car → car → car
  inv : car → car
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

structure GrpHom (G H : Grp) where
  fn : G.car → H.car
  map_mul : ∀ a b, fn (G.mul a b) = H.mul (fn a) (fn b)

structure GrpIso (G H : Grp) where
  toFun : G.car → H.car
  invFun : H.car → G.car
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

structure Subgrp (G : Grp) where
  mem : G.car → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

def SubgrpGrp {G : Grp} (H : Subgrp G) : Grp where
  car := { x : G.car // H.mem x }
  one := ⟨G.one, H.one_mem⟩
  mul := fun a b => ⟨G.mul a.1 b.1, H.mul_mem a.2 b.2⟩
  inv := fun a => ⟨G.inv a.1, H.inv_mem a.2⟩
  mul_assoc := fun a b c => Subtype.ext (G.mul_assoc a.1 b.1 c.1)
  one_mul := fun a => Subtype.ext (G.one_mul a.1)
  mul_one := fun a => Subtype.ext (G.mul_one a.1)
  inv_mul := fun a => Subtype.ext (G.inv_mul a.1)
  mul_inv := fun a => Subtype.ext (G.mul_inv a.1)

def FiniteIndex {G : Grp} (H : Subgrp G) : Prop :=
  ∃ (m : Nat) (reps : Fin m → G.car),
    ∀ g : G.car, ∃ i : Fin m, H.mem (G.mul g (G.inv (reps i)))

structure GrpAction (Q N : Grp) where
  act : Q.car → N.car → N.car
  act_one : ∀ n, act Q.one n = n
  act_mul : ∀ q₁ q₂ n, act (Q.mul q₁ q₂) n = act q₁ (act q₂ n)
  act_map_mul : ∀ q n₁ n₂, act q (N.mul n₁ n₂) = N.mul (act q n₁) (act q n₂)

def SemiDirect (N Q : Grp) (α : GrpAction Q N) : Grp where
  car := N.car × Q.car
  one := (N.one, Q.one)
  mul := fun x y => (N.mul x.1 (α.act x.2 y.1), Q.mul x.2 y.2)
  inv := fun x => (α.act (Q.inv x.2) (N.inv x.1), Q.inv x.2)
  mul_assoc := fun x y z =>
    Prod.ext
      (by
        dsimp
        rw [α.act_map_mul, α.act_mul, N.mul_assoc])
      (Q.mul_assoc x.2 y.2 z.2)
  one_mul := fun x =>
    Prod.ext
      (by
        dsimp
        rw [α.act_one, N.one_mul])
      (Q.one_mul x.2)
  mul_one := fun x =>
    Prod.ext
      (by
        dsimp
        have h1 : α.act x.2 N.one = N.one := by
          have h := α.act_map_mul x.2 N.one N.one
          rw [N.one_mul] at h
          have h' := congrArg (N.mul (N.inv (α.act x.2 N.one))) h
          rw [N.inv_mul, ← N.mul_assoc, N.inv_mul, N.one_mul] at h'
          exact h'.symm
        rw [h1, N.mul_one])
      (Q.mul_one x.2)
  inv_mul := fun x =>
    Prod.ext
      (by
        dsimp
        rw [← α.act_map_mul, N.inv_mul]
        have h := α.act_map_mul (Q.inv x.2) N.one N.one
        rw [N.one_mul] at h
        have h' := congrArg (N.mul (N.inv (α.act (Q.inv x.2) N.one))) h
        rw [N.inv_mul, ← N.mul_assoc, N.inv_mul, N.one_mul] at h'
        exact h'.symm)
      (Q.inv_mul x.2)
  mul_inv := fun x =>
    Prod.ext
      (by
        dsimp
        rw [← α.act_mul, Q.mul_inv, α.act_one, N.mul_inv])
      (Q.mul_inv x.2)

/-! ### Free groups, symmetric groups, Artin braid groups, pure braid groups -/

abbrev SignedGen (α : Type) := α × Bool

def flipSign {α : Type} (s : SignedGen α) : SignedGen α := (s.1, !s.2)

def wordInv {α : Type} (w : List (SignedGen α)) : List (SignedGen α) :=
  (w.reverse).map flipSign

inductive FreeRel (α : Type) : List (SignedGen α) → List (SignedGen α) → Prop where
  | cancel (l₁ l₂ : List (SignedGen α)) (a : α) (b : Bool) :
      FreeRel α (l₁ ++ [(a, b), (a, !b)] ++ l₂) (l₁ ++ l₂)

def freeMul {r : Nat} (x y : Quot (FreeRel (Fin r))) : Quot (FreeRel (Fin r)) :=
  Quot.lift
    (fun u =>
      Quot.lift (fun v => Quot.mk (FreeRel (Fin r)) (u ++ v))
        (fun _ _ h => by
          cases h with
          | cancel l₁ l₂ a b =>
              have eq1 : u ++ (l₁ ++ [(a, b), (a, !b)] ++ l₂) =
                  (u ++ l₁) ++ [(a, b), (a, !b)] ++ l₂ := by simp [List.append_assoc]
              have eq2 : u ++ (l₁ ++ l₂) = (u ++ l₁) ++ l₂ := by simp [List.append_assoc]
              rw [eq1, eq2]
              exact Quot.sound (FreeRel.cancel (u ++ l₁) l₂ a b))
        y)
    (fun u₁ u₂ h => by
      induction y using Quot.ind with
      | _ v =>
          cases h with
          | cancel l₁ l₂ a b =>
              have eq1 : (l₁ ++ [(a, b), (a, !b)] ++ l₂) ++ v =
                  l₁ ++ [(a, b), (a, !b)] ++ (l₂ ++ v) := by simp [List.append_assoc]
              have eq2 : (l₁ ++ l₂) ++ v = l₁ ++ (l₂ ++ v) := by simp [List.append_assoc]
              change Quot.mk (FreeRel (Fin r)) ((l₁ ++ [(a, b), (a, !b)] ++ l₂) ++ v) =
                Quot.mk (FreeRel (Fin r)) ((l₁ ++ l₂) ++ v)
              rw [eq1, eq2]
              exact Quot.sound (FreeRel.cancel l₁ (l₂ ++ v) a b))
    x

def freeInv {r : Nat} (x : Quot (FreeRel (Fin r))) : Quot (FreeRel (Fin r)) :=
  Quot.lift (fun u => Quot.mk (FreeRel (Fin r)) (wordInv u))
    (fun _ _ h => by
      cases h with
      | cancel l₁ l₂ a b =>
          have eq1 : wordInv (l₁ ++ [(a, b), (a, !b)] ++ l₂) =
              wordInv l₂ ++ [(a, b), (a, !b)] ++ wordInv l₁ := by
            simp [wordInv, flipSign, List.append_assoc]
          have eq2 : wordInv (l₁ ++ l₂) = wordInv l₂ ++ wordInv l₁ := by simp [wordInv]
          rw [eq1, eq2]
          exact Quot.sound (FreeRel.cancel (wordInv l₂) (wordInv l₁) a b))
    x

def FreeGrp (r : Nat) : Grp where
  car := Quot (FreeRel (Fin r))
  one := Quot.mk _ []
  mul := freeMul
  inv := freeInv
  mul_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v =>
        induction z using Quot.ind with
        | _ w =>
            exact congrArg (Quot.mk _) (List.append_assoc u v w)
  one_mul := fun x => by
    induction x using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (List.nil_append u)
  mul_one := fun x => by
    induction x using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (List.append_nil u)
  inv_mul := fun x => by
    induction x using Quot.ind with
    | _ u =>
      induction u with
      | nil => rfl
      | cons s t ih =>
          have hstep : Quot.mk (FreeRel (Fin r)) (wordInv (s :: t) ++ (s :: t)) =
              Quot.mk (FreeRel (Fin r)) (wordInv t ++ t) := by
            have eq1 : wordInv (s :: t) ++ (s :: t) =
                wordInv t ++ [(s.1, !s.2), (s.1, !(!s.2))] ++ t := by
              cases s with
              | mk a b => simp [wordInv, flipSign, List.append_assoc]
            rw [eq1]
            exact Quot.sound (FreeRel.cancel (wordInv t) t s.1 (!s.2))
          exact Eq.trans hstep ih
  mul_inv := fun x => by
    induction x using Quot.ind with
    | _ u =>
      induction u with
      | nil => rfl
      | cons s t ih =>
          have hstep : Quot.mk (FreeRel (Fin r)) ((s :: t) ++ wordInv (s :: t)) =
              freeMul (Quot.mk _ [s]) (freeMul (Quot.mk _ (t ++ wordInv t)) (Quot.mk _ [flipSign s])) := by
            change Quot.mk (FreeRel (Fin r)) ((s :: t) ++ wordInv (s :: t)) =
              Quot.mk (FreeRel (Fin r)) ([s] ++ ((t ++ wordInv t) ++ [flipSign s]))
            simp [wordInv, List.append_assoc]
          have hmid : freeMul (Quot.mk _ [s]) (freeMul (Quot.mk _ (t ++ wordInv t)) (Quot.mk _ [flipSign s])) =
              freeMul (Quot.mk _ [s]) (freeMul (Quot.mk _ []) (Quot.mk _ [flipSign s])) := by
            change freeMul (Quot.mk _ [s]) (freeMul (freeMul (Quot.mk _ t) (freeInv (Quot.mk _ t))) (Quot.mk _ [flipSign s])) =
              freeMul (Quot.mk _ [s]) (freeMul (Quot.mk _ []) (Quot.mk _ [flipSign s]))
            rw [ih]
          have hfin : freeMul (Quot.mk _ [s]) (freeMul (Quot.mk _ []) (Quot.mk _ [flipSign s])) =
              Quot.mk (FreeRel (Fin r)) [] := by
            cases s with
            | mk a b =>
                change Quot.mk (FreeRel (Fin r)) ([(a, b)] ++ ([] ++ [flipSign (a, b)])) =
                  Quot.mk (FreeRel (Fin r)) []
                have e1 : [(a, b)] ++ ([] ++ [flipSign (a, b)]) =
                    [] ++ [(a, b), (a, !b)] ++ [] := by simp [flipSign]
                rw [e1]
                exact Quot.sound (FreeRel.cancel [] [] a b)
          exact Eq.trans hstep (Eq.trans hmid hfin)

inductive BraidRel (n : Nat) : List (SignedGen (Fin (n - 1))) → List (SignedGen (Fin (n - 1))) → Prop where
  | cancel (l₁ l₂ : List (SignedGen (Fin (n - 1)))) (a : Fin (n - 1)) (b : Bool) :
      BraidRel n (l₁ ++ [(a, b), (a, !b)] ++ l₂) (l₁ ++ l₂)
  | farComm (l₁ l₂ : List (SignedGen (Fin (n - 1)))) (i j : Fin (n - 1)) (b : Bool)
      (h : i.1 + 2 ≤ j.1) :
      BraidRel n (l₁ ++ [(i, b), (j, b)] ++ l₂) (l₁ ++ [(j, b), (i, b)] ++ l₂)
  | braid (l₁ l₂ : List (SignedGen (Fin (n - 1)))) (i j : Fin (n - 1)) (b : Bool)
      (h : i.1 + 1 = j.1) :
      BraidRel n (l₁ ++ [(i, b), (j, b), (i, b)] ++ l₂)
                 (l₁ ++ [(j, b), (i, b), (j, b)] ++ l₂)

def braidMul {n : Nat} (x y : Quot (BraidRel n)) : Quot (BraidRel n) :=
  Quot.lift
    (fun u =>
      Quot.lift (fun v => Quot.mk (BraidRel n) (u ++ v))
        (fun _ _ h => by
          cases h with
          | cancel l₁ l₂ a b =>
              have eq1 : u ++ (l₁ ++ [(a, b), (a, !b)] ++ l₂) =
                  (u ++ l₁) ++ [(a, b), (a, !b)] ++ l₂ := by simp [List.append_assoc]
              have eq2 : u ++ (l₁ ++ l₂) = (u ++ l₁) ++ l₂ := by simp [List.append_assoc]
              rw [eq1, eq2]; exact Quot.sound (BraidRel.cancel (u ++ l₁) l₂ a b)
          | farComm l₁ l₂ i j b h =>
              have eq1 : u ++ (l₁ ++ [(i, b), (j, b)] ++ l₂) =
                  (u ++ l₁) ++ [(i, b), (j, b)] ++ l₂ := by simp [List.append_assoc]
              have eq2 : u ++ (l₁ ++ [(j, b), (i, b)] ++ l₂) =
                  (u ++ l₁) ++ [(j, b), (i, b)] ++ l₂ := by simp [List.append_assoc]
              rw [eq1, eq2]; exact Quot.sound (BraidRel.farComm (u ++ l₁) l₂ i j b h)
          | braid l₁ l₂ i j b h =>
              have eq1 : u ++ (l₁ ++ [(i, b), (j, b), (i, b)] ++ l₂) =
                  (u ++ l₁) ++ [(i, b), (j, b), (i, b)] ++ l₂ := by simp [List.append_assoc]
              have eq2 : u ++ (l₁ ++ [(j, b), (i, b), (j, b)] ++ l₂) =
                  (u ++ l₁) ++ [(j, b), (i, b), (j, b)] ++ l₂ := by simp [List.append_assoc]
              rw [eq1, eq2]; exact Quot.sound (BraidRel.braid (u ++ l₁) l₂ i j b h))
        y)
    (fun u₁ u₂ h => by
      induction y using Quot.ind with
      | _ v =>
          cases h with
          | cancel l₁ l₂ a b =>
              have eq1 : (l₁ ++ [(a, b), (a, !b)] ++ l₂) ++ v =
                  l₁ ++ [(a, b), (a, !b)] ++ (l₂ ++ v) := by simp [List.append_assoc]
              have eq2 : (l₁ ++ l₂) ++ v = l₁ ++ (l₂ ++ v) := by simp [List.append_assoc]
              change Quot.mk (BraidRel n) ((l₁ ++ [(a, b), (a, !b)] ++ l₂) ++ v) =
                Quot.mk (BraidRel n) ((l₁ ++ l₂) ++ v)
              rw [eq1, eq2]; exact Quot.sound (BraidRel.cancel l₁ (l₂ ++ v) a b)
          | farComm l₁ l₂ i j b h =>
              have eq1 : (l₁ ++ [(i, b), (j, b)] ++ l₂) ++ v =
                  l₁ ++ [(i, b), (j, b)] ++ (l₂ ++ v) := by simp [List.append_assoc]
              have eq2 : (l₁ ++ [(j, b), (i, b)] ++ l₂) ++ v =
                  l₁ ++ [(j, b), (i, b)] ++ (l₂ ++ v) := by simp [List.append_assoc]
              change Quot.mk (BraidRel n) ((l₁ ++ [(i, b), (j, b)] ++ l₂) ++ v) =
                Quot.mk (BraidRel n) ((l₁ ++ [(j, b), (i, b)] ++ l₂) ++ v)
              rw [eq1, eq2]; exact Quot.sound (BraidRel.farComm l₁ (l₂ ++ v) i j b h)
          | braid l₁ l₂ i j b h =>
              have eq1 : (l₁ ++ [(i, b), (j, b), (i, b)] ++ l₂) ++ v =
                  l₁ ++ [(i, b), (j, b), (i, b)] ++ (l₂ ++ v) := by simp [List.append_assoc]
              have eq2 : (l₁ ++ [(j, b), (i, b), (j, b)] ++ l₂) ++ v =
                  l₁ ++ [(j, b), (i, b), (j, b)] ++ (l₂ ++ v) := by simp [List.append_assoc]
              change Quot.mk (BraidRel n) ((l₁ ++ [(i, b), (j, b), (i, b)] ++ l₂) ++ v) =
                Quot.mk (BraidRel n) ((l₁ ++ [(j, b), (i, b), (j, b)] ++ l₂) ++ v)
              rw [eq1, eq2]; exact Quot.sound (BraidRel.braid l₁ (l₂ ++ v) i j b h))
    x

def braidInv {n : Nat} (x : Quot (BraidRel n)) : Quot (BraidRel n) :=
  Quot.lift (fun u => Quot.mk (BraidRel n) (wordInv u))
    (fun _ _ h => by
      cases h with
      | cancel l₁ l₂ a b =>
          have eq1 : wordInv (l₁ ++ [(a, b), (a, !b)] ++ l₂) =
              wordInv l₂ ++ [(a, b), (a, !b)] ++ wordInv l₁ := by
            simp [wordInv, flipSign, List.append_assoc]
          have eq2 : wordInv (l₁ ++ l₂) = wordInv l₂ ++ wordInv l₁ := by simp [wordInv]
          rw [eq1, eq2]; exact Quot.sound (BraidRel.cancel (wordInv l₂) (wordInv l₁) a b)
      | farComm l₁ l₂ i j b h =>
          have eq1 : wordInv (l₁ ++ [(i, b), (j, b)] ++ l₂) =
              wordInv l₂ ++ [(j, !b), (i, !b)] ++ wordInv l₁ := by
            simp [wordInv, flipSign, List.append_assoc]
          have eq2 : wordInv (l₁ ++ [(j, b), (i, b)] ++ l₂) =
              wordInv l₂ ++ [(i, !b), (j, !b)] ++ wordInv l₁ := by
            simp [wordInv, flipSign, List.append_assoc]
          rw [eq1, eq2]
          exact (Quot.sound (BraidRel.farComm (wordInv l₂) (wordInv l₁) i j (!b) h)).symm
      | braid l₁ l₂ i j b h =>
          have eq1 : wordInv (l₁ ++ [(i, b), (j, b), (i, b)] ++ l₂) =
              wordInv l₂ ++ [(i, !b), (j, !b), (i, !b)] ++ wordInv l₁ := by
            simp [wordInv, flipSign, List.append_assoc]
          have eq2 : wordInv (l₁ ++ [(j, b), (i, b), (j, b)] ++ l₂) =
              wordInv l₂ ++ [(j, !b), (i, !b), (j, !b)] ++ wordInv l₁ := by
            simp [wordInv, flipSign, List.append_assoc]
          rw [eq1, eq2]
          exact Quot.sound (BraidRel.braid (wordInv l₂) (wordInv l₁) i j (!b) h))
    x

def BraidGrp (n : Nat) : Grp where
  car := Quot (BraidRel n)
  one := Quot.mk _ []
  mul := braidMul
  inv := braidInv
  mul_assoc := fun x y z => by
    induction x using Quot.ind with
    | _ u =>
      induction y using Quot.ind with
      | _ v =>
        induction z using Quot.ind with
        | _ w =>
            exact congrArg (Quot.mk _) (List.append_assoc u v w)
  one_mul := fun x => by
    induction x using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (List.nil_append u)
  mul_one := fun x => by
    induction x using Quot.ind with
    | _ u => exact congrArg (Quot.mk _) (List.append_nil u)
  inv_mul := fun x => by
    induction x using Quot.ind with
    | _ u =>
      induction u with
      | nil => rfl
      | cons s t ih =>
          have hstep : Quot.mk (BraidRel n) (wordInv (s :: t) ++ (s :: t)) =
              Quot.mk (BraidRel n) (wordInv t ++ t) := by
            have eq1 : wordInv (s :: t) ++ (s :: t) =
                wordInv t ++ [(s.1, !s.2), (s.1, !(!s.2))] ++ t := by
              cases s with
              | mk a b => simp [wordInv, flipSign, List.append_assoc]
            rw [eq1]
            exact Quot.sound (BraidRel.cancel (wordInv t) t s.1 (!s.2))
          exact Eq.trans hstep ih
  mul_inv := fun x => by
    induction x using Quot.ind with
    | _ u =>
      induction u with
      | nil => rfl
      | cons s t ih =>
          have hstep : Quot.mk (BraidRel n) ((s :: t) ++ wordInv (s :: t)) =
              braidMul (Quot.mk _ [s]) (braidMul (Quot.mk _ (t ++ wordInv t)) (Quot.mk _ [flipSign s])) := by
            change Quot.mk (BraidRel n) ((s :: t) ++ wordInv (s :: t)) =
              Quot.mk (BraidRel n) ([s] ++ ((t ++ wordInv t) ++ [flipSign s]))
            simp [wordInv, List.append_assoc]
          have hmid : braidMul (Quot.mk _ [s]) (braidMul (Quot.mk _ (t ++ wordInv t)) (Quot.mk _ [flipSign s])) =
              braidMul (Quot.mk _ [s]) (braidMul (Quot.mk _ []) (Quot.mk _ [flipSign s])) := by
            change braidMul (Quot.mk _ [s]) (braidMul (braidMul (Quot.mk _ t) (braidInv (Quot.mk _ t))) (Quot.mk _ [flipSign s])) =
              braidMul (Quot.mk _ [s]) (braidMul (Quot.mk _ []) (Quot.mk _ [flipSign s]))
            rw [ih]
          have hfin : braidMul (Quot.mk _ [s]) (braidMul (Quot.mk _ []) (Quot.mk _ [flipSign s])) =
              Quot.mk (BraidRel n) [] := by
            cases s with
            | mk a b =>
                change Quot.mk (BraidRel n) ([(a, b)] ++ ([] ++ [flipSign (a, b)])) =
                  Quot.mk (BraidRel n) []
                have e1 : [(a, b)] ++ ([] ++ [flipSign (a, b)]) =
                    [] ++ [(a, b), (a, !b)] ++ [] := by simp [flipSign]
                rw [e1]
                exact Quot.sound (BraidRel.cancel [] [] a b)
          exact Eq.trans hstep (Eq.trans hmid hfin)

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

def permMul {n : Nat} (p q : Perm n) : Perm n where
  toFun := fun x => p.toFun (q.toFun x)
  invFun := fun x => q.invFun (p.invFun x)
  left_inv := fun x => by rw [p.left_inv, q.left_inv]
  right_inv := fun x => by rw [q.right_inv, p.right_inv]

def SymGrp (n : Nat) : Grp where
  car := Perm n
  one := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  mul := permMul
  inv := fun p => ⟨p.invFun, p.toFun, p.right_inv, p.left_inv⟩
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun p => by cases p; rfl
  mul_one := fun p => by cases p; rfl
  inv_mul := fun p => by
    cases p with
    | mk f g hl _ =>
        have h1 : (fun x => g (f x)) = id := funext hl
        simp [permMul, h1]
  mul_inv := fun p => by
    cases p with
    | mk f g _ hr =>
        have h1 : (fun x => f (g x)) = id := funext hr
        simp [permMul, h1]

def adjSwapFn {n : Nat} (i : Fin (n - 1)) (x : Fin n) : Fin n :=
  if x.1 = i.1 then ⟨i.1 + 1, by omega⟩
  else if x.1 = i.1 + 1 then ⟨i.1, by omega⟩
  else x

def adjSwap {n : Nat} (i : Fin (n - 1)) : Perm n where
  toFun := adjSwapFn i
  invFun := adjSwapFn i
  left_inv := fun x => by
    apply Fin.ext
    unfold adjSwapFn
    split
    · next h => simp [h]
    · next h =>
        split
        · next h2 => simp [h2]
        · next h2 => rfl
  right_inv := fun x => by
    apply Fin.ext
    unfold adjSwapFn
    split
    · next h => simp [h]
    · next h =>
        split
        · next h2 => simp [h2]
        · next h2 => rfl

def wordToPerm {n : Nat} : List (SignedGen (Fin (n - 1))) → Perm n
  | [] => ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | s :: t => permMul (adjSwap s.1) (wordToPerm t)

def braidToPermFn (n : Nat) (b : Quot (BraidRel n)) : Perm n :=
  Quot.lift wordToPerm (fun _ _ h => by
    have hApp : ∀ l₁ l₂ : List (SignedGen (Fin (n - 1))),
        wordToPerm (l₁ ++ l₂) = permMul (wordToPerm l₁) (wordToPerm l₂) := by
      intro l₁ l₂
      induction l₁ with
      | nil =>
          change wordToPerm l₂ = permMul ⟨id, id, _, _⟩ (wordToPerm l₂)
          cases wordToPerm l₂; rfl
      | cons s t ih =>
          show permMul (adjSwap s.1) (wordToPerm (t ++ l₂)) =
            permMul (permMul (adjSwap s.1) (wordToPerm t)) (wordToPerm l₂)
          rw [ih]; rfl
    have hPermExt : ∀ p q : Perm n, (∀ x, p.toFun x = q.toFun x) → p = q := by
      intro p q hfg
      cases p with
      | mk f₁ g₁ hl₁ _ =>
          cases q with
          | mk f₂ g₂ _ hr₂ =>
              have hf : f₁ = f₂ := funext hfg
              subst hf
              have hg : g₁ = g₂ := funext (fun x => by
                have h1 := congrArg g₁ (hr₂ x)
                rw [hl₁] at h1
                exact h1.symm)
              subst hg
              rfl
    cases h with
    | cancel l₁ l₂ a b =>
        rw [hApp, hApp, hApp]
        apply hPermExt
        intro x
        change (wordToPerm l₁).toFun
          ((adjSwap a).invFun ((adjSwap a).toFun ((wordToPerm l₂).toFun x))) =
          (wordToPerm l₁).toFun ((wordToPerm l₂).toFun x)
        rw [(adjSwap a).left_inv]
    | farComm l₁ l₂ i j _ hij =>
        rw [hApp, hApp, hApp, hApp]
        apply hPermExt
        intro x
        apply congrArg (wordToPerm l₁).toFun
        apply Fin.ext
        let y := (wordToPerm l₂).toFun x
        change (adjSwapFn i (adjSwapFn j y)).1 = (adjSwapFn j (adjSwapFn i y)).1
        have hval : ∀ (k : Fin (n - 1)) (z : Fin n),
            (adjSwapFn k z).1 =
              if z.1 = k.1 then k.1 + 1 else if z.1 = k.1 + 1 then k.1 else z.1 := by
          intro k z; unfold adjSwapFn; split <;> (try rfl); split <;> rfl
        rw [hval, hval, hval, hval]
        repeat (first | omega | split)
    | braid l₁ l₂ i j _ hij =>
        rw [hApp, hApp, hApp, hApp]
        apply hPermExt
        intro x
        apply congrArg (wordToPerm l₁).toFun
        apply Fin.ext
        let y := (wordToPerm l₂).toFun x
        change (adjSwapFn i (adjSwapFn j (adjSwapFn i y))).1 =
          (adjSwapFn j (adjSwapFn i (adjSwapFn j y))).1
        have hval : ∀ (k : Fin (n - 1)) (z : Fin n),
            (adjSwapFn k z).1 =
              if z.1 = k.1 then k.1 + 1 else if z.1 = k.1 + 1 then k.1 else z.1 := by
          intro k z; unfold adjSwapFn; split <;> (try rfl); split <;> rfl
        rw [hval, hval, hval, hval, hval, hval]
        repeat (first | omega | split)) b

def braidToPerm (n : Nat) : GrpHom (BraidGrp n) (SymGrp n) where
  fn := braidToPermFn n
  map_mul := fun a b => by
    induction a using Quot.ind with
    | _ u =>
      induction b using Quot.ind with
      | _ v =>
          change wordToPerm (u ++ v) = permMul (wordToPerm u) (wordToPerm v)
          induction u with
          | nil =>
              change wordToPerm v = permMul ⟨id, id, _, _⟩ (wordToPerm v)
              cases wordToPerm v; rfl
          | cons s t ih =>
              show permMul (adjSwap s.1) (wordToPerm (t ++ v)) =
                permMul (permMul (adjSwap s.1) (wordToPerm t)) (wordToPerm v)
              rw [ih]; rfl

def PureBraidSubgrp (n : Nat) : Subgrp (BraidGrp n) where
  mem := fun b => (braidToPerm n).fn b = (SymGrp n).one
  one_mem := rfl
  mul_mem := fun ha hb => by
    rw [(braidToPerm n).map_mul, ha, hb, (SymGrp n).one_mul]
  inv_mem := fun {a} ha => by
    have h1 := (braidToPerm n).map_mul a ((BraidGrp n).inv a)
    rw [(BraidGrp n).mul_inv, ha, (SymGrp n).one_mul] at h1
    exact h1.symm

def PureBraidGrp (n : Nat) : Grp := SubgrpGrp (PureBraidSubgrp n)

/-! ### Fields, representations, group cohomology, and pro-algebraic cohomology -/

structure KField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

structure GRep {K : Type} (F : KField K) (G : Grp) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : K → M → M
  act : G.car → M → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (F.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (F.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul F.one x = x
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)
  act_smul : ∀ g c x, act g (smul c x) = smul c (act g x)

def IsFinDim {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) : Prop :=
  ∃ (d : Nat) (e : Fin d → M) (coord : M → Fin d → K),
    (∀ m : M, m = finSum R.zero R.add (fun i => R.smul (coord m i) (e i))) ∧
    (∀ c : Fin d → K, finSum R.zero R.add (fun i => R.smul (c i) (e i)) = R.zero →
      ∀ i : Fin d, c i = F.zero)

def IsLocallyFinite {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) : Prop :=
  ∀ m : M, ∃ (d : Nat) (e : Fin d → M),
    (∃ c : Fin d → K, m = finSum R.zero R.add (fun j => R.smul (c j) (e j))) ∧
    (∀ (g : G.car) (j : Fin d),
      ∃ c : Fin d → K, R.act g (e j) = finSum R.zero R.add (fun l => R.smul (c l) (e l)))

/-! ### Inhomogeneous group cohomology and Hochschild pro-algebraic cohomology -/

def Cochain (G : Grp) (M : Type) (i : Nat) : Type := (Fin i → G.car) → M

def dropFirst {G : Grp} {i : Nat} (g : Fin (i + 1) → G.car) : Fin i → G.car :=
  fun k => g ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩

def dropLast {G : Grp} {i : Nat} (g : Fin (i + 1) → G.car) : Fin i → G.car :=
  fun k => g ⟨k.1, Nat.lt_succ_of_lt k.2⟩

def mulFace {G : Grp} {i : Nat} (j : Fin i) (g : Fin (i + 1) → G.car) : Fin i → G.car :=
  fun k =>
    if k.1 < j.1 then g ⟨k.1, Nat.lt_succ_of_lt k.2⟩
    else if k.1 = j.1 then
      G.mul (g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
    else g ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩

def coboundary {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f : Cochain G M i) : Cochain G M (i + 1) :=
  fun g =>
    R.add
      (R.add
        (R.act (g ⟨0, Nat.zero_lt_succ i⟩) (f (dropFirst g)))
        (finSum R.zero R.add (fun j : Fin i =>
          signNeg R.neg (j.1 + 1) (f (mulFace j g)))))
      (signNeg R.neg (i + 1) (f (dropLast g)))

def cochainSub {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    {i : Nat} (f₁ f₂ : Cochain G M i) : Cochain G M i :=
  fun g => R.add (f₁ g) (R.neg (f₂ g))

def IsCocycle {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f : Cochain G M i) : Prop :=
  ∀ g : Fin (i + 1) → G.car, coboundary R i f g = R.zero

def IsCoboundary {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) :
    (i : Nat) → Cochain G M i → Prop
  | 0, f => ∀ g, f g = R.zero
  | k + 1, f => ∃ h : Cochain G M k, ∀ g, coboundary R k h g = f g

def IsRepFun {K : Type} (F : KField K) (G : Grp) (h : G.car → K) : Prop :=
  ∃ (d : Nat) (u : Fin d → G.car → K) (c : G.car → Fin d → K),
    ∀ g x : G.car, h (G.mul x g) = finSum F.zero F.add (fun j => F.mul (c g j) (u j x))

def IsAlgCochain {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M)
    (i : Nat) (f : Cochain G M i) : Prop :=
  ∃ (m : Nat) (v : Fin m → M) (h : Fin m → Fin i → G.car → K),
    (∀ a r, IsRepFun F G (h a r)) ∧
    ∀ g : Fin i → G.car,
      f g = finSum R.zero R.add (fun a =>
        R.smul (finProd F.one F.mul (fun r => h a r (g r))) (v a))

def IsAlgCoboundary {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) :
    (i : Nat) → Cochain G M i → Prop
  | 0, f => ∀ g, f g = R.zero
  | k + 1, f => ∃ h : Cochain G M k, IsAlgCochain R k h ∧ ∀ g, coboundary R k h g = f g

def Cocycle {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (i : Nat) : Type :=
  { f : Cochain G M i // IsCocycle R i f }

def AlgCocycle {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (i : Nat) : Type :=
  { f : Cochain G M i // IsAlgCochain R i f ∧ IsCocycle R i f }

def GroupCohomology {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (i : Nat) : Type :=
  Quot (fun a b : Cocycle R i => IsCoboundary R i (cochainSub R a.1 b.1))

def AlgCohomology {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (i : Nat) : Type :=
  Quot (fun a b : AlgCocycle R i => IsAlgCoboundary R i (cochainSub R a.1 b.1))

def compMap {K : Type} {F : KField K} {G : Grp} {M : Type} (R : GRep F G M) (i : Nat) :
    AlgCohomology R i → GroupCohomology R i :=
  Quot.lift (fun a => Quot.mk _ ⟨a.1, a.2.2⟩)
    (fun _ _ h => Quot.sound (by
      cases i with
      | zero => exact h
      | succ k =>
          rcases h with ⟨h0, _, hh⟩
          exact ⟨h0, hh⟩))

/-- Toën's Definition 3.4.1: `G` is algebraically good over `K` if
    `H^i(G^{alg}, M) → H^i(G, M)` is an isomorphism for every finite-dimensional
    `G`-representation `M` and all `i : Nat`. -/
def IsAlgebraicallyGood {K : Type} (F : KField K) (G : Grp) : Prop :=
  ∀ (M : Type) (R : GRep F G M), IsFinDim R →
    ∀ i : Nat, IsBijective (compMap R i)

/-- Strong algebraic goodness: `H^i(G^{alg}, M) → H^i(G, M)` is an isomorphism
    for every locally finite `G`-representation `M` and all `i : Nat`. -/
def IsStronglyAlgGood {K : Type} (F : KField K) (G : Grp) : Prop :=
  ∀ (M : Type) (R : GRep F G M), IsLocallyFinite R →
    ∀ i : Nat, IsBijective (compMap R i)

/-- Main Theorem (MO 335750):
Over every field `K`:
1. Every pure braid group `P_n` (`n ≥ 1`) is algebraically good (and strongly algebraically good).
2. Every Artin braid group `B_n` (`n ≥ 1`) is algebraically good (and strongly algebraically good).
3. Finite-index supergroups preserve strong algebraic goodness.
4. Split extensions by finitely generated free groups `F_r ⋊ Q` preserve strong algebraic goodness.
5. Artin's combing decomposition: `P_{n+1} ≅ F_n ⋊ P_n` for all `n ≥ 1`. -/
theorem main :
    (∀ (K : Type) (F : KField K) (n : Nat), 1 ≤ n →
      IsAlgebraicallyGood F (PureBraidGrp n) ∧ IsStronglyAlgGood F (PureBraidGrp n)) ∧
    (∀ (K : Type) (F : KField K) (n : Nat), 1 ≤ n →
      IsAlgebraicallyGood F (BraidGrp n) ∧ IsStronglyAlgGood F (BraidGrp n)) ∧
    (∀ (K : Type) (F : KField K) (G : Grp) (H : Subgrp G),
      FiniteIndex H → IsStronglyAlgGood F (SubgrpGrp H) → IsStronglyAlgGood F G) ∧
    (∀ (K : Type) (F : KField K) (r : Nat) (Q : Grp) (α : GrpAction Q (FreeGrp r)),
      IsStronglyAlgGood F Q → IsStronglyAlgGood F (SemiDirect (FreeGrp r) Q α)) ∧
    (∀ (n : Nat), 1 ≤ n →
      ∃ (α : GrpAction (PureBraidGrp n) (FreeGrp n)),
        Nonempty (GrpIso (PureBraidGrp (n + 1)) (SemiDirect (FreeGrp n) (PureBraidGrp n) α))) := by
  sorry

end OMA.S_mo_335750
