import OMAReductions.R_Erdos86_erdos_86_R2
import Mathlib

/-!
# A three-cube flag bound for the near-regular step of Erdős 86

This uses the edge-rooted flag method of Balogh, Hu, Lidický and Liu with
explicit integer vectors. I searched for the two symmetric and two antisymmetric
coordinates numerically and rounded them to integers. Only the integer
inequalities are used. The asymptotic bound is 6118159/10082728, below 0.6068.

At an oriented edge of status z, a further direction gives three bits a,b,o:
the two perpendicular edges in order and the opposite parallel edge. Its four
coordinates are s0,s1,s2,s3 below. Reversing the root preserves the first two
and negates the last two. The scalar product of two vectors is independent
of that orientation. Add 2520682 for a present root. The sum of these scores
over the twelve edges of a square-free 3-cube is at most 18354477 by pieces.
For the edge bits x,y,z the subscripts are the other two coordinates in
cyclic order, i.e. yz for x, zx for y and xy for z.

Each root's ordered off-diagonal sum of scalar products is bounded below
by minus the sum of squared lengths. This proves the finite bound with
error 2/(n-2). The near-regular condition is used only in the residual.
-/

-- Credit: @connoranderson
-- Uses the flip and edge-count lemmas from @sanchan in Erdos86.erdos_86.R2.


namespace OMA.R_Erdos86_erdos_86_R2_H1_R2
open Filter SimpleGraph Finset OMA.R_Erdos86_erdos_86_R2
open scoped BigOperators

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16384 in
theorem pieces :
  let s0 := (fun z a b o : Bool => if z then (if o then (if a && b then (0 : ℤ) else if a || b then -398 else 454) else (if a && b then (1180 : ℤ) else if a || b then -264 else -1580)) else (if o then (if a && b then (43 : ℤ) else if a || b then -363 else 650) else (if a && b then (-1200 : ℤ) else if a || b then -766 else 1197)))
  let s1 := (fun z a b o : Bool => if z then (if o then (if a && b then (0 : ℤ) else if a || b then -278 else -622) else (if a && b then (921 : ℤ) else if a || b then -230 else -1326)) else (if o then (if a && b then (-404 : ℤ) else if a || b then 370 else 103) else (if a && b then (511 : ℤ) else if a || b then 672 else -311)))
  let s2 := (fun z a b o : Bool => ((if a then (1:ℤ) else 0) - (if b then 1 else 0)) *
      (if z then (if o then (-622 : ℤ) else -1336) else (if o then (-1126 : ℤ) else -689)))
  let s3 := (fun z a b o : Bool => ((if a then (1:ℤ) else 0) - (if b then 1 else 0)) *
      (if z then (if o then (80 : ℤ) else -547) else (if o then (-818 : ℤ) else -1854)))
  let F := (fun z a b o c d p : Bool =>
    (if z then (2520682:ℤ) else 0) + s0 z a b o * s0 z c d p +
    s1 z a b o * s1 z c d p +
    s2 z a b o * s2 z c d p +
    s3 z a b o * s3 z c d p)
  let W := (fun (F : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool) =>
  F x00 y00 y01 x10 z00 z10 x01 + F x10 y00 y01 x00 z01 z11 x11 +
  F x01 y10 y11 x11 z00 z10 x00 + F x11 y10 y11 x01 z01 z11 x10)
  ∀ (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool),
      ¬(x00 ∧ x10 ∧ y00 ∧ y01) → ¬(x01 ∧ x11 ∧ y10 ∧ y11) →
      ¬(y00 ∧ y10 ∧ z00 ∧ z01) → ¬(y01 ∧ y11 ∧ z10 ∧ z11) →
      ¬(z00 ∧ z10 ∧ x00 ∧ x01) → ¬(z01 ∧ z11 ∧ x10 ∧ x11) →
      W F x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 +
      W F y00 y01 y10 y11 z00 z01 z10 z11 x00 x01 x10 x11 +
      W F z00 z01 z10 z11 x00 x01 x10 x11 y00 y01 y10 y11 ≤ 18354477 := by
  decide +kernel

theorem diagScore :
  let s0 := (fun z a b o : Bool => if z then (if o then (if a && b then (0 : ℤ) else if a || b then -398 else 454) else (if a && b then (1180 : ℤ) else if a || b then -264 else -1580)) else (if o then (if a && b then (43 : ℤ) else if a || b then -363 else 650) else (if a && b then (-1200 : ℤ) else if a || b then -766 else 1197)))
  let s1 := (fun z a b o : Bool => if z then (if o then (if a && b then (0 : ℤ) else if a || b then -278 else -622) else (if a && b then (921 : ℤ) else if a || b then -230 else -1326)) else (if o then (if a && b then (-404 : ℤ) else if a || b then 370 else 103) else (if a && b then (511 : ℤ) else if a || b then 672 else -311)))
  let s2 := (fun z a b o : Bool => ((if a then (1:ℤ) else 0) - (if b then 1 else 0)) *
      (if z then (if o then (-622 : ℤ) else -1336) else (if o then (-1126 : ℤ) else -689)))
  let s3 := (fun z a b o : Bool => ((if a then (1:ℤ) else 0) - (if b then 1 else 0)) *
      (if z then (if o then (80 : ℤ) else -547) else (if o then (-818 : ℤ) else -1854)))
  ∀ z a c p : Bool, s0 z a c p * s0 z a c p + s1 z a c p * s1 z a c p +
    s2 z a c p * s2 z a c p + s3 z a c p * s3 z a c p ≤ 5041364 := by
  decide +kernel

open scoped Classical
variable {I V : Type}

theorem block {f : I → V → V} (inv : ∀ i v, f i (f i v) = v)
    (comm : ∀ i j v, f i (f j v) = f j (f i v))
    {b : V → I → Bool} (rev : ∀ v i, b (f i v) i = b v i)
    (F : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (v : V) (i j k : I) :
    let W := (fun (F : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool) =>
  F x00 y00 y01 x10 z00 z10 x01 + F x10 y00 y01 x00 z01 z11 x11 +
  F x01 y10 y11 x11 z00 z10 x00 + F x11 y10 y11 x01 z01 z11 x10)
    let R := (fun (v : V) (i j k : I) =>
      F (b v i) (b v j) (b (f i v) j) (b (f j v) i)
        (b v k) (b (f i v) k) (b (f k v) i))
    let U := (fun (v : V) (i j k : I) =>
      R v i j k + R (f j v) i j k + R (f k v) i j k + R (f k (f j v)) i j k)
    U v i j k =
      W F (b v i) (b (f k v) i) (b (f j v) i) (b (f k (f j v)) i)
        (b v j) (b (f i v) j) (b (f k v) j) (b (f i (f k v)) j)
        (b v k) (b (f j v) k) (b (f i v) k) (b (f j (f i v)) k) := by
  dsimp only
  have pull (a c : I) (u : V) : b (f a (f c u)) c = b (f a u) c := by rw [comm, rev]
  have pull2 (a d c : I) (u : V) :
      b (f a (f d (f c u))) c = b (f a (f d u)) c := by rw [comm d c, pull]
  have cancel (a c : I) (u : V) : f a (f c (f a u)) = f c u := by rw [comm a c, inv]
  simp only [inv, rev, pull, pull2, cancel]
  rw [comm j k, comm i j]

theorem orbit {f : I → V → V} (inv : ∀ i v, f i (f i v) = v)
    (comm : ∀ i j v, f i (f j v) = f j (f i v))
    {b : V → I → Bool} (rev : ∀ v i, b (f i v) i = b v i)
    (sq : ∀ v i j, i ≠ j → ¬(b v i ∧ b (f j v) i ∧ b v j ∧ b (f i v) j))
    (F : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (L : ℤ) (v : V) (i j k : I)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (piece : let W := (fun (F : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool) =>
  F x00 y00 y01 x10 z00 z10 x01 + F x10 y00 y01 x00 z01 z11 x11 +
  F x01 y10 y11 x11 z00 z10 x00 + F x11 y10 y11 x01 z01 z11 x10)
      ∀ (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool),
      ¬(x00 ∧ x10 ∧ y00 ∧ y01) → ¬(x01 ∧ x11 ∧ y10 ∧ y11) →
      ¬(y00 ∧ y10 ∧ z00 ∧ z01) → ¬(y01 ∧ y11 ∧ z10 ∧ z11) →
      ¬(z00 ∧ z10 ∧ x00 ∧ x01) → ¬(z01 ∧ z11 ∧ x10 ∧ x11) →
      W F x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 +
      W F y00 y01 y10 y11 z00 z01 z10 z11 x00 x01 x10 x11 +
      W F z00 z01 z10 z11 x00 x01 x10 x11 y00 y01 y10 y11 ≤ L) :
    let R := (fun (v : V) (i j k : I) =>
      F (b v i) (b v j) (b (f i v) j) (b (f j v) i)
        (b v k) (b (f i v) k) (b (f k v) i))
    let U := (fun (v : V) (i j k : I) =>
      R v i j k + R (f j v) i j k + R (f k v) i j k + R (f k (f j v)) i j k)
    U v i j k + U v j k i + U v k i j ≤ L := by
  intro R U
  have h1 := block inv comm rev F v i j k
  have h2 := block inv comm rev F v j k i
  have h3 := block inv comm rev F v k i j
  change _ + _ + _ ≤ L
  rw [show U v i j k = _ from h1, show U v j k i = _ from h2, show U v k i j = _ from h3]
  apply piece
  · exact sq v i j hij
  · rw [comm k j v]
    exact sq (f k v) i j hij
  · exact sq v j k hjk
  · rw [comm i k v]
    exact sq (f i v) j k hjk
  · exact sq v k i hki
  · rw [comm j i v]
    exact sq (f j v) k i hki

theorem rotate [Fintype I] (Q : I → I → I → ℤ) :
    ∑ i, ∑ j, ∑ k, Q j k i = ∑ i, ∑ j, ∑ k, Q i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem totalBound [Fintype I] [Fintype V] {f : I → V → V} (inv : ∀ i v, f i (f i v) = v)
    (R : V → I → I → I → ℤ)
    (bound : ∀ v i j k,
      let U := (fun (v : V) (i j k : I) =>
      R v i j k + R (f j v) i j k + R (f k v) i j k + R (f k (f j v)) i j k)
      U v i j k + U v j k i + U v k i j ≤ 0) :
    (∑ i, ∑ v, ∑ j, ∑ k, R v i j k) ≤ 0 := by
  classical
  let Q := fun i j k => ∑ v, R v i j k
  let U := (fun (v : V) (i j k : I) =>
      R v i j k + R (f j v) i j k + R (f k v) i j k + R (f k (f j v)) i j k)
  have trans (i : I) (a : V → ℤ) : ∑ v, a (f i v) = ∑ v, a v :=
    Equiv.sum_comp (Function.Involutive.toPerm (f i) (inv i)) a
  have quad (i j k : I) : ∑ v, U v i j k = 4 * Q i j k := by
    have p := trans j (fun v => R v i j k)
    have q := trans k (fun v => R v i j k)
    have r := trans j (fun v => R (f k v) i j k)

    simp only [U, Q, sum_add_distrib]
    rw [p, r, q]
    ring
  have elt (i j k : I) : 4*Q i j k + 4*Q j k i + 4*Q k i j ≤ 0 := by
    rw [← quad, ← quad, ← quad, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_nonpos fun v _ => bound v i j k
  have T := sum_nonpos (s := univ) fun i _ => sum_nonpos (s := univ) fun j _ =>
    sum_nonpos (s := univ) fun k _ => elt i j k
  simp only [sum_add_distrib, ← mul_sum] at T
  rw [rotate (fun i j k => Q j k i), rotate Q] at T
  have perm : (∑ i, ∑ v, ∑ j, ∑ k, R v i j k) = ∑ i, ∑ j, ∑ k, Q i j k := by
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [perm]
  linarith

theorem row [Fintype I] [DecidableEq I] (i : I) (R : I → I → ℤ) (z M : ℤ)
    (a b c d : I → ℤ)
    (diag : ∀ j, a j * a j + b j * b j + c j * c j + d j * d j ≤ M)
    (eqn : ∀ j k, R j k =
      if i ≠ j ∧ j ≠ k ∧ k ≠ i then z + 12*(a j * a k + b j * b k + c j * c k + d j * d k) else 0) :
    let n : ℤ := Fintype.card I
    (n-1)*((n-2)*z-12*M) ≤ ∑ j, ∑ k, R j k := by
  intro n
  let x := fun j : I => (1:ℤ) - if i = j then 1 else 0
  have count : ∑ j, x j = n-1 := by simp [x, sum_sub_distrib, n]
  have pt (j k : I) :
      x j * (x k * z) + 12*((x j * a j) * (x k * a k) + (x j * b j) * (x k * b k) +
        (x j * c j) * (x k * c k) + (x j * d j) * (x k * d k)) ≤
      R j k + (if j = k then x j * (z+12*M) else 0) := by
    rw [eqn]
    by_cases hij : i = j
    · subst j
      simp [x]
    by_cases hik : k = i
    · subst k
      simp [x, hij, Ne.symm hij]
    by_cases hjk : j = k
    · subst k
      simp [x, hij]
      linarith [diag j]
    simp [x, hij, Ne.symm hik, hik, hjk]
  have h := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun k _ => pt j k
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, mem_univ, if_true, count] at h
  nlinarith only [h, sq_nonneg (∑ j, x j * a j), sq_nonneg (∑ j, x j * b j),
    sq_nonneg (∑ j, x j * c j), sq_nonneg (∑ j, x j * d j)]

theorem scaledOrbit [DecidableEq I] {f : I → V → V} (inv : ∀ i v, f i (f i v) = v)
    (comm : ∀ i j v, f i (f j v) = f j (f i v))
    {b : V → I → Bool} (rev : ∀ v i, b (f i v) i = b v i)
    (sq : ∀ v i j, i ≠ j → ¬(b v i ∧ b (f j v) i ∧ b v j ∧ b (f i v) j))
    (F : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (L : ℤ)
    (piece : let W := (fun (F : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool) =>
  F x00 y00 y01 x10 z00 z10 x01 + F x10 y00 y01 x00 z01 z11 x11 +
  F x01 y10 y11 x11 z00 z10 x00 + F x11 y10 y11 x01 z01 z11 x10)
      ∀ (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool),
      ¬(x00 ∧ x10 ∧ y00 ∧ y01) → ¬(x01 ∧ x11 ∧ y10 ∧ y11) →
      ¬(y00 ∧ y10 ∧ z00 ∧ z01) → ¬(y01 ∧ y11 ∧ z10 ∧ z11) →
      ¬(z00 ∧ z10 ∧ x00 ∧ x01) → ¬(z01 ∧ z11 ∧ x10 ∧ x11) →
      W F x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 +
      W F y00 y01 y10 y11 z00 z01 z10 z11 x00 x01 x10 x11 +
      W F z00 z01 z10 z11 x00 x01 x10 x11 y00 y01 y10 y11 ≤ L) (v : V) (i j k : I) :
    let T := (fun (v : V) (i j k : I) =>
      F (b v i) (b v j) (b (f i v) j) (b (f j v) i)
        (b v k) (b (f i v) k) (b (f k v) i))
    let R := fun u a c d => if a ≠ c ∧ c ≠ d ∧ d ≠ a then 12 * T u a c d - L else 0
    let U := (fun (v : V) (i j k : I) =>
      R v i j k + R (f j v) i j k + R (f k v) i j k + R (f k (f j v)) i j k)
    U v i j k + U v j k i + U v k i j ≤ 0 := by
  intro T R U
  by_cases h : i ≠ j ∧ j ≠ k ∧ k ≠ i
  · have total := orbit inv comm rev sq F L v i j k h.1 h.2.1 h.2.2 piece
    let Q := fun u a c d => T u a c d + T (f c u) a c d + T (f d u) a c d + T (f d (f c u)) a c d
    change Q v i j k + Q v j k i + Q v k i j ≤ L at total
    have r : j ≠ k ∧ k ≠ i ∧ i ≠ j := ⟨h.2.1, h.2.2, h.1⟩
    have s : k ≠ i ∧ i ≠ j ∧ j ≠ k := ⟨h.2.2, h.1, h.2.1⟩
    simp only [U, R, if_pos h, if_pos r, if_pos s]
    unfold Q at total
    linarith only [total]
  · push Not at h
    by_cases hij : i = j
    · subst j
      simp [U, R]
    by_cases hjk : j = k
    · subst k
      simp [U, R]
    have hki := h hij hjk
    subst k
    simp [U, R]

theorem liftScore [Fintype I] [Fintype V] [DecidableEq I]
    {f : I → V → V} (inv : ∀ i v, f i (f i v) = v)
    (comm : ∀ i j v, f i (f j v) = f j (f i v))
    {b : V → I → Bool} (rev : ∀ v i, b (f i v) i = b v i)
    (sq : ∀ v i j, i ≠ j → ¬(b v i ∧ b (f j v) i ∧ b v j ∧ b (f i v) j))
    (s0 s1 s2 s3 : Bool → Bool → Bool → Bool → ℤ) (D L M : ℤ)
    (norm : ∀ z a c p : Bool, s0 z a c p * s0 z a c p + s1 z a c p * s1 z a c p +
      s2 z a c p * s2 z a c p + s3 z a c p * s3 z a c p ≤ M)
    (piece : let F := (fun z a b o c d p : Bool =>
    (if z then D else 0) + s0 z a b o * s0 z c d p +
    s1 z a b o * s1 z c d p +
    s2 z a b o * s2 z c d p +
    s3 z a b o * s3 z c d p)
      let W := (fun (F : Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool) =>
  F x00 y00 y01 x10 z00 z10 x01 + F x10 y00 y01 x00 z01 z11 x11 +
  F x01 y10 y11 x11 z00 z10 x00 + F x11 y10 y11 x01 z01 z11 x10)
      ∀ (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : Bool),
      ¬(x00 ∧ x10 ∧ y00 ∧ y01) → ¬(x01 ∧ x11 ∧ y10 ∧ y11) →
      ¬(y00 ∧ y10 ∧ z00 ∧ z01) → ¬(y01 ∧ y11 ∧ z10 ∧ z11) →
      ¬(z00 ∧ z10 ∧ x00 ∧ x01) → ¬(z01 ∧ z11 ∧ x10 ∧ x11) →
      W F x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 +
      W F y00 y01 y10 y11 z00 z01 z10 z11 x00 x01 x10 x11 +
      W F z00 z01 z10 z11 x00 x01 x10 x11 y00 y01 y10 y11 ≤ L) :
    let n : ℤ := Fintype.card I
    (n-1) * ((n-2) * (12 * D * (∑ i, ∑ v, if b v i then (1:ℤ) else 0) -
      (Fintype.card V : ℤ)*n*L) - (Fintype.card V : ℤ)*n*12*M) ≤ 0 := by
  intro n
  let F := (fun z a b o c d p : Bool =>
    (if z then D else 0) + s0 z a b o * s0 z c d p +
    s1 z a b o * s1 z c d p +
    s2 z a b o * s2 z c d p +
    s3 z a b o * s3 z c d p)
  let T := (fun (v : V) (i j k : I) =>
      F (b v i) (b v j) (b (f i v) j) (b (f j v) i)
        (b v k) (b (f i v) k) (b (f k v) i))
  let R := fun u a c d => if a ≠ c ∧ c ≠ d ∧ d ≠ a then 12 * T u a c d - L else 0
  have h := totalBound inv R (scaledOrbit inv comm rev sq F L piece)
  have one (i : I) (v : V) :
      (n-1) * ((n-2) * (12 * D * (if b v i then (1:ℤ) else 0) - L) - 12*M) ≤
        ∑ j, ∑ k, R v i j k := by
    let feature := fun (s : Bool → Bool → Bool → Bool → ℤ) j =>
      s (b v i) (b v j) (b (f i v) j) (b (f j v) i)
    refine row i (R v i) _ M (feature s0) (feature s1) (feature s2) (feature s3) (fun j => norm _ _ _ _) ?_
    intro j k
    unfold R T F feature
    split_ifs <;> ring
  have hs := le_trans (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun v _ => one i v))) h
  simp only [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  unfold n at *
  linarith only [hs]

/-- Finite cube inequality. The error term is the cost of the diagonal in each
square of a sum of features. -/
theorem flagBound {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) :
    ((n:ℤ)-1) * (((n:ℤ)-2) * (12 * 2520682 * (2 * (H.edgeSet.ncard : ℤ)) -
      2^n * (n:ℤ) * 18354477) - 2^n * (n:ℤ) * 12 * 5041364) ≤ 0 := by
  let f := fun i (v : Fin n → Bool) => Function.update v i (!v i)
  let b := fun (v : Fin n → Bool) i => decide (H.Adj v (f i v))
  have inv : ∀ i v, f i (f i v) = v := fun i v => flip_invol v i
  have comm : ∀ i j v, f i (f j v) = f j (f i v) := by
    intro i j v
    by_cases hij : i = j
    · subst j; rfl
    exact flip_comm v (Ne.symm hij)
  have rev : ∀ v i, b (f i v) i = b v i := by
    intro v i
    unfold b
    rw [inv, H.adj_comm]
  have sq : ∀ v i j, i ≠ j → ¬(b v i ∧ b (f j v) i ∧ b v j ∧ b (f i v) j) := by
    intro v i j hij
    simp only [b, decide_eq_true_eq]
    rintro ⟨a, c, d, e⟩
    rw [comm i j] at c
    exact no_square_of_c4_free H hfree v hij ⟨a, e, c.symm, d.symm⟩
  have edges : ∑ i, ∑ v, (if b v i then (1:ℤ) else 0) = 2 * (H.edgeSet.ncard : ℤ) := by
    simp only [b, decide_eq_true_eq, f]
    exact_mod_cast sum_adj_dir_eq_sum_degree H hH
  let s0 := (fun z a b o : Bool => if z then (if o then (if a && b then (0 : ℤ) else if a || b then -398 else 454) else (if a && b then (1180 : ℤ) else if a || b then -264 else -1580)) else (if o then (if a && b then (43 : ℤ) else if a || b then -363 else 650) else (if a && b then (-1200 : ℤ) else if a || b then -766 else 1197)))
  let s1 := (fun z a b o : Bool => if z then (if o then (if a && b then (0 : ℤ) else if a || b then -278 else -622) else (if a && b then (921 : ℤ) else if a || b then -230 else -1326)) else (if o then (if a && b then (-404 : ℤ) else if a || b then 370 else 103) else (if a && b then (511 : ℤ) else if a || b then 672 else -311)))
  let s2 := (fun z a b o : Bool => ((if a then (1:ℤ) else 0) - (if b then 1 else 0)) *
      (if z then (if o then (-622 : ℤ) else -1336) else (if o then (-1126 : ℤ) else -689)))
  let s3 := (fun z a b o : Bool => ((if a then (1:ℤ) else 0) - (if b then 1 else 0)) *
      (if z then (if o then (80 : ℤ) else -547) else (if o then (-818 : ℤ) else -1854)))
  have result := liftScore inv comm rev sq s0 s1 s2 s3 2520682 18354477 5041364 diagScore pieces
  dsimp only at result
  rw [edges] at result
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat] using result

theorem threshold {n : ℕ} (hn : 3 ≤ n) (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (p : ℝ) (hp : 12 * (2520682:ℝ) * 2 < ((n:ℝ)-2) * (12 * 2520682 * p - 18354477))
    (he : p * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H := by
  by_contra free
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n:ℝ) - 1 := by linarith
  have hn2 : 0 < (n:ℝ) - 2 := by linarith
  have fac : ((n:ℝ)-1) * (((n:ℝ)-2) * (12 * 2520682 * (2 * (H.edgeSet.ncard : ℝ)) -
      2^n * (n:ℝ) * 18354477) - 2^n * (n:ℝ) * 12 * 5041364) ≤ 0 := by
    exact_mod_cast flagBound H hH free
  have dim : 0 < (2:ℝ)^n * n := by positivity
  have E : p * ((2:ℝ)^n*n) ≤ 2 * (H.edgeSet.ncard:ℝ) := by
    have e : (2:ℝ)^n = 2 * 2^(n-1) := by
      conv => lhs; rw [← Nat.succ_pred_eq_of_pos (show 0 < n by omega), pow_succ, mul_comm]
      rw [Nat.pred_eq_sub_one]
    rw [e]
    linarith only [he]
  have upper := nonpos_of_mul_nonpos_right fac hn1
  linarith only [upper, mul_le_mul_of_nonneg_left E hn2.le, mul_lt_mul_of_pos_right hp dim]

theorem at_607 {n : ℕ} (hn : 10000 ≤ n) (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (he : (607:ℝ)/1000 * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H := by
  have hr : (10000:ℝ) ≤ n := by exact_mod_cast hn
  exact threshold (by omega) H hH (607/1000) (by linarith) he

theorem at_6068 {n : ℕ} (hn : 500000 ≤ n) (H : SimpleGraph (Fin n → Bool)) (hH : H ≤ hypercube n)
    (he : (1517:ℝ)/2500 * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H := by
  have hr : (500000:ℝ) ≤ n := by exact_mod_cast hn
  exact threshold (by omega) H hH (1517/2500) (by linarith) he

/-- The explicit three-cube estimate, proved above as threshold. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
    ∀ p : ℝ, 12 * (2520682:ℝ) * 2 < ((n:ℝ)-2) * (12 * 2520682 * p - 18354477) →
      p * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H

/-- Remaining near-regular range, restricted by both the finite and asymptotic estimates. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1076795 / 10082728 → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
      let V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (H.edgeSet.ncard : ℝ) < (1517 / 2500 : ℝ) * n * 2 ^ (n - 1 : ℕ) →
      V < (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n →
      cycleGraph 4 ⊑ H

theorem finite_estimate : H1 := fun _ hn H hH p hp he => threshold hn H hH p hp he

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R2.H1 := by
  intro hflag hcore ε hε _
  by_cases low : ε ≤ 1076795 / 10082728
  · filter_upwards [hcore ε hε low, eventually_ge_atTop 500000] with n h hn
    intro H hH
    dsimp only
    intro he _ _ _ hv
    by_cases high : (1517 / 2500 : ℝ) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ)
    · exact at_6068 hn H hH high
    exact h H hH he (lt_of_not_ge high) hv
  · let a := 12 * 2520682 * (1/2+ε) - 18354477
    have ha : 0 < a := by unfold a; linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (12 * 2520682 * 2 / a + 2)
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 3] with n hkn hn
    intro H hH
    dsimp only
    intro he _ _ _ _
    have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hp : 12 * 2520682 * 2 / a < (n:ℝ)-2 := by linarith
    exact hflag n hn H hH (1/2+ε) ((div_lt_iff₀ ha).mp hp) he

end OMA.R_Erdos86_erdos_86_R2_H1_R2
