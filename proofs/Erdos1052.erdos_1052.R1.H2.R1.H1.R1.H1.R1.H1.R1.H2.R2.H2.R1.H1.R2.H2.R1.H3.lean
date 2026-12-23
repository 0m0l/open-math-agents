import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2_H2_R1

/-!
We prove the 37 branch of @AlfredMelson's reduction (#89677). Some
prime divisor p of 2^a+1 is 2 modulo 3. It differs from 47, 71, 191,
281 and 383, and also from 257 if 257 divides some q+1 for q in Q.
Any subset of Q spending all three copies of 3 has to contain p.

We use @adammcarter's facts from #1834. The prime divisor argument
appears as exists_prime_mod3 in #915 and #1834 by @adammcarter.
We adapt the reservation of a factor of 3 for a seed prime from
leaf3_bound in #1834 to the 73359 balance.

The parent credits @jakubkrcmar for the finite interval reflection
and @ubuwaits for the donor path bounds. We use those results for
the four exclusion cases and check their frontiers separately.

The parent theorem Census73359.sound states the finite test with local
definitions. We give these functions names so that the kernel can check
short subtrees separately. The imported theorem proves soundness.
-/
namespace Seed37
open Finset

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Node := ℕ × List ℕ × ℕ
private abbrev Move := Sum Bool (Sum Node (Row × Node × Node))
private def initial : List ℕ := [3,3,3,11,13,19]
private def trial (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q%d=0)
private def small : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
private def extra (q : ℕ) : Bool := !([263,331,233,131,181].any (trial q))

private def screen (B : Finset ℕ) (f : ℕ → Bool) (q : ℕ) : Bool :=
  decide (q ∉ ({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ∧ q ∉ B ∧
    ¬5 ∣ q+1 ∧ ¬7 ∣ q+1) && !(small.any (trial q)) && f q

private def choices (L : List ℕ) : List ℕ :=
  L.foldr (fun p t => t ++ t.map (p * ·)) [1]

private def rungs (B : Finset ℕ) (f : ℕ → Bool) (N d : ℕ) : List Row :=
  if 64*N+1 < 2*d then [] else
  (List.range 7).filterMap fun j =>
    let k := max 1 ((N/d).log2+1) + j
    let q := 2^k*d-1
    if N ≤ q ∧ q ≤ 64*N ∧ screen B f q = true then some (q,d,k) else none

private def minimum (N : ℕ) (L : List ℕ) (xs : List Row) (r : ℕ) : ℕ :=
  xs.foldl (fun best h =>
    if h.2.1 ≠ 1 ∧ (L.reverse.find? (fun p => h.2.1 % p == 0)).getD 0 = r
    then min best h.1 else best) (64*N+1)

private def first : Option Row → Row → Option Row :=
  let Hit := ℕ × ℕ × ℕ
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  pick

private def remove (L : List ℕ) : ℕ → List ℕ :=
  L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])

private def scale : ℕ := 2^96
private def ceilFee (k d : ℕ) := (k*scale+d-1)/d
private def charge (B : Finset ℕ) (f : ℕ → Bool) (N : ℕ) (L : List ℕ)
    (hs : List Row) : ℕ :=
  ((rungs B f N 1).map (fun h => ceilFee 2 (h.1-1))).sum +
    ceilFee 4 (2^((64*N+1).log2+1)-2) +
    (L.map (fun p => ceilFee 2 (minimum N L hs p-1))).sum

private def lin (n : ℕ) := 3*2^96*2^n
private def lo (n : ℕ) := 3*(2^80-1)*n
private def hi (n : ℕ) := 3*2^80*n

private def move (B : Finset ℕ) (f : ℕ → Bool) : Node → Move :=
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let firstHit (v : List Hit) : Option Hit := v.foldl first none
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < lo s.2.1.prod*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,remove s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if hi s.2.1.prod ≤ lin s.2.2 then .inl true else
      let N := max s.1 (lin s.2.2 / (hi s.2.1.prod - lin s.2.2) + 1)
      let hs : List Hit := (choices s.2.1).flatMap (rungs B f N)
      if below s (charge B f N s.2.1 hs) then .inl false else
        match firstHit hs with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  step

private def test (B : Finset ℕ) (f : ℕ → Bool) : ℕ → Node → Bool :=
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let step : St → Step := move B f
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recs s =>
    match step s with
    | .inl _ => true
    | .inr (.inl v) => recs v
    | .inr (.inr (_,v,w)) => recs v && recs w) k
  accepted

private def A : Finset ℕ := {17,31,47}
private def B : Finset ℕ := {17,31,71,191,383}
private def C : Finset ℕ := {17,31,71,191,4111,16447}
private def D : Finset ℕ := {17,31,71,383,4111,16447,281}

private theorem advance {B : Finset ℕ} {f : ℕ → Bool} {n : ℕ} {s : Node} :
    test B f (n+1) s = match move B f s with
      | .inl _ => true
      | .inr (.inl v) => test B f n v
      | .inr (.inr (_,v,w)) => test B f n v && test B f n w := by
  unfold test
  dsimp only [Nat.rec]
  cases move B f s with
  | inl => rfl
  | inr t => rcases t with _|⟨_,_,_⟩ <;> rfl

/-- Advancing a frontier keeps exactly the states still requiring a check. -/
private def children (B : Finset ℕ) (f : ℕ → Bool) (s : Node) : List Node :=
  match move B f s with
  | .inl _ => []
  | .inr (.inl v) => [v]
  | .inr (.inr (_,v,w)) => [v,w]

private def frontier (B : Finset ℕ) (f : ℕ → Bool) (d : ℕ) : List Node → List Node :=
  Nat.rec (motive := fun _ => List Node → List Node) id
    (fun _ rest xs => rest (xs.flatMap (children B f))) d

private def safe (B : Finset ℕ) (f : ℕ → Bool) (n : ℕ) (xs : List Node) : Prop :=
  ∀ x ∈ xs, test B f n x = true

private theorem safe_one {B : Finset ℕ} {f : ℕ → Bool} {n : ℕ} {x : Node}
    (h : safe B f n (children B f x)) : test B f (n+1) x = true := by
  rw [advance]
  unfold safe children at h
  cases e : move B f x with
  | inl => rfl
  | inr t =>
    rw [e] at h
    rcases t with v|⟨_,v,w⟩
    · exact h v (by simp)
    · exact Bool.and_eq_true_iff.mpr ⟨h v (by simp),h w (by simp)⟩

private theorem across {B : Finset ℕ} {f : ℕ → Bool} {xs : List Node} (n d : ℕ) (ys : List Node)
    (eq : frontier B f d xs = ys) (h : safe B f n ys) : safe B f (n+d) xs := by
  subst ys
  induction d generalizing xs with
  | zero => exact h
  | succ d ih =>
    intro x hx
    apply safe_one
    intro v hv
    exact ih (xs:=xs.flatMap (children B f)) h v (List.mem_flatMap.mpr ⟨x,hx,hv⟩)

private theorem certify {B : Finset ℕ} {f : ℕ → Bool} {n : ℕ} {x : Node}
    (h : safe B f n [x]) : test B f n x = true := h x (by simp)

private theorem both {B : Finset ℕ} {f : ℕ → Bool} {n : ℕ} {x : Node} {xs : List Node}
    (h : test B f n x = true) (other : safe B f n xs) : safe B f n (x::xs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|h'
  · exact h
  · exact other v h'

private theorem nil {B : Finset ℕ} {f : ℕ → Bool} {n : ℕ} : safe B f n [] := by
  intro v hv
  cases hv

-- Case A checks 141 states. Each frontier lists all remaining states.
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA0 :
    frontier A (fun _ => true) 1 [(3,[3,3,3,11,13,19],0)] =
    [(38,[3,3,3,11,13,19],0),(38,[3,3,3,11,13,37],1)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA1 :
    test A (fun _ => true) 11 (38,[3,3,3,11,13,19],0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA2 :
    frontier A (fun _ => true) 3 [(38,[3,3,3,11,13,37],1)] =
    [(72,[3,3,3,11,13,37],1),(72,[3,11,13,37,71],4),(74,[11,13,37,53],2),(74,[11,13,53,73],3),
     (72,[3,3,3,13,37,43],3),(72,[3,13,37,43,71],6),(74,[13,37,43,53],4),
     (74,[13,43,53,73],5)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA3 :
    test A (fun _ => true) 8 (72,[3,3,3,11,13,37],1) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA4 :
    test A (fun _ => true) 8 (72,[3,11,13,37,71],4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA5 :
    test A (fun _ => true) 8 (74,[11,13,37,53],2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA6 :
    test A (fun _ => true) 8 (74,[11,13,53,73],3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA7 :
    frontier A (fun _ => true) 1 [(72,[3,3,3,13,37,43],3)] =
    [(74,[3,3,3,13,37,43],3),(74,[3,3,3,13,43,73],4)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA8 :
    test A (fun _ => true) 7 (74,[3,3,3,13,37,43],3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA9 :
    test A (fun _ => true) 7 (74,[3,3,3,13,43,73],4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA10 :
    test A (fun _ => true) 8 (72,[3,13,37,43,71],6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA11 :
    test A (fun _ => true) 8 (74,[13,37,43,53],4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hA12 :
    test A (fun _ => true) 8 (74,[13,43,53,73],5) = true := by decide +kernel

private theorem passA : test A (fun _ => true) 12 (3,initial,0) = true := by
  have subA7 := certify (across 7 1 _ hA7
    (both hA8 (both hA9 nil)))
  have subA2 := certify (across 8 3 _ hA2
    (both hA3 (both hA4 (both hA5 (both hA6
        (both subA7 (both hA10 (both hA11 (both hA12 nil)))))))))
  exact certify (across 11 1 _ hA0
    (both hA1 (both subA2 nil)))

-- Case B checks 159 states. Each frontier lists all remaining states.
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB0 :
    frontier B (fun _ => true) 1 [(3,[3,3,3,11,13,19],0)] =
    [(38,[3,3,3,11,13,19],0),(38,[3,3,3,11,13,37],1)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB1 :
    test B (fun _ => true) 14 (38,[3,3,3,11,13,19],0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB2 :
    frontier B (fun _ => true) 2 [(38,[3,3,3,11,13,37],1)] =
    [(48,[3,3,3,11,13,37],1),(48,[3,3,11,13,37,47],5),(48,[3,3,3,13,37,43],3),
     (48,[3,3,13,37,43,47],7)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB3 :
    test B (fun _ => true) 12 (48,[3,3,3,11,13,37],1) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB4 :
    test B (fun _ => true) 12 (48,[3,3,11,13,37,47],5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB5 :
    test B (fun _ => true) 12 (48,[3,3,3,13,37,43],3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB6 :
    frontier B (fun _ => true) 5 [(48,[3,3,13,37,43,47],7)] =
    [(258,[3,3,13,43,47,73,127],15),(258,[3,13,47,73,127,257],16),(282,[3,3,43,47,73,103,127],18),
     (282,[3,43,73,103,127,281],19),(282,[3,47,73,103,127,257],19),
     (282,[73,103,127,257,281],20)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB7 :
    test B (fun _ => true) 7 (258,[3,3,13,43,47,73,127],15) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB8 :
    test B (fun _ => true) 7 (258,[3,13,47,73,127,257],16) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB9 :
    test B (fun _ => true) 7 (282,[3,3,43,47,73,103,127],18) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB10 :
    test B (fun _ => true) 7 (282,[3,43,73,103,127,281],19) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB11 :
    test B (fun _ => true) 7 (282,[3,47,73,103,127,257],19) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hB12 :
    test B (fun _ => true) 7 (282,[73,103,127,257,281],20) = true := by decide +kernel

private theorem passB : test B (fun _ => true) 15 (3,initial,0) = true := by
  have subB6 := certify (across 7 5 _ hB6
    (both hB7 (both hB8 (both hB9 (both hB10 (both hB11 (both hB12 nil)))))))
  have subB2 := certify (across 12 2 _ hB2
    (both hB3 (both hB4 (both hB5 (both subB6 nil)))))
  exact certify (across 14 1 _ hB0
    (both hB1 (both subB2 nil)))

-- Case C checks 255 states. Each frontier lists all remaining states.
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC0 :
    frontier C (fun _ => true) 3 [(3,[3,3,3,11,13,19],0)] =
    [(48,[3,3,3,11,13,19],0),(48,[3,3,11,13,19,47],4),(48,[3,3,3,13,19,43],2),
     (48,[3,3,13,19,43,47],6),(48,[3,3,3,11,13,37],1),(48,[3,3,11,13,37,47],5),
     (48,[3,3,3,13,37,43],3),(48,[3,3,13,37,43,47],7)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC1 :
    test C (fun _ => true) 16 (48,[3,3,3,11,13,19],0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC2 :
    test C (fun _ => true) 16 (48,[3,3,11,13,19,47],4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC3 :
    test C (fun _ => true) 16 (48,[3,3,3,13,19,43],2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC4 :
    test C (fun _ => true) 16 (48,[3,3,13,19,43,47],6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC5 :
    test C (fun _ => true) 16 (48,[3,3,3,11,13,37],1) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC6 :
    test C (fun _ => true) 16 (48,[3,3,11,13,37,47],5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC7 :
    test C (fun _ => true) 16 (48,[3,3,3,13,37,43],3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC8 :
    frontier C (fun _ => true) 2 [(48,[3,3,13,37,43,47],7)] =
    [(104,[3,3,13,37,43,47],7),(104,[3,3,37,43,47,103],10),(104,[3,3,13,43,47,73],8),
     (104,[3,3,43,47,73,103],11)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC9 :
    test C (fun _ => true) 14 (104,[3,3,13,37,43,47],7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC10 :
    test C (fun _ => true) 14 (104,[3,3,37,43,47,103],10) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC11 :
    test C (fun _ => true) 14 (104,[3,3,13,43,47,73],8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC12 :
    frontier C (fun _ => true) 2 [(104,[3,3,43,47,73,103],11)] =
    [(258,[3,3,43,47,73,103],11),(258,[3,47,73,103,257],12),(258,[3,3,43,47,73,103,127],18),
     (258,[3,47,73,103,127,257],19)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC13 :
    test C (fun _ => true) 12 (258,[3,3,43,47,73,103],11) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC14 :
    test C (fun _ => true) 12 (258,[3,47,73,103,257],12) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC15 :
    frontier C (fun _ => true) 2 [(258,[3,3,43,47,73,103,127],18)] =
    [(384,[3,3,43,47,73,103,127],18),(384,[3,43,47,73,103,127,383],25),(384,[3,43,73,103,127,281],19),
     (384,[43,73,103,127,281,383],26)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC16 :
    test C (fun _ => true) 10 (384,[3,3,43,47,73,103,127],18) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC17 :
    test C (fun _ => true) 10 (384,[3,43,47,73,103,127,383],25) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC18 :
    test C (fun _ => true) 10 (384,[3,43,73,103,127,281],19) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC19 :
    test C (fun _ => true) 10 (384,[43,73,103,127,281,383],26) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hC20 :
    test C (fun _ => true) 12 (258,[3,47,73,103,127,257],19) = true := by decide +kernel

private theorem passC : test C (fun _ => true) 19 (3,initial,0) = true := by
  have subC15 := certify (across 10 2 _ hC15
    (both hC16 (both hC17 (both hC18 (both hC19 nil)))))
  have subC12 := certify (across 12 2 _ hC12
    (both hC13 (both hC14 (both subC15 (both hC20 nil)))))
  have subC8 := certify (across 14 2 _ hC8
    (both hC9 (both hC10 (both hC11 (both subC12 nil)))))
  exact certify (across 16 3 _ hC0
    (both hC1 (both hC2 (both hC3 (both hC4
        (both hC5 (both hC6 (both hC7 (both subC8 nil)))))))))

-- Case D checks 335 states. Each frontier lists all remaining states.
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD0 :
    frontier D extra 2 [(3,[3,3,3,11,13,19],0)] =
    [(44,[3,3,3,11,13,19],0),(44,[3,3,3,13,19,43],2),(44,[3,3,3,11,13,37],1),
     (44,[3,3,3,13,37,43],3)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD1 :
    test D extra 19 (44,[3,3,3,11,13,19],0) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD2 :
    test D extra 19 (44,[3,3,3,13,19,43],2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD3 :
    frontier D extra 2 [(44,[3,3,3,11,13,37],1)] =
    [(54,[3,3,3,11,13,37],1),(54,[11,13,37,53],2),(74,[3,3,11,13,37,47],5),
     (74,[3,3,11,13,47,73],6)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD4 :
    test D extra 17 (54,[3,3,3,11,13,37],1) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD5 :
    test D extra 17 (54,[11,13,37,53],2) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD6 :
    test D extra 17 (74,[3,3,11,13,37,47],5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD7 :
    test D extra 17 (74,[3,3,11,13,47,73],6) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD8 :
    frontier D extra 3 [(44,[3,3,3,13,37,43],3)] =
    [(74,[3,3,3,13,37,43],3),(74,[3,3,3,13,43,73],4),(74,[13,37,43,53],4),(74,[13,43,53,73],5),
     (104,[3,3,13,37,43,47],7),(104,[3,3,37,43,47,103],10),(104,[3,3,13,43,47,73],8),
     (104,[3,3,43,47,73,103],11)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD9 :
    test D extra 16 (74,[3,3,3,13,37,43],3) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD10 :
    test D extra 16 (74,[3,3,3,13,43,73],4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD11 :
    test D extra 16 (74,[13,37,43,53],4) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD12 :
    test D extra 16 (74,[13,43,53,73],5) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD13 :
    test D extra 16 (104,[3,3,13,37,43,47],7) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD14 :
    test D extra 16 (104,[3,3,37,43,47,103],10) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD15 :
    test D extra 16 (104,[3,3,13,43,47,73],8) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD16 :
    frontier D extra 4 [(104,[3,3,43,47,73,103],11)] =
    [(564,[3,3,43,47,73,103,127],18),(564,[3,43,73,103,127,563],20),(564,[3,47,73,103,127,257],19),
     (564,[73,103,127,257,563],21),(564,[3,43,47,73,103,127,191],24),
     (564,[43,73,103,127,191,563],26),(752,[47,73,103,127,191,257],25),
     (752,[73,103,127,191,257,751],29)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD17 :
    test D extra 12 (564,[3,3,43,47,73,103,127],18) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD18 :
    test D extra 12 (564,[3,43,73,103,127,563],20) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD19 :
    test D extra 12 (564,[3,47,73,103,127,257],19) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD20 :
    test D extra 12 (564,[73,103,127,257,563],21) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD21 :
    test D extra 12 (564,[3,43,47,73,103,127,191],24) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD22 :
    test D extra 12 (564,[43,73,103,127,191,563],26) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD23 :
    test D extra 12 (752,[47,73,103,127,191,257],25) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD24 :
    frontier D extra 1 [(752,[73,103,127,191,257,751],29)] =
    [(6008,[73,103,127,191,257,751],29),(6008,[73,103,127,191,257,6007],32)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD25 :
    test D extra 11 (6008,[73,103,127,191,257,751],29) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD26 :
    frontier D extra 2 [(6008,[73,103,127,191,257,6007],32)] =
    [(9344,[73,103,127,191,257,6007],32),(9344,[103,127,191,257,6007,9343],39),
     (9344,[73,103,127,191,257,6007,8191],45),
     (9344,[103,127,191,257,6007,8191,9343],52)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD27 :
    test D extra 9 (9344,[73,103,127,191,257,6007],32) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD28 :
    test D extra 9 (9344,[103,127,191,257,6007,9343],39) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD29 :
    test D extra 9 (9344,[73,103,127,191,257,6007,8191],45) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD30 :
    frontier D extra 3 [(9344,[103,127,191,257,6007,8191,9343],52)] =
    [(26162,[103,127,191,257,6007,8191,9343],52),(26162,[191,257,6007,8191,9343,26161],53),
     (26162,[103,127,191,257,6007,9343,16381],53),
     (26162,[191,257,6007,9343,16381,26161],54)] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD31 :
    test D extra 6 (26162,[103,127,191,257,6007,8191,9343],52) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD32 :
    test D extra 6 (26162,[191,257,6007,8191,9343,26161],53) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD33 :
    test D extra 6 (26162,[103,127,191,257,6007,9343,16381],53) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem hD34 :
    test D extra 6 (26162,[191,257,6007,9343,16381,26161],54) = true := by decide +kernel

private theorem passD : test D extra 21 (3,initial,0) = true := by
  have subD3 := certify (across 17 2 _ hD3
    (both hD4 (both hD5 (both hD6 (both hD7 nil)))))
  have subD30 := certify (across 6 3 _ hD30
    (both hD31 (both hD32 (both hD33 (both hD34 nil)))))
  have subD26 := certify (across 9 2 _ hD26
    (both hD27 (both hD28 (both hD29 (both subD30 nil)))))
  have subD24 := certify (across 11 1 _ hD24
    (both hD25 (both subD26 nil)))
  have subD16 := certify (across 12 4 _ hD16
    (both hD17 (both hD18 (both hD19 (both hD20
        (both hD21 (both hD22 (both hD23 (both subD24 nil)))))))))
  have subD8 := certify (across 16 3 _ hD8
    (both hD9 (both hD10 (both hD11 (both hD12
        (both hD13 (both hD14 (both hD15 (both subD16 nil)))))))))
  exact certify (across 19 2 _ hD0
    (both hD1 (both hD2 (both subD3 (both subD8 nil)))))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

/-- A positive integer congruent to 2 modulo 3 needs a prime factor of that kind. -/
private theorem factor (n : ℕ) (hn : n%3=2) : ∃ p, Nat.Prime p ∧ p ∣ n ∧ p%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : q%3=2
    · exact ⟨q,hq,hd,h⟩
    obtain ⟨k,hk⟩ := hd
    have lt : k < n := by
      have := Nat.mul_le_mul_right k hq.two_le
      omega
    have hk3 : k%3=2 := by
      rw [hk, Nat.mul_mod] at hn
      rcases (show q%3=0 ∨ q%3=1 by omega) with h0|h1
      · simp [h0] at hn
      · simpa [h1] using hn
    obtain ⟨p,hp,hpk,hp3⟩ := ih k lt hk3
    exact ⟨p,hp,by rw [hk]; exact dvd_mul_of_dvd_right hpk _,hp3⟩

private theorem misses {a p d : ℕ} (he : Even a) (hp : 2 < p) (hd : Odd d)
    (period : (2:ℕ)^(2*d) ≡ 1 [MOD p]) : ¬p ∣ 2^a+1 := by
  intro h
  obtain ⟨b,hb⟩ := he
  have pow : (2^a)^d ≡ 1 [MOD p] := by
    rw [← pow_mul,show a*d=2*d*b by rw [hb]; ring, pow_mul]
    simpa using period.pow b
  have dvd : p ∣ (2^a)^d+1 := by
    simpa using h.trans (Odd.nat_add_dvd_pow_add_pow (2^a) 1 hd)
  have small := ((pow.add_right 1).dvd_iff (dvd_refl p)).mp dvd
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) small)

private def bad : Finset ℕ := {2,3,5,7,11,13,17,19,23,31,137,547}

private def good (Q : Finset ℕ) : Prop :=
  ∀ p∈Q, p.Prime ∧ p ∉ bad ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1

private theorem primeSet {Q : Finset ℕ} (hq : good Q) (p : ℕ) (h : p∈Q) :
    p.Prime ∧ p ≠ 2 := ⟨(hq p h).1, by rintro rfl; exact (hq 2 h).2.1 (by decide +kernel)⟩

private theorem roots : ∀ p : ℕ, p.Prime → p ∣ 73359 → p∈({3,11,13,19}:Finset ℕ) := by
  intro p hp hd
  rw [show 73359 = 3*3*3*11*13*19 by decide] at hd
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)] at hd
  simp only [mem_insert,mem_singleton]
  tauto

private def absent (Q S : Finset ℕ) : Prop := ∀ p∈S, p∉Q

/-- The seed contributes a marked prime. Every subset spending all copies
of three must contain that prime. Also, if q+1 spends 257, the seed cannot. -/
private theorem alternatives {a : ℕ} {Q : Finset ℕ} (ha : 262 ≤ a) (he : Even a)
    (hq : good Q) (E : (2^a+1)*131072*(∏p∈Q,(p+1))=2^(a+1)*73359*(∏p∈Q,p)) :
    absent Q A ∨ absent Q B ∨ absent Q C ∨ absent Q D := by
  have hF : (2^a+1)%3=2 := by
    obtain ⟨b,hb⟩ := he
    rw [hb, ← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
    simp
  obtain ⟨p,hp,hd,hp3⟩ := factor _ hF
  have hp2 : p ≠ 2 := by
    intro h
    have := dvd_pow_self 2 (show a ≠ 0 by omega)
    rw [h] at hd
    omega
  have hp11 : p ≠ 11 := by
    rintro rfl
    exact misses (d:=5) he (by decide) (by decide +kernel) (by decide +kernel) hd
  have outside : p ∉ ({3,11,13,19}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    omega
  obtain ⟨closure,seed,_,exclusive,_⟩ := facts (primeSet hq) roots E
  have pin := seed p hp hp2 outside hd
  have no47 : p ≠ 47 := by
    rintro rfl
    exact misses (d:=23) he (by decide) (by decide +kernel) (by decide +kernel) hd
  have no71 : p ≠ 71 := by
    rintro rfl
    exact misses (d:=35) he (by decide) (by decide +kernel) (by decide +kernel) hd
  have no191 : p ≠ 191 := by
    rintro rfl
    exact misses (d:=95) he (by decide) (by decide +kernel) (by decide +kernel) hd
  have no281 : p ≠ 281 := by
    rintro rfl
    exact misses (d:=35) he (by decide) (by decide +kernel) (by decide +kernel) hd
  have no383 : p ≠ 383 := by
    rintro rfl
    exact misses (d:=191) he (by decide) (by decide +kernel) (by decide +kernel) hd
  have reserve (T : Finset ℕ) (sub : T ⊆ Q) (full : 27 ∣ ∏q∈T,(q+1)) : p ∈ T := by
    by_contra h
    have more : insert p T ⊆ Q := insert_subset pin sub
    have four : 81 ∣ ∏ q∈Q,(q+1) := by
      apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) more)
      rw [prod_insert h]
      exact mul_dvd_mul (show 3 ∣ p+1 by omega) full
    have rhs : 81 ∣ 2^(a+1)*73359*(∏q∈Q,q) := by
      rw [← E]
      exact dvd_mul_of_dvd_right four _
    have cQ : Nat.Coprime 3 (∏q∈Q,q) :=
      Nat.coprime_prod_right_iff.mpr (fun q hq' =>
        (Nat.coprime_primes Nat.prime_three (hq q hq').1).mpr
          (by rintro rfl; exact (hq _ hq').2.1 (by decide +kernel)))
    have short : 81 ∣ 2^(a+1)*73359 := (cQ.pow_left 4).dvd_of_dvd_mul_right rhs
    exact (by decide : ¬81 ∣ 73359)
      (((show Nat.Coprime 81 2 by decide).pow_right _).dvd_of_dvd_mul_left short)
  have h17 : 17∉Q := fun h => (hq _ h).2.1 (by decide +kernel)
  have h31 : 31∉Q := fun h => (hq _ h).2.1 (by decide +kernel)
  by_cases h47 : 47∈Q
  swap
  · left
    simpa [A,absent] using show 17∉Q ∧ 31∉Q ∧ 47∉Q from ⟨h17,h31,h47⟩
  right
  have h71 : 71∉Q := by
    intro h
    have h' := reserve {47,71} (insert_subset h47 (singleton_subset_iff.mpr h)) (by decide +kernel)
    simp [no47,no71] at h'
  have no257 (q : ℕ) (h : q∈Q) (hv : 257 ∣ q+1) : 257 ∈ Q ∧ p ≠ 257 :=
    ⟨closure 257 (by decide +kernel) (by decide) (by decide +kernel) q h hv,
      fun eq => exclusive p hp hp2 outside hd q h (eq.symm ▸ hv)⟩
  by_cases h191 : 191∈Q
  · right; right
    have h383 : 383∉Q := by
      intro h
      have h' := reserve {47,191,383} (insert_subset h47 (insert_subset h191 (singleton_subset_iff.mpr h))) (by decide +kernel)
      simp [no47,no191,no383] at h'
    have h281 : 281∉Q := by
      intro h
      have h' := reserve {47,191,281} (insert_subset h47 (insert_subset h191 (singleton_subset_iff.mpr h))) (by decide +kernel)
      simp [no47,no191,no281] at h'
    have h257 (q : ℕ) (hv : 257 ∣ q+1) : q∉Q := by
      intro h
      obtain ⟨hin,hn⟩ := no257 q h hv
      have h' := reserve {47,191,257} (insert_subset h47 (insert_subset h191 (singleton_subset_iff.mpr hin))) (by decide +kernel)
      simp [no47,no191,hn] at h'
    simp [D,absent,h17,h31,h71,h383,h281,h257 4111 (by decide),h257 16447 (by decide)]
  by_cases h383 : 383∈Q
  · right; left
    have h257 (q : ℕ) (hv : 257 ∣ q+1) : q∉Q := by
      intro h
      obtain ⟨hin,hn⟩ := no257 q h hv
      have h' := reserve {47,383,257} (insert_subset h47 (insert_subset h383 (singleton_subset_iff.mpr hin))) (by decide +kernel)
      simp [no47,no383,hn] at h'
    simp [C,absent,h17,h31,h71,h191,h257 4111 (by decide),h257 16447 (by decide)]
  left
  simp [B,absent,h17,h31,h71,h191,h383]

private theorem extra_sound (q : ℕ) (hp : q.Prime) : extra q = true := by
  have no (d : ℕ) : trial q d = false := by
    unfold trial
    simp only [decide_eq_false_iff_not]
    rintro ⟨h1,h2,h3⟩
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with h|h <;> omega
  simp [extra, no]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem reject {a : ℕ} {Q T : Finset ℕ} (ha : 262 ≤ a) (hq : good Q)
    (E : (2^a+1)*131072*(∏p∈Q,(p+1))=2^(a+1)*73359*(∏p∈Q,p))
    (ht : absent Q T) (f : ℕ → Bool) (hf : ∀ q : ℕ, q.Prime → f q = true)
    (cert : ∃ k, test T f k (3,initial,0) = true) : False := by
  obtain ⟨loQ,hiQ⟩ := Seed73359Algebra.interval ha (fun p h => (hq p h).1) E
  have cap := Seed73359Algebra.capacity (C:=1) (D:=73359) (one_dvd _)
    (by decide) (by decide) (by decide) E
  refine Census73359.sound false T f hf cert (primeSet hq) ?_ cap loQ hiQ
  intro p hp
  obtain ⟨_,hb,h5,h7⟩ := hq p hp
  have sub : ({2,3,5,7,11,13,19,23,137,547}:Finset ℕ) ⊆ bad := by decide +kernel
  exact ⟨fun h => hb (sub h), fun h => ht p h hp, h5,h7⟩

end Seed37
open Seed37 Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2_H2_R1.H3 := by
  refine ⟨0,?_⟩
  intro a ha he _ _ _ _ V hv E
  have h37 : 37 ∉ V := fun h => (hv _ h).2.1 (by decide +kernel)
  have hQ : good (insert 37 V) := by
    intro p hp
    rcases mem_insert.mp hp with h|h
    · subst p
      decide +kernel
    obtain ⟨hP,hb,h5,h7⟩ := hv p h
    have sub : bad ⊆ ({2,3,5,7,11,13,17,19,23,31,37,137,547}:Finset ℕ) := by decide +kernel
    exact ⟨hP,fun h => hb (sub h), h5,h7⟩
  have normalized :
      (2^a+1)*131072*(∏p∈insert 37 V,(p+1))=2^(a+1)*73359*(∏p∈insert 37 V,p) := by
    rw [prod_insert h37,prod_insert h37]
    calc
      _ = 19*((2^a+1)*262144*(∏p∈V,(p+1))) := by ring
      _ = _ := by rw [E]; ring
  exfalso
  rcases alternatives ha he hQ normalized with h|h|h|h
  · exact reject ha hQ normalized h (fun _ => true) (fun _ _ => rfl) ⟨12, passA⟩
  · exact reject ha hQ normalized h (fun _ => true) (fun _ _ => rfl) ⟨15, passB⟩
  · exact reject ha hQ normalized h (fun _ => true) (fun _ _ => rfl) ⟨19, passC⟩
  · exact reject ha hQ normalized h extra extra_sound ⟨21, passD⟩
