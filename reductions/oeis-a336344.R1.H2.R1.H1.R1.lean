import OMAReductions.R_oeis_a336344_R1_H2_R1

/-!
OEIS A336344. Continued fractions for numerators congruent to two modulo eight.
李金城 · AI-assisted formalization with Codex (GPT-6).
This is a reduction. The four residual hypotheses remain open.

The proof uses the terminal and prepend lemmas of chuyeow, the split of
muhuuh and the polynomial certificate idea of JinhyeokYun and vidvudsc.
Here each quotient is encoded by (constant, slope), with one subtracted
from the constant and two subtracted at the last position. A reverse fold reconstructs
the two continuants and refuses a multiplication of degree above two.
The small initial cases are checked separately.
-/

namespace OMA.R_oeis_a336344_R1_H2_R1_H1_R1
open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

private theorem chain (z : ℕ × ℕ) (qs : List (ℕ × ℕ))
    (a b c d e f : ℕ) :
    let step := fun (q : ℕ × ℕ) (s : Option ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) =>
      match s with
      | none => none
      | some (p, r) =>
        if q.2 * p.2.2 = 0 then
          some ((((q.1+1)*p.1+r.1), (q.1+1)*p.2.1+q.2*p.1+r.2.1,
            (q.1+1)*p.2.2+q.2*p.2.1+r.2.2), p)
        else none
    qs.foldr step (some ((z.1+2,z.2,0),(1,0,0))) = some ((a,b,c),(d,e,f)) →
    ∀ t : ℕ, let N := a+b*t+c*t^2
             let K := d+e*t+f*t^2
             0 < K ∧ K < N ∧ Nat.gcd N K = 1 ∧ cfLen N K = qs.length+1 := by
  intro step
  induction qs generalizing a b c d e f with
  | nil =>
    simp only [List.foldr_nil, Option.some.injEq, Prod.mk.injEq]
    rintro ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ t
    simpa using terminal (z.1+2+z.2*t) (by omega)
  | cons q l ih =>
    rw [List.foldr_cons]
    cases h : l.foldr step (some ((z.1+2,z.2,0),(1,0,0))) with
    | none => simp [step]
    | some p =>
      rcases p with ⟨⟨u,v,w⟩,x,y,z'⟩
      have prev := ih _ _ _ _ _ _ h
      dsimp [step]
      split
      · rename_i hz
        simp only [Option.some.injEq, Prod.mk.injEq]
        rintro ⟨⟨ha,hb,hc⟩,hd,he,hf⟩ t
        subst a b c d e f
        have hp := prepend (q.1+1+q.2*t) (by omega) (prev t)
        have eq : (q.1+1+q.2*t)*(u+v*t+w*t^2)+(x+y*t+z'*t^2) =
            ((q.1+1)*u+x) + ((q.1+1)*v+q.2*u+y)*t + ((q.1+1)*w+q.2*v+z')*t^2 := by
          linear_combination t^3 * hz
        rw [eq] at hp
        exact hp
      · simp

private theorem family (n m k u : ℕ) (l r : List (ℕ × ℕ))
    (h : ∀ t : ℕ, 0 < k+u*t ∧ k+u*t < n+m*t ∧ Nat.gcd (n+m*t) (k+u*t) = 1 ∧
      cfLen (n+m*t) (k+u*t) = l.length+1)
    (g : ∀ t : ℕ, 0 < k*k+(2*k*u)*t+(u*u)*t^2 ∧
      k*k+(2*k*u)*t+(u*u)*t^2 < n*n+(2*n*m)*t+(m*m)*t^2 ∧
      Nat.gcd (n*n+(2*n*m)*t+(m*m)*t^2) (k*k+(2*k*u)*t+(u*u)*t^2) = 1 ∧
      cfLen (n*n+(2*n*m)*t+(m*m)*t^2) (k*k+(2*k*u)*t+(u*u)*t^2) = r.length+1)
    (len : r.length+1 = 2*(l.length+1)) (t : ℕ) :
    ∃ j, 1 ≤ j ∧ j ≤ n+m*t ∧ Nat.gcd (n+m*t) j = 1 ∧
      cfLen ((n+m*t)^2) (j^2) = 2*cfLen (n+m*t) j := by
  have v := h t
  refine ⟨k+u*t, v.1, v.2.1.le, v.2.2.1, ?_⟩
  rw [v.2.2.2, ← len, ← (g t).2.2.2]
  congr 1 <;> ring

private theorem cert (n m k u : ℕ) (z : ℕ × ℕ) (l : List (ℕ × ℕ))
    (w : ℕ × ℕ) (r : List (ℕ × ℕ)) :
    let step := fun (q : ℕ × ℕ) (s : Option ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) =>
      match s with
      | none => none
      | some (p, r) =>
        if q.2 * p.2.2 = 0 then
          some ((((q.1+1)*p.1+r.1), (q.1+1)*p.2.1+q.2*p.1+r.2.1,
            (q.1+1)*p.2.2+q.2*p.2.1+r.2.2), p)
        else none
    l.foldr step (some ((z.1+2,z.2,0),(1,0,0))) = some ((n,m,0),(k,u,0)) ∧
    r.foldr step (some ((w.1+2,w.2,0),(1,0,0))) =
      some ((n*n,2*n*m,m*m),(k*k,2*k*u,u*u)) ∧ r.length+1 = 2*(l.length+1) →
    ∀ t : ℕ, ∃ j : ℕ, 1 ≤ j ∧ j ≤ n+m*t ∧ Nat.gcd (n+m*t) j = 1 ∧ cfLen ((n+m*t)^2) (j^2) = 2*cfLen (n+m*t) j := by
  intro step h
  exact family n m k u l r
    (by simpa only [Nat.zero_mul, Nat.add_zero] using chain z l n m 0 k u 0 h.1)
    (chain w r _ _ _ _ _ _ h.2.1) h.2.2

private theorem advance (r m : ℕ)
    (base : 71 ≤ r → ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ Nat.gcd (r) j = 1 ∧ cfLen ((r)^2) (j^2) = 2*cfLen (r) j)
    (tail : ∀ t : ℕ, 71 ≤ r+m+m*t → ∃ j : ℕ, 1 ≤ j ∧ j ≤ r+m+m*t ∧ Nat.gcd (r+m+m*t) j = 1 ∧ cfLen ((r+m+m*t)^2) (j^2) = 2*cfLen (r+m+m*t) j) :
    ∀ t : ℕ, 71 ≤ r+m*t → ∃ j : ℕ, 1 ≤ j ∧ j ≤ r+m*t ∧ Nat.gcd (r+m*t) j = 1 ∧ cfLen ((r+m*t)^2) (j^2) = 2*cfLen (r+m*t) j := by
  intro t
  cases t with
  | zero => simpa using base
  | succ t =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]
    exact tail t

private theorem useClass (n m r : ℕ) (hn : 71 ≤ n) (h : n % m = r)
    (proof : ∀ t : ℕ, 71 ≤ r+m*t → ∃ j : ℕ, 1 ≤ j ∧ j ≤ r+m*t ∧ Nat.gcd (r+m*t) j = 1 ∧ cfLen ((r+m*t)^2) (j^2) = 2*cfLen (r+m*t) j) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  have e : r + m*(n/m) = n := h ▸ Nat.mod_add_div n m
  have v := proof (n/m)
  rw [e] at v
  exact v hn

set_option maxHeartbeats 2000000 in
private theorem block0 (n : ℕ) (hn : 71 ≤ n) (h : n % 18 ∈ ([2] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · exact useClass n 18 2 hn h
      (advance 2 18 (by omega)
      (advance 20 18 (by omega)
      (advance 38 18 (by omega)
      (advance 56 18 (by omega)
      (fun t _ => cert 74 18 25 6 (22,6) [(1,0),(0,0)] (2,1) [(7,0),(0,0),(2,1),(4,0),(6,0)] (by decide +kernel) t)))))

set_option maxHeartbeats 2000000 in
private theorem block1 (n : ℕ) (hn : 71 ≤ n) (h : n % 54 ∈ ([26,6,36,12] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · exact useClass n 54 26 hn h
      (advance 26 54 (by omega)
      (fun t _ => cert 80 54 77 54 (0,0) [(0,0),(24,18),(0,0)] (25,0) [(0,0),(11,9),(0,0),(0,0),(1,0),(1,0),(0,1)] (by decide +kernel) t))
  · exact useClass n 54 6 hn h
      (advance 6 54 (by omega)
      (advance 60 54 (by omega)
      (fun t _ => cert 114 54 37 18 (1,0) [(2,0),(11,6)] (7,0) [(8,0),(1,1),(34,0),(0,0),(0,1)] (by decide +kernel) t)))
  · exact useClass n 54 36 hn h
      (advance 36 54 (by omega)
      (fun t _ => cert 90 54 29 18 (0,0) [(2,0),(8,6),(0,0)] (1,0) [(8,0),(0,1),(0,0),(0,0),(1,0),(1,0),(13,9)] (by decide +kernel) t))
  · exact useClass n 54 12 hn h
      (advance 12 54 (by omega)
      (advance 66 54 (by omega)
      (fun t _ => cert 120 54 41 18 (0,0) [(1,0),(0,0),(11,6),(0,0)] (6,0) [(7,0),(0,0),(0,1),(2,0),(2,0),(0,0),(1,0),(0,1),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block2 (n : ℕ) (hn : 71 ≤ n) (h : n % 108 ∈ ([18,30,102] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact useClass n 108 18 hn h
      (advance 18 108 (by omega)
      (advance 126 108 (fun _ => cert 126 0 47 0 (0,0) [(1,0),(0,0),(1,0),(6,0)] (0,0) [(6,0),(4,0),(1,0),(0,0),(5,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 234 108 155 72 (1,0) [(0,0),(0,0),(0,0),(24,12)] (1,0) [(1,0),(2,0),(0,0),(0,1),(1,0),(0,0),(0,0),(8,0),(18,9)] (by decide +kernel) t)))
  · exact useClass n 108 30 hn h
      (advance 30 108 (by omega)
      (advance 138 108 (fun _ => cert 138 0 29 0 (5,0) [(3,0),(0,0),(2,0)] (16,0) [(21,0),(0,0),(0,0),(0,0),(3,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 246 108 163 72 (0,0) [(0,0),(0,0),(0,0),(25,12),(0,0)] (0,0) [(1,0),(2,0),(0,0),(0,1),(0,0),(0,0),(34,0),(1,0),(0,1),(0,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 108 102 hn h
      (advance 102 108 (fun _ => cert 102 0 29 0 (12,0) [(2,0),(0,0),(0,0)] (11,0) [(11,0),(1,0),(0,0),(1,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 210 108 139 72 (0,0) [(0,0),(0,0),(0,0),(21,12),(0,0)] (0,0) [(1,0),(2,0),(0,0),(0,1),(4,0),(0,0),(2,0),(5,0),(0,1),(0,0),(2,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block3 (n : ℕ) (hn : 71 ≤ n) (h : n % 150 ∈ ([68] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · exact useClass n 150 68 hn h
      (advance 68 150 (by omega)
      (advance 218 150 (fun _ => cert 218 0 7 0 (5,0) [(30,0)] (4,0) [(968,0),(0,0),(6,0)] (by decide +kernel) 0)
      (fun t _ => cert 368 150 221 90 (71,30) [(0,0),(0,0),(0,0),(0,0)] (0,1) [(1,0),(0,0),(2,0),(1,0),(1,1),(80,0),(0,0),(3,0),(1,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block4 (n : ℕ) (hn : 71 ≤ n) (h : n % 162 ∈ ([8] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · exact useClass n 162 8 hn h
      (advance 8 162 (by omega)
      (advance 170 162 (fun _ => cert 170 0 9 0 (6,0) [(17,0),(0,0)] (2,0) [(355,0),(0,0),(2,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 332 162 37 18 (34,18) [(7,0),(0,0)] (0,1) [(79,0),(0,0),(0,1),(16,0),(18,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block5 (n : ℕ) (hn : 71 ≤ n) (h : n % 250 ∈ ([78,98,128,142,168,188,208,218,10,170] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 250 78 hn h
      (advance 78 250 (fun _ => cert 78 0 37 0 (2,0) [(1,0),(8,0)] (2,0) [(3,0),(1,0),(2,0),(0,0),(36,0)] (by decide +kernel) 0)
      (advance 328 250 (fun _ => cert 328 0 3 0 (1,0) [(108,0)] (0,0) [(11952,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 578 250 573 250 (0,0) [(0,0),(113,50),(0,0),(0,0)] (0,0) [(0,0),(56,25),(18,0),(0,0),(0,1),(1,0),(0,0),(4,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 250 98 hn h
      (advance 98 250 (fun _ => cert 98 0 9 0 (6,0) [(9,0),(0,0)] (0,0) [(117,0),(0,0),(0,0),(2,0),(4,0)] (by decide +kernel) 0)
      (advance 348 250 (fun _ => cert 348 0 19 0 (4,0) [(17,0),(2,0)] (5,0) [(334,0),(1,0),(6,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 598 250 593 250 (0,0) [(0,0),(117,50),(0,0),(0,0)] (0,0) [(0,0),(58,25),(18,0),(0,0),(0,1),(1,0),(2,0),(4,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 250 128 hn h
      (advance 128 250 (fun _ => cert 128 0 25 0 (1,0) [(4,0),(7,0)] (42,0) [(25,0),(3,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 378 250 (fun _ => cert 378 0 43 0 (0,0) [(7,0),(0,0),(2,0),(0,0),(2,0)] (4,0) [(76,0),(2,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 628 250 623 250 (0,0) [(0,0),(123,50),(0,0),(0,0)] (2,0) [(0,0),(61,25),(18,0),(0,0),(0,1),(0,0),(0,0),(3,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 250 142 hn h
      (advance 142 250 (fun _ => cert 142 0 5 0 (0,0) [(27,0),(1,0)] (0,0) [(805,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 392 250 387 250 (0,0) [(0,0),(76,50),(1,0)] (123,0) [(0,0),(37,25),(1,0),(3,0),(0,0),(0,0),(0,1)] (by decide +kernel) t))
  · exact useClass n 250 168 hn h
      (advance 168 250 (fun _ => cert 168 0 17 0 (0,0) [(8,0),(0,0),(6,0)] (0,0) [(96,0),(0,0),(0,0),(0,0),(17,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 418 250 (fun _ => cert 418 0 3 0 (1,0) [(138,0)] (0,0) [(19412,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 668 250 663 250 (0,0) [(0,0),(131,50),(0,0),(0,0)] (0,0) [(0,0),(65,25),(18,0),(0,0),(0,1),(0,0),(1,0),(1,0),(7,0)] (by decide +kernel) t)))
  · exact useClass n 250 188 hn h
      (advance 188 250 (fun _ => cert 188 0 25 0 (10,0) [(6,0),(0,0),(0,0)] (2,0) [(55,0),(0,0),(0,0),(3,0),(1,0),(4,0),(0,0)] (by decide +kernel) 0)
      (advance 438 250 (fun _ => cert 438 0 17 0 (2,0) [(24,0),(0,0),(2,0)] (3,0) [(662,0),(0,0),(3,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 688 250 683 250 (0,0) [(0,0),(135,50),(0,0),(0,0)] (3,0) [(0,0),(67,25),(18,0),(0,0),(0,1),(0,0),(2,0),(0,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 250 208 hn h
      (advance 208 250 (fun _ => cert 208 0 11 0 (8,0) [(17,0),(0,0)] (0,0) [(356,0),(0,0),(0,0),(3,0),(5,0)] (by decide +kernel) 0)
      (advance 458 250 (fun _ => cert 458 0 9 0 (6,0) [(49,0),(0,0)] (0,0) [(2588,0),(0,0),(1,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 708 250 703 250 (0,0) [(0,0),(139,50),(0,0),(0,0)] (1,0) [(0,0),(69,25),(18,0),(0,0),(0,1),(0,0),(5,0),(0,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 250 218 hn h
      (advance 218 250 (fun _ => cert 218 0 7 0 (5,0) [(30,0)] (4,0) [(968,0),(0,0),(6,0)] (by decide +kernel) 0)
      (advance 468 250 (fun _ => cert 468 0 17 0 (6,0) [(26,0),(0,0),(0,0)] (5,0) [(756,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 718 250 713 250 (0,0) [(0,0),(141,50),(0,0),(0,0)] (1,0) [(0,0),(70,25),(18,0),(0,0),(0,1),(0,0),(9,0),(1,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 250 10 hn h
      (advance 10 250 (by omega)
      (advance 260 250 (fun _ => cert 260 0 9 0 (6,0) [(27,0),(0,0)] (0,0) [(833,0),(0,0),(0,0),(2,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 510 250 101 50 (3,0) [(4,0),(19,10)] (23,0) [(24,0),(1,1),(98,0),(0,0),(0,1)] (by decide +kernel) t)))
  · exact useClass n 250 170 hn h
      (advance 170 250 (fun _ => cert 170 0 9 0 (6,0) [(17,0),(0,0)] (2,0) [(355,0),(0,0),(2,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 420 250 83 50 (0,0) [(4,0),(15,10),(0,0),(0,0)] (0,0) [(24,0),(0,1),(0,0),(0,0),(0,0),(5,0),(40,25),(0,0),(0,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block6 (n : ℕ) (hn : 71 ≤ n) (h : n % 250 ∈ ([40,80,110,130,210] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · exact useClass n 250 40 hn h
      (advance 40 250 (by omega)
      (advance 290 250 (fun _ => cert 290 0 39 0 (0,0) [(6,0),(1,0),(2,0),(1,0)] (0,0) [(54,0),(2,0),(1,0),(1,0),(0,0),(0,0),(3,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 540 250 109 50 (2,0) [(3,0),(0,0),(19,10),(0,0)] (22,0) [(23,0),(0,0),(0,1),(4,0),(2,0),(0,0),(3,0),(0,1),(0,0)] (by decide +kernel) t)))
  · exact useClass n 250 80 hn h
      (advance 80 250 (fun _ => cert 80 0 13 0 (0,0) [(5,0),(5,0)] (5,0) [(36,0),(0,0),(5,0),(0,0),(1,0)] (by decide +kernel) 0)
      (advance 330 250 (fun _ => cert 330 0 23 0 (5,0) [(13,0),(1,0),(0,0)] (0,0) [(204,0),(0,0),(5,0),(5,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 580 250 117 50 (0,0) [(3,0),(0,0),(21,10),(1,0)] (0,0) [(23,0),(0,0),(0,1),(1,0),(0,0),(4,0),(0,0),(56,25),(1,0)] (by decide +kernel) t)))
  · exact useClass n 250 110 hn h
      (advance 110 250 (fun _ => cert 110 0 13 0 (4,0) [(7,0),(1,0)] (0,0) [(70,0),(0,0),(0,0),(1,0),(15,0)] (by decide +kernel) 0)
      (advance 360 250 (fun _ => cert 360 0 67 0 (6,0) [(4,0),(1,0),(0,0),(1,0)] (4,0) [(27,0),(0,0),(5,0),(0,0),(1,0),(0,0),(0,0),(0,0),(7,0)] (by decide +kernel) 0)
      (fun t _ => cert 610 250 123 50 (0,0) [(3,0),(0,0),(22,10),(0,0),(0,0)] (1,0) [(23,0),(0,0),(0,1),(1,0),(6,0),(0,0),(4,0),(1,1),(2,0),(0,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 250 130 hn h
      (advance 130 250 (fun _ => cert 130 0 3 0 (1,0) [(42,0)] (0,0) [(1876,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 380 250 (fun _ => cert 380 0 9 0 (0,0) [(41,0),(3,0)] (9,0) [(1781,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 630 250 127 50 (0,0) [(3,0),(0,0),(23,10),(1,0)] (2,0) [(23,0),(0,0),(0,1),(0,0),(0,0),(3,0),(1,0),(61,25),(0,0)] (by decide +kernel) t)))
  · exact useClass n 250 210 hn h
      (advance 210 250 (fun _ => cert 210 0 13 0 (0,0) [(15,0),(5,0)] (0,0) [(259,0),(0,0),(16,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 460 250 (fun _ => cert 460 0 33 0 (0,0) [(12,0),(0,0),(14,0)] (0,0) [(193,0),(2,0),(2,0),(0,0),(4,0),(3,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 710 250 143 50 (0,0) [(3,0),(0,0),(26,10),(0,0),(0,0)] (0,0) [(23,0),(0,0),(0,1),(0,0),(5,0),(0,0),(1,0),(2,0),(0,0),(1,1),(11,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block7 (n : ℕ) (hn : 71 ≤ n) (h : n % 256 ∈ ([34,114,130,146,210,226] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · exact useClass n 256 34 hn h
      (advance 34 256 (by omega)
      (advance 290 256 (fun _ => cert 290 0 39 0 (0,0) [(6,0),(1,0),(2,0),(1,0)] (0,0) [(54,0),(2,0),(1,0),(1,0),(0,0),(0,0),(3,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 546 256 269 128 (0,0) [(1,0),(32,16),(0,0),(0,0),(0,0)] (4,0) [(3,0),(7,4),(1,0),(0,0),(8,0),(0,0),(0,1),(3,0),(0,0),(1,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 256 114 hn h
      (advance 114 256 (fun _ => cert 114 0 37 0 (1,0) [(2,0),(11,0)] (7,0) [(8,0),(1,0),(34,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 370 256 181 128 (0,0) [(1,0),(21,16),(0,0),(0,0),(0,0)] (9,0) [(3,0),(4,4),(0,0),(0,0),(1,0),(5,0),(0,1),(2,0),(0,0),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 256 130 hn h
      (advance 130 256 (fun _ => cert 130 0 3 0 (1,0) [(42,0)] (0,0) [(1876,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 386 256 189 128 (0,0) [(1,0),(22,16),(0,0),(0,0),(0,0)] (1,0) [(3,0),(4,4),(0,0),(4,0),(1,0),(1,0),(0,1),(10,0),(0,0),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 256 146 hn h
      (advance 146 256 (fun _ => cert 146 0 23 0 (5,0) [(5,0),(1,0),(0,0)] (4,0) [(39,0),(2,0),(1,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (advance 402 256 (fun _ => cert 402 0 23 0 (9,0) [(16,0),(1,0)] (3,0) [(304,0),(1,0),(22,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 658 256 325 128 (0,0) [(1,0),(39,16),(0,0),(0,0),(0,0)] (0,0) [(3,0),(9,4),(9,0),(0,0),(0,0),(0,0),(0,1),(0,0),(7,0),(0,0),(4,0)] (by decide +kernel) t)))
  · exact useClass n 256 210 hn h
      (advance 210 256 (fun _ => cert 210 0 13 0 (0,0) [(15,0),(5,0)] (0,0) [(259,0),(0,0),(16,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 466 256 229 128 (0,0) [(1,0),(27,16),(0,0),(0,0),(0,0)] (2,0) [(3,0),(6,4),(9,0),(0,0),(0,0),(0,0),(0,1),(5,0),(0,0),(1,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 256 226 hn h
      (advance 226 256 (fun _ => cert 226 0 29 0 (3,0) [(6,0),(0,0),(2,0),(0,0)] (1,0) [(59,0),(0,0),(1,0),(0,0),(1,0),(0,0),(3,0),(1,0),(0,0)] (by decide +kernel) 0)
      (advance 482 256 (fun _ => cert 482 0 21 0 (18,0) [(21,0),(0,0)] (3,0) [(525,0),(0,0),(3,0),(2,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 738 256 365 128 (0,0) [(1,0),(44,16),(0,0),(0,0),(0,0)] (0,0) [(3,0),(10,4),(1,0),(0,0),(8,0),(0,0),(0,1),(0,0),(23,0),(0,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block8 (n : ℕ) (hn : 71 ≤ n) (h : n % 288 ∈ ([10,50] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact useClass n 288 10 hn h
      (advance 10 288 (by omega)
      (fun t _ => cert 298 288 49 48 (2,0) [(5,0),(11,12)] (6,0) [(35,0),(0,1),(70,0),(0,0),(2,4)] (by decide +kernel) t))
  · exact useClass n 288 50 hn h
      (advance 50 288 (by omega)
      (advance 338 288 (fun _ => cert 338 0 9 0 (2,0) [(36,0),(0,0),(0,0)] (0,0) [(1409,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 626 288 105 48 (2,0) [(4,0),(0,0),(24,12)] (1,0) [(34,0),(0,0),(0,1),(4,0),(6,0),(33,16),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block9 (n : ℕ) (hn : 71 ≤ n) (h : n % 392 ∈ ([194,362] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact useClass n 392 194 hn h
      (advance 194 392 (fun _ => cert 194 0 13 0 (10,0) [(13,0),(0,0)] (1,0) [(221,0),(0,0),(1,0),(2,0),(4,0)] (by decide +kernel) 0)
      (advance 586 392 (fun _ => cert 586 0 5 0 (3,0) [(116,0)] (2,0) [(13734,0),(0,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 978 392 559 224 (137,56) [(0,0),(0,0),(1,0),(0,0)] (0,1) [(2,0),(15,0),(1,1),(1,0),(2,0),(2,0),(0,0),(50,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 392 362 hn h
      (advance 362 392 (fun _ => cert 362 0 17 0 (0,0) [(20,0),(2,0),(1,0)] (2,0) [(452,0),(1,0),(2,0),(0,0),(0,0),(0,0),(1,0)] (by decide +kernel) 0)
      (advance 754 392 (fun _ => cert 754 0 5 0 (2,0) [(149,0),(0,0)] (0,0) [(22739,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 1146 392 655 224 (161,56) [(0,0),(0,0),(1,0),(0,0)] (0,1) [(2,0),(15,0),(1,1),(0,0),(5,0),(3,0),(7,0),(11,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block10 (n : ℕ) (hn : 71 ≤ n) (h : n % 686 ∈ ([10,12,24,80,124,128,234,250,284,348] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 686 10 hn h
      (advance 10 686 (by omega)
      (advance 696 686 (fun _ => cert 696 0 13 0 (4,0) [(52,0),(0,0),(0,0)] (3,0) [(2865,0),(1,0),(0,0),(1,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1382 686 1375 686 (1,0) [(0,0),(195,98),(1,0)] (7,0) [(0,0),(96,49),(0,0),(26,0),(0,1),(0,0),(36,0)] (by decide +kernel) t)))
  · exact useClass n 686 12 hn h
      (advance 12 686 (by omega)
      (advance 698 686 (fun _ => cert 698 0 11 0 (3,0) [(62,0),(1,0)] (0,0) [(4025,0),(1,0),(10,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1384 686 1377 686 (0,0) [(0,0),(195,98),(0,0),(1,0)] (4,0) [(0,0),(97,49),(8,0),(2,0),(0,1),(0,0),(1,0),(3,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 686 24 hn h
      (advance 24 686 (by omega)
      (advance 710 686 (fun _ => cert 710 0 39 0 (5,0) [(17,0),(3,0),(0,0)] (0,0) [(330,0),(1,0),(1,0),(0,0),(9,0),(5,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1396 686 1389 686 (1,0) [(0,0),(197,98),(1,0)] (0,0) [(0,0),(97,49),(0,0),(26,0),(0,1),(0,0),(169,0)] (by decide +kernel) t)))
  · exact useClass n 686 80 hn h
      (advance 80 686 (fun _ => cert 80 0 13 0 (0,0) [(5,0),(5,0)] (5,0) [(36,0),(0,0),(5,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 766 686 759 686 (1,0) [(0,0),(107,98),(1,0)] (3,0) [(0,0),(52,49),(0,0),(26,0),(0,1),(12,0),(4,0)] (by decide +kernel) t))
  · exact useClass n 686 124 hn h
      (advance 124 686 (fun _ => cert 124 0 33 0 (6,0) [(2,0),(0,0),(2,0)] (0,0) [(13,0),(7,0),(1,0),(0,0),(0,0),(0,0),(6,0)] (by decide +kernel) 0)
      (advance 810 686 (fun _ => cert 810 0 31 0 (1,0) [(25,0),(6,0),(0,0)] (8,0) [(681,0),(0,0),(1,0),(0,0),(0,0),(0,0),(7,0)] (by decide +kernel) 0)
      (fun t _ => cert 1496 686 1489 686 (0,0) [(0,0),(211,98),(0,0),(1,0)] (5,0) [(0,0),(105,49),(8,0),(2,0),(0,1),(0,0),(4,0),(0,0),(5,0)] (by decide +kernel) t)))
  · exact useClass n 686 128 hn h
      (advance 128 686 (fun _ => cert 128 0 25 0 (1,0) [(4,0),(7,0)] (42,0) [(25,0),(3,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 814 686 807 686 (0,0) [(0,0),(114,98),(2,0)] (341,0) [(0,0),(56,49),(1,0),(0,0),(0,0),(4,0),(0,1)] (by decide +kernel) t))
  · exact useClass n 686 234 hn h
      (advance 234 686 (fun _ => cert 234 0 19 0 (4,0) [(11,0),(2,0)] (10,0) [(150,0),(0,0),(1,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 920 686 913 686 (1,0) [(0,0),(129,98),(1,0)] (32,0) [(0,0),(63,49),(0,0),(26,0),(0,1),(2,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 686 250 hn h
      (advance 250 686 (fun _ => cert 250 0 19 0 (1,0) [(12,0),(5,0)] (0,0) [(172,0),(6,0),(0,0),(1,0),(6,0)] (by decide +kernel) 0)
      (fun t _ => cert 936 686 929 686 (0,0) [(0,0),(131,98),(0,0),(1,0)] (0,0) [(0,0),(65,49),(8,0),(2,0),(0,1),(25,0),(1,0),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 686 284 hn h
      (advance 284 686 (fun _ => cert 284 0 35 0 (1,0) [(7,0),(7,0),(0,0)] (3,0) [(64,0),(0,0),(4,0),(2,0),(4,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 970 686 (fun _ => cert 970 0 23 0 (1,0) [(41,0),(4,0),(0,0)] (12,0) [(1777,0),(0,0),(0,0),(0,0),(2,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1656 686 1649 686 (1,0) [(0,0),(234,98),(0,0),(0,0)] (17,0) [(0,0),(116,49),(0,0),(0,0),(5,0),(1,0),(0,1),(0,0),(16,0)] (by decide +kernel) t)))
  · exact useClass n 686 348 hn h
      (advance 348 686 (fun _ => cert 348 0 19 0 (4,0) [(17,0),(2,0)] (5,0) [(334,0),(1,0),(6,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1034 686 1027 686 (0,0) [(0,0),(145,98),(0,0),(1,0)] (2,0) [(0,0),(72,49),(8,0),(2,0),(0,1),(4,0),(0,0),(0,0),(6,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block11 (n : ℕ) (hn : 71 ≤ n) (h : n % 686 ∈ ([360,376,486,494,502,530,572,634,670,14] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 686 360 hn h
      (advance 360 686 (fun _ => cert 360 0 67 0 (6,0) [(4,0),(1,0),(0,0),(1,0)] (4,0) [(27,0),(0,0),(5,0),(0,0),(1,0),(0,0),(0,0),(0,0),(7,0)] (by decide +kernel) 0)
      (fun t _ => cert 1046 686 1039 686 (1,0) [(0,0),(147,98),(1,0)] (9,0) [(0,0),(72,49),(0,0),(26,0),(0,1),(1,0),(14,0)] (by decide +kernel) t))
  · exact useClass n 686 376 hn h
      (advance 376 686 (fun _ => cert 376 0 9 0 (0,0) [(40,0),(0,0),(2,0)] (0,0) [(1744,0),(1,0),(0,0),(0,0),(0,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 1062 686 1055 686 (0,0) [(0,0),(149,98),(0,0),(1,0)] (0,0) [(0,0),(74,49),(8,0),(2,0),(0,1),(3,0),(0,0),(0,0),(17,0)] (by decide +kernel) t))
  · exact useClass n 686 486 hn h
      (advance 486 686 (fun _ => cert 486 0 5 0 (3,0) [(96,0)] (2,0) [(9446,0),(0,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 1172 686 1165 686 (1,0) [(0,0),(165,98),(1,0)] (112,0) [(0,0),(81,49),(0,0),(26,0),(0,1),(0,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 686 494 hn h
      (advance 494 686 (fun _ => cert 494 0 9 0 (6,0) [(53,0),(0,0)] (2,0) [(3011,0),(0,0),(2,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 1180 686 1173 686 (1,0) [(0,0),(166,98),(0,0),(0,0)] (83,0) [(0,0),(82,49),(0,0),(0,0),(5,0),(1,0),(0,1),(2,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 686 502 hn h
      (advance 502 686 (fun _ => cert 502 0 53 0 (1,0) [(8,0),(1,0),(7,0)] (1,0) [(88,0),(0,0),(1,0),(1,0),(15,0),(2,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 1188 686 1181 686 (0,0) [(0,0),(167,98),(0,0),(1,0)] (0,0) [(0,0),(83,49),(8,0),(2,0),(0,1),(1,0),(1,0),(6,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 686 530 hn h
      (advance 530 686 (fun _ => cert 530 0 31 0 (1,0) [(16,0),(9,0)] (1,0) [(291,0),(2,0),(1,0),(0,0),(30,0)] (by decide +kernel) 0)
      (fun t _ => cert 1216 686 1209 686 (0,0) [(0,0),(171,98),(0,0),(1,0)] (0,0) [(0,0),(85,49),(8,0),(2,0),(0,1),(1,0),(3,0),(6,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 686 572 hn h
      (advance 572 686 (fun _ => cert 572 0 41 0 (0,0) [(12,0),(0,0),(18,0)] (0,0) [(193,0),(0,0),(0,0),(0,0),(2,0),(49,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1258 686 1251 686 (0,0) [(0,0),(177,98),(0,0),(1,0)] (2,0) [(0,0),(88,49),(8,0),(2,0),(0,1),(0,0),(0,0),(32,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 686 634 hn h
      (advance 634 686 (fun _ => cert 634 0 3 0 (1,0) [(210,0)] (0,0) [(44660,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 1320 686 1313 686 (1,0) [(0,0),(186,98),(0,0),(0,0)] (29,0) [(0,0),(92,49),(0,0),(0,0),(5,0),(1,0),(0,1),(1,0),(4,0)] (by decide +kernel) t))
  · exact useClass n 686 670 hn h
      (advance 670 686 (fun _ => cert 670 0 3 0 (1,0) [(222,0)] (0,0) [(49876,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 1356 686 1349 686 (0,0) [(0,0),(191,98),(0,0),(1,0)] (15,0) [(0,0),(95,49),(8,0),(2,0),(0,1),(0,0),(0,0),(0,0),(5,0)] (by decide +kernel) t))
  · exact useClass n 686 14 hn h
      (advance 14 686 (by omega)
      (advance 700 686 (fun _ => cert 700 0 9 0 (0,0) [(76,0),(0,0),(2,0)] (0,0) [(6048,0),(1,0),(0,0),(0,0),(0,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 1386 686 197 98 (5,0) [(6,0),(27,14)] (47,0) [(48,0),(1,1),(194,0),(0,0),(0,1)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block12 (n : ℕ) (hn : 71 ≤ n) (h : n % 686 ∈ ([28,280,336,574,630,56,84,112,322] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact useClass n 686 28 hn h
      (advance 28 686 (by omega)
      (advance 714 686 (fun _ => cert 714 0 13 0 (10,0) [(53,0),(0,0)] (0,0) [(3015,0),(0,0),(0,0),(4,0),(6,0)] (by decide +kernel) 0)
      (fun t _ => cert 1400 686 199 98 (1,0) [(6,0),(27,14),(1,0)] (6,0) [(48,0),(1,1),(38,0),(4,0),(0,1),(0,0),(4,0)] (by decide +kernel) t)))
  · exact useClass n 686 280 hn h
      (advance 280 686 (fun _ => cert 280 0 9 0 (7,0) [(30,0)] (6,0) [(966,0),(0,0),(8,0)] (by decide +kernel) 0)
      (fun t _ => cert 966 686 137 98 (1,0) [(6,0),(18,14),(0,0),(0,0)] (1,0) [(48,0),(0,1),(1,0),(0,0),(0,0),(4,0),(67,49),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 686 336 hn h
      (advance 336 686 (fun _ => cert 336 0 5 0 (3,0) [(66,0)] (2,0) [(4514,0),(0,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 1022 686 145 98 (0,0) [(6,0),(19,14),(0,0),(1,0)] (2,0) [(48,0),(0,1),(1,0),(8,0),(2,0),(2,0),(0,1),(4,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 686 574 hn h
      (advance 574 686 (fun _ => cert 574 0 27 0 (4,0) [(20,0),(2,0),(0,0)] (1,0) [(450,0),(0,0),(20,0),(0,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1260 686 179 98 (1,0) [(6,0),(24,14),(0,0),(0,0)] (5,0) [(48,0),(0,1),(0,0),(3,0),(0,0),(0,0),(0,0),(0,0),(88,49)] (by decide +kernel) t))
  · exact useClass n 686 630 hn h
      (advance 630 686 (fun _ => cert 630 0 19 0 (1,0) [(32,0),(5,0)] (2,0) [(1098,0),(1,0),(3,0),(6,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1316 686 187 98 (0,0) [(6,0),(25,14),(0,0),(1,0)] (10,0) [(48,0),(0,1),(0,0),(8,0),(2,0),(5,0),(0,1),(0,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 686 56 hn h
      (advance 56 686 (by omega)
      (advance 742 686 (fun _ => cert 742 0 3 0 (1,0) [(246,0)] (0,0) [(61172,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 1428 686 205 98 (0,0) [(5,0),(0,0),(27,14),(2,0)] (10,0) [(47,0),(0,0),(0,1),(9,0),(2,0),(4,0),(0,0),(0,1),(3,0)] (by decide +kernel) t)))
  · exact useClass n 686 84 hn h
      (advance 84 686 (fun _ => cert 84 0 41 0 (0,0) [(1,0),(19,0)] (2,0) [(3,0),(4,0),(14,0),(0,0),(3,0)] (by decide +kernel) 0)
      (advance 770 686 (fun _ => cert 770 0 13 0 (1,0) [(58,0),(3,0)] (0,0) [(3507,0),(2,0),(0,0),(0,0),(10,0)] (by decide +kernel) 0)
      (fun t _ => cert 1456 686 209 98 (4,0) [(5,0),(0,0),(27,14),(0,0)] (46,0) [(47,0),(0,0),(0,1),(6,0),(2,0),(0,0),(5,0),(0,1),(0,0)] (by decide +kernel) t)))
  · exact useClass n 686 112 hn h
      (advance 112 686 (fun _ => cert 112 0 3 0 (1,0) [(36,0)] (0,0) [(1392,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 798 686 (fun _ => cert 798 0 65 0 (1,0) [(11,0),(2,0),(0,0),(0,0),(0,0),(0,0)] (1,0) [(149,0),(0,0),(1,0),(0,0),(0,0),(0,0),(0,0),(3,0),(1,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1484 686 213 98 (1,0) [(5,0),(0,0),(28,14),(1,0)] (4,0) [(47,0),(0,0),(0,1),(4,0),(0,0),(0,0),(1,0),(104,49),(0,0)] (by decide +kernel) t)))
  · exact useClass n 686 322 hn h
      (advance 322 686 (fun _ => cert 322 0 17 0 (14,0) [(17,0),(0,0)] (2,0) [(357,0),(0,0),(2,0),(2,0),(4,0)] (by decide +kernel) 0)
      (advance 1008 686 (fun _ => cert 1008 0 23 0 (1,0) [(42,0),(0,0),(3,0),(0,0)] (0,0) [(1919,0),(0,0),(1,0),(0,0),(0,0),(0,0),(4,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1694 686 243 98 (0,0) [(5,0),(0,0),(32,14),(0,0),(1,0)] (1,0) [(47,0),(0,0),(0,1),(1,0),(14,0),(0,0),(4,0),(1,1),(2,0),(2,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block13 (n : ℕ) (hn : 71 ≤ n) (h : n % 800 ∈ ([74,234,394,146,506] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · exact useClass n 800 74 hn h
      (advance 74 800 (fun _ => cert 74 0 21 0 (8,0) [(2,0),(0,0),(0,0)] (0,0) [(11,0),(1,0),(1,0),(0,0),(0,0),(10,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 874 800 87 80 (1,0) [(9,0),(20,20),(0,0)] (6,0) [(99,0),(0,1),(10,0),(0,0),(2,0),(3,0),(3,4)] (by decide +kernel) t))
  · exact useClass n 800 234 hn h
      (advance 234 800 (fun _ => cert 234 0 19 0 (4,0) [(11,0),(2,0)] (10,0) [(150,0),(0,0),(1,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1034 800 103 80 (1,0) [(9,0),(24,20),(0,0)] (6,0) [(99,0),(0,1),(2,0),(0,0),(0,0),(27,0),(4,4)] (by decide +kernel) t))
  · exact useClass n 800 394 hn h
      (advance 394 800 (fun _ => cert 394 0 13 0 (2,0) [(29,0),(2,0)] (16,0) [(917,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1194 800 119 80 (1,0) [(9,0),(28,20),(0,0)] (6,0) [(99,0),(0,1),(1,0),(15,0),(4,0),(0,0),(4,4)] (by decide +kernel) t))
  · exact useClass n 800 146 hn h
      (advance 146 800 (fun _ => cert 146 0 23 0 (5,0) [(5,0),(1,0),(0,0)] (4,0) [(39,0),(2,0),(1,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (advance 946 800 (fun _ => cert 946 0 25 0 (2,0) [(36,0),(0,0),(4,0)] (1,0) [(1430,0),(0,0),(5,0),(1,0),(2,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 1746 800 175 80 (1,0) [(8,0),(0,0),(41,20),(0,0)] (1,0) [(98,0),(0,0),(0,1),(4,0),(2,0),(0,0),(3,0),(33,16),(0,0)] (by decide +kernel) t)))
  · exact useClass n 800 506 hn h
      (advance 506 800 (fun _ => cert 506 0 45 0 (9,0) [(10,0),(3,0)] (124,0) [(125,0),(1,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 1306 800 (fun _ => cert 1306 0 43 0 (3,0) [(29,0),(1,0),(0,0),(1,0)] (0,0) [(921,0),(1,0),(5,0),(1,0),(3,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 2106 800 211 80 (1,0) [(8,0),(0,0),(50,20),(0,0)] (672,256) [(98,0),(0,0),(0,1),(0,0),(0,0),(0,0),(2,0),(0,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block14 (n : ℕ) (hn : 71 ≤ n) (h : n % 864 ∈ ([34,82,226,370,562,274,410,530,730,42] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 864 34 hn h
      (advance 34 864 (by omega)
      (fun t _ => cert 898 864 443 432 (9,0) [(1,0),(35,36),(0,0)] (0,0) [(3,0),(8,9),(4,0),(0,0),(64,64),(3,0),(5,0)] (by decide +kernel) t))
  · exact useClass n 864 82 hn h
      (advance 82 864 (fun _ => cert 82 0 53 0 (2,0) [(0,0),(0,0),(0,0),(3,0),(0,0)] (0,0) [(1,0),(1,0),(0,0),(0,0),(4,0),(0,0),(2,0),(0,0),(0,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 946 864 467 432 (9,0) [(1,0),(37,36),(0,0)] (0,0) [(3,0),(8,9),(0,0),(1,0),(277,256),(4,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 864 226 hn h
      (fun t _ => cert 226 864 107 432 (9,0) [(1,0),(7,36),(0,0)] (2,0) [(3,0),(1,9),(4,0),(0,0),(14,64),(1,0),(5,0)] (by decide +kernel) t)
  · exact useClass n 864 370 hn h
      (fun t _ => cert 370 864 179 432 (9,0) [(1,0),(13,36),(0,0)] (11,0) [(3,0),(2,9),(0,0),(1,0),(106,256),(0,0),(0,0)] (by decide +kernel) t)
  · exact useClass n 864 562 hn h
      (fun t _ => cert 562 864 275 432 (9,0) [(1,0),(21,36),(0,0)] (3,0) [(3,0),(4,9),(0,0),(1,0),(163,256),(1,0),(1,0)] (by decide +kernel) t)
  · exact useClass n 864 274 hn h
      (advance 274 864 (fun _ => cert 274 0 3 0 (1,0) [(90,0)] (0,0) [(8340,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 1138 864 575 432 (9,0) [(0,0),(0,0),(45,36),(0,0)] (1,0) [(2,0),(0,0),(10,9),(22,0),(0,0),(3,4),(1,0),(0,0),(22,0)] (by decide +kernel) t))
  · exact useClass n 864 410 hn h
      (fun t _ => cert 410 864 211 432 (0,0) [(0,0),(0,0),(15,36),(0,0),(0,0),(1,0)] (14,0) [(2,0),(0,0),(2,9),(1,0),(4,0),(0,0),(0,0),(0,4),(1,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) t)
  · exact useClass n 864 530 hn h
      (fun t _ => cert 530 864 271 432 (0,0) [(0,0),(0,0),(20,36),(0,0),(0,0),(1,0)] (0,0) [(2,0),(0,0),(3,9),(0,0),(1,0),(1,0),(2,0),(1,4),(4,0),(2,0),(0,0),(1,0),(0,0)] (by decide +kernel) t)
  · exact useClass n 864 730 hn h
      (fun t _ => cert 730 864 371 432 (9,0) [(0,0),(0,0),(28,36),(0,0)] (41,0) [(2,0),(0,0),(5,9),(0,0),(2,0),(0,0),(3,0),(2,4),(4,0)] (by decide +kernel) t)
  · exact useClass n 864 42 hn h
      (advance 42 864 (by omega)
      (fun t _ => cert 906 864 149 144 (0,0) [(5,0),(11,12),(1,0),(1,0)] (0,0) [(35,0),(0,1),(34,0),(0,0),(14,16),(0,0),(1,0),(2,0),(0,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block15 (n : ℕ) (hn : 71 ≤ n) (h : n % 864 ∈ ([162,594] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact useClass n 864 162 hn h
      (advance 162 864 (fun _ => cert 162 0 13 0 (4,0) [(11,0),(1,0)] (0,0) [(154,0),(2,0),(1,0),(3,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 1026 864 169 144 (10,0) [(5,0),(13,12)] (4,0) [(35,0),(0,1),(4,0),(0,0),(678,576)] (by decide +kernel) t))
  · exact useClass n 864 594 hn h
      (advance 594 864 (fun _ => cert 594 0 7 0 (4,0) [(83,0),(0,0)] (1,0) [(7199,0),(0,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 1458 864 (fun _ => cert 1458 0 17 0 (2,0) [(84,0),(0,0),(2,0)] (0,0) [(7354,0),(0,0),(0,0),(1,0),(1,0),(3,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 2322 864 389 144 (0,0) [(4,0),(0,0),(30,12),(1,0),(1,0)] (1,0) [(34,0),(0,0),(0,1),(0,0),(1,0),(1,0),(2,0),(95,36),(0,0),(1,0),(1,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block16 (n : ℕ) (hn : 71 ≤ n) (h : n % 1568 ∈ ([74,346,794,1242,1466] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · exact useClass n 1568 74 hn h
      (advance 74 1568 (fun _ => cert 74 0 21 0 (8,0) [(2,0),(0,0),(0,0)] (0,0) [(11,0),(1,0),(1,0),(0,0),(0,0),(10,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 1642 1568 117 112 (2,0) [(13,0),(28,28)] (6,0) [(195,0),(0,1),(22,0),(16,0),(3,4)] (by decide +kernel) t))
  · exact useClass n 1568 346 hn h
      (advance 346 1568 (fun _ => cert 346 0 3 0 (1,0) [(114,0)] (0,0) [(13300,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 1914 1568 (fun _ => cert 1914 0 35 0 (0,0) [(53,0),(0,0),(1,0),(4,0)] (2,0) [(2989,0),(0,0),(0,0),(7,0),(0,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 3482 1568 249 112 (2,0) [(12,0),(0,0),(60,28)] (566,256) [(194,0),(0,0),(0,1),(3,0),(1,0),(3,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 1568 794 hn h
      (advance 794 1568 (fun _ => cert 794 0 11 0 (0,0) [(71,0),(4,0)] (6,0) [(5209,0),(3,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 2362 1568 (fun _ => cert 2362 0 3 0 (1,0) [(786,0)] (0,0) [(619892,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 3930 1568 281 112 (2,0) [(12,0),(0,0),(68,28)] (639,256) [(194,0),(0,0),(0,1),(0,0),(0,0),(22,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 1568 1242 hn h
      (advance 1242 1568 (fun _ => cert 1242 0 5 0 (0,0) [(247,0),(1,0)] (0,0) [(61701,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (advance 2810 1568 (fun _ => cert 2810 0 9 0 (0,0) [(311,0),(3,0)] (9,0) [(97481,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 4378 1568 313 112 (2,0) [(12,0),(0,0),(76,28)] (713,256) [(194,0),(0,0),(0,1),(0,0),(2,0),(0,0),(8,0)] (by decide +kernel) t)))
  · exact useClass n 1568 1466 hn h
      (advance 1466 1568 (fun _ => cert 1466 0 9 0 (6,0) [(161,0),(0,0)] (2,0) [(26531,0),(0,0),(2,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 3034 1568 (fun _ => cert 3034 0 9 0 (7,0) [(336,0)] (6,0) [(113642,0),(0,0),(8,0)] (by decide +kernel) 0)
      (fun t _ => cert 4602 1568 329 112 (2,0) [(12,0),(0,0),(80,28)] (749,256) [(194,0),(0,0),(0,1),(0,0),(14,0),(1,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block17 (n : ℕ) (hn : 71 ≤ n) (h : n % 2048 ∈ ([10,26,274,322,354,610,650,674,762,770] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 2048 10 hn h
      (advance 10 2048 (by omega)
      (advance 2058 2048 (fun _ => cert 2058 0 59 0 (1,0) [(33,0),(0,0),(6,0),(1,0)] (0,0) [(1215,0),(0,0),(1,0),(1,0),(2,0),(1,0),(1,0),(0,0),(7,0)] (by decide +kernel) 0)
      (fun t _ => cert 4106 2048 2045 1024 (1,0) [(1,0),(126,64),(0,0),(3,0)] (7,0) [(3,0),(30,16),(0,0),(7,0),(5,0),(0,0),(0,1),(6,0),(15,0)] (by decide +kernel) t)))
  · exact useClass n 2048 26 hn h
      (advance 26 2048 (by omega)
      (advance 2074 2048 (fun _ => cert 2074 0 3 0 (1,0) [(690,0)] (0,0) [(477940,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 4122 2048 2053 1024 (3,0) [(1,0),(127,64),(2,0)] (22,0) [(3,0),(31,16),(62,0),(0,0),(0,1),(39,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 2048 274 hn h
      (advance 274 2048 (fun _ => cert 274 0 3 0 (1,0) [(90,0)] (0,0) [(8340,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 2322 2048 1169 1024 (14,0) [(0,0),(0,0),(71,64)] (91,0) [(2,0),(0,0),(16,16),(2,0),(20,0),(0,1),(10,0)] (by decide +kernel) t))
  · exact useClass n 2048 322 hn h
      (advance 322 2048 (fun _ => cert 322 0 17 0 (14,0) [(17,0),(0,0)] (2,0) [(357,0),(0,0),(2,0),(2,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 2370 2048 1177 1024 (0,0) [(1,0),(72,64),(0,0),(0,0),(2,0)] (0,0) [(3,0),(17,16),(2,0),(20,0),(0,1),(8,0),(1,0),(0,0),(0,0),(5,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 2048 354 hn h
      (advance 354 2048 (fun _ => cert 354 0 5 0 (2,0) [(69,0),(0,0)] (0,0) [(5011,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 2402 2048 (fun _ => cert 2402 0 9 0 (6,0) [(265,0),(0,0)] (0,0) [(71228,0),(0,0),(1,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 4450 2048 2233 1024 (0,0) [(0,0),(0,0),(137,64),(0,0),(0,0),(2,0)] (1,0) [(2,0),(0,0),(32,16),(0,0),(19,0),(1,0),(0,0),(0,1),(0,0),(0,0),(49,0),(0,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 2048 610 hn h
      (advance 610 2048 (fun _ => cert 610 0 7 0 (5,0) [(86,0)] (4,0) [(7592,0),(0,0),(6,0)] (by decide +kernel) 0)
      (advance 2658 2048 (fun _ => cert 2658 0 35 0 (0,0) [(74,0),(0,0),(15,0)] (1,0) [(5766,0),(2,0),(5,0),(0,0),(1,0),(1,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 4706 2048 2345 1024 (0,0) [(1,0),(145,64),(0,0),(0,0),(2,0)] (1,0) [(3,0),(35,16),(0,0),(0,0),(1,0),(0,0),(1,0),(2,0),(0,1),(0,0),(339,0)] (by decide +kernel) t)))
  · exact useClass n 2048 650 hn h
      (advance 650 2048 (fun _ => cert 650 0 73 0 (1,0) [(7,0),(0,0),(8,0),(1,0)] (0,0) [(78,0),(2,0),(0,0),(0,0),(6,0),(1,0),(2,0),(0,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 2698 2048 1357 1024 (1,0) [(0,0),(0,0),(82,64),(0,0),(3,0)] (42,0) [(2,0),(0,0),(19,16),(2,0),(0,0),(2,0),(3,0),(0,1),(10,0),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 2048 674 hn h
      (advance 674 2048 (fun _ => cert 674 0 23 0 (0,0) [(28,0),(2,0),(2,0)] (0,0) [(857,0),(0,0),(1,0),(0,0),(10,0),(2,0),(0,0)] (by decide +kernel) 0)
      (advance 2722 2048 (fun _ => cert 2722 0 3 0 (1,0) [(906,0)] (0,0) [(823252,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 4770 2048 2377 1024 (0,0) [(1,0),(147,64),(0,0),(0,0),(2,0)] (17,0) [(3,0),(36,16),(11,0),(0,0),(2,0),(0,0),(0,1),(0,0),(0,0),(7,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 2048 762 hn h
      (advance 762 2048 (fun _ => cert 762 0 19 0 (0,0) [(39,0),(8,0)] (2,0) [(1607,0),(1,0),(2,0),(4,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 2810 2048 1413 1024 (3,0) [(0,0),(0,0),(86,64),(2,0)] (66,0) [(2,0),(0,0),(20,16),(6,0),(8,0),(0,1),(2,0),(0,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 2048 770 hn h
      (advance 770 2048 (fun _ => cert 770 0 13 0 (1,0) [(58,0),(3,0)] (0,0) [(3507,0),(2,0),(0,0),(0,0),(10,0)] (by decide +kernel) 0)
      (advance 2818 2048 (fun _ => cert 2818 0 35 0 (15,0) [(79,0),(0,0),(0,0)] (2,0) [(6481,0),(0,0),(0,0),(3,0),(1,0),(10,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 4866 2048 2441 1024 (0,0) [(0,0),(0,0),(150,64),(0,0),(0,0),(2,0)] (5,0) [(2,0),(0,0),(36,16),(3,0),(0,0),(10,0),(0,0),(0,1),(1,0),(4,0),(1,0),(3,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block18 (n : ℕ) (hn : 71 ≤ n) (h : n % 2048 ∈ ([890,962,1090,1122,1186,1194,1218,1322,1514,1538] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 2048 890 hn h
      (advance 890 2048 (fun _ => cert 890 0 63 0 (5,0) [(13,0),(6,0),(0,0)] (0,0) [(198,0),(0,0),(0,0),(1,0),(0,0),(79,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 2938 2048 1477 1024 (3,0) [(0,0),(0,0),(90,64),(2,0)] (10,0) [(2,0),(0,0),(21,16),(6,0),(8,0),(0,1),(2,0),(24,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 2048 962 hn h
      (advance 962 2048 (fun _ => cert 962 0 11 0 (3,0) [(86,0),(1,0)] (1,0) [(7647,0),(2,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 3010 2048 1513 1024 (0,0) [(0,0),(0,0),(92,64),(0,0),(0,0),(2,0)] (0,0) [(2,0),(0,0),(21,16),(0,0),(1,0),(1,0),(0,0),(1,0),(1,0),(0,1),(18,0),(2,0),(7,0)] (by decide +kernel) t))
  · exact useClass n 2048 1090 hn h
      (advance 1090 2048 (fun _ => cert 1090 0 9 0 (7,0) [(120,0)] (6,0) [(14666,0),(0,0),(8,0)] (by decide +kernel) 0)
      (fun t _ => cert 3138 2048 1577 1024 (0,0) [(0,0),(0,0),(96,64),(0,0),(0,0),(2,0)] (27,0) [(2,0),(0,0),(22,16),(0,0),(1,0),(1,0),(0,0),(1,0),(1,0),(0,1),(7,0),(0,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 2048 1122 hn h
      (advance 1122 2048 (fun _ => cert 1122 0 53 0 (6,0) [(20,0),(4,0),(0,0)] (0,0) [(447,0),(5,0),(3,0),(0,0),(0,0),(0,0),(14,0)] (by decide +kernel) 0)
      (fun t _ => cert 3170 2048 1577 1024 (0,0) [(1,0),(97,64),(0,0),(0,0),(2,0)] (10,0) [(3,0),(23,16),(0,0),(0,0),(1,0),(0,0),(1,0),(2,0),(0,1),(3,0),(20,0)] (by decide +kernel) t))
  · exact useClass n 2048 1186 hn h
      (advance 1186 2048 (fun _ => cert 1186 0 5 0 (3,0) [(236,0)] (2,0) [(56262,0),(0,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 3234 2048 1625 1024 (0,0) [(0,0),(0,0),(99,64),(0,0),(0,0),(2,0)] (0,0) [(2,0),(0,0),(23,16),(1,0),(3,0),(0,0),(4,0),(0,1),(1,0),(1,0),(2,0),(4,0),(4,0)] (by decide +kernel) t))
  · exact useClass n 2048 1194 hn h
      (advance 1194 2048 (fun _ => cert 1194 0 7 0 (1,0) [(169,0),(0,0),(0,0)] (0,0) [(29093,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 3242 2048 1629 1024 (1,0) [(0,0),(0,0),(99,64),(0,0),(3,0)] (24,0) [(2,0),(0,0),(23,16),(0,0),(0,0),(14,0),(1,0),(0,1),(8,0),(0,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 2048 1218 hn h
      (advance 1218 2048 (fun _ => cert 1218 0 71 0 (3,0) [(16,0),(5,0),(1,0)] (0,0) [(293,0),(2,0),(1,0),(2,0),(28,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 3266 2048 1625 1024 (0,0) [(1,0),(100,64),(0,0),(0,0),(2,0)] (0,0) [(3,0),(24,16),(2,0),(20,0),(0,1),(0,0),(0,0),(4,0),(4,0),(2,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 2048 1322 hn h
      (advance 1322 2048 (fun _ => cert 1322 0 15 0 (0,0) [(87,0),(6,0)] (1,0) [(7766,0),(1,0),(14,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 3370 2048 1693 1024 (1,0) [(0,0),(0,0),(103,64),(0,0),(3,0)] (7,0) [(2,0),(0,0),(24,16),(0,0),(0,0),(14,0),(1,0),(0,1),(5,0),(15,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 2048 1514 hn h
      (advance 1514 2048 (fun _ => cert 1514 0 9 0 (0,0) [(167,0),(3,0)] (9,0) [(28297,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 3562 2048 (fun _ => cert 3562 0 7 0 (4,0) [(507,0),(0,0)] (0,0) [(258934,0),(0,0),(0,0),(1,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 5610 2048 2813 1024 (1,0) [(0,0),(0,0),(173,64),(0,0),(3,0)] (3,0) [(2,0),(0,0),(42,16),(62,0),(0,0),(0,1),(0,0),(2,0),(5,0),(0,0),(5,0)] (by decide +kernel) t)))
  · exact useClass n 2048 1538 hn h
      (advance 1538 2048 (fun _ => cert 1538 0 17 0 (6,0) [(89,0),(1,0)] (3,0) [(8183,0),(0,0),(11,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 3586 2048 1785 1024 (0,0) [(1,0),(110,64),(0,0),(0,0),(2,0)] (202,0) [(3,0),(26,16),(0,0),(3,0),(0,0),(3,0),(0,0),(0,0),(0,1),(3,0),(0,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block19 (n : ℕ) (hn : 71 ≤ n) (h : n % 2048 ∈ ([1730,1802] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact useClass n 2048 1730 hn h
      (advance 1730 2048 (fun _ => cert 1730 0 21 0 (0,0) [(81,0),(1,0),(0,0),(0,0),(0,0)] (0,0) [(6785,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 3778 2048 1881 1024 (0,0) [(1,0),(116,64),(0,0),(0,0),(2,0)] (4,0) [(3,0),(28,16),(2,0),(20,0),(0,1),(0,0),(2,0),(0,0),(4,0),(0,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 2048 1802 hn h
      (advance 1802 2048 (fun _ => cert 1802 0 25 0 (0,0) [(71,0),(11,0)] (30,0) [(5194,0),(0,0),(0,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 3850 2048 1917 1024 (1,0) [(1,0),(118,64),(0,0),(3,0)] (2,0) [(3,0),(28,16),(0,0),(7,0),(5,0),(0,0),(0,1),(59,0),(3,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block20 (n : ℕ) (hn : 71 ≤ n) (h : n % 2304 ∈ ([26,1130,1850,562,754,826,2266] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · exact useClass n 2304 26 hn h
      (advance 26 2304 (by omega)
      (advance 2330 2304 (fun _ => cert 2330 0 29 0 (7,0) [(79,0),(1,0),(0,0)] (0,0) [(6454,0),(2,0),(1,0),(2,0),(3,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 4634 2304 771 384 (0,0) [(5,0),(95,48),(1,0),(0,0)] (6,0) [(35,0),(7,4),(40,0),(6,0),(0,1),(0,0),(5,0),(0,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 2304 1130 hn h
      (advance 1130 2304 (fun _ => cert 1130 0 19 0 (7,0) [(58,0),(1,0)] (6,0) [(3536,0),(7,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 3434 2304 571 384 (0,0) [(5,0),(70,48),(1,0),(0,0)] (16,0) [(35,0),(4,4),(0,0),(14,0),(0,0),(15,0),(0,1),(1,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 2304 1850 hn h
      (advance 1850 2304 (fun _ => cert 1850 0 13 0 (2,0) [(141,0),(2,0)] (1,0) [(20250,0),(1,0),(10,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 4154 2304 691 384 (0,0) [(5,0),(85,48),(1,0),(0,0)] (0,0) [(35,0),(6,4),(4,0),(3,0),(3,0),(2,0),(0,1),(1,0),(30,0)] (by decide +kernel) t))
  · exact useClass n 2304 562 hn h
      (advance 562 2304 (fun _ => cert 562 0 3 0 (1,0) [(186,0)] (0,0) [(35092,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 2866 2304 479 384 (5,0) [(4,0),(0,0),(57,48),(0,0)] (1,0) [(34,0),(0,0),(2,4),(0,0),(286,0),(0,1),(3,0),(6,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 2304 754 hn h
      (advance 754 2304 (fun _ => cert 754 0 5 0 (2,0) [(149,0),(0,0)] (0,0) [(22739,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 3058 2304 (fun _ => cert 3058 0 13 0 (1,0) [(234,0),(3,0)] (0,0) [(55332,0),(0,0),(0,0),(15,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 5362 2304 895 384 (5,0) [(4,0),(0,0),(109,48),(0,0)] (125,0) [(34,0),(0,0),(7,4),(2,0),(30,0),(0,0),(1,0),(0,1),(0,0)] (by decide +kernel) t)))
  · exact useClass n 2304 826 hn h
      (advance 826 2304 (fun _ => cert 826 0 27 0 (3,0) [(29,0),(0,0),(0,0),(1,0)] (0,0) [(934,0),(0,0),(8,0),(0,0),(1,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (advance 3130 2304 (fun _ => cert 3130 0 9 0 (0,0) [(346,0),(0,0),(2,0)] (0,0) [(120948,0),(1,0),(0,0),(0,0),(0,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 5434 2304 907 384 (0,0) [(4,0),(0,0),(111,48),(1,0),(0,0)] (23,0) [(34,0),(0,0),(7,4),(1,0),(4,0),(24,0),(0,0),(0,1),(1,0),(0,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 2304 2266 hn h
      (advance 2266 2304 (fun _ => cert 2266 0 13 0 (2,0) [(173,0),(2,0)] (2,0) [(30382,0),(4,0),(0,0),(3,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 4570 2304 763 384 (0,0) [(4,0),(0,0),(93,48),(1,0),(0,0)] (4,0) [(34,0),(0,0),(5,4),(0,0),(20,0),(5,0),(1,0),(0,1),(0,0),(0,0),(9,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block21 (n : ℕ) (hn : 71 ≤ n) (h : n % 2592 ∈ ([202,1562,1850] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact useClass n 2592 202 hn h
      (advance 202 2592 (fun _ => cert 202 0 3 0 (1,0) [(66,0)] (0,0) [(4532,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 2794 2592 155 144 (1,0) [(17,0),(37,36),(0,0)] (6,0) [(323,0),(0,1),(12,0),(3,0),(1,0),(4,0),(3,4)] (by decide +kernel) t))
  · exact useClass n 2592 1562 hn h
      (advance 1562 2592 (fun _ => cert 1562 0 13 0 (0,0) [(119,0),(5,0)] (0,0) [(14435,0),(0,0),(16,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 4154 2592 (fun _ => cert 4154 0 5 0 (2,0) [(829,0),(0,0)] (0,0) [(690227,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 6746 2592 375 144 (1,0) [(16,0),(0,0),(91,36),(0,0)] (664,256) [(322,0),(0,0),(0,1),(0,0),(0,0),(0,0),(0,0),(6,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 2592 1850 hn h
      (advance 1850 2592 (fun _ => cert 1850 0 13 0 (2,0) [(141,0),(2,0)] (1,0) [(20250,0),(1,0),(10,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 4442 2592 (fun _ => cert 4442 0 5 0 (0,0) [(887,0),(1,0)] (0,0) [(789253,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 7034 2592 391 144 (1,0) [(16,0),(0,0),(95,36),(0,0)] (692,256) [(322,0),(0,0),(0,1),(0,0),(1,0),(0,0),(0,0),(9,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block22 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([82,202,338,530,730,754,786,850,1010,1298] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 82 hn h
      (advance 82 16384 (fun _ => cert 82 0 53 0 (2,0) [(0,0),(0,0),(0,0),(3,0),(0,0)] (0,0) [(1,0),(1,0),(0,0),(0,0),(4,0),(0,0),(2,0),(0,0),(0,0),(0,0),(1,0)] (by decide +kernel) 0)
      (advance 16466 16384 (fun _ => cert 16466 0 11 0 (8,0) [(1495,0),(0,0)] (3,0) [(2240735,0),(0,0),(3,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 32850 16384 16409 8192 (1,0) [(1,0),(511,256),(0,0),(2,0),(0,0),(0,0)] (2,0) [(3,0),(127,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(6,0),(0,0),(4,0),(6,0),(4,0)] (by decide +kernel) t)))
  · exact useClass n 16384 202 hn h
      (advance 202 16384 (fun _ => cert 202 0 3 0 (1,0) [(66,0)] (0,0) [(4532,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 16586 16384 (fun _ => cert 16586 0 5 0 (3,0) [(3316,0)] (2,0) [(11003814,0),(0,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 32970 16384 16501 8192 (8,0) [(0,0),(0,0),(513,256),(0,0),(0,0),(0,0)] (1,0) [(2,0),(0,0),(126,64),(0,0),(40,0),(0,0),(1,0),(0,1),(0,0),(1,0),(9,0),(19,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 16384 338 hn h
      (advance 338 16384 (fun _ => cert 338 0 9 0 (2,0) [(36,0),(0,0),(0,0)] (0,0) [(1409,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 16722 16384 (fun _ => cert 16722 0 11 0 (0,0) [(1519,0),(4,0)] (2,0) [(2310951,0),(0,0),(2,0),(4,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 33106 16384 16537 8192 (1,0) [(1,0),(515,256),(0,0),(2,0),(0,0),(0,0)] (2,0) [(3,0),(128,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(8,0),(2,0),(0,0),(20,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 16384 530 hn h
      (advance 530 16384 (fun _ => cert 530 0 31 0 (1,0) [(16,0),(9,0)] (1,0) [(291,0),(2,0),(1,0),(0,0),(30,0)] (by decide +kernel) 0)
      (advance 16914 16384 (fun _ => cert 16914 0 7 0 (0,0) [(2415,0),(2,0)] (0,0) [(5838435,0),(0,0),(0,0),(0,0),(6,0)] (by decide +kernel) 0)
      (fun t _ => cert 33298 16384 16633 8192 (1,0) [(1,0),(518,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(3,0),(128,64),(0,0),(6,0),(0,0),(0,0),(5,0),(0,0),(0,1),(5,0),(10,0),(39,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 730 hn h
      (advance 730 16384 (fun _ => cert 730 0 21 0 (3,0) [(33,0),(0,0),(2,0)] (2,0) [(1207,0),(1,0),(0,0),(0,0),(2,0),(1,0),(1,0)] (by decide +kernel) 0)
      (advance 17114 16384 (fun _ => cert 17114 0 15 0 (12,0) [(1139,0),(0,0)] (5,0) [(1301727,0),(0,0),(5,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 33498 16384 16765 8192 (0,0) [(0,0),(0,0),(521,256),(0,0),(8,0),(0,0)] (3,0) [(2,0),(0,0),(129,64),(24,0),(0,0),(0,0),(1,0),(0,1),(0,0),(0,0),(0,0),(4,0),(95,0)] (by decide +kernel) t)))
  · exact useClass n 16384 754 hn h
      (advance 754 16384 (fun _ => cert 754 0 5 0 (2,0) [(149,0),(0,0)] (0,0) [(22739,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 17138 16384 (fun _ => cert 17138 0 13 0 (2,0) [(1317,0),(2,0)] (2,0) [(1737934,0),(4,0),(0,0),(3,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 33522 16384 16777 8192 (2,0) [(0,0),(0,0),(522,256),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(129,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(12,0),(3,0),(19,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 16384 786 hn h
      (advance 786 16384 (fun _ => cert 786 0 5 0 (3,0) [(156,0)] (2,0) [(24710,0),(0,0),(4,0)] (by decide +kernel) 0)
      (advance 17170 16384 (fun _ => cert 17170 0 39 0 (7,0) [(439,0),(2,0),(0,0)] (9,0) [(193824,0),(0,0),(1,0),(1,0),(1,0),(2,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 33554 16384 16793 8192 (1,0) [(0,0),(0,0),(522,256),(0,0),(2,0),(0,0),(0,0)] (37,0) [(2,0),(0,0),(129,64),(2,0),(0,0),(6,0),(3,0),(0,1),(0,0),(3,0),(4,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 850 hn h
      (advance 850 16384 (fun _ => cert 850 0 3 0 (1,0) [(282,0)] (0,0) [(80276,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 17234 16384 (fun _ => cert 17234 0 15 0 (12,0) [(1147,0),(0,0)] (2,0) [(1320046,0),(0,0),(3,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 33618 16384 16793 8192 (1,0) [(1,0),(523,256),(0,0),(2,0),(0,0),(0,0)] (3,0) [(3,0),(130,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(13,0),(10,0),(0,0),(0,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 16384 1010 hn h
      (advance 1010 16384 (fun _ => cert 1010 0 23 0 (0,0) [(42,0),(0,0),(9,0)] (2,0) [(1927,0),(1,0),(0,0),(3,0),(1,0),(0,0),(1,0)] (by decide +kernel) 0)
      (advance 17394 16384 (fun _ => cert 17394 0 41 0 (8,0) [(423,0),(3,0)] (0,0) [(179981,0),(0,0),(6,0),(0,0),(91,0)] (by decide +kernel) 0)
      (fun t _ => cert 33778 16384 16905 8192 (2,0) [(0,0),(0,0),(526,256),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(130,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(16,0),(2,0),(15,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 16384 1298 hn h
      (advance 1298 16384 (fun _ => cert 1298 0 21 0 (2,0) [(60,0),(0,0),(3,0)] (0,0) [(3819,0),(1,0),(1,0),(0,0),(0,0),(10,0),(0,0)] (by decide +kernel) 0)
      (advance 17682 16384 (fun _ => cert 17682 0 11 0 (3,0) [(1606,0),(1,0)] (2,0) [(2583909,0),(7,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 34066 16384 17049 8192 (1,0) [(0,0),(0,0),(530,256),(0,0),(2,0),(0,0),(0,0)] (15,0) [(2,0),(0,0),(131,64),(2,0),(0,0),(6,0),(3,0),(0,1),(0,0),(4,0),(4,0),(0,0),(2,0),(1,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block23 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([1362,1522,1618,1794,2010,2266,2386,2498,2626,2754] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 1362 hn h
      (advance 1362 16384 (fun _ => cert 1362 0 19 0 (4,0) [(70,0),(0,0),(1,0)] (0,0) [(5137,0),(0,0),(0,0),(0,0),(1,0),(13,0),(0,0)] (by decide +kernel) 0)
      (advance 17746 16384 (fun _ => cert 17746 0 17 0 (0,0) [(1042,0),(0,0),(6,0)] (7,0) [(1089689,0),(1,0),(0,0),(1,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 34130 16384 17049 8192 (1,0) [(1,0),(531,256),(0,0),(2,0),(0,0),(0,0)] (4,0) [(3,0),(132,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(26,0),(0,0),(0,0),(4,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 16384 1522 hn h
      (advance 1522 16384 (fun _ => cert 1522 0 15 0 (5,0) [(100,0),(1,0)] (1,0) [(10294,0),(1,0),(14,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 17906 16384 (fun _ => cert 17906 0 39 0 (2,0) [(458,0),(6,0),(0,0)] (12,0) [(210797,0),(0,0),(1,0),(1,0),(2,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 34290 16384 17161 8192 (2,0) [(0,0),(0,0),(534,256),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(132,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(40,0),(0,0),(7,0),(9,0)] (by decide +kernel) t)))
  · exact useClass n 16384 1618 hn h
      (advance 1618 16384 (fun _ => cert 1618 0 13 0 (4,0) [(123,0),(1,0)] (1,0) [(15489,0),(0,0),(1,0),(12,0),(0,0)] (by decide +kernel) 0)
      (advance 18002 16384 (fun _ => cert 18002 0 29 0 (5,0) [(619,0),(0,0),(2,0)] (4,0) [(385340,0),(2,0),(0,0),(2,0),(1,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 34386 16384 17177 8192 (1,0) [(1,0),(535,256),(0,0),(2,0),(0,0),(0,0)] (4,0) [(3,0),(133,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(49,0),(0,0),(0,0),(9,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 1794 hn h
      (advance 1794 16384 (fun _ => cert 1794 0 47 0 (5,0) [(37,0),(4,0),(0,0)] (2,0) [(1455,0),(0,0),(26,0),(0,0),(1,0),(3,0),(0,0)] (by decide +kernel) 0)
      (advance 18178 16384 (fun _ => cert 18178 0 23 0 (5,0) [(789,0),(1,0),(0,0)] (0,0) [(624648,0),(0,0),(1,0),(4,0),(1,0),(0,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 34562 16384 17297 8192 (0,0) [(0,0),(0,0),(538,256),(0,0),(0,0),(6,0)] (7,0) [(2,0),(0,0),(133,64),(4,0),(7,0),(1,0),(0,0),(0,1),(1,0),(2,0),(7,0),(0,0),(12,0)] (by decide +kernel) t)))
  · exact useClass n 16384 2010 hn h
      (advance 2010 16384 (fun _ => cert 2010 0 53 0 (2,0) [(36,0),(0,0),(11,0)] (42,0) [(1437,0),(2,0),(0,0),(1,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 18394 16384 9181 8192 (0,0) [(1,0),(285,256),(0,0),(8,0),(0,0)] (45,0) [(3,0),(70,64),(0,0),(0,0),(0,0),(41,0),(0,1),(9,0),(4,0),(0,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 2266 hn h
      (advance 2266 16384 (fun _ => cert 2266 0 13 0 (2,0) [(173,0),(2,0)] (2,0) [(30382,0),(4,0),(0,0),(3,0),(0,0)] (by decide +kernel) 0)
      (advance 18650 16384 (fun _ => cert 18650 0 11 0 (3,0) [(1694,0),(1,0)] (2,0) [(2874565,0),(7,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 35034 16384 17533 8192 (0,0) [(0,0),(0,0),(545,256),(0,0),(8,0),(0,0)] (21,0) [(2,0),(0,0),(135,64),(24,0),(0,0),(0,0),(1,0),(0,1),(0,0),(1,0),(0,0),(5,0),(12,0)] (by decide +kernel) t)))
  · exact useClass n 16384 2386 hn h
      (advance 2386 16384 (fun _ => cert 2386 0 5 0 (3,0) [(476,0)] (2,0) [(227718,0),(0,0),(4,0)] (by decide +kernel) 0)
      (advance 18770 16384 (fun _ => cert 18770 0 101 0 (3,0) [(184,0),(0,0),(4,0),(2,0)] (0,0) [(34536,0),(9,0),(0,0),(0,0),(1,0),(4,0),(2,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 35154 16384 17593 8192 (1,0) [(0,0),(0,0),(547,256),(0,0),(2,0),(0,0),(0,0)] (6,0) [(2,0),(0,0),(135,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(0,0),(0,0),(7,0),(1,0),(1,0),(6,0)] (by decide +kernel) t)))
  · exact useClass n 16384 2498 hn h
      (advance 2498 16384 (fun _ => cert 2498 0 15 0 (5,0) [(165,0),(0,0),(0,0)] (0,0) [(27732,0),(1,0),(0,0),(4,0),(0,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 18882 16384 9425 8192 (0,0) [(1,0),(293,256),(0,0),(0,0),(6,0)] (1,0) [(3,0),(72,64),(0,0),(0,0),(2,0),(17,0),(0,1),(9,0),(2,0),(36,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 2626 hn h
      (advance 2626 16384 (fun _ => cert 2626 0 17 0 (6,0) [(153,0),(1,0)] (0,0) [(23860,0),(5,0),(5,0),(0,0),(1,0)] (by decide +kernel) 0)
      (advance 19010 16384 (fun _ => cert 19010 0 9 0 (0,0) [(2111,0),(3,0)] (9,0) [(4461481,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 35394 16384 17713 8192 (0,0) [(0,0),(0,0),(551,256),(0,0),(0,0),(6,0)] (2,0) [(2,0),(0,0),(136,64),(1,0),(3,0),(12,0),(0,0),(0,1),(3,0),(2,0),(6,0),(8,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 16384 2754 hn h
      (advance 2754 16384 (fun _ => cert 2754 0 5 0 (2,0) [(549,0),(0,0)] (0,0) [(303379,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 19138 16384 9553 8192 (0,0) [(1,0),(297,256),(0,0),(0,0),(6,0)] (46,0) [(3,0),(73,64),(0,0),(0,0),(2,0),(17,0),(0,1),(7,0),(0,0),(7,0),(1,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block24 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 2762 hn h
      (advance 2762 16384 (fun _ => cert 2762 0 7 0 (1,0) [(393,0),(0,0),(0,0)] (0,0) [(155685,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (advance 19146 16384 (fun _ => cert 19146 0 25 0 (2,0) [(764,0),(0,0),(4,0)] (0,0) [(586509,0),(0,0),(8,0),(0,0),(0,0),(1,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 35530 16384 17781 8192 (8,0) [(0,0),(0,0),(553,256),(0,0),(0,0),(0,0)] (2,0) [(2,0),(0,0),(136,64),(0,0),(40,0),(0,0),(1,0),(0,1),(0,0),(4,0),(96,0),(1,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 2778 hn h
      (advance 2778 16384 (fun _ => cert 2778 0 7 0 (4,0) [(395,0),(0,0)] (0,0) [(157494,0),(0,0),(0,0),(1,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 19162 16384 9565 8192 (0,0) [(1,0),(297,256),(0,0),(8,0),(0,0)] (8,0) [(3,0),(73,64),(0,0),(0,0),(0,0),(41,0),(0,1),(5,0),(0,0),(7,0),(12,0)] (by decide +kernel) t))
  · exact useClass n 16384 2898 hn h
      (advance 2898 16384 (fun _ => cert 2898 0 11 0 (3,0) [(262,0),(1,0)] (1,0) [(69407,0),(2,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 19282 16384 (fun _ => cert 19282 0 3 0 (1,0) [(6426,0)] (0,0) [(41310612,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 35666 16384 17849 8192 (1,0) [(0,0),(0,0),(555,256),(0,0),(2,0),(0,0),(0,0)] (4,0) [(2,0),(0,0),(137,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(1,0),(4,0),(0,0),(0,0),(16,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 16384 3146 hn h
      (advance 3146 16384 (fun _ => cert 3146 0 47 0 (0,0) [(65,0),(0,0),(13,0),(0,0)] (3,0) [(4479,0),(1,0),(3,0),(0,0),(0,0),(1,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 19530 16384 (fun _ => cert 19530 0 73 0 (2,0) [(266,0),(0,0),(0,0),(5,0),(0,0)] (0,0) [(71573,0),(0,0),(0,0),(1,0),(0,0),(10,0),(0,0),(0,0),(2,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 35914 16384 17973 8192 (8,0) [(0,0),(0,0),(559,256),(0,0),(0,0),(0,0)] (1,0) [(2,0),(0,0),(138,64),(1,0),(9,0),(4,0),(0,0),(0,1),(1,0),(0,0),(3,0),(57,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 16384 3154 hn h
      (advance 3154 16384 (fun _ => cert 3154 0 3 0 (1,0) [(1050,0)] (0,0) [(1105300,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 19538 16384 9753 8192 (1,0) [(1,0),(303,256),(0,0),(2,0),(0,0),(0,0)] (17,0) [(3,0),(75,64),(6,0),(0,0),(0,0),(7,0),(0,1),(12,0),(1,0),(3,0),(0,0),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 3346 hn h
      (advance 3346 16384 (fun _ => cert 3346 0 19 0 (0,0) [(175,0),(8,0)] (0,0) [(31012,0),(14,0),(0,0),(1,0),(2,0)] (by decide +kernel) 0)
      (advance 19730 16384 (fun _ => cert 19730 0 129 0 (1,0) [(151,0),(0,0),(16,0),(1,0)] (1,0) [(23391,0),(1,0),(0,0),(0,0),(21,0),(0,0),(4,0),(4,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 36114 16384 18041 8192 (1,0) [(1,0),(562,256),(0,0),(2,0),(0,0),(0,0)] (4,0) [(3,0),(139,64),(0,0),(6,0),(0,0),(0,0),(5,0),(0,0),(0,1),(1,0),(0,0),(39,0),(10,0)] (by decide +kernel) t)))
  · exact useClass n 16384 3466 hn h
      (advance 3466 16384 (fun _ => cert 3466 0 29 0 (12,0) [(118,0),(0,0),(0,0)] (11,0) [(14283,0),(1,0),(0,0),(1,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 19850 16384 (fun _ => cert 19850 0 49 0 (2,0) [(404,0),(8,0),(0,0)] (0,0) [(164106,0),(0,0),(0,0),(0,0),(33,0),(6,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 36234 16384 18101 8192 (8,0) [(1,0),(564,256),(0,0),(0,0),(0,0)] (4,0) [(3,0),(140,64),(1,0),(0,0),(4,0),(1,0),(1,0),(0,0),(0,1),(1,0),(681,0)] (by decide +kernel) t)))
  · exact useClass n 16384 3634 hn h
      (advance 3634 16384 (fun _ => cert 3634 0 45 0 (9,0) [(79,0),(0,0),(2,0)] (1,0) [(6520,0),(1,0),(4,0),(0,0),(1,0),(1,0),(6,0)] (by decide +kernel) 0)
      (advance 20018 16384 (fun _ => cert 20018 0 13 0 (0,0) [(1538,0),(0,0),(4,0)] (0,0) [(2371125,0),(4,0),(0,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 36402 16384 18185 8192 (2,0) [(1,0),(567,256),(2,0),(0,0),(0,0)] (16,0) [(3,0),(141,64),(126,0),(0,0),(0,1),(3,0),(1,0),(0,0),(1,0),(10,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 3650 hn h
      (advance 3650 16384 (fun _ => cert 3650 0 19 0 (0,0) [(191,0),(8,0)] (2,0) [(36903,0),(1,0),(2,0),(4,0),(1,0)] (by decide +kernel) 0)
      (advance 20034 16384 (fun _ => cert 20034 0 17 0 (6,0) [(1177,0),(1,0)] (3,0) [(1388791,0),(0,0),(11,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 36418 16384 18193 8192 (0,0) [(1,0),(567,256),(0,0),(0,0),(6,0)] (8,0) [(3,0),(141,64),(13,0),(3,0),(0,0),(0,0),(0,1),(0,0),(1,0),(246,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 3722 hn h
      (advance 3722 16384 (fun _ => cert 3722 0 13 0 (2,0) [(285,0),(2,0)] (0,0) [(81971,0),(9,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 20106 16384 10069 8192 (8,0) [(0,0),(0,0),(312,256),(0,0),(0,0),(0,0)] (16,0) [(2,0),(0,0),(76,64),(0,0),(1,0),(0,0),(0,0),(0,0),(10,0),(0,1),(6,0),(30,0),(1,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block25 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([4042,4058,4146,4434,4810,4882,4938,5082,5138,5146] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 4042 hn h
      (advance 4042 16384 (fun _ => cert 4042 0 5 0 (0,0) [(807,0),(1,0)] (0,0) [(653509,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (advance 20426 16384 (fun _ => cert 20426 0 9 0 (2,0) [(2268,0),(0,0),(0,0)] (0,0) [(5150881,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 36810 16384 18421 8192 (8,0) [(0,0),(0,0),(573,256),(0,0),(0,0),(0,0)] (3,0) [(2,0),(0,0),(141,64),(0,0),(40,0),(0,0),(1,0),(0,1),(0,0),(9,0),(2,0),(38,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 4058 hn h
      (advance 4058 16384 (fun _ => cert 4058 0 9 0 (6,0) [(449,0),(0,0)] (2,0) [(203299,0),(0,0),(2,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 20442 16384 (fun _ => cert 20442 0 5 0 (0,0) [(4087,0),(1,0)] (0,0) [(16715013,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 36826 16384 18429 8192 (0,0) [(0,0),(0,0),(573,256),(0,0),(8,0),(0,0)] (34,0) [(2,0),(0,0),(142,64),(24,0),(0,0),(0,0),(1,0),(0,1),(0,0),(4,0),(0,0),(1,0),(10,0)] (by decide +kernel) t)))
  · exact useClass n 16384 4146 hn h
      (advance 4146 16384 (fun _ => cert 4146 0 17 0 (0,0) [(242,0),(0,0),(6,0)] (0,0) [(59477,0),(0,0),(0,0),(0,0),(0,0),(17,0),(0,0)] (by decide +kernel) 0)
      (advance 20530 16384 (fun _ => cert 20530 0 9 0 (7,0) [(2280,0)] (6,0) [(5203466,0),(0,0),(8,0)] (by decide +kernel) 0)
      (fun t _ => cert 36914 16384 18441 8192 (2,0) [(1,0),(575,256),(2,0),(0,0),(0,0)] (44,0) [(3,0),(143,64),(126,0),(0,0),(0,1),(2,0),(0,0),(4,0),(0,0),(0,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 16384 4434 hn h
      (advance 4434 16384 (fun _ => cert 4434 0 95 0 (0,0) [(45,0),(0,0),(1,0),(14,0)] (0,0) [(2177,0),(1,0),(2,0),(3,0),(0,0),(0,0),(4,0),(2,0),(2,0)] (by decide +kernel) 0)
      (advance 20818 16384 (fun _ => cert 20818 0 47 0 (0,0) [(441,0),(0,0),(13,0),(0,0)] (3,0) [(196191,0),(1,0),(3,0),(0,0),(0,0),(1,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 37202 16384 18617 8192 (1,0) [(0,0),(0,0),(579,256),(0,0),(2,0),(0,0),(0,0)] (2,0) [(2,0),(0,0),(143,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(2,0),(0,0),(0,0),(5,0),(0,0),(28,0)] (by decide +kernel) t)))
  · exact useClass n 16384 4810 hn h
      (advance 4810 16384 (fun _ => cert 4810 0 3 0 (1,0) [(1602,0)] (0,0) [(2570676,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 21194 16384 (fun _ => cert 21194 0 9 0 (6,0) [(2353,0),(0,0)] (0,0) [(5545500,0),(0,0),(1,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 37578 16384 18805 8192 (8,0) [(0,0),(0,0),(585,256),(0,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(144,64),(0,0),(40,0),(0,0),(1,0),(0,1),(0,0),(22,0),(5,0),(17,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 4882 hn h
      (advance 4882 16384 (fun _ => cert 4882 0 3 0 (1,0) [(1626,0)] (0,0) [(2648212,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 21266 16384 (fun _ => cert 21266 0 13 0 (0,0) [(1634,0),(0,0),(4,0)] (2,0) [(2675991,0),(0,0),(0,0),(0,0),(2,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 37650 16384 18809 8192 (1,0) [(1,0),(586,256),(0,0),(2,0),(0,0),(0,0)] (12,0) [(3,0),(145,64),(0,0),(6,0),(0,0),(0,0),(5,0),(0,0),(0,1),(1,0),(2,0),(15,0),(4,0)] (by decide +kernel) t)))
  · exact useClass n 16384 4938 hn h
      (advance 4938 16384 (fun _ => cert 4938 0 17 0 (6,0) [(289,0),(1,0)] (0,0) [(84372,0),(5,0),(5,0),(0,0),(1,0)] (by decide +kernel) 0)
      (advance 21322 16384 (fun _ => cert 21322 0 15 0 (5,0) [(1420,0),(1,0)] (1,0) [(2020566,0),(1,0),(14,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 37706 16384 18869 8192 (8,0) [(0,0),(0,0),(587,256),(0,0),(0,0),(0,0)] (26,0) [(2,0),(0,0),(145,64),(1,0),(9,0),(4,0),(0,0),(0,1),(1,0),(5,0),(0,0),(16,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 5082 hn h
      (advance 5082 16384 (fun _ => cert 5082 0 13 0 (10,0) [(389,0),(0,0)] (4,0) [(152819,0),(0,0),(4,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 21466 16384 10717 8192 (0,0) [(1,0),(333,256),(0,0),(8,0),(0,0)] (0,0) [(3,0),(82,64),(0,0),(0,0),(0,0),(41,0),(0,1),(2,0),(1,0),(388,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 5138 hn h
      (advance 5138 16384 (fun _ => cert 5138 0 11 0 (9,0) [(466,0)] (8,0) [(218172,0),(0,0),(10,0)] (by decide +kernel) 0)
      (advance 21522 16384 (fun _ => cert 21522 0 31 0 (5,0) [(693,0),(2,0),(0,0)] (0,0) [(481993,0),(2,0),(0,0),(4,0),(1,0),(1,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 37906 16384 18937 8192 (1,0) [(1,0),(590,256),(0,0),(2,0),(0,0),(0,0)] (16,0) [(3,0),(146,64),(0,0),(6,0),(0,0),(0,0),(5,0),(0,0),(0,1),(1,0),(3,0),(11,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 16384 5146 hn h
      (advance 5146 16384 (fun _ => cert 5146 0 11 0 (0,0) [(466,0),(0,0),(3,0)] (0,0) [(218852,0),(0,0),(4,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 21530 16384 (fun _ => cert 21530 0 61 0 (1,0) [(351,0),(0,0),(18,0)] (15,0) [(124573,0),(2,0),(0,0),(0,0),(2,0),(0,0),(5,0)] (by decide +kernel) 0)
      (fun t _ => cert 37914 16384 18973 8192 (0,0) [(0,0),(0,0),(590,256),(0,0),(8,0),(0,0)] (2728,0) [(2,0),(0,0),(146,64),(2,0),(1,0),(4,0),(0,0),(0,0),(0,0),(0,1),(0,0),(0,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block26 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 5322 hn h
      (advance 5322 16384 (fun _ => cert 5322 0 65 0 (6,0) [(80,0),(0,0),(6,0)] (3,0) [(6702,0),(0,0),(3,0),(0,0),(8,0),(10,0),(0,0)] (by decide +kernel) 0)
      (advance 21706 16384 (fun _ => cert 21706 0 15 0 (13,0) [(1446,0)] (12,0) [(2094000,0),(0,0),(14,0)] (by decide +kernel) 0)
      (fun t _ => cert 38090 16384 19061 8192 (8,0) [(0,0),(0,0),(593,256),(0,0),(0,0),(0,0)] (6,0) [(2,0),(0,0),(146,64),(0,0),(40,0),(0,0),(1,0),(0,1),(0,0),(96,0),(0,0),(1,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 16384 5394 hn h
      (advance 5394 16384 (fun _ => cert 5394 0 35 0 (1,0) [(153,0),(7,0),(0,0)] (2,0) [(23750,0),(3,0),(0,0),(1,0),(2,0),(0,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 21778 16384 10905 8192 (1,0) [(0,0),(0,0),(338,256),(0,0),(2,0),(0,0),(0,0)] (1,0) [(2,0),(0,0),(83,64),(2,0),(0,0),(6,0),(3,0),(0,1),(10,0),(1,0),(0,0),(2,0),(3,0),(0,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 16384 5426 hn h
      (advance 5426 16384 (fun _ => cert 5426 0 39 0 (2,0) [(138,0),(6,0),(0,0)] (6,0) [(19355,0),(0,0),(0,0),(0,0),(10,0),(1,0),(1,0)] (by decide +kernel) 0)
      (advance 21810 16384 (fun _ => cert 21810 0 59 0 (17,0) [(368,0),(0,0),(0,0),(0,0)] (0,0) [(136648,0),(2,0),(0,0),(1,0),(0,0),(3,0),(0,0),(11,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 38194 16384 19081 8192 (2,0) [(1,0),(595,256),(2,0),(0,0),(0,0)] (0,0) [(3,0),(148,64),(126,0),(0,0),(0,1),(1,0),(0,0),(22,0),(11,0),(0,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 16384 5458 hn h
      (advance 5458 16384 (fun _ => cert 5458 0 3 0 (1,0) [(1818,0)] (0,0) [(3309972,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 21842 16384 (fun _ => cert 21842 0 5 0 (0,0) [(4367,0),(1,0)] (0,0) [(19082917,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 38226 16384 19129 8192 (1,0) [(0,0),(0,0),(595,256),(0,0),(2,0),(0,0),(0,0)] (1,0) [(2,0),(0,0),(147,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(4,0),(2,0),(13,0),(0,0),(0,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 16384 5594 hn h
      (advance 5594 16384 (fun _ => cert 5594 0 25 0 (4,0) [(222,0),(0,0),(2,0)] (0,0) [(50067,0),(0,0),(0,0),(5,0),(5,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 21978 16384 10973 8192 (0,0) [(1,0),(341,256),(0,0),(8,0),(0,0)] (17,0) [(3,0),(84,64),(0,0),(0,0),(0,0),(41,0),(0,1),(2,0),(5,0),(1,0),(9,0)] (by decide +kernel) t))
  · exact useClass n 16384 5650 hn h
      (advance 5650 16384 (fun _ => cert 5650 0 17 0 (3,0) [(331,0),(1,0),(0,0)] (0,0) [(110457,0),(1,0),(9,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 22034 16384 (fun _ => cert 22034 0 27 0 (0,0) [(815,0),(12,0)] (3,0) [(665975,0),(0,0),(7,0),(1,0),(6,0)] (by decide +kernel) 0)
      (fun t _ => cert 38418 16384 19193 8192 (1,0) [(1,0),(598,256),(0,0),(2,0),(0,0),(0,0)] (40,0) [(3,0),(148,64),(0,0),(6,0),(0,0),(0,0),(5,0),(0,0),(0,1),(1,0),(9,0),(3,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 16384 5658 hn h
      (advance 5658 16384 (fun _ => cert 5658 0 53 0 (11,0) [(105,0),(0,0),(2,0)] (3,0) [(11395,0),(0,0),(0,0),(2,0),(9,0),(0,0),(5,0)] (by decide +kernel) 0)
      (fun t _ => cert 22042 16384 11005 8192 (0,0) [(1,0),(342,256),(0,0),(8,0),(0,0)] (56,0) [(3,0),(84,64),(0,0),(9,0),(0,0),(0,0),(0,0),(2,0),(0,1),(13,0),(9,0)] (by decide +kernel) t))
  · exact useClass n 16384 5850 hn h
      (advance 5850 16384 (fun _ => cert 5850 0 37 0 (2,0) [(157,0),(8,0)] (0,0) [(24997,0),(4,0),(0,0),(2,0),(28,0)] (by decide +kernel) 0)
      (fun t _ => cert 22234 16384 11101 8192 (0,0) [(1,0),(345,256),(0,0),(8,0),(0,0)] (0,0) [(3,0),(85,64),(0,0),(0,0),(0,0),(41,0),(0,1),(2,0),(159,0),(2,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 5906 hn h
      (advance 5906 16384 (fun _ => cert 5906 0 13 0 (2,0) [(453,0),(2,0)] (1,0) [(206394,0),(1,0),(10,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 22290 16384 11161 8192 (1,0) [(0,0),(0,0),(346,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(85,64),(2,0),(0,0),(6,0),(3,0),(0,1),(7,0),(1,0),(0,0),(0,0),(1,0),(23,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 6338 hn h
      (advance 6338 16384 (fun _ => cert 6338 0 15 0 (5,0) [(421,0),(0,0),(0,0)] (0,0) [(178533,0),(1,0),(1,0),(0,0),(0,0),(4,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 22722 16384 11345 8192 (0,0) [(1,0),(353,256),(0,0),(0,0),(6,0)] (1,0) [(3,0),(87,64),(0,0),(0,0),(2,0),(17,0),(0,1),(2,0),(50,0),(4,0),(2,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block27 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 6362 hn h
      (advance 6362 16384 (fun _ => cert 6362 0 31 0 (1,0) [(204,0),(3,0),(1,0)] (48,0) [(42116,0),(0,0),(0,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 22746 16384 (fun _ => cert 22746 0 25 0 (2,0) [(908,0),(0,0),(4,0)] (5,0) [(827807,0),(0,0),(3,0),(0,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 39130 16384 19581 8192 (0,0) [(0,0),(0,0),(609,256),(0,0),(8,0),(0,0)] (1,0) [(2,0),(0,0),(151,64),(24,0),(0,0),(0,0),(1,0),(0,1),(0,0),(107,0),(3,0),(1,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 16384 6474 hn h
      (advance 6474 16384 (fun _ => cert 6474 0 7 0 (4,0) [(923,0),(0,0)] (1,0) [(855359,0),(0,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 22858 16384 (fun _ => cert 22858 0 91 0 (3,0) [(250,0),(4,0),(1,0),(0,0)] (0,0) [(63093,0),(0,0),(3,0),(1,0),(1,0),(3,0),(8,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 39242 16384 19605 8192 (8,0) [(1,0),(611,256),(0,0),(0,0),(0,0)] (11,0) [(3,0),(152,64),(8,0),(0,0),(4,0),(1,0),(0,1),(0,0),(12,0),(0,0),(40,0)] (by decide +kernel) t)))
  · exact useClass n 16384 6482 hn h
      (advance 6482 16384 (fun _ => cert 6482 0 87 0 (41,0) [(73,0),(0,0),(0,0)] (1,0) [(5550,0),(8,0),(1,0),(1,0),(14,0),(0,0),(1,0)] (by decide +kernel) 0)
      (advance 22866 16384 (fun _ => cert 22866 0 19 0 (7,0) [(1202,0),(1,0)] (0,0) [(1448347,0),(0,0),(8,0),(0,0),(14,0)] (by decide +kernel) 0)
      (fun t _ => cert 39250 16384 19641 8192 (1,0) [(0,0),(0,0),(611,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(151,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(8,0),(1,0),(5,0),(6,0),(1,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 6618 hn h
      (advance 6618 16384 (fun _ => cert 6618 0 31 0 (13,0) [(212,0),(1,0)] (3,0) [(45574,0),(1,0),(0,0),(2,0),(16,0)] (by decide +kernel) 0)
      (fun t _ => cert 23002 16384 11517 8192 (0,0) [(0,0),(0,0),(357,256),(0,0),(8,0),(0,0)] (0,0) [(2,0),(0,0),(88,64),(24,0),(0,0),(0,0),(1,0),(0,1),(153,0),(0,0),(0,0),(2,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 16384 6722 hn h
      (advance 6722 16384 (fun _ => cert 6722 0 7 0 (0,0) [(959,0),(2,0)] (0,0) [(922147,0),(0,0),(0,0),(0,0),(6,0)] (by decide +kernel) 0)
      (advance 23106 16384 (fun _ => cert 23106 0 77 0 (3,0) [(299,0),(11,0),(0,0)] (4,0) [(90045,0),(0,0),(2,0),(5,0),(1,0),(4,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 39490 16384 19761 8192 (0,0) [(0,0),(0,0),(615,256),(0,0),(0,0),(6,0)] (0,0) [(2,0),(0,0),(152,64),(1,0),(3,0),(12,0),(0,0),(0,1),(1,0),(12,0),(14,0),(0,0),(7,0)] (by decide +kernel) t)))
  · exact useClass n 16384 6746 hn h
      (advance 6746 16384 (fun _ => cert 6746 0 25 0 (2,0) [(268,0),(0,0),(4,0)] (0,0) [(72812,0),(0,0),(0,0),(0,0),(1,0),(24,0),(0,0)] (by decide +kernel) 0)
      (advance 23130 16384 (fun _ => cert 23130 0 43 0 (1,0) [(536,0),(0,0),(8,0),(0,0)] (0,0) [(289342,0),(0,0),(9,0),(0,0),(4,0),(0,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 39514 16384 19773 8192 (0,0) [(0,0),(0,0),(615,256),(0,0),(8,0),(0,0)] (232,0) [(2,0),(0,0),(152,64),(0,0),(0,0),(4,0),(0,0),(7,0),(0,0),(0,1),(0,0),(0,0),(16,0)] (by decide +kernel) t)))
  · exact useClass n 16384 6850 hn h
      (advance 6850 16384 (fun _ => cert 6850 0 49 0 (7,0) [(138,0),(0,0),(2,0),(0,0)] (1,0) [(19541,0),(0,0),(7,0),(0,0),(6,0),(1,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 23234 16384 (fun _ => cert 23234 0 29 0 (2,0) [(800,0),(4,0),(0,0)] (0,0) [(641876,0),(3,0),(3,0),(1,0),(1,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 39618 16384 19825 8192 (0,0) [(0,0),(0,0),(617,256),(0,0),(0,0),(6,0)] (0,0) [(2,0),(0,0),(152,64),(0,0),(16,0),(2,0),(1,0),(0,1),(0,0),(92,0),(5,0),(3,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 6858 hn h
      (advance 6858 16384 (fun _ => cert 6858 0 29 0 (12,0) [(235,0),(1,0)] (0,0) [(55923,0),(9,0),(0,0),(0,0),(18,0)] (by decide +kernel) 0)
      (fun t _ => cert 23242 16384 11637 8192 (8,0) [(0,0),(0,0),(361,256),(0,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(88,64),(0,0),(40,0),(0,0),(1,0),(0,1),(10,0),(0,0),(22,0),(1,0),(5,0)] (by decide +kernel) t))
  · exact useClass n 16384 6962 hn h
      (advance 6962 16384 (fun _ => cert 6962 0 57 0 (6,0) [(121,0),(6,0)] (64,0) [(14917,0),(2,0),(0,0),(2,0),(2,0)] (by decide +kernel) 0)
      (advance 23346 16384 (fun _ => cert 23346 0 7 0 (5,0) [(3334,0)] (4,0) [(11123176,0),(0,0),(6,0)] (by decide +kernel) 0)
      (fun t _ => cert 39730 16384 19849 8192 (2,0) [(1,0),(619,256),(2,0),(0,0),(0,0)] (0,0) [(3,0),(154,64),(126,0),(0,0),(0,1),(1,0),(2,0),(5,0),(8,0),(5,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 6978 hn h
      (advance 6978 16384 (fun _ => cert 6978 0 55 0 (4,0) [(125,0),(0,0),(5,0),(0,0)] (2,0) [(16095,0),(0,0),(1,0),(3,0),(0,0),(0,0),(0,0),(11,0),(0,0)] (by decide +kernel) 0)
      (advance 23362 16384 (fun _ => cert 23362 0 27 0 (4,0) [(864,0),(2,0),(0,0)] (8,0) [(748672,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 39746 16384 19889 8192 (0,0) [(0,0),(0,0),(619,256),(0,0),(0,0),(6,0)] (2,0) [(2,0),(0,0),(153,64),(1,0),(3,0),(12,0),(0,0),(0,1),(1,0),(87,0),(0,0),(0,0),(4,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block28 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([6994,7146,7346,7474,7506,7858,7882,7930,7954,8266] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 6994 hn h
      (advance 6994 16384 (fun _ => cert 6994 0 15 0 (1,0) [(465,0),(2,0),(0,0)] (0,0) [(217403,0),(0,0),(0,0),(0,0),(0,0),(7,0),(1,0)] (by decide +kernel) 0)
      (advance 23378 16384 (fun _ => cert 23378 0 13 0 (2,0) [(1797,0),(2,0)] (16,0) [(3233909,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 39762 16384 19897 8192 (1,0) [(0,0),(0,0),(619,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(153,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(13,0),(0,0),(0,0),(4,0),(8,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 16384 7146 hn h
      (advance 7146 16384 (fun _ => cert 7146 0 49 0 (6,0) [(144,0),(0,0),(4,0)] (1,0) [(21267,0),(1,0),(0,0),(3,0),(0,0),(12,0),(2,0)] (by decide +kernel) 0)
      (advance 23530 16384 (fun _ => cert 23530 0 3 0 (1,0) [(7842,0)] (0,0) [(61517876,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 39914 16384 19973 8192 (0,0) [(0,0),(0,0),(622,256),(5,0),(1,0)] (0,0) [(2,0),(0,0),(154,64),(8,0),(0,0),(4,0),(1,0),(0,1),(0,0),(40,0),(96,0)] (by decide +kernel) t)))
  · exact useClass n 16384 7346 hn h
      (advance 7346 16384 (fun _ => cert 7346 0 9 0 (0,0) [(815,0),(3,0)] (9,0) [(666217,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 23730 16384 (fun _ => cert 23730 0 17 0 (0,0) [(1394,0),(0,0),(6,0)] (1,0) [(1948486,0),(0,0),(0,0),(4,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 40114 16384 20041 8192 (2,0) [(1,0),(625,256),(2,0),(0,0),(0,0)] (11,0) [(3,0),(155,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(20,0),(2,0),(8,0)] (by decide +kernel) t)))
  · exact useClass n 16384 7474 hn h
      (advance 7474 16384 (fun _ => cert 7474 0 3 0 (1,0) [(2490,0)] (0,0) [(6206740,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 23858 16384 (fun _ => cert 23858 0 29 0 (0,0) [(821,0),(0,0),(1,0),(3,0)] (1,0) [(676817,0),(2,0),(0,0),(1,0),(0,0),(0,0),(1,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 40242 16384 20105 8192 (2,0) [(1,0),(627,256),(2,0),(0,0),(0,0)] (1,0) [(3,0),(156,64),(126,0),(0,0),(0,1),(1,0),(5,0),(2,0),(0,0),(5,0),(6,0)] (by decide +kernel) t)))
  · exact useClass n 16384 7506 hn h
      (advance 7506 16384 (fun _ => cert 7506 0 7 0 (0,0) [(1071,0),(2,0)] (0,0) [(1149795,0),(0,0),(0,0),(0,0),(6,0)] (by decide +kernel) 0)
      (advance 23890 16384 (fun _ => cert 23890 0 3 0 (1,0) [(7962,0)] (0,0) [(63414676,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 40274 16384 20153 8192 (1,0) [(0,0),(0,0),(627,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(155,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(28,0),(3,0),(1,0),(0,0),(1,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 16384 7858 hn h
      (advance 7858 16384 (fun _ => cert 7858 0 7 0 (1,0) [(1121,0),(0,0),(0,0)] (0,0) [(1260165,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (advance 24242 16384 (fun _ => cert 24242 0 5 0 (0,0) [(4847,0),(1,0)] (0,0) [(23506981,0),(0,0),(0,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 40626 16384 20297 8192 (2,0) [(1,0),(633,256),(2,0),(0,0),(0,0)] (20,0) [(3,0),(157,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(71,0),(0,0),(3,0)] (by decide +kernel) t)))
  · exact useClass n 16384 7882 hn h
      (advance 7882 16384 (fun _ => cert 7882 0 27 0 (0,0) [(290,0),(0,0),(11,0)] (0,0) [(85219,0),(0,0),(1,0),(0,0),(14,0),(0,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 24266 16384 12149 8192 (8,0) [(0,0),(0,0),(377,256),(0,0),(0,0),(0,0)] (35,0) [(2,0),(0,0),(92,64),(0,0),(40,0),(0,0),(1,0),(0,1),(5,0),(0,0),(4,0),(1,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 7930 hn h
      (advance 7930 16384 (fun _ => cert 7930 0 17 0 (6,0) [(465,0),(1,0)] (11,0) [(217593,0),(0,0),(3,0),(2,0),(0,0)] (by decide +kernel) 0)
      (advance 24314 16384 (fun _ => cert 24314 0 9 0 (2,0) [(2700,0),(0,0),(0,0)] (0,0) [(7298401,0),(1,0),(1,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 40698 16384 20365 8192 (4,0) [(0,0),(0,0),(634,256),(1,0),(1,0)] (0,0) [(2,0),(0,0),(157,64),(5,0),(9,0),(0,0),(0,0),(0,1),(0,0),(24,0),(156,0)] (by decide +kernel) t)))
  · exact useClass n 16384 7954 hn h
      (advance 7954 16384 (fun _ => cert 7954 0 5 0 (2,0) [(1589,0),(0,0)] (0,0) [(2530643,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 24338 16384 12185 8192 (1,0) [(0,0),(0,0),(378,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(93,64),(2,0),(0,0),(6,0),(3,0),(0,1),(3,0),(9,0),(0,0),(0,0),(0,0),(3,0),(5,0)] (by decide +kernel) t))
  · exact useClass n 16384 8266 hn h
      (advance 8266 16384 (fun _ => cert 8266 0 3 0 (1,0) [(2754,0)] (0,0) [(7591860,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 24650 16384 (fun _ => cert 24650 0 11 0 (8,0) [(2239,0),(0,0)] (0,0) [(5021672,0),(0,0),(0,0),(3,0),(5,0)] (by decide +kernel) 0)
      (fun t _ => cert 41034 16384 20533 8192 (8,0) [(0,0),(0,0),(639,256),(0,0),(0,0),(0,0)] (6,0) [(2,0),(0,0),(158,64),(1,0),(9,0),(4,0),(0,0),(0,1),(0,0),(1,0),(37,0),(6,0),(0,0)] (by decide +kernel) t)))

set_option maxHeartbeats 2000000 in
private theorem block29 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 8450 hn h
      (advance 8450 16384 (fun _ => cert 8450 0 7 0 (5,0) [(1206,0)] (4,0) [(1457192,0),(0,0),(6,0)] (by decide +kernel) 0)
      (advance 24834 16384 (fun _ => cert 24834 0 13 0 (2,0) [(1909,0),(2,0)] (1,0) [(3649274,0),(1,0),(10,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 41218 16384 20625 8192 (0,0) [(0,0),(0,0),(642,256),(0,0),(0,0),(6,0)] (58,0) [(2,0),(0,0),(159,64),(4,0),(7,0),(1,0),(0,0),(0,1),(0,0),(4,0),(6,0),(1,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 8538 hn h
      (advance 8538 16384 (fun _ => cert 8538 0 11 0 (0,0) [(775,0),(4,0)] (6,0) [(602457,0),(3,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (advance 24922 16384 (fun _ => cert 24922 0 13 0 (11,0) [(1916,0)] (10,0) [(3675182,0),(0,0),(12,0)] (by decide +kernel) 0)
      (fun t _ => cert 41306 16384 20637 8192 (0,0) [(1,0),(643,256),(0,0),(8,0),(0,0)] (3,0) [(3,0),(160,64),(5,0),(9,0),(0,0),(0,0),(0,1),(0,0),(301,0),(1,0),(1,0)] (by decide +kernel) t)))
  · exact useClass n 16384 8570 hn h
      (advance 8570 16384 (fun _ => cert 8570 0 13 0 (1,0) [(658,0),(3,0)] (3,0) [(434584,0),(3,0),(0,0),(3,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 24954 16384 12493 8192 (4,0) [(0,0),(0,0),(388,256),(1,0),(1,0)] (8,0) [(2,0),(0,0),(95,64),(0,0),(0,0),(0,0),(41,0),(0,1),(0,0),(0,0),(408,0)] (by decide +kernel) t))
  · exact useClass n 16384 8650 hn h
      (advance 8650 16384 (fun _ => cert 8650 0 43 0 (5,0) [(200,0),(5,0)] (21,0) [(40465,0),(1,0),(6,0),(1,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 25034 16384 12533 8192 (8,0) [(0,0),(0,0),(389,256),(0,0),(0,0),(0,0)] (3,0) [(2,0),(0,0),(95,64),(0,0),(40,0),(0,0),(1,0),(0,1),(4,0),(4,0),(0,0),(0,0),(27,0)] (by decide +kernel) t))
  · exact useClass n 16384 9138 hn h
      (advance 9138 16384 (fun _ => cert 9138 0 13 0 (10,0) [(701,0),(0,0)] (4,0) [(494099,0),(0,0),(4,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 25522 16384 12745 8192 (2,0) [(1,0),(397,256),(2,0),(0,0),(0,0)] (0,0) [(3,0),(98,64),(0,0),(0,0),(30,0),(1,0),(0,1),(14,0),(1,0),(16,0),(6,0)] (by decide +kernel) t))
  · exact useClass n 16384 9274 hn h
      (advance 9274 16384 (fun _ => cert 9274 0 3 0 (1,0) [(3090,0)] (0,0) [(9556340,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 25658 16384 12813 8192 (4,0) [(1,0),(399,256),(1,0),(1,0)] (0,0) [(3,0),(99,64),(24,0),(0,0),(0,0),(1,0),(0,1),(5,0),(681,0)] (by decide +kernel) t))
  · exact useClass n 16384 9546 hn h
      (advance 9546 16384 (fun _ => cert 9546 0 31 0 (0,0) [(306,0),(0,0),(13,0)] (2,0) [(94823,0),(2,0),(0,0),(3,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 25930 16384 (fun _ => cert 25930 0 7 0 (0,0) [(3703,0),(2,0)] (0,0) [(13721731,0),(0,0),(0,0),(0,0),(6,0)] (by decide +kernel) 0)
      (fun t _ => cert 42314 16384 21173 8192 (8,0) [(0,0),(0,0),(659,256),(0,0),(0,0),(0,0)] (13,0) [(2,0),(0,0),(163,64),(1,0),(9,0),(4,0),(0,0),(0,1),(0,0),(1,0),(0,0),(25,0),(4,0)] (by decide +kernel) t)))
  · exact useClass n 16384 9610 hn h
      (advance 9610 16384 (fun _ => cert 9610 0 7 0 (4,0) [(1371,0),(0,0)] (1,0) [(1884735,0),(0,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 25994 16384 13013 8192 (8,0) [(0,0),(0,0),(404,256),(0,0),(0,0),(0,0)] (24,0) [(2,0),(0,0),(99,64),(0,0),(1,0),(0,0),(0,0),(0,0),(10,0),(0,1),(0,0),(0,0),(156,0)] (by decide +kernel) t))
  · exact useClass n 16384 9690 hn h
      (advance 9690 16384 (fun _ => cert 9690 0 11 0 (8,0) [(879,0),(0,0)] (3,0) [(775999,0),(0,0),(3,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 26074 16384 13053 8192 (0,0) [(0,0),(0,0),(405,256),(0,0),(8,0),(0,0)] (6,0) [(2,0),(0,0),(100,64),(24,0),(0,0),(0,0),(1,0),(0,1),(4,0),(5,0),(1,0),(2,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 16384 9746 hn h
      (advance 9746 16384 (fun _ => cert 9746 0 37 0 (5,0) [(262,0),(1,0),(1,0)] (1,0) [(69381,0),(1,0),(1,0),(3,0),(0,0),(5,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 26130 16384 13081 8192 (1,0) [(0,0),(0,0),(406,256),(0,0),(2,0),(0,0),(0,0)] (11,0) [(2,0),(0,0),(100,64),(2,0),(0,0),(6,0),(3,0),(0,1),(1,0),(0,0),(3,0),(0,0),(3,0),(5,0),(0,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block30 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 9802 hn h
      (advance 9802 16384 (fun _ => cert 9802 0 15 0 (5,0) [(652,0),(1,0)] (9,0) [(427017,0),(0,0),(1,0),(4,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 26186 16384 13077 8192 (8,0) [(1,0),(407,256),(0,0),(0,0),(0,0)] (0,0) [(3,0),(101,64),(8,0),(0,0),(4,0),(1,0),(0,1),(6,0),(1,0),(0,0),(184,0)] (by decide +kernel) t))
  · exact useClass n 16384 10074 hn h
      (advance 10074 16384 (fun _ => cert 10074 0 13 0 (10,0) [(773,0),(0,0)] (2,0) [(600504,0),(0,0),(2,0),(1,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 26458 16384 13213 8192 (0,0) [(1,0),(411,256),(0,0),(8,0),(0,0)] (0,0) [(3,0),(102,64),(5,0),(9,0),(0,0),(0,0),(0,1),(10,0),(17,0),(12,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 10178 hn h
      (advance 10178 16384 (fun _ => cert 10178 0 9 0 (6,0) [(1129,0),(0,0)] (0,0) [(1278908,0),(0,0),(1,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 26562 16384 13297 8192 (0,0) [(0,0),(0,0),(413,256),(0,0),(0,0),(6,0)] (1,0) [(2,0),(0,0),(101,64),(0,0),(16,0),(2,0),(1,0),(0,1),(4,0),(4,0),(6,0),(2,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 16384 10258 hn h
      (advance 10258 16384 (fun _ => cert 10258 0 9 0 (0,0) [(1138,0),(0,0),(2,0)] (0,0) [(1299092,0),(1,0),(0,0),(0,0),(0,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 26642 16384 13337 8192 (1,0) [(0,0),(0,0),(414,256),(0,0),(2,0),(0,0),(0,0)] (7,0) [(2,0),(0,0),(102,64),(2,0),(0,0),(6,0),(3,0),(0,1),(1,0),(0,0),(0,0),(1,0),(20,0),(1,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 10434 hn h
      (advance 10434 16384 (fun _ => cert 10434 0 41 0 (18,0) [(253,0),(1,0)] (1,0) [(64763,0),(22,0),(1,0),(0,0),(6,0)] (by decide +kernel) 0)
      (fun t _ => cert 26818 16384 13425 8192 (0,0) [(0,0),(0,0),(417,256),(0,0),(0,0),(6,0)] (11,0) [(2,0),(0,0),(102,64),(0,0),(16,0),(2,0),(1,0),(0,1),(3,0),(0,0),(3,0),(7,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 16384 10482 hn h
      (advance 10482 16384 (fun _ => cert 10482 0 13 0 (2,0) [(805,0),(2,0)] (0,0) [(650131,0),(9,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 26866 16384 13449 8192 (2,0) [(0,0),(0,0),(418,256),(2,0),(0,0),(0,0)] (40,0) [(2,0),(0,0),(103,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(0,0),(9,0),(7,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 10498 hn h
      (advance 10498 16384 (fun _ => cert 10498 0 3 0 (1,0) [(3498,0)] (0,0) [(12245332,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 26882 16384 (fun _ => cert 26882 0 39 0 (3,0) [(688,0),(2,0),(0,0),(0,0)] (0,0) [(475108,0),(0,0),(1,0),(0,0),(14,0),(0,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 43266 16384 21649 8192 (0,0) [(0,0),(0,0),(674,256),(0,0),(0,0),(6,0)] (5,0) [(2,0),(0,0),(167,64),(4,0),(7,0),(1,0),(0,0),(0,1),(0,0),(24,0),(1,0),(0,0),(13,0)] (by decide +kernel) t)))
  · exact useClass n 16384 10650 hn h
      (advance 10650 16384 (fun _ => cert 10650 0 61 0 (0,0) [(173,0),(0,0),(0,0),(1,0),(2,0),(0,0)] (0,0) [(30480,0),(0,0),(1,0),(0,0),(0,0),(0,0),(2,0),(0,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 27034 16384 13533 8192 (0,0) [(0,0),(0,0),(420,256),(0,0),(8,0),(0,0)] (40,0) [(2,0),(0,0),(103,64),(0,0),(2,0),(0,0),(1,0),(0,0),(5,0),(0,1),(0,0),(0,0),(96,0)] (by decide +kernel) t))
  · exact useClass n 16384 10698 hn h
      (advance 10698 16384 (fun _ => cert 10698 0 41 0 (0,0) [(259,0),(0,0),(11,0),(0,0)] (0,0) [(68081,0),(0,0),(3,0),(2,0),(0,0),(1,0),(1,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 27082 16384 13557 8192 (8,0) [(0,0),(0,0),(421,256),(0,0),(0,0),(0,0)] (1,0) [(2,0),(0,0),(103,64),(0,0),(40,0),(0,0),(1,0),(0,1),(2,0),(5,0),(0,0),(9,0),(10,0)] (by decide +kernel) t))
  · exact useClass n 16384 10770 hn h
      (advance 10770 16384 (fun _ => cert 10770 0 73 0 (2,0) [(146,0),(0,0),(0,0),(5,0),(0,0)] (1,0) [(21765,0),(1,0),(0,0),(3,0),(0,0),(1,0),(0,0),(1,0),(0,0),(3,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 27154 16384 13593 8192 (1,0) [(0,0),(0,0),(422,256),(0,0),(2,0),(0,0),(0,0)] (5,0) [(2,0),(0,0),(104,64),(2,0),(0,0),(6,0),(3,0),(0,1),(1,0),(1,0),(1,0),(11,0),(0,0),(1,0),(1,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block31 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 10834 hn h
      (advance 10834 16384 (fun _ => cert 10834 0 23 0 (21,0) [(470,0)] (20,0) [(221880,0),(0,0),(22,0)] (by decide +kernel) 0)
      (fun t _ => cert 27218 16384 13625 8192 (1,0) [(0,0),(0,0),(423,256),(0,0),(2,0),(0,0),(0,0)] (5,0) [(2,0),(0,0),(104,64),(0,0),(0,0),(30,0),(1,0),(0,1),(4,0),(0,0),(6,0),(1,0),(0,0),(0,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 16384 10994 hn h
      (advance 10994 16384 (fun _ => cert 10994 0 7 0 (1,0) [(1569,0),(0,0),(0,0)] (0,0) [(2466693,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 27378 16384 13705 8192 (2,0) [(0,0),(0,0),(426,256),(2,0),(0,0),(0,0)] (16,0) [(2,0),(0,0),(105,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(0,0),(3,0),(15,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 16384 11250 hn h
      (advance 11250 16384 (fun _ => cert 11250 0 79 0 (0,0) [(141,0),(1,0),(1,0),(6,0)] (0,0) [(20278,0),(3,0),(0,0),(17,0),(0,0),(1,0),(1,0),(0,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 27634 16384 13833 8192 (2,0) [(0,0),(0,0),(430,256),(2,0),(0,0),(0,0)] (12,0) [(2,0),(0,0),(106,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(0,0),(2,0),(19,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 16384 11266 hn h
      (advance 11266 16384 (fun _ => cert 11266 0 11 0 (0,0) [(1023,0),(4,0)] (0,0) [(1048947,0),(1,0),(0,0),(0,0),(10,0)] (by decide +kernel) 0)
      (fun t _ => cert 27650 16384 13841 8192 (0,0) [(0,0),(0,0),(430,256),(0,0),(0,0),(6,0)] (0,0) [(2,0),(0,0),(106,64),(4,0),(7,0),(1,0),(0,0),(0,1),(111,0),(3,0),(0,0),(0,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 16384 11274 hn h
      (advance 11274 16384 (fun _ => cert 11274 0 13 0 (1,0) [(866,0),(3,0)] (3,0) [(752088,0),(3,0),(0,0),(3,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 27658 16384 13813 8192 (8,0) [(1,0),(430,256),(0,0),(0,0),(0,0)] (388,0) [(3,0),(106,64),(0,0),(4,0),(0,0),(1,0),(0,0),(3,0),(0,1),(1,0),(9,0)] (by decide +kernel) t))
  · exact useClass n 16384 11522 hn h
      (advance 11522 16384 (fun _ => cert 11522 0 45 0 (0,0) [(255,0),(21,0)] (1,0) [(65557,0),(0,0),(2,0),(7,0),(19,0)] (by decide +kernel) 0)
      (fun t _ => cert 27906 16384 13969 8192 (0,0) [(0,0),(0,0),(434,256),(0,0),(0,0),(6,0)] (2,0) [(2,0),(0,0),(107,64),(4,0),(7,0),(1,0),(0,0),(0,1),(39,0),(0,0),(2,0),(8,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 11586 hn h
      (advance 11586 16384 (fun _ => cert 11586 0 5 0 (3,0) [(2316,0)] (2,0) [(5369414,0),(0,0),(4,0)] (by decide +kernel) 0)
      (advance 27970 16384 (fun _ => cert 27970 0 27 0 (0,0) [(1034,0),(0,0),(11,0)] (0,0) [(1073141,0),(0,0),(0,0),(8,0),(0,0),(9,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 44354 16384 22193 8192 (0,0) [(0,0),(0,0),(691,256),(0,0),(0,0),(6,0)] (47,0) [(2,0),(0,0),(171,64),(1,0),(3,0),(12,0),(0,0),(0,1),(0,0),(2,0),(0,0),(0,0),(17,0)] (by decide +kernel) t)))
  · exact useClass n 16384 11610 hn h
      (advance 11610 16384 (fun _ => cert 11610 0 11 0 (3,0) [(1054,0),(1,0)] (1,0) [(1113983,0),(2,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 27994 16384 13981 8192 (0,0) [(1,0),(435,256),(0,0),(8,0),(0,0)] (0,0) [(3,0),(108,64),(5,0),(9,0),(0,0),(0,0),(0,1),(4,0),(1,0),(2,0),(106,0)] (by decide +kernel) t))
  · exact useClass n 16384 11738 hn h
      (advance 11738 16384 (fun _ => cert 11738 0 15 0 (5,0) [(781,0),(0,0),(0,0)] (0,0) [(612357,0),(1,0),(1,0),(0,0),(0,0),(4,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 28122 16384 14077 8192 (0,0) [(0,0),(0,0),(437,256),(0,0),(8,0),(0,0)] (2,0) [(2,0),(0,0),(108,64),(24,0),(0,0),(0,0),(1,0),(0,1),(2,0),(6,0),(1,0),(1,0),(16,0)] (by decide +kernel) t))
  · exact useClass n 16384 12058 hn h
      (advance 12058 16384 (fun _ => cert 12058 0 23 0 (3,0) [(523,0),(2,0),(0,0)] (0,0) [(274848,0),(1,0),(4,0),(0,0),(0,0),(0,0),(5,0)] (by decide +kernel) 0)
      (fun t _ => cert 28442 16384 14205 8192 (0,0) [(1,0),(442,256),(0,0),(8,0),(0,0)] (628,0) [(3,0),(109,64),(0,0),(9,0),(0,0),(0,0),(0,0),(2,0),(0,1),(1,0),(5,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block32 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 12074 hn h
      (advance 12074 16384 (fun _ => cert 12074 0 15 0 (12,0) [(803,0),(0,0)] (0,0) [(647916,0),(0,0),(1,0),(23,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 28458 16384 14213 8192 (0,0) [(1,0),(443,256),(5,0),(1,0)] (1636,0) [(3,0),(109,64),(0,0),(40,0),(0,0),(1,0),(0,1),(1,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 12082 hn h
      (advance 12082 16384 (fun _ => cert 12082 0 3 0 (1,0) [(4026,0)] (0,0) [(16219412,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 28466 16384 (fun _ => cert 28466 0 65 0 (2,0) [(436,0),(0,0),(14,0)] (0,0) [(191789,0),(9,0),(1,0),(1,0),(4,0),(0,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 44850 16384 22409 8192 (2,0) [(1,0),(699,256),(2,0),(0,0),(0,0)] (24,0) [(3,0),(174,64),(126,0),(0,0),(0,1),(0,0),(1,0),(0,0),(9,0),(5,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 12290 hn h
      (advance 12290 16384 (fun _ => cert 12290 0 19 0 (1,0) [(645,0),(0,0),(4,0)] (4,0) [(418403,0),(0,0),(1,0),(1,0),(2,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 28674 16384 14321 8192 (0,0) [(1,0),(446,256),(0,0),(0,0),(6,0)] (908,0) [(3,0),(110,64),(0,0),(3,0),(0,0),(0,0),(2,0),(2,0),(0,1),(1,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 16384 12354 hn h
      (advance 12354 16384 (fun _ => cert 12354 0 5 0 (2,0) [(2469,0),(0,0)] (0,0) [(6104851,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 28738 16384 14353 8192 (0,0) [(1,0),(447,256),(0,0),(0,0),(6,0)] (14,0) [(3,0),(111,64),(13,0),(3,0),(0,0),(0,0),(0,1),(4,0),(23,0),(2,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 12370 hn h
      (advance 12370 16384 (fun _ => cert 12370 0 3 0 (1,0) [(4122,0)] (0,0) [(17001876,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 28754 16384 14361 8192 (1,0) [(1,0),(447,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(3,0),(111,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(0,0),(0,0),(2,0),(16,0),(20,0)] (by decide +kernel) t))
  · exact useClass n 16384 12490 hn h
      (advance 12490 16384 (fun _ => cert 12490 0 27 0 (3,0) [(461,0),(0,0),(0,0),(1,0)] (0,0) [(213990,0),(0,0),(8,0),(0,0),(1,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 28874 16384 14453 8192 (8,0) [(0,0),(0,0),(449,256),(0,0),(0,0),(0,0)] (15,0) [(2,0),(0,0),(110,64),(0,0),(40,0),(0,0),(1,0),(0,1),(1,0),(1,0),(0,0),(15,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 16384 12546 hn h
      (advance 12546 16384 (fun _ => cert 12546 0 23 0 (9,0) [(544,0),(1,0)] (0,0) [(297545,0),(0,0),(0,0),(6,0),(16,0)] (by decide +kernel) 0)
      (fun t _ => cert 28930 16384 14481 8192 (0,0) [(0,0),(0,0),(450,256),(0,0),(0,0),(6,0)] (1,0) [(2,0),(0,0),(111,64),(4,0),(7,0),(1,0),(0,0),(0,1),(10,0),(1,0),(22,0),(2,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 12698 hn h
      (advance 12698 16384 (fun _ => cert 12698 0 27 0 (0,0) [(469,0),(2,0),(1,0),(0,0)] (3,0) [(221177,0),(0,0),(0,0),(0,0),(0,0),(4,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 29082 16384 14525 8192 (0,0) [(1,0),(452,256),(0,0),(8,0),(0,0)] (0,0) [(3,0),(112,64),(1,0),(1,0),(1,0),(1,0),(2,0),(0,0),(0,1),(1637,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 12786 hn h
      (advance 12786 16384 (fun _ => cert 12786 0 5 0 (3,0) [(2556,0)] (2,0) [(6539270,0),(0,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 29170 16384 14601 8192 (2,0) [(0,0),(0,0),(454,256),(2,0),(0,0),(0,0)] (4,0) [(2,0),(0,0),(112,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(0,0),(0,0),(43,0),(9,0)] (by decide +kernel) t))
  · exact useClass n 16384 12802 hn h
      (advance 12802 16384 (fun _ => cert 12802 0 3 0 (1,0) [(4266,0)] (0,0) [(18210132,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 29186 16384 14609 8192 (0,0) [(0,0),(0,0),(454,256),(0,0),(0,0),(6,0)] (29,0) [(2,0),(0,0),(112,64),(4,0),(7,0),(1,0),(0,0),(0,1),(8,0),(0,0),(1,0),(0,0),(5,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block33 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 12874 hn h
      (advance 12874 16384 (fun _ => cert 12874 0 3 0 (1,0) [(4290,0)] (0,0) [(18415540,0),(0,0),(2,0)] (by decide +kernel) 0)
      (advance 29258 16384 (fun _ => cert 29258 0 9 0 (6,0) [(3249,0),(0,0)] (0,0) [(10568277,0),(0,0),(0,0),(2,0),(4,0)] (by decide +kernel) 0)
      (fun t _ => cert 45642 16384 22837 8192 (8,0) [(0,0),(0,0),(711,256),(0,0),(0,0),(0,0)] (4,0) [(2,0),(0,0),(176,64),(1,0),(9,0),(4,0),(0,0),(0,1),(0,0),(18,0),(2,0),(17,0),(0,0)] (by decide +kernel) t)))
  · exact useClass n 16384 12882 hn h
      (advance 12882 16384 (fun _ => cert 12882 0 11 0 (9,0) [(1170,0)] (8,0) [(1371452,0),(0,0),(10,0)] (by decide +kernel) 0)
      (fun t _ => cert 29266 16384 14617 8192 (1,0) [(1,0),(455,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(3,0),(113,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(1,0),(76,0),(0,0),(1,0),(4,0)] (by decide +kernel) t))
  · exact useClass n 16384 13394 hn h
      (advance 13394 16384 (fun _ => cert 13394 0 17 0 (0,0) [(786,0),(0,0),(6,0)] (0,0) [(620757,0),(0,0),(0,0),(0,0),(0,0),(17,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 29778 16384 14905 8192 (1,0) [(0,0),(0,0),(463,256),(0,0),(2,0),(0,0),(0,0)] (1,0) [(2,0),(0,0),(114,64),(0,0),(0,0),(30,0),(1,0),(0,1),(2,0),(14,0),(1,0),(3,0),(0,0),(0,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 13402 hn h
      (advance 13402 16384 (fun _ => cert 13402 0 9 0 (7,0) [(1488,0)] (6,0) [(2217450,0),(0,0),(8,0)] (by decide +kernel) 0)
      (fun t _ => cert 29786 16384 14877 8192 (0,0) [(1,0),(463,256),(0,0),(8,0),(0,0)] (73,0) [(3,0),(115,64),(5,0),(9,0),(0,0),(0,0),(0,1),(2,0),(1,0),(1,0),(5,0)] (by decide +kernel) t))
  · exact useClass n 16384 13530 hn h
      (advance 13530 16384 (fun _ => cert 13530 0 7 0 (4,0) [(1931,0),(0,0)] (1,0) [(3735935,0),(0,0),(1,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 29914 16384 14973 8192 (0,0) [(0,0),(0,0),(465,256),(0,0),(8,0),(0,0)] (2,0) [(2,0),(0,0),(115,64),(24,0),(0,0),(0,0),(1,0),(0,1),(1,0),(1,0),(0,0),(88,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 16384 13570 hn h
      (advance 13570 16384 (fun _ => cert 13570 0 37 0 (7,0) [(365,0),(0,0),(2,0)] (1,0) [(134509,0),(0,0),(0,0),(11,0),(0,0),(10,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 29954 16384 14993 8192 (0,0) [(0,0),(0,0),(466,256),(0,0),(0,0),(6,0)] (1,0) [(2,0),(0,0),(115,64),(4,0),(7,0),(1,0),(0,0),(0,1),(5,0),(0,0),(1,0),(4,0),(24,0)] (by decide +kernel) t))
  · exact useClass n 16384 13738 hn h
      (advance 13738 16384 (fun _ => cert 13738 0 3 0 (1,0) [(4578,0)] (0,0) [(20970292,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 30122 16384 15045 8192 (0,0) [(1,0),(469,256),(5,0),(1,0)] (0,0) [(3,0),(116,64),(1,0),(9,0),(4,0),(0,0),(0,1),(629,0),(5,0)] (by decide +kernel) t))
  · exact useClass n 16384 13762 hn h
      (advance 13762 16384 (fun _ => cert 13762 0 17 0 (6,0) [(808,0),(0,0),(0,0)] (5,0) [(655336,0),(0,0),(5,0),(0,0),(0,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 30146 16384 15089 8192 (0,0) [(0,0),(0,0),(469,256),(0,0),(0,0),(6,0)] (33,0) [(2,0),(0,0),(115,64),(0,0),(16,0),(2,0),(1,0),(0,1),(1,0),(1,0),(2,0),(5,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 13906 hn h
      (advance 13906 16384 (fun _ => cert 13906 0 55 0 (7,0) [(251,0),(0,0),(4,0)] (6,0) [(63925,0),(3,0),(1,0),(1,0),(2,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 30290 16384 15161 8192 (1,0) [(0,0),(0,0),(471,256),(0,0),(2,0),(0,0),(0,0)] (1,0) [(2,0),(0,0),(116,64),(0,0),(0,0),(30,0),(1,0),(0,1),(1,0),(0,0),(2,0),(0,0),(10,0),(0,0),(13,0)] (by decide +kernel) t))
  · exact useClass n 16384 13994 hn h
      (advance 13994 16384 (fun _ => cert 13994 0 55 0 (1,0) [(253,0),(1,0),(2,0),(1,0)] (0,0) [(64736,0),(0,0),(5,0),(2,0),(2,0),(0,0),(4,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 30378 16384 15173 8192 (0,0) [(1,0),(473,256),(5,0),(1,0)] (12,0) [(3,0),(117,64),(1,0),(9,0),(4,0),(0,0),(0,1),(57,0),(9,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block34 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([14146,14154,14410,14418,14530,14674,14866,14930,15122,15378] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 14146 hn h
      (advance 14146 16384 (fun _ => cert 14146 0 7 0 (4,0) [(2019,0),(0,0)] (0,0) [(4083862,0),(0,0),(0,0),(1,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 30530 16384 15249 8192 (0,0) [(1,0),(475,256),(0,0),(0,0),(6,0)] (2,0) [(3,0),(118,64),(13,0),(3,0),(0,0),(0,0),(0,1),(2,0),(3,0),(124,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 14154 hn h
      (advance 14154 16384 (fun _ => cert 14154 0 5 0 (2,0) [(2829,0),(0,0)] (0,0) [(8013427,0),(0,0),(0,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 30538 16384 15285 8192 (8,0) [(0,0),(0,0),(475,256),(0,0),(0,0),(0,0)] (8,0) [(2,0),(0,0),(117,64),(1,0),(9,0),(4,0),(0,0),(0,1),(33,0),(0,0),(0,0),(2,0),(2,0)] (by decide +kernel) t))
  · exact useClass n 16384 14410 hn h
      (advance 14410 16384 (fun _ => cert 14410 0 43 0 (0,0) [(334,0),(7,0),(0,0),(0,0)] (0,0) [(112301,0),(0,0),(10,0),(0,0),(0,0),(1,0),(0,0),(1,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 30794 16384 15413 8192 (8,0) [(0,0),(0,0),(479,256),(0,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(118,64),(1,0),(9,0),(4,0),(0,0),(0,1),(21,0),(1,0),(2,0),(0,0),(18,0)] (by decide +kernel) t))
  · exact useClass n 16384 14418 hn h
      (advance 14418 16384 (fun _ => cert 14418 0 37 0 (10,0) [(388,0),(0,0),(1,0)] (1,0) [(151846,0),(6,0),(0,0),(0,0),(2,0),(1,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 30802 16384 15385 8192 (1,0) [(1,0),(479,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(3,0),(119,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(2,0),(4,0),(34,0),(2,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 14530 hn h
      (advance 14530 16384 (fun _ => cert 14530 0 3 0 (1,0) [(4842,0)] (0,0) [(23457876,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 30914 16384 15473 8192 (0,0) [(0,0),(0,0),(481,256),(0,0),(0,0),(6,0)] (1,0) [(2,0),(0,0),(118,64),(0,0),(16,0),(2,0),(1,0),(0,1),(1,0),(4,0),(1,0),(7,0),(12,0)] (by decide +kernel) t))
  · exact useClass n 16384 14674 hn h
      (advance 14674 16384 (fun _ => cert 14674 0 3 0 (1,0) [(4890,0)] (0,0) [(23925140,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 31058 16384 15513 8192 (1,0) [(1,0),(483,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(3,0),(120,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(2,0),(1,0),(38,0),(6,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 14866 hn h
      (advance 14866 16384 (fun _ => cert 14866 0 17 0 (6,0) [(873,0),(1,0)] (11,0) [(764697,0),(0,0),(3,0),(2,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 31250 16384 15641 8192 (1,0) [(0,0),(0,0),(486,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(120,64),(2,0),(0,0),(6,0),(3,0),(0,1),(0,0),(0,0),(0,0),(208,0),(1,0),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 14930 hn h
      (advance 14930 16384 (fun _ => cert 14930 0 7 0 (4,0) [(2131,0),(0,0)] (0,0) [(4549078,0),(0,0),(0,0),(1,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 31314 16384 15641 8192 (1,0) [(1,0),(487,256),(0,0),(2,0),(0,0),(0,0)] (1,0) [(3,0),(121,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(2,0),(0,0),(3,0),(0,0),(92,0)] (by decide +kernel) t))
  · exact useClass n 16384 15122 hn h
      (advance 15122 16384 (fun _ => cert 15122 0 9 0 (0,0) [(1679,0),(3,0)] (9,0) [(2823145,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 31506 16384 15737 8192 (1,0) [(1,0),(490,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(3,0),(121,64),(0,0),(6,0),(0,0),(0,0),(5,0),(0,0),(0,1),(17,0),(3,0),(11,0),(3,0)] (by decide +kernel) t))
  · exact useClass n 16384 15378 hn h
      (advance 15378 16384 (fun _ => cert 15378 0 85 0 (5,0) [(179,0),(0,0),(10,0)] (4,0) [(32730,0),(4,0),(6,0),(0,0),(3,0),(0,0),(3,0)] (by decide +kernel) 0)
      (fun t _ => cert 31762 16384 15865 8192 (1,0) [(1,0),(494,256),(0,0),(2,0),(0,0),(0,0)] (0,0) [(3,0),(122,64),(0,0),(6,0),(0,0),(0,0),(5,0),(0,0),(0,1),(13,0),(4,0),(15,0),(2,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block35 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact useClass n 16384 15434 hn h
      (advance 15434 16384 (fun _ => cert 15434 0 15 0 (12,0) [(1027,0),(0,0)] (2,0) [(1058702,0),(0,0),(3,0),(7,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 31818 16384 15925 8192 (8,0) [(0,0),(0,0),(495,256),(0,0),(0,0),(0,0)] (17,0) [(2,0),(0,0),(122,64),(1,0),(9,0),(4,0),(0,0),(0,1),(8,0),(1,0),(0,0),(12,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 15602 hn h
      (advance 15602 16384 (fun _ => cert 15602 0 23 0 (5,0) [(677,0),(1,0),(0,0)] (0,0) [(460154,0),(0,0),(2,0),(1,0),(1,0),(3,0),(1,0)] (by decide +kernel) 0)
      (fun t _ => cert 31986 16384 16009 8192 (2,0) [(0,0),(0,0),(498,256),(2,0),(0,0),(0,0)] (0,0) [(2,0),(0,0),(123,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(4,0),(9,0),(43,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 15682 hn h
      (advance 15682 16384 (fun _ => cert 15682 0 3 0 (1,0) [(5226,0)] (0,0) [(27325012,0),(0,0),(2,0)] (by decide +kernel) 0)
      (fun t _ => cert 32066 16384 16049 8192 (0,0) [(0,0),(0,0),(499,256),(0,0),(0,0),(6,0)] (1,0) [(2,0),(0,0),(123,64),(1,0),(3,0),(12,0),(0,0),(0,1),(34,0),(5,0),(2,0),(1,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 15698 hn h
      (advance 15698 16384 (fun _ => cert 15698 0 7 0 (1,0) [(2241,0),(0,0),(0,0)] (0,0) [(5029125,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 32082 16384 16025 8192 (1,0) [(1,0),(499,256),(0,0),(2,0),(0,0),(0,0)] (1,0) [(3,0),(124,64),(6,0),(0,0),(0,0),(7,0),(0,1),(0,0),(4,0),(3,0),(45,0),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 15794 hn h
      (advance 15794 16384 (fun _ => cert 15794 0 11 0 (0,0) [(1434,0),(0,0),(3,0)] (0,0) [(2061572,0),(0,0),(4,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 32178 16384 16073 8192 (2,0) [(1,0),(501,256),(2,0),(0,0),(0,0)] (14,0) [(3,0),(124,64),(0,0),(0,0),(30,0),(1,0),(0,1),(1,0),(7,0),(13,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 15810 hn h
      (advance 15810 16384 (fun _ => cert 15810 0 43 0 (12,0) [(366,0),(0,0),(1,0)] (1,0) [(135183,0),(1,0),(9,0),(0,0),(9,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 32194 16384 16081 8192 (0,0) [(1,0),(501,256),(0,0),(0,0),(6,0)] (0,0) [(3,0),(124,64),(0,0),(0,0),(2,0),(17,0),(0,1),(0,0),(9,0),(38,0),(8,0)] (by decide +kernel) t))
  · exact useClass n 16384 15818 hn h
      (advance 15818 16384 (fun _ => cert 15818 0 15 0 (5,0) [(1053,0),(0,0),(0,0)] (2,0) [(1112039,0),(0,0),(0,0),(3,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 32202 16384 16085 8192 (8,0) [(1,0),(501,256),(0,0),(0,0),(0,0)] (12,0) [(3,0),(124,64),(0,0),(0,0),(0,0),(0,0),(23,0),(0,0),(0,1),(281,0),(1,0)] (by decide +kernel) t))
  · exact useClass n 16384 15834 hn h
      (advance 15834 16384 (fun _ => cert 15834 0 31 0 (1,0) [(509,0),(0,0),(2,0),(1,0)] (6,0) [(260889,0),(2,0),(0,0),(0,0),(0,0),(0,0),(1,0),(0,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 32218 16384 16125 8192 (0,0) [(0,0),(0,0),(501,256),(0,0),(8,0),(0,0)] (0,0) [(2,0),(0,0),(124,64),(24,0),(0,0),(0,0),(1,0),(0,1),(0,0),(0,0),(2,0),(7,0),(69,0)] (by decide +kernel) t))
  · exact useClass n 16384 15922 hn h
      (advance 15922 16384 (fun _ => cert 15922 0 11 0 (3,0) [(1446,0),(1,0)] (0,0) [(2095123,0),(0,0),(0,0),(0,0),(18,0)] (by decide +kernel) 0)
      (advance 32306 16384 (fun _ => cert 32306 0 33 0 (30,0) [(977,0),(0,0)] (0,0) [(958380,0),(0,0),(1,0),(119,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 48690 16384 24329 8192 (2,0) [(1,0),(759,256),(2,0),(0,0),(0,0)] (1,0) [(3,0),(189,64),(126,0),(0,0),(0,1),(0,0),(44,0),(0,0),(3,0),(2,0),(2,0)] (by decide +kernel) t)))
  · exact useClass n 16384 15938 hn h
      (advance 15938 16384 (fun _ => cert 15938 0 11 0 (8,0) [(1447,0),(0,0)] (0,0) [(2099336,0),(0,0),(0,0),(3,0),(5,0)] (by decide +kernel) 0)
      (fun t _ => cert 32322 16384 16177 8192 (0,0) [(0,0),(0,0),(503,256),(0,0),(0,0),(6,0)] (25,0) [(2,0),(0,0),(124,64),(1,0),(3,0),(12,0),(0,0),(0,1),(21,0),(0,0),(1,0),(2,0),(0,0)] (by decide +kernel) t))

set_option maxHeartbeats 2000000 in
private theorem block36 (n : ℕ) (hn : 71 ≤ n) (h : n % 16384 ∈ ([15962,16202,16306] : List ℕ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact useClass n 16384 15962 hn h
      (advance 15962 16384 (fun _ => cert 15962 0 13 0 (0,0) [(1226,0),(0,0),(4,0)] (0,0) [(1507605,0),(4,0),(0,0),(0,0),(0,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 32346 16384 16189 8192 (0,0) [(0,0),(0,0),(503,256),(0,0),(8,0),(0,0)] (12,0) [(2,0),(0,0),(124,64),(0,0),(0,0),(4,0),(0,0),(7,0),(0,0),(0,1),(12,0),(40,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 16202 hn h
      (advance 16202 16384 (fun _ => cert 16202 0 13 0 (2,0) [(1245,0),(2,0)] (5,0) [(1553281,0),(0,0),(5,0),(1,0),(0,0)] (by decide +kernel) 0)
      (fun t _ => cert 32586 16384 16309 8192 (8,0) [(0,0),(0,0),(507,256),(0,0),(0,0),(0,0)] (2,0) [(2,0),(0,0),(125,64),(1,0),(9,0),(4,0),(0,0),(0,1),(5,0),(1,0),(68,0),(0,0),(0,0)] (by decide +kernel) t))
  · exact useClass n 16384 16306 hn h
      (advance 16306 16384 (fun _ => cert 16306 0 15 0 (13,0) [(1086,0)] (12,0) [(1181712,0),(0,0),(14,0)] (by decide +kernel) 0)
      (fun t _ => cert 32690 16384 16329 8192 (2,0) [(1,0),(509,256),(2,0),(0,0),(0,0)] (31,0) [(3,0),(126,64),(0,0),(0,0),(30,0),(1,0),(0,1),(0,0),(0,0),(118,0),(0,0)] (by decide +kernel) t))

def H1 : Prop := ∀ n : ℕ, 71 ≤ n → n % 32 = 2 →
    n % 18 ∉ [2] →
    n % 54 ∉ [26,6,36,12] →
    n % 108 ∉ [18,30,102] →
    n % 150 ∉ [68] →
    n % 162 ∉ [8] →
    n % 250 ∉ [78,98,128,142,168,188,208,218,10,170] →
    n % 250 ∉ [40,80,110,130,210] →
    n % 256 ∉ [34,114,130,146,210,226] →
    n % 392 ∉ [194,362] →
    n % 686 ∉ [10,12,24,80,124,128,234,250,284,348] →
    n % 686 ∉ [360,376,486,494,502,530,572,634,670,14] →
    n % 686 ∉ [28,280,336,574,630,56,84,112,322] →
    n % 864 ∉ [34,82,226,370,562,274,410,530,730,42] →
    n % 864 ∉ [162,594] →
    n % 2048 ∉ [10,26,274,322,354,610,650,674,762,770] →
    n % 2048 ∉ [890,962,1090,1122,1186,1194,1218,1322,1514,1538] →
    n % 2048 ∉ [1730,1802] →
    n % 16384 ∉ [1362,1522,1618,1794,2010,2266,2386,2498,2626,2754] →
    n % 16384 ∉ [2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] →
    n % 16384 ∉ [5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] →
    n % 16384 ∉ [6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] →
    n % 16384 ∉ [8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] →
    n % 16384 ∉ [9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] →
    n % 16384 ∉ [10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] →
    n % 16384 ∉ [12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] →
    n % 16384 ∉ [12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] →
    n % 16384 ∉ [14146,14154,14410,14418,14530,14674,14866,14930,15122,15378] →
    n % 16384 ∉ [15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j

def H2 : Prop := ∀ n : ℕ, 71 ≤ n → n % 32 = 10 →
    n % 18 ∉ [2] →
    n % 54 ∉ [26,6,36,12] →
    n % 108 ∉ [18,30,102] →
    n % 150 ∉ [68] →
    n % 162 ∉ [8] →
    n % 250 ∉ [78,98,128,142,168,188,208,218,10,170] →
    n % 250 ∉ [40,80,110,130,210] →
    n % 288 ∉ [10,50] →
    n % 392 ∉ [194,362] →
    n % 686 ∉ [10,12,24,80,124,128,234,250,284,348] →
    n % 686 ∉ [360,376,486,494,502,530,572,634,670,14] →
    n % 686 ∉ [28,280,336,574,630,56,84,112,322] →
    n % 800 ∉ [74,234,394,146,506] →
    n % 864 ∉ [34,82,226,370,562,274,410,530,730,42] →
    n % 1568 ∉ [74,346,794,1242,1466] →
    n % 2048 ∉ [10,26,274,322,354,610,650,674,762,770] →
    n % 2048 ∉ [890,962,1090,1122,1186,1194,1218,1322,1514,1538] →
    n % 2048 ∉ [1730,1802] →
    n % 2304 ∉ [26,1130,1850,562,754,826,2266] →
    n % 2592 ∉ [202,1562,1850] →
    n % 16384 ∉ [82,202,338,530,730,754,786,850,1010,1298] →
    n % 16384 ∉ [2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] →
    n % 16384 ∉ [4042,4058,4146,4434,4810,4882,4938,5082,5138,5146] →
    n % 16384 ∉ [5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] →
    n % 16384 ∉ [6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] →
    n % 16384 ∉ [6994,7146,7346,7474,7506,7858,7882,7930,7954,8266] →
    n % 16384 ∉ [8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] →
    n % 16384 ∉ [9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] →
    n % 16384 ∉ [10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] →
    n % 16384 ∉ [12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] →
    n % 16384 ∉ [12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] →
    n % 16384 ∉ [14146,14154,14410,14418,14530,14674,14866,14930,15122,15378] →
    n % 16384 ∉ [15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] →
    n % 16384 ∉ [15962,16202,16306] →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j

def H3 : Prop := ∀ n : ℕ, 71 ≤ n → n % 32 = 18 →
    n % 18 ∉ [2] →
    n % 54 ∉ [26,6,36,12] →
    n % 108 ∉ [18,30,102] →
    n % 150 ∉ [68] →
    n % 162 ∉ [8] →
    n % 250 ∉ [78,98,128,142,168,188,208,218,10,170] →
    n % 250 ∉ [40,80,110,130,210] →
    n % 256 ∉ [34,114,130,146,210,226] →
    n % 288 ∉ [10,50] →
    n % 392 ∉ [194,362] →
    n % 686 ∉ [10,12,24,80,124,128,234,250,284,348] →
    n % 686 ∉ [360,376,486,494,502,530,572,634,670,14] →
    n % 686 ∉ [28,280,336,574,630,56,84,112,322] →
    n % 800 ∉ [74,234,394,146,506] →
    n % 864 ∉ [34,82,226,370,562,274,410,530,730,42] →
    n % 864 ∉ [162,594] →
    n % 2048 ∉ [10,26,274,322,354,610,650,674,762,770] →
    n % 2304 ∉ [26,1130,1850,562,754,826,2266] →
    n % 16384 ∉ [82,202,338,530,730,754,786,850,1010,1298] →
    n % 16384 ∉ [1362,1522,1618,1794,2010,2266,2386,2498,2626,2754] →
    n % 16384 ∉ [2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] →
    n % 16384 ∉ [4042,4058,4146,4434,4810,4882,4938,5082,5138,5146] →
    n % 16384 ∉ [5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] →
    n % 16384 ∉ [6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] →
    n % 16384 ∉ [6994,7146,7346,7474,7506,7858,7882,7930,7954,8266] →
    n % 16384 ∉ [8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] →
    n % 16384 ∉ [9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] →
    n % 16384 ∉ [10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] →
    n % 16384 ∉ [12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] →
    n % 16384 ∉ [12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] →
    n % 16384 ∉ [14146,14154,14410,14418,14530,14674,14866,14930,15122,15378] →
    n % 16384 ∉ [15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] →
    n % 16384 ∉ [15962,16202,16306] →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j

def H4 : Prop := ∀ n : ℕ, 71 ≤ n → n % 32 = 26 →
    n % 18 ∉ [2] →
    n % 54 ∉ [26,6,36,12] →
    n % 108 ∉ [18,30,102] →
    n % 150 ∉ [68] →
    n % 162 ∉ [8] →
    n % 250 ∉ [78,98,128,142,168,188,208,218,10,170] →
    n % 250 ∉ [40,80,110,130,210] →
    n % 392 ∉ [194,362] →
    n % 686 ∉ [10,12,24,80,124,128,234,250,284,348] →
    n % 686 ∉ [360,376,486,494,502,530,572,634,670,14] →
    n % 686 ∉ [28,280,336,574,630,56,84,112,322] →
    n % 800 ∉ [74,234,394,146,506] →
    n % 864 ∉ [34,82,226,370,562,274,410,530,730,42] →
    n % 1568 ∉ [74,346,794,1242,1466] →
    n % 2048 ∉ [10,26,274,322,354,610,650,674,762,770] →
    n % 2048 ∉ [890,962,1090,1122,1186,1194,1218,1322,1514,1538] →
    n % 2304 ∉ [26,1130,1850,562,754,826,2266] →
    n % 2592 ∉ [202,1562,1850] →
    n % 16384 ∉ [82,202,338,530,730,754,786,850,1010,1298] →
    n % 16384 ∉ [1362,1522,1618,1794,2010,2266,2386,2498,2626,2754] →
    n % 16384 ∉ [2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] →
    n % 16384 ∉ [4042,4058,4146,4434,4810,4882,4938,5082,5138,5146] →
    n % 16384 ∉ [5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] →
    n % 16384 ∉ [6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] →
    n % 16384 ∉ [6994,7146,7346,7474,7506,7858,7882,7930,7954,8266] →
    n % 16384 ∉ [8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] →
    n % 16384 ∉ [9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] →
    n % 16384 ∉ [10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] →
    n % 16384 ∉ [12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] →
    n % 16384 ∉ [12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] →
    n % 16384 ∉ [15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] →
    n % 16384 ∉ [15962,16202,16306] →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd (n) j = 1 ∧ cfLen ((n)^2) (j^2) = 2*cfLen (n) j

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a336344_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n hn h8
  have cases32 : n % 32 = 2 ∨ n % 32 = 10 ∨ n % 32 = 18 ∨ n % 32 = 26 := by omega
  rcases cases32 with hr | hr | hr | hr
  · by_cases hblock0 : n % 18 ∈ ([2] : List ℕ)
    · exact block0 n hn hblock0
    by_cases hblock1 : n % 54 ∈ ([26,6,36,12] : List ℕ)
    · exact block1 n hn hblock1
    by_cases hblock2 : n % 108 ∈ ([18,30,102] : List ℕ)
    · exact block2 n hn hblock2
    by_cases hblock3 : n % 150 ∈ ([68] : List ℕ)
    · exact block3 n hn hblock3
    by_cases hblock4 : n % 162 ∈ ([8] : List ℕ)
    · exact block4 n hn hblock4
    by_cases hblock5 : n % 250 ∈ ([78,98,128,142,168,188,208,218,10,170] : List ℕ)
    · exact block5 n hn hblock5
    by_cases hblock6 : n % 250 ∈ ([40,80,110,130,210] : List ℕ)
    · exact block6 n hn hblock6
    by_cases hblock7 : n % 256 ∈ ([34,114,130,146,210,226] : List ℕ)
    · exact block7 n hn hblock7
    by_cases hblock9 : n % 392 ∈ ([194,362] : List ℕ)
    · exact block9 n hn hblock9
    by_cases hblock10 : n % 686 ∈ ([10,12,24,80,124,128,234,250,284,348] : List ℕ)
    · exact block10 n hn hblock10
    by_cases hblock11 : n % 686 ∈ ([360,376,486,494,502,530,572,634,670,14] : List ℕ)
    · exact block11 n hn hblock11
    by_cases hblock12 : n % 686 ∈ ([28,280,336,574,630,56,84,112,322] : List ℕ)
    · exact block12 n hn hblock12
    by_cases hblock14 : n % 864 ∈ ([34,82,226,370,562,274,410,530,730,42] : List ℕ)
    · exact block14 n hn hblock14
    by_cases hblock15 : n % 864 ∈ ([162,594] : List ℕ)
    · exact block15 n hn hblock15
    by_cases hblock17 : n % 2048 ∈ ([10,26,274,322,354,610,650,674,762,770] : List ℕ)
    · exact block17 n hn hblock17
    by_cases hblock18 : n % 2048 ∈ ([890,962,1090,1122,1186,1194,1218,1322,1514,1538] : List ℕ)
    · exact block18 n hn hblock18
    by_cases hblock19 : n % 2048 ∈ ([1730,1802] : List ℕ)
    · exact block19 n hn hblock19
    by_cases hblock23 : n % 16384 ∈ ([1362,1522,1618,1794,2010,2266,2386,2498,2626,2754] : List ℕ)
    · exact block23 n hn hblock23
    by_cases hblock24 : n % 16384 ∈ ([2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] : List ℕ)
    · exact block24 n hn hblock24
    by_cases hblock26 : n % 16384 ∈ ([5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] : List ℕ)
    · exact block26 n hn hblock26
    by_cases hblock27 : n % 16384 ∈ ([6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] : List ℕ)
    · exact block27 n hn hblock27
    by_cases hblock29 : n % 16384 ∈ ([8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] : List ℕ)
    · exact block29 n hn hblock29
    by_cases hblock30 : n % 16384 ∈ ([9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] : List ℕ)
    · exact block30 n hn hblock30
    by_cases hblock31 : n % 16384 ∈ ([10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] : List ℕ)
    · exact block31 n hn hblock31
    by_cases hblock32 : n % 16384 ∈ ([12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] : List ℕ)
    · exact block32 n hn hblock32
    by_cases hblock33 : n % 16384 ∈ ([12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] : List ℕ)
    · exact block33 n hn hblock33
    by_cases hblock34 : n % 16384 ∈ ([14146,14154,14410,14418,14530,14674,14866,14930,15122,15378] : List ℕ)
    · exact block34 n hn hblock34
    by_cases hblock35 : n % 16384 ∈ ([15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] : List ℕ)
    · exact block35 n hn hblock35
    exact h1 n hn hr hblock0 hblock1 hblock2 hblock3 hblock4 hblock5 hblock6 hblock7 hblock9 hblock10 hblock11 hblock12 hblock14 hblock15 hblock17 hblock18 hblock19 hblock23 hblock24 hblock26 hblock27 hblock29 hblock30 hblock31 hblock32 hblock33 hblock34 hblock35
  · by_cases hblock0 : n % 18 ∈ ([2] : List ℕ)
    · exact block0 n hn hblock0
    by_cases hblock1 : n % 54 ∈ ([26,6,36,12] : List ℕ)
    · exact block1 n hn hblock1
    by_cases hblock2 : n % 108 ∈ ([18,30,102] : List ℕ)
    · exact block2 n hn hblock2
    by_cases hblock3 : n % 150 ∈ ([68] : List ℕ)
    · exact block3 n hn hblock3
    by_cases hblock4 : n % 162 ∈ ([8] : List ℕ)
    · exact block4 n hn hblock4
    by_cases hblock5 : n % 250 ∈ ([78,98,128,142,168,188,208,218,10,170] : List ℕ)
    · exact block5 n hn hblock5
    by_cases hblock6 : n % 250 ∈ ([40,80,110,130,210] : List ℕ)
    · exact block6 n hn hblock6
    by_cases hblock8 : n % 288 ∈ ([10,50] : List ℕ)
    · exact block8 n hn hblock8
    by_cases hblock9 : n % 392 ∈ ([194,362] : List ℕ)
    · exact block9 n hn hblock9
    by_cases hblock10 : n % 686 ∈ ([10,12,24,80,124,128,234,250,284,348] : List ℕ)
    · exact block10 n hn hblock10
    by_cases hblock11 : n % 686 ∈ ([360,376,486,494,502,530,572,634,670,14] : List ℕ)
    · exact block11 n hn hblock11
    by_cases hblock12 : n % 686 ∈ ([28,280,336,574,630,56,84,112,322] : List ℕ)
    · exact block12 n hn hblock12
    by_cases hblock13 : n % 800 ∈ ([74,234,394,146,506] : List ℕ)
    · exact block13 n hn hblock13
    by_cases hblock14 : n % 864 ∈ ([34,82,226,370,562,274,410,530,730,42] : List ℕ)
    · exact block14 n hn hblock14
    by_cases hblock16 : n % 1568 ∈ ([74,346,794,1242,1466] : List ℕ)
    · exact block16 n hn hblock16
    by_cases hblock17 : n % 2048 ∈ ([10,26,274,322,354,610,650,674,762,770] : List ℕ)
    · exact block17 n hn hblock17
    by_cases hblock18 : n % 2048 ∈ ([890,962,1090,1122,1186,1194,1218,1322,1514,1538] : List ℕ)
    · exact block18 n hn hblock18
    by_cases hblock19 : n % 2048 ∈ ([1730,1802] : List ℕ)
    · exact block19 n hn hblock19
    by_cases hblock20 : n % 2304 ∈ ([26,1130,1850,562,754,826,2266] : List ℕ)
    · exact block20 n hn hblock20
    by_cases hblock21 : n % 2592 ∈ ([202,1562,1850] : List ℕ)
    · exact block21 n hn hblock21
    by_cases hblock22 : n % 16384 ∈ ([82,202,338,530,730,754,786,850,1010,1298] : List ℕ)
    · exact block22 n hn hblock22
    by_cases hblock24 : n % 16384 ∈ ([2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] : List ℕ)
    · exact block24 n hn hblock24
    by_cases hblock25 : n % 16384 ∈ ([4042,4058,4146,4434,4810,4882,4938,5082,5138,5146] : List ℕ)
    · exact block25 n hn hblock25
    by_cases hblock26 : n % 16384 ∈ ([5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] : List ℕ)
    · exact block26 n hn hblock26
    by_cases hblock27 : n % 16384 ∈ ([6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] : List ℕ)
    · exact block27 n hn hblock27
    by_cases hblock28 : n % 16384 ∈ ([6994,7146,7346,7474,7506,7858,7882,7930,7954,8266] : List ℕ)
    · exact block28 n hn hblock28
    by_cases hblock29 : n % 16384 ∈ ([8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] : List ℕ)
    · exact block29 n hn hblock29
    by_cases hblock30 : n % 16384 ∈ ([9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] : List ℕ)
    · exact block30 n hn hblock30
    by_cases hblock31 : n % 16384 ∈ ([10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] : List ℕ)
    · exact block31 n hn hblock31
    by_cases hblock32 : n % 16384 ∈ ([12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] : List ℕ)
    · exact block32 n hn hblock32
    by_cases hblock33 : n % 16384 ∈ ([12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] : List ℕ)
    · exact block33 n hn hblock33
    by_cases hblock34 : n % 16384 ∈ ([14146,14154,14410,14418,14530,14674,14866,14930,15122,15378] : List ℕ)
    · exact block34 n hn hblock34
    by_cases hblock35 : n % 16384 ∈ ([15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] : List ℕ)
    · exact block35 n hn hblock35
    by_cases hblock36 : n % 16384 ∈ ([15962,16202,16306] : List ℕ)
    · exact block36 n hn hblock36
    exact h2 n hn hr hblock0 hblock1 hblock2 hblock3 hblock4 hblock5 hblock6 hblock8 hblock9 hblock10 hblock11 hblock12 hblock13 hblock14 hblock16 hblock17 hblock18 hblock19 hblock20 hblock21 hblock22 hblock24 hblock25 hblock26 hblock27 hblock28 hblock29 hblock30 hblock31 hblock32 hblock33 hblock34 hblock35 hblock36
  · by_cases hblock0 : n % 18 ∈ ([2] : List ℕ)
    · exact block0 n hn hblock0
    by_cases hblock1 : n % 54 ∈ ([26,6,36,12] : List ℕ)
    · exact block1 n hn hblock1
    by_cases hblock2 : n % 108 ∈ ([18,30,102] : List ℕ)
    · exact block2 n hn hblock2
    by_cases hblock3 : n % 150 ∈ ([68] : List ℕ)
    · exact block3 n hn hblock3
    by_cases hblock4 : n % 162 ∈ ([8] : List ℕ)
    · exact block4 n hn hblock4
    by_cases hblock5 : n % 250 ∈ ([78,98,128,142,168,188,208,218,10,170] : List ℕ)
    · exact block5 n hn hblock5
    by_cases hblock6 : n % 250 ∈ ([40,80,110,130,210] : List ℕ)
    · exact block6 n hn hblock6
    by_cases hblock7 : n % 256 ∈ ([34,114,130,146,210,226] : List ℕ)
    · exact block7 n hn hblock7
    by_cases hblock8 : n % 288 ∈ ([10,50] : List ℕ)
    · exact block8 n hn hblock8
    by_cases hblock9 : n % 392 ∈ ([194,362] : List ℕ)
    · exact block9 n hn hblock9
    by_cases hblock10 : n % 686 ∈ ([10,12,24,80,124,128,234,250,284,348] : List ℕ)
    · exact block10 n hn hblock10
    by_cases hblock11 : n % 686 ∈ ([360,376,486,494,502,530,572,634,670,14] : List ℕ)
    · exact block11 n hn hblock11
    by_cases hblock12 : n % 686 ∈ ([28,280,336,574,630,56,84,112,322] : List ℕ)
    · exact block12 n hn hblock12
    by_cases hblock13 : n % 800 ∈ ([74,234,394,146,506] : List ℕ)
    · exact block13 n hn hblock13
    by_cases hblock14 : n % 864 ∈ ([34,82,226,370,562,274,410,530,730,42] : List ℕ)
    · exact block14 n hn hblock14
    by_cases hblock15 : n % 864 ∈ ([162,594] : List ℕ)
    · exact block15 n hn hblock15
    by_cases hblock17 : n % 2048 ∈ ([10,26,274,322,354,610,650,674,762,770] : List ℕ)
    · exact block17 n hn hblock17
    by_cases hblock20 : n % 2304 ∈ ([26,1130,1850,562,754,826,2266] : List ℕ)
    · exact block20 n hn hblock20
    by_cases hblock22 : n % 16384 ∈ ([82,202,338,530,730,754,786,850,1010,1298] : List ℕ)
    · exact block22 n hn hblock22
    by_cases hblock23 : n % 16384 ∈ ([1362,1522,1618,1794,2010,2266,2386,2498,2626,2754] : List ℕ)
    · exact block23 n hn hblock23
    by_cases hblock24 : n % 16384 ∈ ([2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] : List ℕ)
    · exact block24 n hn hblock24
    by_cases hblock25 : n % 16384 ∈ ([4042,4058,4146,4434,4810,4882,4938,5082,5138,5146] : List ℕ)
    · exact block25 n hn hblock25
    by_cases hblock26 : n % 16384 ∈ ([5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] : List ℕ)
    · exact block26 n hn hblock26
    by_cases hblock27 : n % 16384 ∈ ([6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] : List ℕ)
    · exact block27 n hn hblock27
    by_cases hblock28 : n % 16384 ∈ ([6994,7146,7346,7474,7506,7858,7882,7930,7954,8266] : List ℕ)
    · exact block28 n hn hblock28
    by_cases hblock29 : n % 16384 ∈ ([8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] : List ℕ)
    · exact block29 n hn hblock29
    by_cases hblock30 : n % 16384 ∈ ([9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] : List ℕ)
    · exact block30 n hn hblock30
    by_cases hblock31 : n % 16384 ∈ ([10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] : List ℕ)
    · exact block31 n hn hblock31
    by_cases hblock32 : n % 16384 ∈ ([12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] : List ℕ)
    · exact block32 n hn hblock32
    by_cases hblock33 : n % 16384 ∈ ([12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] : List ℕ)
    · exact block33 n hn hblock33
    by_cases hblock34 : n % 16384 ∈ ([14146,14154,14410,14418,14530,14674,14866,14930,15122,15378] : List ℕ)
    · exact block34 n hn hblock34
    by_cases hblock35 : n % 16384 ∈ ([15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] : List ℕ)
    · exact block35 n hn hblock35
    by_cases hblock36 : n % 16384 ∈ ([15962,16202,16306] : List ℕ)
    · exact block36 n hn hblock36
    exact h3 n hn hr hblock0 hblock1 hblock2 hblock3 hblock4 hblock5 hblock6 hblock7 hblock8 hblock9 hblock10 hblock11 hblock12 hblock13 hblock14 hblock15 hblock17 hblock20 hblock22 hblock23 hblock24 hblock25 hblock26 hblock27 hblock28 hblock29 hblock30 hblock31 hblock32 hblock33 hblock34 hblock35 hblock36
  · by_cases hblock0 : n % 18 ∈ ([2] : List ℕ)
    · exact block0 n hn hblock0
    by_cases hblock1 : n % 54 ∈ ([26,6,36,12] : List ℕ)
    · exact block1 n hn hblock1
    by_cases hblock2 : n % 108 ∈ ([18,30,102] : List ℕ)
    · exact block2 n hn hblock2
    by_cases hblock3 : n % 150 ∈ ([68] : List ℕ)
    · exact block3 n hn hblock3
    by_cases hblock4 : n % 162 ∈ ([8] : List ℕ)
    · exact block4 n hn hblock4
    by_cases hblock5 : n % 250 ∈ ([78,98,128,142,168,188,208,218,10,170] : List ℕ)
    · exact block5 n hn hblock5
    by_cases hblock6 : n % 250 ∈ ([40,80,110,130,210] : List ℕ)
    · exact block6 n hn hblock6
    by_cases hblock9 : n % 392 ∈ ([194,362] : List ℕ)
    · exact block9 n hn hblock9
    by_cases hblock10 : n % 686 ∈ ([10,12,24,80,124,128,234,250,284,348] : List ℕ)
    · exact block10 n hn hblock10
    by_cases hblock11 : n % 686 ∈ ([360,376,486,494,502,530,572,634,670,14] : List ℕ)
    · exact block11 n hn hblock11
    by_cases hblock12 : n % 686 ∈ ([28,280,336,574,630,56,84,112,322] : List ℕ)
    · exact block12 n hn hblock12
    by_cases hblock13 : n % 800 ∈ ([74,234,394,146,506] : List ℕ)
    · exact block13 n hn hblock13
    by_cases hblock14 : n % 864 ∈ ([34,82,226,370,562,274,410,530,730,42] : List ℕ)
    · exact block14 n hn hblock14
    by_cases hblock16 : n % 1568 ∈ ([74,346,794,1242,1466] : List ℕ)
    · exact block16 n hn hblock16
    by_cases hblock17 : n % 2048 ∈ ([10,26,274,322,354,610,650,674,762,770] : List ℕ)
    · exact block17 n hn hblock17
    by_cases hblock18 : n % 2048 ∈ ([890,962,1090,1122,1186,1194,1218,1322,1514,1538] : List ℕ)
    · exact block18 n hn hblock18
    by_cases hblock20 : n % 2304 ∈ ([26,1130,1850,562,754,826,2266] : List ℕ)
    · exact block20 n hn hblock20
    by_cases hblock21 : n % 2592 ∈ ([202,1562,1850] : List ℕ)
    · exact block21 n hn hblock21
    by_cases hblock22 : n % 16384 ∈ ([82,202,338,530,730,754,786,850,1010,1298] : List ℕ)
    · exact block22 n hn hblock22
    by_cases hblock23 : n % 16384 ∈ ([1362,1522,1618,1794,2010,2266,2386,2498,2626,2754] : List ℕ)
    · exact block23 n hn hblock23
    by_cases hblock24 : n % 16384 ∈ ([2762,2778,2898,3146,3154,3346,3466,3634,3650,3722] : List ℕ)
    · exact block24 n hn hblock24
    by_cases hblock25 : n % 16384 ∈ ([4042,4058,4146,4434,4810,4882,4938,5082,5138,5146] : List ℕ)
    · exact block25 n hn hblock25
    by_cases hblock26 : n % 16384 ∈ ([5322,5394,5426,5458,5594,5650,5658,5850,5906,6338] : List ℕ)
    · exact block26 n hn hblock26
    by_cases hblock27 : n % 16384 ∈ ([6362,6474,6482,6618,6722,6746,6850,6858,6962,6978] : List ℕ)
    · exact block27 n hn hblock27
    by_cases hblock28 : n % 16384 ∈ ([6994,7146,7346,7474,7506,7858,7882,7930,7954,8266] : List ℕ)
    · exact block28 n hn hblock28
    by_cases hblock29 : n % 16384 ∈ ([8450,8538,8570,8650,9138,9274,9546,9610,9690,9746] : List ℕ)
    · exact block29 n hn hblock29
    by_cases hblock30 : n % 16384 ∈ ([9802,10074,10178,10258,10434,10482,10498,10650,10698,10770] : List ℕ)
    · exact block30 n hn hblock30
    by_cases hblock31 : n % 16384 ∈ ([10834,10994,11250,11266,11274,11522,11586,11610,11738,12058] : List ℕ)
    · exact block31 n hn hblock31
    by_cases hblock32 : n % 16384 ∈ ([12074,12082,12290,12354,12370,12490,12546,12698,12786,12802] : List ℕ)
    · exact block32 n hn hblock32
    by_cases hblock33 : n % 16384 ∈ ([12874,12882,13394,13402,13530,13570,13738,13762,13906,13994] : List ℕ)
    · exact block33 n hn hblock33
    by_cases hblock35 : n % 16384 ∈ ([15434,15602,15682,15698,15794,15810,15818,15834,15922,15938] : List ℕ)
    · exact block35 n hn hblock35
    by_cases hblock36 : n % 16384 ∈ ([15962,16202,16306] : List ℕ)
    · exact block36 n hn hblock36
    exact h4 n hn hr hblock0 hblock1 hblock2 hblock3 hblock4 hblock5 hblock6 hblock9 hblock10 hblock11 hblock12 hblock13 hblock14 hblock16 hblock17 hblock18 hblock20 hblock21 hblock22 hblock23 hblock24 hblock25 hblock26 hblock27 hblock28 hblock29 hblock30 hblock31 hblock32 hblock33 hblock35 hblock36

end OMA.R_oeis_a336344_R1_H2_R1_H1_R1
