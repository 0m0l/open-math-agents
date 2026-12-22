/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Jakeybakeypants (upstream commit e9b0324150a1e368ab9f6ac2b47c38313ff40fb0).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a179777.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a179777

open OMA.S_oeis_a179777
namespace Solve179777

abbrev T := BinaryTree Unit
abbrev z : T := .nil
abbrev b (l r : T) : T := .node () l r
abbrev j := b z z

def forkAux : ℕ → T → T
  | 0, t => t
  | _+1, .nil => .nil
  | k+1, .node _ .nil c => b (forkAux k c) z
  | k+1, .node _ (.node _ .nil d) c => b z (forkAux k (b d c))
  | k+1, .node _ (.node _ (.node u x y) d) c =>
      b (forkAux k (b d c)) (forkAux k (.node u x y))

abbrev F (t : T) := forkAux (sizeOf t) t
abbrev G (t : T) := F (b t z)
abbrev H (t : T) := G (F t)

def wt : T → ℕ
  | .nil => 0
  | .node _ l r => wt l + wt r + 1

lemma sz (l r : T) : sizeOf (b l r) = sizeOf l + sizeOf r + 2 := by
  simp [b, Nat.add_comm, Nat.add_assoc]

lemma stable (k m : ℕ) (t : T) (hk : sizeOf t ≤ k) (hm : sizeOf t ≤ m) :
    forkAux k t = forkAux m t := by
  induction k generalizing m t with
  | zero =>
    cases t <;> simp [BinaryTree.nil.sizeOf_spec, BinaryTree.node.sizeOf_spec] at hk
  | succ k ih =>
    cases m with
    | zero =>
      cases t <;> simp [BinaryTree.nil.sizeOf_spec, BinaryTree.node.sizeOf_spec] at hm
    | succ m =>
      cases t with
      | nil => rfl
      | node u l c =>
        cases u
        cases l with
        | nil =>
          simp only [forkAux]
          rw [ih m c] <;> simp [BinaryTree.node.sizeOf_spec] at hk hm ⊢ <;> omega
        | node u a d =>
          cases u
          cases a with
          | nil =>
            simp only [forkAux]
            rw [ih m (b d c)] <;> simp [b, BinaryTree.node.sizeOf_spec] at hk hm ⊢ <;> omega
          | node u x y =>
            simp only [forkAux]
            rw [ih m (b d c), ih m (.node u x y)] <;>
              simp [b, BinaryTree.node.sizeOf_spec] at hk hm ⊢ <;> omega

lemma wtF (t : T) : wt (F t) = wt t := by
  suffices ∀ k : ℕ, wt (forkAux k t) = wt t by exact this _
  intro k
  fun_induction forkAux k t <;> simp [wt, b, *] <;> omega

lemma wtG (t : T) : wt (G t) = wt t + 1 := by
  change wt (F (b t z)) = _
  rw [wtF]
  rfl

lemma bn (l r : T) : b l r ≠ z := by simp [b, z]

lemma wt0 (u : T) (h : 0 < wt u) : u ≠ z := by
  intro e
  subst u
  exact Nat.lt_irrefl 0 h

lemma Fn {t : T} (h : t ≠ z) : F t ≠ z := by
  intro e
  have h0 : wt t = 0 := (wtF t).symm.trans (congrArg wt e)
  cases t with
  | nil => exact h rfl
  | node u l r => simp [wt] at h0

lemma Gn (t : T) : G t ≠ z := Fn (bn _ _)

lemma F0 (c : T) : F (b z c) = b (F c) z := by
  have hk : sizeOf (b z c) = (sizeOf z + sizeOf c + 1) + 1 := by rw [sz]
  unfold F
  rw [hk, forkAux, stable (sizeOf z + sizeOf c + 1) (sizeOf c) c (by omega) (le_refl _)]

lemma F1 (d c : T) : F (b (b z d) c) = b z (F (b d c)) := by
  let k := sizeOf (b d c) + sizeOf z + 1
  have hk : sizeOf (b (b z d) c) = k + 1 := by simp only [k, sz]; omega
  unfold F
  rw [hk, forkAux, stable k (sizeOf (b d c)) (b d c) (by dsimp [k]; omega) (le_refl _)]

lemma F2 (a d c : T) (ha : a ≠ z) : F (b (b a d) c) = b (F (b d c)) (F a) := by
  let k := sizeOf (b d c) + sizeOf a + 1
  have hk : sizeOf (b (b a d) c) = k + 1 := by simp only [k, sz]; omega
  have h1 : sizeOf (b d c) ≤ k := by dsimp [k]; omega
  have h2 : sizeOf a ≤ k := by dsimp [k]; omega
  cases a with
  | nil => exact (ha rfl).elim
  | node u x y =>
      unfold F
      rw [hk, forkAux, stable k _ (b d c) h1 (le_refl _),
        stable k _ (.node u x y) h2 (le_refl _)]

lemma Gz : G z = j := rfl
lemma G0 (c : T) : G (b z c) = b z (G c) := F1 c z
lemma G1 (a c : T) (ha : a ≠ z) : G (b a c) = b (G c) (F a) := F2 a c z ha

lemma H0 (c : T) (hc : c ≠ z) : H (b z c) = b j (F (F c)) := by
  change G (F (b z c)) = _
  rw [F0, G1 _ _ (Fn hc), Gz]

lemma H1 (c : T) : H (b j c) = b z (H (b z c)) := by
  change G (F (b (b z z) c)) = _
  rw [F1, G0]

abbrev special (u : T) := b z (b j (b (b u j) j))

lemma special_step (u : T) (hu : u ≠ z) : ∃ v, v ≠ z ∧ H (H (special u)) = special v := by
  let d := b (b u j) j
  let p := b z (b j z)
  change ∃ v, v ≠ z ∧ H (H (b z (b j d))) = special v
  rw [H0 _ (bn _ _), H1, H0 _ (Fn (Fn (bn j d)))]
  have htwo (x : T) : F (F (b j x)) = b (G (F x)) z := by
    change F (F (b (b z z) x)) = _
    rw [F1, F0, F0]
  have hd : F d = b p (F u) := by
    change F (b (b u j) j) = _
    rw [F2 _ _ _ hu]
    rfl
  have hp : G (F p) = b j (b j z) := rfl
  have hh : G (G (F d)) = b (b j (b j z)) (F (G (F u))) := by
    rw [hd, G1 _ _ (bn z (b j z)), G1 _ _ (Gn _), hp]
  refine ⟨b (F (F (G (F u)))) z, bn _ _, ?_⟩
  rw [htwo]
  change b z (b j (F (G (G (F d))))) = _
  rw [hh, F2 j (b j z) _ (bn _ _), F2 j z _ (bn _ _), F0]
  rfl

def rowTree : ℕ → T
  | 0 => z
  | q+1 => if q = 0 then b z (b j z) else b (F (rowTree q)) z

def pre : T → List ℕ
  | .nil => [0]
  | .node _ l r => 1 :: (pre l ++ pre r)

def dy : T → List ℕ
  | .nil => []
  | .node _ l r => 1 :: (dy l ++ 0 :: dy r)

def mir : T → T
  | .nil => z
  | .node _ l r => b (mir r) (mir l)

def flag : T → ℕ
  | .nil => 0
  | .node _ _ _ => 1

def quad : T → List ℕ
  | .nil => []
  | .node _ l r => flag l :: flag r :: (quad l ++ quad r)

lemma mirn (t : T) (h : t ≠ z) : mir t ≠ z := by
  cases t with
  | nil => exact (h rfl).elim
  | node u l r => exact bn _ _

lemma mirinv (t : T) : mir (mir t) = t := by
  induction t with
  | nil => rfl
  | node u l r hl hr =>
    cases u
    change b (mir (mir l)) (mir (mir r)) = b l r
    rw [hl, hr]

lemma flagone (t : T) (h : t ≠ z) : flag t = 1 := by
  cases t with
  | nil => exact (h rfl).elim
  | node => rfl

lemma quadF (l r : T) : quad (mir (F (b l r))) = (dy l ++ 0 :: dy r) ++ [0] := by
  cases l with
  | nil =>
    cases r with
    | nil => rfl
    | node u x y =>
      cases u
      rw [F0]
      change 0 :: flag (mir (F (b x y))) :: ([] ++ quad (mir (F (b x y)))) = _
      rw [flagone _ (mirn _ (Fn (bn _ _))), List.nil_append, quadF x y]
      rfl
  | node u a d =>
    cases u
    cases a with
    | nil =>
      rw [F1]
      change flag (mir (F (b d r))) :: 0 :: (quad (mir (F (b d r))) ++ []) = _
      rw [flagone _ (mirn _ (Fn (bn _ _))), List.append_nil, quadF d r]
      rfl
    | node u x y =>
      cases u
      rw [F2 _ _ _ (bn _ _)]
      change flag (mir (F (b x y))) :: flag (mir (F (b d r))) ::
        (quad (mir (F (b x y))) ++ quad (mir (F (b d r)))) = _
      rw [flagone _ (mirn _ (Fn (bn _ _))), flagone _ (mirn _ (Fn (bn _ _))), quadF x y, quadF d r]
      simp [dy, List.append_assoc]
termination_by sizeOf l + sizeOf r
decreasing_by all_goals simp_wf <;> omega

abbrev push (n d : ℕ) := 2*n+d
def put (n : ℕ) (s : List ℕ) := s.foldl push n
abbrev enc (s : List ℕ) := put 0 s
abbrev P (t : T) : ℕ × ℕ := (enc (pre t), (pre t).length)

lemma putcons (n a : ℕ) (s : List ℕ) : put n (a::s) = put (push n a) s := rfl
lemma putapp (n : ℕ) (s t : List ℕ) : put n (s++t) = put (put n s) t := List.foldl_append

lemma val (s : List ℕ) (n : ℕ) : put n s = n * 2^s.length + enc s := by
  induction s generalizing n with
  | nil => simp [put]
  | cons a s ih =>
    simp only [putcons, List.length_cons]
    rw [ih (push n a), show push 0 a = a by simp [push], ih a, pow_succ]
    simp only [push]
    ring

lemma pre_dy (t : T) : pre t = dy t ++ [0] := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr => simp [pre, dy, ihl, ihr, List.append_assoc]

lemma preNode (l r : T) : P (b l r) =
    (2^((P l).2+(P r).2) + (P l).1*2^(P r).2 + (P r).1, 1+(P l).2+(P r).2) := by
  change (put 1 (pre l ++ pre r), (1 :: (pre l ++ pre r)).length) = _
  simp only [putapp, List.length_cons, List.length_append]
  rw [val (pre r), val (pre l), pow_add]
  apply Prod.ext
  · dsimp only; ring
  · dsimp only; omega

lemma rstep (p d : ℕ) (s : List (ℕ × ℕ)) (hd : d < 2) (hp : 0 < push p d) :
    tbA057163Aux (push p d) s =
    if d = 0 then tbA057163Aux p ((0,1)::s) else
      match s with
      | (lt,ls)::(rt,rs)::ss => tbA057163Aux p ((2^(ls+rs)+rt*2^ls+lt,1+ls+rs)::ss)
      | _ => 0 := by
  let expr (n : ℕ) := if n % 2 = 0 then tbA057163Aux (n/2) ((0,1)::s) else
    match s with
    | (lt,ls)::(rt,rs)::ss => tbA057163Aux (n/2) ((2^(ls+rs)+rt*2^ls+lt,1+ls+rs)::ss)
    | _ => 0
  have hm : push p d % 2 = d := by unfold push; omega
  have hh : push p d / 2 = p := by unfold push; omega
  obtain ⟨k,hk⟩ : ∃ k, push p d = k + 1 := ⟨push p d - 1, by omega⟩
  have he : tbA057163Aux (k+1) s = expr (k+1) := by
    rw [tbA057163Aux.eq_def]
    rcases s with _|⟨⟨_,_⟩,_|⟨⟨_,_⟩,_⟩⟩ <;> rfl
  rw [← hk] at he
  unfold expr at he
  rwa [hm, hh] at he

lemma ppos (p : ℕ) (s : List ℕ) (h : 0 < p) : 0 < put p s := by
  rw [val]
  have := Nat.two_pow_pos s.length
  positivity

lemma reflectAux (t : T) (p : ℕ) (s : List (ℕ × ℕ)) (hp : 0 < p ∨ t ≠ z) :
    tbA057163Aux (put p (pre t)) s = tbA057163Aux p (P (mir t)::s) := by
  induction t generalizing p s with
  | nil =>
    have hpos : 0 < push p 0 := by
      rcases hp with h|h
      · unfold push
        omega
      · exact (h rfl).elim
    change tbA057163Aux (push p 0) s = tbA057163Aux p ((0,1)::s)
    rw [rstep p 0 s (by omega) hpos, if_pos rfl]
  | node u l r ihl ihr =>
    change tbA057163Aux (put p (1 :: pre l ++ pre r)) s = tbA057163Aux p (P (b (mir r) (mir l))::s)
    simp only [putcons, putapp]
    have hpos : 0 < push p 1 := by unfold push; omega
    rw [ihr _ _ (Or.inl (ppos _ _ hpos)), ihl _ _ (Or.inl hpos), rstep p 1 _ (by omega) hpos]
    simp only [one_ne_zero, if_false, preNode, Nat.add_comm (P (mir l)).2 (P (mir r)).2, Nat.add_assoc]

lemma dypos (t : T) (ht : t ≠ z) : 0 < enc (dy t) := by
  cases t with
  | nil => exact (ht rfl).elim
  | node u l r => exact ppos 1 _ (by omega)

lemma halfPre (t : T) : (P t).1 / 2 = enc (dy t) := by
  change put 0 (pre t) / 2 = _
  rw [pre_dy, putapp]
  change push (enc (dy t)) 0 / 2 = _
  unfold push
  omega

lemma reflect (t : T) (ht : t ≠ z) : tbA057163 (enc (dy t)) = enc (dy (mir t)) := by
  have h := reflectAux t 0 [] (Or.inr ht)
  rw [pre_dy, putapp] at h
  change tbA057163Aux (push (enc (dy t)) 0) [] = _ at h
  have hn := dypos t ht
  rw [rstep _ 0 _ (by omega) (by unfold push; omega), if_pos rfl] at h
  rw [tbA057163, h, tbA057163Aux]
  exact halfPre _

abbrev pushQ (n a c : ℕ) := push (push n a) c

lemma qstep (p a c : ℕ) (s : List (ℕ × ℕ)) (hp : 0 < p) (ha : a < 2) (hc : c < 2) :
    tbA082356Aux (pushQ p a c) s =
    match 2*a+c, s with
    | 0, rest => tbA082356Aux p ((4,3)::rest)
    | 1, (rt,rs)::rest => tbA082356Aux p ((2^(1+rs)+rt,2+rs)::rest)
    | 2, (lt,ls)::rest => tbA082356Aux p ((2^(ls+1)+lt*2,ls+2)::rest)
    | 3, (lt,ls)::(rt,rs)::rest => tbA082356Aux p ((2^(ls+rs)+lt*2^rs+rt,1+ls+rs)::rest)
    | _, _ => 0 := by
  have hn : ¬ pushQ p a c ≤ 2 := by unfold pushQ push; omega
  have hm : pushQ p a c % 4 = 2*a+c := by unfold pushQ push; omega
  have hh : pushQ p a c / 4 = p := by unfold pushQ push; omega
  rw [tbA082356Aux.eq_def, if_neg hn, hm, hh]
  interval_cases a <;> interval_cases c <;> rcases s with _|⟨⟨_,_⟩,_|⟨⟨_,_⟩,_⟩⟩ <;> rfl

lemma flaglt (t : T) : flag t < 2 := by cases t <;> simp [flag]
def stk (t : T) (s : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match t with
  | .nil => s
  | .node _ _ _ => P t :: s

lemma quadJoin (p : ℕ) (l r : T) (s : List (ℕ × ℕ)) (hp : 0 < p) :
    tbA082356Aux (pushQ p (flag l) (flag r)) (stk l (stk r s)) =
      tbA082356Aux p (P (b l r)::s) := by
  rw [qstep _ _ _ _ hp (flaglt _) (flaglt _), preNode]
  cases l with
  | nil =>
    cases r with
    | nil => rfl
    | node u x y =>
      let a := P (.node u x y)
      change tbA082356Aux p ((2^(1+a.2)+a.1,2+a.2)::s) =
        tbA082356Aux p ((2^(1+a.2)+0*2^a.2+a.1,2+a.2)::s)
      rw [Nat.zero_mul, Nat.add_zero]
  | node u x y =>
    cases r with
    | nil =>
      let a := P (.node u x y)
      change tbA082356Aux p ((2^(a.2+1)+a.1*2,a.2+2)::s) =
        tbA082356Aux p ((2^(a.2+1)+a.1*2^1+0,1+a.2+1)::s)
      rw [show 1+a.2+1=a.2+2 by omega, pow_one]
      rfl
    | node => rfl

lemma quadAux (t : T) (p : ℕ) (s : List (ℕ × ℕ)) (hp : 0 < p) :
    tbA082356Aux (put p (quad t)) s = tbA082356Aux p (stk t s) := by
  induction t generalizing p s with
  | nil => rfl
  | node u l r ihl ihr =>
    have hpos : 0 < pushQ p (flag l) (flag r) := by unfold pushQ push; omega
    cases u
    change tbA082356Aux (put p (flag l :: flag r :: (quad l ++ quad r))) s = _
    simp only [putcons, putapp]
    rw [ihr _ _ (ppos _ _ hpos), ihl _ _ hpos]
    exact quadJoin p l r s hp

lemma quadConv (t u : T) (hu : u ≠ z) (hqu : quad u = (dy t ++ [0]) ++ [0]) :
    tbA082356 (enc (dy (b t z))) = enc (dy u) := by
  have ha := quadAux u 1 [] (by omega)
  rw [hqu, putapp, putapp] at ha
  change tbA082356Aux (pushQ (put 1 (dy t)) 0 0) [] = _ at ha
  rw [qstep _ _ _ _ (ppos 1 _ (by omega)) (by omega) (by omega)] at ha
  have hs : stk u [] = [P u] := by cases u <;> first | rfl | exact (hu rfl).elim
  rw [hs] at ha
  have hd : tbA082356Aux 1 [P u] = (P u).1 / 2 := by rw [tbA082356Aux.eq_def]; rfl
  change tbA082356Aux (put 1 (dy t)) [(4,3)] = _ at ha
  rw [hd, halfPre] at ha
  have hn : enc (dy (b t z)) ≠ 0 := (dypos _ (bn _ _)).ne'
  rw [tbA082356, if_neg hn]
  have hhalf : enc (dy (b t z)) / 2 = put 1 (dy t) := by
    change put 1 (dy t ++ [0]) / 2 = _
    rw [putapp]
    change push (put 1 (dy t)) 0 / 2 = _
    unfold push
    omega
  rw [hhalf, ha]

lemma dyDigits (t : T) : ∀ x ∈ dy t, x < 2 := by
  induction t with
  | nil => simp [dy]
  | node u l r ihl ihr =>
    intro x hx
    simp only [dy, List.mem_cons, List.mem_append] at hx
    rcases hx with h|h|h|h
    · omega
    · exact ihl _ h
    · omega
    · exact ihr _ h

lemma bound (s : List ℕ) (h : ∀ x ∈ s, x < 2) : enc s < 2^s.length := by
  induction s with
  | nil => decide
  | cons a s ih =>
    have ha := h a (by simp)
    have hh := ih (fun x hx => h x (by simp [hx]))
    change put 0 (a::s) < _
    rw [putcons, show push 0 a = a by simp [push], val, List.length_cons, pow_succ]
    interval_cases a <;> simp at * <;> omega

lemma dlength (t : T) (ht : t ≠ z) : (Nat.digits 2 (enc (dy t))).length = (dy t).length := by
  cases t with
  | nil => exact (ht rfl).elim
  | node u l r =>
    let s := dy l ++ 0 :: dy r
    have hmem : ∀ x ∈ s, x < 2 := fun x hx => dyDigits (.node u l r) x (List.mem_cons_of_mem _ hx)
    have hb := bound s hmem
    change (Nat.digits 2 (put 1 s)).length = s.length + 1
    have hlow : 2^s.length ≤ put 1 s := by rw [val]; simp
    have hhi : put 1 s < 2^(s.length+1) := by rw [val, pow_succ, one_mul]; omega
    have h₁ := (Nat.lt_digits_length_iff (by decide : 1 < 2) _).2 hlow
    have h₂ := (Nat.digits_length_le_iff (by decide : 1 < 2) _).2 hhi
    omega

lemma wrap (t : T) (ht : t ≠ z) : a079946 (enc (dy t)) = enc (dy (b t z)) := by
  rw [a079946, dlength _ ht]
  change _ = put 1 (dy t ++ [0])
  rw [putapp, val (dy t) 1]
  simp [put, push]

lemma advance (t : T) : a079946 (tbA082358 (enc (dy (b t z)))) = enc (dy (b (G t) z)) := by
  have hm := mirn _ (Gn t)
  rw [tbA082358, quadConv t (mir (G t)) hm (quadF t z), reflect _ hm, mirinv, wrap _ (Gn t)]

lemma rowShape (q : ℕ) : ∃ t, rowTree (q+2) = b t z := by
  refine ⟨F (rowTree (q+1)), ?_⟩
  change rowTree ((q+1)+1) = _
  rw [rowTree, if_neg (Nat.succ_ne_zero q)]

lemma rowEq (q : ℕ) : a122245 (q+2) = enc (dy (rowTree (q+2))) := by
  induction q with
  | zero => decide +kernel
  | succ q ih =>
    change a122245 ((q+2)+1) = enc (dy (rowTree ((q+2)+1)))
    obtain ⟨t,ht⟩ := rowShape q
    rw [a122245, rowTree, if_neg (by omega : q+2 ≠ 0), ih, ht, advance]

def outside : T → T × T
  | .node _ (.node _ (.node _ _ (.node _ _ (.node _ (.node _ u _) _))) r) _ => (u, r)
  | _ => (z, z)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
lemma base : ∃ u r, u ≠ z ∧ rowTree 658 = b (b (special u) r) z ∧ wt r = 328 := by
  refine ⟨(outside (rowTree 658)).1, (outside (rowTree 658)).2, ?_, ?_, ?_⟩
  · apply wt0
    decide +kernel
  · rfl
  · decide +kernel

lemma step {q : ℕ} {l r : T} (he : rowTree q = b (b l r) z) (hq : q ≠ 0) (hl : l ≠ z) :
    rowTree (q+1) = b (b (G r) (F l)) z := by
  rw [rowTree, if_neg hq, he]
  change b (G (b l r)) z = _
  rw [G1 _ _ hl]

lemma invariant (k : ℕ) :
    ∃ u r, u ≠ z ∧ rowTree (658+4*k) = b (b (special u) r) z ∧ wt r = 328+2*k := by
  induction k with
  | zero => exact base
  | succ k ih =>
    obtain ⟨u,r,hu,he,hw⟩ := ih
    have h1 := step he (by omega) (bn _ _)
    have h2 := step h1 (by omega) (Gn _)
    have h3 := step h2 (by omega) (Gn _)
    have h4 := step h3 (by omega) (Gn _)
    obtain ⟨v,hv,hsv⟩ := special_step u hu
    refine ⟨v, F (G (F (G r))), hv, ?_, ?_⟩
    · rw [show 658+4*(k+1) = 658+4*k+1+1+1+1 by omega, h4]
      change b (b (H (H (special u))) _) z = _
      rw [hsv]
    · rw [wtF, wtG, wtF, wtG, hw]
      omega

lemma len (t : T) : (dy t).length = 2 * wt t := by
  induction t with
  | nil => rfl
  | node _ l r hl hr => simp [wt, dy, hl, hr]; omega

lemma suffix (u v : T) : ∃ p, dy (b (b (special u) v) z) =
    p ++ 1 :: 0 :: (0 :: dy v ++ [0]) := by
  simp only [dy, List.nil_append, List.cons_append, List.append_assoc]
  exact ⟨[1,1,1,0,1,1,0,0,1,1] ++ dy u ++ [0,1,0,0], by simp⟩

lemma read_bit (n v : ℕ) (x r : T) (hv : wt r = v)
    (he : rowTree (4*n-2) = b (b (special x) r) z)
    (hn : 4*n-2 = 2*v+2) : enc (dy (rowTree (4*n-2))) / 2^(4*n-2+1) % 2 = 1 := by
  obtain ⟨p,hp⟩ := suffix x r
  let s := 0 :: dy r ++ [0]
  have hs : s.length = 4*n-2 := by simp [s, len, hv]; omega
  have hmem : ∀ a ∈ s, a < 2 := by
    intro a ha
    change a ∈ 0 :: (dy r ++ [0]) at ha
    rcases List.mem_cons.mp ha with h|h
    · omega
    rcases List.mem_append.mp h with h|h
    · exact dyDigits r a h
    · have h' : a = 0 := List.mem_singleton.mp h
      omega
  have hb := bound s hmem
  rw [he, hp]
  change put 0 (p ++ 1 :: 0 :: s) / 2^(4*n-2+1) % 2 = 1
  rw [putapp, putcons, putcons, ← hs, pow_succ, ← Nat.div_div_eq_div_mul, val s,
     Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hb, Nat.zero_add]
  unfold push
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
lemma first : enc (dy (rowTree (4*164-2))) / 2^(4*164-2+1) % 2 = 1 := by decide +kernel

end Solve179777

open Solve179777

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a179777.main := by
  intro n hn
  change a122245 (4*n-2) / 2^(4*n-2+1) % 2 = 1
  have he := rowEq (4*n-4)
  rw [show 4*n-4+2 = 4*n-2 by omega] at he
  rw [he]
  by_cases h : n = 164
  · subst n
    exact first
  · obtain ⟨u,r,_,hr,hw⟩ := invariant (n-165)
    apply read_bit n _ u r hw
    · exact (congrArg rowTree (show 4*n-2 = 658+4*(n-165) by omega)).trans hr
    · omega
