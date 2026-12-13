import OMAReductions.R_arxiv_2402_01471_R2_H4_R1_H2_R1

namespace OMA.P_arxiv_2402_01471_R2_H4_R1_H2_R1_H2


open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2

/-! ## Generic Computable Gap-Certificate Verifier -/

def dot : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def addScaled (w : ℤ) : List ℤ → List ℤ → List ℤ
  | r :: rs, acc :: accs =>
    let v := match r with
      | .ofNat 0 => acc
      | _ => Int.add (Int.mul w r) acc
    v :: addScaled w rs accs
  | _, acc => acc

def linComb (d : ℕ) : List ℤ → List (List ℤ) → List ℤ
  | (.ofNat 0) :: ws, _ :: rs => linComb d ws rs
  | w :: ws, r :: rs => addScaled w r (linComb d ws rs)
  | _, _ => List.replicate d 0

def scaleRow (c : ℤ) (r : List ℤ) : List ℤ :=
  r.map (fun x => Int.mul c x)

def isPosNonnegAux : List ℤ → Bool → Bool
  | [], hasPos => hasPos
  | (.negSucc _) :: _, _ => false
  | (.ofNat 0) :: xs, hasPos => isPosNonnegAux xs hasPos
  | (.ofNat (_ + 1)) :: xs, _ => isPosNonnegAux xs true

def quadRow (d p1 q1 p2 q2 : ℕ) : List ℤ :=
  (List.range d).map fun j =>
    (if j < p1 then (1 : ℤ) else 0) + (if j < q1 then 1 else 0) -
    (if j < p2 then 1 else 0) - (if j < q2 then 1 else 0)

def rayRow (d D u0 uj j : ℕ) : List ℤ :=
  (List.range d).map fun idx =>
    if idx == 0 then -(Int.ofNat (D * uj))
    else if idx == j then Int.ofNat (D * u0)
    else 0

def gcdList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.gcd x (gcdList xs)

def memPairB (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | q :: t => (p.1 == q.1 && p.2 == q.2) || memPairB p t

def nodupPairB : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: t => !memPairB p t && nodupPairB t

def validPairsB (d T : ℕ) (P : List (ℕ × ℕ)) : Bool :=
  (P.length == T) && nodupPairB P && P.all (fun p => decide (p.1 < p.2) && decide (p.2 ≤ d))

def nestedQuads (P : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  P.flatMap fun p =>
    (P.filter fun q => decide (p.1 < q.1) && decide (q.2 < p.2)).map fun q =>
      (p.1, q.1, q.2, p.2)

def genLCands (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).flatMap fun p =>
    if 0 < p then
      ((List.range i).filter fun q => decide (p < q)).map fun q => (p, q)
    else []

def genRCands (d i : ℕ) : List (ℕ × ℕ) :=
  (List.range d).flatMap fun p =>
    if i < p then
      ((List.range d).filter fun q => decide (p < q)).map fun q => (p, q)
    else []

def prefixSumAt (u : List ℕ) (i : ℕ) : ℕ :=
  (u.take i).sum

def strictIncNatB : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => decide (x < y) && strictIncNatB (y :: t)

def checkConcreteSums (d T : ℕ) (u : List ℕ) (W : List (ℕ × ℕ)) : Bool :=
  (W.length == T) &&
  W.all (fun p => decide (p.1 < p.2) && decide (p.2 ≤ d)) &&
  strictIncNatB (W.map fun p => prefixSumAt u p.1 + prefixSumAt u p.2)

def checkImplies (d : ℕ) (src : List (List ℤ)) :
    List (List ℤ) → List ℕ → List (List ℤ) → Bool
  | [], [], [] => true
  | r :: rs, D :: Ds, ws :: M =>
    decide (0 < D) && (linComb d ws src == scaleRow (Int.ofNat D) r) &&
    checkImplies d src rs Ds M
  | _, _, _ => false

def checkChainSteps (d : ℕ) (E : List (List ℤ)) :
    List (ℕ × ℕ) → List (List ℤ) → Bool
  | [], [] => true
  | [_], [] => true
  | p1 :: p2 :: ps, ws :: W =>
    let diff := quadRow d p2.1 p2.2 p1.1 p1.2
    isPosNonnegAux (addScaled 1 diff (linComb d ws E)) false &&
    checkChainSteps d E (p2 :: ps) W
  | _, _ => false

def checkRayEqsAux (d : ℕ) (E : List (List ℤ)) (u0 : ℕ) :
    ℕ → List ℕ → List ℕ → List (List ℤ) → Bool
  | _, [], [], [] => true
  | j, uj :: us, D :: Ds, ws :: W =>
    decide (0 < D) && (linComb d ws E == rayRow d D u0 uj j) &&
    checkRayEqsAux d E u0 (j + 1) us Ds W
  | _, _, _, _ => false

def checkRay (d L T : ℕ) (E : List (List ℤ)) (u : List ℕ) (Ds : List ℕ)
    (W_eq : List (List ℤ)) (W_sums : List (ℕ × ℕ)) : Bool :=
  match u with
  | [] => false
  | u0 :: ut =>
    (u.length == d) &&
    u.all (fun x => decide (0 < x)) &&
    (gcdList u == 1) &&
    checkRayEqsAux d E u0 1 ut Ds W_eq &&
    (decide (u.sum < L) || checkConcreteSums d T u W_sums)

inductive Step where
  | farkas (ws : List ℤ)
  | jump (target : ℕ) (Ds : List ℕ) (M : List (List ℤ))
  | jumpRefl (target : ℕ) (Ds : List ℕ) (M : List (List ℤ))

inductive Action where
  | farkas (ws : List ℤ)
  | chain (P : List (ℕ × ℕ)) (ws : List (List ℤ))
  | ray (u : List ℕ) (Ds : List ℕ) (W_eq : List (List ℤ)) (W_sums : List (ℕ × ℕ))
  | coll (P : List (ℕ × ℕ)) (steps : List Step)
  | genL (i : ℕ) (steps : List Step)
  | genR (i : ℕ) (steps : List Step)
  | goal (Ds : List ℕ) (M : List (List ℤ))

structure Node where
  eqs : List (List ℤ)
  act : Action

def checkStep (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ)
    (E : List (List ℤ)) (row : List ℤ) : Step → Bool
  | .farkas ws => isPosNonnegAux (linComb d ws (row :: E)) false
  | .jump target Ds M =>
    decide (target < idx) &&
    match nodes[target]? with
    | none => false
    | some nd => checkImplies d (row :: E) nd.eqs Ds M
  | .jumpRefl target Ds M =>
    allowRefl && decide (target < idx) &&
    match nodes[target]? with
    | none => false
    | some nd => checkImplies d (row :: E) (nd.eqs.map List.reverse) Ds M

def checkQuadSteps (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) :
    List (ℕ × ℕ × ℕ × ℕ) → List Step → Bool
  | [], [] => true
  | r :: rs, s :: ss =>
    checkStep d allowRefl nodes idx E (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) s &&
    checkQuadSteps d allowRefl nodes idx E rs ss
  | _, _ => false

def checkGenLSteps (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) (i : ℕ) :
    List (ℕ × ℕ) → List Step → Bool
  | [], [] => true
  | pq :: pqs, s :: ss =>
    checkStep d allowRefl nodes idx E (quadRow d 0 i pq.1 pq.2) s &&
    checkGenLSteps d allowRefl nodes idx E i pqs ss
  | _, _ => false

def checkGenRSteps (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) (i : ℕ) :
    List (ℕ × ℕ) → List Step → Bool
  | [], [] => true
  | pq :: pqs, s :: ss =>
    checkStep d allowRefl nodes idx E (quadRow d i d pq.1 pq.2) s &&
    checkGenRSteps d allowRefl nodes idx E i pqs ss
  | _, _ => false

def checkNode (d L T : ℕ) (allowGen : Bool) (goalRows : List (List ℤ))
    (nodes : List Node) (idx : ℕ) : Bool :=
  let allowRefl := goalRows.isEmpty
  match nodes[idx]? with
  | none => false
  | some nd =>
    nd.eqs.all (fun r => r.length == d) &&
    match nd.act with
    | .farkas ws => isPosNonnegAux (linComb d ws nd.eqs) false
    | .chain P ws =>
      (P.length == T) &&
      P.all (fun p => decide (p.1 < p.2) && decide (p.2 ≤ d)) &&
      checkChainSteps d nd.eqs P ws
    | .ray u Ds W_eq W_sums => checkRay d L T nd.eqs u Ds W_eq W_sums
    | .coll P steps =>
      validPairsB d T P && checkQuadSteps d allowRefl nodes idx nd.eqs (nestedQuads P) steps
    | .genL i steps =>
      allowGen && decide (3 ≤ i) && decide (i ≤ d) &&
      checkGenLSteps d allowRefl nodes idx nd.eqs i (genLCands i) steps
    | .genR i steps =>
      allowGen && decide (i + 3 ≤ d) &&
      checkGenRSteps d allowRefl nodes idx nd.eqs i (genRCands d i) steps
    | .goal Ds M =>
      !goalRows.isEmpty && checkImplies d nd.eqs goalRows Ds M

def checkRange (d L T : ℕ) (allowGen : Bool) (goalRows : List (List ℤ))
    (nodes : List Node) (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    checkNode d L T allowGen goalRows nodes start &&
    checkRange d L T allowGen goalRows nodes (start + 1) count

/-! ## Soundness Proofs -/

lemma checkRange_sound (d L T : ℕ) (allowGen : Bool) (goalRows : List (List ℤ))
    (nodes : List Node) : ∀ (start count : ℕ),
    checkRange d L T allowGen goalRows nodes start count = true →
    ∀ idx, start ≤ idx → idx < start + count →
      checkNode d L T allowGen goalRows nodes idx = true
  | _, 0, _, _, h1, h2 => by omega
  | start, count + 1, h, idx, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases he : idx = start
    · subst he; exact h.1
    · exact checkRange_sound d L T allowGen goalRows nodes (start + 1) count h.2 idx (by omega) (by omega)

lemma dot_replicate_zero : ∀ (d : ℕ) (g : List ℤ), dot (List.replicate d 0) g = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | d + 1, _ :: gs => by simp [List.replicate, dot, dot_replicate_zero d gs]

lemma addScaled_length (w : ℤ) : ∀ (r acc : List ℤ), r.length = acc.length →
    (addScaled w r acc).length = acc.length
  | [], [], _ => rfl
  | _ :: rs, _ :: accs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [addScaled, List.length_cons, addScaled_length w rs accs h]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma dot_addScaled (w : ℤ) : ∀ (r acc g : List ℤ), r.length = acc.length →
    dot (addScaled w r acc) g = w * dot r g + dot acc g
  | [], [], _, _ => by simp [addScaled, dot]
  | r :: rs, acc :: accs, [], _ => by simp [addScaled, dot]
  | r :: rs, acc :: accs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := dot_addScaled w rs accs ys h
    cases r with
    | ofNat n =>
      cases n with
      | zero =>
        simp only [addScaled, dot, ih]
        change acc * y + (w * dot rs ys + dot accs ys) = w * (0 * y + dot rs ys) + (acc * y + dot accs ys)
        ring
      | succ n =>
        simp only [addScaled, dot, ih]
        change (w * Int.ofNat (n + 1) + acc) * y + (w * dot rs ys + dot accs ys) =
          w * (Int.ofNat (n + 1) * y + dot rs ys) + (acc * y + dot accs ys)
        ring
    | negSucc n =>
      simp only [addScaled, dot, ih]
      change (w * Int.negSucc n + acc) * y + (w * dot rs ys + dot accs ys) =
        w * (Int.negSucc n * y + dot rs ys) + (acc * y + dot accs ys)
      ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

lemma linComb_length (d : ℕ) : ∀ (ws : List ℤ) (rs : List (List ℤ)),
    (∀ r ∈ rs, r.length = d) → (linComb d ws rs).length = d
  | [], _, _ => List.length_replicate
  | w :: _, [], _ => by
    cases w with
    | ofNat n => cases n <;> exact List.length_replicate
    | negSucc _ => exact List.length_replicate
  | w :: ws, r :: rs, hr => by
    have hr0 : r.length = d := hr r (by simp)
    have htl := linComb_length d ws rs (fun x hx => hr x (by simp [hx]))
    cases w with
    | ofNat n =>
      cases n with
      | zero => exact htl
      | succ n =>
        change (addScaled (Int.ofNat (n + 1)) r (linComb d ws rs)).length = d
        rw [addScaled_length _ r _ (by omega), htl]
    | negSucc n =>
      change (addScaled (Int.negSucc n) r (linComb d ws rs)).length = d
      rw [addScaled_length _ r _ (by omega), htl]

lemma dot_linComb (d : ℕ) : ∀ (ws : List ℤ) (rs : List (List ℤ)) (g : List ℤ),
    (∀ r ∈ rs, r.length = d ∧ dot r g = 0) → dot (linComb d ws rs) g = 0
  | [], _, g, _ => dot_replicate_zero d g
  | w :: _, [], g, _ => by
    cases w with
    | ofNat n => cases n <;> exact dot_replicate_zero d g
    | negSucc _ => exact dot_replicate_zero d g
  | w :: ws, r :: rs, g, hr => by
    have hr0 := hr r (by simp)
    have htl_len := linComb_length d ws rs (fun x hx => (hr x (by simp [hx])).1)
    have htl_dot := dot_linComb d ws rs g (fun x hx => hr x (by simp [hx]))
    cases w with
    | ofNat n =>
      cases n with
      | zero => exact htl_dot
      | succ n =>
        change dot (addScaled (Int.ofNat (n + 1)) r (linComb d ws rs)) g = 0
        rw [dot_addScaled _ r _ g (by omega), hr0.2, htl_dot]
        ring
    | negSucc n =>
      change dot (addScaled (Int.negSucc n) r (linComb d ws rs)) g = 0
      rw [dot_addScaled _ r _ g (by omega), hr0.2, htl_dot]
      ring

lemma dot_scaleRow (c : ℤ) : ∀ (r g : List ℤ), dot (scaleRow c r) g = c * dot r g
  | [], _ => by simp [scaleRow, dot]
  | _ :: _, [] => by simp [scaleRow, dot]
  | x :: xs, y :: ys => by
    simp only [scaleRow, List.map_cons, dot]
    change c * x * y + dot (scaleRow c xs) ys = c * (x * y + dot xs ys)
    rw [dot_scaleRow c xs ys]
    ring

lemma dot_pos_of_isPosNonnegAux : ∀ (v g : List ℤ) (b : Bool),
    v.length = g.length → (∀ x ∈ g, 0 < x) → isPosNonnegAux v b = true →
    (if b then 0 ≤ dot v g else 0 < dot v g)
  | [], [], b, _, _, hb => by
    cases b
    · simp [isPosNonnegAux] at hb
    · simp [dot]
  | x :: xs, y :: ys, b, hl, hg, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hy : 0 < y := hg y (by simp)
    have hys : ∀ z ∈ ys, 0 < z := fun z hz => hg z (by simp [hz])
    cases x with
    | negSucc n => simp [isPosNonnegAux] at hb
    | ofNat n =>
      cases n with
      | zero =>
        have ih := dot_pos_of_isPosNonnegAux xs ys b hl hys hb
        change (if b = true then 0 ≤ (0 : ℤ) * y + dot xs ys else 0 < (0 : ℤ) * y + dot xs ys)
        simp only [zero_mul, zero_add]
        exact ih
      | succ n =>
        have ih := dot_pos_of_isPosNonnegAux xs ys true hl hys hb
        simp only [ite_true] at ih
        simp only [dot]
        have hn : (0 : ℤ) < Int.ofNat (n + 1) := Int.natCast_pos.mpr (Nat.succ_pos n)
        have hpos : 0 < Int.ofNat (n + 1) * y := mul_pos hn hy
        cases b
        · simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true]; omega
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl

lemma dot_reverse : ∀ (r g : List ℤ), r.length = g.length →
    dot r.reverse g = dot r g.reverse := by
  have dot_append : ∀ (r1 r2 g1 g2 : List ℤ), r1.length = g1.length →
      dot (r1 ++ r2) (g1 ++ g2) = dot r1 g1 + dot r2 g2 := by
    intro r1
    induction r1 with
    | nil =>
      intro r2 g1 g2 h
      cases g1 with
      | nil => simp [dot]
      | cons _ _ => simp at h
    | cons x xs ih =>
      intro r2 g1 g2 h
      cases g1 with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.cons_append, dot, ih r2 ys g2 h]
        ring
  intro r
  induction r with
  | nil => intro g h; cases g <;> simp [dot] at h ⊢
  | cons x xs ih =>
    intro g h
    have hne : g ≠ [] := by intro he; subst he; simp at h
    rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne) with ⟨y, ys, hrev⟩
    have hg : g = ys.reverse ++ [y] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hg, List.reverse_cons, List.reverse_append, List.reverse_reverse, List.reverse_singleton]
    have hlen : xs.length = ys.length := by
      rw [hg, List.length_append, List.length_reverse, List.length_singleton] at h
      simp only [List.length_cons] at h
      omega
    rw [dot_append xs.reverse [x] ys.reverse [y] (by simp [hlen])]
    simp only [List.singleton_append, dot]
    have := ih ys.reverse (by simp [hlen])
    rw [List.reverse_reverse] at this
    rw [this]
    ring

def gapsOf {d : ℕ} (a : Fin (d + 1) → ℕ) : List ℤ :=
  (List.finRange d).map fun j => (a j.succ : ℤ) - (a j.castSucc : ℤ)

lemma gapsOf_length {d : ℕ} (a : Fin (d + 1) → ℕ) : (gapsOf a).length = d := by
  simp [gapsOf]

lemma gapsOf_pos {d : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) :
    ∀ x ∈ gapsOf a, 0 < x := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  have hlt : a j.castSucc < a j.succ := hs (by simp [Fin.lt_def])
  omega

lemma dot_map_add {α : Type*} (f1 f2 : α → ℤ) : ∀ (l : List α) (g : List ℤ),
    dot (l.map fun x => f1 x + f2 x) g = dot (l.map f1) g + dot (l.map f2) g
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, dot, dot_map_add f1 f2 xs ys]
    ring

lemma dot_map_sub {α : Type*} (f1 f2 : α → ℤ) : ∀ (l : List α) (g : List ℤ),
    dot (l.map fun x => f1 x - f2 x) g = dot (l.map f1) g - dot (l.map f2) g
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, dot, dot_map_sub f1 f2 xs ys]
    ring

lemma range_eq_map_finRange (d : ℕ) : List.range d = (List.finRange d).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

lemma dot_eq_sum_fin {d : ℕ} (f : ℕ → ℤ) (g : Fin d → ℤ) :
    dot ((List.range d).map f) ((List.finRange d).map g) =
      ∑ j : Fin d, f j.val * g j := by
  have h : ∀ (l : List (Fin d)),
      dot ((l.map Fin.val).map f) (l.map g) = (l.map fun j => f j.val * g j).sum := by
    intro l
    induction l with
    | nil => simp [dot]
    | cons j js ih =>
      simp only [List.map_cons, dot, List.sum_cons, ih]
  rw [range_eq_map_finRange d, h (List.finRange d), Fin.sum_univ_def]

lemma dot_prefix {d : ℕ} (a : Fin (d + 1) → ℕ) (hz : a 0 = 0) (m : ℕ) (hm : m ≤ d) :
    dot ((List.range d).map fun j => if j < m then (1 : ℤ) else 0) (gapsOf a) =
      (a ⟨m, Nat.lt_succ_of_le hm⟩ : ℤ) := by
  unfold gapsOf
  rw [dot_eq_sum_fin]
  induction m with
  | zero =>
    simp only [Nat.not_lt_zero, ite_false, zero_mul, Finset.sum_const_zero]
    exact congrArg Nat.cast hz.symm
  | succ m ih =>
    have ihm := ih (by omega)
    let j0 : Fin d := ⟨m, by omega⟩
    have hterm : ∀ j : Fin d,
        (if j.val < m + 1 then (1 : ℤ) else 0) * ((a j.succ : ℤ) - (a j.castSucc : ℤ)) =
        (if j.val < m then (1 : ℤ) else 0) * ((a j.succ : ℤ) - (a j.castSucc : ℤ)) +
        (if j = j0 then (a j0.succ : ℤ) - (a j0.castSucc : ℤ) else 0) := by
      intro j
      by_cases hj : j = j0
      · subst hj
        have hlt1 : j0.val < m + 1 := by simp [j0]
        have hlt2 : ¬ j0.val < m := by simp [j0]
        simp [hlt1, hlt2]
      · have hjv : j.val ≠ m := fun h => hj (Fin.ext h)
        have hiff : j.val < m + 1 ↔ j.val < m := by omega
        simp [hj, hiff]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ j0), ihm]
    have h1 : a j0.castSucc = a ⟨m, by omega⟩ := rfl
    have h2 : a j0.succ = a ⟨m + 1, by omega⟩ := rfl
    rw [h1, h2]
    ring

lemma dot_quadRow {d : ℕ} (a : Fin (d + 1) → ℕ) (hz : a 0 = 0)
    (p1 q1 p2 q2 : ℕ) (hp1 : p1 ≤ d) (hq1 : q1 ≤ d) (hp2 : p2 ≤ d) (hq2 : q2 ≤ d) :
    dot (quadRow d p1 q1 p2 q2) (gapsOf a) =
      (a ⟨p1, Nat.lt_succ_of_le hp1⟩ : ℤ) + (a ⟨q1, Nat.lt_succ_of_le hq1⟩ : ℤ) -
      (a ⟨p2, Nat.lt_succ_of_le hp2⟩ : ℤ) - (a ⟨q2, Nat.lt_succ_of_le hq2⟩ : ℤ) := by
  unfold quadRow
  rw [dot_map_sub, dot_map_sub, dot_map_add,
      dot_prefix a hz p1 hp1, dot_prefix a hz q1 hq1,
      dot_prefix a hz p2 hp2, dot_prefix a hz q2 hq2]

lemma quadRow_length (d p1 q1 p2 q2 : ℕ) : (quadRow d p1 q1 p2 q2).length = d := by
  simp [quadRow]

lemma checkImplies_sound (d : ℕ) (g : List ℤ) (src : List (List ℤ))
    (hsrc : ∀ r ∈ src, r.length = d ∧ dot r g = 0) :
    ∀ (tgt : List (List ℤ)) (Ds : List ℕ) (M : List (List ℤ)),
      checkImplies d src tgt Ds M = true → ∀ r ∈ tgt, dot r g = 0
  | [], [], [], _, _, hr => by simp at hr
  | r :: rs, D :: Ds, ws :: M, h, x, hx => by
    simp only [checkImplies, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · have h0 := dot_linComb d ws src g hsrc
      rw [h.1.2, dot_scaleRow] at h0
      have hD : (Int.ofNat D) ≠ 0 := by intro he; exact Nat.ne_of_gt h.1.1 (Int.ofNat.inj he)
      exact (mul_eq_zero.mp h0).resolve_left hD
    · exact checkImplies_sound d g src hsrc rs Ds M h.2 x hx
  | _ :: _, [], _, h, _, _ => by simp [checkImplies] at h
  | _ :: _, _ :: _, [], h, _, _ => by simp [checkImplies] at h
  | [], _ :: _, _, h, _, _ => by simp [checkImplies] at h
  | [], [], _ :: _, h, _, _ => by simp [checkImplies] at h

lemma memPairB_iff (p : ℕ × ℕ) : ∀ l, memPairB p l = true ↔ p ∈ l
  | [] => by simp [memPairB]
  | q :: t => by
    simp only [memPairB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_cons, memPairB_iff p t]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · left; exact Prod.ext h1 h2
      · right; exact h
    · rintro (rfl | h)
      · left; exact ⟨rfl, rfl⟩
      · right; exact h

lemma nodupPairB_sound : ∀ l, nodupPairB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | p :: t, h => by
    simp only [nodupPairB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupPairB_sound t h.2⟩
    intro hp
    have := (memPairB_iff p t).mpr hp
    rw [h.1] at this
    cases this

lemma validPairsB_sound (d T : ℕ) (P : List (ℕ × ℕ)) (h : validPairsB d T P = true) :
    P.length = T ∧ P.Nodup ∧ ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ d := by
  simp only [validPairsB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, nodupPairB_sound P h.1.2, h.2⟩

lemma strictIncNat_lt_all : ∀ {x : ℕ} {t : List ℕ},
    strictIncNatB (x :: t) = true → ∀ z ∈ t, x < z
  | _, [], _, z, hz => by simp at hz
  | x, y :: t, h, z, hz => by
    simp only [strictIncNatB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans h.1 (strictIncNat_lt_all h.2 z hz)

lemma strictIncNat_nodup : ∀ {l : List ℕ}, strictIncNatB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: t, h => by
    have h2 : strictIncNatB (y :: t) = true := by
      simp only [strictIncNatB, Bool.and_eq_true] at h; exact h.2
    exact List.nodup_cons.mpr ⟨fun hx => (strictIncNat_lt_all h x hx).ne rfl, strictIncNat_nodup h2⟩

lemma distinct_sums_card_le {d T : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a)
    (P : List (ℕ × ℕ)) (hlen : P.length = T)
    (hbnd : ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ d)
    (hnodup : (P.map fun p => a ⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
        a ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩).Nodup) :
    T ≤ (restrictedSumset (Finset.univ.image a)).card := by
  let sums := P.map fun p => a ⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
      a ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hc : sums.toFinset.card = T := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen]
  rw [← hc]
  apply Finset.card_le_card
  intro s hs_mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs_mem)
  have hpb := hbnd p hp
  have hlt : (⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) <
      ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
    simp only [Fin.lt_def]; omega
  exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) (hs hlt).ne

lemma checkChainSteps_inc {d : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) (hz : a 0 = 0)
    (E : List (List ℤ)) (hE : ∀ r ∈ E, r.length = d ∧ dot r (gapsOf a) = 0) :
    ∀ (P : List (ℕ × ℕ)) (W : List (List ℤ)),
      (∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ d) →
      checkChainSteps d E P W = true →
      strictIncNatB (P.map fun p => a ⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
        a ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) = true
  | [], [], _, _ => rfl
  | [_], [], _, _ => rfl
  | p1 :: p2 :: ps, ws :: W, hbnd, h => by
    simp only [checkChainSteps, Bool.and_eq_true] at h
    have hp1 := hbnd p1 (by simp)
    have hp2 := hbnd p2 (by simp)
    have htl := checkChainSteps_inc a hs hz E hE (p2 :: ps) W (fun p hp => hbnd p (by simp [hp])) h.2
    have hlen_lc := linComb_length d ws E (fun r hr => (hE r hr).1)
    have hlen_v : (addScaled 1 (quadRow d p2.1 p2.2 p1.1 p1.2) (linComb d ws E)).length = (gapsOf a).length := by
      rw [addScaled_length 1 _ _ (by rw [quadRow_length, hlen_lc]), hlen_lc, gapsOf_length]
    have hpos := dot_pos_of_isPosNonnegAux _ (gapsOf a) false hlen_v (gapsOf_pos a hs) h.1
    simp only [Bool.false_eq_true, ite_false] at hpos
    rw [dot_addScaled 1 _ _ (gapsOf a) (by rw [quadRow_length, hlen_lc]),
        dot_linComb d ws E (gapsOf a) hE,
        dot_quadRow a hz p2.1 p2.2 p1.1 p1.2 (by omega) hp2.2 (by omega) hp1.2] at hpos
    have ha1 : (⟨min p1.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = ⟨p1.1, by omega⟩ :=
      Fin.ext (Nat.min_eq_left (by omega))
    have ha2 : (⟨min p1.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = ⟨p1.2, by omega⟩ :=
      Fin.ext (Nat.min_eq_left hp1.2)
    have ha3 : (⟨min p2.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = ⟨p2.1, by omega⟩ :=
      Fin.ext (Nat.min_eq_left (by omega))
    have ha4 : (⟨min p2.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (d + 1)) = ⟨p2.2, by omega⟩ :=
      Fin.ext (Nat.min_eq_left hp2.2)
    have hlt : a ⟨min p1.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
        a ⟨min p1.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ <
        a ⟨min p2.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
        a ⟨min p2.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
      rw [ha1, ha2, ha3, ha4]; omega
    simp only [List.map_cons, strictIncNatB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlt, htl⟩
  | _ :: _ :: _, [], _, h => by simp [checkChainSteps] at h
  | [], _ :: _, _, h => by simp [checkChainSteps] at h
  | [_], _ :: _, _, h => by simp [checkChainSteps] at h

lemma dot_rayRow {d : ℕ} (a : Fin (d + 1) → ℕ) (D u0 uj j : ℕ) (hd : 0 < d) (hj0 : 0 < j) (hjd : j < d) :
    dot (rayRow d D u0 uj j) (gapsOf a) =
      (D : ℤ) * ((u0 : ℤ) * ((a ⟨j + 1, by omega⟩ : ℤ) - (a ⟨j, by omega⟩ : ℤ)) -
                 (uj : ℤ) * ((a ⟨1, by omega⟩ : ℤ) - (a 0 : ℤ))) := by
  unfold rayRow gapsOf
  rw [dot_eq_sum_fin]
  let i0 : Fin d := ⟨0, hd⟩
  let ij : Fin d := ⟨j, hjd⟩
  have hne : i0 ≠ ij := by intro h; have := congrArg Fin.val h; simp [i0, ij] at this; omega
  have hterm : ∀ x : Fin d,
      (if x.val == 0 then -(Int.ofNat (D * uj)) else if x.val == j then Int.ofNat (D * u0) else 0) *
        ((a x.succ : ℤ) - (a x.castSucc : ℤ)) =
      (if x = i0 then -(Int.ofNat (D * uj)) * ((a i0.succ : ℤ) - (a i0.castSucc : ℤ)) else 0) +
      (if x = ij then Int.ofNat (D * u0) * ((a ij.succ : ℤ) - (a ij.castSucc : ℤ)) else 0) := by
    intro x
    by_cases hx0 : x = i0
    · subst hx0; simp [i0, hne]
    · by_cases hxj : x = ij
      · subst hxj; simp [ij, hne.symm, show ¬ (j == 0) by simp; omega]
      · have h1 : ¬ (x.val == 0) := by simp; intro h; exact hx0 (Fin.ext h)
        have h2 : ¬ (x.val == j) := by simp; intro h; exact hxj (Fin.ext h)
        simp [hx0, hxj, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_univ i0), if_pos (Finset.mem_univ ij)]
  have h0c : a i0.castSucc = a 0 := rfl
  have h0s : a i0.succ = a ⟨1, by omega⟩ := rfl
  have hjc : a ij.castSucc = a ⟨j, by omega⟩ := rfl
  have hjs : a ij.succ = a ⟨j + 1, by omega⟩ := rfl
  rw [h0c, h0s, hjc, hjs]
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul]
  ring

lemma gcdList_dvd : ∀ (u : List ℕ) (c : ℕ), (∀ x ∈ u, c ∣ x) → c ∣ gcdList u
  | [], _, _ => dvd_zero _
  | x :: xs, c, h => Nat.dvd_gcd (h x (by simp)) (gcdList_dvd xs c fun y hy => h y (by simp [hy]))

lemma prefixSumAt_succ (u : List ℕ) (j : ℕ) (hj : j < u.length) :
    prefixSumAt u (j + 1) = prefixSumAt u j + u[j] := by
  unfold prefixSumAt
  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]

lemma ray_eq {d : ℕ} (a v : Fin (d + 1) → ℕ) (hd : 0 < d)
    (hv1 : 0 < v ⟨1, by omega⟩)
    (ha_gcd : (Finset.univ.image a).gcd id = 1)
    (hv_gcd : (Finset.univ.image v).gcd id = 1)
    (hprop : ∀ i : Fin (d + 1), a i * v ⟨1, by omega⟩ = a ⟨1, by omega⟩ * v i) : a = v := by
  set a1 := a ⟨1, by omega⟩
  set v1 := v ⟨1, by omega⟩
  set g := Nat.gcd a1 v1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hv1
  have hga : g ∣ a1 := Nat.gcd_dvd_left _ _
  have hgv : g ∣ v1 := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime (a1 / g) (v1 / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul : ∀ i : Fin (d + 1), a i * (v1 / g) = (a1 / g) * v i := by
    intro i
    have h1 := hprop i
    have ha1e : a1 = g * (a1 / g) := (Nat.mul_div_cancel' hga).symm
    have hv1e : v1 = g * (v1 / g) := (Nat.mul_div_cancel' hgv).symm
    have : g * (a i * (v1 / g)) = g * ((a1 / g) * v i) := by
      calc g * (a i * (v1 / g)) = a i * (g * (v1 / g)) := by ring
        _ = a i * v1 := by rw [← hv1e]
        _ = a1 * v i := h1
        _ = (g * (a1 / g)) * v i := by rw [← ha1e]
        _ = g * ((a1 / g) * v i) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  have hv_div : v1 / g = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hv_gcd]
    apply Finset.dvd_gcd_iff.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change v1 / g ∣ v i
    exact hcop.symm.dvd_of_dvd_mul_left ⟨a i, by rw [← hmul i, mul_comm]⟩
  have ha_div : a1 / g = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← ha_gcd]
    apply Finset.dvd_gcd_iff.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change a1 / g ∣ a i
    have hdiv : a1 / g ∣ v1 / g * a i := ⟨v i, by rw [mul_comm (v1 / g), hmul i]⟩
    exact hcop.dvd_of_dvd_mul_left hdiv
  funext i
  have := hmul i
  rw [hv_div, ha_div, Nat.mul_one, Nat.one_mul] at this
  exact this

lemma checkRayEqsAux_sound {d : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) (hz : a 0 = 0)
    (E : List (List ℤ)) (hE : ∀ r ∈ E, r.length = d ∧ dot r (gapsOf a) = 0)
    (u0 : ℕ) (hd : 0 < d) :
    ∀ (start : ℕ) (us : List ℕ) (Ds : List ℕ) (W_eq : List (List ℤ)),
      0 < start → (hlen : start + us.length = d) →
      checkRayEqsAux d E u0 start us Ds W_eq = true →
      ∀ (k : ℕ) (hk : k < us.length),
        u0 * (a ⟨start + k + 1, by omega⟩ - a ⟨start + k, by omega⟩) =
        us[k] * a ⟨1, by omega⟩
  | _, [], _, _, _, _, _, _, hk => by simp at hk
  | start, uj :: us, D :: Ds, ws :: W, hst, hlen, h, k, hk => by
    simp only [checkRayEqsAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    cases k with
    | zero =>
      simp only [List.length_cons] at hlen
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have h0 := dot_linComb d ws E (gapsOf a) hE
      rw [h.1.2, dot_rayRow a D u0 uj start hd hst (by omega)] at h0
      have hD : (D : ℤ) ≠ 0 := by omega
      have hdiff := (mul_eq_zero.mp h0).resolve_left hD
      have hlt : a ⟨start, by omega⟩ < a ⟨start + 1, by omega⟩ := hs (by simp [Fin.lt_def])
      rw [hz, Nat.cast_zero, sub_zero] at hdiff
      have hsub : ((a ⟨start + 1, by omega⟩ - a ⟨start, by omega⟩ : ℕ) : ℤ) =
          (a ⟨start + 1, by omega⟩ : ℤ) - (a ⟨start, by omega⟩ : ℤ) := by omega
      have hmulZ : ((u0 * (a ⟨start + 1, by omega⟩ - a ⟨start, by omega⟩) : ℕ) : ℤ) =
          ((uj * a ⟨1, by omega⟩ : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hsub]; linarith
      exact Int.ofNat.inj hmulZ
    | succ k =>
      simp only [List.length_cons] at hlen hk
      have ih := checkRayEqsAux_sound a hs hz E hE u0 hd (start + 1) us Ds W
        (by omega) (by omega) h.2 k (by omega)
      have hi1 : (⟨start + (k + 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨start + 1 + k + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hi2 : (⟨start + (k + 1), by omega⟩ : Fin (d + 1)) = ⟨start + 1 + k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [List.getElem_cons_succ, hi1, hi2]
      exact ih
  | _, _ :: _, [], _, _, _, h, _, _ => by simp [checkRayEqsAux] at h
  | _, _ :: _, _ :: _, [], _, _, h, _, _ => by simp [checkRayEqsAux] at h

lemma checkRay_false {d L T : ℕ} (a : Fin (d + 1) → ℕ)
    (hs : StrictMono a) (hz : a 0 = 0) (hg : (Finset.univ.image a).gcd id = 1)
    (hl : L ≤ a (Fin.last d)) (hb : (restrictedSumset (Finset.univ.image a)).card < T)
    (E : List (List ℤ)) (hE : ∀ r ∈ E, r.length = d ∧ dot r (gapsOf a) = 0)
    (u : List ℕ) (Ds : List ℕ) (W_eq : List (List ℤ)) (W_sums : List (ℕ × ℕ))
    (hray : checkRay d L T E u Ds W_eq W_sums = true) : False := by
  cases u with
  | nil => simp [checkRay] at hray
  | cons u0 ut =>
    simp only [checkRay, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at hray
    obtain ⟨⟨⟨⟨hlen, hpos⟩, hgcd⟩, heqs⟩, hterm⟩ := hray
    have hd : 0 < d := by simp at hlen; omega
    have hu0 : 0 < u0 := hpos u0 (by simp)
    have hstep := checkRayEqsAux_sound a hs hz E hE u0 hd 1 ut Ds W_eq (by omega) (by simp at hlen; omega) heqs
    let v : Fin (d + 1) → ℕ := fun i => prefixSumAt (u0 :: ut) i.val
    have hv0 : v 0 = 0 := by simp [v, prefixSumAt]
    have hv1 : v ⟨1, by omega⟩ = u0 := by simp [v, prefixSumAt]
    have hprop : ∀ i : Fin (d + 1), a i * v ⟨1, by omega⟩ = a ⟨1, by omega⟩ * v i := by
      intro ⟨i, hi⟩
      induction i with
      | zero => simp [hv0, hz]
      | succ i ih =>
        have ihi := ih (by omega)
        have hlt : a ⟨i, by omega⟩ < a ⟨i + 1, by omega⟩ := hs (by simp [Fin.lt_def])
        have hvsucc : v ⟨i + 1, hi⟩ = v ⟨i, by omega⟩ + (u0 :: ut)[i]'(by omega) :=
          prefixSumAt_succ (u0 :: ut) i (by omega)
        have hgap : u0 * (a ⟨i + 1, hi⟩ - a ⟨i, by omega⟩) = (u0 :: ut)[i]'(by omega) * a ⟨1, by omega⟩ := by
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            have : a ⟨0, by omega⟩ = 0 := hz
            rw [this, Nat.sub_zero]
          | succ k =>
            have hk := hstep k (by simp at hlen; omega)
            have hi1 : (⟨k + 1 + 1, hi⟩ : Fin (d + 1)) = ⟨1 + k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hi2 : (⟨k + 1, by omega⟩ : Fin (d + 1)) = ⟨1 + k, by omega⟩ := Fin.ext (by dsimp; omega)
            simp only [List.getElem_cons_succ, hi1, hi2]
            exact hk
        rw [hv1] at ihi
        rw [hvsucc, hv1]
        have hsplit : a ⟨i + 1, hi⟩ = a ⟨i, by omega⟩ + (a ⟨i + 1, hi⟩ - a ⟨i, by omega⟩) := by omega
        calc a ⟨i + 1, hi⟩ * u0
            = a ⟨i, by omega⟩ * u0 + u0 * (a ⟨i + 1, hi⟩ - a ⟨i, by omega⟩) := by
              conv_lhs => rw [hsplit]
              ring
          _ = a ⟨1, by omega⟩ * v ⟨i, by omega⟩ + (u0 :: ut)[i]'(by omega) * a ⟨1, by omega⟩ := by
              rw [ihi, hgap]
          _ = a ⟨1, by omega⟩ * (v ⟨i, by omega⟩ + (u0 :: ut)[i]'(by omega)) := by ring
    have hv_gcd : (Finset.univ.image v).gcd id = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd : (Finset.univ.image v).gcd id ∣ gcdList (u0 :: ut) := by
        apply gcdList_dvd
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hd1 : (Finset.univ.image v).gcd id ∣ v ⟨j + 1, by omega⟩ :=
          Finset.gcd_dvd (Finset.mem_image.mpr ⟨⟨j + 1, by omega⟩, Finset.mem_univ _, rfl⟩) (f := id)
        have hd0 : (Finset.univ.image v).gcd id ∣ v ⟨j, by omega⟩ :=
          Finset.gcd_dvd (Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩) (f := id)
        have hvsucc : v ⟨j + 1, by omega⟩ = v ⟨j, by omega⟩ + (u0 :: ut)[j] :=
          prefixSumAt_succ (u0 :: ut) j hj
        have := Nat.dvd_sub hd1 hd0
        rw [hvsucc, Nat.add_sub_cancel_left] at this
        exact this
      rwa [hgcd] at hdvd
    have hav : a = v := ray_eq a v hd (by rw [hv1]; exact hu0) hg hv_gcd hprop
    subst hav
    rcases hterm with hltL | hsums
    · have hlast : v (Fin.last d) = (u0 :: ut).sum := by
        simp [v, prefixSumAt, ← hlen]
      omega
    · simp only [checkConcreteSums, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at hsums
      have hmap : (W_sums.map fun p => v ⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ +
          v ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) =
          (W_sums.map fun p => prefixSumAt (u0 :: ut) p.1 + prefixSumAt (u0 :: ut) p.2) := by
        apply List.map_congr_left
        intro p hp
        have hpb := hsums.1.2 p hp
        simp only [v, Nat.min_eq_left (by omega : p.1 ≤ d), Nat.min_eq_left hpb.2]
      have hcard := distinct_sums_card_le v hs W_sums hsums.1.1 hsums.1.2
        (by rw [hmap]; exact strictIncNat_nodup hsums.2)
      omega

lemma nested_collision {k : ℕ} (a : Fin k → ℕ) (hs : StrictMono a)
    (p q : Fin k × Fin k) (hn : p ≠ q)
    (he : a p.1 + a p.2 = a q.1 + a q.2) :
    (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · left; exact ⟨h, hs.lt_iff_lt.mp (by have := hs h; omega)⟩
  · exact False.elim (hn (Prod.ext h (hs.injective (by rw [h] at he; omega))))
  · right; exact ⟨h, hs.lt_iff_lt.mp (by have := hs h; omega)⟩

lemma collision_nested {d T : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) (hz : a 0 = 0)
    (P : List (ℕ × ℕ)) (hvalid : validPairsB d T P = true)
    (hb : (restrictedSumset (Finset.univ.image a)).card < T) :
    ∃ r ∈ nestedQuads P, dot (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) (gapsOf a) = 0 := by
  obtain ⟨hlen, hnodup, hbnd⟩ := validPairsB_sound d T P hvalid
  let toFin : ℕ × ℕ → Fin (d + 1) × Fin (d + 1) :=
    fun p => (⟨min p.1 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
              ⟨min p.2 d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
  let P' := P.map toFin
  have hnodup' : P'.Nodup := by
    refine List.Nodup.map_on ?_ hnodup
    intro p hp q hq he
    have hpB := hbnd p hp; have hqB := hbnd q hq
    have h1 := congrArg (fun x => x.1.val) he
    have h2 := congrArg (fun x => x.2.val) he
    dsimp [toFin] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hcard : (restrictedSumset (Finset.univ.image a)).card < P'.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup', List.length_map, hlen]; exact hb
  obtain ⟨p', hp', q', hq', hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := fun p => a p.1 + a p.2) (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      have hpB := hbnd p hp
      have hlt : (toFin p).1 < (toFin p).2 := by simp only [toFin, Fin.lt_def]; omega
      exact add_mem_restrictedSumset (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩) (hs hlt).ne)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp')
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq')
  have hpB := hbnd p hp; have hqB := hbnd q hq
  have finish : ∀ u ∈ P, ∀ v ∈ P, u.1 < v.1 → v.2 < u.2 →
      a (toFin u).1 + a (toFin u).2 = a (toFin v).1 + a (toFin v).2 →
      ∃ r ∈ nestedQuads P, dot (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) (gapsOf a) = 0 := by
    intro u hu v hv h1 h2 heq
    have huB := hbnd u hu; have hvB := hbnd v hv
    refine ⟨(u.1, v.1, v.2, u.2), ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨u, hu, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, by simp [h1, h2]⟩, rfl⟩⟩
    · rw [dot_quadRow a hz u.1 u.2 v.1 v.2 (by omega) huB.2 (by omega) hvB.2]
      have hu1 : (toFin u).1 = ⟨u.1, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have hu2 : (toFin u).2 = ⟨u.2, by omega⟩ := Fin.ext (Nat.min_eq_left huB.2)
      have hv1 : (toFin v).1 = ⟨v.1, by omega⟩ := Fin.ext (Nat.min_eq_left (by omega))
      have hv2 : (toFin v).2 = ⟨v.2, by omega⟩ := Fin.ext (Nat.min_eq_left hvB.2)
      rw [hu1, hu2, hv1, hv2] at heq
      omega
  rcases nested_collision a hs (toFin p) (toFin q) hne he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [toFin, Fin.lt_def] at h1 h2
    exact finish p hp q hq (by omega) (by omega) he
  · simp only [toFin, Fin.lt_def] at h1 h2
    exact finish q hq p hp (by omega) (by omega) he.symm

def Valid (d L T : ℕ) (allowGen : Bool) (a : Fin (d + 1) → ℕ) : Prop :=
  StrictMono a ∧ a 0 = 0 ∧ (Finset.univ.image a).gcd id = 1 ∧
  L ≤ a (Fin.last d) ∧ (restrictedSumset (Finset.univ.image a)).card < T ∧
  (allowGen = true →
    (∀ i : Fin (d + 1), 3 ≤ i.val → ∃ p q : Fin (d + 1),
      0 < p.val ∧ p.val < q.val ∧ q.val < i.val ∧ a 0 + a i = a p + a q) ∧
    (∀ i : Fin (d + 1), i.val + 3 < d + 1 → ∃ p q : Fin (d + 1),
      i.val < p.val ∧ p.val < q.val ∧ q.val < d ∧ a i + a (Fin.last d) = a p + a q))

def revSeq {d : ℕ} (a : Fin (d + 1) → ℕ) : Fin (d + 1) → ℕ :=
  fun i => a (Fin.last d) - a ⟨d - i.val, by omega⟩

lemma revSeq_gaps {d : ℕ} (a : Fin (d + 1) → ℕ) (hs : StrictMono a) :
    gapsOf (revSeq a) = (gapsOf a).reverse := by
  unfold gapsOf
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < d := by simpa using h1
    rw [List.getElem_map, List.getElem_reverse, List.getElem_map]
    simp only [List.getElem_finRange, List.length_map, List.length_finRange, revSeq]
    have h1a : a ⟨d - ((Fin.cast (List.length_finRange) ⟨i, by rw [List.length_finRange]; exact hi⟩ : Fin d).succ : Fin (d + 1)).val, by omega⟩ =
        a ((Fin.cast (List.length_finRange) ⟨d - 1 - i, by rw [List.length_finRange]; omega⟩ : Fin d).castSucc) :=
      congrArg a (Fin.ext (by simp; omega))
    have h2a : a ⟨d - ((Fin.cast (List.length_finRange) ⟨i, by rw [List.length_finRange]; exact hi⟩ : Fin d).castSucc : Fin (d + 1)).val, by omega⟩ =
        a ((Fin.cast (List.length_finRange) ⟨d - 1 - i, by rw [List.length_finRange]; omega⟩ : Fin d).succ) :=
      congrArg a (Fin.ext (by simp; omega))
    rw [h1a, h2a]
    have hle1 : a ((Fin.cast (List.length_finRange) ⟨d - 1 - i, by rw [List.length_finRange]; omega⟩ : Fin d).castSucc) ≤ a (Fin.last d) := hs.monotone (Fin.le_last _)
    have hle2 : a ((Fin.cast (List.length_finRange) ⟨d - 1 - i, by rw [List.length_finRange]; omega⟩ : Fin d).succ) ≤ a (Fin.last d) := hs.monotone (Fin.le_last _)
    omega

lemma mem_restricted_iff {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x + y = s := by
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter, Prod.exists]
  aesop

lemma revSeq_valid {d L T : ℕ} {allowGen : Bool} {a : Fin (d + 1) → ℕ}
    (hv : Valid d L T allowGen a) : Valid d L T allowGen (revSeq a) := by
  obtain ⟨hs, hz, hg, hl, hb, hgen⟩ := hv
  have hle : ∀ i : Fin (d + 1), a i ≤ a (Fin.last d) := fun i => hs.monotone (Fin.le_last i)
  have hb_sm : StrictMono (revSeq a) := by
    intro i j hij
    have hlt : (⟨d - j.val, by omega⟩ : Fin (d + 1)) < ⟨d - i.val, by omega⟩ := by
      simp [Fin.lt_def]; omega
    have h1 := hs hlt
    have h2 := hle ⟨d - i.val, by omega⟩
    dsimp [revSeq]; omega
  have hb_0 : revSeq a 0 = 0 := by simp [revSeq, Fin.last]
  have hb_last : L ≤ revSeq a (Fin.last d) := by
    have h0 : (⟨d - d, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp)
    dsimp [revSeq]; rw [h0, hz]; omega
  have him : Finset.univ.image (revSeq a) = (Finset.univ.image a).image (fun x => a (Fin.last d) - x) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨a ⟨d - i.val, by omega⟩, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨⟨d - i.val, by omega⟩, ?_⟩
      dsimp [revSeq]; congr 2; exact Fin.ext (by dsimp; omega)
  have hA_le : ∀ x ∈ Finset.univ.image a, x ≤ a (Fin.last d) := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hle i
  have hb_gcd : (Finset.univ.image (revSeq a)).gcd id = 1 := by
    rw [him]
    apply Nat.eq_one_of_dvd_one
    have h1 : ((Finset.univ.image a).image (fun x => a (Fin.last d) - x)).gcd id ∣
        (Finset.univ.image a).gcd id := by
      apply Finset.dvd_gcd_iff.mpr
      intro x hx
      have hlR : a (Fin.last d) ∈ (Finset.univ.image a).image (fun y => a (Fin.last d) - y) :=
        Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hz⟩, by omega⟩
      have hxR : a (Fin.last d) - x ∈ (Finset.univ.image a).image (fun y => a (Fin.last d) - y) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hd := Nat.dvd_sub (Finset.gcd_dvd hlR (f := id)) (Finset.gcd_dvd hxR (f := id))
      simpa only [id_eq, Nat.sub_sub_self (hA_le x hx)] using hd
    rwa [hg] at h1
  have hb_card : (restrictedSumset (Finset.univ.image (revSeq a))).card < T := by
    rw [him]
    have hrefl : restrictedSumset ((Finset.univ.image a).image (fun x => a (Fin.last d) - x)) =
        (restrictedSumset (Finset.univ.image a)).image (fun s => 2 * a (Fin.last d) - s) := by
      ext s
      constructor
      · intro hs'
        obtain ⟨x, hx, y, hy, hne, rfl⟩ := mem_restricted_iff.mp hs'
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have := hA_le u hu; have := hA_le v hv
        exact Finset.mem_image.mpr ⟨u + v, add_mem_restrictedSumset hu hv (by omega), by omega⟩
      · intro hs'
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs'
        obtain ⟨u, hu, v, hv, hne, rfl⟩ := mem_restricted_iff.mp hw
        have := hA_le u hu; have := hA_le v hv
        exact mem_restricted_iff.mpr ⟨a (Fin.last d) - u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
          a (Fin.last d) - v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, by omega, by omega⟩
    rw [hrefl]
    have hci : ((restrictedSumset (Finset.univ.image a)).image (fun s => 2 * a (Fin.last d) - s)).card =
        (restrictedSumset (Finset.univ.image a)).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy he
      obtain ⟨u1, hu1, v1, hv1, _, rfl⟩ := mem_restricted_iff.mp hx
      obtain ⟨u2, hu2, v2, hv2, _, rfl⟩ := mem_restricted_iff.mp hy
      have := hA_le u1 hu1; have := hA_le v1 hv1; have := hA_le u2 hu2; have := hA_le v2 hv2
      dsimp at he; omega
    rw [hci]; exact hb
  refine ⟨hb_sm, hb_0, hb_gcd, hb_last, hb_card, fun hag => ?_⟩
  obtain ⟨hgl, hgr⟩ := hgen hag
  constructor
  · intro i hi
    obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgr ⟨d - i.val, by omega⟩ (by dsimp; omega)
    dsimp only at hp hpq hqi
    refine ⟨⟨d - q.val, by omega⟩, ⟨d - p.val, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
    have hp9 := hle p; have hq9 := hle q; have hi9 := hle ⟨d - i.val, by omega⟩
    have hfp : (⟨d - (d - p.val), by omega⟩ : Fin (d + 1)) = p := Fin.ext (by dsimp; omega)
    have hfq : (⟨d - (d - q.val), by omega⟩ : Fin (d + 1)) = q := Fin.ext (by dsimp; omega)
    have hf0 : (⟨d - (0 : Fin (d + 1)).val, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [Fin.last])
    dsimp only [revSeq]
    rw [hfp, hfq, hf0]
    omega
  · intro i hi
    obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgl ⟨d - i.val, by omega⟩ (by dsimp; omega)
    dsimp only at hp hpq hqi
    refine ⟨⟨d - q.val, by omega⟩, ⟨d - p.val, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_⟩
    have hp9 := hle p; have hq9 := hle q; have hi9 := hle ⟨d - i.val, by omega⟩
    have hfp : (⟨d - (d - p.val), by omega⟩ : Fin (d + 1)) = p := Fin.ext (by dsimp; omega)
    have hfq : (⟨d - (d - q.val), by omega⟩ : Fin (d + 1)) = q := Fin.ext (by dsimp; omega)
    have hfd : (⟨d - (Fin.last d).val, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [Fin.last])
    dsimp only [revSeq]
    rw [hfp, hfq, hfd, hz]
    rw [hz] at he
    omega

lemma checkStep_sound {d L T : ℕ} {allowGen : Bool} {goalRows : List (List ℤ)}
    (nodes : List Node) (idx : ℕ)
    (hnodes_len : ∀ t < idx, ∀ nd, nodes[t]? = some nd → ∀ r ∈ nd.eqs, r.length = d)
    (ih : ∀ t < idx, ∀ nd, nodes[t]? = some nd →
      ∀ a, Valid d L T allowGen a → (∀ r ∈ nd.eqs, dot r (gapsOf a) = 0) →
        !goalRows.isEmpty = true ∧ ∀ r ∈ goalRows, dot r (gapsOf a) = 0)
    (a : Fin (d + 1) → ℕ) (hv : Valid d L T allowGen a)
    (E : List (List ℤ)) (hE : ∀ r ∈ E, r.length = d ∧ dot r (gapsOf a) = 0)
    (row : List ℤ) (hrow : row.length = d ∧ dot row (gapsOf a) = 0)
    (st : Step) (hst : checkStep d goalRows.isEmpty nodes idx E row st = true) :
    !goalRows.isEmpty = true ∧ ∀ r ∈ goalRows, dot r (gapsOf a) = 0 := by
  have hE' : ∀ r ∈ row :: E, r.length = d ∧ dot r (gapsOf a) = 0 := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr; exact hrow; exact hE r hr
  cases st with
  | farkas ws =>
    simp only [checkStep] at hst
    have hpos := dot_pos_of_isPosNonnegAux _ (gapsOf a) false
      (by rw [linComb_length d ws (row :: E) (fun r hr => (hE' r hr).1), gapsOf_length])
      (gapsOf_pos a hv.1) hst
    simp only [Bool.false_eq_true, ite_false] at hpos
    have h0 := dot_linComb d ws (row :: E) (gapsOf a) hE'
    omega
  | jump target Ds M =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hst
    cases hget : nodes[target]? with
    | none => rw [hget] at hst; simp at hst
    | some nd =>
      rw [hget] at hst
      exact ih target hst.1 nd hget a hv (checkImplies_sound d (gapsOf a) (row :: E) hE' nd.eqs Ds M hst.2)
  | jumpRefl target Ds M =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hst
    cases hget : nodes[target]? with
    | none => rw [hget] at hst; simp at hst
    | some nd =>
      rw [hget] at hst
      have himp := checkImplies_sound d (gapsOf a) (row :: E) hE' (nd.eqs.map List.reverse) Ds M hst.2
      have hsat_rev : ∀ r ∈ nd.eqs, dot r (gapsOf (revSeq a)) = 0 := by
        intro r hr
        have hrr := himp r.reverse (List.mem_map.mpr ⟨r, hr, rfl⟩)
        have hlen_r := hnodes_len target hst.1.2 nd hget r hr
        rw [revSeq_gaps a hv.1, ← dot_reverse r (gapsOf a) (by rw [gapsOf_length]; exact hlen_r)]
        exact hrr
      have hres := ih target hst.1.2 nd hget (revSeq a) (revSeq_valid hv) hsat_rev
      rw [hst.1.1] at hres
      simp at hres

lemma checkQuadSteps_sound (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) :
    ∀ (qs : List (ℕ × ℕ × ℕ × ℕ)) (ss : List Step),
      checkQuadSteps d allowRefl nodes idx E qs ss = true →
      ∀ r ∈ qs, ∃ s, checkStep d allowRefl nodes idx E (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) s = true
  | [], [], _, _, hr => by simp at hr
  | q :: qs, s :: ss, h, r, hr => by
    simp only [checkQuadSteps, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨s, h.1⟩
    · exact checkQuadSteps_sound d allowRefl nodes idx E qs ss h.2 r hr
  | _ :: _, [], h, _, _ => by simp [checkQuadSteps] at h
  | [], _ :: _, h, _, _ => by simp [checkQuadSteps] at h

lemma checkGenLSteps_sound (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) (i : ℕ) :
    ∀ (pqs : List (ℕ × ℕ)) (ss : List Step),
      checkGenLSteps d allowRefl nodes idx E i pqs ss = true →
      ∀ pq ∈ pqs, ∃ s, checkStep d allowRefl nodes idx E (quadRow d 0 i pq.1 pq.2) s = true
  | [], [], _, _, hr => by simp at hr
  | pq :: pqs, s :: ss, h, x, hx => by
    simp only [checkGenLSteps, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, h.1⟩
    · exact checkGenLSteps_sound d allowRefl nodes idx E i pqs ss h.2 x hx
  | _ :: _, [], h, _, _ => by simp [checkGenLSteps] at h
  | [], _ :: _, h, _, _ => by simp [checkGenLSteps] at h

lemma checkGenRSteps_sound (d : ℕ) (allowRefl : Bool) (nodes : List Node) (idx : ℕ) (E : List (List ℤ)) (i : ℕ) :
    ∀ (pqs : List (ℕ × ℕ)) (ss : List Step),
      checkGenRSteps d allowRefl nodes idx E i pqs ss = true →
      ∀ pq ∈ pqs, ∃ s, checkStep d allowRefl nodes idx E (quadRow d i d pq.1 pq.2) s = true
  | [], [], _, _, hr => by simp at hr
  | pq :: pqs, s :: ss, h, x, hx => by
    simp only [checkGenRSteps, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s, h.1⟩
    · exact checkGenRSteps_sound d allowRefl nodes idx E i pqs ss h.2 x hx
  | _ :: _, [], h, _, _ => by simp [checkGenRSteps] at h
  | [], _ :: _, h, _, _ => by simp [checkGenRSteps] at h

theorem checkDAG_sound {d L T : ℕ} {allowGen : Bool} {goalRows : List (List ℤ)}
    (nodes : List Node)
    (hok : ∀ idx < nodes.length, checkNode d L T allowGen goalRows nodes idx = true) :
    ∀ idx < nodes.length, ∀ nd, nodes[idx]? = some nd →
      ∀ a, Valid d L T allowGen a → (∀ r ∈ nd.eqs, dot r (gapsOf a) = 0) →
        !goalRows.isEmpty = true ∧ ∀ r ∈ goalRows, dot r (gapsOf a) = 0 := by
  have hlen_all : ∀ t < nodes.length, ∀ nd, nodes[t]? = some nd → ∀ r ∈ nd.eqs, r.length = d := by
    intro t ht nd hget
    have hck := hok t ht
    simp only [checkNode, hget, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hck
    exact hck.1
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hidx nd hget a hv hsat
    have hck := hok idx hidx
    simp only [checkNode, hget, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hck
    have hE : ∀ r ∈ nd.eqs, r.length = d ∧ dot r (gapsOf a) = 0 :=
      fun r hr => ⟨hck.1 r hr, hsat r hr⟩
    have hlen_lt : ∀ t < idx, ∀ nd', nodes[t]? = some nd' → ∀ r ∈ nd'.eqs, r.length = d :=
      fun t ht => hlen_all t (lt_trans ht hidx)
    have ih' : ∀ t < idx, ∀ nd', nodes[t]? = some nd' →
        ∀ a', Valid d L T allowGen a' → (∀ r ∈ nd'.eqs, dot r (gapsOf a') = 0) →
          !goalRows.isEmpty = true ∧ ∀ r ∈ goalRows, dot r (gapsOf a') = 0 :=
      fun t ht => ih t ht (lt_trans ht hidx)
    cases hact : nd.act with
    | farkas ws =>
      rw [hact] at hck
      have hpos := dot_pos_of_isPosNonnegAux _ (gapsOf a) false
        (by rw [linComb_length d ws nd.eqs (fun r hr => (hE r hr).1), gapsOf_length])
        (gapsOf_pos a hv.1) hck.2
      simp only [Bool.false_eq_true, ite_false] at hpos
      have h0 := dot_linComb d ws nd.eqs (gapsOf a) hE
      omega
    | chain P ws =>
      rw [hact] at hck
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hck
      have hinc := checkChainSteps_inc a hv.1 hv.2.1 nd.eqs hE P ws hck.2.1.2 hck.2.2
      have hcard := distinct_sums_card_le a hv.1 P hck.2.1.1 hck.2.1.2 (strictIncNat_nodup hinc)
      have hb := hv.2.2.2.2.1
      omega
    | ray u Ds W_eq W_sums =>
      rw [hact] at hck
      exact False.elim (checkRay_false a hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
        nd.eqs hE u Ds W_eq W_sums hck.2)
    | coll P steps =>
      rw [hact] at hck
      simp only [Bool.and_eq_true] at hck
      obtain ⟨r, hr, hdot⟩ := collision_nested a hv.1 hv.2.1 P hck.2.1 hv.2.2.2.2.1
      obtain ⟨s, hs_step⟩ := checkQuadSteps_sound d goalRows.isEmpty nodes idx nd.eqs (nestedQuads P) steps hck.2.2 r hr
      exact checkStep_sound nodes idx hlen_lt ih' a hv nd.eqs hE
        (quadRow d r.1 r.2.2.2 r.2.1 r.2.2.1) ⟨quadRow_length _ _ _ _ _, hdot⟩ s hs_step
    | genL i steps =>
      rw [hact] at hck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
      obtain ⟨hgl, _⟩ := hv.2.2.2.2.2 hck.2.1.1.1
      obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgl ⟨i, Nat.lt_succ_of_le hck.2.1.2⟩ hck.2.1.1.2
      dsimp only at hqi
      have hmem : (p.val, q.val) ∈ genLCands i := by
        unfold genLCands
        apply List.mem_flatMap.mpr
        refine ⟨p.val, List.mem_range.mpr (by omega), ?_⟩
        rw [if_pos hp]
        exact List.mem_map.mpr ⟨q.val, List.mem_filter.mpr ⟨List.mem_range.mpr hqi, by simp [hpq]⟩, rfl⟩
      obtain ⟨s, hs_step⟩ := checkGenLSteps_sound d goalRows.isEmpty nodes idx nd.eqs i (genLCands i) steps hck.2.2 _ hmem
      have hdot : dot (quadRow d 0 i p.val q.val) (gapsOf a) = 0 := by
        rw [dot_quadRow a hv.2.1 0 i p.val q.val (Nat.zero_le d) hck.2.1.2 (by omega) (by omega)]
        have h0_eq : (⟨0, Nat.lt_succ_of_le (Nat.zero_le d)⟩ : Fin (d + 1)) = 0 := Fin.ext rfl
        have hp_eq : (⟨p.val, by omega⟩ : Fin (d + 1)) = p := Fin.ext rfl
        have hq_eq : (⟨q.val, by omega⟩ : Fin (d + 1)) = q := Fin.ext rfl
        rw [h0_eq, hp_eq, hq_eq]
        omega
      exact checkStep_sound nodes idx hlen_lt ih' a hv nd.eqs hE
        (quadRow d 0 i p.val q.val) ⟨quadRow_length _ _ _ _ _, hdot⟩ s hs_step
    | genR i steps =>
      rw [hact] at hck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
      obtain ⟨_, hgr⟩ := hv.2.2.2.2.2 hck.2.1.1
      obtain ⟨p, q, hp, hpq, hqi, he⟩ := hgr ⟨i, by omega⟩ (by dsimp; omega)
      dsimp only at hp
      have hmem : (p.val, q.val) ∈ genRCands d i := by
        unfold genRCands
        apply List.mem_flatMap.mpr
        refine ⟨p.val, List.mem_range.mpr (by omega), ?_⟩
        rw [if_pos hp]
        exact List.mem_map.mpr ⟨q.val, List.mem_filter.mpr ⟨List.mem_range.mpr hqi, by simp [hpq]⟩, rfl⟩
      obtain ⟨s, hs_step⟩ := checkGenRSteps_sound d goalRows.isEmpty nodes idx nd.eqs i (genRCands d i) steps hck.2.2 _ hmem
      have hdot : dot (quadRow d i d p.val q.val) (gapsOf a) = 0 := by
        rw [dot_quadRow a hv.2.1 i d p.val q.val (by omega) (le_refl d) (by omega) (by omega)]
        have hp_eq : (⟨p.val, by omega⟩ : Fin (d + 1)) = p := Fin.ext rfl
        have hq_eq : (⟨q.val, by omega⟩ : Fin (d + 1)) = q := Fin.ext rfl
        have hd_eq : (⟨d, Nat.lt_succ_of_le (le_refl d)⟩ : Fin (d + 1)) = Fin.last d := Fin.ext rfl
        rw [hp_eq, hq_eq, hd_eq]
        omega
      exact checkStep_sound nodes idx hlen_lt ih' a hv nd.eqs hE
        (quadRow d i d p.val q.val) ⟨quadRow_length _ _ _ _ _, hdot⟩ s hs_step
    | goal Ds M =>
      rw [hact] at hck
      simp only [Bool.and_eq_true] at hck
      exact ⟨by simpa using hck.2.1, checkImplies_sound d (gapsOf a) nd.eqs hE goalRows Ds M hck.2.2⟩


private def cert_nodes : List Node := [
  ⟨[[1,0,0,0,0,0,0,(-1),(-2)],[0,1,0,0,0,0,0,(-1),(-2)],[0,0,1,0,0,0,0,(-1),(-2)],[0,0,0,1,0,0,0,(-1),(-2)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,7),(1,8),(1,9),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(5,8)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[(-1),0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,(-1),0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,(-1),0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,(-1),0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,(-1),0,0],[0,0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(2,4),(0,6),(3,4),(0,8),(0,9),(1,8),(1,9),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,0,0,0,(-1),0,0],[(-1),(-1),0,0,1,0,0],[1,1,0,0,(-1),(-1),0],[(-1),(-1),(-1),0,1,1,0],[1,1,1,0,(-1),(-1),0],[0,0,0,0,0,0,0],[(-1),0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,(-1),0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,(-1),0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,(-1),0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,(-1),0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-3)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,1,1,1,3,2,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-3),0,0,0,1,0,0,0],[(-2),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),0],[0,1,0,0,0,0,0,(-1),0],[0,0,1,0,0,0,0,(-1),0],[0,0,0,1,0,0,0,(-1),0],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 3 [.farkas [1,0,0,0,1,0,0,0],.farkas [1,0,0,0,1,0,0,0],.farkas [1,0,0,0,1,0,0,0],.jump 2 [1,1,1,1,1,1,1,1] [[(-1),1,0,0,(-1),0,0,0],[(-1),0,1,0,(-1),0,0,0],[(-1),0,0,1,(-1),0,0,0],[(-1),0,0,0,0,0,0,0],[(-1),0,0,0,(-1),1,0,0],[(-1),0,0,0,(-1),0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,0,0,(-1),0,0,0]],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-2),0,0,0,0,(-1),0,0],.farkas [(-2),0,0,0,0,(-1),0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,(-1),0,0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(1,5),(2,5),(3,5),(2,6),(3,6),(3,7),(3,8),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [1,0,1,0,(-1),0,0],.jump 0 [1,1,1,1,1,1,1] [[(-1),1,(-1),0,1,0,0],[(-1),0,0,0,1,0,0],[(-1),0,(-1),1,1,0,0],[(-1),0,(-1),0,1,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 1 [1,1,1,1,1,1,1] [[(-1),1,0,(-1),0,1,0],[(-1),0,1,(-1),0,1,0],[(-1),0,0,0,0,1,0],[(-1),0,0,(-1),0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,1],.jump 3 [1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0],[(-1),0,1,0,0,0,0],[(-1),0,0,1,0,0,0],[(-1),0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(0,6),(0,7),(0,8),(2,6),(2,7),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9),(7,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,(-1),0,0,0,0],[0,0,0,0,0,0],[0,0,(-1),0,0,0],[0,0,0,0,0,0],[0,0,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-3)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(2,5),(3,5),(4,5),(3,6),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 2 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [1,0,1,0,(-1),0,0,0],.farkas [1,0,0,1,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,1,0],.farkas [(-1),0,0,0,(-1),0,1,1],.farkas [(-1),0,0,0,(-1),0,0,1],.farkas [(-1),0,0,0,(-1),0,0,1],.farkas [(-1),0,0,0,0,(-1),0,1]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),0],[0,0,1,0,0,0,0,(-1),0],[0,0,0,1,0,0,0,(-1),0],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 3 [.farkas [1,0,0,1,0,0,0],.farkas [1,0,0,1,0,0,0],.farkas [1,0,0,1,0,0,0],.jump 6 [1,1,1,1,1,1,1] [[(-1),1,0,(-1),0,0,0],[(-1),0,1,(-1),0,0,0],[(-1),0,0,0,0,0,0],[(-1),0,0,(-1),1,0,0],[(-1),0,0,(-1),0,1,0],[0,0,0,0,0,0,1],[(-1),0,0,(-1),0,0,0]],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-2),0,0,0,(-1),0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(3,5),(2,6),(3,6),(3,7),(3,8),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 4 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 5 [1,1,1,1,1,1] [[(-1),1,(-1),0,1,0],[(-1),0,0,0,1,0],[(-1),0,(-1),0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.farkas [(-1),0,0,(-1),0,1],.jump 7 [1,1,1,1,1,1] [[(-1),1,0,0,0,0],[(-1),0,1,0,0,0],[(-1),0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.farkas [(-1),0,0,(-1),0,1],.farkas [(-1),0,0,(-1),0,0],.farkas [(-1),0,0,(-1),0,0],.farkas [(-1),0,0,(-1),0,1],.farkas [(-1),0,0,(-1),0,1],.farkas [(-1),0,0,(-1),0,0],.farkas [(-1),0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(2,3),(0,5),(2,4),(0,6),(0,7),(0,8),(0,9),(2,7),(1,9),(2,9),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[(-1),0,0,1,0,0,0],[1,1,0,(-1),(-1),0,0],[(-1),0,0,0,1,0,0],[1,1,0,0,(-1),(-1),0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[(-1),0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,(-1),0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,(-1),0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,(-1),0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,(-1),0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(0,7),(1,6),(1,7),(3,5),(2,7),(4,5),(3,7),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [1,1,0,0,0,(-1),0],.farkas [1,1,0,0,0,(-1),0],.farkas [1,1,0,0,(-1),(-1),0],.farkas [1,1,0,0,0,(-1),0],.farkas [(-1),(-1),0,0,0,0,1],.farkas [(-1),(-1),(-1),0,0,1,1],.farkas [(-1),(-1),(-1),(-1),0,1,1],.farkas [(-1),0,(-1),0,0,0,1],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,(-1),0,0,1,0],.farkas [(-1),0,(-1),(-1),0,1,0],.jump 9 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,(-1),0,0,1,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,(-1),(-1),0,1,1],.farkas [(-1),0,(-1),0,0,0,1],.farkas [(-1),0,0,0,(-1),0,1],.farkas [1,0,1,0,0,(-1),0],.farkas [(-1),0,(-1),(-1),0,1,1],.farkas [(-1),0,(-1),(-1),0,0,1],.farkas [(-1),0,0,0,(-1),0,1],.farkas [1,0,0,1,0,(-1),0],.farkas [(-1),0,0,(-1),0,0,1],.farkas [(-1),0,0,(-1),(-1),0,1],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,8),(1,9),(2,8),(2,9),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[(-1),0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,(-1),0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,(-1),0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,(-1),0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,(-1),0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,(-1),0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-2)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,2,1,1,2,2,1,1,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-2),0,0,0,1,0,0,0],[(-2),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,(-1),(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,1,0,0,(-1),(-1),0],.farkas [1,1,1,0,0,(-1),(-1),0],.farkas [(-1),0,(-1),0,0,0,1,0],.jump 12 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,1,2,1,0,(-1),(-1),0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,1,1,1,0,0,(-1),0],[1,1,1,1,0,(-1),0,0],[0,0,0,0,0,0,0,1],[1,1,1,1,0,(-1),(-1),0]],.farkas [(-1),0,(-1),0,0,0,1,0],.farkas [(-1),0,(-1),0,0,0,1,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),0],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,(-1),0],[0,0,0,1,0,0,0,(-1),0],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,(-1),(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,1,0,0,(-1),(-1),0],.farkas [1,1,1,0,0,(-1),(-1),0],.farkas [(-1),0,(-1),0,0,0,1,0],.jump 12 [1,1,1,1,1,1,1,1] [[(-1),0,(-1),(-1),0,1,1,0],[(-1),(-1),0,(-1),0,1,1,0],[(-1),(-1),(-1),0,0,1,1,0],[(-1),(-1),(-1),(-1),1,1,1,0],[(-1),(-1),(-1),(-1),0,2,1,0],[(-1),(-1),(-1),(-1),0,1,2,0],[0,0,0,0,0,0,0,1],[(-1),(-1),(-1),(-1),0,1,1,0]],.farkas [(-1),0,(-1),0,0,0,1,0],.farkas [(-1),0,(-1),0,0,0,1,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(1,7),(2,6),(2,7),(3,6),(3,7),(3,8),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 11 [1,1,1,1,1,1,1] [[1,1,1,0,0,0,0],[0,0,1,0,0,0,0],[1,0,1,1,0,0,0],[1,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [1,0,1,0,(-1),0,0],.farkas [1,0,1,0,(-1),(-1),0],.farkas [1,0,1,0,0,(-1),0],.farkas [(-1),0,(-1),0,0,0,1],.farkas [(-1),0,(-1),0,0,0,1],.farkas [(-1),0,0,0,(-1),0,1],.jump 13 [1,1,1,1,1,1,1] [[(-1),1,0,(-1),0,0,1],[0,0,1,0,0,0,0],[(-1),0,0,0,0,0,1],[(-1),0,0,(-1),0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,1],.jump 14 [1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0],[0,0,1,0,0,0,0],[(-1),0,0,1,0,0,0],[(-1),0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-2)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,1,1,1,2,2,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-2),0,0,0,1,0,0,0],[(-2),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),0],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(2,5),(3,5),(2,6),(4,5),(3,6),(4,6),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 16 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,(-1),0,1,1,0,0],[(-1),0,(-1),0,1,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,(-1),0,1,0,0,0]],.farkas [1,0,0,1,0,(-1),0,0],.farkas [1,0,0,1,0,(-1),(-1),0],.farkas [1,0,0,1,0,0,(-1),0],.jump 16 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,1,1,0,(-1),0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,1,1,1,(-1),0],[1,0,0,1,1,0,0,0],[0,0,0,0,0,0,0,1],[1,0,0,1,1,0,(-1),0]],.farkas [1,0,0,0,1,0,(-1),0],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,1,0,0,0,(-1),(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 3 [.farkas [1,0,1,0,0,0,0],.farkas [1,0,1,0,0,0,0],.farkas [1,0,1,0,0,0,0],.jump 17 [1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0],[1,0,1,0,0,0,0],[(-1),0,0,1,0,0,0],[(-1),0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 17 [1,1,1,1,1,1,1] [[(-1),1,0,0,(-1),0,1],[1,0,1,0,1,0,(-1)],[(-1),0,0,1,(-1),0,1],[(-1),0,0,0,(-1),0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,2,0,0,0,(-1),(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(2,3),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(0,8),(1,8),(2,8),(3,8),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,(-1)],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 5 [.farkas [1,1,0,0,0,0],.farkas [1,1,0,(-1),0,0],.jump 10 [1,1,1,1,1,1] [[(-1),0,0,1,0,0],[(-1),(-1),1,1,0,0],[(-1),(-1),0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 15 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),(-1),0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 18 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),(-1),0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 19 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),(-1),(-1),1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,1,1,1,1,2,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-2),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-3)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-2)]], .ray [1,1,1,1,1,3,1,2,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-3),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-2),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-4)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-3)]], .ray [1,1,1,1,1,4,1,3,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-4),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-3),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,1,0,(-1),0,(-1),0],.farkas [1,1,1,0,0,(-1),(-1),0],.jump 21 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,1,1,0,0,0,0,0],[0,0,0,0,0,0,0,1],[1,1,1,0,0,0,(-1),0]],.jump 21 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,1,1,1,0,(-1),0,0],[0,0,0,0,0,0,0,1],[1,1,1,1,0,(-1),(-1),0]],.jump 22 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,1,1,1,0,0,0,0],[0,0,0,0,0,0,0,1],[1,1,1,1,0,0,(-1),0]],.jump 23 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,1,1,1,1,0,0,0],[0,0,0,0,0,0,0,1],[1,1,1,1,1,0,(-1),0]]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,2,1,1,1,2,1,1,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-2),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-3)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-2)]], .ray [1,2,1,1,1,3,1,2,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-3),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-2),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(3,5),(2,6),(4,5),(3,6),(4,6),(3,8),(5,6),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [(-1),0,(-1),0,1,0,0,0],.farkas [1,0,0,1,0,0,(-1),0],.farkas [1,0,0,1,0,0,(-1),0],.jump 25 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,0,1,1,0,0,0],[0,0,0,0,0,0,0,1],[1,0,0,1,1,0,(-1),0]],.farkas [1,0,0,0,1,0,(-1),0],.farkas [1,0,0,0,1,0,(-1),0],.farkas [1,0,0,0,1,0,0,(-1)],.jump 25 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,0,0,1,1,1,(-1)],[0,0,0,0,0,0,0,1],[1,0,0,0,1,1,0,(-1)]],.jump 26 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,0,0,1,1,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,1,1,0,0]],.farkas [(-1),0,0,0,0,0,(-1),0],.farkas [1,0,0,0,0,1,0,(-1)],.jump 25 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,0,1,0,0]],.farkas [(-1),0,0,0,0,0,(-1),0],.farkas [(-1),0,0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-3)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,3,1,1,1,2,1,1,1] [1,1,1,1,1,1,1,1] [[(-3),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-2),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .genL 6 [.farkas [2,2,0,0,0,(-1),0,0],.farkas [2,2,0,0,0,(-1),0,0],.farkas [1,1,0,0,0,(-1),0,0],.farkas [1,1,0,0,0,(-1),0,0],.jump 28 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),(-1),0,1,1,1,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.jump 25 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),(-1),0,0,1,1,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.jump 21 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),(-1),0,0,0,1,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.jump 21 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),(-1),(-1),0,1,1,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [(-1),(-1),(-1),0,0,1,0,0],.farkas [(-1),0,(-1),(-1),0,1,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(1,5),(2,4),(3,4),(3,5),(2,6),(4,5),(3,6),(4,6),(5,6),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 24 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 27 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,1,1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 24 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,0,1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,(-1),0,1,0,0],.farkas [1,0,1,0,0,(-1),0],.farkas [1,0,1,0,0,(-1),0],.jump 29 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,1,0,0,0],[0,0,0,0,0,0,1],[1,0,1,1,0,(-1),0]],.farkas [1,0,0,1,0,(-1),0],.farkas [1,0,0,0,1,0,(-1)],.jump 29 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]],.farkas [(-1),0,0,0,0,(-1),0],.farkas [(-1),0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-2)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-2)],[0,0,0,1,0,0,0,0,(-2)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-3)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-2)]], .ray [2,1,2,2,1,3,1,2,1] [1,1,1,1,1,1,1,1] [[(-1),2,0,0,0,0,0,0],[(-2),0,2,0,0,0,0,0],[(-2),0,0,2,0,0,0,0],[(-1),0,0,0,2,0,0,0],[(-3),0,0,0,0,2,0,0],[(-1),0,0,0,0,0,2,0],[(-2),0,0,0,0,0,0,2],[(-1),0,0,0,0,0,0,0]] [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(0,6),(0,7),(1,6),(0,8),(0,9),(1,8),(1,9),(2,9),(3,8),(3,9),(4,8),(4,9),(5,9),(6,8),(6,9),(7,9)]⟩,
  ⟨[[2,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,2,0,0,0,0,0,(-1)],[0,0,0,2,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,2,0,0,(-3)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,2,(-1)]], .ray [1,2,1,1,2,3,2,1,2] [1,2,2,1,2,1,2,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-3),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] [(0,1),(0,2),(0,3),(0,4),(1,4),(0,5),(1,5),(3,4),(0,6),(1,6),(0,7),(0,8),(1,8),(0,9),(1,9),(3,8),(2,9),(3,9),(4,9),(5,9),(6,8),(6,9),(7,9)]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),0],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,(-1),0],[0,0,0,1,0,0,0,(-1),0],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 7 [.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.farkas [1,1,0,0,0,0,(-1),0],.jump 21 [1,1,1,1,1,1,1,1] [[(-1),0,0,0,0,0,0,1],[0,0,1,0,0,0,0,0],[(-1),(-1),0,1,0,0,0,1],[(-1),(-1),0,0,1,0,0,1],[0,0,0,0,0,1,0,0],[(-1),(-1),0,0,0,0,1,1],[0,0,0,0,0,0,0,1],[(-1),(-1),0,0,0,0,0,1]],.farkas [1,1,1,0,0,0,(-1),0],.farkas [1,1,1,0,0,0,(-1),0],.farkas [1,1,1,0,0,0,(-1),0],.farkas [(-1),0,(-1),0,0,0,0,1],.jump 31 [1,1,1,1,1,1,1,1] [[(-1),0,(-1),(-1),0,1,1,1],[0,0,1,0,0,0,0,0],[(-1),(-1),(-1),0,0,1,1,1],[(-1),(-1),(-1),(-1),1,1,1,1],[0,0,0,0,0,1,0,0],[(-1),(-1),(-1),(-1),0,1,2,1],[0,0,0,0,0,0,0,1],[(-1),(-1),(-1),(-1),0,1,1,1]],.jump 21 [1,1,1,1,1,1,1,1] [[(-1),0,(-1),(-1),0,0,1,1],[0,0,1,0,0,0,0,0],[(-1),(-1),(-1),0,0,0,1,1],[(-1),(-1),(-1),(-1),1,0,1,1],[0,0,0,0,0,1,0,0],[(-1),(-1),(-1),(-1),0,0,2,1],[0,0,0,0,0,0,0,1],[(-1),(-1),(-1),(-1),0,0,1,1]],.farkas [(-1),0,(-1),0,0,0,0,1],.jump 32 [1,1,1,1,1,1,1,1] [[(-1),1,(-1),(-1),(-1),0,1,1],[0,0,1,0,0,0,0,0],[(-1),(-1),(-1),1,(-1),0,1,1],[(-1),(-1),(-1),(-1),1,0,1,1],[0,0,0,0,0,1,0,0],[(-1),(-1),(-1),(-1),(-1),0,3,1],[0,0,0,0,0,0,0,1],[(-1),(-1),(-1),(-1),(-1),0,1,1]],.farkas [(-1),0,(-1),0,0,0,0,1],.farkas [(-1),0,0,0,0,(-1),0,1]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-2)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-2)],[0,0,0,1,0,0,0,0,(-2)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [2,1,2,2,1,2,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),2,0,0,0,0,0,0],[(-2),0,2,0,0,0,0,0],[(-2),0,0,2,0,0,0,0],[(-1),0,0,0,2,0,0,0],[(-2),0,0,0,0,2,0,0],[(-1),0,0,0,0,0,2,0],[(-1),0,0,0,0,0,0,2],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(2,4),(2,5),(3,4),(3,5),(2,7),(4,5),(3,7),(4,6),(5,6),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [1,0,1,0,(-1),0,0,0],.farkas [(-1),0,0,(-1),0,1,0,0],.farkas [1,0,0,1,0,0,(-1),0],.farkas [1,0,0,1,0,0,(-1),0],.farkas [(-1),0,0,(-1),(-1),0,1,1],.farkas [(-1),0,0,(-1),(-1),0,0,1],.farkas [(-1),0,0,(-1),0,0,0,1],.farkas [1,0,0,0,1,0,(-1),0],.farkas [(-1),0,0,0,(-1),0,0,1],.farkas [(-1),0,0,0,(-1),0,0,1],.farkas [1,0,0,0,0,1,0,(-1)],.jump 34 [1,1,1,1,1,1,1,1] [[1,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,0],[1,0,0,1,0,1,0,0],[1,0,0,0,1,1,0,0],[0,0,0,0,0,1,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,0,1,0,0]],.farkas [(-1),0,0,0,0,0,(-1),0],.farkas [(-1),0,0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(2,4),(2,5),(1,6),(2,6),(2,7),(3,6),(3,7),(3,8),(5,6),(3,9),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 21 [1,1,1,1,1,1,1,1] [[1,1,1,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,1,1,0,0,0,0],[1,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [2,0,2,0,0,(-1),0,0],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,0,0,(-1),0,0],.jump 21 [1,1,1,1,1,1,1,1] [[(-1),1,0,(-1),0,0,1,0],[0,0,1,0,0,0,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,(-1),0,0,1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,1,0],.farkas [(-1),0,0,0,(-1),0,1,0],.jump 21 [1,1,1,1,1,1,1,1] [[(-1),1,0,0,(-1),0,1,1],[0,0,1,0,0,0,0,0],[(-1),0,0,1,(-1),0,1,1],[(-1),0,0,0,(-1),0,1,1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,0,1],.farkas [(-2),0,0,0,0,(-1),0,2],.jump 34 [1,1,1,1,1,1,1,1] [[(-1),1,0,0,(-1),0,1,1],[0,0,1,0,0,0,0,0],[(-1),0,0,1,(-1),0,1,1],[(-1),0,0,0,(-1),0,1,1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.jump 21 [1,1,1,1,1,1,1,1] [[(-1),1,0,0,(-1),0,0,1],[0,0,1,0,0,0,0,0],[(-1),0,0,1,(-1),0,0,1],[(-1),0,0,0,(-1),0,0,1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,0,0],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-2),0,0,0,0,(-1),0,0],.farkas [(-2),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,1]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(2,4),(2,5),(1,6),(3,5),(2,6),(3,6),(3,7),(4,6),(5,6),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 24 [1,1,1,1,1,1,1] [[1,1,1,0,0,0,0],[0,0,1,0,0,0,0],[1,0,1,1,0,0,0],[1,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [1,0,1,0,0,(-1),0],.farkas [1,0,1,0,0,(-1),0],.farkas [1,0,1,0,0,(-1),0],.jump 33 [1,1,1,1,1,1,1] [[(-1),1,(-1),(-1),0,1,0],[0,0,1,0,0,0,0],[(-1),0,(-1),0,0,1,0],[(-1),0,(-1),(-1),0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 35 [1,1,1,1,1,1,1] [[(-1),1,0,(-1),0,1,0],[0,0,1,0,0,0,0],[(-1),0,0,0,0,1,0],[(-1),0,0,(-1),0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 24 [1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,1],[0,0,1,0,0,0,0],[(-1),0,0,1,0,0,1],[(-1),0,0,0,0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,1],.farkas [1,0,0,0,1,0,(-1)],.jump 36 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]],.farkas [(-1),0,0,0,0,(-1),0],.farkas [(-1),0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,1,0,0,0,0,(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(2,3),(0,5),(1,5),(2,5),(3,5),(1,6),(0,7),(1,7),(4,6),(3,7),(4,7),(4,8),(3,9),(4,9),(5,9),(6,8),(6,9),(7,9),(8,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,0,0,0],[1,1,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,1,0,(-1),0],[1,1,0,0,0,(-1)],[0,0,0,0,0,0],[0,(-1),0,0,0,1],[0,1,0,0,0,(-1)],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,2,0,0,0,0,(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(2,3),(2,4),(0,5),(1,5),(2,5),(3,5),(4,5),(1,6),(2,6),(0,7),(1,7),(2,7),(3,7),(4,7),(1,9),(2,9),(3,9),(4,9),(5,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,1,0,(-1),0],[0,0,0,0,0,0],[1,1,0,0,0,(-1)],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,1,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 5 [.farkas [1,1,0,0,0,0],.farkas [1,1,0,0,0,0],.jump 30 [1,1,1,1,1,1] [[(-1),0,0,1,0,0],[(-1),(-1),1,1,0,0],[(-1),(-1),0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 37 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),(-1),0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 38 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),(-1),0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 39 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),(-1),(-1),1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 4 [.jump 8 [1,1,1,1,1] [[0,1,0,0,0],[0,0,1,0,0],[(-1),0,0,0,1],[0,0,0,1,0],[0,0,0,0,1]],.jump 20 [1,1,1,1,1] [[0,1,0,0,0],[0,0,1,0,0],[(-1),0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]],.jump 40 [1,1,1,1,1] [[0,1,0,0,0],[0,0,1,0,0],[(-1),0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]],.farkas [(-1),0,0,(-1),0],.farkas [(-1),0,0,(-1),0],.farkas [(-1),0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-2)],[0,0,1,0,0,0,0,(-1),(-2)],[0,0,0,1,0,0,0,(-1),(-2)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(2,5),(2,6),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(6,7),(5,9),(6,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,0,1,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,(-1),0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,(-1),0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,1,0,0,0,0,0,(-1),(-2)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(0,8),(0,9),(1,8),(1,9),(3,5),(2,8),(4,5),(3,8),(3,9),(4,8),(4,9),(6,7),(5,9),(6,9),(7,9),(8,9)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[(-1),0,0,0,0,1,0],[1,0,0,0,0,0,(-1)],[0,0,0,0,0,0,0],[(-1),0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,(-1),(-1),0,0,1,1],[0,0,1,0,0,0,(-1)],[0,0,(-1),(-1),0,1,1],[0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,0],[0,0,0,(-1),0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,(-1),0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-2)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-2)],[0,0,0,1,0,0,0,0,(-2)],[0,0,0,0,1,0,0,0,(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [2,1,2,2,2,1,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),2,0,0,0,0,0,0],[(-2),0,2,0,0,0,0,0],[(-2),0,0,2,0,0,0,0],[(-2),0,0,0,2,0,0,0],[(-1),0,0,0,0,2,0,0],[(-1),0,0,0,0,0,2,0],[(-1),0,0,0,0,0,0,2],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 7 [.farkas [1,1,0,(-1),0,0,0,0],.farkas [1,1,0,0,(-1),0,0,0],.farkas [1,1,0,0,0,(-1),0,0],.jump 44 [1,1,1,1,1,1,1,1] [[(-1),0,0,0,0,0,1,1],[0,0,1,0,0,0,0,0],[(-1),(-1),0,1,0,0,1,1],[(-1),(-1),0,0,1,0,1,1],[(-1),(-1),0,0,0,1,1,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),(-1),0,0,0,0,1,1]],.farkas [(-1),(-1),0,0,0,0,0,1],.farkas [1,1,1,0,(-1),(-1),0,0],.farkas [1,1,1,0,0,(-1),0,(-1)],.farkas [(-1),(-1),(-1),0,0,0,1,1],.farkas [(-1),(-1),0,0,0,0,0,1],.farkas [(-1),(-1),(-1),(-1),0,1,1,1],.farkas [(-1),(-1),0,(-1),0,0,1,1],.farkas [(-1),0,0,(-1),0,0,0,1],.farkas [(-1),(-1),0,(-1),(-1),0,1,1],.farkas [(-1),0,0,(-1),0,0,0,1],.farkas [(-1),0,0,(-1),0,0,0,1]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,0,0,(-1),0,0],.farkas [1,1,0,(-1),(-1),0,0],.farkas [1,1,0,0,(-1),0,0],.farkas [(-1),(-1),0,0,0,1,0],.jump 43 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),(-1),0,1,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 45 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),(-1),0,0,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),(-1),0,0,0,1,0],.farkas [(-1),(-1),(-1),0,1,1,0],.farkas [(-1),(-1),(-1),0,0,1,0],.farkas [(-1),0,(-1),0,0,1,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,1,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-2)]], .ray [1,1,1,1,1,1,1,2,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-2),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-3)]], .ray [1,1,1,1,1,1,1,3,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-3),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-4)]], .ray [1,1,1,1,1,1,1,4,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-4),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-5)]], .ray [1,1,1,1,1,1,1,5,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-5),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-6)]], .ray [1,1,1,1,1,1,1,6,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-6),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 8 [.farkas [1,1,0,0,0,0,0,(-1)],.farkas [1,1,0,0,0,0,0,(-1)],.farkas [1,1,0,0,0,0,0,(-1)],.farkas [1,1,0,0,0,0,0,(-1)],.farkas [1,1,0,0,0,0,0,(-1)],.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,0,0,0,0,0,0]],.farkas [1,1,1,0,0,0,(-1),(-1)],.farkas [1,1,1,0,0,0,(-1),(-1)],.farkas [1,1,1,0,0,0,(-1),(-1)],.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,0,0,0,0,(-1)]],.jump 48 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,0,0,0,0,0]],.farkas [1,1,1,1,0,(-1),(-1),(-1)],.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,0,0,(-1),(-1)]],.jump 48 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,0,0,0,(-1)]],.jump 49 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,0,0,0,0]],.jump 48 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,1,0,(-1),(-1)]],.jump 49 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,1,0,0,(-1)]],.jump 50 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,1,0,0,0]],.jump 50 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,1,1,0,(-1)]],.jump 51 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,1,1,0,0]],.jump 52 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,1,1,1,1,1,1,0]]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-2)]], .ray [1,2,1,1,1,1,1,2,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-2),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-3)]], .ray [1,2,1,1,1,1,1,3,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-3),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-4)]], .ray [1,2,1,1,1,1,1,4,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-4),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-5)]], .ray [1,2,1,1,1,1,1,5,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-5),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 1 [.farkas [1,0,1,0,0,0,0,(-1)],.farkas [1,0,1,0,0,0,0,(-1)],.farkas [1,0,1,0,0,0,0,(-1)],.farkas [1,0,1,0,0,0,0,(-1)],.jumpRefl 48 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-1),1,0,0,0,0,0],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-2),1,0,0,0,0,0]],.farkas [(-1),0,(-1),0,0,0,0,0],.farkas [1,0,1,1,0,0,(-1),(-1)],.farkas [1,0,1,1,0,0,(-1),(-1)],.jumpRefl 48 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-1),1,1,0,0,0,(-1)],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-2),1,0,0,0,0,0]],.jump 54 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,1,1,0,0,0,0]],.farkas [(-2),0,(-1),0,0,0,0,0],.jumpRefl 48 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-1),1,1,1,0,(-1),(-1)],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-2),1,0,0,0,0,0]],.jump 54 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,1,1,1,0,0,(-1)]],.jump 55 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,1,1,1,0,0,0]],.farkas [(-2),0,(-1),0,0,0,0,0],.jump 55 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,1,1,1,1,0,(-1)]],.jump 56 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,1,1,1,1,0,0]],.farkas [(-2),0,(-1),0,0,0,0,0],.jump 57 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,1,1,1,1,1,0]],.farkas [(-2),0,(-1),0,0,0,0,0],.farkas [(-2),0,(-1),0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-3)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-3)]], .ray [1,3,1,1,1,1,1,3,1] [1,1,1,1,1,1,1,1] [[(-3),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-3),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-3)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-4)]], .ray [1,3,1,1,1,1,1,4,1] [1,1,1,1,1,1,1,1] [[(-3),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-4),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-3)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5),(2,8),(4,6),(3,8),(5,6),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [(-1),0,(-1),0,1,0,0,0],.farkas [(-1),0,(-1),0,1,1,0,0],.farkas [(-1),0,(-1),0,0,1,0,0],.farkas [(-1),0,(-1),0,0,1,0,0],.farkas [1,0,0,1,0,0,0,(-1)],.farkas [1,0,0,1,0,0,0,(-1)],.farkas [1,0,0,1,1,0,(-1),(-1)],.jumpRefl 49 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-1),0,1,1,0,0,(-1)],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-3),1,0,0,0,0,0]],.jumpRefl 55 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-2),0,1,1,1,0,(-1)],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-3),1,0,0,0,0,0]],.jump 59 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,1,1,1,0,0]],.jump 60 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,1,1,1,1,0]],.farkas [1,0,0,0,1,0,0,(-1)],.farkas [1,0,0,0,1,0,0,(-1)],.jumpRefl 49 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-1),0,0,1,1,0,(-1)],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-3),1,0,0,0,0,0]],.jumpRefl 55 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-2),0,0,1,1,0,0],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-3),1,0,0,0,0,0]],.jump 59 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,1,1,1,0]],.farkas [1,0,0,0,0,1,0,(-1)],.jumpRefl 49 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-1),0,0,0,1,0,0],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-3),1,0,0,0,0,0]],.jumpRefl 55 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-2),0,0,0,1,1,0],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-3),1,0,0,0,0,0]],.jumpRefl 49 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[1,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[0,(-1),0,0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[0,(-3),1,0,0,0,0,0]]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(1,5),(2,4),(1,6),(3,4),(3,5),(4,5),(4,6),(3,8),(5,6),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 53 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 58 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,1,1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 53 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,0,1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,(-1),0,1,0,0],.jump 61 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,1,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 58 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,0,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 53 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,(-1),0,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,(-1),0,0,1,0],.farkas [(-1),0,0,(-1),0,1,0],.farkas [1,0,0,1,0,(-1),0],.farkas [1,0,0,1,0,0,(-1)],.jumpRefl 53 [1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0],[1,(-1),0,1,1,0,(-1)],[0,(-1),0,0,0,0,1],[0,(-1),0,0,0,1,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0],[0,(-1),1,0,0,0,0]],.jumpRefl 58 [1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0],[1,(-2),0,1,1,0,0],[0,(-1),0,0,0,0,1],[0,(-1),0,0,0,1,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0],[0,(-1),1,0,0,0,0]],.jumpRefl 61 [1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0],[1,(-3),0,1,1,1,0],[0,(-1),0,0,0,0,1],[0,(-1),0,0,0,1,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0],[0,(-1),1,0,0,0,0]],.farkas [1,0,0,0,1,0,(-1)],.jumpRefl 53 [1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0],[1,(-1),0,0,1,0,0],[0,(-1),0,0,0,0,1],[0,(-1),0,0,0,1,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0],[0,(-1),1,0,0,0,0]],.jumpRefl 58 [1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0],[1,(-2),0,0,1,1,0],[0,(-1),0,0,0,0,1],[0,(-1),0,0,0,1,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0],[0,(-1),1,0,0,0,0]],.jumpRefl 53 [1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0],[1,(-1),0,0,0,1,0],[0,(-1),0,0,0,0,1],[0,(-1),0,0,0,1,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0],[0,(-1),1,0,0,0,0]]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-2)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-2)],[0,0,0,1,0,0,0,0,(-2)],[0,0,0,0,1,0,0,0,(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-2)]], .ray [2,1,2,2,2,1,1,2,1] [1,1,1,1,1,1,1,1] [[(-1),2,0,0,0,0,0,0],[(-2),0,2,0,0,0,0,0],[(-2),0,0,2,0,0,0,0],[(-2),0,0,0,2,0,0,0],[(-1),0,0,0,0,2,0,0],[(-1),0,0,0,0,0,2,0],[(-2),0,0,0,0,0,0,2],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-2)],[0,0,0,1,0,0,0,0,(-2)],[0,0,0,0,1,0,0,0,(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-2)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(0,6),(1,5),(1,6),(3,4),(2,6),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),(5,8),(6,8),(7,8),(7,9),(8,9)] [.farkas [1,1,0,(-1),0,0,0,0],.farkas [1,1,0,(-1),(-1),0,0,0],.farkas [1,1,0,0,(-1),0,0,0],.farkas [(-1),(-1),0,0,0,1,0,0],.farkas [(-1),(-1),(-1),0,1,1,0,0],.farkas [(-2),0,(-1),0,0,2,0,0],.farkas [(-2),0,0,(-1),0,2,0,0],.farkas [(-1),0,(-1),0,1,0,0,0],.jump 63 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,(-1),0,1,1,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [(-1),0,(-1),0,0,1,0,0],.farkas [(-1),0,0,(-1),0,1,0,0],.farkas [1,0,1,0,(-1),0,0,0],.farkas [(-1),0,(-1),0,0,1,0,0],.farkas [(-1),0,(-1),(-1),0,1,0,0],.farkas [(-1),0,0,(-1),0,1,0,0],.farkas [(-1),0,0,0,(-1),0,1,0],.farkas [1,0,0,0,0,1,0,(-1)]]⟩,
  ⟨[[2,0,0,0,0,0,0,0,(-1)],[0,2,0,0,0,0,0,0,(-3)],[0,0,2,0,0,0,0,0,(-1)],[0,0,0,2,0,0,0,0,(-1)],[0,0,0,0,2,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,2,(-1)]], .ray [1,3,1,1,1,2,2,1,2] [2,2,2,2,1,1,2,1] [[(-3),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[2,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,2,0,0,0,0,0,(-1)],[0,0,0,2,0,0,0,0,(-1)],[0,0,0,0,2,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,2,(-1)]], .ray [1,2,1,1,1,2,2,1,2] [1,2,2,2,1,1,2,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[2,0,0,0,0,0,0,0,(-1)],[0,2,0,0,0,0,0,0,(-1)],[0,0,2,0,0,0,0,0,(-1)],[0,0,0,2,0,0,0,0,(-1)],[0,0,0,0,2,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,2,(-1)]], .ray [1,1,1,1,1,2,2,1,2] [2,2,2,2,1,1,2,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[2,0,0,0,0,0,0,0,(-1)],[0,0,2,0,0,0,0,0,(-1)],[0,0,0,2,0,0,0,0,(-1)],[0,0,0,0,2,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,2,(-1)]], .genL 6 [.farkas [2,1,0,0,0,(-1),0,0],.farkas [2,1,0,0,0,(-1),0,0],.farkas [2,1,0,0,0,(-1),0,0],.farkas [2,1,0,0,1,(-2),0,0],.jump 65 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-2),(-1),0,1,1,2,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.jump 66 [1,2,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-2),(-1),0,0,1,2,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.jump 67 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-2),(-1),0,0,0,2,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.jump 67 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-2),(-1),(-1),0,1,2,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [(-2),(-1),(-1),0,0,2,0,0],.farkas [(-2),0,(-1),(-1),0,2,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),0],[0,0,1,0,0,0,0,(-1),0],[0,0,0,1,0,0,0,(-1),0],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 3 [.farkas [1,0,0,1,0,0,0],.farkas [1,0,0,1,0,0,0],.farkas [1,0,0,1,0,0,0],.jumpRefl 53 [1,1,1,1,1,1,1] [[1,(-1),0,1,0,0,0],[0,(-1),0,0,0,0,0],[1,(-1),0,1,0,0,1],[1,(-1),0,1,0,1,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0],[0,(-1),1,0,0,0,0]],.jump 64 [1,1,1,1,1,1,1] [[(-1),1,0,(-1),(-1),0,1],[(-1),0,1,(-1),(-1),0,1],[(-1),0,0,0,(-1),0,1],[(-1),0,0,(-1),0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[(-1),0,0,(-1),(-1),0,1]],.jumpRefl 53 [1,1,1,1,1,1,1] [[1,(-1),0,1,1,0,0],[0,(-1),0,0,0,0,0],[1,(-1),0,1,1,0,1],[1,(-1),0,1,1,1,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0],[0,(-1),1,0,0,0,0]],.jump 68 [1,1,1,1,1,1,1] [[(-1),2,0,(-1),(-1),0,0],[(-1),0,2,(-1),(-1),0,0],[(-1),0,0,1,(-1),0,0],[(-1),0,0,(-1),1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[(-1),0,0,(-1),(-1),0,0]],.farkas [(-1),0,0,(-1),0,(-1),0],.farkas [(-1),0,0,0,0,(-1),0],.farkas [(-1),0,0,0,0,0,(-1)]]⟩,
  ⟨[[1,0,0,0,(-1),0,0,0,0],[0,0,1,0,(-1),0,0,0,0],[0,0,0,1,(-1),0,0,0,0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 4 [.jump 42 [1,1,1,1,1,1] [[(-1),1,0,0,0,1],[(-1),0,1,0,0,1],[(-1),0,0,1,0,1],[(-1),0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 46 [1,1,1,1,1,1] [[(-1),1,0,0,0,0],[(-1),0,1,0,0,0],[(-1),0,0,1,0,0],[(-1),0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 62 [1,1,1,1,1,1] [[(-1),1,0,0,0,0],[(-1),0,1,0,0,0],[(-1),0,0,1,0,0],[(-1),0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 69 [1,1,1,1,1,1] [[(-1),1,0,0,(-1),0],[(-1),0,1,0,(-1),0],[(-1),0,0,1,(-1),0],[(-1),0,0,0,(-1),0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0],.farkas [(-1),0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-2)],[0,1,0,0,0,0,0,(-1),(-2)],[0,0,1,0,0,0,0,(-1),(-2)],[0,0,0,1,0,0,0,(-1),(-2)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,7),(1,8),(1,9),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(5,8)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[(-1),0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,(-1),0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,(-1),0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,(-1),0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,(-1),0,0],[0,0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-3)],[0,1,0,0,0,0,0,0,(-3)],[0,0,1,0,0,0,0,0,(-3)],[0,0,0,1,0,0,0,0,(-3)],[0,0,0,0,1,0,0,0,(-3)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [3,3,3,3,3,1,1,1,1] [1,1,1,1,1,1,1,1] [[(-3),3,0,0,0,0,0,0],[(-3),0,3,0,0,0,0,0],[(-3),0,0,3,0,0,0,0],[(-3),0,0,0,3,0,0,0],[(-1),0,0,0,0,3,0,0],[(-1),0,0,0,0,0,3,0],[(-1),0,0,0,0,0,0,3],[(-1),0,0,0,0,0,0,0]] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,7),(1,8),(1,9),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(5,8)]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-3)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-3)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,3,1,1,3,1,1,1,1] [1,1,1,1,1,1,1,1] [[(-3),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-3),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,0,0,0,0,0,(-3)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,0,(-3)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(1,6),(1,7),(2,5),(2,6),(3,5),(3,6),(3,7),(4,7),(4,8),(5,6),(5,7),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 72 [1,1,1,1,1,1,1,1] [[1,1,1,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,1,1,0,0,0,0],[1,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [1,0,1,0,(-1),0,0,0],.farkas [1,0,1,0,(-1),0,0,0],.farkas [(-1),0,(-1),0,0,1,0,0],.farkas [(-1),0,(-1),0,0,1,0,0],.farkas [1,0,1,0,(-1),0,0,0],.farkas [1,0,1,0,(-1),0,0,0],.farkas [(-1),0,(-1),0,0,1,1,0],.farkas [(-1),0,(-1),0,0,0,1,0],.farkas [(-1),0,(-1),0,0,1,1,0],.farkas [(-1),0,(-1),0,0,0,1,0],.farkas [(-1),0,(-1),0,(-1),0,1,0],.jump 73 [1,1,1,1,1,1,1,1] [[(-1),1,0,(-1),0,1,0,0],[0,0,1,0,0,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,(-1),0,1,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0,1,0],.farkas [(-1),0,0,0,(-1),0,1,0],.farkas [(-1),0,0,0,(-1),0,1,1],.farkas [(-1),0,0,0,(-1),0,0,1],.farkas [(-1),0,0,0,(-1),0,0,1]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,0,0,0,0,(-1),(-2)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(1,6),(1,7),(2,5),(3,5),(3,6),(3,7),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 71 [1,1,1,1,1,1,1] [[1,1,1,0,0,0,0],[0,0,1,0,0,0,0],[1,0,1,1,0,0,0],[1,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [1,0,1,0,(-1),0,0],.farkas [1,0,1,0,(-1),0,0],.farkas [(-1),0,(-1),0,0,1,0],.farkas [(-1),0,(-1),0,0,1,0],.farkas [1,0,1,0,(-1),0,0],.farkas [1,0,1,0,(-1),0,0],.farkas [(-1),0,(-1),0,0,1,1],.farkas [(-1),0,(-1),0,0,1,1],.farkas [(-1),0,(-1),0,0,0,1],.farkas [(-1),0,(-1),0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,1],.farkas [(-1),0,0,0,(-1),0,0],.farkas [(-1),0,0,0,(-1),0,0],.jump 74 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[1,0,1,0,0,1,0],[0,0,0,1,0,0,0],[1,0,0,0,1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,0,0,1,0]]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-2)],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,(-1),(-2)],[0,0,0,1,0,0,0,(-1),(-2)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(2,5),(1,8),(1,9),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(6,7),(5,9),(6,9)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[(-1),(-1),0,0,0,1,1],[0,1,0,0,0,0,(-1)],[0,0,0,0,0,0,0],[0,(-1),0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,(-1),0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,(-1),0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,(-1),0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,2,1,1,2,1,1,1,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-2),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(2,5),(1,7),(3,5),(4,5),(4,6),(3,8),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [(-1),0,(-1),0,1,0,0,0],.farkas [1,0,0,1,0,(-1),0,0],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,1,0,(-1),0,(-1)],.jump 77 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,0,0,0,1,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,(-1),0,0,1,1,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,(-1),0,0,0,1,1]],.farkas [(-1),0,(-1),(-1),0,0,1,1],.farkas [(-1),0,(-1),(-1),0,0,1,1],.farkas [(-1),0,(-1),0,0,0,0,1],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [1,0,0,0,1,0,0,(-1)],.farkas [1,0,0,0,1,0,0,(-1)],.jump 77 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,1,0,0,0]],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,1],.jump 77 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,0,0,1,0]]]⟩,
  ⟨[[2,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,2,0,0,0,0,0,(-1)],[0,0,0,2,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 3 [.farkas [2,0,0,0,1,0,0,0],.farkas [2,0,0,0,1,0,0,0],.farkas [2,1,0,0,1,0,0,0],.farkas [2,1,0,0,1,0,0,0],.farkas [2,1,0,0,1,2,0,(-2)],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,0,0,0,0,0],.farkas [1,1,0,0,(-1),0,0],.jump 76 [1,1,1,1,1,1,1] [[(-1),0,0,0,1,1,0],[0,0,1,0,0,0,0],[(-1),(-1),0,1,1,1,0],[(-1),(-1),0,0,1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 78 [1,1,1,1,1,1,1] [[(-1),0,0,0,0,1,0],[0,0,1,0,0,0,0],[(-1),(-1),0,1,0,1,0],[(-1),(-1),0,0,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [1,1,1,0,(-1),0,0],.jump 78 [1,1,1,1,1,1,1] [[(-1),0,(-1),0,1,1,0],[0,0,1,0,0,0,0],[(-1),(-1),(-1),1,1,1,0],[(-1),(-1),(-1),0,1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,(-1),0,0,1,0],.jump 79 [1,1,1,1,1,1,1] [[(-1),1,(-1),(-1),1,1,0],[0,0,1,0,0,0,0],[(-1),(-1),(-1),1,1,1,0],[(-1),(-1),(-1),(-1),1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,(-1),0,0,1,0],.farkas [(-1),0,(-1),0,0,1,0]]⟩,
  ⟨[[2,0,0,0,0,0,0,0,(-3)],[0,2,0,0,0,0,0,0,(-1)],[0,0,2,0,0,0,0,0,(-3)],[0,0,0,2,0,0,0,0,(-3)],[0,0,0,0,2,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,2,(-1)]], .ray [3,1,3,3,1,2,2,1,2] [2,2,2,2,1,1,2,1] [[(-1),3,0,0,0,0,0,0],[(-3),0,3,0,0,0,0,0],[(-3),0,0,3,0,0,0,0],[(-1),0,0,0,3,0,0,0],[(-1),0,0,0,0,3,0,0],[(-1),0,0,0,0,0,3,0],[(-1),0,0,0,0,0,0,3],[(-1),0,0,0,0,0,0,0]] [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,5),(0,7),(0,8),(2,6),(0,9),(1,8),(2,8),(1,9),(2,9),(3,8),(5,6),(3,9),(4,8),(5,8),(4,9),(5,9),(6,9)]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,1,0,0,0,0,0,(-1),0],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 7 [.farkas [1,1,0,(-1),0,0,0,0],.farkas [1,1,0,0,(-1),0,0,0],.farkas [1,1,0,0,0,(-1),0,(-1)],.jumpRefl 67 [1,1,1,1,1,1,1,1] [[1,0,0,0,0,0,(-1),(-1)],[(-1),(-2),0,0,0,0,1,1],[1,0,0,0,0,0,(-1),1],[1,0,0,0,0,0,1,(-1)],[(-1),(-2),0,0,0,2,1,1],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[(-1),(-2),2,0,0,0,1,1]],.farkas [(-1),(-1),0,0,0,0,0,1],.farkas [1,1,1,0,(-1),(-1),0,0],.jumpRefl 67 [1,1,1,1,1,1,1,1] [[1,0,1,0,0,(-1),(-1),(-1)],[(-1),(-2),(-1),0,0,1,1,1],[1,0,1,0,0,(-1),(-1),1],[1,0,1,0,0,(-1),1,(-1)],[(-1),(-2),(-1),0,0,3,1,1],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[(-1),(-2),1,0,0,1,1,1]],.jump 81 [1,1,1,1,1,1,1,1] [[(-1),1,(-1),0,0,0,1,1],[(-1),(-1),1,0,0,0,1,1],[(-1),(-1),(-1),2,0,0,1,1],[(-1),(-1),(-1),0,2,0,1,1],[(-1),(-1),(-1),0,0,2,1,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),(-1),(-1),0,0,0,1,1]],.farkas [(-1),(-1),0,0,0,0,0,1],.farkas [(-1),(-1),0,(-1),0,1,1,1],.farkas [(-1),(-1),0,(-1),0,0,1,1],.farkas [(-1),0,0,(-1),0,0,0,1],.farkas [(-1),(-1),0,(-1),(-1),0,1,1],.farkas [(-1),0,0,(-1),0,0,0,1],.farkas [(-1),0,0,(-1),0,0,0,1]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-2)]], .ray [1,2,1,1,2,1,1,2,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-2),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-2),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),0],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(2,4),(3,4),(2,5),(3,5),(1,7),(4,5),(4,6),(2,8),(5,6),(4,7),(5,7),(6,7),(5,8),(6,8),(7,8),(7,9),(8,9)] [.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,(-1),0,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,(-1),0,1,0,0,0]],.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,1,0,(-1),0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,1,0,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,1,0,(-1),0,0]],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,1,0,(-1),(-1),0],.jump 83 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,0,0,0,1,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,(-1),0,0,1,1,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,(-1),0,0,0,1,1]],.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,(-1),0,0,1,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,(-1),(-1),0,1,1,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,(-1),(-1),0,0,1,1]],.farkas [(-1),0,0,(-1),(-1),0,1,1],.farkas [(-1),0,0,(-1),0,0,0,1],.farkas [(-1),0,0,(-1),0,0,0,1],.farkas [1,0,0,1,0,0,0,(-1)],.farkas [1,0,0,1,0,0,0,(-1)],.farkas [1,0,0,1,1,0,(-1),(-1)],.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,1,1,0,0,(-1)],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,1,1,1,0,(-1)],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,1,1,0,0,(-1)]],.farkas [(-1),0,0,(-1),0,(-1),0,1],.jump 83 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,1,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,1,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,1,1,0,0,0]],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,1,0,0,(-1),0,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,0,0,0,0,0,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,0,0,0,(-1),0,1]],.jump 47 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,0,0,1,0]]]⟩,
  ⟨[[2,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),0],[0,0,2,0,0,0,0,0,(-1)],[0,0,0,2,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 3 [.farkas [2,0,0,0,1,0,0,0],.farkas [2,0,0,0,1,0,0,0],.farkas [2,1,0,0,1,0,0,0],.farkas [2,1,0,0,1,0,0,0],.farkas [2,1,0,0,1,2,0,0],.farkas [2,1,0,0,1,2,0,0],.jump 67 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-2),0,2,0,(-1),(-2),0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-2),0,0,0,(-1),0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-2),0,0,0,(-1),(-2),0,0]],.farkas [(-1),0,0,0,0,(-1),(-1),0],.farkas [(-1),0,0,0,0,0,(-1),0],.farkas [(-1),0,0,0,0,0,0,(-1)]]⟩,
  ⟨[[2,0,0,0,0,0,0,1,(-1)],[0,1,0,0,0,0,0,(-1),0],[0,0,2,0,0,0,0,1,(-1)],[0,0,0,2,0,0,0,1,(-1)],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(0,7),(1,7),(1,8),(2,8),(0,9),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9),(7,9),(8,9)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,1,0,0,0,(-1),0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,1,0,0,0,0,(-1)],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,1,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,
  ⟨[[3,0,0,0,0,0,0,1,(-1)],[0,1,0,0,0,0,0,(-1),0],[0,0,3,0,0,0,0,1,(-1)],[0,0,0,3,0,0,0,1,(-1)],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,5),(0,6),(1,6),(2,6),(0,7),(1,7),(1,8),(2,8),(0,9),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9),(7,9),(8,9)] [[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,1,0,0,0,(-1),0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,1,0,0,0,0,(-1)],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[1,1,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,0,0,0,0,(-1),0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,0,0,0,0,0],.farkas [1,1,0,0,0,0,0],.jump 82 [1,1,1,1,1,1,1] [[(-1),0,0,0,1,1,0],[0,0,1,0,0,0,0],[(-1),(-1),0,1,1,1,0],[(-1),(-1),0,0,1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 84 [1,1,1,1,1,1,1] [[(-1),0,0,0,0,1,0],[0,0,1,0,0,0,0],[(-1),(-1),0,1,0,1,0],[(-1),(-1),0,0,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [1,1,1,0,(-1),0,0],.jump 84 [1,1,1,1,1,1,1] [[(-1),0,(-1),0,1,1,0],[0,0,1,0,0,0,0],[(-1),(-1),(-1),1,1,1,0],[(-1),(-1),(-1),0,1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jumpRefl 82 [1,1,1,1,1,1,1] [[1,0,0,0,0,(-1),0],[0,0,(-1),0,0,0,0],[1,0,0,0,0,(-1),1],[1,0,0,0,0,0,0],[0,0,(-1),0,1,0,0],[0,(-1),0,0,0,0,0],[0,(-1),0,1,0,0,0]],.jump 85 [1,1,1,1,1,1,1] [[(-1),1,(-1),(-1),1,1,0],[0,0,1,0,0,0,0],[(-1),(-1),(-1),1,1,1,0],[(-1),(-1),(-1),(-1),1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 86 [1,1,1,1,1,1,1] [[(-1),1,(-1),(-1),0,1,0],[0,0,1,0,0,0,0],[(-1),(-1),(-1),1,0,1,0],[(-1),(-1),(-1),(-1),0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jump 87 [1,1,1,1,1,1,1] [[(-1),2,(-1),(-1),0,1,0],[0,0,1,0,0,0,0],[(-1),(-1),(-1),2,0,1,0],[(-1),(-1),(-1),(-1),0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,0,(-1),0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 4 [.jump 75 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),0,1,0,0,1],[0,0,0,1,0,0],[(-1),0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 80 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),0,1,0,0,0],[0,0,0,1,0,0],[(-1),0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jumpRefl 69 [1,1,1,1,1,1] [[1,0,(-1),0,0,0],[1,0,(-1),0,0,1],[1,0,(-1),0,1,0],[0,0,(-1),0,0,0],[0,(-1),0,0,0,0],[0,(-1),0,1,0,0]],.jump 88 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),0,1,0,(-1),0],[0,0,0,1,0,0],[(-1),0,0,0,(-1),0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0],.farkas [(-1),0,0,0,0,(-1)]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-2)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-3)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,2,1,1,3,1,1,1,1] [1,1,1,1,1,1,1,1] [[(-2),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-3),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(1,6),(2,5),(3,5),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [(-1),0,(-1),0,1,0,0,0],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,1,0,(-1),0,0],.farkas [(-1),0,(-1),0,0,0,1,0],.farkas [(-1),0,(-1),0,0,0,1,0],.farkas [(-1),0,(-1),0,0,0,1,0],.farkas [1,0,0,1,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.jump 90 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,0,0,1,0]]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,1,0,0,0,(-1),(-2)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,0,0,(-1),0,0],.farkas [1,1,0,0,(-1),0,0],.farkas [1,1,1,0,(-1),0,0],.jump 91 [1,1,1,1,1,1,1] [[(-1),0,0,0,0,1,0],[1,1,1,0,0,(-1),0],[(-1),(-1),0,1,0,1,0],[(-1),(-1),0,0,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [1,1,1,0,(-1),0,0],.farkas [1,1,1,0,(-1),0,0],.farkas [(-1),(-1),(-1),0,0,1,0],.jump 91 [1,1,1,1,1,1,1] [[(-1),0,(-1),(-1),1,1,0],[1,1,2,1,(-1),(-1),0],[(-1),(-1),(-1),0,1,1,0],[(-1),(-1),(-1),(-1),1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-2),(-1),(-1),0,0,2,0],.farkas [(-2),0,(-1),0,0,2,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,1,1,1,2,1,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-2),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),0],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(1,6),(2,5),(3,5),(4,5),(4,6),(3,8),(4,7),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 93 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,(-1),0,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,(-1),0,1,0,0,0]],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,1,0,(-1),0,0],.jump 93 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,0,0,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,(-1),0,0,1,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,(-1),0,0,0,1,0]],.farkas [(-1),0,0,(-1),0,0,1,0],.farkas [(-1),0,0,(-1),0,0,1,0],.farkas [1,0,0,1,0,(-1),0,0],.farkas [1,0,0,0,1,0,0,(-1)],.farkas [1,0,0,0,1,0,0,(-1)],.jump 93 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,1,0,0,0]],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,1],.jump 93 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,0,0,1,0]]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,1,0,0,0,(-1),(-1)],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,0,0,0,0,0],.farkas [1,1,0,0,(-1),0,0],.farkas [1,1,1,0,(-1),0,0],.jump 94 [1,1,1,1,1,1,1] [[(-1),0,0,0,0,1,0],[1,1,1,0,0,(-1),0],[(-1),(-1),0,1,0,1,0],[(-1),(-1),0,0,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [1,1,1,0,(-1),0,0],.farkas [1,1,1,0,(-1),0,0],.farkas [(-1),(-1),(-1),0,0,1,0],.jump 94 [1,1,1,1,1,1,1] [[(-1),0,(-1),(-1),1,1,0],[1,1,2,1,(-1),(-1),0],[(-1),(-1),(-1),0,1,1,0],[(-1),(-1),(-1),(-1),1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),(-1),(-1),0,0,1,0],.farkas [(-1),0,(-1),0,0,1,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,1,(-1),0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 4 [.jump 92 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),0,1,0,0,1],[0,0,0,1,0,0],[(-1),0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 95 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),0,1,0,0,0],[0,0,0,1,0,0],[(-1),0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jumpRefl 46 [1,1,1,1,1,1] [[1,(-1),(-1),0,0,0],[1,(-1),(-1),0,0,1],[1,(-1),(-1),0,1,0],[0,(-1),(-1),0,0,0],[0,(-1),0,0,0,0],[0,(-1),0,1,0,0]],.jumpRefl 80 [1,1,1,1,1,1] [[0,0,0,0,(-1),0],[1,(-1),(-1),0,1,0],[0,0,0,0,(-1),1],[0,(-1),(-1),0,0,0],[0,(-1),0,0,0,0],[0,(-1),0,1,0,0]],.farkas [(-1),0,1,0,(-1),0],.farkas [(-1),0,0,0,0,(-1)]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-3)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,1,1,1,3,1,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-1),0,0,1,0,0,0,0],[(-3),0,0,0,1,0,0,0],[(-1),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),0],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(1,5),(2,5),(3,5),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.jump 97 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[(-1),0,0,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[(-1),0,(-1),0,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[(-1),0,(-1),0,1,0,0,0]],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,0,0,(-1),0,0],.farkas [1,0,1,1,0,(-1),0,0],.farkas [1,0,0,1,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0,1],.farkas [(-1),0,0,0,0,(-1),0,0],.farkas [(-1),0,0,0,0,(-1),0,0],.jump 97 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[1,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,0,0,1,0]]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,(-1),2],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 1 [.farkas [1,0,1,0,0,0,0,0],.farkas [1,0,1,0,0,0,0,0],.farkas [1,0,1,0,0,0,0,0],.farkas [1,0,1,0,0,0,0,0],.farkas [1,0,1,0,0,0,0,0],.jumpRefl 73 [1,1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0,0],[(-1),(-3),(-1),0,0,0,0,0],[0,(-1),0,0,0,0,0,1],[0,(-1),0,0,0,0,1,0],[(-1),(-3),(-1),0,0,1,0,0],[0,(-1),0,0,1,0,0,0],[0,(-1),0,1,0,0,0,0],[(-1),(-1),0,0,0,0,0,0]],.farkas [1,0,1,1,0,0,0,0],.farkas [1,0,1,1,0,0,0,0],.farkas [1,0,1,1,0,0,0,0],.farkas [1,0,1,1,0,0,0,0],.farkas [(-1),0,0,(-1),0,0,0,0],.farkas [1,0,1,1,1,0,0,0],.farkas [1,0,1,1,1,0,0,0],.farkas [1,0,1,1,1,0,0,0],.farkas [(-1),0,0,(-1),0,0,0,0],.farkas [(-1),0,0,(-1),(-1),(-1),0,1],.farkas [(-1),0,0,(-1),0,(-1),0,0],.farkas [(-2),0,1,0,0,(-1),0,0],.farkas [(-1),0,0,(-1),0,(-1),0,0],.farkas [(-2),0,1,0,0,(-1),0,0],.farkas [(-2),0,1,0,0,(-1),0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,(-1),0,0,0,2],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 4 [.jump 98 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,1,0,0,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.jumpRefl 91 [1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0],[1,(-1),(-1),0,0,0,0],[0,(-1),0,0,0,0,1],[0,(-1),0,0,0,1,0],[0,(-2),(-1),0,0,0,0],[0,(-1),0,0,1,0,0],[0,(-1),0,1,0,0,0]],.farkas [(-1),0,1,0,0,0,0],.jump 99 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,1,0,0,(-1),0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[(-1),0,0,0,0,(-1),0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,1,0,0,0,0],.farkas [(-1),0,1,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,(-1),0,0,0,1],[0,1,0,0,1,0,0,0,(-2)],[0,0,1,0,(-1),0,0,0,1],[0,0,0,1,(-1),0,0,0,1],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(2,3),(2,4),(0,5),(1,5),(0,6),(1,6),(4,5),(1,7),(4,6),(3,7),(4,7),(4,8),(3,9),(4,9),(5,8),(5,9),(6,9),(7,9),(8,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,1,0,0],[0,0,0,0,0,0],[2,1,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,(-1),0],[0,0,0,0,0,0],[0,(-1),0,(-1),1,0],[0,2,1,1,(-1),(-1)],[0,(-1),0,(-1),0,1],[0,1,0,1,0,(-1)],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,0,1,0,0],[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,1,0,0,0,(-1)],[0,1,0,0,(-3),0,0,0,2],[0,0,1,0,1,0,0,0,(-1)],[0,0,0,1,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(0,4),(2,3),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(0,7),(1,7),(2,7),(3,7),(4,7),(0,9),(1,9),(2,9),(3,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,1,0,0],[0,0,0,0,0,0],[2,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[2,1,1,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[2,1,1,0,0,(-1)],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,1,1,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,1,0,2,(-1),0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 6 [.farkas [1,1,1,0,0,0],.farkas [1,1,1,0,0,0],.farkas [1,1,1,0,0,0],.jump 100 [1,1,1,1,1,1] [[(-1),0,0,0,1,0],[2,2,1,0,(-2),0],[(-1),(-1),0,1,1,0],[(-1),(-1),0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.farkas [1,1,1,0,0,0],.farkas [1,1,1,0,0,0],.jump 101 [1,1,1,1,1,1] [[1,2,1,0,(-1),0],[(-2),(-2),(-1),0,2,0],[1,1,1,1,(-1),0],[1,1,1,0,(-1),0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.farkas [1,1,1,1,0,0],.jumpRefl 42 [1,1,1,1,1,1] [[1,(-1),0,1,(-1),0],[1,(-1),0,1,(-1),1],[1,(-1),0,1,0,0],[0,(-2),(-1),0,0,0],[0,(-1),0,0,0,0],[0,(-1),0,1,0,0]],.jump 102 [1,1,1,1,1,1] [[(-1),0,(-1),(-1),1,0],[2,2,3,2,(-2),0],[(-1),(-1),(-1),0,1,0],[(-1),(-1),(-1),(-1),1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,0,1,0,0,(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 5 [.farkas [1,1,0,0,0],.farkas [1,1,0,0,0],.jump 70 [1,1,1,1,1] [[(-1),0,0,0,0],[(-1),(-1),1,0,0],[(-1),(-1),0,0,0],[0,0,0,1,0],[0,0,0,0,1]],.jump 89 [1,1,1,1,1] [[0,1,0,0,0],[(-1),(-1),0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]],.jump 96 [1,1,1,1,1] [[0,1,0,0,0],[(-1),(-1),0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]],.jump 103 [1,1,1,1,1] [[0,1,0,0,0],[(-1),(-1),(-1),0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]]⟩,
  ⟨[[1,0,0,(-1),0,0,0,0,0],[0,0,1,(-1),0,0,0,0,0],[0,0,0,0,0,0,1,0,(-1)]], .genR 5 [.jump 41 [1,1,1,1] [[0,1,0,0],[0,0,1,0],[(-1),0,0,0],[0,0,0,1]],.jump 104 [1,1,1,1] [[0,1,0,0],[0,0,1,0],[(-1),0,0,0],[0,0,0,1]],.farkas [(-1),0,0,(-1)]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-2)],[0,1,0,(-1),0,0,0,1,2],[0,0,1,0,0,0,0,(-1),(-2)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(1,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(2,6),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(5,7),(5,8)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,(-1),0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,(-1),0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,(-1),(-1)],[0,1,0,(-1),0,0,0,1,1],[0,0,1,0,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(1,3),(0,4),(0,5),(0,6),(0,7),(0,8),(2,6),(2,7),(2,8),(2,9),(3,8),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),0,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,(-1),0,0,0],[0,1,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-2)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,0,(-2)],[0,0,0,0,0,0,1,0,(-1)],[0,0,0,0,0,0,0,1,(-1)]], .ray [1,1,1,2,1,2,1,1,1] [1,1,1,1,1,1,1,1] [[(-1),1,0,0,0,0,0,0],[(-1),0,1,0,0,0,0,0],[(-2),0,0,1,0,0,0,0],[(-1),0,0,0,1,0,0,0],[(-2),0,0,0,0,1,0,0],[(-1),0,0,0,0,0,1,0],[(-1),0,0,0,0,0,0,1],[(-1),0,0,0,0,0,0,0]] []⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,0,0,0,0,0,(-1)],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,1,0,0,0,0,(-2)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(2,4),(3,4),(1,6),(3,5),(2,6),(3,6),(3,7),(4,6),(5,6),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [1,0,1,0,(-1),0,0,0],.farkas [1,0,1,0,0,0,(-1),0],.farkas [1,0,1,0,0,0,(-1),0],.farkas [1,0,1,1,0,(-1),(-1),0],.jump 108 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,1,1,0,0,0,0],[0,0,0,0,0,0,0,1],[1,0,1,1,0,0,(-1),0]],.farkas [1,0,0,1,0,0,(-1),0],.farkas [1,0,0,1,0,0,(-1),0],.farkas [(-1),0,0,0,(-1),0,0,1],.farkas [(-1),0,0,0,(-1),0,0,1],.farkas [1,0,0,0,0,1,0,(-1)],.jump 108 [1,1,1,1,1,1,1,1] [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,0,0,0,1,1,0],[0,0,0,0,0,0,0,1],[1,0,0,0,0,1,0,0]],.farkas [(-1),0,0,0,0,0,(-1),0],.farkas [(-1),0,0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,0,0,0,0,(-1)],[0,1,0,(-1),0,0,0,0,1],[0,0,1,0,0,0,0,0,(-1)],[0,0,0,0,1,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(1,5),(2,4),(3,4),(3,5),(2,6),(3,6),(3,7),(4,6),(5,6),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [1,0,1,0,0,0,0],.farkas [1,0,1,0,0,0,0],.jump 109 [1,1,1,1,1,1,1] [[0,1,0,0,0,0,0],[(-1),0,0,0,1,0,0],[0,0,0,1,0,0,0],[(-1),0,(-1),0,1,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],.farkas [(-1),0,0,(-1),1,0,0],.farkas [1,0,0,1,0,(-1),0],.farkas [1,0,0,1,0,(-1),0],.farkas [(-1),0,1,0,0,0,1],.farkas [(-1),0,1,0,0,0,1],.farkas [1,0,0,0,1,0,(-1)],.jumpRefl 109 [1,1,1,1,1,1,1] [[0,(-1),0,0,0,0,0],[1,(-1),0,0,1,0,0],[0,(-1),0,0,0,0,1],[1,(-2),0,0,1,1,0],[0,(-1),0,0,1,0,0],[0,(-1),(-1),0,0,0,0],[0,(-1),0,1,0,0,0]],.farkas [(-1),0,0,0,0,(-1),0],.farkas [(-1),0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,(-1),0,0,0,0],[0,1,0,(-1),1,0,0,0,0],[0,0,1,0,(-1),0,0,0,0],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 4 [.jump 106 [1,1,1,1,1,1] [[(-1),1,0,0,0,1],[1,0,1,0,0,(-1)],[(-1),0,0,1,0,1],[(-1),0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 107 [1,1,1,1,1,1] [[(-1),1,0,0,0,0],[1,0,1,0,0,0],[(-1),0,0,1,0,0],[(-1),0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 110 [1,1,1,1,1,1] [[(-1),1,0,0,0,0],[1,0,1,0,0,0],[(-1),0,0,1,0,0],[(-1),0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.farkas [(-1),0,0,0,(-1),0],.farkas [(-1),0,0,0,(-1),0],.farkas [(-1),0,0,0,(-1),0]]⟩,
  ⟨[[1,0,(-1),0,0,0,0,0,0],[0,1,1,0,0,0,0,(-1),(-2)],[0,0,0,1,0,0,0,(-1),(-2)],[0,0,0,0,1,0,0,(-1),(-2)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(1,3),(0,4),(1,4),(0,5),(0,6),(0,7),(0,8),(0,9),(2,7),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,7),(5,8),(5,9),(6,8),(6,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,(-1),0,0,0],[0,0,0,0,0,0],[1,1,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[(-1),(-1),0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,(-1),0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,(-1),0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,(-1),0,0,0,0,0,0],[0,1,1,0,0,0,0,(-1),(-1)],[0,0,0,1,0,0,0,(-1),(-1)],[0,0,0,0,1,0,0,(-1),(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(1,7),(1,8),(2,8),(3,8),(3,9),(4,8),(4,9),(5,8),(5,9),(6,8),(6,9),(7,9),(8,9)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,(-1),0,0,0],[0,0,0,0,0,0],[1,1,0,(-1),0,0],[0,0,0,0,0,0],[1,1,0,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,(-1),0,0,0],[0,0,0,0,0,0],[0,0,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]⟩,
  ⟨[[1,0,(-1),0,0,0,0,0,0],[0,1,1,0,(-1),0,0,0,0],[0,0,0,1,(-1),0,0,0,0],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genR 4 [.jump 112 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),0,1,0,0,1],[(-1),0,0,1,0,1],[(-1),0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 113 [1,1,1,1,1,1] [[0,1,0,0,0,0],[(-1),0,1,0,0,0],[(-1),0,0,1,0,0],[(-1),0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jumpRefl 107 [1,1,1,1,1,1] [[1,(-1),(-1),0,0,0],[(-1),1,1,0,(-1),0],[1,(-1),(-1),0,0,1],[0,(-1),(-1),0,0,0],[0,(-1),(-1),1,0,0],[0,(-1),0,0,0,0]],.farkas [(-1),0,1,0,(-1),0],.farkas [(-1),0,1,0,(-1),0],.farkas [(-1),0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,0,(-1),0,0,0,1],[0,1,0,0,1,0,0,0,(-2)],[0,0,1,0,(-1),0,0,0,1],[0,0,0,1,0,0,0,0,(-1)],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(1,6),(0,7),(1,7),(2,7),(3,7),(1,9),(2,9),(3,9),(4,9),(5,8),(5,9),(6,8)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[2,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,1,0,(-1),0],[1,1,0,0,0,(-1)],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,1,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,1,0,0,0,(-1),0],[0,1,0,(-2),0,0,0,1,0],[0,0,1,1,0,0,0,(-1),0],[0,0,0,0,1,0,0,(-1),0],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .chain [(0,1),(0,2),(0,3),(1,3),(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6),(0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(5,9),(6,8)] [[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[2,1,0,(-1),0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,1,0,(-1),0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,1,1,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,(-1),0]]⟩,
  ⟨[[1,0,0,1,(-1),0,0,0,0],[0,1,0,(-2),1,0,0,0,0],[0,0,1,1,(-1),0,0,0,0],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .coll [(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(2,4),(3,4),(1,5),(2,5),(2,6),(3,6),(3,7),(4,6),(4,7),(4,8),(5,7),(5,8),(6,7),(6,8),(7,8),(7,9),(8,9)] [.farkas [1,0,1,1,0,0],.farkas [1,0,1,2,0,0],.farkas [1,0,1,2,0,0],.farkas [1,0,1,2,0,0],.farkas [1,0,0,1,0,0],.farkas [1,0,0,1,0,0],.jump 115 [1,1,1,1,1,1] [[1,1,0,0,0,(-1)],[(-2),0,1,0,0,2],[1,0,0,1,0,(-1)],[(-1),0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]],.jump 116 [1,1,1,1,1,1] [[(-1),1,0,0,0,0],[1,0,1,0,0,0],[(-1),0,0,1,0,0],[(-1),0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],.farkas [(-1),0,0,1,(-1),0],.farkas [(-1),0,0,0,(-1),0]]⟩,
  ⟨[[1,0,(-1),0,0,0,0,0,0],[0,1,1,(-1),0,0,0,0,0],[0,0,0,0,0,1,0,(-1),(-1)],[0,0,0,0,0,0,1,0,(-1)]], .genL 5 [.farkas [1,1,1,0,0],.farkas [1,1,1,0,0],.jump 111 [1,1,1,1,1] [[(-1),0,0,0,0],[1,1,1,0,0],[(-1),(-1),0,0,0],[0,0,0,1,0],[0,0,0,0,1]],.farkas [1,1,1,0,0],.jump 114 [1,1,1,1,1] [[0,1,0,0,0],[(-1),(-1),0,0,0],[(-1),(-1),(-1),0,0],[0,0,0,1,0],[0,0,0,0,1]],.jump 117 [1,1,1,1,1] [[(-1),0,(-1),0,0],[1,1,2,0,0],[(-1),(-1),(-1),0,0],[0,0,0,1,0],[0,0,0,0,1]]]⟩,
  ⟨[[1,0,(-1),0,0,0,0,0,0],[0,1,1,(-1),0,0,0,0,0],[0,0,0,0,0,0,1,0,(-1)]], .genR 5 [.jump 118 [1,1,1,1] [[0,1,0,0],[0,0,1,0],[(-1),0,0,0],[0,0,0,1]],.jumpRefl 41 [1,1,1,1] [[1,0,0,0],[1,0,0,1],[0,(-1),(-1),0],[0,(-1),0,0]],.farkas [(-1),0,0,(-1)]]⟩,
  ⟨[[1,0,(-1),0,0,0,0,0,0],[0,0,0,0,0,0,1,0,(-1)]], .genL 4 [.farkas [1,1,0],.jump 105 [1,1,1] [[(-1),0,0],[(-1),(-1),0],[0,0,1]],.jump 119 [1,1,1] [[0,1,0],[(-1),(-1),0],[0,0,1]]]⟩,
  ⟨[[1,0,(-1),0,0,0,0,0,0]], .genR 6 [.jump 120 [1,1] [[0,1],[(-1),0]]]⟩,
  ⟨[], .genL 3 [.jump 121 [1] [[(-1)]]]⟩
]

private lemma cert_ok_0 : checkRange 9 15 23 true [] cert_nodes 0 12 = true := by decide
private lemma cert_ok_1 : checkRange 9 15 23 true [] cert_nodes 12 12 = true := by decide
private lemma cert_ok_2 : checkRange 9 15 23 true [] cert_nodes 24 12 = true := by decide
private lemma cert_ok_3 : checkRange 9 15 23 true [] cert_nodes 36 12 = true := by decide
private lemma cert_ok_4 : checkRange 9 15 23 true [] cert_nodes 48 12 = true := by decide
private lemma cert_ok_5 : checkRange 9 15 23 true [] cert_nodes 60 12 = true := by decide
private lemma cert_ok_6 : checkRange 9 15 23 true [] cert_nodes 72 12 = true := by decide
private lemma cert_ok_7 : checkRange 9 15 23 true [] cert_nodes 84 12 = true := by decide
private lemma cert_ok_8 : checkRange 9 15 23 true [] cert_nodes 96 12 = true := by decide
private lemma cert_ok_9 : checkRange 9 15 23 true [] cert_nodes 108 12 = true := by decide
private lemma cert_ok_10 : checkRange 9 15 23 true [] cert_nodes 120 3 = true := by decide
private lemma cert_ok_all : ∀ idx < cert_nodes.length, checkNode 9 15 23 true [] cert_nodes idx = true := by
  intro idx hidx
  have hlen : cert_nodes.length = 123 := rfl
  rw [hlen] at hidx
  by_cases h0 : idx < 12
  · exact checkRange_sound 9 15 23 true [] cert_nodes 0 12 cert_ok_0 idx (by omega) h0
  by_cases h1 : idx < 24
  · exact checkRange_sound 9 15 23 true [] cert_nodes 12 12 cert_ok_1 idx (by omega) h1
  by_cases h2 : idx < 36
  · exact checkRange_sound 9 15 23 true [] cert_nodes 24 12 cert_ok_2 idx (by omega) h2
  by_cases h3 : idx < 48
  · exact checkRange_sound 9 15 23 true [] cert_nodes 36 12 cert_ok_3 idx (by omega) h3
  by_cases h4 : idx < 60
  · exact checkRange_sound 9 15 23 true [] cert_nodes 48 12 cert_ok_4 idx (by omega) h4
  by_cases h5 : idx < 72
  · exact checkRange_sound 9 15 23 true [] cert_nodes 60 12 cert_ok_5 idx (by omega) h5
  by_cases h6 : idx < 84
  · exact checkRange_sound 9 15 23 true [] cert_nodes 72 12 cert_ok_6 idx (by omega) h6
  by_cases h7 : idx < 96
  · exact checkRange_sound 9 15 23 true [] cert_nodes 84 12 cert_ok_7 idx (by omega) h7
  by_cases h8 : idx < 108
  · exact checkRange_sound 9 15 23 true [] cert_nodes 96 12 cert_ok_8 idx (by omega) h8
  by_cases h9 : idx < 120
  · exact checkRange_sound 9 15 23 true [] cert_nodes 108 12 cert_ok_9 idx (by omega) h9
  exact checkRange_sound 9 15 23 true [] cert_nodes 120 3 cert_ok_10 idx (by omega) hidx


private lemma cert_len : cert_nodes.length = 123 := rfl
private lemma cert_root_eqs : (cert_nodes[122]?.map Node.eqs) = some [] := by decide

end OMA.P_arxiv_2402_01471_R2_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2402_01471_R2_H4_R1_H2_R1.H2 := by
  intro a hs hz hg hl hgl hgr
  by_contra hlt
  have hb : (OMA.S_arxiv_2402_01471.restrictedSumset (Finset.univ.image a)).card < 23 := by omega
  open OMA.P_arxiv_2402_01471_R2_H4_R1_H2_R1_H2 in
  have hnd : ∃ nd, cert_nodes[122]? = some nd ∧ nd.eqs = [] := by
    have hre := cert_root_eqs
    cases h : cert_nodes[122]? with
    | none => simp [h] at hre
    | some nd => exact ⟨nd, rfl, by simpa [h] using hre⟩
  open OMA.P_arxiv_2402_01471_R2_H4_R1_H2_R1_H2 in
  obtain ⟨nd, hget, heqs⟩ := hnd
  open OMA.P_arxiv_2402_01471_R2_H4_R1_H2_R1_H2 in
  have hres := checkDAG_sound cert_nodes cert_ok_all 122 (by rw [cert_len]; omega) nd hget a
    ⟨hs, hz, hg, by simpa [Fin.last] using hl, hb, fun _ => ⟨hgl, fun i hi => by
      simpa [Fin.last] using hgr i hi⟩⟩ (by rw [heqs]; simp)
  exact absurd hres.1 (by decide)

