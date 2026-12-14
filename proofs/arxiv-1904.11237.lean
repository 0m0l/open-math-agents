import OMAStatements.S_arxiv_1904_11237

open FreeGroup
open OMA.S_arxiv_1904_11237

private def invLit (x : Bool × Bool) : Bool × Bool := (x.1, !x.2)

private def pairScore : Bool × Bool → Bool × Bool → ℤ
  | (true, true), (false, true) => 1
  | (false, true), (true, true) => -1
  | (true, false), (false, false) => 1
  | (false, false), (true, false) => -1
  | _, _ => 0

private lemma pairScore_skew (x y : Bool × Bool) : pairScore y x = - pairScore x y := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl

private lemma pairScore_inv (x y : Bool × Bool) :
    pairScore (invLit x) (invLit y) = pairScore x y := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl

private lemma pairScore_abs_le (x y : Bool × Bool) :
    -1 ≤ pairScore x y ∧ pairScore x y ≤ 1 := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> simp [pairScore]

private def adjSum : List (Bool × Bool) → ℤ
  | x :: y :: rest => pairScore x y + adjSum (y :: rest)
  | _ => 0

private def joinScore (L₁ L₂ : List (Bool × Bool)) : ℤ :=
  match L₁.getLast?, L₂.head? with
  | some a, some b => pairScore a b
  | _, _ => 0

private lemma joinScore_abs_le (L₁ L₂ : List (Bool × Bool)) :
    -1 ≤ joinScore L₁ L₂ ∧ joinScore L₁ L₂ ≤ 1 := by
  simp only [joinScore]
  cases h1 : L₁.getLast? with
  | none => simp
  | some a =>
    cases h2 : L₂.head? with
    | none => simp
    | some b => exact pairScore_abs_le a b

private lemma adjSum_append (L₁ L₂ : List (Bool × Bool)) :
    adjSum (L₁ ++ L₂) = adjSum L₁ + adjSum L₂ + joinScore L₁ L₂ := by
  induction L₁ with
  | nil => simp [adjSum, joinScore]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases L₂ with
      | nil => simp [adjSum, joinScore]
      | cons y ys =>
        simp [adjSum, joinScore]
        ring
    | cons y ys =>
      simp only [List.cons_append, adjSum] at ih ⊢
      rw [ih]
      have hgl : (x :: y :: ys).getLast? = (y :: ys).getLast? := List.getLast?_cons_cons
      simp only [joinScore, hgl]
      ring

private lemma adjSum_reverse (L : List (Bool × Bool)) :
    adjSum L.reverse = - adjSum L := by
  match L with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    have ih := adjSum_reverse (y :: rest)
    rw [List.reverse_cons, adjSum_append]
    have hgl : (y :: rest).reverse.getLast? = some y := by
      rw [List.getLast?_reverse]
      rfl
    simp only [joinScore, hgl, List.head?_cons, adjSum]
    rw [ih, pairScore_skew x y]
    ring
termination_by L.length

private lemma adjSum_map_inv (L : List (Bool × Bool)) :
    adjSum (L.map invLit) = adjSum L := by
  match L with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    have ih := adjSum_map_inv (y :: rest)
    simp only [List.map_cons, adjSum] at ih ⊢
    rw [ih, pairScore_inv x y]
termination_by L.length

private lemma adjSum_palindrome {g : FreeGroup Bool} (hg : IsPalindrome g) :
    adjSum g.toWord = 0 := by
  have h1 : adjSum g.toWord.reverse = adjSum g.toWord := congrArg adjSum hg
  rw [adjSum_reverse] at h1
  omega

private lemma reduce_cons (x : Bool × Bool) (L : List (Bool × Bool)) :
    FreeGroup.reduce (x :: L) =
      List.casesOn (FreeGroup.reduce L) [x]
        (fun y L' => if x.1 = y.1 ∧ x.2 = !y.2 then L' else x :: y :: L') := rfl

private lemma reduce_length_le (L : List (Bool × Bool)) :
    (FreeGroup.reduce L).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [reduce_cons]
    cases h : FreeGroup.reduce L with
    | nil => simp
    | cons y L' =>
      dsimp only
      split_ifs
      · have : (FreeGroup.reduce L).length ≤ L.length := ih
        rw [h] at this
        simp at this ⊢
        omega
      · have : (FreeGroup.reduce L).length ≤ L.length := ih
        rw [h] at this
        simp at this ⊢
        omega

private lemma reduce_tail_of_reduce_cons (x : Bool × Bool) (L : List (Bool × Bool))
    (h : FreeGroup.reduce (x :: L) = x :: L) : FreeGroup.reduce L = L := by
  rw [reduce_cons] at h
  cases hL : FreeGroup.reduce L with
  | nil =>
    rw [hL] at h
    simp at h
    subst h
    exact hL
  | cons y L' =>
    rw [hL] at h
    dsimp only at h
    by_cases hcond : x.1 = y.1 ∧ x.2 = !y.2
    · simp only [hcond, ↓reduceIte] at h
      have hlen := reduce_length_le L
      rw [hL] at hlen
      have hlen' := congrArg List.length h
      simp at hlen hlen'
      omega
    · simp only [hcond, ↓reduceIte] at h
      exact (List.cons.inj h).2

private lemma reduce_init_of_reduce_concat (A : List (Bool × Bool)) (x : Bool × Bool)
    (h : FreeGroup.reduce (A ++ [x]) = A ++ [x]) : FreeGroup.reduce A = A := by
  induction A with
  | nil => rfl
  | cons z A' ih =>
    have htail := reduce_tail_of_reduce_cons z (A' ++ [x]) h
    have hA' := ih htail
    rw [reduce_cons]
    cases A' with
    | nil => rfl
    | cons w A'' =>
      rw [hA']
      have h' := h
      rw [List.cons_append, reduce_cons, htail, List.cons_append] at h'
      dsimp only at h'
      by_cases hcond : z.1 = w.1 ∧ z.2 = !w.2
      · simp only [hcond, ↓reduceIte] at h'
        have hlen := congrArg List.length h'
        simp at hlen
      · simp only [hcond, ↓reduceIte] at h'
        dsimp only
        simp [hcond]

private lemma reduce_append_of_no_cancel (L₁ L₂ : List (Bool × Bool))
    (h₁ : FreeGroup.reduce L₁ = L₁) (h₂ : FreeGroup.reduce L₂ = L₂)
    (hnc : match L₁.getLast?, L₂.head? with
      | some x, some y => ¬ (x.1 = y.1 ∧ x.2 = !y.2)
      | _, _ => True) :
    FreeGroup.reduce (L₁ ++ L₂) = L₁ ++ L₂ := by
  induction L₁ with
  | nil => simpa using h₂
  | cons z L₁' ih =>
    have hL₁' : FreeGroup.reduce L₁' = L₁' := reduce_tail_of_reduce_cons z L₁' h₁
    cases L₁' with
    | nil =>
      cases L₂ with
      | nil => simpa using h₁
      | cons y L₂' =>
        simp only [List.getLast?_singleton, List.head?_cons] at hnc
        rw [List.singleton_append, reduce_cons, h₂]
        dsimp only
        simp [hnc]
    | cons w L₁'' =>
      have hnc' : match (w :: L₁'').getLast?, L₂.head? with
          | some x, some y => ¬ (x.1 = y.1 ∧ x.2 = !y.2)
          | _, _ => True := by
        simpa [List.getLast?_cons_cons] using hnc
      have ih' := ih hL₁' hnc'
      have hzw : ¬ (z.1 = w.1 ∧ z.2 = !w.2) := by
        have h' := h₁
        rw [reduce_cons, hL₁'] at h'
        dsimp only at h'
        split_ifs at h' with hcond
        · have hlen := congrArg List.length h'
          simp at hlen
          omega
        · exact hcond
      rw [List.cons_append, reduce_cons, ih']
      dsimp only
      simp [hzw]

private lemma cancel_decomp_aux : ∀ (n : ℕ) (L₁ L₂ : List (Bool × Bool)),
    L₁.length = n → FreeGroup.reduce L₁ = L₁ → FreeGroup.reduce L₂ = L₂ →
    ∃ A C B : List (Bool × Bool),
      L₁ = A ++ C.reverse.map invLit ∧
      L₂ = C ++ B ∧
      FreeGroup.reduce (L₁ ++ L₂) = A ++ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L₁ L₂ hn h₁ h₂
    cases L₁ with
    | nil =>
      exact ⟨[], [], L₂, rfl, rfl, by simpa using h₂⟩
    | cons z L₁' =>
      cases L₂ with
      | nil =>
        exact ⟨z :: L₁', [], [], by simp, rfl, by simpa using h₁⟩
      | cons y L₂' =>
        rcases List.eq_nil_or_concat (z :: L₁') with hnil | ⟨A', x, hL₁⟩
        · cases hnil
        · rw [List.concat_eq_append] at hL₁
          by_cases hcond : x.1 = y.1 ∧ x.2 = !y.2
          · have hx : x = invLit y := by
              rcases x with ⟨x1, x2⟩
              rcases y with ⟨y1, y2⟩
              simp only [invLit] at hcond ⊢
              ext <;> simp [hcond.1, hcond.2]
            have hL₁_red : FreeGroup.reduce (A' ++ [x]) = A' ++ [x] := by rwa [← hL₁]
            have hA' : FreeGroup.reduce A' = A' := reduce_init_of_reduce_concat A' x hL₁_red
            have hL₂' : FreeGroup.reduce L₂' = L₂' := reduce_tail_of_reduce_cons y L₂' h₂
            have hlen : A'.length < n := by
              rw [← hn, hL₁]
              simp
            rcases ih A'.length hlen A' L₂' rfl hA' hL₂' with ⟨A, C', B, hA, hB, hred⟩
            refine ⟨A, y :: C', B, ?_, ?_, ?_⟩
            · rw [hL₁, hA, List.reverse_cons, List.map_append, List.map_singleton, ← hx]
              simp [List.append_assoc]
            · rw [hB]
              rfl
            · have hmk_eq : FreeGroup.mk ((z :: L₁') ++ (y :: L₂')) = FreeGroup.mk (A' ++ L₂') := by
                rw [hL₁, List.append_assoc]
                have hpair : FreeGroup.mk ([x] ++ y :: L₂') = FreeGroup.mk L₂' := by
                  change FreeGroup.mk (x :: y :: L₂') = FreeGroup.mk L₂'
                  have hred_pair : FreeGroup.reduce [x, y] = [] := by
                    rw [reduce_cons]
                    have hy1 : FreeGroup.reduce [y] = [y] := rfl
                    rw [hy1]
                    dsimp only
                    simp [hcond]
                  have h1 : FreeGroup.mk [x, y] = (1 : FreeGroup Bool) := by
                    have htw : (FreeGroup.mk [x, y]).toWord = [] := by
                      rw [FreeGroup.toWord_mk, hred_pair]
                    have hmk : FreeGroup.mk (FreeGroup.mk [x, y]).toWord = FreeGroup.mk [x, y] := by
                      apply FreeGroup.mk_toWord
                    rw [← hmk, htw]
                    rfl
                  calc FreeGroup.mk (x :: y :: L₂')
                      = FreeGroup.mk ([x, y] ++ L₂') := rfl
                    _ = FreeGroup.mk [x, y] * FreeGroup.mk L₂' := rfl
                    _ = 1 * FreeGroup.mk L₂' := by rw [h1]
                    _ = FreeGroup.mk L₂' := one_mul _
                calc FreeGroup.mk (A' ++ ([x] ++ (y :: L₂')))
                    = FreeGroup.mk A' * FreeGroup.mk ([x] ++ (y :: L₂')) := rfl
                  _ = FreeGroup.mk A' * FreeGroup.mk L₂' := by rw [hpair]
                  _ = FreeGroup.mk (A' ++ L₂') := rfl
              have htw := congrArg FreeGroup.toWord hmk_eq
              rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk] at htw
              rw [htw, hred]
          · refine ⟨z :: L₁', [], y :: L₂', by simp, rfl, ?_⟩
            apply reduce_append_of_no_cancel (z :: L₁') (y :: L₂') h₁ h₂
            rw [hL₁, List.getLast?_concat]
            simp [hcond]

private lemma cancel_decomp (L₁ L₂ : List (Bool × Bool))
    (h₁ : FreeGroup.reduce L₁ = L₁) (h₂ : FreeGroup.reduce L₂ = L₂) :
    ∃ A C B : List (Bool × Bool),
      L₁ = A ++ C.reverse.map invLit ∧
      L₂ = C ++ B ∧
      FreeGroup.reduce (L₁ ++ L₂) = A ++ B :=
  cancel_decomp_aux L₁.length L₁ L₂ rfl h₁ h₂

private lemma adjSum_mul_bound (u v : FreeGroup Bool) :
    adjSum (u * v).toWord ≤ adjSum u.toWord + adjSum v.toWord + 3 ∧
    adjSum u.toWord + adjSum v.toWord - 3 ≤ adjSum (u * v).toWord := by
  have hu_red : FreeGroup.reduce u.toWord = u.toWord := FreeGroup.reduce_toWord u
  have hv_red : FreeGroup.reduce v.toWord = v.toWord := FreeGroup.reduce_toWord v
  rcases cancel_decomp u.toWord v.toWord hu_red hv_red with ⟨A, C, B, hu, hv, hred⟩
  have huv : (u * v).toWord = A ++ B := by
    have hu_mk : FreeGroup.mk u.toWord = u := by apply FreeGroup.mk_toWord
    have hv_mk : FreeGroup.mk v.toWord = v := by apply FreeGroup.mk_toWord
    have hmul : u * v = FreeGroup.mk (u.toWord ++ v.toWord) := by
      conv_lhs => rw [← hu_mk, ← hv_mk]
      rfl
    rw [hmul, FreeGroup.toWord_mk, hred]
  rw [hu, hv, huv, adjSum_append, adjSum_append, adjSum_append, adjSum_map_inv, adjSum_reverse]
  have j1 := joinScore_abs_le A (C.reverse.map invLit)
  have j2 := joinScore_abs_le C B
  have j3 := joinScore_abs_le A B
  omega

private def commWord : ℕ → List (Bool × Bool)
  | 0 => []
  | n + 1 => (true, true) :: (false, true) :: (true, false) :: (false, false) :: commWord n

private lemma adjSum_commWord (n : ℕ) : adjSum (commWord n) = 2 * (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [commWord, adjSum, pairScore]
    | succ m =>
      simp only [commWord, adjSum] at ih ⊢
      simp only [pairScore] at ih ⊢
      omega

private lemma reduce_commWord (n : ℕ) : FreeGroup.reduce (commWord n) = commWord n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      change FreeGroup.reduce
        ((true, true) :: (false, true) :: (true, false) :: (false, false) :: commWord (m + 1)) = _
      rw [reduce_cons, reduce_cons, reduce_cons, reduce_cons, ih]
      dsimp only
      simp [commWord]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_11237.main) := by
  rintro ⟨R, hR⟩
  let n : ℕ := 2 * R + 1
  let g : Lattice := (FreeGroup.mk (commWord n), 1)
  rcases hR g with ⟨xs, hprod, hgeo, hlen⟩
  have hbd : ∀ (ys : List Lattice), (∀ h ∈ ys, IsBasedGeodesic h) →
      adjSum (ys.prod.1).toWord ≤ 3 * (ys.length : ℤ) := by
    intro ys hys
    induction ys with
    | nil => simp [adjSum]
    | cons y ys ih =>
      have hy : IsPalindrome y.1 := (hys y List.mem_cons_self).1
      have hy0 : adjSum y.1.toWord = 0 := adjSum_palindrome hy
      have ih' := ih (fun h hh => hys h (List.mem_cons_of_mem _ hh))
      have hmul := adjSum_mul_bound y.1 ys.prod.1
      simp only [List.prod_cons, Prod.fst_mul, List.length_cons]
      omega
  have h1 := hbd xs hgeo
  have h2 : (xs.prod.1).toWord = commWord n := by
    rw [hprod]
    simp [g, FreeGroup.toWord_mk, reduce_commWord]
  rw [h2, adjSum_commWord] at h1
  omega
