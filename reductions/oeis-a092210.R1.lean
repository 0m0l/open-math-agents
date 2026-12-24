import OMAStatements.S_oeis_a092210

-- Credit: @rich2600
-- Method: BBJumps: A306517 block calculus, ra_val, ofDigits_rep (https://github.com/rich2600/BBJumps). Every regular trajectory enters a family of run lists in which two runs grow by one per period, so all values are integer polynomials of degree two in 2^m, and equal values force equal run lists, which the kernel rules out.
-- Pasted lemmas: Copyright 2026 Rich Wagner, Apache License 2.0

namespace OMA.R_oeis_a092210_R1

open OMA.S_oeis_a092210

/-- The trajectories of 271 and 1422 meet no other trajectory of a listed term. -/
def H1 : Prop := ∀ u ∈ ([271, 1422] : List ℕ), ∀ t ∈ terms, u ≠ t → ∀ i j : ℕ, R^[i] u ≠ R^[j] t

/-- The trajectories of 3106 and 4136 meet no other trajectory of a listed term. -/
def H2 : Prop := ∀ u ∈ ([3106, 4136] : List ℕ), ∀ t ∈ terms, u ≠ t → ∀ i j : ℕ, R^[i] u ≠ R^[j] t

lemma rv_ofDigits_rep (n b : ℕ) :
    ((Nat.ofDigits 2 (List.replicate n b) : ℕ) : ℤ) = b * (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons]; push_cast [ih]; ring

lemma rv_E_cons (r : ℕ) (rs : List ℕ) (k : ℕ) :
    ((r :: rs).zipIdx k).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2)) =
      List.replicate r ((k + 1) % 2) ++
        (rs.zipIdx (k + 1)).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2)) := by
  simp [List.zipIdx_cons, List.flatMap_cons]

lemma rv_E_bits (rs : List ℕ) (k : ℕ) :
    ∀ x ∈ (rs.zipIdx k).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2)), x < 2 := by
  intro x hx
  simp only [List.mem_flatMap, List.mem_replicate] at hx
  obtain ⟨p, -, -, rfl⟩ := hx
  omega

lemma rv_E_head (r : ℕ) (rs : List ℕ) (k : ℕ) (hr : 0 < r) :
    (((r :: rs).zipIdx k).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).head? =
      some ((k + 1) % 2) := by
  rw [rv_E_cons]
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  simp [List.replicate_succ]

lemma rv_E_head_ne (rs : List ℕ) (k : ℕ) (h : ∀ x ∈ rs, 0 < x) :
    ((rs.zipIdx (k + 1)).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).head? ≠
      some ((k + 1) % 2) := by
  cases rs with
  | nil => simp
  | cons r rs =>
    rw [rv_E_head r rs (k + 1) (h r (by simp))]
    simp only [ne_eq, Option.some.injEq]
    omega

lemma rv_rep_cancel {b : ℕ} : ∀ (r r' : ℕ) (l l' : List ℕ), l.head? ≠ some b → l'.head? ≠ some b →
    List.replicate r b ++ l = List.replicate r' b ++ l' → r = r' ∧ l = l' := by
  intro r
  induction r with
  | zero =>
    intro r' l l' hl hl' h
    cases r' with
    | zero => simpa using h
    | succ r' => simp [List.replicate_succ] at h; subst h; simp at hl
  | succ r ih =>
    intro r' l l' hl hl' h
    cases r' with
    | zero => simp [List.replicate_succ] at h; subst h; simp at hl'
    | succ r' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih r' l l' hl hl' h
      exact ⟨by rw [h1], h2⟩

lemma rv_E_inj : ∀ (rs rs' : List ℕ) (k : ℕ), (∀ x ∈ rs, 0 < x) → (∀ x ∈ rs', 0 < x) →
    (rs.zipIdx k).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2)) =
      (rs'.zipIdx k).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2)) → rs = rs' := by
  intro rs
  induction rs with
  | nil =>
    intro rs' k _ h' h
    cases rs' with
    | nil => rfl
    | cons r' rs' =>
      rw [rv_E_cons] at h
      obtain ⟨q, hq⟩ : ∃ q, r' = q + 1 := ⟨r' - 1, by have := h' r' (by simp); omega⟩
      subst hq
      simp [List.replicate_succ] at h
  | cons r rs ih =>
    intro rs' k hp h' h
    cases rs' with
    | nil =>
      rw [rv_E_cons] at h
      obtain ⟨q, hq⟩ : ∃ q, r = q + 1 := ⟨r - 1, by have := hp r (by simp); omega⟩
      subst hq
      simp [List.replicate_succ] at h
    | cons r' rs' =>
      rw [rv_E_cons, rv_E_cons] at h
      have hp1 : ∀ x ∈ rs, 0 < x := fun x hx => hp x (by simp [hx])
      have hp2 : ∀ x ∈ rs', 0 < x := fun x hx => h' x (by simp [hx])
      obtain ⟨h1, h2⟩ := rv_rep_cancel r r' _ _ (rv_E_head_ne rs k hp1) (rv_E_head_ne rs' k hp2) h
      rw [h1, ih rs' (k + 1) hp1 hp2 h2]

lemma rv_digits (r : ℕ) (rs : List ℕ) (hr : 0 < r) :
    Nat.digits 2 (Nat.ofDigits 2
      (((r :: rs).zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) =
      (((r :: rs).zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := by
  have hb := rv_E_bits (r :: rs) 0
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp (rv_E_head r rs 0 hr)
  rw [ht] at hb ⊢
  apply Nat.digits_ofDigits 2 (by norm_num)
  · intro x hx; exact hb x (List.mem_reverse.mp hx)
  · intro _; simp

lemma rv_R (r : ℕ) (rs : List ℕ) (hr : 0 < r) :
    R (Nat.ofDigits 2 (((r :: rs).zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) =
      Nat.ofDigits 2 (((r :: rs).zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse +
      Nat.ofDigits 2 (((r :: rs).zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))) := by
  rw [R, rv_digits r rs hr, List.reverse_reverse]

lemma rv_V_inj (r r' : ℕ) (rs rs' : List ℕ) (hp : ∀ x ∈ r :: rs, 0 < x) (hp' : ∀ x ∈ r' :: rs', 0 < x)
    (h : Nat.ofDigits 2 (((r :: rs).zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse =
      Nat.ofDigits 2 (((r' :: rs').zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) :
    r :: rs = r' :: rs' := by
  have h2 := congrArg (Nat.digits 2) h
  rw [rv_digits r rs (hp r (by simp)), rv_digits r' rs' (hp' r' (by simp))] at h2
  exact rv_E_inj _ _ 0 hp hp' (List.reverse_injective h2)

lemma rv_rec (f : ℕ) : ∀ k acc : ℕ, k ≤ f →
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
      (fun _ ih k acc => if k = 0 then acc else ih (k / 2) (2 * acc + k % 2)) f k acc =
      acc * 2 ^ (Nat.digits 2 k).length + Nat.ofDigits 2 (Nat.digits 2 k).reverse := by
  induction f with
  | zero => intro k acc hk; obtain rfl : k = 0 := by omega
            simp
  | succ f ih =>
    intro k acc hk
    by_cases h0 : k = 0
    · subst h0; simp
    · show (if k = 0 then acc else _) = _
      have hd := Nat.digits_def' (show 1 < 2 by norm_num) (show 0 < k by omega)
      rw [if_neg h0, ih (k / 2) _ (by omega), hd]
      simp only [List.length_cons, List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton,
        List.length_reverse, pow_succ]
      ring

lemma rv_iter (e s : ℕ) : R^[e] s = (fun n => n + Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
      (fun _ ih k acc => if k = 0 then acc else ih (k / 2) (2 * acc + k % 2)) n n 0)^[e] s := by
  have : R = fun n => n + Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
      (fun _ ih k acc => if k = 0 then acc else ih (k / 2) (2 * acc + k % 2)) n n 0 := by
    funext n; rw [rv_rec n n 0 le_rfl]; simp [R]
  rw [this]


lemma rv_V_inj2 (rs rs' : List ℕ) (hp : ∀ x ∈ rs, 0 < x) (hp' : ∀ x ∈ rs', 0 < x)
    (hn : rs ≠ []) (hn' : rs' ≠ [])
    (h : Nat.ofDigits 2 ((rs.zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse =
      Nat.ofDigits 2 ((rs'.zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) :
    rs = rs' := by
  obtain ⟨r, t, rfl⟩ := List.exists_cons_of_ne_nil hn
  obtain ⟨r', t', rfl⟩ := List.exists_cons_of_ne_nil hn'
  exact rv_V_inj r r' t t' hp hp' h

lemma rv_zw_pos (m : ℕ) : ∀ (A D : List ℕ), (∀ x ∈ A, 0 < x) →
    ∀ x ∈ List.zipWith (fun a d => a + d * m) A D, 0 < x := by
  intro A
  induction A with
  | nil => intro D _ x hx; simp at hx
  | cons a A ih =>
    intro D hA x hx
    cases D with
    | nil => simp at hx
    | cons d D =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := hA a (by simp); omega
      · exact ih D (fun y hy => hA y (by simp [hy])) x hx

lemma rv_zw_getD (m : ℕ) : ∀ (A D : List ℕ) (i : ℕ), A.length = D.length →
    (List.zipWith (fun a d => a + d * m) A D).getD i 0 = A.getD i 0 + D.getD i 0 * m := by
  intro A
  induction A with
  | nil => intro D i h; cases D with
    | nil => simp
    | cons d D => simp at h
  | cons a A ih =>
    intro D i h
    cases D with
    | nil => simp at h
    | cons d D =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih D i (by simpa using h)

lemma rv_sep (A D A' D' : List ℕ)
    (h : (A.length == D.length && A'.length == D'.length && A.all (fun x => 0 < x) &&
      A'.all (fun x => 0 < x) && 0 < A.length && 0 < A'.length &&
      (A.length != A'.length ||
        (List.range A.length).any (fun i => D.getD i 0 == 0 && D'.getD i 0 == 0 && A.getD i 0 != A'.getD i 0) ||
        (List.range A.length).any (fun i => (List.range A.length).any (fun j =>
          D.getD i 0 == D.getD j 0 && D'.getD i 0 == D'.getD j 0 &&
            A.getD i 0 + A'.getD j 0 != A.getD j 0 + A'.getD i 0)))) = true)
    (m m' : ℕ) :
    Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) A D).zipIdx 0).flatMap
      (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse ≠
    Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m') A' D').zipIdx 0).flatMap
      (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hl'⟩, hp⟩, hp'⟩, hn⟩, hn'⟩, hs⟩ := h
  intro heq
  have hz := rv_V_inj2 _ _ (rv_zw_pos m A D hp) (rv_zw_pos m' A' D' hp')
    (by rw [ne_eq, ← List.length_eq_zero_iff, List.length_zipWith]; omega)
    (by rw [ne_eq, ← List.length_eq_zero_iff, List.length_zipWith]; omega) heq
  have hlen := congrArg List.length hz
  simp only [List.length_zipWith] at hlen
  have hg : ∀ i, A.getD i 0 + D.getD i 0 * m = A'.getD i 0 + D'.getD i 0 * m' := by
    intro i
    rw [← rv_zw_getD m A D i hl, ← rv_zw_getD m' A' D' i hl', hz]
  rcases hs with (hs | ⟨i, -, ⟨h1, h2⟩, h3⟩) | ⟨i, -, j, -, ⟨h1, h2⟩, h3⟩
  · omega
  · have := hg i; rw [h1, h2] at this; simp at this; exact h3 this
  · have hi := hg i; have hj := hg j
    rw [← h1, ← h2] at hj
    generalize D.getD i 0 * m = X at hi hj
    generalize D'.getD i 0 * m' = Y at hi hj
    omega

lemma rv_table_sep (T : List (ℕ × ℕ × List (List ℕ × List ℕ)))
    (hT : (T.all fun x => T.all fun y => x.1 == y.1 || x.2.2.all fun p => y.2.2.all fun q =>
      (p.1.length == p.2.length && q.1.length == q.2.length && p.1.all (fun x => 0 < x) &&
      q.1.all (fun x => 0 < x) && 0 < p.1.length && 0 < q.1.length &&
      (p.1.length != q.1.length ||
        (List.range p.1.length).any (fun i => p.2.getD i 0 == 0 && q.2.getD i 0 == 0 && p.1.getD i 0 != q.1.getD i 0) ||
        (List.range p.1.length).any (fun i => (List.range p.1.length).any (fun j =>
          p.2.getD i 0 == p.2.getD j 0 && q.2.getD i 0 == q.2.getD j 0 &&
            p.1.getD i 0 + q.1.getD j 0 != p.1.getD j 0 + q.1.getD i 0))))) = true) :
    ∀ x ∈ T, ∀ y ∈ T, x.1 ≠ y.1 → ∀ p ∈ x.2.2, ∀ q ∈ y.2.2, ∀ m m' : ℕ,
    Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) p.1 p.2).zipIdx 0).flatMap
      (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse ≠
    Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m') q.1 q.2).zipIdx 0).flatMap
      (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := by
  intro x hx y hy hxy p hp q hq m m'
  simp only [List.all_eq_true] at hT
  have h := hT x hx y hy
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with h | h
  · exact absurd h hxy
  · exact rv_sep _ _ _ _ (h p hp q hq) m m'

lemma rv_join (T : List (ℕ × ℕ × List (List ℕ × List ℕ)))
    (hT : (T.all fun x => T.all fun y => x.1 == y.1 || x.2.2.all fun p => y.2.2.all fun q =>
      (p.1.length == p.2.length && q.1.length == q.2.length && p.1.all (fun x => 0 < x) &&
      q.1.all (fun x => 0 < x) && 0 < p.1.length && 0 < q.1.length &&
      (p.1.length != q.1.length ||
        (List.range p.1.length).any (fun i => p.2.getD i 0 == 0 && q.2.getD i 0 == 0 && p.1.getD i 0 != q.1.getD i 0) ||
        (List.range p.1.length).any (fun i => (List.range p.1.length).any (fun j =>
          p.2.getD i 0 == p.2.getD j 0 && q.2.getD i 0 == q.2.getD j 0 &&
            p.1.getD i 0 + q.1.getD j 0 != p.1.getD j 0 + q.1.getD i 0))))) = true)
    (hreg : ∀ x ∈ T, ∀ n, x.2.1 ≤ n → ∃ p ∈ x.2.2, ∃ m,
      R^[n] x.1 = Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) p.1 p.2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) :
    ∀ x ∈ T, ∀ y ∈ T, x.1 ≠ y.1 → ∀ i j : ℕ, R^[i] x.1 ≠ R^[j] y.1 := by
  intro x hx y hy hxy i j h
  have h2 : R^[(x.2.1 + y.2.1) + i] x.1 = R^[(x.2.1 + y.2.1) + j] y.1 := by
    rw [Function.iterate_add_apply R (x.2.1 + y.2.1) i, Function.iterate_add_apply R (x.2.1 + y.2.1) j, h]
  obtain ⟨p, hp, m, hm⟩ := hreg x hx (x.2.1 + y.2.1 + i) (by omega)
  obtain ⟨q, hq, m', hm'⟩ := hreg y hy (x.2.1 + y.2.1 + j) (by omega)
  rw [hm, hm'] at h2
  exact rv_table_sep T hT x hx y hy hxy p hp q hq m m' h2

lemma rv_pairs (T : List (ℕ × ℕ × List (List ℕ × List ℕ)))
    (hT : (T.all fun x => T.all fun y => x.1 == y.1 || x.2.2.all fun p => y.2.2.all fun q =>
      (p.1.length == p.2.length && q.1.length == q.2.length && p.1.all (fun x => 0 < x) &&
      q.1.all (fun x => 0 < x) && 0 < p.1.length && 0 < q.1.length &&
      (p.1.length != q.1.length ||
        (List.range p.1.length).any (fun i => p.2.getD i 0 == 0 && q.2.getD i 0 == 0 && p.1.getD i 0 != q.1.getD i 0) ||
        (List.range p.1.length).any (fun i => (List.range p.1.length).any (fun j =>
          p.2.getD i 0 == p.2.getD j 0 && q.2.getD i 0 == q.2.getD j 0 &&
            p.1.getD i 0 + q.1.getD j 0 != p.1.getD j 0 + q.1.getD i 0))))) = true)
    (hreg : ∀ x ∈ T, ∀ n, x.2.1 ≤ n → ∃ p ∈ x.2.2, ∃ m,
      R^[n] x.1 = Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) p.1 p.2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse)
    (S : List ℕ) (hcov : (S.all fun s => T.any fun x => x.1 == s) = true) :
    ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i j : ℕ, R^[i] s ≠ R^[j] t := by
  intro s hs t ht hst i j
  simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨x, hx, rfl⟩ := hcov s hs
  obtain ⟨y, hy, rfl⟩ := hcov t ht
  exact rv_join T hT hreg x hx y hy hst i j

lemma rv_ofDigits_rep_nat (n b : ℕ) : Nat.ofDigits 2 (List.replicate n b) = b * (2 ^ n - 1) := by
  have h := rv_ofDigits_rep n b
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  apply @Nat.cast_injective ℤ
  rw [h, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

lemma rv_E_length : ∀ (rs : List ℕ) (k : ℕ),
    ((rs.zipIdx k).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).length = rs.sum := by
  intro rs
  induction rs with
  | nil => intro k; simp
  | cons r rs ih => intro k; rw [rv_E_cons, List.length_append, List.length_replicate, ih, List.sum_cons]

lemma rv_foldV_aux : ∀ (rs : List ℕ) (k acc : ℕ),
    (rs.zipIdx k).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) acc =
      acc * 2 ^ rs.sum + Nat.ofDigits 2 ((rs.zipIdx k).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := by
  intro rs
  induction rs with
  | nil => intro k acc; simp
  | cons r rs ih =>
    intro k acc
    rw [rv_E_cons, List.zipIdx_cons, List.foldl_cons, ih, List.reverse_append, Nat.ofDigits_append,
      List.reverse_replicate, List.length_reverse, rv_E_length, rv_ofDigits_rep_nat, List.sum_cons, pow_add]
    dsimp only
    ring

/-- The value of a run list by arithmetic on the run lengths (what the kernel evaluates). -/
lemma rv_foldV (rs : List ℕ) :
    (rs.zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0 =
      Nat.ofDigits 2 ((rs.zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := by
  rw [rv_foldV_aux]; simp

lemma rv_foldW_aux : ∀ (rs : List ℕ) (k : ℕ),
    (rs.zipIdx k).foldr (fun z acc => (z.2 + 1) % 2 * (2 ^ z.1 - 1) + 2 ^ z.1 * acc) 0 =
      Nat.ofDigits 2 ((rs.zipIdx k).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))) := by
  intro rs
  induction rs with
  | nil => intro k; simp
  | cons r rs ih =>
    intro k
    rw [rv_E_cons, List.zipIdx_cons, List.foldr_cons, ih, Nat.ofDigits_append, List.length_replicate,
      rv_ofDigits_rep_nat]

lemma rv_foldW (rs : List ℕ) :
    (rs.zipIdx 0).foldr (fun z acc => (z.2 + 1) % 2 * (2 ^ z.1 - 1) + 2 ^ z.1 * acc) 0 =
      Nat.ofDigits 2 ((rs.zipIdx 0).flatMap (fun z => List.replicate z.1 ((z.2 + 1) % 2))) :=
  rv_foldW_aux rs 0

/-- Values of run strings with run lengths `a + d * m` (`d ≤ 1`) are polynomials in `2 ^ m` of degree at most the
number of growing runs, both read from the top (`P`) and from the bottom (`Q`). -/
lemma rv_poly : ∀ (A D : List ℕ) (k : ℕ), A.length = D.length → (∀ d ∈ D, d ≤ 1) →
    ∃ P Q : Polynomial ℤ, P.natDegree ≤ D.sum ∧ Q.natDegree ≤ D.sum ∧ ∀ m : ℕ,
      ((Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) A D).zipIdx k).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse : ℕ) : ℤ) = P.eval (2 ^ m) ∧
      ((Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) A D).zipIdx k).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))) : ℕ) : ℤ) = Q.eval (2 ^ m) ∧
      (((List.zipWith (fun a d => a + d * m) A D).zipIdx k).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).length = A.sum + D.sum * m := by
  intro A
  induction A with
  | nil =>
    intro D k hl _
    cases D with
    | nil => exact ⟨0, 0, by simp, by simp, fun m => by simp⟩
    | cons d D => simp at hl
  | cons a A ih =>
    intro D k hl hd
    cases D with
    | nil => simp at hl
    | cons d D =>
      obtain ⟨P, Q, hP, hQ, h⟩ := ih D (k + 1) (by simpa using hl) (fun x hx => hd x (by simp [hx]))
      have hd1 : d ≤ 1 := hd d (by simp)
      refine ⟨P + Polynomial.C ((2 : ℤ) ^ A.sum * ((k + 1) % 2 : ℕ)) * Polynomial.X ^ D.sum *
          (Polynomial.C ((2 : ℤ) ^ a) * Polynomial.X ^ d - 1),
        Polynomial.C (((k + 1) % 2 : ℕ) : ℤ) * (Polynomial.C ((2 : ℤ) ^ a) * Polynomial.X ^ d - 1) +
          Polynomial.C ((2 : ℤ) ^ a) * Polynomial.X ^ d * Q, ?_, ?_, ?_⟩
      · simp only [List.sum_cons]
        refine Polynomial.natDegree_add_le_of_degree_le (hP.trans (by omega)) ?_
        refine (Polynomial.natDegree_mul_le_of_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _))
          (Polynomial.natDegree_sub_le_of_le
            ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _))
            (le_of_eq Polynomial.natDegree_one))).trans ?_
        simp only [max_def]; split_ifs <;> omega
      · simp only [List.sum_cons]
        refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
        · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          refine (Polynomial.natDegree_sub_le_of_le
            ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _))
            (le_of_eq Polynomial.natDegree_one)).trans ?_
          simp only [max_def]; split_ifs <;> omega
        · refine (Polynomial.natDegree_mul_le_of_le
            ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)) hQ).trans ?_
          omega
      · intro m
        obtain ⟨h1, h2, h3⟩ := h m
        simp only [List.zipWith_cons_cons, rv_E_cons]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.reverse_append, Nat.ofDigits_append, List.reverse_replicate, List.length_reverse, h3]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [h1, rv_ofDigits_rep]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
          rw [pow_add, pow_add, show d * m = m * d from mul_comm _ _,
            show D.sum * m = m * D.sum from mul_comm _ _, pow_mul, pow_mul]
          ring
        · rw [Nat.ofDigits_append, List.length_replicate]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [h2, rv_ofDigits_rep]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
          rw [pow_add, show d * m = m * d from mul_comm _ _, pow_mul]
          try ring
        · rw [List.length_append, List.length_replicate, h3, List.sum_cons, List.sum_cons]
          ring

/-- One Reverse-and-Add step between two run families, from three evaluations: both sides are polynomials of
degree at most 2 in `2 ^ m`, so agreement at `m = 0, 1, 2` gives agreement for every `m`. -/
lemma rv_step (A D A' D' : List ℕ) (c : ℕ)
    (h : (A.length = D.length ∧ A'.length = D'.length ∧ (∀ d ∈ D, d ≤ 1) ∧ (∀ d ∈ D', d ≤ 1) ∧
      D.sum ≤ 2 ∧ D'.sum ≤ 2 ∧ 0 < A.headD 0 ∧ 0 < A.length) ∧
      ∀ m ∈ [0, 1, 2],
        ((List.zipWith (fun a d => a + d * m) A D).zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0 +
        ((List.zipWith (fun a d => a + d * m) A D).zipIdx 0).foldr (fun z acc => (z.2 + 1) % 2 * (2 ^ z.1 - 1) + 2 ^ z.1 * acc) 0 =
        ((List.zipWith (fun a d => a + d * (m + c)) A' D').zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0) (m : ℕ) :
    R (Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) A D).zipIdx 0).flatMap
      (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) =
    Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * (m + c)) A' D').zipIdx 0).flatMap
      (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := by
  obtain ⟨⟨hl, hl', hd, hd', hs, hs', hh, hn⟩, hm⟩ := h
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := rv_poly A D 0 hl hd
  obtain ⟨P', Q', hP', -, hPQ'⟩ := rv_poly A' D' 0 hl' hd'
  cases A with
  | nil => simp at hn
  | cons a A =>
  cases D with
  | nil => simp at hl
  | cons d D =>
  have key : P + Q = P'.comp (Polynomial.C ((2 : ℤ) ^ c) * Polynomial.X) := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ {1, 2, 4}
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      obtain ⟨j, hj, rfl⟩ : ∃ j ∈ [0, 1, 2], x = 2 ^ j := by
        rcases hx with rfl | rfl | rfl
        exacts [⟨0, by simp, by norm_num⟩, ⟨1, by simp, by norm_num⟩, ⟨2, by simp, by norm_num⟩]
      have hmj := hm j hj
      rw [rv_foldV, rv_foldW, rv_foldV] at hmj
      have e := congrArg (fun n : ℕ => (n : ℤ)) hmj
      simp only [Nat.cast_add] at e
      rw [(hPQ j).1, (hPQ j).2.1, (hPQ' (j + c)).1] at e
      rw [Polynomial.eval_add, e, Polynomial.eval_comp]
      congr 1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, pow_add]
      ring
    · have h1 : (P + Q).natDegree ≤ 2 :=
        Polynomial.natDegree_add_le_of_degree_le (by omega) (by omega)
      have h2 : (P'.comp (Polynomial.C ((2 : ℤ) ^ c) * Polynomial.X)).natDegree ≤ 2 := by
        refine Polynomial.natDegree_comp_le.trans ?_
        have : (Polynomial.C ((2 : ℤ) ^ c) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
        calc P'.natDegree * (Polynomial.C ((2 : ℤ) ^ c) * Polynomial.X).natDegree ≤ 2 * 1 :=
              Nat.mul_le_mul (by omega) this
          _ = 2 := by norm_num
      rw [show ({1, 2, 4} : Finset ℤ).card = 3 by rfl]
      omega
  simp only [List.zipWith_cons_cons] at hPQ ⊢
  simp only [List.headD_cons] at hh
  rw [rv_R _ _ (by omega)]
  apply @Nat.cast_injective ℤ
  rw [Nat.cast_add, (hPQ m).1, (hPQ m).2.1, ← Polynomial.eval_add, key, Polynomial.eval_comp,
    (hPQ' (m + c)).1]
  congr 1
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, pow_add]
  ring

/-- The regime of one regular seed from a kernel-checkable certificate: the value after `e` steps (computed with
the structural form of `R`) and the four step identities at `m = 0, 1, 2`. -/
lemma rv_regime (s e : ℕ) (P : List (List ℕ × List ℕ))
    (h : P.length = 4 ∧
      (fun n => n + Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
        (fun _ ih k acc => if k = 0 then acc else ih (k / 2) (2 * acc + k % 2)) n n 0)^[e] s =
        ((List.zipWith (fun a d => a + d * 0) (P.getD 0 ([], [])).1 (P.getD 0 ([], [])).2).zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0 ∧
      ∀ r ∈ [0, 1, 2, 3],
        (((P.getD r ([], [])).1).length = ((P.getD r ([], [])).2).length ∧ ((P.getD ((r + 1) % 4) ([], [])).1).length = ((P.getD ((r + 1) % 4) ([], [])).2).length ∧ (∀ d ∈ ((P.getD r ([], [])).2), d ≤ 1) ∧ (∀ d ∈ ((P.getD ((r + 1) % 4) ([], [])).2), d ≤ 1) ∧
        ((P.getD r ([], [])).2).sum ≤ 2 ∧ ((P.getD ((r + 1) % 4) ([], [])).2).sum ≤ 2 ∧ 0 < ((P.getD r ([], [])).1).headD 0 ∧ 0 < ((P.getD r ([], [])).1).length) ∧
        ∀ m ∈ [0, 1, 2],
          ((List.zipWith (fun a d => a + d * m) ((P.getD r ([], [])).1) ((P.getD r ([], [])).2)).zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0 +
          ((List.zipWith (fun a d => a + d * m) ((P.getD r ([], [])).1) ((P.getD r ([], [])).2)).zipIdx 0).foldr (fun z acc => (z.2 + 1) % 2 * (2 ^ z.1 - 1) + 2 ^ z.1 * acc) 0 =
          ((List.zipWith (fun a d => a + d * (m + (r / 3))) ((P.getD ((r + 1) % 4) ([], [])).1) ((P.getD ((r + 1) % 4) ([], [])).2)).zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0) :
    ∀ n, e ≤ n → ∃ p ∈ P, ∃ m : ℕ, R^[n] s =
      Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) p.1 p.2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := by
  obtain ⟨hl, hb, hs⟩ := h
  have s0 : ∀ m : ℕ, R (Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) (P.getD 0 ([], [])).1 (P.getD 0 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) = Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) (P.getD 1 ([], [])).1 (P.getD 1 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := fun m => rv_step _ _ _ _ 0 (hs 0 (by simp)) m
  have s1 : ∀ m : ℕ, R (Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) (P.getD 1 ([], [])).1 (P.getD 1 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) = Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) (P.getD 2 ([], [])).1 (P.getD 2 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := fun m => rv_step _ _ _ _ 0 (hs 1 (by simp)) m
  have s2 : ∀ m : ℕ, R (Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) (P.getD 2 ([], [])).1 (P.getD 2 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) = Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) (P.getD 3 ([], [])).1 (P.getD 3 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := fun m => rv_step _ _ _ _ 0 (hs 2 (by simp)) m
  have s3 : ∀ m : ℕ, R (Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) (P.getD 3 ([], [])).1 (P.getD 3 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse) = Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * (m + 1)) (P.getD 0 ([], [])).1 (P.getD 0 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := fun m => rv_step _ _ _ _ 1 (hs 3 (by simp)) m
  have t0 : ∀ m : ℕ, R^[e + 4 * m] s = Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) (P.getD 0 ([], [])).1 (P.getD 0 ([], [])).2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse := by
    intro m
    induction m with
    | zero => rw [rv_iter]; exact hb.trans (rv_foldV _)
    | succ m ih =>
      rw [show e + 4 * (m + 1) = 4 + (e + 4 * m) by ring, Function.iterate_add_apply]
      show R (R (R (R (R^[e + 4 * m] s)))) = _
      rw [ih, s0, s1, s2, s3]
  have mem : ∀ r < 4, P.getD r ([], []) ∈ P := by
    intro r hr
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  intro n hn
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 4 ∧ n = e + 4 * m + r :=
    ⟨(n - e) / 4, (n - e) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · exact ⟨_, mem 0 (by norm_num), m, t0 m⟩
  · exact ⟨_, mem 1 (by norm_num), m, by rw [Function.iterate_succ_apply', t0, s0]⟩
  · exact ⟨_, mem 2 (by norm_num), m, by
      rw [show e + 4 * m + 2 = (e + 4 * m + 1) + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', t0, s0, s1]⟩
  · exact ⟨_, mem 3 (by norm_num), m, by
      rw [show e + 4 * m + 3 = (e + 4 * m + 2) + 1 by ring, show e + 4 * m + 2 = (e + 4 * m + 1) + 1 by ring,
        Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', t0, s0, s1, s2]⟩

lemma rv_table_regime (T : List (ℕ × ℕ × List (List ℕ × List ℕ)))
    (h : ∀ x ∈ T, x.2.2.length = 4 ∧
      (fun n => n + Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
        (fun _ ih k acc => if k = 0 then acc else ih (k / 2) (2 * acc + k % 2)) n n 0)^[x.2.1] x.1 =
        ((List.zipWith (fun a d => a + d * 0) (x.2.2.getD 0 ([], [])).1 (x.2.2.getD 0 ([], [])).2).zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0 ∧
      ∀ r ∈ [0, 1, 2, 3],
        (((x.2.2.getD r ([], [])).1).length = ((x.2.2.getD r ([], [])).2).length ∧ ((x.2.2.getD ((r + 1) % 4) ([], [])).1).length = ((x.2.2.getD ((r + 1) % 4) ([], [])).2).length ∧ (∀ d ∈ ((x.2.2.getD r ([], [])).2), d ≤ 1) ∧ (∀ d ∈ ((x.2.2.getD ((r + 1) % 4) ([], [])).2), d ≤ 1) ∧
        ((x.2.2.getD r ([], [])).2).sum ≤ 2 ∧ ((x.2.2.getD ((r + 1) % 4) ([], [])).2).sum ≤ 2 ∧ 0 < ((x.2.2.getD r ([], [])).1).headD 0 ∧ 0 < ((x.2.2.getD r ([], [])).1).length) ∧
        ∀ m ∈ [0, 1, 2],
          ((List.zipWith (fun a d => a + d * m) ((x.2.2.getD r ([], [])).1) ((x.2.2.getD r ([], [])).2)).zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0 +
          ((List.zipWith (fun a d => a + d * m) ((x.2.2.getD r ([], [])).1) ((x.2.2.getD r ([], [])).2)).zipIdx 0).foldr (fun z acc => (z.2 + 1) % 2 * (2 ^ z.1 - 1) + 2 ^ z.1 * acc) 0 =
          ((List.zipWith (fun a d => a + d * (m + (r / 3))) ((x.2.2.getD ((r + 1) % 4) ([], [])).1) ((x.2.2.getD ((r + 1) % 4) ([], [])).2)).zipIdx 0).foldl (fun acc z => acc * 2 ^ z.1 + (z.2 + 1) % 2 * (2 ^ z.1 - 1)) 0) :
    ∀ x ∈ T, ∀ n, x.2.1 ≤ n → ∃ p ∈ x.2.2, ∃ m : ℕ,
      R^[n] x.1 = Nat.ofDigits 2 (((List.zipWith (fun a d => a + d * m) p.1 p.2).zipIdx 0).flatMap
        (fun z => List.replicate z.1 ((z.2 + 1) % 2))).reverse :=
  fun x hx => rv_regime x.1 x.2.1 x.2.2 (h x hx)

set_option maxHeartbeats 1000000 in
theorem regular_pairs : ∀ s ∈ ([1, 16, 64, 74, 98, 107, 259, 266, 275, 298, 398, 442, 454, 522, 794, 911, 1027, 1046, 1057, 1066, 1070, 1073, 1076, 1081, 1082, 1085, 1115, 1274, 1562, 1570, 1967, 2070, 2329, 3355, 3871, 4099, 4114, 4120, 4126, 4152, 4182, 4189] : List ℕ), ∀ t ∈ ([1, 16, 64, 74, 98, 107, 259, 266, 275, 298, 398, 442, 454, 522, 794, 911, 1027, 1046, 1057, 1066, 1070, 1073, 1076, 1081, 1082, 1085, 1115, 1274, 1562, 1570, 1967, 2070, 2329, 3355, 3871, 4099, 4114, 4120, 4126, 4152, 4182, 4189] : List ℕ), s ≠ t →
    ∀ i j : ℕ, R^[i] s ≠ R^[j] t :=
  rv_pairs
    [(1, 21, [([1, 1, 6, 1, 1, 6], [0, 0, 1, 0, 0, 1]), ([2, 4, 1, 3, 4, 1, 1], [0, 1, 0, 0, 1, 0, 0]), ([1, 1, 6, 1, 1, 7], [0, 0, 1, 0, 0, 1]), ([2, 6, 1, 1, 5, 1, 1], [0, 1, 0, 0, 1, 0, 0])]),
    (16, 182, [([1, 1, 11, 1, 1, 12, 1, 1, 8, 1, 1, 2, 1, 1, 18, 1, 1, 18, 1, 1, 2, 1, 1, 9, 1, 1, 11, 1, 1, 12], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 11, 1, 1, 10, 1, 3, 8, 1, 1, 2, 1, 1, 18, 1, 1, 18, 1, 1, 2, 1, 1, 7, 1, 3, 11, 1, 1, 10, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 12, 1, 1, 11, 1, 1, 9, 1, 1, 2, 1, 1, 18, 1, 1, 18, 1, 1, 2, 1, 1, 8, 1, 1, 12, 1, 1, 12], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 10, 1, 3, 11, 1, 1, 7, 1, 4, 3, 16, 1, 3, 16, 1, 4, 3, 8, 1, 1, 10, 1, 3, 10, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (64, 12, [([1, 1, 4, 1, 1, 1, 2, 5], [0, 0, 1, 0, 0, 0, 0, 1]), ([2, 3, 1, 5, 3, 1, 1], [0, 1, 0, 0, 1, 0, 0]), ([1, 1, 5, 3, 1, 6], [0, 0, 1, 0, 0, 1]), ([2, 7, 1, 1, 4, 1, 1], [0, 1, 0, 0, 1, 0, 0])]),
    (74, 32, [([1, 1, 5, 1, 1, 5, 1, 1, 5, 1, 1, 5], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 5, 1, 1, 5, 1, 1, 5, 1, 1, 6], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 5, 1, 1, 5, 1, 1, 5, 1, 1, 4, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (98, 30, [([1, 1, 6, 1, 1, 4, 1, 1, 5, 1, 1, 6], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 3, 4, 1, 1, 3, 1, 3, 4, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 6, 1, 1, 5, 1, 1, 4, 1, 1, 7], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 6, 1, 1, 3, 1, 3, 4, 1, 1, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (107, 10, [([2, 1, 1, 3, 1, 4, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 3, 2, 1, 3, 1, 4], [0, 0, 1, 0, 0, 0, 0, 1]), ([2, 5, 2, 1, 1, 1, 2, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 3, 1, 3, 2, 2, 4], [0, 0, 1, 0, 0, 0, 0, 1])]),
    (259, 65, [([1, 1, 10, 1, 1, 11, 1, 1, 10, 1, 1, 11], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 10, 1, 1, 9, 1, 3, 10, 1, 1, 9, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 11, 1, 1, 10, 1, 1, 11, 1, 1, 11], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 9, 1, 3, 10, 1, 1, 9, 1, 3, 9, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (266, 10, [([1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 3, 1, 1, 2, 1, 1, 2, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 4, 4, 3, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0])]),
    (275, 31, [([1, 1, 6, 1, 1, 4, 1, 1, 4, 1, 1, 6], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 3, 2, 1, 3, 2, 1, 3, 4, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 6, 1, 1, 4, 1, 1, 4, 1, 1, 7], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 6, 1, 1, 4, 1, 1, 4, 1, 1, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (298, 48, [([1, 1, 3, 1, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 4], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 3, 1, 1, 2, 1, 3, 1, 1, 1, 2, 1, 2, 3, 1, 1, 1, 2, 1, 2, 3, 3, 1, 1, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 4, 1, 1, 3, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 4, 1, 1, 4], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 2, 1, 3, 3, 1, 2, 4, 3, 1, 1, 2, 4, 3, 1, 1, 1, 2, 1, 3, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (398, 78, [([1, 1, 12, 1, 1, 13, 1, 1, 12, 1, 1, 13], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 12, 1, 1, 11, 1, 3, 12, 1, 1, 11, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 13, 1, 1, 12, 1, 1, 13, 1, 1, 13], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 11, 1, 3, 12, 1, 1, 11, 1, 3, 11, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (442, 36, [([1, 1, 4, 1, 1, 9, 1, 1, 9, 1, 1, 5], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 1, 9, 1, 1, 9, 1, 1, 3, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 5, 1, 1, 9, 1, 1, 9, 1, 1, 5], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 3, 1, 3, 7, 1, 3, 7, 1, 3, 3, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (454, 18, [([1, 1, 4, 1, 1, 3, 1, 1, 4, 1, 1, 4], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 2, 1, 3, 3, 1, 1, 2, 1, 3, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 4, 1, 1, 4, 1, 1, 3, 1, 1, 5], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 1, 2, 1, 3, 3, 1, 1, 3, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (522, 164, [([1, 1, 14, 1, 1, 34, 7, 1, 32, 1, 1, 15], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 14, 1, 1, 32, 2, 4, 1, 3, 32, 1, 1, 13, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 15, 1, 1, 31, 1, 3, 3, 4, 32, 1, 1, 15], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 13, 1, 3, 30, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 30, 1, 3, 13, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (794, 256, [([1, 1, 14, 1, 1, 19, 1, 1, 21, 3, 1, 23, 1, 1, 22, 3, 1, 21, 1, 1, 19, 1, 1, 15], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 14, 1, 1, 19, 1, 1, 23, 1, 1, 21, 1, 3, 24, 1, 1, 21, 1, 1, 19, 1, 1, 13, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 15, 1, 1, 19, 1, 1, 20, 1, 1, 1, 2, 22, 1, 1, 22, 1, 1, 1, 2, 21, 1, 1, 19, 1, 1, 15], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 13, 1, 3, 17, 1, 3, 19, 1, 5, 22, 1, 1, 21, 1, 5, 19, 1, 3, 17, 1, 3, 13, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (911, 9, [([1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 2, 1, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 3, 2, 1, 1, 1, 1, 3, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1027, 31, [([1, 1, 6, 1, 1, 5, 1, 1, 6, 1, 1, 6], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 3, 5, 1, 1, 4, 1, 3, 4, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 6, 1, 1, 6, 1, 1, 5, 1, 1, 7], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 6, 1, 1, 4, 1, 3, 5, 1, 1, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1046, 138, [([1, 1, 26, 1, 1, 9, 1, 4, 1, 3, 1, 1, 5, 4, 9, 1, 1, 27], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 26, 1, 1, 8, 1, 1, 1, 1, 3, 3, 1, 1, 3, 2, 2, 2, 9, 1, 1, 25, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 27, 1, 1, 11, 4, 3, 1, 1, 2, 1, 4, 1, 10, 1, 1, 27], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 25, 1, 3, 9, 2, 2, 2, 1, 1, 3, 1, 1, 1, 1, 1, 3, 8, 1, 3, 25, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1057, 39, [([1, 1, 7, 1, 1, 8, 1, 1, 7, 1, 1, 8], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 7, 1, 1, 6, 1, 3, 7, 1, 1, 6, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 8, 1, 1, 7, 1, 1, 8, 1, 1, 8], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 6, 1, 3, 7, 1, 1, 6, 1, 3, 6, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1066, 37, [([2, 12, 2, 1, 2, 1, 2, 1, 1, 1, 9, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 10, 1, 3, 1, 2, 1, 2, 2, 2, 11], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 9, 1, 3, 1, 2, 1, 2, 1, 4, 9, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 11, 2, 1, 2, 1, 2, 1, 3, 1, 12], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])]),
    (1070, 24, [([1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 2, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 4, 3, 1, 1, 3, 1, 1, 4, 3, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 2, 1, 1, 4], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 3, 1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 2, 1, 1, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1073, 227, [([1, 1, 13, 1, 1, 17, 1, 1, 22, 1, 4, 1, 12, 1, 1, 13, 4, 23, 1, 1, 16, 1, 1, 14], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 13, 1, 1, 15, 1, 3, 21, 1, 1, 1, 1, 3, 10, 1, 3, 11, 2, 2, 2, 21, 1, 3, 16, 1, 1, 12, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 14, 1, 1, 16, 1, 1, 25, 4, 11, 1, 1, 11, 1, 4, 1, 23, 1, 1, 17, 1, 1, 14], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 12, 1, 3, 16, 1, 1, 23, 2, 2, 2, 11, 1, 1, 10, 1, 1, 1, 1, 3, 23, 1, 1, 15, 1, 3, 12, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1076, 52, [([1, 1, 6, 1, 1, 4, 1, 1, 2, 1, 1, 3, 1, 1, 4, 1, 1, 2, 1, 1, 4, 1, 1, 6], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 3, 2, 1, 4, 3, 3, 1, 1, 2, 1, 4, 3, 2, 1, 3, 4, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 6, 1, 1, 4, 1, 1, 2, 1, 1, 4, 1, 1, 3, 1, 1, 2, 1, 1, 4, 1, 1, 7], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 6, 1, 1, 4, 1, 1, 2, 1, 1, 2, 1, 3, 3, 1, 1, 2, 1, 1, 4, 1, 1, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1081, 11, [([1, 1, 2, 1, 1, 3, 1, 1, 3, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 2, 1, 1, 3, 1, 1, 3, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 3, 1, 1, 3, 1, 1, 3, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1082, 8, [([1, 1, 2, 2, 1, 2, 1, 3, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 2, 1, 2, 1, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 2, 1, 3, 1, 2, 2, 2, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 3, 1, 2, 1, 4, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1085, 7, [([1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 2, 1, 2, 3, 1, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 3, 1, 1, 1, 1, 1, 2, 1, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 3, 1, 1, 2, 3, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1115, 15, [([1, 1, 2, 3, 1, 3, 1, 1, 2, 3, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 1, 1, 1, 3, 4, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 2, 1, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 2, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 5, 2, 1, 1, 1, 1, 5, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1274, 12, [([1, 1, 2, 3, 1, 2, 1, 1, 1, 3, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 2, 3, 3, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 5, 1, 1, 2, 5, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1562, 16, [([1, 1, 4, 1, 1, 2, 3, 1, 3, 1, 1, 4], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 2, 1, 3, 4, 1, 1, 1, 1, 3, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 4, 1, 1, 2, 1, 1, 1, 2, 2, 1, 1, 5], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 1, 1, 1, 5, 2, 1, 1, 3, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1570, 118, [([1, 1, 16, 3, 1, 22, 1, 1, 21, 3, 1, 17], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 18, 1, 1, 20, 1, 3, 23, 1, 1, 15, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 16, 1, 1, 1, 2, 21, 1, 1, 21, 1, 1, 1, 2, 17], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 15, 1, 5, 21, 1, 1, 20, 1, 5, 15, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (1967, 33, [([1, 1, 6, 1, 1, 7, 1, 1, 6, 1, 1, 7], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 6, 1, 1, 5, 1, 3, 6, 1, 1, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 7, 1, 1, 6, 1, 1, 7, 1, 1, 7], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 5, 1, 3, 6, 1, 1, 5, 1, 3, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (2070, 198, [([1, 1, 10, 1, 1, 9, 1, 1, 39, 1, 3, 1, 2, 1, 2, 2, 2, 40, 1, 1, 9, 1, 1, 10], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 8, 1, 3, 7, 1, 3, 38, 1, 3, 1, 2, 1, 2, 1, 4, 38, 1, 3, 7, 1, 3, 8, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 10, 1, 1, 9, 1, 1, 40, 2, 1, 2, 1, 2, 1, 3, 1, 40, 1, 1, 9, 1, 1, 11], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 10, 1, 1, 9, 1, 1, 42, 2, 1, 2, 1, 2, 1, 1, 1, 40, 1, 1, 9, 1, 1, 9, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (2329, 111, [([1, 1, 17, 1, 1, 18, 1, 1, 17, 1, 1, 18], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 17, 1, 1, 16, 1, 3, 17, 1, 1, 16, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 18, 1, 1, 17, 1, 1, 18, 1, 1, 18], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 16, 1, 3, 17, 1, 1, 16, 1, 3, 16, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (3355, 197, [([1, 1, 7, 1, 1, 4, 1, 1, 44, 1, 1, 6, 1, 1, 7, 1, 1, 44, 1, 1, 4, 1, 1, 7], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 5, 1, 3, 2, 1, 3, 42, 1, 3, 6, 1, 1, 5, 1, 3, 42, 1, 3, 2, 1, 3, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 7, 1, 1, 4, 1, 1, 44, 1, 1, 7, 1, 1, 6, 1, 1, 44, 1, 1, 4, 1, 1, 8], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 7, 1, 1, 4, 1, 1, 44, 1, 1, 5, 1, 3, 6, 1, 1, 44, 1, 1, 4, 1, 1, 6, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (3871, 37, [([1, 1, 4, 1, 1, 11, 1, 1, 11, 1, 1, 5], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 1, 11, 1, 1, 11, 1, 1, 3, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 5, 1, 1, 11, 1, 1, 11, 1, 1, 5], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 3, 1, 3, 9, 1, 3, 9, 1, 3, 3, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (4099, 7, [([1, 1, 4, 7, 1, 3], [0, 0, 1, 0, 0, 1]), ([2, 2, 2, 4, 1, 3, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 2, 1, 3, 3, 4, 3], [0, 0, 1, 0, 0, 0, 0, 1]), ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (4114, 202, [([1, 1, 17, 1, 1, 6, 1, 1, 6, 1, 4, 1, 7, 1, 4, 1, 8, 1, 1, 4, 1, 1, 4, 1, 1, 9, 4, 9, 4, 7, 1, 1, 5, 1, 1, 18], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 17, 1, 1, 4, 1, 3, 5, 1, 1, 1, 1, 3, 6, 1, 1, 1, 1, 3, 6, 1, 3, 2, 1, 3, 2, 1, 3, 7, 2, 2, 2, 7, 2, 2, 2, 5, 1, 3, 5, 1, 1, 16, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 18, 1, 1, 5, 1, 1, 9, 4, 9, 4, 7, 1, 1, 4, 1, 1, 4, 1, 1, 7, 1, 4, 1, 7, 1, 4, 1, 7, 1, 1, 6, 1, 1, 18], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 16, 1, 3, 5, 1, 1, 7, 2, 2, 2, 7, 2, 2, 2, 7, 1, 1, 4, 1, 1, 4, 1, 1, 6, 1, 1, 1, 1, 3, 6, 1, 1, 1, 1, 3, 7, 1, 1, 4, 1, 3, 16, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (4120, 26, [([1, 1, 3, 1, 1, 8, 1, 1, 8, 1, 1, 4], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 3, 1, 1, 8, 1, 1, 8, 1, 1, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 4, 1, 1, 8, 1, 1, 8, 1, 1, 4], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 2, 1, 3, 6, 1, 3, 6, 1, 3, 2, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (4126, 66, [([1, 1, 11, 1, 1, 1, 1, 4, 1, 7, 1, 1, 8, 4, 1, 1, 1, 12], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 11, 1, 2, 1, 1, 1, 3, 5, 1, 3, 6, 2, 2, 2, 1, 1, 1, 10, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 12, 1, 1, 3, 4, 6, 1, 1, 6, 1, 4, 1, 2, 1, 1, 12], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 10, 1, 3, 1, 2, 2, 2, 6, 1, 1, 5, 1, 1, 1, 1, 4, 3, 10, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])]),
    (4152, 14, [([1, 1, 2, 3, 1, 2, 3, 1, 2, 3, 1, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 1, 4, 1, 1, 4, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 3], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 1, 1, 6, 6, 5, 1, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0])]),
    (4182, 19, [([2, 5, 1, 3, 3, 1, 2, 3, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 7, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 8], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 7, 1, 2, 5, 1, 1, 1, 6, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 8, 1, 1, 1, 3, 1, 2, 1, 1, 8], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])]),
    (4189, 67, [([1, 1, 6, 1, 1, 5, 1, 1, 4, 1, 1, 6, 1, 1, 5, 1, 1, 5, 1, 1, 5, 1, 1, 6], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 4, 1, 3, 3, 1, 3, 4, 1, 1, 4, 1, 3, 5, 1, 1, 3, 1, 3, 3, 1, 3, 4, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]), ([1, 1, 6, 1, 1, 5, 1, 1, 5, 1, 1, 5, 1, 1, 6, 1, 1, 4, 1, 1, 5, 1, 1, 7], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]), ([2, 6, 1, 1, 5, 1, 1, 3, 1, 3, 5, 1, 1, 4, 1, 3, 4, 1, 1, 5, 1, 1, 5, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])])]
    (by decide +kernel)
    (rv_table_regime _ (by decide +kernel))
    _ (by decide +kernel)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092210.main := by
  intro h1 h2 s hs t ht hst i j
  have hc : ∀ s ∈ terms, s ∈ ([271, 1422] : List ℕ) ∨ s ∈ ([3106, 4136] : List ℕ) ∨
      s ∈ ([1, 16, 64, 74, 98, 107, 259, 266, 275, 298, 398, 442, 454, 522, 794, 911, 1027, 1046, 1057, 1066, 1070, 1073, 1076, 1081, 1082, 1085, 1115, 1274, 1562, 1570, 1967, 2070, 2329, 3355, 3871, 4099, 4114, 4120, 4126, 4152, 4182, 4189] : List ℕ) := by decide +kernel
  rcases hc s hs with h | h | h
  · exact h1 s h t ht hst i j
  · exact h2 s h t ht hst i j
  rcases hc t ht with h' | h' | h'
  · exact fun e => h1 t h' s hs (Ne.symm hst) j i e.symm
  · exact fun e => h2 t h' s hs (Ne.symm hst) j i e.symm
  · exact regular_pairs s h t h' hst i j

end OMA.R_oeis_a092210_R1
