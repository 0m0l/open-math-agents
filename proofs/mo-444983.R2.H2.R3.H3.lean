import OMAReductions.R_mo_444983_R2_H2_R3

-- Step mo-444983.R2.H2.R3.H3: hypothesis H3 of reduction mo-444983.R2.H2.R3
-- Credit: @Zac0dev

namespace OMA.Proof_mo_444983_R2_H2_R3_H3

private def rows (s : List ℕ) : List ℕ :=
  (s.zipIdx.filter (fun z => z.1 == 0)).map fun z => (s.drop z.2).count 1

private def contOff (n : ℕ) (l : List ℕ) : ℤ :=
  ((l.zipIdx n).map fun (a, i) => (a : ℤ) * (a - 1 - 2 * (i : ℤ))).sum

private def expand (par : ℕ) (B : List ℕ) : List ℕ :=
  (B.zipIdx par).flatMap fun (v, j) => List.replicate v (j % 2)

private lemma rows_nil : rows [] = [] := rfl

private lemma zipIdx_succ (s : List ℕ) (n : ℕ) :
    s.zipIdx (n + 1) = (s.zipIdx n).map (fun z => (z.1, z.2 + 1)) := by
  induction s generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp [List.zipIdx_cons, ih (n + 1)]

private lemma rows_cons_zero (s : List ℕ) : rows (0 :: s) = s.count 1 :: rows s := by
  unfold rows
  simp only [List.zipIdx_cons, List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons,
    List.drop_zero]
  congr 1
  rw [zipIdx_succ, List.filter_map]
  simp only [List.map_map, Function.comp_def, List.drop_succ_cons]

private lemma rows_cons_ne {x : ℕ} (hx : x ≠ 0) (s : List ℕ) : rows (x :: s) = rows s := by
  unfold rows
  have hbeq : (x == 0) = false := beq_false_of_ne hx
  simp only [List.zipIdx_cons, List.filter_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
  rw [zipIdx_succ, List.filter_map]
  simp only [List.map_map, Function.comp_def, List.drop_succ_cons]

private lemma rows_length (s : List ℕ) : (rows s).length = s.count 0 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      rw [rows_cons_zero, List.length_cons, ih, List.count_cons_self]
    · simp [rows_cons_ne hx, ih, List.count_cons, beq_false_of_ne hx]

private lemma rows_append (s t : List ℕ) :
    rows (s ++ t) = (rows s).map (· + t.count 1) ++ rows t := by
  induction s with
  | nil => simp [rows_nil]
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx
      simp [rows_cons_zero, ih, List.count_append]
    · simp [rows_cons_ne hx, ih]

private lemma sum_map_add (l : List ℕ) (k : ℕ) :
    ((l.map (· + k)).sum : ℤ) = (l.sum : ℤ) + (l.length : ℤ) * (k : ℤ) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma contOff_nil (n : ℕ) : contOff n [] = 0 := rfl

private lemma contOff_cons (n a : ℕ) (l : List ℕ) :
    contOff n (a :: l) = (a : ℤ) * (a - 1 - 2 * (n : ℤ)) + contOff (n + 1) l := by
  simp [contOff, List.zipIdx_cons]

private lemma contOff_append (n : ℕ) (l₁ l₂ : List ℕ) :
    contOff n (l₁ ++ l₂) = contOff n l₁ + contOff (n + l₁.length) l₂ := by
  induction l₁ generalizing n with
  | nil => simp [contOff_nil]
  | cons a xs ih =>
    simp only [List.cons_append, contOff_cons, List.length_cons]
    rw [ih (n + 1)]
    have hidx : n + 1 + xs.length = n + (xs.length + 1) := by omega
    rw [hidx]
    ring

private lemma contOff_shift (n : ℕ) (l : List ℕ) :
    contOff n l = contOff 0 l - 2 * (n : ℤ) * (l.sum : ℤ) := by
  induction l generalizing n with
  | nil => simp [contOff_nil]
  | cons a xs ih =>
    simp only [contOff_cons, List.sum_cons, Nat.cast_add]
    rw [ih (n + 1), ih 1]
    push_cast
    ring

private lemma contOff_map_add (n k : ℕ) (l : List ℕ) :
    contOff n (l.map (· + k)) =
      contOff n l + 2 * (k : ℤ) * (l.sum : ℤ) +
        (k : ℤ) * (l.length : ℤ) * ((k : ℤ) - 2 * (n : ℤ) - (l.length : ℤ)) := by
  induction l generalizing n with
  | nil => simp [contOff_nil]
  | cons a xs ih =>
    simp only [List.map_cons, contOff_cons, List.sum_cons, List.length_cons]
    rw [ih (n + 1)]
    push_cast
    ring

private structure Stats where
  z0 : ℚ
  o1 : ℚ
  area2 : ℚ
  cont2 : ℚ

private def HasStats (s : List ℕ) (st : Stats) : Prop :=
  (s.count 0 : ℚ) = st.z0 ∧
  (s.count 1 : ℚ) = st.o1 ∧
  2 * ((rows s).sum : ℚ) = st.area2 ∧
  2 * (contOff 0 (rows s) : ℚ) = st.cont2

private def combineStats (A B : Stats) : Stats :=
  { z0 := A.z0 + B.z0
    o1 := A.o1 + B.o1
    area2 := A.area2 + 2 * A.z0 * B.o1 + B.area2
    cont2 := A.cont2 + B.cont2 + 2 * B.o1 * A.area2 - 2 * A.z0 * B.area2 +
      2 * B.o1 * A.z0 * (B.o1 - A.z0) }

private lemma hasStats_append {s t : List ℕ} {A B : Stats}
    (hs : HasStats s A) (ht : HasStats t B) :
    HasStats (s ++ t) (combineStats A B) := by
  rcases hs with ⟨hz1, ho1, ha1, hc1⟩
  rcases ht with ⟨hz2, ho2, ha2, hc2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [combineStats, List.count_append, Nat.cast_add, hz1, hz2]
  · simp only [combineStats, List.count_append, Nat.cast_add, ho1, ho2]
  · have hsum_z : ((rows (s ++ t)).sum : ℤ) =
        ((rows s).sum : ℤ) + (s.count 0 : ℤ) * (t.count 1 : ℤ) + ((rows t).sum : ℤ) := by
      rw [rows_append, List.sum_append, Nat.cast_add, sum_map_add, rows_length]
    have hsum := congrArg (Int.cast (R := ℚ)) hsum_z
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hsum
    simp only [combineStats]
    rw [hsum, hz1, ho2]
    linarith [ha1, ha2]
  · have hcont_z : contOff 0 (rows (s ++ t)) =
        contOff 0 (rows s) + contOff 0 (rows t) +
        2 * (t.count 1 : ℤ) * ((rows s).sum : ℤ) -
        2 * (s.count 0 : ℤ) * ((rows t).sum : ℤ) +
        (t.count 1 : ℤ) * (s.count 0 : ℤ) * ((t.count 1 : ℤ) - (s.count 0 : ℤ)) := by
      rw [rows_append, contOff_append, Nat.zero_add, List.length_map, rows_length,
        contOff_map_add, rows_length, contOff_shift (s.count 0) (rows t)]
      ring
    have hcont := congrArg (Int.cast (R := ℚ)) hcont_z
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hcont
    simp only [combineStats]
    rw [hcont, hz1, ho2]
    nlinarith [ha1, ha2, hc1, hc2]

private lemma hasStats_replicate_zero (n : ℕ) :
    HasStats (List.replicate n 0) ⟨n, 0, 0, 0⟩ := by
  induction n with
  | zero =>
    refine ⟨by simp, by simp, by simp [rows_nil], by simp [rows_nil, contOff_nil]⟩
  | succ k ih =>
    rcases ih with ⟨hz, ho, ha, hc⟩
    dsimp only at hz ho ha hc
    rw [List.replicate_succ]
    have h0 : (List.replicate k 0).count 1 = 0 := by rw [List.count_replicate]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [List.count_cons_self]
    · simp [ho]
    · rw [rows_cons_zero, List.sum_cons, h0, Nat.cast_add]
      simpa using ha
    · have hcz : contOff 0 (rows (0 :: List.replicate k 0)) =
          contOff 0 (rows (List.replicate k 0)) - 2 * ((rows (List.replicate k 0)).sum : ℤ) := by
        rw [rows_cons_zero, contOff_cons, contOff_shift, h0]
        ring
      have hcq := congrArg (Int.cast (R := ℚ)) hcz
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hcq
      rw [hcq]
      linarith [ha, hc]

private lemma hasStats_replicate_one (n : ℕ) :
    HasStats (List.replicate n 1) ⟨0, n, 0, 0⟩ := by
  induction n with
  | zero =>
    refine ⟨by simp, by simp, by simp [rows_nil], by simp [rows_nil, contOff_nil]⟩
  | succ k ih =>
    rcases ih with ⟨hz, ho, ha, hc⟩
    rw [List.replicate_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hz]
    · simp [List.count_cons_self]
    · rw [rows_cons_ne (by decide : 1 ≠ 0)]
      exact ha
    · rw [rows_cons_ne (by decide : 1 ≠ 0)]
      exact hc

private lemma expand_append (par : ℕ) (B₁ B₂ : List ℕ) :
    expand par (B₁ ++ B₂) = expand par B₁ ++ expand (par + B₁.length) B₂ := by
  simp [expand, List.zipIdx_append, List.flatMap_append]

private lemma expand_singleton (par v : ℕ) :
    expand par [v] = List.replicate v (par % 2) := by
  simp [expand]

private lemma hasStats_expand_singleton_even {par v : ℕ} (hpar : par % 2 = 0) :
    HasStats (expand par [v]) ⟨v, 0, 0, 0⟩ := by
  rw [expand_singleton, hpar]
  exact hasStats_replicate_zero v

private lemma hasStats_expand_singleton_odd {par v : ℕ} (hpar : par % 2 = 1) :
    HasStats (expand par [v]) ⟨0, v, 0, 0⟩ := by
  rw [expand_singleton, hpar]
  exact hasStats_replicate_one v

private lemma hasStats_pair_01 : HasStats [0, 1] ⟨1, 1, 2, 0⟩ := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [rows_cons_zero, rows_cons_ne (by decide : 1 ≠ 0), rows_nil]
  · simp [rows_cons_zero, rows_cons_ne (by decide : 1 ≠ 0), rows_nil, contOff_cons, contOff_nil]

private lemma hasStats_pair_10 : HasStats [1, 0] ⟨1, 1, 0, 0⟩ := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [rows_cons_zero, rows_cons_ne (by decide : 1 ≠ 0), rows_nil]
  · simp [rows_cons_zero, rows_cons_ne (by decide : 1 ≠ 0), rows_nil, contOff_cons, contOff_nil]

private lemma hasStats_expand_rep_even_0 (par m : ℕ) (hpar : par % 2 = 0) :
    HasStats (expand par (List.replicate (2 * m) 1)) ⟨m, m, (m : ℚ) * (m + 1), 0⟩ := by
  induction m generalizing par with
  | zero =>
    refine ⟨by simp [expand], by simp [expand], by simp [expand, rows_nil],
      by simp [expand, rows_nil, contOff_nil]⟩
  | succ k ih =>
    have hrep : List.replicate (2 * (k + 1)) 1 = [1, 1] ++ List.replicate (2 * k) 1 := by
      have : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [this, List.replicate_add]; rfl
    rw [hrep, expand_append]
    have hhead : expand par [1, 1] = [0, 1] := by
      have h1 : (par + 1) % 2 = 1 := by omega
      simp [expand, List.zipIdx_cons, hpar, h1]
    rw [hhead]
    have hcomb := hasStats_append hasStats_pair_01 (ih (par + 2) (by omega))
    have hlen : ([1, 1] : List ℕ).length = 2 := rfl
    rw [hlen]
    convert hcomb using 1
    simp only [combineStats, Stats.mk.injEq]; push_cast
    exact ⟨by ring, by ring, by ring, by ring⟩

private lemma hasStats_expand_rep_even_1 (par m : ℕ) (hpar : par % 2 = 1) :
    HasStats (expand par (List.replicate (2 * m) 1)) ⟨m, m, (m : ℚ) * (m - 1), 0⟩ := by
  induction m generalizing par with
  | zero =>
    refine ⟨by simp [expand], by simp [expand], by simp [expand, rows_nil],
      by simp [expand, rows_nil, contOff_nil]⟩
  | succ k ih =>
    have hrep : List.replicate (2 * (k + 1)) 1 = [1, 1] ++ List.replicate (2 * k) 1 := by
      have : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [this, List.replicate_add]; rfl
    rw [hrep, expand_append]
    have hhead : expand par [1, 1] = [1, 0] := by
      have h1 : (par + 1) % 2 = 0 := by omega
      simp [expand, List.zipIdx_cons, hpar, h1]
    rw [hhead]
    have hcomb := hasStats_append hasStats_pair_10 (ih (par + 2) (by omega))
    have hlen : ([1, 1] : List ℕ).length = 2 := rfl
    rw [hlen]
    convert hcomb using 1
    simp only [combineStats, Stats.mk.injEq]; push_cast
    exact ⟨by ring, by ring, by ring, by ring⟩

private lemma hasStats_expand_rep_odd_0 (par m : ℕ) (hpar : par % 2 = 0) :
    HasStats (expand par (List.replicate (2 * m + 1) 1)) ⟨m + 1, m, (m : ℚ) ^ 2 + m, 0⟩ := by
  have hrep : List.replicate (2 * m + 1) 1 = [1] ++ List.replicate (2 * m) 1 := by
    have : 2 * m + 1 = 1 + 2 * m := by omega
    rw [this, List.replicate_add]; rfl
  rw [hrep, expand_append]
  have hlen : ([1] : List ℕ).length = 1 := rfl
  rw [hlen]
  have hcomb := hasStats_append (hasStats_expand_singleton_even (par := par) (v := 1) hpar)
    (hasStats_expand_rep_even_1 (par + 1) m (by omega))
  convert hcomb using 1
  simp only [combineStats, Stats.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma hasStats_expand_rep_odd_1 (par m : ℕ) (hpar : par % 2 = 1) :
    HasStats (expand par (List.replicate (2 * m + 1) 1)) ⟨m, m + 1, (m : ℚ) ^ 2 + m, 0⟩ := by
  have hrep : List.replicate (2 * m + 1) 1 = [1] ++ List.replicate (2 * m) 1 := by
    have : 2 * m + 1 = 1 + 2 * m := by omega
    rw [this, List.replicate_add]; rfl
  rw [hrep, expand_append]
  have hlen : ([1] : List ℕ).length = 1 := rfl
  rw [hlen]
  have hcomb := hasStats_append (hasStats_expand_singleton_odd (par := par) (v := 1) hpar)
    (hasStats_expand_rep_even_0 (par + 1) m (by omega))
  convert hcomb using 1
  simp only [combineStats, Stats.mk.injEq]; push_cast
  exact ⟨by ring, by ring, by ring, by ring⟩

private def blockList (w0 w1 w2 w3 x0 x1 x2 : ℕ) : List ℕ :=
  List.replicate w0 1 ++ [x0] ++ List.replicate w1 1 ++
    [x1] ++ List.replicate w2 1 ++ [x2] ++ List.replicate w3 1

private lemma expand_blockList_split (w0 w1 w2 w3 x0 x1 x2 : ℕ) :
    expand 0 (blockList w0 w1 w2 w3 x0 x1 x2) =
      ((expand 0 (List.replicate w0 1) ++ expand w0 [x0]) ++
        expand (w0 + 1) (List.replicate w1 1)) ++
      (((expand (w0 + 1 + w1) [x1] ++ expand (w0 + 1 + w1 + 1) (List.replicate w2 1)) ++
        expand (w0 + 1 + w1 + 1 + w2) [x2]) ++
        expand (w0 + 1 + w1 + 1 + w2 + 1) (List.replicate w3 1)) := by
  unfold blockList
  simp only [expand_append, List.length_replicate, List.length_singleton,
    Nat.zero_add, List.append_assoc]

-- Flat half-stats definitions to avoid exponential blowup in `ring`
private def oeeeL (m0 m1 x0 : ℚ) : Stats :=
  ⟨m0 + m1 + 1, m0 + m1 + x0,
   2*m0*m1 + 2*m0*x0 + m0^2 + m1^2 + m0 + 3*m1 + 2*x0,
   4*m0*m1*x0 + 2*m0*x0^2 - 4*m0*m1 - 2*m0*x0 + 4*m1*x0 + 2*x0^2 - 4*m1 - 2*x0⟩

private def oeeeR (m2 m3 x1 x2 : ℚ) : Stats :=
  ⟨m2 + m3 + x1, m2 + m3 + x2,
   2*m2*m3 + 2*m2*x1 + 2*m2*x2 + m2^2 + 2*m3*x1 + m3^2 + 2*x1*x2 - m2 + m3,
   4*m2*m3*x2 - 2*m2*x1^2 + 2*m2*x2^2 + 4*m3*x1*x2 - 2*m3*x1^2 + 2*x1*x2^2 -
     2*x1^2*x2 - 4*m2*m3 + 2*m2*x1 - 2*m2*x2 - 2*m3*x1⟩

private def eeoeL (m0 m1 x0 : ℚ) : Stats :=
  ⟨m0 + m1 + x0, m0 + m1,
   2*m0*m1 + m0^2 + 2*m1*x0 + m1^2 + m0 - m1,
   -4*m0*m1*x0 - 2*m1*x0^2 + 4*m0*m1 + 2*m1*x0⟩

private def eeoeR (m2 m3 x1 x2 : ℚ) : Stats :=
  ⟨m2 + m3 + 1, m2 + m3 + x1 + x2,
   2*m2*m3 + 2*m2*x2 + m2^2 + m3^2 + m2 + 3*m3 + 2*x2,
   4*m2*m3*x2 + 2*m2*x2^2 - 4*m2*m3 - 2*m2*x2 + 4*m3*x2 + 2*x2^2 - 4*m3 - 2*x2⟩

private def eoooL (m0 m1 x0 : ℚ) : Stats :=
  ⟨m0 + m1 + x0, m0 + m1 + 1,
   2*m0*m1 + m0^2 + 2*m1*x0 + m1^2 + 3*m0 + m1 + 2*x0,
   -4*m0*m1*x0 - 2*m1*x0^2 + 4*m0*m1 - 4*m0*x0 + 2*m1*x0 - 2*x0^2 + 4*m0 + 2*x0⟩

private def eoooR (m2 m3 x1 x2 : ℚ) : Stats :=
  ⟨m2 + m3 + x1 + x2, m2 + m3 + 2,
   2*m2*m3 + 2*m2*x1 + m2^2 + 2*m3*x1 + 2*m3*x2 + m3^2 + 3*m2 + m3 + 4*x1 + 2*x2,
   -4*m2*m3*x2 - 2*m2*x1^2 - 4*m3*x1*x2 - 2*m3*x1^2 - 2*m3*x2^2 + 4*m2*m3 + 2*m2*x1 -
     4*m2*x2 + 6*m3*x1 + 2*m3*x2 - 4*x1*x2 - 4*x1^2 - 2*x2^2 + 4*m2 + 8*x1 + 2*x2⟩

private def ooeoL (m0 m1 x0 : ℚ) : Stats :=
  ⟨m0 + m1 + 2, m0 + m1 + x0,
   2*m0*m1 + 2*m0*x0 + m0^2 + m1^2 + m0 + 3*m1 + 2*x0,
   4*m0*m1*x0 + 2*m0*x0^2 - 4*m0*m1 - 2*m0*x0 + 4*m1*x0 + 2*x0^2 - 4*m1 - 2*x0⟩

private def ooeoR (m2 m3 x1 x2 : ℚ) : Stats :=
  ⟨m2 + m3 + x2, m2 + m3 + x1 + 1,
   2*m2*m3 + m2^2 + 2*m3*x2 + m3^2 + 3*m2 + m3 + 2*x2,
   -4*m2*m3*x2 - 2*m3*x2^2 + 4*m2*m3 - 4*m2*x2 + 2*m3*x2 - 2*x2^2 + 4*m2 + 2*x2⟩

private lemma stats_oeee (m0 m1 m2 m3 x0 x1 x2 : ℕ) :
    HasStats (expand 0 (blockList (2 * m0 + 1) (2 * m1) (2 * m2) (2 * m3) x0 x1 x2))
      (combineStats (oeeeL m0 m1 x0) (oeeeR m2 m3 x1 x2)) := by
  rw [expand_blockList_split]
  have hL : HasStats ((expand 0 (List.replicate (2 * m0 + 1) 1) ++ expand (2 * m0 + 1) [x0]) ++
      expand (2 * m0 + 1 + 1) (List.replicate (2 * m1) 1)) (oeeeL m0 m1 x0) := by
    have h := hasStats_append
      (hasStats_append (hasStats_expand_rep_odd_0 0 m0 (by omega))
        (hasStats_expand_singleton_odd (par := 2 * m0 + 1) (v := x0) (by omega)))
      (hasStats_expand_rep_even_0 (2 * m0 + 1 + 1) m1 (by omega))
    convert h using 1
    simp only [oeeeL, combineStats, Stats.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hR : HasStats (((expand (2 * m0 + 1 + 1 + 2 * m1) [x1] ++
      expand (2 * m0 + 1 + 1 + 2 * m1 + 1) (List.replicate (2 * m2) 1)) ++
      expand (2 * m0 + 1 + 1 + 2 * m1 + 1 + 2 * m2) [x2]) ++
      expand (2 * m0 + 1 + 1 + 2 * m1 + 1 + 2 * m2 + 1) (List.replicate (2 * m3) 1))
      (oeeeR m2 m3 x1 x2) := by
    have h := hasStats_append
      (hasStats_append
        (hasStats_append (hasStats_expand_singleton_even (par := 2 * m0 + 1 + 1 + 2 * m1) (v := x1) (by omega))
          (hasStats_expand_rep_even_1 (2 * m0 + 1 + 1 + 2 * m1 + 1) m2 (by omega)))
        (hasStats_expand_singleton_odd (par := 2 * m0 + 1 + 1 + 2 * m1 + 1 + 2 * m2) (v := x2) (by omega)))
      (hasStats_expand_rep_even_0 (2 * m0 + 1 + 1 + 2 * m1 + 1 + 2 * m2 + 1) m3 (by omega))
    convert h using 1
    simp only [oeeeR, combineStats, Stats.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  exact hasStats_append hL hR

private lemma stats_eeoe (m0 m1 m2 m3 x0 x1 x2 : ℕ) :
    HasStats (expand 0 (blockList (2 * m0) (2 * m1) (2 * m2 + 1) (2 * m3) x0 x1 x2))
      (combineStats (eeoeL m0 m1 x0) (eeoeR m2 m3 x1 x2)) := by
  rw [expand_blockList_split]
  have hL : HasStats ((expand 0 (List.replicate (2 * m0) 1) ++ expand (2 * m0) [x0]) ++
      expand (2 * m0 + 1) (List.replicate (2 * m1) 1)) (eeoeL m0 m1 x0) := by
    have h := hasStats_append
      (hasStats_append (hasStats_expand_rep_even_0 0 m0 (by omega))
        (hasStats_expand_singleton_even (par := 2 * m0) (v := x0) (by omega)))
      (hasStats_expand_rep_even_1 (2 * m0 + 1) m1 (by omega))
    convert h using 1
    simp only [eeoeL, combineStats, Stats.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hR : HasStats (((expand (2 * m0 + 1 + 2 * m1) [x1] ++
      expand (2 * m0 + 1 + 2 * m1 + 1) (List.replicate (2 * m2 + 1) 1)) ++
      expand (2 * m0 + 1 + 2 * m1 + 1 + (2 * m2 + 1)) [x2]) ++
      expand (2 * m0 + 1 + 2 * m1 + 1 + (2 * m2 + 1) + 1) (List.replicate (2 * m3) 1))
      (eeoeR m2 m3 x1 x2) := by
    have h := hasStats_append
      (hasStats_append
        (hasStats_append (hasStats_expand_singleton_odd (par := 2 * m0 + 1 + 2 * m1) (v := x1) (by omega))
          (hasStats_expand_rep_odd_0 (2 * m0 + 1 + 2 * m1 + 1) m2 (by omega)))
        (hasStats_expand_singleton_odd (par := 2 * m0 + 1 + 2 * m1 + 1 + (2 * m2 + 1)) (v := x2) (by omega)))
      (hasStats_expand_rep_even_0 (2 * m0 + 1 + 2 * m1 + 1 + (2 * m2 + 1) + 1) m3 (by omega))
    convert h using 1
    simp only [eeoeR, combineStats, Stats.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  exact hasStats_append hL hR

private lemma stats_eooo (m0 m1 m2 m3 x0 x1 x2 : ℕ) :
    HasStats (expand 0 (blockList (2 * m0) (2 * m1 + 1) (2 * m2 + 1) (2 * m3 + 1) x0 x1 x2))
      (combineStats (eoooL m0 m1 x0) (eoooR m2 m3 x1 x2)) := by
  rw [expand_blockList_split]
  have hL : HasStats ((expand 0 (List.replicate (2 * m0) 1) ++ expand (2 * m0) [x0]) ++
      expand (2 * m0 + 1) (List.replicate (2 * m1 + 1) 1)) (eoooL m0 m1 x0) := by
    have h := hasStats_append
      (hasStats_append (hasStats_expand_rep_even_0 0 m0 (by omega))
        (hasStats_expand_singleton_even (par := 2 * m0) (v := x0) (by omega)))
      (hasStats_expand_rep_odd_1 (2 * m0 + 1) m1 (by omega))
    convert h using 1
    simp only [eoooL, combineStats, Stats.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hR : HasStats (((expand (2 * m0 + 1 + (2 * m1 + 1)) [x1] ++
      expand (2 * m0 + 1 + (2 * m1 + 1) + 1) (List.replicate (2 * m2 + 1) 1)) ++
      expand (2 * m0 + 1 + (2 * m1 + 1) + 1 + (2 * m2 + 1)) [x2]) ++
      expand (2 * m0 + 1 + (2 * m1 + 1) + 1 + (2 * m2 + 1) + 1) (List.replicate (2 * m3 + 1) 1))
      (eoooR m2 m3 x1 x2) := by
    have h := hasStats_append
      (hasStats_append
        (hasStats_append (hasStats_expand_singleton_even (par := 2 * m0 + 1 + (2 * m1 + 1)) (v := x1) (by omega))
          (hasStats_expand_rep_odd_1 (2 * m0 + 1 + (2 * m1 + 1) + 1) m2 (by omega)))
        (hasStats_expand_singleton_even (par := 2 * m0 + 1 + (2 * m1 + 1) + 1 + (2 * m2 + 1)) (v := x2) (by omega)))
      (hasStats_expand_rep_odd_1 (2 * m0 + 1 + (2 * m1 + 1) + 1 + (2 * m2 + 1) + 1) m3 (by omega))
    convert h using 1
    simp only [eoooR, combineStats, Stats.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  exact hasStats_append hL hR

private lemma stats_ooeo (m0 m1 m2 m3 x0 x1 x2 : ℕ) :
    HasStats (expand 0 (blockList (2 * m0 + 1) (2 * m1 + 1) (2 * m2) (2 * m3 + 1) x0 x1 x2))
      (combineStats (ooeoL m0 m1 x0) (ooeoR m2 m3 x1 x2)) := by
  rw [expand_blockList_split]
  have hL : HasStats ((expand 0 (List.replicate (2 * m0 + 1) 1) ++ expand (2 * m0 + 1) [x0]) ++
      expand (2 * m0 + 1 + 1) (List.replicate (2 * m1 + 1) 1)) (ooeoL m0 m1 x0) := by
    have h := hasStats_append
      (hasStats_append (hasStats_expand_rep_odd_0 0 m0 (by omega))
        (hasStats_expand_singleton_odd (par := 2 * m0 + 1) (v := x0) (by omega)))
      (hasStats_expand_rep_odd_0 (2 * m0 + 1 + 1) m1 (by omega))
    convert h using 1
    simp only [ooeoL, combineStats, Stats.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hR : HasStats (((expand (2 * m0 + 1 + 1 + (2 * m1 + 1)) [x1] ++
      expand (2 * m0 + 1 + 1 + (2 * m1 + 1) + 1) (List.replicate (2 * m2) 1)) ++
      expand (2 * m0 + 1 + 1 + (2 * m1 + 1) + 1 + 2 * m2) [x2]) ++
      expand (2 * m0 + 1 + 1 + (2 * m1 + 1) + 1 + 2 * m2 + 1) (List.replicate (2 * m3 + 1) 1))
      (ooeoR m2 m3 x1 x2) := by
    have h := hasStats_append
      (hasStats_append
        (hasStats_append (hasStats_expand_singleton_odd (par := 2 * m0 + 1 + 1 + (2 * m1 + 1)) (v := x1) (by omega))
          (hasStats_expand_rep_even_0 (2 * m0 + 1 + 1 + (2 * m1 + 1) + 1) m2 (by omega)))
        (hasStats_expand_singleton_even (par := 2 * m0 + 1 + 1 + (2 * m1 + 1) + 1 + 2 * m2) (v := x2) (by omega)))
      (hasStats_expand_rep_odd_1 (2 * m0 + 1 + 1 + (2 * m1 + 1) + 1 + 2 * m2 + 1) m3 (by omega))
    convert h using 1
    simp only [ooeoR, combineStats, Stats.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  exact hasStats_append hL hR

private lemma contra_of_abs_eq_sub_neg_add_pos {x y : ℚ}
    (h : |x| = |y|) (h1 : x - y < 0) (h2 : 0 < x + y) : False := by
  rcases abs_eq_abs.mp h with rfl | hneg <;> linarith

private lemma contra_of_abs_eq_sub_neg_add_neg {x y : ℚ}
    (h : |x| = |y|) (h1 : x - y < 0) (h2 : x + y < 0) : False := by
  rcases abs_eq_abs.mp h with rfl | hneg <;> linarith

-- Standalone algebraic sign lemmas for each of the 8 cases

private lemma case_0_1_ac (D R H U : ℚ) (hD0 : 0 ≤ D) (hR0 : 0 ≤ R) (hH0 : 0 ≤ H) (hU0 : 0 ≤ U) :
    let p := D + R + 3
    let q := 2 * D + R + 4
    let ma := (H + R) / 2
    let mh := H / 2
    let mc := (H + R + 2 + U) / 2
    let cw := (combineStats (oeeeL ma mh p) (oeeeR mc mh p q)).cont2
    let cv := (combineStats (eeoeL mh mh p) (eeoeR ma mc q p)).cont2
    |cw| ≠ |cv| := by
  intro p q ma mh mc cw cv h
  have hsub : cw - cv < 0 := by
    have hid : -(cw - cv) =
        22*D*H*R + 5*D*H*U + 3*D*H^2 + 7*D*R*U + 23*D*R^2 + 9*D^2*H + 21*D^2*R +
        2*D^2*U + 8*D^3 + 4*H*R*U + 10*H*R^2 + 2*H^2*R + 4*R^2*U + 8*R^3 + 51*D*H +
        117*D*R + 16*D*U + 56*D^2 + 50*H*R + 9*H*U + 5*H^2 + 19*R*U + 61*R^2 +
        148*D + 60*H + 154*R + 22*U + 128 := by
      dsimp only [cw, cv, combineStats, oeeeL, oeeeR, eeoeL, eeoeR, p, q, ma, mh, mc]; ring
    have hpos : (0 : ℚ) <
        22*D*H*R + 5*D*H*U + 3*D*H^2 + 7*D*R*U + 23*D*R^2 + 9*D^2*H + 21*D^2*R +
        2*D^2*U + 8*D^3 + 4*H*R*U + 10*H*R^2 + 2*H^2*R + 4*R^2*U + 8*R^3 + 51*D*H +
        117*D*R + 16*D*U + 56*D^2 + 50*H*R + 9*H*U + 5*H^2 + 19*R*U + 61*R^2 +
        148*D + 60*H + 154*R + 22*U + 128 := by positivity
    linarith
  have hadd : 0 < cw + cv := by
    have hid : cw + cv =
        50*D*H*R + 7*D*H*U + 13*D*H^2 + 11*D*R*U + 43*D*R^2 + 31*D^2*H + 49*D^2*R +
        8*D^2*U + 16*D^3 + 4*H*R*U + 18*H*R^2 + 6*H^2*R + 4*R^2*U + 12*R^3 + 145*D*H +
        245*D*R + 34*D*U + 136*D^2 + 102*H*R + 11*H*U + 19*H^2 + 23*R*U + 101*R^2 +
        348*D + 148*H + 286*R + 34*U + 272 := by
      dsimp only [cw, cv, combineStats, oeeeL, oeeeR, eeoeL, eeoeR, p, q, ma, mh, mc]; ring
    have hpos : (0 : ℚ) <
        50*D*H*R + 7*D*H*U + 13*D*H^2 + 11*D*R*U + 43*D*R^2 + 31*D^2*H + 49*D^2*R +
        8*D^2*U + 16*D^3 + 4*H*R*U + 18*H*R^2 + 6*H^2*R + 4*R^2*U + 12*R^3 + 145*D*H +
        245*D*R + 34*D*U + 136*D^2 + 102*H*R + 11*H*U + 19*H^2 + 23*R*U + 101*R^2 +
        348*D + 148*H + 286*R + 34*U + 272 := by positivity
    linarith
  exact contra_of_abs_eq_sub_neg_add_pos h hsub hadd

private lemma case_0_1_ca (D R K U : ℚ) (hD0 : 0 ≤ D) (hR0 : 0 ≤ R) (hK0 : 0 ≤ K) (hU0 : 0 ≤ U) :
    let H := D + R + 2 + K
    let p := D + R + 3
    let q := 2 * D + R + 4
    let ma := (H + R + 1 + U) / 2
    let mh := H / 2
    let mc := (H + R + 1) / 2
    let cw := (combineStats (oeeeL ma mh p) (oeeeR mc mh p q)).cont2
    let cv := (combineStats (eeoeL mh mh p) (eeoeR ma mc q p)).cont2
    |cw| ≠ |cv| := by
  intro H p q ma mh mc cw cv h
  have hsub : cw - cv < 0 := by
    have hid : -(cw - cv) =
        32*D*K*R + D*K*U + 3*D*K^2 + 2*D*R*U + 62*D*R^2 + 15*D^2*K + 60*D^2*R +
        20*D^3 + 14*K*R^2 + 2*K^2*R + R^2*U + 20*R^3 + 69*D*K + 278*D*R + 3*D*U +
        135*D^2 + 64*K*R + K*U + 5*K^2 + 4*R*U + 137*R^2 + 310*D + 72*K + 310*R +
        4*U + 232 := by
      dsimp only [cw, cv, combineStats, oeeeL, oeeeR, eeoeL, eeoeR, p, q, ma, mh, mc, H]; ring
    have hpos : (0 : ℚ) <
        32*D*K*R + D*K*U + 3*D*K^2 + 2*D*R*U + 62*D*R^2 + 15*D^2*K + 60*D^2*R +
        20*D^3 + 14*K*R^2 + 2*K^2*R + R^2*U + 20*R^3 + 69*D*K + 278*D*R + 3*D*U +
        135*D^2 + 64*K*R + K*U + 5*K^2 + 4*R*U + 137*R^2 + 310*D + 72*K + 310*R +
        4*U + 232 := by positivity
    linarith
  have hadd : 0 < cw + cv := by
    have hid : cw + cv =
        88*D*K*R + 7*D*K*U + 13*D*K^2 + 24*D*R*U + 136*D*R^2 + 57*D^2*K + 162*D^2*R +
        16*D^2*U + 60*D^3 + 4*K*R*U + 30*K*R^2 + 6*K^2*R + 9*R^2*U + 36*R^3 + 235*D*K +
        708*D*R + 63*D*U + 415*D^2 + 164*K*R + 11*K*U + 19*K^2 + 46*R*U + 283*R^2 +
        918*D + 224*K + 742*R + 60*U + 648 := by
      dsimp only [cw, cv, combineStats, oeeeL, oeeeR, eeoeL, eeoeR, p, q, ma, mh, mc, H]; ring
    have hpos : (0 : ℚ) <
        88*D*K*R + 7*D*K*U + 13*D*K^2 + 24*D*R*U + 136*D*R^2 + 57*D^2*K + 162*D^2*R +
        16*D^2*U + 60*D^3 + 4*K*R*U + 30*K*R^2 + 6*K^2*R + 9*R^2*U + 36*R^3 + 235*D*K +
        708*D*R + 63*D*U + 415*D^2 + 164*K*R + 11*K*U + 19*K^2 + 46*R*U + 283*R^2 +
        918*D + 224*K + 742*R + 60*U + 648 := by positivity
    linarith
  exact contra_of_abs_eq_sub_neg_add_pos h hsub hadd

private lemma case_0_2_ac (D R H mc : ℚ) (hD0 : 0 ≤ D) (hR0 : 0 ≤ R) (hH0 : 0 ≤ H) :
    let p := D + R + 3
    let q := 2 * D + R + 4
    let ma := (H + R) / 2
    let mh := H / 2
    (combineStats (oeeeL ma mh p) (oeeeR mc mh p q)).area2 ≠
      (combineStats (eeoeL mc mh p) (eeoeR ma mh q p)).area2 := by
  intro p q ma mh h
  have hid : -((combineStats (oeeeL ma mh p) (oeeeR mc mh p q)).area2 -
      (combineStats (eeoeL mc mh p) (eeoeR ma mh q p)).area2) =
      D*H + 3*D*R + 2*D^2 + 2*H*R + 2*R^2 + 8*D + 3*H + 9*R + 10 := by
    dsimp only [combineStats, oeeeL, oeeeR, eeoeL, eeoeR, p, q, ma, mh]; ring
  have hpos : (0 : ℚ) <
      D*H + 3*D*R + 2*D^2 + 2*H*R + 2*R^2 + 8*D + 3*H + 9*R + 10 := by positivity
  linarith

private lemma case_0_2_ca (D R H U : ℚ) (hD0 : 0 ≤ D) (hR0 : 0 ≤ R) (hH0 : 0 ≤ H) (hU0 : 0 ≤ U) :
    let p := D + R + 3
    let q := 2 * D + R + 4
    let ma := (H + R + 1 + U) / 2
    let mh := H / 2
    let mc := (H + R + 1) / 2
    let aw := (combineStats (oeeeL ma mh p) (oeeeR mc mh p q)).area2
    let av := (combineStats (eeoeL mc mh p) (eeoeR ma mh q p)).area2
    let cw := (combineStats (oeeeL ma mh p) (oeeeR mc mh p q)).cont2
    let cv := (combineStats (eeoeL mc mh p) (eeoeR ma mh q p)).cont2
    aw = av → |cw| ≠ |cv| := by
  intro p q ma mh mc aw av cw cv hda h
  have hda0 : aw - av = 0 := sub_eq_zero.mpr hda
  have hsub : cw - cv < 0 := by
    have hid : -((cw - cv) - (D + 1) * (aw - av)) =
        16*D*H*R + D*H*U + 3*D*H^2 + D*R*U + 15*D*R^2 + 8*D^2*H + 16*D^2*R + 6*D^3 +
        6*H*R^2 + 2*H^2*R + 4*R^3 + 39*D*H + 79*D*R + 2*D*U + 42*D^2 + 32*H*R + H*U +
        5*H^2 + R*U + 33*R^2 + 102*D + 41*H + 89*R + 2*U + 78 := by
      dsimp only [aw, av, cw, cv, combineStats, oeeeL, oeeeR, eeoeL, eeoeR, p, q, ma, mh, mc]; ring
    have hpos : (0 : ℚ) <
        16*D*H*R + D*H*U + 3*D*H^2 + D*R*U + 15*D*R^2 + 8*D^2*H + 16*D^2*R + 6*D^3 +
        6*H*R^2 + 2*H^2*R + 4*R^3 + 39*D*H + 79*D*R + 2*D*U + 42*D^2 + 32*H*R + H*U +
        5*H^2 + R*U + 33*R^2 + 102*D + 41*H + 89*R + 2*U + 78 := by positivity
    rw [hda0, mul_zero, sub_zero] at hid
    linarith
  have hadd : 0 < cw + cv := by
    have hid : cw + cv =
        46*D*H*R + 7*D*H*U + 13*D*H^2 + 13*D*R*U + 37*D*R^2 + 31*D^2*H + 47*D^2*R +
        9*D^2*U + 16*D^3 + 4*H*R*U + 14*H*R^2 + 6*H^2*R + 4*R^2*U + 8*R^3 + 141*D*H +
        227*D*R + 38*D*U + 135*D^2 + 90*H*R + 11*H*U + 19*H^2 + 25*R*U + 79*R^2 +
        338*D + 140*H + 250*R + 37*U + 255 := by
      dsimp only [cw, cv, combineStats, oeeeL, oeeeR, eeoeL, eeoeR, p, q, ma, mh, mc]; ring
    have hpos : (0 : ℚ) <
        46*D*H*R + 7*D*H*U + 13*D*H^2 + 13*D*R*U + 37*D*R^2 + 31*D^2*H + 47*D^2*R +
        9*D^2*U + 16*D^3 + 4*H*R*U + 14*H*R^2 + 6*H^2*R + 4*R^2*U + 8*R^3 + 141*D*H +
        227*D*R + 38*D*U + 135*D^2 + 90*H*R + 11*H*U + 19*H^2 + 25*R*U + 79*R^2 +
        338*D + 140*H + 250*R + 37*U + 255 := by positivity
    linarith
  exact contra_of_abs_eq_sub_neg_add_pos h hsub hadd

private lemma case_1_1_ac (D R H U : ℚ) (hD0 : 0 ≤ D) (hR0 : 0 ≤ R) (hH0 : 0 ≤ H) (hU0 : 0 ≤ U) :
    let p := D + R + 3
    let q := 2 * D + R + 4
    let ma := (H + R + 1) / 2
    let mh := (H - 1) / 2
    let mc := (H + R + 1 + U) / 2
    (combineStats (eoooL ma mh p) (eoooR mc mh p q)).area2 ≠
      (combineStats (ooeoL mh mh p) (ooeoR ma mc q p)).area2 := by
  intro p q ma mh mc h
  have hid : (combineStats (eoooL ma mh p) (eoooR mc mh p q)).area2 -
      (combineStats (ooeoL mh mh p) (ooeoR ma mc q p)).area2 =
      D*H + D*R + D*U + 2*H*R + R*U + R^2 + 3*D + 3*H + 6*R + 2*U + 7 := by
    dsimp only [combineStats, eoooL, eoooR, ooeoL, ooeoR, p, q, ma, mh, mc]; ring
  have hpos : (0 : ℚ) <
      D*H + D*R + D*U + 2*H*R + R*U + R^2 + 3*D + 3*H + 6*R + 2*U + 7 := by positivity
  linarith

private lemma case_1_1_ca (D R H ma : ℚ) (hD0 : 0 ≤ D) (hR0 : 0 ≤ R) (hH0 : 0 ≤ H) :
    let p := D + R + 3
    let q := 2 * D + R + 4
    let mh := (H - 1) / 2
    let mc := (H + R) / 2
    (combineStats (eoooL ma mh p) (eoooR mc mh p q)).area2 ≠
      (combineStats (ooeoL mh mh p) (ooeoR ma mc q p)).area2 := by
  intro p q mh mc h
  have hid : (combineStats (eoooL ma mh p) (eoooR mc mh p q)).area2 -
      (combineStats (ooeoL mh mh p) (ooeoR ma mc q p)).area2 =
      D*H + D*R + 2*H*R + R^2 + 2*D + 3*H + 5*R + 5 := by
    dsimp only [combineStats, eoooL, eoooR, ooeoL, ooeoR, p, q, mh, mc]; ring
  have hpos : (0 : ℚ) <
      D*H + D*R + 2*H*R + R^2 + 2*D + 3*H + 5*R + 5 := by positivity
  linarith

private lemma case_1_2_ac (D R K U : ℚ) (hD0 : 0 ≤ D) (hR0 : 0 ≤ R) (hK0 : 0 ≤ K) (hU0 : 0 ≤ U) :
    let H := 1 + K
    let p := D + R + 3
    let q := 2 * D + R + 4
    let ma := (H + R + 1) / 2
    let mh := (H - 1) / 2
    let mc := (H + R + 1 + U) / 2
    let aw := (combineStats (eoooL ma mh p) (eoooR mc mh p q)).area2
    let av := (combineStats (ooeoL mc mh p) (ooeoR ma mh q p)).area2
    let cw := (combineStats (eoooL ma mh p) (eoooR mc mh p q)).cont2
    let cv := (combineStats (ooeoL mc mh p) (ooeoR ma mh q p)).cont2
    aw = av → |cw| ≠ |cv| := by
  intro H p q ma mh mc aw av cw cv hda h
  have hda0 : aw - av = 0 := sub_eq_zero.mpr hda
  have hsub : cw - cv < 0 := by
    have hid : -(cw - cv) =
        70*D*K*R + 11*D*K*U + 21*D*K^2 + 25*D*R*U + 25*D*R^2 + 33*D^2*K + 13*D^2*R +
        13*D^2*U + 8*K*R*U + 34*K*R^2 + 14*K^2*R + 12*R^2*U + 12*R^3 + 231*D*K +
        241*D*R + 73*D*U + 92*D^2 + 202*K*R + 19*K*U + 35*K^2 + 65*R*U + 141*R^2 +
        480*D + 296*K + 496*R + 88*U + 552 := by
      dsimp only [cw, cv, combineStats, eoooL, eoooR, ooeoL, ooeoR, p, q, ma, mh, mc, H]; ring
    have hpos : (0 : ℚ) <
        70*D*K*R + 11*D*K*U + 21*D*K^2 + 25*D*R*U + 25*D*R^2 + 33*D^2*K + 13*D^2*R +
        13*D^2*U + 8*K*R*U + 34*K*R^2 + 14*K^2*R + 12*R^2*U + 12*R^3 + 231*D*K +
        241*D*R + 73*D*U + 92*D^2 + 202*K*R + 19*K*U + 35*K^2 + 65*R*U + 141*R^2 +
        480*D + 296*K + 496*R + 88*U + 552 := by positivity
    linarith
  have hadd : cw + cv < 0 := by
    have hid : -((cw + cv) + (5*D + 5*R + K + 12) * (aw - av)) =
        8*D*K*R + 4*D*K^2 + 4*D^2*K + 4*K*R^2 + 4*K^2*R + 32*D*K + 16*D*R + 8*D^2 +
        32*K*R + 8*K^2 + 8*R^2 + 48*D + 48*K + 48*R + 64 := by
      dsimp only [aw, av, cw, cv, combineStats, eoooL, eoooR, ooeoL, ooeoR, p, q, ma, mh, mc, H]
      ring
    have hpos : (0 : ℚ) <
        8*D*K*R + 4*D*K^2 + 4*D^2*K + 4*K*R^2 + 4*K^2*R + 32*D*K + 16*D*R + 8*D^2 +
        32*K*R + 8*K^2 + 8*R^2 + 48*D + 48*K + 48*R + 64 := by positivity
    rw [hda0, mul_zero, add_zero] at hid
    linarith
  exact contra_of_abs_eq_sub_neg_add_neg h hsub hadd

private lemma case_1_2_ca (D Rp K U : ℚ) (hD0 : 0 ≤ D) (hRp0 : 0 ≤ Rp) (hK0 : 0 ≤ K) (hU0 : 0 ≤ U) :
    let H := 1 + K
    let R := 1 + Rp
    let p := D + R + 3
    let q := 2 * D + R + 4
    let ma := (H + R + 2 + U) / 2
    let mh := (H - 1) / 2
    let mc := (H + R) / 2
    let aw := (combineStats (eoooL ma mh p) (eoooR mc mh p q)).area2
    let av := (combineStats (ooeoL mc mh p) (ooeoR ma mh q p)).area2
    let cw := (combineStats (eoooL ma mh p) (eoooR mc mh p q)).cont2
    let cv := (combineStats (ooeoL mc mh p) (ooeoR ma mh q p)).cont2
    aw = av → |cw| ≠ |cv| := by
  intro H R p q ma mh mc aw av cw cv hda h
  have hda0 : aw - av = 0 := sub_eq_zero.mpr hda
  have hsub : cw - cv < 0 := by
    have hid : -(cw - cv) =
        70*D*K*Rp + 11*D*K*U + 21*D*K^2 + 5*D*Rp*U + 25*D*Rp^2 + 33*D^2*K + 13*D^2*Rp +
        8*K*Rp*U + 34*K*Rp^2 + 14*K^2*Rp + 4*Rp^2*U + 12*Rp^3 + 301*D*K + 271*D*Rp +
        32*D*U + 92*D^2 + 270*K*Rp + 27*K*U + 49*K^2 + 37*Rp*U + 169*Rp^2 + 680*D +
        532*K + 762*Rp + 80*U + 1116 := by
      dsimp only [cw, cv, combineStats, eoooL, eoooR, ooeoL, ooeoR, p, q, ma, mh, mc, H, R]; ring
    have hpos : (0 : ℚ) <
        70*D*K*Rp + 11*D*K*U + 21*D*K^2 + 5*D*Rp*U + 25*D*Rp^2 + 33*D^2*K + 13*D^2*Rp +
        8*K*Rp*U + 34*K*Rp^2 + 14*K^2*Rp + 4*Rp^2*U + 12*Rp^3 + 301*D*K + 271*D*Rp +
        32*D*U + 92*D^2 + 270*K*Rp + 27*K*U + 49*K^2 + 37*Rp*U + 169*Rp^2 + 680*D +
        532*K + 762*Rp + 80*U + 1116 := by positivity
    linarith
  have hadd : cw + cv < 0 := by
    have hid : -((cw + cv) + (5*D + 5*Rp + U + 2) * (aw - av)) =
        7*D*K*Rp + 2*D*K*U + 5*D*K^2 + 4*D^2*K + 2*K*Rp*U + 4*K*Rp^2 + 6*K^2*Rp +
        58*D*K + 4*D*U + 8*D^2 + 77*K*Rp + 6*K*U + 17*K^2 + 4*Rp*U + 8*Rp^2 + 68*D +
        178*K + 116*Rp + 12*U + 260 := by
      dsimp only [aw, av, cw, cv, combineStats, eoooL, eoooR, ooeoL, ooeoR, p, q, ma, mh, mc, H, R]
      ring
    have hpos : (0 : ℚ) <
        7*D*K*Rp + 2*D*K*U + 5*D*K^2 + 4*D^2*K + 2*K*Rp*U + 4*K*Rp^2 + 6*K^2*Rp +
        58*D*K + 4*D*U + 8*D^2 + 77*K*Rp + 6*K*U + 17*K^2 + 4*Rp*U + 8*Rp^2 + 68*D +
        178*K + 116*Rp + 12*U + 260 := by positivity
    rw [hda0, mul_zero, add_zero] at hid
    linarith
  exact contra_of_abs_eq_sub_neg_add_neg h hsub hadd

private lemma main_even (p q : ℕ) (w v : ℕ → ℕ)
    (hpltq : p < q) (hqle2p : q + 2 ≤ 2 * p) (hw3 : w 3 = w 1)
    (hah_odd : (w 0 + w 1) % 2 = 1) (hch_even : (w 2 + w 1) % 2 = 0)
    (hmin : min (w 0) (w 2) + q + 1 = w 1 + 2 * p)
    (hv1 : v 1 = w 1) (hv2 : v 2 = w 0)
    (hbr : (v 0 = w 1 ∧ v 3 = w 2 ∧ p ≤ w 1 + 1) ∨ (v 0 = w 2 ∧ v 3 = w 1))
    (hda : 2 * ((rows (expand 0 (blockList (w 0) (w 1) (w 2) (w 3) p p q))).sum : ℚ) =
      2 * ((rows (expand 0 (blockList (v 0) (v 1) (v 2) (v 3) p q p))).sum : ℚ))
    (hdc : |2 * (contOff 0 (rows (expand 0 (blockList (w 0) (w 1) (w 2) (w 3) p p q))) : ℚ)| =
      |2 * (contOff 0 (rows (expand 0 (blockList (v 0) (v 1) (v 2) (v 3) p q p))) : ℚ)|)
    (mh : ℕ) (hmh : w 1 = mh + mh) : False := by
  set D : ℚ := (q : ℚ) - (p : ℚ) - 1
  set R : ℚ := 2 * (p : ℚ) - (q : ℚ) - 2
  set H : ℚ := (w 1 : ℚ)
  have hD0 : 0 ≤ D := by
    have : (1 : ℤ) ≤ (q : ℤ) - (p : ℤ) := by omega
    have hq' : (1 : ℚ) ≤ (q : ℚ) - (p : ℚ) := by exact_mod_cast this
    linarith
  have hR0 : 0 ≤ R := by
    have : (2 : ℤ) ≤ 2 * (p : ℤ) - (q : ℤ) := by omega
    have hq' : (2 : ℚ) ≤ 2 * (p : ℚ) - (q : ℚ) := by exact_mod_cast this
    linarith
  have hH0 : 0 ≤ H := Nat.cast_nonneg (w 1)
  have hp_eq : (p : ℚ) = D + R + 3 := by ring
  have hq_eq : (q : ℚ) = 2 * D + R + 4 := by ring
  set ma := w 0 / 2
  set mc := w 2 / 2
  have hma_n : w 0 = 2 * ma + 1 := by omega
  have hmc_n : w 2 = 2 * mc := by omega
  have hmh_n : w 1 = 2 * mh := by omega
  have hma_q : (ma : ℚ) = ((w 0 : ℚ) - 1) / 2 := by
    have : (w 0 : ℚ) = 2 * (ma : ℚ) + 1 := by exact_mod_cast hma_n
    linarith
  have hmc_q : (mc : ℚ) = (w 2 : ℚ) / 2 := by
    have : (w 2 : ℚ) = 2 * (mc : ℚ) := by exact_mod_cast hmc_n
    linarith
  have hmh_q : (mh : ℚ) = H / 2 := by
    have : (w 1 : ℚ) = 2 * (mh : ℚ) := by exact_mod_cast hmh_n
    linarith
  have hsw := stats_oeee ma mh mc mh p p q
  have hw_eq : blockList (w 0) (w 1) (w 2) (w 3) p p q =
      blockList (2 * ma + 1) (2 * mh) (2 * mc) (2 * mh) p p q := by
    rw [hw3, hma_n, hmc_n, hmh_n]
  rw [← hw_eq] at hsw
  rcases hbr with ⟨hv0, hv3, hple⟩ | ⟨hv0, hv3⟩
  · have hsv := stats_eeoe mh mh ma mc p q p
    have hv_eq : blockList (v 0) (v 1) (v 2) (v 3) p q p =
        blockList (2 * mh) (2 * mh) (2 * ma + 1) (2 * mc) p q p := by
      rw [hv0, hv1, hv2, hv3, hma_n, hmc_n, hmh_n]
    rw [← hv_eq] at hsv
    rw [hsw.2.2.2, hsv.2.2.2] at hdc
    rcases lt_or_gt_of_ne (by omega : w 0 ≠ w 2) with hac | hca
    · set U : ℚ := (w 2 : ℚ) - (w 0 : ℚ) - 1
      have hU0 : 0 ≤ U := by
        have : (1 : ℤ) ≤ (w 2 : ℤ) - (w 0 : ℤ) := by omega
        have hq' : (1 : ℚ) ≤ (w 2 : ℚ) - (w 0 : ℚ) := by exact_mod_cast this
        linarith
      have ha_eq : (w 0 : ℚ) = H + R + 1 := by
        have : (w 0 : ℤ) + (q : ℤ) + 1 = (w 1 : ℤ) + 2 * (p : ℤ) := by omega
        have hq' : (w 0 : ℚ) + (q : ℚ) + 1 = (w 1 : ℚ) + 2 * (p : ℚ) := by exact_mod_cast this
        linarith [hp_eq, hq_eq]
      have hc_eq : (w 2 : ℚ) = H + R + 2 + U := by linarith
      have hma' : (ma : ℚ) = (H + R) / 2 := by linarith [hma_q, ha_eq]
      have hmc' : (mc : ℚ) = (H + R + 2 + U) / 2 := by linarith [hmc_q, hc_eq]
      rw [hp_eq, hq_eq, hma', hmh_q, hmc'] at hdc
      exact case_0_1_ac D R H U hD0 hR0 hH0 hU0 hdc
    · set U : ℚ := (w 0 : ℚ) - (w 2 : ℚ) - 1
      set K : ℚ := H - D - R - 2
      have hU0 : 0 ≤ U := by
        have : (1 : ℤ) ≤ (w 0 : ℤ) - (w 2 : ℤ) := by omega
        have hq' : (1 : ℚ) ≤ (w 0 : ℚ) - (w 2 : ℚ) := by exact_mod_cast this
        linarith
      have hK0 : 0 ≤ K := by
        have : (p : ℚ) ≤ (w 1 : ℚ) + 1 := by exact_mod_cast hple
        linarith [hp_eq]
      have hH_eq : H = D + R + 2 + K := by ring
      have hc_eq : (w 2 : ℚ) = H + R + 1 := by
        have : (w 2 : ℤ) + (q : ℤ) + 1 = (w 1 : ℤ) + 2 * (p : ℤ) := by omega
        have hq' : (w 2 : ℚ) + (q : ℚ) + 1 = (w 1 : ℚ) + 2 * (p : ℚ) := by exact_mod_cast this
        linarith [hp_eq, hq_eq]
      have ha_eq : (w 0 : ℚ) = H + R + 2 + U := by linarith
      have hma' : (ma : ℚ) = (D + R + 2 + K + R + 1 + U) / 2 := by linarith [hma_q, ha_eq, hH_eq]
      have hmh' : (mh : ℚ) = (D + R + 2 + K) / 2 := by linarith [hmh_q, hH_eq]
      have hmc' : (mc : ℚ) = (D + R + 2 + K + R + 1) / 2 := by linarith [hmc_q, hc_eq, hH_eq]
      rw [hp_eq, hq_eq, hma', hmh', hmc'] at hdc
      exact case_0_1_ca D R K U hD0 hR0 hK0 hU0 hdc
  · have hsv := stats_eeoe mc mh ma mh p q p
    have hv_eq : blockList (v 0) (v 1) (v 2) (v 3) p q p =
        blockList (2 * mc) (2 * mh) (2 * ma + 1) (2 * mh) p q p := by
      rw [hv0, hv1, hv2, hv3, hma_n, hmc_n, hmh_n]
    rw [← hv_eq] at hsv
    rw [hsw.2.2.1, hsv.2.2.1] at hda
    rw [hsw.2.2.2, hsv.2.2.2] at hdc
    rcases lt_or_gt_of_ne (by omega : w 0 ≠ w 2) with hac | hca
    · have ha_eq : (w 0 : ℚ) = H + R + 1 := by
        have : (w 0 : ℤ) + (q : ℤ) + 1 = (w 1 : ℤ) + 2 * (p : ℤ) := by omega
        have hq' : (w 0 : ℚ) + (q : ℚ) + 1 = (w 1 : ℚ) + 2 * (p : ℚ) := by exact_mod_cast this
        linarith [hp_eq, hq_eq]
      have hma' : (ma : ℚ) = (H + R) / 2 := by linarith [hma_q, ha_eq]
      rw [hp_eq, hq_eq, hma', hmh_q] at hda
      exact case_0_2_ac D R H mc hD0 hR0 hH0 hda
    · set U : ℚ := (w 0 : ℚ) - (w 2 : ℚ) - 1
      have hU0 : 0 ≤ U := by
        have : (1 : ℤ) ≤ (w 0 : ℤ) - (w 2 : ℤ) := by omega
        have hq' : (1 : ℚ) ≤ (w 0 : ℚ) - (w 2 : ℚ) := by exact_mod_cast this
        linarith
      have hc_eq : (w 2 : ℚ) = H + R + 1 := by
        have : (w 2 : ℤ) + (q : ℤ) + 1 = (w 1 : ℤ) + 2 * (p : ℤ) := by omega
        have hq' : (w 2 : ℚ) + (q : ℚ) + 1 = (w 1 : ℚ) + 2 * (p : ℚ) := by exact_mod_cast this
        linarith [hp_eq, hq_eq]
      have ha_eq : (w 0 : ℚ) = H + R + 2 + U := by linarith
      have hma' : (ma : ℚ) = (H + R + 1 + U) / 2 := by linarith [hma_q, ha_eq]
      have hmc' : (mc : ℚ) = (H + R + 1) / 2 := by linarith [hmc_q, hc_eq]
      rw [hp_eq, hq_eq, hma', hmh_q, hmc'] at hda hdc
      exact case_0_2_ca D R H U hD0 hR0 hH0 hU0 hda hdc

private lemma main_odd (p q : ℕ) (w v : ℕ → ℕ)
    (hpltq : p < q) (hqle2p : q + 2 ≤ 2 * p) (hw3 : w 3 = w 1)
    (hah_odd : (w 0 + w 1) % 2 = 1) (hch_even : (w 2 + w 1) % 2 = 0)
    (hmin : min (w 0) (w 2) + q + 1 = w 1 + 2 * p)
    (hv1 : v 1 = w 1) (hv2 : v 2 = w 0)
    (hbr : (v 0 = w 1 ∧ v 3 = w 2 ∧ p ≤ w 1 + 1) ∨ (v 0 = w 2 ∧ v 3 = w 1))
    (hda : 2 * ((rows (expand 0 (blockList (w 0) (w 1) (w 2) (w 3) p p q))).sum : ℚ) =
      2 * ((rows (expand 0 (blockList (v 0) (v 1) (v 2) (v 3) p q p))).sum : ℚ))
    (hdc : |2 * (contOff 0 (rows (expand 0 (blockList (w 0) (w 1) (w 2) (w 3) p p q))) : ℚ)| =
      |2 * (contOff 0 (rows (expand 0 (blockList (v 0) (v 1) (v 2) (v 3) p q p))) : ℚ)|)
    (mh : ℕ) (hmh : w 1 = 2 * mh + 1) : False := by
  set D : ℚ := (q : ℚ) - (p : ℚ) - 1
  set R : ℚ := 2 * (p : ℚ) - (q : ℚ) - 2
  set H : ℚ := (w 1 : ℚ)
  have hD0 : 0 ≤ D := by
    have : (1 : ℤ) ≤ (q : ℤ) - (p : ℤ) := by omega
    have hq' : (1 : ℚ) ≤ (q : ℚ) - (p : ℚ) := by exact_mod_cast this
    linarith
  have hR0 : 0 ≤ R := by
    have : (2 : ℤ) ≤ 2 * (p : ℤ) - (q : ℤ) := by omega
    have hq' : (2 : ℚ) ≤ 2 * (p : ℚ) - (q : ℚ) := by exact_mod_cast this
    linarith
  have hH0 : 0 ≤ H := Nat.cast_nonneg (w 1)
  have hp_eq : (p : ℚ) = D + R + 3 := by ring
  have hq_eq : (q : ℚ) = 2 * D + R + 4 := by ring
  set ma := w 0 / 2
  set mc := w 2 / 2
  have hma_n : w 0 = 2 * ma := by omega
  have hmc_n : w 2 = 2 * mc + 1 := by omega
  have hma_q : (ma : ℚ) = (w 0 : ℚ) / 2 := by
    have : (w 0 : ℚ) = 2 * (ma : ℚ) := by exact_mod_cast hma_n
    linarith
  have hmc_q : (mc : ℚ) = ((w 2 : ℚ) - 1) / 2 := by
    have : (w 2 : ℚ) = 2 * (mc : ℚ) + 1 := by exact_mod_cast hmc_n
    linarith
  have hmh_q : (mh : ℚ) = (H - 1) / 2 := by
    have : (w 1 : ℚ) = 2 * (mh : ℚ) + 1 := by exact_mod_cast hmh
    linarith
  have hsw := stats_eooo ma mh mc mh p p q
  have hw_eq : blockList (w 0) (w 1) (w 2) (w 3) p p q =
      blockList (2 * ma) (2 * mh + 1) (2 * mc + 1) (2 * mh + 1) p p q := by
    rw [hw3, hma_n, hmc_n, hmh]
  rw [← hw_eq] at hsw
  rcases hbr with ⟨hv0, hv3, hple⟩ | ⟨hv0, hv3⟩
  · have hsv := stats_ooeo mh mh ma mc p q p
    have hv_eq : blockList (v 0) (v 1) (v 2) (v 3) p q p =
        blockList (2 * mh + 1) (2 * mh + 1) (2 * ma) (2 * mc + 1) p q p := by
      rw [hv0, hv1, hv2, hv3, hma_n, hmc_n, hmh]
    rw [← hv_eq] at hsv
    rw [hsw.2.2.1, hsv.2.2.1] at hda
    rcases lt_or_gt_of_ne (by omega : w 0 ≠ w 2) with hac | hca
    · set U : ℚ := (w 2 : ℚ) - (w 0 : ℚ) - 1
      have hU0 : 0 ≤ U := by
        have : (1 : ℤ) ≤ (w 2 : ℤ) - (w 0 : ℤ) := by omega
        have hq' : (1 : ℚ) ≤ (w 2 : ℚ) - (w 0 : ℚ) := by exact_mod_cast this
        linarith
      have ha_eq : (w 0 : ℚ) = H + R + 1 := by
        have : (w 0 : ℤ) + (q : ℤ) + 1 = (w 1 : ℤ) + 2 * (p : ℤ) := by omega
        have hq' : (w 0 : ℚ) + (q : ℚ) + 1 = (w 1 : ℚ) + 2 * (p : ℚ) := by exact_mod_cast this
        linarith [hp_eq, hq_eq]
      have hc_eq : (w 2 : ℚ) = H + R + 2 + U := by linarith
      have hma' : (ma : ℚ) = (H + R + 1) / 2 := by linarith [hma_q, ha_eq]
      have hmc' : (mc : ℚ) = (H + R + 1 + U) / 2 := by linarith [hmc_q, hc_eq]
      rw [hp_eq, hq_eq, hma', hmh_q, hmc'] at hda
      exact case_1_1_ac D R H U hD0 hR0 hH0 hU0 hda
    · have hc_eq : (w 2 : ℚ) = H + R + 1 := by
        have : (w 2 : ℤ) + (q : ℤ) + 1 = (w 1 : ℤ) + 2 * (p : ℤ) := by omega
        have hq' : (w 2 : ℚ) + (q : ℚ) + 1 = (w 1 : ℚ) + 2 * (p : ℚ) := by exact_mod_cast this
        linarith [hp_eq, hq_eq]
      have hmc' : (mc : ℚ) = (H + R) / 2 := by linarith [hmc_q, hc_eq]
      rw [hp_eq, hq_eq, hmh_q, hmc'] at hda
      exact case_1_1_ca D R H ma hD0 hR0 hH0 hda
  · have hsv := stats_ooeo mc mh ma mh p q p
    have hv_eq : blockList (v 0) (v 1) (v 2) (v 3) p q p =
        blockList (2 * mc + 1) (2 * mh + 1) (2 * ma) (2 * mh + 1) p q p := by
      rw [hv0, hv1, hv2, hv3, hma_n, hmc_n, hmh]
    rw [← hv_eq] at hsv
    rw [hsw.2.2.1, hsv.2.2.1] at hda
    rw [hsw.2.2.2, hsv.2.2.2] at hdc
    set K : ℚ := H - 1
    have hK0 : 0 ≤ K := by
      have : (1 : ℚ) ≤ (w 1 : ℚ) := by
        have : 1 ≤ w 1 := by omega
        exact_mod_cast this
      linarith
    have hH_eq : H = 1 + K := by ring
    rcases lt_or_gt_of_ne (by omega : w 0 ≠ w 2) with hac | hca
    · set U : ℚ := (w 2 : ℚ) - (w 0 : ℚ) - 1
      have hU0 : 0 ≤ U := by
        have : (1 : ℤ) ≤ (w 2 : ℤ) - (w 0 : ℤ) := by omega
        have hq' : (1 : ℚ) ≤ (w 2 : ℚ) - (w 0 : ℚ) := by exact_mod_cast this
        linarith
      have ha_eq : (w 0 : ℚ) = H + R + 1 := by
        have : (w 0 : ℤ) + (q : ℤ) + 1 = (w 1 : ℤ) + 2 * (p : ℤ) := by omega
        have hq' : (w 0 : ℚ) + (q : ℚ) + 1 = (w 1 : ℚ) + 2 * (p : ℚ) := by exact_mod_cast this
        linarith [hp_eq, hq_eq]
      have hc_eq : (w 2 : ℚ) = H + R + 2 + U := by linarith
      have hma' : (ma : ℚ) = (1 + K + R + 1) / 2 := by linarith [hma_q, ha_eq, hH_eq]
      have hmh' : (mh : ℚ) = (1 + K - 1) / 2 := by linarith [hmh_q, hH_eq]
      have hmc' : (mc : ℚ) = (1 + K + R + 1 + U) / 2 := by linarith [hmc_q, hc_eq, hH_eq]
      rw [hp_eq, hq_eq, hma', hmh', hmc'] at hda hdc
      exact case_1_2_ac D R K U hD0 hR0 hK0 hU0 hda hdc
    · set U : ℚ := (w 0 : ℚ) - (w 2 : ℚ) - 1
      set Rp : ℚ := R - 1
      have hU0 : 0 ≤ U := by
        have : (1 : ℤ) ≤ (w 0 : ℤ) - (w 2 : ℤ) := by omega
        have hq' : (1 : ℚ) ≤ (w 0 : ℚ) - (w 2 : ℚ) := by exact_mod_cast this
        linarith
      have hRp0 : 0 ≤ Rp := by
        have : (3 : ℤ) ≤ 2 * (p : ℤ) - (q : ℤ) := by omega
        have hq' : (3 : ℚ) ≤ 2 * (p : ℚ) - (q : ℚ) := by exact_mod_cast this
        linarith
      have hR_eq : R = 1 + Rp := by ring
      have hc_eq : (w 2 : ℚ) = H + R + 1 := by
        have : (w 2 : ℤ) + (q : ℤ) + 1 = (w 1 : ℤ) + 2 * (p : ℤ) := by omega
        have hq' : (w 2 : ℚ) + (q : ℚ) + 1 = (w 1 : ℚ) + 2 * (p : ℚ) := by exact_mod_cast this
        linarith [hp_eq, hq_eq]
      have ha_eq : (w 0 : ℚ) = H + R + 2 + U := by linarith
      have hp' : (p : ℚ) = D + (1 + Rp) + 3 := by linarith [hp_eq, hR_eq]
      have hq' : (q : ℚ) = 2 * D + (1 + Rp) + 4 := by linarith [hq_eq, hR_eq]
      have hma' : (ma : ℚ) = (1 + K + (1 + Rp) + 2 + U) / 2 := by
        linarith [hma_q, ha_eq, hH_eq, hR_eq]
      have hmh' : (mh : ℚ) = (1 + K - 1) / 2 := by linarith [hmh_q, hH_eq]
      have hmc' : (mc : ℚ) = (1 + K + (1 + Rp)) / 2 := by
        linarith [hmc_q, hc_eq, hH_eq, hR_eq]
      rw [hp', hq', hma', hmh', hmc'] at hda hdc
      exact case_1_2_ca D Rp K U hD0 hRp0 hK0 hU0 hda hdc

theorem main : OMA.R_mo_444983_R2_H2_R3.H3 := by
  intro p q g w v hw hv hmix heq
  dsimp only at hw hv hmix heq
  rcases hmix with ⟨hpltq, hqle2p, hw3, hah_odd, hch_even, hmin, hv1, hv2, hbr⟩
  have hda : 2 * ((rows (expand 0 (blockList (w 0) (w 1) (w 2) (w 3) p p q))).sum : ℚ) =
      2 * ((rows (expand 0 (blockList (v 0) (v 1) (v 2) (v 3) p q p))).sum : ℚ) := by
    have h1 := congrArg Prod.fst heq
    have h1q : ((rows (expand 0 (blockList (w 0) (w 1) (w 2) (w 3) p p q))).sum : ℚ) =
        ((rows (expand 0 (blockList (v 0) (v 1) (v 2) (v 3) p q p))).sum : ℚ) := by
      exact_mod_cast h1
    linarith
  have hdc : |2 * (contOff 0 (rows (expand 0 (blockList (w 0) (w 1) (w 2) (w 3) p p q))) : ℚ)| =
      |2 * (contOff 0 (rows (expand 0 (blockList (v 0) (v 1) (v 2) (v 3) p q p))) : ℚ)| := by
    have h2 := congrArg Prod.snd heq
    have h2q : |(contOff 0 (rows (expand 0 (blockList (w 0) (w 1) (w 2) (w 3) p p q))) : ℚ)| =
        |(contOff 0 (rows (expand 0 (blockList (v 0) (v 1) (v 2) (v 3) p q p))) : ℚ)| := by
      exact_mod_cast h2
    rw [abs_mul, abs_mul, h2q]
  rcases Nat.even_or_odd (w 1) with ⟨mh, hmh⟩ | ⟨mh, hmh⟩
  · exact main_even p q w v hpltq hqle2p hw3 hah_odd hch_even hmin hv1 hv2 hbr hda hdc mh hmh
  · exact main_odd p q w v hpltq hqle2p hw3 hah_odd hch_even hmin hv1 hv2 hbr hda hdc mh hmh

end OMA.Proof_mo_444983_R2_H2_R3_H3

theorem OMA.solution : OMA.R_mo_444983_R2_H2_R3.H3 :=
  OMA.Proof_mo_444983_R2_H2_R3_H3.main
