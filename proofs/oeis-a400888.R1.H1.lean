import OMAReductions.R_oeis_a400888_R1

-- Step oeis-a400888.R1.H1: hypothesis H1 of reduction oeis-a400888.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 0 < m → Even m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a n = m
-- Family n_k = 3 * 2^k - 2 has word 0^(k+1) 1^k, so a(n_k) = k + 1 for odd k;
-- a(4n+3) = a(n) gives infinitely many indices.

open OMA.S_oeis_a400888

lemma cells_unfold (n : ℕ) : cells n =
    if n = 0 then [1]
    else if n % 2 = 1 then lift (decide (n / 2 % 3 ≠ 2)) 1 (cells (n / 2))
    else lift (decide (n / 2 % 3 ≠ 0)) 0 (cells (n / 2)) ++
      lift (decide (n / 2 % 3 ≠ 2)) 0 (cells (n / 2 - 1)) := by
  rw [cells]

lemma cellsB (k : ℕ) : cells (3 * 2 ^ k - 1) = [2 * (3 * 2 ^ k - 1) + 1, 2 * (2 ^ k - 1)] := by
  induction k with
  | zero =>
    rw [cells_unfold]; simp only [show 3 * 2 ^ 0 - 1 = 2 by norm_num]
    rw [cells_unfold 1, cells_unfold 0]; simp [lift]
  | succ k ih =>
    have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [cells_unfold, h2]
    have e1 : (3 * (2 * 2 ^ k) - 1) / 2 = 3 * 2 ^ k - 1 := by omega
    rw [if_neg (by omega), if_pos (by omega), e1, ih]
    have e3 : decide ((3 * 2 ^ k - 1) % 3 ≠ 2) = false := by
      simp only [decide_eq_false_iff_not, not_not]; omega
    rw [e3]
    simp only [lift, List.map_cons, List.map_nil, Bool.false_eq_true, if_false, List.cons.injEq,
      and_true]
    constructor <;> omega

lemma cellsA (k : ℕ) : (cells (3 * 2 ^ k - 2)).Perm
    ((List.range k).map (fun j => 2 * (3 * 2 ^ k - 2 ^ (j + 1))) ++ [2 * 2 ^ k] ++
      (List.range k).map (fun j => 2 * (2 ^ k - 2 ^ (j + 1)) + 1)) := by
  induction k with
  | zero =>
    rw [show 3 * 2 ^ 0 - 2 = 1 by norm_num, cells_unfold 1, cells_unfold 0]; simp [lift]
  | succ k ih =>
    have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [cells_unfold, h2]
    have e1 : (3 * (2 * 2 ^ k) - 2) / 2 = 3 * 2 ^ k - 1 := by omega
    rw [if_neg (by omega), if_neg (by omega), e1, cellsB,
      show 3 * 2 ^ k - 1 - 1 = 3 * 2 ^ k - 2 by omega]
    have e3 : decide ((3 * 2 ^ k - 1) % 3 ≠ 2) = false := by
      simp only [decide_eq_false_iff_not, not_not]; omega
    have e4 : decide ((3 * 2 ^ k - 1) % 3 ≠ 0) = true := by
      simp only [decide_eq_true_eq]; omega
    rw [e3, e4]
    refine (List.Perm.append_left _ (List.Perm.map _ ih)).trans ?_
    simp only [lift, List.map_cons, List.map_nil, List.map_append, List.map_map,
      Bool.false_eq_true, if_false, if_true, List.range_succ_eq_map]
    have hx : 2 * (2 * ((2 * (3 * 2 ^ k - 1) + 1) / 2) + 0) + (1 - (2 * (3 * 2 ^ k - 1) + 1) % 2)
        = 2 * (3 * (2 * 2 ^ k) - 2 ^ (0 + 1)) := by omega
    have hy : 2 * (2 * (2 * (2 ^ k - 1) / 2) + 0) + (1 - 2 * (2 ^ k - 1) % 2)
        = 2 * (2 * 2 ^ k - 2 ^ (0 + 1)) + 1 := by omega
    have hm : 2 * (2 * (2 * 2 ^ k / 2) + 0) + 2 * 2 ^ k % 2 = 2 * (2 * 2 ^ k) := by omega
    rw [hx, hy, hm]
    have h0 : List.map ((fun x => 2 * (2 * (x / 2) + 0) + x % 2) ∘
        fun j => 2 * (3 * 2 ^ k - 2 ^ (j + 1))) (List.range k) =
        List.map ((fun j => 2 * (3 * (2 * 2 ^ k) - 2 ^ (j + 1))) ∘ Nat.succ) (List.range k) := by
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      have hQ : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
      simp only [Function.comp, Nat.succ_eq_add_one, h3]
      omega
    have h1 : List.map ((fun x => 2 * (2 * (x / 2) + 0) + x % 2) ∘
        fun j => 2 * (2 ^ k - 2 ^ (j + 1)) + 1) (List.range k) =
        List.map ((fun j => 2 * (2 * 2 ^ k - 2 ^ (j + 1)) + 1) ∘ Nat.succ) (List.range k) := by
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      have hQ : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
      simp only [Function.comp, Nat.succ_eq_add_one, h3]
      omega
    rw [h0, h1]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
    apply List.Perm.cons
    exact List.perm_iff_count.2 (fun a => by simp only [List.count_cons, List.count_append]; omega)

lemma sort_eq (l S : List ℕ) (h : l.Perm S) (hS : S.Pairwise (fun x y => y ≤ x)) :
    l.mergeSort (fun x y => decide (y ≤ x)) = S := by
  apply List.Perm.eq_of_pairwise (le := fun x y => decide (y ≤ x) = true)
  · intro a b _ _ h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    omega
  · exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  · exact hS.imp (fun h => by simpa using h)
  · exact (List.mergeSort_perm _ _).trans h

lemma pairwise_fam (k : ℕ) :
    ((List.range k).map (fun j => 2 * (3 * 2 ^ k - 2 ^ (j + 1))) ++ [2 * 2 ^ k] ++
      (List.range k).map (fun j => 2 * (2 ^ k - 2 ^ (j + 1)) + 1)).Pairwise
      (fun x y => y ≤ x) := by
  have hb : ∀ j ∈ List.range k, 2 ^ (j + 1) ≤ 2 ^ k := fun j hj =>
    Nat.pow_le_pow_right (by norm_num) (by simp at hj; omega)
  have hmono : List.Pairwise (fun i j => 2 ^ (i + 1) ≤ 2 ^ (j + 1)) (List.range k) :=
    List.pairwise_lt_range.imp (fun h => Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [List.pairwise_append, List.pairwise_map, List.mem_append, List.mem_map,
    List.mem_singleton, List.pairwise_singleton, true_and]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (List.pairwise_iff_forall_sublist.2 fun {a b} hab => by
      have := List.pairwise_iff_forall_sublist.1 hmono hab
      have ha := hb a (hab.subset (by simp)); have hb' := hb b (hab.subset (by simp))
      omega)
  · rintro a ⟨j, hj, rfl⟩ b rfl
    have := hb j hj; omega
  · exact (List.pairwise_iff_forall_sublist.2 fun {a b} hab => by
      have := List.pairwise_iff_forall_sublist.1 hmono hab
      have ha := hb a (hab.subset (by simp)); have hb' := hb b (hab.subset (by simp))
      omega)
  · rintro a (⟨j, hj, rfl⟩ | rfl) b ⟨i, hi, rfl⟩
    · have := hb j hj; have := hb i hi
      have := Nat.one_le_two_pow (n := i); have := Nat.one_le_two_pow (n := j)
      have := pow_succ 2 i; have := pow_succ 2 j
      omega
    · have := hb i hi; have := Nat.one_le_two_pow (n := i); have := pow_succ 2 i
      omega

lemma V_fam (k : ℕ) : V (3 * 2 ^ k - 2) = List.replicate (k + 1) 0 ++ List.replicate k 1 := by
  unfold V
  rw [sort_eq _ _ (cellsA k) (pairwise_fam k)]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  have h0 : List.map ((fun x => x % 2) ∘ fun j => 2 * (3 * 2 ^ k - 2 ^ (j + 1))) (List.range k) =
      List.map (fun _ => 0) (List.range k) :=
    List.map_congr_left (fun j _ => by simp [Function.comp])
  have h1 : List.map ((fun x => x % 2) ∘ fun j => 2 * (2 ^ k - 2 ^ (j + 1)) + 1) (List.range k) =
      List.map (fun _ => 1) (List.range k) :=
    List.map_congr_left (fun j _ => by simp [Function.comp])
  rw [h0, h1, List.map_const', List.map_const', List.length_range, List.replicate_succ']
  simp

lemma fold0 (j p q : ℕ) :
    List.foldl (fun pq b => if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2)) (p, q)
      (List.replicate j 0) = (p, q + j * p) := by
  induction j generalizing q with
  | zero => simp
  | succ j ih => simp only [List.replicate_succ, List.foldl_cons]; simp [ih]; ring

lemma fold1 (j p q : ℕ) :
    List.foldl (fun pq b => if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2)) (p, q)
      (List.replicate j 1) = (p + j * q, q) := by
  induction j generalizing p with
  | zero => simp
  | succ j ih => simp only [List.replicate_succ, List.foldl_cons]; simp [ih]; ring

lemma a_fam (t : ℕ) : a (3 * 2 ^ (2 * t + 1) - 2) = 2 * t + 2 := by
  unfold a
  rw [V_fam]
  simp only [sternVector, List.foldl_append, fold0, fold1, List.count_append,
    List.count_replicate]
  simp only [beq_iff_eq, if_true, if_false, one_ne_zero, zero_ne_one, add_zero, zero_add]
  have e1 : ((1 + (2 * t + 1) * (1 + (2 * t + 1 + 1) * 1) : ℕ) : ℤ) - ((2 * t + 1 + 1 : ℕ) : ℤ)
      = (((2 * t + 1) * (2 * t + 2) : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((1 + (2 * t + 1 + 1) * 1 : ℕ) : ℤ) + ((2 * t + 1 : ℕ) : ℤ)
      = ((2 * (2 * t + 2) : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, Int.gcd_natCast_natCast, Nat.gcd_mul_right]
  have : Nat.gcd (2 * t + 1) 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]; simp [Nat.add_mod]
  rw [this, one_mul]

lemma cells_4n3 (n : ℕ) : cells (4 * n + 3) = (cells n).map (fun x => 8 * (x / 2) + 6 + x % 2) := by
  rw [cells_unfold, if_neg (by omega), if_pos (by omega),
    show (4 * n + 3) / 2 = 2 * n + 1 by omega, cells_unfold (2 * n + 1), if_neg (by omega),
    if_pos (by omega), show (2 * n + 1) / 2 = n by omega]
  simp only [lift, List.map_map]
  apply List.map_congr_left
  intro x _
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have h' : (2 * n + 1) % 3 = 1 := by omega
    simp only [Function.comp, h, h']; simp; omega
  · have h' : (2 * n + 1) % 3 = 0 := by omega
    simp only [Function.comp, h, h']; simp; omega
  · have h' : (2 * n + 1) % 3 = 2 := by omega
    simp only [Function.comp, h, h']; simp; omega

lemma V_4n3 (n : ℕ) : V (4 * n + 3) = V n := by
  unfold V
  rw [cells_4n3]
  have hs := sort_eq ((cells n).map (fun x => 8 * (x / 2) + 6 + x % 2))
    (((cells n).mergeSort (fun x y => decide (y ≤ x))).map (fun x => 8 * (x / 2) + 6 + x % 2))
    ((List.mergeSort_perm _ _).symm.map _)
    (by
      rw [List.pairwise_map]
      exact (List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).imp
        (fun h => by simp only [decide_eq_true_eq] at h; omega))
  rw [hs, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  omega

lemma a_4n3 (n : ℕ) : a (4 * n + 3) = a n := by
  unfold a; rw [V_4n3]

lemma a_iter (n j : ℕ) : a ((fun m => 4 * m + 3)^[j] n) = a n ∧ j ≤ (fun m => 4 * m + 3)^[j] n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', a_4n3]
    exact ⟨ih.1, by omega⟩

theorem OMA.solution : OMA.R_oeis_a400888_R1.H1 := by
  unfold OMA.R_oeis_a400888_R1.H1
  intro m hm he N
  obtain ⟨r, rfl⟩ := he
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  refine ⟨(fun m => 4 * m + 3)^[N] (3 * 2 ^ (2 * t + 1) - 2), (a_iter _ N).2, ?_⟩
  rw [(a_iter _ N).1, a_fam]
  ring
