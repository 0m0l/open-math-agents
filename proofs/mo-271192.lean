import OMAStatements.S_mo_271192
import Mathlib

namespace OMA.S_mo_271192

theorem sgnProd_neg (a b : Int) : sgnProd (-a) (-b) = -sgnProd a b := by
  unfold sgnProd
  split_ifs <;> first | omega | ring1

theorem sgnProd_swap (a b : Int) : sgnProd a b = sgnProd b a := by
  unfold sgnProd
  split_ifs <;> first | omega | ring1

theorem part1 (n : Nat) (B : Fin n → Fin n → Int) (k : Fin n) (hB : IsSkewSymm B) :
    IsSkewSymm (mutateMatrix B k) ∧ mutateMatrix (mutateMatrix B k) k = B := by
  constructor
  · intro i j
    simp only [mutateMatrix]
    by_cases hi : i = k
    · rw [if_pos (Or.inl hi), if_pos (Or.inr hi), hB i j]
    · by_cases hj : j = k
      · rw [if_pos (Or.inr hj), if_pos (Or.inl hj), hB i j]
      · rw [if_neg (not_or.mpr ⟨hi, hj⟩), if_neg (not_or.mpr ⟨hj, hi⟩), hB j k, hB k i, sgnProd_neg,
          sgnProd_swap (B k j) (B i k), hB i j]
        ring
  · funext i j
    simp only [mutateMatrix]
    by_cases h : i = k ∨ j = k
    · rw [if_pos h, if_pos h, neg_neg]
    · rw [if_neg h, if_neg h]
      first
        | (rw [if_pos (Or.inr trivial : i = k ∨ True), if_pos (Or.inl trivial : True ∨ j = k), sgnProd_neg]
           ring)
        | (simp [sgnProd_neg])

noncomputable def sem : List ((Int × Int) × Int) → AddMonoidAlgebra Int (Int × Int)
  | [] => 0
  | p :: L => AddMonoidAlgebra.single p.1 p.2 + sem L

theorem sem_append (L1 L2 : Laur2) : sem (L1 ++ L2) = sem L1 + sem L2 := by
  induction L1 with
  | nil => simp [sem]
  | cons p L ih => simp [sem, ih, add_assoc]

theorem sem_neg (L : Laur2) : sem (laurNeg L) = -sem L := by
  induction L with
  | nil => simp [sem, laurNeg]
  | cons p L ih =>
    show AddMonoidAlgebra.single p.1 (-p.2) + sem (laurNeg L) = -(AddMonoidAlgebra.single p.1 p.2 + sem L)
    rw [ih, AddMonoidAlgebra.single_neg]
    abel

theorem sem_scale (a b c : Int) (L : Laur2) :
    sem (List.map (fun r => ((a + r.1.1, b + r.1.2), c * r.2)) L) = AddMonoidAlgebra.single (a, b) c * sem L := by
  induction L with
  | nil => simp [sem]
  | cons q L ih =>
    show AddMonoidAlgebra.single (a + q.1.1, b + q.1.2) (c * q.2) +
        sem (List.map (fun r => ((a + r.1.1, b + r.1.2), c * r.2)) L) =
      AddMonoidAlgebra.single (a, b) c * (AddMonoidAlgebra.single q.1 q.2 + sem L)
    rw [ih, mul_add]
    exact congrArg (fun t => t + AddMonoidAlgebra.single (a, b) c * sem L)
      (AddMonoidAlgebra.single_mul_single (a, b) q.1 c q.2).symm

theorem laurMul_cons (p : (Int × Int) × Int) (L L2 : Laur2) :
    laurMul (p :: L) L2 =
      List.map (fun r => ((p.1.1 + r.1.1, p.1.2 + r.1.2), p.2 * r.2)) L2 ++ laurMul L L2 := by
  rfl

theorem sem_mul (L1 L2 : Laur2) : sem (laurMul L1 L2) = sem L1 * sem L2 := by
  induction L1 with
  | nil => simp [sem, laurMul]
  | cons p L ih =>
    rw [laurMul_cons, sem_append, sem_scale, ih]
    exact (add_mul (AddMonoidAlgebra.single p.1 p.2) (sem L) (sem L2)).symm

theorem sem_add (A B : Laur2) : sem (laurAdd A B) = sem A + sem B := sem_append A B

theorem sem_sub (A B : Laur2) : sem (laurSub A B) = sem A - sem B := by
  show sem (A ++ laurNeg B) = _
  rw [sem_append, sem_neg, sub_eq_add_neg]

theorem sem_one : sem laurOne = 1 := by
  have h : sem laurOne = AddMonoidAlgebra.single ((0 : Int), (0 : Int)) (1 : Int) + 0 := rfl
  have h2 : (AddMonoidAlgebra.single ((0 : Int), (0 : Int)) (1 : Int) : AddMonoidAlgebra Int (Int × Int)) = 1 :=
    AddMonoidAlgebra.one_def.symm
  rw [h, add_zero, h2]

theorem coeffOf_cons (p : (Int × Int) × Int) (L : Laur2) (a b : Int) :
    coeffOf (p :: L) a b = if p.1 = (a, b) then p.2 + coeffOf L a b else coeffOf L a b := by
  by_cases h : p.1 = (a, b)
  · rw [if_pos h]
    simp [coeffOf, h]
  · rw [if_neg h]
    simp [coeffOf, h]

theorem coeffOf_eq (L : Laur2) (a b : Int) : coeffOf L a b = (sem L).coeff (a, b) := by
  induction L with
  | nil => simp [coeffOf, sem]
  | cons p L ih =>
    rw [coeffOf_cons, ih]
    show _ = (AddMonoidAlgebra.single p.1 p.2 + sem L).coeff (a, b)
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> simp

theorem laurEq_iff (L1 L2 : Laur2) : laurEq L1 L2 ↔ sem L1 = sem L2 := by
  constructor
  · intro h
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    rintro ⟨a, b⟩
    rw [← coeffOf_eq, ← coeffOf_eq]
    exact h a b
  · intro h a b
    rw [coeffOf_eq, coeffOf_eq, h]

theorem coeffOf_zero_of_forall (L : Laur2) (a b : Int) (h : ∀ p ∈ L, p.1 ≠ (a, b)) :
    coeffOf L a b = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [coeffOf_cons, if_neg (h p (List.mem_cons.mpr (Or.inl rfl))),
      ih (fun q hq => h q (List.mem_cons.mpr (Or.inr hq)))]

theorem laurEqBool_iff (L1 L2 : Laur2) : laurEqBool L1 L2 = true ↔ laurEq L1 L2 := by
  unfold laurEqBool laurEq
  rw [List.all_eq_true]
  constructor
  · intro h a b
    by_cases hm : ∃ p ∈ L1 ++ L2, p.1 = (a, b)
    · obtain ⟨p, hp, hpe⟩ := hm
      have hc : coeffOf L1 p.1.1 p.1.2 = coeffOf L2 p.1.1 p.1.2 := beq_iff_eq.mp (h p hp)
      rw [hpe] at hc
      exact hc
    · have hm2 : ∀ p ∈ L1 ++ L2, p.1 ≠ (a, b) := fun p hp he => hm ⟨p, hp, he⟩
      rw [coeffOf_zero_of_forall L1 a b (fun p hp => hm2 p (List.mem_append_left _ hp)),
        coeffOf_zero_of_forall L2 a b (fun p hp => hm2 p (List.mem_append_right _ hp))]
  · intro h p _
    exact beq_iff_eq.mpr (h _ _)

theorem eval11_append (L1 L2 : Laur2) : eval11 (L1 ++ L2) = eval11 L1 + eval11 L2 := by
  induction L1 with
  | nil => simp [eval11]
  | cons p L ih =>
    show p.2 + eval11 (L ++ L2) = (p.2 + eval11 L) + eval11 L2
    rw [ih, add_assoc]

theorem eval11_neg (L : Laur2) : eval11 (laurNeg L) = -eval11 L := by
  induction L with
  | nil => simp [eval11, laurNeg]
  | cons p L ih =>
    show -p.2 + eval11 (laurNeg L) = -(p.2 + eval11 L)
    rw [ih, neg_add]

theorem eval11_scale (a b c : Int) (L : Laur2) :
    eval11 (List.map (fun r => ((a + r.1.1, b + r.1.2), c * r.2)) L) = c * eval11 L := by
  induction L with
  | nil => simp [eval11]
  | cons q L ih =>
    show c * q.2 + eval11 (List.map (fun r => ((a + r.1.1, b + r.1.2), c * r.2)) L) = c * (q.2 + eval11 L)
    rw [ih, mul_add]

theorem eval11_mul (L1 L2 : Laur2) : eval11 (laurMul L1 L2) = eval11 L1 * eval11 L2 := by
  induction L1 with
  | nil => simp [eval11, laurMul]
  | cons p L ih =>
    rw [laurMul_cons, eval11_append, eval11_scale, ih]
    exact (add_mul p.2 (eval11 L) (eval11 L2)).symm

theorem eval11_add (A B : Laur2) : eval11 (laurAdd A B) = eval11 A + eval11 B := eval11_append A B

theorem eval11_sub (A B : Laur2) : eval11 (laurSub A B) = eval11 A - eval11 B := by
  show eval11 (A ++ laurNeg B) = _
  rw [eval11_append, eval11_neg, sub_eq_add_neg]

theorem eval11_one : eval11 laurOne = 1 := by decide

theorem eval11_eq (L : Laur2) : eval11 L = (sem L).coeff.sum (fun _ c => c) := by
  induction L with
  | nil => simp [eval11, sem]
  | cons p L ih =>
    show p.2 + eval11 L = (AddMonoidAlgebra.single p.1 p.2 + sem L).coeff.sum (fun _ c => c)
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, ih]

theorem eval11_congr {L1 L2 : Laur2} (h : laurEq L1 L2) : eval11 L1 = eval11 L2 := by
  rw [eval11_eq, eval11_eq, (laurEq_iff L1 L2).mp h]

theorem a2Var_eq (m : Int) (r : Nat) (hr : r < 5) (h : (m - 1) % 5 = (r : Int)) :
    a2Var m = a2Cycle ⟨r, hr⟩ := by
  have key : ((m - 1) % 5).toNat % 5 = r := by
    rw [h, Int.toNat_natCast, Nat.mod_eq_of_lt hr]
  simp only [a2Var, key]

set_option maxRecDepth 8192 in
theorem part3a (m : Int) : a2Var (m + 5) = a2Var m ∧
    laurEq (laurMul (a2Var (m - 1)) (a2Var (m + 1))) (laurAdd (a2Var m) laurOne) := by
  constructor
  · have h : (m + 5 - 1) % 5 = (m - 1) % 5 := by omega
    simp only [a2Var, h]
  · have h5 : (m - 1) % 5 = 0 ∨ (m - 1) % 5 = 1 ∨ (m - 1) % 5 = 2 ∨ (m - 1) % 5 = 3 ∨
        (m - 1) % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h
    · rw [a2Var_eq (m - 1) 4 (by norm_num) (by omega), a2Var_eq (m + 1) 1 (by norm_num) (by omega),
        a2Var_eq m 0 (by norm_num) (by omega)]
      exact (laurEqBool_iff _ _).mp (by decide)
    · rw [a2Var_eq (m - 1) 0 (by norm_num) (by omega), a2Var_eq (m + 1) 2 (by norm_num) (by omega),
        a2Var_eq m 1 (by norm_num) (by omega)]
      exact (laurEqBool_iff _ _).mp (by decide)
    · rw [a2Var_eq (m - 1) 1 (by norm_num) (by omega), a2Var_eq (m + 1) 3 (by norm_num) (by omega),
        a2Var_eq m 2 (by norm_num) (by omega)]
      exact (laurEqBool_iff _ _).mp (by decide)
    · rw [a2Var_eq (m - 1) 2 (by norm_num) (by omega), a2Var_eq (m + 1) 4 (by norm_num) (by omega),
        a2Var_eq m 3 (by norm_num) (by omega)]
      exact (laurEqBool_iff _ _).mp (by decide)
    · rw [a2Var_eq (m - 1) 3 (by norm_num) (by omega), a2Var_eq (m + 1) 0 (by norm_num) (by omega),
        a2Var_eq m 4 (by norm_num) (by omega)]
      exact (laurEqBool_iff _ _).mp (by decide)

theorem part3b (L : Laur2) : decideA2 L = true ↔ ∃ m : Int, laurEq L (a2Var m) := by
  unfold decideA2
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨_, (laurEqBool_iff _ _).mp hk⟩
  · rintro ⟨m, hm⟩
    have hlt : ((m - 1) % 5).toNat < 5 := by omega
    have e : a2Var (((((m - 1) % 5).toNat : Nat) : Int) + 1) = a2Var m :=
      (a2Var_eq _ _ hlt (by omega)).trans (a2Var_eq m _ hlt (by omega)).symm
    have key : laurEq L (a2Var (Int.ofNat ((m - 1) % 5).toNat + 1)) := by
      show laurEq L (a2Var (((((m - 1) % 5).toNat : Nat) : Int) + 1))
      rw [e]
      exact hm
    exact ⟨((m - 1) % 5).toNat, List.mem_range.mpr hlt, (laurEqBool_iff _ _).mpr key⟩

theorem kron_inv {R : Type*} [CommRing R] (T : R) (u : Nat → R)
    (hrec : ∀ n, u (n + 2) = T * u (n + 1) - u n)
    (h0 : u 0 * u 2 = u 1 * u 1 + 1) :
    ∀ n, u n * u (n + 2) = u (n + 1) * u (n + 1) + 1 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    show u (n + 1) * u (n + 3) = u (n + 2) * u (n + 2) + 1
    have h3 : u (n + 3) = T * u (n + 2) - u (n + 1) := hrec (n + 1)
    have h2 : u (n + 2) = T * u (n + 1) - u n := hrec n
    linear_combination u (n + 1) * h3 - u (n + 2) * h2 + ih

theorem kronPos_rec (n : Nat) :
    sem (kronPos (n + 2)) = sem laurKronT * sem (kronPos (n + 1)) - sem (kronPos n) := by
  show sem (laurSub (laurMul laurKronT (kronPos (n + 1))) (kronPos n)) = _
  rw [sem_sub, sem_mul]

theorem kronNeg_rec (n : Nat) :
    sem (kronNeg (n + 2)) = sem laurKronT * sem (kronNeg (n + 1)) - sem (kronNeg n) := by
  show sem (laurSub (laurMul laurKronT (kronNeg (n + 1))) (kronNeg n)) = _
  rw [sem_sub, sem_mul]

theorem sem_of_bool {A B C : Laur2}
    (h : laurEqBool (laurMul A B) (laurAdd (laurMul C C) laurOne) = true) :
    sem A * sem B = sem C * sem C + 1 := by
  have h2 := (laurEq_iff _ _).mp ((laurEqBool_iff _ _).mp h)
  rw [sem_mul, sem_add, sem_mul, sem_one] at h2
  exact h2

set_option maxRecDepth 8192 in
theorem kronPos_base : sem (kronPos 0) * sem (kronPos 2) = sem (kronPos 1) * sem (kronPos 1) + 1 :=
  sem_of_bool (by decide)

set_option maxRecDepth 8192 in
theorem kronNeg_base : sem (kronNeg 0) * sem (kronNeg 2) = sem (kronNeg 1) * sem (kronNeg 1) + 1 :=
  sem_of_bool (by decide)

set_option maxRecDepth 8192 in
theorem kronMid_base : sem (kronNeg 2) * sem (kronPos 1) = sem (kronPos 0) * sem (kronPos 0) + 1 :=
  sem_of_bool (by decide)

theorem kronPos_inv (n : Nat) :
    sem (kronPos n) * sem (kronPos (n + 2)) = sem (kronPos (n + 1)) * sem (kronPos (n + 1)) + 1 :=
  kron_inv (sem laurKronT) (fun n => sem (kronPos n)) kronPos_rec kronPos_base n

theorem kronNeg_inv (n : Nat) :
    sem (kronNeg n) * sem (kronNeg (n + 2)) = sem (kronNeg (n + 1)) * sem (kronNeg (n + 1)) + 1 :=
  kron_inv (sem laurKronT) (fun n => sem (kronNeg n)) kronNeg_rec kronNeg_base n

theorem kronVar_pos (m : Int) (n : Nat) (h : m = (n : Int) + 1) : kronVar m = kronPos n := by
  subst h
  rfl

theorem kronVar_neg (m : Int) (n : Nat) (h : m = -(n : Int)) : kronVar m = kronNeg (n + 2) := by
  subst h
  cases n <;> rfl

theorem part4a (m : Int) : laurEq (laurMul (kronVar (m - 1)) (kronVar (m + 1)))
    (laurAdd (laurMul (kronVar m) (kronVar m)) laurOne) := by
  rw [laurEq_iff, sem_mul, sem_add, sem_mul, sem_one]
  by_cases h : m ≤ 0
  · have e1 : kronVar (m - 1) = kronNeg ((-m).toNat + 3) := kronVar_neg _ ((-m).toNat + 1) (by omega)
    have e3 : kronVar m = kronNeg ((-m).toNat + 2) := kronVar_neg _ (-m).toNat (by omega)
    have e2 : kronVar (m + 1) = kronNeg ((-m).toNat + 1) := by
      by_cases h0 : m = 0
      · subst h0
        rfl
      · have e : (-m).toNat = ((-m).toNat - 1) + 1 := by omega
        rw [e]
        exact kronVar_neg _ ((-m).toNat - 1) (by omega)
    rw [e1, e2, e3]
    have key : sem (kronNeg ((-m).toNat + 1)) * sem (kronNeg ((-m).toNat + 3)) =
        sem (kronNeg ((-m).toNat + 2)) * sem (kronNeg ((-m).toNat + 2)) + 1 := kronNeg_inv ((-m).toNat + 1)
    exact (mul_comm _ _).trans key
  · by_cases h1 : m = 1
    · subst h1
      exact kronMid_base
    · have e1 : kronVar (m - 1) = kronPos ((m - 2).toNat) := kronVar_pos _ _ (by omega)
      have e2 : kronVar (m + 1) = kronPos ((m - 2).toNat + 2) := kronVar_pos _ _ (by omega)
      have e3 : kronVar m = kronPos ((m - 2).toNat + 1) := kronVar_pos _ _ (by omega)
      rw [e1, e2, e3]
      exact kronPos_inv _

theorem eval_kronT : eval11 laurKronT = 3 := by decide

theorem eval_kronPos_rec (n : Nat) :
    eval11 (kronPos (n + 2)) = 3 * eval11 (kronPos (n + 1)) - eval11 (kronPos n) := by
  show eval11 (laurSub (laurMul laurKronT (kronPos (n + 1))) (kronPos n)) = _
  rw [eval11_sub, eval11_mul, eval_kronT]

theorem eval_kronNeg_rec (n : Nat) :
    eval11 (kronNeg (n + 2)) = 3 * eval11 (kronNeg (n + 1)) - eval11 (kronNeg n) := by
  show eval11 (laurSub (laurMul laurKronT (kronNeg (n + 1))) (kronNeg n)) = _
  rw [eval11_sub, eval11_mul, eval_kronT]

theorem ePos_mono (n : Nat) :
    1 ≤ eval11 (kronPos n) ∧ eval11 (kronPos n) ≤ eval11 (kronPos (n + 1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hr := eval_kronPos_rec n
    have i1 := ih.1
    have i2 := ih.2
    refine ⟨by omega, ?_⟩
    show eval11 (kronPos (n + 1)) ≤ eval11 (kronPos (n + 2))
    omega

theorem eNeg_mono (n : Nat) :
    1 ≤ eval11 (kronNeg n) ∧ eval11 (kronNeg n) ≤ eval11 (kronNeg (n + 1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hr := eval_kronNeg_rec n
    have i1 := ih.1
    have i2 := ih.2
    refine ⟨by omega, ?_⟩
    show eval11 (kronNeg (n + 1)) ≤ eval11 (kronNeg (n + 2))
    omega

theorem ePos_strict (n : Nat) : eval11 (kronPos (n + 1)) < eval11 (kronPos (n + 2)) := by
  have h := ePos_mono n
  have i1 := h.1
  have i2 := h.2
  have hr := eval_kronPos_rec n
  omega

theorem part4b (i j : Nat) (hij : i ≠ j) :
    ¬ laurEq (kronVar (Int.ofNat i + 2)) (kronVar (Int.ofNat j + 2)) := by
  intro h
  have hi : kronVar (Int.ofNat i + 2) = kronPos (i + 1) := kronVar_pos _ (i + 1) rfl
  have hj : kronVar (Int.ofNat j + 2) = kronPos (j + 1) := kronVar_pos _ (j + 1) rfl
  rw [hi, hj] at h
  have he := eval11_congr h
  have hs : StrictMono (fun t : Nat => eval11 (kronPos (t + 1))) :=
    strictMono_nat_of_lt_succ (fun n => ePos_strict n)
  exact hij (hs.injective he)

theorem step_lemma (b : Nat) (hb : 2 ≤ b) (x y z : Int) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxy : x < y)
    (h : x * z = y ^ b + 1) : y < z := by
  by_contra hc
  have hzy : z ≤ y := not_lt.mp hc
  have h1 : y * y ≤ y ^ b := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hy hb
  have a1 : x * z ≤ x * y := mul_le_mul_of_nonneg_left hzy (by omega)
  have a2 : x * y < y * y := mul_lt_mul_of_pos_right hxy (by omega)
  linarith

theorem part5 (b : Nat) (v : Int → Int) (hb : 2 ≤ b) (h1 : v 1 = 1) (h2 : v 2 = 1)
    (hpos : ∀ m : Int, 1 ≤ v m) (hrec : ∀ m : Int, v (m - 1) * v (m + 1) = (v m) ^ b + 1) :
    (∀ k : Nat, v (Int.ofNat k + 2) < v (Int.ofNat k + 3) ∧ Int.ofNat k + 1 ≤ v (Int.ofNat k + 2)) ∧
    (∀ k : Nat, v (1 - Int.ofNat k) < v (-(Int.ofNat k)) ∧ Int.ofNat k + 1 ≤ v (1 - Int.ofNat k)) ∧
    (∀ (m N : Int), v m = N → 1 - N ≤ m ∧ m ≤ N + 2) := by
  have fwd : ∀ (k : Nat) (m : Int), m = (k : Int) + 2 → v m < v (m + 1) ∧ (k : Int) + 1 ≤ v m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm2 : m = 2 := by omega
      subst hm2
      have hr := hrec 2
      have e1 : (2 : Int) - 1 = 1 := by norm_num
      rw [e1, h1, h2, one_pow, one_mul] at hr
      rw [h2, hr]
      constructor <;> norm_num
    | succ k ih =>
      intro m hm
      have ih2 := ih (m - 1) (by omega)
      have e : m - 1 + 1 = m := by ring
      rw [e] at ih2
      have hlt := step_lemma b hb _ _ _ (hpos _) (hpos _) ih2.1 (hrec m)
      refine ⟨hlt, ?_⟩
      have h3 := ih2.1
      have h4 := ih2.2
      omega
  have bwd : ∀ (k : Nat) (m : Int), m = 1 - (k : Int) → v m < v (m - 1) ∧ (k : Int) + 1 ≤ v m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm1 : m = 1 := by omega
      subst hm1
      have hr := hrec 1
      have e1 : (1 : Int) + 1 = 2 := by norm_num
      rw [e1, h1, h2, one_pow, mul_one] at hr
      rw [h1, hr]
      constructor <;> norm_num
    | succ k ih =>
      intro m hm
      have ih2 := ih (m + 1) (by omega)
      have e : m + 1 - 1 = m := by ring
      rw [e] at ih2
      have hr := hrec m
      rw [mul_comm] at hr
      have hlt := step_lemma b hb _ _ _ (hpos _) (hpos _) ih2.1 hr
      refine ⟨hlt, ?_⟩
      have h3 := ih2.1
      have h4 := ih2.2
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h := fwd k (Int.ofNat k + 2) rfl
    have e : Int.ofNat k + 2 + 1 = Int.ofNat k + 3 := by ring
    rw [e] at h
    exact h
  · intro k
    have h := bwd k (1 - Int.ofNat k) rfl
    have e : 1 - Int.ofNat k - 1 = -(Int.ofNat k) := by ring
    rw [e] at h
    exact h
  · intro m N hN
    subst hN
    have hp := hpos m
    by_cases h : 2 ≤ m
    · have h3 := (fwd (m - 2).toNat m (by omega)).2
      omega
    · have h3 := (bwd (1 - m).toNat m (by omega)).2
      omega

theorem eval_kronVar_ge (m : Int) : 1 ≤ eval11 (kronVar m) := by
  by_cases h : 1 ≤ m
  · rw [kronVar_pos m (m - 1).toNat (by omega)]
    exact (ePos_mono _).1
  · rw [kronVar_neg m (-m).toNat (by omega)]
    exact (eNeg_mono _).1

theorem eval_kronVar_rec (m : Int) :
    eval11 (kronVar (m - 1)) * eval11 (kronVar (m + 1)) = (eval11 (kronVar m)) ^ 2 + 1 := by
  have h := eval11_congr (part4a m)
  rw [eval11_mul, eval11_add, eval11_mul, eval11_one] at h
  rw [pow_two]
  exact h

theorem part4c (L : Laur2) : decideKronecker L = true ↔ ∃ m : Int, laurEq L (kronVar m) := by
  show (List.range (2 * (eval11 L).toNat + 4)).any
      (fun k => laurEqBool L (kronVar (Int.ofNat k - Int.ofNat (eval11 L).toNat - 1))) = true ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨_, (laurEqBool_iff _ _).mp hk⟩
  · rintro ⟨m, hm⟩
    have he : eval11 L = eval11 (kronVar m) := eval11_congr hm
    have hv := part5 2 (fun t => eval11 (kronVar t)) le_rfl (by decide) (by decide)
      eval_kronVar_ge eval_kronVar_rec
    have hbound : 1 - eval11 (kronVar m) ≤ m ∧ m ≤ eval11 (kronVar m) + 2 := hv.2.2 m _ rfl
    have hp := eval_kronVar_ge m
    have b1 := hbound.1
    have b2 := hbound.2
    have hlt : (m + (((eval11 L).toNat : Nat) : Int) + 1).toNat < 2 * (eval11 L).toNat + 4 := by omega
    have e : (((m + (((eval11 L).toNat : Nat) : Int) + 1).toNat : Nat) : Int) -
        (((eval11 L).toNat : Nat) : Int) - 1 = m := by omega
    have key : laurEq L (kronVar (Int.ofNat (m + (((eval11 L).toNat : Nat) : Int) + 1).toNat -
        Int.ofNat (eval11 L).toNat - 1)) := by
      show laurEq L (kronVar ((((m + (((eval11 L).toNat : Nat) : Int) + 1).toNat : Nat) : Int) -
        (((eval11 L).toNat : Nat) : Int) - 1))
      rw [e]
      exact hm
    exact ⟨(m + (((eval11 L).toNat : Nat) : Int) + 1).toNat, List.mem_range.mpr hlt,
      (laurEqBool_iff _ _).mpr key⟩

end OMA.S_mo_271192

theorem OMA.solution : type_of% @OMA.S_mo_271192.main :=
  ⟨fun n B k hB => OMA.S_mo_271192.part1 n B k hB,
   fun L1 L2 => ⟨OMA.S_mo_271192.laurEqBool_iff L1 L2, OMA.S_mo_271192.eval11_congr⟩,
   ⟨OMA.S_mo_271192.part3a, OMA.S_mo_271192.part3b⟩,
   ⟨OMA.S_mo_271192.part4a, OMA.S_mo_271192.part4b, OMA.S_mo_271192.part4c⟩,
   OMA.S_mo_271192.part5⟩
