import OMAStatements.S_mo_177645

namespace OMA.P_mo_177645

open OMA.S_mo_177645

/-! ### 1. Field & `finSum` helpers -/

private lemma k_add_left_cancel (K : CharZeroFieldData) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add_cancel, K.zero_add, K.zero_add] at h1
  exact h1

private lemma k_add4 (K : CharZeroFieldData) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

private lemma k_add_neg_cancel (K : CharZeroFieldData) (a : K.Carrier) :
    K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.neg_add_cancel]

private lemma k_neg_zero (K : CharZeroFieldData) : K.neg K.zero = K.zero := by
  have h := K.neg_add_cancel K.zero
  rw [K.add_zero] at h; exact h

private lemma k_neg_neg (K : CharZeroFieldData) (a : K.Carrier) : K.neg (K.neg a) = a := by
  apply k_add_left_cancel K (a := K.neg a)
  rw [k_add_neg_cancel, K.neg_add_cancel]

private lemma k_neg_add (K : CharZeroFieldData) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply k_add_left_cancel K (a := K.add a b)
  rw [k_add_neg_cancel, K.add_assoc, ← K.add_assoc b (K.neg a), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a) b (K.neg b), k_add_neg_cancel, K.add_zero, k_add_neg_cancel]

private lemma k_mul_zero (K : CharZeroFieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.add_zero]
  apply k_add_left_cancel K (a := K.mul a K.zero)
  rw [K.add_zero, h]

private lemma k_zero_mul (K : CharZeroFieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, k_mul_zero]

private lemma k_mul_neg (K : CharZeroFieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply k_add_left_cancel K (a := K.mul a b)
  rw [← K.left_distrib, k_add_neg_cancel, k_mul_zero, k_add_neg_cancel]

private lemma k_neg_mul (K : CharZeroFieldData) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg, K.mul_comm]

private lemma k_two_ne_zero (K : CharZeroFieldData) : K.add K.one K.one ≠ K.zero := by
  have h := K.nat_ne_zero 1
  simp only [ofNatAux, K.zero_add] at h
  exact h

private lemma k_eq_zero_of_add_self (K : CharZeroFieldData) {a : K.Carrier}
    (h : K.add a a = K.zero) : a = K.zero := by
  have h2 : K.mul (K.add K.one K.one) a = K.zero := by
    rw [K.right_distrib, K.one_mul, h]
  have h3 := congrArg (K.mul (K.inv (K.add K.one K.one))) h2
  rw [← K.mul_assoc, K.mul_comm (K.inv _), K.mul_inv_cancel _ (k_two_ne_zero K),
      K.one_mul, k_mul_zero] at h3
  exact h3

private lemma k_mul_eq_zero_left (K : CharZeroFieldData) {a b : K.Carrier}
    (ha : a ≠ K.zero) (h : K.mul a b = K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, K.mul_comm (K.inv a), K.mul_inv_cancel a ha, K.one_mul, k_mul_zero] at h1
  exact h1

private lemma k_ofNat_add (K : CharZeroFieldData) (a b : Nat) :
    ofNatAux K.zero K.one K.add (a + b) =
      K.add (ofNatAux K.zero K.one K.add a) (ofNatAux K.zero K.one K.add b) := by
  induction b with
  | zero => simp [ofNatAux, K.add_zero]
  | succ b ih => rw [Nat.add_succ, ofNatAux, ih, ofNatAux, K.add_assoc]

private lemma k_ofNat_mul (K : CharZeroFieldData) (a b : Nat) :
    ofNatAux K.zero K.one K.add (a * b) =
      K.mul (ofNatAux K.zero K.one K.add a) (ofNatAux K.zero K.one K.add b) := by
  induction b with
  | zero => simp [ofNatAux, k_mul_zero]
  | succ b ih =>
      rw [Nat.mul_succ, k_ofNat_add, ih, ofNatAux, K.left_distrib, K.mul_one]

private lemma finSum_congr (K : CharZeroFieldData) (f g : Nat → K.Carrier) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : finSum K f n = finSum K g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma finSum_zero (K : CharZeroFieldData) (f : Nat → K.Carrier) (n : Nat)
    (h : ∀ i, i < n → f i = K.zero) : finSum K f n = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), K.add_zero]

private lemma finSum_add (K : CharZeroFieldData) (f g : Nat → K.Carrier) (n : Nat) :
    finSum K (fun i => K.add (f i) (g i)) n = K.add (finSum K f n) (finSum K g n) := by
  induction n with
  | zero => exact (K.add_zero K.zero).symm
  | succ n ih =>
      simp only [finSum, ih]
      rw [K.add_assoc, ← K.add_assoc (finSum K g n) (f n), K.add_comm (finSum K g n) (f n),
          K.add_assoc, ← K.add_assoc]

private lemma finSum_mul_left (K : CharZeroFieldData) (c : K.Carrier) (f : Nat → K.Carrier) (n : Nat) :
    K.mul c (finSum K f n) = finSum K (fun i => K.mul c (f i)) n := by
  induction n with
  | zero => exact k_mul_zero K c
  | succ n ih => simp only [finSum, K.left_distrib, ih]

private lemma finSum_mul_right (K : CharZeroFieldData) (f : Nat → K.Carrier) (c : K.Carrier) (n : Nat) :
    K.mul (finSum K f n) c = finSum K (fun i => K.mul (f i) c) n := by
  induction n with
  | zero => exact k_zero_mul K c
  | succ n ih => simp only [finSum, K.right_distrib, ih]

private lemma finSum_succ_first (K : CharZeroFieldData) (f : Nat → K.Carrier) (n : Nat) :
    finSum K f (n + 1) = K.add (f 0) (finSum K (fun i => f (i + 1)) n) := by
  induction n with
  | zero => simp [finSum, K.zero_add, K.add_zero]
  | succ n ih =>
      change K.add (finSum K f (n + 1)) (f (n + 1)) =
        K.add (f 0) (K.add (finSum K (fun i => f (i + 1)) n) (f (n + 1)))
      rw [ih, K.add_assoc]

private lemma finSum_rev (K : CharZeroFieldData) (f : Nat → K.Carrier) (n : Nat) :
    finSum K (fun i => f (n - i)) (n + 1) = finSum K f (n + 1) := by
  induction n generalizing f with
  | zero => simp [finSum]
  | succ n ih =>
      rw [finSum_succ_first K (fun i => f (n + 1 - i)) (n + 1)]
      simp only [Nat.sub_zero]
      have h1 : finSum K (fun i => f (n + 1 - (i + 1))) (n + 1) =
          finSum K (fun i => f (n - i)) (n + 1) := by
        apply finSum_congr; intro i _; congr 1; omega
      rw [h1, ih f, K.add_comm]
      rfl

private lemma finSum_swap (K : CharZeroFieldData) (f : Nat → Nat → K.Carrier) (m n : Nat) :
    finSum K (fun i => finSum K (fun j => f i j) n) m =
      finSum K (fun j => finSum K (fun i => f i j) m) n := by
  induction m with
  | zero => simp only [finSum]; exact (finSum_zero K _ n (fun _ _ => rfl)).symm
  | succ m ih =>
      simp only [finSum, ih, ← finSum_add]

private lemma finSum_triangle (K : CharZeroFieldData) (f : Nat → Nat → K.Carrier) (n : Nat) :
    finSum K (fun i => finSum K (fun j => f i j) (i + 1)) (n + 1) =
      finSum K (fun j => finSum K (fun k => f (j + k) j) (n - j + 1)) (n + 1) := by
  induction n generalizing f with
  | zero => simp [finSum]
  | succ n ih =>
      change K.add (finSum K (fun i => finSum K (fun j => f i j) (i + 1)) (n + 1))
          (finSum K (fun j => f (n + 1) j) (n + 2)) =
        K.add (finSum K (fun j => finSum K (fun k => f (j + k) j) (n + 1 - j + 1)) (n + 1))
          (finSum K (fun k => f (n + 1 + k) (n + 1)) (n + 1 - (n + 1) + 1))
      rw [ih f]
      have h1 : finSum K (fun j => finSum K (fun k => f (j + k) j) (n + 1 - j + 1)) (n + 1) =
          finSum K (fun j => K.add (finSum K (fun k => f (j + k) j) (n - j + 1))
            (f (n + 1) j)) (n + 1) := by
        apply finSum_congr; intro j hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub]
        change K.add (finSum K (fun k => f (j + k) j) (n - j + 1)) (f (j + (n - j + 1)) j) = _
        have hadd : j + (n - j + 1) = n + 1 := by omega
        rw [hadd]
      rw [h1, finSum_add, Nat.sub_self]
      change K.add _ (K.add (finSum K (fun j => f (n + 1) j) (n + 1)) (f (n + 1) (n + 1))) =
        K.add (K.add _ _) (K.add K.zero (f (n + 1 + 0) (n + 1)))
      simp only [K.zero_add, Nat.add_zero]
      rw [K.add_assoc]

private lemma finSum_single (K : CharZeroFieldData) (f : Nat → K.Carrier) (n k : Nat)
    (hk : k < n) (h : ∀ i, i < n → i ≠ k → f i = K.zero) :
    finSum K f n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [finSum]
      by_cases hkn : k = n
      · subst hkn
        rw [finSum_zero K f k (fun i hi => h i (Nat.lt_succ_of_lt hi) (by omega)), K.zero_add]
      · rw [h n (Nat.lt_succ_self n) (Ne.symm hkn), K.add_zero]
        exact ih (by omega) (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne)

/-! ### 2. `IsCommAlg (poly1AlgOps K)` and `IsCommAlg (poly2AlgOps K)` -/

private lemma poly1_ext {K : CharZeroFieldData} {p q : Poly1 K}
    (h : ∀ n, p.1 n = q.1 n) : p = q :=
  Subtype.ext (funext h)

private lemma poly2_ext {K : CharZeroFieldData} {p q : Poly2 K}
    (h : ∀ i j, p.1 i j = q.1 i j) : p = q :=
  Subtype.ext (funext fun i => funext fun j => h i j)

private lemma isCommAlg_poly1 (K : CharZeroFieldData) : IsCommAlg (poly1AlgOps K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; apply poly1_ext; intro n; exact K.add_assoc _ _ _
  · intro a; apply poly1_ext; intro n; simp [poly1Add, poly1Const, K.zero_add]
  · intro a; apply poly1_ext; intro n; simp [poly1Add, poly1Const, K.add_zero]
  · intro a b; apply poly1_ext; intro n; exact K.add_comm _ _
  · intro a; apply poly1_ext; intro n; simp [poly1Add, poly1Neg, poly1Const, K.neg_add_cancel]
  · -- mul_assoc
    intro a b c; apply poly1_ext; intro n
    simp only [poly1Mul]
    have hlhs : finSum K (fun i => K.mul (finSum K (fun j => K.mul (a.1 j) (b.1 (i - j))) (i + 1)) (c.1 (n - i))) (n + 1) =
        finSum K (fun i => finSum K (fun j => K.mul (K.mul (a.1 j) (b.1 (i - j))) (c.1 (n - i))) (i + 1)) (n + 1) := by
      apply finSum_congr; intro i _; exact finSum_mul_right K _ _ _
    rw [hlhs, finSum_triangle]
    apply finSum_congr; intro j hj
    rw [finSum_mul_left]
    apply finSum_congr; intro k hk
    rw [K.mul_assoc]
    have h1 : j + k - j = k := by omega
    have h2 : n - (j + k) = n - j - k := by omega
    rw [h1, h2]
  · -- one_mul
    intro a; apply poly1_ext; intro n
    simp only [poly1Mul, poly1Const]
    rw [finSum_single K _ (n + 1) 0 (Nat.zero_lt_succ n) (fun i _ hi => by simp [hi, k_zero_mul])]
    simp [K.one_mul]
  · -- mul_one
    intro a; apply poly1_ext; intro n
    simp only [poly1Mul, poly1Const]
    rw [finSum_single K _ (n + 1) n (Nat.lt_succ_self n) (fun i hi hne => by
      have : n - i ≠ 0 := by omega
      simp [this, k_mul_zero])]
    simp [K.mul_one]
  · -- mul_comm
    intro a b; apply poly1_ext; intro n
    simp only [poly1Mul]
    rw [← finSum_rev K (fun i => K.mul (a.1 i) (b.1 (n - i))) n]
    apply finSum_congr; intro i hi
    rw [K.mul_comm]
    have hi' : n - (n - i) = i := by omega
    rw [hi']
  · -- left_distrib
    intro a b c; apply poly1_ext; intro n
    simp only [poly1Mul, poly1Add]
    rw [← finSum_add]
    apply finSum_congr; intro i _; exact K.left_distrib _ _ _
  · intro c a b; apply poly1_ext; intro n; exact K.left_distrib _ _ _
  · intro c d a; apply poly1_ext; intro n; exact K.right_distrib _ _ _
  · intro c d a; apply poly1_ext; intro n; exact K.mul_assoc _ _ _
  · intro a; apply poly1_ext; intro n; exact K.one_mul _
  · intro c a b; apply poly1_ext; intro n
    simp only [poly1Mul, poly1Smul]
    rw [finSum_mul_left]
    apply finSum_congr; intro i _; exact K.mul_assoc _ _ _

private lemma isCommAlg_poly2 (K : CharZeroFieldData) : IsCommAlg (poly2AlgOps K) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; apply poly2_ext; intro i j; exact K.add_assoc _ _ _
  · intro a; apply poly2_ext; intro i j; simp [poly2Add, poly2Const, K.zero_add]
  · intro a; apply poly2_ext; intro i j; simp [poly2Add, poly2Const, K.add_zero]
  · intro a b; apply poly2_ext; intro i j; exact K.add_comm _ _
  · intro a; apply poly2_ext; intro i j; simp [poly2Add, poly2Neg, poly2Const, K.neg_add_cancel]
  · -- mul_assoc
    intro p q r; apply poly2_ext; intro i j
    simp only [poly2Mul]
    have h1 : finSum K (fun a => finSum K (fun b =>
        K.mul (finSum K (fun u => finSum K (fun v => K.mul (p.1 u v) (q.1 (a - u) (b - v))) (b + 1)) (a + 1))
          (r.1 (i - a) (j - b))) (j + 1)) (i + 1) =
      finSum K (fun a => finSum K (fun u =>
        finSum K (fun b => finSum K (fun v =>
          K.mul (K.mul (p.1 u v) (q.1 (a - u) (b - v))) (r.1 (i - a) (j - b))) (b + 1)) (j + 1)) (a + 1)) (i + 1) := by
      apply finSum_congr; intro a _
      rw [← finSum_swap K (fun b u => finSum K (fun v =>
        K.mul (K.mul (p.1 u v) (q.1 (a - u) (b - v))) (r.1 (i - a) (j - b))) (b + 1)) (j + 1) (a + 1)]
      apply finSum_congr; intro b _
      rw [finSum_mul_right]
      apply finSum_congr; intro u _
      exact finSum_mul_right K _ _ _
    rw [h1, finSum_triangle]
    apply finSum_congr; intro u hu
    rw [finSum_swap]
    have h2 : finSum K (fun b => finSum K (fun v =>
        finSum K (fun k => K.mul (K.mul (p.1 u v) (q.1 (u + k - u) (b - v))) (r.1 (i - (u + k)) (j - b)))
          (i - u + 1)) (b + 1)) (j + 1) =
      finSum K (fun b => finSum K (fun v =>
        finSum K (fun k => K.mul (p.1 u v) (K.mul (q.1 k (b - v)) (r.1 (i - u - k) (j - b))))
          (i - u + 1)) (b + 1)) (j + 1) := by
      apply finSum_congr; intro b _
      apply finSum_congr; intro v _
      apply finSum_congr; intro k _
      have hq : u + k - u = k := by omega
      have hr : i - (u + k) = i - u - k := by omega
      rw [K.mul_assoc, hq, hr]
    have h3 : finSum K (fun k => finSum K (fun b => finSum K (fun v =>
        K.mul (K.mul (p.1 u v) (q.1 (u + k - u) (b - v))) (r.1 (i - (u + k)) (j - b))) (b + 1)) (j + 1)) (i - u + 1) =
      finSum K (fun b => finSum K (fun v => finSum K (fun k =>
        K.mul (K.mul (p.1 u v) (q.1 (u + k - u) (b - v))) (r.1 (i - (u + k)) (j - b))) (i - u + 1)) (b + 1)) (j + 1) := by
      rw [finSum_swap]
      apply finSum_congr; intro b _
      exact finSum_swap K _ _ _
    rw [← finSum_swap, h3, h2, finSum_triangle]
    apply finSum_congr; intro v hv
    rw [finSum_mul_left]
    rw [finSum_swap]
    apply finSum_congr; intro k _
    rw [finSum_mul_left]
    apply finSum_congr; intro l _
    have h1 : v + l - v = l := by omega
    have h2 : j - (v + l) = j - v - l := by omega
    rw [h1, h2]
  · -- one_mul
    intro p; apply poly2_ext; intro i j
    simp only [poly2Mul, poly2Const]
    rw [finSum_single K _ (i + 1) 0 (Nat.zero_lt_succ i) (fun a _ ha =>
      finSum_zero K _ (j + 1) (fun b _ => by simp [ha, k_zero_mul]))]
    rw [finSum_single K _ (j + 1) 0 (Nat.zero_lt_succ j) (fun b _ hb => by simp [hb, k_zero_mul])]
    simp [K.one_mul]
  · -- mul_one
    intro p; apply poly2_ext; intro i j
    simp only [poly2Mul, poly2Const]
    rw [finSum_single K _ (i + 1) i (Nat.lt_succ_self i) (fun a ha hne =>
      finSum_zero K _ (j + 1) (fun b _ => by
        have : i - a ≠ 0 := by omega
        simp [this, k_mul_zero]))]
    rw [finSum_single K _ (j + 1) j (Nat.lt_succ_self j) (fun b hb hne => by
      have : j - b ≠ 0 := by omega
      simp [this, k_mul_zero])]
    simp [K.mul_one]
  · -- mul_comm
    intro p q; apply poly2_ext; intro i j
    simp only [poly2Mul]
    rw [← finSum_rev K _ i]
    apply finSum_congr; intro a ha
    rw [← finSum_rev K _ j]
    apply finSum_congr; intro b hb
    rw [K.mul_comm]
    have ha' : i - (i - a) = a := by omega
    have hb' : j - (j - b) = b := by omega
    rw [ha', hb']
  · -- left_distrib
    intro p q r; apply poly2_ext; intro i j
    simp only [poly2Mul, poly2Add]
    rw [← finSum_add]
    apply finSum_congr; intro a _
    rw [← finSum_add]
    apply finSum_congr; intro b _; exact K.left_distrib _ _ _
  · intro c p q; apply poly2_ext; intro i j; exact K.left_distrib _ _ _
  · intro c d p; apply poly2_ext; intro i j; exact K.right_distrib _ _ _
  · intro c d p; apply poly2_ext; intro i j; exact K.mul_assoc _ _ _
  · intro p; apply poly2_ext; intro i j; exact K.one_mul _
  · intro c p q; apply poly2_ext; intro i j
    simp only [poly2Mul, poly2Smul]
    rw [finSum_mul_left]
    apply finSum_congr; intro a _
    rw [finSum_mul_left]
    apply finSum_congr; intro b _; exact K.mul_assoc _ _ _

/-! ### 3. Commutative `K`-algebra helpers & `IsLieAlg` for `sl₂(R)`, `b₂(R)`, `sl₂⁺` -/

private lemma alg_add_left_cancel {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← hR.1, ← hR.1, hR.2.2.2.2.1, hR.2.1, hR.2.1] at h1
  exact h1

private lemma alg_add_neg_cancel {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a : R.Carrier) : R.add a (R.neg a) = R.zero := by
  rw [hR.2.2.2.1, hR.2.2.2.2.1]

private lemma alg_neg_add {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a b : R.Carrier) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply alg_add_left_cancel hR (a := R.add a b)
  rw [alg_add_neg_cancel hR, hR.1, ← hR.1 b (R.neg a), hR.2.2.2.1 b (R.neg a),
      hR.1 (R.neg a) b (R.neg b), alg_add_neg_cancel hR, hR.2.2.1, alg_add_neg_cancel hR]

private lemma alg_right_distrib {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a b c : R.Carrier) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.2.2.1 c a, hR.2.2.2.2.2.2.2.2.1 c b]

private lemma alg_mul_zero {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← hR.2.2.2.2.2.2.2.2.2.1, hR.2.2.1]
  apply alg_add_left_cancel hR (a := R.mul a R.zero)
  rw [hR.2.2.1, h]

private lemma alg_mul_neg {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a b : R.Carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply alg_add_left_cancel hR (a := R.mul a b)
  rw [← hR.2.2.2.2.2.2.2.2.2.1, alg_add_neg_cancel hR, alg_mul_zero hR, alg_add_neg_cancel hR]

private lemma alg_neg_mul {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a b : R.Carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [hR.2.2.2.2.2.2.2.2.1, alg_mul_neg hR, hR.2.2.2.2.2.2.2.2.1]

private lemma alg_smul_neg {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (c : K.Carrier) (a : R.Carrier) : R.smul c (R.neg a) = R.neg (R.smul c a) := by
  have h0 : R.smul c R.zero = R.zero := by
    have h : R.add (R.smul c R.zero) (R.smul c R.zero) = R.smul c R.zero := by
      rw [← hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.1]
    apply alg_add_left_cancel hR (a := R.smul c R.zero)
    rw [hR.2.2.1, h]
  apply alg_add_left_cancel hR (a := R.smul c a)
  rw [← hR.2.2.2.2.2.2.2.2.2.2.1, alg_add_neg_cancel hR, h0, alg_add_neg_cancel hR]

private lemma alg_mul_smul {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (c : K.Carrier) (a b : R.Carrier) : R.mul a (R.smul c b) = R.smul c (R.mul a b) := by
  rw [hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hR.2.2.2.2.2.2.2.2.1]

private lemma alg_add4 {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [hR.1, ← hR.1 b c d, hR.2.2.2.1 b c, hR.1 c b d, ← hR.1]

private lemma alg_cancel_pair {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a b : R.Carrier) :
    R.add (R.add a (R.neg b)) (R.add b (R.neg a)) = R.zero := by
  rw [hR.2.2.2.1 b (R.neg a), alg_add4 hR, alg_add_neg_cancel hR, hR.2.2.2.2.1, hR.2.2.1]

private lemma alg_jacobi_helper {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (a b c d e f : R.Carrier) :
    R.add (R.add (R.add a (R.neg b)) (R.add c (R.neg d)))
      (R.add (R.add b (R.neg c)) (R.add d (R.neg a))) = R.zero := by
  rw [alg_add4 hR (R.add a (R.neg b)) (R.add c (R.neg d)) (R.add b (R.neg c)) (R.add d (R.neg a))]
  have h1 : R.add (R.add a (R.neg b)) (R.add b (R.neg c)) = R.add a (R.neg c) := by
    rw [hR.1, ← hR.1 (R.neg b) b, hR.2.2.2.2.1, hR.2.1]
  have h2 : R.add (R.add c (R.neg d)) (R.add d (R.neg a)) = R.add c (R.neg a) := by
    rw [hR.1, ← hR.1 (R.neg d) d, hR.2.2.2.2.1, hR.2.1]
  rw [h1, h2, alg_cancel_pair hR]

private lemma alg_det_jacobi {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    (x1 x2 x3 y1 y2 y3 z1 z2 z3 : R.Carrier) :
    let m := R.mul
    let a := R.add
    let n := R.neg
    let br := fun (u1 u2 u3 v1 v2 v3 : R.Carrier) =>
      let da := a (m u2 v1) (n (m u1 v2))
      let db := a (m u1 v3) (n (m u3 v1))
      let dc := a (m u3 v2) (n (m u2 v3))
      (a da da, db, a dc dc)
    let xy := br x1 x2 x3 y1 y2 y3
    let yz := br y1 y2 y3 z1 z2 z3
    let zx := br z1 z2 z3 x1 x2 x3
    let t1 := br x1 x2 x3 yz.1 yz.2.1 yz.2.2
    let t2 := br y1 y2 y3 zx.1 zx.2.1 zx.2.2
    let t3 := br z1 z2 z3 xy.1 xy.2.1 xy.2.2
    a (a t1.1 t2.1) t3.1 = R.zero ∧
    a (a t1.2.1 t2.2.1) t3.2.1 = R.zero ∧
    a (a t1.2.2 t2.2.2) t3.2.2 = R.zero := by
  -- Use 2x2 traceless matrix representation: [[b, a], [c, -b]], where [X, Y] = XY - YX!
  -- Actually, even simpler: prove Jacobi for `2x2` matrices over R, and observe `sl2Ops R` is
  -- the commutator `[X, Y] = XY - YX` on traceless 2x2 matrices `[[b, a], [c, -b]]`!
  -- Wait: for `X = [[b1, a1], [c1, -b1]]`, `Y = [[b2, a2], [c2, -b2]]`:
  -- `(XY - YX)_{11} = b1 b2 + a1 c2 - (b2 b1 + a2 c1) = a1 c2 - c1 a2 = db`!
  -- `(XY - YX)_{12} = b1 a2 - a1 b2 - (b2 a1 - a2 b1) = 2(b1 a2 - a1 b2) = 2 da`!
  -- `(XY - YX)_{21} = c1 b2 - b1 c2 - (c2 b1 - b2 c1) = 2(c1 b2 - b1 c2) = 2 dc`!
  -- And for ANY associative ring M, `[X, [Y, Z]] + [Y, [Z, X]] + [Z, [X, Y]] = 0` in 3 lines!!
  let Mat := R.Carrier × R.Carrier × R.Carrier × R.Carrier
  let madd : Mat → Mat → Mat := fun u v =>
    (R.add u.1 v.1, R.add u.2.1 v.2.1, R.add u.2.2.1 v.2.2.1, R.add u.2.2.2 v.2.2.2)
  let mneg : Mat → Mat := fun u => (R.neg u.1, R.neg u.2.1, R.neg u.2.2.1, R.neg u.2.2.2)
  let mmul : Mat → Mat → Mat := fun u v =>
    (R.add (R.mul u.1 v.1) (R.mul u.2.1 v.2.2.1),
     R.add (R.mul u.1 v.2.1) (R.mul u.2.1 v.2.2.2),
     R.add (R.mul u.2.2.1 v.1) (R.mul u.2.2.2 v.2.2.1),
     R.add (R.mul u.2.2.1 v.2.1) (R.mul u.2.2.2 v.2.2.2))
  let mcomm : Mat → Mat → Mat := fun u v => madd (mmul u v) (mneg (mmul v u))
  have hm_assoc : ∀ u v w : Mat, mmul (mmul u v) w = mmul u (mmul v w) := by
    intro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩ ⟨w1, w2, w3, w4⟩
    simp only [mmul]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · simp only [alg_right_distrib hR, hR.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.1]
      exact alg_add4 hR _ _ _ _
  have hm_ldist : ∀ u v w : Mat, mmul u (madd v w) = madd (mmul u v) (mmul u w) := by
    intro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩ ⟨w1, w2, w3, w4⟩
    simp only [mmul, madd]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · simp only [hR.2.2.2.2.2.2.2.2.2.1]; exact alg_add4 hR _ _ _ _
  have hm_rdist : ∀ u v w : Mat, mmul (madd u v) w = madd (mmul u w) (mmul v w) := by
    intro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩ ⟨w1, w2, w3, w4⟩
    simp only [mmul, madd]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · simp only [alg_right_distrib hR]; exact alg_add4 hR _ _ _ _
  have hm_mul_neg : ∀ u v : Mat, mmul u (mneg v) = mneg (mmul u v) := by
    intro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    simp only [mmul, mneg, alg_mul_neg hR, alg_neg_add hR]
  have hm_neg_mul : ∀ u v : Mat, mmul (mneg u) v = mneg (mmul u v) := by
    intro ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
    simp only [mmul, mneg, alg_neg_mul hR, alg_neg_add hR]
  let embed : R.Carrier → R.Carrier → R.Carrier → Mat := fun a b c => (b, a, c, R.neg b)
  have hembed_br : ∀ u1 u2 u3 v1 v2 v3,
      let da := R.add (R.mul u2 v1) (R.neg (R.mul u1 v2))
      let db := R.add (R.mul u1 v3) (R.neg (R.mul u3 v1))
      let dc := R.add (R.mul u3 v2) (R.neg (R.mul u2 v3))
      embed (R.add da da) db (R.add dc dc) = mcomm (embed u1 u2 u3) (embed v1 v2 v3) := by
    intro u1 u2 u3 v1 v2 v3
    simp only [embed, mcomm, madd, mmul, mneg, alg_mul_neg hR, alg_neg_mul hR, alg_neg_add hR]
    have hnn : ∀ t : R.Carrier, R.neg (R.neg t) = t := fun t => by
      apply alg_add_left_cancel hR (a := R.neg t)
      rw [alg_add_neg_cancel hR, hR.2.2.2.2.1]
    simp only [hnn]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only
      rw [alg_add4 hR, hR.2.2.2.2.2.2.2.2.1 v2 u2, alg_add_neg_cancel hR, hR.2.1,
          hR.2.2.2.2.2.2.2.2.1 v1 u3]
    · dsimp only
      rw [alg_add4 hR, hR.2.2.2.2.2.2.2.2.1 v2 u1, hR.2.2.2.2.2.2.2.2.1 v1 u2,
          hR.2.2.2.1 (R.neg (R.mul u1 v2)) (R.mul u2 v1)]
      exact alg_add4 hR _ _ _ _
    · dsimp only
      rw [alg_add4 hR, hR.2.2.2.2.2.2.2.2.1 v3 u2, hR.2.2.2.2.2.2.2.2.1 v2 u3,
          hR.2.2.2.1 (R.neg (R.mul u2 v3)) (R.mul u3 v2)]
      exact alg_add4 hR _ _ _ _
    · dsimp only
      rw [alg_add4 hR, hR.2.2.2.2.2.2.2.2.1 v2 u2, alg_add_neg_cancel hR, hR.2.2.1,
          hR.2.2.2.2.2.2.2.2.1 v3 u1, hR.2.2.2.1 (R.mul u3 v1)]
  have hjac_mat : ∀ X Y Z : Mat,
      madd (madd (mcomm X (mcomm Y Z)) (mcomm Y (mcomm Z X))) (mcomm Z (mcomm X Y)) =
        (R.zero, R.zero, R.zero, R.zero) := by
    intro X Y Z
    have hcomp : ∀ U V W : Mat,
        mcomm U (mcomm V W) =
          madd (madd (mmul (mmul U V) W) (mneg (mmul (mmul U W) V)))
               (madd (mneg (mmul (mmul V W) U)) (mmul (mmul W V) U)) := by
      intro U V W
      simp only [mcomm, hm_ldist, hm_rdist, hm_mul_neg, hm_neg_mul, hm_assoc]
      have hnn : ∀ M : Mat, mneg (mneg M) = M := by
        intro ⟨a, b, c, d⟩; simp only [mneg]
        have hn : ∀ t : R.Carrier, R.neg (R.neg t) = t := fun t => by
          apply alg_add_left_cancel hR (a := R.neg t)
          rw [alg_add_neg_cancel hR, hR.2.2.2.2.1]
        simp [hn]
      have hna : ∀ M N : Mat, mneg (madd M N) = madd (mneg M) (mneg N) := by
        intro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩; simp only [mneg, madd, alg_neg_add hR]
      rw [hna, hnn]
    rw [hcomp X Y Z, hcomp Y Z X, hcomp Z X Y]
    -- Now every triple product appears once with + and once with -!
    have h6 : ∀ a b c d e f : R.Carrier,
        R.add (R.add (R.add (R.add a (R.neg b)) (R.add (R.neg c) d))
                     (R.add (R.add c (R.neg e)) (R.add (R.neg f) b)))
              (R.add (R.add f (R.neg d)) (R.add (R.neg a) e)) = R.zero := by
      intro a b c d e f
      have p1 : R.add (R.add (R.add a (R.neg b)) (R.add (R.neg c) d))
          (R.add (R.add c (R.neg e)) (R.add (R.neg f) b)) =
          R.add (R.add a (R.neg e)) (R.add d (R.neg f)) := by
        rw [hR.2.2.2.1 (R.add c (R.neg e)) (R.add (R.neg f) b)]
        rw [alg_add4 hR (R.add a (R.neg b)) (R.add (R.neg c) d) (R.add (R.neg f) b) (R.add c (R.neg e))]
        have h1 : R.add (R.add a (R.neg b)) (R.add (R.neg f) b) = R.add a (R.neg f) := by
          rw [hR.2.2.2.1 (R.neg f) b, hR.1 a (R.neg b), ← hR.1 (R.neg b) b, hR.2.2.2.2.1, hR.2.1]
        have h2 : R.add (R.add (R.neg c) d) (R.add c (R.neg e)) = R.add d (R.neg e) := by
          rw [hR.2.2.2.1 (R.neg c) d, hR.1 d (R.neg c), ← hR.1 (R.neg c) c, hR.2.2.2.2.1, hR.2.1]
        rw [h1, h2, alg_add4 hR a (R.neg f) d (R.neg e), hR.2.2.2.1 (R.neg f) (R.neg e),
            ← alg_add4 hR a (R.neg e) d (R.neg f)]
      rw [p1, hR.2.2.2.1 (R.add f (R.neg d)) (R.add (R.neg a) e),
          alg_add4 hR (R.add a (R.neg e)) (R.add d (R.neg f)) (R.add (R.neg a) e) (R.add f (R.neg d)),
          hR.2.2.2.1 (R.neg a) e, alg_cancel_pair hR a e, alg_cancel_pair hR d f, hR.2.2.1]
    simp only [madd, mneg]
    refine Prod.ext (h6 _ _ _ _ _ _) (Prod.ext (h6 _ _ _ _ _ _) (Prod.ext (h6 _ _ _ _ _ _) (h6 _ _ _ _ _ _)))
  have hJ := hjac_mat (embed x1 x2 x3) (embed y1 y2 y3) (embed z1 z2 z3)
  rw [← hembed_br y1 y2 y3 z1 z2 z3, ← hembed_br z1 z2 z3 x1 x2 x3, ← hembed_br x1 x2 x3 y1 y2 y3] at hJ
  rw [← hembed_br x1 x2 x3 _ _ _, ← hembed_br y1 y2 y3 _ _ _, ← hembed_br z1 z2 z3 _ _ _] at hJ
  simp only [madd, embed] at hJ
  exact ⟨congrArg (fun p => p.2.1) hJ, congrArg (fun p => p.1) hJ, congrArg (fun p => p.2.2.1) hJ⟩

private lemma isLieAlg_sl2_b2 {K : CharZeroFieldData} (R : CommAlgOps K) (hR : IsCommAlg R) :
    IsLieAlg (sl2Ops R) ∧ IsLieAlg (b2Ops R) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z; exact Prod.ext (hR.1 _ _ _) (Prod.ext (hR.1 _ _ _) (hR.1 _ _ _))
    · intro x; exact Prod.ext (hR.2.1 _) (Prod.ext (hR.2.1 _) (hR.2.1 _))
    · intro x; exact Prod.ext (hR.2.2.1 _) (Prod.ext (hR.2.2.1 _) (hR.2.2.1 _))
    · intro x y; exact Prod.ext (hR.2.2.2.1 _ _) (Prod.ext (hR.2.2.2.1 _ _) (hR.2.2.2.1 _ _))
    · intro x; exact Prod.ext (hR.2.2.2.2.1 _) (Prod.ext (hR.2.2.2.2.1 _) (hR.2.2.2.2.1 _))
    · intro c x y
      exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
        (Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _))
    · intro c d x
      exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
        (Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _))
    · intro c d x
      exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
        (Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _))
    · intro x
      exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _)
        (Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _) (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _))
    · intro x y z
      simp only [sl2Ops]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [alg_right_distrib hR, alg_neg_add hR]
        rw [alg_add4 hR (R.mul x.2.1 z.1) (R.mul y.2.1 z.1), alg_add4 hR]
      · simp only [alg_right_distrib hR, alg_neg_add hR]; exact alg_add4 hR _ _ _ _
      · simp only [alg_right_distrib hR, alg_neg_add hR]
        rw [alg_add4 hR (R.mul x.2.2 z.2.1) (R.mul y.2.2 z.2.1), alg_add4 hR]
    · intro c x y
      simp only [sl2Ops, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2, alg_smul_neg hR,
                 hR.2.2.2.2.2.2.2.2.2.2.1]
    · intro x y z
      simp only [sl2Ops]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [hR.2.2.2.2.2.2.2.2.2.1, alg_neg_add hR]
        rw [alg_add4 hR (R.mul x.2.1 y.1) (R.mul x.2.1 z.1), alg_add4 hR]
      · simp only [hR.2.2.2.2.2.2.2.2.2.1, alg_neg_add hR]; exact alg_add4 hR _ _ _ _
      · simp only [hR.2.2.2.2.2.2.2.2.2.1, alg_neg_add hR]
        rw [alg_add4 hR (R.mul x.2.2 y.2.1) (R.mul x.2.2 z.2.1), alg_add4 hR]
    · intro c x y
      simp only [sl2Ops, alg_mul_smul hR, alg_smul_neg hR, hR.2.2.2.2.2.2.2.2.2.2.1]
    · intro x
      simp only [sl2Ops]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [hR.2.2.2.2.2.2.2.2.1 x.1 x.2.1, alg_add_neg_cancel hR, hR.2.2.1]
      · rw [hR.2.2.2.2.2.2.2.2.1 x.2.2 x.1, alg_add_neg_cancel hR]
      · rw [hR.2.2.2.2.2.2.2.2.1 x.2.1 x.2.2, alg_add_neg_cancel hR, hR.2.2.1]
    · intro x y z
      have hj := alg_det_jacobi hR x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2
      exact Prod.ext hj.1 (Prod.ext hj.2.1 hj.2.2)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z; exact Prod.ext (hR.1 _ _ _) (hR.1 _ _ _)
    · intro x; exact Prod.ext (hR.2.1 _) (hR.2.1 _)
    · intro x; exact Prod.ext (hR.2.2.1 _) (hR.2.2.1 _)
    · intro x y; exact Prod.ext (hR.2.2.2.1 _ _) (hR.2.2.2.1 _ _)
    · intro x; exact Prod.ext (hR.2.2.2.2.1 _) (hR.2.2.2.2.1 _)
    · intro c x y
      exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
    · intro c d x
      exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
    · intro c d x
      exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _) (hR.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _)
    · intro x
      exact Prod.ext (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _) (hR.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _)
    · intro x y z
      simp only [b2Ops]
      refine Prod.ext ?_ (hR.2.2.1 _).symm
      simp only [alg_right_distrib hR, alg_neg_add hR]
      rw [alg_add4 hR (R.mul x.2 z.1) (R.mul y.2 z.1), alg_add4 hR]
    · intro c x y
      have h0 : R.smul c R.zero = R.zero := by
        have h : R.add (R.smul c R.zero) (R.smul c R.zero) = R.smul c R.zero := by
          rw [← hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.1]
        apply alg_add_left_cancel hR (a := R.smul c R.zero); rw [hR.2.2.1, h]
      simp only [b2Ops, hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2, alg_smul_neg hR,
                 hR.2.2.2.2.2.2.2.2.2.2.1, h0]
    · intro x y z
      simp only [b2Ops]
      refine Prod.ext ?_ (hR.2.2.1 _).symm
      simp only [hR.2.2.2.2.2.2.2.2.2.1, alg_neg_add hR]
      rw [alg_add4 hR (R.mul x.2 y.1) (R.mul x.2 z.1), alg_add4 hR]
    · intro c x y
      have h0 : R.smul c R.zero = R.zero := by
        have h : R.add (R.smul c R.zero) (R.smul c R.zero) = R.smul c R.zero := by
          rw [← hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.1]
        apply alg_add_left_cancel hR (a := R.smul c R.zero); rw [hR.2.2.1, h]
      simp only [b2Ops, alg_mul_smul hR, alg_smul_neg hR, hR.2.2.2.2.2.2.2.2.2.2.1, h0]
    · intro x
      simp only [b2Ops]
      refine Prod.ext ?_ rfl
      rw [hR.2.2.2.2.2.2.2.2.1 x.1 x.2, alg_add_neg_cancel hR, hR.2.2.1]
    · intro x y z
      have hj := alg_det_jacobi hR x.1 x.2 R.zero y.1 y.2 R.zero z.1 z.2 R.zero
      have h0 : ∀ u v : R.Carrier, R.add (R.mul u R.zero) (R.neg (R.mul R.zero v)) = R.zero := by
        intro u v
        rw [alg_mul_zero hR, hR.2.2.2.2.2.2.2.2.1 R.zero v, alg_mul_zero hR]
        have hnz : R.neg R.zero = R.zero := by
          have h := hR.2.2.2.2.1 R.zero; rw [hR.2.2.1] at h; exact h
        rw [hnz, hR.2.2.1]
      have hj1 := hj.1
      simp only [h0] at hj1
      exact Prod.ext hj1 (by simp only [b2Ops, hR.2.2.1])

private lemma isLieAlg_sl2Plus (K : CharZeroFieldData) : IsLieAlg (sl2PlusOps K) := by
  have hL := (isLieAlg_sl2_b2 (poly1AlgOps K) (isCommAlg_poly1 K)).1
  let emb : (sl2PlusOps K).Carrier → (sl2Ops (poly1AlgOps K)).Carrier := fun x => (x.1.1, x.2.1.1, x.2.2.1)
  have hemb_inj : ∀ x y, emb x = emb y → x = y := fun x y h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Prod.ext (Subtype.ext (congrArg (fun p => p.2.1) h))
        (Subtype.ext (congrArg (fun p => p.2.2) h)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; exact hemb_inj _ _ (hL.1 (emb x) (emb y) (emb z))
  · intro x; exact hemb_inj _ _ (hL.2.1 (emb x))
  · intro x; exact hemb_inj _ _ (hL.2.2.1 (emb x))
  · intro x y; exact hemb_inj _ _ (hL.2.2.2.1 (emb x) (emb y))
  · intro x; exact hemb_inj _ _ (hL.2.2.2.2.1 (emb x))
  · intro c x y; exact hemb_inj _ _ (hL.2.2.2.2.2.1 c (emb x) (emb y))
  · intro c d x; exact hemb_inj _ _ (hL.2.2.2.2.2.2.1 c d (emb x))
  · intro c d x; exact hemb_inj _ _ (hL.2.2.2.2.2.2.2.1 c d (emb x))
  · intro x; exact hemb_inj _ _ (hL.2.2.2.2.2.2.2.2.1 (emb x))
  · intro x y z; exact hemb_inj _ _ (hL.2.2.2.2.2.2.2.2.2.1 (emb x) (emb y) (emb z))
  · intro c x y; exact hemb_inj _ _ (hL.2.2.2.2.2.2.2.2.2.2.1 c (emb x) (emb y))
  · intro x y z; exact hemb_inj _ _ (hL.2.2.2.2.2.2.2.2.2.2.2.1 (emb x) (emb y) (emb z))
  · intro c x y; exact hemb_inj _ _ (hL.2.2.2.2.2.2.2.2.2.2.2.2.1 c (emb x) (emb y))
  · intro x; exact hemb_inj _ _ (hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (emb x))
  · intro x y z; exact hemb_inj _ _ (hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (emb x) (emb y) (emb z))

/-! ### 4. Failure of the Lie-Algebra Amalgam Decomposition (Conjuncts 5 & 6) -/

private def abelianKLie (K : CharZeroFieldData) : LieAlgOps K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  bracket _ _ := K.zero

private lemma isLieAlg_abelianK (K : CharZeroFieldData) : IsLieAlg (abelianKLie K) := by
  refine ⟨K.add_assoc, K.zero_add, K.add_zero, K.add_comm, K.neg_add_cancel,
    K.left_distrib, K.right_distrib, K.mul_assoc, K.one_mul,
    fun _ _ _ => (K.add_zero K.zero).symm,
    fun c _ _ => (k_mul_zero K c).symm,
    fun _ _ _ => (K.add_zero K.zero).symm,
    fun c _ _ => (k_mul_zero K c).symm,
    fun _ => rfl,
    fun _ _ _ => by simp [abelianKLie, K.add_zero]⟩

private def poly1X (K : CharZeroFieldData) : Poly1 K :=
  ⟨fun n => if n = 1 then K.one else K.zero,
   ⟨2, fun n hn => by dsimp; have hne : n ≠ 1 := (by omega); simp [hne]⟩⟩

private lemma not_pushout_sl2Poly (K : CharZeroFieldData) :
    ¬ IsLiePushout (b2InclSl2 K) (b2ConstIncl K) (sl2ConstIncl K) (b2PolyInclSl2Poly K) := by
  intro hP
  let Q := abelianKLie K
  let f₁ : (sl2Ops (baseAlgOps K)).Carrier → Q.Carrier := fun _ => K.zero
  let f₂ : (b2Ops (poly1AlgOps K)).Carrier → Q.Carrier := fun x => x.2.1 1
  have hf₁ : IsLieHom (L₁ := sl2Ops (baseAlgOps K)) (L₂ := Q) f₁ :=
    ⟨fun _ _ => (K.add_zero K.zero).symm, fun c _ => (k_mul_zero K c).symm, fun _ _ => rfl⟩
  have hf₂ : IsLieHom (L₁ := b2Ops (poly1AlgOps K)) (L₂ := Q) f₂ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hagree : ∀ a, f₁ (b2InclSl2 K a) = f₂ (b2ConstIncl K a) := fun _ => rfl
  rcases hP.2.2.2.2 Q f₁ f₂ (isLieAlg_abelianK K) hf₁ hf₂ hagree with ⟨h, hh, _, hf₂_eq, _⟩
  let x1 : (sl2Ops (poly1AlgOps K)).Carrier := (poly1X K, poly1Const K K.zero, poly1Const K K.zero)
  let x2 : (sl2Ops (poly1AlgOps K)).Carrier := (poly1Const K K.zero, poly1Const K K.zero, poly1Const K K.one)
  have hbr : (sl2Ops (poly1AlgOps K)).bracket x1 x2 = b2PolyInclSl2Poly K (poly1Const K K.zero, poly1X K) := by
    have hR := isCommAlg_poly1 K
    simp only [sl2Ops, b2PolyInclSl2Poly, x1, x2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply poly1_ext; intro n; simp [poly1Add, poly1Neg, poly1Mul, poly1Const, finSum_zero, k_zero_mul, k_mul_zero, k_neg_zero, K.add_zero]
    · apply poly1_ext; intro n
      have h1 : poly1Mul K (poly1X K) (poly1Const K K.one) = poly1X K := hR.2.2.2.2.2.2.2.1 (poly1X K)
      have h2 : poly1Mul K (poly1Const K K.zero) (poly1Const K K.zero) = poly1Const K K.zero :=
        alg_mul_zero hR (poly1Const K K.zero)
      rw [h1, h2]
      simp [poly1Add, poly1Neg, poly1Const, k_neg_zero, K.add_zero]
    · apply poly1_ext; intro n; simp [poly1Add, poly1Neg, poly1Mul, poly1Const, finSum_zero, k_zero_mul, k_mul_zero, k_neg_zero, K.add_zero]
  have h1 : h (b2PolyInclSl2Poly K (poly1Const K K.zero, poly1X K)) = K.one := by
    rw [hf₂_eq]; rfl
  have h2 : h ((sl2Ops (poly1AlgOps K)).bracket x1 x2) = K.zero := hh.2.2 x1 x2
  rw [hbr] at h2
  exact K.zero_ne_one (h2.symm.trans h1)

private lemma not_iso_pushout_sl2Poly (K : CharZeroFieldData)
    (P : LieAlgOps K)
    (ι₁ : (sl2Ops (baseAlgOps K)).Carrier → P.Carrier)
    (ι₂ : (b2Ops (poly1AlgOps K)).Carrier → P.Carrier)
    (Ψ : P.Carrier → (sl2Ops (poly1AlgOps K)).Carrier)
    (hP : IsLiePushout (b2InclSl2 K) (b2ConstIncl K) ι₁ ι₂)
    (hΨ : IsLieHom Ψ)
    (h1 : ∀ x, Ψ (ι₁ x) = sl2ConstIncl K x)
    (h2 : ∀ y, Ψ (ι₂ y) = b2PolyInclSl2Poly K y) :
    ¬ IsLieIso Ψ := by
  rintro ⟨_, Φ, hΦ, hΦΨ, hΨΦ⟩
  apply not_pushout_sl2Poly K
  have hAlg : IsLieAlg (sl2Ops (poly1AlgOps K)) := (isLieAlg_sl2_b2 (poly1AlgOps K) (isCommAlg_poly1 K)).1
  have hj1 : IsLieHom (sl2ConstIncl K) :=
    ⟨fun x y => by rw [← h1, ← h1, ← h1, hP.2.1.1, hΨ.1],
     fun c x => by rw [← h1, ← h1, hP.2.1.2.1, hΨ.2.1],
     fun x y => by rw [← h1, ← h1, ← h1, hP.2.1.2.2, hΨ.2.2]⟩
  have hj2 : IsLieHom (b2PolyInclSl2Poly K) :=
    ⟨fun x y => by rw [← h2, ← h2, ← h2, hP.2.2.1.1, hΨ.1],
     fun c x => by rw [← h2, ← h2, hP.2.2.1.2.1, hΨ.2.1],
     fun x y => by rw [← h2, ← h2, ← h2, hP.2.2.1.2.2, hΨ.2.2]⟩
  refine ⟨hAlg, hj1, hj2, fun a => by rw [← h1, ← h2, hP.2.2.2.1 a], ?_⟩
  intro Q f₁ f₂ hQ hf₁ hf₂ hagree
  rcases hP.2.2.2.2 Q f₁ f₂ hQ hf₁ hf₂ hagree with ⟨u, hu, hu1, hu2, huniq⟩
  refine ⟨fun s => u (Φ s),
    ⟨fun x y => by dsimp only; rw [hΦ.1, hu.1], fun c x => by dsimp only; rw [hΦ.2.1, hu.2.1],
     fun x y => by dsimp only; rw [hΦ.2.2, hu.2.2]⟩,
    fun b => by dsimp only; rw [← h1, hΦΨ, hu1],
    fun c => by dsimp only; rw [← h2, hΦΨ, hu2],
    fun u' hu' hu'1 hu'2 s => ?_⟩
  have hu'Ψ : IsLieHom (fun p => u' (Ψ p)) :=
    ⟨fun x y => by dsimp only; rw [hΨ.1, hu'.1], fun c x => by dsimp only; rw [hΨ.2.1, hu'.2.1],
     fun x y => by dsimp only; rw [hΨ.2.2, hu'.2.2]⟩
  have hcomp := huniq (fun p => u' (Ψ p)) hu'Ψ (fun b => by rw [h1, hu'1]) (fun c => by rw [h2, hu'2]) (Φ s)
  rw [hΨΦ] at hcomp
  exact hcomp

/-! ### 5. Chevalley-Eilenberg Cohomology of `sl₂(K)` (Conjuncts 7, 8, 9) -/

private lemma ce1_sl2_zero (K : CharZeroFieldData) (R : CommAlgOps K) (hR : IsCommAlg R)
    (β : (sl2Ops R).Carrier → K.Carrier) (hβ : IsCE1Cocycle (sl2Ops R) β)
    (x : (sl2Ops R).Carrier) : β x = K.zero := by
  have hneg0 : R.neg R.zero = R.zero := by
    have h := hR.2.2.2.2.1 R.zero; rw [hR.2.2.1] at h; exact h
  have hmul0l : ∀ a, R.mul R.zero a = R.zero := fun a => by
    rw [hR.2.2.2.2.2.2.2.2.1]; exact alg_mul_zero hR a
  have ha : β (x.1, R.zero, R.zero) = K.zero := by
    have hbr : (sl2Ops R).bracket (R.zero, R.one, R.zero) (x.1, R.zero, R.zero) =
        (R.add x.1 x.1, R.zero, R.zero) := by
      simp only [sl2Ops, hR.2.2.2.2.2.2.1, alg_mul_zero hR, hmul0l, hneg0, hR.2.2.1]
    have h0 := hβ.2 (R.zero, R.one, R.zero) (x.1, R.zero, R.zero)
    rw [hbr] at h0
    have hadd : (R.add x.1 x.1, R.zero, R.zero) =
        (sl2Ops R).add (x.1, R.zero, R.zero) (x.1, R.zero, R.zero) := by
      simp [sl2Ops, hR.2.2.1]
    rw [hadd, hβ.1.1] at h0
    exact k_eq_zero_of_add_self K h0
  have hb : β (R.zero, x.2.1, R.zero) = K.zero := by
    have hbr : (sl2Ops R).bracket (x.2.1, R.zero, R.zero) (R.zero, R.zero, R.one) =
        (R.zero, x.2.1, R.zero) := by
      simp only [sl2Ops, hR.2.2.2.2.2.2.2.1, alg_mul_zero hR, hmul0l, hneg0, hR.2.2.1]
    have h0 := hβ.2 (x.2.1, R.zero, R.zero) (R.zero, R.zero, R.one)
    rw [hbr] at h0; exact h0
  have hc : β (R.zero, R.zero, x.2.2) = K.zero := by
    have hbr : (sl2Ops R).bracket (R.zero, R.zero, x.2.2) (R.zero, R.one, R.zero) =
        (R.zero, R.zero, R.add x.2.2 x.2.2) := by
      simp only [sl2Ops, hR.2.2.2.2.2.2.2.1, alg_mul_zero hR, hmul0l, hneg0, hR.2.2.1]
    have h0 := hβ.2 (R.zero, R.zero, x.2.2) (R.zero, R.one, R.zero)
    rw [hbr] at h0
    have hadd : (R.zero, R.zero, R.add x.2.2 x.2.2) =
        (sl2Ops R).add (R.zero, R.zero, x.2.2) (R.zero, R.zero, x.2.2) := by
      simp [sl2Ops, hR.2.2.1]
    rw [hadd, hβ.1.1] at h0
    exact k_eq_zero_of_add_self K h0
  have hx : x = (sl2Ops R).add ((sl2Ops R).add (x.1, R.zero, R.zero) (R.zero, x.2.1, R.zero))
      (R.zero, R.zero, x.2.2) := by
    rcases x with ⟨a, b, c⟩
    simp [sl2Ops, hR.2.1, hR.2.2.1]
  rw [hx, hβ.1.1, hβ.1.1, ha, hb, hc, K.add_zero, K.add_zero]

private lemma isCommAlg_base (K : CharZeroFieldData) : IsCommAlg (baseAlgOps K) :=
  ⟨K.add_assoc, K.zero_add, K.add_zero, K.add_comm, K.neg_add_cancel,
   K.mul_assoc, K.one_mul, K.mul_one, K.mul_comm, K.left_distrib,
   K.left_distrib, K.right_distrib, K.mul_assoc, K.one_mul, fun _ _ _ => K.mul_assoc _ _ _⟩

private lemma ce2_sl2_coboundary (K : CharZeroFieldData)
    (ω : (sl2Ops (baseAlgOps K)).Carrier → (sl2Ops (baseAlgOps K)).Carrier → K.Carrier)
    (hω : IsCE2Cocycle (sl2Ops (baseAlgOps K)) ω) :
    IsCE2Coboundary (sl2Ops (baseAlgOps K)) ω := by
  let L := sl2Ops (baseAlgOps K)
  let e : L.Carrier := (K.one, K.zero, K.zero)
  let h : L.Carrier := (K.zero, K.one, K.zero)
  let f : L.Carrier := (K.zero, K.zero, K.one)
  let two := K.add K.one K.one
  let inv2 := K.inv two
  have h2inv : K.mul two inv2 = K.one := K.mul_inv_cancel two (k_two_ne_zero K)
  let β : L.Carrier → K.Carrier := fun x =>
    K.add (K.add (K.mul x.1 (K.mul inv2 (ω h e))) (K.mul x.2.1 (ω e f)))
          (K.mul x.2.2 (K.mul inv2 (ω f h)))
  have hβ_lin : IsLinearForm L β := by
    constructor
    · intro x y
      simp only [β, L, sl2Ops, baseAlgOps, K.right_distrib]
      have h4 := k_add4 K
      rw [h4 (K.mul x.1 _) (K.mul y.1 _) (K.mul x.2.1 _) (K.mul y.2.1 _),
          h4 (K.add (K.mul x.1 _) (K.mul x.2.1 _)) (K.add (K.mul y.1 _) (K.mul y.2.1 _))]
    · intro c x
      simp only [β, L, sl2Ops, baseAlgOps, K.left_distrib, K.mul_assoc]
  have halt : ∀ x y, ω y x = K.neg (ω x y) := fun x y => by
    have h0 := hω.1.2.2.2.2 (L.add x y)
    rw [hω.1.1, hω.1.2.2.1, hω.1.2.2.1, hω.1.2.2.2.2, hω.1.2.2.2.2, K.zero_add, K.add_zero] at h0
    apply k_add_left_cancel K (a := ω x y)
    rw [h0, k_add_neg_cancel]
  refine ⟨β, hβ_lin, fun x y => ?_⟩
  have hdecomp : ∀ u : L.Carrier,
      u = L.add (L.add (L.smul u.1 e) (L.smul u.2.1 h)) (L.smul u.2.2 f) := by
    intro ⟨a, b, c⟩; simp [L, sl2Ops, baseAlgOps, e, h, f, K.mul_one, k_mul_zero, K.add_zero, K.zero_add]
  have h_eval : ∀ x1 x2 : L.Carrier,
      (x1 = e ∨ x1 = h ∨ x1 = f) → (x2 = e ∨ x2 = h ∨ x2 = f) → ω x1 x2 = β (L.bracket x1 x2) := by
    intro x1 x2 hx1 hx2
    have hβ0 : β L.zero = K.zero := by simp [β, L, sl2Ops, baseAlgOps, k_zero_mul, K.add_zero]
    have hhe : L.bracket h e = (two, K.zero, K.zero) := by
      simp [L, sl2Ops, baseAlgOps, h, e, two, K.mul_one, k_zero_mul, k_mul_zero, k_neg_zero, K.add_zero]
    have hef : L.bracket e f = h := by
      simp [L, sl2Ops, baseAlgOps, e, f, h, K.mul_one, k_zero_mul, k_mul_zero, k_neg_zero, K.add_zero]
    have hfh : L.bracket f h = (K.zero, K.zero, two) := by
      simp [L, sl2Ops, baseAlgOps, f, h, two, K.mul_one, k_zero_mul, k_mul_zero, k_neg_zero, K.add_zero]
    have hbr_anti : ∀ u v, L.bracket v u = L.neg (L.bracket u v) := by
      intro u v
      have hL := (isLieAlg_sl2_b2 (baseAlgOps K) (isCommAlg_base K)).1
      have h0 := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (L.add u v)
      rw [hL.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.1,
          hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hL.2.1, hL.2.2.1] at h0
      have h1 := congrArg (L.add (L.neg (L.bracket u v))) h0
      rw [← hL.1, hL.2.2.2.2.1, hL.2.1, hL.2.2.1] at h1
      exact h1
    have hβ_neg : ∀ u, β (L.neg u) = K.neg (β u) := fun u => by
      apply k_add_left_cancel K (a := β u)
      rw [← hβ_lin.1, (isLieAlg_sl2_b2 (baseAlgOps K) (isCommAlg_base K)).1.2.2.2.1,
          (isLieAlg_sl2_b2 (baseAlgOps K) (isCommAlg_base K)).1.2.2.2.2.1, hβ0, k_add_neg_cancel]
    have hβhe : β (L.bracket h e) = ω h e := by
      rw [hhe]; simp only [β, k_zero_mul, K.add_zero, ← K.mul_assoc, h2inv, K.one_mul]
    have hβef : β (L.bracket e f) = ω e f := by
      rw [hef]; simp only [β, h, k_zero_mul, K.zero_add, K.add_zero, K.one_mul]
    have hβfh : β (L.bracket f h) = ω f h := by
      rw [hfh]; simp only [β, k_zero_mul, K.zero_add, ← K.mul_assoc, h2inv, K.one_mul]
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl | rfl
    · rw [hω.1.2.2.2.2, (isLieAlg_sl2_b2 (baseAlgOps K) (isCommAlg_base K)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hβ0]
    · rw [halt h e, hbr_anti h e, hβ_neg, hβhe]
    · exact hβef.symm
    · exact hβhe.symm
    · rw [hω.1.2.2.2.2, (isLieAlg_sl2_b2 (baseAlgOps K) (isCommAlg_base K)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hβ0]
    · rw [halt f h, hbr_anti f h, hβ_neg, hβfh]
    · rw [halt e f, hbr_anti e f, hβ_neg, hβef]
    · exact hβfh.symm
    · rw [hω.1.2.2.2.2, (isLieAlg_sl2_b2 (baseAlgOps K) (isCommAlg_base K)).1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hβ0]
  have hL := (isLieAlg_sl2_b2 (baseAlgOps K) (isCommAlg_base K)).1
  have hω_a1 : ∀ a b c, ω (L.add a b) c = K.add (ω a c) (ω b c) := hω.1.1
  have hω_s1 : ∀ c a b, ω (L.smul c a) b = K.mul c (ω a b) := hω.1.2.1
  have hω_a2 : ∀ a b c, ω a (L.add b c) = K.add (ω a b) (ω a c) := hω.1.2.2.1
  have hω_s2 : ∀ c a b, ω a (L.smul c b) = K.mul c (ω a b) := hω.1.2.2.2.1
  have hbr_a1 : ∀ a b c, L.bracket (L.add a b) c = L.add (L.bracket a c) (L.bracket b c) := hL.2.2.2.2.2.2.2.2.2.1
  have hbr_s1 : ∀ c a b, L.bracket (L.smul c a) b = L.smul c (L.bracket a b) := hL.2.2.2.2.2.2.2.2.2.2.1
  have hbr_a2 : ∀ a b c, L.bracket a (L.add b c) = L.add (L.bracket a b) (L.bracket a c) := hL.2.2.2.2.2.2.2.2.2.2.2.1
  have hbr_s2 : ∀ c a b, L.bracket a (L.smul c b) = L.smul c (L.bracket a b) := hL.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hβ_a : ∀ a b, β (L.add a b) = K.add (β a) (β b) := hβ_lin.1
  have hβ_s : ∀ c a, β (L.smul c a) = K.mul c (β a) := hβ_lin.2
  change ω x y = β (L.bracket x y)
  rw [hdecomp x, hdecomp y]
  simp only [hω_a1, hω_s1, hω_a2, hω_s2, hbr_a1, hbr_s1, hbr_a2, hbr_s2, hβ_a, hβ_s]
  simp only [h_eval e e (Or.inl rfl) (Or.inl rfl),
    h_eval e h (Or.inl rfl) (Or.inr (Or.inl rfl)),
    h_eval e f (Or.inl rfl) (Or.inr (Or.inr rfl)),
    h_eval h e (Or.inr (Or.inl rfl)) (Or.inl rfl),
    h_eval h h (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)),
    h_eval h f (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)),
    h_eval f e (Or.inr (Or.inr rfl)) (Or.inl rfl),
    h_eval f h (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)),
    h_eval f f (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))]

private lemma cartan3_cocycle_not_coboundary (K : CharZeroFieldData) :
    IsCE3Cocycle (sl2Ops (baseAlgOps K)) (cartan3Form K) ∧
    ¬ IsCE3Coboundary (sl2Ops (baseAlgOps K)) (cartan3Form K) := by
  let L := sl2Ops (baseAlgOps K)
  have hL := (isLieAlg_sl2_b2 (baseAlgOps K) (isCommAlg_base K)).1
  have hκ_add1 : ∀ x1 x2 y, killingForm K (L.add x1 x2) y = K.add (killingForm K x1 y) (killingForm K x2 y) := by
    intro x1 x2 y; simp only [killingForm, L, baseAlgOps, K.right_distrib]
    have h4 := k_add4 K
    rw [h4 (K.mul x1.2.1 y.2.1) (K.mul x2.2.1 y.2.1), h4 (K.mul x1.1 y.2.2) (K.mul x2.1 y.2.2), h4]
  have hκ_smul1 : ∀ c x y, killingForm K (L.smul c x) y = K.mul c (killingForm K x y) := by
    intro c x y; simp only [killingForm, L, baseAlgOps, K.left_distrib, K.mul_assoc]
  have hκ_add2 : ∀ x y1 y2, killingForm K x (L.add y1 y2) = K.add (killingForm K x y1) (killingForm K x y2) := by
    intro x y1 y2; simp only [killingForm, L, baseAlgOps, K.left_distrib]
    have h4 := k_add4 K
    rw [h4 (K.mul x.2.1 y1.2.1) (K.mul x.2.1 y2.2.1), h4 (K.mul x.1 y1.2.2) (K.mul x.1 y2.2.2), h4]
  have hκ_smul2 : ∀ c x y, killingForm K x (L.smul c y) = K.mul c (killingForm K x y) := by
    intro c x y; simp only [killingForm, L, sl2Ops, baseAlgOps, K.left_distrib]
    have hm : ∀ a b : K.Carrier, K.mul a (K.mul c b) = K.mul c (K.mul a b) :=
      fun a b => by rw [← K.mul_assoc, K.mul_comm a c, K.mul_assoc]
    simp only [hm]
  have hκ_zero2 : ∀ x, killingForm K x L.zero = K.zero := by
    intro x; simp [killingForm, L, sl2Ops, baseAlgOps, k_mul_zero, K.add_zero]
  have hη_xxy : ∀ x y, cartan3Form K x x y = K.zero := by
    intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [cartan3Form, killingForm, sl2Ops, baseAlgOps]
    -- Expand: 2 b1 (a1 c2 - c1 a2) + a1 (2 (c1 b2 - b1 c2)) + c1 (2 (b1 a2 - a1 b2)) = 0
    have hA : ∀ u v w : K.Carrier,
        K.add (K.add (K.mul u (K.add v (K.neg w))) (K.mul u (K.add v (K.neg w))))
          (K.add (K.mul v (K.add w (K.neg u))) (K.mul v (K.add w (K.neg u)))) =
          K.zero → True := fun _ _ _ _ => trivial
    -- Direct cancellation using `K.left_distrib`, `k_mul_neg`, `K.mul_assoc`, `K.mul_comm`
    simp only [K.left_distrib, k_mul_neg]
    have h4 : ∀ a b c d : K.Carrier, K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) :=
      fun a b c d => alg_add4 (isCommAlg_base K) a b c d
    have hsum : ∀ p q r : K.Carrier,
        K.add (K.add (K.add p (K.neg q)) (K.add p (K.neg q)))
          (K.add (K.add (K.add r (K.neg p)) (K.add r (K.neg p)))
                 (K.add (K.add q (K.neg r)) (K.add q (K.neg r)))) = K.zero := by
      intro p q r
      have h1 : K.add (K.add p (K.neg q)) (K.add (K.add r (K.neg p)) (K.add q (K.neg r))) = K.zero := by
        rw [h4 r (K.neg p) q (K.neg r), K.add_comm (K.neg p) (K.neg r),
            ← h4 r (K.neg r) q (K.neg p), k_add_neg_cancel, K.zero_add]
        exact alg_cancel_pair (isCommAlg_base K) p q
      rw [h4 (K.add r (K.neg p)) (K.add r (K.neg p)) (K.add q (K.neg r)) (K.add q (K.neg r))]
      rw [h4 (K.add p (K.neg q)) (K.add p (K.neg q))]
      rw [h1, K.add_zero]
    have m1 : K.mul b1 (K.mul a1 c2) = K.mul a1 (K.mul b1 c2) := by
      rw [← K.mul_assoc, K.mul_comm b1 a1, K.mul_assoc]
    have m2 : K.mul b1 (K.mul c1 a2) = K.mul c1 (K.mul b1 a2) := by
      rw [← K.mul_assoc, K.mul_comm b1 c1, K.mul_assoc]
    have m3 : K.mul a1 (K.mul c1 b2) = K.mul c1 (K.mul a1 b2) := by
      rw [← K.mul_assoc, K.mul_comm a1 c1, K.mul_assoc]
    rw [m1, m2, m3]
    exact hsum (K.mul a1 (K.mul b1 c2)) (K.mul c1 (K.mul b1 a2)) (K.mul c1 (K.mul a1 b2))
  have halt3 : IsAltTrilinear L (cartan3Form K) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hη_xxy, ?_⟩
    · intro x1 x2 y z; exact hκ_add1 x1 x2 _
    · intro c x y z; exact hκ_smul1 c x _
    · intro x y1 y2 z; change killingForm K x (L.bracket (L.add y1 y2) z) = _; rw [hL.2.2.2.2.2.2.2.2.2.1]; exact hκ_add2 x _ _
    · intro c x y z; change killingForm K x (L.bracket (L.smul c y) z) = _; rw [hL.2.2.2.2.2.2.2.2.2.2.1]; exact hκ_smul2 c x _
    · intro x y z1 z2; change killingForm K x (L.bracket y (L.add z1 z2)) = _; rw [hL.2.2.2.2.2.2.2.2.2.2.2.1]; exact hκ_add2 x _ _
    · intro c x y z; change killingForm K x (L.bracket y (L.smul c z)) = _; rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hκ_smul2 c x _
    · intro x y; change killingForm K x (L.bracket y y) = _; rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hκ_zero2 x
  constructor
  · refine ⟨halt3, fun x y z w => ?_⟩
    -- Any alternating 4-form on 3-dimensional `sl₂(K)` vanishes!
    -- Specifically, define `δ x y z w` and show it is multilinear and vanishes whenever two args are equal!
    let δ : L.Carrier → L.Carrier → L.Carrier → L.Carrier → K.Carrier := fun x y z w =>
      K.add
        (K.add
          (K.add (cartan3Form K (L.bracket x y) z w) (K.neg (cartan3Form K (L.bracket x z) y w)))
          (K.add (cartan3Form K (L.bracket x w) y z) (cartan3Form K (L.bracket y z) x w)))
        (K.add (K.neg (cartan3Form K (L.bracket y w) x z)) (cartan3Form K (L.bracket z w) x y))
    have hη_swap12 : ∀ a b c, cartan3Form K b a c = K.neg (cartan3Form K a b c) := fun a b c => by
      have h0 := halt3.2.2.2.2.2.2.1 (L.add a b) c
      rw [halt3.1, halt3.2.2.1, halt3.2.2.1, halt3.2.2.2.2.2.2.1, halt3.2.2.2.2.2.2.1,
          K.zero_add, K.add_zero] at h0
      apply k_add_left_cancel K (a := cartan3Form K a b c); rw [h0, k_add_neg_cancel]
    have hη_swap23 : ∀ a b c, cartan3Form K a c b = K.neg (cartan3Form K a b c) := fun a b c => by
      have h0 := halt3.2.2.2.2.2.2.2 a (L.add b c)
      rw [halt3.2.2.1, halt3.2.2.2.2.1, halt3.2.2.2.2.1, halt3.2.2.2.2.2.2.2, halt3.2.2.2.2.2.2.2,
          K.zero_add, K.add_zero] at h0
      apply k_add_left_cancel K (a := cartan3Form K a b c); rw [h0, k_add_neg_cancel]
    have hη_xzx : ∀ a b, cartan3Form K a b a = K.zero := fun a b => by
      rw [hη_swap23, halt3.2.2.2.2.2.2.1, k_neg_zero]
    have hbr_anti : ∀ u v, L.bracket v u = L.neg (L.bracket u v) := fun u v => by
      have h0 := hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (L.add u v)
      rw [hL.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.1,
          hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.1, hL.2.2.1] at h0
      have h1 := congrArg (L.add (L.neg (L.bracket u v))) h0
      rw [← hL.1, hL.2.2.2.2.1, hL.2.1, hL.2.2.1] at h1; exact h1
    have hη_neg1 : ∀ a b c, cartan3Form K (L.neg a) b c = K.neg (cartan3Form K a b c) := fun a b c => by
      apply k_add_left_cancel K (a := cartan3Form K a b c)
      rw [← halt3.1, hL.2.2.2.1, hL.2.2.2.2.1, k_add_neg_cancel]
      simp [cartan3Form, killingForm, baseAlgOps, k_zero_mul, K.add_zero]
    -- Show δ is 0 whenever two adjacent arguments are equal, hence alternating in all 4 args!
    have hbr0 : ∀ u, cartan3Form K (L.bracket u u) = fun _ _ => K.zero := fun u => by
      funext v w; rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      simp [cartan3Form, killingForm, baseAlgOps, k_zero_mul, K.add_zero]
    have hδ_12 : ∀ a c d, δ a a c d = K.zero := fun a c d => by
      simp only [δ, hbr0, halt3.2.2.2.2.2.2.2, K.zero_add, K.add_zero]
      rw [K.add_comm (cartan3Form K (L.bracket a d) a c),
          ← K.add_assoc (K.neg (cartan3Form K (L.bracket a c) a d)),
          K.neg_add_cancel, K.zero_add, k_add_neg_cancel]
    have hδ_23 : ∀ a b d, δ a b b d = K.zero := fun a b d => by
      simp only [δ, hbr0, halt3.2.2.2.2.2.2.2, K.zero_add, K.add_zero]
      rw [k_add_neg_cancel, K.zero_add, K.neg_add_cancel]
    have hδ_34 : ∀ a b c, δ a b c c = K.zero := fun a b c => by
      simp only [δ, hbr0, halt3.2.2.2.2.2.2.2, K.zero_add, K.add_zero]
      rw [K.add_assoc (K.neg (cartan3Form K (L.bracket a c) b c)),
          K.add_assoc (cartan3Form K (L.bracket a c) b c),
          k_add_neg_cancel, K.add_zero, K.neg_add_cancel]
    have hbr_add1 : ∀ u v w, L.bracket (L.add u v) w = L.add (L.bracket u w) (L.bracket v w) :=
      hL.2.2.2.2.2.2.2.2.2.1
    have hbr_smul1 : ∀ c u v, L.bracket (L.smul c u) v = L.smul c (L.bracket u v) :=
      hL.2.2.2.2.2.2.2.2.2.2.1
    have hbr_add2 : ∀ u v w, L.bracket u (L.add v w) = L.add (L.bracket u v) (L.bracket u w) :=
      hL.2.2.2.2.2.2.2.2.2.2.2.1
    have hbr_smul2 : ∀ c u v, L.bracket u (L.smul c v) = L.smul c (L.bracket u v) :=
      hL.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h6add : ∀ a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : K.Carrier,
        K.add (K.add (K.add (K.add a1 a2) (K.add b1 b2)) (K.add (K.add c1 c2) (K.add d1 d2)))
              (K.add (K.add e1 e2) (K.add f1 f2)) =
        K.add (K.add (K.add (K.add a1 b1) (K.add c1 d1)) (K.add e1 f1))
              (K.add (K.add (K.add a2 b2) (K.add c2 d2)) (K.add e2 f2)) := by
      intro a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2
      have h4 := k_add4 K
      rw [h4 a1 a2 b1 b2, h4 c1 c2 d1 d2, h4 e1 e2 f1 f2,
          h4 (K.add a1 b1) (K.add a2 b2) (K.add c1 d1) (K.add c2 d2),
          h4 (K.add (K.add a1 b1) (K.add c1 d1)) (K.add (K.add a2 b2) (K.add c2 d2))]
    have hδ_add1 : ∀ x1 x2 y z w, δ (L.add x1 x2) y z w = K.add (δ x1 y z w) (δ x2 y z w) := by
      intro x1 x2 y z w
      simp only [δ, hbr_add1, halt3.1, halt3.2.2.1, k_neg_add]
      exact h6add _ _ _ _ _ _ _ _ _ _ _ _
    have hδ_smul1 : ∀ c x y z w, δ (L.smul c x) y z w = K.mul c (δ x y z w) := by
      intro c x y z w
      simp only [δ, hbr_smul1, halt3.2.1, halt3.2.2.2.1, k_mul_neg, K.left_distrib]
    have hδ_add2 : ∀ x y1 y2 z w, δ x (L.add y1 y2) z w = K.add (δ x y1 z w) (δ x y2 z w) := by
      intro x y1 y2 z w
      simp only [δ, hbr_add1, hbr_add2, halt3.1, halt3.2.2.1, halt3.2.2.2.2.1, k_neg_add]
      exact h6add _ _ _ _ _ _ _ _ _ _ _ _
    have hδ_smul2 : ∀ c x y z w, δ x (L.smul c y) z w = K.mul c (δ x y z w) := by
      intro c x y z w
      simp only [δ, hbr_smul1, hbr_smul2, halt3.2.1, halt3.2.2.2.1, halt3.2.2.2.2.2.1, k_mul_neg, K.left_distrib]
    have hδ_add3 : ∀ x y z1 z2 w, δ x y (L.add z1 z2) w = K.add (δ x y z1 w) (δ x y z2 w) := by
      intro x y z1 z2 w
      simp only [δ, hbr_add1, hbr_add2, halt3.1, halt3.2.2.1, halt3.2.2.2.2.1, k_neg_add]
      exact h6add _ _ _ _ _ _ _ _ _ _ _ _
    have hδ_smul3 : ∀ c x y z w, δ x y (L.smul c z) w = K.mul c (δ x y z w) := by
      intro c x y z w
      simp only [δ, hbr_smul1, hbr_smul2, halt3.2.1, halt3.2.2.2.1, halt3.2.2.2.2.2.1, k_mul_neg, K.left_distrib]
    have hδ_add4 : ∀ x y z w1 w2, δ x y z (L.add w1 w2) = K.add (δ x y z w1) (δ x y z w2) := by
      intro x y z w1 w2
      simp only [δ, hbr_add2, halt3.1, halt3.2.2.2.2.1, k_neg_add]
      exact h6add _ _ _ _ _ _ _ _ _ _ _ _
    have hδ_smul4 : ∀ c x y z w, δ x y z (L.smul c w) = K.mul c (δ x y z w) := by
      intro c x y z w
      simp only [δ, hbr_smul2, halt3.2.1, halt3.2.2.2.2.2.1, k_mul_neg, K.left_distrib]
    have hδ_swap12 : ∀ a b c d, δ b a c d = K.neg (δ a b c d) := fun a b c d => by
      have h0 := hδ_12 (L.add a b) c d
      rw [hδ_add1, hδ_add2, hδ_add2, hδ_12, hδ_12, K.zero_add, K.add_zero] at h0
      apply k_add_left_cancel K (a := δ a b c d); rw [h0, k_add_neg_cancel]
    have hδ_swap23 : ∀ a b c d, δ a c b d = K.neg (δ a b c d) := fun a b c d => by
      have h0 := hδ_23 a (L.add b c) d
      rw [hδ_add2, hδ_add3, hδ_add3, hδ_23, hδ_23, K.zero_add, K.add_zero] at h0
      apply k_add_left_cancel K (a := δ a b c d); rw [h0, k_add_neg_cancel]
    have hδ_swap34 : ∀ a b c d, δ a b d c = K.neg (δ a b c d) := fun a b c d => by
      have h0 := hδ_34 a b (L.add c d)
      rw [hδ_add3, hδ_add4, hδ_add4, hδ_34, hδ_34, K.zero_add, K.add_zero] at h0
      apply k_add_left_cancel K (a := δ a b c d); rw [h0, k_add_neg_cancel]
    have hδ_any : ∀ a b c d, (a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d) → δ a b c d = K.zero := by
      intro a b c d heq
      rcases heq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hδ_12 a c d
      · rw [hδ_swap23, hδ_12, k_neg_zero]
      · rw [hδ_swap34, hδ_swap23, hδ_12, k_neg_zero, k_neg_zero]
      · exact hδ_23 a b d
      · rw [hδ_swap34, hδ_23, k_neg_zero]
      · exact hδ_34 a b c
    let e : L.Carrier := (K.one, K.zero, K.zero)
    let h : L.Carrier := (K.zero, K.one, K.zero)
    let f : L.Carrier := (K.zero, K.zero, K.one)
    have hδ_basis : ∀ a b c d,
        (a = e ∨ a = h ∨ a = f) → (b = e ∨ b = h ∨ b = f) →
        (c = e ∨ c = h ∨ c = f) → (d = e ∨ d = h ∨ d = f) → δ a b c d = K.zero := by
      intro a b c d ha hb hc hd
      apply hδ_any
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
              | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hdecomp : ∀ u : L.Carrier,
        u = L.add (L.add (L.smul u.1 e) (L.smul u.2.1 h)) (L.smul u.2.2 f) := by
      intro ⟨a, b, c⟩; simp [L, sl2Ops, baseAlgOps, e, h, f, K.mul_one, k_mul_zero, K.add_zero, K.zero_add]
    have hδ_0 : ∀ a b c, (a = e ∨ a = h ∨ a = f) → (b = e ∨ b = h ∨ b = f) →
        (c = e ∨ c = h ∨ c = f) → δ a b c w = K.zero := fun a b c ha hb hc => by
      rw [hdecomp w]; simp only [hδ_add4, hδ_smul4, hδ_basis a b c _ ha hb hc (Or.inl rfl),
        hδ_basis a b c _ ha hb hc (Or.inr (Or.inl rfl)),
        hδ_basis a b c _ ha hb hc (Or.inr (Or.inr rfl)), k_mul_zero, K.add_zero]
    have hδ_1 : ∀ a b, (a = e ∨ a = h ∨ a = f) → (b = e ∨ b = h ∨ b = f) → δ a b z w = K.zero :=
      fun a b ha hb => by
        rw [hdecomp z]; simp only [hδ_add3, hδ_smul3, hδ_0 a b _ ha hb (Or.inl rfl),
          hδ_0 a b _ ha hb (Or.inr (Or.inl rfl)), hδ_0 a b _ ha hb (Or.inr (Or.inr rfl)),
          k_mul_zero, K.add_zero]
    have hδ_2 : ∀ a, (a = e ∨ a = h ∨ a = f) → δ a y z w = K.zero := fun a ha => by
      rw [hdecomp y]; simp only [hδ_add2, hδ_smul2, hδ_1 a _ ha (Or.inl rfl),
        hδ_1 a _ ha (Or.inr (Or.inl rfl)), hδ_1 a _ ha (Or.inr (Or.inr rfl)),
        k_mul_zero, K.add_zero]
    change δ x y z w = K.zero
    rw [hdecomp x]; simp only [hδ_add1, hδ_smul1, hδ_2 _ (Or.inl rfl),
      hδ_2 _ (Or.inr (Or.inl rfl)), hδ_2 _ (Or.inr (Or.inr rfl)), k_mul_zero, K.add_zero]
  · -- Not a 3-coboundary
    rintro ⟨α, hα, hη⟩
    let e : L.Carrier := (K.one, K.zero, K.zero)
    let h : L.Carrier := (K.zero, K.one, K.zero)
    let f : L.Carrier := (K.zero, K.zero, K.one)
    have hval := hη e h f
    have hlhs : cartan3Form K e h f = K.neg (K.add K.one K.one) := by
      simp [cartan3Form, killingForm, e, h, f,
        K.one_mul, K.mul_one, k_mul_zero, k_neg_zero, K.zero_add, K.add_zero, k_neg_add]
    have halt : ∀ u v, α v u = K.neg (α u v) := fun u v => by
      have h0 := hα.2.2.2.2 (L.add u v)
      rw [hα.1, hα.2.2.1, hα.2.2.1, hα.2.2.2.2, hα.2.2.2.2, K.zero_add, K.add_zero] at h0
      apply k_add_left_cancel K (a := α u v); rw [h0, k_add_neg_cancel]
    have hα_neg1 : ∀ u v, α (L.neg u) v = K.neg (α u v) := fun u v => by
      apply k_add_left_cancel K (a := α u v)
      rw [← hα.1, hL.2.2.2.1, hL.2.2.2.2.1, k_add_neg_cancel]
      have h0 := hα.2.1 K.zero u v
      have hz : L.smul K.zero u = L.zero := by
        simp [L, sl2Ops, baseAlgOps, k_zero_mul]
      rw [hz, k_zero_mul] at h0; exact h0
    have h1 : L.bracket e h = L.neg (L.add e e) := by
      simp [L, sl2Ops, baseAlgOps, e, h, K.mul_one, k_mul_zero, k_neg_zero, K.zero_add, k_neg_add]
    have h2 : L.bracket h f = L.neg (L.add f f) := by
      simp [L, sl2Ops, baseAlgOps, h, f, K.mul_one, k_mul_zero, k_neg_zero, K.zero_add, k_neg_add]
    have h3 : L.bracket f e = L.neg h := by
      simp [L, sl2Ops, baseAlgOps, f, e, h, K.mul_one, k_mul_zero, k_neg_zero, K.zero_add]
    rw [hlhs, h1, h2, h3, hα_neg1, hα_neg1, hα_neg1, hα.1, hα.1, hα.2.2.2.2, k_neg_zero,
        K.add_zero, halt e f, ← k_neg_add K (α e f) (α e f), k_neg_neg, K.neg_add_cancel] at hval
    have h20 : K.add K.one K.one = K.zero := by
      have := congrArg K.neg hval; rw [k_neg_neg, k_neg_zero] at this; exact this
    exact k_two_ne_zero K h20

/-! ### 6. Kassel 2-Cocycle & Exact Coboundary Criterion (Conjunct 10) -/

private lemma cyclic_anti {K : CharZeroFieldData} {R : CommAlgOps K}
    {α : R.Carrier → R.Carrier → K.Carrier} (hα : IsCyclic1Cocycle R α) (f g : R.Carrier) :
    α g f = K.neg (α f g) := by
  have h0 := hα.2.2.2.2.1 (R.add f g)
  rw [hα.1, hα.2.2.1, hα.2.2.1, hα.2.2.2.2.1, hα.2.2.2.2.1, K.zero_add, K.add_zero] at h0
  apply k_add_left_cancel K (a := α f g); rw [h0, k_add_neg_cancel]

private lemma cyclic_zero_left {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    {α : R.Carrier → R.Carrier → K.Carrier} (hα : IsCyclic1Cocycle R α) (g : R.Carrier) :
    α R.zero g = K.zero := by
  have h := hα.1 R.zero R.zero g
  rw [hR.2.2.1] at h
  apply k_add_left_cancel K (a := α R.zero g); rw [K.add_zero, ← h]

private lemma cyclic_zero_right {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    {α : R.Carrier → R.Carrier → K.Carrier} (hα : IsCyclic1Cocycle R α) (f : R.Carrier) :
    α f R.zero = K.zero := by
  rw [cyclic_anti hα, cyclic_zero_left hR hα, k_neg_zero]

private lemma cyclic_neg_left {K : CharZeroFieldData} {R : CommAlgOps K} (hR : IsCommAlg R)
    {α : R.Carrier → R.Carrier → K.Carrier} (hα : IsCyclic1Cocycle R α) (f g : R.Carrier) :
    α (R.neg f) g = K.neg (α f g) := by
  apply k_add_left_cancel K (a := α f g)
  rw [← hα.1, alg_add_neg_cancel hR, cyclic_zero_left hR hα, k_add_neg_cancel]

private lemma kassel2_cocycle_and_criterion (K : CharZeroFieldData) (R : CommAlgOps K)
    (α : R.Carrier → R.Carrier → K.Carrier) (hR : IsCommAlg R) (hα : IsCyclic1Cocycle R α) :
    IsCE2Cocycle (sl2Ops R) (kassel2Form R α) ∧
    (IsCE2Coboundary (sl2Ops R) (kassel2Form R α) ↔ ∀ f g, α f g = K.zero) := by
  let L := sl2Ops R
  have h4 := k_add4 K
  constructor
  · -- IsCE2Cocycle
    constructor
    · -- IsAltBilinear
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y z; simp only [kassel2Form, hα.1]
        rw [h4 (α x.2.1 z.2.1) (α y.2.1 z.2.1), h4 (α x.1 z.2.2) (α y.1 z.2.2), h4]
      · intro c x y; simp only [kassel2Form, hα.2.1, K.left_distrib]
      · intro x y z; simp only [kassel2Form, hα.2.2.1]
        rw [h4 (α x.2.1 y.2.1) (α x.2.1 z.2.1), h4 (α x.1 y.2.2) (α x.1 z.2.2), h4]
      · intro c x y; simp only [kassel2Form, hα.2.2.2.1, K.left_distrib]
      · intro x; simp only [kassel2Form, hα.2.2.2.2.1, K.add_zero]
        rw [cyclic_anti hα x.1 x.2.2, k_add_neg_cancel, K.add_zero]
    · -- 2-cocycle identity
      intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩
      simp only [kassel2Form, hα.1, cyclic_neg_left hR hα]
      -- Each of the 3 cyclic terms has 3 parts:
      -- (1) 2 α(a1 c2 - c1 a2, b3) + cyclic
      -- (2) α(2(b1 a2 - a1 b2), c3) + cyclic
      -- (3) α(2(c1 b2 - b1 c2), a3) + cyclic
      -- Group by (a_i, b_j, c_k) triples! There are 6 triples of indices (i, j, k), each contributing
      -- 2 (α(a_i b_j, c_k) + α(b_j c_k, a_i) + α(c_k a_i, b_j)) = 0 (or its negation)!
      have hcyc : ∀ f g h,
          K.add (K.add (α (R.mul f g) h) (α (R.mul g h) f)) (α (R.mul h f) g) = K.zero :=
        hα.2.2.2.2.2
      have hcyc_comm : ∀ f g h,
          K.add (K.add (α (R.mul f g) h) (α (R.mul h f) g)) (α (R.mul g h) f) = K.zero := fun f g h => by
        rw [K.add_assoc, K.add_comm (α (R.mul h f) g), ← K.add_assoc]; exact hcyc f g h
      -- Helper: for any 6 terms forming a cyclic sum of (u_1 - v_1)
      have htrip : ∀ u1 u2 u3 v1 v2 v3 : K.Carrier,
          K.add (K.add u1 u2) u3 = K.zero → K.add (K.add v1 v2) v3 = K.zero →
          K.add (K.add (K.add u1 (K.neg v1)) (K.add u2 (K.neg v2))) (K.add u3 (K.neg v3)) = K.zero := by
        intro u1 u2 u3 v1 v2 v3 hu hv
        rw [h4 u1 (K.neg v1) u2 (K.neg v2), h4 (K.add u1 u2) (K.add (K.neg v1) (K.neg v2)) u3 (K.neg v3),
            hu, K.zero_add, ← k_neg_add, ← k_neg_add, hv, k_neg_zero]
      -- Simplify each of the 3 outer summands into `2 * (sum of 3 differences)`
      have h2eq : ∀ p q r : K.Carrier,
          K.add (K.add p p) (K.add (K.add q q) (K.add r r)) =
            K.add (K.add (K.add p q) r) (K.add (K.add p q) r) := by
        intro p q r
        rw [h4 q q r r, h4 p p (K.add q r) (K.add q r), K.add_assoc p q r]
      -- Apply h2eq to each of the 3 cyclic terms
      rw [h2eq (K.add (α (R.mul a1 c2) b3) (K.neg (α (R.mul c1 a2) b3)))
               (K.add (α (R.mul b1 a2) c3) (K.neg (α (R.mul a1 b2) c3)))
               (K.add (α (R.mul c1 b2) a3) (K.neg (α (R.mul b1 c2) a3))),
          h2eq (K.add (α (R.mul a2 c3) b1) (K.neg (α (R.mul c2 a3) b1)))
               (K.add (α (R.mul b2 a3) c1) (K.neg (α (R.mul a2 b3) c1)))
               (K.add (α (R.mul c2 b3) a1) (K.neg (α (R.mul b2 c3) a1))),
          h2eq (K.add (α (R.mul a3 c1) b2) (K.neg (α (R.mul c3 a1) b2)))
               (K.add (α (R.mul b3 a1) c2) (K.neg (α (R.mul a3 b1) c2)))
               (K.add (α (R.mul c3 b1) a2) (K.neg (α (R.mul b3 c1) a2)))]
      suffices hmain :
          K.add (K.add
            (K.add (K.add (K.add (α (R.mul a1 c2) b3) (K.neg (α (R.mul c1 a2) b3)))
                          (K.add (α (R.mul b1 a2) c3) (K.neg (α (R.mul a1 b2) c3))))
                   (K.add (α (R.mul c1 b2) a3) (K.neg (α (R.mul b1 c2) a3))))
            (K.add (K.add (K.add (α (R.mul a2 c3) b1) (K.neg (α (R.mul c2 a3) b1)))
                          (K.add (α (R.mul b2 a3) c1) (K.neg (α (R.mul a2 b3) c1))))
                   (K.add (α (R.mul c2 b3) a1) (K.neg (α (R.mul b2 c3) a1)))))
            (K.add (K.add (K.add (α (R.mul a3 c1) b2) (K.neg (α (R.mul c3 a1) b2)))
                          (K.add (α (R.mul b3 a1) c2) (K.neg (α (R.mul a3 b1) c2))))
                   (K.add (α (R.mul c3 b1) a2) (K.neg (α (R.mul b3 c1) a2)))) = K.zero by
        have hdbl : ∀ A B C : K.Carrier, K.add (K.add A B) C = K.zero →
            K.add (K.add (K.add A A) (K.add B B)) (K.add C C) = K.zero :=
          fun A B C h => by rw [h4 A A B B, h4 (K.add A B) (K.add A B) C C, h, K.add_zero]
        exact hdbl _ _ _ hmain
      have hsep : ∀ p1 p2 p3 p4 p5 p6 p7 p8 p9 n1 n2 n3 n4 n5 n6 n7 n8 n9 : K.Carrier,
          K.add (K.add p1 p6) p8 = K.zero → K.add (K.add p2 p4) p9 = K.zero → K.add (K.add p3 p5) p7 = K.zero →
          K.add (K.add n1 n5) n9 = K.zero → K.add (K.add n2 n6) n7 = K.zero → K.add (K.add n3 n4) n8 = K.zero →
          K.add (K.add
            (K.add (K.add (K.add p1 (K.neg n1)) (K.add p2 (K.neg n2))) (K.add p3 (K.neg n3)))
            (K.add (K.add (K.add p4 (K.neg n4)) (K.add p5 (K.neg n5))) (K.add p6 (K.neg n6))))
            (K.add (K.add (K.add p7 (K.neg n7)) (K.add p8 (K.neg n8))) (K.add p9 (K.neg n9))) = K.zero := by
        intro p1 p2 p3 p4 p5 p6 p7 p8 p9 n1 n2 n3 n4 n5 n6 n7 n8 n9 hp1 hp2 hp3 hn1 hn2 hn3
        have h3 : ∀ a1 a2 a3 b1 b2 b3 : K.Carrier,
            K.add (K.add (K.add a1 (K.neg b1)) (K.add a2 (K.neg b2))) (K.add a3 (K.neg b3)) =
              K.add (K.add (K.add a1 a2) a3) (K.neg (K.add (K.add b1 b2) b3)) := by
          intro a1 a2 a3 b1 b2 b3
          rw [h4 a1 (K.neg b1) a2 (K.neg b2), h4 (K.add a1 a2) (K.add (K.neg b1) (K.neg b2)) a3 (K.neg b3),
              ← k_neg_add, ← k_neg_add]
        rw [h3 p1 p2 p3 n1 n2 n3, h3 p4 p5 p6 n4 n5 n6, h3 p7 p8 p9 n7 n8 n9]
        rw [h3 (K.add (K.add p1 p2) p3) (K.add (K.add p4 p5) p6) (K.add (K.add p7 p8) p9)
               (K.add (K.add n1 n2) n3) (K.add (K.add n4 n5) n6) (K.add (K.add n7 n8) n9)]
        have h3x3 : ∀ a1 a2 a3 b1 b2 b3 c1 c2 c3 : K.Carrier,
            K.add (K.add (K.add (K.add a1 a2) a3) (K.add (K.add b1 b2) b3)) (K.add (K.add c1 c2) c3) =
              K.add (K.add (K.add (K.add a1 b1) c1) (K.add (K.add a2 b2) c2)) (K.add (K.add a3 b3) c3) := by
          intro a1 a2 a3 b1 b2 b3 c1 c2 c3
          rw [h4 (K.add a1 a2) a3 (K.add b1 b2) b3, h4 a1 a2 b1 b2]
          rw [h4 (K.add (K.add a1 b1) (K.add a2 b2)) (K.add a3 b3) (K.add c1 c2) c3]
          rw [h4 (K.add a1 b1) (K.add a2 b2) c1 c2]
        have hrot3 : ∀ x y z : K.Carrier, K.add (K.add x y) z = K.add (K.add y z) x := fun x y z => by
          rw [K.add_assoc, K.add_comm x (K.add y z)]
        have hrot3' : ∀ x y z : K.Carrier, K.add (K.add x y) z = K.add (K.add z x) y := fun x y z => by
          rw [hrot3, hrot3]
        have hp_zero : K.add (K.add (K.add (K.add p1 p2) p3) (K.add (K.add p4 p5) p6))
            (K.add (K.add p7 p8) p9) = K.zero := by
          rw [hrot3' p4 p5 p6, hrot3 p7 p8 p9, h3x3, hp1, hp2, hp3, K.add_zero, K.add_zero]
        have hn_zero : K.add (K.add (K.add (K.add n1 n2) n3) (K.add (K.add n4 n5) n6))
            (K.add (K.add n7 n8) n9) = K.zero := by
          rw [hrot3 n4 n5 n6, hrot3' n7 n8 n9, h3x3, hn1, hn2, hn3, K.add_zero, K.add_zero]
        rw [hp_zero, hn_zero, k_neg_zero, K.add_zero]
      exact hsep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hcyc a1 c2 b3) (hcyc b1 a2 c3) (hcyc c1 b2 a3)
        (hcyc c1 a2 b3) (hcyc a1 b2 c3) (hcyc b1 c2 a3)
  · -- Exact coboundary criterion
    constructor
    · rintro ⟨β, hβ, hω⟩ f g
      have h1 := hω (f, R.zero, R.zero) (R.zero, R.zero, g)
      have h2 := hω (g, R.zero, R.zero) (R.zero, R.zero, f)
      have hbr_eq : (sl2Ops R).bracket (f, R.zero, R.zero) (R.zero, R.zero, g) =
          (sl2Ops R).bracket (g, R.zero, R.zero) (R.zero, R.zero, f) := by
        simp only [sl2Ops, alg_mul_zero hR, hR.2.2.2.2.2.2.2.2.1 R.zero]
        simp only [hR.2.2.2.2.2.2.2.2.1 f g]
      rw [hbr_eq, ← h2] at h1
      simp only [kassel2Form, cyclic_zero_left hR hα, K.zero_add, K.add_zero] at h1
      rw [cyclic_anti hα f g] at h1
      have hsum : K.add (α f g) (α f g) = K.zero := by
        have := congrArg (K.add (α f g)) h1
        rw [k_add_neg_cancel] at this; exact this
      exact k_eq_zero_of_add_self K hsum
    · intro hzero
      refine ⟨fun _ => K.zero,
        ⟨fun _ _ => (K.add_zero K.zero).symm, fun c _ => (k_mul_zero K c).symm⟩,
        fun x y => by simp [kassel2Form, hzero, K.add_zero]⟩

/-! ### 7. One-Variable `HC¹(K[T]) = 0` & Positive-Degree `sl₂⁺` (Conjuncts 11, 12, 13) -/

private def poly1Mon (K : CharZeroFieldData) (n : Nat) : Poly1 K :=
  ⟨fun k => if k = n then K.one else K.zero,
   ⟨n + 1, fun k hk => by dsimp; have hne : k ≠ n := (by omega); simp [hne]⟩⟩

private lemma poly1Mon_mul (K : CharZeroFieldData) (a b : Nat) :
    poly1Mul K (poly1Mon K a) (poly1Mon K b) = poly1Mon K (a + b) := by
  apply poly1_ext; intro n
  simp only [poly1Mul, poly1Mon]
  by_cases hn : n = a + b
  · subst hn
    rw [finSum_single K _ (a + b + 1) a (by omega) (fun i _ hi => by simp [hi, k_zero_mul])]
    have : a + b - a = b := by omega
    simp [this, K.one_mul]
  · simp only [hn, ↓reduceIte]
    apply finSum_zero; intro i _
    by_cases hi : i = a
    · subst hi
      have hne : n - i ≠ b := by omega
      simp [hne, k_mul_zero]
    · simp [hi, k_zero_mul]

private lemma cyclic_poly1_zero (K : CharZeroFieldData)
    (α : Poly1 K → Poly1 K → K.Carrier) (hα : IsCyclic1Cocycle (poly1AlgOps K) α)
    (f g : Poly1 K) : α f g = K.zero := by
  have hR := isCommAlg_poly1 K
  have h1 : ∀ h : Poly1 K, α (poly1Mon K 0) h = K.zero := fun h => by
    have hcyc := hα.2.2.2.2.2 (poly1Mon K 0) (poly1Mon K 0) h
    have hmon0 : poly1Mon K 0 = (poly1AlgOps K).one := rfl
    rw [hmon0, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1] at hcyc
    rw [cyclic_anti hα (poly1AlgOps K).one h] at hcyc
    rw [K.add_assoc, K.add_comm (K.neg (α (poly1AlgOps K).one h)), ← K.add_assoc,
        k_add_neg_cancel, K.zero_add] at hcyc
    have := congrArg K.neg hcyc; rw [k_neg_neg, k_neg_zero] at this; exact this
  have hmon : ∀ d n m, n + m = d → α (poly1Mon K n) (poly1Mon K m) = K.zero := by
    intro d
    cases d with
    | zero =>
        intro n m hnm
        have hn : n = 0 := by omega
        subst hn; exact h1 _
    | succ d' =>
        -- For fixed d = d' + 1, prove α(T^k, T^{d-k}) = -k * α(T^{d'}, T) by induction on k!
        let v := α (poly1Mon K d') (poly1Mon K 1)
        have hstep : ∀ k, k ≤ d' + 1 →
            α (poly1Mon K k) (poly1Mon K (d' + 1 - k)) =
              K.neg (K.mul (ofNatAux K.zero K.one K.add k) v) := by
          intro k hk
          induction k with
          | zero =>
              simp only [Nat.sub_zero, ofNatAux, k_zero_mul, k_neg_zero]
              exact h1 _
          | succ k ih =>
              have hcyc := hα.2.2.2.2.2 (poly1Mon K k) (poly1Mon K 1) (poly1Mon K (d' + 1 - (k + 1)))
              simp only [poly1Mon_mul] at hcyc
              have he1 : 1 + (d' + 1 - (k + 1)) = d' + 1 - k := by omega
              have he2 : d' + 1 - (k + 1) + k = d' := by omega
              rw [he1, he2, cyclic_anti hα (poly1Mon K k) (poly1Mon K (d' + 1 - k)),
                  ih (by omega), k_neg_neg] at hcyc
              have hres : α (poly1Mon K (k + 1)) (poly1Mon K (d' + 1 - (k + 1))) =
                  K.neg (K.add (K.mul (ofNatAux K.zero K.one K.add k) v) v) := by
                apply k_add_left_cancel K (a := K.add (K.mul (ofNatAux K.zero K.one K.add k) v) v)
                rw [k_add_neg_cancel, K.add_comm, ← K.add_assoc]; exact hcyc
              rw [hres]; congr 1
              simp only [ofNatAux, K.right_distrib, K.one_mul]
        have hd0 : α (poly1Mon K (d' + 1)) (poly1Mon K 0) = K.zero := by
          rw [cyclic_anti hα, h1, k_neg_zero]
        have htop := hstep (d' + 1) (Nat.le_refl _)
        rw [Nat.sub_self, hd0] at htop
        have hmul0 : K.mul (ofNatAux K.zero K.one K.add (d' + 1)) v = K.zero := by
          have := congrArg K.neg htop; rw [k_neg_zero, k_neg_neg] at this; exact this.symm
        have hv0 : v = K.zero := k_mul_eq_zero_left K (K.nat_ne_zero d') hmul0
        intro n m hnm
        have hm : m = d' + 1 - n := by omega
        rw [hm, hstep n (by omega), hv0, k_mul_zero, k_neg_zero]
  -- Every polynomial is a finite sum of `c_i • T^i`
  have hsum_poly : ∀ (p : Poly1 K) (N : Nat), (∀ n, N ≤ n → p.1 n = K.zero) →
      ∀ (q : Poly1 K), (∀ n, α (poly1Mon K n) q = K.zero) → α p q = K.zero := by
    intro p N hN q hq
    induction N generalizing p with
    | zero =>
        have hp : p = (poly1AlgOps K).zero :=
          poly1_ext (fun n => by rw [hN n (Nat.zero_le n)]; simp [poly1Const])
        rw [hp]; exact cyclic_zero_left hR hα q
    | succ N ih =>
        let p' : Poly1 K := ⟨fun k => if k < N then p.1 k else K.zero,
          ⟨N, fun k hk => by dsimp; have h : ¬ (k < N) := (by omega); simp [h]⟩⟩
        have hp_eq : p = poly1Add K p' (poly1Smul K (p.1 N) (poly1Mon K N)) := by
          apply poly1_ext; intro k
          simp only [poly1Add, poly1Smul, poly1Mon, p']
          by_cases hk : k < N
          · have hne : k ≠ N := by omega
            simp [hk, hne, k_mul_zero, K.add_zero]
          · by_cases hke : k = N
            · subst hke; simp [K.mul_one, K.zero_add]
            · have hge : N + 1 ≤ k := by omega
              simp [hk, hke, hN k hge, k_mul_zero, K.add_zero]
        rw [hp_eq, hα.1, hα.2.1, hq N, k_mul_zero, K.add_zero]
        exact ih p' (fun k hk => by dsimp [p']; have h : ¬ (k < N) := (by omega); simp [h])
  rcases f.2 with ⟨Nf, hNf⟩
  rcases g.2 with ⟨Ng, hNg⟩
  apply hsum_poly f Nf hNf g
  intro n
  rw [cyclic_anti hα]
  have h0 : α g (poly1Mon K n) = K.zero :=
    hsum_poly g Ng hNg (poly1Mon K n) (fun m => hmon (m + n) m n rfl)
  rw [h0, k_neg_zero]

private lemma sl2Plus_three_cocycles (K : CharZeroFieldData) :
    ∃ (β₁ β₂ β₃ : (sl2PlusOps K).Carrier → K.Carrier),
      IsCE1Cocycle (sl2PlusOps K) β₁ ∧
      IsCE1Cocycle (sl2PlusOps K) β₂ ∧
      IsCE1Cocycle (sl2PlusOps K) β₃ ∧
      ∀ c₁ c₂ c₃ : K.Carrier,
        (∀ x, K.add (K.add (K.mul c₁ (β₁ x)) (K.mul c₂ (β₂ x)))
                    (K.mul c₃ (β₃ x)) = K.zero) →
        c₁ = K.zero ∧ c₂ = K.zero ∧ c₃ = K.zero := by
  let β₁ : (sl2PlusOps K).Carrier → K.Carrier := fun x => x.1.1.1 1
  let β₂ : (sl2PlusOps K).Carrier → K.Carrier := fun x => x.2.1.1.1 1
  let β₃ : (sl2PlusOps K).Carrier → K.Carrier := fun x => x.2.2.1.1 1
  have hmul1 : ∀ p q : Poly1Plus K, (poly1PlusMul K p q).1.1 1 = K.zero := fun p q => by
    simp only [poly1PlusMul, poly1Mul, finSum, p.2, q.2, k_zero_mul, k_mul_zero, K.zero_add]
  refine ⟨β₁, β₂, β₃,
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩,
     fun x y => by simp [β₁, sl2PlusOps, poly1PlusAdd, poly1PlusNeg, poly1Add, poly1Neg, hmul1, k_neg_zero, K.add_zero]⟩,
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩,
     fun x y => by simp [β₂, sl2PlusOps, poly1PlusAdd, poly1PlusNeg, poly1Add, poly1Neg, hmul1, k_neg_zero, K.add_zero]⟩,
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩,
     fun x y => by simp [β₃, sl2PlusOps, poly1PlusAdd, poly1PlusNeg, poly1Add, poly1Neg, hmul1, k_neg_zero, K.add_zero]⟩,
    fun c₁ c₂ c₃ h => ?_⟩
  let z : Poly1Plus K := ⟨poly1Const K K.zero, rfl⟩
  let t : Poly1Plus K := ⟨poly1X K, rfl⟩
  have h1 := h (t, z, z)
  have h2 := h (z, t, z)
  have h3 := h (z, z, t)
  simp [β₁, β₂, β₃, t, z, poly1X, poly1Const, K.mul_one, k_mul_zero, K.zero_add, K.add_zero] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### 8. Two-Variable Jacobian Cyclic 1-Cocycles & Infinite-Dimensional `H²` (Conjuncts 14 & 15) -/

private lemma poly2D1_add (K : CharZeroFieldData) (f g : Poly2 K) :
    poly2D1 K (poly2Add K f g) = poly2Add K (poly2D1 K f) (poly2D1 K g) := by
  apply poly2_ext; intro i j; exact K.left_distrib _ _ _

private lemma poly2D1_smul (K : CharZeroFieldData) (c : K.Carrier) (f : Poly2 K) :
    poly2D1 K (poly2Smul K c f) = poly2Smul K c (poly2D1 K f) := by
  apply poly2_ext; intro i j
  simp only [poly2D1, poly2Smul, ← K.mul_assoc, K.mul_comm _ c]

private lemma poly2D2_add (K : CharZeroFieldData) (f g : Poly2 K) :
    poly2D2 K (poly2Add K f g) = poly2Add K (poly2D2 K f) (poly2D2 K g) := by
  apply poly2_ext; intro i j; exact K.left_distrib _ _ _

private lemma poly2D2_smul (K : CharZeroFieldData) (c : K.Carrier) (f : Poly2 K) :
    poly2D2 K (poly2Smul K c f) = poly2Smul K c (poly2D2 K f) := by
  apply poly2_ext; intro i j
  simp only [poly2D2, poly2Smul, ← K.mul_assoc, K.mul_comm _ c]

private lemma poly2D1_mul (K : CharZeroFieldData) (f g : Poly2 K) :
    poly2D1 K (poly2Mul K f g) =
      poly2Add K (poly2Mul K (poly2D1 K f) g) (poly2Mul K f (poly2D1 K g)) := by
  apply poly2_ext; intro i j
  simp only [poly2D1, poly2Mul, poly2Add]
  rw [finSum_mul_left, ← finSum_add]
  -- Split `finSum (i + 2)` at `0` and `i + 1`!
  -- Actually: `(i + 1) * ∑_{a=0}^{i+1} ∑_{b=0}^j f(a,b) g(i+1-a, j-b)`
  -- = `∑_{a=0}^{i+1} (a + (i + 1 - a)) * ∑_{b=0}^j f(a,b) g(i+1-a, j-b)`
  -- = `∑_{a=1}^{i+1} a * (...) + ∑_{a=0}^i (i + 1 - a) * (...)`
  -- = `∑_{a=0}^i (a+1) * f(a+1, b) g(i-a, j-b) + ∑_{a=0}^i (i-a+1) * f(a, b) g(i-a+1, j-b)`!
  have hsplit : finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add (i + 1))
      (finSum K (fun b => K.mul (f.1 a b) (g.1 (i + 1 - a) (j - b))) (j + 1))) (i + 2) =
    K.add
      (finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add a)
        (finSum K (fun b => K.mul (f.1 a b) (g.1 (i + 1 - a) (j - b))) (j + 1))) (i + 2))
      (finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add (i + 1 - a))
        (finSum K (fun b => K.mul (f.1 a b) (g.1 (i + 1 - a) (j - b))) (j + 1))) (i + 2)) := by
    rw [← finSum_add]
    apply finSum_congr; intro a ha
    rw [← K.right_distrib, ← k_ofNat_add]
    congr 2; omega
  rw [hsplit]
  have h1 : finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add a)
      (finSum K (fun b => K.mul (f.1 a b) (g.1 (i + 1 - a) (j - b))) (j + 1))) (i + 2) =
    finSum K (fun a => finSum K (fun b => K.mul (K.mul (ofNatAux K.zero K.one K.add (a + 1))
      (f.1 (a + 1) b)) (g.1 (i - a) (j - b))) (j + 1)) (i + 1) := by
    rw [finSum_succ_first]
    simp only [ofNatAux, k_zero_mul, K.zero_add]
    apply finSum_congr; intro a ha
    rw [finSum_mul_left]
    apply finSum_congr; intro b _
    rw [← K.mul_assoc, show i + 1 - (a + 1) = i - a by omega]
  have h2 : finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add (i + 1 - a))
      (finSum K (fun b => K.mul (f.1 a b) (g.1 (i + 1 - a) (j - b))) (j + 1))) (i + 2) =
    finSum K (fun a => finSum K (fun b => K.mul (f.1 a b)
      (K.mul (ofNatAux K.zero K.one K.add (i - a + 1)) (g.1 (i - a + 1) (j - b)))) (j + 1)) (i + 1) := by
    change K.add
      (finSum K (fun a => K.mul (ofNatAux K.zero K.one K.add (i + 1 - a))
        (finSum K (fun b => K.mul (f.1 a b) (g.1 (i + 1 - a) (j - b))) (j + 1))) (i + 1))
      (K.mul (ofNatAux K.zero K.one K.add (i + 1 - (i + 1)))
        (finSum K (fun b => K.mul (f.1 (i + 1) b) (g.1 (i + 1 - (i + 1)) (j - b))) (j + 1))) = _
    rw [Nat.sub_self, ofNatAux, k_zero_mul, K.add_zero]
    apply finSum_congr; intro a ha
    rw [finSum_mul_left]
    apply finSum_congr; intro b _
    have hsub : i + 1 - a = i - a + 1 := by omega
    rw [hsub, ← K.mul_assoc, K.mul_comm (ofNatAux K.zero K.one K.add (i - a + 1)), K.mul_assoc]
  rw [h1, h2, ← finSum_add]

private lemma poly2D2_mul (K : CharZeroFieldData) (f g : Poly2 K) :
    poly2D2 K (poly2Mul K f g) =
      poly2Add K (poly2Mul K (poly2D2 K f) g) (poly2Mul K f (poly2D2 K g)) := by
  apply poly2_ext; intro i j
  simp only [poly2D2, poly2Mul, poly2Add]
  rw [finSum_mul_left, ← finSum_add]
  apply finSum_congr; intro a _
  rw [finSum_mul_left]
  have hsplit : finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add (j + 1))
      (K.mul (f.1 a b) (g.1 (i - a) (j + 1 - b)))) (j + 2) =
    K.add
      (finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add b)
        (K.mul (f.1 a b) (g.1 (i - a) (j + 1 - b)))) (j + 2))
      (finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add (j + 1 - b))
        (K.mul (f.1 a b) (g.1 (i - a) (j + 1 - b)))) (j + 2)) := by
    rw [← finSum_add]
    apply finSum_congr; intro b hb
    rw [← K.right_distrib, ← k_ofNat_add]; congr 2; omega
  rw [hsplit]
  have h1 : finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add b)
      (K.mul (f.1 a b) (g.1 (i - a) (j + 1 - b)))) (j + 2) =
    finSum K (fun b => K.mul (K.mul (ofNatAux K.zero K.one K.add (b + 1))
      (f.1 a (b + 1))) (g.1 (i - a) (j - b))) (j + 1) := by
    rw [finSum_succ_first]
    simp only [ofNatAux, k_zero_mul, K.zero_add]
    apply finSum_congr; intro b _
    rw [← K.mul_assoc, show j + 1 - (b + 1) = j - b by omega]
  have h2 : finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add (j + 1 - b))
      (K.mul (f.1 a b) (g.1 (i - a) (j + 1 - b)))) (j + 2) =
    finSum K (fun b => K.mul (f.1 a b)
      (K.mul (ofNatAux K.zero K.one K.add (j - b + 1)) (g.1 (i - a) (j - b + 1)))) (j + 1) := by
    change K.add
      (finSum K (fun b => K.mul (ofNatAux K.zero K.one K.add (j + 1 - b))
        (K.mul (f.1 a b) (g.1 (i - a) (j + 1 - b)))) (j + 1))
      (K.mul (ofNatAux K.zero K.one K.add (j + 1 - (j + 1)))
        (K.mul (f.1 a (j + 1)) (g.1 (i - a) (j + 1 - (j + 1))))) = _
    rw [Nat.sub_self, ofNatAux, k_zero_mul, K.add_zero]
    apply finSum_congr; intro b hb
    have hsub : j + 1 - b = j - b + 1 := by omega
    rw [hsub, ← K.mul_assoc, K.mul_comm (ofNatAux K.zero K.one K.add (j - b + 1)), K.mul_assoc]
  rw [h1, h2]

private lemma jacobian_isCyclic (K : CharZeroFieldData) (m n : Nat) :
    IsCyclic1Cocycle (poly2AlgOps K) (jacobianForm K m n) := by
  have hR := isCommAlg_poly2 K
  have h4 := k_add4 K
  have hmul_rdist : ∀ a b c : Poly2 K, poly2Mul K (poly2Add K a b) c = poly2Add K (poly2Mul K a c) (poly2Mul K b c) :=
    alg_right_distrib hR
  have hmul_ldist : ∀ a b c : Poly2 K, poly2Mul K a (poly2Add K b c) = poly2Add K (poly2Mul K a b) (poly2Mul K a c) :=
    hR.2.2.2.2.2.2.2.2.2.1
  have hneg_add : ∀ a b : Poly2 K, poly2Neg K (poly2Add K a b) = poly2Add K (poly2Neg K a) (poly2Neg K b) :=
    alg_neg_add hR
  have hsmul_mul : ∀ c (a b : Poly2 K), poly2Mul K (poly2Smul K c a) b = poly2Smul K c (poly2Mul K a b) :=
    hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmul_smul : ∀ c (a b : Poly2 K), poly2Mul K a (poly2Smul K c b) = poly2Smul K c (poly2Mul K a b) :=
    alg_mul_smul hR
  have hsmul_neg : ∀ c (a : Poly2 K), poly2Smul K c (poly2Neg K a) = poly2Neg K (poly2Smul K c a) :=
    alg_smul_neg hR
  have hmul_comm : ∀ a b : Poly2 K, poly2Mul K a b = poly2Mul K b a := hR.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f1 f2 g
    change jacobianForm K m n (poly2Add K f1 f2) g = _
    simp only [jacobianForm, poly2D1_add, poly2D2_add, hmul_rdist, hneg_add]
    simp only [poly2Add, poly2Neg]
    exact h4 _ _ _ _
  · intro c f g
    change jacobianForm K m n (poly2Smul K c f) g = _
    simp only [jacobianForm, poly2D1_smul, poly2D2_smul, hsmul_mul, ← hsmul_neg]
    simp only [poly2Add, poly2Neg, poly2Smul, K.left_distrib]
  · intro f g1 g2
    change jacobianForm K m n f (poly2Add K g1 g2) = _
    simp only [jacobianForm, poly2D1_add, poly2D2_add, hmul_ldist, hneg_add]
    simp only [poly2Add, poly2Neg]
    exact h4 _ _ _ _
  · intro c f g
    change jacobianForm K m n f (poly2Smul K c g) = _
    simp only [jacobianForm, poly2D1_smul, poly2D2_smul, hmul_smul, ← hsmul_neg]
    simp only [poly2Add, poly2Neg, poly2Smul, K.left_distrib]
  · intro f
    simp only [jacobianForm, hmul_comm (poly2D2 K f) (poly2D1 K f)]
    have hz0 : (poly2AlgOps K).zero.1 m n = K.zero := by simp [poly2Const]
    have h1 := alg_add_neg_cancel hR (poly2Mul K (poly2D1 K f) (poly2D2 K f))
    exact (congrFun (congrFun (congrArg Subtype.val h1) m) n).trans hz0
  · -- Cyclic identity: ∂₁(fg)∂₂h - ∂₂(fg)∂₁h + cyclic = 0
    intro f g h
    let J : Poly2 K → Poly2 K → Poly2 K := fun u v =>
      poly2Add K (poly2Mul K (poly2D1 K u) (poly2D2 K v))
        (poly2Neg K (poly2Mul K (poly2D2 K u) (poly2D1 K v)))
    suffices hJ : poly2Add K (poly2Add K (J (poly2Mul K f g) h) (J (poly2Mul K g h) f))
        (J (poly2Mul K h f) g) = (poly2AlgOps K).zero by
      have hz0 : (poly2AlgOps K).zero.1 m n = K.zero := by simp [poly2Const]
      exact (congrFun (congrFun (congrArg Subtype.val hJ) m) n).trans hz0
    have hexp : ∀ u v w : Poly2 K,
        J (poly2Mul K u v) w =
          poly2Add K
            (poly2Add K (poly2Mul K (poly2Mul K (poly2D1 K u) v) (poly2D2 K w))
                        (poly2Neg K (poly2Mul K (poly2Mul K (poly2D2 K u) v) (poly2D1 K w))))
            (poly2Add K (poly2Mul K (poly2Mul K u (poly2D1 K v)) (poly2D2 K w))
                        (poly2Neg K (poly2Mul K (poly2Mul K u (poly2D2 K v)) (poly2D1 K w)))) := by
      intro u v w
      simp only [J, poly2D1_mul, poly2D2_mul, hmul_rdist, hneg_add]
      exact alg_add4 hR _ _ _ _
    rw [hexp f g h, hexp g h f, hexp h f g]
    -- Every term `u · ∂₁v · ∂₂w` appears once with + and once with -!
    have hmul_assoc : ∀ a b c : Poly2 K, poly2Mul K (poly2Mul K a b) c = poly2Mul K a (poly2Mul K b c) :=
      hR.2.2.2.2.2.1
    have hcomm3 : ∀ a b c : Poly2 K, poly2Mul K (poly2Mul K a b) c = poly2Mul K (poly2Mul K b a) c :=
      fun a b c => by rw [hmul_comm a b]
    have hrot : ∀ a b c : Poly2 K, poly2Mul K (poly2Mul K a b) c = poly2Mul K (poly2Mul K c a) b :=
      fun a b c => by rw [hmul_assoc, hmul_comm b c, ← hmul_assoc, hmul_comm a c]
    have e1 : poly2Mul K (poly2Mul K (poly2D1 K h) f) (poly2D2 K g) =
        poly2Mul K (poly2Mul K f (poly2D2 K g)) (poly2D1 K h) := by
      rw [hrot (poly2D1 K h) f (poly2D2 K g), hcomm3 (poly2D2 K g) (poly2D1 K h) f]
      rw [hrot (poly2D1 K h) (poly2D2 K g) f, hrot f (poly2D1 K h) (poly2D2 K g)]
      exact hcomm3 _ _ _
    have e2 : poly2Mul K (poly2Mul K (poly2D2 K h) f) (poly2D1 K g) =
        poly2Mul K (poly2Mul K f (poly2D1 K g)) (poly2D2 K h) := by
      rw [hrot (poly2D2 K h) f (poly2D1 K g), hcomm3 (poly2D1 K g) (poly2D2 K h) f]
      rw [hrot (poly2D2 K h) (poly2D1 K g) f, hrot f (poly2D2 K h) (poly2D1 K g)]
      exact hcomm3 _ _ _
    have e3 : poly2Mul K (poly2Mul K h (poly2D1 K f)) (poly2D2 K g) =
        poly2Mul K (poly2Mul K (poly2D2 K g) h) (poly2D1 K f) := by
      rw [hrot h (poly2D1 K f) (poly2D2 K g)]
    have e4 : poly2Mul K (poly2Mul K h (poly2D2 K f)) (poly2D1 K g) =
        poly2Mul K (poly2Mul K (poly2D1 K g) h) (poly2D2 K f) := by
      rw [hrot h (poly2D2 K f) (poly2D1 K g)]
    have e5 : poly2Mul K (poly2Mul K g (poly2D1 K h)) (poly2D2 K f) =
        poly2Mul K (poly2Mul K (poly2D2 K f) g) (poly2D1 K h) := by
      rw [hrot g (poly2D1 K h) (poly2D2 K f)]
    have e6 : poly2Mul K (poly2Mul K g (poly2D2 K h)) (poly2D1 K f) =
        poly2Mul K (poly2Mul K (poly2D1 K f) g) (poly2D2 K h) := by
      rw [hrot g (poly2D2 K h) (poly2D1 K f)]
    rw [e1, e2, e3, e4, e5, e6]
    have hadd4 : ∀ a b c d : Poly2 K,
        poly2Add K (poly2Add K a b) (poly2Add K c d) = poly2Add K (poly2Add K a c) (poly2Add K b d) :=
      alg_add4 hR
    have hadd_comm : ∀ a b : Poly2 K, poly2Add K a b = poly2Add K b a := hR.2.2.2.1
    have hadd_zero : ∀ a : Poly2 K, poly2Add K a (poly2AlgOps K).zero = a := hR.2.2.1
    have hcancel : ∀ a b : Poly2 K,
        poly2Add K (poly2Add K a (poly2Neg K b)) (poly2Add K b (poly2Neg K a)) = (poly2AlgOps K).zero :=
      alg_cancel_pair hR
    have h6 : ∀ a b c d e f : Poly2 K,
        poly2Add K (poly2Add K (poly2Add K (poly2Add K a (poly2Neg K b)) (poly2Add K c (poly2Neg K d)))
                               (poly2Add K (poly2Add K e (poly2Neg K f)) (poly2Add K b (poly2Neg K a))))
                   (poly2Add K (poly2Add K d (poly2Neg K c)) (poly2Add K f (poly2Neg K e))) =
          (poly2AlgOps K).zero := by
      intro a b c d e f
      rw [hadd4 (poly2Add K a (poly2Neg K b)) (poly2Add K c (poly2Neg K d))
                (poly2Add K e (poly2Neg K f)) (poly2Add K b (poly2Neg K a))]
      rw [hadd_comm (poly2Add K a (poly2Neg K b)) (poly2Add K e (poly2Neg K f))]
      rw [hadd4 (poly2Add K e (poly2Neg K f)) (poly2Add K a (poly2Neg K b))
                (poly2Add K c (poly2Neg K d)) (poly2Add K b (poly2Neg K a))]
      rw [hcancel a b, hadd_zero]
      rw [hadd4 (poly2Add K e (poly2Neg K f)) (poly2Add K c (poly2Neg K d))
                (poly2Add K d (poly2Neg K c)) (poly2Add K f (poly2Neg K e))]
      rw [hadd_comm (poly2Add K c (poly2Neg K d)) (poly2Add K f (poly2Neg K e))]
      rw [hadd4 (poly2Add K e (poly2Neg K f)) (poly2Add K d (poly2Neg K c))
                (poly2Add K f (poly2Neg K e)) (poly2Add K c (poly2Neg K d))]
      rw [hcancel e f, hcancel d c, hadd_zero]
    exact h6 _ _ _ _ _ _

private def poly2Mon (K : CharZeroFieldData) (a b : Nat) : Poly2 K :=
  ⟨fun i j => if i = a ∧ j = b then K.one else K.zero,
   ⟨a + b + 1, fun i j hij => by
     have hne : ¬ (i = a ∧ j = b) := by omega
     simp [hne]⟩⟩

private lemma jacobian_mon_eval (K : CharZeroFieldData) (m' n' m n : Nat) :
    jacobianForm K m' n' (poly2Mon K (m + 1) 0) (poly2Mon K 0 (n + 1)) =
      if m' = m ∧ n' = n then
        K.mul (ofNatAux K.zero K.one K.add (m + 1)) (ofNatAux K.zero K.one K.add (n + 1))
      else K.zero := by
  simp only [jacobianForm, poly2Add, poly2Neg, poly2Mul, poly2D1, poly2D2, poly2Mon]
  have h2 : finSum K (fun a => finSum K (fun b =>
      K.mul (K.mul (ofNatAux K.zero K.one K.add (b + 1)) (if a = m + 1 ∧ b + 1 = 0 then K.one else K.zero))
            (K.mul (ofNatAux K.zero K.one K.add (m' - a + 1)) (if m' - a + 1 = 0 ∧ n' - b = n + 1 then K.one else K.zero)))
      (n' + 1)) (m' + 1) = K.zero := by
    apply finSum_zero; intro a _; apply finSum_zero; intro b _
    simp [k_mul_zero]
  rw [h2, k_neg_zero, K.add_zero]
  by_cases hmn : m' = m ∧ n' = n
  · rcases hmn with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [finSum_single K _ (m' + 1) m' (Nat.lt_succ_self m') (fun a ha hne =>
      finSum_zero K _ (n' + 1) (fun b _ => by
        have : ¬ (a = m' ∧ b = 0) := by omega
        simp [this, k_mul_zero, k_zero_mul]))]
    rw [finSum_single K _ (n' + 1) 0 (Nat.zero_lt_succ n') (fun b _ hne => by
      simp [hne, k_mul_zero, k_zero_mul])]
    simp [Nat.sub_self, Nat.sub_zero, K.mul_one]
  · simp only [hmn, ↓reduceIte]
    apply finSum_zero; intro a ha; apply finSum_zero; intro b hb
    by_cases h1 : a = m ∧ b = 0
    · by_cases h2' : m' - a = 0 ∧ n' - b = n
      · exfalso; apply hmn; omega
      · simp [h2', k_mul_zero]
    · simp [h1, k_mul_zero, k_zero_mul]

private def jacobianComboAlpha (K : CharZeroFieldData) :
    List (K.Carrier × Nat × Nat) → Poly2 K → Poly2 K → K.Carrier
  | [], _, _ => K.zero
  | (c, m, n) :: rest, f, g =>
      K.add (K.mul c (jacobianForm K m n f g)) (jacobianComboAlpha K rest f g)

private lemma jacobianComboAlpha_isCyclic (K : CharZeroFieldData)
    (terms : List (K.Carrier × Nat × Nat)) :
    IsCyclic1Cocycle (poly2AlgOps K) (jacobianComboAlpha K terms) := by
  have h4 := k_add4 K
  induction terms with
  | nil =>
      refine ⟨fun _ _ _ => (K.add_zero K.zero).symm, fun c _ _ => (k_mul_zero K c).symm,
        fun _ _ _ => (K.add_zero K.zero).symm, fun c _ _ => (k_mul_zero K c).symm,
        fun _ => rfl, fun _ _ _ => by simp [jacobianComboAlpha, K.add_zero]⟩
  | cons t rest ih =>
      rcases t with ⟨c, m, n⟩
      have hj := jacobian_isCyclic K m n
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro f1 f2 g; simp only [jacobianComboAlpha, hj.1, ih.1, K.left_distrib]; exact h4 _ _ _ _
      · intro d f g
        simp only [jacobianComboAlpha, hj.2.1, ih.2.1, K.left_distrib, ← K.mul_assoc, K.mul_comm c d]
      · intro f g1 g2; simp only [jacobianComboAlpha, hj.2.2.1, ih.2.2.1, K.left_distrib]; exact h4 _ _ _ _
      · intro d f g
        simp only [jacobianComboAlpha, hj.2.2.2.1, ih.2.2.2.1, K.left_distrib, ← K.mul_assoc, K.mul_comm c d]
      · intro f; simp only [jacobianComboAlpha, hj.2.2.2.2.1, ih.2.2.2.2.1, k_mul_zero, K.add_zero]
      · intro f g h
        simp only [jacobianComboAlpha]
        rw [h4 (K.mul c _) (jacobianComboAlpha K rest _ _),
            h4 (K.add (K.mul c _) (K.mul c _)) (K.add (jacobianComboAlpha K rest _ _) (jacobianComboAlpha K rest _ _))
              (K.mul c _) (jacobianComboAlpha K rest _ _),
            ← K.left_distrib, ← K.left_distrib, hj.2.2.2.2.2, k_mul_zero, ih.2.2.2.2.2, K.add_zero]

private lemma jacobianKasselCombo_eq (K : CharZeroFieldData)
    (terms : List (K.Carrier × Nat × Nat)) (x y : (sl2Ops (poly2AlgOps K)).Carrier) :
    jacobianKasselCombo K terms x y =
      kassel2Form (poly2AlgOps K) (jacobianComboAlpha K terms) x y := by
  have h4 := k_add4 K
  induction terms with
  | nil => simp [jacobianKasselCombo, kassel2Form, jacobianComboAlpha, K.add_zero]
  | cons t rest ih =>
      rcases t with ⟨c, m, n⟩
      simp only [jacobianKasselCombo, kassel2Form, jacobianComboAlpha, ih, K.left_distrib]
      rw [h4, h4 (K.mul c (jacobianForm K m n x.2.1 y.2.1)),
          h4 (K.mul c (jacobianForm K m n x.1 y.2.2))]

private lemma jacobianKasselCombo_linindep (K : CharZeroFieldData)
    (terms : List (K.Carrier × Nat × Nat))
    (hdist : PairwiseDistinctPairs terms)
    (hcob : IsCE2Coboundary (sl2Ops (poly2AlgOps K)) (jacobianKasselCombo K terms)) :
    ∀ t, t ∈ terms → t.1 = K.zero := by
  have hcob' : IsCE2Coboundary (sl2Ops (poly2AlgOps K))
      (kassel2Form (poly2AlgOps K) (jacobianComboAlpha K terms)) := by
    rcases hcob with ⟨β, hβ, hω⟩
    exact ⟨β, hβ, fun x y => by rw [← jacobianKasselCombo_eq, hω]⟩
  have hzero := ((kassel2_cocycle_and_criterion K (poly2AlgOps K) (jacobianComboAlpha K terms)
    (isCommAlg_poly2 K) (jacobianComboAlpha_isCyclic K terms)).2.mp hcob')
  have heval_list : ∀ (L : List (K.Carrier × Nat × Nat)) (m n : Nat),
      (∀ u, u ∈ L → u.2 ≠ (m, n)) →
      jacobianComboAlpha K L (poly2Mon K (m + 1) 0) (poly2Mon K 0 (n + 1)) = K.zero := by
    intro L m n hne
    induction L with
    | nil => rfl
    | cons u rest ih =>
        rcases u with ⟨c, m', n'⟩
        simp only [jacobianComboAlpha, jacobian_mon_eval]
        have hne1 : ¬ (m' = m ∧ n' = n) := fun ⟨hm, hn⟩ =>
          hne (c, m', n') (List.Mem.head rest) (by rw [hm, hn])
        simp only [hne1, ↓reduceIte, k_mul_zero, K.zero_add]
        exact ih (fun v hv => hne v (List.Mem.tail _ hv))
  have hmem : ∀ (L : List (K.Carrier × Nat × Nat)), PairwiseDistinctPairs L →
      (∀ m n, jacobianComboAlpha K L (poly2Mon K (m + 1) 0) (poly2Mon K 0 (n + 1)) = K.zero) →
      ∀ t, t ∈ L → t.1 = K.zero := by
    intro L
    induction L with
    | nil => intro _ _ t ht; cases ht
    | cons u rest ih =>
        rcases u with ⟨c, m, n⟩
        intro ⟨hhead, htail⟩ hval t ht
        have hc0 : c = K.zero := by
          have hv := hval m n
          simp only [jacobianComboAlpha, jacobian_mon_eval, and_self, ↓reduceIte] at hv
          rw [heval_list rest m n hhead, K.add_zero] at hv
          have hmn_ne : K.mul (ofNatAux K.zero K.one K.add (m + 1))
              (ofNatAux K.zero K.one K.add (n + 1)) ≠ K.zero := fun h0 =>
            K.nat_ne_zero n (k_mul_eq_zero_left K (K.nat_ne_zero m) h0)
          rw [K.mul_comm] at hv
          exact k_mul_eq_zero_left K hmn_ne hv
        cases ht with
        | head => exact hc0
        | tail _ htr =>
            apply ih htail (fun m' n' => ?_) t htr
            have hv := hval m' n'
            simp only [jacobianComboAlpha, hc0, k_zero_mul, K.zero_add] at hv
            exact hv
  exact hmem terms hdist (fun m n => hzero _ _)

end OMA.P_mo_177645

theorem OMA.solution : type_of% @OMA.S_mo_177645.main := by
  intro K
  exact ⟨OMA.P_mo_177645.isCommAlg_poly1 K,
    OMA.P_mo_177645.isCommAlg_poly2 K,
    fun R hR => OMA.P_mo_177645.isLieAlg_sl2_b2 R hR,
    OMA.P_mo_177645.isLieAlg_sl2Plus K,
    OMA.P_mo_177645.not_pushout_sl2Poly K,
    fun P ι₁ ι₂ Ψ hP hΨ h1 h2 => OMA.P_mo_177645.not_iso_pushout_sl2Poly K P ι₁ ι₂ Ψ hP hΨ h1 h2,
    fun β hβ => OMA.P_mo_177645.ce1_sl2_zero K (OMA.S_mo_177645.baseAlgOps K)
      (OMA.P_mo_177645.isCommAlg_base K) β hβ,
    fun ω hω => OMA.P_mo_177645.ce2_sl2_coboundary K ω hω,
    OMA.P_mo_177645.cartan3_cocycle_not_coboundary K,
    fun R α hR hα => OMA.P_mo_177645.kassel2_cocycle_and_criterion K R α hR hα,
    fun β hβ => OMA.P_mo_177645.ce1_sl2_zero K (OMA.S_mo_177645.poly1AlgOps K)
      (OMA.P_mo_177645.isCommAlg_poly1 K) β hβ,
    fun α hα => OMA.P_mo_177645.cyclic_poly1_zero K α hα,
    OMA.P_mo_177645.sl2Plus_three_cocycles K,
    fun m n => OMA.P_mo_177645.jacobian_isCyclic K m n,
    fun terms hdist hcob => OMA.P_mo_177645.jacobianKasselCombo_linindep K terms hdist hcob⟩
