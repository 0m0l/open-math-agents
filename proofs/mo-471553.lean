import OMAStatements.S_mo_471553

namespace OMA.P_mo_471553

open OMA.S_mo_471553

/-! ## Section 1: Ring, Abelian Group, and Finite Sum Lemmas -/

lemma ring_add_zero (K : CommRingData) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

lemma ring_add_neg (K : CommRingData) (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.neg_add]

lemma ring_neg_zero (K : CommRingData) : K.neg K.zero = K.zero := by
  have h := K.neg_add K.zero
  rw [ring_add_zero] at h
  exact h

lemma ring_neg_add_dist (K : CommRingData) (a b : K.carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h1 : K.add (K.add a b) (K.add (K.neg a) (K.neg b)) = K.zero := by
    rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc (K.neg a),
        ring_add_neg, ring_add_zero, ring_add_neg]
  have h2 := congrArg (K.add (K.neg (K.add a b))) h1
  rw [← K.add_assoc, K.neg_add, K.zero_add, ring_add_zero] at h2
  exact h2.symm

lemma ring_mul_zero (K : CommRingData) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h1
  rw [← K.add_assoc, K.neg_add, K.zero_add] at h2
  exact h2

lemma ring_zero_mul (K : CommRingData) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, ring_mul_zero]

lemma ring_mul_one (K : CommRingData) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

lemma ring_right_distrib (K : CommRingData) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

lemma ring_neg_mul (K : CommRingData) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  have h1 : K.add (K.mul a b) (K.mul (K.neg a) b) = K.zero := by
    rw [← ring_right_distrib, ring_add_neg, ring_zero_mul]
  have h2 := congrArg (K.add (K.neg (K.mul a b))) h1
  rw [← K.add_assoc, K.neg_add, K.zero_add, ring_add_zero] at h2
  exact h2

lemma ring_sub_eq_zero_iff (K : CommRingData) (a b : K.carrier) :
    K.sub a b = K.zero ↔ a = b := by
  constructor
  · intro h
    have h2 := congrArg (fun z => K.add z b) h
    simp only [CommRingData.sub] at h2
    rw [K.add_assoc, K.neg_add, ring_add_zero, K.zero_add] at h2
    exact h2
  · intro h
    rw [h]; exact ring_add_neg K b

lemma finSum_zero (K : CommRingData) {n : Nat} :
    K.finSum (fun _ : Fin n => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show K.add K.zero (K.finSum (fun _ : Fin n => K.zero)) = K.zero
    rw [K.zero_add, ih]

lemma finSum_congr (K : CommRingData) {n : Nat} (f g : Fin n → K.carrier)
    (h : ∀ i, f i = g i) : K.finSum f = K.finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

lemma finSum_add (K : CommRingData) {n : Nat} (f g : Fin n → K.carrier) :
    K.finSum (fun i => K.add (f i) (g i)) = K.add (K.finSum f) (K.finSum g) := by
  induction n with
  | zero => exact (K.zero_add K.zero).symm
  | succ n ih =>
    show K.add (K.add (f ⟨0, _⟩) (g ⟨0, _⟩))
           (K.finSum (fun i => K.add (f i.succ) (g i.succ))) =
         K.add (K.add (f ⟨0, _⟩) (K.finSum (fun i => f i.succ)))
           (K.add (g ⟨0, _⟩) (K.finSum (fun i => g i.succ)))
    rw [ih]
    rw [K.add_assoc, ← K.add_assoc (g ⟨0, _⟩), K.add_comm (g ⟨0, _⟩),
        K.add_assoc (K.finSum (fun i => f i.succ)), ← K.add_assoc]

lemma finSum_neg (K : CommRingData) {n : Nat} (f : Fin n → K.carrier) :
    K.finSum (fun i => K.neg (f i)) = K.neg (K.finSum f) := by
  induction n with
  | zero => exact (ring_neg_zero K).symm
  | succ n ih =>
    show K.add (K.neg (f ⟨0, _⟩)) (K.finSum (fun i => K.neg (f i.succ))) =
         K.neg (K.add (f ⟨0, _⟩) (K.finSum (fun i => f i.succ)))
    rw [ih, ring_neg_add_dist]

lemma finSum_smul (K : CommRingData) {n : Nat} (c : K.carrier) (f : Fin n → K.carrier) :
    K.finSum (fun i => K.mul c (f i)) = K.mul c (K.finSum f) := by
  induction n with
  | zero => exact (ring_mul_zero K c).symm
  | succ n ih =>
    show K.add (K.mul c (f ⟨0, _⟩)) (K.finSum (fun i => K.mul c (f i.succ))) =
         K.mul c (K.add (f ⟨0, _⟩) (K.finSum (fun i => f i.succ)))
    rw [ih, ← K.left_distrib]

lemma finSum_comm (K : CommRingData) {m n : Nat} (f : Fin m → Fin n → K.carrier) :
    K.finSum (fun i => K.finSum (fun j => f i j)) =
    K.finSum (fun j => K.finSum (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero K).symm
  | succ m ih =>
    show K.add (K.finSum (fun j => f ⟨0, _⟩ j))
           (K.finSum (fun i => K.finSum (fun j => f i.succ j))) =
         K.finSum (fun j => K.add (f ⟨0, _⟩ j) (K.finSum (fun i => f i.succ j)))
    rw [ih, finSum_add]

lemma finSum_single (K : CommRingData) {n : Nat} (i₀ : Fin n) (f : Fin n → K.carrier) :
    K.finSum (fun i => if i = i₀ then f i else K.zero) = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    cases i₀ using Fin.cases with
    | zero =>
      show K.add (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 then f ⟨0, _⟩ else K.zero)
             (K.finSum (fun i : Fin n => if i.succ = 0 then f i.succ else K.zero)) = f 0
      have h00 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
      rw [if_pos h00]
      have htail : (fun i : Fin n => if i.succ = 0 then f i.succ else K.zero) =
                   (fun _ => K.zero) := by
        funext i; rw [if_neg (Fin.succ_ne_zero i)]
      rw [htail, finSum_zero, ring_add_zero]
      rfl
    | succ j =>
      show K.add (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = j.succ then f ⟨0, _⟩ else K.zero)
             (K.finSum (fun i : Fin n => if i.succ = j.succ then f i.succ else K.zero)) = f j.succ
      have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      rw [if_neg hne, K.zero_add]
      have htail : (fun i : Fin n => if i.succ = j.succ then f i.succ else K.zero) =
                   (fun i : Fin n => if i = j then f i.succ else K.zero) := by
        funext i
        by_cases hij : i = j
        · rw [if_pos (congrArg Fin.succ hij), if_pos hij]
        · rw [if_neg (fun h => hij (Fin.succ_inj.mp h)), if_neg hij]
      rw [htail, ih j (fun i => f i.succ)]

lemma wordSum_zero (K : CommRingData) (n d : Nat) :
    K.wordSum n d (fun _ => K.zero) = K.zero := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show K.finSum (fun _ : Fin n => K.wordSum n d (fun _ => K.zero)) = K.zero
    have h : (fun _ : Fin n => K.wordSum n d (fun _ => K.zero)) = (fun _ => K.zero) := by
      funext _; exact ih
    rw [h, finSum_zero]

lemma wordSum_congr (K : CommRingData) (n d : Nat) (f g : (Fin d → Fin n) → K.carrier)
    (h : ∀ w, f w = g w) : K.wordSum n d f = K.wordSum n d g := by
  have hfg : f = g := funext h
  rw [hfg]

lemma wordSum_add (K : CommRingData) (n d : Nat) (f g : (Fin d → Fin n) → K.carrier) :
    K.wordSum n d (fun w => K.add (f w) (g w)) =
    K.add (K.wordSum n d f) (K.wordSum n d g) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show K.finSum (fun i => K.wordSum n d (fun w => K.add (f (Fin.cases i w)) (g (Fin.cases i w)))) =
         K.add (K.finSum (fun i => K.wordSum n d (fun w => f (Fin.cases i w))))
               (K.finSum (fun i => K.wordSum n d (fun w => g (Fin.cases i w))))
    have h : (fun i => K.wordSum n d (fun w => K.add (f (Fin.cases i w)) (g (Fin.cases i w)))) =
             (fun i => K.add (K.wordSum n d (fun w => f (Fin.cases i w)))
                             (K.wordSum n d (fun w => g (Fin.cases i w)))) := by
      funext i; exact ih (fun w => f (Fin.cases i w)) (fun w => g (Fin.cases i w))
    rw [h, finSum_add]

lemma wordSum_neg (K : CommRingData) (n d : Nat) (f : (Fin d → Fin n) → K.carrier) :
    K.wordSum n d (fun w => K.neg (f w)) = K.neg (K.wordSum n d f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show K.finSum (fun i => K.wordSum n d (fun w => K.neg (f (Fin.cases i w)))) =
         K.neg (K.finSum (fun i => K.wordSum n d (fun w => f (Fin.cases i w))))
    have h : (fun i => K.wordSum n d (fun w => K.neg (f (Fin.cases i w)))) =
             (fun i => K.neg (K.wordSum n d (fun w => f (Fin.cases i w)))) := by
      funext i; exact ih (fun w => f (Fin.cases i w))
    rw [h, finSum_neg]

lemma finSum_wordSum_comm (K : CommRingData) (m n d : Nat)
    (f : Fin m → (Fin d → Fin n) → K.carrier) :
    K.finSum (fun i => K.wordSum n d (fun w => f i w)) =
    K.wordSum n d (fun w => K.finSum (fun i => f i w)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show K.finSum (fun i => K.finSum (fun a => K.wordSum n d (fun w => f i (Fin.cases a w)))) =
         K.finSum (fun a => K.wordSum n d (fun w => K.finSum (fun i => f i (Fin.cases a w))))
    rw [finSum_comm]
    apply finSum_congr; intro a
    exact ih (fun i w => f i (Fin.cases a w))

lemma ab_add_zero (M : AbGrp) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

lemma ab_finSum_zero (M : AbGrp) {n : Nat} :
    M.finSum (fun _ : Fin n => M.zero) = M.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show M.add M.zero (M.finSum (fun _ : Fin n => M.zero)) = M.zero
    rw [M.zero_add, ih]

lemma ab_finSum_congr (M : AbGrp) {n : Nat} (f g : Fin n → M.carrier)
    (h : ∀ i, f i = g i) : M.finSum f = M.finSum g := by
  have hfg : f = g := funext h
  rw [hfg]

lemma ab_finSum_add (M : AbGrp) {n : Nat} (f g : Fin n → M.carrier) :
    M.finSum (fun i => M.add (f i) (g i)) = M.add (M.finSum f) (M.finSum g) := by
  induction n with
  | zero => exact (M.zero_add M.zero).symm
  | succ n ih =>
    show M.add (M.add (f ⟨0, _⟩) (g ⟨0, _⟩))
           (M.finSum (fun i => M.add (f i.succ) (g i.succ))) =
         M.add (M.add (f ⟨0, _⟩) (M.finSum (fun i => f i.succ)))
           (M.add (g ⟨0, _⟩) (M.finSum (fun i => g i.succ)))
    rw [ih]
    rw [M.add_assoc, ← M.add_assoc (g ⟨0, _⟩), M.add_comm (g ⟨0, _⟩),
        M.add_assoc (M.finSum (fun i => f i.succ)), ← M.add_assoc]

lemma ab_finSum_comm (M : AbGrp) {m n : Nat} (f : Fin m → Fin n → M.carrier) :
    M.finSum (fun i => M.finSum (fun j => f i j)) =
    M.finSum (fun j => M.finSum (fun i => f i j)) := by
  induction m with
  | zero => exact (ab_finSum_zero M).symm
  | succ m ih =>
    show M.add (M.finSum (fun j => f ⟨0, _⟩ j))
           (M.finSum (fun i => M.finSum (fun j => f i.succ j))) =
         M.finSum (fun j => M.add (f ⟨0, _⟩ j) (M.finSum (fun i => f i.succ j)))
    rw [ih, ab_finSum_add]

lemma kmod_zero_smul {K : CommRingData} (M : KMod K) (x : M.ab.carrier) :
    M.smul K.zero x = M.ab.zero := by
  have h1 : M.ab.add (M.smul K.zero x) (M.smul K.zero x) = M.smul K.zero x := by
    rw [← M.add_smul, K.zero_add]
  have h2 := congrArg (M.ab.add (M.ab.neg (M.smul K.zero x))) h1
  rw [← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h2
  exact h2

/-! ## Section 2: Word Combinatorics and Fubini Lemma -/

lemma wordEq_iff {n d : Nat} (u v : Fin d → Fin n) :
    wordEq u v = true ↔ u = v := by
  induction d with
  | zero =>
    constructor
    · intro _; funext k; exact Fin.elim0 k
    · intro _; rfl
  | succ d ih =>
    simp only [wordEq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨h0, ht⟩
      have htail := (ih (fun k => u k.succ) (fun k => v k.succ)).mp ht
      funext k
      cases k using Fin.cases with
      | zero => exact h0
      | succ k' => exact congrFun htail k'
    · intro huv
      subst huv
      exact ⟨rfl, (ih _ _).mpr rfl⟩

lemma wordEq_self {n d : Nat} (u : Fin d → Fin n) : wordEq u u = true :=
  (wordEq_iff u u).mpr rfl

lemma wordSum_single (K : CommRingData) (n d : Nat) (w0 : Fin d → Fin n)
    (f : (Fin d → Fin n) → K.carrier) :
    K.wordSum n d (fun w => if wordEq w w0 then f w else K.zero) = f w0 := by
  induction d with
  | zero =>
    show (if wordEq Fin.elim0 w0 then f Fin.elim0 else K.zero) = f w0
    have heq : Fin.elim0 = w0 := funext (fun k => Fin.elim0 k)
    rw [heq, wordEq_self]; rfl
  | succ d ih =>
    show K.finSum (fun i : Fin n =>
      K.wordSum n d (fun w =>
        if ((Fin.cases i w ⟨0, Nat.zero_lt_succ d⟩ == w0 ⟨0, Nat.zero_lt_succ d⟩) &&
            wordEq (fun k => Fin.cases i w k.succ) (fun k => w0 k.succ)) then
          f (Fin.cases i w)
        else K.zero)) = f w0
    have hrew : (fun i : Fin n =>
      K.wordSum n d (fun w =>
        if ((Fin.cases i w ⟨0, Nat.zero_lt_succ d⟩ == w0 ⟨0, Nat.zero_lt_succ d⟩) &&
            wordEq (fun k => Fin.cases i w k.succ) (fun k => w0 k.succ)) then
          f (Fin.cases i w)
        else K.zero)) =
      (fun i : Fin n =>
        if i = w0 ⟨0, Nat.zero_lt_succ d⟩ then
          K.wordSum n d (fun w =>
            if wordEq w (fun k => w0 k.succ) then f (Fin.cases i w) else K.zero)
        else K.zero) := by
      funext i
      by_cases hi : i = w0 ⟨0, Nat.zero_lt_succ d⟩
      · rw [if_pos hi]
        apply wordSum_congr; intro w
        have h0 : (Fin.cases i w ⟨0, Nat.zero_lt_succ d⟩ == w0 ⟨0, Nat.zero_lt_succ d⟩) = true :=
          beq_iff_eq.mpr hi
        rw [h0, Bool.true_and]
        rfl
      · rw [if_neg hi]
        have hzero : (fun w =>
          if ((Fin.cases i w ⟨0, Nat.zero_lt_succ d⟩ == w0 ⟨0, Nat.zero_lt_succ d⟩) &&
              wordEq (fun k => Fin.cases i w k.succ) (fun k => w0 k.succ)) then
            f (Fin.cases i w)
          else K.zero) = (fun _ => K.zero) := by
          funext w
          have h0 : (Fin.cases i w ⟨0, Nat.zero_lt_succ d⟩ == w0 ⟨0, Nat.zero_lt_succ d⟩) = false :=
            beq_eq_false_iff_ne.mpr hi
          rw [h0, Bool.false_and]; rfl
        rw [hzero, wordSum_zero]
    rw [hrew, finSum_single]
    rw [ih (fun k => w0 k.succ) (fun w => f (Fin.cases (w0 ⟨0, Nat.zero_lt_succ d⟩) w))]
    apply congrArg f
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k' => rfl

lemma wordWithout_insertPair {n d : Nat} (p : Fin (d + 1)) (w : Fin d → Fin n) (i j : Fin n) :
    wordWithout p (insertPair p w i j) = w := by
  funext k
  dsimp only [wordWithout, insertPair]
  by_cases h : k.val < p.val
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h]
    have h1 : ¬ (k.val + 2 < p.val) := by omega
    have h2 : ¬ (k.val + 2 = p.val) := by omega
    have h3 : ¬ (k.val + 2 = p.val + 1) := by omega
    rw [dif_neg h1, dif_neg h2, dif_neg h3]
    apply congrArg w
    apply Fin.ext; simp

lemma insertPair_at_p {n d : Nat} (p : Fin (d + 1)) (w : Fin d → Fin n) (i j : Fin n) :
    insertPair p w i j ⟨p.val, by omega⟩ = i := by
  dsimp only [insertPair]
  rw [dif_neg (by omega), dif_pos rfl]

lemma insertPair_at_p_succ {n d : Nat} (p : Fin (d + 1)) (w : Fin d → Fin n) (i j : Fin n) :
    insertPair p w i j ⟨p.val + 1, by omega⟩ = j := by
  dsimp only [insertPair]
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]

lemma insertPair_zero {n d : Nat} (w : Fin d → Fin n) (i j : Fin n) :
    insertPair ⟨0, Nat.zero_lt_succ d⟩ w i j = Fin.cases i (Fin.cases j w) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    dsimp only [insertPair, Fin.cases_zero]
    rw [dif_neg (by simp), dif_pos (by simp)]
  | succ k' =>
    cases k' using Fin.cases with
    | zero =>
      dsimp only [insertPair, Fin.cases_succ, Fin.cases_zero]
      rw [dif_neg (by simp), dif_neg (by simp), dif_pos (by simp)]
    | succ k'' =>
      dsimp only [insertPair, Fin.cases_succ]
      rw [dif_neg (by simp), dif_neg (by simp), dif_neg (by simp)]
      rfl

lemma insertPair_succ {n d : Nat} (p : Fin (d + 1)) (a : Fin n) (w : Fin d → Fin n)
    (i j : Fin n) :
    insertPair p.succ (Fin.cases a w) i j = Fin.cases a (insertPair p w i j) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    dsimp only [insertPair, Fin.cases_zero]
    rw [dif_pos (by simp)]
    rfl
  | succ k' =>
    dsimp only [insertPair, Fin.cases_succ]
    by_cases h1 : k'.val < p.val
    · have h1' : k'.succ.val < p.succ.val := by simp only [Fin.val_succ]; omega
      rw [dif_pos h1', dif_pos h1]
      rfl
    · have h1' : ¬ (k'.succ.val < p.succ.val) := by simp only [Fin.val_succ]; omega
      rw [dif_neg h1', dif_neg h1]
      by_cases h2 : k'.val = p.val
      · have h2' : k'.succ.val = p.succ.val := by simp only [Fin.val_succ]; omega
        rw [dif_pos h2', dif_pos h2]
      · have h2' : ¬ (k'.succ.val = p.succ.val) := by simp only [Fin.val_succ]; omega
        rw [dif_neg h2', dif_neg h2]
        by_cases h3 : k'.val = p.val + 1
        · have h3' : k'.succ.val = p.succ.val + 1 := by simp only [Fin.val_succ]; omega
          rw [dif_pos h3', dif_pos h3]
        · have h3' : ¬ (k'.succ.val = p.succ.val + 1) := by simp only [Fin.val_succ]; omega
          rw [dif_neg h3', dif_neg h3]
          have hfin : (⟨k'.succ.val - 2, by simp only [Fin.val_succ]; omega⟩ : Fin (d + 1)) =
              Fin.succ ⟨k'.val - 2, by omega⟩ := by
            apply Fin.ext; simp only [Fin.val_succ]; omega
          rw [hfin, Fin.cases_succ]

lemma wordSum_insertPair (K : CommRingData) (n : Nat) :
    ∀ (d : Nat) (p : Fin (d + 1)) (F : (Fin (d + 2) → Fin n) → K.carrier),
      K.wordSum n (d + 2) F =
      K.wordSum n d (fun w => K.finSum (fun i => K.finSum (fun j => F (insertPair p w i j)))) := by
  intro d
  induction d with
  | zero =>
    intro p F
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := by apply Fin.ext; omega
    subst hp
    show K.finSum (fun i => K.finSum (fun j => F (Fin.cases i (Fin.cases j Fin.elim0)))) =
         K.finSum (fun i => K.finSum (fun j => F (insertPair ⟨0, Nat.zero_lt_succ 0⟩ Fin.elim0 i j)))
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    rw [insertPair_zero]
  | succ d ih =>
    intro p F
    cases p using Fin.cases with
    | zero =>
      show K.finSum (fun i => K.finSum (fun j =>
             K.wordSum n (d + 1) (fun w => F (Fin.cases i (Fin.cases j w))))) =
           K.wordSum n (d + 1) (fun w =>
             K.finSum (fun i => K.finSum (fun j =>
               F (insertPair ⟨0, Nat.zero_lt_succ (d + 1)⟩ w i j))))
      have hinner : ∀ i, K.finSum (fun j =>
          K.wordSum n (d + 1) (fun w => F (Fin.cases i (Fin.cases j w)))) =
          K.wordSum n (d + 1) (fun w => K.finSum (fun j => F (Fin.cases i (Fin.cases j w)))) := by
        intro i; exact finSum_wordSum_comm K n n (d + 1) (fun j w => F (Fin.cases i (Fin.cases j w)))
      rw [finSum_congr K _ _ hinner, finSum_wordSum_comm]
      apply wordSum_congr; intro w
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      rw [insertPair_zero]
    | succ p' =>
      show K.finSum (fun a => K.wordSum n (d + 2) (fun w' => F (Fin.cases a w'))) =
           K.finSum (fun a => K.wordSum n d (fun w =>
             K.finSum (fun i => K.finSum (fun j => F (insertPair p'.succ (Fin.cases a w) i j)))))
      apply finSum_congr; intro a
      rw [ih p' (fun w' => F (Fin.cases a w'))]
      apply wordSum_congr; intro w
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      rw [insertPair_succ]

/-! ## Section 3: Part (1) Canonical Pairing `A^!_d × A^¡_d -> K` and Degree-1 Non-Degeneracy -/

lemma pairTensor_add_left (K : CommRingData) (n d : Nat) (α₁ α₂ t : Tensor K n d) :
    pairTensor K n d (tensorAdd K α₁ α₂) t =
    K.add (pairTensor K n d α₁ t) (pairTensor K n d α₂ t) := by
  unfold pairTensor tensorAdd
  have h : (fun w => K.mul (K.add (α₁ w) (α₂ w)) (t w)) =
           (fun w => K.add (K.mul (α₁ w) (t w)) (K.mul (α₂ w) (t w))) := by
    funext w; exact ring_right_distrib K (α₁ w) (α₂ w) (t w)
  rw [h, wordSum_add]

lemma pairTensor_neg_left (K : CommRingData) (n d : Nat) (α t : Tensor K n d) :
    pairTensor K n d (tensorNeg K α) t = K.neg (pairTensor K n d α t) := by
  unfold pairTensor tensorNeg
  have h : (fun w => K.mul (K.neg (α w)) (t w)) =
           (fun w => K.neg (K.mul (α w) (t w))) := by
    funext w; exact ring_neg_mul K (α w) (t w)
  rw [h, wordSum_neg]

lemma pairTensor_zero_left (K : CommRingData) (n d : Nat) (t : Tensor K n d) :
    pairTensor K n d (tensorZero K) t = K.zero := by
  unfold pairTensor tensorZero
  have h : (fun w => K.mul K.zero (t w)) = (fun _ => K.zero) := by
    funext w; exact ring_zero_mul K (t w)
  rw [h, wordSum_zero]

lemma pairTensor_embedRel (K : CommRingData) {n d : Nat}
    (p : Fin (d + 1)) (w0 : Fin d → Fin n) (r : Mat K n) (c : Tensor K n (d + 2)) :
    pairTensor K n (d + 2) (embedRel K p w0 r) c = pair2 K n r (slice2 c p w0) := by
  unfold pairTensor
  rw [wordSum_insertPair K n d p]
  have hrew : (fun w => K.finSum (fun i => K.finSum (fun j =>
      K.mul (embedRel K p w0 r (insertPair p w i j)) (c (insertPair p w i j))))) =
      (fun w => if wordEq w w0 then pair2 K n r (slice2 c p w) else K.zero) := by
    funext w
    by_cases hw : wordEq w w0 = true
    · rw [if_pos hw]
      unfold pair2 slice2
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      dsimp only [embedRel]
      rw [wordWithout_insertPair, if_pos hw, insertPair_at_p, insertPair_at_p_succ]
    · rw [if_neg hw]
      have hz : ∀ i j, K.mul (embedRel K p w0 r (insertPair p w i j)) (c (insertPair p w i j)) = K.zero := by
        intro i j
        dsimp only [embedRel]
        rw [wordWithout_insertPair, if_neg hw, ring_zero_mul]
      have hz1 : ∀ i, K.finSum (fun j => K.mul (embedRel K p w0 r (insertPair p w i j)) (c (insertPair p w i j))) = K.zero := by
        intro i
        rw [finSum_congr K _ _ (hz i), finSum_zero]
      rw [finSum_congr K _ _ hz1, finSum_zero]
  rw [hrew, wordSum_single]

lemma pairTensor_quadIdeal_orthComp {K : CommRingData} (Q : QuadData K) {d : Nat}
    {η : Tensor K Q.dim d} (hη : QuadIdeal (orthComp Q.rel) η) (c : CoalgDeg Q d) :
    pairTensor K Q.dim d η c.1 = K.zero := by
  induction hη with
  | zero => exact pairTensor_zero_left K Q.dim _ c.1
  | add _ _ ih1 ih2 =>
    rw [pairTensor_add_left, ih1 c, ih2 c, K.zero_add]
  | neg _ ih =>
    rw [pairTensor_neg_left, ih c, ring_neg_zero]
  | gen p w0 r hr =>
    rw [pairTensor_embedRel]
    exact hr (slice2 c.1 p w0) (c.2 p w0)

lemma part1_pairing (K : CommRingData) (Q : QuadData K) (d : Nat) :
    ∃ pairing : QuadAlgDeg (koszulDual Q) d → CoalgDeg Q d → K.carrier,
      (∀ α (c : CoalgDeg Q d),
        pairing (QuadAlgDeg.mk (koszulDual Q) α) c = pairTensor K Q.dim d α c.1) ∧
      (∀ (α₁ α₂ : Tensor K Q.dim d) (c : CoalgDeg Q d),
        pairing (QuadAlgDeg.mk (koszulDual Q) (tensorAdd K α₁ α₂)) c =
          K.add (pairing (QuadAlgDeg.mk (koszulDual Q) α₁) c)
                (pairing (QuadAlgDeg.mk (koszulDual Q) α₂) c)) := by
  let pairing : QuadAlgDeg (koszulDual Q) d → CoalgDeg Q d → K.carrier :=
    fun a c =>
      Quotient.lift (fun α => pairTensor K Q.dim d α c.1)
        (by
          intro α₁ α₂ hrel
          have hzero : pairTensor K Q.dim d (tensorSub K α₁ α₂) c.1 = K.zero :=
            pairTensor_quadIdeal_orthComp Q hrel c
          have hsub : pairTensor K Q.dim d (tensorSub K α₁ α₂) c.1 =
              K.sub (pairTensor K Q.dim d α₁ c.1) (pairTensor K Q.dim d α₂ c.1) := by
            show pairTensor K Q.dim d (tensorAdd K α₁ (tensorNeg K α₂)) c.1 = _
            rw [pairTensor_add_left, pairTensor_neg_left]; rfl
          rw [hsub] at hzero
          exact (ring_sub_eq_zero_iff K _ _).mp hzero)
        a
  refine ⟨pairing, ?_, ?_⟩
  · intro α c; rfl
  · intro α₁ α₂ c
    exact pairTensor_add_left K Q.dim d α₁ α₂ c.1

lemma part1_deg1_nondeg (K : CommRingData) (Q : QuadData K) (v : Tensor K Q.dim 1)
    (hv : ∀ α : Tensor K Q.dim 1, pairTensor K Q.dim 1 α v = K.zero) :
    v = tensorZero K := by
  funext w
  let i₀ : Fin Q.dim := w ⟨0, Nat.zero_lt_succ 0⟩
  let α : Tensor K Q.dim 1 := fun u => if u ⟨0, Nat.zero_lt_succ 0⟩ = i₀ then K.one else K.zero
  have h0 : K.finSum (fun i : Fin Q.dim =>
      K.mul (α (Fin.cases i Fin.elim0)) (v (Fin.cases i Fin.elim0))) = K.zero := hv α
  have h1 : (fun i : Fin Q.dim => K.mul (α (Fin.cases i Fin.elim0)) (v (Fin.cases i Fin.elim0))) =
            (fun i : Fin Q.dim => if i = i₀ then v (Fin.cases i Fin.elim0) else K.zero) := by
    funext i
    have hcase : Fin.cases i Fin.elim0 ⟨0, Nat.zero_lt_succ 0⟩ = i := rfl
    show K.mul (if Fin.cases i Fin.elim0 ⟨0, Nat.zero_lt_succ 0⟩ = i₀ then K.one else K.zero)
               (v (Fin.cases i Fin.elim0)) = _
    rw [hcase]
    by_cases hi : i = i₀
    · rw [if_pos hi, if_pos hi, K.one_mul]
    · rw [if_neg hi, if_neg hi, ring_zero_mul]
  rw [h1, finSum_single] at h0
  have hw : Fin.cases i₀ Fin.elim0 = w := by
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k' => exact Fin.elim0 k'
  rw [hw] at h0
  exact h0

/-! ## Section 4: Part (2) Canonical Twisting Morphism Maurer-Cartan Equation -/

lemma part2_maurer_cartan (K : CommRingData) (Q : QuadData K) (r : CoalgDeg Q 2) :
    QuadAlgDeg.mk Q r.1 = QuadAlgDeg.zero Q 2 := by
  apply Quotient.sound
  change QuadIdeal Q.rel (tensorSub K r.1 (tensorZero K))
  have hsub : tensorSub K r.1 (tensorZero K) =
      embedRel K ⟨0, Nat.zero_lt_succ 0⟩ Fin.elim0 (slice2 r.1 ⟨0, Nat.zero_lt_succ 0⟩ Fin.elim0) := by
    funext w
    show K.add (r.1 w) (K.neg K.zero) =
         if wordEq (wordWithout ⟨0, Nat.zero_lt_succ 0⟩ w) Fin.elim0 then
           r.1 (insertPair ⟨0, Nat.zero_lt_succ 0⟩ Fin.elim0 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩))
         else K.zero
    rw [ring_neg_zero, ring_add_zero]
    have hweq : wordEq (wordWithout ⟨0, Nat.zero_lt_succ 0⟩ w) Fin.elim0 = true := rfl
    rw [if_pos hweq]
    apply congrArg r.1
    rw [insertPair_zero]
    funext k
    cases k using Fin.cases with
    | zero => rfl
    | succ k' =>
      cases k' using Fin.cases with
      | zero => rfl
      | succ k'' => exact Fin.elim0 k''
  rw [hsub]
  exact QuadIdeal.gen ⟨0, Nat.zero_lt_succ 0⟩ Fin.elim0 _ (r.2 ⟨0, Nat.zero_lt_succ 0⟩ Fin.elim0)

/-! ## Section 5: Part (3) Universal Square-Zero Identity `\tau^2 = 0` -/

lemma mat_eq_sum_basis (K : CommRingData) {n : Nat} (t : Mat K n) :
    ∀ a b : Fin n,
      K.finSum (fun i => K.finSum (fun j => K.mul (t i j) (matBasis K i j a b))) = t a b := by
  intro a b
  have hinner : ∀ i, K.finSum (fun j => K.mul (t i j) (matBasis K i j a b)) =
      if i = a then t i b else K.zero := by
    intro i
    by_cases hia : i = a
    · rw [if_pos hia]
      have hf : (fun j => K.mul (t i j) (matBasis K i j a b)) =
                (fun j => if j = b then t i j else K.zero) := by
        funext j
        dsimp only [matBasis]
        by_cases hjb : j = b
        · rw [if_pos ⟨hia.symm, hjb.symm⟩, if_pos hjb, ring_mul_one]
        · rw [if_neg (fun h => hjb h.2.symm), if_neg hjb, ring_mul_zero]
      rw [hf, finSum_single]
    · rw [if_neg hia]
      have hf : (fun j => K.mul (t i j) (matBasis K i j a b)) = (fun _ => K.zero) := by
        funext j
        dsimp only [matBasis]
        rw [if_neg (fun h => hia h.1.symm), ring_mul_zero]
      rw [hf, finSum_zero]
  rw [finSum_congr K _ _ hinner, finSum_single]

def sumMat (K : CommRingData) {n m : Nat} (g : Fin m → Mat K n) : Mat K n :=
  fun a b => K.finSum (fun k => g k a b)

lemma lin_map_mat_expand {K : CommRingData} {n : Nat} (M : KMod K)
    (F : Mat K n → M.ab.carrier)
    (hadd : ∀ s t, F (matAdd K s t) = M.ab.add (F s) (F t))
    (hsmul : ∀ c s, F (matSmul K c s) = M.smul c (F s))
    (t : Mat K n) :
    F t = M.ab.finSum (fun i => M.ab.finSum (fun j => M.smul (t i j) (F (matBasis K i j)))) := by
  have hzero : F (matZero K) = M.ab.zero := by
    have h1 : F (matSmul K K.zero (matZero K)) = M.smul K.zero (F (matZero K)) := hsmul K.zero _
    have h2 : matSmul K K.zero (matZero K (n := n)) = matZero K := by
      funext i j; exact ring_zero_mul K K.zero
    rw [h2, kmod_zero_smul] at h1
    exact h1
  have hFsum : ∀ {m : Nat} (g : Fin m → Mat K n),
      F (sumMat K g) = M.ab.finSum (fun k => F (g k)) := by
    intro m
    induction m with
    | zero =>
      intro g
      exact hzero
    | succ m ih =>
      intro g
      have hdecomp : sumMat K g = matAdd K (g ⟨0, Nat.zero_lt_succ m⟩) (sumMat K (fun k => g k.succ)) := by
        funext a b; rfl
      rw [hdecomp, hadd, ih]
      rfl
  have ht : t = sumMat K (fun i : Fin n => sumMat K (fun j : Fin n => matSmul K (t i j) (matBasis K i j))) := by
    funext a b
    exact (mat_eq_sum_basis K t a b).symm
  conv => lhs; rw [ht]
  rw [hFsum]
  apply ab_finSum_congr; intro i
  rw [hFsum]
  apply ab_finSum_congr; intro j
  exact hsmul (t i j) (matBasis K i j)

def ringAsKMod (K : CommRingData) : KMod K where
  ab := {
    carrier := K.carrier
    zero := K.zero
    add := K.add
    neg := K.neg
    add_assoc := K.add_assoc
    zero_add := K.zero_add
    add_comm := K.add_comm
    neg_add := K.neg_add
  }
  smul := K.mul
  smul_add := K.left_distrib
  add_smul := ring_right_distrib K
  mul_smul := K.mul_assoc
  one_smul := K.one_mul

lemma abFinSum_ringAsKMod (K : CommRingData) {n : Nat} (f : Fin n → (ringAsKMod K).ab.carrier) :
    (ringAsKMod K).ab.finSum f = K.finSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show K.add (f ⟨0, _⟩) ((ringAsKMod K).ab.finSum (fun i => f i.succ)) =
         K.add (f ⟨0, _⟩) (K.finSum (fun i => f i.succ))
    rw [ih]

lemma pair2_add_right (K : CommRingData) {n : Nat} (α s t : Mat K n) :
    pair2 K n α (matAdd K s t) = K.add (pair2 K n α s) (pair2 K n α t) := by
  unfold pair2 matAdd
  have h : ∀ i, K.finSum (fun j => K.mul (α i j) (K.add (s i j) (t i j))) =
      K.add (K.finSum (fun j => K.mul (α i j) (s i j)))
            (K.finSum (fun j => K.mul (α i j) (t i j))) := by
    intro i
    rw [finSum_congr K _ _ (fun j => K.left_distrib (α i j) (s i j) (t i j)), finSum_add]
  rw [finSum_congr K _ _ h, finSum_add]

lemma pair2_smul_right (K : CommRingData) {n : Nat} (α : Mat K n) (c : K.carrier) (s : Mat K n) :
    pair2 K n α (matSmul K c s) = K.mul c (pair2 K n α s) := by
  unfold pair2 matSmul
  have h : ∀ i, K.finSum (fun j => K.mul (α i j) (K.mul c (s i j))) =
      K.mul c (K.finSum (fun j => K.mul (α i j) (s i j))) := by
    intro i
    have hf : ∀ j, K.mul (α i j) (K.mul c (s i j)) = K.mul c (K.mul (α i j) (s i j)) := by
      intro j; rw [← K.mul_assoc, K.mul_comm (α i j) c, K.mul_assoc]
    rw [finSum_congr K _ _ hf, finSum_smul]
  rw [finSum_congr K _ _ h, finSum_smul]

lemma part3_tau_squared_zero (K : CommRingData) (Q : QuadData K) (P : LinearProj Q.rel)
    (M : KMod K) (B : QuotientBilinear2 Q M) :
    M.ab.finSum (fun i : Fin Q.dim =>
      M.ab.finSum (fun j : Fin Q.dim =>
        B.eval (matBasis K i j) (matBasis K i j))) = M.ab.zero := by
  let Qmat : Mat K Q.dim → Mat K Q.dim :=
    fun t a b => K.sub (t a b) (P.proj t a b)
  let Qtrans : Mat K Q.dim → Mat K Q.dim :=
    fun α i j => K.sub (α i j) (pair2 K Q.dim α (P.proj (matBasis K i j)))
  have hQtrans_orth : ∀ α, (orthComp Q.rel).mem (Qtrans α) := by
    intro α r hr
    unfold pair2 Qtrans
    have hsplit : K.finSum (fun i => K.finSum (fun j =>
        K.mul (K.sub (α i j) (pair2 K Q.dim α (P.proj (matBasis K i j)))) (r i j))) =
        K.sub (pair2 K Q.dim α r)
              (K.finSum (fun i => K.finSum (fun j =>
                K.mul (r i j) (pair2 K Q.dim α (P.proj (matBasis K i j)))))) := by
      have hinner : ∀ i, K.finSum (fun j =>
          K.mul (K.sub (α i j) (pair2 K Q.dim α (P.proj (matBasis K i j)))) (r i j)) =
          K.add (K.finSum (fun j => K.mul (α i j) (r i j)))
                (K.neg (K.finSum (fun j => K.mul (r i j) (pair2 K Q.dim α (P.proj (matBasis K i j)))))) := by
        intro i
        have hf : ∀ j, K.mul (K.sub (α i j) (pair2 K Q.dim α (P.proj (matBasis K i j)))) (r i j) =
            K.add (K.mul (α i j) (r i j))
                  (K.neg (K.mul (r i j) (pair2 K Q.dim α (P.proj (matBasis K i j))))) := by
          intro j
          unfold CommRingData.sub
          rw [ring_right_distrib, ring_neg_mul,
              K.mul_comm (pair2 K Q.dim α (P.proj (matBasis K i j))) (r i j)]
        rw [finSum_congr K _ _ hf, finSum_add, finSum_neg]
      rw [finSum_congr K _ _ hinner, finSum_add, finSum_neg]; rfl
    rw [hsplit]
    have hexp : pair2 K Q.dim α (P.proj r) =
        K.finSum (fun i => K.finSum (fun j =>
          K.mul (r i j) (pair2 K Q.dim α (P.proj (matBasis K i j))))) := by
      have h := lin_map_mat_expand (ringAsKMod K) (fun t => pair2 K Q.dim α (P.proj t))
        (fun s t => by rw [P.proj_add, pair2_add_right]; rfl)
        (fun c s => by rw [P.proj_smul, pair2_smul_right]; rfl)
        r
      have h' : (ringAsKMod K).ab.finSum (fun i => (ringAsKMod K).ab.finSum (fun j =>
          (ringAsKMod K).smul (r i j) (pair2 K Q.dim α (P.proj (matBasis K i j))))) =
          K.finSum (fun i => K.finSum (fun j =>
            K.mul (r i j) (pair2 K Q.dim α (P.proj (matBasis K i j))))) := by
        rw [abFinSum_ringAsKMod]
        apply finSum_congr; intro i
        exact abFinSum_ringAsKMod K _
      exact h.trans h'
    rw [← hexp, P.proj_id r hr, (ring_sub_eq_zero_iff K _ _).mpr rfl]
  have hstep1 : ∀ i j, B.eval (matBasis K i j) (matBasis K i j) =
      B.eval (Qmat (matBasis K i j)) (matBasis K i j) := by
    intro i j
    have hdecomp : matBasis K i j = matAdd K (P.proj (matBasis K i j)) (Qmat (matBasis K i j)) := by
      funext a b
      show matBasis K i j a b = K.add (P.proj (matBasis K i j) a b)
                                      (K.add (matBasis K i j a b) (K.neg (P.proj (matBasis K i j) a b)))
      rw [K.add_comm (matBasis K i j a b), ← K.add_assoc, ring_add_neg, K.zero_add]
    rw [congrArg (fun s => B.eval s (matBasis K i j)) hdecomp,
        B.map_add_left, B.vanish_left _ _ (P.mem_proj _), M.ab.zero_add]
  have hstep2 : ∀ i j, B.eval (Qmat (matBasis K i j)) (matBasis K i j) =
      M.ab.finSum (fun a => M.ab.finSum (fun b =>
        M.smul (Qmat (matBasis K i j) a b) (B.eval (matBasis K a b) (matBasis K i j)))) := by
    intro i j
    exact lin_map_mat_expand M (fun s => B.eval s (matBasis K i j))
      (fun s₁ s₂ => B.map_add_left s₁ s₂ _)
      (fun c s => B.map_smul_left c s _)
      (Qmat (matBasis K i j))
  have hsum_eq :
      M.ab.finSum (fun i => M.ab.finSum (fun j => B.eval (matBasis K i j) (matBasis K i j))) =
      M.ab.finSum (fun a => M.ab.finSum (fun b =>
        M.ab.finSum (fun i => M.ab.finSum (fun j =>
          M.smul (Qmat (matBasis K i j) a b) (B.eval (matBasis K a b) (matBasis K i j)))))) := by
    have h1 : ∀ i, M.ab.finSum (fun j => B.eval (matBasis K i j) (matBasis K i j)) =
        M.ab.finSum (fun j => M.ab.finSum (fun a => M.ab.finSum (fun b =>
          M.smul (Qmat (matBasis K i j) a b) (B.eval (matBasis K a b) (matBasis K i j))))) := by
      intro i
      apply ab_finSum_congr; intro j
      rw [hstep1, hstep2]
    rw [ab_finSum_congr M.ab _ _ h1]
    have hswap1 : ∀ i, M.ab.finSum (fun j => M.ab.finSum (fun a => M.ab.finSum (fun b =>
        M.smul (Qmat (matBasis K i j) a b) (B.eval (matBasis K a b) (matBasis K i j))))) =
        M.ab.finSum (fun a => M.ab.finSum (fun b => M.ab.finSum (fun j =>
          M.smul (Qmat (matBasis K i j) a b) (B.eval (matBasis K a b) (matBasis K i j))))) := by
      intro i
      rw [ab_finSum_comm]
      apply ab_finSum_congr; intro a
      rw [ab_finSum_comm]
    rw [ab_finSum_congr M.ab _ _ hswap1, ab_finSum_comm]
    apply ab_finSum_congr; intro a
    rw [ab_finSum_comm]
  rw [hsum_eq]
  have hQeq : ∀ a b i j, Qmat (matBasis K i j) a b = Qtrans (matBasis K a b) i j := by
    intro a b i j
    dsimp only [Qmat, Qtrans]
    have hbas : matBasis K i j a b = matBasis K a b i j := by
      dsimp only [matBasis]
      by_cases h : a = i ∧ b = j
      · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
    have hpair : pair2 K Q.dim (matBasis K a b) (P.proj (matBasis K i j)) =
        P.proj (matBasis K i j) a b := by
      unfold pair2
      have hinner : ∀ x, K.finSum (fun y => K.mul (matBasis K a b x y) (P.proj (matBasis K i j) x y)) =
          if x = a then P.proj (matBasis K i j) x b else K.zero := by
        intro x
        by_cases hxa : x = a
        · rw [if_pos hxa]
          have hf : (fun y => K.mul (matBasis K a b x y) (P.proj (matBasis K i j) x y)) =
                    (fun y => if y = b then P.proj (matBasis K i j) x y else K.zero) := by
            funext y
            dsimp only [matBasis]
            by_cases hyb : y = b
            · rw [if_pos ⟨hxa, hyb⟩, if_pos hyb, K.one_mul]
            · rw [if_neg (fun h => hyb h.2), if_neg hyb, ring_zero_mul]
          rw [hf, finSum_single]
        · rw [if_neg hxa]
          have hf : (fun y => K.mul (matBasis K a b x y) (P.proj (matBasis K i j) x y)) =
                    (fun _ => K.zero) := by
            funext y
            dsimp only [matBasis]
            rw [if_neg (fun h => hxa h.1), ring_zero_mul]
          rw [hf, finSum_zero]
      rw [finSum_congr K _ _ hinner, finSum_single]
    rw [hbas, hpair]
  have hvan : ∀ a b,
      M.ab.finSum (fun i => M.ab.finSum (fun j =>
        M.smul (Qmat (matBasis K i j) a b) (B.eval (matBasis K a b) (matBasis K i j)))) = M.ab.zero := by
    intro a b
    have hrew : ∀ i, M.ab.finSum (fun j =>
        M.smul (Qmat (matBasis K i j) a b) (B.eval (matBasis K a b) (matBasis K i j))) =
        M.ab.finSum (fun j =>
          M.smul (Qtrans (matBasis K a b) i j) (B.eval (matBasis K a b) (matBasis K i j))) := by
      intro i; apply ab_finSum_congr; intro j; rw [hQeq]
    rw [ab_finSum_congr M.ab _ _ hrew]
    rw [← lin_map_mat_expand M (fun t => B.eval (matBasis K a b) t)
          (fun t₁ t₂ => B.map_add_right _ t₁ t₂)
          (fun c t => B.map_smul_right c _ t)
          (Qtrans (matBasis K a b))]
    exact B.vanish_right _ _ (hQtrans_orth (matBasis K a b))
  have houter : ∀ a, M.ab.finSum (fun b =>
      M.ab.finSum (fun i => M.ab.finSum (fun j =>
        M.smul (Qmat (matBasis K i j) a b) (B.eval (matBasis K a b) (matBasis K i j))))) = M.ab.zero := by
    intro a
    rw [ab_finSum_congr M.ab _ _ (hvan a), ab_finSum_zero]
  rw [ab_finSum_congr M.ab _ _ houter, ab_finSum_zero]

/-! ## Section 6: Part (4) Koszul Complex Differential Well-Definedness and `d^2 = 0` -/

def appendRight (K : CommRingData) {n p : Nat} (a : Fin n) (s : Tensor K n p) :
    Tensor K n (p + 1) :=
  fun u => if wordLast u = a then s (wordInit u) else K.zero

lemma quadIdeal_appendRight {K : CommRingData} {n : Nat} (R : Subspace2 K n) {p : Nat}
    (a : Fin n) {s : Tensor K n p} (hs : QuadIdeal R s) :
    QuadIdeal R (appendRight K a s) := by
  induction hs with
  | @zero d' =>
    have h : appendRight K a (tensorZero K (n := n) (d := d')) = tensorZero K := by
      funext u; dsimp only [appendRight, tensorZero]; split <;> rfl
    rw [h]; exact QuadIdeal.zero
  | @add d' s₁ s₂ _ _ ih1 ih2 =>
    have h : appendRight K a (tensorAdd K s₁ s₂) =
        tensorAdd K (appendRight K a s₁) (appendRight K a s₂) := by
      funext u; dsimp only [appendRight, tensorAdd]
      by_cases hu : wordLast u = a
      · rw [if_pos hu, if_pos hu, if_pos hu]
      · rw [if_neg hu, if_neg hu, if_neg hu, K.zero_add]
    rw [h]; exact QuadIdeal.add ih1 ih2
  | @neg d' s₁ _ ih =>
    have h : appendRight K a (tensorNeg K s₁) = tensorNeg K (appendRight K a s₁) := by
      funext u; dsimp only [appendRight, tensorNeg]
      by_cases hu : wordLast u = a
      · rw [if_pos hu, if_pos hu]
      · rw [if_neg hu, if_neg hu, ring_neg_zero]
    rw [h]; exact QuadIdeal.neg ih
  | @gen d' rPos w0 r hr =>
    let rPos' : Fin (d' + 2) := ⟨rPos.val, by omega⟩
    let w0' : Fin (d' + 1) → Fin n := fun k =>
      if hk : k.val < d' then w0 ⟨k.val, hk⟩ else a
    have h : appendRight K a (embedRel K rPos w0 r) = embedRel K rPos' w0' r := by
      funext u
      dsimp only [appendRight, embedRel]
      have hlast_eq : (wordWithout rPos' u ⟨d', Nat.lt_succ_self d'⟩) = wordLast u := by
        dsimp only [wordWithout, wordLast, rPos']
        rw [dif_neg (by omega)]
      have hinit_eq : ∀ k : Fin d',
          wordWithout rPos' u ⟨k.val, by omega⟩ = wordWithout rPos (wordInit u) k := by
        intro k; rfl
      have hiff : wordEq (wordWithout rPos' u) w0' = true ↔
          (wordLast u = a ∧ wordEq (wordWithout rPos (wordInit u)) w0 = true) := by
        rw [wordEq_iff, wordEq_iff]
        constructor
        · intro hEq
          constructor
          · have h1 := congrFun hEq ⟨d', Nat.lt_succ_self d'⟩
            rw [hlast_eq] at h1
            dsimp only [w0'] at h1
            rw [dif_neg (by omega)] at h1
            exact h1
          · funext k
            have h1 := congrFun hEq ⟨k.val, by omega⟩
            rw [hinit_eq k] at h1
            dsimp only [w0'] at h1
            rw [dif_pos k.isLt] at h1
            exact h1
        · intro ⟨hlast, hinit⟩
          funext k
          by_cases hk : k.val < d'
          · have hkfin : k = ⟨k.val, by omega⟩ := rfl
            rw [hkfin, hinit_eq ⟨k.val, hk⟩, congrFun hinit ⟨k.val, hk⟩]
            dsimp only [w0']; rw [dif_pos hk]
          · have hkd : k = ⟨d', Nat.lt_succ_self d'⟩ := by apply Fin.ext; dsimp only []; omega
            rw [hkd, hlast_eq, hlast]
            dsimp only [w0']
            have hnd : ¬ (d' < d') := Nat.lt_irrefl d'
            rw [dif_neg hnd]
      by_cases hlast : wordLast u = a
      · rw [if_pos hlast]
        by_cases hweq : wordEq (wordWithout rPos (wordInit u)) w0 = true
        · rw [if_pos hweq, if_pos (hiff.mpr ⟨hlast, hweq⟩)]
          rfl
        · rw [if_neg hweq, if_neg (fun h => hweq (hiff.mp h).2)]
      · rw [if_neg hlast, if_neg (fun h => hlast (hiff.mp h).1)]
    rw [h]
    exact QuadIdeal.gen rPos' w0' r hr

lemma quadIdeal_finSum {K : CommRingData} {n d m : Nat} (R : Subspace2 K n)
    (f : Fin m → Tensor K n d) (hf : ∀ i, QuadIdeal R (f i)) :
    QuadIdeal R (fun w => K.finSum (fun i => f i w)) := by
  induction m with
  | zero => exact QuadIdeal.zero
  | succ m ih =>
    have h : (fun w => K.finSum (fun i : Fin (m + 1) => f i w)) =
             tensorAdd K (f ⟨0, Nat.zero_lt_succ m⟩)
                         (fun w => K.finSum (fun i : Fin m => f i.succ w)) := by
      funext w; rfl
    rw [h]
    exact QuadIdeal.add (hf ⟨0, Nat.zero_lt_succ m⟩) (ih (fun i => f i.succ) (fun i => hf i.succ))

lemma quadIdeal_wordSum {K : CommRingData} {n d p : Nat} (R : Subspace2 K n)
    (f : (Fin p → Fin n) → Tensor K n d) (hf : ∀ u0, QuadIdeal R (f u0)) :
    QuadIdeal R (fun w => K.wordSum n p (fun u0 => f u0 w)) := by
  induction p with
  | zero =>
    exact hf Fin.elim0
  | succ p ih =>
    exact quadIdeal_finSum R (fun a w => K.wordSum n p (fun u0 => f (Fin.cases a u0) w))
      (fun a => ih (fun u0 => f (Fin.cases a u0)) (fun u0 => hf (Fin.cases a u0)))

lemma koszulDiff_respects {K : CommRingData} (Q : QuadData K) {p q : Nat}
    {x y : KoszulPre Q p (q + 1)} (hxy : (koszulSetoid Q p (q + 1)).r x y) :
    (koszulSetoid Q (p + 1) q).r (koszulDiffRaw Q x) (koszulDiffRaw Q y) := by
  intro v
  have hdecomp :
      tensorSub K (fun u => (koszulDiffRaw Q x).1 u v) (fun u => (koszulDiffRaw Q y).1 u v) =
      (fun u => K.finSum (fun a : Fin Q.dim =>
        appendRight K a (tensorSub K (fun u' => x.1 u' (Fin.cases a v))
                                     (fun u' => y.1 u' (Fin.cases a v))) u)) := by
    funext u
    have hrew : (fun a : Fin Q.dim =>
        appendRight K a (tensorSub K (fun u' => x.1 u' (Fin.cases a v))
                                     (fun u' => y.1 u' (Fin.cases a v))) u) =
        (fun a : Fin Q.dim =>
          if a = wordLast u then
            K.sub (x.1 (wordInit u) (Fin.cases a v)) (y.1 (wordInit u) (Fin.cases a v))
          else K.zero) := by
      funext a
      dsimp only [appendRight, tensorSub]
      by_cases ha : a = wordLast u
      · rw [if_pos ha.symm, if_pos ha]
      · rw [if_neg (fun h => ha h.symm), if_neg ha]
    rw [hrew, finSum_single]
    rfl
  rw [hdecomp]
  exact quadIdeal_finSum Q.rel _ (fun a => quadIdeal_appendRight Q.rel a (hxy (Fin.cases a v)))

lemma koszulDiff_sq_zero {K : CommRingData} (Q : QuadData K) {p q : Nat}
    (x : KoszulPre Q p (q + 2)) :
    (koszulSetoid Q (p + 2) q).r
      (koszulDiffRaw Q (koszulDiffRaw Q x))
      ⟨fun _ _ => K.zero, by
        intro u
        cases q with
        | zero => trivial
        | succ q' =>
          cases q' with
          | zero => trivial
          | succ q'' => intro _ _; exact Q.rel.mem_zero⟩ := by
  intro v
  let pLast : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
  have hdecomp :
      tensorSub K (fun u => (koszulDiffRaw Q (koszulDiffRaw Q x)).1 u v) (fun _ => K.zero) =
      (fun u => K.wordSum Q.dim p (fun u0 =>
        embedRel K pLast u0 (slice2 (x.1 u0) ⟨0, Nat.zero_lt_succ q⟩ v) u)) := by
    funext u
    have hsub : tensorSub K (fun u => (koszulDiffRaw Q (koszulDiffRaw Q x)).1 u v)
                  (fun _ => K.zero) u =
        x.1 (wordInit (wordInit u))
            (Fin.cases (wordLast (wordInit u)) (Fin.cases (wordLast u) v)) := by
      show K.add _ (K.neg K.zero) = _
      rw [ring_neg_zero, ring_add_zero]; rfl
    rw [hsub]
    have hwo : wordWithout pLast u = wordInit (wordInit u) := by
      funext k
      dsimp only [wordWithout, wordInit]
      rw [dif_pos k.isLt]
    have hrew : (fun u0 => embedRel K pLast u0 (slice2 (x.1 u0) ⟨0, Nat.zero_lt_succ q⟩ v) u) =
        (fun u0 => if wordEq u0 (wordInit (wordInit u)) then
          x.1 u0 (Fin.cases (wordLast (wordInit u)) (Fin.cases (wordLast u) v))
        else K.zero) := by
      funext u0
      dsimp only [embedRel, slice2]
      rw [hwo, insertPair_zero]
      have hsym : wordEq (wordInit (wordInit u)) u0 = wordEq u0 (wordInit (wordInit u)) := by
        cases h1 : wordEq (wordInit (wordInit u)) u0 <;> cases h2 : wordEq u0 (wordInit (wordInit u))
        · rfl
        · exact absurd ((wordEq_iff _ _).mpr ((wordEq_iff _ _).mp h2).symm) (by rw [h1]; decide)
        · exact absurd ((wordEq_iff _ _).mpr ((wordEq_iff _ _).mp h1).symm) (by rw [h2]; decide)
        · rfl
      rw [hsym]
      rfl
    rw [hrew, wordSum_single]
  rw [hdecomp]
  exact quadIdeal_wordSum Q.rel _
    (fun u0 => QuadIdeal.gen pLast u0 _ (x.2 u0 ⟨0, Nat.zero_lt_succ q⟩ v))

lemma part4_koszul_complex (K : CommRingData) (Q : QuadData K) :
    ∃ d : ∀ (p q : Nat), KoszulComplex Q p (q + 1) → KoszulComplex Q (p + 1) q,
      (∀ p q (x : KoszulPre Q p (q + 1)),
        d p q (KoszulComplex.mk Q x) = KoszulComplex.mk Q (koszulDiffRaw Q x)) ∧
      (∀ p q (z : KoszulComplex Q p (q + 2)),
        d (p + 1) q (d p (q + 1) z) = KoszulComplex.zero Q (p + 2) q) := by
  let d : ∀ (p q : Nat), KoszulComplex Q p (q + 1) → KoszulComplex Q (p + 1) q :=
    fun p q z =>
      Quotient.lift (fun x => KoszulComplex.mk Q (koszulDiffRaw Q x))
        (fun x y hxy => Quotient.sound (koszulDiff_respects Q hxy))
        z
  refine ⟨d, ?_, ?_⟩
  · intro p q x; rfl
  · intro p q z
    induction z using Quotient.ind with
    | _ x =>
      exact Quotient.sound (koszulDiff_sq_zero Q x)

/-! ## Section 7: Part (5) and Part (6) Explicit Witnesses over `F_3` -/

lemma quadPoly1_ideal_zero {d : Nat} {s : Tensor fieldF3 1 d}
    (hs : QuadIdeal quadPoly1.rel s) : s = tensorZero fieldF3 := by
  induction hs with
  | zero => rfl
  | add _ _ ih1 ih2 =>
    rw [ih1, ih2]; funext w; rfl
  | neg _ ih =>
    rw [ih]; funext w; exact ring_neg_zero fieldF3
  | gen p w0 r hr =>
    have hr0 : r = matZero fieldF3 := hr
    rw [hr0]
    funext w
    dsimp only [embedRel, matZero, tensorZero]
    split <;> rfl

lemma part5_witness_poly1 :
    (∃ a : QuadAlgDeg quadPoly1 2, a ≠ QuadAlgDeg.zero quadPoly1 2) ∧
    (∀ b : QuadAlgDeg (koszulDual quadPoly1) 2,
      b = QuadAlgDeg.zero (koszulDual quadPoly1) 2) := by
  constructor
  · refine ⟨QuadAlgDeg.mk quadPoly1 (fun _ => fieldF3.one), ?_⟩
    intro h
    have hrel := Quotient.exact h
    have hz := quadPoly1_ideal_zero hrel
    have hval := congrFun hz (fun _ => ⟨0, Nat.zero_lt_succ 0⟩)
    change (1 : Fin 3) = 0 at hval
    cases hval
  · intro b
    induction b using Quotient.ind with
    | _ t =>
      apply Quotient.sound
      change Tensor fieldF3 quadPoly1.dim 2 at t
      change QuadIdeal (orthComp quadPoly1.rel) (tensorSub fieldF3 t (tensorZero fieldF3))
      have hsub : tensorSub fieldF3 t (tensorZero fieldF3) =
          embedRel fieldF3 ⟨0, Nat.zero_lt_succ 0⟩ Fin.elim0
            (fun i j => t (Fin.cases i (Fin.cases j Fin.elim0))) := by
        funext w
        show fieldF3.add (t w) (fieldF3.neg fieldF3.zero) =
             if wordEq (wordWithout ⟨0, Nat.zero_lt_succ 0⟩ w) Fin.elim0 then
               t (Fin.cases (w ⟨0, by omega⟩) (Fin.cases (w ⟨1, by omega⟩) Fin.elim0))
             else fieldF3.zero
        rw [ring_neg_zero, ring_add_zero]
        have hweq : wordEq (wordWithout ⟨0, Nat.zero_lt_succ 0⟩ w) Fin.elim0 = true := rfl
        rw [if_pos hweq]
        apply congrArg t
        funext k
        cases k using Fin.cases with
        | zero => rfl
        | succ k' =>
          cases k' using Fin.cases with
          | zero => rfl
          | succ k'' => exact Fin.elim0 k''
      rw [hsub]
      apply QuadIdeal.gen ⟨0, Nat.zero_lt_succ 0⟩ Fin.elim0
      intro r hr
      have hr0 : r = matZero fieldF3 := hr
      rw [hr0]
      unfold pair2 matZero
      show fieldF3.add (fieldF3.add (fieldF3.mul _ fieldF3.zero) fieldF3.zero) fieldF3.zero =
           fieldF3.zero
      rw [ring_mul_zero fieldF3]; rfl

def f3Two : fieldF3.carrier := ⟨2, by omega⟩

lemma f3_antisym_proj_sum (a b : Fin 3) :
    fieldF3.add (fieldF3.mul f3Two (fieldF3.sub a b))
                (fieldF3.mul f3Two (fieldF3.sub b a)) = fieldF3.zero := by
  dsimp only [fieldF3, CommRingData.sub, f3Two]; revert a b; decide

lemma f3_antisym_proj_id (a b : Fin 3) (h : fieldF3.add a b = fieldF3.zero) :
    fieldF3.mul f3Two (fieldF3.sub a b) = a := by
  dsimp only [fieldF3, CommRingData.sub, f3Two] at h ⊢; revert a b h; decide

lemma f3_antisym_proj_add (a b c d : Fin 3) :
    fieldF3.mul f3Two (fieldF3.sub (fieldF3.add a c) (fieldF3.add b d)) =
    fieldF3.add (fieldF3.mul f3Two (fieldF3.sub a b))
                (fieldF3.mul f3Two (fieldF3.sub c d)) := by
  dsimp only [fieldF3, CommRingData.sub, f3Two]; revert a b c d; decide

lemma f3_antisym_proj_smul (c a b : Fin 3) :
    fieldF3.mul f3Two (fieldF3.sub (fieldF3.mul c a) (fieldF3.mul c b)) =
    fieldF3.mul c (fieldF3.mul f3Two (fieldF3.sub a b)) := by
  dsimp only [fieldF3, CommRingData.sub, f3Two]; revert c a b; decide

def projSym2 : LinearProj quadSym2.rel where
  proj t i j := fieldF3.mul f3Two (fieldF3.sub (t i j) (t j i))
  mem_proj := by
    intro t
    change Mat fieldF3 2 at t
    refine ⟨?_, ?_, ?_⟩
    · have h : fieldF3.sub (t ⟨0, by decide⟩ ⟨0, by decide⟩) (t ⟨0, by decide⟩ ⟨0, by decide⟩) =
               fieldF3.zero := ring_add_neg fieldF3 _
      show fieldF3.mul f3Two (fieldF3.sub _ _) = fieldF3.zero
      rw [h]; rfl
    · have h : fieldF3.sub (t ⟨1, by decide⟩ ⟨1, by decide⟩) (t ⟨1, by decide⟩ ⟨1, by decide⟩) =
               fieldF3.zero := ring_add_neg fieldF3 _
      show fieldF3.mul f3Two (fieldF3.sub _ _) = fieldF3.zero
      rw [h]; rfl
    · exact f3_antisym_proj_sum (t ⟨0, by decide⟩ ⟨1, by decide⟩) (t ⟨1, by decide⟩ ⟨0, by decide⟩)
  proj_id := by
    intro t ⟨h0, h1, h01⟩
    change Mat fieldF3 2 at t
    funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      show fieldF3.mul f3Two (fieldF3.sub (t ⟨0, by decide⟩ ⟨0, by decide⟩)
                                          (t ⟨0, by decide⟩ ⟨0, by decide⟩)) =
           t ⟨0, by decide⟩ ⟨0, by decide⟩
      rw [h0]; rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      exact f3_antisym_proj_id (t ⟨0, by decide⟩ ⟨1, by decide⟩) (t ⟨1, by decide⟩ ⟨0, by decide⟩) h01
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have h10 : fieldF3.add (t ⟨1, by decide⟩ ⟨0, by decide⟩) (t ⟨0, by decide⟩ ⟨1, by decide⟩) =
          fieldF3.zero := by rw [fieldF3.add_comm]; exact h01
      exact f3_antisym_proj_id (t ⟨1, by decide⟩ ⟨0, by decide⟩) (t ⟨0, by decide⟩ ⟨1, by decide⟩) h10
    | ⟨1, _⟩, ⟨1, _⟩ =>
      show fieldF3.mul f3Two (fieldF3.sub (t ⟨1, by decide⟩ ⟨1, by decide⟩)
                                          (t ⟨1, by decide⟩ ⟨1, by decide⟩)) =
           t ⟨1, by decide⟩ ⟨1, by decide⟩
      rw [h1]; rfl
  proj_add := by
    intro s t
    funext i j
    exact f3_antisym_proj_add (s i j) (s j i) (t i j) (t j i)
  proj_smul := by
    intro c t
    funext i j
    exact f3_antisym_proj_smul c (t i j) (t j i)

lemma quadSym2_ideal_00_zero_aux {d : Nat} {s : Tensor fieldF3 2 d}
    (hs : QuadIdeal quadSym2.rel s) :
    d = 2 → s (fun _ => ⟨0, by decide⟩) = fieldF3.zero := by
  induction hs with
  | zero => intro _; rfl
  | add _ _ ih1 ih2 =>
    intro hd
    show fieldF3.add _ _ = fieldF3.zero
    rw [ih1 hd, ih2 hd]; rfl
  | neg _ ih =>
    intro hd
    show fieldF3.neg _ = fieldF3.zero
    rw [ih hd]; rfl
  | @gen d' p w0 r hr =>
    intro hd
    cases d' with
    | zero =>
      dsimp only [embedRel]
      have hweq : wordEq (wordWithout p (fun _ => ⟨0, by decide⟩)) w0 = true := rfl
      rw [if_pos hweq]
      exact hr.1
    | succ _ => cases hd

def antiSymTensor2 : Tensor fieldF3 2 2 :=
  fun w =>
    if w ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ w ⟨1, by decide⟩ = ⟨1, by decide⟩ then fieldF3.one
    else if w ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧ w ⟨1, by decide⟩ = ⟨0, by decide⟩ then f3Two
    else fieldF3.zero

def antiSymCoalg2 : CoalgDeg quadSym2 2 :=
  ⟨antiSymTensor2, by
    intro p w
    change Fin 0 → Fin 2 at w
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.isLt))
    subst hp
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · rfl
    · show fieldF3.add
        (antiSymTensor2 (insertPair ⟨0, Nat.zero_lt_succ 0⟩ w ⟨0, by decide⟩ ⟨1, by decide⟩))
        (antiSymTensor2 (insertPair ⟨0, Nat.zero_lt_succ 0⟩ w ⟨1, by decide⟩ ⟨0, by decide⟩)) =
        fieldF3.zero
      have hw : w = Fin.elim0 := funext (fun k => Fin.elim0 k)
      subst hw
      rw [insertPair_zero, insertPair_zero]
      rfl⟩

lemma part6_witness_sym2 :
    Nonempty (LinearProj quadSym2.rel) ∧
    (∃ a : QuadAlgDeg quadSym2 2, a ≠ QuadAlgDeg.zero quadSym2 2) ∧
    (∃ b : QuadAlgDeg (koszulDual quadSym2) 2,
      b ≠ QuadAlgDeg.zero (koszulDual quadSym2) 2) ∧
    (∃ (α : Tensor fieldF3 2 2) (c : CoalgDeg quadSym2 2),
      pairTensor fieldF3 2 2 α c.1 ≠ fieldF3.zero) := by
  have hpair_val : pairTensor fieldF3 2 2 antiSymTensor2 antiSymCoalg2.1 = f3Two := rfl
  have hpair_ne : pairTensor fieldF3 2 2 antiSymTensor2 antiSymCoalg2.1 ≠ fieldF3.zero := by
    rw [hpair_val]
    intro h
    change (2 : Fin 3) = 0 at h
    cases h
  refine ⟨⟨projSym2⟩, ?_, ?_, ⟨antiSymTensor2, antiSymCoalg2, hpair_ne⟩⟩
  · refine ⟨QuadAlgDeg.mk quadSym2 (fun _ => fieldF3.one), ?_⟩
    intro h
    have hrel := Quotient.exact h
    have h00 := quadSym2_ideal_00_zero_aux hrel rfl
    change (1 : Fin 3) = 0 at h00
    cases h00
  · refine ⟨QuadAlgDeg.mk (koszulDual quadSym2) antiSymTensor2, ?_⟩
    intro h
    have hrel := Quotient.exact h
    have hzero : pairTensor fieldF3 2 2 (tensorSub fieldF3 antiSymTensor2 (tensorZero fieldF3))
                   antiSymCoalg2.1 = fieldF3.zero :=
      pairTensor_quadIdeal_orthComp quadSym2 hrel antiSymCoalg2
    have hsub : tensorSub fieldF3 antiSymTensor2 (tensorZero fieldF3) = antiSymTensor2 := by
      funext w
      show fieldF3.add (antiSymTensor2 w) (fieldF3.neg fieldF3.zero) = antiSymTensor2 w
      rw [ring_neg_zero, ring_add_zero]
    rw [hsub] at hzero
    exact hpair_ne hzero

end OMA.P_mo_471553

theorem OMA.solution : type_of% @OMA.S_mo_471553.main :=
  ⟨OMA.P_mo_471553.part1_pairing,
   OMA.P_mo_471553.part1_deg1_nondeg,
   OMA.P_mo_471553.part2_maurer_cartan,
   OMA.P_mo_471553.part3_tau_squared_zero,
   OMA.P_mo_471553.part4_koszul_complex,
   OMA.P_mo_471553.part5_witness_poly1,
   OMA.P_mo_471553.part6_witness_sym2⟩
