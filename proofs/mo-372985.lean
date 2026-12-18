import OMAStatements.S_mo_372985

namespace OMA.P_mo_372985

open OMA.S_mo_372985

-- ============================================================================
-- Section 1: Basic Rat, Int, and Fin helpers
-- ============================================================================

private theorem rat_one_ne_zero : (1 : Rat) ≠ 0 := by
  intro h
  have hn := congrArg Rat.num h
  cases hn

private theorem rat_mul_eq_zero {a b : Rat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (fun x => a⁻¹ * x) h
    rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul,
      Rat.mul_zero] at h1
    exact h1

private theorem rat_intCast_eq_zero {z : Int} (h : (z : Rat) = 0) : z = 0 := by
  have hn := congrArg Rat.num h
  exact hn

private theorem rat_natCast_ne_zero {k : Nat} (hk : 0 < k) : ((k : Nat) : Rat) ≠ 0 := by
  intro h
  have hn := congrArg Rat.num h
  change (k : Int) = 0 at hn
  omega

private theorem rat_add_neg_eq {a b c : Rat} (h : a + -b = c) : a = b + c := by
  have h1 : (a + -b) + b = c + b := congrArg (fun x => x + b) h
  rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.add_comm] at h1
  exact h1

private theorem int_cast_add_rat (a b : Int) : ((a + b : Int) : Rat) = (a : Rat) + (b : Rat) :=
  Rat.intCast_add a b

private theorem int_cast_mul_rat (a b : Int) : ((a * b : Int) : Rat) = (a : Rat) * (b : Rat) :=
  Rat.intCast_mul a b

private theorem int_cast_sub_rat (a b : Int) : ((a - b : Int) : Rat) = (a : Rat) + -((b : Rat)) := by
  rw [Int.sub_eq_add_neg, Rat.intCast_add, Rat.intCast_neg]

private theorem fin_pigeonhole :
    ∀ {m : Nat} (f : Fin (m + 1) → Fin m), ∃ a b : Fin (m + 1), a ≠ b ∧ f a = f b
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | m + 1, f => by
    let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    have hdec : (∃ i : Fin (m + 1), f i.castSucc = f last) ∨
        (∀ i : Fin (m + 1), f i.castSucc ≠ f last) := by
      have aux : ∀ (k : Nat) (hk : k ≤ m + 1),
          (∃ i : Fin (m + 1), i.val < k ∧ f i.castSucc = f last) ∨
          (∀ i : Fin (m + 1), i.val < k → f i.castSucc ≠ f last) := by
        intro k
        induction k with
        | zero => intro _; right; intro i hi; exact absurd hi (Nat.not_lt_zero _)
        | succ k' ih =>
          intro hk
          by_cases heq : f ⟨k', Nat.lt_of_lt_of_le (Nat.lt_succ_self k') (Nat.le_succ_of_le hk)⟩ = f last
          · exact Or.inl ⟨⟨k', hk⟩, Nat.lt_succ_self k', heq⟩
          · rcases ih (Nat.le_of_succ_le hk) with ⟨i, hi, hfi⟩ | hall
            · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
            · right
              intro i hi
              by_cases hik : i.val = k'
              · have : i = ⟨k', hk⟩ := Fin.ext hik
                subst this
                exact heq
              · exact hall i (by omega)
      rcases aux (m + 1) (Nat.le_refl _) with ⟨i, _, hfi⟩ | hall
      · exact Or.inl ⟨i, hfi⟩
      · exact Or.inr (fun i => hall i i.isLt)
    rcases hdec with ⟨i, hfi⟩ | hall
    · exact ⟨i.castSucc, last, fun h => by
        have hv := congrArg Fin.val h
        change i.val = m + 1 at hv
        omega, hfi⟩
    · let g : Fin (m + 1) → Fin m := fun i =>
        let y := f i.castSucc
        if h : y.val < (f last).val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by
          have hne : y.val ≠ (f last).val := fun hv => hall i (Fin.ext hv)
          omega⟩
      rcases fin_pigeonhole g with ⟨a, b, hab, hgab⟩
      refine ⟨a.castSucc, b.castSucc, fun h => hab (Fin.ext (by have hv := congrArg Fin.val h; exact hv)), ?_⟩
      apply Fin.ext
      have hval := congrArg Fin.val hgab
      dsimp only [g] at hval
      have ha_ne : (f a.castSucc).val ≠ (f last).val := fun hv => hall a (Fin.ext hv)
      have hb_ne : (f b.castSucc).val ≠ (f last).val := fun hv => hall b (Fin.ext hv)
      split at hval <;> split at hval <;> simp only at hval <;> omega

-- ============================================================================
-- Section 2: pairZ algebra and Part 1
-- ============================================================================

private theorem pairZ_add_left : {d : Nat} → (u v w : Fin d → Int) →
    pairZ (fun k => u k + v k) w = pairZ u w + pairZ v w
  | 0, _, _, _ => rfl
  | _ + 1, u, v, w => by
    simp only [pairZ]
    rw [pairZ_add_left, Int.add_mul]
    omega

private theorem pairZ_sub_left : {d : Nat} → (u v w : Fin d → Int) →
    pairZ (fun k => u k - v k) w = pairZ u w - pairZ v w
  | 0, _, _, _ => rfl
  | _ + 1, u, v, w => by
    simp only [pairZ]
    rw [pairZ_sub_left, Int.sub_mul]
    omega

private theorem pairZ_mul_left : {d : Nat} → (c : Int) → (u w : Fin d → Int) →
    pairZ (fun k => c * u k) w = c * pairZ u w
  | 0, _, _, _ => by simp only [pairZ, Int.mul_zero]
  | _ + 1, c, u, w => by
    simp only [pairZ]
    rw [pairZ_mul_left, Int.mul_assoc, Int.mul_add]

private theorem part1_root_datum (d r : Nat) (R : RootDatum d r) :
    (∀ (i : Fin r) (lam : Fin d → Int), simpleRefl R i (simpleRefl R i lam) = lam) ∧
    (∀ (I : Fin r → Bool) (lam : Fin d → Int), IsGDominant R lam → IsLeviDominant R I lam) ∧
    (∀ lam : Fin d → Int, IsLeviDominant R (fun _ => false) lam) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i lam
    funext k
    unfold simpleRefl
    have hpair : pairZ (fun k => lam k - pairZ lam (R.coroot i) * R.alpha i k) (R.coroot i) =
        -(pairZ lam (R.coroot i)) := by
      rw [pairZ_sub_left, pairZ_mul_left, R.diag_two i]
      omega
    rw [hpair]
    have hneg : -(pairZ lam (R.coroot i)) * R.alpha i k =
        -(pairZ lam (R.coroot i) * R.alpha i k) := Int.neg_mul _ _
    rw [hneg]
    omega
  · intro I lam hG i _
    exact hG i rfl
  · intro _ _ h
    cases h

-- ============================================================================
-- Section 3: sumQ, matVec, matMul algebra
-- ============================================================================

private theorem sumQ_zero : {m : Nat} → sumQ (m := m) (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp only [sumQ, sumQ_zero (m := m), Rat.add_zero]

private theorem sumQ_congr : {m : Nat} → {f g : Fin m → Rat} →
    (∀ i, f i = g i) → sumQ f = sumQ g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    simp only [sumQ]
    rw [h 0, sumQ_congr (fun i => h i.succ)]

private theorem sumQ_add : {m : Nat} → (f g : Fin m → Rat) →
    sumQ (fun i => f i + g i) = sumQ f + sumQ g
  | 0, _, _ => (Rat.add_zero 0).symm
  | _ + 1, f, g => by
    simp only [sumQ]
    rw [sumQ_add]
    rw [Rat.add_assoc, Rat.add_assoc, ← Rat.add_assoc (g 0),
      Rat.add_comm (g 0) (sumQ (fun i => f i.succ)), Rat.add_assoc, ← Rat.add_assoc]

private theorem sumQ_neg : {m : Nat} → (f : Fin m → Rat) →
    sumQ (fun i => -(f i)) = -(sumQ f)
  | 0, _ => Rat.neg_zero.symm
  | _ + 1, f => by
    simp only [sumQ]
    rw [sumQ_neg, Rat.neg_add]

private theorem sumQ_mul_left : {m : Nat} → (r : Rat) → (f : Fin m → Rat) →
    sumQ (fun i => r * f i) = r * sumQ f
  | 0, r, _ => (Rat.mul_zero r).symm
  | _ + 1, r, f => by
    simp only [sumQ]
    rw [sumQ_mul_left, Rat.mul_add]

private theorem sumQ_mul_right : {m : Nat} → (f : Fin m → Rat) → (r : Rat) →
    sumQ (fun i => f i * r) = sumQ f * r
  | 0, _, r => (Rat.zero_mul r).symm
  | _ + 1, f, r => by
    simp only [sumQ]
    rw [sumQ_mul_right, Rat.add_mul]

private theorem sumQ_swap : {m n : Nat} → (F : Fin m → Fin n → Rat) →
    sumQ (fun i => sumQ (fun j => F i j)) = sumQ (fun j => sumQ (fun i => F i j))
  | 0, _, _ => by simp only [sumQ]; symm; exact sumQ_zero
  | _ + 1, _, F => by simp only [sumQ]; rw [sumQ_swap (fun i j => F i.succ j), ← sumQ_add]

private theorem sumQ_single : {m : Nat} → (j : Fin m) → (f : Fin m → Rat) →
    (∀ i, i ≠ j → f i = 0) → sumQ f = f j
  | m + 1, ⟨0, _⟩, f, hf => by
    simp only [sumQ]
    have hrest : sumQ (fun i : Fin m => f i.succ) = 0 := by
      rw [sumQ_congr (g := fun _ => 0) (fun i => hf i.succ (Fin.succ_ne_zero i)), sumQ_zero]
    rw [hrest, Rat.add_zero]
    rfl
  | m + 1, ⟨k + 1, hk⟩, f, hf => by
    simp only [sumQ]
    have h0 : f 0 = 0 := hf 0 (Fin.succ_ne_zero ⟨k, Nat.lt_of_succ_lt_succ hk⟩).symm
    rw [h0, Rat.zero_add]
    exact sumQ_single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ)
      (fun i hne => hf i.succ (fun h => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))

private theorem sumQ_ne_zero_exists : {m : Nat} → {f : Fin m → Rat} →
    sumQ f ≠ 0 → ∃ i : Fin m, f i ≠ 0
  | 0, _, h => absurd rfl h
  | _ + 1, f, h => by
    by_cases h0 : f 0 = 0
    · simp only [sumQ, h0, Rat.zero_add] at h
      rcases sumQ_ne_zero_exists h with ⟨i, hi⟩
      exact ⟨i.succ, hi⟩
    · exact ⟨0, h0⟩

private theorem matVec_zero {m : Nat} (A : Fin m → Fin m → Rat) (p : Fin m) :
    matVec A (fun _ => 0) p = 0 := by
  unfold matVec
  rw [sumQ_congr (g := fun _ => 0) (fun q => Rat.mul_zero (A p q)), sumQ_zero]

private theorem matVec_add {m : Nat} (A : Fin m → Fin m → Rat) (u v : Fin m → Rat) (p : Fin m) :
    matVec A (fun q => u q + v q) p = matVec A u p + matVec A v p := by
  unfold matVec
  rw [sumQ_congr (fun q => Rat.mul_add (A p q) (u q) (v q)), sumQ_add]

private theorem matVec_smul {m : Nat} (A : Fin m → Fin m → Rat) (c : Rat) (v : Fin m → Rat)
    (p : Fin m) : matVec A (fun q => c * v q) p = c * matVec A v p := by
  unfold matVec
  rw [← sumQ_mul_left]
  apply sumQ_congr
  intro q
  rw [← Rat.mul_assoc, Rat.mul_comm (A p q) c, Rat.mul_assoc]

private theorem matVec_matMul {m : Nat} (A B : Fin m → Fin m → Rat) (v : Fin m → Rat) (p : Fin m) :
    matVec (matMul A B) v p = matVec A (matVec B v) p := by
  unfold matVec matMul
  rw [sumQ_congr (fun q => (sumQ_mul_right (fun k => A p k * B k q) (v q)).symm), sumQ_swap]
  apply sumQ_congr
  intro k
  rw [← sumQ_mul_left]
  apply sumQ_congr
  intro q
  rw [Rat.mul_assoc]

private def stdBasis {m : Nat} (p : Fin m) : Fin m → Rat :=
  fun q => if q = p then 1 else 0

private theorem matVec_stdBasis {m : Nat} (A : Fin m → Fin m → Rat) (q p : Fin m) :
    matVec A (stdBasis q) p = A p q := by
  unfold matVec stdBasis
  rw [sumQ_single q]
  · rw [if_pos rfl, Rat.mul_one]
  · intro k hne
    rw [if_neg hne, Rat.mul_zero]

-- ============================================================================
-- Section 4: Part 2 — Highest-weight dominance and existence
-- ============================================================================

private theorem comm_EF_vec {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) {i : Fin r} (hi : I i = true) (v : Fin m → Rat) (p : Fin m) :
    matVec (V.E i) (matVec (V.F i) v) p + -(matVec (V.F i) (matVec (V.E i) v) p) =
      (pairZ (V.wt p) (R.coroot i) : Rat) * v p := by
  rw [← matVec_matMul, ← matVec_matMul]
  unfold matVec
  rw [← sumQ_neg, ← sumQ_add]
  have hterm : ∀ q : Fin m,
      matMul (V.E i) (V.F i) p q * v q + -(matMul (V.F i) (V.E i) p q * v q) =
        (if p = q then (pairZ (V.wt p) (R.coroot i) : Rat) else 0) * v q := by
    intro q
    rw [← Rat.neg_mul, ← Rat.add_mul, V.comm_EF i hi p q]
  rw [sumQ_congr hterm, sumQ_single p]
  · rw [if_pos rfl]
  · intro q hne
    rw [if_neg (Ne.symm hne), Rat.zero_mul]

private theorem comm_EF_weightVec {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) {i : Fin r} (hi : I i = true) {mu : Fin d → Int} {v : Fin m → Rat}
    (hv : IsWeightVec V mu v) (p : Fin m) :
    matVec (V.E i) (matVec (V.F i) v) p + -(matVec (V.F i) (matVec (V.E i) v) p) =
      (pairZ mu (R.coroot i) : Rat) * v p := by
  rw [comm_EF_vec V hi v p]
  by_cases hvp : v p = 0
  · rw [hvp, Rat.mul_zero, Rat.mul_zero]
  · rw [hv p hvp]

private theorem F_weight_shift {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) {i : Fin r} (hi : I i = true) {mu : Fin d → Int} {v : Fin m → Rat}
    (hv : IsWeightVec V mu v) :
    IsWeightVec V (fun k => mu k - R.alpha i k) (matVec (V.F i) v) := by
  intro p hp
  rcases sumQ_ne_zero_exists hp with ⟨q, hq⟩
  have hFq : V.F i p q ≠ 0 := fun h0 => hq (by rw [h0, Rat.zero_mul])
  have hvq : v q ≠ 0 := fun h0 => hq (by rw [h0, Rat.mul_zero])
  have hwtq : V.wt q = mu := hv q hvq
  funext k
  have hsh := V.F_shift i hi p q hFq k
  rw [hwtq] at hsh
  omega

private def iterF {m : Nat} (F : Fin m → Fin m → Rat) (v : Fin m → Rat) : Nat → (Fin m → Rat)
  | 0 => v
  | k + 1 => matVec F (iterF F v k)

private theorem iterF_weightVec {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) {i : Fin r} (hi : I i = true) {lam : Fin d → Int} {v : Fin m → Rat}
    (hv : IsWeightVec V lam v) :
    ∀ k : Nat, IsWeightVec V (fun j => lam j - (k : Int) * R.alpha i j) (iterF (V.F i) v k)
  | 0 => by
    intro p hp
    funext j
    have h0 := congrFun (hv p hp) j
    change V.wt p j = lam j - (0 : Int) * R.alpha i j
    rw [Int.zero_mul, Int.sub_zero]
    exact h0
  | k + 1 => by
    have ih := iterF_weightVec V hi hv k
    have hsh := F_weight_shift V hi ih
    intro p hp
    funext j
    have h1 := congrFun (hsh p hp) j
    change V.wt p j = lam j - ((k + 1 : Nat) : Int) * R.alpha i j
    rw [h1]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

private theorem sl2_string_identity {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) {i : Fin r} (hi : I i = true) {lam : Fin d → Int} {v : Fin m → Rat}
    (hv : IsWeightVec V lam v) (hE : ∀ p, matVec (V.E i) v p = 0) :
    ∀ (k : Nat) (p : Fin m),
      matVec (V.E i) (iterF (V.F i) v (k + 1)) p =
        (((k + 1 : Int) * (pairZ lam (R.coroot i) - (k : Int)) : Int) : Rat) *
          iterF (V.F i) v k p
  | 0, p => by
    have hcomm := comm_EF_weightVec V hi hv p
    have hFE : matVec (V.F i) (matVec (V.E i) v) p = 0 := by
      have h0 : matVec (V.E i) v = fun _ => 0 := funext hE
      rw [h0, matVec_zero]
    rw [hFE, Rat.neg_zero, Rat.add_zero] at hcomm
    change matVec (V.E i) (matVec (V.F i) v) p = _
    rw [hcomm]
    congr 1
    simp only [Int.ofNat_zero, Int.zero_add, Int.sub_zero, Int.one_mul]
  | k + 1, p => by
    have hwt := iterF_weightVec V hi hv (k + 1)
    have hcomm := comm_EF_weightVec V hi hwt p
    have hEF := rat_add_neg_eq hcomm
    change matVec (V.E i) (matVec (V.F i) (iterF (V.F i) v (k + 1))) p = _
    rw [hEF]
    have ih_fun : matVec (V.E i) (iterF (V.F i) v (k + 1)) =
        fun q => (((k + 1 : Int) * (pairZ lam (R.coroot i) - (k : Int)) : Int) : Rat) *
          iterF (V.F i) v k q := funext (sl2_string_identity V hi hv hE k)
    rw [ih_fun, matVec_smul]
    change (((k + 1 : Int) * (pairZ lam (R.coroot i) - (k : Int)) : Int) : Rat) *
        iterF (V.F i) v (k + 1) p +
      (pairZ (fun j => lam j - ((k + 1 : Nat) : Int) * R.alpha i j) (R.coroot i) : Rat) *
        iterF (V.F i) v (k + 1) p = _
    rw [← Rat.add_mul]
    congr 1
    rw [pairZ_sub_left, pairZ_mul_left, R.diag_two i, ← int_cast_add_rat]
    congr 1
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k
    rw [hcast]
    have halg : ((k : Int) + 1) * (pairZ lam (R.coroot i) - (k : Int)) +
        (pairZ lam (R.coroot i) - ((k : Int) + 1) * 2) =
        (((k : Int) + 1) + 1) * (pairZ lam (R.coroot i) - ((k : Int) + 1)) := by
      have h1 : ((k : Int) + 1) * (pairZ lam (R.coroot i) - (k : Int)) =
          (k : Int) * pairZ lam (R.coroot i) + pairZ lam (R.coroot i) -
            (k : Int) * (k : Int) - (k : Int) := by
        rw [Int.add_mul, Int.one_mul, Int.mul_sub]
        omega
      have h2 : (((k : Int) + 1) + 1) * (pairZ lam (R.coroot i) - ((k : Int) + 1)) =
          (k : Int) * pairZ lam (R.coroot i) + 2 * pairZ lam (R.coroot i) -
            (k : Int) * (k : Int) - 3 * (k : Int) - 2 := by
        rw [Int.mul_sub, Int.add_mul, Int.add_mul, Int.one_mul,
          Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul, Int.one_mul]
        omega
      omega
    exact halg

private theorem exists_vanishing_iterF {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) {i : Fin r} (hi : I i = true) {lam : Fin d → Int} {v : Fin m → Rat}
    (hv : IsWeightVec V lam v) :
    ∃ k : Nat, ∀ p : Fin m, iterF (V.F i) v k p = 0 := by
  by_contra hnone
  have hall_nz : ∀ k : Fin (m + 1), ∃ p : Fin m, iterF (V.F i) v k.val p ≠ 0 := by
    intro k
    by_contra h0
    apply hnone
    refine ⟨k.val, fun p => ?_⟩
    by_contra hp
    exact h0 ⟨p, hp⟩
  let pick : Fin (m + 1) → Fin m := fun k => Classical.choose (hall_nz k)
  rcases fin_pigeonhole pick with ⟨a, b, hab, hpeq⟩
  have ha_wt : V.wt (pick a) = fun j => lam j - (a.val : Int) * R.alpha i j :=
    iterF_weightVec V hi hv a.val (pick a) (Classical.choose_spec (hall_nz a))
  have hb_wt : V.wt (pick b) = fun j => lam j - (b.val : Int) * R.alpha i j :=
    iterF_weightVec V hi hv b.val (pick b) (Classical.choose_spec (hall_nz b))
  have heq_wt : (fun j => lam j - (a.val : Int) * R.alpha i j) =
      (fun j => lam j - (b.val : Int) * R.alpha i j) := by
    rw [← ha_wt, hpeq, hb_wt]
  have hpair := congrArg (fun w => pairZ w (R.coroot i)) heq_wt
  rw [pairZ_sub_left, pairZ_mul_left, R.diag_two i,
    pairZ_sub_left, pairZ_mul_left, R.diag_two i] at hpair
  exact hab (Fin.ext (by omega))

private theorem minimal_vanishing {P : Nat → Prop} [DecidablePred P]
    (h0 : ¬P 0) (hex : ∃ k, P k) : ∃ k, ¬P k ∧ P (k + 1) := by
  rcases hex with ⟨N, hN⟩
  have aux : ∀ n, P n → ∃ k, ¬P k ∧ P (k + 1) := by
    intro n
    induction n with
    | zero => intro h; exact absurd h h0
    | succ n' ih =>
      intro hn
      by_cases hprev : P n'
      · exact ih hprev
      · exact ⟨n', hprev, hn⟩
  exact aux N hN

private theorem highest_weight_dominant {d r m : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V : FinLeviMod R I m) {lam : Fin d → Int} {v : Fin m → Rat}
    (hhw : IsHighestWeightVec V lam v) : IsLeviDominant R I lam := by
  rcases hhw with ⟨hnz, hwt, hE⟩
  intro i hi
  have hex := exists_vanishing_iterF V hi hwt
  have h0 : ¬(∀ p : Fin m, iterF (V.F i) v 0 p = 0) := by
    intro hall
    rcases hnz with ⟨p, hp⟩
    exact hp (hall p)
  classical
  rcases minimal_vanishing (P := fun k => ∀ p : Fin m, iterF (V.F i) v k p = 0) h0 hex with
    ⟨k, hk_nz, hk1_z⟩
  have hex_p : ∃ p : Fin m, iterF (V.F i) v k p ≠ 0 := by
    by_contra hno
    exact hk_nz (fun p => by by_contra hp; exact hno ⟨p, hp⟩)
  rcases hex_p with ⟨p, hp⟩
  have hstr := sl2_string_identity V hi hwt (hE i hi) k p
  have hzero_vec : iterF (V.F i) v (k + 1) = fun _ => 0 := funext hk1_z
  rw [hzero_vec, matVec_zero] at hstr
  rcases rat_mul_eq_zero hstr.symm with hc0 | hv0
  · have hint0 := rat_intCast_eq_zero hc0
    rcases Int.mul_eq_zero.mp hint0 with hk0 | hdiff
    · omega
    · omega
  · exact absurd hv0 hp

private theorem fin_argmax :
    ∀ {m : Nat}, 0 < m → (f : Fin m → Int) → ∃ p0 : Fin m, ∀ q : Fin m, f q ≤ f p0
  | 0, hm, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, f => ⟨⟨0, Nat.zero_lt_succ 0⟩, fun q => by
      have : q = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [this]
      exact Int.le_refl _⟩
  | m + 2, _, f => by
    rcases fin_argmax (Nat.zero_lt_succ m) (fun q : Fin (m + 1) => f q.succ) with ⟨p', hp'⟩
    by_cases h0 : f 0 ≤ f p'.succ
    · refine ⟨p'.succ, fun q => ?_⟩
      cases q using Fin.cases with
      | zero => exact h0
      | succ q' => exact hp' q'
    · refine ⟨0, fun q => ?_⟩
      cases q using Fin.cases with
      | zero => exact Int.le_refl _
      | succ q' =>
        have hq := hp' q'
        omega

private theorem part2_highest_weight (d r m : Nat) (R : RootDatum d r) (I : Fin r → Bool)
    (V : FinLeviMod R I m) :
    (∀ lam v, IsHighestWeightVec V lam v → IsLeviDominant R I lam) ∧
    (0 < m →
      (∃ rho : Fin d → Int, ∀ i, I i = true → 0 < pairZ (R.alpha i) rho) →
      ∃ lam v, IsHighestWeightVec V lam v ∧ IsLeviDominant R I lam) := by
  refine ⟨fun _ _ hhw => highest_weight_dominant V hhw, ?_⟩
  intro hm ⟨rho, hrho⟩
  rcases fin_argmax hm (fun p : Fin m => pairZ (V.wt p) rho) with ⟨p0, hp0⟩
  have hhw : IsHighestWeightVec V (V.wt p0) (stdBasis p0) := by
    refine ⟨⟨p0, by unfold stdBasis; rw [if_pos rfl]; exact rat_one_ne_zero⟩, ?_, ?_⟩
    · intro q hq
      unfold stdBasis at hq
      by_cases hqp : q = p0
      · rw [hqp]
      · rw [if_neg hqp] at hq
        exact absurd rfl hq
    · intro i hi q
      rw [matVec_stdBasis]
      by_contra hne
      have hsh : V.wt q = fun k => V.wt p0 k + R.alpha i k := funext (V.E_shift i hi q p0 hne)
      have hgt : pairZ (V.wt p0) rho < pairZ (V.wt q) rho := by
        rw [hsh, pairZ_add_left]
        have := hrho i hi
        omega
      have hle := hp0 q
      omega
  exact ⟨V.wt p0, stdBasis p0, hhw, highest_weight_dominant V hhw⟩

-- ============================================================================
-- Section 5: Part 3 — Direct sum of concrete Levi modules & reducibility
-- ============================================================================

private theorem sumQ_cast {a b : Nat} (h : a = b) (f : Fin a → Rat) :
    sumQ f = sumQ (fun p : Fin b => f ⟨p.val, h ▸ p.isLt⟩) := by
  subst h
  rfl

private theorem sumQ_add_split :
    ∀ {m1 m2 : Nat} (f : Fin (m1 + m2) → Rat),
      sumQ f =
        sumQ (fun p : Fin m1 => f ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right m1 m2)⟩) +
        sumQ (fun p : Fin m2 => f ⟨m1 + p.val, Nat.add_lt_add_left p.isLt m1⟩)
  | 0, m2, f => by
    rw [sumQ_cast (Nat.zero_add m2) f]
    simp only [sumQ, Rat.zero_add]
    apply sumQ_congr
    intro p
    congr 1
    apply Fin.ext
    exact (Nat.zero_add p.val).symm
  | m1 + 1, m2, f => by
    rw [sumQ_cast (Nat.succ_add m1 m2) f]
    simp only [sumQ]
    rw [sumQ_add_split (m1 := m1) (m2 := m2)
      (fun i : Fin (m1 + m2) => f ⟨i.succ.val, Nat.succ_add m1 m2 ▸ i.succ.isLt⟩), ← Rat.add_assoc]
    congr 1
    apply sumQ_congr
    intro p
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

private def directSumMod {d r m1 m2 : Nat} {R : RootDatum d r} {I : Fin r → Bool}
    (V1 : FinLeviMod R I m1) (V2 : FinLeviMod R I m2) : FinLeviMod R I (m1 + m2) where
  wt p :=
    if h : p.val < m1 then V1.wt ⟨p.val, h⟩
    else V2.wt ⟨p.val - m1, by omega⟩
  E i p q :=
    if hp : p.val < m1 then
      if hq : q.val < m1 then V1.E i ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0
    else
      if hq : q.val < m1 then 0 else V2.E i ⟨p.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩
  F i p q :=
    if hp : p.val < m1 then
      if hq : q.val < m1 then V1.F i ⟨p.val, hp⟩ ⟨q.val, hq⟩ else 0
    else
      if hq : q.val < m1 then 0 else V2.F i ⟨p.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩
  E_shift i hi p q hne k := by
    by_cases hp : p.val < m1 <;> by_cases hq : q.val < m1 <;>
      simp only [hp, hq, ↓reduceDIte] at hne ⊢
    · exact V1.E_shift i hi ⟨p.val, hp⟩ ⟨q.val, hq⟩ hne k
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact V2.E_shift i hi ⟨p.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩ hne k
  F_shift i hi p q hne k := by
    by_cases hp : p.val < m1 <;> by_cases hq : q.val < m1 <;>
      simp only [hp, hq, ↓reduceDIte] at hne ⊢
    · exact V1.F_shift i hi ⟨p.val, hp⟩ ⟨q.val, hq⟩ hne k
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact V2.F_shift i hi ⟨p.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩ hne k
  comm_EF i hi p q := by
    unfold matMul
    rw [sumQ_add_split, sumQ_add_split]
    by_cases hp : p.val < m1 <;> by_cases hq : q.val < m1
    · simp only [hp, hq, ↓reduceDIte]
      have hz1 : sumQ (fun k : Fin m2 =>
          (if h2 : m1 + k.val < m1 then V1.E i ⟨p.val, hp⟩ ⟨m1 + k.val, h2⟩ else 0) *
          (if h2 : m1 + k.val < m1 then V1.F i ⟨m1 + k.val, h2⟩ ⟨q.val, hq⟩ else 0)) = 0 := by
        rw [sumQ_congr (g := fun _ => 0) (fun k => by
          have hk : ¬(m1 + k.val < m1) := by omega
          simp only [hk, ↓reduceDIte, Rat.zero_mul]), sumQ_zero]
      have hz2 : sumQ (fun k : Fin m2 =>
          (if h2 : m1 + k.val < m1 then V1.F i ⟨p.val, hp⟩ ⟨m1 + k.val, h2⟩ else 0) *
          (if h2 : m1 + k.val < m1 then V1.E i ⟨m1 + k.val, h2⟩ ⟨q.val, hq⟩ else 0)) = 0 := by
        rw [sumQ_congr (g := fun _ => 0) (fun k => by
          have hk : ¬(m1 + k.val < m1) := by omega
          simp only [hk, ↓reduceDIte, Rat.zero_mul]), sumQ_zero]
      rw [hz1, hz2, Rat.add_zero, Rat.add_zero]
      have h1 : sumQ (fun k : Fin m1 =>
          (if h : k.val < m1 then V1.E i ⟨p.val, hp⟩ ⟨k.val, h⟩ else 0) *
          (if h : k.val < m1 then V1.F i ⟨k.val, h⟩ ⟨q.val, hq⟩ else 0)) =
          matMul (V1.E i) (V1.F i) ⟨p.val, hp⟩ ⟨q.val, hq⟩ := by
        unfold matMul
        apply sumQ_congr
        intro k
        simp only [k.isLt, ↓reduceDIte]
      have h2 : sumQ (fun k : Fin m1 =>
          (if h : k.val < m1 then V1.F i ⟨p.val, hp⟩ ⟨k.val, h⟩ else 0) *
          (if h : k.val < m1 then V1.E i ⟨k.val, h⟩ ⟨q.val, hq⟩ else 0)) =
          matMul (V1.F i) (V1.E i) ⟨p.val, hp⟩ ⟨q.val, hq⟩ := by
        unfold matMul
        apply sumQ_congr
        intro k
        simp only [k.isLt, ↓reduceDIte]
      rw [h1, h2, V1.comm_EF i hi ⟨p.val, hp⟩ ⟨q.val, hq⟩]
      by_cases heq : p = q
      · subst heq; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨p.val, hp⟩ : Fin m1) ≠ ⟨q.val, hq⟩ := fun h => heq (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        rw [if_neg hne, if_neg heq]
    · have hne : p ≠ q := fun h => hq (h ▸ hp)
      rw [if_neg hne]
      have h0 : ∀ k : Fin (m1 + m2),
          (if hp' : p.val < m1 then if hk : k.val < m1 then V1.E i ⟨p.val, hp'⟩ ⟨k.val, hk⟩ else 0
            else if hk : k.val < m1 then 0 else V2.E i ⟨p.val - m1, by omega⟩ ⟨k.val - m1, by omega⟩) *
          (if hk : k.val < m1 then if hq' : q.val < m1 then V1.F i ⟨k.val, hk⟩ ⟨q.val, hq'⟩ else 0
            else if hq' : q.val < m1 then 0 else V2.F i ⟨k.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩) = 0 := by
        intro k
        by_cases hk : k.val < m1 <;> simp only [hp, hq, hk, ↓reduceDIte, Rat.zero_mul, Rat.mul_zero]
      have h0' : ∀ k : Fin (m1 + m2),
          (if hp' : p.val < m1 then if hk : k.val < m1 then V1.F i ⟨p.val, hp'⟩ ⟨k.val, hk⟩ else 0
            else if hk : k.val < m1 then 0 else V2.F i ⟨p.val - m1, by omega⟩ ⟨k.val - m1, by omega⟩) *
          (if hk : k.val < m1 then if hq' : q.val < m1 then V1.E i ⟨k.val, hk⟩ ⟨q.val, hq'⟩ else 0
            else if hq' : q.val < m1 then 0 else V2.E i ⟨k.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩) = 0 := by
        intro k
        by_cases hk : k.val < m1 <;> simp only [hp, hq, hk, ↓reduceDIte, Rat.zero_mul, Rat.mul_zero]
      rw [sumQ_congr (g := fun _ => 0) (fun k => h0 _),
        sumQ_congr (g := fun _ => 0) (fun k => h0 _),
        sumQ_congr (g := fun _ => 0) (fun k => h0' _),
        sumQ_congr (g := fun _ => 0) (fun k => h0' _),
        sumQ_zero, sumQ_zero, Rat.add_zero, Rat.neg_zero, Rat.add_zero]
    · have hne : p ≠ q := fun h => hp (h.symm ▸ hq)
      rw [if_neg hne]
      have h0 : ∀ k : Fin (m1 + m2),
          (if hp' : p.val < m1 then if hk : k.val < m1 then V1.E i ⟨p.val, hp'⟩ ⟨k.val, hk⟩ else 0
            else if hk : k.val < m1 then 0 else V2.E i ⟨p.val - m1, by omega⟩ ⟨k.val - m1, by omega⟩) *
          (if hk : k.val < m1 then if hq' : q.val < m1 then V1.F i ⟨k.val, hk⟩ ⟨q.val, hq'⟩ else 0
            else if hq' : q.val < m1 then 0 else V2.F i ⟨k.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩) = 0 := by
        intro k
        by_cases hk : k.val < m1 <;> simp only [hp, hq, hk, ↓reduceDIte, Rat.zero_mul, Rat.mul_zero]
      have h0' : ∀ k : Fin (m1 + m2),
          (if hp' : p.val < m1 then if hk : k.val < m1 then V1.F i ⟨p.val, hp'⟩ ⟨k.val, hk⟩ else 0
            else if hk : k.val < m1 then 0 else V2.F i ⟨p.val - m1, by omega⟩ ⟨k.val - m1, by omega⟩) *
          (if hk : k.val < m1 then if hq' : q.val < m1 then V1.E i ⟨k.val, hk⟩ ⟨q.val, hq'⟩ else 0
            else if hq' : q.val < m1 then 0 else V2.E i ⟨k.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩) = 0 := by
        intro k
        by_cases hk : k.val < m1 <;> simp only [hp, hq, hk, ↓reduceDIte, Rat.zero_mul, Rat.mul_zero]
      rw [sumQ_congr (g := fun _ => 0) (fun k => h0 _),
        sumQ_congr (g := fun _ => 0) (fun k => h0 _),
        sumQ_congr (g := fun _ => 0) (fun k => h0' _),
        sumQ_congr (g := fun _ => 0) (fun k => h0' _),
        sumQ_zero, sumQ_zero, Rat.add_zero, Rat.neg_zero, Rat.add_zero]
    · simp only [hp, hq, ↓reduceDIte]
      have hz1 : sumQ (fun k : Fin m1 =>
          (if h : k.val < m1 then (0 : Rat) else V2.E i ⟨p.val - m1, by omega⟩ ⟨k.val - m1, by omega⟩) *
          (if h : k.val < m1 then (0 : Rat) else V2.F i ⟨k.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩)) = 0 := by
        rw [sumQ_congr (g := fun _ => 0) (fun k => by simp only [k.isLt, ↓reduceDIte, Rat.zero_mul]),
          sumQ_zero]
      have hz2 : sumQ (fun k : Fin m1 =>
          (if h : k.val < m1 then (0 : Rat) else V2.F i ⟨p.val - m1, by omega⟩ ⟨k.val - m1, by omega⟩) *
          (if h : k.val < m1 then (0 : Rat) else V2.E i ⟨k.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩)) = 0 := by
        rw [sumQ_congr (g := fun _ => 0) (fun k => by simp only [k.isLt, ↓reduceDIte, Rat.zero_mul]),
          sumQ_zero]
      rw [hz1, hz2, Rat.zero_add, Rat.zero_add]
      have h1 : sumQ (fun k : Fin m2 =>
          (if h : m1 + k.val < m1 then 0 else V2.E i ⟨p.val - m1, by omega⟩ ⟨m1 + k.val - m1, by omega⟩) *
          (if h : m1 + k.val < m1 then 0 else V2.F i ⟨m1 + k.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩)) =
          matMul (V2.E i) (V2.F i) ⟨p.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩ := by
        unfold matMul
        apply sumQ_congr
        intro k
        have hk : ¬(m1 + k.val < m1) := by omega
        simp only [hk, ↓reduceDIte, Nat.add_sub_cancel_left]
      have h2 : sumQ (fun k : Fin m2 =>
          (if h : m1 + k.val < m1 then 0 else V2.F i ⟨p.val - m1, by omega⟩ ⟨m1 + k.val - m1, by omega⟩) *
          (if h : m1 + k.val < m1 then 0 else V2.E i ⟨m1 + k.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩)) =
          matMul (V2.F i) (V2.E i) ⟨p.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩ := by
        unfold matMul
        apply sumQ_congr
        intro k
        have hk : ¬(m1 + k.val < m1) := by omega
        simp only [hk, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [h1, h2, V2.comm_EF i hi ⟨p.val - m1, by omega⟩ ⟨q.val - m1, by omega⟩]
      by_cases heq : p = q
      · subst heq; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨p.val - m1, by omega⟩ : Fin m2) ≠ ⟨q.val - m1, by omega⟩ := fun h =>
          heq (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        rw [if_neg hne, if_neg heq]

private theorem part3_direct_sum (d r m1 m2 : Nat) (R : RootDatum d r) (I : Fin r → Bool)
    (V1 : FinLeviMod R I m1) (V2 : FinLeviMod R I m2) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    ∃ W : FinLeviMod R I (m1 + m2), ¬IsIrreducible W := by
  let W := directSumMod V1 V2
  refine ⟨W, ?_⟩
  intro ⟨_, hirr⟩
  let U : LeviSubmodule W := {
    mem := fun u => ∀ p : Fin (m1 + m2), m1 ≤ p.val → u p = 0
    zero_mem := fun _ _ => rfl
    add_mem := fun u v hu hv p hp => by dsimp only; rw [hu p hp, hv p hp, Rat.add_zero]
    smul_mem := fun c u hu p hp => by dsimp only; rw [hu p hp, Rat.mul_zero]
    E_mem := fun i _ u hu p hp => by
      unfold matVec W directSumMod
      rw [sumQ_congr (g := fun _ => 0) (fun q => by
        have hnp : ¬(p.val < m1) := by omega
        by_cases hq : q.val < m1
        · simp only [hnp, hq, ↓reduceDIte, Rat.zero_mul]
        · rw [hu q (by omega), Rat.mul_zero]), sumQ_zero]
    F_mem := fun i _ u hu p hp => by
      unfold matVec W directSumMod
      rw [sumQ_congr (g := fun _ => 0) (fun q => by
        have hnp : ¬(p.val < m1) := by omega
        by_cases hq : q.val < m1
        · simp only [hnp, hq, ↓reduceDIte, Rat.zero_mul]
        · rw [hu q (by omega), Rat.mul_zero]), sumQ_zero]
  }
  rcases hirr U with hzero | hall
  · let e0 : Fin (m1 + m2) → Rat := stdBasis ⟨0, by omega⟩
    have he0_mem : U.mem e0 := by
      intro p hp
      unfold e0 stdBasis
      have hne : p ≠ ⟨0, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [if_neg hne]
    have h0 := hzero e0 he0_mem ⟨0, by omega⟩
    unfold e0 stdBasis at h0
    rw [if_pos rfl] at h0
    exact rat_one_ne_zero h0
  · let em1 : Fin (m1 + m2) → Rat := stdBasis ⟨m1, by omega⟩
    have h0 := hall em1 ⟨m1, by omega⟩ (Nat.le_refl m1)
    unfold em1 stdBasis at h0
    rw [if_pos rfl] at h0
    exact rat_one_ne_zero h0

-- ============================================================================
-- Section 6: Part 4 — Complete Classification Witness for GL₂ × GL₁ ⊂ GL₃
-- ============================================================================

private theorem pairZ_gl3Alpha0 (lam : Fin 3 → Int) :
    pairZ lam (gl3Alpha ⟨0, by omega⟩) = lam ⟨0, by omega⟩ - lam ⟨1, by omega⟩ := by
  simp only [pairZ, Fin.succ, gl3Alpha]
  change lam ⟨0, by omega⟩ * 1 + (lam ⟨1, by omega⟩ * (-1) + (lam ⟨2, by omega⟩ * 0 + 0)) =
    lam ⟨0, by omega⟩ - lam ⟨1, by omega⟩
  rw [Int.mul_one, Int.mul_neg, Int.mul_one, Int.mul_zero, Int.add_zero, Int.add_zero]
  omega

private theorem pairZ_gl3Alpha1 (lam : Fin 3 → Int) :
    pairZ lam (gl3Alpha ⟨1, by omega⟩) = lam ⟨1, by omega⟩ - lam ⟨2, by omega⟩ := by
  simp only [pairZ, Fin.succ, gl3Alpha]
  change lam ⟨0, by omega⟩ * 0 + (lam ⟨1, by omega⟩ * 1 + (lam ⟨2, by omega⟩ * (-1) + 0)) =
    lam ⟨1, by omega⟩ - lam ⟨2, by omega⟩
  rw [Int.mul_zero, Int.zero_add, Int.mul_one, Int.mul_neg, Int.mul_one, Int.add_zero]
  omega

private def gl2Irrep (lam : Fin 3 → Int) (n : Nat) (hn : (n : Int) = lam 0 - lam 1) :
    FinLeviMod gl3Datum gl2x1Subset (n + 1) where
  wt p k :=
    match k with
    | ⟨0, _⟩ => lam 0 - (p.val : Int)
    | ⟨1, _⟩ => lam 1 + (p.val : Int)
    | ⟨2, _⟩ => lam 2
  E i p q :=
    match i with
    | ⟨0, _⟩ => if p.val + 1 = q.val then ((q.val * (n + 1 - q.val) : Nat) : Rat) else 0
    | ⟨1, _⟩ => 0
  F i p q :=
    match i with
    | ⟨0, _⟩ => if q.val + 1 = p.val then 1 else 0
    | ⟨1, _⟩ => 0
  E_shift i hi p q hne k := by
    rcases i with ⟨i, hii⟩
    match i, hii with
    | 0, _ =>
      dsimp only at hne
      by_cases hstep : p.val + 1 = q.val
      · rcases k with ⟨k, hk⟩
        match k, hk with
        | 0, _ => change lam 0 - (p.val : Int) = lam 0 - (q.val : Int) + 1; omega
        | 1, _ => change lam 1 + (p.val : Int) = lam 1 + (q.val : Int) + (-1); omega
        | 2, _ => change lam 2 = lam 2 + 0; omega
      · rw [if_neg hstep] at hne; exact absurd rfl hne
    | 1, _ => cases hi
  F_shift i hi p q hne k := by
    rcases i with ⟨i, hii⟩
    match i, hii with
    | 0, _ =>
      dsimp only at hne
      by_cases hstep : q.val + 1 = p.val
      · rcases k with ⟨k, hk⟩
        match k, hk with
        | 0, _ => change lam 0 - (p.val : Int) + 1 = lam 0 - (q.val : Int); omega
        | 1, _ => change lam 1 + (p.val : Int) + (-1) = lam 1 + (q.val : Int); omega
        | 2, _ => change lam 2 + 0 = lam 2; omega
      · rw [if_neg hstep] at hne; exact absurd rfl hne
    | 1, _ => cases hi
  comm_EF i hi p q := by
    rcases i with ⟨i, hii⟩
    match i, hii with
    | 0, _ =>
      unfold matMul
      dsimp only
      have hEF : sumQ (fun k : Fin (n + 1) =>
          (if p.val + 1 = k.val then ((k.val * (n + 1 - k.val) : Nat) : Rat) else 0) *
          (if q.val + 1 = k.val then (1 : Rat) else 0)) =
          if p = q then (((p.val + 1) * (n - p.val) : Nat) : Rat) else 0 := by
        by_cases hpq : p = q
        · subst hpq
          rw [if_pos rfl]
          by_cases hlt : p.val + 1 < n + 1
          · rw [sumQ_single ⟨p.val + 1, hlt⟩]
            · rw [if_pos rfl, if_pos rfl, Rat.mul_one, Nat.succ_sub_succ_eq_sub]
            · intro k hne
              have hne' : p.val + 1 ≠ k.val := fun h => hne (Fin.ext h.symm)
              rw [if_neg hne', Rat.zero_mul]
          · have hpn : p.val = n := by omega
            rw [hpn, Nat.sub_self, Nat.mul_zero]
            rw [sumQ_congr (g := fun _ => 0) (fun k => by
              have hne : n + 1 ≠ k.val := by omega
              rw [if_neg hne, Rat.zero_mul]), sumQ_zero]
            rfl
        · rw [if_neg hpq]
          rw [sumQ_congr (g := fun _ => 0) (fun k => by
            by_cases h1 : p.val + 1 = k.val
            · have h2 : q.val + 1 ≠ k.val := fun h => hpq (Fin.ext (by omega))
              rw [if_neg h2, Rat.mul_zero]
            · rw [if_neg h1, Rat.zero_mul]), sumQ_zero]
      have hFE : sumQ (fun k : Fin (n + 1) =>
          (if k.val + 1 = p.val then (1 : Rat) else 0) *
          (if k.val + 1 = q.val then ((q.val * (n + 1 - q.val) : Nat) : Rat) else 0)) =
          if p = q then ((p.val * (n + 1 - p.val) : Nat) : Rat) else 0 := by
        by_cases hpq : p = q
        · subst hpq
          rw [if_pos rfl]
          by_cases hpos : 0 < p.val
          · rw [sumQ_single ⟨p.val - 1, by omega⟩]
            · have heq : p.val - 1 + 1 = p.val := by omega
              rw [if_pos heq, if_pos heq, Rat.one_mul]
            · intro k hne
              have hne' : k.val + 1 ≠ p.val := fun h => hne (Fin.ext (by dsimp only; omega))
              rw [if_neg hne', Rat.zero_mul]
          · have hp0 : p.val = 0 := by omega
            rw [hp0, Nat.zero_mul]
            rw [sumQ_congr (g := fun _ => 0) (fun k => by
              have hne : k.val + 1 ≠ 0 := by omega
              rw [if_neg hne, Rat.zero_mul]), sumQ_zero]
            rfl
        · rw [if_neg hpq]
          rw [sumQ_congr (g := fun _ => 0) (fun k => by
            by_cases h1 : k.val + 1 = p.val
            · have h2 : k.val + 1 ≠ q.val := fun h => hpq (Fin.ext (by omega))
              rw [if_neg h2, Rat.mul_zero]
            · rw [if_neg h1, Rat.zero_mul]), sumQ_zero]
      rw [hEF, hFE]
      by_cases hpq : p = q
      · subst hpq
        rw [if_pos rfl, if_pos rfl, if_pos rfl]
        change ((((p.val + 1) * (n - p.val) : Nat) : Int) : Rat) +
            -((((p.val * (n + 1 - p.val) : Nat) : Int) : Rat)) = _
        rw [← int_cast_sub_rat]
        congr 1
        change _ = pairZ _ (gl3Alpha ⟨0, by omega⟩); rw [pairZ_gl3Alpha0]
        change (((p.val + 1) * (n - p.val) : Nat) : Int) -
            ((p.val * (n + 1 - p.val) : Nat) : Int) =
            (lam 0 - (p.val : Int)) - (lam 1 + (p.val : Int))
        have hle1 : p.val ≤ n := by omega
        have hle2 : p.val ≤ n + 1 := by omega
        have hc1 : (((p.val + 1) * (n - p.val) : Nat) : Int) =
            ((p.val : Int) + 1) * ((n : Int) - (p.val : Int)) := by
          rw [Int.natCast_mul, Int.natCast_add, Int.natCast_sub hle1]; rfl
        have hc2 : ((p.val * (n + 1 - p.val) : Nat) : Int) =
            (p.val : Int) * ((n : Int) + 1 - (p.val : Int)) := by
          rw [Int.natCast_mul, Int.natCast_sub hle2, Int.natCast_add]; rfl
        rw [hc1, hc2]
        have hdiff : ((p.val : Int) + 1) * ((n : Int) - (p.val : Int)) -
            (p.val : Int) * ((n : Int) + 1 - (p.val : Int)) = (n : Int) - 2 * (p.val : Int) := by
          rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one]
          omega
        rw [hdiff, hn]
        omega
      · rw [if_neg hpq, if_neg hpq, if_neg hpq, Rat.neg_zero, Rat.add_zero]
    | 1, _ => cases hi

private theorem gl2Irrep_matVec_E0 (lam : Fin 3 → Int) (n : Nat) (hn : (n : Int) = lam 0 - lam 1)
    (v : Fin (n + 1) → Rat) (p : Fin (n + 1)) :
    matVec ((gl2Irrep lam n hn).E ⟨0, by omega⟩) v p =
      if h : p.val + 1 < n + 1 then
        (((p.val + 1) * (n - p.val) : Nat) : Rat) * v ⟨p.val + 1, h⟩
      else 0 := by
  unfold matVec gl2Irrep
  dsimp only
  by_cases h : p.val + 1 < n + 1
  · rw [dif_pos h, sumQ_single ⟨p.val + 1, h⟩]
    · rw [if_pos rfl, Nat.succ_sub_succ_eq_sub]
    · intro q hne
      have hne' : p.val + 1 ≠ q.val := fun heq => hne (Fin.ext heq.symm)
      rw [if_neg hne', Rat.zero_mul]
  · rw [dif_neg h]
    rw [sumQ_congr (g := fun _ => 0) (fun q => by
      have hne : p.val + 1 ≠ q.val := by omega
      rw [if_neg hne, Rat.zero_mul]), sumQ_zero]

private theorem gl2Irrep_matVec_F0 (lam : Fin 3 → Int) (n : Nat) (hn : (n : Int) = lam 0 - lam 1)
    (v : Fin (n + 1) → Rat) (p : Fin (n + 1)) :
    matVec ((gl2Irrep lam n hn).F ⟨0, by omega⟩) v p =
      if h : 0 < p.val then v ⟨p.val - 1, by omega⟩ else 0 := by
  unfold matVec gl2Irrep
  dsimp only
  by_cases h : 0 < p.val
  · rw [dif_pos h, sumQ_single ⟨p.val - 1, by omega⟩]
    · have heq : p.val - 1 + 1 = p.val := by omega
      rw [if_pos heq, Rat.one_mul]
    · intro q hne
      have hne' : q.val + 1 ≠ p.val := fun heq => hne (Fin.ext (by dsimp only; omega))
      rw [if_neg hne', Rat.zero_mul]
  · rw [dif_neg h]
    rw [sumQ_congr (g := fun _ => 0) (fun q => by
      have hne : q.val + 1 ≠ p.val := by omega
      rw [if_neg hne, Rat.zero_mul]), sumQ_zero]

private theorem gl2Irrep_hw (lam : Fin 3 → Int) (n : Nat) (hn : (n : Int) = lam 0 - lam 1) :
    IsHighestWeightVec (gl2Irrep lam n hn) lam (stdBasis ⟨0, Nat.zero_lt_succ n⟩) := by
  refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, by unfold stdBasis; rw [if_pos rfl]; exact rat_one_ne_zero⟩,
    ?_, ?_⟩
  · intro p hp
    unfold stdBasis at hp
    by_cases h0 : p = ⟨0, Nat.zero_lt_succ n⟩
    · subst h0
      funext k
      rcases k with ⟨k, hk⟩
      match k, hk with
      | 0, _ => change lam 0 - (0 : Int) = lam 0; omega
      | 1, _ => change lam 1 + (0 : Int) = lam 1; omega
      | 2, _ => rfl
    · rw [if_neg h0] at hp; exact absurd rfl hp
  · intro i hi p
    rcases i with ⟨i, hii⟩
    match i, hii with
    | 0, _ =>
      rw [gl2Irrep_matVec_E0]
      split
      · unfold stdBasis
        have hne : (⟨p.val + 1, ‹_›⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ :=
          fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [if_neg hne, Rat.mul_zero]
      · rfl
    | 1, _ => cases hi

private theorem gl2Irrep_irreducible (lam : Fin 3 → Int) (n : Nat) (hn : (n : Int) = lam 0 - lam 1) :
    IsIrreducible (gl2Irrep lam n hn) := by
  let V := gl2Irrep lam n hn
  refine ⟨Nat.zero_lt_succ n, fun U => ?_⟩
  by_cases hzero : ∀ u, U.mem u → ∀ p, u p = 0
  · exact Or.inl hzero
  · right
    have hex_u : ∃ (k : Nat) (hk : k < n + 1) (u : Fin (n + 1) → Rat),
        U.mem u ∧ u ⟨k, hk⟩ ≠ 0 ∧ ∀ q : Fin (n + 1), k < q.val → u q = 0 := by
      have hex0 : ∃ u, U.mem u ∧ ∃ p : Fin (n + 1), u p ≠ 0 := by
        by_contra hno
        apply hzero
        intro u hu p
        by_contra hp
        exact hno ⟨u, hu, p, hp⟩
      rcases hex0 with ⟨u, hu, p0, hp0⟩
      have hmax : ∀ (M : Nat) (hM : M ≤ n + 1),
          (∃ p : Fin (n + 1), p.val < M ∧ u p ≠ 0) →
          ∃ (k : Nat) (hk : k < M), u ⟨k, by omega⟩ ≠ 0 ∧
            ∀ q : Fin (n + 1), k < q.val → q.val < M → u q = 0 := by
        intro M
        induction M with
        | zero => intro _ ⟨p, hp, _⟩; exact absurd hp (Nat.not_lt_zero _)
        | succ M' ih =>
          intro hM ⟨p, hp, hup⟩
          by_cases htop : u ⟨M', by omega⟩ ≠ 0
          · exact ⟨M', Nat.lt_succ_self M', htop, fun q h1 h2 => by omega⟩
          · have hlt : p.val < M' := by
              by_contra hge
              have heq : p = ⟨M', by omega⟩ := Fin.ext (by dsimp only; omega)
              exact htop (heq ▸ hup)
            rcases ih (Nat.le_of_succ_le hM) ⟨p, hlt, hup⟩ with ⟨k, hk, huk, htail⟩
            refine ⟨k, Nat.lt_succ_of_lt hk, huk, fun q h1 h2 => ?_⟩
            by_cases hqM : q.val = M'
            · have heq : q = ⟨M', by omega⟩ := Fin.ext hqM
              by_contra hqnz
              exact htop (heq ▸ hqnz)
            · exact htail q h1 (by omega)
      rcases hmax (n + 1) (Nat.le_refl _) ⟨p0, p0.isLt, hp0⟩ with ⟨k, hk, huk, htail⟩
      exact ⟨k, hk, u, hu, huk, fun q hq => htail q hq q.isLt⟩
    have hdesc : ∀ (k : Nat) (hk : k < n + 1) (u : Fin (n + 1) → Rat),
        U.mem u → u ⟨k, hk⟩ ≠ 0 → (∀ q : Fin (n + 1), k < q.val → u q = 0) →
        U.mem (stdBasis ⟨0, Nat.zero_lt_succ n⟩) := by
      intro k
      induction k with
      | zero =>
        intro _ u hu hu0 htail
        have hsmul : U.mem (fun q => (u ⟨0, Nat.zero_lt_succ n⟩)⁻¹ * u q) :=
          U.smul_mem _ u hu
        have heq : (fun q => (u ⟨0, Nat.zero_lt_succ n⟩)⁻¹ * u q) =
            stdBasis ⟨0, Nat.zero_lt_succ n⟩ := by
          funext q
          unfold stdBasis
          by_cases hq0 : q = ⟨0, Nat.zero_lt_succ n⟩
          · subst hq0
            rw [if_pos rfl, Rat.mul_comm, Rat.mul_inv_cancel _ hu0]
          · rw [if_neg hq0]
            have hpos : 0 < q.val := by
              by_contra h0
              exact hq0 (Fin.ext (by dsimp only; omega))
            rw [htail q hpos, Rat.mul_zero]
        exact heq ▸ hsmul
      | succ k' ih =>
        intro hk u hu huk htail
        let u' := matVec (V.E ⟨0, by omega⟩) u
        have hu'_mem : U.mem u' := U.E_mem ⟨0, by omega⟩ rfl u hu
        have hu'_k' : u' ⟨k', by omega⟩ ≠ 0 := by
          unfold u'
          rw [gl2Irrep_matVec_E0, dif_pos (by dsimp only; exact hk)]
          intro h0
          rcases rat_mul_eq_zero h0 with hc0 | hu0
          · exact rat_natCast_ne_zero (Nat.mul_pos (Nat.zero_lt_succ k') (by dsimp only; omega)) hc0
          · exact huk hu0
        have hu'_tail : ∀ q : Fin (n + 1), k' < q.val → u' q = 0 := by
          intro q hq
          unfold u'
          rw [gl2Irrep_matVec_E0]
          split
          · rw [htail ⟨q.val + 1, ‹_›⟩ (by dsimp only; omega), Rat.mul_zero]
          · rfl
        exact ih (by omega) u' hu'_mem hu'_k' hu'_tail
    rcases hex_u with ⟨k, hk, u, hu, huk, htail⟩
    have he0 : U.mem (stdBasis ⟨0, Nat.zero_lt_succ n⟩) := hdesc k hk u hu huk htail
    have hbasis : ∀ (j : Nat) (hj : j < n + 1), U.mem (stdBasis ⟨j, hj⟩) := by
      intro j
      induction j with
      | zero => intro _; exact he0
      | succ j' ih =>
        intro hj
        have hF := U.F_mem ⟨0, by omega⟩ rfl _ (ih (by omega))
        have heq : matVec (V.F ⟨0, by omega⟩) (stdBasis ⟨j', by omega⟩) =
            stdBasis ⟨j' + 1, hj⟩ := by
          funext p
          rw [gl2Irrep_matVec_F0]
          unfold stdBasis
          by_cases hp : 0 < p.val
          · rw [dif_pos hp]
            by_cases heq1 : p = ⟨j' + 1, hj⟩
            · subst heq1
              have heq2 : (⟨j' + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨j', by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [if_pos rfl]
              dsimp only
              rw [if_pos heq2]
            · have hne2 : (⟨p.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨j', by omega⟩ :=
                fun h => heq1 (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
              rw [if_neg heq1, if_neg hne2]
          · rw [dif_neg hp]
            have hne1 : p ≠ ⟨j' + 1, hj⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            rw [if_neg hne1]
        exact heq ▸ hF
    intro v
    have hspan : ∀ (M : Nat) (hM : M ≤ n + 1),
        U.mem (fun p : Fin (n + 1) => if p.val < M then v p else 0) := by
      intro M
      induction M with
      | zero =>
        intro _
        have heq : (fun p : Fin (n + 1) => if p.val < 0 then v p else 0) = fun _ => 0 := by
          funext p; rw [if_neg (Nat.not_lt_zero _)]
        exact heq ▸ U.zero_mem
      | succ M' ih =>
        intro hM
        have hprev := ih (Nat.le_of_succ_le hM)
        have hterm := U.smul_mem (v ⟨M', by omega⟩) _ (hbasis M' (by omega))
        have hadd := U.add_mem _ _ hprev hterm
        have heq : (fun p : Fin (n + 1) =>
            (if p.val < M' then v p else 0) +
              v ⟨M', by omega⟩ * stdBasis ⟨M', by omega⟩ p) =
            (fun p : Fin (n + 1) => if p.val < M' + 1 then v p else 0) := by
          funext p
          unfold stdBasis
          by_cases hlt : p.val < M'
          · have hlt' : p.val < M' + 1 := Nat.lt_succ_of_lt hlt
            have hne : p ≠ ⟨M', by omega⟩ := fun h => by
              have hv := congrArg Fin.val h; dsimp at hv; omega
            rw [if_pos hlt, if_pos hlt', if_neg hne, Rat.mul_zero, Rat.add_zero]
          · by_cases heqM : p.val = M'
            · have hlt' : p.val < M' + 1 := by omega
              have hpM : p = ⟨M', by omega⟩ := Fin.ext heqM
              rw [if_neg hlt, if_pos hlt', if_pos hpM, Rat.mul_one, Rat.zero_add, hpM]
            · have hnot' : ¬(p.val < M' + 1) := by omega
              have hne : p ≠ ⟨M', by omega⟩ := fun h => heqM (congrArg Fin.val h)
              rw [if_neg hlt, if_neg hnot', if_neg hne, Rat.mul_zero, Rat.add_zero]
        exact heq ▸ hadd
    have hall_v := hspan (n + 1) (Nat.le_refl _)
    have heq_v : (fun p : Fin (n + 1) => if p.val < n + 1 then v p else 0) = v := by
      funext p; rw [if_pos p.isLt]
    exact heq_v ▸ hall_v

private theorem part4_gl2x1 :
    (∃ lam : Fin 3 → Int, IsLeviDominant gl3Datum gl2x1Subset lam ∧ ¬IsGDominant gl3Datum lam) ∧
    (∀ lam : Fin 3 → Int, IsLeviDominant gl3Datum gl2x1Subset lam →
      ∃ (m : Nat) (V : FinLeviMod gl3Datum gl2x1Subset m),
        (m : Int) = lam 0 - lam 1 + 1 ∧
        IsIrreducible V ∧
        ∃ v, IsHighestWeightVec V lam v) ∧
    (∃ W : FinLeviMod gl3Datum gl2x1Subset 3, ¬IsIrreducible W) := by
  refine ⟨?_, ?_, ?_⟩
  · let lam : Fin 3 → Int
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 1
      | ⟨2, _⟩ => 2
    refine ⟨lam, ?_, ?_⟩
    · intro i hi
      rcases i with ⟨i, hii⟩
      match i, hii with
      | 0, _ =>
        change 0 ≤ pairZ lam (gl3Alpha ⟨0, by omega⟩)
        rw [pairZ_gl3Alpha0]
        change 0 ≤ (1 : Int) - 1
        omega
      | 1, _ => cases hi
    · intro hG
      have h1 := hG ⟨1, by omega⟩ rfl
      change 0 ≤ pairZ lam (gl3Alpha ⟨1, by omega⟩) at h1
      rw [pairZ_gl3Alpha1] at h1
      change 0 ≤ (1 : Int) - 2 at h1
      omega
  · intro lam hdom
    have h0 : 0 ≤ lam 0 - lam 1 := by
      have := hdom ⟨0, by omega⟩ rfl
      change 0 ≤ pairZ lam (gl3Alpha ⟨0, by omega⟩) at this
      rw [pairZ_gl3Alpha0] at this
      exact this
    let n : Nat := (lam 0 - lam 1).toNat
    have hn : (n : Int) = lam 0 - lam 1 := Int.toNat_of_nonneg h0
    refine ⟨n + 1, gl2Irrep lam n hn, ?_, gl2Irrep_irreducible lam n hn,
      stdBasis ⟨0, Nat.zero_lt_succ n⟩, gl2Irrep_hw lam n hn⟩
    rw [Int.natCast_succ, hn]
  · let lam0 : Fin 3 → Int := fun _ => 0
    let lam1 : Fin 3 → Int
      | ⟨0, _⟩ => 1
      | _ => 0
    have V0 : FinLeviMod gl3Datum gl2x1Subset 1 := gl2Irrep lam0 0 rfl
    have V1 : FinLeviMod gl3Datum gl2x1Subset 2 := gl2Irrep lam1 1 rfl
    exact part3_direct_sum 3 2 1 2 gl3Datum gl2x1Subset V0 V1 (Nat.zero_lt_succ 0)
      (Nat.zero_lt_succ 1)

end OMA.P_mo_372985

theorem OMA.solution : type_of% @OMA.S_mo_372985.main :=
  ⟨OMA.P_mo_372985.part1_root_datum,
   OMA.P_mo_372985.part2_highest_weight,
   OMA.P_mo_372985.part3_direct_sum,
   OMA.P_mo_372985.part4_gl2x1⟩
