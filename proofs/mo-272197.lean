import OMAStatements.S_mo_272197
import Mathlib

-- Problem: mo-272197
-- Upstream: https://mathoverflow.net/questions/272197
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_272197 in
theorem mo272197_neg_sub {K : FieldData} (V : LCKSpace K) (a b : V.Carrier) :
    V.neg (V.add a (V.neg b)) = V.add b (V.neg a) := by
  let _ : Zero V.Carrier := ⟨V.zero⟩
  let _ : Add V.Carrier := ⟨V.add⟩
  let _ : Neg V.Carrier := ⟨V.neg⟩
  let _ : AddCommGroup V.Carrier :=
    { add_assoc := V.add_assoc,
      zero_add := V.zero_add, add_zero := V.add_zero, neg_add_cancel := V.add_left_neg,
      add_comm := V.add_comm, nsmul := nsmulRec, zsmul := zsmulRec }
  change -(a + -b) = b + -a
  abel

open OMA.S_mo_272197 in
theorem mo272197_eval {K : FieldData} {G : GroupData} {V : LCKSpace K} {A : LCAction G V}
    (W : ClosedGSubspace A) (h : G.Carrier → (subspaceLC W).Carrier)
    (ops : List (K.Carrier × G.Carrier)) :
    (evalLinComb (subspaceLC W) ops h).val = evalLinComb V ops (fun g => (h g).val) := by
  induction ops with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨c, g⟩ := p
    change V.add (V.smul c (h g).val) (evalLinComb (subspaceLC W) r h).val = _
    rw [ih]; rfl

open OMA.S_mo_272197 in
theorem mo272197_psum {K : FieldData} {G : GroupData} {V : LCKSpace K} {A : LCAction G V}
    (S : CoeffApproxScheme G K)
    (W : ClosedGSubspace A) (c : Nat → (subspaceLC W).Carrier) (g : G.Carrier) (n : Nat) :
    (partialSum S (subspaceLC W) c g n).val = partialSum S V (fun n => (c n).val) g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change V.add (partialSum S (subspaceLC W) c g n).val (V.smul (S.basis n g) (c n).val) = _
    rw [ih]; rfl

open OMA.S_mo_272197 in
theorem mo272197_tend {K : FieldData} {G : GroupData} {V : LCKSpace K} {A : LCAction G V}
    (W : ClosedGSubspace A) (s : Nat → (subspaceLC W).Carrier) (t : Nat → V.Carrier)
    (hs : ∀ n, (s n).val = t n) (l : (subspaceLC W).Carrier) :
    Tendsto (subspaceLC W) s l ↔ Tendsto V t l.val := by
  have : t = fun n => (s n).val := funext fun n => (hs n).symm
  subst this
  exact Iff.rfl

open OMA.S_mo_272197 in
theorem mo272197_mem {K : FieldData} {G : GroupData} {V : LCKSpace K} {A : LCAction G V}
    (W : ClosedGSubspace A) (f : G.Carrier → V.Carrier) (hf : TakesValuesIn W f)
    (o : Nat → List (K.Carrier × G.Carrier)) (l : V.Carrier)
    (h : Tendsto V (fun m => evalLinComb V (o m) f) l) : W.mem l := by
  apply W.is_closed
  intro α
  obtain ⟨N, hN⟩ := h α
  refine ⟨evalLinComb V (o N) f, ?_, ?_⟩
  · have e := mo272197_eval W (fun g => ⟨f g, hf g⟩) (o N)
    exact e ▸ Subtype.property _
  · rw [← mo272197_neg_sub]
    exact V.nbhd_neg _ _ (hN N le_rfl)

open OMA.S_mo_272197 in
theorem mo272197_iff {K : FieldData} {G : GroupData} {V : LCKSpace K} {A : LCAction G V}
    (S : CoeffApproxScheme G K)
    (W : ClosedGSubspace A) (h : G.Carrier → (subspaceLC W).Carrier) :
    IsGAnalytic S (subspaceLC W) h ↔ IsGAnalytic S V (fun g => (h g).val) := by
  constructor
  · rintro ⟨c, h0, h1, h2⟩
    refine ⟨fun n => (c n).val, h0, fun g => ?_, fun n => ?_⟩
    · exact (mo272197_tend W _ _ (mo272197_psum S W c g) (h g)).1 (h1 g)
    · exact (mo272197_tend W _ _ (fun m => mo272197_eval W h (S.approxOps n m)) (c n)).1 (h2 n)
  · rintro ⟨c, h0, h1, h2⟩
    have hc : ∀ n, W.mem (c n) := fun n =>
      mo272197_mem W _ (fun g => (h g).property) _ _ (h2 n)
    let c' : Nat → (subspaceLC W).Carrier := fun n => ⟨c n, hc n⟩
    refine ⟨c', h0, fun g => ?_, fun n => ?_⟩
    · exact (mo272197_tend W _ _ (mo272197_psum S W c' g) (h g)).2 (h1 g)
    · exact (mo272197_tend W _ _ (fun m => mo272197_eval W h (S.approxOps n m)) (c' n)).2 (h2 n)

theorem mo272197_choose (n k : Nat) : OMA.S_mo_272197.natChoose n k = (n.choose k : Int) := by
  induction n generalizing k with
  | zero => cases k <;> simp [OMA.S_mo_272197.natChoose]
  | succ n ih =>
    cases k with
    | zero => simp [OMA.S_mo_272197.natChoose]
    | succ k => simp [OMA.S_mo_272197.natChoose, ih, Nat.choose_succ_succ]

def mo272197_s (n k : Nat) : Rat :=
  (((if (n - k) % 2 = 0 then 1 else -1 : Int) * OMA.S_mo_272197.natChoose n k : Int) : Rat)

theorem mo272197_s_eq (n k : Nat) (h : k ≤ n) :
    mo272197_s n k = (-1) ^ n * ((-1) ^ k * (n.choose k : Rat)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : ((-1 : Rat)) ^ (k + d) * (-1) ^ k = (-1) ^ d := by
    rw [pow_add, mul_right_comm, ← mul_pow]; simp
  rw [← mul_assoc, e, mo272197_s, mo272197_choose, Nat.add_sub_cancel_left]
  rcases Nat.even_or_odd d with hd | hd
  · rw [if_pos (Nat.even_iff.1 hd), hd.neg_one_pow]; push_cast; ring
  · rw [if_neg (by have := Nat.odd_iff.1 hd; omega), hd.neg_one_pow]; push_cast; ring

theorem mo272197_A (n : Nat) :
    ∑ k ∈ Finset.range (n + 1), mo272197_s n k = if n = 0 then 1 else 0 := by
  have h := congrArg (fun z : Int => (z : Rat)) (Int.alternating_sum_range_choose (n := n))
  rw [Finset.sum_congr rfl (fun k hk => mo272197_s_eq n k (by
    have := Finset.mem_range.1 hk; omega)), ← Finset.mul_sum]
  push_cast at h
  rw [h]
  by_cases h0 : n = 0 <;> simp [h0]

theorem mo272197_B (n : Nat) :
    ∑ k ∈ Finset.range (n + 1), mo272197_s n k * (k : Rat) = if n = 1 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have : ∀ k ∈ Finset.range (n + 1), mo272197_s (n + 1) (k + 1) * ((k + 1 : Nat) : Rat)
        = ((n : Rat) + 1) * mo272197_s n k := by
      intro k hk
      have hk := Finset.mem_range.1 hk
      rw [mo272197_s_eq _ _ (by omega), mo272197_s_eq _ _ (by omega)]
      have e := congrArg (fun z : Nat => (z : Rat)) (Nat.add_one_mul_choose_eq n k)
      push_cast at e ⊢
      rw [pow_succ, pow_succ]
      linear_combination (-(-1 : Rat) ^ n * (-1) ^ k) * e
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, mo272197_A]
    by_cases h0 : n = 0 <;> simp [h0]

open OMA.S_mo_272197 in
theorem mo272197_ev (n j : Nat) (f : Int → Rat × Rat) :
    evalLinComb (G := zGroup) q2Space (mahlerDiffAux n j) f =
      ((∑ k ∈ Finset.range j, mo272197_s n k * (f k).1,
        ∑ k ∈ Finset.range j, mo272197_s n k * (f k).2) : Rat × Rat) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change q2Space.add (q2Space.smul (mo272197_s n j) (f j))
      (evalLinComb (G := zGroup) q2Space (mahlerDiffAux n j) f) = _
    rw [ih, Finset.sum_range_succ, Finset.sum_range_succ, add_comm, add_comm (Finset.sum _ _)]
    rfl

def mo272197_c (v : Rat × Rat) : Nat → Rat × Rat
  | 0 => v
  | 1 => (2 * v.2, 0)
  | _ + 2 => (0, 0)

open OMA.S_mo_272197 in
theorem mo272197_const (s : Nat → q2Space.Carrier) (l : q2Space.Carrier) (N : Nat)
    (h : ∀ n, N ≤ n → s n = l) : Tendsto q2Space s l := by
  intro α
  refine ⟨N, fun n hn => ?_⟩
  rw [h n hn, q2Space.add_comm, q2Space.add_left_neg]
  exact q2Space.nbhd_zero α

open OMA.S_mo_272197 in
theorem mo272197_ps (v : Rat × Rat) (g : Int) (n : Nat) :
    partialSum mahlerScheme q2Space (mo272197_c v) g (n + 2) = orbitMap unipotentAction v g := by
  induction n with
  | zero =>
    have h0 : mahlerBinom g 0 = 1 := by simp [mahlerBinom, fallingFact, ratFact]
    have h1 : mahlerBinom g 1 = g := by simp [mahlerBinom, fallingFact, ratFact]
    change (((0 + mahlerBinom g 0 * v.1) + mahlerBinom g 1 * (2 * v.2),
      (0 + mahlerBinom g 0 * v.2) + mahlerBinom g 1 * 0) : Rat × Rat) =
      (v.1 + (((2 * g : Int) : Rat) * v.2), v.2)
    rw [h0, h1]
    push_cast
    apply Prod.ext
    · change (0 + 1 * v.1) + (g : Rat) * (2 * v.2) = v.1 + 2 * (g : Rat) * v.2
      ring
    · change (0 + 1 * v.2) + (g : Rat) * 0 = v.2
      ring
  | succ n ih =>
    change q2Space.add (partialSum mahlerScheme q2Space (mo272197_c v) g (n + 2))
      (q2Space.smul _ q2Space.zero) = _
    rw [ih, q2Space.smul_zero, q2Space.add_zero]

open OMA.S_mo_272197 in
theorem mo272197_an (v : Rat × Rat) :
    IsGAnalytic mahlerScheme q2Space (orbitMap unipotentAction v) := by
  refine ⟨mo272197_c v, fun α => ⟨2, fun n hn => ?_⟩, fun g => ?_, fun n => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact q2Space.nbhd_zero α
  · refine mo272197_const _ _ 2 fun n hn => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact mo272197_ps v g k
  · refine mo272197_const _ _ 0 fun m _ => ?_
    refine (mo272197_ev n (n + 1) (fun g => (v.1 + (((2 * g : Int) : Rat) * v.2), v.2))).trans ?_
    have e1 : ∑ k ∈ Finset.range (n + 1),
        mo272197_s n k * (v.1 + (((2 * (k : Int) : Int) : Rat) * v.2)) =
        (if n = 0 then 1 else 0) * v.1 + (if n = 1 then 1 else 0) * (2 * v.2) := by
      rw [← mo272197_A, ← mo272197_B, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have e2 : ∑ k ∈ Finset.range (n + 1), mo272197_s n k * v.2 =
        (if n = 0 then 1 else 0) * v.2 := by
      rw [← mo272197_A, Finset.sum_mul]
    refine (Prod.ext e1 e2 : _ = (((if n = 0 then 1 else 0) * v.1 +
      (if n = 1 then 1 else 0) * (2 * v.2), (if n = 0 then 1 else 0) * v.2) : Rat × Rat)).trans ?_
    match n with
    | 0 => simp [mo272197_c]
    | 1 => simp [mo272197_c]
    | n + 2 => simp [mo272197_c]

open OMA.S_mo_272197 in
theorem mo272197_p1 (K : FieldData) (G : GroupData) (S : CoeffApproxScheme G K)
      (V : LCKSpace K) (A : LCAction G V) (W : ClosedGSubspace A)
      (f : G.Carrier → V.Carrier) :
      (TakesValuesIn W f ∧ IsGAnalytic S V f) ↔
        (∃ h : G.Carrier → (subspaceLC W).Carrier,
          (∀ g, (h g).val = f g) ∧ IsGAnalytic S (subspaceLC W) h) := by
  constructor
  · rintro ⟨hf, ha⟩
    exact ⟨fun g => ⟨f g, hf g⟩, fun g => rfl, (mo272197_iff S W _).2 ha⟩
  · rintro ⟨h, hh, ha⟩
    have : f = fun g => (h g).val := funext fun g => (hh g).symm
    subst this
    exact ⟨fun g => (h g).property, (mo272197_iff S W _).1 ha⟩

open OMA.S_mo_272197 in
theorem mo272197_inj {K : FieldData} {G : GroupData} (S : CoeffApproxScheme G K)
    {V : LCKSpace K} (A : LCAction G V) (x y : AnalyticVectors S A)
    (h : orbitEmbed S A x = orbitEmbed S A y) : x = y := by
  have h1 := congrFun (congrArg Subtype.val h) G.one
  change A.act G.one x.val = A.act G.one y.val at h1
  rw [A.act_one, A.act_one] at h1
  exact Subtype.ext h1

open OMA.S_mo_272197 in
theorem mo272197_p2 (K : FieldData) (G : GroupData) (S : CoeffApproxScheme G K)
      (V : LCKSpace K) (A : LCAction G V) (W : ClosedGSubspace A) :
      ∃ φ : AnalyticVectors S (subspaceAction W) → W1 S W,
        (∀ w, (φ w).val.val = w.val.val) ∧
        (∀ w₁ w₂, φ w₁ = φ w₂ → w₁ = w₂) ∧
        (∀ y : W1 S W, ∃ w, φ w = y) ∧
        (∀ α : V.Idx, ∀ w : AnalyticVectors S (subspaceAction W),
          AnalyticNbhd S (subspaceAction W) α w ↔ AnalyticNbhd S A α (φ w).val) := by
  refine ⟨fun w => ⟨⟨w.val.val, (mo272197_iff S W _).1 w.property⟩, w.val.property⟩,
    fun w => rfl, ?_, ?_, ?_⟩
  · intro a b h
    have h1 : a.val.val = b.val.val := congrArg (fun z : W1 S W => z.val.val) h
    exact Subtype.ext (Subtype.ext h1)
  · intro y
    exact ⟨⟨⟨y.val.val, y.property⟩,
      (mo272197_iff S W (orbitMap (subspaceAction W) ⟨y.val.val, y.property⟩)).2
        y.val.property⟩, rfl⟩
  · intro α w
    constructor
    · intro h c hc n
      have hm : ∀ n, W.mem (c n) := fun n =>
        mo272197_mem W _ (fun g => W.g_inv g _ w.val.property) _ _ (hc n)
      exact h (fun n => ⟨c n, hm n⟩) (fun n => (mo272197_tend W _ _
        (fun m => mo272197_eval W (orbitMap (subspaceAction W) w.val) (S.approxOps n m))
        ⟨c n, hm n⟩).2 (hc n)) n
    · intro h c hc n
      exact h (fun n => (c n).val) (fun n => (mo272197_tend W _ _
        (fun m => mo272197_eval W (orbitMap (subspaceAction W) w.val) (S.approxOps n m))
        (c n)).1 (hc n)) n

open OMA.S_mo_272197 in
theorem mo272197_ne : unipotentAction.act (1 : Int) (0, 1) ≠ (0, 1) := by
  intro h
  have h1 : (0 : Rat) + ((2 * 1 : Int) : Rat) * 1 = 0 := congrArg Prod.fst h
  norm_num at h1

open OMA.S_mo_272197 in
theorem mo272197_ex1 : Nonempty (AnalyticVectors mahlerScheme (subspaceAction axisSubspace)) :=
  ⟨⟨⟨((0, 0) : Rat × Rat), rfl⟩, (mo272197_iff mahlerScheme axisSubspace
      (orbitMap (subspaceAction axisSubspace) ⟨((0, 0) : Rat × Rat), rfl⟩)).2
        (mo272197_an (0, 0))⟩⟩

open OMA.S_mo_272197 in
theorem mo272197_ex2 : Nonempty (W1 mahlerScheme axisSubspace) :=
  ⟨⟨⟨((0, 0) : Rat × Rat), mo272197_an (0, 0)⟩, rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_272197.main := by
  refine ⟨mo272197_p1, fun K G S V A W => ⟨mo272197_inj S A, mo272197_inj S _,
    fun x y h => Subtype.ext h, mo272197_p2 K G S V A W⟩, rfl, ?_, mo272197_ne,
    mo272197_an, mo272197_ex1, mo272197_ex2⟩
  intro h
  exact one_ne_zero (α := Rat) h
