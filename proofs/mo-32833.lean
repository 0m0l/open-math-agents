import OMAStatements.S_mo_32833

/- The sign action and subwords of arbitrary reduced expressions. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (C : CoxeterSystem M W)

def flipSign (i : B) : Function.End (W → ZMod 2) :=
  fun f t => (if t = C.simple i then 1 else 0) + f ((MulAut.conj (C.simple i))⁻¹ t)

lemma pairPower (i j : B) (k : ℕ) (f : W → ZMod 2) (t : W) :
    ((flipSign C i * flipSign C j) ^ k) f t =
      (∑ l ∈ Finset.range (2*k), if t = (C.simple i * C.simple j)^l * C.simple i
        then (1 : ZMod 2) else 0) +
      f ((MulAut.conj ((C.simple i * C.simple j)^k))⁻¹ t) := by
  let r := C.simple i * C.simple j
  have hr (n : ℕ) : C.simple i * (r ^ n)⁻¹ = r ^ n * C.simple i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_inv_rev, ← mul_assoc, ih, mul_assoc, mul_assoc]
      rw [← mul_assoc r, ← pow_succ', pow_succ]
      simp [r, mul_assoc]
  have rev (a : MulAut W) (x y : W) : a⁻¹ x = y ↔ x = a y := a.symm_apply_eq
  induction k generalizing f with
  | zero => simp; rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]
    change ((flipSign C i * flipSign C j)^k) ((flipSign C i * flipSign C j) f) t = _
    rw [ih]
    change _ + (flipSign C i (flipSign C j f)) ((MulAut.conj (r^k))⁻¹ t) = _
    have eq1 : (MulAut.conj (r ^ k))⁻¹ t = C.simple i ↔
        t = r ^ (2*k) * C.simple i := by
      rw [rev, MulAut.conj_apply, mul_assoc, hr, ← mul_assoc, ← pow_add,
        two_mul]
    have eq2 : (MulAut.conj (C.simple i))⁻¹ ((MulAut.conj (r ^ k))⁻¹ t) = C.simple j ↔
        t = r ^ (2*k+1) * C.simple i := by
      rw [rev, rev, MulAut.conj_apply,
        MulAut.conj_apply, C.inv_simple, pow_succ, two_mul, pow_add]
      change t = r^k * (r * C.simple i) * (r^k)⁻¹ ↔ _
      rw [mul_assoc, mul_assoc, hr, ← mul_assoc r, ← pow_succ', pow_succ]
      simp [mul_assoc]
    unfold flipSign
    rw [eq1, eq2, pow_succ _ k, map_mul, map_mul, mul_inv_rev, mul_inv_rev]
    simp only [MulAut.mul_apply, add_assoc]
    rfl

lemma signLift : M.IsLiftable (flipSign C) := by
  intro i j
  funext f t
  rw [pairPower, C.simple_mul_simple_pow, two_mul, Finset.sum_range_add]
  simp only [pow_add, C.simple_mul_simple_pow, one_mul, map_one, inv_one, MulAut.one_apply]
  have h (a : ZMod 2) : a + a = 0 := by revert a; decide
  rw [h, zero_add]
  rfl

def sg (w t : W) := C.lift ⟨flipSign C, signLift C⟩ w (fun _ => 0) t

lemma sg_mul (i : B) (w t : W) :
    sg C (C.simple i * w) t = (if t = C.simple i then 1 else 0) +
      sg C w (C.simple i * t * C.simple i) := by
  unfold sg
  rw [map_mul, C.lift_apply_simple]
  change flipSign C i _ t = _
  simp [flipSign, ← map_inv, MulAut.conj_apply]

lemma cut (l : List B) (t : W) (h : sg C (C.wordProd l) t ≠ 0) :
    ∃ a : List B, a.Sublist l ∧ a.length < l.length ∧ C.wordProd a = t * C.wordProd l := by
  induction l generalizing t with
  | nil =>
    simp only [sg, C.wordProd_nil, map_one] at h
    exact (h rfl).elim
  | cons i l ih =>
    rw [C.wordProd_cons, sg_mul] at h
    by_cases ht : t = C.simple i
    · exact ⟨l, List.Sublist.cons _ (.refl _), by simp, by simp [ht, C.wordProd_cons]⟩
    rw [if_neg ht, zero_add] at h
    obtain ⟨a, ha, hl, he⟩ := ih _ h
    exact ⟨i :: a, ha.cons_cons _, by simpa using hl, by
      simp [C.wordProd_cons, he, mul_assoc]⟩

lemma shorter {w t : W} (h : sg C w t ≠ 0) : C.length (t*w) < C.length w := by
  obtain ⟨l, hl, rfl⟩ := C.exists_isReduced w
  obtain ⟨a, _, ha, he⟩ := cut C l t h
  rw [← he, hl.eq]
  exact lt_of_le_of_lt (C.length_wordProd_le _) ha

lemma negSimple {w : W} {i : B} (h : C.length (C.simple i * w) < C.length w) :
    sg C w (C.simple i) ≠ 0 := by
  have hz : sg C (C.simple i * w) (C.simple i) = 0 := by
    by_contra hh
    have := shorter C hh
    simp only [C.simple_mul_simple_cancel_left] at this
    omega
  simp only [sg_mul, if_true, C.simple_mul_simple_self, one_mul] at hz
  intro he
  simp [he] at hz

lemma trim (l : List B) :
    ∃ a : List B, a.Sublist l ∧ C.IsReduced a ∧ C.wordProd a = C.wordProd l := by
  induction l with
  | nil => exact ⟨[], .refl _, by simp [CoxeterSystem.IsReduced], rfl⟩
  | cons i l ih =>
    obtain ⟨a, ha, ra, ea⟩ := ih
    rw [C.wordProd_cons, ← ea]
    rcases C.length_simple_mul (C.wordProd a) i with hu | hd
    · exact ⟨i :: a, ha.cons_cons _, by simp [CoxeterSystem.IsReduced, C.wordProd_cons, hu, ra.eq],
        C.wordProd_cons _ _⟩
    obtain ⟨b, hb, lb, eb⟩ := cut C a _ (negSimple C (i := i) (by omega))
    refine ⟨b, (hb.trans ha).cons _, ?_, eb⟩
    have := C.length_wordProd_le b
    rw [eb] at this
    unfold CoxeterSystem.IsReduced
    rw [eb]
    rw [ra.eq] at hd
    omega

def Step (a b : W) := ∃ t, sg C b t ≠ 0 ∧ a = t*b
abbrev R := Relation.ReflTransGen (Step C)

lemma simpleDown {w : W} {i : B} (h : C.length (C.simple i * w) < C.length w) :
    R C (C.simple i * w) w := .single ⟨_, negSimple C h, rfl⟩

lemma simpleUp {w : W} {i : B} (h : C.length w < C.length (C.simple i * w)) :
    R C w (C.simple i * w) := by
  have h' := simpleDown C (w := C.simple i * w) (i := i) (by simpa)
  simpa using h'

lemma move {a b : W} (i : B) (h : R C a b) :
    R C (C.simple i * a) (C.simple i * b) ∨ R C (C.simple i * a) b := by
  induction h with
  | refl => exact .inl .refl
  | @tail x y h st ih =>
    rcases ih with ih | ih
    · obtain ⟨t, ht, rfl⟩ := st
      by_cases e : t = C.simple i
      · exact .inr (by simpa [e] using ih)
      refine .inl (ih.tail ⟨C.simple i * t * C.simple i, ?_, by simp [mul_assoc]⟩)
      have ne : C.simple i * t * C.simple i ≠ C.simple i := by
        intro he
        have := congrArg (fun a => C.simple i * a * C.simple i) he
        simp [mul_assoc] at this
        exact e this
      rw [sg_mul, if_neg ne]
      simpa [mul_assoc] using ht
    · exact .inr (ih.tail st)

lemma ofSub {a b : List B} (h : a.Sublist b) (rb : C.IsReduced b) :
    R C (C.wordProd a) (C.wordProd b) := by
  induction h with
  | slnil => exact .refl
  | @cons l r i _ ih =>
    have rr : C.IsReduced r := rb.drop 1
    rw [C.wordProd_cons]
    exact (ih rr).trans (simpleUp C (by rw [← C.wordProd_cons, rb.eq, rr.eq]; simp))
  | @cons_cons l r i _ ih =>
    have rr : C.IsReduced r := rb.drop 1
    rw [C.wordProd_cons, C.wordProd_cons]
    exact (move C i (ih rr)).elim id fun h' =>
      h'.trans (simpleUp C (by rw [← C.wordProd_cons, rb.eq, rr.eq]; simp))

lemma subR {a b : W} (h : R C a b) (l : List B) (e : C.wordProd l = b) :
    ∃ d : List B, d.Sublist l ∧ C.IsReduced d ∧ C.wordProd d = a := by
  induction h generalizing l with
  | refl => exact e ▸ trim C l
  | tail _ st ih =>
    obtain ⟨t, ht, rfl⟩ := st
    subst_vars
    obtain ⟨d, hd, _, ed⟩ := cut C l t ht
    obtain ⟨f, hf, rf, ef⟩ := ih _ ed
    exact ⟨f, hf.trans hd, rf, ef⟩

lemma br {a b : W} : BruhatLE C a b ↔ R C a b := by
  constructor
  · rintro ⟨l, r, _, hr, rfl, rfl, h⟩
    exact ofSub C h hr
  · intro h
    obtain ⟨l, hl, rfl⟩ := C.exists_isReduced b
    obtain ⟨d, hd, rd, ed⟩ := subR C h l rfl
    exact ⟨d, l, rd, hl, ed, rfl, hd⟩

end
end RankProof

/- Lifting, grading and cancellation in Bruhat intervals. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (C : CoxeterSystem M W)

variable {x y z : W} {i : B}

lemma monot (h : R C x y) : C.length x ≤ C.length y := by
  induction h with
  | refl => exact le_rfl
  | tail _ st ih =>
    obtain ⟨t, ht, rfl⟩ := st
    exact ih.trans (shorter C ht).le

lemma same (h : R C x y) (e : C.length y ≤ C.length x) : x = y := by
  cases h with
  | refl => rfl
  | tail h st =>
    obtain ⟨t, ht, rfl⟩ := st
    exact ((shorter C ht).not_ge (e.trans (monot C h))).elim

lemma closedUp (hy : C.length (C.simple i * y) < C.length y) (h : R C x y) :
    R C (C.simple i * x) y :=
  (move C i h).elim (fun a => a.trans (simpleDown C hy)) id

lemma closedDown (hx : C.length x < C.length (C.simple i * x)) (h : R C x y) :
    R C x (C.simple i * y) := by
  rcases C.length_simple_mul y i with hu | hd
  · exact h.trans (simpleUp C (by omega))
  obtain ⟨l, hl, el⟩ := C.exists_isReduced (C.simple i * y)
  have e : C.wordProd (i :: l) = y := by rw [C.wordProd_cons, ← el]; simp
  obtain ⟨d, hd', rd, ed⟩ := subR C h _ e
  rcases List.sublist_cons_iff.mp hd' with h' | ⟨r, rfl, _⟩
  · rw [el, ← ed]
    exact ofSub C h' hl
  · have rr : C.IsReduced r := rd.drop 1
    rw [← ed, rd.eq, C.wordProd_cons, C.simple_mul_simple_cancel_left, rr.eq] at hx
    simp at hx

lemma high {x y : W} (h : R C x y) (hy : C.length x < C.length y) :
    ∃ z, R C x z ∧ R C z y ∧ C.length z + 1 = C.length y := by
  by_cases he : C.length x + 1 = C.length y
  · exact ⟨x, .refl, h, he⟩
  obtain ⟨i, hi⟩ := C.exists_leftDescent_of_ne_one (w := y) (by
    intro e; simp [e] at hy)
  unfold CoxeterSystem.IsLeftDescent at hi
  have sy := simpleDown C hi
  have ey := C.length_simple_mul y i
  by_cases hh : R C x (C.simple i * y)
  · exact ⟨_, hh, sy, by omega⟩
  have ex := C.length_simple_mul x i
  have dx : C.length (C.simple i * x) < C.length x := by
    by_contra! ne
    exact hh (closedDown C (by omega) h)
  have ux : C.length (C.simple i * x) < C.length (C.simple i * (C.simple i * x)) := by simpa
  obtain ⟨z, hz, zy, ez⟩ := high (x := C.simple i * x) (y := C.simple i * y)
    (closedDown C ux ((simpleDown C dx).trans h)) (by omega)
  rcases move C i hz with hz' | hz'
  · rw [C.simple_mul_simple_cancel_left] at hz'
    have sz := closedUp C hi (zy.trans sy)
    refine ⟨_, hz', sz, ?_⟩
    rcases C.length_simple_mul z i with up | down
    · omega
    exact (hh (hz'.trans ((simpleDown C (by omega)).trans zy))).elim
  · rw [C.simple_mul_simple_cancel_left] at hz'
    exact (hh (hz'.trans zy)).elim
termination_by C.length y

def seg (x y : W) : Finset W :=
  (Set.Finite.toFinset (s := {w | R C x w ∧ R C w y}) (by
    obtain ⟨l, _, rfl⟩ := C.exists_isReduced y
    apply (List.finite_toSet (l.sublists.map C.wordProd)).subset
    intro w hw
    obtain ⟨a, ha, _, ea⟩ := subR C hw.2 l rfl
    exact List.mem_map.mpr ⟨a, List.mem_sublists.mpr ha, ea⟩))

@[simp] lemma inSeg : z ∈ seg C x y ↔ R C x z ∧ R C z y := by simp [seg]

def wt (x : W) : ℤ := (-1)^C.length x

lemma cancel (hx : C.length x < C.length (C.simple i * x))
    (hy : C.length (C.simple i * y) < C.length y) :
    ∑ z ∈ seg C x y, wt C z = 0 := by
  have m (z) (hz : z ∈ seg C x y) : C.simple i * z ∈ seg C x y :=
    inSeg C |>.mpr ⟨closedDown C hx ((inSeg C).mp hz).1, closedUp C hy ((inSeg C).mp hz).2⟩
  have e : ∑ z ∈ seg C x y, wt C z = ∑ z ∈ seg C x y, -wt C z := by
    apply Finset.sum_bij (fun z _ => C.simple i * z) m
    · intro a _ b _ h; exact mul_left_cancel h
    · intro b hb; exact ⟨_, m b hb, by simp⟩
    · intro z _
      unfold wt
      rcases C.length_simple_mul z i with hu | hd
      · simp [hu, pow_succ]
      · rw [← hd, pow_succ]; simp
  rw [Finset.sum_neg_distrib] at e
  omega

lemma verma {x y : W} (hne : x ≠ y) : ∑ z ∈ seg C x y, wt C z = 0 := by
  by_cases h : R C x y
  · have lt := lt_of_le_of_ne (monot C h) (fun e => hne (same C h e.ge))
    obtain ⟨i, hi⟩ := C.exists_leftDescent_of_ne_one (w := y) (by
      intro e; simp [e] at lt)
    unfold CoxeterSystem.IsLeftDescent at hi
    rcases C.length_simple_mul x i with hu | hd
    · exact cancel C (by omega) hi
    have dx := simpleDown C (w := x) (i := i) (by omega)
    have sx : C.length (C.simple i * x) < C.length (C.simple i * (C.simple i * x)) := by
      rw [C.simple_mul_simple_cancel_left]; omega
    have h1 := cancel C sx hi
    have h2 := verma (x := C.simple i * x) (y := C.simple i * y) (by simpa using hne)
    have h3 := verma (x := x) (y := C.simple i * y) (by
      intro e; rw [e, C.simple_mul_simple_cancel_left] at hd; omega)
    have union : seg C x y ∪ seg C (C.simple i * x) (C.simple i * y) =
        seg C (C.simple i * x) y := by
      ext z
      simp only [Finset.mem_union, inSeg]
      constructor
      · rintro (⟨a,b⟩|⟨a,b⟩)
        · exact ⟨dx.trans a,b⟩
        · exact ⟨a,b.trans (simpleDown C hi)⟩
      · rintro ⟨a,b⟩
        rcases C.length_simple_mul z i with u|d
        · exact .inr ⟨a,closedDown C (by omega) b⟩
        · have := closedUp C (y := z) (i := i) (by omega) a
          rw [C.simple_mul_simple_cancel_left] at this
          exact .inl ⟨this,b⟩
    have inter : seg C x y ∩ seg C (C.simple i * x) (C.simple i * y) =
        seg C x (C.simple i * y) := by
      ext z
      simp only [Finset.mem_inter, inSeg]
      exact ⟨fun a => ⟨a.1.1,a.2.2⟩,fun a =>
        ⟨⟨a.1,a.2.trans (simpleDown C hi)⟩,⟨dx.trans a.1,a.2⟩⟩⟩
    have := Finset.sum_union_inter (s₁ := seg C x y) (s₂ := seg C (C.simple i * x) (C.simple i * y)) (f := wt C)
    rw [union, inter, h1, h2, h3] at this
    omega
  · have e : seg C x y = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      h (((inSeg C).mp hz).1.trans ((inSeg C).mp hz).2)
    simp [e]
termination_by C.length y

end
end RankProof

/- Writing the given linear form as a weighted sum. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
lemma count {P : Type*} [Fintype P] (p : P → Prop) :
    (Nat.card {x // p x} : ℤ) = ∑ x, if p x then (1 : ℤ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

lemma parity (n : ℕ) : (-1 : ℤ)^n =
    (if n % 2 = 0 then 1 else 0) - (if n % 2 = 1 then 1 else 0) := by
  have e := Nat.mod_add_div n 2
  conv => lhs; rw [← e, pow_add, pow_mul]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h|h <;> simp [h]

def value {P : Type*} [Fintype P] (r : P → ℕ) (L : P → P → Prop)
    (a b : ℕ → ℤ) : ℤ :=
  (∑ x, a (r x)) + ∑ x, ∑ y, if L x y ∧ r y = r x + 1 then b (r x) else 0

def va {k : ℕ} (c : Coefficients k) (n j : ℕ) : ℤ :=
  ∑ i : Fin (k+1), ((if j = i.val then c.lowerVertices i else 0) +
    (if j = n - i.val then c.upperVertices i else 0))

def ea {k : ℕ} (c : Coefficients k) (n j : ℕ) : ℤ :=
  ∑ i : Fin (k+1), ((if j = i.val then c.lowerEdges i else 0) +
    (if j = n - 1 - i.val then c.upperEdges i else 0))

lemma evalEq {P : Type*} [Fintype P] (r : P → ℕ) (L : P → P → Prop)
    {k : ℕ} (c : Coefficients k) (n : ℕ) :
    relationValue c n L r = c.constant + value r L (va c n) (ea c n) := by
  have v (j : ℕ) (d : ℤ) : d * vertexCount r j = ∑ x, if r x = j then d else 0 := by
    rw [vertexCount, count, Finset.mul_sum]
    simp
  have e (j : ℕ) (d : ℤ) : d * edgeCount L r j =
      ∑ x, ∑ y, if L x y ∧ r y = r x + 1 then (if r x = j then d else 0) else 0 := by
    rw [edgeCount, count, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : r x = j <;> simp [h, and_comm]
  unfold relationValue value va ea
  have sw (f : Fin (k+1) → ℕ → ℤ) :
      (∑ x, ∑ y, if L x y ∧ r y = r x + 1 then ∑ i, f i (r x) else 0) =
      ∑ i, ∑ x, ∑ y, if L x y ∧ r y = r x + 1 then f i (r x) else 0 := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin (k+1)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm (s := Finset.univ (α := Fin (k+1)))]
    simp [Finset.sum_ite_irrel]
  rw [sw (fun i j => (if j = i.val then c.lowerEdges i else 0) +
    (if j = n - 1 - i.val then c.upperEdges i else 0)), Finset.sum_comm (s := Finset.univ (α := P))]
  simp only [v, e, ite_add_zero, Finset.sum_add_distrib, add_assoc]

end
end RankProof

/- The Eulerian rank on a Bruhat interval. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
universe u
variable {B W : Type u} [Group W] {M : CoxeterMatrix B} (C : CoxeterSystem M W)

lemma reverseImp {x y : W} {n : ℕ} (T : ∀ P : Type u, (P → P → Prop) → (P → ℕ) → Prop)
    (h : ∀ (P : Type u) [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]
          (rank : P → ℕ), IsEulerianRank rank n →
        T P (fun a b : P => a ≤ b) rank)
    (xy : BruhatLE C x y) (hn : C.length y - C.length x = n) :
    T (Interval C x y) (fun a b => BruhatLE C a.val b.val)
          (fun a => C.length a.val - C.length x) := by
  let P := Interval C x y
  have lo (a : P) := (br C).mp a.property.1
  have up (a : P) := (br C).mp a.property.2
  let _ : Fintype P := Fintype.subtype (seg C x y) (by intro z; simp [br])
  let _ : PartialOrder P := {
    le := fun a b => BruhatLE C a.val b.val
    le_refl := fun _ => (br C).mpr .refl
    le_trans := fun _ _ _ p q => (br C).mpr (((br C).mp p).trans ((br C).mp q))
    le_antisymm := fun _ _ p q => Subtype.ext (same C ((br C).mp p) (monot C ((br C).mp q))) }
  let _ : OrderBot P := { bot := ⟨x,(br C).mpr .refl,xy⟩, bot_le := fun a => a.property.1 }
  let _ : OrderTop P := { top := ⟨y,xy,(br C).mpr .refl⟩, le_top := fun a => a.property.2 }
  let r := fun a : P => C.length a.val - C.length x
  have lt (a b : P) (p : a < b) : C.length a.val < C.length b.val := by
    exact lt_of_not_ge fun ne => p.ne (Subtype.ext (same C ((br C).mp p.le) ne))
  apply h P r
  refine ⟨Nat.sub_self _, hn, ?_, ?_, ?_⟩
  · intro a b hab
    have := lt a b hab
    have := monot C (lo a)
    unfold r; omega
  · intro a b hab
    obtain ⟨z, az, zb, ez⟩ := high C ((br C).mp hab.1.le) (lt a b hab.1)
    let d : P := ⟨z,(br C).mpr ((lo a).trans az),(br C).mpr (zb.trans (up b))⟩
    have ad : a ≤ d := (br C).mpr az
    have db : d ≤ b := (br C).mpr zb
    have eq : a = d := ad.eq_or_lt.resolve_right fun had =>
      hab.2 had (db.lt_of_ne fun e => by
        have ee : z = b.val := congrArg Subtype.val e
        rw [ee] at ez; omega)
    have e : a.val = z := congrArg Subtype.val eq
    have := monot C (lo a)
    unfold r
    rw [← e] at ez
    omega
  · intro a b hab
    have ne : a.val ≠ b.val := fun e => hab.ne (Subtype.ext e)
    have hs : (∑ z : P, if a ≤ z ∧ z ≤ b then wt C z.val else 0) = 0 := by
      rw [← Finset.sum_filter]
      refine Eq.trans ?_ (verma C ne)
      apply Finset.sum_bij (fun z _ => z.val)
      · intro z hz
        obtain ⟨_,l,u⟩ := Finset.mem_filter.mp hz
        exact (inSeg C).mpr ⟨(br C).mp l,(br C).mp u⟩
      · intro z _ w _ e; exact Subtype.ext e
      · intro z hz
        obtain ⟨l,u⟩ := (inSeg C).mp hz
        exact ⟨⟨z,(br C).mpr ((lo a).trans l),(br C).mpr (u.trans (up b))⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(br C).mpr l,(br C).mpr u⟩,rfl⟩
      · intros; rfl
    apply Int.ofNat_inj.mp
    rw [count, count, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    apply mul_left_cancel₀ (show wt C a.val ≠ 0 by simp [wt])
    rw [mul_zero, Finset.mul_sum]
    refine Eq.trans ?_ hs
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : a ≤ z ∧ z ≤ b
    · have hle := monot C ((br C).mp hz.1)
      have hlo := monot C (lo a)
      simp only [hz.1, hz.2, true_and, if_true, ← parity, wt, ← pow_add]
      congr 1
      unfold r; omega
    · by_cases l : a ≤ z
      · have u : ¬z ≤ b := fun p => hz ⟨l,p⟩
        simp [u]
      · simp [l]

end
end RankProof

/- Reduced words for the universal Coxeter matrix. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (C : CoxeterSystem M W)

def good (l : List B) := l.IsChain (· ≠ ·)

def words (l : List B) := l.sublists.toFinset.filter good

@[simp] lemma memWords {u l : List B} : u ∈ words l ↔ u.Sublist l ∧ good u := by
  simp [words]

lemma pushGood {a : B} {l : List B} (ha : a ∉ l) (hl : good l) : good (a :: l) := by
  cases l with
  | nil => simp [good]
  | cons b l => exact List.isChain_cons_cons.mpr ⟨by simp_all,hl⟩

lemma endGood {a : B} {l : List B} (ha : a ∉ l) (hl : good l) : good (l ++ [a]) := by
  induction l with
  | nil => simp [good]
  | cons b l ih =>
    cases l with
    | nil => simp_all [good, ne_comm]
    | cons d l =>
      obtain ⟨ne,h⟩ := List.isChain_cons_cons.mp hl
      exact List.isChain_cons_cons.mpr ⟨ne,ih (by simp_all) h⟩

def uni (B : Type*) : CoxeterMatrix B where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; ext i j; simp [eq_comm]
  diagonal := by simp
  off_diagonal := by intro i j h; simp [h]

def uc (B : Type*) := (uni B).toCoxeterSystem

def toggle (i : B) : Function.End (List B) := fun l =>
  if good l then (if l.head? = some i then l.tail else i :: l) else l

lemma togLift : (uni B).IsLiftable toggle := by
  intro i j
  by_cases h : i = j
  · subst j
    rw [(uni B).diagonal, pow_one]
    funext l
    change toggle i (toggle i l) = l
    by_cases hl : good l
    · cases l with
      | nil => simp [toggle,good]
      | cons a l =>
        by_cases e : a = i
        · subst a
          cases l with
          | nil => simp [toggle,good]
          | cons b l =>
            have ⟨hne,hg⟩ := List.isChain_cons_cons.mp hl
            simp [toggle,hl,show good (b :: l) from hg,Ne.symm hne]
        · have hg : good (i :: a :: l) := List.isChain_cons_cons.mpr ⟨Ne.symm e,hl⟩
          simp [toggle,hl,hg,e]
    · simp [toggle,hl]
  · have he : uni B i j = 0 := if_neg h
    rw [he,pow_zero]

def normal (w : (uni B).Group) : List B := (uc B).lift ⟨toggle,togLift⟩ w []

lemma normCons (i : B) (l : List B) :
    normal ((uc B).wordProd (i :: l)) = toggle i (normal ((uc B).wordProd l)) := by
  unfold normal
  rw [CoxeterSystem.wordProd_cons, map_mul, CoxeterSystem.lift_apply_simple]
  rfl

lemma normGood {l : List B} (hl : good l) : normal ((uc B).wordProd l) = l := by
  induction l with
  | nil => simp only [normal,CoxeterSystem.wordProd_nil,map_one]; rfl
  | cons i l ih =>
    rw [normCons]
    cases l with
    | nil => rw [ih (by simp [good])]; simp [toggle,good]
    | cons a l =>
      obtain ⟨hne,hg⟩ := List.isChain_cons_cons.mp hl
      rw [ih hg]
      simp [toggle,show good (a :: l) from hg,Ne.symm hne]

lemma redGood {l : List B} (hl : (uc B).IsReduced l) : good l := by
  induction l with
  | nil => simp [good]
  | cons i l ih =>
    have h : (uc B).IsReduced l := hl.drop 1
    cases l with
    | nil => simp [good]
    | cons a l =>
      refine List.isChain_cons_cons.mpr ⟨?_,ih h⟩
      intro e
      subst a
      have he := hl.eq
      simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.simple_mul_simple_cancel_left,
        List.length_cons] at he
      have := (uc B).length_wordProd_le l
      omega

lemma goodRed {l : List B} (hl : good l) : (uc B).IsReduced l := by
  obtain ⟨r,hr,e⟩ := (uc B).exists_isReduced ((uc B).wordProd l)
  have eq := congrArg normal e
  rw [normGood hl,normGood (redGood hr)] at eq
  exact eq.symm ▸ hr

lemma wordLe {a b : List B} (ha : good a) (hb : good b) :
    BruhatLE (uc B) ((uc B).wordProd a) ((uc B).wordProd b) ↔ a.Sublist b := by
  constructor
  · intro h
    obtain ⟨l,hl,rl,el⟩ := subR (uc B) ((br _).mp h) b rfl
    have eq := congrArg normal el
    rw [normGood (redGood rl),normGood ha] at eq
    exact eq ▸ hl
  · exact fun h => ⟨a,b,goodRed ha,goodRed hb,rfl,rfl,h⟩

end
end RankProof

/- Weighted sums on subwords and adjoining a letter. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (C : CoxeterSystem M W)

def link (b : ℕ → ℤ) (x y : List B) :=
  if x.Sublist y ∧ y.length = x.length + 1 then b x.length else 0

def valW (S : Finset (List B)) (a b : ℕ → ℤ) : ℤ :=
  (∑ x ∈ S, a x.length) + ∑ x ∈ S, ∑ y ∈ S, link b x y

def plus (a b : ℕ → ℤ) (i : ℕ) := a i + a (i+1) + b i
def dbl (b : ℕ → ℤ) (i : ℕ) := b i + b (i+1)

abbrev wi (l : List B) := Interval (uc B) 1 ((uc B).wordProd l)

lemma wiEquiv {l : List B} (hl : good l) :
    ∃ e : ↥(words l) ≃ wi l, ∀ x, (e x).val = (uc B).wordProd x.val := by
  let f : ↥(words l) → wi l := fun x =>
    ⟨(uc B).wordProd x.val, by
      have hx := (memWords.mp x.property).2
      exact ⟨⟨[],x.val,goodRed (by simp [good]),goodRed hx,by simp,rfl,List.nil_sublist _⟩,
        (wordLe hx hl).mpr (memWords.mp x.property).1⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e : (uc B).wordProd x.val = (uc B).wordProd y.val := congrArg Subtype.val h
      have := congrArg normal e
      rw [normGood (memWords.mp x.property).2,normGood (memWords.mp y.property).2] at this
      exact Subtype.ext this
    · intro y
      obtain ⟨d,hd,rd,ed⟩ := subR (uc B) ((br _).mp y.property.2) l rfl
      exact ⟨⟨d,memWords.mpr ⟨hd,redGood rd⟩⟩,Subtype.ext ed⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

lemma evalW {l : List B} (hl : good l) [Fintype (wi l)] (a b : ℕ → ℤ) :
    value (fun x : wi l => (uc B).length x.val - (uc B).length 1)
      (fun x y => BruhatLE (uc B) x.val y.val) a b = valW (words l) a b := by
  obtain ⟨e,he⟩ := wiEquiv hl
  have len (x : ↥(words l)) : (uc B).length (e x).val - (uc B).length 1 = x.val.length := by
    rw [he,(goodRed (memWords.mp x.property).2).eq]; simp
  unfold value valW
  congr 1
  · rw [← Finset.sum_attach (words l) (fun x => a x.length)]
    exact Fintype.sum_equiv e _ _ (fun x => by dsimp only; rw [len]) |>.symm
  · rw [← Finset.sum_attach (words l) (fun x => ∑ y ∈ words l, link b x y)]
    symm
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [← Finset.sum_attach (words l) (link b x.val)]
    refine Fintype.sum_equiv e _ _ fun y => ?_
    dsimp only
    simp only [len]
    simp only [he,wordLe (memWords.mp x.property).2 (memWords.mp y.property).2,link]

variable (S : Finset (List B)) (i : B) (a b : ℕ → ℤ)

def grow (S : Finset (List B)) (i : B) := S ∪ S.image (List.cons i)

lemma splitSum (fresh : ∀ x ∈ S, ∀ y, x ≠ i :: y) (f : List B → ℤ) :
    ∑ x ∈ grow S i, f x = (∑ x ∈ S, f x) + ∑ x ∈ S, f (i :: x) := by
  have dis : Disjoint S (S.image (List.cons i)) := by
    refine Finset.disjoint_left.mpr fun x hx he => ?_
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp he
    exact fresh _ hx y rfl
  rw [grow, Finset.sum_union dis, Finset.sum_image]
  intro x _ y _ e
  exact (List.cons.inj e).2

lemma growVal (fresh : ∀ x ∈ S, ∀ y, x ≠ i :: y) (nil : [] ∈ S)
    (last : ∀ x y, y ∈ S → (i :: x).Sublist y → x = []) :
    valW (grow S i) a b = valW S (plus a b) (dbl b) + ∑ y ∈ S, link b [i] y := by
  have vert (x) (hx : x ∈ S) :
      (∑ y ∈ S, link b x (i :: y)) = b x.length := by
    have eq (y : List B) : link b x (i :: y) = if y = x then b x.length else 0 := by
      have h : x.Sublist (i :: y) ∧ (i :: y).length = x.length + 1 ↔ y = x := by
        constructor
        · rintro ⟨h,e⟩
          rcases List.sublist_cons_iff.mp h with h|⟨z,ez,_⟩
          · exact (h.eq_of_length (by simp at e; omega)).symm
          · exact (fresh x hx z ez).elim
        · rintro rfl; exact ⟨List.Sublist.cons _ (.refl _),rfl⟩
      simp only [link,h]
    simp_rw [eq]
    simp [hx]
  have hor (x y : List B) : link (dbl b) x y =
      link b x y + link b (i :: x) (i :: y) := by
    simp [link, dbl, List.cons_sublist_cons]
    split <;> simp
  have cross : (∑ x ∈ S, ∑ y ∈ S, link b (i :: x) y) = ∑ y ∈ S, link b [i] y := by
    rw [Finset.sum_eq_single_of_mem [] nil]
    intro x _ ne
    refine Finset.sum_eq_zero fun y hy => ?_
    exact if_neg fun h => ne (last x y hy h.1)
  unfold valW
  rw [splitSum S i fresh, splitSum S i fresh]
  simp_rw [splitSum S i fresh, hor, plus, List.length_cons, Finset.sum_add_distrib]
  rw [cross,Finset.sum_congr (s₁ := S) rfl vert]
  ring

end
end RankProof

/- Comparing equal and distinct outer letters. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (C : CoxeterSystem M W)

variable {i : B} {l : List B} (a b : ℕ → ℤ)

lemma chainVal (hi : i ∉ l) :
    valW (words (i :: l)) a b = valW (words l) (plus a b) (dbl b) := by
  have no (x) (hx : x ∈ words l) : i ∉ x :=
    fun h => hi ((memWords.mp hx).1.subset h)
  have eq : words (i :: l) = grow (words l) i := by
    ext x
    simp only [memWords, grow, Finset.mem_union,Finset.mem_image,List.sublist_cons_iff]
    constructor
    · rintro ⟨h|⟨y,rfl,h⟩,g⟩
      · exact .inl ⟨h,g⟩
      · exact .inr ⟨y,⟨h,g.tail⟩,rfl⟩
    · rintro (⟨h,g⟩|⟨y,⟨h,g⟩,rfl⟩)
      · exact ⟨.inl h,g⟩
      · exact ⟨.inr ⟨y,rfl,h⟩,pushGood (fun p => hi (h.subset p)) g⟩
  rw [eq, growVal]
  · rw [Finset.sum_eq_zero (f := link b [i]), add_zero]
    intro y hy
    exact if_neg fun h => no y hy (h.1.subset (by simp))
  · rintro x hx y rfl
    exact no _ hx (by simp)
  · simp [good]
  · exact fun _ y hy h => (no y hy (h.subset (by simp))).elim

lemma ends (hi : i ∉ l) {x : List B} (h : (i :: x).Sublist (l ++ [i])) : x = [] := by
  induction l with
  | nil =>
    have := h.length_le
    simpa using this
  | cons j l ih =>
    rcases List.sublist_cons_iff.mp h with h | ⟨y,e,_⟩
    · exact ih (by simp_all) h
    · cases e; simp at hi

def rem (l : List B) (i : B) := (words (l ++ [i])).erase [i]

lemma remNil : [] ∈ rem l i := by simp [rem,good]

lemma remFresh (hi : i ∉ l) : ∀ x ∈ rem l i, ∀ y, x ≠ i :: y := by
  rintro x hx y rfl
  obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hx
  exact ne (by rw [ends hi (memWords.mp hy).1])

lemma sandWords (hi : i ∉ l) : words (i :: (l ++ [i])) = grow (rem l i) i := by
  have ok (x : List B) (hx : x ∈ rem l i) : x ∈ words (l ++ [i]) := Finset.mem_of_mem_erase hx
  ext x
  rw [memWords,List.sublist_cons_iff,grow,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨h|⟨y,rfl,h⟩,g⟩
    · by_cases e : x = [i]
      · exact .inr ⟨[],remNil,e.symm⟩
      · exact .inl (Finset.mem_erase.mpr ⟨e,memWords.mpr ⟨h,g⟩⟩)
    · have ne : y ≠ [i] := by rintro rfl; simp [good] at g
      exact .inr ⟨y,Finset.mem_erase.mpr ⟨ne,memWords.mpr ⟨h,g.tail⟩⟩,rfl⟩
  · rintro (hx|⟨y,hy,rfl⟩)
    · exact ⟨.inl (memWords.mp (ok x hx)).1,(memWords.mp (ok x hx)).2⟩
    · refine ⟨.inr ⟨y,rfl,(memWords.mp (ok y hy)).1⟩,?_⟩
      cases y with
      | nil => simp [good]
      | cons j z =>
        exact List.isChain_cons_cons.mpr ⟨fun e => remFresh hi _ hy z (by rw [e]),
          (memWords.mp (ok _ hy)).2⟩

lemma row (hi : i ∉ l) :
    ∑ y ∈ rem l i, link b [i] y = (l.toFinset.card : ℤ) * b 1 := by
  let s := (rem l i).filter fun y => [i].Sublist y ∧ y.length = 2
  have eq : s = l.toFinset.image (fun j => [j,i]) := by
    ext y
    simp only [s, rem,Finset.mem_filter,Finset.mem_erase,memWords,Finset.mem_image,
      List.mem_toFinset]
    constructor
    · rintro ⟨⟨_,h,_⟩,hy,e⟩
      obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp h
      have nv : v ≠ [] := by
        intro ev
        simp only [ev,List.append_nil] at hy
        exact hi (hu.subset (hy.subset (by simp)))
      have ev := hv.eq_of_length_le (by simp; exact List.length_pos_iff.mpr nv)
      subst v
      simp at e
      obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp e
      exact ⟨j,hu.subset (by simp),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      have ne : j ≠ i := by rintro rfl; contradiction
      have sub : [j].Sublist l := by simpa using hj
      exact ⟨⟨by simp,sub.append (.refl [i]),by simp [good,ne]⟩,
        List.Sublist.cons _ (.refl _),rfl⟩
  change (∑ y ∈ rem l i, if [i].Sublist y ∧ y.length = 2 then b 1 else 0) = _
  rw [← Finset.sum_filter]
  change (∑ _ ∈ s, b 1) = _
  rw [eq,Finset.sum_image]
  · simp
  · intro x _ y _ h; simpa using h

lemma insVal (S : Finset (List B)) (hnil : [] ∈ S) (h : [i] ∉ S) :
    valW (insert [i] S) a b = valW S a b + a 1 + b 0 + ∑ y ∈ S, link b [i] y := by
  have inc (x : List B) : link b x [i] = if x = [] then b 0 else 0 := by
    cases x <;> simp [link]
  unfold valW
  simp only [Finset.sum_insert h,List.length_cons,List.length_nil,zero_add,Finset.sum_add_distrib,
    inc]
  simp [hnil]
  ring

lemma sandwich (hi : i ∉ l) :
    valW (words (i :: (l ++ [i]))) a b =
    valW (words (l ++ [i])) (plus a b) (dbl b) -
      (a 1 + a 2 + b 0 + 2*b 1 + l.toFinset.card * b 2) := by
  have he : words (l ++ [i]) = insert [i] (rem l i) := by
    unfold rem
    rw [Finset.insert_erase (by simp [good])]
  have last (x y) (hy : y ∈ rem l i) (h : (i :: x).Sublist y) : x = [] :=
    ends hi (h.trans (memWords.mp (Finset.mem_of_mem_erase hy)).1)
  rw [sandWords hi,growVal _ _ _ _ (remFresh hi) remNil last, he,
    insVal _ _ _ remNil (by simp [rem]), row _ hi,row _ hi]
  simp only [plus,dbl]
  ring

end
end RankProof

/- Eliminating interior edge weights and alternating the vertex weights. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (C : CoxeterSystem M W)

variable [Infinite B] {n : ℕ} {a b : ℕ → ℤ} {d : ℤ}

def Van (B : Type*) (n : ℕ) (d : ℤ) (a b : ℕ → ℤ) :=
  ∀ l : List B, good l → l.length = n → d + valW (words l) a b = 0

lemma newLetter (l : List B) : ∃ i, i ∉ l := by
  obtain ⟨i,h⟩ := Infinite.exists_notMem_finset l.toFinset
  exact ⟨i,by simpa using h⟩

lemma stringOf (B : Type*) [Infinite B] (n : ℕ) :
    ∃ l : List B, good l ∧ l.length = n := by
  induction n with
  | zero => exact ⟨[],by simp [good],rfl⟩
  | succ n ih =>
    obtain ⟨l,h,e⟩ := ih
    obtain ⟨i,hi⟩ := newLetter l
    exact ⟨i::l,pushGood hi h,by simp [e]⟩

omit [Infinite B] in
lemma bothGood {l : List B} {i : B} (hl : good l) (hne : l ≠ []) (hi : i ∉ l) :
    good (i :: (l ++ [i])) := by
  have h := endGood hi hl
  cases l with
  | nil => contradiction
  | cons j l => exact List.isChain_cons_cons.mpr ⟨by simp_all,h⟩

lemma lower (h : Van B (n+1) d a b) : Van B n d (plus a b) (dbl b) := by
  intro l hl e
  obtain ⟨i,hi⟩ := newLetter l
  rw [← chainVal _ _ hi]
  exact h _ (pushGood hi hl) (by simp [e])

lemma restrictW (h : Van B n d a b) {l : List B} (hl : good l) (hne : l ≠ [])
    (e : l.length + 2 = n) :
    a 1 + a 2 + b 0 + 2*b 1 + l.toFinset.card * b 2 = 0 := by
  obtain ⟨i,hi⟩ := newLetter l
  obtain ⟨j,hj⟩ := newLetter (l ++ [i])
  have h1 := h _ (bothGood hl hne hi) (by simp; omega)
  have h2 := h _ (pushGood hj (endGood hi hl)) (by simp; omega)
  rw [sandwich _ _ hi] at h1
  rw [chainVal _ _ hj] at h2
  omega

lemma startB (h : Van B n d a b) (hn : 5 ≤ n) : b 2 = 0 := by
  obtain ⟨l,hl,el⟩ := stringOf B (n-4)
  obtain ⟨i,hi⟩ := newLetter l
  obtain ⟨j,hj⟩ := newLetter (i::l)
  have h1 := restrictW h (bothGood hl (by intro e; simp [e] at el; omega) hi)
    (by simp) (by simp; omega)
  have h2 := restrictW h (pushGood hj (pushGood hi hl)) (by simp) (by simp; omega)
  have ne : i ∉ l.toFinset := by simpa using hi
  have nf : j ∉ insert i l.toFinset := by simpa using hj
  have eq : (i :: (l ++ [i])).toFinset = insert i l.toFinset := by ext; simp
  rw [eq] at h1
  simp only [List.toFinset_cons,Finset.card_insert_of_notMem ne,
    Finset.card_insert_of_notMem nf,Nat.cast_add,Nat.cast_one] at h1 h2
  linarith

lemma allB {n : ℕ} (h : Van B n d a b) (j : ℕ) (hj : 2 ≤ j) (hn : j + 3 ≤ n) :
    b j = 0 := by
  induction j generalizing a b n with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 1
    · subst j; exact startB h (by omega)
    cases n with
    | zero => omega
    | succ n =>
      have ht := ih (lower h) (by omega) (by omega)
      have hs := ih h (by omega) (by omega)
      unfold dbl at ht; omega

lemma allA (h : Van B n d a (fun _ => 0)) (j : ℕ) (hj : 1 ≤ j) (hn : j + 2 ≤ n) :
    a j + a (j+1) = 0 := by
  induction j generalizing a n with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 0
    · subst j
      obtain ⟨l,hl,el⟩ := stringOf B (n-2)
      have := restrictW h hl (by intro e; simp [e] at el; omega) (by omega)
      simpa using this
    cases n with
    | zero => omega
    | succ n =>
      have hh := lower h
      have hz : dbl (fun _ => 0) = fun _ => 0 := by funext x; simp [dbl]
      rw [hz] at hh
      have ht := ih hh (by omega) (by omega)
      have hs := ih h (by omega) (by omega)
      simp only [plus,add_zero] at ht; omega

end
end RankProof

/- Boundary edges in Eulerian posets. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
variable {P : Type*} [PartialOrder P] [OrderBot P] [OrderTop P]
  {r : P → ℕ} {n : ℕ}

lemma monoR (h : IsEulerianRank r n) : Monotone r :=
  fun x y xy => xy.eq_or_lt.elim (fun e => (congrArg r e).le) (fun lt => (h.2.2.1 x y lt).le)

lemma rigid (h : IsEulerianRank r n) {x y : P} (xy : x ≤ y) (e : r x = r y) : x = y :=
  xy.eq_or_lt.resolve_right fun lt => (h.2.2.1 x y lt).ne e

lemma bound (h : IsEulerianRank r n) (x : P) : r x ≤ n :=
  (monoR h le_top).trans h.2.1.le

lemma bottom (h : IsEulerianRank r n) (x : P) : r x = 0 ↔ x = ⊥ :=
  ⟨fun e => (rigid h bot_le (h.1.trans e.symm)).symm,fun e => e.symm ▸ h.1⟩

lemma topR (h : IsEulerianRank r n) (x : P) : r x = n ↔ x = ⊤ :=
  ⟨fun e => rigid h le_top (e.trans h.2.1.symm),fun e => e.symm ▸ h.2.1⟩

variable [Fintype P]

lemma diamond (h : IsEulerianRank r n) (x y : P) (xy : x ≤ y) (gap : r y = r x + 2)
    (v : ℤ) :
    (∑ z, if x ≤ z ∧ z ≤ y ∧ r z = r x + 1 then v else 0) = 2 * v := by
  have lt := xy.lt_of_ne (by intro e; rw [e] at gap; omega)
  have e := congrArg (Nat.cast : ℕ → ℤ) (h.2.2.2.2 x y lt)
  rw [count,count] at e
  have even (z : P) :
      (@ite ℤ (x ≤ z ∧ z ≤ y ∧ (r z - r x) % 2 = 0) (Classical.propDecidable _) 1 0) =
      (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
    by_cases ex : z = x
    · subst z; simp [xy,lt.ne]
    by_cases ey : z = y
    · subst z; simp [xy,lt.ne',gap]
    have ne : ¬(x ≤ z ∧ z ≤ y ∧ (r z - r x) % 2 = 0) := by
      rintro ⟨l,u,p⟩
      have := h.2.2.1 x z (l.lt_of_ne (Ne.symm ex))
      have := h.2.2.1 z y (u.lt_of_ne ey)
      omega
    simp [ne,ex,ey]
  have ee := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => even z)
  have e := ee.symm.trans e
  rw [Finset.sum_add_distrib] at e
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  rw [show (2:ℤ) = 1 + 1 from rfl,e,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  have iff : x ≤ z ∧ z ≤ y ∧ (r z - r x) % 2 = 1 ↔ x ≤ z ∧ z ≤ y ∧ r z = r x + 1 := by
    refine and_congr_right fun l => and_congr_right fun u => ?_
    have := monoR h l
    have := monoR h u
    omega
  simp [iff]

def adjust (n : ℕ) (a b : ℕ → ℤ) (j : ℕ) :=
  a j + ((if j = 1 then b 0 else 0) + (if j = 2 then 2 * b 1 else 0) +
    (if 4 ≤ n ∧ j = n-2 then 2 * b (n-2) else 0) + (if j = n-1 then b (n-1) else 0))

lemma collapse (h : IsEulerianRank r n) (hn : 3 ≤ n) (a b : ℕ → ℤ)
    (zero : ∀ j, 2 ≤ j → j+3 ≤ n → b j = 0) :
    value r (· ≤ ·) a b = value r (· ≤ ·) (adjust n a b) (fun _ => 0) := by
  let lo (x y : P) := if x = ⊥ ∧ r y = 1 then b 0 else 0
  let ld (x y : P) := if x ≤ y ∧ r x = 1 ∧ r y = 2 then b 1 else 0
  let ud (x y : P) := if 4 ≤ n ∧ x ≤ y ∧ r x = n-2 ∧ r y = n-1 then b (n-2) else 0
  let up (x y : P) := if y = ⊤ ∧ r x = n-1 then b (n-1) else 0
  have pt (x y : P) : (if x ≤ y ∧ r y = r x + 1 then b (r x) else 0) =
      lo x y + ld x y + ud x y + up x y := by
    unfold lo ld ud up
    rw [← bottom h, ← topR h]
    have := bound h y
    have hb := bound h x
    have hl : r x = 0 → x ≤ y := fun e => (bottom h x).mp e ▸ bot_le
    have hu : r y = n → x ≤ y := fun e => (topR h y).mp e ▸ le_top
    by_cases le : x ≤ y
    · simp only [le,true_and]
      by_cases e : r x = 0
      · simp [e,show 0 ≠ n-2 by omega,show 0 ≠ n-1 by omega]
      by_cases f : r x = 1
      · simp [f, show ¬(4 ≤ n ∧ 1 = n-2 ∧ r y = n-1) by omega,show 1 ≠ n-1 by omega]
      by_cases g : r x = n-2
      · have gn : 4 ≤ n := by omega
        simp [gn,g,show n-2+1 = n-1 by omega,show n-2 ≠ 0 by omega,show n-2 ≠ 1 by omega,
          show n-2 ≠ n-1 by omega]
      by_cases m : r x = n-1
      · simp [m,show n-1+1 = n by omega,show n-1 ≠ 0 by omega,show n-1 ≠ 1 by omega,
          show n-1 ≠ n-2 by omega]
      have nz : r y = r x + 1 → b (r x) = 0 := fun _ => zero _ (by omega) (by omega)
      simp [e,f,g,m]
      exact nz
    · simp [le, mt hl le,mt hu le]
  have cl (y : P) : (∑ x, lo x y) = if r y = 1 then b 0 else 0 := by
    by_cases e : r y = 1 <;> simp [lo,e]
  have dl (y : P) : (∑ x, ld x y) = if r y = 2 then 2 * b 1 else 0 := by
    by_cases e : r y = 2
    · simpa [ld,e,h.1] using diamond h ⊥ y bot_le (by rw [h.1,e]) (b 1)
    · simp [ld,e]
  have du (x : P) : (∑ y, ud x y) = if 4 ≤ n ∧ r x = n-2 then 2 * b (n-2) else 0 := by
    by_cases e : 4 ≤ n ∧ r x = n-2
    · simpa [ud,e.1,e.2,show n-2+1 = n-1 by omega] using
        diamond h x ⊤ le_top (by rw [h.2.1]; omega) (b (n-2))
    · rw [if_neg e]
      exact Finset.sum_eq_zero fun y _ => if_neg fun p => e ⟨p.1,p.2.2.1⟩
  have cu (x : P) : (∑ y, up x y) = if r x = n-1 then b (n-1) else 0 := by
    by_cases e : r x = n-1 <;> simp [up,e]
  simp only [value,pt,Finset.sum_add_distrib,du,cu,adjust,ite_self,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_comm (f := lo),Finset.sum_comm (f := ld)]
  simp only [cl,dl]

end
end RankProof

/- The remaining linear form depends only on the two endpoints. -/
open OMA.S_mo_32833
namespace RankProof
noncomputable section
open scoped Classical
universe u
variable {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] [OrderTop P]
  {r : P → ℕ} {n : ℕ}

lemma eulSum (h : IsEulerianRank r n) (hn : 3 ≤ n) : ∑ x, (-1:ℤ)^r x = 0 := by
  have lt : (⊥ : P) < ⊤ := bot_lt_iff_ne_bot.mpr (by
    intro e; have ht := h.2.1; rw [e,h.1] at ht; omega)
  have e := congrArg (Nat.cast : ℕ → ℤ) (h.2.2.2.2 ⊥ ⊤ lt)
  rw [count,count,← sub_eq_zero,← Finset.sum_sub_distrib] at e
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [h.1,parity]

def endValue (n : ℕ) (a : ℕ → ℤ) := (a 0 + a 1) + (a n + (-1)^n * a 1)

lemma endEq (h : IsEulerianRank r n) (hn : 3 ≤ n) (a : ℕ → ℤ)
    (ha : ∀ j, 1 ≤ j → j+2 ≤ n → a j + a (j+1) = 0) :
    value r (· ≤ ·) a (fun _ => 0) = endValue n a := by
  have alt (j) (hj : 1 ≤ j) (he : j < n) : a j = (-1)^j * (-a 1) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : j = 0
      · simp [e]
      have eq := ha j (by omega) (by omega)
      rw [pow_succ, mul_neg_one,neg_mul,← ih (by omega) (by omega)]
      omega
  have term (x : P) : a (r x) =
      (-1)^r x * (-a 1) + (if x = ⊥ then a 0 + a 1 else 0) +
        (if x = ⊤ then a n + (-1)^n * a 1 else 0) := by
    rw [← bottom h, ← topR h]
    by_cases e : r x = 0
    · simp [e, show 0 ≠ n by omega]
    by_cases f : r x = n
    · simp [f, show n ≠ 0 by omega]
    have := bound h x
    simp [e,f,alt (r x) (by omega) (by omega)]
  unfold value
  simp only [ite_self,Finset.sum_const_zero,add_zero]
  simp_rw [term, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, eulSum h hn]
  simp [endValue]

variable {B : Type u} {k : ℕ} {c : Coefficients k}

def Realized (B : Type u) (n : ℕ) {k : ℕ} (c : Coefficients k) :=
  ∀ l : List B, good l → l.length = n →
    relationValue c n (fun x y : wi l => BruhatLE (uc B) x.val y.val)
      (fun x => (uc B).length x.val - (uc B).length 1) = 0

lemma lowerOne {l : List B} (hl : good l) : BruhatLE (uc B) 1 ((uc B).wordProd l) :=
  ⟨[],l,goodRed (by simp [good]),goodRed hl,by simp,rfl,List.nil_sublist _⟩

lemma toWords (h : Realized B n c) (a b : ℕ → ℤ)
    (eq : ∀ (Q : Type u) [Fintype Q] [PartialOrder Q] [OrderBot Q] [OrderTop Q]
      (s : Q → ℕ), IsEulerianRank s n →
      relationValue c n (fun x y : Q => x ≤ y) s =
      c.constant + value s (· ≤ ·) a b) :
    Van B n c.constant a b := by
  intro l hl e
  have hf := h l hl e
  obtain ⟨f,_⟩ := wiEquiv hl
  let _ : Fintype (wi l) := Fintype.ofEquiv _ f
  have aux := reverseImp (uc B) (n := n)
    (fun Q L s => ∀ [Fintype Q], relationValue c n L s =
      c.constant + value s L a b)
    (by
      intro Q fq po bo to' s hs fq'
      have he := Subsingleton.elim fq' fq
      subst fq'
      exact eq Q s hs)
    (lowerOne hl) (by simp [(goodRed hl).eq,e])
  rw [← evalW hl]
  exact aux.symm.trans hf

lemma forward [Infinite B] (h : Realized B n c) (hn : 3 ≤ n) (hr : IsEulerianRank r n) :
    relationValue c n (fun x y : P => x ≤ y) r = 0 := by
  let a := va c n
  let b := ea c n
  let A := adjust n a b
  have van := toWords h a b (fun Q _ _ _ _ s _ => evalEq s (· ≤ ·) c n)
  have zb := allB van
  have norm := toWords h A (fun _ => 0) (by
    intro Q _ _ _ _ s hs
    rw [evalEq,collapse hs hn _ _ zb])
  have za := allA norm
  have final (x y : (uni B).Group) := reverseImp (x := x) (y := y) (uc B) (n := n)
    (fun Q L s => ∀ [Fintype Q], value s L A (fun _ => 0) = endValue n A)
    (by
      intro Q fq po bo to' s hs fq'
      have he := Subsingleton.elim fq' fq
      subst fq'
      exact endEq hs hn A za)
  obtain ⟨l,hl,e⟩ := stringOf B n
  obtain ⟨f,_⟩ := wiEquiv hl
  let _ : Fintype (wi l) := Fintype.ofEquiv _ f
  have hw := @final _ _ (lowerOne hl) (by simp [(goodRed hl).eq,e]) (inferInstanceAs (Fintype (wi l)))
  have hv := norm l hl e
  rw [← evalW hl, hw] at hv
  rw [evalEq,collapse hr hn _ _ zb,endEq hr hn _ za]
  exact hv

end
end RankProof

open OMA.S_mo_32833 RankProof

theorem OMA.solution : type_of% @OMA.S_mo_32833.main := by
  intro n k hn c
  constructor
  · intro test P _ _ _ _ r hr
    refine forward (B := ULift ℕ) (n := n) ?_ (by omega) hr
    intro l hl e
    exact test _ _ _ (uc _) _ _ (lowerOne hl) (by simp [(goodRed hl).eq,e])
  · intro h B W _ M C x y xy e
    exact reverseImp C (fun _ L r => relationValue c n L r = 0) h xy e
