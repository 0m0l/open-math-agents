import OMAStatements.S_mo_308750
import Mathlib

-- Problem: mo-308750
-- Upstream: https://mathoverflow.net/questions/308750
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_308750
open OMA.S_mo_308750
variable (F : OrdField)

instance : Zero F.carrier := ⟨F.zero⟩
instance : One F.carrier := ⟨F.one⟩
instance : Add F.carrier := ⟨F.add⟩
instance : Mul F.carrier := ⟨F.mul⟩
instance : Neg F.carrier := ⟨F.neg⟩

instance : AddCommGroup F.carrier where
  add_assoc := F.add_assoc
  add_comm := F.add_comm
  zero_add := F.zero_add
  add_zero a := (F.add_comm _ _).trans (F.zero_add a)
  neg_add_cancel a := (F.add_comm _ _).trans (F.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma mz (a : F.carrier) : F.mul a F.zero = 0 := by
  apply add_left_cancel (a := F.mul a F.zero)
  rw [add_zero]
  exact ((F.left_distrib a F.zero F.zero).symm.trans (congrArg (F.mul a) (F.zero_add _)))

instance : CommRing F.carrier where
  mul_assoc := F.mul_assoc
  mul_comm := F.mul_comm
  one_mul := F.one_mul
  mul_one a := (F.mul_comm _ _).trans (F.one_mul a)
  left_distrib := F.left_distrib
  right_distrib a b c := by
    change F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  mul_zero := mz F
  zero_mul a := (F.mul_comm _ _).trans (mz F a)

noncomputable instance : LinearOrder F.carrier where
  le := F.le
  le_refl := F.le_refl
  le_trans := F.le_trans
  le_antisymm := F.le_antisymm
  le_total := F.le_total
  toDecidableLE := Classical.decRel _

instance : IsOrderedAddMonoid F.carrier where
  add_le_add_left a b h c := by rw [add_comm a, add_comm b]; exact F.add_le_add_left a b c h

instance : Nontrivial F.carrier := ⟨⟨_, _, F.zero_ne_one⟩⟩
instance : NoZeroDivisors F.carrier where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a = 0
    · exact .inl ha
    right
    have e : F.inv a * a = 1 := (mul_comm _ _).trans (F.mul_inv_cancel _ ha)
    rw [← one_mul b, ← e, mul_assoc, h, mul_zero]

instance : ZeroLEOneClass F.carrier where
  zero_le_one := by
    rcases le_total (0 : F.carrier) 1 with h|h
    · exact h
    have e := neg_nonneg.mpr h
    have m : (0 : F.carrier) ≤ -1 * -1 := F.mul_nonneg _ _ e e
    simpa using m

instance : IsStrictOrderedRing F.carrier :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb =>
    lt_of_le_of_ne (F.mul_nonneg a b ha.le hb.le) (mul_ne_zero ha.ne' hb.ne').symm

lemma z : F.zero = 0 := rfl
lemma o : F.one = 1 := rfl
lemma a (x y : F.carrier) : F.add x y = x + y := rfl
lemma m (x y : F.carrier) : F.mul x y = x * y := rfl
lemma s (x y : F.carrier) : F.sub x y = x - y := rfl
lemma l (x y : F.carrier) : F.le x y ↔ x ≤ y := Iff.rfl
lemma ltF (x y : F.carrier) : F.lt x y ↔ x < y := by change (x ≤ y ∧ x ≠ y) ↔ x < y; exact lt_iff_le_and_ne.symm
lemma n (i : ℕ) : F.ofNat i = (i : F.carrier) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [OrdField.ofNat, ih, a, o, Nat.cast_succ]

lemma bound {t x y c : F.carrier} (ht : 0 ≤ t) (hu : t ≤ 1) (hx : x ≤ c) (hy : y ≤ c) :
    (1-t)*x + t*y ≤ c := by
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu), mul_le_mul_of_nonneg_left hy ht]

lemma square (p : Pt F) : HoleSquare F p ↔
    (0 ≤ p.x ∧ p.x ≤ 4 ∧ 0 ≤ p.y ∧ p.y ≤ 4) ∧
    ¬ (1 < p.x ∧ p.x < 3 ∧ 1 < p.y ∧ p.y < 3) := by
  simp [HoleSquare, PolyWithHoles, HoleSquareOuter, HoleSquareHole, l, ltF, z, o, n]

lemma strip (p q : Pt F)
    (hp : 0 ≤ p.x ∧ p.x ≤ 4 ∧ 0 ≤ p.y ∧ p.y ≤ 4)
    (hq : 0 ≤ q.x ∧ q.x ≤ 4 ∧ 0 ≤ q.y ∧ q.y ≤ 4)
    (h : (p.x ≤ 1 ∧ q.x ≤ 1) ∨ (3 ≤ p.x ∧ 3 ≤ q.x) ∨
         (p.y ≤ 1 ∧ q.y ≤ 1) ∨ (3 ≤ p.y ∧ 3 ≤ q.y)) :
    Sees F (HoleSquare F) p q := by
  intro t ht hu
  change 0 ≤ t at ht
  change t ≤ 1 at hu
  have low {x y c : F.carrier} (hx : c ≤ x) (hy : c ≤ y) : c ≤ (1-t)*x + t*y := by
    linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu), mul_le_mul_of_nonneg_left hy ht]
  rw [square]
  simp only [lerp, a, m, s, o]
  refine ⟨⟨low hp.1 hq.1, bound F ht hu hp.2.1 hq.2.1, low hp.2.2.1 hq.2.2.1,
    bound F ht hu hp.2.2.2 hq.2.2.2⟩, ?_⟩
  rintro ⟨u,v,w,r⟩
  rcases h with h|h|h|h
  · exact u.not_ge (bound F ht hu h.1 h.2)
  · exact v.not_ge (low h.1 h.2)
  · exact w.not_ge (bound F ht hu h.1 h.2)
  · exact r.not_ge (low h.1 h.2)

lemma bad : ¬ IsGuardedBy F (HoleSquare F) (badGuards F) := by
  intro h
  obtain ⟨g,hg,hs⟩ := h ⟨2,1⟩ (by rw [square]; norm_num)
  let t := F.inv 3 * 2
  have e : (3 : F.carrier) * t = 2 := by
    have r : (3 : F.carrier) * F.inv 3 = 1 := F.mul_inv_cancel _ (by change (3 : F.carrier) ≠ 0; norm_num)
    unfold t
    rw [← mul_assoc, r, one_mul]
  have v := (square F _).mp (hs t (by change 0 ≤ t; linarith) (by change t ≤ 1; linarith))
  simp only [badGuards, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl|rfl <;> apply v.2 <;>
    simp only [lerp, a, m, s, o, z, n] <;> norm_num <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [e]

lemma faces (L : ℕ) : 2 * arrMaxFaces L = L*L + L + 2 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold arrMaxFaces at *
    rw [show (L+1)*(L+1+1) = L*(L+1)+2*(L+1) by ring]
    rw [show (L+1)*(L+1) = L*L+2*L+1 by ring]
    omega

end OMA.Aux_mo_308750

open OMA.S_mo_308750 OMA.Aux_mo_308750

theorem OMA.solution : type_of% @OMA.S_mo_308750.main := by
  intro F
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, bad F⟩
  · intro P p q
    have rev (x y : Pt F) (h : Sees F P x y) : Sees F P y x := by
      intro t ht hu
      change 0 ≤ t at ht
      change t ≤ 1 at hu
      have e : lerp F y x t = lerp F x y (1-t) := by
        simp only [lerp, a, m, s, o, Pt.mk.injEq]
        constructor <;> ring
      rw [e]
      exact h _ (sub_nonneg.mpr hu) (sub_le_self _ ht)
    exact ⟨rev p q, rev q p⟩
  · intro P g q h t ht hu u hu' hv
    change 0 ≤ t at ht
    change t ≤ 1 at hu
    change 0 ≤ u at hu'
    change u ≤ 1 at hv
    have e : lerp F g (lerp F g q t) u = lerp F g q (u*t) := by
      simp only [lerp, a, m, s, o, Pt.mk.injEq]
      constructor <;> ring
    rw [e]
    exact h _ (mul_nonneg hu' ht) (mul_le_one₀ hv ht hu)
  · intro H
    have cv : IsConvex F (ConvexPoly F H) := by
      intro p q hp hq t ht hu b hb
      have ep := hp b hb
      have eq := hq b hb
      simp only [HalfPlane.mem, lerp, l, a, m, s, o] at ep eq ⊢
      linarith only [bound F (t := t) ht hu ep eq]
    exact ⟨cv, fun g hg q hq => ⟨g, by simp, cv _ _ hg hq⟩⟩
  · intro outer holes cv p q
    constructor
    · intro h
      have hp := (h 0 (le_refl (0 : F.carrier)) (zero_le_one (α := F.carrier))).1
      have hq := (h 1 (zero_le_one (α := F.carrier)) (le_refl (1 : F.carrier))).1
      simp [lerp, a, m, s, o] at hp hq
      exact ⟨hp,hq,fun H hH t ht hu => (h t ht hu).2 H hH⟩
    · rintro ⟨hp,hq,h⟩ t ht hu
      exact ⟨cv p q hp hq t ht hu, fun H hH => h H hH t ht hu⟩
  · intro P G cells oracle cov uni faithful
    simp only [checkGuarding, List.all_eq_true, List.any_eq_true]
    constructor
    · intro h q hq
      obtain ⟨c,hc,hm⟩ := cov.2 q hq
      obtain ⟨g,hg,he⟩ := h c hc
      exact ⟨g,hg,uni c hc g hg ((faithful g hg c hc).mp he) q hm⟩
    · intro h c hc
      obtain ⟨g,hg,he⟩ := h _ (cov.1 c hc)
      exact ⟨g,hg,(faithful g hg c hc).mpr he⟩
  · intro L
    have e := faces (L+1)
    rw [show (L+1)*(L+1) = L*L+2*L+1 by ring] at e
    have := faces L
    omega
  · intro k n
    refine ⟨faces _, ?_⟩
    rw [show (k+1)*(k+1)*n*n = ((k+1)*n)*((k+1)*n) by ring]
    generalize (k+1)*n = L
    have := faces L
    have : L ≤ L*L := by cases L <;> nlinarith
    omega
  · intro q hq
    obtain ⟨box,avoid⟩ := (square F q).mp hq
    simp only [goodGuards, List.mem_cons, List.not_mem_nil, or_false, z, n]
    by_cases h : q.x ≤ 1 ∨ q.y ≤ 1
    · refine ⟨_, .inl rfl, strip F _ _ (by norm_num) box ?_⟩
      rcases h with hx|hy
      · exact .inl ⟨by norm_num,hx⟩
      · exact .inr (.inr (.inl ⟨by norm_num,hy⟩))
    · refine ⟨_, .inr rfl, strip F _ _ (by norm_num) box ?_⟩
      push Not at h
      by_cases hx : 3 ≤ q.x
      · exact .inr (.inl ⟨by norm_num,hx⟩)
      · exact .inr (.inr (.inr ⟨by norm_num, le_of_not_gt fun hy =>
          avoid ⟨h.1,lt_of_not_ge hx,h.2,hy⟩⟩))
  · intro v hv
    have facts : (0 ≤ v.x ∧ v.x ≤ 4 ∧ 0 ≤ v.y ∧ v.y ≤ 4) ∧ (v.x ≤ 1 ∨ 3 ≤ v.x) := by
      simp only [HoleSquareVertices, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [z,o,n]
    simp only [badGuards, List.mem_cons, List.not_mem_nil, or_false, z, n]
    rcases facts with ⟨box,h|h⟩
    · exact ⟨_, .inl rfl, strip F _ _ (by norm_num) box (.inl ⟨by norm_num,h⟩)⟩
    · exact ⟨_, .inr rfl, strip F _ _ (by norm_num) box (.inr (.inl ⟨by norm_num,h⟩))⟩
