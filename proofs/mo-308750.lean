import OMAStatements.S_mo_308750
import Mathlib

namespace OMA.W3015.AG

open OMA.S_mo_308750

variable (F : OrdField)

noncomputable instance iField : Field F.carrier :=
  letI : Add F.carrier := ⟨F.add⟩
  letI : Mul F.carrier := ⟨F.mul⟩
  letI : Neg F.carrier := ⟨F.neg⟩
  letI : Zero F.carrier := ⟨F.zero⟩
  letI : One F.carrier := ⟨F.one⟩
  letI : CommRing F.carrier :=
    CommRing.ofMinimalAxioms F.add_assoc F.zero_add
      (fun a => by
        show F.add (F.neg a) a = F.zero
        rw [F.add_comm]
        exact F.add_neg a)
      F.mul_assoc F.mul_comm F.one_mul F.left_distrib
  IsField.toField (R := F.carrier)
    { exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
      mul_comm := F.mul_comm
      mul_inv_cancel := fun {a} ha => ⟨F.inv a, F.mul_inv_cancel a ha⟩ }

noncomputable instance iLO : LinearOrder F.carrier where
  le := F.le
  le_refl := F.le_refl
  le_trans := F.le_trans
  le_antisymm := F.le_antisymm
  le_total := F.le_total
  toDecidableLE := Classical.decRel _

instance iOAM : IsOrderedAddMonoid F.carrier where
  add_le_add_left a b h c := by
    rw [add_comm a c, add_comm b c]
    exact F.add_le_add_left a b c h

theorem zero_le_one' : (0 : F.carrier) ≤ 1 := by
  rcases le_total (0 : F.carrier) 1 with h | h
  · exact h
  · have h1 : (0 : F.carrier) ≤ -1 := by
      have := add_le_add_right h (-1 : F.carrier)
      simpa using this
    have := F.mul_nonneg (-1 : F.carrier) (-1) h1 h1
    change (0 : F.carrier) ≤ (-1) * (-1) at this
    simpa using this

instance iZLO : ZeroLEOneClass F.carrier := ⟨zero_le_one' F⟩

instance iOR : IsOrderedRing F.carrier := IsOrderedRing.of_mul_nonneg F.mul_nonneg

instance iSOR : IsStrictOrderedRing F.carrier := IsOrderedRing.toIsStrictOrderedRing _

variable {F}

@[simp] theorem add_eq (a b : F.carrier) : F.add a b = a + b := rfl
@[simp] theorem mul_eq (a b : F.carrier) : F.mul a b = a * b := rfl
@[simp] theorem neg_eq (a : F.carrier) : F.neg a = -a := rfl
@[simp] theorem zero_eq : F.zero = 0 := rfl
@[simp] theorem one_eq : F.one = 1 := rfl
@[simp] theorem sub_eq (a b : F.carrier) : F.sub a b = a - b := (sub_eq_add_neg a b).symm
@[simp] theorem le_eq (a b : F.carrier) : F.le a b ↔ a ≤ b := Iff.rfl
@[simp] theorem lt_eq (a b : F.carrier) : F.lt a b ↔ a < b := by
  show a ≤ b ∧ a ≠ b ↔ a < b
  exact lt_iff_le_and_ne.symm
@[simp] theorem ofNat_eq (n : ℕ) : F.ofNat n = (n : F.carrier) := by
  induction n with
  | zero => simp [OrdField.ofNat]
  | succ n ih => simp [OrdField.ofNat, ih]

theorem pt_ext {p q : Pt F} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  cases hx
  cases hy
  rfl

@[simp] theorem lerp_x (p q : Pt F) (t : F.carrier) :
    (lerp F p q t).x = (1 - t) * p.x + t * q.x := by
  simp [lerp]
@[simp] theorem lerp_y (p q : Pt F) (t : F.carrier) :
    (lerp F p q t).y = (1 - t) * p.y + t * q.y := by
  simp [lerp]

theorem lerp_symm (p q : Pt F) (t : F.carrier) : lerp F q p t = lerp F p q (1 - t) := by
  apply pt_ext <;> simp <;> ring

theorem lerp_zero (p q : Pt F) : lerp F p q 0 = p := by
  apply pt_ext <;> simp

theorem lerp_one (p q : Pt F) : lerp F p q 1 = q := by
  apply pt_ext <;> simp

theorem lerp_lerp (g q : Pt F) (s t : F.carrier) :
    lerp F g (lerp F g q t) s = lerp F g q (s * t) := by
  apply pt_ext <;> simp <;> ring

theorem sees_iff (P : Pt F → Prop) (p q : Pt F) :
    Sees F P p q ↔ ∀ t : F.carrier, 0 ≤ t → t ≤ 1 → P (lerp F p q t) := Iff.rfl

theorem sees_symm (P : Pt F → Prop) (p q : Pt F) : Sees F P p q → Sees F P q p := by
  rw [sees_iff, sees_iff]
  intro h t h0 h1
  rw [lerp_symm]
  exact h (1 - t) (by linarith) (by linarith)

theorem halfplane_convex (h : HalfPlane F) (p q : Pt F) (hp : h.mem F p) (hq : h.mem F q)
    (t : F.carrier) (h0 : 0 ≤ t) (h1 : t ≤ 1) : h.mem F (lerp F p q t) := by
  simp only [HalfPlane.mem, add_eq, mul_eq, le_eq, lerp_x, lerp_y] at hp hq ⊢
  have e : h.a * ((1 - t) * p.x + t * q.x) + h.b * ((1 - t) * p.y + t * q.y) =
      (1 - t) * (h.a * p.x + h.b * p.y) + t * (h.a * q.x + h.b * q.y) := by ring
  rw [e]
  have h2 : (1 - t) * (h.a * p.x + h.b * p.y) ≤ (1 - t) * h.c :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  have h3 : t * (h.a * q.x + h.b * q.y) ≤ t * h.c := mul_le_mul_of_nonneg_left hq h0
  linarith

theorem convexPoly_convex (H : List (HalfPlane F)) : IsConvex F (ConvexPoly F H) := by
  intro p q hp hq t h0 h1 h hh
  exact halfplane_convex h p q (hp h hh) (hq h hh) t h0 h1

theorem hs_iff (q : Pt F) : HoleSquare F q ↔
    ((0 ≤ q.x ∧ q.x ≤ 4 ∧ 0 ≤ q.y ∧ q.y ≤ 4) ∧ ¬ (1 < q.x ∧ q.x < 3 ∧ 1 < q.y ∧ q.y < 3)) := by
  simp only [HoleSquare, PolyWithHoles, HoleSquareOuter, HoleSquareHole, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq, le_eq, lt_eq, zero_eq, one_eq, ofNat_eq]
  norm_num

theorem guard00 (q : Pt F) (hq : HoleSquare F q) (h : q.x ≤ 1 ∨ q.y ≤ 1) :
    Sees F (HoleSquare F) ⟨F.zero, F.zero⟩ q := by
  rw [hs_iff] at hq
  obtain ⟨⟨hx0, hx4, hy0, hy4⟩, _⟩ := hq
  rw [sees_iff]
  intro t h0 h1
  rw [hs_iff]
  simp only [lerp_x, lerp_y, zero_eq, mul_zero, zero_add]
  have ax : t * q.x ≤ q.x := mul_le_of_le_one_left hx0 h1
  have ay : t * q.y ≤ q.y := mul_le_of_le_one_left hy0 h1
  have bx : 0 ≤ t * q.x := mul_nonneg h0 hx0
  have by' : 0 ≤ t * q.y := mul_nonneg h0 hy0
  refine ⟨⟨bx, by linarith, by' , by linarith⟩, ?_⟩
  rintro ⟨c1, c2, c3, c4⟩
  rcases h with h | h <;> linarith

theorem guard44 (q : Pt F) (hq : HoleSquare F q) (h : 3 ≤ q.x ∨ 3 ≤ q.y) :
    Sees F (HoleSquare F) ⟨F.ofNat 4, F.ofNat 4⟩ q := by
  rw [hs_iff] at hq
  obtain ⟨⟨hx0, hx4, hy0, hy4⟩, _⟩ := hq
  rw [sees_iff]
  intro t h0 h1
  rw [hs_iff]
  simp only [lerp_x, lerp_y, ofNat_eq]
  push_cast
  have e1 : 0 ≤ 1 - t := by linarith
  have ax : t * q.x ≤ t * 4 := mul_le_mul_of_nonneg_left hx4 h0
  have ay : t * q.y ≤ t * 4 := mul_le_mul_of_nonneg_left hy4 h0
  have bx : 0 ≤ t * q.x := mul_nonneg h0 hx0
  have by' : 0 ≤ t * q.y := mul_nonneg h0 hy0
  refine ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
  rintro ⟨c1, c2, c3, c4⟩
  rcases h with h | h
  · have : t * 3 ≤ t * q.x := mul_le_mul_of_nonneg_left h h0
    nlinarith
  · have : t * 3 ≤ t * q.y := mul_le_mul_of_nonneg_left h h0
    nlinarith

/-- Visibility along a segment whose points have first coordinate at most one,
or at least three, or whose second coordinate stays outside `(1, 3)`. -/
theorem sees_of (p q : Pt F)
    (hout : ∀ t : F.carrier, 0 ≤ t → t ≤ 1 →
      (0 ≤ (1 - t) * p.x + t * q.x ∧ (1 - t) * p.x + t * q.x ≤ 4 ∧
        0 ≤ (1 - t) * p.y + t * q.y ∧ (1 - t) * p.y + t * q.y ≤ 4))
    (hhole : ∀ t : F.carrier, 0 ≤ t → t ≤ 1 →
      ((1 - t) * p.x + t * q.x ≤ 1 ∨ 3 ≤ (1 - t) * p.x + t * q.x)) :
    Sees F (HoleSquare F) p q := by
  rw [sees_iff]
  intro t h0 h1
  rw [hs_iff]
  simp only [lerp_x, lerp_y]
  refine ⟨hout t h0 h1, ?_⟩
  rintro ⟨c1, c2, c3, c4⟩
  rcases hhole t h0 h1 with h | h <;> linarith

theorem arr_succ (L : ℕ) : arrMaxFaces (L + 1) = arrMaxFaces L + (L + 1) := by
  unfold arrMaxFaces
  have e : (L + 1) * (L + 1 + 1) = L * (L + 1) + (L + 1) * 2 := by ring
  rw [e, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
  ring

theorem arr_two (N : ℕ) : 2 * arrMaxFaces N = N * N + N + 2 := by
  unfold arrMaxFaces
  have h2 : 2 ∣ N * (N + 1) := (Nat.even_mul_succ_self N).two_dvd
  rw [mul_add, Nat.mul_div_cancel' h2]
  ring

theorem arr_le (N : ℕ) : arrMaxFaces N ≤ N * N + 1 := by
  have := arr_two N
  rcases N with _ | m
  · simp [arrMaxFaces]
  · nlinarith

end OMA.W3015.AG

open OMA.S_mo_308750 OMA.W3015.AG in
theorem OMA.solution : type_of% @OMA.S_mo_308750.main := by
  intro F
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨arr_succ, fun k n => ⟨arr_two _, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro P p q
    exact ⟨sees_symm P p q, sees_symm P q p⟩
  · intro P g q hv t h0 h1
    change Sees F P g (lerp F g q t)
    rw [sees_iff]
    intro s hs0 hs1
    rw [lerp_lerp]
    exact hv (s * t) (mul_nonneg hs0 h0) (mul_le_one₀ hs1 h0 h1)
  · intro H
    refine ⟨convexPoly_convex H, ?_⟩
    intro g hg q hq
    refine ⟨g, List.mem_singleton_self g, ?_⟩
    intro t h0 h1
    exact convexPoly_convex H g q hg hq t h0 h1
  · intro outer holes hc p q
    constructor
    · intro h
      have h0 := h 0 (le_refl (0 : F.carrier)) (zero_le_one' F)
      have h1 := h 1 (zero_le_one' F) (le_refl (1 : F.carrier))
      rw [lerp_zero] at h0
      rw [lerp_one] at h1
      exact ⟨h0.1, h1.1, fun H hH t ht0 ht1 => (h t ht0 ht1).2 H hH⟩
    · rintro ⟨hp, hq, hH⟩ t h0 h1
      exact ⟨hc p q hp hq t h0 h1, fun H hm => hH H hm t h0 h1⟩
  · intro P G cells vo hcov hvu hor
    unfold checkGuarding
    rw [List.all_eq_true]
    constructor
    · intro h q hq
      obtain ⟨c, hc, hcq⟩ := hcov.2 q hq
      have := h c hc
      rw [List.any_eq_true] at this
      obtain ⟨g, hg, hv⟩ := this
      exact ⟨g, hg, hvu c hc g hg ((hor g hg c hc).1 hv) q hcq⟩
    · intro h c hc
      obtain ⟨g, hg, hs⟩ := h c.witness (hcov.1 c hc)
      rw [List.any_eq_true]
      exact ⟨g, hg, (hor g hg c hc).2 hs⟩
  · have := arr_le ((k + 1) * n)
    have e : (k + 1) * n * ((k + 1) * n) = (k + 1) * (k + 1) * n * n := by ring
    omega
  · intro q hq
    have hq' := (hs_iff q).1 hq
    by_cases h : q.x ≤ 1 ∨ q.y ≤ 1
    · exact ⟨_, by simp [goodGuards], guard00 q hq h⟩
    · simp only [not_or, not_le] at h
      have h3 : 3 ≤ q.x ∨ 3 ≤ q.y := by
        by_contra hc
        simp only [not_or, not_le] at hc
        exact hq'.2 ⟨h.1, hc.1, h.2, hc.2⟩
      exact ⟨_, by simp [goodGuards], guard44 q hq h3⟩
  · intro v hv
    simp only [HoleSquareVertices, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine ⟨⟨F.zero, F.ofNat 2⟩, by simp [badGuards], ?_⟩
         apply sees_of <;> intro t h0 h1 <;> dsimp only <;>
           simp only [zero_eq, one_eq, ofNat_eq, Nat.cast_ofNat] <;>
           first
            | (refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith)
            | (left; nlinarith)
            | (right; nlinarith))
      | (refine ⟨⟨F.ofNat 4, F.ofNat 2⟩, by simp [badGuards], ?_⟩
         apply sees_of <;> intro t h0 h1 <;> dsimp only <;>
           simp only [zero_eq, one_eq, ofNat_eq, Nat.cast_ofNat] <;>
           first
            | (refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith)
            | (left; nlinarith)
            | (right; nlinarith))
  · intro h
    have hq : HoleSquare F ⟨2, 1 / 2⟩ := by
      rw [hs_iff]
      dsimp only
      refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
      rintro ⟨-, -, c, -⟩
      norm_num at c
    obtain ⟨g, hg, hs⟩ := h _ hq
    simp only [badGuards, List.mem_cons, List.not_mem_nil, or_false] at hg
    have h35 := hs (3 / 5) (by norm_num) (by norm_num)
    rw [hs_iff] at h35
    apply h35.2
    rcases hg with rfl | rfl <;>
      simp only [lerp_x, lerp_y, zero_eq, ofNat_eq, Nat.cast_ofNat] <;> norm_num
