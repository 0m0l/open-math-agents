import OMAStatements.S_mo_223365

/-
Crux (the side-pairing word kernel):
  ∀ w : List (Option Reflector), geomWord w base = base →
    ∀ x : OMA.S_mo_223365.SurfaceGroup × Fin 4, readWord w x = x.

The geometric letters are the eight wall reflections of one half of Maskit's
polyhedron and a symmetry exchanging its vertical walls. The four states
record the two halves with or without that symmetry. The margin invariant
identifies the walls crossed by the first letter of any reduced expression.

Source: Maskit, On a class of Kleinian groups, Theorem 4.
https://www.acadsci.fi/mathematica/1969/no442pp01-08.pdf#page=5
-/

namespace OMA.Mo223365

-- The coordinates are the two diagonal entries and the real and imaginary
-- parts of the upper-right entry, ordered as (A, X, Y, D).
abbrev Pt := Fin 4 → ℤ
abbrev Reflector := Fin 8

def coord (a x y d : ℤ) (j : Fin 4) : ℤ :=
  match j.val with
  | 0 => a
  | 1 => x
  | 2 => y
  | _ => d

def cx (i : Reflector) : ℤ :=
  match i.val with
  | 2 | 5 => -1
  | 3 | 6 => 1
  | _ => 0

def cy (i : Reflector) : ℤ :=
  match i.val with
  | 4 => 1
  | 5 | 6 => 4
  | 7 => 3
  | _ => 0

def sphereMargin (h k : ℤ) (p : Pt) : ℤ :=
  p 0 - 2*h*p 1 - 2*k*p 2 + (h^2+k^2-1)*p 3

def margin (i : Reflector) (p : Pt) : ℤ :=
  if i = 0 then p 1 + p 3 else if i = 1 then p 3 - p 1 else sphereMargin (cx i) (cy i) p

def direction (i : Reflector) : Pt :=
  if i = 0 then coord 4 (-2) 0 0 else if i = 1 then coord 4 2 0 0
  else coord ((cx i)^2+(cy i)^2-1) (cx i) (cy i) 1

def reflect (i : Reflector) (p : Pt) : Pt := fun k => p k + margin i p * direction i k

def commute (i j : Reflector) : Prop := margin j (direction i) = 0

instance (i j : Reflector) : Decidable (commute i j) := inferInstanceAs (Decidable (_ = (0 : ℤ)))

def mirror (p : Pt) : Pt := coord (p 0) (-p 1) (p 2) (p 3)
def flip (i : Reflector) : Reflector :=
  match i.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 5 => 6
  | 6 => 5
  | _ => i
def base : Pt := coord 5 1 0 2

def detPt (p : Pt) : ℤ := p 0*p 3-p 1^2-p 2^2
def interior (p : Pt) : Prop := 0 < p 3 ∧ 0 < detPt p

theorem margin_reflect (i j : Reflector) (p : Pt) :
    margin j (reflect i p) = margin j p + margin i p * margin j (direction i) := by
  change margin j (fun k => p k + margin i p * direction i k) = _
  generalize margin i p = m
  by_cases h : j = 0
  · simp only [margin, h, if_true]
    ring
  · simp only [margin, h, if_false]
    split_ifs <;> (try simp only [sphereMargin]) <;> ring

theorem margin_direction : ∀ i : Reflector, margin i (direction i) = -2 := by decide

theorem commute_symm : ∀ i j : Reflector, commute i j ↔ commute j i := by decide

theorem mirror_invol (p : Pt) : mirror (mirror p) = p := by
  funext k
  fin_cases k <;> simp [mirror, coord]

theorem margin_flip (i : Reflector) (p : Pt) : margin (flip i) (mirror p) = margin i p := by
  fin_cases i <;> norm_num [margin, mirror, flip, cx, cy, sphereMargin, coord, Fin.ext_iff] <;> ring

theorem direction_flip : ∀ (i : Reflector) (k : Fin 4),
    mirror (direction i) k = direction (flip i) k := by decide

theorem mirror_reflect (i : Reflector) (p : Pt) :
    mirror (reflect i p) = reflect (flip i) (mirror p) := by
  funext k
  have h := direction_flip i k
  rw [reflect, margin_flip]
  rw [← h]
  fin_cases k <;> simp [mirror, coord, reflect] <;> ring

theorem reflect_invol (i : Reflector) (p : Pt) : reflect i (reflect i p) = p := by
  funext k
  change (reflect i p) k + margin i (reflect i p) * direction i k = p k
  rw [margin_reflect, margin_direction]
  unfold reflect
  ring

theorem reflect_comm (i j : Reflector) (h : commute i j) (p : Pt) :
    reflect i (reflect j p) = reflect j (reflect i p) := by
  have h' := (commute_symm i j).mp h
  change margin j (direction i) = 0 at h
  change margin i (direction j) = 0 at h'
  funext k
  change reflect j p k + margin i (reflect j p) * direction i k =
    reflect i p k + margin j (reflect i p) * direction j k
  rw [margin_reflect, margin_reflect, h, h']
  unfold reflect
  ring

theorem det_reflect (i : Reflector) (p : Pt) : detPt (reflect i p) = detPt p := by
  fin_cases i <;> norm_num [detPt, reflect, margin, direction, sphereMargin, cx, cy, coord] <;> ring

theorem interior_reflect (i : Reflector) (p : Pt) (hp : interior p) : interior (reflect i p) := by
  refine ⟨?_, (det_reflect i p).symm ▸ hp.2⟩
  by_cases hi : i = 0
  · simpa [hi, reflect, direction, coord] using hp.1
  by_cases hi' : i = 1
  · simpa [hi', reflect, direction, coord] using hp.1
  have he : reflect i p 3 * p 3 =
      detPt p + (p 1 - cx i * p 3)^2 + (p 2 - cy i * p 3)^2 := by
    simp [reflect, direction, margin, hi, hi', sphereMargin, detPt, coord]
    ring
  exact pos_of_mul_pos_left (by rw [he]; have ht := hp.2; positivity) (le_of_lt hp.1)

theorem interior_mirror (p : Pt) (hp : interior p) : interior (mirror p) := by
  simpa [interior, detPt, mirror, coord, neg_sq] using hp

theorem sphere_bound (p : Pt) (hp : interior p) (h k : ℤ)
    (hm : sphereMargin h k p ≤ 0) :
    (p 1-h*p 3)^2 + (p 2-k*p 3)^2 < p 3^2 := by
  have e : sphereMargin h k p * p 3 =
      detPt p + (p 1-h*p 3)^2 + (p 2-k*p 3)^2 - p 3^2 := by
    unfold sphereMargin detPt
    ring
  have hh := mul_nonpos_of_nonpos_of_nonneg hm hp.1.le
  rw [e] at hh
  linarith [hp.2]

theorem sphere_vertical_distance :
    ∀ i j : Reflector, (i = 0 ∨ i = 1) → j ≠ 0 → j ≠ 1 → ¬ commute i j →
      (if i = 0 then 0 ≤ cx j else cx j ≤ 0) := by decide

theorem sphere_sphere_distance :
    ∀ i j : Reflector, i ≠ j → i ≠ 0 → i ≠ 1 → j ≠ 0 → j ≠ 1 → ¬ commute i j →
      4 ≤ (cx i-cx j)^2 + (cy i-cy j)^2 := by decide

theorem sphere_vertical_disjoint (i j : Reflector) (p : Pt) (hp : interior p)
    (hi : i = 0 ∨ i = 1) (hj : j ≠ 0) (hj' : j ≠ 1) (hc : ¬ commute i j)
    (hmi : margin i p ≤ 0) (hmj : margin j p ≤ 0) : False := by
  have hs := sphere_bound p hp (cx j) (cy j) (by simpa [margin, hj, hj'] using hmj)
  have hd := sphere_vertical_distance i j hi hj hj' hc
  have hxy : (p 1-cx j*p 3)^2 < p 3^2 := by nlinarith [sq_nonneg (p 2-cy j*p 3)]
  rcases hi with rfl | rfl
  · norm_num [margin] at hmi hd
    have hx : p 1-cx j*p 3 ≤ -(p 3) := by
      linarith [mul_nonneg hd hp.1.le]
    nlinarith [mul_nonneg (show 0 ≤ -(p 3)-(p 1-cx j*p 3) by linarith)
      (show 0 ≤ p 3-(p 1-cx j*p 3) by linarith [hp.1])]
  · norm_num [margin] at hmi hd
    have hx : p 3 ≤ p 1-cx j*p 3 := by
      linarith [mul_nonpos_of_nonpos_of_nonneg hd hp.1.le]
    nlinarith [mul_nonneg (show 0 ≤ (p 1-cx j*p 3)-p 3 by linarith)
      (show 0 ≤ p 3+(p 1-cx j*p 3) by linarith [hp.1])]

theorem margins_disjoint (i j : Reflector) (p : Pt) (hp : interior p)
    (hne : i ≠ j) (hc : ¬ commute i j) (hi : margin i p ≤ 0) (hj : margin j p ≤ 0) : False := by
  by_cases hv : i = 0 ∨ i = 1
  · by_cases hw : j = 0 ∨ j = 1
    · rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all [margin] <;> linarith [hp.1]
    · exact sphere_vertical_disjoint i j p hp hv (fun h => hw (.inl h))
        (fun h => hw (.inr h)) hc hi hj
  · have hi0 : i ≠ 0 := fun h => hv (.inl h)
    have hi1 : i ≠ 1 := fun h => hv (.inr h)
    by_cases hw : j = 0 ∨ j = 1
    · exact sphere_vertical_disjoint j i p hp hw hi0 hi1
        (fun h => hc ((commute_symm j i).mp h)) hj hi
    have hj0 : j ≠ 0 := fun h => hw (.inl h)
    have hj1 : j ≠ 1 := fun h => hw (.inr h)
    have hsi := sphere_bound p hp (cx i) (cy i) (by simpa [margin, hi0, hi1] using hi)
    have hsj := sphere_bound p hp (cx j) (cy j) (by simpa [margin, hj0, hj1] using hj)
    have hd := sphere_sphere_distance i j hne hi0 hi1 hj0 hj1 hc
    have hdd := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (p 3))
    have ex : 0 ≤ (2*p 1-(cx i+cx j)*p 3)^2 + (2*p 2-(cy i+cy j)*p 3)^2 := by positivity
    nlinarith only [hsi, hsj, hdd, ex]


-- A letter can move to the front precisely when it occurs before any
-- distinct letter that does not commute with it.
def front (i : Reflector) : List Reflector → Prop
  | [] => False
  | j :: w => i = j ∨ (commute i j ∧ front i w)

def reduced : List Reflector → Prop
  | [] => True
  | i :: w => ¬ front i w ∧ reduced w

def wordEval {α M : Type*} [Monoid M] (f : α → M) : List α → M
  | [] => 1
  | i :: w => f i * wordEval f w

theorem wordEval_append {α M : Type*} [Monoid M] (f : α → M) (v w : List α) :
    wordEval f (v ++ w) = wordEval f v * wordEval f w := by
  induction v with
  | nil => simp [wordEval]
  | cons i v ih => simp [wordEval, ih, mul_assoc]

theorem extract_front {M : Type*} [Monoid M] (f : Reflector → M)
    (hcomm : ∀ i j, commute i j → f i * f j = f j * f i)
    (i : Reflector) (w : List Reflector) (hw : front i w) :
    ∃ v, v.length + 1 = w.length ∧ wordEval f w = f i * wordEval f v := by
  induction w with
  | nil => exact False.elim hw
  | cons j w ih =>
    rcases hw with he | ⟨hc, hf⟩
    · subst j
      exact ⟨w, rfl, rfl⟩
    · obtain ⟨v, hv, he⟩ := ih hf
      refine ⟨j :: v, by simpa using congrArg Nat.succ hv, ?_⟩
      simp only [wordEval, he, ← mul_assoc, hcomm i j hc]

theorem exists_reduced {M : Type*} [Monoid M] (f : Reflector → M)
    (hcomm : ∀ i j, commute i j → f i * f j = f j * f i)
    (hsq : ∀ i, f i * f i = 1) (w : List Reflector) :
    ∃ v, reduced v ∧ v.length ≤ w.length ∧ wordEval f v = wordEval f w := by
  classical
  induction hwlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    subst n
    cases w with
    | nil => exact ⟨[], trivial, le_rfl, rfl⟩
    | cons i w =>
      have hn : w.length < (i :: w).length := by simp
      obtain ⟨v, hv, hvl, he⟩ := ih w.length hn w rfl
      by_cases hf : front i v
      · obtain ⟨z, hz, hze⟩ := extract_front f hcomm i v hf
        have hzn : z.length < (i :: w).length := by omega
        obtain ⟨q, hq, hql, hqe⟩ := ih z.length hzn z rfl
        refine ⟨q, hq, by simp only [List.length_cons]; omega, ?_⟩
        rw [hqe, wordEval, ← he, hze, ← mul_assoc, hsq, one_mul]
      · exact ⟨i :: v, ⟨hf, hv⟩, Nat.succ_le_succ hvl, by simp [wordEval, he]⟩

abbrev Geom := Function.End Pt

-- Negative margins detect exactly the possible first letters.
theorem reduced_margins (p : Pt) (hp : interior p) (hp' : ∀ i, 0 < margin i p)
    (w : List Reflector) (hw : reduced w) :
    let q := wordEval (M := Geom) reflect w p
    interior q ∧ ∀ i, (front i w → margin i q < 0) ∧ (¬ front i w → 0 < margin i q) := by
  induction w with
  | nil => exact ⟨hp, fun i => ⟨False.elim, fun _ => hp' i⟩⟩
  | cons j w ih =>
    rcases hw with ⟨hjw, hw⟩
    let q := wordEval (M := Geom) reflect w p
    have ⟨hq, hs⟩ := ih hw
    change interior q at hq
    change ∀ i, (front i w → margin i q < 0) ∧ (¬ front i w → 0 < margin i q) at hs
    change interior (reflect j q) ∧ _
    have hq' := interior_reflect j q hq
    have hjneg : margin j (reflect j q) < 0 := by
      rw [margin_reflect, margin_direction]
      linarith [(hs j).2 hjw]
    refine ⟨hq', fun i => ?_⟩
    change (i = j ∨ (commute i j ∧ front i w) → margin i (reflect j q) < 0) ∧
      (¬ (i = j ∨ (commute i j ∧ front i w)) → 0 < margin i (reflect j q))
    by_cases hij : i = j
    · subst i
      exact ⟨fun _ => hjneg, fun h => False.elim (h (.inl rfl))⟩
    by_cases hc : commute i j
    · have ec := (commute_symm i j).mp hc
      change margin i (direction j) = 0 at ec
      rw [margin_reflect, ec, mul_zero, add_zero]
      simpa [hij, hc] using hs i
    · simp only [hij, hc, false_and, or_self, false_implies, not_false_eq_true, true_implies,
        true_and]
      exact lt_of_not_ge fun h => margins_disjoint i j (reflect j q) hq' hij hc h hjneg.le

theorem normalize_mirror {M : Type*} [Monoid M] (f : Reflector → M) (u : M)
    (hu : u * u = 1) (hf : ∀ i, u * f i = f (flip i) * u)
    (w : List (Option Reflector)) :
    ∃ v : List Reflector, ∃ b : Bool,
      wordEval (fun r => r.elim u f) w = wordEval f v * (if b then u else 1) := by
  have hm : ∀ v : List Reflector, u * wordEval f v = wordEval f (v.map flip) * u := by
    intro v
    induction v with
    | nil => simp [wordEval]
    | cons i v ih =>
      simp only [wordEval, List.map_cons]
      rw [← mul_assoc, hf, mul_assoc, ih, ← mul_assoc]
  induction w with
  | nil => exact ⟨[], false, by simp [wordEval]⟩
  | cons i w ih =>
    obtain ⟨v, b, hb⟩ := ih
    cases i with
    | none =>
      refine ⟨v.map flip, !b, ?_⟩
      simp only [wordEval, Option.elim_none, hb, ← mul_assoc, hm]
      cases b <;> simp [mul_assoc, hu]
    | some i =>
      exact ⟨i :: v, b, by simp [wordEval, hb, mul_assoc]⟩


open OMA.S_mo_223365
open scoped commutatorElement

def gen : Fin 4 → SurfaceGroup := PresentedGroup.of

theorem surface_relation : ⁅gen 0, gen 1⁆ * ⁅gen 2, gen 3⁆ = 1 := by
  have h : PresentedGroup.mk {surfaceRelator} surfaceRelator = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [surfaceRelator, map_mul, map_commutatorElement, map_commutatorElement] at h
  exact h

def pairA : SurfaceGroup := ⁅gen 0, gen 1⁆
def pairC : SurfaceGroup := gen 1 * gen 0 * (gen 1)⁻¹
def pairF : SurfaceGroup := gen 2 * gen 3 * (gen 2)⁻¹

theorem pairA_eq : pairA = gen 3 * pairF⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq).2
  apply eq_of_mul_inv_eq_one
  simpa [pairA, pairF, commutatorElement_def, mul_assoc] using surface_relation

abbrev Config := SurfaceGroup × Fin 4
abbrev Reading := (Function.End Config)ᵐᵒᵖ

def row {α : Type*} (a b c d : α) (j : Fin 4) : α :=
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

-- The states correspond to 1, u, t, tu, with t the right vertical wall
-- reflection and u the mirror. The table multiplies side-pairing labels
-- on the right in the surface group.
def pairing (i : Reflector) (j : Fin 4) : SurfaceGroup :=
  match i.val with
  | 0 => row pairA 1 pairA⁻¹ 1 j
  | 1 => row 1 pairA 1 pairA⁻¹ j
  | 2 => row (gen 0) (gen 0)⁻¹ pairC pairC⁻¹ j
  | 3 => row (gen 0)⁻¹ (gen 0) pairC⁻¹ pairC j
  | 4 => row (gen 1)⁻¹ (gen 1)⁻¹ (gen 1) (gen 1) j
  | 5 => row (gen 3) (gen 3)⁻¹ pairF pairF⁻¹ j
  | 6 => row (gen 3)⁻¹ (gen 3) pairF⁻¹ pairF j
  | _ => row (gen 2)⁻¹ (gen 2)⁻¹ (gen 2) (gen 2) j

def swapSheet : Fin 4 → Fin 4 := row 1 0 3 2

def nextSheet (i : Reflector) : Fin 4 → Fin 4 :=
  match i.val with
  | 0 | 1 | 4 | 7 => row 2 3 0 1
  | _ => swapSheet

def readStep (i : Reflector) (x : Config) : Config :=
  (x.1 * pairing i x.2, nextSheet i x.2)

def readMirror (x : Config) : Config := (x.1, swapSheet x.2)

theorem readStep_invol (i : Reflector) (x : Config) :
    readStep i (readStep i x) = x := by
  obtain ⟨g, k⟩ := x
  fin_cases i <;> fin_cases k <;>
    simp [readStep, pairing, nextSheet, swapSheet, row, mul_assoc]

theorem readMirror_invol (x : Config) : readMirror (readMirror x) = x := by
  obtain ⟨g, k⟩ := x
  fin_cases k <;> rfl

theorem readMirror_step (i : Reflector) (x : Config) :
    readStep i (readMirror x) = readMirror (readStep (flip i) x) := by
  obtain ⟨g, k⟩ := x
  fin_cases i <;> fin_cases k <;> rfl

theorem commute_pairs :
    ∀ i j : Reflector, i ≤ j → commute i j →
      (i,j) ∈ ([(0,2),(0,5),(1,3),(1,6),(2,4),(3,4),(5,7),(6,7)] :
        List (Reflector × Reflector)) := by decide

theorem readStep_comm_le (i j : Reflector) (hle : i ≤ j) (hc : commute i j) (x : Config) :
    readStep j (readStep i x) = readStep i (readStep j x) := by
  obtain ⟨g, k⟩ := x
  have hm := commute_pairs i j hle hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := h <;> fin_cases k <;>
    simp [readStep, pairing, nextSheet, swapSheet, row, mul_assoc] <;>
    first
    | (simp [pairA, pairC, pairF, commutatorElement_def] <;> group <;> done)
    | (simp [pairA_eq, mul_assoc] <;> group)

theorem readStep_comm (i j : Reflector) (hc : commute i j) (x : Config) :
    readStep j (readStep i x) = readStep i (readStep j x) := by
  rcases le_total i j with h | h
  · exact readStep_comm_le i j h hc x
  · exact (readStep_comm_le j i h ((commute_symm i j).mp hc) x).symm

abbrev Both := Geom × Reading

def bothStep (i : Reflector) : Both := (reflect i, MulOpposite.op (readStep i))
def bothMirror : Both := (mirror, MulOpposite.op readMirror)

theorem bothStep_comm (i j : Reflector) (hc : commute i j) :
    bothStep i * bothStep j = bothStep j * bothStep i := by
  exact Prod.ext (funext (reflect_comm i j hc))
    (congrArg MulOpposite.op (funext (readStep_comm i j hc)))

theorem bothStep_sq (i : Reflector) : bothStep i * bothStep i = 1 := by
  exact Prod.ext (funext (reflect_invol i)) (congrArg MulOpposite.op (funext (readStep_invol i)))

theorem bothMirror_sq : bothMirror * bothMirror = 1 := by
  exact Prod.ext (funext mirror_invol) (congrArg MulOpposite.op (funext readMirror_invol))

theorem bothMirror_step (i : Reflector) :
    bothMirror * bothStep i = bothStep (flip i) * bothMirror := by
  exact Prod.ext (funext (mirror_reflect i)) (congrArg MulOpposite.op (funext (readMirror_step i)))

def fullStep (r : Option Reflector) : Both := r.elim bothMirror bothStep

def geomWord (w : List (Option Reflector)) : Geom := (wordEval fullStep w).1
def readWord (w : List (Option Reflector)) : Function.End Config :=
  (wordEval fullStep w).2.unop

theorem geomWord_append (u v : List (Option Reflector)) (p : Pt) :
    geomWord (u ++ v) p = geomWord u (geomWord v p) := by
  rw [geomWord, wordEval_append]
  rfl

theorem readWord_append (u v : List (Option Reflector)) (x : Config) :
    readWord (u ++ v) x = readWord v (readWord u x) := by
  rw [readWord, wordEval_append]
  rfl

theorem prod_geom (w : List Reflector) : (wordEval bothStep w).1 = wordEval (M := Geom) reflect w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    funext p
    change reflect i ((wordEval bothStep w).1 p) =
      reflect i ((wordEval (M := Geom) reflect w) p)
    rw [ih]

theorem base_interior : interior base := by unfold interior; decide
theorem base_margins : ∀ i, 0 < margin i base := by decide
theorem mirror_base_margins : ∀ i, 0 < margin i (mirror base) := by decide

theorem mirror_base_ne : mirror base ≠ base := by
  intro h
  have e := congrFun h (1 : Fin 4)
  change (-1 : ℤ) = 1 at e
  contradiction

theorem reflection_word_kernel (w : List (Option Reflector)) (hw : geomWord w base = base) :
    ∀ x : Config, readWord w x = x := by
  obtain ⟨v, b, h⟩ := normalize_mirror bothStep bothMirror bothMirror_sq bothMirror_step w
  obtain ⟨z, hz, _, he⟩ := exists_reduced bothStep bothStep_comm bothStep_sq v
  change wordEval fullStep w = _ at h
  rw [← he] at h
  have hg : wordEval (M := Geom) reflect z (if b then mirror base else base) = base := by
    rw [geomWord, h] at hw
    cases b
    · change (wordEval bothStep z).1 base = base at hw
      change wordEval (M := Geom) reflect z base = base
      rwa [prod_geom] at hw
    · change (wordEval bothStep z).1 (mirror base) = base at hw
      change wordEval (M := Geom) reflect z (mirror base) = base
      rwa [prod_geom] at hw
  cases z with
  | nil =>
    cases b with
    | false =>
      have h' : wordEval fullStep w = 1 := by simpa [wordEval] using h
      intro x
      rw [readWord, h']
      rfl
    | true =>
      change mirror base = base at hg
      exact False.elim (mirror_base_ne hg)
  | cons i z =>
    let p := if b then mirror base else base
    have hp : interior p := by
      cases b
      · exact base_interior
      · exact interior_mirror base base_interior
    have hm : ∀ j, 0 < margin j p := by
      cases b
      · exact base_margins
      · exact mirror_base_margins
    have hneg := ((reduced_margins p hp hm (i :: z) hz).2 i).1
      (Or.inl rfl)
    change wordEval (M := Geom) reflect (i :: z) p = base at hg
    rw [hg] at hneg
    exact False.elim ((not_lt_of_ge (base_margins i).le) hneg)


open OMA.S_mo_223365
open scoped MatrixGroups commutatorElement
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) GaussianInt
abbrev SL := SL(2, GaussianInt)
abbrev PSLG := PSL(2, GaussianInt)

def matrix2 (a b c d : GaussianInt) : Mat :=
  fun i j => if i = 0 then if j = 0 then a else b else if j = 0 then c else d

def encode (p : Pt) : Mat :=
  matrix2 ⟨p 0, 0⟩ ⟨p 1, p 2⟩ ⟨p 1, -p 2⟩ ⟨p 3, 0⟩

theorem encode_injective : Function.Injective encode := by
  intro p q h
  funext i
  fin_cases i
  · exact congrArg (fun M : Mat => (M 0 0).re) h
  · exact congrArg (fun M : Mat => (M 0 1).re) h
  · exact congrArg (fun M : Mat => (M 0 1).im) h
  · exact congrArg (fun M : Mat => (M 1 1).re) h

def conjMat (M : Mat) : Mat := (starRingEnd GaussianInt).mapMatrix M

theorem conjMat_apply (M : Mat) (i j : Fin 2) : conjMat M i j = star (M i j) := rfl

theorem conjMat_mul (A B : Mat) : conjMat (A * B) = conjMat A * conjMat B :=
  (starRingEnd GaussianInt).mapMatrix.map_mul A B

theorem conjMat_invol (A : Mat) : conjMat (conjMat A) = A := by
  ext i j : 1
  simp only [conjMat_apply, star_star]

theorem conjMat_adjoint (A : Mat) : conjMat Aᴴ = (conjMat A)ᴴ := by
  ext i j : 1
  simp only [conjMat_apply, Matrix.conjTranspose_apply]

def antiAction (M : Mat) (H : Mat) : Mat := M * conjMat H * Mᴴ

theorem antiAction_compose (M N H : Mat) :
    antiAction M (antiAction N H) = (M * conjMat N) * H * (M * conjMat N)ᴴ := by
  simp only [antiAction, conjMat_mul, conjMat_invol, conjMat_adjoint, Matrix.conjTranspose_mul,
    mul_assoc]

def vertical (h : ℤ) : Mat := matrix2 (-1) ⟨2*h, 0⟩ 0 1

def hemisphere (h k : ℤ) : Mat :=
  matrix2 ⟨h,k⟩ ⟨1-h^2-k^2,0⟩ 1 ⟨-h,k⟩

theorem matrix2_mul (a b c d e f g h : GaussianInt) :
    matrix2 a b c d * matrix2 e f g h =
      matrix2 (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

theorem matrix2_conj (a b c d : GaussianInt) :
    conjMat (matrix2 a b c d) = matrix2 (star a) (star b) (star c) (star d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem matrix2_adjoint (a b c d : GaussianInt) :
    (matrix2 a b c d)ᴴ = matrix2 (star a) (star c) (star b) (star d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem encode_vertical (h : ℤ) (p : Pt) :
    encode (coord (p 0-4*h*p 1+4*h^2*p 3) (2*h*p 3-p 1) (p 2) (p 3)) =
      antiAction (vertical h) (encode p) := by
  simp only [encode, vertical, antiAction, matrix2_conj, matrix2_adjoint, matrix2_mul]
  congr 1 <;> apply Zsqrtd.ext <;> simp [coord] <;> ring

theorem encode_hemisphere (h k : ℤ) (p : Pt) :
    let m := sphereMargin h k p
    encode (coord (p 0+(h^2+k^2-1)*m) (p 1+h*m) (p 2+k*m) (p 3+m)) =
      antiAction (hemisphere h k) (encode p) := by
  simp only [encode, hemisphere, antiAction, matrix2_conj, matrix2_adjoint, matrix2_mul]
  congr 1 <;> apply Zsqrtd.ext <;> simp [coord, sphereMargin] <;> ring

def reflectorMat (i : Reflector) : Mat :=
  if i = 0 then vertical (-1) else
  if i = 1 then vertical 1 else
  hemisphere (cx i) (cy i)

theorem encode_reflect (i : Reflector) (p : Pt) :
    encode (reflect i p) = antiAction (reflectorMat i) (encode p) := by
  by_cases hi : i = 0
  · have he := encode_vertical (-1) p
    rw [show reflect i p =
      coord (p 0-4*(-1)*p 1+4*(-1)^2*p 3) (2*(-1)*p 3-p 1) (p 2) (p 3) by
        funext j
        fin_cases j <;> norm_num [hi, reflect, margin, direction, coord] <;> first | rfl | ring]
    simpa [reflectorMat, hi] using he
  by_cases hj : i = 1
  · have he := encode_vertical 1 p
    rw [show reflect i p =
      coord (p 0-4*1*p 1+4*1^2*p 3) (2*1*p 3-p 1) (p 2) (p 3) by
        funext j
        fin_cases j <;> norm_num [hj, reflect, margin, direction, coord, Fin.ext_iff] <;> first | rfl | ring]
    simpa [reflectorMat, hj] using he
  rw [show reflect i p =
    coord (p 0+((cx i)^2+(cy i)^2-1)*sphereMargin (cx i) (cy i) p)
      (p 1+cx i*sphereMargin (cx i) (cy i) p)
      (p 2+cy i*sphereMargin (cx i) (cy i) p)
      (p 3+sphereMargin (cx i) (cy i) p) by
        funext j
        fin_cases j <;> simp [reflect, margin, direction, hi, hj, coord] <;> first | rfl | ring]
  simpa [reflectorMat, hi, hj] using encode_hemisphere (cx i) (cy i) p

theorem encode_mirror (p : Pt) : encode (mirror p) = antiAction (vertical 0) (encode p) := by
  simpa [mirror] using encode_vertical 0 p

-- Maskit's b⁻¹, d⁻¹, g⁻¹, e⁻¹, with the sign of g⁻¹ chosen to
-- equal the product from the two reflections.
def matrixGen (i : Fin 4) : Mat :=
  match i.val with
  | 0 => matrix2 1 0 (-1) 1
  | 1 => matrix2 ⟨2,1⟩ ⟨0,-2⟩ 1 ⟨0,-1⟩
  | 2 => matrix2 ⟨2,3⟩ ⟨8,-6⟩ 1 ⟨0,-3⟩
  | _ => matrix2 ⟨1,-4⟩ (-16) (-1) ⟨1,4⟩

theorem matrixGen_det : ∀ i : Fin 4, (matrixGen i).det = 1 := by decide

def slGen (i : Fin 4) : SL := ⟨matrixGen i, matrixGen_det i⟩

theorem matrix_relation :
    ⁅slGen 0, slGen 1⁆ * ⁅slGen 2, slGen 3⁆ = (1 : SL) := by
  apply Subtype.ext
  decide

def matrixAction : SL →* Function.End Mat where
  toFun M H := (M : Mat) * H * (M : Mat)ᴴ
  map_one' := by
    funext H
    change (1 : Mat) * H * (1 : Mat)ᴴ = H
    simp
  map_mul' M N := by
    funext H
    change ((M : Mat) * (N : Mat)) * H * ((M : Mat) * (N : Mat))ᴴ =
      (M : Mat) * ((N : Mat) * H * (N : Mat)ᴴ) * (M : Mat)ᴴ
    simp [mul_assoc]

theorem matrixAction_center (M : SL) (hM : M ∈ Subgroup.center SL) (H : Mat) :
    matrixAction M H = H := by
  obtain ⟨r, hr, hMr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hM
  have hr' : r ^ 2 = 1 := by simpa using hr
  have e : (r-1)*(r+1) = 0 := by linear_combination hr'
  change (M : Mat) * H * (M : Mat)ᴴ = H
  rw [← hMr]
  rcases mul_eq_zero.mp e with h | h
  · have h' : r = 1 := sub_eq_zero.mp h
    subst r
    change Matrix.scalar (Fin 2) (1 : GaussianInt) * H *
      (Matrix.scalar (Fin 2) (1 : GaussianInt))ᴴ = H
    simp
  · have h' : r = -1 := eq_neg_of_add_eq_zero_left h
    subst r
    change Matrix.scalar (Fin 2) (-1 : GaussianInt) * H *
      (Matrix.scalar (Fin 2) (-1 : GaussianInt))ᴴ = H
    simp only [map_neg, map_one, Matrix.conjTranspose_neg, Matrix.conjTranspose_one,
      neg_mul, mul_neg, one_mul, mul_one, neg_neg]

def project : SL →* PSLG := QuotientGroup.mk' (Subgroup.center SL)

def representation : SurfaceGroup →* PSLG :=
  PresentedGroup.toGroup (f := fun i => project (slGen i)) (by
    intro r hr
    have er : r = surfaceRelator := Set.mem_singleton_iff.mp hr
    subst r
    simp only [surfaceRelator, map_mul, map_commutatorElement, FreeGroup.lift_apply_of]
    simpa only [map_mul, map_commutatorElement, map_one] using congrArg project matrix_relation)

def freeSL : FreeGroup (Fin 4) →* SL := FreeGroup.lift slGen
def freeAction : FreeGroup (Fin 4) →* Function.End Mat := matrixAction.comp freeSL

theorem representation_mk (x : FreeGroup (Fin 4)) :
    representation (PresentedGroup.mk {surfaceRelator} x) = project (freeSL x) := by
  have h : representation.comp (PresentedGroup.mk {surfaceRelator}) = project.comp freeSL := by
    apply FreeGroup.ext_hom
    intro i
    change representation (gen i) = project (FreeGroup.lift slGen (FreeGroup.of i))
    unfold representation gen
    rw [PresentedGroup.toGroup.of, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h x

def genWord (i : Fin 4) : List (Option Reflector) :=
  match i.val with
  | 0 => [some 2, none]
  | 1 => [some 1, some 4]
  | 2 => [some 1, some 7]
  | _ => [some 5, none]

def fullMat (r : Option Reflector) : Mat := r.elim (vertical 0) reflectorMat

theorem encode_fullStep (r : Option Reflector) (p : Pt) :
    encode ((fullStep r).1 p) = antiAction (fullMat r) (encode p) := by
  cases r with
  | none => exact encode_mirror p
  | some i => exact encode_reflect i p

theorem geom_two (r s : Option Reflector) (p : Pt) :
    encode (geomWord [r,s] p) =
      (fullMat r * conjMat (fullMat s)) * encode p * (fullMat r * conjMat (fullMat s))ᴴ := by
  change encode ((fullStep r).1 ((fullStep s).1 p)) = _
  rw [encode_fullStep, encode_fullStep, antiAction_compose]

theorem geom_genWord (i : Fin 4) (p : Pt) :
    encode (geomWord (genWord i) p) = freeAction (FreeGroup.of i) (encode p) := by
  change encode (geomWord (genWord i) p) =
    matrixAction (FreeGroup.lift slGen (FreeGroup.of i)) (encode p)
  rw [FreeGroup.lift_apply_of]
  change encode (geomWord (genWord i) p) = matrixGen i * encode p * (matrixGen i)ᴴ
  fin_cases i
  · change encode (geomWord [some 2, none] p) = _
    rw [geom_two, show fullMat (some 2) * conjMat (fullMat none) = matrixGen 0 by decide] <;> rfl
  · change encode (geomWord [some 1, some 4] p) = _
    rw [geom_two, show fullMat (some 1) * conjMat (fullMat (some 4)) = matrixGen 1 by decide] <;> rfl
  · change encode (geomWord [some 1, some 7] p) = _
    rw [geom_two, show fullMat (some 1) * conjMat (fullMat (some 7)) = matrixGen 2 by decide] <;> rfl
  · change encode (geomWord [some 5, none] p) = _
    rw [geom_two, show fullMat (some 5) * conjMat (fullMat none) = matrixGen 3 by decide] <;> rfl

theorem read_genWord (i : Fin 4) (x : SurfaceGroup) :
    readWord (genWord i) (x,0) = (x * gen i,0) := by
  fin_cases i
  · rfl
  · change (x * 1 * gen 1, (0 : Fin 4)) = (x * gen 1, 0)
    simp
  · change (x * 1 * gen 2, (0 : Fin 4)) = (x * gen 2, 0)
    simp
  · rfl


open OMA.S_mo_223365

theorem wordEval_mul_reverse {α M : Type*} [Monoid M] (f : α → M)
    (hsq : ∀ i, f i * f i = 1) (w : List α) :
    wordEval f w * wordEval f w.reverse = 1 := by
  induction w with
  | nil => simp [wordEval]
  | cons i w ih =>
    simp only [List.reverse_cons, wordEval_append, wordEval, mul_one, ← mul_assoc]
    rw [mul_assoc (f i) (wordEval f w), ih, mul_one, hsq]

theorem fullStep_sq (i : Option Reflector) : fullStep i * fullStep i = 1 := by
  cases i with
  | none => exact bothMirror_sq
  | some i => exact bothStep_sq i

theorem word_represents (g : FreeGroup (Fin 4)) :
    ∃ w : List (Option Reflector),
      (∀ p : Pt, encode (geomWord w p) = freeAction g (encode p)) ∧
      (∀ x : SurfaceGroup, readWord w (x,0) = (x * PresentedGroup.mk {surfaceRelator} g,0)) := by
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · refine ⟨[], ?_, ?_⟩
    · intro p
      rw [map_one]
      rfl
    · intro x
      simp only [map_one, mul_one]
      rfl
  · intro i
    exact ⟨genWord i, geom_genWord i, read_genWord i⟩
  · intro i hi
    obtain ⟨w, hgeom, hread⟩ := hi
    let g := FreeGroup.of i
    have hw := wordEval_mul_reverse fullStep fullStep_sq w
    refine ⟨w.reverse, ?_, ?_⟩
    · intro p
      have e : geomWord w (geomWord w.reverse p) = p :=
        congrArg (fun z : Both => z.1 p) hw
      have hp : freeAction g (encode (geomWord w.reverse p)) = encode p :=
        (hgeom _).symm.trans (congrArg encode e)
      calc
        encode (geomWord w.reverse p) =
            freeAction g⁻¹ (freeAction g (encode (geomWord w.reverse p))) := by
          change _ = (freeAction g⁻¹ * freeAction g) _
          rw [← map_mul, inv_mul_cancel, map_one]
          rfl
        _ = freeAction g⁻¹ (encode p) := congrArg (freeAction g⁻¹) hp
    · intro x
      let a := PresentedGroup.mk {surfaceRelator} g
      have e : readWord w.reverse (readWord w (x*a⁻¹,0)) = (x*a⁻¹,0) :=
        congrArg (fun z : Both => z.2.unop (x*a⁻¹,0)) hw
      rw [hread] at e
      simpa only [mul_assoc, inv_mul_cancel, mul_one, map_inv, a, g] using e
  · intro x y hx hy
    obtain ⟨u, hu, hu'⟩ := hx
    obtain ⟨v, hv, hv'⟩ := hy
    refine ⟨u ++ v, ?_, ?_⟩
    · intro p
      rw [geomWord_append, hu, hv, map_mul]
      rfl
    · intro q
      rw [readWord_append, hu', hv', map_mul, mul_assoc]

theorem representation_injective : Function.Injective representation := by
  apply (injective_iff_map_eq_one representation).2
  intro x hx
  obtain ⟨g, rfl⟩ := PresentedGroup.mk_surjective {surfaceRelator} x
  rw [representation_mk] at hx
  have hcent := (QuotientGroup.eq_one_iff (N := Subgroup.center SL) (freeSL g)).mp hx
  obtain ⟨w, hgeom, hread⟩ := word_represents g
  have hw : geomWord w base = base :=
    encode_injective ((hgeom base).trans (matrixAction_center (freeSL g) hcent (encode base)))
  have h := reflection_word_kernel w hw (1,0)
  rw [hread, one_mul] at h
  exact congrArg Prod.fst h

end OMA.Mo223365

theorem OMA.solution : type_of% @OMA.S_mo_223365.main :=
  ⟨OMA.Mo223365.representation, OMA.Mo223365.representation_injective⟩
