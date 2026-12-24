import OMAStatements.S_three_ququart_genuinely_unextendible_product_basis
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Twenty-four product states on three ququarts
https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis

Formalization by @tangodelta217. All vectors are expressed in the common
computational basis of the three parties, in the order A, B, C.
The Hermitian product conjugates the first argument. The two-party factor
has 16 independent complex coordinates, including entangled states.
-/

noncomputable section
namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

/-!
## Proof strategy

The data in GUPB.A, GUPB.B and GUPB.C are short integer vectors. The
orthogonality check is exact. Each decision tree certifies that a nonzero
one-party test vector leaves sixteen spanning two-party products. Their
rank over ℂ is checked by exact integer row operations.
The final equivalence returns to the common 64-coordinate space above.
All finite certificates are checked by kernel reduction.

The auxiliary factored definitions and the type of factored_existence
adapt @theopavlove's proposed statement under Apache-2.0, with changes to
the identifiers, imports, layout and comments. See PR 260341, commit
34c0f8fbcccff8232408753416df46f59f8a3e89.
https://github.com/lefttosolve2/open-math-agents/pull/260341
-/

abbrev Party := Fin 4 → ℂ
abbrev TwoParty := Fin 4 × Fin 4 → ℂ
abbrev Grid := Fin 4 → Fin 4 → Fin 4 → ℂ

def prodVec (a b c : Party) : Grid := fun i j k => a i * b j * c k

def inner3 (s t : Grid) : ℂ :=
  ∑ i, ∑ j, ∑ k, star (s i j k) * t i j k

def splitA (u : Party) (w : TwoParty) : Grid := fun i j k => u i * w (j, k)
def splitB (u : Party) (w : TwoParty) : Grid := fun i j k => u j * w (k, i)
def splitC (u : Party) (w : TwoParty) : Grid := fun i j k => u k * w (i, j)

/-- Product across at least one of A|BC, B|CA and C|AB. -/
def ProductAcrossSomeCut (s : Grid) : Prop :=
  ∃ (u : Party) (w : TwoParty), s = splitA u w ∨ s = splitB u w ∨ s = splitC u w

/-- All product tensors are nonzero and mutually orthogonal.
The only vector in their common orthogonal complement that is product
across any cut is the zero vector. -/
def IsGUPB {n : ℕ} (a b c : Fin n → Party) : Prop :=
  let v := fun i => prodVec (a i) (b i) (c i)
  (∀ i, v i ≠ 0) ∧
  (∀ i j, i ≠ j → inner3 (v i) (v j) = 0) ∧
  (∀ s : Grid, ProductAcrossSomeCut s → (∀ i, inner3 s (v i) = 0) → s = 0)

def ip (u v : Party) : ℂ := ∑ x, star (u x) * v x

def ip2 (u v : TwoParty) : ℂ := ∑ p, star (u p) * v p

def pairing (u : Party) (x : Party) (w : TwoParty) (y z : Party) : ℂ :=
  ip u x * ip2 w (fun p => y p.1 * z p.2)

def OrthogonalFamily (a b c : Fin 24 → Party) : Prop :=
  (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
    ∀ i j, i ≠ j →
      (∑ x, ∑ y, ∑ z,
        star (prodVec (a i) (b i) (c i) x y z) * prodVec (a j) (b j) (c j) x y z) = 0

def Unextendible (a b c : Fin 24 → Party) : Prop :=
  (∀ u : Party, u ≠ 0 → ∀ w : TwoParty, w ≠ 0 →
      ∃ i, pairing u (a i) w (b i) (c i) ≠ 0) ∧
    (∀ u : Party, u ≠ 0 → ∀ w : TwoParty, w ≠ 0 →
      ∃ i, pairing u (b i) w (c i) (a i) ≠ 0) ∧
      (∀ u : Party, u ≠ 0 → ∀ w : TwoParty, w ≠ 0 →
        ∃ i, pairing u (c i) w (a i) (b i) ≠ 0)

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
end

/- Rank -/

/-!
A one-way certificate for full column rank.
All row operations use integers. The solution vector is arbitrary over ℂ.
Rows shorter than the solution are implicitly padded on the right with zeroes.
-/
namespace GUPB
abbrev Row := List ℤ
abbrev Rows := List Row

noncomputable def dot (r : Row) : List ℂ → ℂ
  | [] => 0
  | x :: xs => (r.headD 0 : ℂ) * x + dot r.tail xs

def combine (a b : ℤ) (r s : Row) : ℕ → Row
  | 0 => []
  | n+1 => (a * r.headD 0 - b * s.headD 0) :: combine a b r.tail s.tail n

theorem dot_combine (a b : ℤ) (r s : Row) (w : List ℂ) :
    dot (combine a b r s w.length) w = (a : ℂ) * dot r w - (b : ℂ) * dot s w := by
  induction w generalizing r s with
  | nil => simp [dot]
  | cons x xs ih =>
    simp only [List.length_cons, combine, dot, List.headD_cons, List.tail_cons, ih,
      Int.cast_sub, Int.cast_mul]
    ring

-- Dividing both multipliers by their gcd greatly limits integer growth.
def elim (n : ℕ) (r s : Row) : Row :=
  let p := r.headD 0
  let q := s.headD 0
  let g : ℤ := p.gcd q
  if q == 0 then s.tail else combine (p / g) (q / g) s.tail r.tail n

theorem cancel_heads (p q : ℤ) :
    (p / (p.gcd q : ℤ)) * q = (q / (p.gcd q : ℤ)) * p := by
  let d : ℤ := p.gcd q
  have hp : p / d * d = p := Int.ediv_mul_cancel (Int.gcd_dvd_left p q)
  have hq : q / d * d = q := Int.ediv_mul_cancel (Int.gcd_dvd_right p q)
  calc
    _ = p / d * (q / d * d) := by rw [hq]
    _ = q / d * (p / d * d) := by ring
    _ = _ := by rw [hp]

theorem dot_elim {r s : Row} {x : ℂ} {xs : List ℂ}
    (hr : dot r (x :: xs) = 0) (hs : dot s (x :: xs) = 0) :
    dot (elim xs.length r s) xs = 0 := by
  simp only [dot] at hr hs
  unfold elim
  dsimp only
  split
  · rename_i h
    simpa only [beq_iff_eq.mp h, Int.cast_zero, zero_mul, zero_add] using hs
  · rw [dot_combine, eq_neg_of_add_eq_zero_right hs, eq_neg_of_add_eq_zero_right hr]
    have h := congrArg (Int.cast : ℤ → ℂ) (cancel_heads (r.headD 0) (s.headD 0))
    simp only [Int.cast_mul] at h
    rw [mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, h, sub_self]

def full : ℕ → Rows → Bool
  | 0, _ => true
  | _+1, [] => false
  | n+1, r :: rs => r.headD 0 != 0 && full n (rs.map (elim n r))

theorem dot_of_zero {w : List ℂ} (hw : ∀ x ∈ w, x = 0) (r : Row) : dot r w = 0 := by
  induction w generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [dot, hw x (by simp), ih (fun y h => hw y (by simp [h]))]
    simp

theorem full_sound {w : List ℂ} {rs : Rows} (h : full w.length rs = true)
    (hw : ∀ r ∈ rs, dot r w = 0) : ∀ x ∈ w, x = 0 := by
  induction w generalizing rs with
  | nil => simp
  | cons x xs ih =>
    cases rs with
    | nil => simp [full] at h
    | cons r rs =>
      simp only [List.length_cons, full, Bool.and_eq_true, bne_iff_ne] at h
      have hr := hw r (by simp)
      have ht : ∀ y ∈ xs, y = 0 := by
        apply ih h.2
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact dot_elim hr (hw t (by simp [ht]))
      rw [dot, dot_of_zero ht, add_zero] at hr
      have hx := (mul_eq_zero.mp hr).resolve_left (Int.cast_ne_zero.mpr h.1)
      simpa [hx] using ht

end GUPB

/- Small -/

namespace GUPB

structure V4 where
  x : ℤ
  y : ℤ
  z : ℤ
  t : ℤ
  deriving Inhabited

def get (rs : List V4) (i : ℕ) : V4 := rs.getD i ⟨0, 0, 0, 0⟩

noncomputable def ev (a : V4) (u : Fin 4 → ℂ) : ℂ :=
  a.x * u 0 + a.y * u 1 + a.z * u 2 + a.t * u 3

def innerZ (a b : V4) : ℤ := a.x * b.x + a.y * b.y + a.z * b.z + a.t * b.t

def pair (a b : V4) : Row :=
  [a.x * b.x, a.x * b.y, a.x * b.z, a.x * b.t,
   a.y * b.x, a.y * b.y, a.y * b.z, a.y * b.t,
   a.z * b.x, a.z * b.y, a.z * b.z, a.z * b.t,
   a.t * b.x, a.t * b.y, a.t * b.z, a.t * b.t]

def products (ys zs : List V4) (i : ℕ) := pair (get ys i) (get zs i)

def minor0 (a b c : V4) : ℤ :=
  a.y * (b.z * c.t - c.z * b.t) - b.y * (a.z * c.t - c.z * a.t) +
    c.y * (a.z * b.t - b.z * a.t)

def minor1 (a b c : V4) : ℤ :=
  a.x * (b.z * c.t - c.z * b.t) - b.x * (a.z * c.t - c.z * a.t) +
    c.x * (a.z * b.t - b.z * a.t)

def minor2 (a b c : V4) : ℤ :=
  a.x * (b.y * c.t - c.y * b.t) - b.x * (a.y * c.t - c.y * a.t) +
    c.x * (a.y * b.t - b.y * a.t)

def minor3 (a b c : V4) : ℤ :=
  a.x * (b.y * c.z - c.y * b.z) - b.x * (a.y * c.z - c.y * a.z) +
    c.x * (a.y * b.z - b.y * a.z)

def det (a b c d : V4) : ℤ :=
  a.x * minor0 b c d - b.x * minor0 a c d + c.x * minor0 a b d - d.x * minor0 a b c

set_option maxHeartbeats 3000000 in
theorem nonsingular {a b c d : V4} {u : Fin 4 → ℂ}
    (hne0 : det a b c d ≠ 0)
    (ha : ev a u = 0) (hb : ev b u = 0) (hc : ev c u = 0) (hd : ev d u = 0) : u = 0 := by
  have hne : (det a b c d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hne0
  have e0 : (det a b c d : ℂ) * u 0 =
      (minor0 b c d : ℂ) * ev a u
      - (minor0 a c d : ℂ) * ev b u
      + (minor0 a b d : ℂ) * ev c u
      - (minor0 a b c : ℂ) * ev d u := by
    simp only [det, minor0, ev, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  have z0 : u 0 = 0 := by
    rw [ha, hb, hc, hd] at e0
    simp only [mul_zero, sub_zero, add_zero] at e0
    exact (mul_eq_zero.mp e0).resolve_left hne
  have e1 : (det a b c d : ℂ) * u 1 =
      -(minor1 b c d : ℂ) * ev a u
      + (minor1 a c d : ℂ) * ev b u
      - (minor1 a b d : ℂ) * ev c u
      + (minor1 a b c : ℂ) * ev d u := by
    simp only [det, minor0, minor1, ev, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  have z1 : u 1 = 0 := by
    rw [ha, hb, hc, hd] at e1
    simp only [mul_zero, sub_zero, add_zero] at e1
    exact (mul_eq_zero.mp e1).resolve_left hne
  have e2 : (det a b c d : ℂ) * u 2 =
      (minor2 b c d : ℂ) * ev a u
      - (minor2 a c d : ℂ) * ev b u
      + (minor2 a b d : ℂ) * ev c u
      - (minor2 a b c : ℂ) * ev d u := by
    simp only [det, minor0, minor2, ev, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  have z2 : u 2 = 0 := by
    rw [ha, hb, hc, hd] at e2
    simp only [mul_zero, sub_zero, add_zero] at e2
    exact (mul_eq_zero.mp e2).resolve_left hne
  have e3 : (det a b c d : ℂ) * u 3 =
      -(minor3 b c d : ℂ) * ev a u
      + (minor3 a c d : ℂ) * ev b u
      - (minor3 a b d : ℂ) * ev c u
      + (minor3 a b c : ℂ) * ev d u := by
    simp only [det, minor0, minor3, ev, Int.cast_add, Int.cast_sub, Int.cast_mul]
    ring
  have z3 : u 3 = 0 := by
    rw [ha, hb, hc, hd] at e3
    simp only [mul_zero, sub_zero, add_zero] at e3
    exact (mul_eq_zero.mp e3).resolve_left hne
  funext k
  fin_cases k
  · exact z0
  · exact z1
  · exact z2
  · exact z3

end GUPB

/- Check -/

/-!
A finite decision proof. At a node we branch on the vanishing of one
single-party overlap. A leaf names a basis of the 16-dimensional side.
Every member has either already been forced onto that side, or is
independent together with three rows known to vanish on the first side.
The tree generator does not enter the trusted base.
-/
namespace GUPB

inductive Plan
  | leaf (basisIndex : ℕ)
  | ask (i : ℕ) (zero other : Plan)

abbrev Bases := List (List ℕ)

def rankOK (ys zs : List V4) (bs : Bases) : Bool :=
  bs.all fun js => full 16 (js.map (products ys zs))

def forced : List V4 → V4 → Bool
  | [a, b, c], d => det a b c d != 0
  | _, _ => false

theorem forced_sound {rs : List V4} {d : V4} {u : Fin 4 → ℂ}
    (hu : u ≠ 0) (hrs : ∀ r ∈ rs, ev r u = 0)
    (hf : forced rs d = true) : ev d u ≠ 0 := by
  intro hd
  unfold forced at hf
  split at hf
  · rename_i a b c
    exact hu (nonsingular (bne_iff_ne.mp hf) (hrs a (by simp))
      (hrs b (by simp)) (hrs c (by simp)) hd)
  · contradiction

def valid (xs : List V4) (bs : Bases) : Plan → List V4 → ℕ → Bool
  | .leaf n, rs, m =>
      decide (n < bs.length) && (bs.getD n []).all (fun i =>
        m.testBit i || (decide (i < 24) && forced rs (get xs i)))
  | .ask i l r, rs, m =>
      decide (i < 24) && valid xs bs l (get xs i :: rs) m &&
        valid xs bs r rs (m ||| 2^i)

theorem mem_default {α : Type} {xs : List α} {i : ℕ} (a : α) (hi : i < xs.length) :
    xs.getD i a ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem valid_sound {xs ys zs : List V4} {bs : Bases} {t : Plan}
    (hb : rankOK ys zs bs = true) {u : Fin 4 → ℂ} (hu : u ≠ 0)
    {w : List ℂ} (hw : w.length = 16)
    (hbad : ∀ i : ℕ, i < 24 → ev (get xs i) u = 0 ∨ dot (products ys zs i) w = 0)
    {rs : List V4} {m : ℕ} (hv : valid xs bs t rs m = true)
    (hrs : ∀ r ∈ rs, ev r u = 0)
    (hm : ∀ i : ℕ, m.testBit i = true → dot (products ys zs i) w = 0) :
    ∀ x ∈ w, x = 0 := by
  induction t generalizing rs m with
  | leaf n =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at hv
    have h := List.all_eq_true.mp hb _ (mem_default [] hv.1)
    rw [← hw] at h
    apply full_sound h
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    rcases hv.2 i hi with hbit | ⟨hlt, hf⟩
    · exact hm i hbit
    · exact (hbad i hlt).resolve_left (forced_sound hu hrs hf)
  | ask i l r ihl ihr =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hbad i hv.1.1 with h | h
    · exact ihl hv.1.2 (by simpa only [List.forall_mem_cons] using And.intro h hrs) hm
    · apply ihr hv.2 hrs
      intro j hj
      rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hj
      rcases hj with hj | rfl
      · exact hm j hj
      · exact h

theorem certified_cut {xs ys zs : List V4} {bs : Bases} {t : Plan}
    (hb : rankOK ys zs bs = true) (hv : valid xs bs t [] 0 = true)
    {u : Fin 4 → ℂ} (hu : u ≠ 0) {w : List ℂ} (hw : w.length = 16)
    (hbad : ∀ i : ℕ, i < 24 → ev (get xs i) u = 0 ∨ dot (products ys zs i) w = 0) :
    ∀ x ∈ w, x = 0 :=
  valid_sound hb hu hw hbad hv (by simp) (by simp)

end GUPB

/- Interface -/

noncomputable section
namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis
open GUPB

def vec (v : V4) : Party := fun i =>
  ((if i.val = 0 then v.x else if i.val = 1 then v.y else if i.val = 2 then v.z else v.t : ℤ) : ℂ)

def fam (rs : List V4) (i : Fin 24) : Party := vec (get rs i.val)

def coefficients (w : TwoParty) : List ℂ :=
  [star (w (0, 0)), star (w (0, 1)), star (w (0, 2)), star (w (0, 3)),
   star (w (1, 0)), star (w (1, 1)), star (w (1, 2)), star (w (1, 3)),
   star (w (2, 0)), star (w (2, 1)), star (w (2, 2)), star (w (2, 3)),
   star (w (3, 0)), star (w (3, 1)), star (w (3, 2)), star (w (3, 3))]

theorem single_ip (u : Party) (r : V4) :
    ip u (vec r) = ev r (fun i => star (u i)) := by
  simp [ip, Fin.sum_univ_succ, vec, ev]
  ring

theorem single_int (r s : V4) : ip (vec r) (vec s) = (innerZ r s : ℂ) := by
  simp [ip, Fin.sum_univ_succ, vec, innerZ]
  ring

set_option maxHeartbeats 1500000 in
theorem double_ip (w : TwoParty) (r s : V4) :
    ip2 w (fun p => vec r p.1 * vec s p.2) = dot (pair r s) (coefficients w) := by
  simp [ip2, Fintype.sum_prod_type, Fin.sum_univ_succ, vec, dot, pair, coefficients]
  ring

theorem separated {xs ys zs : List V4} {bs : Bases} {t : Plan}
    (hr : rankOK ys zs bs = true) (hv : valid xs bs t [] 0 = true)
    (u : Party) (hu : u ≠ 0) (w : TwoParty) (hw : w ≠ 0) :
    ∃ i, pairing u (fam xs i) w (fam ys i) (fam zs i) ≠ 0 := by
  by_contra! h
  have hu' : (fun i => star (u i)) ≠ (0 : Party) := by
    intro he
    apply hu
    funext j
    exact star_eq_zero.mp (congrFun he j)
  have cut : ∀ i : ℕ, i < 24 → ev (get xs i) (fun k => star (u k)) = 0 ∨
      dot (products ys zs i) (coefficients w) = 0 := by
    intro i hi
    have hh := h ⟨i, hi⟩
    simp only [pairing, fam, single_ip, double_ip, mul_eq_zero] at hh
    exact hh
  have hz := certified_cut hr hv hu' (w := coefficients w) rfl cut
  apply hw
  funext p
  apply star_eq_zero.mp
  apply hz
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;> simp [coefficients]

theorem factor_ip (a b c d e f : Party) :
    (∑ x, ∑ y, ∑ z, star (prodVec a b c x y z) * prodVec d e f x y z) =
      ip a d * ip b e * ip c f := by
  unfold ip
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  conv_rhs =>
    lhs
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [prodVec, star_mul]
  ring

def ok (x : V4) : Bool := innerZ x x != 0

def orthOK (xs ys zs : List V4) : Bool :=
  (List.range 24).all fun i =>
    (ok (get xs i) && ok (get ys i) && ok (get zs i)) &&
    (List.range 24).all fun j =>
      i == j || innerZ (get xs i) (get xs j) * innerZ (get ys i) (get ys j) *
        innerZ (get zs i) (get zs j) == 0

theorem vec_ne {x : V4} (h : ok x = true) : vec x ≠ 0 := by
  intro he
  have hn := single_int x x
  rw [he] at hn
  have hz : ip 0 0 = 0 := by simp [ip]
  rw [hz] at hn
  exact (bne_iff_ne.mp h) (Int.cast_eq_zero.mp hn.symm)

theorem orthogonal {xs ys zs : List V4} (h : orthOK xs ys zs = true) :
    OrthogonalFamily (fam xs) (fam ys) (fam zs) := by
  simp only [orthOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  constructor
  · intro i
    obtain ⟨⟨⟨x, y⟩, z⟩, _⟩ := h i.val i.isLt
    exact ⟨vec_ne x, vec_ne y, vec_ne z⟩
  · intro i j hij
    have e := ((h i.val i.isLt).2 j.val j.isLt).resolve_left (fun eq => hij (Fin.ext eq))
    rw [factor_ip]
    simp only [fam, single_int, ← Int.cast_mul, e, Int.cast_zero]

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
end

/- Lower -/

noncomputable section
namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

variable {n : ℕ}

def Cut (a b c : Fin n → Party) : Prop :=
  ∀ u : Party, u ≠ 0 → ∀ w : TwoParty, w ≠ 0 →
    ∃ i, pairing u (a i) w (b i) (c i) ≠ 0

def Family (a b c : Fin n → Party) : Prop :=
  (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
  (∀ i j, i ≠ j →
    (∑ x, ∑ y, ∑ z, star (prodVec (a i) (b i) (c i) x y z) *
      prodVec (a j) (b j) (c j) x y z) = 0) ∧
  Cut a b c ∧ Cut b c a ∧ Cut c a b

open scoped Classical in
def active (a : Fin n → Party) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => ip (a i) (a j) ≠ 0

theorem mem_active (a : Fin n → Party) (i j : Fin n) :
    j ∈ active a i ↔ ip (a i) (a j) ≠ 0 := by
  simp [active]

def testMap (b c : Fin n → Party) (s : Finset (Fin n)) :
    TwoParty →ₗ[ℂ] (↥s → ℂ) where
  toFun x j := ∑ p, x p * (b j.val p.1 * c j.val p.2)
  map_add' x y := by
    funext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' k x := by
    funext j
    simp [Finset.mul_sum, mul_assoc]

theorem active_large {a b c : Fin n → Party} (h : Cut a b c) (i : Fin n)
    (hi : a i ≠ 0) : 16 ≤ (active a i).card := by
  have inj : Function.Injective (testMap b c (active a i)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    by_contra hn
    obtain ⟨j, hj⟩ := h (a i) hi (star w) (by simpa using hn)
    unfold pairing at hj
    have hj' : j ∈ active a i :=
      (mem_active a i j).mpr (left_ne_zero_of_mul hj)
    have he := congrFun hw ⟨j, hj'⟩
    apply (right_ne_zero_of_mul hj)
    simpa [ip2, testMap] using he
  have hdim := LinearMap.finrank_le_finrank_of_injective inj
  simpa [TwoParty, Module.finrank_pi, Fintype.card_prod] using hdim

/-- Each cut needs at least 16 active rows, and at most one row is active
in all three cuts. Thus 48 ≤ 2n+1. -/
theorem lower_bound {a b c : Fin n → Party} (h : Family a b c) : 24 ≤ n := by
  obtain ⟨hnz, ho, ha, hb, hc⟩ := h
  obtain ⟨i, _⟩ := ha 1 one_ne_zero 1 one_ne_zero
  have sa := active_large ha i (hnz i).1
  have sb := active_large hb i (hnz i).2.1
  have sc := active_large hc i (hnz i).2.2
  have hsub : active a i ∩ active b i ∩ active c i ⊆ {i} := by
    intro j hj
    simp only [Finset.mem_inter, mem_active] at hj
    rw [Finset.mem_singleton]
    by_contra hji
    have hh := ho i j (Ne.symm hji)
    rw [factor_ip] at hh
    exact mul_ne_zero (mul_ne_zero hj.1.1 hj.1.2) hj.2 hh
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hcard
  have h₁ := Finset.card_union_add_card_inter (active a i) (active b i)
  have h₂ := Finset.card_union_add_card_inter (active a i ∩ active b i) (active c i)
  have hu := Finset.card_le_univ (active a i ∪ active b i)
  have hv := Finset.card_le_univ ((active a i ∩ active b i) ∪ active c i)
  rw [Fintype.card_fin] at hu hv
  omega

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
end

/- Data -/

namespace GUPB

def A : List V4 :=
  [⟨1, 0, 0, 0⟩,
   ⟨0, 5, -2, 5⟩,
   ⟨1, 0, 1, -2⟩,
   ⟨2, 1, -2, 0⟩,
   ⟨0, 0, 0, 1⟩,
   ⟨5, -2, -5, 0⟩,
   ⟨5, 0, 5, 2⟩,
   ⟨0, 1, 0, 0⟩,
   ⟨2, -4, 0, -5⟩,
   ⟨5, 0, -1, 2⟩,
   ⟨2, 5, 0, -5⟩,
   ⟨0, 0, 1, 0⟩,
   ⟨0, 0, 2, 1⟩,
   ⟨1, -12, -5, 10⟩,
   ⟨4, 2, 5, 0⟩,
   ⟨0, 5, -2, -1⟩,
   ⟨1, -2, 0, 0⟩,
   ⟨10, 5, 8, 9⟩,
   ⟨12, 1, -10, -5⟩,
   ⟨0, 0, 1, -2⟩,
   ⟨0, 1, 2, 1⟩,
   ⟨1, -2, 0, 2⟩,
   ⟨5, -10, 9, -8⟩,
   ⟨2, 1, 0, 0⟩]

def B : List V4 :=
  [⟨1, 0, 0, 0⟩,
   ⟨1, 0, 0, 0⟩,
   ⟨0, 1, 0, 0⟩,
   ⟨0, 1, 0, 0⟩,
   ⟨3, 4, 4, -4⟩,
   ⟨3, 4, 4, -4⟩,
   ⟨1, -1, 0, 2⟩,
   ⟨1, -1, 0, 2⟩,
   ⟨0, 1, 1, 2⟩,
   ⟨0, 1, 1, 2⟩,
   ⟨1, 0, 1, -2⟩,
   ⟨1, 0, 1, -2⟩,
   ⟨4, -3, 4, 4⟩,
   ⟨4, -3, 4, 4⟩,
   ⟨2, 4, 0, 1⟩,
   ⟨2, 4, 0, 1⟩,
   ⟨0, 2, -4, 1⟩,
   ⟨0, 2, -4, 1⟩,
   ⟨4, 0, -2, 1⟩,
   ⟨4, 0, -2, 1⟩,
   ⟨4, -4, -3, -4⟩,
   ⟨4, -4, -3, -4⟩,
   ⟨0, 0, 1, 0⟩,
   ⟨0, 0, 1, 0⟩]

def C : List V4 :=
  [⟨0, 1, -1, 1⟩,
   ⟨2, -1, -2, -5⟩,
   ⟨1, -2, 0, 0⟩,
   ⟨2, -1, 1, 1⟩,
   ⟨0, 0, 5, -2⟩,
   ⟨3, 1, -2, -3⟩,
   ⟨6, 3, -2, -5⟩,
   ⟨0, 1, 2, -1⟩,
   ⟨0, 0, 1, 2⟩,
   ⟨1, 2, -4, 4⟩,
   ⟨1, 0, 0, 0⟩,
   ⟨4, -4, 1, 2⟩,
   ⟨1, -1, -6, 3⟩,
   ⟨2, 1, -2, -3⟩,
   ⟨2, 1, 2, 1⟩,
   ⟨1, 2, 0, 0⟩,
   ⟨0, 0, 3, -2⟩,
   ⟨4, 1, -2, -5⟩,
   ⟨2, -1, 2, 3⟩,
   ⟨1, -1, -1, 1⟩,
   ⟨1, 1, -2, 1⟩,
   ⟨0, 0, 1, 1⟩,
   ⟨1, 1, 0, 0⟩,
   ⟨0, 2, 1, 0⟩]

end GUPB

/- CutA -/

-- Finite certificates checked by the kernel.
namespace GUPB
open Plan

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def basesA : Bases :=
  [[6, 0, 4, 11, 9, 2, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23],
   [1, 5, 7, 10, 3, 13, 8, 14, 15, 16, 17, 18, 20, 21, 22, 23],
   [1, 0, 4, 6, 2, 10, 8, 11, 13, 14, 16, 18, 19, 21, 22, 23],
   [5, 0, 6, 10, 3, 9, 8, 2, 13, 14, 16, 17, 18, 21, 22, 23],
   [1, 6, 4, 7, 3, 10, 8, 11, 12, 13, 15, 16, 18, 21, 22, 23],
   [1, 0, 5, 7, 3, 9, 10, 11, 12, 15, 17, 18, 19, 20, 22, 23],
   [1, 7, 4, 11, 2, 9, 8, 3, 12, 15, 16, 17, 19, 20, 22, 23],
   [5, 0, 6, 7, 2, 9, 10, 11, 12, 13, 14, 17, 19, 20, 22, 23],
   [5, 0, 7, 11, 9, 3, 8, 12, 13, 14, 16, 18, 19, 20, 21, 23],
   [1, 0, 4, 6, 3, 7, 8, 9, 11, 12, 14, 17, 19, 20, 21, 23],
   [5, 0, 4, 7, 2, 9, 10, 11, 13, 14, 15, 16, 19, 20, 21, 23],
   [1, 0, 4, 5, 3, 6, 9, 11, 13, 14, 16, 17, 18, 19, 21, 23],
   [10, 7, 4, 0, 2, 3, 8, 12, 14, 13, 15, 16, 18, 19, 21, 23],
   [1, 5, 4, 6, 3, 7, 8, 11, 12, 13, 14, 16, 17, 18, 20, 23],
   [1, 0, 5, 6, 2, 3, 7, 9, 10, 13, 23, 15, 17, 18, 20, 14],
   [5, 0, 4, 7, 2, 3, 8, 9, 10, 11, 12, 15, 16, 18, 20, 23],
   [1, 6, 4, 10, 9, 2, 8, 12, 13, 15, 17, 18, 19, 20, 21, 22],
   [1, 5, 4, 6, 3, 10, 8, 11, 12, 14, 15, 17, 18, 20, 21, 22],
   [1, 0, 5, 6, 2, 7, 8, 9, 10, 13, 15, 16, 18, 20, 21, 22],
   [5, 0, 4, 6, 2, 7, 9, 10, 12, 13, 15, 16, 17, 19, 21, 22],
   [1, 5, 4, 6, 2, 3, 8, 9, 10, 11, 13, 14, 17, 19, 21, 22],
   [1, 0, 4, 6, 2, 3, 7, 8, 11, 22, 14, 15, 16, 19, 21, 12],
   [1, 0, 4, 5, 2, 7, 8, 10, 12, 15, 16, 17, 18, 19, 20, 22],
   [1, 5, 6, 11, 3, 9, 2, 12, 13, 14, 15, 17, 18, 19, 20, 22],
   [5, 6, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23],
   [1, 0, 6, 7, 2, 3, 8, 9, 14, 17, 16, 15, 20, 21, 22, 23],
   [1, 0, 4, 5, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 22, 23],
   [1, 0, 6, 7, 2, 3, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23],
   [1, 0, 4, 5, 6, 7, 8, 9, 12, 13, 16, 17, 18, 19, 20, 21],
   [5, 10, 4, 11, 9, 3, 8, 2, 12, 13, 14, 15, 18, 19, 20, 21],
   [1, 0, 11, 12, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [1, 0, 4, 5, 2, 3, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23],
   [6, 7, 10, 11, 9, 2, 3, 13, 16, 17, 18, 19, 20, 21, 22, 23],
   [5, 0, 7, 10, 3, 2, 8, 12, 14, 17, 18, 19, 20, 21, 22, 23],
   [5, 0, 4, 6, 7, 9, 8, 10, 14, 15, 18, 19, 20, 21, 22, 23],
   [1, 5, 4, 6, 2, 9, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23],
   [1, 0, 5, 7, 3, 10, 8, 12, 13, 14, 17, 19, 20, 21, 22, 23],
   [1, 0, 4, 5, 2, 3, 6, 9, 10, 11, 12, 13, 20, 21, 22, 23],
   [1, 0, 4, 6, 2, 9, 8, 11, 12, 13, 15, 16, 18, 20, 22, 23],
   [5, 7, 12, 13, 9, 3, 8, 14, 15, 16, 17, 18, 19, 21, 22, 23],
   [6, 0, 4, 7, 3, 9, 8, 10, 12, 14, 15, 17, 18, 19, 22, 23],
   [5, 6, 4, 7, 2, 9, 8, 13, 14, 15, 16, 18, 19, 20, 22, 23],
   [1, 6, 4, 11, 9, 2, 8, 12, 13, 14, 15, 16, 17, 18, 19, 23],
   [1, 6, 4, 7, 2, 3, 10, 11, 15, 16, 17, 18, 19, 20, 21, 23],
   [1, 0, 4, 6, 2, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 23],
   [5, 0, 7, 10, 3, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22],
   [5, 0, 6, 7, 3, 2, 8, 10, 11, 14, 16, 17, 18, 19, 20, 21],
   [1, 0, 5, 7, 3, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 22],
   [1, 0, 4, 5, 2, 3, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17],
   [5, 10, 11, 12, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [5, 0, 6, 12, 13, 14, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [1, 7, 4, 13, 9, 3, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [5, 6, 11, 7, 2, 14, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [5, 6, 10, 12, 9, 2, 3, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [5, 0, 6, 11, 3, 13, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [1, 7, 4, 10, 9, 2, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23],
   [12, 7, 4, 0, 2, 13, 8, 14, 15, 17, 18, 19, 20, 21, 22, 23],
   [11, 7, 4, 0, 2, 3, 8, 13, 15, 17, 18, 19, 20, 21, 22, 23],
   [1, 5, 6, 10, 9, 3, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23],
   [1, 5, 4, 6, 2, 3, 7, 8, 9, 12, 14, 19, 20, 21, 22, 23],
   [1, 5, 10, 12, 3, 13, 8, 14, 15, 16, 17, 19, 20, 21, 22, 23],
   [1, 0, 5, 6, 3, 7, 8, 10, 11, 13, 15, 16, 19, 21, 22, 23],
   [11, 0, 4, 13, 2, 12, 9, 14, 15, 16, 17, 18, 20, 21, 22, 23],
   [1, 0, 4, 7, 2, 9, 10, 11, 12, 14, 17, 18, 20, 21, 22, 23],
   [5, 0, 6, 7, 9, 11, 8, 12, 13, 14, 15, 17, 18, 21, 22, 23],
   [1, 5, 7, 10, 9, 2, 11, 12, 14, 15, 17, 18, 19, 21, 22, 23],
   [1, 0, 4, 5, 2, 6, 7, 8, 9, 11, 12, 15, 17, 18, 21, 23],
   [5, 0, 4, 6, 10, 13, 8, 14, 15, 16, 17, 18, 19, 20, 22, 23],
   [1, 0, 4, 6, 3, 7, 8, 9, 10, 13, 14, 16, 19, 20, 22, 23],
   [1, 6, 7, 10, 2, 11, 8, 12, 13, 14, 15, 16, 17, 19, 20, 23],
   [1, 5, 6, 10, 3, 2, 8, 12, 15, 16, 17, 18, 19, 20, 21, 23],
   [1, 0, 5, 6, 2, 3, 7, 8, 10, 12, 13, 15, 17, 19, 21, 23],
   [11, 7, 0, 12, 3, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22],
   [1, 0, 4, 7, 3, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22],
   [6, 0, 4, 7, 3, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22],
   [6, 0, 4, 7, 2, 3, 8, 9, 11, 12, 13, 14, 16, 18, 20, 22],
   [6, 7, 10, 11, 9, 12, 8, 13, 14, 15, 16, 17, 18, 19, 20, 21]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def planA : Plan :=
  (ask 23 (ask 7 (ask 1 (leaf 29)
    (ask 2 (leaf 17) (ask 3 (leaf 16) (ask 4 (leaf 23) (ask 5 (leaf 16)
    (ask 6 (leaf 29) (ask 8 (leaf 23) (ask 9 (leaf 17) (ask 10 (leaf 23)
    (ask 11 (leaf 16) (ask 12 (leaf 20) (ask 13 (leaf 17) (ask 14 (leaf 16)
    (ask 15 (leaf 20) (ask 17 (leaf 29) (ask 18 (leaf 20) (ask 19 (leaf 17)
    (ask 20 (leaf 20) (ask 21 (leaf 23) (leaf 29)))))))))))))))))))) (ask 9 (ask 0 (leaf 17) (ask 3 (leaf 22) (ask 5 (leaf 21) (ask 8 (leaf 45)
    (ask 10 (leaf 21) (ask 11 (leaf 22) (ask 12 (leaf 46) (ask 14 (leaf 22)
    (ask 15 (leaf 46) (ask 16 (leaf 17) (ask 17 (leaf 21) (ask 18 (leaf 21)
    (ask 19 (leaf 17) (ask 20 (leaf 21) (ask 21 (leaf 22) (ask 22 (leaf 46)
    (leaf 45)))))))))))))))))
    (ask 11 (ask 0 (leaf 16) (ask 1 (leaf 19) (ask 2 (leaf 28)
    (ask 4 (leaf 18) (ask 5 (leaf 16) (ask 6 (leaf 22) (ask 8 (leaf 19)
    (ask 10 (leaf 28) (ask 12 (leaf 18) (ask 13 (leaf 22) (ask 15 (leaf 28)
    (ask 16 (leaf 16) (ask 17 (leaf 18) (ask 18 (leaf 19) (ask 19 (leaf 18)
    (ask 20 (leaf 19) (ask 21 (leaf 22) (leaf 28)))))))))))))))))) (ask 12 (ask 0 (leaf 20) (ask 1 (leaf 46)
    (ask 2 (leaf 73) (ask 3 (leaf 18) (ask 5 (leaf 73) (ask 6 (leaf 73)
    (ask 10 (leaf 73) (ask 13 (leaf 46) (ask 14 (leaf 18) (ask 16 (leaf 20)
    (ask 17 (leaf 18) (ask 21 (leaf 48) (ask 4 (leaf 18) (ask 8 (leaf 48)
    (ask 18 (leaf 20) (ask 19 (leaf 18) (ask 20 (leaf 20) (leaf 46)))))))))))))))))) (ask 13 (ask 0 (leaf 17)
    (ask 3 (leaf 22) (ask 5 (leaf 21) (ask 8 (leaf 45) (ask 10 (leaf 21)
    (ask 14 (leaf 22) (ask 15 (leaf 46) (ask 16 (leaf 17) (ask 17 (leaf 21)
    (ask 18 (leaf 21) (ask 19 (leaf 17) (ask 20 (leaf 21) (ask 21 (leaf 22)
    (ask 22 (leaf 46) (leaf 45))))))))))))))) (ask 14 (ask 0 (leaf 16) (ask 1 (leaf 19) (ask 2 (leaf 28) (ask 4 (leaf 18)
    (ask 5 (leaf 16) (ask 6 (leaf 22) (ask 8 (leaf 19) (ask 10 (leaf 28)
    (ask 15 (leaf 28) (ask 16 (leaf 16) (ask 17 (leaf 18) (ask 18 (leaf 19)
    (ask 19 (leaf 18) (ask 20 (leaf 19) (ask 21 (leaf 22) (leaf 28))))))))))))))))
    (ask 16 (ask 1 (leaf 29) (ask 2 (leaf 17) (ask 3 (leaf 16)
    (ask 4 (leaf 23) (ask 5 (leaf 16) (ask 6 (leaf 29) (ask 8 (leaf 23)
    (ask 10 (leaf 23) (ask 15 (leaf 20) (ask 17 (leaf 29) (ask 18 (leaf 20)
    (ask 19 (leaf 17) (ask 20 (leaf 20) (ask 21 (leaf 23) (leaf 29))))))))))))))) (ask 17 (ask 0 (leaf 29) (ask 2 (leaf 74)
    (ask 3 (leaf 18) (ask 4 (leaf 18) (ask 6 (leaf 29) (ask 8 (leaf 74)
    (ask 18 (leaf 21) (ask 20 (leaf 21) (ask 21 (leaf 75) (ask 22 (leaf 29)
    (leaf 75))))))))))) (ask 18 (ask 0 (leaf 20)
    (ask 1 (leaf 19) (ask 2 (leaf 47) (ask 3 (leaf 19) (ask 4 (leaf 47)
    (ask 5 (leaf 21) (ask 6 (leaf 47) (ask 10 (leaf 21) (ask 15 (leaf 20)
    (leaf 48)))))))))) (ask 20 (ask 0 (leaf 20) (ask 1 (leaf 19) (ask 2 (leaf 47) (ask 3 (leaf 19)
    (ask 4 (leaf 47) (ask 5 (leaf 21) (ask 6 (leaf 47) (ask 10 (leaf 21)
    (ask 15 (leaf 20) (leaf 48))))))))))
    (ask 21 (ask 0 (leaf 23) (ask 1 (leaf 75) (ask 2 (leaf 47)
    (ask 3 (leaf 22) (ask 5 (leaf 75) (ask 15 (leaf 75) (ask 22 (leaf 48)
    (ask 4 (leaf 23) (ask 6 (leaf 22) (ask 8 (leaf 23) (leaf 75))))))))))) (ask 22 (ask 5 (leaf 76) (ask 6 (leaf 29)
    (ask 8 (leaf 48) (ask 10 (leaf 28) (ask 19 (leaf 48) (ask 0 (leaf 29)
    (ask 2 (leaf 28) (ask 3 (leaf 28) (leaf 46))))))))) (ask 0 (ask 6 (leaf 29)
    (ask 8 (leaf 23) (ask 10 (leaf 23) (ask 15 (leaf 20) (ask 19 (leaf 17)
    (leaf 76)))))) (ask 3 (ask 6 (leaf 22) (ask 8 (leaf 19) (ask 10 (leaf 28) (ask 15 (leaf 28)
    (ask 19 (leaf 18) (leaf 76))))))
    (ask 6 (ask 15 (leaf 73) (ask 19 (leaf 47) (leaf 72))) (ask 10 (ask 19 (leaf 75) (ask 1 (leaf 72)
    (ask 4 (leaf 23) (leaf 73)))) (ask 15 (ask 4 (leaf 46)
    (leaf 74)) (ask 19 (ask 1 (leaf 74) (ask 4 (leaf 18) (leaf 74)))
    (leaf 72))))))))))))))))))) (ask 22 (ask 6 (ask 0 (leaf 29) (ask 2 (leaf 8) (ask 3 (leaf 10) (ask 4 (leaf 8)
    (ask 5 (leaf 12) (ask 7 (leaf 29) (ask 8 (leaf 10) (ask 9 (leaf 12)
    (ask 10 (leaf 8) (ask 11 (leaf 12) (ask 12 (leaf 10) (ask 13 (leaf 15)
    (ask 14 (leaf 15) (ask 15 (leaf 8) (ask 16 (leaf 29) (ask 18 (leaf 10)
    (ask 19 (leaf 15) (ask 20 (leaf 12) (leaf 15)))))))))))))))))))
    (ask 7 (ask 1 (leaf 29) (ask 2 (leaf 11) (ask 4 (leaf 70)
    (ask 8 (leaf 11) (ask 9 (leaf 70) (ask 11 (leaf 70) (ask 12 (leaf 11)
    (ask 13 (leaf 70) (ask 14 (leaf 70) (ask 15 (leaf 11) (ask 16 (leaf 29)
    (ask 17 (leaf 29) (ask 18 (leaf 44) (ask 19 (leaf 44) (leaf 42))))))))))))))) (ask 8 (ask 0 (leaf 43) (ask 1 (leaf 10)
    (ask 2 (leaf 11) (ask 3 (leaf 10) (ask 4 (leaf 14) (ask 5 (leaf 43)
    (ask 9 (leaf 43) (ask 10 (leaf 11) (ask 11 (leaf 14) (ask 13 (leaf 43)
    (ask 14 (leaf 43) (ask 15 (leaf 11) (ask 16 (leaf 14) (ask 17 (leaf 10)
    (leaf 48))))))))))))))) (ask 11 (ask 0 (leaf 70)
    (ask 1 (leaf 12) (ask 2 (leaf 28) (ask 3 (leaf 28) (ask 5 (leaf 12)
    (ask 10 (leaf 28) (ask 12 (leaf 14) (ask 13 (leaf 70) (ask 15 (leaf 28)
    (ask 17 (leaf 12) (ask 18 (leaf 71) (ask 19 (leaf 14) (ask 21 (leaf 14)
    (leaf 71)))))))))))))) (ask 16 (ask 0 (leaf 29) (ask 1 (leaf 29) (ask 2 (leaf 9) (ask 3 (leaf 66)
    (ask 5 (leaf 9) (ask 9 (leaf 71) (ask 12 (leaf 14) (ask 15 (leaf 9)
    (ask 17 (leaf 29) (ask 21 (leaf 14) (ask 4 (leaf 14) (ask 10 (leaf 9)
    (ask 13 (leaf 9) (ask 14 (leaf 66) (ask 18 (leaf 9) (leaf 66))))))))))))))))
    (ask 17 (ask 0 (leaf 29) (ask 2 (leaf 8) (ask 3 (leaf 10)
    (ask 4 (leaf 8) (ask 5 (leaf 12) (ask 9 (leaf 12) (ask 10 (leaf 8)
    (ask 12 (leaf 10) (ask 13 (leaf 15) (ask 14 (leaf 15) (ask 15 (leaf 8)
    (ask 18 (leaf 10) (ask 19 (leaf 15) (ask 20 (leaf 12) (leaf 15))))))))))))))) (ask 2 (ask 9 (leaf 13) (ask 12 (leaf 11)
    (ask 13 (leaf 9) (ask 14 (leaf 28) (ask 18 (leaf 9) (ask 19 (leaf 13)
    (ask 20 (leaf 11) (ask 21 (leaf 13) (ask 0 (leaf 13) (ask 1 (leaf 8)
    (ask 3 (leaf 28) (ask 4 (leaf 8) (leaf 9))))))))))))) (ask 12 (ask 0 (leaf 43)
    (ask 3 (leaf 10) (ask 5 (leaf 43) (ask 10 (leaf 11) (ask 14 (leaf 43)
    (ask 1 (leaf 10) (ask 4 (leaf 14) (ask 9 (leaf 43) (ask 13 (leaf 43)
    (ask 15 (leaf 11) (leaf 48))))))))))) (ask 13 (ask 3 (leaf 66) (ask 18 (leaf 9) (ask 20 (leaf 66) (ask 21 (leaf 15)
    (ask 0 (leaf 43) (ask 1 (leaf 15) (ask 4 (leaf 46) (ask 5 (leaf 9)
    (ask 10 (leaf 9) (ask 15 (leaf 9) (ask 19 (leaf 15) (leaf 43))))))))))))
    (ask 14 (ask 1 (leaf 15) (ask 5 (leaf 43) (ask 15 (leaf 28)
    (ask 18 (leaf 71) (ask 21 (leaf 15) (ask 0 (leaf 43) (ask 3 (leaf 28)
    (ask 4 (leaf 70) (ask 10 (leaf 28) (ask 19 (leaf 15) (leaf 71))))))))))) (ask 15 (ask 0 (leaf 13) (ask 3 (leaf 28)
    (ask 5 (leaf 9) (ask 18 (leaf 9) (ask 19 (leaf 13) (ask 20 (leaf 11)
    (ask 21 (leaf 13) (ask 1 (leaf 8) (ask 4 (leaf 8) (leaf 13)))))))))) (ask 18 (ask 0 (leaf 69)
    (ask 1 (leaf 10) (ask 10 (leaf 9) (ask 4 (leaf 69) (ask 9 (leaf 69)
    (leaf 44)))))) (ask 19 (ask 0 (leaf 13) (ask 1 (leaf 15) (ask 4 (leaf 14) (ask 5 (leaf 44)
    (ask 9 (leaf 13) (ask 3 (leaf 44) (ask 10 (leaf 13) (leaf 44))))))))
    (ask 0 (ask 20 (leaf 42) (ask 1 (leaf 29) (ask 10 (leaf 13)
    (leaf 69)))) (ask 1 (ask 10 (leaf 8) (ask 20 (leaf 12)
    (ask 21 (leaf 15) (ask 3 (leaf 10) (ask 5 (leaf 12) (leaf 46)))))) (ask 3 (ask 9 (leaf 69)
    (ask 4 (leaf 69) (leaf 42))) (ask 4 (ask 10 (leaf 8) (ask 20 (leaf 71) (leaf 69)))
    (ask 5 (ask 10 (leaf 9) (ask 9 (leaf 12) (leaf 42))) (ask 9 (ask 10 (leaf 13) (ask 20 (leaf 12)
    (leaf 13))) (leaf 42)))))))))))))))))))) (ask 17 (ask 4 (ask 0 (leaf 58) (ask 1 (leaf 8) (ask 3 (leaf 18)
    (ask 5 (leaf 27) (ask 6 (leaf 8) (ask 7 (leaf 58) (ask 10 (leaf 8)
    (ask 13 (leaf 58) (ask 15 (leaf 8) (ask 16 (leaf 27) (ask 18 (leaf 61)
    (ask 19 (leaf 18) (ask 21 (leaf 27) (ask 8 (leaf 27) (ask 9 (leaf 27)
    (ask 11 (leaf 18) (leaf 61))))))))))))))))) (ask 6 (ask 0 (leaf 29) (ask 2 (leaf 8)
    (ask 3 (leaf 10) (ask 5 (leaf 12) (ask 7 (leaf 29) (ask 8 (leaf 10)
    (ask 9 (leaf 12) (ask 10 (leaf 8) (ask 11 (leaf 12) (ask 12 (leaf 10)
    (ask 13 (leaf 15) (ask 14 (leaf 15) (ask 15 (leaf 8) (ask 16 (leaf 29)
    (ask 18 (leaf 10) (ask 19 (leaf 15) (ask 20 (leaf 12) (leaf 15)))))))))))))))))) (ask 13 (ask 3 (leaf 34)
    (ask 5 (leaf 21) (ask 7 (leaf 58) (ask 8 (leaf 58) (ask 9 (leaf 21)
    (ask 12 (leaf 34) (ask 14 (leaf 15) (ask 15 (leaf 59) (ask 19 (leaf 15)
    (ask 20 (leaf 21) (ask 21 (leaf 15) (ask 0 (leaf 58) (ask 1 (leaf 15)
    (ask 2 (leaf 34) (leaf 59))))))))))))))) (ask 16 (ask 2 (leaf 34) (ask 3 (leaf 34) (ask 5 (leaf 27) (ask 9 (leaf 27)
    (ask 10 (leaf 59) (ask 12 (leaf 34) (ask 14 (leaf 37) (ask 19 (leaf 37)
    (ask 20 (leaf 27) (ask 21 (leaf 27) (ask 0 (leaf 29) (ask 1 (leaf 29)
    (ask 7 (leaf 29) (ask 8 (leaf 27) (leaf 59)))))))))))))))
    (ask 0 (ask 5 (leaf 4) (ask 9 (leaf 4) (ask 14 (leaf 4)
    (ask 15 (leaf 59) (ask 18 (leaf 59) (ask 20 (leaf 4) (ask 21 (leaf 41)
    (ask 1 (leaf 29) (ask 2 (leaf 4) (ask 3 (leaf 35) (ask 8 (leaf 35)
    (ask 12 (leaf 35) (ask 19 (leaf 4) (ask 7 (leaf 29) (leaf 41))))))))))))))) (ask 7 (ask 1 (leaf 29) (ask 2 (leaf 58)
    (ask 9 (leaf 2) (ask 11 (leaf 58) (ask 18 (leaf 37) (ask 20 (leaf 2)
    (ask 21 (leaf 38) (ask 5 (leaf 2) (ask 10 (leaf 35) (ask 12 (leaf 2)
    (ask 14 (leaf 37) (ask 15 (leaf 2) (leaf 35))))))))))))) (ask 8 (ask 9 (leaf 27)
    (ask 10 (leaf 35) (ask 11 (leaf 58) (ask 14 (leaf 37) (ask 20 (leaf 27)
    (ask 21 (leaf 27) (ask 1 (leaf 10) (ask 2 (leaf 58) (ask 3 (leaf 10)
    (ask 5 (leaf 27) (ask 12 (leaf 10) (leaf 37)))))))))))) (ask 9 (ask 1 (leaf 12) (ask 3 (leaf 2) (ask 10 (leaf 21) (ask 11 (leaf 12)
    (ask 15 (leaf 2) (ask 19 (leaf 4) (ask 21 (leaf 27) (ask 2 (leaf 4)
    (ask 12 (leaf 2) (ask 14 (leaf 4) (leaf 21)))))))))))
    (ask 14 (ask 1 (leaf 15) (ask 10 (leaf 38) (ask 11 (leaf 18)
    (ask 15 (leaf 37) (ask 2 (leaf 4) (ask 3 (leaf 18) (ask 5 (leaf 4)
    (ask 12 (leaf 18) (ask 18 (leaf 37) (ask 20 (leaf 4) (leaf 15))))))))))) (ask 18 (ask 1 (leaf 10) (ask 3 (leaf 10)
    (ask 19 (leaf 37) (ask 21 (leaf 68) (ask 2 (leaf 61) (ask 5 (leaf 21)
    (ask 10 (leaf 21) (ask 11 (leaf 59) (ask 20 (leaf 21) (leaf 68)))))))))) (ask 20 (ask 1 (leaf 12)
    (ask 3 (leaf 2) (ask 10 (leaf 21) (ask 11 (leaf 12) (ask 15 (leaf 2)
    (ask 19 (leaf 4) (ask 21 (leaf 27) (ask 2 (leaf 4) (leaf 2))))))))) (ask 21 (ask 2 (leaf 68) (ask 3 (leaf 41) (ask 11 (leaf 41) (ask 12 (leaf 41)
    (leaf 75)))))
    (ask 2 (ask 3 (leaf 34) (ask 10 (leaf 8) (ask 19 (leaf 4)
    (ask 1 (leaf 8) (leaf 68))))) (ask 3 (ask 15 (leaf 2) (ask 5 (leaf 2)
    (ask 1 (leaf 10) (ask 10 (leaf 35) (leaf 18))))) (ask 10 (ask 11 (leaf 41)
    (ask 12 (leaf 35) (leaf 75))) (ask 11 (ask 19 (leaf 18) (ask 5 (leaf 12) (ask 15 (leaf 59) (leaf 34))))
    (ask 15 (ask 12 (leaf 2) (leaf 74)) (ask 12 (ask 5 (leaf 2) (ask 19 (leaf 18)
    (leaf 10))) (leaf 74)))))))))))))))))))
    (ask 18 (ask 1 (ask 0 (leaf 24) (ask 2 (leaf 24)
    (ask 4 (leaf 7) (ask 5 (leaf 0) (ask 6 (leaf 10) (ask 7 (leaf 0)
    (ask 9 (leaf 24) (ask 10 (leaf 0) (ask 11 (leaf 19) (ask 12 (leaf 10)
    (ask 13 (leaf 0) (ask 14 (leaf 19) (ask 15 (leaf 7) (ask 16 (leaf 7)
    (ask 19 (leaf 24) (ask 20 (leaf 19) (leaf 7))))))))))))))))) (ask 6 (ask 3 (leaf 10)
    (ask 5 (leaf 6) (ask 7 (leaf 60) (ask 8 (leaf 10) (ask 10 (leaf 6)
    (ask 12 (leaf 10) (ask 13 (leaf 6) (ask 14 (leaf 6) (ask 15 (leaf 36)
    (ask 16 (leaf 36) (ask 19 (leaf 47) (ask 20 (leaf 47) (ask 0 (leaf 6)
    (ask 9 (leaf 36) (ask 11 (leaf 36) (leaf 47)))))))))))))))) (ask 7 (ask 2 (leaf 60) (ask 4 (leaf 60) (ask 9 (leaf 60) (ask 10 (leaf 0)
    (ask 11 (leaf 60) (ask 12 (leaf 20) (ask 13 (leaf 0) (ask 14 (leaf 37)
    (ask 21 (leaf 44) (ask 0 (leaf 20) (ask 3 (leaf 0) (ask 5 (leaf 0)
    (ask 8 (leaf 0) (ask 15 (leaf 20) (ask 16 (leaf 20) (leaf 44))))))))))))))))
    (ask 14 (ask 0 (leaf 6) (ask 2 (leaf 61) (ask 3 (leaf 19)
    (ask 5 (leaf 6) (ask 10 (leaf 6) (ask 12 (leaf 61) (ask 13 (leaf 6)
    (ask 15 (leaf 37) (ask 19 (leaf 37) (ask 21 (leaf 6) (ask 4 (leaf 61)
    (ask 8 (leaf 19) (leaf 71))))))))))))) (ask 0 (ask 8 (leaf 24) (ask 12 (leaf 20)
    (ask 19 (leaf 24) (ask 20 (leaf 20) (ask 2 (leaf 24) (ask 3 (leaf 24)
    (ask 4 (leaf 60) (ask 5 (leaf 6) (ask 10 (leaf 6) (ask 11 (leaf 59)
    (ask 13 (leaf 6) (ask 15 (leaf 20) (ask 16 (leaf 20) (leaf 69)))))))))))))) (ask 10 (ask 2 (leaf 9)
    (ask 3 (leaf 0) (ask 4 (leaf 25) (ask 8 (leaf 0) (ask 9 (leaf 21)
    (ask 12 (leaf 25) (ask 19 (leaf 25) (ask 20 (leaf 21) (ask 21 (leaf 6)
    (ask 11 (leaf 25) (leaf 9))))))))))) (ask 12 (ask 3 (leaf 10) (ask 9 (leaf 61) (ask 13 (leaf 25) (ask 16 (leaf 20)
    (ask 2 (leaf 61) (ask 4 (leaf 25) (ask 5 (leaf 25) (ask 8 (leaf 10)
    (ask 11 (leaf 25) (ask 15 (leaf 20) (leaf 48)))))))))))
    (ask 13 (ask 2 (leaf 9) (ask 3 (leaf 0) (ask 4 (leaf 25)
    (ask 8 (leaf 0) (ask 9 (leaf 21) (ask 19 (leaf 25) (ask 20 (leaf 21)
    (ask 21 (leaf 6) (ask 11 (leaf 25) (leaf 9)))))))))) (ask 19 (ask 9 (leaf 24) (ask 11 (leaf 25)
    (ask 15 (leaf 37) (ask 16 (leaf 37) (ask 2 (leaf 24) (ask 3 (leaf 24)
    (ask 4 (leaf 25) (ask 5 (leaf 25) (leaf 48))))))))) (ask 2 (ask 3 (leaf 24)
    (ask 8 (leaf 24) (ask 5 (leaf 9) (ask 16 (leaf 9) (ask 20 (leaf 47)
    (ask 21 (leaf 47) (leaf 36))))))) (ask 3 (ask 11 (leaf 19) (ask 15 (leaf 7) (ask 16 (leaf 7) (ask 4 (leaf 7)
    (ask 9 (leaf 24) (ask 20 (leaf 19) (ask 5 (leaf 0) (leaf 7))))))))
    (ask 8 (ask 4 (leaf 7) (ask 5 (leaf 0) (ask 9 (leaf 24)
    (ask 11 (leaf 19) (ask 15 (leaf 7) (ask 16 (leaf 7) (leaf 48))))))) (ask 9 (ask 15 (leaf 36) (ask 21 (leaf 69)
    (ask 5 (leaf 21) (leaf 71)))) (ask 11 (ask 21 (leaf 68)
    (ask 5 (leaf 25) (ask 20 (leaf 19) (leaf 36)))) (ask 15 (ask 20 (leaf 20) (ask 4 (leaf 7) (ask 5 (leaf 9) (leaf 7))))
    (ask 16 (ask 5 (leaf 9) (ask 21 (leaf 7) (leaf 71))) (ask 21 (ask 4 (leaf 7) (leaf 44)) (ask 4 (ask 5 (leaf 25)
    (leaf 47)) (leaf 21))))))))))))))))))) (ask 20 (ask 0 (ask 1 (leaf 39)
    (ask 8 (leaf 65) (ask 9 (leaf 4) (ask 11 (leaf 39) (ask 12 (leaf 20)
    (ask 13 (leaf 65) (ask 14 (leaf 4) (ask 15 (leaf 20) (ask 19 (leaf 4)
    (ask 21 (leaf 42) (ask 2 (leaf 4) (ask 3 (leaf 42) (ask 4 (leaf 39)
    (ask 5 (leaf 4) (ask 6 (leaf 39) (ask 7 (leaf 20) (ask 10 (leaf 39)
    (leaf 20)))))))))))))))))) (ask 6 (ask 3 (leaf 65) (ask 5 (leaf 12) (ask 7 (leaf 26) (ask 8 (leaf 65)
    (ask 9 (leaf 12) (ask 10 (leaf 39) (ask 12 (leaf 26) (ask 14 (leaf 26)
    (ask 15 (leaf 26) (ask 16 (leaf 65) (ask 19 (leaf 47) (ask 1 (leaf 12)
    (ask 2 (leaf 39) (ask 11 (leaf 12) (ask 13 (leaf 26) (leaf 47))))))))))))))))
    (ask 8 (ask 1 (leaf 19) (ask 2 (leaf 11) (ask 5 (leaf 27)
    (ask 7 (leaf 11) (ask 9 (leaf 27) (ask 10 (leaf 11) (ask 11 (leaf 19)
    (ask 13 (leaf 65) (ask 14 (leaf 19) (ask 15 (leaf 11) (ask 19 (leaf 48)
    (ask 3 (leaf 19) (ask 4 (leaf 27) (ask 12 (leaf 11) (leaf 27))))))))))))))) (ask 13 (ask 1 (leaf 40) (ask 2 (leaf 40)
    (ask 4 (leaf 65) (ask 7 (leaf 26) (ask 9 (leaf 21) (ask 11 (leaf 40)
    (ask 12 (leaf 26) (ask 15 (leaf 26) (ask 19 (leaf 66) (ask 3 (leaf 65)
    (ask 5 (leaf 21) (ask 10 (leaf 21) (ask 14 (leaf 26) (leaf 40)))))))))))))) (ask 15 (ask 1 (leaf 3)
    (ask 2 (leaf 11) (ask 3 (leaf 2) (ask 4 (leaf 3) (ask 5 (leaf 2)
    (ask 9 (leaf 2) (ask 10 (leaf 11) (ask 11 (leaf 3) (ask 14 (leaf 26)
    (ask 16 (leaf 20) (ask 19 (leaf 3) (leaf 26)))))))))))) (ask 1 (ask 7 (leaf 3) (ask 9 (leaf 12) (ask 12 (leaf 3) (ask 14 (leaf 19)
    (ask 21 (leaf 40) (ask 3 (leaf 19) (ask 5 (leaf 12) (ask 10 (leaf 39)
    (ask 16 (leaf 40) (ask 19 (leaf 3) (leaf 39)))))))))))
    (ask 10 (ask 9 (leaf 21) (ask 11 (leaf 39) (ask 12 (leaf 11)
    (ask 14 (leaf 66) (ask 21 (leaf 42) (ask 4 (leaf 39) (ask 5 (leaf 21)
    (ask 7 (leaf 11) (leaf 64))))))))) (ask 11 (ask 3 (leaf 19) (ask 7 (leaf 3)
    (ask 12 (leaf 3) (ask 19 (leaf 3) (ask 21 (leaf 40) (ask 2 (leaf 39)
    (ask 5 (leaf 12) (leaf 71)))))))) (ask 14 (ask 5 (leaf 4)
    (ask 7 (leaf 26) (ask 21 (leaf 26) (ask 2 (leaf 4) (ask 3 (leaf 19)
    (ask 4 (leaf 61) (ask 12 (leaf 26) (ask 16 (leaf 66) (leaf 4))))))))) (ask 2 (ask 3 (leaf 64) (ask 7 (leaf 11) (ask 5 (leaf 4) (ask 9 (leaf 4)
    (ask 12 (leaf 11) (ask 16 (leaf 40) (leaf 47)))))))
    (ask 3 (ask 9 (leaf 2) (ask 12 (leaf 2) (ask 4 (leaf 64)
    (ask 21 (leaf 42) (ask 5 (leaf 2) (ask 7 (leaf 2) (leaf 64))))))) (ask 7 (ask 4 (leaf 3) (ask 9 (leaf 2)
    (ask 16 (leaf 20) (ask 19 (leaf 3) (ask 5 (leaf 2) (leaf 26)))))) (ask 9 (ask 19 (leaf 4)
    (ask 21 (leaf 27) (ask 12 (leaf 2) (leaf 27)))) (ask 12 (ask 5 (leaf 2) (ask 16 (leaf 20) (ask 4 (leaf 3) (leaf 48))))
    (ask 16 (ask 5 (leaf 27) (ask 19 (leaf 64) (leaf 27))) (ask 19 (ask 5 (leaf 4) (leaf 47)) (leaf 27))))))))))))))))) (ask 21 (ask 9 (ask 1 (leaf 67) (ask 6 (leaf 22) (ask 7 (leaf 67) (ask 8 (leaf 27)
    (ask 10 (leaf 13) (ask 12 (leaf 67) (ask 13 (leaf 22) (ask 14 (leaf 22)
    (ask 15 (leaf 13) (ask 16 (leaf 27) (ask 19 (leaf 13) (ask 0 (leaf 13)
    (ask 2 (leaf 13) (ask 4 (leaf 27) (ask 5 (leaf 27) (leaf 22))))))))))))))))
    (ask 15 (ask 0 (leaf 13) (ask 3 (leaf 7) (ask 4 (leaf 7)
    (ask 6 (leaf 26) (ask 7 (leaf 26) (ask 8 (leaf 7) (ask 11 (leaf 68)
    (ask 13 (leaf 26) (ask 14 (leaf 26) (ask 16 (leaf 7) (ask 1 (leaf 7)
    (ask 2 (leaf 13) (ask 5 (leaf 68) (ask 10 (leaf 13) (ask 12 (leaf 26)
    (leaf 13)))))))))))))))) (ask 0 (ask 1 (leaf 41) (ask 2 (leaf 13)
    (ask 6 (leaf 6) (ask 8 (leaf 23) (ask 11 (leaf 41) (ask 12 (leaf 41)
    (ask 13 (leaf 6) (ask 14 (leaf 6) (ask 16 (leaf 23) (ask 19 (leaf 13)
    (ask 4 (leaf 23) (leaf 42)))))))))))) (ask 1 (ask 4 (leaf 7)
    (ask 6 (leaf 15) (ask 7 (leaf 67) (ask 8 (leaf 7) (ask 14 (leaf 15)
    (ask 2 (leaf 40) (ask 5 (leaf 40) (ask 10 (leaf 41) (ask 12 (leaf 41)
    (ask 13 (leaf 15) (ask 16 (leaf 7) (ask 19 (leaf 15) (leaf 41))))))))))))) (ask 2 (ask 3 (leaf 67) (ask 7 (leaf 67) (ask 8 (leaf 5) (ask 10 (leaf 13)
    (ask 14 (leaf 5) (ask 4 (leaf 5) (ask 5 (leaf 40) (ask 6 (leaf 5)
    (ask 12 (leaf 67) (ask 13 (leaf 5) (ask 16 (leaf 5) (ask 19 (leaf 13)
    (leaf 40)))))))))))))
    (ask 6 (ask 3 (leaf 22) (ask 5 (leaf 6) (ask 7 (leaf 26)
    (ask 8 (leaf 5) (ask 10 (leaf 6) (ask 11 (leaf 22) (ask 12 (leaf 26)
    (ask 16 (leaf 5) (ask 4 (leaf 5) (leaf 15)))))))))) (ask 7 (ask 4 (leaf 23) (ask 8 (leaf 23)
    (ask 11 (leaf 67) (ask 13 (leaf 26) (ask 16 (leaf 23) (ask 12 (leaf 26)
    (leaf 38))))))) (ask 8 (ask 3 (leaf 7)
    (ask 5 (leaf 27) (ask 10 (leaf 23) (ask 11 (leaf 14) (ask 13 (leaf 5)
    (ask 14 (leaf 5) (leaf 14))))))) (ask 11 (ask 4 (leaf 14) (ask 10 (leaf 41) (ask 14 (leaf 22) (ask 19 (leaf 14)
    (ask 5 (leaf 40) (ask 13 (leaf 22) (ask 16 (leaf 14) (leaf 41))))))))
    (ask 12 (ask 4 (leaf 14) (ask 5 (leaf 68) (ask 10 (leaf 41)
    (ask 13 (leaf 26) (ask 14 (leaf 26) (ask 16 (leaf 14) (ask 3 (leaf 41)
    (leaf 14)))))))) (ask 13 (ask 3 (leaf 22) (ask 4 (leaf 5)
    (ask 10 (leaf 6) (ask 19 (leaf 15) (ask 5 (leaf 6) (leaf 5)))))) (ask 14 (ask 4 (leaf 5)
    (ask 16 (leaf 5) (leaf 38))) (ask 16 (ask 3 (leaf 7) (ask 10 (leaf 23) (ask 19 (leaf 14) (leaf 27))))
    (ask 4 (ask 10 (leaf 23) (ask 3 (leaf 7) (ask 5 (leaf 27)
    (leaf 14)))) (leaf 38))))))))))))))) (ask 14 (ask 2 (ask 0 (leaf 4) (ask 1 (leaf 54) (ask 3 (leaf 28)
    (ask 5 (leaf 4) (ask 6 (leaf 5) (ask 7 (leaf 54) (ask 8 (leaf 5)
    (ask 11 (leaf 28) (ask 13 (leaf 5) (ask 15 (leaf 28) (ask 16 (leaf 5)
    (ask 19 (leaf 4) (leaf 54))))))))))))) (ask 15 (ask 0 (leaf 32) (ask 1 (leaf 32)
    (ask 3 (leaf 28) (ask 4 (leaf 32) (ask 5 (leaf 32) (ask 9 (leaf 31)
    (ask 13 (leaf 26) (ask 16 (leaf 37) (ask 19 (leaf 37) (ask 6 (leaf 26)
    (ask 10 (leaf 28) (ask 11 (leaf 28) (ask 12 (leaf 26) (leaf 31)))))))))))))) (ask 1 (ask 3 (leaf 19)
    (ask 16 (leaf 57) (ask 19 (leaf 15) (ask 0 (leaf 32) (ask 5 (leaf 32)
    (ask 6 (leaf 15) (ask 7 (leaf 53) (ask 9 (leaf 54) (ask 10 (leaf 54)
    (ask 11 (leaf 19) (ask 13 (leaf 15) (leaf 32)))))))))))) (ask 16 (ask 0 (leaf 16) (ask 12 (leaf 57) (ask 3 (leaf 16) (ask 4 (leaf 5)
    (ask 5 (leaf 16) (ask 6 (leaf 5) (ask 7 (leaf 16) (ask 8 (leaf 5)
    (ask 9 (leaf 57) (ask 10 (leaf 57) (ask 11 (leaf 16) (leaf 66))))))))))))
    (ask 19 (ask 0 (leaf 4) (ask 4 (leaf 18) (ask 6 (leaf 15)
    (ask 8 (leaf 37) (ask 9 (leaf 4) (ask 11 (leaf 18) (ask 12 (leaf 18)
    (ask 5 (leaf 4) (ask 7 (leaf 37) (leaf 66)))))))))) (ask 0 (ask 3 (leaf 16) (ask 6 (leaf 6)
    (ask 10 (leaf 6) (ask 12 (leaf 32) (ask 4 (leaf 32) (ask 7 (leaf 16)
    (ask 8 (leaf 32) (ask 9 (leaf 4) (ask 11 (leaf 16) (leaf 6)))))))))) (ask 3 (ask 4 (leaf 18)
    (ask 6 (leaf 22) (ask 8 (leaf 19) (ask 9 (leaf 22) (ask 12 (leaf 18)
    (ask 5 (leaf 16) (ask 7 (leaf 16) (ask 13 (leaf 22) (leaf 28))))))))) (ask 5 (ask 4 (leaf 32) (ask 11 (leaf 16) (ask 6 (leaf 6) (ask 7 (leaf 16)
    (ask 8 (leaf 32) (ask 13 (leaf 6) (leaf 57)))))))
    (ask 6 (ask 4 (leaf 5) (ask 7 (leaf 26) (ask 8 (leaf 5)
    (ask 11 (leaf 22) (ask 12 (leaf 26) (ask 9 (leaf 22) (leaf 6))))))) (ask 8 (ask 10 (leaf 31) (ask 9 (leaf 31)
    (ask 12 (leaf 32) (leaf 53)))) (ask 10 (ask 4 (leaf 54)
    (ask 11 (leaf 28) (ask 12 (leaf 54) (ask 13 (leaf 6) (leaf 31))))) (ask 12 (ask 11 (leaf 18) (ask 7 (leaf 26) (ask 13 (leaf 26) (leaf 54))))
    (leaf 70)))))))))))))
    (ask 19 (ask 6 (ask 0 (leaf 1) (ask 7 (leaf 62)
    (ask 9 (leaf 1) (ask 10 (leaf 62) (ask 11 (leaf 1) (ask 12 (leaf 1)
    (ask 15 (leaf 63) (ask 16 (leaf 63) (ask 1 (leaf 15) (ask 2 (leaf 1)
    (ask 3 (leaf 62) (ask 4 (leaf 1) (leaf 63))))))))))))) (ask 9 (ask 1 (leaf 24)
    (ask 3 (leaf 24) (ask 4 (leaf 1) (ask 5 (leaf 4) (ask 7 (leaf 17)
    (ask 8 (leaf 24) (ask 10 (leaf 13) (ask 11 (leaf 1) (ask 12 (leaf 1)
    (ask 13 (leaf 17) (ask 15 (leaf 13) (leaf 17)))))))))))) (ask 11 (ask 0 (leaf 1) (ask 1 (leaf 3) (ask 2 (leaf 1) (ask 3 (leaf 18)
    (ask 5 (leaf 25) (ask 7 (leaf 3) (ask 8 (leaf 14) (ask 10 (leaf 25)
    (ask 13 (leaf 25) (ask 15 (leaf 3) (leaf 14)))))))))))
    (ask 13 (ask 0 (leaf 17) (ask 1 (leaf 15) (ask 2 (leaf 17)
    (ask 4 (leaf 25) (ask 7 (leaf 17) (ask 8 (leaf 63) (ask 12 (leaf 25)
    (ask 15 (leaf 63) (ask 3 (leaf 63) (ask 5 (leaf 25) (leaf 66))))))))))) (ask 0 (ask 1 (leaf 24) (ask 4 (leaf 1)
    (ask 5 (leaf 4) (ask 15 (leaf 13) (ask 16 (leaf 17) (ask 3 (leaf 24)
    (ask 7 (leaf 17) (ask 8 (leaf 24) (ask 10 (leaf 13) (leaf 1)))))))))) (ask 15 (ask 3 (leaf 63)
    (ask 4 (leaf 3) (ask 12 (leaf 3) (ask 2 (leaf 13) (ask 7 (leaf 3)
    (ask 10 (leaf 13) (ask 16 (leaf 37) (leaf 74)))))))) (ask 16 (ask 1 (leaf 64) (ask 5 (leaf 63) (ask 12 (leaf 14) (ask 2 (leaf 17)
    (ask 4 (leaf 14) (ask 7 (leaf 17) (ask 10 (leaf 64) (leaf 63))))))))
    (ask 1 (ask 12 (leaf 3) (ask 4 (leaf 3) (ask 7 (leaf 3)
    (ask 2 (leaf 24) (leaf 62))))) (ask 4 (ask 5 (leaf 25) (ask 7 (leaf 3)
    (ask 8 (leaf 14) (ask 3 (leaf 18) (ask 10 (leaf 25) (leaf 1)))))) (ask 7 (ask 2 (leaf 17)
    (ask 12 (leaf 3) (leaf 62))) (ask 12 (ask 2 (leaf 1) (ask 5 (leaf 25) (leaf 35)))
    (ask 2 (ask 3 (leaf 24) (ask 5 (leaf 4) (ask 8 (leaf 24)
    (leaf 13)))) (leaf 62))))))))))))) (ask 15 (ask 0 (ask 1 (leaf 32)
    (ask 2 (leaf 13) (ask 3 (leaf 55) (ask 4 (leaf 32) (ask 6 (leaf 55)
    (ask 7 (leaf 20) (ask 9 (leaf 13) (ask 5 (leaf 32) (ask 8 (leaf 32)
    (ask 10 (leaf 13) (ask 11 (leaf 55) (ask 12 (leaf 20) (leaf 59))))))))))))) (ask 3 (ask 1 (leaf 7) (ask 2 (leaf 28) (ask 4 (leaf 7) (ask 7 (leaf 2)
    (ask 9 (leaf 2) (ask 10 (leaf 28) (ask 12 (leaf 2) (ask 6 (leaf 55)
    (ask 11 (leaf 28) (leaf 63))))))))))
    (ask 9 (ask 5 (leaf 2) (ask 8 (leaf 31) (ask 1 (leaf 33)
    (ask 2 (leaf 13) (ask 7 (leaf 2) (ask 10 (leaf 13) (ask 12 (leaf 2)
    (leaf 33)))))))) (ask 4 (ask 5 (leaf 32) (ask 7 (leaf 3)
    (ask 10 (leaf 8) (ask 2 (leaf 8) (ask 8 (leaf 7) (ask 13 (leaf 33)
    (ask 6 (leaf 8) (ask 11 (leaf 3) (ask 12 (leaf 3) (leaf 7)))))))))) (ask 7 (ask 1 (leaf 3)
    (ask 2 (leaf 11) (ask 5 (leaf 2) (ask 13 (leaf 26) (ask 6 (leaf 26)
    (ask 10 (leaf 11) (ask 11 (leaf 3) (ask 16 (leaf 20) (leaf 11))))))))) (ask 13 (ask 2 (leaf 9) (ask 1 (leaf 33) (ask 8 (leaf 55) (ask 10 (leaf 9)
    (ask 12 (leaf 26) (ask 5 (leaf 9) (leaf 33)))))))
    (ask 1 (ask 2 (leaf 8) (ask 6 (leaf 8) (ask 10 (leaf 8)
    (ask 11 (leaf 3) (ask 16 (leaf 7) (leaf 32)))))) (ask 6 (ask 12 (leaf 26) (ask 2 (leaf 8)
    (ask 5 (leaf 55) (ask 10 (leaf 8) (ask 16 (leaf 33) (leaf 31)))))) (ask 11 (ask 5 (leaf 55)
    (ask 8 (leaf 31) (ask 12 (leaf 3) (ask 2 (leaf 28) (leaf 59))))) (ask 16 (ask 12 (leaf 20) (ask 2 (leaf 9) (ask 5 (leaf 9) (ask 10 (leaf 9)
    (leaf 7)))))
    (leaf 73))))))))))) (ask 16 (ask 12 (ask 0 (leaf 20) (ask 2 (leaf 34) (ask 3 (leaf 34) (ask 4 (leaf 14)
    (ask 5 (leaf 57) (ask 6 (leaf 57) (ask 7 (leaf 20) (ask 8 (leaf 14)
    (ask 9 (leaf 57) (ask 10 (leaf 57) (leaf 34)))))))))))
    (ask 7 (ask 1 (leaf 29) (ask 2 (leaf 17) (ask 3 (leaf 16)
    (ask 4 (leaf 23) (ask 5 (leaf 16) (ask 6 (leaf 29) (ask 9 (leaf 17)
    (ask 10 (leaf 23) (ask 11 (leaf 16) (ask 13 (leaf 17) (leaf 23))))))))))) (ask 0 (ask 1 (leaf 29) (ask 2 (leaf 17)
    (ask 5 (leaf 16) (ask 9 (leaf 17) (ask 3 (leaf 16) (ask 4 (leaf 23)
    (ask 6 (leaf 29) (ask 8 (leaf 23) (leaf 59))))))))) (ask 2 (ask 8 (leaf 5)
    (ask 3 (leaf 34) (ask 5 (leaf 9) (ask 6 (leaf 5) (ask 9 (leaf 17)
    (ask 10 (leaf 9) (ask 1 (leaf 34) (ask 4 (leaf 5) (leaf 34))))))))) (ask 5 (ask 4 (leaf 27) (ask 8 (leaf 27) (ask 1 (leaf 40) (ask 3 (leaf 16)
    (ask 6 (leaf 56) (ask 9 (leaf 27) (ask 10 (leaf 9) (leaf 40))))))))
    (ask 9 (ask 3 (leaf 56) (ask 8 (leaf 27) (ask 10 (leaf 56)
    (leaf 33)))) (ask 10 (ask 8 (leaf 23) (ask 4 (leaf 23)
    (ask 6 (leaf 56) (ask 11 (leaf 56) (ask 1 (leaf 56) (leaf 66)))))) (ask 1 (ask 8 (leaf 7)
    (ask 4 (leaf 7) (ask 13 (leaf 33) (leaf 56)))) (ask 3 (ask 4 (leaf 7) (ask 6 (leaf 56) (ask 8 (leaf 7) (leaf 34))))
    (ask 6 (ask 8 (leaf 5) (leaf 33)) (ask 8 (ask 11 (leaf 14) (leaf 5)) (leaf 33)))))))))))) (ask 12 (ask 6 (ask 3 (leaf 10) (ask 4 (leaf 1) (ask 7 (leaf 26)
    (ask 13 (leaf 26) (ask 0 (leaf 1) (ask 1 (leaf 10) (ask 9 (leaf 1)
    (leaf 51)))))))) (ask 13 (ask 2 (leaf 34) (ask 7 (leaf 26)
    (ask 8 (leaf 43) (ask 0 (leaf 43) (ask 3 (leaf 34) (ask 5 (leaf 25)
    (ask 10 (leaf 25) (ask 11 (leaf 25) (leaf 46))))))))) (ask 0 (ask 2 (leaf 1)
    (ask 7 (leaf 20) (ask 1 (leaf 32) (ask 3 (leaf 35) (ask 4 (leaf 1)
    (ask 5 (leaf 32) (ask 9 (leaf 1) (leaf 51)))))))) (ask 3 (ask 5 (leaf 2) (ask 2 (leaf 34) (ask 4 (leaf 18) (ask 8 (leaf 10)
    (ask 7 (leaf 2) (ask 9 (leaf 2) (leaf 41)))))))
    (ask 5 (ask 7 (leaf 2) (ask 1 (leaf 32) (ask 4 (leaf 25)
    (ask 2 (leaf 51) (ask 9 (leaf 2) (leaf 51)))))) (ask 7 (ask 4 (leaf 3) (ask 8 (leaf 11)
    (ask 11 (leaf 3) (leaf 54)))) (ask 2 (ask 1 (leaf 34)
    (ask 4 (leaf 1) (ask 8 (leaf 11) (ask 9 (leaf 1) (leaf 51))))) (ask 8 (ask 9 (leaf 43) (ask 1 (leaf 10) (ask 4 (leaf 14) (leaf 51))))
    (ask 9 (ask 11 (leaf 1) (leaf 52)) (ask 10 (ask 4 (leaf 25) (leaf 41)) (leaf 3)))))))))))
    (ask 13 (ask 7 (ask 3 (leaf 0) (ask 5 (leaf 0)
    (ask 6 (leaf 26) (ask 10 (leaf 0) (ask 1 (leaf 0) (ask 2 (leaf 17)
    (ask 9 (leaf 17) (leaf 53)))))))) (ask 2 (ask 3 (leaf 34)
    (ask 10 (leaf 9) (ask 0 (leaf 17) (ask 5 (leaf 9) (ask 6 (leaf 5)
    (ask 9 (leaf 17) (ask 1 (leaf 34) (leaf 58)))))))) (ask 3 (ask 4 (leaf 52) (ask 9 (leaf 22) (ask 0 (leaf 52) (ask 1 (leaf 0)
    (ask 5 (leaf 0) (ask 10 (leaf 0) (leaf 55)))))))
    (ask 10 (ask 6 (leaf 6) (ask 8 (leaf 0) (ask 1 (leaf 0)
    (ask 4 (leaf 25) (ask 9 (leaf 21) (ask 11 (leaf 25) (leaf 6))))))) (ask 1 (ask 0 (leaf 52) (ask 5 (leaf 0)
    (ask 6 (leaf 15) (ask 8 (leaf 0) (leaf 33))))) (ask 5 (ask 4 (leaf 25)
    (ask 9 (leaf 21) (leaf 55))) (ask 8 (ask 9 (leaf 43) (ask 11 (leaf 53) (leaf 65)))
    (ask 9 (ask 6 (leaf 22) (leaf 70)) (ask 0 (ask 6 (leaf 6) (leaf 53)) (leaf 33)))))))))) (ask 7 (ask 6 (ask 5 (leaf 30)
    (ask 9 (leaf 31) (ask 11 (leaf 31) (ask 0 (leaf 29) (ask 1 (leaf 29)
    (leaf 30)))))) (ask 5 (ask 2 (leaf 30) (ask 4 (leaf 30) (ask 9 (leaf 2) (ask 11 (leaf 16)
    (ask 0 (leaf 16) (leaf 0))))))
    (ask 9 (ask 8 (leaf 31) (ask 0 (leaf 17) (leaf 50))) (ask 1 (ask 0 (leaf 29) (ask 2 (leaf 49)
    (ask 8 (leaf 0) (leaf 50)))) (ask 2 (ask 0 (leaf 17)
    (ask 3 (leaf 30) (ask 8 (leaf 11) (leaf 50)))) (ask 11 (ask 10 (leaf 31) (ask 3 (leaf 16) (leaf 53)))
    (ask 4 (ask 3 (leaf 30) (leaf 23)) (leaf 35)))))))) (ask 9 (ask 8 (ask 3 (leaf 24) (ask 10 (leaf 31) (ask 11 (leaf 31) (ask 0 (leaf 24)
    (ask 1 (leaf 24) (ask 2 (leaf 24) (ask 4 (leaf 27) (ask 5 (leaf 27)
    (leaf 31)))))))))
    (ask 3 (ask 6 (leaf 22) (ask 0 (leaf 24) (ask 2 (leaf 24)
    (ask 4 (leaf 50) (leaf 56))))) (ask 10 (ask 0 (leaf 13) (ask 2 (leaf 13)
    (ask 4 (leaf 50) (leaf 56)))) (ask 5 (ask 2 (leaf 4)
    (ask 4 (leaf 27) (ask 11 (leaf 12) (ask 0 (leaf 4) (leaf 12))))) (ask 0 (ask 1 (leaf 24) (leaf 1))
    (ask 6 (ask 2 (leaf 1) (leaf 33)) (leaf 50))))))) (ask 0 (ask 1 (ask 5 (leaf 32) (ask 6 (leaf 29) (ask 10 (leaf 39)
    (ask 11 (leaf 39) (leaf 49))))) (ask 6 (ask 3 (leaf 49) (ask 5 (leaf 6)
    (ask 10 (leaf 6) (ask 8 (leaf 49) (leaf 1))))) (ask 5 (ask 2 (leaf 4)
    (ask 4 (leaf 32) (ask 10 (leaf 6) (leaf 55)))) (ask 10 (ask 2 (leaf 13) (ask 4 (leaf 23) (ask 8 (leaf 23) (leaf 41))))
    (ask 2 (ask 3 (leaf 24) (leaf 58)) (ask 3 (ask 11 (leaf 16) (leaf 49)) (leaf 53)))))))
    (ask 6 (ask 3 (ask 2 (leaf 30) (ask 4 (leaf 30)
    (ask 10 (leaf 30) (ask 11 (leaf 22) (leaf 62))))) (ask 5 (ask 4 (leaf 30)
    (ask 2 (leaf 30) (ask 11 (leaf 12) (leaf 62)))) (ask 10 (ask 4 (leaf 8) (ask 11 (leaf 31) (leaf 72)))
    (ask 11 (ask 8 (leaf 31) (leaf 39)) (leaf 45))))) (ask 8 (ask 11 (ask 1 (leaf 19)
    (ask 2 (leaf 51) (ask 3 (leaf 19) (ask 5 (leaf 51) (ask 10 (leaf 31)
    (leaf 14)))))) (ask 10 (ask 1 (leaf 0) (leaf 30))
    (ask 2 (ask 3 (leaf 24) (leaf 72)) (ask 1 (ask 5 (leaf 0) (leaf 7)) (leaf 30))))) (ask 11 (ask 5 (ask 4 (leaf 25) (ask 1 (leaf 12) (ask 2 (leaf 40) (leaf 56))))
    (leaf 50)) (ask 3 (ask 2 (ask 5 (leaf 30) (leaf 50)) (ask 4 (ask 5 (leaf 30) (leaf 50)) (leaf 0)))
    (leaf 72))))))))))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ranksA : rankOK B C basesA = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem coverageA : valid A basesA planA [] 0 = true := by decide +kernel

end GUPB

/- CutB -/

-- Finite certificates checked by the kernel.
namespace GUPB
open Plan

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def basesB : Bases :=
  [[6, 1, 12, 13, 0, 7, 15, 17, 16, 14, 18, 19, 20, 21, 22, 23],
   [5, 9, 10, 11, 12, 13, 17, 22, 16, 23, 18, 19, 20, 21, 4, 8],
   [2, 1, 3, 9, 0, 10, 11, 14, 8, 15, 18, 19, 20, 21, 22, 23],
   [2, 1, 3, 5, 0, 6, 7, 12, 13, 18, 19, 4, 20, 21, 22, 23],
   [2, 3, 5, 9, 10, 11, 14, 15, 8, 17, 20, 4, 16, 22, 23, 21],
   [2, 1, 3, 5, 0, 10, 11, 12, 13, 16, 17, 4, 20, 21, 22, 23],
   [5, 1, 6, 10, 9, 7, 0, 11, 8, 17, 20, 4, 16, 22, 23, 21],
   [2, 3, 9, 6, 10, 7, 11, 12, 8, 13, 14, 15, 20, 21, 22, 23],
   [2, 1, 3, 5, 0, 9, 12, 13, 8, 14, 15, 4, 20, 21, 22, 23],
   [2, 3, 5, 10, 11, 12, 13, 14, 15, 16, 17, 4, 18, 19, 22, 23],
   [5, 1, 6, 10, 0, 7, 11, 12, 13, 16, 17, 4, 18, 19, 22, 23],
   [2, 1, 3, 6, 0, 7, 9, 12, 8, 13, 17, 16, 18, 19, 22, 23],
   [2, 1, 3, 5, 0, 6, 7, 10, 11, 14, 15, 4, 16, 17, 22, 23],
   [2, 1, 3, 5, 0, 9, 14, 15, 8, 17, 18, 4, 16, 19, 20, 21],
   [5, 1, 6, 10, 0, 7, 11, 12, 13, 14, 15, 4, 18, 19, 20, 21],
   [2, 1, 3, 6, 0, 7, 9, 12, 8, 13, 14, 15, 18, 19, 20, 21],
   [2, 3, 5, 6, 9, 7, 12, 13, 8, 14, 15, 4, 16, 17, 20, 21],
   [2, 1, 3, 5, 0, 6, 7, 9, 8, 10, 11, 4, 12, 13, 18, 19],
   [9, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19, 8, 20, 21, 22, 23],
   [6, 10, 11, 12, 13, 7, 15, 17, 16, 14, 18, 19, 20, 21, 22, 23],
   [10, 1, 11, 12, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [6, 13, 9, 12, 15, 7, 17, 18, 16, 14, 19, 8, 20, 21, 22, 23],
   [5, 9, 12, 13, 14, 15, 17, 18, 16, 19, 20, 8, 4, 22, 23, 21],
   [2, 1, 3, 12, 0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [2, 3, 5, 6, 14, 7, 15, 17, 16, 18, 19, 4, 20, 21, 22, 23],
   [6, 10, 9, 14, 11, 7, 15, 17, 16, 18, 19, 8, 20, 21, 22, 23],
   [5, 1, 10, 11, 0, 14, 15, 17, 16, 18, 19, 4, 20, 21, 22, 23],
   [2, 1, 3, 6, 0, 7, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
   [5, 1, 6, 18, 9, 7, 17, 0, 16, 19, 20, 8, 4, 22, 23, 21],
   [6, 10, 9, 12, 11, 7, 13, 17, 16, 18, 19, 8, 20, 21, 22, 23],
   [2, 1, 3, 10, 0, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23],
   [2, 3, 5, 6, 12, 7, 13, 17, 16, 18, 19, 4, 20, 21, 22, 23],
   [2, 1, 3, 5, 0, 9, 17, 22, 16, 18, 19, 8, 20, 21, 23, 4],
   [2, 3, 9, 6, 10, 7, 11, 17, 16, 18, 19, 8, 20, 21, 22, 23],
   [2, 1, 3, 5, 0, 6, 7, 10, 11, 18, 19, 4, 20, 21, 22, 23],
   [6, 10, 9, 12, 11, 7, 13, 15, 14, 8, 18, 19, 20, 21, 22, 23],
   [5, 9, 10, 11, 12, 13, 14, 15, 8, 18, 19, 4, 20, 21, 22, 23],
   [2, 3, 10, 6, 11, 7, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23],
   [2, 1, 3, 5, 0, 10, 11, 12, 13, 18, 19, 4, 20, 21, 22, 23],
   [5, 6, 9, 12, 13, 7, 15, 18, 14, 8, 19, 4, 20, 21, 22, 23],
   [5, 6, 9, 10, 11, 7, 14, 15, 8, 18, 19, 4, 20, 21, 22, 23],
   [2, 1, 3, 5, 0, 6, 7, 9, 8, 14, 15, 4, 20, 21, 22, 23],
   [5, 6, 9, 10, 11, 7, 12, 13, 8, 18, 19, 4, 20, 21, 22, 23],
   [2, 1, 3, 6, 0, 7, 9, 10, 8, 11, 12, 13, 20, 21, 22, 23],
   [6, 10, 9, 12, 11, 7, 13, 15, 14, 8, 17, 16, 20, 21, 22, 23],
   [9, 1, 10, 11, 0, 12, 13, 14, 8, 15, 17, 16, 20, 21, 22, 23],
   [5, 6, 10, 11, 12, 7, 13, 15, 14, 16, 17, 4, 20, 21, 22, 23],
   [2, 1, 3, 6, 0, 7, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23],
   [5, 1, 6, 12, 9, 7, 0, 13, 8, 17, 20, 4, 16, 22, 23, 21],
   [2, 1, 3, 6, 0, 7, 9, 10, 8, 11, 14, 15, 16, 17, 22, 23],
   [2, 3, 5, 6, 9, 7, 10, 11, 8, 12, 13, 4, 16, 17, 22, 23],
   [5, 1, 6, 10, 0, 7, 11, 12, 13, 14, 15, 4, 20, 21, 22, 23],
   [6, 10, 9, 12, 11, 7, 13, 15, 14, 8, 17, 16, 18, 19, 22, 23],
   [9, 1, 10, 11, 0, 12, 13, 14, 8, 15, 17, 16, 18, 19, 22, 23],
   [2, 1, 3, 6, 0, 7, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23],
   [5, 6, 9, 12, 13, 7, 15, 18, 14, 16, 17, 4, 8, 19, 22, 23],
   [2, 1, 3, 5, 0, 9, 14, 15, 8, 17, 18, 4, 16, 19, 22, 23],
   [5, 6, 9, 10, 11, 7, 14, 15, 8, 17, 18, 4, 16, 19, 22, 23],
   [2, 1, 3, 5, 0, 9, 10, 11, 8, 17, 18, 4, 16, 19, 22, 23],
   [5, 6, 9, 10, 11, 7, 12, 13, 8, 14, 15, 4, 18, 19, 22, 23],
   [2, 1, 3, 9, 0, 10, 11, 12, 8, 13, 14, 15, 18, 19, 22, 23],
   [2, 1, 3, 5, 0, 6, 7, 12, 13, 14, 15, 4, 18, 19, 22, 23],
   [2, 1, 3, 5, 0, 6, 7, 9, 8, 10, 11, 4, 14, 15, 22, 23],
   [5, 1, 9, 10, 0, 11, 12, 13, 8, 14, 15, 4, 16, 17, 22, 23],
   [2, 1, 3, 5, 0, 6, 7, 9, 8, 12, 13, 4, 14, 15, 16, 17],
   [6, 10, 9, 12, 11, 7, 13, 15, 14, 8, 17, 16, 18, 19, 20, 21],
   [5, 9, 10, 11, 12, 13, 14, 15, 8, 17, 18, 4, 16, 19, 20, 21],
   [2, 1, 3, 10, 0, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
   [2, 3, 5, 6, 12, 7, 13, 15, 14, 16, 17, 4, 18, 19, 20, 21],
   [5, 1, 6, 14, 9, 7, 0, 15, 8, 17, 18, 4, 16, 19, 20, 21],
   [2, 3, 9, 6, 10, 7, 11, 14, 8, 15, 17, 16, 18, 19, 20, 21],
   [2, 1, 3, 5, 0, 6, 7, 10, 11, 16, 17, 4, 18, 19, 20, 21],
   [5, 6, 9, 10, 11, 7, 12, 13, 8, 17, 18, 4, 16, 19, 20, 21],
   [2, 1, 3, 9, 0, 10, 11, 12, 8, 13, 17, 16, 18, 19, 20, 21],
   [2, 1, 3, 5, 0, 6, 7, 9, 8, 12, 13, 4, 16, 17, 20, 21],
   [2, 3, 5, 9, 10, 11, 12, 13, 8, 14, 15, 4, 18, 19, 20, 21],
   [2, 1, 3, 5, 0, 6, 7, 9, 8, 10, 11, 4, 14, 15, 20, 21],
   [6, 1, 9, 10, 0, 7, 11, 12, 8, 13, 14, 15, 16, 17, 20, 21],
   [2, 1, 3, 5, 0, 10, 11, 12, 13, 14, 15, 4, 16, 17, 20, 21],
   [5, 6, 9, 10, 11, 7, 12, 13, 8, 14, 15, 4, 16, 17, 18, 19],
   [2, 1, 3, 9, 0, 10, 11, 12, 8, 13, 14, 15, 16, 17, 18, 19],
   [2, 1, 3, 5, 0, 6, 7, 10, 11, 14, 15, 4, 16, 17, 18, 19]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def planB : Plan :=
  (ask 20 (ask 14 (ask 0 (leaf 50)
    (ask 1 (leaf 50) (ask 2 (leaf 10) (ask 3 (leaf 10) (ask 4 (leaf 11)
    (ask 5 (leaf 11) (ask 6 (leaf 58) (ask 7 (leaf 58) (ask 8 (leaf 10)
    (ask 9 (leaf 10) (ask 10 (leaf 11) (ask 11 (leaf 11) (ask 12 (leaf 58)
    (ask 13 (leaf 58) (ask 16 (leaf 17) (ask 17 (leaf 17) (ask 18 (leaf 50)
    (ask 19 (leaf 50) (leaf 17))))))))))))))))))) (ask 15 (ask 0 (leaf 50) (ask 1 (leaf 50) (ask 2 (leaf 10) (ask 3 (leaf 10)
    (ask 4 (leaf 11) (ask 5 (leaf 11) (ask 6 (leaf 58) (ask 7 (leaf 58)
    (ask 8 (leaf 10) (ask 9 (leaf 10) (ask 10 (leaf 11) (ask 11 (leaf 11)
    (ask 12 (leaf 58) (ask 13 (leaf 58) (ask 16 (leaf 17) (ask 17 (leaf 17)
    (ask 18 (leaf 50) (ask 19 (leaf 50) (leaf 17)))))))))))))))))))
    (ask 16 (ask 0 (leaf 59) (ask 1 (leaf 59) (ask 2 (leaf 59)
    (ask 3 (leaf 59) (ask 4 (leaf 60) (ask 5 (leaf 60) (ask 6 (leaf 60)
    (ask 7 (leaf 60) (ask 8 (leaf 61) (ask 9 (leaf 61) (ask 10 (leaf 61)
    (ask 11 (leaf 61) (ask 12 (leaf 62) (ask 13 (leaf 62) (ask 18 (leaf 62)
    (ask 19 (leaf 62) (leaf 17))))))))))))))))) (ask 17 (ask 0 (leaf 59) (ask 1 (leaf 59)
    (ask 2 (leaf 59) (ask 3 (leaf 59) (ask 4 (leaf 60) (ask 5 (leaf 60)
    (ask 6 (leaf 60) (ask 7 (leaf 60) (ask 8 (leaf 61) (ask 9 (leaf 61)
    (ask 10 (leaf 61) (ask 11 (leaf 61) (ask 12 (leaf 62) (ask 13 (leaf 62)
    (ask 18 (leaf 62) (ask 19 (leaf 62) (leaf 17))))))))))))))))) (ask 22 (ask 0 (leaf 79)
    (ask 1 (leaf 79) (ask 2 (leaf 79) (ask 3 (leaf 79) (ask 4 (leaf 80)
    (ask 5 (leaf 80) (ask 6 (leaf 80) (ask 7 (leaf 80) (ask 8 (leaf 81)
    (ask 9 (leaf 81) (ask 10 (leaf 64) (ask 11 (leaf 64) (ask 12 (leaf 81)
    (ask 13 (leaf 81) (leaf 64))))))))))))))) (ask 23 (ask 0 (leaf 79) (ask 1 (leaf 79) (ask 2 (leaf 79) (ask 3 (leaf 79)
    (ask 4 (leaf 80) (ask 5 (leaf 80) (ask 6 (leaf 80) (ask 7 (leaf 80)
    (ask 8 (leaf 81) (ask 9 (leaf 81) (ask 10 (leaf 64) (ask 11 (leaf 64)
    (ask 12 (leaf 81) (ask 13 (leaf 81) (leaf 64)))))))))))))))
    (ask 8 (ask 0 (leaf 9) (ask 1 (leaf 9) (ask 2 (leaf 10)
    (ask 3 (leaf 10) (ask 4 (leaf 54) (ask 5 (leaf 54) (ask 6 (leaf 9)
    (ask 7 (leaf 9) (ask 18 (leaf 12) (ask 19 (leaf 12) (ask 10 (leaf 54)
    (ask 11 (leaf 54) (leaf 12))))))))))))) (ask 9 (ask 0 (leaf 9) (ask 1 (leaf 9)
    (ask 2 (leaf 10) (ask 3 (leaf 10) (ask 4 (leaf 54) (ask 5 (leaf 54)
    (ask 6 (leaf 9) (ask 7 (leaf 9) (ask 18 (leaf 12) (ask 19 (leaf 12)
    (ask 10 (leaf 54) (ask 11 (leaf 54) (leaf 12))))))))))))) (ask 10 (ask 0 (leaf 55)
    (ask 1 (leaf 55) (ask 2 (leaf 55) (ask 3 (leaf 55) (ask 6 (leaf 56)
    (ask 7 (leaf 56) (ask 12 (leaf 56) (ask 13 (leaf 56) (ask 18 (leaf 64)
    (ask 19 (leaf 64) (leaf 11))))))))))) (ask 11 (ask 0 (leaf 55) (ask 1 (leaf 55) (ask 2 (leaf 55) (ask 3 (leaf 55)
    (ask 6 (leaf 56) (ask 7 (leaf 56) (ask 12 (leaf 56) (ask 13 (leaf 56)
    (ask 18 (leaf 64) (ask 19 (leaf 64) (leaf 11)))))))))))
    (ask 18 (ask 0 (leaf 50) (ask 1 (leaf 50) (ask 2 (leaf 63)
    (ask 3 (leaf 63) (ask 4 (leaf 49) (ask 5 (leaf 49) (ask 6 (leaf 63)
    (ask 7 (leaf 63) (leaf 12))))))))) (ask 19 (ask 0 (leaf 50) (ask 1 (leaf 50)
    (ask 2 (leaf 63) (ask 3 (leaf 63) (ask 4 (leaf 49) (ask 5 (leaf 49)
    (ask 6 (leaf 63) (ask 7 (leaf 63) (leaf 12))))))))) (ask 0 (ask 4 (leaf 52)
    (ask 5 (leaf 52) (ask 6 (leaf 9) (ask 7 (leaf 9) (leaf 57))))) (ask 1 (ask 4 (leaf 52) (ask 5 (leaf 52) (ask 6 (leaf 9) (ask 7 (leaf 9)
    (leaf 57)))))
    (ask 4 (ask 12 (leaf 49) (ask 13 (leaf 49) (leaf 53))) (ask 5 (ask 12 (leaf 49) (ask 13 (leaf 49)
    (leaf 53))) (ask 6 (ask 2 (leaf 53)
    (ask 3 (leaf 53) (leaf 56))) (ask 7 (ask 2 (leaf 53) (ask 3 (leaf 53) (leaf 56)))
    (leaf 57))))))))))))))))))) (ask 21 (ask 14 (ask 0 (leaf 50) (ask 1 (leaf 50) (ask 2 (leaf 10) (ask 3 (leaf 10)
    (ask 4 (leaf 11) (ask 5 (leaf 11) (ask 6 (leaf 58) (ask 7 (leaf 58)
    (ask 8 (leaf 10) (ask 9 (leaf 10) (ask 10 (leaf 11) (ask 11 (leaf 11)
    (ask 12 (leaf 58) (ask 13 (leaf 58) (ask 16 (leaf 17) (ask 17 (leaf 17)
    (ask 18 (leaf 50) (ask 19 (leaf 50) (leaf 17)))))))))))))))))))
    (ask 15 (ask 0 (leaf 50) (ask 1 (leaf 50) (ask 2 (leaf 10)
    (ask 3 (leaf 10) (ask 4 (leaf 11) (ask 5 (leaf 11) (ask 6 (leaf 58)
    (ask 7 (leaf 58) (ask 8 (leaf 10) (ask 9 (leaf 10) (ask 10 (leaf 11)
    (ask 11 (leaf 11) (ask 12 (leaf 58) (ask 13 (leaf 58) (ask 16 (leaf 17)
    (ask 17 (leaf 17) (ask 18 (leaf 50) (ask 19 (leaf 50) (leaf 17))))))))))))))))))) (ask 16 (ask 0 (leaf 59) (ask 1 (leaf 59)
    (ask 2 (leaf 59) (ask 3 (leaf 59) (ask 4 (leaf 60) (ask 5 (leaf 60)
    (ask 6 (leaf 60) (ask 7 (leaf 60) (ask 8 (leaf 61) (ask 9 (leaf 61)
    (ask 10 (leaf 61) (ask 11 (leaf 61) (ask 12 (leaf 62) (ask 13 (leaf 62)
    (ask 18 (leaf 62) (ask 19 (leaf 62) (leaf 17))))))))))))))))) (ask 17 (ask 0 (leaf 59)
    (ask 1 (leaf 59) (ask 2 (leaf 59) (ask 3 (leaf 59) (ask 4 (leaf 60)
    (ask 5 (leaf 60) (ask 6 (leaf 60) (ask 7 (leaf 60) (ask 8 (leaf 61)
    (ask 9 (leaf 61) (ask 10 (leaf 61) (ask 11 (leaf 61) (ask 12 (leaf 62)
    (ask 13 (leaf 62) (ask 18 (leaf 62) (ask 19 (leaf 62) (leaf 17))))))))))))))))) (ask 22 (ask 0 (leaf 79) (ask 1 (leaf 79) (ask 2 (leaf 79) (ask 3 (leaf 79)
    (ask 4 (leaf 80) (ask 5 (leaf 80) (ask 6 (leaf 80) (ask 7 (leaf 80)
    (ask 8 (leaf 81) (ask 9 (leaf 81) (ask 10 (leaf 64) (ask 11 (leaf 64)
    (ask 12 (leaf 81) (ask 13 (leaf 81) (leaf 64)))))))))))))))
    (ask 23 (ask 0 (leaf 79) (ask 1 (leaf 79) (ask 2 (leaf 79)
    (ask 3 (leaf 79) (ask 4 (leaf 80) (ask 5 (leaf 80) (ask 6 (leaf 80)
    (ask 7 (leaf 80) (ask 8 (leaf 81) (ask 9 (leaf 81) (ask 10 (leaf 64)
    (ask 11 (leaf 64) (ask 12 (leaf 81) (ask 13 (leaf 81) (leaf 64))))))))))))))) (ask 8 (ask 0 (leaf 9) (ask 1 (leaf 9)
    (ask 2 (leaf 10) (ask 3 (leaf 10) (ask 4 (leaf 54) (ask 5 (leaf 54)
    (ask 6 (leaf 9) (ask 7 (leaf 9) (ask 18 (leaf 12) (ask 19 (leaf 12)
    (ask 10 (leaf 54) (ask 11 (leaf 54) (leaf 12))))))))))))) (ask 9 (ask 0 (leaf 9)
    (ask 1 (leaf 9) (ask 2 (leaf 10) (ask 3 (leaf 10) (ask 4 (leaf 54)
    (ask 5 (leaf 54) (ask 6 (leaf 9) (ask 7 (leaf 9) (ask 18 (leaf 12)
    (ask 19 (leaf 12) (ask 10 (leaf 54) (ask 11 (leaf 54) (leaf 12))))))))))))) (ask 10 (ask 0 (leaf 55) (ask 1 (leaf 55) (ask 2 (leaf 55) (ask 3 (leaf 55)
    (ask 6 (leaf 56) (ask 7 (leaf 56) (ask 12 (leaf 56) (ask 13 (leaf 56)
    (ask 18 (leaf 64) (ask 19 (leaf 64) (leaf 11)))))))))))
    (ask 11 (ask 0 (leaf 55) (ask 1 (leaf 55) (ask 2 (leaf 55)
    (ask 3 (leaf 55) (ask 6 (leaf 56) (ask 7 (leaf 56) (ask 12 (leaf 56)
    (ask 13 (leaf 56) (ask 18 (leaf 64) (ask 19 (leaf 64) (leaf 11))))))))))) (ask 18 (ask 0 (leaf 50) (ask 1 (leaf 50)
    (ask 2 (leaf 63) (ask 3 (leaf 63) (ask 4 (leaf 49) (ask 5 (leaf 49)
    (ask 6 (leaf 63) (ask 7 (leaf 63) (leaf 12))))))))) (ask 19 (ask 0 (leaf 50)
    (ask 1 (leaf 50) (ask 2 (leaf 63) (ask 3 (leaf 63) (ask 4 (leaf 49)
    (ask 5 (leaf 49) (ask 6 (leaf 63) (ask 7 (leaf 63) (leaf 12))))))))) (ask 0 (ask 4 (leaf 52) (ask 5 (leaf 52) (ask 6 (leaf 9) (ask 7 (leaf 9)
    (leaf 57)))))
    (ask 1 (ask 4 (leaf 52) (ask 5 (leaf 52) (ask 6 (leaf 9)
    (ask 7 (leaf 9) (leaf 57))))) (ask 4 (ask 12 (leaf 49) (ask 13 (leaf 49)
    (leaf 53))) (ask 5 (ask 12 (leaf 49)
    (ask 13 (leaf 49) (leaf 53))) (ask 6 (ask 2 (leaf 53) (ask 3 (leaf 53) (leaf 56)))
    (ask 7 (ask 2 (leaf 53) (ask 3 (leaf 53) (leaf 56))) (leaf 57))))))))))))))))))) (ask 22 (ask 14 (ask 0 (leaf 72) (ask 1 (leaf 72) (ask 2 (leaf 72)
    (ask 3 (leaf 72) (ask 4 (leaf 73) (ask 5 (leaf 73) (ask 6 (leaf 73)
    (ask 7 (leaf 73) (ask 8 (leaf 71) (ask 9 (leaf 71) (ask 10 (leaf 74)
    (ask 11 (leaf 74) (ask 12 (leaf 71) (ask 13 (leaf 71) (ask 16 (leaf 17)
    (ask 17 (leaf 17) (leaf 74))))))))))))))))) (ask 15 (ask 0 (leaf 72) (ask 1 (leaf 72)
    (ask 2 (leaf 72) (ask 3 (leaf 72) (ask 4 (leaf 73) (ask 5 (leaf 73)
    (ask 6 (leaf 73) (ask 7 (leaf 73) (ask 8 (leaf 71) (ask 9 (leaf 71)
    (ask 10 (leaf 74) (ask 11 (leaf 74) (ask 12 (leaf 71) (ask 13 (leaf 71)
    (ask 16 (leaf 17) (ask 17 (leaf 17) (leaf 74))))))))))))))))) (ask 16 (ask 0 (leaf 75)
    (ask 1 (leaf 75) (ask 2 (leaf 14) (ask 3 (leaf 14) (ask 4 (leaf 15)
    (ask 5 (leaf 15) (ask 6 (leaf 75) (ask 7 (leaf 75) (ask 8 (leaf 14)
    (ask 9 (leaf 14) (ask 10 (leaf 15) (ask 11 (leaf 15) (leaf 76))))))))))))) (ask 17 (ask 0 (leaf 75) (ask 1 (leaf 75) (ask 2 (leaf 14) (ask 3 (leaf 14)
    (ask 4 (leaf 15) (ask 5 (leaf 15) (ask 6 (leaf 75) (ask 7 (leaf 75)
    (ask 8 (leaf 14) (ask 9 (leaf 14) (ask 10 (leaf 15) (ask 11 (leaf 15)
    (leaf 76)))))))))))))
    (ask 8 (ask 0 (leaf 68) (ask 1 (leaf 68) (ask 2 (leaf 14)
    (ask 3 (leaf 14) (ask 4 (leaf 67) (ask 5 (leaf 67) (ask 10 (leaf 68)
    (ask 11 (leaf 68) (ask 18 (leaf 78) (ask 19 (leaf 78) (ask 6 (leaf 67)
    (ask 7 (leaf 67) (leaf 71))))))))))))) (ask 9 (ask 0 (leaf 68) (ask 1 (leaf 68)
    (ask 2 (leaf 14) (ask 3 (leaf 14) (ask 4 (leaf 67) (ask 5 (leaf 67)
    (ask 10 (leaf 68) (ask 11 (leaf 68) (ask 18 (leaf 78) (ask 19 (leaf 78)
    (ask 6 (leaf 67) (ask 7 (leaf 67) (leaf 71))))))))))))) (ask 12 (ask 0 (leaf 70)
    (ask 1 (leaf 70) (ask 2 (leaf 69) (ask 3 (leaf 69) (ask 4 (leaf 70)
    (ask 5 (leaf 70) (ask 6 (leaf 13) (ask 7 (leaf 13) (ask 18 (leaf 76)
    (ask 19 (leaf 76) (leaf 13))))))))))) (ask 13 (ask 0 (leaf 70) (ask 1 (leaf 70) (ask 2 (leaf 69) (ask 3 (leaf 69)
    (ask 4 (leaf 70) (ask 5 (leaf 70) (ask 6 (leaf 13) (ask 7 (leaf 13)
    (ask 18 (leaf 76) (ask 19 (leaf 76) (leaf 13)))))))))))
    (ask 18 (ask 0 (leaf 16) (ask 1 (leaf 16) (ask 2 (leaf 77)
    (ask 3 (leaf 77) (ask 4 (leaf 77) (ask 5 (leaf 77) (ask 6 (leaf 78)
    (ask 7 (leaf 78) (leaf 16))))))))) (ask 19 (ask 0 (leaf 16) (ask 1 (leaf 16)
    (ask 2 (leaf 77) (ask 3 (leaf 77) (ask 4 (leaf 77) (ask 5 (leaf 77)
    (ask 6 (leaf 78) (ask 7 (leaf 78) (leaf 16))))))))) (ask 2 (ask 6 (leaf 66)
    (ask 7 (leaf 66) (ask 10 (leaf 69) (ask 11 (leaf 69) (leaf 65))))) (ask 3 (ask 6 (leaf 66) (ask 7 (leaf 66) (ask 10 (leaf 69) (ask 11 (leaf 69)
    (leaf 65)))))
    (ask 4 (ask 10 (leaf 15) (ask 11 (leaf 15) (ask 0 (leaf 65)
    (ask 1 (leaf 65) (leaf 67))))) (ask 5 (ask 10 (leaf 15) (ask 11 (leaf 15)
    (ask 0 (leaf 65) (ask 1 (leaf 65) (leaf 67))))) (ask 6 (ask 10 (leaf 13)
    (ask 11 (leaf 13) (leaf 66))) (ask 7 (ask 10 (leaf 13) (ask 11 (leaf 13) (leaf 66)))
    (leaf 16)))))))))))))))))
    (ask 23 (ask 14 (ask 0 (leaf 72) (ask 1 (leaf 72)
    (ask 2 (leaf 72) (ask 3 (leaf 72) (ask 4 (leaf 73) (ask 5 (leaf 73)
    (ask 6 (leaf 73) (ask 7 (leaf 73) (ask 8 (leaf 71) (ask 9 (leaf 71)
    (ask 10 (leaf 74) (ask 11 (leaf 74) (ask 12 (leaf 71) (ask 13 (leaf 71)
    (ask 16 (leaf 17) (ask 17 (leaf 17) (leaf 74))))))))))))))))) (ask 15 (ask 0 (leaf 72)
    (ask 1 (leaf 72) (ask 2 (leaf 72) (ask 3 (leaf 72) (ask 4 (leaf 73)
    (ask 5 (leaf 73) (ask 6 (leaf 73) (ask 7 (leaf 73) (ask 8 (leaf 71)
    (ask 9 (leaf 71) (ask 10 (leaf 74) (ask 11 (leaf 74) (ask 12 (leaf 71)
    (ask 13 (leaf 71) (ask 16 (leaf 17) (ask 17 (leaf 17) (leaf 74))))))))))))))))) (ask 16 (ask 0 (leaf 75) (ask 1 (leaf 75) (ask 2 (leaf 14) (ask 3 (leaf 14)
    (ask 4 (leaf 15) (ask 5 (leaf 15) (ask 6 (leaf 75) (ask 7 (leaf 75)
    (ask 8 (leaf 14) (ask 9 (leaf 14) (ask 10 (leaf 15) (ask 11 (leaf 15)
    (leaf 76)))))))))))))
    (ask 17 (ask 0 (leaf 75) (ask 1 (leaf 75) (ask 2 (leaf 14)
    (ask 3 (leaf 14) (ask 4 (leaf 15) (ask 5 (leaf 15) (ask 6 (leaf 75)
    (ask 7 (leaf 75) (ask 8 (leaf 14) (ask 9 (leaf 14) (ask 10 (leaf 15)
    (ask 11 (leaf 15) (leaf 76))))))))))))) (ask 8 (ask 0 (leaf 68) (ask 1 (leaf 68)
    (ask 2 (leaf 14) (ask 3 (leaf 14) (ask 4 (leaf 67) (ask 5 (leaf 67)
    (ask 10 (leaf 68) (ask 11 (leaf 68) (ask 18 (leaf 78) (ask 19 (leaf 78)
    (ask 6 (leaf 67) (ask 7 (leaf 67) (leaf 71))))))))))))) (ask 9 (ask 0 (leaf 68)
    (ask 1 (leaf 68) (ask 2 (leaf 14) (ask 3 (leaf 14) (ask 4 (leaf 67)
    (ask 5 (leaf 67) (ask 10 (leaf 68) (ask 11 (leaf 68) (ask 18 (leaf 78)
    (ask 19 (leaf 78) (ask 6 (leaf 67) (ask 7 (leaf 67) (leaf 71))))))))))))) (ask 12 (ask 0 (leaf 70) (ask 1 (leaf 70) (ask 2 (leaf 69) (ask 3 (leaf 69)
    (ask 4 (leaf 70) (ask 5 (leaf 70) (ask 6 (leaf 13) (ask 7 (leaf 13)
    (ask 18 (leaf 76) (ask 19 (leaf 76) (leaf 13)))))))))))
    (ask 13 (ask 0 (leaf 70) (ask 1 (leaf 70) (ask 2 (leaf 69)
    (ask 3 (leaf 69) (ask 4 (leaf 70) (ask 5 (leaf 70) (ask 6 (leaf 13)
    (ask 7 (leaf 13) (ask 18 (leaf 76) (ask 19 (leaf 76) (leaf 13))))))))))) (ask 18 (ask 0 (leaf 16) (ask 1 (leaf 16)
    (ask 2 (leaf 77) (ask 3 (leaf 77) (ask 4 (leaf 77) (ask 5 (leaf 77)
    (ask 6 (leaf 78) (ask 7 (leaf 78) (leaf 16))))))))) (ask 19 (ask 0 (leaf 16)
    (ask 1 (leaf 16) (ask 2 (leaf 77) (ask 3 (leaf 77) (ask 4 (leaf 77)
    (ask 5 (leaf 77) (ask 6 (leaf 78) (ask 7 (leaf 78) (leaf 16))))))))) (ask 2 (ask 6 (leaf 66) (ask 7 (leaf 66) (ask 10 (leaf 69) (ask 11 (leaf 69)
    (leaf 65)))))
    (ask 3 (ask 6 (leaf 66) (ask 7 (leaf 66) (ask 10 (leaf 69)
    (ask 11 (leaf 69) (leaf 65))))) (ask 4 (ask 10 (leaf 15) (ask 11 (leaf 15)
    (ask 0 (leaf 65) (ask 1 (leaf 65) (leaf 67))))) (ask 5 (ask 10 (leaf 15)
    (ask 11 (leaf 15) (ask 0 (leaf 65) (ask 1 (leaf 65) (leaf 67))))) (ask 6 (ask 10 (leaf 13) (ask 11 (leaf 13) (leaf 66)))
    (ask 7 (ask 10 (leaf 13) (ask 11 (leaf 13) (leaf 66))) (leaf 16))))))))))))))))) (ask 14 (ask 4 (ask 2 (leaf 29)
    (ask 3 (leaf 29) (ask 8 (leaf 30) (ask 9 (leaf 30) (ask 10 (leaf 11)
    (ask 11 (leaf 11) (ask 12 (leaf 33) (ask 13 (leaf 33) (ask 16 (leaf 43)
    (ask 17 (leaf 43) (ask 18 (leaf 43) (ask 19 (leaf 43) (ask 0 (leaf 29)
    (ask 1 (leaf 29) (leaf 30))))))))))))))) (ask 5 (ask 2 (leaf 29) (ask 3 (leaf 29) (ask 8 (leaf 30) (ask 9 (leaf 30)
    (ask 10 (leaf 11) (ask 11 (leaf 11) (ask 12 (leaf 33) (ask 13 (leaf 33)
    (ask 16 (leaf 43) (ask 17 (leaf 43) (ask 18 (leaf 43) (ask 19 (leaf 43)
    (ask 0 (leaf 29) (ask 1 (leaf 29) (leaf 30)))))))))))))))
    (ask 16 (ask 0 (leaf 42) (ask 1 (leaf 42) (ask 2 (leaf 42)
    (ask 3 (leaf 42) (ask 6 (leaf 38) (ask 7 (leaf 38) (ask 10 (leaf 3)
    (ask 11 (leaf 3) (ask 12 (leaf 34) (ask 13 (leaf 34) (ask 18 (leaf 43)
    (ask 19 (leaf 43) (leaf 3))))))))))))) (ask 17 (ask 0 (leaf 42) (ask 1 (leaf 42)
    (ask 2 (leaf 42) (ask 3 (leaf 42) (ask 6 (leaf 38) (ask 7 (leaf 38)
    (ask 10 (leaf 3) (ask 11 (leaf 3) (ask 12 (leaf 34) (ask 13 (leaf 34)
    (ask 18 (leaf 43) (ask 19 (leaf 43) (leaf 3))))))))))))) (ask 18 (ask 0 (leaf 50)
    (ask 1 (leaf 50) (ask 6 (leaf 5) (ask 7 (leaf 5) (ask 8 (leaf 5)
    (ask 9 (leaf 5) (ask 12 (leaf 6) (ask 13 (leaf 6) (leaf 48))))))))) (ask 19 (ask 0 (leaf 50) (ask 1 (leaf 50) (ask 6 (leaf 5) (ask 7 (leaf 5)
    (ask 8 (leaf 5) (ask 9 (leaf 5) (ask 12 (leaf 6) (ask 13 (leaf 6)
    (leaf 48)))))))))
    (ask 0 (ask 6 (leaf 1) (ask 7 (leaf 1) (ask 8 (leaf 31)
    (ask 9 (leaf 31) (ask 10 (leaf 31) (ask 11 (leaf 31) (ask 12 (leaf 33)
    (ask 13 (leaf 33) (leaf 1))))))))) (ask 1 (ask 6 (leaf 1) (ask 7 (leaf 1)
    (ask 8 (leaf 31) (ask 9 (leaf 31) (ask 10 (leaf 31) (ask 11 (leaf 31)
    (ask 12 (leaf 33) (ask 13 (leaf 33) (leaf 1))))))))) (ask 6 (ask 2 (leaf 1)
    (ask 3 (leaf 1) (ask 10 (leaf 32) (ask 11 (leaf 32) (ask 12 (leaf 32)
    (ask 13 (leaf 32) (leaf 5))))))) (ask 7 (ask 2 (leaf 1) (ask 3 (leaf 1) (ask 10 (leaf 32) (ask 11 (leaf 32)
    (ask 12 (leaf 32) (ask 13 (leaf 32) (leaf 5)))))))
    (ask 10 (ask 2 (leaf 28) (ask 3 (leaf 28) (ask 8 (leaf 3)
    (ask 9 (leaf 3) (leaf 28))))) (ask 11 (ask 2 (leaf 28) (ask 3 (leaf 28)
    (ask 8 (leaf 3) (ask 9 (leaf 3) (leaf 28))))) (ask 12 (ask 2 (leaf 6)
    (ask 3 (leaf 6) (leaf 34))) (ask 13 (ask 2 (leaf 6) (ask 3 (leaf 6) (leaf 34)))
    (leaf 10))))))))))))))) (ask 15 (ask 4 (ask 2 (leaf 29) (ask 3 (leaf 29) (ask 8 (leaf 30) (ask 9 (leaf 30)
    (ask 10 (leaf 11) (ask 11 (leaf 11) (ask 12 (leaf 33) (ask 13 (leaf 33)
    (ask 16 (leaf 43) (ask 17 (leaf 43) (ask 18 (leaf 43) (ask 19 (leaf 43)
    (ask 0 (leaf 29) (ask 1 (leaf 29) (leaf 30)))))))))))))))
    (ask 5 (ask 2 (leaf 29) (ask 3 (leaf 29) (ask 8 (leaf 30)
    (ask 9 (leaf 30) (ask 10 (leaf 11) (ask 11 (leaf 11) (ask 12 (leaf 33)
    (ask 13 (leaf 33) (ask 16 (leaf 43) (ask 17 (leaf 43) (ask 18 (leaf 43)
    (ask 19 (leaf 43) (ask 0 (leaf 29) (ask 1 (leaf 29) (leaf 30))))))))))))))) (ask 16 (ask 0 (leaf 42) (ask 1 (leaf 42)
    (ask 2 (leaf 42) (ask 3 (leaf 42) (ask 6 (leaf 38) (ask 7 (leaf 38)
    (ask 10 (leaf 3) (ask 11 (leaf 3) (ask 12 (leaf 34) (ask 13 (leaf 34)
    (ask 18 (leaf 43) (ask 19 (leaf 43) (leaf 3))))))))))))) (ask 17 (ask 0 (leaf 42)
    (ask 1 (leaf 42) (ask 2 (leaf 42) (ask 3 (leaf 42) (ask 6 (leaf 38)
    (ask 7 (leaf 38) (ask 10 (leaf 3) (ask 11 (leaf 3) (ask 12 (leaf 34)
    (ask 13 (leaf 34) (ask 18 (leaf 43) (ask 19 (leaf 43) (leaf 3))))))))))))) (ask 18 (ask 0 (leaf 50) (ask 1 (leaf 50) (ask 6 (leaf 5) (ask 7 (leaf 5)
    (ask 8 (leaf 5) (ask 9 (leaf 5) (ask 12 (leaf 6) (ask 13 (leaf 6)
    (leaf 48)))))))))
    (ask 19 (ask 0 (leaf 50) (ask 1 (leaf 50) (ask 6 (leaf 5)
    (ask 7 (leaf 5) (ask 8 (leaf 5) (ask 9 (leaf 5) (ask 12 (leaf 6)
    (ask 13 (leaf 6) (leaf 48))))))))) (ask 0 (ask 6 (leaf 1) (ask 7 (leaf 1)
    (ask 8 (leaf 31) (ask 9 (leaf 31) (ask 10 (leaf 31) (ask 11 (leaf 31)
    (ask 12 (leaf 33) (ask 13 (leaf 33) (leaf 1))))))))) (ask 1 (ask 6 (leaf 1)
    (ask 7 (leaf 1) (ask 8 (leaf 31) (ask 9 (leaf 31) (ask 10 (leaf 31)
    (ask 11 (leaf 31) (ask 12 (leaf 33) (ask 13 (leaf 33) (leaf 1))))))))) (ask 6 (ask 2 (leaf 1) (ask 3 (leaf 1) (ask 10 (leaf 32) (ask 11 (leaf 32)
    (ask 12 (leaf 32) (ask 13 (leaf 32) (leaf 5)))))))
    (ask 7 (ask 2 (leaf 1) (ask 3 (leaf 1) (ask 10 (leaf 32)
    (ask 11 (leaf 32) (ask 12 (leaf 32) (ask 13 (leaf 32) (leaf 5))))))) (ask 10 (ask 2 (leaf 28) (ask 3 (leaf 28)
    (ask 8 (leaf 3) (ask 9 (leaf 3) (leaf 28))))) (ask 11 (ask 2 (leaf 28)
    (ask 3 (leaf 28) (ask 8 (leaf 3) (ask 9 (leaf 3) (leaf 28))))) (ask 12 (ask 2 (leaf 6) (ask 3 (leaf 6) (leaf 34)))
    (ask 13 (ask 2 (leaf 6) (ask 3 (leaf 6) (leaf 34))) (leaf 10))))))))))))))) (ask 16 (ask 6 (ask 2 (leaf 36) (ask 3 (leaf 36) (ask 8 (leaf 38)
    (ask 9 (leaf 38) (ask 10 (leaf 8) (ask 11 (leaf 8) (ask 12 (leaf 2)
    (ask 13 (leaf 2) (ask 18 (leaf 8) (ask 19 (leaf 8) (ask 0 (leaf 36)
    (ask 1 (leaf 36) (leaf 2))))))))))))) (ask 7 (ask 2 (leaf 36) (ask 3 (leaf 36)
    (ask 8 (leaf 38) (ask 9 (leaf 38) (ask 10 (leaf 8) (ask 11 (leaf 8)
    (ask 12 (leaf 2) (ask 13 (leaf 2) (ask 18 (leaf 8) (ask 19 (leaf 8)
    (ask 0 (leaf 36) (ask 1 (leaf 36) (leaf 2))))))))))))) (ask 10 (ask 0 (leaf 39)
    (ask 1 (leaf 39) (ask 2 (leaf 39) (ask 3 (leaf 39) (ask 4 (leaf 15)
    (ask 5 (leaf 15) (ask 12 (leaf 41) (ask 13 (leaf 41) (ask 8 (leaf 3)
    (ask 9 (leaf 3) (leaf 8))))))))))) (ask 11 (ask 0 (leaf 39) (ask 1 (leaf 39) (ask 2 (leaf 39) (ask 3 (leaf 39)
    (ask 4 (leaf 15) (ask 5 (leaf 15) (ask 12 (leaf 41) (ask 13 (leaf 41)
    (ask 8 (leaf 3) (ask 9 (leaf 3) (leaf 8)))))))))))
    (ask 12 (ask 0 (leaf 40) (ask 1 (leaf 40) (ask 2 (leaf 40)
    (ask 3 (leaf 40) (ask 4 (leaf 2) (ask 5 (leaf 2) (ask 8 (leaf 34)
    (ask 9 (leaf 34) (leaf 41))))))))) (ask 13 (ask 0 (leaf 40) (ask 1 (leaf 40)
    (ask 2 (leaf 40) (ask 3 (leaf 40) (ask 4 (leaf 2) (ask 5 (leaf 2)
    (ask 8 (leaf 34) (ask 9 (leaf 34) (leaf 41))))))))) (ask 4 (ask 2 (leaf 35)
    (ask 3 (leaf 35) (ask 8 (leaf 37) (ask 9 (leaf 37) (leaf 7))))) (ask 5 (ask 2 (leaf 35) (ask 3 (leaf 35) (ask 8 (leaf 37) (ask 9 (leaf 37)
    (leaf 7)))))
    (ask 8 (ask 0 (leaf 37) (ask 1 (leaf 37) (leaf 51))) (ask 9 (ask 0 (leaf 37) (ask 1 (leaf 37)
    (leaf 51))) (ask 18 (ask 0 (leaf 7)
    (ask 1 (leaf 7) (leaf 51))) (ask 19 (ask 0 (leaf 7) (ask 1 (leaf 7) (leaf 51)))
    (leaf 35)))))))))))))
    (ask 17 (ask 6 (ask 2 (leaf 36) (ask 3 (leaf 36)
    (ask 8 (leaf 38) (ask 9 (leaf 38) (ask 10 (leaf 8) (ask 11 (leaf 8)
    (ask 12 (leaf 2) (ask 13 (leaf 2) (ask 18 (leaf 8) (ask 19 (leaf 8)
    (ask 0 (leaf 36) (ask 1 (leaf 36) (leaf 2))))))))))))) (ask 7 (ask 2 (leaf 36)
    (ask 3 (leaf 36) (ask 8 (leaf 38) (ask 9 (leaf 38) (ask 10 (leaf 8)
    (ask 11 (leaf 8) (ask 12 (leaf 2) (ask 13 (leaf 2) (ask 18 (leaf 8)
    (ask 19 (leaf 8) (ask 0 (leaf 36) (ask 1 (leaf 36) (leaf 2))))))))))))) (ask 10 (ask 0 (leaf 39) (ask 1 (leaf 39) (ask 2 (leaf 39) (ask 3 (leaf 39)
    (ask 4 (leaf 15) (ask 5 (leaf 15) (ask 12 (leaf 41) (ask 13 (leaf 41)
    (ask 8 (leaf 3) (ask 9 (leaf 3) (leaf 8)))))))))))
    (ask 11 (ask 0 (leaf 39) (ask 1 (leaf 39) (ask 2 (leaf 39)
    (ask 3 (leaf 39) (ask 4 (leaf 15) (ask 5 (leaf 15) (ask 12 (leaf 41)
    (ask 13 (leaf 41) (ask 8 (leaf 3) (ask 9 (leaf 3) (leaf 8))))))))))) (ask 12 (ask 0 (leaf 40) (ask 1 (leaf 40)
    (ask 2 (leaf 40) (ask 3 (leaf 40) (ask 4 (leaf 2) (ask 5 (leaf 2)
    (ask 8 (leaf 34) (ask 9 (leaf 34) (leaf 41))))))))) (ask 13 (ask 0 (leaf 40)
    (ask 1 (leaf 40) (ask 2 (leaf 40) (ask 3 (leaf 40) (ask 4 (leaf 2)
    (ask 5 (leaf 2) (ask 8 (leaf 34) (ask 9 (leaf 34) (leaf 41))))))))) (ask 4 (ask 2 (leaf 35) (ask 3 (leaf 35) (ask 8 (leaf 37) (ask 9 (leaf 37)
    (leaf 7)))))
    (ask 5 (ask 2 (leaf 35) (ask 3 (leaf 35) (ask 8 (leaf 37)
    (ask 9 (leaf 37) (leaf 7))))) (ask 8 (ask 0 (leaf 37) (ask 1 (leaf 37)
    (leaf 51))) (ask 9 (ask 0 (leaf 37)
    (ask 1 (leaf 37) (leaf 51))) (ask 18 (ask 0 (leaf 7) (ask 1 (leaf 7) (leaf 51)))
    (ask 19 (ask 0 (leaf 7) (ask 1 (leaf 7) (leaf 51))) (leaf 35))))))))))))) (ask 18 (ask 0 (ask 6 (leaf 4)
    (ask 7 (leaf 4) (ask 8 (leaf 46) (ask 9 (leaf 46) (ask 10 (leaf 16)
    (ask 11 (leaf 16) (ask 12 (leaf 4) (ask 13 (leaf 4) (leaf 44))))))))) (ask 1 (ask 6 (leaf 4) (ask 7 (leaf 4) (ask 8 (leaf 46) (ask 9 (leaf 46)
    (ask 10 (leaf 16) (ask 11 (leaf 16) (ask 12 (leaf 4) (ask 13 (leaf 4)
    (leaf 44)))))))))
    (ask 6 (ask 4 (leaf 45) (ask 5 (leaf 45) (ask 10 (leaf 8)
    (ask 11 (leaf 8) (ask 12 (leaf 4) (ask 13 (leaf 4) (ask 2 (leaf 45)
    (ask 3 (leaf 45) (leaf 5))))))))) (ask 7 (ask 4 (leaf 45) (ask 5 (leaf 45)
    (ask 10 (leaf 8) (ask 11 (leaf 8) (ask 12 (leaf 4) (ask 13 (leaf 4)
    (ask 2 (leaf 45) (ask 3 (leaf 45) (leaf 5))))))))) (ask 8 (ask 4 (leaf 47)
    (ask 5 (leaf 47) (ask 10 (leaf 47) (ask 11 (leaf 47) (ask 12 (leaf 12)
    (ask 13 (leaf 12) (leaf 46))))))) (ask 9 (ask 4 (leaf 47) (ask 5 (leaf 47) (ask 10 (leaf 47) (ask 11 (leaf 47)
    (ask 12 (leaf 12) (ask 13 (leaf 12) (leaf 46)))))))
    (ask 4 (ask 10 (leaf 47) (ask 11 (leaf 47) (ask 12 (leaf 49)
    (ask 13 (leaf 49) (leaf 44))))) (ask 5 (ask 10 (leaf 47) (ask 11 (leaf 47)
    (ask 12 (leaf 49) (ask 13 (leaf 49) (leaf 44))))) (ask 10 (ask 2 (leaf 48)
    (ask 3 (leaf 48) (leaf 41))) (ask 11 (ask 2 (leaf 48) (ask 3 (leaf 48) (leaf 41)))
    (leaf 6))))))))))) (ask 19 (ask 0 (ask 6 (leaf 4) (ask 7 (leaf 4) (ask 8 (leaf 46) (ask 9 (leaf 46)
    (ask 10 (leaf 16) (ask 11 (leaf 16) (ask 12 (leaf 4) (ask 13 (leaf 4)
    (leaf 44)))))))))
    (ask 1 (ask 6 (leaf 4) (ask 7 (leaf 4) (ask 8 (leaf 46)
    (ask 9 (leaf 46) (ask 10 (leaf 16) (ask 11 (leaf 16) (ask 12 (leaf 4)
    (ask 13 (leaf 4) (leaf 44))))))))) (ask 6 (ask 4 (leaf 45) (ask 5 (leaf 45)
    (ask 10 (leaf 8) (ask 11 (leaf 8) (ask 12 (leaf 4) (ask 13 (leaf 4)
    (ask 2 (leaf 45) (ask 3 (leaf 45) (leaf 5))))))))) (ask 7 (ask 4 (leaf 45)
    (ask 5 (leaf 45) (ask 10 (leaf 8) (ask 11 (leaf 8) (ask 12 (leaf 4)
    (ask 13 (leaf 4) (ask 2 (leaf 45) (ask 3 (leaf 45) (leaf 5))))))))) (ask 8 (ask 4 (leaf 47) (ask 5 (leaf 47) (ask 10 (leaf 47) (ask 11 (leaf 47)
    (ask 12 (leaf 12) (ask 13 (leaf 12) (leaf 46)))))))
    (ask 9 (ask 4 (leaf 47) (ask 5 (leaf 47) (ask 10 (leaf 47)
    (ask 11 (leaf 47) (ask 12 (leaf 12) (ask 13 (leaf 12) (leaf 46))))))) (ask 4 (ask 10 (leaf 47) (ask 11 (leaf 47)
    (ask 12 (leaf 49) (ask 13 (leaf 49) (leaf 44))))) (ask 5 (ask 10 (leaf 47)
    (ask 11 (leaf 47) (ask 12 (leaf 49) (ask 13 (leaf 49) (leaf 44))))) (ask 10 (ask 2 (leaf 48) (ask 3 (leaf 48) (leaf 41)))
    (ask 11 (ask 2 (leaf 48) (ask 3 (leaf 48) (leaf 41))) (leaf 6))))))))))) (ask 12 (ask 4 (ask 2 (leaf 25) (ask 3 (leaf 25) (ask 6 (leaf 2)
    (ask 7 (leaf 2) (ask 8 (leaf 27) (ask 9 (leaf 27) (ask 10 (leaf 27)
    (ask 11 (leaf 27) (leaf 25))))))))) (ask 5 (ask 2 (leaf 25) (ask 3 (leaf 25)
    (ask 6 (leaf 2) (ask 7 (leaf 2) (ask 8 (leaf 27) (ask 9 (leaf 27)
    (ask 10 (leaf 27) (ask 11 (leaf 27) (leaf 25))))))))) (ask 0 (ask 6 (leaf 4)
    (ask 7 (leaf 4) (ask 8 (leaf 24) (ask 9 (leaf 24) (ask 10 (leaf 24)
    (ask 11 (leaf 24) (leaf 25))))))) (ask 1 (ask 6 (leaf 4) (ask 7 (leaf 4) (ask 8 (leaf 24) (ask 9 (leaf 24)
    (ask 10 (leaf 24) (ask 11 (leaf 24) (leaf 25)))))))
    (ask 2 (ask 6 (leaf 26) (ask 7 (leaf 26) (ask 8 (leaf 26)
    (ask 9 (leaf 26) (leaf 28))))) (ask 3 (ask 6 (leaf 26) (ask 7 (leaf 26)
    (ask 8 (leaf 26) (ask 9 (leaf 26) (leaf 28))))) (ask 6 (ask 8 (leaf 26)
    (ask 9 (leaf 26) (leaf 13))) (ask 7 (ask 8 (leaf 26) (ask 9 (leaf 26) (leaf 13)))
    (leaf 24)))))))))
    (ask 13 (ask 4 (ask 2 (leaf 25) (ask 3 (leaf 25)
    (ask 6 (leaf 2) (ask 7 (leaf 2) (ask 8 (leaf 27) (ask 9 (leaf 27)
    (ask 10 (leaf 27) (ask 11 (leaf 27) (leaf 25))))))))) (ask 5 (ask 2 (leaf 25)
    (ask 3 (leaf 25) (ask 6 (leaf 2) (ask 7 (leaf 2) (ask 8 (leaf 27)
    (ask 9 (leaf 27) (ask 10 (leaf 27) (ask 11 (leaf 27) (leaf 25))))))))) (ask 0 (ask 6 (leaf 4) (ask 7 (leaf 4) (ask 8 (leaf 24) (ask 9 (leaf 24)
    (ask 10 (leaf 24) (ask 11 (leaf 24) (leaf 25)))))))
    (ask 1 (ask 6 (leaf 4) (ask 7 (leaf 4) (ask 8 (leaf 24)
    (ask 9 (leaf 24) (ask 10 (leaf 24) (ask 11 (leaf 24) (leaf 25))))))) (ask 2 (ask 6 (leaf 26) (ask 7 (leaf 26)
    (ask 8 (leaf 26) (ask 9 (leaf 26) (leaf 28))))) (ask 3 (ask 6 (leaf 26)
    (ask 7 (leaf 26) (ask 8 (leaf 26) (ask 9 (leaf 26) (leaf 28))))) (ask 6 (ask 8 (leaf 26) (ask 9 (leaf 26) (leaf 13)))
    (ask 7 (ask 8 (leaf 26) (ask 9 (leaf 26) (leaf 13))) (leaf 24))))))))) (ask 10 (ask 6 (ask 0 (leaf 22)
    (ask 1 (leaf 22) (ask 2 (leaf 22) (ask 3 (leaf 22) (leaf 23))))) (ask 7 (ask 0 (leaf 22) (ask 1 (leaf 22) (ask 2 (leaf 22) (ask 3 (leaf 22)
    (leaf 23)))))
    (ask 0 (ask 4 (leaf 21) (ask 5 (leaf 21) (ask 8 (leaf 24)
    (ask 9 (leaf 24) (leaf 21))))) (ask 1 (ask 4 (leaf 21) (ask 5 (leaf 21)
    (ask 8 (leaf 24) (ask 9 (leaf 24) (leaf 21))))) (leaf 0))))) (ask 11 (ask 6 (ask 0 (leaf 22) (ask 1 (leaf 22) (ask 2 (leaf 22) (ask 3 (leaf 22)
    (leaf 23)))))
    (ask 7 (ask 0 (leaf 22) (ask 1 (leaf 22) (ask 2 (leaf 22)
    (ask 3 (leaf 22) (leaf 23))))) (ask 0 (ask 4 (leaf 21) (ask 5 (leaf 21)
    (ask 8 (leaf 24) (ask 9 (leaf 24) (leaf 21))))) (ask 1 (ask 4 (leaf 21)
    (ask 5 (leaf 21) (ask 8 (leaf 24) (ask 9 (leaf 24) (leaf 21))))) (leaf 0))))) (ask 6 (ask 0 (ask 4 (leaf 18) (ask 5 (leaf 18) (ask 8 (leaf 9)
    (ask 9 (leaf 9) (leaf 1))))) (ask 1 (ask 4 (leaf 18) (ask 5 (leaf 18)
    (ask 8 (leaf 9) (ask 9 (leaf 9) (leaf 1))))) (leaf 20)))
    (ask 7 (ask 0 (ask 4 (leaf 18) (ask 5 (leaf 18)
    (ask 8 (leaf 9) (ask 9 (leaf 9) (leaf 1))))) (ask 1 (ask 4 (leaf 18)
    (ask 5 (leaf 18) (ask 8 (leaf 9) (ask 9 (leaf 9) (leaf 1))))) (leaf 20))) (leaf 19)))))))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ranksB : rankOK C A basesB = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem coverageB : valid B basesB planB [] 0 = true := by decide +kernel

end GUPB

/- CutC -/

-- Finite certificates checked by the kernel.
namespace GUPB
open Plan

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def basesC : Bases :=
  [[6, 2, 9, 14, 7, 15, 16, 20, 11, 12, 17, 19, 4, 21, 22, 23],
   [5, 3, 6, 8, 7, 10, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23],
   [0, 2, 8, 6, 10, 3, 13, 14, 11, 16, 18, 19, 4, 21, 22, 23],
   [0, 2, 8, 6, 7, 3, 23, 14, 12, 11, 15, 16, 19, 21, 22, 1],
   [0, 2, 8, 6, 1, 3, 9, 10, 13, 14, 16, 17, 18, 21, 22, 23],
   [6, 8, 13, 10, 7, 1, 14, 15, 11, 12, 16, 18, 4, 21, 22, 23],
   [5, 2, 9, 17, 7, 3, 10, 15, 12, 11, 1, 18, 19, 20, 22, 23],
   [0, 2, 8, 16, 1, 9, 15, 3, 12, 11, 17, 19, 4, 20, 22, 23],
   [0, 5, 6, 9, 7, 10, 13, 14, 11, 12, 15, 17, 19, 20, 22, 23],
   [0, 2, 5, 9, 1, 7, 10, 3, 13, 14, 15, 17, 18, 20, 22, 23],
   [0, 3, 5, 8, 7, 9, 13, 16, 12, 11, 18, 19, 4, 20, 21, 23],
   [0, 3, 8, 6, 7, 1, 9, 16, 12, 14, 17, 19, 4, 20, 21, 23],
   [0, 2, 5, 9, 10, 13, 14, 15, 11, 12, 16, 19, 4, 20, 21, 23],
   [5, 3, 8, 13, 7, 1, 14, 16, 11, 12, 17, 18, 4, 20, 21, 23],
   [0, 5, 6, 8, 1, 9, 13, 14, 11, 16, 17, 18, 4, 19, 21, 23],
   [0, 2, 10, 13, 7, 3, 14, 15, 11, 12, 16, 18, 4, 19, 21, 23],
   [0, 3, 5, 8, 7, 9, 10, 15, 11, 12, 16, 18, 4, 19, 20, 23],
   [5, 6, 8, 10, 1, 9, 13, 15, 12, 17, 18, 19, 4, 20, 21, 22],
   [0, 2, 5, 6, 7, 10, 13, 15, 12, 16, 17, 19, 4, 20, 21, 22],
   [0, 2, 5, 6, 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 21, 22],
   [5, 3, 6, 10, 1, 13, 14, 15, 11, 12, 17, 18, 4, 20, 21, 22],
   [5, 2, 8, 13, 1, 3, 9, 10, 11, 14, 17, 18, 4, 19, 21, 22],
   [0, 2, 5, 8, 1, 7, 9, 10, 15, 16, 17, 18, 4, 19, 20, 22],
   [6, 2, 9, 10, 1, 3, 13, 14, 11, 12, 15, 17, 18, 19, 20, 22],
   [0, 2, 5, 6, 1, 3, 10, 7, 11, 12, 13, 14, 17, 18, 19, 23],
   [0, 5, 6, 9, 7, 1, 13, 14, 12, 16, 17, 18, 4, 19, 20, 23],
   [0, 2, 9, 6, 7, 14, 16, 20, 15, 11, 17, 19, 4, 21, 22, 23],
   [0, 2, 5, 6, 7, 9, 10, 13, 11, 12, 14, 16, 4, 17, 21, 22],
   [0, 2, 8, 6, 7, 3, 9, 1, 11, 12, 14, 15, 4, 17, 21, 22],
   [5, 3, 6, 8, 7, 1, 10, 14, 15, 16, 17, 18, 20, 21, 22, 23],
   [5, 3, 6, 8, 7, 1, 10, 13, 11, 12, 16, 17, 4, 20, 22, 23],
   [5, 2, 6, 8, 7, 3, 9, 1, 10, 13, 14, 15, 16, 20, 21, 23],
   [0, 2, 5, 6, 1, 3, 9, 10, 11, 16, 17, 19, 4, 21, 22, 23],
   [0, 2, 8, 6, 7, 3, 10, 1, 12, 13, 15, 18, 4, 19, 22, 23],
   [0, 2, 5, 8, 1, 7, 10, 3, 11, 12, 16, 17, 4, 18, 22, 23],
   [5, 2, 6, 9, 7, 3, 14, 1, 12, 11, 15, 18, 19, 20, 22, 23],
   [0, 2, 5, 6, 8, 3, 9, 13, 11, 16, 17, 18, 4, 19, 22, 23],
   [0, 3, 5, 6, 1, 7, 8, 9, 11, 12, 13, 14, 17, 18, 19, 21],
   [5, 3, 8, 13, 10, 9, 2, 7, 14, 15, 16, 18, 19, 20, 21, 23],
   [0, 2, 8, 10, 7, 3, 9, 13, 11, 12, 14, 15, 4, 18, 20, 21],
   [0, 2, 8, 6, 7, 1, 9, 10, 12, 13, 16, 18, 4, 19, 21, 22],
   [5, 3, 6, 8, 14, 2, 9, 15, 12, 11, 18, 19, 4, 20, 21, 22],
   [5, 2, 6, 8, 1, 3, 9, 10, 11, 12, 13, 14, 4, 15, 17, 20],
   [0, 2, 10, 6, 7, 3, 13, 1, 11, 15, 16, 18, 4, 19, 21, 22],
   [0, 2, 5, 6, 1, 9, 10, 13, 12, 15, 16, 18, 4, 19, 20, 21],
   [5, 2, 6, 8, 14, 9, 16, 17, 11, 12, 18, 20, 4, 21, 22, 23],
   [5, 2, 9, 13, 7, 1, 16, 15, 12, 11, 17, 18, 4, 21, 22, 23],
   [5, 2, 6, 8, 1, 9, 13, 14, 11, 12, 15, 16, 18, 19, 22, 23],
   [5, 2, 6, 9, 1, 3, 10, 15, 11, 12, 16, 17, 4, 19, 20, 21],
   [0, 2, 5, 6, 1, 7, 13, 14, 11, 12, 15, 16, 19, 20, 21, 22],
   [0, 6, 8, 10, 7, 9, 14, 15, 11, 12, 16, 17, 18, 19, 21, 22],
   [10, 9, 13, 14, 15, 8, 16, 18, 11, 17, 12, 19, 20, 21, 22, 23],
   [0, 13, 10, 14, 1, 15, 16, 17, 11, 12, 18, 19, 20, 21, 22, 23],
   [0, 2, 5, 13, 14, 3, 15, 16, 12, 17, 18, 19, 20, 21, 22, 23],
   [13, 9, 3, 14, 7, 15, 16, 17, 12, 18, 19, 20, 4, 21, 22, 23],
   [10, 13, 14, 16, 7, 15, 17, 1, 11, 18, 19, 20, 4, 21, 22, 23],
   [5, 3, 8, 14, 1, 15, 16, 17, 11, 18, 19, 20, 4, 21, 22, 23],
   [0, 5, 6, 10, 14, 15, 16, 17, 11, 12, 18, 19, 20, 21, 22, 23],
   [5, 3, 6, 9, 10, 2, 15, 16, 12, 17, 18, 19, 20, 21, 22, 23],
   [6, 3, 10, 13, 7, 15, 16, 17, 11, 12, 18, 19, 20, 21, 22, 23],
   [5, 3, 6, 8, 1, 13, 15, 17, 11, 18, 19, 20, 4, 21, 22, 23],
   [10, 9, 2, 13, 7, 14, 16, 17, 11, 12, 18, 19, 20, 21, 22, 23],
   [5, 2, 8, 13, 10, 7, 14, 17, 12, 18, 19, 20, 4, 21, 22, 23],
   [0, 6, 8, 10, 1, 9, 7, 17, 12, 11, 18, 19, 20, 21, 22, 23],
   [0, 5, 13, 8, 7, 9, 14, 15, 17, 18, 19, 20, 4, 21, 22, 23],
   [0, 2, 8, 6, 7, 3, 10, 15, 17, 18, 19, 20, 4, 21, 22, 23],
   [0, 3, 5, 6, 1, 9, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23],
   [5, 2, 6, 8, 7, 1, 9, 10, 15, 16, 18, 19, 20, 21, 22, 23],
   [5, 3, 6, 9, 7, 1, 10, 14, 12, 11, 18, 19, 20, 21, 22, 23],
   [5, 8, 10, 13, 1, 9, 7, 14, 11, 15, 19, 20, 4, 21, 22, 23],
   [0, 3, 5, 8, 1, 10, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23],
   [0, 2, 5, 8, 1, 7, 10, 3, 12, 13, 17, 19, 20, 21, 22, 23],
   [0, 2, 5, 8, 10, 9, 3, 13, 11, 12, 16, 20, 4, 21, 22, 23],
   [0, 2, 9, 6, 7, 1, 10, 17, 11, 12, 18, 20, 4, 21, 22, 23],
   [5, 3, 6, 9, 7, 2, 14, 15, 12, 11, 16, 18, 4, 21, 22, 23],
   [5, 3, 9, 13, 10, 7, 14, 15, 12, 16, 17, 18, 19, 21, 22, 23],
   [0, 3, 5, 6, 1, 7, 8, 9, 12, 15, 16, 17, 19, 21, 22, 23],
   [5, 2, 8, 13, 10, 9, 7, 14, 12, 11, 15, 17, 4, 19, 22, 23],
   [0, 6, 8, 13, 14, 15, 16, 17, 12, 11, 18, 19, 4, 20, 22, 23],
   [6, 3, 8, 10, 13, 9, 14, 15, 16, 17, 18, 19, 4, 20, 22, 23],
   [0, 2, 8, 6, 7, 3, 10, 1, 13, 14, 16, 19, 4, 20, 22, 23],
   [0, 2, 8, 6, 7, 9, 13, 14, 12, 11, 15, 16, 4, 18, 20, 23],
   [6, 8, 13, 10, 1, 9, 7, 14, 11, 12, 15, 16, 17, 18, 19, 23],
   [0, 2, 8, 6, 1, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23],
   [0, 2, 5, 6, 1, 7, 10, 15, 11, 16, 17, 18, 19, 20, 21, 23],
   [0, 2, 8, 6, 7, 1, 9, 10, 15, 17, 18, 19, 4, 20, 21, 23],
   [0, 2, 5, 6, 1, 3, 10, 7, 11, 12, 15, 16, 4, 17, 21, 23],
   [0, 3, 5, 8, 1, 7, 9, 10, 13, 14, 15, 16, 4, 17, 18, 19],
   [0, 2, 5, 13, 7, 3, 14, 15, 11, 16, 17, 18, 19, 20, 21, 22],
   [0, 3, 5, 8, 1, 7, 10, 14, 11, 12, 16, 19, 4, 20, 21, 22],
   [0, 2, 5, 6, 7, 3, 8, 13, 11, 14, 16, 17, 4, 19, 20, 22],
   [5, 3, 6, 8, 7, 10, 13, 14, 12, 11, 15, 16, 4, 18, 19, 20]]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def planC : Plan :=
  (ask 19 (ask 7 (ask 2 (leaf 20)
    (ask 3 (leaf 45) (ask 4 (leaf 4) (ask 5 (leaf 4) (ask 6 (leaf 72)
    (ask 8 (leaf 20) (ask 9 (leaf 20) (ask 10 (leaf 45) (ask 11 (leaf 4)
    (ask 12 (leaf 4) (ask 13 (leaf 45) (ask 14 (leaf 72) (ask 17 (leaf 72)
    (ask 20 (leaf 4) (ask 21 (leaf 42) (ask 22 (leaf 42) (ask 1 (leaf 45)
    (ask 16 (leaf 20) (ask 18 (leaf 42) (ask 23 (leaf 20) (leaf 45))))))))))))))))))))) (ask 21 (ask 1 (leaf 81) (ask 2 (leaf 30) (ask 3 (leaf 81) (ask 4 (leaf 9)
    (ask 5 (leaf 81) (ask 8 (leaf 9) (ask 10 (leaf 81) (ask 11 (leaf 9)
    (ask 12 (leaf 9) (ask 13 (leaf 34) (ask 17 (leaf 81) (ask 20 (leaf 34)
    (ask 23 (leaf 42) (ask 0 (leaf 30) (ask 6 (leaf 34) (ask 9 (leaf 30)
    (ask 14 (leaf 30) (ask 15 (leaf 30) (leaf 42)))))))))))))))))))
    (ask 2 (ask 1 (leaf 1) (ask 3 (leaf 5) (ask 5 (leaf 5)
    (ask 6 (leaf 13) (ask 8 (leaf 20) (ask 10 (leaf 13) (ask 13 (leaf 29)
    (ask 14 (leaf 30) (ask 16 (leaf 20) (ask 17 (leaf 5) (ask 18 (leaf 30)
    (ask 20 (leaf 5) (ask 22 (leaf 13) (ask 23 (leaf 20) (ask 4 (leaf 1)
    (ask 11 (leaf 1) (ask 12 (leaf 1) (leaf 13)))))))))))))))))) (ask 4 (ask 1 (leaf 1) (ask 3 (leaf 19)
    (ask 5 (leaf 4) (ask 6 (leaf 9) (ask 8 (leaf 9) (ask 10 (leaf 19)
    (ask 13 (leaf 29) (ask 14 (leaf 19) (ask 15 (leaf 4) (ask 16 (leaf 9)
    (ask 17 (leaf 31) (ask 18 (leaf 31) (ask 20 (leaf 4) (ask 22 (leaf 31)
    (ask 23 (leaf 19) (leaf 1)))))))))))))))) (ask 5 (ask 0 (leaf 5)
    (ask 6 (leaf 39) (ask 8 (leaf 73) (ask 9 (leaf 5) (ask 11 (leaf 4)
    (ask 12 (leaf 4) (ask 14 (leaf 73) (ask 18 (leaf 28) (ask 1 (leaf 39)
    (ask 10 (leaf 28) (ask 13 (leaf 28) (ask 15 (leaf 4) (ask 22 (leaf 39)
    (ask 23 (leaf 28) (ask 3 (leaf 5) (ask 16 (leaf 28) (leaf 5))))))))))))))))) (ask 6 (ask 3 (leaf 46) (ask 11 (leaf 9) (ask 12 (leaf 9) (ask 13 (leaf 34)
    (ask 18 (leaf 72) (ask 23 (leaf 39) (ask 0 (leaf 13) (ask 1 (leaf 39)
    (ask 8 (leaf 9) (ask 9 (leaf 13) (ask 10 (leaf 13) (ask 16 (leaf 9)
    (ask 17 (leaf 39) (ask 20 (leaf 34) (ask 22 (leaf 13) (leaf 34))))))))))))))))
    (ask 11 (ask 1 (leaf 1) (ask 3 (leaf 19) (ask 8 (leaf 9)
    (ask 10 (leaf 19) (ask 13 (leaf 29) (ask 14 (leaf 19) (ask 15 (leaf 4)
    (ask 16 (leaf 9) (ask 17 (leaf 31) (ask 18 (leaf 31) (ask 20 (leaf 4)
    (ask 22 (leaf 31) (ask 23 (leaf 19) (leaf 1)))))))))))))) (ask 12 (ask 1 (leaf 1) (ask 3 (leaf 19)
    (ask 8 (leaf 9) (ask 10 (leaf 19) (ask 13 (leaf 29) (ask 14 (leaf 19)
    (ask 15 (leaf 4) (ask 16 (leaf 9) (ask 17 (leaf 31) (ask 18 (leaf 31)
    (ask 20 (leaf 4) (ask 22 (leaf 31) (ask 23 (leaf 19) (leaf 1)))))))))))))) (ask 16 (ask 1 (leaf 39)
    (ask 3 (leaf 73) (ask 9 (leaf 20) (ask 10 (leaf 28) (ask 14 (leaf 73)
    (ask 15 (leaf 73) (ask 17 (leaf 39) (ask 20 (leaf 28) (ask 0 (leaf 20)
    (ask 13 (leaf 28) (ask 18 (leaf 28) (ask 22 (leaf 39) (leaf 20))))))))))))) (ask 17 (ask 8 (leaf 74) (ask 9 (leaf 5) (ask 13 (leaf 74) (ask 14 (leaf 72)
    (ask 15 (leaf 72) (ask 23 (leaf 39) (ask 3 (leaf 5) (ask 10 (leaf 74)
    (ask 18 (leaf 31) (ask 20 (leaf 5) (ask 0 (leaf 5) (leaf 39))))))))))))
    (ask 22 (ask 3 (leaf 81) (ask 8 (leaf 86) (ask 13 (leaf 86)
    (ask 14 (leaf 86) (ask 15 (leaf 13) (ask 20 (leaf 86) (ask 1 (leaf 39)
    (ask 9 (leaf 13) (ask 10 (leaf 13) (leaf 42)))))))))) (ask 23 (ask 9 (leaf 20) (ask 13 (leaf 28)
    (ask 14 (leaf 19) (ask 15 (leaf 27) (ask 0 (leaf 20) (ask 1 (leaf 27)
    (ask 3 (leaf 19) (ask 8 (leaf 20) (leaf 28))))))))) (ask 1 (ask 9 (leaf 1)
    (ask 14 (leaf 72) (ask 8 (leaf 27) (ask 13 (leaf 45) (ask 18 (leaf 27)
    (ask 20 (leaf 27) (leaf 45))))))) (ask 3 (ask 9 (leaf 5) (ask 18 (leaf 27) (ask 13 (leaf 45) (ask 0 (leaf 5)
    (ask 8 (leaf 27) (ask 14 (leaf 19) (ask 15 (leaf 27) (leaf 46))))))))
    (ask 8 (ask 9 (leaf 20) (ask 10 (leaf 46) (ask 15 (leaf 27)
    (ask 18 (leaf 27) (ask 0 (leaf 20) (leaf 86)))))) (ask 10 (ask 9 (leaf 13) (ask 18 (leaf 28)
    (ask 14 (leaf 19) (ask 15 (leaf 13) (leaf 74))))) (ask 13 (ask 18 (leaf 28)
    (ask 0 (leaf 29) (leaf 34))) (ask 14 (ask 0 (leaf 30) (ask 9 (leaf 30) (ask 18 (leaf 30) (leaf 34))))
    (ask 18 (ask 9 (leaf 30) (ask 0 (leaf 30) (leaf 27))) (ask 9 (ask 15 (leaf 13) (leaf 5)) (ask 15 (ask 0 (leaf 13)
    (leaf 4)) (leaf 5)))))))))))))))))))))) (ask 22 (ask 16 (ask 0 (leaf 42) (ask 1 (leaf 39) (ask 2 (leaf 37) (ask 3 (leaf 85)
    (ask 6 (leaf 39) (ask 7 (leaf 42) (ask 8 (leaf 24) (ask 9 (leaf 24)
    (ask 10 (leaf 37) (ask 11 (leaf 85) (ask 12 (leaf 85) (ask 13 (leaf 85)
    (ask 14 (leaf 85) (ask 17 (leaf 39) (ask 18 (leaf 42) (ask 4 (leaf 24)
    (ask 5 (leaf 39) (ask 15 (leaf 24) (ask 20 (leaf 24) (leaf 42))))))))))))))))))))
    (ask 7 (ask 1 (leaf 12) (ask 2 (leaf 14) (ask 4 (leaf 83)
    (ask 5 (leaf 83) (ask 6 (leaf 12) (ask 9 (leaf 83) (ask 10 (leaf 14)
    (ask 13 (leaf 48) (ask 15 (leaf 14) (ask 20 (leaf 14) (ask 21 (leaf 42)
    (ask 0 (leaf 42) (ask 11 (leaf 44) (ask 12 (leaf 14) (ask 14 (leaf 48)
    (ask 17 (leaf 12) (ask 8 (leaf 12) (ask 18 (leaf 12) (leaf 44))))))))))))))))))) (ask 13 (ask 0 (leaf 48) (ask 1 (leaf 16)
    (ask 4 (leaf 84) (ask 6 (leaf 16) (ask 10 (leaf 11) (ask 15 (leaf 11)
    (ask 17 (leaf 16) (ask 20 (leaf 86) (ask 21 (leaf 16) (ask 23 (leaf 48)
    (ask 2 (leaf 11) (ask 3 (leaf 84) (ask 5 (leaf 11) (ask 9 (leaf 84)
    (ask 11 (leaf 11) (ask 12 (leaf 84) (leaf 48))))))))))))))))) (ask 18 (ask 1 (leaf 12)
    (ask 2 (leaf 11) (ask 3 (leaf 12) (ask 4 (leaf 31) (ask 5 (leaf 11)
    (ask 6 (leaf 12) (ask 9 (leaf 86) (ask 10 (leaf 11) (ask 12 (leaf 31)
    (ask 15 (leaf 11) (ask 20 (leaf 86) (ask 21 (leaf 42) (ask 11 (leaf 11)
    (ask 14 (leaf 48) (ask 17 (leaf 12) (leaf 48)))))))))))))))) (ask 0 (ask 3 (leaf 82) (ask 5 (leaf 82) (ask 8 (leaf 48) (ask 10 (leaf 13)
    (ask 14 (leaf 48) (ask 15 (leaf 13) (ask 20 (leaf 82) (ask 1 (leaf 38)
    (ask 6 (leaf 38) (ask 9 (leaf 13) (ask 11 (leaf 31) (ask 12 (leaf 31)
    (ask 2 (leaf 13) (ask 4 (leaf 31) (leaf 91)))))))))))))))
    (ask 4 (ask 1 (leaf 38) (ask 6 (leaf 38) (ask 10 (leaf 37)
    (ask 14 (leaf 84) (ask 23 (leaf 37) (ask 2 (leaf 37) (ask 5 (leaf 82)
    (ask 8 (leaf 24) (ask 15 (leaf 24) (ask 17 (leaf 31) (ask 21 (leaf 24)
    (ask 3 (leaf 82) (ask 9 (leaf 24) (ask 11 (leaf 31) (ask 20 (leaf 24)
    (leaf 31)))))))))))))))) (ask 5 (ask 8 (leaf 15) (ask 14 (leaf 85)
    (ask 15 (leaf 11) (ask 23 (leaf 39) (ask 2 (leaf 11) (ask 6 (leaf 15)
    (ask 9 (leaf 15) (ask 10 (leaf 11) (ask 12 (leaf 83) (ask 20 (leaf 15)
    (ask 21 (leaf 81) (ask 1 (leaf 15) (ask 11 (leaf 11) (leaf 81)))))))))))))) (ask 9 (ask 10 (leaf 13)
    (ask 11 (leaf 83) (ask 23 (leaf 91) (ask 1 (leaf 15) (ask 2 (leaf 13)
    (ask 3 (leaf 83) (ask 6 (leaf 15) (ask 12 (leaf 83) (ask 14 (leaf 84)
    (ask 15 (leaf 13) (ask 17 (leaf 15) (leaf 24)))))))))))) (ask 10 (ask 8 (leaf 25) (ask 12 (leaf 14) (ask 14 (leaf 10) (ask 23 (leaf 37)
    (ask 1 (leaf 10) (ask 6 (leaf 10) (ask 11 (leaf 11) (ask 17 (leaf 10)
    (ask 20 (leaf 14) (leaf 25))))))))))
    (ask 12 (ask 1 (leaf 38) (ask 8 (leaf 84) (ask 15 (leaf 14)
    (ask 21 (leaf 87) (ask 23 (leaf 87) (ask 2 (leaf 14) (ask 6 (leaf 38)
    (ask 14 (leaf 84) (ask 17 (leaf 31) (ask 20 (leaf 14) (leaf 83))))))))))) (ask 14 (ask 15 (leaf 10) (ask 20 (leaf 86)
    (ask 21 (leaf 16) (ask 1 (leaf 10) (ask 2 (leaf 10) (ask 6 (leaf 10)
    (leaf 44))))))) (ask 15 (ask 1 (leaf 10)
    (ask 17 (leaf 10) (ask 23 (leaf 37) (ask 3 (leaf 25) (ask 6 (leaf 10)
    (ask 8 (leaf 25) (ask 11 (leaf 11) (ask 21 (leaf 25) (leaf 14))))))))) (ask 20 (ask 1 (leaf 15) (ask 11 (leaf 87) (ask 17 (leaf 15) (ask 3 (leaf 14)
    (ask 6 (leaf 15) (ask 23 (leaf 37) (ask 8 (leaf 24) (leaf 82))))))))
    (ask 23 (ask 3 (leaf 44) (ask 1 (leaf 39) (ask 6 (leaf 39)
    (ask 8 (leaf 44) (ask 11 (leaf 44) (leaf 91)))))) (ask 1 (ask 11 (leaf 38) (ask 3 (leaf 12)
    (ask 8 (leaf 12) (leaf 16)))) (ask 6 (ask 3 (leaf 12)
    (ask 8 (leaf 12) (ask 11 (leaf 38) (leaf 16)))) (ask 8 (ask 2 (leaf 25) (ask 11 (leaf 25) (ask 21 (leaf 24) (leaf 12))))
    (ask 11 (ask 21 (leaf 25) (ask 2 (leaf 11) (leaf 44))) (ask 21 (ask 3 (leaf 25) (leaf 16)) (ask 3 (ask 2 (leaf 14)
    (leaf 12)) (leaf 10))))))))))))))))))))) (ask 23 (ask 4 (ask 0 (leaf 23) (ask 6 (leaf 88) (ask 7 (leaf 23)
    (ask 11 (leaf 19) (ask 13 (leaf 50) (ask 14 (leaf 19) (ask 15 (leaf 37)
    (ask 17 (leaf 49) (ask 18 (leaf 49) (ask 21 (leaf 23) (ask 1 (leaf 50)
    (ask 2 (leaf 37) (ask 5 (leaf 23) (ask 9 (leaf 49) (ask 12 (leaf 19)
    (ask 16 (leaf 23) (ask 20 (leaf 37) (leaf 49)))))))))))))))))) (ask 5 (ask 0 (leaf 23) (ask 2 (leaf 50)
    (ask 6 (leaf 39) (ask 7 (leaf 23) (ask 9 (leaf 43) (ask 10 (leaf 28)
    (ask 11 (leaf 40) (ask 12 (leaf 43) (ask 15 (leaf 40) (ask 18 (leaf 28)
    (ask 21 (leaf 23) (ask 1 (leaf 39) (ask 3 (leaf 40) (ask 8 (leaf 23)
    (ask 13 (leaf 28) (ask 14 (leaf 40) (ask 16 (leaf 23) (leaf 40)))))))))))))))))) (ask 6 (ask 0 (leaf 21)
    (ask 3 (leaf 22) (ask 7 (leaf 21) (ask 8 (leaf 88) (ask 10 (leaf 88)
    (ask 14 (leaf 22) (ask 18 (leaf 89) (ask 1 (leaf 39) (ask 2 (leaf 87)
    (ask 9 (leaf 88) (ask 11 (leaf 22) (ask 13 (leaf 22) (ask 15 (leaf 21)
    (ask 16 (leaf 21) (ask 17 (leaf 39) (leaf 87)))))))))))))))) (ask 13 (ask 8 (leaf 48) (ask 9 (leaf 89) (ask 11 (leaf 22) (ask 12 (leaf 22)
    (ask 15 (leaf 89) (ask 21 (leaf 22) (ask 0 (leaf 41) (ask 1 (leaf 50)
    (ask 2 (leaf 50) (ask 3 (leaf 22) (ask 7 (leaf 41) (ask 10 (leaf 28)
    (ask 14 (leaf 22) (ask 16 (leaf 28) (ask 17 (leaf 41) (leaf 28))))))))))))))))
    (ask 15 (ask 0 (leaf 21) (ask 7 (leaf 21) (ask 8 (leaf 27)
    (ask 11 (leaf 40) (ask 14 (leaf 40) (ask 21 (leaf 90) (ask 1 (leaf 27)
    (ask 2 (leaf 37) (ask 3 (leaf 27) (ask 9 (leaf 89) (ask 10 (leaf 37)
    (ask 12 (leaf 21) (ask 16 (leaf 21) (ask 17 (leaf 40) (leaf 27))))))))))))))) (ask 21 (ask 3 (leaf 22) (ask 8 (leaf 23)
    (ask 10 (leaf 90) (ask 14 (leaf 22) (ask 17 (leaf 91) (ask 20 (leaf 87)
    (ask 1 (leaf 90) (ask 2 (leaf 87) (ask 7 (leaf 23) (ask 9 (leaf 90)
    (ask 11 (leaf 22) (ask 16 (leaf 23) (ask 18 (leaf 42) (ask 0 (leaf 23)
    (leaf 22))))))))))))))) (ask 2 (ask 8 (leaf 20)
    (ask 10 (leaf 37) (ask 12 (leaf 87) (ask 14 (leaf 17) (ask 18 (leaf 89)
    (ask 1 (leaf 50) (ask 3 (leaf 17) (ask 7 (leaf 20) (ask 11 (leaf 17)
    (ask 17 (leaf 89) (ask 0 (leaf 20) (ask 9 (leaf 20) (leaf 37))))))))))))) (ask 10 (ask 0 (leaf 41) (ask 7 (leaf 41) (ask 11 (leaf 19) (ask 14 (leaf 19)
    (ask 3 (leaf 19) (ask 8 (leaf 49) (ask 17 (leaf 41) (ask 20 (leaf 28)
    (ask 1 (leaf 41) (ask 9 (leaf 49) (ask 12 (leaf 19) (leaf 28))))))))))))
    (ask 11 (ask 0 (leaf 17) (ask 1 (leaf 18) (ask 9 (leaf 18)
    (ask 16 (leaf 17) (ask 18 (leaf 18) (ask 7 (leaf 17) (ask 8 (leaf 18)
    (ask 17 (leaf 40) (ask 20 (leaf 40) (leaf 19)))))))))) (ask 12 (ask 0 (leaf 21) (ask 7 (leaf 21)
    (ask 16 (leaf 21) (ask 17 (leaf 43) (ask 18 (leaf 90) (ask 1 (leaf 88)
    (ask 3 (leaf 19) (leaf 43)))))))) (ask 0 (ask 3 (leaf 17)
    (ask 20 (leaf 21) (ask 1 (leaf 41) (ask 9 (leaf 20) (ask 14 (leaf 17)
    (ask 17 (leaf 41) (ask 18 (leaf 42) (leaf 20)))))))) (ask 1 (ask 7 (leaf 41) (ask 14 (leaf 18) (ask 16 (leaf 39) (ask 20 (leaf 27)
    (ask 3 (leaf 18) (ask 8 (leaf 18) (ask 17 (leaf 39) (leaf 18))))))))
    (ask 7 (ask 9 (leaf 20) (ask 20 (leaf 21) (ask 3 (leaf 17)
    (ask 17 (leaf 41) (ask 18 (leaf 42) (ask 14 (leaf 17) (leaf 20))))))) (ask 9 (ask 16 (leaf 20) (ask 20 (leaf 43)
    (ask 3 (leaf 18) (ask 14 (leaf 18) (leaf 49))))) (ask 14 (ask 16 (leaf 17)
    (ask 18 (leaf 18) (ask 20 (leaf 40) (leaf 44)))) (ask 17 (ask 16 (leaf 39) (ask 18 (leaf 49) (ask 20 (leaf 40) (leaf 44))))
    (ask 18 (ask 16 (leaf 28) (leaf 27)) (ask 20 (ask 8 (leaf 27) (ask 3 (leaf 27)
    (leaf 21))) (ask 3 (ask 16 (leaf 17)
    (leaf 18)) (leaf 20))))))))))))))))))))
    (ask 21 (ask 13 (ask 1 (leaf 16) (ask 2 (leaf 16)
    (ask 3 (leaf 22) (ask 5 (leaf 7) (ask 7 (leaf 7) (ask 9 (leaf 34)
    (ask 11 (leaf 22) (ask 12 (leaf 22) (ask 15 (leaf 34) (ask 18 (leaf 7)
    (ask 20 (leaf 34) (ask 0 (leaf 6) (ask 4 (leaf 6) (ask 8 (leaf 6)
    (ask 10 (leaf 7) (ask 16 (leaf 6) (leaf 16))))))))))))))))) (ask 7 (ask 6 (leaf 7)
    (ask 8 (leaf 23) (ask 9 (leaf 78) (ask 11 (leaf 79) (ask 15 (leaf 36)
    (ask 17 (leaf 47) (ask 2 (leaf 78) (ask 3 (leaf 47) (ask 4 (leaf 23)
    (ask 12 (leaf 36) (ask 14 (leaf 7) (ask 16 (leaf 23) (ask 18 (leaf 7)
    (ask 20 (leaf 36) (ask 1 (leaf 36) (ask 0 (leaf 23) (leaf 7))))))))))))))))) (ask 8 (ask 1 (leaf 8) (ask 5 (leaf 23) (ask 9 (leaf 24) (ask 12 (leaf 9)
    (ask 14 (leaf 6) (ask 17 (leaf 35) (ask 18 (leaf 8) (ask 20 (leaf 24)
    (ask 2 (leaf 8) (ask 3 (leaf 8) (ask 6 (leaf 6) (ask 10 (leaf 35)
    (ask 11 (leaf 9) (ask 15 (leaf 24) (leaf 6)))))))))))))))
    (ask 11 (ask 0 (leaf 79) (ask 1 (leaf 79) (ask 4 (leaf 9)
    (ask 10 (leaf 25) (ask 18 (leaf 80) (ask 3 (leaf 22) (ask 9 (leaf 33)
    (ask 14 (leaf 22) (ask 15 (leaf 25) (ask 16 (leaf 9) (ask 17 (leaf 33)
    (ask 20 (leaf 33) (ask 2 (leaf 25) (ask 5 (leaf 33) (leaf 9))))))))))))))) (ask 12 (ask 0 (leaf 79) (ask 3 (leaf 22)
    (ask 4 (leaf 9) (ask 16 (leaf 9) (ask 17 (leaf 80) (ask 2 (leaf 79)
    (ask 5 (leaf 79) (ask 9 (leaf 80) (ask 10 (leaf 36) (ask 14 (leaf 22)
    (ask 18 (leaf 80) (ask 20 (leaf 36) (ask 1 (leaf 36) (ask 6 (leaf 9)
    (leaf 36))))))))))))))) (ask 15 (ask 0 (leaf 30)
    (ask 3 (leaf 25) (ask 4 (leaf 24) (ask 5 (leaf 80) (ask 6 (leaf 34)
    (ask 16 (leaf 24) (ask 17 (leaf 80) (ask 1 (leaf 36) (ask 2 (leaf 25)
    (ask 10 (leaf 25) (ask 14 (leaf 30) (ask 18 (leaf 30) (leaf 24))))))))))))) (ask 17 (ask 6 (leaf 16) (ask 18 (leaf 80) (ask 2 (leaf 16) (ask 3 (leaf 47)
    (ask 4 (leaf 35) (ask 14 (leaf 16) (ask 16 (leaf 33) (ask 20 (leaf 33)
    (ask 0 (leaf 35) (ask 1 (leaf 16) (ask 5 (leaf 33) (ask 9 (leaf 33)
    (leaf 35)))))))))))))
    (ask 18 (ask 4 (leaf 8) (ask 20 (leaf 77) (ask 2 (leaf 8)
    (ask 3 (leaf 8) (ask 5 (leaf 7) (ask 6 (leaf 7) (ask 10 (leaf 7)
    (ask 14 (leaf 7) (ask 0 (leaf 30) (ask 1 (leaf 8) (ask 9 (leaf 30)
    (leaf 8)))))))))))) (ask 3 (ask 9 (leaf 78) (ask 14 (leaf 22)
    (ask 6 (leaf 22) (ask 16 (leaf 8) (ask 0 (leaf 47) (ask 4 (leaf 8)
    (ask 5 (leaf 78) (ask 20 (leaf 47) (leaf 78))))))))) (ask 4 (ask 1 (leaf 8)
    (ask 9 (leaf 24) (ask 14 (leaf 6) (ask 2 (leaf 8) (ask 5 (leaf 23)
    (ask 6 (leaf 6) (ask 10 (leaf 35) (ask 20 (leaf 24) (leaf 6))))))))) (ask 5 (ask 6 (leaf 7) (ask 14 (leaf 7) (ask 16 (leaf 23) (ask 20 (leaf 33)
    (ask 0 (leaf 23) (leaf 78))))))
    (ask 6 (ask 9 (leaf 34) (ask 10 (leaf 7) (ask 0 (leaf 6)
    (ask 1 (leaf 16) (ask 2 (leaf 16) (ask 16 (leaf 6) (leaf 34))))))) (ask 9 (ask 0 (leaf 30) (ask 10 (leaf 78)
    (ask 16 (leaf 24) (ask 1 (leaf 78) (ask 2 (leaf 30) (leaf 33)))))) (ask 10 (ask 16 (leaf 35)
    (ask 0 (leaf 35) (ask 2 (leaf 25) (leaf 36)))) (ask 14 (ask 0 (leaf 6) (ask 1 (leaf 16) (ask 2 (leaf 16) (leaf 33))))
    (ask 20 (ask 1 (leaf 36) (ask 2 (leaf 82) (leaf 77))) (ask 1 (ask 16 (leaf 8) (leaf 79)) (ask 2 (ask 16 (leaf 8)
    (leaf 30)) (leaf 6))))))))))))))))))) (ask 16 (ask 10 (ask 3 (leaf 64)
    (ask 5 (leaf 28) (ask 6 (leaf 64) (ask 8 (leaf 35) (ask 9 (leaf 60)
    (ask 11 (leaf 64) (ask 14 (leaf 60) (ask 15 (leaf 37) (ask 18 (leaf 28)
    (ask 1 (leaf 41) (ask 4 (leaf 35) (ask 7 (leaf 41) (ask 12 (leaf 60)
    (ask 17 (leaf 35) (ask 20 (leaf 28) (ask 0 (leaf 35) (ask 2 (leaf 37)
    (leaf 28)))))))))))))))))) (ask 17 (ask 3 (leaf 69) (ask 7 (leaf 41) (ask 9 (leaf 33) (ask 11 (leaf 33)
    (ask 12 (leaf 69) (ask 14 (leaf 33) (ask 15 (leaf 68) (ask 18 (leaf 69)
    (ask 20 (leaf 33) (ask 1 (leaf 39) (ask 2 (leaf 68) (ask 4 (leaf 35)
    (ask 5 (leaf 33) (ask 6 (leaf 39) (leaf 35)))))))))))))))
    (ask 18 (ask 5 (leaf 28) (ask 7 (leaf 42) (ask 8 (leaf 8)
    (ask 9 (leaf 71) (ask 11 (leaf 71) (ask 12 (leaf 69) (ask 13 (leaf 28)
    (ask 14 (leaf 71) (ask 15 (leaf 71) (ask 1 (leaf 8) (ask 2 (leaf 8)
    (ask 4 (leaf 8) (leaf 77))))))))))))) (ask 20 (ask 1 (leaf 77) (ask 2 (leaf 37)
    (ask 3 (leaf 77) (ask 7 (leaf 21) (ask 8 (leaf 24) (ask 11 (leaf 33)
    (ask 12 (leaf 21) (ask 13 (leaf 28) (ask 14 (leaf 33) (ask 0 (leaf 21)
    (ask 4 (leaf 24) (ask 5 (leaf 33) (ask 6 (leaf 21) (leaf 24)))))))))))))) (ask 1 (ask 4 (leaf 8)
    (ask 7 (leaf 41) (ask 8 (leaf 8) (ask 14 (leaf 65) (ask 15 (leaf 62)
    (ask 2 (leaf 8) (ask 5 (leaf 39) (ask 9 (leaf 62) (ask 12 (leaf 64)
    (ask 13 (leaf 41) (leaf 62))))))))))) (ask 7 (ask 3 (leaf 17) (ask 4 (leaf 23) (ask 5 (leaf 23) (ask 6 (leaf 21)
    (ask 11 (leaf 17) (ask 13 (leaf 41) (ask 15 (leaf 21) (ask 8 (leaf 20)
    (leaf 60)))))))))
    (ask 9 (ask 3 (leaf 62) (ask 13 (leaf 65) (ask 2 (leaf 20)
    (ask 4 (leaf 24) (ask 5 (leaf 33) (ask 6 (leaf 62) (ask 8 (leaf 24)
    (ask 12 (leaf 60) (ask 0 (leaf 20) (leaf 71)))))))))) (ask 12 (ask 4 (leaf 9) (ask 8 (leaf 9)
    (ask 15 (leaf 21) (ask 5 (leaf 65) (ask 13 (leaf 65) (ask 0 (leaf 21)
    (ask 2 (leaf 60) (ask 3 (leaf 64) (ask 14 (leaf 60) (leaf 9)))))))))) (ask 5 (ask 0 (leaf 23)
    (ask 2 (leaf 63) (ask 6 (leaf 39) (ask 4 (leaf 23) (ask 8 (leaf 23)
    (ask 15 (leaf 63) (leaf 85))))))) (ask 11 (ask 8 (leaf 9) (ask 0 (leaf 17) (ask 2 (leaf 17) (ask 4 (leaf 9)
    (ask 13 (leaf 65) (ask 15 (leaf 62) (ask 3 (leaf 17) (leaf 71))))))))
    (ask 15 (ask 0 (leaf 21) (ask 2 (leaf 37) (ask 3 (leaf 62)
    (ask 6 (leaf 21) (ask 8 (leaf 24) (leaf 63)))))) (ask 2 (ask 6 (leaf 64) (ask 13 (leaf 63)
    (ask 8 (leaf 8) (ask 14 (leaf 17) (ask 4 (leaf 8) (leaf 17)))))) (ask 3 (ask 4 (leaf 8)
    (ask 8 (leaf 8) (ask 13 (leaf 63) (ask 0 (leaf 17) (ask 6 (leaf 62)
    (leaf 17)))))) (leaf 6)))))))))))))) (ask 18 (ask 0 (ask 4 (leaf 31) (ask 5 (leaf 0) (ask 9 (leaf 30) (ask 10 (leaf 0)
    (ask 11 (leaf 31) (ask 15 (leaf 30) (ask 20 (leaf 77) (ask 1 (leaf 0)
    (ask 2 (leaf 30) (ask 6 (leaf 69) (ask 7 (leaf 42) (ask 8 (leaf 0)
    (ask 12 (leaf 31) (ask 13 (leaf 0) (ask 14 (leaf 30) (leaf 69))))))))))))))))
    (ask 2 (ask 1 (leaf 8) (ask 5 (leaf 11) (ask 7 (leaf 70)
    (ask 8 (leaf 8) (ask 20 (leaf 76) (ask 3 (leaf 8) (ask 10 (leaf 11)
    (ask 12 (leaf 69) (ask 14 (leaf 30) (ask 17 (leaf 69) (ask 4 (leaf 8)
    (ask 6 (leaf 69) (ask 9 (leaf 30) (leaf 11)))))))))))))) (ask 4 (ask 1 (leaf 8) (ask 5 (leaf 3)
    (ask 7 (leaf 70) (ask 15 (leaf 71) (ask 3 (leaf 8) (ask 6 (leaf 70)
    (ask 8 (leaf 8) (ask 12 (leaf 31) (ask 13 (leaf 3) (ask 14 (leaf 71)
    (ask 20 (leaf 3) (ask 10 (leaf 3) (ask 17 (leaf 3) (leaf 70)))))))))))))) (ask 5 (ask 6 (leaf 7)
    (ask 7 (leaf 7) (ask 14 (leaf 7) (ask 1 (leaf 0) (ask 3 (leaf 0)
    (ask 8 (leaf 0) (ask 9 (leaf 3) (ask 11 (leaf 11) (ask 12 (leaf 26)
    (ask 15 (leaf 11) (leaf 3))))))))))) (ask 7 (ask 3 (leaf 12) (ask 9 (leaf 70) (ask 10 (leaf 7) (ask 11 (leaf 70)
    (ask 20 (leaf 32) (ask 1 (leaf 12) (ask 12 (leaf 32) (ask 15 (leaf 32)
    (ask 17 (leaf 12) (ask 8 (leaf 12) (leaf 7)))))))))))
    (ask 11 (ask 1 (leaf 18) (ask 3 (leaf 18) (ask 8 (leaf 18)
    (ask 20 (leaf 76) (ask 6 (leaf 70) (ask 10 (leaf 11) (ask 13 (leaf 11)
    (ask 17 (leaf 31) (ask 12 (leaf 31) (leaf 71)))))))))) (ask 12 (ask 14 (leaf 32) (ask 20 (leaf 32)
    (ask 1 (leaf 26) (ask 3 (leaf 26) (ask 6 (leaf 69) (ask 8 (leaf 26)
    (ask 10 (leaf 26) (ask 13 (leaf 26) (leaf 80))))))))) (ask 20 (ask 6 (leaf 77)
    (ask 17 (leaf 3) (ask 1 (leaf 27) (ask 3 (leaf 27) (ask 9 (leaf 3)
    (ask 15 (leaf 27) (ask 8 (leaf 27) (leaf 76)))))))) (ask 6 (ask 8 (leaf 12) (ask 10 (leaf 7) (ask 13 (leaf 7) (ask 1 (leaf 12)
    (ask 3 (leaf 12) (ask 9 (leaf 70) (leaf 72)))))))
    (ask 17 (ask 14 (leaf 72) (ask 1 (leaf 12) (ask 8 (leaf 12)
    (ask 10 (leaf 3) (ask 13 (leaf 3) (ask 3 (leaf 12) (leaf 80))))))) (ask 1 (ask 9 (leaf 18) (ask 13 (leaf 0)
    (ask 14 (leaf 18) (ask 10 (leaf 0) (leaf 27))))) (ask 3 (ask 14 (leaf 18)
    (ask 15 (leaf 27) (ask 9 (leaf 18) (leaf 0)))) (ask 10 (ask 14 (leaf 7) (ask 15 (leaf 11) (ask 8 (leaf 0) (leaf 3))))
    (ask 14 (ask 8 (leaf 18) (ask 9 (leaf 30) (leaf 32))) (ask 15 (ask 8 (leaf 27) (leaf 89)) (leaf 86)))))))))))))))) (ask 15 (ask 0 (ask 5 (leaf 61) (ask 11 (leaf 62) (ask 12 (leaf 21)
    (ask 14 (leaf 30) (ask 17 (leaf 68) (ask 20 (leaf 21) (ask 4 (leaf 61)
    (ask 7 (leaf 21) (ask 8 (leaf 61) (ask 10 (leaf 13) (ask 13 (leaf 45)
    (ask 1 (leaf 45) (ask 2 (leaf 13) (leaf 62)))))))))))))) (ask 4 (ask 1 (leaf 61) (ask 7 (leaf 4)
    (ask 10 (leaf 37) (ask 12 (leaf 4) (ask 17 (leaf 68) (ask 3 (leaf 61)
    (ask 6 (leaf 61) (ask 9 (leaf 24) (ask 11 (leaf 4) (ask 13 (leaf 63)
    (ask 14 (leaf 63) (ask 2 (leaf 37) (ask 5 (leaf 4) (leaf 24)))))))))))))) (ask 8 (ask 6 (leaf 61)
    (ask 7 (leaf 32) (ask 9 (leaf 24) (ask 10 (leaf 25) (ask 11 (leaf 25)
    (ask 12 (leaf 32) (ask 17 (leaf 68) (ask 1 (leaf 27) (ask 2 (leaf 25)
    (ask 5 (leaf 61) (ask 14 (leaf 32) (ask 13 (leaf 32) (leaf 27))))))))))))) (ask 11 (ask 1 (leaf 62) (ask 7 (leaf 4) (ask 13 (leaf 11) (ask 2 (leaf 11)
    (ask 6 (leaf 62) (ask 10 (leaf 11) (ask 12 (leaf 4) (ask 14 (leaf 40)
    (ask 17 (leaf 40) (ask 20 (leaf 4) (ask 3 (leaf 25) (leaf 80))))))))))))
    (ask 17 (ask 3 (leaf 40) (ask 10 (leaf 10) (ask 7 (leaf 2)
    (ask 12 (leaf 2) (ask 13 (leaf 68) (ask 20 (leaf 2) (ask 1 (leaf 10)
    (ask 2 (leaf 10) (ask 5 (leaf 2) (ask 6 (leaf 10) (ask 9 (leaf 2)
    (leaf 10)))))))))))) (ask 5 (ask 6 (leaf 61) (ask 10 (leaf 11)
    (ask 1 (leaf 2) (ask 2 (leaf 11) (ask 7 (leaf 2) (ask 9 (leaf 2)
    (ask 12 (leaf 2) (ask 13 (leaf 11) (leaf 40))))))))) (ask 7 (ask 2 (leaf 14)
    (ask 9 (leaf 2) (ask 3 (leaf 14) (ask 6 (leaf 21) (ask 13 (leaf 32)
    (leaf 36)))))) (ask 12 (ask 2 (leaf 14) (ask 3 (leaf 14) (ask 6 (leaf 21) (ask 13 (leaf 32)
    (ask 14 (leaf 32) (ask 1 (leaf 2) (ask 9 (leaf 2) (leaf 14))))))))
    (ask 13 (ask 1 (leaf 45) (ask 6 (leaf 34) (ask 9 (leaf 34)
    (ask 10 (leaf 11) (ask 20 (leaf 32) (leaf 63)))))) (ask 1 (ask 2 (leaf 10) (ask 9 (leaf 2)
    (ask 14 (leaf 10) (ask 20 (leaf 2) (ask 3 (leaf 27) (leaf 10)))))) (ask 3 (ask 9 (leaf 62)
    (ask 6 (leaf 61) (ask 2 (leaf 14) (ask 10 (leaf 14) (leaf 40))))) (ask 6 (ask 10 (leaf 10) (ask 20 (leaf 21) (ask 2 (leaf 10) (leaf 34))))
    (ask 10 (ask 9 (leaf 13) (ask 14 (leaf 10) (leaf 14))) (ask 2 (ask 20 (leaf 14) (leaf 30)) (leaf 34)))))))))))))))
    (ask 20 (ask 11 (ask 0 (leaf 75) (ask 1 (leaf 75)
    (ask 3 (leaf 40) (ask 7 (leaf 4) (ask 8 (leaf 75) (ask 9 (leaf 33)
    (ask 10 (leaf 76) (ask 13 (leaf 76) (ask 6 (leaf 75) (ask 12 (leaf 4)
    (ask 17 (leaf 33) (ask 2 (leaf 75) (ask 4 (leaf 4) (leaf 33)))))))))))))) (ask 6 (ask 4 (leaf 75)
    (ask 5 (leaf 15) (ask 7 (leaf 21) (ask 10 (leaf 46) (ask 13 (leaf 34)
    (ask 17 (leaf 15) (ask 2 (leaf 75) (ask 3 (leaf 46) (ask 9 (leaf 15)
    (ask 12 (leaf 21) (ask 14 (leaf 34) (leaf 75)))))))))))) (ask 7 (ask 2 (leaf 14) (ask 8 (leaf 32) (ask 9 (leaf 2) (ask 13 (leaf 32)
    (ask 0 (leaf 21) (ask 1 (leaf 2) (ask 3 (leaf 14) (ask 4 (leaf 4)
    (ask 5 (leaf 2) (ask 14 (leaf 32) (ask 17 (leaf 2) (leaf 14))))))))))))
    (ask 0 (ask 9 (leaf 5) (ask 12 (leaf 21) (ask 13 (leaf 74)
    (ask 14 (leaf 46) (ask 5 (leaf 5) (ask 1 (leaf 74) (ask 2 (leaf 5)
    (ask 4 (leaf 47) (ask 8 (leaf 46) (leaf 47)))))))))) (ask 1 (ask 14 (leaf 36) (ask 2 (leaf 50)
    (ask 4 (leaf 50) (ask 9 (leaf 2) (ask 10 (leaf 36) (ask 12 (leaf 2)
    (ask 13 (leaf 50) (ask 3 (leaf 27) (leaf 15))))))))) (ask 2 (ask 8 (leaf 75)
    (ask 9 (leaf 5) (ask 14 (leaf 76) (ask 17 (leaf 5) (ask 12 (leaf 14)
    (ask 13 (leaf 50) (ask 5 (leaf 5) (ask 10 (leaf 14) (leaf 50))))))))) (ask 12 (ask 3 (leaf 14) (ask 4 (leaf 4) (ask 13 (leaf 32) (ask 8 (leaf 32)
    (ask 9 (leaf 2) (ask 10 (leaf 14) (leaf 43)))))))
    (ask 13 (ask 3 (leaf 50) (ask 17 (leaf 3) (ask 4 (leaf 3)
    (ask 5 (leaf 3) (ask 8 (leaf 32) (ask 9 (leaf 3) (leaf 76))))))) (ask 3 (ask 9 (leaf 5) (ask 8 (leaf 27)
    (ask 14 (leaf 40) (ask 4 (leaf 47) (ask 10 (leaf 14) (leaf 5)))))) (ask 4 (ask 14 (leaf 76)
    (ask 8 (leaf 24) (leaf 3))) (ask 8 (ask 5 (leaf 15) (ask 10 (leaf 46) (leaf 43)))
    (ask 9 (ask 10 (leaf 3) (leaf 33)) (ask 10 (ask 5 (leaf 3) (ask 14 (leaf 36)
    (leaf 3))) (leaf 33)))))))))))))) (ask 17 (ask 7 (ask 2 (leaf 66)
    (ask 5 (leaf 2) (ask 9 (leaf 2) (ask 13 (leaf 41) (ask 0 (leaf 41)
    (ask 4 (leaf 47) (ask 6 (leaf 12) (ask 11 (leaf 44) (ask 12 (leaf 2)
    (ask 14 (leaf 44) (ask 3 (leaf 12) (ask 8 (leaf 12) (leaf 41))))))))))))) (ask 2 (ask 5 (leaf 5) (ask 11 (leaf 66) (ask 3 (leaf 5) (ask 4 (leaf 66)
    (ask 8 (leaf 66) (ask 10 (leaf 10) (ask 12 (leaf 66) (ask 14 (leaf 10)
    (ask 1 (leaf 10) (ask 9 (leaf 5) (ask 13 (leaf 16) (leaf 69))))))))))))
    (ask 11 (ask 1 (leaf 38) (ask 6 (leaf 38) (ask 10 (leaf 66)
    (ask 13 (leaf 67) (ask 8 (leaf 44) (ask 9 (leaf 33) (ask 0 (leaf 31)
    (ask 3 (leaf 40) (ask 5 (leaf 33) (leaf 67)))))))))) (ask 12 (ask 10 (leaf 66) (ask 13 (leaf 67)
    (ask 1 (leaf 38) (ask 3 (leaf 67) (ask 6 (leaf 38) (ask 8 (leaf 43)
    (ask 14 (leaf 43) (ask 5 (leaf 2) (ask 9 (leaf 2) (leaf 31)))))))))) (ask 13 (ask 3 (leaf 67)
    (ask 5 (leaf 3) (ask 6 (leaf 16) (ask 9 (leaf 3) (ask 14 (leaf 16)
    (ask 1 (leaf 16) (leaf 35))))))) (ask 14 (ask 0 (leaf 67) (ask 4 (leaf 67) (ask 10 (leaf 10) (ask 8 (leaf 43)
    (ask 9 (leaf 33) (ask 1 (leaf 10) (ask 3 (leaf 40) (ask 5 (leaf 33)
    (leaf 10)))))))))
    (ask 3 (ask 1 (leaf 12) (ask 6 (leaf 12) (ask 9 (leaf 5)
    (ask 4 (leaf 47) (ask 5 (leaf 5) (ask 8 (leaf 12) (leaf 47))))))) (ask 4 (ask 1 (leaf 38) (ask 5 (leaf 3)
    (ask 6 (leaf 38) (ask 9 (leaf 3) (leaf 35))))) (ask 6 (ask 10 (leaf 10)
    (ask 0 (leaf 38) (leaf 15))) (ask 8 (ask 5 (leaf 15) (ask 0 (leaf 35) (ask 1 (leaf 12) (leaf 49))))
    (ask 10 (ask 5 (leaf 3) (ask 9 (leaf 3) (leaf 41))) (ask 5 (ask 0 (leaf 5) (leaf 2)) (leaf 91))))))))))))) (ask 7 (ask 13 (ask 5 (leaf 7) (ask 11 (leaf 58) (ask 2 (leaf 56) (ask 3 (leaf 45)
    (ask 4 (leaf 57) (ask 6 (leaf 7) (ask 9 (leaf 56) (ask 12 (leaf 32)
    (ask 1 (leaf 41) (ask 8 (leaf 32) (ask 10 (leaf 7) (leaf 48))))))))))))
    (ask 5 (ask 14 (leaf 7) (ask 8 (leaf 23) (ask 10 (leaf 7)
    (ask 0 (leaf 23) (ask 6 (leaf 7) (ask 11 (leaf 4) (ask 1 (leaf 2)
    (ask 2 (leaf 51) (leaf 83))))))))) (ask 6 (ask 11 (leaf 53) (ask 14 (leaf 7)
    (ask 0 (leaf 21) (ask 3 (leaf 12) (ask 8 (leaf 12) (ask 10 (leaf 7)
    (ask 12 (leaf 21) (ask 1 (leaf 12) (leaf 52))))))))) (ask 11 (ask 10 (leaf 53)
    (ask 0 (leaf 17) (ask 1 (leaf 53) (ask 3 (leaf 17) (ask 9 (leaf 53)
    (ask 14 (leaf 17) (leaf 66))))))) (ask 14 (ask 4 (leaf 58) (ask 9 (leaf 60) (ask 2 (leaf 17) (ask 3 (leaf 17)
    (ask 1 (leaf 36) (ask 10 (leaf 7) (ask 12 (leaf 32) (leaf 48))))))))
    (ask 9 (ask 0 (leaf 20) (ask 1 (leaf 2) (ask 3 (leaf 52)
    (ask 8 (leaf 20) (ask 10 (leaf 53) (leaf 70)))))) (ask 3 (ask 12 (leaf 14) (ask 0 (leaf 17)
    (ask 8 (leaf 12) (ask 10 (leaf 14) (leaf 51))))) (ask 4 (ask 10 (leaf 47)
    (ask 0 (leaf 23) (ask 1 (leaf 51) (leaf 66)))) (ask 8 (ask 10 (leaf 53) (ask 12 (leaf 32) (ask 0 (leaf 20) (leaf 57))))
    (ask 10 (ask 0 (leaf 41) (ask 1 (leaf 36) (leaf 14))) (leaf 79))))))))))) (ask 10 (ask 14 (ask 5 (leaf 7) (ask 8 (leaf 46) (ask 9 (leaf 60)
    (ask 0 (leaf 46) (ask 1 (leaf 10) (ask 3 (leaf 19) (ask 4 (leaf 19)
    (ask 11 (leaf 19) (ask 13 (leaf 7) (ask 2 (leaf 10) (ask 6 (leaf 7)
    (leaf 19)))))))))))) (ask 11 (ask 0 (leaf 54) (ask 9 (leaf 53)
    (ask 5 (leaf 11) (ask 13 (leaf 11) (ask 1 (leaf 53) (ask 3 (leaf 19)
    (ask 6 (leaf 53) (leaf 66)))))))) (ask 5 (ask 4 (leaf 3)
    (ask 12 (leaf 26) (ask 0 (leaf 0) (ask 6 (leaf 7) (ask 9 (leaf 3)
    (ask 2 (leaf 11) (leaf 0))))))) (ask 6 (ask 3 (leaf 46) (ask 4 (leaf 53) (ask 13 (leaf 7) (ask 12 (leaf 56)
    (ask 0 (leaf 13) (ask 8 (leaf 46) (ask 9 (leaf 13) (leaf 10))))))))
    (ask 9 (ask 3 (leaf 49) (ask 13 (leaf 3) (ask 0 (leaf 13)
    (ask 8 (leaf 49) (ask 1 (leaf 53) (ask 2 (leaf 13) (leaf 88))))))) (ask 4 (ask 0 (leaf 35) (ask 1 (leaf 53)
    (ask 2 (leaf 37) (ask 3 (leaf 19) (ask 12 (leaf 19) (leaf 35)))))) (ask 12 (ask 0 (leaf 56)
    (ask 13 (leaf 26) (ask 8 (leaf 26) (leaf 64)))) (ask 0 (ask 2 (leaf 13) (leaf 0))
    (ask 8 (ask 2 (leaf 25) (leaf 0)) (ask 3 (ask 13 (leaf 0) (leaf 64)) (ask 13 (ask 2 (leaf 11)
    (leaf 0)) (leaf 10))))))))))))
    (ask 13 (ask 6 (ask 1 (leaf 16) (ask 3 (leaf 22)
    (ask 4 (leaf 6) (ask 5 (leaf 7) (ask 8 (leaf 6) (ask 11 (leaf 22)
    (ask 0 (leaf 6) (ask 12 (leaf 22) (ask 2 (leaf 16) (leaf 34)))))))))) (ask 11 (ask 8 (leaf 58)
    (ask 1 (leaf 58) (ask 9 (leaf 29) (ask 0 (leaf 29) (ask 2 (leaf 11)
    (ask 3 (leaf 22) (ask 5 (leaf 11) (leaf 67)))))))) (ask 9 (ask 0 (leaf 29) (ask 1 (leaf 57) (ask 3 (leaf 57) (ask 5 (leaf 3)
    (ask 8 (leaf 57) (ask 2 (leaf 29) (leaf 84)))))))
    (ask 12 (ask 1 (leaf 26) (ask 2 (leaf 29) (ask 0 (leaf 29)
    (ask 4 (leaf 29) (ask 5 (leaf 26) (leaf 84)))))) (ask 1 (ask 2 (leaf 16) (ask 4 (leaf 50)
    (ask 14 (leaf 16) (leaf 0)))) (ask 2 (ask 8 (leaf 57)
    (ask 0 (leaf 29) (leaf 63))) (ask 3 (ask 0 (leaf 0) (ask 4 (leaf 50) (leaf 73)))
    (ask 5 (ask 0 (leaf 0) (ask 4 (leaf 3) (leaf 73))) (leaf 6))))))))) (ask 14 (ask 1 (ask 3 (leaf 18)
    (ask 0 (leaf 58) (ask 4 (leaf 58) (ask 5 (leaf 59) (ask 12 (leaf 36)
    (ask 2 (leaf 10) (ask 6 (leaf 10) (leaf 18)))))))) (ask 2 (ask 8 (leaf 59) (ask 12 (leaf 60) (ask 3 (leaf 17) (ask 5 (leaf 59)
    (ask 6 (leaf 10) (ask 11 (leaf 17) (leaf 59)))))))
    (ask 0 (ask 5 (leaf 59) (ask 6 (leaf 6) (ask 12 (leaf 60)
    (ask 3 (leaf 17) (ask 9 (leaf 30) (leaf 58)))))) (ask 4 (ask 5 (leaf 59) (ask 6 (leaf 6)
    (ask 9 (leaf 59) (ask 12 (leaf 19) (ask 3 (leaf 19) (leaf 58)))))) (ask 5 (ask 6 (leaf 7)
    (ask 8 (leaf 43) (ask 12 (leaf 43) (ask 3 (leaf 40) (leaf 33))))) (ask 6 (ask 12 (leaf 22) (ask 3 (leaf 22) (ask 8 (leaf 6) (leaf 71))))
    (ask 12 (ask 8 (leaf 32) (ask 9 (leaf 43) (leaf 19))) (leaf 18)))))))) (ask 5 (ask 6 (ask 11 (leaf 54) (ask 12 (leaf 55) (ask 4 (leaf 51) (ask 9 (leaf 15)
    (ask 0 (leaf 51) (ask 2 (leaf 51) (leaf 61)))))))
    (ask 0 (ask 11 (leaf 54) (ask 12 (leaf 55) (ask 9 (leaf 5)
    (ask 4 (leaf 23) (ask 1 (leaf 0) (leaf 55)))))) (ask 11 (ask 8 (leaf 54) (ask 4 (leaf 4)
    (ask 1 (leaf 54) (ask 2 (leaf 11) (leaf 83))))) (ask 12 (ask 2 (leaf 55)
    (ask 4 (leaf 4) (ask 8 (leaf 26) (ask 1 (leaf 2) (leaf 55))))) (ask 4 (ask 1 (leaf 50) (leaf 52))
    (ask 8 (ask 2 (leaf 52) (ask 9 (leaf 15) (leaf 0))) (leaf 78))))))) (ask 6 (ask 3 (ask 4 (leaf 51) (ask 9 (leaf 52) (ask 11 (leaf 22)
    (ask 12 (leaf 22) (ask 2 (leaf 51) (leaf 61)))))) (ask 4 (ask 2 (leaf 51) (ask 12 (leaf 9)
    (ask 0 (leaf 6) (leaf 53)))) (ask 11 (ask 0 (leaf 38)
    (ask 8 (leaf 9) (ask 9 (leaf 53) (leaf 64)))) (ask 12 (ask 1 (leaf 38) (leaf 55))
    (ask 8 (ask 2 (leaf 52) (ask 9 (leaf 15) (leaf 54))) (ask 9 (ask 0 (leaf 13) (ask 1 (leaf 15)
    (leaf 13))) (leaf 51)))))))
    (ask 11 (ask 8 (ask 9 (leaf 18) (ask 12 (leaf 9)
    (ask 0 (leaf 54) (ask 3 (leaf 18) (leaf 75))))) (ask 0 (ask 3 (leaf 17)
    (leaf 1)) (ask 1 (ask 3 (leaf 18) (leaf 1))
    (ask 9 (ask 2 (leaf 1) (leaf 83)) (ask 3 (ask 2 (leaf 17) (leaf 19)) (leaf 1)))))) (ask 12 (ask 8 (ask 0 (leaf 55)
    (ask 1 (leaf 26) (ask 2 (leaf 55) (leaf 84)))) (ask 1 (ask 3 (leaf 26) (leaf 1))
    (ask 0 (ask 3 (leaf 55) (leaf 1)) (ask 3 (ask 9 (leaf 55) (ask 2 (leaf 14)
    (leaf 19))) (leaf 1))))) (ask 9 (ask 3 (ask 0 (leaf 5) (leaf 57))
    (leaf 59)) (ask 4 (ask 1 (ask 3 (leaf 8) (leaf 59)) (ask 3 (ask 0 (leaf 47) (leaf 8)) (leaf 59)))
    (ask 8 (ask 2 (ask 1 (leaf 8) (leaf 55)) (leaf 0)) (leaf 51)))))))))))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ranksC : rankOK A B basesC = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem coverageC : valid C basesC planC [] 0 = true := by decide +kernel

end GUPB

/- GUPB -/

noncomputable section

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis
open GUPB

set_option maxHeartbeats 1000000 in
theorem orthData : orthOK A B C = true := by decide +kernel

/-- An explicit genuinely unextendible product basis of size 24 in (ℂ⁴)³. -/
theorem factored_existence :
    ∃ a b c : Fin 24 → Party, OrthogonalFamily a b c ∧ Unextendible a b c := by
  refine ⟨fam A, fam B, fam C, orthogonal orthData, ?_⟩
  exact ⟨separated ranksA coverageA, separated ranksB coverageB, separated ranksC coverageC⟩

/-- Optimal cardinality, with the same definitions extended to general n. -/
theorem factored_minimum : IsLeast {n : ℕ | ∃ a b c : Fin n → Party, Family a b c} 24 := by
  constructor
  · obtain ⟨a, b, c, ⟨hnz, ho⟩, h⟩ := factored_existence
    exact ⟨a, b, c, hnz, ho, h⟩
  · rintro n ⟨a, b, c, h⟩
    exact lower_bound h


def Direct {n : ℕ} (a b c : Fin n → Party) : Prop :=
  let v := fun i => prodVec (a i) (b i) (c i)
  (∀ i, v i ≠ 0) ∧ (∀ i j, i ≠ j → inner3 (v i) (v j) = 0) ∧
  (∀ s : Grid, s ≠ 0 → ProductAcrossSomeCut s → ∃ i, inner3 s (v i) ≠ 0)

theorem product_ne (a b c : Party) :
    prodVec a b c ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun ha => h (by simp [ha, prodVec, funext_iff]),
      fun hb => h (by simp [hb, prodVec, funext_iff]),
      fun hc => h (by simp [hc, prodVec, funext_iff])⟩
  · rintro ⟨ha,hb,hc⟩ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hc
    exact mul_ne_zero (mul_ne_zero hi hj) hk (congrFun (congrFun (congrFun h i) j) k)

def rotate (s : Grid) : Grid := fun i j k => s k i j

theorem rotate_ne (s : Grid) : rotate s ≠ 0 ↔ s ≠ 0 := by
  constructor
  · intro h he
    exact h (by rw [he]; rfl)
  · intro h he
    apply h
    funext i j k
    exact congrFun (congrFun (congrFun he j) k) i

theorem rotate_inner (s t : Grid) : inner3 (rotate s) (rotate t) = inner3 s t := by
  unfold inner3 rotate
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem rotate_prod (a b c : Party) : rotate (prodVec a b c) = prodVec b c a := by
  funext i j k
  dsimp only [rotate, prodVec]
  ring

theorem neA (u : Party) (w : TwoParty) : splitA u w ≠ 0 ↔ u ≠ 0 ∧ w ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun hu => h (by simp [hu, splitA, funext_iff]),
      fun hw => h (by simp [hw, splitA, funext_iff])⟩
  · rintro ⟨hu,hw⟩ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    obtain ⟨⟨j,k⟩,hjk⟩ := Function.ne_iff.mp hw
    exact mul_ne_zero hi hjk (congrFun (congrFun (congrFun h i) j) k)

theorem neB (u : Party) (w : TwoParty) : splitB u w ≠ 0 ↔ u ≠ 0 ∧ w ≠ 0 := by
  rw [← rotate_ne]
  exact neA u w

theorem neC (u : Party) (w : TwoParty) : splitC u w ≠ 0 ↔ u ≠ 0 ∧ w ≠ 0 := by
  rw [← rotate_ne]
  exact neB u w

theorem pairingA (u : Party) (w : TwoParty) (a b c : Party) :
    inner3 (splitA u w) (prodVec a b c) = pairing u a w b c := by
  unfold inner3 pairing ip ip2
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [splitA, prodVec, star_mul]
  ring

theorem pairingB (u : Party) (w : TwoParty) (a b c : Party) :
    inner3 (splitB u w) (prodVec a b c) = pairing u b w c a := by
  rw [← rotate_inner, rotate_prod]
  exact pairingA u w b c a

theorem pairingC (u : Party) (w : TwoParty) (a b c : Party) :
    inner3 (splitC u w) (prodVec a b c) = pairing u c w a b := by
  rw [← rotate_inner, rotate_prod]
  exact pairingB u w b c a

theorem semantic_equivalence {n : ℕ} (a b c : Fin n → Party) :
    Family a b c ↔ Direct a b c := by
  simp only [Direct, Family, product_ne]
  constructor
  · rintro ⟨hn,ho,ha,hb,hc⟩
    refine ⟨hn,ho,?_⟩
    rintro s hs ⟨u,w,h | h | h⟩
    · subst s
      obtain ⟨hu,hw⟩ := (neA u w).mp hs
      simpa only [pairingA] using ha u hu w hw
    · subst s
      obtain ⟨hu,hw⟩ := (neB u w).mp hs
      simpa only [pairingB] using hb u hu w hw
    · subst s
      obtain ⟨hu,hw⟩ := (neC u w).mp hs
      simpa only [pairingC] using hc u hu w hw
  · rintro ⟨hn,ho,h⟩
    refine ⟨hn,ho,?_,?_,?_⟩
    · intro u hu w hw
      simpa only [pairingA] using
        h (splitA u w) ((neA u w).mpr ⟨hu,hw⟩) ⟨u,w,Or.inl rfl⟩
    · intro u hu w hw
      simpa only [pairingB] using
        h (splitB u w) ((neB u w).mpr ⟨hu,hw⟩) ⟨u,w,Or.inr (Or.inl rfl)⟩
    · intro u hu w hw
      simpa only [pairingC] using
        h (splitC u w) ((neC u w).mpr ⟨hu,hw⟩) ⟨u,w,Or.inr (Or.inr rfl)⟩

theorem formulation_equivalence {n : ℕ} (a b c : Fin n → Party) :
    Family a b c ↔ IsGUPB a b c := by
  rw [semantic_equivalence]
  dsimp only [Direct, IsGUPB]
  constructor
  · rintro ⟨hn, ho, hc⟩
    refine ⟨hn, ho, ?_⟩
    intro s hp h
    by_contra hs
    obtain ⟨i, hi⟩ := hc s hs hp
    exact hi (h i)
  · rintro ⟨hn, ho, hc⟩
    refine ⟨hn, ho, ?_⟩
    intro s hs hp
    apply Classical.byContradiction
    intro h
    exact hs (hc s hp (fun i => Classical.byContradiction (fun hi => h ⟨i, hi⟩)))

theorem construction : ∃ a b c : Fin 24 → Party, IsGUPB a b c := by
  obtain ⟨a, b, c, ⟨hn, ho⟩, h⟩ := factored_existence
  exact ⟨a, b, c, (formulation_equivalence a b c).mp ⟨hn, ho, h⟩⟩

/-- The witness attains the lower bound. -/
theorem minimum : IsLeast {n : ℕ | ∃ a b c : Fin n → Party, IsGUPB a b c} 24 := by
  simpa only [← formulation_equivalence] using factored_minimum



/-- The accepted statement uses the same Hermitian convention as this witness. -/
theorem official_ip (u x : Party) :
    OMA.S_three_ququart_genuinely_unextendible_product_basis.inner4 u x = ip u x := rfl

theorem official_pair (w : TwoParty) (y z : Party) :
    OMA.S_three_ququart_genuinely_unextendible_product_basis.innerPair w y z =
      ip2 w (fun p => y p.1 * z p.2) := by
  simp [OMA.S_three_ququart_genuinely_unextendible_product_basis.innerPair, ip2,
    Fintype.sum_prod_type]

theorem official_cut (a b c : Fin 24 → Party)
    (h : ∀ u : Party, u ≠ 0 → ∀ w : TwoParty, w ≠ 0 →
      ∃ i, pairing u (a i) w (b i) (c i) ≠ 0) :
    OMA.S_three_ququart_genuinely_unextendible_product_basis.UnextendibleAcross a b c := by
  intro u hu w hw
  obtain ⟨i, hi⟩ := h u hu w hw
  exact ⟨i, by simpa only [official_ip, official_pair, pairing] using hi⟩

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
end

open OMA.Physics.three_ququart_genuinely_unextendible_product_basis in
theorem OMA.solution : type_of% @OMA.S_three_ququart_genuinely_unextendible_product_basis.main := by
  obtain ⟨a, b, c, ⟨hn, ho⟩, hA, hB, hC⟩ := factored_existence
  refine ⟨a, b, c, hn, ?_, official_cut a b c hA, official_cut b c a hB,
    official_cut c a b hC⟩
  intro i j hij
  rw [official_ip, official_ip, official_ip, ← factor_ip]
  exact ho i j hij
