import OMAStatements.S_mo_266531

-- Problem: The rank of a triangle-free matrix
-- Credit: @UsernameUsername11

/-!
# A signed counterexample to the real-matrix bound in MO 266531

Use words of length k on four letters, and points p = (x,y) consisting
of two d-vectors with entries in [0,B). Each vertex is a word and a point.

Let C be the identity minus the four-cycle shift. Its rank is at most three.
Telescope its tensor power starting with the all-ones matrix. In the term
for position i, split C - J by its source letter a. Split the -2 in each row
into two copies of -1, using two colors (i,a,0) and (i,a,1). Each term
has rank at most 3^k and cannot occur twice in succession.

Give each color its own integer slope t. For that color keep just the
entries between points with equal labels (‖y‖², x + t y). Keep the initial
all-ones term just between identical points. On any fixed point this
recovers the tensor power of C. Between different points, at most one color
can give a label collision, so the entries remain in {0,1,-1}. In a triangle on three different points, the three
projections would make the y-vectors collinear on one sphere, forcing
equality. Thus there are no forbidden cycles.

The rank cost is one per point plus at most 3^k per color and label.
At d = 32, B = 3^128 and k = 4096 this is strictly less than the order
to the power 2/3. Only the final arithmetic depends on these choices.

The equal-radius argument is Behrend's sphere idea. For related uses of
layers in a different rank problem, see Lu, Wu and Zhou, arXiv:2610.22902.
The question here is the real formulation at https://mathoverflow.net/q/266531.
-/

open Matrix Finset
open scoped Classical
noncomputable section
namespace Lev

/-- The identity minus a directed four-cycle permutation. -/
private def cycle (a b : Fin 4) : ℝ :=
  if a = b then 1 else if (a.val + 1) % 4 = b.val then -1 else 0

private lemma cycle_diag (a : Fin 4) : cycle a a = 1 := by simp [cycle]

private lemma cycle_triangle (a b c : Fin 4)
    (ab : cycle a b ≠ 0) (bc : cycle b c ≠ 0) (ca : cycle c a ≠ 0) :
    a = b ∧ b = c := by
  have step (i j : Fin 4) (h : cycle i j ≠ 0) : i = j ∨ (i.val + 1) % 4 = j.val := by
    by_contra! h'
    simp [cycle, h'.1, h'.2] at h
  have := step a b ab
  have := step b c bc
  have := step c a ca
  omega

private def L (a : Fin 4) (b : Fin 3) : ℝ :=
  if a.val = 3 then -1 else if a.val = b.val then 1 else 0

private def R (b : Fin 3) (a : Fin 4) : ℝ :=
  if b.val = a.val then 1 else if b.val + 1 = a.val then -1 else 0

private lemma cycle_factor (a b : Fin 4) :
    (∑ j, L a j * R j b) = cycle a b := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_succ, L, R, cycle]

private abbrev Word (k : ℕ) := Fin k → Fin 4
private abbrev Color (k : ℕ) := Fin k × Fin 4 × Fin 2

/-- Split each row of C - J into two signed rows, separating the double entry. -/
private def coeff (a : Fin 4) (e : Fin 2) (b : Fin 4) : ℝ :=
  if a = b then 0 else if e = 0 ∨ (a.val+1) % 4 = b.val then -1 else 0

private lemma split_row (a b : Fin 4) :
    (∑ e, coeff a e b) = cycle a b - 1 := by
  by_cases hab : a = b
  · simp [hab, coeff, cycle_diag]
  by_cases hs : (a.val+1) % 4 = b.val <;>
    norm_num [Fin.sum_univ_two, coeff, cycle, hab, hs]

variable {k : ℕ}

/-- Only the coordinates strictly before q contribute. -/
private def pref (q : ℕ) (s t : Word k) : ℝ :=
  ∏ i : Fin k, if i.val < q then cycle (s i) (t i) else 1

private lemma pref_step (q : Fin k) (s t : Word k) :
    pref (q.val + 1) s t = pref q.val s t * cycle (s q) (t q) := by
  have h : (∏ i : Fin k, if i = q then cycle (s q) (t q) else 1) = cycle (s q) (t q) := by
    simp
  unfold pref
  conv_rhs => rhs; rw [← h]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases e : i = q
  · subst i
    simp
  · have hh : i.val < q.val + 1 ↔ i.val < q.val := by omega
    simp [e, hh]

/-- Row-split terms in a telescoping expansion. A color cannot occur
on consecutive steps, because its source and target sets are disjoint. -/
private def piece (c : Color k) (s t : Word k) : ℝ :=
  pref c.1.val s t * (if s c.1 = c.2.1 then 1 else 0) * coeff c.2.1 c.2.2 (t c.1)

private lemma no_repeat {c : Color k} {s t u : Word k}
    (h : piece c s t ≠ 0) (h' : piece c t u ≠ 0) : False := by
  by_cases ht : t c.1 = c.2.1
  · simp [piece, ht, coeff] at h
  · simp [piece, ht] at h'

private lemma telescope (s t : Word k) :
    1 + ∑ c, piece c s t = ∏ i, cycle (s i) (t i) := by
  have one (q : Fin k) :
      ∑ a : Fin 4 × Fin 2, piece (q,a) s t = pref (q.val + 1) s t - pref q.val s t := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (s q), pref_step]
    · simp only [piece, if_true, mul_one, ← Finset.mul_sum, split_row, mul_sub]
    · intro b _ h
      simp [piece, Ne.symm h]
    · simp
  have h : (∑ c, piece c s t) = pref k s t - pref 0 s t := by
    rw [Fintype.sum_prod_type, ← Finset.sum_range_sub (fun n => pref n s t)]
    rw [← Fin.sum_univ_eq_sum_range (fun n => pref (n+1) s t - pref n s t)]
    exact Finset.sum_congr rfl (fun q _ => one q)
  rw [h]
  simp [pref]

private abbrev Point (d B : ℕ) := (Fin d → Fin B) × (Fin d → Fin B)
private abbrev Label (d B k : ℕ) :=
  Fin (d * B^2 + 1) × (Fin d → Fin ((8*k+1)*B))

variable {d B : ℕ}

private def slope (c : Color k) := 8*c.1.val + 2*c.2.1.val + c.2.2.val

private lemma slope_inj : Function.Injective (slope (k := k)) := by
  intro a b h
  unfold slope at h
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private def radius (p : Point d B) := ∑ i, (p.2 i).val ^ 2

/-- A label records a squared radius as well as a vector projection. -/
private def label (c : Color k) (p : Point d B) : Label d B k :=
  (⟨radius p, by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _i : Fin d, B^2 :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (p.2 i).isLt.le 2)
      _ = _ := by simp⟩,
   fun i => ⟨(p.1 i).val + slope c * (p.2 i).val, by
     have hc : slope c ≤ 8*k := by unfold slope; omega
     have hm := Nat.mul_le_mul hc (p.2 i).isLt.le
     rw [Nat.add_mul, one_mul]
     omega⟩)

private def yy (p : Point d B) (i : Fin d) : ℤ := (p.2 i).val
private def xx (p : Point d B) (i : Fin d) : ℤ := (p.1 i).val

private lemma label_rad {a : Color k} {p q : Point d B} (h : label a p = label a q) :
    (∑ i, yy p i ^ 2) = ∑ i, yy q i ^ 2 := by
  have he : radius p = radius q := congrArg (fun z => z.1.val) h
  unfold radius at he
  unfold yy
  exact_mod_cast he

private lemma label_lin {a : Color k} {p q : Point d B} (h : label a p = label a q)
    (i : Fin d) :
    xx p i + (slope a : ℤ) * yy p i = xx q i + (slope a : ℤ) * yy q i := by
  have he : (p.1 i).val + slope a * (p.2 i).val =
      (q.1 i).val + slope a * (q.2 i).val := congrArg (fun z => (z.2 i).val) h
  unfold xx yy
  exact_mod_cast he

private lemma point_eq {a : Color k} {p q : Point d B} (h : label a p = label a q)
    (hy : ∀ i, yy p i = yy q i) : p = q := by
  apply Prod.ext
  · funext i
    have e := label_lin h i
    rw [hy i] at e
    have hx := add_right_cancel e
    exact Fin.ext (Int.ofNat_injective hx)
  · funext i
    exact Fin.ext (Int.ofNat_injective (hy i))

private lemma two_labels {a b : Color k} {p q : Point d B}
    (ha : label a p = label a q) (hb : label b p = label b q) (hne : a ≠ b) : p = q := by
  apply point_eq ha
  intro i
  have hn : (slope a : ℤ) ≠ slope b := by exact_mod_cast slope_inj.ne hne
  have hz : ((slope a : ℤ) - slope b) * (yy p i - yy q i) = 0 := by
    linear_combination label_lin ha i - label_lin hb i
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn))

/-- Three collinear vectors of the same norm cannot be distinct.
The identity is used over ℤ so there is no rounding or division. -/
private lemma sphere {f g h : Fin d → ℤ} {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (fg : (∑ i, f i ^ 2) = ∑ i, g i ^ 2)
    (gh : (∑ i, g i ^ 2) = ∑ i, h i ^ 2)
    (lin : ∀ i, u * f i + v * g i = (u+v) * h i) :
    ∀ i, f i = g i := by
  have hz : (u*v) * (∑ i, (f i - g i)^2) = 0 := by
    calc
      _ = (u+v)*u * (∑ i, f i ^ 2) + (u+v)*v * (∑ i, g i ^ 2) -
            (u+v)^2 * (∑ i, h i ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          linear_combination -(u*f i + v*g i + (u+v)*h i) * lin i
      _ = 0 := by rw [fg, gh]; ring
  have hs := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hu hv)
  intro i
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j - g j))).mp hs i
    (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

private lemma rainbow {a b c : Color k} {p q r : Point d B}
    (ha : label a p = label a q) (hb : label b q = label b r) (hc : label c r = label c p)
    (hac : a ≠ c) (hba : b ≠ a) : p = q := by
  have hn : (slope a : ℤ) ≠ slope c := by exact_mod_cast slope_inj.ne hac
  have hm : (slope b : ℤ) ≠ slope a := by exact_mod_cast slope_inj.ne hba
  apply point_eq ha
  apply sphere (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hm) (label_rad ha) (label_rad hb)
  intro i
  linear_combination label_lin ha i + label_lin hb i + label_lin hc i

private abbrev Vertex (d B k : ℕ) := Word k × Point d B

/-- On equal points this is the tensor power of the four-cycle matrix.
Between distinct points we keep only terms whose labels coincide. -/
private def mat (d B k : ℕ) : Matrix (Vertex d B k) (Vertex d B k) ℝ :=
  fun x y => (if x.2 = y.2 then 1 else 0) +
    ∑ c : Color k, piece c x.1 y.1 * (if label c x.2 = label c y.2 then 1 else 0)

private lemma same_point {x y : Vertex d B k} (h : x.2 = y.2) :
    mat d B k x y = ∏ i, cycle (x.1 i) (y.1 i) := by
  simpa only [mat, h, if_true, mul_one] using telescope x.1 y.1

private lemma diag (x : Vertex d B k) : mat d B k x x = 1 := by
  rw [same_point rfl]
  simp [cycle_diag]

private lemma colored {x y : Vertex d B k} (h : mat d B k x y ≠ 0) (hne : x.2 ≠ y.2) :
    ∃ c : Color k, piece c x.1 y.1 ≠ 0 ∧ label c x.2 = label c y.2 := by
  simp only [mat, if_neg hne, zero_add] at h
  obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hc
  refine ⟨c, h₁, ?_⟩
  by_contra hn
  simp [hn] at h₂

private lemma backtrack {x y z : Vertex d B k} (h : mat d B k x y ≠ 0)
    (g : mat d B k y z ≠ 0) (e : z.2 = x.2) : x.2 = y.2 := by
  by_contra hn
  obtain ⟨a, ha, ea⟩ := colored h hn
  obtain ⟨b, hb, eb⟩ := colored g (by rw [e]; exact Ne.symm hn)
  rw [e] at eb
  apply hn
  apply two_labels ea eb.symm
  rintro rfl
  exact no_repeat ha hb

private lemma triangle (x y z : Vertex d B k)
    (h : mat d B k x y * mat d B k y z * mat d B k z x ≠ 0) : x = y ∧ y = z := by
  obtain ⟨⟨hxy, hyz⟩, hzx⟩ := (mul_ne_zero_iff.trans (and_congr_left'
    mul_ne_zero_iff)).mp h
  have ep : x.2 = y.2 := by
    by_contra hn
    have hne : y.2 ≠ z.2 := by
      intro e
      exact hn ((backtrack hzx hxy e).symm.trans e.symm)
    have hne' : z.2 ≠ x.2 := fun e => hn (backtrack hxy hyz e)
    obtain ⟨a, ha, ea⟩ := colored hxy hn
    obtain ⟨b, hb, eb⟩ := colored hyz hne
    obtain ⟨c, hc, ec⟩ := colored hzx hne'
    apply hn
    apply rainbow ea eb ec
    · rintro rfl
      exact no_repeat hc ha
    · rintro rfl
      exact no_repeat ha hb
  have eq := backtrack hyz hzx ep
  rw [same_point ep] at hxy
  rw [same_point eq] at hyz
  rw [same_point (ep.trans eq).symm] at hzx
  have steps (i : Fin k) := cycle_triangle (x.1 i) (y.1 i) (z.1 i)
    (Finset.prod_ne_zero_iff.mp hxy i (Finset.mem_univ _))
    (Finset.prod_ne_zero_iff.mp hyz i (Finset.mem_univ _))
    (Finset.prod_ne_zero_iff.mp hzx i (Finset.mem_univ _))
  exact ⟨Prod.ext (funext fun i => (steps i).1) ep, Prod.ext (funext fun i => (steps i).2) eq⟩

private def Signed (t : ℝ) : Prop := t = 0 ∨ t = 1 ∨ t = -1

private lemma signed_mul {a b : ℝ} (ha : Signed a) (hb : Signed b) : Signed (a*b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num [Signed]

private lemma signed_prod {ι : Type} [Fintype ι] (f : ι → ℝ)
    (h : ∀ i, Signed (f i)) : Signed (∏ i, f i) := by
  exact Finset.prod_induction _ Signed (fun _ _ => signed_mul) (by simp [Signed])
    (fun i _ => h i)

private lemma signed_cycle (a b : Fin 4) : Signed (cycle a b) := by
  unfold cycle
  split_ifs <;> simp [Signed]

private lemma signed_piece (c : Color k) (s t : Word k) : Signed (piece c s t) := by
  apply signed_mul
  · apply signed_mul
    · apply signed_prod
      intro i
      split_ifs
      · exact signed_cycle _ _
      · simp [Signed]
    · split_ifs <;> simp [Signed]
  · unfold coeff
    split_ifs <;> simp [Signed]

/-- At distinct points at most one color contributes. Thus the counterexample
even satisfies the entry restriction in the first version of the question. -/
private lemma signed_mat (x y : Vertex d B k) : Signed (mat d B k x y) := by
  by_cases e : x.2 = y.2
  · rw [same_point e]
    exact signed_prod _ (fun i => signed_cycle _ _)
  by_cases hz : mat d B k x y = 0
  · exact Or.inl hz
  obtain ⟨a, _, ha⟩ := colored hz e
  simp only [mat, if_neg e, zero_add]
  rw [Finset.sum_eq_single a]
  · rw [if_pos ha, mul_one]
    exact signed_piece _ _ _
  · intro b _ hba
    have ne : label b x.2 ≠ label b y.2 := fun hb => e (two_labels hb ha hba)
    simp [ne]
  · simp

private abbrev BasisWord (k : ℕ) := Fin k → Fin 3

private def leftAtom (q : ℕ) (i : Fin k) (s : Word k) (j : Fin 3) : ℝ :=
  if i.val < q then L (s i) j else if j = 0 then 1 else 0

private def rightAtom (q : ℕ) (i : Fin k) (t : Word k) (j : Fin 3) : ℝ :=
  if i.val < q then R j (t i) else 1

private def leftPref (q : ℕ) (s : Word k) (w : BasisWord k) : ℝ :=
  ∏ i, leftAtom q i s (w i)

private def rightPref (q : ℕ) (t : Word k) (w : BasisWord k) : ℝ :=
  ∏ i, rightAtom q i t (w i)

private lemma pref_factor (q : ℕ) (s t : Word k) :
    (∑ w, leftPref q s w * rightPref q t w) = pref q s t := by
  simp only [leftPref, rightPref, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin 3) => leftAtom q i s j * rightAtom q i t j)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i.val < q
  · simpa only [leftAtom, rightAtom, if_pos h] using cycle_factor (s i) (t i)
  · simp [leftAtom, rightAtom, h]

/-- Factor the matrix through one slot per point, and one slot per
triple of a color, a basis word and a label. -/
private abbrev Slot (d B k : ℕ) :=
  Point d B ⊕ (Color k × BasisWord k × Label d B k)

private def leftMat (d B k : ℕ) : Matrix (Vertex d B k) (Slot d B k) ℝ :=
  fun x z => match z with
  | .inl p => if x.2 = p then 1 else 0
  | .inr (c,w,l) => (leftPref c.1.val x.1 w * (if x.1 c.1 = c.2.1 then 1 else 0)) *
      (if label c x.2 = l then 1 else 0)

private def rightMat (d B k : ℕ) : Matrix (Slot d B k) (Vertex d B k) ℝ :=
  fun z y => match z with
  | .inl p => if p = y.2 then 1 else 0
  | .inr (c,w,l) => (rightPref c.1.val y.1 w * coeff c.2.1 c.2.2 (y.1 c.1)) *
      (if l = label c y.2 then 1 else 0)

private lemma block_factor (x y : Vertex d B k) (c : Color k) :
    (∑ z : BasisWord k × Label d B k,
      leftMat d B k x (.inr (c,z)) * rightMat d B k (.inr (c,z)) y) =
      piece c x.1 y.1 * (if label c x.2 = label c y.2 then 1 else 0) := by
  rw [Fintype.sum_prod_type, piece, ← pref_factor]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (label c x.2)]
  · simp only [leftMat, rightMat, if_true]
    ring
  · intro l _ hl
    simp [leftMat, Ne.symm hl]
  · simp

private lemma factor (d B k : ℕ) : mat d B k = leftMat d B k * rightMat d B k := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Color k)]
  simp only [block_factor, mat]
  congr 1
  rw [Finset.sum_eq_single x.2]
  · simp [leftMat, rightMat]
  · intro p _ hp
    simp [leftMat, Ne.symm hp]
  · simp

private lemma rank_bound (d B k : ℕ) :
    (mat d B k).rank ≤ Fintype.card (Slot d B k) := by
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

private lemma slot_card (d B k : ℕ) :
    Fintype.card (Slot d B k) =
    B^d * B^d + k*(4*2) * (3^k * ((d*B^2+1) * ((8*k+1)*B)^d)) := by
  simp only [Slot, Point, Color, BasisWord, Label, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]

private lemma vertex_card (d B k : ℕ) :
    Fintype.card (Vertex d B k) = 4^k * (B^d * B^d) := by
  simp only [Vertex, Word, Point, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- A signed example with unit diagonal under a purely numerical condition. -/
private theorem witness (d B k : ℕ)
    (bound : (B^d * B^d + k*(4*2) * (3^k * ((d*B^2+1) * ((8*k+1)*B)^d)))^3 <
      (4^k * (B^d * B^d))^2) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, Signed (A i j)) ∧ (∀ i, A i i = 1) ∧
      (∀ i j k, A i j * A j k * A k i ≠ 0 → i = j ∧ j = k) ∧ A.rank^3 < n^2 := by
  rw [← slot_card d B k, ← vertex_card d B k] at bound
  let e := (Fintype.equivFin (Vertex d B k)).symm
  refine ⟨_, (mat d B k).submatrix e e, fun i j => signed_mat (e i) (e j),
    fun i => diag (e i), ?_, ?_⟩
  · intro i j l h
    obtain ⟨eq₁, eq₂⟩ := triangle (e i) (e j) (e l) h
    exact ⟨e.injective eq₁, e.injective eq₂⟩
  · have upper := (Matrix.rank_submatrix_le (mat d B k) e e).trans (rank_bound d B k)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left upper 3) bound

end Lev

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266531.main) := by
  intro claim
  obtain ⟨n, A, _, hd, ht, hr⟩ := Lev.witness 32 (3^128) 4096 (by decide +kernel)
  exact (not_le_of_gt hr) (claim n A (fun i => by rw [hd]; exact one_ne_zero) ht)

end
