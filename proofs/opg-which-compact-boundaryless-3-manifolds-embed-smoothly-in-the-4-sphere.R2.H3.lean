import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R2

-- Credit: @longvvy

open OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere

namespace RationalSeparation

/-!
A certificate gives rational positions and a finite list of rational affine
separators. For every pair of disjoint faces we ask for one separator from
the list. Only strict inequalities at individual vertices have to be checked.
-/

/- Rational arithmetic on triples of naturals. The denominator is stored
minus one, so even an arbitrary input code denotes a rational. -/
private abbrev Frac := ℕ × ℕ × ℕ

private def den (x : Frac) := x.2.2 + 1
private def rat (x : Frac) : ℚ := ((x.1 : ℚ) - x.2.1) / den x

private def pack (q : ℚ) : Frac := (q.num.toNat, (-q.num).toNat, q.den - 1)

private lemma rat_pack (q : ℚ) : rat (pack q) = q := by
  have h : (q.num.toNat : ℚ) - (-q.num).toNat = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg q.num
  change ((q.num.toNat : ℚ) - (-q.num).toNat) / ↑(q.den - 1 + 1) = q
  rw [h, Nat.sub_add_cancel q.den_pos, Rat.num_div_den]

private def plus (x y : Frac) : Frac :=
  (x.1 * den y + y.1 * den x, x.2.1 * den y + y.2.1 * den x, den x * den y - 1)

private def times (x y : Frac) : Frac :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1, den x * den y - 1)

private def below (x y : Frac) : Prop :=
  x.1 * den y + y.2.1 * den x < y.1 * den x + x.2.1 * den y

private lemma pos (x : Frac) : 0 < den x := Nat.succ_pos _

private lemma rat_plus (x y : Frac) : rat (plus x y) = rat x + rat y := by
  have d : den (plus x y) = den x * den y := Nat.sub_add_cancel (Nat.mul_pos (pos x) (pos y))
  unfold rat
  rw [d]
  simp only [plus, Nat.cast_add, Nat.cast_mul]
  have dx : (den x : ℚ) ≠ 0 := by exact_mod_cast (pos x).ne'
  have dy : (den y : ℚ) ≠ 0 := by exact_mod_cast (pos y).ne'
  field_simp
  ring

private lemma rat_times (x y : Frac) : rat (times x y) = rat x * rat y := by
  have d : den (times x y) = den x * den y := Nat.sub_add_cancel (Nat.mul_pos (pos x) (pos y))
  unfold rat
  rw [d, div_mul_div_comm]
  simp only [times, Nat.cast_add, Nat.cast_mul]
  congr 1
  ring

private lemma below_iff (x y : Frac) : below x y ↔ rat x < rat y := by
  unfold rat
  rw [div_lt_div_iff₀ (by exact_mod_cast pos x) (by exact_mod_cast pos y)]
  unfold below
  rw [sub_mul, sub_mul]
  have h : (x.1 * den y + y.2.1 * den x < y.1 * den x + x.2.1 * den y) ↔
      (x.1 : ℚ) * den y + (y.2.1 : ℚ) * den x < (y.1 : ℚ) * den x + (x.2.1 : ℚ) * den y := by
    norm_cast
  rw [h]
  constructor <;> intro hlt <;> linarith

private abbrev Vec := Fin 4 → Frac
private abbrev Plane := Vec × Frac
private abbrev Cert := List Vec × List Plane

private def dot (x y : Vec) : Frac :=
  plus (plus (times (x 0) (y 0)) (times (x 1) (y 1)))
    (plus (times (x 2) (y 2)) (times (x 3) (y 3)))

private def vec (x : Vec) : Fin 4 → ℝ := fun j => (rat (x j) : ℝ)
private def val (u x : Fin 4 → ℝ) : ℝ := ∑ j, u j * x j

private lemma eval_dot (u x : Vec) : (rat (dot u x) : ℝ) = val (vec u) (vec x) := by
  simp only [dot, rat_plus, rat_times, Rat.cast_add, Rat.cast_mul, val, vec,
    Fin.sum_univ_four, add_assoc]

private def point (p : List Vec) (i : ℕ) : Vec := p.getD i default

private def face (w : TriangulationCode) (s : List ℕ) : Prop :=
  ∃ f ∈ w.2, ∀ i ∈ s, i ∈ f

private def apart (s t : List ℕ) : Prop := ∀ i ∈ s, i ∉ t

private def separates (p : List Vec) (h : Plane) (s t : List ℕ) : Prop :=
  (∀ i ∈ s, below (dot h.1 (point p i)) h.2) ∧
  (∀ i ∈ t, below h.2 (dot h.1 (point p i)))

private def supports (w : TriangulationCode) := (List.range w.1).sublists'

private def valid (z : TriangulationCode × Cert) : Prop :=
  ∀ s ∈ supports z.1, ∀ t ∈ supports z.1,
    (face z.1 s ∧ face z.1 t ∧ apart s t) →
      ∃ h ∈ z.2.2, separates z.2.1 h s t

section Verification

open Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

private lemma pDen : Primrec den :=
  nat_add.comp (snd.comp snd) (const 1)

private lemma pPlus : Primrec₂ plus := by
  have a : Primrec (fun z : Frac × Frac => z.1.1 * den z.2 + z.2.1 * den z.1) :=
    nat_add.comp (nat_mul.comp (fst.comp fst) (pDen.comp snd))
      (nat_mul.comp (fst.comp snd) (pDen.comp fst))
  have b : Primrec (fun z : Frac × Frac => z.1.2.1 * den z.2 + z.2.2.1 * den z.1) :=
    nat_add.comp (nat_mul.comp (fst.comp (snd.comp fst)) (pDen.comp snd))
      (nat_mul.comp (fst.comp (snd.comp snd)) (pDen.comp fst))
  exact .mk (a.pair (b.pair (nat_sub.comp
    (nat_mul.comp (pDen.comp fst) (pDen.comp snd)) (const 1))))

private lemma pTimes : Primrec₂ times := by
  have a : Primrec (fun z : Frac × Frac => z.1.1 * z.2.1 + z.1.2.1 * z.2.2.1) :=
    nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
  have b : Primrec (fun z : Frac × Frac => z.1.1 * z.2.2.1 + z.1.2.1 * z.2.1) :=
    nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp (snd.comp snd)))
      (nat_mul.comp (fst.comp (snd.comp fst)) (fst.comp snd))
  exact .mk (a.pair (b.pair (nat_sub.comp
    (nat_mul.comp (pDen.comp fst) (pDen.comp snd)) (const 1))))

private lemma pBelow : PrimrecRel below := by
  have a : Primrec (fun z : Frac × Frac => z.1.1 * den z.2 + z.2.2.1 * den z.1) :=
    nat_add.comp (nat_mul.comp (fst.comp fst) (pDen.comp snd))
      (nat_mul.comp (fst.comp (snd.comp snd)) (pDen.comp fst))
  have b : Primrec (fun z : Frac × Frac => z.2.1 * den z.1 + z.1.2.1 * den z.2) :=
    nat_add.comp (nat_mul.comp (fst.comp snd) (pDen.comp fst))
      (nat_mul.comp (fst.comp (snd.comp fst)) (pDen.comp snd))
  exact nat_lt.comp a b

private lemma pDot : Primrec₂ dot := by
  have f (i : Fin 4) : Primrec (fun z : Vec × Vec => times (z.1 i) (z.2 i)) :=
    pTimes.comp (fin_app.comp fst (const i)) (fin_app.comp snd (const i))
  exact .mk (pPlus.comp (pPlus.comp (f 0) (f 1)) (pPlus.comp (f 2) (f 3)))

private lemma pPoint : Primrec₂ point := list_getD default

private lemma pAll {l : α → List β} {P : α → β → Prop}
    (hl : Primrec l) (hP : PrimrecPred fun z : α × β => P z.1 z.2) :
    PrimrecPred fun x => ∀ i ∈ l x, P x i := by
  have h : PrimrecRel (fun i x => P x i) := hP.comp (snd.pair fst)
  exact h.forall_mem_list.comp hl Primrec.id

private lemma pEx {l : α → List β} {P : α → β → Prop}
    (hl : Primrec l) (hP : PrimrecPred fun z : α × β => P z.1 z.2) :
    PrimrecPred fun x => ∃ i ∈ l x, P x i := by
  have h : PrimrecRel (fun i x => P x i) := hP.comp (snd.pair fst)
  exact h.exists_mem_list.comp hl Primrec.id

private lemma pMem {i : α → ℕ} {l : α → List ℕ}
    (hi : Primrec i) (hl : Primrec l) : PrimrecPred fun x => i x ∈ l x :=
  ((Primrec.eq.exists_mem_list).comp hl hi).of_eq (by simp)

private lemma pSub : Primrec (@List.sublists' ℕ) := by
  let step := fun z : ℕ × List (List ℕ) => z.2 ++ z.2.map (List.cons z.1)
  have hs : Primrec step :=
    list_append.comp snd (list_map snd (.mk (list_cons.comp (fst.comp fst) snd)))
  have hp : Primrec (fun l : List ℕ => l.foldr (fun i u => step (i, u)) [[]]) :=
    list_foldr Primrec.id (const [[]]) (h := fun _ z => step z) (.mk (hs.comp snd))
  apply hp.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih, List.sublists'_cons, step]

private lemma pFace {w : α → TriangulationCode} {s : α → List ℕ}
    (hw : Primrec w) (hs : Primrec s) : PrimrecPred fun x => face (w x) (s x) := by
  unfold face
  refine pEx (snd.comp hw) ?_
  refine pAll (hs.comp fst) ?_
  exact pMem snd (snd.comp fst)

private lemma pApart {s t : α → List ℕ} (hs : Primrec s) (ht : Primrec t) :
    PrimrecPred fun x => apart (s x) (t x) := by
  unfold apart
  exact pAll hs (pMem snd (ht.comp fst)).not

private lemma pSep {p : α → List Vec} {h : α → Plane} {s t : α → List ℕ}
    (hp : Primrec p) (hh : Primrec h) (hs : Primrec s) (ht : Primrec t) :
    PrimrecPred fun x => separates (p x) (h x) (s x) (t x) := by
  have eval : Primrec (fun z : α × ℕ => dot (h z.1).1 (point (p z.1) z.2)) :=
    pDot.comp (fst.comp (hh.comp fst)) (pPoint.comp (hp.comp fst) snd)
  unfold separates
  exact (pAll hs (pBelow.comp eval (snd.comp (hh.comp fst)))).and
    (pAll ht (pBelow.comp (snd.comp (hh.comp fst)) eval))

private lemma pValid : PrimrecPred valid := by
  have h : Primrec supports := pSub.comp (list_range.comp fst)
  unfold valid
  refine pAll (h.comp fst) ?_
  refine pAll (h.comp (fst.comp fst)) ?_
  have h₁ : Primrec (fun z : ((TriangulationCode × Cert) × List ℕ) × List ℕ => z.1.1.1) :=
    fst.comp (fst.comp fst)
  have hc := (pFace h₁ (snd.comp fst)).and ((pFace h₁ snd).and (pApart (snd.comp fst) snd))
  have he : PrimrecPred fun z : ((TriangulationCode × Cert) × List ℕ) × List ℕ =>
      ∃ h ∈ z.1.1.2.2, separates z.1.1.2.1 h z.1.2 z.2 := by
    refine pEx (snd.comp (snd.comp (fst.comp fst))) ?_
    exact pSep (fst.comp (snd.comp (fst.comp (fst.comp fst)))) snd
      (snd.comp (fst.comp fst)) (snd.comp fst)
  exact (hc.not.or he).of_eq fun _ => (imp_iff_not_or).symm

end Verification

/- From a verified list of planes to separation of realizations. -/
private abbrev Space := Fin 4 → ℝ

private def faithful (w : TriangulationCode) (p : Fin w.1 → Space) : Prop :=
  ∀ x y : Realization w, (∀ i, x.val i = 0 ∨ y.val i = 0) →
    (∑ i, x.val i • p i) ≠ (∑ i, y.val i • p i)

private def cuts {n : ℕ} (p : Fin n → Space) (s t : List ℕ) (h : Space × ℝ) : Prop :=
  ∀ i, (i.val ∈ s → val h.1 (p i) < h.2) ∧ (i.val ∈ t → h.2 < val h.1 (p i))

private def readPlane (h : Plane) : Space × ℝ := (vec h.1, rat h.2)

private lemma separates_iff {w : TriangulationCode} (p : List Vec) (h : Plane)
    {s t : List ℕ} (hs : s ∈ supports w) (ht : t ∈ supports w) :
    separates p h s t ↔ cuts (fun i : Fin w.1 => vec (point p i.val)) s t (readPlane h) := by
  have bound {u : List ℕ} (hu : u ∈ supports w) {i : ℕ} (hi : i ∈ u) : i < w.1 :=
    List.mem_range.mp ((List.mem_sublists'.mp hu).subset hi)
  simp only [separates, cuts, readPlane, below_iff, ← Rat.cast_lt (K := ℝ), eval_dot]
  constructor
  · exact fun ⟨a,b⟩ i => ⟨a i.val, b i.val⟩
  · exact fun h => ⟨fun i hi => (h ⟨i, bound hs hi⟩).1 hi,
      fun i hi => (h ⟨i, bound ht hi⟩).2 hi⟩

private lemma linear_val (u : Space) : IsLinearMap ℝ (val u) := by
  constructor
  · intro x y
    simp only [val, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c x
    simp only [val, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma weighted {w : TriangulationCode} (p : Fin w.1 → Space) (x : Realization w)
    {A : Set Space} (hA : Convex ℝ A) (h : ∀ i, x.val i ≠ 0 → p i ∈ A) :
    (∑ i, x.val i • p i) ∈ A := by
  classical
  let S := Finset.univ.filter fun i => x.val i ≠ 0
  have hsum : ∑ i ∈ S, x.val i = 1 := by
    unfold S
    rw [Finset.sum_filter_ne_zero, x.property.2.1]
  have he : ∑ i ∈ S, x.val i • p i = ∑ i, x.val i • p i := by
    apply Finset.sum_filter_of_ne
    intro i _ hi hx
    exact hi (by rw [hx, zero_smul])
  rw [← he]
  exact hA.sum_mem (fun i _ => x.property.1 i) hsum fun i hi => h i (Finset.mem_filter.mp hi).2

private lemma support_of {w : TriangulationCode} (x : Realization w) :
    ∃ s ∈ supports w, face w s ∧ ∀ i : Fin w.1, i.val ∈ s ↔ x.val i ≠ 0 := by
  classical
  let keep := fun j : ℕ => ∃ i : Fin w.1, i.val = j ∧ x.val i ≠ 0
  let s := (List.range w.1).filter fun j => decide (keep j)
  have mem (j : ℕ) : j ∈ s ↔ j < w.1 ∧ keep j := by simp [s]
  obtain ⟨f, hf, h⟩ := x.property.2.2
  refine ⟨s, List.mem_sublists'.mpr List.filter_sublist, ⟨f,hf,?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, rfl, hi⟩ := ((mem j).mp hj).2
    exact h i hi
  · intro i
    rw [mem]
    refine ⟨fun h => ?_, fun hi => ⟨i.isLt, i, rfl, hi⟩⟩
    obtain ⟨k, hk, he⟩ := h.2
    exact Fin.ext hk ▸ he

private lemma sound {w : TriangulationCode} {c : Cert} (hc : valid (w,c)) :
    faithful w (fun i => vec (point c.1 i.val)) := by
  intro x y dis eq
  obtain ⟨s, hs, fs, xs⟩ := support_of x
  obtain ⟨t, ht, ft, yt⟩ := support_of y
  have st : apart s t := by
    intro j hj hk
    let i : Fin w.1 := ⟨j, List.mem_range.mp ((List.mem_sublists'.mp hs).subset hj)⟩
    exact (dis i).elim ((xs i).mp hj) ((yt i).mp hk)
  obtain ⟨h, _, hh⟩ := hc s hs t ht ⟨fs, ft, st⟩
  have cut := (separates_iff c.1 h hs ht).mp hh
  let p := fun i : Fin w.1 => vec (point c.1 i.val)
  have hx : val (readPlane h).1 (∑ i, x.val i • p i) < (readPlane h).2 :=
    weighted p x (convex_halfSpace_lt (linear_val _) _) fun i hi => (cut i).1 ((xs i).mpr hi)
  have hy : (readPlane h).2 < val (readPlane h).1 (∑ i, y.val i • p i) :=
    weighted p y (convex_halfSpace_gt (linear_val _) _) fun i hi => (cut i).2 ((yt i).mpr hi)
  change (∑ i, x.val i • p i) = (∑ i, y.val i • p i) at eq
  rw [eq] at hx
  exact (not_lt_of_ge hy.le) hx

/- Conversely, a collision of convex hulls would give two realizations
with disjoint supports and identical images. -/
private def vertices {n : ℕ} (p : Fin n → Space) (s : List ℕ) : Set Space :=
  p '' {i | i.val ∈ s}

private lemma lift_hull {w : TriangulationCode} (p : Fin w.1 → Space) {s : List ℕ}
    (hs : face w s) {z : Space} (hz : z ∈ convexHull ℝ (vertices p s)) :
    ∃ x : Realization w, (∀ i, x.val i ≠ 0 → i.val ∈ s) ∧ (∑ i, x.val i • p i) = z := by
  let A : Set Space := {y | ∃ x : Fin w.1 → ℝ, (∀ i, 0 ≤ x i) ∧
    (∑ i, x i) = 1 ∧ (∀ i, x i ≠ 0 → i.val ∈ s) ∧ (∑ i, x i • p i) = y}
  have inc : vertices p s ⊆ A := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨fun j => if i = j then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases h : i = j <;> simp [h]
    · simp
    · intro j hj
      by_cases e : i = j
      · exact e ▸ (show i.val ∈ s from hi)
      · simp [e] at hj
    · simp [ite_smul]
  have cv : Convex ℝ A := by
    rintro _ ⟨x, hx, sx, ix, rfl⟩ _ ⟨y, hy, sy, iy, rfl⟩ a b ha hb hab
    refine ⟨fun i => a * x i + b * y i, ?_, ?_, ?_, ?_⟩
    · exact fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sx, sy, mul_one, mul_one, hab]
    · intro i hn
      by_contra hi
      have hxi : x i = 0 := Classical.byContradiction fun h => hi (ix i h)
      have hyi : y i = 0 := Classical.byContradiction fun h => hi (iy i h)
      exact hn (by simp [hxi, hyi])
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  obtain ⟨x, hx, sx, ix, ex⟩ := convexHull_min inc cv hz
  obtain ⟨f, hf, sub⟩ := hs
  exact ⟨⟨x, hx, sx, f, hf, fun i hi => sub _ (ix i hi)⟩, ix, ex⟩

private lemma as_dot (f : StrongDual ℝ Space) (x : Space) :
    val (fun i => f (Pi.single i 1)) x = f x := by
  calc
    _ = ∑ i, f (Pi.single i (x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have e : (Pi.single i (x i) : Space) = x i • Pi.single i (1 : ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e, map_smul, smul_eq_mul, mul_comm]
    _ = f x := by rw [← map_sum, Finset.univ_sum_single]

private lemma real_cut {w : TriangulationCode} {p : Fin w.1 → Space} (hp : faithful w p)
    {s t : List ℕ} (hs : face w s) (ht : face w t) (hd : apart s t) :
    ∃ h, cuts p s t h := by
  have dis : Disjoint (convexHull ℝ (vertices p s)) (convexHull ℝ (vertices p t)) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x, hx, ex⟩ := lift_hull p hs hz
    obtain ⟨y, hy, ey⟩ := lift_hull p ht hz'
    refine hp x y (fun i => ?_) (ex.trans ey.symm)
    by_cases hi : x.val i = 0
    · exact Or.inl hi
    · exact Or.inr (Classical.byContradiction fun hj => hd _ (hx i hi) (hy i hj))
  have compact (l : List ℕ) : IsCompact (convexHull ℝ (vertices p l)) :=
    ((Set.toFinite {i : Fin w.1 | i.val ∈ l}).image p).isCompact_convexHull ℝ
  obtain ⟨f, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (compact s) (convex_convexHull ℝ _) (compact t).isClosed dis
  refine ⟨(fun i => f (Pi.single i 1), a), ?_⟩
  intro i
  simp only [as_dot]
  exact ⟨fun hi => ha _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩),
    fun hi => hab.trans (hb _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩))⟩

/- Strict separation is open in the coefficients. Rational coefficients
therefore suffice, with no bound on their denominators needed. -/
private lemma open_cuts {n : ℕ} (p : Fin n → Space) (s t : List ℕ) :
    IsOpen {h | cuts p s t h} := by
  have e : {h | cuts p s t h} = ⋂ i : Fin n,
      {h : Space × ℝ | i.val ∈ s → val h.1 (p i) < h.2} ∩
      {h : Space × ℝ | i.val ∈ t → h.2 < val h.1 (p i)} := by
    ext h
    simp only [Set.mem_ofPred_eq, cuts, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  apply isOpen_iInter_of_finite
  intro i
  have hc : Continuous (fun h : Space × ℝ => val h.1 (p i)) := by
    unfold val
    fun_prop
  apply IsOpen.inter
  · by_cases hi : i.val ∈ s
    · simpa only [hi, true_implies] using isOpen_lt hc continuous_snd
    · simp [hi]
  · by_cases hi : i.val ∈ t
    · simpa only [hi, true_implies] using isOpen_lt continuous_snd hc
    · simp [hi]

private lemma rational_cut {w : TriangulationCode} {p : Fin w.1 → Space}
    (hp : faithful w p) {s t : List ℕ} (hs : face w s) (ht : face w t) (hd : apart s t) :
    ∃ h : Plane, cuts p s t (readPlane h) := by
  have dense : DenseRange (fun q : Fin 4 → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨⟨q,a⟩, h⟩ := (dense.prodMap Rat.denseRange_cast).exists_mem_open
    (open_cuts p s t) (real_cut hp hs ht hd)
  refine ⟨(fun i => pack (q i), pack a), ?_⟩
  change cuts p s t (fun i => (rat (pack (q i)) : ℝ), (rat (pack a) : ℝ))
  simp only [rat_pack]
  exact h

private lemma complete {w : TriangulationCode} (q : Fin w.1 → Fin 4 → ℚ)
    (hq : faithful w (fun i j => (q i j : ℝ))) : ∃ c, valid (w, c) := by
  classical
  let p := List.ofFn (fun i : Fin w.1 => fun j => pack (q i j))
  have ep : (fun i : Fin w.1 => vec (point p i.val)) = (fun i j => (q i j : ℝ)) := by
    funext i j
    simp [vec, point, p, List.getD_eq_getElem?_getD, i.isLt, rat_pack]
  have planes (s t : List ℕ) : ∃ h : Plane, (face w s ∧ face w t ∧ apart s t) →
      cuts (fun i : Fin w.1 => vec (point p i.val)) s t (readPlane h) := by
    rw [ep]
    by_cases h : face w s ∧ face w t ∧ apart s t
    · obtain ⟨a, ha⟩ := rational_cut hq h.1 h.2.1 h.2.2
      exact ⟨a, fun _ => ha⟩
    · exact ⟨default, fun hs => (h hs).elim⟩
  choose f hf using planes
  let all := (supports w).flatMap fun s => (supports w).map (f s)
  refine ⟨(p, all), ?_⟩
  intro s hs t ht h
  exact ⟨f s t, List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨t, ht, rfl⟩⟩,
    (separates_iff p _ hs ht).mpr (hf s t h)⟩

end RationalSeparation

open RationalSeparation

theorem OMA.solution : OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R2.H3 := by
  classical
  let : Encodable Cert := (inferInstance : Primcodable Cert).toEncodable
  let unpack := fun k => (Encodable.decode (α := Cert) k).getD default
  have hu : Primrec unpack :=
    Primrec.option_getD.comp (Primrec.decode (α := Cert)) (Primrec.const default)
  let test := fun z : TriangulationCode × ℕ => decide (valid (z.1, unpack z.2))
  have ht : Primrec test :=
    (pValid.comp (Primrec.fst.pair (hu.comp Primrec.snd))).decide
  refine ⟨test, ht.to_comp, ?_⟩
  intro w
  constructor
  · rintro ⟨k, hk⟩
    have hc : valid (w, unpack k) := of_decide_eq_true hk
    exact ⟨fun i j => rat (point (unpack k).1 i.val j), sound hc⟩
  · rintro ⟨q, hq⟩
    obtain ⟨c, hc⟩ := complete (w := w) q hq
    refine ⟨Encodable.encode c, ?_⟩
    have roundtrip : unpack (Encodable.encode c) = c := by
      unfold unpack
      rw [Encodable.encodek]
      rfl
    apply decide_eq_true
    change valid (w, unpack (Encodable.encode c))
    rw [roundtrip]
    exact hc
