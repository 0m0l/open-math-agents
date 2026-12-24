import OMAStatements.S_arxiv_2001_06995

-- Reduction arxiv-2001.06995.R3 of Novák's conjecture on cyclic Steiner triple systems and its generalization
-- Credit: @Cameron-Lyons

/-!
# Strong Novák via fractional balance and augmentation

For orders 1 to 31 this file proves the full conclusion unconditionally.
A search certificate records shifts at the leaves. The kernel checks all
possible choices of the base blocks, up to the reflection allowed by the
sign condition, as well as the resulting placements. See search_sound.

For v = 6m + 1 from 37 onwards the unconditional result is fractional_novak.
Use one label per pair of nonzero opposite points and one color per orbit.
A block is allowed if it avoids zero and has three distinct labels. On all
allowed blocks there are strictly positive rational weights giving every
color and every label total one. This holds even after arbitrary deletion
of k colors and 3k labels when 18k + 6 ≤ m, keeping only surviving blocks.

In brief, let q count the blocks of a color, D count incidences per label
and color, and C count pair incidences, with degrees on the diagonal.
Write Δ = 6 - D entrywise. The matrix with entries
  C(i,j) - 4 - ∑ c, Δ(i,c) Δ(j,c) / q(c)
has nonpositive off-diagonal entries and positive row sums. Solve the
linear system with constant right side one. The solution z is positive
by a minimum principle. For a block of color c add its three z values
to the sum of Δ(i,c) z(i) / q(c) over i. These weights work after scaling.

H1 asks for rounding to within m^(3/4) in an abstract colored triple
system. H2 asks for augmentation in this range for cyclic systems. Only
one old block needs to be retained, and any number of others may change.
A maximum cardinality argument then gives the required representatives.

The question is Conjecture 4 in section 4 of Feng, Horsley and Wang,
arXiv 2001.06995. The estimates and exhaustive certificates here were
derived for this reduction. No computational results outside Lean are used.
-/

namespace OMA.R_arxiv_2001_06995_R3

open OMA.S_arxiv_2001_06995 Finset

section

variable {X : Type} {U : Finset X} {H : X → X → ℚ}

/-- A minimum principle over a finite set. -/
theorem min_ineq (hoff : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → H i j ≤ 0)
    (z : X → ℚ) {i : X} (hi : i ∈ U) (hz : ∀ j ∈ U, z i ≤ z j) :
    ∑ j ∈ U, H i j * z j ≤ (∑ j ∈ U, H i j) * z i := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases h : i = j
  · subst j
    exact le_rfl
  exact mul_le_mul_of_nonpos_left (hz j hj) (hoff i hi j hj h)

theorem nonnegative_of_rows (hoff : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → H i j ≤ 0)
    (hpos : ∀ i ∈ U, 0 < ∑ j ∈ U, H i j)
    (z : X → ℚ) (hz : ∀ i ∈ U, 0 ≤ ∑ j ∈ U, H i j * z j) :
    ∀ i ∈ U, 0 ≤ z i := by
  intro i hi
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image U z ⟨i,hi⟩
  have h := (hz k hk).trans (min_ineq hoff z hk hmin)
  exact (nonneg_of_mul_nonneg_right h (hpos k hk)).trans (hmin i hi)

/-- Positive row sums and nonpositive off-diagonal coefficients give a
strictly positive rational solution of the linear system with unit RHS. -/
theorem positive_system (hoff : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → H i j ≤ 0)
    (hpos : ∀ i ∈ U, 0 < ∑ j ∈ U, H i j) :
    ∃ z : X → ℚ, (∀ i ∈ U, 0 < z i) ∧ ∀ i ∈ U, (∑ j ∈ U, H i j * z j) = 1 := by
  classical
  let T : (↥U → ℚ) →ₗ[ℚ] (↥U → ℚ) :=
    { toFun := fun z i => ∑ j : ↥U, H i j * z j
      map_add' := by
        intro a b
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        ext i
        simp [Finset.mul_sum, mul_left_comm] }
  let lift (z : ↥U → ℚ) (i : X) := if hi : i ∈ U then z ⟨i,hi⟩ else 0
  have hl (z : ↥U → ℚ) (i : X) (hi : i ∈ U) :
      (∑ j ∈ U, H i j * lift z j) = T z ⟨i,hi⟩ := by
    rw [← Finset.sum_attach U (fun j => H i j * lift z j)]
    exact Finset.sum_congr rfl fun j _ => by simp [lift, j.property]
  have hinj : Function.Injective T := by
    intro a b hab
    have hp (u v : ↥U → ℚ) (hu : T u = T v) : v ≤ u := by
      have h := nonnegative_of_rows hoff hpos (lift (u - v)) (by
        intro i hi
        rw [hl _ _ hi, map_sub, hu, sub_self]
        exact le_rfl)
      intro i
      simpa [lift, i.property] using h i i.property
    exact le_antisymm (hp b a hab.symm) (hp a b hab)
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) (fun _ => (1 : ℚ))
  have hsol (i : X) (hi : i ∈ U) : (∑ j ∈ U, H i j * lift z j) = 1 := by
    rw [hl _ _ hi, hz]
  refine ⟨lift z,?_,hsol⟩
  intro i hi
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image U (lift z) ⟨i,hi⟩
  have h := min_ineq hoff (lift z) hk hmin
  rw [hsol k hk] at h
  exact (pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h)
    (hpos k hk).le).trans_le (hmin i hi)

end

section

variable {X Y : Type} {U : Finset X} {V : Finset Y}
    {d : X → Y → ℚ} {q : Y → ℚ} {B : X → X → ℚ}

/-- A positive matrix scaling on an abstract triple incidence system. -/
theorem coefficients (hv : 0 < V.card) (hu : U.card = 3 * V.card)
    (hq : ∀ c ∈ V, 0 < q c)
    (hd : ∀ i ∈ U, ∀ c ∈ V, d i c ≤ 6)
    (hs : ∀ i ∈ U, (∑ c ∈ V, (6 - d i c) / q c) < 1 / 3)
    (hcol : ∀ c ∈ V, ∑ i ∈ U, d i c = 3 * q c)
    (hrow : ∀ i ∈ U, ∑ j ∈ U, B i j = 3 * ∑ c ∈ V, d i c)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → B i j ≤ 4) :
    ∃ z : X → ℚ, (∀ i ∈ U, 0 < z i) ∧ ∃ b : ℚ, ∀ i ∈ U,
      (∑ j ∈ U, B i j * z j) +
        ∑ c ∈ V, d i c * ((∑ j ∈ U, (6 - d j c) * z j) / q c) = b := by
  let H (i j : X) := B i j - 4 - ∑ c ∈ V, (6 - d i c) * (6 - d j c) / q c
  have hoff : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → H i j ≤ 0 := by
    intro i hi j hj hij
    refine sub_nonpos.mpr (le_trans (sub_nonpos.mpr (hpair i hi j hj hij)) ?_)
    exact Finset.sum_nonneg fun c hc => div_nonneg
      (mul_nonneg (sub_nonneg.mpr (hd i hi c hc)) (sub_nonneg.mpr (hd j hj c hc))) (hq c hc).le
  have hU : (U.card : ℚ) = 3 * V.card := by exact_mod_cast hu
  have hV : 0 < (V.card : ℚ) := by exact_mod_cast hv
  have hpos : ∀ i ∈ U, 0 < ∑ j ∈ U, H i j := by
    intro i hi
    have hw (c : Y) (hc : c ∈ V) :
        (∑ j ∈ U, (6 - d i c) * (6 - d j c) / q c) =
          18 * (V.card : ℚ) * ((6 - d i c) / q c) - 18 + 3 * d i c := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, hcol c hc, hU]
      have h := (hq c hc).ne'
      field_simp
      ring
    unfold H
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hrow i hi,
      Finset.sum_const, nsmul_eq_mul, hU, Finset.sum_comm (s := U) (t := V),
      Finset.sum_congr rfl hw, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    nlinarith [mul_lt_mul_of_pos_left (hs i hi) hV]
  obtain ⟨z,hz,hHz⟩ := positive_system hoff hpos
  let r (c : Y) := (∑ j ∈ U, (6 - d j c) * z j) / q c
  refine ⟨z,hz,1 + 4 * (∑ j ∈ U, z j) + 6 * (∑ c ∈ V, r c),?_⟩
  intro i hi
  have h := hHz i hi
  have hh (j : X) : H i j * z j = B i j * z j - 4 * z j -
      ∑ c ∈ V, (6 - d i c) * ((6 - d j c) * z j) / q c := by
    unfold H
    rw [sub_mul, sub_mul, Finset.sum_mul]
    simp only [div_mul_eq_mul_div, mul_assoc]
  simp only [hh] at h
  have hr (c : Y) : (∑ j ∈ U, (6 - d i c) * ((6 - d j c) * z j) / q c) =
      6 * r c - d i c * r c := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    unfold r
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_comm (s := U) (t := V)] at h
  simp only [hr, Finset.sum_sub_distrib] at h
  rw [← Finset.mul_sum] at h
  change (∑ j ∈ U, B i j * z j) + ∑ c ∈ V, d i c * r c = _
  linarith

end

section

open scoped Classical
variable {X Y A : Type} [DecidableEq X] [DecidableEq Y] {U : Finset X} {V : Finset Y} {E : Finset A}
    {P : A → Finset X} {K : A → Y}

theorem exchange_sums (T : Finset A) (h : ∀ e ∈ T, P e ⊆ U) (w : A → X → ℚ) :
    (∑ e ∈ T, ∑ i ∈ P e, w e i) = ∑ i ∈ U, ∑ e ∈ T with i ∈ P e, w e i := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s := U) (t := T)]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter]
  congr 1
  exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (h e he)) |>.symm

theorem degree_sum (T : Finset A) (h : ∀ e ∈ T, P e ⊆ U)
    (hp : ∀ e ∈ T, (P e).card = 3) :
    (∑ i ∈ U, ((T.filter fun e => i ∈ P e).card : ℚ)) = 3 * T.card := by
  have f := exchange_sums T h (fun _ _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at f
  rw [← f]
  calc
    _ = ∑ _e ∈ T, (3 : ℚ) := Finset.sum_congr rfl fun e he => by rw [hp e he]; norm_num
    _ = _ := by simp [mul_comm]

theorem total_by_color (hk : ∀ e ∈ E, K e ∈ V) (w : Y → ℚ) :
    (∑ e ∈ E, w (K e)) = ∑ c ∈ V, ((E.filter fun e => K e = c).card : ℚ) * w c := by
  rw [← Finset.sum_fiberwise_of_maps_to hk (fun e => w (K e))]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc
    _ = ∑ _e ∈ E with K _e = c, w c := Finset.sum_congr rfl fun e he => by
      rw [(Finset.mem_filter.mp he).2]
    _ = _ := by simp

/-- Three incidence identities for the fractional construction. -/
theorem degree_identities (hk : ∀ e ∈ E, K e ∈ V) (hm : ∀ e ∈ E, P e ⊆ U)
    (hp : ∀ e ∈ E, (P e).card = 3)
    (D : X → Y → ℚ) (hd : ∀ i c, D i c = (((E.filter fun e => i ∈ P e).filter
      fun e => K e = c).card : ℚ)) :
    (∀ c ∈ V, ∑ i ∈ U, D i c = 3 * ((E.filter fun e => K e = c).card : ℚ)) ∧
    (∀ i, ∑ c ∈ V, D i c = ((E.filter fun e => i ∈ P e).card : ℚ)) ∧
    ∀ i, ∑ j ∈ U, (((E.filter fun e => i ∈ P e).filter
      fun e => j ∈ P e).card : ℚ) = 3 * ∑ c ∈ V, D i c := by
  have a (i : X) : (∑ c ∈ V, D i c) = ((E.filter fun e => i ∈ P e).card : ℚ) := by
    have h := total_by_color (K := K) (E := E.filter fun e => i ∈ P e)
      (V := V) (fun e he => hk e (Finset.mem_filter.mp he).1) (fun _ => 1)
    simp only [hd]
    simpa using h.symm
  refine ⟨?_,a,?_⟩
  · intro c hc
    rw [← degree_sum _ (P := P) (U := U)
      (fun e he => hm e (Finset.mem_filter.mp he).1)
      (fun e he => hp e (Finset.mem_filter.mp he).1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hd, Finset.filter_filter, and_comm]
  · intro i
    rw [a i]
    exact degree_sum _ (fun e he => hm e (Finset.mem_filter.mp he).1)
      (fun e he => hp e (Finset.mem_filter.mp he).1)

end

section

open scoped Classical

variable {X Y A : Type} [DecidableEq X] [DecidableEq Y] {U : Finset X} {V : Finset Y} {E : Finset A}
    {P : A → Finset X} {K : A → Y}

theorem equal_totals (hv : 0 < V.card) (hu : U.card = 3 * V.card)
    (hk : ∀ e ∈ E, K e ∈ V) (hm : ∀ e ∈ E, P e ⊆ U)
    (hp : ∀ e ∈ E, (P e).card = 3)
    (w : A → ℚ) {b a : ℚ}
    (hpt : ∀ i ∈ U, (∑ e ∈ E with i ∈ P e, w e) = b)
    (hco : ∀ c ∈ V, (∑ e ∈ E with K e = c, w e) = a) :
    b = a := by
  have h := exchange_sums E hm (fun e _ => w e)
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul] at h
  have h' : (∑ e ∈ E, w e) = (V.card : ℚ) * a := by
    rw [← Finset.sum_fiberwise_of_maps_to hk w, Finset.sum_congr rfl hco,
      Finset.sum_const, nsmul_eq_mul]
  have hU : (U.card : ℚ) = 3 * V.card := by exact_mod_cast hu
  have hV : 0 < (V.card : ℚ) := by exact_mod_cast hv
  have hf (e : A) (he : e ∈ E) : (∑ _i ∈ P e, w e) = 3 * w e := by
    rw [Finset.sum_const, hp e he, nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl hf, ← Finset.mul_sum, h', hU, ← mul_assoc] at h
  exact mul_left_cancel₀ (by positivity : 3 * (V.card : ℚ) ≠ 0) h.symm

/-- A full-support fractional perfect matching from degree and codegree bounds. -/
theorem fractional (hv : 0 < V.card) (hu : U.card = 3 * V.card)
    (hk : ∀ e ∈ E, K e ∈ V) (hm : ∀ e ∈ E, P e ⊆ U)
    (hp : ∀ e ∈ E, (P e).card = 3)
    (hq : ∀ c ∈ V, 0 < (E.filter fun e => K e = c).card)
    (hd : ∀ i ∈ U, ∀ c ∈ V,
      ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6)
    (hs : ∀ i ∈ U, (∑ c ∈ V,
      (6 - (((E.filter fun e => i ∈ P e).filter fun e => K e = c).card : ℚ)) /
        ((E.filter fun e => K e = c).card : ℚ)) < 1 / 3)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ((E.filter fun e => i ∈ P e).filter fun e => j ∈ P e).card ≤ 4) :
    ∃ w : A → ℚ, (∀ e ∈ E, 0 < w e) ∧
      (∀ c ∈ V, (∑ e ∈ E with K e = c, w e) = 1) ∧
      ∀ i ∈ U, (∑ e ∈ E with i ∈ P e, w e) = 1 := by
  let q (c : Y) : ℚ := (E.filter fun e => K e = c).card
  let D (i : X) (c : Y) : ℚ := ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card
  let C (i j : X) : ℚ := ((E.filter fun e => i ∈ P e).filter fun e => j ∈ P e).card
  have qpos (c : Y) (hc : c ∈ V) : 0 < q c := by unfold q; exact_mod_cast hq c hc
  have db (i : X) (hi : i ∈ U) (c : Y) (hc : c ∈ V) : D i c ≤ 6 := by
    unfold D
    exact_mod_cast hd i hi c hc
  have cb (i : X) (hi : i ∈ U) (j : X) (hj : j ∈ U) (hij : i ≠ j) : C i j ≤ 4 := by
    unfold C
    exact_mod_cast hpair i hi j hj hij
  obtain ⟨hc,_,hr⟩ := degree_identities hk hm hp D (fun _ _ => rfl)
  obtain ⟨z,hz,b,hb⟩ := coefficients hv hu qpos db hs hc (fun i _ => hr i) cb
  let r (c : Y) := (∑ j ∈ U, (6 - D j c) * z j) / q c
  let w (e : A) := (∑ i ∈ P e, z i) + r (K e)
  let a := 6 * ∑ i ∈ U, z i
  have hpos : 0 < a := by
    unfold a
    exact mul_pos (by norm_num) (Finset.sum_pos hz (Finset.card_pos.mp (by omega)))
  have wp (e : A) (he : e ∈ E) : 0 < w e := by
    have ht : (P e).Nonempty := Finset.card_pos.mp (by rw [hp e he]; norm_num)
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos (fun i hi => hz i (hm e he hi)) ht)
      (div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg
        (sub_nonneg.mpr (db i hi _ (hk e he))) (hz i hi).le) (qpos _ (hk e he)).le)
  have hco (c : Y) (hcv : c ∈ V) : (∑ e ∈ E with K e = c, w e) = a := by
    have h := exchange_sums (E.filter fun e => K e = c)
      (fun e he => hm e (Finset.mem_filter.mp he).1) (fun _ i => z i)
    have h1 : (∑ e ∈ E with K e = c, ∑ i ∈ P e, z i) = ∑ i ∈ U, D i c * z i := by
      rw [h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_const, nsmul_eq_mul, D, filter_filter, and_comm]
    have h2 : (∑ e ∈ E with K e = c, r (K e)) = ∑ j ∈ U, (6 - D j c) * z j := by
      trans ∑ _e ∈ E with K _e = c, r c
      · exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (qpos c hcv).ne'
    unfold w a
    rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpt (i : X) (hi : i ∈ U) : (∑ e ∈ E with i ∈ P e, w e) = b := by
    have h := exchange_sums (E.filter fun e => i ∈ P e)
      (fun e he => hm e (Finset.mem_filter.mp he).1) (fun _ j => z j)
    have k := total_by_color (E := E.filter fun e => i ∈ P e) (K := K) (V := V)
      (fun e he => hk e (Finset.mem_filter.mp he).1) r
    unfold w
    rw [Finset.sum_add_distrib, h, k]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact hb i hi
  have hab := equal_totals hv hu hk hm hp w hpt hco
  refine ⟨fun e => w e / a, fun e he => div_pos (wp e he) hpos, ?_, ?_⟩
  · intro c hcv
    rw [← Finset.sum_div, hco c hcv, div_self hpos.ne']
  · intro i hi
    rw [← Finset.sum_div, hpt i hi, hab, div_self hpos.ne']

end

section

open scoped Classical
variable {X Y A : Type} [DecidableEq X] [DecidableEq Y] {U : Finset X} {V : Finset Y} {E : Finset A}
    {P : A → Finset X} {K : A → Y}

omit [DecidableEq X] in
/-- A union bound for discarding placements. -/
theorem loss (F G : Finset A) (D : Finset X) (B : X → Finset A) (k : ℕ)
    (h : ∀ e ∈ F, e ∉ G → ∃ i ∈ D, e ∈ B i)
    (hb : ∀ i ∈ D, (B i).card ≤ k) :
    F.card ≤ G.card + D.card * k := by
  have hf : F ⊆ G ∪ D.biUnion B := by
    intro e he
    by_cases h' : e ∈ G
    · exact mem_union_left _ h'
    exact mem_union_right _ (mem_biUnion.mpr (h e he h'))
  refine (Finset.card_le_card hf).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left ?_ _
  exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum hb).trans (by simp))

theorem deficit_bound (hk : ∀ e ∈ E, K e ∈ V) (hm : ∀ e ∈ E, P e ⊆ U)
    (hp : ∀ e ∈ E, (P e).card = 3)
    (hd : ∀ i ∈ U, ∀ c ∈ V, ((E.filter fun e => i ∈ P e).filter
      fun e => K e = c).card ≤ 6)
    (M : ℕ) (hM : 0 < M) (hq : ∀ c ∈ V, M ≤ (E.filter fun e => K e = c).card)
    (ht : ∀ i ∈ U, 18 * V.card < M + 3 * (E.filter fun e => i ∈ P e).card) :
    ∀ i ∈ U, (∑ c ∈ V,
      (6 - (((E.filter fun e => i ∈ P e).filter fun e => K e = c).card : ℚ)) /
        ((E.filter fun e => K e = c).card : ℚ)) < 1 / 3 := by
  let D (i : X) (c : Y) : ℚ := ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card
  obtain ⟨_,hs,_⟩ := degree_identities hk hm hp D (fun _ _ => rfl)
  have hm' : 0 < (M : ℚ) := by exact_mod_cast hM
  intro i hi
  refine lt_of_le_of_lt (b := ∑ c ∈ V, (6 - D i c) / (M : ℚ)) (Finset.sum_le_sum ?_) ?_
  · intro c hc
    have h : D i c ≤ 6 := by unfold D; exact_mod_cast hd i hi c hc
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) hm' (by exact_mod_cast hq c hc)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs i,
    div_lt_iff₀ hm']
  have h : 18 * (V.card : ℚ) < M + 3 * ((E.filter fun e => i ∈ P e).card : ℚ) := by
    exact_mod_cast ht i hi
  linarith

end

section

open scoped Classical
variable {X Y A : Type} [DecidableEq X] [DecidableEq Y] {U : Finset X} {V : Finset Y} {E : Finset A}
    {P : A → Finset X} {K : A → Y}

theorem restrict_two {T : Finset A} (ht : T ⊆ E)
    (f g : A → Prop) [DecidablePred f] [DecidablePred g] :
    ((T.filter f).filter g).card ≤ ((E.filter f).filter g).card := by
  exact card_le_card fun e he =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨ht (mem_filter.mp (mem_filter.mp he).1).1,
      (mem_filter.mp (mem_filter.mp he).1).2⟩, (mem_filter.mp he).2⟩

/-- Strict rational feasibility survives arbitrary small balanced deletions.
The hypotheses on degree and codegree refer only to the original family. -/
theorem robust (hu : U.card = 3 * V.card)
    (hk : ∀ e ∈ E, K e ∈ V) (hm : ∀ e ∈ E, P e ⊆ U)
    (hp : ∀ e ∈ E, (P e).card = 3)
    (hq : ∀ c ∈ V, 6 * V.card ≤ (E.filter fun e => K e = c).card + 5)
    (hd : ∀ i ∈ U, ∀ c ∈ V,
      ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6)
    (ht : ∀ i ∈ U, 5 * V.card ≤ (E.filter fun e => i ∈ P e).card + 4)
    (hpair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ((E.filter fun e => i ∈ P e).filter fun e => j ∈ P e).card ≤ 4)
    (s : Finset X) (t : Finset Y) (hs : s ⊆ U) (htv : t ⊆ V)
    (hsz : s.card = 3 * t.card) (hsmall : 18 * (V.card - t.card) + 6 ≤ V.card) :
    let T := E.filter fun e => K e ∈ t ∧ P e ⊆ s
    ∃ w : A → ℚ, (∀ e ∈ T, 0 < w e) ∧
      (∀ c ∈ t, (∑ e ∈ T with K e = c, w e) = 1) ∧
      ∀ i ∈ s, (∑ e ∈ T with i ∈ P e, w e) = 1 := by
  intro T
  have hs' := card_le_card hs
  have ht' := card_le_card htv
  have cs := card_sdiff_of_subset hs
  have ct := card_sdiff_of_subset htv
  have htE : T ⊆ E := filter_subset _ _
  have hk' : ∀ e ∈ T, K e ∈ t := fun e he => (mem_filter.mp he).2.1
  have hm' : ∀ e ∈ T, P e ⊆ s := fun e he => (mem_filter.mp he).2.2
  have hp' (e : A) (he : e ∈ T) : (P e).card = 3 := hp e (htE he)
  have hd' (i : X) (hi : i ∈ s) (c : Y) (hc : c ∈ t) :
      ((T.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6 :=
    (restrict_two htE _ _).trans (hd i (hs hi) c (htv hc))
  let M := 6 * V.card - 5 - 18 * (V.card - t.card)
  have hmpos : 0 < M := by unfold M; omega
  have omitted (e : A) (he : e ∈ E) (hc : K e ∈ t) (hx : e ∉ T) :
      ∃ j ∈ U \ s, j ∈ P e := by
    by_contra! hn
    refine hx (mem_filter.mpr ⟨he,hc,?_⟩)
    intro j hj
    by_contra h'
    exact hn j (mem_sdiff.mpr ⟨hm e he hj,h'⟩) hj
  have hq' (c : Y) (hc : c ∈ t) : M ≤ (T.filter fun e => K e = c).card := by
    have h := loss (E.filter fun e => K e = c) (T.filter fun e => K e = c)
      (U \ s) (fun j => (E.filter fun e => j ∈ P e).filter fun e => K e = c) 6 (by
        intro e he hex
        obtain ⟨he,hc'⟩ := mem_filter.mp he
        obtain ⟨j,hj,hje⟩ := omitted e he (hc'.symm ▸ hc)
          (fun h => hex (mem_filter.mpr ⟨h,hc'⟩))
        exact ⟨j,hj,mem_filter.mpr ⟨mem_filter.mpr ⟨he,hje⟩,hc'⟩⟩)
      (fun j hj => hd j (mem_sdiff.mp hj).1 c (htv hc))
    specialize hq c (htv hc)
    unfold M
    omega
  have ht'' (i : X) (hi : i ∈ s) :
      18 * t.card < M + 3 * (T.filter fun e => i ∈ P e).card := by
    let L := E.filter fun e => i ∈ P e
    let F := L.filter fun e => K e ∈ t
    have h1 := loss L F (V \ t) (fun c => L.filter fun e => K e = c) 6 (by
      intro e he hx
      refine ⟨K e,mem_sdiff.mpr ⟨hk e (mem_filter.mp he).1,?_⟩,mem_filter.mpr ⟨he,rfl⟩⟩
      exact fun h => hx (mem_filter.mpr ⟨he,h⟩))
      (fun c hc => hd i (hs hi) c (mem_sdiff.mp hc).1)
    have h2 := loss F (T.filter fun e => i ∈ P e) (U \ s)
      (fun j => L.filter fun e => j ∈ P e) 4 (by
        intro e he hx
        obtain ⟨hel,hk'⟩ := mem_filter.mp he
        obtain ⟨heE,hei⟩ := mem_filter.mp hel
        obtain ⟨j,hj,hje⟩ := omitted e heE hk' (fun h => hx (mem_filter.mpr ⟨h,hei⟩))
        exact ⟨j,hj,mem_filter.mpr ⟨hel,hje⟩⟩)
      (fun j hj => hpair i (hs hi) j (mem_sdiff.mp hj).1
        (fun h => (mem_sdiff.mp hj).2 (h ▸ hi)))
    have h3 : 5 * V.card ≤ L.card + 4 := ht i (hs hi)
    unfold M
    omega
  refine fractional (by omega) hsz hk' hm' hp' (fun c hc => hmpos.trans_le (hq' c hc))
    hd' (deficit_bound hk' hm' hp' hd' M hmpos hq' ht'') ?_
  exact fun i hi j hj hij =>
    (restrict_two htE _ _).trans (hpair i (hs hi) j (hs hj) hij)

end

section

variable {v : ℕ} {B C : Finset (ZMod v)}

theorem cancel_units (hv : v % 6 = 1) :
    (∀ x y : ZMod v, 2 * x = 2 * y → x = y) ∧
    (∀ x y : ZMod v, 3 * x = 3 * y → x = y) := by
  have h : 6 * ((v / 6 : ℕ) : ZMod v) + 1 = 0 := by
    have hv' : 6 * (v / 6) + 1 = v := by omega
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self]
      using congrArg (fun n : ℕ => (n : ZMod v)) hv'
  constructor
  · intro x y hxy
    have h' : (-3 * ((v / 6 : ℕ) : ZMod v)) * 2 = 1 := by linear_combination -h
    calc
      x = (-3 * ((v / 6 : ℕ) : ZMod v)) * (2 * x) := by rw [← mul_assoc, h', one_mul]
      _ = y := by rw [hxy, ← mul_assoc, h', one_mul]
  · intro x y hxy
    have h' : (-2 * ((v / 6 : ℕ) : ZMod v)) * 3 = 1 := by linear_combination -h
    calc
      x = (-2 * ((v / 6 : ℕ) : ZMod v)) * (3 * x) := by rw [← mul_assoc, h', one_mul]
      _ = y := by rw [hxy, ← mul_assoc, h', one_mul]

theorem sign_ne (hv : v % 6 = 1) {x : ZMod v} (hx : x ≠ 0) : -x ≠ x := by
  intro h
  exact hx ((cancel_units hv).1 x 0 (by linear_combination -h))

theorem mem_shift {t x : ZMod v} : x ∈ S_arxiv_2001_06995.translate t B ↔ ∃ y ∈ B, y + t = x := by
  exact Finset.mem_map

theorem mem_add_shift {x : ZMod v} (hx : x ∈ B) (t : ZMod v) : x + t ∈ S_arxiv_2001_06995.translate t B :=
  mem_shift.mpr ⟨x,hx,rfl⟩

theorem shift_eq (t : ZMod v) (x : ZMod v) : x ∈ S_arxiv_2001_06995.translate t B ↔ x - t ∈ B := by
  simp [mem_shift, ← eq_sub_iff_add_eq]

theorem shift_zero (B : Finset (ZMod v)) : S_arxiv_2001_06995.translate 0 B = B := by
  ext x
  rw [shift_eq, sub_zero]

theorem shift_add (s t : ZMod v) (B : Finset (ZMod v)) :
    S_arxiv_2001_06995.translate s (S_arxiv_2001_06995.translate t B) = S_arxiv_2001_06995.translate (t + s) B := by
  ext x
  rw [shift_eq, shift_eq, shift_eq, sub_sub, add_comm s]

theorem shift_sum (t : ZMod v) (hB : B.card = 3) :
    ∑ x ∈ S_arxiv_2001_06995.translate t B, x = (∑ x ∈ B, x) + 3 * t := by
  simp [S_arxiv_2001_06995.translate, Finset.sum_add_distrib, hB, nsmul_eq_mul]

theorem shift_injective (hv : v % 6 = 1) (hB : B.card = 3) :
    Function.Injective (fun t => S_arxiv_2001_06995.translate t B) := by
  intro s t h
  have hst := congrArg (fun T : Finset (ZMod v) => ∑ i ∈ T, i) h
  change (∑ i ∈ S_arxiv_2001_06995.translate s B, i) = ∑ i ∈ S_arxiv_2001_06995.translate t B, i at hst
  rw [shift_sum s hB, shift_sum t hB] at hst
  exact (cancel_units hv).2 _ _ (add_left_cancel hst)

variable [NeZero v]

theorem same_color :
    (univ.image fun t => S_arxiv_2001_06995.translate t B) = (univ.image fun t => S_arxiv_2001_06995.translate t C) ↔
      ∃ t, S_arxiv_2001_06995.translate t B = C := by
  constructor
  · intro h
    have hc : C ∈ univ.image (fun t => S_arxiv_2001_06995.translate t B) := h.symm ▸
      mem_image.mpr ⟨0,mem_univ _,shift_zero C⟩
    obtain ⟨t,_,ht⟩ := mem_image.mp hc
    exact ⟨t,ht⟩
  · rintro ⟨a,rfl⟩
    ext T
    simp only [mem_image, mem_univ, true_and, shift_add]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨b - a,by rw [add_sub_cancel]⟩
    · rintro ⟨b,rfl⟩
      exact ⟨a + b,rfl⟩

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))} {B : Finset (ZMod v)}

/-- Each signed point lies on exactly three blocks per orbit. -/
theorem through_color (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hB : B ∈ 𝓑) (x : ZMod v) :
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    ((𝓑.filter fun T => x ∈ T).filter fun T => K T = K B).card = 3 := by
  intro K
  let F := fun y => S_arxiv_2001_06995.translate (x - y) B
  have hf : Function.Injective F := by
    intro y z hyz
    exact sub_right_injective (shift_injective hv (h.1 B hB) hyz)
  have he : ((𝓑.filter fun T => x ∈ T).filter fun T => K T = K B) = B.image F := by
    ext T
    constructor
    · intro ht
      obtain ⟨ht,hk⟩ := mem_filter.mp ht
      obtain ⟨t,rfl⟩ := same_color.mp hk.symm
      exact mem_image.mpr ⟨x - t,(shift_eq _ _).mp (mem_filter.mp ht).2,by
        unfold F
        rw [sub_sub_cancel]⟩
    · intro ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h.2.2 B hB (x - y),?_⟩,?_⟩
      · unfold F
        rwa [shift_eq, sub_sub_cancel]
      exact (same_color.mpr ⟨x - y,rfl⟩).symm
  rw [he, card_image_of_injective _ hf, h.1 B hB]

theorem fiber_count {A Y : Type} [DecidableEq Y] (F : Finset A) (V : Finset Y) (K : A → Y)
    (k : ℕ) (hk : ∀ e ∈ F, K e ∈ V)
    (hc : ∀ c ∈ V, (F.filter fun e => K e = c).card = k) :
    F.card = V.card * k := by
  have h := Finset.sum_fiberwise_of_maps_to hk (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  exact (Finset.sum_congr rfl hc).trans (by simp)

theorem through_all (h : IsCyclicSteinerTripleSystem 𝓑) (x : ZMod v) :
    2 * (𝓑.filter fun B => x ∈ B).card = v - 1 := by
  let F := 𝓑.filter fun B => x ∈ B
  let U := (univ : Finset (ZMod v)).erase x
  have hc (y : ZMod v) (hy : y ∈ U) :
      (F.filter fun T => y ∈ T).card = 1 := by
    obtain ⟨T,⟨ht,hx,hy'⟩,hu⟩ := h.2.1 x y (mem_erase.mp hy).1.symm
    apply Finset.card_eq_one.mpr
    refine ⟨T,?_⟩
    ext R
    rw [mem_singleton]
    constructor
    · intro hr
      obtain ⟨hr,hy''⟩ := mem_filter.mp hr
      exact hu R ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2,hy''⟩
    rintro rfl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hx⟩,hy'⟩
  have hf (T : Finset (ZMod v)) (ht : T ∈ F) : (U.filter fun y => y ∈ T).card = 2 := by
    have h' : (U.filter fun y => y ∈ T) = T.erase x := by
      ext y
      simp [U]
    rw [h',card_erase_of_mem (mem_filter.mp ht).2,h.1 _ (mem_filter.mp ht).1]
  calc
    _ = ∑ _T ∈ F, (2 : ℕ) := by simp [F,mul_comm]
    _ = ∑ T ∈ F, ∑ y ∈ U, if y ∈ T then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun T ht => ?_
      rw [← Finset.sum_filter]
      simpa using (hf T ht).symm
    _ = ∑ _y ∈ U, (1 : ℕ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_filter]
      simpa using hc y hy
    _ = v - 1 := by simp [U, ZMod.card]

theorem colors_card (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑) :
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    6 * (𝓑.image K).card + 1 = v := by
  intro K
  have hc := fiber_count (𝓑.filter fun T => 0 ∈ T) (𝓑.image K) K 3
    (fun e he => mem_image_of_mem _ (mem_filter.mp he).1) (by
      intro c hc
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hc
      exact through_color hv h hB 0)
  have ht := through_all h 0
  rw [hc] at ht
  omega

end

section

variable {v : ℕ} {B : Finset (ZMod v)} {x y : ZMod v}

theorem sign_class : ({x,-x} : Finset (ZMod v)) = {y,-y} ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have h' : x ∈ ({y,-y} : Finset (ZMod v)) := h ▸ mem_insert_self x _
    simpa using h'
  rintro (rfl|rfl)
  · rfl
  ext a
  simp [or_comm]

theorem sign_hit :
    ({x,-x} : Finset (ZMod v)) ∈ B.image (fun z => ({z,-z} : Finset (ZMod v))) ↔
      x ∈ B ∨ -x ∈ B := by
  simp only [mem_image, sign_class]
  constructor
  · rintro ⟨z,hz,rfl|rfl⟩
    · exact .inl hz
    exact .inr hz
  rintro (hx|hx)
  · exact ⟨x,hx,.inl rfl⟩
  exact ⟨-x,hx,.inr rfl⟩

theorem valid_card (hB : B.card = 3) (h : ∀ x ∈ B, -x ∉ B) :
    (B.image fun z => ({z,-z} : Finset (ZMod v))).card = 3 := by
  refine (card_image_iff.mpr ?_).trans hB
  intro x hx y hy he
  exact (sign_class.mp he).resolve_right fun h' => h y hy (h' ▸ hx)

variable [NeZero v]

theorem labels_card (hv : v % 6 = 1) :
    let U := ((univ : Finset (ZMod v)).erase 0).image fun z => ({z,-z} : Finset (ZMod v))
    2 * U.card + 1 = v := by
  intro U
  let F := (univ : Finset (ZMod v)).erase 0
  let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
  have h := fiber_count F U L 2 (fun e he => mem_image_of_mem _ he) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    have hx' := (mem_erase.mp hx).1
    have he : (F.filter fun y => L y = L x) = {x,-x} := by
      ext y
      simp only [F,L,mem_filter,mem_erase,mem_univ,and_true,sign_class,mem_insert,mem_singleton]
      exact ⟨fun h => h.2,fun h => ⟨by rcases h with rfl | rfl <;> simp [hx'],h⟩⟩
    rw [he,card_pair (sign_ne hv hx').symm])
  have hf : F.card = v - 1 := by simp [F,ZMod.card]
  omega

end

section

variable {v : ℕ} {𝓑 : Finset (Finset (ZMod v))} {B C : Finset (ZMod v)} {x y : ZMod v}

theorem share_two (h : IsCyclicSteinerTripleSystem 𝓑) (hB : B ∈ 𝓑) (hC : C ∈ 𝓑)
    (hxy : x ≠ y) (h1 : x ∈ B) (h2 : y ∈ B) (h3 : x ∈ C) (h4 : y ∈ C) : B = C :=
  (h.2.1 x y hxy).unique ⟨hB,h1,h2⟩ ⟨hC,h3,h4⟩

theorem third_point (hB : B.card = 3) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
    let z := (∑ i ∈ B, i) - x - y
    z ∈ B ∧ ∀ i ∈ B, i = x ∨ i = y ∨ i = z := by
  have hy' : y ∈ B.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
  obtain ⟨z,hz⟩ := card_eq_one.mp (show ((B.erase x).erase y).card = 1 by
    rw [card_erase_of_mem hy',card_erase_of_mem hx,hB])
  have hsum : (∑ i ∈ B, i) = x + (y + z) := by
    rw [← add_sum_erase B _ hx, ← add_sum_erase _ _ hy', hz, sum_singleton]
  dsimp only
  rw [hsum, add_sub_cancel_left, add_sub_cancel_left]
  constructor
  · have hx' : z ∈ (B.erase x).erase y := by rw [hz]; simp
    exact mem_of_mem_erase (mem_of_mem_erase hx')
  intro i hi
  by_cases hix : i = x
  · exact .inl hix
  by_cases hiy : i = y
  · exact .inr (.inl hiy)
  have hi' : i ∈ (B.erase x).erase y := mem_erase.mpr ⟨hiy,mem_erase.mpr ⟨hix,hi⟩⟩
  rw [hz, mem_singleton] at hi'
  exact .inr (.inr hi')

theorem opposite_sum (hv : v % 6 = 1) (hB : B.card = 3) (h0 : (0 : ZMod v) ∉ B)
    (hb : ¬ ∀ y ∈ B, -y ∉ B) :
    (∑ z ∈ B, z) ∈ B ∧ ∀ i ∈ B, -i ∉ B → (∑ z ∈ B, z) = i := by
  push Not at hb
  obtain ⟨t,ht,ht'⟩ := hb
  have t0 : t ≠ 0 := fun h => h0 (h ▸ ht)
  obtain ⟨a,b⟩ := third_point hB ht ht' (sign_ne hv t0).symm
  simp only [sub_neg_eq_add,sub_add_cancel] at a b
  refine ⟨a,?_⟩
  intro i hi hn
  rcases b i hi with rfl | rfl | he
  · exact False.elim (hn ht')
  · exact False.elim (hn (by simpa using ht))
  exact he.symm

/-- A nonzero sign class can be the outsider of an antipodal pair in
at most one block of the given color. -/
theorem no_opposite_outsiders (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hB : B ∈ 𝓑) (hx : x ∈ B) (hx0 : x ≠ 0) (hs : (∑ i ∈ B, i) = x)
    (t : ZMod v) (hy : -x ∈ S_arxiv_2001_06995.translate t B) (ht : (∑ i ∈ S_arxiv_2001_06995.translate t B, i) = -x) :
    False := by
  rw [shift_sum t (h.1 _ hB), hs] at ht
  rw [shift_eq] at hy
  have ht0 : t ≠ 0 := by
    intro he
    rw [he,mul_zero,add_zero] at ht
    exact sign_ne hv hx0 ht.symm
  have hdiff : x ≠ -x - t := by
    intro he
    have ht' : 2 * t = 2 * 0 := by linear_combination ht - he
    exact ht0 ((cancel_units hv).1 _ _ ht')
  have hb := (third_point (h.1 _ hB) hx hy hdiff).1
  rw [hs] at hb
  have he : x + t + t = -x - t := by linear_combination ht
  have ha : x + t ∈ B := by
    rwa [show x - x - (-x - t) = x + t by abel] at hb
  have heq := share_two h hB (h.2.2 B hB t)
    (show x + t ≠ x + t + t from fun e => ht0 (add_left_cancel
      (show x + t + t = x + t + 0 by rw [add_zero,e.symm])))
    ha (he.symm ▸ hy) (mem_add_shift hx t) (mem_add_shift ha t)
  exact ht0 (shift_injective hv (h.1 B hB) (heq.symm.trans (shift_zero B).symm))

end

section

theorem union_bound {A : Type} {T : Finset A} (F G : Finset A)
    (h : ∀ e ∈ T, e ∈ F ∨ e ∈ G) :
    T.card ≤ F.card + G.card := by
  classical
  exact (card_le_card (show T ⊆ F ∪ G from fun e he => mem_union.mpr (h e he))).trans
    (card_union_le _ _)

variable {v : ℕ} {𝓑 : Finset (Finset (ZMod v))} {B : Finset (ZMod v)} {x y : ZMod v}

theorem pair_bound (h : IsCyclicSteinerTripleSystem 𝓑) (hxy : x ≠ y) :
    (𝓑.filter fun B => x ∈ B ∧ y ∈ B).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro B hb C hc
  obtain ⟨hb,hx,hy⟩ := mem_filter.mp hb
  obtain ⟨hc,hx',hy'⟩ := mem_filter.mp hc
  exact share_two h hb hc hxy hx hy hx' hy'

theorem signed_pair_bound (h : IsCyclicSteinerTripleSystem 𝓑) (hxy : x ≠ y) (hxy' : -x ≠ y) :
    (𝓑.filter fun B => (x ∈ B ∨ -x ∈ B) ∧ y ∈ B).card ≤ 2 := by
  refine (union_bound (𝓑.filter fun B => x ∈ B ∧ y ∈ B)
    (𝓑.filter fun B => -x ∈ B ∧ y ∈ B) ?_).trans
      (Nat.add_le_add (pair_bound h hxy) (pair_bound h hxy'))
  intro B hb
  obtain ⟨hb,hx,hy⟩ := mem_filter.mp hb
  exact hx.imp (fun a => mem_filter.mpr ⟨hb,a,hy⟩) (fun a => mem_filter.mpr ⟨hb,a,hy⟩)

theorem sign_codegree (h : IsCyclicSteinerTripleSystem 𝓑)
    (hxy : ({x,-x} : Finset (ZMod v)) ≠ {y,-y})
    {E : Finset (Finset (ZMod v))} (he : E ⊆ 𝓑) :
    let P := fun B : Finset (ZMod v) => B.image fun z => ({z,-z} : Finset (ZMod v))
    ((E.filter fun B => ({x,-x} : Finset (ZMod v)) ∈ P B).filter
      fun B => ({y,-y} : Finset (ZMod v)) ∈ P B).card ≤ 4 := by
  intro P
  have ha : x ≠ y := fun e => hxy (sign_class.mpr (.inl e))
  have hb : x ≠ -y := fun e => hxy (sign_class.mpr (.inr e))
  have hc : -x ≠ y := fun e => hb (by rw [← e,neg_neg])
  have hd : -x ≠ -y := fun e => ha (neg_injective e)
  refine (union_bound (𝓑.filter fun B => (x ∈ B ∨ -x ∈ B) ∧ y ∈ B)
    (𝓑.filter fun B => (x ∈ B ∨ -x ∈ B) ∧ -y ∈ B) ?_).trans
      (Nat.add_le_add (signed_pair_bound h ha hc) (signed_pair_bound h hb hd))
  intro B hB
  obtain ⟨hB,hy⟩ := mem_filter.mp hB
  obtain ⟨hB,hx⟩ := mem_filter.mp hB
  exact (sign_hit.mp hy).imp
    (fun a => mem_filter.mpr ⟨he hB,sign_hit.mp hx,a⟩)
    (fun a => mem_filter.mpr ⟨he hB,sign_hit.mp hx,a⟩)

variable [NeZero v]

theorem sign_degree_upper (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hB : B ∈ 𝓑) (x : ZMod v) {E : Finset (Finset (ZMod v))} (he : E ⊆ 𝓑) :
    let P := fun B : Finset (ZMod v) => B.image fun z => ({z,-z} : Finset (ZMod v))
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    ((E.filter fun T => ({x,-x} : Finset (ZMod v)) ∈ P T).filter
      fun T => K T = K B).card ≤ 6 := by
  intro P K
  have hc (x : ZMod v) : ((𝓑.filter fun T => x ∈ T).filter fun T => K T = K B).card ≤ 3 :=
    (through_color hv h hB x).le
  refine (union_bound ((𝓑.filter fun T => x ∈ T).filter fun T => K T = K B)
    ((𝓑.filter fun T => -x ∈ T).filter fun T => K T = K B) ?_).trans
      (Nat.add_le_add (hc x) (hc (-x)))
  intro T ht
  obtain ⟨ht,hk⟩ := mem_filter.mp ht
  obtain ⟨ht,hx⟩ := mem_filter.mp ht
  exact (sign_hit.mp hx).imp
    (fun hx => mem_filter.mpr ⟨mem_filter.mpr ⟨he ht,hx⟩,hk⟩)
    (fun hx => mem_filter.mpr ⟨mem_filter.mpr ⟨he ht,hx⟩,hk⟩)

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))} {B : Finset (ZMod v)}

/-- In one orbit, at most six shifts are forbidden. A shift t carrying
an antipodal pair and avoiding zero forces sum B + 2t to lie in B. -/
theorem color_supply (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hB : B ∈ 𝓑) :
    let E := 𝓑.filter fun T => (0 : ZMod v) ∉ T ∧ ∀ x ∈ T, -x ∉ T
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    v ≤ (E.filter fun T => K T = K B).card + 6 := by
  intro E K
  let S := E.filter fun T => K T = K B
  let D := (𝓑.filter fun T => 0 ∈ T).filter fun T => K T = K B
  let f (t : ZMod v) := (∑ i ∈ B, i) + 2 * t
  let A := univ.filter fun t => f t ∈ B
  let R := A.image fun t => S_arxiv_2001_06995.translate t B
  have hc : (K B).card = v := by
    unfold K
    rw [card_image_of_injective _ (shift_injective hv (h.1 _ hB)),card_univ,ZMod.card]
  have hd : D.card = 3 := through_color hv h hB 0
  have hr : R.card ≤ 3 := by
    have hf : Function.Injective f := fun i j hij =>
      (cancel_units hv).1 _ _ (add_left_cancel hij)
    have hif : A.image f ⊆ B := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp ht).2
    have ha := card_le_card hif
    rw [card_image_of_injective _ hf,h.1 _ hB] at ha
    exact card_image_le.trans ha
  have hs : (K B).card ≤ S.card + (D ∪ R).card := by
    apply union_bound
    intro T ht
    obtain ⟨t,_,rfl⟩ := mem_image.mp ht
    have ht := h.2.2 _ hB t
    have hk : K (S_arxiv_2001_06995.translate t B) = K B := (same_color.mpr ⟨t,rfl⟩).symm
    by_cases h0 : (0 : ZMod v) ∈ S_arxiv_2001_06995.translate t B
    · exact .inr (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,h0⟩,hk⟩))
    by_cases hy : ∀ y ∈ S_arxiv_2001_06995.translate t B, -y ∉ S_arxiv_2001_06995.translate t B
    · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,h0,hy⟩,hk⟩)
    have hh := (opposite_sum hv (h.1 _ ht) h0 hy).1
    rw [shift_sum t (h.1 _ hB), shift_eq] at hh
    have hf : f t ∈ B := by
      rwa [show (∑ i ∈ B, i) + 3 * t - t = f t by unfold f; ring] at hh
    exact .inr (mem_union_right _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩))
  have hl := card_union_le D R
  change v ≤ S.card + 6
  omega

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))} {x : ZMod v}

/-- Count the possible lost placements with a specified unsigned outsider. -/
theorem outsider_bound (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hx : x ≠ 0) :
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    let s := fun B : Finset (ZMod v) => ∑ i ∈ B, i
    (𝓑.filter fun B => s B ∈ B ∧ (s B = x ∨ s B = -x)).card ≤ (𝓑.image K).card := by
  intro K s
  let F := 𝓑.filter fun B => s B ∈ B ∧ (s B = x ∨ s B = -x)
  have hinj : Set.InjOn K F := by
    intro B hb C hc he
    obtain ⟨hb,hb',hb''⟩ := mem_filter.mp hb
    obtain ⟨hc,hc',hc''⟩ := mem_filter.mp hc
    have hs : s C = s B ∨ s C = -s B := by
      rcases hb'' with h' | h' <;> rcases hc'' with h'' | h'' <;> simp [h',h'']
    have hne : s B ≠ 0 := by rcases hb'' with h' | h' <;> simp [h',hx]
    obtain ⟨t,rfl⟩ := same_color.mp he
    rcases hs with h' | h'
    · unfold s at h'
      rw [shift_sum t (h.1 _ hb)] at h'
      have ht := (cancel_units hv).2 t 0 (by linear_combination h')
      rw [ht,shift_zero]
    rw [h'] at hc'
    exact False.elim (no_opposite_outsiders hv h hb hb' hne rfl t hc' h')
  have hi : F.image K ⊆ 𝓑.image K := image_subset_image (filter_subset _ _)
  exact (card_image_iff.mpr hinj).symm.le.trans (card_le_card hi)

/-- The total deficit is at most four plus the number of colors. -/
theorem sign_degree_lower (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hx : x ≠ 0) :
    let E := 𝓑.filter fun T => (0 : ZMod v) ∉ T ∧ ∀ y ∈ T, -y ∉ T
    let P := fun B : Finset (ZMod v) => B.image fun z => ({z,-z} : Finset (ZMod v))
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    5 * (𝓑.image K).card ≤ (E.filter fun B => ({x,-x} : Finset (ZMod v)) ∈ P B).card + 4 := by
  intro E P K
  let A := 𝓑.filter fun B => x ∈ B
  let D := 𝓑.filter fun B => -x ∈ B
  let I := 𝓑.filter fun B => x ∈ B ∧ -x ∈ B
  let Z := 𝓑.filter fun B => (x ∈ B ∨ -x ∈ B) ∧ 0 ∈ B
  let s := fun B : Finset (ZMod v) => ∑ i ∈ B, i
  let O := 𝓑.filter fun B => s B ∈ B ∧ (s B = x ∨ s B = -x)
  let W := E.filter fun B => ({x,-x} : Finset (ZMod v)) ∈ P B
  have ha : 2 * A.card = v - 1 := through_all h x
  have hd : 2 * D.card = v - 1 := through_all h (-x)
  have hi : I.card ≤ 1 := pair_bound h (sign_ne hv hx).symm
  have hz : Z.card ≤ 2 := signed_pair_bound h hx (neg_ne_zero.mpr hx)
  have ho : O.card ≤ (𝓑.image K).card := outsider_bound hv h hx
  have hv' : 6 * (𝓑.image K).card + 1 = v := colors_card hv h
  have hei : A ∩ D = I := by
    ext B
    simp [A,D,I,and_assoc,and_left_comm,and_comm]
  have haa := card_union_add_card_inter A D
  rw [hei] at haa
  have h1 : (A ∪ D).card ≤ W.card + (Z ∪ I ∪ O).card := by
    apply union_bound
    intro B hb
    have h0 : B ∈ 𝓑 ∧ (x ∈ B ∨ -x ∈ B) := by
      rcases mem_union.mp hb with h' | h'
      · exact ⟨(mem_filter.mp h').1,.inl (mem_filter.mp h').2⟩
      exact ⟨(mem_filter.mp h').1,.inr (mem_filter.mp h').2⟩
    obtain ⟨hB,hy⟩ := h0
    by_cases hzero : (0 : ZMod v) ∈ B
    · exact .inr (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hB,hy,hzero⟩)))
    by_cases hall : ∀ y ∈ B, -y ∉ B
    · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hB,hzero,hall⟩,sign_hit.mpr hy⟩)
    by_cases hboth : x ∈ B ∧ -x ∈ B
    · exact .inr (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hB,hboth⟩)))
    obtain ⟨a,b⟩ := opposite_sum hv (h.1 _ hB) hzero hall
    refine .inr (mem_union_right _ (mem_filter.mpr ⟨hB,a,?_⟩))
    rcases hy with h' | h'
    · exact .inl (b _ h' (fun hg => hboth ⟨h',hg⟩))
    exact .inr (b _ h' (by rw [neg_neg]; exact fun hg => hboth ⟨hg,h'⟩))
  have h2 := card_union_le (Z ∪ I) O
  have h3 := card_union_le Z I
  change 5 * (𝓑.image K).card ≤ W.card + 4
  omega

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))}

/-- Counts in the projected family of all allowed blocks. -/
theorem placement_bounds (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑) :
    let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
    let P := fun B : Finset (ZMod v) => B.image L
    let K := fun B : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t B
    let U := ((univ : Finset (ZMod v)).erase 0).image L
    let V := 𝓑.image K
    let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
    U.card = 3 * V.card ∧
    (∀ e ∈ E, K e ∈ V) ∧ (∀ e ∈ E, P e ⊆ U) ∧ (∀ e ∈ E, (P e).card = 3) ∧
    (∀ c ∈ V, 6 * V.card ≤ (E.filter fun e => K e = c).card + 5) ∧
    (∀ i ∈ U, ∀ c ∈ V, ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6) ∧
    (∀ i ∈ U, 5 * V.card ≤ (E.filter fun e => i ∈ P e).card + 4) ∧
    (∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ((E.filter fun e => i ∈ P e).filter fun e => j ∈ P e).card ≤ 4) := by
  intro L P K U V E
  have hu : 2 * U.card + 1 = v := labels_card hv
  have hc : 6 * V.card + 1 = v := colors_card hv h
  have he : E ⊆ 𝓑 := filter_subset _ _
  have hk (B : Finset (ZMod v)) (hb : B ∈ E) : K B ∈ V := mem_image_of_mem _ (he hb)
  have hp (B : Finset (ZMod v)) (hb : B ∈ E) : (P B).card = 3 :=
    valid_card (h.1 _ (he hb)) (mem_filter.mp hb).2.2
  have hm (B : Finset (ZMod v)) (hb : B ∈ E) : P B ⊆ U := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (mem_erase.mpr
      ⟨fun heq => (mem_filter.mp hb).2.1 (heq ▸ hx),mem_univ _⟩)
  refine ⟨by omega,hk,hm,hp,?_,?_,?_,?_⟩
  · intro c hcv
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hcv
    have ha : v ≤ (E.filter fun T => K T = K B).card + 6 := color_supply hv h hb
    omega
  · intro i hi c hcv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hcv
    exact sign_degree_upper hv h hb x he
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact sign_degree_lower hv h (mem_erase.mp hx).1
  · intro i hi j hj hij
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact sign_codegree h hij he

/-- The fractional version of the symmetric generator problem, even with
prescribed deletions of colors and labels. -/
theorem fractional_novak (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑) :
    let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
    let P := fun B : Finset (ZMod v) => B.image L
    let K := fun B : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t B
    let U := ((univ : Finset (ZMod v)).erase 0).image L
    let V := 𝓑.image K
    let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
    ∀ s ⊆ U, ∀ t ⊆ V, s.card = 3 * t.card → 18 * (V.card - t.card) + 6 ≤ V.card →
      let T := E.filter fun B => K B ∈ t ∧ P B ⊆ s
      ∃ w : Finset (ZMod v) → ℚ, (∀ B ∈ T, 0 < w B) ∧
        (∀ c ∈ t, (∑ B ∈ T with K B = c, w B) = 1) ∧
        ∀ i ∈ s, (∑ B ∈ T with i ∈ P B, w B) = 1 := by
  intro L P K U V E s hs t ht hsz hsmall
  obtain ⟨hu,hk,hm,hp,hq,hd,ht',hpair⟩ := placement_bounds hv h
  exact robust hu hk hm hp hq hd ht' hpair s t hs ht hsz hsmall

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))} {B C : Finset (ZMod v)}
    {a b d : ZMod v}

omit [NeZero v] in
theorem difference_pair (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hb : B ∈ 𝓑) {w x y z : ZMod v} (hw : w ∈ B) (hx : x ∈ B)
    (hy : y ∈ B) (hz : z ∈ B) (hne : w ≠ x) (he : w - x = y - z) :
    w = y ∧ x = z := by
  have ha : w ∈ S_arxiv_2001_06995.translate (x - z) B := by
    rw [shift_eq, show w - (x - z) = y by linear_combination he]
    exact hy
  have hb' : x ∈ S_arxiv_2001_06995.translate (x - z) B := by rwa [shift_eq, sub_sub_cancel]
  have hc := share_two h (h.2.2 _ hb _) hb hne ha hb' hw hx
  have h0 := shift_injective hv (h.1 _ hb) (hc.trans (shift_zero B).symm)
  have hh := sub_eq_zero.mp h0
  rw [hh] at he
  exact ⟨sub_left_inj.mp he,hh⟩

omit [NeZero v] in
theorem six_differences (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hb : ({0,a,b} : Finset (ZMod v)) ∈ 𝓑)
    (ha : a ≠ 0) (hb' : b ≠ 0) (hab : a ≠ b) :
    [a,-a,b,-b,a-b,-(a-b)].Nodup := by
  let L : List (ZMod v × ZMod v) := [(a,0),(0,a),(b,0),(0,b),(a,b),(b,a)]
  have hl : L.Nodup := by simp [L,ha,hb',hab,ha.symm,hb'.symm,hab.symm]
  have hm (p : ZMod v × ZMod v) (hp : p ∈ L) :
      p.1 ∈ ({0,a,b} : Finset (ZMod v)) ∧ p.2 ∈ ({0,a,b} : Finset (ZMod v)) ∧ p.1 ≠ p.2 := by
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ha,hb',hab,ha.symm,hb'.symm,hab.symm]
  have hd : (L.map fun p => p.1 - p.2).Nodup := by
    refine hl.map_on ?_
    intro p hp q hq e
    obtain ⟨hp',hp'',hne⟩ := hm p hp
    obtain ⟨hq',hq'',_⟩ := hm q hq
    exact Prod.ext_iff.mpr (difference_pair hv h hb hp' hp'' hq' hq'' hne e)
  simpa [L,neg_sub] using hd

theorem color_by_diff (h : IsCyclicSteinerTripleSystem 𝓑)
    (hb : B ∈ 𝓑) (hc : C ∈ 𝓑) (hc0 : 0 ∈ C) (hcd : d ∈ C) (hd : d ≠ 0) :
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    K C = K B ↔ ∃ x ∈ B, ∃ y ∈ B, d = x - y := by
  intro K
  constructor
  · intro he
    obtain ⟨t,rfl⟩ := same_color.mp he.symm
    exact ⟨d-t,(shift_eq _ _).mp hcd,0-t,(shift_eq _ _).mp hc0,by abel⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  have hy' : (0 : ZMod v) ∈ S_arxiv_2001_06995.translate (-y) B := by rwa [shift_eq,zero_sub,neg_neg]
  have hx' : x-y ∈ S_arxiv_2001_06995.translate (-y) B := by rwa [shift_eq, sub_neg_eq_add,sub_add_cancel]
  have he := share_two h (h.2.2 _ hb _) hc hd hx' hy' hcd hc0
  exact (same_color.mpr ⟨-y,he⟩).symm

omit [NeZero v] in
theorem list_by_diff (hd : d ≠ 0) :
    (∃ x ∈ ({0,a,b} : Finset (ZMod v)), ∃ y ∈ ({0,a,b} : Finset (ZMod v)), d = x - y) ↔
      d ∈ [a,-a,b,-b,a-b,-(a-b)] := by
  simp [neg_sub, hd]
  tauto

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))}
    {B : Finset (ZMod v)} {a : ZMod v}

omit [NeZero v] in
theorem row_shift (t a b : ZMod v) :
    S_arxiv_2001_06995.translate t {0,a,b} = {t,a+t,b+t} := by
  ext i
  simp [shift_eq,sub_eq_iff_eq_add]

/-- Pivot on any unused signed difference a. Interchanging endpoints
and reflecting allows us always to keep the smaller choice of the third point. -/
theorem row_choice (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hB : B ∈ 𝓑) (h0 : 0 ∈ B) (haB : a ∈ B) (ha : a ≠ 0) :
    let K := fun T : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t T
    ∃ b : ZMod v, b ≠ 0 ∧ a-b ≠ 0 ∧ b.val ≤ (a-b).val ∧
      [a,-a,b,-b,a-b,-(a-b)].Nodup ∧
      (∀ d : ZMod v, d ≠ 0 → ∀ C ∈ 𝓑, 0 ∈ C → d ∈ C →
        (K C = K B ↔ d ∈ [a,-a,b,-b,a-b,-(a-b)])) ∧
      ∀ t : ZMod v, ∃ R ∈ 𝓑, K R = K B ∧
        (R = {t,a+t,b+t} ∨ R = {-t,-(a+t),-(b+t)}) := by
  intro K
  have ha' : a ∈ B.erase 0 := mem_erase.mpr ⟨ha,haB⟩
  obtain ⟨y,hy⟩ := card_eq_one.mp (show ((B.erase 0).erase a).card = 1 by
    rw [card_erase_of_mem ha',card_erase_of_mem h0,h.1 _ hB])
  have hy' : y ∈ (B.erase 0).erase a := by rw [hy]; simp
  have hya := (mem_erase.mp hy').1
  have hy0 := (mem_erase.mp (mem_erase.mp hy').2).1
  have he : B = {0,a,y} := by
    rw [← hy, insert_erase ha',insert_erase h0]
  subst B
  have hd := six_differences hv h hB ha hy0 hya.symm
  have hc (d : ZMod v) (hd' : d ≠ 0) (C : Finset (ZMod v)) (hC : C ∈ 𝓑)
      (hC0 : 0 ∈ C) (hCd : d ∈ C) :
      K C = K {0,a,y} ↔ d ∈ [a,-a,y,-y,a-y,-(a-y)] :=
    (color_by_diff h hB hC hC0 hCd hd').trans (list_by_diff hd')
  by_cases hle : y.val ≤ (a-y).val
  · refine ⟨y,hy0,sub_ne_zero.mpr hya.symm,hle,hd,hc,?_⟩
    intro t
    exact ⟨_,h.2.2 _ hB t,(same_color.mpr ⟨t,rfl⟩).symm,.inl (row_shift _ _ _)⟩
  refine ⟨a-y,sub_ne_zero.mpr hya.symm,by rwa [sub_sub_cancel],
    by rw [sub_sub_cancel]; omega,?_,?_,?_⟩
  · rw [sub_sub_cancel]
    have perm : [a,-a,a-y,-(a-y),y,-y].Perm [a,-a,y,-y,a-y,-(a-y)] :=
      List.Perm.cons _ (List.Perm.cons _ (List.perm_append_comm (l₁ := [a-y,-(a-y)]) (l₂ := [y,-y])))
    exact perm.nodup_iff.mpr hd
  · intro d hd' C hC hC0 hCd
    rw [hc d hd' C hC hC0 hCd,sub_sub_cancel]
    simp only [List.mem_cons]
    tauto
  intro t
  refine ⟨_,h.2.2 _ hB (-(a+t)),(same_color.mpr ⟨_,rfl⟩).symm,.inr ?_⟩
  rw [row_shift,show a + -(a+t) = -t by abel,
    show y + -(a+t) = -(a-y+t) by abel]
  ext i
  simp only [mem_insert, mem_singleton]
  tauto

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))}

theorem add_row {B : Finset (ZMod v)} (hB : B ∈ 𝓑)
    (L W : List (ZMod v))
    (hb : (∀ x ∈ B, x ∈ L) ∨ (∀ x ∈ B, -x ∈ L))
    (hw : (0 :: ((L ++ L.map Neg.neg) ++ W)).Nodup) :
    let K := fun T : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t T
    let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
    let Pack := fun (C : Finset (Finset (Finset (ZMod v)))) (W : List (ZMod v)) =>
      ∃ R ⊆ E, R.image K = C ∧ Set.InjOn K R ∧
        (∀ B ∈ R, ∀ T ∈ R, B ≠ T → ∀ x ∈ B, x ∉ T ∧ -x ∉ T) ∧
        (∀ B ∈ R, ∀ x ∈ B, x ∈ W ∧ -x ∈ W)
    ∀ C, K B ∉ C → Pack C W → Pack (insert (K B) C) ((L ++ L.map Neg.neg) ++ W) := by
  intro K E Pack C hc hp
  obtain ⟨R,hr,he,hi,hd,hl⟩ := hp
  let V := L ++ L.map Neg.neg
  obtain ⟨hz,hn⟩ := List.nodup_cons.mp hw
  obtain ⟨hn,_,hvw⟩ := List.nodup_append.mp hn
  have hs := (List.nodup_append.mp hn).2.2
  have hm (x : ZMod v) (hx : x ∈ B) : x ∈ V ∧ -x ∈ V := by
    rcases hb with h | h
    · exact ⟨List.mem_append_left _ (h x hx),List.mem_append_right _
        (List.mem_map.mpr ⟨x,h x hx,rfl⟩)⟩
    exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨-x,h x hx,neg_neg x⟩),
      List.mem_append_left _ (h x hx)⟩
  have hbe : B ∈ E := by
    refine mem_filter.mpr ⟨hB,fun h => hz (List.mem_append_left _ (hm _ h).1),?_⟩
    intro x hx hnx
    rcases hb with h | h
    · exact hs _ (h _ hnx) _ (List.mem_map.mpr ⟨x,h x hx,rfl⟩) rfl
    exact hs _ (h _ hnx) _ (List.mem_map.mpr ⟨-x,h x hx,rfl⟩) rfl
  have hneq (T : Finset (ZMod v)) (ht : T ∈ R) : K T ≠ K B := fun e =>
    hc (he ▸ mem_image.mpr ⟨T,ht,e⟩)
  refine ⟨insert B R,insert_subset_iff.mpr ⟨hbe,hr⟩,by rw [image_insert,he],?_,?_,?_⟩
  · intro T htmem A hamem e
    rcases mem_insert.mp htmem with rfl | ht <;> rcases mem_insert.mp hamem with rfl | ha
    · rfl
    · exact (hneq _ ha e.symm).elim
    · exact (hneq _ ht e).elim
    exact hi ht ha e
  · intro T htmem A hamem hne x hx
    rcases mem_insert.mp htmem with rfl | ht <;> rcases mem_insert.mp hamem with rfl | ha
    · exact (hne rfl).elim
    · exact ⟨fun h => hvw _ (hm x hx).1 _ (hl _ ha _ h).1 rfl,
        fun h => hvw _ (hm x hx).2 _ (hl _ ha _ h).1 rfl⟩
    · exact ⟨fun h => hvw _ (hm _ h).1 _ (hl _ ht _ hx).1 rfl,
        fun h => hvw _ (hm _ h).1 _ (hl _ ht _ hx).2 rfl⟩
    exact hd T ht A ha hne x hx
  intro T ht x hx
  rcases mem_insert.mp ht with rfl | ht
  · exact ⟨List.mem_append_left _ (hm _ hx).1,List.mem_append_left _ (hm _ hx).2⟩
  exact ⟨List.mem_append_right _ (hl _ ht _ hx).1,List.mem_append_right _ (hl _ ht _ hx).2⟩

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))}

theorem lift_complete (R : Finset (Finset (ZMod v))) :
    let K := fun T : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t T
    let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
    R ⊆ E → R.image K = 𝓑.image K → Set.InjOn K R →
    (∀ B ∈ R, ∀ T ∈ R, B ≠ T → ∀ x ∈ B, x ∉ T ∧ -x ∉ T) →
    IsSymmetricRepresentativeFamily 𝓑 R := by
  intro K E he hi hk hp
  refine ⟨fun B hb => (mem_filter.mp (he hb)).1,?_,?_,fun B hb =>
    (mem_filter.mp (he hb)).2.1,?_⟩
  · intro B hb
    have hm : K B ∈ R.image K := by rw [hi]; exact mem_image_of_mem _ hb
    obtain ⟨T,ht,htb⟩ := mem_image.mp hm
    refine ⟨T,⟨ht,same_color.mp htb⟩,?_⟩
    rintro C ⟨hc,hct⟩
    exact hk hc ht ((same_color.mpr hct).trans htb.symm)
  · intro B hb T ht hne
    exact Finset.disjoint_left.mpr fun x hx => (hp B hb T ht hne x hx).1
  intro B hb T ht x hx
  by_cases h : B = T
  · subst T
    exact (mem_filter.mp (he hb)).2.2 x hx
  exact (hp B hb T ht h x hx).2

/-- Remove the differences of a row while preserving the precise set
of available signed pivots. -/
theorem omit_differences (h : IsCyclicSteinerTripleSystem 𝓑)
    {B : Finset (ZMod v)} (_hB : B ∈ 𝓑) :
    let K := fun T : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t T
    let Available := fun (C : Finset (Finset (Finset (ZMod v)))) (U : List (ZMod v)) =>
      ∀ d : ZMod v, d ∈ U ↔ d ≠ 0 ∧ ∃ T ∈ 𝓑, 0 ∈ T ∧ d ∈ T ∧ K T ∉ C
    ∀ C U (D : List (ZMod v)), Available C U → K B ∉ C →
      (∀ d : ZMod v, d ≠ 0 → ∀ T ∈ 𝓑, 0 ∈ T → d ∈ T → (K T = K B ↔ d ∈ D)) →
      (∀ d ∈ D, d ≠ 0 → d ∈ U) ∧
        Available (insert (K B) C) (U.filter fun x => x ∉ D) := by
  intro K Available C U D hu hk he
  constructor
  · intro d hd hn
    obtain ⟨T,⟨ht,ht0,htd⟩,_⟩ := h.2.1 0 d hn.symm
    exact (hu d).mpr ⟨hn,T,ht,ht0,htd,by rw [(he d hn T ht ht0 htd).mpr hd]; exact hk⟩
  intro d
  simp only [List.mem_filter,decide_eq_true_eq,hu d]
  constructor
  · rintro ⟨⟨hn,T,ht,ht0,htd,htc⟩,hd⟩
    refine ⟨hn,T,ht,ht0,htd,?_⟩
    rw [mem_insert,he d hn T ht ht0 htd]
    exact not_or.mpr ⟨hd,htc⟩
  rintro ⟨hn,T,ht,ht0,htd,htc⟩
  rw [mem_insert,he d hn T ht ht0 htd,not_or] at htc
  exact ⟨⟨hn,T,ht,ht0,htd,htc.2⟩,htc.1⟩

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))}

/- Soundness of the finite search. Enumerate every possible row on
the first unused signed difference. The certificate only supplies shifts
at leaves. Every admissible branch and each signed cover are checked. -/
set_option maxHeartbeats 1100000 in
theorem search_sound (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (U₀ : List (ZMod v)) (hu₀ : ∀ d, d ∈ U₀ ↔ d ≠ 0)
    (cert : List (List (ZMod v × ZMod v) × List (ZMod v))) :
    let D := fun a b : ZMod v => [a,-a,b,-b,a-b,-(a-b)]
    let signed := fun z : (ZMod v × ZMod v) × ZMod v =>
      let J := [z.2,z.1.1+z.2,z.1.2+z.2]
      J ++ J.map Neg.neg
    let test := Nat.rec (motive := fun _ => List (ZMod v × ZMod v) → List (ZMod v) → Bool)
      (fun Q _ => cert.any fun r => decide (r.1 = Q ∧ r.2.length = Q.length ∧
        (0 :: (Q.zip r.2).flatMap signed).Nodup))
      (fun _ next Q U => match U with
        | [] => false
        | a :: l => (a :: l).all fun b =>
          if b.val ≤ (a-b).val ∧ a-b ∈ (a :: l) ∧ (D a b).Nodup then
            next ((a,b) :: Q) ((a :: l).filter fun x => x ∉ D a b)
          else true)
    test (v / 6) [] U₀ = true →
    ∃ reps : Finset (Finset (ZMod v)), IsSymmetricRepresentativeFamily 𝓑 reps := by
  intro D signed test ht
  let K := fun T : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t T
  let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
  let Pack := fun (C : Finset (Finset (Finset (ZMod v)))) (W : List (ZMod v)) =>
      ∃ R ⊆ E, R.image K = C ∧ Set.InjOn K R ∧
        (∀ B ∈ R, ∀ T ∈ R, B ≠ T → ∀ x ∈ B, x ∉ T ∧ -x ∉ T) ∧
        (∀ B ∈ R, ∀ x ∈ B, x ∈ W ∧ -x ∈ W)
  let V := 𝓑.image K
  let Available := fun (C : Finset (Finset (Finset (ZMod v)))) (U : List (ZMod v)) =>
    ∀ d : ZMod v, d ∈ U ↔ d ≠ 0 ∧ ∃ T ∈ 𝓑, 0 ∈ T ∧ d ∈ T ∧ K T ∉ C
  let Ready := fun (C : Finset (Finset (Finset (ZMod v)))) (Q : List (ZMod v × ZMod v)) =>
    ∀ r : List (ZMod v), r.length = Q.length →
      (0 :: (Q.zip r).flatMap signed).Nodup → Pack C ((Q.zip r).flatMap signed)
  have auxiliary (m : ℕ) (C : Finset (Finset (Finset (ZMod v))))
      (Q : List (ZMod v × ZMod v)) (U : List (ZMod v)) (hc : C ⊆ V)
      (hs : C.card + m = V.card) (ha : Available C U) (hr : Ready C Q)
      (htest : test m Q U = true) :
      ∃ reps : Finset (Finset (ZMod v)), IsSymmetricRepresentativeFamily 𝓑 reps := by
    induction m generalizing C Q U with
    | zero =>
      have heq : C = V := eq_of_subset_of_card_le hc (by omega)
      change (cert.any fun r => decide (r.1 = Q ∧ r.2.length = Q.length ∧
        (0 :: (Q.zip r.2).flatMap signed).Nodup)) = true at htest
      obtain ⟨r,he⟩ := List.any_eq_true.mp htest
      have hg := of_decide_eq_true he.2
      obtain ⟨R,hR,hc',hi,hp,_⟩ := hr r.2 hg.2.1 hg.2.2
      exact ⟨R,lift_complete R hR (hc'.trans heq) hi hp⟩
    | succ m ih =>
      cases U with
      | nil => exact False.elim (Bool.false_ne_true htest)
      | cons a l =>
        obtain ⟨ha0,B,hB,hB0,hBa,hk⟩ := (ha a).mp (List.mem_cons_self ..)
        obtain ⟨b,hb,hba,hle,hnd,hd,hw⟩ := row_choice hv h hB hB0 hBa ha0
        obtain ⟨hin,hout⟩ := omit_differences h hB C (a :: l) (D a b) ha hk hd
        have hbin := hin b (by simp [D]) hb
        have hsub := hin (a-b) (by simp [D]) hba
        have hg : b.val ≤ (a-b).val ∧ a-b ∈ (a :: l) ∧ (D a b).Nodup :=
          ⟨hle,hsub,hnd⟩
        change ((a :: l).all fun y =>
          if y.val ≤ (a-y).val ∧ a-y ∈ (a :: l) ∧ (D a y).Nodup then
            test m ((a,y) :: Q) ((a :: l).filter fun x => x ∉ D a y)
          else true) = true at htest
        have hnext := List.all_eq_true.mp htest b hbin
        rw [if_pos hg] at hnext
        refine ih (insert (K B) C) ((a,b) :: Q) _
          (insert_subset_iff.mpr ⟨mem_image_of_mem _ hB,hc⟩)
          (by rw [card_insert_of_notMem hk]; omega) hout ?_ hnext
        intro r hlen hnodup
        cases r with
        | nil => simp at hlen
        | cons t ts =>
          obtain ⟨T,hT,hTk,hTe⟩ := hw t
          let J := [t,a+t,b+t]
          let W := (Q.zip ts).flatMap signed
          have hm : (∀ x ∈ T, x ∈ J) ∨ (∀ x ∈ T, -x ∈ J) := by
            rcases hTe with h' | h'
            · left
              intro x hx
              simpa [J,h'] using hx
            right
            intro x hx
            rw [h'] at hx
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> simp [J]
          rw [List.zip_cons_cons,List.flatMap_cons] at hnodup ⊢
          change (0 :: ((J ++ J.map Neg.neg) ++ W)).Nodup at hnodup
          have hn : (0 :: W).Nodup := by
            obtain ⟨hz,hnd'⟩ := List.nodup_cons.mp hnodup
            exact List.nodup_cons.mpr ⟨fun e => hz (List.mem_append_right _ e),
              (List.nodup_append.mp hnd').2.1⟩
          have hold := hr ts (by simpa using hlen) hn
          change K T = K B at hTk
          rw [← hTk]
          exact add_row hT J W hm hnodup C (show K T ∉ C by rw [hTk]; exact hk) hold
  have hc : 6 * V.card + 1 = v := colors_card hv h
  refine auxiliary (v / 6) ∅ [] U₀ (empty_subset _) (by rw [card_empty]; omega) ?_ ?_ ht
  · intro d
    rw [hu₀]
    refine ⟨fun hd => ⟨hd,?_⟩,fun hh => hh.1⟩
    obtain ⟨B,⟨hb,hb0,hbd⟩,_⟩ := h.2.1 0 d hd.symm
    exact ⟨B,hb,hb0,hbd,notMem_empty _⟩
  intro r _ _
  exact ⟨∅,empty_subset _,image_empty K,by simp,by simp,by simp⟩

end

section

/- Each entry pairs the normalized rows, in reverse pivot order, with their shifts. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem order_1 (𝓑 : Finset (Finset (ZMod 1))) (h : IsCyclicSteinerTripleSystem 𝓑) :
    ∃ R, IsSymmetricRepresentativeFamily 𝓑 R := by
  refine search_sound (by decide) h
    [] (by decide +kernel)
    [
      ([],[])] ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem order_7 (𝓑 : Finset (Finset (ZMod 7))) (h : IsCyclicSteinerTripleSystem 𝓑) :
    ∃ R, IsSymmetricRepresentativeFamily 𝓑 R := by
  refine search_sound (by decide) h
    [1, 2, 3, 4, 5, 6] (by decide +kernel)
    [
      ([(1,3)],[1])] ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem order_13 (𝓑 : Finset (Finset (ZMod 13))) (h : IsCyclicSteinerTripleSystem 𝓑) :
    ∃ R, IsSymmetricRepresentativeFamily 𝓑 R := by
  refine search_sound (by decide) h
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] (by decide +kernel)
    [
      ([(2,7),(1,4)],[10,7])] ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem order_19 (𝓑 : Finset (Finset (ZMod 19))) (h : IsCyclicSteinerTripleSystem 𝓑) :
    ∃ R, IsSymmetricRepresentativeFamily 𝓑 R := by
  refine search_sound (by decide) h
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (by decide +kernel)
    [
      ([(5,11),(2,9),(1,4)],[9,2,12]),
      ([(3,10),(2,8),(1,5)],[7,6,15]),
      ([(3,7),(2,10),(1,6)],[15,7,5]),
      ([(4,10),(2,5),(1,8)],[8,4,16])] ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem order_25 (𝓑 : Finset (Finset (ZMod 25))) (h : IsCyclicSteinerTripleSystem 𝓑) :
    ∃ R, IsSymmetricRepresentativeFamily 𝓑 R := by
  refine search_sound (by decide) h
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] (by decide +kernel)
    [
      ([(6,15),(5,13),(4,11),(1,3)],[12,21,11,5]),
      ([(7,15),(5,11),(4,13),(1,3)],[6,22,1,15]),
      ([(6,13),(5,14),(2,10),(1,4)],[2,7,1,5]),
      ([(6,14),(3,13),(2,9),(1,5)],[2,15,12,19]),
      ([(7,15),(3,9),(2,13),(1,5)],[2,4,1,5]),
      ([(4,11),(3,12),(2,10),(1,6)],[22,4,13,5]),
      ([(4,12),(3,10),(2,11),(1,6)],[14,2,4,16]),
      ([(4,9),(3,11),(2,12),(1,7)],[2,1,5,15]),
      ([(5,14),(3,13),(2,6),(1,8)],[1,14,16,4]),
      ([(6,13),(4,14),(2,5),(1,9)],[10,4,1,11]),
      ([(5,11),(3,7),(2,12),(1,9)],[4,24,5,13]),
      ([(5,12),(3,11),(2,6),(1,10)],[3,16,18,11]),
      ([(4,12),(3,9),(2,7),(1,11)],[2,9,1,4]),
      ([(4,9),(3,10),(2,8),(1,12)],[2,10,1,17]),
      ([(4,10),(3,8),(2,9),(1,12)],[1,15,4,16])] ?_
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem order_31 (𝓑 : Finset (Finset (ZMod 31))) (h : IsCyclicSteinerTripleSystem 𝓑) :
    ∃ R, IsSymmetricRepresentativeFamily 𝓑 R := by
  refine search_sound (by decide) h
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] (by decide +kernel)
    [
      ([(8,17),(6,18),(5,15),(4,11),(1,3)],[11,4,24,26,13]),
      ([(8,18),(6,15),(5,17),(4,11),(1,3)],[6,27,5,28,12]),
      ([(7,18),(6,16),(5,14),(4,12),(1,3)],[2,21,3,26,12]),
      ([(9,19),(7,15),(5,11),(4,17),(1,3)],[7,3,9,8,1]),
      ([(7,18),(6,15),(5,17),(2,10),(1,4)],[1,27,17,16,6]),
      ([(7,16),(6,17),(5,13),(2,12),(1,4)],[11,2,17,3,6]),
      ([(8,17),(6,13),(5,16),(2,12),(1,4)],[11,26,2,15,21]),
      ([(8,17),(6,16),(5,12),(2,13),(1,4)],[1,19,21,15,7]),
      ([(8,18),(7,16),(5,11),(2,14),(1,4)],[1,20,18,14,6]),
      ([(8,18),(6,17),(3,15),(2,9),(1,5)],[5,24,25,2,14]),
      ([(7,16),(6,18),(3,14),(2,10),(1,5)],[3,24,2,4,8]),
      ([(8,19),(7,17),(3,9),(2,15),(1,5)],[9,18,29,21,11]),
      ([(9,19),(6,13),(3,11),(2,16),(1,5)],[16,20,21,12,8]),
      ([(8,18),(4,16),(3,14),(2,9),(1,6)],[2,22,16,25,17]),
      ([(8,19),(4,14),(3,16),(2,9),(1,6)],[10,20,9,14,26]),
      ([(7,17),(4,12),(3,16),(2,11),(1,6)],[16,18,25,24,11]),
      ([(7,16),(4,17),(3,11),(2,12),(1,6)],[11,21,19,14,2]),
      ([(7,15),(4,13),(3,14),(2,12),(1,6)],[4,10,22,16,1]),
      ([(8,17),(4,11),(3,16),(2,12),(1,6)],[13,16,9,5,2]),
      ([(8,17),(4,16),(3,10),(2,13),(1,6)],[2,16,25,5,8]),
      ([(7,15),(4,14),(3,12),(2,13),(1,6)],[4,30,21,23,16]),
      ([(8,19),(4,13),(3,10),(2,16),(1,6)],[10,11,27,3,8]),
      ([(8,18),(4,11),(3,12),(2,16),(1,6)],[5,17,12,9,29]),
      ([(5,16),(4,17),(3,12),(2,10),(1,7)],[18,2,24,20,14]),
      ([(5,13),(4,14),(3,15),(2,11),(1,7)],[4,2,21,28,11]),
      ([(5,15),(4,13),(3,11),(2,14),(1,7)],[3,2,1,22,10]),
      ([(8,19),(4,9),(3,13),(2,16),(1,7)],[1,25,13,19,7]),
      ([(5,17),(4,10),(3,16),(2,11),(1,8)],[1,5,4,12,2]),
      ([(5,16),(4,17),(3,9),(2,12),(1,8)],[4,8,29,3,13]),
      ([(6,17),(4,9),(3,16),(2,12),(1,8)],[10,8,22,18,28]),
      ([(5,14),(4,10),(3,15),(2,13),(1,8)],[3,20,6,2,18]),
      ([(5,11),(4,14),(3,12),(2,15),(1,8)],[3,1,21,25,12]),
      ([(7,17),(6,18),(4,15),(2,5),(1,9)],[2,14,23,16,25]),
      ([(6,17),(4,16),(3,13),(2,7),(1,9)],[18,1,6,8,2]),
      ([(6,16),(5,17),(3,7),(2,13),(1,9)],[4,2,25,13,8]),
      ([(5,12),(4,10),(3,14),(2,15),(1,9)],[2,6,8,28,4]),
      ([(7,18),(6,14),(4,16),(2,5),(1,10)],[4,19,28,21,14]),
      ([(6,17),(4,12),(3,16),(2,7),(1,10)],[6,9,26,28,14]),
      ([(5,17),(4,11),(3,16),(2,8),(1,10)],[1,24,26,15,9]),
      ([(6,13),(4,15),(3,8),(2,14),(1,10)],[12,20,2,14,22]),
      ([(6,18),(4,11),(3,8),(2,16),(1,10)],[3,15,29,11,7]),
      ([(8,17),(6,13),(4,16),(2,5),(1,11)],[8,4,26,7,2]),
      ([(8,17),(5,12),(3,16),(2,6),(1,11)],[1,23,26,10,6]),
      ([(6,14),(4,13),(3,15),(2,7),(1,11)],[6,5,30,8,27]),
      ([(6,15),(5,13),(3,7),(2,14),(1,11)],[11,19,3,13,22]),
      ([(7,15),(5,14),(3,13),(2,6),(1,12)],[4,16,26,22,13]),
      ([(8,17),(4,10),(3,16),(2,7),(1,12)],[1,2,4,21,14]),
      ([(7,17),(4,9),(3,16),(2,8),(1,12)],[5,28,4,8,17]),
      ([(6,16),(4,17),(3,8),(2,9),(1,12)],[5,23,25,15,18]),
      ([(6,14),(4,9),(3,10),(2,15),(1,12)],[1,17,8,4,28]),
      ([(8,17),(6,16),(4,11),(2,5),(1,13)],[11,24,25,8,14]),
      ([(8,17),(5,16),(3,10),(2,6),(1,13)],[11,2,22,15,26]),
      ([(6,15),(4,14),(3,11),(2,7),(1,13)],[3,21,5,17,29]),
      ([(5,14),(4,15),(3,10),(2,8),(1,13)],[2,4,11,1,5]),
      ([(6,14),(5,15),(3,7),(2,11),(1,13)],[4,15,22,17,23]),
      ([(8,19),(7,16),(4,10),(2,5),(1,14)],[11,9,13,24,27]),
      ([(9,19),(5,16),(3,7),(2,8),(1,14)],[2,7,25,14,4]),
      ([(5,15),(4,11),(3,12),(2,8),(1,14)],[3,21,24,14,19]),
      ([(5,12),(4,15),(3,9),(2,10),(1,14)],[1,19,2,14,21]),
      ([(6,15),(4,11),(3,8),(2,12),(1,14)],[2,21,12,22,4]),
      ([(9,19),(7,18),(3,8),(2,6),(1,15)],[1,17,26,13,22]),
      ([(5,11),(4,12),(3,13),(2,9),(1,15)],[3,1,12,2,9]),
      ([(5,13),(4,11),(3,9),(2,12),(1,15)],[3,14,29,9,4]),
      ([(6,13),(4,9),(3,11),(2,12),(1,15)],[1,25,5,9,12])] ?_
  decide +kernel

end

/-- A quantitative rounding question independent of cyclic groups.
A matching may miss the integer part of m to the power 3/4. -/
def H1 : Prop :=
  ∀ (X Y A : Type) [DecidableEq X] [DecidableEq Y]
    (U : Finset X) (V : Finset Y) (E : Finset A) (P : A → Finset X) (K : A → Y),
    6 ≤ V.card → U.card = 3 * V.card →
    (∀ e ∈ E, K e ∈ V) → (∀ e ∈ E, P e ⊆ U) → (∀ e ∈ E, (P e).card = 3) →
    (∀ c ∈ V, 6 * V.card ≤ (E.filter fun e => K e = c).card + 5) →
    (∀ i ∈ U, ∀ c ∈ V, ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6) →
    (∀ i ∈ U, 5 * V.card ≤ (E.filter fun e => i ∈ P e).card + 4) →
    (∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ((E.filter fun e => i ∈ P e).filter fun e => j ∈ P e).card ≤ 4) →
    (∀ s ⊆ U, ∀ t ⊆ V, s.card = 3 * t.card → 18 * (V.card - t.card) + 6 ≤ V.card →
      let T := E.filter fun e => K e ∈ t ∧ P e ⊆ s
      ∃ w : A → ℚ, (∀ e ∈ T, 0 < w e) ∧
        (∀ c ∈ t, (∑ e ∈ T with K e = c, w e) = 1) ∧
        ∀ i ∈ s, (∑ e ∈ T with i ∈ P e, w e) = 1) →
    ∃ R ⊆ E, Set.InjOn K R ∧
      (∀ e ∈ R, ∀ f ∈ R, e ≠ f → Disjoint (P e) (P f)) ∧
      (V.card - R.card)^4 ≤ V.card^3

/-- An augmentation question for the given translates. Enlarge a
near-matching, retaining at least one of its placements. -/
def H2 : Prop :=
  ∀ (v : ℕ) [NeZero v], v % 6 = 1 → 37 ≤ v →
    ∀ 𝓑 : Finset (Finset (ZMod v)), IsCyclicSteinerTripleSystem 𝓑 →
    let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
    let P := fun B : Finset (ZMod v) => B.image L
    let K := fun B : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t B
    let V := 𝓑.image K
    let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
    let Match := fun R : Finset (Finset (ZMod v)) =>
      R ⊆ E ∧ Set.InjOn K R ∧ (∀ B ∈ R, ∀ T ∈ R, B ≠ T → Disjoint (P B) (P T))
    ∀ R, Match R → R.card < V.card → (V.card - R.card)^4 ≤ V.card^3 →
      ∃ S, Match S ∧ R.card < S.card ∧ ∃ B ∈ R, B ∈ S

theorem large_orders (h1 : H1) (h2 : H2) {v : ℕ} [NeZero v] (hv : v % 6 = 1) (hv' : 37 ≤ v)
    (𝓑 : Finset (Finset (ZMod v))) (h : IsCyclicSteinerTripleSystem 𝓑) :
    ∃ R, IsSymmetricRepresentativeFamily 𝓑 R := by
  let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
  let P := fun B : Finset (ZMod v) => B.image L
  let K := fun B : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t B
  let U := ((univ : Finset (ZMod v)).erase 0).image L
  let V := 𝓑.image K
  let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
  let Match := fun R : Finset (Finset (ZMod v)) =>
    R ⊆ E ∧ Set.InjOn K R ∧ (∀ B ∈ R, ∀ T ∈ R, B ≠ T → Disjoint (P B) (P T))
  have hc : 6 * V.card + 1 = v := colors_card hv h
  have he : E ⊆ 𝓑 := filter_subset _ _
  obtain ⟨hu,hk,hm,hp,hq',hd,ht,hpair⟩ := placement_bounds hv h
  obtain ⟨Q,hqe,hqi,hqd,hq⟩ := h1 _ _ _ U V E P K (by omega) hu hk hm hp hq' hd ht hpair
    (fractional_novak hv h)
  have hQ : Match Q := ⟨hqe,hqi,hqd⟩
  classical
  let F := E.powerset.filter Match
  have hf (R : Finset (Finset (ZMod v))) : R ∈ F ↔ Match R :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩
  obtain ⟨R,hR,hmax⟩ := Finset.exists_max_image F Finset.card ⟨Q,(hf _).mpr hQ⟩
  have hr := (hf R).mp hR
  have hmax' : V.card ≤ R.card := by
    by_contra! hn
    have ha : (V.card - R.card)^4 ≤ V.card^3 :=
      (Nat.pow_le_pow_left (Nat.sub_le_sub_left (hmax Q ((hf Q).mpr hQ)) V.card) 4).trans hq
    obtain ⟨S,hS,hs,_⟩ := h2 v hv hv' 𝓑 h R hr hn ha
    exact hs.not_ge (hmax S ((hf S).mpr hS))
  have him : R.image K = V :=
    eq_of_subset_of_card_le (image_subset_image (hr.1.trans he)) (by
      rw [card_image_iff.mpr hr.2.1]; exact hmax')
  refine ⟨R,lift_complete R hr.1 him hr.2.1 ?_⟩
  intro B hb T ht hne x hx
  have ho : L x ∉ P T :=
    Finset.disjoint_left.mp (hr.2.2 B hb T ht hne) (mem_image_of_mem L hx)
  exact not_or.mp (fun hx' => ho (sign_hit.mpr hx'))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2001_06995.main := by
  intro h1 h2 v hv 𝓑 h
  by_cases hlarge : 37 ≤ v
  · let _ : NeZero v := ⟨by omega⟩
    exact large_orders h1 h2 hv hlarge 𝓑 h
  have hsmall : v = 1 ∨ v = 7 ∨ v = 13 ∨ v = 19 ∨ v = 25 ∨ v = 31 := by omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl
  · exact order_1 𝓑 h
  · exact order_7 𝓑 h
  · exact order_13 𝓑 h
  · exact order_19 𝓑 h
  · exact order_25 𝓑 h
  exact order_31 𝓑 h

end OMA.R_arxiv_2001_06995_R3
