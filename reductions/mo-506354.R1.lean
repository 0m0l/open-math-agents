import OMAStatements.S_mo_506354
import Mathlib.Order.Ideal
import Mathlib.Tactic

/-!
Credit: @bigdegenenergy.
For a common first-coordinate factor, the second coordinate can be matched in ZFC
by a countable back-and-forth. The remaining hypothesis concerns pairs with no
such simultaneous product presentation.
-/

namespace OMA.R_mo_506354_R1

open OMA.S_mo_506354 (Plane IsAlephOneDense MartinsAxiomAlephOne)

/-- Adding a pair preserves a finite matching when it has positive, strictly
contracted target distance to every old pair. -/
private lemma insert_matching {D E : Set ℝ} [DecidableEq (D × E)]
    {s : Finset (D × E)} {a : D × E}
    (hs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      0 < dist p.2 q.2 ∧ dist p.2 q.2 < dist p.1 q.1)
    (ha : ∀ p ∈ s, 0 < dist a.2 p.2 ∧ dist a.2 p.2 < dist a.1 p.1) :
    ∀ p ∈ insert a s, ∀ q ∈ insert a s, p ≠ q →
      0 < dist p.2 q.2 ∧ dist p.2 q.2 < dist p.1 q.1 := by
  intro p hp q hq hn
  rcases Finset.mem_insert.mp hp with hp | hp
  · subst p
    rcases Finset.mem_insert.mp hq with hq | hq
    · exact (hn hq.symm).elim
    · exact ha q hq
  · rcases Finset.mem_insert.mp hq with hq | hq
    · subst q
      simpa only [dist_comm p.2 a.2, dist_comm p.1 a.1] using ha p hp
    · exact hs p hp q hq hn

/-- In the forth step, all the open target intervals have a common open interval. -/
private lemma forth_point {D E : Set ℝ} (hE : Dense E)
    {s : Finset (D × E)} {x : D}
    (hs : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → dist p.2 q.2 < dist p.1 q.1)
    (hx : ∀ p ∈ s, x ≠ p.1) :
    ∃ y : E, ∀ p ∈ s, 0 < dist y p.2 ∧ dist y p.2 < dist x p.1 := by
  classical
  by_cases hn : s.Nonempty
  · let L : D × E → ℝ := fun p => (p.2 : ℝ) - dist x p.1
    let U : D × E → ℝ := fun p => (p.2 : ℝ) + dist x p.1
    have hLU : s.sup' hn L < s.inf' hn U := by
      apply (Finset.sup'_lt_iff hn).2
      intro p hp
      apply (Finset.lt_inf'_iff hn).2
      intro q hq
      change (p.2 : ℝ) - dist x p.1 < (q.2 : ℝ) + dist x q.1
      by_cases heq : p = q
      · subst q
        have hh := dist_pos.mpr (hx p hp)
        linarith
      · have hh := hs p hp q hq heq
        have htri := dist_triangle p.1 x q.1
        rw [dist_comm p.1 x] at htri
        have hb : (p.2 : ℝ) - (q.2 : ℝ) ≤ dist p.2 q.2 := by
          change (p.2 : ℝ) - (q.2 : ℝ) ≤ dist (p.2 : ℝ) (q.2 : ℝ)
          rw [Real.dist_eq]
          exact le_abs_self _
        linarith
    let F : Finset ℝ := s.image fun p => (p.2 : ℝ)
    obtain ⟨y, hy, hyE, hyF⟩ := (hE.sdiff_finite F.finite_toSet).inter_open_nonempty
      (Set.Ioo (s.sup' hn L) (s.inf' hn U)) isOpen_Ioo (Set.nonempty_Ioo.mpr hLU)
    refine ⟨⟨y, hyE⟩, ?_⟩
    intro p hp
    have hne : y ≠ (p.2 : ℝ) := by
      intro heq
      exact hyF (Finset.mem_image.mpr ⟨p, hp, heq.symm⟩)
    refine ⟨dist_pos.mpr (fun h => hne (congrArg Subtype.val h)), ?_⟩
    have hlo : L p < y := lt_of_le_of_lt (Finset.le_sup' L hp) hy.1
    have hhi : y < U p := lt_of_lt_of_le hy.2 (Finset.inf'_le U hp)
    change dist y (p.2 : ℝ) < dist x p.1
    rw [Real.dist_eq, abs_lt]
    dsimp [L] at hlo
    dsimp [U] at hhi
    constructor <;> linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨y, hy⟩ := hE.nonempty
    exact ⟨⟨y, hy⟩, by simp⟩

/-- In the back step a point sufficiently far to the right meets every bound. -/
private lemma back_point {D E : Set ℝ} (hD : Dense D)
    (s : Finset (D × E)) (y : E) (hy : ∀ p ∈ s, y ≠ p.2) :
    ∃ x : D, ∀ p ∈ s, 0 < dist y p.2 ∧ dist y p.2 < dist x p.1 := by
  classical
  by_cases hn : s.Nonempty
  · let L : D × E → ℝ := fun p => (p.1 : ℝ) + dist y p.2
    obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty (Set.Ioi (s.sup' hn L))
      isOpen_Ioi Set.nonempty_Ioi
    refine ⟨⟨x, hxD⟩, fun p hp => ⟨dist_pos.mpr (hy p hp), ?_⟩⟩
    have hh : L p < x := lt_of_le_of_lt (Finset.le_sup' L hp) hx
    dsimp [L] at hh
    change dist y p.2 < dist x (p.1 : ℝ)
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨x, hx⟩ := hD.nonempty
    exact ⟨⟨x, hx⟩, by simp⟩

/-- The countable family of cofinal domain and range constraints can be met
simultaneously by the Rasiowa–Sikorski lemma. -/
private lemma countable_matching {D E : Set ℝ} (hcD : D.Countable) (hD : Dense D)
    (hcE : E.Countable) (hE : Dense E) : ∃ f : D ≃ E, LipschitzWith 1 f := by
  classical
  let P := {s : Finset (D × E) // ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    0 < dist p.2 q.2 ∧ dist p.2 q.2 < dist p.1 q.1}
  let base : P := ⟨∅, by simp⟩
  let forth (x : D) : Order.Cofinal P :=
    ⟨{s | ∃ y : E, (x, y) ∈ s.val}, by
      intro s
      by_cases hx : ∃ y : E, (x, y) ∈ s.val
      · exact ⟨s, hx, le_rfl⟩
      · have hxp : ∀ p ∈ s.val, x ≠ p.1 := by
          rintro ⟨a, b⟩ hp h
          change x = a at h
          exact hx ⟨b, h.symm ▸ hp⟩
        obtain ⟨y, hy⟩ := forth_point hE (fun p hp q hq h => (s.prop p hp q hq h).2) hxp
        exact ⟨⟨insert (x, y) s.val, insert_matching s.prop hy⟩,
          ⟨y, Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩⟩
  let back (y : E) : Order.Cofinal P :=
    ⟨{s | ∃ x : D, (x, y) ∈ s.val}, by
      intro s
      by_cases hy : ∃ x : D, (x, y) ∈ s.val
      · exact ⟨s, hy, le_rfl⟩
      · have hyp : ∀ p ∈ s.val, y ≠ p.2 := by
          rintro ⟨a, b⟩ hp h
          change y = b at h
          exact hy ⟨a, h.symm ▸ hp⟩
        obtain ⟨x, hx⟩ := back_point hD s.val y hyp
        exact ⟨⟨insert (x, y) s.val, insert_matching s.prop hx⟩,
          ⟨x, Finset.mem_insert_self _ _⟩, Finset.subset_insert _ _⟩⟩
  letI : Countable ↥D := hcD
  letI : Countable ↥E := hcE
  letI : Encodable (D ⊕ E) := Encodable.ofCountable _
  let I := Order.idealOfCofinals base (Sum.elim forth back)
  let R (p : D × E) : Prop := ∃ s ∈ I, p ∈ s.val
  have hdom (x : D) : ∃ y : E, R (x, y) := by
    obtain ⟨s, hs, hsI⟩ := Order.cofinal_meets_idealOfCofinals base (Sum.elim forth back)
      (Sum.inl x)
    obtain ⟨y, hy⟩ : ∃ y : E, (x, y) ∈ s.val := hs
    exact ⟨y, s, hsI, hy⟩
  have hran (y : E) : ∃ x : D, R (x, y) := by
    obtain ⟨s, hs, hsI⟩ := Order.cofinal_meets_idealOfCofinals base (Sum.elim forth back)
      (Sum.inr y)
    obtain ⟨x, hx⟩ : ∃ x : D, (x, y) ∈ s.val := hs
    exact ⟨x, s, hsI, hx⟩
  have hpair {p q : D × E} (hp : R p) (hq : R q) (hne : p ≠ q) :
      0 < dist p.2 q.2 ∧ dist p.2 q.2 < dist p.1 q.1 := by
    obtain ⟨s, hs, hps⟩ := hp
    obtain ⟨t, ht, hqt⟩ := hq
    obtain ⟨u, _, hsu, htu⟩ := I.directed' s hs t ht
    exact u.prop p (hsu hps) q (htu hqt) hne
  choose f hf using hdom
  have hu (x : D) (y : E) (hy : R (x, y)) : f x = y := by
    by_contra h
    have hn : (x, f x) ≠ (x, y) := fun e => h (congrArg Prod.snd e)
    have hh := (hpair (hf x) hy hn).2
    exact (not_lt_of_ge dist_nonneg) (by simpa using hh : dist (f x) y < 0)
  have hinj : Function.Injective f := by
    intro x y h
    by_contra hn
    have hn' : (x, f x) ≠ (y, f y) := fun e => hn (congrArg Prod.fst e)
    have hh := (hpair (hf x) (hf y) hn').1
    simpa [h] using hh
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hran y
    exact ⟨x, hu x y hx⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (f x) (f y) ≤ (↑(1 : NNReal) : ℝ) * dist x y
  simp only [NNReal.coe_one, one_mul]
  by_cases he : x = y
  · subst y
    simp
  · exact (hpair (hf x) (hf y) (fun e => he (congrArg Prod.fst e))).2.le

/-- The common factor is arbitrary; the other two factors are countable and dense. -/
def H1 : Prop :=
  ∀ C D E : Set ℝ, D.Countable → Dense D → E.Countable → Dense E →
    ∃ f : ↥({p : Plane | p 0 ∈ C ∧ p 1 ∈ D}) ≃
          ↥({p : Plane | p 0 ∈ C ∧ p 1 ∈ E}), LipschitzWith 1 f

/-- The remaining pairs have no simultaneous product presentation of this kind. -/
def H2 : Prop :=
  MartinsAxiomAlephOne →
    ∀ A B : Set Plane, IsAlephOneDense A → IsAlephOneDense B →
      (¬ ∃ C D E : Set ℝ, D.Countable ∧ Dense D ∧ E.Countable ∧ Dense E ∧
        A = {p : Plane | p 0 ∈ C ∧ p 1 ∈ D} ∧
        B = {p : Plane | p 0 ∈ C ∧ p 1 ∈ E}) →
      ∃ f : A ≃ B, LipschitzWith 1 f

/-- The identity on the common coordinate preserves its squared-distance contribution. -/
lemma product_case : H1 := by
  intro C D E hcD hD hcE hE
  obtain ⟨g, hg⟩ := countable_matching hcD hD hcE hE
  let F : ↥({p : Plane | p 0 ∈ C ∧ p 1 ∈ D}) ≃
      ↥({p : Plane | p 0 ∈ C ∧ p 1 ∈ E}) :=
    { toFun := fun p => ⟨WithLp.toLp 2 ![p.val 0, (g ⟨p.val 1, p.prop.2⟩ : ℝ)],
        p.prop.1, (g ⟨p.val 1, p.prop.2⟩).prop⟩
      invFun := fun p => ⟨WithLp.toLp 2 ![p.val 0, (g.symm ⟨p.val 1, p.prop.2⟩ : ℝ)],
        p.prop.1, (g.symm ⟨p.val 1, p.prop.2⟩).prop⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective
        funext i
        fin_cases i
        · rfl
        · change (g.symm (g ⟨p.val 1, p.prop.2⟩) : ℝ) = p.val 1
          rw [g.symm_apply_apply]
      right_inv := by
        intro p
        apply Subtype.ext
        apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).injective
        funext i
        fin_cases i
        · rfl
        · change (g (g.symm ⟨p.val 1, p.prop.2⟩) : ℝ) = p.val 1
          rw [g.apply_symm_apply] }
  refine ⟨F, LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  simp only [NNReal.coe_one, one_mul]
  have h := hg.dist_le_mul ⟨p.val 1, p.prop.2⟩ ⟨q.val 1, q.prop.2⟩
  simp only [NNReal.coe_one, one_mul] at h
  change dist (F p).val (F q).val ≤ dist p.val q.val
  have hh : dist (F p).val (F q).val ^ 2 ≤ dist p.val q.val ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change dist (p.val 0) (q.val 0) ^ 2 +
      dist (g ⟨p.val 1, p.prop.2⟩) (g ⟨q.val 1, q.prop.2⟩) ^ 2 ≤
      dist (p.val 0) (q.val 0) ^ 2 + dist (p.val 1) (q.val 1) ^ 2
    exact add_le_add (le_refl _) (pow_le_pow_left₀ dist_nonneg h 2)
  nlinarith [dist_nonneg (x := p.val) (y := q.val),
    dist_nonneg (x := (F p).val) (y := (F q).val)]

theorem main : H1 → H2 → type_of% @OMA.S_mo_506354.main := by
  classical
  intro h₁ h₂ hMA A B hA hB
  by_cases h : ∃ C D E : Set ℝ, D.Countable ∧ Dense D ∧ E.Countable ∧ Dense E ∧
      A = {p : Plane | p 0 ∈ C ∧ p 1 ∈ D} ∧ B = {p : Plane | p 0 ∈ C ∧ p 1 ∈ E}
  · obtain ⟨C, D, E, hcD, hD, hcE, hE, rfl, rfl⟩ := h
    exact h₁ C D E hcD hD hcE hE
  · exact h₂ hMA A B hA hB h

end OMA.R_mo_506354_R1
