import OMAStatements.S_mo_156881
import Mathlib

namespace OMA.S_mo_156881

open CategoryTheory CategoryTheory.Limits

/-!
Independence makes it possible to replace a block by any equivalent block
while keeping the rest unchanged. With unrestricted solvability this
defines one binary operation per solvable coordinate. Distinct coordinates
give opposite operations. A triangle forces them to coincide and commute.
-/


/-- Each section is a strictly increasing bijection, but three ties force a
comparison which the actual values reverse. -/
theorem two : obstruction := by
  let f (x y : ℝ) := x + y + max x 0 * max y 0
  have section_ok (x : ℝ) : StrictMono (f x) ∧ Function.Surjective (f x) := by
    have hx : 0 ≤ max x 0 := le_max_right _ _
    constructor
    · intro a b hab
      exact add_lt_add_of_lt_of_le (add_lt_add_right hab x)
        (mul_le_mul_of_nonneg_left (max_le_max hab.le le_rfl) hx)
    · intro z
      rcases le_total z x with hz | hz
      · refine ⟨z-x, ?_⟩
        dsimp [f]
        rw [max_eq_right (sub_nonpos.mpr hz)]
        ring
      · have hp : 0 < 1 + max x 0 := by linarith
        refine ⟨(z-x)/(1+max x 0), ?_⟩
        dsimp [f]
        rw [max_eq_left (div_nonneg (sub_nonneg.mpr hz) hp.le)]
        field_simp
        ring
  refine ⟨f, ⟨section_ok, ?_⟩, ?_⟩
  · intro y
    have h : (fun x => f x y) = f y := by
      funext x
      dsimp [f]
      rw [add_comm x y, mul_comm]
    rw [h]
    exact section_ok y
  · rintro ⟨u, v, h⟩
    have h₁ := (h 3 0 1 1).mp (by norm_num [f, max_def])
    have h₂ := (h 0 1 1 0).mp (by norm_num [f, max_def])
    have h₃ := (h 1 (-1) 0 0).mp (by norm_num [f, max_def])
    have h₄ := (h 3 (-1) 1 0).mpr (by linarith only [h₁, h₂, h₃])
    norm_num [f, max_def] at h₄

namespace Model

variable {n : ℕ} {C : Type 1} [Category.{0} C] {D : Model n C}

def Singleton (D : Model n C) (m : D.Op) : Prop :=
  ∀ T i, D.Solvable i → ∀ x y : D.Profile T,
    m T (D.eval T (mix {i} x (D.base T))) (D.eval T (mix {i} (D.base T) y)) =
      D.eval T (mix {i} x y)

theorem swap_mix (T : C) (s : Finset (Fin n)) (x y : D.Profile T) :
    mix sᶜ x y = mix s y x := by
  funext i
  by_cases hi : i ∈ s <;> simp [mix, hi]

theorem another (ht : D.Three) (i : Fin n) : ∃ j, D.Solvable j ∧ i ≠ j := by
  obtain ⟨a,b,c,ha,hb,_,hab,_⟩ := ht
  by_cases h : i = a
  · exact ⟨b, hb, h ▸ hab⟩
  · exact ⟨a, ha, h⟩

theorem right_surj (ht : D.Three) (T : C) (i : Fin n) (a : T ⟶ D.S) :
    ∃ x : D.Profile T, D.eval T (mix {i} (D.base T) x) = a := by
  obtain ⟨j, hj, hij⟩ := another ht i
  obtain ⟨x,hx⟩ := hj T (D.base T) a
  refine ⟨mix {j} x (D.base T), Eq.trans (congrArg (D.eval T) ?_) hx⟩
  funext k
  by_cases h : k = i
  · simp [mix,h,hij]
  · simp [mix,h]

theorem congr_left (hi : D.Independent) (T : C) (s : Finset (Fin n)) (x y z w : D.Profile T)
    (h : D.eval T (mix s x z) = D.eval T (mix s y z)) :
    D.eval T (mix s x w) = D.eval T (mix s y w) := by
  let _ := D.ord T
  apply le_antisymm
  · exact (hi T s x y z w).mp (le_of_eq h)
  · exact (hi T s y x z w).mp (le_of_eq h.symm)

theorem congr_right (hi : D.Independent) (T : C) (s : Finset (Fin n)) (x y z w : D.Profile T)
    (h : D.eval T (mix s z x) = D.eval T (mix s z y)) :
    D.eval T (mix s w x) = D.eval T (mix s w y) := by
  simp only [← swap_mix (D := D) T s]
  apply congr_left hi T sᶜ x y z w
  simpa only [swap_mix (D := D)] using h


/-- Two distinct solvable coordinates give opposite operations. Traversing
three of them shows that this operation is commutative and common to all. -/
theorem singleton_op (hi : D.Independent) (ht : D.Three) :
    ∃ m : D.Op, (∀ T a b, m T a b = m T b a) ∧ D.Singleton m := by
  have exists_op (i : Fin n) (si : D.Solvable i) :
      ∃ m : D.Op, ∀ T (x y : D.Profile T),
        m T (D.eval T (mix {i} x (D.base T))) (D.eval T (mix {i} (D.base T) y)) =
          D.eval T (mix {i} x y) := by
    choose u hu using fun T a => si T (D.base T) a
    choose v hv using fun T a => right_surj ht T i a
    refine ⟨fun T a b => D.eval T (mix {i} (u T a) (v T b)), ?_⟩
    intro T x y
    exact (congr_left hi T {i} _ x (D.base T) _ (hu T _)).trans
      (congr_right hi T {i} _ y (D.base T) x (hv T _))
  choose m hm using exists_op
  have opposite {i j : Fin n} (si : D.Solvable i) (sj : D.Solvable j)
      (ne : i ≠ j) (T : C) (a b : T ⟶ D.S) : m i si T a b = m j sj T b a := by
    obtain ⟨x, rfl⟩ := si T (D.base T) a
    obtain ⟨y, rfl⟩ := sj T (D.base T) b
    have skip {p q : Fin n} (hp : p ≠ q) (z : D.Profile T) :
        mix {p} (D.base T) (mix {q} z (D.base T)) = mix {q} z (D.base T) := by
      funext t
      by_cases h : t = p
      · subst t
        simp [mix, hp]
      · simp [mix, h]
    have hx := hm i si T x (mix {j} y (D.base T))
    have hy := hm j sj T y (mix {i} x (D.base T))
    rw [skip ne] at hx
    rw [skip ne.symm] at hy
    rw [hx, hy]
    apply congrArg (D.eval T)
    funext t
    by_cases h : t = i
    · subst t
      simp [mix, ne]
    · simp [mix, h]
  obtain ⟨i, j, k, si, sj, sk, ij, jk, ki⟩ := ht
  have comm (T : C) (a b : T ⟶ D.S) : m i si T a b = m i si T b a := by
    rw [opposite si sj ij, opposite sj sk jk, opposite sk si ki]
  refine ⟨m i si, comm, ?_⟩
  intro T p sp x y
  by_cases hp : i = p
  · subst p
    exact hm i si T x y
  · rw [comm, opposite si sp hp]
    exact hm p sp T x y


/-- Realize the three scores on different coordinates. Either parenthesization
evaluates the same profile by splitting off one coordinate at a time. -/
theorem assoc_op (ht : D.Three) {m : D.Op} (hc : ∀ T a b, m T a b = m T b a)
    (hm : D.Singleton m) (T : C) (a b c : T ⟶ D.S) :
    m T (m T a b) c = m T a (m T b c) := by
  have insert_score {i : Fin n} (si : D.Solvable i) (x y : D.Profile T)
      (hy : y i = D.base T i) :
      m T (D.eval T (mix {i} x (D.base T))) (D.eval T y) = D.eval T (mix {i} x y) := by
    have he : mix {i} (D.base T) y = y := by
      funext t
      by_cases ht : t = i
      · subst t
        simp [mix, hy]
      · simp [mix, ht]
    simpa only [he] using hm T i si x y
  obtain ⟨i, j, k, si, sj, sk, ij, jk, ki⟩ := ht
  obtain ⟨x, rfl⟩ := si T (D.base T) a
  obtain ⟨y, rfl⟩ := sj T (D.base T) b
  obtain ⟨z, rfl⟩ := sk T (D.base T) c
  rw [hc T (m T _ _) _, insert_score si x _ (by simp [mix, ij]),
    insert_score sk z _ (by simp [mix, ki, jk.symm]),
    insert_score sj y _ (by simp [mix, jk]),
    insert_score si x _ (by simp [mix, ij, ki.symm])]
  apply congrArg (D.eval T)
  funext t
  by_cases h : t = k
  · subst t
    simp [mix, ki, jk.symm]
  · simp [mix, h]


theorem nat_op (ht : D.Three) {m : D.Op} (hm : D.Singleton m)
    (T U : C) (f : U ⟶ T) (a b : T ⟶ D.S) :
    f ≫ m T a b = m U (f ≫ a) (f ≫ b) := by
  have hthree := ht
  obtain ⟨i, _, _, hi, _⟩ := ht
  obtain ⟨x, rfl⟩ := hi T (D.base T) a
  obtain ⟨y, rfl⟩ := right_surj hthree T i b
  rw [hm T i hi]
  simp only [D.eval_nat, mix, apply_ite, D.base_nat]
  exact (hm U i hi (fun j => f ≫ x j) (fun j => f ≫ y j)).symm

theorem unique_op (ht : D.Three) {m m' : D.Op}
    (hm : D.Singleton m) (hm' : D.Singleton m') : m = m' := by
  have hthree := ht
  obtain ⟨i, _, _, hi, _⟩ := ht
  funext T a b
  obtain ⟨x, rfl⟩ := hi T (D.base T) a
  obtain ⟨y, rfl⟩ := right_surj hthree T i b
  exact (hm T i hi x y).trans (hm' T i hi x y).symm

theorem split_op (hi : D.Independent) (ht : D.Three)
    {m : D.Op} (hc : ∀ T a b, m T a b = m T b a) (hm : D.Singleton m)
    (T : C) (s : Finset (Fin n)) (x y : D.Profile T) :
    m T (D.eval T (mix s x (D.base T))) (D.eval T (mix s (D.base T) y)) =
      D.eval T (mix s x y) := by
  obtain ⟨i,_,_,hsol,_⟩ := ht
  have aux (t : Finset (Fin n)) (u v : D.Profile T) (hit : i ∈ t) :
      m T (D.eval T (mix t u (D.base T))) (D.eval T (mix t (D.base T) v)) =
        D.eval T (mix t u v) := by
    obtain ⟨w,hw⟩ := hsol T (D.base T) (D.eval T (mix t u (D.base T)))
    have hpr : mix t (mix {i} w (D.base T)) (D.base T) = mix {i} w (D.base T) := by
      funext j
      by_cases h : j = i <;> simp [mix,h,hit]
    have hsame : mix {i} (D.base T) (mix t (D.base T) v) = mix t (D.base T) v := by
      funext j
      by_cases h : j = i <;> simp [mix,h,hit]
    have heq : mix {i} w (mix t (D.base T) v) = mix t (mix {i} w (D.base T)) v := by
      funext j
      by_cases h : j = i <;> simp [mix,h,hit]
    rw [← hw, ← hsame, hm T i hsol, heq]
    apply congr_left hi T t _ _ (D.base T) v
    rw [hpr,hw]
  by_cases h : i ∈ s
  · exact aux s x y h
  · rw [hc]
    simpa only [swap_mix (D := D)] using aux sᶜ y x (Finset.mem_compl.mpr h)

theorem order_op (hi : D.Independent) (ht : D.Three)
    {m : D.Op} (hm : D.Singleton m) (T : C) (a b c : T ⟶ D.S) :
    (D.ord T).le (m T a c) (m T b c) ↔ (D.ord T).le a b := by
  obtain ⟨i,_,_,hsol,_⟩ := (show D.Three from ht)
  obtain ⟨x,rfl⟩ := hsol T (D.base T) a
  obtain ⟨y,rfl⟩ := hsol T (D.base T) b
  obtain ⟨z,rfl⟩ := right_surj ht T i c
  rw [hm T i hsol, hm T i hsol]
  exact hi T {i} x y z (D.base T)

theorem unit_op (ht : D.Three) {m : D.Op} (hm : D.Singleton m)
    (T : C) (a : T ⟶ D.S) : m T a (D.zeroScore T) = a := by
  obtain ⟨i,_,_,hsol,_⟩ := ht
  obtain ⟨x,rfl⟩ := hsol T (D.base T) a
  simpa only [zeroScore, show mix {i} (D.base T) (D.base T) = D.base T by
    funext j; simp [mix]] using hm T i hsol x (D.base T)

theorem inv_op (ht : D.Three) {m : D.Op} (hc : ∀ T a b, m T a b = m T b a)
    (hm : D.Singleton m) (T : C) (a : T ⟶ D.S) :
    ∃ b, m T a b = D.zeroScore T := by
  obtain ⟨i,_,_,hsol,_⟩ := (show D.Three from ht)
  obtain ⟨x,rfl⟩ := right_surj ht T i a
  obtain ⟨y,hy⟩ := hsol T x (D.zeroScore T)
  refine ⟨D.eval T (mix {i} y (D.base T)), ?_⟩
  rw [hc, hm T i hsol, hy]


theorem affine_ordered {f : ℝ → ℝ} (hf : StrictMono f)
    (ha : ∀ x y, f (x+y) + f 0 = f x + f y) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b := by
  let g : ℝ →+ ℝ :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self _
      map_add' := fun x y => by
        change f (x + y) - f 0 = (f x - f 0) + (f y - f 0)
        linarith only [ha x y] }
  have hm : Monotone g := fun _ _ h => sub_le_sub (hf.monotone h) le_rfl
  have hc : Continuous g :=
    g.continuous_of_isBounded_nhds_zero (Icc_mem_nhds (neg_one_lt_zero) zero_lt_one)
      (isCompact_Icc.isBounded.subset hm.image_Icc_subset)
  refine ⟨g 1, f 0, sub_pos.mpr (hf zero_lt_one), fun x => ?_⟩
  have h := map_real_smul g hc x 1
  rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm x] at h
  exact sub_eq_iff_eq_add.mp h


/-- The image has no least positive element, so it is dense. Taking the supremum
of each lower cut in the domain fills every point of the real line. -/
theorem onto_real {G : Type} [ConditionallyCompleteLinearOrder G] [DenselyOrdered G]
    [Nontrivial G] [AddCommGroup G] [IsOrderedAddMonoid G]
    (f : G →+o ℝ) (hf : Function.Injective f) : Function.Surjective f := by
  have hm : StrictMono f := (OrderHomClass.monotone f).strictMono_of_injective hf
  have hd : Dense (Set.range f) := by
    change Dense (f.toAddMonoidHom.range : Set ℝ)
    apply AddSubgroup.dense_of_no_min
    · intro h
      obtain ⟨x, hx⟩ := exists_ne (0 : G)
      have hmem : f x ∈ f.toAddMonoidHom.range := ⟨x, rfl⟩
      rw [h, AddSubgroup.mem_bot] at hmem
      exact hx (hf (hmem.trans (map_zero f).symm))
    · rintro ⟨a, ha, hmin⟩
      change a ∈ Set.range f ∧ 0 < a at ha
      obtain ⟨⟨x, rfl⟩, hx⟩ := ha
      obtain ⟨y, hy, hyx⟩ := exists_between (hm.lt_iff_lt.mp
        (show f 0 < f x by rwa [map_zero]))
      exact (hm hyx).not_ge (hmin ⟨⟨y, rfl⟩, by simpa only [map_zero] using hm hy⟩)
  intro a
  let s := {x : G | f x < a}
  obtain ⟨_, ⟨l, rfl⟩, _, hl⟩ := hd.exists_between (sub_lt_self a zero_lt_one)
  obtain ⟨_, ⟨u, rfl⟩, hu, _⟩ := hd.exists_between (lt_add_one a)
  have hn : s.Nonempty := ⟨l, hl⟩
  have hb : BddAbove s := ⟨u, fun _ hx => hm.le_iff_le.mp (le_trans (le_of_lt hx) hu.le)⟩
  refine ⟨sSup s, le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · intro h
    obtain ⟨_, ⟨y, rfl⟩, hy, hy'⟩ := hd.exists_between h
    exact hy'.not_ge (hm.monotone (csSup_le hn (fun _ hx =>
      hm.le_iff_le.mp (le_trans (le_of_lt hx) hy.le))))
  · intro h
    obtain ⟨_, ⟨y, rfl⟩, hy, hy'⟩ := hd.exists_between h
    exact hy.not_ge (hm.monotone (le_csSup hb (show y ∈ s from hy')))


/-- Use an abstract underlying order so that the given group law and
the usual addition on the real target stay distinct. -/
private theorem ordered_scale {G : Type} [ConditionallyCompleteLinearOrder G]
    [DenselyOrdered G] [Nontrivial G] (op : G → G → G) (z : G)
    (hunit : ∀ a, op a z = a) (hcomm : ∀ a b, op a b = op b a)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hinv : ∀ a, ∃ b, op a b = z)
    (hord : ∀ a b c, op a c ≤ op b c ↔ a ≤ b) :
    ∃ u : G → ℝ, Function.Bijective u ∧ (∀ a b, a ≤ b ↔ u a ≤ u b) ∧
      ∀ a b, u (op a b) = u a + u b := by
  let : Add G := ⟨op⟩
  let : Zero G := ⟨z⟩
  let : Neg G := ⟨fun a => (hinv a).choose⟩
  let : AddCommGroup G :=
    { AddGroup.ofRightAxioms hassoc hunit (fun a => (hinv a).choose_spec) with
      add_comm := hcomm }
  have : IsOrderedAddMonoid G := {
    add_le_add_left a b h c := (hord a b c).mpr h }
  have : Archimedean G := by
    constructor
    intro x y hy
    by_contra! h
    let s := Set.range fun n : ℕ => n • y
    have hb : BddAbove s := ⟨x, Set.forall_mem_range.mpr fun n => (h n).le⟩
    have hsub : sSup s ≤ sSup s - y := by
      apply csSup_le (Set.range_nonempty _)
      refine Set.forall_mem_range.mpr fun n => le_sub_iff_add_le.mpr ?_
      exact le_csSup hb ⟨n+1, succ_nsmul y n⟩
    exact (sub_lt_self _ hy).not_ge hsub
  obtain ⟨f,hf⟩ := Archimedean.exists_orderAddMonoidHom_real_injective G
  exact ⟨f, ⟨hf, onto_real f hf⟩,
    fun _ _ => ((OrderHomClass.monotone f).strictMono_of_injective hf).le_iff_le.symm,
    fun a b => map_add f a b⟩

theorem scale {m : D.Op} (hm : D.Represents m) (T : C)
    (hr : ∃ u : (T ⟶ D.S) → ℝ, Function.Bijective u ∧
      ∀ a b, (D.ord T).le a b ↔ u a ≤ u b) :
    ∃ u : (T ⟶ D.S) → ℝ, Function.Bijective u ∧
      (∀ a b, (D.ord T).le a b ↔ u a ≤ u b) ∧
      ∀ a b, u (m T a b) = u a + u b := by
  obtain ⟨u,hu,hord⟩ := hr
  let e := Equiv.ofBijective u hu
  let op := fun x y : ℝ => e (m T (e.symm x) (e.symm y))
  have hle (a b : T ⟶ D.S) : (D.ord T).le a b ↔ e a ≤ e b := hord a b
  obtain ⟨v,hv,hvle,hadd⟩ := ordered_scale op (e (D.zeroScore T))
    (by intro a; simp [op, hm.unit])
    (by intro a b; exact congrArg e (hm.comm T _ _))
    (by intro a b c; simp [op, hm.assoc])
    (by
      intro a
      obtain ⟨b,hb⟩ := hm.inverse T (e.symm a)
      exact ⟨e b, by simp [op, hb]⟩)
    (by
      intro a b c
      unfold op
      rw [← hle, hm.ordered, hle, e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨v ∘ e, hv.comp e.bijective, fun a b => (hle a b).trans (hvle _ _), ?_⟩
  intro a b
  simpa [op] using hadd (e a) (e b)

theorem real_split_sum {m : D.Op} (hm : D.Represents m)
    (T : C) (u : (T ⟶ D.S) → ℝ) (hu : ∀ a b, u (m T a b) = u a + u b)
    (x : D.Profile T) :
    u (D.eval T x) = ∑ i : Fin n, u (D.eval T (mix {i} x (D.base T))) := by
  have aux (s : Finset (Fin n)) :
      u (D.eval T (mix s x (D.base T))) =
        ∑ i ∈ s, u (D.eval T (mix {i} x (D.base T))) := by
    induction s using Finset.induction_on with
    | empty =>
      have h := hu (D.zeroScore T) (D.zeroScore T)
      rw [hm.unit] at h
      rw [Finset.sum_empty, show mix ∅ x (D.base T) = D.base T by funext i; simp [mix]]
      change u (D.zeroScore T) = 0
      linarith
    | @insert i s his ih =>
      have h₁ : mix {i} x (mix s x (D.base T)) = mix (insert i s) x (D.base T) := by
        funext j
        by_cases hj : j = i <;> simp [mix,hj]
      have h₂ : mix {i} (D.base T) (mix s x (D.base T)) = mix s x (D.base T) := by
        funext j
        by_cases hj : j = i <;> simp [mix,hj,his]
      rw [← h₁, ← hm.split, h₂, hu, ih, Finset.sum_insert his]
  simpa only [show mix Finset.univ x (D.base T) = x by funext i; simp [mix]] using
    aux Finset.univ

theorem real_scale_unique (ht : D.Three) {m : D.Op} (hm : D.Represents m)
    (T : C) (u : (T ⟶ D.S) → ℝ) (hu : Function.Bijective u)
    (ho : ∀ a b, (D.ord T).le a b ↔ u a ≤ u b) (ha : ∀ a b, u (m T a b) = u a + u b)
    (v : (T ⟶ D.S) → ℝ) (hv : D.RealScale T v) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, v x = a * u x + b := by
  let e := Equiv.ofBijective u hu
  let f := fun x : ℝ => v (e.symm x)
  have he (x : T ⟶ D.S) : f (u x) = v x := congrArg v (e.symm_apply_apply x)
  have hmono : StrictMono f := by
    intro a b hab
    obtain ⟨x,rfl⟩ := hu.2 a
    obtain ⟨y,rfl⟩ := hu.2 b
    rw [he,he]
    refine lt_iff_le_not_ge.mpr ⟨?_,?_⟩
    · exact (hv.1 x y).mp ((ho x y).mpr hab.le)
    · exact fun h => hab.not_ge ((ho y x).mp ((hv.1 y x).mpr h))
  have hzero := ha (D.zeroScore T) (D.zeroScore T)
  rw [hm.unit] at hzero
  have hz : u (D.zeroScore T) = 0 := by linarith
  have hadd (a b : ℝ) : f (a + b) + f 0 = f a + f b := by
    obtain ⟨x,rfl⟩ := hu.2 a
    obtain ⟨y,rfl⟩ := hu.2 b
    rw [← ha, ← hz, he, he, he, he]
    obtain ⟨i,_,_,hi,_⟩ := (show D.Three from ht)
    obtain ⟨p,rfl⟩ := hi T (D.base T) x
    obtain ⟨q,rfl⟩ := right_surj ht T i y
    rw [hm.split]
    exact hv.2 {i} p q
  obtain ⟨a,b,hp,heq⟩ := affine_ordered hmono hadd
  exact ⟨a,b,hp,fun x => (he x).symm.trans (heq (u x))⟩

end Model

end OMA.S_mo_156881

open OMA.S_mo_156881 OMA.S_mo_156881.Model

theorem OMA.solution : type_of% @OMA.S_mo_156881.main := by
  refine ⟨?_,two⟩
  intro n C _ _ D hi ht
  obtain ⟨m,hc,hm⟩ := singleton_op hi ht
  have hrep : D.Represents m :=
    ⟨nat_op ht hm, unit_op ht hm, hc, assoc_op ht hc hm, inv_op ht hc hm,
      order_op hi ht hm, split_op hi ht hc hm⟩
  refine ⟨⟨m,hrep,?_⟩,?_⟩
  · intro m' hm'
    exact unique_op ht (fun T i _ => hm'.split T {i}) hm
  · intro T hr
    obtain ⟨u,hu,ho,ha⟩ := scale hrep T hr
    refine ⟨u,hu,⟨ho,?_⟩,real_split_sum hrep T u ha,
      real_scale_unique ht hrep T u hu ho ha⟩
    intro s x y
    have hz := ha (D.zeroScore T) (D.zeroScore T)
    rw [hrep.unit] at hz
    rw [← hrep.split, ha]
    linarith

