import OMAStatements.S_wp_borromean_rings

namespace OMA.R_wp_borromean_rings_R1

open OMA.S_wp_borromean_rings Set

def H1 : Prop :=
  let e : ℝ := ((10 : ℝ)^30)⁻¹
  let ρ := 1 - 10*e
  let k : Space := ![0,0,1]
  let d := fun x y : Space => ∑ i, (x i - y i)^2
  let grid := fun x : Space => ∀ i, |x i| ≤ 1 ∧ ∃ m : ℤ, x i = m * (e/100)
  ∃ C : Finset Space,
    (∀ c ∈ C, ∀ i, ∃ m : ℤ, c i = m * (e/20)) ∧
    (∀ c ∈ C, d c 0 ≤ ρ^2 ∧ (10*e)^2 < d c (ρ • k) ∧ (10*e)^2 < d c (-ρ • k)) ∧
    (∀ c ∈ C, ∀ a ∈ C, c ≠ a → (5*e)^2 < d c a) ∧
    ∀ p v : Space, grid p → grid v →
      d p 0 ≤ (ρ + 51*e/100)^2 → (99/100)^2 ≤ d v 0 → d v 0 ≤ (101/100)^2 →
      (∑ i, p i * v i) ≤ 2*e/100 →
      ∃ c ∈ C, ∃ j : ℕ, j < 10^12 ∧ d (p + (40*(j:ℝ)*e) • v) c ≤ (65*e/100)^2

def H2 : Prop :=
  let e : ℝ := ((10 : ℝ)^30)⁻¹
  let ρ := 1 - 10*e
  let β := ρ + e/2
  let k : Space := ![0,0,1]
  let d := fun x y : Space => ∑ i, (x i - y i)^2
  let B := fun (n : ℕ) (f : Space → Space) (r : ℝ) =>
    (fun x => f (e^n • x)) '' {x : Space | d x 0 ≤ r^2}
  let straight := fun (n : ℕ) (G : Space ≃ₜ Space) (f : Space → Space) =>
    ∀ x : Space, d x 0 ≤ 1 → (f (e^n • x) ∈ G '' xyCircle 1 ↔ x 0 = 0 ∧ x 1 = 0)
  ∀ C : Finset Space,
    (∀ c ∈ C, d c 0 ≤ ρ^2 ∧ (10*e)^2 < d c (ρ • k) ∧ (10*e)^2 < d c (-ρ • k)) →
    (∀ c ∈ C, ∀ a ∈ C, c ≠ a → (5*e)^2 < d c a) →
    ∀ (n : ℕ) (G : Space ≃ₜ Space) f, IsRigidMotion f →
    (if n = 0 then f = id ∧ G '' xyCircle 1 =
      {x | x 2 = 0 ∧ max |x 0| |x 1| = 1/10} else straight n G f) →
    ∃ (J : unitInterval → Space ≃ₜ Space) (A : Set (Space → Space)),
      let K := G.trans (J 1)
      Continuous (fun z : unitInterval × Space => J z.1 z.2) ∧
      Continuous (fun z : unitInterval × Space => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ B n f 1 → J t x = x) ∧
      (∀ t, ∀ x ∈ G '' xyCircle 1, J t x ∈ B n f β ∨ J t x = x) ∧
      A.Finite ∧ A.PairwiseDisjoint (fun g => B (n+1) g 1) ∧
      (∀ g ∈ A, IsRigidMotion g ∧ B (n+1) g 1 ⊆ B n f 1 ∧ straight (n+1) K g ∧
        ∀ x ∈ B (n+1) g 1, ∀ y ∈ B (n+1) g 1, dist (K.symm x) (K.symm y) ≤ 32*(1/2 : ℝ)^(n+1)) ∧
      ∀ c ∈ C, ∀ y : Space, d y c ≤ (β*e)^2 → f (e^n • y) ∈ ⋃ g ∈ A, B (n+1) g β

lemma support_mem {S : Set Space} {F : Space ≃ₜ Space}
    (h : ∀ x, x ∉ S → F x = x) {x : Space} (hx : x ∈ S) : F x ∈ S := by
  by_contra hbad
  have he : F x = x := F.injective (h _ hbad)
  exact hbad (he.symm ▸ hx)

lemma symm_of_agree {S : Set Space} {F K : Space ≃ₜ Space}
    (hf : ∀ x, x ∉ S → F x = x) (hk : ∀ x ∈ S, K x = F x)
    {x : Space} (hx : x ∈ S) : K.symm x = F.symm x := by
  have hy : F.symm x ∈ S := by
    by_contra h
    have hh := hf _ h
    rw [F.apply_symm_apply] at hh
    exact h (hh ▸ hx)
  apply K.injective
  rw [K.apply_symm_apply, hk _ hy, F.apply_symm_apply]

-- On disjoint supports, a finite composition agrees with each local
-- isotopy on its own parent, including for points outside the curve.
lemma glue_paths {ι : Type} (B : ι → Set Space)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (J : ι → unitInterval → Space ≃ₜ Space)
    (cf : ∀ i, Continuous (fun z : unitInterval × Space => J i z.1 z.2))
    (ci : ∀ i, Continuous (fun z : unitInterval × Space => (J i z.1).symm z.2))
    (cz : ∀ i x, J i 0 x = x)
    (fix : ∀ i t x, x ∉ B i → J i t x = x) (s : Set ι) (hs : s.Finite) :
    ∃ T : unitInterval → Space ≃ₜ Space,
      Continuous (fun z : unitInterval × Space => T z.1 z.2) ∧
      Continuous (fun z : unitInterval × Space => (T z.1).symm z.2) ∧
      (∀ x, T 0 x = x) ∧
      (∀ t, ∀ i ∈ s, ∀ x ∈ B i, T t x = J i t x) ∧
      (∀ t x, (∀ i ∈ s, x ∉ B i) → T t x = x) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl Space, continuous_snd, continuous_snd, fun _ => rfl,
      fun _ _ h => (notMem_empty _ h).elim, fun _ _ _ => rfl⟩
  | @insert i s hi _ ih =>
    obtain ⟨T, ht, hu, h0, hin, hout⟩ := ih
    refine ⟨fun t => (T t).trans (J i t),
      (cf i).comp (continuous_fst.prodMk ht),
      hu.comp (continuous_fst.prodMk (ci i)), ?_, ?_, ?_⟩
    · intro x
      change J i 0 (T 0 x) = x
      rw [h0, cz]
    · intro t j hj x hx
      change J i t (T t x) = J j t x
      rcases mem_insert_iff.mp hj with rfl | hj
      · rw [hout t x (by
          intro l hl
          exact disjoint_left.mp (hd (by rintro rfl; contradiction)) hx)]
      rw [hin t j hj x hx]
      have hne : j ≠ i := by rintro rfl; contradiction
      exact fix i t _ (disjoint_left.mp (hd hne) (support_mem (fix j t) hx))
    · intro t x h
      change J i t (T t x) = x
      rw [hout t x (fun j hj => h j (mem_insert_of_mem _ hj))]
      exact fix i t x (h i (mem_insert _ _))

set_option maxHeartbeats 1200000 in
lemma extend_stage (hext : H2) :
  let e : ℝ := ((10 : ℝ)^30)⁻¹
  let ρ := 1 - 10*e
  let β := ρ + e/2
  let k : Space := ![0,0,1]
  let d := fun x y : Space => ∑ i, (x i - y i)^2
  let B := fun (n : ℕ) (f : Space → Space) (r : ℝ) =>
    (fun x => f (e^n • x)) '' {x : Space | d x 0 ≤ r^2}
  let V := fun n (A : Set (Space → Space)) => ⋃ f ∈ A, B n f β
  let ok := fun n (G : Space ≃ₜ Space) (A : Set (Space → Space)) =>
    A.Finite ∧ A.PairwiseDisjoint (fun f => B n f 1) ∧
    (∀ f ∈ A, IsRigidMotion f ∧
      ∀ x ∈ B n f 1, ∀ y ∈ B n f 1, dist (G.symm x) (G.symm y) ≤ 32*(1/2 : ℝ)^n) ∧
    (if n = 0 then A = {id} ∧ G '' xyCircle 1 =
      {x | x 2 = 0 ∧ max |x 0| |x 1| = 1/10}
    else ∀ f ∈ A, ∀ x : Space, d x 0 ≤ 1 →
      (f (e^n • x) ∈ G '' xyCircle 1 ↔ x 0 = 0 ∧ x 1 = 0))
  ∀ C : Finset Space,
    (∀ c ∈ C, d c 0 ≤ ρ^2 ∧ (10*e)^2 < d c (ρ • k) ∧ (10*e)^2 < d c (-ρ • k)) →
    (∀ c ∈ C, ∀ a ∈ C, c ≠ a → (5*e)^2 < d c a) →
    ∀ n G A, ok n G A →
    ∃ (J : unitInterval → Space ≃ₜ Space) (A' : Set (Space → Space)),
      Continuous (fun z : unitInterval × Space => J z.1 z.2) ∧
      Continuous (fun z : unitInterval × Space => (J z.1).symm z.2) ∧
      J 0 = G ∧ ok (n+1) (J 1) A' ∧
      (∀ t x, J t x = G x ∨ ∃ f ∈ A, G x ∈ B n f 1 ∧ J t x ∈ B n f 1) ∧
      (∀ t, ∀ x ∈ xyCircle 1, J t x ∈ V n A ∨ J t x = G x) ∧
      ∀ f ∈ A, ∀ c ∈ C, ∀ y : Space, d y c ≤ (β*e)^2 → f (e^n • y) ∈ V (n+1) A' := by
  intro e ρ β k d B V ok C hclear hsep n G A hA
  have hframe (i : A) :
      if n = 0 then i.val = id ∧ G '' xyCircle 1 =
        {x | x 2 = 0 ∧ max |x 0| |x 1| = 1/10}
      else ∀ x : Space, d x 0 ≤ 1 →
        (i.val (e^n • x) ∈ G '' xyCircle 1 ↔ x 0 = 0 ∧ x 1 = 0) := by
    have h := hA.2.2.2
    split
    · rename_i hn
      rw [if_pos hn] at h
      have hi : i.val ∈ ({id} : Set (Space → Space)) := h.1.le i.property
      exact ⟨mem_singleton_iff.mp hi, h.2⟩
    · rename_i hn
      rw [if_neg hn] at h
      exact h i.val i.property
  have localStep := fun i : A =>
    hext C hclear hsep n G i.val (hA.2.2.1 _ i.property).1 (hframe i)
  choose J D h using localStep
  let parent := fun i : A => B n i.val 1
  let child := fun f => B (n+1) f 1
  have dis : Pairwise (fun i j => Disjoint (parent i) (parent j)) := by
    intro i j hij
    exact hA.2.1 i.property j.property (fun h' => hij (Subtype.ext h'))
  have fix (i : A) (t : unitInterval) (x : Space) : x ∉ parent i → J i t x = x :=
    (h i).2.2.2.1 t x
  have : Finite A := hA.1.to_subtype
  obtain ⟨T, cf, ci, cz, agree, off⟩ := glue_paths parent dis J (fun i => (h i).1)
    (fun i => (h i).2.1) (fun i => (h i).2.2.1) fix univ finite_univ
  let Q := fun t => G.trans (T t)
  let A' := ⋃ i, D i
  have childData := fun (i : A) (g : Space → Space) (hg : g ∈ D i) =>
    (h i).2.2.2.2.2.2.2.1 g hg
  have inv (i : A) (g : Space → Space) (hg : g ∈ D i) (x : Space) (hx : x ∈ child g) :
      (Q 1).symm x = (G.trans (J i 1)).symm x := by
    have hmem : x ∈ parent i := (childData i g hg).2.1 hx
    exact congrArg G.symm (symm_of_agree (fix i 1) (agree 1 i (mem_univ _)) hmem)
  refine ⟨Q, A', cf.comp (continuous_fst.prodMk (G.continuous.comp continuous_snd)),
    G.symm.continuous.comp ci, ?_, ?_, ?_, ?_, ?_⟩
  · apply Homeomorph.ext
    intro x
    exact cz _
  · refine ⟨finite_iUnion (fun i => (h i).2.2.2.2.2.1), ?_, ?_, ?_⟩
    · intro g hg j hj hne
      obtain ⟨i, hgi⟩ := mem_iUnion.mp hg
      obtain ⟨l, hjl⟩ := mem_iUnion.mp hj
      by_cases hil : i = l
      · subst l
        exact (h i).2.2.2.2.2.2.1 hgi hjl hne
      exact (dis hil).mono (childData i g hgi).2.1 (childData l j hjl).2.1
    · intro g hg
      obtain ⟨i, hgi⟩ := mem_iUnion.mp hg
      refine ⟨(childData i g hgi).1, ?_⟩
      intro x hx y hy
      rw [inv i g hgi x hx, inv i g hgi y hy]
      exact (childData i g hgi).2.2.2 _ hx _ hy
    · rw [if_neg (Nat.succ_ne_zero n)]
      intro g hg x hx
      obtain ⟨i, hgi⟩ := mem_iUnion.mp hg
      have hchild : g (e^(n+1) • x) ∈ child g :=
        ⟨x, by change d x 0 ≤ 1^2; rw [one_pow]; exact hx, rfl⟩
      have hline : g (e^(n+1) • x) ∈ G.trans (J i 1) '' xyCircle 1 ↔
          x 0 = 0 ∧ x 1 = 0 := (childData i g hgi).2.2.1 x hx
      rw [Homeomorph.image_eq_preimage_symm, mem_preimage] at hline ⊢
      rw [inv i g hgi _ hchild]
      exact hline
  · intro t x
    by_cases hx : ∃ i : A, G x ∈ parent i
    · obtain ⟨i, hi⟩ := hx
      refine Or.inr ⟨i.val, i.property, hi, ?_⟩
      change T t (G x) ∈ parent i
      rw [agree t i (mem_univ _) _ hi]
      exact support_mem (fix i t) hi
    · exact Or.inl (off t _ (fun i _ hi => hx ⟨i, hi⟩))
  · intro t x hx
    by_cases hh : ∃ i : A, G x ∈ parent i
    · obtain ⟨i, hi⟩ := hh
      change T t (G x) ∈ V n A ∨ T t (G x) = G x
      rw [agree t i (mem_univ _) _ hi]
      rcases (h i).2.2.2.2.1 t (G x) (mem_image_of_mem _ hx) with hnear | heq
      · exact Or.inl (mem_iUnion₂.mpr ⟨i.val, i.property, hnear⟩)
      · exact Or.inr heq
    · exact Or.inr (off t _ (fun i _ hi => hh ⟨i, hi⟩))
  · intro f hf c hc y hy
    let i : A := ⟨f, hf⟩
    obtain ⟨g, hg, hy'⟩ := mem_iUnion₂.mp ((h i).2.2.2.2.2.2.2.2 c hc y hy)
    exact mem_iUnion₂.mpr ⟨g, mem_iUnion.mpr ⟨i, hg⟩, hy'⟩

lemma rigid_comp {f g : Space → Space} (hf : IsRigidMotion f) (hg : IsRigidMotion g) :
    IsRigidMotion (fun x => f (g x)) := by
  obtain ⟨A, b, hA, hdA, hF⟩ := hf
  obtain ⟨B, c, hB, hdB, hG⟩ := hg
  refine ⟨A * B, A.mulVec c + b, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA,
      one_mul, hB]
  · rw [Matrix.det_mul, hdA, hdB, one_mul]
  · intro x
    change f (g x) = _
    rw [hF, hG, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

lemma rigid_homeo {f : Space → Space} (hf : IsRigidMotion f) :
    ∃ e : Space ≃ₜ Space, (⇑e = f) ∧ IsRigidMotion e.symm := by
  obtain ⟨A, b, hA, hd, hF⟩ := hf
  have hA' : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  let g : Space → Space := fun y => A.transpose.mulVec (y - b)
  have hl : Function.LeftInverse g f := by
    intro x
    dsimp [g]
    rw [hF, add_sub_cancel_right, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hr : Function.RightInverse g f := by
    intro y
    dsimp [g]
    rw [hF, Matrix.mulVec_mulVec, hA', Matrix.one_mulVec, sub_add_cancel]
  have cf : Continuous f := by
    rw [show f = fun x => A.mulVec x + b from funext hF]
    exact (continuous_const.matrix_mulVec continuous_id).add continuous_const
  have cg : Continuous g :=
    continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
  refine ⟨⟨⟨f, g, hl, hr⟩, cf, cg⟩, rfl, A.transpose, -(A.transpose.mulVec b), ?_, ?_, ?_⟩
  · rwa [Matrix.transpose_transpose]
  · rwa [Matrix.det_transpose]
  · intro x
    change A.transpose.mulVec (x - b) = _
    rw [Matrix.mulVec_sub, sub_eq_add_neg]

lemma point_on_unit : (![1, 0, 0] : Space) ∈ xyCircle 1 := by
  refine ⟨rfl, ?_⟩
  change (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2
  norm_num

-- A parallel translate of the unit circle through each point of U
-- must meet K. In coordinates in which K is round this forces U into z = 0.
lemma hit_open_nonround {K U : Set Space} (ho : IsOpen U) (hn : U.Nonempty)
    (hh : ∀ g, IsRigidMotion g → Disjoint K (g '' xyCircle 1) →
      Disjoint U (g '' xyCircle 1)) : ¬ IsRoundCircle K := by
  rintro ⟨r, f, _, hf, heq⟩
  obtain ⟨e, rfl, _⟩ := rigid_homeo hf
  let p : Space := ![1, 0, 0]
  have flat : ∀ x : Space, e x ∈ U → x 2 = 0 := by
    intro x hx
    let g : Space → Space := fun z => e (z + (x - p))
    have hg : IsRigidMotion g := by
      refine rigid_comp hf ⟨1, x - p, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro z
        rw [Matrix.one_mulVec]
    have hp : e x ∈ g '' xyCircle 1 := by
      refine ⟨p, point_on_unit, ?_⟩
      change e (p + (x - p)) = e x
      rw [add_comm, sub_add_cancel]
    have hd : ¬ Disjoint K (g '' xyCircle 1) :=
      fun h => disjoint_left.mp (hh g hg h) hx hp
    rw [disjoint_left] at hd
    push Not at hd
    obtain ⟨y, hy, z, hz, hzy⟩ := hd
    rw [← heq] at hy
    obtain ⟨w, hw, hwy⟩ := hy
    have hz' : z + (x - p) = w := e.injective (hzy.trans hwy.symm)
    have h2 := congrFun hz' 2
    change z 2 + (x 2 - (0 : ℝ)) = w 2 at h2
    rw [hz.1, hw.1, sub_zero, zero_add] at h2
    exact h2
  obtain ⟨y, hy⟩ := hn
  let a := e.symm y
  have ha : e a ∈ U := by simpa [a]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp (ho.preimage e.continuous) a ha
  let v : Space := fun _ => δ / 2
  have hnear : a + v ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq, Pi.add_apply, add_sub_cancel_left]
    change |δ / 2| < δ
    rw [abs_of_pos (by positivity : 0 < δ / 2)]
    linarith
  have h := flat (a + v) (hb hnear)
  change a 2 + δ / 2 = 0 at h
  linarith [flat a ha]

-- Pull a unit circle back to the coordinates of a parent ball.
lemma scale_circle {x : Space} {r : ℝ} (hx : x ∈ xyCircle r) (a : ℝ) :
    a • x ∈ xyCircle (a * r) := by
  rcases hx with ⟨hz, hxy⟩
  constructor
  · change a * x 2 = 0
    rw [hz, mul_zero]
  · change (a * x 0)^2 + (a * x 1)^2 = _
    rw [mul_pow, mul_pow, ← mul_add, hxy, mul_pow]

lemma scale_pull {a : ℝ} (ha : 0 < a) {f g : Space → Space}
    (hf : IsRigidMotion f) (hg : IsRigidMotion g) :
    ∃ h, IsRigidMotion h ∧
      ∀ x : Space, x ∈ h '' xyCircle a⁻¹ ↔ f (a • x) ∈ g '' xyCircle 1 := by
  obtain ⟨E, rfl, hinv⟩ := rigid_homeo hf
  obtain ⟨A, b, orth, det, heq⟩ := rigid_comp hinv hg
  let h := fun x : Space => A.mulVec x + a⁻¹ • b
  have hm (y : Space) : E (a • h y) = g (a • y) := by
    have he := heq (a • y)
    change E.symm (g (a • y)) = _ at he
    dsimp [h]
    rw [smul_add, smul_inv_smul₀ ha.ne', ← Matrix.mulVec_smul, ← he, E.apply_symm_apply]
  refine ⟨h, ⟨A, a⁻¹ • b, orth, det, fun _ => rfl⟩, ?_⟩
  intro x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨a • y, ?_, (hm y).symm⟩
    simpa only [mul_inv_cancel₀ ha.ne'] using scale_circle hy a
  · rintro ⟨y, hy, hxy⟩
    refine ⟨a⁻¹ • y, ?_, ?_⟩
    · simpa only [mul_one] using scale_circle hy a⁻¹
    have he := hm (a⁻¹ • y)
    rw [smul_inv_smul₀ ha.ne', hxy] at he
    have hh := congrArg (fun z : Space => a⁻¹ • z) (E.injective he)
    simpa only [inv_smul_smul₀ ha.ne'] using hh

lemma rigid_size {f : Space → Space} (hf : IsRigidMotion f) (x : Space) :
    (∑ i, (f x i - f 0 i)^2) = ∑ i, (x i)^2 := by
  obtain ⟨A, b, orth, _, he⟩ := hf
  have hd : dotProduct (A.mulVec x) (A.mulVec x) = dotProduct x x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      orth, Matrix.one_mulVec]
  simp only [he, Matrix.mulVec_zero, Pi.add_apply, Pi.zero_apply, zero_add,
    add_sub_cancel_right, pow_two]
  exact hd

lemma dist_le_of_sq {x y : Space} {r : ℝ} (hr : 0 ≤ r)
    (hs : (∑ i, (x i - y i)^2) ≤ r^2) : dist x y ≤ r := by
  rw [dist_pi_le_iff hr]
  intro i
  rw [Real.dist_eq, ← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
  exact le_trans (Finset.single_le_sum (f := fun j => (x j - y j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hs

lemma unit_compact : IsCompact (xyCircle 1) := by
  have hcl : IsClosed (xyCircle 1) :=
    (isClosed_eq (continuous_apply 2) continuous_const).inter
      (isClosed_eq (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
        continuous_const)
  refine (isCompact_closedBall (0 : Space) 1).of_isClosed_subset hcl ?_
  rintro x ⟨hz, hxy⟩
  apply dist_le_of_sq zero_le_one
  simp only [Fin.sum_univ_three, Pi.zero_apply, sub_zero, hz, zero_pow (by decide : 2 ≠ 0),
    add_zero, hxy, le_refl]

lemma core_near {f : Space → Space} (hf : IsRigidMotion f) {a β : ℝ} (ha : 0 ≤ a)
    (hb : β^2 ≤ 1) {x : Space} (hx : (∑ i, (x i - (0 : Space) i)^2) ≤ β^2) :
    dist (f (a • x)) (f 0) ≤ a := by
  apply dist_le_of_sq ha
  rw [rigid_size hf]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  simp only [Pi.zero_apply, sub_zero] at hx
  exact mul_le_of_le_one_right (sq_nonneg _) (hx.trans hb)

lemma advance {e β : ℝ} (he : 0 < e) (he' : e ≤ 1) (C : Finset Space)
    (hit : ∀ r : ℝ, 1 ≤ r → ∀ g, IsRigidMotion g →
      (∃ x ∈ g '' xyCircle r, (∑ i, (x i - (0 : Space) i)^2) ≤ β^2) →
      ∃ c ∈ C, ∃ y ∈ g '' xyCircle r, (∑ i, (y i - c i)^2) ≤ (β * e)^2)
    (A : ℕ → Set (Space → Space)) (V : ℕ → Set Space)
    (hv : ∀ n : ℕ, V n =
      ⋃ f ∈ A n, (fun x => f (e^n • x)) '' {x : Space | (∑ i, (x i - (0 : Space) i)^2) ≤ β^2})
    (hstep : ∀ n : ℕ, ∀ f ∈ A n, IsRigidMotion f ∧
      ∀ c ∈ C, ∀ y : Space, (∑ i, (y i - c i)^2) ≤ (β * e)^2 → f (e^n • y) ∈ V (n+1))
    {g : Space → Space} (hg : IsRigidMotion g) (n : ℕ) :
    (V n ∩ g '' xyCircle 1).Nonempty → (V (n+1) ∩ g '' xyCircle 1).Nonempty := by
  rintro ⟨x, hx, hxg⟩
  rw [hv, mem_iUnion₂] at hx
  obtain ⟨f, hfa, z, hz, rfl⟩ := hx
  obtain ⟨hf, hc⟩ := hstep n f hfa
  have hp := pow_pos he n
  obtain ⟨h, hh, heq⟩ := scale_pull hp hf hg
  have hr : 1 ≤ (e^n)⁻¹ := (one_le_inv₀ hp).mpr (pow_le_one₀ he.le he')
  obtain ⟨c, hcC, y, hy, hd⟩ := hit _ hr h hh ⟨z, (heq z).mpr hxg, hz⟩
  exact ⟨_, hc c hcC y hd, (heq y).mp hy⟩

-- Euclidean estimates expressed on the three coordinates.
lemma dot_bound {x y : Space} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : (∑ i, (x i)^2) ≤ a^2) (hy : (∑ i, (y i)^2) ≤ b^2) :
    (∑ i, x i * y i) ≤ a*b := by
  have h : 0 ≤ ∑ i, (b * x i - a * y i)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < 2 * a * b by positivity)
  simp only [Fin.sum_univ_three] at h hx hy ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hx (sq_nonneg b),
    mul_le_mul_of_nonneg_left hy (sq_nonneg a)]

lemma tri_bound {x y z : Space} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : (∑ i, (x i - y i)^2) ≤ a^2) (hy : (∑ i, (y i - z i)^2) ≤ b^2) :
    (∑ i, (x i - z i)^2) ≤ (a+b)^2 := by
  have h := dot_bound (x := x-y) (y := y-z) ha hb hx hy
  simp only [Fin.sum_univ_three, Pi.sub_apply] at h hx hy ⊢
  linarith

lemma rounding (x : Space) (hx : (∑ i, (x i - (0 : Space) i)^2) ≤ 1) :
    let e : ℝ := ((10 : ℝ)^30)⁻¹
    ∃ p : Space, (∀ i, |p i| ≤ 1 ∧ ∃ m : ℤ, p i = m * (e/100)) ∧
      (∑ i, (p i - x i)^2) ≤ (e/100)^2 := by
  intro e
  have he : 0 < e := by dsimp [e]; positivity
  let L : ℤ := 10^32
  have hl : (L : ℝ) * (e/100) = 1 := by norm_num [L, e]
  have hL : (0 : ℝ) < L := by norm_num [L]
  let m := fun i => ⌊(L : ℝ) * x i + 1/2⌋
  let p : Space := fun i => (m i : ℝ) * (e/100)
  have hm (i) : (m i : ℝ) ≤ L * x i + 1/2 ∧ L * x i + 1/2 < (m i : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  refine ⟨p, ?_, ?_⟩
  · intro i
    refine ⟨?_, m i, rfl⟩
    have hi := (dist_pi_le_iff zero_le_one).mp
      (dist_le_of_sq (x := x) (y := 0) zero_le_one (by simpa using hx)) i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_le] at hi
    have h1 := mul_le_mul_of_nonneg_left hi.1 hL.le
    have h2 := mul_le_mul_of_nonneg_left hi.2 hL.le
    have h3 : -L ≤ m i := by
      by_contra! ha
      have hb : (m i : ℝ) + 1 ≤ -(L : ℝ) := by exact_mod_cast (show m i + 1 ≤ -L by omega)
      have hlt := ((hm i).2.trans_le hb)
      rw [mul_neg_one] at h1
      exact (not_lt.mpr (h1.trans (le_add_of_nonneg_right (by norm_num)))) hlt
    have h4 : m i ≤ L := by
      by_contra! ha
      have hb : (L : ℝ) + 1 ≤ (m i : ℝ) := by exact_mod_cast (show L + 1 ≤ m i by omega)
      rw [mul_one] at h2
      have hlt : (L:ℝ) * x i + 1/2 < (L:ℝ) + 1 := add_lt_add_of_le_of_lt h2 (by norm_num)
      exact (not_lt.mpr (hb.trans (hm i).1)) hlt
    have lo : -(L : ℝ) ≤ (m i : ℝ) := by exact_mod_cast h3
    have up : (m i : ℝ) ≤ (L : ℝ) := by exact_mod_cast h4
    apply abs_le.mpr
    dsimp only [p]
    constructor
    · linarith [mul_le_mul_of_nonneg_right lo (show 0 ≤ e/100 by positivity)]
    · exact (mul_le_mul_of_nonneg_right up (by positivity)).trans hl.le
  · have hi (i) : (p i - x i)^2 ≤ (e/200)^2 := by
      have h1 := mul_le_mul_of_nonneg_right (hm i).1 (show 0 ≤ e/100 by positivity)
      have h2 := mul_lt_mul_of_pos_right (hm i).2 (show 0 < e/100 by positivity)
      have h3 := congrArg (fun w : ℝ => w * x i) hl
      dsimp only [p]
      rw [sq_le_sq, abs_of_pos (show 0 < e/200 by positivity), abs_le]
      constructor <;> linarith
    rw [Fin.sum_univ_three]
    linarith [hi 0, hi 1, hi 2, sq_nonneg e]

lemma choose_tangent {r : ℝ} (hr : 1 ≤ r) {x : Space} (hx : x ∈ xyCircle r)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Space) :
    ∃ w : Space, w 2 = 0 ∧ (w 0)^2 + (w 1)^2 = 1 ∧
      x 0 * w 0 + x 1 * w 1 = 0 ∧ (∑ i, p i * A.mulVec w i) ≤ 0 := by
  let w : Space := ![-x 1 / r, x 0 / r, 0]
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h : (w 0)^2 + (w 1)^2 = 1 := by
    change (-x 1 / r)^2 + (x 0 / r)^2 = 1
    field_simp
    linarith [hx.2]
  have h' : x 0 * w 0 + x 1 * w 1 = 0 := by
    change x 0 * (-x 1 / r) + x 1 * (x 0 / r) = 0
    ring
  rcases le_total (∑ i, p i * A.mulVec w i) 0 with l | l
  · exact ⟨w, rfl, h, h', l⟩
  · refine ⟨-w, neg_zero, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, neg_sq, h]
    · simp only [Pi.neg_apply, mul_neg, ← neg_add, h', neg_zero]
    · simp only [Matrix.mulVec_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
        neg_nonpos, l]

-- A rational parametrization with the prescribed unit tangent.
set_option maxHeartbeats 600000 in
lemma tangent_error {r : ℝ} (hr : 1 ≤ r) {x : Space} (hx : x ∈ xyCircle r)
    {w : Space} (hw : w 2 = 0) (hw1 : (w 0)^2 + (w 1)^2 = 1)
    (hwx : x 0 * w 0 + x 1 * w 1 = 0) (t : ℝ) :
    ∃ z ∈ xyCircle r, (∑ i, (z i - (x + t • w) i)^2) ≤ (t^2/2)^2 := by
  have lin (a b : ℝ) :
      (a*x 0+b*w 0)^2 + (a*x 1+b*w 1)^2 = a^2*r^2+b^2 := by
    linarith only [congrArg (fun s : ℝ => a^2*s) hx.2,
      congrArg (fun s : ℝ => b^2*s) hw1, congrArg (fun s : ℝ => 2*a*b*s) hwx]
  let d := 4*r^2 + t^2
  have hd : 4 ≤ d := by dsimp [d]; nlinarith [sq_nonneg t]
  have hd' : 0 < d := by linarith
  let a := (4*r^2-t^2)/d
  let b := (4*r^2*t)/d
  let z := a • x + b • w
  have hz : z 2 = 0 := by simp [z, hx.1, hw]
  have he : a^2*r^2+b^2 = r^2 := by
    dsimp only [a, b]
    field_simp
    unfold d
    ring
  refine ⟨z, ⟨hz, (lin a b).trans he⟩, ?_⟩
  have h (i : Fin 3) :
      z i - (x + t • w) i = (a-1)*x i + (b-t)*w i := by
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Fin.sum_univ_three, h 0, h 1, lin, hz]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, hx.1, mul_zero, add_zero,
    sub_zero, zero_pow (by decide : 2 ≠ 0)]
  have err : (a-1)^2*r^2 + (b-t)^2 = t^4/d := by
    dsimp only [a, b]
    field_simp
    unfold d
    ring
  rw [err, div_le_iff₀ hd']
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ t^4 by positivity)]

set_option maxHeartbeats 800000 in
lemma grid_pair (p v : Space) :
    let e : ℝ := ((10 : ℝ)^30)⁻¹
    let ρ := 1 - 10*e
    let β := ρ + e/2
    let d := fun x y : Space => ∑ i, (x i - y i)^2
    let grid := fun x : Space => ∀ i, |x i| ≤ 1 ∧ ∃ m : ℤ, x i = m * (e/100)
    d p 0 ≤ β^2 → d v 0 = 1 → (∑ i, p i * v i) ≤ 0 →
    ∃ a b : Space, grid a ∧ grid b ∧ d a 0 ≤ (ρ+51*e/100)^2 ∧
      (99/100)^2 ≤ d b 0 ∧ d b 0 ≤ (101/100)^2 ∧ (∑ i, a i*b i) ≤ 2*e/100 ∧
      d a p ≤ (e/100)^2 ∧ d b v ≤ (e/100)^2 := by
  intro e ρ β d grid hp hv hd
  have he : 0 < e := by dsimp [e]; positivity
  have hβ : 0 < β := by norm_num [β, ρ, e]
  have hβ' : β^2 ≤ 1 := by norm_num [β, ρ, e]
  obtain ⟨a, ha, hap⟩ := rounding p (hp.trans hβ')
  obtain ⟨b, hb, hbv⟩ := rounding v hv.le
  have h0 : 0 < e/100 := by positivity
  have h1 : d a 0 ≤ (ρ+51*e/100)^2 := by
    have h := tri_bound (x := a) (y := p) (z := 0) h0 hβ hap hp
    rw [show e/100 + β = ρ + 51*e/100 by dsimp [β]; ring] at h
    exact h
  have h2 : (99/100)^2 ≤ d b 0 := by
    by_contra! h
    have hvb : d v b ≤ (e/100)^2 := by
      have h' : d v b = d b v := Finset.sum_congr rfl (fun i _ => by
        ring)
      rw [h']
      exact hbv
    have h' : d v 0 ≤ (e/100 + 99/100)^2 := tri_bound (x := v) (y := b) (z := 0)
      h0 (by norm_num : (0 : ℝ) < 99/100) hvb h.le
    rw [hv] at h'
    norm_num [e] at h'
  have h3 : d b 0 ≤ (101/100)^2 := by
    have h' : d b 0 ≤ (e/100 + 1)^2 :=
      tri_bound (x := b) (y := v) (z := 0) h0 zero_lt_one hbv (by rw [one_pow]; exact hv.le)
    exact h'.trans (by norm_num [e])
  refine ⟨a, b, ha, hb, h1, h2, h3, ?_, hap, hbv⟩
  have hv' : (∑ i, (v i)^2) ≤ (1 : ℝ)^2 := by simpa [d] using hv.le
  have ha' : (∑ i, (a i)^2) ≤ (1 : ℝ)^2 := by
    have h : d a 0 ≤ 1 := h1.trans (by norm_num [ρ, e])
    simpa [d] using h
  have h4 := dot_bound (x := a-p) (y := v) h0 zero_lt_one hap hv'
  have h5 := dot_bound (x := a) (y := b-v) zero_lt_one h0 ha' hbv
  simp only [Pi.sub_apply, Fin.sum_univ_three] at hd h4 h5 ⊢
  linarith

lemma sample_error {p v a b : Space} {e : ℝ} (he : 0 < e)
    (ha : (∑ i, (a i - p i)^2) ≤ (e/100)^2)
    (hb : (∑ i, (b i - v i)^2) ≤ (e/100)^2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ i, ((p + t • v) i - (a + t • b) i)^2) ≤ (e/100 + e/100)^2 := by
  have hr : 0 < e/100 := by positivity
  apply tri_bound (y := a + t • v) hr hr
  · refine le_trans (le_of_eq ?_) ha
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [Pi.add_apply]
    ring
  · have h : (∑ i, ((a + t • v) i - (a + t • b) i)^2) =
        t^2 * ∑ i, (b i - v i)^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (pow_le_one₀ ht ht')).trans hb

lemma orth_sq (A : Matrix (Fin 3) (Fin 3) ℝ) (ho : A.transpose * A = 1) (x : Space) :
    (∑ i, (A.mulVec x i)^2) = ∑ i, (x i)^2 := by
  simp only [pow_two]
  change dotProduct (A.mulVec x) (A.mulVec x) = dotProduct x x
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    ho, Matrix.one_mulVec]

lemma time_bound (j : ℕ) (hj : j < 10^12) :
    let e : ℝ := ((10 : ℝ)^30)⁻¹
    let t := 40 * (j:ℝ) * e
    0 ≤ t ∧ t ≤ 1 ∧ t^2/2 ≤ e/100 := by
  intro e t
  have hj' : (j : ℝ) ≤ 10^12 := by exact_mod_cast hj.le
  have he : 0 < e := by unfold e; positivity
  have ht : t ≤ 40*(10:ℝ)^12*e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' (by norm_num)) he.le
  have ht0 : 0 ≤ t := by unfold t; positivity
  refine ⟨ht0, ht.trans (by norm_num [e]), ?_⟩
  have hpow := pow_le_pow_left₀ ht0 ht 2
  exact (div_le_div_of_nonneg_right hpow (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [e])

-- The finite tests in the unit parent suffice for entire rigid circles.
set_option maxHeartbeats 900000 in
lemma arrangement (h : H1) :
  let e : ℝ := ((10 : ℝ) ^ 30)⁻¹
  let ρ := 1 - 10 * e
  let β := ρ + e / 2
  let k : Space := ![0, 0, 1]
  let d := fun x y : Space => ∑ i, (x i - y i)^2
  ∃ C : Finset Space,
    (∀ c ∈ C, d c 0 ≤ ρ^2 ∧ (10*e)^2 < d c (ρ • k) ∧ (10*e)^2 < d c (-ρ • k)) ∧
    (∀ c ∈ C, ∀ a ∈ C, c ≠ a → (5*e)^2 < d c a) ∧
    ∀ r : ℝ, 1 ≤ r → ∀ g, IsRigidMotion g →
      (∃ x ∈ g '' xyCircle r, d x 0 ≤ β^2) →
      ∃ c ∈ C, ∃ y ∈ g '' xyCircle r, d y c ≤ (β * e)^2 := by
  intro e ρ β k d
  obtain ⟨C, _, hC, hsep, hit⟩ := h
  refine ⟨C, hC, hsep, ?_⟩
  rintro r hr g ⟨A, u, ho, _, heq⟩ ⟨p, ⟨x, hx, hxp⟩, hp⟩
  obtain ⟨w, hw, hw1, hwx, hin⟩ := choose_tangent hr hx A p
  let v := A.mulVec w
  have hv : d v 0 = 1 := by
    simp only [d, v, Pi.zero_apply, sub_zero]
    rw [orth_sq A ho]
    simp only [Fin.sum_univ_three, hw,
      zero_pow (by decide : 2 ≠ 0), add_zero, hw1]
  obtain ⟨a, b, ha, hb, hap, hblo, hbhi, hd, hpa, hvb⟩ :=
    grid_pair p v hp hv hin
  obtain ⟨c, hc, j, hj, hclose⟩ := hit a b ha hb hap hblo hbhi hd
  let t := 40 * (j : ℝ) * e
  obtain ⟨ht0, ht1, ht2⟩ := time_bound j hj
  obtain ⟨z, hz, herr⟩ := tangent_error hr hx hw hw1 hwx t
  have he : 0 < e := by dsimp [e]; positivity
  have small : d (g z) (p + t • v) ≤ (e/100)^2 := by
    have hid : g z - (p + t • v) = A.mulVec (z - (x + t • w)) := by
      rw [← hxp, heq, heq, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
      change A.mulVec z + u - (A.mulVec x + u + t • A.mulVec w) = _
      abel
    change (∑ i, ((g z - (p + t • v)) i)^2) ≤ _
    rw [hid, orth_sq A ho]
    exact herr.trans (pow_le_pow_left₀ (by positivity) ht2 2)
  have hsample : d (p + t • v) (a + t • b) ≤ (e/100 + e/100)^2 :=
    sample_error he hpa hvb ht0 ht1
  have hadd : d (g z) (a + t • b) ≤ (e/100 + (e/100 + e/100))^2 :=
    tri_bound (x := g z) (y := p + t • v) (z := a + t • b)
      (by positivity : 0 < e/100) (by positivity : 0 < e/100 + e/100) small hsample
  refine ⟨c, hc, g z, mem_image_of_mem _ hz, ?_⟩
  have hfinal : d (g z) c ≤ (e/100 + (e/100 + e/100) + 65*e/100)^2 :=
    tri_bound (x := g z) (y := a + t • b) (z := c)
      (by positivity : 0 < e/100 + (e/100 + e/100))
      (by positivity : 0 < 65*e/100) hadd hclose
  exact hfinal.trans (by norm_num [β, ρ, e])

lemma build_seq {X : Type} (good : ℕ → X → Prop) (step : ℕ → X → X → Prop) (a : X)
    (ha : good 0 a)
    (ext : ∀ n x, good n x → ∃ y, good (n+1) y ∧ step n x y) :
    ∃ q : ℕ → X, q 0 = a ∧ ∀ n, good n (q n) ∧ step n (q n) (q (n+1)) := by
  have hs : ∀ n (x : {x // good n x}), ∃ y : {y // good (n+1) y}, step n x.val y.val := by
    intro n x
    obtain ⟨y, hy, h⟩ := ext n x.val x.property
    exact ⟨⟨y, hy⟩, h⟩
  choose nxt hnext using hs
  let q : ∀ n, {x // good n x} := Nat.rec (motive := fun n => {x // good n x}) ⟨a, ha⟩ nxt
  exact ⟨fun n => (q n).val, rfl, fun n => ⟨(q n).property, hnext n (q n)⟩⟩

lemma reschedule (a b : ℝ) (hab : a < b) :
    ∃ u : unitInterval → unitInterval, Continuous u ∧
      (∀ t : unitInterval, t.val ≤ a → u t = 0) ∧
      (∀ t : unitInterval, b ≤ t.val → u t = 1) := by
  let f := fun t : unitInterval => max 0 (min 1 ((t.val - a) / (b - a)))
  have hf (t : unitInterval) : f t ∈ unitInterval :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun t => ⟨f t, hf t⟩, ?_, ?_, ?_⟩
  · have h : Continuous f := by unfold f; fun_prop
    exact h.subtype_mk _
  · intro t ht
    apply Subtype.ext
    change max 0 (min 1 ((t.val - a) / (b - a))) = 0
    exact max_eq_left (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le)))
  · intro t ht
    apply Subtype.ext
    change max 0 (min 1 ((t.val - a) / (b - a))) = 1
    rw [min_eq_left ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub ht le_rfl)),
      max_eq_right zero_le_one]

lemma append_path (P J : unitInterval → Space ≃ₜ Space)
    (a b : ℝ) (hab : a < b) (hb : b ≤ 1)
    (cf : Continuous (fun z : unitInterval × Space => P z.1 z.2))
    (ci : Continuous (fun z : unitInterval × Space => (P z.1).symm z.2))
    (cj : Continuous (fun z : unitInterval × Space => J z.1 z.2))
    (ck : Continuous (fun z : unitInterval × Space => (J z.1).symm z.2))
    (hp : ∀ t : unitInterval, a ≤ t.val → P t = P 1) (hj : J 0 = P 1) :
    ∃ Q : unitInterval → (Space ≃ₜ Space),
      Continuous (fun z : unitInterval × Space => Q z.1 z.2) ∧
      Continuous (fun z : unitInterval × Space => (Q z.1).symm z.2) ∧
      Q 1 = J 1 ∧ (∀ t : unitInterval, b ≤ t.val → Q t = Q 1) ∧
      (∀ t : unitInterval, t.val ≤ a → Q t = P t) ∧
      (∀ t : unitInterval, a ≤ t.val → ∃ u, Q t = J u) := by
  obtain ⟨u, cu, u0, u1⟩ := reschedule a b hab
  let Q := fun t : unitInterval => if t.val ≤ a then P t else J (u t)
  have he (t : unitInterval) (ht : t.val = a) : P t = J (u t) := by
    rw [hp t ht.ge, u0 t ht.le, hj]
  have h1 (t : unitInterval) (ht : b ≤ t.val) : Q t = J 1 := by
    simp only [Q, if_neg (not_le.mpr (hab.trans_le ht)), u1 t ht]
  have c : Continuous (fun z : unitInterval × Space => (u z.1, z.2)) :=
    (cu.comp continuous_fst).prodMk continuous_snd
  refine ⟨Q, ?_, ?_, h1 1 hb, fun t ht => (h1 t ht).trans (h1 1 hb).symm,
    fun t ht => if_pos ht, ?_⟩
  · have h := cf.if_le (cj.comp c) continuous_fst.subtype_val (continuous_const (y := a))
      (fun z hz => congrArg (fun k : Space ≃ₜ Space => k z.2) (he z.1 hz))
    convert h using 1
    funext z
    dsimp only [Q, Function.comp_def]
    split <;> rfl
  · have h := ci.if_le (ck.comp c) continuous_fst.subtype_val (continuous_const (y := a))
      (fun z hz => congrArg (fun k : Space ≃ₜ Space => k.symm z.2) (he z.1 hz))
    convert h using 1
    funext z
    dsimp only [Q, Function.comp_def]
    split <;> rfl
  · intro t ht
    refine ⟨u t, ?_⟩
    unfold Q
    split
    · exact he t (le_antisymm (by assumption) ht)
    · rfl

lemma displacement {e : ℝ} (he : 0 < e) (he' : e ≤ 1/2) (n : ℕ)
    (A : Set (Space → Space)) (G J : Space ≃ₜ Space) :
    let B := fun f : Space → Space => (fun x => f (e^n • x)) ''
      {x : Space | (∑ i, (x i - (0 : Space) i)^2) ≤ (1 : ℝ)^2}
    (∀ f ∈ A, IsRigidMotion f ∧
      ∀ x ∈ B f, ∀ y ∈ B f, dist (G.symm x) (G.symm y) ≤ 32*(1/2 : ℝ)^n) →
    (∀ x, J x = G x ∨ ∃ f ∈ A, G x ∈ B f ∧ J x ∈ B f) →
    ∀ x, dist (G x) (J x) ≤ 32*(1/2 : ℝ)^n ∧ dist (G.symm x) (J.symm x) ≤ 32*(1/2 : ℝ)^n := by
  intro B hA hJ x
  have near (f : Space → Space) (hf : f ∈ A) (y : Space) (hy : y ∈ B f) :
      dist y (f 0) ≤ (1/2 : ℝ)^n := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact (core_near (hA f hf).1 (pow_pos he n).le (β := 1) (by norm_num) hz).trans
      (pow_le_pow_left₀ he.le he' n)
  constructor
  · rcases hJ x with h | ⟨f, hf, h1, h2⟩
    · rw [h, dist_self]
      positivity
    have h := dist_triangle (G x) (f 0) (J x)
    rw [dist_comm (f 0)] at h
    linarith [near f hf _ h1, near f hf _ h2, show 0 ≤ (1/2 : ℝ)^n by positivity]
  · rcases hJ (J.symm x) with h | ⟨f, hf, h1, h2⟩
    · rw [J.apply_symm_apply] at h
      have heq := congrArg G.symm h
      rw [G.symm_apply_apply] at heq
      rw [heq, dist_self]
      positivity
    · rw [J.apply_symm_apply] at h2
      have h := (hA f hf).2 _ h2 _ h1
      rwa [G.symm_apply_apply] at h

lemma small_square {β : ℝ} (hb : 3 * (1/4 : ℝ)^2 ≤ β^2) :
    {x : Space | x 2 = 0 ∧ max |x 0| |x 1| = 1/10} ⊆ Metric.ball 0 (1/4) ∧
    Metric.ball (0 : Space) (1/4) ⊆ {x : Space | (∑ i, (x i - (0 : Space) i)^2) ≤ β^2} := by
  constructor
  · rintro x ⟨hz, hx⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1/4)]
    intro i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    have h := max_le_iff.mp hx.le
    fin_cases i
    · exact h.1.trans_lt (by norm_num)
    · exact h.2.trans_lt (by norm_num)
    · change |x 2| < 1/4
      rw [hz, abs_zero]
      norm_num
  · intro x hx
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1/4)] at hx
    have h (i : Fin 3) : (x i - (0 : Space) i)^2 ≤ (1/4 : ℝ)^2 := by
      rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1/4), ← Real.dist_eq]
      exact (hx i).le
    change (∑ i, (x i - (0 : Space) i)^2) ≤ β^2
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]

lemma radial_cont (u : unitInterval × Space → ℝ)
    (hc : ∀ z, z.2 ≠ 0 → ContinuousAt u z)
    (hb : ∀ z, z.2 ≠ 0 → |u z| ≤ 10) :
    Continuous (fun z => u z • z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.2 = 0
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε/10, by positivity, ?_⟩
    intro w hw
    rw [Prod.dist_eq] at hw
    have h := (max_lt_iff.mp hw).2
    rw [hz, dist_zero_right] at h
    change dist (u w • w.2) (u z • z.2) < ε
    rw [hz, smul_zero, dist_zero_right, norm_smul, Real.norm_eq_abs]
    by_cases h0 : w.2 = 0
    · simpa [h0] using hε
    exact (mul_le_mul_of_nonneg_right (hb w h0) (norm_nonneg _)).trans_lt (by linarith)
  · exact (hc z hz).smul continuous_snd.continuousAt

lemma norm_plane (x : Space) (hx : x 2 = 0) : ‖x‖ = max |x 0| |x 1| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
    · change |x 2| ≤ _
      rw [hx, abs_zero]
      exact (abs_nonneg _).trans (le_max_left _ _)
  · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)

lemma length_bounds (x : Space) :
    ‖x‖ ≤ Real.sqrt (∑ i, (x i)^2) ∧ Real.sqrt (∑ i, (x i)^2) ≤ 10 * ‖x‖ := by
  constructor
  · rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg (by
      intro j _
      exact sq_nonneg _)), sq_abs]
    exact Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  · have h (i : Fin 3) : (x i)^2 ≤ ‖x‖^2 := by
      rw [sq_le_sq, abs_of_nonneg (norm_nonneg x)]
      exact norm_le_pi_norm x i
    rw [Real.sqrt_le_iff, Fin.sum_univ_three]
    exact ⟨by positivity, by nlinarith [h 0, h 1, h 2, sq_nonneg ‖x‖]⟩

-- The scale depends only on the direction. Its uniform bounds handle
-- continuity at the origin for both directions of the homeomorphism.
set_option maxHeartbeats 800000 in
lemma start_square :
  let S : Set Space := {x | x 2 = 0 ∧ max |x 0| |x 1| = 1/10}
  ∃ J : unitInterval → Space ≃ₜ Space,
    Continuous (fun z : unitInterval × Space => J z.1 z.2) ∧
    Continuous (fun z : unitInterval × Space => (J z.1).symm z.2) ∧
    (∀ x, J 0 x = x) ∧ J 1 '' xyCircle 1 = S ∧
    ∀ x y : Space, (∑ i, (x i)^2) ≤ 1 → (∑ i, (y i)^2) ≤ 1 →
      dist ((J 1).symm x) ((J 1).symm y) ≤ 32 := by
  intro S
  let q := fun x : Space => Real.sqrt (∑ i, (x i)^2)
  have hq (x : Space) : ‖x‖ ≤ q x ∧ q x ≤ 10 * ‖x‖ := length_bounds x
  have qhom (x : Space) {r : ℝ} (hr : 0 < r) : q (r • x) = r * q x := by
    simp only [q, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  let u := fun z : unitInterval × Space =>
    1 - z.1.val + z.1.val * (q z.2 / (10 * ‖z.2‖))
  have bounds (t : unitInterval) (x : Space) (hx : x ≠ 0) :
      1/10 ≤ u (t, x) ∧ u (t, x) ≤ 1 := by
    have hpos : 0 < 10 * ‖x‖ := by positivity
    have l : 1/10 ≤ q x / (10 * ‖x‖) :=
      (le_div_iff₀ hpos).mpr (by linarith [(hq x).1])
    have r : q x / (10 * ‖x‖) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith [(hq x).2])
    dsimp only [u]
    constructor <;> nlinarith [t.property.1, t.property.2]
  have pos (t : unitInterval) (x : Space) (hx : x ≠ 0) : 0 < u (t, x) :=
    lt_of_lt_of_le (by norm_num) (bounds t x hx).1
  have hom (t : unitInterval) (x : Space) {r : ℝ} (hr : 0 < r) :
      u (t, r • x) = u (t, x) := by
    simp only [u, qhom x hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [show 10 * (r * ‖x‖) = r * (10 * ‖x‖) by ring, mul_div_mul_left _ _ hr.ne']
  have cq : Continuous q := by unfold q; fun_prop
  have cu (z : unitInterval × Space) (hz : z.2 ≠ 0) : ContinuousAt u z := by
    have hne : 10 * ‖z.2‖ ≠ 0 := by positivity
    unfold u
    fun_prop (disch := assumption)
  have b (z : unitInterval × Space) (hz : z.2 ≠ 0) : |u z| ≤ 10 := by
    rw [abs_of_pos (pos _ _ hz)]
    exact (bounds _ _ hz).2.trans (by norm_num)
  have bi (z : unitInterval × Space) (hz : z.2 ≠ 0) : |(u z)⁻¹| ≤ 10 := by
    rw [abs_of_pos (inv_pos.mpr (pos _ _ hz)), inv_le_iff_one_le_mul₀ (pos _ _ hz)]
    linarith [(bounds z.1 z.2 hz).1]
  have c := radial_cont u cu b
  have ci := radial_cont (fun z => (u z)⁻¹)
    (fun z hz => (cu z hz).inv₀ (pos _ _ hz).ne') bi
  let J : unitInterval → Space ≃ₜ Space := fun t =>
    { toFun := fun x => u (t, x) • x
      invFun := fun x => (u (t, x))⁻¹ • x
      left_inv := by
        intro x
        by_cases hx : x = 0
        · simp [hx]
        dsimp only
        rw [hom _ _ (pos t x hx), inv_smul_smul₀ (pos t x hx).ne']
      right_inv := by
        intro x
        by_cases hx : x = 0
        · simp [hx]
        dsimp only
        rw [hom _ _ (inv_pos.mpr (pos t x hx)), smul_inv_smul₀ (pos t x hx).ne']
      continuous_toFun := c.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  refine ⟨J, c, ci, ?_, ?_, ?_⟩
  · intro x
    change u (0, x) • x = x
    simp [u]
  · have scaled (x : Space) : ‖J 1 x‖ = q x / 10 := by
      by_cases hx : x = 0
      · change ‖u (1, x) • x‖ = _
        simp [hx, q]
      change ‖u (1, x) • x‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pos 1 x hx)]
      simp only [u, show (1 : unitInterval).val = 1 from rfl, sub_self, one_mul, zero_add]
      have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp
    have plane (x : Space) : J 1 x 2 = 0 ↔ x 2 = 0 := by
      change u (1, x) * x 2 = 0 ↔ _
      by_cases hx : x = 0
      · simp [hx]
      exact mul_eq_zero.trans (or_iff_right (pos 1 x hx).ne')
    have equiv (x : Space) : J 1 x ∈ S ↔ x ∈ xyCircle 1 := by
      change (J 1 x 2 = 0 ∧ max |J 1 x 0| |J 1 x 1| = 1/10) ↔ _
      rw [plane x]
      change _ ↔ (x 2 = 0 ∧ (x 0)^2 + (x 1)^2 = (1 : ℝ)^2)
      refine and_congr_right fun hz => ?_
      rw [← norm_plane _ ((plane x).mpr hz), scaled]
      have hqs : (q x)^2 = (x 0)^2 + (x 1)^2 := by
        unfold q
        rw [Real.sq_sqrt (Finset.sum_nonneg (by intro i _; exact sq_nonneg _))]
        simp [Fin.sum_univ_three, hz]
      have hm : 0 ≤ q x := Real.sqrt_nonneg _
      constructor
      · intro he
        have hh : q x = 1 := by linarith
        rw [← hqs, hh]
      · intro he
        have hh : q x = 1 := by nlinarith
        rw [hh]
    ext y
    obtain ⟨x, rfl⟩ := (J 1).surjective y
    exact ((J 1).injective.mem_set_image).trans (equiv x).symm
  · have sm (x : Space) (hx : (∑ i, (x i)^2) ≤ 1) : ‖(J 1).symm x‖ ≤ 10 := by
      change ‖(u (1, x))⁻¹ • x‖ ≤ 10
      by_cases h : x = 0
      · simp [h]
      rw [norm_smul, Real.norm_eq_abs]
      have hx' := (hq x).1.trans (show q x ≤ 1 from Real.sqrt_le_iff.mpr
        ⟨zero_le_one, by simpa using hx⟩)
      exact (mul_le_of_le_one_right (abs_nonneg _) hx').trans (bi (1, x) h)
    intro x y hx hy
    rw [dist_eq_norm]
    linarith [norm_sub_le ((J 1).symm x) ((J 1).symm y), sm x hx, sm y hy]

set_option maxHeartbeats 1400000 in
lemma stage_sequence (hext : H2) :
  let e : ℝ := ((10 : ℝ) ^ 30)⁻¹
  let ρ := 1 - 10 * e
  let β := ρ + e / 2
  let k : Space := ![0, 0, 1]
  let d := fun x y : Space => ∑ i, (x i - y i)^2
  let τ := fun n : ℕ => 1 - (1/2 : ℝ)^(n+1)
  ∀ C : Finset Space,
    (∀ c ∈ C, d c 0 ≤ ρ^2 ∧ (10*e)^2 < d c (ρ • k) ∧ (10*e)^2 < d c (-ρ • k)) →
    (∀ c ∈ C, ∀ a ∈ C, c ≠ a → (5*e)^2 < d c a) →
    ∃ (G : ℕ → unitInterval → (Space ≃ₜ Space)) (A : ℕ → Set (Space → Space))
      (U : Set Space),
    let V := fun n => ⋃ f ∈ A n, (fun x => f (e^n • x)) '' {x | d x 0 ≤ β^2}
    IsOpen U ∧ Convex ℝ U ∧ (0 : Space) ∈ U ∧ U ⊆ V 0 ∧
    G 0 1 '' xyCircle 1 ⊆ U ∧
    ∀ n : ℕ,
      Continuous (fun z : unitInterval × Space => G n z.1 z.2) ∧
      Continuous (fun z : unitInterval × Space => (G n z.1).symm z.2) ∧
      (∀ x, G n 0 x = x) ∧
      (∀ t, τ n ≤ (t : unitInterval).val → G n t = G n 1) ∧
      (∀ t, (t : unitInterval).val ≤ τ n → G (n+1) t = G n t) ∧
      (∀ t x, dist (G n t x) (G (n+1) t x) ≤ 32*(1/2 : ℝ)^n ∧
        dist ((G n t).symm x) ((G (n+1) t).symm x) ≤ 32*(1/2 : ℝ)^n) ∧
      (∀ t : unitInterval, τ n ≤ t.val → ∀ x ∈ xyCircle 1,
        G (n+1) t x ∈ V n ∨ G (n+1) t x = G n 1 x) ∧
      (A n).Finite ∧ ∀ f ∈ A n, IsRigidMotion f ∧
        (n ≠ 0 → f 0 ∈ G n 1 '' xyCircle 1) ∧
        ∀ c ∈ C, ∀ y : Space, d y c ≤ (β * e)^2 → f (e^n • y) ∈ V (n+1) := by
  intro e ρ β k d τ C hclear hsep
  let B := fun (n : ℕ) (f : Space → Space) (r : ℝ) =>
    (fun x => f (e^n • x)) '' {x : Space | d x 0 ≤ r^2}
  let V := fun n (A : Set (Space → Space)) => ⋃ f ∈ A, B n f β
  let ok := fun n (G : Space ≃ₜ Space) (A : Set (Space → Space)) =>
    A.Finite ∧ A.PairwiseDisjoint (fun f => B n f 1) ∧
    (∀ f ∈ A, IsRigidMotion f ∧
      ∀ x ∈ B n f 1, ∀ y ∈ B n f 1, dist (G.symm x) (G.symm y) ≤ 32*(1/2 : ℝ)^n) ∧
    (if n = 0 then A = {id} ∧ G '' xyCircle 1 =
      {x | x 2 = 0 ∧ max |x 0| |x 1| = 1/10}
    else ∀ f ∈ A, ∀ x : Space, d x 0 ≤ 1 →
      (f (e^n • x) ∈ G '' xyCircle 1 ↔ x 0 = 0 ∧ x 1 = 0))
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e ≤ 1/2 := by norm_num [e]
  have ht (n : ℕ) : 0 ≤ τ n ∧ τ n < τ (n+1) ∧ τ n ≤ 1 := by
    have h := pow_le_one₀ (n := n+1) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    dsimp [τ]
    rw [pow_succ _ (n+1)]
    have h' : 0 < (1/2 : ℝ)^(n+1) := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  let X := (unitInterval → Space ≃ₜ Space) × Set (Space → Space)
  let good := fun n (p : X) =>
    Continuous (fun z : unitInterval × Space => p.1 z.1 z.2) ∧
    Continuous (fun z : unitInterval × Space => (p.1 z.1).symm z.2) ∧
    (∀ x, p.1 0 x = x) ∧
    (∀ t : unitInterval, τ n ≤ t.val → p.1 t = p.1 1) ∧ ok n (p.1 1) p.2
  let step := fun n (p q : X) =>
    (∀ t : unitInterval, t.val ≤ τ n → q.1 t = p.1 t) ∧
    (∀ t x, dist (p.1 t x) (q.1 t x) ≤ 32*(1/2 : ℝ)^n ∧
        dist ((p.1 t).symm x) ((q.1 t).symm x) ≤ 32*(1/2 : ℝ)^n) ∧
    (∀ t : unitInterval, τ n ≤ t.val → ∀ x ∈ xyCircle 1,
        q.1 t x ∈ V n p.2 ∨ q.1 t x = p.1 1 x) ∧
    ∀ f ∈ p.2, ∀ c ∈ C, ∀ y : Space, d y c ≤ (β*e)^2 → f (e^n • y) ∈ V (n+1) q.2
  obtain ⟨I, cf, ci, i0, isq, idiam⟩ := start_square
  obtain ⟨u, cu, u0, u1⟩ := reschedule 0 (τ 0) (by norm_num [τ])
  let P := fun t => I (u t)
  have ep : P 1 = I 1 := congrArg I (u1 1 (ht 0).2.2)
  have hp : good 0 (P, {id}) := by
    refine ⟨cf.comp ((cu.comp continuous_fst).prodMk continuous_snd),
      ci.comp ((cu.comp continuous_fst).prodMk continuous_snd), ?_, ?_, ?_⟩
    · intro x
      change I (u 0) x = x
      rw [u0 0 le_rfl, i0]
    · intro t h
      exact (congrArg I (u1 t h)).trans ep.symm
    change ok 0 (P 1) {id}
    rw [ep]
    refine ⟨finite_singleton _, ?_, ?_, ?_⟩
    · intro f hf g hg hne
      exact (hne ((mem_singleton_iff.mp hf).trans (mem_singleton_iff.mp hg).symm)).elim
    · intro f hf
      obtain rfl : f = id := mem_singleton_iff.mp hf
      refine ⟨⟨1, 0, by simp, by simp, fun x => by simp⟩, ?_⟩
      have hB (x : Space) (hx : x ∈ B 0 id 1) : (∑ i, (x i)^2) ≤ 1 := by
        obtain ⟨z, hz, rfl⟩ := hx
        change d z 0 ≤ 1^2 at hz
        simpa [d] using hz
      intro x hx y hy
      simpa only [pow_zero, mul_one] using idiam x y (hB x hx) (hB y hy)
    · rw [if_pos rfl]
      exact ⟨rfl, isq⟩
  have ext : ∀ n p, good n p → ∃ q, good (n+1) q ∧ step n p q := by
    rintro n ⟨R, A⟩ ⟨cr, cr', r0, rf, hr⟩
    obtain ⟨J, A', cj, cj', j0, hj, hmove, htrace, hchild⟩ :=
      extend_stage hext C hclear hsep n (R 1) A hr
    obtain ⟨Q, cq, cq', q1, qf, qkeep, qj⟩ :=
      append_path R J (τ n) (τ (n+1)) (ht n).2.1 (ht (n+1)).2.2 cr cr' cj cj' rf j0
    refine ⟨(Q, A'), ⟨cq, cq', ?_, qf, ?_⟩, qkeep, ?_, ?_, hchild⟩
    · intro x
      change Q 0 x = x
      rw [qkeep 0 (ht n).1]
      exact r0 x
    · change ok (n+1) (Q 1) A'
      rw [q1]
      exact hj
    · intro t x
      change dist (R t x) (Q t x) ≤ _ ∧ dist ((R t).symm x) ((Q t).symm x) ≤ _
      rcases le_total t.val (τ n) with h | h
      · rw [qkeep t h, dist_self, dist_self]
        constructor <;> positivity
      obtain ⟨s, hq⟩ := qj t h
      rw [hq, show R t = R 1 from rf t h]
      exact displacement he he' n A (R 1) (J s) hr.2.2.1 (hmove s) x
    · intro t ht' x hx
      obtain ⟨s, hq⟩ := qj t ht'
      change Q t x ∈ V n A ∨ Q t x = R 1 x
      rw [hq]
      exact htrace s x hx
  obtain ⟨q, q0, hq⟩ := build_seq good step _ hp ext
  obtain ⟨hsmall, hball⟩ := small_square (β := β) (by norm_num [β, ρ, e])
  refine ⟨fun n => (q n).1, fun n => (q n).2, Metric.ball 0 (1/4), Metric.isOpen_ball,
    convex_ball _ _, Metric.mem_ball_self (by norm_num), ?_, ?_, ?_⟩
  · change Metric.ball (0 : Space) (1/4) ⊆ V 0 (q 0).2
    rw [q0]
    intro x hx
    refine mem_iUnion₂.mpr ⟨id, mem_singleton _, x, hball hx, ?_⟩
    simp
  · change (q 0).1 1 '' xyCircle 1 ⊆ _
    rw [q0]
    change P 1 '' xyCircle 1 ⊆ _
    rw [ep, isq]
    exact hsmall
  · intro n
    obtain ⟨⟨c1, c2, heq, hfz, hgood⟩, hp1, hp2, hp3, hp4⟩ := hq n
    refine ⟨c1, c2, heq, hfz, hp1, hp2, hp3, hgood.1, ?_⟩
    intro f hf
    refine ⟨(hgood.2.2.1 f hf).1, ?_, hp4 f hf⟩
    intro hn
    have h := hgood.2.2.2
    rw [if_neg hn] at h
    have hm := (h f hf 0 (by simp [d])).mpr ⟨rfl, rfl⟩
    simpa only [smul_zero] using hm

open Filter Topology

lemma geometric_limit (P : ℕ → unitInterval × Space → Space)
    (hc : ∀ n, Continuous (P n))
    (hd : ∀ n z, dist (P n z) (P (n+1) z) ≤ 32*(1/2 : ℝ)^n) :
    ∃ p, Continuous p ∧ TendstoUniformly P p atTop := by
  have hh : (1/2 : ℝ) < 1 := by norm_num
  have hlim (z : unitInterval × Space) :
      ∃ y, Tendsto (fun n => P n z) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ hh (fun n => hd n z))
  choose p hp using hlim
  have h0 : Tendsto (fun n : ℕ => 32 * (1/2 : ℝ)^n / (1-1/2)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hh
    simpa using (h.const_mul 32).div_const (1-1/2)
  have hu : TendstoUniformly P p atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn z
    rw [dist_comm]
    exact lt_of_le_of_lt
      (dist_le_of_le_geometric_of_tendsto _ _ hh (fun i => hd i z) (hp z) n) hn
  exact ⟨p, hu.continuous (Eventually.of_forall hc).frequently, hu⟩

-- Uniform control of the inverses is used separately from that of the forward maps.
lemma complete_path (G : ℕ → unitInterval → (Space ≃ₜ Space))
    (hc : ∀ n : ℕ, Continuous (fun z : unitInterval × Space => G n z.1 z.2))
    (hi : ∀ n : ℕ, Continuous (fun z : unitInterval × Space => (G n z.1).symm z.2))
    (h0 : ∀ n x, G n 0 x = x)
    (hd : ∀ n t x, dist (G n t x) (G (n+1) t x) ≤ 32*(1/2 : ℝ)^n ∧
        dist ((G n t).symm x) ((G (n+1) t).symm x) ≤ 32*(1/2 : ℝ)^n) :
    ∃ H : unitInterval → Space ≃ₜ Space,
      Continuous (fun z : unitInterval × Space => H z.1 z.2) ∧
      Continuous (fun z : unitInterval × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      TendstoUniformly (fun n (z : unitInterval × Space) => G n z.1 z.2)
        (fun z => H z.1 z.2) atTop := by
  obtain ⟨p, cp, hp⟩ := geometric_limit
    (fun n z => G n z.1 z.2) hc (fun n z => (hd n z.1 z.2).1)
  obtain ⟨q, cq, hq⟩ := geometric_limit
    (fun n z => (G n z.1).symm z.2) hi (fun n z => (hd n z.1 z.2).2)
  have left (t : unitInterval) (x : Space) : q (t, p (t, x)) = x := by
    have h := hq.tendsto_comp cq.continuousAt
      ((tendsto_const_nhds (x := t)).prodMk_nhds (hp.tendsto_at (t, x)))
    apply tendsto_nhds_unique h
    simp
  have right (t : unitInterval) (x : Space) : p (t, q (t, x)) = x := by
    have h := hp.tendsto_comp cp.continuousAt
      ((tendsto_const_nhds (x := t)).prodMk_nhds (hq.tendsto_at (t, x)))
    apply tendsto_nhds_unique h
    simp
  let H : unitInterval → Space ≃ₜ Space := fun t =>
    { toFun := fun x => p (t, x)
      invFun := fun x => q (t, x)
      left_inv := left t
      right_inv := right t
      continuous_toFun := cp.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := cq.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H, cp, cq, ?_, hp⟩
  intro x
  apply tendsto_nhds_unique (hp.tendsto_at (0, x))
  simp [h0]

lemma compact_gap {K L : Set Space} (hk : IsCompact K) (hl : IsCompact L)
    (hkn : K.Nonempty) (hln : L.Nonempty) (hd : Disjoint K L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ L, δ ≤ dist x y := by
  obtain ⟨z, hz, hzmin⟩ := (hk.prod hl).exists_isMinOn (hkn.prod hln)
    (continuous_fst.dist continuous_snd).continuousOn
  have hne : z.1 ≠ z.2 := by
    intro he
    exact disjoint_left.mp hd (show z.2 ∈ K by rw [← he]; exact hz.1) hz.2
  exact ⟨dist z.1 z.2, dist_pos.mpr hne, fun x hx y hy => hzmin (show (x, y) ∈ K ×ˢ L from ⟨hx, hy⟩)⟩

lemma avoid_cores {e : ℝ} (he : 0 < e) (he' : e < 1)
    (V : ℕ → Set Space) (G : ℕ → unitInterval → (Space ≃ₜ Space))
    (H : unitInterval → (Space ≃ₜ Space))
    (hu : TendstoUniformly (fun n (z : unitInterval × Space) => G n z.1 z.2)
        (fun z => H z.1 z.2) atTop)
    (near : ∀ n, n ≠ 0 → ∀ y ∈ V n, ∃ x ∈ xyCircle 1, dist y (G n 1 x) ≤ e^n)
    {g : Space → Space} (hg : IsRigidMotion g)
    (step : ∀ n : ℕ, (V n ∩ g '' xyCircle 1).Nonempty → (V (n+1) ∩ g '' xyCircle 1).Nonempty)
    (hd : Disjoint (H 1 '' xyCircle 1) (g '' xyCircle 1)) :
    Disjoint (⋃ n, V n) (g '' xyCircle 1) := by
  have hn : (xyCircle 1).Nonempty := ⟨_, point_on_unit⟩
  obtain ⟨E, rfl, _⟩ := rigid_homeo hg
  obtain ⟨δ, hδ, hgap⟩ := compact_gap (unit_compact.image (H 1).continuous)
    (unit_compact.image E.continuous) (hn.image _) (hn.image _) hd
  rw [disjoint_left]
  intro z hz hc
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  have hit : ∀ n ≥ k, (V n ∩ E '' xyCircle 1).Nonempty := by
    intro n hnk
    induction n, hnk using Nat.le_induction with
    | base => exact ⟨z, hk, hc⟩
    | succ n _ ih => exact step n ih
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one he.le he'
  have hs := (Metric.tendstoUniformly_iff.mp hu) (δ/2) (half_pos hδ)
  obtain ⟨n, hnK, hn0, hsmall, hdist⟩ := ((eventually_ge_atTop k).and
    ((eventually_gt_atTop 0).and
      ((hp.eventually (gt_mem_nhds (half_pos hδ))).and hs))).exists
  obtain ⟨y, hy, hL⟩ := hit n hnK
  obtain ⟨x, hx, hyx⟩ := near n hn0.ne' y hy
  have hlow := hgap _ (mem_image_of_mem (H 1) hx) y hL
  have hhigh : dist (H 1 x) (G n 1 x) < δ/2 := hdist (1, x)
  rw [dist_comm] at hyx
  linarith [dist_triangle (H 1 x) (G n 1 x) y]

lemma trace_limit (G : ℕ → unitInterval → (Space ≃ₜ Space))
    (H : unitInterval → Space ≃ₜ Space) (V : ℕ → Set Space) (U : Set Space)
    (hu : TendstoUniformly (fun n (z : unitInterval × Space) => G n z.1 z.2)
        (fun z => H z.1 z.2) atTop)
    (hU : U ⊆ V 0) (hinit : G 0 1 '' xyCircle 1 ⊆ U)
    (hfreeze : ∀ n (t : unitInterval), 1 - (1/2 : ℝ)^(n+1) ≤ t.val → G n t = G n 1)
    (hkeep : ∀ n (t : unitInterval), t.val ≤ 1 - (1/2 : ℝ)^(n+1) → G (n+1) t = G n t)
    (hstep : ∀ n (t : unitInterval), 1 - (1/2 : ℝ)^(n+1) ≤ t.val → ∀ x ∈ xyCircle 1,
        G (n+1) t x ∈ V n ∨ G (n+1) t x = G n 1 x) :
    (∀ t : unitInterval, t.val = 1/2 → H t '' xyCircle 1 ⊆ U) ∧
    (∀ t : unitInterval, 1/2 ≤ t.val → t.val < 1 → H t '' xyCircle 1 ⊆ ⋃ n, V n) := by
  have heq (n : ℕ) (t : unitInterval) (ht : t.val ≤ 1 - (1/2 : ℝ)^(n+1)) (x : Space) :
      H t x = G n t x := by
    have hstable : ∀ m ≥ n, G m t = G n t := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        refine (hkeep m t (ht.trans ?_)).trans ih
        exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.succ_le_succ hm)) _
    apply tendsto_nhds_unique (hu.tendsto_at (t, x))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    exact congrArg (fun E : Space ≃ₜ Space => E x) (hstable m hm).symm
  have htrace (n : ℕ) : ∀ t : unitInterval, 1/2 ≤ t.val →
      ∀ x ∈ xyCircle 1, G n t x ∈ ⋃ j, V j := by
    induction n with
    | zero =>
      intro t ht x hx
      rw [hfreeze 0 t (by norm_num; linarith)]
      exact mem_iUnion.mpr ⟨0, hU (hinit (mem_image_of_mem _ hx))⟩
    | succ n ih =>
      intro t ht x hx
      rcases le_total t.val (1 - (1/2 : ℝ)^(n+1)) with h | h
      · rw [hkeep n t h]
        exact ih t ht x hx
      rcases hstep n t h x hx with h' | h'
      · exact mem_iUnion.mpr ⟨n, h'⟩
      · rw [h']
        exact ih 1 (by norm_num) x hx
  constructor
  · rintro t ht _ ⟨x, hx, rfl⟩
    rw [heq 0 t (by rw [ht]; norm_num), hfreeze 0 t (by rw [ht]; norm_num)]
    exact hinit (mem_image_of_mem _ hx)
  · rintro t ht ht' _ ⟨x, hx, rfl⟩
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    obtain ⟨n, hn⟩ := (h0.eventually (gt_mem_nhds (sub_pos.mpr ht'))).exists
    have hm : (1/2 : ℝ)^(n+1) ≤ (1/2 : ℝ)^n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
    rw [heq n t (by linarith)]
    exact htrace n t ht x hx

-- Run the last half of the isotopy backwards. Then shrink inside U.
lemma contract_trace (H : unitInterval → Space ≃ₜ Space)
    (hc : Continuous (fun z : unitInterval × Space => H z.1 z.2))
    (K U W : Set Space) (hk : H 1 '' xyCircle 1 = K)
    (hu : Convex ℝ U) (h0 : (0 : Space) ∈ U) (hs : U ⊆ W)
    (hmid : ∀ t : unitInterval, t.val = 1/2 → H t '' xyCircle 1 ⊆ U)
    (htrace : ∀ t : unitInterval, 1/2 ≤ t.val → t.val < 1 → H t '' xyCircle 1 ⊆ W) :
    ∃ F : unitInterval × K → Space, Continuous F ∧
      (∀ x : K, F (0, x) = x.val) ∧ (∀ x : K, F (1, x) = 0) ∧ range F ⊆ W ∪ K := by
  let a : unitInterval → unitInterval := fun t =>
    ⟨1 - t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  have ca : Continuous a := by
    exact (continuous_const.sub (continuous_subtype_val.div_const 2)).subtype_mk _
  have a0 : a 0 = 1 := by apply Subtype.ext; change (1 : ℝ) - 0 / 2 = 1; norm_num
  have a1 : (a 1).val = 1/2 := by change (1 : ℝ) - 1 / 2 = 1/2; norm_num
  let u : K → Space := fun x => (H 1).symm x.val
  have cu : Continuous u := (H 1).symm.continuous.comp continuous_subtype_val
  have um (x : K) : u x ∈ xyCircle 1 := by
    have hx : x.val ∈ H 1 '' xyCircle 1 := by rw [hk]; exact x.property
    rw [Homeomorph.image_eq_preimage_symm] at hx
    exact hx
  let p : C(K, Space) := ⟨fun x => x.val, continuous_subtype_val⟩
  let q : C(K, Space) := ⟨fun x => H (a 1) (u x), (H (a 1)).continuous.comp cu⟩
  have qm (x : K) : q x ∈ U := hmid _ a1 (mem_image_of_mem _ (um x))
  let B : p.Homotopy q :=
    ⟨⟨fun z => H (a z.1) (u z.2),
       hc.comp ((ca.comp continuous_fst).prodMk (cu.comp continuous_snd))⟩,
     by
       intro x
       change H (a 0) (u x) = x.val
       rw [a0]
       exact (H 1).apply_symm_apply _,
     fun _ => rfl⟩
  let D : q.Homotopy (0 : C(K, Space)) :=
    ⟨⟨fun z => (1 - z.1.val) • q z.2,
       (continuous_const.sub continuous_fst.subtype_val).smul (q.continuous.comp continuous_snd)⟩,
     by
       intro x
       change ((1 : ℝ) - 0) • q x = q x
       rw [sub_zero, one_smul],
     by
       intro x
       change ((1 : ℝ) - 1) • q x = 0
       rw [sub_self, zero_smul]⟩
  have bm (z : unitInterval × K) : B z ∈ W ∪ K := by
    change H (a z.1) (u z.2) ∈ W ∪ K
    rcases lt_or_eq_of_le (a z.1).property.2 with ht | ht
    · have hlow : 1/2 ≤ (a z.1).val := by
        change 1/2 ≤ 1 - z.1.val / 2
        linarith [z.1.property.2]
      exact Or.inl (htrace _ hlow ht (mem_image_of_mem _ (um z.2)))
    · rw [show a z.1 = 1 by exact Subtype.ext ht]
      exact Or.inr (show H 1 (u z.2) ∈ K by
        change H 1 ((H 1).symm z.2.val) ∈ K
        rw [Homeomorph.apply_symm_apply]
        exact z.2.property)
  have dm (z : unitInterval × K) : D z ∈ W ∪ K :=
    Or.inl (hs (hu.smul_mem_of_zero_mem h0 (qm z.2) (unitInterval.symm z.1).property))
  refine ⟨B.trans D, (B.trans D).continuous, (B.trans D).apply_zero,
    (B.trans D).apply_one, ?_⟩
  rintro _ ⟨z, rfl⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact bm _
  · exact dm _

set_option maxHeartbeats 800000 in
lemma construct (ha : H1) (hb : H2) :
  ∃ (K U : Set Space) (F : unitInterval × K → Space) (c : Space),
    IsUnknot K ∧ IsOpen U ∧ U.Nonempty ∧ Continuous F ∧
    (∀ x : K, F (0, x) = x.val) ∧ (∀ x : K, F (1, x) = c) ∧
    ∀ g, IsRigidMotion g → Disjoint K (g '' xyCircle 1) →
      Disjoint (U ∪ range F) (g '' xyCircle 1) := by
  let e : ℝ := ((10 : ℝ) ^ 30)⁻¹
  let β := (1 - 10 * e) + e / 2
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e < 1 := by norm_num [e]
  have hβ : β^2 ≤ 1 := by norm_num [β, e]
  obtain ⟨C, hclear, hsep, hit⟩ := arrangement ha
  obtain ⟨G, A, U, ho, hcv, hzero, hus, hu, hs⟩ := stage_sequence hb C hclear hsep
  let V := fun n : ℕ => ⋃ f ∈ A n,
    (fun x : Space => f (e^n • x)) '' {x : Space | (∑ i, (x i - (0 : Space) i)^2) ≤ β^2}
  obtain ⟨H, hc, hi, hid, hlim⟩ := complete_path G
    (fun n => (hs n).1) (fun n => (hs n).2.1)
    (fun n => (hs n).2.2.1) (fun n => (hs n).2.2.2.2.2.1)
  obtain ⟨hm, ht⟩ := trace_limit G H V U hlim hus hu
    (fun n => (hs n).2.2.2.1) (fun n => (hs n).2.2.2.2.1)
    (fun n => (hs n).2.2.2.2.2.2.1)
  let K := H 1 '' xyCircle 1
  have hw : U ⊆ ⋃ j, V j := fun x hx => mem_iUnion.mpr ⟨0, hus hx⟩
  obtain ⟨F, hF, h0, h1, hsub⟩ :=
    contract_trace H hc K U (⋃ j, V j) rfl hcv hzero hw hm ht
  refine ⟨K, U, F, 0, ⟨H, hc, hi, hid, rfl⟩, ho, ⟨0, hzero⟩, hF, h0, h1, ?_⟩
  intro g hg hd
  have near : ∀ n, n ≠ 0 → ∀ y ∈ V n, ∃ x ∈ xyCircle 1, dist y (G n 1 x) ≤ e^n := by
    intro n hn y hy
    obtain ⟨f, hf, z, hz, rfl⟩ := mem_iUnion₂.mp hy
    obtain ⟨hr, hcenter, _⟩ := (hs n).2.2.2.2.2.2.2.2 f hf
    obtain ⟨x, hx, hx'⟩ := hcenter hn
    refine ⟨x, hx, ?_⟩
    rw [hx']
    exact core_near hr (pow_pos he n).le hβ hz
  have step := advance (β := β) he he'.le C hit A V (fun _ => rfl) (by
    intro n f hf
    obtain ⟨hr, _, hchild⟩ := (hs n).2.2.2.2.2.2.2.2 f hf
    exact ⟨hr, hchild⟩) hg
  have hdw := avoid_cores he he' V G H hlim near hg step hd
  exact disjoint_union_left.mpr ⟨hdw.mono_left hw,
    (disjoint_union_left.mpr ⟨hdw, hd⟩).mono_left hsub⟩

lemma unit_preconnected : IsPreconnected (xyCircle 1) := by
  let f : ℝ → Space := fun t => ![Real.sin t, Real.cos t, 0]
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_sin
    · exact Real.continuous_cos
    · exact continuous_const
  suffices xyCircle 1 = range f by
    rw [this]
    exact isPreconnected_range hc
  ext x
  constructor
  · rintro ⟨hz, hxy⟩
    have hs : Real.sin (Real.arcsin (x 0)) = x 0 := by
      apply Real.sin_arcsin <;> nlinarith [sq_nonneg (x 1)]
    have h : Real.cos (Real.arcsin (x 0)) ^ 2 = x 1 ^ 2 := by
      have ht := Real.sin_sq_add_cos_sq (Real.arcsin (x 0))
      rw [hs] at ht
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hpos | hneg
    · refine ⟨Real.arcsin (x 0), ?_⟩
      funext i
      fin_cases i <;> simp [f, hs, hpos, hz]
    · refine ⟨Real.pi - Real.arcsin (x 0), ?_⟩
      funext i
      fin_cases i <;> simp [f, Real.sin_pi_sub, Real.cos_pi_sub, hs, hneg, hz]
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, (Real.sin_sq_add_cos_sq t).trans (one_pow 2).symm⟩

lemma unknot_preconnected {K : Set Space} (hK : IsUnknot K) : IsPreconnected K := by
  obtain ⟨H, _, _, _, rfl⟩ := hK
  exact unit_preconnected.image (H 1) (H 1).continuous.continuousOn

lemma unit_unknot : IsUnknot (xyCircle 1) := by
  exact ⟨fun _ => Homeomorph.refl Space, continuous_snd, continuous_snd,
    fun _ => rfl, image_id' _⟩

lemma split_closed {S P Q : Set Space} (hs : IsPreconnected S) (hp : IsClosed P)
    (hq : IsClosed Q) (hd : Disjoint P Q) (h : S ⊆ P ∪ Q) : S ⊆ P ∨ S ⊆ Q := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mp hs P Q hp hq h
  rw [hd.inter_eq, inter_empty]

lemma closed_frame (i j k : Fin 3) :
    IsClosed {x : Space | x k = 0 ∧ RectangleEdge (x i) (x j)} := by
  have hi : Continuous (fun x : Space => |x i|) := (continuous_apply i).abs
  have hj : Continuous (fun x : Space => |x j|) := (continuous_apply j).abs
  exact (isClosed_eq (continuous_apply k) continuous_const).inter
    (((isClosed_eq hi continuous_const).inter (isClosed_le hj continuous_const)).union
     ((isClosed_le hi continuous_const).inter (isClosed_eq hj continuous_const)))

lemma frame_conflict {a b c : ℝ} (hc : c = 0) (hab : RectangleEdge a b)
    (ha : a = 0) (hbc : RectangleEdge b c) : False := by
  subst a c
  unfold RectangleEdge at *
  norm_num at hab hbc
  linarith

lemma first_piece {A B C P Q T : Set Space}
    (hp : IsClosed P) (hq : IsClosed Q) (ht : IsClosed T)
    (dp : Disjoint P Q) (dq : Disjoint Q T) (dt : Disjoint T P)
    (nq : Q.Nonempty) (nt : T.Nonempty)
    (hb : IsPreconnected B) (hc : IsPreconnected C)
    (ha : A ⊆ P) (hu : A ∪ (B ∪ C) = P ∪ (Q ∪ T)) : A = P := by
  have hd : Disjoint P (Q ∪ T) := disjoint_union_right.mpr ⟨dp, dt.symm⟩
  have hs : Q ∪ T ⊆ B ∪ C := by
    intro x hx
    have hm : x ∈ A ∪ (B ∪ C) := hu.symm ▸ (show x ∈ P ∪ (Q ∪ T) from Or.inr hx)
    exact hm.resolve_left fun hxA => disjoint_left.mp hd (ha hxA) hx
  have bad : ∀ V : Set Space, IsPreconnected V → V ⊆ P ∪ (Q ∪ T) → ¬ Q ∪ T ⊆ V := by
    intro V hv hsub h
    obtain ⟨q, hq'⟩ := nq
    obtain ⟨t, ht'⟩ := nt
    have mq := h (show q ∈ Q ∪ T from Or.inl hq')
    have mt := h (show t ∈ Q ∪ T from Or.inr ht')
    rcases split_closed hv hp (hq.union ht) hd hsub with l | r
    · exact disjoint_left.mp dp (l mq) hq'
    rcases split_closed hv hq ht dq r with l' | r'
    · exact disjoint_left.mp dq (l' mt) ht'
    · exact disjoint_left.mp dq hq' (r' mq)
  have hb' : B ⊆ P ∪ (Q ∪ T) := by rw [← hu]; exact fun _ h => Or.inr (Or.inl h)
  have hc' : C ⊆ P ∪ (Q ∪ T) := by rw [← hu]; exact fun _ h => Or.inr (Or.inr h)
  have b : B ⊆ Q ∪ T := by
    refine (split_closed hb hp (hq.union ht) hd hb').resolve_left ?_
    intro h
    exact bad C hc hc' fun x hx => (hs hx).resolve_left fun hB => disjoint_left.mp hd (h hB) hx
  have c : C ⊆ Q ∪ T := by
    refine (split_closed hc hp (hq.union ht) hd hc').resolve_left ?_
    intro h
    exact bad B hb hb' fun x hx => (hs hx).resolve_right fun hC => disjoint_left.mp hd (h hC) hx
  refine Subset.antisymm ha ?_
  intro x hx
  have hm : x ∈ A ∪ (B ∪ C) := by rw [hu]; exact Or.inl hx
  exact hm.resolve_right fun h => disjoint_left.mp hd hx (h.elim (fun e => b e) (fun e => c e))

lemma normalize_piece {A B C : Set Space} (ha : IsPreconnected A)
    (hb : IsPreconnected B) (hc : IsPreconnected C)
    (hu : A ∪ (B ∪ C) = borromeanLink) :
    ∃ R : Space ≃ₜ Space, R '' borromeanLink = borromeanLink ∧
      R '' A = {x : Space | x 2 = 0 ∧ RectangleEdge (x 0) (x 1)} := by
  let P : Set Space := {x | x 2 = 0 ∧ RectangleEdge (x 0) (x 1)}
  let Q : Set Space := {x | x 0 = 0 ∧ RectangleEdge (x 1) (x 2)}
  let T : Set Space := {x | x 1 = 0 ∧ RectangleEdge (x 2) (x 0)}
  have dp : Disjoint P Q := disjoint_left.mpr fun _ h k => frame_conflict h.1 h.2 k.1 k.2
  have dq : Disjoint Q T := disjoint_left.mpr fun _ h k => frame_conflict h.1 h.2 k.1 k.2
  have dt : Disjoint T P := disjoint_left.mpr fun _ h k => frame_conflict h.1 h.2 k.1 k.2
  have nq : Q.Nonempty := by
    refine ⟨![0, 1, 0], rfl, Or.inl ?_⟩
    change |(1 : ℝ)| = 1 ∧ |(0 : ℝ)| ≤ 2
    norm_num
  have nt : T.Nonempty := by
    refine ⟨![0, 0, 1], rfl, Or.inl ?_⟩
    change |(1 : ℝ)| = 1 ∧ |(0 : ℝ)| ≤ 2
    norm_num
  have hp : IsClosed P := closed_frame 0 1 2
  have hq : IsClosed Q := closed_frame 1 2 0
  have ht : IsClosed T := closed_frame 2 0 1
  let R : Space ≃ₜ Space :=
    { toFun := fun x => ![x 1, x 2, x 0]
      invFun := fun x => ![x 2, x 0, x 1]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := by intro x; funext i; fin_cases i <;> rfl
      continuous_toFun := by
        apply continuous_pi
        intro i
        fin_cases i
        · exact continuous_apply 1
        · exact continuous_apply 2
        · exact continuous_apply 0
      continuous_invFun := by
        apply continuous_pi
        intro i
        fin_cases i
        · exact continuous_apply 2
        · exact continuous_apply 0
        · exact continuous_apply 1 }
  have hr : R '' borromeanLink = borromeanLink := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    change (x ∈ T ∨ x ∈ P ∨ x ∈ Q) ↔ (x ∈ P ∨ x ∈ Q ∨ x ∈ T)
    tauto
  have hs : A ⊆ P ∪ (Q ∪ T) := by
    change A ⊆ borromeanLink
    rw [← hu]
    exact subset_union_left
  obtain ⟨S, hS, hA⟩ : ∃ S : Space ≃ₜ Space, S '' borromeanLink = borromeanLink ∧
      S '' A ⊆ P := by
    rcases split_closed ha hp (hq.union ht)
        (disjoint_union_right.mpr ⟨dp, dt.symm⟩) hs with h | h
    · refine ⟨Homeomorph.refl Space, image_id' _, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact h hx
    rcases split_closed ha hq ht dq h with h' | h'
    · refine ⟨R, hr, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact h' hx
    · refine ⟨R.trans R, ?_, ?_⟩
      · change (fun x => R (R x)) '' borromeanLink = borromeanLink
        rw [← image_image, hr, hr]
      · rintro _ ⟨x, hx, rfl⟩
        exact h' hx
  refine ⟨S, hS, first_piece hp hq ht dp dq dt nq nt (hb.image S S.continuous.continuousOn)
    (hc.image S S.continuous.continuousOn) hA ?_⟩
  rw [← image_union, ← image_union, hu, hS]
  rfl

-- The transition along a short step is D. A sheet label s on a slice
-- must satisfy the displayed equation locally. Transport it across a
-- short time interval by multiplying by the vertical transitions.
lemma change_slice {P : Set Space} {M : Type} [Group M]
    (D : Space → Space → M) {f g : P → Space} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, ∃ (U : Set Space) (a : Space → M), IsOpen U ∧ f x ∈ U ∧ g x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, D y z = (a y)⁻¹ * a z)
    (hs : ∃ s : P → M, ∀ x, ∀ᶠ y in 𝓝 x, s y = s x * D (f x) (f y)) :
    ∃ s : P → M, ∀ x, ∀ᶠ y in 𝓝 x, s y = s x * D (g x) (g y) := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨fun x => s x * D (f x) (g x), ?_⟩
  intro x
  obtain ⟨U, a, ho, hu, hv, he⟩ := h x
  filter_upwards [hs x, hf.continuousAt.preimage_mem_nhds (ho.mem_nhds hu),
    hg.continuousAt.preimage_mem_nhds (ho.mem_nhds hv)] with y hy hfy hgy
  change f y ∈ U at hfy
  change g y ∈ U at hgy
  rw [hy, he _ hu _ hfy, he _ hfy _ hgy, he _ hu _ hv, he _ hv _ hgy]
  simp [mul_assoc]

lemma lift_contraction {P : Set Space} (hp : IsCompact P) {M : Type} [Group M]
    (D : Space → Space → M) (F : unitInterval × P → Space) (c : Space)
    (hf : Continuous F) (h0 : ∀ x : P, F (0, x) = x.val) (h1 : ∀ x : P, F (1, x) = c)
    (hloc : ∀ z, ∃ (U : Set Space) (a : Space → M), IsOpen U ∧ F z ∈ U ∧
      ∀ y ∈ U, ∀ w ∈ U, D y w = (a y)⁻¹ * a w) :
    ∃ s : P → M, ∀ x, ∀ᶠ y in 𝓝 x, s y = s x * D x.val y.val := by
  let L := fun t : unitInterval =>
    ∃ s : P → M, ∀ x, ∀ᶠ y in 𝓝 x, s y = s x * D (F (t, x)) (F (t, y))
  have cf (t : unitInterval) : Continuous (fun x : P => F (t, x)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have ht : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    let W : Set (unitInterval × P) :=
      {z | ∃ (U : Set Space) (a : Space → M), IsOpen U ∧ F (t, z.2) ∈ U ∧ F z ∈ U ∧
        ∀ y ∈ U, ∀ w ∈ U, D y w = (a y)⁻¹ * a w}
    have hw : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨U, a, ho, hz, hz', he⟩
      have hct : Continuous (fun x : unitInterval × P => F (t, x.2)) :=
        (cf t).comp continuous_snd
      filter_upwards [hct.continuousAt.preimage_mem_nhds (ho.mem_nhds hz),
        hf.continuousAt.preimage_mem_nhds (ho.mem_nhds hz')] with x hx hx'
      exact ⟨U, a, ho, hx, hx', he⟩
    have hsub : ({t} : Set unitInterval) ×ˢ (univ : Set P) ⊆ W := by
      rintro ⟨s, x⟩ ⟨hs, _⟩
      change s = t at hs
      subst s
      obtain ⟨U, a, ho, hx, he⟩ := hloc (t, x)
      exact ⟨U, a, ho, hx, hx, he⟩
    let : CompactSpace P := isCompact_iff_compactSpace.mp hp
    obtain ⟨u, v, hu, _, htu, hv, hgood⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hw hsub
    filter_upwards [hu.mem_nhds (htu (mem_singleton t))] with r hr
    have hc (x : P) : (r, x) ∈ W := hgood ⟨hr, hv (mem_univ x)⟩
    apply propext
    constructor
    · apply change_slice D (cf r) (cf t)
      intro x
      obtain ⟨U, a, ho, htx, hrx, he⟩ := hc x
      exact ⟨U, a, ho, hrx, htx, he⟩
    · exact change_slice D (cf t) (cf r) hc
  have hone : L 1 := by
    refine ⟨fun _ => 1, ?_⟩
    intro x
    obtain ⟨U, a, _, hx, he⟩ := hloc (1, x)
    rw [h1] at hx
    exact Eventually.of_forall fun y => by simp only [h1, he _ hx _ hx, inv_mul_cancel, mul_one]
  have hzero : L 0 := (ht.apply_eq_of_preconnectedSpace 1 0) ▸ hone
  unfold L at hzero
  simpa only [h0] using hzero

lemma along_side {P : Set Space} {M : Type} [Group M]
    {D : Space → Space → M} {s : P → M}
    (hs : ∀ x, ∀ᶠ y in 𝓝 x, s y = s x * D x.val y.val)
    {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y] (p : Y → P) (hp : Continuous p)
    (a : Y → M) (hd : ∀ x y, D (p x).val (p y).val = (a x)⁻¹ * a y) (x y : Y) :
    s (p y) = s (p x) * ((a x)⁻¹ * a y) := by
  have hl : IsLocallyConstant (fun i => s (p i) * (a i)⁻¹) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro i
    filter_upwards [(hp.tendsto i).eventually (hs (p i))] with j hj
    rw [hj, hd]
    simp [mul_assoc]
  have he : s (p y) * (a y)⁻¹ = s (p x) * (a x)⁻¹ :=
    hl.apply_eq_of_preconnectedSpace y x
  rw [← mul_assoc, ← he, inv_mul_cancel_right]

-- Across a cut, use one potential on the two sides of its coordinate plane.
lemma cut_chart {M : Type} [Group M] (i : Fin 3) (g : M)
    (A : Set Space) [DecidablePred (· ∈ A)] (x : Space)
    (h : x i = 0 → A ∈ 𝓝 x ∨ Aᶜ ∈ 𝓝 x) :
    let a := fun y : Space => if 0 ≤ y i then g else 1
    let d := fun y z : Space => if y ∈ A then (a y)⁻¹ * a z else 1
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      ((∀ y ∈ U, ∀ z ∈ U, d y z = 1) ∨
       (x i = 0 ∧ x ∈ A ∧ ∀ y ∈ U, ∀ z ∈ U, d y z = (a y)⁻¹ * a z)) := by
  intro a d
  rcases lt_trichotomy (x i) 0 with hn | hz | hp
  · refine ⟨{y | y i < 0}, isOpen_lt (continuous_apply i) continuous_const, hn, Or.inl ?_⟩
    intro y hy z hz
    change y i < 0 at hy
    change z i < 0 at hz
    simp [d, a, not_le.mpr hy, not_le.mpr hz]
  · rcases h hz with hu | hv
    · obtain ⟨U, hs, ho, hx⟩ := mem_nhds_iff.mp hu
      refine ⟨U, ho, hx, Or.inr ⟨hz, hs hx, ?_⟩⟩
      intro y hy z _
      exact if_pos (hs hy)
    · obtain ⟨U, hs, ho, hx⟩ := mem_nhds_iff.mp hv
      refine ⟨U, ho, hx, Or.inl ?_⟩
      intro y hy z _
      exact if_neg (show y ∉ A from hs hy)
  · refine ⟨{y | 0 < y i}, isOpen_lt continuous_const (continuous_apply i), hp, Or.inl ?_⟩
    intro y hy z hz
    change 0 < y i at hy
    change 0 < z i at hz
    simp [d, a, hy.le, hz.le]

lemma edge_zones (x : Space) (i j : Fin 3) (h : ¬ RectangleEdge (x i) (x j)) :
    ({y : Space | 1 < |y i| ∨ 2 < |y j|} ∈ 𝓝 x) ∨
    ({y : Space | |y i| < 1 ∧ |y j| < 2} ∈ 𝓝 x) := by
  have ci : Continuous (fun y : Space => |y i|) := (continuous_apply i).abs
  have cj : Continuous (fun y : Space => |y j|) := (continuous_apply j).abs
  by_cases he : 1 < |x i| ∨ 2 < |x j|
  · left
    exact ((isOpen_lt continuous_const ci).union
      (isOpen_lt continuous_const cj)).mem_nhds he
  · push Not at he
    have hi : |x i| < 1 := lt_of_le_of_ne he.1 fun h' => h (Or.inl ⟨h', he.2⟩)
    have hj : |x j| < 2 := lt_of_le_of_ne he.2 fun h' => h (Or.inr ⟨he.1, h'⟩)
    right
    exact ((isOpen_lt ci continuous_const).inter
      (isOpen_lt cj continuous_const)).mem_nhds ⟨hi, hj⟩

lemma two_cuts {M : Type} [Group M] (g h : M) (x : Space)
    (hx : x 0 = 0 → ¬ RectangleEdge (x 1) (x 2))
    (hy : x 1 = 0 → ¬ RectangleEdge (x 2) (x 0)) :
    let A : Set Space := {y | 1 < |y 1| ∨ 2 < |y 2|}
    let B : Set Space := {y | |y 2| < 1 ∧ |y 0| < 2}
    let a := fun y : Space => if 0 ≤ y 0 then g else 1
    let b := fun y : Space => if 0 ≤ y 1 then h else 1
    let D := fun y z : Space =>
      (if y ∈ A then (a y)⁻¹ * a z else 1) * (if y ∈ B then (b y)⁻¹ * b z else 1)
    ∃ (U : Set Space) (p : Space → M), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, D y z = (p y)⁻¹ * p z := by
  intro A B a b D
  have hA : x 0 = 0 → A ∈ 𝓝 x ∨ Aᶜ ∈ 𝓝 x := by
    intro hz
    rcases edge_zones x 1 2 (hx hz) with l | r
    · exact Or.inl l
    right
    filter_upwards [r] with y he
    exact fun ha => ha.elim (not_lt.mpr he.1.le) (not_lt.mpr he.2.le)
  have hB : x 1 = 0 → B ∈ 𝓝 x ∨ Bᶜ ∈ 𝓝 x := by
    intro hz
    rcases edge_zones x 2 0 (hy hz) with l | r
    · right
      filter_upwards [l] with y he
      exact fun hb => he.elim (not_lt.mpr hb.1.le) (not_lt.mpr hb.2.le)
    exact Or.inl r
  obtain ⟨U, hu, xu, du⟩ := cut_chart 0 g A x hA
  obtain ⟨V, hv, xv, dv⟩ := cut_chart 1 h B x hB
  rcases du with l | ⟨_, ha, l⟩ <;> rcases dv with r | ⟨hz, hb, r⟩
  · refine ⟨U ∩ V, fun _ => 1, hu.inter hv, ⟨xu, xv⟩, ?_⟩
    intro y yy z zz
    exact (congrArg₂ (· * ·) (l y yy.1 z zz.1) (r y yy.2 z zz.2)).trans (by simp)
  · refine ⟨U ∩ V, b, hu.inter hv, ⟨xu, xv⟩, ?_⟩
    intro y yy z zz
    exact (congrArg₂ (· * ·) (l y yy.1 z zz.1) (r y yy.2 z zz.2)).trans (one_mul _)
  · refine ⟨U ∩ V, a, hu.inter hv, ⟨xu, xv⟩, ?_⟩
    intro y yy z zz
    exact (congrArg₂ (· * ·) (l y yy.1 z zz.1) (r y yy.2 z zz.2)).trans (mul_one _)
  · exfalso
    change 1 < |x 1| ∨ 2 < |x 2| at ha
    have hl : |x 2| < 1 := hb.1
    rw [hz, abs_zero] at ha
    rcases ha with h' | h' <;> linarith

lemma frame_compact :
    IsCompact {x : Space | x 2 = 0 ∧ RectangleEdge (x 0) (x 1)} := by
  refine (isCompact_closedBall (0 : Space) 2).of_isClosed_subset (closed_frame 0 1 2) ?_
  rintro x ⟨hz, hedge⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  rw [Real.dist_eq, Pi.zero_apply, sub_zero]
  fin_cases i
  · change |x 0| ≤ 2
    rcases hedge with h | h <;> linarith [h.1]
  · change |x 1| ≤ 2
    rcases hedge with h | h <;> linarith [h.2]
  · change |x 2| ≤ 2
    rw [hz, abs_zero]
    norm_num

-- The two transpositions would commute if the four sides could be lifted
-- consistently. Each horizontal side has transition g and each vertical one h.
set_option maxHeartbeats 800000 in
lemma obstruction :
  let P : Set Space := {x | x 2 = 0 ∧ RectangleEdge (x 0) (x 1)}
  ¬ ∃ (F : unitInterval × P → Space) (c : Space),
    Continuous F ∧ (∀ x : P, F (0, x) = x.val) ∧ (∀ x : P, F (1, x) = c) ∧
    ∀ z, F z ∉ borromeanLink \ P := by
  intro P
  rintro ⟨F, c, hf, h0, h1, hav⟩
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let h : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let A : Set Space := {y | 1 < |y 1| ∨ 2 < |y 2|}
  let B : Set Space := {y | |y 2| < 1 ∧ |y 0| < 2}
  let a := fun y : Space => if 0 ≤ y 0 then g else 1
  let b := fun y : Space => if 0 ≤ y 1 then h else 1
  let D := fun y z : Space =>
    (if y ∈ A then (a y)⁻¹ * a z else 1) * (if y ∈ B then (b y)⁻¹ * b z else 1)
  obtain ⟨s, hs⟩ := lift_contraction (P := P) frame_compact D F c hf h0 h1 (by
    intro z
    apply two_cuts g h (F z)
    · intro hx he
      exact hav z ⟨Or.inr (Or.inl ⟨hx, he⟩), fun p => frame_conflict p.1 p.2 hx he⟩
    · intro hy he
      exact hav z ⟨Or.inr (Or.inr ⟨hy, he⟩), fun p => frame_conflict hy he p.1 p.2⟩)
  classical
  let T : Space → Equiv.Perm (Fin 3) := fun x => if hx : x ∈ P then s ⟨x, hx⟩ else 1
  have val (x : P) : T x.val = s x := dif_pos x.property
  have hor (y : ℝ) (hy : |y| = 2) : T ![1, y, 0] = T ![-1, y, 0] * g := by
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let p : Icc (-1 : ℝ) 1 → P := fun t =>
      ⟨![t.val, y, 0], rfl, Or.inr ⟨abs_le.mpr t.property, hy⟩⟩
    have cp : Continuous p := by
      refine Continuous.subtype_mk ?_ _
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_subtype_val
      · exact continuous_const
      · exact continuous_const
    have hd (i j : Icc (-1 : ℝ) 1) :
        D (p i).val (p j).val = (a (p i).val)⁻¹ * a (p j).val := by
      have hi : (p i).val ∈ A := Or.inl (show 1 < |y| by rw [hy]; norm_num)
      have hbj : b (p j).val = b (p i).val := rfl
      simp [D, hi, hbj]
    have e := along_side hs p cp (fun i => a (p i).val) hd
      ⟨-1, by norm_num⟩ ⟨1, by norm_num⟩
    rw [← val, ← val] at e
    change T ![1, y, 0] = T ![-1, y, 0] *
      ((if (0 : ℝ) ≤ -1 then g else 1)⁻¹ * (if (0 : ℝ) ≤ 1 then g else 1)) at e
    norm_num at e
    exact e
  have vert (x : ℝ) (hx : |x| = 1) : T ![x, 2, 0] = T ![x, -2, 0] * h := by
    have : PreconnectedSpace (Icc (-2 : ℝ) 2) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    let p : Icc (-2 : ℝ) 2 → P := fun t =>
      ⟨![x, t.val, 0], rfl, Or.inl ⟨hx, abs_le.mpr t.property⟩⟩
    have cp : Continuous p := by
      refine Continuous.subtype_mk ?_ _
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact continuous_subtype_val
      · exact continuous_const
    have hd (i j : Icc (-2 : ℝ) 2) :
        D (p i).val (p j).val = (b (p i).val)⁻¹ * b (p j).val := by
      have hi : (p i).val ∈ B := ⟨show |(0 : ℝ)| < 1 by norm_num,
        show |x| < 2 by rw [hx]; norm_num⟩
      have haj : a (p j).val = a (p i).val := rfl
      simp [D, hi, haj]
    have e := along_side hs p cp (fun i => b (p i).val) hd
      ⟨-2, by norm_num⟩ ⟨2, by norm_num⟩
    rw [← val, ← val] at e
    change T ![x, 2, 0] = T ![x, -2, 0] *
      ((if (0 : ℝ) ≤ -2 then h else 1)⁻¹ * (if (0 : ℝ) ≤ 2 then h else 1)) at e
    norm_num at e
    exact e
  have e := (vert 1 (by norm_num)).symm.trans (hor 2 (by norm_num))
  rw [hor (-2) (by norm_num), vert (-1) (by norm_num), mul_assoc, mul_assoc] at e
  have comm : g * h = h * g := mul_left_cancel e
  have hne : (g * h) 0 ≠ (h * g) 0 := by
    unfold g h
    decide
  exact hne (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) comm)

lemma placed_avoids {K : Set Space} {F : unitInterval × K → Space}
    (hh : ∀ g, IsRigidMotion g → Disjoint K (g '' xyCircle 1) →
      Disjoint (range F) (g '' xyCircle 1))
    (e : Space ≃ₜ Space) (he : IsRigidMotion e.symm) {f : Space → Space}
    (hf : IsRigidMotion f) (hd : Disjoint (e '' K) (f '' xyCircle 1))
    (z : unitInterval × K) : e (F z) ∉ f '' xyCircle 1 := by
  let g := fun x => e.symm (f x)
  have d : Disjoint K (g '' xyCircle 1) := by
    rw [disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    exact disjoint_left.mp hd (mem_image_of_mem e hx) ⟨y, hy, (e.apply_symm_apply _).symm⟩
  rintro ⟨y, hy, h⟩
  refine disjoint_left.mp (hh g (rigid_comp he hf) d) (mem_range_self z) ⟨y, hy, ?_⟩
  change e.symm (f y) = F z
  rw [h, e.symm_apply_apply]

lemma transport {K : Set Space} (F : unitInterval × K → Space) (c : Space)
    (hF : Continuous F) (h0 : ∀ x : K, F (0, x) = x.val) (h1 : ∀ x : K, F (1, x) = c)
    (e : Space ≃ₜ Space) (he : e '' K = {x | x 2 = 0 ∧ RectangleEdge (x 0) (x 1)})
    (ha : ∀ z, e (F z) ∉ borromeanLink \ e '' K) : False := by
  let P : Set Space := {x | x 2 = 0 ∧ RectangleEdge (x 0) (x 1)}
  have hm : ∀ x : P, e.symm x.val ∈ K := by
    intro x
    have hx : x.val ∈ e '' K := he.symm ▸ x.property
    rw [Homeomorph.image_eq_preimage_symm] at hx
    exact hx
  let g : P → K := fun x => ⟨e.symm x.val, hm x⟩
  have hg : Continuous g := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hm
  let l : unitInterval × P → unitInterval × K := fun z => (z.1, g z.2)
  have hl : Continuous l := continuous_fst.prodMk (hg.comp continuous_snd)
  refine obstruction ⟨fun z => e (F (l z)), e c, e.continuous.comp (hF.comp hl), ?_, ?_, ?_⟩
  · intro x
    change e (F (0, g x)) = x.val
    rw [h0]
    exact e.apply_symm_apply _
  · intro x
    change e (F (1, g x)) = e c
    rw [h1]
  · intro z
    have hz := ha (l z)
    rw [he] at hz
    exact hz

theorem reduces : H1 → H2 → type_of% @OMA.S_wp_borromean_rings.main := by
  intro ha hb
  obtain ⟨K, U, F, c, hK, ho, hn, hF, h0, h1, hh⟩ := construct ha hb
  let L : Fin 3 → Set Space := ![K, xyCircle 1, xyCircle 1]
  refine ⟨L, ?_, ⟨0, hit_open_nonround (K := K) ho hn ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hK
    · exact unit_unknot
    · exact unit_unknot
  · exact fun g hg hd => (hh g hg hd).mono_left subset_union_left
  rintro ⟨f, hf, hd, H, _, _, _, hlink⟩
  obtain ⟨e, he, hei⟩ := rigid_homeo (hf 0)
  let B := f 1 '' xyCircle 1
  let C := f 2 '' xyCircle 1
  have hu : (⋃ i, f i '' L i) = (e '' K) ∪ (B ∪ C) := by
    rw [he]
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    · rintro (ha | hb | hc)
      · exact ⟨0, ha⟩
      · exact ⟨1, hb⟩
      · exact ⟨2, hc⟩
  have hct (i : Fin 3) : Continuous (f i) := by
    obtain ⟨u, hfi, _⟩ := rigid_homeo (hf i)
    rw [← hfi]
    exact u.continuous
  have hA := (unknot_preconnected hK).image e e.continuous.continuousOn
  have hB : IsPreconnected B := unit_preconnected.image _ (hct 1).continuousOn
  have hC : IsPreconnected C := unit_preconnected.image _ (hct 2).continuousOn
  rw [hu, image_union, image_union] at hlink
  let j := H 1
  have hj := j.continuous.continuousOn (s := (e '' K))
  obtain ⟨R, hr, hP⟩ := normalize_piece (hA.image j hj)
    (hB.image j j.continuous.continuousOn) (hC.image j j.continuous.continuousOn) hlink
  let k := j.trans R
  have hk : (e.trans k) '' K = {x | x 2 = 0 ∧ RectangleEdge (x 0) (x 1)} := by
    rw [image_image, image_image] at hP
    exact hP
  have hk' : k '' (e '' K ∪ (B ∪ C)) = borromeanLink := by
    change (fun x => R (j x)) '' _ = _
    rw [← image_image, image_union j, image_union j, hlink, hr]
  have hav : ∀ g, IsRigidMotion g → Disjoint K (g '' xyCircle 1) →
      Disjoint (range F) (g '' xyCircle 1) :=
    fun g hg hd' => (hh g hg hd').mono_left subset_union_right
  have dB : Disjoint (e '' K) B := by rw [he]; exact hd (by decide : (0 : Fin 3) ≠ 1)
  have dC : Disjoint (e '' K) C := by rw [he]; exact hd (by decide : (0 : Fin 3) ≠ 2)
  refine transport F c hF h0 h1 (e.trans k) hk ?_
  intro z hz
  have hm : k (e (F z)) ∈ k '' (e '' K ∪ (B ∪ C)) := by rw [hk']; exact hz.1
  rcases k.injective.mem_set_image.mp hm with ⟨x, hx, hxe⟩ | hb | hc
  · exact hz.2 ⟨x, hx, congrArg k hxe⟩
  · exact placed_avoids hav e hei (hf 1) dB z hb
  · exact placed_avoids hav e hei (hf 2) dC z hc

end OMA.R_wp_borromean_rings_R1

namespace OMA.R_wp_borromean_rings_R1.P1

open OMA.S_wp_borromean_rings Set

def H1 : Prop :=
  let e : ℝ := ((10 : ℝ)^30)⁻¹
  let ρ := 1 - 10*e
  let k : Space := ![0,0,1]
  let d := fun x y : Space => ∑ i, (x i - y i)^2
  let grid := fun x : Space => ∀ i, |x i| ≤ 1 ∧ ∃ m : ℤ, x i = m * (e/100)
  ∃ C : Finset Space,
    (∀ c ∈ C, ∀ i, ∃ m : ℤ, c i = m * (e/20)) ∧
    (∀ c ∈ C, d c 0 ≤ ρ^2 ∧ (10*e)^2 < d c (ρ • k) ∧ (10*e)^2 < d c (-ρ • k)) ∧
    (∀ c ∈ C, ∀ a ∈ C, c ≠ a → (5*e)^2 < d c a) ∧
    ∀ p v : Space, grid p → grid v →
      d p 0 ≤ (ρ + 51*e/100)^2 → (99/100)^2 ≤ d v 0 → d v 0 ≤ (101/100)^2 →
      (∑ i, p i * v i) ≤ 2*e/100 →
      ∃ c ∈ C, ∃ j : ℕ, j < 10^12 ∧ d (p + (40*(j:ℝ)*e) • v) c ≤ (65*e/100)^2

namespace Picking

open scoped Classical
noncomputable section

/- We count permutations on a finite set of sites. Each site has a
neighborhood containing itself. Among its neighbors, a winner has
smallest rank after permutation. -/
section Counting

variable {α : Type} [Fintype α] (N : α → Finset α) (r : α → ℕ)

def Wins (σ : Equiv.Perm α) (x : α) : Prop :=
  ∀ y ∈ N x, r (σ x) ≤ r (σ y)

def Miss (S : Finset α) : Finset (Equiv.Perm α) :=
  Finset.univ.filter fun σ => ∀ x ∈ S, ¬ Wins N r σ x

lemma mem_miss {S : Finset α} {σ : Equiv.Perm α} :
    σ ∈ Miss N r S ↔ ∀ x ∈ S, ¬ Wins N r σ x := by
  simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and]

def flipAt (x y : α) (σ : Equiv.Perm α) : Equiv.Perm α :=
  (Equiv.swap x y).trans σ

omit [Fintype α] in
lemma flip_back (x y : α) (σ : Equiv.Perm α) :
    flipAt x y (flipAt x y σ) = σ := by
  ext a
  change σ (Equiv.swap x y (Equiv.swap x y a)) = σ a
  simp

omit [Fintype α] in
lemma flip_win {x y : α} {σ : Equiv.Perm α} (hx : x ∈ N x) (hy : y ∈ N x)
    (hm : ∀ a ∈ N x, r (σ y) ≤ r (σ a)) : Wins N r (flipAt x y σ) x := by
  intro a ha
  change r (σ (Equiv.swap x y x)) ≤ r (σ (Equiv.swap x y a))
  rw [Equiv.swap_apply_left]
  apply hm
  by_cases h : a = x
  · rw [h, Equiv.swap_apply_left]
    exact hy
  by_cases h' : a = y
  · rw [h', Equiv.swap_apply_right]
    exact hx
  rwa [Equiv.swap_apply_of_ne_of_ne h h']

lemma flip_miss (hself : ∀ a, a ∈ N a) {x y : α} {σ : Equiv.Perm α} {S : Finset α}
    (hy : y ∈ N x) (hd : ∀ a ∈ S, Disjoint (N x) (N a)) (hs : σ ∈ Miss N r S) :
    flipAt x y σ ∈ Miss N r S := by
  apply (mem_miss N r).mpr
  intro a ha hw
  have hfix (b : α) (hb : b ∈ N a) : flipAt x y σ b = σ b := by
    have hn := Finset.disjoint_left.mp (hd a ha)
    change σ (Equiv.swap x y b) = σ b
    rw [Equiv.swap_apply_of_ne_of_ne (show b ≠ x by
      rintro rfl
      exact hn (hself _) hb) (show b ≠ y by
      rintro rfl
      exact hn hy hb)]
  apply (mem_miss N r).mp hs a ha
  intro b hb
  rw [← hfix a (hself a), ← hfix b hb]
  exact hw b hb

/- Swap the best neighbor with x and record that neighbor. The old
misses on disjoint neighborhoods survive, and swapping back recovers
the original permutation. -/
lemma miss_step {M : ℕ} (hM : 0 < M) (hself : ∀ a, a ∈ N a)
    (hsize : ∀ a, (N a).card ≤ M) (x : α) (S : Finset α)
    (hd : ∀ a ∈ S, Disjoint (N x) (N a)) :
    (1 + 1 / (M : ℝ)) * ((Miss N r (insert x S)).card : ℝ) ≤ (Miss N r S).card := by
  let L := Miss N r (insert x S)
  let W := (Miss N r S).filter fun σ => Wins N r σ x
  have old {σ} (h : σ ∈ L) : σ ∈ Miss N r S :=
    (mem_miss N r).mpr fun a ha => (mem_miss N r).mp h a (Finset.mem_insert.mpr (Or.inr ha))
  have hu : L ∪ W ⊆ Miss N r S := by
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h | h
    · exact old h
    · exact (Finset.mem_filter.mp h).1
  have hdis : Disjoint L W := by
    apply Finset.disjoint_left.mpr
    intro σ hl hw
    exact (mem_miss N r).mp hl x (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hw).2
  have hadd := Finset.card_le_card hu
  rw [Finset.card_union_of_disjoint hdis] at hadd
  let back : α × Equiv.Perm α → Equiv.Perm α := fun p => flipAt x p.1 p.2
  have hsub : L ⊆ ((N x) ×ˢ W).image back := by
    intro σ hσ
    obtain ⟨y, hy, hm⟩ := Finset.exists_min_image (N x) (fun b => r (σ b)) ⟨x, hself x⟩
    apply Finset.mem_image.mpr
    refine ⟨(y, flipAt x y σ), Finset.mem_product.mpr ⟨hy, ?_⟩, flip_back x y σ⟩
    exact Finset.mem_filter.mpr
      ⟨flip_miss N r hself hy hd (old hσ), flip_win N r (hself x) hy hm⟩
  have hmul : L.card ≤ M * W.card := by
    have h := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product] at h
    exact h.trans (Nat.mul_le_mul_right _ (hsize x))
  have ha : (L.card : ℝ) + W.card ≤ (Miss N r S).card := by exact_mod_cast hadd
  have hb : (L.card : ℝ) ≤ (M : ℝ) * W.card := by exact_mod_cast hmul
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  rw [add_mul, one_mul, one_div]
  apply le_trans _ ha
  exact add_le_add le_rfl ((inv_mul_le_iff₀ hm).mpr hb)

lemma miss_bound {M : ℕ} (hM : 0 < M) (hself : ∀ a, a ∈ N a)
    (hsize : ∀ a, (N a).card ≤ M) (S : Finset α)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (N a) (N b)) :
    (1 + 1 / (M : ℝ))^S.card * ((Miss N r S).card : ℝ) ≤
      (Fintype.card (Equiv.Perm α) : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul]
    exact_mod_cast Finset.card_le_univ (Miss N r ∅)
  | @insert x S hx ih =>
    have sub : ∀ a ∈ S, a ∈ insert x S := fun a ha => Finset.mem_insert.mpr (Or.inr ha)
    have hx' := Finset.mem_insert_self x S
    have h := miss_step N r hM hself hsize x S (by
      intro a ha
      exact hd x hx' a (sub a ha) (by rintro rfl; contradiction))
    rw [Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left h ?_) ?_
    · positivity
    exact ih fun a ha b hb => hd a (sub a ha) b (sub b hb)

lemma block_bound {M K : ℕ} (hM : 0 < M) (hself : ∀ a, a ∈ N a)
    (hsize : ∀ a, (N a).card ≤ M) (S : Finset α) (hs : M*K ≤ S.card)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (N a) (N b)) :
    2^K * (Miss N r S).card ≤ Fintype.card (Equiv.Perm α) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : (2 : ℝ) ≤ (1 + 1 / (M : ℝ))^M := by
    calc
      (2 : ℝ) = 1 + (M : ℝ) * (1 / (M : ℝ)) := by
        rw [one_div, mul_inv_cancel₀ hm.ne']
        norm_num
      _ ≤ _ := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (M : ℝ) by
        linarith only [show (0 : ℝ) < 1 / (M : ℝ) by positivity]) M
  have hp : (2 : ℝ)^K ≤ (1 + 1 / (M : ℝ))^S.card := by
    have h := pow_le_pow_left₀ (by norm_num) hb K
    rw [← pow_mul] at h
    exact h.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hs)
  have h := (mul_le_mul_of_nonneg_right hp
    (show 0 ≤ ((Miss N r S).card : ℝ) by positivity)).trans (miss_bound N r hM hself hsize S hd)
  exact_mod_cast h

/- The union of the sets of permutations missing individual tests
has strictly fewer elements than the entire permutation group. -/
lemma select_all {τ : Type} (T : Finset τ) (hit : τ → α → Prop)
    {M K : ℕ} (hM : 0 < M) (hself : ∀ a, a ∈ N a)
    (hsize : ∀ a, (N a).card ≤ M)
    (hsymm : ∀ a b, a ∈ N b → b ∈ N a) (hT : T.card < 2^K)
    (ht : ∀ t ∈ T, ∃ S : Finset α, M*K ≤ S.card ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (N a) (N b)) ∧
      ∀ a ∈ S, hit t a) :
    ∃ P : Finset α, (∀ a ∈ P, ∀ b ∈ P, a ≠ b → b ∉ N a) ∧
      ∀ t ∈ T, ∃ a ∈ P, hit t a := by
  let rank := fun a : α => (Fintype.equivFin α a).val
  have hr : Function.Injective rank := fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)
  let bad := fun t => (Finset.univ : Finset (Equiv.Perm α)).filter
    fun σ => ¬ ∃ a, Wins N rank σ a ∧ hit t a
  let total := Fintype.card (Equiv.Perm α)
  have hbad (t) (h : t ∈ T) : 2^K * (bad t).card ≤ total := by
    obtain ⟨S, hs, hd, hh⟩ := ht t h
    have hsub : bad t ⊆ Miss N rank S := by
      intro σ hσ
      apply (mem_miss N rank).mpr
      intro a ha hw
      exact (Finset.mem_filter.mp hσ).2 ⟨a, hw, hh a ha⟩
    exact (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)).trans
      (block_bound N rank hM hself hsize S hs hd)
  have hpos : 0 < total := Fintype.card_pos
  have hint : 2^K * (T.biUnion bad).card < 2^K * total := by
    calc
      _ ≤ 2^K * ∑ t ∈ T, (bad t).card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_biUnion_le
      _ = ∑ t ∈ T, 2^K * (bad t).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _t ∈ T, total := Finset.sum_le_sum hbad
      _ = T.card * total := by rw [Finset.sum_const, smul_eq_mul]
      _ < _ := Nat.mul_lt_mul_of_pos_right hT hpos
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ T.biUnion bad := by
    by_contra! h
    have hle : (Finset.univ : Finset (Equiv.Perm α)) ⊆ T.biUnion bad := fun σ _ => h σ
    have hle' : total ≤ (T.biUnion bad).card := by
      simpa only [Finset.card_univ, total] using Finset.card_le_card hle
    exact hint.not_ge (Nat.mul_le_mul_left _ hle')
  refine ⟨Finset.univ.filter (fun a => Wins N rank σ a), ?_, ?_⟩
  · intro a ha b hb hn hba
    have ha' : Wins N rank σ a := (Finset.mem_filter.mp ha).2
    have hb' : Wins N rank σ b := (Finset.mem_filter.mp hb).2
    exact hn (σ.injective (hr (le_antisymm (ha' b hba) (hb' a (hsymm b a hba)))))
  · intro t h
    have hh : ∃ a, Wins N rank σ a ∧ hit t a := by
      by_contra hb
      exact hσ (Finset.mem_biUnion.mpr ⟨t, h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩)
    obtain ⟨a, hw, hh⟩ := hh
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hh⟩

end Counting

/- Squared Euclidean distances in the coordinates of H1. -/
def D (x y : Space) : ℝ := ∑ i, (x i - y i)^2

def ε : ℝ := ((10 : ℝ)^30)⁻¹

def ρ : ℝ := 1 - 10*ε

def pole : Space := ![0,0,1]

def Site (c : Space) : Prop :=
  (∀ i, ∃ m : ℤ, c i = m * (ε/20)) ∧
  D c 0 ≤ ρ^2 ∧ (10*ε)^2 < D c (ρ • pole) ∧ (10*ε)^2 < D c (-ρ • pole)

def Grid (x : Space) : Prop := ∀ i, |x i| ≤ 1 ∧ ∃ m : ℤ, x i = m * (ε/100)

def Test (p v : Space) : Prop :=
  D p 0 ≤ (ρ + 51*ε/100)^2 ∧ (99/100)^2 ≤ D v 0 ∧ D v 0 ≤ (101/100)^2 ∧
  (∑ i, p i * v i) ≤ 2*ε/100

def sample (p v : Space) (j : ℕ) : Space := p + (40*(j:ℝ)*ε) • v

def Hit (p v c : Space) : Prop :=
  ∃ j : ℕ, j < 10^12 ∧ D (sample p v j) c ≤ (65*ε/100)^2

lemma eps_pos : 0 < ε := by norm_num [ε]

lemma D_symm (x y : Space) : D x y = D y x := by
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma coord_bound {x y : Space} {a : ℝ} (ha : 0 ≤ a) (h : D x y ≤ a^2) (i : Fin 3) :
    |x i - y i| ≤ a := by
  rw [← sq_le_sq₀ (abs_nonneg _) ha, sq_abs]
  exact le_trans (Finset.single_le_sum (f := fun j => (x j - y j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h

/- A triangle estimate using the scaled sum of squares. -/
set_option maxHeartbeats 600000 in
lemma D_tri {x y z : Space} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : D x y ≤ a^2) (hy : D y z ≤ b^2) : D x z ≤ (a+b)^2 := by
  have h : 0 ≤ ∑ i, (b * (x i - y i) - a * (y i - z i))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < a*b by positivity)
  simp only [D, Fin.sum_univ_three] at h hx hy ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hx (show 0 ≤ b * (a+b) by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ a * (a+b) by positivity)]

/- A translated cubic grid covering exactly the needed coordinate offsets. -/
lemma box (x : Space) (h : ℝ) (hh : 0 < h) (B : ℤ) :
    ∃ Q : Finset Space, Q.card ≤ ((B + 1 - -B).toNat)^3 ∧
      ∀ y : Space, (∀ i, |y i - x i| ≤ B*h) →
        (∀ i, ∃ m : ℤ, y i - x i = m * h) → y ∈ Q := by
  let I := Finset.Icc (-B) B
  let f : (Fin 3 → ↥I) → Space := fun u i => x i + ((u i).val : ℝ) * h
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    unfold I
    simp only [Int.card_Icc, le_refl]
  · intro y hy hm
    choose m hm using hm
    have hi (i) : m i ∈ I := by
      have h' := hy i
      rw [hm, abs_le, ← neg_mul, ← Int.cast_neg] at h'
      have lo : ((-B : ℤ) : ℝ) ≤ m i := le_of_mul_le_mul_right h'.1 hh
      have up : (m i : ℝ) ≤ B := le_of_mul_le_mul_right h'.2 hh
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast lo, by exact_mod_cast up⟩
    refine Finset.mem_image.mpr ⟨fun i => ⟨m i, hi i⟩, Finset.mem_univ _, ?_⟩
    funext i
    change x i + (m i : ℝ) * h = y i
    linarith only [hm i]

lemma test_list :
    ∃ T : Finset (Space × Space), T.card < 2^1000 ∧ (∀ t ∈ T, Test t.1 t.2) ∧
      ∀ p v : Space, Grid p → Grid v → Test p v → (p,v) ∈ T := by
  obtain ⟨Q, hq, cover⟩ := box 0 (ε/100) (by norm_num [ε]) (10^32)
  have hg {p : Space} (hp : Grid p) : p ∈ Q := by
    apply cover
    · intro i
      rw [Pi.zero_apply, sub_zero]
      exact (hp i).1.trans (by norm_num [ε])
    · intro i
      rw [Pi.zero_apply, sub_zero]
      exact (hp i).2
  refine ⟨(Q ×ˢ Q).filter (fun t => Test t.1 t.2), ?_, fun _ h => (Finset.mem_filter.mp h).2,
    fun _ _ ha hb ht => Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg ha, hg hb⟩, ht⟩⟩
  apply lt_of_le_of_lt (Finset.card_filter_le _ _)
  rw [Finset.card_product]
  exact (Nat.mul_le_mul hq hq).trans_lt (by decide +kernel)

lemma site_list : ∃ A : Finset Space, ∀ x, x ∈ A ↔ Site x := by
  obtain ⟨Q, _, cover⟩ := box 0 (ε/20) (by norm_num [ε]) (10^32)
  refine ⟨Q.filter Site, fun x => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  apply cover
  · intro i
    exact (coord_bound (by norm_num [ρ, ε] : 0 ≤ ρ) hx.2.1 i).trans (by norm_num [ρ, ε])
  · intro i
    rw [Pi.zero_apply, sub_zero]
    exact hx.1 i

def nbr {A : Finset Space} (x : ↥A) : Finset ↥A :=
  Finset.univ.filter fun y => D x.val y.val ≤ (5*ε)^2

lemma mem_nbr {A : Finset Space} {x y : ↥A} :
    y ∈ nbr x ↔ D x.val y.val ≤ (5*ε)^2 := by
  simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]

lemma nbr_self {A : Finset Space} (x : ↥A) : x ∈ nbr x := by
  apply mem_nbr.mpr
  simpa [D] using sq_nonneg (5*ε)

lemma nbr_symm {A : Finset Space} (x y : ↥A) (h : x ∈ nbr y) : y ∈ nbr x := by
  rw [mem_nbr, D_symm]
  exact mem_nbr.mp h

lemma nbr_size {A : Finset Space} (hA : ∀ x, x ∈ A ↔ Site x) (x : ↥A) :
    (nbr x).card ≤ 10^7 := by
  obtain ⟨Q, hq, cover⟩ := box x.val (ε/20) (by norm_num [ε]) 100
  have hin (y : ↥A) (hy : y ∈ nbr x) : y.val ∈ Q := by
    apply cover
    · intro i
      have h : D y.val x.val ≤ (5*ε)^2 := mem_nbr.mp (nbr_symm _ _ hy)
      exact (coord_bound (by norm_num [ε] : 0 ≤ 5*ε) h i).trans (by norm_num [ε])
    · intro i
      obtain ⟨m, hm⟩ := ((hA _).mp x.property).1 i
      obtain ⟨n, hn⟩ := ((hA _).mp y.property).1 i
      exact ⟨n - m, by rw [hm, hn, Int.cast_sub, sub_mul]⟩
  have hb : (nbr x).image Subtype.val ⊆ Q := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact hin y hy
  have hs := Finset.card_le_card hb
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hs
  exact hs.trans (hq.trans (by decide +kernel))

/- At these times we have considerable slack in the radial bound. -/
set_option maxHeartbeats 600000 in
lemma sample_radius {p v : Space} (ht : Test p v) {j : ℕ} (hj : j < 10^12) :
    D (sample p v j) 0 ≤ (ρ + 54*ε/100)^2 := by
  let t := 40 * (j:ℝ) * ε
  have he := eps_pos
  have hj' : (j : ℝ) ≤ 10^12 := by exact_mod_cast hj.le
  have h0 : 0 ≤ t := by dsimp [t]; positivity
  have hu : t ≤ 40 * (10:ℝ)^12 * ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj' (by norm_num)) he.le
  have h1 : t ≤ 1/10 := hu.trans (by norm_num [ε])
  have h2 : t^2 ≤ ε/100 := (pow_le_pow_left₀ h0 hu 2).trans (by norm_num [ε])
  rcases ht with ⟨hp, _, hv, hd⟩
  have iden : D (sample p v j) 0 =
      D p 0 + 2*t*(∑ i, p i * v i) + t^2 * D v 0 := by
    simp only [D, sample, t, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    ring
  rw [iden]
  have hmid := (mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*t by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ 2*ε/100 by positivity))
  have hend := (mul_le_mul_of_nonneg_left hv (sq_nonneg t)).trans
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg (101/100 : ℝ)))
  exact (add_le_add (add_le_add hp hmid) hend).trans (by norm_num [ρ, ε])

lemma far_ordered {p v : Space} (ht : Test p v) {j l : ℕ} (hj : j < l) :
    (30*ε)^2 < D (sample p v j) (sample p v l) := by
  have h : D (sample p v j) (sample p v l) =
      (40*((l:ℝ) - j)*ε)^2 * D v 0 := by
    unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [sample, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  rw [h]
  have hl : (j:ℝ) + 1 ≤ l := by exact_mod_cast (show j + 1 ≤ l by omega)
  have he := eps_pos
  have hle : 40*ε ≤ 40*((l:ℝ) - j)*ε := by
    apply mul_le_mul_of_nonneg_right _ he.le
    linarith
  apply lt_of_lt_of_le _ (mul_le_mul (pow_le_pow_left₀ (by positivity) hle 2)
    ht.2.1 (sq_nonneg _) (sq_nonneg _))
  norm_num [ε]

lemma far {p v : Space} (ht : Test p v) {j l : ℕ} (hj : j ≠ l) :
    (30*ε)^2 < D (sample p v j) (sample p v l) := by
  rcases lt_or_gt_of_ne hj with h | h
  · exact far_ordered ht h
  rw [D_symm]
  exact far_ordered ht h

/- A fixed ball of radius 12ε excludes at most one sample. -/
def excluded (p v z : Space) : Finset ℕ :=
  (Finset.range (10^12)).filter fun j => D (sample p v j) z ≤ (12*ε)^2

lemma excluded_card {p v : Space} (ht : Test p v) (z : Space) :
    (excluded p v z).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hne
  have he : 0 < 12*ε := by norm_num [ε]
  have hi' : D (sample p v i) z ≤ (12*ε)^2 := (Finset.mem_filter.mp hi).2
  have hj' : D z (sample p v j) ≤ (12*ε)^2 := by
    rw [D_symm]
    exact (Finset.mem_filter.mp hj).2
  exact (far ht hne).not_ge ((D_tri he he hi' hj').trans (by norm_num [ε]))

lemma remaining {p v : Space} (ht : Test p v) :
    ∃ J : Finset ℕ, 10^7 * 1000 ≤ J.card ∧
      ∀ j ∈ J, j < 10^12 ∧ (12*ε)^2 < D (sample p v j) (ρ • pole) ∧
        (12*ε)^2 < D (sample p v j) (-ρ • pole) := by
  let R := Finset.range (10^12)
  let B := excluded p v (ρ • pole) ∪ excluded p v (-ρ • pole)
  have hB : B.card ≤ 1 + 1 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (excluded_card ht _) (excluded_card ht _))
  refine ⟨R \ B, ?_, ?_⟩
  · have h : (R \ B).card + (R ∩ B).card = R.card := by
      apply Finset.card_sdiff_add_card_inter
    have h' : (R ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hr : R.card = 10^12 := Finset.card_range _
    omega
  · intro j hj
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hj
    refine ⟨Finset.mem_range.mp h, lt_of_not_ge ?_, lt_of_not_ge ?_⟩
    · exact fun hbad => hn (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h, hbad⟩)))
    · exact fun hbad => hn (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨h, hbad⟩)))

lemma round_site (x : Space) :
    ∃ c : Space, (∀ i, ∃ m : ℤ, c i = m * (ε/20)) ∧ D c x ≤ (ε/20)^2 := by
  let m := fun i => ⌊x i / (ε/20) + 1/2⌋
  let c : Space := fun i => (m i : ℝ)*(ε/20)
  refine ⟨c, fun i => ⟨m i, rfl⟩, ?_⟩
  have he : 0 < ε/20 := by norm_num [ε]
  have hi (i) : (c i - x i)^2 ≤ (ε/40)^2 := by
    have hm : (m i : ℝ) ≤ x i / (ε/20) + 1/2 ∧
        x i / (ε/20) + 1/2 < (m i : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have h1 := mul_le_mul_of_nonneg_right hm.1 he.le
    have h2 := mul_lt_mul_of_pos_right hm.2 he
    rw [add_mul, div_mul_cancel₀ _ he.ne'] at h1 h2
    dsimp only [c]
    rw [sq_le_sq, abs_of_pos (by norm_num [ε] : 0 < ε/40), abs_le]
    constructor <;> linarith only [h1, h2]
  unfold D
  rw [Fin.sum_univ_three]
  linarith only [hi 0, hi 1, hi 2, sq_nonneg ε]

/- Shrink uniformly before rounding. On the entire sample region
this costs at most 0.60ε and puts the point at least 0.05ε inside. -/
lemma shrink {y : Space} (h : D y 0 ≤ (ρ + 54*ε/100)^2) :
    ∃ x : Space, D y x ≤ (60*ε/100)^2 ∧ D x 0 ≤ (ρ - ε/20)^2 := by
  let a := 60*ε/100
  let x := (1 - a) • y
  have hdiff : D y x = a^2 * D y 0 := by
    unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [x, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hx : D x 0 = (1-a)^2 * D y 0 := by
    unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [x, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  refine ⟨x, ?_, ?_⟩
  · rw [hdiff]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg a)).trans (by norm_num [a, ρ, ε])
  · rw [hx]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg (1-a))).trans (by norm_num [a, ρ, ε])

lemma clearance {y c z : Space} (hy : (12*ε)^2 < D y z)
    (hc : D y c ≤ (65*ε/100)^2) : (10*ε)^2 < D c z := by
  by_contra! h
  have h' := D_tri (by norm_num [ε] : 0 < 65*ε/100) (by norm_num [ε] : 0 < 10*ε) hc h
  exact hy.not_ge (h'.trans (by norm_num [ε]))

lemma nearby {y : Space} (h : D y 0 ≤ (ρ + 54*ε/100)^2)
    (hp : (12*ε)^2 < D y (ρ • pole)) (hn : (12*ε)^2 < D y (-ρ • pole)) :
    ∃ c : Space, Site c ∧ D y c ≤ (65*ε/100)^2 := by
  obtain ⟨x, hyx, hx⟩ := shrink h
  obtain ⟨c, hm, hc⟩ := round_site x
  have he : 0 < ε/20 := by norm_num [ε]
  have hxc : D x c ≤ (ε/20)^2 := by rw [D_symm]; exact hc
  have hyc : D y c ≤ (65*ε/100)^2 :=
    (D_tri (by norm_num [ε] : 0 < 60*ε/100) he hyx hxc).trans (by norm_num [ε])
  have hrad : D c 0 ≤ ρ^2 :=
    (D_tri he (by norm_num [ρ, ε] : 0 < ρ - ε/20) hc hx).trans (by norm_num [ρ, ε])
  exact ⟨c, ⟨hm, hrad, clearance hp hyc, clearance hn hyc⟩, hyc⟩

lemma reach {A : Finset Space} {y : Space} {x z : ↥A}
    (hx : D y x.val ≤ (65*ε/100)^2) (hz : z ∈ nbr x) :
    D y z.val ≤ (6*ε)^2 :=
  (D_tri (by norm_num [ε] : 0 < 65*ε/100) (by norm_num [ε] : 0 < 5*ε)
    hx (mem_nbr.mp hz)).trans (by norm_num [ε])

lemma separate {A : Finset Space} {p v : Space} (ht : Test p v)
    {i j : ℕ} (hne : i ≠ j) {x y : ↥A}
    (hx : D (sample p v i) x.val ≤ (65*ε/100)^2)
    (hy : D (sample p v j) y.val ≤ (65*ε/100)^2) :
    Disjoint (nbr x) (nbr y) := by
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  have h' := reach hy hzy
  rw [D_symm] at h'
  have he : 0 < 6*ε := by norm_num [ε]
  exact (far ht hne).not_ge ((D_tri he he (reach hx hzx) h').trans (by norm_num [ε]))

lemma targets {A : Finset Space} (hA : ∀ x, x ∈ A ↔ Site x) {p v : Space} (ht : Test p v) :
    ∃ S : Finset ↥A, 10^7 * 1000 ≤ S.card ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (nbr a) (nbr b)) ∧
      ∀ a ∈ S, Hit p v a.val := by
  obtain ⟨J, hJ, htJ⟩ := remaining ht
  have choose_site (j : ↥J) : ∃ x : ↥A, D (sample p v j.val) x.val ≤ (65*ε/100)^2 := by
    obtain ⟨hj, hp, hn⟩ := htJ _ j.property
    obtain ⟨c, hc, hd⟩ := nearby (sample_radius ht hj) hp hn
    exact ⟨⟨c, (hA c).mpr hc⟩, hd⟩
  choose f hf using choose_site
  have dis (i j : ↥J) (hne : i ≠ j) : Disjoint (nbr (f i)) (nbr (f j)) :=
    separate ht (fun h => hne (Subtype.ext h)) (hf i) (hf j)
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hne
    have h' := dis i j hne
    rw [h] at h'
    exact Finset.disjoint_left.mp h' (nbr_self _) (nbr_self _)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    exact hJ
  · intro a ha b hb hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact dis i j (fun h => hne (congrArg f h))
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨j.val, (htJ _ j.property).1, hf j⟩

end
end Picking

open Picking

theorem H1_holds : H1 := by
  classical
  obtain ⟨A, hA⟩ := site_list
  obtain ⟨T, hT, good, cover⟩ := test_list
  let asks := fun (t : Space × Space) (a : ↥A) => Hit t.1 t.2 a.val
  obtain ⟨P, hsep, hh⟩ := select_all nbr T asks
    (by norm_num : 0 < (10:ℕ)^7) nbr_self (nbr_size hA) nbr_symm hT
    (fun t h => targets hA (good t h))
  let C := P.image Subtype.val
  have hc (c) (h : c ∈ C) : Site c := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact (hA _).mp a.property
  refine ⟨C, fun c h => (hc c h).1, fun c h => (hc c h).2, ?_, ?_⟩
  · intro c h d h' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h'
    exact lt_of_not_ge (fun he => hsep a ha b hb
      (fun eq => hne (congrArg Subtype.val eq)) (mem_nbr.mpr he))
  · intro p v hp hv h1 h2 h3 h4
    obtain ⟨a, ha, hit⟩ := hh _ (cover p v hp hv ⟨h1, h2, h3, h4⟩)
    exact ⟨a.val, Finset.mem_image_of_mem _ ha, hit⟩

end OMA.R_wp_borromean_rings_R1.P1

namespace OMA.R_wp_borromean_rings_R1.P2

open OMA.S_wp_borromean_rings Set

def H2 : Prop :=
  let e : ℝ := ((10 : ℝ)^30)⁻¹
  let ρ := 1 - 10*e
  let β := ρ + e/2
  let k : Space := ![0,0,1]
  let d := fun x y : Space => ∑ i, (x i - y i)^2
  let B := fun (n : ℕ) (f : Space → Space) (r : ℝ) =>
    (fun x => f (e^n • x)) '' {x : Space | d x 0 ≤ r^2}
  let straight := fun (n : ℕ) (G : Space ≃ₜ Space) (f : Space → Space) =>
    ∀ x : Space, d x 0 ≤ 1 → (f (e^n • x) ∈ G '' xyCircle 1 ↔ x 0 = 0 ∧ x 1 = 0)
  ∀ C : Finset Space,
    (∀ c ∈ C, d c 0 ≤ ρ^2 ∧ (10*e)^2 < d c (ρ • k) ∧ (10*e)^2 < d c (-ρ • k)) →
    (∀ c ∈ C, ∀ a ∈ C, c ≠ a → (5*e)^2 < d c a) →
    ∀ (n : ℕ) (G : Space ≃ₜ Space) f, IsRigidMotion f →
    (if n = 0 then f = id ∧ G '' xyCircle 1 =
      {x | x 2 = 0 ∧ max |x 0| |x 1| = 1/10} else straight n G f) →
    ∃ (J : unitInterval → Space ≃ₜ Space) (A : Set (Space → Space)),
      let K := G.trans (J 1)
      Continuous (fun z : unitInterval × Space => J z.1 z.2) ∧
      Continuous (fun z : unitInterval × Space => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ B n f 1 → J t x = x) ∧
      (∀ t, ∀ x ∈ G '' xyCircle 1, J t x ∈ B n f β ∨ J t x = x) ∧
      A.Finite ∧ A.PairwiseDisjoint (fun g => B (n+1) g 1) ∧
      (∀ g ∈ A, IsRigidMotion g ∧ B (n+1) g 1 ⊆ B n f 1 ∧ straight (n+1) K g ∧
        ∀ x ∈ B (n+1) g 1, ∀ y ∈ B (n+1) g 1, dist (K.symm x) (K.symm y) ≤ 32*(1/2 : ℝ)^(n+1)) ∧
      ∀ c ∈ C, ∀ y : Space, d y c ≤ (β*e)^2 → f (e^n • y) ∈ ⋃ g ∈ A, B (n+1) g β

/-!
We work in the Euclidean coordinates of the parent. The ambient moves
in the small open set U preserve containment in a finite union of lines.
Near each new mark we compress in a direction close to the outward
normal, using a different direction at each mark. This flattens the
curve enough for radial expansion while keeping its germ straight.
-/

namespace Thread
noncomputable section

open Filter Topology Metric
open scoped RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev I := unitInterval
abbrev H := E ≃ₜ E

def PathTo (D : Set E) (F : H) : Prop :=
  ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
    Continuous (fun z : I × E => (J z.1).symm z.2) ∧
    (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ D → J t x = x) ∧ J 1 = F

lemma PathTo.id (D : Set E) : PathTo D (Homeomorph.refl E) :=
  ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, fun _ => rfl,
    fun _ _ _ => rfl, rfl⟩

lemma PathTo.trans {D : Set E} {F G : H} (p : PathTo D F) (q : PathTo D G) :
    PathTo D (F.trans G) := by
  obtain ⟨J, a, b, c, d, rfl⟩ := p
  obtain ⟨K, f, g, i, j, rfl⟩ := q
  refine ⟨fun t => (J t).trans (K t), f.comp (continuous_fst.prodMk a),
    b.comp (continuous_fst.prodMk g), ?_, ?_, rfl⟩
  · intro x
    simp only [Homeomorph.trans_apply, c, i]
  · intro t x hx
    simp only [Homeomorph.trans_apply, d t x hx, j t x hx]

lemma PathTo.off {D : Set E} {F : H} (p : PathTo D F) (x : E) (hx : x ∉ D) :
    F x = x := by
  obtain ⟨J, _, _, _, d, rfl⟩ := p
  exact d 1 x hx

lemma stays {S : Set E} {F : H} (h : ∀ x, x ∉ S → F x = x) {x : E} (hx : x ∈ S) :
    F x ∈ S := by
  by_contra hbad
  have he : F x = x := F.injective (h _ hbad)
  exact hbad (he.symm ▸ hx)

-- Obtain joint inverse continuity from compact support.
lemma makePath (D : Set E) (p : E) (r : ℝ) (f : I → E → E)
    (cf : Continuous (fun z : I × E => f z.1 z.2))
    (h0 : ∀ x, f 0 x = x) (hf : ∀ t x, x ∉ D → f t x = x)
    (hb : D ⊆ ball p r) (bij : ∀ t, Function.Bijective (f t)) :
    ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
      Continuous (fun z : I × E => (J z.1).symm z.2) ∧
      (∀ t x, J t x = f t x) := by
  let g := fun t => Equiv.ofBijective (f t) (bij t)
  let m : I × E → I × E := fun z => (z.1, f z.1 z.2)
  have cm : Continuous m := continuous_fst.prodMk cf
  have cl : IsClosedMap m := by
    intro s hs
    let T : Set (I × E) := univ ×ˢ closedBall p r
    have hT : IsCompact T := isCompact_univ.prod (isCompact_closedBall _ _)
    have ho (z : I × E) (hz : z ∉ interior T) : m z = z := by
      by_cases he : z.2 ∈ D
      · exfalso
        apply hz
        have hsub : (univ : Set I) ×ˢ ball p r ⊆ T :=
          fun _ hz => ⟨hz.1,ball_subset_closedBall hz.2⟩
        exact interior_maximal hsub (isOpen_univ.prod isOpen_ball) ⟨mem_univ _,hb he⟩
      exact Prod.ext rfl (hf _ _ he)
    have eq : m '' s = m '' (s ∩ T) ∪ (s \ interior T) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases h : y ∈ T
        · exact Or.inl ⟨y, ⟨hy, h⟩, rfl⟩
        have hn : y ∉ interior T := fun hh => h (interior_subset hh)
        rw [ho y hn]
        exact Or.inr ⟨hy, hn⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨hz, hn⟩)
        · exact ⟨y, hy.1, rfl⟩
        · exact ⟨z, hz, ho z hn⟩
    rw [eq]
    exact ((hT.inter_left hs).image cm).isClosed.union (hs.sdiff isOpen_interior)
  let u : I × E → I × E := fun z => (z.1, (g z.1).symm z.2)
  have cu : Continuous u := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    have eq : u ⁻¹' s = m '' s := by
      ext z
      constructor
      · intro hz
        exact ⟨u z, hz, Prod.ext rfl ((g z.1).apply_symm_apply z.2)⟩
      · rintro ⟨y, hy, rfl⟩
        have hu : u (m y) = y := Prod.ext rfl ((g y.1).symm_apply_apply y.2)
        rwa [mem_preimage, hu]
    rw [eq]
    exact cl _ hs
  exact ⟨fun t => ⟨g t, cf.comp (continuous_const.prodMk continuous_id),
    (continuous_snd.comp cu).comp (continuous_const.prodMk continuous_id)⟩,
    cf, continuous_snd.comp cu, fun _ _ => rfl⟩

-- In each parallel line the displacement has one-sided slope below one.
-- The intermediate value theorem on that line gives surjectivity.
lemma drift (D : Set E) (p : E) (r : ℝ) (hb : D ⊆ ball p r)
    (v : E) (φ : E → ℝ) (cf : Continuous φ) (hz : ∀ x, x ∉ D → φ x = 0)
    (M : ℝ) (hm : ∀ x, |φ x| ≤ M)
    (inc : ∀ x y : E, ∀ k : ℝ, 0 < k → x = y + k • v → φ x - φ y < k) :
    ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
      Continuous (fun z : I × E => (J z.1).symm z.2) ∧
      (∀ t x, J t x = x - (t.val * φ x) • v) := by
  let f : I → E → E := fun t x => x - (t.val * φ x) • v
  apply makePath D p r f (by unfold f; fun_prop) (by simp [f])
    (by intro t x h; simp [f, hz x h]) hb
  intro t
  have ht := t.property
  have aux (x y : E) (h : f t x = f t y) :
      t.val * φ x ≤ t.val * φ y := by
    by_contra! hn
    have he : x = y + (t.val * φ x - t.val * φ y) • v := by
      unfold f at h
      rw [sub_smul]
      calc x = x - (t.val * φ x) • v + (t.val * φ x) • v := by abel
           _ = _ := by rw [h]; abel
    have hh := inc x y _ (sub_pos.mpr hn) he
    rcases le_total (φ x) (φ y) with hle|hle
    · exact (not_le.mpr hn) (mul_le_mul_of_nonneg_left hle ht.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hle)]
  constructor
  · intro x y h
    have he := le_antisymm (aux _ _ h) (aux _ _ h.symm)
    unfold f at h
    rw [he] at h
    exact sub_left_injective h
  · intro y
    let u : ℝ → ℝ := fun k => k - t.val * φ (y + k • v)
    have cu : Continuous u := by unfold u; fun_prop
    have b (k : ℝ) : |t.val * φ (y + k • v)| ≤ M := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hm _)
    have hM : 0 ≤ M := (abs_nonneg _).trans (hm y)
    obtain ⟨k, _, hk⟩ := intermediate_value_Icc (neg_le_self hM) cu.continuousOn
      (show (0 : ℝ) ∈ Icc (u (-M)) (u M) from
        ⟨sub_nonpos.mpr (abs_le.mp (b _)).1, sub_nonneg.mpr (abs_le.mp (b _)).2⟩)
    refine ⟨y + k • v, ?_⟩
    unfold u at hk
    unfold f
    rw [← sub_eq_zero.mp hk, add_sub_cancel_right]


def e : ℝ := ((10 : ℝ)^30)⁻¹
def ρ : ℝ := 1 - 10*e
def β : ℝ := ρ + e/2
def u : ℝ := ρ + e/100
def R : ℝ := 21*e/20
def W : ℝ := 12*e/5

lemma ep : 0 < e := by norm_num [e]
lemma rp : e < R := by norm_num [e, R]
lemma wp : R < W := by norm_num [e, R, W]
lemma bp : 0 < β := by norm_num [e, β, ρ]
lemma up : u < β := by norm_num [e, β, u, ρ]
lemma b1 : β < 1 := by norm_num [e, β, ρ]

-- Specify the inverse isotopy. Its scale is nondecreasing in radius
-- and is constant on the entire closed child ball.
lemma radial (c : E) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
      Continuous (fun z : I × E => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧ (∀ t x, R ≤ ‖x-c‖ → J t x = x) ∧
      (∀ t x, ∃ k : ℝ, 0 < k ∧ x - c = k • (J t x - c)) ∧
      (∀ y : E, ‖y-c‖ ≤ e → (J 1).symm y = c + a • (y-c)) := by
  let L : I → ℝ → ℝ := fun t r =>
    1 - t.val * (1-a) * max 0 (min 1 ((R-r)/(R-e)))
  have pos (t : I) (s : ℝ) : 0 < L t s := by
    have h : t.val * (1-a) ≤ 1-a :=
      mul_le_of_le_one_left (sub_nonneg.mpr ha') t.property.2
    have hk : 0 ≤ t.val * (1-a) := mul_nonneg t.property.1 (sub_nonneg.mpr ha')
    have h' : max 0 (min 1 ((R-s)/(R-e))) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    exact sub_pos.mpr ((mul_le_of_le_one_right hk h').trans_lt (by linarith))
  have mono (t : I) : Monotone (L t) := by
    intro x y h
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl
        (div_le_div_of_nonneg_right (sub_le_sub_left h _) (sub_nonneg.mpr rp.le))))
      (mul_nonneg t.property.1 (sub_nonneg.mpr ha'))) _
  have off (t : I) (s : ℝ) (hs : R ≤ s) : L t s = 1 := by
    have h : min 1 ((R-s)/(R-e)) ≤ 0 := min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_nonneg.mpr rp.le))
    simp [L, max_eq_left h]
  let f : I → E → E := fun t x => c + L t ‖x-c‖ • (x-c)
  have fix (t : I) (x : E) (hx : x ∉ ball c R) : f t x = x := by
    rw [mem_ball, dist_eq_norm, not_lt] at hx
    simp [f, off t _ hx]
  have bij (t : I) : Function.Bijective (f t) := by
    have strict {x y : E} (h : ‖x-c‖ < ‖y-c‖) : ‖f t x - c‖ < ‖f t y - c‖ := by
      simp only [f, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (pos t _)]
      exact (mul_lt_mul_of_pos_left h (pos t _)).trans_le
        (mul_le_mul_of_nonneg_right (mono t h.le) (norm_nonneg _))
    constructor
    · intro x y h
      have he : ‖x-c‖ = ‖y-c‖ := by
        rcases lt_trichotomy ‖x-c‖ ‖y-c‖ with hl | he | hl
        · simpa [h] using strict hl
        · exact he
        · simpa [h] using strict hl
      unfold f at h
      rw [he] at h
      exact sub_left_injective (smul_right_injective E (pos t _).ne' (add_left_cancel h))
    · intro x
      let g : ℝ → ℝ := fun k => L t ‖k • (x-c)‖ * k
      have cg : Continuous g := by unfold g L; fun_prop
      have hv : 0 ≤ (L t 0)⁻¹ := (inv_pos.mpr (pos t 0)).le
      have hh : 1 ≤ g (L t 0)⁻¹ := by
        unfold g
        rw [← div_eq_mul_inv, le_div_iff₀ (pos t 0), one_mul]
        exact mono t (norm_nonneg _)
      obtain ⟨k, _, hk⟩ := intermediate_value_Icc hv cg.continuousOn
        (show (1 : ℝ) ∈ Icc (g 0) (g (L t 0)⁻¹) from ⟨by simp [g], hh⟩)
      refine ⟨c + k • (x-c), ?_⟩
      unfold f
      unfold g at hk
      rw [add_sub_cancel_left, smul_smul, hk, one_smul, add_sub_cancel]
  obtain ⟨K, ck, dk, he⟩ := makePath (ball c R) c R f (by unfold f L; fun_prop)
    (by simp [f, L]) fix Subset.rfl bij
  refine ⟨fun t => (K t).symm, dk, ck, ?_, ?_, ?_, ?_⟩
  · intro x
    apply (K 0).injective
    rw [Homeomorph.apply_symm_apply, he]
    simp [f, L]
  · intro t x hx
    apply (K t).injective
    rw [Homeomorph.apply_symm_apply, he, fix t x (by rwa [mem_ball, dist_eq_norm, not_lt])]
  · intro t x
    have hh := he t ((K t).symm x)
    rw [Homeomorph.apply_symm_apply] at hh
    refine ⟨_, pos t ‖(K t).symm x - c‖, ?_⟩
    exact sub_eq_iff_eq_add'.mpr hh
  · intro y hy
    have h : 1 ≤ (R-‖y-c‖)/(R-e) :=
      (one_le_div (sub_pos.mpr rp)).mpr (sub_le_sub_left hy _)
    change K 1 y = _
    rw [he]
    simp [f, L, min_eq_left h]


def line (p v : E) : Set E := {x | ∃ t : ℝ, x = p + t • v}

inductive Thin : Set E → Prop
  | line (p v : E) : Thin (Thread.line p v)
  | union {s t : Set E} : Thin s → Thin t → Thin (s ∪ t)
  | sub {s t : Set E} : Thin s → t ⊆ s → Thin t

-- A closed linear subspace of dimension at most two misses part of each open set.
set_option maxHeartbeats 1100000 in
lemma avoid (a b : E) {U : Set E} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ V, ∀ r s : ℝ, δ ≤ ‖x - (r • a + s • b)‖ := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] E :=
    { toFun := fun t => t 0 • a + t 1 • b
      map_add' := by intro t u; simp only [Pi.add_apply,add_smul]; abel
      map_smul' := by
        intro r t
        change (r * t 0) • a + (r * t 1) • b = r • (t 0 • a + t 1 • b)
        rw [smul_add,smul_smul,smul_smul] }
  let P := LinearMap.range L
  have hp : P ≠ ⊤ := by
    intro he
    have hs (x : E) : ∃ t, L t = x := by
      change x ∈ P
      rw [he]
      trivial
    obtain ⟨i,hi⟩ := hs (WithLp.toLp 2 ![1,0,0])
    obtain ⟨j,hj⟩ := hs (WithLp.toLp 2 ![0,1,0])
    obtain ⟨k,hk⟩ := hs (WithLp.toLp 2 ![0,0,1])
    let det := fun x y z : E =>
      x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) +
      x 2 * (y 0 * z 1 - y 1 * z 0)
    have t : det (L i) (L j) (L k) = 0 := by
      have ll (w : Fin 2 → ℝ) (r : Fin 3) : L w r = w 0 * a r + w 1 * b r := rfl
      unfold det
      simp only [ll]
      ring
    rw [hi,hj,hk] at t
    change 1*(1*1-0*0) - 0*(0*1-0*0) + 0*(0*0-1*0) = (0:ℝ) at t
    norm_num at t
  have hc := P.closed_of_finiteDimensional
  have ne : ∃ x ∈ U, x ∉ P := by
    by_contra! h
    apply hp
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := hn
    have k : Continuous (fun t : ℝ => x + t • y) := by fun_prop
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • y ∈ U := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact k.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa))
    obtain ⟨t,ht,ht'⟩ := (ev.and self_mem_nhdsWithin).exists
    have hy := P.sub_mem (h _ ht) (h _ hx)
    rw [add_sub_cancel_left] at hy
    exact (P.smul_mem_iff (show t ≠ 0 from (show 0 < t from ht').ne')).mp hy
  obtain ⟨x,hx,hp'⟩ := ne
  obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hp'
  refine ⟨U ∩ ball x (d/2), ho.inter isOpen_ball,
    ⟨x,hx,mem_ball_self (half_pos hd)⟩, inter_subset_left,
    d/2, half_pos hd, ?_⟩
  intro y hy r s
  have hm : r • a + s • b ∈ P := ⟨![r,s],rfl⟩
  have hbd : d ≤ dist (r • a + s • b) x := le_of_not_gt (fun h => hd' h hm)
  have hy' := mem_ball.mp hy.2
  rw [← dist_eq_norm, dist_comm]
  linarith [dist_triangle (r • a + s • b) y x]

-- Uniform clearance for candidate directions from c. A single line
-- costs at most one plane through the origin in direction space.
lemma Thin.gap {S : Set E} (hs : Thin S) (c : E)
    {U : Set E} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V, ∀ x ∈ S, ∀ t : ℝ, δ ≤ ‖v - t • (x-c)‖ := by
  induction hs generalizing U with
  | line p v =>
    obtain ⟨V,o,n,i,d,h,g⟩ := avoid (p-c) v ho hn
    refine ⟨V,o,n,i,d,h,?_⟩
    rintro a ha _ ⟨b,rfl⟩ t
    rw [show p + b • v - c = (p-c) + b • v by abel, smul_add, smul_smul]
    exact g a ha _ _
  | @union s t hs ht i j =>
    obtain ⟨V,o,n,k,d,h,g⟩ := i ho hn
    obtain ⟨W,o',n',k',d',h',g'⟩ := j o n
    refine ⟨W,o',n',k'.trans k,min d d',lt_min h h',?_⟩
    rintro v hv x (hx|hx) r
    · exact min_le_of_left_le (g _ (k' hv) _ hx _)
    · exact min_le_of_right_le (g' _ hv _ hx _)
  | sub hs h i =>
    obtain ⟨V,o,n,k,d,h',g⟩ := i ho hn
    exact ⟨V,o,n,k,d,h',fun v hv x hx => g v hv x (h hx)⟩

def z (h x : E) := inner ℝ h x

lemma direction {S : Set E} (hs : Thin S) (hne : S.Nonempty) (c : E) (hc : ‖c‖ ≤ ρ) :
    ∃ (h : E) (q a : ℝ), ‖h‖ = 1 ∧ 0 < q ∧ q ≤ 2 ∧
      ‖c - q • h‖ ≤ 1/1000 ∧ 0 < a ∧ a ≤ 1 ∧
      ∀ x ∈ S, 16 * a * |z h (x-c)| ≤ ‖(x-c) - z h (x-c) • h‖ := by
  obtain ⟨V,_,⟨v,hv⟩,hv',d,hd,g⟩ := hs.gap c (U := ball c (1/1000))
    isOpen_ball ⟨c,mem_ball_self (by norm_num)⟩
  have hvn : v ≠ 0 := by
    intro h
    obtain ⟨x,hx⟩ := hne
    have hh := g v hv x hx 0
    simp [h] at hh
    linarith
  have vp := norm_pos_iff.mpr hvn
  let h := ‖v‖⁻¹ • v
  have hvh : ‖v‖ • h = v := smul_inv_smul₀ vp.ne' _
  have hvb := mem_ball.mp (hv' hv)
  rw [dist_comm, dist_eq_norm] at hvb
  have vb : ‖v‖ ≤ 2 := by
    have hx : ρ ≤ 1 := by norm_num [ρ,e]
    linarith [norm_sub_norm_le c v, abs_norm_sub_norm_le c v,
      (abs_le.mp (abs_norm_sub_norm_le c v)).1]
  refine ⟨h, ‖v‖, min 1 (d/32), ?_, vp, vb, by rw [hvh]; exact hvb.le,
    lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  · unfold h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ vp.ne']
  intro x hx
  let s := z h (x-c)
  by_cases he : s = 0
  · change 16 * _ * |s| ≤ _
    rw [he, abs_zero, mul_zero]
    exact norm_nonneg _
  have he' : s / ‖v‖ ≠ 0 := div_ne_zero he vp.ne'
  have l := mul_le_mul_of_nonneg_left (g v hv x hx (s / ‖v‖)⁻¹)
    (abs_nonneg (s / ‖v‖))
  have eqn : (s / ‖v‖) • v = s • h := by unfold h; rw [div_eq_mul_inv,mul_smul]
  rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_inv_smul₀ he', eqn, norm_sub_rev] at l
  change 16 * _ * |s| ≤ ‖(x-c) - s • h‖
  apply le_trans _ l
  rw [Real.norm_eq_abs, abs_div, abs_of_pos vp, div_mul_eq_mul_div,
    le_div_iff₀ vp]
  have h₁ : 16 * min 1 (d/32) * ‖v‖ ≤ d := by
    have h₂ := mul_le_mul_of_nonneg_left vb
      (show 0 ≤ min 1 (d/32) from le_min zero_le_one (by positivity))
    linarith [min_le_right (1 : ℝ) (d/32)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg s)]


-- A slab cutoff is built by min and max of affine functions.
-- We record just the two properties needed for the endpoint maps.
def Cuts (v : E) (φ : E → ℝ) : Prop :=
  Continuous φ ∧
  (∀ x y : E, ∀ k : ℝ, 0 < k → x = y + k • v → φ x - φ y < k) ∧
  ∀ S : Set E, Thin S → Thin ((fun x => x - φ x • v) '' S)

lemma cuts_aff {v : E} {φ : E → ℝ} (h : Continuous φ)
    (ha : ∀ p u : E, ∃ a b : ℝ, ∀ t : ℝ, φ (p + t • u) = a + t*b)
    (hb : ∀ x y : E, ∀ k : ℝ, 0 < k → x = y + k • v → φ x - φ y < k) : Cuts v φ := by
  refine ⟨h,hb,?_⟩
  intro S hs
  induction hs with
  | line p w =>
    obtain ⟨a,b,h⟩ := ha p w
    apply (Thin.line (p - a • v) (w - b • v)).sub
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    refine ⟨t, ?_⟩
    dsimp only
    rw [h, add_smul, smul_sub, smul_smul]
    abel
  | union _ _ i j =>
    rw [image_union]
    exact i.union j
  | sub _ h i => exact i.sub (image_mono h)

lemma cuts_const (v : E) (r : ℝ) : Cuts v (fun _ => r) :=
  cuts_aff continuous_const (fun _ _ => ⟨r,0,by simp⟩) (by intro x y k hk _; simpa using hk)

lemma cuts_mm {v : E} {f g : E → ℝ} (a : Cuts v f) (b : Cuts v g) :
    Cuts v (fun x => min (f x) (g x)) ∧ Cuts v (fun x => max (f x) (g x)) := by
  have m (φ : E → ℝ) (h : ∀ x, φ x = f x ∨ φ x = g x) (S : Set E) (hs : Thin S) :
      Thin ((fun x => x - φ x • v) '' S) := by
    apply ((a.2.2 S hs).union (b.2.2 S hs)).sub
    rintro _ ⟨x,hx,rfl⟩
    rcases h x with hi|hi
    · exact Or.inl ⟨x,hx,by simp only [hi]⟩
    · exact Or.inr ⟨x,hx,by simp only [hi]⟩
  constructor
  · refine ⟨a.1.min b.1, ?_, m _ (fun x => min_choice _ _)⟩
    intro x y k hk he
    rcases min_choice (f y) (g y) with e|e
    · linarith [min_le_left (f x) (g x), a.2.1 _ _ k hk he]
    · linarith [min_le_right (f x) (g x), b.2.1 _ _ k hk he]
  · refine ⟨a.1.max b.1, ?_, m _ (fun x => max_choice _ _)⟩
    intro x y k hk he
    rcases max_choice (f x) (g x) with e|e
    · linarith [le_max_left (f y) (g y), a.2.1 _ _ k hk he]
    · linarith [le_max_right (f y) (g y), b.2.1 _ _ k hk he]

lemma slab (p v : E) {r : ℝ} (hr : 0 < r) (hv : ‖v‖ < r) (i : Fin 3) :
    Cuts v (fun x => 2 - |x i - p i| / r) := by
  have l := lt_of_le_of_lt (PiLp.norm_apply_le v i) hv
  rw [Real.norm_eq_abs] at l
  have h : (fun x : E => 2 - |x i - p i| / r) =
      fun x => min (2 - (x i - p i) / r) (2 + (x i - p i) / r) := by
    funext x
    rcases le_total 0 (x i - p i) with hl|hl
    · rw [abs_of_nonneg hl, min_eq_left]
      linarith [div_nonneg hl hr.le]
    · rw [abs_of_nonpos hl, neg_div, sub_neg_eq_add, min_eq_right]
      linarith [div_nonpos_of_nonpos_of_nonneg hl hr.le]
  rw [h]
  refine (cuts_mm ?_ ?_).1
  · apply cuts_aff (by fun_prop)
    · intro a b
      refine ⟨2 - (a i-p i)/r,-b i/r,?_⟩
      intro t
      simp [PiLp.add_apply, PiLp.smul_apply]
      ring
    · rintro _ y k hk rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      nlinarith [(abs_lt.mp l).1]
  · apply cuts_aff (by fun_prop)
    · intro a b
      refine ⟨2 + (a i-p i)/r,b i/r,?_⟩
      intro t
      simp [PiLp.add_apply, PiLp.smul_apply]
      ring
    · rintro _ y k hk rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      nlinarith [(abs_lt.mp l).2]

def Slide (D : Set E) (x y : E) : Prop :=
  ∃ F : H, PathTo D F ∧
    (∀ a ∉ D, ∀ᶠ w in 𝓝 a, F w = w) ∧
    (∀ᶠ a in 𝓝 x, F a = a + (y-x)) ∧
    ∀ S, Thin S → Thin (F '' S)

lemma Slide.trans {D : Set E} {x y w : E} (h : Slide D x y) (k : Slide D y w) :
    Slide D x w := by
  obtain ⟨F,p,b,f,s⟩ := h
  obtain ⟨G,q,c,g,t⟩ := k
  refine ⟨F.trans G,p.trans q,?_,?_,?_⟩
  · intro a ha
    filter_upwards [b a ha,c a ha] with y hy h'
    rw [Homeomorph.trans_apply, hy, h']
  · have ht : Tendsto F (𝓝 x) (𝓝 y) := by
      have he : F x = y := by rw [f.self_of_nhds, add_sub_cancel]
      exact he ▸ F.continuous.continuousAt (x := x)
    filter_upwards [f, ht.eventually g] with a ha hb
    rw [Homeomorph.trans_apply, hb, ha]
    abel
  · intro A a
    change Thin ((fun x => G (F x)) '' A)
    rw [← image_image]
    exact t _ (s _ a)

lemma shortSlide {D : Set E} {c : E} {r : ℝ} (hr : 0 < r) (hb : ball c (5*r) ⊆ D)
    {x y : E} (hx : ‖x-c‖ < r) (hy : ‖x-y‖ < r) : Slide D x y := by
  let v := x-y
  let f (i : Fin 3) (a : E) := 2 - |a i - c i| / r
  let φ := fun a : E => max 0 (min 1 (min (f 0 a) (min (f 1 a) (f 2 a))))
  have b : Cuts v φ := (cuts_mm (cuts_const v 0)
    (cuts_mm (cuts_const v 1) (cuts_mm (slab c v hr hy 0)
      (cuts_mm (slab c v hr hy 1) (slab c v hr hy 2)).1).1).1).2
  have one (a : E) (h : ‖a-c‖ < r) : φ a = 1 := by
    have he (i : Fin 3) : 1 ≤ f i a := by
      have hh := lt_of_le_of_lt (PiLp.norm_apply_le (a-c) i) h
      rw [Real.norm_eq_abs, PiLp.sub_apply] at hh
      unfold f
      linarith [(div_lt_one hr).mpr hh]
    unfold φ
    rw [min_eq_left (le_min (he 0) (le_min (he 1) (he 2))), max_eq_right zero_le_one]
  have off (a : E) (h : a ∉ ball c (4*r)) : φ a = 0 := by
    apply max_eq_left
    by_contra! hh
    have hs (i : Fin 3) : (a i - c i)^2 < (2*r)^2 := by
      have hk : 0 < f i a := by
        simp only [lt_min_iff] at hh
        fin_cases i
        · exact hh.2.1
        · exact hh.2.2.1
        · exact hh.2.2.2
      unfold f at hk
      have l := (div_lt_iff₀ hr).mp (show |a i - c i| / r < 2 by linarith)
      exact sq_lt_sq.mpr (by rwa [abs_of_pos (show 0 < 2*r by positivity)])
    apply h
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hs 0,hs 1,hs 2]
  have lim (a : E) : |φ a| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _ : 0 ≤ φ a)]
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨J,o,n,h⟩ := drift _ c _ Subset.rfl v φ b.1 off 1 lim b.2.1
  refine ⟨J 1, ⟨J,o,n,by simp [h], ?_,rfl⟩, ?_, ?_, ?_⟩
  · intro t a ha
    simp [h, off a (fun H => ha (hb (ball_subset_ball (show 4*r ≤ 5*r by linarith) H)))]
  · intro a ha
    have hh : 4*r < dist a c := lt_of_lt_of_le (by linarith : 4*r < 5*r)
      (not_lt.mp (fun hx => ha (hb (mem_ball.mpr hx))))
    filter_upwards [(isOpen_lt (continuous_const (y := 4*r))
      (continuous_id.dist (continuous_const (y := c)))).mem_nhds hh] with w hw
    simp [h,off w (fun he => (mem_ball.mp he).not_ge (le_of_lt hw))]
  · filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball c r by rwa [mem_ball, dist_eq_norm])]
      with a ha
    rw [h, one _ (by simpa [mem_ball, dist_eq_norm] using ha)]
    simp [v, sub_eq_add_neg]
  · intro S hs
    have he : ⇑(J 1) = fun x => x - φ x • v := by funext a; simp [h]
    rw [he]
    exact b.2.2 S hs


lemma along {D : Set E} (ho : IsOpen D) (p : I → E) (cp : Continuous p)
    (hp : ∀ t, p t ∈ D) : Slide D (p 0) (p 1) := by
  let L := fun t => Slide D (p 0) (p t)
  have hl : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho (p t) (hp t)
    have hr' : 0 < r/5 := by positivity
    have hb' : ball (p t) (5*(r/5)) ⊆ D := by rwa [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]
    filter_upwards [cp.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (p t) hr')] with s hs
    have hh : ‖p s - p t‖ < r/5 := by simpa [mem_ball,dist_eq_norm] using hs
    exact propext ⟨fun h => Slide.trans h (shortSlide hr' hb' hh hh),
      fun h => Slide.trans h (shortSlide hr' hb' (by simpa using hr') (by rwa [norm_sub_rev]))⟩
  have l : L 0 := by
    refine ⟨_,PathTo.id D,by simp,?_,?_⟩
    · simp
    · intro s hs
      simpa using hs
  exact Eq.mp (hl.apply_eq_of_preconnectedSpace 0 1) l

lemma thinFinite {S : Set E} (h : S.Finite) : Thin S := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact (Thin.line 0 0).sub (empty_subset _)
  | @insert x S _ _ i =>
    rw [insert_eq]
    exact ((Thin.line x 0).sub (singleton_subset_iff.mpr ⟨0, by simp⟩)).union i

-- Find an open set of waypoints. The line to any such point misses C.
lemma bend {C U : Set E} (hc : C.Finite) (ho : IsOpen U) (hn : U.Nonempty)
    (x : E) (hx : x ∉ C) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ w ∈ V, ∀ t : ℝ, x + t • (w-x) ∉ C := by
  let T : Set E := (fun w => w + x) ⁻¹' U
  obtain ⟨a,ha⟩ := hn
  have hT : T.Nonempty := ⟨a-x, by simpa [T]⟩
  obtain ⟨V,hv,⟨v,vm⟩,vs,d,hd,g⟩ := (thinFinite hc).gap x
    (U := T) (ho.preimage (continuous_id.add continuous_const)) hT
  refine ⟨(fun w => w - x) ⁻¹' V, hv.preimage (continuous_id.sub continuous_const),
    ⟨v+x,by simpa⟩, ?_, ?_⟩
  · intro y hy
    have hh : y - x + x ∈ U := vs hy
    simpa using hh
  · intro w hw t ht
    by_cases h : t = 0
    · simp [h,hx] at ht
    have hh := g (w-x) hw _ ht t⁻¹
    rw [add_sub_cancel_left, inv_smul_smul₀ h, sub_self, norm_zero] at hh
    exact hd.not_ge hh

def U := ball (0:E) u

lemma slide {C : Set E} (hc : C.Finite) {x y : E} (hx : x ∈ U \ C) (hy : y ∈ U \ C) :
    Slide (U \ C) x y := by
  obtain ⟨V,o,n,i,g⟩ := bend hc (U := U) isOpen_ball ⟨x,hx.1⟩ x hx.2
  obtain ⟨T,_,⟨w,hw⟩,j,h⟩ := bend hc o n y hy.2
  have hw' := i (j hw)
  have op : IsOpen (U \ C) := isOpen_ball.sdiff hc.isClosed
  let p := fun t : I => x + t.val • (w-x)
  let q := fun t : I => y + (1-t.val) • (w-y)
  have aux (a : E) (ha : a ∈ U) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
      a + s • (w-a) ∈ U := by
    rw [show a + s • (w-a) = (1-s) • a + s • w by rw [sub_smul,one_smul,smul_sub]; abel]
    exact convex_ball (0:E) u ha hw' (sub_nonneg.mpr h1) h0 (by ring)
  have l := along op p (by unfold p; fun_prop) (fun t =>
    ⟨aux _ hx.1 _ t.property.1 t.property.2, g w (j hw) _⟩)
  have r := along op q (by unfold q; fun_prop) (fun t =>
    ⟨aux _ hy.1 _ (sub_nonneg.mpr t.property.2) (sub_le_self _ t.property.1), h w hw _⟩)
  simp [p,q] at l r
  exact l.trans r


def Germ (S : Set E) (p : E) : Prop :=
  ∃ v : E, v ≠ 0 ∧ ∀ᶠ x in 𝓝 p, x ∈ S ↔ x ∈ line p v

lemma Germ.move {S : Set E} {p q : E} (h : Germ S p) (F : H)
    (ht : ∀ᶠ x in 𝓝 p, F x = x + (q-p)) : Germ (F '' S) q := by
  obtain ⟨v,hv,g⟩ := h
  have e : F p = q := by rw [ht.self_of_nhds, add_sub_cancel]
  have tend : Tendsto F.symm (𝓝 q) (𝓝 p) := by
    simpa only [ContinuousAt,← e, Homeomorph.symm_apply_apply] using
      (F.symm.continuous.continuousAt (x := q))
  refine ⟨v,hv,?_⟩
  filter_upwards [tend.eventually g,tend.eventually ht] with x hx hh
  rw [Homeomorph.apply_symm_apply] at hh
  rw [Homeomorph.image_eq_preimage_symm,mem_preimage,hx]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k, by rw [hh,hk]; abel⟩
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    calc F.symm x = F.symm x + (q-p) - (q-p) := by abel
         _ = _ := by rw [← hh,hk]; abel

lemma Germ.more {S : Set E} {p : E} (h : Germ S p) (hp : p ∈ U)
    {C : Set E} (hc : C.Finite) :
    ∃ q ∈ U \ C, Germ S q := by
  obtain ⟨v,hv,g⟩ := h
  let f := fun t : ℝ => p + t • v
  have cf : Continuous f := by unfold f; fun_prop
  have hf : Tendsto f (𝓝 0) (𝓝 p) := by simpa [f,ContinuousAt] using (cf.continuousAt (x := 0))
  let V := {x | x ∈ S ↔ x ∈ line p v}
  have ho : IsOpen ((U ∩ interior V) \ (C \ {p})) :=
    (isOpen_ball.inter isOpen_interior).sdiff ((hc.subset (show C \ {p} ⊆ C from fun _ hh => hh.1)).isClosed)
  have hm : p ∈ (U ∩ interior V) \ (C \ {p}) :=
    ⟨⟨hp,mem_interior_iff_mem_nhds.mpr g⟩,by simp⟩
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ∈ (U ∩ interior V) \ (C \ {p}) :=
    by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact hf (ho.mem_nhds hm)
  obtain ⟨t,ht,he⟩ := (ev.and self_mem_nhdsWithin).exists
  have hne : f t ≠ p := by
    intro h
    have h' : t • v = 0 := add_left_cancel (show p + t • v = p + 0 by simpa [f] using h)
    exact (smul_eq_zero.mp h').elim (show t ≠ 0 from (show 0 < t from he).ne') hv
  refine ⟨f t,⟨ht.1.1,fun a => ht.2 ⟨a,hne⟩⟩,v,hv,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp ht.1.2] with x hx
  change x ∈ S ↔ x ∈ line p v at hx
  rw [hx]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k-t, by unfold f; rw [sub_smul]; abel⟩
  · rintro ⟨k,rfl⟩
    exact ⟨t+k, by unfold f; rw [add_smul]; abel⟩

def Parent := ball (0:E) 1

-- Add one germ at a time. An existing open straight subarc always
-- provides a spare point distinct from the finitely many fixed marks.
lemma place (S C : Set E) (hc : C.Finite) (hcu : C ⊆ U)
    (thin : Thin (S ∩ Parent)) (start : ∃ p ∈ U, Germ S p) :
    ∃ F : H, PathTo U F ∧ Thin ((F '' S) ∩ Parent) ∧
      (∀ c ∈ C, Germ (F '' S) c) ∧ (∃ p ∈ U, Germ (F '' S) p) := by
  induction C, hc using Set.Finite.induction_on with
  | empty =>
    refine ⟨_,PathTo.id U,?_,by simp,by simpa using start⟩
    simpa using thin
  | @insert c C h f i =>
    have hsub : C ⊆ U := (subset_insert c C).trans hcu
    obtain ⟨F,hf,g,k,x,xu,xg⟩ := i hsub
    obtain ⟨p,hp,pg⟩ := xg.more xu f
    obtain ⟨G,j,off,loc,pl⟩ := slide f hp ⟨hcu (mem_insert _ _),h⟩
    have hj : PathTo U G := by
      obtain ⟨J,a,b,d,e,rfl⟩ := j
      exact ⟨J,a,b,d,fun t y hy => e t y (fun z => hy z.1),rfl⟩
    have hP : U ⊆ Parent := ball_subset_ball (up.trans b1).le
    refine ⟨_,hf.trans hj,?_,?_⟩
    · change Thin (((fun x => G (F x)) '' S) ∩ Parent)
      rw [← image_image]
      apply (pl _ g).sub
      rintro _ ⟨⟨y,hy,rfl⟩,hz⟩
      refine ⟨y,⟨hy,?_⟩,rfl⟩
      by_contra hn
      rw [hj.off y (fun a => hn (hP a))] at hz
      contradiction
    · suffices a : ∀ y ∈ insert c C, Germ ((F.trans G) '' S) y from
        ⟨a,c,hcu (mem_insert _ _),a c (mem_insert _ _)⟩
      intro y hy
      change Germ ((fun x => G (F x)) '' S) y
      rw [← image_image]
      rcases mem_insert_iff.mp hy with rfl|hy
      · exact pg.move G loc
      apply (k y hy).move G
      simpa using off y (fun a => a.2 hy)


-- Trim the axial displacement by the distance to the support boundary.
-- Away from that boundary the final map scales the axial coordinate by a.
def cap (x : E) : ℝ := max 0 (W - ‖x‖)
def clamp (h x : E) : ℝ := max (-(cap x)) (min (cap x) (z h x))

lemma zp {h : E} (hh : ‖h‖ = 1) (x : E) (s : ℝ) :
    z h (x + s • h) = z h x + s := by
  simp [z, inner_add_right, real_inner_smul_right, hh]

lemma cap_le (x y : E) : cap x ≤ cap y + ‖x-y‖ := by
  unfold cap
  apply max_le
  · exact add_nonneg (le_max_left _ _) (norm_nonneg _)
  · linarith [norm_sub_norm_le y x, norm_sub_rev x y, le_max_right 0 (W-‖y‖)]

lemma clamp_bounds (h x : E) :
    min 0 (z h x) ≤ clamp h x ∧ clamp h x ≤ max 0 (z h x) := by
  have hc : 0 ≤ cap x := le_max_left _ _
  exact ⟨le_max_of_le_right (le_min ((min_le_left _ _).trans hc) (min_le_right _ _)),
    max_le (le_max_of_le_left (neg_nonpos.mpr hc))
      ((min_le_right _ _).trans (le_max_right _ _))⟩

lemma squeeze (c h : E) (hh : ‖h‖ = 1) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ J : I → H, Continuous (fun p : I × E => J p.1 p.2) ∧
      Continuous (fun p : I × E => (J p.1).symm p.2) ∧
      (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ ball c W → J t x = x) ∧
      ∀ t x, J t x = x - (t.val * ((1-a) * clamp h (x-c))) • h := by
  let φ := fun x : E => (1-a) * clamp h (x-c)
  have off (x : E) (hx : x ∉ ball c W) : φ x = 0 := by
    rw [mem_ball,dist_eq_norm,not_lt] at hx
    have he : cap (x-c) = 0 := max_eq_left (sub_nonpos.mpr hx)
    simp [φ,clamp,he]
  have bound (x : E) : |φ x| ≤ W := by
    have hc : 0 ≤ cap (x-c) := le_max_left _ _
    have h' : |clamp h (x-c)| ≤ cap (x-c) :=
      abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hc) (min_le_left _ _)⟩
    unfold φ
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ha')]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ha.le)).trans
      (h'.trans (max_le (by norm_num [W,e]) (sub_le_self _ (norm_nonneg _))))
  have inc (x y : E) (k : ℝ) (hk : 0 < k) (he : x = y + k • h) :
      φ x - φ y < k := by
    have e1 : x-c = (y-c) + k • h := by rw [he]; abel
    have e2 : ‖(x-c)-(y-c)‖ = k := by
      rw [e1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk, hh, mul_one]
    have h1 := cap_le (x-c) (y-c)
    have h2 := cap_le (y-c) (x-c)
    rw [e2] at h1
    rw [norm_sub_rev,e2] at h2
    have e3 : z h (x-c) = z h (y-c) + k := by rw [e1,zp hh]
    have h3 : clamp h (x-c) ≤ clamp h (y-c) + k := by
      unfold clamp
      rw [← max_add_add_right, ← min_add_add_right]
      exact max_le_max (by linarith) (min_le_min h1 e3.le)
    unfold φ
    rw [← mul_sub]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show clamp h (x-c) - clamp h (y-c) ≤ k by linarith) (sub_nonneg.mpr ha'))
      (by nlinarith)
  obtain ⟨J,u,v,l⟩ := drift (ball c W) c W Subset.rfl h φ
    (by unfold φ clamp cap z; fun_prop) off W bound inc
  exact ⟨J,u,v,by simp [l],by intro t x hx; simp [l,off x hx],l⟩

lemma z_bound {h : E} (hh : ‖h‖ = 1) (x : E) : |z h x| ≤ ‖x‖ := by
  simpa [z,hh] using abs_real_inner_le_norm h x

lemma clamp_eq {h : E} (hh : ‖h‖ = 1) {x : E} (hx : ‖x‖ ≤ W/2) :
    clamp h x = z h x := by
  have hc : |z h x| ≤ cap x :=
    (z_bound hh x).trans (le_max_of_le_right (by linarith))
  rw [clamp, min_eq_right (abs_le.mp hc).2, max_eq_right (abs_le.mp hc).1]

lemma on_germ {S : Set E} {c h : E} (hh : ‖h‖ = 1) (g : Germ S c)
    {a : ℝ} (ha : 0 < a) {F : H} (he : ∀ x, F x = x - ((1-a) * clamp h (x-c)) • h) :
    Germ (F '' S) c := by
  obtain ⟨v,hv,hg⟩ := g
  let L := fun x : E => x - ((1-a)*z h x) • h
  have zl (x : E) : z h (L x) = a * z h x := by
    unfold L z
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh]
    ring
  have inj : Function.Injective L := by
    intro x y heq
    have hz : z h x = z h y :=
      mul_left_cancel₀ ha.ne' (by rw [← zl, ← zl, heq])
    unfold L at heq
    rw [hz] at heq
    exact sub_left_injective heq
  have sm (t : ℝ) : L (t • v) = t • L v := by
    unfold L z
    rw [real_inner_smul_right,mul_left_comm,smul_sub,smul_smul]
  have eg : ∀ᶠ x in 𝓝 c, F x - c = L (x-c) := by
    filter_upwards [ball_mem_nhds c (show 0 < W/2 by norm_num [W,e])] with x hx
    have hs := (mem_ball.mp hx).le
    rw [dist_eq_norm] at hs
    rw [he,clamp_eq hh hs]
    unfold L
    abel
  have l0 : L 0 = 0 := by simp [L,z]
  have fc := eg.self_of_nhds
  rw [sub_self, l0, sub_eq_zero] at fc
  have tn : Tendsto F.symm (𝓝 c) (𝓝 c) := by
    have h : F.symm c = c := F.symm_apply_eq.mpr fc.symm
    simpa [ContinuousAt,h] using F.symm.continuous.continuousAt (x := c)
  refine ⟨L v,fun h => hv (inj (h.trans l0.symm)),?_⟩
  filter_upwards [tn.eventually hg,tn.eventually eg] with x hx xe
  rw [Homeomorph.apply_symm_apply] at xe
  rw [Homeomorph.image_eq_preimage_symm,mem_preimage,hx]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,sub_eq_iff_eq_add'.mp (by rw [xe,hr,add_sub_cancel_left,sm])⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,sub_eq_iff_eq_add'.mp (inj (by rw [← xe,hr,add_sub_cancel_left,sm]))⟩


lemma plane_error {h c : E} {q : ℝ} (err : ‖c - q • h‖ ≤ 1/1000) {x : E}
    (hx : ‖x‖ ≤ W) :
    |‖c+x‖^2 - ‖c‖^2 - ‖x‖^2 - 2*q*z h x| ≤ W/500 := by
  have he := (abs_real_inner_le_norm (c-q • h) x).trans
    (mul_le_mul err hx (norm_nonneg _) (by norm_num))
  rw [inner_sub_left,real_inner_smul_left] at he
  rw [norm_add_sq_real]
  unfold z
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

lemma u_bound {h c : E} {q : ℝ} (err : ‖c - q • h‖ ≤ 1/1000)
    {x : E} (hx : ‖x‖ ≤ W) (hu : ‖c+x‖ ≤ u) :
    2*q*z h x ≤ u^2 - ‖c‖^2 + W/500 := by
  have hs := (abs_le.mp (plane_error err hx)).1
  linarith [sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hu) |>.mpr hu, sq_nonneg ‖x‖]

lemma safe {h c : E} {q : ℝ} (err : ‖c - q • h‖ ≤ 1/1000)
    {x : E} (hx : ‖x‖ ≤ W)
    (hz : 2*q*z h x ≤ u^2 - ‖c‖^2 + 3*e/5) :
    ‖c+x‖ ≤ β := by
  have he := (abs_le.mp (plane_error err hx)).2
  have hw := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx)).mpr hx
  have he' : u^2 + W^2 + W/500 + 3*e/5 ≤ β^2 := by norm_num [u,W,e,ρ,β]
  apply (sq_le_sq₀ (norm_nonneg _) bp.le).mp
  linarith

lemma drift_safe {h c x : E} {q a : ℝ} (hh : ‖h‖ = 1) (hq : 0 < q)
    (hc : ‖c‖ ≤ ρ) (err : ‖c - q • h‖ ≤ 1/1000)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hx : ‖x‖ ≤ W) (hu : ‖c+x‖ ≤ u) (t : I)
    (hy : ‖x - (t.val * ((1-a)*clamp h x)) • h‖ ≤ W) :
    ‖c + (x - (t.val * ((1-a)*clamp h x)) • h)‖ ≤ β := by
  apply safe err hy
  have ht := t.property
  have z' : z h (x - (t.val * ((1-a)*clamp h x)) • h) =
      z h x - t.val * ((1-a)*clamp h x) := by
    simp [z,inner_sub_right,real_inner_smul_right,hh]
  rw [z']
  have l : z h x - t.val * ((1-a)*clamp h x) ≤ max 0 (z h x) := by
    have k : 0 ≤ t.val*(1-a) := mul_nonneg ht.1 (sub_nonneg.mpr ha')
    have k' : t.val*(1-a) ≤ 1 := mul_le_one₀ ht.2 (sub_nonneg.mpr ha') (by linarith)
    have b := mul_le_mul_of_nonneg_left (clamp_bounds h x).1 k
    rw [← mul_assoc]
    rcases le_total 0 (z h x) with m|m
    · rw [min_eq_left m] at b
      rw [max_eq_right m]
      linarith
    · rw [min_eq_right m] at b
      rw [max_eq_left m]
      nlinarith
  apply (mul_le_mul_of_nonneg_left l (show 0 ≤ 2*q by positivity)).trans
  rcases max_choice 0 (z h x) with he|he
  · rw [he,mul_zero]
    have hu' : ‖c‖ ≤ u := hc.trans (by norm_num [u,ρ,e])
    linarith [(sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hu')).mpr hu', ep]
  rw [he]
  linarith [u_bound err hx hu,show W/500 ≤ 3*e/5 by norm_num [W,e]]

-- The original point c+x lies in the smaller open set. After axial
-- compression it lies at c+k y and has local radius at most R.
-- If the enlarged point c+y might protrude, the original positive
-- axial component was small enough that the cutoff did not intervene.
set_option maxHeartbeats 700000 in
lemma cap_safe {h c x : E} {q a : ℝ} (hh : ‖h‖ = 1) (hq : 0 < q) (hq' : q ≤ 2)
    (hc : ‖c‖ ≤ ρ) (err : ‖c - q • h‖ ≤ 1/1000)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hx : ‖x‖ ≤ W) (hu : ‖c+x‖ ≤ u)
    (gap : 16*a*|z h x| ≤ ‖x - z h x • h‖)
    {y : E} (hy : ‖y‖ ≤ R) {k : ℝ} (hk : 0 < k)
    (hd0 : ‖x - ((1-a)*clamp h x) • h‖ ≤ R)
    (he : x - ((1-a)*clamp h x) • h = k • y) :
    ‖c+y‖ ≤ β := by
  by_cases inner : ‖c‖ ≤ ρ - 11*e/20
  · exact (norm_add_le _ _).trans (by unfold R at hy; unfold β; linarith)
  apply safe err (hy.trans wp.le)
  have hz0 := u_bound err hx hu
  have low : 99/100 ≤ q := by
    have hv : ‖q • h‖ = q := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq,hh,mul_one]
    have hl : ρ - 11*e/20 > 999/1000 := by norm_num [ρ,e]
    linarith [norm_sub_norm_le c (q • h)]
  have zle : z h x ≤ 3*e/5 := by
    have l : (ρ - 11*e/20)^2 ≤ ‖c‖^2 :=
      (sq_le_sq₀ (by norm_num [ρ,e]) (norm_nonneg _)).mpr (le_of_not_ge inner)
    have hd : u^2 - (ρ - 11*e/20)^2 + W/500 < 2*(99/100)*(3*e/5) :=
      by norm_num [u,ρ,W,e]
    by_contra! hn
    have hl := mul_le_mul_of_nonneg_left low (show 0 ≤ 3*e/5 from by have := ep; positivity)
    nlinarith [mul_lt_mul_of_pos_left hn hq]
  have zrel : z h x - (1-a)*clamp h x = k*z h y := by
    have e0 := congrArg (z h) he
    simpa [z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hh] using e0
  have hc' : ‖c‖^2 ≤ u^2 := by
    have h : ‖c‖ ≤ u := hc.trans (by norm_num [u,ρ,e])
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
  by_cases hz : z h y ≤ 0
  · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*q by positivity) hz, ep]
  have pos : 0 < z h x := by
    by_contra! hn
    have hl := (clamp_bounds h x).1
    rw [min_eq_right hn] at hl
    have hb := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha')
    nlinarith [mul_pos hk (lt_of_not_ge hz)]
  have hd : z h x ≤ cap x := by
    by_contra! hn
    have he' : clamp h x = cap x :=
      by unfold clamp; rw [min_eq_left hn.le, max_eq_right (neg_le_self (show 0 ≤ cap x from le_max_left _ _))]
    have hca : 0 ≤ cap x := le_max_left _ _
    have hd' := norm_sub_norm_le x (((1-a)*clamp h x) • h)
    rw [norm_smul, Real.norm_eq_abs, he', hh, mul_one,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha') hca)] at hd'
    rw [he'] at hd0
    have hkb := mul_le_of_le_one_left hca (sub_le_self 1 ha.le)
    linarith [show W - ‖x‖ ≤ cap x from le_max_right _ _,
      show R + 2*(3*e/5) < W by norm_num [R,W,e]]
  have he' : clamp h x = z h x := by
    unfold clamp
    rw [min_eq_right hd, max_eq_right ((neg_nonpos.mpr (show 0 ≤ cap x from le_max_left _ _)).trans pos.le)]
  rw [he'] at he zrel
  have heq : x - z h x • h = k • (y - z h y • h) := by
    rw [smul_sub,smul_smul,← he,← zrel,sub_smul]
    abel
  rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos hk,abs_of_pos pos] at gap
  have hs : ‖y - z h y • h‖ ≤ 2*R := by
    have h' := norm_sub_le y (z h y • h)
    rw [norm_smul,Real.norm_eq_abs,hh,mul_one] at h'
    linarith [z_bound hh y]
  have hh' : 16*z h y ≤ 2*R := by
    apply le_of_mul_le_mul_left _ hk
    linarith [mul_le_mul_of_nonneg_left hs hk.le]
  have hw := mul_le_mul_of_nonneg_right hq' (lt_of_not_ge hz).le
  linarith [show R = 21*e/20 from rfl,ep]

lemma reschedule (a b : ℝ) (hab : a < b) :
    ∃ u : unitInterval → unitInterval, Continuous u ∧
      (∀ t : unitInterval, t.val ≤ a → u t = 0) ∧
      (∀ t : unitInterval, b ≤ t.val → u t = 1) := by
  let f := fun t : unitInterval => max 0 (min 1 ((t.val - a) / (b - a)))
  have hf (t : unitInterval) : f t ∈ unitInterval :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun t => ⟨f t, hf t⟩, ?_, ?_, ?_⟩
  · have h : Continuous f := by unfold f; fun_prop
    exact h.subtype_mk _
  · intro t ht
    apply Subtype.ext
    change max 0 (min 1 ((t.val - a) / (b - a))) = 0
    exact max_eq_left (min_le_of_right_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le)))
  · intro t ht
    apply Subtype.ext
    change max 0 (min 1 ((t.val - a) / (b - a))) = 1
    rw [min_eq_left ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub ht le_rfl)),
      max_eq_right zero_le_one]


def Core := closedBall (0:E) β

-- The trace bound is needed for curve points only. Concatenate in
-- time so that all the squeezing is complete before any expansion.
def Step (S D : Set E) (F : H) : Prop :=
  ∃ J : I → H, Continuous (fun z : I × E => J z.1 z.2) ∧
    Continuous (fun z : I × E => (J z.1).symm z.2) ∧
    (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ D → J t x = x) ∧
    (∀ t, ∀ x ∈ S, J t x ∈ Core ∨ J t x = x) ∧ J 1 = F

lemma Step.off {S D : Set E} {F : H} (s : Step S D F) (x : E) (hx : x ∉ D) :
    F x = x := by
  obtain ⟨J,_,_,_,d,_,rfl⟩ := s
  exact d 1 x hx

lemma Step.trans {S D : Set E} {F G : H} (p : Step S D F) (q : Step (F '' S) D G) :
    Step S D (F.trans G) := by
  obtain ⟨J, a, b, c, d, e, rfl⟩ := p
  obtain ⟨K, f, g, i, j, k, rfl⟩ := q
  obtain ⟨u,cu,u0,u1⟩ := reschedule 0 (1/2) (by norm_num)
  obtain ⟨v,cv,v0,v1⟩ := reschedule (1/2) 1 (by norm_num)
  have h (t : I) (r : t.val ≤ 1/2) (x : E) : K (v t) x = x := by rw [v0 t r, i]
  have cu' : Continuous (fun z : I × E => (u z.1,z.2)) :=
    (cu.comp continuous_fst).prodMk continuous_snd
  have cv' : Continuous (fun z : I × E => (v z.1,z.2)) :=
    (cv.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun t => (J (u t)).trans (K (v t)),
    f.comp ((cv.comp continuous_fst).prodMk (a.comp cu')),
    b.comp ((cu.comp continuous_fst).prodMk (g.comp cv')),?_,?_,?_,?_⟩
  · intro x
    rw [Homeomorph.trans_apply, h _ (by norm_num),u0 0 le_rfl,c]
  · intro t x hx
    rw [Homeomorph.trans_apply, d _ _ hx, j _ _ hx]
  · intro t x hx
    simp only [Homeomorph.trans_apply]
    rcases le_total t.val (1/2) with hl|hl
    · rw [h _ hl]
      exact e _ _ hx
    rw [u1 t hl]
    rcases k (v t) _ (mem_image_of_mem _ hx) with hm|he
    · exact Or.inl hm
    rw [he]
    exact e 1 x hx
  · dsimp only
    rw [u1 1 (by norm_num),v1 1 le_rfl]

lemma Step.mono {S D T : Set E} {F : H} (p : Step S D F) (h : D ⊆ T) : Step S T F := by
  obtain ⟨J, a, b, c, d, e, rfl⟩ := p
  exact ⟨J,a,b,c,fun t x hx => d t x (fun i => hx (h i)),e,rfl⟩

def Done (S : Set E) (P : E → Space) (l : ℝ) (c : E) (F : H) : Prop :=
  ∃ v : E, v ≠ 0 ∧
    (∀ x ∈ closedBall c e, x ∈ F '' S ↔ x ∈ line c v) ∧
    ∀ x ∈ closedBall c e, ∀ y ∈ closedBall c e, dist (P (F.symm x)) (P (F.symm y)) ≤ l

lemma enlarge {S : Set E} {c : E} {l : ℝ} (hl : 0 < l)
    {P : E → Space} (cp : Continuous P) (g : Germ S c)
    (hs : ∀ x ∈ S, ‖x-c‖ ≤ R →
      ∀ y : E, ‖y-c‖ ≤ R → ∀ k : ℝ, 0 < k → x-c = k • (y-c) → ‖y‖ ≤ β) :
    ∃ F, Step S (ball c W) F ∧ Done S P l c F := by
  obtain ⟨v,hv,hv'⟩ := g
  have ht := cp.continuousAt (x := c) |>.preimage_mem_nhds
    (ball_mem_nhds (P c) (half_pos hl))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hv' ht)
  let a := min 1 r
  have ha : 0 < a := lt_min zero_lt_one hr
  obtain ⟨J,cf,ci,h0,off,ray,at1⟩ := radial c a ha (min_le_left _ _)
  have small (x : E) (hx : x ∈ closedBall c e) :
      (J 1).symm x = c + a • (x-c) ∧
      ((J 1).symm x ∈ S ↔ (J 1).symm x ∈ line c v) ∧
      dist (P ((J 1).symm x)) (P c) < l/2 := by
    rw [mem_closedBall,dist_eq_norm] at hx
    refine ⟨at1 _ hx,hb ?_⟩
    rw [mem_ball,dist_eq_norm,at1 _ hx,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_lt_of_lt_one_right ha (hx.trans_lt (by norm_num [e]))).trans_le (min_le_right _ _)
  refine ⟨J 1, ⟨J,cf,ci,h0,?_,?_,rfl⟩, v,hv,?_,?_⟩
  · intro t x hx
    rw [mem_ball,dist_eq_norm,not_lt] at hx
    exact off t x (wp.le.trans hx)
  · intro t x hx
    rcases le_or_gt R ‖x-c‖ with h|h
    · exact Or.inr (off _ _ h)
    left
    have hm : J t x ∈ ball c R := stays (F := J t)
      (by intro y hy; rw [mem_ball,dist_eq_norm,not_lt] at hy; exact off _ _ hy)
      (by rwa [mem_ball,dist_eq_norm])
    rw [mem_ball,dist_eq_norm] at hm
    obtain ⟨k,hk,he⟩ := ray t x
    rw [Core,mem_closedBall,dist_zero_right]
    exact hs _ hx h.le _ hm.le k hk he
  · intro x hx
    obtain ⟨m,n,_⟩ := small x hx
    rw [Homeomorph.image_eq_preimage_symm,mem_preimage,n,m]
    constructor
    · rintro ⟨k,hk⟩
      have h := add_left_cancel hk
      exact ⟨a⁻¹*k,sub_eq_iff_eq_add'.mp
        (by rw [mul_smul,← h, inv_smul_smul₀ ha.ne'])⟩
    · rintro ⟨k,hk⟩
      exact ⟨a*k,by rw [hk,add_sub_cancel_left,smul_smul]⟩
  · intro x hx y hy
    have h := dist_triangle_right (P ((J 1).symm x)) (P ((J 1).symm y)) (P c)
    linarith [(small x hx).2.2,(small y hy).2.2]


lemma localStep {S : Set E} {P : E → Space} (cp : Continuous P) {l : ℝ} (hl : 0 < l)
    {c : E} (hc : ‖c‖ ≤ ρ) (g : Germ S c)
    (thin : Thin (S ∩ Parent)) (hu : ∀ x ∈ S, x ∈ ball c W → ‖x‖ ≤ u) :
    ∃ F, Step S (ball c W) F ∧ Done S P l c F := by
  have sub (x : E) (h : x ∈ ball c W) : x ∈ Parent := by
    rw [mem_ball,dist_eq_norm] at h
    rw [Parent,mem_ball,dist_zero_right]
    linarith [norm_sub_norm_le x c,show W+ρ < 1 by norm_num [W,ρ,e]]
  have ne : (S ∩ Parent).Nonempty := by
    obtain ⟨v,_,h⟩ := g
    exact ⟨c,h.self_of_nhds.mpr ⟨0,by simp⟩,sub c (mem_ball_self (by norm_num [W,e]))⟩
  obtain ⟨h,q,a,hh,hq,hq',err,ha,ha',gap⟩ := direction thin ne c hc
  obtain ⟨J,cf,ci,h0,fix,he⟩ := squeeze c h hh ha ha'
  have move (t : I) (x : E) : J t x - c =
      (x-c) - (t.val * ((1-a) * clamp h (x-c))) • h := by rw [he]; abel
  have m (x : E) : J 1 x - c = (x-c) - ((1-a)*clamp h (x-c)) • h := by
    simpa using move 1 x
  have ht : Step S (ball c W) (J 1) := by
    refine ⟨J,cf,ci,h0,fix,?_,rfl⟩
    intro t x hx
    by_cases hb : x ∈ ball c W
    · left
      have hm := stays (F := J t) (fix t) hb
      have hu' := hu x hx hb
      rw [mem_ball,dist_eq_norm] at hb hm
      rw [move] at hm
      have h' := drift_safe hh hq hc err ha ha' hb.le
        (by simpa using hu') t hm.le
      rw [← move,add_sub_cancel] at h'
      simpa [Core] using h'
    exact Or.inr (fix t x hb)
  have gf : Germ (J 1 '' S) c :=
    on_germ hh g ha (by intro x; simpa using he 1 x)
  have safe' (x : E) (hx : x ∈ J 1 '' S) (hr : ‖x-c‖ ≤ R) (y : E) (hy : ‖y-c‖ ≤ R)
      (k : ℝ) (hk : 0 < k) (eq : x-c = k • (y-c)) : ‖y‖ ≤ β := by
    obtain ⟨b,hb,rfl⟩ := hx
    have hb' : b ∈ ball c W := by
      by_contra h
      rw [fix 1 _ h] at hr
      exact h (by rw [mem_ball,dist_eq_norm]; exact hr.trans_lt wp)
    have hh' := hu _ hb hb'
    have t := gap b ⟨hb,sub b hb'⟩
    rw [mem_ball,dist_eq_norm] at hb'
    rw [m] at hr eq
    simpa using cap_safe hh hq hq' hc err ha ha' hb'.le (by simpa using hh') t hy hk hr eq
  obtain ⟨F,hF,v,hv,he',hd⟩ := enlarge hl
    (cp.comp (J 1).symm.continuous) gf safe'
  refine ⟨_, ht.trans hF, v,hv,?_, hd⟩
  intro x hx
  change x ∈ (fun y => F (J 1 y)) '' S ↔ _
  rw [← image_image,he' _ hx]

lemma symm_of_agree {S : Set E} {F K : E ≃ₜ E}
    (hf : ∀ x, x ∉ S → F x = x) (hk : ∀ x ∈ S, K x = F x)
    {x : E} (hx : x ∈ S) : K.symm x = F.symm x := by
  have hy : F.symm x ∈ S := by
    by_contra h
    have hh := hf _ h
    rw [F.apply_symm_apply] at hh
    exact h (hh ▸ hx)
  apply K.injective
  rw [K.apply_symm_apply, hk _ hy, F.apply_symm_apply]

-- On disjoint supports, a finite composition agrees with each local
-- isotopy on its own parent, including for points outside the curve.
lemma glue_paths {ι : Type} (B : ι → Set E)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (J : ι → unitInterval → E ≃ₜ E)
    (cf : ∀ i, Continuous (fun z : unitInterval × E => J i z.1 z.2))
    (ci : ∀ i, Continuous (fun z : unitInterval × E => (J i z.1).symm z.2))
    (cz : ∀ i x, J i 0 x = x)
    (fix : ∀ i t x, x ∉ B i → J i t x = x) (s : Set ι) (hs : s.Finite) :
    ∃ T : unitInterval → E ≃ₜ E,
      Continuous (fun z : unitInterval × E => T z.1 z.2) ∧
      Continuous (fun z : unitInterval × E => (T z.1).symm z.2) ∧
      (∀ x, T 0 x = x) ∧
      (∀ t, ∀ i ∈ s, ∀ x ∈ B i, T t x = J i t x) ∧
      (∀ t x, (∀ i ∈ s, x ∉ B i) → T t x = x) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, fun _ => rfl,
      fun _ _ h => (notMem_empty _ h).elim, fun _ _ _ => rfl⟩
  | @insert i s hi _ ih =>
    obtain ⟨T, ht, hu, h0, hin, hout⟩ := ih
    refine ⟨fun t => (T t).trans (J i t),
      (cf i).comp (continuous_fst.prodMk ht),
      hu.comp (continuous_fst.prodMk (ci i)), ?_, ?_, ?_⟩
    · intro x
      change J i 0 (T 0 x) = x
      rw [h0, cz]
    · intro t j hj x hx
      change J i t (T t x) = J j t x
      rcases mem_insert_iff.mp hj with rfl | hj
      · rw [hout t x (by
          intro l hl
          exact disjoint_left.mp (hd (by rintro rfl; contradiction)) hx)]
      rw [hin t j hj x hx]
      have hne : j ≠ i := by rintro rfl; contradiction
      exact fix i t _ (disjoint_left.mp (hd hne) (stays (fix j t) hx))
    · intro t x h
      change J i t (T t x) = x
      rw [hout t x (fun j hj => h j (mem_insert_of_mem _ hj))]
      exact fix i t x (h i (mem_insert _ _))



lemma incl {c : E} (hc : ‖c‖ ≤ ρ) : ball c W ⊆ Parent := by
  intro x hx
  rw [mem_ball,dist_eq_norm] at hx
  rw [Parent,mem_ball,dist_zero_right]
  linarith [norm_sub_norm_le x c,show W+ρ < 1 by norm_num [W,ρ,e]]

lemma cover (c : E) : closedBall c e ⊆ ball c W :=
  closedBall_subset_ball (rp.trans wp)

lemma many {C : Set E} (fin : C.Finite) (hc : ∀ c ∈ C, ‖c‖ ≤ ρ)
    (sep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 5*e < dist c d)
    {S : Set E} {P : E → Space} (cp : Continuous P) {l : ℝ} (hl : 0 < l)
    (thin : Thin (S ∩ Parent)) (start : ∃ p ∈ U, Germ S p)
    (hu : ∀ c ∈ C, ∀ x ∈ S, x ∈ ball c W → ‖x‖ ≤ u) :
    ∃ F, Step S Parent F ∧ ∀ c ∈ C, Done S P l c F := by
  have cu : C ⊆ U := by
    intro c h
    rw [U,mem_ball,dist_zero_right]
    exact (hc _ h).trans_lt (by norm_num [u,ρ,e])
  obtain ⟨L,pL,tl,g,_⟩ := place _ _ fin cu thin start
  have step : Step S Parent L := by
    obtain ⟨T,cf,ci,h0,off,rfl⟩ := pL
    refine ⟨T,cf,ci,h0,?_,?_,rfl⟩
    · exact fun t x h => off t x (fun a => h (ball_subset_ball (up.trans b1).le a))
    · intro t x _
      by_cases h : x ∈ U
      · exact Or.inl (ball_subset_closedBall (ball_subset_ball up.le
          (stays (F := T t) (off t) h)))
      exact Or.inr (off t x h)
  let B := fun i : C => ball i.val W
  have dis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    rw [disjoint_left]
    intro x h k
    have s := sep _ i.property _ j.property (fun a => hij (Subtype.ext a))
    linarith [dist_triangle_left i.val j.val x, mem_ball.mp h, mem_ball.mp k,
      show 2*W ≤ 5*e by norm_num [W,e]]
  have loc (i : C) : ∃ J : I → H,
      Continuous (fun z : I × E => J z.1 z.2) ∧
      Continuous (fun z : I × E => (J z.1).symm z.2) ∧
      (∀ x, J 0 x = x) ∧ (∀ t x, x ∉ B i → J t x = x) ∧
      (∀ t, ∀ x ∈ L '' S, J t x ∈ Core ∨ J t x = x) ∧
      Done (L '' S) (P ∘ L.symm) l i.val (J 1) := by
    have hh (x : E) (hx : x ∈ L '' S) (h : x ∈ B i) : ‖x‖ ≤ u := by
      obtain ⟨y,hy,rfl⟩ := hx
      by_cases h' : y ∈ U
      · have hs := stays (F := L) pL.off h'
        rw [U,mem_ball,dist_zero_right] at hs
        exact hs.le
      rw [pL.off _ h'] at h ⊢
      exact hu _ i.property _ hy h
    obtain ⟨_,⟨J,a,b,d,f,t,rfl⟩,l'⟩ :=
      localStep (cp.comp L.symm.continuous) hl (hc _ i.property) (g _ i.property) tl hh
    exact ⟨J,a,b,d,f,t,l'⟩
  choose J hj using loc
  have : Finite C := fin.to_subtype
  have fix := fun i => (hj i).2.2.2.1
  obtain ⟨T,cf,ci,h0,agree,off⟩ := glue_paths B dis J (fun i => (hj i).1)
    (fun i => (hj i).2.1) (fun i => (hj i).2.2.1) fix univ finite_univ
  have s : Step (L '' S) Parent (T 1) := by
    refine ⟨T,cf,ci,h0,?_,?_,rfl⟩
    · intro t x hx
      exact off t x (fun i _ h => hx (incl (hc _ i.property) h))
    · intro t x hx
      by_cases b : ∃ i : C, x ∈ B i
      · obtain ⟨i,h⟩ := b
        rw [agree t i (mem_univ _) _ h]
        exact (hj i).2.2.2.2.1 t x hx
      exact Or.inr (off t x (fun i _ a => b ⟨i,a⟩))
  refine ⟨_,step.trans s,?_⟩
  intro c h
  let i : C := ⟨c,h⟩
  have inv (x : E) (hx : x ∈ closedBall c e) : (T 1).symm x = (J i 1).symm x :=
    symm_of_agree (fix i 1) (agree 1 i (mem_univ _)) (cover c hx)
  obtain ⟨v,hv,he,hd⟩ := (hj i).2.2.2.2.2
  refine ⟨v,hv,?_,?_⟩
  · intro x hx
    have e1 := he _ hx
    change x ∈ (fun y => T 1 (L y)) '' S ↔ _
    rw [← image_image, Homeomorph.image_eq_preimage_symm,mem_preimage,inv x hx]
    rwa [Homeomorph.image_eq_preimage_symm,mem_preimage] at e1
  · intro x hx y hy
    change dist (P (L.symm ((T 1).symm x))) (P (L.symm ((T 1).symm y))) ≤ _
    rw [inv x hx, inv y hy]
    exact hd _ hx _ hy


def emb : Space ≃ₜ E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph

def k0 : Space := ![0,0,1]
def k : E := emb k0

lemma em0 : emb 0 = 0 := rfl
lemma ems (t : ℝ) (x : Space) : emb (t • x) = t • emb x := rfl
lemma ema (x y : Space) : emb (x+y) = emb x + emb y := rfl
lemma emn (x y : Space) : emb (x-y) = emb x - emb y := rfl
lemma esq (x : E) : ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs]
lemma dsq (x y : Space) : (∑ i, (x i - y i)^2) = dist (emb x) (emb y) ^ 2 := by
  rw [dist_eq_norm, esq,Fin.sum_univ_three]
  rfl
lemma d0 (x : Space) : (∑ i, (x i - (0:Space) i)^2) = ‖emb x‖^2 := by
  rw [dsq,em0,dist_zero_right]
lemma ball_sq (x y : Space) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i, (x i - y i)^2) ≤ r^2 ↔ dist (emb x) (emb y) ≤ r := by
  rw [dsq, sq_le_sq₀ dist_nonneg hr]
lemma kn : ‖k‖ = 1 := by
  have h := esq k
  change ‖k‖^2 = (0:ℝ)^2 + 0^2 + 1^2 at h
  nlinarith [norm_nonneg k]
lemma eq3 {x y : E} (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact a
  · exact b
  · exact c
lemma on_axis (x : E) : x ∈ line 0 k ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    change (0:ℝ) + t * 0 = 0 ∧ 0 + t * 0 = 0
    simp
  · rintro ⟨h,i⟩
    refine ⟨x 2,?_⟩
    apply eq3
    · change x 0 = 0 + x 2 * 0
      simp [h]
    · change x 1 = 0 + x 2 * 0
      simp [i]
    · change x 2 = 0 + x 2 * 1
      simp

def Square (x : E) := x 2 = 0 ∧ max |x 0| |x 1| = 1/10
def Clear (c : E) : Prop :=
  ‖c‖ ≤ ρ ∧ 10*e < dist c (ρ • k) ∧ 10*e < dist c (-ρ • k)

lemma sq_small {x : E} (h : Square x) : ‖x‖ < u := by
  have h0 := (le_max_left _ _).trans h.2.le
  have h1 := (le_max_right _ _).trans h.2.le
  have hu : 1/2 < u := by norm_num [u,ρ,e]
  apply lt_trans _ hu
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num),esq,h.1]
  nlinarith [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp h1).1,(abs_le.mp h1).2]

lemma line_small {x c : E} (hc : Clear c) (h : x ∈ line 0 k)
    (hb : x ∈ ball c W) : ‖x‖ ≤ u := by
  obtain ⟨t,rfl⟩ := h
  rw [zero_add] at hb ⊢
  have h' := mem_ball.mp hb
  have hm : ‖t • k‖ = |t| := by rw [norm_smul,kn,mul_one,Real.norm_eq_abs]
  have hl : |t| < W+ρ := by
    rw [← hm]
    rw [dist_eq_norm] at h'
    linarith [norm_sub_norm_le (t • k) c, hc.1]
  rw [hm]
  by_contra! hn
  have pos : ρ < |t| := lt_trans (by norm_num [u,ρ,e]) hn
  have aux (s : ℝ) (hs : 10*e < dist c (s • k)) (he : |t-s| = |t|-ρ) : False := by
    have d : dist (t • k) (s • k) = |t|-ρ := by
      rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,kn,mul_one,he]
    linarith [dist_triangle_left c (s • k) (t • k),dist_comm (s • k) (t • k),
      show 2*W ≤ 10*e by norm_num [W,e]]
  rcases le_total 0 t with p|p
  · apply aux ρ hc.2.1
    rw [abs_of_nonneg p] at pos ⊢
    rw [abs_of_pos (by linarith : 0 < t-ρ)]
  · apply aux (-ρ) hc.2.2
    rw [abs_of_nonpos p] at pos ⊢
    rw [abs_of_neg (by linarith : t- -ρ < 0)]
    ring

def X (a : ℝ) : E := emb ![a,0,0]
def Y (a : ℝ) : E := emb ![0,a,0]

lemma xSide (x : E) (a : ℝ) : x ∈ line (X a) (Y 1) ↔ x 0 = a ∧ x 2 = 0 := by
  constructor
  · rintro ⟨s,rfl⟩
    change a + s*0 = a ∧ 0 + s*0 = 0
    simp
  · rintro ⟨e,f⟩
    refine ⟨x 1,eq3 ?_ ?_ ?_⟩
    · change x 0 = a+x 1*0
      simp [e]
    · change x 1 = 0+x 1*1
      simp
    · change x 2 = 0+x 1*0
      simp [f]

lemma ySide (x : E) (a : ℝ) : x ∈ line (Y a) (X 1) ↔ x 1 = a ∧ x 2 = 0 := by
  constructor
  · rintro ⟨s,rfl⟩
    change a + s*0 = a ∧ 0 + s*0 = 0
    simp
  · rintro ⟨e,f⟩
    refine ⟨x 0,eq3 ?_ ?_ ?_⟩
    · change x 0 = 0+x 0*1
      simp
    · change x 1 = a+x 0*0
      simp [e]
    · change x 2 = 0+x 0*0
      simp [f]

lemma setup (S : Set E)
    (h : (∀ x ∈ Parent, x ∈ S ↔ Square x) ∨
      (∀ x ∈ Parent, x ∈ S ↔ x ∈ line 0 k)) :
    Thin (S ∩ Parent) ∧ (∃ p ∈ U, Germ S p) ∧
    ∀ c, Clear c → ∀ x ∈ S, x ∈ ball c W → ‖x‖ ≤ u := by
  rcases h with h|h
  · refine ⟨?_,?_,fun c hc x hx h' => (sq_small ((h x (incl hc.1 h')).mp hx)).le⟩
    · let a : ℝ := 1/10
      apply (((Thin.line (X a) (Y 1)).union (.line (X (-a)) (Y 1))).union
        ((Thin.line (Y a) (X 1)).union (.line (Y (-a)) (X 1)))).sub
      rintro x ⟨hx,hp⟩
      obtain ⟨hz,he⟩ := (h _ hp).mp hx
      simp only [mem_union,xSide,ySide,hz,and_true]
      rcases max_choice |x 0| |x 1| with q|q
      · left
        exact (abs_eq (by norm_num [a] : 0 ≤ a)).mp (q.symm.trans he)
      · right
        exact (abs_eq (by norm_num [a] : 0 ≤ a)).mp (q.symm.trans he)
    · let p := X (1/10)
      have hs : Square p := by
        change (0:ℝ) = 0 ∧ max |(1:ℝ)/10| |0| = 1/10
        norm_num
      have hp : p ∈ U := by rw [U,mem_ball,dist_zero_right]; exact sq_small hs
      have hv : Y 1 ≠ 0 := by
        intro h
        have hh := congrArg (fun x : E => x 1) h
        exact one_ne_zero (α := ℝ) hh
      refine ⟨p,hp,Y 1,hv,?_⟩
      have h0 : ∀ᶠ x : E in 𝓝 p, 0 < x 0 :=
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
          (show (0:ℝ) < 1/10 by norm_num)
      have h1 : ∀ᶠ x : E in 𝓝 p, |x 1| < 1/10 :=
        (isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const).mem_nhds
          (show |(0:ℝ)| < 1/10 by norm_num)
      filter_upwards [isOpen_ball.mem_nhds (show p ∈ Parent from
        ball_subset_ball (up.trans b1).le hp),h0,h1] with x hx x0 x1
      rw [h _ hx,Square,abs_of_pos x0,xSide]
      constructor
      · rintro ⟨e,hx⟩
        have hl : |x 1| < x 0 := by
          by_contra! hh
          rw [max_eq_right hh] at hx
          linarith
        rw [max_eq_left hl.le] at hx
        exact ⟨hx,e⟩
      · rintro ⟨h0,e⟩
        rw [h0,max_eq_left x1.le]
        exact ⟨e,rfl⟩
  · refine ⟨(Thin.line 0 k).sub (fun x hx => (h x hx.2).mp hx.1),
      ⟨0,mem_ball_self (by norm_num [u,ρ,e]),k,norm_pos_iff.mp (by rw [kn]; norm_num),?_⟩,
      fun c hc x hx h' => line_small hc ((h x (incl hc.1 h')).mp hx) h'⟩
    filter_upwards [isOpen_ball.mem_nhds (show (0:E) ∈ Parent from mem_ball_self zero_lt_one)]
      with x hx
    exact h x hx

lemma rigid_comp {f g : Space → Space} (hf : IsRigidMotion f) (hg : IsRigidMotion g) :
    IsRigidMotion (fun x => f (g x)) := by
  obtain ⟨A, b, hA, hdA, hF⟩ := hf
  obtain ⟨B, c, hB, hdB, hG⟩ := hg
  refine ⟨A * B, A.mulVec c + b, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA,
      one_mul, hB]
  · rw [Matrix.det_mul, hdA, hdB, one_mul]
  · intro x
    change f (g x) = _
    rw [hF, hG, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

lemma rigid_homeo {f : Space → Space} (hf : IsRigidMotion f) :
    ∃ e : Space ≃ₜ Space, (⇑e = f) ∧ IsRigidMotion e.symm := by
  obtain ⟨A, b, hA, hd, hF⟩ := hf
  have hA' : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  let g : Space → Space := fun y => A.transpose.mulVec (y - b)
  have hl : Function.LeftInverse g f := by
    intro x
    dsimp [g]
    rw [hF, add_sub_cancel_right, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hr : Function.RightInverse g f := by
    intro y
    dsimp [g]
    rw [hF, Matrix.mulVec_mulVec, hA', Matrix.one_mulVec, sub_add_cancel]
  have cf : Continuous f := by
    rw [show f = fun x => A.mulVec x + b from funext hF]
    exact (continuous_const.matrix_mulVec continuous_id).add continuous_const
  have cg : Continuous g :=
    continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
  refine ⟨⟨⟨f, g, hl, hr⟩, cf, cg⟩, rfl, A.transpose, -(A.transpose.mulVec b), ?_, ?_, ?_⟩
  · rwa [Matrix.transpose_transpose]
  · rwa [Matrix.det_transpose]
  · intro x
    change A.transpose.mulVec (x - b) = _
    rw [Matrix.mulVec_sub, sub_eq_add_neg]

abbrev M := Matrix (Fin 3) (Fin 3) ℝ

-- Half-turn about a unit vector. A bisector with the vertical axis
-- supplies the required child frame with determinant one.
def turn (a b d : ℝ) : M :=
  !![2*a*a-1, 2*a*b, 2*a*d; 2*b*a, 2*b*b-1, 2*b*d; 2*d*a, 2*d*b, 2*d*d-1]

set_option maxHeartbeats 900000 in
lemma turn_ok (a b d : ℝ) (h : a^2+b^2+d^2 = 1) :
    (turn a b d).transpose * (turn a b d) = 1 ∧ (turn a b d).det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn,Matrix.mul_apply,Fin.sum_univ_three]
    · linear_combination 4*a^2*h
    · linear_combination 4*a*b*h
    · linear_combination 4*a*d*h
    · linear_combination 4*b*a*h
    · linear_combination 4*b^2*h
    · linear_combination 4*b*d*h
    · linear_combination 4*d*a*h
    · linear_combination 4*d*b*h
    · linear_combination 4*d^2*h
  · simp [turn,Matrix.det_fin_three]
    linear_combination 2*h

lemma oriented (v : E) (hv : v ≠ 0) :
    ∃ (A : M) (b : ℝ), A.transpose*A = 1 ∧ A.det = 1 ∧ b ≠ 0 ∧
      emb (A.mulVec k0) = b • v := by
  let w := ‖v‖⁻¹ • v
  have vp := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']
  by_cases h : w + k = 0
  · refine ⟨1,-‖v‖⁻¹,by simp,by simp,neg_ne_zero.mpr (inv_ne_zero vp.ne'),?_⟩
    rw [Matrix.one_mulVec,neg_smul]
    exact eq_neg_of_add_eq_zero_left ((add_comm k w).trans h)
  let d := ‖w+k‖
  have dp : 0 < d := norm_pos_iff.mpr h
  have ds : d^2 = 2*(w 2 + 1) := by
    have h1 := esq (w+k)
    have h2 := esq w
    rw [hw] at h2
    change d^2 = (w 0 + 0)^2 + (w 1 + 0)^2 + (w 2 + 1)^2 at h1
    linarith
  let a := w 0 / d
  let b := w 1 / d
  let z := (w 2 + 1)/d
  have eq : a^2 + b^2 + z^2 = 1 := by
    unfold a b z
    have hh := esq w
    rw [hw] at hh
    field_simp
    linarith
  obtain ⟨ho,hd⟩ := turn_ok a b z eq
  refine ⟨_,‖v‖⁻¹,ho,hd,by positivity,?_⟩
  change emb ((turn a b z).mulVec k0) = w
  have he : (turn a b z).mulVec k0 = ![2*a*z,2*b*z,2*z*z-1] := by
    funext i
    fin_cases i <;> simp [turn,k0,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rw [he]
  apply eq3
  · change 2 * (w 0 / d) * ((w 2 + 1) / d) = w 0
    field_simp
    linear_combination -(w 0)*ds
  · change 2 * (w 1 / d) * ((w 2 + 1) / d) = w 1
    field_simp
    linear_combination -(w 1)*ds
  · change 2 * ((w 2 + 1)/d) * ((w 2 + 1)/d) - 1 = w 2
    field_simp
    linear_combination -(w 2 + 1)*ds

lemma rot_norm {A : M} (h : A.transpose*A = 1) (x : Space) :
    ‖emb (A.mulVec x)‖ = ‖emb x‖ := by
  have hd : dotProduct (A.mulVec x) (A.mulVec x) = dotProduct x x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      h, Matrix.one_mulVec]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← d0, ← d0]
  simp only [Pi.zero_apply,sub_zero,pow_two]
  exact hd

lemma rot_onto {A : M} (h : A.transpose*A = 1) (x : Space) :
    A.mulVec (A.transpose.mulVec x) = x := by
  rw [Matrix.mulVec_mulVec,mul_eq_one_comm.mp h,Matrix.one_mulVec]

lemma line_iff {A : M} (h : A.transpose*A = 1) {v : E} {b : ℝ}
    (hb : b ≠ 0) (ha : emb (A.mulVec k0) = b • v) (c : E) (x : Space) :
    c + e • emb (A.mulVec x) ∈ line c v ↔ x 0 = 0 ∧ x 1 = 0 := by
  change _ ↔ (emb x) 0 = 0 ∧ (emb x) 1 = 0
  rw [← on_axis]
  constructor
  · rintro ⟨t,ht⟩
    let s := e⁻¹ * (t*b⁻¹)
    have eq : A.mulVec x = A.mulVec (s • k0) := by
      apply emb.injective
      rw [Matrix.mulVec_smul,ems,ha]
      unfold s
      rw [mul_smul,mul_smul,inv_smul_smul₀ hb,← add_left_cancel ht,inv_smul_smul₀ ep.ne']
    have he := congrArg (fun y => A.transpose.mulVec y) eq
    simp only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec] at he
    exact ⟨s,by rw [he,ems,zero_add]; rfl⟩
  · rintro ⟨s,hs⟩
    rw [zero_add] at hs
    have he : x = s • k0 := emb.injective hs
    exact ⟨e*(s*b),by rw [he,Matrix.mulVec_smul,ems,ha,smul_smul,smul_smul,mul_assoc]⟩


def box (n : ℕ) (f : Space → Space) (r : ℝ) :=
  (fun x => f (e^n • x)) '' {x : Space | (∑ i, (x i - (0:Space) i)^2) ≤ r^2}

lemma coord (n : ℕ) (f : Space → Space) (hf : IsRigidMotion f) :
    ∃ Φ : E ≃ₜ Space, (∀ x : Space, Φ (emb x) = f (e^n • x)) ∧
      ∀ r, 0 ≤ r → ∀ x : E, Φ x ∈ box n f r ↔ ‖x‖ ≤ r := by
  obtain ⟨F, hF, _⟩ := rigid_homeo hf
  have hn : e^n ≠ 0 := pow_ne_zero n ep.ne'
  have cf : Continuous (fun x : Space => e^n • x) := by fun_prop
  have ci : Continuous (fun x : Space => (e^n)⁻¹ • x) := by fun_prop
  let D : Space ≃ₜ Space :=
    ⟨⟨fun x => e^n • x, fun x => (e^n)⁻¹ • x,
      fun x => inv_smul_smul₀ hn x, fun x => smul_inv_smul₀ hn x⟩,
      cf, ci⟩
  let Φ := emb.symm.trans (D.trans F)
  have eq (x : Space) : Φ (emb x) = f (e^n • x) := by
    change F (e^n • emb.symm (emb x)) = f (e^n • x)
    rw [Homeomorph.symm_apply_apply]
    exact congrFun hF _
  refine ⟨Φ, eq, ?_⟩
  intro r hr y
  constructor
  · rintro ⟨x, hx, he⟩
    have hy : emb x = y := Φ.injective ((eq x).trans he)
    rw [← hy]
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp (by rw [← d0]; exact hx)
  · intro hy
    obtain ⟨x, rfl⟩ := emb.surjective y
    refine ⟨x, ?_, (eq x).symm⟩
    change (∑ i, (x i - (0:Space) i)^2) ≤ r^2
    rw [d0]
    exact (sq_le_sq₀ (norm_nonneg _) hr).mpr hy

-- Express each child in the original space. This identity holds
-- for both radii in H2 and uses the whole rotated ball.
lemma child {n : ℕ} {f : Space → Space} (hf : IsRigidMotion f) (Φ : E ≃ₜ Space)
    (eq : ∀ x : Space, Φ (emb x) = f (e^n • x))
    {v : E} (hv : v ≠ 0) (c : E) :
    ∃ g : Space → Space, IsRigidMotion g ∧
      (∀ r : ℝ, 0 ≤ r → ∀ x : E, Φ x ∈ box (n+1) g r ↔ dist x c ≤ r*e) ∧
      ∀ x : Space, ∃ y : E, g (e^(n+1) • x) = Φ y ∧ dist y c = ‖emb x‖*e ∧
        (y ∈ line c v ↔ x 0 = 0 ∧ x 1 = 0) := by
  obtain ⟨A,b,hA,hd,hb,ha⟩ := oriented v hv
  let g := fun x => f (A.mulVec x + e^n • emb.symm c)
  let Y := fun x => c + e • emb (A.mulVec x)
  have hg : IsRigidMotion g := rigid_comp hf ⟨A,_,hA,hd,fun _ => rfl⟩
  have gY (x : Space) : g (e^(n+1) • x) = Φ (Y x) := by
    have m : Y x = emb (emb.symm c + e • A.mulVec x) := by
      rw [ema,ems,Homeomorph.apply_symm_apply]
    unfold g
    rw [m,eq,smul_add,smul_smul, Matrix.mulVec_smul,pow_succ,add_comm]
  have dY (x : Space) : dist (Y x) c = ‖emb x‖*e := by
    rw [dist_eq_norm,show Y x = c + e • emb (A.mulVec x) from rfl,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos ep,rot_norm hA,mul_comm]
  refine ⟨g,hg,?_,fun x => ⟨_,gY x,dY x,line_iff hA hb ha c x⟩⟩
  intro r hr y
  constructor
  · rintro ⟨x,hx,he⟩
    have h : Y x = y := Φ.injective ((gY x).symm.trans he)
    rw [← h,dY]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) hr).mp (by rw [← d0]; exact hx)) ep.le
  · intro hy
    let x := A.transpose.mulVec (emb.symm (e⁻¹ • (y-c)))
    have he : Y x = y := by
      unfold Y x
      rw [rot_onto hA,Homeomorph.apply_symm_apply,smul_inv_smul₀ ep.ne',add_sub_cancel]
    have hm : ‖emb x‖ ≤ r :=
      le_of_mul_le_mul_right (by rw [← dY,he]; exact hy) ep
    exact ⟨x,(show (∑ i, (x i - (0:Space) i)^2) ≤ r^2 by
      rw [d0]; exact (sq_le_sq₀ (norm_nonneg _) hr).mpr hm),(gY x).trans (congrArg Φ he)⟩

def incoming (n : ℕ) (G : Space ≃ₜ Space) (f : Space → Space) :=
  if n = 0 then f = id ∧ G '' xyCircle 1 = {x | x 2 = 0 ∧ max |x 0| |x 1| = 1/10}
  else ∀ x : Space, (∑ i, (x i - (0:Space) i)^2) ≤ 1 →
    (f (e^n • x) ∈ G '' xyCircle 1 ↔ x 0 = 0 ∧ x 1 = 0)

lemma route {n : ℕ} {G : Space ≃ₜ Space} {f : Space → Space} (Φ : E ≃ₜ Space)
    (eq : ∀ x : Space, Φ (emb x) = f (e^n • x)) (given : incoming n G f)
    (C : Set E) (fin : C.Finite) (hc : ∀ c ∈ C, Clear c)
    (sep : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → 5*e < dist c d) {l : ℝ} (hl : 0 < l) :
    ∃ F, Step (Φ ⁻¹' (G '' xyCircle 1)) Parent F ∧
      ∀ c ∈ C, Done (Φ ⁻¹' (G '' xyCircle 1)) (G.symm ∘ Φ) l c F := by
  let S := Φ ⁻¹' (G '' xyCircle 1)
  have hm : (∀ x ∈ Parent, x ∈ S ↔ Square x) ∨
      (∀ x ∈ Parent, x ∈ S ↔ x ∈ line 0 k) := by
    unfold incoming at given
    split at given
    · rename_i hn
      left
      intro y _
      obtain ⟨x,rfl⟩ := emb.surjective y
      unfold S
      rw [mem_preimage,eq,hn,pow_zero,one_smul,given.1,given.2]
      rfl
    · right
      intro y hy
      obtain ⟨x,rfl⟩ := emb.surjective y
      have hs : (∑ i, (x i - (0:Space) i)^2) ≤ 1 := by
        rw [d0]
        rw [Parent,mem_ball,dist_zero_right] at hy
        nlinarith [norm_nonneg (emb x)]
      unfold S
      rw [mem_preimage,eq,given x hs,on_axis]
      rfl
  obtain ⟨ht,hg,hu⟩ := setup S hm
  exact many fin (fun c h => (hc _ h).1) sep (G.symm.continuous.comp Φ.continuous)
    hl ht hg (fun c h => hu c (hc _ h))


set_option maxHeartbeats 1400000 in
lemma finish : H2 := by
  classical
  delta H2
  intro ε ρ' β' k' d B straight C hC hsep n G f hf hin
  obtain ⟨Φ,hΦ,hbox⟩ := coord n f hf
  change incoming n G f at hin

  -- Pass from the squared coordinate tests to the metric used by route.
  let D : Set E := emb '' (C : Set Space)
  have fin : D.Finite := C.finite_toSet.image emb
  have far (x y : Space) {r : ℝ} (hr : 0 ≤ r)
      (h : r^2 < d x y) : r < dist (emb x) (emb y) :=
    lt_of_not_ge fun he => (not_le.mpr h) ((ball_sq x y hr).mpr he)
  have hclear : ∀ c ∈ D, Clear c := by
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨hn,hp,hm⟩ := hC c hc
    have hr : 0 ≤ ρ := by norm_num [ρ,e]
    have ht : 0 ≤ 10*e := mul_nonneg (by norm_num) ep.le
    refine ⟨?_,far c (ρ • k0) ht hp,far c (-ρ • k0) ht hm⟩
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    rw [← d0]
    exact hn
  have sep : ∀ c ∈ D, ∀ a ∈ D, c ≠ a → 5*e < dist c a := by
    rintro _ ⟨c,hc,rfl⟩ _ ⟨a,ha,rfl⟩ h
    have ht : 0 ≤ 5*e := mul_nonneg (by norm_num) ep.le
    exact far c a ht (hsep c hc a ha (fun he => h (congrArg emb he)))
  let l : ℝ := 32*(1/2 : ℝ)^(n+1)
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨_,⟨T,cf,ci,h0,off,trc,rfl⟩,hdone⟩ := route Φ hΦ hin D fin hclear sep hl

  -- Conjugate the path. The same inverse formula transfers both curve
  -- membership and the diameter estimate in the original product metric.
  let J : I → Space ≃ₜ Space := fun t => (Φ.symm.trans (T t)).trans Φ
  let K := G.trans (J 1)
  have act (t : I) (x : E) : J t (Φ x) = Φ (T t x) := by
    change Φ (T t (Φ.symm (Φ x))) = _
    rw [Homeomorph.symm_apply_apply]
  have inv (x : E) : K.symm (Φ x) = G.symm (Φ ((T 1).symm x)) := by
    change G.symm (Φ ((T 1).symm (Φ.symm (Φ x)))) = _
    rw [Homeomorph.symm_apply_apply]
  have im (x : E) : Φ x ∈ K '' xyCircle 1 ↔
      x ∈ T 1 '' (Φ ⁻¹' (G '' xyCircle 1)) := by
    simp only [Homeomorph.image_eq_preimage_symm,mem_preimage,inv]

  -- Keep the ball equation for arbitrary radii alongside the H2 data.
  have hpick (i : D) : ∃ g : Space → Space,
      (∀ r : ℝ, 0 ≤ r → ∀ x : E, Φ x ∈ box (n+1) g r ↔ dist x i.val ≤ r*e) ∧
      IsRigidMotion g ∧ box (n+1) g 1 ⊆ box n f 1 ∧ straight (n+1) K g ∧
      ∀ x ∈ box (n+1) g 1, ∀ y ∈ box (n+1) g 1, dist (K.symm x) (K.symm y) ≤ l := by
    obtain ⟨v,hv,hline,hdist⟩ := hdone _ i.property
    obtain ⟨g,hg,gb,ga⟩ := child hf Φ hΦ hv i.val
    have inside (x : E) (hx : Φ x ∈ box (n+1) g 1) : x ∈ closedBall i.val e := by
      have h := (gb 1 zero_le_one x).mp hx
      rw [one_mul] at h
      exact mem_closedBall.mpr h
    refine ⟨g,gb,hg,?_,?_,?_⟩
    · intro x hx
      obtain ⟨a,rfl⟩ := Φ.surjective x
      have ha := incl (hclear _ i.property).1 (cover i.val (inside a hx))
      rw [Parent,mem_ball,dist_zero_right] at ha
      exact (hbox 1 zero_le_one a).mpr ha.le
    · intro x hx
      obtain ⟨y,hy,_,he⟩ := ga x
      have hy' : y ∈ closedBall i.val e := by
        apply inside
        rw [← hy]
        exact ⟨x,by change d x 0 ≤ (1:ℝ)^2; rw [one_pow]; exact hx,rfl⟩
      change g (e^(n+1) • x) ∈ K '' xyCircle 1 ↔ _
      rw [hy,im,hline y hy']
      exact he
    · intro x hx y hy
      obtain ⟨a,rfl⟩ := Φ.surjective x
      obtain ⟨b,rfl⟩ := Φ.surjective y
      rw [inv,inv]
      exact hdist a (inside a hx) b (inside b hy)

  choose g hg using hpick
  have : Finite D := fin.to_subtype
  have ct : Continuous (fun z : I × Space => (z.1,Φ.symm z.2)) :=
    continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)
  refine ⟨J,range g,Φ.continuous.comp (cf.comp ct),Φ.continuous.comp (ci.comp ct),
    ?_,?_,?_,finite_range g,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := Φ.surjective x
    rw [act,h0]
  · intro t x hx
    obtain ⟨y,rfl⟩ := Φ.surjective x
    have hn : y ∉ Parent := by
      intro hy
      rw [Parent,mem_ball,dist_zero_right] at hy
      exact hx ((hbox 1 zero_le_one y).mpr hy.le)
    rw [act,off t y hn]
  · intro t x hx
    obtain ⟨y,rfl⟩ := Φ.surjective x
    rw [act]
    rcases trc t y hx with h|h
    · rw [Core,mem_closedBall,dist_zero_right] at h
      exact Or.inl ((hbox β bp.le _).mpr h)
    · exact Or.inr (congrArg Φ h)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    change Disjoint (box (n+1) (g i) 1) (box (n+1) (g j) 1)
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,rfl⟩ := Φ.surjective x
    have hi := ((hg i).1 1 zero_le_one y).mp hx
    have hj := ((hg j).1 1 zero_le_one y).mp hy
    rw [one_mul] at hi hj
    have hs := sep _ i.property _ j.property (fun h => hne (congrArg g (Subtype.ext h)))
    linarith only [dist_triangle_left i.val j.val y,hi,hj,hs,ep]
  · rintro _ ⟨i,rfl⟩
    exact (hg i).2
  · intro c hc y hy
    let i : D := ⟨emb c,c,hc,rfl⟩
    refine mem_iUnion₂.mpr ⟨g i,mem_range_self i,?_⟩
    have h := ((hg i).1 β bp.le (emb y)).mpr ((ball_sq y c (mul_nonneg bp.le ep.le)).mp hy)
    rw [hΦ] at h
    exact h

end
end Thread

theorem H2_holds : H2 := Thread.finish

end OMA.R_wp_borromean_rings_R1.P2

namespace OMA.S_wp_borromean_rings

theorem main_proof : type_of% @OMA.S_wp_borromean_rings.main :=
  OMA.R_wp_borromean_rings_R1.reduces OMA.R_wp_borromean_rings_R1.P1.H1_holds OMA.R_wp_borromean_rings_R1.P2.H2_holds

end OMA.S_wp_borromean_rings
theorem OMA.solution : type_of% @OMA.S_wp_borromean_rings.main := OMA.S_wp_borromean_rings.main_proof
