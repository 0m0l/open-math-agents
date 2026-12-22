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

theorem main : H1 → H2 → type_of% @OMA.S_wp_borromean_rings.main := by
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
