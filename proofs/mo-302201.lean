import OMAStatements.S_mo_302201
open OMA.S_mo_302201
open scoped ENNReal
namespace OMA.Counter
universe u
noncomputable abbrev L (I : Type*) := lp (fun _ : I => ℂ) 2
noncomputable def d {I : Type*} (i : I) : L I := by
  classical
  exact lp.single 2 i 1
@[simp] theorem d_apply {I : Type*} [DecidableEq I] (i j : I) : d i j = if j = i then 1 else 0 := by
  unfold d
  split_ifs with h
  · subst j; simp
  · exact @lp.single_apply_ne I (fun _ => ℂ) _ (fun a b => Classical.propDecidable (a=b)) 2 i 1 j h

theorem inner_d {I : Type*} (i j : I) : inner ℂ (d i) (d j) = d j i := by
  have hh := @lp.inner_single_left I ℂ _ (fun _ => ℂ) _ _ (fun a b => Classical.propDecidable (a=b)) i 1 (d j)
  change inner ℂ (d i) (d j) = inner ℂ (1 : ℂ) (d j i) at hh
  simpa using hh

theorem two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
noncomputable def reind {I : Type*} (e : Equiv.Perm I) : Operator (L I) :=
  ({ toFun := fun x => ⟨fun i => x (e i), (memℓp_gen_iff two_pos).2
       (e.summable_iff.mpr ((memℓp_gen_iff two_pos).1 x.property))⟩
     map_add' := fun x y => lp.ext (funext fun _ => rfl)
     map_smul' := fun c x => lp.ext (funext fun _ => rfl) } : L I →ₗ[ℂ] L I).mkContinuous 1 (by
       intro x
       rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) two_pos]
       rw [lp.norm_rpow_eq_tsum two_pos, lp.norm_rpow_eq_tsum two_pos]
       exact le_of_eq (e.tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal)))
@[simp] theorem reind_apply {I : Type*} (e : Equiv.Perm I) (x : L I) (i : I) : reind e x i = x (e i) := rfl

theorem reind_d {I : Type*} (e : Equiv.Perm I) (i : I) : reind e (d i) = d (e.symm i) := by
  classical
  ext j
  simp [Equiv.eq_symm_apply]

noncomputable def mask {I : Type*} (s : Set I) : Operator (L I) := by
  classical
  let f : L I →ₗ[ℂ] L I :=
    { toFun := fun x => ⟨fun i => if i ∈ s then x i else 0, Memℓp.mono x.property.norm (by
          intro i; split_ifs <;> simp)⟩
      map_add' := by intro x y; apply lp.ext; funext i; change (if i ∈ s then x i + y i else 0) = (if i ∈ s then x i else 0) + (if i ∈ s then y i else 0); split_ifs <;> simp
      map_smul' := by intro c x; apply lp.ext; funext i; change (if i ∈ s then c • x i else 0) = c • (if i ∈ s then x i else 0); split_ifs <;> simp }
  exact f.mkContinuous 1 (by
    intro x
    rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) two_pos]
    rw [lp.norm_rpow_eq_tsum two_pos, lp.norm_rpow_eq_tsum two_pos]
    apply Summable.tsum_le_tsum
    · intro i
      change ‖(if i ∈ s then x i else 0 : ℂ)‖ ^ (2 : ℝ≥0∞).toReal ≤ _
      split_ifs <;> simp
    · exact (memℓp_gen_iff two_pos).1 (f x).property
    · exact (memℓp_gen_iff two_pos).1 x.property)
@[simp] theorem mask_apply {I : Type*} (s : Set I) [DecidablePred (· ∈ s)] (x : L I) (i : I) : mask s x i = if i ∈ s then x i else 0 := by
  change (@ite ℂ (i ∈ s) (Classical.propDecidable _) (x i) 0) = _
  split_ifs <;> rfl

theorem extd {I : Type*} {A B : Operator (L I)} (h : ∀ i, A (d i) = B (d i)) : A = B := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  have hx := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x
  apply (hx.mapL A).unique
  convert hx.mapL B using 2
  rename_i i
  have hi : lp.single 2 i (x i) = x i • d i := by
    ext j
    by_cases hij : j = i <;> simp [d, hij]
  rw [hi, map_smul, map_smul, h]

theorem mask_proj {I : Type*} (s : Set I) : IsStarProjection (mask s) := by
  classical
  constructor
  · ext x i
    change mask s (mask s x) i = mask s x i
    simp only [mask_apply]
    split_ifs <;> rfl
  · change star (mask s) = mask s
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    simp only [lp.inner_eq_tsum, mask_apply]
    congr
    funext i
    split_ifs <;> simp

theorem reind_star {I : Type*} (e : Equiv.Perm I) : star (reind e) = reind e.symm := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simp only [lp.inner_eq_tsum, reind_apply]
  simpa only [Equiv.apply_symm_apply] using (e.symm.tsum_eq (fun i => inner ℂ (x i) (y (e i)))).symm

theorem mask_d {I : Type*} {s : Set I} [DecidablePred (· ∈ s)] (i : I) : mask s (d i) = if i ∈ s then d i else 0 := by
  classical
  ext j
  by_cases h : j = i
  · subst j; by_cases hi : i ∈ s <;> simp [hi]
  · by_cases hi : i ∈ s <;> simp [hi, h]

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem central_eq (S : Set (Operator H)) (h : ∀ a ∈ S, star a ∈ S) :
    (StarSubalgebra.centralizer ℂ S).carrier = S.centralizer := by
  ext a
  exact (StarSubalgebra.mem_centralizer_iff ℂ).trans ⟨fun ha => fun x hx => (ha x hx).1,
    fun ha => fun x hx => ⟨ha x hx, ha (star x) (h x hx)⟩⟩
noncomputable def VN (S : Set (Operator H)) (hs : ∀ a ∈ S, star a ∈ S) : VonNeumannAlgebra H :=
  ⟨StarSubalgebra.centralizer ℂ S, by
    rw [central_eq S hs, Set.centralizer_centralizer_centralizer]⟩
theorem vn_eq (S : Set (Operator H)) (h : ∀ a ∈ S, star a ∈ S) :
    (VN S h).carrier = S.centralizer := central_eq S h
@[simp] theorem mul_ev {a b : Operator H} (x : H) : (a * b) x = a (b x) := rfl
theorem comm_ev {a b : Operator H} (h : a * b = b * a) (x : H) : a (b x) = b (a x) :=
  DFunLike.congr_fun h x

theorem fixp {a : Operator H} (h : IsStarProjection a) {x : H} : a x = x ↔ x ∈ a.toLinearMap.range := by
  constructor
  · exact fun hx => ⟨x, hx⟩
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun h.isIdempotentElem.eq y
theorem closedp {a : Operator H} (h : IsStarProjection a) : IsClosed (a.toLinearMap.range : Set H) := by
  convert isClosed_eq a.continuous continuous_id using 1
  ext x
  exact (fixp h).symm
theorem proj_eq {a : Operator H} (h : IsStarProjection a) (K : Submodule ℂ H) [K.HasOrthogonalProjection] (hr : a.toLinearMap.range = K) : a = K.starProjection := by
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [← hr]; exact ⟨x, rfl⟩
  · rw [Submodule.mem_orthogonal]
    intro y hy
    have hy' : a y = y := (fixp h).2 (hr.symm ▸ hy)
    have hs : a.adjoint = a := h.isSelfAdjoint
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hs, hy', sub_self]
theorem proj_le {a b : Operator H} (ha : IsStarProjection a) (hb : IsStarProjection b)
    (h : a.toLinearMap.range ≤ b.toLinearMap.range) : a * b = a ∧ b * a = a := by
  have h₁ : b*a=a := by
    ext x
    exact (fixp hb).2 (h ⟨x, rfl⟩)
  refine ⟨?_, h₁⟩
  simpa only [star_mul, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq] using congrArg star h₁
theorem half_proj (u : Operator H) (hs : star u = u) (hu : u*u=1) : IsStarProjection ((2 : ℂ)⁻¹ • (1+u)) := by
  constructor
  · change ((2 : ℂ)⁻¹ • (1+u)) * ((2 : ℂ)⁻¹ • (1+u)) = _
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hu]
    module
  · change star ((2 : ℂ)⁻¹ • (1+u)) = _
    simp [hs]
end

theorem mask_comm {I : Type*} (s t : Set I) : mask s * mask t = mask t * mask s := by
  classical
  ext x i
  simp only [mul_ev, mask_apply]
  split_ifs <;> rfl

section
variable {G : Type*} [Group G]
noncomputable abbrev W (G : Type*) := L (ℕ × G)
noncomputable def cut (i : ℕ) : Operator (W G) := mask {x | x.1 = i}
@[simp] theorem cut_ev (i : ℕ) (x : W G) (j : ℕ × G) : cut i x j = if j.1 = i then x j else 0 := by
  classical
  exact mask_apply _ x j
theorem cut_proj (i : ℕ) : IsStarProjection (cut (G := G) i) := mask_proj _
@[simp] theorem cut_d (i j : ℕ) (h : G) : cut i (d (j,h)) = if j = i then d (j,h) else 0 := by
  classical
  exact mask_d (s := {x : ℕ × G | x.1 = i}) (j,h)
noncomputable def move (s : Equiv.Perm ℕ) (f : ℕ → G) : Equiv.Perm (ℕ × G) where
  toFun x := (s x.1, x.2 * f x.1)
  invFun x := (s.symm x.1, x.2 * (f (s.symm x.1))⁻¹)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
@[simp] theorem move_ev (s : Equiv.Perm ℕ) (f : ℕ → G) (x : ℕ × G) : move s f x = (s x.1, x.2 * f x.1) := rfl
noncomputable def rot (g : G) : Operator (W G) := reind ((Equiv.refl ℕ).prodCongr (Equiv.mulLeft g⁻¹))
@[simp] theorem rot_ev (g : G) (x : W G) (j : ℕ × G) : rot g x j = x (j.1, g⁻¹ * j.2) := rfl
@[simp] theorem rot_d (g h : G) (i : ℕ) : rot g (d (i,h)) = d (i,g*h) := by
  rw [rot, reind_d]
  simp
theorem rot_involution {g : G} (h : g*g=1) : star (rot g) = rot g ∧ rot g * rot g = 1 := by
  have hi : g⁻¹ = g := inv_eq_of_mul_eq_one_right h
  constructor
  · rw [rot, reind_star]; ext x i; simp [hi]
  · ext x i; simp [hi, ← mul_assoc, h]

noncomputable def S (G : Type*) [Group G] : Set (Operator (W G)) :=
  Set.range (cut (G := G)) ∪ Set.range (fun p : Equiv.Perm ℕ × (ℕ → G) => reind (move p.1 p.2))
theorem S_star : ∀ a ∈ S G, star a ∈ S G := by
  rintro _ (⟨i,rfl⟩ | ⟨⟨s,f⟩,rfl⟩)
  · rw [(cut_proj (G := G) i).isSelfAdjoint.star_eq]
    exact Or.inl ⟨i,rfl⟩
  · rw [reind_star]
    exact Or.inr ⟨(s.symm, fun i => (f (s.symm i))⁻¹),rfl⟩
noncomputable def R (G : Type*) [Group G] : VonNeumannAlgebra (W G) := VN (S G) S_star
theorem R_iff {a : Operator (W G)} : a ∈ R G ↔ a ∈ (S G).centralizer := by
  change a ∈ (R G).carrier ↔ _
  rw [R, vn_eq]
theorem rot_mem (g : G) : rot g ∈ R G := by
  apply R_iff.2
  rintro _ (⟨i,rfl⟩ | ⟨⟨s,f⟩,rfl⟩)
  · ext x j; simp
  · ext x j; simp [mul_assoc]
theorem cut_comm {a : Operator (W G)} (ha : a ∈ R G) (i : ℕ) : cut i * a = a * cut i := R_iff.1 ha _ (Or.inl ⟨i,rfl⟩)
theorem move_comm {a : Operator (W G)} (ha : a ∈ R G) (s : Equiv.Perm ℕ) (f : ℕ → G) :
    reind (move s f) * a = a * reind (move s f) := R_iff.1 ha _ (Or.inr ⟨(s,f),rfl⟩)
theorem smul_R {a : Operator (W G)} (ha : a ∈ R G) (c : ℂ) : c • a ∈ R G := by
  apply R_iff.2
  intro x hx
  rw [mul_smul_comm, smul_mul_assoc, R_iff.1 ha x hx]
noncomputable def coeff (a : Operator (W G)) (g : G) : ℂ := a (d (0,1)) (0,g)
theorem entry {a : Operator (W G)} (ha : a ∈ R G) (i j : ℕ) (g h : G) :
    a (d (i,g)) (j,h) = if j = i then coeff a (h*g⁻¹) else 0 := by
  classical
  have hc := congrArg (fun x : W G => x (j,h)) (comm_ev (cut_comm ha i) (d (i,g)))
  rw [cut_d, if_pos rfl] at hc
  by_cases hj : j = i
  · subst j
    let s := Equiv.swap i 0
    let f : ℕ → G := fun _ => g⁻¹
    have he : reind (move s f) (d (0,1)) = d (i,g) := by
      rw [reind_d]
      congr 1
      change (s.symm 0, (1 : G) * (g⁻¹)⁻¹) = (i,g)
      simp [s]
    have hh := congrArg (fun x : W G => x (i,h)) (comm_ev (move_comm ha s f) (d (0,1)))
    rw [he] at hh
    simpa [s, f, coeff] using hh.symm
  · simpa [hj] using hc.symm

theorem coeff_inj {a b : Operator (W G)} (ha : a ∈ R G) (hb : b ∈ R G) (h : ∀ g, coeff a g = coeff b g) : a = b := by
  apply extd
  rintro ⟨i,g⟩
  ext ⟨j,k⟩
  rw [entry ha, entry hb, h]
theorem coeff_count (a : Operator (W G)) : {h | coeff a h ≠ 0}.Countable := by
  have hs := (memℓp_gen_iff two_pos).1 (a (d (0,1))).property
  apply (hs.countable_support.image Prod.snd).mono
  intro g hg
  exact ⟨(0,g), (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) _).ne', rfl⟩
theorem conj_coeff {a : Operator (W G)} (ha : a ∈ R G) (hc : a ∈ (R G).carrier.centralizer) (g h : G) :
    coeff a h = coeff a (g*h*g⁻¹) := by
  have he := congrArg (fun x : W G => x (0,g*h)) (comm_ev (hc (rot g) (rot_mem g)) (d (0,1)))
  simpa only [rot_d, rot_ev, mul_one, inv_mul_cancel_left, entry ha, if_true, inv_one] using he
theorem coeff_comm {a : Operator (W G)} (ha : a ∈ R G) (g : G) (hc : ∀ x, coeff a x ≠ 0 → Commute g x) :
    Commute (rot g) a := by
  apply coeff_inj (mul_mem (rot_mem g) ha) (mul_mem ha (rot_mem g))
  intro h
  change rot g (a (d (0,1))) (0,h) = a (rot g (d (0,1))) (0,h)
  simp only [rot_ev, rot_d, entry ha, if_true, inv_one, mul_one]
  by_cases he : g⁻¹*h = h*g⁻¹
  · rw [he]
  have h₁ : coeff a (g⁻¹*h) = 0 := by
    by_contra hn
    apply he
    apply mul_left_cancel (a := g⁻¹)
    simpa only [mul_assoc] using (hc _ hn).inv_left.eq
  have h₂ : coeff a (h*g⁻¹) = 0 := by
    by_contra hn
    apply he
    apply mul_right_cancel (b := g⁻¹)
    simpa only [mul_assoc] using (hc _ hn).inv_left.eq
  rw [h₁,h₂]
end

abbrev U := ULift.{u} ℝ
noncomputable def fg : Subgroup (Equiv.Perm U.{u}) where
  carrier := {g | {x | g x ≠ x}.Finite}
  one_mem' := by simp
  mul_mem' := fun ha hb => (ha.union hb).subset (Equiv.Perm.set_support_mul_subset _ _)
  inv_mem' := by
    intro a ha
    change {x | a⁻¹ x ≠ x}.Finite
    change {x | a x ≠ x}.Finite at ha
    have he : {x | a⁻¹ x ≠ x} = {x | a x ≠ x} := by
      ext x
      change (a.symm x ≠ x) ↔ (a x ≠ x)
      rw [ne_eq, a.symm_apply_eq, eq_comm (a := x)]
    rwa [he]
abbrev F := ↥fg.{u}
noncomputable def sw (a b : U.{u}) : F.{u} := by
  classical
  refine ⟨Equiv.swap a b, ?_⟩
  apply (Set.finite_singleton a |>.insert b).subset
  intro x hx
  change Equiv.swap a b x ≠ x at hx
  by_contra hh
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hh
  exact hx (Equiv.swap_apply_of_ne_of_ne hh.2 hh.1)
theorem sw_sq (a b : U.{u}) : sw a b * sw a b = 1 := Subtype.ext (Equiv.swap_mul_self a b)
theorem sw_ne (a b : U.{u}) (h : a ≠ b) : sw a b ≠ 1 := by
  intro he
  exact h (by simpa [sw] using (congrArg (fun t : F.{u} => t.val a) he).symm)
theorem outside (s : Set F.{u}) (hs : s.Countable) (a : U.{u}) : ∃ b : U.{u}, b ≠ a ∧ ∀ g ∈ s, g.val b = b := by
  let t : Set U.{u} := ⋃ g ∈ s, {x | g.val x ≠ x}
  have hh : (insert a t).Countable := (hs.biUnion fun g _ => (show {x | g.val x ≠ x}.Finite from g.property).countable).insert a
  have hn : ¬ ∀ b : U.{u}, b ∈ insert a t := by
    intro hb
    have hu : insert a t = Set.univ := Set.eq_univ_of_forall hb
    rw [hu] at hh
    exact not_countable (Set.countable_univ_iff.mp hh)
  push Not at hn
  obtain ⟨b, hb⟩ := hn
  simp only [Set.mem_insert_iff, not_or] at hb
  exact ⟨b, hb.1, fun g hg => not_ne_iff.mp fun h => hb.2 (Set.mem_iUnion₂_of_mem hg h)⟩
theorem sw_comm {g : F.{u}} {a b : U.{u}} (ha : g.val a = a) (hb : g.val b = b) : Commute (sw a b) g := by
  classical
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change Equiv.swap a b (g.val x) = g.val (Equiv.swap a b x)
  by_cases hxa : x = a
  · subst x; simp [ha, hb]
  by_cases hxb : x = b
  · subst x; simp [ha, hb]
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne (fun h => hxa (g.val.injective (h.trans ha.symm))) (fun h => hxb (g.val.injective (h.trans hb.symm)))]
theorem sw_moves {g : F.{u}} {a b : U.{u}} (ha : g.val a ≠ a) : (sw a b * g * sw a b).val b ≠ b := by
  classical
  change Equiv.swap a b (g.val (Equiv.swap a b b)) ≠ b
  rw [Equiv.swap_apply_right]
  intro h
  exact ha ((Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left a b).symm))

theorem factor : IsNonTypeIFactor (R F.{u}) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun a : Operator (W F.{u}) => a (d (0,1)) (0,1)) h
    simp at he
  · rintro a ⟨ha,hc⟩
    refine ⟨coeff a 1, coeff_inj ha (smul_R (one_mem _) _) ?_⟩
    intro g
    by_cases hg : g = 1
    · subst g; simp [coeff]
    have hz : coeff a g = 0 := by
      by_contra hne
      have hx : ∃ x, g.val x ≠ x := by
        by_contra! h
        apply hg
        exact Subtype.ext (Equiv.ext h)
      obtain ⟨x,hx⟩ := hx
      obtain ⟨y,_,hy⟩ := outside _ (coeff_count a) x
      have ht := conj_coeff ha hc (sw x y) g
      rw [inv_eq_of_mul_eq_one_right (sw_sq x y)] at ht
      apply sw_moves hx
      apply hy
      change coeff a (sw x y * g * sw x y) ≠ 0
      rwa [← ht]
    rw [hz]
    simp [coeff, hg]
  · rintro ⟨a,ha,hp,hne,hmin⟩
    have hk : ∃ k, coeff a k ≠ 0 := by
      by_contra! hn
      apply hne
      exact coeff_inj ha (zero_mem _) (fun g => by simpa [coeff] using hn g)
    obtain ⟨k,hk⟩ := hk
    obtain ⟨x,_,hx⟩ := outside _ (coeff_count a) ⟨0⟩
    obtain ⟨y,hy,hy'⟩ := outside _ (coeff_count a) x
    let u := rot (sw x y)
    have hu : u ∈ R F.{u} := rot_mem _
    have hcomm : Commute u a := coeff_comm ha _ (fun g hg => sw_comm (hx g hg) (hy' g hg))
    obtain ⟨hus,huu⟩ := rot_involution (sw_sq x y)
    let b := (2 : ℂ)⁻¹ • (1+u)
    have hb : IsStarProjection b := half_proj u hus huu
    have hba : Commute b a := (Commute.one_left a |>.add_left hcomm).smul_left _
    have hab : b*a ∈ R F.{u} := mul_mem (smul_R (add_mem (one_mem _) hu) _) ha
    have hr : (b*a).toLinearMap.range ≤ a.toLinearMap.range := by
      rintro _ ⟨z,rfl⟩
      exact ⟨b z, (comm_ev hba.eq z).symm⟩
    have hzero : coeff (u*a) k = 0 := by
      change coeff a ((sw x y)⁻¹*k) = 0
      by_contra hh
      have hh' := hx _ hh
      rw [inv_eq_of_mul_eq_one_right (sw_sq x y)] at hh'
      change Equiv.swap x y (k.val x) = x at hh'
      rw [hx k hk, Equiv.swap_apply_left] at hh'
      exact hy hh'
    have hval : coeff (b*a) k = (2 : ℂ)⁻¹ * coeff a k := by
      change (((2 : ℂ)⁻¹ • (1+u)) (a (d (0,1)))) (0,k) = _
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply]
      change (2 : ℂ)⁻¹ * (coeff a k + coeff (u*a) k) = _
      rw [hzero, add_zero]
    rcases hmin (b*a) hab (hb.mul hp hba) hr with h | h
    · rw [h] at hval
      exact hk (by simpa [coeff] using hval.symm)
    · rw [h] at hval
      exact hk (by linear_combination 2 * hval)

section
variable {G : Type*} [Group G] [DecidableEq G]
noncomputable def graphP (f : ℕ → G) : Operator (W G) := mask {x | x.2 = f x.1}
@[simp] theorem graph_ev (f : ℕ → G) (x : W G) (i : ℕ × G) : graphP f x i = if i.2 = f i.1 then x i else 0 :=
  mask_apply (s := {x : ℕ × G | x.2 = f x.1}) x i
@[simp] theorem graph_d (f : ℕ → G) (i : ℕ) (g : G) : graphP f (d (i,g)) = if g = f i then d (i,g) else 0 :=
  mask_d (s := {x : ℕ × G | x.2 = f x.1}) (i,g)
theorem graph_proj (f : ℕ → G) : IsStarProjection (graphP f) := mask_proj _

noncomputable def D (p : Operator (W G)) : Set (Operator (W G)) := ((R G).carrier ∪ {p}).centralizer
theorem D_mem {p x : Operator (W G)} (h : ∀ a ∈ R G, a*x=x*a) (hp : p*x=x*p) : x ∈ D p := by
  rintro a (ha | ha)
  · exact h a ha
  · obtain rfl : a = p := ha; exact hp
theorem D_proj {p x : Operator (W G)} (h : x ∈ D p) : p*x=x*p := h p (Or.inr rfl)

theorem graph_min (f : ℕ → G) : IsMinimalProjection (D (graphP f)).centralizer (graphP f) := by
  classical
  refine ⟨Set.subset_centralizer_centralizer (Or.inr rfl), graph_proj f, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun a : Operator (W G) => a (d (0,f 0)) (0,f 0)) he
    simp at hh
  · intro a ha hap har
    have hpa := proj_le hap (graph_proj f) har
    have hcut : ∀ i, cut i ∈ D (graphP f) := fun i => D_mem (fun _ h => (cut_comm h i).symm) (mask_comm _ _)
    let c : ℕ → ℂ := fun i => a (d (i,f i)) (i,f i)
    have hc : ∀ i, a (d (i,f i)) = c i • d (i,f i) := by
      intro i
      ext ⟨j,k⟩
      have h1 := congrArg (fun x : W G => x (j,k)) (comm_ev (ha _ (hcut i)) (d (i,f i)))
      have h2 := congrArg (fun z : Operator (W G) => z (d (i,f i)) (j,k)) hpa.2
      by_cases hji : j=i
      · subst j
        by_cases hk : k=f i
        · subst k
          change c i = c i * d (i,f i) (i,f i)
          simp
        · have he : a (d (i,f i)) (i,k) = 0 := by simpa [hk] using h2.symm
          change a (d (i,f i)) (i,k) = c i * d (i,f i) (i,k)
          simp [he, hk]
      · have he : a (d (i,f i)) (j,k) = 0 := by simpa [hji] using h1.symm
        change a (d (i,f i)) (j,k) = c i * d (i,f i) (j,k)
        simp [he, hji]
    have hc0 : ∀ i, c i = c 0 := by
      intro i
      let s := Equiv.swap i 0
      let t : ℕ → G := fun j => (f j)⁻¹ * f (s j)
      let z := reind (move s t)
      have hz : z ∈ D (graphP f) := by
        apply D_mem (fun _ h => (move_comm h s t).symm)
        ext x j
        simp only [mul_ev, graph_ev, reind_apply, move_ev, t]
        have he : j.2 * ((f j.1)⁻¹ * f (s j.1)) = f (s j.1) ↔ j.2 = f j.1 := by
          constructor
          · intro h
            have hh : (j.2 * (f j.1)⁻¹) * f (s j.1) = 1 * f (s j.1) := by simpa only [mul_assoc, one_mul] using h
            exact mul_inv_eq_one.mp (mul_right_cancel hh)
          · intro h
            simp [h, ← mul_assoc]
        by_cases hh : j.2 = f j.1
        · rw [if_pos hh, if_pos (he.mpr hh)]
        · rw [if_neg hh, if_neg (fun hk => hh (he.mp hk))]
      have he : z (d (0,f 0)) = d (i,f i) := by
        apply (reind_d _ _).trans
        congr 1
        apply (Equiv.symm_apply_eq _).2
        simp [t, s]
      have hh := comm_ev (ha z hz) (d (0,f 0))
      rw [hc, map_smul, he, hc] at hh
      have hh' := congrArg (fun x : W G => x (i,f i)) hh.symm
      change c i * d (i,f i) (i,f i) = c 0 * d (i,f i) (i,f i) at hh'
      simpa using hh'
    have hh := DFunLike.congr_fun hap.isIdempotentElem.eq (d (0,f 0))
    have hcc : c 0 * c 0 = c 0 := by
      change a (a (d (0,f 0))) = a (d (0,f 0)) at hh
      rw [hc, map_smul, hc, smul_smul] at hh
      have hh' := congrArg (fun x : W G => x (0,f 0)) hh
      change (c 0 * c 0) * d (0,f 0) (0,f 0) = c 0 * d (0,f 0) (0,f 0) at hh'
      simpa using hh'
    rcases mul_eq_zero.mp (show c 0 * (c 0 - 1) = 0 by rw [mul_sub, mul_one, hcc, sub_self]) with h | h
    · left
      apply extd
      rintro ⟨i,g⟩
      by_cases hg : g=f i
      · subst g; simp [hc, hc0, h]
      · have he := DFunLike.congr_fun hpa.1 (d (i,g))
        simpa [hg] using he.symm
    · right
      have h' := sub_eq_zero.mp h
      apply extd
      rintro ⟨i,g⟩
      have he := DFunLike.congr_fun hpa.1 (d (i,g))
      by_cases hg : g=f i
      · subst g; simp [hc, hc0, h']
      · simpa [hg] using he.symm

theorem graph_finite (g : G) (hg : g ≠ 1) (f : ℕ → G) : RFinite (R G) (graphP f) := by
  classical
  have hm := graph_min f
  refine ⟨?_, hm.2.1, 1, fun _ => graphP f, fun _ => hm, ?_⟩
  · intro ha
    have he : f 0 * g ≠ f 0 := fun h => hg (mul_left_cancel (show f 0 * g = f 0 * 1 by simpa using h))
    have hr : reind (move (Equiv.refl ℕ) (fun _ => g)) (d (0,f 0 * g)) = d (0,f 0) := by
      rw [reind_d]; congr 1; change (0, f 0 * g * g⁻¹) = (0, f 0); simp [mul_assoc]
    have hh := comm_ev (move_comm ha (Equiv.refl ℕ) (fun _ => g)) (d (0,f 0 * g))
    rw [hr] at hh
    have hz : d (0,f 0) = 0 := by simpa [he] using hh.symm
    have hb := congrArg (fun x : W G => x (0,f 0)) hz
    simp at hb
  · rw [iSup_const, (closedp (graph_proj f)).submodule_topologicalClosure_eq]

theorem graph_infinite (f : ℕ → G) : ¬ FiniteDimensional ℂ ↥(graphP f).toLinearMap.range := by
  classical
  intro h
  letI := h
  let v : ℕ → ↥(graphP f).toLinearMap.range := fun i => ⟨d (i,f i), (fixp (graph_proj f)).1 (by simp)⟩
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (d (i,f i)) (d (j,f j)) = _
    rw [inner_d]
    by_cases he : i=j
    · subst j; simp
    · simp [he]
  letI : Finite ℕ := hv.linearIndependent.finite
  exact not_finite ℕ

noncomputable def bothP (f : ℕ → G) : Operator (W G) := mask {x | x.2 = 1 ∨ x.2 = f x.1}
@[simp] theorem both_ev (f : ℕ → G) (x : W G) (i : ℕ × G) : bothP f x i = if i.2 = 1 ∨ i.2 = f i.1 then x i else 0 :=
  mask_apply (s := {x : ℕ × G | x.2 = 1 ∨ x.2 = f x.1}) x i
@[simp] theorem both_d (f : ℕ → G) (i : ℕ) (g : G) : bothP f (d (i,g)) = if g=1 ∨ g=f i then d (i,g) else 0 :=
  mask_d (s := {x : ℕ × G | x.2 = 1 ∨ x.2 = f x.1}) (i,g)
theorem both_proj (f : ℕ → G) : IsStarProjection (bothP f) := mask_proj _

theorem join_eq (f : ℕ → G) (hf : ∀ i, f i ≠ 1) : projectionJoin (graphP (fun _ : ℕ => (1 : G))) (graphP f) = bothP f := by
  classical
  symm
  apply proj_eq (both_proj f)
  have hech : (bothP f).toLinearMap.range = (graphP (fun _ => (1 : G))).toLinearMap.range ⊔ (graphP f).toLinearMap.range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      have he : bothP f x = graphP (fun _ => (1 : G)) x + graphP f x := by
        ext ⟨i,g⟩
        change bothP f x (i,g) = graphP (fun _ => (1 : G)) x (i,g) + graphP f x (i,g)
        by_cases hg : g=1
        · subst g; simp [Ne.symm (hf i)]
        · by_cases h : g=f i <;> simp [hg,h,hf i]
      change bothP f x ∈ _
      rw [he]
      exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
    · apply sup_le
      all_goals
        rintro _ ⟨x,rfl⟩
        apply (fixp (both_proj f)).1
        ext ⟨i,g⟩
        by_cases hg : g=1 <;> by_cases hh : g=f i <;> simp [hg,hh]
  change (bothP f).toLinearMap.range = (_ ⊔ _ : Submodule ℂ (W G)).topologicalClosure
  rw [← hech]
  exact (closedp (both_proj f)).submodule_topologicalClosure_eq.symm

theorem join_cut (f : ℕ → G) (hf : ∀ i, f i ≠ 1) (hs : ∀ i, f i*f i=1) (hi : Function.Injective f) (n : ℕ) : cut n ∈ (D (bothP f)).centralizer := by
  classical
  intro a ha
  have hr (i : ℕ) (g : G) : a (d (i,g)) = rot g (a (d (i,1))) := by
    have h := comm_ev (ha (rot g) (Or.inl (rot_mem g))) (d (i,1))
    simpa using h.symm
  have hz (i j : ℕ) (hne : j ≠ i) (k : G) : a (d (i,1)) (j,k) = 0 := by
    have hfix (g : G) (hg : g=1 ∨ g=f i) : bothP f (a (d (i,g))) = a (d (i,g)) := by
      simpa [hg] using comm_ev (D_proj ha) (d (i,g))
    have hz' (g : G) (hg : g=1 ∨ g=f i) (h : G) (hh : ¬ (h=1 ∨ h=f j)) : a (d (i,g)) (j,h) = 0 := by
      have hq := congrArg (fun x : W G => x (j,h)) (hfix g hg)
      simpa only [both_ev, if_neg hh] using hq.symm
    by_cases hk : k=1 ∨ k=f j
    · have hnew : ¬ (f i*k=1 ∨ f i*k=f j) := by
        rcases hk with rfl | rfl
        · simpa only [mul_one, not_or] using And.intro (hf i) (fun he => hne (hi he).symm)
        · rintro (h | h)
          · exact hne (hi (mul_right_cancel (h.trans (hs j).symm))).symm
          · exact hf i (mul_right_cancel (h.trans (one_mul _).symm))
      have h := hz' (f i) (Or.inr rfl) (f i*k) hnew
      simpa only [hr i (f i), rot_ev, inv_mul_cancel_left] using h
    · exact hz' 1 (Or.inl rfl) k hk
  apply extd
  rintro ⟨i,g⟩
  ext ⟨j,k⟩
  simp only [mul_ev, cut_ev, cut_d]
  by_cases hij : j=i
  · subst j; split_ifs <;> simp
  · have h : a (d (i,g)) (j,k) = 0 := by rw [hr, rot_ev]; exact hz i j hij _
    split_ifs <;> simp [h]

theorem join_not_finite (f : ℕ → G) (hf : ∀ i, f i ≠ 1) (hs : ∀ i, f i*f i=1) (hi : Function.Injective f) : ¬ RFinite (R G) (bothP f) := by
  classical
  rintro ⟨_,_,n,e,he,hr⟩
  have hc (j : ℕ) : cut j ∈ D (bothP f) := D_mem (fun _ h => (cut_comm h j).symm) (mask_comm _ _)
  have hloc (i : Fin n) : ∃ j : ℕ, cut j * e i = e i := by
    obtain ⟨hm,hp,hne,hmin⟩ := he i
    have hh : ∃ j : ℕ, cut j * e i ≠ 0 := by
      by_contra! h
      apply hne
      ext x ⟨j,k⟩
      simpa using congrArg (fun a : Operator (W G) => a x (j,k)) (h j)
    obtain ⟨j,hj⟩ := hh
    have hce : Commute (cut j) (e i) := hm _ (hc j)
    refine ⟨j,(hmin _ ?_ ((cut_proj j).mul hp hce) ?_).resolve_left hj⟩
    · intro a ha
      exact ((show Commute a (cut j) from join_cut f hf hs hi j a ha).mul_right (hm a ha)).eq
    · rintro _ ⟨x,rfl⟩
      exact ⟨cut j x, (comm_ev hce.eq x).symm⟩
  choose k hk using hloc
  obtain ⟨j,hj⟩ := (Set.finite_range k).exists_notMem
  have hb : ∀ i, (e i).toLinearMap.range ≤ (cut j).toLinearMap.ker := by
    rintro i _ ⟨x,rfl⟩
    change cut j (e i x) = 0
    have hh := DFunLike.congr_fun (hk i) x
    change cut (k i) (e i x) = e i x at hh
    rw [← hh]
    ext ⟨a,b⟩
    have hne : j ≠ k i := fun h => hj ⟨i,h.symm⟩
    by_cases h : a=j <;> simp [h,hne]
  have hsub := Submodule.topologicalClosure_minimal _ (iSup_le hb) (ContinuousLinearMap.isClosed_ker (cut (G := G) j))
  rw [← hr] at hsub
  have hmem : d (j,(1 : G)) ∈ (bothP f).toLinearMap.range := (fixp (both_proj f)).1 (by simp)
  have hzero : cut j (d (j,(1 : G))) = 0 := hsub hmem
  have hh := congrArg (fun x : W G => x (j,1)) hzero
  simp at hh
end

noncomputable def tags (i : ℕ) : F.{u} := sw ⟨0⟩ ⟨(i : ℝ) + 1⟩
theorem tags_ne (i : ℕ) : tags.{u} i ≠ 1 := by
  apply sw_ne
  intro h
  have hh : (0 : ℝ) = (i : ℝ) + 1 := congrArg ULift.down h
  linarith [Nat.cast_nonneg (α := ℝ) i]
theorem tags_inj : Function.Injective tags.{u} := by
  intro i j h
  have he := congrArg (fun g : F.{u} => (g.val ⟨0⟩).down) h
  have hh : (i : ℝ) + 1 = (j : ℝ) + 1 := by simpa [tags,sw] using he
  exact_mod_cast add_right_cancel hh
end OMA.Counter

open OMA.Counter in
theorem OMA.solution : type_of% @OMA.S_mo_302201.main := by
  classical
  refine ⟨W F, inferInstance, inferInstance, inferInstance, R F, graphP (fun _ => 1), graphP tags,
    factor, graph_finite (tags 0) (tags_ne 0) _, graph_finite (tags 0) (tags_ne 0) _, ?_, ?_⟩
  · exact fun h => graph_infinite _ h.1
  · rw [join_eq tags tags_ne]
    exact join_not_finite tags tags_ne (fun i => sw_sq _ _) tags_inj
