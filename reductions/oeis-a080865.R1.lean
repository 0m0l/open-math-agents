import OMAStatements.S_oeis_a080865

-- Credit: @para1lel
-- Symmetry of spherical codes via Gram matrices. Both hypotheses involve
-- only finitely many labels, real quadratic inequalities and permutations.
namespace OMA.R_oeis_a080865_R1

open OMA.S_oeis_a080865

/-- Symmetrization. Preserve an arbitrary feasible off-diagonal Gram cap
while arranging at least the listed number of matrix symmetries. -/
def H1 : Prop :=
  ∀ i : Fin orders.length, let n := 15 + i.val
    ∀ t : ℝ, 0 < t → t < 1 →
    ∀ x : Fin n → Space, (∀ a, inner ℝ (x a) (x a) = 1) →
    (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) →
    ∃ y : Fin n → Space, (∀ a, inner ℝ (y a) (y a) = 1) ∧
      (∀ a b, a ≠ b → inner ℝ (y a) (y b) ≤ t) ∧
      ∃ σ : Fin (orders.get i) ↪ Equiv.Perm (Fin n),
        ∀ k a b, inner ℝ (y (σ k a)) (y (σ k b)) = inner ℝ (y a) (y b)

/-- Strict improvement. A Gram matrix with one more symmetry than listed
admits a competitor lying strictly below its off-diagonal cap. -/
def H2 : Prop :=
  ∀ i : Fin orders.length, let n := 15 + i.val
    ∀ t : ℝ, 0 < t → t < 1 →
    ∀ x : Fin n → Space, (∀ a, inner ℝ (x a) (x a) = 1) →
    (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) →
    ∀ σ : Fin (orders.get i + 1) ↪ Equiv.Perm (Fin n),
    (∀ k a b, inner ℝ (x (σ k a)) (x (σ k b)) = inner ℝ (x a) (x b)) →
    ∃ y : Fin n → Space, (∀ a, inner ℝ (y a) (y a) = 1) ∧
      ∀ a b, a ≠ b → inner ℝ (y a) (y b) < t

variable {n : ℕ} {x : Fin n → Space} {t : ℝ}

/-- Sort by the last nonzero coordinate, recording signs up to that
coordinate. This gives 2 + 4 + 8 classes of pairwise acute vectors. -/
lemma acute_pair (hn : 15 ≤ n) (hx : ∀ a, inner ℝ (x a) (x a) = 1) :
    ∃ a b, a ≠ b ∧ 0 < inner ℝ (x a) (x b) := by
  let key (v : Space) : Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool) :=
    if v 2 ≠ 0 then Sum.inr (.inr (decide (0 < v 0), decide (0 < v 1), decide (0 < v 2)))
    else if v 1 ≠ 0 then Sum.inr (.inl (decide (0 < v 0), decide (0 < v 1)))
    else Sum.inl (decide (0 < v 0))
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => key (x i)) (by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]; omega)
  have nonneg {a b : ℝ} (h : 0 < a ↔ 0 < b) : 0 ≤ b * a := by
    by_cases ha : 0 < a
    · exact mul_nonneg (h.mp ha).le ha.le
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt (mt h.mpr ha)) (le_of_not_gt ha)
  have pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 < a ↔ 0 < b) : 0 < b * a :=
    lt_of_le_of_ne (nonneg h) (mul_ne_zero hb ha).symm
  refine ⟨a, b, hab, ?_⟩
  have ha := hx a
  have hb := hx b
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    Pi.star_apply, star_trivial, add_assoc] at ha hb ⊢
  unfold key at he
  split_ifs at he <;> simp_all only [not_not, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    decide_eq_decide, reduceCtorEq, mul_zero, add_zero]
  · exact add_pos_of_nonneg_of_pos (nonneg he.1)
      (add_pos_of_nonneg_of_pos (nonneg he.2.1) (pos (by assumption) (by assumption) he.2.2))
  · exact add_pos_of_nonneg_of_pos (nonneg he.1) (pos (by assumption) (by assumption) he.2)
  · exact pos (by intro h; simp [h] at ha) (by intro h; simp [h] at hb) he

private lemma trial (n : ℕ) : ∃ z : Fin n → Space,
    (∀ a, inner ℝ (z a) (z a) = 1) ∧ ∀ a b, a ≠ b → inner ℝ (z a) (z b) < 1 := by
  let v (a : Fin n) : Space := !₂[1, (a.val : ℝ), 0]
  have hv (a) : ‖v a‖ ≠ 0 := norm_ne_zero_iff.mpr fun he => by
    have := congrArg (fun x : Space => x 0) he
    simp [v] at this
  let z (a) := ‖v a‖⁻¹ • v a
  have hz (a) : ‖z a‖ = 1 := by
    simp [z, norm_smul, inv_mul_cancel₀ (hv a)]
  refine ⟨z, fun i => by rw [real_inner_self_eq_norm_sq, hz, one_pow], ?_⟩
  intro a b hab
  have he : z a ≠ z b := by
    intro h
    have h₀ := congrArg (fun x : Space => x 0) h
    have h₁ := congrArg (fun x : Space => x 1) h
    simp [z, v] at h₀ h₁
    rw [h₀] at h₁
    apply hab
    apply Fin.ext
    exact_mod_cast mul_left_cancel₀ (inv_ne_zero (hv b)) h₁
  have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) 2
  rw [norm_sub_sq_real, hz, hz] at hp
  linarith

/-- Minimize the maximum off-diagonal entry on a product of spheres.
The strict subunit bound rules out repetitions in the optimizers. -/
private lemma cap_exists (hn : 15 ≤ n) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (∃ x : Fin n → Space, (∀ a, inner ℝ (x a) (x a) = 1) ∧
          ∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) ∧
      ∀ y : Fin n → Space, (∀ a, inner ℝ (y a) (y a) = 1) →
        ∃ a b, a ≠ b ∧ t ≤ inner ℝ (y a) (y b) := by
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  have hd : D.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [D]⟩
  let f (p : Fin n × Fin n) (y : Fin n → Space) := inner ℝ (y p.1) (y p.2)
  let M := D.sup' hd f
  have hM : Continuous M := Continuous.finset_sup' hd fun p _ =>
    (continuous_apply p.1).inner (𝕜 := ℝ) (continuous_apply p.2)
  have hit (y) : ∃ a b, a ≠ b ∧ M y = inner ℝ (y a) (y b) := by
    obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup' hd (fun q => f q y)
    exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, by dsimp only [M]; rw [Finset.sup'_apply, h]⟩
  let S := {y : Fin n → Space | ∀ a, inner ℝ (y a) (y a) = 1}
  have hc : IsCompact S := by
    have eq : S = {y : Fin n → Space | ∀ i, y i ∈ Metric.sphere (0 : Space) 1} := by
      ext y
      simp only [S, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right, real_inner_self_eq_norm_sq]
      exact forall_congr' fun i => ⟨fun h => by nlinarith [norm_nonneg (y i)], fun h => by rw [h, one_pow]⟩
    rw [eq]
    exact isCompact_pi_infinite fun _ => isCompact_sphere _ _
  obtain ⟨z, hz, hz'⟩ := trial n
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨z, hz⟩ hM.continuousOn
  have hb (a b) (hab : a ≠ b) : inner ℝ (x a) (x b) ≤ M x := by
    dsimp only [M]
    rw [Finset.sup'_apply]
    exact Finset.le_sup' (fun p => f p x) (show (a, b) ∈ D by simp [D, hab])
  obtain ⟨a, b, hab, h⟩ := acute_pair hn hx
  obtain ⟨c, d, hcd, he⟩ := hit z
  refine ⟨M x, h.trans_le (hb a b hab), (hmin (show z ∈ S from hz)).trans_lt ?_, ⟨x, hx, hb⟩, ?_⟩
  · rw [he]
    exact hz' c d hcd
  · intro y hy
    obtain ⟨i, j, hij, he⟩ := hit y
    exact ⟨i, j, hij, he ▸ hmin (show y ∈ S from hy)⟩

/-- A proper subspace leaves a normal direction available. Lift label a
by height (t/4)^a in this direction. For a < b the product of the heights
is at most t/4 times the square of the larger height, while the shrinkage
of the in-plane contribution saves at least t/2 times that square. -/
private lemma spans (ht : 0 < t) (ht1 : t < 1)
    (hx : ∀ a, inner ℝ (x a) (x a) = 1)
    (hb : ∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t)
    (hmin : ∀ y : Fin n → Space, (∀ a, inner ℝ (y a) (y a) = 1) →
        ∃ a b, a ≠ b ∧ t ≤ inner ℝ (y a) (y b)) :
    Submodule.span ℝ (Set.range x) = ⊤ := by
  by_contra hn
  obtain ⟨w, hw, hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hn)
  let u := ‖w‖⁻¹ • w
  have hu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw')]
  have ho (a) : inner ℝ (x a) u = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hw (x a) (Submodule.subset_span ⟨a, rfl⟩)
    simp only [u, real_inner_smul_right, h, mul_zero]
  have ho' (a) : inner ℝ u (x a) = 0 := by rw [real_inner_comm, ho]
  let r := t / 4
  have hr : 0 < r := by unfold r; linarith
  have hr' : r ≤ 1 := by unfold r; linarith
  let h (a : Fin n) := r ^ a.val
  let s (a) := Real.sqrt (1 - h a ^ 2)
  let y (a) := s a • x a + h a • u
  have hp (a) : 0 < h a := pow_pos hr _
  have hs (a) : 0 ≤ s a := Real.sqrt_nonneg _
  have he (a) : s a ^ 2 = 1 - h a ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (hp a).le (pow_le_one₀ hr.le hr')))
  have eq (a b) : inner ℝ (y a) (y b) = s a * s b * inner ℝ (x a) (x b) + h a * h b := by
    simp only [y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ho, ho', hu]
    ring
  have hy (a) : inner ℝ (y a) (y a) = 1 := by
    rw [eq, hx]
    nlinarith [he a]
  have hlt (a b) (hab : a < b) : inner ℝ (y a) (y b) < t := by
    have hh : h b ≤ h a * (t / 4) := by
      change r ^ b.val ≤ r ^ a.val * r
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hr.le hr' hab
    have h₁ : s a * s b ≤ 1 - h a ^ 2 / 2 := by
      nlinarith [sq_nonneg (s a - s b), sq_nonneg (h b), he a, he b]
    rw [eq]
    apply lt_of_le_of_lt (add_le_add
      ((mul_le_mul_of_nonneg_left (hb _ _ hab.ne) (mul_nonneg (hs a) (hs b))).trans
        (mul_le_mul_of_nonneg_right h₁ ht.le)) (mul_le_mul_of_nonneg_left hh (hp a).le))
    nlinarith [mul_pos ht (sq_pos_of_pos (hp a))]
  obtain ⟨a, b, hab, hge⟩ := hmin y hy
  rcases lt_or_gt_of_ne hab with h | h
  · exact (hlt a b h).not_ge hge
  · rw [real_inner_comm] at hge
    exact (hlt b a h).not_ge hge

/-- The span condition identifies ambient orthogonal maps uniquely, even
when the code contains linear dependencies. -/
private lemma extend_perm (hs : Submodule.span ℝ (Set.range x) = ⊤)
    (σ : Equiv.Perm (Fin n)) (he : ∀ a b, inner ℝ (x (σ a)) (x (σ b)) = inner ℝ (x a) (x b)) :
    ∃ g : Space ≃ₗᵢ[ℝ] Space, ∀ a, g (x a) = x (σ a) := by
  have coeff (v : Space) : ∃ c : Fin n → ℝ, ∑ i, c i • x i = v :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (by rw [hs]; exact Submodule.mem_top)
  choose c hc using coeff
  let f (v : Space) := ∑ i, c v i • x (σ i)
  have h (v : Space) (a) : inner ℝ (f v) (x (σ a)) = inner ℝ v (x a) := by
    conv => rhs; rw [← hc v]
    simp only [f, sum_inner, real_inner_smul_left, he]
  have uniq (v w : Space) (hw : ∀ i, inner ℝ v (x (σ i)) = inner ℝ w (x (σ i))) : v = w := by
    have hv : ∀ i, inner ℝ (v - w) (x i) = 0 := fun i => by
      simpa [inner_sub_left, sub_eq_zero] using hw (σ.symm i)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    conv => lhs; rhs; rw [← hc (v - w)]
    simp only [inner_sum, real_inner_smul_right, hv, mul_zero, Finset.sum_const_zero]
  let F : Space →ₗᵢ[ℝ] Space :=
    { toFun := f
      map_add' := fun v w => uniq _ _ fun i => by simp only [inner_add_left, h]
      map_smul' := fun r v => uniq _ _ fun i => by simp only [RingHom.id_apply, real_inner_smul_left, h]
      norm_map' := fun v => by
        change ‖f v‖ = ‖v‖
        have hsq : inner ℝ (f v) (f v) = inner ℝ v v := by
          conv => lhs; rhs; unfold f
          conv => rhs; rhs; rw [← hc v]
          simp only [inner_sum, real_inner_smul_right, h]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
        nlinarith [norm_nonneg (f v), norm_nonneg v] }
  exact ⟨F.toLinearIsometryEquiv rfl, fun i => uniq (f (x i)) (x (σ i)) fun j =>
    (h (x i) j).trans (he i j).symm⟩

private lemma le_order_iff {P : Finset Space} (hp : Set.range x = (P : Set Space))
    (hi : Function.Injective x) (hs : Submodule.span ℝ (Set.range x) = ⊤) (m : ℕ) :
    (m : Cardinal) ≤ symmetryOrder P ↔ ∃ σ : Fin m ↪ Equiv.Perm (Fin n),
        ∀ k a b, inner ℝ (x (σ k a)) (x (σ k b)) = inner ℝ (x a) (x b) := by
  let G := {g : Space ≃ₗᵢ[ℝ] Space // g '' (P : Set Space) = P}
  change (m : Cardinal) ≤ Cardinal.mk G ↔ _
  rw [← Cardinal.mk_fin, Cardinal.le_def]
  constructor
  · rintro ⟨g⟩
    have act (k) (a) : ∃ b, x b = (g k).val (x a) := by
      change (g k).val (x a) ∈ Set.range x
      rw [hp]
      exact ((g k).property.subset) ⟨x a, hp.subset (Set.mem_range_self a), rfl⟩
    choose p h using act
    let σ (k) : Equiv.Perm (Fin n) := Equiv.ofBijective (p k)
      (Finite.injective_iff_bijective.mp fun a b hab => hi ((g k).val.injective
          ((h k a).symm.trans ((congrArg x hab).trans (h k b)))))
    have hσ (k a) : x (σ k a) = (g k).val (x a) := h k a
    have hinj : Function.Injective σ := by
      intro k l he
      apply g.injective
      apply Subtype.ext
      apply LinearIsometryEquiv.ext
      intro v
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (v := x) ℝ).mp
        (show v ∈ Submodule.span ℝ (Set.range x) by rw [hs]; exact Submodule.mem_top)
      simp only [map_sum, map_smul, ← hσ, he]
    refine ⟨⟨σ, hinj⟩, fun k a b => ?_⟩
    change inner ℝ (x (σ k a)) (x (σ k b)) = _
    rw [hσ, hσ, (g k).val.inner_map_map]
  · rintro ⟨σ, he⟩
    choose g hg using fun k => extend_perm hs (σ k) (he k)
    have mem (k) : g k '' (P : Set Space) = P := by
      rw [← hp, ← Set.range_comp, show g k ∘ x = x ∘ σ k from funext (hg k), Set.range_comp,
        Equiv.range_eq_univ, Set.image_univ]
    refine ⟨⟨fun k => ⟨g k, mem k⟩, ?_⟩⟩
    intro k l h
    have e : g k = g l := congrArg Subtype.val h
    apply σ.injective
    apply Equiv.ext
    intro i
    apply hi
    rw [← hg, ← hg, e]

/-- Enumerating a packing keeps both injectivity and unit norm. -/
private lemma label {P : Finset Space} (hP : IsPacking n P) :
    ∃ y : Fin n → Space, Set.range y = (P : Set Space) ∧ Function.Injective y ∧
      (∀ a, inner ℝ (y a) (y a) = 1) := by
  let e := (Finset.equivFinOfCardEq hP.1).symm
  refine ⟨fun a => (e a).val, ?_, Subtype.val_injective.comp e.injective, fun a => ?_⟩
  · ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact (e a).property
    · intro hv
      exact ⟨e.symm ⟨v, hv⟩, by simp⟩
  · rw [real_inner_self_eq_norm_sq, hP.2 _ (e a).property, one_pow]

private lemma chord (hx : ∀ a, inner ℝ (x a) (x a) = 1) (a b) :
    dist (x a) (x b) ^ 2 = 2 - 2 * inner ℝ (x a) (x b) := by
  rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hx, hx]
  ring

private lemma le_chord {P : Finset Space} (hp : Set.range x = (P : Set Space))
    (hi : Function.Injective x) {a b} (hab : a ≠ b) :
    separation P ≤ dist (x a) (x b) := by
  refine csInf_le ⟨0, ?_⟩ ⟨x a, hp.subset (Set.mem_range_self a), x b,
    hp.subset (Set.mem_range_self b), hi.ne hab, rfl⟩
  rintro d ⟨u, _, v, _, _, rfl⟩
  exact dist_nonneg

private lemma realize (hn : 15 ≤ n) (ht1 : t < 1)
    (hx : ∀ a, inner ℝ (x a) (x a) = 1)
    (hb : ∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t)
    (hmin : ∀ y : Fin n → Space, (∀ a, inner ℝ (y a) (y a) = 1) →
        ∃ a b, a ≠ b ∧ t ≤ inner ℝ (y a) (y b)) :
    ∃ P : Finset Space, Set.range x = (P : Set Space) ∧ Function.Injective x ∧
      IsOptimal n P ∧ Real.sqrt (2 - 2 * t) ≤ separation P := by
  classical
  have hi : Function.Injective x := by
    intro a b he
    by_contra hab
    have h := hb a b hab
    rw [he, hx] at h
    exact ht1.not_ge h
  let P := Finset.univ.image x
  have hp : Set.range x = (P : Set Space) := by simp [P]
  have hP : IsPacking n P := by
    refine ⟨by rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin], ?_⟩
    intro v hv
    obtain ⟨a, rfl⟩ := hp.symm.subset hv
    have ha := hx a
    rw [real_inner_self_eq_norm_sq] at ha
    nlinarith [norm_nonneg (x a)]
  have hsep : Real.sqrt (2 - 2 * t) ≤ separation P := by
    obtain ⟨a, b, hab, _⟩ := acute_pair hn hx
    refine le_csInf ⟨_, x a, hp.subset (Set.mem_range_self a), x b,
      hp.subset (Set.mem_range_self b), hi.ne hab, rfl⟩ ?_
    rintro d ⟨u, hu, v, hv, huv, rfl⟩
    obtain ⟨i, rfl⟩ := hp.symm.subset hu
    obtain ⟨j, rfl⟩ := hp.symm.subset hv
    apply Real.sqrt_le_iff.mpr
    refine ⟨dist_nonneg, ?_⟩
    rw [chord hx]
    linarith [hb i j (fun h => huv (congrArg x h))]
  refine ⟨P, hp, hi, ⟨hP, ?_⟩, hsep⟩
  intro Q hQ
  obtain ⟨y, hq, hy, hnorm⟩ := label hQ
  obtain ⟨a, b, hab, hle⟩ := hmin y hnorm
  refine (le_chord hq hy hab).trans (le_trans ?_ hsep)
  rw [← Real.sqrt_sq (dist_nonneg (x := y a) (y := y b)), chord hnorm]
  exact Real.sqrt_le_sqrt (by linarith)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080865.main := by
  intro h₁ h₂ i
  let n := 15 + i.val
  have hn : 15 ≤ n := Nat.le_add_right _ _
  obtain ⟨t, ht, ht1, ⟨x, hx, hb⟩, hmin⟩ := cap_exists hn
  obtain ⟨y, hy, hyb, σ, hσ⟩ := h₁ i t ht ht1 x hx hb
  obtain ⟨P, hp, hi, hP, hsep⟩ := realize hn ht1 hy hyb hmin
  have lower : (orders.get i : Cardinal) ≤ symmetryOrder P :=
    (le_order_iff hp hi (spans ht ht1 hy hyb hmin) _).mpr ⟨σ, hσ⟩
  have upper (Q) (hQ : IsOptimal n Q) : symmetryOrder Q ≤ (orders.get i : Cardinal) := by
    obtain ⟨z, hq, hz, hnorm⟩ := label hQ.1
    have hz' (a b) (hab : a ≠ b) : inner ℝ (z a) (z b) ≤ t := by
      have hd := hsep.trans ((hQ.2 P hP.1).trans (le_chord hq hz hab))
      have hs := (Real.sqrt_le_iff.mp hd).2
      rw [chord hnorm] at hs
      linarith
    by_contra! hgt
    have hm : ((orders.get i + 1 : ℕ) : Cardinal) ≤ symmetryOrder Q := by
      rw [Nat.cast_add, Nat.cast_one, Cardinal.natCast_add_one_le_iff]
      exact hgt
    obtain ⟨τ, hτ⟩ := (le_order_iff hq hz (spans ht ht1 hnorm hz' hmin) _).mp hm
    obtain ⟨w, hw, hw'⟩ := h₂ i t ht ht1 z hnorm hz' τ hτ
    obtain ⟨a, b, hab, hle⟩ := hmin w hw
    exact (hw' a b hab).not_ge hle
  refine ⟨⟨P, hP, (upper P hP).antisymm lower⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact upper Q hQ

end OMA.R_oeis_a080865_R1
