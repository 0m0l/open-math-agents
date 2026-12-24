import OMAStatements.S_oeis_a080866

-- Credit: @para1lel
-- Tammes contact graphs of optimizers with the fewest edges. Rattlers are allowed.
namespace OMA.R_oeis_a080866_R1

open OMA.S_oeis_a080866 Filter Topology

variable {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 3)} {t : ℝ}

private lemma edge_iff {a b : Fin n} :
    (a, b) ∈ (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t)) ↔ a < b ∧ inner ℝ (x a) (x b) = t := by
  simp

-- The same sign classes and product-of-spheres compactness argument as for A080865.
/-- Sort by the last nonzero coordinate, recording signs up to that
coordinate. This gives 2 + 4 + 8 classes of pairwise acute vectors. -/
lemma acute_pair (hn : 15 ≤ n) (hx : ∀ a, inner ℝ (x a) (x a) = 1) :
    ∃ a b, a ≠ b ∧ 0 < inner ℝ (x a) (x b) := by
  let key (v : EuclideanSpace ℝ (Fin 3)) : Bool ⊕ (Bool × Bool) ⊕ (Bool × Bool × Bool) :=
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

private lemma trial (n : ℕ) : ∃ z : Fin n → EuclideanSpace ℝ (Fin 3),
    (∀ a, inner ℝ (z a) (z a) = 1) ∧ ∀ a b, a ≠ b → inner ℝ (z a) (z b) < 1 := by
  let v (a : Fin n) : EuclideanSpace ℝ (Fin 3) := !₂[1, (a.val : ℝ), 0]
  have hv (a) : ‖v a‖ ≠ 0 := norm_ne_zero_iff.mpr fun he => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) he
    simp [v] at this
  let z (a) := ‖v a‖⁻¹ • v a
  have hz (a) : ‖z a‖ = 1 := by
    simp [z, norm_smul, inv_mul_cancel₀ (hv a)]
  refine ⟨z, fun i => by rw [real_inner_self_eq_norm_sq, hz, one_pow], ?_⟩
  intro a b hab
  have he : z a ≠ z b := by
    intro h
    have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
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
      (∃ x : Fin n → EuclideanSpace ℝ (Fin 3), (∀ a, inner ℝ (x a) (x a) = 1) ∧
          ∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) ∧
      ∀ y : Fin n → EuclideanSpace ℝ (Fin 3), (∀ a, inner ℝ (y a) (y a) = 1) →
        ∃ a b, a ≠ b ∧ t ≤ inner ℝ (y a) (y b) := by
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  have hd : D.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [D]⟩
  let f (p : Fin n × Fin n) (y : Fin n → EuclideanSpace ℝ (Fin 3)) := inner ℝ (y p.1) (y p.2)
  let M := D.sup' hd f
  have hM : Continuous M := Continuous.finset_sup' hd fun p _ =>
    (continuous_apply p.1).inner (𝕜 := ℝ) (continuous_apply p.2)
  have hit (y) : ∃ a b, a ≠ b ∧ M y = inner ℝ (y a) (y b) := by
    obtain ⟨p, hp, h⟩ := Finset.exists_mem_eq_sup' hd (fun q => f q y)
    exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, by dsimp only [M]; rw [Finset.sup'_apply, h]⟩
  let S := {y : Fin n → EuclideanSpace ℝ (Fin 3) | ∀ a, inner ℝ (y a) (y a) = 1}
  have hc : IsCompact S := by
    have eq : S = {y : Fin n → EuclideanSpace ℝ (Fin 3) | ∀ i, y i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} := by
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

private lemma norm_move {x v : EuclideanSpace ℝ (Fin 3)} (hx : inner ℝ x x = 1)
    (hv : inner ℝ x v = 0) {s : ℝ} (hs : 0 < s) :
    1 ≤ ‖x + s • v‖ ∧ (‖x + s • v‖ = 1 → v = 0) := by
  rw [real_inner_self_eq_norm_sq] at hx
  have he : ‖x + s • v‖ ^ 2 = 1 + (s * ‖v‖)^2 := by
    rw [norm_add_sq_real, hx, inner_smul_right, hv, norm_smul_of_nonneg hs.le]; ring
  constructor
  · nlinarith [norm_nonneg (x + s • v), sq_nonneg (s * ‖v‖)]
  intro h
  by_contra hne
  rw [h] at he
  nlinarith [pow_pos (mul_pos hs (norm_pos_iff.mpr hne)) 2]

/-- A noncontact has slack. At contact a strictly negative first variation
suffices. With a zero first variation use a nonpositive mixed term. -/
private lemma raw_bound {a b u v : EuclideanSpace ℝ (Fin 3)} (hle : inner ℝ a b ≤ t)
    (hstep : inner ℝ a b = t → inner ℝ u b + inner ℝ a v < 0 ∨
      (inner ℝ u b + inner ℝ a v ≤ 0 ∧ inner ℝ u v ≤ 0)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, inner ℝ (a + s • u) (b + s • v) ≤ t ∧
      (inner ℝ (a + s • u) (b + s • v) = t → inner ℝ a b = t) := by
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  rcases hle.eq_or_lt with he | hlt
  · let f (s : ℝ) := inner ℝ u b + inner ℝ a v + s * inner ℝ u v
    have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, f s ≤ 0 := by
      rcases hstep he with h | ⟨h,h'⟩
      · have hc : Continuous f := by unfold f; fun_prop
        have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousAt.continuousWithinAt
        exact (ht.eventually_lt_const (show f 0 < 0 by simpa [f] using h)).mono fun _ h => h.le
      exact pos.mono fun _ hs => add_nonpos h (mul_nonpos_of_nonneg_of_nonpos hs.le h')
    filter_upwards [pos, hsmall] with s hs hf
    refine ⟨?_, fun _ => he⟩
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, inner_smul_right, inner_smul_right]
    unfold f at hf
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hf]
  let g (s : ℝ) := inner ℝ (a + s • u) (b + s • v)
  have hc : Continuous g := by unfold g; fun_prop
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hc.continuousAt.continuousWithinAt
  exact (ht.eventually_lt_const (show g 0 < t by simpa [g] using hlt)).mono
    fun _ h => ⟨h.le, fun e => (h.ne e).elim⟩

/-- Simultaneous normalization of a small tangent step. Only pairs of fixed
vertices can retain their old contacts, since t is strictly positive. -/
private lemma move (ht : 0 < t) (hx :
      (∀ a, inner ℝ (x a) (x a) = 1) ∧ (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t)) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ a, inner ℝ (x a) (v a) = 0)
    (hs : ∀ a b, a < b → inner ℝ (x a) (x b) = t →
      inner ℝ (v a) (x b) + inner ℝ (x a) (v b) < 0 ∨
      (inner ℝ (v a) (x b) + inner ℝ (x a) (v b) ≤ 0 ∧ inner ℝ (v a) (v b) ≤ 0)) :
    ∃ y : Fin n → EuclideanSpace ℝ (Fin 3),
      ((∀ a, inner ℝ (y a) (y a) = 1) ∧ (∀ a b, a ≠ b → inner ℝ (y a) (y b) ≤ t)) ∧
      ∀ a b, (a,b) ∈ (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (y p.1) (y p.2) = t)) →
      (a,b) ∈ (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t)) ∧ v a = 0 ∧ v b = 0 := by
  let z (s : ℝ) (a : Fin n) := x a + s • v a
  have hall : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ a b, a < b → inner ℝ (z s a) (z s b) ≤ t ∧
      (inner ℝ (z s a) (z s b) = t → inner ℝ (x a) (x b) = t) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a < b
    · exact (raw_bound (u := v a) (v := v b) (hx.2 a b hab.ne) (hs a b hab)).mono
        fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hab h).elim
  have pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hp, hall⟩ := (pos.and hall).exists
  have hn (a) : 1 ≤ ‖z s a‖ ∧ (‖z s a‖ = 1 → v a = 0) := norm_move (hx.1 a) (hv a) hp
  have hp' (a) : 0 < ‖z s a‖ := zero_lt_one.trans_le (hn a).1
  let y (a) := ‖z s a‖⁻¹ • z s a
  have pair (a b) (hab : a < b) : inner ℝ (y a) (y b) ≤ t ∧
      (inner ℝ (y a) (y b) = t → inner ℝ (x a) (x b) = t ∧ v a = 0 ∧ v b = 0) := by
    obtain ⟨hle, he⟩ := hall a b hab
    have hid : inner ℝ (y a) (y b) * (‖z s a‖ * ‖z s b‖) = inner ℝ (z s a) (z s b) := by
      unfold y
      rw [real_inner_smul_left, inner_smul_right]
      field_simp [(hp' a).ne', (hp' b).ne']
    have h₁ := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (hn a).1 (hn b).1) ht.le
    rw [mul_one] at h₁
    constructor
    · apply le_of_mul_le_mul_right _ (mul_pos (hp' a) (hp' b))
      rw [hid]
      exact hle.trans h₁
    intro h
    rw [h] at hid
    have heq := le_antisymm hle (hid ▸ h₁ : t ≤ inner ℝ (z s a) (z s b))
    have hprod : ‖z s a‖ * ‖z s b‖ = 1 := mul_left_cancel₀ ht.ne' (by rw [hid, heq, mul_one])
    have ha := le_antisymm (le_of_not_gt fun h => (one_lt_mul_of_lt_of_le h (hn b).1).ne hprod.symm) (hn a).1
    have hb : ‖z s b‖ = 1 := by simpa [ha] using hprod
    exact ⟨he heq, (hn a).2 ha, (hn b).2 hb⟩
  refine ⟨y, ⟨?_, ?_⟩, ?_⟩
  · intro a
    rw [real_inner_self_eq_norm_sq]
    simp [y, norm_smul, (hp' a).ne']
  · intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact (pair _ _ h).1
    rw [real_inner_comm]
    exact (pair _ _ h).1
  · intro a b h
    obtain ⟨hab,he⟩ := edge_iff.mp h
    obtain ⟨h₀,ha,hb⟩ := (pair _ _ hab).2 he
    exact ⟨edge_iff.mpr ⟨hab,h₀⟩,ha,hb⟩

private lemma pinned_of_min (ht : 0 < t) (hx :
      (∀ a, inner ℝ (x a) (x a) = 1) ∧ (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t))
    (hmin : ∀ y : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ a, inner ℝ (y a) (y a) = 1) ∧ (∀ a b, a ≠ b → inner ℝ (y a) (y b) ≤ t) → (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t)).card ≤ (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (y p.1) (y p.2) = t)).card) :
    ∀ a b, a ≠ b → inner ℝ (x a) (x b) = t →
    ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 → inner ℝ (x a) w = 0 →
    ∃ c, a ≠ c ∧ inner ℝ (x a) (x c) = t ∧ 0 < inner ℝ w (x c) := by
  intro i j hij h w hw htang
  by_contra hno
  have no (k) (hik : i ≠ k) (hk : inner ℝ (x i) (x k) = t) : inner ℝ w (x k) ≤ 0 :=
    le_of_not_gt fun hpos => hno ⟨k,hik,hk,hpos⟩
  let v (a : Fin n) := if a = i then w else 0
  have hv (a) : inner ℝ (x a) (v a) = 0 := by
    by_cases ha : a = i <;> simp [v, ha, htang]
  obtain ⟨y, hy, hsub⟩ := move ht hx v hv (by
    intro a b hab he
    right
    by_cases ha : a = i
    · subst a
      simpa [v, hab.ne'] using no b hab.ne he
    by_cases hb : b = i
    · subst b
      rw [real_inner_comm] at he
      simpa [v, ha, real_inner_comm w (x a)] using no a (Ne.symm ha) he
    simp [v, ha, hb])
  apply (not_lt_of_ge (hmin y hy))
  apply Finset.card_lt_card
  refine ⟨fun ⟨a,b⟩ h => (hsub a b h).1, fun hrev => hw ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · simpa [v] using (hsub i j (hrev (edge_iff.mpr ⟨hlt,h⟩))).2.1
  rw [real_inner_comm] at h
  simpa [v] using (hsub j i (hrev (edge_iff.mpr ⟨hlt,h⟩))).2.2

private lemma single_inner (u : (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3))) (i : Fin n) (w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (PiLp.single 2 i w : (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3))) = inner ℝ (u i) w := by
  rw [PiLp.inner_apply]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro j _ hji
    simp [hji]
  · simp
  simp

/-- A separating vector is obtained by projecting the origin onto the
compact convex hull. The sign is chosen to decrease all active entries. -/
private lemma descent {K : Set (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3))} (hK : K.Finite) (hne : K.Nonempty)
    (h : (0 : (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3))) ∉ convexHull ℝ K) :
    ∃ u : (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3)), ∀ g ∈ K, inner ℝ u g < 0 := by
  have hc := convex_convexHull ℝ K
  obtain ⟨u,hu,he⟩ := exists_norm_eq_iInf_of_complete_convex
    (hne.mono (subset_convexHull ℝ K)) (hK.isCompact_convexHull ℝ).isComplete hc 0
  refine ⟨-u, fun g hg => ?_⟩
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hc hu).mp he g (subset_convexHull ℝ K hg)
  have hpos := real_inner_self_pos.mpr (show u ≠ 0 from fun e => h (e ▸ hu))
  simp only [zero_sub, inner_sub_right, inner_neg_left] at hp
  rw [inner_neg_left]
  linarith

private lemma balanced_of_optimal (ht : 0 < t) (hx :
      (∀ a, inner ℝ (x a) (x a) = 1) ∧ (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t))
    (hhit : ∀ y : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ a, inner ℝ (y a) (y a) = 1) ∧ (∀ a b, a ≠ b → inner ℝ (y a) (y b) ≤ t) → (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (y p.1) (y p.2) = t)).Nonempty) :
    0 ∈ convexHull ℝ (
      (fun p : Fin n × Fin n =>
        (PiLp.single 2 p.1 (x p.2 - t • x p.1) + PiLp.single 2 p.2 (x p.1 - t • x p.2) :
          (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3)))) '' ((Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t)) : Set (Fin n × Fin n))) := by
  by_contra h
  have hfin := ((Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t)).finite_toSet).image (fun p : Fin n × Fin n =>
        (PiLp.single 2 p.1 (x p.2 - t • x p.1) + PiLp.single 2 p.2 (x p.1 - t • x p.2) :
          (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3))))
  obtain ⟨u,hu⟩ := descent hfin (Set.image_nonempty.mpr (hhit x hx)) h
  let v (a : Fin n) := u a - inner ℝ (x a) (u a) • x a
  have hv (a) : inner ℝ (x a) (v a) = 0 := by
    simp only [v, inner_sub_right, inner_smul_right, hx.1, mul_one, sub_self]
  have hneg (a b) (hab : a < b) (he : inner ℝ (x a) (x b) = t) :
      inner ℝ (v a) (x b) + inner ℝ (x a) (v b) < 0 := by
    have hn := hu _ ⟨(a,b), edge_iff.mpr ⟨hab,he⟩, rfl⟩
    simp only [inner_add_right, single_inner, inner_sub_right, inner_smul_right] at hn
    unfold v
    rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_smul_right,
      he, real_inner_comm (u a) (x a), real_inner_comm (u b) (x b), real_inner_comm (u b) (x a)]
    linarith
  obtain ⟨y,hy,hsub⟩ := move ht hx v hv (fun a b hab he => Or.inl (hneg a b hab he))
  obtain ⟨⟨a,b⟩,hmem⟩ := hhit y hy
  obtain ⟨hmem',ha,hb⟩ := hsub a b hmem
  obtain ⟨hab,he⟩ := edge_iff.mp hmem'
  have hn := hneg a b hab he
  simp [ha,hb] at hn

private lemma hit_ordered (h : ∀ z : Fin n → EuclideanSpace ℝ (Fin 3), (∀ a, inner ℝ (z a) (z a) = 1) →
    ∃ a b, a ≠ b ∧ t ≤ inner ℝ (z a) (z b)) (z : Fin n → EuclideanSpace ℝ (Fin 3))
    (hz : ∀ a, inner ℝ (z a) (z a) = 1) : ∃ a b, a < b ∧ t ≤ inner ℝ (z a) (z b) := by
  obtain ⟨a,b,hab,hle⟩ := h z hz
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨a,b,hlt,hle⟩
  rw [real_inner_comm] at hle
  exact ⟨b,a,hlt,hle⟩

private lemma unit (u : UnitSphere) : inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) = 1 := by
  have hu := Metric.mem_sphere.mp u.property
  rw [dist_zero_right] at hu
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

private lemma chord (u v : UnitSphere) :
    dist u v ^ 2 = 2 - 2 * inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, unit, unit]
  ring

/-- The Gram bottleneck is realized by a pair and gives an upper bound on
separation for every competitor. Convert the full equality set as well. -/
private lemma realize (ht1 : t < 1) (hx :
      (∀ a, inner ℝ (x a) (x a) = 1) ∧ (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t))
    (h : ∀ z : Fin n → EuclideanSpace ℝ (Fin 3), (∀ a, inner ℝ (z a) (z a) = 1) →
      ∃ a b, a ≠ b ∧ t ≤ inner ℝ (z a) (z b)) :
    ∃ z : Fin n ↪ UnitSphere, (∀ y : Fin n ↪ UnitSphere, separation y ≤ separation z) ∧
      contactCount z = (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ inner ℝ (x p.1) (x p.2) = t)).card := by
  have hu (a) : x a ∈ UnitSphere := by
    rw [Metric.mem_sphere, dist_zero_right]
    have h₁ := hx.1 a
    rw [real_inner_self_eq_norm_sq] at h₁
    nlinarith [norm_nonneg (x a)]
  let z : Fin n ↪ UnitSphere := ⟨fun a => ⟨x a, hu a⟩, by
    intro a b he
    have he' : x a = x b := congrArg Subtype.val he
    by_contra hab
    have hb := hx.2 a b hab
    rw [he',hx.1] at hb
    exact ht1.not_ge hb⟩
  have hz (a b) : dist (z a) (z b) ^ 2 = 2 - 2 * inner ℝ (x a) (x b) := chord _ _
  let d := Real.sqrt (2 - 2 * t)
  have hd : d ^ 2 = 2 - 2 * t := Real.sq_sqrt (by linarith)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have upper (y : Fin n ↪ UnitSphere) : separation y ≤ d := by
    obtain ⟨a,b,hab,hb⟩ := hit_ordered h (fun i => (y i : EuclideanSpace ℝ (Fin 3))) (fun i => unit _)
    refine le_trans (b := dist (y a) (y b)) (csInf_le ?_ ⟨a,b,hab,rfl⟩) ?_
    · refine ⟨0, ?_⟩
      rintro _ ⟨i,j,_,rfl⟩
      exact dist_nonneg
    nlinarith [chord (y a) (y b)]
  have he : separation z = d := by
    apply le_antisymm (upper z)
    obtain ⟨a,b,hab,_⟩ := hit_ordered h x hx.1
    refine le_csInf ⟨_,a,b,hab,rfl⟩ ?_
    rintro _ ⟨i,j,hij,rfl⟩
    nlinarith [hz i j, hx.2 i j hij.ne, dist_nonneg (x := z i) (y := z j)]
  refine ⟨z, fun y => (upper y).trans he.ge, ?_⟩
  unfold contactCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  rintro ⟨a,b⟩ _
  dsimp only
  rw [he]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have hc := hz a b
    rw [h,hd] at hc
    linarith
  nlinarith [hz a b, dist_nonneg (x := z a) (y := z b)]

/-- Sparse case. On a locally pinned, balanced graph with fewer edges
than predicted the off-diagonal cap can be strictly improved. -/
def H1 : Prop :=
  ∀ k : Fin predictedContacts.length, let n := 15 + k.val
    ∀ t : ℝ, 0 < t → t < 1 → ∀ x : Fin n → EuclideanSpace ℝ (Fin 3),
    let E (z : Fin n → EuclideanSpace ℝ (Fin 3)) := Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ inner ℝ (z p.1) (z p.2) = t
    let G (p : Fin n × Fin n) : (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3)) :=
      PiLp.single (β := fun _ : Fin n => EuclideanSpace ℝ (Fin 3)) 2 p.1 (x p.2 - t • x p.1) +
      PiLp.single (β := fun _ : Fin n => EuclideanSpace ℝ (Fin 3)) 2 p.2 (x p.1 - t • x p.2)
    (∀ a, inner ℝ (x a) (x a) = 1) → (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) →
    (∀ a b, a ≠ b → inner ℝ (x a) (x b) = t →
      ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 → inner ℝ (x a) w = 0 →
      ∃ c, a ≠ c ∧ inner ℝ (x a) (x c) = t ∧ 0 < inner ℝ w (x c)) →
    0 ∈ convexHull ℝ (G '' (E x : Set (Fin n × Fin n))) →
    (E x).card < predictedContacts.get k →
    ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), (∀ a, inner ℝ (y a) (y a) = 1) ∧
      ∀ a b, a ≠ b → inner ℝ (y a) (y b) < t

/-- Dense case. For such a graph with more edges than predicted it suffices
to lose at least one contact in total without exceeding the cap. -/
def H2 : Prop :=
  ∀ k : Fin predictedContacts.length, let n := 15 + k.val
    ∀ t : ℝ, 0 < t → t < 1 → ∀ x : Fin n → EuclideanSpace ℝ (Fin 3),
    let E (z : Fin n → EuclideanSpace ℝ (Fin 3)) := Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ inner ℝ (z p.1) (z p.2) = t
    let G (p : Fin n × Fin n) : (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (Fin 3)) :=
      PiLp.single (β := fun _ : Fin n => EuclideanSpace ℝ (Fin 3)) 2 p.1 (x p.2 - t • x p.1) +
      PiLp.single (β := fun _ : Fin n => EuclideanSpace ℝ (Fin 3)) 2 p.2 (x p.1 - t • x p.2)
    (∀ a, inner ℝ (x a) (x a) = 1) → (∀ a b, a ≠ b → inner ℝ (x a) (x b) ≤ t) →
    (∀ a b, a ≠ b → inner ℝ (x a) (x b) = t →
      ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 → inner ℝ (x a) w = 0 →
      ∃ c, a ≠ c ∧ inner ℝ (x a) (x c) = t ∧ 0 < inner ℝ w (x c)) →
    0 ∈ convexHull ℝ (G '' (E x : Set (Fin n × Fin n))) →
    predictedContacts.get k < (E x).card →
    ∃ y : Fin n → EuclideanSpace ℝ (Fin 3), (∀ a, inner ℝ (y a) (y a) = 1) ∧
      (∀ a b, a ≠ b → inner ℝ (y a) (y b) ≤ t) ∧
      (E y).card < (E x).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080866.main := by
  classical
  intro hs hd k
  let n := 15 + k.val
  obtain ⟨t,ht,ht1,⟨x₀,h₀,hcap⟩,hopt⟩ := cap_exists (n := n) (by unfold n; omega)
  let E (z : Fin n → EuclideanSpace ℝ (Fin 3)) := Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ inner ℝ (z p.1) (z p.2) = t
  let Feasible (z : Fin n → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :=
    (∀ a, inner ℝ (z a) (z a) = 1) ∧ ∀ a b, a ≠ b → inner ℝ (z a) (z b) ≤ s
  have hits (y : Fin n → EuclideanSpace ℝ (Fin 3)) (hy : Feasible y t) : (E y).Nonempty := by
    obtain ⟨a,b,hab,hle⟩ := hit_ordered hopt y hy.1
    exact ⟨(a,b), edge_iff.mpr ⟨hab, le_antisymm (hy.2 _ _ hab.ne) hle⟩⟩
  have hex : ∃ m, ∃ x : Fin n → EuclideanSpace ℝ (Fin 3), Feasible x t ∧ (E x).card = m :=
    ⟨_, x₀, ⟨h₀,hcap⟩, rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec hex
  have hmin (y : Fin n → EuclideanSpace ℝ (Fin 3)) (hy : Feasible y t) : (E x).card ≤ (E y).card :=
    he.le.trans (Nat.find_min' hex ⟨y,hy,rfl⟩)
  have hp := pinned_of_min ht hx hmin
  have hb := balanced_of_optimal ht hx hits
  obtain ⟨z,hz,hcard⟩ := realize ht1 hx hopt
  refine ⟨z,hz,hcard.trans ?_⟩
  rcases lt_trichotomy (E x).card (predictedContacts.get k) with hl | heq | hg
  · obtain ⟨y,hy,hy'⟩ := hs k t ht ht1 x hx.1 hx.2 hp hb hl
    obtain ⟨i,j,hij,hij'⟩ := hopt y hy
    exact (hij'.not_gt (hy' i j hij)).elim
  · exact heq
  obtain ⟨y,hu,hy,hy'⟩ := hd k t ht ht1 x hx.1 hx.2 hp hb hg
  exact ((hmin y ⟨hu,hy⟩).not_gt hy').elim

end OMA.R_oeis_a080866_R1
