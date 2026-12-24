import OMAStatements.S_mo_391957
import Mathlib

namespace OMA_Helpers

abbrev W := { p : ℝ × ℝ // (p.1 - 1) ^ 2 + p.2 ^ 2 = 1 ∨ (p.1 + 1) ^ 2 + p.2 ^ 2 = 1 }

lemma mem_iff (x y : ℝ) : ((x - 1) ^ 2 + y ^ 2 = 1 ∨ (x + 1) ^ 2 + y ^ 2 = 1) ↔
    y ^ 2 = |x| * (2 - |x|) := by
  constructor
  · rintro (h | h)
    · have : 0 ≤ x := by nlinarith [sq_nonneg x, sq_nonneg y]
      rw [abs_of_nonneg this]; linarith
    · have : x ≤ 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      rw [abs_of_nonpos this]; linarith
  · intro h
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h; left; linarith
    · rw [abs_of_nonpos hx] at h; right; linarith

lemma W_eq (w : W) : w.1.2 ^ 2 = |w.1.1| * (2 - |w.1.1|) := (mem_iff _ _).1 w.2

lemma W_le (w : W) : |w.1.1| ≤ 2 := by
  by_contra h
  push Not at h
  nlinarith [W_eq w, sq_nonneg w.1.2]

def o : W := ⟨(0, 0), by left; norm_num⟩

lemma eq_o (w : W) (h : w.1.1 = 0) : w = o := by
  have h2 := W_eq w
  rw [h] at h2
  have h3 : w.1.2 = 0 := by simpa using h2
  exact Subtype.ext (Prod.ext h h3)

lemma compactW : CompactSpace W := by
  refine isCompact_iff_compactSpace.mp ?_
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := ((-2, -1) : ℝ × ℝ)) (b := (2, 1))) ?_ ?_
  · exact (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))
  · intro p hp
    have h1 := abs_le.1 (W_le ⟨p, hp⟩)
    have h2 := W_eq ⟨p, hp⟩
    simp only at h1 h2
    have h3 : |p.2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (|p.1| - 1)])
    have h4 := abs_le.1 h3
    exact ⟨⟨h1.1, h4.1⟩, ⟨h1.2, h4.2⟩⟩

lemma connW : ConnectedSpace W := by
  have : PreconnectedSpace W := by
    refine ⟨isPreconnected_of_forall o ?_⟩
    intro w _
    obtain ⟨σ, hσ, hy⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ w.1.2 = σ * |w.1.2| := by
      rcases le_total 0 w.1.2 with h | h
      · exact ⟨1, by norm_num, by rw [abs_of_nonneg h]; ring⟩
      · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
    have hw := W_le w
    let g : unitInterval → W := fun t =>
      ⟨(t.1 * w.1.1, σ * √(|t.1 * w.1.1| * (2 - |t.1 * w.1.1|))), by
        refine (mem_iff _ _).2 ?_
        rw [mul_pow, hσ, one_mul, Real.sq_sqrt]
        have : |t.1 * w.1.1| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg t.2.1]
          nlinarith [t.2.1, t.2.2, abs_nonneg w.1.1]
        exact mul_nonneg (abs_nonneg _) (by linarith)⟩
    have hg : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    refine ⟨Set.range g, Set.subset_univ _, ⟨0, ?_⟩, ⟨1, ?_⟩, isPreconnected_range hg⟩
    · exact eq_o _ (by simp [g])
    · refine Subtype.ext (Prod.ext (by simp [g]) ?_)
      simp only [g, Set.Icc.coe_one, one_mul]
      rw [← W_eq w, Real.sqrt_sq_eq_abs, ← hy]
  exact { toNonempty := ⟨o⟩ }

lemma contr0 (ε : ℝ) (h0 : 0 < ε) (h2 : ε ≤ 2) : ContractibleSpace {w : W | |w.1.1| < ε} := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨o, by simpa [o] using h0⟩, ⟨?_⟩⟩
  have hs : ∀ (t : unitInterval) (w : {w : W | |w.1.1| < ε}),
      |(1 - t.1) * w.1.1.1| ≤ |w.1.1.1| := by
    intro t w
    rw [abs_mul, abs_of_nonneg (by linarith [t.2.2])]
    nlinarith [t.2.1, t.2.2, abs_nonneg w.1.1.1]
  have hpos : ∀ (w : {w : W | |w.1.1| < ε}), 0 < 2 - |w.1.1.1| := by
    intro w
    have : |w.1.1.1| < ε := w.2
    linarith
  refine
    { toFun := fun q => ⟨⟨((1 - q.1.1) * q.2.1.1.1,
        q.2.1.1.2 * √((1 - q.1.1) * (2 - (1 - q.1.1) * |q.2.1.1.1|) / (2 - |q.2.1.1.1|))), ?_⟩, ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · refine (mem_iff _ _).2 ?_
    have h := hpos q.2
    have h1 := hs q.1 q.2
    have h3 : 0 ≤ 1 - q.1.1 := by linarith [q.1.2.2]
    rw [abs_mul, abs_of_nonneg h3] at h1 ⊢
    rw [mul_pow, Real.sq_sqrt, W_eq]
    · field_simp
    · exact div_nonneg (mul_nonneg h3 (by linarith)) h.le
  · exact (hs q.1 q.2).trans_lt q.2.2
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine Continuous.prodMk (by fun_prop) (Continuous.mul (by fun_prop) (Continuous.sqrt ?_))
    exact Continuous.div (by fun_prop) (by fun_prop) (fun q => (hpos q.2).ne')
  · intro w
    refine Subtype.ext (Subtype.ext (Prod.ext (by simp) ?_))
    have := (hpos w).ne'
    simp [div_self this]
  · intro w
    refine Subtype.ext (Subtype.ext (Prod.ext (by simp [o]) (by simp [o])))

lemma nhd0 (U : Set W) (hU : IsOpen U) (h : o ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ {w : W | |w.1.1| < ε} ⊆ U := by
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hU o h
  refine ⟨min (min δ (δ ^ 2 / 2)) 1, by positivity, min_le_right _ _, ?_⟩
  intro w hw
  have hw : |w.1.1| < min (min δ (δ ^ 2 / 2)) 1 := hw
  rw [lt_min_iff, lt_min_iff] at hw
  apply hb
  have h2 : |w.1.2| < δ := by
    apply abs_lt_of_sq_lt_sq _ hδ.le
    nlinarith [W_eq w, sq_nonneg |w.1.1|]
  simp only [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, o, Real.dist_eq, sub_zero]
  exact max_lt hw.1.1 h2

lemma aux1 (X y : ℝ) (hX : 0 < X) (h : y ^ 2 = X * (2 - X)) : 1 + (y / X) ^ 2 = 2 / X := by
  rw [div_pow, h]; field_simp; ring

lemma aux2 (X y : ℝ) (hX : 0 < X) : 2 * (y / X) / (2 / X) = y := by
  field_simp

lemma aux3 (X y m : ℝ) (hX : 0 < X) : y / X - m = (y - m * X) / X := by
  field_simp

lemma locW (w : W) (U : Set W) (hU : IsOpen U) (hw : w ∈ U) :
    ∃ V : Set W, IsOpen V ∧ w ∈ V ∧ V ⊆ U ∧ ContractibleSpace V := by
  by_cases h0 : w.1.1 = 0
  · obtain rfl := eq_o w h0
    obtain ⟨ε, h1, h2, h3⟩ := nhd0 U hU hw
    exact ⟨_, isOpen_lt (by fun_prop) (by fun_prop), by simpa [o] using h1, h3,
      contr0 ε h1 (by linarith)⟩
  obtain ⟨s, hs, hsw⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * w.1.1 := by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have habs : ∀ x : ℝ, 0 < s * x → |x| = s * x := by
    intro x hx
    rcases hs with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hgp : ∀ m : ℝ, 0 < s * (s * (2 / (1 + m ^ 2))) := by
    intro m
    rw [← mul_assoc, hss]; positivity
  let g : ℝ → W := fun m => ⟨(s * (2 / (1 + m ^ 2)), 2 * m / (1 + m ^ 2)), by
    refine (mem_iff _ _).2 ?_
    rw [habs _ (hgp m), ← mul_assoc, hss]
    field_simp
    ring⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk (continuous_const.mul ?_) ?_
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun m => by positivity)
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun m => by positivity)
  have hinv : ∀ v : W, 0 < s * v.1.1 → g (v.1.2 / (s * v.1.1)) = v := by
    intro v hv
    have h1 := W_eq v
    rw [habs _ hv] at h1
    have h2 := aux1 _ _ hv h1
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change s * (2 / (1 + (v.1.2 / (s * v.1.1)) ^ 2)) = _
      rw [h2, div_div_cancel₀ (by norm_num), ← mul_assoc, hss, one_mul]
    · change 2 * (v.1.2 / (s * v.1.1)) / (1 + (v.1.2 / (s * v.1.1)) ^ 2) = _
      rw [h2]; exact aux2 _ _ hv
  have hinv2 : ∀ m : ℝ, (g m).1.2 / (s * (g m).1.1) = m := by
    intro m
    change 2 * m / (1 + m ^ 2) / (s * (s * (2 / (1 + m ^ 2)))) = m
    rw [← mul_assoc, hss]; field_simp
  set m0 := w.1.2 / (s * w.1.1) with hm0
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hU.preimage hg) m0 (by
    change g m0 ∈ U
    rw [hinv w hsw]; exact hw)
  let V : Set W := {v | 0 < s * v.1.1 ∧ |v.1.2 - m0 * (s * v.1.1)| < δ * (s * v.1.1)}
  have hV : ∀ v : W, 0 < s * v.1.1 →
      (v ∈ V ↔ v.1.2 / (s * v.1.1) ∈ Metric.ball m0 δ) := by
    intro v hv
    rw [Metric.mem_ball, Real.dist_eq, aux3 _ _ _ hv, abs_div, abs_of_pos hv, div_lt_iff₀ hv]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · have o1 : IsOpen {v : W | 0 < s * v.1.1} := isOpen_lt (by fun_prop) (by fun_prop)
    have o2 : IsOpen {v : W | |v.1.2 - m0 * (s * v.1.1)| < δ * (s * v.1.1)} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact o1.inter o2
  · exact (hV w hsw).2 (Metric.mem_ball_self hδ)
  · intro v hv
    have := hb ((hV v hv.1).1 hv)
    rw [Set.mem_preimage, hinv v hv.1] at this
    exact this
  · have : ContractibleSpace (Metric.ball m0 δ) :=
      (convex_ball m0 δ).contractibleSpace ⟨m0, Metric.mem_ball_self hδ⟩
    let e : V ≃ₜ Metric.ball m0 δ :=
      { toFun := fun v => ⟨v.1.1.2 / (s * v.1.1.1), (hV v.1 v.2.1).1 v.2⟩
        invFun := fun m => ⟨g m.1, (hV _ (hgp m.1)).2 (by rw [hinv2]; exact m.2)⟩
        left_inv := fun v => Subtype.ext (hinv v.1 v.2.1)
        right_inv := fun m => Subtype.ext (hinv2 m.1)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact Continuous.div (by fun_prop) (by fun_prop) (fun v => v.2.1.ne')
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact hg.comp continuous_subtype_val }
    exact e.contractibleSpace

lemma ball_split (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin n)), IsPreconnected A ∧ IsPreconnected B ∧
      A ∪ B = Metric.ball c r \ {c} := by
  match n with
  | 0 =>
    refine ⟨∅, ∅, isPreconnected_empty, isPreconnected_empty, ?_⟩
    ext v
    simp [Subsingleton.elim v c]
  | 1 =>
    have hl : IsLinearMap ℝ (fun v : EuclideanSpace ℝ (Fin 1) => v 0) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨Metric.ball c r ∩ {v | v 0 < c 0}, Metric.ball c r ∩ {v | c 0 < v 0},
      ((convex_ball c r).inter (convex_halfSpace_lt hl _)).isPreconnected,
      ((convex_ball c r).inter (convex_halfSpace_gt hl _)).isPreconnected, ?_⟩
    rw [← Set.inter_union_distrib_left, Set.diff_eq]
    congr 1
    ext v
    have : v = c ↔ v 0 = c 0 := by
      constructor
      · rintro rfl; rfl
      · intro h
        ext i
        rw [Subsingleton.elim i 0]; exact h
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff, this]
    exact ne_iff_lt_or_gt.symm
  | n + 2 =>
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < n + 2)
    have h := (isConnected_compl_singleton_of_one_lt_rank hrank
      (0 : EuclideanSpace ℝ (Fin (n + 2)))).isPreconnected
    let e := OpenPartialHomeomorph.univBall c r
    have hs : e.source = Set.univ := OpenPartialHomeomorph.univBall_source c r
    have ht : e.target = Metric.ball c r := OpenPartialHomeomorph.univBall_target c hr
    have h0 : e 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
    have himg : e '' {0}ᶜ = Metric.ball c r \ {c} := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨ht ▸ e.map_source (hs ▸ Set.mem_univ u), fun h => hu ?_⟩
        exact e.injOn (hs ▸ Set.mem_univ u) (hs ▸ Set.mem_univ 0) (h.trans h0.symm)
      · rintro ⟨hv, hvc⟩
        refine ⟨e.symm v, fun h => hvc ?_, e.right_inv (ht ▸ hv)⟩
        have h' : e.symm v = 0 := h
        rw [← e.right_inv (ht ▸ hv : v ∈ e.target), h', h0]; rfl
    have hp : IsPreconnected (e '' {0}ᶜ) :=
      h.image _ (OpenPartialHomeomorph.continuous_univBall c r).continuousOn
    exact ⟨_, _, hp, hp, by rw [Set.union_self, himg]⟩

lemma ivt {S : Set W} (hS : IsPreconnected S) (f : W → ℝ) (hf : Continuous f)
    (h0 : ∀ v ∈ S, f v ≠ 0) {a b : W} (ha : a ∈ S) (hb : b ∈ S) (h1 : f a < 0) (h2 : 0 < f b) :
    False := by
  obtain ⟨v, hv, h⟩ := hS.intermediate_value ha hb hf.continuousOn ⟨h1.le, h2.le⟩
  exact h0 v hv h

lemma notEuc (n : ℕ) (U : Set W) (hU : IsOpen U) (ho : o ∈ U)
    (φ : U ≃ₜ EuclideanSpace ℝ (Fin n)) : False := by
  let ψ : EuclideanSpace ℝ (Fin n) → W := fun e => (φ.symm e).1
  have hψ : Continuous ψ := continuous_subtype_val.comp φ.symm.continuous
  have hψo : ψ (φ ⟨o, ho⟩) = o := by simp [ψ]
  have hop : IsOpenMap ψ := hU.isOpenMap_subtype_val.comp φ.symm.isOpenMap
  have hinj : Function.Injective ψ := Subtype.val_injective.comp φ.symm.injective
  set c := φ ⟨o, ho⟩ with hc
  have hV0 : IsOpen {w : W | |w.1.1| < 1} := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hV0.preimage hψ) c (by
    change |(ψ c).1.1| < 1
    rw [hψo]; simp [o])
  obtain ⟨A, B, hA, hB, hAB⟩ := ball_split n c r hr
  obtain ⟨ε, he, he1, hsub⟩ := nhd0 (ψ '' Metric.ball c r) (hop _ Metric.isOpen_ball)
    ⟨c, Metric.mem_ball_self hr, hψo⟩
  have hcov : ∀ w : W, |w.1.1| < ε → w.1.1 ≠ 0 → w ∈ ψ '' A ∨ w ∈ ψ '' B := by
    intro w h1 h2
    obtain ⟨v, hv, rfl⟩ := hsub h1
    have : v ∈ A ∪ B := by
      rw [hAB]
      refine ⟨hv, fun h => h2 ?_⟩
      have h' : v = c := h
      rw [h', hψo]; rfl
    exact this.imp (Set.mem_image_of_mem _) (Set.mem_image_of_mem _)
  have hne : ∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ A ∪ B →
      ∀ v ∈ ψ '' S, v.1.1 ≠ 0 ∧ v.1.2 ≠ 0 := by
    rintro S hS _ ⟨v, hv, rfl⟩
    have h1 := hS hv
    rw [hAB] at h1
    have h2 : |(ψ v).1.1| < 1 := hb h1.1
    have h3 : (ψ v).1.1 ≠ 0 := fun h => h1.2 (hinj ((eq_o _ h).trans hψo.symm))
    refine ⟨h3, fun h => ?_⟩
    have h4 := W_eq (ψ v)
    rw [h] at h4
    have := abs_pos.2 h3
    nlinarith
  have hx : Continuous (fun w : W => w.1.1) := by fun_prop
  have hy : Continuous (fun w : W => w.1.2) := by fun_prop
  -- the three test points
  have ht : 0 < ε / 2 := by linarith
  have hq : 0 < ε / 2 * (2 - ε / 2) := mul_pos ht (by linarith)
  have hsq := Real.sq_sqrt hq.le
  have hsp := Real.sqrt_pos.2 hq
  set q := √(ε / 2 * (2 - ε / 2))
  have ha : |ε / 2| = ε / 2 := abs_of_pos ht
  let P1 : W := ⟨(ε / 2, q), (mem_iff _ _).2 (by rw [ha, hsq])⟩
  let P2 : W := ⟨(ε / 2, -q), (mem_iff _ _).2 (by rw [ha, neg_sq, hsq])⟩
  let P3 : W := ⟨(-(ε / 2), q), (mem_iff _ _).2 (by rw [abs_neg, ha, hsq])⟩
  have key : ∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ A ∪ B → IsPreconnected S →
      ¬ (P1 ∈ ψ '' S ∧ P2 ∈ ψ '' S) ∧ ¬ (P1 ∈ ψ '' S ∧ P3 ∈ ψ '' S) ∧
      ¬ (P2 ∈ ψ '' S ∧ P3 ∈ ψ '' S) := by
    intro S hS hSp
    have hi := hSp.image ψ hψ.continuousOn
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact ivt hi _ hy (fun v hv => (hne S hS v hv).2) h.2 h.1 (neg_lt_zero.2 hsp) hsp
    · exact ivt hi _ hx (fun v hv => (hne S hS v hv).1) h.2 h.1 (neg_lt_zero.2 ht) ht
    · exact ivt hi _ hx (fun v hv => (hne S hS v hv).1) h.2 h.1 (neg_lt_zero.2 ht) ht
  have k1 := key A Set.subset_union_left hA
  have k2 := key B Set.subset_union_right hB
  have c1 := hcov P1 (by change |ε / 2| < ε; rw [ha]; linarith) ht.ne'
  have c2 := hcov P2 (by change |ε / 2| < ε; rw [ha]; linarith) ht.ne'
  have c3 := hcov P3 (by change |-(ε / 2)| < ε; rw [abs_neg, ha]; linarith) (neg_lt_zero.2 ht).ne
  tauto

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_391957.main := by
  intro W
  refine ⟨OMA_Helpers.compactW, OMA_Helpers.connW, OMA_Helpers.locW, ?_⟩
  rintro ⟨n, h⟩
  obtain ⟨U, hU, ho, ⟨φ⟩⟩ := h OMA_Helpers.o
  exact OMA_Helpers.notEuc n U hU ho φ
