import OMAStatements.S_mo_168266

open OMA.S_mo_168266

namespace OMA.P_mo_168266
open scoped Classical

noncomputable def S {E : Type} [AddCommGroup E] [Module ℝ E] (fs : List (E →ᵃ[ℝ] ℝ)) (p : E) :=
  fs.map fun f => SignType.sign (f p)

lemma step {E : Type} [AddCommGroup E] [Module ℝ E] (g : E →ᵃ[ℝ] ℝ) (fs : List (E →ᵃ[ℝ] ℝ)) (B B' : ℕ)
    (hW0 : ∃ W : Finset E, W.card ≤ B ∧ ∀ p, ∃ w ∈ W, S fs w = S fs p)
    (hZ : (∃ p q, g p ≠ g q) → ∃ Z : Finset E, Z.card ≤ B' ∧ ∀ z, g z = 0 → ∃ w ∈ Z, g w = 0 ∧ S fs w = S fs z) :
    ∃ W : Finset E, W.card ≤ B + B' * 3 ∧ ∀ p, ∃ w ∈ W, S (g :: fs) w = S (g :: fs) p := by
  obtain ⟨W0, hc0, hW⟩ := hW0
  simp only [S, List.map_cons, List.cons.injEq] at *
  by_cases hc : ∀ p q, g p = g q
  · refine ⟨W0, by omega, fun p => ?_⟩
    obtain ⟨w, hw, h⟩ := hW p
    exact ⟨w, hw, by rw [hc w p], h⟩
  simp only [not_forall] at hc
  obtain ⟨Z, hcz, hZ⟩ := hZ hc
  let pick : E × SignType → E := fun x =>
    Classical.epsilon fun q => S fs q = S fs x.1 ∧ SignType.sign (g q) = x.2
  refine ⟨W0 ∪ (Z ×ˢ Finset.univ).image pick, ?_, fun p => ?_⟩
  · refine (Finset.card_union_le _ _).trans (add_le_add hc0 (Finset.card_image_le.trans ?_))
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right 3 hcz
  obtain ⟨w0, hw0, h0⟩ := hW p
  by_cases hs : SignType.sign (g w0) = SignType.sign (g p)
  · exact ⟨w0, Finset.mem_union_left _ hw0, hs, h0⟩
  have h00 : (0 : ℝ) ∈ segment ℝ (g w0) (g p) := by
    rw [segment_eq_uIcc, Set.mem_uIcc]
    by_contra h
    rcases lt_trichotomy (g w0) 0 with h1 | h1 | h1 <;> rcases lt_trichotomy (g p) 0 with h2 | h2 | h2 <;>
      first
      | exact h (Or.inl ⟨by linarith, by linarith⟩)
      | exact h (Or.inr ⟨by linarith, by linarith⟩)
      | simp [h1, h2] at hs
  rw [segment_eq_image_lineMap] at h00
  obtain ⟨t, ht, h00⟩ := h00
  have hz : S fs (AffineMap.lineMap w0 p t) = S fs p := by
    refine List.map_congr_left fun f hf => ?_
    have e := List.map_inj_left.1 h0 f hf
    have m : f (AffineMap.lineMap w0 p t) ∈ segment ℝ (f w0) (f p) := by
      rw [segment_eq_image_lineMap, f.apply_lineMap]
      exact ⟨t, ht, rfl⟩
    have C : Convex ℝ {x : ℝ | SignType.sign x = SignType.sign (f p)} := by
      rcases lt_trichotomy (f p) 0 with h | h | h
      · simp only [sign_neg h, sign_eq_neg_one_iff]; exact convex_Iio 0
      · simp only [h, sign_zero, sign_eq_zero_iff]; exact convex_singleton 0
      · simp only [sign_pos h, sign_eq_one_iff]; exact convex_Ioi 0
    exact C.segment_subset e rfl m
  obtain ⟨w, hw, hgw, hwz⟩ := hZ (AffineMap.lineMap w0 p t) (by rw [g.apply_lineMap, h00])
  have h := Classical.epsilon_spec (p := fun q => S fs q = S fs w ∧ SignType.sign (g q) = SignType.sign (g p))
    ⟨p, (hwz.trans hz).symm, rfl⟩
  exact ⟨pick (w, SignType.sign (g p)),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa using hw)), h.2, h.1.trans (hwz.trans hz)⟩

lemma decomp {E : Type} [AddCommGroup E] [Module ℝ E] (g : E →ᵃ[ℝ] ℝ) (p : E) : g p = g.linear p + g 0 :=
  congrFun g.decomp p

lemma count1 (fs : List (ℝ →ᵃ[ℝ] ℝ)) :
    ∃ W : Finset ℝ, W.card ≤ 3 * fs.length + 1 ∧ ∀ t, ∃ w ∈ W, S fs w = S fs t := by
  induction fs with
  | nil => exact ⟨{0}, by simp, fun t => ⟨0, by simp, rfl⟩⟩
  | cons g rest ih =>
    refine step g rest _ 1 ih fun ⟨p, q, hpq⟩ => ⟨{-g 0 / g.linear 1}, by simp, fun z hz => ⟨z, ?_, hz, rfl⟩⟩
    have e : ∀ x : ℝ, g x = x * g.linear 1 + g 0 := fun x => by
      rw [decomp, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have : g.linear 1 ≠ 0 := fun h => hpq (by rw [e, e q, h]; simp)
    rw [e] at hz
    rw [Finset.mem_singleton, eq_div_iff this]
    linarith

lemma count2 (fs : List (Plane →ᵃ[ℝ] ℝ)) :
    ∃ W : Finset Plane, W.card ≤ 5 * fs.length ^ 2 + 1 ∧ ∀ p, ∃ w ∈ W, S fs w = S fs p := by
  induction fs with
  | nil => exact ⟨{0}, by simp, fun t => ⟨0, by simp, rfl⟩⟩
  | cons g rest ih =>
    obtain ⟨W, hW, hWp⟩ := step g rest _ (3 * rest.length + 1) ih fun ⟨p, q, hpq⟩ => by
      set a := g.linear (1, 0) with ha
      set b := g.linear (0, 1) with hb
      have e : ∀ x : Plane, g x = a * x.1 + b * x.2 + g 0 := fun x => by
        have : x = x.1 • ((1, 0) : Plane) + x.2 • (0, 1) := by ext <;> simp
        rw [decomp]; conv_lhs => rw [this]
        rw [map_add, map_smul, map_smul, ← ha, ← hb, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]
      have hd : a ^ 2 + b ^ 2 ≠ 0 := fun h => by
        obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).1 h
        exact hpq (by rw [e, e q, pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2]; simp)
      let φ : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap ((-g 0 / (a ^ 2 + b ^ 2)) • (a, b))
        ((-g 0 / (a ^ 2 + b ^ 2)) • (a, b) + (-b, a))
      have hφ : ∀ t, φ t = (-g 0 / (a ^ 2 + b ^ 2) * a - t * b, -g 0 / (a ^ 2 + b ^ 2) * b + t * a) := fun t => by
        ext <;> simp [φ, AffineMap.lineMap_apply] <;> ring
      obtain ⟨W1, hW1, hW1p⟩ := count1 (rest.map fun f => f.comp φ)
      refine ⟨W1.image φ, Finset.card_image_le.trans (by simpa using hW1), fun z hz => ?_⟩
      have ht : φ ((a * z.2 - b * z.1) / (a ^ 2 + b ^ 2)) = z := by
        rw [e] at hz
        rw [hφ, show g 0 = -(a * z.1 + b * z.2) by linarith]
        ext <;> field_simp <;> ring
      obtain ⟨w, hw, h⟩ := hW1p ((a * z.2 - b * z.1) / (a ^ 2 + b ^ 2))
      refine ⟨φ w, Finset.mem_image_of_mem _ hw, ?_, by simpa [S, Function.comp_def, ht] using h⟩
      rw [e, hφ]; field_simp; ring
    refine ⟨W, hW.trans ?_, hWp⟩
    simp only [List.length_cons]; nlinarith

noncomputable def X : Plane →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
noncomputable def Y : Plane →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
noncomputable def K (c : ℝ) : Plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ Plane c

noncomputable def fns (e : Edge) : List (Plane →ᵃ[ℝ] ℝ) :=
  [(e.2.1-e.1.1) • (Y - K e.1.2) - (e.2.2-e.1.2) • (X - K e.1.1),
    Y - K e.1.2, Y - K e.2.2, X - K e.1.1, X - K e.2.1]

lemma edge_iff (e : Edge) (p q : Plane) (h : S (fns e) p = S (fns e) q) :
    (onEdge e p ↔ onEdge e q) ∧ (crosses e p ↔ crosses e q) := by
  have A : ∀ x y : ℝ, SignType.sign x = SignType.sign y → (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) :=
    fun x y h => by
      simp only [← sign_eq_one_iff (a := x), ← sign_eq_one_iff (a := y), ← sign_eq_neg_one_iff (a := x),
        ← sign_eq_neg_one_iff (a := y), ← sign_eq_zero_iff (a := x), ← sign_eq_zero_iff (a := y), h, and_self]
  simp [S, fns, X, Y, K] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨d1, d2, d3⟩ := A (det e p) (det e q) h1
  have a := A _ _ h2
  have b := A _ _ h3
  have c := A _ _ h4
  have d := A _ _ h5
  simp only [sub_pos, sub_neg] at a b c d
  simp only [onEdge, crosses, between, ← not_lt, a, b, c, d, d1, d2, d3, and_self]

end OMA.P_mo_168266

open scoped Classical in
open OMA.P_mo_168266 in
theorem OMA.solution : type_of% @OMA.S_mo_168266.main := by
  intro m polys hm
  obtain ⟨W, hW, hWp⟩ := count2 (polys.flatten.flatMap fns)
  refine ⟨W, ?_, fun p => ?_⟩
  · have hL : polys.flatten.length ≤ polys.length * m := by
      simpa [List.length_flatten] using List.sum_le_card_nsmul (polys.map List.length) m (by simpa using hm)
    have h5 : (polys.flatten.flatMap fns).length = 5 * polys.flatten.length := by
      induction polys.flatten <;> simp [fns, *] <;> omega
    rw [h5] at hW
    nlinarith [Nat.pow_le_pow_left hL 2]
  · obtain ⟨w, hw, hag⟩ := hWp p
    refine ⟨w, hw, List.map_congr_left fun es hes => ?_⟩
    have hE : ∀ e ∈ es, (onEdge e w ↔ onEdge e p) ∧ (crosses e w ↔ crosses e p) := fun e he =>
      edge_iff e w p (List.map_inj_left.2 fun f hf => List.map_inj_left.1 hag f
        (List.mem_flatMap.2 ⟨e, List.mem_flatten.2 ⟨es, hes, he⟩, hf⟩))
    unfold inside
    rw [List.countP_congr (fun e he => decide_eq_true_iff.trans ((hE e he).2.trans decide_eq_true_iff.symm)),
      decide_eq_decide]
    exact and_congr_left' (forall₂_congr fun e he => not_congr (hE e he).1)
