import FormalConjectures.ErdosProblems.«668»

section
open Erdos668 Erdos90 Finset
open scoped Classical EuclideanGeometry

theorem OMA.solution : type_of% @Erdos668.erdos_668.parts.ii := by
  let mk (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]
  have m0 (x y : ℝ) : mk x y 0 = x := rfl; have m1 (x y : ℝ) : mk x y 1 = y := rfl
  have dsq (a b : ℝ²) : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp [Real.dist_eq]
  have d1 (a b : ℝ²) : dist a b = 1 ↔ (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 1 :=
    ⟨fun h => by rw [← dsq, h, one_pow], fun h => by
      have : dist a b ^ 2 = 1 ^ 2 := by rw [dsq, h, one_pow]
      nlinarith [dist_nonneg (x := a) (y := b)]⟩
  have dout (a b : ℝ²) : dist (s(a, b)).out.1 (s(a, b)).out.2 = dist a b := by
    have h : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq s(a, b)
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  let p0 := mk 0 0; let p1 := mk 1 0; let p2 := mk (1 / 2) (Real.sqrt 3 / 2); let p3 := mk (1 / 2) (-(Real.sqrt 3 / 2))
  let R0 : Finset ℝ² := {p0, p1, p2, p3}; have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have n01 : p0 ≠ p1 := fun h => by have := congrArg (· 0) h; norm_num [p0, p1, mk] at this
  have n02 : p0 ≠ p2 := fun h => by have := congrArg (· 0) h; norm_num [p0, p2, mk] at this
  have n03 : p0 ≠ p3 := fun h => by have := congrArg (· 0) h; norm_num [p0, p3, mk] at this
  have n12 : p1 ≠ p2 := fun h => by have := congrArg (· 0) h; norm_num [p1, p2, mk] at this
  have n13 : p1 ≠ p3 := fun h => by have := congrArg (· 0) h; norm_num [p1, p3, mk] at this
  have n23 : p2 ≠ p3 := fun h => by have := congrArg (· 1) h; simp [p2, p3, mk] at this; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  have h5 : 5 ≤ maxUnitDistances 4 := by
    let E : Finset (Sym2 ℝ²) := {s(p0, p1), s(p0, p2), s(p0, p3), s(p1, p2), s(p1, p3)}
    have hE : #E = 5 := by simp [E, n01, n02, n03, n12, n13, n23, n01.symm, n02.symm, n12.symm, n13.symm, n23.symm]
    have hsub : E ⊆ R0.sym2.filter fun p => dist p.out.1 p.out.2 = 1 := fun e he => by
      simp only [E, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        exact mem_filter.2 ⟨mk_mem_sym2_iff.2 ⟨by simp [R0], by simp [R0]⟩, by rw [dout, d1]; simp [p0, p1, p2, p3, m0, m1]; try nlinarith only [h3]⟩
    exact (hE ▸ card_le_card hsub).trans (le_csSup (unitDistanceCounts_BddAbove 4) ⟨R0, by simp [R0, n01, n02, n03, n12, n13, n23], rfl⟩)
  have hp23 {q : ℝ²} (h0 : dist q p0 = 1) (h1 : dist q p1 = 1) : q = p2 ∨ q = p3 := by
    have h0' := (d1 q p0).1 h0; have h1' := (d1 q p1).1 h1; simp only [p0, p1, m0, m1, sub_zero] at h0' h1'
    have hq0 : q 0 = 1 / 2 := by nlinarith only [h0', h1']
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by nlinarith only [h0', hq0, h3] : q 1 ^ 2 = (Real.sqrt 3 / 2) ^ 2) with h | h
    · exact .inl (by ext i; fin_cases i; exact hq0; exact h)
    · exact .inr (by ext i; fin_cases i; exact hq0; exact h)
  have hiso (S : Finset ℝ²) (hcard : #S = 4) (hdist : 5 ≤ unitDistNum S) : ∃ f : ℝ² ≃ᵢ ℝ², f '' (R0 : Set ℝ²) = (S : Set ℝ²) := by
    let off := S.sym2.filter (!·.IsDiag)
    have hoff : #off = 6 := by
      rw [show off = S.sym2 \ S.image (fun x => s(x, x)) by
        ext p; induction p using Sym2.ind with | _ a b =>
          simp only [off, mem_filter, mem_sdiff, mem_image, Sym2.isDiag_iff_proj_eq, mk_mem_sym2_iff, Sym2.eq_iff, Bool.not_eq_true', decide_eq_false_iff_not]
          exact ⟨fun ⟨h, hne⟩ => ⟨h, fun ⟨x, _, e⟩ => hne (by rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)⟩, fun ⟨h, hn⟩ => ⟨h, fun e => hn ⟨a, h.1, .inl ⟨rfl, e⟩⟩⟩⟩]
      rw [card_sdiff_of_subset (fun p hp => let ⟨x, hx, e⟩ := mem_image.1 hp; e ▸ mk_mem_sym2_iff.2 ⟨hx, hx⟩),
        card_sym2, card_image_of_injective _ (fun _ _ h => (Sym2.eq_iff.1 h).elim And.left And.left), hcard]; decide
    let good := S.sym2.filter fun p => dist p.out.1 p.out.2 = 1
    have hgo : good ⊆ off := fun p hp => by
      obtain ⟨hs, hd⟩ := mem_filter.1 hp; refine mem_filter.2 ⟨hs, ?_⟩
      induction p using Sym2.ind with | _ a b =>
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Sym2.isDiag_iff_proj_eq]
        rintro rfl; rw [dout, dist_self] at hd; norm_num at hd
    have hbad : #(off \ good) ≤ 1 := by have := card_sdiff_add_card_eq_card hgo; change #(off \ good) + unitDistNum S = #off at this; omega
    obtain ⟨s, t, hsS, htS, hst, hoth⟩ : ∃ s t, s ∈ S ∧ t ∈ S ∧ s ≠ t ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a, b) ≠ s(s, t) → dist a b = 1 := by
      by_cases hbn : (off \ good).Nonempty
      · obtain ⟨e, he⟩ := hbn; induction e using Sym2.ind with | _ s t =>
          have h1 := mem_filter.1 (mem_sdiff.1 he).1; obtain ⟨hsS, htS⟩ := mk_mem_sym2_iff.1 h1.1
          refine ⟨s, t, hsS, htS, by simpa using h1.2, fun a ha b hb hab hne => ?_⟩
          by_contra hnd; exact hne (card_le_one.1 hbad _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mk_mem_sym2_iff.2 ⟨ha, hb⟩, by simpa using hab⟩, fun h => hnd (by simpa [dout] using (mem_filter.1 h).2)⟩) _ he)
      · obtain ⟨s, _, hs1, hS1, hc1⟩ := card_eq_succ.1 hcard; obtain ⟨t, _, _, hS2, _⟩ := card_eq_succ.1 hc1
        refine ⟨s, t, hS1 ▸ mem_insert_self _ _, hS1 ▸ mem_insert_of_mem (hS2 ▸ mem_insert_self _ _), fun h => hs1 (h ▸ hS2 ▸ mem_insert_self _ _), fun a ha b hb hab _ => ?_⟩
        by_contra hnd; exact hbn ⟨s(a, b), mem_sdiff.2 ⟨mem_filter.2 ⟨mk_mem_sym2_iff.2 ⟨ha, hb⟩, by simpa using hab⟩, fun h => hnd (by simpa [dout] using (mem_filter.1 h).2)⟩⟩
    obtain ⟨u, v, huv, hST⟩ := card_eq_two.1 (show #(S \ {s, t}) = 2 by rw [card_sdiff_of_subset (insert_subset hsS (singleton_subset_iff.2 htS)), hcard, card_pair hst])
    have huS : u ∈ S ∧ u ≠ s ∧ u ≠ t := by have : u ∈ S \ {s, t} := hST ▸ mem_insert_self _ _; simpa [mem_sdiff] using this
    have hvS : v ∈ S ∧ v ≠ s ∧ v ≠ t := by have : v ∈ S \ {s, t} := hST ▸ mem_insert_of_mem (mem_singleton_self _); simpa [mem_sdiff] using this
    have hSne a b (h1 : a ≠ s) (h2 : a ≠ t) : s(a, b) ≠ s(s, t) := fun h => by rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h1 rfl; exact h2 rfl]
    have huv1 : dist u v = 1 := hoth u huS.1 v hvS.1 huv (hSne _ _ huS.2.1 huS.2.2)
    have hus1 : dist u s = 1 := hoth u huS.1 s hsS huS.2.1 (hSne _ _ huS.2.1 huS.2.2)
    have hut1 : dist u t = 1 := hoth u huS.1 t htS huS.2.2 (hSne _ _ huS.2.1 huS.2.2)
    have hvs1 : dist v s = 1 := hoth v hvS.1 s hsS hvS.2.1 (hSne _ _ hvS.2.1 hvS.2.2)
    have hvt1 : dist v t = 1 := hoth v hvS.1 t htS hvS.2.2 (hSne _ _ hvS.2.1 hvS.2.2)
    obtain ⟨f, hf0, hf1⟩ : ∃ f : ℝ² ≃ᵢ ℝ², f p0 = u ∧ f p1 = v := by
      let c := v 0 - u 0; let d := v 1 - u 1; have hcd : c ^ 2 + d ^ 2 = 1 := by have := (d1 u v).1 huv1; dsimp only [c, d]; linarith
      let rot (q : ℝ²) := mk (u 0 + c * q 0 - d * q 1) (u 1 + d * q 0 + c * q 1)
      let f : ℝ² ≃ᵢ ℝ² := ⟨⟨rot, fun r => mk (c * (r 0 - u 0) + d * (r 1 - u 1)) (-d * (r 0 - u 0) + c * (r 1 - u 1)),
        fun q => by
          ext i; fin_cases i
          · simp only [rot, Fin.zero_eta, Fin.isValue, m0, m1]; linear_combination q 0 * hcd
          · simp only [rot, Fin.mk_one, Fin.isValue, m0, m1]; linear_combination q 1 * hcd,
        fun r => by
          ext i; fin_cases i
          · simp only [rot, Fin.zero_eta, Fin.isValue, m0, m1]; linear_combination (r 0 - u 0) * hcd
          · simp only [rot, Fin.mk_one, Fin.isValue, m0, m1]; linear_combination (r 1 - u 1) * hcd⟩,
        isometry_iff_dist_eq.2 fun p q => by
          have hsq : dist (rot p) (rot q) ^ 2 = dist p q ^ 2 := by rw [dsq, dsq]; simp only [rot, m0, m1]; linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * hcd
          nlinarith [dist_nonneg (x := rot p) (y := rot q), dist_nonneg (x := p) (y := q)]⟩
      exact ⟨f, by ext i; fin_cases i <;> simp [f, rot, p0, m0, m1], by ext i; fin_cases i <;> simp [f, rot, p1, m0, m1, c, d]⟩
    have hpre x (hux : dist u x = 1) (hvx : dist v x = 1) : f.symm x = p2 ∨ f.symm x = p3 :=
      hp23 (by rw [← f.dist_eq, f.apply_symm_apply, hf0, dist_comm]; exact hux) (by rw [← f.dist_eq, f.apply_symm_apply, hf1, dist_comm]; exact hvx)
    have hSeq : (S : Set ℝ²) = {u, v, s, t} := by
      ext x; simp only [mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hx => ?_, fun h => by rcases h with rfl | rfl | rfl | rfl <;> [exact huS.1; exact hvS.1; exact hsS; exact htS]⟩
      by_cases h : x ∈ ({s, t} : Finset ℝ²)
      · simp only [mem_insert, mem_singleton] at h; tauto
      · have : x ∈ ({u, v} : Finset ℝ²) := hST ▸ mem_sdiff.2 ⟨hx, h⟩; simp only [mem_insert, mem_singleton] at this; tauto
    refine ⟨f, ?_⟩; rw [hSeq, show (R0 : Set ℝ²) = {p0, p1, p2, p3} by simp [R0]]
    rcases hpre s hus1 hvs1 with hs2 | hs3 <;> rcases hpre t hut1 hvt1 with ht2 | ht3
    · exact (hst (f.symm.injective (hs2.trans ht2.symm))).elim
    · simp [Set.image_insert_eq, hf0, hf1, hs2 ▸ f.apply_symm_apply s, ht3 ▸ f.apply_symm_apply t]
    · simp only [Set.image_insert_eq, Set.image_singleton, hf0, hf1, ht2 ▸ f.apply_symm_apply t, hs3 ▸ f.apply_symm_apply s]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · exact (hst (f.symm.injective (hs3.trans ht3.symm))).elim
  rintro H; rcases H 4 (by omega) with ⟨A, B, hAc, hBc, hAm, hBm, hAB⟩
  obtain ⟨f, hf⟩ := hiso A hAc (by omega); obtain ⟨g, hg⟩ := hiso B hBc (by omega)
  exact hAB ⟨f.symm.trans g, by rw [← hf, ← hg, Set.image_image]; simp⟩

end
