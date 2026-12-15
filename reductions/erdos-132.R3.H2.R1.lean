import OMAReductions.R_erdos_132_R3
import Mathlib

-- Credit: @RGerhardt-Pressmind
namespace OMA.R_erdos_132_R3_H2_R1
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open Filter

open scoped Classical

/-- A metric formulation: distance D has no point of the set halfway between
its endpoints. Together with the upper gap this makes nearness transitive. -/
theorem near_trans {P : Type*} [PseudoMetricSpace P] {A : Set P} {D : ℝ}
    (gap : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D / 2 ∨ dist a b = D)
    (noMid : ∀ a ∈ A, ∀ b ∈ A, ∀ m ∈ A, dist a b = D →
      dist a m = D / 2 → dist m b = D / 2 → False)
    {a m b : P} (ha : a ∈ A) (hm : m ∈ A) (hb : b ∈ A)
    (ham : dist a m ≤ D / 2) (hmb : dist m b ≤ D / 2) :
    dist a b ≤ D / 2 := by
  rcases gap a ha b hb with h | h
  · exact h
  · have tri := dist_triangle a m b
    exact (noMid a ha b hb m hm h (by linarith) (by linarith)).elim


private theorem half_coords {a b m : (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (hd : 0 ≤ D)
    (hab : dist a b = D) (ham : dist a m ≤ D / 2) (hmb : dist m b ≤ D / 2) :
    a 0 + b 0 = 2 * m 0 ∧ a 1 + b 1 = 2 * m 1 := by
  have identity : 2 * dist a m ^ 2 + 2 * dist m b ^ 2 = dist a b ^ 2 +
      (a 0 + b 0 - 2 * m 0) ^ 2 + (a 1 + b 1 - 2 * m 1) ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    ring
  have e₁ := (sq_le_sq₀ dist_nonneg (show 0 ≤ D/2 by linarith)).2 ham
  have e₂ := (sq_le_sq₀ dist_nonneg (show 0 ≤ D/2 by linarith)).2 hmb
  rw [hab] at identity
  have e₃ := sq_nonneg (a 0 + b 0 - 2 * m 0)
  have e₄ := sq_nonneg (a 1 + b 1 - 2 * m 1)
  have z₁ : (a 0 + b 0 - 2 * m 0)^2 = 0 := by nlinarith
  have z₂ : (a 1 + b 1 - 2 * m 1)^2 = 0 := by nlinarith
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp z₁), sub_eq_zero.mp (sq_eq_zero_iff.mp z₂)⟩

private theorem eq_if_same_halves {a b m p : (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (hd : 0 ≤ D)
    (hab : dist a b = D) (ham : dist a m ≤ D/2) (hmb : dist m b ≤ D/2)
    (hap : dist a p = D) (hmp : dist m p ≤ D/2) : p = b := by
  obtain ⟨x₁, y₁⟩ := half_coords hd hab ham hmb
  obtain ⟨x₂, y₂⟩ := half_coords hd hap ham hmp
  ext i
  fin_cases i <;> first | exact add_left_cancel (x₂.trans x₁.symm)
                        | exact add_left_cancel (y₂.trans y₁.symm)

/-- In the Euclidean plane the gap itself excludes a diameter midpoint as
soon as there are at least four points. -/
theorem no_midpoint {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (hn : 4 ≤ A.card) (hd : 0 < D)
    (gap : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D / 2 ∨ dist a b = D)
    {a b m : (EuclideanSpace ℝ (Fin 2))} (ha : a ∈ A) (hb : b ∈ A) (hm : m ∈ A)
    (hab : dist a b = D) (ham : dist a m = D / 2) (hmb : dist m b = D / 2) :
    False := by
  classical
  have small : ({a,b,m} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤ 3 := Finset.card_le_three
  obtain ⟨p,hp,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,b,m} : Finset (EuclideanSpace ℝ (Fin 2))).card < A.card by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hout
  obtain ⟨mx,my⟩ := half_coords hd.le hab ham.le hmb.le
  have hap_or_hbp : dist a p = D ∨ dist b p = D := by
    rcases gap a ha p hp with h₁ | h₁
    · rcases gap b hb p hp with h₂ | h₂
      · rw [dist_comm b p] at h₂
        obtain ⟨px,py⟩ := half_coords hd.le hab h₁ h₂
        have hpm : p = m := by
          ext i
          fin_cases i <;> first | exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (px.symm.trans mx)
                                | exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (py.symm.trans my)
        exact (hout (Or.inr (Or.inr hpm))).elim
      · exact Or.inr h₂
    · exact Or.inl h₁
  have hmp : dist m p = D := by
    rcases gap m hm p hp with near | far
    · rcases hap_or_hbp with h | h
      · exact (hout (Or.inr (Or.inl (eq_if_same_halves hd.le hab ham.le hmb.le h near)))).elim
      · rw [dist_comm a b] at hab
        rw [dist_comm a m] at ham
        rw [dist_comm m b] at hmb
        exact (hout (Or.inl (eq_if_same_halves hd.le hab hmb.le ham.le h near))).elim
    · exact far
  have bound (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ A) : dist x p ^ 2 ≤ D ^ 2 := by
    apply (sq_le_sq₀ dist_nonneg hd.le).2
    rcases gap x hx p hp with h | h <;> linarith
  have identity : 2 * dist a p^2 + 2 * dist b p^2 - dist a b^2 = 4 * dist m p^2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have x : m 0 = (a 0 + b 0)/2 := by linarith
    have y : m 1 = (a 1 + b 1)/2 := by linarith
    rw [x,y]
    ring
  rw [hab,hmp] at identity
  nlinarith [bound a ha, bound b hb, sq_pos_of_pos hd]

/-- At most one common diameter neighbor for two distinct vertices of a
planar set of diameter at most D. -/
theorem common_diameter_neighbor {a b c d : (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    (hab : a ≠ b) (hD : 0 < D) (ab : dist a b ≤ D) (cd : dist c d ≤ D)
    (ac : dist a c = D) (ad : dist a d = D) (bc : dist b c = D) (bd : dist b d = D) :
    c = d := by
  by_contra hcd
  let X := dist a b ^ 2
  let Y := dist a c ^ 2
  let Z := dist a d ^ 2
  let U := X + Y - dist b c ^ 2
  let V := X + Z - dist b d ^ 2
  let W := Y + Z - dist c d ^ 2
  have gram : 4*X*Y*Z + U*V*W - X*W^2 - Y*V^2 - Z*U^2 = 0 := by
    dsimp [X,Y,Z,U,V,W]
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
    ring
  dsimp [X,Y,Z,U,V,W] at gram
  rw [ac,ad,bc,bd] at gram
  have hfac : dist a b^2 * dist c d^2 * (4*D^2-dist a b^2-dist c d^2) = 0 := by
    linear_combination gram
  have z := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero
    (pow_ne_zero 2 (dist_ne_zero.mpr hab)) (pow_ne_zero 2 (dist_ne_zero.mpr hcd)))
  nlinarith [(sq_le_sq₀ dist_nonneg hD.le).2 ab, (sq_le_sq₀ dist_nonneg hD.le).2 cd,
    sq_pos_of_pos hD]

/-- An empty open interval (D/2,D) forces a unique singleton class. All
other points are at distance D from its center and mutually D/2-close. -/
theorem center_and_cluster {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (hn : 4 ≤ A.card) (hd : 0 < D)
    (gap : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D / 2 ∨ dist a b = D)
    (diam : ∃ a ∈ A, ∃ b ∈ A, dist a b = D) :
    ∃ c ∈ A, (∀ x ∈ A, x ≠ c → dist c x = D) ∧
      (∀ x ∈ A, x ≠ c → ∀ y ∈ A, y ≠ c → dist x y ≤ D/2) := by
  classical
  have bound (a : (EuclideanSpace ℝ (Fin 2))) (ha : a ∈ A) (b : (EuclideanSpace ℝ (Fin 2))) (hb : b ∈ A) : dist a b ≤ D := by
    rcases gap a ha b hb with h | h <;> linarith
  have close_trans {a m b : (EuclideanSpace ℝ (Fin 2))} (ha : a ∈ A) (hm : m ∈ A) (hb : b ∈ A)
      (h₁ : dist a m ≤ D/2) (h₂ : dist m b ≤ D/2) : dist a b ≤ D/2 :=
    near_trans (A := (A : Set (EuclideanSpace ℝ (Fin 2)))) gap
      (fun _ ha _ hb _ hm => no_midpoint hn hd gap ha hb hm) ha hm hb h₁ h₂
  have close_pair : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ dist x y ≤ D/2 := by
    by_contra! h
    obtain ⟨a,b,c,d,ha,hb,hc,hd',hab,hac,had,hbc,hbd,hcd⟩ :=
      Finset.three_lt_card_iff.mp hn
    have far (u : (EuclideanSpace ℝ (Fin 2))) (hu : u ∈ A) (v : (EuclideanSpace ℝ (Fin 2))) (hv : v ∈ A) (hne : u ≠ v) :
        dist u v = D := (gap u hu v hv).resolve_left (not_le.mpr (h u hu v hv hne))
    exact hcd (common_diameter_neighbor hab hd (bound a ha b hb) (bound c hc d hd')
      (far a ha c hc hac) (far a ha d hd' had) (far b hb c hc hbc) (far b hb d hd' hbd))
  obtain ⟨x,hx,y,hy,hxy,nearxy⟩ := close_pair
  have outside : ∃ c ∈ A, ¬ dist x c ≤ D/2 := by
    by_contra! hall
    obtain ⟨a,ha,b,hb,hab⟩ := diam
    have ax : dist a x ≤ D/2 := (dist_comm a x) ▸ hall a ha
    have := close_trans ha hx hb ax (hall b hb)
    linarith
  obtain ⟨c,hc,hout⟩ := outside
  have xc : dist x c = D := (gap x hx c hc).resolve_left hout
  have yfar (p : (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ A) (houtp : ¬ dist x p ≤ D/2) : dist y p = D :=
    (gap y hy p hp).resolve_left (fun hyp => houtp (close_trans hx hy hp nearxy hyp))
  have rest (p : (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ A) (hne : p ≠ c) : dist x p ≤ D/2 := by
    by_contra houtp
    exact hne (common_diameter_neighbor hxy hd (bound x hx y hy) (bound p hp c hc)
      ((gap x hx p hp).resolve_left houtp) xc (yfar p hp houtp) (yfar c hc hout))
  refine ⟨c,hc,?_,?_⟩
  · intro p hp hne
    rw [dist_comm c p]
    exact (gap p hp c hc).resolve_left (fun h => hout (close_trans hx hp hc (rest p hp hne) h))
  · intro p hp hpc q hq hqc
    have px : dist p x ≤ D/2 := (dist_comm p x) ▸ rest p hp hpc
    exact close_trans hp hx hq px (rest q hq hqc)

/-- Each length contributes at most 2(n−1) oriented pairs. -/
theorem all_ordered_counts {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (hn : 4 ≤ A.card) (hd : 0 < D)
    (gap : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D / 2 ∨ dist a b = D)
    (diam : ∃ a ∈ A, ∃ b ∈ A, dist a b = D) (r : ℝ) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = r)).card ≤ 2 * (A.card - 1) := by
  classical
  obtain ⟨c,hc,star,rest⟩ := center_and_cluster hn hd gap diam
  let S := A.erase c
  let pairs := A.offDiag.filter (fun p => dist p.1 p.2 = r)
  have size : S.card = A.card - 1 := Finset.card_erase_of_mem hc
  suffices B : pairs.card ≤ 2 * S.card by
    change pairs.card ≤ 2 * (A.card - 1)
    omega
  by_cases hr : r = D
  · have sub : pairs ⊆ (({c} : Finset (EuclideanSpace ℝ (Fin 2))) ×ˢ S) ∪ (S ×ˢ {c}) := by
      rintro ⟨x,y⟩ h
      obtain ⟨hxy,heq⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
      change dist x y = r at heq
      change x ∈ A at hx
      change y ∈ A at hy
      change x ≠ y at hne
      by_cases hxc : x = c
      · subst x
        exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_singleton_self _,Finset.mem_erase.mpr ⟨hne.symm,hy⟩⟩)
      · have hyc : y = c := by
          by_contra h
          have := rest x hx hxc y hy h
          linarith
        subst y
        exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hxc,hx⟩,Finset.mem_singleton_self _⟩)
    calc
      pairs.card ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_union_le _ _
      _ = 2 * S.card := by simp [two_mul]
  · let N (x : (EuclideanSpace ℝ (Fin 2))) := S.filter (fun y => dist x y = r)
    have small (x : (EuclideanSpace ℝ (Fin 2))) (hx : x ∈ S) : (N x).card ≤ 2 := by
      by_contra! h
      obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp h
      have info (y : (EuclideanSpace ℝ (Fin 2))) (hy : y ∈ N x) : dist y c = D ∧ dist y x = r := by
        obtain ⟨hs,he⟩ := Finset.mem_filter.mp hy
        obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hs
        exact ⟨(dist_comm _ _).trans (star y ha hne),(dist_comm _ _).trans he⟩
      obtain ⟨uc,ux⟩ := info u hu
      obtain ⟨vc,vx⟩ := info v hv
      obtain ⟨wc,wx⟩ := info w hw
      have e := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        (V := (EuclideanSpace ℝ (Fin 2))) finrank_euclideanSpace_fin (Finset.mem_erase.mp hx).1.symm huv
        uc vc wc ux vx wx
      exact e.elim huw.symm hvw.symm
    let row (x : (EuclideanSpace ℝ (Fin 2))) := ({x} : Finset (EuclideanSpace ℝ (Fin 2))) ×ˢ N x
    have sub : pairs ⊆ S.biUnion row := by
      rintro ⟨x,y⟩ h
      obtain ⟨hxy,he⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
      change dist x y = r at he
      change x ∈ A at hx
      change y ∈ A at hy
      change x ≠ y at hne
      have hxc : x ≠ c := by
        rintro rfl
        exact hr (he.symm.trans (star y hy hne.symm))
      have hyc : y ≠ c := by
        rintro rfl
        exact hr (he.symm.trans ((dist_comm _ _).trans (star _ hx hne)))
      exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_erase.mpr ⟨hxc,hx⟩,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hyc,hy⟩,he⟩⟩⟩
    calc
      pairs.card ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum (fun x hx => by simpa [row] using small x hx)
      _ = 2 * S.card := by simp [mul_comm]

/-- The gap case of the first Erdős question. The set in the conclusion
unfolds to precisely the registered rare-distance set. -/
theorem two_rare_distances {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (hn : 4 ≤ A.card) (hd : 0 < D)
    (gap : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D / 2 ∨ dist a b = D)
    (diam : ∃ a ∈ A, ∃ b ∈ A, dist a b = D) :
    let mult := fun r : ℝ => (A.offDiag.filter (fun p => dist p.1 p.2 = r)).card / 2
    2 ≤ ((A.offDiag.image (fun p => dist p.1 p.2)).filter
      (fun r => 1 ≤ mult r ∧ mult r ≤ A.card)).card := by
  classical
  dsimp only
  obtain ⟨c,hc,star,rest⟩ := center_and_cluster hn hd gap diam
  have nrest : 1 < (A.erase c).card := by rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp nrest
  obtain ⟨hxc,hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyc,hy⟩ := Finset.mem_erase.mp hy
  let values := (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun r =>
    let k := (A.offDiag.filter (fun p => dist p.1 p.2 = r)).card / 2
    1 ≤ k ∧ k ≤ A.card)
  have rare (u : (EuclideanSpace ℝ (Fin 2))) (hu : u ∈ A) (v : (EuclideanSpace ℝ (Fin 2))) (hv : v ∈ A) (hne : u ≠ v) :
      dist u v ∈ values := by
    have uv : (u,v) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hu,hv,hne⟩
    have vu : (v,u) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hv,hu,hne.symm⟩
    have cnt : 1 < (A.offDiag.filter (fun p => dist p.1 p.2 = dist u v)).card :=
      Finset.one_lt_card.mpr ⟨(u,v), Finset.mem_filter.mpr ⟨uv,rfl⟩, (v,u),
        Finset.mem_filter.mpr ⟨vu,dist_comm _ _⟩, fun e => hne (congrArg Prod.fst e)⟩
    have bound := all_ordered_counts hn hd gap diam (dist u v)
    have upper : (A.offDiag.filter (fun p => dist p.1 p.2 = dist u v)).card / 2 ≤ A.card - 1 := by omega
    have lower {j : ℕ} (hj : 1 < j) : 1 ≤ j / 2 := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(u,v),uv,rfl⟩, ?_⟩
    exact ⟨lower cnt, upper.trans (Nat.sub_le _ _)⟩
  have short := rest x hx hxc y hy hyc
  have long := star x hx hxc
  exact Finset.one_lt_card.mpr ⟨dist x y, rare x hx y hy hxy, dist c x,
    rare c hc x hx hxc.symm, by linarith⟩

/-- A realized distance contributes at least one unordered pair. -/
lemma positive_mult {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ} (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) :
    1 ≤ pairMultiplicity A d := by
  classical
  obtain ⟨⟨p,q⟩,hp,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hp
  have inv : (q,p) ∈ A.offDiag := Finset.mem_offDiag.mpr ⟨hb,ha,hne.symm⟩
  have h : 1 < (A.offDiag.filter (fun (t : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) => dist t.1 t.2 = dist p q)).card :=
    Finset.one_lt_card.mpr ⟨(p,q), Finset.mem_filter.mpr ⟨hp,rfl⟩, (q,p),
      Finset.mem_filter.mpr ⟨inv, dist_comm _ _⟩, fun h => hne (congrArg Prod.fst h)⟩
  change 1 ≤ (A.offDiag.filter (fun t => dist t.1 t.2 = dist p q)).card / 2
  omega

/-- Pair counting in the classified case gives at least half as many rare lengths as points. -/
lemma half_card {A : Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ} (hn : 4 ≤ A.card) (hd : 0 < D)
    (gap : ∀ a ∈ A, ∀ b ∈ A, dist a b ≤ D/2 ∨ dist a b = D)
    (diam : ∃ a ∈ A, ∃ b ∈ A, dist a b = D) : A.card ≤ 2 * (rareDistances A).card := by
  classical
  let l := fun t : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) => dist t.1 t.2
  have incl (p : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) (hp : p ∈ A.offDiag) : l p ∈ rareDistances A := by
    have mem : l p ∈ A.offDiag.image l := Finset.mem_image_of_mem l hp
    have h := all_ordered_counts hn hd gap diam (l p)
    have bound : pairMultiplicity A (l p) ≤ A.card := by unfold pairMultiplicity; omega
    exact Finset.mem_filter.mpr ⟨mem,positive_mult mem,bound⟩
  have cnt : A.offDiag.card ≤ (rareDistances A).card * (2*(A.card-1)) := by
    calc
      _ = ∑ r ∈ rareDistances A, (A.offDiag.filter (fun t => l t = r)).card :=
        Finset.card_eq_sum_card_fiberwise (f := l) incl
      _ ≤ ∑ _r ∈ rareDistances A, 2 * (A.card-1) :=
        Finset.sum_le_sum (fun r _ => all_ordered_counts hn hd gap diam r)
      _ = _ := by simp
  rw [Finset.offDiag_card, ← Nat.mul_sub_one, ← Nat.mul_assoc, Nat.mul_comm _ 2] at cnt
  exact Nat.le_of_mul_le_mul_right cnt (by omega)

/-- Choose diameter endpoints and retain the upper bound for every pair. -/
lemma diameter_witness {A : Finset (EuclideanSpace ℝ (Fin 2))} (hn : 2 ≤ A.card) :
    ∃ D : ℝ, 0 < D ∧ (∃ a ∈ A, ∃ b ∈ A, dist a b = D) ∧
      ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D := by
  classical
  let L := A.offDiag.image (fun p => dist p.1 p.2)
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hn
  have hmem : dist a b ∈ L := Finset.mem_image.mpr
    ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩,rfl⟩
  let D := L.max' ⟨_,hmem⟩
  have hD : D ∈ L := L.max'_mem _
  have ltD : 0 < D := (dist_pos.mpr hab).trans_le (L.le_max' _ hmem)
  obtain ⟨⟨u,v⟩,huv,heq⟩ := Finset.mem_image.mp hD
  obtain ⟨hu,hv,_⟩ := Finset.mem_offDiag.mp huv
  refine ⟨D,ltD,⟨u,hu,v,hv,heq⟩,?_⟩
  intro p hp q hq
  by_cases e : p = q
  · simpa [e] using ltD.le
  · exact L.le_max' _ (Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,e⟩,rfl⟩)

/-- The finite residual concerns a frequently occurring upper-half length. -/
def H1 : Prop := ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (D r : ℝ), 5 ≤ A.card →
  (∃ a ∈ A, ∃ b ∈ A, dist a b = D) → (∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) →
  D/2 < r → A.card < pairMultiplicity A r → 2 ≤ (rareDistances A).card

/-- The uniform residual with a frequently occurring upper-half length. -/
def H2 : Prop := ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (D r : ℝ),
  A.card = n → (∃ a ∈ A, ∃ b ∈ A, dist a b = D) →
  (∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) →
  D/2 < r → A.card < pairMultiplicity A r → M ≤ (rareDistances A).card

/-- Two pinned pencils of at most M shared radii, with a genuine intermediate long length. -/
def H3 : Prop := ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (a b : (EuclideanSpace ℝ (Fin 2))) (D : ℝ)
  (T : Finset ℝ), A.card = n → a ∈ A → b ∈ A → dist a b = D →
  (∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D) →
  (∃ p ∈ A, ∃ q ∈ A, D/2 < dist p q ∧ dist p q < D) →
  T.card ≤ M → (∀ x ∈ A, dist a x ∈ T ∨ dist b x ∈ T) → M ≤ (rareDistances A).card

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R3.H2 := by
  classical
  intro hf hu hc
  constructor
  · intro A hn
    obtain ⟨D,hd,diam,bound⟩ := diameter_witness (by omega : 2 ≤ A.card)
    by_cases gap : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D/2 ∨ dist p q = D
    · exact two_rare_distances (by omega) hd gap diam
    by_cases f : ∃ r : ℝ, D/2 < r ∧ A.card < pairMultiplicity A r
    · obtain ⟨r,hr,hf'⟩ := f
      exact hf A D r hn diam bound hr hf'
    obtain ⟨a,ha,b,hb,hab⟩ := diam
    push Not at gap
    obtain ⟨p,hp,q,hq,long,neq⟩ := gap
    have rare (u : (EuclideanSpace ℝ (Fin 2))) (hu' : u ∈ A) (v : (EuclideanSpace ℝ (Fin 2))) (hv : v ∈ A) (h : D/2 < dist u v) :
        dist u v ∈ rareDistances A := by
      have hne : u ≠ v := by rintro rfl; simp at h; linarith
      have mem : dist u v ∈ A.offDiag.image (fun p => dist p.1 p.2) := Finset.mem_image.mpr
        ⟨(u,v), Finset.mem_offDiag.mpr ⟨hu',hv,hne⟩,rfl⟩
      exact Finset.mem_filter.mpr ⟨mem,positive_mult mem,le_of_not_gt (fun z => f ⟨_,h,z⟩)⟩
    exact Finset.one_lt_card.mpr ⟨dist p q,rare p hp q hq long,dist a b,rare a ha b hb (by linarith),
      by simpa [hab] using neq⟩
  · intro M
    filter_upwards [hu M, hc M, Filter.eventually_ge_atTop (max 4 (2*M))] with n uf cover large
    intro A hn
    have n4 : 4 ≤ A.card := by omega
    obtain ⟨D,hd,diam,bound⟩ := diameter_witness (by omega : 2 ≤ A.card)
    by_cases gap : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D/2 ∨ dist p q = D
    · have h := half_card n4 hd gap diam
      omega
    by_cases f : ∃ r : ℝ, D/2 < r ∧ A.card < pairMultiplicity A r
    · obtain ⟨r,hr,hf'⟩ := f
      exact uf A D r hn diam bound hr hf'
    by_contra! hsmall
    obtain ⟨a,ha,b,hb,hab⟩ := diam
    push Not at gap
    obtain ⟨p,hp,q,hq,hl,hneq⟩ := gap
    let T := insert (D/2) (rareDistances A)
    have size : T.card ≤ M := (Finset.card_insert_le _ _).trans (by omega)
    have hit (u : (EuclideanSpace ℝ (Fin 2))) (hum : u ∈ A) (v : (EuclideanSpace ℝ (Fin 2))) (hvm : v ∈ A) (h : D/2 ≤ dist u v) :
        dist u v ∈ T := by
      rcases eq_or_lt_of_le h with e|e
      · exact Finset.mem_insert.mpr (Or.inl e.symm)
      · have ne : u ≠ v := by rintro rfl; simp at e; linarith
        have mem : dist u v ∈ A.offDiag.image (fun p => dist p.1 p.2) := Finset.mem_image.mpr
          ⟨(u,v), Finset.mem_offDiag.mpr ⟨hum,hvm,ne⟩,rfl⟩
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨mem,positive_mult mem,le_of_not_gt (fun z => f ⟨_,e,z⟩)⟩))
    apply (not_le_of_gt hsmall) (cover A a b D T hn ha hb hab bound
      ⟨p,hp,q,hq,hl,(bound p hp q hq).lt_of_ne hneq⟩ size ?_)
    intro x hx
    by_cases h : D/2 ≤ dist a x
    · exact Or.inl (hit a ha x hx h)
    · apply Or.inr (hit b hb x hx ?_)
      have ht := dist_triangle a x b
      rw [dist_comm x b,hab] at ht
      linarith

end OMA.R_erdos_132_R3_H2_R1
