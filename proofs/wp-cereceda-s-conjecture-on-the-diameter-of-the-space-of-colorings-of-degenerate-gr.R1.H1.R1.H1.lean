import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1

-- Step wp-cereceda-s-conjecture-on-the-diameter-of-the-space-of-colorings-of-degenerate-gr.R1.H1.R1.H1
-- Credit: @rongou
-- Proves quadratic 4-coloring reconfiguration diameter (<= 10 * n^2) for bipartite 2-degenerate
-- graphs on Fin n via an n-stage mex canonical sweep:
--   1. Zero-monotonicity on the bipartition (A = side(v_{t-1}), B = opposite).
--   2. Part 1: backward classification on i = t-2 down to 0 and 4 independent-set passes
--      aligning color 0 with c2 on V_t and leaving no color 3 on (U cap A) \ {v_{t-1}}.
--   3. Part 2: on U = {x < t | c2 x != 0}, every vertex has a later 0-neighbor so at most 1
--      later neighbor in U cup V_{>=t}; each tree component recolors to c2 in <= 3 * |T| steps.

namespace OMA.P_wp_cereceda_bipartite_2deg

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

private lemma exists_peeling_order2 (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : IsDegenerate G 2) :
    ∃ v : Fin n ≃ Fin n,
      ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj (v i) (v j))).card ≤ 2 := by
  have haux : ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∃ f : Fin m → Fin n, (∀ i, f i ∈ S) ∧ Function.Injective f ∧
        ∀ i : Fin m, (Finset.univ.filter (fun j : Fin m => i < j ∧ G.Adj (f i) (f j))).card ≤ 2 := by
    intro m
    induction m with
    | zero =>
      intro S _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro S hScard
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hdeg S hSne with ⟨w, hwS, hw_deg⟩
      have hS'_card : (S.erase w).card = k := by
        rw [Finset.card_erase_of_mem hwS, hScard]
        simp
      rcases ih (S.erase w) hS'_card with ⟨f', hf'_mem, hf'_inj, hf'_deg⟩
      let f : Fin (k + 1) → Fin n := Fin.cons w f'
      have hf_mem : ∀ i, f i ∈ S :=
        Fin.cases hwS (fun p => Finset.mem_of_mem_erase (hf'_mem p))
      have hf_inj : Function.Injective f := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ q =>
            simp [f] at hab
            exact absurd hab.symm (Finset.mem_erase.mp (hf'_mem q)).1
        | succ p =>
          cases b using Fin.cases with
          | zero =>
            simp [f] at hab
            exact absurd hab (Finset.mem_erase.mp (hf'_mem p)).1
          | succ q =>
            simp [f] at hab
            exact congrArg Fin.succ (hf'_inj hab)
      refine ⟨f, hf_mem, hf_inj, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        let T := Finset.univ.filter (fun j : Fin (k + 1) => (0 : Fin (k + 1)) < j ∧ G.Adj (f 0) (f j))
        have hsub : ((T.image f : Finset (Fin n)) : Set (Fin n)) ⊆ (S : Set (Fin n)) ∩ G.neighborSet w := by
          intro x hx
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, hj, rfl⟩
          have hj' := (Finset.mem_filter.mp hj).2
          exact ⟨hf_mem j, by simpa [f] using hj'.2⟩
        have hcard_eq : T.card = ((T.image f : Finset (Fin n)) : Set (Fin n)).ncard := by
          rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hf_inj]
        rw [hcard_eq]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hw_deg
      | succ i' =>
        let T := Finset.univ.filter (fun j : Fin (k + 1) => i'.succ < j ∧ G.Adj (f i'.succ) (f j))
        let T' := Finset.univ.filter (fun j : Fin k => i' < j ∧ G.Adj (f' i') (f' j))
        have hsub : T ⊆ T'.image Fin.succ := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          cases j using Fin.cases with
          | zero => exact absurd hj'.1 (by simp)
          | succ j' =>
            refine Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
            · exact Fin.succ_lt_succ_iff.mp hj'.1
            · simpa [f] using hj'.2
        calc T.card ≤ (T'.image Fin.succ).card := Finset.card_le_card hsub
          _ ≤ T'.card := Finset.card_image_le
          _ ≤ 2 := hf'_deg i'
  rcases haux n Finset.univ (Finset.card_fin n) with ⟨f, _, hf_inj, hf_deg⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, hf_deg⟩

private lemma recolor_step_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    (c c' : G.Coloring (Fin 4)) (x : Fin n)
    (hne : c x ≠ c' x) (hother : ∀ y ≠ x, c y = c' y) :
    (recoloringGraph G 4).Adj c c' := by
  refine ⟨fun h => hne (congrArg (fun f => f x) h), Or.inl ⟨x, hne, hother⟩⟩

private lemma recolor_indep {n : ℕ} {G : SimpleGraph (Fin n)}
    (c c' : G.Coloring (Fin 4)) (S : Finset (Fin n))
    (hagree : ∀ x, x ∉ S → c' x = c x)
    (hindep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    ∃ p : (recoloringGraph G 4).Walk c c', p.length ≤ S.card := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty =>
    have heq : c = c' := RelHom.ext fun x => (hagree x (by simp)).symm
    subst heq
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | @insert x s hxs ih =>
    let fmid : Fin n → Fin 4 := fun y => if y = x then c' x else c y
    have hmid_valid : ∀ {u v : Fin n}, G.Adj u v → fmid u ≠ fmid v := by
      intro u v huv
      dsimp only [fmid]
      by_cases hux : u = x
      · subst hux
        have hvx : v ≠ u := huv.ne.symm
        have hvs : v ∉ s := fun h =>
          hindep u (Finset.mem_insert_self u s) v (Finset.mem_insert_of_mem h) huv
        rw [if_pos rfl, if_neg hvx, ← hagree v (by simp [hvx, hvs])]
        exact c'.valid huv
      · by_cases hvx : v = x
        · subst hvx
          have hus : u ∉ s := fun h =>
            hindep u (Finset.mem_insert_of_mem h) v (Finset.mem_insert_self v s) huv
          rw [if_neg hux, if_pos rfl, ← hagree u (by simp [hux, hus])]
          exact c'.valid huv
        · rw [if_neg hux, if_neg hvx]
          exact c.valid huv
    let cmid : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk fmid (fun huv => hmid_valid huv)
    have hagree_s : ∀ y, y ∉ s → c' y = cmid y := by
      intro y hys
      show c' y = fmid y
      dsimp only [fmid]
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [if_neg hyx]
        exact hagree y (by simp [hyx, hys])
    have hindep_s : ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v := fun u hu v hv =>
      hindep u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    rcases ih cmid hagree_s hindep_s with ⟨p, hp⟩
    by_cases hcx : c x = c' x
    · have hcmid : c = cmid := by
        apply RelHom.ext
        intro y
        show c y = fmid y
        dsimp only [fmid]
        by_cases hyx : y = x
        · subst hyx; simpa using hcx
        · simp [hyx]
      rw [hcmid]
      refine ⟨p, hp.trans (by rw [Finset.card_insert_of_notMem hxs]; omega)⟩
    · have hadj : (recoloringGraph G 4).Adj c cmid :=
        recolor_step_adj c cmid x (by show c x ≠ fmid x; simpa [fmid] using hcx)
          (fun y hy => by show c y = fmid y; simp [fmid, hy])
      refine ⟨SimpleGraph.Walk.cons hadj p, ?_⟩
      rw [SimpleGraph.Walk.length_cons, Finset.card_insert_of_notMem hxs]
      omega

private lemma walk_transfer_equiv {n : ℕ} {G : SimpleGraph (Fin n)} (e : Fin n ≃ Fin n)
    {a b : (G.comap e).Coloring (Fin 4)}
    (p : (recoloringGraph (G.comap e) 4).Walk a b) :
    ∃ q : (recoloringGraph G 4).Walk
      (SimpleGraph.Coloring.mk (fun x => a (e.symm x))
        (fun h => a.valid (by simpa using h)))
      (SimpleGraph.Coloring.mk (fun x => b (e.symm x))
        (fun h => b.valid (by simpa using h))),
      q.length = p.length := by
  let lift : (G.comap e).Coloring (Fin 4) → G.Coloring (Fin 4) := fun c =>
    SimpleGraph.Coloring.mk (fun x => c (e.symm x)) (fun h => c.valid (by simpa using h))
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | @cons u v w huv pw ih =>
    rcases ih with ⟨q, hq⟩
    have hadj : (recoloringGraph G 4).Adj (lift u) (lift v) := by
      rcases huv.2 with ⟨x, hxne, hxoth⟩ | ⟨x, hxne, hxoth⟩
      · exact recolor_step_adj (lift u) (lift v) (e x)
          (by show u (e.symm (e x)) ≠ v (e.symm (e x)); simpa using hxne)
          (fun y hy => by
            have hy' : e.symm y ≠ x := fun h => hy (by rw [← h, e.apply_symm_apply])
            exact hxoth (e.symm y) hy')
      · exact (recolor_step_adj (lift v) (lift u) (e x)
          (by show v (e.symm (e x)) ≠ u (e.symm (e x)); simpa using hxne)
          (fun y hy => by
            have hy' : e.symm y ≠ x := fun h => hy (by rw [← h, e.apply_symm_apply])
            exact hxoth (e.symm y) hy')).symm
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

-- Minimum excluded value in Fin 4
private def mex4 (P : Fin 4 → Prop) [DecidablePred P] : Fin 4 :=
  if ¬ P 0 then 0
  else if ¬ P 1 then 1
  else if ¬ P 2 then 2
  else 3

private lemma mex4_not_of_lt3 {P : Fin 4 → Prop} [DecidablePred P]
    (h : (Finset.univ.filter P).card ≤ 2) :
    ¬ P (mex4 P) ∧ mex4 P ≠ 3 := by
  dsimp only [mex4]
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · exfalso
        have hsub : ({(0 : Fin 4), 1, 2} : Finset (Fin 4)) ⊆ Finset.univ.filter P := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [h0, h1, h2]
        have h3 : ({(0 : Fin 4), 1, 2} : Finset (Fin 4)).card = 3 := by decide
        have := Finset.card_le_card hsub
        omega
      · simp [h0, h1, h2]
    · simp [h0, h1]
  · simp [h0]

private lemma mex4_eq_zero_iff {P : Fin 4 → Prop} [DecidablePred P] :
    mex4 P = 0 ↔ ¬ P 0 := by
  dsimp only [mex4]
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2 <;> simp [h0, h1, h2]
    · simp [h0, h1]
  · simp [h0]

private lemma mex4_eq_one_imp {P : Fin 4 → Prop} [DecidablePred P] (h : mex4 P = 1) :
    P 0 ∧ ¬ P 1 := by
  dsimp only [mex4] at h
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2 <;> simp [h0, h1, h2] at h
    · exact ⟨h0, h1⟩
  · simp [h0] at h

private lemma mex4_eq_two_imp {P : Fin 4 → Prop} [DecidablePred P] (h : mex4 P = 2) :
    P 0 ∧ P 1 ∧ ¬ P 2 := by
  dsimp only [mex4] at h
  by_cases h0 : P 0
  · by_cases h1 : P 1
    · by_cases h2 : P 2
      · simp [h0, h1, h2] at h
      · exact ⟨h0, h1, h2⟩
    · simp [h0, h1] at h
  · simp [h0] at h

private lemma mex4_congr {P Q : Fin 4 → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ c, P c ↔ Q c) : mex4 P = mex4 Q := by
  dsimp only [mex4]
  simp [h]

open Classical in
private noncomputable def phiFun {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n → Fin 4) (t : ℕ) (i : Fin n) : Fin 4 :=
  if i.val < t then
    mex4 (fun c => ∃ j : {j : Fin n // i < j}, G.Adj i j.1 ∧ phiFun G a t j.1 = c)
  else a i
termination_by n - i.val
decreasing_by
  all_goals
    have := ‹{j : Fin n // i < j}›.1.isLt
    have : i.val < ‹{j : Fin n // i < j}›.1.val := ‹{j : Fin n // i < j}›.2
    omega

private lemma phiFun_ge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n → Fin 4) (t : ℕ) {i : Fin n} (hi : t ≤ i.val) :
    phiFun G a t i = a i := by
  rw [phiFun, if_neg (by omega)]

private lemma phiFun_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n → Fin 4) (t : ℕ) {i : Fin n} (hi : i.val < t) :
    phiFun G a t i = mex4 (fun c => ∃ j : Fin n, i < j ∧ G.Adj i j ∧ phiFun G a t j = c) := by
  rw [phiFun, if_pos hi]
  apply mex4_congr
  intro c
  constructor
  · rintro ⟨⟨j, hij⟩, hadj, hj⟩; exact ⟨j, hij, hadj, hj⟩
  · rintro ⟨j, hij, hadj, hj⟩; exact ⟨⟨j, hij⟩, hadj, hj⟩

private lemma phiFun_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n → Fin 4) : phiFun G a 0 = a := by
  funext i
  exact phiFun_ge G a 0 (Nat.zero_le _)

private lemma phiFun_full_indep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a b : Fin n → Fin 4) (i : Fin n) :
    phiFun G a n i = phiFun G b n i := by
  rw [phiFun_lt G a n i.isLt, phiFun_lt G b n i.isLt]
  apply mex4_congr
  intro c
  constructor
  · rintro ⟨j, hij, hadj, hj⟩
    exact ⟨j, hij, hadj, by rw [← phiFun_full_indep G a b j]; exact hj⟩
  · rintro ⟨j, hij, hadj, hj⟩
    exact ⟨j, hij, hadj, by rw [phiFun_full_indep G a b j]; exact hj⟩
termination_by n - i.val
decreasing_by
  all_goals
    have := j.isLt
    have : i.val < j.val := hij
    omega

private lemma card_later_colors_le2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (f : Fin n → Fin 4) (i : Fin n) :
    (Finset.univ.filter (fun c : Fin 4 => ∃ j : Fin n, i < j ∧ G.Adj i j ∧ f j = c)).card ≤ 2 := by
  let L := Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)
  have hsub : Finset.univ.filter (fun c : Fin 4 => ∃ j : Fin n, i < j ∧ G.Adj i j ∧ f j = c) ⊆ L.image f := by
    intro c hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨j, hij, hadj, hfj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hadj⟩, hfj⟩
  calc _ ≤ (L.image f).card := Finset.card_le_card hsub
    _ ≤ L.card := Finset.card_image_le
    _ ≤ 2 := hdeg i

private lemma phiFun_lt_props {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (a : Fin n → Fin 4) (t : ℕ) {i : Fin n} (hi : i.val < t) :
    (∀ j : Fin n, i < j → G.Adj i j → phiFun G a t j ≠ phiFun G a t i) ∧
    phiFun G a t i ≠ 3 := by
  have hcard := card_later_colors_le2 G hdeg (phiFun G a t) i
  have hm := mex4_not_of_lt3 hcard
  rw [phiFun_lt G a t hi]
  refine ⟨fun j hij hadj hEq => hm.1 ⟨j, hij, hadj, hEq⟩, hm.2⟩

private lemma phiFun_proper {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (a : G.Coloring (Fin 4)) (t : ℕ) :
    ∀ {u v : Fin n}, G.Adj u v → phiFun G a t u ≠ phiFun G a t v := by
  intro u v huv
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · by_cases hu : u.val < t
    · exact ((phiFun_lt_props G hdeg a t hu).1 v hlt huv).symm
    · have hv : t ≤ v.val := by
        have : u.val < v.val := hlt
        omega
      rw [phiFun_ge G a t (by omega), phiFun_ge G a t hv]
      exact a.valid huv
  · exact (G.ne_of_adj huv rfl).elim
  · by_cases hv : v.val < t
    · exact (phiFun_lt_props G hdeg a t hv).1 u hgt huv.symm
    · have hu : t ≤ u.val := by
        have : v.val < u.val := hgt
        omega
      rw [phiFun_ge G a t hu, phiFun_ge G a t (by omega)]
      exact a.valid huv

private noncomputable def phiCol {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (a : G.Coloring (Fin 4)) (t : ℕ) : G.Coloring (Fin 4) :=
  SimpleGraph.Coloring.mk (phiFun G a t) (fun huv => phiFun_proper G hdeg a t huv)

-- Unique later neighbor helper when a vertex has at most 2 later neighbors
private lemma later_neighbor_unique_of_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    {i j₁ j₂ j₃ : Fin n} (h₁ : i < j₁ ∧ G.Adj i j₁) (h₂ : i < j₂ ∧ G.Adj i j₂)
    (h₃ : i < j₃ ∧ G.Adj i j₃) (hne₁₂ : j₁ ≠ j₂) :
    j₃ = j₁ ∨ j₃ = j₂ := by
  by_contra h
  push Not at h
  have hsub : ({j₁, j₂, j₃} : Finset (Fin n)) ⊆ Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₃⟩
  have hcard3 : ({j₁, j₂, j₃} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h.2.symm]
    · simp [hne₁₂, h.1.symm]
  have := (Finset.card_le_card hsub).trans (hdeg i)
  omega

-- Zero-Monotonicity Theorem on the bipartition (A = side(v_t), B = opposite)
private lemma zero_monotonicity_aux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) (i : Fin n) (hit : i.val ≤ t) :
    (side i = side ⟨t, ht⟩ → phiFun G a t i = 0 → phiFun G a (t + 1) i = 0) ∧
    (side i ≠ side ⟨t, ht⟩ → phiFun G a (t + 1) i = 0 → phiFun G a t i = 0) := by
  by_cases heq : i.val = t
  · have hi_eq : i = ⟨t, ht⟩ := Fin.ext heq
    subst hi_eq
    refine ⟨fun _ h0 => ?_, fun hne => (hne rfl).elim⟩
    rw [phiFun_ge G a t le_rfl] at h0
    rw [phiFun_lt G a (t + 1) (Nat.lt_succ_self t), mex4_eq_zero_iff]
    rintro ⟨j, htj, hadj, hj0⟩
    have hjt : t + 1 ≤ j.val := by
      have : t < j.val := htj
      omega
    rw [phiFun_ge G a (t + 1) hjt] at hj0
    exact a.valid hadj (h0.trans hj0.symm)
  · have hilt : i.val < t := by omega
    constructor
    · intro hside h1
      rw [phiFun_lt G a t hilt, mex4_eq_zero_iff] at h1
      rw [phiFun_lt G a (t + 1) (by omega), mex4_eq_zero_iff]
      rintro ⟨j, hij, hadj, hj2⟩
      have hjside : side j ≠ side ⟨t, ht⟩ := by
        have := hbip hadj
        rw [hside] at this
        exact this.symm
      by_cases hjt : j.val ≤ t
      · have hj1 := (zero_monotonicity_aux G side hbip a t ht j hjt).2 hjside hj2
        exact h1 ⟨j, hij, hadj, hj1⟩
      · have hj_eq1 : phiFun G a t j = a j := phiFun_ge G a t (by omega)
        have hj_eq2 : phiFun G a (t + 1) j = a j := phiFun_ge G a (t + 1) (by omega)
        exact h1 ⟨j, hij, hadj, by rw [hj_eq1, ← hj_eq2]; exact hj2⟩
    · intro hside h2
      rw [phiFun_lt G a (t + 1) (by omega), mex4_eq_zero_iff] at h2
      rw [phiFun_lt G a t hilt, mex4_eq_zero_iff]
      rintro ⟨j, hij, hadj, hj1⟩
      have hjside : side j = side ⟨t, ht⟩ := by
        have := hbip hadj
        cases hsi : side i <;> cases hsj : side j <;> cases hsA : side ⟨t, ht⟩ <;> simp_all
      by_cases hjt : j.val ≤ t
      · have hj2 := (zero_monotonicity_aux G side hbip a t ht j hjt).1 hjside hj1
        exact h2 ⟨j, hij, hadj, hj2⟩
      · have hj_eq1 : phiFun G a t j = a j := phiFun_ge G a t (by omega)
        have hj_eq2 : phiFun G a (t + 1) j = a j := phiFun_ge G a (t + 1) (by omega)
        exact h2 ⟨j, hij, hadj, by rw [hj_eq2, ← hj_eq1]; exact hj1⟩
termination_by n - i.val
decreasing_by
  all_goals
    have := j.isLt
    have : i.val < j.val := hij
    omega

private lemma zero_monotonicity {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    let sA := side ⟨t, ht⟩
    let c1 := phiFun G a t
    let c2 := phiFun G a (t + 1)
    ∀ i : Fin n, i.val ≤ t →
      (side i = sA → c1 i = 0 → c2 i = 0) ∧
      (side i ≠ sA → c2 i = 0 → c1 i = 0) :=
  fun i hit => zero_monotonicity_aux G side hbip a t ht i hit

-- Part 1 backward classification tags
private inductive Tag
  | keep
  | b23
  | a23
  | a13
  | a12
  | b0 (col : Fin 4)
  deriving DecidableEq

private def apply1a (c1 : Fin n → Fin 4) (tg : Fin n → Tag) (i : Fin n) : Fin 4 :=
  match tg i with
  | .b23 => 3
  | _ => c1 i

private def apply1b (c1 : Fin n → Fin 4) (tg : Fin n → Tag) (i : Fin n) : Fin 4 :=
  match tg i with
  | .b23 => 3
  | .a23 => 3
  | .a13 => 3
  | .a12 => 2
  | _ => c1 i

private def apply1c (c1 : Fin n → Fin 4) (tg : Fin n → Tag) (i : Fin n) : Fin 4 :=
  match tg i with
  | .b0 col => col
  | _ => apply1b c1 tg i

private def apply1d (c1 c2 : Fin n → Fin 4) (tg : Fin n → Tag) (side : Fin n → Bool)
    (sA : Bool) (t : ℕ) (i : Fin n) : Fin 4 :=
  if i.val ≤ t ∧ side i = sA ∧ c2 i = 0 then 0 else apply1c c1 tg i

open Classical in
private noncomputable def classifyTag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) (i : Fin n) : Tag :=
  if i.val < t then
    if side i ≠ sA then
      if c1 i = 2 then
        if ∃ w : {w : Fin n // i < w}, G.Adj i w.1 ∧ classifyTag G side c1 c2 sA t w.1 = .a12 then
          .b23
        else .keep
      else if c1 i = 0 ∧ c2 i ≠ 0 then
        let has1b (col : Fin 4) : Prop :=
          ∃ w : {w : Fin n // i < w}, G.Adj i w.1 ∧
            (match classifyTag G side c1 c2 sA t w.1 with
             | .b23 => 3 | .a23 => 3 | .a13 => 3 | .a12 => 2 | _ => c1 w.1) = col
        if ¬ has1b 3 then .b0 3
        else if ¬ has1b 2 then .b0 2
        else .b0 1
      else .keep
    else
      if c1 i = 2 then
        if ∃ w : {w : Fin n // i < w}, G.Adj i w.1 ∧ classifyTag G side c1 c2 sA t w.1 = .b0 2 then
          .a23
        else .keep
      else if c1 i = 1 then
        if ∃ w : {w : Fin n // i < w}, G.Adj i w.1 ∧ classifyTag G side c1 c2 sA t w.1 = .b0 1 then
          if (∃ w : {w : Fin n // i < w}, G.Adj i w.1 ∧
              (match classifyTag G side c1 c2 sA t w.1 with | .b23 => 3 | _ => c1 w.1) = 2) ∨
             (∃ w : {w : Fin n // i < w}, G.Adj i w.1 ∧ classifyTag G side c1 c2 sA t w.1 = .b0 2) then
            .a13
          else .a12
        else .keep
      else .keep
  else .keep
termination_by n - i.val
decreasing_by
  all_goals
    have := ‹{w : Fin n // i < w}›.1.isLt
    have : i.val < ‹{w : Fin n // i < w}›.1.val := ‹{w : Fin n // i < w}›.2
    omega

open Classical in
private lemma classifyTag_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) (i : Fin n) :
    classifyTag G side c1 c2 sA t i =
      if i.val < t then
        if side i ≠ sA then
          if c1 i = 2 then
            if ∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .a12 then
              .b23
            else .keep
          else if c1 i = 0 ∧ c2 i ≠ 0 then
            let has1b (col : Fin 4) : Prop :=
              ∃ w : Fin n, i < w ∧ G.Adj i w ∧
                (match classifyTag G side c1 c2 sA t w with
                 | .b23 => 3 | .a23 => 3 | .a13 => 3 | .a12 => 2 | _ => c1 w) = col
            if ¬ has1b 3 then .b0 3
            else if ¬ has1b 2 then .b0 2
            else .b0 1
          else .keep
        else
          if c1 i = 2 then
            if ∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .b0 2 then
              .a23
            else .keep
          else if c1 i = 1 then
            if ∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .b0 1 then
              if (∃ w : Fin n, i < w ∧ G.Adj i w ∧
                  (match classifyTag G side c1 c2 sA t w with | .b23 => 3 | _ => c1 w) = 2) ∨
                 (∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .b0 2) then
                .a13
              else .a12
            else .keep
          else .keep
      else .keep := by
  conv_lhs => rw [classifyTag]
  simp only [Subtype.exists, exists_prop]

-- Basic characterization lemmas for classifyTag
private lemma tag_ge_t {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) {i : Fin n} (hi : t ≤ i.val) :
    classifyTag G side c1 c2 sA t i = .keep := by
  rw [classifyTag_eq, if_neg (by omega)]

private lemma tag_b23_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) (i : Fin n) :
    classifyTag G side c1 c2 sA t i = .b23 ↔
      i.val < t ∧ side i ≠ sA ∧ c1 i = 2 ∧
      ∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .a12 := by
  rw [classifyTag_eq]
  dsimp only
  split_ifs <;> simp_all

private lemma tag_a23_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) (i : Fin n) :
    classifyTag G side c1 c2 sA t i = .a23 ↔
      i.val < t ∧ side i = sA ∧ c1 i = 2 ∧
      ∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .b0 2 := by
  rw [classifyTag_eq]
  dsimp only
  split_ifs <;> simp_all

private lemma tag_a13_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) (i : Fin n) :
    classifyTag G side c1 c2 sA t i = .a13 ↔
      i.val < t ∧ side i = sA ∧ c1 i = 1 ∧
      (∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .b0 1) ∧
      ((∃ w : Fin n, i < w ∧ G.Adj i w ∧ apply1a c1 (classifyTag G side c1 c2 sA t) w = 2) ∨
       (∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .b0 2)) := by
  rw [classifyTag_eq]
  dsimp only
  unfold apply1a
  split_ifs <;> simp_all

private lemma tag_a12_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) (i : Fin n) :
    classifyTag G side c1 c2 sA t i = .a12 ↔
      i.val < t ∧ side i = sA ∧ c1 i = 1 ∧
      (∃ w : Fin n, i < w ∧ G.Adj i w ∧ classifyTag G side c1 c2 sA t w = .b0 1) ∧
      (∀ w : Fin n, i < w → G.Adj i w → apply1a c1 (classifyTag G side c1 c2 sA t) w ≠ 2) ∧
      (∀ w : Fin n, i < w → G.Adj i w → classifyTag G side c1 c2 sA t w ≠ .b0 2) := by
  rw [classifyTag_eq]
  dsimp only
  unfold apply1a
  split_ifs <;> simp_all
  intro hfa
  rcases ‹_ ∨ _› with ⟨w, hw1, hw2, hw3⟩ | h2
  · exact (hfa w hw1 hw2 hw3).elim
  · exact h2

private lemma tag_b0_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) (i : Fin n) :
    (∃ col, classifyTag G side c1 c2 sA t i = .b0 col) ↔
      i.val < t ∧ side i ≠ sA ∧ c1 i = 0 ∧ c2 i ≠ 0 := by
  rw [classifyTag_eq]
  dsimp only
  split_ifs <;> simp_all

private lemma tag_b0_val {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ) {i : Fin n}
    (hi : i.val < t) (hs : side i ≠ sA) (h0 : c1 i = 0) (h2 : c2 i ≠ 0) :
    let tg := classifyTag G side c1 c2 sA t
    (tg i = .b0 3 ∧ ∀ w, i < w → G.Adj i w → apply1b c1 tg w ≠ 3) ∨
    (tg i = .b0 2 ∧ (∃ w, i < w ∧ G.Adj i w ∧ apply1b c1 tg w = 3) ∧
      ∀ w, i < w → G.Adj i w → apply1b c1 tg w ≠ 2) ∨
    (tg i = .b0 1 ∧ (∃ w, i < w ∧ G.Adj i w ∧ apply1b c1 tg w = 3) ∧
      (∃ w, i < w ∧ G.Adj i w ∧ apply1b c1 tg w = 2)) := by
  intro tg
  have hdef : tg i = classifyTag G side c1 c2 sA t i := rfl
  rw [classifyTag_eq] at hdef
  have h0ne2 : c1 i ≠ 2 := by rw [h0]; decide
  rw [if_pos hi, if_pos hs, if_neg h0ne2, if_pos ⟨h0, h2⟩] at hdef
  change tg i = (if ¬ (∃ w : Fin n, i < w ∧ G.Adj i w ∧ apply1b c1 tg w = 3) then .b0 3
    else if ¬ (∃ w : Fin n, i < w ∧ G.Adj i w ∧ apply1b c1 tg w = 2) then .b0 2
    else .b0 1) at hdef
  by_cases h3 : ∃ w : Fin n, i < w ∧ G.Adj i w ∧ apply1b c1 tg w = 3
  · by_cases h2' : ∃ w : Fin n, i < w ∧ G.Adj i w ∧ apply1b c1 tg w = 2
    · right; right
      rw [if_neg (not_not.mpr h3), if_neg (not_not.mpr h2')] at hdef
      exact ⟨hdef, h3, h2'⟩
    · right; left
      rw [if_neg (not_not.mpr h3), if_pos h2'] at hdef
      exact ⟨hdef, h3, fun w hw hadj heq => h2' ⟨w, hw, hadj, heq⟩⟩
  · left
    rw [if_pos h3] at hdef
    exact ⟨hdef, fun w hw hadj heq => h3 ⟨w, hw, hadj, heq⟩⟩

-- Part 1: transforms c1 = phiCol G a t to c1d in <= 2 * (t + 1) steps
private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_ne_symm_eq {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c :=
  bool_eq_of_ne_ne h1 h2

private lemma apply1a_of_ne_b23 {n : ℕ} {c1 : Fin n → Fin 4} {tg : Fin n → Tag} {v : Fin n}
    (h : tg v ≠ .b23) : apply1a c1 tg v = c1 v := by
  unfold apply1a
  cases ht : tg v
  all_goals first | rfl | exact (h ht).elim

private lemma fin4_one_or_two {x : Fin 4} (h0 : x ≠ 0) (h3 : x ≠ 3) : x = 1 ∨ x = 2 := by
  fin_cases x <;> simp_all

private lemma phiFun_two_later {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin n → Fin 4) (t : ℕ) {i : Fin n} (hi : i.val < t) (h2 : phiFun G a t i = 2) :
    (∃ w0 : Fin n, i < w0 ∧ G.Adj i w0 ∧ phiFun G a t w0 = 0) ∧
    (∃ w1 : Fin n, i < w1 ∧ G.Adj i w1 ∧ phiFun G a t w1 = 1) := by
  rw [phiFun_lt G a t hi] at h2
  rcases mex4_eq_two_imp h2 with ⟨h0, h1, _⟩
  exact ⟨h0, h1⟩

private lemma phiFun_two_no3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (a : Fin n → Fin 4) (t : ℕ) {i w : Fin n} (hi : i.val < t) (h2 : phiFun G a t i = 2)
    (hiw : i < w) (hadj : G.Adj i w) : phiFun G a t w ≠ 3 := by
  intro hw3
  rcases phiFun_two_later G a t hi h2 with ⟨⟨w0, hw0lt, hw0adj, hw0⟩, ⟨w1, hw1lt, hw1adj, hw1⟩⟩
  have hne : w0 ≠ w1 := fun h => by rw [h, hw1] at hw0; exact absurd hw0 (by decide)
  rcases later_neighbor_unique_of_two G hdeg ⟨hw0lt, hw0adj⟩ ⟨hw1lt, hw1adj⟩ ⟨hiw, hadj⟩ hne with rfl | rfl
  · rw [hw0] at hw3; exact absurd hw3 (by decide)
  · rw [hw1] at hw3; exact absurd hw3 (by decide)

private lemma part1_valid_1a {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    let sA := side ⟨t, ht⟩
    let c1 := phiCol G hdeg a t
    let c2 := phiCol G hdeg a (t + 1)
    let tg := classifyTag G side c1 c2 sA t
    ∀ {u v : Fin n}, G.Adj u v → apply1a c1 tg u ≠ apply1a c1 tg v := by
  intro sA c1 c2 tg
  suffices haux : ∀ {u v : Fin n}, G.Adj u v → tg u = .b23 → apply1a c1 tg v ≠ 3 by
    intro u v huv
    by_cases hu : tg u = .b23
    · have hv := haux huv hu
      have hu3 : apply1a c1 tg u = 3 := by unfold apply1a; rw [hu]
      rw [hu3]; exact hv.symm
    · by_cases hv : tg v = .b23
      · have hu' := haux huv.symm hv
        have hv3 : apply1a c1 tg v = 3 := by unfold apply1a; rw [hv]
        rw [hv3]; exact hu'
      · rw [apply1a_of_ne_b23 hu, apply1a_of_ne_b23 hv]
        exact c1.valid huv
  intro u v huv hu
  rcases (tag_b23_iff G side c1 c2 sA t u).mp hu with ⟨hult, huside, hu2, _⟩
  have hvnot : tg v ≠ .b23 := fun hv => by
    rcases (tag_b23_iff G side c1 c2 sA t v).mp hv with ⟨_, hvside, _, _⟩
    exact hbip huv (bool_eq_of_ne_ne (Ne.symm huside) (Ne.symm hvside))
  rw [apply1a_of_ne_b23 hvnot]
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact phiFun_two_no3 G hdeg a t hult hu2 hlt huv
  · exact (G.ne_of_adj huv rfl).elim
  · have hvlt : v.val < t := by have : v.val < u.val := hgt; omega
    exact (phiFun_lt_props G hdeg a t hvlt).2

private lemma part1_1b_eq_1a_of_B {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ)
    {v : Fin n} (hvs : side v ≠ sA) :
    apply1b c1 (classifyTag G side c1 c2 sA t) v = apply1a c1 (classifyTag G side c1 c2 sA t) v := by
  unfold apply1b apply1a
  cases h : classifyTag G side c1 c2 sA t v with
  | keep | b23 | b0 _ => rfl
  | a23 => exact absurd ((tag_a23_iff G side c1 c2 sA t v).mp h).2.1 hvs
  | a13 => exact absurd ((tag_a13_iff G side c1 c2 sA t v).mp h).2.1 hvs
  | a12 => exact absurd ((tag_a12_iff G side c1 c2 sA t v).mp h).2.1 hvs

private lemma part1_valid_1b {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    let sA := side ⟨t, ht⟩
    let c1 := phiCol G hdeg a t
    let c2 := phiCol G hdeg a (t + 1)
    let tg := classifyTag G side c1 c2 sA t
    ∀ {u v : Fin n}, G.Adj u v → apply1b c1 tg u ≠ apply1b c1 tg v := by
  intro sA c1 c2 tg
  suffices haux : ∀ {u v : Fin n}, G.Adj u v → side u = sA → apply1b c1 tg u ≠ apply1a c1 tg v by
    intro u v huv
    by_cases hu : side u = sA
    · have hv : side v ≠ sA := fun h => hbip huv (hu.trans h.symm)
      rw [part1_1b_eq_1a_of_B G side c1 c2 sA t hv]
      exact haux huv hu
    · have hv : side v = sA := (bool_eq_of_ne_ne hu (hbip huv)).symm
      rw [part1_1b_eq_1a_of_B G side c1 c2 sA t hu]
      exact (haux huv.symm hv).symm
  intro u v huv huA
  have hvB : side v ≠ sA := fun h => hbip huv (huA.trans h.symm)
  cases htu : tg u with
  | keep =>
    have : apply1b c1 tg u = apply1a c1 tg u := by unfold apply1b apply1a; rw [htu]
    rw [this]; exact part1_valid_1a G hdeg side hbip a t ht huv
  | b23 => exact absurd ((tag_b23_iff G side c1 c2 sA t u).mp htu).2.1 (not_not.mpr huA)
  | b0 col => exact absurd ((tag_b0_iff G side c1 c2 sA t u).mp ⟨col, htu⟩).2.1 (not_not.mpr huA)
  | a23 =>
    have hu3 : apply1b c1 tg u = 3 := by unfold apply1b; rw [htu]
    rw [hu3]
    rcases (tag_a23_iff G side c1 c2 sA t u).mp htu with ⟨hult, _, hu2, _⟩
    intro hv3
    by_cases htv : tg v = .b23
    · have hv2 := ((tag_b23_iff G side c1 c2 sA t v).mp htv).2.2.1
      exact c1.valid huv (hu2.trans hv2.symm)
    · rw [apply1a_of_ne_b23 htv] at hv3
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact phiFun_two_no3 G hdeg a t hult hu2 hlt huv hv3.symm
      · exact G.ne_of_adj huv rfl
      · have hvlt : v.val < t := by have : v.val < u.val := hgt; omega
        exact (phiFun_lt_props G hdeg a t hvlt).2 hv3.symm
  | a13 =>
    have hu3 : apply1b c1 tg u = 3 := by unfold apply1b; rw [htu]
    rw [hu3]
    rcases (tag_a13_iff G side c1 c2 sA t u).mp htu with ⟨hult, _, hu1, ⟨v0, hv0lt, hv0adj, hv0tag⟩, hreason⟩
    change tg v0 = .b0 1 at hv0tag
    intro hv3
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hv0_c1 : c1 v0 = 0 := ((tag_b0_iff G side c1 c2 sA t v0).mp ⟨1, hv0tag⟩).2.2.1
      have hv0_1a : apply1a c1 tg v0 = 0 := by unfold apply1a; rw [hv0tag]; exact hv0_c1
      rcases hreason with ⟨w, hwlt, hwadj, hw2⟩ | ⟨w, hwlt, hwadj, hwtag⟩
      · change apply1a c1 tg w = 2 at hw2
        have hne : v0 ≠ w := fun h => by rw [h, hw2] at hv0_1a; exact absurd hv0_1a (by decide)
        rcases later_neighbor_unique_of_two G hdeg ⟨hv0lt, hv0adj⟩ ⟨hwlt, hwadj⟩ ⟨hlt, huv⟩ hne with rfl | rfl
        · rw [hv0_1a] at hv3; exact absurd hv3 (by decide)
        · rw [hw2] at hv3; exact absurd hv3 (by decide)
      · change tg w = .b0 2 at hwtag
        have hne : v0 ≠ w := fun h => by rw [h, hwtag] at hv0tag; exact absurd hv0tag (by decide)
        have hw_c1 : c1 w = 0 := ((tag_b0_iff G side c1 c2 sA t w).mp ⟨2, hwtag⟩).2.2.1
        have hw_1a : apply1a c1 tg w = 0 := by unfold apply1a; rw [hwtag]; exact hw_c1
        rcases later_neighbor_unique_of_two G hdeg ⟨hv0lt, hv0adj⟩ ⟨hwlt, hwadj⟩ ⟨hlt, huv⟩ hne with rfl | rfl
        · rw [hv0_1a] at hv3; exact absurd hv3 (by decide)
        · rw [hw_1a] at hv3; exact absurd hv3 (by decide)
    · exact G.ne_of_adj huv rfl
    · have hvlt : v.val < t := by have : v.val < u.val := hgt; omega
      by_cases htv : tg v = .b23
      · rcases (tag_b23_iff G side c1 c2 sA t v).mp htv with ⟨_, _, hv2, w1, hw1lt, hw1adj, hw1a12⟩
        change tg w1 = .a12 at hw1a12
        rcases phiFun_two_later G a t hvlt hv2 with ⟨⟨w0, hw0lt, hw0adj, hw0⟩, _⟩
        change c1 w0 = 0 at hw0
        have hw1_c1 : c1 w1 = 1 := ((tag_a12_iff G side c1 c2 sA t w1).mp hw1a12).2.2.1
        have hne : w0 ≠ w1 := fun h => by rw [h, hw1_c1] at hw0; exact absurd hw0 (by decide)
        rcases later_neighbor_unique_of_two G hdeg ⟨hw0lt, hw0adj⟩ ⟨hw1lt, hw1adj⟩ ⟨hgt, huv.symm⟩ hne with rfl | rfl
        · rw [hw0] at hu1; exact absurd hu1 (by decide)
        · rw [hw1a12] at htu; exact absurd htu (by decide)
      · rw [apply1a_of_ne_b23 htv] at hv3
        exact (phiFun_lt_props G hdeg a t hvlt).2 hv3.symm
  | a12 =>
    have hu2 : apply1b c1 tg u = 2 := by unfold apply1b; rw [htu]
    rw [hu2]
    rcases (tag_a12_iff G side c1 c2 sA t u).mp htu with ⟨_, _, _, _, hno2, _⟩
    intro hv2
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact hno2 v hlt huv hv2.symm
    · exact G.ne_of_adj huv rfl
    · have hvlt : v.val < t := by have : v.val < u.val := hgt; omega
      by_cases htv : tg v = .b23
      · have : apply1a c1 tg v = 3 := by unfold apply1a; rw [htv]
        rw [this] at hv2; exact absurd hv2 (by decide)
      · rw [apply1a_of_ne_b23 htv] at hv2
        have hvb23 : tg v = .b23 :=
          (tag_b23_iff G side c1 c2 sA t v).mpr ⟨hvlt, hvB, hv2.symm, u, hgt, huv.symm, htu⟩
        exact htv hvb23

private lemma part1_1c_eq_1b_of_A {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (side : Fin n → Bool) (c1 c2 : Fin n → Fin 4) (sA : Bool) (t : ℕ)
    {u : Fin n} (huA : side u = sA) :
    apply1c c1 (classifyTag G side c1 c2 sA t) u = apply1b c1 (classifyTag G side c1 c2 sA t) u := by
  unfold apply1c
  cases h : classifyTag G side c1 c2 sA t u with
  | b0 col => exact absurd ((tag_b0_iff G side c1 c2 sA t u).mp ⟨col, h⟩).2.1 (not_not.mpr huA)
  | _ => rfl

private lemma part1_valid_1c {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    let sA := side ⟨t, ht⟩
    let c1 := phiCol G hdeg a t
    let c2 := phiCol G hdeg a (t + 1)
    let tg := classifyTag G side c1 c2 sA t
    ∀ {u v : Fin n}, G.Adj u v → apply1c c1 tg u ≠ apply1c c1 tg v := by
  intro sA c1 c2 tg
  suffices haux : ∀ {v u : Fin n}, G.Adj v u → side v ≠ sA → apply1c c1 tg v ≠ apply1b c1 tg u by
    intro u v huv
    by_cases hu : side u = sA
    · have hv : side v ≠ sA := fun h => hbip huv (hu.trans h.symm)
      rw [part1_1c_eq_1b_of_A G side c1 c2 sA t hu]
      exact (haux huv.symm hv).symm
    · have hv : side v = sA := (bool_eq_of_ne_ne hu (hbip huv)).symm
      rw [part1_1c_eq_1b_of_A G side c1 c2 sA t hv]
      exact haux huv hu
  intro v u hvu hvB
  have huA : side u = sA := (bool_eq_of_ne_ne hvB (hbip hvu)).symm
  cases htv : tg v with
  | keep | b23 | a23 | a13 | a12 =>
    have : apply1c c1 tg v = apply1b c1 tg v := by unfold apply1c; rw [htv]
    rw [this]; exact part1_valid_1b G hdeg side hbip a t ht hvu
  | b0 col =>
    rcases (tag_b0_iff G side c1 c2 sA t v).mp ⟨col, htv⟩ with ⟨hvlt, _, hv0, hv2ne⟩
    have hvc : apply1c c1 tg v = col := by unfold apply1c; rw [htv]
    rw [hvc]
    rcases tag_b0_val G side c1 c2 sA t hvlt hvB hv0 hv2ne with
      ⟨htv3, hno3⟩ | ⟨htv2, _, hno2⟩ | ⟨htv1, ⟨w3, hw3lt, hw3adj, hw3⟩, ⟨w2, hw2lt, hw2adj, hw2⟩⟩
    · change tg v = .b0 3 at htv3
      have hcol : col = 3 := by rw [htv] at htv3; cases htv3; rfl
      subst hcol
      rcases lt_trichotomy v u with hlt | rfl | hgt
      · exact (hno3 u hlt hvu).symm
      · exact (G.ne_of_adj hvu rfl).elim
      · have hult : u.val < t := by have : u.val < v.val := hgt; omega
        intro hu3
        cases htu : tg u with
        | b23 => exact absurd ((tag_b23_iff G side c1 c2 sA t u).mp htu).2.1 (not_not.mpr huA)
        | a23 =>
          rcases (tag_a23_iff G side c1 c2 sA t u).mp htu with ⟨_, _, hu2, w0, hw0lt, hw0adj, hw0tag⟩
          change tg w0 = .b0 2 at hw0tag
          rcases phiFun_two_later G a t hult hu2 with ⟨_, ⟨w1, hw1lt, hw1adj, hw1⟩⟩
          change c1 w1 = 1 at hw1
          have hw0_c1 : c1 w0 = 0 := ((tag_b0_iff G side c1 c2 sA t w0).mp ⟨2, hw0tag⟩).2.2.1
          have hne : w0 ≠ w1 := fun h => by rw [h, hw1] at hw0_c1; exact absurd hw0_c1 (by decide)
          rcases later_neighbor_unique_of_two G hdeg ⟨hw0lt, hw0adj⟩ ⟨hw1lt, hw1adj⟩ ⟨hgt, hvu.symm⟩ hne with rfl | rfl
          · rw [hw0tag] at htv3; exact absurd htv3 (by decide)
          · rw [hw1] at hv0; exact absurd hv0 (by decide)
        | a13 =>
          rcases (tag_a13_iff G side c1 c2 sA t u).mp htu with ⟨_, _, _, ⟨v0, hv0lt, hv0adj, hv0tag⟩, hreason⟩
          change tg v0 = .b0 1 at hv0tag
          rcases hreason with ⟨w, hwlt, hwadj, hw2⟩ | ⟨w, hwlt, hwadj, hwtag⟩
          · change apply1a c1 tg w = 2 at hw2
            have hv0_c1 : c1 v0 = 0 := ((tag_b0_iff G side c1 c2 sA t v0).mp ⟨1, hv0tag⟩).2.2.1
            have hv0_1a : apply1a c1 tg v0 = 0 := by unfold apply1a; rw [hv0tag]; exact hv0_c1
            have hne : v0 ≠ w := fun h => by rw [h, hw2] at hv0_1a; exact absurd hv0_1a (by decide)
            rcases later_neighbor_unique_of_two G hdeg ⟨hv0lt, hv0adj⟩ ⟨hwlt, hwadj⟩ ⟨hgt, hvu.symm⟩ hne with rfl | rfl
            · rw [hv0tag] at htv3; exact absurd htv3 (by decide)
            · have hv1a : apply1a c1 tg v = 0 := by unfold apply1a; rw [htv3]; exact hv0
              rw [hv1a] at hw2; exact absurd hw2 (by decide)
          · change tg w = .b0 2 at hwtag
            have hne : v0 ≠ w := fun h => by rw [h, hwtag] at hv0tag; exact absurd hv0tag (by decide)
            rcases later_neighbor_unique_of_two G hdeg ⟨hv0lt, hv0adj⟩ ⟨hwlt, hwadj⟩ ⟨hgt, hvu.symm⟩ hne with rfl | rfl
            · rw [hv0tag] at htv3; exact absurd htv3 (by decide)
            · rw [hwtag] at htv3; exact absurd htv3 (by decide)
        | a12 =>
          have : apply1b c1 tg u = 2 := by unfold apply1b; rw [htu]
          rw [this] at hu3; exact absurd hu3 (by decide)
        | keep | b0 _ =>
          have : apply1b c1 tg u = c1 u := by unfold apply1b; rw [htu]
          rw [this] at hu3
          exact (phiFun_lt_props G hdeg a t hult).2 hu3.symm
    · change tg v = .b0 2 at htv2
      have hcol : col = 2 := by rw [htv] at htv2; cases htv2; rfl
      subst hcol
      rcases lt_trichotomy v u with hlt | rfl | hgt
      · exact (hno2 u hlt hvu).symm
      · exact (G.ne_of_adj hvu rfl).elim
      · have hult : u.val < t := by have : u.val < v.val := hgt; omega
        intro hu2
        cases htu : tg u with
        | b23 => exact absurd ((tag_b23_iff G side c1 c2 sA t u).mp htu).2.1 (not_not.mpr huA)
        | a23 | a13 =>
          have : apply1b c1 tg u = 3 := by unfold apply1b; rw [htu]
          rw [this] at hu2; exact absurd hu2 (by decide)
        | a12 =>
          exact ((tag_a12_iff G side c1 c2 sA t u).mp htu).2.2.2.2.2 v hgt hvu.symm htv2
        | b0 c' => exact absurd ((tag_b0_iff G side c1 c2 sA t u).mp ⟨c', htu⟩).2.1 (not_not.mpr huA)
        | keep =>
          have hc1u : c1 u = 2 := by unfold apply1b at hu2; rw [htu] at hu2; exact hu2.symm
          have ha23 : tg u = .a23 :=
            (tag_a23_iff G side c1 c2 sA t u).mpr ⟨hult, huA, hc1u, v, hgt, hvu.symm, htv2⟩
          rw [ha23] at htu; exact absurd htu (by decide)
    · change tg v = .b0 1 at htv1
      change apply1b c1 tg w3 = 3 at hw3
      change apply1b c1 tg w2 = 2 at hw2
      have hcol : col = 1 := by rw [htv] at htv1; cases htv1; rfl
      subst hcol
      rcases lt_trichotomy v u with hlt | rfl | hgt
      · intro hu1
        have hne : w3 ≠ w2 := fun h => by rw [h, hw2] at hw3; exact absurd hw3 (by decide)
        rcases later_neighbor_unique_of_two G hdeg ⟨hw3lt, hw3adj⟩ ⟨hw2lt, hw2adj⟩ ⟨hlt, hvu⟩ hne with rfl | rfl
        · rw [hw3] at hu1; exact absurd hu1 (by decide)
        · rw [hw2] at hu1; exact absurd hu1 (by decide)
      · exact (G.ne_of_adj hvu rfl).elim
      · have hult : u.val < t := by have : u.val < v.val := hgt; omega
        intro hu1
        cases htu : tg u with
        | b23 => exact absurd ((tag_b23_iff G side c1 c2 sA t u).mp htu).2.1 (not_not.mpr huA)
        | a23 | a13 =>
          have : apply1b c1 tg u = 3 := by unfold apply1b; rw [htu]
          rw [this] at hu1; exact absurd hu1 (by decide)
        | a12 =>
          have : apply1b c1 tg u = 2 := by unfold apply1b; rw [htu]
          rw [this] at hu1; exact absurd hu1 (by decide)
        | b0 c' => exact absurd ((tag_b0_iff G side c1 c2 sA t u).mp ⟨c', htu⟩).2.1 (not_not.mpr huA)
        | keep =>
          have hc1u : c1 u = 1 := by unfold apply1b at hu1; rw [htu] at hu1; exact hu1.symm
          by_cases hcond : (∃ w : Fin n, u < w ∧ G.Adj u w ∧ apply1a c1 tg w = 2) ∨
              (∃ w : Fin n, u < w ∧ G.Adj u w ∧ tg w = .b0 2)
          · have ha13 : tg u = .a13 :=
              (tag_a13_iff G side c1 c2 sA t u).mpr ⟨hult, huA, hc1u, ⟨v, hgt, hvu.symm, htv1⟩, hcond⟩
            rw [ha13] at htu; exact absurd htu (by decide)
          · push Not at hcond
            have ha12 : tg u = .a12 :=
              (tag_a12_iff G side c1 c2 sA t u).mpr ⟨hult, huA, hc1u, ⟨v, hgt, hvu.symm, htv1⟩, hcond.1, hcond.2⟩
            rw [ha12] at htu; exact absurd htu (by decide)

private lemma part1_1c_B_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    let sA := side ⟨t, ht⟩
    let c1 := phiCol G hdeg a t
    let c2 := phiCol G hdeg a (t + 1)
    let tg := classifyTag G side c1 c2 sA t
    ∀ v : Fin n, v.val ≤ t → side v ≠ sA → (apply1c c1 tg v = 0 ↔ c2 v = 0) := by
  intro sA c1 c2 tg v hvt hvB
  have hmono := zero_monotonicity G side hbip a t ht
  have hvlt : v.val < t := by
    by_contra hge
    have : v = ⟨t, ht⟩ := Fin.ext (show v.val = t by omega)
    subst this; exact hvB rfl
  constructor
  · intro h0
    by_contra hc2ne
    by_cases hc10 : c1 v = 0
    · rcases tag_b0_val G side c1 c2 sA t hvlt hvB hc10 hc2ne with
        ⟨htv, _⟩ | ⟨htv, _, _⟩ | ⟨htv, _, _⟩ <;>
      · unfold apply1c at h0; dsimp only [tg] at h0; rw [htv] at h0; dsimp at h0; exact absurd h0 (by decide)
    · unfold apply1c apply1b at h0
      cases htv : tg v with
      | keep => rw [htv] at h0; exact hc10 h0
      | b23 | a23 | a13 | a12 => rw [htv] at h0; dsimp at h0; exact absurd h0 (by decide)
      | b0 col => exact hc10 ((tag_b0_iff G side c1 c2 sA t v).mp ⟨col, htv⟩).2.2.1
  · intro hc20
    have hc10 : c1 v = 0 := (hmono v hvt).2 hvB hc20
    have htv : tg v = .keep := by
      dsimp only [tg]
      rw [classifyTag_eq]
      have h0ne2 : c1 v ≠ 2 := by rw [hc10]; decide
      simp [hvlt, hvB, h0ne2, hc20]
    unfold apply1c apply1b; rw [htv]; exact hc10

private lemma part1_valid_1d {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    let sA := side ⟨t, ht⟩
    let c1 := phiCol G hdeg a t
    let c2 := phiCol G hdeg a (t + 1)
    let tg := classifyTag G side c1 c2 sA t
    ∀ {u v : Fin n}, G.Adj u v → apply1d c1 c2 tg side sA t u ≠ apply1d c1 c2 tg side sA t v := by
  intro sA c1 c2 tg
  have h1c_B := part1_1c_B_zero_iff G hdeg side hbip a t ht
  suffices haux : ∀ {u v : Fin n}, G.Adj u v → u.val ≤ t → side u = sA → c2 u = 0 →
      apply1d c1 c2 tg side sA t v ≠ 0 by
    intro u v huv
    by_cases hu : u.val ≤ t ∧ side u = sA ∧ c2 u = 0
    · have : apply1d c1 c2 tg side sA t u = 0 := by unfold apply1d; rw [if_pos hu]
      rw [this]; exact (haux huv hu.1 hu.2.1 hu.2.2).symm
    · by_cases hv : v.val ≤ t ∧ side v = sA ∧ c2 v = 0
      · have : apply1d c1 c2 tg side sA t v = 0 := by unfold apply1d; rw [if_pos hv]
        rw [this]; exact haux huv.symm hv.1 hv.2.1 hv.2.2
      · unfold apply1d; rw [if_neg hu, if_neg hv]; exact part1_valid_1c G hdeg side hbip a t ht huv
  intro u v huv _ huA hu0
  have hvB : side v ≠ sA := fun h => hbip huv (huA.trans h.symm)
  have hvd : apply1d c1 c2 tg side sA t v = apply1c c1 tg v := by
    unfold apply1d; simp [hvB]
  rw [hvd]
  have hv2ne : c2 v ≠ 0 := fun h => c2.valid huv (hu0.trans h.symm)
  by_cases hvt : v.val ≤ t
  · intro h0; exact hv2ne ((h1c_B v hvt hvB).mp h0)
  · have htv : tg v = .keep := tag_ge_t G side c1 c2 sA t (by omega)
    have hv1eq2 : c1 v = c2 v := by
      show phiFun G a t v = phiFun G a (t + 1) v
      rw [phiFun_ge G a t (by omega), phiFun_ge G a (t + 1) (by omega)]
    unfold apply1c apply1b; rw [htv]; dsimp; rw [hv1eq2]; exact hv2ne

private lemma part1_no3A {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    let sA := side ⟨t, ht⟩
    let c1 := phiCol G hdeg a t
    let c2 := phiCol G hdeg a (t + 1)
    let tg := classifyTag G side c1 c2 sA t
    ∀ u : Fin n, u.val < t → side u = sA → c2 u ≠ 0 → apply1d c1 c2 tg side sA t u ≠ 3 := by
  intro sA c1 c2 tg u hult huA hu2ne hu3
  have hmono := zero_monotonicity G side hbip a t ht
  unfold apply1d at hu3
  rw [if_neg (by tauto), part1_1c_eq_1b_of_A G side c1 c2 sA t huA] at hu3
  change apply1b c1 tg u = 3 at hu3
  have hnot_zero_later : ∀ w : Fin n, u < w → G.Adj u w → c1 w ≠ 0 → c2 w ≠ 0 := by
    intro w huw hadj hw1 hw2
    have hwB : side w ≠ sA := fun h => hbip hadj (huA.trans h.symm)
    by_cases hwt : w.val ≤ t
    · exact hw1 ((hmono w hwt).2 hwB hw2)
    · have h1 : phiFun G a t w ≠ 0 := hw1
      have h2 : phiFun G a (t + 1) w = 0 := hw2
      rw [phiFun_ge G a t (by omega)] at h1
      rw [phiFun_ge G a (t + 1) (by omega)] at h2
      exact h1 h2
  cases htu : tg u with
  | keep =>
    unfold apply1b at hu3; rw [htu] at hu3
    exact (phiFun_lt_props G hdeg a t hult).2 hu3
  | b23 => exact absurd ((tag_b23_iff G side c1 c2 sA t u).mp htu).2.1 (not_not.mpr huA)
  | b0 col => exact absurd ((tag_b0_iff G side c1 c2 sA t u).mp ⟨col, htu⟩).2.1 (not_not.mpr huA)
  | a12 => unfold apply1b at hu3; rw [htu] at hu3; dsimp at hu3; exact absurd hu3 (by decide)
  | a23 =>
    rcases (tag_a23_iff G side c1 c2 sA t u).mp htu with ⟨_, _, hu2, w0, hw0lt, hw0adj, hw0tag⟩
    rcases phiFun_two_later G a t hult hu2 with ⟨_, ⟨w1, hw1lt, hw1adj, hw1⟩⟩
    change c1 w1 = 1 at hw1
    have hw0_c1 : c1 w0 = 0 := ((tag_b0_iff G side c1 c2 sA t w0).mp ⟨2, hw0tag⟩).2.2.1
    have hw0_c2 : c2 w0 ≠ 0 := ((tag_b0_iff G side c1 c2 sA t w0).mp ⟨2, hw0tag⟩).2.2.2
    have hw1_c2 : c2 w1 ≠ 0 := hnot_zero_later w1 hw1lt hw1adj (by rw [hw1]; decide)
    have hne : w0 ≠ w1 := fun h => by rw [h, hw1] at hw0_c1; exact absurd hw0_c1 (by decide)
    have hc20 : c2 u = 0 := by
      show phiFun G a (t + 1) u = 0
      rw [phiFun_lt G a (t + 1) (by omega), mex4_eq_zero_iff]
      rintro ⟨w, huw, hadj, hw0⟩
      rcases later_neighbor_unique_of_two G hdeg ⟨hw0lt, hw0adj⟩ ⟨hw1lt, hw1adj⟩ ⟨huw, hadj⟩ hne with rfl | rfl
      · exact hw0_c2 hw0
      · exact hw1_c2 hw0
    exact hu2ne hc20
  | a13 =>
    rcases (tag_a13_iff G side c1 c2 sA t u).mp htu with ⟨_, _, _, ⟨v0, hv0lt, hv0adj, hv0tag⟩, hreason⟩
    have hv0_c1 : c1 v0 = 0 := ((tag_b0_iff G side c1 c2 sA t v0).mp ⟨1, hv0tag⟩).2.2.1
    have hv0_c2 : c2 v0 ≠ 0 := ((tag_b0_iff G side c1 c2 sA t v0).mp ⟨1, hv0tag⟩).2.2.2
    have hc20 : c2 u = 0 := by
      show phiFun G a (t + 1) u = 0
      rw [phiFun_lt G a (t + 1) (by omega), mex4_eq_zero_iff]
      rintro ⟨w, huw, hadj, hw0⟩
      rcases hreason with ⟨w2, hw2lt, hw2adj, hw2_1a⟩ | ⟨w2, hw2lt, hw2adj, hw2tag⟩
      · have hw2_c1 : c1 w2 = 2 := by
          change apply1a c1 tg w2 = 2 at hw2_1a
          unfold apply1a at hw2_1a
          cases h : tg w2 with
          | b23 => rw [h] at hw2_1a; dsimp at hw2_1a; exact absurd hw2_1a (by decide)
          | _ => rw [h] at hw2_1a; exact hw2_1a
        have hw2_c2 : c2 w2 ≠ 0 := hnot_zero_later w2 hw2lt hw2adj (by rw [hw2_c1]; decide)
        have hne : v0 ≠ w2 := fun h => by rw [h, hw2_c1] at hv0_c1; exact absurd hv0_c1 (by decide)
        rcases later_neighbor_unique_of_two G hdeg ⟨hv0lt, hv0adj⟩ ⟨hw2lt, hw2adj⟩ ⟨huw, hadj⟩ hne with rfl | rfl
        · exact hv0_c2 hw0
        · exact hw2_c2 hw0
      · have hw2_c2 : c2 w2 ≠ 0 := ((tag_b0_iff G side c1 c2 sA t w2).mp ⟨2, hw2tag⟩).2.2.2
        have hne : v0 ≠ w2 := fun h => by rw [h, hw2tag] at hv0tag; exact absurd hv0tag (by decide)
        rcases later_neighbor_unique_of_two G hdeg ⟨hv0lt, hv0adj⟩ ⟨hw2lt, hw2adj⟩ ⟨huw, hadj⟩ hne with rfl | rfl
        · exact hv0_c2 hw0
        · exact hw2_c2 hw0
    exact hu2ne hc20

-- Part 1: transforms c1 = phiCol G a t to c1d in <= 2 * (t + 1) steps
private lemma stage_part1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    let sA := side ⟨t, ht⟩
    let c1 := phiCol G hdeg a t
    let c2 := phiCol G hdeg a (t + 1)
    let tg := classifyTag G side c1 c2 sA t
    ∃ (c1d : G.Coloring (Fin 4)) (p : (recoloringGraph G 4).Walk c1 c1d),
      p.length ≤ 2 * (t + 1) ∧
      (∀ x, c1d x = apply1d c1 c2 tg side sA t x) ∧
      (∀ x : Fin n, t < x.val → c1d x = c1 x) ∧
      (∀ x : Fin n, x.val ≤ t → (c1d x = 0 ↔ c2 x = 0)) ∧
      (∀ u : Fin n, u.val < t → side u = sA → c2 u ≠ 0 → c1d u ≠ 3) := by
  intro sA c1 c2 tg
  have hmono := zero_monotonicity G side hbip a t ht
  let c1a : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (apply1a c1 tg)
    (fun h => part1_valid_1a G hdeg side hbip a t ht h)
  let c1b : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (apply1b c1 tg)
    (fun h => part1_valid_1b G hdeg side hbip a t ht h)
  let c1c : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (apply1c c1 tg)
    (fun h => part1_valid_1c G hdeg side hbip a t ht h)
  let c1d : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk (apply1d c1 c2 tg side sA t)
    (fun h => part1_valid_1d G hdeg side hbip a t ht h)
  let SA : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val ≤ t ∧ side x = sA)
  let SB : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val ≤ t ∧ side x ≠ sA)
  have hcard_AB : SA.card + SB.card ≤ t + 1 := by
    have hdisj : Disjoint SA SB := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2 h1.2)
    have hunion : SA ∪ SB = Finset.univ.filter (fun x : Fin n => x.val ≤ t) := by
      ext x; simp only [SA, SB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : side x = sA <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsub : (Finset.univ.filter (fun x : Fin n => x.val ≤ t)).image Fin.val ⊆ Finset.range (t + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
    calc (Finset.univ.filter (fun x : Fin n => x.val ≤ t)).card
        = ((Finset.univ.filter (fun x : Fin n => x.val ≤ t)).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (t + 1)).card := Finset.card_le_card hsub
      _ = t + 1 := Finset.card_range (t + 1)
  have hindA : ∀ x ∈ SA, ∀ y ∈ SA, ¬ G.Adj x y := fun x hx y hy hadj =>
    hbip hadj ((Finset.mem_filter.mp hx).2.2.trans (Finset.mem_filter.mp hy).2.2.symm)
  have hindB : ∀ x ∈ SB, ∀ y ∈ SB, ¬ G.Adj x y := fun x hx y hy hadj =>
    hbip hadj (bool_eq_of_ne_ne (Ne.symm (Finset.mem_filter.mp hx).2.2) (Ne.symm (Finset.mem_filter.mp hy).2.2))
  obtain ⟨p1, hp1⟩ := recolor_indep c1 c1a SB (fun x hx => by
    show apply1a c1 tg x = c1 x
    unfold apply1a
    cases h : tg x with
    | b23 =>
      rcases (tag_b23_iff G side c1 c2 sA t x).mp h with ⟨hlt, hs, _, _⟩
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hs⟩) hx
    | _ => rfl) hindB
  obtain ⟨p2, hp2⟩ := recolor_indep c1a c1b SA (fun x hx => by
    show apply1b c1 tg x = apply1a c1 tg x
    unfold apply1b apply1a
    cases h : tg x with
    | a23 =>
      rcases (tag_a23_iff G side c1 c2 sA t x).mp h with ⟨hlt, hs, _, _⟩
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hs⟩) hx
    | a13 =>
      rcases (tag_a13_iff G side c1 c2 sA t x).mp h with ⟨hlt, hs, _, _, _⟩
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hs⟩) hx
    | a12 =>
      rcases (tag_a12_iff G side c1 c2 sA t x).mp h with ⟨hlt, hs, _, _, _, _⟩
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hs⟩) hx
    | _ => rfl) hindA
  obtain ⟨p3, hp3⟩ := recolor_indep c1b c1c SB (fun x hx => by
    show apply1c c1 tg x = apply1b c1 tg x
    unfold apply1c
    cases h : tg x with
    | b0 col =>
      rcases (tag_b0_iff G side c1 c2 sA t x).mp ⟨col, h⟩ with ⟨hlt, hs, _, _⟩
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hs⟩) hx
    | _ => rfl) hindB
  obtain ⟨p4, hp4⟩ := recolor_indep c1c c1d SA (fun x hx => by
    show apply1d c1 c2 tg side sA t x = apply1c c1 tg x
    unfold apply1d
    split_ifs with h
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩) hx
    · rfl) hindA
  refine ⟨c1d, ((p1.append p2).append p3).append p4, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_append]
    omega
  · intro x hxt
    show apply1d c1 c2 tg side sA t x = c1 x
    have htx : tg x = .keep := tag_ge_t G side c1 c2 sA t (by omega)
    unfold apply1d apply1c apply1b
    rw [if_neg (by omega), htx]
  · intro x hxt
    by_cases hxs : side x = sA
    · constructor
      · intro h0
        change apply1d c1 c2 tg side sA t x = 0 at h0
        unfold apply1d at h0
        split_ifs at h0 with hc
        · exact hc.2.2
        · rw [part1_1c_eq_1b_of_A G side c1 c2 sA t hxs] at h0
          have hc10 : c1 x = 0 := by
            change apply1b c1 tg x = 0 at h0
            unfold apply1b at h0
            cases htx : tg x with
            | keep => rw [htx] at h0; exact h0
            | b23 | a23 | a13 | a12 => rw [htx] at h0; dsimp at h0; exact absurd h0 (by decide)
            | b0 col => exact absurd ((tag_b0_iff G side c1 c2 sA t x).mp ⟨col, htx⟩).2.1 (not_not.mpr hxs)
          exact (hmono x hxt).1 hxs hc10
      · intro h0
        show apply1d c1 c2 tg side sA t x = 0
        unfold apply1d; rw [if_pos ⟨hxt, hxs, h0⟩]
    · show apply1d c1 c2 tg side sA t x = 0 ↔ c2 x = 0
      unfold apply1d; rw [if_neg (by tauto)]
      exact part1_1c_B_zero_iff G hdeg side hbip a t ht x hxt hxs
  · exact part1_no3A G hdeg side hbip a t ht

private def swap12 (k : Fin 4) : Fin 4 :=
  if k = 1 then 2 else 1

private lemma swap12_props {k : Fin 4} (hk : k = 1 ∨ k = 2) :
    (swap12 k = 1 ∨ swap12 k = 2) ∧ swap12 k ≠ k ∧ swap12 k ≠ 0 ∧ swap12 k ≠ 3 := by
  rcases hk with rfl | rfl <;> decide

private lemma swap12_eq_of_ne {k l : Fin 4} (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) (hne : k ≠ l) :
    swap12 k = l := by
  rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp_all [swap12]

-- Part 2 helper A: recolor a union of clean-A subtrees W in <= 2 * W.card steps
private lemma recolor_cleanA_forest {n : ℕ} (G : SimpleGraph (Fin n))
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (sA : Bool) (c c2 : G.Coloring (Fin 4)) (W : Finset (Fin n))
    (hc2_12 : ∀ x ∈ W, c2 x = 1 ∨ c2 x = 2)
    (hcleanA : ∀ u ∈ W, side u = sA → c u ≠ 3)
    (hext_B : ∀ v ∈ W, side v ≠ sA → ∀ u, u ∉ W → G.Adj v u → c u ≠ 3 ∧ c u ≠ c2 v)
    (hext_A : ∀ u ∈ W, side u = sA → ∀ v, v ∉ W → G.Adj u v → c v ≠ c2 u) :
    ∃ (c' : G.Coloring (Fin 4)) (p : (recoloringGraph G 4).Walk c c'),
      p.length ≤ 2 * W.card ∧
      (∀ x ∈ W, c' x = c2 x) ∧ (∀ x, x ∉ W → c' x = c x) := by
  classical
  let WA := W.filter (fun x => side x = sA)
  let WB := W.filter (fun x => side x ≠ sA)
  have hcard : WA.card + WB.card = W.card := by
    have hdisj : Disjoint WA WB := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hu : WA ∪ WB = W := by
      ext x; simp only [WA, WB, Finset.mem_union, Finset.mem_filter]
      by_cases h : side x = sA <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hindA : ∀ x ∈ WA, ∀ y ∈ WA, ¬ G.Adj x y := fun x hx y hy hadj =>
    hbip hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hindB : ∀ x ∈ WB, ∀ y ∈ WB, ¬ G.Adj x y := fun x hx y hy hadj => by
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have := hbip hadj
    cases hsx : side x <;> cases hsy : side y <;> cases hsA : sA <;> simp_all
  -- Step 1: WB -> 3
  let f1 : Fin n → Fin 4 := fun x => if x ∈ WB then 3 else c x
  have hf1 : ∀ {u v : Fin n}, G.Adj u v → f1 u ≠ f1 v := by
    intro u v huv
    dsimp only [f1]
    by_cases hu : u ∈ WB
    · have hv : v ∉ WB := fun h => hindB u hu v h huv
      rw [if_pos hu, if_neg hv]
      have huW := (Finset.mem_filter.mp hu).1
      have huB := (Finset.mem_filter.mp hu).2
      by_cases hvW : v ∈ W
      · have hvA : side v = sA := by
          have := hbip huv
          cases hsu : side u <;> cases hsv : side v <;> cases hsA : sA <;> simp_all
        exact (hcleanA v hvW hvA).symm
      · exact (hext_B u huW huB v hvW huv).1.symm
    · by_cases hv : v ∈ WB
      · rw [if_neg hu, if_pos hv]
        have hvW := (Finset.mem_filter.mp hv).1
        have hvB := (Finset.mem_filter.mp hv).2
        by_cases huW : u ∈ W
        · have huA : side u = sA := by
            have := hbip huv
            cases hsu : side u <;> cases hsv : side v <;> cases hsA : sA <;> simp_all
          exact hcleanA u huW huA
        · exact (hext_B v hvW hvB u huW huv.symm).1
      · rw [if_neg hu, if_neg hv]; exact c.valid huv
  let c1 : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f1 (fun h => hf1 h)
  -- Step 2: WA -> c2
  let f2 : Fin n → Fin 4 := fun x => if x ∈ WA then c2 x else f1 x
  have hf2 : ∀ {u v : Fin n}, G.Adj u v → f2 u ≠ f2 v := by
    intro u v huv
    dsimp only [f2]
    by_cases hu : u ∈ WA
    · have hv : v ∉ WA := fun h => hindA u hu v h huv
      rw [if_pos hu, if_neg hv]
      have huW := (Finset.mem_filter.mp hu).1
      have huA := (Finset.mem_filter.mp hu).2
      by_cases hvW : v ∈ W
      · have hvB : side v ≠ sA := fun h => hbip huv (huA.trans h.symm)
        have hvWB : v ∈ WB := Finset.mem_filter.mpr ⟨hvW, hvB⟩
        dsimp only [f1]; rw [if_pos hvWB]
        rcases hc2_12 u huW with h | h <;> rw [h] <;> decide
      · have hvWB : v ∉ WB := fun h => hvW (Finset.mem_filter.mp h).1
        dsimp only [f1]; rw [if_neg hvWB]
        exact (hext_A u huW huA v hvW huv).symm
    · by_cases hv : v ∈ WA
      · rw [if_neg hu, if_pos hv]
        have hvW := (Finset.mem_filter.mp hv).1
        have hvA := (Finset.mem_filter.mp hv).2
        by_cases huW : u ∈ W
        · have huB : side u ≠ sA := fun h => hbip huv (h.trans hvA.symm)
          have huWB : u ∈ WB := Finset.mem_filter.mpr ⟨huW, huB⟩
          dsimp only [f1]; rw [if_pos huWB]
          rcases hc2_12 v hvW with h | h <;> rw [h] <;> decide
        · have huWB : u ∉ WB := fun h => huW (Finset.mem_filter.mp h).1
          dsimp only [f1]; rw [if_neg huWB]
          exact hext_A v hvW hvA u huW huv.symm
      · rw [if_neg hu, if_neg hv]; exact hf1 huv
  let c12 : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f2 (fun h => hf2 h)
  -- Step 3: WB -> c2
  let f3 : Fin n → Fin 4 := fun x => if x ∈ WB then c2 x else f2 x
  have hf3 : ∀ {u v : Fin n}, G.Adj u v → f3 u ≠ f3 v := by
    intro u v huv
    dsimp only [f3]
    by_cases hu : u ∈ WB
    · have hv : v ∉ WB := fun h => hindB u hu v h huv
      rw [if_pos hu, if_neg hv]
      have huW := (Finset.mem_filter.mp hu).1
      have huB := (Finset.mem_filter.mp hu).2
      by_cases hvW : v ∈ W
      · have hvA : side v = sA := by
          have := hbip huv
          cases hsu : side u <;> cases hsv : side v <;> cases hsA : sA <;> simp_all
        have hvWA : v ∈ WA := Finset.mem_filter.mpr ⟨hvW, hvA⟩
        dsimp only [f2]; rw [if_pos hvWA]; exact c2.valid huv
      · have hvWA : v ∉ WA := fun h => hvW (Finset.mem_filter.mp h).1
        dsimp only [f2, f1]; rw [if_neg hvWA, if_neg hv]
        exact (hext_B u huW huB v hvW huv).2.symm
    · by_cases hv : v ∈ WB
      · rw [if_neg hu, if_pos hv]
        have hvW := (Finset.mem_filter.mp hv).1
        have hvB := (Finset.mem_filter.mp hv).2
        by_cases huW : u ∈ W
        · have huA : side u = sA := by
            have := hbip huv
            cases hsu : side u <;> cases hsv : side v <;> cases hsA : sA <;> simp_all
          have huWA : u ∈ WA := Finset.mem_filter.mpr ⟨huW, huA⟩
          dsimp only [f2]; rw [if_pos huWA]; exact c2.valid huv
        · have huWA : u ∉ WA := fun h => huW (Finset.mem_filter.mp h).1
          dsimp only [f2, f1]; rw [if_neg huWA, if_neg hu]
          exact (hext_B v hvW hvB u huW huv.symm).2
      · rw [if_neg hu, if_neg hv]; exact hf2 huv
  let c3 : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f3 (fun h => hf3 h)
  obtain ⟨p1, hp1⟩ := recolor_indep c c1 WB (fun x hx => by show f1 x = c x; simp [f1, hx]) hindB
  obtain ⟨p2, hp2⟩ := recolor_indep c1 c12 WA (fun x hx => by show f2 x = f1 x; simp [f2, hx]) hindA
  obtain ⟨p3, hp3⟩ := recolor_indep c12 c3 WB (fun x hx => by show f3 x = f2 x; simp [f3, hx]) hindB
  refine ⟨c3, (p1.append p2).append p3, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_append]; omega
  · intro x hx
    show f3 x = c2 x
    dsimp only [f3, f2]
    by_cases hs : side x = sA
    · have hB : x ∉ WB := fun h => (Finset.mem_filter.mp h).2 hs
      have hA : x ∈ WA := Finset.mem_filter.mpr ⟨hx, hs⟩
      rw [if_neg hB, if_pos hA]
    · have hB : x ∈ WB := Finset.mem_filter.mpr ⟨hx, hs⟩
      rw [if_pos hB]
  · intro x hx
    show f3 x = c x
    have hA : x ∉ WA := fun h => hx (Finset.mem_filter.mp h).1
    have hB : x ∉ WB := fun h => hx (Finset.mem_filter.mp h).1
    simp [f3, f2, f1, hA, hB]

-- Part 2 helper B1: 7-step flip for Wne where every root in R has c r != c2 r
private lemma recolor_B_forest_parent3_flip {n : ℕ} (G : SimpleGraph (Fin n))
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (sA : Bool) (c c2 : G.Coloring (Fin 4)) (W R : Finset (Fin n))
    (hRW : R ⊆ W)
    (hRB : ∀ r ∈ R, side r ≠ sA)
    (hc2_12 : ∀ x ∈ W, c2 x = 1 ∨ c2 x = 2)
    (hcleanA : ∀ u ∈ W, side u = sA → c u ≠ 3)
    (hR_flip : ∀ r ∈ R, (c r = 1 ∨ c r = 2) ∧ c r ≠ c2 r)
    (hext_nonR : ∀ x ∈ W, x ∉ R → ∀ y, y ∉ W → G.Adj x y → c y = 0)
    (hext_R : ∀ r ∈ R, ∀ y, y ∉ W → G.Adj r y → c y = 0 ∨ c y = 3) :
    ∃ (c' : G.Coloring (Fin 4)) (p : (recoloringGraph G 4).Walk c c'),
      p.length ≤ 3 * W.card ∧
      (∀ x ∈ W, c' x = c2 x) ∧ (∀ x, x ∉ W → c' x = c x) := by
  classical
  let subA := W.filter (fun x => side x = sA)
  let subB := (W \ R).filter (fun x => side x ≠ sA)
  have hA_notR : ∀ u ∈ subA, u ∉ R := fun u hu hR => hRB u hR (Finset.mem_filter.mp hu).2
  have hpart : subA.card + subB.card + R.card = W.card := by
    have h1 : Disjoint subA subB := Finset.disjoint_left.mpr (fun x hx hy =>
      (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2)
    have h2 : Disjoint (subA ∪ subB) R := Finset.disjoint_left.mpr (fun x hx hR => by
      rcases Finset.mem_union.mp hx with hA | hB
      · exact hA_notR x hA hR
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hB).1).2 hR)
    have hu : (subA ∪ subB) ∪ R = W := by
      ext x
      simp only [subA, subB, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨⟨hx, _⟩, _⟩) | hx)
        · exact hx
        · exact hx
        · exact hRW hx
      · intro hx
        by_cases hR : x ∈ R
        · exact Or.inr hR
        · by_cases hs : side x = sA
          · exact Or.inl (Or.inl ⟨hx, hs⟩)
          · exact Or.inl (Or.inr ⟨⟨hx, hR⟩, hs⟩)
    rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, hu]
  have hindA : ∀ x ∈ subA, ∀ y ∈ subA, ¬ G.Adj x y := fun x hx y hy hadj =>
    hbip hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hindB : ∀ x ∈ subB, ∀ y ∈ subB, ¬ G.Adj x y := fun x hx y hy hadj => by
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have := hbip hadj
    cases hsx : side x <;> cases hsy : side y <;> cases hsA : sA <;> simp_all
  have hindR : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y := fun x hx y hy hadj => by
    have hx' := hRB x hx
    have hy' := hRB y hy
    have := hbip hadj
    cases hsx : side x <;> cases hsy : side y <;> cases hsA : sA <;> simp_all
  have hmem_other_side : ∀ {u v : Fin n}, G.Adj u v → u ∈ subA → v ∈ W → v ∈ subB ∨ v ∈ R := by
    intro u v huv hu hvW
    have hvB : side v ≠ sA := fun h => hbip huv ((Finset.mem_filter.mp hu).2.trans h.symm)
    by_cases hvR : v ∈ R
    · exact Or.inr hvR
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvW, hvR⟩, hvB⟩)
  have hmem_A_of_B : ∀ {v u : Fin n}, G.Adj v u → side v ≠ sA → u ∈ W → u ∈ subA := by
    intro v u hvu hvB huW
    have huA : side u = sA := by
      have := hbip hvu
      cases hsu : side u <;> cases hsv : side v <;> cases hsA : sA <;> simp_all
    exact Finset.mem_filter.mpr ⟨huW, huA⟩
  -- Step 1: subB -> 3
  let f1 : Fin n → Fin 4 := fun x => if x ∈ subB then 3 else c x
  have hf1 : ∀ {u v : Fin n}, G.Adj u v → f1 u ≠ f1 v := by
    suffices haux : ∀ {v u : Fin n}, G.Adj v u → v ∈ subB → f1 u ≠ 3 by
      intro u v huv
      by_cases hu : u ∈ subB
      · have hv := haux huv hu; simp only [f1, if_pos hu]; exact hv.symm
      · by_cases hv : v ∈ subB
        · have hu' := haux huv.symm hv; simp only [f1, if_pos hv]; exact hu'
        · simp only [f1, if_neg hu, if_neg hv]; exact c.valid huv
    intro v u hvu hv
    have hu_notB : u ∉ subB := fun h => hindB v hv u h hvu
    have hvW := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hvR := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hvB := (Finset.mem_filter.mp hv).2
    simp only [f1, if_neg hu_notB]
    by_cases huW : u ∈ W
    · exact hcleanA u huW (Finset.mem_filter.mp (hmem_A_of_B hvu hvB huW)).2
    · rw [hext_nonR v hvW hvR u huW hvu]; decide
  let c1 : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f1 (fun h => hf1 h)
  -- Step 2: subA -> swap12 (c2 u)
  let f2 : Fin n → Fin 4 := fun x => if x ∈ subA then swap12 (c2 x) else f1 x
  have hf2 : ∀ {u v : Fin n}, G.Adj u v → f2 u ≠ f2 v := by
    suffices haux : ∀ {u v : Fin n}, G.Adj u v → u ∈ subA → swap12 (c2 u) ≠ f2 v by
      intro u v huv
      by_cases hu : u ∈ subA
      · simp only [f2, if_pos hu]; exact haux huv hu
      · by_cases hv : v ∈ subA
        · simp only [f2, if_pos hv]; exact (haux huv.symm hv).symm
        · simp only [f2, if_neg hu, if_neg hv]; exact hf1 huv
    intro u v huv hu
    have hv_notA : v ∉ subA := fun h => hindA u hu v h huv
    have huW := (Finset.mem_filter.mp hu).1
    have huR := hA_notR u hu
    have hsp := swap12_props (hc2_12 u huW)
    simp only [f2, if_neg hv_notA]
    by_cases hvW : v ∈ W
    · rcases hmem_other_side huv hu hvW with hvB | hvR
      · simp only [f1, if_pos hvB]; exact hsp.2.2.2
      · have hv_notB : v ∉ subB := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hvR
        simp only [f1, if_neg hv_notB]
        have hcv_eq : c v = swap12 (c2 v) :=
          (swap12_eq_of_ne (hc2_12 v hvW) (hR_flip v hvR).1 (hR_flip v hvR).2.symm).symm
        have hsu_eq : swap12 (c2 u) = c2 v :=
          swap12_eq_of_ne (hc2_12 u huW) (hc2_12 v hvW) (c2.valid huv)
        rw [hsu_eq, hcv_eq]
        exact (swap12_props (hc2_12 v hvW)).2.1.symm
    · have hv_notB : v ∉ subB := fun h => hvW (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      simp only [f1, if_neg hv_notB, hext_nonR u huW huR v hvW huv]
      exact hsp.2.2.1
  let c2_step : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f2 (fun h => hf2 h)
  -- Step 3: subB -> swap12 (c2 v)
  let f3 : Fin n → Fin 4 := fun x => if x ∈ subB then swap12 (c2 x) else f2 x
  have hf3 : ∀ {u v : Fin n}, G.Adj u v → f3 u ≠ f3 v := by
    suffices haux : ∀ {v u : Fin n}, G.Adj v u → v ∈ subB → swap12 (c2 v) ≠ f3 u by
      intro u v huv
      by_cases hu : u ∈ subB
      · simp only [f3, if_pos hu]; exact haux huv hu
      · by_cases hv : v ∈ subB
        · simp only [f3, if_pos hv]; exact (haux huv.symm hv).symm
        · simp only [f3, if_neg hu, if_neg hv]; exact hf2 huv
    intro v u hvu hv
    have hu_notB : u ∉ subB := fun h => hindB v hv u h hvu
    have hvW := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hvR := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hvB := (Finset.mem_filter.mp hv).2
    have hsp := swap12_props (hc2_12 v hvW)
    simp only [f3, if_neg hu_notB]
    by_cases huW : u ∈ W
    · have huA := hmem_A_of_B hvu hvB huW
      simp only [f2, if_pos huA]
      rw [swap12_eq_of_ne (hc2_12 v hvW) (hc2_12 u huW) (c2.valid hvu),
          swap12_eq_of_ne (hc2_12 u huW) (hc2_12 v hvW) (c2.valid hvu.symm)]
      exact c2.valid hvu.symm
    · have hu_notA : u ∉ subA := fun h => huW (Finset.mem_filter.mp h).1
      simp only [f2, f1, if_neg hu_notA, if_neg hu_notB, hext_nonR v hvW hvR u huW hvu]
      exact hsp.2.2.1
  let c3_step : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f3 (fun h => hf3 h)
  -- Step 4: subA -> 3
  let f4 : Fin n → Fin 4 := fun x => if x ∈ subA then 3 else f3 x
  have hf4 : ∀ {u v : Fin n}, G.Adj u v → f4 u ≠ f4 v := by
    suffices haux : ∀ {u v : Fin n}, G.Adj u v → u ∈ subA → f4 v ≠ 3 by
      intro u v huv
      by_cases hu : u ∈ subA
      · simp only [f4, if_pos hu]; exact (haux huv hu).symm
      · by_cases hv : v ∈ subA
        · simp only [f4, if_pos hv]; exact haux huv.symm hv
        · simp only [f4, if_neg hu, if_neg hv]; exact hf3 huv
    intro u v huv hu
    have hv_notA : v ∉ subA := fun h => hindA u hu v h huv
    have huW := (Finset.mem_filter.mp hu).1
    have huR := hA_notR u hu
    simp only [f4, if_neg hv_notA]
    by_cases hvW : v ∈ W
    · rcases hmem_other_side huv hu hvW with hvB | hvR
      · simp only [f3, if_pos hvB]; exact (swap12_props (hc2_12 v hvW)).2.2.2
      · have hv_notB : v ∉ subB := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hvR
        simp only [f3, f2, f1, if_neg hv_notB, if_neg hv_notA]
        rcases (hR_flip v hvR).1 with h | h <;> rw [h] <;> decide
    · have hv_notB : v ∉ subB := fun h => hvW (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      simp only [f3, f2, f1, if_neg hv_notB, if_neg hv_notA, hext_nonR u huW huR v hvW huv]
      decide
  let c4_step : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f4 (fun h => hf4 h)
  -- Step 5: R -> c2
  let f5 : Fin n → Fin 4 := fun x => if x ∈ R then c2 x else f4 x
  have hf5 : ∀ {u v : Fin n}, G.Adj u v → f5 u ≠ f5 v := by
    suffices haux : ∀ {r u : Fin n}, G.Adj r u → r ∈ R → c2 r ≠ f5 u by
      intro u v huv
      by_cases hu : u ∈ R
      · simp only [f5, if_pos hu]; exact haux huv hu
      · by_cases hv : v ∈ R
        · simp only [f5, if_pos hv]; exact (haux huv.symm hv).symm
        · simp only [f5, if_neg hu, if_neg hv]; exact hf4 huv
    intro r u hru hr
    have hu_notR : u ∉ R := fun h => hindR r hr u h hru
    simp only [f5, if_neg hu_notR]
    by_cases huW : u ∈ W
    · have huA := hmem_A_of_B hru (hRB r hr) huW
      simp only [f4, if_pos huA]
      rcases hc2_12 r (hRW hr) with h | h <;> rw [h] <;> decide
    · have hu_notA : u ∉ subA := fun h => huW (Finset.mem_filter.mp h).1
      have hu_notB : u ∉ subB := fun h => huW (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      simp only [f4, f3, f2, f1, if_neg hu_notA, if_neg hu_notB]
      rcases hext_R r hr u huW hru with h0 | h3
      · rw [h0]; rcases hc2_12 r (hRW hr) with h | h <;> rw [h] <;> decide
      · rw [h3]; rcases hc2_12 r (hRW hr) with h | h <;> rw [h] <;> decide
  let c5_step : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f5 (fun h => hf5 h)
  -- Step 6: subB -> c2
  let f6 : Fin n → Fin 4 := fun x => if x ∈ subB then c2 x else f5 x
  have hf6 : ∀ {u v : Fin n}, G.Adj u v → f6 u ≠ f6 v := by
    suffices haux : ∀ {v u : Fin n}, G.Adj v u → v ∈ subB → c2 v ≠ f6 u by
      intro u v huv
      by_cases hu : u ∈ subB
      · simp only [f6, if_pos hu]; exact haux huv hu
      · by_cases hv : v ∈ subB
        · simp only [f6, if_pos hv]; exact (haux huv.symm hv).symm
        · simp only [f6, if_neg hu, if_neg hv]; exact hf5 huv
    intro v u hvu hv
    have hu_notB : u ∉ subB := fun h => hindB v hv u h hvu
    have hvW := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
    have hvR := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    have hvB := (Finset.mem_filter.mp hv).2
    simp only [f6, if_neg hu_notB]
    by_cases huW : u ∈ W
    · have huA := hmem_A_of_B hvu hvB huW
      have hu_notR := hA_notR u huA
      simp only [f5, f4, if_neg hu_notR, if_pos huA]
      rcases hc2_12 v hvW with h | h <;> rw [h] <;> decide
    · have hu_notR : u ∉ R := fun h => huW (hRW h)
      have hu_notA : u ∉ subA := fun h => huW (Finset.mem_filter.mp h).1
      simp only [f5, f4, f3, f2, f1, if_neg hu_notR, if_neg hu_notA, if_neg hu_notB,
        hext_nonR v hvW hvR u huW hvu]
      rcases hc2_12 v hvW with h | h <;> rw [h] <;> decide
  let c6_step : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f6 (fun h => hf6 h)
  -- Step 7: subA -> c2
  let f7 : Fin n → Fin 4 := fun x => if x ∈ subA then c2 x else f6 x
  have hf7 : ∀ {u v : Fin n}, G.Adj u v → f7 u ≠ f7 v := by
    suffices haux : ∀ {u v : Fin n}, G.Adj u v → u ∈ subA → c2 u ≠ f7 v by
      intro u v huv
      by_cases hu : u ∈ subA
      · simp only [f7, if_pos hu]; exact haux huv hu
      · by_cases hv : v ∈ subA
        · simp only [f7, if_pos hv]; exact (haux huv.symm hv).symm
        · simp only [f7, if_neg hu, if_neg hv]; exact hf6 huv
    intro u v huv hu
    have hv_notA : v ∉ subA := fun h => hindA u hu v h huv
    have huW := (Finset.mem_filter.mp hu).1
    have huR := hA_notR u hu
    simp only [f7, if_neg hv_notA]
    by_cases hvW : v ∈ W
    · rcases hmem_other_side huv hu hvW with hvB | hvR
      · simp only [f6, if_pos hvB]; exact c2.valid huv
      · have hv_notB : v ∉ subB := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hvR
        simp only [f6, f5, if_neg hv_notB, if_pos hvR]; exact c2.valid huv
    · have hv_notB : v ∉ subB := fun h => hvW (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      have hv_notR : v ∉ R := fun h => hvW (hRW h)
      simp only [f6, f5, f4, f3, f2, f1, if_neg hv_notB, if_neg hv_notR, if_neg hv_notA,
        hext_nonR u huW huR v hvW huv]
      rcases hc2_12 u huW with h | h <;> rw [h] <;> decide
  let c7_step : G.Coloring (Fin 4) := SimpleGraph.Coloring.mk f7 (fun h => hf7 h)
  obtain ⟨p1, hp1⟩ := recolor_indep c c1 subB (fun x hx => by show f1 x = c x; simp [f1, hx]) hindB
  obtain ⟨p2, hp2⟩ := recolor_indep c1 c2_step subA (fun x hx => by show f2 x = f1 x; simp [f2, hx]) hindA
  obtain ⟨p3, hp3⟩ := recolor_indep c2_step c3_step subB (fun x hx => by show f3 x = f2 x; simp [f3, hx]) hindB
  obtain ⟨p4, hp4⟩ := recolor_indep c3_step c4_step subA (fun x hx => by show f4 x = f3 x; simp [f4, hx]) hindA
  obtain ⟨p5, hp5⟩ := recolor_indep c4_step c5_step R (fun x hx => by show f5 x = f4 x; simp [f5, hx]) hindR
  obtain ⟨p6, hp6⟩ := recolor_indep c5_step c6_step subB (fun x hx => by show f6 x = f5 x; simp [f6, hx]) hindB
  obtain ⟨p7, hp7⟩ := recolor_indep c6_step c7_step subA (fun x hx => by show f7 x = f6 x; simp [f7, hx]) hindA
  refine ⟨c7_step, (((((p1.append p2).append p3).append p4).append p5).append p6).append p7, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_append]; omega
  · intro x hx
    show f7 x = c2 x
    by_cases hA : x ∈ subA
    · simp [f7, hA]
    · by_cases hB : x ∈ subB
      · simp [f7, f6, hA, hB]
      · have hR : x ∈ R := by
          by_contra hR
          by_cases hs : side x = sA
          · exact hA (Finset.mem_filter.mpr ⟨hx, hs⟩)
          · exact hB (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hR⟩, hs⟩)
        simp [f7, f6, f5, hA, hB, hR]
  · intro x hx
    show f7 x = c x
    have hA : x ∉ subA := fun h => hx (Finset.mem_filter.mp h).1
    have hB : x ∉ subB := fun h => hx (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
    have hR : x ∉ R := fun h => hx (hRW h)
    simp [f7, f6, f5, f4, f3, f2, f1, hA, hB, hR]

-- Part 2 helper B: recolor a union of B-rooted subtrees whose roots have parent at color 3
-- in <= 3 * W.card steps
private lemma recolor_B_forest_parent3 {n : ℕ} (G : SimpleGraph (Fin n))
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (sA : Bool) (c c2 : G.Coloring (Fin 4)) (W R : Finset (Fin n)) (rW : Fin n → Fin n)
    (hRW : R ⊆ W)
    (hRB : ∀ r ∈ R, side r ≠ sA)
    (hrW_root : ∀ r ∈ R, rW r = r)
    (hrW_adj : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → rW x = rW y)
    (hc2_12 : ∀ x ∈ W, c2 x = 1 ∨ c2 x = 2)
    (hcleanA : ∀ u ∈ W, side u = sA → c u ≠ 3)
    (hR_12 : ∀ r ∈ R, c r = 1 ∨ c r = 2)
    (hext_nonR : ∀ x ∈ W, x ∉ R → ∀ y, y ∉ W → G.Adj x y → c y = 0)
    (hext_R : ∀ r ∈ R, ∀ y, y ∉ W → G.Adj r y → c y = 0 ∨ c y = 3) :
    ∃ (c' : G.Coloring (Fin 4)) (p : (recoloringGraph G 4).Walk c c'),
      p.length ≤ 3 * W.card ∧
      (∀ x ∈ W, c' x = c2 x) ∧ (∀ x, x ∉ W → c' x = c x) := by
  classical
  let Weq := W.filter (fun x => c (rW x) = c2 (rW x))
  let Wne := W.filter (fun x => c (rW x) ≠ c2 (rW x))
  have hdisj_en : Disjoint Weq Wne := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion_en : Weq ∪ Wne = W := by
    ext x; simp only [Weq, Wne, Finset.mem_union, Finset.mem_filter]
    by_cases h : c (rW x) = c2 (rW x) <;> simp [h]
  have hcard_en : Weq.card + Wne.card = W.card := by
    rw [← Finset.card_union_of_disjoint hdisj_en, hunion_en]
  -- Phase 1: Weq \ R via recolor_cleanA_forest
  let W1 := Weq \ R
  have hW1_sub : W1 ⊆ Weq := Finset.sdiff_subset
  obtain ⟨c_eq, p_eq, hp_eq, hc_eq_in, hc_eq_out⟩ := recolor_cleanA_forest G side hbip sA c c2 W1
    (fun x hx => hc2_12 x (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)
    (fun u hu huA => hcleanA u (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1 huA)
    (fun v hv hvB u hu1 hvu => by
      have hvWeq := (Finset.mem_sdiff.mp hv).1
      have hvR := (Finset.mem_sdiff.mp hv).2
      have hvW := (Finset.mem_filter.mp hvWeq).1
      have huA : side u = sA := by
        have := hbip hvu
        cases hsu : side u <;> cases hsv : side v <;> cases hsA : sA <;> simp_all
      by_cases huW : u ∈ W
      · have huR : u ∉ R := fun h => hRB u h huA
        have hr_eq := hrW_adj v hvW u huW hvu
        have huWeq : u ∈ Weq := Finset.mem_filter.mpr ⟨huW, by rw [← hr_eq]; exact (Finset.mem_filter.mp hvWeq).2⟩
        exact (hu1 (Finset.mem_sdiff.mpr ⟨huWeq, huR⟩)).elim
      · have h0 := hext_nonR v hvW hvR u huW hvu
        refine ⟨by rw [h0]; decide, ?_⟩
        rw [h0]
        rcases hc2_12 v hvW with h | h <;> rw [h] <;> decide)
    (fun u hu huA v hv1 huv => by
      have huWeq := (Finset.mem_sdiff.mp hu).1
      have huR := (Finset.mem_sdiff.mp hu).2
      have huW := (Finset.mem_filter.mp huWeq).1
      by_cases hvW : v ∈ W
      · have hr_eq := hrW_adj u huW v hvW huv
        have hvWeq : v ∈ Weq := Finset.mem_filter.mpr ⟨hvW, by rw [← hr_eq]; exact (Finset.mem_filter.mp huWeq).2⟩
        have hvR : v ∈ R := by
          by_contra hvR
          exact hv1 (Finset.mem_sdiff.mpr ⟨hvWeq, hvR⟩)
        have hcv : c v = c2 v := by
          have := (Finset.mem_filter.mp hvWeq).2
          rwa [hrW_root v hvR] at this
        rw [hcv]
        exact c2.valid huv.symm
      · have h0 := hext_nonR u huW huR v hvW huv
        rw [h0]
        rcases hc2_12 u huW with h | h <;> rw [h] <;> decide)
  -- Phase 2: Wne via recolor_B_forest_parent3_flip
  let Rne := R.filter (fun r => c r ≠ c2 r)
  have hW1_disj_Wne : Disjoint W1 Wne := Finset.disjoint_of_subset_left hW1_sub hdisj_en
  have hceq_Wne : ∀ x ∈ Wne, c_eq x = c x := fun x hx =>
    hc_eq_out x (Finset.disjoint_right.mp hW1_disj_Wne hx)
  have hRne_sub : Rne ⊆ Wne := fun r hr => by
    have hrR := (Finset.mem_filter.mp hr).1
    have hrne := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨hRW hrR, by rwa [hrW_root r hrR]⟩
  obtain ⟨c_fin, p_ne, hp_ne, hc_fin_in, hc_fin_out⟩ := recolor_B_forest_parent3_flip G side hbip sA
    c_eq c2 Wne Rne hRne_sub
    (fun r hr => hRB r (Finset.mem_filter.mp hr).1)
    (fun x hx => hc2_12 x (Finset.mem_filter.mp hx).1)
    (fun u hu huA => by rw [hceq_Wne u hu]; exact hcleanA u (Finset.mem_filter.mp hu).1 huA)
    (fun r hr => by
      have hrWne := hRne_sub hr
      rw [hceq_Wne r hrWne]
      exact ⟨hR_12 r (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩)
    (fun x hx hxR y hyWne hxy => by
      have hxW := (Finset.mem_filter.mp hx).1
      have hx_notR : x ∉ R := fun hR => by
        have hne : c x ≠ c2 x := by
          have := (Finset.mem_filter.mp hx).2
          rwa [hrW_root x hR] at this
        exact hxR (Finset.mem_filter.mpr ⟨hR, hne⟩)
      have hy_notW : y ∉ W := fun hyW => by
        have hr_eq := hrW_adj x hxW y hyW hxy
        exact hyWne (Finset.mem_filter.mpr ⟨hyW, by rw [← hr_eq]; exact (Finset.mem_filter.mp hx).2⟩)
      have hy_notW1 : y ∉ W1 := fun h => hy_notW (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
      rw [hc_eq_out y hy_notW1]
      exact hext_nonR x hxW hx_notR y hy_notW hxy)
    (fun r hr y hyWne hry => by
      have hrR := (Finset.mem_filter.mp hr).1
      have hy_notW : y ∉ W := fun hyW => by
        have hr_eq := hrW_adj r (hRW hrR) y hyW hry
        have hrne := (Finset.mem_filter.mp hr).2
        rw [hrW_root r hrR] at hr_eq
        exact hyWne (Finset.mem_filter.mpr ⟨hyW, by rw [← hr_eq]; exact hrne⟩)
      have hy_notW1 : y ∉ W1 := fun h => hy_notW (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
      rw [hc_eq_out y hy_notW1]
      exact hext_R r hrR y hy_notW hry)
  refine ⟨c_fin, p_eq.append p_ne, ?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.length_append]
    have hW1_le : W1.card ≤ Weq.card := Finset.card_le_card hW1_sub
    omega
  · intro x hx
    by_cases hxne : x ∈ Wne
    · exact hc_fin_in x hxne
    · rw [hc_fin_out x hxne]
      have hxeq : x ∈ Weq := by
        rw [← hunion_en] at hx
        exact (Finset.mem_union.mp hx).resolve_right hxne
      by_cases hxR : x ∈ R
      · have hx1 : x ∉ W1 := fun h => (Finset.mem_sdiff.mp h).2 hxR
        rw [hc_eq_out x hx1]
        have := (Finset.mem_filter.mp hxeq).2
        rwa [hrW_root x hxR] at this
      · exact hc_eq_in x (Finset.mem_sdiff.mpr ⟨hxeq, hxR⟩)
  · intro x hx
    have hxne : x ∉ Wne := fun h => hx (Finset.mem_filter.mp h).1
    have hx1 : x ∉ W1 := fun h => hx (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    rw [hc_fin_out x hxne, hc_eq_out x hx1]

-- General helper for iterating a strictly-increasing parent pointer on Fin n
private lemma iter_parent_props {n : ℕ} (step : Fin n → Fin n)
    (hinc : ∀ x, x ≤ step x) :
    let root := step^[n]
    (∀ x, x ≤ root x) ∧
    (∀ x, step (root x) = root x) ∧
    (∀ x, root (step x) = root x) := by
  intro root
  have hiter_le : ∀ (k : ℕ) (x : Fin n), x ≤ step^[k] x := by
    intro k
    induction k with
    | zero => intro x; exact le_rfl
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply']
      exact (ih x).trans (hinc _)
  have hiter_fix : ∀ (m : ℕ) (x : Fin n), n - x.val ≤ m → step (step^[m] x) = step^[m] x := by
    intro m
    induction m with
    | zero => intro x hm; have := x.isLt; omega
    | succ m ih =>
      intro x hm
      by_cases hs : step x = x
      · rw [Function.iterate_fixed hs, hs]
      · have hlt : x.val < (step x).val := lt_of_le_of_ne (hinc x) (fun h => hs (Fin.ext h.symm))
        rw [Function.iterate_succ_apply]
        exact ih (step x) (by omega)
  refine ⟨hiter_le n, fun x => hiter_fix n x (Nat.sub_le n x.val), fun x => ?_⟩
  dsimp only [root]
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  exact hiter_fix n x (Nat.sub_le n x.val)

-- Part 2: transforms c1d to c2 in <= 3 * (t + 1) steps
private lemma stage_part2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n)
    (c1d : G.Coloring (Fin 4))
    (hgt_eq : ∀ x : Fin n, t < x.val → c1d x = phiCol G hdeg a (t + 1) x)
    (hzero : ∀ x : Fin n, x.val ≤ t → (c1d x = 0 ↔ phiCol G hdeg a (t + 1) x = 0))
    (hno3A : ∀ u : Fin n, u.val < t → side u = side ⟨t, ht⟩ → phiCol G hdeg a (t + 1) u ≠ 0 → c1d u ≠ 3) :
    ∃ p : (recoloringGraph G 4).Walk c1d (phiCol G hdeg a (t + 1)), p.length ≤ 3 * (t + 1) := by
  classical
  let sA := side ⟨t, ht⟩
  let c2 := phiCol G hdeg a (t + 1)
  let U : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val ≤ t ∧ c2 x ≠ 0)
  have hc2_12 : ∀ x ∈ U, c2 x = 1 ∨ c2 x = 2 := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hne3 : c2 x ≠ 3 := (phiFun_lt_props G hdeg a (t + 1) (Nat.lt_succ_of_le hx'.1)).2
    have hne0 : c2 x ≠ 0 := hx'.2
    exact fin4_one_or_two hne0 hne3
  have hc1d_c2_eq_gt : ∀ x : Fin n, t < x.val → c1d x = c2 x := hgt_eq
  have hzero_all : ∀ x : Fin n, c1d x = 0 ↔ c2 x = 0 := by
    intro x
    by_cases hxt : x.val ≤ t
    · exact hzero x hxt
    · rw [hc1d_c2_eq_gt x (by omega)]
  -- Every x in U has a later 0-neighbor under c2, hence at most 1 later neighbor with c2 != 0
  have hU_has_zero : ∀ x ∈ U, ∃ w0 : Fin n, x < w0 ∧ G.Adj x w0 ∧ c2 w0 = 0 := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have hne0 : phiFun G a (t + 1) x ≠ 0 := hx'.2
    rw [phiFun_lt G a (t + 1) (Nat.lt_succ_of_le hx'.1)] at hne0
    by_contra hnone
    exact hne0 (mex4_eq_zero_iff.mpr hnone)
  have hU_later_uniq : ∀ x ∈ U, ∀ y₁ y₂ : Fin n,
      x < y₁ → G.Adj x y₁ → c2 y₁ ≠ 0 →
      x < y₂ → G.Adj x y₂ → c2 y₂ ≠ 0 → y₁ = y₂ := by
    intro x hx y₁ y₂ h1 ha1 hc1 h2 ha2 hc2
    obtain ⟨w0, hw0lt, hw0adj, hw0⟩ := hU_has_zero x hx
    have hne1 : w0 ≠ y₁ := fun h => hc1 (h ▸ hw0)
    rcases later_neighbor_unique_of_two G hdeg ⟨hw0lt, hw0adj⟩ ⟨h1, ha1⟩ ⟨h2, ha2⟩ hne1 with rfl | rfl
    · exact absurd hw0 hc2
    · rfl
  -- Parent pointer on U
  let stepU (x : Fin n) : Fin n :=
    if h : x ∈ U ∧ ∃ j : Fin n, x < j ∧ j ∈ U ∧ G.Adj x j then Classical.choose h.2 else x
  have hstepU_inc : ∀ x, x ≤ stepU x := by
    intro x; dsimp only [stepU]
    split_ifs with h
    · exact (Classical.choose_spec h.2).1.le
    · exact le_rfl
  have hstepU_mem : ∀ x ∈ U, stepU x ∈ U := by
    intro x hx; dsimp only [stepU]
    split_ifs with h
    · exact (Classical.choose_spec h.2).2.1
    · exact hx
  have hstepU_eq : ∀ {x j : Fin n}, x ∈ U → j ∈ U → x < j → G.Adj x j → stepU x = j := by
    intro x j hx hj hxj hadj
    have hcond : x ∈ U ∧ ∃ k : Fin n, x < k ∧ k ∈ U ∧ G.Adj x k := ⟨hx, j, hxj, hj, hadj⟩
    have hdef : stepU x = Classical.choose hcond.2 := dif_pos hcond
    rw [hdef]
    have hsp := Classical.choose_spec hcond.2
    exact hU_later_uniq x hx _ j hsp.1 hsp.2.2 (Finset.mem_filter.mp hsp.2.1).2.2
      hxj hadj (Finset.mem_filter.mp hj).2.2
  have hstepU_adj_of_ne : ∀ {x : Fin n}, stepU x ≠ x → x < stepU x ∧ stepU x ∈ U ∧ G.Adj x (stepU x) := by
    intro x hne
    dsimp only [stepU] at hne ⊢
    split_ifs at hne ⊢ with h
    · exact Classical.choose_spec h.2
    · exact (hne rfl).elim
  let rootU : Fin n → Fin n := stepU^[n]
  obtain ⟨hrootU_le, hrootU_fix, hrootU_step⟩ := iter_parent_props stepU hstepU_inc
  have hrootU_mem : ∀ x ∈ U, rootU x ∈ U := by
    have haux : ∀ k x, x ∈ U → stepU^[k] x ∈ U := by
      intro k; induction k with
      | zero => intro x hx; exact hx
      | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hstepU_mem _ (ih x hx)
    exact haux n
  have hrootU_idem : ∀ x, rootU (rootU x) = rootU x := fun x => Function.iterate_fixed (hrootU_fix x) n
  have hrootU_adj : ∀ {x y : Fin n}, x ∈ U → y ∈ U → G.Adj x y → rootU x = rootU y := by
    intro x y hx hy hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact (hrootU_step x).symm.trans (congrArg rootU (hstepU_eq hx hy hlt hxy))
    · rfl
    · exact (congrArg rootU (hstepU_eq hy hx hgt hxy.symm)).symm.trans (hrootU_step y)
  -- Non-root in U has NO external non-zero neighbor
  have hnonroot_ext : ∀ {x y : Fin n}, x ∈ U → rootU x ≠ x → y ∉ U → G.Adj x y → c1d y = 0 := by
    intro x y hx hnr hyU hxy
    by_contra hy0
    have hyc2 : c2 y ≠ 0 := fun h => hy0 ((hzero_all y).mpr h)
    have hstep_ne : stepU x ≠ x := fun h => hnr (Function.iterate_fixed h n)
    obtain ⟨hs_lt, hs_U, hs_adj⟩ := hstepU_adj_of_ne hstep_ne
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hy_eq := hU_later_uniq x hx (stepU x) y hs_lt hs_adj (Finset.mem_filter.mp hs_U).2.2 hlt hxy hyc2
      exact hyU (hy_eq ▸ hs_U)
    · exact G.ne_of_adj hxy rfl
    · have hyt : y.val ≤ t := by
        have hxle := (Finset.mem_filter.mp hx).2.1
        have : y.val < x.val := hgt
        omega
      exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt, hyc2⟩)
  -- Root in U: any external non-zero neighbor has > t and is unique
  have hroot_ext : ∀ {r y : Fin n}, r ∈ U → rootU r = r → y ∉ U → G.Adj r y → c1d y ≠ 0 →
      t < y.val ∧ c1d y = c2 y := by
    intro r y hr hrr hyU hry hy0
    have hyc2 : c2 y ≠ 0 := fun h => hy0 ((hzero_all y).mpr h)
    have hyt : t < y.val := by
      by_contra hle
      exact hyU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hyc2⟩)
    exact ⟨hyt, hc1d_c2_eq_gt y hyt⟩
  have hroot_ext_uniq : ∀ {r y₁ y₂ : Fin n}, r ∈ U → rootU r = r →
      y₁ ∉ U → G.Adj r y₁ → c1d y₁ ≠ 0 →
      y₂ ∉ U → G.Adj r y₂ → c1d y₂ ≠ 0 → y₁ = y₂ := by
    intro r y₁ y₂ hr hrr hy1U ha1 hc1 hy2U ha2 hc2
    have h1 := hroot_ext hr hrr hy1U ha1 hc1
    have h2 := hroot_ext hr hrr hy2U ha2 hc2
    have hrt := (Finset.mem_filter.mp hr).2.1
    exact hU_later_uniq r hr y₁ y₂ (Fin.mk_lt_mk.mpr (by omega)) ha1 (by rw [← h1.2]; exact hc1)
      (Fin.mk_lt_mk.mpr (by omega)) ha2 (by rw [← h2.2]; exact hc2)
  -- Partition U into U_hardA, U_hardB, U_easy
  let U_hardA := U.filter (fun x => side (rootU x) = sA ∧ c1d (rootU x) = 3)
  let U_hardB := U.filter (fun x => side (rootU x) ≠ sA ∧ ∃ w : Fin n, t < w.val ∧ G.Adj (rootU x) w ∧ c1d w = 3)
  let U_easy := (U \ U_hardA) \ U_hardB
  have hdisj_AB : Disjoint U_hardA U_hardB := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1 h1.1)
  have hU_card_sum : U_hardA.card + U_hardB.card + U_easy.card = U.card := by
    have hsub1 : U_hardA ⊆ U := Finset.filter_subset _ _
    have hsub2 : U_hardB ⊆ U := Finset.filter_subset _ _
    have hsub12 : U_hardA ∪ U_hardB ⊆ U := Finset.union_subset hsub1 hsub2
    have heq : U_easy = U \ (U_hardA ∪ U_hardB) := by
      ext x; simp only [U_easy, Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [← Finset.card_union_of_disjoint hdisj_AB, heq, add_comm, Finset.card_sdiff_add_card_eq_card hsub12]
  have hU_card_le : U.card ≤ t + 1 := by
    have hsub : U.image Fin.val ⊆ Finset.range (t + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2.1)
    calc U.card = (U.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (t + 1)).card := Finset.card_le_card hsub
      _ = t + 1 := Finset.card_range (t + 1)
  -- Step P2.1: U_easy via recolor_cleanA_forest
  obtain ⟨c_e, p_e, hp_e, hc_e_in, hc_e_out⟩ := recolor_cleanA_forest G side hbip sA c1d c2 U_easy
    (fun x hx => hc2_12 x (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1)
    (fun u hu huA => by
      have huU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
      have huNotHA := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2
      have hule := (Finset.mem_filter.mp huU).2.1
      by_cases hult : u.val < t
      · exact hno3A u hult huA (Finset.mem_filter.mp huU).2.2
      · intro hu3
        have hroot_u : rootU u = u := by
          have h1 := hrootU_le u
          have h2 := (Finset.mem_filter.mp (hrootU_mem u huU)).2.1
          exact Fin.ext (by have : u.val ≤ (rootU u).val := h1; omega)
        exact huNotHA (Finset.mem_filter.mpr ⟨huU, by rw [hroot_u]; exact ⟨huA, hu3⟩⟩))
    (fun v hv hvB u huNotEasy hvu => by
      have hvU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
      have hvNotHB := (Finset.mem_sdiff.mp hv).2
      by_cases hu0 : c1d u = 0
      · refine ⟨by rw [hu0]; decide, ?_⟩
        rw [hu0]; rcases hc2_12 v hvU with h | h <;> rw [h] <;> decide
      · have huNotU : u ∉ U := fun huU => by
          have hreq := hrootU_adj hvU huU hvu
          have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
          have huNotHA : u ∉ U_hardA := fun h => h1 (Finset.mem_filter.mpr ⟨hvU, by rw [hreq]; exact (Finset.mem_filter.mp h).2⟩)
          have huNotHB : u ∉ U_hardB := fun h => hvNotHB (Finset.mem_filter.mpr ⟨hvU, by rw [hreq]; exact (Finset.mem_filter.mp h).2⟩)
          exact huNotEasy (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨huU, huNotHA⟩, huNotHB⟩)
        have hvroot : rootU v = v := by
          by_contra hnr
          exact hu0 (hnonroot_ext hvU hnr huNotU hvu)
        obtain ⟨hut, hceq⟩ := hroot_ext hvU hvroot huNotU hvu hu0
        refine ⟨?_, by rw [hceq]; exact c2.valid hvu.symm⟩
        intro hu3
        exact hvNotHB (Finset.mem_filter.mpr ⟨hvU, by rw [hvroot]; exact ⟨hvB, u, hut, hvu, hu3⟩⟩))
    (fun u hu huA v hvNotEasy huv => by
      have huU := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
      by_cases hv0 : c1d v = 0
      · rw [hv0]; rcases hc2_12 u huU with h | h <;> rw [h] <;> decide
      · have hvNotU : v ∉ U := fun hvU => by
          have hreq := hrootU_adj huU hvU huv
          have h1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2
          have h2 := (Finset.mem_sdiff.mp hu).2
          have hvNotHA : v ∉ U_hardA := fun h => h1 (Finset.mem_filter.mpr ⟨huU, by rw [hreq]; exact (Finset.mem_filter.mp h).2⟩)
          have hvNotHB : v ∉ U_hardB := fun h => h2 (Finset.mem_filter.mpr ⟨huU, by rw [hreq]; exact (Finset.mem_filter.mp h).2⟩)
          exact hvNotEasy (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvU, hvNotHA⟩, hvNotHB⟩)
        have huroot : rootU u = u := by
          by_contra hnr
          exact hv0 (hnonroot_ext huU hnr hvNotU huv)
        obtain ⟨_, hceq⟩ := hroot_ext huU huroot hvNotU huv hv0
        rw [hceq]; exact c2.valid huv.symm)
  -- Step P2.2: U_hardB via recolor_B_forest_parent3
  have hdisj_eB : Disjoint U_easy U_hardB := Finset.disjoint_sdiff.symm
  have hce_HB : ∀ x ∈ U_hardB, c_e x = c1d x := fun x hx =>
    hc_e_out x (Finset.disjoint_right.mp hdisj_eB hx)
  let RB := U_hardB.filter (fun r => rootU r = r)
  obtain ⟨c_b, p_b, hp_b, hc_b_in, hc_b_out⟩ := recolor_B_forest_parent3 G side hbip sA
    c_e c2 U_hardB RB rootU
    (Finset.filter_subset _ _)
    (fun r hr => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.1
      rwa [(Finset.mem_filter.mp hr).2] at h1)
    (fun r hr => (Finset.mem_filter.mp hr).2)
    (fun x hx y hy hxy => hrootU_adj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
    (fun x hx => hc2_12 x (Finset.mem_filter.mp hx).1)
    (fun u hu huA => by
      rw [hce_HB u hu]
      have huU := (Finset.mem_filter.mp hu).1
      have hult : u.val < t := by
        by_contra hge
        have hueq : u = ⟨t, ht⟩ := Fin.ext (show u.val = t by have := (Finset.mem_filter.mp huU).2.1; omega)
        have hroot_u : rootU u = u := by
          have h1 := hrootU_le u
          have h2 := (Finset.mem_filter.mp (hrootU_mem u huU)).2.1
          exact Fin.ext (by have : u.val ≤ (rootU u).val := h1; omega)
        have hB := (Finset.mem_filter.mp hu).2.1
        rw [hroot_u, hueq] at hB
        exact hB rfl
      exact hno3A u hult huA (Finset.mem_filter.mp huU).2.2)
    (fun r hr => by
      have hrHB := (Finset.mem_filter.mp hr).1
      have hrr := (Finset.mem_filter.mp hr).2
      rw [hce_HB r hrHB]
      have hrU := (Finset.mem_filter.mp hrHB).1
      have hne0 : c1d r ≠ 0 := fun h0 => (Finset.mem_filter.mp hrU).2.2 ((hzero_all r).mp h0)
      rcases (Finset.mem_filter.mp hrHB).2.2 with ⟨w, _, hwadj, hw3⟩
      rw [hrr] at hwadj
      have hne3 : c1d r ≠ 3 := fun h3 => c1d.valid hwadj (h3.trans hw3.symm)
      exact fin4_one_or_two hne0 hne3)
    (fun x hx hxR y hyHB hxy => by
      have hxU := (Finset.mem_filter.mp hx).1
      have hnr : rootU x ≠ x := fun h => hxR (Finset.mem_filter.mpr ⟨hx, h⟩)
      have hyU : y ∉ U := fun hyU => by
        have hreq := hrootU_adj hxU hyU hxy
        exact hyHB (Finset.mem_filter.mpr ⟨hyU, by rw [← hreq]; exact (Finset.mem_filter.mp hx).2⟩)
      have hyEasy : y ∉ U_easy := fun h => hyU (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
      rw [hc_e_out y hyEasy]
      exact hnonroot_ext hxU hnr hyU hxy)
    (fun r hr y hyHB hry => by
      have hrHB := (Finset.mem_filter.mp hr).1
      have hrU := (Finset.mem_filter.mp hrHB).1
      have hrr := (Finset.mem_filter.mp hr).2
      have hyU : y ∉ U := fun hyU => by
        have hreq := hrootU_adj hrU hyU hry
        exact hyHB (Finset.mem_filter.mpr ⟨hyU, by rw [← hreq]; exact (Finset.mem_filter.mp hrHB).2⟩)
      have hyEasy : y ∉ U_easy := fun h => hyU (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
      rw [hc_e_out y hyEasy]
      by_cases hy0 : c1d y = 0
      · exact Or.inl hy0
      · right
        rcases (Finset.mem_filter.mp hrHB).2.2 with ⟨w, hwt, hwadj, hw3⟩
        rw [hrr] at hwadj
        have hwU : w ∉ U := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
        have hwne0 : c1d w ≠ 0 := by rw [hw3]; decide
        have hyw := hroot_ext_uniq hrU hrr hyU hry hy0 hwU hwadj hwne0
        rw [hyw]; exact hw3)
  -- Step P2.3: U_hardA (single tree rooted at ⟨t, ht⟩, if nonempty)
  have hdisj_eA : Disjoint U_easy U_hardA :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset Finset.disjoint_sdiff.symm
  have hcb_HA : ∀ x ∈ U_hardA, c_b x = c1d x := fun x hx => by
    rw [hc_b_out x (Finset.disjoint_left.mp hdisj_AB hx),
        hc_e_out x (Finset.disjoint_right.mp hdisj_eA hx)]
  by_cases hHA_empty : U_hardA = ∅
  · have hc_b_eq_c2 : c_b = c2 := by
      apply RelHom.ext; intro x
      by_cases hxU : x ∈ U
      · by_cases hxB : x ∈ U_hardB
        · exact hc_b_in x hxB
        · have hxA : x ∉ U_hardA := by rw [hHA_empty]; simp
          have hxE : x ∈ U_easy := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxU, hxA⟩, hxB⟩
          rw [hc_b_out x hxB, hc_e_in x hxE]
      · have hxB : x ∉ U_hardB := fun h => hxU (Finset.mem_filter.mp h).1
        have hxE : x ∉ U_easy := fun h => hxU (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
        rw [hc_b_out x hxB, hc_e_out x hxE]
        by_cases hxt : x.val ≤ t
        · have hc20 : c2 x = 0 := by
            by_contra hne
            exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt, hne⟩)
          rw [hc20]; exact (hzero_all x).mpr hc20
        · exact hc1d_c2_eq_gt x (by omega)
    refine ⟨(p_e.append p_b).copy rfl hc_b_eq_c2, ?_⟩
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append]
    omega
  · -- U_hardA is nonempty, so every x in U_hardA has rootU x = ⟨t, ht⟩
    have hHA_root : ∀ x ∈ U_hardA, rootU x = ⟨t, ht⟩ := by
      intro x hx
      have hrm := hrootU_mem x (Finset.mem_filter.mp hx).1
      have hre := (Finset.mem_filter.mp hx).2
      have hrle := (Finset.mem_filter.mp hrm).2.1
      by_contra hne
      have hrlt : (rootU x).val < t := lt_of_le_of_ne hrle (fun h => hne (Fin.ext h))
      exact hno3A (rootU x) hrlt hre.1 (Finset.mem_filter.mp hrm).2.2 hre.2
    obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hHA_empty
    have ht_in_HA : (⟨t, ht⟩ : Fin n) ∈ U_hardA := by
      have hrm := hrootU_mem x0 (Finset.mem_filter.mp hx0).1
      have hreq := hHA_root x0 hx0
      rw [hreq] at hrm
      exact Finset.mem_filter.mpr ⟨hrm, by rw [← hreq, hrootU_idem]; exact (Finset.mem_filter.mp hx0).2⟩
    have ht_c1d3 : c1d ⟨t, ht⟩ = 3 := by
      have := (Finset.mem_filter.mp ht_in_HA).2.2
      rwa [hHA_root ⟨t, ht⟩ ht_in_HA] at this
    let WA := U_hardA.erase ⟨t, ht⟩
    let RA := WA.filter (fun x => stepU x = ⟨t, ht⟩)
    let stepA (x : Fin n) : Fin n := if x ∈ WA ∧ stepU x ∈ WA then stepU x else x
    have hstepA_inc : ∀ x, x ≤ stepA x := by
      intro x; dsimp only [stepA]; split_ifs; exact hstepU_inc x; exact le_rfl
    let rootA : Fin n → Fin n := stepA^[n]
    obtain ⟨hrootA_le, hrootA_fix, hrootA_step⟩ := iter_parent_props stepA hstepA_inc
    have hstepA_mem : ∀ x ∈ WA, stepA x ∈ WA := by
      intro x hx; dsimp only [stepA]; split_ifs with h
      · exact h.2
      · exact hx
    have hrootA_mem_WA : ∀ x ∈ WA, rootA x ∈ WA := by
      have haux : ∀ k x, x ∈ WA → stepA^[k] x ∈ WA := by
        intro k; induction k with
        | zero => intro x hx; exact hx
        | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hstepA_mem _ (ih x hx)
      exact haux n
    have hstepU_of_WA : ∀ x ∈ WA, stepU x ∈ U_hardA ∧ stepU x ≠ x := by
      intro x hx
      have hxHA := Finset.mem_of_mem_erase hx
      have hxne : x ≠ ⟨t, ht⟩ := Finset.ne_of_mem_erase hx
      have hxU := (Finset.mem_filter.mp hxHA).1
      have hstU := hstepU_mem x hxU
      have hstHA : stepU x ∈ U_hardA :=
        Finset.mem_filter.mpr ⟨hstU, by dsimp only [rootU]; rw [hrootU_step]; exact (Finset.mem_filter.mp hxHA).2⟩
      have hstne : stepU x ≠ x := fun h => by
        have : rootU x = x := Function.iterate_fixed h n
        exact hxne (this.symm.trans (hHA_root x hxHA))
      exact ⟨hstHA, hstne⟩
    have hrootA_in_RA : ∀ x ∈ WA, rootA x ∈ RA := by
      intro x hx
      have hrWA := hrootA_mem_WA x hx
      have hfix : stepA (rootA x) = rootA x := hrootA_fix x
      have hst := hstepU_of_WA (rootA x) hrWA
      refine Finset.mem_filter.mpr ⟨hrWA, ?_⟩
      by_contra hne
      have hstWA : stepU (rootA x) ∈ WA := Finset.mem_erase.mpr ⟨hne, hst.1⟩
      have hstep_eq : stepA (rootA x) = stepU (rootA x) := if_pos ⟨hrWA, hstWA⟩
      rw [hstep_eq] at hfix
      exact hst.2 hfix
    have hrootA_of_RA : ∀ r ∈ RA, rootA r = r := by
      intro r hr
      have hrst := (Finset.mem_filter.mp hr).2
      have hnot : stepU r ∉ WA := by rw [hrst]; exact Finset.notMem_erase _ _
      have hfix : stepA r = r := if_neg (fun h => hnot h.2)
      exact Function.iterate_fixed hfix n
    have hrootA_adj : ∀ x ∈ WA, ∀ y ∈ WA, G.Adj x y → rootA x = rootA y := by
      intro x hx y hy hxy
      have hxU := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
      have hyU := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have hst := hstepU_eq hxU hyU hlt hxy
        have hstA : stepA x = y := by dsimp only [stepA]; rw [hst, if_pos ⟨hx, hy⟩]
        exact (hrootA_step x).symm.trans (congrArg rootA hstA)
      · rfl
      · have hst := hstepU_eq hyU hxU hgt hxy.symm
        have hstA : stepA y = x := by dsimp only [stepA]; rw [hst, if_pos ⟨hy, hx⟩]
        exact (congrArg rootA hstA).symm.trans (hrootA_step y)
    obtain ⟨c_wa, p_wa, hp_wa, hc_wa_in, hc_wa_out⟩ := recolor_B_forest_parent3 G side hbip sA
      c_b c2 WA RA rootA
      (Finset.filter_subset _ _)
      (fun r hr => by
        have hrWA := (Finset.mem_filter.mp hr).1
        have hrst := (Finset.mem_filter.mp hr).2
        have hne := (hstepU_of_WA r hrWA).2
        have hadj := (hstepU_adj_of_ne hne).2.2
        rw [hrst] at hadj
        exact hbip hadj)
      hrootA_of_RA hrootA_adj
      (fun x hx => hc2_12 x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1)
      (fun u hu huA => by
        have huHA := Finset.mem_of_mem_erase hu
        have huU := (Finset.mem_filter.mp huHA).1
        have hune := Finset.ne_of_mem_erase hu
        rw [hcb_HA u huHA]
        have hult : u.val < t := lt_of_le_of_ne (Finset.mem_filter.mp huU).2.1 (fun h => hune (Fin.ext h))
        exact hno3A u hult huA (Finset.mem_filter.mp huU).2.2)
      (fun r hr => by
        have hrWA := (Finset.mem_filter.mp hr).1
        have hrHA := Finset.mem_of_mem_erase hrWA
        have hrU := (Finset.mem_filter.mp hrHA).1
        have hrst := (Finset.mem_filter.mp hr).2
        have hadj := (hstepU_adj_of_ne (hstepU_of_WA r hrWA).2).2.2
        rw [hrst] at hadj
        rw [hcb_HA r hrHA]
        have hne0 : c1d r ≠ 0 := fun h0 => (Finset.mem_filter.mp hrU).2.2 ((hzero_all r).mp h0)
        have hne3 : c1d r ≠ 3 := fun h3 => c1d.valid hadj (h3.trans ht_c1d3.symm)
        exact fin4_one_or_two hne0 hne3)
      (fun x hx hxR y hyWA hxy => by
        have hxHA := Finset.mem_of_mem_erase hx
        have hxU := (Finset.mem_filter.mp hxHA).1
        have hxne := Finset.ne_of_mem_erase hx
        have hnr : rootU x ≠ x := fun h => hxne (h.symm.trans (hHA_root x hxHA))
        have hy_not_t : y ≠ ⟨t, ht⟩ := by
          intro hyt; subst hyt
          have hlt : x < ⟨t, ht⟩ := Fin.mk_lt_mk.mpr (lt_of_le_of_ne (Finset.mem_filter.mp hxU).2.1
            (fun h => hxne (Fin.ext h)))
          have hst := hstepU_eq hxU (Finset.mem_filter.mp ht_in_HA).1 hlt hxy
          exact hxR (Finset.mem_filter.mpr ⟨hx, hst⟩)
        have hyU : y ∉ U := fun hyU => by
          have hreq := hrootU_adj hxU hyU hxy
          have hyHA : y ∈ U_hardA := Finset.mem_filter.mpr ⟨hyU, by rw [← hreq]; exact (Finset.mem_filter.mp hxHA).2⟩
          exact hyWA (Finset.mem_erase.mpr ⟨hy_not_t, hyHA⟩)
        have hyB : y ∉ U_hardB := fun h => hyU (Finset.mem_filter.mp h).1
        have hyE : y ∉ U_easy := fun h => hyU (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
        rw [hc_b_out y hyB, hc_e_out y hyE]
        exact hnonroot_ext hxU hnr hyU hxy)
      (fun r hr y hyWA hry => by
        have hrWA := (Finset.mem_filter.mp hr).1
        have hrHA := Finset.mem_of_mem_erase hrWA
        have hrU := (Finset.mem_filter.mp hrHA).1
        have hrne := Finset.ne_of_mem_erase hrWA
        by_cases hyt : y = ⟨t, ht⟩
        · subst hyt
          right; rw [hcb_HA ⟨t, ht⟩ ht_in_HA]; exact ht_c1d3
        · have hnr : rootU r ≠ r := fun h => hrne (h.symm.trans (hHA_root r hrHA))
          have hyU : y ∉ U := fun hyU => by
            have hreq := hrootU_adj hrU hyU hry
            have hyHA : y ∈ U_hardA := Finset.mem_filter.mpr ⟨hyU, by rw [← hreq]; exact (Finset.mem_filter.mp hrHA).2⟩
            exact hyWA (Finset.mem_erase.mpr ⟨hyt, hyHA⟩)
          have hyB : y ∉ U_hardB := fun h => hyU (Finset.mem_filter.mp h).1
          have hyE : y ∉ U_easy := fun h => hyU (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
          rw [hc_b_out y hyB, hc_e_out y hyE]
          exact Or.inl (hnonroot_ext hrU hnr hyU hry))
    -- Finally move ⟨t, ht⟩ from 3 to c2 ⟨t, ht⟩ in <= 1 step!
    have hc_wa_eq_c2_except_t : ∀ x, x ≠ ⟨t, ht⟩ → c_wa x = c2 x := by
      intro x hxne
      by_cases hxU : x ∈ U
      · by_cases hxWA : x ∈ WA
        · exact hc_wa_in x hxWA
        · rw [hc_wa_out x hxWA]
          have hxHA : x ∉ U_hardA := fun h => hxWA (Finset.mem_erase.mpr ⟨hxne, h⟩)
          by_cases hxB : x ∈ U_hardB
          · exact hc_b_in x hxB
          · rw [hc_b_out x hxB]
            exact hc_e_in x (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxU, hxHA⟩, hxB⟩)
      · have hxWA : x ∉ WA := fun h => hxU (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        have hxB : x ∉ U_hardB := fun h => hxU (Finset.mem_filter.mp h).1
        have hxE : x ∉ U_easy := fun h => hxU (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
        rw [hc_wa_out x hxWA, hc_b_out x hxB, hc_e_out x hxE]
        by_cases hxt : x.val ≤ t
        · have hc20 : c2 x = 0 := by
            by_contra hne
            exact hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt, hne⟩)
          rw [hc20]; exact (hzero_all x).mpr hc20
        · exact hc1d_c2_eq_gt x (by omega)
    obtain ⟨p_t, hp_t⟩ := recolor_indep c_wa c2 {⟨t, ht⟩}
      (fun x hx => (hc_wa_eq_c2_except_t x (by simpa using hx)).symm)
      (fun x hx y hy hadj => by
        simp only [Finset.mem_singleton] at hx hy
        subst hx; subst hy; exact G.ne_of_adj hadj rfl)
    refine ⟨((p_e.append p_b).append p_wa).append p_t, ?_⟩
    simp only [SimpleGraph.Walk.length_append, Finset.card_singleton] at hp_t ⊢
    have hWA_card : WA.card + 1 = U_hardA.card := by
      dsimp only [WA]
      have hpos : 0 < U_hardA.card := Finset.card_pos.mpr ⟨⟨t, ht⟩, ht_in_HA⟩
      rw [Finset.card_erase_of_mem ht_in_HA]; omega
    omega

-- Full stage t: phiCol a t -> phiCol a (t + 1) in <= 5 * (t + 1) steps
private lemma stage_walk {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) (t : ℕ) (ht : t < n) :
    ∃ p : (recoloringGraph G 4).Walk (phiCol G hdeg a t) (phiCol G hdeg a (t + 1)),
      p.length ≤ 5 * (t + 1) := by
  obtain ⟨c1d, p1, hp1, _, hgt, hzero, hno3A⟩ := stage_part1 G hdeg side hbip a t ht
  have hgt' : ∀ x : Fin n, t < x.val → c1d x = phiCol G hdeg a (t + 1) x := by
    intro x hxt
    rw [hgt x hxt]
    show phiFun G a t x = phiFun G a (t + 1) x
    rw [phiFun_ge G a t (by omega), phiFun_ge G a (t + 1) (by omega)]
  obtain ⟨p2, hp2⟩ := stage_part2 G hdeg side hbip a t ht c1d hgt' hzero hno3A
  refine ⟨p1.append p2, ?_⟩
  rw [SimpleGraph.Walk.length_append]
  omega

-- Full sweep from a = phiCol a 0 to canonical coloring phiCol a n in <= 5 * n^2 steps
private lemma sweep_to_canonical {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card ≤ 2)
    (side : Fin n → Bool) (hbip : ∀ {u v}, G.Adj u v → side u ≠ side v)
    (a : G.Coloring (Fin 4)) :
    ∃ p : (recoloringGraph G 4).Walk a (phiCol G hdeg a n), p.length ≤ 5 * n ^ 2 := by
  have haux : ∀ k ≤ n, ∃ p : (recoloringGraph G 4).Walk (phiCol G hdeg a 0) (phiCol G hdeg a k),
      p.length ≤ 5 * k * n := by
    intro k
    induction k with
    | zero => intro _; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ k ih =>
      intro hkn
      obtain ⟨p1, hp1⟩ := ih (by omega)
      obtain ⟨p2, hp2⟩ := stage_walk G hdeg side hbip a k (by omega)
      refine ⟨p1.append p2, ?_⟩
      rw [SimpleGraph.Walk.length_append]
      have hkn' : k + 1 ≤ n := hkn
      have hmul : 5 * (k + 1) ≤ 5 * n := Nat.mul_le_mul_left 5 hkn'
      have hlin : 5 * k * n + 5 * n = 5 * (k + 1) * n := by ring
      omega
  obtain ⟨p, hp⟩ := haux n le_rfl
  have h0 : phiCol G hdeg a 0 = a := RelHom.ext (fun i => phiFun_ge G a 0 (Nat.zero_le _))
  refine ⟨p.copy h0 rfl, ?_⟩
  rw [SimpleGraph.Walk.length_copy]
  calc p.length ≤ 5 * n * n := hp
    _ = 5 * n ^ 2 := by ring

end OMA.P_wp_cereceda_bipartite_2deg

theorem OMA.solution : OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1.H1 := by
  classical
  refine ⟨10, by omega, ?_⟩
  intro n G hdeg hcol2 a b
  obtain ⟨e, he_deg⟩ := OMA.P_wp_cereceda_bipartite_2deg.exists_peeling_order2 n G hdeg
  let G' : SimpleGraph (Fin n) := G.comap e
  have hdeg' : ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j ∧ G'.Adj i j)).card ≤ 2 := he_deg
  obtain ⟨f2⟩ := hcol2
  let side : Fin n → Bool := fun i => decide (f2 (e i) = 0)
  have hbip : ∀ {u v : Fin n}, G'.Adj u v → side u ≠ side v := by
    intro u v huv heq
    have hne : f2 (e u) ≠ f2 (e v) := f2.valid huv
    dsimp only [side] at heq
    have hu2 := (f2 (e u)).isLt
    have hv2 := (f2 (e v)).isLt
    have hne_val : (f2 (e u)).val ≠ (f2 (e v)).val := fun h => hne (Fin.ext h)
    by_cases h0 : f2 (e u) = 0
    · rw [h0] at heq
      have hv0 : f2 (e v) = 0 := of_decide_eq_true (by simpa using heq.symm)
      exact hne (h0.trans hv0.symm)
    · rw [decide_eq_false h0] at heq
      have hv0 : f2 (e v) ≠ 0 := of_decide_eq_false heq.symm
      have hu1 : (f2 (e u)).val = 1 := by
        have : (f2 (e u)).val ≠ 0 := fun h => h0 (Fin.ext h)
        omega
      have hv1 : (f2 (e v)).val = 1 := by
        have : (f2 (e v)).val ≠ 0 := fun h => hv0 (Fin.ext h)
        omega
      omega
  let a' : G'.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun i => a (e i)) (fun h => a.valid h)
  let b' : G'.Coloring (Fin 4) := SimpleGraph.Coloring.mk (fun i => b (e i)) (fun h => b.valid h)
  obtain ⟨pa, hpa⟩ := OMA.P_wp_cereceda_bipartite_2deg.sweep_to_canonical G' hdeg' side hbip a'
  obtain ⟨pb, hpb⟩ := OMA.P_wp_cereceda_bipartite_2deg.sweep_to_canonical G' hdeg' side hbip b'
  have hcan_eq : OMA.P_wp_cereceda_bipartite_2deg.phiCol G' hdeg' a' n =
      OMA.P_wp_cereceda_bipartite_2deg.phiCol G' hdeg' b' n :=
    RelHom.ext (OMA.P_wp_cereceda_bipartite_2deg.phiFun_full_indep G' a' b')
  let p' : (OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr.recoloringGraph G' 4).Walk a' b' :=
    pa.append (pb.reverse.copy hcan_eq.symm rfl)
  obtain ⟨q, hq⟩ := OMA.P_wp_cereceda_bipartite_2deg.walk_transfer_equiv e p'
  let q_ab : (OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr.recoloringGraph G 4).Walk a b :=
    q.copy (RelHom.ext (fun x => by show a (e (e.symm x)) = a x; simp))
           (RelHom.ext (fun x => by show b (e (e.symm x)) = b x; simp))
  have hlen : q_ab.length ≤ 10 * n ^ 2 := by
    dsimp only [q_ab, p']
    rw [SimpleGraph.Walk.length_copy, hq, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse]
    omega
  exact le_trans (SimpleGraph.edist_le q_ab) (Nat.cast_le.mpr hlen)

