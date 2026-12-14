/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit e1a7424b39f7e3116755e4e9719efba11381fda3).
Proof from @shubhamphal (PR #185956, commit 9c2e330b103e529a566f9ff75c7205c0d934b47f).
Source: https://github.com/shubhamphal/open-math-agents/blob/9c2e330b103e529a566f9ff75c7205c0d934b47f/proofs/arxiv-2302.00343.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2302_00343

/-! ### Section 1: Partition subspaces, graphic hyperplanes, and quotient edge counts -/

private abbrev PFlat (K : Type) [Field K] (n : ℕ) := Submodule K (Fin n → K)
private abbrev PArr (K : Type) [Field K] (n : ℕ) := Finset (PFlat K n)

private def pInter {K : Type} [Field K] {n : ℕ} (A : PArr K n) : PFlat K n :=
  A.inf id

private lemma pInter_le {K : Type} [Field K] {n : ℕ} {A : PArr K n} {H : PFlat K n}
    (hH : H ∈ A) : pInter A ≤ H :=
  Finset.inf_le hH

private lemma le_pInter {K : Type} [Field K] {n : ℕ} {X : PFlat K n} {A : PArr K n}
    (h : ∀ H ∈ A, X ≤ H) : X ≤ pInter A :=
  Finset.le_inf h

private lemma pInter_mono {K : Type} [Field K] {n : ℕ} {A B : PArr K n}
    (h : B ⊆ A) : pInter A ≤ pInter B :=
  Finset.inf_mono h

private noncomputable def pRestrict {K : Type} [Field K] {n : ℕ}
    (A : PArr K n) (X : PFlat K n) : PArr K n := by
  classical
  exact (A.filter fun H => ¬ X ≤ H).image (fun H => X ⊓ H)

private noncomputable def pEarlier {K : Type} [Field K] {n m : ℕ}
    (blocks : Fin m → PArr K n) (i : Fin m) : PArr K n := by
  classical
  exact (Finset.univ.filter fun j => j < i).biUnion blocks

private def PIsMAT {K : Type} [Field K] {n m : ℕ}
    (A : PArr K n) (blocks : Fin m → PArr K n) : Prop :=
  (∀ i, (blocks i).Nonempty) ∧
  (∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) ∧
  (∀ H, H ∈ A ↔ ∃ i, H ∈ blocks i) ∧
  ∀ i,
    n - Module.finrank K (pInter (blocks i)) = (blocks i).card ∧
    (∃ x ∈ pInter (blocks i), ∀ H ∈ pEarlier blocks i, x ∉ H) ∧
    ∀ H ∈ blocks i, (pEarlier blocks i).card = (pRestrict (pEarlier blocks i) H).card + i.val

private noncomputable def pChar {K : Type} [Field K] {n : ℕ}
    (A : PArr K n) (X : PFlat K n) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (pRestrict A X).powerset,
    let Y : PFlat K n := X ⊓ pInter S
    Polynomial.monomial
      (Module.finrank K Y - Module.finrank K (pInter A))
      ((-1 : ℤ) ^ S.card)

private noncomputable def pMatExp {K : Type} [Field K] {n m : ℕ}
    (blocks : Fin m → PArr K n) (rank index : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => rank - index ≤ (blocks j).card).card

private def PFlagWith {K : Type} [Field K] {n : ℕ}
    (A : PArr K n) (e : ℕ → ℕ) : Prop :=
  let rank := n - Module.finrank K (pInter A)
  ∃ flag : Fin rank → PFlat K n, Monotone flag ∧
    ∀ i, (∃ B ⊆ A, pInter B = flag i) ∧
      Module.finrank K (flag i) - Module.finrank K (pInter A) = i.val + 1 ∧
      pChar A (flag i) =
        ∏ j ∈ Finset.range (i.val + 1),
          (Polynomial.X - Polynomial.C (e j : ℤ))

private noncomputable def rep {n : ℕ} (r : Fin n → Fin n → Prop)
    (hr : Equivalence r) (a : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (r a)).min' ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hr.refl a⟩⟩

private lemma rel_rep {n : ℕ} {r : Fin n → Fin n → Prop} (hr : Equivalence r) (a : Fin n) :
    r a (rep r hr a) := by
  classical
  have h := Finset.min'_mem (Finset.univ.filter (r a))
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hr.refl a⟩⟩
  exact (Finset.mem_filter.1 h).2

private lemma rep_le_of_rel {n : ℕ} {r : Fin n → Fin n → Prop} (hr : Equivalence r)
    {a b : Fin n} (h : r a b) : rep r hr a ≤ b := by
  classical
  exact Finset.min'_le (Finset.univ.filter (r a)) b
    (Finset.mem_filter.2 ⟨Finset.mem_univ b, h⟩)

private lemma rep_eq_of_rel {n : ℕ} {r : Fin n → Fin n → Prop} (hr : Equivalence r)
    {a b : Fin n} (h : r a b) : rep r hr a = rep r hr b :=
  le_antisymm (rep_le_of_rel hr (hr.trans h (rel_rep hr b)))
    (rep_le_of_rel hr (hr.trans (hr.symm h) (rel_rep hr a)))

private lemma rep_eq_iff {n : ℕ} {r : Fin n → Fin n → Prop} (hr : Equivalence r)
    {a b : Fin n} : rep r hr a = rep r hr b ↔ r a b :=
  ⟨fun h => hr.trans (rel_rep hr a) (h ▸ hr.symm (rel_rep hr b)), rep_eq_of_rel hr⟩

private lemma rep_idem {n : ℕ} {r : Fin n → Fin n → Prop} (hr : Equivalence r) (a : Fin n) :
    rep r hr (rep r hr a) = rep r hr a :=
  rep_eq_of_rel hr (hr.symm (rel_rep hr a))

private noncomputable def reps {n : ℕ} (r : Fin n → Fin n → Prop)
    (hr : Equivalence r) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun a => rep r hr a = a

private lemma mem_reps_iff {n : ℕ} {r : Fin n → Fin n → Prop} (hr : Equivalence r)
    {c : Fin n} : c ∈ reps r hr ↔ rep r hr c = c := by
  classical
  simp [reps]

private lemma rep_mem_reps {n : ℕ} {r : Fin n → Fin n → Prop} (hr : Equivalence r) (a : Fin n) :
    rep r hr a ∈ reps r hr :=
  (mem_reps_iff hr).2 (rep_idem hr a)

private lemma reps_congr {n : ℕ} {r s : Fin n → Fin n → Prop}
    (hr : Equivalence r) (hs : Equivalence s) (h : ∀ a b, r a b ↔ s a b) :
    reps r hr = reps s hs ∧ ∀ a, rep r hr a = rep s hs a := by
  have hrep : ∀ a, rep r hr a = rep s hs a := fun a =>
    le_antisymm (rep_le_of_rel hr ((h a _).2 (rel_rep hs a)))
      (rep_le_of_rel hs ((h a _).1 (rel_rep hr a)))
  refine ⟨Finset.ext fun c => ?_, hrep⟩
  rw [mem_reps_iff hr, mem_reps_iff hs, hrep]

private def constFlat (K : Type) [Field K] {n : ℕ} (r : Fin n → Fin n → Prop) : PFlat K n where
  carrier := {x | ∀ a b, r a b → x a = x b}
  add_mem' hx hy a b hab := by simp [hx a b hab, hy a b hab]
  zero_mem' _ _ _ := rfl
  smul_mem' c _ hx a b hab := by simp [hx a b hab]

private lemma mem_constFlat {K : Type} [Field K] {n : ℕ} {r : Fin n → Fin n → Prop}
    {x : Fin n → K} : x ∈ constFlat K r ↔ ∀ a b, r a b → x a = x b :=
  Iff.rfl

private lemma finrank_constFlat (K : Type) [Field K] {n : ℕ} {r : Fin n → Fin n → Prop}
    (hr : Equivalence r) : Module.finrank K (constFlat K r) = (reps r hr).card := by
  let e : (↥(reps r hr) → K) ≃ₗ[K] constFlat K r :=
    { toFun := fun f => ⟨fun a => f ⟨rep r hr a, rep_mem_reps hr a⟩,
        fun a b hab => congrArg (fun t : ↥(reps r hr) => f t)
          (Subtype.ext (rep_eq_of_rel hr hab))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x c => x.1 c.1
      left_inv := fun f => funext fun c =>
        congrArg f (Subtype.ext ((mem_reps_iff hr).1 c.2))
      right_inv := fun x => Subtype.ext <| funext fun a =>
        x.2 (rep r hr a) a (hr.symm (rel_rep hr a)) }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private def hyp (K : Type) [Field K] {n : ℕ} (a b : Fin n) : PFlat K n :=
  LinearMap.ker
    (LinearMap.proj (R := K) (φ := fun _ : Fin n => K) a -
      LinearMap.proj (R := K) (φ := fun _ : Fin n => K) b)

private lemma mem_hyp {K : Type} [Field K] {n : ℕ} {a b : Fin n} {x : Fin n → K} :
    x ∈ hyp K a b ↔ x a = x b := by
  simp [hyp, sub_eq_zero]

private lemma finrank_hyp (K : Type) [Field K] {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Module.finrank K (hyp K a b) + 1 = n := by
  classical
  let f : (Fin n → K) →ₗ[K] K :=
    LinearMap.proj (R := K) (φ := fun _ : Fin n => K) a -
      LinearMap.proj (R := K) (φ := fun _ : Fin n => K) b
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨Pi.single a c, ?_⟩
    simp [f, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm]
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hdim
  change Module.finrank K (LinearMap.ker f) + 1 = n
  omega

private noncomputable def arrOf (K : Type) [Field K] {n : ℕ}
    (E : Finset (Fin n × Fin n)) : PArr K n := by
  classical
  exact E.image fun p => hyp K p.1 p.2

private def edgeRel {n : ℕ} (E : Finset (Fin n × Fin n)) : Fin n → Fin n → Prop :=
  Relation.EqvGen fun a b => (a, b) ∈ E

private lemma edgeRel_eqv {n : ℕ} (E : Finset (Fin n × Fin n)) : Equivalence (edgeRel E) :=
  Relation.EqvGen.is_equivalence _

private lemma pInter_arrOf (K : Type) [Field K] {n : ℕ} (E : Finset (Fin n × Fin n)) :
    pInter (arrOf K E) = constFlat K (edgeRel E) := by
  classical
  ext x
  simp only [pInter, arrOf, Submodule.mem_finsetInf, Finset.mem_image, id_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_hyp, mem_constFlat]
  refine ⟨fun hx a b hab => ?_, fun hx p hp => hx p.1 p.2 (Relation.EqvGen.rel p.1 p.2 hp)⟩
  induction hab with
  | rel u v huv => exact hx (u, v) huv
  | refl u => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private noncomputable def indVec (K : Type) [Field K] {n : ℕ} (r : Fin n → Fin n → Prop)
    (hr : Equivalence r) (c : Fin n) : Fin n → K := by
  classical
  exact fun v => if rep r hr v = c then 1 else 0

private lemma indVec_mem (K : Type) [Field K] {n : ℕ} {r : Fin n → Fin n → Prop}
    (hr : Equivalence r) (c : Fin n) : indVec K r hr c ∈ constFlat K r := by
  classical
  intro a b hab
  simp [indVec, rep_eq_of_rel hr hab]

private lemma indVec_mem_hyp_iff (K : Type) [Field K] {n : ℕ} {r : Fin n → Fin n → Prop}
    (hr : Equivalence r) {c a b : Fin n} :
    indVec K r hr c ∈ hyp K a b ↔ (rep r hr a = c ↔ rep r hr b = c) := by
  classical
  rw [mem_hyp]
  simp only [indVec]
  by_cases ha : rep r hr a = c <;> by_cases hb : rep r hr b = c <;> simp [ha, hb]

private lemma constFlat_le_hyp_iff (K : Type) [Field K] {n : ℕ} {r : Fin n → Fin n → Prop}
    (hr : Equivalence r) {a b : Fin n} :
    constFlat K r ≤ hyp K a b ↔ r a b := by
  refine ⟨fun h => ?_, fun hab x hx => mem_hyp.2 (hx a b hab)⟩
  have hm := (indVec_mem_hyp_iff K hr (c := rep r hr a)).1 (h (indVec_mem K hr (rep r hr a)))
  exact (rep_eq_iff hr).1 (hm.1 rfl).symm

private def ordPair {n : ℕ} (u v : Fin n) : Fin n × Fin n :=
  if u ≤ v then (u, v) else (v, u)

private lemma ordPair_comm {n : ℕ} (u v : Fin n) : ordPair u v = ordPair v u := by
  unfold ordPair
  by_cases h1 : u ≤ v <;> by_cases h2 : v ≤ u
  · rw [le_antisymm h1 h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · exact False.elim (h2 (le_of_not_ge h1))

private lemma ordPair_lt {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (ordPair u v).1 < (ordPair u v).2 := by
  unfold ordPair
  split_ifs with huv
  · exact lt_of_le_of_ne huv h
  · exact lt_of_not_ge huv

private lemma ordPair_of_lt {n : ℕ} {u v : Fin n} (h : u < v) : ordPair u v = (u, v) :=
  if_pos (le_of_lt h)

private lemma ordPair_eq_iff {n : ℕ} {a b c d : Fin n} :
    ordPair a b = ordPair c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold ordPair
  by_cases h1 : a ≤ b <;> by_cases h2 : c ≤ d <;> simp only [h1, h2, ↓reduceIte, Prod.mk.injEq]
  · refine ⟨Or.inl, fun h => ?_⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨h3, h4⟩
    · subst h3; subst h4; exact ⟨le_antisymm h1 h2, le_antisymm h2 h1⟩
  · refine ⟨fun ⟨h3, h4⟩ => Or.inr ⟨h3, h4⟩, fun h => ?_⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · subst h3; subst h4; exact False.elim (h2 h1)
    · exact ⟨h3, h4⟩
  · refine ⟨fun ⟨h3, h4⟩ => Or.inr ⟨h4, h3⟩, fun h => ?_⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · subst h3; subst h4; exact False.elim (h1 h2)
    · exact ⟨h4, h3⟩
  · refine ⟨fun ⟨h3, h4⟩ => Or.inl ⟨h4, h3⟩, fun h => ?_⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨h4, h3⟩
    · subst h3; subst h4; exact False.elim (h1 (le_of_not_ge h2))

private lemma constFlat_inf_hyp_eq_iff (K : Type) [Field K] {n : ℕ} {r : Fin n → Fin n → Prop}
    (hr : Equivalence r) {a b c d : Fin n} (hab : ¬ r a b) (hcd : ¬ r c d) :
    constFlat K r ⊓ hyp K a b = constFlat K r ⊓ hyp K c d ↔
      ordPair (rep r hr a) (rep r hr b) = ordPair (rep r hr c) (rep r hr d) := by
  have hab' : rep r hr a ≠ rep r hr b := fun h => hab ((rep_eq_iff hr).1 h)
  have hcd' : rep r hr c ≠ rep r hr d := fun h => hcd ((rep_eq_iff hr).1 h)
  rw [ordPair_eq_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hiff : ∀ u, (rep r hr a = u ↔ rep r hr b = u) ↔
        (rep r hr c = u ↔ rep r hr d = u) := fun u => by
      have h1 : indVec K r hr u ∈ constFlat K r ⊓ hyp K a b ↔
          indVec K r hr u ∈ constFlat K r ⊓ hyp K c d := by rw [h]
      simpa only [Submodule.mem_inf, indVec_mem K hr u, true_and,
        indVec_mem_hyp_iff K hr] using h1
    have ha : rep r hr a = rep r hr c ∨ rep r hr a = rep r hr d := by
      have := (hiff (rep r hr a)).1
      by_cases hac : rep r hr a = rep r hr c
      · exact Or.inl hac
      · by_cases had : rep r hr a = rep r hr d
        · exact Or.inr had
        · exfalso
          have hfalse : rep r hr a = rep r hr a ↔ rep r hr b = rep r hr a := by
            rw [hiff]
            exact ⟨fun h' => False.elim (hac h'.symm), fun h' => False.elim (had h'.symm)⟩
          exact hab' (hfalse.1 rfl).symm
    have hb : rep r hr b = rep r hr c ∨ rep r hr b = rep r hr d := by
      by_cases hbc : rep r hr b = rep r hr c
      · exact Or.inl hbc
      · by_cases hbd : rep r hr b = rep r hr d
        · exact Or.inr hbd
        · exfalso
          have hfalse : rep r hr a = rep r hr b ↔ rep r hr b = rep r hr b := by
            rw [hiff]
            exact ⟨fun h' => False.elim (hbc h'.symm), fun h' => False.elim (hbd h'.symm)⟩
          exact hab' (hfalse.2 rfl)
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact False.elim (hab' (ha.trans hb.symm))
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact False.elim (hab' (ha.trans hb.symm))
  · ext x
    simp only [Submodule.mem_inf, mem_constFlat, mem_hyp]
    refine ⟨fun ⟨hx, heq⟩ => ⟨hx, ?_⟩, fun ⟨hx, heq⟩ => ⟨hx, ?_⟩⟩
    · have hxa := hx a (rep r hr a) (rel_rep hr a)
      have hxb := hx b (rep r hr b) (rel_rep hr b)
      have hxc := hx c (rep r hr c) (rel_rep hr c)
      have hxd := hx d (rep r hr d) (rel_rep hr d)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hxc, hxd, ← h1, ← h2, ← hxa, ← hxb, heq]
      · rw [hxc, hxd, ← h1, ← h2, ← hxa, ← hxb, heq]
    · have hxa := hx a (rep r hr a) (rel_rep hr a)
      have hxb := hx b (rep r hr b) (rel_rep hr b)
      have hxc := hx c (rep r hr c) (rel_rep hr c)
      have hxd := hx d (rep r hr d) (rel_rep hr d)
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hxa, hxb, h1, h2, ← hxc, ← hxd, heq]
      · rw [hxa, hxb, h1, h2, ← hxc, ← hxd, heq]

private lemma eq_eqv (n : ℕ) : Equivalence (@Eq (Fin n)) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

private lemma rep_eq_self {n : ℕ} (a : Fin n) : rep (@Eq (Fin n)) (eq_eqv n) a = a :=
  le_antisymm (rep_le_of_rel (eq_eqv n) rfl) (by rw [← rel_rep (eq_eqv n) a])

private lemma constFlat_eq_top (K : Type) [Field K] (n : ℕ) :
    constFlat K (@Eq (Fin n)) = ⊤ := by
  ext x
  simp only [mem_constFlat, Submodule.mem_top, iff_true]
  intro _ _ h
  rw [h]

private lemma hyp_eq_iff (K : Type) [Field K] {n : ℕ} {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) :
    hyp K a b = hyp K c d ↔ ordPair a b = ordPair c d := by
  have h := constFlat_inf_hyp_eq_iff K (eq_eqv n) hab hcd
  simpa only [constFlat_eq_top, top_inf_eq, rep_eq_self] using h

private lemma card_arrOf (K : Type) [Field K] {n : ℕ} {E : Finset (Fin n × Fin n)}
    (hE : ∀ p ∈ E, p.1 < p.2) : (arrOf K E).card = E.card := by
  classical
  refine Finset.card_image_of_injOn fun p hp q hq heq => ?_
  have h1 := hE p hp
  have h2 := hE q hq
  have hop := (hyp_eq_iff K (ne_of_lt h1) (ne_of_lt h2)).1 heq
  rw [ordPair_of_lt h1, ordPair_of_lt h2] at hop
  exact hop

private noncomputable def quotEdges {n : ℕ} (E : Finset (Fin n × Fin n))
    (r : Fin n → Fin n → Prop) (hr : Equivalence r) : Finset (Fin n × Fin n) := by
  classical
  exact (E.filter fun p => ¬ r p.1 p.2).image fun p => ordPair (rep r hr p.1) (rep r hr p.2)

private lemma mem_quotEdges_props {n : ℕ} {E : Finset (Fin n × Fin n)}
    {r : Fin n → Fin n → Prop} (hr : Equivalence r) {q : Fin n × Fin n}
    (hq : q ∈ quotEdges E r hr) :
    q.1 ∈ reps r hr ∧ q.2 ∈ reps r hr ∧ q.1 < q.2 := by
  classical
  rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
  have hnr : ¬ r p.1 p.2 := (Finset.mem_filter.1 hp).2
  have hne : rep r hr p.1 ≠ rep r hr p.2 := fun h => hnr ((rep_eq_iff hr).1 h)
  refine ⟨?_, ?_, ordPair_lt hne⟩
  · unfold ordPair
    split_ifs <;> exact rep_mem_reps hr _
  · unfold ordPair
    split_ifs <;> exact rep_mem_reps hr _

private lemma card_pRestrict_arrOf_constFlat (K : Type) [Field K] {n : ℕ}
    (E : Finset (Fin n × Fin n)) {r : Fin n → Fin n → Prop} (hr : Equivalence r) :
    (pRestrict (arrOf K E) (constFlat K r)).card = (quotEdges E r hr).card := by
  classical
  symm
  refine Finset.card_bij (fun q _ => constFlat K r ⊓ hyp K q.1 q.2) ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.1 hp with ⟨hpE, hnr⟩
    refine Finset.mem_image.2 ⟨hyp K p.1 p.2, Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨p, hpE, rfl⟩, mt (constFlat_le_hyp_iff K hr).1 hnr⟩, ?_⟩
    have hqnr : ¬ r (ordPair (rep r hr p.1) (rep r hr p.2)).1
        (ordPair (rep r hr p.1) (rep r hr p.2)).2 := by
      by_cases hle : rep r hr p.1 ≤ rep r hr p.2
      · simp only [ordPair, hle, ↓reduceIte]
        exact fun hc => hnr ((rep_eq_iff hr).1
          ((rep_idem hr p.1).symm.trans ((rep_eq_of_rel hr hc).trans (rep_idem hr p.2))))
      · simp only [ordPair, hle, ↓reduceIte]
        exact fun hc => hnr ((rep_eq_iff hr).1
          ((rep_idem hr p.1).symm.trans ((rep_eq_of_rel hr hc).symm.trans (rep_idem hr p.2))))
    symm
    rw [constFlat_inf_hyp_eq_iff K hr hqnr hnr]
    by_cases hle : rep r hr p.1 ≤ rep r hr p.2
    · simp only [ordPair, hle, ↓reduceIte, rep_idem hr]
    · simp only [ordPair, hle, ↓reduceIte, rep_idem hr, le_of_not_ge hle]
  · intro q1 hq1 q2 hq2 heq
    rcases mem_quotEdges_props hr hq1 with ⟨h1a, h1b, h1lt⟩
    rcases mem_quotEdges_props hr hq2 with ⟨h2a, h2b, h2lt⟩
    have hnr1 : ¬ r q1.1 q1.2 := fun h =>
      ne_of_lt h1lt (((mem_reps_iff hr).1 h1a).symm.trans
        ((rep_eq_of_rel hr h).trans ((mem_reps_iff hr).1 h1b)))
    have hnr2 : ¬ r q2.1 q2.2 := fun h =>
      ne_of_lt h2lt (((mem_reps_iff hr).1 h2a).symm.trans
        ((rep_eq_of_rel hr h).trans ((mem_reps_iff hr).1 h2b)))
    have hop := (constFlat_inf_hyp_eq_iff K hr hnr1 hnr2).1 heq
    rw [(mem_reps_iff hr).1 h1a, (mem_reps_iff hr).1 h1b,
      (mem_reps_iff hr).1 h2a, (mem_reps_iff hr).1 h2b,
      ordPair_of_lt h1lt, ordPair_of_lt h2lt] at hop
    exact hop
  · intro R hR
    rcases Finset.mem_image.1 hR with ⟨H, hH, rfl⟩
    rcases Finset.mem_filter.1 hH with ⟨hHA, hnle⟩
    rcases Finset.mem_image.1 hHA with ⟨p, hpE, rfl⟩
    have hnr : ¬ r p.1 p.2 := mt (constFlat_le_hyp_iff K hr).2 hnle
    let q := ordPair (rep r hr p.1) (rep r hr p.2)
    have hq : q ∈ quotEdges E r hr :=
      Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpE, hnr⟩, rfl⟩
    rcases mem_quotEdges_props hr hq with ⟨hqa, hqb, hqlt⟩
    have hqnr : ¬ r q.1 q.2 := fun h =>
      ne_of_lt hqlt (((mem_reps_iff hr).1 hqa).symm.trans
        ((rep_eq_of_rel hr h).trans ((mem_reps_iff hr).1 hqb)))
    refine ⟨q, hq, (constFlat_inf_hyp_eq_iff K hr hqnr hnr).2 ?_⟩
    rw [(mem_reps_iff hr).1 hqa, (mem_reps_iff hr).1 hqb, ordPair_of_lt hqlt]

private def mergeRel {n : ℕ} (r : Fin n → Fin n → Prop) (u v a b : Fin n) : Prop :=
  r a b ∨ ((r a u ∨ r a v) ∧ (r b u ∨ r b v))

private lemma mergeRel_eqv {n : ℕ} {r : Fin n → Fin n → Prop} (hr : Equivalence r)
    (u v : Fin n) : Equivalence (mergeRel r u v) where
  refl a := Or.inl (hr.refl a)
  symm h := by
    rcases h with h | ⟨ha, hb⟩
    · exact Or.inl (hr.symm h)
    · exact Or.inr ⟨hb, ha⟩
  trans h1 h2 := by
    have step : ∀ {x y}, r x y → r x u ∨ r x v → r y u ∨ r y v := fun hxy hx =>
      hx.imp (hr.trans (hr.symm hxy)) (hr.trans (hr.symm hxy))
    rcases h1 with h1 | ⟨ha, hb⟩ <;> rcases h2 with h2 | ⟨hb', hc⟩
    · exact Or.inl (hr.trans h1 h2)
    · exact Or.inr ⟨step (hr.symm h1) hb', hc⟩
    · exact Or.inr ⟨ha, step h2 hb⟩
    · exact Or.inr ⟨ha, hc⟩

private noncomputable def commonNbrs {n : ℕ} (E : Finset (Fin n × Fin n))
    (r : Fin n → Fin n → Prop) (hr : Equivalence r) (u v : Fin n) : Finset (Fin n) := by
  classical
  exact (reps r hr).filter fun w =>
    ordPair u w ∈ quotEdges E r hr ∧ ordPair v w ∈ quotEdges E r hr

private lemma not_self_mem_quotEdges {n : ℕ} {E : Finset (Fin n × Fin n)}
    {r : Fin n → Fin n → Prop} (hr : Equivalence r) (u : Fin n) :
    ordPair u u ∉ quotEdges E r hr := by
  intro h
  have hlt := (mem_quotEdges_props hr h).2.2
  simp [ordPair] at hlt

private lemma card_quotEdges_merge {n : ℕ} (E : Finset (Fin n × Fin n))
    {r s : Fin n → Fin n → Prop} (hr : Equivalence r) (hs : Equivalence s)
    {u v : Fin n} (hu : u ∈ reps r hr) (hv : v ∈ reps r hr) (huv : u < v)
    (hs_iff : ∀ a b, s a b ↔ mergeRel r u v a b) :
    (quotEdges E r hr).card = (quotEdges E s hs).card +
      (if (u, v) ∈ quotEdges E r hr then 1 else 0) +
      (commonNbrs E r hr u v).card := by
  classical
  let Qr := quotEdges E r hr
  let Qs := quotEdges E s hs
  let C := commonNbrs E r hr u v
  let Quv := Qr.filter fun q => q = (u, v)
  let Qdup := C.image fun w => ordPair v w
  have hsu_eq_sv : rep s hs u = rep s hs v :=
    rep_eq_of_rel hs ((hs_iff u v).2 (Or.inr ⟨Or.inl (hr.refl u), Or.inr (hr.refl v)⟩))
  have hrep_s_eq : ∀ {x y}, x ∈ reps r hr → y ∈ reps r hr →
      (rep s hs x = rep s hs y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
    intro x y hx hy
    rw [rep_eq_iff hs, hs_iff, mergeRel]
    have hrx : ∀ z, z ∈ reps r hr → (r x z ↔ x = z) := fun z hz => by
      rw [← rep_eq_iff hr, (mem_reps_iff hr).1 hx, (mem_reps_iff hr).1 hz]
    have hry : ∀ z, z ∈ reps r hr → (r y z ↔ y = z) := fun z hz => by
      rw [← rep_eq_iff hr, (mem_reps_iff hr).1 hy, (mem_reps_iff hr).1 hz]
    rw [hrx y hy, hrx u hu, hrx v hv, hry u hu, hry v hv]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> tauto
    · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hC_ne : ∀ {w}, w ∈ C → w ≠ u ∧ w ≠ v := by
    intro w hw
    rcases (Finset.mem_filter.1 hw).2 with ⟨hw1, hw2⟩
    exact ⟨fun h => not_self_mem_quotEdges hr u (h ▸ hw1),
      fun h => not_self_mem_quotEdges hr v (h ▸ hw2)⟩
  have hQdup_sub : Qdup ⊆ Qr \ Quv := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨w, hw, rfl⟩
    refine Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hw).2.2, ?_⟩
    simp only [Quv, Finset.mem_filter, not_and]
    intro _ heq
    have hop : ordPair v w = ordPair u v := heq.trans (ordPair_of_lt huv).symm
    rcases ordPair_eq_iff.1 hop with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact ne_of_lt huv h1.symm
    · exact (hC_ne hw).1 h2
  have hQdup_card : Qdup.card = C.card := by
    refine Finset.card_image_of_injOn fun w1 hw1 w2 hw2 heq => ?_
    rcases ordPair_eq_iff.1 heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact False.elim ((hC_ne hw2).2 h1.symm)
  have hQuv_sub : Quv ⊆ Qr := Finset.filter_subset _ _
  have hQuv_card : Quv.card = if (u, v) ∈ Qr then 1 else 0 := by
    split_ifs with hmem
    · have : Quv = {(u, v)} := by
        ext q
        simp only [Quv, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
      rw [this, Finset.card_singleton]
    · have : Quv = ∅ := by
        ext q
        simp only [Quv, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hq heq
        exact hmem (heq ▸ hq)
      rw [this, Finset.card_empty]
  let Qkeep := (Qr \ Quv) \ Qdup
  have hQkeep_card : Qkeep.card = Qs.card := by
    refine Finset.card_bij (fun q _ => ordPair (rep s hs q.1) (rep s hs q.2)) ?_ ?_ ?_
    · intro q hq
      have hqQr : q ∈ Qr := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hq).1).1
      have hqne : q ≠ (u, v) := fun hc =>
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hq).1).2
          (Finset.mem_filter.2 ⟨hqQr, hc⟩)
      rcases mem_quotEdges_props hr hqQr with ⟨hq1, hq2, hqlt⟩
      rcases Finset.mem_image.1 hqQr with ⟨p, hp, hpq⟩
      have hpE : p ∈ E := (Finset.mem_filter.1 hp).1
      have hsr1 : rep s hs p.1 = rep s hs (rep r hr p.1) :=
        rep_eq_of_rel hs ((hs_iff _ _).2 (Or.inl (rel_rep hr p.1)))
      have hsr2 : rep s hs p.2 = rep s hs (rep r hr p.2) :=
        rep_eq_of_rel hs ((hs_iff _ _).2 (Or.inl (rel_rep hr p.2)))
      have hneq_s : rep s hs q.1 ≠ rep s hs q.2 := by
        rw [Ne, hrep_s_eq hq1 hq2]
        rintro (heq | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ne_of_lt hqlt heq
        · exact hqne (Prod.ext h1 h2)
        · exact not_lt_of_gt huv (h1 ▸ h2 ▸ hqlt)
      have hmap : ordPair (rep s hs p.1) (rep s hs p.2) =
          ordPair (rep s hs q.1) (rep s hs q.2) := by
        rw [hsr1, hsr2]
        have : ordPair (rep r hr p.1) (rep r hr p.2) = ordPair q.1 q.2 :=
          hpq.trans (ordPair_of_lt hqlt).symm
        rcases ordPair_eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, ordPair_comm]
      have hns : ¬ s p.1 p.2 := fun hsp => by
        have heq := rep_eq_of_rel hs hsp
        have : ordPair (rep s hs q.1) (rep s hs q.2) =
            ordPair (rep s hs p.1) (rep s hs p.1) := by rw [← hmap, heq]
        rcases ordPair_eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hneq_s (h1.trans h2.symm)
      exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpE, hns⟩, hmap⟩
    · intro q1 hq1 q2 hq2 heq
      have h1Qr : q1 ∈ Qr := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hq1).1).1
      have h2Qr : q2 ∈ Qr := (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hq2).1).1
      rcases mem_quotEdges_props hr h1Qr with ⟨h1a, h1b, h1lt⟩
      rcases mem_quotEdges_props hr h2Qr with ⟨h2a, h2b, h2lt⟩
      have h1nd : q1 ∉ Qdup := (Finset.mem_sdiff.1 hq1).2
      have h2nd : q2 ∉ Qdup := (Finset.mem_sdiff.1 hq2).2
      have h1ne : q1 ≠ (u, v) := fun hc =>
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hq1).1).2 (Finset.mem_filter.2 ⟨h1Qr, hc⟩)
      have h2ne : q2 ≠ (u, v) := fun hc =>
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hq2).1).2 (Finset.mem_filter.2 ⟨h2Qr, hc⟩)
      have kill : ∀ {a1 b1 a2 b2 : Fin n},
          a1 ∈ reps r hr → b1 ∈ reps r hr → a2 ∈ reps r hr → b2 ∈ reps r hr →
          rep s hs a1 = rep s hs a2 → rep s hs b1 = rep s hs b2 →
          ordPair a1 b1 ∈ Qr → ordPair a2 b2 ∈ Qr →
          ordPair a1 b1 ≠ (u, v) → ordPair a2 b2 ≠ (u, v) →
          ordPair a1 b1 ∉ Qdup → ordPair a2 b2 ∉ Qdup →
          ordPair a1 b1 = ordPair a2 b2 := by
        intro a1 b1 a2 b2 g1 g2 g3 g4 ea eb m1 m2 n1 n2 d1 d2
        have ea' := (hrep_s_eq g1 g3).1 ea
        have eb' := (hrep_s_eq g2 g4).1 eb
        rcases ea' with ha1 | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
          rcases eb' with hb1 | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · rw [ha1, hb1]
        · rw [ha1, hb1] at m1; rw [hb2] at m2 d2
          exact False.elim (d2 (Finset.mem_image.2 ⟨a2, Finset.mem_filter.2
            ⟨g3, ordPair_comm a2 u ▸ m1, ordPair_comm a2 v ▸ m2⟩, ordPair_comm v a2⟩))
        · rw [ha1, hb1] at m1 d1; rw [hb2] at m2
          exact False.elim (d1 (Finset.mem_image.2 ⟨a2, Finset.mem_filter.2
            ⟨g3, ordPair_comm a2 u ▸ m2, ordPair_comm a2 v ▸ m1⟩, ordPair_comm v a2⟩))
        · rw [hb1, ha1] at m1; rw [ha2] at m2 d2
          exact False.elim (d2 (Finset.mem_image.2 ⟨b2, Finset.mem_filter.2 ⟨g4, m1, m2⟩, rfl⟩))
        · rw [ha1, hb1] at m1; exact False.elim (not_self_mem_quotEdges hr u m1)
        · rw [ha1, hb1] at n1; exact False.elim (n1 (ordPair_of_lt huv))
        · rw [hb1, ha1] at m1 d1; rw [ha2] at m2
          exact False.elim (d1 (Finset.mem_image.2 ⟨b2, Finset.mem_filter.2 ⟨g4, m2, m1⟩, rfl⟩))
        · rw [ha1, hb1] at n1
          exact False.elim (n1 ((ordPair_comm v u).trans (ordPair_of_lt huv)))
        · rw [ha1, hb1] at m1; exact False.elim (not_self_mem_quotEdges hr v m1)
      have hq1_eq : ordPair q1.1 q1.2 = q1 := ordPair_of_lt h1lt
      have hq2_eq : ordPair q2.1 q2.2 = q2 := ordPair_of_lt h2lt
      have m1 : ordPair q1.1 q1.2 ∈ Qr := by rwa [hq1_eq]
      have m2 : ordPair q2.1 q2.2 ∈ Qr := by rwa [hq2_eq]
      have n1 : ordPair q1.1 q1.2 ≠ (u, v) := by rwa [hq1_eq]
      have n2 : ordPair q2.1 q2.2 ≠ (u, v) := by rwa [hq2_eq]
      have d1 : ordPair q1.1 q1.2 ∉ Qdup := by rwa [hq1_eq]
      have d2 : ordPair q2.1 q2.2 ∉ Qdup := by rwa [hq2_eq]
      rcases ordPair_eq_iff.1 heq with ⟨ea, eb⟩ | ⟨ea, eb⟩
      · have := kill h1a h1b h2a h2b ea eb m1 m2 n1 n2 d1 d2
        rwa [hq1_eq, hq2_eq] at this
      · have m2' : ordPair q2.2 q2.1 ∈ Qr := by rwa [ordPair_comm]
        have n2' : ordPair q2.2 q2.1 ≠ (u, v) := by rwa [ordPair_comm]
        have d2' : ordPair q2.2 q2.1 ∉ Qdup := by rwa [ordPair_comm]
        have := kill h1a h1b h2b h2a ea eb m1 m2' n1 n2' d1 d2'
        rwa [ordPair_comm q2.2 q2.1, hq1_eq, hq2_eq] at this
    · intro qs hqs
      rcases Finset.mem_image.1 hqs with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.1 hp with ⟨hpE, hns⟩
      have hnr : ¬ r p.1 p.2 := fun hrp => hns ((hs_iff _ _).2 (Or.inl hrp))
      let q := ordPair (rep r hr p.1) (rep r hr p.2)
      have hqQr : q ∈ Qr := Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpE, hnr⟩, rfl⟩
      have hqne : q ≠ (u, v) := by
        intro hc
        have : ordPair (rep r hr p.1) (rep r hr p.2) = ordPair u v :=
          hc.trans (ordPair_of_lt huv).symm
        apply hns ((hs_iff _ _).2 (Or.inr ?_))
        rcases ordPair_eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨Or.inl ((rep_eq_iff hr).1 (h1.trans ((mem_reps_iff hr).1 hu).symm)),
            Or.inr ((rep_eq_iff hr).1 (h2.trans ((mem_reps_iff hr).1 hv).symm))⟩
        · exact ⟨Or.inr ((rep_eq_iff hr).1 (h1.trans ((mem_reps_iff hr).1 hv).symm)),
            Or.inl ((rep_eq_iff hr).1 (h2.trans ((mem_reps_iff hr).1 hu).symm))⟩
      have hqmap : ordPair (rep s hs q.1) (rep s hs q.2) =
          ordPair (rep s hs p.1) (rep s hs p.2) := by
        have h1 : rep s hs (rep r hr p.1) = rep s hs p.1 :=
          rep_eq_of_rel hs ((hs_iff _ _).2 (Or.inl (hr.symm (rel_rep hr p.1))))
        have h2 : rep s hs (rep r hr p.2) = rep s hs p.2 :=
          rep_eq_of_rel hs ((hs_iff _ _).2 (Or.inl (hr.symm (rel_rep hr p.2))))
        change ordPair (rep s hs (ordPair (rep r hr p.1) (rep r hr p.2)).1)
          (rep s hs (ordPair (rep r hr p.1) (rep r hr p.2)).2) = _
        unfold ordPair
        by_cases hle : rep r hr p.1 ≤ rep r hr p.2
        · simp only [hle, ↓reduceIte, h1, h2]
        · simp only [hle, ↓reduceIte, h1, h2]
          exact ordPair_comm (rep s hs p.2) (rep s hs p.1)
      by_cases hqd : q ∈ Qdup
      · rcases Finset.mem_image.1 hqd with ⟨w, hw, hqw⟩
        let q' := ordPair u w
        have hq'Qr : q' ∈ Qr := (Finset.mem_filter.1 hw).2.1
        have hq'ne : q' ≠ (u, v) := by
          intro hc
          rcases ordPair_eq_iff.1 (hc.trans (ordPair_of_lt huv).symm) with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (hC_ne hw).2 h2
          · exact ne_of_lt huv h1
        have hq'nd : q' ∉ Qdup := by
          intro hc
          rcases Finset.mem_image.1 hc with ⟨w', hw', hww'⟩
          rcases ordPair_eq_iff.1 hww' with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ne_of_lt huv h1.symm
          · exact (hC_ne hw').1 h2
        refine ⟨q', Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hq'Qr, fun hc =>
          hq'ne (Finset.mem_filter.1 hc).2⟩, hq'nd⟩, ?_⟩
        rw [← hqmap, ← hqw]
        have hop1 : ordPair (rep s hs q'.1) (rep s hs q'.2) =
            ordPair (rep s hs u) (rep s hs w) := by
          change ordPair (rep s hs (ordPair u w).1) (rep s hs (ordPair u w).2) = _
          by_cases hle : u ≤ w
          · simp [ordPair, hle]
          · simpa [ordPair, hle] using ordPair_comm (rep s hs w) (rep s hs u)
        have hop2 : ordPair (rep s hs (ordPair v w).1) (rep s hs (ordPair v w).2) =
            ordPair (rep s hs v) (rep s hs w) := by
          by_cases hle : v ≤ w
          · simp [ordPair, hle]
          · simpa [ordPair, hle] using ordPair_comm (rep s hs w) (rep s hs v)
        rw [hop1, hop2, hsu_eq_sv]
      · exact ⟨q, Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hqQr, fun hc =>
          hqne (Finset.mem_filter.1 hc).2⟩, hqd⟩, hqmap⟩
  have h1 : Qkeep.card + Qdup.card = (Qr \ Quv).card :=
    Finset.card_sdiff_add_card_eq_card hQdup_sub
  have h2 : (Qr \ Quv).card + Quv.card = Qr.card := Finset.card_sdiff_add_card_eq_card hQuv_sub
  rw [hQkeep_card, hQdup_card] at h1
  rw [← h1, hQuv_card] at h2
  change Qr.card = Qs.card + (if (u, v) ∈ Qr then 1 else 0) + C.card
  omega

private lemma exists_merge_of_refine {n : ℕ} {r s : Fin n → Fin n → Prop}
    (hr : Equivalence r) (hs : Equivalence s)
    (href : ∀ a b, r a b → s a b)
    (hcard : (reps r hr).card = (reps s hs).card + 1) :
    ∃ u ∈ reps r hr, ∃ v ∈ reps r hr, u < v ∧ ∀ a b, s a b ↔ mergeRel r u v a b := by
  classical
  have himg : (reps r hr).image (rep s hs) = reps s hs := by
    ext c
    simp only [Finset.mem_image]
    refine ⟨?_, fun hc => ⟨rep r hr c, rep_mem_reps hr c, ?_⟩⟩
    · rintro ⟨a, _, rfl⟩
      exact rep_mem_reps hs a
    · exact (rep_eq_of_rel hs (href _ _ (hr.symm (rel_rep hr c)))).trans ((mem_reps_iff hs).1 hc)
  have hlt : ((reps r hr).image (rep s hs)).card < (reps r hr).card := by
    rw [himg, hcard]
    omega
  obtain ⟨x, hx, y, hy, hxy, hrep_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun a ha => Finset.mem_image_of_mem (rep s hs) ha)
  obtain ⟨u, hu, v, hv, huv, hsuv⟩ :
      ∃ u ∈ reps r hr, ∃ v ∈ reps r hr, u < v ∧ rep s hs u = rep s hs v := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, hx, y, hy, h, hrep_eq⟩
    · exact ⟨y, hy, x, hx, h, hrep_eq.symm⟩
  have himg_erase : ((reps r hr).erase v).image (rep s hs) = reps s hs := by
    rw [← himg]
    ext c
    simp only [Finset.mem_image, Finset.mem_erase]
    refine ⟨fun ⟨a, ⟨_, ha⟩, hac⟩ => ⟨a, ha, hac⟩, fun ⟨a, ha, hac⟩ => ?_⟩
    by_cases hav : a = v
    · exact ⟨u, ⟨ne_of_lt huv, hu⟩, hsuv.trans (hav ▸ hac)⟩
    · exact ⟨a, ⟨hav, ha⟩, hac⟩
  have hcard_erase : ((reps r hr).erase v).card = (((reps r hr).erase v).image (rep s hs)).card
    := by
    rw [himg_erase, Finset.card_erase_of_mem hv, hcard]
    omega
  have hinj := Finset.injOn_of_card_image_eq hcard_erase.symm
  refine ⟨u, hu, v, hv, huv, fun a b => ?_⟩
  refine ⟨fun hsab => ?_, fun hm => ?_⟩
  · have ha := rep_mem_reps hr a
    have hb := rep_mem_reps hr b
    have hsab' : rep s hs (rep r hr a) = rep s hs (rep r hr b) :=
      (rep_eq_of_rel hs (href _ _ (hr.symm (rel_rep hr a)))).trans
        ((rep_eq_of_rel hs hsab).trans (rep_eq_of_rel hs (href _ _ (rel_rep hr b))))
    by_cases hav : rep r hr a = v <;> by_cases hbv : rep r hr b = v
    · exact Or.inl ((rep_eq_iff hr).1 (hav.trans hbv.symm))
    · have hueq : u = rep r hr b := hinj (Finset.mem_erase.2 ⟨ne_of_lt huv, hu⟩)
        (Finset.mem_erase.2 ⟨hbv, hb⟩) (hsuv.trans (hav ▸ hsab'))
      exact Or.inr ⟨Or.inr ((rep_eq_iff hr).1 (hav.trans ((mem_reps_iff hr).1 hv).symm)),
        Or.inl ((rep_eq_iff hr).1 (hueq.symm.trans ((mem_reps_iff hr).1 hu).symm))⟩
    · have hueq : rep r hr a = u := hinj (Finset.mem_erase.2 ⟨hav, ha⟩)
        (Finset.mem_erase.2 ⟨ne_of_lt huv, hu⟩) (hsab'.trans (hbv ▸ hsuv.symm))
      exact Or.inr ⟨Or.inl ((rep_eq_iff hr).1 (hueq.trans ((mem_reps_iff hr).1 hu).symm)),
        Or.inr ((rep_eq_iff hr).1 (hbv.trans ((mem_reps_iff hr).1 hv).symm))⟩
    · have heq := hinj (Finset.mem_erase.2 ⟨hav, ha⟩) (Finset.mem_erase.2 ⟨hbv, hb⟩) hsab'
      exact Or.inl ((rep_eq_iff hr).1 heq)
  · rcases hm with hab | ⟨ha, hb⟩
    · exact href a b hab
    · have hsu : s a u := ha.elim (href a u)
        (fun hav => hs.trans (href a v hav) (hs.symm ((rep_eq_iff hs).1 hsuv)))
      have hsb : s b u := hb.elim (href b u)
        (fun hbv => hs.trans (href b v hbv) (hs.symm ((rep_eq_iff hs).1 hsuv)))
      exact hs.trans hsu (hs.symm hsb)

private lemma merge_mem_quotEdges {n : ℕ} {E Es : Finset (Fin n × Fin n)} (hsub : Es ⊆ E)
    {r : Fin n → Fin n → Prop} (hr : Equivalence r)
    {u v : Fin n} (hu : u ∈ reps r hr) (hv : v ∈ reps r hr) (huv : u < v)
    (hs_iff : ∀ a b, edgeRel Es a b ↔ mergeRel r u v a b) :
    (u, v) ∈ quotEdges E r hr := by
  classical
  have hsuv : edgeRel Es u v :=
    (hs_iff u v).2 (Or.inr ⟨Or.inl (hr.refl u), Or.inr (hr.refl v)⟩)
  have claim : ∀ x y, edgeRel Es x y →
      (r x u → ¬ r y u → (u, v) ∈ quotEdges E r hr) ∧
      (r y u → ¬ r x u → (u, v) ∈ quotEdges E r hr) := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      have finish : r a u ∧ ¬ r b u ∨ r b u ∧ ¬ r a u → (u, v) ∈ quotEdges E r hr := by
        intro hcase
        have hnr : ¬ r a b := by
          rcases hcase with ⟨ha, hnb⟩ | ⟨hb, hna⟩
          · exact fun h => hnb (hr.trans (hr.symm h) ha)
          · exact fun h => hna (hr.trans h hb)
        have hm : mergeRel r u v a b := (hs_iff a b).1 (Relation.EqvGen.rel a b hab)
        refine Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨hsub hab, hnr⟩, ?_⟩
        rcases hm with h | ⟨ha, hb⟩
        · exact False.elim (hnr h)
        · rcases hcase with ⟨hau, hnbu⟩ | ⟨hbu, hnau⟩
          · have hbv : r b v := hb.resolve_left hnbu
            rw [(rep_eq_of_rel hr hau).trans ((mem_reps_iff hr).1 hu),
              (rep_eq_of_rel hr hbv).trans ((mem_reps_iff hr).1 hv), ordPair_of_lt huv]
          · have hav : r a v := ha.resolve_left hnau
            rw [(rep_eq_of_rel hr hav).trans ((mem_reps_iff hr).1 hv),
              (rep_eq_of_rel hr hbu).trans ((mem_reps_iff hr).1 hu),
              ordPair_comm, ordPair_of_lt huv]
      exact ⟨fun h1 h2 => finish (Or.inl ⟨h1, h2⟩), fun h1 h2 => finish (Or.inr ⟨h1, h2⟩)⟩
    | refl _ => exact ⟨fun h1 h2 => False.elim (h2 h1), fun h1 h2 => False.elim (h2 h1)⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans a b c _ _ ih1 ih2 =>
      refine ⟨fun ha hc => ?_, fun hc ha => ?_⟩
      · by_cases hb : r b u
        · exact ih2.1 hb hc
        · exact ih1.1 ha hb
      · by_cases hb : r b u
        · exact ih1.2 hb ha
        · exact ih2.2 hc hb
  have hnvu : ¬ r v u := fun h =>
    ne_of_lt huv (((mem_reps_iff hr).1 hu).symm.trans
      ((rep_eq_of_rel hr h).symm.trans ((mem_reps_iff hr).1 hv)))
  exact (claim u v hsuv).1 (hr.refl u) hnvu

/-! ### Section 2: Subleading coefficient of Whitney's characteristic polynomial -/

private lemma finrank_mem_pRestrict {K : Type} [Field K] {n : ℕ}
    {A : PArr K n} (hA : ∀ H ∈ A, Module.finrank K H + 1 = n)
    {X R : PFlat K n} (hR : R ∈ pRestrict A X) :
    R ≤ X ∧ Module.finrank K R + 1 = Module.finrank K X := by
  classical
  rcases Finset.mem_image.1 hR with ⟨H, hH, rfl⟩
  rcases Finset.mem_filter.1 hH with ⟨hHA, hnle⟩
  have hlt : H < X ⊔ H := lt_of_le_of_ne le_sup_right fun heq =>
    hnle (le_sup_left.trans heq.symm.le)
  have hsup_lt : Module.finrank K H < Module.finrank K ↥(X ⊔ H) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_le : Module.finrank K ↥(X ⊔ H) ≤ n := by
    simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (X ⊔ H)
  have hHdim := hA H hHA
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq X H
  exact ⟨inf_le_left, by omega⟩

private lemma coeff_pChar_pred {K : Type} [Field K] {n : ℕ}
    {A : PArr K n} (hA : ∀ H ∈ A, Module.finrank K H + 1 = n)
    {X : PFlat K n} (hX : pInter A ≤ X) {i : ℕ} (hi : 1 ≤ i)
    (hdim : Module.finrank K X - Module.finrank K (pInter A) = i + 1) :
    (pChar A X).coeff i = -((pRestrict A X).card : ℤ) := by
  classical
  unfold pChar
  rw [Polynomial.finsetSum_coeff]
  have hle_inter : Module.finrank K (pInter A) ≤ Module.finrank K X :=
    Submodule.finrank_mono hX
  let f : PArr K n → ℤ := fun S =>
    if Module.finrank K ↥(X ⊓ pInter S) - Module.finrank K (pInter A) = i
    then (-1 : ℤ) ^ S.card else 0
  have hterm : ∀ S ∈ (pRestrict A X).powerset,
      (Polynomial.monomial
        (Module.finrank K ↥(X ⊓ pInter S) - Module.finrank K (pInter A))
        ((-1 : ℤ) ^ S.card)).coeff i = f S := fun S _ => by
    simp [Polynomial.coeff_monomial, f]
  rw [Finset.sum_congr rfl hterm]
  have hvanish : ∀ S ∈ (pRestrict A X).powerset, S.card ≠ 1 → f S = 0 := by
    intro S hS hcard
    have hsub : S ⊆ pRestrict A X := Finset.mem_powerset.1 hS
    by_cases h0 : S.card = 0
    · rw [Finset.card_eq_zero.1 h0]
      have hX0 : X ⊓ pInter (∅ : PArr K n) = X := by simp [pInter]
      dsimp only [f]
      rw [hX0, hdim]
      exact if_neg (by omega)
    · have h1lt : 1 < S.card := by omega
      obtain ⟨R1, hR1, R2, hR2, hne⟩ := Finset.one_lt_card.1 h1lt
      rcases finrank_mem_pRestrict hA (hsub hR1) with ⟨_, hR1d⟩
      rcases finrank_mem_pRestrict hA (hsub hR2) with ⟨_, hR2d⟩
      have hnle : ¬ R1 ≤ R2 := fun hle =>
        hne (Submodule.eq_of_le_of_finrank_eq hle (by omega))
      have hinf_lt : R1 ⊓ R2 < R1 := lt_of_le_of_ne inf_le_left fun heq =>
        hnle (heq ▸ inf_le_right)
      have hfd1 : Module.finrank K ↥(R1 ⊓ R2) < Module.finrank K R1 :=
        Submodule.finrank_lt_finrank_of_lt hinf_lt
      have hYle : X ⊓ pInter S ≤ R1 ⊓ R2 :=
        inf_le_right.trans (le_inf (Finset.inf_le hR1) (Finset.inf_le hR2))
      have hfd2 : Module.finrank K ↥(X ⊓ pInter S) ≤ Module.finrank K ↥(R1 ⊓ R2) :=
        Submodule.finrank_mono hYle
      exact if_neg (by omega)
  let singles := (pRestrict A X).powerset.filter fun S => S.card = 1
  have hsplit : ∑ S ∈ (pRestrict A X).powerset, f S = ∑ S ∈ singles, f S := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hns => ?_
    exact hvanish S hS fun hc => hns (Finset.mem_filter.2 ⟨hS, hc⟩)
  rw [hsplit]
  have hsingle_val : ∀ S ∈ singles, f S = -1 := by
    intro S hS
    rcases Finset.mem_filter.1 hS with ⟨hSp, hSc⟩
    obtain ⟨R, rfl⟩ := Finset.card_eq_one.1 hSc
    have hR : R ∈ pRestrict A X := Finset.singleton_subset_iff.1 (Finset.mem_powerset.1 hSp)
    rcases finrank_mem_pRestrict hA hR with ⟨hRX, hRd⟩
    have hY : X ⊓ pInter ({R} : PArr K n) = R := by
      simpa [pInter] using inf_eq_right.2 hRX
    have hAR : pInter A ≤ R := by
      rcases Finset.mem_image.1 hR with ⟨H, hH, rfl⟩
      exact le_inf hX (Finset.inf_le (Finset.mem_filter.1 hH).1)
    have hARd : Module.finrank K (pInter A) ≤ Module.finrank K R := Submodule.finrank_mono hAR
    dsimp only [f]
    rw [hY, Finset.card_singleton, pow_one, if_pos (by omega)]
  have hsingles_card : singles.card = (pRestrict A X).card := by
    symm
    refine Finset.card_bij (fun R _ => {R}) ?_ ?_ ?_
    · intro R hR
      exact Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hR), Finset.card_singleton R⟩
    · intro R1 _ R2 _ heq
      exact Finset.singleton_injective heq
    · intro S hS
      rcases Finset.mem_filter.1 hS with ⟨hSp, hSc⟩
      obtain ⟨R, rfl⟩ := Finset.card_eq_one.1 hSc
      exact ⟨R, Finset.singleton_subset_iff.1 (Finset.mem_powerset.1 hSp), rfl⟩
  rw [Finset.sum_congr rfl hsingle_val, Finset.sum_const, hsingles_card]
  simp

private lemma coeff_prod_X_sub_C_pred (e : ℕ → ℕ) :
    ∀ k : ℕ, (∏ j ∈ Finset.range (k + 1),
        (Polynomial.X - Polynomial.C (e j : ℤ))).coeff k =
      -∑ j ∈ Finset.range (k + 1), (e j : ℤ)
  | 0 => by simp
  | k + 1 => by
    have hmonic : (∏ j ∈ Finset.range (k + 1),
        (Polynomial.X - Polynomial.C (e j : ℤ))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hlc : (∏ j ∈ Finset.range (k + 1),
        (Polynomial.X - Polynomial.C (e j : ℤ))).coeff (k + 1) = 1 := by
      have hdeg : (∏ j ∈ Finset.range (k + 1),
          (Polynomial.X - Polynomial.C (e j : ℤ))).natDegree = k + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _,
          Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C (e j : ℤ)]
        simp
      have hlc' := hmonic.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at hlc'
      exact hlc'
    rw [Finset.prod_range_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, coeff_prod_X_sub_C_pred e k, hlc, one_mul,
      Finset.sum_range_succ (fun j => (e j : ℤ)) (k + 1)]
    ring

/-! ### Section 3: The palindromic strongly chordal graph `G₁₉` and its MAT-partition -/

private def earL (s : Fin 9) : ℕ :=
  if s.val = 0 then 0
  else if s.val = 1 then 2
  else if s.val = 2 then 3
  else if s.val = 3 then 5
  else if s.val = 4 then 2
  else if s.val = 5 then 0
  else if s.val = 6 then 3
  else if s.val = 7 then 0
  else 2

private def earR (s : Fin 9) : ℕ :=
  if s.val = 0 then 4
  else if s.val = 1 then 6
  else if s.val = 2 then 7
  else if s.val = 3 then 9
  else if s.val = 4 then 7
  else if s.val = 5 then 6
  else if s.val = 6 then 9
  else if s.val = 7 then 7
  else 9

private lemma earL_le_earR (s : Fin 9) : earL s ≤ earR s ∧ earR s < 10 ∧ earR s - earL s < 8 := by
  unfold earL earR
  split_ifs <;> omega

private def earLen (s : Fin 9) : ℕ := earR s - earL s + 1

private lemma earLen_eq (s : Fin 9) :
    (s.val ≤ 3 → earLen s = 5) ∧
    (s.val = 4 → earLen s = 6) ∧
    ((s.val = 5 ∨ s.val = 6) → earLen s = 7) ∧
    ((s.val = 7 ∨ s.val = 8) → earLen s = 8) := by
  unfold earLen earL earR
  split_ifs <;> omega

private def edgeLabel (a b : Fin 19) : Option (Fin 9) :=
  if h1 : a.val < b.val ∧ b.val < 10 then
    some ⟨b.val - a.val - 1, by omega⟩
  else if h2 : a.val < 10 ∧ 10 ≤ b.val then
    let s : Fin 9 := ⟨b.val - 10, by omega⟩
    if h3 : earL s ≤ a.val ∧ a.val ≤ earR s then
      some ⟨a.val - earL s, by have := earL_le_earR s; omega⟩
    else none
  else none

private lemma edgeLabel_eq_some_iff {a b : Fin 19} {k : Fin 9} :
    edgeLabel a b = some k ↔
      (b.val < 10 ∧ b.val = a.val + k.val + 1) ∨
      ∃ s : Fin 9, b.val = 10 + s.val ∧ a.val = earL s + k.val ∧ a.val ≤ earR s := by
  unfold edgeLabel
  by_cases h1 : a.val < b.val ∧ b.val < 10
  · rw [dif_pos h1, Option.some.injEq, Fin.ext_iff]
    dsimp
    refine ⟨fun h => Or.inl ⟨h1.2, by omega⟩, fun h => ?_⟩
    rcases h with ⟨_, hb⟩ | ⟨_, hb, _, _⟩ <;> omega
  · rw [dif_neg h1]
    by_cases h2 : a.val < 10 ∧ 10 ≤ b.val
    · rw [dif_pos h2]
      dsimp
      by_cases h3 : earL ⟨b.val - 10, by omega⟩ ≤ a.val ∧ a.val ≤ earR ⟨b.val - 10, by omega⟩
      · rw [dif_pos h3, Option.some.injEq, Fin.ext_iff]
        dsimp
        rcases h3 with ⟨h3l, h3r⟩
        refine ⟨fun h => Or.inr ⟨⟨b.val - 10, by omega⟩, by dsimp; omega, by omega, h3r⟩,
          fun h => ?_⟩
        rcases h with ⟨hb, _⟩ | ⟨s, hb, ha, _⟩
        · omega
        · have hs : s = ⟨b.val - 10, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hs] at ha; omega
      · rw [dif_neg h3]
        constructor
        · intro h; cases h
        · rintro (⟨hb, _⟩ | ⟨s, hb, ha, har⟩)
          · omega
          · have hs : s = ⟨b.val - 10, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hs] at ha har; exact False.elim (h3 ⟨by omega, har⟩)
    · rw [dif_neg h2]
      constructor
      · intro h; cases h
      · rintro (⟨hb, hab⟩ | ⟨s, hb, _, har⟩)
        · exact False.elim (h1 ⟨by omega, hb⟩)
        · have := (earL_le_earR s).2.1
          exact False.elim (h2 ⟨by omega, by omega⟩)

private lemma edgeLabel_isSome_iff {a b : Fin 19} :
    (edgeLabel a b).isSome ↔
      (a.val < b.val ∧ b.val < 10) ∨
      ∃ s : Fin 9, b.val = 10 + s.val ∧ earL s ≤ a.val ∧ a.val ≤ earR s := by
  rw [Option.isSome_iff_exists]
  refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ?_⟩
  · rcases edgeLabel_eq_some_iff.1 hk with ⟨hb, hab⟩ | ⟨s, hb, ha, har⟩
    · exact Or.inl ⟨by omega, hb⟩
    · exact Or.inr ⟨s, hb, by omega, har⟩
  · rcases h with ⟨hab, hb⟩ | ⟨s, hb, hal, har⟩
    · refine ⟨⟨b.val - a.val - 1, by omega⟩, edgeLabel_eq_some_iff.2 (Or.inl ⟨hb, ?_⟩)⟩
      dsimp; omega
    · have := earL_le_earR s
      refine ⟨⟨a.val - earL s, by omega⟩, edgeLabel_eq_some_iff.2 (Or.inr ⟨s, hb, ?_, har⟩)⟩
      dsimp; omega

private lemma lt_of_edgeLabel_isSome {a b : Fin 19} (h : (edgeLabel a b).isSome) : a < b := by
  rcases edgeLabel_isSome_iff.1 h with ⟨hab, _⟩ | ⟨s, hb, _, har⟩
  · exact hab
  · have := (earL_le_earR s).2.1
    exact Fin.lt_def.2 (by omega)

private def blockEdges (k : Fin 9) : Finset (Fin 19 × Fin 19) :=
  Finset.univ.filter fun p => edgeLabel p.1 p.2 = some k

private def allEdges : Finset (Fin 19 × Fin 19) :=
  Finset.univ.filter fun p => (edgeLabel p.1 p.2).isSome

private def earlierEdges (k : Fin 9) : Finset (Fin 19 × Fin 19) :=
  Finset.univ.filter fun p => ∃ j : Fin 9, j < k ∧ edgeLabel p.1 p.2 = some j

private def earActiveCount (k : Fin 9) : ℕ :=
  if k.val ≤ 4 then 9
  else if k.val = 5 then 5
  else if k.val = 6 then 4
  else if k.val = 7 then 2
  else 0

private lemma card_earActive (k : Fin 9) :
    (Finset.univ.filter fun s : Fin 9 => earL s + k.val ≤ earR s).card = earActiveCount k := by
  have hiff : ∀ s : Fin 9, earL s + k.val ≤ earR s ↔
      (9 - earActiveCount k) ≤ s.val := by
    intro s
    unfold earActiveCount earL earR
    split_ifs <;> omega
  have hbij : (Finset.univ.filter fun s : Fin 9 => earL s + k.val ≤ earR s).card =
      (Finset.range (earActiveCount k)).card := by
    have hle : earActiveCount k ≤ 9 := by unfold earActiveCount; split_ifs <;> omega
    symm
    refine Finset.card_bij
      (fun t ht => ⟨9 - earActiveCount k + t, by rw [Finset.mem_range] at ht; omega⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hiff _).2 (by simp)⟩
    · intro t1 _ t2 _ heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    · intro s hs
      have hge := (hiff s).1 (Finset.mem_filter.1 hs).2
      refine ⟨s.val - (9 - earActiveCount k), Finset.mem_range.2 (by omega),
        Fin.ext (by dsimp; omega)⟩
  rw [hbij, Finset.card_range]

private lemma card_blockEdges (k : Fin 9) :
    (blockEdges k).card = (9 - k.val) + earActiveCount k := by
  let coreE := (blockEdges k).filter fun p => p.2.val < 10
  let earE := (blockEdges k).filter fun p => ¬ p.2.val < 10
  have hsplit : (blockEdges k).card = coreE.card + earE.card :=
    (Finset.card_filter_add_card_filter_not (p := fun p : Fin 19 × Fin 19 =>
      p.2.val < 10)).symm
  have hcore : coreE.card = 9 - k.val := by
    rw [← Finset.card_range (9 - k.val)]
    symm
    refine Finset.card_bij
      (fun t ht => (⟨t, by rw [Finset.mem_range] at ht; omega⟩,
        ⟨t + k.val + 1, by rw [Finset.mem_range] at ht; omega⟩)) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_range] at ht
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        edgeLabel_eq_some_iff.2 (Or.inl ⟨by dsimp; omega, rfl⟩)⟩, by dsimp; omega⟩
    · intro t1 _ t2 _ heq
      exact congrArg (fun p : Fin 19 × Fin 19 => p.1.val) heq
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpb, hp2⟩
      rcases edgeLabel_eq_some_iff.1 (Finset.mem_filter.1 hpb).2 with ⟨_, hb⟩ | ⟨s, hb, _, _⟩
      · exact ⟨p.1.val, Finset.mem_range.2 (by omega),
          Prod.ext (Fin.ext rfl) (Fin.ext hb.symm)⟩
      · omega
  have hear : earE.card = earActiveCount k := by
    rw [← card_earActive k]
    symm
    refine Finset.card_bij
      (fun s hs => (⟨earL s + k.val, by
          have := (Finset.mem_filter.1 hs).2
          have := (earL_le_earR s).2.1
          omega⟩, ⟨10 + s.val, by omega⟩)) ?_ ?_ ?_
    · intro s hs
      have hle := (Finset.mem_filter.1 hs).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        edgeLabel_eq_some_iff.2 (Or.inr ⟨s, rfl, rfl, hle⟩)⟩, by dsimp; omega⟩
    · intro s1 _ s2 _ heq
      have := congrArg (fun p : Fin 19 × Fin 19 => p.2.val) heq
      dsimp at this
      exact Fin.ext (by omega)
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpb, hp2⟩
      rcases edgeLabel_eq_some_iff.1 (Finset.mem_filter.1 hpb).2 with ⟨hb, _⟩ | ⟨s, hb, ha, har⟩
      · exact False.elim (hp2 hb)
      · exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, by omega⟩,
          Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm)⟩
  rw [hsplit, hcore, hear]

private def blockColor (k : Fin 9) (v : Fin 19) : Fin 19 :=
  if hv : v.val < 10 then
    ⟨v.val % (k.val + 1), by have := Nat.mod_lt v.val (by omega : 0 < k.val + 1); omega⟩
  else
    let s : Fin 9 := ⟨v.val - 10, by omega⟩
    if earL s + k.val ≤ earR s then
      ⟨(earL s + k.val) % (k.val + 1),
        by have := Nat.mod_lt (earL s + k.val) (by omega : 0 < k.val + 1); omega⟩
    else v

private lemma edgeRel_blockEdges_iff (k : Fin 9) (u v : Fin 19) :
    edgeRel (blockEdges k) u v ↔ blockColor k u = blockColor k v := by
  have hto : ∀ w : Fin 19, edgeRel (blockEdges k) w (blockColor k w) := by
    have hcore : ∀ m : ℕ, (hm : m < 10) →
        edgeRel (blockEdges k) ⟨m, by omega⟩
          ⟨m % (k.val + 1), by have := Nat.mod_lt m (by omega : 0 < k.val + 1); omega⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hm
        by_cases hlt : m < k.val + 1
        · have hmod : m % (k.val + 1) = m := Nat.mod_eq_of_lt hlt
          have : (⟨m % (k.val + 1), by have := Nat.mod_lt m (by omega : 0 < k.val + 1); omega⟩ :
              Fin 19) = ⟨m, by omega⟩ := Fin.ext hmod
          rw [this]
          exact Relation.EqvGen.refl _
        · let m' := m - (k.val + 1)
          have hedge : ((⟨m', by omega⟩ : Fin 19), ⟨m, by omega⟩) ∈ blockEdges k :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _,
              edgeLabel_eq_some_iff.2 (Or.inl ⟨hm, by dsimp; omega⟩)⟩
          have hmod : m % (k.val + 1) = m' % (k.val + 1) := by
            have : m = m' + (k.val + 1) := by omega
            conv_lhs => rw [this, Nat.add_mod_right]
          refine Relation.EqvGen.trans _ ⟨m', by omega⟩ _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hedge)) ?_
          have hrec := ih m' (by omega) (by omega)
          have hm19 : m % (k.val + 1) < 19 := by
            have := Nat.mod_lt m (by omega : 0 < k.val + 1); omega
          have hm'19 : m' % (k.val + 1) < 19 := by
            have := Nat.mod_lt m' (by omega : 0 < k.val + 1); omega
          have hfin : (⟨m % (k.val + 1), hm19⟩ : Fin 19) = ⟨m' % (k.val + 1), hm'19⟩ :=
            Fin.ext hmod
          rwa [hfin]
    intro w
    unfold blockColor
    by_cases hw : w.val < 10
    · simp only [hw, ↓reduceDIte]
      exact hcore w.val hw
    · simp only [hw, ↓reduceDIte]
      let s : Fin 9 := ⟨w.val - 10, by omega⟩
      by_cases hle : earL s + k.val ≤ earR s
      · simp only [s, hle, ↓reduceIte]
        have ha : earL s + k.val < 10 := by have := (earL_le_earR s).2.1; omega
        have hedge : ((⟨earL s + k.val, by omega⟩ : Fin 19), w) ∈ blockEdges k :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _,
            edgeLabel_eq_some_iff.2 (Or.inr ⟨s, by simp [s]; omega, rfl, hle⟩)⟩
        exact Relation.EqvGen.trans _ ⟨earL s + k.val, by omega⟩ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hedge))
          (hcore (earL s + k.val) ha)
      · simp only [s, hle, ↓reduceIte]
        exact Relation.EqvGen.refl w
  refine ⟨fun h => ?_, fun h =>
    Relation.EqvGen.trans _ (blockColor k u) _ (hto u)
      (h ▸ Relation.EqvGen.symm _ _ (hto v))⟩
  induction h with
  | rel a b hab =>
    have hlbl : edgeLabel a b = some k := (Finset.mem_filter.1 hab).2
    rcases edgeLabel_eq_some_iff.1 hlbl with ⟨hb, hab'⟩ | ⟨s, hb, ha, har⟩
    · have ha : a.val < 10 := by omega
      simp only [blockColor, ha, hb, ↓reduceDIte, Fin.ext_iff]
      have : b.val = a.val + (k.val + 1) := by omega
      rw [this, Nat.add_mod_right]
    · have ha' : a.val < 10 := by have := (earL_le_earR s).2.1; omega
      have hb' : ¬ b.val < 10 := by omega
      have hle : earL s + k.val ≤ earR s := by omega
      have hba : blockColor k a =
          ⟨a.val % (k.val + 1), by have := Nat.mod_lt a.val (by omega : 0 < k.val + 1); omega⟩ := by
        unfold blockColor; rw [dif_pos ha']
      have hbb : blockColor k b =
          ⟨(earL s + k.val) % (k.val + 1),
            by have := Nat.mod_lt (earL s + k.val) (by omega : 0 < k.val + 1); omega⟩ := by
        have hsb : (⟨b.val - 10, by omega⟩ : Fin 9) = s := Fin.ext (by dsimp; omega)
        have hleb : earL ⟨b.val - 10, by omega⟩ + k.val ≤ earR ⟨b.val - 10, by omega⟩ := by
          rwa [hsb]
        unfold blockColor; rw [dif_neg hb']; dsimp
        rw [if_pos hleb]
        exact Fin.ext (by dsimp; rw [hsb])
      rw [hba, hbb]
      exact Fin.ext (by dsimp; rw [ha])
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma card_reps_blockEdges (k : Fin 9) :
    (reps (edgeRel (blockEdges k)) (edgeRel_eqv (blockEdges k))).card =
      19 - (blockEdges k).card := by
  classical
  have hfix : reps (edgeRel (blockEdges k)) (edgeRel_eqv (blockEdges k)) =
      Finset.univ.filter fun v : Fin 19 => blockColor k v = v := by
    have hbc_idem : ∀ v, blockColor k (blockColor k v) = blockColor k v := by
      intro v
      by_cases hv : v.val < 10
      · have hlt := Nat.mod_lt v.val (by omega : 0 < k.val + 1)
        have hlt10 : v.val % (k.val + 1) < 10 := by omega
        have h1 : blockColor k v = ⟨v.val % (k.val + 1), by omega⟩ := by
          unfold blockColor; rw [dif_pos hv]
        rw [h1]
        unfold blockColor; rw [dif_pos hlt10]; exact Fin.ext (Nat.mod_eq_of_lt hlt)
      · let s : Fin 9 := ⟨v.val - 10, by omega⟩
        by_cases hle : earL s + k.val ≤ earR s
        · have hlt := Nat.mod_lt (earL s + k.val) (by omega : 0 < k.val + 1)
          have hlt10 : (earL s + k.val) % (k.val + 1) < 10 := by omega
          have h1 : blockColor k v = ⟨(earL s + k.val) % (k.val + 1), by omega⟩ := by
            unfold blockColor; rw [dif_neg hv]; dsimp; rw [if_pos hle]
          rw [h1]
          unfold blockColor; rw [dif_pos hlt10]; exact Fin.ext (Nat.mod_eq_of_lt hlt)
        · have h1 : blockColor k v = v := by
            unfold blockColor; rw [dif_neg hv]; dsimp; rw [if_neg hle]
          rw [h1, h1]
    have hbc_le : ∀ v, blockColor k v ≤ v := by
      intro v
      unfold blockColor
      by_cases hv : v.val < 10
      · simp only [hv, ↓reduceDIte, Fin.le_def]
        exact Nat.mod_le _ _
      · simp only [hv, ↓reduceDIte]
        split_ifs with hle
        · have hlt := Nat.mod_lt (earL ⟨v.val - 10, by omega⟩ + k.val) (by omega : 0 < k.val + 1)
          exact Fin.le_def.2 (by dsimp; omega)
        · exact le_rfl
    have hrep_eq : ∀ v, rep (edgeRel (blockEdges k)) (edgeRel_eqv (blockEdges k)) v =
        blockColor k v := fun v => by
      apply le_antisymm
      · exact rep_le_of_rel (edgeRel_eqv _) ((edgeRel_blockEdges_iff k v _).2 (hbc_idem v).symm)
      · have hrel := (edgeRel_blockEdges_iff k v _).1 (rel_rep (edgeRel_eqv _) v)
        rw [hrel]
        exact hbc_le _
    ext v
    simp [mem_reps_iff, hrep_eq]
  rw [hfix]
  let S := Finset.univ.filter fun v : Fin 19 => blockColor k v = v
  let S1 := S.filter fun v => v.val < 10
  let S2 := S.filter fun v => ¬ v.val < 10
  have hsp : S.card = S1.card + S2.card :=
    (Finset.card_filter_add_card_filter_not (p := fun v : Fin 19 => v.val < 10)).symm
  have hS1 : S1.card = k.val + 1 := by
    rw [← Finset.card_range (k.val + 1)]
    symm
    refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_range] at ht
      have ht10 : t < 10 := by omega
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ht10⟩
      simp [blockColor, ht10, Nat.mod_eq_of_lt ht]
    · intro t1 _ t2 _ heq
      exact congrArg Fin.val heq
    · intro v hv
      rcases Finset.mem_filter.1 hv with ⟨hvS, hv10⟩
      have hbc := congrArg Fin.val (Finset.mem_filter.1 hvS).2
      simp only [blockColor, hv10, ↓reduceDIte] at hbc
      have hlt := Nat.mod_lt v.val (by omega : 0 < k.val + 1)
      exact ⟨v.val, Finset.mem_range.2 (by omega), Fin.ext rfl⟩
  have hS2 : S2.card = 9 - earActiveCount k := by
    have hact := card_earActive k
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 9))) (p := fun s : Fin 9 => earL s + k.val ≤ earR s)
    rw [Finset.card_univ, Fintype.card_fin, hact] at hcomp
    have hinact : (Finset.univ.filter fun s : Fin 9 => ¬ earL s + k.val ≤ earR s).card =
        9 - earActiveCount k := by omega
    rw [← hinact]
    symm
    refine Finset.card_bij (fun s _ => ⟨10 + s.val, by omega⟩) ?_ ?_ ?_
    · intro s hs
      have hns := (Finset.mem_filter.1 hs).2
      have h10 : ¬ 10 + s.val < 10 := by omega
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, h10⟩
      have hsub : (⟨10 + s.val - 10, by omega⟩ : Fin 9) = s := Fin.ext (by dsimp; omega)
      simp [blockColor, hns]
    · intro s1 _ s2 _ heq
      have := congrArg Fin.val heq
      dsimp at this
      exact Fin.ext (by omega)
    · intro v hv
      rcases Finset.mem_filter.1 hv with ⟨hvS, hv10⟩
      let s : Fin 9 := ⟨v.val - 10, by omega⟩
      have hns : ¬ earL s + k.val ≤ earR s := by
        intro hle
        have hbc : blockColor k v = ⟨(earL s + k.val) % (k.val + 1),
            by have := Nat.mod_lt (earL s + k.val) (by omega : 0 < k.val + 1); omega⟩ := by
          unfold blockColor; rw [dif_neg hv10]; dsimp; rw [if_pos hle]
        have heq := congrArg Fin.val (hbc.symm.trans (Finset.mem_filter.1 hvS).2)
        dsimp at heq
        have := Nat.mod_lt (earL s + k.val) (by omega : 0 < k.val + 1)
        omega
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, hns⟩, Fin.ext (by dsimp [s]; omega)⟩
  have hle : earActiveCount k ≤ 9 := by unfold earActiveCount; split_ifs <;> omega
  change S.card = _
  rw [hsp, hS1, hS2, card_blockEdges]
  omega

private noncomputable def counterBlocks (K : Type) [Field K] (k : Fin 9) : PArr K 19 :=
  arrOf K (blockEdges k)

private noncomputable def counterArr (K : Type) [Field K] : PArr K 19 :=
  arrOf K allEdges

private lemma counterArr_hyp (K : Type) [Field K] :
    ∀ H ∈ counterArr K, Module.finrank K H + 1 = 19 := by
  classical
  intro H hH
  rcases Finset.mem_image.1 hH with ⟨p, hp, rfl⟩
  exact finrank_hyp K (ne_of_lt (lt_of_edgeLabel_isSome (Finset.mem_filter.1 hp).2))

private lemma pEarlier_counterBlocks (K : Type) [Field K] (k : Fin 9) :
    pEarlier (counterBlocks K) k = arrOf K (earlierEdges k) := by
  classical
  ext H
  simp only [pEarlier, counterBlocks, arrOf, earlierEdges, blockEdges, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hjk, p, hp, rfl⟩
    exact ⟨p, ⟨j, hjk, hp⟩, rfl⟩
  · rintro ⟨p, ⟨j, hjk, hp⟩, rfl⟩
    exact ⟨j, hjk, p, hp, rfl⟩

private lemma mod_ne_of_add {m d a : ℕ} (hd0 : 0 < d) (hdm : d < m) :
    a % m ≠ (a + d) % m := by
  intro heq
  have hdiv : a + d = m * ((a + d) / m) + (a + d) % m := (Nat.div_add_mod (a + d) m).symm
  have hdiv2 : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have hq : a / m < (a + d) / m := by
    by_contra hle
    have : m * ((a + d) / m) ≤ m * (a / m) := Nat.mul_le_mul_left m (by omega)
    omega
  have : m * (a / m + 1) ≤ m * ((a + d) / m) := Nat.mul_le_mul_left m hq
  have : m * (a / m) + m ≤ m * ((a + d) / m) := by simpa [Nat.mul_add] using this
  omega

private lemma mem_quotEdges_earlier_eq (k : Fin 9) {u v : Fin 19} :
    ordPair u v ∈ quotEdges (earlierEdges k) (@Eq (Fin 19)) (eq_eqv 19) ↔
      (ordPair u v) ∈ earlierEdges k := by
  classical
  simp only [quotEdges, Finset.mem_image, Finset.mem_filter, rep_eq_self]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨p, ⟨hp, _⟩, heq⟩
    rcases (Finset.mem_filter.1 hp).2 with ⟨j, _, hlbl⟩
    have hlt := lt_of_edgeLabel_isSome (Option.isSome_iff_exists.2 ⟨_, hlbl⟩)
    rwa [← heq, ordPair_of_lt hlt]
  · rcases (Finset.mem_filter.1 h).2 with ⟨j, _, hlbl⟩
    have hlt := lt_of_edgeLabel_isSome (Option.isSome_iff_exists.2 ⟨_, hlbl⟩)
    exact ⟨ordPair u v, ⟨h, ne_of_lt hlt⟩, ordPair_of_lt hlt⟩

private lemma earlier_adj_iff (k : Fin 9) {u v : Fin 19} :
    ordPair u v ∈ earlierEdges k ↔
      (u.val < 10 ∧ v.val < 10 ∧ u ≠ v ∧ u.val ≤ v.val + k.val ∧ v.val ≤ u.val + k.val) ∨
      (∃ s : Fin 9, (u.val = 10 + s.val ∧ earL s ≤ v.val ∧ v.val ≤ earR s ∧
          v.val < earL s + k.val) ∨
        (v.val = 10 + s.val ∧ earL s ≤ u.val ∧ u.val ≤ earR s ∧
          u.val < earL s + k.val)) := by
  have one_dir : ∀ a b : Fin 19, a ≤ b →
      ((a, b) ∈ earlierEdges k ↔
        (a.val < 10 ∧ b.val < 10 ∧ a ≠ b ∧ b.val ≤ a.val + k.val) ∨
        ∃ s : Fin 9, b.val = 10 + s.val ∧ earL s ≤ a.val ∧ a.val ≤ earR s ∧
          a.val < earL s + k.val) := by
    intro a b hab
    simp only [earlierEdges, Finset.mem_filter, Finset.mem_univ, true_and, edgeLabel_eq_some_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hjk, ⟨hb10, hba⟩ | ⟨s, hb, ha, har⟩⟩
      · exact Or.inl ⟨by omega, hb10, fun h => by subst h; omega, by omega⟩
      · exact Or.inr ⟨s, hb, by omega, har, by omega⟩
    · rintro (⟨_, hb10, hne, hle⟩ | ⟨s, hb, hal, har, hlt⟩)
      · have halt : a.val < b.val := lt_of_le_of_ne hab (Fin.val_ne_of_ne hne)
        exact ⟨⟨b.val - a.val - 1, by omega⟩, Fin.lt_def.2 (by dsimp; omega),
          Or.inl ⟨hb10, by dsimp; omega⟩⟩
      · exact ⟨⟨a.val - earL s, by omega⟩, Fin.lt_def.2 (by dsimp; omega),
          Or.inr ⟨s, hb, by dsimp; omega, har⟩⟩
  unfold ordPair
  split_ifs with hle
  · rw [one_dir u v hle]
    have hle' : u.val ≤ v.val := hle
    refine ⟨?_, ?_⟩
    · rintro (⟨hu, hv, hne, h⟩ | ⟨s, hs⟩)
      · exact Or.inl ⟨hu, hv, hne, by omega, h⟩
      · exact Or.inr ⟨s, Or.inr hs⟩
    · rintro (⟨hu, hv, hne, _, h⟩ | ⟨s, ⟨hu, _, hvr, _⟩ | hs⟩)
      · exact Or.inl ⟨hu, hv, hne, h⟩
      · have := (earL_le_earR s).2.1
        omega
      · exact Or.inr ⟨s, hs⟩
  · have hvu : v ≤ u := le_of_not_ge hle
    rw [one_dir v u hvu]
    have hvu' : v.val ≤ u.val := hvu
    refine ⟨?_, ?_⟩
    · rintro (⟨hv, hu, hne, h⟩ | ⟨s, hs⟩)
      · exact Or.inl ⟨hu, hv, hne.symm, h, by omega⟩
      · exact Or.inr ⟨s, Or.inl hs⟩
    · rintro (⟨hu, hv, hne, h, _⟩ | ⟨s, hs | ⟨hv, _, hur, _⟩⟩)
      · exact Or.inl ⟨hv, hu, hne.symm, h⟩
      · exact Or.inr ⟨s, hs⟩
      · have := (earL_le_earR s).2.1
        omega

private lemma isMAT_counterArr (K : Type) [Field K]
    (hι : ∃ ι : Fin 9 → K, Function.Injective ι) :
    PIsMAT (counterArr K) (counterBlocks K) := by
  classical
  rcases hι with ⟨ι, hι_inj⟩
  have hblk_lt : ∀ k (p : Fin 19 × Fin 19), p ∈ blockEdges k → p.1 < p.2 := fun k p hp =>
    lt_of_edgeLabel_isSome (Option.isSome_iff_exists.2 ⟨_, (Finset.mem_filter.1 hp).2⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc : (counterBlocks K k).card = 0 := by rw [hemp, Finset.card_empty]
    rw [counterBlocks, card_arrOf K (hblk_lt k), card_blockEdges] at hc
    omega
  · intro i j hij
    rw [Finset.disjoint_left]
    intro H hHi hHj
    rcases Finset.mem_image.1 hHi with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 hHj with ⟨q, hq, hpq⟩
    have h1 := hblk_lt i p hp
    have h2 := hblk_lt j q hq
    have hop := (hyp_eq_iff K (ne_of_lt h1) (ne_of_lt h2)).1 hpq.symm
    rw [ordPair_of_lt h1, ordPair_of_lt h2] at hop
    have hpq' : p = q := Prod.ext (congrArg Prod.fst hop) (congrArg Prod.snd hop)
    subst hpq'
    have hli := (Finset.mem_filter.1 hp).2
    have hlj := (Finset.mem_filter.1 hq).2
    exact hij (Option.some.inj (hli.symm.trans hlj))
  · intro H
    simp only [counterArr, counterBlocks, arrOf, allEdges, blockEdges, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    exact ⟨fun ⟨p, ⟨i, hi⟩, hH⟩ => ⟨i, p, hi, hH⟩, fun ⟨i, p, hi, hH⟩ => ⟨p, ⟨i, hi⟩, hH⟩⟩
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · rw [counterBlocks, pInter_arrOf, finrank_constFlat K (edgeRel_eqv _),
        card_reps_blockEdges, card_arrOf K (hblk_lt k)]
      have hle : (blockEdges k).card ≤ 19 := by
        rw [card_blockEdges]
        unfold earActiveCount
        split_ifs <;> omega
      omega
    · let x : Fin 19 → K := fun v =>
        if hv : v.val < 10 then
          ι ⟨v.val % (k.val + 1), by have := Nat.mod_lt v.val (by omega : 0 < k.val + 1); omega⟩
        else
          let s : Fin 9 := ⟨v.val - 10, by omega⟩
          ι ⟨(earL s + k.val) % (k.val + 1),
            by have := Nat.mod_lt (earL s + k.val) (by omega : 0 < k.val + 1); omega⟩
      refine ⟨x, ?_, ?_⟩
      · simp only [counterBlocks, pInter, arrOf, Submodule.mem_finsetInf, Finset.mem_image,
          id_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_hyp]
        intro p hp
        rcases edgeLabel_eq_some_iff.1 (Finset.mem_filter.1 hp).2 with
          ⟨hb10, hba⟩ | ⟨s, hb, ha, har⟩
        · have ha10 : p.1.val < 10 := by omega
          simp only [x, ha10, hb10, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp
          have : p.2.val = p.1.val + (k.val + 1) := by omega
          rw [this, Nat.add_mod_right]
        · have ha10 : p.1.val < 10 := by have := (earL_le_earR s).2.1; omega
          have hb10 : ¬ p.2.val < 10 := by omega
          have hs : (⟨p.2.val - 10, by omega⟩ : Fin 9) = s := Fin.ext (by dsimp; omega)
          simp only [x, ha10, hb10, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp; rw [hs, ha])
      · rw [pEarlier_counterBlocks]
        intro H hH
        rcases Finset.mem_image.1 hH with ⟨p, hp, rfl⟩
        rw [mem_hyp]
        rcases (Finset.mem_filter.1 hp).2 with ⟨j, hjk, hlbl⟩
        intro hxeq
        rcases edgeLabel_eq_some_iff.1 hlbl with ⟨hb10, hba⟩ | ⟨s, hb, ha, _⟩
        · have ha10 : p.1.val < 10 := by omega
          have hmod : p.1.val % (k.val + 1) = p.2.val % (k.val + 1) := by
            have := hxeq
            simp only [x, ha10, hb10, ↓reduceDIte] at this
            exact congrArg Fin.val (hι_inj this)
          have hadd : p.2.val = p.1.val + (j.val + 1) := by omega
          rw [hadd] at hmod
          exact mod_ne_of_add (by omega) (by omega) hmod
        · have ha10 : p.1.val < 10 := by have := (earL_le_earR s).2.1; omega
          have hb10 : ¬ p.2.val < 10 := by omega
          have hs : (⟨p.2.val - 10, by omega⟩ : Fin 9) = s := Fin.ext (by dsimp; omega)
          have hmod : p.1.val % (k.val + 1) = (earL s + k.val) % (k.val + 1) := by
            have := hxeq
            simp only [x, ha10, hb10, ↓reduceDIte, hs] at this
            exact congrArg Fin.val (hι_inj this)
          have hadd : earL s + k.val = p.1.val + (k.val - j.val) := by omega
          rw [hadd] at hmod
          exact mod_ne_of_add (by omega) (by omega) hmod
    · intro H hH
      rw [pEarlier_counterBlocks]
      rcases Finset.mem_image.1 hH with ⟨p, hp, rfl⟩
      have hplt : p.1 < p.2 := hblk_lt k p hp
      let srel := mergeRel (@Eq (Fin 19)) p.1 p.2
      have hseqv : Equivalence srel := mergeRel_eqv (eq_eqv 19) p.1 p.2
      have hhyp_eq : hyp K p.1 p.2 = constFlat K srel := by
        ext x
        simp only [mem_hyp, mem_constFlat, srel, mergeRel]
        refine ⟨fun hx a b h => ?_, fun hx =>
          hx p.1 p.2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)⟩
        rcases h with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> simp [hx]
      have hreps_eq : ∀ v : Fin 19, v ∈ reps (@Eq (Fin 19)) (eq_eqv 19) := fun v =>
        (mem_reps_iff (eq_eqv 19)).2 (rep_eq_self v)
      have hmerge := card_quotEdges_merge (earlierEdges k) (eq_eqv 19) hseqv
        (hreps_eq p.1) (hreps_eq p.2) hplt (fun _ _ => Iff.rfl)
      have hnot_in : (p.1, p.2) ∉ quotEdges (earlierEdges k) (@Eq (Fin 19)) (eq_eqv 19) := by
        rw [← ordPair_of_lt hplt, mem_quotEdges_earlier_eq, ordPair_of_lt hplt]
        intro hmem
        rcases (Finset.mem_filter.1 hmem).2 with ⟨j, hjk, hlj⟩
        have hlk := (Finset.mem_filter.1 hp).2
        exact ne_of_lt hjk (Option.some.inj (hlj.symm.trans hlk))
      have hqtop : (quotEdges (earlierEdges k) (@Eq (Fin 19)) (eq_eqv 19)).card =
          (earlierEdges k).card := by
        have h1 := card_pRestrict_arrOf_constFlat K (earlierEdges k) (eq_eqv 19)
        rw [constFlat_eq_top] at h1
        have htop_r : pRestrict (arrOf K (earlierEdges k)) ⊤ = arrOf K (earlierEdges k) := by
          ext Q
          simp only [pRestrict, Finset.mem_image, Finset.mem_filter, top_inf_eq]
          refine ⟨fun ⟨_, h, hQ⟩ => hQ ▸ h.1, fun hQ => ⟨Q, ⟨hQ, fun htop => ?_⟩, rfl⟩⟩
          rcases Finset.mem_image.1 hQ with ⟨q, hq, rfl⟩
          rcases (Finset.mem_filter.1 hq).2 with ⟨j, _, hlj⟩
          have hd :=
            finrank_hyp K (ne_of_lt (lt_of_edgeLabel_isSome (Option.isSome_iff_exists.2 ⟨_, hlj⟩)))
          have ht : Module.finrank K (hyp K q.1 q.2) = 19 := by
            rw [eq_top_iff.2 htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
          omega
        rw [htop_r] at h1
        exact h1.symm.trans (card_arrOf K fun q hq => by
          rcases (Finset.mem_filter.1 hq).2 with ⟨j, _, hlj⟩
          exact lt_of_edgeLabel_isSome (Option.isSome_iff_exists.2 ⟨_, hlj⟩))
      have hearl_card : (arrOf K (earlierEdges k)).card = (earlierEdges k).card :=
        card_arrOf K fun q hq => by
          rcases (Finset.mem_filter.1 hq).2 with ⟨j, _, hlj⟩
          exact lt_of_edgeLabel_isSome (Option.isSome_iff_exists.2 ⟨_, hlj⟩)
      rw [hearl_card, hhyp_eq, card_pRestrict_arrOf_constFlat K (earlierEdges k) hseqv,
        ← hqtop, hmerge, if_neg hnot_in, add_zero]
      congr 1
      have hcn : (commonNbrs (earlierEdges k) (@Eq (Fin 19)) (eq_eqv 19) p.1 p.2).card =
          k.val := by
        rcases edgeLabel_eq_some_iff.1 (Finset.mem_filter.1 hp).2 with
          ⟨hb10, hba⟩ | ⟨s, hb, ha, har⟩
        · rw [← Finset.card_range k.val]
          symm
          refine Finset.card_bij
            (fun t ht => ⟨p.1.val + 1 + t, by rw [Finset.mem_range] at ht; omega⟩) ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_range] at ht
            refine Finset.mem_filter.2 ⟨hreps_eq _, ?_, ?_⟩
            · rw [mem_quotEdges_earlier_eq, earlier_adj_iff]
              exact Or.inl ⟨by omega, by dsimp; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                by dsimp; omega, by dsimp; omega⟩
            · rw [mem_quotEdges_earlier_eq, earlier_adj_iff]
              exact Or.inl ⟨hb10, by dsimp; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                by dsimp; omega, by dsimp; omega⟩
          · intro t1 _ t2 _ heq
            have := congrArg Fin.val heq
            dsimp at this
            omega
          · intro w hw
            rcases (Finset.mem_filter.1 hw).2 with ⟨hw1, hw2⟩
            rw [mem_quotEdges_earlier_eq, earlier_adj_iff] at hw1 hw2
            have hw_mid : p.1.val < w.val ∧ w.val < p.2.val := by
              rcases hw1 with ⟨_, hw10, hne1, h1a, h1b⟩ | ⟨s1, hs1⟩
              · rcases hw2 with ⟨_, _, hne2, h2a, h2b⟩ | ⟨s2, hs2⟩
                · have hne1' : p.1.val ≠ w.val := Fin.val_ne_of_ne hne1
                  have hne2' : p.2.val ≠ w.val := Fin.val_ne_of_ne hne2
                  omega
                · rcases hs2 with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> omega
              · rcases hw2 with ⟨_, hw10, _, _, _⟩ | ⟨s2, hs2⟩
                · rcases hs1 with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> omega
                · rcases hs1 with ⟨h, _, _, _⟩ | ⟨hw', h1l, _, h1u⟩
                  · omega
                  · rcases hs2 with ⟨h, _, _, _⟩ | ⟨hw'', _, _, h2u⟩
                    · omega
                    · have hs12 : s1 = s2 := Fin.ext (by omega)
                      subst hs12
                      omega
            exact ⟨w.val - p.1.val - 1, Finset.mem_range.2 (by omega),
              Fin.ext (by dsimp; omega)⟩
        · rw [← Finset.card_range k.val]
          symm
          refine Finset.card_bij
            (fun t ht => ⟨earL s + t, by
              rw [Finset.mem_range] at ht
              have := (earL_le_earR s).2.1
              omega⟩) ?_ ?_ ?_
          · intro t ht
            rw [Finset.mem_range] at ht
            have ha10 : p.1.val < 10 := by have := (earL_le_earR s).2.1; omega
            refine Finset.mem_filter.2 ⟨hreps_eq _, ?_, ?_⟩
            · rw [mem_quotEdges_earlier_eq, earlier_adj_iff]
              exact Or.inl ⟨ha10, by dsimp; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                by dsimp; omega, by dsimp; omega⟩
            · rw [mem_quotEdges_earlier_eq, earlier_adj_iff]
              exact Or.inr ⟨s, Or.inl ⟨hb, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
          · intro t1 _ t2 _ heq
            have := congrArg Fin.val heq
            dsimp at this
            omega
          · intro w hw
            rcases (Finset.mem_filter.1 hw).2 with ⟨_, hw2⟩
            rw [mem_quotEdges_earlier_eq, earlier_adj_iff] at hw2
            rcases hw2 with ⟨hb10, _, _, _, _⟩ | ⟨s', ⟨hb', hwl, _, hwu⟩ | ⟨_, hbl, hbr, _⟩⟩
            · omega
            · have hs' : s' = s := Fin.ext (by omega)
              rw [hs'] at hwl hwu
              exact ⟨w.val - earL s, Finset.mem_range.2 (by omega),
                Fin.ext (by dsimp; omega)⟩
            · have := (earL_le_earR s').2.1
              omega
      exact hcn

private lemma finrank_pInter_counterArr (K : Type) [Field K] :
    Module.finrank K (pInter (counterArr K)) = 1 := by
  have hall : ∀ v : Fin 19, edgeRel allEdges 0 v := by
    have hcore : ∀ v : Fin 19, v.val < 10 → edgeRel allEdges 0 v := fun v hv => by
      by_cases h0 : v = 0
      · subst h0; exact Relation.EqvGen.refl 0
      · have hvpos : 0 < v.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne h0)
        exact Relation.EqvGen.rel 0 v (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          edgeLabel_isSome_iff.2 (Or.inl ⟨hvpos, hv⟩)⟩)
    intro v
    by_cases hv : v.val < 10
    · exact hcore v hv
    · let s : Fin 9 := ⟨v.val - 10, by omega⟩
      rcases earL_le_earR s with ⟨hlr, hr10, _⟩
      let c : Fin 19 := ⟨earL s, by omega⟩
      have hedge : (c, v) ∈ allEdges := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        edgeLabel_isSome_iff.2 (Or.inr ⟨s, by simp [s]; omega, le_rfl, hlr⟩)⟩
      exact Relation.EqvGen.trans 0 c v (hcore c (by simp [c]; omega))
        (Relation.EqvGen.rel c v hedge)
  have hreps : reps (edgeRel allEdges) (edgeRel_eqv allEdges) = {0} := by
    ext v
    rw [mem_reps_iff, Finset.mem_singleton]
    have hrep0 : rep (edgeRel allEdges) (edgeRel_eqv allEdges) v = 0 :=
      le_antisymm (rep_le_of_rel (edgeRel_eqv _) (Relation.EqvGen.symm _ _ (hall v)))
        (Fin.zero_le _)
    rw [hrep0]
    exact eq_comm
  rw [counterArr, pInter_arrOf, finrank_constFlat K (edgeRel_eqv _), hreps, Finset.card_singleton]

private def counterExp (j : ℕ) : ℕ :=
  if j ≤ 3 then j + 1
  else if j ≤ 8 then 5
  else if j ≤ 10 then 6
  else if j ≤ 13 then 7
  else if j ≤ 16 then 8
  else 9

private lemma pMatExp_counterBlocks (K : Type) [Field K] {j : ℕ} (hj : j < 18) :
    pMatExp (counterBlocks K) 18 j = counterExp j := by
  classical
  unfold pMatExp
  have hcard : ∀ k : Fin 9, (counterBlocks K k).card = (9 - k.val) + earActiveCount k := fun k =>
    (card_arrOf K fun p hp =>
      lt_of_edgeLabel_isSome (Option.isSome_iff_exists.2 ⟨_, (Finset.mem_filter.1
        hp).2⟩)).trans (card_blockEdges k)
  have hiff : ∀ k : Fin 9, 18 - j ≤ (counterBlocks K k).card ↔ k.val < counterExp j := by
    intro k
    rw [hcard k]
    unfold earActiveCount counterExp
    split_ifs <;> omega
  have hle : counterExp j ≤ 9 := by unfold counterExp; split_ifs <;> omega
  rw [← Finset.card_range (counterExp j)]
  symm
  refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_range] at ht
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff _).2 ht⟩
  · intro t1 _ t2 _ heq
    exact congrArg Fin.val heq
  · intro k hk
    have hlt := (hiff k).1 (Finset.mem_filter.1 hk).2
    exact ⟨k.val, Finset.mem_range.2 hlt, Fin.ext rfl⟩

/-! ### Section 4: Proof that `𝒜(G₁₉)` is not flag-accurate over any field -/

private noncomputable def alive (r : Fin 19 → Fin 19 → Prop) : Finset (Fin 9) := by
  classical
  exact Finset.univ.filter fun s =>
    ∀ c : Fin 19, c.val < 10 → ¬ r c ⟨10 + s.val, by omega⟩

private noncomputable def coreReps (r : Fin 19 → Fin 19 → Prop)
    (hr : Equivalence r) : Finset (Fin 19) := by
  classical
  exact (reps r hr).filter fun c => c.val < 10

private def hits (r : Fin 19 → Fin 19 → Prop) (c : Fin 19) (s : Fin 9) : Prop :=
  ∃ x : Fin 19, x.val < 10 ∧ r x c ∧ earL s ≤ x.val ∧ x.val ≤ earR s

private noncomputable def sharedEars (r : Fin 19 → Fin 19 → Prop)
    (u v : Fin 19) : Finset (Fin 9) := by
  classical
  exact (alive r).filter fun s => hits r u s ∧ hits r v s

private def earVert (s : Fin 9) : Fin 19 := ⟨10 + s.val, by omega⟩

private lemma ear_isolated_of_sub {Es : Finset (Fin 19 × Fin 19)} (hsub : Es ⊆ allEdges)
    {s : Fin 9} (hs : s ∈ alive (edgeRel Es)) {v : Fin 19}
    (hrel : edgeRel Es (earVert s) v) : v = earVert s := by
  classical
  have hno_core : ∀ c : Fin 19, c.val < 10 → ¬ edgeRel Es c (earVert s) :=
    (Finset.mem_filter.1 hs).2
  have step : ∀ a b, edgeRel Es a b →
      (a = earVert s → b = earVert s) ∧ (b = earVert s → a = earVert s) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      have hx_lt : x.val < 10 := by
        have hxy_is : (edgeLabel x y).isSome := (Finset.mem_filter.1 (hsub hxy)).2
        rcases edgeLabel_isSome_iff.1 hxy_is with ⟨h1, h2⟩ | ⟨s', _, _, hxr⟩
        · omega
        · have := (earL_le_earR s').2.1; omega
      refine ⟨fun hx => ?_, fun hy => ?_⟩
      · have : x.val = 10 + s.val := congrArg Fin.val hx
        omega
      · exact False.elim (hno_core x hx_lt (hy ▸ Relation.EqvGen.rel x y hxy))
    | refl _ => exact ⟨id, id⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      exact ⟨fun h => ih2.1 (ih1.1 h), fun h => ih1.2 (ih2.2 h)⟩
  exact (step _ _ hrel).1 rfl

private lemma noncore_rep_iff {Es : Finset (Fin 19 × Fin 19)} (hsub : Es ⊆ allEdges)
    {v : Fin 19} :
    v ∈ reps (edgeRel Es) (edgeRel_eqv Es) ∧ ¬ v.val < 10 ↔
      ∃ s ∈ alive (edgeRel Es), v = earVert s := by
  classical
  let r := edgeRel Es
  let hr := edgeRel_eqv Es
  refine ⟨fun ⟨hv, hv10⟩ => ?_, ?_⟩
  · let s : Fin 9 := ⟨v.val - 10, by omega⟩
    have hvs : v = earVert s := Fin.ext (by simp [earVert, s]; omega)
    refine ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, fun c hc hrel => ?_⟩, hvs⟩
    have hle : rep r hr v ≤ c := rep_le_of_rel hr (hr.symm (hvs ▸ hrel))
    rw [(mem_reps_iff hr).1 hv] at hle
    exact hv10 (lt_of_le_of_lt hle hc)
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(mem_reps_iff hr).2 ?_, by simp [earVert]⟩
    exact ear_isolated_of_sub hsub hs (rel_rep hr (earVert s))

private lemma card_coreReps_add_alive {Es : Finset (Fin 19 × Fin 19)} (hsub : Es ⊆ allEdges) :
    (coreReps (edgeRel Es) (edgeRel_eqv Es)).card + (alive (edgeRel Es)).card =
      (reps (edgeRel Es) (edgeRel_eqv Es)).card := by
  classical
  let r := edgeRel Es
  let hr := edgeRel_eqv Es
  have hsp := Finset.card_filter_add_card_filter_not
    (s := reps r hr) (p := fun c : Fin 19 => c.val < 10)
  suffices h : ((reps r hr).filter fun c => ¬ c.val < 10).card = (alive r).card by
    change ((reps r hr).filter fun c => c.val < 10).card + (alive r).card = (reps r hr).card
    omega
  symm
  refine Finset.card_bij (fun s _ => earVert s) ?_ ?_ ?_
  · intro s hs
    have hp := (noncore_rep_iff hsub).2 ⟨s, hs, rfl⟩
    exact Finset.mem_filter.2 hp
  · intro s1 _ s2 _ heq
    have := congrArg Fin.val heq
    simp only [earVert] at this
    exact Fin.ext (by omega)
  · intro v hv
    rcases (noncore_rep_iff hsub).1 (Finset.mem_filter.1 hv) with ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩

private lemma mem_quotEdges_allEdges_iff {Es : Finset (Fin 19 × Fin 19)} (hsub : Es ⊆ allEdges)
    {a b : Fin 19} (ha : a ∈ reps (edgeRel Es) (edgeRel_eqv Es))
    (hb : b ∈ reps (edgeRel Es) (edgeRel_eqv Es)) :
    ordPair a b ∈ quotEdges allEdges (edgeRel Es) (edgeRel_eqv Es) ↔
      (a.val < 10 ∧ b.val < 10 ∧ a ≠ b) ∨
      (a.val < 10 ∧ ∃ s ∈ alive (edgeRel Es), b = earVert s ∧ hits (edgeRel Es) a s) ∨
      (b.val < 10 ∧ ∃ s ∈ alive (edgeRel Es), a = earVert s ∧ hits (edgeRel Es) b s) := by
  classical
  let r := edgeRel Es
  let hr := edgeRel_eqv Es
  have hrepa : rep r hr a = a := (mem_reps_iff hr).1 ha
  have hrepb : rep r hr b = b := (mem_reps_iff hr).1 hb
  refine ⟨fun hmem => ?_, fun h => ?_⟩
  · rcases Finset.mem_image.1 hmem with ⟨p, hp, hpq⟩
    rcases Finset.mem_filter.1 hp with ⟨hpE, hnr⟩
    rcases edgeLabel_isSome_iff.1 (Finset.mem_filter.1 hpE).2 with
      ⟨_, hp2⟩ | ⟨s, hp2, hpl, hpr⟩
    · have hr1 : (rep r hr p.1).val < 10 :=
      lt_of_le_of_lt (rep_le_of_rel hr (hr.refl p.1)) (by omega)
      have hr2 : (rep r hr p.2).val < 10 := lt_of_le_of_lt (rep_le_of_rel hr (hr.refl p.2)) hp2
      have hne : rep r hr p.1 ≠ rep r hr p.2 := fun hc => hnr ((rep_eq_iff hr).1 hc)
      rcases ordPair_eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1 ▸ hr1, h2 ▸ hr2, fun hc => hne (h1.trans (hc.trans h2.symm))⟩
      · exact Or.inl ⟨h2 ▸ hr2, h1 ▸ hr1, fun hc => hne (h1.trans (hc.symm.trans h2.symm))⟩
    · have hp1_10 : p.1.val < 10 := by have := (earL_le_earR s).2.1; omega
      have hr1 : (rep r hr p.1).val < 10 :=
        lt_of_le_of_lt (rep_le_of_rel hr (hr.refl p.1)) hp1_10
      have hp2s : p.2 = earVert s := Fin.ext (by simp [earVert, hp2])
      by_cases hr2 : (rep r hr p.2).val < 10
      · have hne : rep r hr p.1 ≠ rep r hr p.2 := fun hc => hnr ((rep_eq_iff hr).1 hc)
        rcases ordPair_eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1 ▸ hr1, h2 ▸ hr2, fun hc => hne (h1.trans (hc.trans h2.symm))⟩
        · exact Or.inl ⟨h2 ▸ hr2, h1 ▸ hr1, fun hc => hne (h1.trans (hc.symm.trans h2.symm))⟩
      · rcases (noncore_rep_iff hsub).1 ⟨rep_mem_reps hr p.2, hr2⟩ with ⟨s', hs', hs'eq⟩
        have heq_p2 : p.2 = earVert s' :=
          ear_isolated_of_sub hsub hs' (hs'eq ▸ hr.symm (rel_rep hr p.2))
        have hss' : s = s' := Fin.ext (by
          have := congrArg Fin.val (hp2s.symm.trans heq_p2)
          simp only [earVert] at this; omega)
        subst hss'
        rcases ordPair_eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1 ▸ hr1, s, hs', h2.symm.trans hs'eq,
            p.1, hp1_10, by rw [← h1]; exact rel_rep hr p.1, hpl, hpr⟩)
        · exact Or.inr (Or.inr ⟨h1 ▸ hr1, s, hs', h2.symm.trans hs'eq,
            p.1, hp1_10, by rw [← h1]; exact rel_rep hr p.1, hpl, hpr⟩)
  · rcases h with ⟨ha10, hb10, hne⟩ | ⟨_, s, hs, rfl, x, hx10, hxa, hxl, hxr⟩ |
      ⟨_, s, hs, rfl, x, hx10, hxb, hxl, hxr⟩
    · have hnr : ¬ r a b := fun hc => hne (hrepa.symm.trans ((rep_eq_of_rel hr hc).trans hrepb))
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, edgeLabel_isSome_iff.2 (Or.inl ⟨hlt, hb10⟩)⟩,
            hnr⟩, by rw [hrepa, hrepb]⟩
      · refine Finset.mem_image.2 ⟨(b, a), Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, edgeLabel_isSome_iff.2 (Or.inl ⟨hlt, ha10⟩)⟩,
            fun hc => hnr (hr.symm hc)⟩, by rw [hrepa, hrepb, ordPair_comm]⟩
    · have hnr : ¬ r x (earVert s) := (Finset.mem_filter.1 hs).2 x hx10
      refine Finset.mem_image.2 ⟨(x, earVert s), Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
          edgeLabel_isSome_iff.2 (Or.inr ⟨s, rfl, hxl, hxr⟩)⟩, hnr⟩, ?_⟩
      rw [(rep_eq_of_rel hr hxa).trans hrepa, hrepb]
    · have hnr : ¬ r x (earVert s) := (Finset.mem_filter.1 hs).2 x hx10
      refine Finset.mem_image.2 ⟨(x, earVert s), Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
          edgeLabel_isSome_iff.2 (Or.inr ⟨s, rfl, hxl, hxr⟩)⟩, hnr⟩, ?_⟩
      rw [(rep_eq_of_rel hr hxb).trans hrepb, hrepa, ordPair_comm]

private lemma step_dichotomy {E1 E2 : Finset (Fin 19 × Fin 19)}
    (hE1 : E1 ⊆ allEdges) (hE2 : E2 ⊆ allEdges)
    (href : ∀ a b, edgeRel E1 a b → edgeRel E2 a b)
    (hcard : (reps (edgeRel E1) (edgeRel_eqv E1)).card =
      (reps (edgeRel E2) (edgeRel_eqv E2)).card + 1)
    {d : ℕ} (hdrop : (quotEdges allEdges (edgeRel E1) (edgeRel_eqv E1)).card =
      (quotEdges allEdges (edgeRel E2) (edgeRel_eqv E2)).card + d) :
    (∃ s ∈ alive (edgeRel E1), d ≤ earLen s ∧
      alive (edgeRel E2) = (by classical exact (alive (edgeRel E1)).erase s) ∧
      ∀ x y : Fin 19, x.val < 10 → y.val < 10 → (edgeRel E2 x y ↔ edgeRel E1 x y)) ∨
    (∃ u ∈ coreReps (edgeRel E1) (edgeRel_eqv E1),
      ∃ v ∈ coreReps (edgeRel E1) (edgeRel_eqv E1),
        u < v ∧
        ((coreReps (edgeRel E1) (edgeRel_eqv E1)).card - 1) +
          (sharedEars (edgeRel E1) u v).card = d ∧
        alive (edgeRel E2) = alive (edgeRel E1) ∧
        ∀ a b, edgeRel E2 a b ↔ mergeRel (edgeRel E1) u v a b) := by
  classical
  let r := edgeRel E1
  let hr := edgeRel_eqv E1
  let srel := edgeRel E2
  let hs := edgeRel_eqv E2
  obtain ⟨u, hu, v, hv, huv, hs_iff⟩ := exists_merge_of_refine hr hs href hcard
  have huvQ : (u, v) ∈ quotEdges allEdges r hr := merge_mem_quotEdges hE2 hr hu hv huv hs_iff
  have hmq := card_quotEdges_merge allEdges hr hs hu hv huv hs_iff
  rw [if_pos huvQ] at hmq
  have hd_eq : 1 + (commonNbrs allEdges r hr u v).card = d := by
    have h1 : (quotEdges allEdges r hr).card =
        (quotEdges allEdges srel hs).card + 1 + (commonNbrs allEdges r hr u v).card := hmq
    have h2 : (quotEdges allEdges r hr).card = (quotEdges allEdges srel hs).card + d := hdrop
    omega
  have huvQ' : ordPair u v ∈ quotEdges allEdges r hr := by rwa [ordPair_of_lt huv]
  rcases (mem_quotEdges_allEdges_iff hE1 hu hv).1 huvQ' with
    ⟨hu10, hv10, _⟩ | ⟨hu10, s, hsA, rfl, hhits_u⟩ | ⟨hv10, s, _, rfl, _⟩
  · right
    have huC : u ∈ coreReps r hr := Finset.mem_filter.2 ⟨hu, hu10⟩
    have hvC : v ∈ coreReps r hr := Finset.mem_filter.2 ⟨hv, hv10⟩
    refine ⟨u, huC, v, hvC, huv, ?_, ?_, hs_iff⟩
    · let C1 := ((coreReps r hr).erase u).erase v
      let C2 := (sharedEars r u v).image earVert
      have hcn_eq : commonNbrs allEdges r hr u v = C1 ∪ C2 := by
        ext w
        simp only [commonNbrs, Finset.mem_filter, Finset.mem_union, C1, C2, Finset.mem_erase,
          coreReps, sharedEars, Finset.mem_image]
        refine ⟨fun ⟨hw, hwu, hwv⟩ => ?_, fun h => ?_⟩
        · by_cases hw10 : w.val < 10
          · left
            have hneu : w ≠ u := fun hc => not_self_mem_quotEdges hr u (hc ▸ hwu)
            have hnev : w ≠ v := fun hc => not_self_mem_quotEdges hr v (hc ▸ hwv)
            exact ⟨hnev, hneu, hw, hw10⟩
          · right
            rcases (noncore_rep_iff hE1).1 ⟨hw, hw10⟩ with ⟨t, htA, rfl⟩
            have htu : hits r u t := by
              rcases (mem_quotEdges_allEdges_iff hE1 hu hw).1 hwu with
                ⟨_, h, _⟩ | ⟨_, t', _, heq, hh⟩ | ⟨h, _⟩
              · simp [earVert] at h
              · have : t' = t := Fin.ext (by
                  have := congrArg Fin.val heq; simp only [earVert] at this; omega)
                exact this ▸ hh
              · simp [earVert] at h
            have htv : hits r v t := by
              rcases (mem_quotEdges_allEdges_iff hE1 hv hw).1 hwv with
                ⟨_, h, _⟩ | ⟨_, t', _, heq, hh⟩ | ⟨h, _⟩
              · simp [earVert] at h
              · have : t' = t := Fin.ext (by
                  have := congrArg Fin.val heq; simp only [earVert] at this; omega)
                exact this ▸ hh
              · simp [earVert] at h
            exact ⟨t, ⟨htA, htu, htv⟩, rfl⟩
        · rcases h with ⟨hnev, hneu, hw, hw10⟩ | ⟨t, ⟨htA, htu, htv⟩, rfl⟩
          · exact ⟨hw,
              (mem_quotEdges_allEdges_iff hE1 hu hw).2 (Or.inl ⟨hu10, hw10, hneu.symm⟩),
              (mem_quotEdges_allEdges_iff hE1 hv hw).2 (Or.inl ⟨hv10, hw10, hnev.symm⟩)⟩
          · have hwt : earVert t ∈ reps r hr := ((noncore_rep_iff hE1).2 ⟨t, htA, rfl⟩).1
            exact ⟨hwt,
              (mem_quotEdges_allEdges_iff hE1 hu hwt).2 (Or.inr (Or.inl ⟨hu10, t, htA, rfl, htu⟩)),
              (mem_quotEdges_allEdges_iff hE1 hv hwt).2 (Or.inr (Or.inl ⟨hv10, t, htA, rfl, htv⟩))⟩
      have hdisj : Disjoint C1 C2 := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have hw10 : w.val < 10 := (Finset.mem_filter.1 (Finset.mem_erase.1
          (Finset.mem_erase.1 hw1).2).2).2
        rcases Finset.mem_image.1 hw2 with ⟨t, _, rfl⟩
        simp [earVert] at hw10
      have hC1 : C1.card + 2 = (coreReps r hr).card := by
        have hv' : v ∈ (coreReps r hr).erase u := Finset.mem_erase.2 ⟨ne_of_gt huv, hvC⟩
        have h1 : C1.card + 1 = ((coreReps r hr).erase u).card := Finset.card_erase_add_one hv'
        have h2 : ((coreReps r hr).erase u).card + 1 = (coreReps r hr).card :=
          Finset.card_erase_add_one huC
        omega
      have hC2 : C2.card = (sharedEars r u v).card :=
        Finset.card_image_of_injective _ fun t1 t2 heq => Fin.ext (by
          have := congrArg Fin.val heq; simp only [earVert] at this; omega)
      rw [hcn_eq, Finset.card_union_of_disjoint hdisj, hC2] at hd_eq
      change (coreReps r hr).card - 1 + (sharedEars r u v).card = d
      omega
    · ext t
      simp only [alive, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h c hc hrel => h c hc (href c _ hrel), fun h c hc hrel => ?_⟩
      rcases (hs_iff c (earVert t)).1 hrel with h1 | ⟨_, h2 | h2⟩
      · exact h c hc h1
      · exact h u hu10 (hr.symm h2)
      · exact h v hv10 (hr.symm h2)
  · left
    refine ⟨s, hsA, ?_, ?_, ?_⟩
    · let H := (coreReps r hr).filter fun w => hits r w s
      have huH : u ∈ H := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hu, hu10⟩, hhits_u⟩
      have hcn_sub : commonNbrs allEdges r hr u (earVert s) ⊆ H.erase u := by
        intro w hw
        rcases Finset.mem_filter.1 hw with ⟨hwR, hwu, hws⟩
        have hneu : w ≠ u := fun hc => not_self_mem_quotEdges hr u (hc ▸ hwu)
        have hvsR : earVert s ∈ reps r hr := hv
        rcases (mem_quotEdges_allEdges_iff hE1 hvsR hwR).1 hws with
          ⟨h, _⟩ | ⟨h, _⟩ | ⟨hw10, s', _, heq, hhw⟩
        · simp [earVert] at h
        · simp [earVert] at h
        · have hss' : s' = s := Fin.ext (by
            have := congrArg Fin.val heq; simp only [earVert] at this; omega)
          exact Finset.mem_erase.2 ⟨hneu, Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨hwR, hw10⟩, hss' ▸ hhw⟩⟩
      have hcn_le : 1 + (commonNbrs allEdges r hr u (earVert s)).card ≤ H.card := by
        have h1 := Finset.card_le_card hcn_sub
        have h2 := Finset.card_erase_add_one huH
        omega
      let I := (Finset.univ : Finset (Fin 19)).filter fun x =>
        x.val < 10 ∧ earL s ≤ x.val ∧ x.val ≤ earR s
      have hH_le_I : H.card ≤ I.card := by
        have hsubI : H ⊆ I.image (rep r hr) := by
          intro w hw
          rcases Finset.mem_filter.1 hw with ⟨hwC, x, hx10, hxw, hxl, hxr⟩
          exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx10, hxl, hxr⟩,
            (rep_eq_of_rel hr hxw).trans ((mem_reps_iff hr).1 (Finset.mem_filter.1 hwC).1)⟩
        exact (Finset.card_le_card hsubI).trans Finset.card_image_le
      have hI_card : I.card = earLen s := by
        rw [← Finset.card_range (earLen s)]
        symm
        refine Finset.card_bij
          (fun t ht => ⟨earL s + t, by
            rw [Finset.mem_range] at ht
            rcases earL_le_earR s with ⟨hlr, hr10, _⟩
            unfold earLen at ht
            omega⟩) ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_range] at ht
          rcases earL_le_earR s with ⟨hlr, hr10, _⟩
          unfold earLen at ht
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega,
            by dsimp; omega, by dsimp; omega⟩
        · intro t1 _ t2 _ heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        · intro x hx
          rcases (Finset.mem_filter.1 hx).2 with ⟨_, hxl, hxr⟩
          exact ⟨x.val - earL s, Finset.mem_range.2 (by unfold earLen; omega),
            Fin.ext (by dsimp; omega)⟩
      omega
    · ext t
      simp only [alive, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨fun hts => ?_, fun c hc hrel => h c hc (href c _ hrel)⟩,
        fun ⟨hts, h⟩ c hc hrel => ?_⟩
      · subst hts
        exact h u hu10 ((hs_iff u (earVert t)).2
          (Or.inr ⟨Or.inl (hr.refl u), Or.inr (hr.refl _)⟩))
      · rcases (hs_iff c (earVert t)).1 hrel with h1 | ⟨_, h2 | h2⟩
        · exact h c hc h1
        · exact h u hu10 (hr.symm h2)
        · have heq := ear_isolated_of_sub hE1 hsA (hr.symm h2)
          exact hts (Fin.ext (by
            have := congrArg Fin.val heq; simp only [earVert] at this; omega))
    · intro x y hx10 hy10
      rw [hs_iff]
      refine ⟨fun h => ?_, Or.inl⟩
      have hnot_s : ∀ z : Fin 19, z.val < 10 → ¬ r z (earVert s) := (Finset.mem_filter.1 hsA).2
      rcases h with h | ⟨hx | hx, hy | hy⟩
      · exact h
      · exact hr.trans hx (hr.symm hy)
      · exact False.elim (hnot_s y hy10 hy)
      · exact False.elim (hnot_s x hx10 hx)
      · exact False.elim (hnot_s x hx10 hx)
  · exfalso
    have : (earVert s).val < v.val := huv
    simp only [earVert] at this
    omega

private lemma ear_survives {E1 E2 : Finset (Fin 19 × Fin 19)}
    (hE1 : E1 ⊆ allEdges) (hE2 : E2 ⊆ allEdges)
    (href : ∀ a b, edgeRel E1 a b → edgeRel E2 a b)
    (hcard : (reps (edgeRel E1) (edgeRel_eqv E1)).card =
      (reps (edgeRel E2) (edgeRel_eqv E2)).card + 1)
    {d : ℕ} (hdrop : (quotEdges allEdges (edgeRel E1) (edgeRel_eqv E1)).card =
      (quotEdges allEdges (edgeRel E2) (edgeRel_eqv E2)).card + d)
    {s : Fin 9} (hs : s ∈ alive (edgeRel E1)) (hlen : earLen s < d) :
    s ∈ alive (edgeRel E2) := by
  classical
  rcases step_dichotomy hE1 hE2 href hcard hdrop with
    ⟨t, _, hdt, hal, _⟩ | ⟨_, _, _, _, _, _, hal, _⟩
  · rw [hal]
    exact Finset.mem_erase.2 ⟨fun hst => by subst hst; omega, hs⟩
  · rwa [hal]

private def isFarPair (x y : Fin 19) : Prop :=
  x.val ≤ 2 ∧ 7 ≤ y.val ∧ y.val < 10 ∧ ¬ (x.val = 2 ∧ y.val = 7)

private def isCornerPair (x y : Fin 19) : Prop :=
  x.val ≤ 1 ∧ (y.val = 8 ∨ y.val = 9)

private def CoreOnlyFarPairs (r : Fin 19 → Fin 19 → Prop) : Prop :=
  ∀ x y : Fin 19, x.val < 10 → y.val < 10 → x < y → r x y → isFarPair x y

private def InvHigh (Es : Finset (Fin 19 × Fin 19)) : Prop :=
  let r := edgeRel Es
  let hr := edgeRel_eqv Es
  (∀ s : Fin 9, s.val ≤ 6 → s ∈ alive r) ∧
  CoreOnlyFarPairs r ∧
  (∃ x y : Fin 19, isCornerPair x y ∧ r x y) ∧
  ((coreReps r hr).card = 8 →
    ((∃ y : Fin 19, y.val < 10 ∧ (⟨2, by omega⟩ : Fin 19) < y ∧ r ⟨2, by omega⟩ y) →
      (⟨8, by omega⟩ : Fin 9) ∉ alive r) ∧
    ((∃ x : Fin 19, x < (⟨7, by omega⟩ : Fin 19) ∧ r x ⟨7, by omega⟩) →
      (⟨7, by omega⟩ : Fin 9) ∉ alive r))

private lemma hits_of_mem (r : Fin 19 → Fin 19 → Prop)
    {c x : Fin 19} (hx10 : x.val < 10) (hxc : r x c) (s : Fin 9)
    (hl : earL s ≤ x.val) (hrr : x.val ≤ earR s) : hits r c s :=
  ⟨x, hx10, hxc, hl, hrr⟩

private lemma mem_sharedEars_of_mem {r : Fin 19 → Fin 19 → Prop}
    {u v x y : Fin 19} (hx10 : x.val < 10) (hy10 : y.val < 10)
    (hxu : r x u) (hyv : r y v) {s : Fin 9} (hs : s ∈ alive r)
    (hxl : earL s ≤ x.val) (hxr : x.val ≤ earR s)
    (hyl : earL s ≤ y.val) (hyr : y.val ≤ earR s) :
    s ∈ sharedEars r u v := by
  classical
  exact Finset.mem_filter.2 ⟨hs, hits_of_mem r hx10 hxu s hxl hxr,
    hits_of_mem r hy10 hyv s hyl hyr⟩

private lemma card_ge_two_of_mem {α : Type} {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : 2 ≤ S.card := by
  classical
  have hsub : ({a, b} : Finset α) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  simpa [Finset.card_pair hab] using Finset.card_le_card hsub

private lemma far_class_dichotomy {r : Fin 19 → Fin 19 → Prop} (hr : Equivalence r)
    (hfar : CoreOnlyFarPairs r) {u : Fin 19} (hu : u ∈ coreReps r hr) :
    (∀ z : Fin 19, z.val < 10 → r z u → z = u) ∨
    (∃ y : Fin 19, isFarPair u y ∧ r u y ∧
      ∀ z : Fin 19, z.val < 10 → r z u → z = u ∨ z = y) := by
  classical
  rcases Finset.mem_filter.1 hu with ⟨huR, hu10⟩
  by_cases hex : ∃ y : Fin 19, y.val < 10 ∧ y ≠ u ∧ r y u
  · right
    rcases hex with ⟨y, hy10, hyu, hryu⟩
    have huy : u < y := lt_of_le_of_ne
      ((mem_reps_iff hr).1 huR ▸ rep_le_of_rel hr (hr.symm hryu)) hyu.symm
    have hfp : isFarPair u y := hfar u y hu10 hy10 huy (hr.symm hryu)
    refine ⟨y, hfp, hr.symm hryu, fun z hz10 hzu => ?_⟩
    by_cases hzu' : z = u
    · exact Or.inl hzu'
    · right
      by_contra hzy
      have hzy_rel : r z y := hr.trans hzu (hr.symm hryu)
      rcases lt_or_gt_of_ne hzy with hlt | hlt
      · have h2 := hfar z y hz10 hy10 hlt hzy_rel
        have huz : u < z := lt_of_le_of_ne
          ((mem_reps_iff hr).1 huR ▸ rep_le_of_rel hr (hr.symm hzu)) (Ne.symm hzu')
        have h3 := hfar u z hu10 hz10 huz (hr.symm hzu)
        unfold isFarPair at h2 h3
        omega
      · have h2 := hfar y z hy10 hz10 hlt (hr.symm hzy_rel)
        unfold isFarPair at hfp h2
        omega
  · left
    intro z hz10 hzu
    by_contra hne
    exact hex ⟨z, hz10, hne, hzu⟩

private lemma core_eq_congr {E1 E2 : Finset (Fin 19 × Fin 19)}
    (hiff : ∀ x y : Fin 19, x.val < 10 → y.val < 10 → (edgeRel E2 x y ↔ edgeRel E1 x y)) :
    coreReps (edgeRel E2) (edgeRel_eqv E2) = coreReps (edgeRel E1) (edgeRel_eqv E1) := by
  classical
  have hrep : ∀ c : Fin 19, c.val < 10 →
      rep (edgeRel E2) (edgeRel_eqv E2) c = rep (edgeRel E1) (edgeRel_eqv E1) c := fun c hc => by
    have h1 : (rep (edgeRel E1) (edgeRel_eqv E1) c).val < 10 :=
      lt_of_le_of_lt (rep_le_of_rel (edgeRel_eqv E1) (Relation.EqvGen.refl c)) hc
    have h2 : (rep (edgeRel E2) (edgeRel_eqv E2) c).val < 10 :=
      lt_of_le_of_lt (rep_le_of_rel (edgeRel_eqv E2) (Relation.EqvGen.refl c)) hc
    exact le_antisymm
      (rep_le_of_rel (edgeRel_eqv E2) ((hiff _ _ hc h1).2 (rel_rep (edgeRel_eqv E1) c)))
      (rep_le_of_rel (edgeRel_eqv E1) ((hiff _ _ hc h2).1 (rel_rep (edgeRel_eqv E2) c)))
  ext c
  simp only [coreReps, Finset.mem_filter, mem_reps_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(hrep c h2).symm.trans h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨(hrep c h2).trans h1, h2⟩⟩

private lemma card_coreReps_of_far {r : Fin 19 → Fin 19 → Prop} (hr : Equivalence r)
    (hfar : CoreOnlyFarPairs r) :
    7 ≤ (coreReps r hr).card ∧
    ((coreReps r hr).card = 8 →
      ∃ u1 u2 : Fin 19, u1 < u2 ∧
        (∃ y1, isFarPair u1 y1 ∧ r u1 y1) ∧
        (∃ y2, isFarPair u2 y2 ∧ r u2 y2)) ∧
    ((coreReps r hr).card = 7 →
      ∀ x : Fin 19, x.val ≤ 2 → ∃ y : Fin 19, isFarPair x y ∧ r x y) := by
  classical
  let C10 := (Finset.univ : Finset (Fin 19)).filter fun x => x.val < 10
  have hC10 : C10.card = 10 := by
    rw [← Finset.card_range 10]
    symm
    refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
      (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun x hx => ⟨x.val, Finset.mem_range.2 (Finset.mem_filter.1 hx).2, Fin.ext rfl⟩)
  let P := (coreReps r hr).filter fun u => ∃ y : Fin 19, isFarPair u y ∧ r u y
  let S := (coreReps r hr).filter fun u => ¬ ∃ y : Fin 19, isFarPair u y ∧ r u y
  have hPS : P.card + S.card = (coreReps r hr).card :=
    Finset.card_filter_add_card_filter_not _
  have hsum : C10.card = 2 * P.card + S.card := by
    have hfib : C10.card = ∑ u ∈ coreReps r hr, (C10.filter fun x => rep r hr x = u).card := by
      refine Finset.card_eq_sum_card_fiberwise fun x hx => ?_
      have hx10 := (Finset.mem_filter.1 hx).2
      exact Finset.mem_filter.2 ⟨rep_mem_reps hr x,
        lt_of_le_of_lt (rep_le_of_rel hr (hr.refl x)) hx10⟩
    have hval : ∀ u ∈ coreReps r hr, (C10.filter fun x => rep r hr x = u).card =
        if u ∈ P then 2 else 1 := by
      intro u hu
      have hu10 := (Finset.mem_filter.1 hu).2
      have huR := (mem_reps_iff hr).1 (Finset.mem_filter.1 hu).1
      rcases far_class_dichotomy hr hfar hu with hsing | ⟨y, hfp, hruy, hall⟩
      · have hnotP : u ∉ P := fun hm => by
          rcases (Finset.mem_filter.1 hm).2 with ⟨y, hfp, hruy⟩
          have hy10 : y.val < 10 := hfp.2.2.1
          have heq := hsing y hy10 (hr.symm hruy)
          subst heq
          unfold isFarPair at hfp; omega
        rw [if_neg hnotP]
        have : (C10.filter fun x => rep r hr x = u) = {u} := by
          ext x
          simp only [Finset.mem_filter, C10, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨hx10, hxu⟩ => hsing x hx10 ((rep_eq_iff hr).1 (hxu.trans huR.symm)),
            fun h => ⟨h ▸ hu10, h ▸ huR⟩⟩
        rw [this, Finset.card_singleton]
      · have hinP : u ∈ P := Finset.mem_filter.2 ⟨hu, y, hfp, hruy⟩
        rw [if_pos hinP]
        have huy : u ≠ y := fun h => by subst h; unfold isFarPair at hfp; omega
        have : (C10.filter fun x => rep r hr x = u) = {u, y} := by
          ext x
          simp only [Finset.mem_filter, C10, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun ⟨hx10, hxu⟩ => hall x hx10 ((rep_eq_iff hr).1 (hxu.trans huR.symm)), ?_⟩
          rintro (rfl | rfl)
          · exact ⟨hu10, huR⟩
          · exact ⟨hfp.2.2.1, (rep_eq_of_rel hr (hr.symm hruy)).trans huR⟩
        rw [this, Finset.card_pair huy]
    rw [hfib, Finset.sum_congr rfl hval]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := coreReps r hr)
      (p := fun u => u ∈ P) (f := fun u => if u ∈ P then (2 : ℕ) else 1)).symm
    have hp1 : (coreReps r hr).filter (fun u => u ∈ P) = P := by
      ext u
      simp only [Finset.mem_filter, P]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hp2 : (coreReps r hr).filter (fun u => u ∉ P) = S := by
      ext u
      simp only [Finset.mem_filter, P, S, not_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
    rw [hsplit, hp1, hp2]
    have hs1 : ∑ u ∈ P, (if u ∈ P then (2 : ℕ) else 1) = 2 * P.card := by
      rw [Finset.sum_congr rfl fun u hu => if_pos hu]; simp [Nat.mul_comm]
    have hs2 : ∑ u ∈ S, (if u ∈ P then (2 : ℕ) else 1) = S.card := by
      have hdisjPS : ∀ u ∈ S, u ∉ P := fun u hu hP => by
        have h1 : ¬ ∃ y : Fin 19, isFarPair u y ∧ r u y := (Finset.mem_filter.1 hu).2
        have h2 : ∃ y : Fin 19, isFarPair u y ∧ r u y := (Finset.mem_filter.1 hP).2
        exact h1 h2
      rw [Finset.sum_congr rfl fun u hu => if_neg (hdisjPS u hu)]
      simp
    rw [hs1, hs2]
  let Low := (Finset.univ : Finset (Fin 19)).filter fun x => x.val ≤ 2
  have hLow : Low.card = 3 := by
    have : Low = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext x
      simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [this]
    simp [Fin.ext_iff]
  have hP_sub : P ⊆ Low := fun u hu => by
    rcases (Finset.mem_filter.1 hu).2 with ⟨y, hfp, _⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ u, hfp.1⟩
  have hP_le : P.card ≤ 3 := hLow ▸ Finset.card_le_card hP_sub
  rw [hC10] at hsum
  refine ⟨by omega, fun hc8 => ?_, fun hc7 => ?_⟩
  · have hPc : P.card = 2 := by omega
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < P.card)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨u1, u2, hlt, (Finset.mem_filter.1 hu1).2, (Finset.mem_filter.1 hu2).2⟩
    · exact ⟨u2, u1, hlt, (Finset.mem_filter.1 hu2).2, (Finset.mem_filter.1 hu1).2⟩
  · have hPeq : P = Low := Finset.eq_of_subset_of_card_le hP_sub (by omega)
    intro x hx
    have hxP : x ∈ P := by rw [hPeq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
    exact (Finset.mem_filter.1 hxP).2

private lemma step_17_to_16 {E16 : Finset (Fin 19 × Fin 19)} (hE16 : E16 ⊆ allEdges)
    (hcard : (reps (edgeRel E16) (edgeRel_eqv E16)).card = 18)
    (hdrop : (quotEdges allEdges (edgeRel ∅) (edgeRel_eqv ∅)).card =
      (quotEdges allEdges (edgeRel E16) (edgeRel_eqv E16)).card + 9) :
    InvHigh E16 := by
  classical
  have hemp_iff : ∀ a b : Fin 19, edgeRel (∅ : Finset (Fin 19 × Fin 19)) a b ↔ a = b := by
    intro a b
    refine ⟨fun h => ?_, fun h => h ▸ Relation.EqvGen.refl a⟩
    induction h with
    | rel _ _ h => exact False.elim (Finset.notMem_empty _ h)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hreps0 : (reps (edgeRel (∅ : Finset (Fin 19 × Fin 19))) (edgeRel_eqv ∅)).card = 19 := by
    have : reps (edgeRel (∅ : Finset (Fin 19 × Fin 19))) (edgeRel_eqv ∅) = Finset.univ := by
      ext v
      simp only [mem_reps_iff, Finset.mem_univ, iff_true]
      exact ((hemp_iff _ _).1 (rel_rep (edgeRel_eqv (∅ : Finset (Fin 19 × Fin 19))) v)).symm
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hal0 : alive (edgeRel (∅ : Finset (Fin 19 × Fin 19))) = Finset.univ := by
    ext s
    rw [alive, Finset.mem_filter]
    refine ⟨fun _ => Finset.mem_univ s, fun _ => ⟨Finset.mem_univ s, fun c hc hr0 => ?_⟩⟩
    have hv := congrArg Fin.val ((hemp_iff _ _).1 hr0)
    dsimp at hv; omega
  have hcore0 : (coreReps (edgeRel (∅ : Finset (Fin 19 × Fin 19))) (edgeRel_eqv ∅)).card = 10 := by
    have := card_coreReps_add_alive (Finset.empty_subset allEdges)
    rw [hreps0, hal0, Finset.card_univ, Fintype.card_fin] at this
    omega
  rcases step_dichotomy (Finset.empty_subset allEdges) hE16
      (fun a b h => (hemp_iff a b).1 h ▸ Relation.EqvGen.refl a)
      (by omega) hdrop with ⟨s, _, hds, _, _⟩ | ⟨u, hu, v, hv, huv, hd, hal, hs_iff⟩
  · have := earL_le_earR s
    unfold earLen at hds
    omega
  · rw [hcore0] at hd
    have hsh0 : sharedEars (edgeRel ∅) u v = ∅ := Finset.card_eq_zero.1 (by omega)
    have hu10 : u.val < 10 := (Finset.mem_filter.1 hu).2
    have hv10 : v.val < 10 := (Finset.mem_filter.1 hv).2
    have hno_ear : ∀ s : Fin 9, ¬ (earL s ≤ u.val ∧ u.val ≤ earR s ∧
        earL s ≤ v.val ∧ v.val ≤ earR s) := fun s ⟨h1, h2, h3, h4⟩ => by
      have hm : s ∈ sharedEars (edgeRel ∅) u v := mem_sharedEars_of_mem hu10 hv10
        (Relation.EqvGen.refl u) (Relation.EqvGen.refl v)
        (hal0 ▸ Finset.mem_univ s) h1 h2 h3 h4
      rw [hsh0] at hm
      exact Finset.notMem_empty s hm
    have h7 := hno_ear ⟨7, by omega⟩
    have h8 := hno_ear ⟨8, by omega⟩
    simp only [earL, earR] at h7 h8
    dsimp at h7 h8
    have hcorner : isCornerPair u v := by
      have : u.val < v.val := huv
      unfold isCornerPair
      omega
    have hal16 : alive (edgeRel E16) = Finset.univ := hal.trans hal0
    have hc16 : (coreReps (edgeRel E16) (edgeRel_eqv E16)).card = 9 := by
      have := card_coreReps_add_alive hE16
      rw [hcard, hal16, Finset.card_univ, Fintype.card_fin] at this
      omega
    refine ⟨fun s _ => hal16 ▸ Finset.mem_univ s, ?_, ?_, fun hc8 => by omega⟩
    · intro x y _ _ hxy hrel
      rcases (hs_iff x y).1 hrel with h | ⟨hx, hy⟩
      · exact False.elim (ne_of_lt hxy ((hemp_iff x y).1 h))
      · simp only [hemp_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (lt_irrefl _ hxy)
        · unfold isCornerPair at hcorner; unfold isFarPair; omega
        · exact False.elim (not_lt_of_gt huv hxy)
        · exact False.elim (lt_irrefl _ hxy)
    · exact ⟨u, v, hcorner,
        (hs_iff u v).2 (Or.inr ⟨Or.inl (Relation.EqvGen.refl u),
          Or.inr (Relation.EqvGen.refl v)⟩)⟩

private lemma invHigh_step {E1 E2 : Finset (Fin 19 × Fin 19)}
    (hE1 : E1 ⊆ allEdges) (hE2 : E2 ⊆ allEdges)
    (href : ∀ a b, edgeRel E1 a b → edgeRel E2 a b)
    (hcard1 : 16 ≤ (reps (edgeRel E1) (edgeRel_eqv E1)).card)
    (hcard : (reps (edgeRel E1) (edgeRel_eqv E1)).card =
      (reps (edgeRel E2) (edgeRel_eqv E2)).card + 1)
    (hdrop : (quotEdges allEdges (edgeRel E1) (edgeRel_eqv E1)).card =
      (quotEdges allEdges (edgeRel E2) (edgeRel_eqv E2)).card + 8)
    (hinv : InvHigh E1) : InvHigh E2 := by
  classical
  let r := edgeRel E1
  let hr := edgeRel_eqv E1
  rcases hinv with ⟨hal7, hfar, ⟨cx, cy, hcc, hrcxy⟩, hc8_cond⟩
  have hsurv : ∀ s : Fin 9, s.val ≤ 6 → s ∈ alive (edgeRel E2) := fun s hs => by
    apply ear_survives hE1 hE2 href hcard hdrop (hal7 s hs)
    rcases earLen_eq s with ⟨h0, h4, h5, _⟩
    omega
  rcases step_dichotomy hE1 hE2 href hcard hdrop with
    ⟨s, _, _, hal_eq, hcore_iff⟩ | ⟨u, hu, v, hv, huv, hd, hal_eq, hs_iff⟩
  · refine ⟨hsurv, ?_, ⟨cx, cy, hcc, href cx cy hrcxy⟩, ?_⟩
    · intro x y hx10 hy10 hxy hrel
      exact hfar x y hx10 hy10 hxy ((hcore_iff x y hx10 hy10).1 hrel)
    · rw [core_eq_congr hcore_iff, hal_eq]
      intro hc8
      rcases hc8_cond hc8 with ⟨hc2, hc7⟩
      refine ⟨fun ⟨y, hy10, h2y, hr2⟩ hm =>
        hc2 ⟨y, hy10, h2y, (hcore_iff _ y (by omega) hy10).1 hr2⟩ (Finset.mem_of_mem_erase hm),
        fun ⟨x, hx7, hr7⟩ hm => by
        have hx10 : x.val < 10 := by change x.val < 7 at hx7; omega
        exact hc7 ⟨x, hx7, (hcore_iff x _ hx10 (by dsimp; omega)).1 hr7⟩
          (Finset.mem_of_mem_erase hm)⟩
  · clear hsurv
    have hsurv : ∀ s : Fin 9, s.val ≤ 6 → s ∈ alive (edgeRel E2) := fun s hs => by
      rw [hal_eq]; exact hal7 s hs
    change ((coreReps r hr).card - 1) + (sharedEars r u v).card = 8 at hd
    change u ∈ coreReps r hr at hu
    change v ∈ coreReps r hr at hv
    rcases card_coreReps_of_far hr hfar with ⟨hc_ge7, hc8_pairs, hc7_all⟩
    have hc_le9 : (coreReps r hr).card ≤ 9 := by
      have hcy10 : cy.val < 10 := by rcases hcc with ⟨_, h | h⟩ <;> omega
      have hsub : coreReps r hr ⊆
          ((Finset.univ.filter fun z : Fin 19 => z.val < 10).erase cy) := by
        intro w hw
        rcases Finset.mem_filter.1 hw with ⟨hwR, hw10⟩
        refine Finset.mem_erase.2 ⟨fun hwy => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw10⟩⟩
        rw [hwy] at hwR
        have hle : cy ≤ cx := (mem_reps_iff hr).1 hwR ▸ rep_le_of_rel hr (hr.symm hrcxy)
        have hle' : cy.val ≤ cx.val := hle
        rcases hcc with ⟨_, h | h⟩ <;> omega
      have h10 : (Finset.univ.filter fun z : Fin 19 => z.val < 10).card = 10 := by
        rw [← Finset.card_range 10]
        symm
        refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
          (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun x hx => ⟨x.val, Finset.mem_range.2 (Finset.mem_filter.1 hx).2, Fin.ext rfl⟩)
      have hcy_mem : cy ∈ Finset.univ.filter fun z : Fin 19 => z.val < 10 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ cy, hcy10⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hcy_mem, h10] at this
      exact this
    have hu10 : u.val < 10 := (Finset.mem_filter.1 hu).2
    have hv10 : v.val < 10 := (Finset.mem_filter.1 hv).2
    have mk_sh : ∀ (s : Fin 9), s ∈ alive r →
        ∀ x y : Fin 19, x.val < 10 → y.val < 10 → r x u → r y v →
        earL s ≤ x.val → x.val ≤ earR s → earL s ≤ y.val → y.val ≤ earR s →
        s ∈ sharedEars r u v := fun s hs x y hx hy hxu hyv h1 h2 h3 h4 =>
      mem_sharedEars_of_mem hx hy hxu hyv hs h1 h2 h3 h4
    have mk_sh6 : ∀ (k : ℕ) (hk : k ≤ 6),
        ∀ x y : Fin 19, x.val < 10 → y.val < 10 → r x u → r y v →
        earL ⟨k, by omega⟩ ≤ x.val → x.val ≤ earR ⟨k, by omega⟩ →
        earL ⟨k, by omega⟩ ≤ y.val → y.val ≤ earR ⟨k, by omega⟩ →
        (⟨k, by omega⟩ : Fin 9) ∈ sharedEars r u v := fun k hk =>
      mk_sh ⟨k, by omega⟩ (hal7 ⟨k, by omega⟩ hk)
    have hsum_ca : (coreReps r hr).card + (alive r).card = (reps r hr).card :=
      card_coreReps_add_alive hE1
    change 16 ≤ (reps r hr).card at hcard1
    have hal_le9 : (alive r).card ≤ 9 := by
      simpa using Finset.card_le_univ (alive r)
    -- Helper: u and v cannot be a 3-class case (c = 7)
    have hc_ne7 : (coreReps r hr).card ≠ 7 := by
      intro hc7
      have hsh_eq : (sharedEars r u v).card = 2 := by
        rw [hc7] at hd; exact Nat.add_left_cancel hd
      -- With c = 7, |alive r| = 9, so ears 0..8 are all alive; show >= 3 shared ears.
      have hal_all : ∀ s : Fin 9, s ∈ alive r := by
        have h9 : (alive r).card = 9 := by rw [hc7] at hsum_ca; omega
        have : alive r = Finset.univ := Finset.eq_univ_of_card _ (by simp [h9])
        intro s; rw [this]; exact Finset.mem_univ s
      have three_mem : ∀ (a b c : Fin 9), a ∈ sharedEars r u v → b ∈ sharedEars r u v →
          c ∈ sharedEars r u v → a ≠ b → a ≠ c → b ≠ c → False := by
        intro a b c ha hb hc hab hac hbc
        have hsub : ({a, b, c} : Finset (Fin 9)) ⊆ sharedEars r u v := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have h3 : ({a, b, c} : Finset (Fin 9)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
        have := Finset.card_le_card hsub
        omega
      have pair_of : ∀ w : Fin 19, w ∈ coreReps r hr →
          (w.val ≤ 2 ∧ ∃ y : Fin 19, isFarPair w y ∧ r w y) ∨
          (3 ≤ w.val ∧ w.val ≤ 6) := by
        intro w hw
        have hw10 := (Finset.mem_filter.1 hw).2
        have hall := hc7_all hc7
        by_cases hw2 : w.val ≤ 2
        · exact Or.inl ⟨hw2, hall w hw2⟩
        · by_cases hw6 : w.val ≤ 6
          · exact Or.inr ⟨by omega, hw6⟩
          · exfalso
            rcases hall (⟨0, by omega⟩ : Fin 19) (by simp) with ⟨y0, hf0, hr0⟩
            rcases hall (⟨1, by omega⟩ : Fin 19) (by simp) with ⟨y1, hf1, hr1⟩
            rcases hall (⟨2, by omega⟩ : Fin 19) (by simp) with ⟨y2, hf2, hr2⟩
            let z0 : Fin 19 := ⟨0, by omega⟩
            let z1 : Fin 19 := ⟨1, by omega⟩
            let z2 : Fin 19 := ⟨2, by omega⟩
            have hne01 : y0.val ≠ y1.val := fun h => by
              have hy : y0 = y1 := Fin.ext h
              have h7 := (hfar z0 z1 (by simp [z0]) (by simp [z1]) (by simp [z0, z1])
                (hr.trans hr0 (hy ▸ hr.symm hr1))).2.1
              simp [z1] at h7
            have hne02 : y0.val ≠ y2.val := fun h => by
              have hy : y0 = y2 := Fin.ext h
              have h7 := (hfar z0 z2 (by simp [z0]) (by simp [z2]) (by simp [z0, z2])
                (hr.trans hr0 (hy ▸ hr.symm hr2))).2.1
              simp [z2] at h7
            have hne12 : y1.val ≠ y2.val := fun h => by
              have hy : y1 = y2 := Fin.ext h
              have h7 := (hfar z1 z2 (by simp [z1]) (by simp [z2]) (by simp [z1, z2])
                (hr.trans hr1 (hy ▸ hr.symm hr2))).2.1
              simp [z2] at h7
            unfold isFarPair at hf0 hf1 hf2
            have hhit : ∃ x : Fin 19, x.val ≤ 2 ∧ r x w := by
              if h : y0.val = w.val then
                have hy : y0 = w := Fin.ext h; exact ⟨z0, by simp [z0], hy ▸ hr0⟩
              else if h' : y1.val = w.val then
                have hy : y1 = w := Fin.ext h'; exact ⟨z1, by simp [z1], hy ▸ hr1⟩
              else
                have hy : y2 = w := Fin.ext (by omega); exact ⟨z2, by simp [z2], hy ▸ hr2⟩
            rcases hhit with ⟨x, hx2, hrxw⟩
            have hle : w ≤ x := (mem_reps_iff hr).1 (Finset.mem_filter.1 hw).1 ▸
              rep_le_of_rel hr (hr.symm hrxw)
            have : w.val ≤ x.val := hle
            omega
      rcases pair_of u hu with ⟨hu2, yu, hfu, hru⟩ | ⟨hu3, hu6⟩ <;>
        rcases pair_of v hv with ⟨hv2, yv, hfv, hrv⟩ | ⟨hv3, hv6⟩
      · unfold isFarPair at hfu hfv
        exact three_mem ⟨0, by omega⟩ ⟨3, by omega⟩ ⟨5, by omega⟩
          (mk_sh ⟨0, by omega⟩ (hal_all _) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (mk_sh ⟨3, by omega⟩ (hal_all _) yu yv (by omega) (by omega)
            (hr.symm hru) (hr.symm hrv) (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (mk_sh ⟨5, by omega⟩ (hal_all _) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      · unfold isFarPair at hfu
        exact three_mem ⟨5, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩
          (mk_sh ⟨5, by omega⟩ (hal_all _) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (mk_sh ⟨6, by omega⟩ (hal_all _) yu v (by omega) hv10 (hr.symm hru) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (mk_sh ⟨7, by omega⟩ (hal_all _) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      · have : u.val < v.val := huv; omega
      · exact three_mem ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩
          (mk_sh ⟨1, by omega⟩ (hal_all _) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (mk_sh ⟨4, by omega⟩ (hal_all _) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (mk_sh ⟨5, by omega⟩ (hal_all _) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    -- Now c = 8 (sh = 1) or c = 9 (sh = 0); in both cases u, v are singletons with isFarPair u v!
    have huv_good : (∀ z : Fin 19, z.val < 10 → r z u → z = u) ∧
        (∀ z : Fin 19, z.val < 10 → r z v → z = v) ∧ isFarPair u v := by
      by_cases hc9 : (coreReps r hr).card = 9
      · have hsh0 : ∀ s, s ∉ sharedEars r u v := by
          have hemp : sharedEars r u v = ∅ :=
            Finset.card_eq_zero.1 (by rw [hc9] at hd; exact Nat.add_left_cancel hd)
          intro s; rw [hemp]; exact Finset.notMem_empty s
        have hu_s : ∀ z : Fin 19, z.val < 10 → r z u → z = u := by
          rcases far_class_dichotomy hr hfar hu with hs | ⟨yu, hfu, hru, _⟩
          · exact hs
          · exfalso
            unfold isFarPair at hfu
            by_cases hv6 : v.val ≤ 6
            · exact hsh0 ⟨5, by omega⟩ (mk_sh6 5 (by omega) u v hu10 hv10
                (hr.refl u) (hr.refl v) (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                (by dsimp [earL]; omega) (by dsimp [earR]; omega))
            · exact hsh0 ⟨6, by omega⟩ (mk_sh6 6 (by omega) yu v (by omega) hv10
                (hr.symm hru) (hr.refl v) (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                (by dsimp [earL]; omega) (by dsimp [earR]; omega))
        have hv_s : ∀ z : Fin 19, z.val < 10 → r z v → z = v := by
          rcases far_class_dichotomy hr hfar hv with hs | ⟨yv, hfv, hrv, _⟩
          · exact hs
          · exfalso
            unfold isFarPair at hfv
            have : u.val < v.val := huv
            exact hsh0 ⟨5, by omega⟩ (mk_sh6 5 (by omega) u v hu10 hv10
              (hr.refl u) (hr.refl v) (by dsimp [earL]; omega) (by dsimp [earR]; omega)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega))
        have hfp : isFarPair u v := by
          have hn5 : ¬ (u.val ≤ 6 ∧ v.val ≤ 6) := fun ⟨h1, h2⟩ =>
            hsh0 ⟨5, by omega⟩ (mk_sh6 5 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          have hn6 : ¬ (3 ≤ u.val ∧ 3 ≤ v.val) := fun ⟨h1, h2⟩ =>
            hsh0 ⟨6, by omega⟩ (mk_sh6 6 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          have hn4 : ¬ (u.val = 2 ∧ v.val = 7) := fun ⟨h1, h2⟩ =>
            hsh0 ⟨4, by omega⟩ (mk_sh6 4 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          have : u.val < v.val := huv
          unfold isFarPair
          omega
        exact ⟨hu_s, hv_s, hfp⟩
      · have hc8 : (coreReps r hr).card = 8 :=
          Nat.le_antisymm (Nat.lt_succ_iff.1 (lt_of_le_of_ne hc_le9 hc9))
            (Nat.succ_le_of_lt (lt_of_le_of_ne hc_ge7 hc_ne7.symm))
        have hsh1 : (sharedEars r u v).card = 1 := by
          rw [hc8] at hd; exact Nat.add_left_cancel hd
        have hsh_lt2 : ¬ 2 ≤ (sharedEars r u v).card := by rw [hsh1]; omega
        have hal8 : 8 ≤ (alive r).card := by rw [hc8] at hsum_ca; omega
        have h78 : (⟨7, by omega⟩ : Fin 9) ∈ alive r ∨ (⟨8, by omega⟩ : Fin 9) ∈ alive r := by
          by_contra hnone
          have hsub : alive r ⊆ Finset.univ.filter fun s : Fin 9 => s.val ≤ 6 := fun s hs =>
            Finset.mem_filter.2 ⟨Finset.mem_univ s, by
              by_cases h7 : s.val = 7
              · have hs7 : s = ⟨7, by omega⟩ := Fin.ext h7
                exact False.elim (hnone (Or.inl (hs7 ▸ hs)))
              · by_cases h8 : s.val = 8
                · have hs8 : s = ⟨8, by omega⟩ := Fin.ext h8
                  exact False.elim (hnone (Or.inr (hs8 ▸ hs)))
                · omega⟩
          have h7c : (Finset.univ.filter fun s : Fin 9 => s.val ≤ 6).card = 7 := by
            rw [← Finset.card_range 7]
            symm
            refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
              (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                dsimp; rw [Finset.mem_range] at ht; omega⟩)
              (fun _ _ _ _ h => congrArg Fin.val h)
              (fun s hs => ⟨s.val, Finset.mem_range.2 (by
                have := (Finset.mem_filter.1 hs).2; omega), Fin.ext rfl⟩)
          have := Finset.card_le_card hsub
          omega
        have no2 : ∀ a b : Fin 9, a ≠ b → a ∈ sharedEars r u v → b ∈ sharedEars r u v → False :=
          fun a b hab ha hb => hsh_lt2 (card_ge_two_of_mem ha hb hab)
        have hu_s : ∀ z : Fin 19, z.val < 10 → r z u → z = u := by
          rcases far_class_dichotomy hr hfar hu with hs | ⟨yu, hfu, hru, _⟩
          · exact hs
          · exfalso
            unfold isFarPair at hfu
            by_cases hv4 : v.val ≤ 4
            · exact no2 ⟨0, by omega⟩ ⟨5, by omega⟩ (by simp [Fin.ext_iff])
                (mk_sh6 0 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                (mk_sh6 5 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
            · by_cases hv6 : v.val ≤ 6
              · exact no2 ⟨5, by omega⟩ ⟨6, by omega⟩ (by simp [Fin.ext_iff])
                  (mk_sh6 5 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                  (mk_sh6 6 (by omega) yu v (by omega) hv10 (hr.symm hru) (hr.refl v)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega))
              · exact no2 ⟨3, by omega⟩ ⟨6, by omega⟩ (by simp [Fin.ext_iff])
                  (mk_sh6 3 (by omega) yu v (by omega) hv10 (hr.symm hru) (hr.refl v)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                  (mk_sh6 6 (by omega) yu v (by omega) hv10 (hr.symm hru) (hr.refl v)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega))
        have hv_s : ∀ z : Fin 19, z.val < 10 → r z v → z = v := by
          rcases far_class_dichotomy hr hfar hv with hs | ⟨yv, hfv, hrv, _⟩
          · exact hs
          · exfalso
            unfold isFarPair at hfv
            have : u.val < v.val := huv
            exact no2 ⟨0, by omega⟩ ⟨5, by omega⟩ (by simp [Fin.ext_iff])
              (mk_sh6 0 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                (by dsimp [earL]; omega) (by dsimp [earR]; omega))
              (mk_sh6 5 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                (by dsimp [earL]; omega) (by dsimp [earR]; omega))
        have hfp : isFarPair u v := by
          have : u.val < v.val := huv
          rcases hc8_cond hc8 with ⟨hc2, hc7⟩
          rcases hc8_pairs hc8 with ⟨p1, p2, hp12, ⟨q1, hfq1, hrq1⟩, ⟨q2, hfq2, hrq2⟩⟩
          have hp12' : p1.val < p2.val := hp12
          have hfp1 := hfq1; have hfp2 := hfq2
          unfold isFarPair at hfp1 hfp2
          have hq_ne : q1.val ≠ q2.val := fun h => by
            have := hfar p1 p2 (by omega) (by omega) hp12
              (hr.trans hrq1 (Fin.ext h ▸ hr.symm hrq2))
            unfold isFarPair at this; omega
          have hu_le2 : u.val ≤ 2 := by
            by_contra hgt
            by_cases hv7 : v.val ≤ 7
            · exact no2 ⟨2, by omega⟩ ⟨4, by omega⟩ (by simp [Fin.ext_iff])
                (mk_sh6 2 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                (mk_sh6 4 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
            · -- v in {8, 9} is singleton, so {q1, q2} includes 7, hence 7 not in alive, so 8
            -- in alive!
              have h7_paired : ∃ x : Fin 19, x < ⟨7, by omega⟩ ∧ r x ⟨7, by omega⟩ := by
                have hv_nq1 : v.val ≠ q1.val := fun h => by
                  have := hv_s p1 (by omega) (Fin.ext h ▸ hrq1); omega
                have hv_nq2 : v.val ≠ q2.val := fun h => by
                  have := hv_s p2 (by omega) (Fin.ext h ▸ hrq2); omega
                if h1 : q1.val = 7 then
                  have hq1_7 : q1 = ⟨7, by omega⟩ := Fin.ext h1
                  exact ⟨p1, Fin.lt_def.2 (by dsimp; omega), hq1_7 ▸ hrq1⟩
                else
                  have hq2_7 : q2 = ⟨7, by omega⟩ := Fin.ext (by dsimp; omega)
                  exact ⟨p2, Fin.lt_def.2 (by dsimp; omega), hq2_7 ▸ hrq2⟩
              have h8in : (⟨8, by omega⟩ : Fin 9) ∈ alive r := h78.resolve_left (hc7 h7_paired)
              exact no2 ⟨6, by omega⟩ ⟨8, by omega⟩ (by simp [Fin.ext_iff])
                (mk_sh6 6 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                (mk_sh ⟨8, by omega⟩ h8in u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          have hv_ge7 : 7 ≤ v.val := by
            by_contra hlt
            by_cases hv4 : v.val ≤ 4
            · exact no2 ⟨0, by omega⟩ ⟨5, by omega⟩ (by simp [Fin.ext_iff])
                (mk_sh6 0 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                (mk_sh6 5 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
            · by_cases hu2 : u.val = 2
              · exact no2 ⟨1, by omega⟩ ⟨5, by omega⟩ (by simp [Fin.ext_iff])
                  (mk_sh6 1 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                  (mk_sh6 5 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega))
              · -- u in {0, 1} is singleton, so p2 = 2 is paired, hence 8 not in alive, so 7 in
              -- alive!
                have hu_np2 : u.val ≠ p2.val := fun h => by
                  have := hu_s q2 (by omega) (Fin.ext h ▸ hr.symm hrq2); omega
                have hu_np1 : u.val ≠ p1.val := fun h => by
                  have := hu_s q1 (by omega) (Fin.ext h ▸ hr.symm hrq1); omega
                have hp2_2 : p2 = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
                have h7in : (⟨7, by omega⟩ : Fin 9) ∈ alive r := h78.resolve_right
                  (hc2 ⟨q2, by omega, Fin.lt_def.2 (by dsimp; omega), hp2_2 ▸ hrq2⟩)
                exact no2 ⟨5, by omega⟩ ⟨7, by omega⟩ (by simp [Fin.ext_iff])
                  (mk_sh6 5 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                  (mk_sh ⟨7, by omega⟩ h7in u v hu10 hv10 (hr.refl u) (hr.refl v)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                    (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          have hnot27 : ¬ (u.val = 2 ∧ v.val = 7) := fun ⟨h1, h2⟩ => by
            rcases h78 with h7in | h8in
            · exact no2 ⟨4, by omega⟩ ⟨7, by omega⟩ (by simp [Fin.ext_iff])
                (mk_sh6 4 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                (mk_sh ⟨7, by omega⟩ h7in u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
            · exact no2 ⟨4, by omega⟩ ⟨8, by omega⟩ (by simp [Fin.ext_iff])
                (mk_sh6 4 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
                (mk_sh ⟨8, by omega⟩ h8in u v hu10 hv10 (hr.refl u) (hr.refl v)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega)
                  (by dsimp [earL]; omega) (by dsimp [earR]; omega))
          exact ⟨hu_le2, hv_ge7, hv10, hnot27⟩
        exact ⟨hu_s, hv_s, hfp⟩
    rcases huv_good with ⟨hu_s, hv_s, hfp_uv⟩
    have hc_drop : (coreReps (edgeRel E2) (edgeRel_eqv E2)).card + 1 = (coreReps r hr).card := by
      have h1 : (coreReps r hr).card + (alive r).card = (reps r hr).card :=
        card_coreReps_add_alive hE1
      have h2 : (coreReps (edgeRel E2) (edgeRel_eqv E2)).card + (alive r).card =
          (reps (edgeRel E2) (edgeRel_eqv E2)).card := by
        rw [← hal_eq]; exact card_coreReps_add_alive hE2
      rw [hcard, ← h2] at h1
      omega
    refine ⟨hsurv, ?_, ⟨cx, cy, hcc, href cx cy hrcxy⟩, ?_⟩
    · intro x y hx10 hy10 hxy hrel
      rcases (hs_iff x y).1 hrel with h | ⟨hx | hx, hy | hy⟩
      · exact hfar x y hx10 hy10 hxy h
      · exact False.elim (ne_of_lt hxy ((hu_s x hx10 hx).trans (hu_s y hy10 hy).symm))
      · rw [hu_s x hx10 hx, hv_s y hy10 hy]; exact hfp_uv
      · rw [hv_s x hx10 hx, hu_s y hy10 hy] at hxy
        exact False.elim (not_lt_of_gt huv hxy)
      · exact False.elim (ne_of_lt hxy ((hv_s x hx10 hx).trans (hv_s y hy10 hy).symm))
    · intro hc2_8
      have hc1_9 : (coreReps r hr).card = 9 := by rw [hc2_8] at hc_drop; exact hc_drop.symm
      have hsh0 : sharedEars r u v = ∅ :=
        Finset.card_eq_zero.1 (by rw [hc1_9] at hd; exact Nat.add_left_cancel hd)
      rw [hal_eq]
      refine ⟨fun ⟨y, hy10, h2y, hr2⟩ h8in => ?_, fun ⟨x, hx7, hr7⟩ h7in => ?_⟩
      · have hu2 : u = ⟨2, by omega⟩ := by
          rcases (hs_iff ⟨2, by omega⟩ y).1 hr2 with h | ⟨hx | hx, hy | hy⟩
          · have hcy_ne : y ≠ cy ∨ (⟨2, by omega⟩ : Fin 19) ≠ cx := by
              right; intro hc; have := congrArg Fin.val hc; dsimp at this
              unfold isCornerPair at hcc; omega
            -- In c = 9, the only far pair of r is (cx, cy), with cx <= 1!
            exfalso
            have hsub : insert y (insert cy (coreReps r hr)) ⊆
                Finset.univ.filter fun z : Fin 19 => z.val < 10 := by
              intro z hz
              simp only [Finset.mem_insert] at hz
              rcases hz with rfl | rfl | hz
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy10⟩
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                  unfold isCornerPair at hcc; omega⟩
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2⟩
            have hcy_not : cy ∉ coreReps r hr := fun hm => by
              have hle : cy ≤ cx := (mem_reps_iff hr).1 (Finset.mem_filter.1 hm).1 ▸
                rep_le_of_rel hr (hr.symm hrcxy)
              have : cy.val ≤ cx.val := hle; rcases hcc with ⟨_, h89 | h89⟩ <;> omega
            have hy_not : y ∉ coreReps r hr := fun hm => by
              have hle : y ≤ ⟨2, by omega⟩ := (mem_reps_iff hr).1 (Finset.mem_filter.1 hm).1 ▸
                rep_le_of_rel hr (hr.symm h)
              exact not_lt_of_ge hle h2y
            have hy_ne_cy : y ≠ cy := fun heq => by
              subst heq
              have := hfar cx ⟨2, by omega⟩ (by unfold isCornerPair at hcc; omega) (by omega)
                (Fin.lt_def.2 (by dsimp; unfold isCornerPair at hcc; omega))
                (hr.trans hrcxy (hr.symm h))
              unfold isFarPair at this; dsimp at this; omega
            have h10 : (Finset.univ.filter fun z : Fin 19 => z.val < 10).card = 10 := by
              rw [← Finset.card_range 10]; symm
              refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
                (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩)
                (fun _ _ _ _ h => congrArg Fin.val h)
                (fun z hz => ⟨z.val, Finset.mem_range.2 (Finset.mem_filter.1 hz).2, Fin.ext rfl⟩)
            have hcd := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hy_ne_cy, hy_not]),
              Finset.card_insert_of_notMem hcy_not, hc1_9, h10] at hcd
            omega
          · exact False.elim (ne_of_lt h2y ((hu_s _ (by omega) hx).trans (hu_s y hy10 hy).symm))
          · exact (hu_s _ (by omega) hx).symm
          · rw [hv_s _ (by omega) hx, hu_s y hy10 hy] at h2y
            exact False.elim (not_lt_of_gt huv h2y)
          · exact False.elim (ne_of_lt h2y ((hv_s _ (by omega) hx).trans (hv_s y hy10 hy).symm))
        have hm := mk_sh ⟨8, by omega⟩ h8in u v hu10 hv10 (hr.refl u) (hr.refl v)
          (by rw [hu2]; simp [earL]) (by rw [hu2]; simp [earR])
          (by unfold isFarPair at hfp_uv; simp [earL]; omega)
          (by unfold isFarPair at hfp_uv; simp [earR]; omega)
        rw [hsh0] at hm; exact Finset.notMem_empty _ hm
      · have hv7 : v = ⟨7, by omega⟩ := by
          let z7 : Fin 19 := ⟨7, by omega⟩
          have hz7_10 : z7.val < 10 := by simp [z7]
          have hx10 : x.val < 10 := by have : x.val < 7 := hx7; omega
          rcases (hs_iff x z7).1 hr7 with h | ⟨hx | hx, hy | hy⟩
          · exfalso
            have h7_ne_cy : z7 ≠ cy := fun hc => by
              have hvc : 7 = cy.val := congrArg Fin.val hc
              rcases hcc with ⟨_, h89 | h89⟩ <;> omega
            have hcy_not : cy ∉ coreReps r hr := fun hm => by
              have hle : cy ≤ cx := (mem_reps_iff hr).1 (Finset.mem_filter.1 hm).1 ▸
                rep_le_of_rel hr (hr.symm hrcxy)
              have : cy.val ≤ cx.val := hle; rcases hcc with ⟨_, h89 | h89⟩ <;> omega
            have h7_not : z7 ∉ coreReps r hr := fun hm => by
              have hle : z7 ≤ x :=
                (mem_reps_iff hr).1 (Finset.mem_filter.1 hm).1 ▸ rep_le_of_rel hr (hr.symm h)
              exact not_lt_of_ge hle hx7
            have hsub : insert z7 (insert cy (coreReps r hr)) ⊆
                Finset.univ.filter fun z : Fin 19 => z.val < 10 := by
              intro z hz
              simp only [Finset.mem_insert] at hz
              rcases hz with rfl | rfl | hz
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hz7_10⟩
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                  rcases hcc with ⟨_, h89 | h89⟩ <;> omega⟩
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2⟩
            have h10 : (Finset.univ.filter fun z : Fin 19 => z.val < 10).card = 10 := by
              rw [← Finset.card_range 10]; symm
              refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
                (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩)
                (fun _ _ _ _ he => congrArg Fin.val he)
                (fun z hz => ⟨z.val, Finset.mem_range.2 (Finset.mem_filter.1 hz).2, Fin.ext rfl⟩)
            have hcd := Finset.card_le_card hsub
            have h7_not' : z7 ∉ insert cy (coreReps r hr) := by
              rw [Finset.mem_insert, not_or]; exact ⟨h7_ne_cy, h7_not⟩
            rw [Finset.card_insert_of_notMem h7_not',
              Finset.card_insert_of_notMem hcy_not, hc1_9, h10] at hcd
            omega
          · exact False.elim (ne_of_lt hx7 ((hu_s x hx10 hx).trans (hu_s z7 hz7_10 hy).symm))
          · exact (hv_s z7 hz7_10 hy).symm
          · have hx7' : x < z7 := hx7
            rw [hv_s x hx10 hx, hu_s z7 hz7_10 hy] at hx7'
            exact False.elim (not_lt_of_gt huv hx7')
          · exact False.elim (ne_of_lt hx7 ((hv_s x hx10 hx).trans (hv_s z7 hz7_10 hy).symm))
        have hm := mk_sh ⟨7, by omega⟩ h7in u v hu10 hv10 (hr.refl u) (hr.refl v)
          (by unfold isFarPair at hfp_uv; simp [earL])
          (by unfold isFarPair at hfp_uv; simp [earR]; omega)
          (by rw [hv7]; simp [earL]) (by rw [hv7]; simp [earR])
        rw [hsh0] at hm; exact Finset.notMem_empty _ hm

-- Abstract 7-class core configurations and palindromic duality

private def Left7 (r : Fin 19 → Fin 19 → Prop) (A : Finset (Fin 9)) : Prop :=
  (∀ x y : Fin 19, x.val < 10 → y.val < 10 → x < y → r x y → x.val ≤ 2 ∧ 5 ≤ y.val) ∧
  (∀ x : Fin 19, x.val ≤ 2 → ∃ y : Fin 19, 5 ≤ y.val ∧ y.val < 10 ∧ r x y) ∧
  (∃ x8 : Fin 19, x8.val ≤ 2 ∧ r x8 ⟨8, by omega⟩) ∧
  (∃ x9 : Fin 19, x9.val ≤ 2 ∧ r x9 ⟨9, by omega⟩) ∧
  ((∃ x y : Fin 19, x.val ≤ 2 ∧ 5 ≤ y.val ∧ y.val ≤ 6 ∧ r x y) →
    (⟨5, by omega⟩ : Fin 9) ∉ A)

private def flipEar (s : Fin 9) : Fin 9 :=
  if s.val = 0 then ⟨3, by omega⟩
  else if s.val = 1 then ⟨2, by omega⟩
  else if s.val = 2 then ⟨1, by omega⟩
  else if s.val = 3 then ⟨0, by omega⟩
  else if s.val = 4 then ⟨4, by omega⟩
  else if s.val = 5 then ⟨6, by omega⟩
  else if s.val = 6 then ⟨5, by omega⟩
  else if s.val = 7 then ⟨8, by omega⟩
  else ⟨7, by omega⟩

private lemma flipEar_invol (s : Fin 9) : flipEar (flipEar s) = s := by
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
  | n + 9 => omega

private lemma flipEar_le3 {s : Fin 9} (hs : s.val ≤ 3) : (flipEar s).val ≤ 3 := by
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 | 1 | 2 | 3 => simp [flipEar]
  | n + 4 => dsimp at hs; omega

private lemma flipEar_le4 {s : Fin 9} (hs : s.val ≤ 4) : (flipEar s).val ≤ 4 := by
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 | 1 | 2 | 3 | 4 => simp [flipEar]
  | n + 5 => dsimp at hs; omega

private lemma flipEar_ge5 {s : Fin 9} (hs : 5 ≤ s.val) : 5 ≤ (flipEar s).val := by
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 | 1 | 2 | 3 | 4 => dsimp at hs; omega
  | 5 | 6 | 7 | 8 => simp [flipEar]
  | n + 9 => omega

private lemma flipEar_interval (s : Fin 9) {x : ℕ} (hx : x < 10) :
    earL (flipEar s) ≤ 9 - x ∧ 9 - x ≤ earR (flipEar s) ↔ earL s ≤ x ∧ x ≤ earR s := by
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp only [flipEar, earL, earR, ↓reduceIte]
    dsimp
    omega
  | n + 9 => omega

private def flipVert (v : Fin 19) : Fin 19 :=
  if hv : v.val < 10 then ⟨9 - v.val, by omega⟩ else v

private def Right7 (r : Fin 19 → Fin 19 → Prop) (A : Finset (Fin 9)) : Prop :=
  Left7 (fun a b => r (flipVert a) (flipVert b)) (A.image flipEar)

private def Good7 (Es : Finset (Fin 19 × Fin 19)) : Prop :=
  (coreReps (edgeRel Es) (edgeRel_eqv Es)).card = 7 ∧
  (Left7 (edgeRel Es) (alive (edgeRel Es)) ∨ Right7 (edgeRel Es) (alive (edgeRel Es)))

private lemma left7_class {r : Fin 19 → Fin 19 → Prop} (hr : Equivalence r)
    {A : Finset (Fin 9)} (hL : Left7 r A) {w : Fin 19} (hw10 : w.val < 10) :
    (∃ x y : Fin 19, x.val ≤ 2 ∧ 5 ≤ y.val ∧ y.val < 10 ∧ r x w ∧ r y w) ∨
    (3 ≤ w.val ∧ w.val ≤ 7 ∧ ∀ z : Fin 19, z.val < 10 → r z w → z = w) := by
  rcases hL with ⟨hpair, hall012, ⟨x8, hx8, hr8⟩, ⟨x9, hx9, hr9⟩, _⟩
  by_cases hw2 : w.val ≤ 2
  · rcases hall012 w hw2 with ⟨y, hy5, hy10, hrwy⟩
    exact Or.inl ⟨w, y, hw2, hy5, hy10, hr.refl w, hr.symm hrwy⟩
  · by_cases hex : ∃ x : Fin 19, x.val ≤ 2 ∧ r x w
    · rcases hex with ⟨x, hx2, hrxw⟩
      have hlt : x < w := Fin.lt_def.2 (by omega)
      have hp := hpair x w (by omega) hw10 hlt hrxw
      exact Or.inl ⟨x, w, hx2, hp.2, hw10, hrxw, hr.refl w⟩
    · by_cases hw8 : w.val = 8
      · have hw8' : w = ⟨8, by omega⟩ := Fin.ext hw8
        exact Or.inl ⟨x8, w, hx8, by omega, hw10, hw8' ▸ hr8, hr.refl w⟩
      · by_cases hw9 : w.val = 9
        · have hw9' : w = ⟨9, by omega⟩ := Fin.ext hw9
          exact Or.inl ⟨x9, w, hx9, by omega, hw10, hw9' ▸ hr9, hr.refl w⟩
        · right
          refine ⟨by omega, by omega, fun z hz10 hzw => ?_⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hp := hpair z w hz10 hw10 hlt hzw
            exact hex ⟨z, hp.1, hzw⟩
          · have hp := hpair w z hw10 hz10 hlt (hr.symm hzw)
            omega

private lemma left7_shared_ge_one {r : Fin 19 → Fin 19 → Prop} (hr : Equivalence r)
    {A : Finset (Fin 9)} (hL : Left7 r A) (hA4 : ∀ s : Fin 9, s.val ≤ 3 → s ∈ A)
    {u v : Fin 19} (hu10 : u.val < 10) (hv10 : v.val < 10) (hnr : ¬ r u v) :
    ∃ s ∈ A, hits r u s ∧ hits r v s := by
  have use_s : ∀ (k : ℕ) (hk : k ≤ 3) (x y : Fin 19), x.val < 10 → y.val < 10 →
      r x u → r y v →
      earL ⟨k, by omega⟩ ≤ x.val → x.val ≤ earR ⟨k, by omega⟩ →
      earL ⟨k, by omega⟩ ≤ y.val → y.val ≤ earR ⟨k, by omega⟩ →
      ∃ s ∈ A, hits r u s ∧ hits r v s := fun k hk x y hx hy hxu hyv h1 h2 h3 h4 =>
    ⟨⟨k, by omega⟩, hA4 ⟨k, by omega⟩ hk, ⟨x, hx, hxu, h1, h2⟩, ⟨y, hy, hyv, h3, h4⟩⟩
  rcases left7_class hr hL hu10 with ⟨xu, yu, hxu2, hyu5, hyu10, hrxu, hryu⟩ | ⟨hu3, hu7, _⟩ <;>
    rcases left7_class hr hL hv10 with ⟨xv, yv, hxv2, hyv5, hyv10, hrxv, hryv⟩ | ⟨hv3, hv7, _⟩
  · exact use_s 0 (by omega) xu xv (by omega) (by omega) hrxu hrxv
      (by dsimp [earL]; omega) (by dsimp [earR]; omega)
      (by dsimp [earL]; omega) (by dsimp [earR]; omega)
  · by_cases hv4 : v.val ≤ 4
    · exact use_s 0 (by omega) xu v (by omega) hv10 hrxu (hr.refl v)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
    · exact use_s 3 (by omega) yu v hyu10 hv10 hryu (hr.refl v)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
  · by_cases hu4 : u.val ≤ 4
    · exact use_s 0 (by omega) u xv hu10 (by omega) (hr.refl u) hrxv
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
    · exact use_s 3 (by omega) u yv hu10 hyv10 (hr.refl u) hryv
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
  · have _ := hnr
    exact use_s 2 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
      (by dsimp [earL]; omega) (by dsimp [earR]; omega)
      (by dsimp [earL]; omega) (by dsimp [earR]; omega)

private lemma left7_shared_ge_two {r : Fin 19 → Fin 19 → Prop} (hr : Equivalence r)
    {A : Finset (Fin 9)} (hL : Left7 r A) (hA5 : ∀ s : Fin 9, s.val ≤ 4 → s ∈ A)
    {ext : Fin 9} (hextA : ext ∈ A) (hext5 : 5 ≤ ext.val)
    {u v : Fin 19} (hu10 : u.val < 10) (hv10 : v.val < 10) :
    ∃ s1 ∈ A, ∃ s2 ∈ A, s1 ≠ s2 ∧ hits r u s1 ∧ hits r v s1 ∧ hits r u s2 ∧ hits r v s2 := by
  have mk : ∀ (s : Fin 9) (x y : Fin 19), x.val < 10 → y.val < 10 → r x u → r y v →
      earL s ≤ x.val → x.val ≤ earR s → earL s ≤ y.val → y.val ≤ earR s →
      hits r u s ∧ hits r v s := fun s x y hx hy hxu hyv h1 h2 h3 h4 =>
    ⟨⟨x, hx, hxu, h1, h2⟩, ⟨y, hy, hyv, h3, h4⟩⟩
  have pair5 : ∀ (k1 k2 : ℕ) (h1 : k1 ≤ 4) (h2 : k2 ≤ 4), k1 ≠ k2 →
      hits r u ⟨k1, by omega⟩ ∧ hits r v ⟨k1, by omega⟩ →
      hits r u ⟨k2, by omega⟩ ∧ hits r v ⟨k2, by omega⟩ →
      ∃ s1 ∈ A, ∃ s2 ∈ A, s1 ≠ s2 ∧ hits r u s1 ∧ hits r v s1 ∧ hits r u s2 ∧ hits r v s2 :=
    fun k1 k2 h1 h2 hne p1 p2 =>
      ⟨⟨k1, by omega⟩, hA5 _ h1, ⟨k2, by omega⟩, hA5 _ h2,
        fun h => hne (congrArg Fin.val h), p1.1, p1.2, p2.1, p2.2⟩
  have pairE : ∀ (k : ℕ) (hk : k ≤ 4),
      hits r u ⟨k, by omega⟩ ∧ hits r v ⟨k, by omega⟩ →
      hits r u ext ∧ hits r v ext →
      ∃ s1 ∈ A, ∃ s2 ∈ A, s1 ≠ s2 ∧ hits r u s1 ∧ hits r v s1 ∧ hits r u s2 ∧ hits r v s2 :=
    fun k hk p1 p2 =>
      ⟨⟨k, by omega⟩, hA5 _ hk, ext, hextA,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega, p1.1, p1.2, p2.1, p2.2⟩
  have hext_cases : (ext.val = 5 ∧ ∀ x y : Fin 19, x.val ≤ 2 → 5 ≤ y.val → y.val < 10 →
      r x y → 7 ≤ y.val) ∨ ext.val = 6 ∨ ext.val = 7 ∨ ext.val = 8 := by
    if h5 : ext.val = 5 then
      have he5 : ext = ⟨5, by omega⟩ := Fin.ext h5
      refine Or.inl ⟨h5, fun x y hx2 hy5 _ hrxy => ?_⟩
      by_contra hlt7
      exact hL.2.2.2.2 ⟨x, y, hx2, hy5, by omega, hrxy⟩ (he5 ▸ hextA)
    else omega
  have paired_vs_single : ∀ {a b xa ya : Fin 19}, a.val < 10 → b.val < 10 →
      xa.val ≤ 2 → 5 ≤ ya.val → ya.val < 10 → r xa a → r ya a →
      3 ≤ b.val → b.val ≤ 7 → (∀ z : Fin 19, z.val < 10 → r z b → z = b) →
      ∃ s1 ∈ A, ∃ s2 ∈ A, s1 ≠ s2 ∧
        hits r a s1 ∧ hits r b s1 ∧ hits r a s2 ∧ hits r b s2 := by
    intro a b xa ya _ hb10 hxa2 hya5 hya10 hrxa hrya hb3 hb7 hsb
    have mka : ∀ (s : Fin 9) (x : Fin 19), x.val < 10 → r x a →
        earL s ≤ x.val → x.val ≤ earR s → earL s ≤ b.val → b.val ≤ earR s →
        hits r a s ∧ hits r b s := fun s x hx hxa h1 h2 h3 h4 =>
      ⟨⟨x, hx, hxa, h1, h2⟩, ⟨b, hb10, hr.refl b, h3, h4⟩⟩
    have p5 : ∀ (k1 k2 : ℕ) (h1 : k1 ≤ 4) (h2 : k2 ≤ 4), k1 ≠ k2 →
        hits r a ⟨k1, by omega⟩ ∧ hits r b ⟨k1, by omega⟩ →
        hits r a ⟨k2, by omega⟩ ∧ hits r b ⟨k2, by omega⟩ →
        ∃ s1 ∈ A, ∃ s2 ∈ A, s1 ≠ s2 ∧
          hits r a s1 ∧ hits r b s1 ∧ hits r a s2 ∧ hits r b s2 := fun k1 k2 h1 h2 hne q1 q2 =>
      ⟨⟨k1, by omega⟩, hA5 _ h1, ⟨k2, by omega⟩, hA5 _ h2,
        fun h => hne (congrArg Fin.val h), q1.1, q1.2, q2.1, q2.2⟩
    have pE : ∀ (k : ℕ) (hk : k ≤ 4),
        hits r a ⟨k, by omega⟩ ∧ hits r b ⟨k, by omega⟩ →
        hits r a ext ∧ hits r b ext →
        ∃ s1 ∈ A, ∃ s2 ∈ A, s1 ≠ s2 ∧
          hits r a s1 ∧ hits r b s1 ∧ hits r a s2 ∧ hits r b s2 := fun k hk q1 q2 =>
      ⟨⟨k, by omega⟩, hA5 _ hk, ext, hextA,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega, q1.1, q1.2, q2.1, q2.2⟩
    by_cases hb4 : b.val ≤ 4
    · have h0 := mka ⟨0, by omega⟩ xa (by omega) hrxa
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
      by_cases hya7 : ya.val ≤ 7
      · exact p5 0 2 (by omega) (by omega) (by omega) h0
          (mka ⟨2, by omega⟩ ya hya10 hrya (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
      · rcases hext_cases with ⟨he5, _⟩ | he6 | he7 | he8
        · exact pE 0 (by omega) h0 (mka ext xa (by omega) hrxa
            (by simp [earL, he5]) (by simp [earR, he5]; omega)
            (by simp [earL, he5]) (by simp [earR, he5]; omega))
        · exact pE 0 (by omega) h0 (mka ext ya hya10 hrya
            (by simp [earL, he6]; omega) (by simp [earR, he6]; omega)
            (by simp [earL, he6]; omega) (by simp [earR, he6]; omega))
        · exact pE 0 (by omega) h0 (mka ext xa (by omega) hrxa
            (by simp [earL, he7]) (by simp [earR, he7]; omega)
            (by simp [earL, he7]) (by simp [earR, he7]; omega))
        · exact pE 0 (by omega) h0 (mka ext ya hya10 hrya
            (by simp [earL, he8]; omega) (by simp [earR, he8]; omega)
            (by simp [earL, he8]; omega) (by simp [earR, he8]; omega))
    · have h3 := mka ⟨3, by omega⟩ ya hya10 hrya
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
      by_cases hya7 : ya.val ≤ 7
      · exact p5 3 4 (by omega) (by omega) (by omega) h3
          (mka ⟨4, by omega⟩ ya hya10 hrya (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
      · by_cases hxa2' : xa.val = 2
        · exact p5 3 4 (by omega) (by omega) (by omega) h3
            (mka ⟨4, by omega⟩ xa (by omega) hrxa (by dsimp [earL]; omega) (by dsimp [earR]; omega)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega))
        · rcases hext_cases with ⟨he5, hge7⟩ | he6 | he7 | he8
          · by_cases hb6 : b.val ≤ 6
            · exact pE 3 (by omega) h3 (mka ext xa (by omega) hrxa
                (by simp [earL, he5]) (by simp [earR, he5]; omega)
                (by simp [earL, he5]) (by simp [earR, he5]; omega))
            · -- b = 7 is singleton and ext = 5, so all three pairs hit {7, 8, 9}, contradiction!
              exfalso
              have hb_eq7 : b.val = 7 := by omega
              let z0 : Fin 19 := ⟨0, by omega⟩
              let z1 : Fin 19 := ⟨1, by omega⟩
              let z2 : Fin 19 := ⟨2, by omega⟩
              rcases hL.2.1 z0 (by simp [z0]) with ⟨y0, h05, h010, hr0⟩
              rcases hL.2.1 z1 (by simp [z1]) with ⟨y1, h15, h110, hr1⟩
              rcases hL.2.1 z2 (by simp [z2]) with ⟨y2, h25, h210, hr2⟩
              have hg0 := hge7 z0 y0 (by simp [z0]) h05 h010 hr0
              have hg1 := hge7 z1 y1 (by simp [z1]) h15 h110 hr1
              have hg2 := hge7 z2 y2 (by simp [z2]) h25 h210 hr2
              have hn01 : y0.val ≠ y1.val := fun h => by
                have hy : y0 = y1 := Fin.ext h
                have h5 := (hL.1 z0 z1 (by simp [z0]) (by simp [z1]) (by simp [z0, z1])
                  (hr.trans hr0 (hy ▸ hr.symm hr1))).2
                simp [z1] at h5
              have hn02 : y0.val ≠ y2.val := fun h => by
                have hy : y0 = y2 := Fin.ext h
                have h5 := (hL.1 z0 z2 (by simp [z0]) (by simp [z2]) (by simp [z0, z2])
                  (hr.trans hr0 (hy ▸ hr.symm hr2))).2
                simp [z2] at h5
              have hn12 : y1.val ≠ y2.val := fun h => by
                have hy : y1 = y2 := Fin.ext h
                have h5 := (hL.1 z1 z2 (by simp [z1]) (by simp [z2]) (by simp [z1, z2])
                  (hr.trans hr1 (hy ▸ hr.symm hr2))).2
                simp [z2] at h5
              have kill7 : ∀ z : Fin 19, z.val ≤ 2 → ∀ y : Fin 19, y.val = 7 → r z y → False :=
                fun z hz y hy hzy => by
                  have hyb : y = b := Fin.ext (hy.trans hb_eq7.symm)
                  have hzb := congrArg Fin.val (hsb z (by omega) (hyb ▸ hzy))
                  omega
              if h : y0.val = 7 then exact kill7 z0 (by simp [z0]) y0 h hr0
              else if h' : y1.val = 7 then exact kill7 z1 (by simp [z1]) y1 h' hr1
              else exact kill7 z2 (by simp [z2]) y2 (by omega) hr2
          · exact pE 3 (by omega) h3 (mka ext ya hya10 hrya
              (by simp [earL, he6]; omega) (by simp [earR, he6]; omega)
              (by simp [earL, he6]; omega) (by simp [earR, he6]; omega))
          · exact pE 3 (by omega) h3 (mka ext xa (by omega) hrxa
              (by simp [earL, he7]) (by simp [earR, he7]; omega)
              (by simp [earL, he7]) (by simp [earR, he7]; omega))
          · exact pE 3 (by omega) h3 (mka ext ya hya10 hrya
              (by simp [earL, he8]; omega) (by simp [earR, he8]; omega)
              (by simp [earL, he8]; omega) (by simp [earR, he8]; omega))
  rcases left7_class hr hL hu10 with ⟨xu, yu, hxu2, hyu5, hyu10, hrxu, hryu⟩ | ⟨hu3, hu7, hsu⟩ <;>
    rcases left7_class hr hL hv10 with ⟨xv, yv, hxv2, hyv5, hyv10, hrxv, hryv⟩ | ⟨hv3, hv7, hsv⟩
  · exact pair5 0 3 (by omega) (by omega) (by omega)
      (mk ⟨0, by omega⟩ xu xv (by omega) (by omega) hrxu hrxv
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega))
      (mk ⟨3, by omega⟩ yu yv hyu10 hyv10 hryu hryv
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega))
  · exact paired_vs_single hu10 hv10 hxu2 hyu5 hyu10 hrxu hryu hv3 hv7 hsv
  · rcases paired_vs_single hv10 hu10 hxv2 hyv5 hyv10 hrxv hryv hu3 hu7 hsu with
      ⟨s1, hs1, s2, hs2, hne, h1v, h1u, h2v, h2u⟩
    exact ⟨s1, hs1, s2, hs2, hne, h1u, h1v, h2u, h2v⟩
  · exact pair5 2 4 (by omega) (by omega) (by omega)
      (mk ⟨2, by omega⟩ u v hu10 hv10 (hr.refl u) (hr.refl v)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega))
      (mk ⟨4, by omega⟩ u v hu10 hv10 (hr.refl u) (hr.refl v)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        (by dsimp [earL]; omega) (by dsimp [earR]; omega))

private lemma good7_shared_ge_one {Es : Finset (Fin 19 × Fin 19)} (hG : Good7 Es)
    (hA4 : ∀ s : Fin 9, s.val ≤ 3 → s ∈ alive (edgeRel Es))
    {u v : Fin 19} (hu : u ∈ coreReps (edgeRel Es) (edgeRel_eqv Es))
    (hv : v ∈ coreReps (edgeRel Es) (edgeRel_eqv Es)) (huv : u < v) :
    1 ≤ (sharedEars (edgeRel Es) u v).card := by
  classical
  let r := edgeRel Es
  let hr := edgeRel_eqv Es
  have hu10 := (Finset.mem_filter.1 hu).2
  have hv10 := (Finset.mem_filter.1 hv).2
  have hnr : ¬ r u v := fun h => ne_of_lt huv
    (((mem_reps_iff hr).1 (Finset.mem_filter.1 hu).1).symm.trans
      ((rep_eq_of_rel hr h).trans ((mem_reps_iff hr).1 (Finset.mem_filter.1 hv).1)))
  rcases hG.2 with hL | hR
  · rcases left7_shared_ge_one hr hL hA4 hu10 hv10 hnr with ⟨s, hsA, hsu, hsv⟩
    exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hsA, hsu, hsv⟩⟩
  · let rf : Fin 19 → Fin 19 → Prop := fun a b => r (flipVert a) (flipVert b)
    have hrf : Equivalence rf :=
      ⟨fun _ => hr.refl _, fun h => hr.symm h, fun h1 h2 => hr.trans h1 h2⟩
    have hAf4 : ∀ s : Fin 9, s.val ≤ 3 → s ∈ (alive r).image flipEar := fun s hs =>
      Finset.mem_image.2 ⟨flipEar s, hA4 (flipEar s) (flipEar_le3 hs), flipEar_invol s⟩
    let uf : Fin 19 := ⟨9 - u.val, by omega⟩
    let vf : Fin 19 := ⟨9 - v.val, by omega⟩
    have hfu : flipVert uf = u :=
      Fin.ext (by rw [flipVert, dif_pos (by dsimp [uf]; omega)]; dsimp [uf]; omega)
    have hfv : flipVert vf = v :=
      Fin.ext (by rw [flipVert, dif_pos (by dsimp [vf]; omega)]; dsimp [vf]; omega)
    have hnrf : ¬ rf uf vf := by change ¬ r (flipVert uf) (flipVert vf); rwa [hfu, hfv]
    rcases left7_shared_ge_one hrf hR hAf4 (by dsimp [uf]; omega) (by dsimp [vf]; omega) hnrf with
      ⟨sf, hsfA, ⟨x, hx10, hxu, hxl, hxr⟩, ⟨y, hy10, hyv, hyl, hyr⟩⟩
    rcases Finset.mem_image.1 hsfA with ⟨s, hsA, rfl⟩
    have hxh : hits r u s := ⟨flipVert x, by simp [flipVert, hx10]; omega,
      hfu ▸ hxu, by
        have hsub : 9 - (9 - x.val) = x.val := by omega
        simp only [flipVert, hx10, ↓reduceDIte]
        exact (flipEar_interval s (x := 9 - x.val) (by omega)).1
          ⟨by rw [hsub]; exact hxl, by rw [hsub]; exact hxr⟩⟩
    have hyh : hits r v s := ⟨flipVert y, by simp [flipVert, hy10]; omega,
      hfv ▸ hyv, by
        have hsub : 9 - (9 - y.val) = y.val := by omega
        simp only [flipVert, hy10, ↓reduceDIte]
        exact (flipEar_interval s (x := 9 - y.val) (by omega)).1
          ⟨by rw [hsub]; exact hyl, by rw [hsub]; exact hyr⟩⟩
    exact Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hsA, hxh, hyh⟩⟩

private lemma good7_shared_ge_two {Es : Finset (Fin 19 × Fin 19)} (hG : Good7 Es)
    (hA5 : ∀ s : Fin 9, s.val ≤ 4 → s ∈ alive (edgeRel Es))
    (hAcard : 6 ≤ (alive (edgeRel Es)).card)
    {u v : Fin 19} (hu : u ∈ coreReps (edgeRel Es) (edgeRel_eqv Es))
    (hv : v ∈ coreReps (edgeRel Es) (edgeRel_eqv Es)) (huv : u < v) :
    2 ≤ (sharedEars (edgeRel Es) u v).card := by
  classical
  let r := edgeRel Es
  let hr := edgeRel_eqv Es
  have hu10 := (Finset.mem_filter.1 hu).2
  have hv10 := (Finset.mem_filter.1 hv).2
  obtain ⟨ext, hextA, hext5⟩ : ∃ ext ∈ alive r, 5 ≤ ext.val := by
    by_contra hnone
    have hsub : alive r ⊆ Finset.univ.filter fun s : Fin 9 => s.val ≤ 4 := fun s hs =>
      Finset.mem_filter.2 ⟨Finset.mem_univ s, by
        by_contra hgt; exact hnone ⟨s, hs, by omega⟩⟩
    have h5c : (Finset.univ.filter fun s : Fin 9 => s.val ≤ 4).card = 5 := by
      rw [← Finset.card_range 5]; symm
      refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
        (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          dsimp; rw [Finset.mem_range] at ht; omega⟩)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun s hs => ⟨s.val, Finset.mem_range.2 (by
          have := (Finset.mem_filter.1 hs).2; omega), Fin.ext rfl⟩)
    have hle5 := Finset.card_le_card hsub
    change 6 ≤ (alive r).card at hAcard; rw [h5c] at hle5; omega
  rcases hG.2 with hL | hR
  · rcases left7_shared_ge_two hr hL hA5 hextA hext5 hu10 hv10 with
      ⟨s1, hs1, s2, hs2, hne, h1u, h1v, h2u, h2v⟩
    exact card_ge_two_of_mem (Finset.mem_filter.2 ⟨hs1, h1u, h1v⟩)
      (Finset.mem_filter.2 ⟨hs2, h2u, h2v⟩) hne
  · let rf : Fin 19 → Fin 19 → Prop := fun a b => r (flipVert a) (flipVert b)
    have hrf : Equivalence rf :=
      ⟨fun _ => hr.refl _, fun h => hr.symm h, fun h1 h2 => hr.trans h1 h2⟩
    have hAf5 : ∀ s : Fin 9, s.val ≤ 4 → s ∈ (alive r).image flipEar := fun s hs =>
      Finset.mem_image.2 ⟨flipEar s, hA5 (flipEar s) (flipEar_le4 hs), flipEar_invol s⟩
    have hextfA : flipEar ext ∈ (alive r).image flipEar := Finset.mem_image_of_mem flipEar hextA
    have hextf5 : 5 ≤ (flipEar ext).val := flipEar_ge5 hext5
    let uf : Fin 19 := ⟨9 - u.val, by omega⟩
    let vf : Fin 19 := ⟨9 - v.val, by omega⟩
    have hfu : flipVert uf = u :=
      Fin.ext (by rw [flipVert, dif_pos (by dsimp [uf]; omega)]; dsimp [uf]; omega)
    have hfv : flipVert vf = v :=
      Fin.ext (by rw [flipVert, dif_pos (by dsimp [vf]; omega)]; dsimp [vf]; omega)
    have huf10 : uf.val < 10 := Nat.lt_of_le_of_lt (Nat.sub_le 9 u.val) (by omega)
    have hvf10 : vf.val < 10 := Nat.lt_of_le_of_lt (Nat.sub_le 9 v.val) (by omega)
    rcases left7_shared_ge_two hrf hR hAf5 hextfA hextf5 huf10 hvf10 with
      ⟨sf1, hsf1, sf2, hsf2, hnef, h1u, h1v, h2u, h2v⟩
    have unflip : ∀ {sf w wf}, sf ∈ (alive r).image flipEar → flipVert wf = w →
        hits rf wf sf → flipEar sf ∈ alive r ∧ hits r w (flipEar sf) := by
      intro sf w wf hsf hfw ⟨x, hx10, hxw, hxl, hxr⟩
      rcases Finset.mem_image.1 hsf with ⟨s, hsA, rfl⟩
      rw [flipEar_invol]
      refine ⟨hsA, flipVert x, by simp [flipVert, hx10]; omega, hfw ▸ hxw, ?_⟩
      have hsub : 9 - (9 - x.val) = x.val := by omega
      simp only [flipVert, hx10, ↓reduceDIte]
      exact (flipEar_interval s (x := 9 - x.val) (by omega)).1
        ⟨by rw [hsub]; exact hxl, by rw [hsub]; exact hxr⟩
    have hne' : flipEar sf1 ≠ flipEar sf2 := fun h =>
      hnef (by rw [← flipEar_invol sf1, h, flipEar_invol])
    exact card_ge_two_of_mem
      (Finset.mem_filter.2 ⟨(unflip hsf1 hfu h1u).1, (unflip hsf1 hfu h1u).2, (unflip hsf1 hfv
        h1v).2⟩)
      (Finset.mem_filter.2 ⟨(unflip hsf2 hfu h2u).1, (unflip hsf2 hfu h2u).2, (unflip hsf2 hfv
        h2v).2⟩)
      hne'

private def InvMid (Es : Finset (Fin 19 × Fin 19)) : Prop :=
  (∀ s : Fin 9, s.val ≤ 4 → s ∈ alive (edgeRel Es)) ∧
  ((8 ≤ (coreReps (edgeRel Es) (edgeRel_eqv Es)).card ∧
    CoreOnlyFarPairs (edgeRel Es) ∧
    ∃ x y : Fin 19, isCornerPair x y ∧ edgeRel Es x y) ∨
   Good7 Es)

private lemma invMid_of_invHigh {Es : Finset (Fin 19 × Fin 19)} (h : InvHigh Es) : InvMid Es := by
  rcases h with ⟨hal7, hfar, ⟨cx, cy, hcc, hrc⟩, _⟩
  refine ⟨fun s hs => hal7 s (by omega), ?_⟩
  by_cases hc8 : 8 ≤ (coreReps (edgeRel Es) (edgeRel_eqv Es)).card
  · exact Or.inl ⟨hc8, hfar, cx, cy, hcc, hrc⟩
  · right
    rcases card_coreReps_of_far (edgeRel_eqv Es) hfar with ⟨hge7, _, hc7_all⟩
    have hc7 : (coreReps (edgeRel Es) (edgeRel_eqv Es)).card = 7 := by omega
    refine ⟨hc7, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x y hx10 hy10 hxy hrel
      have hf := hfar x y hx10 hy10 hxy hrel
      unfold isFarPair at hf; omega
    · intro x hx
      rcases hc7_all hc7 x hx with ⟨y, hf, hry⟩
      unfold isFarPair at hf
      exact ⟨y, by omega, by omega, hry⟩
    · have hall := hc7_all hc7
      let z0 : Fin 19 := ⟨0, by omega⟩
      let z1 : Fin 19 := ⟨1, by omega⟩
      let z2 : Fin 19 := ⟨2, by omega⟩
      rcases hall z0 (by simp [z0]) with ⟨y0, hf0, hr0⟩
      rcases hall z1 (by simp [z1]) with ⟨y1, hf1, hr1⟩
      rcases hall z2 (by simp [z2]) with ⟨y2, hf2, hr2⟩
      have hr := edgeRel_eqv Es
      have hn01 : y0.val ≠ y1.val := fun he => by
        have hy : y0 = y1 := Fin.ext he
        have h7 := (hfar z0 z1 (by simp [z0]) (by simp [z1]) (by simp [z0, z1])
          (hr.trans hr0 (hy ▸ hr.symm hr1))).2.1
        simp [z1] at h7
      have hn02 : y0.val ≠ y2.val := fun he => by
        have hy : y0 = y2 := Fin.ext he
        have h7 := (hfar z0 z2 (by simp [z0]) (by simp [z2]) (by simp [z0, z2])
          (hr.trans hr0 (hy ▸ hr.symm hr2))).2.1
        simp [z2] at h7
      have hn12 : y1.val ≠ y2.val := fun he => by
        have hy : y1 = y2 := Fin.ext he
        have h7 := (hfar z1 z2 (by simp [z1]) (by simp [z2]) (by simp [z1, z2])
          (hr.trans hr1 (hy ▸ hr.symm hr2))).2.1
        simp [z2] at h7
      unfold isFarPair at hf0 hf1 hf2
      if h0 : y0.val = 8 then
        have hy : y0 = ⟨8, by omega⟩ := Fin.ext h0; exact ⟨z0, by simp [z0], hy ▸ hr0⟩
      else if h1 : y1.val = 8 then
        have hy : y1 = ⟨8, by omega⟩ := Fin.ext h1; exact ⟨z1, by simp [z1], hy ▸ hr1⟩
      else
        have hy : y2 = ⟨8, by omega⟩ := Fin.ext (by dsimp; omega)
        exact ⟨z2, by simp [z2], hy ▸ hr2⟩
    · have hall := hc7_all hc7
      let z0 : Fin 19 := ⟨0, by omega⟩
      let z1 : Fin 19 := ⟨1, by omega⟩
      let z2 : Fin 19 := ⟨2, by omega⟩
      rcases hall z0 (by simp [z0]) with ⟨y0, hf0, hr0⟩
      rcases hall z1 (by simp [z1]) with ⟨y1, hf1, hr1⟩
      rcases hall z2 (by simp [z2]) with ⟨y2, hf2, hr2⟩
      have hr := edgeRel_eqv Es
      have hn01 : y0.val ≠ y1.val := fun he => by
        have hy : y0 = y1 := Fin.ext he
        have h7 := (hfar z0 z1 (by simp [z0]) (by simp [z1]) (by simp [z0, z1])
          (hr.trans hr0 (hy ▸ hr.symm hr1))).2.1
        simp [z1] at h7
      have hn02 : y0.val ≠ y2.val := fun he => by
        have hy : y0 = y2 := Fin.ext he
        have h7 := (hfar z0 z2 (by simp [z0]) (by simp [z2]) (by simp [z0, z2])
          (hr.trans hr0 (hy ▸ hr.symm hr2))).2.1
        simp [z2] at h7
      have hn12 : y1.val ≠ y2.val := fun he => by
        have hy : y1 = y2 := Fin.ext he
        have h7 := (hfar z1 z2 (by simp [z1]) (by simp [z2]) (by simp [z1, z2])
          (hr.trans hr1 (hy ▸ hr.symm hr2))).2.1
        simp [z2] at h7
      unfold isFarPair at hf0 hf1 hf2
      if h0 : y0.val = 9 then
        have hy : y0 = ⟨9, by omega⟩ := Fin.ext h0; exact ⟨z0, by simp [z0], hy ▸ hr0⟩
      else if h1 : y1.val = 9 then
        have hy : y1 = ⟨9, by omega⟩ := Fin.ext h1; exact ⟨z1, by simp [z1], hy ▸ hr1⟩
      else
        have hy : y2 = ⟨9, by omega⟩ := Fin.ext (by dsimp; omega)
        exact ⟨z2, by simp [z2], hy ▸ hr2⟩
    · rintro ⟨x, y, hx2, hy5, hy6, hrxy⟩
      have hf := hfar x y (by omega) (by omega) (Fin.lt_def.2 (by omega)) hrxy
      unfold isFarPair at hf; omega

private lemma good7_erase {E1 E2 : Finset (Fin 19 × Fin 19)} {s : Fin 9}
    (hG : Good7 E1)
    (hal : alive (edgeRel E2) = (by classical exact (alive (edgeRel E1)).erase s))
    (hcore : ∀ x y : Fin 19, x.val < 10 → y.val < 10 → (edgeRel E2 x y ↔ edgeRel E1 x y)) :
    Good7 E2 := by
  classical
  refine ⟨by rw [core_eq_congr hcore]; exact hG.1, ?_⟩
  have left_mono : ∀ {r1 r2 : Fin 19 → Fin 19 → Prop} {A1 A2 : Finset (Fin 9)},
      Left7 r1 A1 → A2 ⊆ A1 →
      (∀ x y : Fin 19, x.val < 10 → y.val < 10 → (r2 x y ↔ r1 x y)) →
      Left7 r2 A2 := by
    intro r1 r2 A1 A2 ⟨h1, h2, ⟨x8, hx8, hr8⟩, ⟨x9, hx9, hr9⟩, h5⟩ hsub hiff
    refine ⟨fun x y hx hy hlt hr => h1 x y hx hy hlt ((hiff x y hx hy).1 hr),
      fun x hx => let ⟨y, hy5, hy10, hr⟩ := h2 x hx
        ⟨y, hy5, hy10, (hiff x y (by omega) hy10).2 hr⟩,
      ⟨x8, hx8, (hiff x8 _ (by omega) (by dsimp; omega)).2 hr8⟩,
      ⟨x9, hx9, (hiff x9 _ (by omega) (by dsimp; omega)).2 hr9⟩,
      fun ⟨x, y, hx2, hy5, hy6, hr⟩ hm =>
        h5 ⟨x, y, hx2, hy5, hy6, (hiff x y (by omega) (by omega)).1 hr⟩ (hsub hm)⟩
  have hsub : alive (edgeRel E2) ⊆ alive (edgeRel E1) := hal ▸ Finset.erase_subset _ _
  rcases hG.2 with hL | hR
  · exact Or.inl (left_mono hL hsub hcore)
  · refine Or.inr (left_mono (A1 := (alive (edgeRel E1)).image flipEar)
      (A2 := (alive (edgeRel E2)).image flipEar) hR (Finset.image_subset_image hsub)
      fun x y hx hy => hcore (flipVert x) (flipVert y)
        (by rw [flipVert, dif_pos hx]; dsimp; omega)
        (by rw [flipVert, dif_pos hy]; dsimp; omega))

private lemma invMid_step {E1 E2 : Finset (Fin 19 × Fin 19)}
    (hE1 : E1 ⊆ allEdges) (hE2 : E2 ⊆ allEdges)
    (href : ∀ a b, edgeRel E1 a b → edgeRel E2 a b)
    (hcard1 : 13 ≤ (reps (edgeRel E1) (edgeRel_eqv E1)).card)
    (hcard : (reps (edgeRel E1) (edgeRel_eqv E1)).card =
      (reps (edgeRel E2) (edgeRel_eqv E2)).card + 1)
    (hdrop : (quotEdges allEdges (edgeRel E1) (edgeRel_eqv E1)).card =
      (quotEdges allEdges (edgeRel E2) (edgeRel_eqv E2)).card + 7)
    (hinv : InvMid E1) : InvMid E2 := by
  classical
  let r := edgeRel E1
  let hr := edgeRel_eqv E1
  rcases hinv with ⟨hal5, hbranch⟩
  have hsurv : ∀ s : Fin 9, s.val ≤ 4 → s ∈ alive (edgeRel E2) := fun s hs => by
    apply ear_survives hE1 hE2 href hcard hdrop (hal5 s hs)
    rcases earLen_eq s with ⟨h0, h4, _, _⟩
    omega
  rcases step_dichotomy hE1 hE2 href hcard hdrop with
    ⟨s, _, _, hal_eq, hcore_iff⟩ | ⟨u, hu, v, hv, huv, hd, hal_eq, hs_iff⟩
  · refine ⟨hsurv, ?_⟩
    rcases hbranch with ⟨hc8, hfar, cx, cy, hcc, hrc⟩ | hG
    · refine Or.inl ⟨(core_eq_congr hcore_iff).symm ▸ hc8,
        fun x y hx hy hlt hrel => hfar x y hx hy hlt ((hcore_iff x y hx hy).1 hrel),
        cx, cy, hcc, href cx cy hrc⟩
    · exact Or.inr (good7_erase hG hal_eq hcore_iff)
  · refine ⟨hsurv, ?_⟩
    rcases hbranch with ⟨hc8_ge, hfar, cx, cy, hcc, hrc⟩ | hG
    · change ((coreReps r hr).card - 1) + (sharedEars r u v).card = 7 at hd
      change 8 ≤ (coreReps r hr).card at hc8_ge
      have hc8 : (coreReps r hr).card = 8 := by omega
      have hsh0 : ∀ s, s ∉ sharedEars r u v := by
        have hemp : sharedEars r u v = ∅ :=
        Finset.card_eq_zero.1 (by rw [hc8] at hd; exact Nat.add_left_cancel hd)
        intro s; rw [hemp]; exact Finset.notMem_empty s
      have hu10 := (Finset.mem_filter.1 hu).2
      have hv10 := (Finset.mem_filter.1 hv).2
      have no5 : ∀ (k : ℕ) (hk : k ≤ 4) (x y : Fin 19), x.val < 10 → y.val < 10 →
          r x u → r y v →
          earL ⟨k, by omega⟩ ≤ x.val → x.val ≤ earR ⟨k, by omega⟩ →
          earL ⟨k, by omega⟩ ≤ y.val → y.val ≤ earR ⟨k, by omega⟩ → False :=
        fun k hk x y hx hy hxu hyv h1 h2 h3 h4 =>
          hsh0 ⟨k, by omega⟩ (mem_sharedEars_of_mem hx hy hxu hyv
            (hal5 ⟨k, by omega⟩ hk) h1 h2 h3 h4)
      have hu_s : ∀ z : Fin 19, z.val < 10 → r z u → z = u := by
        rcases far_class_dichotomy hr hfar hu with hs | ⟨yu, hfu, hru, _⟩
        · exact hs
        · exfalso
          unfold isFarPair at hfu
          by_cases hv4 : v.val ≤ 4
          · exact no5 0 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega)
          · exact no5 3 (by omega) yu v (by omega) hv10 (hr.symm hru) (hr.refl v)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega)
              (by dsimp [earL]; omega) (by dsimp [earR]; omega)
      have hv_s : ∀ z : Fin 19, z.val < 10 → r z v → z = v := by
        rcases far_class_dichotomy hr hfar hv with hs | ⟨yv, hfv, hrv, _⟩
        · exact hs
        · exfalso
          unfold isFarPair at hfv
          have : u.val < v.val := huv
          exact no5 0 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
      have huv_split : (u.val ≤ 1 ∧ 5 ≤ v.val) ∨ (u.val ≤ 4 ∧ 8 ≤ v.val) := by
        have : u.val < v.val := huv
        have hn0 : ¬ (u.val ≤ 4 ∧ v.val ≤ 4) := fun ⟨h1, h2⟩ =>
          no5 0 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        have hn3 : ¬ (5 ≤ u.val ∧ 5 ≤ v.val) := fun ⟨h1, h2⟩ =>
          no5 3 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        have hn4 : ¬ (2 ≤ u.val ∧ u.val ≤ 7 ∧ 2 ≤ v.val ∧ v.val ≤ 7) := fun ⟨h1, h2, h3, h4⟩ =>
          no5 4 (by omega) u v hu10 hv10 (hr.refl u) (hr.refl v)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega)
        omega
      have hc2_7 : (coreReps (edgeRel E2) (edgeRel_eqv E2)).card = 7 := by
        have h1 : (coreReps r hr).card + (alive r).card = (reps r hr).card :=
          card_coreReps_add_alive hE1
        have h2 : (coreReps (edgeRel E2) (edgeRel_eqv E2)).card + (alive r).card =
            (reps (edgeRel E2) (edgeRel_eqv E2)).card := by
          rw [← hal_eq]; exact card_coreReps_add_alive hE2
        rw [hc8, hcard, ← h2] at h1; omega
      rcases (card_coreReps_of_far hr hfar).2.1 hc8 with
        ⟨p1, p2, hp12, ⟨q1, hfq1, hrq1⟩, ⟨q2, hfq2, hrq2⟩⟩
      have hp12' : p1.val < p2.val := hp12
      have hfp1 := hfq1; have hfp2 := hfq2
      unfold isFarPair at hfp1 hfp2
      have hq_ne : q1.val ≠ q2.val := fun he => by
        have := hfar p1 p2 (by omega) (by omega) hp12
          (hr.trans hrq1 (Fin.ext he ▸ hr.symm hrq2))
        unfold isFarPair at this; omega
      have hu_np1 : u.val ≠ p1.val := fun he => by
        have := hu_s q1 (by omega) (Fin.ext he ▸ hr.symm hrq1); omega
      have hu_np2 : u.val ≠ p2.val := fun he => by
        have := hu_s q2 (by omega) (Fin.ext he ▸ hr.symm hrq2); omega
      have hv_nq1 : v.val ≠ q1.val := fun he => by
        have := hv_s p1 (by omega) (Fin.ext he ▸ hrq1); omega
      have hv_nq2 : v.val ≠ q2.val := fun he => by
        have := hv_s p2 (by omega) (Fin.ext he ▸ hrq2); omega
      have hruv2 : edgeRel E2 u v :=
        (hs_iff u v).2 (Or.inr ⟨Or.inl (hr.refl u), Or.inr (hr.refl v)⟩)
      right
      refine ⟨hc2_7, ?_⟩
      rcases huv_split with ⟨hu1, hv5⟩ | ⟨hu4, hv8⟩
      · left
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro x y hx10 hy10 hxy hrel
          rcases (hs_iff x y).1 hrel with h | ⟨hx | hx, hy | hy⟩
          · have hf := hfar x y hx10 hy10 hxy h; unfold isFarPair at hf; omega
          · exact False.elim (ne_of_lt hxy ((hu_s x hx10 hx).trans (hu_s y hy10 hy).symm))
          · rw [hu_s x hx10 hx, hv_s y hy10 hy]; omega
          · rw [hv_s x hx10 hx, hu_s y hy10 hy] at hxy; exact False.elim (not_lt_of_gt huv hxy)
          · exact False.elim (ne_of_lt hxy ((hv_s x hx10 hx).trans (hv_s y hy10 hy).symm))
        · intro x hx
          if hxu : x.val = u.val then
            exact ⟨v, hv5, hv10, Fin.ext hxu.symm ▸ hruv2⟩
          else if hx1 : x.val = p1.val then
            exact ⟨q1, by omega, by omega, href _ _ (Fin.ext hx1.symm ▸ hrq1)⟩
          else
            have hx2 : x.val = p2.val := by omega
            exact ⟨q2, by omega, by omega, href _ _ (Fin.ext hx2.symm ▸ hrq2)⟩
        · -- Check 8 is hit: p2 = 2 so q2 in {8, 9}; if v = 8 done, else {q1, q2} contains 8!
          if hv8' : v.val = 8 then
            have h' : v = ⟨8, by omega⟩ := Fin.ext hv8'
            exact ⟨u, by omega, h' ▸ hruv2⟩
          else if hq18 : q1.val = 8 then
            have h' : q1 = ⟨8, by omega⟩ := Fin.ext hq18
            exact ⟨p1, by omega, href _ _ (h' ▸ hrq1)⟩
          else if hq28 : q2.val = 8 then
            have h' : q2 = ⟨8, by omega⟩ := Fin.ext hq28
            exact ⟨p2, by omega, href _ _ (h' ▸ hrq2)⟩
          else
            have hp2_2 : p2.val = 2 := by omega
            have hq2_ne7 : q2.val ≠ 7 := fun hq => hfp2.2.2.2 ⟨hp2_2, hq⟩
            rcases hcc with ⟨hcx1, hcy89⟩
            have hcx_nu : cx.val ≠ u.val := fun he => by
              have := hu_s cy (by omega) (Fin.ext he ▸ hr.symm hrc); omega
            have hcx_p1 : cx = p1 := Fin.ext (by omega)
            have hq1_cy : q1 = cy := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have hf := hfar q1 cy (by omega) (by omega) hlt
                  (hr.trans (hr.symm hrq1) (hcx_p1 ▸ hrc))
                unfold isFarPair at hf; omega
              · have hf := hfar cy q1 (by omega) (by omega) hlt
                  (hr.trans (hr.symm hrc) (hcx_p1.symm ▸ hrq1))
                unfold isFarPair at hf; omega
            have hq1_v : q1.val = cy.val := congrArg Fin.val hq1_cy
            omega
        · if hv9' : v.val = 9 then
            have h' : v = ⟨9, by omega⟩ := Fin.ext hv9'
            exact ⟨u, by omega, h' ▸ hruv2⟩
          else if hq19 : q1.val = 9 then
            have h' : q1 = ⟨9, by omega⟩ := Fin.ext hq19
            exact ⟨p1, by omega, href _ _ (h' ▸ hrq1)⟩
          else if hq29 : q2.val = 9 then
            have h' : q2 = ⟨9, by omega⟩ := Fin.ext hq29
            exact ⟨p2, by omega, href _ _ (h' ▸ hrq2)⟩
          else
            have hp2_2 : p2.val = 2 := by omega
            have hq2_ne7 : q2.val ≠ 7 := fun hq => hfp2.2.2.2 ⟨hp2_2, hq⟩
            rcases hcc with ⟨hcx1, hcy89⟩
            have hcx_nu : cx.val ≠ u.val := fun he => by
              have := hu_s cy (by omega) (Fin.ext he ▸ hr.symm hrc); omega
            have hcx_p1 : cx = p1 := Fin.ext (by omega)
            have hq1_cy : q1 = cy := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hlt
              · have hf := hfar q1 cy (by omega) (by omega) hlt
                  (hr.trans (hr.symm hrq1) (hcx_p1 ▸ hrc))
                unfold isFarPair at hf; omega
              · have hf := hfar cy q1 (by omega) (by omega) hlt
                  (hr.trans (hr.symm hrc) (hcx_p1.symm ▸ hrq1))
                unfold isFarPair at hf; omega
            have hq1_v : q1.val = cy.val := congrArg Fin.val hq1_cy
            omega
        · rintro ⟨x, y, hx2, hy5, hy6, hrxy⟩ h5in
          rw [hal_eq] at h5in
          have hv_le6 : v.val ≤ 6 := by
            rcases (hs_iff x y).1 hrxy with h | ⟨hx | hx, hy | hy⟩
            · have hf := hfar x y (by omega) (by omega) (Fin.lt_def.2 (by omega)) h
              unfold isFarPair at hf; omega
            · have := (hu_s x (by omega) hx).trans (hu_s y (by omega) hy).symm
              have := congrArg Fin.val this; omega
            · rw [← hv_s y (by omega) hy]; exact hy6
            · rw [hv_s x (by omega) hx] at hx2; omega
            · have := (hv_s x (by omega) hx).trans (hv_s y (by omega) hy).symm
              have := congrArg Fin.val this; omega
          exact hsh0 ⟨5, by omega⟩ (mem_sharedEars_of_mem hu10 hv10 (hr.refl u) (hr.refl v)
            h5in (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
      · right
        unfold Right7
        have hfv_lt : ∀ a : Fin 19, a.val < 10 → (flipVert a).val = 9 - a.val := fun a ha => by
          simp [flipVert, ha]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro x y hx10 hy10 hxy hrel
          have : x.val < y.val := hxy
          have hfxy : flipVert y < flipVert x := Fin.lt_def.2 (by
            rw [hfv_lt x hx10, hfv_lt y hy10]; omega)
          have hfx10 : (flipVert x).val < 10 := by rw [hfv_lt x hx10]; omega
          have hfy10 : (flipVert y).val < 10 := by rw [hfv_lt y hy10]; omega
          rcases (hs_iff (flipVert y) (flipVert x)).1 ((edgeRel_eqv E2).symm hrel) with
            h | ⟨hy' | hy', hx' | hx'⟩
          · have hf := hfar _ _ hfy10 hfx10 hfxy h
            unfold isFarPair at hf; rw [hfv_lt x hx10, hfv_lt y hy10] at hf; omega
          · exact False.elim (ne_of_lt hfxy ((hu_s _ hfy10 hy').trans (hu_s _ hfx10 hx').symm))
          · have e1 := congrArg Fin.val (hu_s _ hfy10 hy')
            have e2 := congrArg Fin.val (hv_s _ hfx10 hx')
            rw [hfv_lt y hy10] at e1; rw [hfv_lt x hx10] at e2; omega
          · rw [hv_s _ hfy10 hy', hu_s _ hfx10 hx'] at hfxy
            exact False.elim (not_lt_of_gt huv hfxy)
          · exact False.elim (ne_of_lt hfxy ((hv_s _ hfy10 hy').trans (hv_s _ hfx10 hx').symm))
        · intro x hx
          have hfx_val : (flipVert x).val = 9 - x.val := hfv_lt x (by omega)
          have mk_y : ∀ a : Fin 19, a.val ≤ 4 → edgeRel E2 a (flipVert x) →
              ∃ y : Fin 19, 5 ≤ y.val ∧ y.val < 10 ∧
                edgeRel E2 (flipVert x) (flipVert y) := fun a ha hra => by
            refine ⟨⟨9 - a.val, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
            have : flipVert ⟨9 - a.val, by omega⟩ = a :=
              Fin.ext (by rw [flipVert, dif_pos (by dsimp; omega)]; dsimp; omega)
            rw [this]; exact (edgeRel_eqv E2).symm hra
          if hxv : 9 - x.val = v.val then
            exact mk_y u hu4 (Fin.ext (hfx_val.trans hxv).symm ▸ hruv2)
          else if hxq1 : 9 - x.val = q1.val then
            exact mk_y p1 (by omega) (href _ _ (Fin.ext (hfx_val.trans hxq1).symm ▸ hrq1))
          else
            have hxq2 : 9 - x.val = q2.val := by omega
            exact mk_y p2 (by omega) (href _ _ (Fin.ext (hfx_val.trans hxq2).symm ▸ hrq2))
        · -- flipVert 8 = 1: check 1 is paired with some w in {7, 8, 9}
          have hf8 : flipVert ⟨8, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by simp [flipVert])
          dsimp only
          rw [hf8]
          have mk_x : ∀ b : Fin 19, 7 ≤ b.val → b.val < 10 → edgeRel E2 ⟨1, by omega⟩ b →
              ∃ x8 : Fin 19, x8.val ≤ 2 ∧ edgeRel E2 (flipVert x8) ⟨1, by omega⟩ :=
            fun b hb7 hb10 hrb => ⟨⟨9 - b.val, by omega⟩, by dsimp; omega, by
              have hfb : flipVert ⟨9 - b.val, by omega⟩ = b :=
                Fin.ext (by rw [flipVert, dif_pos (by dsimp; omega)]; dsimp; omega)
              rw [hfb]; exact (edgeRel_eqv E2).symm hrb⟩
          have hnot27_1 : ¬ (p1.val = 2 ∧ q1.val = 7) := hfp1.2.2.2
          have hnot27_2 : ¬ (p2.val = 2 ∧ q2.val = 7) := hfp2.2.2.2
          have hnot_cx : cx.val ≤ 1 := hcc.1
          if hp11 : p1.val = 1 then
            have hp : p1 = ⟨1, by omega⟩ := Fin.ext hp11
            exact mk_x q1 (by omega) (by omega) (href _ _ (hp ▸ hrq1))
          else if hp21 : p2.val = 1 then
            have hp : p2 = ⟨1, by omega⟩ := Fin.ext hp21
            exact mk_x q2 (by omega) (by omega) (href _ _ (hp ▸ hrq2))
          else
            -- p1 = 0, p2 = 2, so q2 in {8, 9}; since v in {8, 9} \ {q1, q2}, q1 in {7, 8, 9},
            -- actually here u could be 1, or not? Check: if p1=0, p2=2 and u != 1:
            -- Wait: could p1=0, p2=2 and u=3, v=9? Let's handle both!
            have hu1' : u.val = 1 := by
              -- p1 = 0, p2 = 2 => q2 in {8, 9}; v in {8, 9}, v != q2, so {v, q2} = {8, 9},
              -- hence q1 = 7! That contradicts the existence of corner pair (cx, cy)!
              have hp10' : p1.val = 0 := by omega
              have hp22' : p2.val = 2 := by omega
              have hq17' : q1.val = 7 := by omega
              rcases hcc with ⟨hcx1, hcy89⟩
              have hcx_lt : cx < cy := Fin.lt_def.2 (by omega)
              -- cx in {0, 1}, cy in {8, 9}, r cx cy: since p1=0 is paired with q1=7, cx != 0,
              -- so cx = 1 is paired with cy, contradicting p1=0, p2=2!
              exfalso
              by_cases hcx0 : cx.val = 0
              · have hcxe : cx = p1 := Fin.ext (hcx0.trans hp10'.symm)
                have hq1cy : r q1 cy := hr.trans (hr.symm hrq1) (hcxe ▸ hrc)
                have := hfar q1 cy (by omega) (by omega) (Fin.lt_def.2 (by omega)) hq1cy
                unfold isFarPair at this; omega
              · have hcx1' : cx.val = 1 := by omega
                have hcy_ne1 : cy.val ≠ q1.val := by omega
                have hcy_eq2 : cy = q2 := by
                  by_contra hne
                  -- Then p1, p2, cx are 3 distinct far pairs, forcing |coreReps| <= 7 < 8!
                  have hc7' := (card_coreReps_of_far hr hfar).1
                  have hsub3 : insert cy (insert q2 (insert q1 (coreReps r hr))) ⊆
                      Finset.univ.filter fun z : Fin 19 => z.val < 10 := fun z hz => by
                    simp only [Finset.mem_insert] at hz
                    rcases hz with rfl | rfl | rfl | hz
                    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
                    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
                    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
                    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2⟩
                  have hnot_cr : ∀ a b : Fin 19, a < b → r a b → b ∉ coreReps r hr :=
                    fun a b hab hrab hm => not_lt_of_ge
                      ((mem_reps_iff hr).1 (Finset.mem_filter.1 hm).1 ▸
                        rep_le_of_rel hr (hr.symm hrab)) hab
                  have hq1n := hnot_cr p1 q1 (Fin.lt_def.2 (by omega)) hrq1
                  have hq2n := hnot_cr p2 q2 (Fin.lt_def.2 (by omega)) hrq2
                  have hcyn := hnot_cr cx cy hcx_lt hrc
                  have h10 : (Finset.univ.filter fun z : Fin 19 => z.val < 10).card = 10 := by
                    rw [← Finset.card_range 10]; symm
                    refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
                      (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩)
                      (fun _ _ _ _ h => congrArg Fin.val h)
                      (fun z hz => ⟨z.val, Finset.mem_range.2 (Finset.mem_filter.1 hz).2,
                        Fin.ext rfl⟩)
                  have hcd := Finset.card_le_card hsub3
                  rw [Finset.card_insert_of_notMem (by simp [hne, Fin.ext_iff, hcy_ne1, hcyn]),
                    Finset.card_insert_of_notMem (by simp [Fin.ext_iff, Ne.symm hq_ne, hq2n]),
                    Finset.card_insert_of_notMem hq1n, hc8, h10] at hcd
                  omega
                have := hfar cx p2 (by omega) (by omega) (Fin.lt_def.2 (by omega))
                  (hr.trans hrc (hcy_eq2 ▸ hr.symm hrq2))
                unfold isFarPair at this; omega
            have hu' : u = ⟨1, by omega⟩ := Fin.ext hu1'
            exact mk_x v (by omega) hv10 (hu' ▸ hruv2)
        · have hf9 : flipVert ⟨9, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [flipVert])
          dsimp only
          rw [hf9]
          have mk_x : ∀ b : Fin 19, 7 ≤ b.val → b.val < 10 → edgeRel E2 ⟨0, by omega⟩ b →
              ∃ x9 : Fin 19, x9.val ≤ 2 ∧ edgeRel E2 (flipVert x9) ⟨0, by omega⟩ :=
            fun b hb7 hb10 hrb => ⟨⟨9 - b.val, by omega⟩, by dsimp; omega, by
              have hfb : flipVert ⟨9 - b.val, by omega⟩ = b :=
                Fin.ext (by rw [flipVert, dif_pos (by dsimp; omega)]; dsimp; omega)
              rw [hfb]; exact (edgeRel_eqv E2).symm hrb⟩
          if hp10 : p1.val = 0 then
            have hp : p1 = ⟨0, by omega⟩ := Fin.ext hp10
            exact mk_x q1 (by omega) (by omega) (href _ _ (hp ▸ hrq1))
          else
            -- p1 = 1, p2 = 2, so cx <= 1 with cx != 0 => cx = 1; and q2 in {8, 9}, v in {8, 9},
            -- hence q1 = 7, contradicting corner pair (cx, cy)!
            exfalso
            have hp11' : p1.val = 1 := by omega
            have hp22' : p2.val = 2 := by omega
            have hnot27_2 : ¬ (p2.val = 2 ∧ q2.val = 7) := hfp2.2.2.2
            have hq17' : q1.val = 7 := by omega
            rcases hcc with ⟨hcx1, hcy89⟩
            by_cases hcx1' : cx.val = 1
            · have hcxe : cx = p1 := Fin.ext (hcx1'.trans hp11'.symm)
              have := hfar q1 cy (by omega) (by omega) (Fin.lt_def.2 (by omega))
                (hr.trans (hr.symm hrq1) (hcxe ▸ hrc))
              unfold isFarPair at this; omega
            · have hcy_ne1 : cy.val ≠ q1.val := by omega
              have hcy_eq2 : cy = q2 := by
                by_contra hne
                have hsub3 : insert cy (insert q2 (insert q1 (coreReps r hr))) ⊆
                    Finset.univ.filter fun z : Fin 19 => z.val < 10 := fun z hz => by
                  simp only [Finset.mem_insert] at hz
                  rcases hz with rfl | rfl | rfl | hz
                  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
                  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
                  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
                  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2⟩
                have hnot_cr : ∀ a b : Fin 19, a < b → r a b → b ∉ coreReps r hr :=
                  fun a b hab hrab hm => not_lt_of_ge
                    ((mem_reps_iff hr).1 (Finset.mem_filter.1 hm).1 ▸
                      rep_le_of_rel hr (hr.symm hrab)) hab
                have hq1n := hnot_cr p1 q1 (Fin.lt_def.2 (by omega)) hrq1
                have hq2n := hnot_cr p2 q2 (Fin.lt_def.2 (by omega)) hrq2
                have hcyn := hnot_cr cx cy (Fin.lt_def.2 (by omega)) hrc
                have h10 : (Finset.univ.filter fun z : Fin 19 => z.val < 10).card = 10 := by
                  rw [← Finset.card_range 10]; symm
                  refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
                    (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩)
                    (fun _ _ _ _ h => congrArg Fin.val h)
                    (fun z hz => ⟨z.val, Finset.mem_range.2 (Finset.mem_filter.1 hz).2, Fin.ext
                      rfl⟩)
                have hcd := Finset.card_le_card hsub3
                rw [Finset.card_insert_of_notMem (by simp [hne, Fin.ext_iff, hcy_ne1, hcyn]),
                  Finset.card_insert_of_notMem (by simp [Fin.ext_iff, Ne.symm hq_ne, hq2n]),
                  Finset.card_insert_of_notMem hq1n, hc8, h10] at hcd
                omega
              have := hfar cx p2 (by omega) (by omega) (Fin.lt_def.2 (by omega))
                (hr.trans hrc (hcy_eq2 ▸ hr.symm hrq2))
              unfold isFarPair at this; omega
        · rintro ⟨x, y, hx2, hy5, hy6, hrxy⟩ h5in
          rcases Finset.mem_image.1 h5in with ⟨t, htA, ht5⟩
          have ht6 : t = ⟨6, by omega⟩ := by
            have := congrArg flipEar ht5
            rw [flipEar_invol] at this
            rw [this]; apply Fin.ext; simp [flipEar]
          rw [ht6, hal_eq] at htA
          have hfx10 : (flipVert x).val < 10 := by rw [hfv_lt x (by omega)]; omega
          have hfy10 : (flipVert y).val < 10 := by rw [hfv_lt y (by omega)]; omega
          have hfy_ge3 : 3 ≤ (flipVert y).val := by rw [hfv_lt y (by omega)]; omega
          have hfx_ge7 : 7 ≤ (flipVert x).val := by rw [hfv_lt x (by omega)]; omega
          have hu_ge3 : 3 ≤ u.val := by
            rcases (hs_iff (flipVert y) (flipVert x)).1 ((edgeRel_eqv E2).symm hrxy) with
              h | ⟨hy' | hy', hx' | hx'⟩
            · have hf := hfar _ _ hfy10 hfx10 (Fin.lt_def.2 (by
                rw [hfv_lt x (by omega), hfv_lt y (by omega)]; omega)) h
              unfold isFarPair at hf; omega
            · have := congrArg Fin.val ((hu_s _ hfy10 hy').trans (hu_s _ hfx10 hx').symm)
              rw [hfv_lt x (by omega), hfv_lt y (by omega)] at this; omega
            · rw [← hu_s _ hfy10 hy']; exact hfy_ge3
            · have hveq := congrArg Fin.val (hv_s _ hfy10 hy')
              rw [hfv_lt y (by omega)] at hveq; omega
            · have := congrArg Fin.val ((hv_s _ hfy10 hy').trans (hv_s _ hfx10 hx').symm)
              rw [hfv_lt x (by omega), hfv_lt y (by omega)] at this; omega
          exact hsh0 ⟨6, by omega⟩ (mem_sharedEars_of_mem hu10 hv10 (hr.refl u) (hr.refl v)
            htA (by dsimp [earL]; omega) (by dsimp [earR]; omega)
            (by dsimp [earL]; omega) (by dsimp [earR]; omega))
    · exfalso
      have hca : (coreReps r hr).card + (alive r).card = (reps r hr).card :=
        card_coreReps_add_alive hE1
      change 13 ≤ (reps r hr).card at hcard1
      have hG1 : (coreReps r hr).card = 7 := hG.1
      have hA6 : 6 ≤ (alive r).card := by omega
      have hge2 : 2 ≤ (sharedEars r u v).card := good7_shared_ge_two hG hal5 hA6 hu hv huv
      change ((coreReps r hr).card - 1) + (sharedEars r u v).card = 7 at hd
      omega

private lemma not_pFlagWith_counterArr (K : Type) [Field K] :
    ¬ PFlagWith (counterArr K) counterExp := by
  classical
  rintro ⟨flag, hmono, hflag⟩
  have hrank : 19 - Module.finrank K (pInter (counterArr K)) = 18 := by
    rw [finrank_pInter_counterArr]
  -- Extract edge sets E k <= allEdges for k : Fin 18 with flag k = constFlat K (edgeRel (E k))
  let idx : ∀ k : ℕ, k < 18 → Fin (19 - Module.finrank K (pInter (counterArr K))) :=
    fun k hk => ⟨k, by omega⟩
  have hexE : ∀ k : ℕ, (hk : k < 18) →
      ∃ Ek : Finset (Fin 19 × Fin 19), Ek ⊆ allEdges ∧
        flag (idx k hk) = constFlat K (edgeRel Ek) ∧
        (reps (edgeRel Ek) (edgeRel_eqv Ek)).card = k + 2 := by
    intro k hk
    rcases hflag (idx k hk) with ⟨⟨B, hBA, hBfl⟩, hdim, _⟩
    let Ek := allEdges.filter fun p => hyp K p.1 p.2 ∈ B
    have hBarr : B = arrOf K Ek := by
      ext H
      simp only [arrOf, Ek, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun hHB => ?_, fun ⟨_, ⟨_, hHB⟩, hH⟩ => hH ▸ hHB⟩
      rcases Finset.mem_image.1 (hBA hHB) with ⟨p, hp, rfl⟩
      exact ⟨p, ⟨hp, hHB⟩, rfl⟩
    have hfl_eq : flag (idx k hk) = constFlat K (edgeRel Ek) := by
      rw [← hBfl, hBarr, pInter_arrOf]
    have hrc : (reps (edgeRel Ek) (edgeRel_eqv Ek)).card = k + 2 := by
      have hd' : Module.finrank K (flag (idx k hk)) -
          Module.finrank K (pInter (counterArr K)) = k + 1 := hdim
      rw [finrank_pInter_counterArr, hfl_eq, finrank_constFlat K (edgeRel_eqv Ek)] at hd'
      omega
    exact ⟨Ek, Finset.filter_subset _ _, hfl_eq, hrc⟩
  let E : ∀ k : ℕ, k < 18 → Finset (Fin 19 × Fin 19) := fun k hk =>
    if k = 17 then ∅ else Classical.choose (hexE k hk)
  have hE_props : ∀ k : ℕ, (hk : k < 18) →
      E k hk ⊆ allEdges ∧
      flag (idx k hk) = constFlat K (edgeRel (E k hk)) ∧
      (reps (edgeRel (E k hk)) (edgeRel_eqv (E k hk))).card = k + 2 := by
    intro k hk
    by_cases h17 : k = 17
    · subst h17
      simp only [E, ↓reduceIte]
      rcases hexE 17 hk with ⟨E17, _, hfl17, hrc17⟩
      have hfdim : Module.finrank K (flag (idx 17 hk)) = 19 := by
        rw [hfl17, finrank_constFlat K (edgeRel_eqv E17), hrc17]
      have htop : flag (idx 17 hk) = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [hfdim, Module.finrank_pi, Fintype.card_fin])
      have hemp : constFlat K (edgeRel (∅ : Finset (Fin 19 × Fin 19))) = ⊤ := by
        rw [← pInter_arrOf]; simp [arrOf, pInter]
      refine ⟨Finset.empty_subset _, htop.trans hemp.symm, ?_⟩
      have := finrank_constFlat K (edgeRel_eqv (∅ : Finset (Fin 19 × Fin 19)))
      rw [hemp, finrank_top, Module.finrank_pi, Fintype.card_fin] at this
      exact this.symm
    · simp only [E, h17, ↓reduceIte]
      exact Classical.choose_spec (hexE k hk)
  have hqcard : ∀ k : ℕ, (hk : k < 18) → 1 ≤ k →
      (quotEdges allEdges (edgeRel (E k hk)) (edgeRel_eqv (E k hk))).card =
        ∑ j ∈ Finset.range (k + 1), counterExp j := by
    intro k hk hk1
    rcases hE_props k hk with ⟨hEk, hfl, _⟩
    rcases hflag (idx k hk) with ⟨⟨B, hBA, hBfl⟩, hdim, hchar⟩
    have hAle : pInter (counterArr K) ≤ flag (idx k hk) := by
      have h1 : pInter (counterArr K) ≤ pInter B := pInter_mono hBA
      rwa [hBfl] at h1
    have hc1 := coeff_pChar_pred (counterArr_hyp K) hAle hk1 hdim
    have hc2 := congrArg (fun p : Polynomial ℤ => p.coeff k) hchar
    rw [hc1, coeff_prod_X_sub_C_pred] at hc2
    have hnat : (pRestrict (counterArr K) (flag (idx k hk))).card =
        ∑ j ∈ Finset.range (k + 1), counterExp j := by
      have hneg := neg_inj.1 hc2
      have hcast : ((∑ j ∈ Finset.range (k + 1), counterExp j : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (k + 1), (counterExp j : ℤ) := Nat.cast_sum _ _
      exact Int.ofNat.inj (hneg.trans hcast.symm)
    rwa [hfl, counterArr, card_pRestrict_arrOf_constFlat K allEdges (edgeRel_eqv _)] at hnat
  have href_step : ∀ k : ℕ, (hk : k + 1 < 18) →
      ∀ a b, edgeRel (E (k + 1) hk) a b → edgeRel (E k (by omega)) a b := by
    intro k hk a b hab
    have hle : flag (idx k (by omega)) ≤ flag (idx (k + 1) hk) :=
      hmono (Fin.le_def.2 (Nat.le_succ k))
    rw [(hE_props k (by omega)).2.1, (hE_props (k + 1) hk).2.1] at hle
    have hle' : constFlat K (edgeRel (E k (by omega))) ≤ hyp K a b :=
      hle.trans ((constFlat_le_hyp_iff K (edgeRel_eqv _)).2 hab)
    exact (constFlat_le_hyp_iff K (edgeRel_eqv _)).1 hle'
  have hdrop_step : ∀ k : ℕ, (hk : k + 1 < 18) → 1 ≤ k →
      (quotEdges allEdges (edgeRel (E (k + 1) hk)) (edgeRel_eqv _)).card =
        (quotEdges allEdges (edgeRel (E k (by omega))) (edgeRel_eqv _)).card +
          counterExp (k + 1) := by
    intro k hk hk1
    rw [hqcard (k + 1) hk (by omega), hqcard k (by omega) hk1, Finset.sum_range_succ]
  -- Step 17 -> 16
  have h16 : InvHigh (E 16 (by omega)) := by
    have hd := hdrop_step 16 (by omega) (by omega)
    have he17 : counterExp 17 = 9 := by simp [counterExp]
    have hE17 : E 17 (by omega) = ∅ := by simp [E]
    rw [he17, hE17] at hd
    exact step_17_to_16 (hE_props 16 (by omega)).1 (hE_props 16 (by omega)).2.2 hd
  -- Steps 16 -> 15 -> 14 -> 13 (all d = 8)
  have do_high : ∀ k : ℕ, (hk : k + 1 < 18) → 13 ≤ k → k ≤ 15 →
      InvHigh (E (k + 1) hk) → InvHigh (E k (by omega)) := fun k hk hlo hhi hinv => by
    have hd := hdrop_step k hk (by omega)
    have he : counterExp (k + 1) = 8 := by unfold counterExp; split_ifs <;> omega
    rw [he] at hd
    exact invHigh_step (hE_props (k + 1) hk).1 (hE_props k (by omega)).1 (href_step k hk)
      (by rw [(hE_props (k + 1) hk).2.2]; omega)
      (by rw [(hE_props (k + 1) hk).2.2, (hE_props k (by omega)).2.2]) hd hinv
  have h15 := do_high 15 (by omega) (by omega) (by omega) h16
  have h14 := do_high 14 (by omega) (by omega) (by omega) h15
  have h13 := invMid_of_invHigh (do_high 13 (by omega) (by omega) (by omega) h14)
  -- Steps 13 -> 12 -> 11 -> 10 (all d = 7)
  have do_mid : ∀ k : ℕ, (hk : k + 1 < 18) → 10 ≤ k → k ≤ 12 →
      InvMid (E (k + 1) hk) → InvMid (E k (by omega)) := fun k hk hlo hhi hinv => by
    have hd := hdrop_step k hk (by omega)
    have he : counterExp (k + 1) = 7 := by unfold counterExp; split_ifs <;> omega
    rw [he] at hd
    exact invMid_step (hE_props (k + 1) hk).1 (hE_props k (by omega)).1 (href_step k hk)
      (by rw [(hE_props (k + 1) hk).2.2]; omega)
      (by rw [(hE_props (k + 1) hk).2.2, (hE_props k (by omega)).2.2]) hd hinv
  have h12 := do_mid 12 (by omega) (by omega) (by omega) h13
  have h11 := do_mid 11 (by omega) (by omega) (by omega) h12
  have h10 := do_mid 10 (by omega) (by omega) (by omega) h11
  -- At k = 10: |reps| = 12 and {0..4} <= alive, so |alive| >= 5, forcing Good7 (E 10) and
  -- alive = {0..4}
  rcases h10 with ⟨hal10_5, hb10⟩
  let S5 : Finset (Fin 9) := Finset.univ.filter fun s => s.val ≤ 4
  have hS5_card : S5.card = 5 := by
    rw [← Finset.card_range 5]; symm
    refine Finset.card_bij (fun t ht => ⟨t, by rw [Finset.mem_range] at ht; omega⟩)
      (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        dsimp; rw [Finset.mem_range] at ht; omega⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun s hs => ⟨s.val, Finset.mem_range.2 (by
        have := (Finset.mem_filter.1 hs).2; omega), Fin.ext rfl⟩)
  have hS5_sub : S5 ⊆ alive (edgeRel (E 10 (by omega))) := fun s hs =>
    hal10_5 s (Finset.mem_filter.1 hs).2
  have hal10_ge5 : 5 ≤ (alive (edgeRel (E 10 (by omega)))).card :=
    hS5_card ▸ Finset.card_le_card hS5_sub
  have hca10 := card_coreReps_add_alive (hE_props 10 (by omega)).1
  rw [(hE_props 10 (by omega)).2.2] at hca10
  have hG10 : Good7 (E 10 (by omega)) := hb10.resolve_left fun ⟨hc8, _⟩ => by omega
  have hal10_eq : alive (edgeRel (E 10 (by omega))) = S5 :=
    (Finset.eq_of_subset_of_card_le hS5_sub (by rw [hG10.1] at hca10; rw [hS5_card]; omega)).symm
  -- Step 10 -> 9 (d = 6): forces ear absorption of s = 4, leaving Good7 (E 9) and alive = {0..3}
  have hd9 := hdrop_step 9 (by omega) (by omega)
  have he10 : counterExp 10 = 6 := by simp [counterExp]
  rw [he10] at hd9
  have h9 : Good7 (E 9 (by omega)) ∧
      ∀ s ∈ alive (edgeRel (E 9 (by omega))), s.val ≤ 3 := by
    rcases step_dichotomy (hE_props 10 (by omega)).1 (hE_props 9 (by omega)).1
        (href_step 9 (by omega))
        (by rw [(hE_props 10 (by omega)).2.2, (hE_props 9 (by omega)).2.2]) hd9 with
      ⟨s, hsA, hds, hal9_eq, hcore9⟩ | ⟨u, hu, v, hv, huv, hd, _, _⟩
    · have hsS5 : s ∈ S5 := by rwa [← hal10_eq]
      have hs_le4 : s.val ≤ 4 := (Finset.mem_filter.1 hsS5).2
      have hs4 : s.val = 4 := by
        rcases earLen_eq s with ⟨h0, _, _, _⟩
        by_contra hne; have := h0 (by omega); omega
      refine ⟨good7_erase hG10 hal9_eq hcore9, fun t ht => ?_⟩
      rw [hal9_eq, hal10_eq] at ht
      rcases Finset.mem_erase.1 ht with ⟨htne, htS⟩
      have htle : t.val ≤ 4 := (Finset.mem_filter.1 htS).2
      have : t.val ≠ 4 := fun h => htne (Fin.ext (h.trans hs4.symm))
      omega
    · exfalso
      have hge1 := good7_shared_ge_one hG10 (fun s hs => hal10_5 s (by omega)) hu hv huv
      rw [hG10.1] at hd; omega
  rcases h9 with ⟨hG9, hal9_le3⟩
  have hal9_4 : ∀ s : Fin 9, s.val ≤ 3 → s ∈ alive (edgeRel (E 9 (by omega))) := fun s hs => by
    apply ear_survives (hE_props 10 (by omega)).1 (hE_props 9 (by omega)).1
      (href_step 9 (by omega))
      (by rw [(hE_props 10 (by omega)).2.2, (hE_props 9 (by omega)).2.2]) hd9
      (hal10_5 s (by omega))
    rw [(earLen_eq s).1 hs]; omega
  -- Step 9 -> 8 (d = 6): impossible!
  have hd8 := hdrop_step 8 (by omega) (by omega)
  have he9 : counterExp 9 = 6 := by simp [counterExp]
  rw [he9] at hd8
  rcases step_dichotomy (hE_props 9 (by omega)).1 (hE_props 8 (by omega)).1
      (href_step 8 (by omega))
      (by rw [(hE_props 9 (by omega)).2.2, (hE_props 8 (by omega)).2.2]) hd8 with
    ⟨s, hsA, hds, _, _⟩ | ⟨u, hu, v, hv, huv, hd, _, _⟩
  · have := (earLen_eq s).1 (hal9_le3 s hsA)
    omega
  · have hge1 := good7_shared_ge_one hG9 hal9_4 hu hv huv
    rw [hG9.1] at hd; omega

namespace Arxiv230200343

/-- A linear subspace of `Kⁿ`, viewed as a candidate flat of a central arrangement. -/
abbrev Flat (K : Type) [Field K] (n : ℕ) := Submodule K (Fin n → K)

/-- A finite central arrangement of subspaces in `Kⁿ`. -/
abbrev Arrangement (K : Type) [Field K] (n : ℕ) := Finset (Flat K n)

/-- The common intersection `⋂_{H ∈ A} H` of a finite arrangement `A` (equal to `⊤` if `A = ∅`). -/
def intersection {K : Type} [Field K] {n : ℕ} (A : Arrangement K n) : Flat K n :=
  A.inf id

/-- The restriction `A^X = {X ∩ H | H ∈ A, X ⊈ H}` of an arrangement `A` to a flat `X`. -/
noncomputable def restrict {K : Type} [Field K] {n : ℕ}
    (A : Arrangement K n) (X : Flat K n) : Arrangement K n := by
  classical
  exact (A.filter fun H => ¬ X ≤ H).image (fun H => X ⊓ H)

/-- The union `⋃_{j < i} blocks j` of the blocks strictly preceding `i`. -/
noncomputable def earlier {K : Type} [Field K] {n m : ℕ}
    (blocks : Fin m → Arrangement K n) (i : Fin m) : Arrangement K n := by
  classical
  exact (Finset.univ.filter fun j => j < i).biUnion blocks

/-- An ordered partition `blocks : Fin m → Arrangement K n` of `A` is an *MAT-partition*
(Cuntz and Mücksch 2020; Mücksch, Röhrle, and Tran 2024, Definition 2.12) if its blocks are
nonempty, pairwise disjoint, and cover `A`, and every block `blocks i` satisfies:
1. `codim(⋂ blocks i) = |blocks i|` (independence),
2. `⋂ blocks i` is not contained in `⋃_{H ∈ earlier blocks i} H` (non-containment), and
3. `|earlier blocks i| - |(earlier blocks i)^H| = i` for every `H ∈ blocks i` (multiplicity). -/
def IsMATPartition {K : Type} [Field K] {n : ℕ} (A : Arrangement K n) {m : ℕ}
    (blocks : Fin m → Arrangement K n) : Prop :=
  (∀ i, (blocks i).Nonempty) ∧
  (∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) ∧
  (∀ H, H ∈ A ↔ ∃ i, H ∈ blocks i) ∧
  ∀ i,
    n - Module.finrank K (intersection (blocks i)) = (blocks i).card ∧
    (∃ x ∈ intersection (blocks i), ∀ H ∈ earlier blocks i, x ∉ H) ∧
    ∀ H ∈ blocks i, (earlier blocks i).card = (restrict (earlier blocks i) H).card + i.val

/-- Whitney's subset expansion of the characteristic polynomial of the essentialized restriction
of `A` to `X`, measuring dimensions modulo `intersection A`. -/
noncomputable def characteristic {K : Type} [Field K] {n : ℕ}
    (A : Arrangement K n) (X : Flat K n) : Polynomial ℤ := by
  classical
  exact ∑ S ∈ (restrict A X).powerset,
    let Y : Flat K n := X ⊓ intersection S
    Polynomial.monomial
      (Module.finrank K Y - Module.finrank K (intersection A))
      ((-1 : ℤ) ^ S.card)

/-- The `index`-th dual MAT exponent `|{j | rank - index ≤ |blocks j|}|` (in `0`-based
nondecreasing order; Mücksch, Röhrle, and Tran 2024, Remark 2.13(ii)). -/
noncomputable def matExponent {K : Type} [Field K] {n m : ℕ}
    (blocks : Fin m → Arrangement K n) (rank index : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => rank - index ≤ (blocks j).card).card

/-- The graphic arrangement `𝒜_G = {ker(x_a - x_b) | G.Adj a b}` in `Kⁿ` associated to a simple
graph `G` on `Fin n` (Mücksch, Röhrle, and Tran 2024, Definition 6.1). -/
def IsFlagAccurate {K : Type} [Field K] {n : ℕ} (A : Arrangement K n) : Prop :=
  let rank := n - Module.finrank K (intersection A)
  ∃ e : Fin rank → ℕ, Monotone e ∧
    ∃ flag : Fin rank → Flat K n, Monotone flag ∧
      ∀ i, (∃ B ⊆ A, intersection B = flag i) ∧
        Module.finrank K (flag i) - Module.finrank K (intersection A) = i.val + 1 ∧
        characteristic A (flag i) =
          ∏ j ∈ Finset.range (i.val + 1),
            (Polynomial.X - Polynomial.C (if h : j < rank then (e ⟨j, h⟩ : ℤ) else 0))

/-- Over every field `K` of cardinality at least `9` (i.e., admitting an injection `Fin 9 → K`),
the rank-`18` graphic arrangement `𝒜(G₁₉)` in `K¹⁹` admits a `9`-block MAT-partition yet has no
monotone complete flag of flats realizing the sorted MAT exponent prefixes. -/
theorem exists_mat_free_not_flag_accurate_of_card_ge_nine (K : Type) [Field K]
    (hK : ∃ ι : Fin 9 → K, Function.Injective ι) :
    ∃ (A : Arrangement K 19) (blocks : Fin 9 → Arrangement K 19),
      (∀ H ∈ A, Module.finrank K H + 1 = 19) ∧
      IsMATPartition A blocks ∧
      ¬ (let rank := 19 - Module.finrank K (intersection A)
        ∃ flag : Fin rank → Flat K 19, Monotone flag ∧
          ∀ i, (∃ B ⊆ A, intersection B = flag i) ∧
            Module.finrank K (flag i) - Module.finrank K (intersection A) = i.val + 1 ∧
            characteristic A (flag i) =
              ∏ j ∈ Finset.range (i.val + 1),
                (Polynomial.X - Polynomial.C (matExponent blocks rank j : ℤ))) := by
  have hnot : ∀ (A0 : Arrangement K 19) (b0 : Fin 9 → Arrangement K 19),
      Module.finrank K (pInter A0) = 1 →
      (∀ j < 18, pMatExp b0 18 j = counterExp j) →
      ¬ PFlagWith A0 counterExp →
      ¬ (let rank := 19 - Module.finrank K (intersection A0)
        ∃ flag : Fin rank → Flat K 19, Monotone flag ∧
          ∀ i, (∃ B ⊆ A0, intersection B = flag i) ∧
            Module.finrank K (flag i) - Module.finrank K (intersection A0) = i.val + 1 ∧
            characteristic A0 (flag i) =
              ∏ j ∈ Finset.range (i.val + 1),
                (Polynomial.X - Polynomial.C (matExponent b0 rank j : ℤ))) := by
    intro A0 b0 hfr hexp hnf ⟨flag, hmono, hflag⟩
    apply hnf
    have hrank : 19 - Module.finrank K (pInter A0) = 18 := by rw [hfr]
    refine ⟨flag, hmono, fun i => ?_⟩
    rcases hflag i with ⟨hB, hdim, hchar⟩
    refine ⟨hB, hdim, hchar.trans (Finset.prod_congr rfl fun j hj => ?_)⟩
    have hj18 : j < 18 := by
      have hi : i.val < 18 := lt_of_lt_of_eq i.2 hrank
      rw [Finset.mem_range] at hj; omega
    change _ = Polynomial.X - Polynomial.C (counterExp j : ℤ)
    have hm : matExponent b0 (19 - Module.finrank K (intersection A0)) j = counterExp j := by
      change pMatExp b0 (19 - Module.finrank K (pInter A0)) j = counterExp j
      rw [hrank]; exact hexp j hj18
    rw [hm]
  exact ⟨counterArr K, counterBlocks K, counterArr_hyp K, isMAT_counterArr K hK,
    hnot (counterArr K) (counterBlocks K) (finrank_pInter_counterArr K)
      (fun j hj => pMatExp_counterBlocks K hj) (not_pFlagWith_counterArr K)⟩

/-- Essential strengthening in `K¹⁸`: over every field `K` admitting an injection `Fin 9 → K`,
there exists an essential (`intersection A = ⊥`) rank-`18` hyperplane arrangement in `K¹⁸` with a
`9`-block MAT-partition that is not flag-accurate. -/
theorem arxiv_2302_00343 :
    ¬ (∀ (K : Type) [Field K], ∀ n (A : Arrangement K n),
      (∀ H ∈ A, Module.finrank K H + 1 = n) →
      ∀ m (blocks : Fin m → Arrangement K n), IsMATPartition A blocks →
        let rank := n - Module.finrank K (intersection A)
        ∃ flag : Fin rank → Flat K n, Monotone flag ∧
          ∀ i, (∃ B ⊆ A, intersection B = flag i) ∧
            Module.finrank K (flag i) - Module.finrank K (intersection A) = i.val + 1 ∧
            characteristic A (flag i) =
              ∏ j ∈ Finset.range (i.val + 1),
                (Polynomial.X - Polynomial.C (matExponent blocks rank j : ℤ))) := by
  intro hall
  have hQ : ∃ ι : Fin 9 → ℚ, Function.Injective ι :=
    ⟨fun i => (i.val : ℚ), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  rcases exists_mat_free_not_flag_accurate_of_card_ge_nine ℚ hQ with
    ⟨A, blocks, hhyp, hmat, hnot⟩
  exact hnot (hall ℚ 19 A hhyp 9 blocks hmat)

end Arxiv230200343

/-- Disproof of Problems 1.12 and 1.13 of Mücksch, Röhrle, and Tran (arXiv:2302.00343). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_00343.main) :=
  Arxiv230200343.arxiv_2302_00343
