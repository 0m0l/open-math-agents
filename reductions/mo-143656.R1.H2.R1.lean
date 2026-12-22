import OMAReductions.R_mo_143656_R1

-- Reduction mo-143656.R1.H2.R1 of step mo-143656.R1.H2
-- Credit: @snowmanonice

/-!
# Cut inequalities for Royle's six marked fibers

Source: https://mathoverflow.net/questions/143656
Target: the auxiliary boundary problem in UlteriorAI's reduction mo-143656.R1.
This file concerns that sufficient condition. It leaves three steps open.

For the classical two-clique obstruction and small edge cuts in critical
graphs, see Stiebitz and Toft, https://arxiv.org/abs/1603.09187, Theorems
2.1 and 2.6 and Lemma 2.7 (Dirac, Gallai, Toft). Here we count the
remaining cells after charging arbitrary endpoint sets on both sides,
keeping the incidence with the active marked fibers explicit.

Name the ports by the six colors via an arbitrary bijection p. On the active
ports P, reserve each port's name as a missing color. First do this for four
ports. Failure at four forces four saturated fibers with identical color
sets in every legal coloring. Then add a fifth and a sixth, assuming
*separately* a solution after each one-port deletion. The solutions need
not agree on any vertex.

The restriction in every step comes from a cut A | R ∖ A. Keep the colors on
the right, and try one permutation on the left. By the finite Hall theorem
(Gusakov, Mehta and Miller in Mathlib), failure forces an all-forbidden
rectangle with t columns T and 7-t rows. On any subcollection S of the
columns, vertices X on the left cover at most |X| |S| cells, vertices Y on
the right at most |Y| (7-t). Charge the remaining cells to actual crossing
pairs or active mark incidences avoiding those vertices. This gives one T
that works simultaneously for all S, X, Y. It involves no unknown coloring.

For example, a nonempty side touching no active port must send at least
six edges across the cut. If it touches at most three ports, at least three
edges are needed: use all columns when t ≤ 3 and just the untouched columns
otherwise. Both bounds apply even if the right side is empty. For a
nonempty right side we also rule out cuts with fewer than two edges.
-/

namespace OMA.R_mo_143656_R1_H2_R1

open Finset

private theorem capacity {V : Type} [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge]
    (port : V → Fin 6 → Prop) [∀ v b, Decidable (port v b)]
    (A B : Finset V) (a d : V → Fin 6) (U S : Finset (Fin 6))
    (bad : ∀ i ∈ U, ∀ b ∈ S,
      (∃ x ∈ A, a x = i ∧ port x b) ∨
      (∃ x ∈ A, ∃ y ∈ B, a x = i ∧ d y = b ∧ edge x y))
    (X Y : Finset V) :
    U.card * S.card ≤ X.card * S.card + U.card * Y.card +
      (((A \ X) ×ˢ S).filter (fun z => port z.1 z.2)).card +
      (((A \ X) ×ˢ (B \ Y)).filter (fun z => edge z.1 z.2)).card := by
  let D := ((A \ X) ×ˢ S).filter (fun z => port z.1 z.2)
  let E := ((A \ X) ×ˢ (B \ Y)).filter (fun z => edge z.1 z.2)
  let C₁ := X.image a ×ˢ S
  let C₂ := U ×ˢ Y.image d
  let C₃ := D.image (fun z => (a z.1, z.2))
  let C₄ := E.image (fun z => (a z.1, d z.2))
  have sub : U ×ˢ S ⊆ C₁ ∪ C₂ ∪ C₃ ∪ C₄ := by
    rintro ⟨i, b⟩ h
    obtain ⟨hi, hb⟩ := mem_product.mp h
    rw [mem_union, mem_union, mem_union]
    have hit (x : V) (hx : x ∈ X) (e : a x = i) : (i, b) ∈ C₁ :=
      mem_product.mpr ⟨mem_image.mpr ⟨x, hx, e⟩, hb⟩
    rcases bad i hi b hb with ⟨x, hx, ex, px⟩ | ⟨x, hx, y, hy, ex, ey, xy⟩
    · by_cases xx : x ∈ X
      · exact .inl (.inl (.inl (hit x xx ex)))
      · have mem : (x, b) ∈ D :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hx, xx⟩, hb⟩, px⟩
        exact .inl (.inr (mem_image.mpr ⟨(x, b), mem, Prod.ext ex rfl⟩))
    · by_cases xx : x ∈ X
      · exact .inl (.inl (.inl (hit x xx ex)))
      by_cases yy : y ∈ Y
      · have mem : (i, b) ∈ C₂ := mem_product.mpr ⟨hi, mem_image.mpr ⟨y, yy, ey⟩⟩
        exact .inl (.inl (.inr mem))
      have mem : (x, y) ∈ E := mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hx, xx⟩, mem_sdiff.mpr ⟨hy, yy⟩⟩, xy⟩
      exact .inr (mem_image.mpr ⟨(x, y), mem, Prod.ext ex ey⟩)
  have h₁ : C₁.card ≤ X.card * S.card := by
    rw [show C₁ = X.image a ×ˢ S from rfl, card_product]
    exact Nat.mul_le_mul_right _ card_image_le
  have h₂ : C₂.card ≤ U.card * Y.card := by
    rw [show C₂ = U ×ˢ Y.image d from rfl, card_product]
    exact Nat.mul_le_mul_left _ card_image_le
  have h₃ : C₃.card ≤ D.card := card_image_le
  have h₄ : C₄.card ≤ E.card := card_image_le
  rw [← card_product]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) h₃)) h₄))

/-- A minimal obstruction satisfies all the cut inequalities at once. -/
private theorem cut_law {V : Type} [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge] (sym : ∀ x y, edge x y → edge y x)
    (port : V → Fin 6 → Prop) [∀ v b, Decidable (port v b)]
    (R : Finset V) (a : V → Fin 6)
    (ca : (R : Set V).Pairwise (fun x y => edge x y → a x ≠ a y))
    (smaller : ∀ B ⊂ R, ∃ d : V → Fin 6,
      (B : Set V).Pairwise (fun x y => edge x y → d x ≠ d y) ∧
      ∀ y ∈ B, ∀ b, port y b → d y ≠ b)
    (fail : ¬ (∃ c : V → Fin 6, (R : Set V).Pairwise (fun x y => edge x y → c x ≠ c y) ∧
      ∀ x ∈ R, ∀ b, port x b → c x ≠ b)) :
    ∀ A ⊆ R, A.Nonempty → ∃ T : Finset (Fin 6), T.Nonempty ∧
      ∀ S ⊆ T, ∀ X Y : Finset V,
        (7 - T.card) * S.card ≤ X.card * S.card + (7 - T.card) * Y.card +
          (((A \ X) ×ˢ S).filter (fun z => port z.1 z.2)).card +
          (((A \ X) ×ˢ ((R \ A) \ Y)).filter (fun z => edge z.1 z.2)).card := by
  intro A ar ne
  let B := R \ A
  obtain ⟨d, cd, pd⟩ := smaller B (sdiff_ssubset ar ne)
  let block (i b : Fin 6) :=
    (∃ x ∈ A, a x = i ∧ port x b) ∨
    (∃ x ∈ A, ∃ y ∈ B, a x = i ∧ d y = b ∧ edge x y)
  classical
  let allow (b : Fin 6) := univ.filter (fun i => ¬block i b)
  have noHall : ¬ ∀ T : Finset (Fin 6), T.card ≤ (T.biUnion allow).card := by
    intro hall
    obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' allow).mp hall
    let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
    have clear (b : Fin 6) : ¬block (e b) b := (mem_filter.mp (ok b)).2
    have cross (x y : V) (hx : x ∈ A) (hy : y ∈ B) (xy : edge x y) :
        e.symm (a x) ≠ d y := by
      intro h
      exact clear (d y) (.inr ⟨x, hx, y, hy, e.symm_apply_eq.mp h, rfl, xy⟩)
    apply fail
    refine ⟨fun x => if x ∈ A then e.symm (a x) else d x, ?_, ?_⟩
    · intro x hx y hy hne hxy
      by_cases ax : x ∈ A <;> by_cases ay : y ∈ A
      · simp only [ax, ay, ite_true]
        exact fun h => ca hx hy hne hxy (e.symm.injective h)
      · simp only [ax, ay, ite_true, ite_false]
        exact cross x y ax (mem_sdiff.mpr ⟨hy, ay⟩) hxy
      · simp only [ax, ay, ite_true, ite_false]
        exact (cross y x ay (mem_sdiff.mpr ⟨hx, ax⟩) (sym x y hxy)).symm
      · simp only [ax, ay, ite_false]
        exact cd (mem_sdiff.mpr ⟨hx, ax⟩) (mem_sdiff.mpr ⟨hy, ay⟩) hne hxy
    · intro x hx b hxb
      by_cases ax : x ∈ A
      · simp only [ax, ite_true]
        exact fun h => clear b (.inl ⟨x, ax, e.symm_apply_eq.mp h, hxb⟩)
      · simp only [ax, ite_false]
        exact pd x (mem_sdiff.mpr ⟨hx, ax⟩) b hxb
  obtain ⟨T, hT⟩ := not_forall.mp noHall
  refine ⟨T, card_pos.mp (by omega), ?_⟩
  have enough : 7 - T.card ≤ (T.biUnion allow)ᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨U, us, hu⟩ := exists_subset_card_eq enough
  intro S st X Y
  rw [← hu]
  refine capacity edge port A B a d U S ?_ X Y
  intro i hi b hb
  by_contra np
  exact mem_compl.mp (us hi) (mem_biUnion.mpr
    ⟨b, st hb, mem_filter.mpr ⟨mem_univ _, np⟩⟩)

/-- Bound the mark incidences column by column. -/
private theorem count_ports {V : Type} [DecidableEq V]
    (port : V → Fin 6 → Prop) [∀ v b, Decidable (port v b)]
    (A : Finset V) (S : Finset (Fin 6)) (n : ℕ)
    (bound : ∀ b ∈ S, (A.filter (fun x => port x b)).card ≤ n) :
    ((A ×ˢ S).filter (fun z => port z.1 z.2)).card ≤ S.card * n := by
  let col (b : Fin 6) := A.filter (fun x => port x b) ×ˢ ({b} : Finset _)
  have sub : (A ×ˢ S).filter (fun z => port z.1 z.2) ⊆ S.biUnion col := by
    rintro ⟨x, b⟩ h
    obtain ⟨m, p⟩ := mem_filter.mp h
    obtain ⟨hx, hb⟩ := mem_product.mp m
    exact mem_biUnion.mpr ⟨b, hb, mem_product.mpr
      ⟨mem_filter.mpr ⟨hx, p⟩, mem_singleton_self b⟩⟩
  have hsum : (∑ b ∈ S, (col b).card) ≤ ∑ _b ∈ S, n :=
    Finset.sum_le_sum fun b hb => by simpa [col] using bound b hb
  exact (card_le_card sub).trans (card_biUnion_le.trans (by simpa using hsum))

/-- In a cut with at most one edge, a side touching at most four ports
would force the other side to touch at most three. -/
private theorem pressure {V : Type} [DecidableEq V]
    (port : V → Fin 6 → Prop) [∀ v b, Decidable (port v b)]
    (A : Finset V) (q : ℕ)
    (thin : ∀ b, (A.filter (fun x => port x b)).card ≤ 3)
    (law : ∃ T : Finset (Fin 6), T.Nonempty ∧ ∀ S ⊆ T,
      (7 - T.card) * S.card ≤ ((A ×ˢ S).filter (fun z => port z.1 z.2)).card + q) :
    let U := univ.filter (fun b => (A.filter (fun x => port x b)).Nonempty)
    (U.card = 0 → 6 ≤ q) ∧ (U.card ≤ 3 → 3 ≤ q) ∧
    (q ≤ 1 → U.card ≤ 4 → ∀ C : Finset (Fin 6), 4 ≤ C.card →
      (∀ b ∈ C, (A.filter (fun x => port x b)).card ≤ 2) → False) := by
  intro U
  obtain ⟨T, ne, h⟩ := law
  have lo := card_pos.mpr ne
  have hi : T.card ≤ 6 := by simpa using card_le_univ T
  have full := (h T (Subset.refl _)).trans
    (Nat.add_le_add_right (count_ports port A T 3 (fun b _ => thin b)) q)
  have miss : (7 - T.card) * (T \ U).card ≤ q := by
    have none : ((A ×ˢ (T \ U)).filter (fun z => port z.1 z.2)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨m, p⟩ := mem_filter.mp hz
      obtain ⟨x, b⟩ := mem_product.mp m
      exact (mem_sdiff.mp b).2 (mem_filter.mpr ⟨mem_univ _, z.1, mem_filter.mpr ⟨x, p⟩⟩)
    simpa only [none, card_empty, zero_add] using h (T \ U) sdiff_subset
  have gap : T.card ≤ (T \ U).card + U.card := by
    have a := card_sdiff_add_card_inter T U
    have b := card_le_card (inter_subset_right (s₁ := T) (s₂ := U))
    omega
  have casesT : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨
      T.card = 4 ∨ T.card = 5 ∨ T.card = 6 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    rcases casesT with e | e | e | e | e | e <;> rw [e] at miss <;> omega
  · intro few
    rcases casesT with e | e | e | e | e | e <;> rw [e] at full miss <;> omega
  · intro one few C large cap
    have four : T.card = 4 := by
      rcases casesT with e | e | e | e | e | e <;> rw [e] at full miss <;> omega
    have overlap := card_union_add_card_inter T C
    have u : (T ∪ C).card ≤ 6 := by simpa using card_le_univ (T ∪ C)
    have both := (h (T ∩ C) inter_subset_left).trans
      (Nat.add_le_add_right (count_ports port A (T ∩ C) 2
        (fun b hb => cap b (mem_inter.mp hb).2)) q)
    rw [four] at both
    omega

/-- The cut law excludes bridges. Only the facts that each vertex lies on
at most three ports, that ports have size at most three, and that each
port spans a clique are needed here. -/
private theorem cut_bounds {V : Type} [DecidableEq V]
    (edge : V → V → Prop) [DecidableRel edge] (sym : ∀ x y, edge x y → edge y x)
    (port : V → Fin 6 → Prop) [∀ v b, Decidable (port v b)]
    (R : Finset V) (thin : ∀ b, (R.filter (fun x => port x b)).card ≤ 3)
    (few : ∀ x, (univ.filter (port x)).card ≤ 3)
    (clique : ∀ b x y, port x b → port y b → edge x y)
    (law : ∀ A ⊆ R, A.Nonempty → ∃ T : Finset (Fin 6), T.Nonempty ∧
        ∀ S ⊆ T, ∀ X Y : Finset V,
          (7 - T.card) * S.card ≤ X.card * S.card + (7 - T.card) * Y.card +
            (((A \ X) ×ˢ S).filter (fun z => port z.1 z.2)).card +
            (((A \ X) ×ˢ ((R \ A) \ Y)).filter (fun z => edge z.1 z.2)).card) :
    ∀ A ⊆ R, A.Nonempty →
      let U := univ.filter (fun b => (A.filter (fun x => port x b)).Nonempty)
      let q := ((A ×ˢ (R \ A)).filter (fun z => edge z.1 z.2)).card
      (U.card = 0 → 6 ≤ q) ∧ (U.card ≤ 3 → 3 ≤ q) ∧ ((R \ A).Nonempty → 2 ≤ q) := by
  let hit (D : Finset V) := univ.filter (fun b => (D.filter (fun x => port x b)).Nonempty)
  let cut (D F : Finset V) := (D ×ˢ F).filter (fun z => edge z.1 z.2)
  have side (D : Finset V) (dr : D ⊆ R) (ne : D.Nonempty) :=
    pressure port D (cut D (R \ D)).card
      (fun b => (card_le_card (filter_subset_filter _ dr)).trans (thin b))
      (by
        obtain ⟨T, nt, h⟩ := law D dr ne
        exact ⟨T, nt, fun S st => by simpa [cut] using h S st ∅ ∅⟩)
  intro A ar ne U q
  obtain ⟨six, three, low⟩ := side A ar ne
  refine ⟨six, three, ?_⟩
  intro nb
  by_contra! one
  let B := R \ A
  have br : B ⊆ R := sdiff_subset
  have back : R \ B = A := by
    ext x
    simp only [B, mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1, no⟩, fun h => ⟨ar h, fun e => e.2 h⟩⟩
  have rev : (cut B (R \ B)).card ≤ q := by
    rw [back]
    have sub : cut B A ⊆ (cut A B).image Prod.swap := by
      rintro ⟨x, y⟩ h
      obtain ⟨m, hxy⟩ := mem_filter.mp h
      obtain ⟨hx, hy⟩ := mem_product.mp m
      exact mem_image.mpr ⟨(y, x), mem_filter.mpr
        ⟨mem_product.mpr ⟨hy, hx⟩, sym _ _ hxy⟩, rfl⟩
    exact (card_le_card sub).trans card_image_le
  obtain ⟨_, three', low'⟩ := side B br nb
  have ua : 4 ≤ (hit A).card := by
    by_contra! h
    have : 3 ≤ q := three (by exact Nat.le_of_lt_succ h)
    omega
  have ub : 4 ≤ (hit B).card := by
    by_contra! h
    have := three' (by exact Nat.le_of_lt_succ h)
    omega
  have cap (D F : Finset V) (dr : D ⊆ R) (fr : F ⊆ R)
      (dis : ∀ z ∈ F, z ∉ D) (b) (hb : b ∈ hit F) :
      (D.filter (fun x => port x b)).card ≤ 2 := by
    obtain ⟨z, hz'⟩ := (mem_filter.mp hb).2
    obtain ⟨hz, pz⟩ := mem_filter.mp hz'
    have strict : D.filter (fun x => port x b) ⊂ R.filter (fun x => port x b) := by
      apply (ssubset_iff_of_subset (filter_subset_filter _ dr)).mpr
      exact ⟨z, mem_filter.mpr ⟨fr hz, pz⟩, fun e => dis z hz (mem_filter.mp e).1⟩
    have := (card_lt_card strict).trans_le (thin b)
    omega
  have ha : 5 ≤ (hit A).card := by
    by_contra! h
    exact low (by change q ≤ 1; omega) (Nat.le_of_lt_succ h) (hit B) ub
      (cap A B ar br (fun _ hz => (mem_sdiff.mp hz).2))
  have hb : 5 ≤ (hit B).card := by
    by_contra! h
    exact low' (by omega) (Nat.le_of_lt_succ h) (hit A) ua
      (cap B A br ar (fun _ hz hB => (mem_sdiff.mp hB).2 hz))
  obtain ⟨u, same⟩ : ∃ u, ∀ z ∈ cut A B, z.1 = u := by
    by_cases has : (cut A B).Nonempty
    · obtain ⟨z, hz⟩ := has
      have h : (cut A B).card ≤ 1 := by change q ≤ 1; omega
      exact ⟨z.1, fun w hw => congrArg Prod.fst (card_le_one.mp h w hw z hz)⟩
    exact ⟨ne.choose, fun w hw => (has ⟨w, hw⟩).elim⟩
  have sub : hit A ∩ hit B ⊆ univ.filter (port u) := by
    intro b m
    obtain ⟨ma, mb⟩ := mem_inter.mp m
    obtain ⟨x, hx'⟩ := (mem_filter.mp ma).2
    obtain ⟨hx, px⟩ := mem_filter.mp hx'
    obtain ⟨y, hy'⟩ := (mem_filter.mp mb).2
    obtain ⟨hy, py⟩ := mem_filter.mp hy'
    have eq : x = u := same (x, y) (mem_filter.mpr
      ⟨mem_product.mpr ⟨hx, hy⟩, clique b x y px py⟩)
    exact mem_filter.mpr ⟨mem_univ _, eq ▸ px⟩
  have overlap := (card_le_card sub).trans (few u)
  have all := card_union_add_card_inter (hit A) (hit B)
  have h : (hit A ∪ hit B).card ≤ 6 := by simpa using card_le_univ (hit A ∪ hit B)
  omega

/-- With four active ports a failed global permutation forces all four
color sets to be the very same triple, for every input coloring. -/
private theorem rigid {V : Type} [DecidableEq V]
    (edge : V → V → Prop) (R : Finset V) (P : Finset (Fin 6)) (four : P.card = 4)
    (port : V → Fin 6 → Prop) [∀ v b, Decidable (port v b)]
    (active : ∀ v b, port v b → b ∈ P)
    (thin : ∀ b, (R.filter (fun x => port x b)).card ≤ 3)
    (fail : ¬(∃ c : V → Fin 6, (R : Set V).Pairwise (fun x y => edge x y → c x ≠ c y) ∧
      ∀ x ∈ R, ∀ b, port x b → c x ≠ b))
    (a : V → Fin 6) (ca : (R : Set V).Pairwise (fun x y => edge x y → a x ≠ a y)) :
    ∃ C : Finset (Fin 6), C.card = 3 ∧
      ∀ b ∈ P, (R.filter (fun x => port x b)).image a = C := by
  let used (b : Fin 6) := (R.filter (fun x => port x b)).image a
  let allow (b : Fin 6) := (used b)ᶜ
  have noHall : ¬ ∀ T : Finset (Fin 6), T.card ≤ (T.biUnion allow).card := by
    intro hall
    obtain ⟨f, inj, ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' allow).mp hall
    let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
    apply fail
    refine ⟨fun x => e.symm (a x), fun _ hx _ hy hxy h =>
      fun eq => ca hx hy hxy h (e.symm.injective eq), ?_⟩
    intro x hx b hb he
    exact mem_compl.mp (ok b) (mem_image.mpr
      ⟨x, mem_filter.mpr ⟨hx, hb⟩, e.symm_apply_eq.mp he⟩)
  obtain ⟨T, bad⟩ := not_forall.mp noHall
  let C := (T.biUnion allow)ᶜ
  have large : 7 ≤ T.card + C.card := by
    dsimp only [C]
    rw [card_compl, Fintype.card_fin]
    omega
  have bound : T.card ≤ 6 := by simpa using card_le_univ T
  have sub (b) (hb : b ∈ T) : C ⊆ used b := by
    intro i hi
    by_contra h
    exact mem_compl.mp hi (mem_biUnion.mpr ⟨b, hb, mem_compl.mpr h⟩)
  have tp : T ⊆ P := by
    intro b hb
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < C.card by omega)
    obtain ⟨x, hx, _⟩ := mem_image.mp (sub b hb hi)
    exact active x b (mem_filter.mp hx).2
  have small (b) : (used b).card ≤ 3 := card_image_le.trans (thin b)
  have atMost := card_le_card tp
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < T.card by omega)
  have upper := (card_le_card (sub b hb)).trans (small b)
  have eq : T = P := eq_of_subset_of_card_le tp (by omega)
  refine ⟨C, by omega, ?_⟩
  intro j hj
  exact (eq_of_subset_of_card_le (sub j (eq.symm ▸ hj)) ((small j).trans (by omega))).symm

/-- Break equality of the color sets of four saturated ports. -/
def H1 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ (R : Finset (Fin (4 * k))) (mark : Fin 3 → Fin 2 → Fin k),
      (∀ i, Function.Injective (mark i)) →
      (∀ i j, (R.filter (fun w => L i w = mark i j)).card ≤ 3) →
      (∃ a : Fin (4 * k) → Fin 6,
        (R : Set _).Pairwise (fun x y => (∃ i, L i x = L i y) → a x ≠ a y)) →
      ∀ (p : Fin 6 ≃ Fin 3 × Fin 2) (P : Finset (Fin 6)), P.card = 4 →
        let edge := fun x y => ∃ i, L i x = L i y
        let port := fun w (b : Fin 6) => b ∈ P ∧ L (p b).1 w = mark (p b).1 (p b).2
        (∀ b ∈ P, (R.filter (fun w => port w b)).card = 3) →
        (∀ A ⊆ R, A.Nonempty →
          let U := univ.filter (fun b => (A.filter (fun x => port x b)).Nonempty)
          let q := ((A ×ˢ (R \ A)).filter (fun z => edge z.1 z.2)).card
          (U.card = 0 → 6 ≤ q) ∧ (U.card ≤ 3 → 3 ≤ q) ∧ ((R \ A).Nonempty → 2 ≤ q)) →
        (∀ A ⊆ R, A.Nonempty → ∃ T : Finset (Fin 6), T.Nonempty ∧
          ∀ S ⊆ T, ∀ X Y : Finset (Fin (4 * k)),
            (7 - T.card) * S.card ≤ X.card * S.card + (7 - T.card) * Y.card +
              (((A \ X) ×ˢ S).filter (fun z => port z.1 z.2)).card +
              (((A \ X) ×ˢ ((R \ A) \ Y)).filter (fun z => edge z.1 z.2)).card) →
        ∃ c : Fin (4 * k) → Fin 6,
          (R : Set _).Pairwise (fun x y => edge x y → c x ≠ c y) ∧
          ∃ b ∈ P, ∃ j ∈ P,
            (R.filter (fun w => port w b)).image c ≠ (R.filter (fun w => port w j)).image c

/-- Five active ports, given each four-port deletion. -/
def H2 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ (R : Finset (Fin (4 * k))) (mark : Fin 3 → Fin 2 → Fin k),
      (∀ i, Function.Injective (mark i)) →
      (∀ i j, (R.filter (fun w => L i w = mark i j)).card ≤ 3) →
      (∃ a : Fin (4 * k) → Fin 6,
        (R : Set _).Pairwise (fun x y => (∃ i, L i x = L i y) → a x ≠ a y)) →
      ∀ (p : Fin 6 ≃ Fin 3 × Fin 2) (P : Finset (Fin 6)), P.card = 5 →
        let edge := fun x y => ∃ i, L i x = L i y
        let port := fun w (b : Fin 6) => b ∈ P ∧ L (p b).1 w = mark (p b).1 (p b).2
        let good := fun Q : Finset (Fin 6) =>
          ∃ c : Fin (4 * k) → Fin 6,
            (R : Set _).Pairwise (fun x y => edge x y → c x ≠ c y) ∧
            ∀ w ∈ R, ∀ b, b ∈ Q ∧ L (p b).1 w = mark (p b).1 (p b).2 → c w ≠ b
        (∀ b ∈ P, good (P.erase b)) →
        (∀ A ⊆ R, A.Nonempty →
          let U := univ.filter (fun b => (A.filter (fun x => port x b)).Nonempty)
          let q := ((A ×ˢ (R \ A)).filter (fun z => edge z.1 z.2)).card
          (U.card = 0 → 6 ≤ q) ∧ (U.card ≤ 3 → 3 ≤ q) ∧ ((R \ A).Nonempty → 2 ≤ q)) →
        (∀ A ⊆ R, A.Nonempty → ∃ T : Finset (Fin 6), T.Nonempty ∧
          ∀ S ⊆ T, ∀ X Y : Finset (Fin (4 * k)),
            (7 - T.card) * S.card ≤ X.card * S.card + (7 - T.card) * Y.card +
              (((A \ X) ×ˢ S).filter (fun z => port z.1 z.2)).card +
              (((A \ X) ×ˢ ((R \ A) \ Y)).filter (fun z => edge z.1 z.2)).card) →
        good P

/-- Six active ports, given each five-port deletion. -/
def H3 : Prop :=
  ∀ (k : ℕ) (L : Fin 3 → Fin (4 * k) → Fin k),
    (∀ i a, Nat.card {v // L i v = a} = 4) → Function.Injective (fun v i => L i v) →
    ∀ (R : Finset (Fin (4 * k))) (mark : Fin 3 → Fin 2 → Fin k),
      (∀ i, Function.Injective (mark i)) →
      (∀ i j, (R.filter (fun w => L i w = mark i j)).card ≤ 3) →
      (∃ a : Fin (4 * k) → Fin 6,
        (R : Set _).Pairwise (fun x y => (∃ i, L i x = L i y) → a x ≠ a y)) →
      ∀ (p : Fin 6 ≃ Fin 3 × Fin 2) (P : Finset (Fin 6)), P.card = 6 →
        let edge := fun x y => ∃ i, L i x = L i y
        let port := fun w (b : Fin 6) => b ∈ P ∧ L (p b).1 w = mark (p b).1 (p b).2
        let good := fun Q : Finset (Fin 6) =>
          ∃ c : Fin (4 * k) → Fin 6,
            (R : Set _).Pairwise (fun x y => edge x y → c x ≠ c y) ∧
            ∀ w ∈ R, ∀ b, b ∈ Q ∧ L (p b).1 w = mark (p b).1 (p b).2 → c w ≠ b
        (∀ b ∈ P, good (P.erase b)) →
        (∀ A ⊆ R, A.Nonempty →
          let U := univ.filter (fun b => (A.filter (fun x => port x b)).Nonempty)
          let q := ((A ×ˢ (R \ A)).filter (fun z => edge z.1 z.2)).card
          (U.card = 0 → 6 ≤ q) ∧ (U.card ≤ 3 → 3 ≤ q) ∧ ((R \ A).Nonempty → 2 ≤ q)) →
        (∀ A ⊆ R, A.Nonempty → ∃ T : Finset (Fin 6), T.Nonempty ∧
          ∀ S ⊆ T, ∀ X Y : Finset (Fin (4 * k)),
            (7 - T.card) * S.card ≤ X.card * S.card + (7 - T.card) * Y.card +
              (((A \ X) ×ˢ S).filter (fun z => port z.1 z.2)).card +
              (((A \ X) ×ˢ ((R \ A) \ Y)).filter (fun z => edge z.1 z.2)).card) →
        good P

/-- Reserve each port's own name. Smaller right sides are solved by induction
on vertices. At fixed size, use the four-, five- and six-port steps in order. -/
theorem main : H1 → H2 → H3 → OMA.R_mo_143656_R1.H2 := by
  intro four five six k L size inj R mark distinct thin colorable
  let p : Fin 6 ≃ Fin 3 × Fin 2 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod])
  let edge := fun x y => ∃ i, L i x = L i y
  have sym (x y) (h : edge x y) : edge y x := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi.symm⟩
  let port := fun (P : Finset (Fin 6)) w (b : Fin 6) =>
    b ∈ P ∧ L (p b).1 w = mark (p b).1 (p b).2
  let good := fun (D : Finset (Fin (4 * k))) (P : Finset (Fin 6)) =>
    ∃ c : Fin (4 * k) → Fin 6,
      (D : Set _).Pairwise (fun x y => edge x y → c x ≠ c y) ∧
      ∀ w ∈ D, ∀ b, port P w b → c w ≠ b
  have solve (D : Finset (Fin (4 * k))) (dr : D ⊆ R) :
      ∀ P : Finset (Fin 6), 4 ≤ P.card → good D P := by
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      have small (i j) : (D.filter (fun w => L i w = mark i j)).card ≤ 3 :=
        (card_le_card (filter_subset_filter _ dr)).trans (thin i j)
      have has : ∃ a : Fin (4 * k) → Fin 6,
          (D : Set _).Pairwise (fun x y => edge x y → a x ≠ a y) := by
        obtain ⟨a, ha⟩ := colorable
        exact ⟨a, fun _ hx _ hy => ha (dr hx) (dr hy)⟩
      have force (P : Finset (Fin 6)) (hp : 4 ≤ P.card)
          (bad : ¬good D P) :=
        cut_law edge sym (port P) D has.choose has.choose_spec
          (fun B hB => ih B hB (Subset.trans hB.1 dr) P hp) bad
      have thinP (P : Finset (Fin 6)) (b : Fin 6) :
          (D.filter (fun w => port P w b)).card ≤ 3 := by
        apply le_trans _ (small (p b).1 (p b).2)
        exact card_le_card (fun w hw => mem_filter.mpr
          ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.2⟩)
      have bounded (P : Finset (Fin 6)) (hp : 4 ≤ P.card)
          (bad : ¬good D P) :=
        cut_bounds edge sym (port P) D
          (thinP P)
          (fun x => by
            let U := univ.filter (port P x)
            have first : Set.InjOn (fun b => (p b).1) (U : Set _) := by
              intro b hb c hc h
              have hb' : port P x b := (mem_filter.mp hb).2
              have hc' : port P x c := (mem_filter.mp hc).2
              have e := hb'.2
              change (p b).1 = (p c).1 at h
              rw [h] at e
              exact p.injective (Prod.ext h (distinct (p c).1 (e.symm.trans hc'.2)))
            have lim := card_le_univ (U.image (fun b => (p b).1))
            rw [card_image_of_injOn first, Fintype.card_fin] at lim
            exact lim)
          (fun b _ _ h g => ⟨(p b).1, h.2.trans g.2.symm⟩) (force P hp bad)
      have doFour (P : Finset (Fin 6)) (hp : P.card = 4) : good D P := by
        by_contra bad
        have lock := rigid edge D P hp (port P) (fun _ _ h => h.1) (thinP P) bad
        have full (b) (hb : b ∈ P) : (D.filter (fun w => port P w b)).card = 3 := by
          obtain ⟨C, hC, common⟩ := lock has.choose has.choose_spec
          have le := card_image_le (s := D.filter (fun w => port P w b)) (f := has.choose)
          rw [common b hb, hC] at le
          exact Nat.le_antisymm (thinP P b) le
        obtain ⟨c, hc, b, hb, j, hj, diff⟩ := four k L size inj D mark distinct small has
          p P hp full (bounded P hp.ge bad) (force P hp.ge bad)
        obtain ⟨C, _, common⟩ := lock c hc
        exact diff ((common b hb).trans (common j hj).symm)
      have doFive (P : Finset (Fin 6)) (hp : P.card = 5) : good D P := by
        by_contra bad
        apply bad
        refine five k L size inj D mark distinct small has p P hp ?_
          (bounded P (by omega) bad) (force P (by omega) bad)
        intro b hb
        exact doFour _ (by rw [card_erase_of_mem hb, hp])
      intro P lo
      have hi : P.card ≤ 6 := by simpa using card_le_univ P
      rcases show P.card = 4 ∨ P.card = 5 ∨ P.card = 6 by omega with h | h | h
      · exact doFour P h
      · exact doFive P h
      by_contra bad
      apply bad
      refine six k L size inj D mark distinct small has p P h ?_
        (bounded P lo bad) (force P lo bad)
      intro b hb
      exact doFive _ (by rw [card_erase_of_mem hb, h])
  obtain ⟨c, hc, reserve⟩ := solve R (Subset.refl _) univ (by simp)
  refine ⟨c, hc, ?_⟩
  intro T B _ total
  have meet : (T ∩ B.image p).Nonempty := by
    have h := card_union_add_card_inter T (B.image p)
    rw [card_image_of_injective _ p.injective] at h
    have bound : (T ∪ B.image p).card ≤ 6 := by
      simpa [Fintype.card_prod] using card_le_univ (T ∪ B.image p)
    exact card_pos.mp (by omega)
  obtain ⟨t, ht⟩ := meet
  obtain ⟨htT, im⟩ := mem_inter.mp ht
  obtain ⟨b, hb, rfl⟩ := mem_image.mp im
  exact ⟨p b, htT, b, hb, fun w hw h => reserve w hw b ⟨mem_univ _, h⟩⟩

end OMA.R_mo_143656_R1_H2_R1
