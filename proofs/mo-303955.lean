import OMAStatements.S_mo_303955
/- References:
Jan Geuenich, Tilting modules for the Auslander algebra of K[x]/(x^n), Theorem 8.10 and Remark 8.12, 2018. https://arxiv.org/abs/1803.10707
F. A. Garside, The braid group and other groups, 1969. https://doi.org/10.1093/qmath/20.1.235
Patrick Dehornoy, François Digne, Eddy Godelle, Daan Krammer and Jean Michel, Foundations of Garside Theory, 2015. https://arxiv.org/abs/1309.0796
John Shareshian and Michelle L. Wachs, Gamma-positivity of variations of Eulerian polynomials, Corollary 4.7, 2020. https://arxiv.org/abs/1702.06666
Ihor Sokoliuk, statement and outline using greedy normal forms, 2026. https://github.com/lefttosolve2/open-math-agents/pull/152483
-/

namespace OMA.Mo303955
open S_mo_303955

/-! ## Artin relations and cancellation -/

private theorem append_left_same {n} (u : Word n) {x y : Word n}
    (h : sameBraid n x y) : sameBraid n (u ++ x) (u ++ y) := by
  induction h with
  | rel x y h =>
    cases h with
    | far a b h v w =>
      simpa only [List.append_assoc] using
        (Relation.EqvGen.rel _ _ (BraidMove.far a b h (u ++ v) w))
    | adjacent a b h v w =>
      simpa only [List.append_assoc] using
        (Relation.EqvGen.rel _ _ (BraidMove.adjacent a b h (u ++ v) w))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z hxy hyz ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

private theorem word_length_eq {n} {x y : Word n} (h : sameBraid n x y) :
    x.length = y.length := by
  induction h with
  | rel x y h => cases h <;> simp
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

private theorem append_right_same {n} (v : Word n) {x y : Word n}
    (h : sameBraid n x y) : sameBraid n (x ++ v) (y ++ v) := by
  induction h with
  | rel x y h =>
    cases h with
    | far a b h w u =>
      simpa only [List.append_assoc] using
        (Relation.EqvGen.rel _ _ (BraidMove.far a b h w (u ++ v)))
    | adjacent a b h w u =>
      simpa only [List.append_assoc] using
        (Relation.EqvGen.rel _ _ (BraidMove.adjacent a b h w (u ++ v)))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z hxy hyz ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz

private theorem braid_refl {n} (x : Word n) : sameBraid n x x := Relation.EqvGen.refl _

private theorem braid_symm {n} {x y : Word n} : sameBraid n x y → sameBraid n y x :=
  Relation.EqvGen.symm _ _

private theorem braid_trans {n} {x y z : Word n} :
    sameBraid n x y → sameBraid n y z → sameBraid n x z := Relation.EqvGen.trans _ _ _

private def adjacent {n} (a b : Generator n) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

private instance {n} (a b : Generator n) : Decidable (adjacent a b) := by
  unfold adjacent
  infer_instance

private theorem adjacent_symm {n} {a b : Generator n} : adjacent a b ↔ adjacent b a :=
  or_comm

private theorem far_word {n} {a b : Generator n} (hne : a ≠ b) (h : ¬ adjacent a b)
    (u v : Word n) : sameBraid n (u ++ [a,b] ++ v) (u ++ [b,a] ++ v) := by
  have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
  unfold adjacent at h
  by_cases hab : a.val + 1 < b.val
  · exact Relation.EqvGen.rel _ _ (BraidMove.far a b hab u v)
  · exact braid_symm (Relation.EqvGen.rel _ _ (BraidMove.far b a (by omega) u v))

private theorem adjacent_word {n} {a b : Generator n} (h : adjacent a b)
    (u v : Word n) : sameBraid n (u ++ [a,b,a] ++ v) (u ++ [b,a,b] ++ v) := by
  rcases h with h | h
  · exact Relation.EqvGen.rel _ _ (BraidMove.adjacent a b h u v)
  · exact braid_symm (Relation.EqvGen.rel _ _ (BraidMove.adjacent b a h u v))

private def complement {n} (a b : Generator n) : Word n :=
  if a = b then [] else if adjacent a b then [b,a] else [b]

private def Join {n} (a b : Generator n) (x y : Word n) : Prop :=
  ∃ z : Word n, sameBraid n x (complement a b ++ z) ∧ sameBraid n y (complement b a ++ z)

private theorem join_symm {n} {a b : Generator n} {x y : Word n} (h : Join a b x y) :
    Join b a y x := by
  obtain ⟨z, hx, hy⟩ := h
  exact ⟨z, hy, hx⟩

private theorem join_eq {n} (a : Generator n) {x y : Word n} (h : Join a a x y) :
    sameBraid n x y := by
  obtain ⟨z, hx, hy⟩ := h
  exact braid_trans hx (braid_symm hy)

private theorem join_of_eq {n} (a : Generator n) {x y : Word n} (h : sameBraid n x y) :
    Join a a x y := by
  refine ⟨y, ?_, ?_⟩ <;> simp only [complement, if_pos rfl, List.nil_append]
  · exact h
  · exact braid_refl _

private theorem join_change {n} {a b : Generator n} {x y x' y' : Word n}
    (h : Join a b x y) (hx : sameBraid n x' x) (hy : sameBraid n y' y) : Join a b x' y' := by
  obtain ⟨z, hz₁, hz₂⟩ := h
  exact ⟨z, braid_trans hx hz₁, braid_trans hy hz₂⟩

private def JoinBelow (n L : ℕ) : Prop :=
  ∀ {a b : Generator n} {x y : Word n}, (a :: x).length < L →
    sameBraid n (a :: x) (b :: y) → Join a b x y

private theorem no_triangle {n} {a b c : Generator n} (h₁ : adjacent a b)
    (h₂ : adjacent a c) (h₃ : adjacent b c) : False := by
  unfold adjacent at *
  omega

private theorem join_compose {n L} (shorter : JoinBelow n L)
    {a b c : Generator n} {x y z : Word n} (hlen : y.length < L)
    (hxy : Join a b x y) (hyz : Join b c y z) : Join a c x z := by
  by_cases eab : a = b
  · subst b
    exact join_change hyz (join_eq _ hxy) (braid_refl _)
  by_cases ebc : b = c
  · subst c
    exact join_change hxy (braid_refl _) (braid_symm (join_eq _ hyz))
  by_cases eac : a = c
  · subst c
    obtain ⟨u, hxu, hyu⟩ := hxy
    obtain ⟨v, hyv, hzv⟩ := hyz
    have h := braid_trans (braid_symm hyu) hyv
    by_cases hab : adjacent a b
    · simp only [complement, eab, Ne.symm eab, if_false, hab, adjacent_symm.mp hab,
        if_true, List.cons_append, List.nil_append] at h hxu hzv hyu
      have hlen₁ := word_length_eq hyu
      have g := shorter (a := a) (b := a) (x := b :: u) (y := b :: v) (by
        simp only [List.length_cons] at *; omega) h
      have hlen₂ := word_length_eq (join_eq _ g)
      have f := shorter (a := b) (b := b) (x := u) (y := v) (by
        simp only [List.length_cons] at *; omega) (join_eq _ g)
      exact join_of_eq a (braid_trans hxu
        (braid_trans (append_left_same [b,a] (join_eq _ f)) (braid_symm hzv)))
    · have hba : ¬ adjacent b a := fun h => hab (adjacent_symm.mpr h)
      simp only [complement, eab, Ne.symm eab, if_false, hab, hba,
        List.cons_append, List.nil_append] at h hxu hzv hyu
      have hlen₁ := word_length_eq hyu
      have g := shorter (a := a) (b := a) (x := u) (y := v) (by
        simp only [List.length_cons] at *; omega) h
      exact join_of_eq a (braid_trans hxu
        (braid_trans (append_left_same [b] (join_eq _ g)) (braid_symm hzv)))
  have eba := Ne.symm eab
  have eca := Ne.symm eac
  have ecb := Ne.symm ebc
  obtain ⟨u, hxu, hyu⟩ := hxy
  obtain ⟨v, hyv, hzv⟩ := hyz
  by_cases hab : adjacent a b <;> by_cases hac : adjacent a c <;> by_cases hbc : adjacent b c
  · exact (no_triangle hab hac hbc).elim
  · have hba : adjacent b a := adjacent_symm.mp hab
    have hca : adjacent c a := adjacent_symm.mp hac
    have hcb : ¬ adjacent c b := fun h => hbc (adjacent_symm.mpr h)
    simp only [complement, eab, eac, ebc, eba, eca, ecb, hab, hac, hbc, hba, hca, hcb, if_true, if_false, List.cons_append, List.nil_append] at hxu hyu hyv hzv
    have hc := braid_trans (braid_symm hyu) hyv
    have hyuLen := word_length_eq hyu
    have len1 : (a :: b :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen1 := word_length_eq hc
    have hjoin1 := shorter len1 hc
    simp only [Join, complement, eac, eca, hac, hca, if_true, if_false, List.cons_append, List.nil_append] at hjoin1
    obtain ⟨j1, left1, right1⟩ := hjoin1
    have len2 : (b :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen2 := word_length_eq left1
    have hjoin2 := shorter len2 left1
    simp only [Join, complement, ebc, ecb, hbc, hcb, if_true, if_false, List.cons_append, List.nil_append] at hjoin2
    obtain ⟨j2, left2, right2⟩ := hjoin2
    have hright2 : sameBraid n (a :: j1) (b :: j2) :=
      braid_trans right2 (append_left_same [b] (braid_refl j2))
    have len4 : (a :: j1).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen4 := word_length_eq hright2
    have hjoin4 := shorter len4 hright2
    simp only [Join, complement, eab, eba, hab, hba, if_true, if_false, List.cons_append, List.nil_append] at hjoin4
    obtain ⟨j4, left4, right4⟩ := hjoin4
    have hright4 : sameBraid n (j2) (a :: b :: j4) :=
      braid_trans right4 (append_left_same [a, b] (braid_refl j4))
    have hright1 : sameBraid n (v) (a :: c :: b :: a :: j4) :=
      braid_trans right1 (append_left_same [a, c] (braid_trans left4 (append_left_same [b, a] (braid_refl j4))))
    have hx : sameBraid n x (b :: a :: c :: a :: b :: j4) :=
      braid_trans hxu (append_left_same [b, a] (braid_trans (braid_trans left2 (append_left_same [c] hright4)) (append_left_same [c, a, b] (braid_refl j4))))
    have hz : sameBraid n z (b :: a :: c :: b :: a :: j4) :=
      braid_trans hzv (append_left_same [b] hright1)
    have hx1 := braid_trans hx (adjacent_word hac [b] (b :: j4))
    have hx2 := braid_trans hx1 (far_word ebc hbc [] (a :: c :: b :: j4))
    have hx3 := braid_trans hx2 (far_word ecb hcb [c, b, a] (j4))
    have hx4 := braid_trans hx3 (adjacent_word hba [c] (c :: j4))
    have hz1 := braid_trans hz (far_word ecb hcb [b, a] (a :: j4))
    have hz2 := braid_trans hz1 (adjacent_word hba [] (c :: a :: j4))
    have hz3 := braid_trans hz2 (adjacent_word hac [a, b] (j4))
    have hz4 := braid_trans hz3 (far_word ebc hbc [a] (a :: c :: j4))
    refine ⟨b :: a :: c :: j4, ?_, ?_⟩
    · simpa only [complement, eac, hac, if_true, if_false, List.cons_append, List.nil_append] using hx4
    · simpa only [complement, eca, hca, if_true, if_false, List.cons_append, List.nil_append] using hz4
  · have hba : adjacent b a := adjacent_symm.mp hab
    have hca : ¬ adjacent c a := fun h => hac (adjacent_symm.mpr h)
    have hcb : adjacent c b := adjacent_symm.mp hbc
    simp only [complement, eab, eac, ebc, eba, eca, ecb, hab, hac, hbc, hba, hca, hcb, if_true, if_false, List.cons_append, List.nil_append] at hxu hyu hyv hzv
    have hc := braid_trans (braid_symm hyu) hyv
    have hyuLen := word_length_eq hyu
    have len1 : (a :: b :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen1 := word_length_eq hc
    have hjoin1 := shorter len1 hc
    simp only [Join, complement, eac, eca, hac, hca, if_true, if_false, List.cons_append, List.nil_append] at hjoin1
    obtain ⟨j1, left1, right1⟩ := hjoin1
    have len2 : (b :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen2 := word_length_eq left1
    have hjoin2 := shorter len2 left1
    simp only [Join, complement, ebc, ecb, hbc, hcb, if_true, if_false, List.cons_append, List.nil_append] at hjoin2
    obtain ⟨j2, left2, right2⟩ := hjoin2
    have hright2 : sameBraid n (j1) (b :: c :: j2) :=
      braid_trans right2 (append_left_same [b, c] (braid_refl j2))
    have hright1 : sameBraid n (b :: v) (a :: b :: c :: j2) :=
      braid_trans right1 (append_left_same [a] hright2)
    have len5 : (b :: v).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen5 := word_length_eq hright1
    have hjoin5 := shorter len5 hright1
    simp only [Join, complement, eba, eab, hba, hab, if_true, if_false, List.cons_append, List.nil_append] at hjoin5
    obtain ⟨j5, left5, right5⟩ := hjoin5
    have hright5 : sameBraid n (b :: c :: j2) (b :: a :: j5) :=
      braid_trans right5 (append_left_same [b, a] (braid_refl j5))
    have len7 : (b :: c :: j2).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen7 := word_length_eq hright5
    have hjoin7 := shorter len7 hright5
    simp only [Join, complement, if_pos rfl, if_true, if_false, List.cons_append, List.nil_append] at hjoin7
    obtain ⟨j7, left7, right7⟩ := hjoin7
    have hright7 : sameBraid n (a :: j5) (c :: j2) :=
      braid_trans right7 (append_left_same [] (braid_symm left7))
    have len9 : (a :: j5).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen9 := word_length_eq hright7
    have hjoin9 := shorter len9 hright7
    simp only [Join, complement, eac, eca, hac, hca, if_true, if_false, List.cons_append, List.nil_append] at hjoin9
    obtain ⟨j9, left9, right9⟩ := hjoin9
    have hright9 : sameBraid n (j2) (a :: j9) :=
      braid_trans right9 (append_left_same [a] (braid_refl j9))
    have hx : sameBraid n x (b :: a :: c :: b :: a :: j9) :=
      braid_trans hxu (append_left_same [b, a] (braid_trans (braid_trans left2 (append_left_same [c, b] (braid_refl j2))) (append_left_same [c, b] (braid_trans (braid_refl j2) hright9))))
    have hz : sameBraid n z (b :: c :: a :: b :: c :: j9) :=
      braid_trans hzv (append_left_same [b, c] (braid_trans left5 (append_left_same [a, b] (braid_trans left9 (append_left_same [c] (braid_refl j9))))))
    have hx1 := braid_trans hx (far_word eac hac [b] (b :: a :: j9))
    have hx2 := braid_trans hx1 (adjacent_word hab [b, c] (j9))
    have hx3 := braid_trans hx2 (adjacent_word hbc [] (a :: b :: j9))
    have hx4 := braid_trans hx3 (far_word eca hca [c, b] (b :: j9))
    have hz1 := braid_trans hz (far_word eca hca [b] (b :: c :: j9))
    have hz2 := braid_trans hz1 (adjacent_word hcb [b, a] (j9))
    have hz3 := braid_trans hz2 (adjacent_word hba [] (c :: b :: j9))
    refine ⟨b :: a :: c :: b :: j9, ?_, ?_⟩
    · simpa only [complement, eac, hac, if_true, if_false, List.cons_append, List.nil_append] using hx4
    · simpa only [complement, eca, hca, if_true, if_false, List.cons_append, List.nil_append] using hz3
  · have hba : adjacent b a := adjacent_symm.mp hab
    have hca : ¬ adjacent c a := fun h => hac (adjacent_symm.mpr h)
    have hcb : ¬ adjacent c b := fun h => hbc (adjacent_symm.mpr h)
    simp only [complement, eab, eac, ebc, eba, eca, ecb, hab, hac, hbc, hba, hca, hcb, if_true, if_false, List.cons_append, List.nil_append] at hxu hyu hyv hzv
    have hc := braid_trans (braid_symm hyu) hyv
    have hyuLen := word_length_eq hyu
    have len1 : (a :: b :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen1 := word_length_eq hc
    have hjoin1 := shorter len1 hc
    simp only [Join, complement, eac, eca, hac, hca, if_true, if_false, List.cons_append, List.nil_append] at hjoin1
    obtain ⟨j1, left1, right1⟩ := hjoin1
    have len2 : (b :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen2 := word_length_eq left1
    have hjoin2 := shorter len2 left1
    simp only [Join, complement, ebc, ecb, hbc, hcb, if_true, if_false, List.cons_append, List.nil_append] at hjoin2
    obtain ⟨j2, left2, right2⟩ := hjoin2
    have hright2 : sameBraid n (j1) (b :: j2) :=
      braid_trans right2 (append_left_same [b] (braid_refl j2))
    have hright1 : sameBraid n (v) (a :: b :: j2) :=
      braid_trans right1 (append_left_same [a] hright2)
    have hx : sameBraid n x (b :: a :: c :: j2) :=
      braid_trans hxu (append_left_same [b, a] (braid_trans (braid_trans left2 (append_left_same [c] (braid_refl j2))) (append_left_same [c] (braid_refl j2))))
    have hz : sameBraid n z (b :: a :: b :: j2) :=
      braid_trans hzv (append_left_same [b] hright1)
    have hx1 := braid_trans hx (far_word eac hac [b] (j2))
    have hx2 := braid_trans hx1 (far_word ebc hbc [] (a :: j2))
    have hz1 := braid_trans hz (adjacent_word hba [] (j2))
    refine ⟨b :: a :: j2, ?_, ?_⟩
    · simpa only [complement, eac, hac, if_true, if_false, List.cons_append, List.nil_append] using hx2
    · simpa only [complement, eca, hca, if_true, if_false, List.cons_append, List.nil_append] using hz1
  · have hba : ¬ adjacent b a := fun h => hab (adjacent_symm.mpr h)
    have hca : adjacent c a := adjacent_symm.mp hac
    have hcb : adjacent c b := adjacent_symm.mp hbc
    simp only [complement, eab, eac, ebc, eba, eca, ecb, hab, hac, hbc, hba, hca, hcb, if_true, if_false, List.cons_append, List.nil_append] at hxu hyu hyv hzv
    have hc := braid_trans (braid_symm hyu) hyv
    have hyuLen := word_length_eq hyu
    have len1 : (a :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen1 := word_length_eq hc
    have hjoin1 := shorter len1 hc
    simp only [Join, complement, eac, eca, hac, hca, if_true, if_false, List.cons_append, List.nil_append] at hjoin1
    obtain ⟨j1, left1, right1⟩ := hjoin1
    have hright1 : sameBraid n (b :: v) (a :: c :: j1) :=
      braid_trans right1 (append_left_same [a, c] (braid_refl j1))
    have len3 : (b :: v).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen3 := word_length_eq hright1
    have hjoin3 := shorter len3 hright1
    simp only [Join, complement, eba, eab, hba, hab, if_true, if_false, List.cons_append, List.nil_append] at hjoin3
    obtain ⟨j3, left3, right3⟩ := hjoin3
    have hright3 : sameBraid n (c :: j1) (b :: j3) :=
      braid_trans right3 (append_left_same [b] (braid_refl j3))
    have len5 : (c :: j1).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen5 := word_length_eq hright3
    have hjoin5 := shorter len5 hright3
    simp only [Join, complement, ecb, ebc, hcb, hbc, if_true, if_false, List.cons_append, List.nil_append] at hjoin5
    obtain ⟨j5, left5, right5⟩ := hjoin5
    have hright5 : sameBraid n (j3) (c :: b :: j5) :=
      braid_trans right5 (append_left_same [c, b] (braid_refl j5))
    have hx : sameBraid n x (b :: c :: a :: b :: c :: j5) :=
      braid_trans hxu (append_left_same [b] (braid_trans left1 (append_left_same [c, a] (braid_trans left5 (append_left_same [b, c] (braid_refl j5))))))
    have hz : sameBraid n z (b :: c :: a :: c :: b :: j5) :=
      braid_trans hzv (append_left_same [b, c] (braid_trans left3 (append_left_same [a] hright5)))
    have hx1 := braid_trans hx (far_word eab hab [b, c] (c :: j5))
    have hx2 := braid_trans hx1 (adjacent_word hbc [] (a :: c :: j5))
    have hx3 := braid_trans hx2 (adjacent_word hca [c, b] (j5))
    have hx4 := braid_trans hx3 (far_word eba hba [c] (c :: a :: j5))
    have hz1 := braid_trans hz (adjacent_word hca [b] (b :: j5))
    have hz2 := braid_trans hz1 (far_word eba hba [] (c :: a :: b :: j5))
    have hz3 := braid_trans hz2 (far_word eab hab [a, b, c] (j5))
    have hz4 := braid_trans hz3 (adjacent_word hbc [a] (a :: j5))
    refine ⟨b :: c :: a :: j5, ?_, ?_⟩
    · simpa only [complement, eac, hac, if_true, if_false, List.cons_append, List.nil_append] using hx4
    · simpa only [complement, eca, hca, if_true, if_false, List.cons_append, List.nil_append] using hz4
  · have hba : ¬ adjacent b a := fun h => hab (adjacent_symm.mpr h)
    have hca : adjacent c a := adjacent_symm.mp hac
    have hcb : ¬ adjacent c b := fun h => hbc (adjacent_symm.mpr h)
    simp only [complement, eab, eac, ebc, eba, eca, ecb, hab, hac, hbc, hba, hca, hcb, if_true, if_false, List.cons_append, List.nil_append] at hxu hyu hyv hzv
    have hc := braid_trans (braid_symm hyu) hyv
    have hyuLen := word_length_eq hyu
    have len1 : (a :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen1 := word_length_eq hc
    have hjoin1 := shorter len1 hc
    simp only [Join, complement, eac, eca, hac, hca, if_true, if_false, List.cons_append, List.nil_append] at hjoin1
    obtain ⟨j1, left1, right1⟩ := hjoin1
    have hright1 : sameBraid n (v) (a :: c :: j1) :=
      braid_trans right1 (append_left_same [a, c] (braid_refl j1))
    have hx : sameBraid n x (b :: c :: a :: j1) :=
      braid_trans hxu (append_left_same [b] (braid_trans left1 (append_left_same [c, a] (braid_refl j1))))
    have hz : sameBraid n z (b :: a :: c :: j1) :=
      braid_trans hzv (append_left_same [b] hright1)
    have hx1 := braid_trans hx (far_word ebc hbc [] (a :: j1))
    have hx2 := braid_trans hx1 (far_word eba hba [c] (j1))
    have hz1 := braid_trans hz (far_word eba hba [] (c :: j1))
    have hz2 := braid_trans hz1 (far_word ebc hbc [a] (j1))
    refine ⟨b :: j1, ?_, ?_⟩
    · simpa only [complement, eac, hac, if_true, if_false, List.cons_append, List.nil_append] using hx2
    · simpa only [complement, eca, hca, if_true, if_false, List.cons_append, List.nil_append] using hz2
  · have hba : ¬ adjacent b a := fun h => hab (adjacent_symm.mpr h)
    have hca : ¬ adjacent c a := fun h => hac (adjacent_symm.mpr h)
    have hcb : adjacent c b := adjacent_symm.mp hbc
    simp only [complement, eab, eac, ebc, eba, eca, ecb, hab, hac, hbc, hba, hca, hcb, if_true, if_false, List.cons_append, List.nil_append] at hxu hyu hyv hzv
    have hc := braid_trans (braid_symm hyu) hyv
    have hyuLen := word_length_eq hyu
    have len1 : (a :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen1 := word_length_eq hc
    have hjoin1 := shorter len1 hc
    simp only [Join, complement, eac, eca, hac, hca, if_true, if_false, List.cons_append, List.nil_append] at hjoin1
    obtain ⟨j1, left1, right1⟩ := hjoin1
    have hright1 : sameBraid n (b :: v) (a :: j1) :=
      braid_trans right1 (append_left_same [a] (braid_refl j1))
    have len3 : (b :: v).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen3 := word_length_eq hright1
    have hjoin3 := shorter len3 hright1
    simp only [Join, complement, eba, eab, hba, hab, if_true, if_false, List.cons_append, List.nil_append] at hjoin3
    obtain ⟨j3, left3, right3⟩ := hjoin3
    have hright3 : sameBraid n (j1) (b :: j3) :=
      braid_trans right3 (append_left_same [b] (braid_refl j3))
    have hx : sameBraid n x (b :: c :: b :: j3) :=
      braid_trans hxu (append_left_same [b] (braid_trans left1 (append_left_same [c] hright3)))
    have hz : sameBraid n z (b :: c :: a :: j3) :=
      braid_trans hzv (append_left_same [b, c] (braid_trans left3 (append_left_same [a] (braid_refl j3))))
    have hx1 := braid_trans hx (adjacent_word hbc [] (j3))
    have hz1 := braid_trans hz (far_word eca hca [b] (j3))
    have hz2 := braid_trans hz1 (far_word eba hba [] (c :: j3))
    refine ⟨b :: c :: j3, ?_, ?_⟩
    · simpa only [complement, eac, hac, if_true, if_false, List.cons_append, List.nil_append] using hx1
    · simpa only [complement, eca, hca, if_true, if_false, List.cons_append, List.nil_append] using hz2
  · have hba : ¬ adjacent b a := fun h => hab (adjacent_symm.mpr h)
    have hca : ¬ adjacent c a := fun h => hac (adjacent_symm.mpr h)
    have hcb : ¬ adjacent c b := fun h => hbc (adjacent_symm.mpr h)
    simp only [complement, eab, eac, ebc, eba, eca, ecb, hab, hac, hbc, hba, hca, hcb, if_true, if_false, List.cons_append, List.nil_append] at hxu hyu hyv hzv
    have hc := braid_trans (braid_symm hyu) hyv
    have hyuLen := word_length_eq hyu
    have len1 : (a :: u).length < L := by
      simp only [List.length_cons] at *
      omega
    have eqLen1 := word_length_eq hc
    have hjoin1 := shorter len1 hc
    simp only [Join, complement, eac, eca, hac, hca, if_true, if_false, List.cons_append, List.nil_append] at hjoin1
    obtain ⟨j1, left1, right1⟩ := hjoin1
    have hright1 : sameBraid n (v) (a :: j1) :=
      braid_trans right1 (append_left_same [a] (braid_refl j1))
    have hx : sameBraid n x (b :: c :: j1) :=
      braid_trans hxu (append_left_same [b] (braid_trans left1 (append_left_same [c] (braid_refl j1))))
    have hz : sameBraid n z (b :: a :: j1) :=
      braid_trans hzv (append_left_same [b] hright1)
    have hx1 := braid_trans hx (far_word ebc hbc [] (j1))
    have hz1 := braid_trans hz (far_word eba hba [] (j1))
    refine ⟨b :: j1, ?_, ?_⟩
    · simpa only [complement, eac, hac, if_true, if_false, List.cons_append, List.nil_append] using hx1
    · simpa only [complement, eca, hca, if_true, if_false, List.cons_append, List.nil_append] using hz1


private def WordJoin {n} : Word n → Word n → Prop
  | [], [] => True
  | a :: u, b :: v => Join a b u v
  | _, _ => False

private theorem wordJoin_refl {n} (x : Word n) : WordJoin x x := by
  cases x with
  | nil => trivial
  | cons a u => exact join_of_eq a (braid_refl u)

private theorem wordJoin_symm {n} {x y : Word n} (h : WordJoin x y) : WordJoin y x := by
  cases x <;> cases y
  · trivial
  · exact h
  · exact h
  · exact join_symm h

private theorem wordJoin_trans {n L} {x y z : Word n} (shorter : JoinBelow n L)
    (hlen : y.length = L) (hxy : WordJoin x y) (hyz : WordJoin y z) : WordJoin x z := by
  cases x <;> cases y <;> cases z <;> simp only [WordJoin, List.length_cons, List.length_nil] at *
  all_goals first | contradiction | trivial | exact join_compose shorter (by omega) hxy hyz

private theorem move_wordJoin {n} {x y : Word n} (h : BraidMove n x y) : WordJoin x y := by
  cases h with
  | far a b hab u v =>
    cases u with
    | nil =>
      change Join a b (b :: v) (a :: v)
      have hne : a ≠ b := by intro h; subst b; omega
      have hna : ¬ adjacent a b := by unfold adjacent; omega
      have hnb : ¬ adjacent b a := fun h => hna (adjacent_symm.mpr h)
      refine ⟨v, ?_, ?_⟩ <;> simp only [complement, hne, Ne.symm hne, hna, hnb,
        if_false, List.cons_append, List.nil_append] <;> exact braid_refl _
    | cons c u => exact join_of_eq c (Relation.EqvGen.rel _ _ (BraidMove.far a b hab u v))
  | adjacent a b hab u v =>
    cases u with
    | nil =>
      change Join a b (b :: a :: v) (a :: b :: v)
      have hne : a ≠ b := by intro h; subst b; omega
      have ha : adjacent a b := Or.inl hab
      have hb : adjacent b a := Or.inr hab
      refine ⟨v, ?_, ?_⟩ <;> simp only [complement, hne, Ne.symm hne, ha, hb, if_true,
        if_false, List.cons_append, List.nil_append] <;> exact braid_refl _
    | cons c u => exact join_of_eq c (Relation.EqvGen.rel _ _ (BraidMove.adjacent a b hab u v))

private theorem wordJoin_of_same {n} (L : ℕ) :
    ∀ {x y : Word n}, x.length = L → sameBraid n x y → WordJoin x y := by
  induction L using Nat.strong_induction_on with
  | h L smaller =>
    intro x y hlen h
    have shorter : JoinBelow n L := by
      intro a b u v hs hb
      exact smaller _ hs rfl hb
    induction h with
    | rel x y h => exact move_wordJoin h
    | refl x => exact wordJoin_refl x
    | symm x y h ih => exact wordJoin_symm (ih ((word_length_eq h).trans hlen))
    | trans x y z hxy hyz ihxy ihyz =>
      have hy := (word_length_eq hxy).symm.trans hlen
      exact wordJoin_trans shorter hy (ihxy hlen) (ihyz hy)

/-- Cancellation and the two-generator common-prefix property. -/
private theorem fundamental {n} {a b : Generator n} {x y : Word n}
    (h : sameBraid n (a :: x) (b :: y)) : Join a b x y :=
  wordJoin_of_same _ rfl h

private theorem cancel_left {n} (u : Word n) {x y : Word n}
    (h : sameBraid n (u ++ x) (u ++ y)) : sameBraid n x y := by
  induction u with
  | nil => exact h
  | cons a t ih => exact ih (join_eq a (fundamental h))


/-! ## Components and terminal braids -/

private def braidSetoid (n : ℕ) : Setoid (Vertex n) where
  r x y := sameBraid n x.val y.val
  iseqv := ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h, fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

abbrev BraidVertex (n : ℕ) := Quotient (braidSetoid n)

private def braidClass (n : ℕ) (x : Vertex n) : BraidVertex n := Quotient.mk _ x

private def braidLength (n : ℕ) : BraidVertex n → ℕ :=
  Quotient.lift (fun x => x.val.length) (fun _ _ h => word_length_eq h)

/-- A step from a longer braid to a shorter one by deleting an allowed prefix. -/
def delete (n i : ℕ) (x y : BraidVertex n) : Prop :=
  ∃ (w v : Vertex n) (a : Generator n),
    x = braidClass n w ∧ y = braidClass n v ∧ a.val + 1 ≠ i ∧ w.val = a :: v.val

abbrev Terminal (n i : ℕ) := {x : BraidVertex n // ∀ y, ¬ delete n i x y}

private theorem delete_length {n i x y} (h : delete n i x y) :
    braidLength n y < braidLength n x := by
  obtain ⟨w, v, a, rfl, rfl, -, h⟩ := h
  change v.val.length < w.val.length
  rw [h, List.length_cons]
  exact Nat.lt_succ_self _

private theorem delete_wf (n i : ℕ) : WellFounded (fun y x => delete n i x y) :=
  Subrelation.wf (fun {_ _} h => delete_length h) (InvImage.wf (braidLength n) Nat.lt_wfRel.wf)

private def toComponent (n i : ℕ) : BraidVertex n → Component n i :=
  Quotient.lift (Quot.mk _) fun _ _ h => Quot.sound (Or.inl h)

private theorem toComponent_of_delete {n i x y} (h : delete n i x y) :
    toComponent n i x = toComponent n i y := by
  obtain ⟨w, v, a, rfl, rfl, ha, hw⟩ := h
  have he : edge n i v w := Or.inr ⟨a, ha, hw ▸ Relation.EqvGen.refl _⟩
  exact (Quot.sound he).symm

private theorem braidClass_eq_of_edge {n i} {x y : Vertex n} (h : edge n i x y) :
    braidClass n x = braidClass n y ∨ delete n i (braidClass n y) (braidClass n x) := by
  rcases h with h | ⟨a, ha, h⟩
  · exact Or.inl (Quotient.sound h)
  · obtain ⟨z, hz⟩ := y.property
    have hv : ∃ z : Word n, sameBraid n (z ++ (a :: x.val)) (halfTwist n ++ halfTwist n) :=
      ⟨z, Relation.EqvGen.trans _ _ _ (append_left_same z h) hz⟩
    exact Or.inr ⟨⟨a :: x.val, hv⟩, x, a, (Quotient.sound h).symm, rfl, ha, rfl⟩

private theorem terminal_reachable {n i} (x : BraidVertex n) :
    ∃ y : Terminal n i, Relation.ReflTransGen (delete n i) x y.val := by
  classical
  induction x using (delete_wf n i).induction with
  | h x ih =>
    by_cases ht : ∀ y, ¬ delete n i x y
    · exact ⟨⟨x, ht⟩, Relation.ReflTransGen.refl⟩
    · push Not at ht
      obtain ⟨z, hz⟩ := ht
      obtain ⟨y, hy⟩ := ih z hz
      exact ⟨y, hy.head hz⟩

private theorem reflTrans_length_le {n i x y} (h : Relation.ReflTransGen (delete n i) x y) :
    braidLength n y ≤ braidLength n x := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact (delete_length h).le.trans ih

private theorem terminalJoin {n i} (x : BraidVertex n)
    (diamond : ∀ {x y z}, delete n i x y → delete n i x z →
      ∃ w, Relation.ReflTransGen (delete n i) y w ∧ Relation.ReflTransGen (delete n i) z w) :
    ∀ y z : Terminal n i, Relation.ReflTransGen (delete n i) x y.val →
      Relation.ReflTransGen (delete n i) x z.val → y = z := by
  induction x using (measure (braidLength n)).wf.induction with
  | h x ih =>
    intro y z hy hz
    rcases Relation.ReflTransGen.cases_head hy with hxy | ⟨u, hxu, huy⟩
    · rcases Relation.ReflTransGen.cases_head hz with hxz | ⟨v, hxv, _⟩
      · exact Subtype.ext (hxy.symm.trans hxz)
      · exact (y.property v (by simpa only [← hxy] using hxv)).elim
    · rcases Relation.ReflTransGen.cases_head hz with hxz | ⟨v, hxv, hvz⟩
      · exact (z.property u (by simpa only [← hxz] using hxu)).elim
      · obtain ⟨w, huw, hvw⟩ := diamond hxu hxv
        obtain ⟨t, hwt⟩ := terminal_reachable (i := i) w
        have h₁ := ih u (delete_length hxu) y t huy (huw.trans hwt)
        have h₂ := ih v (delete_length hxv) z t hvz (hvw.trans hwt)
        exact h₁.trans h₂.symm

private noncomputable def terminalOf {n i} (x : BraidVertex n) : Terminal n i :=
  (terminal_reachable x).choose

private theorem terminalOf_path {n i} (x : BraidVertex n) :
    Relation.ReflTransGen (delete n i) x (terminalOf (i := i) x).val :=
  (terminal_reachable x).choose_spec

private theorem toComponent_of_path {n i x y} (h : Relation.ReflTransGen (delete n i) x y) :
    toComponent n i x = toComponent n i y := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (toComponent_of_delete h)

private def LocallyConfluent (n i : ℕ) : Prop :=
  ∀ {x y z}, delete n i x y → delete n i x z →
    ∃ w, Relation.ReflTransGen (delete n i) y w ∧ Relation.ReflTransGen (delete n i) z w

private noncomputable def fromComponent {n i} (diamond : LocallyConfluent n i) :
    Component n i → Terminal n i :=
  Quot.lift (fun x => terminalOf (braidClass n x)) (by
    intro x y h
    rcases braidClass_eq_of_edge h with h | h
    · exact congrArg terminalOf h
    · exact terminalJoin _ diamond _ _ ((terminalOf_path _).head h) (terminalOf_path _))

private theorem fromComponent_mk {n i} (diamond : LocallyConfluent n i) (x : BraidVertex n) :
    fromComponent diamond (toComponent n i x) = terminalOf (i := i) x :=
  Quotient.inductionOn x (fun _ => rfl)

/-- Local agreement of competing deletions suffices to count terminal braids. -/
noncomputable def terminal_equiv {n i} (diamond : LocallyConfluent n i) :
    Component n i ≃ Terminal n i where
  toFun := fromComponent diamond
  invFun t := toComponent n i t.val
  left_inv q := by
    refine Quot.inductionOn q (fun x => ?_)
    exact (toComponent_of_path (terminalOf_path (braidClass n x))).symm
  right_inv t := by
    rw [fromComponent_mk]
    exact terminalJoin t.val diamond (terminalOf t.val) t (terminalOf_path _) .refl



private theorem append_vertex {n} {x : Vertex n} {w : Word n} (h : sameBraid n x.val w) :
    ∃ p : Word n, sameBraid n (p ++ w) (halfTwist n ++ halfTwist n) := by
  obtain ⟨p, hp⟩ := x.property
  exact ⟨p, braid_trans (append_left_same p (braid_symm h)) hp⟩

private theorem suffix_vertex {n} {u w : Word n}
    (h : ∃ p : Word n, sameBraid n (p ++ (u ++ w)) (halfTwist n ++ halfTwist n)) :
    ∃ p : Word n, sameBraid n (p ++ w) (halfTwist n ++ halfTwist n) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p ++ u, by simpa only [List.append_assoc] using hp⟩

private theorem delete_prefix {n i} (u w : Word n)
    (hu : ∀ a ∈ u, a.val + 1 ≠ i)
    (hw : ∃ p : Word n, sameBraid n (p ++ (u ++ w)) (halfTwist n ++ halfTwist n)) :
    Relation.ReflTransGen (delete n i) (braidClass n ⟨u ++ w, hw⟩)
      (braidClass n ⟨w, suffix_vertex hw⟩) := by
  induction u with
  | nil => exact .refl
  | cons a u ih =>
    have h' := suffix_vertex (u := [a]) (w := u ++ w) hw
    have hd : delete n i (braidClass n ⟨(a :: u) ++ w, hw⟩)
        (braidClass n ⟨u ++ w, h'⟩) :=
      ⟨_, _, a, rfl, rfl, hu a (List.mem_cons_self ..), rfl⟩
    exact (ih (fun b hb => hu b (List.mem_cons_of_mem _ hb)) h').head hd

private theorem complement_mem {n} {a b c : Generator n} (h : c ∈ complement a b) :
    c = a ∨ c = b := by
  unfold complement at h
  split at h
  · simp at h
  · split at h
    · simpa [or_comm] using h
    · exact Or.inr (by simpa using h)

private theorem delete_confluent (n i : ℕ) : LocallyConfluent n i := by
  intro x y z hxy hxz
  obtain ⟨u, v, a, hx, rfl, ha, h₁⟩ := hxy
  obtain ⟨u', v', b, hx', rfl, hb, h₂⟩ := hxz
  have h : sameBraid n u.val u'.val := Quotient.exact (hx.symm.trans hx')
  rw [h₁, h₂] at h
  obtain ⟨t, hv, hv'⟩ := fundamental h
  have hvt := append_vertex hv
  have hvt' := append_vertex hv'
  refine ⟨braidClass n ⟨t, suffix_vertex hvt⟩, ?_, ?_⟩
  · rw [show braidClass n v = braidClass n ⟨complement a b ++ t, hvt⟩ from Quotient.sound hv]
    exact delete_prefix _ _ (fun c hc => (complement_mem hc).elim (· ▸ ha) (· ▸ hb)) hvt
  · rw [show braidClass n v' = braidClass n ⟨complement b a ++ t, hvt'⟩ from Quotient.sound hv']
    exact delete_prefix _ _ (fun c hc => (complement_mem hc).elim (· ▸ hb) (· ▸ ha)) hvt'

noncomputable def componentAsTerminal (n i : ℕ) : Component n i ≃ Terminal n i :=
  terminal_equiv (delete_confluent n i)



/-! ## Least common multiples for left divisibility -/

/-- Left divisibility on positive braid words. -/
def Prefix {n} (u v : Word n) : Prop := ∃ w : Word n, sameBraid n (u ++ w) v

private theorem prefix_refl {n} (u : Word n) : Prefix u u := ⟨[], by simpa using braid_refl u⟩

private theorem prefix_of_same {n} {u v : Word n} (h : sameBraid n u v) : Prefix u v :=
  ⟨[], by simpa only [List.append_nil] using h⟩

private theorem prefix_append {n} (u v : Word n) : Prefix u (u ++ v) :=
  ⟨v, braid_refl _⟩

private theorem prefix_trans {n} {u v w : Word n} (huv : Prefix u v) (hvw : Prefix v w) :
    Prefix u w := by
  obtain ⟨s, hs⟩ := huv
  obtain ⟨t, ht⟩ := hvw
  exact ⟨s ++ t, by simpa only [List.append_assoc] using braid_trans (append_right_same t hs) ht⟩

private theorem append_prefix {n} (p : Word n) {u v : Word n} (h : Prefix u v) :
    Prefix (p ++ u) (p ++ v) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by simpa only [List.append_assoc] using append_left_same p ht⟩

private theorem prefix_cancel {n} (p : Word n) {u v : Word n} (h : Prefix (p ++ u) (p ++ v)) :
    Prefix u v := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, cancel_left p (by simpa only [List.append_assoc] using ht)⟩

private theorem prefix_length {n} {u v : Word n} (h : Prefix u v) : u.length ≤ v.length := by
  obtain ⟨t, ht⟩ := h
  have he := word_length_eq ht
  simp only [List.length_append] at he
  omega

private def IsLcm {n} (a b p : Word n) : Prop :=
  Prefix a p ∧ Prefix b p ∧ ∀ {u}, Prefix a u → Prefix b u → Prefix p u

private theorem join_prefix_rewrite {n} (a b : Generator n) :
    sameBraid n (a :: complement a b) (b :: complement b a) := by
  by_cases he : a = b
  · subst b; exact braid_refl _
  by_cases h : adjacent a b
  · simpa [complement, he, Ne.symm he, h, adjacent_symm.mp h] using adjacent_word h [] []
  · have h' : ¬ adjacent b a := fun hh => h (adjacent_symm.mpr hh)
    simpa [complement, he, Ne.symm he, h, h'] using far_word he h [] []

private theorem prefix_from_join {n} {a b : Generator n} {u v w : Word n}
    (h₁ : Prefix (a :: u) w) (h₂ : Prefix (b :: v) w) :
    ∃ t : Word n, Prefix u (complement a b ++ t) ∧ Prefix v (complement b a ++ t) ∧
      sameBraid n (a :: (complement a b ++ t)) w ∧ sameBraid n (b :: (complement b a ++ t)) w := by
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨r, hr⟩ := h₂
  have h : sameBraid n (a :: (u ++ s)) (b :: (v ++ r)) := braid_trans hs (braid_symm hr)
  obtain ⟨t, h₁, h₂⟩ := fundamental h
  exact ⟨t, ⟨s, h₁⟩, ⟨r, h₂⟩,
    braid_trans (append_left_same [a] (braid_symm h₁)) hs,
    braid_trans (append_left_same [b] (braid_symm h₂)) hr⟩

private theorem lcm_exists_of_length {n} (L : ℕ) :
    ∀ {a b w : Word n}, w.length = L → Prefix a w → Prefix b w → ∃ p, IsLcm a b p := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro a b w hlen ha hb
    cases a with
    | nil => exact ⟨b, ⟨b, braid_refl _⟩, prefix_refl _, fun _ hh => hh⟩
    | cons a u =>
      cases b with
      | nil => exact ⟨a :: u, prefix_refl _, ⟨a :: u, braid_refl _⟩, fun hh _ => hh⟩
      | cons b v =>
        let A := complement a b
        let B := complement b a
        obtain ⟨t, hu, hv, hw, hw'⟩ := prefix_from_join ha hb
        have hA : (A ++ t).length < L := by
          have h := word_length_eq hw
          simp only [List.length_cons] at h
          change (A ++ t).length + 1 = w.length at h
          omega
        have hB : (B ++ t).length < L := by
          have h := word_length_eq hw'
          simp only [List.length_cons] at h
          change (B ++ t).length + 1 = w.length at h
          omega
        obtain ⟨p, hup, hAp, hp⟩ := ih _ hA rfl hu (prefix_append A t)
        obtain ⟨q, hvq, hBq, hq⟩ := ih _ hB rfl hv (prefix_append B t)
        obtain ⟨r, hr⟩ := hAp
        obtain ⟨s, hs⟩ := hBq
        have hrt : Prefix r t := prefix_cancel A (prefix_trans (prefix_of_same hr) (hp hu (prefix_append A t)))
        have hst : Prefix s t := prefix_cancel B (prefix_trans (prefix_of_same hs) (hq hv (prefix_append B t)))
        have htL : t.length < L := by simp [List.length_append] at hA; omega
        obtain ⟨j, hrj, hsj, hj⟩ := ih _ htL rfl hrt hst
        have hu' := prefix_trans (prefix_trans hup (prefix_of_same (braid_symm hr))) (append_prefix A hrj)
        have hv' := prefix_trans (prefix_trans hvq (prefix_of_same (braid_symm hs))) (append_prefix B hsj)
        have hChange : sameBraid n (b :: (B ++ j)) (a :: (A ++ j)) :=
          append_right_same j (braid_symm (join_prefix_rewrite a b))
        refine ⟨a :: (A ++ j), append_prefix [a] hu',
          prefix_trans (append_prefix [b] hv') (prefix_of_same hChange), ?_⟩
        intro w' haw' hbw'
        obtain ⟨t', hu', hv', hw', _⟩ := prefix_from_join haw' hbw'
        have hrt' : Prefix r t' := prefix_cancel A
          (prefix_trans (prefix_of_same hr) (hp hu' (prefix_append A t')))
        have hst' : Prefix s t' := prefix_cancel B
          (prefix_trans (prefix_of_same hs) (hq hv' (prefix_append B t')))
        obtain ⟨l, hl⟩ := hj hrt' hst'
        refine ⟨l, braid_trans ?_ hw'⟩
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          append_left_same ([a] ++ A) hl

private theorem lcm_exists {n} {a b w : Word n} (ha : Prefix a w) (hb : Prefix b w) :
    ∃ p, IsLcm a b p := lcm_exists_of_length _ rfl ha hb



/-! ## Reduced words for permutations -/

private def leftPos {n} (a : Generator n) : Fin n := ⟨a.val, by have := a.isLt; omega⟩
private def rightPos {n} (a : Generator n) : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
private def flip {n} (a : Generator n) : Equiv.Perm (Fin n) := Equiv.swap (leftPos a) (rightPos a)

private theorem left_lt_right {n} (a : Generator n) : leftPos a < rightPos a :=
  Nat.lt_succ_self _

private theorem flip_left {n} (a : Generator n) : flip a (leftPos a) = rightPos a :=
  Equiv.swap_apply_left _ _

private theorem flip_right {n} (a : Generator n) : flip a (rightPos a) = leftPos a :=
  Equiv.swap_apply_right _ _

private theorem flip_ne {n} (a : Generator n) {j : Fin n} (hl : j ≠ leftPos a) (hr : j ≠ rightPos a) :
    flip a j = j := Equiv.swap_apply_of_ne_of_ne hl hr

private theorem flip_symm {n} (a : Generator n) : (flip a).symm = flip a := Equiv.symm_swap _ _

private theorem flip_order_of_ne_pair {n} (a : Generator n) (x y : Fin n)
    (h₁ : ¬ (x = leftPos a ∧ y = rightPos a)) (h₂ : ¬ (x = rightPos a ∧ y = leftPos a)) :
    flip a x < flip a y ↔ x < y := by
  by_cases hx : x = leftPos a
  · subst x
    have hyl : y = leftPos a ∨ y ≠ leftPos a := em _
    rcases hyl with rfl | hyl
    · simp
    have hyr : y ≠ rightPos a := fun h => h₁ ⟨rfl, h⟩
    rw [flip_left, flip_ne a hyl hyr]
    have h' : y.val ≠ (rightPos a).val := fun h => hyr (Fin.ext h)
    change a.val + 1 < y.val ↔ a.val < y.val
    change y.val ≠ a.val + 1 at h'
    omega
  by_cases hx' : x = rightPos a
  · subst x
    by_cases hyr : y = rightPos a
    · subst y; simp
    have hyl : y ≠ leftPos a := fun h => h₂ ⟨rfl, h⟩
    rw [flip_right, flip_ne a hyl hyr]
    have h' : y.val ≠ (rightPos a).val := fun h => hyr (Fin.ext h)
    change a.val < y.val ↔ a.val + 1 < y.val
    change y.val ≠ a.val + 1 at h'
    omega
  by_cases hy : y = leftPos a
  · subst y
    rw [flip_left, flip_ne a hx hx']
    have h' : x.val ≠ (leftPos a).val := fun h => hx (Fin.ext h)
    change x.val < a.val + 1 ↔ x.val < a.val
    change x.val ≠ a.val at h'
    omega
  by_cases hy' : y = rightPos a
  · subst y
    rw [flip_right, flip_ne a hx hx']
    have h' : x.val ≠ (leftPos a).val := fun h => hx (Fin.ext h)
    change x.val < a.val ↔ x.val < a.val + 1
    change x.val ≠ a.val at h'
    omega
  rw [flip_ne a hx hx', flip_ne a hy hy']

private def inversions {n} (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun (a, b) => a < b ∧ p.symm b < p.symm a

private theorem mem_inversions {n} {p : Equiv.Perm (Fin n)} {a b : Fin n} :
    (a,b) ∈ inversions p ↔ a < b ∧ p.symm b < p.symm a := by simp [inversions]

private theorem mul_flip_symm_apply {n} (p : Equiv.Perm (Fin n)) (a : Generator n) (x : Fin n) :
    (p * flip a).symm x = flip a (p.symm x) := by
  change (flip a).symm (p.symm x) = _
  rw [flip_symm]

private theorem inversions_ascend {n} (p : Equiv.Perm (Fin n)) (a : Generator n)
    (ha : p (leftPos a) < p (rightPos a)) :
    inversions (p * flip a) = insert (p (leftPos a), p (rightPos a)) (inversions p) := by
  ext ab
  obtain ⟨x,y⟩ := ab
  by_cases h₁ : x = p (leftPos a) ∧ y = p (rightPos a)
  · obtain ⟨rfl, rfl⟩ := h₁
    exact iff_of_true (mem_inversions.mpr ⟨ha, by
      rw [mul_flip_symm_apply, mul_flip_symm_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, flip_left, flip_right]
      exact left_lt_right a⟩) (Finset.mem_insert_self _ _)
  have hne : (x,y) ≠ (p (leftPos a), p (rightPos a)) := by
    exact fun h => h₁ (Prod.mk.inj h)
  rw [Finset.mem_insert, or_iff_right hne, mem_inversions, mem_inversions,
    mul_flip_symm_apply, mul_flip_symm_apply]
  by_cases h₂ : x = p (rightPos a) ∧ y = p (leftPos a)
  · obtain ⟨rfl, rfl⟩ := h₂
    simp [not_lt_of_gt ha]
  apply and_congr_right
  intro _
  apply flip_order_of_ne_pair
  · exact fun ⟨h₁',h₂'⟩ => h₂ ⟨by simpa using congrArg p h₂', by simpa using congrArg p h₁'⟩
  · exact fun ⟨h₁',h₂'⟩ => h₁ ⟨by simpa using congrArg p h₂', by simpa using congrArg p h₁'⟩

private def inversionCount {n} (p : Equiv.Perm (Fin n)) : ℕ := (inversions p).card

private theorem inv_ascend {n} (p : Equiv.Perm (Fin n)) (a : Generator n)
    (ha : p (leftPos a) < p (rightPos a)) :
    inversionCount (p * flip a) = inversionCount p + 1 := by
  unfold inversionCount
  rw [inversions_ascend p a ha, Finset.card_insert_of_notMem]
  rw [mem_inversions, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact fun h => (not_lt_of_gt (left_lt_right a)) h.2

private theorem flip_sq {n} (a : Generator n) : flip a * flip a = 1 := by
  conv_lhs => rhs; rw [← flip_symm]
  exact mul_inv_cancel _

private theorem inv_descend {n} (p : Equiv.Perm (Fin n)) (a : Generator n)
    (ha : p (rightPos a) < p (leftPos a)) :
    inversionCount p = inversionCount (p * flip a) + 1 := by
  have h := inv_ascend (p * flip a) a (by
    change p (flip a (leftPos a)) < p (flip a (rightPos a))
    rwa [flip_left, flip_right])
  simpa only [mul_assoc, flip_sq, mul_one] using h


private theorem swap_braid {α : Type} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  calc
    _ = Equiv.swap c a := by
      rw [Equiv.swap_comm a b, Equiv.swap_comm b c]
      exact (Equiv.swap_mul_swap_mul_swap (x := c) (y := b) (z := a) hbc.symm hac.symm).trans
        (Equiv.swap_comm a c)
    _ = _ := (Equiv.swap_mul_swap_mul_swap hab hac).symm

private theorem flip_braid {n} (a b : Generator n) (h : a.val + 1 = b.val) :
    flip a * flip b * flip a = flip b * flip a * flip b := by
  have he : leftPos b = rightPos a := Fin.ext h.symm
  have hn : leftPos a ≠ rightPos b := by
    intro hc
    have he' := congrArg Fin.val hc
    change a.val = b.val + 1 at he'
    omega
  unfold flip
  rw [he]
  exact swap_braid (left_lt_right a).ne (he ▸ (left_lt_right b).ne) hn

private theorem flip_comm {n} (a b : Generator n) (h : a.val + 1 < b.val) :
    flip a * flip b = flip b * flip a := by
  have hab : rightPos a < leftPos b := h
  apply Equiv.Perm.Disjoint.commute
  intro j
  by_cases hl : j = leftPos a
  · subst j
    exact Or.inr (flip_ne b ((left_lt_right a).trans hab).ne
      ((left_lt_right a).trans (hab.trans (left_lt_right b))).ne)
  by_cases hr : j = rightPos a
  · subst j
    exact Or.inr (flip_ne b hab.ne (hab.trans (left_lt_right b)).ne)
  exact Or.inl (flip_ne a hl hr)

private def wordPerm {n} (w : Word n) : Equiv.Perm (Fin n) := (w.map flip).prod

private theorem wordPerm_nil (n : ℕ) : wordPerm ([] : Word n) = 1 := rfl

private theorem wordPerm_cons {n} (a : Generator n) (w : Word n) :
    wordPerm (a :: w) = flip a * wordPerm w := rfl

private theorem wordPerm_append {n} (u v : Word n) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by simp [wordPerm]

private theorem wordPerm_singleton {n} (a : Generator n) : wordPerm [a] = flip a := by
  simp [wordPerm]

private theorem wordPerm_reverse {n} (w : Word n) : wordPerm w.reverse = (wordPerm w)⁻¹ := by
  induction w with
  | nil => simp [wordPerm]
  | cons a w ih =>
    rw [List.reverse_cons, wordPerm_append, wordPerm_singleton, ih, wordPerm_cons, mul_inv_rev]
    congr 1

private theorem wordPerm_eq {n} {u v : Word n} (h : sameBraid n u v) : wordPerm u = wordPerm v := by
  induction h with
  | rel u v h =>
    cases h with
    | far a b hab u v =>
      simp only [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, flip_comm a b hab]
    | adjacent a b hab u v =>
      simp only [wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one, ← mul_assoc, flip_braid a b hab]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem inv_one (n : ℕ) : inversionCount (1 : Equiv.Perm (Fin n)) = 0 := by
  change (inversions (1 : Equiv.Perm (Fin n))).card = 0
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ h
  obtain ⟨h₁,h₂⟩ := mem_inversions.mp h
  exact h₁.asymm h₂

private theorem inv_word_bound_from {n} (p : Equiv.Perm (Fin n)) (w : Word n) :
    inversionCount (p * wordPerm w) ≤ inversionCount p + w.length := by
  induction w generalizing p with
  | nil => simp only [wordPerm_nil, mul_one, List.length_nil, Nat.add_zero, le_refl]
  | cons a w ih =>
    rw [wordPerm_cons, ← mul_assoc, List.length_cons]
    have hh := ih (p * flip a)
    rcases lt_or_gt_of_ne (p.injective.ne (left_lt_right a).ne) with h | h
    · have hn := inv_ascend p a h; omega
    · have hn := inv_descend p a h; omega

private theorem inv_word_bound {n} (w : Word n) : inversionCount (wordPerm w) ≤ w.length := by
  simpa only [one_mul, inv_one, Nat.zero_add] using inv_word_bound_from 1 w

private theorem mono_perm_one {n} (p : Equiv.Perm (Fin n)) (h : StrictMono p) : p = 1 := by
  have hs : StrictMono p.symm := by
    intro x y hxy
    by_contra! hh
    exact (not_le_of_gt hxy) (by simpa using h.monotone hh)
  apply Equiv.ext
  intro x
  exact le_antisymm (by simpa using hs.le_apply (x := p x)) h.le_apply

private theorem descent_or_one {n} (p : Equiv.Perm (Fin n)) :
    p = 1 ∨ ∃ a : Generator n, p (rightPos a) < p (leftPos a) := by
  cases n with
  | zero => exact Or.inl (Equiv.ext (fun i => i.elim0))
  | succ n =>
    by_cases h : StrictMono p
    · exact Or.inl (mono_perm_one p h)
    · right
      rw [Fin.strictMono_iff_lt_succ] at h
      push Not at h
      obtain ⟨j, hj⟩ := h
      let a : Generator (n+1) := ⟨j.val, by have := j.isLt; omega⟩
      exact ⟨a, lt_of_le_of_ne hj (p.injective.ne (left_lt_right a).ne.symm)⟩

private def Reduced {n} (w : Word n) : Prop := inversionCount (wordPerm w) = w.length

private theorem reduced_word_exists {n} (p : Equiv.Perm (Fin n)) :
    ∃ w : Word n, wordPerm w = p ∧ Reduced w := by
  induction p using (measure inversionCount).wf.induction with
  | h p ih =>
    rcases descent_or_one p with hp | ⟨a, ha⟩
    · exact ⟨[], hp.symm, inv_one n⟩
    · have hl := inv_descend p a ha
      obtain ⟨w, hw, hr⟩ := ih (p * flip a) (by change inversionCount (p * flip a) < inversionCount p; omega)
      have he : wordPerm (w ++ [a]) = p := by
        rw [wordPerm_append, wordPerm_singleton, hw, mul_assoc, flip_sq, mul_one]
      refine ⟨w ++ [a], he, ?_⟩
      unfold Reduced at hr ⊢
      simpa [he, ← hr, hw] using hl

private theorem reduced_min_length {n} {w v : Word n} (hr : Reduced w) (he : wordPerm v = wordPerm w) :
    w.length ≤ v.length := by
  unfold Reduced at hr
  simpa only [he, hr] using inv_word_bound v

private theorem reduced_of_min_length {n} {w : Word n}
    (h : ∀ v : Word n, wordPerm v = wordPerm w → w.length ≤ v.length) : Reduced w := by
  obtain ⟨v, he, hv⟩ := reduced_word_exists (wordPerm w)
  simp only [Reduced, he] at hv
  exact le_antisymm (inv_word_bound w) (hv.symm ▸ h v he)

private theorem reduced_reverse {n} {w : Word n} (h : Reduced w) : Reduced w.reverse := by
  apply reduced_of_min_length
  intro v hv
  have he : wordPerm v.reverse = wordPerm w := by
    simp only [wordPerm_reverse, hv, inv_inv]
  simpa only [List.length_reverse] using reduced_min_length h he

private theorem reduced_factors {n} {u v : Word n} (h : Reduced (u ++ v)) : Reduced u ∧ Reduced v := by
  constructor
  · apply reduced_of_min_length
    intro w hw
    have he : wordPerm (w ++ v) = wordPerm (u ++ v) := by simp only [wordPerm_append, hw]
    have hh := reduced_min_length h he
    simpa only [List.length_append, Nat.add_le_add_iff_right] using hh
  · apply reduced_of_min_length
    intro w hw
    have he : wordPerm (u ++ w) = wordPerm (u ++ v) := by simp only [wordPerm_append, hw]
    have hh := reduced_min_length h he
    simpa only [List.length_append, Nat.add_le_add_iff_left] using hh

private theorem reduced_snoc_iff {n} {w : Word n} {a : Generator n} :
    Reduced (w ++ [a]) ↔ Reduced w ∧ (wordPerm w) (leftPos a) < (wordPerm w) (rightPos a) := by
  constructor
  · intro h
    have hw := (reduced_factors h).1
    refine ⟨hw, ?_⟩
    rcases lt_or_gt_of_ne ((wordPerm w).injective.ne (left_lt_right a).ne) with hlt | hlt
    · exact hlt
    · have hn := inv_descend (wordPerm w) a hlt
      unfold Reduced at h hw
      simp only [wordPerm_append, wordPerm_singleton, List.length_append, List.length_singleton] at h
      omega
  · rintro ⟨hw, ha⟩
    unfold Reduced at hw
    simpa only [Reduced, wordPerm_append, wordPerm_singleton, List.length_append,
      List.length_singleton, ← hw] using inv_ascend (wordPerm w) a ha



private theorem flip_disjoint {n} {a b : Generator n} (h : a.val + 1 < b.val) :
    flip a (leftPos b) = leftPos b ∧ flip a (rightPos b) = rightPos b ∧
      flip b (leftPos a) = leftPos a ∧ flip b (rightPos a) = rightPos a := by
  have hab : rightPos a < leftPos b := h
  have hal := left_lt_right a
  have hbl := left_lt_right b
  exact ⟨flip_ne a (hal.trans hab).ne.symm hab.ne.symm,
    flip_ne a (hal.trans (hab.trans hbl)).ne.symm (hab.trans hbl).ne.symm,
    flip_ne b (hal.trans hab).ne (hal.trans (hab.trans hbl)).ne,
    flip_ne b hab.ne (hab.trans hbl).ne⟩

private theorem flip_adjacent_positions {n} {a b : Generator n} (h : a.val + 1 = b.val) :
    rightPos a = leftPos b ∧
    flip a (rightPos b) = rightPos b ∧ flip b (leftPos a) = leftPos a := by
  have he : rightPos a = leftPos b := Fin.ext h
  have ha := left_lt_right a
  have hb := left_lt_right b
  rw [← he] at hb
  rw [← he]
  exact ⟨rfl, flip_ne a (ha.trans hb).ne.symm hb.ne.symm,
    flip_ne b (he ▸ ha.ne) (ha.trans hb).ne⟩

private theorem inv_far_descend {n} (p : Equiv.Perm (Fin n)) (a b : Generator n)
    (h : a.val + 1 < b.val) (ha : p (rightPos a) < p (leftPos a))
    (hb : p (rightPos b) < p (leftPos b)) :
    inversionCount p = inversionCount (p * flip a * flip b) + 2 := by
  obtain ⟨hl, hr, _, _⟩ := flip_disjoint h
  have h₁ := inv_descend p a ha
  have h₂ := inv_descend (p * flip a) b (by simpa only [Equiv.Perm.mul_apply, hl, hr] using hb)
  omega

private theorem inv_adjacent_descend {n} (p : Equiv.Perm (Fin n)) (a b : Generator n)
    (h : a.val + 1 = b.val) (ha : p (rightPos a) < p (leftPos a))
    (hb : p (rightPos b) < p (leftPos b)) :
    inversionCount p = inversionCount (p * flip a * flip b * flip a) + 3 := by
  obtain ⟨he, haf, hbf⟩ := flip_adjacent_positions h
  have h₁ := inv_descend p a ha
  have h₂ := inv_descend (p * flip a) b (by
    simp only [Equiv.Perm.mul_apply, haf, ← he, flip_right]
    exact (he ▸ hb).trans ha)
  have h₃ := inv_descend (p * flip a * flip b) a (by
    simp only [Equiv.Perm.mul_apply, hbf, flip_left]
    rw [he, flip_left, haf, ← he]
    rwa [he])
  omega

private theorem reduced_last_descend {n} {w : Word n} {a : Generator n}
    (h : Reduced (w ++ [a])) : (wordPerm (w ++ [a])) (rightPos a) < (wordPerm (w ++ [a])) (leftPos a) := by
  simpa only [wordPerm_append, wordPerm_singleton, Equiv.Perm.mul_apply, flip_left, flip_right]
    using (reduced_snoc_iff.mp h).2

private theorem last_removed_perm {n} {w : Word n} {a : Generator n} {p : Equiv.Perm (Fin n)}
    (h : wordPerm (w ++ [a]) = p) : wordPerm w = p * flip a := by
  rw [← h, wordPerm_append, wordPerm_singleton, mul_assoc, flip_sq, mul_one]

private theorem wordPerm_two {n} (a b : Generator n) : wordPerm [a,b] = flip a * flip b := by
  simp only [wordPerm_cons, wordPerm_nil, mul_one]

private theorem wordPerm_three {n} (a b c : Generator n) : wordPerm [a,b,c] = flip a * flip b * flip c := by
  simp only [wordPerm_cons, wordPerm_nil, mul_one, mul_assoc]

private theorem reduced_two_join {n} {p : Equiv.Perm (Fin n)} {a b : Generator n}
    (ha : p (rightPos a) < p (leftPos a)) (hb : p (rightPos b) < p (leftPos b)) :
    ∃ (w u v : Word n),
      sameBraid n (w ++ u ++ [a]) (w ++ v ++ [b]) ∧
      Reduced (w ++ u) ∧ Reduced (w ++ v) ∧
      wordPerm (w ++ u) = p * flip a ∧ wordPerm (w ++ v) = p * flip b := by
  by_cases hEq : a = b
  · subst b
    obtain ⟨w, hw, hr⟩ := reduced_word_exists (p * flip a)
    refine ⟨w, [], [], braid_refl _, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_nil] using hr
    · simpa only [List.append_nil] using hr
    · simpa only [List.append_nil] using hw
    · simpa only [List.append_nil] using hw
  suffices ordered : ∀ {a b : Generator n}, a.val < b.val →
      p (rightPos a) < p (leftPos a) → p (rightPos b) < p (leftPos b) →
      ∃ (w u v : Word n),
        sameBraid n (w ++ u ++ [a]) (w ++ v ++ [b]) ∧
        Reduced (w ++ u) ∧ Reduced (w ++ v) ∧
        wordPerm (w ++ u) = p * flip a ∧ wordPerm (w ++ v) = p * flip b by
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun h => hEq (Fin.ext h)) with hab | hba
    · exact ordered hab ha hb
    obtain ⟨w, v, u, h, hrv, hru, hv, hu⟩ := ordered hba hb ha
    exact ⟨w, u, v, braid_symm h, hru, hrv, hu, hv⟩
  intro a b hab ha hb
  by_cases hadj : a.val + 1 = b.val
  · let q := p * flip a * flip b * flip a
    have hq : q = p * flip b * flip a * flip b := by
      change p * flip a * flip b * flip a = _
      simpa only [mul_assoc] using congrArg (fun r => p * r) (flip_braid a b hadj)
    obtain ⟨w, hw, hr⟩ := reduced_word_exists q
    have hu : wordPerm (w ++ [a,b]) = p * flip a := by
      rw [wordPerm_append, wordPerm_two, hw]
      simp only [q, ← mul_assoc, mul_assoc (p * flip a * flip b) (flip a) (flip a), flip_sq, mul_one,
        mul_assoc (p * flip a) (flip b) (flip b)]
    have hv : wordPerm (w ++ [b,a]) = p * flip b := by
      rw [wordPerm_append, wordPerm_two, hw, hq]
      simp only [← mul_assoc, mul_assoc (p * flip b * flip a) (flip b) (flip b), flip_sq, mul_one,
        mul_assoc (p * flip b) (flip a) (flip a)]
    have hlen := inv_adjacent_descend p a b hadj ha hb
    change inversionCount p = inversionCount q + 3 at hlen
    have h₁ := inv_descend p a ha
    have h₂ := inv_descend p b hb
    simp only [Reduced, hw] at hr
    refine ⟨w, [a,b], [b,a], ?_, ?_, ?_, hu, hv⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        adjacent_word (Or.inr hadj : adjacent b a) w [] |> braid_symm
    · simp only [Reduced, hu, List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [Reduced, hv, List.length_append, List.length_cons, List.length_nil]; omega
  · have hfar : a.val + 1 < b.val := by omega
    let q := p * flip a * flip b
    have hq : q = p * flip b * flip a := by
      simpa only [q, mul_assoc] using congrArg (fun r => p * r) (flip_comm a b hfar)
    obtain ⟨w, hw, hr⟩ := reduced_word_exists q
    have hu : wordPerm (w ++ [b]) = p * flip a := by
      rw [wordPerm_append, wordPerm_singleton, hw]
      simp only [q, mul_assoc (p * flip a), flip_sq, mul_one]
    have hv : wordPerm (w ++ [a]) = p * flip b := by
      rw [wordPerm_append, wordPerm_singleton, hw, hq, mul_assoc, flip_sq, mul_one]
    have hlen := inv_far_descend p a b hfar ha hb
    change inversionCount p = inversionCount q + 2 at hlen
    have h₁ := inv_descend p a ha
    have h₂ := inv_descend p b hb
    simp only [Reduced, hw] at hr
    refine ⟨w, [b], [a], ?_, ?_, ?_, hu, hv⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        braid_symm (Relation.EqvGen.rel _ _ (BraidMove.far a b hfar w []))
    · simp only [Reduced, hu, List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [Reduced, hv, List.length_append, List.length_cons, List.length_nil]; omega

/-- Matsumoto's theorem for adjacent transpositions. -/
private theorem reduced_word_unique_len {n} (L : ℕ) : ∀ {u v : Word n},
    u.length = L → Reduced u → Reduced v → wordPerm u = wordPerm v → sameBraid n u v := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u v hL hu hv he
    have huv : u.length = v.length := by
      unfold Reduced at hu hv
      exact hu.symm.trans (congrArg inversionCount he |>.trans hv)
    induction u using List.reverseRecOn with
    | nil =>
      have hvnil : v = [] := List.length_eq_zero_iff.mp huv.symm
      subst v
      exact braid_refl []
    | append_singleton u a _ =>
      induction v using List.reverseRecOn with
      | nil => simp at huv
      | append_singleton v b _ =>
        let p := wordPerm (u ++ [a])
        have hp : wordPerm (v ++ [b]) = p := he.symm
        have ha : p (rightPos a) < p (leftPos a) := reduced_last_descend hu
        have hb : p (rightPos b) < p (leftPos b) := hp ▸ reduced_last_descend hv
        obtain ⟨w, x, y, h, hx, hy, hpx, hpy⟩ := reduced_two_join ha hb
        have hL₁ : u.length < L := by simp only [List.length_append, List.length_singleton] at hL; omega
        have hL₂ : v.length < L := by simp only [List.length_append, List.length_singleton] at huv; omega
        have hl := ih _ hL₁ rfl (reduced_factors hu).1 hx ((last_removed_perm rfl).trans hpx.symm)
        have hr := ih _ hL₂ rfl (reduced_factors hv).1 hy ((last_removed_perm hp).trans hpy.symm)
        exact braid_trans (append_right_same [a] hl) (braid_trans h (append_right_same [b] (braid_symm hr)))

private theorem reduced_word_unique {n} {u v : Word n} (hu : Reduced u) (hv : Reduced v)
    (h : wordPerm u = wordPerm v) : sameBraid n u v := reduced_word_unique_len _ rfl hu hv h



/-! ## The half twist -/

private def initial {g} (k : ℕ) (hk : k ≤ g) : List (Fin g) :=
  (List.finRange k).map (Fin.castLE hk)

private theorem initial_succ {g k} (hk : k + 1 ≤ g) :
    initial (k + 1) hk = initial k (by omega) ++ [⟨k, by omega⟩] := by
  unfold initial
  rw [List.finRange_succ_last, List.map_append, List.map_map]
  rfl

private theorem initial_full (g : ℕ) : initial g (le_refl g) = List.finRange g := by
  unfold initial
  have h : Fin.castLE (le_refl g) = id := by funext j; exact Fin.ext rfl
  rw [h, List.map_id]

private theorem mem_initial {g k} (hk : k ≤ g) (x : Fin g) : x ∈ initial k hk ↔ x.val < k := by
  constructor
  · intro h
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp h
    exact y.isLt
  · intro h
    exact List.mem_map.mpr ⟨⟨x.val, h⟩, by simp, Fin.ext rfl⟩

private theorem initial_sorted {g k} (hk : k ≤ g) : (initial k hk).Pairwise (· < ·) := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [initial_succ hk, List.pairwise_append]
    exact ⟨ih (by omega), List.pairwise_singleton _ _, by
      intro x hx y hy
      have hy' : y = ⟨k, by omega⟩ := List.mem_singleton.mp hy
      subst y
      exact (mem_initial _ x).mp hx⟩

private theorem initial_eq_filter {g k} (hk : k ≤ g) :
    initial k hk = (List.finRange g).filter (fun j => j.val < k) := by
  have hs : (List.finRange g).Pairwise (· < ·) := initial_full g ▸ initial_sorted (le_refl g)
  have ht := hs.filter (fun j => decide (j.val < k))
  apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun x y _ _ h h' => (h.asymm h').elim)
    (initial_sorted hk) ht
  apply (List.perm_ext_iff_of_nodup (initial_sorted hk).nodup ht.nodup).mpr
  intro x
  simp [mem_initial]

private def sweep {n} (k : ℕ) (hk : k ≤ n-1) : Word n := initial k hk

private theorem sweep_val {n k} (hk : k ≤ n-1) (x : Fin n) :
    (wordPerm (sweep k hk) x).val = if x.val < k then x.val + 1 else if x.val = k then 0 else x.val := by
  induction k generalizing x with
  | zero =>
    simp only [sweep, initial, List.finRange_zero, List.map_nil, wordPerm_nil]
    change x.val = if x.val < 0 then x.val + 1 else if x.val = 0 then 0 else x.val
    split <;> (try split) <;> omega
  | succ k ih =>
    have hk' : k ≤ n-1 := by omega
    let a : Generator n := ⟨k, by omega⟩
    have hleft : (leftPos a).val = k := rfl
    have hright : (rightPos a).val = k+1 := rfl
    have hw : sweep (k+1) hk = sweep k hk' ++ [a] := initial_succ hk
    rw [hw, wordPerm_append, wordPerm_singleton, Equiv.Perm.mul_apply, ih hk']
    by_cases hl : x = leftPos a
    · subst x
      simp [flip_left, hleft, hright]
    by_cases hr : x = rightPos a
    · subst x
      simp [flip_right, hleft, hright]
    rw [flip_ne a hl hr]
    have h₁ : x.val ≠ k := by intro h; exact hl (Fin.ext h)
    have h₂ : x.val ≠ k+1 := by intro h; exact hr (Fin.ext h)
    split <;> (try split) <;> (try split) <;> omega

private def triangle {n} (k : ℕ) (hk : k ≤ n-1) : Word n :=
  (initial k hk).reverse.flatMap (fun j => sweep (j.val+1) j.isLt)

private theorem triangle_succ {n k} (hk : k+1 ≤ n-1) :
    triangle (k+1) hk = sweep (k+1) hk ++ triangle k (by omega) := by
  unfold triangle
  rw [initial_succ hk, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.flatMap_cons]

private theorem triangle_val {n k} (hk : k ≤ n-1) (x : Fin n) :
    (wordPerm (triangle k hk) x).val = if x.val ≤ k then k - x.val else x.val := by
  induction k with
  | zero =>
    simp only [triangle, initial, List.finRange_zero, List.map_nil, List.reverse_nil, List.flatMap_nil, wordPerm_nil]
    change x.val = if x.val ≤ 0 then 0 - x.val else x.val
    split <;> omega
  | succ k ih =>
    rw [triangle_succ hk, wordPerm_append, Equiv.Perm.mul_apply, sweep_val hk, ih (by omega)]
    split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem halfTwist_triangle (n : ℕ) : halfTwist n = triangle (n-1) (le_refl _) := by
  unfold halfTwist triangle sweep
  rw [initial_full]
  apply congrArg ((List.finRange (n-1)).reverse.flatMap)
  funext j
  rw [initial_eq_filter]
  congr 1
  funext x
  exact Bool.eq_iff_iff.mpr (by simpa using (Nat.lt_succ_iff : x.val < j.val+1 ↔ x.val ≤ j.val))

private theorem halfTwist_perm (n : ℕ) : wordPerm (halfTwist n) = Fin.revPerm := by
  apply Equiv.ext
  intro x
  apply Fin.ext
  rw [halfTwist_triangle, triangle_val, Fin.revPerm_apply, Fin.val_rev]
  have := x.isLt
  split <;> omega

private def triangleCells (n : ℕ) : Finset (Sigma (fun _ : Generator n => Generator n)) :=
  Finset.univ.sigma (fun k => Finset.univ.filter fun j => j ≤ k)

private theorem inv_rev_triangle_card (n : ℕ) : inversionCount (Fin.revPerm (n := n)) = (triangleCells n).card := by
  symm
  apply Finset.card_bij (fun cell _ => (leftPos cell.2, rightPos cell.1))
  · rintro ⟨k,j⟩ h
    have hjk : j.val ≤ k.val := by simpa [triangleCells] using h
    rw [mem_inversions, Fin.revPerm_symm, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    exact ⟨by change j.val < k.val+1; omega, by change j.val < k.val+1; omega⟩
  · rintro ⟨k,j⟩ hk ⟨k',j'⟩ hk' he
    have hj := congrArg (fun p : Fin n × Fin n => p.1.val) he
    have hkk := congrArg (fun p : Fin n × Fin n => p.2.val) he
    change j.val = j'.val at hj
    change k.val + 1 = k'.val + 1 at hkk
    have hh : k = k' := Fin.ext (by omega)
    subst k'
    rw [show j = j' from Fin.ext hj]
  · rintro ⟨x,y⟩ h
    have hxy := (mem_inversions.mp h).1
    have hxy' : x.val < y.val := hxy
    have hx := x.isLt
    have hy := y.isLt
    let j : Generator n := ⟨x.val, by omega⟩
    let k : Generator n := ⟨y.val-1, by omega⟩
    refine ⟨⟨k,j⟩, ?_, Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
    · simp only [triangleCells, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      change x.val ≤ y.val - 1
      omega
    · change y.val - 1 + 1 = y.val
      omega



private theorem halfTwist_length_triangle_card (n : ℕ) : (halfTwist n).length = (triangleCells n).card := by
  unfold halfTwist triangleCells
  rw [List.length_flatMap, ← List.sum_toFinset _ (by simpa using List.nodup_finRange (n-1)),
    List.toFinset_reverse, List.toFinset_finRange, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro a _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  congr 1
  ext i
  simp

private theorem halfTwist_reduced (n : ℕ) : Reduced (halfTwist n) := by
  unfold Reduced
  rw [halfTwist_perm, inv_rev_triangle_card, halfTwist_length_triangle_card]


/-! ## Greatest reduced prefixes and greedy pairs -/

private theorem rev_sq (n : ℕ) : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
  apply Equiv.ext
  exact Fin.rev_involutive

private theorem ascent_or_rev {n} (p : Equiv.Perm (Fin n)) :
    p = Fin.revPerm ∨ ∃ a : Generator n, p (leftPos a) < p (rightPos a) := by
  rcases descent_or_one (Fin.revPerm * p) with h | ⟨a, ha⟩
  · left
    have he := congrArg (fun r : Equiv.Perm (Fin n) => Fin.revPerm * r) h
    simpa only [← mul_assoc, rev_sq, one_mul, mul_one] using he
  · exact Or.inr ⟨a, Fin.rev_lt_rev.mp ha⟩

private theorem inv_bound {n} (p : Equiv.Perm (Fin n)) :
    inversionCount p ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ _

private theorem reduced_extend {n} (w : Word n) (h : Reduced w) :
    ∃ t : Word n, Reduced (w ++ t) ∧ wordPerm (w ++ t) = Fin.revPerm := by
  induction w using (measure (fun v : Word n => Fintype.card (Fin n × Fin n) -
      inversionCount (wordPerm v))).wf.induction with
  | h w ih =>
    rcases ascent_or_rev (wordPerm w) with hp | ⟨a, ha⟩
    · exact ⟨[], by simpa only [List.append_nil] using h, by simpa only [List.append_nil] using hp⟩
    · have h' := reduced_snoc_iff.mpr ⟨h, ha⟩
      have hp := inv_ascend _ _ ha
      have htop := inv_bound (wordPerm w * flip a)
      have hlt : Fintype.card (Fin n × Fin n) - inversionCount (wordPerm (w ++ [a])) <
          Fintype.card (Fin n × Fin n) - inversionCount (wordPerm w) := by
        rw [wordPerm_append, wordPerm_singleton]
        omega
      obtain ⟨t, ht, he⟩ := ih _ hlt h'
      exact ⟨a :: t, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using ht,
        by simpa only [List.append_assoc, List.cons_append, List.nil_append] using he⟩

private theorem reduced_prefix_delta {n} {w : Word n} (h : Reduced w) : Prefix w (halfTwist n) := by
  obtain ⟨t, ht, he⟩ := reduced_extend w h
  exact ⟨t, reduced_word_unique ht (halfTwist_reduced n) (he.trans (halfTwist_perm n).symm)⟩

private theorem reduced_suffix_delta {n} {w : Word n} (h : Reduced w) :
    ∃ t : Word n, sameBraid n (t ++ w) (halfTwist n) := by
  obtain ⟨t, ht, he⟩ := reduced_extend w.reverse (reduced_reverse h)
  have hh := reduced_word_unique (reduced_reverse ht) (halfTwist_reduced n) (by
    rw [wordPerm_reverse, he, Equiv.Perm.inv_def, Fin.revPerm_symm, halfTwist_perm])
  exact ⟨t.reverse, by simpa only [List.reverse_append, List.reverse_reverse] using hh⟩

private theorem reduced_braid {n} {u v : Word n} (h : sameBraid n u v) : Reduced u ↔ Reduced v := by
  simp only [Reduced, wordPerm_eq h, word_length_eq h]

private theorem prefix_reduced {n} {u v : Word n} (h : Prefix u v) (hr : Reduced v) : Reduced u := by
  obtain ⟨t, ht⟩ := h
  exact (reduced_factors ((reduced_braid ht).mpr hr)).1

private theorem prefix_length_eq_same {n} {u v : Word n} (h : Prefix u v) (hl : u.length = v.length) :
    sameBraid n u v := by
  obtain ⟨t, ht⟩ := h
  have hlen := word_length_eq ht
  simp only [List.length_append] at hlen
  have he : t = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [he, List.append_nil] using ht

private def GreatestReducedPrefix {n} (w d : Word n) : Prop :=
  Reduced d ∧ Prefix d w ∧ ∀ {u}, Reduced u → Prefix u w → Prefix u d

private theorem greatest_reduced_prefix {n} (w : Word n) : ∃ d, GreatestReducedPrefix w d := by
  classical
  let P := fun k => ∃ u : Word n, Reduced u ∧ Prefix u w ∧ u.length = k
  have hzero : P 0 := ⟨[], inv_one n, ⟨w, braid_refl _⟩, rfl⟩
  obtain ⟨d, hd, hdw, hdl⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le w.length) hzero
  refine ⟨d, hd, hdw, ?_⟩
  intro u hu huw
  obtain ⟨r, hdr, hur, hp⟩ := lcm_exists hdw huw
  have hrw := hp hdw huw
  have hrd := hp (reduced_prefix_delta hd) (reduced_prefix_delta hu)
  have hr := prefix_reduced hrd (halfTwist_reduced n)
  have hle := Nat.le_findGreatest (P := P) (prefix_length hrw) ⟨r, hr, hrw, rfl⟩
  rw [← hdl] at hle
  have he := prefix_length_eq_same hdr (le_antisymm (prefix_length hdr) hle)
  exact prefix_trans hur (prefix_of_same (braid_symm he))

private theorem greedy_eq {n} {x y u v : Word n} (he : sameBraid n x y)
    (hu : GreatestReducedPrefix x u) (hv : GreatestReducedPrefix y v) : sameBraid n u v := by
  have huv := hv.2.2 hu.1 (prefix_trans hu.2.1 (prefix_of_same he))
  have hvu := hu.2.2 hv.1 (prefix_trans hv.2.1 (prefix_of_same (braid_symm he)))
  exact prefix_length_eq_same huv (le_antisymm (prefix_length huv) (prefix_length hvu))

private theorem greedy_two_factor {n} {a b : Word n} (ha : Reduced a) (hb : Reduced b) :
    ∃ u v, GreatestReducedPrefix (a ++ b) u ∧ Reduced v ∧ sameBraid n (u ++ v) (a ++ b) := by
  obtain ⟨u, hu⟩ := greatest_reduced_prefix (a ++ b)
  obtain ⟨v, hv⟩ := hu.2.1
  obtain ⟨t, ht⟩ := hu.2.2 ha (prefix_append a b)
  have htv : sameBraid n ((a ++ t) ++ v) (a ++ b) := braid_trans (append_right_same v ht) hv
  have hs : sameBraid n (t ++ v) b := cancel_left a (by simpa only [List.append_assoc] using htv)
  exact ⟨u, v, hu, (reduced_factors ((reduced_braid hs).mpr hb)).2, hv⟩

private theorem reduced_atom {n} (a : Generator n) : Reduced [a] := by
  change Reduced (([] : Word n) ++ [a])
  exact (reduced_snoc_iff (w := []) (a := a)).mpr ⟨inv_one n, left_lt_right a⟩

private theorem erase_from_pair {n} {c : Generator n} {w a b : Word n}
    (ha : Reduced a) (hb : Reduced b) (hw : sameBraid n (c :: w) (a ++ b)) :
    ∃ u v, Reduced u ∧ Reduced v ∧ sameBraid n w (u ++ v) := by
  obtain ⟨d, v, hd, hv, he⟩ := greedy_two_factor ha hb
  obtain ⟨u, hu⟩ := hd.2.2 (reduced_atom c) ⟨w, hw⟩
  have hur := (reduced_factors ((reduced_braid hu).mpr hd.1)).2
  have huv : sameBraid n (([c] ++ u) ++ v) (a ++ b) :=
    braid_trans (append_right_same v hu) he
  have hx : sameBraid n ([c] ++ w) ([c] ++ (u ++ v)) := by
    refine braid_trans hw (braid_symm ?_)
    simpa only [List.append_assoc] using huv
  exact ⟨u, v, hur, hv, @cancel_left n [c] w (u ++ v) hx⟩

private theorem vertex_two_factor_aux {n} (z x a b : Word n)
    (ha : Reduced a) (hb : Reduced b) (h : sameBraid n (z ++ x) (a ++ b)) :
    ∃ u v, Reduced u ∧ Reduced v ∧ sameBraid n x (u ++ v) := by
  induction z generalizing a b with
  | nil => exact ⟨a, b, ha, hb, h⟩
  | cons c z ih =>
    obtain ⟨u, v, hu, hv, h⟩ := erase_from_pair ha hb h
    exact ih u v hu hv h

private theorem vertex_two_factor {n} (x : Vertex n) :
    ∃ u v, Reduced u ∧ Reduced v ∧ sameBraid n x.val (u ++ v) := by
  obtain ⟨z, hz⟩ := x.property
  exact vertex_two_factor_aux z _ _ _ (halfTwist_reduced n) (halfTwist_reduced n) hz



private def mirror {n} (a : Generator n) : Generator n :=
  ⟨n-2-a.val, by have := a.isLt; omega⟩

private theorem mirror_left {n} (a : Generator n) : leftPos (mirror a) = (rightPos a).rev := by
  apply Fin.ext
  have ha := a.isLt
  change n-2-a.val = (rightPos a).rev.val
  rw [Fin.val_rev]
  change n-2-a.val = n-(a.val+1+1)
  omega

private theorem mirror_right {n} (a : Generator n) : rightPos (mirror a) = (leftPos a).rev := by
  apply Fin.ext
  have ha := a.isLt
  change n-2-a.val+1 = (leftPos a).rev.val
  rw [Fin.val_rev]
  change n-2-a.val+1 = n-(a.val+1)
  omega

private theorem flip_mirror_comm {n} (a : Generator n) :
    flip (mirror a) * Fin.revPerm = Fin.revPerm * flip a := by
  apply Equiv.ext
  intro x
  change flip (mirror a) x.rev = (flip a x).rev
  by_cases hl : x = leftPos a
  · simp only [hl, flip_left, ← mirror_right, flip_right, mirror_left]
  by_cases hr : x = rightPos a
  · simp only [hr, flip_right, ← mirror_left, flip_left, mirror_right]
  have hl' : x.rev ≠ leftPos (mirror a) := by
    rw [mirror_left]
    exact fun h => hr (Fin.rev_involutive.injective h)
  have hr' : x.rev ≠ rightPos (mirror a) := by
    rw [mirror_right]
    exact fun h => hl (Fin.rev_involutive.injective h)
  rw [flip_ne a hl hr, flip_ne _ hl' hr']

private theorem delta_flip {n} (a : Generator n) :
    sameBraid n (halfTwist n ++ [a]) ([mirror a] ++ halfTwist n) := by
  let p : Equiv.Perm (Fin n) := Fin.revPerm * flip a
  obtain ⟨u, hu, hr⟩ := reduced_word_exists p
  dsimp only [p] at hu
  have h₁ : wordPerm (u ++ [a]) = Fin.revPerm := by
    rw [wordPerm_append, wordPerm_singleton, hu, mul_assoc, flip_sq, mul_one]
  have h₂ : wordPerm (mirror a :: u) = Fin.revPerm := by
    rw [wordPerm_cons, hu, ← mul_assoc, flip_mirror_comm, mul_assoc, flip_sq, mul_one]
  have hdesc : Fin.revPerm (rightPos a) < Fin.revPerm (leftPos a) := Fin.rev_lt_rev.mpr (left_lt_right a)
  have hinv := inv_descend Fin.revPerm a hdesc
  change inversionCount Fin.revPerm = inversionCount p + 1 at hinv
  have hru : Reduced (u ++ [a]) := by
    unfold Reduced at hr ⊢
    simpa only [h₁, List.length_append, List.length_singleton, ← hr, hu] using hinv
  have hrv : Reduced (mirror a :: u) := by
    simpa only [Reduced, h₁, h₂, List.length_append, List.length_singleton, List.length_cons, List.length_nil, Nat.zero_add] using hru
  have hU := reduced_word_unique (halfTwist_reduced n) hrv ((halfTwist_perm n).trans h₂.symm)
  have hV := reduced_word_unique hru (halfTwist_reduced n) (h₁.trans (halfTwist_perm n).symm)
  exact braid_trans (append_right_same [a] hU) (append_left_same [mirror a] hV)

private theorem delta_slide {n} (w : Word n) :
    sameBraid n (halfTwist n ++ w) (w.map mirror ++ halfTwist n) := by
  induction w with
  | nil => simpa only [List.append_nil, List.map_nil, List.nil_append] using braid_refl (halfTwist n)
  | cons a w ih =>
    have hh := append_right_same w (delta_flip a)
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons] using
      braid_trans hh (append_left_same [mirror a] ih)

private theorem vertex_of_pair {n} {u v : Word n} (hu : Reduced u) (hv : Reduced v) :
    ∃ z : Word n, sameBraid n (z ++ (u ++ v)) (halfTwist n ++ halfTwist n) := by
  obtain ⟨s, hs⟩ := reduced_suffix_delta hu
  obtain ⟨t, ht⟩ := reduced_suffix_delta hv
  refine ⟨t.map mirror ++ s, ?_⟩
  have h₁ : sameBraid n (t.map mirror ++ (s ++ u) ++ v) (t.map mirror ++ halfTwist n ++ v) :=
    append_right_same v (append_left_same (t.map mirror) hs)
  have h₂ : sameBraid n (t.map mirror ++ halfTwist n ++ v) ((halfTwist n ++ t) ++ v) :=
    append_right_same v (braid_symm (delta_slide t))
  have h₃ : sameBraid n ((halfTwist n ++ t) ++ v) (halfTwist n ++ halfTwist n) := by
    simpa only [List.append_assoc] using append_left_same (halfTwist n) ht
  simpa only [List.append_assoc] using braid_trans h₁ (braid_trans h₂ h₃)

private def LeftDesc {n} (p : Equiv.Perm (Fin n)) (a : Generator n) : Prop :=
  p.symm (rightPos a) < p.symm (leftPos a)

private abbrev RightDesc {n} (p : Equiv.Perm (Fin n)) (a : Generator n) : Prop :=
  p (rightPos a) < p (leftPos a)

private theorem reduced_cons_iff {n} {a : Generator n} {u : Word n} :
    Reduced (a :: u) ↔ Reduced u ∧ (wordPerm u).symm (leftPos a) < (wordPerm u).symm (rightPos a) := by
  have hrev (w : Word n) : Reduced w ↔ Reduced w.reverse :=
    ⟨reduced_reverse, fun h => by simpa only [List.reverse_reverse] using reduced_reverse h⟩
  rw [hrev (a :: u), List.reverse_cons, reduced_snoc_iff, ← hrev u, wordPerm_reverse, Equiv.Perm.inv_def]

private theorem mul_flip_on_symm {n} (a : Generator n) (p : Equiv.Perm (Fin n)) (x : Fin n) :
    (flip a * p).symm x = p.symm (flip a x) := by
  change p.symm ((flip a).symm x) = _
  rw [flip_symm]

private theorem prefix_atom_iff {n} {u : Word n} (hu : Reduced u) (a : Generator n) :
    Prefix [a] u ↔ LeftDesc (wordPerm u) a := by
  constructor
  · rintro ⟨v, h⟩
    change sameBraid n (a :: v) u at h
    have hv := (reduced_cons_iff.mp ((reduced_braid h).mpr hu)).2
    rw [LeftDesc, ← wordPerm_eq h, wordPerm_cons, mul_flip_on_symm, mul_flip_on_symm,
      flip_left, flip_right]
    exact hv
  · intro hd
    let p := flip a * wordPerm u
    obtain ⟨v, hwp, hv⟩ := reduced_word_exists p
    dsimp only [p] at hwp
    have hv' : Reduced (a :: v) := reduced_cons_iff.mpr ⟨hv, by
      rw [hwp, mul_flip_on_symm, mul_flip_on_symm, flip_left, flip_right]
      exact hd⟩
    refine ⟨v, reduced_word_unique hv' hu ?_⟩
    change wordPerm (a :: v) = wordPerm u
    rw [wordPerm_cons, hwp, ← mul_assoc, flip_sq, one_mul]

private theorem normal_desc_iff {n} {u v : Word n} (hu : Reduced u) (hv : Reduced v) :
    GreatestReducedPrefix (u ++ v) u ↔
      ∀ a : Generator n, LeftDesc (wordPerm v) a → RightDesc (wordPerm u) a := by
  constructor
  · intro h a ha
    unfold RightDesc
    by_contra! hn
    have hlt := lt_of_le_of_ne hn ((wordPerm u).injective.ne (left_lt_right a).ne)
    have hred : Reduced (u ++ [a]) := reduced_snoc_iff.mpr ⟨hu, hlt⟩
    have hp := h.2.2 hred (append_prefix u ((prefix_atom_iff hv a).mpr ha))
    have hl := prefix_length hp
    simp at hl
  · intro h
    obtain ⟨d, hd⟩ := greatest_reduced_prefix (u ++ v)
    obtain ⟨w, hw⟩ := hd.2.2 hu (prefix_append u v)
    have he : sameBraid n u d := by
      cases w with
      | nil => simpa only [List.append_nil] using hw
      | cons a t =>
        have hx := (reduced_braid hw).mpr hd.1
        have hr : Reduced (u ++ [a]) := (reduced_factors (v := t) (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using hx)).1
        have hh := hd.2.1
        obtain ⟨z, hz⟩ := hh
        have hl : sameBraid n (u ++ ((a :: t) ++ z)) (u ++ v) := by
          simpa only [List.append_assoc] using braid_trans (append_right_same z hw) hz
        have hp : Prefix [a] v := ⟨t ++ z, cancel_left u hl⟩
        exact ((reduced_snoc_iff.mp hr).2.asymm (h a ((prefix_atom_iff hv a).mp hp))).elim
    exact ⟨hu, prefix_append _ _, fun hred hp => prefix_trans (hd.2.2 hred hp)
      (prefix_of_same (braid_symm he))⟩

private theorem terminal_at {n i} (x : Vertex n) :
    (∀ y, ¬ delete n i (braidClass n x) y) ↔
      ∀ a : Generator n, Prefix [a] x.val → a.val + 1 = i := by
  constructor
  · intro ht a ha
    by_contra hn
    obtain ⟨w, hw⟩ := ha
    have hv := append_vertex (x := x) (braid_symm hw)
    have hwv := suffix_vertex hv
    have hs : braidClass n x = braidClass n ⟨a :: w, hv⟩ := Quotient.sound (braid_symm hw)
    exact ht _ ⟨_, ⟨w, hwv⟩, a, hs, rfl, hn, rfl⟩
  · intro h y hy
    obtain ⟨w, v, a, hx, _, ha, hw⟩ := hy
    have he : sameBraid n w.val x.val := Quotient.exact hx.symm
    exact ha (h a ⟨v.val, by rw [hw] at he; exact he⟩)

private theorem greedy_prefix_atom {n} {w u : Word n} (h : GreatestReducedPrefix w u) (a : Generator n) :
    Prefix [a] w ↔ LeftDesc (wordPerm u) a := by
  rw [← prefix_atom_iff h.1 a]
  exact ⟨h.2.2 (reduced_atom a), fun h' => prefix_trans h' h.2.1⟩

private def PermPairs (n i : ℕ) :=
  {pq : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) //
    (∀ a : Generator n, LeftDesc pq.1 a → a.val+1 = i) ∧
    (∀ a : Generator n, LeftDesc pq.2 a → RightDesc pq.1 a)}

private noncomputable def liftPerm {n} (p : Equiv.Perm (Fin n)) : Word n := (reduced_word_exists p).choose

private theorem liftPerm_eval {n} (p : Equiv.Perm (Fin n)) : wordPerm (liftPerm p) = p :=
  (reduced_word_exists p).choose_spec.1

private theorem liftPerm_reduced {n} (p : Equiv.Perm (Fin n)) : Reduced (liftPerm p) :=
  (reduced_word_exists p).choose_spec.2

private noncomputable def pairToTerminal {n i} (p : PermPairs n i) : Terminal n i := by
  let u := liftPerm p.val.1
  let v := liftPerm p.val.2
  have hu := liftPerm_reduced p.val.1
  have hv := liftPerm_reduced p.val.2
  have hm : GreatestReducedPrefix (u ++ v) u := (normal_desc_iff hu hv).mpr (by
    simp only [u, v, liftPerm_eval]
    exact p.property.2)
  refine ⟨braidClass n ⟨u ++ v, vertex_of_pair hu hv⟩, (terminal_at _).mpr ?_⟩
  intro a ha
  apply p.property.1 a
  simpa only [u, liftPerm_eval] using (greedy_prefix_atom hm a).mp ha

private theorem pairToTerminal_injective {n i} : Function.Injective (@pairToTerminal n i) := by
  intro p q h
  let u := liftPerm p.val.1
  let v := liftPerm p.val.2
  let x := liftPerm q.val.1
  let y := liftPerm q.val.2
  have hB : sameBraid n (u ++ v) (x ++ y) := Quotient.exact (congrArg Subtype.val h)
  have hP := (normal_desc_iff (liftPerm_reduced p.val.1) (liftPerm_reduced p.val.2)).mpr
    (by simpa only [liftPerm_eval] using p.property.2)
  have hQ := (normal_desc_iff (liftPerm_reduced q.val.1) (liftPerm_reduced q.val.2)).mpr
    (by simpa only [liftPerm_eval] using q.property.2)
  have hux : sameBraid n u x := greedy_eq hB hP hQ
  have hvy : sameBraid n v y := cancel_left x (braid_trans (append_right_same v (braid_symm hux)) hB)
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · simpa only [u, x, liftPerm_eval] using wordPerm_eq hux
  · simpa only [v, y, liftPerm_eval] using wordPerm_eq hvy

private theorem pairToTerminal_surjective {n i} : Function.Surjective (@pairToTerminal n i) := by
  rintro ⟨c, hc⟩
  induction c using Quotient.inductionOn with
  | _ w =>
    change ∀ y, ¬ delete n i (braidClass n w) y at hc
    have hterm := (terminal_at w).mp hc
    obtain ⟨a,b,ha,hb,hw⟩ := vertex_two_factor w
    obtain ⟨u,v,hd,hv,huv⟩ := greedy_two_factor ha hb
    have hu := hd.1
    have hh := braid_trans huv (braid_symm hw)
    have hd' : GreatestReducedPrefix (u ++ v) u := by
      exact ⟨hu, prefix_append u v, fun hred hp => hd.2.2 hred (prefix_trans hp (prefix_of_same huv))⟩
    have hL : ∀ a : Generator n, LeftDesc (wordPerm u) a → a.val + 1 = i := fun a h =>
      hterm a (prefix_trans ((greedy_prefix_atom hd' a).mpr h) (prefix_of_same hh))
    have hR := (normal_desc_iff hu hv).mp hd'
    let p : PermPairs n i := ⟨(wordPerm u, wordPerm v), hL, hR⟩
    refine ⟨p, Subtype.ext (Quotient.sound ?_)⟩
    have uEq := reduced_word_unique (liftPerm_reduced (wordPerm u)) hu (liftPerm_eval (wordPerm u))
    have vEq := reduced_word_unique (liftPerm_reduced (wordPerm v)) hv (liftPerm_eval (wordPerm v))
    exact braid_trans (append_right_same _ uEq) (braid_trans (append_left_same _ vEq) hh)

noncomputable def componentAsPermPairs (n i : ℕ) : Component n i ≃ PermPairs n i :=
  (componentAsTerminal n i).trans (Equiv.ofBijective pairToTerminal
    ⟨pairToTerminal_injective, pairToTerminal_surjective⟩).symm



/-! ## Splitting a permutation at a fixed position -/

private abbrev Chosen (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

private def frontIso {a b} (s : Chosen (a+b) a) : Fin a ≃o ↥s.val :=
  s.val.orderIsoOfFin s.property

private def backIso {a b} (s : Chosen (a+b) a) : Fin b ≃o ↥s.valᶜ :=
  s.valᶜ.orderIsoOfFin (by simp [Finset.card_compl, s.property])

private def complEquiv {n k} (s : Chosen n k) : ↥s.valᶜ ≃ {x // x ∉ s.val} where
  toFun x := ⟨x.val, Finset.mem_compl.mp x.property⟩
  invFun x := ⟨x.val, Finset.mem_compl.mpr x.property⟩
  left_inv x := rfl
  right_inv x := rfl

private def splitAssemble {a b} (s : Chosen (a+b) a)
    (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a+b)) :=
  finSumFinEquiv.symm.trans ((p.trans (frontIso s).toEquiv).sumCongr
    ((q.trans (backIso s).toEquiv).trans (complEquiv s))) |>.trans (Equiv.sumCompl (· ∈ s.val))

private theorem assemble_front {a b} (s : Chosen (a+b) a)
    (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (j : Fin a) :
    splitAssemble s p q (Fin.castAdd b j) = (frontIso s (p j)).val := by
  simp [splitAssemble, Equiv.sumCompl]

private theorem assemble_back {a b} (s : Chosen (a+b) a)
    (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) (j : Fin b) :
    splitAssemble s p q (Fin.natAdd a j) = (backIso s (q j)).val := by
  simp [splitAssemble, Equiv.sumCompl, complEquiv]

private theorem front_range {a b} (s : Chosen (a+b) a)
    (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin b)) :
    Finset.univ.image (fun j => splitAssemble s p q (Fin.castAdd b j)) = s.val := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, assemble_front]
  constructor
  · rintro ⟨j,rfl⟩
    exact (frontIso s (p j)).property
  · intro h
    refine ⟨p.symm ((frontIso s).symm ⟨x,h⟩), ?_⟩
    simp

private theorem permAssemble_bijective (a b : ℕ) : Function.Bijective
    (fun x : Σ s : Chosen (a+b) a, Equiv.Perm (Fin a) × Equiv.Perm (Fin b) =>
      splitAssemble x.1 x.2.1 x.2.2) := by
  constructor
  · rintro ⟨s,p,q⟩ ⟨s',p',q'⟩ h
    change splitAssemble s p q = splitAssemble s' p' q' at h
    have hs : s = s' := Subtype.ext (by rw [← front_range s p q, ← front_range s' p' q', h])
    subst s'
    have hp : p = p' := by
      apply Equiv.ext
      intro j
      apply (frontIso s).injective
      apply Subtype.ext
      have hh := Equiv.congr_fun h (Fin.castAdd b j)
      simpa only [assemble_front] using hh
    have hq : q = q' := by
      apply Equiv.ext
      intro j
      apply (backIso s).injective
      apply Subtype.ext
      have hh := Equiv.congr_fun h (Fin.natAdd a j)
      simpa only [assemble_back] using hh
    rw [hp,hq]
  · intro p
    let s₀ : Finset (Fin (a+b)) := Finset.univ.image (fun j : Fin a => p (Fin.castAdd b j))
    have injF : Function.Injective (fun j : Fin a => p (Fin.castAdd b j)) :=
      p.injective.comp (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (a+b) → ℕ) h))
    have injB : Function.Injective (fun j : Fin b => p (Fin.natAdd a j)) :=
      p.injective.comp (fun _ _ h => Fin.ext (by
        have hh := congrArg Fin.val h
        simp only [Fin.val_natAdd] at hh
        omega))
    have hs : s₀.card = a := by
      rw [Finset.card_image_of_injective _ injF]
      simp
    let s : Chosen (a+b) a := ⟨s₀, hs⟩
    have hF (j : Fin a) : p (Fin.castAdd b j) ∈ s.val :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hB (j : Fin b) : p (Fin.natAdd a j) ∈ s.valᶜ := by
      rw [Finset.mem_compl]
      rintro h
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
      have hh := congrArg Fin.val (p.injective hk)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
      have := k.isLt
      omega
    let f := fun j : Fin a => (frontIso s).symm ⟨p (Fin.castAdd b j), hF j⟩
    let g := fun j : Fin b => (backIso s).symm ⟨p (Fin.natAdd a j), hB j⟩
    have hf : Function.Injective f := fun _ _ h => injF (congrArg Subtype.val ((frontIso s).symm.injective h))
    have hg : Function.Injective g := fun _ _ h => injB (congrArg Subtype.val ((backIso s).symm.injective h))
    let p₁ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,rfl⟩)
    let p₂ := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg,rfl⟩)
    refine ⟨⟨s,p₁,p₂⟩, Equiv.ext (fun j => ?_)⟩
    refine Fin.addCases (m := a) (n := b) (motive := fun j => splitAssemble s p₁ p₂ j = p j) ?_ ?_ j
    · intro i
      rw [assemble_front]
      simp [p₁, f]
    · intro i
      rw [assemble_back]
      simp [p₂, g]

private abbrev Color (K : Type) (n : ℕ) := Fin n → K

private def colorsSplit {K : Type} (a b : ℕ) : Color K a × Color K b ≃ Color K (a+b) where
  toFun r := Fin.addCases r.1 r.2
  invFun f := (fun i => f (Fin.castAdd b i), fun j => f (Fin.natAdd a j))
  left_inv r := by apply Prod.ext <;> funext i <;> simp
  right_inv f := by
    funext i
    refine Fin.addCases (m := a) (n := b)
      (motive := fun i => Fin.addCases (fun j => f (Fin.castAdd b j)) (fun j => f (Fin.natAdd a j)) i = f i)
      (fun j => by simp) (fun j => by simp) i

private abbrev Configuration (K : Type) (n : ℕ) := Equiv.Perm (Fin n) × Color K n

private noncomputable def configurationSplit {K : Type} (a b : ℕ) :
    (Σ _ : Chosen (a+b) a, Configuration K a × Configuration K b) ≃ Configuration K (a+b) :=
  Equiv.ofBijective (fun r => (splitAssemble r.1 r.2.1.1 r.2.2.1, colorsSplit a b (r.2.1.2, r.2.2.2))) (by
    constructor
    · rintro ⟨s, ⟨p,c⟩, ⟨q,d⟩⟩ ⟨s',⟨p',c'⟩,⟨q',d'⟩⟩ h
      have h₁ := (permAssemble_bijective a b).1 (a₁ := ⟨s,p,q⟩) (a₂ := ⟨s',p',q'⟩) (congrArg Prod.fst h)
      have h₂ := (colorsSplit (K := K) a b).injective (congrArg Prod.snd h)
      have hs : s = s' := congrArg Sigma.fst h₁
      subst s'
      have hpq : (p,q) = (p',q') := (Sigma.mk.inj_iff.mp h₁).2.eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
      rfl
    · rintro ⟨p,c⟩
      obtain ⟨⟨s,p₁,p₂⟩,hp⟩ := (permAssemble_bijective a b).2 p
      obtain ⟨⟨c₁,c₂⟩,hc⟩ := (colorsSplit (K := K) a b).surjective c
      exact ⟨⟨s,⟨p₁,c₁⟩,⟨p₂,c₂⟩⟩, Prod.ext hp hc⟩)

private noncomputable def oneLine {K : Type} {n : ℕ} (r : Configuration K n) : List (Fin n × K) :=
  List.ofFn (fun j => (r.1 j, r.2 j))

private theorem oneLine_assemble {K : Type} {a b : ℕ}
    (r : Σ _ : Chosen (a+b) a, Configuration K a × Configuration K b) :
    oneLine (configurationSplit a b r) =
      ((oneLine r.2.1).map (fun x => ((frontIso r.1 x.1).val, x.2))) ++
        ((oneLine r.2.2).map (fun x => ((backIso r.1 x.1).val, x.2))) := by
  unfold oneLine
  rw [List.ofFn_add, List.map_ofFn, List.map_ofFn]
  congr 1 <;> congr 1 <;> funext j <;> apply Prod.ext
  · exact assemble_front _ _ _ _
  · change Fin.addCases (motive := fun _ => K) r.2.1.2 r.2.2.2 (Fin.castAdd b j) = _
    simp
  · exact assemble_back _ _ _ _
  · change Fin.addCases (motive := fun _ => K) r.2.1.2 r.2.2.2 (Fin.natAdd a j) = _
    simp



/-! ## The weighted recurrence -/

private def edgeProduct {R A : Type} [Monoid R] (w : A → A → R) : List A → R
  | a :: b :: l => w a b * edgeProduct w (b :: l)
  | _ => 1

private theorem edgeProduct_map {R A B : Type} [Monoid R] (w : B → B → R)
    (f : A → B) (l : List A) : edgeProduct w (l.map f) = edgeProduct (fun a b => w (f a) (f b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change w (f a) (f b) * edgeProduct w ((b :: l).map f) =
        w (f a) (f b) * edgeProduct (fun a b => w (f a) (f b)) (b :: l)
      rw [ih]

private theorem edgeProduct_take_succ {R A : Type} [Monoid R] (w : A → A → R)
    (a b : A) (l : List A) (k : ℕ) :
    edgeProduct w ((a :: b :: l).take (k+1+1)) = w a b * edgeProduct w ((b :: l).take (k+1)) := rfl

private theorem edge_telescope {R A : Type} [CommSemiring R] (w : A → A → R) (l : List A) (hl : l ≠ []) :
    edgeProduct (fun a b => 1 + w a b) l = ∑ k ∈ Finset.range l.length,
      edgeProduct w (l.take (k+1)) * edgeProduct (fun a b => 1 + w a b) (l.drop (k+1)) := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a l ih =>
    cases l with
    | nil => simp [edgeProduct]
    | cons b l =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [edgeProduct_take_succ, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, edgeProduct, one_mul]
      conv_rhs => lhs; enter [2,k]; rw [mul_assoc]
      have hh := ih (by simp)
      simp only [List.take_succ_cons, List.drop_succ_cons] at hh
      rw [← Finset.mul_sum, ← hh]
      ring

private def labelWeight {R K : Type} [CommSemiring R] (v : K → R) (w : Bool → K → K → R)
    {n : ℕ} (l : List (Fin n × K)) : R :=
  (l.map (fun x => v x.2)).prod * edgeProduct (fun a b => w (decide (b.1 < a.1)) a.2 b.2) l

private theorem labelWeight_map {R K : Type} [CommSemiring R] (v : K → R) (w : Bool → K → K → R)
    {n m : ℕ} {f : Fin n → Fin m} (hf : StrictMono f) (l : List (Fin n × K)) :
    labelWeight v w (l.map (fun x => (f x.1, x.2))) = labelWeight v w l := by
  simp only [labelWeight, List.map_map, Function.comp_def, edgeProduct_map]
  have h (a b : Fin n) : decide (f a < f b) = decide (a < b) := by simp only [hf.lt_iff_lt]
  simp only [h]

private noncomputable def weighted {R K : Type} [CommSemiring R] [Fintype K] (v : K → R)
    (w : Bool → K → K → R) (n : ℕ) : R := ∑ r : Configuration K n, labelWeight v w (oneLine r)

private theorem weight_telescope {R K : Type} [CommSemiring R] (v : K → R) (w : Bool → K → K → R)
    {n : ℕ} (l : List (Fin n × K)) (hl : l ≠ []) :
    labelWeight v (fun b x y => 1 + w b x y) l = ∑ k ∈ Finset.range l.length,
      labelWeight v w (l.take (k+1)) * labelWeight v (fun b x y => 1 + w b x y) (l.drop (k+1)) := by
  unfold labelWeight
  rw [edge_telescope _ l hl, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he : (l.map (fun x => v x.2)).prod =
      ((l.take (k+1)).map (fun x => v x.2)).prod * ((l.drop (k+1)).map (fun x => v x.2)).prod := by
    conv_lhs => rw [← List.take_append_drop (k+1) l]
    simp
  rw [he]
  ring

private theorem weighted_split_add {R K : Type} [CommSemiring R] [Fintype K] (v : K → R)
    (w u : Bool → K → K → R) (a b : ℕ) :
    ∑ r : Configuration K (a+b), labelWeight v w ((oneLine r).take a) *
        labelWeight v u ((oneLine r).drop a) = ((a+b).choose a : R) * weighted v w a * weighted v u b := by
  rw [← Equiv.sum_comp (configurationSplit a b)]
  have hp (r : Σ _ : Chosen (a+b) a, Configuration K a × Configuration K b) :
      labelWeight v w ((oneLine (configurationSplit a b r)).take a) *
        labelWeight v u ((oneLine (configurationSplit a b r)).drop a) =
      labelWeight v w (oneLine r.2.1) * labelWeight v u (oneLine r.2.2) := by
    rw [oneLine_assemble]
    have h₁ : ((oneLine r.2.1).map (fun x => ((frontIso r.1 x.1).val, x.2))).length = a := by
      simp [oneLine]
    let pre := (oneLine r.2.1).map (fun x => ((frontIso r.1 x.1).val, x.2))
    let post := (oneLine r.2.2).map (fun x => ((backIso r.1 x.1).val, x.2))
    change pre.length = a at h₁
    have ht := List.take_left (l₁ := pre) (l₂ := post)
    have hd := List.drop_left (l₁ := pre) (l₂ := post)
    rw [h₁] at ht hd
    change labelWeight v w ((pre ++ post).take a) * labelWeight v u ((pre ++ post).drop a) = _
    rw [ht, hd]
    dsimp only [pre, post]
    exact congrArg₂ (· * ·)
      (labelWeight_map v w (f := fun x => (frontIso r.1 x).val) (frontIso r.1).strictMono (oneLine r.2.1))
      (labelWeight_map v u (f := fun x => (backIso r.1 x).val) (backIso r.1).strictMono (oneLine r.2.2))
  simp only [hp, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]
  unfold weighted
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  ring

private theorem weighted_split {R K : Type} [CommSemiring R] [Fintype K] (v : K → R)
    (w u : Bool → K → K → R) {n a : ℕ} (ha : a ≤ n) :
    ∑ r : Configuration K n, labelWeight v w ((oneLine r).take a) * labelWeight v u ((oneLine r).drop a) =
      (n.choose a : R) * weighted v w a * weighted v u (n-a) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  simpa only [Nat.add_sub_cancel_left] using weighted_split_add v w u a b

private theorem weighted_recurrence {R K : Type} [CommSemiring R] [Fintype K] (v : K → R)
    (w : Bool → K → K → R) {n : ℕ} (hn : 0 < n) :
    weighted v (fun b x y => 1 + w b x y) n = ∑ k ∈ Finset.range n,
      (n.choose (k+1) : R) * weighted v w (k+1) * weighted v (fun b x y => 1 + w b x y) (n-(k+1)) := by
  unfold weighted at ⊢
  have h (r : Configuration K n) := weight_telescope v w (oneLine r) (fun h => by
    have hl := congrArg List.length h
    simp only [oneLine, List.length_ofFn, List.length_nil] at hl
    omega)
  have hl (r : Configuration K n) : (oneLine r).length = n := List.length_ofFn
  simp only [hl] at h
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  exact weighted_split v w _ (by have := Finset.mem_range.mp hk; omega)



/-! ## Binomial convolution of the weighted counts -/

private abbrev Coeff := Polynomial ℚ
private abbrev Series := PowerSeries Coeff

private noncomputable def binomConvolution (f g : ℕ → Coeff) (n : ℕ) : Coeff :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : Coeff) * f k * g (n-k)

private noncomputable def egf (f : ℕ → Coeff) : Series :=
  PowerSeries.mk fun n => Polynomial.C ((n.factorial : ℚ)⁻¹) * f n

private theorem egf_apply (f : ℕ → Coeff) (n : ℕ) :
    PowerSeries.coeff n (egf f) = Polynomial.C ((n.factorial : ℚ)⁻¹) * f n :=
  PowerSeries.coeff_mk _ _

private theorem egf_injective : Function.Injective egf := by
  intro f g he
  funext n
  have h := congrArg (PowerSeries.coeff (R := Coeff) n) he
  simp only [egf_apply] at h
  apply mul_left_cancel₀ _ h
  exact fun h => (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)) (Polynomial.C_eq_zero.mp h)

private theorem fact_inv_choose {n k : ℕ} (hk : k ≤ n) :
    ((n.factorial : ℚ)⁻¹) * (n.choose k : ℚ) = ((k.factorial : ℚ)⁻¹) * (((n-k).factorial : ℚ)⁻¹) := by
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hk' : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hnk : ((n-k).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
  field_simp
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private theorem egf_conv (f g : ℕ → Coeff) : egf (binomConvolution f g) = egf f * egf g := by
  apply PowerSeries.ext
  intro n
  rw [egf_apply, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (egf f) * PowerSeries.coeff j (egf g)) n]
  simp only [binomConvolution, Finset.mul_sum, egf_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hh := congrArg Polynomial.C (fact_inv_choose (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  simp only [map_mul, map_natCast] at hh
  linear_combination (f k * g (n-k)) * hh

private theorem egf_sub' (f g : ℕ → Coeff) : egf (fun n => f n - g n) = egf f - egf g := by
  apply PowerSeries.ext
  intro n
  simp [egf_apply, mul_sub]

private theorem egf_smul (c : Coeff) (f : ℕ → Coeff) :
    egf (fun n => c * f n) = PowerSeries.C c * egf f := by
  apply PowerSeries.ext
  intro n
  simp only [egf_apply, PowerSeries.coeff_C_mul]
  ring

private noncomputable def unitSeq (n : ℕ) : Coeff := if n = 0 then 1 else 0

private theorem egf_unit : egf unitSeq = 1 := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [egf_apply, PowerSeries.coeff_one, unitSeq]

private noncomputable def ePower (x : Coeff) : Series := egf (fun n => x ^ n)

private theorem ePower_mul (x y : Coeff) : ePower x * ePower y = ePower (x+y) := by
  rw [ePower, ePower, ← egf_conv, ePower]
  congr 1
  funext n
  rw [binomConvolution, add_pow]
  exact Finset.sum_congr rfl (fun k _ => by ring)

private theorem ePower_zero : ePower 0 = 1 := by
  rw [← egf_unit]
  unfold ePower
  apply congrArg egf
  funext n
  cases n <;> simp [unitSeq]

private noncomputable def qSeq (n : ℕ) : Coeff := (-1)^n * ∑ j ∈ Finset.range (n+1), (Polynomial.X : Coeff)^j

private noncomputable def dSeq (n : ℕ) : Coeff := if n = 0 then 1 else -((Polynomial.X : Coeff)-1)^(n-1)

private theorem q_geometric (n : ℕ) : (1-(Polynomial.X : Coeff)) * qSeq n = (-1)^n - (Polynomial.X : Coeff) * (-(Polynomial.X : Coeff))^n := by
  rw [qSeq, neg_pow]
  calc
    _ = (-1)^n * (-( (∑ j ∈ Finset.range (n+1), (Polynomial.X : Coeff)^j) * ((Polynomial.X : Coeff)-1))) := by ring
    _ = _ := by rw [geom_sum_mul, pow_succ]; ring

private theorem d_geometric (n : ℕ) : (1-(Polynomial.X : Coeff)) * dSeq n = ((Polynomial.X : Coeff)-1)^n - (Polynomial.X : Coeff) * unitSeq n := by
  cases n with
  | zero => simp [dSeq, unitSeq]
  | succ n =>
    simp [dSeq, unitSeq, pow_succ]
    ring

private theorem q_egf : PowerSeries.C (1-(Polynomial.X : Coeff)) * egf qSeq = ePower (-1) - PowerSeries.C (Polynomial.X : Coeff) * ePower (-(Polynomial.X : Coeff)) := by
  rw [← egf_smul, ePower, ePower, ← egf_smul, ← egf_sub']
  exact congrArg egf (funext q_geometric)

private theorem d_egf : PowerSeries.C (1-(Polynomial.X : Coeff)) * egf dSeq = ePower ((Polynomial.X : Coeff)-1) - PowerSeries.C (Polynomial.X : Coeff) := by
  rw [← egf_smul, ← mul_one (PowerSeries.C (Polynomial.X : Coeff) : Series), ← egf_unit, ← egf_smul, ePower, ← egf_sub']
  exact congrArg egf (funext d_geometric)

private theorem ePower_q : egf qSeq * ePower (Polynomial.X : Coeff) = egf dSeq := by
  have hn : (PowerSeries.C (1-(Polynomial.X : Coeff)) : Series) ≠ 0 := by
    intro h
    have h' : (1-(Polynomial.X : Coeff)) = 0 := PowerSeries.C_injective (by simpa using h)
    have hc := congrArg (fun p : Coeff => p.coeff 1) h'
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_one] at hc
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, q_egf, sub_mul, mul_assoc, ePower_mul, ePower_mul, neg_add_cancel, ePower_zero,
    mul_one, add_comm (-1 : Coeff) (Polynomial.X : Coeff), ← sub_eq_add_neg, d_egf]

private noncomputable def shiftEuler (e : ℕ → Coeff) (n : ℕ) : Coeff := if n = 0 then 1 else (Polynomial.X : Coeff) * e n

private theorem shift_egf {e : ℕ → Coeff} (h0 : e 0 = 1) :
    egf (shiftEuler e) = PowerSeries.C (1-(Polynomial.X : Coeff)) + PowerSeries.C (Polynomial.X : Coeff) * egf e := by
  apply PowerSeries.ext
  intro n
  by_cases h : n = 0
  · subst n
    simp only [map_add, egf_apply, shiftEuler, h0, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
      if_true, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul]
    simp [Polynomial.C_1]
  · simp only [map_add, egf_apply, shiftEuler, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
      if_neg h, zero_add]
    ring

private theorem euler_binomial_transform {b e : ℕ → Coeff} (he0 : e 0 = 1)
    (hb : binomConvolution qSeq b = unitSeq) (he : binomConvolution dSeq e = unitSeq) :
    b = binomConvolution (shiftEuler e) (fun _ => 1) := by
  have hBQ : egf qSeq * egf b = 1 := by rw [← egf_conv, hb, egf_unit]
  have hED : egf dSeq * egf e = 1 := by rw [← egf_conv, he, egf_unit]
  have h₁ : egf b = ePower (Polynomial.X : Coeff) * egf e := by
    calc
      _ = (egf qSeq * (ePower (Polynomial.X : Coeff) * egf e)) * egf b := by
        rw [← mul_assoc, ePower_q, hED, one_mul]
      _ = _ := by rw [mul_comm (egf qSeq), mul_assoc, hBQ, mul_one]
  have h₂ : egf (shiftEuler e) = ePower ((Polynomial.X : Coeff)-1) * egf e := by
    calc
      _ = PowerSeries.C (1-(Polynomial.X : Coeff)) + PowerSeries.C (Polynomial.X : Coeff) * egf e := shift_egf he0
      _ = (PowerSeries.C (1-(Polynomial.X : Coeff)) * egf dSeq + PowerSeries.C (Polynomial.X : Coeff)) * egf e := by
        rw [add_mul, mul_assoc, hED, mul_one]
      _ = _ := by rw [d_egf, sub_add_cancel]
  apply egf_injective
  rw [egf_conv, h₁, h₂]
  have hOne : egf (fun _ => 1) = ePower 1 := congrArg egf (funext (fun n => (one_pow n).symm))
  rw [hOne]
  rw [mul_comm (ePower ((Polynomial.X : Coeff)-1)) (egf e), mul_assoc, ePower_mul, sub_add_cancel, mul_comm]



/-! ## The Eulerian and two-color specializations -/

private theorem edgeProduct_ofFn {R A : Type} [CommMonoid R] (w : A → A → R)
    {n : ℕ} (f : Fin n → A) :
    edgeProduct w (List.ofFn f) = ∏ a : Generator n, w (f (leftPos a)) (f (rightPos a)) := by
  induction n with
  | zero =>
    change edgeProduct w (List.ofFn f) = ∏ a : Fin 0, _
    simp [edgeProduct]
  | succ n ih =>
    cases n with
    | zero =>
      change edgeProduct w (List.ofFn f) = ∏ a : Fin 0, _
      simp [edgeProduct, List.ofFn_succ]
    | succ n =>
      change edgeProduct w (List.ofFn f) = ∏ a : Fin (n+1), _
      rw [Fin.prod_univ_succ, List.ofFn_succ]
      have he : edgeProduct w (f 0 :: List.ofFn (fun i => f i.succ)) =
          w (f 0) (f (Fin.succ 0)) * edgeProduct w (List.ofFn (fun i => f i.succ)) := by
        rw [List.ofFn_succ (f := fun i : Fin (n+1) => f i.succ)]
        rfl
      rw [he, ih]
      rfl

private theorem adjacent_pairs_ofFn (n : ℕ) :
    (List.finRange n).zip ((List.finRange n).drop 1) =
      List.ofFn (fun a : Generator n => (leftPos a, rightPos a)) := by
  apply List.ext_getElem
  · simp [List.length_zip]
  · intro j hj hk
    rw [List.getElem_zip, List.getElem_drop, List.getElem_finRange, List.getElem_finRange, List.getElem_ofFn]
    exact Prod.ext (Fin.ext rfl) (Fin.ext (Nat.add_comm _ _))

private theorem descent_eq_filter {n} (p : Equiv.Perm (Fin n)) :
    descentCount p = (Finset.univ.filter (RightDesc p)).card := by
  unfold descentCount
  rw [adjacent_pairs_ofFn, List.countP_eq_length_filter]
  have hl : List.ofFn (fun a : Generator n => (leftPos a, rightPos a)) =
      (List.finRange (n-1)).map (fun a => (leftPos a, rightPos a)) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
    rfl
  rw [hl, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  congr 1
  ext a
  simp [RightDesc, Function.comp_def]

private theorem anti_iff_adjacent {n} {A : Type} [Preorder A] (p : Fin n → A) :
    StrictAnti p ↔ ∀ a : Generator n, p (rightPos a) < p (leftPos a) := by
  cases n with
  | zero => exact ⟨fun _ a => a.elim0, fun _ a => a.elim0⟩
  | succ n =>
    rw [Fin.strictAnti_iff_succ_lt]
    exact Iff.rfl

private theorem antitone_iff_adjacent {n} {A : Type} [Preorder A] (p : Fin n → A) :
    Antitone p ↔ ∀ a : Generator n, p (rightPos a) ≤ p (leftPos a) := by
  cases n with
  | zero => exact ⟨fun _ a => a.elim0, fun _ a => a.elim0⟩
  | succ n =>
    rw [Fin.antitone_iff_succ_le]
    exact Iff.rfl

private theorem antitone_perm_rev {n} (p : Equiv.Perm (Fin n)) (hp : StrictAnti p) : p = Fin.revPerm := by
  have hm : StrictMono ((Fin.revPerm : Equiv.Perm (Fin n)) * p) := by
    intro x y h
    change (p x).rev < (p y).rev
    exact Fin.rev_lt_rev.mpr (hp h)
  have h := congrArg (fun q : Equiv.Perm (Fin n) => Fin.revPerm * q) (mono_perm_one _ hm)
  simpa only [← mul_assoc, rev_sq, one_mul, mul_one] using h

private theorem prod_ite_one {R A : Type} [CommMonoid R] [Fintype A] (P : A → Prop)
    [DecidablePred P] (v : R) : (∏ a, if P a then v else 1) = v ^ (Finset.univ.filter P).card := by
  rw [← Finset.prod_filter]
  simp

private theorem prod_ite_zero {R A : Type} [CommMonoidWithZero R] [Fintype A] (P : A → Prop)
    [DecidablePred P] (v : R) : (∏ a, if P a then v else 0) = if ∀ a, P a then v ^ Fintype.card A else 0 := by
  split
  next h => simp [h]
  next h =>
    push Not at h
    obtain ⟨a, ha⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

private noncomputable def eVert (_ : Unit) : Coeff := 1
private noncomputable def eEdge (desc : Bool) (_ _ : Unit) : Coeff := if desc then (Polynomial.X : Coeff)-1 else 0
private noncomputable def cVert (c : Bool) : Coeff := if c then (Polynomial.X : Coeff) else 1
private noncomputable def cEdge (desc x y : Bool) : Coeff := if desc && !( !x && y) then -1 else 0

private noncomputable def ePoly (n : ℕ) : Coeff := ∑ p : Equiv.Perm (Fin n), (Polynomial.X : Coeff)^(descentCount p)

private def trueCount {n} (c : Color Bool n) : ℕ := (Finset.univ.filter fun j => c j = true).card

private def ColorGood {n} (r : Configuration Bool n) : Prop :=
  ∀ a : Generator n, RightDesc r.1 a → r.2 (leftPos a) = false ∧ r.2 (rightPos a) = true

private instance {n} (r : Configuration Bool n) : Decidable (ColorGood r) := by
  unfold ColorGood RightDesc
  infer_instance

private noncomputable def bPoly (n : ℕ) : Coeff :=
  ∑ r : Configuration Bool n, if ColorGood r then (Polynomial.X : Coeff)^(trueCount r.2) else 0

private theorem labelWeight_product {R K : Type} [CommSemiring R] (v : K → R)
    (w : Bool → K → K → R) {n} (r : Configuration K n) :
    labelWeight v w (oneLine r) =
      (∏ j, v (r.2 j)) * ∏ a : Generator n, w (decide (RightDesc r.1 a)) (r.2 (leftPos a)) (r.2 (rightPos a)) := by
  simp only [labelWeight, oneLine, List.map_ofFn, List.prod_ofFn, edgeProduct_ofFn, RightDesc, Function.comp_def]

private theorem ePoly_weighted (n : ℕ) : weighted eVert (fun d x y => 1 + eEdge d x y) n = ePoly n := by
  classical
  unfold weighted ePoly
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, labelWeight_product, eVert, Finset.prod_const_one, one_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [descent_eq_filter, ← prod_ite_one]
  apply Finset.prod_congr rfl
  intro a _
  by_cases h : RightDesc p a <;> simp [h, eEdge]

private theorem eBlock_weighted (n : ℕ) : weighted eVert eEdge n = ((Polynomial.X : Coeff)-1)^(n-1) := by
  classical
  unfold weighted
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, labelWeight_product, eVert, Finset.prod_const_one, one_mul]
  have h (p : Equiv.Perm (Fin n)) :
      (∏ a : Generator n, eEdge (decide (RightDesc p a)) (default : Unit) default) =
        if p = Fin.revPerm then ((Polynomial.X : Coeff)-1)^(n-1) else 0 := by
    simp only [eEdge, decide_eq_true_eq]
    rw [prod_ite_zero, Fintype.card_fin]
    have hh : (∀ a, RightDesc p a) ↔ p = Fin.revPerm :=
      ⟨fun h => antitone_perm_rev _ ((anti_iff_adjacent _).mpr h), fun h _ => h ▸ Fin.rev_lt_rev.mpr (left_lt_right _)⟩
    simp only [hh]
  simp [h]

private theorem conditional_edge (d x y : Bool) : 1 + cEdge d x y =
    if d = true → x = false ∧ y = true then 1 else 0 := by
  cases d <;> cases x <;> cases y <;> simp [cEdge]

private theorem weighted_bPoly (n : ℕ) : weighted cVert (fun d x y => 1 + cEdge d x y) n = bPoly n := by
  classical
  unfold weighted bPoly
  apply Finset.sum_congr rfl
  intro r _
  simp only [labelWeight_product, conditional_edge, decide_eq_true_eq, cVert, prod_ite_one]
  rw [prod_ite_zero]
  by_cases h : ColorGood r <;> simp [h, ColorGood, trueCount]

private theorem trueCount_initial {n k} (hk : k ≤ n) :
    trueCount (fun j : Fin n => decide (j.val < k)) = k := by
  unfold trueCount
  rw [show (Finset.univ.filter (fun j : Fin n => decide (j.val < k) = true)) =
      Finset.univ.map (Fin.castLEEmb hk) by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨j.val,h⟩, Fin.ext rfl⟩
    · rintro ⟨k,h⟩
      have hh := congrArg (Fin.val : Fin n → ℕ) h
      change k.val = j.val at hh
      exact hh ▸ k.isLt]
  simp

private def antitoneColor {n} (k : Fin (n+1)) : {c : Color Bool n // Antitone c} :=
  ⟨fun i => decide (i.val < k.val), fun i j hij => by
    have hl : i.val ≤ j.val := hij
    by_cases h : j.val < k.val
    · simp [h, lt_of_le_of_lt hl h]
    · simp [h]⟩

private theorem antitoneColor_bijective (n : ℕ) : Function.Bijective (@antitoneColor n) := by
  constructor
  · intro a b h
    have hC : trueCount (antitoneColor a).val = trueCount (antitoneColor b).val := congrArg (trueCount ∘ Subtype.val) h
    exact Fin.ext ((trueCount_initial (show a.val ≤ n by have := a.isLt; omega)).symm.trans
      (hC.trans (trueCount_initial (show b.val ≤ n by have := b.isLt; omega))))
  · rintro ⟨c,hc⟩
    classical
    let S := Finset.univ.filter fun j : Fin n => c j = false
    by_cases hs : S.Nonempty
    · let k := S.min' hs
      have hk : c k = false := (Finset.mem_filter.mp (Finset.min'_mem S hs)).2
      refine ⟨k.castSucc, Subtype.ext (funext fun j => ?_)⟩
      change decide (j.val < k.val) = c j
      by_cases h : j < k
      · have htf : c j ≠ false := by
          intro hj
          exact (not_le_of_gt h) (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
        cases hcj : c j <;> simp [h, hcj] at htf ⊢
      · have hh := hc (le_of_not_gt h)
        rw [hk] at hh
        have hF : c j = false := by
          cases hcj : c j with
          | false => rfl
          | true => rw [hcj] at hh; exact ((by decide : ¬ true ≤ false) hh).elim
        simp [h, hF]
    · refine ⟨Fin.last n, Subtype.ext (funext fun j => ?_)⟩
      have htf : c j ≠ false := fun h => hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      change decide (j.val < n) = c j
      cases hcj : c j <;> simp [j.isLt, hcj] at htf ⊢

private theorem colorCondition (d x y : Bool) : (d && !( !x && y)) = true ↔ d = true ∧ y ≤ x := by
  cases d <;> cases x <;> cases y <;> decide

private theorem cBlock_weighted (n : ℕ) :
    weighted cVert cEdge n = (-1)^(n-1) * ∑ k ∈ Finset.range (n+1), (Polynomial.X : Coeff)^k := by
  classical
  unfold weighted
  simp only [Fintype.sum_prod_type, labelWeight_product, cVert, prod_ite_one]
  have h (p : Equiv.Perm (Fin n)) (c : Color Bool n) :
      (∏ a : Generator n, cEdge (decide (RightDesc p a)) (c (leftPos a)) (c (rightPos a))) =
        if p = Fin.revPerm ∧ Antitone c then (-1)^(n-1) else 0 := by
    simp only [cEdge, colorCondition, decide_eq_true_eq]
    rw [prod_ite_zero, Fintype.card_fin]
    have he : (∀ a : Generator n, RightDesc p a ∧ c (rightPos a) ≤ c (leftPos a)) ↔ p = Fin.revPerm ∧ Antitone c := by
      rw [forall_and, ← antitone_iff_adjacent]
      exact and_congr_left' ⟨fun h => antitone_perm_rev _ ((anti_iff_adjacent _).mpr h),
        fun h a => h ▸ Fin.rev_lt_rev.mpr (left_lt_right a)⟩
    simp only [he]
  simp only [h]
  rw [Finset.sum_eq_single (Fin.revPerm : Equiv.Perm (Fin n))]
  · simp only [true_and, mul_ite, mul_zero, mul_comm ((Polynomial.X : Coeff) ^ _) ((-1 : Coeff) ^ _)]
    rw [← Finset.sum_filter (p := Antitone), ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_subtype (p := Antitone) _ (by intro c; simp)]
    rw [← Equiv.sum_comp (Equiv.ofBijective antitoneColor (antitoneColor_bijective n))]
    refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun k => (Polynomial.X : Coeff)^k) (n+1))
    apply Finset.sum_congr rfl
    intro k _
    change (Polynomial.X : Coeff) ^ trueCount (fun j : Fin n => decide (j.val < k.val)) = (Polynomial.X : Coeff) ^ k.val
    rw [trueCount_initial (Nat.le_of_lt_succ k.isLt)]
  · intro p _ hp
    simp [hp]
  · simp



private theorem weighted_zero {R K : Type} [CommSemiring R] [Fintype K] (v : K → R)
    (w : Bool → K → K → R) : weighted v w 0 = 1 := by
  let : Unique (Configuration K 0) :=
    ⟨⟨(1, fun i => i.elim0)⟩, fun r => Prod.ext (Equiv.ext (fun i => i.elim0)) (funext (fun i => i.elim0))⟩
  simp [weighted, Fintype.sum_unique, oneLine, labelWeight, edgeProduct]

private theorem conv_ePoly : binomConvolution dSeq ePoly = unitSeq := by
  funext n
  cases n with
  | zero =>
    have h := (ePoly_weighted 0).symm.trans (weighted_zero _ _)
    simp [binomConvolution, dSeq, unitSeq, h]
  | succ n =>
    have h := weighted_recurrence eVert eEdge (Nat.succ_pos n)
    simp only [ePoly_weighted, eBlock_weighted, Nat.add_sub_cancel] at h
    rw [binomConvolution, Finset.sum_range_succ']
    simp only [dSeq, unitSeq, Nat.succ_ne_zero, if_false, if_true, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.sub_zero, Nat.add_sub_cancel, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← h, neg_add_cancel]

private theorem conv_bPoly : binomConvolution qSeq bPoly = unitSeq := by
  funext n
  cases n with
  | zero =>
    have h := (weighted_bPoly 0).symm.trans (weighted_zero _ _)
    simp [binomConvolution, qSeq, unitSeq, h]
  | succ n =>
    have h := weighted_recurrence cVert cEdge (Nat.succ_pos n)
    simp only [weighted_bPoly, cBlock_weighted, Nat.add_sub_cancel] at h
    have hQ (k : ℕ) : qSeq (k+1) = -((-1)^k * ∑ j ∈ Finset.range (k+1+1), (Polynomial.X : Coeff)^j) := by
      rw [qSeq, pow_succ]
      ring
    rw [binomConvolution, Finset.sum_range_succ']
    simp only [hQ, mul_neg, neg_mul, Finset.sum_neg_distrib]
    rw [← h]
    have hq0 : qSeq 0 = 1 := by simp [qSeq]
    simp [hq0, unitSeq]

private abbrev Colorings (n i : ℕ) := {r : Configuration Bool n // ColorGood r ∧ trueCount r.2 = i}

private theorem ePoly_coeff (n d : ℕ) : (ePoly n).coeff d = (eulerian n d : ℚ) := by
  classical
  rw [ePoly, Polynomial.finsetSum_coeff]
  unfold eulerian
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter (fun p => descentCount p = d))
    (by intro p; simp)]
  simp only [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : descentCount p = d
  · simp [h, Polynomial.coeff_X_pow]
  · simp [h, Ne.symm h, Polynomial.coeff_X_pow]

private theorem bPoly_coeff (n i : ℕ) : (bPoly n).coeff i = (Nat.card (Colorings n i) : ℚ) := by
  classical
  rw [bPoly, Polynomial.finsetSum_coeff, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter (fun r : Configuration Bool n => ColorGood r ∧ trueCount r.2 = i))
      (by intro r; simp)]
  simp only [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hg : ColorGood p
  · by_cases h : trueCount p.2 = i
    · simp [hg,h,Polynomial.coeff_X_pow]
    · simp [hg,h,Ne.symm h,Polynomial.coeff_X_pow]
  · simp [hg]

private theorem colorings_card (n i : ℕ) (hi : 1 ≤ i) :
    Nat.card (Colorings n i) = binomialEulerian n i := by
  have he0 : ePoly 0 = 1 := (ePoly_weighted 0).symm.trans (weighted_zero _ _)
  have hf := congrFun (euler_binomial_transform he0 conv_bPoly conv_ePoly) n
  have h := congrArg (fun p : Coeff => p.coeff i) hf
  rw [bPoly_coeff] at h
  apply Nat.cast_injective (R := ℚ)
  rw [h]
  rw [binomConvolution, Polynomial.finsetSum_coeff, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hi0 : i ≠ 0 := by omega
  simp only [shiftEuler, if_true, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    Polynomial.coeff_one, hi0, if_false, zero_add]
  have hI : Finset.Ico 1 (n+1) = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  unfold binomialEulerian
  rw [hI, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hCast : (n.choose k : Coeff) = Polynomial.C (n.choose k : ℚ) := by simp
  simp only [hk0, if_false, Nat.cast_mul, hCast, Polynomial.coeff_C_mul]
  cases i with
  | zero => omega
  | succ d => rw [Polynomial.coeff_X_mul, ePoly_coeff, Nat.add_sub_cancel]



/-! ## From greedy pairs to two-color permutations -/

private def CutSorted {a b : ℕ} (p : Equiv.Perm (Fin (a+b))) : Prop :=
  StrictMono (fun j : Fin a => p (Fin.castAdd b j)) ∧ StrictMono (fun j : Fin b => p (Fin.natAdd a j))

private theorem cutSorted_iff {a b : ℕ} (p : Equiv.Perm (Fin (a+b))) :
    CutSorted p ↔ ∀ g : Generator (a+b), p (rightPos g) < p (leftPos g) → g.val+1 = a := by
  constructor
  · rintro ⟨hl,hr⟩ g hg
    by_contra h
    by_cases hL : g.val+1 < a
    · let j : Fin a := ⟨g.val, by omega⟩
      let k : Fin a := ⟨g.val+1, hL⟩
      exact (hl (show j < k from Nat.lt_succ_self _)).asymm hg
    · have hG : a ≤ g.val := by omega
      have hGn := g.isLt
      let j : Fin b := ⟨g.val-a, by omega⟩
      let k : Fin b := ⟨g.val+1-a, by omega⟩
      have hj : Fin.natAdd a j = leftPos g := Fin.ext (by change a + (g.val-a) = g.val; omega)
      have hk : Fin.natAdd a k = rightPos g := Fin.ext (by change a + (g.val+1-a) = g.val+1; omega)
      have hlt := hr (show j < k from by change g.val-a < g.val+1-a; omega)
      change p (Fin.natAdd a j) < p (Fin.natAdd a k) at hlt
      rw [hj,hk] at hlt
      exact hlt.asymm hg
  · intro h
    have asc (g : Generator (a+b)) (hg : g.val+1 ≠ a) : p (leftPos g) < p (rightPos g) :=
      lt_of_le_of_ne (le_of_not_gt (fun hh => hg (h g hh))) (p.injective.ne (left_lt_right g).ne)
    constructor
    · cases a with
      | zero => exact fun i _ _ => i.elim0
      | succ a =>
        rw [Fin.strictMono_iff_lt_succ]
        intro j
        let g : Generator (a+1+b) := ⟨j.val, by have := j.isLt; omega⟩
        exact asc g (by change j.val+1 ≠ a+1; have := j.isLt; omega)
    · cases b with
      | zero => exact fun i _ _ => i.elim0
      | succ b =>
        rw [Fin.strictMono_iff_lt_succ]
        intro j
        let g : Generator (a+(b+1)) := ⟨a+j.val, by have := j.isLt; omega⟩
        have he := asc g (by change a+j.val+1 ≠ a; omega)
        exact he

private def shuffle {a b : ℕ} (s : Chosen (a+b) a) : Equiv.Perm (Fin (a+b)) :=
  splitAssemble s 1 1

private theorem shuffle_sorted {a b} (s : Chosen (a+b) a) : CutSorted (shuffle s) := by
  constructor
  · intro x y h
    change splitAssemble s 1 1 (Fin.castAdd b x) < splitAssemble s 1 1 (Fin.castAdd b y)
    rw [assemble_front, assemble_front]
    exact (frontIso s).strictMono h
  · intro x y h
    change splitAssemble s 1 1 (Fin.natAdd a x) < splitAssemble s 1 1 (Fin.natAdd a y)
    rw [assemble_back, assemble_back]
    exact (backIso s).strictMono h

private theorem shuffle_unique {a b} (p : Equiv.Perm (Fin (a+b))) (hp : CutSorted p) :
    ∃ s : Chosen (a+b) a, shuffle s = p := by
  obtain ⟨⟨s,q,r⟩,h⟩ := (permAssemble_bijective a b).2 p
  change splitAssemble s q r = p at h
  have hq : q = 1 := by
    apply mono_perm_one
    intro x y hxy
    have hl := hp.1 hxy
    change p (Fin.castAdd b x) < p (Fin.castAdd b y) at hl
    rw [← h, assemble_front, assemble_front] at hl
    exact (frontIso s).strictMono.lt_iff_lt.mp hl
  have hr : r = 1 := by
    apply mono_perm_one
    intro x y hxy
    have hl := hp.2 hxy
    change p (Fin.natAdd a x) < p (Fin.natAdd a y) at hl
    rw [← h, assemble_back, assemble_back] at hl
    exact (backIso s).strictMono.lt_iff_lt.mp hl
  exact ⟨s, by simpa only [shuffle,hq,hr] using h⟩

private theorem shuffle_injective {a b} : Function.Injective (@shuffle a b) := by
  intro s s' h
  have hh := (permAssemble_bijective a b).1 (a₁ := ⟨s,1,1⟩) (a₂ := ⟨s',1,1⟩) h
  exact congrArg Sigma.fst hh

private theorem shuffle_left_mem {a b} (s : Chosen (a+b) a) (x : Fin a) :
    shuffle s (Fin.castAdd b x) ∈ s.val := by
  rw [shuffle, assemble_front]
  exact (frontIso s x).property

private theorem shuffle_right_notmem {a b} (s : Chosen (a+b) a) (x : Fin b) :
    shuffle s (Fin.natAdd a x) ∉ s.val := by
  rw [shuffle, assemble_back]
  exact Finset.mem_compl.mp (backIso s x).property

private theorem shuffle_rightDesc {a b} (s : Chosen (a+b) a) {x y : Fin (a+b)} (hxy : x < y) :
    (shuffle s).symm y < (shuffle s).symm x ↔ x ∉ s.val ∧ y ∈ s.val := by
  obtain ⟨u,rfl⟩ := (shuffle s).surjective x
  obtain ⟨v,rfl⟩ := (shuffle s).surjective y
  simp only [Equiv.symm_apply_apply]
  revert hxy
  refine Fin.addCases (m := a) (n := b) (motive := fun u => ∀ h : shuffle s u < shuffle s v,
    v < u ↔ shuffle s u ∉ s.val ∧ shuffle s v ∈ s.val) ?_ ?_ u
  · intro j
    refine Fin.addCases (m := a) (n := b) (motive := fun v => ∀ h : shuffle s (Fin.castAdd b j) < shuffle s v,
      v < Fin.castAdd b j ↔ shuffle s (Fin.castAdd b j) ∉ s.val ∧ shuffle s v ∈ s.val) ?_ ?_ v
    · intro k hk
      have hh := (shuffle_sorted s).1.lt_iff_lt.mp hk
      exact iff_of_false (not_lt_of_ge (show Fin.castAdd b j ≤ Fin.castAdd b k from hh.le))
        (fun h => h.1 (shuffle_left_mem s j))
    · intro k _
      exact iff_of_false (by change ¬ (a+k.val < j.val); have := j.isLt; omega)
        (fun h => h.1 (shuffle_left_mem s j))
  · intro j
    refine Fin.addCases (m := a) (n := b) (motive := fun v => ∀ h : shuffle s (Fin.natAdd a j) < shuffle s v,
      v < Fin.natAdd a j ↔ shuffle s (Fin.natAdd a j) ∉ s.val ∧ shuffle s v ∈ s.val) ?_ ?_ v
    · intro k _
      exact iff_of_true (by change k.val < a+j.val; have := k.isLt; omega)
        ⟨shuffle_right_notmem s j, shuffle_left_mem s k⟩
    · intro k hk
      have hh := (shuffle_sorted s).2.lt_iff_lt.mp hk
      exact iff_of_false (not_lt_of_ge (by change a+j.val ≤ a+k.val; have : j.val < k.val := hh; omega))
        (fun h => shuffle_right_notmem s k h.2)

private def chosenFromColor {n i} (c : Colorings n i) : Chosen n i :=
  ⟨Finset.univ.filter (fun j => c.val.2 j = true), c.property.2⟩

private theorem mem_chosenFromColor {n i} (c : Colorings n i) (j : Fin n) :
    j ∈ (chosenFromColor c).val ↔ c.val.2 j = true := by simp [chosenFromColor]

private def colorToPair {a b} (c : Colorings (a+b) a) : PermPairs (a+b) a := by
  let s := chosenFromColor c
  refine ⟨((shuffle s).symm, c.val.1.symm), ?_, ?_⟩
  · intro g hg
    apply (cutSorted_iff (shuffle s)).mp (shuffle_sorted s) g
    simpa only [LeftDesc, Equiv.symm_symm] using hg
  · intro g hg
    have hd : RightDesc c.val.1 g := by simpa only [LeftDesc, Equiv.symm_symm] using hg
    obtain ⟨hl,hr⟩ := c.property.1 g hd
    exact (shuffle_rightDesc s (left_lt_right g)).mpr
      ⟨fun h => by simpa [hl] using (mem_chosenFromColor c _).mp h,
       (mem_chosenFromColor c _).mpr hr⟩

private theorem colorToPair_injective {a b} : Function.Injective (@colorToPair a b) := by
  intro c d h
  have hs : chosenFromColor c = chosenFromColor d := shuffle_injective
    (congrArg (fun p : PermPairs (a+b) a => p.val.1.symm) h :
      ((shuffle (chosenFromColor c)).symm).symm = ((shuffle (chosenFromColor d)).symm).symm)
  have hp : c.val.1 = d.val.1 := by
    simpa only [colorToPair, Equiv.symm_symm] using congrArg (fun p : PermPairs (a+b) a => p.val.2.symm) h
  apply Subtype.ext
  apply Prod.ext hp
  funext j
  have h₁ := mem_chosenFromColor c j
  have h₂ := mem_chosenFromColor d j
  rw [hs,h₂] at h₁
  exact Bool.eq_iff_iff.mpr h₁.symm

private theorem colorToPair_surjective {a b} : Function.Surjective (@colorToPair a b) := by
  intro p
  have hp : CutSorted p.val.1.symm := (cutSorted_iff _).mpr p.property.1
  obtain ⟨s,hs⟩ := shuffle_unique _ hp
  let c : Color Bool (a+b) := fun j => decide (j ∈ s.val)
  have hset : Finset.univ.filter (fun j => c j = true) = s.val := by ext j; simp [c]
  have hcnt : trueCount c = a := by
    unfold trueCount
    rw [hset]
    exact s.property
  have hg : ColorGood (p.val.2.symm, c) := by
    intro g h
    have h' : LeftDesc p.val.2 g := h
    have h'' := p.property.2 g h'
    have ht : RightDesc (shuffle s).symm g := by
      rw [hs, Equiv.symm_symm]
      exact h''
    obtain ⟨hl,hr⟩ := (shuffle_rightDesc s (left_lt_right g)).mp ht
    simp [c,hl,hr]
  let d : Colorings (a+b) a := ⟨(p.val.2.symm, c), hg, hcnt⟩
  have hd : chosenFromColor d = s := Subtype.ext hset
  refine ⟨d, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (shuffle (chosenFromColor d)).symm = p.val.1
    rw [hd,hs,Equiv.symm_symm]
  · exact Equiv.symm_symm _

noncomputable def pairAsColorings (n i : ℕ) (hi : i ≤ n) : PermPairs n i ≃ Colorings n i := by
  let b := n-i
  have he : n = i+b := by dsimp [b]; omega
  rw [he]
  exact (Equiv.ofBijective colorToPair ⟨colorToPair_injective,colorToPair_surjective⟩).symm



theorem component_equiv_fin (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    Nonempty (Component n i ≃ Fin (binomialEulerian n i)) := by
  let e := (componentAsPermPairs n i).trans (pairAsColorings n i hin)
  let f := Finite.equivFin (Colorings n i)
  exact ⟨e.trans (f.trans (finCongr (colorings_card n i hi)))⟩

end OMA.Mo303955

theorem OMA.solution : type_of% @OMA.S_mo_303955.main := by
  exact OMA.Mo303955.component_equiv_fin
