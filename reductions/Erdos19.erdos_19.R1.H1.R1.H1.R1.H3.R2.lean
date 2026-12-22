import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1
import Mathlib

/-!
# Three large blocks on thirteen points and residual palette tests

For the H3 step of @sanchan's Erdos19.erdos_19.R1.H1.R1.H1.R1.
We use the parent's symmetric_modular_coloring, pullback_coloring,
relabel_bounds and three_large_with_disjoint_colorable lemmas.

Unconditional part. A linear family on 13 points with every block of
size at least two and at most three blocks larger than pairs is 13-colorable.
The parent deals with a disjoint pair among the three large blocks.
Otherwise each pair meets once. Sort the block sizes a ≤ b ≤ c and
let u be the size of the triple intersection. The union has size
a+b+c-3+u. There are 54 feasible profiles (31 with u=0 and 23 with u=1).
For each profile the kernel checks three symmetric sets in Fin 13 with
different reflection sums. Equal profiles give equal cardinalities
in all eight Venn cells, so the input is carried to a template by a
permutation. This includes the extra profile (3,3,10,0) beyond the
parent size bound of nine. The proof does not require pair coverage or a
minimum intersection degree.

For more large blocks put a modular sum coloring on pairs after a
permutation of the points. A large block may use any color absent from
its incident pairs. This is less restrictive than requiring reflection
within the block itself. Hall's theorem applies to individual palettes
or to intersections of palettes within classes of disjoint large blocks.
The two remaining existence conditions are sufficient and unproved.
A failed modular labeling need not rule out an unrestricted coloring.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2
open Finset

lemma profile_equiv (f g : Fin 13 → Bool × Bool × Bool)
    (h : ∀ t, Fintype.card {x // f x = t} = Fintype.card {x // g x = t}) :
    ∃ e : Equiv.Perm (Fin 13), ∀ x, g (e x) = f x := by
  classical
  let E := fun t => Fintype.equivOfCardEq (h t)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv g)), ?_⟩
  intro x
  exact (E (f x) ⟨x,rfl⟩).property

lemma choose_side {A B C D : Finset (Fin 13)}
    (h : A.card = B.card) (hi : (A ∩ C).card = (B ∩ D).card) (b : Bool) :
    (if b then A ∩ C else A \ C).card = (if b then B ∩ D else B \ D).card := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte,card_sdiff,inter_comm C A,inter_comm D B,h,hi]
  · exact hi

lemma relabel_three (A B C U V W : Finset (Fin 13))
    (ha : A.card = U.card) (hb : B.card = V.card) (hc : C.card = W.card)
    (hab : (A ∩ B).card = (U ∩ V).card) (hac : (A ∩ C).card = (U ∩ W).card)
    (hbc : (B ∩ C).card = (V ∩ W).card)
    (htr : ((A ∩ B) ∩ C).card = ((U ∩ V) ∩ W).card) :
    ∃ e : Equiv.Perm (Fin 13), A.map e.toEmbedding = U ∧ B.map e.toEmbedding = V ∧
      C.map e.toEmbedding = W := by
  let f := fun x : Fin 13 => (decide (x ∈ A),decide (x ∈ B),decide (x ∈ C))
  let g := fun x : Fin 13 => (decide (x ∈ U),decide (x ∈ V),decide (x ∈ W))
  have hh : ∀ t, Fintype.card {x // f x = t} = Fintype.card {x // g x = t} := by
    rintro ⟨a,b,c⟩
    let cut := fun (X Y : Finset (Fin 13)) (d : Bool) => if d then X ∩ Y else X \ Y
    have swap (X Y Z : Finset (Fin 13)) (d : Bool) :
        cut X Y d ∩ Z = cut (X ∩ Z) Y d := by
      cases d <;> ext x <;> simp [cut] <;> tauto
    have hcut (X Y Z : Finset (Fin 13)) :
        (univ.filter fun x => (decide (x ∈ X),decide (x ∈ Y),decide (x ∈ Z)) = (a,b,c)) =
          cut (cut (cut univ X a) Y b) Z c := by
      ext x
      cases a <;> cases b <;> cases c <;> simp [cut] <;> tauto
    unfold f g
    rw [Fintype.card_subtype,Fintype.card_subtype,hcut,hcut]
    apply choose_side _ _ c
    · apply choose_side _ _ b
      · apply choose_side _ _ a
        · rfl
        simpa using ha
      rw [swap,swap,univ_inter,univ_inter]
      apply choose_side hb _ a
      rwa [inter_comm B A,inter_comm V U]
    rw [swap,swap,swap,swap,univ_inter,univ_inter]
    apply choose_side _ _ b
    · apply choose_side hc _ a
      rwa [inter_comm C A,inter_comm W U]
    rw [swap,swap]
    apply choose_side _ _ a
    · rwa [inter_comm C B,inter_comm W V]
    have e : (C ∩ B) ∩ A = (A ∩ B) ∩ C := by ext; simp; tauto
    have e' : (W ∩ V) ∩ U = (U ∩ V) ∩ W := by ext; simp; tauto
    rwa [e,e']
  obtain ⟨e,he⟩ := profile_equiv f g hh
  have hm (x : Fin 13) :
      (x ∈ U ↔ e.symm x ∈ A) ∧ (x ∈ V ↔ e.symm x ∈ B) ∧ (x ∈ W ↔ e.symm x ∈ C) := by
    simpa [f,g] using he (e.symm x)
  refine ⟨e,?_,?_,?_⟩
  · ext x; rw [mem_map_equiv]; exact (hm x).1.symm
  · ext x; rw [mem_map_equiv]; exact (hm x).2.1.symm
  · ext x; rw [mem_map_equiv]; exact (hm x).2.2.symm

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4000 in
theorem three_templates (a b c u : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : u ≤ 1) (ht : a+b+c+u ≤ 16) :
    ∃ (A B C : Finset (Fin 13)) (i j k : Fin 13),
      A.card = a ∧ B.card = b ∧ C.card = c ∧ ((A ∩ B) ∩ C).card = u ∧
      (A ∩ B).card = 1 ∧ (B ∩ C).card = 1 ∧ (A ∩ C).card = 1 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ x ∈ A, i-x ∈ A) ∧ (∀ x ∈ B, j-x ∈ B) ∧ (∀ x ∈ C, k-x ∈ C) := by
  have hx : a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases hx with rfl | rfl | rfl
  · have hx : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · have hx : c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 := by omega
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,7,12}, {1,7,8}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,7,12}, {4,8,12}, 0, 1, 3, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,7,12}, {0,2,4,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,7,12}, {3,4,11,12}, 0, 1, 2, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,7,12}, {1,4,7,8,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,7,12}, {4,5,8,11,12}, 0, 1, 3, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,7,12}, {0,2,4,5,10,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,7,12}, {3,4,5,10,11,12}, 0, 1, 2, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,7,12}, {1,4,5,7,8,10,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,7,12}, {4,5,6,8,10,11,12}, 0, 1, 3, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,7,12}, {0,2,4,5,6,9,10,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,7,12}, {3,4,5,6,9,10,11,12}, 0, 1, 2, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,7,12}, {1,4,5,6,7,8,9,10,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {1,7,8}, {1,2,3,4,5,6,9,10,11}, 0, 2, 7, by decide +kernel⟩
      · have hx : u = 0 := by omega
        subst u
        exact ⟨{0,1,12}, {1,5,10}, {0,2,3,4,5,6,7,8,9,11}, 0, 2, 11, by decide +kernel⟩
    · have hx : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by omega
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,11,12}, {0,2,5,10}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,3,11,12}, {4,6,10,12}, 0, 1, 3, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,11,12}, {1,4,5,10,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,3,11,12}, {4,6,8,10,12}, 0, 1, 3, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,11,12}, {0,2,5,6,9,10}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,3,11,12}, {4,6,7,9,10,12}, 0, 1, 3, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,11,12}, {1,4,5,6,9,10,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,3,11,12}, {4,6,7,8,9,10,12}, 0, 1, 3, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,11,12}, {0,2,5,6,7,8,9,10}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {1,2,6,10}, {1,3,4,5,7,8,9,11}, 0, 3, 12, by decide +kernel⟩
      · have hx : u = 0 := by omega
        subst u
        exact ⟨{0,1,12}, {2,3,11,12}, {1,4,5,6,7,8,9,10,11}, 0, 1, 2, by decide +kernel⟩
    · have hx : c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
      rcases hx with rfl | rfl | rfl | rfl
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,7,11,12}, {1,4,5,10,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,3,7,11,12}, {4,6,8,10,12}, 0, 1, 3, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,7,11,12}, {0,2,5,6,9,10}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,4,7,10,12}, {5,6,8,9,11,12}, 0, 1, 4, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,7,11,12}, {1,4,5,6,9,10,11}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {2,6,7,8,12}, {3,4,5,9,10,11,12}, 0, 1, 8, by decide +kernel⟩
      · have hx : u = 0 := by omega
        subst u
        exact ⟨{0,1,12}, {2,4,7,10,12}, {0,2,3,5,6,8,9,11}, 0, 1, 11, by decide +kernel⟩
    · have hx : c = 6 ∨ c = 7 := by omega
      rcases hx with rfl | rfl
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{0,1,12}, {2,3,4,10,11,12}, {0,2,6,7,8,9}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{0,1,12}, {0,2,5,6,9,10}, {0,3,4,7,8,11}, 0, 2, 11, by decide +kernel⟩
      · have hx : u = 0 := by omega
        subst u
        exact ⟨{0,1,12}, {2,3,4,10,11,12}, {1,5,6,7,8,9,10}, 0, 1, 2, by decide +kernel⟩
  · have hx : b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases hx with rfl | rfl | rfl
    · have hx : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{1,2,11,12}, {0,1,4,10}, {0,2,6,9}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{1,2,11,12}, {0,1,4,10}, {1,3,8,9}, 0, 1, 4, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{1,2,11,12}, {0,1,4,10}, {0,3,5,8,11}, 0, 1, 3, by decide +kernel⟩
        · exact ⟨{1,2,11,12}, {0,1,4,10}, {1,6,7,8,9}, 0, 1, 2, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{1,2,11,12}, {0,1,4,10}, {0,2,6,7,8,9}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{1,2,11,12}, {0,1,5,9}, {1,3,4,7,8,10}, 0, 1, 11, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{1,2,11,12}, {0,1,4,10}, {0,3,5,7,8,9,11}, 0, 1, 3, by decide +kernel⟩
        · exact ⟨{1,2,11,12}, {0,1,3,4}, {1,5,6,7,8,9,10}, 0, 4, 2, by decide +kernel⟩
      · have hx : u = 0 := by omega
        subst u
        exact ⟨{1,2,11,12}, {0,1,4,10}, {3,5,6,7,8,9,10,12}, 0, 1, 2, by decide +kernel⟩
    · have hx : c = 5 ∨ c = 6 ∨ c = 7 := by omega
      rcases hx with rfl | rfl | rfl
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{1,2,11,12}, {0,1,4,7,10}, {0,3,5,8,11}, 0, 1, 3, by decide +kernel⟩
        · exact ⟨{1,2,11,12}, {0,1,5,7,9}, {1,3,4,6,10}, 0, 1, 7, by decide +kernel⟩
      · have hx : u = 0 ∨ u = 1 := by omega
        rcases hx with rfl | rfl
        · exact ⟨{1,2,11,12}, {0,1,4,7,10}, {3,5,6,9,10,12}, 0, 1, 2, by decide +kernel⟩
        · exact ⟨{1,2,11,12}, {4,6,8,10,12}, {0,3,5,7,9,12}, 0, 3, 12, by decide +kernel⟩
      · have hx : u = 0 := by omega
        subst u
        exact ⟨{1,2,11,12}, {0,1,5,7,9}, {0,3,4,6,8,10,12}, 0, 1, 3, by decide +kernel⟩
    · have hx : c = 6 := by omega
      subst c
      have hx : u = 0 := by omega
      subst u
      exact ⟨{1,2,11,12}, {0,1,4,5,9,10}, {3,6,7,8,9,12}, 0, 1, 2, by decide +kernel⟩
  · have hx : b = 5 := by omega
    subst b
    have hx : c = 5 ∨ c = 6 := by omega
    rcases hx with rfl | rfl
    · have hx : u = 0 ∨ u = 1 := by omega
      rcases hx with rfl | rfl
      · exact ⟨{0,1,2,11,12}, {3,4,7,10,11}, {1,5,6,9,10}, 0, 1, 2, by decide +kernel⟩
      · exact ⟨{0,1,2,11,12}, {0,3,7,8,9}, {0,4,5,6,10}, 0, 3, 10, by decide +kernel⟩
    · have hx : u = 0 := by omega
      subst u
      exact ⟨{0,1,2,11,12}, {3,4,7,10,11}, {2,3,5,6,8,9}, 0, 1, 11, by decide +kernel⟩

lemma sorted_three (F : Finset (Finset (Fin 13))) (hF : F.card = 3) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ A.card ≤ B.card ∧ B.card ≤ C.card ∧
      ∀ X ∈ F, X = A ∨ X = B ∨ X = C := by
  obtain ⟨A,hA,ha⟩ := exists_min_image F Finset.card (card_pos.mp (by omega))
  have hs : (F.erase A).card = 2 := by rw [card_erase_of_mem hA,hF]
  obtain ⟨B,hB,hb⟩ := exists_min_image (F.erase A) Finset.card (card_pos.mp (by omega))
  have ht : ((F.erase A).erase B).card = 1 := by rw [card_erase_of_mem hB,hs]
  obtain ⟨C,hC⟩ := card_eq_one.mp ht
  have hm : C ∈ (F.erase A).erase B := by simp [hC]
  obtain ⟨hcb,hca⟩ := mem_erase.mp hm
  obtain ⟨hca',hcf⟩ := mem_erase.mp hca
  obtain ⟨hba,hbf⟩ := mem_erase.mp hB
  refine ⟨A,hA,B,hbf,C,hcf,hba.symm,hca'.symm,hcb.symm,ha _ hbf,hb _ hca,?_⟩
  intro X hX
  by_cases hxa : X = A
  · exact Or.inl hxa
  by_cases hxb : X = B
  · exact Or.inr (Or.inl hxb)
  have hx : X ∈ (F.erase A).erase B := mem_erase.mpr ⟨hxb,mem_erase.mpr ⟨hxa,hX⟩⟩
  exact Or.inr (Or.inr (mem_singleton.mp (hC ▸ hx : X ∈ ({C} : Finset _))))

lemma count_three (A B C : Finset (Fin 13)) (hab : (A ∩ B).card = 1)
    (hac : (A ∩ C).card = 1) (hbc : (B ∩ C).card = 1) :
    A.card + B.card + C.card + ((A ∩ B) ∩ C).card ≤ 16 := by
  have h := card_le_univ ((A ∪ B) ∪ C)
  rw [Fintype.card_fin] at h
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right] at h₂
  have h₃ := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [show (A ∩ C) ∩ (B ∩ C) = (A ∩ B) ∩ C by ext; simp] at h₃
  omega

lemma color_template (K : Finset (Finset (Fin 13))) (U V W : Finset (Fin 13))
    (i j k : Fin 13) (hsize : ∀ a ∈ K, 2 ≤ a.card)
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    (hblocks : ∀ a ∈ K, 3 ≤ a.card → a = U ∨ a = V ∨ a = W)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : ∀ x ∈ U, i-x ∈ U) (hv : ∀ x ∈ V, j-x ∈ V) (hw : ∀ x ∈ W, k-x ∈ W) :
    ∃ c : K → Fin 13, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let sym := fun a : Finset (Fin 13) => if a = U then i else if a = V then j else k
  refine OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.symmetric_modular_coloring
    (by decide) K hsize hlin sym ?_ ?_
  · intro a ha h3
    unfold sym
    split
    · next h => rwa [h]
    · next h =>
      split
      · next h' => rwa [h']
      · next h' =>
        have he := ((hblocks a ha h3).resolve_left h).resolve_left h'
        rwa [he]
  · intro a ha b hb ha3 hb3 hne _
    have h₁ := hblocks a ha ha3
    have h₂ := hblocks b hb hb3
    unfold sym
    split_ifs <;> grind

/-- Only linearity and the size conditions are needed. The pair family may be incomplete. -/
theorem color_three_large (L : Finset (Finset (Fin 13))) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (h3 : (L.filter fun a => 3 ≤ a.card).card = 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let F := L.filter fun a => 3 ≤ a.card
  by_cases hdis : ∃ A ∈ F, ∃ B ∈ F, Disjoint A B
  · exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.three_large_with_disjoint_colorable
      (by decide) L hsize hlin h3 hdis
  have one : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1 := by
    intro A hA B hB hne
    have hp : 0 < (A ∩ B).card :=
      card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (fun h => hdis ⟨A,hA,B,hB,h⟩))
    exact le_antisymm (hlin _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1 hne) hp
  obtain ⟨A,hA,B,hB,C,hC,hab,hac,hbc,hle,hbc',hall⟩ := sorted_three F h3
  have e₁ := one A hA B hB hab
  have e₂ := one A hA C hC hac
  have e₃ := one B hB C hC hbc
  have hu : ((A ∩ B) ∩ C).card ≤ 1 :=
    (card_le_card (inter_subset_left (s₁ := A ∩ B) (s₂ := C))).trans e₁.le
  obtain ⟨U,V,W,i,j,k,hU,hV,hW,hT,hUV,hVW,hUW,hij,hik,hjk,hi,hj,hk⟩ :=
    three_templates A.card B.card C.card ((A ∩ B) ∩ C).card
      (mem_filter.mp hA).2 hle hbc' hu
      (count_three A B C e₁ e₂ e₃)
  obtain ⟨e,eu,ev,ew⟩ := relabel_three A B C U V W hU.symm hV.symm hW.symm
    (e₁.trans hUV.symm) (e₂.trans hUW.symm) (e₃.trans hVW.symm) hT.symm
  obtain ⟨hs,hl⟩ := OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.relabel_bounds L e hsize hlin
  apply OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.pullback_coloring L e
  apply color_template _ U V W i j k hs hl _ hij hik hjk hi hj hk
  intro a ha hbig
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
  rw [card_map] at hbig
  rcases hall X (mem_filter.mpr ⟨hX,hbig⟩) with rfl | rfl | rfl
  · exact Or.inl eu
  · exact Or.inr (Or.inl ev)
  · exact Or.inr (Or.inr ew)

-- For at most two large blocks apply the interval argument of the parent reduction.
theorem color_at_most_three (L : Finset (Finset (Fin 13))) (hs : ∀ a ∈ L, 2 ≤ a.card)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hm : (L.filter fun a => 3 ≤ a.card).card ≤ 3) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rcases hm.eq_or_lt with he | hlt
  · exact color_three_large L hs hl he
  obtain ⟨e,he⟩ := EFLInterval.relabel_at_most_two L (by omega)
  obtain ⟨hsize,hlin⟩ := OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.relabel_bounds L e hs hl
  exact OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.pullback_coloring L e
    (EFLInterval.color_family (by decide) _ hlin hsize he)

lemma sums_separate {n : ℕ} [NeZero n] (e : Equiv.Perm (Fin n))
    {A B : Finset (Fin n)} (hA : A.card = 2) (hB : B.card = 2)
    (hne : A ≠ B) (hm : (A ∩ B).Nonempty) :
    (∑ v ∈ A, e v) ≠ ∑ v ∈ B, e v := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  have ha' : (A.erase x).card = 1 := by rw [card_erase_of_mem ha,hA]
  have hb' : (B.erase x).card = 1 := by rw [card_erase_of_mem hb,hB]
  obtain ⟨y,hy⟩ := card_eq_one.mp ha'
  obtain ⟨z,hz⟩ := card_eq_one.mp hb'
  rw [← add_sum_erase _ e ha, ← add_sum_erase _ e hb,hy,hz,sum_singleton,sum_singleton]
  intro h
  have hyz := e.injective (add_left_cancel h)
  exact hne (by rw [← insert_erase ha,← insert_erase hb,hy,hz,hyz])

set_option maxHeartbeats 900000 in
/-- Assign disjoint classes of larger sets distinct representatives from the
colors left free by incident pairs. Pairwise linearity is not needed here. -/
theorem hall_extend {n : ℕ} [NeZero n] (L : Finset (Finset (Fin n)))
    (hs : ∀ a ∈ L, 2 ≤ a.card)
    (e : Equiv.Perm (Fin n)) {ι : Type}
    (g : ↑(L.filter fun a => 3 ≤ a.card) → ι)
    (hg : ∀ a b, a ≠ b → (a.val ∩ b.val).Nonempty → g a ≠ g b)
    (P : ι → Finset (Fin n))
    (hfree : ∀ a, ∀ b ∈ L, b.card = 2 → (a.val ∩ b).Nonempty → (∑ v ∈ b, e v) ∉ P (g a))
    (hh : ∀ S : Finset ι, S.card ≤ (S.biUnion P).card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let F := L.filter fun a => 3 ≤ a.card
  obtain ⟨f,hf,hp⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hh
  let t := fun (a : L) (h : 3 ≤ a.val.card) => (⟨a.val,mem_filter.mpr ⟨a.property,h⟩⟩ : F)
  let c := fun a : L => if h : 3 ≤ a.val.card then f (g (t a h)) else ∑ v ∈ a.val, e v
  have mixed (a b : L) (ha : 3 ≤ a.val.card) (hb : ¬3 ≤ b.val.card)
      (hm : (a.val ∩ b.val).Nonempty) : c a ≠ c b := by
    have hb' : b.val.card = 2 := by have := hs b.val b.property; omega
    simp only [c,dif_pos ha,dif_neg hb]
    intro he
    exact hfree (t a ha) b.val b.property hb' hm (he ▸ hp (g (t a ha)))
  refine ⟨c,?_⟩
  intro a b hne hm
  by_cases ha : 3 ≤ a.val.card <;> by_cases hb : 3 ≤ b.val.card
  · simp only [c,dif_pos ha,dif_pos hb]
    exact fun h => hg (t a ha) (t b hb)
      (fun he => hne (Subtype.ext (congrArg (fun z : F => z.val) he))) hm (hf h)
  · exact mixed a b ha hb hm
  · exact (mixed b a hb ha (by rwa [inter_comm])).symm
  · have ha' : a.val.card = 2 := by have := hs a.val a.property; omega
    have hb' : b.val.card = 2 := by have := hs b.val b.property; omega
    simp only [c,dif_neg ha,dif_neg hb]
    exact sums_separate e ha' hb' (fun he => hne (Subtype.ext he)) hm

/-- Four through thirteen larger blocks, each with its own palette. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 13 →
    (∀ b ∈ L, b.card ≤ 9) →
    (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card) →
    let F := L.filter fun a => 3 ≤ a.card
    ∃ (e : Equiv.Perm (Fin 13)) (P : F → Finset (Fin 13)),
      (∀ a : F, ∀ b ∈ L, b.card = 2 → (a.val ∩ b).Nonempty → (∑ v ∈ b, e v) ∉ P a) ∧
      ∀ S : Finset F, S.card ≤ (S.biUnion P).card

/-- Fourteen or more larger blocks, grouped into disjoint classes. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    14 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 9) →
    (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card) →
    let F := L.filter fun a => 3 ≤ a.card
    ∃ (e : Equiv.Perm (Fin 13)) (g : F → Fin 13) (P : Fin 13 → Finset (Fin 13)),
      (∀ a b : F, a ≠ b → (a.val ∩ b.val).Nonempty → g a ≠ g b) ∧
      (∀ a : F, ∀ b ∈ L, b.card = 2 → (a.val ∩ b).Nonempty → (∑ v ∈ b, e v) ∉ P (g a)) ∧
      ∀ S : Finset (Fin 13), S.card ≤ (S.biUnion P).card

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1.H3 := by
  intro h₁ h₂ L hs hl hcov hcore hn hm hmax _ hr
  by_cases he : (L.filter fun b => 3 ≤ b.card).card = 3
  · exact color_at_most_three L hs hl he.le
  by_cases hu : (L.filter fun b => 3 ≤ b.card).card ≤ 13
  · obtain ⟨e,P,hp,hh⟩ := h₁ L hs hl hcov hcore hn (by omega) hu hmax hr
    exact hall_extend L hs e id (fun _ _ h _ => h) P hp hh
  · obtain ⟨e,g,P,hg,hp,hh⟩ := h₂ L hs hl hcov hcore hn (by omega) hmax hr
    exact hall_extend L hs e g hg P hp hh

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2
