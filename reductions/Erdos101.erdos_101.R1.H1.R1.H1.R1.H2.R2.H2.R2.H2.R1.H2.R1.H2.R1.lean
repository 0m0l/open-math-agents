import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Joint side matchings and multiplicity of the output triangle

Credit: @ihor-sokoliuk

A dense family of bases with rich witness sets gives a cubic number of marked
triangles. For each side rank its points within their respective classes
on the line and add the three ranks modulo two. On a common color class,
any two points on a side determine the third, simultaneously on all sides.

Split according to the multiplicity of the map sending a triangle to its
three side points. A large image admits a dense injective restriction.
Otherwise many inputs lie in fibers with any prescribed constant number
of preimages. Each such fiber is a matching in all input coordinates.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

lemma line_bound {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) (p q : ℝ²) :
    (S.filter fun x => x ∈ line[ℝ,p,q]).card ≤ 4 := by
  by_contra! bad
  obtain ⟨T,sub,sz⟩ := Finset.exists_subset_card_eq bad
  have subS : (T : Set ℝ²) ⊆ S := fun _ h => (Finset.mem_filter.mp (sub h)).1
  apply cap T subS T.finite_toSet (by rw [Set.ncard_coe_finset]; exact sz)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p,q -ᵥ p,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hx)).2
  exact ⟨t,ht.symm⟩

/-- On a line through points from two classes, the third has at most two choices. -/
lemma two_choices {S A B C : Finset ℝ²}
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (ha : A ⊆ S) (hb : B ⊆ S) (hc : C ⊆ S)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) (b : B) (c : C) :
    (A.filter fun x => x ∈ line[ℝ,(b : ℝ²),(c : ℝ²)]).card ≤ 2 := by
  let T := A.filter fun x => x ∈ line[ℝ,(b : ℝ²),(c : ℝ²)]
  have cb : (c : ℝ²) ∉ T :=
    fun h => Finset.disjoint_left.mp ac (Finset.mem_filter.mp h).1 c.2
  have bb : (b : ℝ²) ∉ insert (c : ℝ²) T := by
    intro h
    rcases Finset.mem_insert.mp h with e|t
    · exact Finset.disjoint_left.mp bc b.2 (e.symm ▸ c.2)
    · exact Finset.disjoint_left.mp ab (Finset.mem_filter.mp t).1 b.2
  have sub : insert (b : ℝ²) (insert (c : ℝ²) T) ⊆
      S.filter fun x => x ∈ line[ℝ,(b : ℝ²),(c : ℝ²)] := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact Finset.mem_filter.mpr ⟨hb b.2,left_mem_affineSpan_pair ℝ _ _⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · exact Finset.mem_filter.mpr ⟨hc c.2,right_mem_affineSpan_pair ℝ _ _⟩
    obtain ⟨ax,lx⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨ha ax,lx⟩
  have h := (Finset.card_le_card sub).trans (line_bound cap b c)
  rw [Finset.card_insert_of_notMem bb,Finset.card_insert_of_notMem cb] at h
  change T.card ≤ 2
  omega

lemma ranks : ∃ R : Finset ℝ² → ℝ² → Fin 2, ∀ T : Finset ℝ², T.card ≤ 2 →
    Set.InjOn (R T) T := by
  have ex (T : Finset ℝ²) (h : T.card ≤ 2) : ∃ f : ℝ² → Fin 2, Set.InjOn f T := by
    have le : Fintype.card T ≤ 2 := by rwa [Fintype.card_coe]
    let g (x : T) := Fin.castLE le (Fintype.equivFin T x)
    refine ⟨fun x => if hx : x ∈ T then g ⟨x,hx⟩ else 0,?_⟩
    intro x hx y hy eq
    change x ∈ T at hx
    change y ∈ T at hy
    dsimp only at eq
    rw [dif_pos hx,dif_pos hy] at eq
    have e : (⟨x,hx⟩ : T) = ⟨y,hy⟩ :=
      (Fintype.equivFin T).injective (Fin.ext (congrArg (fun z : Fin 2 => z.val) eq))
    exact congrArg Subtype.val e
  choose R hr using ex
  refine ⟨fun T => if h : T.card ≤ 2 then R T h else fun _ => 0,?_⟩
  intro T h
  dsimp only
  rw [dif_pos h]
  exact hr T h

/-- Sum the three ranks modulo two on the common line. Given two of the
points the line is fixed, so cancellation determines the missing rank. -/
lemma edge_colors {I : Type} {S A B C : Finset ℝ²}
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (ha : A ⊆ S) (hb : B ⊆ S) (hc : C ⊆ S)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (a : I → A) (b : I → B) (c : I → C)
    (onLine : ∀ i, (c i : ℝ²) ∈ line[ℝ,(a i : ℝ²),(b i : ℝ²)]) :
    ∃ f : I → Fin 2, ∀ i j, f i = f j →
      (a i = a j → (b i = b j ↔ c i = c j)) ∧
      (b i = b j → (a i = a j ↔ c i = c j)) := by
  obtain ⟨R,hr⟩ := ranks
  let L (i : I) := line[ℝ,(a i : ℝ²),(b i : ℝ²)]
  let D (W : Finset ℝ²) (i : I) := W.filter fun p => p ∈ L i
  have eqBC (i : I) : line[ℝ,(b i : ℝ²),(c i : ℝ²)] = L i := by
    have ne : (b i : ℝ²) ≠ c i :=
      fun e => Finset.disjoint_left.mp bc (b i).2 (e.symm ▸ (c i).2)
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) (onLine i) ne
  have eqAC (i : I) : line[ℝ,(a i : ℝ²),(c i : ℝ²)] = L i := by
    have ne : (a i : ℝ²) ≠ c i :=
      fun e => Finset.disjoint_left.mp ac (a i).2 (e.symm ▸ (c i).2)
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) (onLine i) ne
  have da (i : I) : (D A i).card ≤ 2 := by
    unfold D
    rw [← eqBC]
    exact two_choices cap ha hb hc ab ac bc (b i) (c i)
  have db (i : I) : (D B i).card ≤ 2 := by
    unfold D
    rw [← eqAC]
    exact two_choices cap hb ha hc ab.symm bc ac (a i) (c i)
  have dc (i : I) : (D C i).card ≤ 2 :=
    two_choices cap hc ha hb ac.symm bc.symm ab (a i) (b i)
  have ma (i : I) : (a i : ℝ²) ∈ D A i :=
    Finset.mem_filter.mpr ⟨(a i).2,left_mem_affineSpan_pair ℝ _ _⟩
  have mb (i : I) : (b i : ℝ²) ∈ D B i :=
    Finset.mem_filter.mpr ⟨(b i).2,right_mem_affineSpan_pair ℝ _ _⟩
  have mc (i : I) : (c i : ℝ²) ∈ D C i := Finset.mem_filter.mpr ⟨(c i).2,onLine i⟩
  refine ⟨fun i => R (D A i) (a i) + R (D B i) (b i) + R (D C i) (c i),?_⟩
  intro i j eq
  dsimp only at eq
  have rows (e : L j = L i) (W : Finset ℝ²) : D W j = D W i := by unfold D; rw [e]
  have detC (u : a i = a j) (v : b i = b j) : c i = c j := by
    have e : L j = L i := by unfold L; rw [u,v]
    have h := mc j
    rw [rows e C] at h
    rw [rows e A,rows e B,rows e C,← u,← v] at eq
    exact Subtype.ext (hr _ (dc i) (mc i) h (add_left_cancel eq))
  refine ⟨fun u => ⟨detC u,?_⟩,fun v => ⟨fun u => detC u v,?_⟩⟩
  · intro w
    have e : L j = L i := by rw [← eqAC j,← eqAC i,u,w]
    have h := mb j
    rw [rows e B] at h
    rw [rows e A,rows e B,rows e C,← u,← w] at eq
    exact Subtype.ext (hr _ (db i) (mb i) h (add_left_cancel (add_right_cancel eq)))
  · intro w
    have e : L j = L i := by rw [← eqBC j,← eqBC i,v,w]
    have h := ma j
    rw [rows e A] at h
    rw [rows e A,rows e B,rows e C,← v,← w] at eq
    exact Subtype.ext (hr _ (da i) (ma i) h (add_right_cancel (add_right_cancel eq)))

lemma most_common {I B : Type} [Fintype B] [Nonempty B]
    (T : Finset I) (f : I → B) :
    ∃ U ⊆ T, T.card ≤ Fintype.card B * U.card ∧ ∀ i ∈ U, ∀ j ∈ U, f i = f j := by
  let row (b : B) := T.filter (fun i => f i = b)
  obtain ⟨b,_,greatest⟩ := (Finset.univ : Finset B).exists_max_image
    (fun w => (row w).card) Finset.univ_nonempty
  refine ⟨row b,Finset.filter_subset _ _,?_,fun i hi j hj =>
    (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm⟩
  calc
    _ = ∑ w : B, (row w).card := Finset.card_eq_sum_card_fiberwise
      (f := f) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _w : B, (row b).card := Finset.sum_le_sum greatest
    _ = _ := by simp

lemma representatives {I B : Type} (T : Finset I) (f : I → B) :
    ∃ U ⊆ T, U.card = (T.image f).card ∧ Set.InjOn f (U : Set I) := by
  have ex (b : T.image f) : ∃ i ∈ T, f i = b.val := Finset.mem_image.mp b.2
  choose g hg he using ex
  let U := Finset.univ.image g
  have inj : Function.Injective g := by
    intro b c h
    exact Subtype.ext ((he b).symm.trans ((congrArg f h).trans (he c)))
  refine ⟨U,?_,?_,?_⟩
  · intro i hi
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hi
    exact hg b
  · rw [show U = Finset.univ.image g from rfl, Finset.card_image_of_injective _ inj]
    simp
  · intro i hi j hj h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hj
    exact congrArg g (Subtype.ext ((he b).symm.trans (h.trans (he c))))

/-- Either keep one representative per output, or retain entire large fibers. -/
lemma fibers {I B : Type} (T : Finset I) (f : I → B) (R : ℕ) :
    (∃ U ⊆ T, T.card ≤ 2*R*U.card ∧ Set.InjOn f (U : Set I)) ∨
    (∃ U ⊆ T, T.card ≤ 2*U.card ∧
      ∀ i ∈ U, ∃ W ⊆ U, R ≤ W.card ∧ ∀ j ∈ W, f j = f i) := by
  by_cases h : T.card ≤ 2*R*(T.image f).card
  · obtain ⟨U,sub,eq,inj⟩ := representatives T f
    exact Or.inl ⟨U,sub,by rwa [eq],inj⟩
  right
  let mass (b : B) := (T.filter (fun i => f i = b)).card
  let U := T.filter fun i => R ≤ mass (f i)
  let V := T.filter fun i => ¬ R ≤ mass (f i)
  have lev : V.card ≤ (T.image f).card * R := by
    have maps : Set.MapsTo f (V : Set I) (T.image f : Finset B) :=
      fun i hi => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1
    calc
      _ = ∑ b ∈ T.image f, (V.filter fun i => f i = b).card :=
        Finset.card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _b ∈ T.image f, R := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases ne : (V.filter fun i => f i = b).Nonempty
        · obtain ⟨i,hi⟩ := ne
          obtain ⟨vi,fi⟩ := Finset.mem_filter.mp hi
          have lt := lt_of_not_ge (Finset.mem_filter.mp vi).2
          rw [fi] at lt
          refine le_trans ?_ lt.le
          apply Finset.card_le_card
          intro j hj
          obtain ⟨vj,fj⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp vj).1,fj⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]
          exact Nat.zero_le _
      _ = _ := by simp
  have split : U.card + V.card = T.card := Finset.card_filter_add_card_filter_not _
  rw [mul_assoc, mul_comm R] at h
  refine ⟨U,Finset.filter_subset _ _,by omega,?_⟩
  intro i hi
  refine ⟨U.filter (fun j => f j = f i), Finset.filter_subset _ _, ?_,
    fun j hj => (Finset.mem_filter.mp hj).2⟩
  have ri : R ≤ mass (f i) := (Finset.mem_filter.mp hi).2
  refine ri.trans (Finset.card_le_card ?_)
  intro j hj
  obtain ⟨tj,fj⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨tj,by rwa [fj]⟩,fj⟩

/-- Once every side is a partial Latin relation, two inputs with the same
output cannot even share one coordinate unless they coincide. -/
lemma coordinate_matchings {I : Type} {A B C : Type} {T : Finset I} {R : ℕ}
    {a x : I → A} {b y : I → B} {c z : I → C}
    (inj : Function.Injective (fun i => (a i,b i,c i)))
    (latin : (∀ i ∈ T, ∀ j ∈ T,
      let L := fun u v w : Prop => (u → (v ↔ w)) ∧ (v → (u ↔ w))
      L (b i=b j) (c i=c j) (x i=x j) ∧ L (a i=a j) (c i=c j) (y i=y j) ∧
      L (a i=a j) (b i=b j) (z i=z j)))
    (many : ∀ i ∈ T, ∃ U ⊆ T, R ≤ U.card ∧ ∀ j ∈ U, (x j,y j,z j) = (x i,y i,z i)) :
    ∀ i ∈ T, ∃ U ⊆ T, R ≤ U.card ∧
      (∀ j ∈ U, (x j,y j,z j) = (x i,y i,z i)) ∧
      Set.InjOn a U ∧ Set.InjOn b U ∧ Set.InjOn c U := by
  intro i hi
  obtain ⟨U,sub,sz,out⟩ := many i hi
  have key {j k : I} (hj : j ∈ U) (hk : k ∈ U) (same : a j = a k ∨ b j = b k ∨ c j = c k) :
      j = k := by
    have eq := (out j hj).trans (out k hk).symm
    simp only [Prod.mk.injEq] at eq
    obtain ⟨ex,ey,ez⟩ := eq
    obtain ⟨lx,ly,lz⟩ := latin j (sub hj) k (sub hk)
    apply inj
    simp only [Prod.mk.injEq]
    rcases same with ha|hb|hc
    · exact ⟨ha,(lz.1 ha).mpr ez,(ly.1 ha).mpr ey⟩
    · exact ⟨(lz.2 hb).mpr ez,hb,(lx.1 hb).mpr ex⟩
    · exact ⟨(ly.2 hc).mpr ey,(lx.2 hc).mpr ex,hc⟩
  exact ⟨U,sub,sz,out,
    fun _ h _ g e => key h g (Or.inl e),
    fun _ h _ g e => key h g (Or.inr (Or.inl e)),
    fun _ h _ g e => key h g (Or.inr (Or.inr e))⟩

/-- Sparse output fibers allow a dense family with no repeated output. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ,
    ∀ A B C : Finset ℝ², Disjoint A B → Disjoint A C → Disjoint B C →
    N ≤ (A ∪ B ∪ C).card → NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) →
    ∀ I : Type, ∀ T : Finset I, ∀ (a x : I → A) (b y : I → B) (c z : I → C),
    δ * ((A ∪ B ∪ C).card : ℝ)^3 ≤ T.card →
    Function.Injective (fun i => (a i,b i,c i)) →
    (∀ i ∈ T, (c i : ℝ²) ∉ line[ℝ,(a i : ℝ²),(b i : ℝ²)] ∧
      ∃ u v w : ℝ, u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1 ∧
        (x i : ℝ²) = AffineMap.lineMap (b i : ℝ²) (c i : ℝ²) u ∧
        (y i : ℝ²) = AffineMap.lineMap (a i : ℝ²) (c i : ℝ²) v ∧
        (z i : ℝ²) = AffineMap.lineMap (a i : ℝ²) (b i : ℝ²) w ∧
        w*u*(1-v)+(1-w)*(1-u)*v ≠ 0) →
    ∀ M : Finset ℝ², M ⊆ C → M.card = 4 →
    (∀ p q : ℝ², (M.filter fun z => z ∈ line[ℝ,p,q]).card ≤ 2) →
    (∀ m ∈ M, ∃ l : I → A, ∃ r : I → B,
      (∀ i ∈ T, m ∉ line[ℝ,(a i : ℝ²),(b i : ℝ²)] ∧
        (l i : ℝ²) ∈ line[ℝ,(b i : ℝ²),m] ∧ (r i : ℝ²) ∈ line[ℝ,(a i : ℝ²),m]) ∧
      ∀ i ∈ T, ∀ j ∈ T, (b i=b j ↔ l i=l j) ∧ (a i=a j ↔ r i=r j) ∧
        (a i=l j ↔ r i=b j)) →
    (∀ i ∈ T, ∀ j ∈ T,
      let L := fun u v w : Prop => (u → (v ↔ w)) ∧ (v → (u ↔ w))
      L (b i=b j) (c i=c j) (x i=x j) ∧ L (a i=a j) (c i=c j) (y i=y j) ∧
      L (a i=a j) (b i=b j) (z i=z j)) →
    Set.InjOn (fun i => (x i,y i,z i)) T →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      τ * ((A ∪ B ∪ C).card : ℝ) ≤
        ((A ∪ B ∪ C).filter fun p => eval (fun i => p i) F = 0).card

/-- The multiplicity threshold may depend on the density. Each group of
preimages can be required to be a matching in all three input coordinates. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, 0 < R ∧ ∃ d : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ,
    ∀ A B C : Finset ℝ², Disjoint A B → Disjoint A C → Disjoint B C →
    N ≤ (A ∪ B ∪ C).card → NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) →
    ∀ I : Type, ∀ T : Finset I, ∀ (a x : I → A) (b y : I → B) (c z : I → C),
    δ * ((A ∪ B ∪ C).card : ℝ)^3 ≤ T.card →
    Function.Injective (fun i => (a i,b i,c i)) →
    (∀ i ∈ T, (c i : ℝ²) ∉ line[ℝ,(a i : ℝ²),(b i : ℝ²)] ∧
      ∃ u v w : ℝ, u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1 ∧
        (x i : ℝ²) = AffineMap.lineMap (b i : ℝ²) (c i : ℝ²) u ∧
        (y i : ℝ²) = AffineMap.lineMap (a i : ℝ²) (c i : ℝ²) v ∧
        (z i : ℝ²) = AffineMap.lineMap (a i : ℝ²) (b i : ℝ²) w ∧
        w*u*(1-v)+(1-w)*(1-u)*v ≠ 0) →
    ∀ M : Finset ℝ², M ⊆ C → M.card = 4 →
    (∀ p q : ℝ², (M.filter fun z => z ∈ line[ℝ,p,q]).card ≤ 2) →
    (∀ m ∈ M, ∃ l : I → A, ∃ r : I → B,
      (∀ i ∈ T, m ∉ line[ℝ,(a i : ℝ²),(b i : ℝ²)] ∧
        (l i : ℝ²) ∈ line[ℝ,(b i : ℝ²),m] ∧ (r i : ℝ²) ∈ line[ℝ,(a i : ℝ²),m]) ∧
      ∀ i ∈ T, ∀ j ∈ T, (b i=b j ↔ l i=l j) ∧ (a i=a j ↔ r i=r j) ∧
        (a i=l j ↔ r i=b j)) →
    (∀ i ∈ T, ∀ j ∈ T,
      let L := fun u v w : Prop => (u → (v ↔ w)) ∧ (v → (u ↔ w))
      L (b i=b j) (c i=c j) (x i=x j) ∧ L (a i=a j) (c i=c j) (y i=y j) ∧
      L (a i=a j) (b i=b j) (z i=z j)) →
    (∀ i ∈ T, ∃ U ⊆ T, R ≤ U.card ∧
      (∀ j ∈ U, (x j,y j,z j) = (x i,y i,z i)) ∧
      Set.InjOn a U ∧ Set.InjOn b U ∧ Set.InjOn c U) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      τ * ((A ∪ B ∪ C).card : ℝ) ≤
        ((A ∪ B ∪ C).filter fun p => eval (fun i => p i) F = 0).card

/-- Extract a single color class for all three sides with loss at most 2^3.
The code for each side records ranks for all three inverse problems. -/
lemma synchronize {A B C : Finset ℝ²} {I : Type} [Fintype I]
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (cap : NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²))
    {a x : I → A} {b y : I → B} {c z : I → C}
    (data : (∀ i, (c i : ℝ²) ∉ line[ℝ,(a i : ℝ²),(b i : ℝ²)] ∧
      ∃ u v w : ℝ, u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1 ∧
        (x i : ℝ²) = AffineMap.lineMap (b i : ℝ²) (c i : ℝ²) u ∧
        (y i : ℝ²) = AffineMap.lineMap (a i : ℝ²) (c i : ℝ²) v ∧
        (z i : ℝ²) = AffineMap.lineMap (a i : ℝ²) (b i : ℝ²) w ∧
        w*u*(1-v)+(1-w)*(1-u)*v ≠ 0)) :
    ∃ T : Finset I, Fintype.card I ≤ 8 * T.card ∧ (∀ i ∈ T, ∀ j ∈ T,
      let L := fun u v w : Prop => (u → (v ↔ w)) ∧ (v → (u ↔ w))
      L (b i=b j) (c i=c j) (x i=x j) ∧ L (a i=a j) (c i=c j) (y i=y j) ∧
      L (a i=a j) (b i=b j) (z i=z j)) := by
  have ha : A ⊆ A ∪ B ∪ C := Finset.subset_union_left.trans Finset.subset_union_left
  have hb : B ⊆ A ∪ B ∪ C := Finset.subset_union_right.trans Finset.subset_union_left
  have hc : C ⊆ A ∪ B ∪ C := Finset.subset_union_right
  obtain ⟨f,hf⟩ := edge_colors cap hb hc ha bc ab.symm ac.symm b c x (by
    intro i
    obtain ⟨_,u,_,_,_,_,_,_,_,_,hx,_⟩ := data i
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨u,hx.symm⟩)
  obtain ⟨g,hg⟩ := edge_colors cap ha hc hb ac ab bc.symm a c y (by
    intro i
    obtain ⟨_,_,v,_,_,_,_,_,_,_,_,hy,_⟩ := data i
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨v,hy.symm⟩)
  obtain ⟨h,hh⟩ := edge_colors cap ha hb hc ab ac bc a b z (by
    intro i
    obtain ⟨_,_,_,w,_,_,_,_,_,_,_,_,hz,_⟩ := data i
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨w,hz.symm⟩)
  obtain ⟨T,_,big,matchAll⟩ := most_common Finset.univ (fun i => (f i,g i,h i))
  refine ⟨T,?_,?_⟩
  · simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using big
  · intro i hi j hj
    have eq := matchAll i hi j hj
    simp only [Prod.mk.injEq] at eq
    exact ⟨hf i j eq.1,hg i j eq.2.1,hh i j eq.2.2⟩

lemma density_transfer {δ n : ℝ} {i t u K : ℕ} (k : 0 < K)
    (dense : δ*n^3 ≤ i) (rankLoss : i ≤ 8*t) (loss : t ≤ K*u) :
    δ/(8*(K : ℝ))*n^3 ≤ u := by
  have a : (i : ℝ) ≤ 8*(K*u : ℕ) := by
    exact_mod_cast (rankLoss.trans (Nat.mul_le_mul_left _ loss))
  rw [Nat.cast_mul] at a
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (dense.trans a).trans_eq (by ring)

/-- First choose the threshold from H2 at fixed density. Only then do we
invoke H1 at the possibly smaller density which depends on that threshold. -/
lemma triangle_capture (h1 : H1) (h2 : H2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ,
    ∀ A B C : Finset ℝ², Disjoint A B → Disjoint A C → Disjoint B C →
    N ≤ (A ∪ B ∪ C).card → NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) →
    ∀ I : Type, ∀ [Fintype I], ∀ (a x : I → A) (b y : I → B) (c z : I → C),
    δ * ((A ∪ B ∪ C).card : ℝ)^3 ≤ Fintype.card I →
    Function.Injective (fun i => (a i,b i,c i)) →
    (∀ i, (c i : ℝ²) ∉ line[ℝ,(a i : ℝ²),(b i : ℝ²)] ∧
      ∃ u v w : ℝ, u ≠ 0 ∧ u ≠ 1 ∧ v ≠ 0 ∧ v ≠ 1 ∧ w ≠ 0 ∧ w ≠ 1 ∧
        (x i : ℝ²) = AffineMap.lineMap (b i : ℝ²) (c i : ℝ²) u ∧
        (y i : ℝ²) = AffineMap.lineMap (a i : ℝ²) (c i : ℝ²) v ∧
        (z i : ℝ²) = AffineMap.lineMap (a i : ℝ²) (b i : ℝ²) w ∧
        w*u*(1-v)+(1-w)*(1-u)*v ≠ 0) →
    ∀ M : Finset ℝ², M ⊆ C → M.card = 4 →
    (∀ p q : ℝ², (M.filter fun z => z ∈ line[ℝ,p,q]).card ≤ 2) →
    (∀ m ∈ M, ∃ l : I → A, ∃ r : I → B,
      (∀ i, m ∉ line[ℝ,(a i : ℝ²),(b i : ℝ²)] ∧
        (l i : ℝ²) ∈ line[ℝ,(b i : ℝ²),m] ∧ (r i : ℝ²) ∈ line[ℝ,(a i : ℝ²),m]) ∧
      ∀ i, ∀ j, (b i=b j ↔ l i=l j) ∧ (a i=a j ↔ r i=r j) ∧
        (a i=l j ↔ r i=b j)) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      τ * ((A ∪ B ∪ C).card : ℝ) ≤
        ((A ∪ B ∪ C).filter fun p => eval (fun i => p i) F = 0).card := by
  obtain ⟨R,hr,d₂,τ₂,ht₂,N₂,large⟩ := h2 (δ/(8*((2 : ℕ) : ℝ))) (by positivity)
  obtain ⟨d₁,τ₁,ht₁,N₁,small⟩ := h1 (δ/(8*((2*R : ℕ) : ℝ))) (by positivity)
  refine ⟨max d₁ d₂,min τ₁ τ₂,lt_min ht₁ ht₂,max N₁ N₂,?_⟩
  intro A B C ab ac bc n cap I inst a x b y c z dense inj data M sub four gen frame
  obtain ⟨T,big,latin⟩ := synchronize ab ac bc cap data
  have inherited (U : Finset I) : (∀ m ∈ M, ∃ l : I → A, ∃ r : I → B,
      (∀ i ∈ U, m ∉ line[ℝ,(a i : ℝ²),(b i : ℝ²)] ∧
        (l i : ℝ²) ∈ line[ℝ,(b i : ℝ²),m] ∧ (r i : ℝ²) ∈ line[ℝ,(a i : ℝ²),m]) ∧
      ∀ i ∈ U, ∀ j ∈ U, (b i=b j ↔ l i=l j) ∧ (a i=a j ↔ r i=r j) ∧
        (a i=l j ↔ r i=b j)) := by
    intro m hm
    obtain ⟨l,r,points,matchAll⟩ := frame m hm
    exact ⟨l,r,fun i _ => points i,fun i _ j _ => matchAll i j⟩
  have latinSub (U : Finset I) (s : U ⊆ T) : (∀ i ∈ U, ∀ j ∈ U,
      let L := fun u v w : Prop => (u → (v ↔ w)) ∧ (v → (u ↔ w))
      L (b i=b j) (c i=c j) (x i=x j) ∧ L (a i=a j) (c i=c j) (y i=y j) ∧
      L (a i=a j) (b i=b j) (z i=z j)) :=
    fun i hi j hj => latin i (s hi) j (s hj)
  rcases fibers T (fun i => (x i,y i,z i)) R with ⟨U,s,loss,one⟩|⟨U,s,loss,many⟩
  · have hU := density_transfer (by positivity : 0 < 2*R) dense big loss
    obtain ⟨F,hf,fd,capture⟩ := small A B C ab ac bc ((le_max_left _ _).trans n) cap
      I U a x b y c z hU inj (fun i _ => data i) M sub four gen (inherited U) (latinSub U s) one
    exact ⟨F,hf,fd.trans (le_max_left _ _),
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans capture⟩
  · have hU := density_transfer (by decide : 0 < (2 : ℕ)) dense big loss
    have ls := latinSub U s
    obtain ⟨F,hf,fd,capture⟩ := large A B C ab ac bc ((le_max_right _ _).trans n) cap
      I U a x b y c z hU inj (fun i _ => data i) M sub four gen (inherited U) ls
      (coordinate_matchings inj ls many)
    exact ⟨F,hf,fd.trans (le_max_right _ _),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans capture⟩

/-- Count all witnesses by a dependent sum. The same four original centers
supply partial bijections on the input coordinates for every retained row. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 η κ hη hκ
  let δ := κ*(η/64)^4*(η/2)
  obtain ⟨d,τ,ht,N,h⟩ := triangle_capture h1 h2 δ (by dsimp [δ]; positivity)
  refine ⟨1,4,d,τ,ht,N,?_⟩
  intro A B C ab ac bc n cap c₁ c₂ _ M sub four gen _ f matching P dense witness
  choose Z w hw0 hw1 hz S hs sc₁ sc₂ marked wit using fun e : P => witness e e.2
  let I := Σ e : P, ↥(S e)
  let a (i : I) : A := i.1.val.1
  let b (i : I) : B := i.1.val.2
  let c (i : I) : C := i.2.val
  let z (i : I) : C := Z i.1
  choose x y u v u0 u1 v0 v1 hx hy det mates using fun i : I =>
    (wit i.1 (c i) i.2.2).2
  have inj : Function.Injective (fun i : I => (a i,b i,c i)) := by
    rintro ⟨e,r⟩ ⟨e',r'⟩ heq
    have he : e = e' := Subtype.ext (Prod.ext (congrArg (fun t : A × B × C => t.1) heq)
      (congrArg (fun t : A × B × C => t.2.1) heq))
    subst e'
    have hr : r = r' := Subtype.ext (congrArg (fun t : A × B × C => t.2.2) heq)
    subst r'
    rfl
  let L : ℝ := (A ∪ B ∪ C).card
  have big : δ*L^3 ≤ Fintype.card I := by
    have lp : 0 ≤ L := Nat.cast_nonneg _
    calc
      _ = (κ*(η/64)^4 * L^2)* ((η/2)*L) := by dsimp [δ]; ring
      _ ≤ (P.card:ℝ)*((η/2)*L) := mul_le_mul_of_nonneg_right dense (by positivity)
      _ = ∑ _e : P, (η/2)*L := by rw [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
      _ ≤ ∑ e : P, ((S e).card : ℝ) := Finset.sum_le_sum fun e _ => hs e
      _ = (Fintype.card I : ℝ) := by simp [I,Fintype.card_sigma]
  refine h A B C ab ac bc n cap I a x b y c z big inj ?_ M sub four gen ?_
  · intro i
    exact ⟨(wit i.1 (c i) i.2.2).1,u i,v i,w i.1,u0 i,u1 i,v0 i,v1 i,hw0 i.1,hw1 i.1,
      hx i,hy i,hz i.1,det i⟩
  intro m hm
  choose t tm te using fun e : P => marked e m hm
  let g (i : I) : I := ⟨i.1,⟨t i.1,tm i.1⟩⟩
  have at_m (i : I) : (c (g i) : ℝ²) = m := te i.1
  have ok (i : I) : f m (a i) (y (g i)) ∧ f m (x (g i)) (b i) := by
    have hv := mates (g i) (show (c (g i) : ℝ²) ∈ M by rw [at_m]; exact hm)
    change f (c (g i)) (a i) (y (g i)) ∧ f (c (g i)) (x (g i)) (b i) at hv
    rw [at_m] at hv
    exact hv
  refine ⟨fun i => x (g i), fun i => y (g i),?_,?_⟩
  · intro i
    rw [← at_m i]
    exact ⟨(wit i.1 (c (g i)) (g i).2.2).1,
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_,(hx (g i)).symm⟩,
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨_,(hy (g i)).symm⟩⟩
  · intro i j
    obtain ⟨detY,detX⟩ := matching m hm
    dsimp only
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro e
      exact Subtype.ext (detX _ _ _
        (show f m (x (g i)) (b j) by rw [←e]; exact (ok i).2) (ok j).2)
    · intro e
      exact Subtype.ext (detY _ _ _
        (show f m (x (g j)) (b i) by rw [←e]; exact (ok i).2) (ok j).2)
    · intro e
      exact Subtype.ext (detY _ _ _
        (show f m (a j) (y (g i)) by rw [←e]; exact (ok i).1) (ok j).1)
    · intro e
      exact Subtype.ext (detX _ _ _
        (show f m (a i) (y (g j)) by rw [←e]; exact (ok i).1) (ok j).1)
    · intro e
      exact Subtype.ext (detY _ _ _
        (show f m (x (g j)) (y (g i)) by rw [←e]; exact (ok i).1) (ok j).2)
    · intro e
      exact Subtype.ext (detX _ _ _
        (show f m (a i) (b j) by rw [←e]; exact (ok i).1) (ok j).2)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
