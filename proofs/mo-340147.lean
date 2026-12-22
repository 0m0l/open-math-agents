import OMAStatements.S_mo_340147
import Mathlib

-- Problem: mo-340147
-- Upstream: https://mathoverflow.net/questions/340147
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_340147

namespace OMAProof340147

/-! ### Deformations -/

theorem foldl_add_sum {α : Type} (f : α → Int) (l : List α) :
    ∀ init : Int, l.foldl (fun acc c => acc + f c) init = init + (l.map f).sum := by
  induction l with
  | nil => intro init; simp
  | cons a t ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring

theorem filter_sum {α : Type} (f : α → Int) (p : α → Bool) (l : List α) :
    ((l.filter p).map f).sum = (l.map (fun c => if p c = true then f c else 0)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : p a = true
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

def sgn (X : CellComplex) (c : X.cells) : Int := if X.dim c % 2 = 0 then (1 : Int) else (-1 : Int)

theorem euler_sum (X : CellComplex) (A : Subcomplex X) :
    eulerChar X A = (X.enum.map (fun c => if A.mem c = true then sgn X c else 0)).sum := by
  have h := foldl_add_sum (sgn X) (X.enum.filter (fun c => A.mem c)) 0
  rw [filter_sum, zero_add] at h
  exact h

theorem sub_ext {X : CellComplex} {A B : Subcomplex X} (h : ∀ c, A.mem c = B.mem c) : A = B := by
  cases A; cases B
  have := funext h
  simp only at this
  subst this
  rfl

theorem exp_mem {X : CellComplex} {A B : Subcomplex X} {a b : X.cells}
    (h : ∀ c : X.cells,
      B.mem c = (A.mem c || @decide (c = a) (X.decEq c a) || @decide (c = b) (X.decEq c b)))
    (c : X.cells) : B.mem c = true ↔ A.mem c = true ∨ c = a ∨ c = b := by
  rw [h c]; simp [or_assoc]

theorem euler_exp {X : CellComplex} {A B : Subcomplex X} (h : ElemExpansion X A B) :
    eulerChar X A = eulerChar X B := by
  obtain ⟨a, b, ha, hb, hd, hf, h1, h2, h3⟩ := h
  letI := X.decEq
  rw [euler_sum, euler_sum, ← List.sum_toFinset _ X.enum_nodup, ← List.sum_toFinset _ X.enum_nodup]
  have hab : a ≠ b := by rintro rfl; omega
  have key : ∀ c, (if B.mem c = true then sgn X c else 0) =
      (if A.mem c = true then sgn X c else 0) + ((if c = a then sgn X c else 0)
        + (if c = b then sgn X c else 0)) := by
    intro c
    have hm := exp_mem h3 c
    by_cases hca : c = a
    · subst hca
      have : B.mem c = true := hm.2 (Or.inr (Or.inl rfl))
      simp [this, ha, hab]
    · by_cases hcb : c = b
      · subst hcb
        have : B.mem c = true := hm.2 (Or.inr (Or.inr rfl))
        simp [this, hb, hca]
      · have : B.mem c = true ↔ A.mem c = true := by rw [hm]; simp [hca, hcb]
        simp [this, hca, hcb]
  have hs : sgn X a + sgn X b = 0 := by
    unfold sgn; rw [hd]; split_ifs <;> first | omega | rfl
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', List.mem_toFinset, X.enum_complete,
    if_true]
  omega

theorem euler_inv {X : CellComplex} {A B : Subcomplex X} (h : FormalDeformation X A B) :
    eulerChar X A = eulerChar X B := by
  induction h with
  | refl => rfl
  | step h _ ih =>
    rcases h with h | h
    · exact (euler_exp h).trans ih
    · exact (euler_exp h).symm.trans ih

theorem fd_trans {X : CellComplex} {A B C : Subcomplex X} (h : FormalDeformation X A B)
    (h' : FormalDeformation X B C) : FormalDeformation X A C := by
  induction h with
  | refl => exact h'
  | step h _ ih => exact .step h (ih h')

theorem fd_symm {X : CellComplex} {A B : Subcomplex X} (h : FormalDeformation X A B) :
    FormalDeformation X B A := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact fd_trans ih (.step (Or.symm h) (.refl _))

theorem batch {X : CellComplex} {ι : Type} (a b : ι → X.cells) (r : ι → Nat)
    (B : Subcomplex X) : ∀ (L : List ι) (A : Subcomplex X),
    (∀ i ∈ L, A.mem (a i) = false ∧ A.mem (b i) = false) →
    (∀ i ∈ L, X.dim (b i) = X.dim (a i) + 1 ∧ X.face (a i) (b i)) →
    L.Pairwise (fun i j => a j ≠ a i ∧ b j ≠ b i ∧ a j ≠ b i ∧ b j ≠ a i) →
    L.Pairwise (fun i j => r i ≤ r j) →
    (∀ i ∈ L, ∀ c, X.face c (b i) → c ≠ b i → c ≠ a i →
      A.mem c = true ∨ ∃ j ∈ L, r j < r i ∧ (c = a j ∨ c = b j)) →
    (∀ i ∈ L, ∀ c, X.face c (a i) → c ≠ a i →
      A.mem c = true ∨ ∃ j ∈ L, r j < r i ∧ (c = a j ∨ c = b j)) →
    (∀ c, B.mem c = true ↔ A.mem c = true ∨ ∃ i ∈ L, c = a i ∨ c = b i) →
    FormalDeformation X A B := by
  intro L
  induction L with
  | nil =>
    intro A _ _ _ _ _ _ hB
    have : A = B := sub_ext (fun c => by
      have := hB c
      simp only [List.not_mem_nil, false_and, exists_false, or_false] at this
      exact (Bool.eq_iff_iff.2 this).symm)
    subst this
    exact .refl _
  | cons i L ih =>
    intro A hA hd hne hr hb ha hB
    rw [List.pairwise_cons] at hne hr
    have hi : i ∈ i :: L := List.mem_cons_self
    have nolt : ∀ j ∈ i :: L, ¬ r j < r i := by
      intro j hj hlt
      rcases List.mem_cons.1 hj with rfl | hj
      · omega
      · have := hr.1 j hj; omega
    have hb0 : ∀ c, X.face c (b i) → c ≠ b i → c ≠ a i → A.mem c = true := by
      intro c h1 h2 h3
      rcases hb i hi c h1 h2 h3 with h | ⟨j, hj, hlt, _⟩
      · exact h
      · exact absurd hlt (nolt j hj)
    have ha0 : ∀ c, X.face c (a i) → c ≠ a i → A.mem c = true := by
      intro c h1 h2
      rcases ha i hi c h1 h2 with h | ⟨j, hj, hlt, _⟩
      · exact h
      · exact absurd hlt (nolt j hj)
    let m : X.cells → Bool := fun c =>
      (A.mem c || @decide (c = a i) (X.decEq c (a i)) || @decide (c = b i) (X.decEq c (b i)))
    have hm : ∀ c, m c = true ↔ A.mem c = true ∨ c = a i ∨ c = b i := by
      intro c; simp [m, or_assoc]
    let A' : Subcomplex X := ⟨m, by
      intro x y hy hf
      rw [hm] at hy ⊢
      rcases hy with hy | rfl | rfl
      · exact Or.inl (A.closed hy hf)
      · by_cases h : x = a i
        · exact Or.inr (Or.inl h)
        · exact Or.inl (ha0 x hf h)
      · by_cases h : x = a i
        · exact Or.inr (Or.inl h)
        · by_cases h' : x = b i
          · exact Or.inr (Or.inr h')
          · exact Or.inl (hb0 x hf h' h)⟩
    have hm' : ∀ c, A'.mem c = true ↔ A.mem c = true ∨ c = a i ∨ c = b i := hm
    have hstep : ElemStep X A A' := Or.inl ⟨a i, b i, (hA i hi).1, (hA i hi).2, (hd i hi).1,
      (hd i hi).2, hb0, ha0, fun c => rfl⟩
    refine .step hstep (ih A' ?_ ?_ hne.2 hr.2 ?_ ?_ ?_)
    · intro j hj
      have hj' := List.mem_cons_of_mem i hj
      have h := hne.1 j hj
      constructor
      · rw [← Bool.not_eq_true, hm']
        simp [(hA j hj').1, h.1, h.2.2.1]
      · rw [← Bool.not_eq_true, hm']
        simp [(hA j hj').2, h.2.1, h.2.2.2]
    · intro j hj; exact hd j (List.mem_cons_of_mem i hj)
    · intro j hj c h1 h2 h3
      rw [hm']
      rcases hb j (List.mem_cons_of_mem i hj) c h1 h2 h3 with h | ⟨k, hk, hlt, h⟩
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨k, hk, hlt, h⟩
    · intro j hj c h1 h2
      rw [hm']
      rcases ha j (List.mem_cons_of_mem i hj) c h1 h2 with h | ⟨k, hk, hlt, h⟩
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨k, hk, hlt, h⟩
    · intro c
      rw [hB, hm']
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem cover_exp {Z Y : CellComplex} {d : Nat} {g : CellMap Z Y} (hc : FiniteCovering d g)
    {A B : Subcomplex Y} (h : ElemExpansion Y A B) :
    FormalDeformation Z (pullbackSub g A) (pullbackSub g B) := by
  obtain ⟨a, b, ha, hb, hd, hf, h1, h2, h3⟩ := h
  have hmem := exp_mem h3
  let bb : Fin d → Z.cells := fun k => (hc.fiber b k).1
  have hbb : ∀ k, g.toFun (bb k) = b := fun k => (hc.fiber b k).2
  have hbinj : ∀ k l, bb k = bb l → k = l := by
    intro k l h
    have : hc.fiber b k = hc.fiber b l := Subtype.ext h
    rw [← hc.fiber_left_inv b k, this, hc.fiber_left_inv]
  have hbsurj : ∀ z, g.toFun z = b → ∃ k, z = bb k := by
    intro z hz
    exact ⟨hc.fiberInv b ⟨z, hz⟩, by simp only [bb]; rw [hc.fiber_right_inv]⟩
  have hl : ∀ k, ∃ z' : Z.cells, (Z.face z' (bb k) ∧ g.toFun z' = a) ∧
      ∀ w : Z.cells, Z.face w (bb k) → g.toFun w = a → w = z' := fun k =>
    hc.unique_face_lift (bb k) a (by rw [hbb]; exact hf)
  choose aa haa hau using hl
  have hab : a ≠ b := by rintro rfl; omega
  have hainj : ∀ k l, aa k = aa l → k = l := by
    intro k l h
    obtain ⟨z, -, hz⟩ := hc.unique_coface_lift (aa k) b (by rw [(haa k).2]; exact hf)
    apply hbinj
    rw [hz _ (haa k).1 (hbb k), hz (bb l) (by rw [h]; exact (haa l).1) (hbb l)]
  refine batch aa bb (fun _ => 0) _ (List.finRange d) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _
    exact ⟨by simp only [pullbackSub]; rw [(haa i).2]; exact ha,
      by simp only [pullbackSub]; rw [hbb i]; exact hb⟩
  · intro i _
    refine ⟨?_, (haa i).1⟩
    rw [← g.map_dim, ← g.map_dim, hbb, (haa i).2, hd]
  · refine (List.nodup_finRange d).imp ?_
    intro i j hij
    refine ⟨fun h => hij (hainj _ _ h).symm, fun h => hij (hbinj _ _ h).symm, fun h => hab ?_,
      fun h => hab ?_⟩
    · rw [← (haa j).2, h, hbb]
    · rw [← hbb j, h, (haa i).2]
  · exact (List.nodup_finRange d).imp (fun _ => le_refl _)
  · intro i _ c hcf hcb hca
    left
    have hlt := Z.face_dim_lt hcf hcb
    have hgf := g.map_face hcf
    rw [hbb] at hgf
    refine h1 _ hgf ?_ ?_
    · intro h; rw [← g.map_dim, ← g.map_dim, hbb, h] at hlt; omega
    · intro h; exact hca (hau i c hcf h)
  · intro i _ c hcf hca
    left
    have hlt := Z.face_dim_lt hcf hca
    have hgf := g.map_face hcf
    rw [(haa i).2] at hgf
    refine h2 _ hgf ?_
    intro h; rw [← g.map_dim, ← g.map_dim, (haa i).2, h] at hlt; omega
  · intro c
    simp only [pullbackSub]
    rw [hmem]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro (h | h)
      · obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hc.unique_coface_lift c b (by rw [h]; exact hf)
        obtain ⟨k, rfl⟩ := hbsurj z hz2
        exact ⟨k, List.mem_finRange k, Or.inl (hau k c hz1 h)⟩
      · obtain ⟨k, rfl⟩ := hbsurj c h
        exact ⟨k, List.mem_finRange k, Or.inr rfl⟩
    · rintro ⟨k, -, rfl | rfl⟩
      · exact Or.inl (haa k).2
      · exact Or.inr (hbb k)

theorem prod_exp {Y : CellComplex} (F : CellComplex)
    {A B : Subcomplex Y} (h : ElemExpansion Y A B) :
    FormalDeformation (prodComplex Y F) (prodSub Y F A) (prodSub Y F B) := by
  obtain ⟨a, b, ha, hb, hd, hf, h1, h2, h3⟩ := h
  have hmem := exp_mem h3
  have hab : a ≠ b := by rintro rfl; omega
  let L := F.enum.mergeSort (fun x y => decide (F.dim x ≤ F.dim y))
  have hperm : L.Perm F.enum := List.mergeSort_perm _ _
  have hL : ∀ f, f ∈ L := fun f => hperm.mem_iff.2 (F.enum_complete f)
  have hnd : L.Nodup := hperm.nodup_iff.2 F.enum_nodup
  have hsort : L.Pairwise (fun x y => F.dim x ≤ F.dim y) := by
    have := List.pairwise_mergeSort (le := fun x y => decide (F.dim x ≤ F.dim y))
      (by intro x y z; simp only [decide_eq_true_eq]; omega)
      (by intro x y; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) F.enum
    exact this.imp (fun h => by simpa using h)
  refine batch (X := prodComplex Y F) (fun f : F.cells => ((a, f) : Y.cells × F.cells))
    (fun f : F.cells => ((b, f) : Y.cells × F.cells)) F.dim _ L _ ?_ ?_ ?_ hsort ?_ ?_ ?_
  · intro i _; exact ⟨ha, hb⟩
  · intro i _
    refine ⟨?_, hf, F.face_refl i⟩
    show Y.dim b + F.dim i = Y.dim a + F.dim i + 1
    omega
  · refine hnd.imp ?_
    intro i j hij
    refine ⟨fun h => hij (Prod.mk.inj h).2.symm, fun h => hij (Prod.mk.inj h).2.symm,
      fun h => hab (Prod.mk.inj h).1, fun h => hab (Prod.mk.inj h).1.symm⟩
  · rintro i _ ⟨c, f⟩ ⟨hc1, hc2⟩ hcb hca
    by_cases e1 : c = b
    · subst e1
      right
      exact ⟨f, hL f, F.face_dim_lt hc2 (fun e => hcb (Prod.ext rfl e)), Or.inr rfl⟩
    · by_cases e2 : c = a
      · subst e2
        right
        exact ⟨f, hL f, F.face_dim_lt hc2 (fun e => hca (Prod.ext rfl e)), Or.inl rfl⟩
      · exact Or.inl (h1 c hc1 e1 e2)
  · rintro i _ ⟨c, f⟩ ⟨hc1, hc2⟩ hca
    by_cases e2 : c = a
    · subst e2
      right
      exact ⟨f, hL f, F.face_dim_lt hc2 (fun e => hca (Prod.ext rfl e)), Or.inl rfl⟩
    · exact Or.inl (h2 c hc1 e2)
  · rintro ⟨c, f⟩
    refine (hmem c).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro (rfl | rfl)
      · exact ⟨f, hL f, Or.inl rfl⟩
      · exact ⟨f, hL f, Or.inr rfl⟩
    · rintro ⟨k, -, h | h⟩
      · exact Or.inl (Prod.mk.inj h).1
      · exact Or.inr (Prod.mk.inj h).1

theorem fd_map {X Y : CellComplex} (φ : Subcomplex X → Subcomplex Y)
    (hφ : ∀ A B, ElemExpansion X A B → FormalDeformation Y (φ A) (φ B))
    {A B : Subcomplex X} (h : FormalDeformation X A B) : FormalDeformation Y (φ A) (φ B) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih =>
    rcases h with h | h
    · exact fd_trans (hφ _ _ h) ih
    · exact fd_trans (fd_symm (hφ _ _ h)) ih

theorem interval_exp : ElemExpansion intervalComplex leftVertexSub (fullSub intervalComplex) := by
  refine ⟨(1 : Fin 3), (2 : Fin 3), rfl, rfl, rfl, Or.inr rfl, ?_, ?_, ?_⟩
  · intro (c : Fin 3) _ h2 h3
    fin_cases c
    · rfl
    · exact absurd rfl h3
    · exact absurd rfl h2
  · intro (c : Fin 3) h1 h2
    rcases h1 with h | h
    · exact absurd h h2
    · exact absurd h (by decide)
  · intro (c : Fin 3)
    fin_cases c <;> rfl

/-! ### The group ring -/

instance grp (G : GroupData) : Group G.G where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

noncomputable def phi0 (G : GroupData) (l : List (Int × G.G)) : MonoidAlgebra ℤ G.G :=
  (l.map (fun p => MonoidAlgebra.single p.2 p.1)).sum

theorem phi0_nil (G : GroupData) : phi0 G [] = 0 := rfl
theorem phi0_cons (G : GroupData) (p : Int × G.G) (l : List (Int × G.G)) :
    phi0 G (p :: l) = MonoidAlgebra.single p.2 p.1 + phi0 G l := by simp [phi0]
theorem phi0_append (G : GroupData) (l l' : List (Int × G.G)) :
    phi0 G (l ++ l') = phi0 G l + phi0 G l' := by simp [phi0]

theorem zg_shift (G : GroupData) (l : List (Int × G.G)) (g : G.G) : ∀ init : Int,
    l.foldl (fun acc p => @ite _ (p.2 = g) (G.decEq p.2 g) (acc + p.1) acc) init =
      init + zgCoeff G l g := by
  induction l with
  | nil => intro init; simp [zgCoeff]
  | cons hd tl ih =>
    intro init
    simp only [zgCoeff, List.foldl_cons]
    rw [ih, ih (@ite _ (hd.2 = g) (G.decEq hd.2 g) (0 + hd.1) 0)]
    split <;> omega

theorem phi0_coeff (G : GroupData) (l : List (Int × G.G)) (g : G.G) :
    (phi0 G l).coeff g = zgCoeff G l g := by
  classical
  induction l with
  | nil => simp [phi0, zgCoeff]
  | cons hd tl ih =>
    have h2 : zgCoeff G (hd :: tl) g = (if hd.2 = g then hd.1 else 0) + zgCoeff G tl g := by
      have := zg_shift G tl g (@ite _ (hd.2 = g) (G.decEq hd.2 g) (0 + hd.1) 0)
      simp only [zgCoeff, List.foldl_cons] at this ⊢
      rw [this]
      by_cases h : hd.2 = g <;> simp [h]
    rw [phi0_cons, h2, ← ih, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.coeff_single_apply]

noncomputable def phi (G : GroupData) : ZG G → MonoidAlgebra ℤ G.G :=
  Quot.lift (phi0 G) (fun a b h => MonoidAlgebra.ext (Finsupp.ext (fun g => by
    rw [phi0_coeff, phi0_coeff]; exact h g)))

theorem phi_inj {G : GroupData} {x y : ZG G} (h : phi G x = phi G y) : x = y := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b =>
  apply Quot.sound
  intro g
  have h' : phi0 G a = phi0 G b := h
  rw [← phi0_coeff, ← phi0_coeff, h']

section
local instance iZero (G : GroupData) : Zero (ZG G) := ⟨ZG.zero G⟩
local instance iOne (G : GroupData) : One (ZG G) := ⟨ZG.one G⟩
local instance iAdd (G : GroupData) : Add (ZG G) := ⟨ZG.add⟩
local instance iNeg (G : GroupData) : Neg (ZG G) := ⟨ZG.neg⟩
local instance iMul (G : GroupData) : Mul (ZG G) := ⟨ZG.mul⟩

theorem phi_zero (G : GroupData) : phi G 0 = 0 := rfl
theorem phi_one (G : GroupData) : phi G 1 = 1 := by
  show phi0 G [(1, G.one)] = 1
  rw [phi0_cons, phi0_nil, add_zero]
  rfl
theorem phi_add {G : GroupData} (x y : ZG G) : phi G (x + y) = phi G x + phi G y := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b => exact phi0_append G a b
theorem phi_neg {G : GroupData} (x : ZG G) : phi G (-x) = - phi G x := by
  induction x using Quot.ind with
  | _ a =>
  show phi0 G (a.map fun p => (-p.1, p.2)) = - phi0 G a
  induction a with
  | nil => simp [phi0]
  | cons hd tl ih =>
    rw [List.map_cons, phi0_cons, phi0_cons, ih, MonoidAlgebra.single_neg, neg_add]
theorem phi_mul {G : GroupData} (x y : ZG G) : phi G (x * y) = phi G x * phi G y := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b =>
  show phi0 G (a.flatMap fun p₁ => b.map fun p₂ => (p₁.1 * p₂.1, G.mul p₁.2 p₂.2)) =
    phi0 G a * phi0 G b
  induction a with
  | nil => simp [phi0]
  | cons hd tl ih =>
    rw [List.flatMap_cons, phi0_append, ih, phi0_cons, add_mul]
    congr 1
    clear ih
    induction b with
    | nil => simp [phi0]
    | cons b bs ihb =>
      rw [List.map_cons, phi0_cons, phi0_cons, ihb, mul_add, MonoidAlgebra.single_mul_single]
      rfl

instance zgRing (G : GroupData) : Ring (ZG G) := Ring.ofMinimalAxioms
  (fun a b c => phi_inj (by simp only [phi_add, add_assoc]))
  (fun a => phi_inj (by simp only [phi_add, phi_zero, zero_add]))
  (fun a => phi_inj (by simp only [phi_add, phi_neg, phi_zero, neg_add_cancel]))
  (fun a b c => phi_inj (by simp only [phi_mul, mul_assoc]))
  (fun a => phi_inj (by simp only [phi_mul, phi_one, one_mul]))
  (fun a => phi_inj (by simp only [phi_mul, phi_one, mul_one]))
  (fun a b c => phi_inj (by simp only [phi_mul, phi_add, mul_add]))
  (fun a b c => phi_inj (by simp only [phi_mul, phi_add, add_mul]))

end

abbrev M (n : Nat) (G : GroupData) := Matrix (Fin n) (Fin n) (ZG G)

theorem zgSum_eq {G : GroupData} : ∀ (n : Nat) (f : Fin n → ZG G), zgSum n f = ∑ i, f i
  | 0, f => by simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← zgSum_eq n]; rfl

def toM {n : Nat} {G : GroupData} (A : Mat n G) : M n G := A
def gm {n : Nat} {G : GroupData} (A : «GL» n G) : M n G := A.mat
def gi {n : Nat} {G : GroupData} (A : «GL» n G) : M n G := A.inv
def eM {n : Nat} {G : GroupData} (i j : Fin n) (r : ZG G) : M n G := elemMat i j r
def dM {n : Nat} {G : GroupData} (i : Fin n) (s : Bool) (g : G.G) : M n G := diagUnitMat i s g
def sM {n : Nat} {G : GroupData} (A : M n G) : M (n + 1) G := stabMat A

theorem matMul_eq {n : Nat} {G : GroupData} (A B : Mat n G) :
    toM (matMul A B) = toM A * toM B := by
  ext i j
  rw [Matrix.mul_apply]
  exact zgSum_eq n _

theorem matId_eq (n : Nat) (G : GroupData) : toM (matId n G) = 1 := by
  ext i j
  rw [Matrix.one_apply]; rfl

theorem gl_li {n : Nat} {G : GroupData} (A : «GL» n G) : gi A * gm A = 1 :=
  (matMul_eq A.inv A.mat).symm.trans ((congrArg toM A.left_inv).trans (matId_eq n G))
theorem gl_ri {n : Nat} {G : GroupData} (A : «GL» n G) : gm A * gi A = 1 :=
  (matMul_eq A.mat A.inv).symm.trans ((congrArg toM A.right_inv).trans (matId_eq n G))

def mkGL {n : Nat} {G : GroupData} (A B : M n G) (h : B * A = 1) (h' : A * B = 1) : «GL» n G :=
  ⟨A, B, (matMul_eq B A).trans (h.trans (matId_eq n G).symm),
    (matMul_eq A B).trans (h'.trans (matId_eq n G).symm)⟩

theorem gl_ext {n : Nat} {G : GroupData} {A B : «GL» n G} (h : A.mat = B.mat) : A = B := by
  have h0 : gm A = gm B := h
  have h1 := gl_li A
  rw [h0] at h1
  have h3 : gi A = gi B := left_inv_eq_right_inv h1 (gl_ri B)
  have : A.inv = B.inv := h3
  cases A; cases B
  simp only at h this
  subst h this
  rfl

/-! ### Elementary matrices -/

theorem elemMat_eq {n : Nat} {G : GroupData} (i j : Fin n) (h : i ≠ j) (r : ZG G) :
    (eM i j r : M n G) = 1 + Matrix.single i j r := by
  ext a b
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  show (if a = i ∧ b = j then r else if a = b then (1 : ZG G) else 0) = _
  by_cases h1 : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp [h]
  · have h2 : ¬ (i = a ∧ j = b) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
    rw [if_neg h1, if_neg h2, add_zero]

theorem diagUnit_eq {n : Nat} {G : GroupData} (i : Fin n) (s : Bool) (g : G.G) :
    (dM i s g : M n G) =
      Matrix.diagonal (fun a => if a = i then ZG.signedUnit G s g else 1) := by
  ext a b
  rw [Matrix.diagonal_apply]
  show (if a = i ∧ b = i then ZG.signedUnit G s g else if a = b then (1 : ZG G) else 0) = _
  by_cases h : a = b
  · subst h; simp
  · have : ¬ (a = i ∧ b = i) := by rintro ⟨rfl, rfl⟩; exact h rfl
    simp [h, this]

def El (n : Nat) (G : GroupData) : Submonoid (M n G) :=
  Submonoid.closure ({m | ∃ i j r, i ≠ j ∧ m = (eM i j r : M n G)} ∪
    {m | ∃ i s g, m = (dM i s g : M n G)})

theorem El_elem {n : Nat} {G : GroupData} {i j : Fin n} (h : i ≠ j) (r : ZG G) :
    (1 + Matrix.single i j r : M n G) ∈ El n G :=
  Submonoid.subset_closure (Or.inl ⟨i, j, r, h, (elemMat_eq i j h r).symm⟩)

theorem El_diag {n : Nat} {G : GroupData} (i : Fin n) (s : Bool) (g : G.G) :
    (Matrix.diagonal (fun a => if a = i then ZG.signedUnit G s g else 1) : M n G) ∈ El n G :=
  Submonoid.subset_closure (Or.inr ⟨i, s, g, (diagUnit_eq i s g).symm⟩)

theorem signed_inv (G : GroupData) (s : Bool) (g : G.G) :
    ZG.signedUnit G s g * ZG.signedUnit G s (G.inv g) = 1 := by
  show Quot.mk (zgRel G) [(_ * _, G.mul g (G.inv g))] = Quot.mk (zgRel G) [(1, G.one)]
  rw [G.mul_inv]
  cases s <;> rfl

theorem signed_inv' (G : GroupData) (s : Bool) (g : G.G) :
    ZG.signedUnit G s (G.inv g) * ZG.signedUnit G s g = 1 := by
  show Quot.mk (zgRel G) [(_ * _, G.mul (G.inv g) g)] = Quot.mk (zgRel G) [(1, G.one)]
  rw [G.inv_mul]
  cases s <;> rfl

theorem El_rel {n : Nat} {G : GroupData} {m : M n G} (hm : m ∈ El n G) :
    IsUnit m ∧ ∀ A B : «GL» n G, gm B = m * gm A → WhRel G ⟨n, B⟩ ⟨n, A⟩ := by
  induction hm using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, r, hij, rfl⟩ | ⟨i, s, g, rfl⟩
    · constructor
      · rw [elemMat_eq i j hij]
        have hz : ∀ u v : ZG G, (Matrix.single i j u * Matrix.single i j v : M n G) = 0 :=
          fun u v => Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
        have h0 : (Matrix.single i j r + Matrix.single i j (-r) : M n G) = 0 := by
          rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
        refine ⟨⟨_, 1 + Matrix.single i j (-r), ?_, ?_⟩, rfl⟩
        · rw [mul_add, add_mul, add_mul, hz, mul_one, mul_one, one_mul, add_zero, add_assoc, h0,
            add_zero]
        · rw [mul_add, add_mul, add_mul, hz, mul_one, mul_one, one_mul, add_zero, add_assoc,
            add_comm (Matrix.single i j (-r)), h0, add_zero]
      · intro A B h
        exact .elemLeft i j hij r A B (h.trans (matMul_eq (elemMat i j r) A.mat).symm)
    · constructor
      · rw [diagUnit_eq]
        refine ⟨⟨Matrix.diagonal (fun a => if a = i then ZG.signedUnit G s g else 1),
          Matrix.diagonal (fun a => if a = i then ZG.signedUnit G s (G.inv g) else 1),
          ?_, ?_⟩, rfl⟩
        · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext a
          by_cases h : a = i
          · simp [h, signed_inv]
          · simp [h]
        · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext a
          by_cases h : a = i
          · simp [h, signed_inv']
          · simp [h]
      · intro A B h
        exact .diagLeft i s g A B (h.trans (matMul_eq (diagUnitMat i s g) A.mat).symm)
  | one =>
    refine ⟨isUnit_one, fun A B h => ?_⟩
    rw [one_mul] at h
    have e : B = A := gl_ext h
    rw [e]
    exact .refl _
  | mul x y _ _ hx hy =>
    refine ⟨hx.1.mul hy.1, fun A B h => ?_⟩
    obtain ⟨u, rfl⟩ := hy.1
    let C : «GL» n G := mkGL ((u : M n G) * gm A) (gi A * (↑u⁻¹ : M n G))
      (by rw [mul_assoc, ← mul_assoc (↑u⁻¹ : M n G), Units.inv_mul, one_mul, gl_li])
      (by rw [mul_assoc, ← mul_assoc (gm A), gl_ri, one_mul, Units.mul_inv])
    exact .trans (hx.2 C B (by rw [h, mul_assoc]; rfl)) (hy.2 A C rfl)

theorem El_block {n : Nat} {G : GroupData} {ι : Type} [DecidableEq ι] (s : Finset ι)
    (a b : ι → Fin n) (r : ι → ZG G) (h : ∀ i ∈ s, ∀ j ∈ s, b i ≠ a j) :
    (1 + ∑ i ∈ s, Matrix.single (a i) (b i) (r i) : M n G) ∈ El n G := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, add_zero]; exact one_mem _
  | insert i s hi ih =>
    have h1 := ih (fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
    have h2 := El_elem (G := G) (h i (Finset.mem_insert_self _ _) i (Finset.mem_insert_self _ _)).symm
      (r i)
    have h3 := mul_mem h2 h1
    have h4 : (Matrix.single (a i) (b i) (r i) * ∑ i ∈ s, Matrix.single (a i) (b i) (r i) : M n G)
        = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero (fun x hx => Matrix.single_mul_single_of_ne _ _ _ _
        (h i (Finset.mem_insert_self _ _) x (Finset.mem_insert_of_mem hx)) _)
    rw [mul_add, add_mul, add_mul, h4, mul_one, mul_one, one_mul, add_zero, add_assoc] at h3
    rw [Finset.sum_insert hi]
    exact h3

def perm {n : Nat} (G : GroupData) (π : Equiv.Perm (Fin n)) : M n G :=
  Matrix.of fun a b => if a = π b then 1 else 0

theorem perm_mul {n : Nat} (G : GroupData) (π σ : Equiv.Perm (Fin n)) :
    perm G (π * σ) = perm G π * perm G σ := by
  ext a b
  rw [Matrix.mul_apply]
  simp [perm]
  first | done | rfl | (split_ifs <;> rfl)

theorem neg_one_signed (G : GroupData) : ZG.signedUnit G true G.one = -1 := rfl

theorem perm_swap {n : Nat} (G : GroupData) {x y : Fin n} (h : x ≠ y) :
    perm G (Equiv.swap x y) ∈ El n G := by
  have e1 := El_elem (G := G) h 1
  have e2 := El_elem (G := G) h.symm (-1)
  have e3 := El_diag (G := G) y true G.one
  have e4 := mul_mem e3 (mul_mem (mul_mem e1 e2) e1)
  have hd : (Matrix.diagonal (fun a => if a = y then ZG.signedUnit G true G.one else 1) : M n G)
      = 1 - Matrix.single y y 1 - Matrix.single y y 1 := by
    rw [neg_one_signed]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = y
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    · have : ¬ (y = a ∧ y = b) := by rintro ⟨rfl, rfl⟩; exact hab rfl
      simp [hab, this]
  have hn : (Matrix.single y x (-1) : M n G) = - Matrix.single y x 1 := by
    rw [← Matrix.single_neg]
  have hs : perm G (Equiv.swap x y) = 1 - Matrix.single x x 1 - Matrix.single y y 1
      + Matrix.single x y 1 + Matrix.single y x 1 := by
    ext a b
    simp only [perm, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.single_apply]
    by_cases hbx : b = x
    · subst hbx
      rw [Equiv.swap_apply_left]
      by_cases hay : a = y
      · subst hay; simp [h, h.symm]
      · by_cases hab : a = b
        · subst hab; simp [h, h.symm]
        · simp [hay, hab, Ne.symm hay, Ne.symm hab, h.symm]
    · by_cases hby : b = y
      · subst hby
        rw [Equiv.swap_apply_right]
        by_cases hax : a = x
        · subst hax; simp [h, h.symm]
        · by_cases hab : a = b
          · subst hab; simp [h, h.symm]
          · simp [hax, hab, Ne.symm hax, Ne.symm hab, h]
      · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]
        simp [Ne.symm hbx, Ne.symm hby]
  rw [hd, hn] at e4
  rw [hs]
  convert e4 using 1
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_one, one_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ h,
    Matrix.single_mul_single_of_ne _ _ _ _ h.symm, zero_mul, mul_zero]
  abel

theorem perm_mem {n : Nat} (G : GroupData) (π : Equiv.Perm (Fin n)) : perm G π ∈ El n G := by
  refine Equiv.Perm.swap_induction_on (motive := fun π => perm G π ∈ El n G) π ?_ ?_
  · have : perm G (1 : Equiv.Perm (Fin n)) = 1 := by
      ext a b; simp [perm, Matrix.one_apply]
      first | done | rfl | (split_ifs <;> rfl)
    rw [this]; exact one_mem _
  · intro f x y h hf
    rw [perm_mul]; exact mul_mem (perm_swap G h) hf

theorem diag_mem {n : Nat} (G : GroupData) (s : Fin n → Bool) (g : Fin n → G.G) :
    (Matrix.diagonal (fun a => ZG.signedUnit G (s a) (g a)) : M n G) ∈ El n G := by
  have : ∀ t : Finset (Fin n),
      (Matrix.diagonal (fun a => if a ∈ t then ZG.signedUnit G (s a) (g a) else 1) : M n G)
        ∈ El n G := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, if_false, Matrix.diagonal_one]; exact one_mem _
    | insert i t hi ih =>
      have h := mul_mem (El_diag (G := G) i (s i) (g i)) ih
      rw [Matrix.diagonal_mul_diagonal] at h
      convert h using 2
      funext a
      by_cases ha : a = i
      · subst ha; simp [hi]
      · simp [ha]
  simpa using this Finset.univ

theorem mono_mem {n : Nat} (G : GroupData) (π : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (g : Fin n → G.G) (m : M n G)
    (hm : ∀ a b, m a b = if a = π b then ZG.signedUnit G (s b) (g b) else 0) : m ∈ El n G := by
  have h := mul_mem (perm_mem G π) (diag_mem G s g)
  convert h using 1
  ext a b
  rw [Matrix.mul_diagonal, hm]
  simp [perm]

/-! ### Stabilisation -/

theorem stab_apply {n : Nat} {G : GroupData} (A : M n G) (i j : Fin (n + 1)) :
    sM A i j = if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j.val < n then 0 else 1 := rfl

theorem stab_mul {n : Nat} {G : GroupData} (A B : M n G) :
    sM A * sM B = sM (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [stab_apply, Matrix.mul_apply]

theorem stab_one {n : Nat} {G : GroupData} : sM (1 : M n G) = 1 := by
  ext i j
  rw [stab_apply, Matrix.one_apply]
  have hi' := i.isLt
  have hj' := j.isLt
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp [hi, hj, Matrix.one_apply, Fin.ext_iff]
  · have : ¬ i = j := by rintro rfl; exact hj hi
    simp [hi, hj, this]
  · have : ¬ i = j := by rintro rfl; exact hi hj
    simp [hi, hj, this]
  · have : i = j := Fin.ext (by omega)
    simp [hj, this]

def stabGL {n : Nat} {G : GroupData} (A : «GL» n G) : «GL» (n + 1) G :=
  mkGL (sM (gm A)) (sM (gi A))
    (by rw [stab_mul, gl_li, stab_one]) (by rw [stab_mul, gl_ri, stab_one])

def pad {n : Nat} {G : GroupData} (A : «GL» n G) : (k : Nat) → «GL» (n + k) G
  | 0 => A
  | k + 1 => stabGL (pad A k)

theorem pad_rel {n : Nat} {G : GroupData} (A : «GL» n G) :
    ∀ k, WhRel G ⟨n, A⟩ ⟨n + k, pad A k⟩
  | 0 => .refl _
  | k + 1 => .trans (pad_rel A k) (.stab (pad A k) (stabGL (pad A k)) rfl)

theorem pad_apply {n : Nat} {G : GroupData} (A : «GL» n G) : ∀ (k : Nat) (i j : Fin (n + k)),
    gm (pad A k) i j = if hi : i.val < n then
      if hj : j.val < n then gm A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i.val = j.val then 1 else 0
  | 0, i, j => by
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    rw [dif_pos hi, dif_pos hj]
    first | done | rfl
  | k + 1, i, j => by
    show sM (gm (pad A k)) i j = _
    rw [stab_apply]
    have hi' : i.val < n + k + 1 := i.isLt
    have hj' : j.val < n + k + 1 := j.isLt
    by_cases hi : i.val < n + k
    · by_cases hj : j.val < n + k
      · rw [dif_pos hi, dif_pos hj, pad_apply A k]
      · rw [dif_pos hi, dif_neg hj]
        have h1 : ¬ j.val < n := by omega
        have h2 : ¬ i.val = j.val := by omega
        simp [h1, h2]
    · have h1 : ¬ i.val < n := by omega
      rw [dif_neg hi, dif_neg h1]
      by_cases hj : j.val < n + k
      · have h2 : ¬ i.val = j.val := by omega
        rw [if_pos hj, if_neg h2]
      · have h2 : i.val = j.val := by omega
        rw [if_neg hj, if_pos h2]

theorem pad_rel' {n m : Nat} {G : GroupData} (A : «GL» n G) (B : «GL» m G) (k : Nat) (hk : m = n + k)
    (h : ∀ i j : Fin m, gm B i j = if hi : i.val < n then
      if hj : j.val < n then gm A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i.val = j.val then 1 else 0) : WhRel G ⟨n, A⟩ ⟨m, B⟩ := by
  subst hk
  have h0 : gm B = gm (pad A k) := by ext i j; rw [h, pad_apply]
  have : B = pad A k := gl_ext h0
  rw [this]; exact pad_rel A k

/-! ### Transfer -/

section
variable {G H : GroupData} {d : Nat} (S : FiniteIndexSubgroup G H d)

include S in
theorem d_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (S.decomp G.one).1.isLt

def mon (G : GroupData) (c : Int) (g : G.G) : ZG G := Quot.mk (zgRel G) [(c, g)]

theorem zg_ind {G : GroupData} {P : ZG G → Prop} (h0 : P 0)
    (h1 : ∀ c g y, P y → P (mon G c g + y)) (x : ZG G) : P x := by
  induction x using Quot.ind with
  | _ l =>
  induction l with
  | nil => exact h0
  | cons hd tl ih => exact h1 hd.1 hd.2 _ ih

def T (r : ZG G) : Matrix (Fin d) (Fin d) (ZG H) := Matrix.of fun i j => transferElem S r i j

theorem T_zero : T S 0 = 0 := rfl
theorem T_add (x y : ZG G) : T S (x + y) = T S x + T S y := by
  induction x using Quot.ind with
  | _ a =>
  induction y using Quot.ind with
  | _ b =>
  ext i j
  show Quot.mk (zgRel H) (transferElemList S (a ++ b) i j) =
    Quot.mk (zgRel H) (transferElemList S a i j ++ transferElemList S b i j)
  simp only [transferElemList, List.filter_append, List.map_append]

theorem T_mon (c : Int) (g : G.G) (i j : Fin d) : T S (mon G c g) i j =
    if i = (S.decomp (G.mul g (S.transversal j))).1 then
      mon H c (S.decomp (G.mul g (S.transversal j))).2 else 0 := by
  show Quot.mk (zgRel H) (transferElemList S [(c, g)] i j) = _
  by_cases h : i = (S.decomp (G.mul g (S.transversal j))).1
  · rw [if_pos h]
    have : transferElemList S [(c, g)] i j = [(c, (S.decomp (G.mul g (S.transversal j))).2)] := by
      simp [transferElemList, List.filter_cons, ← h]
    rw [this]; rfl
  · rw [if_neg h]
    have : transferElemList S [(c, g)] i j = [] := by
      simp [transferElemList, List.filter_cons, Ne.symm h]
    rw [this]; rfl

theorem mon_mul (c c' : Int) (g g' : G.G) : mon G c g * mon G c' g' = mon G (c * c') (G.mul g g') :=
  rfl

theorem T_mon_mul (c c' : Int) (g g' : G.G) :
    T S (mon G c g * mon G c' g') = T S (mon G c g) * T S (mon G c' g') := by
  ext i j
  rw [Matrix.mul_apply, mon_mul, T_mon]
  simp only [T_mon]
  rw [Finset.sum_eq_single (S.decomp (G.mul g' (S.transversal j))).1]
  · rw [if_pos rfl]
    have e1 := S.decomp_spec (G.mul g' (S.transversal j))
    generalize S.decomp (G.mul g' (S.transversal j)) = kh at e1 ⊢
    obtain ⟨k, h⟩ := kh
    have e2 := S.decomp_spec (G.mul g (S.transversal k))
    simp only at e1 ⊢
    generalize S.decomp (G.mul g (S.transversal k)) = kh' at e2 ⊢
    obtain ⟨k', h'⟩ := kh'
    simp only at e2 ⊢
    have e3 : G.mul (G.mul g g') (S.transversal j) = G.mul (S.transversal k') (S.incl (H.mul h' h)) := by
      rw [G.mul_assoc, ← e1, ← G.mul_assoc, ← e2, S.incl_mul, G.mul_assoc]
    rw [e3, S.decomp_unique]
    by_cases hi : i = k'
    · simp only [hi, if_true]; rfl
    · simp only [hi, if_false, zero_mul]
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem T_mul (x y : ZG G) : T S (x * y) = T S x * T S y := by
  refine zg_ind (P := fun x => T S (x * y) = T S x * T S y) ?_ ?_ x
  · rw [zero_mul, T_zero, zero_mul]
  · intro c g x ih
    rw [add_mul, T_add, T_add, ih, add_mul]
    congr 1
    refine zg_ind (P := fun y => T S (mon G c g * y) = T S (mon G c g) * T S y) ?_ ?_ y
    · rw [mul_zero, T_zero, mul_zero]
    · intro c' g' y ih
      rw [mul_add, T_add, T_add, ih, mul_add, T_mon_mul]

theorem dec_tr (j : Fin d) : S.decomp (S.transversal j) = (j, H.one) := by
  have := S.decomp_unique j H.one
  rwa [S.incl_one, G.mul_one] at this

theorem T_one : T S 1 = 1 := by
  ext i j
  have := T_mon S 1 G.one i j
  rw [G.one_mul, dec_tr] at this
  rw [Matrix.one_apply]
  exact this

theorem T_sum {ι : Type} (s : Finset ι) (f : ι → ZG G) : T S (∑ i ∈ s, f i) = ∑ i ∈ s, T S (f i) :=
  map_sum (⟨⟨T S, T_zero S⟩, T_add S⟩ : ZG G →+ Matrix (Fin d) (Fin d) (ZG H)) f s

def tm {n : Nat} (A : M n G) : M (n * d) H := transferMat S A

theorem tm_apply {n : Nat} (A : M n G) (a b : Fin (n * d)) :
    tm S A a b = T S (A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
      (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := by
  unfold tm transferMat
  rw [dif_pos (d_pos S)]
  rfl

theorem tm_mul {n : Nat} (A B : M n G) : tm S (A * B) = tm S A * tm S B := by
  ext a b
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, tm_apply,
    Matrix.mul_apply, T_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [T_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [tm_apply, tm_apply, Equiv.symm_apply_apply]

theorem tm_one {n : Nat} : tm S (1 : M n G) = 1 := by
  ext a b
  rw [tm_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; rw [if_pos rfl, if_pos rfl, T_one, Matrix.one_apply, if_pos rfl]
  · rw [if_neg h]
    by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
    · rw [if_pos h1, T_one, Matrix.one_apply, if_neg]
      intro h2
      exact h (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
    · rw [if_neg h1, T_zero]; rfl

def tGL {n : Nat} (A : «GL» n G) : «GL» (n * d) H :=
  mkGL (tm S (gm A)) (tm S (gi A))
    (by rw [← tm_mul, gl_li, tm_one]) (by rw [← tm_mul, gl_ri, tm_one])

theorem tm_elem {n : Nat} (i j : Fin n) (h : i ≠ j) (r : ZG G) :
    tm S (eM i j r) ∈ El (n * d) H := by
  have := El_block (G := H) (Finset.univ : Finset (Fin d × Fin d))
    (fun p => finProdFinEquiv (i, p.1)) (fun p => finProdFinEquiv (j, p.2)) (fun p => T S r p.1 p.2)
    (by intro p _ q _ e; exact h (Prod.mk.inj (finProdFinEquiv.injective e)).1.symm)
  convert this using 1
  ext a b
  obtain ⟨⟨a1, a2⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b1, b2⟩, rfl⟩ := finProdFinEquiv.surjective b
  have key : ∀ X : M n G, tm S X (finProdFinEquiv (a1, a2)) (finProdFinEquiv (b1, b2)) =
      T S (X a1 b1) a2 b2 := by
    intro X
    rw [tm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [key, elemMat_eq i j h, Matrix.add_apply, Matrix.add_apply, T_add, Matrix.add_apply,
    ← tm_one S (n := n), key, Matrix.sum_apply]
  congr 1
  simp only [Matrix.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases h1 : i = a1 ∧ j = b1
  · rw [if_pos h1, Finset.sum_eq_single (a2, b2)]
    · simp [h1]
    · rintro ⟨x, y⟩ _ hne
      rw [if_neg]
      rintro ⟨⟨-, h2⟩, -, h3⟩
      exact hne (Prod.ext h2 h3)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg h1, T_zero]
    symm
    refine Finset.sum_eq_zero (fun p _ => if_neg ?_)
    rintro ⟨⟨h2, -⟩, h3, -⟩
    exact h1 ⟨h2, h3⟩

theorem dec_inj (g : G.G) {k l : Fin d}
    (h : (S.decomp (G.mul g (S.transversal k))).1 = (S.decomp (G.mul g (S.transversal l))).1) :
    k = l := by
  have e1 := S.decomp_spec (G.mul g (S.transversal k))
  have e2 := S.decomp_spec (G.mul g (S.transversal l))
  rw [h] at e1
  generalize (S.decomp (G.mul g (S.transversal k))).2 = h1 at e1
  generalize (S.decomp (G.mul g (S.transversal l))).2 = h2 at e2
  generalize S.transversal (S.decomp (G.mul g (S.transversal l))).1 = t at e1 e2
  have e3 : S.transversal k = G.mul (S.transversal l) (S.incl (H.mul (H.inv h2) h1)) := by
    have e4 : G.mul (S.incl h2) (S.incl (H.mul (H.inv h2) h1)) = S.incl h1 := by
      rw [← S.incl_mul, ← H.mul_assoc, H.mul_inv, H.one_mul]
    have e5 : G.mul g (G.mul (S.transversal l) (S.incl (H.mul (H.inv h2) h1))) =
        G.mul g (S.transversal k) := by
      rw [← G.mul_assoc, ← e2, G.mul_assoc, e4, e1]
    exact (mul_left_cancel (a := g) e5).symm
  have e6 := dec_tr S k
  rw [e3, S.decomp_unique] at e6
  exact (Prod.mk.inj e6).1.symm

theorem tm_diag {n : Nat} (i : Fin n) (s : Bool) (g : G.G) :
    tm S (dM i s g) ∈ El (n * d) H := by
  let f : Fin n × Fin d → Fin n × Fin d := fun p =>
    if p.1 = i then (p.1, (S.decomp (G.mul g (S.transversal p.2))).1) else p
  have hf1 : ∀ p, (f p).1 = p.1 := by intro p; simp only [f]; split_ifs <;> rfl
  have hf : Function.Injective f := by
    intro p q h
    have h1 : p.1 = q.1 := by rw [← hf1 p, h, hf1]
    by_cases hp : p.1 = i
    · have hq : q.1 = i := h1 ▸ hp
      simp only [f, if_pos hp, if_pos hq] at h
      exact Prod.ext h1 (dec_inj S g (Prod.mk.inj h).2)
    · have hq : ¬ q.1 = i := h1 ▸ hp
      simpa only [f, if_neg hp, if_neg hq] using h
  let π0 : Equiv.Perm (Fin n × Fin d) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  let π : Equiv.Perm (Fin (n * d)) := (finProdFinEquiv.symm.trans π0).trans finProdFinEquiv
  refine mono_mem H π
    (fun b => if (finProdFinEquiv.symm b).1 = i then s else false)
    (fun b => if (finProdFinEquiv.symm b).1 = i then
      (S.decomp (G.mul g (S.transversal (finProdFinEquiv.symm b).2))).2 else H.one) _ ?_
  intro a b
  obtain ⟨⟨a1, a2⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨b1, b2⟩, rfl⟩ := finProdFinEquiv.surjective b
  have hπ : π (finProdFinEquiv (b1, b2)) = finProdFinEquiv (f (b1, b2)) := by
    simp only [π, π0, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
  rw [hπ, diagUnit_eq, tm_apply]
  simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Matrix.diagonal_apply]
  by_cases hb : b1 = i
  · subst hb
    simp only [f, if_true, Prod.mk.injEq]
    by_cases ha : a1 = b1
    · subst ha
      simp only [if_true, true_and]
      exact T_mon S _ g a2 b2
    · simp only [ha, if_false, false_and, T_zero]; rfl
  · simp only [f, hb, if_false, Prod.mk.injEq]
    by_cases ha : a1 = b1
    · subst ha
      simp only [if_true, true_and, hb, if_false, T_one, Matrix.one_apply]
      rfl
    · simp only [ha, if_false, false_and, T_zero]; rfl

theorem tm_stab {n : Nat} (A : «GL» n G) (As : «GL» (n + 1) G) (h : As.mat = stabMat A.mat) :
    WhRel H ⟨n * d, tGL S A⟩ ⟨(n + 1) * d, tGL S As⟩ := by
  refine pad_rel' _ _ d (Nat.succ_mul n d) ?_
  intro a b
  have h0 : gm As = sM (gm A) := h
  show tm S (gm As) a b = _
  rw [h0, tm_apply, stab_apply]
  have hd := d_pos S
  have key : ∀ a : Fin ((n+1) * d), (finProdFinEquiv.symm a).1.val < n ↔ a.val < n * d := by
    intro a
    show a.val / d < n ↔ _
    exact Nat.div_lt_iff_lt_mul hd
  by_cases ha : a.val < n * d
  · by_cases hb : b.val < n * d
    · rw [dif_pos ((key a).2 ha), dif_pos ((key b).2 hb), dif_pos ha, dif_pos hb]
      show _ = tm S (gm A) _ _
      rw [tm_apply]
      rfl
    · rw [dif_pos ((key a).2 ha), dif_neg (mt (key b).1 hb), dif_pos ha, dif_neg hb, T_zero]
      rfl
  · rw [dif_neg (mt (key a).1 ha), dif_neg ha]
    by_cases hb : b.val < n * d
    · have h2 : ¬ a.val = b.val := by omega
      rw [if_pos ((key b).2 hb), if_neg h2, T_zero]
      rfl
    · rw [if_neg (mt (key b).1 hb), T_one, Matrix.one_apply]
      have ka := mt (key a).1 ha
      have kb := mt (key b).1 hb
      have la := (finProdFinEquiv.symm a).1.isLt
      have lb := (finProdFinEquiv.symm b).1.isLt
      have e : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 := Fin.ext (by omega)
      have : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 ↔ a.val = b.val := by
        constructor
        · intro h2
          exact congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext e h2))
        · intro h2
          rw [Fin.ext h2]
      simp only [this]

theorem tm_matMul {n : Nat} (A B AB : «GL» n G) (h : AB.mat = matMul A.mat B.mat) :
    transferMat S AB.mat = matMul (transferMat S A.mat) (transferMat S B.mat) := by
  have h0 : gm AB = gm A * gm B := (congrArg toM h).trans (matMul_eq _ _)
  have h1 : tm S (gm AB) = tm S (gm A) * tm S (gm B) := by rw [h0, tm_mul]
  exact h1.trans (matMul_eq (transferMat S A.mat) (transferMat S B.mat)).symm

theorem tr_rel {x y : Σ n : Nat, «GL» n G} (h : WhRel G x y) :
    WhRel H ⟨x.1 * d, tGL S x.2⟩ ⟨y.1 * d, tGL S y.2⟩ := by
  induction h with
  | refl x => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | stab A As h => exact tm_stab S A As h
  | elemLeft i j hij r A B h =>
    refine (El_rel (tm_elem S i j hij r)).2 _ _ ?_
    have h0 : gm B = eM i j r * gm A := (congrArg toM h).trans (matMul_eq _ _)
    show tm S (gm B) = _ * tm S (gm A)
    rw [h0, tm_mul]
  | diagLeft i s g A B h =>
    refine (El_rel (tm_diag S i s g)).2 _ _ ?_
    have h0 : gm B = dM i s g * gm A := (congrArg toM h).trans (matMul_eq _ _)
    show tm S (gm B) = _ * tm S (gm A)
    rw [h0, tm_mul]
  | mulCongr A A' B B' AB AB' _ _ h1 h2 ih1 ih2 =>
    exact .mulCongr (tGL S A) (tGL S A') (tGL S B) (tGL S B') _ _ ih1 ih2
      (tm_matMul S A B AB h1) (tm_matMul S A' B' AB' h2)

def tr : Wh G → Wh H :=
  Quot.lift (fun x => Quot.mk (WhRel H) ⟨x.1 * d, tGL S x.2⟩) (fun _ _ h => Quot.sound (tr_rel S h))

theorem tr_mk {n : Nat} (A : «GL» n G) (At : «GL» (n * d) H) (h : At.mat = transferMat S A.mat) :
    tr S (Quot.mk (WhRel G) ⟨n, A⟩) = Quot.mk (WhRel H) ⟨n * d, At⟩ := by
  have : At = tGL S A := gl_ext h
  rw [this]; rfl

theorem tr_zero : tr S (whZero G) = whZero H := by
  symm
  refine Quot.sound (pad_rel' _ _ (d - 1) (by have := d_pos S; simp only; omega) ?_)
  intro a b
  have h1 : tm S (toM (matId 1 G)) = 1 := by rw [matId_eq, tm_one]
  show tm S (toM (matId 1 G)) a b = _
  rw [h1, Matrix.one_apply]
  by_cases ha : a.val < 1
  · by_cases hb : b.val < 1
    · have e : a = b := Fin.ext (by omega)
      subst e
      rw [if_pos rfl, dif_pos ha, dif_pos ha]
      show _ = (if _ then _ else _)
      rw [if_pos rfl]; rfl
    · have e : ¬ a = b := by rintro rfl; exact hb ha
      rw [if_neg e, dif_pos ha, dif_neg hb]
  · rw [dif_neg ha]
    simp only [Fin.ext_iff]

end

end OMAProof340147

open OMAProof340147 in
theorem OMA.solution : type_of% @OMA.S_mo_340147.main := by
  refine ⟨fun X A B h => euler_inv h, ⟨interval_exp, fun h => ?_⟩, ?_, ?_, ?_⟩
  · exact absurd (euler_inv h) (by decide)
  · intro Z Y d g hc A B h
    exact fd_map (pullbackSub g) (fun _ _ h => cover_exp hc h) h
  · intro Y F A B h
    exact fd_map (prodSub Y F) (fun _ _ h => prod_exp F h) h
  · intro G H d S
    refine ⟨tr S, tr_zero S, fun n A At h => tr_mk S A At h, ?_⟩
    intro n A B AB At Bt ABt h1 h2 h3 h4
    refine tr_mk S AB ABt ?_
    rw [h4, h2, h3]
    exact (tm_matMul S A B AB h1).symm
