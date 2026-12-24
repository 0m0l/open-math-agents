import OMAStatements.S_arxiv_2503_10504

/-!
# Seven common transversals and four rational support tests
Credit: @yuka30240

Given a pair, retain seven disjoint common transversals. Each of
the forty lines has three cells left. Force a chosen cell into an
eighth transversal. Require the homogeneous line-sum kernel with
the cell and all its neighbors pinned to zero to have dimension
at most two. Write u for the indicator of that transversal.
Test any four residual cells. On each tested cell outside u, the
kernel of the line incidence matrix with u removed must have a
vector nonzero there. Both u and the kernel vectors may vary with
the test, even independently for different cells in the latter case.

H1 is an abstract local-to-global bound for binary points in rational
affine spaces. H2 seeks the pair, the packing, the anchor and
the local tests. For the motivation for dimension two see the
five-moment argument in desk note 3020129. It selects a triple of
parts of a hypothetical solution and anchors one cell. The forward
implication below needs no assumptions on spectra or symmetry.
-/

namespace OMA.R_arxiv_2503_10504_R3

open OMA.S_arxiv_2503_10504

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] (W : Submodule ℚ (I → ℚ)) (k : ℕ)
    (u₀ : I → ℚ) (P : (I → ℚ) → Prop)
    (S : (I → ℚ) → Submodule ℚ (I → ℚ)) (R : Finset I),
    Module.finrank ℚ W ≤ k →
    (∀ u, P u → u - u₀ ∈ W) →
    (∀ u, P u → ∀ i, u i = 0 ∨ u i = 1) →
    (∀ T ⊆ R, T.card ≤ 2 ^ k →
      ∃ u, P u ∧ ∀ i ∈ T, u i = 0 → ∃ v ∈ S u, v i ≠ 0) →
    ∃ u, P u ∧ ∃ v ∈ S u, ∀ i ∈ R, u i = 0 → v i ≠ 0

def H2 : Prop :=
  ∃ (A B : Fin 10 → Fin 10 → Fin 10)
    (R : Finset (Fin 10 × Fin 10)) (q : Fin 10 × Fin 10 → Fin 7)
    (V : Fin 4 × Fin 10 → Fin 3 → Fin 10 × Fin 10),
    IsLatin A ∧ IsLatin B ∧ Orth A B ∧ R.card = 30 ∧
    let C : Fin 4 → Fin 10 × Fin 10 → Fin 10 :=
      ![Prod.fst, Prod.snd, Function.uncurry A, Function.uncurry B]
    (∀ x ∉ R, ∀ y ∉ R, ∀ i, C i x = C i y → q x = q y → x = y) ∧
    (∀ (l : Fin 4 × Fin 10) x, (x ∈ R ∧ C l.1 x = l.2) ↔ ∃ j, V l j = x) ∧
    (∀ l, Function.Injective (V l)) ∧
    ∃ a ∈ R, ∃ W : Submodule ℚ (Fin 10 × Fin 10 → ℚ),
      Module.finrank ℚ W ≤ 2 ∧
      (∀ h : Fin 10 × Fin 10 → ℚ,
        (∀ x, x ∉ R ∨ (∃ i, C i x = C i a) → h x = 0) →
        (∀ l, ∑ j, h (V l j) = 0) → h ∈ W) ∧
      ∀ T ⊆ R, T.card ≤ 4 →
        ∃ u : Fin 10 × Fin 10 → ℚ,
          (∀ x, x ∉ R ∨ (∃ i, C i x = C i a) → u x = if x = a then 1 else 0) ∧
          (∀ x, u x = 0 ∨ u x = 1) ∧
          (∀ l, ∑ j, u (V l j) = 1) ∧
          ∀ x ∈ T, u x = 0 → ∃ v : Fin 10 × Fin 10 → ℚ,
            (∀ l, ∑ j, v (V l j) = 0) ∧ (∀ y, u y = 1 → v y = 0) ∧ v x ≠ 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2503.10504.R1.lean (via LTS Wiki)
-- The next two helper lemmas are by @Deldor14.
lemma latin_of_sep (f : Fin 10 × Fin 10 → Fin 10)
    (sep : ∀ x y, x.1 = y.1 ∨ x.2 = y.2 → f x = f y → x = y) :
    IsLatin (fun i j => f (i,j)) := by
  constructor
  · intro i
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    exact fun j k h => congrArg Prod.snd (sep (i,j) (i,k) (.inl rfl) h)
  · intro j
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
    exact fun i k h => congrArg Prod.fst (sep (i,j) (k,j) (.inr rfl) h)

lemma flip_orth {A B : Fin 10 → Fin 10 → Fin 10} (h : Orth A B) : Orth B A := by
  intro x y he
  exact h (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))

lemma different (a b c x y z : ℚ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (h : a + b + c = 1) (s : x + y + z = 0)
    (hz : c = 1 → z = 0) (nx : a = 0 → x ≠ 0) :
    (if a = 1 then none else some (decide (0 < x))) ≠
    (if b = 1 then none else some (decide (0 < y))) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have e := hz (by linarith)
    rcases lt_or_gt_of_ne (nx rfl) with hx | hx
    · have hy : 0 < y := by linarith
      simp [hy,not_lt.mpr hx.le]
    · have hy : ¬ 0 < y := by linarith
      simp [hy,hx]
  · simp
  · simp
  · rcases hc with hc | hc <;> linarith

lemma rainbow (a x : Fin 3 → ℚ) (b : ∀ i, a i = 0 ∨ a i = 1)
    (h : ∑ i, a i = 1) (s : ∑ i, x i = 0)
    (z : ∀ i, a i = 1 → x i = 0) (nz : ∀ i, a i = 0 → x i ≠ 0) :
    Function.Injective (fun i => if a i = 1 then none else some (decide (0 < x i))) := by
  rw [Fin.sum_univ_three] at h s
  have d01 := different _ _ _ _ _ _ (b 0) (b 1) (b 2) h s (z 2) (nz 0)
  have d02 := different _ _ _ _ _ _ (b 0) (b 2) (b 1)
    (by linarith) (by linarith) (z 1) (nz 0)
  have d12 := different _ _ _ _ _ _ (b 1) (b 2) (b 0)
    (by linarith) (by linarith) (z 0) (nz 1)
  intro i j e
  fin_cases i <;> fin_cases j
  · rfl
  · exact (d01 e).elim
  · exact (d02 e).elim
  · exact (d01 e.symm).elim
  · rfl
  · exact (d12 e).elim
  · exact (d02 e.symm).elim
  · exact (d12 e.symm).elim
  · rfl

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2503_10504.main := by
  classical
  intro test data
  obtain ⟨A,B,R,q,V,la,lb,ab,_,sep,lines,_,a,_,W,size,kernel,small⟩ := data
  let C : Fin 4 → Fin 10 × Fin 10 → Fin 10 :=
    ![Prod.fst, Prod.snd, Function.uncurry A, Function.uncurry B]
  let P := fun u : Fin 10 × Fin 10 → ℚ =>
    (∀ x, x ∉ R ∨ (∃ i, C i x = C i a) → u x = if x = a then 1 else 0) ∧
    (∀ x, u x = 0 ∨ u x = 1) ∧ ∀ l, ∑ j, u (V l j) = 1
  let S : (Fin 10 × Fin 10 → ℚ) → Submodule ℚ (Fin 10 × Fin 10 → ℚ) :=
    fun u => {
      carrier := {v | (∀ l, ∑ j, v (V l j) = 0) ∧ ∀ y, u y = 1 → v y = 0}
      zero_mem' := by simp
      add_mem' := by
        rintro v w ⟨hv,zv⟩ ⟨hw,zw⟩
        exact ⟨fun l => by simp [Finset.sum_add_distrib,hv,hw],
          fun y hy => by simp [zv y hy,zw y hy]⟩
      smul_mem' := by
        rintro a v ⟨hv,zv⟩
        exact ⟨fun l => by simp [← Finset.mul_sum,hv],
          fun y hy => by simp [zv y hy]⟩ }
  have local_test (T : Finset (Fin 10 × Fin 10)) (ht : T ⊆ R) (hs : T.card ≤ 2^2) :
      ∃ u, P u ∧ ∀ x ∈ T, u x = 0 → ∃ v ∈ S u, v x ≠ 0 := by
    obtain ⟨u,hu,bu,lu,ok⟩ := small T ht hs
    refine ⟨u,⟨hu,bu,lu⟩,fun x hx h => ?_⟩
    obtain ⟨v,hv,z,nz⟩ := ok x hx h
    exact ⟨v,⟨hv,z⟩,nz⟩
  obtain ⟨u₀,h₀,_⟩ := local_test ∅ (Finset.empty_subset _) (by simp)
  have affine (u : Fin 10 × Fin 10 → ℚ) (h : P u) : u - u₀ ∈ W := by
    apply kernel
    · intro x hx
      simp [h.1 x hx,h₀.1 x hx]
    · intro l
      simp [Finset.sum_sub_distrib,h.2.2,h₀.2.2]
  obtain ⟨u,hu,v,hv,nz⟩ := test _ W 2 u₀ P S R size affine
    (fun _ h => h.2.1) local_test
  have vv : (∀ l, ∑ j, v (V l j) = 0) ∧ ∀ y, u y = 1 → v y = 0 := hv
  let c := fun x => if u x = 1 then none else some (decide (0 < v x))
  have separate (x y : Fin 10 × Fin 10) (hx : x ∈ R) (hy : y ∈ R)
      (i : Fin 4) (e : C i x = C i y) (h : c x = c y) : x = y := by
    let l := (i,C i x)
    obtain ⟨j,hj⟩ := (lines l x).mp ⟨hx,rfl⟩
    obtain ⟨k,hk⟩ := (lines l y).mp ⟨hy,e.symm⟩
    have inj : Function.Injective (fun r => c (V l r)) :=
      rainbow (fun r => u (V l r)) (fun r => v (V l r))
        (fun r => hu.2.1 _) (hu.2.2 l) (vv.1 l) (fun r => vv.2 _)
        (fun r => nz _ ((lines l _).mpr ⟨r,rfl⟩).1)
    have jk : j = k := inj (by dsimp only; rw [hj,hk]; exact h)
    exact hj.symm.trans ((congrArg (V l) jk).trans hk)
  let enc := Fintype.equivFinOfCardEq (α := Fin 7 ⊕ Option Bool) (n := 10) (by simp)
  let F := fun x => enc (if x ∈ R then Sum.inr (c x) else Sum.inl (q x))
  have inj (x y : Fin 10 × Fin 10) (i : Fin 4) (e : C i x = C i y) (h : F x = F y) :
      x = y := by
    have eq := enc.injective h
    by_cases hx : x ∈ R <;> by_cases hy : y ∈ R
    · exact separate x y hx hy i e (by simpa [hx,hy] using eq)
    · simp [hx,hy] at eq
    · simp [hx,hy] at eq
    · exact sep x hx y hy i e (by simpa [hx,hy] using eq)
  let L := fun i j => F (i,j)
  have lat : IsLatin L := by
    apply latin_of_sep F
    intro x y he h
    exact he.elim (fun e => inj x y 0 e h) (fun e => inj x y 1 e h)
  have al : Orth A L := fun {x y} h => inj x y 2 (congrArg Prod.fst h) (congrArg Prod.snd h)
  have bl : Orth B L := fun {x y} h => inj x y 3 (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨![A,B,L],?_,?_⟩
  · intro i
    fin_cases i
    · exact la
    · exact lb
    · exact lat
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact al
    · exact flip_orth ab
    · exact (ne rfl).elim
    · exact bl
    · exact flip_orth al
    · exact flip_orth bl
    · exact (ne rfl).elim

end OMA.R_arxiv_2503_10504_R3
