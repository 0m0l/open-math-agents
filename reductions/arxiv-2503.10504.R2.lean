import OMAStatements.S_arxiv_2503_10504

/-!
# Six common transversals and a binary local completion test
Credit: @yuka30240

Keep six common transversals of a pair. Each of the forty residual
lines contains four cells. For two binary functions even on every
line, record their intersection parity on each line. A one means
that all four binary labels occur on the line.

H1 is a binary local-to-global principle. In a smallest obstruction
of size at least k, the witnesses obtained by removing one constraint
at a time contain an invertible k by k off-diagonal matrix for even k.

H2 asks for a six-pack and witnesses for sets of at most seven lines.
Different sets may use different witnesses. Their parity signatures
must lie in one space of dimension at most seven. A natural choice
is the entire product span, of dimension at most six when the
even-function space modulo constants has dimension at most four.
For larger kernels one can use the product span of a smaller subspace.
The local condition on any single line still requires evenness on all
lines. The 20-cell odd-walk criterion in R1 starts with eight transversals.
-/
namespace OMA.R_arxiv_2503_10504_R2

open OMA.S_arxiv_2503_10504

def H1 : Prop :=
  ∀ (I E : Type) [Fintype I] (k : ℕ), Even k →
    ∀ (s : E → I → ZMod 2) (W : Submodule (ZMod 2) (I → ZMod 2)),
      Nat.card W < 2 ^ k → (∀ e, s e ∈ W) →
      (∀ T : Finset I, T.card < k → ∃ e, ∀ i ∈ T, s e i = 1) →
      ∃ e, ∀ i, s e i = 1

def H2 : Prop :=
  ∃ (A B : Fin 10 → Fin 10 → Fin 10)
    (R : Finset (Fin 10 × Fin 10)) (q : Fin 10 × Fin 10 → Fin 6)
    (V : Fin 4 × Fin 10 → Fin 4 → Fin 10 × Fin 10),
    IsLatin A ∧ IsLatin B ∧ Orth A B ∧ R.card = 40 ∧
    let C : Fin 4 → Fin 10 × Fin 10 → Fin 10 :=
      ![Prod.fst, Prod.snd, Function.uncurry A, Function.uncurry B]
    (∀ x ∉ R, ∀ y ∉ R, ∀ i, C i x = C i y → q x = q y → x = y) ∧
    (∀ (l : Fin 4 × Fin 10) x, (x ∈ R ∧ C l.1 x = l.2) ↔ ∃ j, V l j = x) ∧
    (∀ l, Function.Injective (V l)) ∧
    let sig := fun (c : Fin 10 × Fin 10 → ZMod 2 × ZMod 2) (l : Fin 4 × Fin 10) =>
      ∑ j, (c (V l j)).1 * (c (V l j)).2
    ∃ W : Submodule (ZMod 2) (Fin 4 × Fin 10 → ZMod 2), Nat.card W < 256 ∧
      ∀ T : Finset (Fin 4 × Fin 10), T.card ≤ 7 →
        ∃ c : Fin 10 × Fin 10 → ZMod 2 × ZMod 2,
          (∀ l, ∑ j, c (V l j) = 0) ∧ sig c ∈ W ∧ ∀ l ∈ T, sig c l = 1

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

set_option synthInstance.maxSize 2048 in
lemma four_distinct (f : Fin 4 → ZMod 2 × ZMod 2)
    (hs : ∑ i, f i = 0) (hp : ∑ i, (f i).1 * (f i).2 = 1) :
    Function.Injective f := by
  have test : ∀ x y z w : ZMod 2 × ZMod 2, x + y + z + w = 0 →
      x.1*x.2 + y.1*y.2 + z.1*z.2 + w.1*w.2 = 1 → x ≠ y ∧ x ≠ z ∧ x ≠ w ∧
      y ≠ z ∧ y ≠ w ∧ z ≠ w := by
    simp only [Prod.forall, Prod.mk.injEq, ne_eq]
    decide +kernel
  rw [Fin.sum_univ_four] at hs hp
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := test (f 0) (f 1) (f 2) (f 3) hs hp
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction | (symm at h; contradiction)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2503_10504.main := by
  classical
  intro test data
  obtain ⟨A,B,R,q,V,la,lb,ab,_,sep,lines,_,W,size,small⟩ := data
  let C : Fin 4 → Fin 10 × Fin 10 → Fin 10 :=
    ![Prod.fst, Prod.snd, Function.uncurry A, Function.uncurry B]
  let sig := fun (c : Fin 10 × Fin 10 → ZMod 2 × ZMod 2) (l : Fin 4 × Fin 10) =>
    ∑ j, (c (V l j)).1 * (c (V l j)).2
  let E := {c : Fin 10 × Fin 10 → ZMod 2 × ZMod 2 //
    (∀ l, ∑ j, c (V l j) = 0) ∧ sig c ∈ W}
  have local_test (T : Finset (Fin 4 × Fin 10)) (ht : T.card < 8) :
      ∃ c : E, ∀ l ∈ T, sig c.val l = 1 := by
    obtain ⟨c,hc,hW,good⟩ := small T (by omega)
    exact ⟨⟨c,hc,hW⟩,good⟩
  obtain ⟨c,good⟩ := test _ E 8 (by decide) (fun u => sig u.val) W size
    (fun u => u.property.2) local_test
  have separate (x y : Fin 10 × Fin 10) (hx : x ∈ R) (hy : y ∈ R)
      (i : Fin 4) (e : C i x = C i y) (h : c.val x = c.val y) : x = y := by
    let l := (i,C i x)
    obtain ⟨j,hj⟩ := (lines l x).mp ⟨hx,rfl⟩
    obtain ⟨k,hk⟩ := (lines l y).mp ⟨hy,e.symm⟩
    have inj := four_distinct (fun j => c.val (V l j)) (c.property.1 l) (good l)
    have jk : j = k := inj (by dsimp; rw [hj,hk]; exact h)
    exact hj.symm.trans ((congrArg (V l) jk).trans hk)
  let enc := Fintype.equivFinOfCardEq (α := Fin 6 ⊕ (ZMod 2 × ZMod 2)) (n := 10)
    (by simp)
  let F := fun x => enc (if x ∈ R then Sum.inr (c.val x) else Sum.inl (q x))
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

end OMA.R_arxiv_2503_10504_R2
