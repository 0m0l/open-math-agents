import OMAStatements.S_mo_469174

/- Credit: @bigdegenenergy. -/
namespace OMA.R_mo_469174_R1

open OMA.S_mo_469174 (SL wordMap entries)
open Matrix.SpecialLinearGroup (map)

/-- Two relative products and the off-diagonal minor for the split trace-zero class.
The bound is required to persist under scalar extension. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ (a : F), a ^ 2 = -1 →
    ∀ d : SL 2 F, (d : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![a, -a] →
      let w : Fin 2 → FreeGroup (Fin 3) := fun j => (FreeGroup.of 0)⁻¹ * FreeGroup.of j.succ
      let P : MvPolynomial (Fin 2 × Fin 2 × Fin 2) F :=
        MvPolynomial.X (0, 1, 0) * MvPolynomial.X (1, 0, 1) -
          MvPolynomial.X (0, 0, 1) * MvPolynomial.X (1, 1, 0)
      (∃ x : Fin 3 → SL 2 F,
        (∀ i, IsConj (x i) d) ∧ MvPolynomial.eval (entries (wordMap w x)) P ≠ 0) ∧
      ∀ (E : Type) [Field E] (f : F →+* E) (y : Fin 2 → SL 2 E),
        MvPolynomial.eval (entries y) (MvPolynomial.map f P) ≠ 0 →
        ({x : Fin 3 → SL 2 E | (∀ i, IsConj (x i) (map f d)) ∧ wordMap w x = y} : Set _).encard ≤ 2

/-- The other regular semisimple classes in dimension two, with a geometric fiber bound. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (F : Type) [Field F] [IsAlgClosed F], ∀ g : SL 2 F,
    Squarefree (Matrix.charpoly (g : Matrix (Fin 2) (Fin 2) F)) →
    ((2 : F) = 0 ∨ ¬ ∃ (a : F) (d : SL 2 F), a ^ 2 = -1 ∧
      (d : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![a, -a] ∧ IsConj g d) →
    ∃ (w : Fin 2 → FreeGroup (Fin 3)) (P : MvPolynomial (Fin 2 × Fin 2 × Fin 2) F),
      (∃ x : Fin 3 → SL 2 F,
        (∀ i, IsConj (x i) g) ∧ MvPolynomial.eval (entries (wordMap w x)) P ≠ 0) ∧
      ∀ (E : Type) [Field E] (f : F →+* E) (y : Fin 2 → SL 2 E),
        MvPolynomial.eval (entries y) (MvPolynomial.map f P) ≠ 0 →
        ({x : Fin 3 → SL 2 E | (∀ i, IsConj (x i) (map f g)) ∧ wordMap w x = y} : Set _).encard ≤ B

/-- The geometric fiber bound in higher dimensions. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ B : ℕ,
    ∀ (F : Type) [Field F] [IsAlgClosed F], ∀ g : SL n F,
      Squarefree (Matrix.charpoly (g : Matrix (Fin n) (Fin n) F)) →
      ∃ (w : Fin n → FreeGroup (Fin (n + 1))) (P : MvPolynomial (Fin n × Fin n × Fin n) F),
        (∃ x : Fin (n + 1) → SL n F,
          (∀ i, IsConj (x i) g) ∧ MvPolynomial.eval (entries (wordMap w x)) P ≠ 0) ∧
        ∀ (E : Type) [Field E] (f : F →+* E) (y : Fin n → SL n E),
          MvPolynomial.eval (entries y) (MvPolynomial.map f P) ≠ 0 →
          ({x : Fin (n + 1) → SL n E | (∀ i, IsConj (x i) (map f g)) ∧ wordMap w x = y} : Set _).encard ≤ B

theorem sl_inj {n : ℕ} {F K : Type*} [Field F] [Field K] (f : F →+* K) :
    Function.Injective (map (n := Fin n) f) := by
  intro x y h
  apply Subtype.ext
  ext i j
  exact f.injective (congrArg (fun z : SL n K => (z : Matrix (Fin n) (Fin n) K) i j) h)

private theorem sl_lift {n : ℕ} {F K : Type*} [Field F] [Field K] (f : F →+* K)
    (x : SL n K) (hx : ∀ i j, (x : Matrix (Fin n) (Fin n) K) i j ∈ Set.range f) :
    ∃ z : SL n F, map f z = x := by
  classical
  choose a ha using hx
  let A : Matrix (Fin n) (Fin n) F := fun i j => a i j
  have hA : f.mapMatrix A = (x : Matrix (Fin n) (Fin n) K) := funext fun i => funext (ha i)
  have hdet : A.det = 1 := f.injective (by
    rw [RingHom.map_det, map_one, hA, Matrix.SpecialLinearGroup.det_coe])
  exact ⟨⟨A, hdet⟩, Subtype.ext hA⟩

private theorem sl_comp {n : ℕ} {F E K : Type*} [Field F] [Field E] [Field K]
    (f : F →+* E) (e : E →+* K) (x : SL n F) : map e (map f x) = map (e.comp f) x := rfl

private theorem word_comp {n : ℕ} {F K : Type*} [Field F] [Field K] (f : F →+* K)
    (w : Fin n → FreeGroup (Fin (n + 1))) (x : Fin (n + 1) → SL n F) :
    wordMap w (fun i => map f (x i)) = fun j => map f (wordMap w x j) := by
  have h : FreeGroup.lift (fun i => map (n := Fin n) f (x i)) = (map f).comp (FreeGroup.lift x) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact funext fun j => DFunLike.congr_fun h (w j)

private theorem eval_comp {n : ℕ} {F K : Type*} [Field F] [Field K] (f : F →+* K)
    (P : MvPolynomial (Fin n × Fin n × Fin n) F) (y : Fin n → SL n F) :
    MvPolynomial.eval (entries (fun j => map f (y j))) (MvPolynomial.map f P) =
      f (MvPolynomial.eval (entries y) P) := by
  change MvPolynomial.eval (f ∘ entries y) (MvPolynomial.map f P) = _
  have h : (MvPolynomial.eval (f ∘ entries y)).comp (MvPolynomial.map f) =
      f.comp (MvPolynomial.eval (entries y)) := by
    ext <;> simp
  exact DFunLike.congr_fun h P

private theorem countable_closure {K : Type*} [Field K] {s : Set K} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact (Subfield.cardinalMk_closure_le_max s).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hs) le_rfl)

private theorem small_base {K : Type*} [Field K] [IsAlgClosed K] {s : Set K}
    (hs : s.Countable) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Countable F)
      (f : F →+* K), s ⊆ Set.range f := by
  classical
  let L := Subfield.closure s
  have : Countable L := countable_closure hs
  let M := algebraicClosure L K
  have : Countable M := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max L M).trans (max_le
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl))
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed L (K := M)
  let F := Shrink.{0} M
  let e : F ≃+* M := Shrink.ringEquiv.{0} M
  let f : F →+* K := M.val.toRingHom.comp e.toRingHom
  have hclosed : IsAlgClosed F := by
    apply IsAlgClosed.of_exists_root F
    intro p _ hp
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.toRingHom) (by
      rw [Polynomial.degree_map_eq_of_injective e.injective]
      exact fun h => hp.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h))
    refine ⟨e.symm x, e.injective ?_⟩
    have hz := hx.eq_zero
    rw [← e.apply_symm_apply x] at hz
    change (p.map e.toRingHom).eval (e.toRingHom (e.symm x)) = 0 at hz
    rw [Polynomial.eval_map_apply] at hz
    simpa using hz
  refine ⟨F, inferInstance, hclosed, e.injective.countable, f, ?_⟩
  intro k hk
  let z : L := ⟨k, Subfield.subset_closure hk⟩
  exact ⟨e.symm (algebraMap L M z), by simp [f]; rfl⟩

private theorem small_extension {F : Type} [Field F] [Countable F] {K : Type*} [Field K]
    (f : F →+* K) {s : Set K} (hs : s.Countable) :
    ∃ (E : Type) (_ : Field E) (j : F →+* E) (e : E →+* K),
      e.comp j = f ∧ s ⊆ Set.range e := by
  classical
  let L := Subfield.closure (Set.range f ∪ s)
  have : Countable L := countable_closure ((Set.countable_range f).union hs)
  let E := Shrink.{0} L
  let iso : E ≃+* L := Shrink.ringEquiv.{0} L
  let e := L.subtype.comp iso.toRingHom
  have hf (a : F) : f a ∈ L := Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  let j := iso.symm.toRingHom.comp (f.codRestrict L hf)
  refine ⟨E, inferInstance, j, e, ?_, ?_⟩
  · ext a
    simp [e, j]
  · intro k hk
    exact ⟨iso.symm ⟨k, Subfield.subset_closure (Or.inr hk)⟩, by simp [e]⟩

private theorem lift_conj {n : ℕ} {F K : Type*} [Field F] [Field K] (e : F →+* K)
    {x g : SL n F} {c : SL n K} (h : c * map e x * c⁻¹ = map e g)
    (hc : ∀ i j, (c : Matrix (Fin n) (Fin n) K) i j ∈ Set.range e) : IsConj x g := by
  obtain ⟨a, rfl⟩ := sl_lift e c hc
  exact isConj_iff.mpr ⟨a, sl_inj e (by simpa only [map_mul, map_inv] using h)⟩

/- A violating fiber has a finite witness: B + 1 tuples and their conjugators.
Adjoin all their entries to the countable coefficient field to test that witness
in a field in Type 0. -/
set_option maxHeartbeats 1000000 in
private theorem lift_bound {n B : ℕ} {F : Type} [Field F] [Countable F]
    {K : Type*} [Field K] (f : F →+* K) (g : SL n F)
    (w : Fin n → FreeGroup (Fin (n + 1))) (P : MvPolynomial (Fin n × Fin n × Fin n) F)
    (hb : ∀ (E : Type) [Field E] (j : F →+* E) (y : Fin n → SL n E),
      MvPolynomial.eval (entries y) (MvPolynomial.map j P) ≠ 0 →
      ({x : Fin (n + 1) → SL n E | (∀ i, IsConj (x i) (map j g)) ∧ wordMap w x = y} : Set _).encard ≤ B)
    (y : Fin n → SL n K) (hy : MvPolynomial.eval (entries y) (MvPolynomial.map f P) ≠ 0) :
    ({x : Fin (n + 1) → SL n K | (∀ i, IsConj (x i) (map f g)) ∧ wordMap w x = y} : Set _).encard ≤ B := by
  classical
  let S : Set (Fin (n + 1) → SL n K) :=
    {x | (∀ i, IsConj (x i) (map f g)) ∧ wordMap w x = y}
  by_contra! h
  have hcard : ((B + 1 : ℕ) : ℕ∞) ≤ ENat.card S := by
    change (↑B : ℕ∞) < S.encard at h
    exact Order.add_one_le_of_lt h
  let em := Fin.Embedding.restrictSurjective_of_le_ENatCard (α := S) (m := 0) (n := B + 1)
    (Nat.zero_le _) hcard
  let emp : Fin 0 ↪ S := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  obtain ⟨xs, _⟩ := em emp
  have hx (b : Fin (B + 1)) : (∀ i, IsConj ((xs b).1 i) (map f g)) ∧
      wordMap w (xs b).1 = y := (xs b).2
  choose c hc using fun b i => isConj_iff.mp ((hx b).1 i)
  let ys := Set.range (entries y)
  let xx := Set.range (fun p : Fin (B + 1) × Fin (n + 1) × Fin n × Fin n =>
    ((xs p.1).1 p.2.1 : Matrix (Fin n) (Fin n) K) p.2.2.1 p.2.2.2)
  let cc := Set.range (fun p : Fin (B + 1) × Fin (n + 1) × Fin n × Fin n =>
    (c p.1 p.2.1 : Matrix (Fin n) (Fin n) K) p.2.2.1 p.2.2.2)
  obtain ⟨E, _, j, e, hj, he⟩ := small_extension f
    (s := ys ∪ (xx ∪ cc)) ((Set.countable_range _).union
      ((Set.countable_range _).union (Set.countable_range _)))
  have hyent (i k l : Fin n) : (y i : Matrix (Fin n) (Fin n) K) k l ∈ Set.range e :=
    he (Or.inl ⟨(i, k, l), rfl⟩)
  choose Y hY using fun i => sl_lift e (y i) (hyent i)
  have hxent (b : Fin (B + 1)) (i : Fin (n + 1)) (k l : Fin n) :
      ((xs b).1 i : Matrix (Fin n) (Fin n) K) k l ∈ Set.range e :=
    he (Or.inr (Or.inl ⟨(b,i,k,l), rfl⟩))
  choose X hX using fun b i => sl_lift e ((xs b).1 i) (hxent b i)
  have hEY : (fun i => map e (Y i)) = y := funext hY
  have hYP : MvPolynomial.eval (entries Y) (MvPolynomial.map j P) ≠ 0 := by
    intro hz
    apply hy
    have hh := eval_comp e (MvPolynomial.map j P) Y
    rw [hEY, hz, map_zero, MvPolynomial.map_map, hj] at hh
    exact hh
  have hpieces (b : Fin (B + 1)) :
      (∀ i, IsConj (X b i) (map j g)) ∧ wordMap w (X b) = Y := by
    constructor
    · intro i
      apply lift_conj e (c := c b i)
      · simpa only [hX, sl_comp, hj] using hc b i
      · intro k l
        exact he (Or.inr (Or.inr ⟨(b,i,k,l), rfl⟩))
    · have hh := word_comp e w (X b)
      simp only [hX, (hx b).2] at hh
      exact funext fun i => sl_inj e ((congrFun hh i).symm.trans (hY i).symm)
  let T : Set (Fin (n + 1) → SL n E) :=
    {x | (∀ i, IsConj (x i) (map j g)) ∧ wordMap w x = Y}
  let inj : Fin (B + 1) ↪ T := ⟨fun b => ⟨X b, hpieces b⟩, by
    intro b b' hbb
    apply xs.injective
    apply Subtype.ext
    funext i
    have hxx := congrArg (fun q : T => map (n := Fin n) e (q.1 i)) hbb
    simpa only [hX] using hxx⟩
  have hh := (ENat.card_le_card_of_injective inj.injective).trans (hb E j Y hYP)
  have hlt : (B : ℕ∞) < ((B + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self B
  exact (not_le_of_gt hlt) (by simpa using hh)

set_option maxHeartbeats 1000000 in
private theorem combine (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 2 ≤ n) :
    ∃ B : ℕ, ∀ (F : Type) [Field F] [IsAlgClosed F], ∀ g : SL n F,
      Squarefree (Matrix.charpoly (g : Matrix (Fin n) (Fin n) F)) →
      ∃ (w : Fin n → FreeGroup (Fin (n + 1))) (P : MvPolynomial (Fin n × Fin n × Fin n) F),
        (∃ x : Fin (n + 1) → SL n F,
          (∀ i, IsConj (x i) g) ∧ MvPolynomial.eval (entries (wordMap w x)) P ≠ 0) ∧
        ∀ (E : Type) [Field E] (f : F →+* E) (y : Fin n → SL n E),
          MvPolynomial.eval (entries y) (MvPolynomial.map f P) ≠ 0 →
          ({x : Fin (n + 1) → SL n E | (∀ i, IsConj (x i) (map f g)) ∧ wordMap w x = y} : Set _).encard ≤ B := by
  by_cases hn2 : n = 2
  · subst n
    obtain ⟨B, hB⟩ := h2
    refine ⟨max 2 B, ?_⟩
    intro F _ _ g hg
    by_cases hs : (2 : F) ≠ 0 ∧ ∃ (a : F) (d : SL 2 F), a ^ 2 = -1 ∧
        (d : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![a, -a] ∧ IsConj g d
    · obtain ⟨hc, a, d, ha, hd, hgd⟩ := hs
      have hclass (z : SL 2 F) : IsConj z d ↔ IsConj z g :=
        ⟨fun h => h.trans hgd.symm, fun h => h.trans hgd⟩
      obtain ⟨hhit, hbound⟩ := h1 F hc a ha d hd
      simp only [hclass] at hhit
      refine ⟨_, _, hhit, ?_⟩
      intro E _ f y hy
      have he := (map f).map_isConj hgd
      have heq (z : SL 2 E) : IsConj z (map f d) ↔ IsConj z (map f g) :=
        ⟨fun h => h.trans he.symm, fun h => h.trans he⟩
      have hb := hbound E f y hy
      simp only [heq] at hb
      exact hb.trans (by exact_mod_cast le_max_left 2 B)
    · have hr : (2 : F) = 0 ∨ ¬ ∃ (a : F) (d : SL 2 F), a ^ 2 = -1 ∧
          (d : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal ![a, -a] ∧ IsConj g d := by
        by_cases hc : (2 : F) = 0
        · exact Or.inl hc
        · exact Or.inr fun hd => hs ⟨hc, hd⟩
      obtain ⟨w, P, hhit, hbound⟩ := hB F g hg hr
      exact ⟨w, P, hhit, fun E _ f y hy => (hbound E f y hy).trans (by exact_mod_cast le_max_right 2 B)⟩
  · exact h3 n (by omega)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_469174.main := by
  classical
  intro h1 h2 h3 n hn
  obtain ⟨B, hB⟩ := combine h1 h2 h3 n hn
  refine ⟨B, ?_⟩
  intro K _ _ g hg
  let s := Set.range (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) K) ij.1 ij.2)
  obtain ⟨F, _, _, _, f, hf⟩ := small_base (Set.countable_range _ : s.Countable)
  obtain ⟨g₀, rfl⟩ := sl_lift f g (fun i j => hf ⟨(i,j), rfl⟩)
  have hg₀ : Squarefree (Matrix.charpoly (g₀ : Matrix (Fin n) (Fin n) F)) := by
    change Squarefree (((g₀ : Matrix (Fin n) (Fin n) F).map f).charpoly) at hg
    rw [Matrix.charpoly_map] at hg
    intro q hq
    apply (Polynomial.isUnit_map f).mp
    apply hg
    simpa only [map_mul, Polynomial.coe_mapRingHom] using map_dvd (Polynomial.mapRingHom f) hq
  obtain ⟨w, P, ⟨x, hx, hxP⟩, hb⟩ := hB F g₀ hg₀
  refine ⟨w, MvPolynomial.map f P, ⟨fun i => map f (x i), fun i => (map f).map_isConj (hx i), ?_⟩, ?_⟩
  · rw [word_comp, eval_comp]
    exact (map_ne_zero f).mpr hxP
  · exact lift_bound f g₀ w P hb

end OMA.R_mo_469174_R1
