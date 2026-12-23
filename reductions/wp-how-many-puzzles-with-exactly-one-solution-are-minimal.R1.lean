import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

-- Reduction of the labelled minimal Sudoku count. Credit: @ipt01titus
namespace OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R1

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-- Count the central layers after fixing the first row of the completion.
The factor restores all digit labels. The central upper allowance leaves
room for the unconditional sparse bound and the remaining tail. -/
def H1 : Prop :=
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let central := Nat.card {p : Normal //
    Nat.card {x : Cell // p.val x ≠ none} ∈ Set.Icc 23 30}
  30 * 10 ^ 36 ≤ 362880 * central ∧ 362880 * central ≤ 3128 * 10 ^ 34

/-- Only two small intermediate layers and the dense layers through fifty remain. -/
def H2 : Prop :=
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let rest := Nat.card {p : Normal //
    let k := Nat.card {x : Cell // p.val x ≠ none}
    k ∈ Set.Icc 21 22 ∨ k ∈ Set.Icc 31 50}
  362880 * rest ≤ 25 * 10 ^ 33

lemma relabel_solution (e : Equiv.Perm Digit) {p : Puzzle} {g : Grid}
    (hg : IsSolution p g) :
    IsSolution (fun x => e.optionCongr (p x)) (fun x => e (g x)) := by
  refine ⟨fun x y hxy hgroup => e.injective.ne (hg.1 x y hxy hgroup), ?_⟩
  intro x d hx
  have hc : p x = some (e.symm d) := e.optionCongr.injective (by simpa using hx)
  change e (g x) = d
  rw [hg.2 x _ hc, e.apply_symm_apply]

lemma relabel_proper (e : Equiv.Perm Digit) {p : Puzzle} (hp : IsProper p) :
    IsProper (fun x => e.optionCongr (p x)) := by
  obtain ⟨g, hg, hu⟩ := hp
  refine ⟨fun x => e (g x), relabel_solution e hg, ?_⟩
  intro k hk
  have hk' : IsSolution p (fun x => e.symm (k x)) := by
    simpa only [Equiv.optionCongr_symm, Equiv.symm_apply_apply] using relabel_solution e.symm hk
  have h := hu _ hk'
  funext x
  exact e.symm_apply_eq.mp (congrFun h x)

lemma relabel_erase (e : Equiv.Perm Digit) (p : Puzzle) (x : Cell) :
    eraseClue (fun y => e.optionCongr (p y)) x =
      fun y => e.optionCongr (eraseClue p x y) := by
  funext y
  by_cases h : y = x
  · subst y
    simp [eraseClue]
  · simp [eraseClue, Function.update_of_ne h]

lemma relabel_minimal (e : Equiv.Perm Digit) {p : Puzzle} (hp : IsMinimal p) :
    IsMinimal (fun x => e.optionCongr (p x)) := by
  refine ⟨relabel_proper e hp.1, ?_⟩
  intro x hx he
  have hx' : p x ≠ none := fun h => hx (by simp [h])
  rw [relabel_erase] at he
  apply hp.2 x hx'
  simpa only [Equiv.optionCongr_symm, Equiv.symm_apply_apply] using relabel_proper e.symm he

lemma relabel_clue_count (e : Equiv.Perm Digit) (p : Puzzle) :
    Nat.card {x : Cell // e.optionCongr (p x) ≠ none} = Nat.card {x : Cell // p x ≠ none} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  cases h : p x <;> simp

/-- The first row of the completed grid distinguishes all digit relabelings,
even when the puzzle itself contains no clues in that row. -/
lemma count_normalized_by_size (P : ℕ → Prop) :
    Nat.card {p : Puzzle // IsMinimal p ∧ P (Nat.card {x : Cell // p x ≠ none})} =
      362880 * Nat.card {p : {q : Puzzle // IsMinimal q ∧
        ∃ g, IsSolution q g ∧ ∀ j : Digit, g (0, j) = j} //
          P (Nat.card {x : Cell // p.val x ≠ none})} := by
  classical
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let Restricted := {p : Normal // P (Nat.card {x : Cell // p.val x ≠ none})}
  let expand : Equiv.Perm Digit × Restricted →
      {p : Puzzle // IsMinimal p ∧ P (Nat.card {x : Cell // p x ≠ none})} :=
    fun ⟨e, p⟩ => ⟨fun x => e.optionCongr (p.val.val x), relabel_minimal e p.val.property.1,
      by rw [relabel_clue_count]; exact p.property⟩
  have inj : Function.Injective expand := by
    rintro ⟨e, p⟩ ⟨f, q⟩ heq
    have same : (fun x => e.optionCongr (p.val.val x)) = (fun x => f.optionCongr (q.val.val x)) :=
      congrArg Subtype.val heq
    obtain ⟨g, hg, hrow⟩ := p.val.property.2
    obtain ⟨k, hk, krow⟩ := q.val.property.2
    have hg' := relabel_solution e hg
    rw [same] at hg'
    have hsol := (relabel_proper f q.val.property.1.1).unique hg' (relabel_solution f hk)
    have hef : e = f := by
      apply Equiv.ext
      intro j
      simpa only [hrow, krow] using congrFun hsol (0, j)
    subst f
    have hpq : p = q := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact e.optionCongr.injective (congrFun same x)
    subst q
    rfl
  have surj : Function.Surjective expand := by
    intro p
    obtain ⟨g, hg, _⟩ := p.property.1.1
    have hi : Function.Injective (fun j : Digit => g (0, j)) := by
      intro i j h
      by_contra hij
      exact hg.1 (0, i) (0, j) (fun he => hij (congrArg Prod.snd he)) (Or.inl rfl) h
    let e : Equiv.Perm Digit := Equiv.ofBijective (fun j : Digit => g (0, j))
      ⟨hi, Finite.surjective_of_injective hi⟩
    let q : Normal := ⟨fun x => e.symm.optionCongr (p.val x),
      relabel_minimal e.symm p.property.1, fun x => e.symm (g x),
      relabel_solution e.symm hg, fun j => e.symm_apply_apply j⟩
    have hq : P (Nat.card {x : Cell // q.val x ≠ none}) := by
      change P (Nat.card {x : Cell // e.symm.optionCongr (p.val x) ≠ none})
      rw [relabel_clue_count]
      exact p.property.2
    refine ⟨(e, ⟨q, hq⟩), Subtype.ext ?_⟩
    funext x
    exact e.optionCongr.apply_symm_apply (p.val x)
  have hc := Nat.card_congr (Equiv.ofBijective expand ⟨inj, surj⟩)
  have hperm : Nat.card (Equiv.Perm Digit) = 362880 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [Nat.card_prod, hperm] at hc
  exact hc.symm

lemma count_normalized :
    minimalCount = 362880 * Nat.card {p : Puzzle // IsMinimal p ∧
      ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j} := by
  have h := count_normalized_by_size (fun _ => True)
  simpa only [and_true, Nat.card_subtype_true, minimalCount] using h

lemma deletion_witness {p : Puzzle} {g : Grid} (hp : IsMinimal p) (hg : IsSolution p g)
    (x : Cell) (hx : p x ≠ none) :
    ∃ h, IsSolution (eraseClue p x) h ∧ h x ≠ g x := by
  by_contra! h
  apply hp.2 x hx
  have he : IsSolution (eraseClue p x) g := by
    refine ⟨hg.1, ?_⟩
    intro y d hy
    by_cases hxy : y = x
    · subst y
      simp [eraseClue] at hy
    · exact hg.2 y d (by simpa [eraseClue, Function.update_of_ne hxy] using hy)
  refine ⟨g, he, ?_⟩
  intro k hk
  apply hp.1.unique _ hg
  refine ⟨hk.1, ?_⟩
  intro y d hy
  by_cases hxy : y = x
  · subst y
    exact (h k hk).trans (hg.2 x d hy)
  · exact hk.2 y d (by simpa [eraseClue, Function.update_of_ne hxy] using hy)

lemma digit_in_unit {g : Grid} (hg : IsValidGrid g) (u : Digit → Cell)
    (hu : Function.Injective u) (hs : ∀ i j, SameGroup (u i) (u j)) (d : Digit) :
    ∃ i, g (u i) = d := by
  apply Finite.surjective_of_injective (f := fun i => g (u i)) _ d
  intro i j h
  by_contra hn
  exact hg _ _ (hu.ne hn) (hs i j) h

lemma digit_in_box {g : Grid} (hg : IsValidGrid g) (b s : Fin 3) (d : Digit) :
    ∃ x : Cell, g x = d ∧ x.1.val / 3 = b.val ∧ x.2.val / 3 = s.val := by
  let u (t : Digit) : Cell :=
    (⟨3*b.val + t.val/3, by omega⟩, ⟨3*s.val + t.val%3, by omega⟩)
  have band (i : Digit) : (u i).1.val / 3 = b.val := by dsimp [u]; omega
  have stack (i : Digit) : (u i).2.val / 3 = s.val := by dsimp [u]; omega
  have hi : Function.Injective u := by
    intro i j h
    have hr := congrArg (fun x : Cell => x.1.val) h
    have hc := congrArg (fun x : Cell => x.2.val) h
    dsimp [u] at hr hc
    apply Fin.ext
    omega
  obtain ⟨i,h⟩ := digit_in_unit hg u hi
    (fun i j => Or.inr (Or.inr ⟨(band i).trans (band j).symm, (stack i).trans (stack j).symm⟩)) d
  exact ⟨_,h,band i,stack i⟩

/-- For each digit a minimal puzzle leaves an occurrence blank in all three
bands or in all three stacks. A full band and a full stack for that digit
would force the clue in their intersection even after it was removed. -/
lemma missing_in_strips {p : Puzzle} {g : Grid} (hp : IsMinimal p) (hg : IsSolution p g) (d : Digit) :
    (∀ b : Fin 3, ∃ x : Cell, g x = d ∧ p x = none ∧ x.1.val / 3 = b.val) ∨
    (∀ s : Fin 3, ∃ x : Cell, g x = d ∧ p x = none ∧ x.2.val / 3 = s.val) := by
  by_contra! bad
  obtain ⟨⟨b, hb⟩, ⟨s, hs⟩⟩ := bad
  obtain ⟨x, hx, xb, xs⟩ := digit_in_box hg.1 b s d
  have clue : p x ≠ none := fun h => hb x hx h xb
  obtain ⟨h,hh,hd⟩ := deletion_witness hp hg x clue
  obtain ⟨z, hz, zb, zs⟩ := digit_in_box hh.1 b s d
  have agree (y : Cell) (hy : g y = d) (hne : y ≠ x) (hcl : p y ≠ none) : h y = d := by
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hcl
    have orig := hg.2 y v hv
    have after := hh.2 y v (by simpa [eraseClue, Function.update_of_ne hne] using hv)
    exact after.trans (orig.symm.trans hy)
  have same (y : Cell) (hy : g y = d) (hne : y ≠ x) (hcl : p y ≠ none)
      (peer : SameGroup z y) : False := by
    have hzy : z = y := by
      by_contra hn
      exact hh.1 _ _ hn peer (hz.trans (agree y hy hne hcl).symm)
    subst y
    exact hg.1 _ _ hne (Or.inr (Or.inr ⟨zb.trans xb.symm,zs.trans xs.symm⟩)) (hy.trans hx.symm)
  have row : z.1 = x.1 := by
    by_contra hne
    obtain ⟨j,hj⟩ := digit_in_unit hg.1 (fun j => (z.1,j))
      (fun _ _ h => congrArg Prod.snd h) (fun _ _ => Or.inl rfl) d
    exact same (z.1,j) hj (fun he => by
      have hr := congrArg (fun t : Cell => t.1) he
      exact hne hr)
      (fun hn => hb _ hj hn zb) (Or.inl rfl)
  have col : z.2 = x.2 := by
    by_contra hne
    obtain ⟨i,hi⟩ := digit_in_unit hg.1 (fun i => (i,z.2))
      (fun _ _ h => congrArg Prod.fst h) (fun _ _ => Or.inr (Or.inl rfl)) d
    exact same (i,z.2) hi (fun he => by
      have hc := congrArg (fun t : Cell => t.2) he
      exact hne hc)
      (fun hn => hs _ hi hn zs) (Or.inr (Or.inl rfl))
  have zx : z = x := Prod.ext row col
  rw [zx] at hz
  exact hd (hz.trans hx.symm)

lemma minimal_clues_le_fifty_four (p : Puzzle) (hp : IsMinimal p) :
    Nat.card {x : Cell // p x ≠ none} ≤ 54 := by
  classical
  obtain ⟨g, hg, _⟩ := hp.1
  have picks (d : Digit) : ∃ f : Fin 3 → Cell, Function.Injective f ∧
      ∀ i, g (f i) = d ∧ p (f i) = none := by
    rcases missing_in_strips hp hg d with h | h <;> choose f hv hn hs using h <;>
      exact ⟨f, fun i j he => Fin.ext (by rw [← hs i, he, hs j]), fun i => ⟨hv i,hn i⟩⟩
  choose f hi hv using picks
  let F (z : Digit × Fin 3) : {x : Cell // p x = none} := ⟨f z.1 z.2, (hv _ _).2⟩
  have inj : Function.Injective F := by
    rintro ⟨d,i⟩ ⟨e,j⟩ h
    have heq : f d i = f e j := congrArg Subtype.val h
    have deq : d = e := (hv d i).1.symm.trans ((congrArg g heq).trans (hv e j).1)
    subst e
    exact Prod.ext rfl (hi d heq)
  have hb := Fintype.card_le_of_injective F inj
  have hall := Fintype.card_subtype_compl (fun x : Cell => p x = none)
  simp [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hb hall ⊢
  omega

/-- A replacement arc is accompanied by a free arc entering its first
vertex and a free arc leaving its second vertex. When only three original
occurrences are blank this allows at most three replacement arcs. -/
lemma replacement_arc_budget (H : Finset Digit) (W O : Finset Cell)
    (hlo : 3 ≤ H.card) (hhi : H.card ≤ 6)
    (hw : W ⊆ H.offDiag) (ho : O ⊆ H.offDiag) (hd : Disjoint W O)
    (path : ∀ x ∈ W, x.1 ∈ O.image Prod.snd ∧ x.2 ∈ O.image Prod.fst) :
    3 * W.card + 60 ≤ 23 * H.card := by
  classical
  let A := O.image Prod.snd
  let B := O.image Prod.fst
  have ha : A ⊆ H := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_offDiag.mp (ho hz)).2.1
  have hb : B ⊆ H := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_offDiag.mp (ho hz)).1
  have free := Finset.card_le_card (Finset.union_subset hw ho)
  rw [Finset.card_union_of_disjoint hd, Finset.offDiag_card] at free
  have ac : A.card ≤ O.card := Finset.card_image_le
  have bc : B.card ≤ O.card := Finset.card_image_le
  have sub : W ∪ (A ∩ B).diag ⊆ A ×ˢ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_product.mpr (path x hx)
    · obtain ⟨hi, he⟩ := Finset.mem_diag.mp hx
      exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp hi).1, he ▸ (Finset.mem_inter.mp hi).2⟩
  have dis : Disjoint W (A ∩ B).diag := Finset.disjoint_left.mpr (fun x hx hh =>
    (Finset.mem_offDiag.mp (hw hx)).2.2 (Finset.mem_diag.mp hh).2)
  have size := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.diag_card, Finset.card_product] at size
  have ov := Finset.card_union_add_card_inter A B
  have un := Finset.card_le_card (Finset.union_subset ha hb)
  have small (t : ℕ) (ht : O.card ≤ t) : W.card ≤ t*t :=
    (Nat.le_add_right _ _).trans (size.trans (Nat.mul_le_mul (ac.trans ht) (bc.trans ht)))
  rcases (show H.card = 3 ∨ H.card = 4 ∨ H.card = 5 ∨ H.card = 6 by omega)
    with hh | hh | hh | hh <;> rw [hh] at free ⊢
  · have w : W.card ≤ 3 := by
      by_contra! h
      have t : O.card ≤ 2 := by omega
      have aa : A.card ≤ 2 := ac.trans t
      have bb : B.card ≤ 2 := bc.trans t
      by_cases a : A.card ≤ 1
      · have := Nat.mul_le_mul a bb
        omega
      by_cases b : B.card ≤ 1
      · have := Nat.mul_le_mul aa b
        omega
      have ae : A.card = 2 := by omega
      have be : B.card = 2 := by omega
      rw [ae,be] at size
      omega
    omega
  · by_cases h : O.card ≤ 2
    · have := small 2 h; omega
    · omega
  · by_cases h : O.card ≤ 2
    · have := small 2 h; omega
    · omega
  · by_cases h : O.card ≤ 3
    · have := small 3 h; omega
    · omega

/-- In a valid grid the columns containing one specific digit form a
permutation of the rows. -/
lemma permutation_for_digit {g : Grid} (hg : IsValidGrid g) (d : Digit) :
    ∃ e : Equiv.Perm Digit, ∀ (i j : Digit), g (i,j) = d ↔ e i = j := by
  have ex (i : Digit) := digit_in_unit hg (fun j => (i,j))
    (fun _ _ h => congrArg Prod.snd h) (fun _ _ => Or.inl rfl) d
  choose col hc using ex
  have inj : Function.Injective col := by
    intro i j h
    by_contra hn
    exact hg (i,col i) (j,col j) (fun he => hn (congrArg Prod.fst he))
      (Or.inr (Or.inl h)) ((hc i).trans (hc j).symm)
  refine ⟨Equiv.ofBijective col ⟨inj,Finite.surjective_of_injective inj⟩, ?_⟩
  intro i j
  change g (i,j) = d ↔ col i = j
  constructor
  · intro h
    by_contra hn
    exact hg (i,col i) (i,j) (fun he => hn (congrArg Prod.snd he))
      (Or.inl rfl) ((hc i).trans h.symm)
  · rintro rfl
    exact hc i

/-- For a fixed incoming digit, normalize the columns so its original
occurrences lie on the diagonal. Every nontrivial cycle in an alternative
placement supplies the two free arcs needed by the counting lemma. -/
lemma incoming_digit_budget {p : Puzzle} {g : Grid} (hg : IsSolution p g)
    (d : Digit) (S : Finset Cell)
    (hw : ∀ x ∈ S, p x ≠ none ∧ g x ≠ d ∧
      ∃ h, IsSolution (eraseClue p x) h ∧ h x = d)
    (D : Finset Cell) (hD : ∀ x, x ∈ D ↔ g x = d ∧ p x = none)
    (hlo : 3 ≤ D.card) (hhi : D.card ≤ 6) :
    3 * S.card + 60 ≤ 23 * D.card := by
  classical
  obtain ⟨e, he⟩ := permutation_for_digit hg.1 d
  let H := Finset.univ.filter (fun i : Digit => p (i,e i) = none)
  have hH (i : Digit) : i ∈ H ↔ p (i,e i) = none := by simp [H]
  have diag (i : Digit) : g (i,e i) = d := (he _ _).mpr rfl
  have eqD : H.image (fun i => (i,e i)) = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact (hD _).mpr ⟨diag _,(hH _).mp hi⟩
    · intro hx
      obtain ⟨hv,hp⟩ := (hD _).mp hx
      have hh := (he x.1 x.2).mp hv
      apply Finset.mem_image.mpr
      exact ⟨x.1, (hH _).mpr (by simpa [hh] using hp), Prod.ext rfl hh⟩
  have cardH : H.card = D.card := by
    rw [← eqD, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  let norm (x : Cell) : Cell := (x.1,e.symm x.2)
  let undo (x : Cell) : Cell := (x.1,e x.2)
  have back (x : Cell) : undo (norm x) = x := by simp [undo,norm]
  let W := S.image norm
  let O := H.offDiag.filter (fun z => p (undo z) = none)
  have cardW : W.card = S.card := Finset.card_image_of_injective _ (fun x y h =>
    (back x).symm.trans ((congrArg undo h).trans (back y)))
  have raw (x : Cell) (hx : x ∈ S) :
      norm x ∈ H.offDiag ∧ (norm x).1 ∈ O.image Prod.snd ∧ (norm x).2 ∈ O.image Prod.fst := by
    obtain ⟨hc, hdiff, u, hu, ux⟩ := hw x hx
    obtain ⟨f, hf⟩ := permutation_for_digit hu.1 d
    let π := f.trans e.symm
    let i := x.1
    let j := e.symm x.2
    have ij : π i = j := by
      change e.symm (f x.1) = e.symm x.2
      rw [(hf x.1 x.2).mp ux]
    have ne : i ≠ j := by
      intro h
      apply hdiff ((he x.1 x.2).mpr ?_)
      exact (e.symm_apply_eq.mp h.symm).symm
    have diffblank (y : Cell) (hn : y ≠ x) (hd : u y ≠ g y) : p y = none := by
      by_contra h
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp h
      have huv := hu.2 y v (by simpa [eraseClue, Function.update_of_ne hn] using hv)
      exact hd (huv.trans (hg.2 y v hv).symm)
    have moved (a : Digit) (ha : π a ≠ a) : a ∈ H := by
      apply (hH _).mpr
      apply diffblank
      · intro same
        exact hdiff (same ▸ diag a)
      · intro same
        have hfa := (hf a (e a)).mp (same.trans (diag a))
        apply ha
        change e.symm (f a) = a
        simp [hfa]
    have off (a : Digit) (ha : π a ≠ a) : (a,π a) ∈ H.offDiag :=
      Finset.mem_offDiag.mpr ⟨moved a ha, moved (π a) (fun h => ha (π.injective h)), Ne.symm ha⟩
    have edge (a : Digit) (ha : π a ≠ a) (hna : a ≠ i) : (a,π a) ∈ O := by
      apply Finset.mem_filter.mpr
      refine ⟨off a ha, diffblank _ (fun h => hna (congrArg Prod.fst h)) ?_⟩
      have hh : e (π a) = f a := e.apply_symm_apply _
      have hv : u (a,e (π a)) = d := (hf _ _).mpr hh.symm
      intro same
      have orig : g (a,e (π a)) = d := same.symm.trans hv
      exact ha (e.injective ((he a _).mp orig)).symm
    have hi : π i ≠ i := ij ▸ ne.symm
    have hj : π j ≠ j := fun h => ne (π.injective (ij.trans h.symm))
    have pred : π.symm i ≠ i := fun h => hi (by simpa [h] using (π.apply_symm_apply i))
    have mp : π (π.symm i) ≠ π.symm i := by simpa using pred.symm
    have hxoff : norm x ∈ H.offDiag := by
      change (i,j) ∈ H.offDiag
      simpa only [ij] using off i hi
    refine ⟨hxoff, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨_,edge (π.symm i) mp pred,π.apply_symm_apply i⟩
    · exact Finset.mem_image.mpr ⟨_,edge j hj ne.symm,rfl⟩
  have wsub : W ⊆ H.offDiag := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (raw y hy).1
  have sep : Disjoint W O := Finset.disjoint_left.mpr (by
    intro x hx ho
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (hw y hy).1 (by simpa only [back] using (Finset.mem_filter.mp ho).2))
  have paths : ∀ x ∈ W, x.1 ∈ O.image Prod.snd ∧ x.2 ∈ O.image Prod.fst := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (raw y hy).2
  rw [← cardH, ← cardW]
  exact replacement_arc_budget H W O (cardH ▸ hlo) (cardH ▸ hhi) wsub (Finset.filter_subset _ _) sep paths

/-- A minimal grid has at most fifty clues. For a putative grid with at
least 51 clues there are 3 to 6 blanks of each digit. Partition the clues
by the incoming digit in one alternative completion of each deletion. -/
lemma minimal_clues_le_fifty (p : Puzzle) (hp : IsMinimal p) :
    Nat.card {x : Cell // p x ≠ none} ≤ 50 := by
  classical
  obtain ⟨g,hg,_⟩ := hp.1
  let clues := Finset.univ.filter (fun x : Cell => p x ≠ none)
  let blanks := Finset.univ.filter (fun x : Cell => p x = none)
  have size : Nat.card {x : Cell // p x ≠ none} = clues.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [size]
  by_contra! large
  have full : clues.card + blanks.card = 81 := by
    simpa [clues, blanks, Fintype.card_prod] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Cell))
        (fun x => p x ≠ none))
  let D (d : Digit) := blanks.filter (fun x => g x = d)
  have memD (d : Digit) (x : Cell) : x ∈ D d ↔ g x = d ∧ p x = none := by
    simp [D,blanks,and_comm]
  have sumD : blanks.card = ∑ d, (D d).card :=
    Finset.card_eq_sum_card_fiberwise (f := g) (fun _ _ => Finset.mem_univ _)
  have lo (d : Digit) : 3 ≤ (D d).card := by
    have picks : ∃ f : Fin 3 → Cell, Function.Injective f ∧ ∀ i, f i ∈ D d := by
      rcases missing_in_strips hp hg d with h | h <;> choose f hv hn hs using h <;>
        exact ⟨f, fun i j he => Fin.ext (by rw [← hs i, he, hs j]),
          fun i => (memD d _).mpr ⟨hv i,hn i⟩⟩
    obtain ⟨f,hi,hm⟩ := picks
    have sub : Finset.univ.image f ⊆ D d := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hm i
    simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card sub
  have hi (d : Digit) : (D d).card ≤ 6 := by
    have rest := Finset.sum_le_sum (s := Finset.univ.erase d) (fun i _ => lo i)
    have add := Finset.sum_erase_add (Finset.univ : Finset Digit) (fun e => (D e).card) (Finset.mem_univ d)
    simp at rest
    omega
  let alt (x : Cell) : Grid := if h : p x ≠ none then (deletion_witness hp hg x h).choose else g
  let incoming (x : Cell) := alt x x
  let S (d : Digit) := clues.filter (fun x => incoming x = d)
  have sumS : clues.card = ∑ d, (S d).card :=
    Finset.card_eq_sum_card_fiberwise (f := incoming) (fun _ _ => Finset.mem_univ _)
  have per (d : Digit) : 3 * (S d).card + 60 ≤ 23 * (D d).card := by
    apply incoming_digit_budget hg d (S d) _ (D d) (memD d) (lo d) (hi d)
    intro x hx
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp hx
    have hcl := (Finset.mem_filter.mp hc).2
    have good : IsSolution (eraseClue p x) (alt x) ∧ alt x x ≠ g x := by
      simpa only [alt,dif_pos hcl] using (deletion_witness hp hg x hcl).choose_spec
    exact ⟨hcl, fun h => good.2 (he.trans h.symm), alt x, good.1, he⟩
  have all := Finset.sum_le_sum (s := (Finset.univ : Finset Digit)) (fun d _ => per d)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← sumS, ← sumD,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at all
  omega

lemma free_moves_dvd {A M : Type} [Finite A] [Finite M] (act : M → A → A)
    (hid : ∃ i, ∀ a, act i a = a)
    (hmul : ∀ i j, ∃ k, ∀ a, act i (act j a) = act k a)
    (hinv : ∀ i, ∃ j, ∀ a, act j (act i a) = a)
    (hfree : ∀ a, Function.Injective (fun i => act i a)) : Nat.card M ∣ Nat.card A := by
  classical
  let s : Setoid A := {
    r := fun a b => ∃ i, act i a = b
    iseqv := {
      refl := fun a => ⟨hid.choose, hid.choose_spec a⟩
      symm := by
        rintro a b ⟨i, rfl⟩
        exact ⟨(hinv i).choose, (hinv i).choose_spec a⟩
      trans := by
        rintro a b c ⟨j, rfl⟩ ⟨i, rfl⟩
        exact ⟨(hmul i j).choose, ((hmul i j).choose_spec a).symm⟩ } }
  let q := Quotient.mk s
  let : Fintype (Quotient s) := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q), Nat.card_sigma]
  apply Finset.dvd_sum
  intro b _
  obtain ⟨a, rfl⟩ := Quotient.exists_rep b
  let f (i : M) : {x // q x = q a} := ⟨act i a,
    (Quotient.sound (s := s) (show s.r a (act i a) from ⟨i, rfl⟩)).symm⟩
  have hi : Function.Injective f := fun _ _ h => hfree a (congrArg Subtype.val h)
  have ho : Function.Surjective f := by
    intro x
    obtain ⟨i, h⟩ := (show s.r a x.val from Quotient.exact x.property.symm)
    exact ⟨i, Subtype.ext h⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi, ho⟩)).symm ▸ dvd_refl _

/-- Row motions are encoded by permutations of the two remaining rows of the
top band, the two lower bands and the three rows in each lower band. -/
lemma legal_row_moves :
    ∃ (M : Type) (_ : Finite M) (row : M → Equiv.Perm Digit),
      Nat.card M = 144 ∧ Function.Injective row ∧
      (∀ a, row a 0 = 0) ∧
      (∀ a (i j : Digit), (row a i).val / 3 = (row a j).val / 3 ↔ i.val / 3 = j.val / 3) ∧
      (∃ i, row i = Equiv.refl Digit) ∧
      (∀ i j, ∃ k, (row i).trans (row j) = row k) ∧
      (∀ i, ∃ j, (row i).symm = row j) := by
  let R := Option (Fin 2) ⊕ (Fin 2 × Fin 3)
  let coord : R → Digit
    | .inl none => 0
    | .inl (some i) => ⟨1 + i.val, by omega⟩
    | .inr (i,j) => ⟨3 + 3*i.val + j.val, by omega⟩
  have bij : Function.Bijective coord := by decide +revert
  let e := Equiv.ofBijective coord bij
  let M := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 3))
  let raw (a : M) : R ≃ R := Equiv.sumCongr a.1.optionCongr
    ((Equiv.prodCongrRight (fun i => a.2.2 i)).trans (Equiv.prodCongr a.2.1 (Equiv.refl _)))
  let row (a : M) : Equiv.Perm Digit := (e.symm.trans (raw a)).trans e
  have move (a : M) (x : R) : row a (e x) = e (raw a x) := by simp [row]
  have atZero (a : M) : row a 0 = 0 := move a (.inl none)
  have band (a : M) (i j : Digit) :
      (row a i).val / 3 = (row a j).val / 3 ↔ i.val / 3 = j.val / 3 := by
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    rw [move, move]
    have top (v : Option (Fin 2)) : (e (.inl v)).val / 3 = 0 := by
      cases v with
      | none => change 0 / 3 = 0; decide
      | some z => change (1 + z.val) / 3 = 0; omega
    have lower (i : Fin 2) (j : Fin 3) : (e (.inr (i,j))).val / 3 = 1+i.val := by
      change (3 + 3*i.val + j.val) / 3 = 1+i.val
      omega
    rcases x with x | ⟨i,k⟩ <;> rcases y with y | ⟨j,l⟩
    · change (e (.inl _)).val / 3 = (e (.inl _)).val / 3 ↔ _
      simp only [top]
    · change (e (.inl _)).val / 3 = (e (.inr (_, _))).val / 3 ↔ _
      simp only [top, lower]
      omega
    · change (e (.inr (_, _))).val / 3 = (e (.inl _)).val / 3 ↔ _
      simp only [top, lower]
      omega
    · change (e (.inr (_, _))).val / 3 = (e (.inr (_, _))).val / 3 ↔ _
      simp [lower, Fin.val_inj]
  have hinj : Function.Injective row := by
    intro a b hab
    have point (x : R) : raw a x = raw b x := by
      apply e.injective
      simp only [← move, hab]
    apply Prod.ext
    · apply Equiv.ext
      intro i
      exact Option.some.inj (Sum.inl.inj (point (.inl (some i))))
    · apply Prod.ext
      · apply Equiv.ext
        intro i
        exact congrArg Prod.fst (Sum.inr.inj (point (.inr (i,0))))
      · funext i
        apply Equiv.ext
        intro j
        exact congrArg Prod.snd (Sum.inr.inj (point (.inr (i,j))))
  have extRow (a b : Equiv.Perm Digit) (h : ∀ x : R, a (e x) = b (e x)) : a = b :=
    Equiv.ext (fun j => (e.surjective j).elim (fun x hx => hx ▸ h x))
  have card : Nat.card M = 144 := by
    simp [M, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  refine ⟨M, inferInstance, row, card, hinj, atZero, band, ?_, ?_, ?_⟩
  · refine ⟨(Equiv.refl _, Equiv.refl _, fun _ => Equiv.refl _), extRow _ _ ?_⟩
    intro x
    rw [move]
    rcases x with (_ | i) | ⟨i,j⟩ <;> rfl
  · intro a b
    refine ⟨(a.1.trans b.1, a.2.1.trans b.2.1, fun i => (a.2.2 i).trans (b.2.2 (a.2.1 i))),
      extRow _ _ ?_⟩
    intro x
    simp only [Equiv.trans_apply, move]
    rcases x with (_ | i) | ⟨i,j⟩ <;> rfl
  · intro a
    refine ⟨(a.1.symm, a.2.1.symm, fun i => (a.2.2 (a.2.1.symm i)).symm),
      extRow _ _ ?_⟩
    intro x
    apply (row a).injective
    simp only [Equiv.apply_symm_apply, move]
    apply congrArg e
    rcases x with (_ | i) | ⟨i,j⟩
    · rfl
    · change Sum.inl (some i) = (Sum.inl (some (a.1 (a.1.symm i))) : R)
      rw [Equiv.apply_symm_apply]
    · change Sum.inr (i,j) = (Sum.inr (a.2.1 (a.2.1.symm i),
        a.2.2 (a.2.1.symm i) ((a.2.2 (a.2.1.symm i)).symm j)) : R)
      simp

lemma reindex_solution {p : Puzzle} {g : Grid} (e : Equiv.Perm Cell)
    (he : ∀ x y, SameGroup (e x) (e y) ↔ SameGroup x y) (hg : IsSolution p g) :
    IsSolution (fun x => p (e x)) (fun x => g (e x)) :=
  ⟨fun x y h hs => hg.1 _ _ (e.injective.ne h) ((he x y).mpr hs),
    fun x => hg.2 (e x)⟩

lemma reindex_minimal (p : Puzzle) (e : Equiv.Perm Cell)
    (he : ∀ x y, SameGroup (e x) (e y) ↔ SameGroup x y) (hp : IsMinimal p) :
    IsMinimal (fun x => p (e x)) := by
  have inv (x y : Cell) : SameGroup (e.symm x) (e.symm y) ↔ SameGroup x y := by
    simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm
  have proper (q : Puzzle) : IsProper (fun y => q (e y)) ↔ IsProper q := by
    constructor
    · rintro ⟨g, hg, hu⟩
      refine ⟨fun x => g (e.symm x), ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using reindex_solution e.symm inv hg
      · intro k hk
        have h := hu _ (reindex_solution e he hk)
        funext x
        simpa only [Equiv.apply_symm_apply] using congrFun h (e.symm x)
    · rintro ⟨g, hg, hu⟩
      refine ⟨fun x => g (e x), reindex_solution e he hg, ?_⟩
      intro k hk
      have hk' : IsSolution q (fun x => k (e.symm x)) := by
        simpa only [Equiv.apply_symm_apply] using reindex_solution e.symm inv hk
      funext x
      simpa only [Equiv.symm_apply_apply] using congrFun (hu _ hk') (e x)
  refine ⟨(proper p).mpr hp.1, ?_⟩
  intro x hx hproper
  apply hp.2 (e x) hx
  apply (proper _).mp
  have erase : (fun y => eraseClue p (e x) (e y)) = eraseClue (fun y => p (e y)) x := by
    funext y
    by_cases h : y = x
    · subst y
      simp [eraseClue]
    · simp [eraseClue, Function.update_of_ne h, Function.update_of_ne (e.injective.ne h)]
  rwa [erase]

lemma row_factor_by_size (P : ℕ → Prop) :
    144 ∣ Nat.card {p : {q : Puzzle // IsMinimal q ∧
      ∃ g, IsSolution q g ∧ ∀ j : Digit, g (0, j) = j} //
      P (Nat.card {x : Cell // p.val x ≠ none})} := by
  classical
  obtain ⟨M, hM, row, card, hinj, top, band, identity, comp, inverse⟩ := legal_row_moves
  let : Finite M := hM
  let Normal := {q : Puzzle // IsMinimal q ∧ ∃ g, IsSolution q g ∧ ∀ j : Digit, g (0,j) = j}
  let A := {p : Normal // P (Nat.card {x : Cell // p.val x ≠ none})}
  let cells (a : M) := Equiv.prodCongr (row a) (Equiv.refl Digit)
  have valid (a : M) (x y : Cell) : SameGroup (cells a x) (cells a y) ↔ SameGroup x y := by
    simp [SameGroup, cells, band]
  let act (a : M) (p : A) : A := by
    let q : Puzzle := fun x => p.val.val (cells a x)
    have hmin : IsMinimal q := reindex_minimal _ _ (valid a) p.val.property.1
    have norm : ∃ k, IsSolution q k ∧ ∀ j : Digit, k (0, j) = j := by
      obtain ⟨g, hg, hr⟩ := p.val.property.2
      exact ⟨_, reindex_solution _ (valid a) hg, fun j => by simpa [cells, top] using hr j⟩
    have eq : Nat.card {x : Cell // q x ≠ none} = Nat.card {x : Cell // p.val.val x ≠ none} :=
      Nat.card_congr ((cells a).subtypeEquiv (fun _ => Iff.rfl))
    exact ⟨⟨q,hmin,norm⟩, by rw [eq]; exact p.property⟩
  have atCell (a : M) (p : A) (x : Cell) :
      (act a p).val.val x = p.val.val (row a x.1, x.2) := rfl
  rw [← card]
  apply free_moves_dvd act
  · obtain ⟨i, hi⟩ := identity
    refine ⟨i, fun p => Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    simp [atCell, hi]
  · intro a b
    obtain ⟨k, hk⟩ := comp a b
    refine ⟨k, fun p => Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    simp only [atCell, ← hk, Equiv.trans_apply]
  · intro a
    obtain ⟨b, hb⟩ := inverse a
    refine ⟨b, fun p => Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    simp [atCell, ← hb]
  · intro p a b h
    obtain ⟨g, hg, _⟩ := p.val.property.2
    have ha := reindex_solution (cells a) (valid a) hg
    have hb := reindex_solution (cells b) (valid b) hg
    have heq : (fun x => p.val.val (cells a x)) = (fun x => p.val.val (cells b x)) :=
      congrArg (fun t : A => t.val.val) h
    rw [heq] at ha
    have hgrid := ((act b p).val.property.1.1).unique ha hb
    apply hinj
    apply Equiv.ext
    intro i
    have hval : g (row a i, 0) = g (row b i, 0) := congrFun hgrid (i,0)
    by_contra hn
    exact hg.1 (row a i, 0) (row b i, 0) (fun h => hn (congrArg Prod.fst h)) (Or.inr (Or.inl rfl)) hval

/-- Each layer of labelled minimal puzzles is a multiple of 9! times 144. -/
lemma labelled_multiple_by_size (P : ℕ → Prop) :
    52254720 ∣ Nat.card {p : Puzzle // IsMinimal p ∧ P (Nat.card {x : Cell // p x ≠ none})} := by
  rw [count_normalized_by_size]
  obtain ⟨k, hk⟩ := row_factor_by_size P
  rw [hk]
  exact ⟨k, by ring⟩

lemma single_digit_placement_bound (k : ℕ) :
    Nat.card {t : Finset Cell // t.card = k ∧
      ∀ x ∈ t, ∀ y ∈ t, SameGroup x y → x = y} ≤
      ∑ m ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).powersetCard k,
        (∏ b : Fin 3, (3 : ℕ).descFactorial ((Finset.univ.filter fun s : Fin 3 => (b,s) ∈ m).card)) *
        (∏ s : Fin 3, (3 : ℕ).descFactorial ((Finset.univ.filter fun b : Fin 3 => (b,s) ∈ m).card)) := by
  classical
  let band (i : Digit) : Fin 3 := ⟨i.val / 3, by omega⟩
  let loc (i : Digit) : Fin 3 := ⟨i.val % 3, by omega⟩
  let join (b i : Fin 3) : Digit := ⟨3*b.val+i.val, by omega⟩
  have split (i : Digit) : join (band i) (loc i) = i := by
    apply Fin.ext
    dsimp [join,band,loc]
    omega
  let box (x : Cell) := (band x.1,band x.2)
  let A := {t : Finset Cell // t.card = k ∧ ∀ x ∈ t, ∀ y ∈ t, SameGroup x y → x = y}
  let M := (Finset.univ : Finset (Fin 3 × Fin 3)).powersetCard k
  let R (m : Finset (Fin 3 × Fin 3)) (b : Fin 3) := {s : Fin 3 // (b,s) ∈ m}
  let C (m : Finset (Fin 3 × Fin 3)) (s : Fin 3) := {b : Fin 3 // (b,s) ∈ m}
  let Data (m : Finset (Fin 3 × Fin 3)) :=
    ((b : Fin 3) → (R m b ↪ Fin 3)) × ((s : Fin 3) → (C m s ↪ Fin 3))
  let Code := Σ m : ↥M, Data m.val
  let encodeMask (t : A) : ↥M := by
    refine ⟨t.val.image box, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩
    rw [Finset.card_image_of_injOn, t.property.1]
    intro x hx y hy hh
    exact t.property.2 x hx y hy (Or.inr (Or.inr ⟨congrArg (fun q => (q.1 : Fin 3).val) hh,
      congrArg (fun q => (q.2 : Fin 3).val) hh⟩))
  have witness (t : A) (v : ↥(encodeMask t).val) :
      ∃ x ∈ t.val, box x = v.val := Finset.mem_image.mp v.property
  let pt (t : A) (v : ↥(encodeMask t).val) := (witness t v).choose
  have mem (t : A) (v : ↥(encodeMask t).val) : pt t v ∈ t.val := (witness t v).choose_spec.1
  have idx (t : A) (v : ↥(encodeMask t).val) : box (pt t v) = v.val := (witness t v).choose_spec.2
  let encode (t : A) : Code := by
    let m := (encodeMask t).val
    let row (b : Fin 3) (v : R m b) : ↥m := ⟨(b,v.val),v.property⟩
    let col (s : Fin 3) (v : C m s) : ↥m := ⟨(v.val,s),v.property⟩
    refine ⟨encodeMask t, (fun b => ⟨fun v => loc (pt t (row b v)).1, ?_⟩),
      fun s => ⟨fun v => loc (pt t (col s v)).2, ?_⟩⟩
    · intro u v h
      have bu : band (pt t (row b u)).1 = b := congrArg Prod.fst (idx t _)
      have bv : band (pt t (row b v)).1 = b := congrArg Prod.fst (idx t _)
      have same := congrArg₂ join (bu.trans bv.symm) h
      simp only [split] at same
      have eq := t.property.2 _ (mem t _) _ (mem t _) (Or.inl same)
      have hh := (idx t (row b u)).symm.trans ((congrArg box eq).trans (idx t (row b v)))
      exact Subtype.ext (congrArg Prod.snd hh)
    · intro u v h
      have bu : band (pt t (col s u)).2 = s := congrArg Prod.snd (idx t _)
      have bv : band (pt t (col s v)).2 = s := congrArg Prod.snd (idx t _)
      have same := congrArg₂ join (bu.trans bv.symm) h
      simp only [split] at same
      have eq := t.property.2 _ (mem t _) _ (mem t _) (Or.inr (Or.inl same))
      have hh := (idx t (col s u)).symm.trans ((congrArg box eq).trans (idx t (col s v)))
      exact Subtype.ext (congrArg Prod.fst hh)
  let read (c : Code) (v : ↥c.1.val) : Cell :=
    (join v.val.1 (c.2.1 v.val.1 ⟨v.val.2,v.property⟩),
     join v.val.2 (c.2.2 v.val.2 ⟨v.val.1,v.property⟩))
  have read_eq (t : A) (v : ↥(encodeMask t).val) : read (encode t) v = pt t v := by
    have rb : band (pt t v).1 = v.val.1 := congrArg Prod.fst (idx t v)
    have cs : band (pt t v).2 = v.val.2 := congrArg Prod.snd (idx t v)
    change (join v.val.1 (loc (pt t v).1), join v.val.2 (loc (pt t v).2)) = pt t v
    rw [← rb, ← cs, split, split]
  let decode (c : Code) := Finset.univ.image (read c)
  have inverse (t : A) : decode (encode t) = t.val := by
    ext x
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
      rw [read_eq]
      exact mem t v
    · intro hx
      let v : ↥(encodeMask t).val := ⟨box x, Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
      have hh := idx t v
      have same := t.property.2 _ (mem t v) x hx (Or.inr (Or.inr
        ⟨congrArg (fun q => (q.1 : Fin 3).val) hh, congrArg (fun q => (q.2 : Fin 3).val) hh⟩))
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,(read_eq t v).trans same⟩
  have inj : Function.Injective encode := fun x y h => Subtype.ext
    ((inverse x).symm.trans ((congrArg decode h).trans (inverse y)))
  calc
    Nat.card A ≤ Nat.card Code := Nat.card_le_card_of_injective encode inj
    _ = _ := by
      rw [show Nat.card Code = _ from Nat.card_sigma]
      let value (m : Finset (Fin 3 × Fin 3)) : ℕ :=
        (∏ b : Fin 3, (3 : ℕ).descFactorial ((Finset.univ.filter fun s : Fin 3 => (b,s) ∈ m).card)) *
        (∏ s : Fin 3, (3 : ℕ).descFactorial ((Finset.univ.filter fun b : Fin 3 => (b,s) ∈ m).card))
      have per (m : ↥M) : Nat.card (Data m.val) = value m.val := by
        simp only [Data,value,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_pi,
          Fintype.card_embedding_eq,Fintype.card_fin,R,C,Fintype.card_subtype]
      simp_rw [per]
      exact Finset.sum_coe_sort M value

/- Erasing a possible cell removes at least sixty minus the number already
blocked of the two-cell placements. Each cell has sixty nonpeer partners. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma doubleton_blocked (Q : Finset (Finset Cell)) (size : Q.card ≤ 2430)
    (pair : ∀ x y : Cell, ¬ SameGroup x y → ({x,y} : Finset Cell) ∈ Q) (B : Finset Cell) :
    (Q.filter (fun t => Disjoint t B)).card + 60 * B.card ≤ 2430 + B.card.choose 2 := by
  let N (x : Cell) := Finset.univ.filter (fun y : Cell => ¬ (x.1 = y.1 ∨ x.2 = y.2 ∨
    (x.1.val / 3 = y.1.val / 3 ∧ x.2.val / 3 = y.2.val / 3)))
  have degree : ∀ x : Cell, (N x).card = 60 := by
    unfold N
    decide
  classical
  let allowed (b : Finset Cell) := Q.filter (fun s => Disjoint s b)
  change (allowed B).card + _ ≤ _
  induction B using Finset.induction_on with
  | empty => simpa [allowed] using size
  | @insert x b xb ih =>
    let U := (N x) \ b
    have cardN : 60 ≤ U.card + b.card := by
      have sub : N x ⊆ U ∪ b := by
        intro y hy
        by_cases hb : y ∈ b
        · exact Finset.mem_union_right _ hb
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy,hb⟩)
      simpa only [degree] using ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
    let double (y : Cell) : Finset Cell := {x,y}
    have inject : Function.Injective double := by
      intro y z h
      by_cases eq : y = x
      · subst y
        have hmem : z ∈ double x := h ▸ (show z ∈ double z by simp [double])
        simpa [double] using (show x = z from (by simpa [double] using hmem : z = x).symm)
      · have hmem : y ∈ double z := h ▸ (show y ∈ double y by simp [double])
        simpa [double,eq] using hmem
    have newSub : allowed (insert x b) ⊆ allowed b := by
      intro s hs
      obtain ⟨hQ,hd⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hQ,hd.mono_right (Finset.subset_insert _ _)⟩
    have lost : U.image double ⊆ allowed b \ allowed (insert x b) := by
      intro s hs
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hyN,hyb⟩ := Finset.mem_sdiff.mp hy
      have hgood : ¬ SameGroup x y := (Finset.mem_filter.mp hyN).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨pair x y hgood, ?_⟩, ?_⟩
      · simp [double,Finset.disjoint_left,xb,hyb]
      · intro hh
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp hh).2
          (show x ∈ double y by simp [double]) (Finset.mem_insert_self _ _)
    have h := Finset.card_le_card lost
    rw [Finset.card_image_of_injective _ inject, Finset.card_sdiff_of_subset newSub] at h
    have le := Finset.card_le_card newSub
    rw [Finset.card_insert_of_notMem xb, Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [show Nat.succ 1 = 2 from rfl]
    omega

lemma disjoint_weight_count {A : Type} [Fintype A] (cells : A → Finset Cell)
    (U : ℕ → ℕ → ℕ) (B : ℕ → ℕ → ℕ) (L nmax : ℕ)
    (coeff : ∀ blocked : Finset Cell, ∀ j ≤ L-blocked.card,
      Nat.card {a : A // (cells a).card = j ∧ Disjoint (cells a) blocked} ≤ U blocked.card j)
    (base : ∀ k ≤ L, 1 ≤ B 0 k)
    (step : ∀ n < nmax, ∀ k ≤ L,
      (∑ j : Fin (k+1), U (L-k) j.val * B n (k-j.val)) ≤ B (n+1) k) :
    Nat.card {f : Fin nmax → A // (∑ i, (cells (f i)).card) ≤ L ∧
      Pairwise (fun i j => Disjoint (cells (f i)) (cells (f j)))} ≤ B nmax L := by
  classical
  let X (blocked : Finset Cell) (n k : ℕ) := {f : Fin n → A //
    (∑ i, (cells (f i)).card) ≤ k ∧ Pairwise (fun i j => Disjoint (cells (f i)) (cells (f j))) ∧
    ∀ i, Disjoint (cells (f i)) blocked}
  have bound : ∀ n ≤ nmax, ∀ blocked k, blocked.card + k = L → Nat.card (X blocked n k) ≤ B n k := by
    intro n
    induction n with
    | zero =>
      intro _ blocked k hk
      have hs : Subsingleton (X blocked 0 k) := ⟨fun a b => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      have hkle : k ≤ L := (Nat.le_add_left k blocked.card).trans_eq hk
      have hcard := Nat.card_le_card_of_injective (fun _ : X blocked 0 k => ()) (fun a b _ => hs.elim a b)
      have hu : Nat.card Unit = 1 := by rw [Nat.card_eq_fintype_card] <;> rfl
      exact (hcard.trans_eq hu).trans (base k hkle)
    | succ n ih =>
      intro hn blocked k hk
      let Choice (j : Fin (k+1)) := {a : A // (cells a).card = j.val ∧ Disjoint (cells a) blocked}
      let Y := Σ j : Fin (k+1), Σ a : Choice j, X (cells a.val ∪ blocked) n (k-j.val)
      let decomp (f : X blocked (n+1) k) : Y := by
        have h := f.property.1
        rw [Fin.sum_univ_succ] at h
        let j : Fin (k+1) := ⟨(cells (f.val 0)).card,by omega⟩
        refine ⟨j,⟨f.val 0,rfl,f.property.2.2 0⟩,fun i => f.val i.succ, ?_, ?_, ?_⟩
        · change (∑ i : Fin n, (cells (f.val i.succ)).card) ≤ k - (cells (f.val 0)).card; omega
        · intro i i' hne
          exact f.property.2.1 (Fin.succ_injective _ |>.ne hne)
        · intro i
          exact Finset.disjoint_union_right.mpr ⟨f.property.2.1 (Fin.succ_ne_zero i),f.property.2.2 _⟩
      let back (y : Y) (i : Fin (n+1)) : A := Fin.cases y.2.1.val (fun j => y.2.2.val j) i
      have recover (f : X blocked (n+1) k) : back (decomp f) = f.val := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      have inj : Function.Injective decomp := fun f g h => Subtype.ext
        ((recover f).symm.trans ((congrArg back h).trans (recover g)))
      have per (j : Fin (k+1)) : Nat.card (Σ a : Choice j, X (cells a.val ∪ blocked) n (k-j.val))
          ≤ U (L-k) j.val * B n (k-j.val) := by
        rw [Nat.card_sigma]
        have ind (a : Choice j) : Nat.card (X (cells a.val ∪ blocked) n (k-j.val)) ≤ B n (k-j.val) := by
          apply ih (by omega)
          rw [Finset.card_union_of_disjoint a.property.2,a.property.1]
          omega
        have le := Finset.sum_le_sum (s := (Finset.univ : Finset (Choice j))) (fun a _ => ind a)
        have cap := coeff blocked j.val (by omega)
        have same : L-k = blocked.card := by omega
        rw [same]
        calc
          _ ≤ _ := le
          _ = Nat.card (Choice j) * B n (k-j.val) := by simp [Nat.card_eq_fintype_card]
          _ ≤ _ := Nat.mul_le_mul_right _ cap
      calc
        Nat.card (X blocked (n+1) k) ≤ Nat.card Y := Nat.card_le_card_of_injective decomp inj
        _ ≤ _ := by
          rw [show Nat.card Y = _ from Nat.card_sigma]
          exact (Finset.sum_le_sum fun j _ => per j).trans (step n (by omega) k (by omega))
  let lift (f : {f : Fin nmax → A // (∑ i, (cells (f i)).card) ≤ L ∧
      Pairwise (fun i j => Disjoint (cells (f i)) (cells (f j)))}) : X ∅ nmax L :=
    ⟨f.val, f.property.1, f.property.2, by simp⟩
  have hlift : Function.Injective lift := by
    intro a b h
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  exact (Nat.card_le_card_of_injective lift hlift).trans
    (bound nmax le_rfl ∅ L (by simp))

/- A certified upper count for all locally consistent boards through
twenty clues. Track occupied cells between digits, taking the full exclusion
for one- and two-clue placements. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma sparse_twenty :
    Nat.card {p : Puzzle // IsMinimal p ∧ Nat.card {x : Cell // p x ≠ none} ≤ 20} ≤
      687955377210373707901580316315459466 := by
  let F (k : ℕ) : ℕ := (#[1, 81, 2430, 34506, 247860, 901044, 1586304, 1259712, 419904, 46656] : Array ℕ)[k]?.getD 0
  let U (t j : ℕ) := if j = 1 then 81-t else if j = 2 then 2430+t.choose 2-60*t else F j
  let B (n k : ℕ) : ℕ := ((#[
    #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    #[1, 63, 1567, 36117, 284022, 1185112, 2771463, 4031223, 4451176, 4497882, 4497933, 4497985, 4498038, 4498092, 4498147, 4498203, 4498260, 4498318, 4498377, 4498437, 4498498],
    #[1, 125, 7039, 268309, 7544895, 149568985, 2252616847, 22505919807, 151604417719, 712256354623, 2399247241389, 5911945199533, 10910241158017, 15687103864929, 18690714263179, 19897127747395, 20191478435283, 20231154592651, 20233834453441, 20234346535377, 20234867621149],
    #[1, 187, 16417, 946561, 40738100, 1360988548, 36073881035, 767528283521, 12989347568140, 174431656445150, 1819228299442193, 14636628967432141, 91385735649133046, 447362777694023912, 1734186926031610957, 5369030076067363637, 13382914119205851128, 27116833486387581778, 45297294591156067577, 63741837993755645837, 77949240474906611362],
    #[1, 249, 29701, 2320857, 135068077, 6211066249, 232642092869, 7227754230813, 187954799601037, 4104754177479317, 75276638574586653, 1154741236525458865, 14747304152441774549, 155913345678119787801, 1360548826640490332833, 9808307817347668843301, 58621960743899871992793, 291816867215657667285229, 1215483846301206424342565, 4254095703097286519129625, 12559380389131433030775397],
    #[1, 311, 46891, 4641181, 341988226, 20007641416, 963504096751, 39043203862411, 1349777847193696, 40144685942224266, 1032006630157186849, 22977099762365945665, 443055176440776518586, 7388510001715191601396, 106311668094370579748815, 1316527984594686435258903, 14001973963061567336988736, 127770526811607043584817486, 1000780403427033010678395249, 6739301401178654812636285045, 39108852083968612170727520350],
    #[1, 373, 67987, 8157517, 729200907, 51863201617, 3050951085363, 152128441111803, 6534347749790851, 244404316621427987, 8017727842238869921, 231753255707682238285, 5918214446540667331229, 133681131089465230454329, 2671223803956353600410675, 47186073857457230600253671, 735990227528946131188852891, 10122746378199589328695044775, 122621311090066732631019787397, 1307164353933900787887121662361, 12260654483620445014747193605369],
    #[1, 435, 92989, 13119849, 1380657440, 115767314020, 8050244533507, 476458308200757, 24427489286005444, 1098244063644757998, 43675787143880887037, 1545765367015622422909, 48890266362028179089122, 1385690555237651844465728, 35251715047717972982690857, 805553293670548896908742529, 16536864194363852052692294612, 304858067950964523309743500498, 5043619876128224856692732682817, 74825899243030297736440910681357, 994753774780143889944506893828678],
    #[1, 497, 121897, 19778161, 2396558105, 231659056753, 18603695033065, 1274898184986041, 75949193152458265, 3985445512951089865, 185995180219180789001, 7774069020961302764353, 292514678728109642650873, 9945083451279777399332305, 306307291645120534202359921, 8561329287408458364487842121, 217373293207170218159508391393, 5016057802367456911872578074297, 105206101036356740710627182678649, 2005138297206984875908013176182481, 34713432635275686868588145502577945],
    #[1, 559, 154711, 28382437, 3893352142, 426499450264, 38866594029079, 3027964770473503, 205562983584938392, 12330127268081353882, 660181859060427357541, 31795522434494839906273, 1385445276923462055842446, 54856565545784961884952252, 1980147600748411975851501019, 65317562469541176264770873523, 1972219074239390585604439700508, 54570413957171305716769100398126, 1384597748075931735644942743237113, 32224521334553697205052790424525797, 687955377210373707901580316315459466]
    ] : Array (Array ℕ))[n]?.getD #[])[k]?.getD 0
  have numeric : ∀ k : Fin 21,
      (∑ m ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).powersetCard k.val,
        (∏ b : Fin 3, (3 : ℕ).descFactorial ((Finset.univ.filter fun s : Fin 3 => (b,s) ∈ m).card)) *
        (∏ s : Fin 3, (3 : ℕ).descFactorial ((Finset.univ.filter fun b : Fin 3 => (b,s) ∈ m).card)))
        = F k.val := by decide +revert
  have initial : ∀ k : Fin 21, 1 ≤ B 0 k.val := by decide +revert
  have recurrence : ∀ n : Fin 9, ∀ k : Fin 21,
      (∑ j : Fin (k.val+1), U (20-k.val) j.val * B n.val (k.val-j.val)) ≤ B (n.val+1) k.val := by
    decide +revert
  classical
  let P := {p : Puzzle // IsMinimal p ∧ Nat.card {x : Cell // p x ≠ none} ≤ 20}
  let A := {t : Finset Cell // ∀ x ∈ t, ∀ y ∈ t, SameGroup x y → x = y}
  let w (a : A) := a.val.card
  have coeff (j : ℕ) (hj : j ≤ 20) : Nat.card {a : A // w a = j} ≤ F j := by
    let unpack (a : {a : A // w a = j}) :
        {t : Finset Cell // t.card = j ∧ ∀ x ∈ t, ∀ y ∈ t, SameGroup x y → x = y} :=
      ⟨a.val.val, a.property, a.val.property⟩
    have hi : Function.Injective unpack := by
      intro a b h
      have hv := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hv)
    exact (Nat.card_le_card_of_injective unpack hi).trans ((single_digit_placement_bound j).trans
      (le_of_eq (numeric ⟨j,by omega⟩)))
  let piece (p : P) (d : Digit) : A := by
    let t := Finset.univ.filter (fun x : Cell => p.val x = some d)
    refine ⟨t, ?_⟩
    intro x hx y hy hs
    obtain ⟨g,hg,_⟩ := p.property.1.1
    by_contra hn
    exact hg.1 x y hn hs ((hg.2 x d (Finset.mem_filter.mp hx).2).trans
      (hg.2 y d (Finset.mem_filter.mp hy).2).symm)
  let encode (p : P) : {f : Fin 9 → A // (∑ i, w (f i)) ≤ 20 ∧ Pairwise (fun i j => Disjoint (f i).val (f j).val)} := by
    let filled := Finset.univ.filter (fun x : Cell => p.val x ≠ none)
    have hcard : filled.card = Nat.card {x : Cell // p.val x ≠ none} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have eq (d : Digit) : filled.filter (fun x => (p.val x).getD 0 = d) = (piece p d).val := by
      ext x
      cases h : p.val x <;> simp [filled,piece,h]
    have split := Finset.card_eq_sum_card_fiberwise (s := filled) (t := (Finset.univ : Finset Digit))
      (f := fun x => (p.val x).getD 0) (fun _ _ => Finset.mem_univ _)
    simp_rw [eq] at split
    refine ⟨piece p, ?_, ?_⟩
    · change (∑ d, (piece p d).val.card) ≤ 20
      rw [← split,hcard]; exact p.property.2
    · intro i j hne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hne (Option.some.inj (((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2))
  have hi : Function.Injective encode := by
    intro p q hh
    apply Subtype.ext
    funext x
    have all (d : Digit) : (piece p d).val = (piece q d).val :=
      congrArg (fun z : {f : Fin 9 → A // (∑ i, w (f i)) ≤ 20 ∧ Pairwise (fun i j => Disjoint (f i).val (f j).val)} => (z.val d).val) hh
    have iff (d : Digit) : p.val x = some d ↔ q.val x = some d := by
      have h := congrArg (fun t : Finset Cell => x ∈ t) (all d)
      simpa [piece] using (Iff.of_eq h)
    cases h : p.val x with
    | some d => exact ((iff d).mp h).symm
    | none =>
      cases hq : q.val x with
      | none => rfl
      | some d => simpa [h] using (iff d).mpr hq
  let Q := ((Finset.univ : Finset Cell).powersetCard 2).filter
    (fun t => ∀ x ∈ t, ∀ y ∈ t, SameGroup x y → x = y)
  have memQ (t : Finset Cell) : t ∈ Q ↔ t.card = 2 ∧ ∀ x ∈ t, ∀ y ∈ t, SameGroup x y → x = y := by
    simp [Q, Finset.mem_powersetCard]
  have Qcap : Q.card ≤ 2430 := by
    let cv (t : ↥Q) : {a : A // w a = 2} := ⟨⟨t.val,((memQ _).mp t.property).2⟩,((memQ _).mp t.property).1⟩
    have le := Nat.card_le_card_of_injective cv (fun _ _ h => Subtype.ext (congrArg (fun z => z.val.val) h))
    exact (by simpa [Nat.card_eq_fintype_card] using le : Q.card ≤ _).trans (coeff 2 (by decide))
  have sym (x y : Cell) (h : SameGroup x y) : SameGroup y x := by
    rcases h with hr | hc | ⟨hb,hs⟩
    · exact Or.inl hr.symm
    · exact Or.inr (Or.inl hc.symm)
    · exact Or.inr (Or.inr ⟨hb.symm,hs.symm⟩)
  have pair (x y : Cell) (hn : ¬ SameGroup x y) : ({x,y} : Finset Cell) ∈ Q := by
    apply (memQ _).mpr
    have ne : x ≠ y := fun h => hn (Or.inl (congrArg Prod.fst h))
    refine ⟨by simp [ne], ?_⟩
    intro a ha b hb hit
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact (hn hit).elim
    · exact (hn (sym _ _ hit)).elim
    · rfl
  have restricted (bl : Finset Cell) (j : ℕ) (hj : j ≤ 20-bl.card) :
      Nat.card {a : A // a.val.card = j ∧ Disjoint a.val bl} ≤ U bl.card j := by
    let T := {a : A // a.val.card = j ∧ Disjoint a.val bl}
    by_cases h1 : j = 1
    · subst j
      let code (t : T) : ↥((blᶜ : Finset Cell).powersetCard 1) :=
        ⟨t.val.val,Finset.mem_powersetCard.mpr ⟨by
          intro x hx; exact Finset.mem_compl.mpr (fun hb => Finset.disjoint_left.mp t.property.2 hx hb),
          t.property.1⟩⟩
      have le := Nat.card_le_card_of_injective code (by
        intro a b h; have hv := congrArg Subtype.val h; exact Subtype.ext (Subtype.ext hv))
      change Nat.card T ≤ 81 - bl.card
      calc
        Nat.card T ≤ ((blᶜ : Finset Cell).powersetCard 1).card := by
          simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using le
        _ = 81 - bl.card := by rw [Finset.card_powersetCard,Nat.choose_one_right,Finset.card_compl] <;> rfl
    by_cases h2 : j = 2
    · subst j
      let v (t : T) : ↥(Q.filter (fun s => Disjoint s bl)) :=
        ⟨t.val.val, Finset.mem_filter.mpr ⟨(memQ _).mpr ⟨t.property.1,t.val.property⟩,t.property.2⟩⟩
      have ile := Nat.card_le_card_of_injective v (by
        intro a b h; have hv := congrArg Subtype.val h; exact Subtype.ext (Subtype.ext hv))
      have le : Nat.card T ≤ (Q.filter (fun s => Disjoint s bl)).card := by
        simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using ile
      have b := doubleton_blocked Q Qcap pair bl
      change Nat.card T ≤ 2430 + bl.card.choose 2 - 60 * bl.card
      omega
    · let v (t : T) : {a : A // w a = j} := ⟨t.val,t.property.1⟩
      have le := Nat.card_le_card_of_injective v (by
        intro a b h; have hv := congrArg Subtype.val h; exact Subtype.ext hv)
      simpa [U,h1,h2] using le.trans (coeff j (by omega))
  have count := disjoint_weight_count (fun a : A => a.val) U B 20 9 restricted
    (fun k hk => initial ⟨k,by omega⟩) (fun n hn k hk => recurrence ⟨n,hn⟩ ⟨k,by omega⟩)
  exact (Nat.card_le_card_of_injective encode hi).trans count

theorem main : H1 → H2 → type_of% @OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal.main := by
  classical
  intro hcentral hrest
  have hsparse := sparse_twenty
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let k (p : Normal) := Nat.card {x : Cell // p.val x ≠ none}
  let central (p : Normal) := k p ∈ Set.Icc 23 30
  let low (p : Normal) := k p ≤ 20
  let rest (p : Normal) := k p ∈ Set.Icc 21 22 ∨ k p ∈ Set.Icc 31 50
  have cap (p : Normal) : k p ≤ 50 := minimal_clues_le_fifty _ p.property.1
  let Tail := {p : Normal // ¬ central p}
  have split := Nat.card_congr (Equiv.sumCompl central)
  have tail := Nat.card_congr (Equiv.sumCompl (fun p : Tail => low p.val))
  rw [Nat.card_sum] at split tail
  have heLow : Nat.card {p : Tail // low p.val} = Nat.card {p : Normal // low p} := by
    apply Nat.card_congr
    apply Equiv.subtypeSubtypeEquivSubtype
    intro x h
    simp only [low, central, Set.mem_Icc] at *
    omega
  have heRest : Nat.card {p : Tail // ¬ low p.val} = Nat.card {p : Normal // rest p} := by
    apply Nat.card_congr
    refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun p => ¬ central p) (fun p => ¬ low p)).trans ?_
    apply Equiv.subtypeEquivRight
    intro p
    have := cap p
    simp only [central, low, rest, Set.mem_Icc]
    omega
  rw [heLow, heRest] at tail
  change 30 * 10 ^ 36 ≤ 362880 * Nat.card {p : Normal // central p} ∧
    362880 * Nat.card {p : Normal // central p} ≤ 3128 * 10 ^ 34 at hcentral
  change 362880 * Nat.card {p : Normal // rest p} ≤ 25 * 10 ^ 33 at hrest
  rw [count_normalized_by_size (fun n => n ≤ 20)] at hsparse
  change 362880 * Nat.card {p : Normal // low p} ≤ 687955377210373707901580316315459466 at hsparse
  rw [count_normalized]
  change 30 * 10 ^ 36 ≤ 362880 * Nat.card Normal ∧ 362880 * Nat.card Normal ≤ 32 * 10 ^ 36
  change Nat.card {p : Normal // central p} + Nat.card Tail = Nat.card Normal at split
  rw [← split, ← tail, Nat.mul_add, Nat.mul_add]
  omega

end OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R1
