import OMAStatements.S_mo_449594

namespace OMA.P_mo_449594

open OMA.S_mo_449594

noncomputable instance worldFintype (n : ℕ) (p : Option ℕ) : Fintype (World n p) := by
  classical
  unfold World
  infer_instance

lemma world_ext {n : ℕ} {p : Option ℕ} {u v : World n p}
    (hl : level u = level v) (hc : col u = col v) : u = v :=
  Subtype.ext (Prod.ext (Fin.ext hl) hc)

lemma reaches_level {n : ℕ} {p full : Option ℕ} {u v : World n p}
    (h : reaches full u v) : level v ≤ level u := by
  rcases h with rfl | h | ⟨h, _⟩ <;> omega

lemma reaches_same {n : ℕ} {p full : Option ℕ} {u v : World n p}
    (h : reaches full u v) (hl : level u = level v) : u = v := by
  rcases h with h | h | ⟨h, _⟩
  · exact h
  · omega
  · omega

lemma reaches_antisymm {n : ℕ} {p full : Option ℕ} {u v : World n p}
    (h : reaches full u v) (h' : reaches full v u) : u = v :=
  reaches_same h (Nat.le_antisymm (reaches_level h') (reaches_level h))

lemma reaches_trans {n : ℕ} {p full : Option ℕ} {u v w : World n p}
    (h : reaches full u v) (h' : reaches full v w) : reaches full u w := by
  rcases h with rfl | h | ⟨h, _⟩
  · exact h'
  · exact Or.inr (Or.inl (by have := reaches_level h'; omega))
  · rcases h' with rfl | h' | ⟨h', _⟩
    · exact Or.inr (Or.inr ⟨h, by assumption⟩)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))

def allF {m : ℕ} : List (Formula m) → Formula m
  | [] => .impl .bot .bot
  | a :: as => .conj a (allF as)

def anyF {m : ℕ} : List (Formula m) → Formula m
  | [] => .bot
  | a :: as => .disj a (anyF as)

lemma forces_allF {W : Type} {m : ℕ} (R : W → W → Prop)
    (V : Fin m → W → Prop) (w : W) (as : List (Formula m)) :
    Forces R V (allF as) w ↔ ∀ a ∈ as, Forces R V a w := by
  induction as with
  | nil => simp [allF, Forces]
  | cons a as ih => simp [allF, Forces, ih, or_imp, forall_and, eq_comm]

lemma forces_anyF {W : Type} {m : ℕ} (R : W → W → Prop)
    (V : Fin m → W → Prop) (w : W) (as : List (Formula m)) :
    Forces R V (anyF as) w ↔ ∃ a ∈ as, Forces R V a w := by
  induction as with
  | nil => simp [anyF, Forces]
  | cons a as ih => simp [anyF, Forces, ih, or_and_right, exists_or]

noncomputable def positive {W : Type} [Fintype W] {m : ℕ}
    (R : W → W → Prop) (L : W → Formula m) (u : W) : Formula m := by
  classical
  exact allF ((Finset.univ.filter fun v => ¬ R u v).toList.map L)

lemma forces_positive {W Z : Type} [Fintype W] {m : ℕ}
    (R : W → W → Prop) (S : Z → Z → Prop) (L : W → Formula m)
    (V : Fin m → Z → Prop) (u : W) (w : Z) :
    Forces S V (positive R L u) w ↔ ∀ v, ¬ R u v → Forces S V (L v) w := by
  classical
  simp [positive, forces_allF, List.mem_map]

noncomputable def separator {W : Type} [Fintype W] {m : ℕ}
    (R : W → W → Prop) (L : W → Formula m) (r : W) : Formula m :=
  .impl (allF ((Finset.univ : Finset W).toList.map fun u =>
    .impl (.impl (positive R L u) (L u)) (L r))) (L r)

lemma forces_separator {W Z : Type} [Fintype W] {m : ℕ}
    (R : W → W → Prop) (S : Z → Z → Prop) (L : W → Formula m)
    (V : Fin m → Z → Prop) (r : W) (w : Z) :
    Forces S V (separator R L r) w ↔
      ∀ v, S w v →
        (∀ u : W, Forces S V (.impl (.impl (positive R L u) (L u)) (L r)) v) →
        Forces S V (L r) v := by
  simp [separator, Forces, forces_allF]

/-- At a point where the separator fails, its antecedent gives one witness per
target world. The positive formulas and the single false formula distinguish
any two witnesses by antisymmetry. -/
lemma separator_valid_of_card_lt {W Z : Type} [Fintype W] [Fintype Z] {m : ℕ}
    (R : W → W → Prop) (S : Z → Z → Prop) (L : W → Formula m) (r : W)
    (hrefl : ∀ v, S v v) (hanti : ∀ u v, R u v → R v u → u = v)
    (hcard : Fintype.card Z < Fintype.card W) : Valid S (separator R L r) := by
  classical
  intro V _ w
  rw [forces_separator]
  intro v _ hw
  by_contra hf
  have hex (u : W) : ∃ z : Z, (∀ y, ¬ R u y → Forces S V (L y) z) ∧
      ¬ Forces S V (L u) z := by
    have hno : ¬ Forces S V (.impl (positive R L u) (L u)) v :=
      fun h => hf (hw u v (hrefl v) h)
    simp only [Forces, not_forall] at hno
    obtain ⟨z, _, hp, hn⟩ := hno
    exact ⟨z, (forces_positive R S L V u z).mp hp, hn⟩
  choose f hpos hneg using hex
  have hinj : Function.Injective f := by
    intro u v e
    apply hanti
    · by_contra hn
      exact hneg v (e ▸ hpos u v hn)
    · by_contra hn
      exact hneg u (e.symm ▸ hpos v u hn)
  exact (not_le_of_gt hcard) (Fintype.card_le_of_injective f hinj)

lemma separator_fails {W : Type} [Fintype W] {m : ℕ}
    (R : W → W → Prop) (L : W → Formula m) (r : W)
    (V : Fin m → W → Prop) (hval : ∀ p u v, R u v → V p u → V p v)
    (hrefl : ∀ u, R u u) (hroot : ∀ u, R r u)
    (honly : ∀ u, R u r → u = r)
    (hL : ∀ u w, Forces R V (L u) w ↔ ¬ R w u) :
    ¬ Valid R (separator R L r) := by
  intro h
  have hr := (forces_separator R R L V r r).mp (h V hval r) r (hrefl r)
  apply (hL r r).mp (hr ?_) (hrefl r)
  intro u w hw hu
  apply (hL r w).mpr
  intro hwr
  have he := honly w hwr
  subst w
  have hp : Forces R V (positive R L u) u :=
    (forces_positive R R L V u u).mpr fun y hy => (hL y u).mpr hy
  exact (hL u u).mp (hu u (hroot u) hp) (hrefl u)

abbrev A (n : ℕ) := World n none

abbrev ar {n : ℕ} (x : ℕ) : A n → A n → Prop := reaches (some x)

def ordinary {n : ℕ} (i : ℕ) (j : Fin 4) (hi : i < n)
    (h0 : i ≠ 0) (ht : i + 1 ≠ n) : A n :=
  ⟨(⟨i, hi⟩, j), by simp [width, h0, ht]⟩

def root (n : ℕ) (hn : 4 ≤ n) : A n :=
  ⟨(⟨n - 1, by omega⟩, 0), by
    change 0 < width n none (n - 1)
    have h0 : n - 1 ≠ 0 := by omega
    have ht : n - 1 + 1 = n := by omega
    simp [width, h0, ht]⟩

lemma root_reaches {n x : ℕ} (hn : 4 ≤ n) (u : A n) : ar x (root n hn) u := by
  have hu : level u < n := u.val.1.isLt
  by_cases ht : level u = n - 1
  · left
    apply world_ext ht.symm
    apply Fin.ext
    have hc : (col u).val < width n none (level u) := u.property
    have h0 : level u ≠ 0 := by omega
    have hs : level u + 1 = n := by omega
    simp [width, h0, hs] at hc
    change 0 = (col u).val
    omega
  · have hroot : level (root n hn) = n - 1 := rfl
    rcases (show level u + 2 ≤ n - 1 ∨ n - 1 = level u + 1 by omega) with h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl (by omega))⟩)

lemma only_root {n x : ℕ} (hn : 4 ≤ n) (u : A n) (h : ar x u (root n hn)) :
    u = root n hn := reaches_antisymm h (root_reaches hn u)

lemma reaches_adj {n x : ℕ} {u v : A n} (h : level u = level v + 1)
    (h0 : level v ≠ 0) (ht : level u + 1 ≠ n) (hx : level u ≠ x) :
    ar x u v ↔ col u ≠ col v := by
  have hne : u ≠ v := by rintro rfl; omega
  have hgap : ¬ level v + 2 ≤ level u := by omega
  have hfull : some x ≠ some (level u) := by simpa using Ne.symm hx
  change reaches (some x) u v ↔ col u ≠ col v
  unfold reaches
  rw [or_iff_right hne, or_iff_right hgap]
  have hn (i : ℕ) : (none : Option ℕ) ≠ some i := by intro e; cases e
  simp only [h0, ht, hn, hfull, false_or]
  exact and_iff_right h

lemma earlier_column {n x : ℕ} {u v : A n} (h : ar x u v) (hc : col u ≠ col v) :
    level v < level u := by
  have hl := reaches_level h
  by_contra hlt
  have he := reaches_same h (by omega)
  exact hc (congrArg col he)

lemma other_column : ∀ j k : Fin 4, ∃ c : Fin 4, c ≠ j ∧ c ≠ k := by decide

def atomId (t : Fin 3) (j : Fin 4) : Fin 12 := ⟨4 * t.val + j.val, by omega⟩

def tag (i : ℕ) : Fin 3 := if i = 0 then 0 else if i = 1 then 1 else 2

def base (x i : ℕ) : Prop := i = 0 ∨ i = 1 ∨ i = x

def valuation {n : ℕ} (x : ℕ) (a : Fin 12) (w : A n) : Prop :=
  ∀ u : A n, base x (level u) → atomId (tag (level u)) (col u) = a → ¬ ar x w u

lemma valuation_mono {n x : ℕ} (a : Fin 12) (u v : A n)
    (h : ar x u v) (ha : valuation x a u) : valuation x a v :=
  fun z hz he hv => ha z hz he (reaches_trans h hv)

lemma valuation_at {n x : ℕ} (hx : 2 ≤ x) {u w : A n} (hu : base x (level u)) :
    valuation x (atomId (tag (level u)) (col u)) w ↔ ¬ ar x w u := by
  constructor
  · intro h
    exact h u hu rfl
  · intro h v hv e
    have he := congrArg Fin.val e
    change 4 * (tag (level v)).val + (col v).val =
      4 * (tag (level u)).val + (col u).val at he
    have hc : col v = col u := Fin.ext (by omega)
    have ht : tag (level v) = tag (level u) := Fin.ext (by omega)
    have hl : level v = level u := by
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;>
        simp [hu, hv, tag, show x ≠ 0 by omega, show x ≠ 1 by omega] at ht ⊢
    exact (world_ext hl hc).symm ▸ h

def columns : List (Fin 4) := List.finRange 4

lemma mem_columns (j : Fin 4) : j ∈ columns := by simp [columns]

/-- Each formula defines the complement of the principal downset of its world.
Use variables at levels zero, one, and the complete layer. At each ordinary
layer, the missing edge determines the formula from the preceding layer. -/
def alpha (n x : ℕ) : ℕ → Fin 4 → Formula 12
  | 0, j => .var (atomId 0 j)
  | i + 1, j =>
    if i = 0 then .var (atomId 1 j)
    else if i + 1 = x then .var (atomId 2 j)
    else if i + 2 = n then anyF (columns.map (alpha n x i))
    else .impl (alpha n x i j)
      (anyF ((columns.filter fun k => k ≠ j).map (alpha n x i)))

lemma forces_any_columns {W : Type} {m : ℕ} (R : W → W → Prop)
    (V : Fin m → W → Prop) (w : W) (g : Fin 4 → Formula m) :
    Forces R V (anyF (columns.map g)) w ↔ ∃ j, Forces R V (g j) w := by
  simp [forces_anyF, columns]

lemma forces_any_other {W : Type} {m : ℕ} (R : W → W → Prop)
    (V : Fin m → W → Prop) (w : W) (g : Fin 4 → Formula m) (j : Fin 4) :
    Forces R V (anyF ((columns.filter fun k => k ≠ j).map g)) w ↔
      ∃ k, k ≠ j ∧ Forces R V (g k) w := by
  simp [forces_anyF, columns]

lemma root_test {n x i : ℕ} (hn : 4 ≤ n) (hi : i + 2 = n)
    (hi0 : i ≠ 0) (w : A n) :
    (∀ j, ar x w (ordinary i j (by omega) hi0 (by omega))) ↔ w = root n hn := by
  constructor
  · intro hall
    obtain ⟨j, hj, _⟩ := other_column (col w) (col w)
    have hlt := earlier_column (hall j) (Ne.symm hj)
    have hw : level w < n := w.val.1.isLt
    change i < level w at hlt
    have hlev : level w = n - 1 := by omega
    exact reaches_same (root_reaches (x := x) hn w) hlev.symm |>.symm
  · rintro rfl j
    exact root_reaches hn _

lemma ordinary_test {n x i : ℕ} {u w : A n} (hi : level u = i + 1)
    (hi0 : i ≠ 0) (ht : i + 2 ≠ n) (hx : i + 1 ≠ x) :
    let layer := fun j => ordinary (n := n) i j
      (by have hul : level u < n := u.val.1.isLt; omega) hi0 (by have hul : level u < n := u.val.1.isLt; omega)
    (¬ ar x w (layer (col u))) ∧ (∀ j, j ≠ col u → ar x w (layer j)) ↔ w = u := by
  let layer := fun j => ordinary (n := n) i j
    (by have hul : level u < n := u.val.1.isLt; omega) hi0 (by have hul : level u < n := u.val.1.isLt; omega)
  change (¬ ar x w (layer (col u))) ∧ (∀ j, j ≠ col u → ar x w (layer j)) ↔ w = u
  constructor
  · rintro ⟨hmiss, hother⟩
    obtain ⟨j, hj, hjw⟩ := other_column (col u) (col w)
    have hlt := earlier_column (hother j hj) (Ne.symm hjw)
    change i < level w at hlt
    have hgap : ¬ i + 2 ≤ level w := fun h => hmiss (Or.inr (Or.inl h))
    have hw : level w = i + 1 := by omega
    have he := reaches_adj (x := x) (u := w) (v := layer (col u))
      hw hi0 (by omega) (by omega)
    exact world_ext (hw.trans hi.symm) (not_ne_iff.mp fun hc => hmiss (he.mpr hc))
  · intro hwu
    subst w
    have he (j : Fin 4) : ar x u (layer j) ↔ col u ≠ j :=
      reaches_adj hi hi0 (by omega) (by omega)
    exact ⟨fun h => (he _).mp h rfl, fun j hj => (he j).mpr (Ne.symm hj)⟩

lemma alpha_correct {n x : ℕ} (hn : 4 ≤ n) (hx : 2 ≤ x) :
    ∀ u w : A n, Forces (ar x) (valuation x) (alpha n x (level u) (col u)) w ↔
      ¬ ar x w u := by
  classical
  suffices aux : ∀ i (u : A n), level u = i → ∀ w : A n,
      Forces (ar x) (valuation x) (alpha n x i (col u)) w ↔ ¬ ar x w u by
    exact fun u => aux (level u) u rfl
  intro i
  induction i with
  | zero =>
    intro u hu w
    have ht : tag (level u) = 0 := by simp [tag, hu]
    simpa [alpha, Forces, ht] using
      (valuation_at (w := w) hx (Or.inl hu))
  | succ i ih =>
    intro u hu w
    by_cases hi0 : i = 0
    · have hu1 : level u = 1 := by omega
      have ht : tag (level u) = 1 := by simp [tag, hu1]
      simpa [alpha, hi0, Forces, ht] using
        (valuation_at (w := w) hx (Or.inr (Or.inl hu1)))
    by_cases hix : i + 1 = x
    · have hux : level u = x := hu.trans hix
      have ht : tag (level u) = 2 := by
        simp [tag, hux, show x ≠ 0 by omega, show x ≠ 1 by omega]
      simpa [alpha, hi0, hix, Forces, ht] using
        (valuation_at (w := w) hx (Or.inr (Or.inr hux)))
    have hul : level u < n := u.val.1.isLt
    let layer := fun j => ordinary (n := n) i j (by omega) hi0 (by omega)
    have hh (j : Fin 4) (v : A n) :
        Forces (ar x) (valuation x) (alpha n x i j) v ↔ ¬ ar x v (layer j) :=
      ih (layer j) rfl v
    by_cases ht : i + 2 = n
    · have hur : u = root n hn := by
        symm
        apply reaches_same (root_reaches (x := x) hn u)
        change n - 1 = level u
        omega
      rw [alpha, if_neg hi0, if_neg hix, if_pos ht, forces_any_columns]
      simp only [hh, hur, ← not_forall]
      rw [root_test hn ht hi0]
      exact not_congr ⟨by rintro rfl; exact Or.inl rfl, only_root hn w⟩
    · rw [alpha, if_neg hi0, if_neg hix, if_neg ht]
      simp only [Forces, forces_any_other, hh]
      constructor
      · intro h hwu
        have htest := (ordinary_test (w := u) hu hi0 ht hix).mpr rfl
        obtain ⟨j, hj, hnreach⟩ := h u hwu htest.1
        exact hnreach (htest.2 j hj)
      · intro h v hwv hmiss
        by_contra hnone
        push Not at hnone
        have he := (ordinary_test (w := v) hu hi0 ht hix).mp ⟨hmiss, hnone⟩
        exact h (he ▸ hwv)

def embed {n s : ℕ} (u : World n (some s)) : A n :=
  ⟨u.val, by
    have hu := u.property
    by_cases h0 : level u = 0
    · simpa [width, h0] using hu
    by_cases ht : level u + 1 = n
    · simpa [width, h0, ht] using hu
    simp [width, h0, ht]⟩

lemma smaller {n s : ℕ} (hs : 1 ≤ s) (hn : s ≤ n - 2) (hn4 : 4 ≤ n) :
    Fintype.card (World n (some s)) < Fintype.card (A n) := by
  classical
  let z := ordinary (n := n) s 1 (by omega) (by omega) (by omega)
  apply Fintype.card_lt_of_injective_of_notMem (b := z) (embed (n := n) (s := s))
  · intro u v h
    exact Subtype.ext (congrArg (fun w : A n => w.val) h)
  · show z ∉ Set.range embed
    rintro ⟨u, hu⟩
    have hl : level u = s := congrArg level hu
    have hc : col u = 1 := congrArg col hu
    have hwidth := u.property
    have h0 : s ≠ 0 := by omega
    have ht : s + 1 ≠ n := by omega
    change (col u).val < width n (some s) (level u) at hwidth
    simp [hc, hl, width, h0, ht] at hwidth

noncomputable def counterexample (n : ℕ) : Formula 12 := by
  classical
  exact allF (((Finset.range n).filter fun x => 2 ≤ x ∧ x ≤ n - 2).attach.toList.map
    fun x => separator (ar (n := n) x.val) (fun u => alpha n x.val (level u) (col u))
      (root n (by have h := (Finset.mem_filter.mp x.property).2; omega)))

lemma component {n : ℕ} {W : Type} (R : W → W → Prop)
    (V : Fin 12 → W → Prop) (w : W) :
    Forces R V (counterexample n) w ↔
      ∀ (x : ℕ) (hx : 2 ≤ x) (hxn : x ≤ n - 2),
        Forces R V (separator (ar (n := n) x) (fun u => alpha n x (level u) (col u))
          (root n (by omega))) w := by
  classical
  simp only [counterexample, forces_allF, List.mem_map, Finset.mem_toList,
    Finset.mem_attach, true_and, forall_exists_index]
  constructor
  · intro h x hx hxn
    have hmem : x ∈ (Finset.range n).filter (fun x => 2 ≤ x ∧ x ≤ n - 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx, hxn⟩
    exact h _ ⟨x, hmem⟩ rfl
  · rintro h _ x rfl
    have hx := (Finset.mem_filter.mp x.property).2
    exact h x.val hx.1 hx.2

end OMA.P_mo_449594

open OMA.S_mo_449594 OMA.P_mo_449594

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449594.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 12
  let n := max N 4
  have hn : 4 ≤ n := le_max_right _ _
  obtain ⟨s, hs, hsn, hfail⟩ :=
    (hN n hn (le_max_left _ _)).2 (counterexample n) (by
      intro x hx hxn hv
      apply separator_fails (ar (n := n) x)
        (fun u => alpha n x (level u) (col u)) (root n hn) (valuation x)
        valuation_mono (fun _ => Or.inl rfl) (root_reaches hn) (only_root hn)
        (alpha_correct hn hx)
      intro V hV w
      exact (component _ V w).mp (hv V hV w) x hx hxn)
  apply hfail
  intro V hV w
  apply (component _ V w).mpr
  intro x _ _
  exact separator_valid_of_card_lt (ar (n := n) x)
    (reaches (n := n) (pinch := some s) none) _ _ (fun _ => Or.inl rfl)
    (fun _ _ => reaches_antisymm) (smaller hs hsn hn) V hV w
