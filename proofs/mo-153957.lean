import OMAStatements.S_mo_153957

open OMA.S_mo_153957

namespace OMA.P_mo_153957

variable {O P : Type} {M : HomFamily O} {N : HomFamily P} {f : O → P}

private lemma sumMap_zero {S T : Type*} [AddMonoid T] (xs : List S) (F : S → T)
    (h : ∀ x ∈ xs, F x = 0) : (xs.map F).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), zero_add]

private lemma insertTerms_zero {X Y : O} (w : Word M X Y) :
    ∀ v ∈ w.insertTerms (fun _ => 0), v.hasZero := by
  induction w with
  | nil => simp [Word.insertTerms]
  | cons x xs ih =>
    intro v hv
    simp only [Word.insertTerms, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨⟨Z, p, q⟩, _, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (ih t ht)

private lemma insert_zero (G : Taylor M N f) (hG : G.linear) {X Y : O}
    (w : Word M X Y) : Taylor.insert G (fun _ => 0) w = 0 :=
  sumMap_zero _ _ (fun v hv => hG.1 v (insertTerms_zero w v hv))

private def one {f : O → P} (m : ∀ {X Y}, M X Y → N (f X) (f Y)) :
    Taylor M N f
  | _, _, .nil _ => 0
  | _, _, .cons x (.nil _) => m x
  | _, _, .cons _ (.cons _ _) => 0

private lemma splits_head {X Y : O} (w : Word M X Y) :
    ∃ rest : List (Σ Z, Word M X Z × Word M Z Y),
      w.splits = ⟨X, .nil X, w⟩ :: rest ∧
        ∀ s ∈ rest, s.2.1.length ≠ 0 := by
  cases w with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs =>
    refine ⟨_, rfl, ?_⟩
    intro s hs
    obtain ⟨⟨_, p, q⟩, _, rfl⟩ := List.mem_map.mp hs
    simp [Word.length]

private lemma expand_one {X Y : O} {T : Type} [AddMonoid T]
    (m : ∀ {X Y}, M X Y → N (f X) (f Y)) (w : Word M X Y) (n : ℕ)
    (G : Word N (f X) (f Y) → T) (hG : ∀ v, v.hasZero → G v = 0) :
    ((w.expand (f := f) (one (f := f) (@m)) n).map G).sum =
      if w.length ≤ n then G (Word.map (f := f) (@m) w) else 0 := by
  induction w generalizing n with
  | nil =>
    simp [Word.expand, Word.length, Word.map]
  | cons x xs ih =>
    cases n with
    | zero => simp [Word.expand, Word.length]
    | succ n =>
      obtain ⟨rest, hsplit, hrest⟩ := splits_head xs
      simp only [Word.expand, hsplit, List.flatMap_cons, List.map_append, List.sum_append]
      rw [List.map_map]
      have skip :
          ((rest.flatMap (fun ⟨_, p, q⟩ =>
            (q.expand (f := f) (one (f := f) (@m)) n).map
              fun tail => Word.cons (one (f := f) (@m) (.cons x p)) tail)).map G).sum = 0 := by
        apply sumMap_zero
        intro v hv
        simp only [List.mem_flatMap, List.mem_map] at hv
        obtain ⟨⟨_, p, q⟩, hp, tail, _, rfl⟩ := hv
        have hn := hrest ⟨_, p, q⟩ hp
        cases p with
        | nil => exact (hn rfl).elim
        | cons => exact hG _ (Or.inl rfl)
      rw [skip, add_zero]
      have hTail : ∀ v, v.hasZero → G (.cons (m x) v) = 0 :=
        fun v hv => hG _ (Or.inr hv)
      simp only [one, Function.comp_def]
      rw [ih n (fun v => G (.cons (m x) v)) hTail]
      simp [Word.length, Word.map]

private lemma convolve_one (G : Taylor N N id) (hG : G.linear)
    (m : ∀ {X Y}, M X Y → N (f X) (f Y)) {X Y : O} (w : Word M X Y) :
    Taylor.convolve (g := id) (f := f) (@G) (one (f := f) (@m)) w = G (Word.map (f := f) (@m) w) := by
  unfold Taylor.convolve
  rw [expand_one (f := f) (@m) w w.length _ (fun v hv => hG.1 v hv), if_pos le_rfl]

private lemma topGrade_internal (V : ModuleCat K) (d : ℤ) :
    DirectSum.IsInternal (fun j : ℤ => if j = d then ⊤ else (⊥ : Submodule K V)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · intro j
    by_cases h : j = d
    · subst j
      simp only [if_true, top_disjoint]
      apply le_antisymm _ bot_le
      exact iSup_le fun k => iSup_le fun hk => by simp [hk]
    · simp [h]
  · apply top_unique
    simpa only [if_true] using
      (le_iSup (fun j : ℤ => if j = d then ⊤ else (⊥ : Submodule K V)) d)

private abbrev zeroCat (V : ModuleCat K) (d : ℤ) : AInfCat where
  Obj := PUnit
  hom _ _ := V
  grade _ _ j := if j = d then ⊤ else ⊥
  internal _ _ := topGrade_internal V d
  m _ := 0
  linear := ⟨fun _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  uncurved _ := rfl
  degree _ _ _ := Submodule.zero_mem _
  stasheff w := sumMap_zero (w.insertTerms (fun _ => 0)) _ (by simp)

private lemma one_linear (m : ∀ {X Y}, M X Y →ₗ[K] N (f X) (f Y)) :
    Taylor.linear (f := f) (one (f := f) (fun {X Y} => @(m (X := X) (Y := Y)) )) := by
  constructor
  · intro X Y w hw
    cases w with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil =>
        have hx : x = 0 := by simpa [Word.hasZero] using hw
        simp [one, hx]
      | cons => rfl
  · intro A X Y B p q x y c
    cases p with
    | nil => cases q <;> simp [Word.append, one]
    | cons z p => cases p <;> simp [Word.append, one]

private lemma one_zero {X Y : O} (w : Word M X Y) :
    one (N := N) (f := f) (fun {_ _} _ => 0) w = 0 := by
  cases w with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

private lemma data_eq {D E : AInfCat} (obj : D.Obj → E.Obj)
    (m n : Taylor D.hom E.hom obj) (h : ∀ {X Y} (w : Word D.hom X Y), m w = n w) :
    TaylorData.mk obj (@m) = TaylorData.mk obj (@n) := by
  have e : @m = @n := by
    funext X Y w
    exact h w
  cases e
  rfl

private def zeroFun (A B : AInfCat) (obj : A.Obj → B.Obj) : AInfFunctor A B where
  obj := obj
  map := one (N := B.hom) (f := obj) (fun {_ _} _ => 0)
  linear := one_linear (f := obj) (fun {_ _} => 0)
  uncurved _ := rfl
  degree w _ _ := by cases w with
    | nil => exact Submodule.zero_mem _
    | cons x xs => cases xs <;> exact Submodule.zero_mem _
  commutes w := by
    rw [convolve_one (f := obj) B.m B.linear (fun {_ _} _ => 0)]
    rw [show Taylor.insert (f := obj) (one (f := obj) (fun {_ _} _ => 0)) A.m w = 0 from
      sumMap_zero _ _ (fun v _ => one_zero v)]
    cases w with
    | nil => exact B.uncurved _
    | cons x xs => exact B.linear.1 _ (Or.inl rfl)

private def zeroArrow (A B : AInfCat) (obj : A.Obj → B.Obj) : TaylorData A B :=
  ⟨obj, fun _ => 0⟩

private lemma zeroFun_data (A B : AInfCat) (obj : A.Obj → B.Obj) :
    (zeroFun A B obj).toTaylorData = zeroArrow A B obj := by
  apply data_eq obj
  intro X Y w
  exact one_zero w

private lemma comp_zeroFun {A B C : AInfCat} (G : AInfFunctor B C)
    (f : A.Obj → B.Obj) :
    G.toTaylorData.comp (zeroFun A B f).toTaylorData = zeroArrow A C (G.obj ∘ f) := by
  change TaylorData.mk (G.obj ∘ f) _ = TaylorData.mk (G.obj ∘ f) _
  apply data_eq (G.obj ∘ f)
  intro X Y w
  change ((w.expand (f := f) (one (f := f) (fun {_ _} _ => 0)) w.length).map
    (fun v => G.map v)).sum = 0
  rw [expand_one (f := f) _ _ _ _ (fun v hv => G.linear.1 v hv), if_pos le_rfl]
  cases w with
  | nil => exact G.uncurved _
  | cons _ _ => exact G.linear.1 _ (Or.inl rfl)

private lemma zeroFun_comp {A B C : AInfCat} (g : B.Obj → C.Obj)
    (F : AInfFunctor A B) :
    (zeroFun B C g).toTaylorData.comp F.toTaylorData = zeroArrow A C (g ∘ F.obj) := by
  change TaylorData.mk (g ∘ F.obj) _ = TaylorData.mk (g ∘ F.obj) _
  apply data_eq (g ∘ F.obj)
  intro X Y w
  exact sumMap_zero _ _ (fun v _ => one_zero v)

private abbrev A : AInfCat := zeroCat (.of K (K × K)) 0
private abbrev B : AInfCat := zeroCat (.of K K) (-1)
private abbrev T : AInfCat := zeroCat (.of K K) 0

private def two : Taylor A.hom B.hom (fun _ => PUnit.unit)
  | _, _, .cons x (.cons y (.nil _)) => x.1 * y.2
  | _, _, _ => 0

private lemma two_linear : two.linear := by
  constructor
  · intro X Y w hw
    cases w with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        cases ys with
        | nil =>
          rcases hw with hx | hy | hn
          · simp [two, hx]
          · simp [two, hy]
          · exact hn.elim
        | cons => rfl
  · intro U X Y V p q x y c
    cases p with
    | nil =>
      cases q with
      | nil => simp [Word.append, two]
      | cons z q =>
        cases q <;> simp [Word.append, two, Prod.fst_add, add_mul, mul_assoc, smul_eq_mul]
    | cons z p =>
      cases p with
      | nil =>
        cases q <;> simp [Word.append, two, Prod.snd_add, mul_add, smul_eq_mul, mul_left_comm]
      | cons z' p => cases p <;> simp [Word.append, two]

private lemma two_degree : two.degree A.grade B.grade 1 := by
  intro X Y w d hw
  cases w with
  | nil => exact Submodule.zero_mem _
  | cons x xs =>
    cases xs with
    | nil => exact Submodule.zero_mem _
    | cons y ys =>
      cases ys with
      | cons => exact Submodule.zero_mem _
      | nil =>
        cases hw with
        | cons hx ht =>
          cases ht with
          | cons hy hn =>
            cases hn
            rename_i a b
            by_cases ha : a = 0
            · by_cases hb : b = 0
              · subst a b
                simp [A, B, zeroCat, Word.length, two]
              · have hy0 : y = 0 := by simpa [A, zeroCat, hb] using hy
                simp [two, hy0]
            · have hx0 : x = 0 := by simpa [A, zeroCat, ha] using hx
              simp [two, hx0]

private def second : AInfFunctor A B where
  obj _ := PUnit.unit
  map := two
  linear := two_linear
  uncurved _ := rfl
  degree := two_degree
  commutes w := by
    change ((w.expand two w.length).map (fun _ => (0 : K))).sum =
      Taylor.insert two (fun _ => 0) w
    rw [insert_zero two two_linear, sumMap_zero _ _ (by simp)]

private abbrev first : AInfFunctor A B := zeroFun A B (fun _ => PUnit.unit)

private def injection (right : Bool) : K →ₗ[K] K × K :=
  if right then (0 : K →ₗ[K] K).prod (LinearMap.id) else
    (LinearMap.id : K →ₗ[K] K).prod 0

private abbrev lineMap (right : Bool) : Taylor T.hom A.hom (fun _ => PUnit.unit) :=
  one (f := fun _ => PUnit.unit) (fun {_ _} => injection right)

private lemma lineMap_linear (right : Bool) :
    Taylor.linear (M := T.hom) (N := A.hom) (f := fun _ => PUnit.unit) (lineMap right) :=
  one_linear (M := T.hom) (N := A.hom) (f := fun _ => PUnit.unit)
    (fun {_ _} => injection right)

private def includeLine (right : Bool) : AInfFunctor T A where
  obj _ := PUnit.unit
  map := lineMap right
  linear := lineMap_linear right
  uncurved _ := rfl
  degree w d hw := by
    cases w with
    | nil => exact Submodule.zero_mem _
    | cons x xs =>
      cases xs with
      | cons => exact Submodule.zero_mem _
      | nil =>
        cases hw with
        | cons hx ht =>
          cases ht
          rename_i a
          by_cases ha : a = 0
          · subst a
            simp [A, zeroCat, Word.length, lineMap, one]
          · have hx0 : x = 0 := by simpa [T, zeroCat, ha] using hx
            simp [lineMap, one, hx0]
  commutes w := by
    change ((w.expand (lineMap right) w.length).map (fun _ => (0 : K × K))).sum =
      Taylor.insert (lineMap right) (fun _ => 0) w
    rw [insert_zero (lineMap right) (lineMap_linear right),
      sumMap_zero _ _ (by simp)]

private lemma killedLine (right : Bool) :
    aInfData.SameComp first (includeLine right) second (includeLine right) := by
  change first.toTaylorData.comp (includeLine right).toTaylorData =
    second.toTaylorData.comp (includeLine right).toTaylorData
  rw [zeroFun_comp]
  change TaylorData.mk (A := T) (B := B) (fun _ => PUnit.unit) (fun _ => 0) =
    TaylorData.mk (A := T) (B := B) (fun _ => PUnit.unit)
      (Taylor.convolve two (lineMap right))
  apply data_eq (D := T) (E := B) (fun _ => PUnit.unit)
  intro X Y w
  change 0 = ((w.expand (lineMap right) w.length).map (fun v => two v)).sum
  unfold lineMap
  rw [expand_one (f := fun _ : T.Obj => PUnit.unit) _ _ _ _ (fun v hv => two_linear.1 v hv),
    if_pos le_rfl]
  cases w with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | cons => rfl
      | nil => cases right <;> simp [Word.map, second, two, injection]

private lemma unary_comp {D E C : AInfCat} (G : AInfFunctor E C) (F : AInfFunctor D E)
    {X Y : D.Obj} (x : D.hom X Y) :
    (G.toTaylorData.comp F.toTaylorData).map (.cons x (.nil Y)) =
      G.map (.cons (F.map (.cons x (.nil Y))) (.nil (F.obj Y))) := by
  simp [TaylorData.comp, Taylor.convolve, Word.expand, Word.splits, Word.length]

private lemma second_binary {D : AInfCat} (F : AInfFunctor D A)
    {X Y Z : D.Obj} (x : D.hom X Y) (y : D.hom Y Z) :
    (second.toTaylorData.comp F.toTaylorData).map (.cons x (.cons y (.nil Z))) =
      (F.map (.cons x (.nil Y))).1 * (F.map (.cons y (.nil Z))).2 := by
  simp [TaylorData.comp, Taylor.convolve, Word.expand, Word.splits, Word.length, second, two]

private def castLoop {E : AInfCat} {U V : E.Obj} (h : U = V) (y : E.hom V V) : E.hom U U :=
  h.symm ▸ y

private lemma transported {E : AInfCat} (i : AInfFunctor E A) {U V : E.Obj}
    (h : U = V) (y : E.hom V V) :
    i.map (.cons (castLoop h y) (.nil U)) = i.map (.cons y (.nil V)) := by
  subst V
  rfl

private lemma no_equalizer : ¬ HasEqualizer aInfData first second := by
  unfold HasEqualizer
  dsimp only [aInfData]
  rintro ⟨E, i, hi, hE⟩
  -- Each coordinate line equalizes the functors and must lift through the equalizer.
  obtain ⟨j₀, hj₀, _⟩ := hE T (includeLine false) (killedLine false)
  obtain ⟨j₁, hj₁, _⟩ := hE T (includeLine true) (killedLine true)
  let z := zeroFun T A (fun _ => PUnit.unit)
  have hz : aInfData.SameComp first z second z := by
    change first.toTaylorData.comp z.toTaylorData = second.toTaylorData.comp z.toTaylorData
    simp only [z, comp_zeroFun]
    rfl
  obtain ⟨k, _, hk⟩ := hE T z hz
  -- The two zero lifts show that the lifted generators lie at the same object.
  let z₀ := zeroFun T E (fun _ => j₀.obj PUnit.unit)
  let z₁ := zeroFun T E (fun _ => j₁.obj PUnit.unit)
  have factor (j : AInfFunctor T E) :
      aInfData.Comp i (zeroFun T E (fun _ => j.obj PUnit.unit)) z := by
    change i.toTaylorData.comp (zeroFun T E _).toTaylorData = z.toTaylorData
    rw [comp_zeroFun, zeroFun_data]
  have hz01 : z₀ = z₁ := (hk z₀ (factor j₀)).trans (hk z₁ (factor j₁)).symm
  have hObj : j₀.obj PUnit.unit = j₁.obj PUnit.unit := by
    have e := congrArg (fun F : AInfFunctor T E => F.obj PUnit.unit) hz01
    exact e
  let w : Word T.hom PUnit.unit PUnit.unit := .cons (1 : K) (.nil PUnit.unit)
  let x := j₀.map w
  let y := j₁.map w
  have hx : i.map (.cons x (.nil (j₀.obj PUnit.unit))) = (1, 0) := by
    change i.toTaylorData.comp j₀.toTaylorData = (includeLine false).toTaylorData at hj₀
    have e := congrArg (fun F : TaylorData T A => F.map w) hj₀
    change (i.toTaylorData.comp j₀.toTaylorData).map (.cons (1 : K) (.nil PUnit.unit)) = _ at e
    rw [unary_comp] at e
    simpa [x, y, w, includeLine, lineMap, one, injection] using e
  have hy : i.map (.cons y (.nil (j₁.obj PUnit.unit))) = (0, 1) := by
    change i.toTaylorData.comp j₁.toTaylorData = (includeLine true).toTaylorData at hj₁
    have e := congrArg (fun F : TaylorData T A => F.map w) hj₁
    change (i.toTaylorData.comp j₁.toTaylorData).map (.cons (1 : K) (.nil PUnit.unit)) = _ at e
    rw [unary_comp] at e
    simpa [x, y, w, includeLine, lineMap, one, injection] using e
  let y' : E.hom (j₀.obj PUnit.unit) (j₀.obj PUnit.unit) := castLoop hObj y
  have hy' : i.map (.cons y' (.nil (j₀.obj PUnit.unit))) = (0, 1) := by
    exact (transported i hObj y).trans hy
  -- The binary component detects the ordered pair of lifted generators.
  change first.toTaylorData.comp i.toTaylorData = second.toTaylorData.comp i.toTaylorData at hi
  have e := congrArg
    (fun F : TaylorData E B => F.map (.cons x (.cons y' (.nil (j₀.obj PUnit.unit))))) hi
  dsimp only [first] at e
  rw [zeroFun_comp, second_binary, hx, hy'] at e
  simp [zeroArrow] at e

end OMA.P_mo_153957

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153957.main) := by
  intro h
  exact OMA.P_mo_153957.no_equalizer (h.2.2.1.2 _ _)
