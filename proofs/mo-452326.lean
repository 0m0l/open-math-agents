import OMAStatements.S_mo_452326

open FirstOrder OMA.S_mo_452326

namespace OMA.Mo452326

-- Every standard expansion satisfies each induction instance.
theorem realizeAdd {n : ℕ} (A : Set (Fin n → ℕ)) {α : Type}
    (v : α → ℕ) (s t : (expansionLanguage n).Term α) :
    letI := natExpansion A
    (addTerm s t).realize v = s.realize v + t.realize v := by
  rfl

theorem realizeZero {n : ℕ} (A : Set (Fin n → ℕ)) {α : Type}
    (v : α → ℕ) (t : (expansionLanguage n).Term α) :
    letI := natExpansion A
    (isZero t).Realize v ↔ t.realize v = 0 := by
  letI := natExpansion A
  simp only [isZero, Language.Formula.realize_iAlls, Language.Formula.realize_equal,
    realizeAdd A, Language.Term.realize_relabel, Language.Term.realize_var]
  change (∀ i : Unit → ℕ, t.realize v + i () = i ()) ↔ t.realize v = 0
  exact ⟨fun h => by simpa using h (fun _ => 0), fun h i => by simp [h]⟩

theorem realizeOne {n : ℕ} (A : Set (Fin n → ℕ)) {α : Type}
    (v : α → ℕ) (t : (expansionLanguage n).Term α) :
    letI := natExpansion A
    (isOne t).Realize v ↔ t.realize v = 1 := by
  letI := natExpansion A
  simp only [isOne, Language.Formula.realize_iAlls, Language.Formula.realize_equal,
    Language.Formula.realize_imp, Language.Formula.realize_inf, Language.Formula.realize_sup,
    Language.Formula.realize_not, realizeZero A, realizeAdd A,
    Language.Term.realize_relabel, Language.Term.realize_var]
  change (t.realize v ≠ 0 ∧
    ∀ i : Fin 2 → ℕ, i 0 + i 1 = t.realize v → i 0 = 0 ∨ i 1 = 0) ↔ t.realize v = 1
  constructor
  · rintro ⟨hn, h⟩
    have hh := h ![1, t.realize v - 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hh
    have hd : 1 + (t.realize v - 1) = t.realize v := by omega
    rcases hh hd with he | he <;> omega
  · intro h
    constructor
    · omega
    · intro i hi
      omega

theorem realizeInstantiation {n k : ℕ} (A : Set (Fin n → ℕ)) {α : Type}
    (φ : (expansionLanguage n).Formula (Fin k ⊕ Unit))
    (tf : (Fin k ⊕ Unit) → (expansionLanguage n).Term α) (v : α → ℕ)
    (w : (Fin k ⊕ Unit) → ℕ) :
    letI := natExpansion A
    (∀ a, (tf a).realize v = w a) →
    (Language.Formula.Realize (φ.subst tf) v ↔ Language.Formula.Realize φ w) := by
  letI := natExpansion A
  intro h
  simp only [Language.Formula.Realize, Language.BoundedFormula.realize_subst, funext h]

theorem inductionStandard {n : ℕ} (A : Set (Fin n → ℕ)) :
    letI := natExpansion A
    ℕ ⊨ inductionTheory n := by
  letI := natExpansion A
  rw [Language.Theory.model_iff]
  rintro φ ⟨k, ψ, rfl⟩
  change Language.Sentence.Realize ℕ (inductionAxiom ψ)
  unfold Language.Sentence.Realize
  simp only [inductionAxiom, Language.Formula.realize_iAlls, Language.Formula.realize_imp,
    Language.Formula.realize_inf, realizeZero A, realizeOne A, Language.Term.realize_var]
  rintro p z ⟨hz, ho⟩ ⟨hbase, hstep⟩ x
  let P (a : ℕ) := Language.Formula.Realize ψ (Sum.elim p fun _ => a)
  change z 0 = 0 at hz
  change z 1 = 1 at ho
  have hb : P (z 0) := by
    refine (realizeInstantiation A ψ _ _ _ ?_).mp hbase
    rintro (i | i) <;> rfl
  have hs (a : ℕ) (ha : P a) : P (a + z 1) := by
    have hh := hstep (fun _ => a)
    refine (realizeInstantiation A ψ _ _ _ ?_).mp (hh ?_)
    · rintro (i | i) <;> rfl
    · refine (realizeInstantiation A ψ _ _ _ ?_).mpr ha
      rintro (i | i) <;> rfl
  refine (realizeInstantiation A ψ _ _ (Sum.elim p fun _ => x ()) ?_).mpr ?_
  · rintro (i | i) <;> cases i <;> rfl
  · rw [hz] at hb
    simp only [ho] at hs
    exact Nat.rec hb hs (x ())

end OMA.Mo452326

namespace OMA.Mo452326

abbrev Letter (k : ℕ) := Bool × (Fin k → Bool)
abbrev Word (k : ℕ) := List (Letter k)
abbrev State := Fin 3

def forget {k : ℕ} (w : Word (k + 1)) : Word k :=
  w.map fun a => (a.1, fun i => a.2 i.castSucc)

def addZero {k : ℕ} (w : Word k) : Word (k + 1) :=
  w.map fun a => (a.1, Fin.snoc a.2 false)

theorem forget_addZero {k : ℕ} (w : Word k) : forget (addZero w) = w := by
  simp [forget, addZero, List.map_map, Function.comp_def, Fin.snoc_castSucc]

def BlockProfile (k : ℕ) : ℕ → Type
  | 0 => (Letter k → State → State) → State → State
  | r + 1 => BlockProfile k r × BlockProfile (k + 1) r × Set (BlockProfile (k + 1) r)

noncomputable instance profileFintype (k r : ℕ) : Fintype (BlockProfile k r) := by
  induction r generalizing k with
  | zero =>
    unfold BlockProfile
    infer_instance
  | succ r ih =>
    letI := ih k
    letI := ih (k + 1)
    classical
    unfold BlockProfile
    infer_instance

def automaton {k : ℕ} (δ : Letter k → State → State) (w : Word k) (s : State) : State :=
  w.foldl (fun t a => δ a t) s

def profile : (k r : ℕ) → Word k → BlockProfile k r
  | _, 0, w => fun δ s => automaton δ w s
  | k, r + 1, w =>
    (profile k r w, profile (k + 1) r (addZero w),
      {p | ∃ v, forget v = w ∧ profile (k + 1) r v = p})

-- Finite profiles record transition maps and the possibilities for adding variable tracks.
def BlockEq {k : ℕ} (r : ℕ) (u v : Word k) : Prop := profile k r u = profile k r v

theorem blockEq_lower {k r : ℕ} {u v : Word k} (h : BlockEq (r + 1) u v) :
    BlockEq r u v :=
  congrArg Prod.fst h

theorem blockEq_zero {k r : ℕ} {u v : Word k} (h : BlockEq (r + 1) u v) :
    BlockEq r (addZero u) (addZero v) :=
  congrArg (Prod.fst ∘ Prod.snd) h

theorem blockEq_extend {k r : ℕ} {u v : Word k} (h : BlockEq (r + 1) u v)
    {u' : Word (k + 1)} (hu : forget u' = u) :
    ∃ v', forget v' = v ∧ BlockEq r u' v' := by
  have he := congrArg (Prod.snd ∘ Prod.snd) h
  have hm : profile (k + 1) r u' ∈
      {p | ∃ w, forget w = u ∧ profile (k + 1) r w = p} := ⟨u', hu, rfl⟩
  change {p | ∃ w, forget w = u ∧ profile (k + 1) r w = p} =
    {p | ∃ w, forget w = v ∧ profile (k + 1) r w = p} at he
  rw [he] at hm
  obtain ⟨v', hv, hp⟩ := hm
  exact ⟨v', hv, hp.symm⟩

theorem blockEq_append {k r : ℕ} {u v w x : Word k}
    (hu : BlockEq r u v) (hw : BlockEq r w x) :
    BlockEq r (u ++ w) (v ++ x) := by
  induction r generalizing k with
  | zero =>
    funext δ s
    simp only [profile, automaton, List.foldl_append]
    change profile k 0 w δ (profile k 0 u δ s) =
      profile k 0 x δ (profile k 0 v δ s)
    rw [show profile k 0 u = profile k 0 v from hu,
      show profile k 0 w = profile k 0 x from hw]
  | succ r ih =>
    change (_, _, _) = (_, _, _)
    apply Prod.ext
    · exact ih (blockEq_lower hu) (blockEq_lower hw)
    apply Prod.ext
    · simpa only [BlockEq, addZero, List.map_append] using ih (blockEq_zero hu) (blockEq_zero hw)
    ext p
    have split : ∀ {a b c d : Word k}, BlockEq (r + 1) a b → BlockEq (r + 1) c d →
        (∃ z, forget z = a ++ c ∧ profile (k + 1) r z = p) →
        ∃ z, forget z = b ++ d ∧ profile (k + 1) r z = p := by
      intro a b c d hab hcd
      rintro ⟨z, hz, hp⟩
      have htake : forget (z.take a.length) = a := by
        simpa [forget, ← List.map_take, hz, List.take_append] using
          congrArg (List.take a.length) hz
      have hdrop : forget (z.drop a.length) = c := by
        simpa [forget, ← List.map_drop, hz, List.drop_append] using
          congrArg (List.drop a.length) hz
      obtain ⟨b', hb', hp₁⟩ := blockEq_extend hab htake
      obtain ⟨d', hd', hp₂⟩ := blockEq_extend hcd hdrop
      refine ⟨b' ++ d', ?_, ?_⟩
      · rw [show forget (b' ++ d') = forget b' ++ forget d' by simp [forget], hb', hd']
      · have he := ih hp₁ hp₂
        change profile (k + 1) r (z.take a.length ++ z.drop a.length) = _ at he
        rw [List.take_append_drop, hp] at he
        exact he.symm
    exact ⟨split hu hw, split hu.symm hw.symm⟩

end OMA.Mo452326

namespace OMA.Mo452326

def numeralTerm {α : Type} (z o : (expansionLanguage 1).Term α) :
    ℕ → (expansionLanguage 1).Term α
  | 0 => z
  | m + 1 => addTerm (numeralTerm z o m) o

theorem realizeNumeral (A : Set (Fin 1 → ℕ)) {α : Type} (v : α → ℕ)
    (z o : (expansionLanguage 1).Term α) (m : ℕ) :
    letI := natExpansion A
    (numeralTerm z o m).realize v = z.realize v + m * o.realize v := by
  letI := natExpansion A
  induction m with
  | zero => simp [numeralTerm]
  | succ m ih => rw [numeralTerm, realizeAdd A, ih, Nat.succ_mul, Nat.add_assoc]

noncomputable def testSentence (m : ℕ) : (expansionLanguage 1).Sentence :=
  Language.Formula.iExs (Fin 2) <|
    let z := Language.Term.var (L := expansionLanguage 1) (Sum.inr 0)
    let o := Language.Term.var (L := expansionLanguage 1) (Sum.inr 1)
    let R : (expansionLanguage 1).Relations 1 := ⟨(), rfl⟩
    (isZero z ⊓ isOne o) ⊓ R.formula (fun _ => numeralTerm z o m)

theorem realizeUnaryRelation (A : Set (Fin 1 → ℕ)) {α : Type} (v : α → ℕ)
    (t : (expansionLanguage 1).Term α) :
    letI := natExpansion A
    (Language.Relations.formula (L := expansionLanguage 1) (n := 1) ⟨(), rfl⟩
      (fun _ => t)).Realize v ↔ (fun _ => t.realize v) ∈ A := by
  letI := natExpansion A
  simp only [Language.Formula.Realize, Language.Relations.formula, Language.Relations.boundedFormula,
    Language.BoundedFormula.Realize, Language.Term.realize_relabel]
  rfl

theorem testSentence_mem (A : Set (Fin 1 → ℕ)) (m : ℕ) :
    testSentence m ∈ expansionTheory A ↔ (fun _ => m) ∈ A := by
  letI := natExpansion A
  change testSentence m ∈ (expansionLanguage 1).completeTheory ℕ ↔ _
  rw [Language.mem_completeTheory]
  change Language.Sentence.Realize ℕ (testSentence m) ↔ _
  unfold Language.Sentence.Realize
  simp only [testSentence, Language.Formula.realize_iExs, Language.Formula.realize_inf,
    realizeZero A, realizeOne A, realizeUnaryRelation A, realizeNumeral A, Language.Term.realize_var]
  change (∃ i : Fin 2 → ℕ, (i 0 = 0 ∧ i 1 = 1) ∧ (fun _ => i 0 + m * i 1) ∈ A) ↔ _
  constructor
  · rintro ⟨i, ⟨hz, ho⟩, hi⟩
    simpa [hz, ho] using hi
  · intro hm
    exact ⟨![0, 1], ⟨rfl, rfl⟩, by simpa using hm⟩

theorem nonAxiomatizable (A : Set (Fin 1 → ℕ))
    (h : ∀ T : Finset (expansionLanguage 1).Sentence, (∀ φ ∈ T, φ ∈ expansionTheory A) →
      ∃ (B : Set (Fin 1 → ℕ)) (m : ℕ), (∀ φ ∈ T, φ ∈ expansionTheory B) ∧
        (fun _ => m) ∈ A ∧ (fun _ => m) ∉ B) :
    ¬ ∃ T : Finset (expansionLanguage 1).Sentence, ∀ φ : (expansionLanguage 1).Sentence,
      (((↑T : (expansionLanguage 1).Theory) ∪ inductionTheory 1) ⊨ᵇ φ ↔
        φ ∈ expansionTheory A) := by
  rintro ⟨T, hT⟩
  let U : (expansionLanguage 1).Theory := (↑T : (expansionLanguage 1).Theory) ∪ inductionTheory 1
  have hTA : ∀ φ ∈ T, φ ∈ expansionTheory A := by
    intro φ hφ
    apply (hT φ).mp
    rw [Language.Theory.models_sentence_iff]
    intro M
    exact Language.Theory.realize_sentence_of_mem U (Set.mem_union_left _ hφ)
  obtain ⟨B, m, hTB, hmA, hmB⟩ := h T hTA
  have entails : U ⊨ᵇ testSentence m := (hT _).mpr ((testSentence_mem A m).mpr hmA)
  letI := natExpansion B
  have hmodel : ℕ ⊨ U := by
    rw [Language.Theory.model_iff]
    intro φ hφ
    rcases hφ with hφ | hφ
    · exact Language.mem_completeTheory.mp (hTB φ hφ)
    · letI := inductionStandard B
      exact Language.Theory.realize_sentence_of_mem (inductionTheory 1) hφ
  letI := hmodel
  apply hmB
  apply (testSentence_mem B m).mp
  apply Language.mem_completeTheory.mpr
  rw [Language.Theory.models_sentence_iff] at entails
  exact entails (Language.Theory.ModelType.of U ℕ)

end OMA.Mo452326

namespace OMA.Mo452326

theorem blockEq_refl {k r : ℕ} (u : Word k) : BlockEq r u u := rfl
theorem blockEq_symm {k r : ℕ} {u v : Word k} (h : BlockEq r u v) : BlockEq r v u := h.symm
theorem blockEq_trans {k r : ℕ} {u v w : Word k} (h : BlockEq r u v) (g : BlockEq r v w) :
    BlockEq r u w := h.trans g

theorem blockEq_iterate {k r i d : ℕ} {a : Letter k}
    (h : BlockEq r (List.replicate i a) (List.replicate (i + d) a))
    (n : ℕ) (hin : i ≤ n) :
    BlockEq r (List.replicate n a) (List.replicate (n + d) a) := by
  have hh := blockEq_append h (blockEq_refl (r := r) (List.replicate (n - i) a))
  rw [← List.replicate_add, ← List.replicate_add] at hh
  rwa [show i + (n - i) = n by omega, show i + d + (n - i) = n + d by omega] at hh

theorem blockEq_iterate_mul {k r i d : ℕ} {a : Letter k}
    (h : BlockEq r (List.replicate i a) (List.replicate (i + d) a))
    (n : ℕ) (hin : i ≤ n) (m : ℕ) :
    BlockEq r (List.replicate n a) (List.replicate (n + m * d) a) := by
  induction m with
  | zero => simp only [Nat.zero_mul, Nat.add_zero]; exact blockEq_refl _
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact blockEq_trans ih (blockEq_iterate h _ (by omega))

theorem factorialBlocks {k r : ℕ} (a : Letter k)
    {m n : ℕ} (hm : Fintype.card (BlockProfile k r) ≤ m) (hmn : m ≤ n) :
    BlockEq r (List.replicate m.factorial a) (List.replicate n.factorial a) := by
  let c := Fintype.card (BlockProfile k r)
  let f (i : Fin (c + 1)) := profile k r (List.replicate i.val a)
  have hninj : ¬ Function.Injective f := by
    intro hf
    have hc := Fintype.card_le_of_injective f hf
    simp [Fintype.card_fin, c] at hc
  classical
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨i, j, heq, hij⟩ := hninj
  wlog hij' : i.val < j.val generalizing i j
  · have hh : j.val < i.val := by
      have hh := Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he))
      omega
    exact this j i heq.symm hij.symm hh
  let d := j.val - i.val
  have hd : 0 < d := by omega
  have hdc : d ≤ c := by have := j.isLt; omega
  have hp : BlockEq r (List.replicate i.val a) (List.replicate (i.val + d) a) := by
    have hh : i.val + d = j.val := by omega
    rw [hh]
    exact heq
  have hdm : d ∣ m.factorial := Nat.dvd_factorial hd (hdc.trans hm)
  have hdn : d ∣ n.factorial := dvd_trans hdm (Nat.factorial_dvd_factorial hmn)
  have hdiff : d ∣ n.factorial - m.factorial := Nat.dvd_sub hdn hdm
  obtain ⟨b, hb⟩ := hdiff
  have hip : i.val ≤ m.factorial := by
    have hi := i.isLt
    have hmf : m ≤ m.factorial := Nat.self_le_factorial m
    omega
  have hmn' := Nat.factorial_le hmn
  have hnf : n.factorial = m.factorial + b * d := by
    rw [Nat.mul_comm b d]
    omega
  rw [hnf]
  exact blockEq_iterate_mul hp _ hip b

end OMA.Mo452326

namespace OMA.Mo452326

abbrev Blocks (k : ℕ) := ℕ → Word k

def prefixes {k : ℕ} (u : Blocks k) : ℕ → Word k
  | 0 => []
  | n + 1 => prefixes u n ++ u n

def BlocksEq {k : ℕ} (r : ℕ) (u v : Blocks k) : Prop :=
  ∀ n, BlockEq r (u n) (v n)

theorem prefixes_eq {k r : ℕ} {u v : Blocks k} (h : BlocksEq r u v) (n : ℕ) :
    BlockEq r (prefixes u n) (prefixes v n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact blockEq_append ih (h n)

def Extends {k : ℕ} (u : Blocks k) (v : Blocks (k + 1)) : Prop :=
  (∀ n, forget (v n) = u n) ∧ ∃ N, ∀ n ≥ N, v n = addZero (u n)

theorem extendBlocks {k r : ℕ} {u v : Blocks k}
    (h : BlocksEq (r + 1) u v) {u' : Blocks (k + 1)} (hu : Extends u u') :
    ∃ v', Extends v v' ∧ BlocksEq r u' v' := by
  classical
  have hh (n : ℕ) := blockEq_extend (h n) (hu.1 n)
  choose w hw using hh
  obtain ⟨N, hN⟩ := hu.2
  let v' (n : ℕ) := if n < N then w n else addZero (v n)
  refine ⟨v', ⟨fun n => ?_, ⟨N, fun n hn => ?_⟩⟩, fun n => ?_⟩
  · by_cases hn : n < N
    · simpa [v', hn] using (hw n).1
    · simp [v', hn, forget_addZero]
  · simp [v', Nat.not_lt_of_ge hn]
  · by_cases hn : n < N
    · simpa [v', hn] using (hw n).2
    · rw [show v' n = addZero (v n) by simp [v', hn], hN n (Nat.le_of_not_gt hn)]
      exact blockEq_zero (h n)

-- Quantifiers range over bit tracks whose support meets only finitely many blocks.
inductive BlockFormula : ℕ → Type
  | atom {k : ℕ} (step : Letter k → State → State) (initial : State) (accept : State → Prop) :
      BlockFormula k
  | imp {k : ℕ} (p q : BlockFormula k) : BlockFormula k
  | all {k : ℕ} (p : BlockFormula (k + 1)) : BlockFormula k

def formulaDepth {k : ℕ} : BlockFormula k → ℕ
  | .atom .. => 0
  | .imp p q => max (formulaDepth p) (formulaDepth q)
  | .all p => formulaDepth p + 1

def blockRealize {k : ℕ} : BlockFormula k → Blocks k → Prop
  | .atom step initial accept, u =>
      ∃ N, ∀ n ≥ N, accept (automaton step (prefixes u n) initial)
  | .imp p q, u => blockRealize p u → blockRealize q u
  | .all p, u => ∀ v, Extends u v → blockRealize p v

theorem blockEq_weaken {k r s : ℕ} {a b : Word k} (h : BlockEq r a b) (hs : s ≤ r) :
    BlockEq s a b := by
  induction r with
  | zero => rwa [Nat.eq_zero_of_le_zero hs]
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hs with he | hl
    · rwa [he]
    · exact ih (blockEq_lower h) (Nat.le_of_lt_succ hl)

theorem blockRealize_congr {k : ℕ} (f : BlockFormula k) {u v : Blocks k} {r : ℕ}
    (hr : formulaDepth f ≤ r) (h : BlocksEq r u v) :
    blockRealize f u ↔ blockRealize f v := by
  induction f generalizing r with
  | atom step initial accept =>
    have he (n : ℕ) : automaton step (prefixes u n) initial =
        automaton step (prefixes v n) initial := by
      have hh := blockEq_weaken (prefixes_eq h n) (Nat.zero_le r)
      exact congrFun (congrFun hh step) initial
    simp only [blockRealize, he]
  | imp p q ihp ihq =>
    simp only [formulaDepth, max_le_iff] at hr
    simp only [blockRealize, ihp hr.1 h, ihq hr.2 h]
  | all f ih =>
    cases r with
    | zero => simp [formulaDepth] at hr
    | succ r =>
      have hr' : formulaDepth f ≤ r := Nat.le_of_succ_le_succ hr
      have dir {a b : Blocks _} (hab : BlocksEq (r + 1) a b)
          (ha : blockRealize (.all f) a) : blockRealize (.all f) b := by
        intro b' hb'
        obtain ⟨a', ha', he⟩ := extendBlocks (fun n => blockEq_symm (hab n)) hb'
        exact (ih hr' he).mpr (ha a' ha')
      exact ⟨dir h, dir (fun n => blockEq_symm (h n))⟩

end OMA.Mo452326

namespace OMA.Mo452326

def wordValue {k : ℕ} (u : Word k) (i : Fin k) : ℕ :=
  u.foldr (fun a n => Nat.bit (a.2 i) n) 0

def wordMark {k : ℕ} (u : Word k) (n : ℕ) : Bool :=
  ((u[n]?).map Prod.fst).getD false

theorem wordValue_lt {k : ℕ} (u : Word k) (i : Fin k) : wordValue u i < 2 ^ u.length := by
  induction u with
  | nil => simp [wordValue]
  | cons a u ih =>
    have hb : (a.2 i).toNat ≤ 1 := by cases a.2 i <;> decide
    change Nat.bit (a.2 i) (wordValue u i) < 2 ^ (u.length + 1)
    rw [Nat.bit_val, Nat.pow_succ]
    omega

def equalStep {k : ℕ} (i j : Fin k) (a : Letter k) (s : State) : State :=
  if a.2 i = a.2 j then s else 2

theorem equalAutomaton {k : ℕ} (i j : Fin k) (w : Word k) (s : State) :
    automaton (equalStep i j) w s = 0 ↔ s = 0 ∧ wordValue w i = wordValue w j := by
  induction w generalizing s with
  | nil => simp [automaton, wordValue]
  | cons a w ih =>
    change automaton (equalStep i j) w (equalStep i j a s) = 0 ↔
      s = 0 ∧ Nat.bit (a.2 i) (wordValue w i) = Nat.bit (a.2 j) (wordValue w j)
    rw [ih]
    by_cases h : a.2 i = a.2 j
    · simp only [equalStep, if_pos h, h]
      constructor
      · rintro ⟨rfl, e⟩
        exact ⟨rfl, by rw [e]⟩
      · rintro ⟨rfl, e⟩
        have hd := congrArg (fun n : ℕ => n / 2) e
        try dsimp only at hd
        rw [Nat.bit_div_two, Nat.bit_div_two] at hd
        exact ⟨rfl, hd⟩
    · have h' : (a.2 i).toNat ≠ (a.2 j).toNat := by
        cases hi : a.2 i <;> cases hj : a.2 j <;> simp_all
      have hn : Nat.bit (a.2 i) (wordValue w i) ≠ Nat.bit (a.2 j) (wordValue w j) := by
        intro he
        have hm := congrArg (fun n : ℕ => n % 2) he
        try dsimp only at hm
        rw [Nat.bit_mod_two, Nat.bit_mod_two] at hm
        exact h' hm
      simp [equalStep, h, hn]

def addStep {k : ℕ} (i j l : Fin k) (a : Letter k) (s : State) : State :=
  let v := (a.2 i).toNat + (a.2 j).toNat + s.val
  if s = 2 ∨ v % 2 ≠ (a.2 l).toNat then 2 else
    ⟨v / 2, by
      have hi : (a.2 i).toNat ≤ 1 := by cases a.2 i <;> decide
      have hj : (a.2 j).toNat ≤ 1 := by cases a.2 j <;> decide
      have hs := s.isLt
      dsimp [v]
      omega⟩

theorem addAutomaton {k : ℕ} (i j l : Fin k) (w : Word k) (s : State) :
    automaton (addStep i j l) w s = 0 ↔
      s ≠ 2 ∧ wordValue w i + wordValue w j + s.val = wordValue w l := by
  induction w generalizing s with
  | nil =>
    change s = 0 ↔ s ≠ 2 ∧ 0 + 0 + s.val = 0
    fin_cases s <;> decide
  | cons a w ih =>
    let v := (a.2 i).toNat + (a.2 j).toNat + s.val
    have hi : (a.2 i).toNat ≤ 1 := by cases a.2 i <;> decide
    have hj : (a.2 j).toNat ≤ 1 := by cases a.2 j <;> decide
    have hl : (a.2 l).toNat ≤ 1 := by cases a.2 l <;> decide
    have hs := s.isLt
    change automaton (addStep i j l) w (addStep i j l a s) = 0 ↔
      s ≠ 2 ∧ Nat.bit (a.2 i) (wordValue w i) + Nat.bit (a.2 j) (wordValue w j) + s.val =
        Nat.bit (a.2 l) (wordValue w l)
    rw [ih]
    simp only [addStep, Nat.bit_val]
    change (if s = 2 ∨ v % 2 ≠ (a.2 l).toNat then (2 : State) else ⟨v / 2, _⟩) ≠ 2 ∧
        wordValue w i + wordValue w j +
          (if s = 2 ∨ v % 2 ≠ (a.2 l).toNat then (2 : State) else ⟨v / 2, _⟩).val = wordValue w l
      ↔ s ≠ 2 ∧ 2 * wordValue w i + (a.2 i).toNat +
        (2 * wordValue w j + (a.2 j).toNat) + s.val = 2 * wordValue w l + (a.2 l).toNat
    split
    · rename_i h
      constructor
      · exact fun hz => (hz.1 rfl).elim
      · rintro ⟨hs', he⟩
        exfalso
        refine h.elim hs' (fun hm => hm ?_)
        dsimp [v]
        omega
    · rename_i h
      push Not at h
      have hlt : s.val < 2 := by
        by_contra! hge
        apply h.1
        apply Fin.ext
        change s.val = 2
        omega
      have hne : (⟨v / 2, by dsimp [v]; omega⟩ : State) ≠ 2 := by
        intro he
        have he' : v / 2 = 2 := congrArg Fin.val he
        dsimp [v] at he'
        omega
      have hv := h.2
      have hEq : (wordValue w i + wordValue w j + v / 2 = wordValue w l) ↔
          2 * wordValue w i + (a.2 i).toNat + (2 * wordValue w j + (a.2 j).toNat) + s.val =
            2 * wordValue w l + (a.2 l).toNat := by
        dsimp [v] at hv ⊢
        omega
      exact ⟨fun h' => ⟨h.1, hEq.mp h'.2⟩, fun h' => ⟨hne, hEq.mpr h'.2⟩⟩

def markStep {k : ℕ} (i : Fin k) (a : Letter k) (s : State) : State :=
  if a.2 i then (if a.1 && (s == 0) then 1 else 2) else s

theorem markAutomaton_bad {k : ℕ} (i : Fin k) (u : Word k) :
    automaton (markStep i) u 2 = 2 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change automaton (markStep i) u (markStep i a 2) = 2
    have : markStep i a 2 = 2 := by cases hi : a.2 i <;> cases hm : a.1 <;> simp [markStep, hi, hm]
    rwa [this]

theorem markAutomaton_seen {k : ℕ} (i : Fin k) (u : Word k) :
    automaton (markStep i) u 1 = 1 ↔ wordValue u i = 0 := by
  induction u with
  | nil => simp [automaton, wordValue]
  | cons a u ih =>
    change automaton (markStep i) u (markStep i a 1) = 1 ↔
      Nat.bit (a.2 i) (wordValue u i) = 0
    rw [Nat.bit_eq_zero_iff]
    cases ha : a.2 i <;> cases hm : a.1 <;>
      simp [markStep, ha, hm, ih, markAutomaton_bad]

theorem markAutomaton {k : ℕ} (i : Fin k) (u : Word k) :
    automaton (markStep i) u 0 = 1 ↔
      ∃ n, wordMark u n = true ∧ wordValue u i = 2 ^ n := by
  induction u with
  | nil => simp [automaton, wordValue, wordMark]
  | cons a u ih =>
    change automaton (markStep i) u (markStep i a 0) = 1 ↔
      ∃ n, wordMark (a :: u) n = true ∧ Nat.bit (a.2 i) (wordValue u i) = 2 ^ n
    have hzero : (∃ n, wordMark (a :: u) n = true ∧
        Nat.bit (a.2 i) (wordValue u i) = 2 ^ n) ↔
        (a.1 = true ∧ a.2 i = true ∧ wordValue u i = 0) ∨
          (a.2 i = false ∧ ∃ n, wordMark u n = true ∧ wordValue u i = 2 ^ n) := by
      constructor
      · rintro ⟨(_ | n), hm, he⟩
        · left
          change a.1 = true at hm
          have hv : wordValue u i = 0 := by
            have hd := congrArg (fun x : ℕ => x / 2) he
            try dsimp only at hd
            rw [Nat.bit_div_two, Nat.pow_zero] at hd
            exact hd
          have hb : a.2 i = true := by
            have hh := congrArg (· % 2) he
            rw [Nat.bit_mod_two, Nat.pow_zero] at hh
            cases ht : a.2 i <;> simp_all
          exact ⟨hm, hb, hv⟩
        · right
          rw [Nat.pow_succ] at he
          have hb : a.2 i = false := by
            have hh := congrArg (· % 2) he
            rw [Nat.bit_mod_two, Nat.mul_mod_left] at hh
            cases ht : a.2 i <;> simp_all
          refine ⟨hb, n, hm, ?_⟩
          have hd := congrArg (fun x : ℕ => x / 2) he
          try dsimp only at hd
          rw [Nat.bit_div_two, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hd
          exact hd
      · rintro (⟨hm, hb, hv⟩ | ⟨hb, n, hm, hv⟩)
        · exact ⟨0, hm, by rw [hb, hv]; decide⟩
        · exact ⟨n + 1, hm, by rw [hb, hv, Nat.bit_val, Nat.pow_succ]; simp; omega⟩
    rw [hzero]
    cases ha : a.2 i <;> cases hm : a.1 <;>
      simp [markStep, ha, hm, ih, markAutomaton_bad, markAutomaton_seen]

end OMA.Mo452326

namespace OMA.Mo452326

def wordDecorate {k : ℕ} (x : ℕ) : Word k → Word (k + 1)
  | [] => []
  | a :: w => (a.1, Fin.snoc a.2 (x.testBit 0)) :: wordDecorate (x / 2) w

theorem wordDecorate_forget {k : ℕ} (x : ℕ) (u : Word k) :
    forget (wordDecorate x u) = u := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    change (a.1, fun i : Fin k => Fin.snoc (α := fun _ => Bool) a.2 (x.testBit 0) i.castSucc) ::
      forget (wordDecorate (x / 2) u) = a :: u
    rw [ih]
    simp [Fin.snoc_castSucc]

theorem wordDecorate_zero {k : ℕ} (u : Word k) :
    wordDecorate 0 u = addZero u := by
  induction u with
  | nil => rfl
  | cons a u ih => simpa [wordDecorate, addZero] using ih

theorem wordDecorate_append {k : ℕ} (u v : Word k) (x : ℕ) :
    wordDecorate x (u ++ v) = wordDecorate x u ++ wordDecorate (x / 2 ^ u.length) v := by
  induction u generalizing x with
  | nil => simp [wordDecorate]
  | cons a u ih =>
    simp only [List.cons_append, List.length_cons, wordDecorate, ih, Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm 2]

theorem wordDecorate_value {k : ℕ} (w : Word k) (x : ℕ) :
    wordValue (wordDecorate x w) (Fin.last k) = x % 2 ^ w.length := by
  induction w generalizing x with
  | nil => simp [wordValue, wordDecorate, Nat.mod_one]
  | cons a w ih =>
    change Nat.bit (Fin.snoc (α := fun _ => Bool) a.2 (x.testBit 0) (Fin.last k))
      (wordValue (wordDecorate (x / 2) w) (Fin.last k)) = x % 2 ^ (w.length + 1)
    rw [Fin.snoc_last, ih, Nat.bit_val, Nat.testBit_zero]
    have hbit : (decide (x % 2 = 1)).toNat = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with he | he <;> simp [he]
    rw [hbit, Nat.pow_succ, Nat.mul_comm (2 ^ w.length)]
    let p := 2 ^ w.length
    have hp : 0 < p := by dsimp [p]; positivity
    have hrem : 2 * (x / 2 % p) + x % 2 < 2 * p := by
      have := Nat.mod_lt (x / 2) hp
      have := Nat.mod_lt x (by decide : 0 < 2)
      omega
    change 2 * (x / 2 % p) + x % 2 = x % (2 * p)
    have hxe : x = (2 * (x / 2 % p) + x % 2) + (2 * p) * (x / 2 / p) := by
      calc
        x = x % 2 + 2 * (x / 2) := (Nat.mod_add_div x 2).symm
        _ = x % 2 + 2 * (x / 2 % p + p * (x / 2 / p)) := by
          rw [Nat.mod_add_div, Nat.mod_add_div]
          exact (Nat.mod_add_div x 2).symm
        _ = _ := by ring
    conv_rhs => rw [hxe]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]

theorem wordValue_append {k : ℕ} (w v : Word k) (i : Fin k) :
    wordValue (w ++ v) i = wordValue w i + 2 ^ w.length * wordValue v i := by
  induction w with
  | nil => simp [wordValue]
  | cons a w ih =>
    change Nat.bit (a.2 i) (wordValue (w ++ v) i) =
      Nat.bit (a.2 i) (wordValue w i) + 2 ^ (w.length + 1) * wordValue v i
    rw [ih, Nat.bit_val, Nat.bit_val, Nat.pow_succ]
    ring

theorem wordValue_forget {k : ℕ} (w : Word (k + 1)) (i : Fin k) :
    wordValue (forget w) i = wordValue w i.castSucc := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Nat.bit (a.2 i.castSucc) (wordValue (forget w) i) =
      Nat.bit (a.2 i.castSucc) (wordValue w i.castSucc)
    rw [ih]

theorem wordValue_addZero {k : ℕ} (w : Word k) :
    wordValue (addZero w) (Fin.last k) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change Nat.bit (Fin.snoc (α := fun _ => Bool) a.2 false (Fin.last k)) (wordValue (addZero w) (Fin.last k)) = 0
    rw [Fin.snoc_last, ih]
    rfl

theorem wordMark_forget {k : ℕ} (w : Word (k + 1)) (j : ℕ) :
    wordMark (forget w) j = wordMark w j := by
  simp [wordMark, forget, List.getElem?_map, Option.map_map, Function.comp_def]

theorem prefix_forget {k : ℕ} {u : Blocks k} {v : Blocks (k + 1)}
    (h : ∀ n, forget (v n) = u n) (n : ℕ) : forget (prefixes v n) = prefixes u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixes]
    rw [show forget (prefixes v n ++ v n) = forget (prefixes v n) ++ forget (v n) by
      simp [forget], ih, h]

def PositiveBlocks {k : ℕ} (u : Blocks k) : Prop := ∀ n, 0 < (u n).length

theorem prefix_length_lower {k : ℕ} {u : Blocks k} (h : PositiveBlocks u) (n : ℕ) :
    n ≤ (prefixes u n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [prefixes, List.length_append]
    have := h n
    omega

theorem extends_positive {k : ℕ} {u : Blocks k} {v : Blocks (k + 1)}
    (h : Extends u v) (hu : PositiveBlocks u) : PositiveBlocks v := by
  intro n
  have he := congrArg List.length (h.1 n)
  simpa [forget, ← he] using hu n

def blockMark {k : ℕ} (u : Blocks k) (j : ℕ) : Prop :=
  ∃ n, wordMark (prefixes u n) j = true

def markedRelation {k : ℕ} (u : Blocks k) : Set (Fin 1 → ℕ) :=
  {x | ∃ j, blockMark u j ∧ x 0 = 2 ^ j}

theorem extension_relation {k : ℕ} {u : Blocks k} {v : Blocks (k + 1)} (h : Extends u v) :
    markedRelation v = markedRelation u := by
  ext x
  have hm (n j : ℕ) : wordMark (prefixes v n) j = wordMark (prefixes u n) j := by
    rw [← wordMark_forget, prefix_forget h.1]
  simp only [markedRelation, Set.mem_setOf_eq, blockMark, hm]

def Represents {k : ℕ} (u : Blocks k) (x : Fin k → ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ i, wordValue (prefixes u n) i = x i

theorem representsExtend {k : ℕ} {u : Blocks k} {v : Blocks (k + 1)} {x : Fin k → ℕ}
    (hu : Represents u x) (h : Extends u v) :
    ∃ y : ℕ, Represents v (Fin.snoc x y) := by
  obtain ⟨N, hN⟩ := hu
  obtain ⟨M, hM⟩ := h.2
  let y := wordValue (prefixes v M) (Fin.last k)
  have he (n : ℕ) (hn : M ≤ n) : wordValue (prefixes v n) (Fin.last k) = y := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [prefixes, wordValue_append, hM n hn, wordValue_addZero, Nat.mul_zero, Nat.add_zero, ih]
  refine ⟨y, max N M, fun n hn i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, he n (le_trans (le_max_right _ _) hn)]
  · rw [Fin.snoc_castSucc, ← wordValue_forget, prefix_forget h.1,
      hN n (le_trans (le_max_left _ _) hn)]

theorem canRepresentExtend {k : ℕ} {u : Blocks k} {x : Fin k → ℕ}
    (hp : PositiveBlocks u) (hu : Represents u x) (y : ℕ) :
    ∃ v, Extends u v ∧ Represents v (Fin.snoc x y) := by
  let v (n : ℕ) := wordDecorate (y / 2 ^ (prefixes u n).length) (u n)
  have hf (n : ℕ) : forget (v n) = u n := wordDecorate_forget _ _
  have hb (n : ℕ) (hn : y ≤ n) : y < 2 ^ (prefixes u n).length :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (hn.trans (prefix_length_lower hp n)))
  have ht : Extends u v := by
    refine ⟨hf, y, fun n hn => ?_⟩
    simp [v, Nat.div_eq_of_lt (hb n hn), wordDecorate_zero]
  have he (n : ℕ) : prefixes v n = wordDecorate y (prefixes u n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [prefixes, ih, wordDecorate_append, v]
  obtain ⟨N, hN⟩ := hu
  refine ⟨v, ht, max N y, fun n hn i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, he, wordDecorate_value,
      Nat.mod_eq_of_lt (hb n (le_trans (le_max_right _ _) hn))]
  · rw [Fin.snoc_castSucc, ← wordValue_forget, prefix_forget hf,
      hN n (le_trans (le_max_left _ _) hn)]

end OMA.Mo452326

namespace OMA.Mo452326

theorem wordMark_in_bounds {k : ℕ} (u : Word k) {j : ℕ}
    (h : wordMark u j = true) : j < u.length := by
  by_contra! h'
  simp [wordMark, List.getElem?_eq_none h'] at h

theorem prefix_mark_mono {k : ℕ} (u : Blocks k) {n m j : ℕ} (hnm : n ≤ m)
    (hj : wordMark (prefixes u n) j = true) : wordMark (prefixes u m) j = true := by
  induction m, hnm using Nat.le_induction with
  | base => exact hj
  | succ m hm ih =>
    simp only [prefixes, wordMark] at *
    rwa [List.getElem?_append_left (wordMark_in_bounds _ ih)]

def blockFalse {k : ℕ} : BlockFormula k := .atom (fun _ s => s) 0 (fun _ => False)
def blockNot {k : ℕ} (p : BlockFormula k) : BlockFormula k := .imp p blockFalse
def blockAnd {k : ℕ} (p q : BlockFormula k) : BlockFormula k := blockNot (.imp p (blockNot q))
def blockExists {k : ℕ} (p : BlockFormula (k + 1)) : BlockFormula k :=
  blockNot (.all (blockNot p))

theorem realizeFalse {k : ℕ} (u : Blocks k) : ¬ blockRealize blockFalse u := by
  rintro ⟨n, hn⟩
  exact hn n le_rfl

theorem realizeNot {k : ℕ} (p : BlockFormula k) (u : Blocks k) :
    blockRealize (blockNot p) u ↔ ¬ blockRealize p u :=
  ⟨fun h hp => realizeFalse u (h hp), fun h hp => (h hp).elim⟩

theorem realizeAnd {k : ℕ} (p q : BlockFormula k) (u : Blocks k) :
    blockRealize (blockAnd p q) u ↔ blockRealize p u ∧ blockRealize q u := by
  classical
  simp only [blockAnd, realizeNot, blockRealize]
  tauto

theorem realizeExists {k : ℕ} (p : BlockFormula (k + 1)) (u : Blocks k) :
    blockRealize (blockExists p) u ↔ ∃ v, Extends u v ∧ blockRealize p v := by
  classical
  simp only [blockExists, realizeNot, blockRealize]
  push Not
  rfl

theorem universalInterpretation {k : ℕ} {u : Blocks k} {x : Fin k → ℕ}
    (hp : PositiveBlocks u) (hx : Represents u x) (p : BlockFormula (k + 1)) (Q : ℕ → Prop)
    (h : ∀ v y, Extends u v → Represents v (Fin.snoc x y) → (blockRealize p v ↔ Q y)) :
    blockRealize (.all p) u ↔ ∀ y, Q y := by
  constructor
  · intro hn y
    obtain ⟨v, hv, hy⟩ := canRepresentExtend hp hx y
    exact (h v y hv hy).mp (hn v hv)
  · intro hn v hv
    obtain ⟨y, hy⟩ := representsExtend hx hv
    exact (h v y hv hy).mpr (hn y)

theorem existentialInterpretation {k : ℕ} {u : Blocks k} {x : Fin k → ℕ}
    (hp : PositiveBlocks u) (hx : Represents u x) (p : BlockFormula (k + 1)) (Q : ℕ → Prop)
    (h : ∀ v y, Extends u v → Represents v (Fin.snoc x y) → (blockRealize p v ↔ Q y)) :
    blockRealize (blockExists p) u ↔ ∃ y, Q y := by
  rw [realizeExists]
  constructor
  · rintro ⟨v, hv, hq⟩
    obtain ⟨y, hy⟩ := representsExtend hx hv
    exact ⟨y, (h v y hv hy).mp hq⟩
  · rintro ⟨y, hy⟩
    obtain ⟨v, hv, hx⟩ := canRepresentExtend hp hx y
    exact ⟨v, hv, (h v y hv hx).mpr hy⟩

theorem equalityInterpretation {k : ℕ} {u : Blocks k} {x : Fin k → ℕ}
    (hx : Represents u x) (i j : Fin k) :
    blockRealize (.atom (equalStep i j) 0 (· = 0)) u ↔ x i = x j := by
  obtain ⟨N, hN⟩ := hx
  have he (n : ℕ) (hn : N ≤ n) :
      automaton (equalStep i j) (prefixes u n) 0 = 0 ↔ x i = x j := by
    simp [equalAutomaton, hN n hn]
  constructor
  · rintro ⟨M, hM⟩
    exact (he _ (le_max_left N M)).mp (hM _ (le_max_right N M))
  · exact fun h => ⟨N, fun n hn => (he n hn).mpr h⟩

theorem additionInterpretation {k : ℕ} {u : Blocks k} {x : Fin k → ℕ}
    (hx : Represents u x) (i j l : Fin k) :
    blockRealize (.atom (addStep i j l) 0 (· = 0)) u ↔ x i + x j = x l := by
  obtain ⟨N, hN⟩ := hx
  have he (n : ℕ) (hn : N ≤ n) :
      automaton (addStep i j l) (prefixes u n) 0 = 0 ↔ x i + x j = x l := by
    simp [addAutomaton, hN n hn]
  constructor
  · rintro ⟨M, hM⟩
    exact (he _ (le_max_left N M)).mp (hM _ (le_max_right N M))
  · exact fun h => ⟨N, fun n hn => (he n hn).mpr h⟩

theorem markedInterpretation {k : ℕ} {u : Blocks k} {x : Fin k → ℕ}
    (hx : Represents u x) (i : Fin k) :
    blockRealize (.atom (markStep i) 0 (· = 1)) u ↔ (fun _ => x i) ∈ markedRelation u := by
  obtain ⟨N, hN⟩ := hx
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨j, hj, hj'⟩ := (markAutomaton i (prefixes u (max N M))).mp
      (hM _ (le_max_right N M))
    exact ⟨j, ⟨max N M, hj⟩, (hN _ (le_max_left N M) i).symm.trans hj'⟩
  · rintro ⟨j, ⟨M, hM⟩, hj⟩
    refine ⟨max N M, fun n hn => (markAutomaton i _).mpr ⟨j, ?_, ?_⟩⟩
    · exact prefix_mark_mono u ((le_max_right N M).trans hn) hM
    · exact (hN n ((le_max_left N M).trans hn) i).trans hj

def termGraph {c : ℕ} (t : (expansionLanguage 1).Term (Empty ⊕ Fin c))
    {k : ℕ} (f : Fin c → Fin k) (z : Fin k) : BlockFormula k :=
  match t with
  | .var (.inl e) => nomatch e
  | .var (.inr i) => .atom (equalStep (f i) z) 0 (· = 0)
  | .func g ts =>
    let f' (i : Fin c) := (f i).castSucc.castSucc
    let l := (Fin.last k).castSucc
    let r := Fin.last (k + 1)
    blockExists (blockExists
      (blockAnd (termGraph (ts (g.2.symm ▸ (0 : Fin 2))) f' l)
        (blockAnd (termGraph (ts (g.2.symm ▸ (1 : Fin 2))) f' r)
          (.atom (addStep l r z.castSucc.castSucc) 0 (· = 0)))))

theorem termGraphInterpretation {c : ℕ} (t : (expansionLanguage 1).Term (Empty ⊕ Fin c))
    {k : ℕ} (f : Fin c → Fin k) (z : Fin k) (u : Blocks k) (x : Fin k → ℕ)
    (hp : PositiveBlocks u) (hx : Represents u x) :
    letI := natExpansion (markedRelation u)
    blockRealize (termGraph t f z) u ↔
      t.realize (Sum.elim Empty.elim (x ∘ f)) = x z := by
  induction t generalizing k with
  | var i =>
    cases i with
    | inl e => exact Empty.elim e
    | inr i => exact equalityInterpretation hx _ _
  | func g ts ih =>
    letI := natExpansion (markedRelation u)
    let a := (ts (g.2.symm ▸ (0 : Fin 2))).realize (Sum.elim Empty.elim (x ∘ f))
    let b := (ts (g.2.symm ▸ (1 : Fin 2))).realize (Sum.elim Empty.elim (x ∘ f))
    have ht : (Language.Term.func g ts).realize (Sum.elim Empty.elim (x ∘ f)) = a + b := rfl
    rw [ht, termGraph]
    apply Iff.trans (existentialInterpretation hp hx _ (fun y => y = a ∧ y + b = x z) ?_)
    · constructor
      · rintro ⟨y, rfl, h⟩
        exact h
      · exact fun h => ⟨a, rfl, h⟩
    intro v y hv hy
    apply Iff.trans (existentialInterpretation (extends_positive hv hp) hy _
      (fun w => a = y ∧ b = w ∧ y + w = x z) ?_)
    · constructor
      · rintro ⟨w, ha, rfl, hs⟩
        exact ⟨ha.symm, hs⟩
      · rintro ⟨rfl, hs⟩
        exact ⟨b, rfl, rfl, hs⟩
    intro w q hw hq
    have ha := ih (g.2.symm ▸ (0 : Fin 2)) (fun i => (f i).castSucc.castSucc)
      (Fin.last k).castSucc w _ (extends_positive hw (extends_positive hv hp)) hq
    have hb := ih (g.2.symm ▸ (1 : Fin 2)) (fun i => (f i).castSucc.castSucc)
      (Fin.last (k + 1)) w _ (extends_positive hw (extends_positive hv hp)) hq
    rw [extension_relation hw, extension_relation hv] at ha hb
    have he := additionInterpretation hq (Fin.last k).castSucc (Fin.last (k + 1)) z.castSucc.castSucc
    simp only [realizeAnd, ha, hb, he, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_def,
      a, b]

end OMA.Mo452326

namespace OMA.Mo452326

def graphEqual {k : ℕ} (s t : (expansionLanguage 1).Term (Empty ⊕ Fin k)) :
    BlockFormula k :=
  let l := (Fin.last k).castSucc
  let r := Fin.last (k + 1)
  let f (i : Fin k) := i.castSucc.castSucc
  blockExists (blockExists (blockAnd (termGraph s f l)
    (blockAnd (termGraph t f r) (.atom (equalStep l r) 0 (· = 0)))))

def graphMarked {k : ℕ} (t : (expansionLanguage 1).Term (Empty ⊕ Fin k)) :
    BlockFormula k :=
  blockExists (blockAnd (termGraph t Fin.castSucc (Fin.last k))
    (.atom (markStep (Fin.last k)) 0 (· = 1)))

theorem graphEqual_interpretation {k : ℕ}
    (s t : (expansionLanguage 1).Term (Empty ⊕ Fin k)) {u : Blocks k} {x : Fin k → ℕ}
    (hp : PositiveBlocks u) (hx : Represents u x) :
    letI := natExpansion (markedRelation u)
    blockRealize (graphEqual s t) u ↔ s.realize (Sum.elim Empty.elim x) =
      t.realize (Sum.elim Empty.elim x) := by
  letI := natExpansion (markedRelation u)
  let a := s.realize (Sum.elim Empty.elim x)
  let b := t.realize (Sum.elim Empty.elim x)
  change blockRealize (graphEqual s t) u ↔ a = b
  unfold graphEqual
  apply Iff.trans (existentialInterpretation hp hx _ (fun y => a = y ∧ y = b) ?_)
  · exact ⟨fun ⟨_, h, h'⟩ => h.trans h', fun h => ⟨a, rfl, h⟩⟩
  intro v y hv hy
  apply Iff.trans (existentialInterpretation (extends_positive hv hp) hy _
    (fun q => a = y ∧ b = q ∧ y = q) ?_)
  · exact ⟨fun ⟨_, h, hp, he⟩ => ⟨h, he.trans hp.symm⟩,
      fun ⟨h, h'⟩ => ⟨b, h, rfl, h'⟩⟩
  intro w q hw hq
  have hpos := extends_positive hw (extends_positive hv hp)
  have he := equalityInterpretation hq (Fin.last k).castSucc (Fin.last (k + 1))
  have hs := termGraphInterpretation s (fun i => i.castSucc.castSucc)
    (Fin.last k).castSucc w _ hpos hq
  have ht := termGraphInterpretation t (fun i => i.castSucc.castSucc)
    (Fin.last (k + 1)) w _ hpos hq
  rw [extension_relation hw, extension_relation hv] at hs ht
  simp only [realizeAnd, hs, ht, he, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last,
    a, b]

theorem graphMarked_interpretation {k : ℕ}
    (t : (expansionLanguage 1).Term (Empty ⊕ Fin k)) {u : Blocks k} {x : Fin k → ℕ}
    (hp : PositiveBlocks u) (hx : Represents u x) :
    letI := natExpansion (markedRelation u)
    blockRealize (graphMarked t) u ↔
      (fun _ => t.realize (Sum.elim Empty.elim x)) ∈ markedRelation u := by
  letI := natExpansion (markedRelation u)
  let a := t.realize (Sum.elim Empty.elim x)
  change blockRealize (graphMarked t) u ↔ (fun _ => a) ∈ markedRelation u
  unfold graphMarked
  apply Iff.trans (existentialInterpretation hp hx _
    (fun y => a = y ∧ (fun _ => y) ∈ markedRelation u) ?_)
  · exact ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨a, rfl, h⟩⟩
  intro v y hv hy
  have ht := termGraphInterpretation t Fin.castSucc (Fin.last k) v _ (extends_positive hv hp) hy
  have hm := markedInterpretation hy (Fin.last k)
  rw [extension_relation hv] at ht hm
  simp only [realizeAnd, ht, hm, Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last,
    a]

def translateFormula {k : ℕ} : (expansionLanguage 1).BoundedFormula Empty k → BlockFormula k
  | .falsum => blockFalse
  | .equal s t => graphEqual s t
  | .rel R ts => graphMarked (ts (R.2.symm ▸ (0 : Fin 1)))
  | .imp p q => .imp (translateFormula p) (translateFormula q)
  | .all p => .all (translateFormula p)

theorem translateFormula_correct {k : ℕ} (φ : (expansionLanguage 1).BoundedFormula Empty k)
    {u : Blocks k} {x : Fin k → ℕ} (hp : PositiveBlocks u) (hx : Represents u x) :
    letI := natExpansion (markedRelation u)
    blockRealize (translateFormula φ) u ↔ φ.Realize Empty.elim x := by
  induction φ with
  | falsum =>
    exact iff_false_intro (realizeFalse u)
  | equal s t =>
    exact graphEqual_interpretation s t hp hx
  | rel R ts =>
    rcases R with ⟨⟨⟩, rfl⟩
    letI := natExpansion (markedRelation u)
    change blockRealize (graphMarked (ts 0)) u ↔
      (fun i => (ts i).realize (Sum.elim Empty.elim x)) ∈ markedRelation u
    have he : (fun i => (ts i).realize (Sum.elim Empty.elim x)) =
        (fun _ => (ts 0).realize (Sum.elim Empty.elim x)) := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
    rw [he]
    exact graphMarked_interpretation (ts 0) hp hx
  | imp p q ihp ihq =>
    letI := natExpansion (markedRelation u)
    change (blockRealize (translateFormula p) u → blockRealize (translateFormula q) u) ↔
      (p.Realize Empty.elim x → q.Realize Empty.elim x)
    rw [ihp hp hx, ihq hp hx]
  | all p ih =>
    letI := natExpansion (markedRelation u)
    change blockRealize (.all (translateFormula p)) u ↔ ∀ y, p.Realize Empty.elim (Fin.snoc x y)
    apply universalInterpretation hp hx
    intro v y hv hy
    have hh := ih (extends_positive hv hp) hy
    rw [extension_relation hv] at hh
    exact hh

theorem translateSentence_correct (φ : (expansionLanguage 1).Sentence) (u : Blocks 0)
    (hp : PositiveBlocks u) :
    blockRealize (translateFormula φ) u ↔ φ ∈ expansionTheory (markedRelation u) := by
  letI := natExpansion (markedRelation u)
  change _ ↔ φ ∈ (expansionLanguage 1).completeTheory ℕ
  rw [Language.mem_completeTheory]
  have hx : Represents u (fun i : Fin 0 => i.elim0) :=
    ⟨0, fun _ _ i => i.elim0⟩
  have h := translateFormula_correct φ hp hx
  exact h.trans (Iff.of_eq (by
    unfold Language.Sentence.Realize Language.Formula.Realize
    congr 1 <;> apply Subsingleton.elim))

theorem sentences_agree {u v : Blocks 0} (hu : PositiveBlocks u) (hv : PositiveBlocks v)
    (φ : (expansionLanguage 1).Sentence) (r : ℕ) (hr : formulaDepth (translateFormula φ) ≤ r)
    (h : BlocksEq r u v) :
    φ ∈ expansionTheory (markedRelation u) ↔ φ ∈ expansionTheory (markedRelation v) :=
  (translateSentence_correct φ u hu).symm.trans
    ((blockRealize_congr (translateFormula φ) hr h).trans (translateSentence_correct φ v hv))

end OMA.Mo452326

namespace OMA.Mo452326

def markerLetter (b : Bool) : Letter 0 := (b, fun i => i.elim0)

def gapBlock (n : ℕ) : Word 0 :=
  markerLetter true :: List.replicate n.factorial (markerLetter false)

-- Changing one gap preserves any fixed finite theory at a sufficiently large index.
def factorialBlocksStream : Blocks 0 := gapBlock

def changeGap (n : ℕ) : Blocks 0 :=
  fun i => if i = n then gapBlock (n + 1) else gapBlock i

theorem positiveFactorial : PositiveBlocks factorialBlocksStream := by
  intro i
  simp [factorialBlocksStream, gapBlock]

theorem positiveChangeGap (n : ℕ) : PositiveBlocks (changeGap n) := by
  intro i
  by_cases h : i = n <;> simp [changeGap, h, gapBlock]

theorem changeGap_equiv (r n : ℕ) (hn : Fintype.card (BlockProfile 0 r) ≤ n) :
    BlocksEq r factorialBlocksStream (changeGap n) := by
  intro i
  by_cases h : i = n
  · subst i
    simpa [factorialBlocksStream, changeGap, gapBlock] using
      blockEq_append (blockEq_refl (r := r) [markerLetter true])
        (factorialBlocks (markerLetter false) hn (Nat.le_succ n))
  · simp [factorialBlocksStream, changeGap, h, blockEq_refl]

theorem prefix_agreement_before (n m : ℕ) (h : m ≤ n) :
    prefixes (changeGap n) m = prefixes factorialBlocksStream m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixes, prefixes, ih (by omega)]
    simp [changeGap, factorialBlocksStream, show m ≠ n by omega]

theorem prefix_length_mono {k : ℕ} (u : Blocks k) {n m : ℕ} (h : n ≤ m) :
    (prefixes u n).length ≤ (prefixes u m).length := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    simp only [prefixes, List.length_append]
    exact ih.trans (Nat.le_add_right _ _)

theorem prefix_mark_stable {k : ℕ} (u : Blocks k) {n m j : ℕ} (h : n ≤ m)
    (hj : j < (prefixes u n).length) :
    wordMark (prefixes u m) j = wordMark (prefixes u n) j := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have he := prefix_length_mono u hm
    change wordMark (prefixes u m ++ u m) j = _
    unfold wordMark
    rw [List.getElem?_append_left (hj.trans_le he)]
    exact ih

theorem markedFactorialDifference (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, (fun _ => m) ∈ markedRelation factorialBlocksStream ∧
      (fun _ => m) ∉ markedRelation (changeGap n) := by
  let j := (prefixes factorialBlocksStream (n + 1)).length
  refine ⟨2 ^ j, ⟨j, ⟨n + 2, ?_⟩, rfl⟩, ?_⟩
  · have hge : (prefixes factorialBlocksStream (n + 1)).length ≤ j := le_rfl
    simp [wordMark, prefixes, List.getElem?_append_right, hge, j, factorialBlocksStream,
      gapBlock, markerLetter]
  rintro ⟨i, ⟨M, hM⟩, he⟩
  have he' : j = i := Nat.pow_right_injective (by decide : 2 ≤ 2) he
  subst i
  have hj : j = (prefixes (changeGap n) n).length + (n.factorial + 1) := by
    simp [j, prefixes, factorialBlocksStream, gapBlock, prefix_agreement_before n n le_rfl,
      Nat.add_comm]
  have hlt : n.factorial < (n + 1).factorial := by
    rw [Nat.factorial_succ]
    have hpos := Nat.factorial_pos n
    have hh := Nat.mul_le_mul_right n.factorial (show 2 ≤ n + 1 by omega)
    omega
  have hj' : j < (prefixes (changeGap n) (n + 1)).length := by
    simp [prefixes, changeGap, gapBlock, hj]
    omega
  have hfalse : wordMark (prefixes (changeGap n) (n + 1)) j = false := by
    have hge : (prefixes (changeGap n) n).length ≤ j := by omega
    rw [prefixes, wordMark, List.getElem?_append_right hge]
    have hj'' : j - (prefixes (changeGap n) n).length = n.factorial + 1 := by omega
    simp [hj'', changeGap, gapBlock, List.getElem?_replicate, hlt, markerLetter]
  have hP := prefix_mark_mono (changeGap n) (le_max_left M (n + 1)) hM
  rw [prefix_mark_stable (changeGap n) (le_max_right M (n + 1)) hj', hfalse] at hP
  cases hP

theorem factorialTheory_not_finite :
    ¬ ∃ T : Finset (expansionLanguage 1).Sentence, ∀ φ : (expansionLanguage 1).Sentence,
      (((↑T : (expansionLanguage 1).Theory) ∪ inductionTheory 1) ⊨ᵇ φ ↔
        φ ∈ expansionTheory (markedRelation factorialBlocksStream)) := by
  apply nonAxiomatizable
  intro T hT
  let r := T.sup (fun φ => formulaDepth (translateFormula φ))
  let n := max 1 (Fintype.card (BlockProfile 0 r))
  have he := changeGap_equiv r n (le_max_right _ _)
  obtain ⟨m, hm, hm'⟩ := markedFactorialDifference n (le_max_left _ _)
  refine ⟨markedRelation (changeGap n), m, ?_, hm, hm'⟩
  intro φ hφ
  exact (sentences_agree positiveFactorial (positiveChangeGap n) φ r
    (show formulaDepth (translateFormula φ) ≤ r from Finset.le_sup (f := fun ψ => formulaDepth (translateFormula ψ)) hφ) he).mp (hT φ hφ)

def periodicFactorialBlocks (n : ℕ) : Blocks 0 :=
  fun i => gapBlock (min i n)

theorem factorial_agrees_with_periodic (φ : (expansionLanguage 1).Sentence) (r n : ℕ)
    (hr : formulaDepth (translateFormula φ) ≤ r)
    (hn : Fintype.card (BlockProfile 0 r) ≤ n) :
    φ ∈ expansionTheory (markedRelation factorialBlocksStream) ↔
      φ ∈ expansionTheory (markedRelation (periodicFactorialBlocks n)) := by
  have hp : PositiveBlocks (periodicFactorialBlocks n) := by
    intro i
    simp [periodicFactorialBlocks, gapBlock]
  apply sentences_agree positiveFactorial hp φ r hr
  intro i
  by_cases hi : i ≤ n
  · simp [factorialBlocksStream, periodicFactorialBlocks, min_eq_left hi, blockEq_refl]
  · have hin := Nat.le_of_lt (Nat.lt_of_not_ge hi)
    have h := factorialBlocks (markerLetter false) hn hin
    simpa [factorialBlocksStream, periodicFactorialBlocks, gapBlock, min_eq_right hin] using
      blockEq_append (blockEq_refl (r := r) [markerLetter true]) (blockEq_symm h)

end OMA.Mo452326


namespace OMA.Mo452326

def regroup {k : ℕ} (u : Blocks k) (start : ℕ) : Blocks k
  | 0 => prefixes u start
  | i + 1 => u (start + i)

theorem prefixes_regroup {k : ℕ} (u : Blocks k) (start i : ℕ) :
    prefixes (regroup u start) (i + 1) = prefixes u (start + i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [prefixes, ih]; rfl

theorem prefixes_congr_lt {k : ℕ} {u v : Blocks k} {n : ℕ}
    (h : ∀ i < n, u i = v i) : prefixes u n = prefixes v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixes, prefixes, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem regroup_extends {k : ℕ} {u : Blocks k} {v : Blocks (k + 1)}
    (h : Extends u v) (start : ℕ) : Extends (regroup u start) (regroup v start) := by
  constructor
  · intro i
    cases i with
    | zero => exact prefix_forget h.1 start
    | succ i => exact h.1 _
  · obtain ⟨N, hN⟩ := h.2
    refine ⟨N + 1, fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i => exact hN _ (by omega)

theorem splitPrefix {k : ℕ} (u : Blocks k) (n : ℕ) (w : Word (k + 1))
    (h : forget w = prefixes u n) :
    ∃ v : Blocks (k + 1), (∀ i < n, forget (v i) = u i) ∧ prefixes v n = w := by
  induction n generalizing w with
  | zero =>
    have hh : w = [] := by
      have hh := congrArg List.length h
      simpa [forget, prefixes] using hh
    exact ⟨fun _ => [], fun i hi => False.elim (Nat.not_lt_zero _ hi), hh.symm⟩
  | succ n ih =>
    let l := (prefixes u n).length
    have h₁ : forget (w.take l) = prefixes u n := by
      simpa [forget, ← List.map_take, h, prefixes, List.take_append, l] using congrArg (List.take l) h
    have h₂ : forget (w.drop l) = u n := by
      simpa [forget, ← List.map_drop, h, prefixes, List.drop_append, l] using congrArg (List.drop l) h
    obtain ⟨v, hv, he⟩ := ih _ h₁
    let v' (i : ℕ) := if i = n then w.drop l else v i
    refine ⟨v', fun i hi => ?_, ?_⟩
    · by_cases hi' : i = n
      · subst i
        simpa [v'] using h₂
      · simpa [v', hi'] using hv i (by omega)
    · have hpre : prefixes v' n = prefixes v n :=
        prefixes_congr_lt (fun i hi => by simp [v', show i ≠ n by omega])
      rw [prefixes, hpre, he]
      simpa [v'] using List.take_append_drop l w

theorem regroup_unextend {k : ℕ} {u : Blocks k} {v : Blocks (k + 1)} {n : ℕ}
    (h : Extends (regroup u n) v) :
    ∃ w, Extends u w ∧ regroup w n = v := by
  obtain ⟨a, ha, he⟩ := splitPrefix u n (v 0) (h.1 0)
  let w (i : ℕ) := if i < n then a i else v (i - n + 1)
  have he' : regroup w n = v := by
    funext i
    cases i with
    | zero =>
      change prefixes w n = v 0
      rw [prefixes_congr_lt (v := a) (fun j hj => by simp [w, hj]), he]
    | succ i =>
      change w (n + i) = v (i + 1)
      simp [w]
  refine ⟨w, ⟨fun i => ?_, ?_⟩, he'⟩
  · by_cases hi : i < n
    · simpa [w, hi] using ha i hi
    · have hh := h.1 (i - n + 1)
      change forget (v (i - n + 1)) = u (n + (i - n)) at hh
      simpa [w, hi, show n + (i - n) = i by omega] using hh
  · obtain ⟨N, hN⟩ := h.2
    refine ⟨n + N, fun i hi => ?_⟩
    have hi' : ¬ i < n := by omega
    have hh := hN (i - n + 1) (by omega)
    change v (i - n + 1) = addZero (u (n + (i - n))) at hh
    simpa [w, hi', show n + (i - n) = i by omega] using hh

theorem realize_regroup {k : ℕ} (f : BlockFormula k) (u : Blocks k) (n : ℕ) :
    blockRealize f (regroup u n) ↔ blockRealize f u := by
  induction f with
  | atom δ s p =>
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N + n, fun i hi => ?_⟩
      have h := hN (i - n + 1) (by omega)
      rwa [prefixes_regroup, show n + (i - n) = i by omega] at h
    · rintro ⟨N, hN⟩
      refine ⟨N + 1, fun i hi => ?_⟩
      cases i with
      | zero => omega
      | succ i =>
        rw [prefixes_regroup]
        exact hN _ (by omega)
  | imp p q ihp ihq =>
    simp only [blockRealize, ihp, ihq]
  | all f ih =>
    constructor
    · intro h v hv
      exact (ih v).mp (h _ (regroup_extends hv n))
    · intro h v hv
      obtain ⟨w, hw, rfl⟩ := regroup_unextend hv
      exact (ih w).mpr (h w hw)

end OMA.Mo452326

namespace OMA.Mo452326

def eraseBlocks {k : ℕ} (u : Blocks k) (i j : ℕ) : Blocks k :=
  fun n => if n < i then u n else u (n + (j - i))

theorem eraseBlocks_prefix {k : ℕ} (u : Blocks k) (i j : ℕ) :
    prefixes (eraseBlocks u i j) i = prefixes u i :=
  prefixes_congr_lt (fun n hn => by simp [eraseBlocks, hn])

theorem eraseBlocks_tail {k : ℕ} (u : Blocks k) {i j : ℕ} (h : i ≤ j) (n : ℕ) :
    eraseBlocks u i j (i + n) = u (j + n) := by
  have he : i + n + (j - i) = j + n := by omega
  simp [eraseBlocks, Nat.not_lt_of_ge (Nat.le_add_right i n), he]

theorem eraseBlocks_preserves {k r : ℕ} (f : BlockFormula k) (hr : formulaDepth f ≤ r)
    {u : Blocks k} {i j : ℕ} (hij : i ≤ j)
    (he : BlockEq r (prefixes u i) (prefixes u j)) :
    blockRealize f (eraseBlocks u i j) ↔ blockRealize f u := by
  rw [← realize_regroup f (eraseBlocks u i j) i, ← realize_regroup f u j]
  apply blockRealize_congr f hr
  intro n
  cases n with
  | zero =>
    change BlockEq r (prefixes (eraseBlocks u i j) i) (prefixes u j)
    rwa [eraseBlocks_prefix]
  | succ n =>
    change BlockEq r (eraseBlocks u i j (i + n)) (u (j + n))
    rw [eraseBlocks_tail u hij]
    exact blockEq_refl _

def TailConstant {k : ℕ} (u : Blocks k) (N : ℕ) : Prop :=
  ∀ n ≥ N, u n = u N

-- A constant tail lets repeated prefix profiles shorten a quantifier witness.
theorem boundedExtensions {k : ℕ} (f : BlockFormula (k + 1)) (u : Blocks k) (N : ℕ)
    (hN : TailConstant u N) :
    let M := N + Fintype.card (BlockProfile (k + 1) (formulaDepth f))
    (∃ v, Extends u v ∧ blockRealize f v) ↔
      ∃ v, (∀ n, forget (v n) = u n) ∧ (∀ n ≥ M, v n = addZero (u n)) ∧ blockRealize f v := by
  let c := Fintype.card (BlockProfile (k + 1) (formulaDepth f))
  let M := N + c
  change _ ↔ ∃ v, (∀ n, forget (v n) = u n) ∧
    (∀ n ≥ M, v n = addZero (u n)) ∧ blockRealize f v
  constructor
  · have help (m : ℕ) (v : Blocks (k + 1)) (hv : ∀ n, forget (v n) = u n)
        (hm : ∀ n ≥ m, v n = addZero (u n)) (ht : blockRealize f v) :
        ∃ v, (∀ n, forget (v n) = u n) ∧
          (∀ n ≥ M, v n = addZero (u n)) ∧ blockRealize f v := by
      induction m using Nat.strong_induction_on generalizing v with
      | h m ih =>
        by_cases h : m ≤ M
        · exact ⟨v, hv, fun n hn => hm n (h.trans hn), ht⟩
        let g (i : Fin (c + 1)) := profile (k + 1) (formulaDepth f) (prefixes v (N + i.val))
        have hninj : ¬ Function.Injective g := by
          intro hg
          have hg' := Fintype.card_le_of_injective g hg
          simp [c] at hg'
        classical
        rw [Function.Injective] at hninj
        push Not at hninj
        obtain ⟨i, j, heq, hij⟩ := hninj
        have hex : ∃ a b : Fin (c + 1), a.val < b.val ∧ g a = g b := by
          have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
          rcases lt_or_gt_of_ne hne with hl | hl
          · exact ⟨i, j, hl, heq⟩
          · exact ⟨j, i, hl, heq.symm⟩
        obtain ⟨i, j, hl, heq⟩ := hex
        let a := N + i.val
        let b := N + j.val
        have hab : a < b := by dsimp [a, b]; omega
        have hb : b ≤ M := by have := j.isLt; dsimp [b, M]; omega
        have ha : N ≤ a := by dsimp [a]; omega
        let v' := eraseBlocks v a b
        refine ih (m - (b - a)) (by omega) v' ?_ ?_ ?_
        · intro n
          by_cases hn : n < a
          · simpa [v', eraseBlocks, hn] using hv n
          · have hes : u (n + (b - a)) = u n :=
              (hN _ (by omega)).trans (hN _ (by omega)).symm
            simpa [v', eraseBlocks, hn, hes] using hv (n + (b - a))
        · intro n hn
          have hna : ¬ n < a := by omega
          have hes : u (n + (b - a)) = u n :=
            (hN _ (by omega)).trans (hN _ (by omega)).symm
          simpa [v', eraseBlocks, hna, hes] using hm (n + (b - a)) (by omega)
        · exact (eraseBlocks_preserves f le_rfl hab.le heq).mpr ht
    rintro ⟨v, ⟨hv, m, hm⟩, ht⟩
    exact help m v hv hm ht
  · rintro ⟨v, hv, hm, ht⟩
    exact ⟨v, ⟨hv, M, hm⟩, ht⟩

end OMA.Mo452326

namespace OMA.Mo452326

def profileBound (k : ℕ) : ℕ → ℕ
  | 0 => 27 ^ (27 ^ (2 * 2 ^ k))
  | r + 1 => profileBound k r * profileBound (k + 1) r * 2 ^ profileBound (k + 1) r

theorem profileBound_eq (k r : ℕ) :
    Fintype.card (BlockProfile k r) = profileBound k r := by
  induction r generalizing k with
  | zero =>
    classical
    unfold BlockProfile profileBound
    simp [Fintype.card_fun, Fintype.card_prod, Nat.pow_succ, Nat.mul_comm]
  | succ r ih =>
    classical
    letI := profileFintype k r
    letI := profileFintype (k + 1) r
    change Fintype.card (BlockProfile k r × BlockProfile (k + 1) r × Set (BlockProfile (k + 1) r)) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_set, ih, ih]
    simp only [profileBound, Nat.mul_assoc]

end OMA.Mo452326

namespace OMA.Mo452326

abbrev UnaryLanguage := expansionLanguage 1
abbrev CodeTerm (k : ℕ) := UnaryLanguage.Term (Empty ⊕ Fin k)
abbrev CodeFormula (k : ℕ) := UnaryLanguage.BoundedFormula Empty k

def rawVar (i : ℕ) : ℕ :=
  Encodable.encode (Sum.inl (Encodable.encode (Sum.inr i : ℕ ⊕ ℕ)) : ℕ ⊕ ℕ)
def rawPlus : ℕ := Encodable.encode (Sum.inr (Nat.pair 2 0) : ℕ ⊕ ℕ)
def rawTermNode (k : ℕ) (xs : List ℕ) : ℕ :=
  Encodable.encode (Sum.inl (Nat.pair k (Encodable.encode xs)) : ℕ ⊕ (ℕ ⊕ ℕ))
def rawSymbol : ℕ :=
  Encodable.encode (Sum.inr (Sum.inl (Nat.pair 1 0)) : ℕ ⊕ (ℕ ⊕ ℕ))
def rawLogic (n : ℕ) : ℕ := Encodable.encode (Sum.inr (Sum.inr n) : ℕ ⊕ (ℕ ⊕ ℕ))

theorem encode_map_encode {α : Type} [Encodable α] (l : List α) :
    Encodable.encode (l.map Encodable.encode) = Encodable.encode l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, Encodable.encode_list_cons, ih]; rfl

def rawTerm {k : ℕ} (t : CodeTerm k) : List ℕ :=
  letI : Encodable (Σ j, UnaryLanguage.Functions j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 2 }))
  t.listEncode.map Encodable.encode

def rawFormula {k : ℕ} (φ : CodeFormula k) : List ℕ :=
  letI : Encodable (Σ j, UnaryLanguage.Functions j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 2 }))
  letI : Encodable (Σ j, UnaryLanguage.Relations j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 1 }))
  φ.listEncode.map Encodable.encode

theorem rawTerm_var {k : ℕ} (i : Fin k) :
    rawTerm (.var (.inr i) : CodeTerm k) = [rawVar i.val] := rfl

theorem rawTerm_add {k : ℕ} (s t : CodeTerm k) :
    rawTerm (addTerm s t) = rawPlus :: (rawTerm s ++ rawTerm t) := by
  unfold rawTerm addTerm
  letI : Encodable (Σ j, UnaryLanguage.Functions j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 2 }))
  have h : (Language.Term.func (L := UnaryLanguage) ⟨(), rfl⟩ ![s, t]).listEncode =
      Sum.inr ⟨2, ⟨(), rfl⟩⟩ :: (s.listEncode ++ t.listEncode) := by
    erw [Language.Term.listEncode.eq_2]
    have hfin : List.finRange 2 = [0, 1] := by decide
    simp [hfin, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, List.map_cons, List.map_append]
  rfl

theorem rawFormula_false (k : ℕ) :
    rawFormula (Language.BoundedFormula.falsum : CodeFormula k) = [rawLogic (k + 2)] := rfl

theorem rawFormula_equal {k : ℕ} (s t : CodeTerm k) :
    rawFormula (.equal s t) = [rawTermNode k (rawTerm s), rawTermNode k (rawTerm t)] := by
  letI : Encodable (Σ j, UnaryLanguage.Functions j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 2 }))
  letI : Encodable (Σ j, UnaryLanguage.Relations j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 1 }))
  unfold rawFormula rawTermNode rawTerm
  rw [encode_map_encode, encode_map_encode]
  rfl

theorem rawFormula_rel {k : ℕ} (t : Fin 1 → CodeTerm k) :
    rawFormula (.rel (l := 1) ⟨(), rfl⟩ t) =
      [rawSymbol, rawLogic k, rawTermNode k (rawTerm (t 0))] := by
  letI : Encodable (Σ j, UnaryLanguage.Functions j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 2 }))
  letI : Encodable (Σ j, UnaryLanguage.Relations j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 1 }))
  unfold rawFormula rawTermNode rawTerm
  rw [encode_map_encode]
  rfl

theorem rawFormula_imp {k : ℕ} (φ ψ : CodeFormula k) :
    rawFormula (.imp φ ψ) = rawLogic 0 :: (rawFormula φ ++ rawFormula ψ) := by
  letI : Encodable (Σ j, UnaryLanguage.Functions j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 2 }))
  letI : Encodable (Σ j, UnaryLanguage.Relations j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 1 }))
  unfold rawFormula
  change List.map Encodable.encode (Sum.inr (Sum.inr 0) :: (φ.listEncode ++ ψ.listEncode)) = _
  simp only [List.map_cons, List.map_append]
  rfl

theorem rawFormula_all {k : ℕ} (φ : CodeFormula (k + 1)) :
    rawFormula (.all φ : CodeFormula k) = rawLogic 1 :: rawFormula φ := rfl

theorem rawFormula_sentence (φ : CodeFormula 0) :
    Encodable.encode (rawFormula φ) = sentenceCode φ := by
  letI : Encodable (Σ j, UnaryLanguage.Functions j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 2 }))
  letI : Encodable (Σ j, UnaryLanguage.Relations j) :=
    inferInstanceAs (Encodable (Σ j : ℕ, { _symbol : Unit // j = 1 }))
  unfold rawFormula sentenceCode
  exact encode_map_encode _

def codeWeight (l : List ℕ) : ℕ := (l.map Nat.succ).sum

theorem codeWeight_append (a b : List ℕ) : codeWeight (a ++ b) = codeWeight a + codeWeight b := by
  simp [codeWeight, List.sum_append]

theorem codeWeight_cons (a : ℕ) (b : List ℕ) : codeWeight (a :: b) = a + 1 + codeWeight b := rfl

theorem length_le_codeWeight (l : List ℕ) : l.length ≤ codeWeight l := by
  induction l with
  | nil => decide
  | cons a l ih => rw [codeWeight_cons]; simp only [List.length_cons]; omega

theorem pair_ge_add (a b : ℕ) : a + b ≤ Nat.pair a b := by
  unfold Nat.pair
  split
  · have hb := Nat.le_mul_self b
    omega
  · omega

theorem codeWeight_le_encode (l : List ℕ) : codeWeight l ≤ Encodable.encode l := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [codeWeight_cons, Encodable.encode_list_cons]
    have h := pair_ge_add a (Encodable.encode l)
    change a + 1 + codeWeight l ≤ (Nat.pair a (Encodable.encode l)).succ
    omega

theorem termNode_ge_code (k : ℕ) (l : List ℕ) :
    Encodable.encode l ≤ rawTermNode k l := by
  have hh := Nat.right_le_pair k (Encodable.encode l)
  change Encodable.encode l ≤ 2 * Nat.pair k (Encodable.encode l)
  omega

theorem termGraph_depth {k j : ℕ} (t : CodeTerm k) (f : Fin k → Fin j) (z : Fin j) :
    formulaDepth (termGraph t f z) ≤ 2 * (rawTerm t).length := by
  induction t generalizing j with
  | var i =>
    cases i with
    | inl e => exact e.elim
    | inr i => exact Nat.zero_le _
  | func g ts ih =>
    rcases g with ⟨⟨⟩, rfl⟩
    have hh : ts = ![ts 0, ts 1] := by
      funext i
      fin_cases i <;> rfl
    conv_rhs => rw [hh]
    have hterm : .func (L := UnaryLanguage) (⟨(), rfl⟩ : UnaryLanguage.Functions 2)
        ![ts 0, ts 1] = addTerm (ts 0) (ts 1) := rfl
    rw [hterm, rawTerm_add]
    have h0 := ih 0 (fun i => (f i).castSucc.castSucc) (Fin.last j).castSucc
    have h1 := ih 1 (fun i => (f i).castSucc.castSucc) (Fin.last (j + 1))
    simp only [termGraph, formulaDepth, blockExists, blockNot, blockAnd, blockFalse,
      Nat.max_zero, List.length_cons, List.length_append, max_le_iff] at *
    omega

theorem translate_depth {k : ℕ} (φ : CodeFormula k) :
    formulaDepth (translateFormula φ) ≤ 2 * codeWeight (rawFormula φ) := by
  induction φ with
  | falsum => exact Nat.zero_le _
  | @equal k s t =>
    rw [rawFormula_equal]
    have hs := (length_le_codeWeight (rawTerm s)).trans
      ((codeWeight_le_encode _).trans (termNode_ge_code k _))
    have ht := (length_le_codeWeight (rawTerm t)).trans
      ((codeWeight_le_encode _).trans (termNode_ge_code k _))
    have h0 := termGraph_depth s (fun i => i.castSucc.castSucc) (Fin.last k).castSucc
    have h1 := termGraph_depth t (fun i => i.castSucc.castSucc) (Fin.last (k + 1))
    simp only [translateFormula, graphEqual, formulaDepth, blockExists, blockNot, blockAnd,
      blockFalse, Nat.max_zero, codeWeight_cons, show codeWeight [] = 0 from rfl] at *
    omega
  | @rel k l R ts =>
    rcases R with ⟨⟨⟩, rfl⟩
    rw [rawFormula_rel]
    have h := (length_le_codeWeight (rawTerm (ts 0))).trans
      ((codeWeight_le_encode _).trans (termNode_ge_code k _))
    have h0 := termGraph_depth (ts 0) Fin.castSucc (Fin.last _)
    simp only [translateFormula, graphMarked, formulaDepth, blockExists, blockNot, blockAnd,
      blockFalse, Nat.max_zero, codeWeight_cons, show codeWeight [] = 0 from rfl] at *
    omega
  | imp p q ihp ihq =>
    rw [rawFormula_imp, codeWeight_cons, codeWeight_append]
    change max _ _ ≤ _
    omega
  | all p ih =>
    rw [rawFormula_all, codeWeight_cons]
    change formulaDepth (translateFormula p) + 1 ≤ _
    omega

end OMA.Mo452326

namespace OMA.Mo452326

def largeProfile (n : ℕ) : ℕ → ℕ
  | 0 => 27 ^ (27 ^ (2 * 2 ^ n))
  | r + 1 => let a := largeProfile n r; a * a * 2 ^ a

theorem profile_le_large (k r n : ℕ) (h : k + r ≤ n) :
    Fintype.card (BlockProfile k r) ≤ largeProfile n r := by
  rw [profileBound_eq]
  induction r generalizing k with
  | zero =>
    simp only [profileBound, largeProfile]
    gcongr <;> omega
  | succ r ih =>
    simp only [profileBound, largeProfile]
    have h₀ := ih k (by omega)
    have h₁ := ih (k + 1) (by omega)
    gcongr <;> omega

theorem largeProfile_mono (n : ℕ) : Monotone (largeProfile n) := by
  have hp (r : ℕ) : 1 ≤ largeProfile n r := by
    induction r with
    | zero =>
      simp only [largeProfile]
      have h : 0 < 27 ^ 27 ^ (2 * 2 ^ n) := by positivity
      omega
    | succ r ih =>
      have h := Nat.two_pow_pos (largeProfile n r)
      simp only [largeProfile]
      exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos ih ih) h)
  apply monotone_nat_of_le_succ
  intro r
  simp only [largeProfile]
  exact (Nat.le_mul_of_pos_right _ (hp r)).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

def resourceBound (D : ℕ) : ℕ := max 1 (largeProfile (3 * D + 1) (2 * D))

theorem resourceBound_le (D k r : ℕ) (hk : k + r ≤ 3 * D + 1) (hr : r ≤ 2 * D) :
    Fintype.card (BlockProfile k r) ≤ resourceBound D :=
  (profile_le_large k r _ hk).trans ((largeProfile_mono _ hr).trans (le_max_right _ _))

def horizon (B : ℕ) : ℕ → ℕ
  | 0 => B
  | k + 1 => (horizon B k + B) * (B.factorial + 1)

theorem horizon_le_succ (B k : ℕ) : horizon B k ≤ horizon B (k + 1) := by
  simp only [horizon]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

-- This evaluator only quantifies over the finite ranges provided by the profile bound.
def boundedRealize (B : ℕ) : {k : ℕ} → CodeFormula k → (Fin k → ℕ) → Prop
  | _, .falsum, _ => False
  | _, .equal s t, x =>
    letI := natExpansion (markedRelation (periodicFactorialBlocks B))
    s.realize (Sum.elim Empty.elim x) = t.realize (Sum.elim Empty.elim x)
  | _, .rel R ts, x =>
    letI := natExpansion (markedRelation (periodicFactorialBlocks B))
    Language.Structure.RelMap R (fun i => (ts i).realize (Sum.elim Empty.elim x))
  | _, .imp p q, x => boundedRealize B p x → boundedRealize B q x
  | k, .all p, x => ∀ y < 2 ^ horizon B (k + 1), boundedRealize B p (Fin.snoc x y)

theorem lastValue_stable {k : ℕ} {u : Blocks k} {v : Blocks (k + 1)} {M : ℕ}
    (h : ∀ n ≥ M, v n = addZero (u n)) {n : ℕ} (hn : M ≤ n) :
    wordValue (prefixes v n) (Fin.last k) = wordValue (prefixes v M) (Fin.last k) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [prefixes, wordValue_append, h n hn, wordValue_addZero, Nat.mul_zero, Nat.add_zero, ih]

theorem representExtend_with_horizon {k : ℕ} {u : Blocks k} {x : Fin k → ℕ}
    (hp : PositiveBlocks u) (hx : Represents u x) (y L : ℕ) (hy : y < 2 ^ L) :
    ∃ v, Extends u v ∧ (∀ n ≥ L, v n = addZero (u n)) ∧ Represents v (Fin.snoc x y) := by
  let v (n : ℕ) := wordDecorate (y / 2 ^ (prefixes u n).length) (u n)
  have hf (n : ℕ) : forget (v n) = u n := wordDecorate_forget _ _
  have hb (n : ℕ) (hn : L ≤ n) : y < 2 ^ (prefixes u n).length :=
    hy.trans_le (Nat.pow_le_pow_right (by decide) (hn.trans (prefix_length_lower hp n)))
  have ht (n : ℕ) (hn : L ≤ n) : v n = addZero (u n) := by
    simp [v, Nat.div_eq_of_lt (hb n hn), wordDecorate_zero]
  have he (n : ℕ) : prefixes v n = wordDecorate y (prefixes u n) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [prefixes, ih, wordDecorate_append, v]
  obtain ⟨N, hN⟩ := hx
  refine ⟨v, ⟨hf, L, ht⟩, ht, max N L, fun n hn i => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, he, wordDecorate_value,
      Nat.mod_eq_of_lt (hb n (le_trans (le_max_right _ _) hn))]
  · rw [Fin.snoc_castSucc, ← wordValue_forget, prefix_forget hf,
      hN n (le_trans (le_max_left _ _) hn)]

theorem tailConst_le {k : ℕ} {u : Blocks k} {N M : ℕ}
    (h : TailConstant u N) (hnm : N ≤ M) : TailConstant u M :=
  fun i hi => (h i (hnm.trans hi)).trans (h M hnm).symm

theorem boundedRealize_correct (D : ℕ) {k : ℕ} (p : CodeFormula k)
    (hsize : k + codeWeight (rawFormula p) ≤ D) {u : Blocks k} {x : Fin k → ℕ}
    (hp : PositiveBlocks u) (hx : Represents u x)
    (hm : markedRelation u = markedRelation (periodicFactorialBlocks (resourceBound D)))
    (hw : ∀ n, (u n).length ≤ (resourceBound D).factorial + 1)
    (ht : TailConstant u (horizon (resourceBound D) k)) :
    letI := natExpansion (markedRelation (periodicFactorialBlocks (resourceBound D)))
    boundedRealize (resourceBound D) p x ↔ p.Realize Empty.elim x := by
  let B := resourceBound D
  induction p with
  | falsum => rfl
  | equal s t => rfl
  | rel R ts => rfl
  | imp p q ihp ihq =>
    rw [rawFormula_imp, codeWeight_cons, codeWeight_append] at hsize
    change (boundedRealize B p x → boundedRealize B q x) ↔ _
    exact imp_congr (ihp (by omega) hp hx hm hw ht) (ihq (by omega) hp hx hm hw ht)
  | @all k p ih =>
    rw [rawFormula_all, codeWeight_cons] at hsize
    letI := natExpansion (markedRelation (periodicFactorialBlocks B))
    change (∀ y < 2 ^ horizon B (k + 1), boundedRealize B p (Fin.snoc x y)) ↔
      ∀ y, p.Realize Empty.elim (Fin.snoc x y)
    have hsub : (k + 1) + codeWeight (rawFormula p) ≤ D := by omega
    have hh (y : ℕ) (hy : y < 2 ^ horizon B (k + 1)) :
        boundedRealize B p (Fin.snoc x y) ↔ p.Realize Empty.elim (Fin.snoc x y) := by
      obtain ⟨v, hv, hzero, hre⟩ := representExtend_with_horizon hp hx y _ hy
      have hw' (n : ℕ) : (v n).length ≤ B.factorial + 1 := by
        have hlen := congrArg List.length (hv.1 n)
        simp only [forget, List.length_map] at hlen
        exact hlen.le.trans (hw n)
      have ht' : TailConstant v (horizon B (k + 1)) := by
        intro n hn
        rw [hzero n hn, hzero _ le_rfl, tailConst_le ht (horizon_le_succ B k) n hn]
      exact ih hsub (extends_positive hv hp) hre ((extension_relation hv).trans hm) hw' ht'
    constructor
    · intro h
      by_contra! hfail
      obtain ⟨y, hy⟩ := hfail
      obtain ⟨v, hv, hre⟩ := canRepresentExtend hp hx y
      have hf := translateFormula_correct p (extends_positive hv hp) hre
      rw [extension_relation hv, hm] at hf
      have hneg : blockRealize (blockNot (translateFormula p)) v :=
        (realizeNot _ _).mpr (fun H => hy (hf.mp H))
      obtain ⟨w, hwf, hwz, hwt⟩ := (boundedExtensions _ u _ ht).mp ⟨v, hv, hneg⟩
      let r := formulaDepth (blockNot (translateFormula p))
      let M := horizon B k + Fintype.card (BlockProfile (k + 1) r)
      have hwExt : Extends u w := ⟨hwf, M, hwz⟩
      obtain ⟨z, hz⟩ := representsExtend hx hwExt
      obtain ⟨Z, hZ⟩ := hz
      have hzv : z = wordValue (prefixes w M) (Fin.last k) := by
        rw [← lastValue_stable hwz (le_max_left M Z),
          hZ _ (le_max_right M Z) (Fin.last k), Fin.snoc_last]
      have hwidth (n : ℕ) : (prefixes u n).length ≤ n * (B.factorial + 1) := by
        induction n with
        | zero => simp [prefixes]
        | succ n ih =>
          simp only [prefixes, List.length_append, Nat.succ_mul]
          exact Nat.add_le_add ih (hw n)
      have hM : M ≤ horizon B k + B := by
        have hr : r ≤ 2 * codeWeight (rawFormula p) := by
          simpa [r, blockNot, blockFalse, formulaDepth] using translate_depth p
        exact Nat.add_le_add_left (resourceBound_le D (k + 1) r (by omega) (by omega)) _
      have hlen := congrArg List.length (prefix_forget hwf M)
      simp only [forget, List.length_map] at hlen
      have hzlt : z < 2 ^ horizon B (k + 1) := by
        rw [hzv]
        refine (wordValue_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) ?_)
        rw [hlen]
        exact (hwidth M).trans (Nat.mul_le_mul_right _ hM)
      have hf' := translateFormula_correct p (extends_positive hwExt hp) ⟨Z, hZ⟩
      rw [extension_relation hwExt, hm] at hf'
      exact (realizeNot _ _).mp hwt (hf'.mpr ((hh z hzlt).mp (h z hzlt)))
    · intro h y hy
      exact (hh y hy).mpr (h y)

theorem periodic_bounded (D : ℕ) (φ : CodeFormula 0)
    (hsize : codeWeight (rawFormula φ) ≤ D) :
    boundedRealize (resourceBound D) φ (fun i => i.elim0) ↔
      φ ∈ expansionTheory (markedRelation (periodicFactorialBlocks (resourceBound D))) := by
  let B := resourceBound D
  let u := periodicFactorialBlocks B
  have hp : PositiveBlocks u := fun n => by simp [u, periodicFactorialBlocks, gapBlock]
  have hr : Represents u (fun i : Fin 0 => i.elim0) := ⟨0, fun _ _ i => i.elim0⟩
  have hw (n : ℕ) : (u n).length ≤ B.factorial + 1 := by
    simpa [u, periodicFactorialBlocks, gapBlock] using Nat.factorial_le (min_le_right n B)
  have ht : TailConstant u (horizon B 0) := by
    intro n hn
    change n ≥ B at hn
    simp [u, periodicFactorialBlocks, horizon, min_eq_right hn]
  have h := boundedRealize_correct D φ (by omega) hp hr rfl hw ht
  letI := natExpansion (markedRelation u)
  rw [show expansionTheory (markedRelation u) = UnaryLanguage.completeTheory ℕ by rfl,
    Language.mem_completeTheory]
  exact h.trans (Iff.of_eq (by
    unfold Language.Sentence.Realize Language.Formula.Realize
    congr 1 <;> apply Subsingleton.elim))

end OMA.Mo452326

namespace OMA.Mo452326

abbrev Environment := List ℕ
abbrev TermData := List ℕ × List ℕ
abbrev FormulaData := ℕ × List ℕ × List Environment

def lookup (e : Environment) (i : ℕ) : ℕ := e[i]?.getD 0

def evalData (e : Environment) (t : TermData) : ℕ := (t.2.map (lookup e)).sum

def addData (s t : TermData) : TermData := (rawPlus :: s.1 ++ t.1, s.2 ++ t.2)

-- Enumerating typed syntax also handles inputs that are not valid sentence codes.
def termEntries (k : ℕ) : ℕ → List TermData
  | 0 => []
  | n + 1 => ((List.range k).map fun i => ([rawVar i], [i])) ++
      ((termEntries k n).flatMap fun s => (termEntries k n).map (addData s))

def TermMatch {k : ℕ} (a : TermData) (t : CodeTerm k) : Prop :=
  a.1 = rawTerm t ∧ ∀ (A : Set (Fin 1 → ℕ)) (e : Environment),
    letI := natExpansion A
    evalData e a = t.realize (Sum.elim Empty.elim (fun i => lookup e i.val))

theorem termMatch_var {k : ℕ} (i : Fin k) :
    TermMatch ([rawVar i.val], [i.val]) (.var (.inr i)) := by
  refine ⟨rfl, fun A e => ?_⟩
  simp [evalData, Language.Term.realize_var]

theorem termMatch_add {k : ℕ} {a b : TermData} {s t : CodeTerm k}
    (hs : TermMatch a s) (ht : TermMatch b t) : TermMatch (addData a b) (addTerm s t) := by
  refine ⟨by simp [addData, rawTerm_add, hs.1, ht.1], fun A e => ?_⟩
  rw [realizeAdd A, ← hs.2 A e, ← ht.2 A e]
  simp [addData, evalData, List.sum_append]

theorem termEntries_sound {k n : ℕ} {a : TermData} (ha : a ∈ termEntries k n) :
    ∃ t : CodeTerm k, TermMatch a t := by
  induction n generalizing a with
  | zero => simp [termEntries] at ha
  | succ n ih =>
    simp only [termEntries, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha
    rcases ha with ⟨i, hi, rfl⟩ | ⟨s, hs, t, ht, rfl⟩
    · exact ⟨.var (.inr ⟨i, hi⟩), termMatch_var ⟨i, hi⟩⟩
    · obtain ⟨s', hs'⟩ := ih hs
      obtain ⟨t', ht'⟩ := ih ht
      exact ⟨addTerm s' t', termMatch_add hs' ht'⟩

theorem termEntries_complete {k : ℕ} (t : CodeTerm k) {n : ℕ} (hn : (rawTerm t).length ≤ n) :
    ∃ a ∈ termEntries k n, TermMatch a t := by
  induction t generalizing n with
  | var i =>
    rcases i with e | i
    · exact e.elim
    · cases n with
      | zero => simp [rawTerm_var] at hn
      | succ n =>
        refine ⟨([rawVar i.val], [i.val]), ?_, termMatch_var i⟩
        simp only [termEntries, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨i.val, i.isLt, rfl⟩
  | func g ts ih =>
    rcases g with ⟨⟨⟩, rfl⟩
    have hh : ts = ![ts 0, ts 1] := by
      funext i
      fin_cases i <;> rfl
    have ht : (Language.Term.func (L := UnaryLanguage) ⟨(), rfl⟩ ts : CodeTerm k) =
        addTerm (ts 0) (ts 1) := by
      unfold addTerm
      exact congrArg (Language.Term.func (L := UnaryLanguage) ⟨(), rfl⟩) hh
    rw [ht, rawTerm_add] at hn
    simp only [List.length_cons, List.length_append] at hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, ha, ha'⟩ := ih 0 (n := n) (by omega)
      obtain ⟨b, hb, hb'⟩ := ih 1 (n := n) (by omega)
      refine ⟨addData a b, ?_, ?_⟩
      · simp only [termEntries, List.mem_append, List.mem_flatMap, List.mem_map]
        exact Or.inr ⟨a, ha, b, hb, rfl⟩
      · rw [ht]
        exact termMatch_add ha' hb'

def environments (B : ℕ) : ℕ → List Environment
  | 0 => [([] : Environment)]
  | k + 1 => (environments B k).flatMap fun e =>
      (List.range (2 ^ horizon B (k + 1))).map fun y => e ++ [y]

theorem environmentLength {B k : ℕ} {e : Environment} (he : e ∈ environments B k) :
    e.length = k := by
  induction k generalizing e with
  | zero => simpa [environments] using he
  | succ k ih =>
    simp only [environments, List.mem_flatMap, List.mem_map, List.mem_range] at he
    obtain ⟨f, hf, y, hy, rfl⟩ := he
    simp [ih hf]

theorem lookup_snoc {k : ℕ} {e : Environment} (he : e.length = k) (y : ℕ) :
    (fun i : Fin (k + 1) => lookup (e ++ [y]) i.val) =
      Fin.snoc (fun i : Fin k => lookup e i.val) y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    change lookup (e ++ [y]) k = y
    simp [lookup, List.getElem?_append_right (by omega : e.length ≤ k), he]
  · rw [Fin.snoc_castSucc]
    change lookup (e ++ [y]) _ = lookup e _
    simp [lookup, List.getElem?_append_left (by simpa [he] using j.isLt : j.val < e.length)]

def markerOffset (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => markerOffset B i + (min i B).factorial + 1

theorem markerOffset_length (B i : ℕ) :
    markerOffset B i = (prefixes (periodicFactorialBlocks B) i).length := by
  induction i with
  | zero => rfl
  | succ i ih => simp [markerOffset, prefixes, periodicFactorialBlocks, gapBlock, ih, Nat.add_assoc]

theorem periodicMark_iff (B j : ℕ) :
    blockMark (periodicFactorialBlocks B) j ↔ ∃ i, j = markerOffset B i := by
  let u := periodicFactorialBlocks B
  have hblock (i z : ℕ) : wordMark (u i) z = true ↔ z = 0 := by
    cases z with
    | zero => simp [u, periodicFactorialBlocks, gapBlock, wordMark, markerLetter]
    | succ z =>
      simp [u, periodicFactorialBlocks, gapBlock, wordMark, List.getElem?_replicate, markerLetter]
      split <;> rfl
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => simp [prefixes, wordMark] at hn
    | succ n ih =>
      change wordMark (prefixes u n ++ u n) j = true at hn
      by_cases hj : j < (prefixes u n).length
      · unfold wordMark at hn
        rw [List.getElem?_append_left hj] at hn
        exact ih hn
      · unfold wordMark at hn
        rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at hn
        change wordMark (u n) (j - (prefixes u n).length) = true at hn
        have hzero := (hblock n _).mp hn
        refine ⟨n, ?_⟩
        rw [markerOffset_length]
        change j = (prefixes u n).length
        omega
  · rintro ⟨i, rfl⟩
    refine ⟨i + 1, ?_⟩
    rw [markerOffset_length]
    change wordMark (prefixes u i ++ u i) (prefixes u i).length = true
    unfold wordMark
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    exact (hblock i 0).mpr rfl

def markData (B x : ℕ) : Bool :=
  (List.range (x + 1)).any fun i => 2 ^ markerOffset B i == x

theorem markData_correct (B x : ℕ) :
    markData B x = true ↔ (fun _ => x) ∈ markedRelation (periodicFactorialBlocks B) := by
  simp only [markData, List.any_eq_true, beq_iff_eq, List.mem_range]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨markerOffset B i, (periodicMark_iff B _).mpr ⟨i, rfl⟩, hi.symm⟩
  · rintro ⟨j, hj, he⟩
    obtain ⟨i, rfl⟩ := (periodicMark_iff B j).mp hj
    have hpos : PositiveBlocks (periodicFactorialBlocks B) := fun n => by simp [periodicFactorialBlocks, gapBlock]
    have hi := prefix_length_lower hpos i
    rw [← markerOffset_length] at hi
    have : markerOffset B i < 2 ^ markerOffset B i := Nat.lt_two_pow_self
    change x = 2 ^ markerOffset B i at he
    exact ⟨i, by omega, he.symm⟩

def falseData (k : ℕ) : FormulaData := (k, [rawLogic (k + 2)], [])

def equalData (B k : ℕ) (s t : TermData) : FormulaData :=
  (k, [rawTermNode k s.1, rawTermNode k t.1],
    (environments B k).filter (fun e => evalData e s == evalData e t))

def relData (B k : ℕ) (t : TermData) : FormulaData :=
  (k, [rawSymbol, rawLogic k, rawTermNode k t.1],
    (environments B k).filter (fun e => markData B (evalData e t)))

def impData (B : ℕ) (a b : FormulaData) : FormulaData :=
  (a.1, rawLogic 0 :: a.2.1 ++ b.2.1,
    (environments B a.1).filter (fun e => !(a.2.2.contains e) || b.2.2.contains e))

def allData (B : ℕ) (a : FormulaData) : FormulaData :=
  (a.1 - 1, rawLogic 1 :: a.2.1, (environments B (a.1 - 1)).filter (fun e =>
    (List.range (2 ^ horizon B a.1)).all (fun y => a.2.2.contains (e ++ [y]))))

def baseEntries (B D : ℕ) : List FormulaData :=
  (List.range (D + 1)).flatMap fun k =>
    falseData k ::
    (((termEntries k D).map (relData B k)) ++
    ((termEntries k D).flatMap fun s => (termEntries k D).map (equalData B k s)))

def formulaEntries (B D : ℕ) : ℕ → List FormulaData
  | 0 => []
  | n + 1 =>
    let f := formulaEntries B D n
    baseEntries B D ++
      (f.flatMap fun a => ((f.filter fun b => a.1 == b.1).map (impData B a))) ++
      ((f.filter fun a => a.1 != 0).map (allData B))

def FormulaMatch (B : ℕ) {k : ℕ} (a : FormulaData) (p : CodeFormula k) : Prop :=
  a.1 = k ∧ a.2.1 = rawFormula p ∧ ∀ e ∈ environments B k,
    e ∈ a.2.2 ↔ boundedRealize B p (fun i => lookup e i.val)

theorem falseData_match (B k : ℕ) : FormulaMatch B (falseData k) (Language.BoundedFormula.falsum : CodeFormula k) :=
  ⟨rfl, (rawFormula_false k).symm, fun _ _ => by simp [falseData, boundedRealize]⟩

theorem equalData_match (B : ℕ) {k : ℕ} {a b : TermData} {s t : CodeTerm k}
    (hs : TermMatch a s) (ht : TermMatch b t) :
    FormulaMatch B (equalData B k a b) (.equal s t) := by
  refine ⟨rfl, by simp [equalData, rawFormula_equal, hs.1, ht.1], fun e he => ?_⟩
  simp only [equalData, List.mem_filter, he, true_and, beq_iff_eq, boundedRealize]
  rw [hs.2, ht.2]

theorem relData_match (B : ℕ) {k : ℕ} {a : TermData} (ts : Fin 1 → CodeTerm k)
    (ht : TermMatch a (ts 0)) :
    FormulaMatch B (relData B k a) (.rel (l := 1) ⟨(), rfl⟩ ts) := by
  refine ⟨rfl, by simp [relData, rawFormula_rel, ht.1], fun e he => ?_⟩
  simp only [relData, List.mem_filter, he, true_and, markData_correct, boundedRealize]
  letI := natExpansion (markedRelation (periodicFactorialBlocks B))
  change (fun _ => evalData e a) ∈ markedRelation _ ↔
    (fun i => (ts i).realize (Sum.elim Empty.elim fun i => lookup e i.val)) ∈ markedRelation _
  rw [ht.2]
  have hh : (fun i : Fin 1 =>
      (ts i).realize (Sum.elim Empty.elim fun i => lookup e i.val)) =
      (fun _ => (ts 0).realize (Sum.elim Empty.elim fun i => lookup e i.val)) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  rw [hh]

theorem impData_match (B : ℕ) {k : ℕ} {a b : FormulaData} {p q : CodeFormula k}
    (hp : FormulaMatch B a p) (hq : FormulaMatch B b q) :
    FormulaMatch B (impData B a b) (.imp p q) := by
  refine ⟨hp.1, by simp [impData, rawFormula_imp, hp.2.1, hq.2.1], fun e he => ?_⟩
  simp only [impData, List.mem_filter, hp.1, he, true_and, Bool.or_eq_true, Bool.not_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq, boundedRealize]
  have h₀ := hp.2.2 e he
  have h₁ := hq.2.2 e he
  classical
  by_cases h : e ∈ a.2.2 <;> simp_all

theorem allData_match (B : ℕ) {k : ℕ} {a : FormulaData} {p : CodeFormula (k + 1)}
    (hp : FormulaMatch B a p) :
    FormulaMatch B (allData B a) (.all p : CodeFormula k) := by
  have har := hp.1
  refine ⟨by simp [allData, har], by simp [allData, rawFormula_all, hp.2.1], fun e he => ?_⟩
  simp only [allData, har, Nat.add_sub_cancel, List.mem_filter, he, true_and, List.all_eq_true,
    List.mem_range, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq, boundedRealize]
  have himp (y : ℕ) (hy : y < 2 ^ horizon B (k + 1)) :
      e ++ [y] ∈ a.2.2 ↔ boundedRealize B p (Fin.snoc (fun i => lookup e i.val) y) := by
    have hmem : e ++ [y] ∈ environments B (k + 1) := by
      simp only [environments, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨e, he, y, hy, rfl⟩
    simpa only [lookup_snoc (environmentLength he)] using hp.2.2 _ hmem
  exact ⟨fun h y hy => (himp y hy).mp (h y hy), fun h y hy => (himp y hy).mpr (h y hy)⟩

theorem baseEntries_sound {B D : ℕ} {a : FormulaData} (ha : a ∈ baseEntries B D) :
    ∃ (k : ℕ) (p : CodeFormula k), FormulaMatch B a p := by
  simp only [baseEntries, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_append,
    List.mem_map] at ha
  rcases ha with ⟨k, hk, rfl | (⟨t, ht, rfl⟩ | ⟨s, hs, t, ht, rfl⟩)⟩
  · exact ⟨k, _, falseData_match B k⟩
  · obtain ⟨t', ht'⟩ := termEntries_sound ht
    exact ⟨k, _, relData_match B (fun _ => t') ht'⟩
  · obtain ⟨s', hs'⟩ := termEntries_sound hs
    obtain ⟨t', ht'⟩ := termEntries_sound ht
    exact ⟨k, _, equalData_match B hs' ht'⟩

theorem formulaEntries_sound {B D n : ℕ} {a : FormulaData} (ha : a ∈ formulaEntries B D n) :
    ∃ (k : ℕ) (p : CodeFormula k), FormulaMatch B a p := by
  induction n generalizing a with
  | zero => simp [formulaEntries] at ha
  | succ n ih =>
    simp only [formulaEntries, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      beq_iff_eq, bne_iff_ne] at ha
    rcases ha with (ha | ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩) | ⟨a, ⟨ha, ha0⟩, rfl⟩
    · exact baseEntries_sound ha
    · obtain ⟨k, p, hp⟩ := ih ha
      obtain ⟨l, q, hq⟩ := ih hb
      have hkl := hp.1.symm.trans (hab.trans hq.1)
      subst l
      exact ⟨k, _, impData_match B hp hq⟩
    · obtain ⟨k, p, hp⟩ := ih ha
      have hpos : k ≠ 0 := hp.1 ▸ ha0
      cases k with
      | zero => exact (hpos rfl).elim
      | succ k => exact ⟨k, _, allData_match B hp⟩

theorem formulaEntries_complete (B D : ℕ) {k : ℕ} (p : CodeFormula k) {n : ℕ}
    (hs : k + codeWeight (rawFormula p) ≤ D) (hn : codeWeight (rawFormula p) ≤ n) :
    ∃ a ∈ formulaEntries B D n, FormulaMatch B a p := by
  induction p generalizing n with
  | @falsum k =>
    rw [rawFormula_false, codeWeight_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨falseData k, ?_, falseData_match B k⟩
      simp only [formulaEntries, baseEntries, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact Or.inl (Or.inl ⟨k, by omega, Or.inl rfl⟩)
  | @equal k s t =>
    rw [rawFormula_equal, codeWeight_cons, codeWeight_cons] at hn hs
    have hbound (u : CodeTerm k) : (rawTerm u).length ≤ rawTermNode k (rawTerm u) :=
      (length_le_codeWeight _).trans ((codeWeight_le_encode _).trans (termNode_ge_code _ _))
    obtain ⟨a, ha, ha'⟩ := termEntries_complete s (n := D) (le_trans (hbound s) (by omega))
    obtain ⟨b, hb, hb'⟩ := termEntries_complete t (n := D) (le_trans (hbound t) (by omega))
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨equalData B k a b, ?_, equalData_match B ha' hb'⟩
      simp only [formulaEntries, baseEntries, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.mem_map]
      exact Or.inl (Or.inl ⟨k, by omega, Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)⟩)
  | @rel k l R ts =>
    rcases R with ⟨⟨⟩, rfl⟩
    rw [rawFormula_rel, codeWeight_cons, codeWeight_cons, codeWeight_cons] at hn hs
    have hbound : (rawTerm (ts 0)).length ≤ rawTermNode k (rawTerm (ts 0)) :=
      (length_le_codeWeight _).trans ((codeWeight_le_encode _).trans (termNode_ge_code _ _))
    obtain ⟨a, ha, ha'⟩ := termEntries_complete (ts 0) (n := D) (le_trans hbound (by omega))
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨relData B k a, ?_, relData_match B ts ha'⟩
      simp only [formulaEntries, baseEntries, List.mem_append, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.mem_map]
      exact Or.inl (Or.inl ⟨k, by omega, Or.inr (Or.inl ⟨a, ha, rfl⟩)⟩)
  | imp p q ihp ihq =>
    rw [rawFormula_imp, codeWeight_cons, codeWeight_append] at hs hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, ha, ha'⟩ := ihp (by omega) (n := n) (by omega)
      obtain ⟨b, hb, hb'⟩ := ihq (by omega) (n := n) (by omega)
      refine ⟨impData B a b, ?_, impData_match B ha' hb'⟩
      simp only [formulaEntries, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_filter, beq_iff_eq]
      exact Or.inl (Or.inr ⟨a, ha, b, ⟨hb, ha'.1.trans hb'.1.symm⟩, rfl⟩)
  | all p ih =>
    rw [rawFormula_all, codeWeight_cons] at hs hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, ha, ha'⟩ := ih (by omega) (n := n) (by omega)
      refine ⟨allData B a, ?_, allData_match B ha'⟩
      simp only [formulaEntries, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne]
      exact Or.inr ⟨a, ⟨ha, by simp [ha'.1]⟩, rfl⟩

def checkCode (c : ℕ) : Bool :=
  (formulaEntries (resourceBound c) c c).any fun a =>
    a.1 == 0 && Encodable.encode a.2.1 == c && a.2.2.contains []

theorem checkCode_correct (c : ℕ) :
    checkCode c = true ↔ ∃ φ ∈ expansionTheory (markedRelation factorialBlocksStream), sentenceCode φ = c := by
  have periodic (φ : CodeFormula 0) (hc : sentenceCode φ = c) :
      boundedRealize (resourceBound c) φ (fun i => lookup [] i.val) ↔
      φ ∈ expansionTheory (markedRelation factorialBlocksStream) := by
    have hw := codeWeight_le_encode (rawFormula φ)
    rw [rawFormula_sentence, hc] at hw
    have h0 := periodic_bounded c φ hw
    have h1 := factorial_agrees_with_periodic φ (2 * c) (resourceBound c)
      ((translate_depth φ).trans (Nat.mul_le_mul_left _ hw))
      (resourceBound_le c 0 (2 * c) (by omega) le_rfl)
    rw [show (fun i : Fin 0 => lookup [] i.val) = (fun i => i.elim0) from Subsingleton.elim _ _]
    exact h0.trans h1.symm
  simp only [checkCode, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, ⟨h0, hc⟩, htrue⟩
    obtain ⟨k, p, hp⟩ := formulaEntries_sound ha
    have hk : k = 0 := hp.1.symm.trans h0
    subst k
    rw [hp.2.1, rawFormula_sentence] at hc
    exact ⟨p, (periodic p hc).mp ((hp.2.2 [] (by simp [environments])).mp htrue), hc⟩
  · rintro ⟨p, hp, hc⟩
    have hw := codeWeight_le_encode (rawFormula p)
    rw [rawFormula_sentence, hc] at hw
    obtain ⟨a, ha, hm⟩ := formulaEntries_complete (resourceBound c) c p (by omega) hw
    refine ⟨a, ha, ⟨hm.1, ?_⟩, ?_⟩
    · rw [hm.2.1, rawFormula_sentence, hc]
    · exact (hm.2.2 [] (by simp [environments])).mpr ((periodic p hc).mpr hp)

end OMA.Mo452326

namespace OMA.Mo452326

theorem prim₂ {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    {f : β → γ → δ} (hf : Primrec₂ f) {g : α → β} {h : α → γ}
    (hg : Primrec g) (hh : Primrec h) : Primrec (fun a => f (g a) (h a)) :=
  Primrec₂.comp hf hg hh

-- The finite evaluation uses primitive recursive operations on codes and tables.
theorem primRecursor {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    {g : α × (ℕ × β) → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun p : α × ℕ => Nat.rec (motive := fun _ => β) (f p.1) (fun i z => g (p.1, i, z)) p.2) :=
  Primrec.nat_rec hf (show Primrec₂ (fun a z => g (a, z)) from hg)

theorem primListRec {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α × (β × List β × σ) → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => List.recOn (motive := fun _ => σ) (f a) (g a) (fun b l z => h (a, b, l, z))) :=
  Primrec.list_rec hf hg (show Primrec₂ (fun a z => h (a, z)) from hh)

theorem primListFold {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α × (σ × β) → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => (f a).foldl (fun s b => h (a, s, b)) (g a)) :=
  Primrec.list_foldl hf hg (show Primrec₂ (fun a z => h (a, z)) from hh)

theorem primListMap {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Primrec f) (hg : Primrec (fun p : α × β => g p.1 p.2)) :
    Primrec (fun a => (f a).map (g a)) :=
  Primrec.list_map hf (show Primrec₂ g from hg)

theorem primListFlatMap {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ} (hf : Primrec f) (hg : Primrec (fun p : α × β => g p.1 p.2)) :
    Primrec (fun a => (f a).flatMap (g a)) :=
  Primrec.list_flatMap hf (show Primrec₂ g from hg)

theorem primPairNat : Primrec₂ Nat.pair := by
  change Primrec (Encodable.encode : ℕ × ℕ → ℕ)
  exact Primrec.encode

theorem primSucc : Primrec Nat.succ :=
  prim₂ Primrec.nat_add Primrec.id (Primrec.const 1)

theorem primPow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  change Primrec (fun a : ℕ × ℕ => a.1 ^ a.2)
  apply (primRecursor (Primrec.const 1)
    (prim₂ Primrec.nat_mul (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq
  rintro ⟨a, n⟩
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Nat.pow_succ] using congrArg (· * a) ih

theorem primFactorial : Primrec Nat.factorial := by
  have hr : Primrec (fun p : Unit × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun i z => (i + 1) * z) p.2) :=
    primRecursor (Primrec.const 1)
      (prim₂ Primrec.nat_mul (primSucc.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  apply (hr.comp ((Primrec.const ()).pair Primrec.id)).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.factorial_succ]
    change (n + 1) * Nat.rec 1 (fun i z => (i + 1) * z) n = (n + 1) * n.factorial
    exact congrArg ((n + 1) * ·) ih

theorem primBoolEq {α : Type} [Primcodable α] [DecidableEq α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun a b : α => a == b) := by
  refine (Primrec.eq.decide : Primrec₂ (fun a b : α => decide (a = b))).of_eq ?_
  intro p q
  apply Bool.eq_iff_iff.mpr
  simp

theorem primSingleton {α : Type} [Primcodable α] : Primrec (fun a : α => [a]) :=
  prim₂ Primrec.list_cons Primrec.id (Primrec.const [])

theorem primListAny {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β}
    {g : α → β → Bool} (hf : Primrec f) (hg : Primrec (fun p : α × β => g p.1 p.2)) :
    Primrec (fun a => (f a).any (g a)) := by
  apply (primListRec hf (Primrec.const false)
    (prim₂ Primrec.or (hg.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).of_eq
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.any_cons, ih]

theorem primListAll {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β}
    {g : α → β → Bool} (hf : Primrec f) (hg : Primrec (fun p : α × β => g p.1 p.2)) :
    Primrec (fun a => (f a).all (g a)) := by
  apply (primListRec hf (Primrec.const true)
    (prim₂ Primrec.and (hg.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).of_eq
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.all_cons, ih]

theorem primContains {α : Type} [Primcodable α] [DecidableEq α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (l : List α) (a : α) => l.contains a) := by
  change Primrec (fun p : List α × α => p.1.contains p.2)
  apply (primListAny (α := List α × α) (g := fun a b : _ => a.2 == b) Primrec.fst
    (prim₂ (primBoolEq (α := α)) (Primrec.snd.comp Primrec.fst) Primrec.snd)).of_eq
  rintro ⟨l, a⟩
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, List.contains_eq_mem, beq_iff_eq]

theorem primRawVar : Primrec rawVar := by
  apply (prim₂ Primrec.nat_mul (Primrec.const 2)
    (primSucc.comp (prim₂ Primrec.nat_mul (Primrec.const 2) Primrec.id))).of_eq
  intro i
  rfl

theorem primRawLogic : Primrec rawLogic := by
  let f := fun i : ℕ => (2 * i).succ
  have hf : Primrec f := primSucc.comp (prim₂ Primrec.nat_mul (Primrec.const 2) Primrec.id)
  exact (hf.comp hf).of_eq (fun _ => rfl)

theorem primRawTermNode : Primrec₂ rawTermNode := by
  exact ((prim₂ Primrec.nat_mul (Primrec.const 2)
    (prim₂ primPairNat Primrec.fst (Primrec.encode.comp Primrec.snd))) :
      Primrec (fun p : ℕ × List ℕ => 2 * Nat.pair p.1 (Encodable.encode p.2))).of_eq
        (fun _ => rfl)

theorem primLargeProfile : Primrec₂ largeProfile := by
  change Primrec (fun p : ℕ × ℕ => largeProfile p.1 p.2)
  have h₀ : Primrec (fun n : ℕ => 2 * 2 ^ n) :=
    prim₂ Primrec.nat_mul (Primrec.const 2) (prim₂ primPow (Primrec.const 2) Primrec.id)
  have h₁ : Primrec (fun n : ℕ => 27 ^ n) := prim₂ primPow (Primrec.const 27) Primrec.id
  let h : Primrec (fun p : ℕ × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  apply (primRecursor (h₁.comp (h₁.comp h₀))
    (prim₂ Primrec.nat_mul (prim₂ Primrec.nat_mul h h) (prim₂ primPow (Primrec.const 2) h))).of_eq
  rintro ⟨n, r⟩
  induction r with
  | zero => rfl
  | succ r ih => simp only [largeProfile, ← ih]

theorem primResource : Primrec resourceBound := by
  have h₀ : Primrec (fun D : ℕ => 3 * D + 1) :=
    primSucc.comp (prim₂ Primrec.nat_mul (Primrec.const 3) Primrec.id)
  exact prim₂ Primrec.nat_max (Primrec.const 1)
    (prim₂ primLargeProfile h₀ (prim₂ Primrec.nat_mul (Primrec.const 2) Primrec.id))

theorem primHorizon : Primrec₂ horizon := by
  change Primrec (fun p : ℕ × ℕ => horizon p.1 p.2)
  have step : Primrec (fun p : ℕ × ℕ × ℕ => (p.2.2 + p.1) * (p.1.factorial + 1)) :=
    prim₂ Primrec.nat_mul (prim₂ Primrec.nat_add (Primrec.snd.comp Primrec.snd) Primrec.fst)
      (primSucc.comp (primFactorial.comp Primrec.fst))
  apply (primRecursor Primrec.id step).of_eq
  rintro ⟨n, r⟩
  induction r with
  | zero => rfl
  | succ r ih => simp only [horizon, ← ih]

theorem primOffset : Primrec₂ markerOffset := by
  change Primrec (fun p : ℕ × ℕ => markerOffset p.1 p.2)
  have step : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2 + (min p.2.1 p.1).factorial + 1) :=
    primSucc.comp (prim₂ Primrec.nat_add (Primrec.snd.comp Primrec.snd)
      (primFactorial.comp (prim₂ Primrec.nat_min (Primrec.fst.comp Primrec.snd) Primrec.fst)))
  apply (primRecursor (Primrec.const 0) step).of_eq
  rintro ⟨n, r⟩
  induction r with
  | zero => rfl
  | succ r ih => simp only [markerOffset, ← ih]

theorem primMarkData : Primrec₂ markData := by
  change Primrec (fun p : ℕ × ℕ => markData p.1 p.2)
  unfold markData
  have hr : Primrec (fun p : ℕ × ℕ => List.range (p.2 + 1)) :=
    Primrec.list_range.comp (primSucc.comp Primrec.snd)
  apply primListAny hr
  exact prim₂ (primBoolEq (α := ℕ))
    (prim₂ primPow (Primrec.const 2) (prim₂ primOffset (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.snd.comp Primrec.fst)

theorem primLookup : Primrec₂ lookup :=
  prim₂ Primrec.option_getD Primrec.list_getElem? (Primrec.const 0)

theorem primEvalData : Primrec₂ evalData := by
  change Primrec (fun p : Environment × TermData => evalData p.1 p.2)
  apply (primListFold (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    (prim₂ Primrec.nat_add (Primrec.fst.comp Primrec.snd)
      (prim₂ primLookup (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))).of_eq
  intro p
  have aux (l : List ℕ) (acc : ℕ) :
      l.foldl (fun s i => s + lookup p.1 i) acc = acc + (l.map (lookup p.1)).sum := by
    induction l generalizing acc with
    | nil => simp
    | cons i l ih => simp [ih, Nat.add_assoc]
  simpa [evalData] using aux p.2.2 0

theorem primAddData : Primrec₂ addData :=
  (prim₂ Primrec.list_cons (Primrec.const rawPlus)
      (prim₂ Primrec.list_append (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))).pair
    (prim₂ Primrec.list_append (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem primTerms : Primrec₂ termEntries := by
  change Primrec (fun p : ℕ × ℕ => termEntries p.1 p.2)
  have step : Primrec (fun p : ℕ × ℕ × List TermData =>
      ((List.range p.1).map fun i => ([rawVar i], [i])) ++
        (p.2.2.flatMap fun s => p.2.2.map (addData s))) := by
    apply prim₂ Primrec.list_append
    · apply primListMap (Primrec.list_range.comp Primrec.fst)
      exact (primSingleton.comp (primRawVar.comp Primrec.snd)).pair (primSingleton.comp Primrec.snd)
    · apply primListFlatMap (Primrec.snd.comp Primrec.snd)
      apply primListMap (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      exact prim₂ primAddData (Primrec.snd.comp Primrec.fst) Primrec.snd
  apply (primRecursor (Primrec.const []) step).of_eq
  rintro ⟨k, n⟩
  induction n with
  | zero => rfl
  | succ n ih => simp only [termEntries, ← ih]

theorem primEnvironments : Primrec₂ environments := by
  change Primrec (fun p : ℕ × ℕ => environments p.1 p.2)
  have step : Primrec (fun p : ℕ × ℕ × List Environment =>
      p.2.2.flatMap (fun e => (List.range (2 ^ horizon p.1 (p.2.1 + 1))).map fun y => e ++ [y])) := by
    apply primListFlatMap (Primrec.snd.comp Primrec.snd)
    · apply primListMap
      · exact Primrec.list_range.comp
          (prim₂ primPow (Primrec.const 2)
            (prim₂ primHorizon (Primrec.fst.comp Primrec.fst)
              (primSucc.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
      · exact prim₂ Primrec.list_append (Primrec.snd.comp Primrec.fst) (primSingleton.comp Primrec.snd)
  apply (primRecursor (Primrec.const [([] : Environment)]) step).of_eq
  rintro ⟨B, k⟩
  induction k with
  | zero => rfl
  | succ k ih => simp only [environments, ← ih]

end OMA.Mo452326

namespace OMA.Mo452326

theorem primBoolNat : Primrec Bool.toNat := by
  apply (Primrec.encode : Primrec (Encodable.encode : Bool → ℕ)).of_eq
  intro b
  cases b <;> rfl

theorem primSelect {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Bool} {s t : α → β} (hp : Primrec p) (hs : Primrec s) (ht : Primrec t) :
    Primrec (fun a => if p a then s a else t a) := by
  have hl := prim₂ Primrec.list_cons ht (primSingleton.comp hs)
  apply (prim₂ Primrec.option_getD (prim₂ Primrec.list_getElem? hl (primBoolNat.comp hp)) ht).of_eq
  intro a
  cases h : p a <;> simp [h]

theorem primListFilter {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β}
    {g : α → β → Bool} (hf : Primrec f) (hg : Primrec (fun p : α × β => g p.1 p.2)) :
    Primrec (fun a => (f a).filter (g a)) := by
  let head : Primrec (fun a : α × (β × List β × List β) => a.2.1) :=
    Primrec.fst.comp Primrec.snd
  let tail : Primrec (fun a : α × (β × List β × List β) => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  apply (primListRec hf (Primrec.const [])
    (primSelect (hg.comp (Primrec.fst.pair head)) (prim₂ Primrec.list_cons head tail) tail)).of_eq
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.filter_cons, ih]

theorem primFalseData : Primrec falseData :=
  Primrec.id.pair ((primSingleton.comp (primRawLogic.comp
    (prim₂ Primrec.nat_add Primrec.id (Primrec.const 2)))).pair (Primrec.const []))

set_option maxHeartbeats 350000 in
theorem primEqualData :
    Primrec (fun a : ℕ × ℕ × TermData × TermData => equalData a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  unfold equalData
  let k : Primrec (fun a : ℕ × ℕ × TermData × TermData => a.2.1) := Primrec.fst.comp Primrec.snd
  let s : Primrec (fun a : ℕ × ℕ × TermData × TermData => a.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let t : Primrec (fun a : ℕ × ℕ × TermData × TermData => a.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  apply k.pair
  apply Primrec.pair
  · exact prim₂ Primrec.list_cons (prim₂ primRawTermNode k (Primrec.fst.comp s))
      (primSingleton.comp (prim₂ primRawTermNode k (Primrec.fst.comp t)))
  · apply primListFilter (prim₂ primEnvironments Primrec.fst k)
    exact prim₂ (primBoolEq (α := ℕ)) (prim₂ primEvalData Primrec.snd (s.comp Primrec.fst))
      (prim₂ primEvalData Primrec.snd (t.comp Primrec.fst))

set_option maxHeartbeats 350000 in
theorem primRelData : Primrec (fun a : ℕ × ℕ × TermData => relData a.1 a.2.1 a.2.2) := by
  unfold relData
  let k : Primrec (fun a : ℕ × ℕ × TermData => a.2.1) := Primrec.fst.comp Primrec.snd
  let t : Primrec (fun a : ℕ × ℕ × TermData => a.2.2) := Primrec.snd.comp Primrec.snd
  apply k.pair
  apply Primrec.pair
  · exact prim₂ Primrec.list_cons (Primrec.const rawSymbol)
      (prim₂ Primrec.list_cons (primRawLogic.comp k)
        (primSingleton.comp (prim₂ primRawTermNode k (Primrec.fst.comp t))))
  · apply primListFilter (prim₂ primEnvironments Primrec.fst k)
    exact prim₂ primMarkData (Primrec.fst.comp Primrec.fst)
      (prim₂ primEvalData Primrec.snd (t.comp Primrec.fst))

set_option maxHeartbeats 350000 in
theorem primImpData :
    Primrec (fun a : ℕ × FormulaData × FormulaData => impData a.1 a.2.1 a.2.2) := by
  unfold impData
  let p : Primrec (fun a : ℕ × FormulaData × FormulaData => a.2.1) := Primrec.fst.comp Primrec.snd
  let q : Primrec (fun a : ℕ × FormulaData × FormulaData => a.2.2) := Primrec.snd.comp Primrec.snd
  let k := Primrec.fst.comp p
  let code : Primrec (fun a : FormulaData => a.2.1) := Primrec.fst.comp Primrec.snd
  let table : Primrec (fun a : FormulaData => a.2.2) := Primrec.snd.comp Primrec.snd
  apply k.pair
  apply Primrec.pair
  · exact prim₂ Primrec.list_cons (Primrec.const (rawLogic 0))
      (prim₂ Primrec.list_append (code.comp p) (code.comp q))
  · apply primListFilter (prim₂ primEnvironments Primrec.fst k)
    exact prim₂ Primrec.or
      (Primrec.not.comp (prim₂ (primContains (α := Environment)) ((table.comp p).comp Primrec.fst) Primrec.snd))
      (prim₂ (primContains (α := Environment)) ((table.comp q).comp Primrec.fst) Primrec.snd)

set_option maxHeartbeats 350000 in
theorem primAllData : Primrec₂ allData := by
  change Primrec (fun a : ℕ × FormulaData => allData a.1 a.2)
  unfold allData
  let j : Primrec (fun a : ℕ × FormulaData => a.2.1) := Primrec.fst.comp Primrec.snd
  let k := prim₂ Primrec.nat_sub j (Primrec.const 1)
  apply k.pair
  apply Primrec.pair
  · exact prim₂ Primrec.list_cons (Primrec.const (rawLogic 1))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  · apply primListFilter (prim₂ primEnvironments Primrec.fst k)
    apply primListAll (Primrec.list_range.comp
      (prim₂ primPow (Primrec.const 2) (prim₂ primHorizon (Primrec.fst.comp Primrec.fst) (j.comp Primrec.fst))))
    let table : Primrec (fun a : FormulaData => a.2.2) := Primrec.snd.comp Primrec.snd
    let tbl : Primrec (fun a : ((ℕ × FormulaData) × Environment) × ℕ => a.1.1.2.2.2) :=
      table.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact prim₂ (primContains (α := Environment)) tbl
      (prim₂ Primrec.list_append (Primrec.snd.comp Primrec.fst) (primSingleton.comp Primrec.snd))


set_option maxHeartbeats 350000 in
theorem primBaseEntries : Primrec₂ baseEntries := by
  change Primrec (fun a : ℕ × ℕ => baseEntries a.1 a.2)
  unfold baseEntries
  apply primListFlatMap (Primrec.list_range.comp (primSucc.comp Primrec.snd))
  let B : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.1) := Primrec.fst.comp Primrec.fst
  let k : Primrec (fun a : (ℕ × ℕ) × ℕ => a.2) := Primrec.snd
  let terms := prim₂ primTerms k (Primrec.snd.comp Primrec.fst)
  apply prim₂ Primrec.list_cons (primFalseData.comp k)
  apply prim₂ Primrec.list_append
  · apply primListMap terms
    exact primRelData.comp ((B.comp Primrec.fst).pair ((k.comp Primrec.fst).pair Primrec.snd))
  · apply primListFlatMap terms
    apply primListMap (terms.comp Primrec.fst)
    exact primEqualData.comp
      ((B.comp (Primrec.fst.comp Primrec.fst)).pair
        ((k.comp (Primrec.fst.comp Primrec.fst)).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))

set_option maxHeartbeats 350000 in
theorem primFormulaEntries :
    Primrec (fun a : ℕ × ℕ × ℕ => formulaEntries a.1 a.2.1 a.2.2) := by
  have hf : Primrec₂ (fun u : ℕ × ℕ => fun n => formulaEntries u.1 u.2 n) := by
    change Primrec (fun a : (ℕ × ℕ) × ℕ => formulaEntries a.1.1 a.1.2 a.2)
    have step : Primrec (fun a : (ℕ × ℕ) × ℕ × List FormulaData =>
        baseEntries a.1.1 a.1.2 ++
          (a.2.2.flatMap fun p => (a.2.2.filter fun q => p.1 == q.1).map (impData a.1.1 p)) ++
          ((a.2.2.filter fun p => p.1 != 0).map (allData a.1.1))) := by
      let B : Primrec (fun a : (ℕ × ℕ) × ℕ × List FormulaData => a.1.1) :=
        Primrec.fst.comp Primrec.fst
      let D : Primrec (fun a : (ℕ × ℕ) × ℕ × List FormulaData => a.1.2) :=
        Primrec.snd.comp Primrec.fst
      let forms : Primrec (fun a : (ℕ × ℕ) × ℕ × List FormulaData => a.2.2) :=
        Primrec.snd.comp Primrec.snd
      apply prim₂ Primrec.list_append
      · apply prim₂ Primrec.list_append (prim₂ primBaseEntries B D)
        apply primListFlatMap forms
        · apply primListMap
          · apply primListFilter (forms.comp Primrec.fst)
            exact prim₂ (primBoolEq (α := ℕ)) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.fst.comp Primrec.snd)
          · exact primImpData.comp
              ((B.comp (Primrec.fst.comp Primrec.fst)).pair ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
      · apply primListMap
        · apply primListFilter forms
          exact Primrec.not.comp (prim₂ (primBoolEq (α := ℕ)) (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
        · exact prim₂ primAllData (B.comp Primrec.fst) Primrec.snd
    apply (primRecursor (Primrec.const []) step).of_eq
    rintro ⟨⟨B, D⟩, n⟩
    induction n with
    | zero => rfl
    | succ n ih => simp only [formulaEntries, ← ih]
  exact prim₂ hf (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

set_option maxHeartbeats 350000 in
theorem primCheckCode : Primrec checkCode := by
  unfold checkCode
  apply primListAny (primFormulaEntries.comp (primResource.pair (Primrec.id.pair Primrec.id)))
  apply prim₂ Primrec.and
  · exact prim₂ Primrec.and
      (prim₂ (primBoolEq (α := ℕ)) (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (prim₂ (primBoolEq (α := ℕ)) ((Primrec.encode (α := List ℕ)).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) Primrec.fst)
  · exact prim₂ (primContains (α := Environment)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const [])

theorem factorialTheory_computable :
    ComputablePred (fun c : ℕ => ∃ φ ∈ expansionTheory (markedRelation factorialBlocksStream), sentenceCode φ = c) := by
  classical
  refine ⟨inferInstance, primCheckCode.to_comp.of_eq ?_⟩
  intro c
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using checkCode_correct c

end OMA.Mo452326

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452326.main) := by
  open OMA.Mo452326 in
  intro h
  apply factorialTheory_not_finite
  apply h 1 (markedRelation factorialBlocksStream)
  exact factorialTheory_computable
