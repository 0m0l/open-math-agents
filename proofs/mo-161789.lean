import OMAStatements.S_mo_161789

open FirstOrder
namespace OMA.S_mo_161789

variable {n : ℕ} {R : ℕ → Type}
variable {p : ∀ k, R k → Fin k → Fin n}
variable {M : Type*} {S : (oneLanguage n R).Structure M}

lemma orderUnique (h : TypingAxioms p S) {x : M} {i j : Fin n}
    (hi : hasOrder S i x) (hj : hasOrder S j x) : i = j := by
  obtain ⟨k, _, hk⟩ := h.1 x
  exact (hk i hi).trans (hk j hj).symm

lemma unaryTuple {X : Type*} (a : Fin 1 → X) : (fun (_ : Fin 1) => a 0) = a := by
  funext i
  fin_cases i
  rfl

lemma binaryTuple {X : Type*} (a : Fin 2 → X) : ![a 0, a 1] = a := by
  funext i
  fin_cases i <;> rfl

lemma memberTypes (h : TypingAxioms p S) (a : Fin 2 → M) (i j : Fin n)
    (hi : hasOrder S i (a 0)) (hj : hasOrder S j (a 1))
    (ha : relationHolds S (memberSymbol n R) a) : Adjacent i j := by
  rw [← binaryTuple a] at ha
  obtain ⟨i', j', h_adj, hi', hj'⟩ := h.2.2.1 _ _ ha
  rwa [orderUnique h hi' hi, orderUnique h hj' hj] at h_adj

lemma splitTruth (h : TypingAxioms p S) (φ : (oneLanguage n R).Sentence) :
    holds (splitStructure p S) φ ↔ holds S φ := by
  let X := Σ i : Fin n, {x : M // hasOrder S i x}
  letI : (oneLanguage n R).Structure X := splitStructure p S
  letI : (oneLanguage n R).Structure M := S
  let f : X → M := fun x => x.2.1
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ (e : x = y)
      subst y
      have e' := orderUnique h hx hy
      subst j
      rfl
    · intro x
      obtain ⟨i, hi, _⟩ := h.1 x
      exact ⟨⟨i, x, hi⟩, rfl⟩
  let e : X ≃[(oneLanguage n R)] M :=
    { toEquiv := Equiv.ofBijective f hf
      map_fun' := fun g _ => Empty.elim g
      map_rel' := by
        intro k r a
        change relationHolds S r (fun j => (a j).2.1) ↔ relationHolds (splitStructure p S) r a
        rcases r with r | (⟨i, hki⟩ | hm)
        · change _ ↔ (∀ j, (a j).1 = p k r j) ∧ _
          exact ⟨fun hr => ⟨fun j => orderUnique h (a j).2.2 (h.2.2.2 k r _ hr j), hr⟩, And.right⟩
        · subst k
          change relationHolds S (orderSymbol n R i) (fun j => (a j).2.1) ↔ (a 0).1 = i
          rw [← unaryTuple (fun j => (a j).2.1)]
          exact ⟨fun hi => orderUnique h (a 0).2.2 hi, fun eq => eq ▸ (a 0).2.2⟩
        · have hkm := hm.down
          subst k
          change _ ↔ Adjacent (a 0).1 (a 1).1 ∧ _
          exact ⟨fun hr => ⟨memberTypes h _ _ _ (a 0).2.2 (a 1).2.2 hr, hr⟩, And.right⟩ }
  exact Language.StrongHomClass.realize_sentence e φ

abbrev BF (n : ℕ) (R : ℕ → Type) (m : ℕ) := (oneLanguage n R).BoundedFormula Empty m

def termIndex {m : ℕ} (t : (oneLanguage n R).Term (Empty ⊕ Fin m)) : Fin m :=
  match t with
  | .var (.inr a) => a
  | .var (.inl e) => e.elim
  | .func f _ => Empty.elim f

lemma termIndex_eq {m : ℕ} (t : (oneLanguage n R).Term (Empty ⊕ Fin m)) :
    t = .var (Sum.inr (termIndex t)) := by
  cases t with
  | var s => cases s with
    | inl e => exact e.elim
    | inr a => rfl
  | func f _ => exact Empty.elim f

def guarded {m : ℕ} (i : Fin n) (φ : BF n R (m + 1)) : BF n R m :=
  .all (.imp (.rel (orderSymbol n R i) (fun _ => .var (Sum.inr (Fin.last m)))) φ)

def chooseAtom {m : ℕ} (P : Prop) [Decidable P] (φ : BF n R m) : BF n R m :=
  if P then φ else .falsum

instance adjacentDec (i j : Fin n) : Decidable (Adjacent i j) :=
  inferInstanceAs (Decidable (i.val + 1 = j.val))

def translateRel {m k : ℕ} (p : ∀ k, R k → Fin k → Fin n) (σ : Fin m → Fin n)
    (r : (oneLanguage n R).Relations k) (a : Fin k → Fin m) : BF n R m := by
  rcases r with r | (⟨i, hi⟩ | hm)
  · exact chooseAtom (∀ j, σ (a j) = p k r j) (.rel (Sum.inl r) fun j => .var (Sum.inr (a j)))
  · subst k
    exact chooseAtom (σ (a 0) = i) ⊤
  · have em := hm.down
    subst k
    exact chooseAtom (Adjacent (σ (a 0)) (σ (a 1)))
      (.rel (memberSymbol n R) ![.var (Sum.inr (a 0)), .var (Sum.inr (a 1))])

def translate (p : ∀ k, R k → Fin k → Fin n) : ∀ {m : ℕ}, BF n R m → (Fin m → Fin n) → BF n R m
  | _, .falsum, _ => .falsum
  | _, .equal t u, σ => chooseAtom (σ (termIndex t) = σ (termIndex u)) (.equal t u)
  | _, .rel r t, σ => translateRel p σ r (fun j => termIndex (t j))
  | _, .imp φ ψ, σ => .imp (translate p φ σ) (translate p ψ σ)
  | _, .all φ, σ => ((List.finRange n).map fun i => guarded i (translate p φ (Fin.snoc σ i))).foldr (· ⊓ ·) ⊤

lemma chooseClosed {m : ℕ} {σ : Fin m → Fin n} {C} (h : typedClosed p C)
    (P : Prop) [Decidable P] (φ : BF n R m) (hp : P → C m σ φ) :
    C m σ (chooseAtom P φ) := by
  by_cases e : P
  · simpa [chooseAtom, e] using hp e
  · simpa [chooseAtom, e] using (h m σ).1

lemma andsClosed {m : ℕ} {σ : Fin m → Fin n} {C} (h : typedClosed p C)
    (l : List (BF n R m)) (hl : ∀ ψ ∈ l, C m σ ψ) : C m σ (l.foldr (· ⊓ ·) ⊤) := by
  obtain ⟨hf, _, _, _, hi, _⟩ := h m σ
  induction l with
  | nil => exact hi _ _ hf hf
  | cons ψ l ih =>
    have hψ := hl ψ (by simp)
    have htail := ih (fun χ hc => hl χ (by simp [hc]))
    exact hi _ _ (hi _ _ hψ (hi _ _ htail hf)) hf

lemma translateRel_closed {m k : ℕ} (σ : Fin m → Fin n) (r : (oneLanguage n R).Relations k)
    (a : Fin k → Fin m) {C} (h : typedClosed p C) : C m σ (translateRel p σ r a) := by
  obtain ⟨hf, _, hm, hr, hi, _⟩ := h m σ
  rcases r with r | (⟨i, ei⟩ | el)
  · exact chooseClosed h _ _ (hr k r a)
  · subst k
    exact chooseClosed h _ _ (fun _ => hi _ _ hf hf)
  · have em := el.down
    subst k
    exact chooseClosed h _ _ (hm (a 0) (a 1))

lemma translate_closed {m : ℕ} (φ : BF n R m) (σ : Fin m → Fin n)
    {C} (h : typedClosed p C) : C m σ (translate p φ σ) := by
  induction φ with
  | falsum => exact (h _ σ).1
  | equal t u =>
    rw [translate]
    refine chooseClosed h _ _ fun he => ?_
    have ht := termIndex_eq t
    have hu := termIndex_eq u
    exact (ht.symm ▸ hu.symm ▸ (h _ σ).2.1 (termIndex t) (termIndex u) he)
  | rel r t => exact translateRel_closed σ r _ h
  | imp φ ψ ihφ ihψ => exact (h _ σ).2.2.2.2.1 _ _ (ihφ σ) (ihψ σ)
  | all φ ih =>
    rw [translate]
    apply andsClosed h
    intro ψ hψ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
    exact (h _ σ).2.2.2.2.2 i _ (ih (Fin.snoc σ i))

abbrev eval {m : ℕ} (S : (oneLanguage n R).Structure M) (φ : BF n R m) (xs : Fin m → M) : Prop :=
  letI := S
  φ.Realize Empty.elim xs

lemma chooseTruth {m : ℕ} (P : Prop) [Decidable P] (φ : BF n R m) (xs : Fin m → M) :
    eval S (chooseAtom P φ) xs ↔ P ∧ eval S φ xs := by
  by_cases hp : P <;> simp only [chooseAtom, hp, if_true, if_false, true_and, false_and]
  rfl

lemma guardTruth {m : ℕ} (i : Fin n) (φ : BF n R (m + 1)) (xs : Fin m → M) :
    eval S (guarded i φ) xs ↔ ∀ x, hasOrder S i x → eval S φ (Fin.snoc xs x) := by
  change (∀ x : M, hasOrder S i (@Fin.snoc m (fun _ => M) xs x (Fin.last m)) →
    eval S φ (Fin.snoc xs x)) ↔ _
  simp only [Fin.snoc_last]

lemma andsTruth {m : ℕ} (l : List (BF n R m)) (xs : Fin m → M) :
    eval S (l.foldr (· ⊓ ·) ⊤) xs ↔ ∀ ψ ∈ l, eval S ψ xs := by
  letI : (oneLanguage n R).Structure M := S
  exact Language.BoundedFormula.realize_foldr_inf l Empty.elim xs

lemma termTruth {m : ℕ} (xs : Fin m → M) (t : (oneLanguage n R).Term (Empty ⊕ Fin m)) :
    (letI := S; t.realize (Sum.elim Empty.elim xs)) = xs (termIndex t) :=
  congrArg (fun u : (oneLanguage n R).Term (Empty ⊕ Fin m) =>
    letI := S; u.realize (Sum.elim Empty.elim xs)) (termIndex_eq t)

lemma relTruth {m k : ℕ} (h : TypingAxioms p S) (σ : Fin m → Fin n) (xs : Fin m → M)
    (hx : ∀ a, hasOrder S (σ a) (xs a)) (r : (oneLanguage n R).Relations k) (a : Fin k → Fin m) :
    eval S (translateRel p σ r a) xs ↔ relationHolds S r (fun j => xs (a j)) := by
  rcases r with r | (⟨i, ei⟩ | hl)
  · change eval S (chooseAtom (∀ j, σ (a j) = p k r j) _) xs ↔ _
    rw [chooseTruth]
    change ((∀ j, σ (a j) = p k r j) ∧ relationHolds S (Sum.inl r) (fun j => xs (a j))) ↔ _
    exact ⟨And.right, fun hr => ⟨fun j => orderUnique h (hx (a j)) (h.2.2.2 k r _ hr j), hr⟩⟩
  · subst k
    change eval S (chooseAtom (σ (a 0) = i) ⊤) xs ↔ relationHolds S (orderSymbol n R i) _
    rw [chooseTruth, ← unaryTuple (fun j => xs (a j))]
    change (σ (a 0) = i ∧ (False → False)) ↔ hasOrder S i (xs (a 0))
    exact ⟨fun e => e.1 ▸ hx (a 0), fun hi => ⟨orderUnique h (hx (a 0)) hi, id⟩⟩
  · have em := hl.down
    subst k
    change eval S (chooseAtom (Adjacent (σ (a 0)) (σ (a 1)))
      (.rel (memberSymbol n R) ![.var (Sum.inr (a 0)), .var (Sum.inr (a 1))])) xs ↔
        relationHolds S (memberSymbol n R) (fun j => xs (a j))
    rw [chooseTruth]
    have he : (fun j : Fin 2 => (letI := S;
        (![Language.Term.var (Sum.inr (a 0)), Language.Term.var (Sum.inr (a 1))] j :
          (oneLanguage n R).Term (Empty ⊕ Fin m)).realize (Sum.elim Empty.elim xs))) =
        (fun j => xs (a j)) := by
      funext j
      fin_cases j <;> rfl
    change (Adjacent (σ (a 0)) (σ (a 1)) ∧ relationHolds S (memberSymbol n R) _) ↔ _
    rw [he]
    exact ⟨And.right, fun hr => ⟨memberTypes h _ _ _ (hx (a 0)) (hx (a 1)) hr, hr⟩⟩

lemma translateTruth {m : ℕ} (h : TypingAxioms p S) (φ : BF n R m) (σ : Fin m → Fin n)
    (xs : Fin m → M) (hx : ∀ a, hasOrder S (σ a) (xs a)) :
    eval S (translate p φ σ) xs ↔ eval S φ xs := by
  induction φ with
  | falsum => rfl
  | equal t u =>
    rw [translate, chooseTruth]
    constructor
    · exact And.right
    · intro ht
      refine ⟨?_, ht⟩
      change (letI := S; t.realize (Sum.elim Empty.elim xs) = u.realize (Sum.elim Empty.elim xs)) at ht
      rw [termTruth (S := S), termTruth (S := S)] at ht
      exact orderUnique h (hx (termIndex t)) (ht.symm ▸ hx (termIndex u))
  | rel r t =>
    rw [translate, relTruth h σ xs hx]
    change _ ↔ relationHolds S r (fun j => letI := S; (t j).realize (Sum.elim Empty.elim xs))
    simp only [termTruth]
  | imp φ ψ ihφ ihψ =>
    change (eval S (translate p φ σ) xs → eval S (translate p ψ σ) xs) ↔ (eval S φ xs → eval S ψ xs)
    exact imp_congr (ihφ σ xs hx) (ihψ σ xs hx)
  | @all m φ ih =>
    rw [translate, andsTruth]
    change (∀ ψ ∈ _, eval S ψ xs) ↔ ∀ x : M, eval S φ (Fin.snoc xs x)
    have hsnoc (i : Fin n) (x : M) (hi : hasOrder S i x) :
        ∀ a, hasOrder S (@Fin.snoc m (fun _ => Fin n) σ i a) (@Fin.snoc m (fun _ => M) xs x a) := by
      refine Fin.lastCases ?_ (fun a => ?_)
      · simpa only [Fin.snoc_last] using hi
      · simpa only [Fin.snoc_castSucc] using hx a
    constructor
    · intro hg x
      obtain ⟨i, hi, _⟩ := h.1 x
      have hg' := hg (guarded i (translate p φ (Fin.snoc σ i)))
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      exact (ih (Fin.snoc σ i) (Fin.snoc xs x) (hsnoc i x hi)).1 ((guardTruth i _ xs).1 hg' x hi)
    · intro hg ψ hψ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
      apply (guardTruth i _ xs).2
      intro x hi
      exact (ih (Fin.snoc σ i) (Fin.snoc xs x) (hsnoc i x hi)).2 (hg x)

lemma eval_sentence (φ : (oneLanguage n R).Sentence) : eval S φ Fin.elim0 ↔ holds S φ := by
  unfold eval holds Language.Sentence.Realize Language.Formula.Realize
  have he : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have hf : (Fin.elim0 : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [he, hf]

end OMA.S_mo_161789

open OMA.S_mo_161789

theorem OMA.solution : type_of% @OMA.S_mo_161789.main := by
  intro n _ R p
  let tr : (oneLanguage n R).Sentence → SortedSentence p := fun φ =>
    ⟨translate p φ Fin.elim0, fun C h => translate_closed φ Fin.elim0 h⟩
  refine ⟨tr, fun M S h => ⟨fun ψ => splitTruth h (toOneSorted ψ), fun φ => ?_⟩⟩
  change holds S φ ↔ holds (splitStructure p S) (translate p φ Fin.elim0)
  rw [splitTruth h, ← eval_sentence, ← eval_sentence]
  exact (translateTruth h φ Fin.elim0 Fin.elim0 (fun a => a.elim0)).symm
