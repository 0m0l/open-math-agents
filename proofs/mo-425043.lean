import OMAStatements.S_mo_425043

namespace ZetaAux425043

open FirstOrder Set
open OMA.S_mo_425043

abbrev Ternary (A : Type) := A → A → A → Prop
abbrev Matching (A B : Type) := A → B → Prop

def Compatible {A B : Type} (F : Ternary A) (G : Ternary B) (R : Matching A B) : Prop :=
  (∀ {a a' b b'}, R a b → R a' b' → (a = a' ↔ b = b')) ∧
  (∀ {a a' a'' b b' b''}, R a b → R a' b' → R a'' b'' →
    (F a a' a'' ↔ G b b' b''))

def Agreement {A B : Type} (F : Ternary A) (G : Ternary B) :
    ℕ → Matching A B → Prop
  | 0, R => Compatible F G R
  | k + 1, R => Agreement F G k R ∧
      (∀ a, ∃ b S, (∀ x y, R x y → S x y) ∧ S a b ∧ Agreement F G k S) ∧
      (∀ b, ∃ a S, (∀ x y, R x y → S x y) ∧ S a b ∧ Agreement F G k S)

lemma Agreement.lower {A B : Type} {F : Ternary A} {G : Ternary B} {R : Matching A B}
    {m n : ℕ} (h : Agreement F G n R) (hmn : m ≤ n) : Agreement F G m R := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact ih h.1

lemma selfAgreement {A : Type} (F : Ternary A) (k : ℕ) : Agreement F F k Eq := by
  induction k with
  | zero =>
    constructor
    · intro a a' b b' hab hab'
      subst b
      subst b'
      rfl
    · intro a a' a'' b b' b'' hab hab' hab''
      subst b
      subst b'
      subst b''
      rfl
  | succ k ih =>
    exact ⟨ih, fun a => ⟨a, Eq, fun _ _ h => h, rfl, ih⟩,
      fun b => ⟨b, Eq, fun _ _ h => h, rfl, ih⟩⟩

def Profile : ℕ → ℕ → Type
  | 0, m => (Fin m → Fin m → Prop) × (Fin m → Fin m → Fin m → Prop)
  | d + 1, m => Profile d m × Set (Profile d (m + 1))

lemma finiteProfile (d m : ℕ) : Finite (Profile d m) := by
  induction d generalizing m with
  | zero => unfold Profile; infer_instance
  | succ d ih =>
    have : Finite (Profile d m) := ih _
    have : Finite (Profile d (m + 1)) := ih _
    unfold Profile
    infer_instance

def profile {A : Type} (F : Ternary A) :
    (d : ℕ) → {m : ℕ} → (Fin m → A) → Profile d m
  | 0, _, a => (fun i j => a i = a j, fun i j k => F (a i) (a j) (a k))
  | d + 1, _, a => (profile F d a, range fun x => profile F d (Fin.snoc a x))

def played {A B : Type} {m : ℕ} (a : Fin m → A) (b : Fin m → B) : Matching A B :=
  fun x y => ∃ i, x = a i ∧ y = b i

lemma playedExtension {A B : Type} {m : ℕ} (a : Fin m → A) (b : Fin m → B) (x : A) (y : B) :
    (∀ u v, played a b u v → played (Fin.snoc a x) (Fin.snoc b y) u v) ∧
    played (Fin.snoc a x) (Fin.snoc b y) x y := by
  constructor
  · rintro _ _ ⟨i, rfl, rfl⟩
    refine ⟨i.castSucc, ?_, ?_⟩ <;> simp
  · exact ⟨Fin.last m, by simp, by simp⟩

lemma agreementOfProfile {A B : Type} (F : Ternary A) (G : Ternary B)
    (d : ℕ) {m : ℕ} (a : Fin m → A) (b : Fin m → B) (h : profile F d a = profile G d b) :
    Agreement F G d (played a b) := by
  induction d generalizing m with
  | zero =>
    change (fun i j => a i = a j, fun i j k => F (a i) (a j) (a k)) =
      (fun i j => b i = b j, fun i j k => G (b i) (b j) (b k)) at h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    constructor
    · rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
      exact iff_of_eq (congrFun (congrFun h₁ i) j)
    · rintro _ _ _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩ ⟨k, rfl, rfl⟩
      exact iff_of_eq (congrFun (congrFun (congrFun h₂ i) j) k)
  | succ d ih =>
    change (profile F d a, range fun x => profile F d (Fin.snoc a x)) =
      (profile G d b, range fun y => profile G d (Fin.snoc b y)) at h
    have h₁ := congrArg Prod.fst h
    have h₂ : (range fun x => profile F d (Fin.snoc a x)) =
        (range fun y => profile G d (Fin.snoc b y)) := congrArg Prod.snd h
    refine ⟨ih _ _ h₁, ?_, ?_⟩
    · intro x
      have hx : profile F d (Fin.snoc a x) ∈ range (fun x => profile F d (Fin.snoc a x)) :=
        mem_range_self x
      rw [h₂] at hx
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, _, (playedExtension a b x y).1, (playedExtension a b x y).2,
        ih _ _ hy.symm⟩
    · intro y
      have hy : profile G d (Fin.snoc b y) ∈ range (fun y => profile G d (Fin.snoc b y)) :=
        mem_range_self y
      rw [← h₂] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, _, (playedExtension a b x y).1, (playedExtension a b x y).2,
        ih _ _ hx⟩

lemma profileEquiv {A B : Type} (F : Ternary A) (G : Ternary B) (e : A ≃ B)
    (he : ∀ a b c, F a b c ↔ G (e a) (e b) (e c))
    (d : ℕ) {m : ℕ} (a : Fin m → A) : profile F d a = profile G d (e ∘ a) := by
  induction d generalizing m with
  | zero =>
    change (fun i j => a i = a j, fun i j k => F (a i) (a j) (a k)) =
      (fun i j => e (a i) = e (a j), fun i j k => G (e (a i)) (e (a j)) (e (a k)))
    refine Prod.ext ?_ ?_
    · funext i j
      exact propext e.injective.eq_iff.symm
    · funext i j k
      exact propext (he _ _ _)
  | succ d ih =>
    change (profile F d a, range fun x => profile F d (Fin.snoc a x)) =
      (profile G d (e ∘ a), range fun y => profile G d (Fin.snoc (e ∘ a) y))
    refine Prod.ext (ih _) ?_
    have h (x : A) : e ∘ Fin.snoc a x = Fin.snoc (e ∘ a) (e x) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (congrArg (profile G d) (h x)).symm.trans (ih (Fin.snoc a x)).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, (ih (Fin.snoc a x)).trans (congrArg (profile G d) (h x))⟩

lemma stabilize (V : ℕ → Type) (hV : ∀ j, Finite (V j)) (f : ∀ j, ℕ → V j) :
    ∃ s : ℕ → ℕ, (∀ n, n ≤ s n) ∧
      ∀ d i j, d ≤ i → d ≤ j → f d (s i) = f d (s j) := by
  classical
  let Big := {S : Set ℕ // S.Infinite}
  have next (d : ℕ) (T : Big) :
      ∃ S : Big, S.1 ⊆ T.1 ∧ ∀ x ∈ S.1, ∀ y ∈ S.1, f d x = f d y := by
    have : Infinite T.1 := T.2.to_subtype
    have : Finite (V d) := hV d
    obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber (fun x : T.1 => f d x.1)
    have hvs : (range (fun x : (fun x : T.1 => f d x.1) ⁻¹' {v} => x.1.1)).Infinite :=
      infinite_range_of_injective (Subtype.val_injective.comp Subtype.val_injective)
    refine ⟨⟨_, hvs⟩, ?_, ?_⟩
    · rintro _ ⟨⟨x, _⟩, rfl⟩
      exact x.2
    · rintro _ ⟨⟨x, hx⟩, rfl⟩ _ ⟨⟨y, hy⟩, rfl⟩
      change f d x.1 = v at hx
      change f d y.1 = v at hy
      exact hx.trans hy.symm
  let start : Big := ⟨univ, infinite_univ⟩
  let seq : ℕ → Big := Nat.rec (Classical.choose (next 0 start))
    (fun n T => Classical.choose (next (n + 1) T))
  have hseq : Antitone (fun n => (seq n).1) := antitone_nat_of_succ_le fun n =>
    (Classical.choose_spec (next (n + 1) (seq n))).1
  have hconst (n : ℕ) : ∀ x ∈ (seq n).1, ∀ y ∈ (seq n).1, f n x = f n y := by
    cases n with
    | zero => exact (Classical.choose_spec (next 0 start)).2
    | succ n => exact (Classical.choose_spec (next (n + 1) (seq n))).2
  choose s hs hs' using fun n => (seq n).2.exists_gt n
  exact ⟨s, fun n => (hs' n).le, fun d i j hi hj =>
    hconst d _ (hseq hi (hs i)) _ (hseq hj (hs j))⟩

abbrev Bits (n : ℕ) := Fin n → Bool

def between {n : ℕ} (a b c : Bits n) : Prop :=
  ∀ i, a i ≠ b i → a i ≠ c i

def flipBits {n : ℕ} (x y : Bits n) : Bits n :=
  fun i => if x i then !(y i) else y i

lemma flipBits_twice {n : ℕ} (x y : Bits n) : flipBits x (flipBits x y) = y := by
  funext i
  cases h : x i <;> simp [flipBits, h]

def translate {n : ℕ} (x : Bits n) : Bits n ≃ Bits n where
  toFun := flipBits x
  invFun := flipBits x
  left_inv := flipBits_twice x
  right_inv := flipBits_twice x

lemma translate_preserves {n : ℕ} (x a b c : Bits n) :
    between a b c ↔ between (translate x a) (translate x b) (translate x c) := by
  have h (u v : Bits n) (i : Fin n) :
      (translate x u) i ≠ (translate x v) i ↔ u i ≠ v i := by
    change (if x i then !(u i) else u i) ≠ (if x i then !(v i) else v i) ↔ _
    cases x i <;> simp
  unfold between
  simp only [h]

lemma profilePoint {n : ℕ} (d : ℕ) (x : Bits n) :
    profile between d (fun _ : Fin 1 => x) =
      profile between d (fun _ : Fin 1 => fun _ : Fin n => false) := by
  have H := profileEquiv between between (translate x) (translate_preserves x) d
    (fun _ : Fin 1 => fun _ : Fin n => false)
  rw [H]
  congr 1
  funext j i
  change x i = (if x i then !false else false)
  cases x i <;> rfl

def unionRelation {A : ℕ → Type} (F : ∀ n, Ternary (A n))
    (x y z : Σ n, A n) : Prop :=
  ∃ (i : ℕ) (a b c : A i),
    x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧ z = ⟨i, c⟩ ∧ F i a b c

lemma unionRelation_indices {A : ℕ → Type} {F : ∀ n, Ternary (A n)}
    {x y z : Σ n, A n} (h : unionRelation F x y z) : x.1 = y.1 ∧ x.1 = z.1 := by
  obtain ⟨_, _, _, _, rfl, rfl, rfl, _⟩ := h
  exact ⟨rfl, rfl⟩

lemma unionRelation_same {A : ℕ → Type} (F : ∀ n, Ternary (A n)) (i : ℕ) (a b c : A i) :
    unionRelation F ⟨i, a⟩ ⟨i, b⟩ ⟨i, c⟩ ↔ F i a b c := by
  constructor
  · rintro ⟨j, a', b', c', ha, hb, hc, h⟩
    have hj : i = j := congrArg Sigma.fst ha
    subst j
    simpa only [sigma_mk_injective ha, sigma_mk_injective hb, sigma_mk_injective hc] using h
  · exact fun h => ⟨i, a, b, c, rfl, rfl, rfl, h⟩

def liftMatching {A : ℕ → Type} (σ : ℕ ≃ ℕ) (R : ∀ i, Matching (A i) (A (σ i)))
    (x y : Σ i, A i) : Prop :=
  ∃ b : A (σ x.1), R x.1 x.2 b ∧ y = ⟨σ x.1, b⟩

lemma liftCompatible {A : ℕ → Type} (F : ∀ i, Ternary (A i))
    (σ : ℕ ≃ ℕ) (R : ∀ i, Matching (A i) (A (σ i)))
    (h : ∀ i, Compatible (F i) (F (σ i)) (R i)) :
    Compatible (unionRelation F) (unionRelation F) (liftMatching σ R) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, c⟩ _ _ ⟨b, hab, rfl⟩ ⟨d, hcd, rfl⟩
    by_cases hij : i = j
    · subst j
      exact ⟨fun he => congrArg (Sigma.mk (σ i)) ((h i).1 hab hcd |>.mp (sigma_mk_injective he)),
        fun he => congrArg (Sigma.mk i) ((h i).1 hab hcd |>.mpr (sigma_mk_injective he))⟩
    · exact ⟨fun he => (hij (congrArg Sigma.fst he)).elim,
        fun he => (hij (σ.injective (congrArg Sigma.fst he))).elim⟩
  · rintro ⟨i, a⟩ ⟨j, c⟩ ⟨k, e⟩ _ _ _ ⟨b, hab, rfl⟩ ⟨d, hcd, rfl⟩ ⟨f, hef, rfl⟩
    by_cases he : i = j ∧ i = k
    · obtain ⟨rfl, rfl⟩ := he
      simpa only [unionRelation_same] using (h i).2 hab hcd hef
    · exact ⟨fun hh => (he (unionRelation_indices hh)).elim, fun hh =>
        let hz := unionRelation_indices hh
        (he ⟨σ.injective hz.1, σ.injective hz.2⟩).elim⟩

lemma liftAgreement {A : ℕ → Type} (F : ∀ i, Ternary (A i)) (σ : ℕ ≃ ℕ) (k : ℕ)
    (R : ∀ i, Matching (A i) (A (σ i)))
    (h : ∀ i, Agreement (F i) (F (σ i)) k (R i)) :
    Agreement (unionRelation F) (unionRelation F) k (liftMatching σ R) := by
  induction k generalizing R with
  | zero => exact liftCompatible F σ R h
  | succ k ih =>
    have hbase : ∀ i, Agreement (F i) (F (σ i)) k (R i) := fun i => (h i).1
    have extend (i : ℕ) (S : Matching (A i) (A (σ i))) (a : A i) (b : A (σ i))
        (hsub : ∀ x y, R i x y → S x y) (hab : S a b) (hS : Agreement (F i) (F (σ i)) k S) :
        ∃ T : Matching (Σ i, A i) (Σ i, A i),
          (∀ x y, liftMatching σ R x y → T x y) ∧ T ⟨i, a⟩ ⟨σ i, b⟩ ∧
          Agreement (unionRelation F) (unionRelation F) k T := by
      let U := Function.update R i S
      refine ⟨liftMatching σ U, ?_, ?_, ih U ?_⟩
      · rintro ⟨j, x⟩ _ ⟨y, hxy, rfl⟩
        refine ⟨y, ?_, rfl⟩
        change U j x y
        by_cases he : j = i
        · subst j
          simpa [U] using hsub x y hxy
        · simpa [U, Function.update_of_ne he] using hxy
      · exact ⟨b, by change U i a b; simpa [U] using hab, rfl⟩
      · intro j
        by_cases he : j = i
        · subst j
          simpa [U] using hS
        · simpa [U, Function.update_of_ne he] using hbase j
    refine ⟨ih R hbase, ?_, ?_⟩
    · rintro ⟨i, a⟩
      obtain ⟨b, S, hs, hab, hS⟩ := (h i).2.1 a
      exact ⟨⟨σ i, b⟩, extend i S a b hs hab hS⟩
    · rintro ⟨j, b⟩
      obtain ⟨i, rfl⟩ := σ.surjective j
      obtain ⟨a, S, hs, hab, hS⟩ := (h i).2.2 b
      exact ⟨⟨i, a⟩, extend i S a b hs hab hS⟩

inductive Relation : ℕ → Type
  | interval : Relation 3

def lang : Language := ⟨fun _ => Empty, Relation⟩

abbrev asStructure {A : Type} (F : Ternary A) : lang.Structure A where
  funMap f := nomatch f
  RelMap
    | .interval => fun a => F (a 0) (a 1) (a 2)

def depth {α : Type} : {n : ℕ} → lang.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal .. => 0
  | _, .rel .. => 0
  | _, .imp φ ψ => max (depth φ) (depth ψ)
  | _, .all φ => depth φ + 1

lemma termAgreement {A α : Type} (F : Ternary A) (R : Matching A A)
    (t : lang.Term α) (v w : α → A) (h : ∀ i, R (v i) (w i)) :
    letI := asStructure F
    R (t.realize v) (t.realize w) := by
  let := asStructure F
  cases t with
  | var i => exact h i
  | func f _ => exact Empty.elim f

lemma termAgreementSum {A α : Type} {n : ℕ} (F : Ternary A) (R : Matching A A)
    (t : lang.Term (α ⊕ Fin n)) {v w : α → A} {a b : Fin n → A}
    (hv : ∀ i, R (v i) (w i)) (ha : ∀ i, R (a i) (b i)) :
    letI := asStructure F
    R (t.realize (Sum.elim v a)) (t.realize (Sum.elim w b)) :=
  termAgreement F R t _ _ (fun i => by cases i with
    | inl i => exact hv i
    | inr i => exact ha i)

lemma formulaAgreement {A α : Type} (F : Ternary A) {n : ℕ} (φ : lang.BoundedFormula α n)
    (R : Matching A A) (h : Agreement F F (depth φ) R)
    (v w : α → A) (a b : Fin n → A)
    (hv : ∀ i, R (v i) (w i)) (ha : ∀ i, R (a i) (b i)) :
    letI := asStructure F
    φ.Realize v a ↔ φ.Realize w b := by
  let := asStructure F
  induction φ generalizing R with
  | falsum => exact Iff.rfl
  | equal t u => exact h.1 (termAgreementSum F R t hv ha) (termAgreementSum F R u hv ha)
  | rel r t =>
    cases r
    exact h.2 (termAgreementSum F R (t 0) hv ha) (termAgreementSum F R (t 1) hv ha)
      (termAgreementSum F R (t 2) hv ha)
  | imp φ ψ ih₁ ih₂ =>
    exact (ih₁ R (h.lower (le_max_left _ _)) a b hv ha).imp
      (ih₂ R (h.lower (le_max_right _ _)) a b hv ha)
  | all φ ih =>
    change (∀ x, φ.Realize v (Fin.snoc a x)) ↔ (∀ y, φ.Realize w (Fin.snoc b y))
    have extend (x y : A) (S : Matching A A) (he : ∀ x y, R x y → S x y) (hxy : S x y)
        (hs : Agreement F F (depth φ) S) :
        φ.Realize v (Fin.snoc a x) ↔ φ.Realize w (Fin.snoc b y) := by
      apply ih S hs _ _ (fun i => he _ _ (hv i))
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hxy
      · simpa using he _ _ (ha i)
    constructor
    · intro hleft y
      obtain ⟨x, S, he, hxy, hs⟩ := h.2.2 y
      exact (extend x y S he hxy hs).mp (hleft x)
    · intro hright x
      obtain ⟨y, S, he, hxy, hs⟩ := h.2.1 x
      exact (extend x y S he hxy hs).mpr (hright y)

abbrev Model (d : ℕ → ℕ) := Σ i, Bits (d i)

abbrev blockRel (d : ℕ → ℕ) : Ternary (Model d) :=
  unionRelation (A := fun i => Bits (d i)) (fun _ => between)

instance modelStructure (d : ℕ → ℕ) : lang.Structure (Model d) :=
  asStructure (blockRel d)

def fingerprint (q n : ℕ) : Profile q 0 × Profile q 1 :=
  (profile (A := Bits n) between q Fin.elim0,
    profile between q (fun _ : Fin 1 => fun _ : Fin n => false))

lemma swapMatch (d : ℕ → ℕ) (q i j : ℕ) (hij : i ≠ j)
    (hd : fingerprint q (d i) = fingerprint q (d j))
    (x : Bits (d i)) (y : Bits (d j)) :
    ∃ R : Matching (Model d) (Model d), Agreement (blockRel d) (blockRel d) q R ∧
      R ⟨i, x⟩ ⟨j, y⟩ ∧ ∀ z : Model d, z.1 ≠ i → z.1 ≠ j → R z z := by
  classical
  let σ := Equiv.swap i j
  let A := fun n => Bits (d n)
  let F : ∀ n, Ternary (A n) := fun _ => between
  have hIi : σ i = j := Equiv.swap_apply_left i j
  have hIj : σ j = i := Equiv.swap_apply_right i j
  have hId {k : ℕ} (hi : k ≠ i) (hj : k ≠ j) : σ k = k := Equiv.swap_apply_of_ne_of_ne hi hj
  have component (k : ℕ) : ∃ R : Matching (A k) (A (σ k)),
      Agreement (F k) (F (σ k)) q R ∧
      ∀ a b, ((⟨k, a⟩ : Model d) = ⟨i, x⟩ ∧ (⟨σ k, b⟩ : Model d) = ⟨j, y⟩) ∨
        (⟨k, a⟩ : Model d) = ⟨σ k, b⟩ → R a b := by
    generalize he : σ k = l
    by_cases hki : k = i
    · subst k
      have hl : l = j := he.symm.trans hIi
      clear he
      subst l
      have hp : profile between q (fun _ : Fin 1 => x) = profile between q (fun _ : Fin 1 => y) :=
        (profilePoint q x).trans ((congrArg Prod.snd hd).trans (profilePoint q y).symm)
      refine ⟨_, agreementOfProfile (F i) (F j) q (fun _ : Fin 1 => x) (fun _ => y) hp, ?_⟩
      intro a b h
      rcases h with ⟨ha, hb⟩ | h
      · exact ⟨0, sigma_mk_injective (β := fun k => Bits (d k)) ha,
          sigma_mk_injective (β := fun k => Bits (d k)) hb⟩
      · exact (hij (congrArg Sigma.fst h)).elim
    · by_cases hkj : k = j
      · subst k
        have hl : l = i := he.symm.trans hIj
        clear he
        subst l
        refine ⟨_, agreementOfProfile (F j) (F i) q
          (Fin.elim0 : Fin 0 → A j) Fin.elim0 (congrArg Prod.fst hd).symm, ?_⟩
        intro a b h
        rcases h with ⟨ha, _⟩ | heq
        · exact (hij.symm (congrArg Sigma.fst ha)).elim
        · exact (hij.symm (congrArg Sigma.fst heq)).elim
      · have hl : l = k := he.symm.trans (hId hki hkj)
        clear he
        subst l
        refine ⟨Eq, selfAgreement _ _, ?_⟩
        intro a b h
        rcases h with ⟨ha, _⟩ | heq
        · exact (hki (congrArg Sigma.fst ha)).elim
        · exact sigma_mk_injective (β := fun k => Bits (d k)) heq
  choose R hR hseed using component
  refine ⟨liftMatching σ R, liftAgreement F σ q R hR, ?_, ?_⟩
  · have h : ∃ b : A (σ i), (⟨σ i, b⟩ : Model d) = ⟨j, y⟩ := by
      rw [hIi]
      exact ⟨y, rfl⟩
    obtain ⟨b, hb⟩ := h
    exact ⟨b, hseed i x b (Or.inl ⟨rfl, hb⟩), hb.symm⟩
  · rintro ⟨k, a⟩ hk₁ hk₂
    have h : ∃ b : A (σ k), (⟨k, a⟩ : Model d) = ⟨σ k, b⟩ := by
      rw [hId hk₁ hk₂]
      exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := h
    exact ⟨b, hseed k a b (Or.inr hb), hb⟩

lemma unionMinimal (d : ℕ → ℕ)
    (hd : ∀ q i j, q ≤ i → q ≤ j → fingerprint q (d i) = fingerprint q (d j)) :
    IsMinimal lang (Model d) := by
  classical
  intro n φ p
  let q := depth φ
  let N := max q ((Finset.univ.sup fun i : Fin n => (p i).1) + 1)
  have hp (i : Fin n) : (p i).1 < N := by
    have hi : (p i).1 ≤ Finset.univ.sup (fun i : Fin n => (p i).1) :=
      Finset.le_sup (f := fun i : Fin n => (p i).1) (Finset.mem_univ i)
    exact (Nat.lt_succ_of_le hi).trans_le (le_max_right _ _)
  let holds (x : Model d) := φ.Realize (Sum.elim p (fun _ => x))
  have htransfer (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (h : i ≠ j)
      (x : Bits (d i)) (y : Bits (d j)) : holds ⟨i, x⟩ ↔ holds ⟨j, y⟩ := by
    obtain ⟨R, hR, hxy, hfixed⟩ := swapMatch d q i j h
      (hd q i j ((le_max_left _ _).trans hi) ((le_max_left _ _).trans hj)) x y
    apply formulaAgreement (blockRel d) φ R hR _ _ Fin.elim0 Fin.elim0
    · rintro (l | l)
      · exact hfixed (p l) (ne_of_lt ((hp l).trans_le hi)) (ne_of_lt ((hp l).trans_le hj))
      · exact hxy
    · intro l
      exact l.elim0
  let ref : Model d := ⟨N, fun _ => false⟩
  have heq : ∀ x : Model d, N ≤ x.1 → (holds x ↔ holds ref) := by
    rintro ⟨i, x⟩ hi
    by_cases h : i = N
    · subst i
      let z : Bits (d (N + 1)) := fun _ => false
      exact (htransfer N (N + 1) le_rfl (Nat.le_succ _) (by omega) x z).trans
        (htransfer N (N + 1) le_rfl (Nat.le_succ _) (by omega) (fun _ => false) z).symm
    · exact htransfer i N hi le_rfl h x (fun _ => false)
  have hfinite : {x : Model d | x.1 < N}.Finite := by
    let S : Set (Model d) := ⋃ i ∈ (↑(Finset.range N) : Set ℕ),
      range (Sigma.mk (β := fun k => Bits (d k)) i)
    have hs : S.Finite := (Finset.range N).finite_toSet.biUnion fun i _ => finite_range _
    apply hs.subset
    rintro ⟨i, x⟩ hi
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, mem_range_self x⟩
  change {x | holds x}.Finite ∨ {x | holds x}ᶜ.Finite
  by_cases h : holds ref
  · right
    apply hfinite.subset
    intro x hx
    change x.1 < N
    by_contra! hₓ
    exact hx ((heq x hₓ).mpr h)
  · left
    apply hfinite.subset
    intro x hx
    change x.1 < N
    by_contra! hₓ
    exact h ((heq x hₓ).mp hx)

lemma unionIP (d : ℕ → ℕ) (hd : ∀ k, k ≤ d k) : HasIP lang (Model d) := by
  classical
  let φ : lang.Formula (Fin 2 ⊕ Fin 1) := FirstOrder.Language.Relations.formula (L := lang) Relation.interval
    ![FirstOrder.Language.Term.var (.inl 0), FirstOrder.Language.Term.var (.inl 1),
      FirstOrder.Language.Term.var (.inr 0)]
  refine ⟨2, 1, φ, ?_⟩
  intro k
  let f : Fin k → Fin (d k) := Fin.castLE (hd k)
  have hfin : Function.Injective f := Fin.castLE_injective _
  let origin : Bits (d k) := fun _ => false
  let oneAt (i : Fin k) : Bits (d k) := fun j => decide (j = f i)
  let bits (S : Set (Fin k)) : Bits (d k) := fun j => decide (∃ i ∈ S, f i = j)
  refine ⟨fun i => ![⟨k, origin⟩, ⟨k, oneAt i⟩], fun S _ => ⟨k, bits S⟩, ?_⟩
  intro i S
  dsimp only [φ]
  change blockRel d ⟨k, origin⟩ ⟨k, oneAt i⟩ ⟨k, bits S⟩ ↔ i ∈ S
  refine (unionRelation_same (A := fun n => Bits (d n)) (fun _ => between)
    k origin (oneAt i) (bits S)).trans ?_
  change (∀ j, false ≠ decide (j = f i) → false ≠ decide (∃ l ∈ S, f l = j)) ↔ i ∈ S
  constructor
  · intro h
    have h' := h (f i) (by simp)
    obtain ⟨l, hl, he⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false (Ne.symm h'))
    rwa [hfin he] at hl
  · intro hi j hj
    have hj' := of_decide_eq_true (Bool.eq_true_of_not_eq_false (Ne.symm hj))
    subst j
    have h : ∃ l ∈ S, f l = f i := ⟨i, hi, rfl⟩
    simp [h]

end ZetaAux425043

open FirstOrder ZetaAux425043 OMA.S_mo_425043

theorem OMA.solution : type_of% @OMA.S_mo_425043.main := by
  obtain ⟨d, hd, he⟩ := stabilize (fun q => Profile q 0 × Profile q 1)
    (fun q => by
      have : Finite (Profile q 0) := finiteProfile q 0
      have : Finite (Profile q 1) := finiteProfile q 1
      infer_instance) fingerprint
  refine ⟨lang, Model d, inferInstance, ?_, unionMinimal d he, unionIP d hd⟩
  exact Infinite.of_injective (fun n : ℕ => (⟨n, fun _ => false⟩ : Model d))
    (fun _ _ h => congrArg Sigma.fst h)
