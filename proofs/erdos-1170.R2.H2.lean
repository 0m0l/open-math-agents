import OMAReductions.R_erdos_1170_R2

-- Step erdos-1170.R2.H2: internal ZFC ordinal-partition downward monotonicity below ω₂
-- Credit: @GusEllerm

open FirstOrder FirstOrder.Language OMA.S_erdos_1170

namespace OMA_E1170_H2

private abbrev BF (n m : ℕ) := setLanguage.BoundedFormula (Fin n) m
private abbrev Tm (n m : ℕ) := setLanguage.Term (Fin n ⊕ Fin m)

private def vF {n m : ℕ} (i : Fin n) : Tm n m := Term.var (Sum.inl i)
private def vB {n m : ℕ} (i : Fin m) : Tm n m := Term.var (Sum.inr i)

private def memF {n m : ℕ} (a b : Tm n m) : BF n m :=
  Relations.boundedFormula MembershipSymbol.mem ![a, b]

private def iffF {n m : ℕ} (p q : BF n m) : BF n m := (p.imp q) ⊓ (q.imp p)

-- Lift term variables by adding 1 bound variable (shifts Fin m -> Fin (m+1) via Fin.castSucc)
private def liftTm {n m : ℕ} : Tm n m → Tm n (m + 1)
  | Term.var (Sum.inl i) => Term.var (Sum.inl i)
  | Term.var (Sum.inr j) => Term.var (Sum.inr j.castSucc)
  | Term.func f _ => Empty.elim f

private def isPairF {n m : ℕ} (p a b : Tm n m) : BF n m :=
  BoundedFormula.all (iffF (memF (vB (Fin.last m)) (liftTm p))
    ((vB (Fin.last m) =' liftTm a) ⊔ (vB (Fin.last m) =' liftTm b)))

private def isSuccF {n m : ℕ} (s a : Tm n m) : BF n m :=
  BoundedFormula.all (iffF (memF (vB (Fin.last m)) (liftTm s))
    (memF (vB (Fin.last m)) (liftTm a) ⊔ (vB (Fin.last m) =' liftTm a)))

private def isOrdPairF {n m : ℕ} (p a b : Tm n m) : BF n m :=
  BoundedFormula.ex (BoundedFormula.ex
    (isPairF (vB (Fin.castSucc (Fin.last m))) (liftTm (liftTm a)) (liftTm (liftTm a)) ⊓
     isPairF (vB (Fin.last (m + 1))) (liftTm (liftTm a)) (liftTm (liftTm b)) ⊓
     isPairF (liftTm (liftTm p)) (vB (Fin.castSucc (Fin.last m))) (vB (Fin.last (m + 1)))))

private lemma realize_liftTm {E : Membership} {n m : ℕ} (v : Fin n → ℕ) (xs : Fin m → ℕ)
    (x : ℕ) (t : Tm n m) :
    letI := setStructure E
    Term.realize (Sum.elim v (Fin.snoc xs x)) (liftTm t) =
      Term.realize (Sum.elim v xs) t := by
  cases t with
  | var s =>
    cases s with
    | inl i => rfl
    | inr j => simp [liftTm, Fin.snoc_castSucc]
  | func f _ => exact Empty.elim f

private lemma realize_memF {E : Membership} {n m : ℕ} (v : Fin n → ℕ) (xs : Fin m → ℕ)
    (a b : Tm n m) :
    letI := setStructure E
    (memF a b).Realize v xs ↔
      E (Term.realize (Sum.elim v xs) a) (Term.realize (Sum.elim v xs) b) := by
  let _ := setStructure E
  change E (Term.realize (Sum.elim v xs) a) (Term.realize (Sum.elim v xs) b) ↔ _
  rfl

private lemma realize_iffF {E : Membership} {n m : ℕ} (v : Fin n → ℕ) (xs : Fin m → ℕ)
    (p q : BF n m) :
    letI := setStructure E
    (iffF p q).Realize v xs ↔ (p.Realize v xs ↔ q.Realize v xs) := by
  simp [iffF, iff_iff_implies_and_implies]

private lemma realize_isPairF {E : Membership} {n m : ℕ} (v : Fin n → ℕ) (xs : Fin m → ℕ)
    (p a b : Tm n m) :
    letI := setStructure E
    (isPairF p a b).Realize v xs ↔
      IsPair E (Term.realize (Sum.elim v xs) p)
        (Term.realize (Sum.elim v xs) a)
        (Term.realize (Sum.elim v xs) b) := by
  simp only [isPairF, BoundedFormula.realize_all, realize_iffF, realize_memF,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, vB, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, realize_liftTm]
  rfl

private lemma realize_isSuccF {E : Membership} {n m : ℕ} (v : Fin n → ℕ) (xs : Fin m → ℕ)
    (s a : Tm n m) :
    letI := setStructure E
    (isSuccF s a).Realize v xs ↔
      IsSuccessor E (Term.realize (Sum.elim v xs) s) (Term.realize (Sum.elim v xs) a) := by
  simp only [isSuccF, BoundedFormula.realize_all, realize_iffF, realize_memF,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, vB, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, realize_liftTm]
  rfl

private lemma realize_isOrdPairF {E : Membership} {n m : ℕ} (v : Fin n → ℕ) (xs : Fin m → ℕ)
    (p a b : Tm n m) :
    letI := setStructure E
    (isOrdPairF p a b).Realize v xs ↔
      IsOrderedPair E (Term.realize (Sum.elim v xs) p)
        (Term.realize (Sum.elim v xs) a)
        (Term.realize (Sum.elim v xs) b) := by
  simp only [isOrdPairF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairF, vB, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, realize_liftTm]
  simp [IsOrderedPair, and_assoc]

private lemma irrefl_of_zfc {E : Membership} (hZ : ModelsZFC E) (x : ℕ) : ¬ E x x := by
  obtain ⟨p, hp⟩ := hZ.2.2.1 x x
  have hne : ∃ z, E z p := ⟨x, (hp x).mpr (Or.inl rfl)⟩
  obtain ⟨m, hm, hmin⟩ := hZ.2.2.2.2.2.2.1 p hne
  rcases (hp m).mp hm with rfl | rfl <;> exact hmin m hm

private lemma asymm_of_zfc {E : Membership} (hZ : ModelsZFC E) {x y : ℕ}
    (hxy : E x y) (hyx : E y x) : False := by
  obtain ⟨p, hp⟩ := hZ.2.2.1 x y
  have hne : ∃ z, E z p := ⟨x, (hp x).mpr (Or.inl rfl)⟩
  obtain ⟨m, hm, hmin⟩ := hZ.2.2.2.2.2.2.1 p hne
  rcases (hp m).mp hm with rfl | rfl
  · exact hmin y ((hp y).mpr (Or.inr rfl)) hyx
  · exact hmin x ((hp x).mpr (Or.inl rfl)) hxy

private lemma exists_succ {E : Membership} (hZ : ModelsZFC E) (a : ℕ) :
    ∃ s, IsSuccessor E s a := by
  obtain ⟨sa, hsa⟩ := hZ.2.2.1 a a
  obtain ⟨p, hp⟩ := hZ.2.2.1 a sa
  obtain ⟨u, hu⟩ := hZ.2.2.2.1 p
  refine ⟨u, fun x => ?_⟩
  rw [hu x]
  constructor
  · rintro ⟨y, hyp, hxy⟩
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hxy
    · rcases (hsa x).mp hxy with rfl | rfl <;> exact Or.inr rfl
  · rintro (hxa | rfl)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hxa⟩
    · exact ⟨sa, (hp sa).mpr (Or.inr rfl), (hsa x).mpr (Or.inl rfl)⟩

private lemma succ_unique {E : Membership} (hZ : ModelsZFC E) {s₁ s₂ a : ℕ}
    (h1 : IsSuccessor E s₁ a) (h2 : IsSuccessor E s₂ a) : s₁ = s₂ :=
  hZ.1 s₁ s₂ fun x => (h1 x).trans (h2 x).symm

private lemma succ_inj {E : Membership} (hZ : ModelsZFC E) {s a b : ℕ}
    (h1 : IsSuccessor E s a) (h2 : IsSuccessor E s b) : a = b := by
  have ha : E a b ∨ a = b := (h2 a).mp ((h1 a).mpr (Or.inr rfl))
  have hb : E b a ∨ b = a := (h1 b).mp ((h2 b).mpr (Or.inr rfl))
  rcases ha with hab | rfl
  · rcases hb with hba | rfl
    · exact False.elim (asymm_of_zfc hZ hab hba)
    · rfl
  · rfl

private lemma exists_ordPair {E : Membership} (hZ : ModelsZFC E) (a b : ℕ) :
    ∃ p, IsOrderedPair E p a b := by
  obtain ⟨l, hl⟩ := hZ.2.2.1 a a
  obtain ⟨r, hr⟩ := hZ.2.2.1 a b
  obtain ⟨p, hp⟩ := hZ.2.2.1 l r
  exact ⟨p, l, r, hl, hr, hp⟩

private lemma ordPair_unique {E : Membership} (hZ : ModelsZFC E) {p₁ p₂ a b : ℕ}
    (h1 : IsOrderedPair E p₁ a b) (h2 : IsOrderedPair E p₂ a b) : p₁ = p₂ := by
  rcases h1 with ⟨l₁, r₁, hl₁, hr₁, hp₁⟩
  rcases h2 with ⟨l₂, r₂, hl₂, hr₂, hp₂⟩
  have hl : l₁ = l₂ := hZ.1 l₁ l₂ fun x => (hl₁ x).trans (hl₂ x).symm
  have hr : r₁ = r₂ := hZ.1 r₁ r₂ fun x => (hr₁ x).trans (hr₂ x).symm
  subst hl; subst hr
  exact hZ.1 p₁ p₂ fun x => (hp₁ x).trans (hp₂ x).symm

private lemma ordPair_inj {E : Membership} (hZ : ModelsZFC E) {p a b a' b' : ℕ}
    (h1 : IsOrderedPair E p a b) (h2 : IsOrderedPair E p a' b') : a = a' ∧ b = b' := by
  rcases h1 with ⟨l₁, r₁, hl₁, hr₁, hp₁⟩
  rcases h2 with ⟨l₂, r₂, hl₂, hr₂, hp₂⟩
  have ha : a = a' := by
    have hl1p : E l₁ p := (hp₁ l₁).mpr (Or.inl rfl)
    rcases (hp₂ l₁).mp hl1p with rfl | rfl
    · rcases (hl₂ a).mp ((hl₁ a).mpr (Or.inl rfl)) with rfl | rfl <;> rfl
    · rcases (hl₁ a').mp ((hr₂ a').mpr (Or.inl rfl)) with rfl | rfl <;> rfl
  subst ha
  refine ⟨rfl, ?_⟩
  by_cases hba : b = a
  · subst hba
    have hrl : r₁ = l₁ := hZ.1 r₁ l₁ fun x => (hr₁ x).trans (hl₁ x).symm
    have hr2p : E r₂ p := (hp₂ r₂).mpr (Or.inr rfl)
    have hr2l1 : r₂ = l₁ := by
      rcases (hp₁ r₂).mp hr2p with h | h
      · exact h
      · exact h.trans hrl
    have hb'l1 : E b' l₁ := hr2l1 ▸ (hr₂ b').mpr (Or.inr rfl)
    rcases (hl₁ b').mp hb'l1 with rfl | rfl <;> rfl
  · have hr1p : E r₁ p := (hp₁ r₁).mpr (Or.inr rfl)
    rcases (hp₂ r₁).mp hr1p with heq | heq
    · exfalso
      have hbl2 : E b l₂ := heq ▸ (hr₁ b).mpr (Or.inr rfl)
      rcases (hl₂ b).mp hbl2 with rfl | rfl <;> exact hba rfl
    · have hbr2 : E b r₂ := heq ▸ (hr₁ b).mpr (Or.inr rfl)
      rcases (hr₂ b).mp hbr2 with rfl | rfl
      · exact absurd rfl hba
      · rfl

-- Every element of ω is either empty or a successor of an element of ω
private lemma omega_zero_or_succ {E : Membership} (hZ : ModelsZFC E) {ω e : ℕ}
    (hω : IsOmega E ω) (he : IsEmptySet E e) (heω : E e ω) :
    ∀ y, E y ω → y = e ∨ ∃ z, E z ω ∧ IsSuccessor E y z := by
  let φ : setLanguage.Formula (Fin 3) :=
    (vF 0 =' vF 1) ⊔ BoundedFormula.ex (memF (vB (Fin.last 0)) (liftTm (vF 2)) ⊓
      isSuccF (liftTm (vF 0)) (vB (Fin.last 0)))
  obtain ⟨I, hI⟩ := hZ.2.2.2.2.2.2.2.1 2 φ ![e, ω] ω
  have hI_iff : ∀ y, E y I ↔ E y ω ∧ (y = e ∨ ∃ z, E z ω ∧ IsSuccessor E y z) := by
    intro y
    rw [hI y]
    simp only [Satisfies, Formula.Realize, φ, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memF, realize_isSuccF,
      vF, vB, liftTm, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
    simp
  have hI_ind : IsInductive E I := by
    refine ⟨⟨e, he, (hI_iff e).mpr ⟨heω, Or.inl rfl⟩⟩, fun x hx => ?_⟩
    have hxω : E x ω := ((hI_iff x).mp hx).1
    obtain ⟨s, hs, hsω⟩ := hω.2.1.2 x hxω
    exact ⟨s, hs, (hI_iff s).mpr ⟨hsω, Or.inr ⟨x, hxω, hs⟩⟩⟩
  have hsub : IsSubset E ω I := hω.2.2 I hI_ind
  intro y hy
  exact ((hI_iff y).mp (hsub y hy)).2

-- Bijection ω₁ → succ(ω₁) using ω ⊆ ω₁
private lemma hasBijection_succ_of_omega {E : Membership} (hZ : ModelsZFC E) {ω ω₁ β : ℕ}
    (hω : IsOmega E ω) (hω₁_ord : IsOrdinal E ω₁) (hωω₁ : E ω ω₁) (hβ : IsSuccessor E β ω₁) :
    HasBijection E ω₁ β := by
  obtain ⟨e, he, heω⟩ := hω.2.1.1
  have hωsub : IsSubset E ω ω₁ := fun x hx => hω₁_ord.1 ω x hωω₁ hx
  have hω₁_not_ω : ¬ E ω₁ ω := fun h => asymm_of_zfc hZ hωω₁ h
  -- Replacement formula ψ(x, p, e, ω, ω₁): p = (F(x), x)
  let ψ : setLanguage.Formula (Fin 5) :=
    ((vF 0 =' vF 4) ⊓ isOrdPairF (vF 1) (vF 2) (vF 0)) ⊔
    (memF (vF 0) (vF 3) ⊓ BoundedFormula.ex (isSuccF (vB (Fin.last 0)) (liftTm (vF 0)) ⊓
      isOrdPairF (liftTm (vF 1)) (vB (Fin.last 0)) (liftTm (vF 0)))) ⊔
    ((vF 0 =' vF 4).not ⊓ (memF (vF 0) (vF 3)).not ⊓ isOrdPairF (vF 1) (vF 0) (vF 0))
  have hψ_iff : ∀ x p, Satisfies E ψ (Fin.cons x (Fin.cons p ![e, ω, ω₁])) ↔
      (x = ω₁ ∧ IsOrderedPair E p e x) ∨
      (E x ω ∧ ∃ s, IsSuccessor E s x ∧ IsOrderedPair E p s x) ∨
      (x ≠ ω₁ ∧ ¬ E x ω ∧ IsOrderedPair E p x x) := by
    intro x p
    simp only [Satisfies, Formula.Realize, ψ, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, BoundedFormula.realize_ex,
      realize_memF, realize_isSuccF, realize_isOrdPairF, vF, vB, liftTm,
      Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
    have h0 : (Fin.cons x (Fin.cons p ![e, ω, ω₁]) : Fin 5 → ℕ) 0 = x := rfl
    have h1 : (Fin.cons x (Fin.cons p ![e, ω, ω₁]) : Fin 5 → ℕ) 1 = p := rfl
    have h2 : (Fin.cons x (Fin.cons p ![e, ω, ω₁]) : Fin 5 → ℕ) 2 = e := rfl
    have h3 : (Fin.cons x (Fin.cons p ![e, ω, ω₁]) : Fin 5 → ℕ) 3 = ω := rfl
    have h4 : (Fin.cons x (Fin.cons p ![e, ω, ω₁]) : Fin 5 → ℕ) 4 = ω₁ := rfl
    rw [h0, h1, h2, h3, h4]
    simp only [or_assoc, and_assoc, ne_eq]
  have hrep_uniq : ∀ x, E x β → ∃! p, Satisfies E ψ (Fin.cons x (Fin.cons p ![e, ω, ω₁])) := by
    intro x _
    by_cases hx1 : x = ω₁
    · obtain ⟨p, hp⟩ := exists_ordPair hZ e x
      refine ⟨p, (hψ_iff _ _).mpr (Or.inl ⟨hx1, hp⟩), fun q hq => ?_⟩
      rcases (hψ_iff _ _).mp hq with ⟨_, hq1⟩ | ⟨hmem, _⟩ | ⟨hne, _⟩
      · exact ordPair_unique hZ hq1 hp
      · exact False.elim (hω₁_not_ω (hx1 ▸ hmem))
      · exact absurd hx1 hne
    · by_cases hxω : E x ω
      · obtain ⟨s, hs, _⟩ := hω.2.1.2 x hxω
        obtain ⟨p, hp⟩ := exists_ordPair hZ s x
        refine ⟨p, (hψ_iff _ _).mpr (Or.inr (Or.inl ⟨hxω, s, hs, hp⟩)), fun q hq => ?_⟩
        rcases (hψ_iff _ _).mp hq with ⟨heq, _⟩ | ⟨_, s', hs', hq2⟩ | ⟨_, hnot, _⟩
        · exact absurd heq hx1
        · have hs_eq : s' = s := succ_unique hZ hs' hs
          subst hs_eq
          exact ordPair_unique hZ hq2 hp
        · exact absurd hxω hnot
      · obtain ⟨p, hp⟩ := exists_ordPair hZ x x
        refine ⟨p, (hψ_iff _ _).mpr (Or.inr (Or.inr ⟨hx1, hxω, hp⟩)), fun q hq => ?_⟩
        rcases (hψ_iff _ _).mp hq with ⟨heq, _⟩ | ⟨hmem, _⟩ | ⟨_, _, hq3⟩
        · exact absurd heq hx1
        · exact absurd hmem hxω
        · exact ordPair_unique hZ hq3 hp
  obtain ⟨g, hg⟩ := hZ.2.2.2.2.2.2.2.2.1 3 ψ ![e, ω, ω₁] β hrep_uniq
  have hgv : ∀ y x, GraphValue E g y x ↔
      E x β ∧ ((x = ω₁ ∧ y = e) ∨ (E x ω ∧ IsSuccessor E y x) ∨ (x ≠ ω₁ ∧ ¬ E x ω ∧ y = x)) := by
    intro y x
    constructor
    · rintro ⟨p, hpg, hp⟩
      obtain ⟨x', hx'β, hψ⟩ := (hg p).mp hpg
      rcases (hψ_iff x' p).mp hψ with ⟨rfl, hp'⟩ | ⟨hx'ω, s, hs, hp'⟩ | ⟨hne, hnot, hp'⟩
      · obtain ⟨rfl, rfl⟩ := ordPair_inj hZ hp hp'
        exact ⟨hx'β, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := ordPair_inj hZ hp hp'
        exact ⟨hx'β, Or.inr (Or.inl ⟨hx'ω, hs⟩)⟩
      · obtain ⟨rfl, rfl⟩ := ordPair_inj hZ hp hp'
        exact ⟨hx'β, Or.inr (Or.inr ⟨hne, hnot, rfl⟩)⟩
    · rintro ⟨hxβ, (⟨hx1, hy1⟩ | ⟨hxω, hs⟩ | ⟨hne, hnot, hyx⟩)⟩
      · obtain ⟨p, hp⟩ := exists_ordPair hZ y x
        exact ⟨p, (hg p).mpr ⟨x, hxβ, (hψ_iff _ _).mpr (Or.inl ⟨hx1, hy1 ▸ hp⟩)⟩, hp⟩
      · obtain ⟨p, hp⟩ := exists_ordPair hZ y x
        exact ⟨p, (hg p).mpr ⟨x, hxβ, (hψ_iff _ _).mpr (Or.inr (Or.inl ⟨hxω, y, hs, hp⟩))⟩, hp⟩
      · obtain ⟨p, hp⟩ := exists_ordPair hZ y x
        exact ⟨p, (hg p).mpr ⟨x, hxβ, (hψ_iff _ _).mpr (Or.inr (Or.inr ⟨hne, hnot, hyx ▸ hp⟩))⟩, hp⟩
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro p hpg
    obtain ⟨x, hxβ, hψ⟩ := (hg p).mp hpg
    rcases (hψ_iff x p).mp hψ with ⟨hx1, hp⟩ | ⟨hxω, s, hs, hp⟩ | ⟨hne, hnot, hp⟩
    · exact ⟨e, x, hωsub e heω, hxβ, hp⟩
    · obtain ⟨s', hs', hs'ω⟩ := hω.2.1.2 x hxω
      have : s = s' := succ_unique hZ hs hs'
      subst this
      exact ⟨s, x, hωsub s hs'ω, hxβ, hp⟩
    · have hxω₁ : E x ω₁ := ((hβ x).mp hxβ).resolve_right hne
      exact ⟨x, x, hxω₁, hxβ, hp⟩
  · intro y hyω₁
    by_cases hyω : E y ω
    · rcases omega_zero_or_succ hZ hω he heω y hyω with hye | ⟨z, hzω, hz⟩
      · refine ⟨ω₁, ⟨(hβ ω₁).mpr (Or.inr rfl), (hgv y ω₁).mpr ⟨(hβ ω₁).mpr (Or.inr rfl), Or.inl ⟨rfl, hye⟩⟩⟩, ?_⟩
        rintro x' ⟨_, hgv'⟩
        rcases ((hgv y x').mp hgv').2 with ⟨rfl, _⟩ | ⟨_, hs⟩ | ⟨_, hnot, rfl⟩
        · rfl
        · exact False.elim (he x' (hye ▸ (hs x').mpr (Or.inr rfl)))
        · exact absurd hyω hnot
      · have hzβ : E z β := (hβ z).mpr (Or.inl (hωsub z hzω))
        refine ⟨z, ⟨hzβ, (hgv y z).mpr ⟨hzβ, Or.inr (Or.inl ⟨hzω, hz⟩)⟩⟩, ?_⟩
        rintro x' ⟨_, hgv'⟩
        rcases ((hgv y x').mp hgv').2 with ⟨_, rfl⟩ | ⟨_, hs'⟩ | ⟨_, hnot, rfl⟩
        · exact False.elim (he z ((hz z).mpr (Or.inr rfl)))
        · exact succ_inj hZ hs' hz
        · exact absurd hyω hnot
    · have hyβ : E y β := (hβ y).mpr (Or.inl hyω₁)
      have hyne : y ≠ ω₁ := fun h => irrefl_of_zfc hZ ω₁ (h ▸ hyω₁)
      refine ⟨y, ⟨hyβ, (hgv y y).mpr ⟨hyβ, Or.inr (Or.inr ⟨hyne, hyω, rfl⟩)⟩⟩, ?_⟩
      rintro x' ⟨_, hgv'⟩
      rcases ((hgv y x').mp hgv').2 with ⟨_, rfl⟩ | ⟨hx'ω, hs'⟩ | ⟨_, _, rfl⟩
      · exact absurd heω hyω
      · obtain ⟨s', hs'', hs'ω⟩ := hω.2.1.2 x' hx'ω
        have : y = s' := succ_unique hZ hs' hs''
        exact absurd (this ▸ hs'ω) hyω
      · rfl
  · intro x hxβ
    by_cases hx1 : x = ω₁
    · refine ⟨e, ⟨hωsub e heω, (hgv e x).mpr ⟨hxβ, Or.inl ⟨hx1, rfl⟩⟩⟩, ?_⟩
      rintro y' ⟨_, hgv'⟩
      rcases ((hgv y' x).mp hgv').2 with ⟨_, rfl⟩ | ⟨hmem, _⟩ | ⟨hne, _⟩
      · rfl
      · exact False.elim (hω₁_not_ω (hx1 ▸ hmem))
      · exact absurd hx1 hne
    · by_cases hxω : E x ω
      · obtain ⟨s, hs, hsω⟩ := hω.2.1.2 x hxω
        refine ⟨s, ⟨hωsub s hsω, (hgv s x).mpr ⟨hxβ, Or.inr (Or.inl ⟨hxω, hs⟩)⟩⟩, ?_⟩
        rintro y' ⟨_, hgv'⟩
        rcases ((hgv y' x).mp hgv').2 with ⟨heq, _⟩ | ⟨_, hs'⟩ | ⟨_, hnot, _⟩
        · exact absurd heq hx1
        · exact succ_unique hZ hs' hs
        · exact absurd hxω hnot
      · have hxω₁ : E x ω₁ := ((hβ x).mp hxβ).resolve_right hx1
        refine ⟨x, ⟨hxω₁, (hgv x x).mpr ⟨hxβ, Or.inr (Or.inr ⟨hx1, hxω, rfl⟩)⟩⟩, ?_⟩
        rintro y' ⟨_, hgv'⟩
        rcases ((hgv y' x).mp hgv').2 with ⟨heq, _⟩ | ⟨hmem, _⟩ | ⟨_, _, rfl⟩
        · exact absurd heq hx1
        · exact absurd hmem hxω
        · rfl

-- Restricting a PairPartition from β to any α ⊆ β
private lemma pairPartition_mono {E : Membership} (hZ : ModelsZFC E) {κ α β : ℕ}
    (hsub : IsSubset E α β) (hpart : PairPartition E κ β) : PairPartition E κ α := by
  intro red hred
  obtain ⟨H, hHsub, ⟨f, hf, hf_surj, hf_ord⟩, color, hcol⟩ := hpart red hred
  -- H' = {x ∈ H | ∃ i ∈ α, ∃ p ∈ f, IsOrderedPair E p i x}
  let φH : setLanguage.Formula (Fin 3) :=
    BoundedFormula.ex (memF (vB (Fin.last 0)) (liftTm (vF 1)) ⊓
      BoundedFormula.ex (memF (vB (Fin.last 1)) (liftTm (liftTm (vF 2))) ⊓
        isOrdPairF (vB (Fin.last 1)) (vB (Fin.castSucc (Fin.last 0))) (liftTm (liftTm (vF 0)))))
  obtain ⟨H', hH'⟩ := hZ.2.2.2.2.2.2.2.1 2 φH ![α, f] H
  have hH'_iff : ∀ x, E x H' ↔ E x H ∧ ∃ i, E i α ∧ GraphValue E f i x := by
    intro x
    rw [hH' x]
    simp only [Satisfies, Formula.Realize, φH, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_memF, realize_isOrdPairF, vF, vB, liftTm, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, GraphValue]
    simp
  -- f' = {p ∈ f | ∃ i ∈ α, ∃ x ∈ H, IsOrderedPair E p i x}
  let φf : setLanguage.Formula (Fin 3) :=
    BoundedFormula.ex (memF (vB (Fin.last 0)) (liftTm (vF 1)) ⊓
      BoundedFormula.ex (memF (vB (Fin.last 1)) (liftTm (liftTm (vF 2))) ⊓
        isOrdPairF (liftTm (liftTm (vF 0))) (vB (Fin.castSucc (Fin.last 0))) (vB (Fin.last 1))))
  obtain ⟨f', hf'⟩ := hZ.2.2.2.2.2.2.2.1 2 φf ![α, H] f
  have hf'_iff : ∀ p, E p f' ↔ E p f ∧ ∃ i, E i α ∧ ∃ x, E x H ∧ IsOrderedPair E p i x := by
    intro p
    rw [hf' p]
    simp only [Satisfies, Formula.Realize, φf, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_memF, realize_isOrdPairF, vF, vB, liftTm, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    simp
  have hgv' : ∀ i x, GraphValue E f' i x ↔ E i α ∧ E x H ∧ GraphValue E f i x := by
    intro i x
    constructor
    · rintro ⟨p, hpf', hp⟩
      obtain ⟨hpf, i', hi'α, x', hx'H, hp'⟩ := (hf'_iff p).mp hpf'
      obtain ⟨rfl, rfl⟩ := ordPair_inj hZ hp hp'
      exact ⟨hi'α, hx'H, p, hpf, hp⟩
    · rintro ⟨hiα, hxH, p, hpf, hp⟩
      exact ⟨p, (hf'_iff p).mpr ⟨hpf, i, hiα, x, hxH, hp⟩, hp⟩
  refine ⟨H', fun x hx => hHsub x ((hH'_iff x).mp hx).1, ⟨f', ⟨?_, ?_⟩, ?_, ?_⟩, color, ?_⟩
  · intro p hpf'
    obtain ⟨hpf, i, hiα, x, hxH, hp⟩ := (hf'_iff p).mp hpf'
    exact ⟨i, x, hiα, (hH'_iff x).mpr ⟨hxH, i, hiα, p, hpf, hp⟩, hp⟩
  · intro i hiα
    obtain ⟨y, ⟨hyH, hgy⟩, hy_uniq⟩ := hf.2 i (hsub i hiα)
    refine ⟨y, ⟨(hH'_iff y).mpr ⟨hyH, i, hiα, hgy⟩, (hgv' i y).mpr ⟨hiα, hyH, hgy⟩⟩, ?_⟩
    rintro y' ⟨hy'H', hgy'⟩
    exact hy_uniq y' ⟨((hH'_iff y').mp hy'H').1, ((hgv' i y').mp hgy').2.2⟩
  · intro x hxH'
    obtain ⟨hxH, i, hiα, hgi⟩ := (hH'_iff x).mp hxH'
    obtain ⟨i0, ⟨hi0β, hgi0⟩, hi0_uniq⟩ := hf_surj x hxH
    have hi_eq : i = i0 := hi0_uniq i ⟨hsub i hiα, hgi⟩
    subst hi_eq
    refine ⟨i, ⟨hiα, (hgv' i x).mpr ⟨hiα, hxH, hgi⟩⟩, ?_⟩
    rintro i' ⟨hi'α, hgi'⟩
    exact hi0_uniq i' ⟨hsub i' hi'α, ((hgv' i' x).mp hgi').2.2⟩
  · intro i j x y hiα hjα hix hjy
    exact hf_ord i j x y (hsub i hiα) (hsub j hjα)
      ((hgv' i x).mp hix).2.2 ((hgv' j y).mp hjy).2.2
  · intro x y hxH' hyH' hne
    exact hcol x y ((hH'_iff x).mp hxH').1 ((hH'_iff y).mp hyH').1 hne

end OMA_E1170_H2

theorem OMA.solution : OMA.R_erdos_1170_R2.H2 := by
  intro E hZ ω ω₁ ω₂ hω hω₁ hω₂ hpart α hαω₂
  have hω₂_ord : IsOrdinal E ω₂ := hω₂.1.1
  have hω₁_ord : IsOrdinal E ω₁ := hω₁.1.1
  have hω₁ω₂ : E ω₁ ω₂ := hω₂.2.1
  have hbelow : IsSubset E α ω₁ → PairPartition E ω₂ α := by
    intro hαsub
    obtain ⟨β, hβ⟩ := OMA_E1170_H2.exists_succ hZ ω₁
    have hβsub : IsSubset E β ω₂ := by
      intro x hx
      rcases (hβ x).mp hx with hx1 | rfl
      · exact hω₂_ord.1 ω₁ x hω₁ω₂ hx1
      · exact hω₁ω₂
    have hβ_trans : IsTransitiveSet E β := by
      intro x y hx hy
      rcases (hβ x).mp hx with hx1 | rfl
      · exact (hβ y).mpr (Or.inl (hω₁_ord.1 x y hx1 hy))
      · exact (hβ y).mpr (Or.inl hy)
    let φS : setLanguage.Formula (Fin 2) :=
      (OMA_E1170_H2.memF (OMA_E1170_H2.vF 0) (OMA_E1170_H2.vF 1)).not
    obtain ⟨S, hS⟩ := hZ.2.2.2.2.2.2.2.1 1 φS ![β] ω₂
    have hS_iff : ∀ x, E x S ↔ E x ω₂ ∧ ¬ E x β := by
      intro x
      rw [hS x]
      simp only [Satisfies, Formula.Realize, φS, BoundedFormula.realize_not,
        OMA_E1170_H2.realize_memF, OMA_E1170_H2.vF, Term.realize_var, Sum.elim_inl]
      simp
    have hβω₂ : E β ω₂ := by
      by_cases hSne : ∃ x, E x S
      · obtain ⟨m, hmS, hmin⟩ := hZ.2.2.2.2.2.2.1 S hSne
        obtain ⟨hmω₂, hm_notβ⟩ := (hS_iff m).mp hmS
        have hmeq : β = m := by
          apply hZ.1 β m
          intro z
          constructor
          · intro hzβ
            have hzω₂ : E z ω₂ := hβsub z hzβ
            rcases hω₂_ord.2.2 z m hzω₂ hmω₂ with rfl | hzm | hmz
            · exact absurd hzβ hm_notβ
            · exact hzm
            · exact absurd (hβ_trans z m hzβ hmz) hm_notβ
          · intro hzm
            have hzω₂ : E z ω₂ := hω₂_ord.1 m z hmω₂ hzm
            by_contra hz_notβ
            exact hmin z ((hS_iff z).mpr ⟨hzω₂, hz_notβ⟩) hzm
        exact hmeq ▸ hmω₂
      · exfalso
        have hω₂eq : β = ω₂ := by
          apply hZ.1 β ω₂
          intro z
          exact ⟨hβsub z, fun hz => by
            by_contra hnot
            exact hSne ⟨z, (hS_iff z).mpr ⟨hz, hnot⟩⟩⟩
        have hbij := OMA_E1170_H2.hasBijection_succ_of_omega hZ hω hω₁_ord hω₁.2.1 hβ
        rw [hω₂eq] at hbij
        exact hω₂.1.2 ω₁ hω₁ω₂ hbij
    exact OMA_E1170_H2.pairPartition_mono hZ (fun x hx => (hβ x).mpr (Or.inl (hαsub x hx)))
      (hpart β ((hβ ω₁).mpr (Or.inr rfl)) hβω₂)
  rcases hω₂_ord.2.2 α ω₁ hαω₂ hω₁ω₂ with hEq | hαω₁ | hω₁α
  · exact hbelow (fun x hx => hEq ▸ hx)
  · exact hbelow (fun x hx => hω₁_ord.1 α x hαω₁ hx)
  · exact hpart α hω₁α hαω₂
