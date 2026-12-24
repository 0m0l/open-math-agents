import OMAStatements.S_mo_295380
import Mathlib

/-!
# mo-295380: total computable functions have strongly normalizing λ-terms

A formal proof of a known theorem: the affirmative answer to MathOverflow question 295380
(https://mathoverflow.net/questions/295380), which goes back to results on the λI-calculus
(see Barendregt, The Lambda Calculus: Its Syntax and Semantics). The construction below is
self-contained and uses Mathlib's `Turing.ToPartrec.Code` normal form for partial recursive functions.

Construction: compile a `Turing.ToPartrec.Code` into a closed λ-term in which every
application is guarded by a run-time token variable (instantiated with `I = λx.x`),
so unused branches and loop unfoldings stay inert normal forms. Data are Scott
numerals/lists. Strong normalization follows from head expansion
(`(λM) N P⃗` is SN when `N` and `M[N] P⃗` are), so no conservation theorem is needed.
Input: `cₙ SUCCC ZERO` turns a Church numeral into a Scott numeral; output: a guarded
recursor `R R m s z` turns a Scott numeral into `sᵐ z` under the two binders.
-/


namespace Mo295380Proof

open OMA.S_mo_295380
/-! ### New definitions -/

/-- `spine t [p₁, …, pₙ] = t p₁ … pₙ`. -/
def spine : Term → List Term → Term
  | t, [] => t
  | t, p :: ps => spine (.app t p) ps

/-- All free de Bruijn indices are `< k`. -/
def Closed : ℕ → Term → Prop
  | k, .var i => i < k
  | k, .app f a => Closed k f ∧ Closed k a
  | k, .lam b => Closed (k + 1) b


open Term

/-! ### Index arithmetic for shift and substitute -/

theorem shift_shift_comm (a j : ℕ) : ∀ (r : Term) (c d : ℕ), d ≤ c →
    shift a (c + j) (shift j d r) = shift j d (shift a c r) := by
  intro r
  induction r with
  | var i =>
    intro c d hdc
    simp only [shift]
    split_ifs <;> simp only [shift, Term.var.injEq] <;> (try split_ifs) <;> omega
  | app f x ihf ihx => intro c d h; simp only [shift, ihf c d h, ihx c d h]
  | lam b ih =>
    intro c d h
    simp only [shift]
    have := ih (c + 1) (d + 1) (by omega)
    rw [show c + 1 + j = c + j + 1 by omega] at this
    rw [this]

theorem shift_shift_add (k m : ℕ) : ∀ (N : Term) (d e : ℕ), d ≤ m →
    shift k (d + e) (shift m e N) = shift (k + m) e N := by
  intro N
  induction N with
  | var i =>
    intro d e h
    simp only [shift]
    split_ifs <;> simp only [shift, Term.var.injEq] <;> (try split_ifs) <;> omega
  | app f x ihf ihx => intro d e h; simp only [shift, ihf d e h, ihx d e h]
  | lam b ih =>
    intro d e h
    simp only [shift]
    have := ih d (e + 1) h
    rw [show d + (e + 1) = d + e + 1 by omega] at this
    rw [this]



@[simp] theorem subst_var_self (i : ℕ) (r : Term) : substitute i r (var i) = shift i 0 r := by
  simp [substitute]
theorem subst_var_lt {i j : ℕ} (r : Term) (h : i < j) : substitute j r (var i) = var i := by
  simp [substitute, h]
theorem subst_var_gt {i j : ℕ} (r : Term) (h : j < i) : substitute j r (var i) = var (i - 1) := by
  simp only [substitute]; rw [if_neg (by omega), if_neg (by omega)]
theorem shift_var_lt {i c : ℕ} (a : ℕ) (h : i < c) : shift a c (var i) = var i := by
  simp only [shift]; rw [if_neg (by omega)]
theorem shift_var_ge {i c : ℕ} (a : ℕ) (h : c ≤ i) : shift a c (var i) = var (i + a) := by
  simp only [shift]; rw [if_pos h]

theorem subst_shift_cancel (x : Term) (m : ℕ) : ∀ (N : Term) (e k : ℕ), e ≤ k → k ≤ m + e →
    substitute k x (shift (m + 1) e N) = shift m e N := by
  intro N
  induction N with
  | var i =>
    intro e k h1 h2
    simp only [shift]; (split_ifs <;> (try simp only [shift, substitute, Term.var.injEq]) <;> (try split_ifs) <;> (try simp only [shift, substitute, Term.var.injEq]) <;> (try split_ifs) <;> first | rfl | omega)
  | app f y ihf ihy => intro e k h1 h2; simp only [shift, substitute, ihf e k h1 h2, ihy e k h1 h2]
  | lam b ih =>
    intro e k h1 h2
    simp only [shift, substitute]
    rw [ih (e + 1) (k + 1) (by omega) (by omega)]

theorem subst_shift_comm (N : Term) (k : ℕ) : ∀ (x : Term) (d j : ℕ), d + k ≤ j →
    substitute j N (shift k d x) = shift k d (substitute (j - k) N x) := by
  intro x
  induction x with
  | var i =>
    intro d j h
    by_cases hc : d ≤ i ∧ i + k = j
    · rw [shift_var_ge k hc.1, ← hc.2, subst_var_self]
      have e : substitute (i + k - k) N (var i) = shift i 0 N := by
        rw [show i + k - k = i by omega, subst_var_self]
      rw [e]
      have := shift_shift_add k i N d 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [this, Nat.add_comm]
    · simp only [shift, substitute]; (split_ifs <;> (try simp only [shift, substitute, Term.var.injEq]) <;> (try split_ifs) <;> (try simp only [shift, substitute, Term.var.injEq]) <;> (try split_ifs) <;> first | rfl | omega)
  | app f y ihf ihy => intro d j h; simp only [shift, substitute, ihf d j h, ihy d j h]
  | lam b ih =>
    intro d j h
    simp only [shift, substitute]
    rw [ih (d + 1) (j + 1) (by omega), show j + 1 - k = j - k + 1 by omega]

theorem shift_subst_comm (a : ℕ) : ∀ (t r : Term) (j c : ℕ), j ≤ c →
    shift a c (substitute j r t) = substitute j (shift a (c - j) r) (shift a (c + 1) t) := by
  intro t
  induction t with
  | var i =>
    intro r j c h
    by_cases hc : i = j
    · subst hc
      rw [subst_var_self, shift_var_lt a (by omega), subst_var_self]
      have := shift_shift_comm a i r (c - i) 0 (by omega)
      rw [show c - i + i = c by omega] at this
      exact this
    · simp only [shift, substitute]; (split_ifs <;> (try simp only [shift, substitute, Term.var.injEq]) <;> (try split_ifs) <;> (try simp only [shift, substitute, Term.var.injEq]) <;> (try split_ifs) <;> first | rfl | omega)
  | app f x ihf ihx => intro r j c h; simp only [shift, substitute, ihf r j c h, ihx r j c h]
  | lam b ih =>
    intro r j c h
    simp only [shift, substitute]
    rw [ih r (j + 1) (c + 1) (by omega), show c + 1 - (j + 1) = c - j by omega]

theorem subst_subst (N : Term) : ∀ (b x : Term) (k j : ℕ), k ≤ j →
    substitute j N (substitute k x b) =
      substitute k (substitute (j - k) N x) (substitute (j + 1) N b) := by
  intro b
  induction b with
  | var i =>
    intro x k j h
    by_cases hc1 : i = k
    · subst hc1
      rw [subst_var_self, subst_var_lt N (by omega : i < j + 1), subst_var_self]
      exact subst_shift_comm N i x 0 j (by omega)
    by_cases hc2 : i = j + 1
    · subst hc2
      rw [subst_var_gt x (by omega : k < j + 1), subst_var_self, show j + 1 - 1 = j by omega,
        subst_var_self]
      exact (subst_shift_cancel (substitute (j - k) N x) j N 0 k (by omega) (by omega)).symm
    simp only [substitute]; (split_ifs <;> (try simp only [shift, substitute, Term.var.injEq]) <;> (try split_ifs) <;> (try simp only [shift, substitute, Term.var.injEq]) <;> (try split_ifs) <;> first | rfl | omega)
  | app f y ihf ihy => intro x k j h; simp only [substitute, ihf x k j h, ihy x k j h]
  | lam b ih =>
    intro x k j h
    simp only [substitute]
    rw [ih x (k + 1) (j + 1) (by omega), show j + 1 - (k + 1) = j - k by omega]

/-! ### (D), (E), (F), (C) -/

theorem shift_closed {k : ℕ} {t : Term} (h : Closed k t) (a c : ℕ) (hc : k ≤ c) :
    Term.shift a c t = t := by
  induction t generalizing k c with
  | var i => simp only [Closed] at h; simp only [shift]; rw [if_neg (by omega)]
  | app f x ihf ihx => simp only [Closed] at h; simp only [shift, ihf h.1 c hc, ihx h.2 c hc]
  | lam b ih => simp only [Closed] at h; simp only [shift, ih h (c + 1) (by omega)]

theorem substitute_closed {k : ℕ} {t : Term} (h : Closed k t) (j : ℕ) (r : Term) (hj : k ≤ j) :
    Term.substitute j r t = t := by
  induction t generalizing k j with
  | var i => simp only [Closed] at h; simp only [substitute]; rw [if_pos (by omega)]
  | app f x ihf ihx =>
    simp only [Closed] at h; simp only [substitute, ihf h.1 j hj, ihx h.2 j hj]
  | lam b ih => simp only [Closed] at h; simp only [substitute, ih h (j + 1) (by omega)]

theorem betaStep_spine {t t' : Term} (h : BetaStep t t') (P : List Term) :
    BetaStep (spine t P) (spine t' P) := by
  induction P generalizing t t' with
  | nil => exact h
  | cons p ps ih => exact ih (BetaStep.appFunction h)

theorem sn_lam (M : Term) (h : StronglyNormalizable M) : StronglyNormalizable (.lam M) := by
  induction h with
  | intro M _ ih =>
    constructor
    intro y hy
    cases hy with
    | abstraction hs => exact ih _ hs

/-! ### Steps under shift and substitution -/

theorem betaStep_shift {t t' : Term} (h : BetaStep t t') : ∀ a c, BetaStep (shift a c t) (shift a c t') := by
  induction h with
  | contract b x =>
    intro a c
    simp only [shift]
    have := shift_subst_comm a b x 0 c (Nat.zero_le c)
    simp only [Nat.sub_zero] at this
    rw [this]
    exact BetaStep.contract _ _
  | appFunction _ ih => intro a c; exact BetaStep.appFunction (ih a c)
  | appArgument _ ih => intro a c; exact BetaStep.appArgument (ih a c)
  | abstraction _ ih => intro a c; exact BetaStep.abstraction (ih a (c + 1))

theorem betaStep_subst {t t' : Term} (h : BetaStep t t') :
    ∀ j N, BetaStep (substitute j N t) (substitute j N t') := by
  induction h with
  | contract b x =>
    intro j N
    simp only [substitute]
    have := subst_subst N b x 0 j (Nat.zero_le j)
    simp only [Nat.sub_zero] at this
    rw [this]
    exact BetaStep.contract _ _
  | appFunction _ ih => intro j N; exact BetaStep.appFunction (ih j N)
  | appArgument _ ih => intro j N; exact BetaStep.appArgument (ih j N)
  | abstraction _ ih => intro j N; exact BetaStep.abstraction (ih (j + 1) N)

abbrev Steps := Relation.ReflTransGen BetaStep

theorem steps_app {f f' a a' : Term} (hf : Steps f f') (ha : Steps a a') :
    Steps (.app f a) (.app f' a') := by
  have h1 : Steps (.app f a) (.app f' a) :=
    hf.lift (fun x => Term.app x a) (fun _ _ h => BetaStep.appFunction h)
  have h2 : Steps (.app f' a) (.app f' a') :=
    ha.lift (fun x => Term.app f' x) (fun _ _ h => BetaStep.appArgument h)
  exact h1.trans h2

theorem steps_lam {b b' : Term} (h : Steps b b') : Steps (.lam b) (.lam b') :=
  h.lift Term.lam (fun _ _ h => BetaStep.abstraction h)

theorem steps_subst_arg {N N' : Term} (h : BetaStep N N') :
    ∀ (M : Term) (j : ℕ), Steps (substitute j N M) (substitute j N' M) := by
  intro M
  induction M with
  | var i =>
    intro j
    simp only [substitute]
    split_ifs
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (betaStep_shift h j 0)
    · exact Relation.ReflTransGen.refl
  | app f x ihf ihx => intro j; exact steps_app (ihf j) (ihx j)
  | lam b ih => intro j; exact steps_lam (ih (j + 1))

theorem sn_of_steps {X Y : Term} (hX : StronglyNormalizable X) (h : Steps X Y) :
    StronglyNormalizable Y := by
  induction h with
  | refl => exact hX
  | tail _ hs ih => exact ih.inv hs

/-! ### Spines -/

theorem spine_append (t : Term) : ∀ (l₁ l₂ : List Term), spine t (l₁ ++ l₂) = spine (spine t l₁) l₂ := by
  intro l₁
  induction l₁ generalizing t with
  | nil => intro l₂; rfl
  | cons p ps ih => intro l₂; exact ih (.app t p) l₂

theorem spine_snoc (t : Term) (ps : List Term) (p : Term) :
    spine t (ps ++ [p]) = .app (spine t ps) p := by
  rw [spine_append]; rfl

theorem spine_app_ne_lam (f a : Term) : ∀ (ps : List Term) (b : Term), spine (.app f a) ps ≠ .lam b := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil => intro b h; cases h
  | append_singleton ps p _ => intro b h; rw [spine_snoc] at h; cases h

theorem betaStep_spine_arg (t : Term) (ps₁ ps₂ : List Term) {p p' : Term} (h : BetaStep p p') :
    BetaStep (spine t (ps₁ ++ p :: ps₂)) (spine t (ps₁ ++ p' :: ps₂)) := by
  rw [spine_append, spine_append]
  exact betaStep_spine (BetaStep.appArgument h) ps₂

/-- One argument of a list takes a step. -/
def ArgStep (P P' : List Term) : Prop :=
  ∃ ps₁ ps₂ p p', BetaStep p p' ∧ P = ps₁ ++ p :: ps₂ ∧ P' = ps₁ ++ p' :: ps₂

theorem argStep_snoc {ps ps' : List Term} (h : ArgStep ps ps') (p : Term) :
    ArgStep (ps ++ [p]) (ps' ++ [p]) := by
  obtain ⟨a, b, q, q', hq, rfl, rfl⟩ := h
  exact ⟨a, b ++ [p], q, q', hq, by simp, by simp⟩

/-- Inversion of a step out of a spine headed by a redex. -/
theorem step_redex_spine (M N : Term) : ∀ (P : List Term) (Y : Term),
    BetaStep (spine (.app (.lam M) N) P) Y →
      Y = spine (Term.substitute 0 N M) P ∨
      (∃ M', BetaStep M M' ∧ Y = spine (.app (.lam M') N) P) ∨
      (∃ N', BetaStep N N' ∧ Y = spine (.app (.lam M) N') P) ∨
      (∃ P', ArgStep P P' ∧ Y = spine (.app (.lam M) N) P') := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro Y h
    cases h with
    | contract => exact Or.inl rfl
    | appFunction hf =>
      cases hf with
      | abstraction hb => exact Or.inr (Or.inl ⟨_, hb, rfl⟩)
    | appArgument ha => exact Or.inr (Or.inr (Or.inl ⟨_, ha, rfl⟩))
  | append_singleton ps p ih =>
    intro Y h
    rw [spine_snoc] at h
    generalize hX : spine (.app (.lam M) N) ps = X at h
    cases h with
    | contract body arg => exact absurd hX (spine_app_ne_lam _ _ ps body)
    | appFunction hf =>
      subst hX
      rcases ih _ hf with h1 | ⟨M', hM, h1⟩ | ⟨N', hN, h1⟩ | ⟨P', hP, h1⟩
      · left; rw [h1, spine_snoc]
      · right; left; exact ⟨M', hM, by rw [h1, spine_snoc]⟩
      · right; right; left; exact ⟨N', hN, by rw [h1, spine_snoc]⟩
      · right; right; right; exact ⟨P' ++ [p], argStep_snoc hP p, by rw [h1, spine_snoc]⟩
    | appArgument ha =>
      subst hX
      right; right; right
      exact ⟨ps ++ [_], ⟨ps, [], p, _, ha, rfl, rfl⟩, by rw [spine_snoc]⟩

/-- Inversion of a step out of a variable-headed spine. -/
theorem step_var_spine (i : ℕ) : ∀ (P : List Term) (Y : Term),
    BetaStep (spine (.var i) P) Y → ∃ P', ArgStep P P' ∧ Y = spine (.var i) P' := by
  intro P
  induction P using List.reverseRecOn with
  | nil => intro Y h; cases h
  | append_singleton ps p ih =>
    intro Y h
    rw [spine_snoc] at h
    generalize hX : spine (.var i) ps = X at h
    cases h with
    | contract body arg =>
      rcases ps.eq_nil_or_concat with rfl | ⟨qs, q, rfl⟩
      · cases hX
      · rw [List.concat_eq_append, spine_snoc] at hX; cases hX
    | appFunction hf =>
      subst hX
      obtain ⟨P', hP, rfl⟩ := ih _ hf
      exact ⟨P' ++ [p], argStep_snoc hP p, by rw [spine_snoc]⟩
    | appArgument ha =>
      subst hX
      exact ⟨ps ++ [_], ⟨ps, [], p, _, ha, rfl, rfl⟩, by rw [spine_snoc]⟩

/-! ### (B) variable-headed spines -/

theorem spine_var_ne_lam (i : ℕ) (ps : List Term) (b : Term) : spine (.var i) ps ≠ .lam b := by
  rcases ps.eq_nil_or_concat with rfl | ⟨qs, q, rfl⟩
  · intro h; cases h
  · rw [List.concat_eq_append, spine_snoc]; intro h; cases h

theorem sn_var_snoc (i : ℕ) : ∀ (X : Term), StronglyNormalizable X → ∀ ps, X = spine (.var i) ps →
    ∀ a, StronglyNormalizable a → StronglyNormalizable (spine (.var i) (ps ++ [a])) := by
  intro X hX
  induction hX with
  | intro X _ ihX =>
    intro ps hXeq a ha
    induction ha with
    | intro a _ iha =>
      constructor
      intro Y hY
      rw [spine_snoc] at hY
      generalize hZ : spine (.var i) ps = Z at hY
      cases hY with
      | contract body arg => exact absurd hZ (spine_var_ne_lam i ps body)
      | appFunction hf =>
        subst hZ
        obtain ⟨P', _, rfl⟩ := step_var_spine i ps _ hf
        have := ihX _ (hXeq ▸ hf) P' rfl a (Acc.intro a ‹_›)
        rwa [spine_snoc] at this
      | appArgument ha' =>
        subst hZ
        have := iha _ ha'
        rwa [spine_snoc] at this

theorem sn_var_spine (i : ℕ) (P : List Term) (h : ∀ p ∈ P, StronglyNormalizable p) :
    StronglyNormalizable (spine (.var i) P) := by
  induction P using List.reverseRecOn with
  | nil => constructor; intro y hy; cases hy
  | append_singleton ps p ih =>
    have hps : ∀ q ∈ ps, StronglyNormalizable q := fun q hq => h q (by simp [hq])
    exact sn_var_snoc i _ (ih hps) ps rfl p (h p (by simp))

/-! ### (A) head expansion -/

theorem steps_spine {t t' : Term} (h : Steps t t') (P : List Term) : Steps (spine t P) (spine t' P) :=
  h.lift (fun x => spine x P) (fun _ _ hs => betaStep_spine hs P)

theorem sn_head_expansion_aux : ∀ (N : Term), StronglyNormalizable N → ∀ (X : Term),
    StronglyNormalizable X → ∀ (M : Term) (P : List Term), X = spine (Term.substitute 0 N M) P →
    StronglyNormalizable (spine (.app (.lam M) N) P) := by
  intro N hN
  induction hN with
  | intro N hNacc ihN =>
    intro X hX
    induction hX with
    | intro X hXacc ihX =>
      intro M P hXeq
      constructor
      intro Y hY
      rcases step_redex_spine M N P Y hY with h1 | ⟨M', hM, h1⟩ | ⟨N', hN', h1⟩ | ⟨P', hP, h1⟩
      · subst h1; rw [← hXeq]; exact Acc.intro X hXacc
      · subst h1
        exact ihX _ (hXeq ▸ betaStep_spine (betaStep_subst hM 0 N) P) M' P rfl
      · subst h1
        have hsteps : Steps X (spine (Term.substitute 0 N' M) P) :=
          hXeq ▸ steps_spine (steps_subst_arg hN' M 0) P
        exact ihN N' hN' _ (sn_of_steps (Acc.intro X hXacc) hsteps) M P rfl
      · subst h1
        obtain ⟨a, b, q, q', hq, rfl, rfl⟩ := hP
        exact ihX _ (hXeq ▸ betaStep_spine_arg _ a b hq) M _ rfl

theorem sn_head_expansion (M N : Term) (P : List Term)
    (hN : StronglyNormalizable N)
    (h : StronglyNormalizable (spine (Term.substitute 0 N M) P)) :
    StronglyNormalizable (spine (.app (.lam M) N) P) :=
  sn_head_expansion_aux N hN _ h M P rfl


/-! ## Part 1: head reduction toolkit -/



theorem sn_of_step {t t' : Term} (h : StronglyNormalizable t) (hs : BetaStep t t') : StronglyNormalizable t' := h.inv hs

theorem sn_of_rtg {t t' : Term} (h : StronglyNormalizable t) (hs : Relation.ReflTransGen BetaStep t t') : StronglyNormalizable t' := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => exact sn_of_step ih hs

/-- A head step whose contracted argument is strongly normalizing. -/
def HStep (T T' : Term) : Prop :=
  ∃ M N P, T = spine (.app (.lam M) N) P ∧ T' = spine (substitute 0 N M) P ∧ StronglyNormalizable N

/-- Head reduction with SN arguments. -/
def HR : Term → Term → Prop := Relation.ReflTransGen HStep

theorem HStep.spine {T T' : Term} (h : HStep T T') (Q : List Term) :
    HStep (Mo295380Proof.spine T Q) (Mo295380Proof.spine T' Q) := by
  obtain ⟨M, N, P, rfl, rfl, hN⟩ := h
  exact ⟨M, N, P ++ Q, by rw [spine_append], by rw [spine_append], hN⟩

theorem HR.spine {T T' : Term} (h : HR T T') (Q : List Term) :
    HR (Mo295380Proof.spine T Q) (Mo295380Proof.spine T' Q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hs.spine Q)

theorem HR.app {T T' : Term} (h : HR T T') (a : Term) : HR (Term.app T a) (Term.app T' a) := h.spine [a]

theorem HStep.sn {T T' : Term} (h : HStep T T') (h' : StronglyNormalizable T') : StronglyNormalizable T := by
  obtain ⟨M, N, P, rfl, rfl, hN⟩ := h
  exact sn_head_expansion M N P hN h'

theorem HR.sn {T T' : Term} (h : HR T T') (h' : StronglyNormalizable T') : StronglyNormalizable T := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact h'
  | head hs _ ih => exact hs.sn ih

theorem HStep.beta {T T' : Term} (h : HStep T T') : BetaStep T T' := by
  obtain ⟨M, N, P, rfl, rfl, _⟩ := h
  exact betaStep_spine (BetaStep.contract M N) P

theorem HR.rtg {T T' : Term} (h : HR T T') : Relation.ReflTransGen BetaStep T T' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail hs.beta

/-- The workhorse: contract a head redex. -/
theorem hr_beta {M N T : Term} (P : List Term) (hN : StronglyNormalizable N)
    (h : HR (Mo295380Proof.spine (substitute 0 N M) P) T) :
    HR (Mo295380Proof.spine (.app (.lam M) N) P) T :=
  Relation.ReflTransGen.head ⟨M, N, P, rfl, rfl, hN⟩ h

/-! ## Closedness bookkeeping -/

theorem Closed.mono {k k' : ℕ} {t : Term} (h : Closed k t) (hk : k ≤ k') : Closed k' t := by
  induction t generalizing k k' with
  | var i => exact lt_of_lt_of_le h hk
  | app f a ihf iha => exact ⟨ihf h.1 hk, iha h.2 hk⟩
  | lam b ih => exact ih h (by omega)

theorem Closed.shift0 {t : Term} (h : Closed 0 t) (a c : ℕ) : Term.shift a c t = t :=
  shift_closed h a c (Nat.zero_le _)

theorem Closed.subst0 {t : Term} (h : Closed 0 t) (j : ℕ) (r : Term) : Term.substitute j r t = t :=
  substitute_closed h j r (Nat.zero_le _)

/-- Normal forms (no step possible) are SN. -/
theorem sn_of_no_step {t : Term} (h : ∀ t', ¬ BetaStep t t') : StronglyNormalizable t :=
  Acc.intro t (fun y hy => absurd hy (h y))

theorem sn_app_var (i : ℕ) (P : List Term) (h : ∀ p ∈ P, StronglyNormalizable p) : StronglyNormalizable (spine ((Term.var i)) P) :=
  sn_var_spine i P h

theorem sn_var (i : ℕ) : StronglyNormalizable ((Term.var i)) := sn_var_spine i [] (by simp)


/-! ## Part 2: combinators and data -/

def I : Term := (Term.lam ((Term.var 0)))
/-- Scott zero / nil: λa b. a -/
def ZERO : Term := (Term.lam (Term.lam ((Term.var 1))))
/-- Scott successor value: λa b. b n -/
def SUCC (n : Term) : Term := (Term.lam (Term.lam (Term.app (((Term.var 0))) n)))
/-- Scott cons value: λa b. b h l -/
def CONS (h l : Term) : Term := (Term.lam (Term.lam (Term.app (Term.app (((Term.var 0))) h) l)))
/-- λn a b. b n -/
def SUCCC : Term := (Term.lam (Term.lam (Term.lam (Term.app (((Term.var 0))) (((Term.var 2)))))))
/-- λh l a b. b h l -/
def CONSC : Term := (Term.lam (Term.lam (Term.lam (Term.lam (Term.app (Term.app (((Term.var 0))) (((Term.var 3)))) (((Term.var 2))))))))
/-- λL. L ZERO (λh l. h) -/
def HEAD : Term := (Term.lam (Term.app (Term.app (((Term.var 0))) ZERO) (((Term.lam (Term.lam ((Term.var 1))))))))
/-- λL. L ZERO (λh l. l) -/
def TAIL : Term := (Term.lam (Term.app (Term.app (((Term.var 0))) ZERO) (((Term.lam (Term.lam ((Term.var 0))))))))

theorem I_closed : Closed 0 I := by simp [Closed, I]
theorem ZERO_closed : Closed 0 ZERO := by simp [Closed, ZERO]
theorem SUCCC_closed : Closed 0 SUCCC := by simp [Closed, SUCCC]
theorem CONSC_closed : Closed 0 CONSC := by simp [Closed, CONSC]
theorem HEAD_closed : Closed 0 HEAD := by simp [Closed, HEAD, ZERO]
theorem TAIL_closed : Closed 0 TAIL := by simp [Closed, TAIL, ZERO]
theorem SUCC_closed {n : Term} (h : Closed 0 n) : Closed 0 (SUCC n) := by
  simp only [Closed, SUCC]; exact ⟨by omega, h.mono (by omega)⟩
theorem CONS_closed {h l : Term} (hh : Closed 0 h) (hl : Closed 0 l) : Closed 0 (CONS h l) := by
  simp only [Closed, CONS]; exact ⟨⟨by omega, hh.mono (by omega)⟩, hl.mono (by omega)⟩

@[simp] theorem I_sub (j r) : substitute j r I = I := I_closed.subst0 j r
@[simp] theorem I_sh (a c) : shift a c I = I := I_closed.shift0 a c
@[simp] theorem ZERO_sub (j r) : substitute j r ZERO = ZERO := ZERO_closed.subst0 j r
@[simp] theorem ZERO_sh (a c) : shift a c ZERO = ZERO := ZERO_closed.shift0 a c
@[simp] theorem SUCCC_sub (j r) : substitute j r SUCCC = SUCCC := SUCCC_closed.subst0 j r
@[simp] theorem SUCCC_sh (a c) : shift a c SUCCC = SUCCC := SUCCC_closed.shift0 a c
@[simp] theorem CONSC_sub (j r) : substitute j r CONSC = CONSC := CONSC_closed.subst0 j r
@[simp] theorem CONSC_sh (a c) : shift a c CONSC = CONSC := CONSC_closed.shift0 a c
@[simp] theorem HEAD_sub (j r) : substitute j r HEAD = HEAD := HEAD_closed.subst0 j r
@[simp] theorem HEAD_sh (a c) : shift a c HEAD = HEAD := HEAD_closed.shift0 a c
@[simp] theorem TAIL_sub (j r) : substitute j r TAIL = TAIL := TAIL_closed.subst0 j r
@[simp] theorem TAIL_sh (a c) : shift a c TAIL = TAIL := TAIL_closed.shift0 a c

theorem sn_lam2 {M : Term} (h : StronglyNormalizable M) : StronglyNormalizable ((Term.lam (Term.lam M))) := sn_lam _ (sn_lam _ h)
theorem sn_ZERO : StronglyNormalizable ZERO := sn_lam2 (sn_var 1)
theorem sn_I : StronglyNormalizable I := sn_lam _ (sn_var 0)
theorem sn_SUCC {n : Term} (h : StronglyNormalizable n) : StronglyNormalizable (SUCC n) :=
  sn_lam2 (sn_var_spine 0 [n] (by simpa using h))
theorem sn_CONS {h l : Term} (hh : StronglyNormalizable h) (hl : StronglyNormalizable l) : StronglyNormalizable (CONS h l) :=
  sn_lam2 (sn_var_spine 0 [h, l] (by simp [hh, hl]))
theorem sn_SUCCC : StronglyNormalizable SUCCC := sn_lam _ (sn_lam2 (sn_var_spine 0 [(Term.var 2)] (by simp [sn_var])))
theorem sn_CONSC : StronglyNormalizable CONSC :=
  sn_lam2 (sn_lam2 (sn_var_spine 0 [(Term.var 3), (Term.var 2)] (by simp [sn_var])))
theorem sn_K1 : StronglyNormalizable ((Term.lam (Term.lam ((Term.var 1))))) := sn_lam2 (sn_var 1)
theorem sn_K0 : StronglyNormalizable ((Term.lam (Term.lam ((Term.var 0))))) := sn_lam2 (sn_var 0)
theorem sn_HEAD : StronglyNormalizable HEAD := sn_lam _ (sn_var_spine 0 [ZERO, (Term.lam (Term.lam ((Term.var 1))))] (by simp [sn_ZERO, sn_K1]))
theorem sn_TAIL : StronglyNormalizable TAIL := sn_lam _ (sn_var_spine 0 [ZERO, (Term.lam (Term.lam ((Term.var 0))))] (by simp [sn_ZERO, sn_K0]))

/-! Representations: a closed thunk head-reduces to a value whose parts represent the parts. -/

def RepN : Term → ℕ → Prop
  | T, 0 => HR T ZERO
  | T, n + 1 => ∃ T', Closed 0 T' ∧ HR T (SUCC T') ∧ RepN T' n

def RepL : Term → List ℕ → Prop
  | T, [] => HR T ZERO
  | T, x :: xs => ∃ h l, Closed 0 h ∧ Closed 0 l ∧ HR T (CONS h l) ∧ RepN h x ∧ RepL l xs

theorem RepN.pre {T T' : Term} {n : ℕ} (h : HR T T') (h' : RepN T' n) : RepN T n := by
  cases n with
  | zero => exact h.trans h'
  | succ n => obtain ⟨S, hS, hh, hr⟩ := h'; exact ⟨S, hS, h.trans hh, hr⟩

theorem RepL.pre {T T' : Term} {v : List ℕ} (h : HR T T') (h' : RepL T' v) : RepL T v := by
  cases v with
  | nil => exact h.trans h'
  | cons x xs => obtain ⟨a, b, ha, hb, hh, hr⟩ := h'; exact ⟨a, b, ha, hb, h.trans hh, hr⟩

theorem RepN.sn {T : Term} {n : ℕ} (h : RepN T n) : StronglyNormalizable T := by
  induction n generalizing T with
  | zero => exact HR.sn h sn_ZERO
  | succ n ih => obtain ⟨S, _, hh, hr⟩ := h; exact hh.sn (sn_SUCC (ih hr))

theorem RepL.sn {T : Term} {v : List ℕ} (h : RepL T v) : StronglyNormalizable T := by
  induction v generalizing T with
  | nil => exact HR.sn h sn_ZERO
  | cons x xs ih =>
    obtain ⟨a, b, _, _, hh, ha, hb⟩ := h; exact hh.sn (sn_CONS ha.sn (ih hb))

/-! Basic head computations. -/

theorem hr_I (X : Term) (P : List Term) (hX : StronglyNormalizable X) (hc : Closed 0 X) :
    HR (spine (Term.app I X) P) (spine X P) := by
  refine hr_beta P hX ?_
  simp [Term.substitute, hc.shift0]
  exact Relation.ReflTransGen.refl


theorem hr_ZERO (A B : Term) (P : List Term) (hA : StronglyNormalizable A) (hB : StronglyNormalizable B) (cA : Closed 0 A) :
    HR (spine (Term.app (Term.app ZERO A) B) P) (spine A P) := by
  refine hr_beta (B :: P) hA ?_
  simp only [ZERO, Term.substitute, cA.shift0]; simp
  refine hr_beta P hB ?_
  rw [cA.subst0]; exact Relation.ReflTransGen.refl

theorem hr_SUCC (n A B : Term) (P : List Term) (hA : StronglyNormalizable A) (hB : StronglyNormalizable B) (cn : Closed 0 n)
    (cB : Closed 0 B) : HR (spine (Term.app (Term.app (SUCC n) A) B) P) (spine (Term.app B n) P) := by
  refine hr_beta (B :: P) hA ?_
  simp only [SUCC, Term.substitute, cn.subst0]; simp
  refine hr_beta P hB ?_
  simp [Term.substitute, cn.subst0, cB.shift0] <;> exact Relation.ReflTransGen.refl

theorem hr_CONS (h l A B : Term) (P : List Term) (hA : StronglyNormalizable A) (hB : StronglyNormalizable B) (ch : Closed 0 h)
    (cl : Closed 0 l) (cB : Closed 0 B) :
    HR (spine (Term.app (Term.app (CONS h l) A) B) P) (spine (Term.app (Term.app B h) l) P) := by
  refine hr_beta (B :: P) hA ?_
  simp only [CONS, Term.substitute, ch.subst0, cl.subst0]; simp
  refine hr_beta P hB ?_
  simp [Term.substitute, ch.subst0, cl.subst0, cB.shift0] <;> exact Relation.ReflTransGen.refl

theorem K1_closed : Closed 0 ((Term.lam (Term.lam ((Term.var 1))))) := by simp [Closed]
theorem K0_closed : Closed 0 ((Term.lam (Term.lam ((Term.var 0))))) := by simp [Closed]

theorem hr_K1 (a b : Term) (P : List Term) (ha : StronglyNormalizable a) (hb : StronglyNormalizable b) (ca : Closed 0 a) :
    HR (spine (Term.app (Term.app (((Term.lam (Term.lam ((Term.var 1)))))) a) b) P) (spine a P) := by
  refine hr_beta (b :: P) ha ?_
  simp [Term.substitute, ca.shift0]
  refine hr_beta P hb ?_
  rw [ca.subst0]; exact Relation.ReflTransGen.refl

theorem hr_K0 (a b : Term) (P : List Term) (ha : StronglyNormalizable a) (hb : StronglyNormalizable b) (cb : Closed 0 b) :
    HR (spine (Term.app (Term.app (((Term.lam (Term.lam ((Term.var 0)))))) a) b) P) (spine b P) := by
  refine hr_beta (b :: P) ha ?_
  simp [Term.substitute]
  refine hr_beta P hb ?_
  simp [Term.substitute, cb.shift0] <;> exact Relation.ReflTransGen.refl

theorem RepN.closed_val {T : Term} {n : ℕ} (h : RepN T n) : True := trivial

theorem rep_HEAD {T : Term} {v : List ℕ} (hT : RepL T v) (cT : Closed 0 T) :
    RepN (Term.app HEAD T) v.headI := by
  have h1 : HR (Term.app HEAD T) (Term.app (Term.app T ZERO) (((Term.lam (Term.lam ((Term.var 1))))))) := by
    refine hr_beta [] hT.sn ?_
    simp [Term.substitute, cT.shift0] <;> exact Relation.ReflTransGen.refl
  cases v with
  | nil =>
    refine RepN.pre (h1.trans ((HR.spine hT [ZERO, (Term.lam (Term.lam ((Term.var 1))))]).trans ?_)) Relation.ReflTransGen.refl
    exact hr_ZERO ZERO _ [] sn_ZERO sn_K1 ZERO_closed
  | cons x xs =>
    obtain ⟨a, b, ca, cb, hh, ha, hb⟩ := hT
    refine RepN.pre (h1.trans ((HR.spine hh [ZERO, (Term.lam (Term.lam ((Term.var 1))))]).trans ?_)) ha
    exact (hr_CONS a b ZERO _ [] sn_ZERO sn_K1 ca cb K1_closed).trans
      (hr_K1 a b [] ha.sn hb.sn ca)

theorem rep_TAIL {T : Term} {v : List ℕ} (hT : RepL T v) (cT : Closed 0 T) :
    RepL (Term.app TAIL T) v.tail := by
  have h1 : HR (Term.app TAIL T) (Term.app (Term.app T ZERO) (((Term.lam (Term.lam ((Term.var 0))))))) := by
    refine hr_beta [] hT.sn ?_
    simp [Term.substitute, cT.shift0] <;> exact Relation.ReflTransGen.refl
  cases v with
  | nil =>
    refine RepL.pre (h1.trans ((HR.spine hT [ZERO, (Term.lam (Term.lam ((Term.var 0))))]).trans ?_)) Relation.ReflTransGen.refl
    exact hr_ZERO ZERO _ [] sn_ZERO sn_K0 ZERO_closed
  | cons x xs =>
    obtain ⟨a, b, ca, cb, hh, ha, hb⟩ := hT
    refine RepL.pre (h1.trans ((HR.spine hh [ZERO, (Term.lam (Term.lam ((Term.var 0))))]).trans ?_)) hb
    exact (hr_CONS a b ZERO _ [] sn_ZERO sn_K0 ca cb K0_closed).trans
      (hr_K0 a b [] ha.sn hb.sn cb)

theorem hr_CONSC (h l : Term) (P : List Term) (hh : StronglyNormalizable h) (hl : StronglyNormalizable l) (ch : Closed 0 h)
    (cl : Closed 0 l) : HR (spine (Term.app (Term.app CONSC h) l) P) (spine (CONS h l) P) := by
  refine hr_beta (l :: P) hh ?_
  simp [CONSC, Term.substitute, ch.shift0]
  refine hr_beta P hl ?_
  simp [Term.substitute, ch.subst0, cl.shift0, CONS] <;> exact Relation.ReflTransGen.refl

theorem hr_SUCCC (n : Term) (P : List Term) (hn : StronglyNormalizable n) (cn : Closed 0 n) :
    HR (spine (Term.app SUCCC n) P) (spine (SUCC n) P) := by
  refine hr_beta P hn ?_
  simp [SUCCC, Term.substitute, cn.shift0, SUCC] <;> exact Relation.ReflTransGen.refl


/-! ## Part 3: the compiler. Every compiled code is `λt L. …` where all applications are
headed by the token `t` (or another variable), so unused code never computes. At run time
`t := I`. -/

open Turing.ToPartrec

/-- Case branch for zero: λt' L'. t' F t' (t' TAIL L') -/
def caseA (F : Term) : Term := (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 1))) F) (((Term.var 1)))) ((Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0))))))))
/-- Case branch for successor: λy t' L'. t' G t' (t' CONSC y (t' TAIL L')) -/
def caseB (G : Term) : Term :=
  (Term.lam (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 1))) G) (((Term.var 1)))) ((Term.app (Term.app (Term.app (((Term.var 1))) CONSC) (((Term.var 2)))) ((Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0)))))))))))
/-- Loop body: λw t L. t (t HEAD (t F t L)) A' B' w t, with
A' = λw' t'. t' TAIL (t' F t' L) and B' = λy w' t'. w' w' t' (t' TAIL (t' F t' L)). -/
def fixA (F : Term) : Term := (Term.lam (Term.lam (Term.app (Term.app (((Term.var 0))) TAIL) ((Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) (((Term.var 2))))))))
def fixB (F : Term) : Term := (Term.lam (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 1))) (((Term.var 1)))) (((Term.var 0)))) ((Term.app (Term.app (((Term.var 0))) TAIL) ((Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) (((Term.var 3)))))))))))
def fixW (F : Term) : Term :=
  (Term.lam (Term.lam (Term.lam (Term.app (Term.app (Term.app (Term.app (Term.app (((Term.var 1))) ((Term.app (Term.app (((Term.var 1))) HEAD) ((Term.app (Term.app (Term.app (((Term.var 1))) F) (((Term.var 1)))) (((Term.var 0)))))))) (fixA F)) (fixB F)) (((Term.var 2)))) (((Term.var 1)))))))

def compile : Code → Term
  | .zero' => (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 1))) CONSC) ZERO) (((Term.var 0))))))
  | .succ => (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 1))) CONSC) ((Term.app (Term.app (((Term.var 1))) SUCCC) ((Term.app (Term.app (((Term.var 1))) HEAD) (((Term.var 0)))))))) ZERO)))
  | .tail => (Term.lam (Term.lam (Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0))))))
  | .cons f fs => (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 1))) CONSC) ((Term.app (Term.app (((Term.var 1))) HEAD) ((Term.app (Term.app (Term.app (((Term.var 1))) (compile f)) (((Term.var 1)))) (((Term.var 0)))))))) ((Term.app (Term.app (Term.app (((Term.var 1))) (compile fs)) (((Term.var 1)))) (((Term.var 0))))))))
  | .comp f g => (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 1))) (compile f)) (((Term.var 1)))) ((Term.app (Term.app (Term.app (((Term.var 1))) (compile g)) (((Term.var 1)))) (((Term.var 0))))))))
  | .case f g => (Term.lam (Term.lam (Term.app (Term.app (Term.app (Term.app (Term.app (((Term.var 1))) ((Term.app (Term.app (((Term.var 1))) HEAD) (((Term.var 0)))))) (caseA (compile f))) (caseB (compile g))) (((Term.var 1)))) (((Term.var 0))))))
  | .fix f => (Term.lam (Term.lam (Term.app (Term.app (Term.app (Term.app (((Term.var 1))) (fixW (compile f))) (fixW (compile f))) (((Term.var 1)))) (((Term.var 0))))))

theorem compile_closed (c : Code) : Closed 0 (compile c) := by
  induction c with
  | zero' => simp [compile, Closed, CONSC_closed.mono, ZERO_closed.mono]
  | succ => simp [compile, Closed, CONSC_closed.mono, ZERO_closed.mono, SUCCC_closed.mono,
      HEAD_closed.mono]
  | tail => simp [compile, Closed, TAIL_closed.mono]
  | cons f fs ihf ihfs => simp [compile, Closed, CONSC_closed.mono, HEAD_closed.mono,
      ihf.mono, ihfs.mono]
  | comp f g ihf ihg => simp [compile, Closed, ihf.mono, ihg.mono]
  | case f g ihf ihg => simp [compile, Closed, caseA, caseB, HEAD_closed.mono, TAIL_closed.mono,
      CONSC_closed.mono, ihf.mono, ihg.mono]
  | fix f ihf => simp [compile, Closed, fixW, fixA, fixB, HEAD_closed.mono, TAIL_closed.mono,
      ihf.mono]

theorem sn_sp (i : ℕ) (P : List Term) (h : ∀ p ∈ P, StronglyNormalizable p) : StronglyNormalizable (spine ((Term.var i)) P) := sn_var_spine i P h

theorem sn_fixW (F : Term) (hF : StronglyNormalizable F) : StronglyNormalizable (fixW F) := by
  refine sn_lam _ (sn_lam2 (sn_sp 1 [Term.app (Term.app (((Term.var 1))) HEAD) ((Term.app (Term.app (Term.app (((Term.var 1))) F) (((Term.var 1)))) (((Term.var 0))))), fixA F, fixB F, (Term.var 2), (Term.var 1)] ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨sn_sp 1 [HEAD, Term.app (Term.app (Term.app (((Term.var 1))) F) (((Term.var 1)))) (((Term.var 0)))] ?_, ?_, ?_, sn_var 2, sn_var 1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨sn_HEAD, sn_sp 1 [F, (Term.var 1), (Term.var 0)] (by simp [hF, sn_var])⟩
  · refine sn_lam2 (sn_sp 0 [TAIL, Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) (((Term.var 2)))] ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨sn_TAIL, sn_sp 0 [F, (Term.var 0), (Term.var 2)] (by simp [hF, sn_var])⟩
  · refine sn_lam _ (sn_lam2 (sn_sp 1 [(Term.var 1), (Term.var 0), Term.app (Term.app (((Term.var 0))) TAIL) ((Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) (((Term.var 3)))))] ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨sn_var 1, sn_var 0, sn_sp 0 [TAIL, Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) (((Term.var 3)))] ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨sn_TAIL, sn_sp 0 [F, (Term.var 0), (Term.var 3)] (by simp [hF, sn_var])⟩

theorem compile_sn (c : Code) : StronglyNormalizable (compile c) := by
  induction c with
  | zero' =>
    exact sn_lam2 (sn_sp 1 [CONSC, ZERO, (Term.var 0)] (by simp [sn_CONSC, sn_ZERO, sn_var]))
  | succ =>
    exact sn_lam2 (sn_sp 1 [CONSC, Term.app (Term.app (((Term.var 1))) SUCCC) ((Term.app (Term.app (((Term.var 1))) HEAD) (((Term.var 0))))), ZERO] (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨sn_CONSC, sn_sp 1 [SUCCC, Term.app (Term.app (((Term.var 1))) HEAD) (((Term.var 0)))] ?_, sn_ZERO⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨sn_SUCCC, sn_sp 1 [HEAD, (Term.var 0)] (by simp [sn_HEAD, sn_var])⟩))
  | tail => exact sn_lam2 (sn_sp 1 [TAIL, (Term.var 0)] (by simp [sn_TAIL, sn_var]))
  | cons f fs ihf ihfs =>
    refine sn_lam2 (sn_sp 1 [CONSC, Term.app (Term.app (((Term.var 1))) HEAD) ((Term.app (Term.app (Term.app (((Term.var 1))) (compile f)) (((Term.var 1)))) (((Term.var 0))))),
      Term.app (Term.app (Term.app (((Term.var 1))) (compile fs)) (((Term.var 1)))) (((Term.var 0)))] ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨sn_CONSC, sn_sp 1 [HEAD, Term.app (Term.app (Term.app (((Term.var 1))) (compile f)) (((Term.var 1)))) (((Term.var 0)))] ?_,
      sn_sp 1 [compile fs, (Term.var 1), (Term.var 0)] (by simp [ihfs, sn_var])⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨sn_HEAD, sn_sp 1 [compile f, (Term.var 1), (Term.var 0)] (by simp [ihf, sn_var])⟩
  | comp f g ihf ihg =>
    refine sn_lam2 (sn_sp 1 [compile f, (Term.var 1), Term.app (Term.app (Term.app (((Term.var 1))) (compile g)) (((Term.var 1)))) (((Term.var 0)))] ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ihf, sn_var 1, sn_sp 1 [compile g, (Term.var 1), (Term.var 0)] (by simp [ihg, sn_var])⟩
  | case f g ihf ihg =>
    refine sn_lam2 (sn_sp 1 [Term.app (Term.app (((Term.var 1))) HEAD) (((Term.var 0))), caseA (compile f), caseB (compile g), (Term.var 1), (Term.var 0)] ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨sn_sp 1 [HEAD, (Term.var 0)] (by simp [sn_HEAD, sn_var]), ?_, ?_, sn_var 1, sn_var 0⟩
    · refine sn_lam2 (sn_sp 1 [compile f, (Term.var 1), Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0)))] ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨ihf, sn_var 1, sn_sp 1 [TAIL, (Term.var 0)] (by simp [sn_TAIL, sn_var])⟩
    · refine sn_lam _ (sn_lam2 (sn_sp 1 [compile g, (Term.var 1),
        Term.app (Term.app (Term.app (((Term.var 1))) CONSC) (((Term.var 2)))) ((Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0)))))] ?_))
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨ihg, sn_var 1, sn_sp 1 [CONSC, (Term.var 2), Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0)))] ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨sn_CONSC, sn_var 2, sn_sp 1 [TAIL, (Term.var 0)] (by simp [sn_TAIL, sn_var])⟩
  | fix f ihf => exact sn_lam2 (sn_sp 1 [fixW (compile f), fixW (compile f), (Term.var 1), (Term.var 0)]
      (by simp [sn_fixW _ ihf, sn_var]))


/-! ## Part 4: correctness of the compiler -/

theorem rtg_refl {T : Term} : HR T T := Relation.ReflTransGen.refl

/-- Entering a compiled code: `compile c   I   L` contracts the two outer binders. -/
theorem hr_enter (body L : Term) (cL : Closed 0 L) (hL : StronglyNormalizable L) (T : Term)
    (h : HR (substitute 0 L (substitute 1 I body)) T) : HR (Term.app (Term.app (((Term.lam (Term.lam body)))) I) L) T := by
  refine hr_beta [L] sn_I ?_
  simp only [Term.substitute, spine]
  exact hr_beta [] hL h

theorem correct_zero' (v w : List ℕ) (hw : w ∈ Code.zero'.eval v) (L : Term) (cL : Closed 0 L)
    (hL : RepL L v) : RepL (Term.app (Term.app (compile .zero') I) L) w := by
  simp [Code.eval] at hw; subst hw
  refine RepL.pre (T' := CONS ZERO L) ?_ ⟨ZERO, L, ZERO_closed, cL, rtg_refl, rtg_refl, hL⟩
  refine hr_enter _ L cL hL.sn _ ?_
  simp [Term.substitute, cL.shift0]
  refine (hr_I CONSC [ZERO, L] sn_CONSC CONSC_closed).trans ?_
  exact hr_CONSC ZERO L [] sn_ZERO hL.sn ZERO_closed cL


theorem cl_app {a b : Term} (ha : Closed 0 a) (hb : Closed 0 b) : Closed 0 (Term.app a b) := ⟨ha, hb⟩

theorem caseA_closed {F : Term} (hF : Closed 0 F) : Closed 0 (caseA F) := by
  simp [caseA, Closed, hF.mono, TAIL_closed.mono]
theorem caseB_closed {F : Term} (hF : Closed 0 F) : Closed 0 (caseB F) := by
  simp [caseB, Closed, hF.mono, TAIL_closed.mono, CONSC_closed.mono]
theorem fixW_closed {F : Term} (hF : Closed 0 F) : Closed 0 (fixW F) := by
  simp [fixW, fixA, fixB, Closed, hF.mono, TAIL_closed.mono, HEAD_closed.mono]

theorem sn_caseA {F : Term} (hF : StronglyNormalizable F) : StronglyNormalizable (caseA F) := by
  refine sn_lam2 (sn_sp 1 [F, (Term.var 1), Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0)))] ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hF, sn_var 1, sn_sp 1 [TAIL, (Term.var 0)] (by simp [sn_TAIL, sn_var])⟩

theorem sn_caseB {G : Term} (hG : StronglyNormalizable G) : StronglyNormalizable (caseB G) := by
  refine sn_lam _ (sn_lam2 (sn_sp 1 [G, (Term.var 1), Term.app (Term.app (Term.app (((Term.var 1))) CONSC) (((Term.var 2)))) ((Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0)))))] ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hG, sn_var 1, sn_sp 1 [CONSC, (Term.var 2), Term.app (Term.app (((Term.var 1))) TAIL) (((Term.var 0)))] ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨sn_CONSC, sn_var 2, sn_sp 1 [TAIL, (Term.var 0)] (by simp [sn_TAIL, sn_var])⟩

/-- Running a compiled code through the token. -/
theorem hr_run (F X : Term) (P : List Term) (cF : Closed 0 F) (hF : StronglyNormalizable F) :
    HR (spine (Term.app (Term.app (Term.app I F) I) X) P) (spine (Term.app (Term.app F I) X) P) := by
  have := hr_I F (I :: X :: P) hF cF
  simpa [spine] using this

theorem correct_succ (v w : List ℕ) (hw : w ∈ Code.succ.eval v) (L : Term) (cL : Closed 0 L)
    (hL : RepL L v) : RepL (Term.app (Term.app (compile .succ) I) L) w := by
  simp [Code.eval] at hw; subst hw
  have cH : Closed 0 (Term.app (Term.app I HEAD) L) := cl_app (cl_app I_closed HEAD_closed) cL
  have rH : RepN (Term.app (Term.app I HEAD) L) v.headI := RepN.pre (hr_I HEAD [L] sn_HEAD HEAD_closed)
    (rep_HEAD hL cL)
  set X := Term.app (Term.app I SUCCC) ((Term.app (Term.app I HEAD) L)) with hX
  have cX : Closed 0 X := cl_app (cl_app I_closed SUCCC_closed) cH
  have rX : RepN X (v.headI + 1) := ⟨_, cH, (hr_I SUCCC [_] sn_SUCCC SUCCC_closed).trans
      (hr_SUCCC _ [] rH.sn cH), rH⟩
  refine RepL.pre (T' := CONS X ZERO) ?_ ⟨X, ZERO, cX, ZERO_closed, rtg_refl, rX, rtg_refl⟩
  refine hr_enter _ L cL hL.sn _ ?_
  simp [Term.substitute, cL.shift0]
  refine (hr_I CONSC [X, ZERO] sn_CONSC CONSC_closed).trans ?_
  exact hr_CONSC X ZERO [] rX.sn sn_ZERO cX ZERO_closed

theorem correct_tail (v w : List ℕ) (hw : w ∈ Code.tail.eval v) (L : Term) (cL : Closed 0 L)
    (hL : RepL L v) : RepL (Term.app (Term.app (compile .tail) I) L) w := by
  simp [Code.eval] at hw; subst hw
  refine RepL.pre ?_ (rep_TAIL hL cL)
  refine hr_enter _ L cL hL.sn _ ?_
  simp [Term.substitute, cL.shift0]
  exact hr_I TAIL [L] sn_TAIL TAIL_closed


def Correct (c : Code) : Prop :=
  ∀ v w, w ∈ c.eval v → ∀ L, Closed 0 L → RepL L v → RepL (Term.app (Term.app (compile c) I) L) w

theorem closed_run (c : Code) {L : Term} (cL : Closed 0 L) : Closed 0 (Term.app (Term.app (Term.app I (compile c)) I) L) :=
  cl_app (cl_app (cl_app I_closed (compile_closed c)) I_closed) cL

theorem rep_run {c : Code} (ih : Correct c) {v w : List ℕ} (hw : w ∈ c.eval v) {L : Term}
    (cL : Closed 0 L) (hL : RepL L v) : RepL (Term.app (Term.app (Term.app I (compile c)) I) L) w :=
  RepL.pre (hr_run (compile c) L [] (compile_closed c) (compile_sn c)) (ih v w hw L cL hL)

theorem correct_comp (f g : Code) (ihf : Correct f) (ihg : Correct g) : Correct (.comp f g) := by
  intro v w hw L cL hL
  have hw' : w ∈ (g.eval v).bind f.eval := hw
  obtain ⟨u, hu, hw⟩ := Part.mem_bind_iff.mp hw'
  have cY := closed_run g cL
  have rY := rep_run ihg hu cL hL
  refine RepL.pre ?_ (ihf u w hw _ cY rY)
  refine hr_enter _ L cL hL.sn _ ?_
  simp [Term.substitute, cL.shift0, (compile_closed f).shift0, (compile_closed f).subst0,
    (compile_closed g).shift0, (compile_closed g).subst0]
  exact hr_run (compile f) _ [] (compile_closed f) (compile_sn f)

theorem correct_cons (f fs : Code) (ihf : Correct f) (ihfs : Correct fs) :
    Correct (.cons f fs) := by
  intro v w hw L cL hL
  simp only [Code.eval, Part.bind_eq_bind, Part.mem_bind_iff, Part.mem_some_iff] at hw
  obtain ⟨n, hn, ns, hns, hw⟩ := hw
  rw [Part.pure_eq_some, Part.mem_some_iff] at hw; subst hw
  have cA := closed_run f cL
  have rA := rep_run ihf hn cL hL
  set X := Term.app (Term.app I HEAD) ((Term.app (Term.app (Term.app I (compile f)) I) L)) with hX
  have cX : Closed 0 X := cl_app (cl_app I_closed HEAD_closed) cA
  have rX : RepN X n.headI := RepN.pre (hr_I HEAD [_] sn_HEAD HEAD_closed) (rep_HEAD rA cA)
  have cY := closed_run fs cL
  have rY := rep_run ihfs hns cL hL
  refine RepL.pre (T' := CONS X (Term.app (Term.app (Term.app I (compile fs)) I) L)) ?_
    ⟨X, _, cX, cY, rtg_refl, rX, rY⟩
  refine hr_enter _ L cL hL.sn _ ?_
  simp [Term.substitute, cL.shift0, (compile_closed f).shift0, (compile_closed f).subst0,
    (compile_closed fs).shift0, (compile_closed fs).subst0]
  refine (hr_I CONSC [X, _] sn_CONSC CONSC_closed).trans ?_
  exact hr_CONSC X _ [] rX.sn rY.sn cX cY


theorem correct_case (f g : Code) (ihf : Correct f) (ihg : Correct g) : Correct (.case f g) := by
  intro v w hw L cL hL
  have cF := compile_closed f
  have cG := compile_closed g
  set A := caseA (compile f) with hA
  set B := caseB (compile g) with hB
  have cA : Closed 0 A := caseA_closed cF
  have cB : Closed 0 B := caseB_closed cG
  have sA : StronglyNormalizable A := sn_caseA (compile_sn f)
  have sB : StronglyNormalizable B := sn_caseB (compile_sn g)
  have cH : Closed 0 (Term.app (Term.app I HEAD) L) := cl_app (cl_app I_closed HEAD_closed) cL
  have rH : RepN (Term.app (Term.app I HEAD) L) v.headI := RepN.pre (hr_I HEAD [L] sn_HEAD HEAD_closed)
    (rep_HEAD hL cL)
  have cT : Closed 0 (Term.app (Term.app I TAIL) L) := cl_app (cl_app I_closed TAIL_closed) cL
  have rT : RepL (Term.app (Term.app I TAIL) L) v.tail := RepL.pre (hr_I TAIL [L] sn_TAIL TAIL_closed)
    (rep_TAIL hL cL)
  -- enter and dispatch on the head
  have h0 : HR (Term.app (Term.app (compile (.case f g)) I) L) (spine (Term.app (Term.app I HEAD) L) [A, B, I, L]) := by
    refine hr_enter _ L cL hL.sn _ ?_
    simp [Term.substitute, cL.shift0, cF.shift0, cF.subst0, cG.shift0, cG.subst0, caseA, caseB,
      hA, hB]
    exact hr_I (Term.app (Term.app I HEAD) L) [A, B, I, L] rH.sn cH
  simp only [Code.eval] at hw
  rcases hv : v.headI with _ | y
  · rw [hv] at hw rH
    have h1 : HR (spine (Term.app (Term.app I HEAD) L) [A, B, I, L]) (spine A [I, L]) :=
      (HR.spine rH [A, B, I, L]).trans (hr_ZERO A B [I, L] sA sB cA)
    refine RepL.pre (h0.trans h1) ?_
    have h2 : HR (spine A [I, L]) (Term.app (Term.app (Term.app I (compile f)) I) ((Term.app (Term.app I TAIL) L))) := by
      show HR (Term.app (Term.app A I) L) _
      refine hr_enter _ L cL hL.sn _ ?_
      simp [Term.substitute, cL.shift0, cF.shift0, cF.subst0]
      exact rtg_refl
    exact RepL.pre (h2.trans (hr_run (compile f) _ [] cF (compile_sn f))) (ihf _ w hw _ cT rT)
  · rw [hv] at hw rH
    obtain ⟨Y, cY, hY, rY⟩ := rH
    have h1 : HR (spine (Term.app (Term.app I HEAD) L) [A, B, I, L]) (spine (Term.app B Y) [I, L]) :=
      (HR.spine hY [A, B, I, L]).trans (hr_SUCC Y A B [I, L] sA sB cY cB)
    refine RepL.pre (h0.trans h1) ?_
    set Z := Term.app (Term.app (Term.app I CONSC) Y) ((Term.app (Term.app I TAIL) L)) with hZ
    have cZ : Closed 0 Z := cl_app (cl_app (cl_app I_closed CONSC_closed) cY) cT
    have rZ : RepL Z (y :: v.tail) := by
      refine RepL.pre ((hr_I CONSC [Y, Term.app (Term.app I TAIL) L] sn_CONSC CONSC_closed).trans
        (hr_CONSC Y _ [] rY.sn rT.sn cY cT)) ⟨Y, _, cY, cT, rtg_refl, rY, rT⟩
    have h2 : HR (spine (Term.app B Y) [I, L]) (Term.app (Term.app (Term.app I (compile g)) I) Z) := by
      show HR (Term.app (Term.app (Term.app B Y) I) L) _
      refine hr_beta [I, L] rY.sn ?_
      simp [hB, caseB, Term.substitute, cY.shift0, cG.shift0, cG.subst0, spine]
      refine hr_enter _ L cL hL.sn _ ?_
      simp [Term.substitute, cL.shift0, cY.shift0, cY.subst0, cG.shift0, cG.subst0]
      exact rtg_refl
    exact RepL.pre (h2.trans (hr_run (compile g) _ [] cG (compile_sn g))) (ihg _ w hw _ cZ rZ)


def fixA' (F L : Term) : Term := (Term.lam (Term.lam (Term.app (Term.app (((Term.var 0))) TAIL) ((Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) L)))))
def fixB' (F L : Term) : Term := (Term.lam (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 1))) (((Term.var 1)))) (((Term.var 0)))) ((Term.app (Term.app (((Term.var 0))) TAIL) ((Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) L))))))))

theorem fixA'_closed {F L : Term} (cF : Closed 0 F) (cL : Closed 0 L) : Closed 0 (fixA' F L) := by
  simp [fixA', Closed, cF.mono, cL.mono, TAIL_closed.mono]
theorem fixB'_closed {F L : Term} (cF : Closed 0 F) (cL : Closed 0 L) : Closed 0 (fixB' F L) := by
  simp [fixB', Closed, cF.mono, cL.mono, TAIL_closed.mono]
theorem sn_fixA' {F L : Term} (hF : StronglyNormalizable F) (hL : StronglyNormalizable L) : StronglyNormalizable (fixA' F L) := by
  refine sn_lam2 (sn_sp 0 [TAIL, Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) L] ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨sn_TAIL, sn_sp 0 [F, (Term.var 0), L] (by simp [hF, hL, sn_var])⟩
theorem sn_fixB' {F L : Term} (hF : StronglyNormalizable F) (hL : StronglyNormalizable L) : StronglyNormalizable (fixB' F L) := by
  refine sn_lam _ (sn_lam2 (sn_sp 1 [(Term.var 1), (Term.var 0), Term.app (Term.app (((Term.var 0))) TAIL) ((Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) L))] ?_))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨sn_var 1, sn_var 0, sn_sp 0 [TAIL, Term.app (Term.app (Term.app (((Term.var 0))) F) (((Term.var 0)))) L] ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨sn_TAIL, sn_sp 0 [F, (Term.var 0), L] (by simp [hF, hL, sn_var])⟩

theorem loop_unfold (F L : Term) (cF : Closed 0 F) (sF : StronglyNormalizable F) (cL : Closed 0 L) (sL : StronglyNormalizable L)
    (sH : StronglyNormalizable (Term.app (Term.app I HEAD) ((Term.app (Term.app (Term.app I F) I) L)))) :
    HR (Term.app (Term.app (Term.app (fixW F) (fixW F)) I) L)
      (spine (Term.app (Term.app I HEAD) ((Term.app (Term.app (Term.app I F) I) L))) [fixA' F L, fixB' F L, fixW F, I]) := by
  have cW := fixW_closed cF
  refine hr_beta [I, L] (sn_fixW F sF) ?_
  simp only [spine]
  conv => lhs; rw [fixW]
  simp only [Term.substitute]
  refine hr_enter _ L cL sL _ ?_
  simp [Term.substitute, Term.shift, cL.shift0, cL.subst0, cF.shift0, cF.subst0, cW.shift0,
    cW.subst0, fixA, fixB, fixA', fixB']
  have cH : Closed 0 (Term.app (Term.app I HEAD) ((Term.app (Term.app (Term.app I F) I) L))) :=
    cl_app (cl_app I_closed HEAD_closed) (cl_app (cl_app (cl_app I_closed cF) I_closed) cL)
  exact hr_I _ [fixA' F L, fixB' F L, fixW F, I] sH cH

theorem correct_fix (f : Code) (ihf : Correct f) : Correct (.fix f) := by
  have cF := compile_closed f
  have sF := compile_sn f
  set W := fixW (compile f) with hW
  have cW : Closed 0 W := fixW_closed cF
  have sW : StronglyNormalizable W := sn_fixW _ sF
  -- the loop invariant
  have loop : ∀ v w, w ∈ (Code.fix f).eval v → ∀ L, Closed 0 L → RepL L v →
      RepL (Term.app (Term.app (Term.app W W) I) L) w := by
    intro v w hw
    simp only [Code.eval] at hw
    refine PFun.fixInduction' (C := fun v => ∀ L, Closed 0 L → RepL L v → RepL (Term.app (Term.app (Term.app W W) I) L) w)
      hw ?_ ?_
    · intro a hb L cL hL
      rw [Part.mem_map_iff] at hb
      obtain ⟨u, hu, hφ⟩ := hb
      have h0 : u.headI = 0 := by by_contra hne; simp [hne] at hφ
      have hwu : w = u.tail := by simp [h0] at hφ; exact hφ.symm
      have cR := closed_run f cL
      have rR := rep_run ihf hu cL hL
      have cH : Closed 0 (Term.app (Term.app I HEAD) ((Term.app (Term.app (Term.app I (compile f)) I) L))) := cl_app (cl_app I_closed HEAD_closed) cR
      have rH : RepN (Term.app (Term.app I HEAD) ((Term.app (Term.app (Term.app I (compile f)) I) L))) u.headI :=
        RepN.pre (hr_I HEAD [_] sn_HEAD HEAD_closed) (rep_HEAD rR cR)
      have u0 := loop_unfold (compile f) L cF sF cL hL.sn rH.sn
      rw [h0] at rH
      refine RepL.pre (u0.trans ((HR.spine rH _).trans ?_)) (hwu ▸ rep_TAIL rR cR)
      refine (hr_ZERO _ _ [W, I] (sn_fixA' sF hL.sn) (sn_fixB' sF hL.sn)
        (fixA'_closed cF cL)).trans ?_
      show HR (Term.app (Term.app (fixA' (compile f) L) W) I) _
      refine hr_beta [I] sW ?_
      simp [fixA', Term.substitute, cL.subst0, cF.subst0, spine]
      refine hr_beta [] sn_I ?_
      simp [Term.substitute, cL.subst0, cF.subst0, spine]
      exact hr_I TAIL [_] sn_TAIL TAIL_closed
    · intro a a1 _ hb ih L cL hL
      rw [Part.mem_map_iff] at hb
      obtain ⟨u, hu, hφ⟩ := hb
      have h0 : u.headI ≠ 0 := by intro h; simp [h] at hφ
      have hwu : a1 = u.tail := by simp [h0] at hφ; exact hφ.symm
      have cR := closed_run f cL
      have rR := rep_run ihf hu cL hL
      have cH : Closed 0 (Term.app (Term.app I HEAD) ((Term.app (Term.app (Term.app I (compile f)) I) L))) := cl_app (cl_app I_closed HEAD_closed) cR
      have rH : RepN (Term.app (Term.app I HEAD) ((Term.app (Term.app (Term.app I (compile f)) I) L))) u.headI :=
        RepN.pre (hr_I HEAD [_] sn_HEAD HEAD_closed) (rep_HEAD rR cR)
      have u0 := loop_unfold (compile f) L cF sF cL hL.sn rH.sn
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hk] at rH
      obtain ⟨Y, cY, hY, rY⟩ := rH
      set L1 := Term.app (Term.app I TAIL) ((Term.app (Term.app (Term.app I (compile f)) I) L)) with hL1
      have cL1 : Closed 0 L1 := cl_app (cl_app I_closed TAIL_closed) cR
      have rL1 : RepL L1 a1 := hwu ▸ RepL.pre (hr_I TAIL [_] sn_TAIL TAIL_closed) (rep_TAIL rR cR)
      refine RepL.pre (u0.trans ((HR.spine hY _).trans ?_)) (ih L1 cL1 rL1)
      refine (hr_SUCC Y _ _ [W, I] (sn_fixA' sF hL.sn) (sn_fixB' sF hL.sn) cY
        (fixB'_closed cF cL)).trans ?_
      show HR (Term.app (Term.app (Term.app (fixB' (compile f) L) Y) W) I) _
      refine hr_beta [W, I] rY.sn ?_
      simp [fixB', Term.substitute, cL.subst0, cF.subst0, spine]
      refine hr_beta [I] sW ?_
      simp [Term.substitute, cL.subst0, cF.subst0, cW.shift0, spine]
      refine hr_beta [] sn_I ?_
      simp [Term.substitute, cL.subst0, cF.subst0, cW.subst0, spine]
      exact rtg_refl
  intro v w hw L cL hL
  refine RepL.pre ?_ (loop v w hw L cL hL)
  refine hr_enter _ L cL hL.sn _ ?_
  simp only [compile, Term.substitute, Term.shift, cL.shift0, (fixW_closed cF).subst0, I_sub, I_sh]
  simp
  rw [cL.shift0]
  exact hr_I W [W, I, L] sW cW


theorem compile_correct (c : Code) : Correct c := by
  induction c with
  | zero' => exact fun v w hw L cL hL => correct_zero' v w hw L cL hL
  | succ => exact fun v w hw L cL hL => correct_succ v w hw L cL hL
  | tail => exact fun v w hw L cL hL => correct_tail v w hw L cL hL
  | cons f fs ihf ihfs => exact correct_cons f fs ihf ihfs
  | comp f g ihf ihg => exact correct_comp f g ihf ihg
  | case f g ihf ihg => exact correct_case f g ihf ihg
  | fix f ihf => exact correct_fix f ihf

/-! ## Part 5: input and output -/

theorem shift_zero_amount : ∀ (t : Term) (c : ℕ), Term.shift 0 c t = t
  | .var i, c => by simp [Term.shift]
  | .app f a, c => by simp [Term.shift, shift_zero_amount f, shift_zero_amount a]
  | .lam b, c => by simp [Term.shift, shift_zero_amount b]

theorem subst_shift1 (x N : Term) : substitute 0 x (Term.shift 1 0 N) = N := by
  have := subst_shift_cancel x 0 N 0 0 le_rfl (by omega)
  simpa [shift_zero_amount] using this

/-- `ZERO A B → A` for any `A` (not necessarily closed). -/
theorem hr_ZERO' (A B : Term) (P : List Term) (hA : StronglyNormalizable A) (hB : StronglyNormalizable B) :
    HR (spine (Term.app (Term.app ZERO A) B) P) (spine A P) := by
  refine hr_beta (B :: P) hA ?_
  simp only [ZERO, Term.substitute]; simp
  refine hr_beta P hB ?_
  rw [subst_shift1]; exact rtg_refl

theorem hr_SUCC' (n A B : Term) (P : List Term) (hA : StronglyNormalizable A) (hB : StronglyNormalizable B) (cn : Closed 0 n) :
    HR (spine (Term.app (Term.app (SUCC n) A) B) P) (spine (Term.app B n) P) := by
  refine hr_beta (B :: P) hA ?_
  simp only [SUCC, Term.substitute, cn.subst0]; simp
  refine hr_beta P hB ?_
  simp [Term.substitute, cn.subst0, shift_zero_amount] <;> exact rtg_refl

/-- Church numeral to Scott numeral: `c_n SUCCC ZERO`. -/
def iterS : ℕ → Term
  | 0 => ZERO
  | n + 1 => Term.app SUCCC (iterS n)

theorem iterS_closed : ∀ n, Closed 0 (iterS n)
  | 0 => ZERO_closed
  | n + 1 => cl_app SUCCC_closed (iterS_closed n)

theorem rep_iterS : ∀ n, RepN (iterS n) n
  | 0 => rtg_refl
  | n + 1 => ⟨iterS n, iterS_closed n, hr_SUCCC (iterS n) [] (rep_iterS n).sn (iterS_closed n),
      rep_iterS n⟩

theorem numeralBody_subst (n : ℕ) :
    substitute 0 ZERO (substitute 1 SUCCC (numeralBody n)) = iterS n := by
  induction n with
  | zero => simp [numeralBody, Term.substitute, iterS]
  | succ n ih => simp [numeralBody, Term.substitute, iterS, ih]

theorem sn_numeralBody : ∀ n, StronglyNormalizable (numeralBody n)
  | 0 => sn_var 0
  | n + 1 => sn_var_spine 1 [numeralBody n] (by simp [sn_numeralBody n])

theorem sn_church (n : ℕ) : StronglyNormalizable (churchNumeral n) := sn_lam2 (sn_numeralBody n)

theorem church_closed (n : ℕ) : Closed 0 (churchNumeral n) := by
  have : ∀ n, Closed 2 (numeralBody n) := by
    intro n; induction n with
    | zero => simp [numeralBody, Closed]
    | succ n ih => exact ⟨by simp [Closed], ih⟩
  exact this n

theorem rep_church_in (n : ℕ) : RepN (Term.app (Term.app (churchNumeral n) SUCCC) ZERO) n := by
  refine RepN.pre ?_ (rep_iterS n)
  refine hr_beta [ZERO] sn_SUCCC ?_
  simp only [churchNumeral, Term.substitute, spine]
  refine hr_beta [] sn_ZERO ?_
  rw [numeralBody_subst]; exact rtg_refl

/-- Scott numeral to Church numeral body: `R R m s z`. -/
def Z0 : Term := (Term.lam ((Term.var 1)))
def S0 : Term := (Term.lam (Term.lam (Term.app (((Term.var 3))) ((Term.app (Term.app (Term.app (Term.app (((Term.var 0))) (((Term.var 0)))) (((Term.var 1)))) (((Term.var 3)))) (((Term.var 2))))))))
def R : Term := (Term.lam (Term.lam (Term.lam (Term.lam (Term.app (Term.app (Term.app (((Term.var 2))) Z0) S0) (((Term.var 3))))))))

theorem R_closed : Closed 0 R := by simp [R, Z0, S0, Closed]
theorem sn_Z0 : StronglyNormalizable Z0 := sn_lam _ (sn_var 1)
theorem sn_S0 : StronglyNormalizable S0 := by
  refine sn_lam2 (sn_var_spine 3 [Term.app (Term.app (Term.app (Term.app (((Term.var 0))) (((Term.var 0)))) (((Term.var 1)))) (((Term.var 3)))) (((Term.var 2)))] ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
  exact sn_var_spine 0 [(Term.var 0), (Term.var 1), (Term.var 3), (Term.var 2)] (by simp [sn_var])
theorem sn_R : StronglyNormalizable R := by
  refine sn_lam2 (sn_lam2 (sn_var_spine 2 [Z0, S0, (Term.var 3)] ?_))
  simp [sn_Z0, sn_S0, sn_var]

theorem hr_R_enter (M : Term) (cM : Closed 0 M) (sM : StronglyNormalizable M) :
    HR (Term.app (Term.app (Term.app (Term.app R R) M) (((Term.var 1)))) (((Term.var 0)))) (Term.app (Term.app (Term.app M Z0) S0) R) := by
  refine hr_beta [M, (Term.var 1), (Term.var 0)] sn_R ?_
  simp [R, Z0, S0, Term.substitute, spine]
  refine hr_beta [(Term.var 1), (Term.var 0)] sM ?_
  simp [Term.substitute, spine, cM.shift0, R_closed.shift0]
  refine hr_beta [(Term.var 0)] (sn_var 1) ?_
  simp [Term.substitute, spine, cM.shift0, cM.subst0, R_closed.shift0, R_closed.subst0]
  refine hr_beta [] (sn_var 0) ?_
  simp [Term.substitute, spine, cM.shift0, cM.subst0, R_closed.shift0, R_closed.subst0]
  exact rtg_refl

theorem output_ok : ∀ (m : ℕ) (M : Term), Closed 0 M → RepN M m →
    StronglyNormalizable (Term.app (Term.app (Term.app (Term.app R R) M) (((Term.var 1)))) (((Term.var 0)))) ∧ Steps (Term.app (Term.app (Term.app (Term.app R R) M) (((Term.var 1)))) (((Term.var 0)))) (numeralBody m)
  | 0, M, cM, hM => by
    have h : HR (Term.app (Term.app (Term.app (Term.app R R) M) (((Term.var 1)))) (((Term.var 0)))) ((Term.var 0)) := by
      refine (hr_R_enter M cM hM.sn).trans ?_
      refine (HR.spine hM [Z0, S0, R]).trans ?_
      refine (hr_ZERO' Z0 S0 [R] sn_Z0 sn_S0).trans ?_
      show HR (Term.app Z0 R) _
      refine hr_beta [] sn_R ?_
      simp [Term.substitute] <;> exact rtg_refl
    exact ⟨h.sn (sn_var 0), h.rtg⟩
  | m + 1, M, cM, hM => by
    obtain ⟨Y, cY, hY, rY⟩ := hM
    have h : HR (Term.app (Term.app (Term.app (Term.app R R) M) (((Term.var 1)))) (((Term.var 0)))) (Term.app (((Term.var 1))) ((Term.app (Term.app (Term.app (Term.app R R) Y) (((Term.var 1)))) (((Term.var 0)))))) := by
      refine (hr_R_enter M cM (HR.sn hY (sn_SUCC rY.sn))).trans ?_
      refine (HR.spine hY [Z0, S0, R]).trans ?_
      refine (hr_SUCC' Y Z0 S0 [R] sn_Z0 sn_S0 cY).trans ?_
      show HR (Term.app (Term.app S0 Y) R) _
      refine hr_beta [R] rY.sn ?_
      simp [S0, Term.substitute, spine, cY.shift0, cY.subst0]
      refine hr_beta [] sn_R ?_
      simp [Term.substitute, spine, cY.shift0, cY.subst0, R_closed.shift0]
      exact rtg_refl
    obtain ⟨ihs, ihr⟩ := output_ok m Y cY rY
    refine ⟨h.sn (sn_var_spine 1 [_] (by simpa using ihs)), h.rtg.trans ?_⟩
    exact steps_app Relation.ReflTransGen.refl ihr


/-! ## Part 6: the program and the main theorem -/

def prog (c : Code) : Term :=
  (Term.lam (Term.lam (Term.lam (Term.app (Term.app (Term.app (Term.app R R) ((Term.app HEAD ((Term.app (Term.app (compile c) I) ((Term.app (Term.app CONSC ((Term.app (Term.app (((Term.var 2))) SUCCC) ZERO))) ZERO))))))) (((Term.var 1)))) (((Term.var 0)))))))

theorem prog_ok (c : Code) (n m : ℕ) (h : [m] ∈ c.eval [n]) :
    StronglyNormalizable (Term.app (prog c) (churchNumeral n)) ∧ Steps (Term.app (prog c) (churchNumeral n)) (churchNumeral m) := by
  have cc := church_closed n
  have cC := compile_closed c
  set N0 := Term.app (Term.app (churchNumeral n) SUCCC) ZERO with hN0
  have cN0 : Closed 0 N0 := cl_app (cl_app cc SUCCC_closed) ZERO_closed
  have rN0 : RepN N0 n := rep_church_in n
  set X0 := Term.app (Term.app CONSC N0) ZERO with hX0
  have cX0 : Closed 0 X0 := cl_app (cl_app CONSC_closed cN0) ZERO_closed
  have rX0 : RepL X0 [n] := RepL.pre (hr_CONSC N0 ZERO [] rN0.sn sn_ZERO cN0 ZERO_closed)
    ⟨N0, ZERO, cN0, ZERO_closed, rtg_refl, rN0, rtg_refl⟩
  have rRun := compile_correct c [n] [m] h X0 cX0 rX0
  have cRun : Closed 0 (Term.app (Term.app (compile c) I) X0) := cl_app (cl_app cC I_closed) cX0
  set M := Term.app HEAD ((Term.app (Term.app (compile c) I) X0)) with hM
  have cM : Closed 0 M := cl_app HEAD_closed cRun
  have rM : RepN M m := by simpa using rep_HEAD rRun cRun
  obtain ⟨sB, stB⟩ := output_ok m M cM rM
  have hsub : substitute 0 (churchNumeral n) ((Term.lam (Term.lam (Term.app (Term.app (Term.app (Term.app R R) ((Term.app HEAD ((Term.app (Term.app (compile c) I) ((Term.app (Term.app CONSC ((Term.app (Term.app (((Term.var 2))) SUCCC) ZERO))) ZERO))))))) (((Term.var 1)))) (((Term.var 0))))))) =
      (Term.lam (Term.lam (Term.app (Term.app (Term.app (Term.app R R) M) (((Term.var 1)))) (((Term.var 0)))))) := by
    simp [Term.substitute, cc.shift0, cC.subst0, R_closed.subst0, hM, hX0, hN0]
  refine ⟨?_, ?_⟩
  · have := sn_head_expansion _ (churchNumeral n) [] (sn_church n)
      (by rw [spine, hsub]; exact sn_lam2 sB)
    simpa [spine, prog] using this
  · refine Relation.ReflTransGen.head (BetaStep.contract _ _) ?_
    rw [hsub]
    exact steps_lam (steps_lam stB)

theorem main_thm :
    ∀ f : ℕ → ℕ, Computable f →
      ∃ program : Term, ∀ n : ℕ,
        let application := Term.app program (churchNumeral n)
        StronglyNormalizable application ∧
          Relation.ReflTransGen BetaStep application (churchNumeral (f n)) := by
  intro f hf
  have hp : Nat.Partrec' fun v : List.Vector ℕ 1 => (f v.head : Part ℕ) :=
    Nat.Partrec'.part_iff₁.2 hf
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code hp
  refine ⟨prog c, fun n => ?_⟩
  have h : [f n] ∈ c.eval [n] := by
    have := hc ⟨[n], rfl⟩
    simp only at this
    rw [this]
    have e : List.Vector.head (⟨[n], rfl⟩ : List.Vector ℕ 1) = n := rfl
    simp [e]
  exact prog_ok c n (f n) h

end Mo295380Proof

theorem OMA.solution : type_of% @OMA.S_mo_295380.main := Mo295380Proof.main_thm
