import OMAStatements.S_mo_346013

namespace OMA.S_mo_346013.Proof

open OMA.S_mo_346013

/-! ### Part 1: Classical First-Order Logic in `L_∈` -/

lemma consEnv_liftRen {α : Type} (ρ : Nat → α) (x : α) (f : Nat → Nat) :
    (fun n => consEnv ρ x (liftRen f n)) = consEnv (fun k => ρ (f k)) x := by
  funext n
  cases n with
  | zero => rfl
  | succ k => rfl

lemma Sat_ren (M : SetStruct) (φ : Formula) :
    ∀ (ρ : Nat → M.Dom) (f : Nat → Nat),
      Sat M ρ (ren f φ) ↔ Sat M (fun n => ρ (f n)) φ := by
  induction φ with
  | mem i j => intro _ _; exact Iff.rfl
  | eq i j => intro _ _; exact Iff.rfl
  | bot => intro _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro ρ f
    exact ⟨fun h hφ => (ihψ ρ f).mp (h ((ihφ ρ f).mpr hφ)),
           fun h hφ => (ihψ ρ f).mpr (h ((ihφ ρ f).mp hφ))⟩
  | all φ ih =>
    intro ρ f
    constructor
    · intro h x
      have h1 := (ih (consEnv ρ x) (liftRen f)).mp (h x)
      rw [consEnv_liftRen] at h1
      exact h1
    · intro h x
      have h1 : Sat M (fun n => consEnv ρ x (liftRen f n)) φ := by
        rw [consEnv_liftRen]; exact h x
      exact (ih (consEnv ρ x) (liftRen f)).mpr h1

lemma part1_soundness (Γ : Formula → Prop) (φ : Formula) (hprov : Provable Γ φ) :
    ∀ (M : SetStruct), Models M Γ → ∀ (ρ : Nat → M.Dom), Sat M ρ φ := by
  induction hprov with
  | ax h => intro M hM ρ; exact hM _ h ρ
  | k _ _ => intro _ _ _ h1 _; exact h1
  | s _ _ _ => intro _ _ _ h1 h2 h3; exact h1 h3 (h2 h3)
  | dn φ =>
    intro M _ ρ hnn
    exact Classical.byContradiction (fun hn => hnn hn)
  | all_inst φ k =>
    intro M _ ρ hall
    have h1 : Sat M (consEnv ρ (ρ k)) φ := hall (ρ k)
    have heq : (fun n => ρ (inst0 k n)) = consEnv ρ (ρ k) := by
      funext n; cases n <;> rfl
    rw [Sat_ren, heq]
    exact h1
  | all_dist φ ψ =>
    intro M _ ρ h1 h2 x
    exact h1 x (h2 x)
  | all_vac φ =>
    intro M _ ρ hφ x
    rw [Sat_ren]
    exact hφ
  | mp _ _ ih1 ih2 =>
    intro M hM ρ
    exact ih1 M hM ρ (ih2 M hM ρ)
  | gen _ ih =>
    intro M hM ρ x
    exact ih M hM (consEnv ρ x)
  | eq_refl i => intro _ _ _; rfl
  | eq_symm i j => intro _ _ _ h; exact h.symm
  | eq_trans i j k => intro _ _ _ h1 h2; exact h1.trans h2
  | eq_mem_left i j k => intro _ _ _ heq hmem; dsimp [Sat] at heq hmem ⊢; rw [← heq]; exact hmem
  | eq_mem_right i j k => intro _ _ _ heq hmem; dsimp [Sat] at heq hmem ⊢; rw [← heq]; exact hmem

lemma provable_imp_refl (Γ : Formula → Prop) (φ : Formula) :
    Provable Γ (Formula.imp φ φ) :=
  Provable.mp (Provable.mp (Provable.s φ (Formula.imp φ φ) φ) (Provable.k φ (Formula.imp φ φ)))
    (Provable.k φ φ)

lemma provable_imp_trans {Γ : Formula → Prop} {φ ψ χ : Formula}
    (h1 : Provable Γ (Formula.imp φ ψ)) (h2 : Provable Γ (Formula.imp ψ χ)) :
    Provable Γ (Formula.imp φ χ) :=
  Provable.mp (Provable.mp (Provable.s φ ψ χ) (Provable.mp (Provable.k _ φ) h2)) h1

lemma part1_deduction (Γ : Formula → Prop) (φ ψ : Formula)
    (hclosed : ren shift1 φ = φ) (hprov : Provable (addAxiom Γ φ) ψ) :
    Provable Γ (Formula.imp φ ψ) := by
  induction hprov with
  | @ax χ h =>
    cases h with
    | inl hΓ => exact Provable.mp (Provable.k χ φ) (Provable.ax hΓ)
    | inr hEq => subst hEq; exact provable_imp_refl Γ χ
  | k a b => exact Provable.mp (Provable.k _ φ) (Provable.k a b)
  | s a b c => exact Provable.mp (Provable.k _ φ) (Provable.s a b c)
  | dn a => exact Provable.mp (Provable.k _ φ) (Provable.dn a)
  | all_inst a k => exact Provable.mp (Provable.k _ φ) (Provable.all_inst a k)
  | all_dist a b => exact Provable.mp (Provable.k _ φ) (Provable.all_dist a b)
  | all_vac a => exact Provable.mp (Provable.k _ φ) (Provable.all_vac a)
  | mp _ _ ih1 ih2 => exact Provable.mp (Provable.mp (Provable.s φ _ _) ih1) ih2
  | @gen χ _ ih =>
    have h1 : Provable Γ (Formula.imp (Formula.all φ) (Formula.all χ)) :=
      Provable.mp (Provable.all_dist φ χ) (Provable.gen ih)
    have h2 : Provable Γ (Formula.imp φ (Formula.all φ)) := by
      have hv := Provable.all_vac (Γ := Γ) φ
      rw [hclosed] at hv
      exact hv
    exact provable_imp_trans h2 h1
  | eq_refl i => exact Provable.mp (Provable.k _ φ) (Provable.eq_refl i)
  | eq_symm i j => exact Provable.mp (Provable.k _ φ) (Provable.eq_symm i j)
  | eq_trans i j k => exact Provable.mp (Provable.k _ φ) (Provable.eq_trans i j k)
  | eq_mem_left i j k => exact Provable.mp (Provable.k _ φ) (Provable.eq_mem_left i j k)
  | eq_mem_right i j k => exact Provable.mp (Provable.k _ φ) (Provable.eq_mem_right i j k)

lemma part1_reductio (Γ : Formula → Prop) (σ : Formula)
    (hclosed : ren shift1 σ = σ) (hincons : ¬ IsConsistent (addAxiom Γ (neg σ))) :
    Provable Γ σ := by
  have hbot : Provable (addAxiom Γ (neg σ)) Formula.bot :=
    Classical.byContradiction (fun h => hincons h)
  have hclosed_neg : ren shift1 (neg σ) = neg σ := by
    dsimp [neg, ren]; rw [hclosed]
  have hnn : Provable Γ (neg (neg σ)) := part1_deduction Γ (neg σ) Formula.bot hclosed_neg hbot
  exact Provable.mp (Provable.dn σ) hnn

/-! ### Part 2: `Δ_0`-Absoluteness and Set-Model Satisfaction Absoluteness -/

lemma consEnv_comp {α β : Type} (f : α → β) (ρ : Nat → α) (x : α) :
    (fun n => f (consEnv ρ x n)) = consEnv (fun n => f (ρ n)) (f x) := by
  funext n; cases n <;> rfl

lemma part2_delta0_abs {M N : SetStruct} (e : TransitiveEmb M N) (φ : Formula)
    (hd0 : IsDelta0 φ) :
    ∀ (ρ : Nat → M.Dom), Sat M ρ φ ↔ Sat N (fun n => e.toFun (ρ n)) φ := by
  induction hd0 with
  | mem i j => intro ρ; exact e.mem_iff (ρ i) (ρ j)
  | eq i j =>
    intro ρ
    exact ⟨fun h => congrArg e.toFun h, fun h => e.inj _ _ h⟩
  | bot => intro _; exact Iff.rfl
  | imp _ _ ih1 ih2 =>
    intro ρ
    exact ⟨fun h h1 => (ih2 ρ).mp (h ((ih1 ρ).mpr h1)),
           fun h h1 => (ih2 ρ).mpr (h ((ih1 ρ).mp h1))⟩
  | @ball k ψ _ ih =>
    intro ρ
    constructor
    · intro h y hy
      rcases e.downward (ρ k) y hy with ⟨x, rfl⟩
      have hx : M.mem x (ρ k) := (e.mem_iff x (ρ k)).mpr hy
      have hsat := (ih (consEnv ρ x)).mp (h x hx)
      rw [consEnv_comp] at hsat
      exact hsat
    · intro h x hx
      have hy : N.mem (e.toFun x) (e.toFun (ρ k)) := (e.mem_iff x (ρ k)).mp hx
      have hsat := h (e.toFun x) hy
      rw [← consEnv_comp] at hsat
      exact (ih (consEnv ρ x)).mpr hsat

lemma part2_setModel_abs {M N : SetStruct} (e : SetModelPreserving M N) (φ : Formula) :
    ∀ (ρ : Nat → M.Dom), Sat M ρ φ ↔ Sat N (fun n => e.toFun (ρ n)) φ := by
  induction φ with
  | mem i j => intro ρ; exact e.mem_iff (ρ i) (ρ j)
  | eq i j =>
    intro ρ
    exact ⟨fun h => congrArg e.toFun h, fun h => by
      have h1 := congrArg e.invFun h
      rw [e.left_inv, e.left_inv] at h1
      exact h1⟩
  | bot => intro _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro ρ
    exact ⟨fun h h1 => (ihψ ρ).mp (h ((ihφ ρ).mpr h1)),
           fun h h1 => (ihψ ρ).mpr (h ((ihφ ρ).mp h1))⟩
  | all φ ih =>
    intro ρ
    constructor
    · intro h y
      have hsat := (ih (consEnv ρ (e.invFun y))).mp (h (e.invFun y))
      rw [consEnv_comp, e.right_inv] at hsat
      exact hsat
    · intro h x
      have hsat := h (e.toFun x)
      rw [← consEnv_comp] at hsat
      exact (ih (consEnv ρ x)).mpr hsat

/-! ### Part 3: Concrete Levy Collapse `Col(ω, X)` (Zero AC) -/

def freshNat {X : Type} : List (Nat × X) → Nat
  | [] => 0
  | (n, _) :: rest => Nat.max (n + 1) (freshNat rest)

lemma freshNat_gt {X : Type} (l : List (Nat × X)) (n : Nat) (x : X)
    (hmem : (n, x) ∈ l) : n < freshNat l := by
  induction l with
  | nil => exact nomatch hmem
  | cons head rest ih =>
    cases head with | mk m y =>
    simp only [freshNat]
    cases List.mem_cons.mp hmem with
    | inl h =>
      cases h
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_left _ _)
    | inr h =>
      exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right _ _)

lemma part3_ran_dense (X : Type) (x : X) : IsDense (colPoset X) (colRanDense X x) := by
  intro p
  let n := freshNat p.val
  have hfunc : IsFunc ((n, x) :: p.val) := by
    intro m a b ha hb
    cases List.mem_cons.mp ha with
    | inl ha0 =>
      cases ha0
      cases List.mem_cons.mp hb with
      | inl hb0 => cases hb0; rfl
      | inr hbp => exact absurd (freshNat_gt p.val n b hbp) (Nat.lt_irrefl n)
    | inr hap =>
      cases List.mem_cons.mp hb with
      | inl hb0 =>
        cases hb0
        exact absurd (freshNat_gt p.val n a hap) (Nat.lt_irrefl n)
      | inr hbp => exact p.func m a b hap hbp
  exact ⟨⟨(n, x) :: p.val, hfunc⟩, fun _ h => List.mem_cons_of_mem _ h, n, List.mem_cons_self ..⟩

lemma part3_dom_dense (X : Type) (hne : Nonempty X) (n : Nat) :
    IsDense (colPoset X) (colDomDense X n) := by
  intro p
  by_cases hdom : ∃ x : X, (n, x) ∈ p.val
  · exact ⟨p, (colPoset X).le_refl p, hdom⟩
  · rcases hne with ⟨x0⟩
    have hfunc : IsFunc ((n, x0) :: p.val) := by
      intro m a b ha hb
      cases List.mem_cons.mp ha with
      | inl ha0 =>
        cases ha0
        cases List.mem_cons.mp hb with
        | inl hb0 => cases hb0; rfl
        | inr hbp => exact absurd ⟨b, hbp⟩ hdom
      | inr hap =>
        cases List.mem_cons.mp hb with
        | inl hb0 => cases hb0; exact absurd ⟨a, hap⟩ hdom
        | inr hbp => exact p.func m a b hap hbp
    exact ⟨⟨(n, x0) :: p.val, hfunc⟩, fun _ h => List.mem_cons_of_mem _ h, x0, List.mem_cons_self ..⟩

lemma part3_generic_countable (X : Type) (G : (colPoset X).Cond → Prop)
    (hG : IsFilter (colPoset X) G)
    (hran : ∀ x : X, ∃ p : ColCond X, G p ∧ colRanDense X x p) :
    IsCountableRel X (genericRel G) := by
  refine ⟨?_, ?_⟩
  · intro n x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩
    rcases hG.compat p q hp hq with ⟨r, _, hrp, hrq⟩
    exact r.func n x y (hrp (n, x) hpx) (hrq (n, y) hqy)
  · intro x
    rcases hran x with ⟨p, hp, n, hpn⟩
    exact ⟨n, p, hp, hpn⟩

/-! ### Part 4: Cohen Forcing Semantics & Soundness of Classical FOL -/

lemma regClose_mono {P : Poset} {A : P.Cond → Prop} {p q : P.Cond}
    (hqp : P.le q p) (hp : regClose P A p) : regClose P A q :=
  fun r hrq hnr => hp r (P.le_trans r q p hrq hqp) hnr

lemma regClose_of {P : Poset} {A : P.Cond → Prop} {p : P.Cond}
    (hmono : ∀ {a b : P.Cond}, P.le b a → A a → A b) (hA : A p) :
    regClose P A p :=
  fun q hqp hnq => hnq q (P.le_refl q) (hmono hqp hA)

lemma part4_mono {P : Poset} (I : ForcingInterp P) (φ : Formula) :
    ∀ (p q : P.Cond) (ρ : Nat → I.Dom), P.le q p → Forces I p ρ φ → Forces I q ρ φ := by
  induction φ with
  | mem i j => intro p q ρ hqp hp; exact regClose_mono hqp hp
  | eq i j => intro p q ρ hqp hp; exact regClose_mono hqp hp
  | bot => intro _ _ _ _ h; exact h
  | imp φ ψ _ _ =>
    intro p q ρ hqp hp r hrq hrφ
    exact hp r (P.le_trans r q p hrq hqp) hrφ
  | all φ ih =>
    intro p q ρ hqp hp x
    exact ih p q (consEnv ρ x) hqp (hp x)

lemma part4_dn {P : Poset} (I : ForcingInterp P) (φ : Formula) :
    ∀ (p : P.Cond) (ρ : Nat → I.Dom), Forces I p ρ (neg (neg φ)) ↔ Forces I p ρ φ := by
  induction φ with
  | mem i j =>
    intro p ρ
    constructor
    · intro hnn q hqp hnq
      exact hnn q hqp (fun r hrq hrA => hrA r (P.le_refl r) (fun s hsr hsA =>
        hnq s (P.le_trans s r q hsr hrq) hsA))
    · intro hp q hqp hnq
      exact hnq q (P.le_refl q) (regClose_mono hqp hp)
  | eq i j =>
    intro p ρ
    constructor
    · intro hnn q hqp hnq
      exact hnn q hqp (fun r hrq hrA => hrA r (P.le_refl r) (fun s hsr hsA =>
        hnq s (P.le_trans s r q hsr hrq) hsA))
    · intro hp q hqp hnq
      exact hnq q (P.le_refl q) (regClose_mono hqp hp)
  | bot =>
    intro p ρ
    exact ⟨fun hnn => hnn p (P.le_refl p) (fun _ _ h => h), fun h => False.elim h⟩
  | imp φ ψ _ ihψ =>
    intro p ρ
    constructor
    · intro hnn q hqp hqφ
      apply (ihψ q ρ).mp
      intro r hrq hrnψ
      exact hnn r (P.le_trans r q p hrq hqp) (fun s hsr hsφψ =>
        hrnψ s hsr (hsφψ s (P.le_refl s) (part4_mono I φ q s ρ (P.le_trans s r q hsr hrq) hqφ)))
    · intro hp q hqp hnq
      exact hnq q (P.le_refl q) (part4_mono I (Formula.imp φ ψ) p q ρ hqp hp)
  | all φ ih =>
    intro p ρ
    constructor
    · intro hnn x
      apply (ih p (consEnv ρ x)).mp
      intro q hqp hnq
      exact hnn q hqp (fun r hrq hrall => hnq r hrq (hrall x))
    · intro hp q hqp hnq
      exact hnq q (P.le_refl q) (part4_mono I (Formula.all φ) p q ρ hqp hp)

lemma Forces_ren {P : Poset} (I : ForcingInterp P) (φ : Formula) :
    ∀ (p : P.Cond) (ρ : Nat → I.Dom) (f : Nat → Nat),
      Forces I p ρ (ren f φ) ↔ Forces I p (fun n => ρ (f n)) φ := by
  induction φ with
  | mem i j => intro _ _ _; exact Iff.rfl
  | eq i j => intro _ _ _; exact Iff.rfl
  | bot => intro _ _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro p ρ f
    exact ⟨fun h q hqp hqφ => (ihψ q ρ f).mp (h q hqp ((ihφ q ρ f).mpr hqφ)),
           fun h q hqp hqφ => (ihψ q ρ f).mpr (h q hqp ((ihφ q ρ f).mp hqφ))⟩
  | all φ ih =>
    intro p ρ f
    constructor
    · intro h x
      have h1 := (ih p (consEnv ρ x) (liftRen f)).mp (h x)
      rw [consEnv_liftRen] at h1
      exact h1
    · intro h x
      have h1 : Forces I p (fun n => consEnv ρ x (liftRen f n)) φ := by
        rw [consEnv_liftRen]; exact h x
      exact (ih p (consEnv ρ x) (liftRen f)).mpr h1

lemma part4_soundness {P : Poset} (I : ForcingInterp P) (Γ : Formula → Prop) (φ : Formula)
    (hprov : Provable Γ φ) (hΓ : ForcesTheory I Γ) :
    ∀ (p : P.Cond) (ρ : Nat → I.Dom), Forces I p ρ φ := by
  induction hprov with
  | ax h => exact hΓ _ h
  | k φ ψ =>
    intro p ρ q hqp hqφ r hrq _
    exact part4_mono I φ q r ρ hrq hqφ
  | s φ ψ χ =>
    intro p ρ q hqp hq1 r hrq hq2 s hsr hsφ
    exact hq1 s (P.le_trans s r q hsr hrq) hsφ s (P.le_refl s) (hq2 s hsr hsφ)
  | dn φ =>
    intro p ρ q _ hqnn
    exact (part4_dn I φ q ρ).mp hqnn
  | all_inst φ k =>
    intro p ρ q _ hqall
    have h1 : Forces I q (consEnv ρ (ρ k)) φ := hqall (ρ k)
    have heq : (fun n => ρ (inst0 k n)) = consEnv ρ (ρ k) := by
      funext n; cases n <;> rfl
    rw [Forces_ren, heq]
    exact h1
  | all_dist φ ψ =>
    intro p ρ q _ hq1 r hrq hq2 x
    exact hq1 x r hrq (hq2 x)
  | all_vac φ =>
    intro p ρ q _ hqφ x
    rw [Forces_ren]
    exact hqφ
  | mp _ _ ih1 ih2 =>
    intro p ρ
    exact ih1 p ρ p (P.le_refl p) (ih2 p ρ)
  | gen _ ih =>
    intro p ρ x
    exact ih p (consEnv ρ x)
  | eq_refl i =>
    intro p ρ
    exact regClose_of (fun h => I.eq_mono h) (I.eq_refl p (ρ i))
  | eq_symm i j =>
    intro p ρ q _ hqij r hrq hnr
    exact hqij r hrq (fun s hsr hsij => hnr s hsr (I.eq_symm hsij))
  | eq_trans i j k =>
    intro p ρ q _ hqij r hrq hrjk s hsr hns
    exact hqij s (P.le_trans s r q hsr hrq) (fun t hts htij =>
      hrjk t (P.le_trans t s r hts hsr) (fun u hut hujk =>
        hns u (P.le_trans u t s hut hts) (I.eq_trans (I.eq_mono hut htij) hujk)))
  | eq_mem_left i j k =>
    intro p ρ q _ hqij r hrq hrik s hsr hns
    exact hqij s (P.le_trans s r q hsr hrq) (fun t hts htij =>
      hrik t (P.le_trans t s r hts hsr) (fun u hut huik =>
        hns u (P.le_trans u t s hut hts) (I.eq_mem_left (I.eq_mono hut htij) huik)))
  | eq_mem_right i j k =>
    intro p ρ q _ hqij r hrq hrki s hsr hns
    exact hqij s (P.le_trans s r q hsr hrq) (fun t hts htij =>
      hrki t (P.le_trans t s r hts hsr) (fun u hut huki =>
        hns u (P.le_trans u t s hut hts) (I.eq_mem_right (I.eq_mono hut htij) huki)))

/-! ### Part 5: MO-346013 Transfer Theorem & Concrete Witnesses -/

lemma part5_refutation (ZF : Formula → Prop) (τ : Formula) {P : Poset} (I : ForcingInterp P)
    (hτ : Provable ZF τ) (hZF : ForcesTheory I ZF) :
    ¬ (∀ (p : P.Cond) (ρ : Nat → I.Dom), Forces I p ρ (neg τ)) := by
  intro hneg
  have h1 : Forces I P.top (fun _ => I.base) τ := part4_soundness I ZF τ hτ hZF P.top (fun _ => I.base)
  exact hneg P.top (fun _ => I.base) P.top (P.le_refl P.top) h1

lemma part5_transfer (ZF : Formula → Prop) (σ τ : Formula)
    (hclosed : ren shift1 σ = σ)
    (hτ : Provable ZF τ)
    (hrefl : IsConsistent (addAxiom ZF (neg σ)) →
      ∃ (M : SetStruct) (I : ForcingInterp (colPoset M.Dom)),
        ForcesTheory I ZF ∧
        ∀ (p : (colPoset M.Dom).Cond) (ρ : Nat → I.Dom), Forces I p ρ (neg τ)) :
    Provable ZF σ := by
  apply part1_reductio ZF σ hclosed
  intro hcons
  rcases hrefl hcons with ⟨M, I, hZF, hneg⟩
  exact part5_refutation ZF τ I hτ hZF hneg

def witnessEmb : TransitiveEmb bool2Struct fin3Struct where
  toFun := fun b => match b with | false => ⟨0, by decide⟩ | true => ⟨1, by decide⟩
  inj := fun x y h => by cases x <;> cases y <;> (try rfl) <;> exact nomatch h
  mem_iff := fun x y => by cases x <;> cases y <;> simp [bool2Struct, fin3Struct]
  downward := fun a y hy => by
    cases a with
    | false =>
      simp [fin3Struct] at hy
    | true =>
      simp [fin3Struct] at hy
      have hy0 : y.val = 0 := by omega
      exact ⟨false, Fin.ext hy0.symm⟩

def witnessInterp : ForcingInterp (colPoset Bool) where
  Dom := Unit
  base := ()
  atomEq := fun _ _ _ => True
  atomMem := fun _ _ _ => False
  eq_mono := fun _ h => h
  mem_mono := fun _ h => h
  eq_refl := fun _ _ => trivial
  eq_symm := fun _ => trivial
  eq_trans := fun _ _ => trivial
  eq_mem_left := fun _ h => h
  eq_mem_right := fun _ h => h

end OMA.S_mo_346013.Proof

theorem OMA.solution : type_of% @OMA.S_mo_346013.main :=
  ⟨⟨OMA.S_mo_346013.Proof.part1_soundness,
    OMA.S_mo_346013.Proof.part1_deduction,
    OMA.S_mo_346013.Proof.part1_reductio⟩,
   ⟨OMA.S_mo_346013.Proof.part2_delta0_abs,
    OMA.S_mo_346013.Proof.part2_setModel_abs⟩,
   ⟨OMA.S_mo_346013.Proof.part3_ran_dense,
    OMA.S_mo_346013.Proof.part3_dom_dense,
    OMA.S_mo_346013.Proof.part3_generic_countable⟩,
   ⟨OMA.S_mo_346013.Proof.part4_mono,
    OMA.S_mo_346013.Proof.part4_dn,
    fun _ _ _ h => h,
    OMA.S_mo_346013.Proof.part4_soundness⟩,
   ⟨OMA.S_mo_346013.Proof.part5_refutation,
    OMA.S_mo_346013.Proof.part5_transfer,
    ⟨⟨OMA.S_mo_346013.Proof.witnessEmb⟩, ⟨OMA.S_mo_346013.Proof.witnessInterp⟩⟩⟩⟩
