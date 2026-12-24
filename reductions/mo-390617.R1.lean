import OMAStatements.S_mo_390617

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

namespace OMA.R_mo_390617_R1

open OMA.S_mo_390617

theorem iso_eval {M K : Type*} [CommSemiring M] [CommSemiring K] (f : M → K)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = f x * f y) {n : ℕ} (a : Fin n → M) (t : Term n) :
    t.eval (f ∘ a) = f (t.eval a) := by
  induction t with
  | var i => rfl
  | zero => exact h0.symm
  | one => exact h1.symm
  | add s t ihs iht => simp only [Term.eval, ihs, iht, hadd]
  | mul s t ihs iht => simp only [Term.eval, ihs, iht, hmul]

theorem iso_realize {M K : Type*} [CommSemiring M] [LinearOrder M] [CommSemiring K]
    [LinearOrder K] (f : M ≃ K)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hlt : ∀ x y, x < y ↔ f x < f y) :
    ∀ {n : ℕ} (φ : Formula n) (a : Fin n → M), φ.Realize (f ∘ a) ↔ φ.Realize a := by
  have hs : ∀ {n : ℕ} (a : Fin n → M) (x : M), (Fin.snoc (f ∘ a) (f x) : Fin (n + 1) → K) =
      f ∘ Fin.snoc a x := by
    intro n a x
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  intro n φ
  induction φ with
  | falsum => intro a; exact Iff.rfl
  | equal s t =>
    intro a
    simp only [Formula.Realize, iso_eval f h0 h1 hadd hmul]
    exact f.injective.eq_iff
  | less s t =>
    intro a
    simp only [Formula.Realize, iso_eval f h0 h1 hadd hmul]
    exact (hlt _ _).symm
  | imp φ ψ ihφ ihψ =>
    intro a
    simp only [Formula.Realize, ihφ, ihψ]
  | allLt b φ ih =>
    intro a
    simp only [Formula.Realize, iso_eval f h0 h1 hadd hmul]
    constructor
    · intro h x hx
      have := h (f x) ((hlt _ _).1 hx)
      rwa [hs, ih] at this
    · intro h y hy
      obtain ⟨x, rfl⟩ := f.surjective y
      rw [hs, ih]
      exact h x ((hlt _ _).2 hy)
  | all φ ih =>
    intro a
    simp only [Formula.Realize]
    constructor
    · intro h x
      have := h (f x)
      rwa [hs, ih] at this
    · intro h y
      obtain ⟨x, rfl⟩ := f.surjective y
      rw [hs, ih]
      exact h x

theorem iso_transfer {M K : Type*} [CommSemiring M] [LinearOrder M] [CommSemiring K]
    [LinearOrder K] (f : M ≃ K)
    (h0 : f 0 = 0) (h1 : f 1 = 1) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = f x * f y) (hlt : ∀ x y, x < y ↔ f x < f y)
    (H : (0 : M) ≠ 1 ∧
    (∀ x y : M, x < y ↔ ∃ z, y = x + z + 1) ∧
    (∀ (n : ℕ) (φ : Formula (n + 1)), φ.IsBounded → InductionHolds M φ) ∧
    (∃ (n : ℕ) (φ : Formula (n + 1)), ¬ InductionHolds M φ) ∧
    ∃ e : M ≃ {x : M // InEveryDefinableCut x},
      (e 0).val = 0 ∧ (e 1).val = 1 ∧
      (∀ x y, (e (x + y)).val = (e x).val + (e y).val) ∧
      (∀ x y, (e (x * y)).val = (e x).val * (e y).val) ∧
      ∀ x y, x < y ↔ (e x).val < (e y).val) :
    (0 : K) ≠ 1 ∧
    (∀ x y : K, x < y ↔ ∃ z, y = x + z + 1) ∧
    (∀ (n : ℕ) (φ : Formula (n + 1)), φ.IsBounded → InductionHolds K φ) ∧
    (∃ (n : ℕ) (φ : Formula (n + 1)), ¬ InductionHolds K φ) ∧
    ∃ e : K ≃ {x : K // InEveryDefinableCut x},
      (e 0).val = 0 ∧ (e 1).val = 1 ∧
      (∀ x y, (e (x + y)).val = (e x).val + (e y).val) ∧
      (∀ x y, (e (x * y)).val = (e x).val * (e y).val) ∧
      ∀ x y, x < y ↔ (e x).val < (e y).val := by
  obtain ⟨h01, hord, hind, ⟨n0, φ0, hφ0⟩, e, e0, e1, eadd, emul, elt⟩ := H
  have R : ∀ {n : ℕ} (φ : Formula n) (a : Fin n → M), φ.Realize (f ∘ a) ↔ φ.Realize a :=
    fun φ a => iso_realize f h0 h1 hadd hmul hlt φ a
  have hs : ∀ {n : ℕ} (a : Fin n → M) (x : M), (Fin.snoc (f ∘ a) (f x) : Fin (n + 1) → K) =
      f ∘ Fin.snoc a x := by
    intro n a x
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp
  have pa : ∀ {n : ℕ} (a : Fin n → K), a = f ∘ (f.symm ∘ a) := by
    intro n a; funext i; simp
  have hInd : ∀ {n : ℕ} (φ : Formula (n + 1)), InductionHolds K φ ↔ InductionHolds M φ := by
    intro n φ
    unfold InductionHolds
    constructor
    · intro h a h0' hst x
      have := h (f ∘ a) (by rw [← h0, hs, R]; exact h0')
        (by
          intro y hy
          obtain ⟨y, rfl⟩ := f.surjective y
          rw [hs, R] at hy
          rw [← h1, ← hadd, hs, R]
          exact hst y hy) (f x)
      rwa [hs, R] at this
    · intro h a h0' hst y
      rw [pa a] at h0' hst ⊢
      obtain ⟨x, rfl⟩ := f.surjective y
      rw [hs, R]
      refine h _ (by rw [← h0, hs, R] at h0'; exact h0') (fun z hz => ?_) x
      have := hst (f z) (by rw [hs, R]; exact hz)
      rwa [← h1, ← hadd, hs, R] at this
  have hCut : ∀ x : M, InEveryDefinableCut (f x) ↔ InEveryDefinableCut x := by
    intro x
    unfold InEveryDefinableCut IsCut
    constructor
    · intro h n φ a hc
      beta_reduce at hc ⊢
      have := h n φ (f ∘ a) (by
        refine ⟨?_, ?_, ?_⟩
        · beta_reduce; rw [← h0, hs, R]; exact hc.1
        · intro u v huv hv
          obtain ⟨u, rfl⟩ := f.surjective u
          obtain ⟨v, rfl⟩ := f.surjective v
          rw [hs, R] at hv ⊢
          exact hc.2.1 u v ((hlt _ _).2 huv) hv
        · intro u hu
          obtain ⟨u, rfl⟩ := f.surjective u
          rw [hs, R] at hu
          rw [← h1, ← hadd, hs, R]
          exact hc.2.2 u hu)
      rwa [hs, R] at this
    · intro h n φ a hc
      rw [pa a] at hc ⊢
      beta_reduce at hc ⊢
      rw [hs, R]
      refine h n φ _ ⟨?_, ?_, ?_⟩
      · have := hc.1; beta_reduce at this ⊢; rwa [← h0, hs, R] at this
      · intro u v huv hv
        have := hc.2.1 (f u) (f v) ((hlt _ _).1 huv) (by rw [hs, R]; exact hv)
        beta_reduce at this ⊢
        rwa [hs, R] at this
      · intro u hu
        have := hc.2.2 (f u) (by rw [hs, R]; exact hu)
        beta_reduce at this ⊢
        rwa [← h1, ← hadd, hs, R] at this
  refine ⟨?_, ?_, ?_, ⟨n0, φ0, by rwa [hInd]⟩, ?_⟩
  · intro h
    apply h01
    apply f.injective
    rw [h0, h1]; exact h
  · intro x y
    obtain ⟨x, rfl⟩ := f.surjective x
    obtain ⟨y, rfl⟩ := f.surjective y
    rw [← hlt, hord]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨f z, by rw [hadd, hadd, h1]⟩
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := f.surjective z
      refine ⟨z, f.injective ?_⟩
      rw [hz, hadd, hadd, h1]
  · intro n φ hb
    rw [hInd]
    exact hind n φ hb
  · let E : K ≃ {x : K // InEveryDefinableCut x} :=
      (f.symm.trans e).trans (f.subtypeEquiv (fun x => (hCut x).symm))
    have hE : ∀ k, (E k).val = f (e (f.symm k)).val := fun k => rfl
    have hE' : ∀ x, (E (f x)).val = f (e x).val := by intro x; rw [hE]; simp
    refine ⟨E, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h0, hE', e0]
    · rw [← h1, hE', e1]
    · intro x y
      obtain ⟨x, rfl⟩ := f.surjective x
      obtain ⟨y, rfl⟩ := f.surjective y
      rw [← hadd, hE', hE', hE', eadd, hadd]
    · intro x y
      obtain ⟨x, rfl⟩ := f.surjective x
      obtain ⟨y, rfl⟩ := f.surjective y
      rw [← hmul, hE', hE', hE', emul, hmul]
    · intro x y
      obtain ⟨x, rfl⟩ := f.surjective x
      obtain ⟨y, rfl⟩ := f.surjective y
      rw [hE', hE', ← hlt, ← hlt]
      exact elt x y

universe u

theorem lift_type0 :
    type_of% @OMA.S_mo_390617.main.{0} → type_of% @OMA.S_mo_390617.main.{u} := by
  rintro ⟨M, iCS, iLO, H⟩
  let _ : CommSemiring (ULift.{u} M) :=
    { add := fun a b => ⟨a.down + b.down⟩
      zero := ⟨0⟩
      mul := fun a b => ⟨a.down * b.down⟩
      one := ⟨1⟩
      nsmul := fun n a => ⟨n • a.down⟩
      npow := fun n a => ⟨a.down ^ n⟩
      natCast := fun n => ⟨n⟩
      add_assoc := fun a b c => congrArg ULift.up (add_assoc a.down b.down c.down)
      zero_add := fun a => congrArg ULift.up (zero_add a.down)
      add_zero := fun a => congrArg ULift.up (add_zero a.down)
      nsmul_zero := fun a => congrArg ULift.up (zero_nsmul a.down)
      nsmul_succ := fun n a => congrArg ULift.up (succ_nsmul a.down n)
      add_comm := fun a b => congrArg ULift.up (add_comm a.down b.down)
      left_distrib := fun a b c => congrArg ULift.up (left_distrib a.down b.down c.down)
      right_distrib := fun a b c => congrArg ULift.up (right_distrib a.down b.down c.down)
      zero_mul := fun a => congrArg ULift.up (zero_mul a.down)
      mul_zero := fun a => congrArg ULift.up (mul_zero a.down)
      mul_assoc := fun a b c => congrArg ULift.up (mul_assoc a.down b.down c.down)
      one_mul := fun a => congrArg ULift.up (one_mul a.down)
      mul_one := fun a => congrArg ULift.up (mul_one a.down)
      natCast_zero := congrArg ULift.up Nat.cast_zero
      natCast_succ := fun n => congrArg ULift.up (Nat.cast_succ n)
      npow_zero := fun a => congrArg ULift.up (pow_zero a.down)
      npow_succ := fun n a => congrArg ULift.up (pow_succ a.down n)
      mul_comm := fun a b => congrArg ULift.up (mul_comm a.down b.down) }
  exact ⟨ULift.{u} M, inferInstance, inferInstance,
    iso_transfer Equiv.ulift.symm rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => Iff.rfl) H⟩

/-- H1 (classical model theory, Vaught's back-and-forth): two countable structures in the
arithmetic language that are both omega-homogeneous and realize exactly the same n-types
(for every n) are isomorphic as ordered semirings. -/
def H1 : Prop :=
  ∀ (M N : Type) [CommSemiring M] [LinearOrder M] [CommSemiring N] [LinearOrder N],
    (∃ s : ℕ → M, Function.Surjective s) → (∃ s : ℕ → N, Function.Surjective s) →
    (∀ (n : ℕ) (a b : Fin n → M), (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
      ∀ x, ∃ y, ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y)) →
    (∀ (n : ℕ) (a b : Fin n → N), (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
      ∀ x, ∃ y, ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y)) →
    (∀ (n : ℕ) (a : Fin n → M), ∃ b : Fin n → N, ∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
    (∀ (n : ℕ) (b : Fin n → N), ∃ a : Fin n → M, ∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
    ∃ g : M ≃ N, g 0 = 0 ∧ g 1 = 1 ∧ (∀ x y, g (x + y) = g x + g y) ∧
      (∀ x y, g (x * y) = g x * g y) ∧ ∀ x y, x < y ↔ g x < g y

/-- H2 (the open core, a strong form of Question 1): there is a countable omega-homogeneous
model M of IDelta0 that is not a model of PA, such that the intersection C of all definable
cuts of M (a copy N of it, embedded by iota onto C) is omega-homogeneous and realizes exactly
the same n-types as M. -/
def H2 : Prop :=
  ∃ (M : Type) (_ : CommSemiring M) (_ : LinearOrder M),
    (∃ s : ℕ → M, Function.Surjective s) ∧
    (0 : M) ≠ 1 ∧ (∀ x y : M, x < y ↔ ∃ z, y = x + z + 1) ∧
    (∀ (n : ℕ) (φ : Formula (n + 1)), φ.IsBounded → InductionHolds M φ) ∧
    (∃ (n : ℕ) (φ : Formula (n + 1)), ¬ InductionHolds M φ) ∧
    (∀ (n : ℕ) (a b : Fin n → M), (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
      ∀ x, ∃ y, ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y)) ∧
    ∃ (N : Type) (_ : CommSemiring N) (_ : LinearOrder N) (ι : N → M),
      Function.Injective ι ∧ (∀ x : M, InEveryDefinableCut x ↔ ∃ y, ι y = x) ∧
      ι 0 = 0 ∧ ι 1 = 1 ∧ (∀ x y, ι (x + y) = ι x + ι y) ∧ (∀ x y, ι (x * y) = ι x * ι y) ∧
      (∀ x y, x < y ↔ ι x < ι y) ∧
      (∀ (n : ℕ) (a b : Fin n → N), (∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) →
        ∀ x, ∃ y, ∀ φ : Formula (n + 1), φ.Realize (Fin.snoc a x) ↔ φ.Realize (Fin.snoc b y)) ∧
      (∀ (n : ℕ) (a : Fin n → M), ∃ b : Fin n → N, ∀ φ : Formula n, φ.Realize a ↔ φ.Realize b) ∧
      (∀ (n : ℕ) (b : Fin n → N), ∃ a : Fin n → M, ∀ φ : Formula n, φ.Realize a ↔ φ.Realize b)

theorem main0 : H1 → H2 → type_of% @OMA.S_mo_390617.main.{0} := by
  intro h1 h2
  obtain ⟨M, iCS, iLO, hcount, h01, hlt, hind, hnind, homM, N, jCS, jLO, ι, hinj, hC,
    h0, h1', hadd, hmul, hord, homN, htypMN, htypNM⟩ := h2
  have hcN : ∃ s : ℕ → N, Function.Surjective s := by
    classical
    obtain ⟨s, hs⟩ := hcount
    refine ⟨fun n => if h : ∃ y, ι y = s n then h.choose else 0, ?_⟩
    intro y
    obtain ⟨n, hn⟩ := hs (ι y)
    have h : ∃ y', ι y' = s n := ⟨y, hn.symm⟩
    refine ⟨n, ?_⟩
    simp only [h, dite_true]
    exact hinj (h.choose_spec.trans hn)
  obtain ⟨g, g0, g1, gadd, gmul, gord⟩ := h1 M N hcount hcN homM homN htypMN htypNM
  have mem : ∀ x : M, InEveryDefinableCut (ι (g x)) := fun x => (hC _).2 ⟨g x, rfl⟩
  let f : M → {x : M // InEveryDefinableCut x} := fun x => ⟨ι (g x), mem x⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have : ι (g x) = ι (g y) := congrArg Subtype.val hxy
      exact g.injective (hinj this)
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (hC x).1 hx
      exact ⟨g.symm y, by simp [f]⟩
  refine ⟨M, iCS, iLO, h01, hlt, hind, hnind, Equiv.ofBijective f hbij, ?_, ?_, ?_, ?_, ?_⟩
  · show ι (g 0) = 0
    rw [g0, h0]
  · show ι (g 1) = 1
    rw [g1, h1']
  · intro x y
    show ι (g (x + y)) = ι (g x) + ι (g y)
    rw [gadd, hadd]
  · intro x y
    show ι (g (x * y)) = ι (g x) * ι (g y)
    rw [gmul, hmul]
  · intro x y
    show x < y ↔ ι (g x) < ι (g y)
    rw [gord, hord]

theorem main : H1 → H2 → type_of% @OMA.S_mo_390617.main := by
  intro h1 h2
  exact lift_type0 (main0 h1 h2)

end OMA.R_mo_390617_R1
