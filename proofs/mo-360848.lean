import OMAStatements.S_mo_360848
import Mathlib

-- Problem: Exact simplicity probabilities in the configuration model
-- Upstream: formal-conjectures statements/mo-360848.lean:0 (declaration OMA.S_mo_360848.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Proof sketch

Both identities are proved by double counting, with explicit bijections on the fibers.

Part 2 (bipartite). A good bijection `p` (no two left stubs of one vertex sent to right stubs
of one vertex) gives the 0/1 matrix `A_p a b := ∃ i, v i = a ∧ w (p i) = b`. Goodness makes
`A_p` have row sums `d` and column sums `e`, so it is counted by `bipCount`. For a valid `A`
with edge set `E(A) = {(a, b) | A a b}`, the fiber `{p good | A_p = A}` is in bijection with
pairs `(α, β)` of bijections `Fin m ≃ E(A)` with `(α i).1 = v i` and `(β s).2 = w s`:
`p ↦ (i ↦ (v i, w (p i)), p⁻¹ ≫ (i ↦ (v i, w (p i))))`, inverse `(α, β) ↦ β⁻¹ ∘ α`.
Fiber-respecting bijections `X ≃ Y` over `B` are families of bijections between fibers
(`Equiv.ofFiberEquiv`), so there are `∏ d!` such `α` and `∏ e!` such `β`.

Part 1 (ordinary). A simple `p : Perm (Fin m × Bool)` gives the symmetric loopless matrix
`A_p a b := ∃ i c, v (p (i, c)) = a ∧ v (p (i, !c)) = b` with row sums `d`. For a valid `A`
with dart set `D(A) = {(a, b) | A a b}`, the fiber is in bijection with pairs `(α, γ)` where
`α : stubs ≃ D(A)` respects `v` (`∏ d!` choices) and `γ : Fin m × Bool ≃ D(A)` satisfies
`γ (i, !c) = reverse (γ (i, c))`. Writing `D(A) ≃ E × Bool` with `E` the darts `(a, b)` with
`a < b` (so `|E| = m`, since `|D(A)| = Σ d = 2m`), such `γ` correspond to flip-equivariant
bijections `Fin m × Bool ≃ E × Bool`, i.e. to pairs `(π : Fin m ≃ E, ε : Fin m → Bool)`,
giving `m! * 2^m` choices. Summing over valid matrices gives both formulas.
-/

namespace OMA.Aux360848

open OMA.S_mo_360848 Finset

/-- Fiberwise equivalences correspond to families of equivalences between fibers. -/
def fibEquivPi {X Y B : Type*} (f : X → B) (g : Y → B) :
    {e : X ≃ Y // ∀ x, g (e x) = f x} ≃ (∀ b, {x // f x = b} ≃ {y // g y = b}) where
  toFun e b :=
    { toFun := fun x => ⟨e.1 x.1, (e.2 x.1).trans x.2⟩
      invFun := fun y => ⟨e.1.symm y.1, by
        have h := e.2 (e.1.symm y.1)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm.trans y.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  invFun F := ⟨Equiv.ofFiberEquiv F, Equiv.ofFiberEquiv_map F⟩
  left_inv e := by
    apply Subtype.ext
    ext x
    rfl
  right_inv F := by
    funext b
    ext ⟨x, hx⟩
    subst hx
    rfl

lemma card_fiberwise {X Y B : Type*} [Fintype X] [Fintype Y] [Fintype B] [DecidableEq B]
    (f : X → B) (g : Y → B) [Fintype {e : X ≃ Y // ∀ x, g (e x) = f x}]
    (h : ∀ b, Fintype.card {x // f x = b} = Fintype.card {y // g y = b}) :
    Fintype.card {e : X ≃ Y // ∀ x, g (e x) = f x} =
      ∏ b, (Fintype.card {x // f x = b}).factorial := by
  classical
  rw [Fintype.card_congr (fibEquivPi f g), Fintype.card_pi]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  exact Fintype.card_equiv (Fintype.equivOfCardEq (h b))

/-! ## Part 2 (bipartite) -/

section Bip

variable {n r m : ℕ} (v : Fin m → Fin n) (w : Fin m → Fin r)

def BGood (p : Equiv.Perm (Fin m)) : Prop :=
  ∀ i j : Fin m, i ≠ j → ¬ (v i = v j ∧ w (p i) = w (p j))

open Classical in
noncomputable def badj (p : Equiv.Perm (Fin m)) : Fin n → Fin r → Bool :=
  fun a b => decide (∃ i, v i = a ∧ w (p i) = b)

abbrev BE (A : Fin n → Fin r → Bool) := {x : Fin n × Fin r // A x.1 x.2 = true}

lemma badj_iff (p : Equiv.Perm (Fin m)) (a : Fin n) (b : Fin r) :
    badj v w p a b = true ↔ ∃ i, v i = a ∧ w (p i) = b := by
  simp [badj]

lemma badj_eq_iff {p : Equiv.Perm (Fin m)} {A : Fin n → Fin r → Bool} (h : badj v w p = A)
    (a : Fin n) (b : Fin r) : A a b = true ↔ ∃ i, v i = a ∧ w (p i) = b := by
  subst h; exact badj_iff v w p a b

lemma badj_row {p : Equiv.Perm (Fin m)} (hp : BGood v w p) (a : Fin n) :
    #{b | badj v w p a b = true} = #{s | v s = a} := by
  have : (univ.filter fun b => badj v w p a b = true) =
      (univ.filter fun s => v s = a).image (fun i => w (p i)) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_image, badj_iff]
  rw [this, card_image_of_injOn]
  intro i hi j hj hij
  by_contra hne
  simp only [coe_filter, mem_univ, true_and] at hi hj
  exact hp i j hne ⟨hi.trans hj.symm, hij⟩

lemma badj_col {p : Equiv.Perm (Fin m)} (hp : BGood v w p) (b : Fin r) :
    #{a | badj v w p a b = true} = #{s | w s = b} := by
  have : (univ.filter fun a => badj v w p a b = true) =
      (univ.filter fun i => w (p i) = b).image v := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image, badj_iff]
    constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩
    · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩
  rw [this, card_image_of_injOn]
  · exact Finset.card_equiv p (by simp)
  intro i hi j hj hij
  by_contra hne
  simp only [coe_filter, mem_univ, true_and] at hi hj
  exact hp i j hne ⟨hij, hi.trans hj.symm⟩

def toEdge {A : Fin n → Fin r → Bool} (p : Equiv.Perm (Fin m)) (h : badj v w p = A)
    (i : Fin m) : BE A :=
  ⟨(v i, w (p i)), (badj_eq_iff v w h _ _).2 ⟨i, rfl, rfl⟩⟩

lemma toEdge_bij {A : Fin n → Fin r → Bool} {p : Equiv.Perm (Fin m)} (hp : BGood v w p)
    (h : badj v w p = A) : Function.Bijective (toEdge v w p h) := by
  constructor
  · intro i j hij
    by_contra hne
    have h' := congrArg Subtype.val hij
    simp only [toEdge, Prod.mk.injEq] at h'
    exact hp i j hne h'
  · rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨i, hi1, hi2⟩ := (badj_eq_iff v w h a b).1 hab
    exact ⟨i, Subtype.ext (Prod.ext hi1 hi2)⟩

lemma pair_w {A : Fin n → Fin r → Bool} {α β : Fin m ≃ BE A} (hβ : ∀ s, (β s).1.2 = w s)
    (k : Fin m) : w ((α.trans β.symm) k) = (α k).1.2 := by
  rw [← hβ]; simp

lemma pair_good {A : Fin n → Fin r → Bool} {α β : Fin m ≃ BE A} (hα : ∀ i, (α i).1.1 = v i)
    (hβ : ∀ s, (β s).1.2 = w s) : BGood v w (α.trans β.symm) := by
  intro i j hne h
  apply hne
  apply α.injective
  apply Subtype.ext
  apply Prod.ext
  · rw [hα, hα]; exact h.1
  · rw [← pair_w w hβ, ← pair_w w hβ]; exact h.2

lemma pair_badj {A : Fin n → Fin r → Bool} {α β : Fin m ≃ BE A} (hα : ∀ i, (α i).1.1 = v i)
    (hβ : ∀ s, (β s).1.2 = w s) : badj v w (α.trans β.symm) = A := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [badj_iff]
  constructor
  · rintro ⟨i, h1, h2⟩
    have := (α i).2
    rw [hα] at this
    rw [← h1, ← h2, pair_w w hβ]
    exact this
  · intro h
    refine ⟨α.symm ⟨(a, b), h⟩, ?_, ?_⟩
    · rw [← hα]; simp
    · rw [pair_w w hβ]; simp

/-- The fiber of good bijections over an adjacency matrix. -/
noncomputable def bipFiberEquiv (A : Fin n → Fin r → Bool) :
    {p : Equiv.Perm (Fin m) // BGood v w p ∧ badj v w p = A} ≃
      {α : Fin m ≃ BE A // ∀ i, (α i).1.1 = v i} × {β : Fin m ≃ BE A // ∀ s, (β s).1.2 = w s} where
  toFun q := (⟨Equiv.ofBijective _ (toEdge_bij v w q.2.1 q.2.2), fun i => rfl⟩,
      ⟨q.1.symm.trans (Equiv.ofBijective _ (toEdge_bij v w q.2.1 q.2.2)), fun s => by
        simp [toEdge]⟩)
  invFun ab := ⟨ab.1.1.trans ab.2.1.symm, pair_good v w ab.1.2 ab.2.2, pair_badj v w ab.1.2 ab.2.2⟩
  left_inv q := by
    apply Subtype.ext
    refine Equiv.ext fun i => ?_
    dsimp only
    rw [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv ab := by
    obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ := ab
    have key : ∀ i, toEdge v w (α.trans β.symm) (pair_badj v w hα hβ) i = α i := by
      intro i
      apply Subtype.ext
      apply Prod.ext
      · exact (hα i).symm
      · exact pair_w w hβ i
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext1 i
      exact key i
    · ext1 s
      dsimp only
      rw [Equiv.trans_apply, Equiv.ofBijective_apply, key]
      simp

lemma card_BE_left {A : Fin n → Fin r → Bool} (a : Fin n) :
    Fintype.card {x : BE A // x.1.1 = a} = #{b | A a b = true} := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1.2, by have := x.1.2; rw [x.2] at this; exact this⟩
      invFun := fun b => ⟨⟨(a, b.1), b.2⟩, rfl⟩
      left_inv := fun x => by obtain ⟨⟨⟨a', b'⟩, h⟩, rfl⟩ := x; rfl
      right_inv := fun b => rfl }

lemma card_BE_right {A : Fin n → Fin r → Bool} (b : Fin r) :
    Fintype.card {x : BE A // x.1.2 = b} = #{a | A a b = true} := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1.1, by have := x.1.2; rw [x.2] at this; exact this⟩
      invFun := fun a => ⟨⟨(a.1, b), a.2⟩, rfl⟩
      left_inv := fun x => by obtain ⟨⟨⟨a', b'⟩, h⟩, rfl⟩ := x; rfl
      right_inv := fun a => rfl }

def BValid (d : Fin n → ℕ) (e : Fin r → ℕ) (A : Fin n → Fin r → Bool) : Prop :=
  (∀ i, #{j | A i j = true} = d i) ∧ ∀ j, #{i | A i j = true} = e j

lemma badj_valid {d : Fin n → ℕ} {e : Fin r → ℕ}
    (hd : ∀ i, #{s | v s = i} = d i) (he : ∀ j, #{s | w s = j} = e j)
    {p : Equiv.Perm (Fin m)} (hp : BGood v w p) : BValid d e (badj v w p) :=
  ⟨fun a => (badj_row v w hp a).trans (hd a), fun b => (badj_col v w hp b).trans (he b)⟩

noncomputable def goodSigma {d : Fin n → ℕ} {e : Fin r → ℕ}
    (hd : ∀ i, #{s | v s = i} = d i) (he : ∀ j, #{s | w s = j} = e j) :
    {p // BGood v w p} ≃ Σ A : {A // BValid d e A}, {p // BGood v w p ∧ badj v w p = A.1} where
  toFun p := ⟨⟨badj v w p.1, badj_valid v w hd he p.2⟩, ⟨p.1, p.2, rfl⟩⟩
  invFun x := ⟨x.2.1, x.2.2.1⟩
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨A, hA⟩, ⟨p, hp, hpA⟩⟩
    obtain rfl : badj v w p = A := hpA
    rfl

lemma fib_card {d : Fin n → ℕ} {e : Fin r → ℕ}
    (hd : ∀ i, #{s | v s = i} = d i) (he : ∀ j, #{s | w s = j} = e j)
    (A : Fin n → Fin r → Bool) (hA : BValid d e A)
    [Fintype {p : Equiv.Perm (Fin m) // BGood v w p ∧ badj v w p = A}] :
    Fintype.card {p : Equiv.Perm (Fin m) // BGood v w p ∧ badj v w p = A} =
      (∏ i, (d i).factorial) * ∏ j, (e j).factorial := by
  rw [Fintype.card_congr (bipFiberEquiv v w A), Fintype.card_prod]
  congr 1
  · rw [card_fiberwise v (fun x : BE A => x.1.1)]
    · refine Finset.prod_congr rfl (fun a _ => ?_)
      rw [Fintype.card_subtype, hd]
    · intro a
      rw [card_BE_left, hA.1, Fintype.card_subtype, hd]
  · rw [card_fiberwise w (fun x : BE A => x.1.2)]
    · refine Finset.prod_congr rfl (fun b _ => ?_)
      rw [Fintype.card_subtype, he]
    · intro b
      rw [card_BE_right, hA.2, Fintype.card_subtype, he]

theorem part2 (d : Fin n → ℕ) (e : Fin r → ℕ)
    (hd : ∀ i, #{s | v s = i} = d i) (he : ∀ j, #{s | w s = j} = e j) :
    bipGood n r m v w = bipCount n r d e * (∏ i, (d i).factorial) * ∏ j, (e j).factorial := by
  classical
  have h1 : bipGood n r m v w = Fintype.card {p // BGood v w p} := by
    rw [bipGood, ← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.refl _)
  have h2 : bipCount n r d e = Fintype.card {A // BValid d e A} := by
    rw [bipCount, ← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.refl _)
  rw [h1, h2, Fintype.card_congr (goodSigma v w hd he), Fintype.card_sigma,
    Finset.sum_congr rfl (fun A _ => fib_card v w hd he A.1 A.2), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_assoc]

end Bip

end OMA.Aux360848

namespace OMA.Aux360848

open OMA.S_mo_360848 Finset

lemma card_fib_eq {X Y B : Type*} (e : X ≃ Y) (f : X → B) (g : Y → B) (he : ∀ x, g (e x) = f x)
    (b : B) [Fintype {x // f x = b}] [Fintype {y // g y = b}] :
    Fintype.card {x // f x = b} = Fintype.card {y // g y = b} :=
  Fintype.card_congr (e.subtypeEquiv (fun x => by rw [he]))

lemma card_eq_sum_fibers {X B : Type*} [Fintype X] [Fintype B] [DecidableEq B] (f : X → B) :
    Fintype.card X = ∑ b, Fintype.card {x // f x = b} :=
  (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm.trans Fintype.card_sigma

/-! ## Flip-equivariant bijections -/

section Flip

variable {X Y : Type*}

def Equivar (σ : X × Bool ≃ Y × Bool) : Prop :=
  ∀ x c, σ (x, !c) = ((σ (x, c)).1, !(σ (x, c)).2)

lemma equivar_bij {σ : X × Bool ≃ Y × Bool} (hσ : Equivar σ) :
    Function.Bijective (fun x => (σ (x, false)).1) := by
  constructor
  · intro x x' h
    simp only at h
    by_cases hc : (σ (x, false)).2 = (σ (x', false)).2
    · exact congrArg Prod.fst (σ.injective (Prod.ext h hc))
    · exfalso
      have h' : σ (x, false) = σ (x', !false) := by
        rw [hσ]
        refine Prod.ext h ?_
        show (σ (x, false)).2 = !(σ (x', false)).2
        revert hc
        cases (σ (x, false)).2 <;> cases (σ (x', false)).2 <;> simp
      exact Bool.false_ne_true (congrArg Prod.snd (σ.injective h'))
  · intro y
    obtain ⟨⟨x, c⟩, hxc⟩ := σ.surjective (y, false)
    refine ⟨x, ?_⟩
    cases c
    · simp only [hxc]
    · have := hσ x true
      simp only [Bool.not_true, hxc] at this
      show (σ (x, false)).1 = y
      rw [this]

def mkSigma (π : X ≃ Y) (ε : X → Bool) : X × Bool ≃ Y × Bool where
  toFun z := (π z.1, xor z.2 (ε z.1))
  invFun z := (π.symm z.1, xor z.2 (ε (π.symm z.1)))
  left_inv z := by
    rcases z with ⟨x, c⟩
    show (π.symm (π x), xor (xor c (ε x)) (ε (π.symm (π x)))) = (x, c)
    rw [π.symm_apply_apply]
    cases c <;> cases ε x <;> rfl
  right_inv z := by
    rcases z with ⟨y, c⟩
    show (π (π.symm y), xor (xor c (ε (π.symm y))) (ε (π.symm y))) = (y, c)
    rw [π.apply_symm_apply]
    cases c <;> cases ε (π.symm y) <;> rfl

lemma mkSigma_equivar (π : X ≃ Y) (ε : X → Bool) : Equivar (mkSigma π ε) := by
  intro x c
  show (π x, xor (!c) (ε x)) = (π x, !(xor c (ε x)))
  cases c <;> cases ε x <;> rfl

noncomputable def flipEquiv : {σ : X × Bool ≃ Y × Bool // Equivar σ} ≃ (X ≃ Y) × (X → Bool) where
  toFun σ := (Equiv.ofBijective _ (equivar_bij σ.2), fun x => (σ.1 (x, false)).2)
  invFun πε := ⟨mkSigma πε.1 πε.2, mkSigma_equivar πε.1 πε.2⟩
  left_inv σ := by
    obtain ⟨σ, hσ⟩ := σ
    apply Subtype.ext
    refine Equiv.ext fun ⟨x, c⟩ => ?_
    cases c
    · show ((σ (x, false)).1, xor false (σ (x, false)).2) = σ (x, false)
      rw [Bool.false_xor]
    · have h := hσ x false
      show ((σ (x, false)).1, xor true (σ (x, false)).2) = σ (x, true)
      rw [Bool.true_xor]
      exact h.symm
  right_inv πε := by
    obtain ⟨π, ε⟩ := πε
    refine Prod.ext ?_ ?_
    · exact Equiv.ext fun x => rfl
    · funext x
      show xor false (ε x) = ε x
      exact Bool.false_xor _

lemma card_equivar [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype {σ : X × Bool ≃ Y × Bool // Equivar σ}] (h : Fintype.card X = Fintype.card Y) :
    Fintype.card {σ : X × Bool ≃ Y × Bool // Equivar σ} =
      (Fintype.card X).factorial * 2 ^ Fintype.card X := by
  rw [Fintype.card_congr flipEquiv, Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq h),
    Fintype.card_fun, Fintype.card_bool]

variable {D : Type*} (rev : D → D)

def psiTransfer (ψ : Y × Bool ≃ D) (hψ : ∀ y c, ψ (y, !c) = rev (ψ (y, c))) :
    {γ : X × Bool ≃ D // ∀ x c, γ (x, !c) = rev (γ (x, c))} ≃
      {σ : X × Bool ≃ Y × Bool // Equivar σ} where
  toFun γ := ⟨γ.1.trans ψ.symm, fun x c => by
    apply ψ.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [γ.2, hψ]
    simp⟩
  invFun σ := ⟨σ.1.trans ψ, fun x c => by
    show ψ (σ.1 (x, !c)) = rev (ψ (σ.1 (x, c)))
    exact (congrArg ψ (σ.2 x c)).trans (hψ _ _)⟩
  left_inv γ := by
    apply Subtype.ext
    exact Equiv.ext fun z => by simp
  right_inv σ := by
    apply Subtype.ext
    exact Equiv.ext fun z => by simp

end Flip

/-! ## Darts -/

section Darts

variable {n : ℕ} {A : Fin n → Fin n → Bool}

def drev (hs : ∀ i j, A i j = A j i) (x : BE A) : BE A :=
  ⟨(x.1.2, x.1.1), (hs x.1.2 x.1.1).trans x.2⟩

lemma drev_drev (hs : ∀ i j, A i j = A j i) (x : BE A) : drev hs (drev hs x) = x := rfl

lemma BE_ne (hirr : ∀ i, A i i = false) (x : BE A) : x.1.1 ≠ x.1.2 := by
  intro h
  have := x.2
  rw [h, hirr] at this
  exact Bool.false_ne_true this

abbrev DE (A : Fin n → Fin n → Bool) := {x : BE A // x.1.1 < x.1.2}

def psi (hs : ∀ i j, A i j = A j i) (hirr : ∀ i, A i i = false) : DE A × Bool ≃ BE A where
  toFun z := cond z.2 (drev hs z.1.1) z.1.1
  invFun y := if h : y.1.1 < y.1.2 then (⟨y, h⟩, false)
    else (⟨drev hs y, lt_of_le_of_ne (not_lt.mp h) (BE_ne hirr y).symm⟩, true)
  left_inv z := by
    rcases z with ⟨⟨y, hy⟩, c⟩
    cases c
    · simp [hy]
    · have : ¬ y.1.2 < y.1.1 := not_lt.mpr hy.le
      simp [drev, this]
  right_inv y := by
    by_cases h : y.1.1 < y.1.2
    · simp [h]
    · simp [h, drev_drev]

lemma psi_flip (hs : ∀ i j, A i j = A j i) (hirr : ∀ i, A i i = false) (e : DE A) (c : Bool) :
    psi hs hirr (e, !c) = drev hs (psi hs hirr (e, c)) := by
  cases c <;> rfl

end Darts

end OMA.Aux360848

namespace OMA.Aux360848

open OMA.S_mo_360848 Finset

/-! ## Part 1 (ordinary graphs) -/

section Ord

variable {n m : ℕ} (v : Stub m → Fin n)

open Classical in
noncomputable def oadj (p : Equiv.Perm (Stub m)) : Fin n → Fin n → Bool :=
  fun a b => decide (∃ i c, v (p (i, c)) = a ∧ v (p (i, !c)) = b)

lemma oadj_iff (p : Equiv.Perm (Stub m)) (a b : Fin n) :
    oadj v p a b = true ↔ ∃ i c, v (p (i, c)) = a ∧ v (p (i, !c)) = b := by
  simp [oadj]

lemma oadj_eq_iff {p : Equiv.Perm (Stub m)} {A : Fin n → Fin n → Bool} (h : oadj v p = A)
    (a b : Fin n) : A a b = true ↔ ∃ i c, v (p (i, c)) = a ∧ v (p (i, !c)) = b := by
  subst h; exact oadj_iff v p a b

def toDart {A : Fin n → Fin n → Bool} (p : Equiv.Perm (Stub m)) (h : oadj v p = A)
    (s : Stub m) : BE A :=
  ⟨(v (p s), v (p (s.1, !s.2))), (oadj_eq_iff v h _ _).2 ⟨s.1, s.2, rfl, rfl⟩⟩

lemma toDart_bij {A : Fin n → Fin n → Bool} {p : Equiv.Perm (Stub m)}
    (hp : ordinarySimple n m v p) (h : oadj v p = A) : Function.Bijective (toDart v p h) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, c'⟩ hij
    have h' := congrArg Subtype.val hij
    simp only [toDart, Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    by_cases hij' : i = j
    · subst hij'
      cases c <;> cases c'
      · rfl
      · exact absurd h1 (hp.1 _)
      · exact absurd h1.symm (hp.1 _)
      · rfl
    · exfalso
      cases c <;> cases c'
      · exact hp.2 i j hij' (Or.inl ⟨h1, h2⟩)
      · exact hp.2 i j hij' (Or.inr ⟨h1, h2⟩)
      · exact hp.2 i j hij' (Or.inr ⟨h2, h1⟩)
      · exact hp.2 i j hij' (Or.inl ⟨h2, h1⟩)
  · rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨i, c, h1, h2⟩ := (oadj_eq_iff v h a b).1 hab
    exact ⟨(i, c), Subtype.ext (Prod.ext h1 h2)⟩

lemma oadj_irr {p : Equiv.Perm (Stub m)} (hp : ordinarySimple n m v p) (a : Fin n) :
    oadj v p a a = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [oadj_iff] at h
  obtain ⟨i, c, h1, h2⟩ := h
  cases c
  · exact hp.1 i (h1.trans h2.symm)
  · exact hp.1 i (h2.trans h1.symm)

lemma oadj_symm (p : Equiv.Perm (Stub m)) (a b : Fin n) : oadj v p a b = oadj v p b a := by
  apply Bool.eq_iff_iff.mpr
  rw [oadj_iff, oadj_iff]
  constructor
  · rintro ⟨i, c, h1, h2⟩
    exact ⟨i, !c, h2, by rw [Bool.not_not]; exact h1⟩
  · rintro ⟨i, c, h1, h2⟩
    exact ⟨i, !c, h2, by rw [Bool.not_not]; exact h1⟩

lemma oadj_row {d : Fin n → ℕ} (hd : ∀ i, #{s | v s = i} = d i) {p : Equiv.Perm (Stub m)}
    (hp : ordinarySimple n m v p) (a : Fin n) : #{b | oadj v p a b = true} = d a := by
  rw [← card_BE_left (A := oadj v p) a, ← hd a, ← Fintype.card_subtype]
  symm
  exact card_fib_eq (p.symm.trans (Equiv.ofBijective _ (toDart_bij v hp rfl))) v
    (fun x : BE (oadj v p) => x.1.1) (fun s => by simp [toDart]) a

def OValid (d : Fin n → ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i, A i i = false) ∧ (∀ i j, A i j = A j i) ∧ (∀ i, #{j | A i j = true} = d i)

lemma oadj_valid {d : Fin n → ℕ} (hd : ∀ i, #{s | v s = i} = d i) {p : Equiv.Perm (Stub m)}
    (hp : ordinarySimple n m v p) : OValid d (oadj v p) :=
  ⟨oadj_irr v hp, oadj_symm v p, oadj_row v hd hp⟩

section Pair

variable {A : Fin n → Fin n → Bool} {hs : ∀ i j, A i j = A j i}

lemma opv {α γ : Stub m ≃ BE A} (hα : ∀ s, (α s).1.1 = v s) (s : Stub m) :
    v ((γ.trans α.symm) s) = (γ s).1.1 := by
  rw [← hα]; simp

lemma opv' {α γ : Stub m ≃ BE A} (hα : ∀ s, (α s).1.1 = v s)
    (hγ : ∀ i c, γ (i, !c) = drev hs (γ (i, c))) (i : Fin m) (c : Bool) :
    v ((γ.trans α.symm) (i, !c)) = (γ (i, c)).1.2 := by
  simp only [opv v hα, hγ, drev]

lemma opair_good (hirr : ∀ i, A i i = false) {α γ : Stub m ≃ BE A} (hα : ∀ s, (α s).1.1 = v s)
    (hγ : ∀ i c, γ (i, !c) = drev hs (γ (i, c))) : ordinarySimple n m v (γ.trans α.symm) := by
  refine ⟨fun i heq => ?_, fun i j hij h => ?_⟩
  · exact BE_ne hirr (γ (i, false))
      ((opv v hα (i, false)).symm.trans (heq.trans (opv' v hα hγ i false)))
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : γ (i, false) = γ (j, false) := Subtype.ext (Prod.ext
        ((opv v hα _).symm.trans (h1.trans (opv v hα _)))
        ((opv' v hα hγ i false).symm.trans (h2.trans (opv' v hα hγ j false))))
      exact hij (congrArg Prod.fst (γ.injective this))
    · have : γ (i, false) = γ (j, true) := Subtype.ext (Prod.ext
        ((opv v hα _).symm.trans (h1.trans (opv v hα _)))
        ((opv' v hα hγ i false).symm.trans (h2.trans (opv' v hα hγ j true))))
      exact hij (congrArg Prod.fst (γ.injective this))

lemma opair_adj {α γ : Stub m ≃ BE A} (hα : ∀ s, (α s).1.1 = v s)
    (hγ : ∀ i c, γ (i, !c) = drev hs (γ (i, c))) : oadj v (γ.trans α.symm) = A := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [oadj_iff]
  constructor
  · rintro ⟨i, c, h1, h2⟩
    rw [opv v hα] at h1
    rw [opv' v hα hγ] at h2
    have := (γ (i, c)).2
    rw [h1, h2] at this
    exact this
  · intro h
    refine ⟨(γ.symm ⟨(a, b), h⟩).1, (γ.symm ⟨(a, b), h⟩).2, ?_, ?_⟩
    · rw [opv v hα]; simp
    · rw [opv' v hα hγ]; simp

end Pair

noncomputable def ordFiberEquiv (A : Fin n → Fin n → Bool) (hs : ∀ i j, A i j = A j i)
    (hirr : ∀ i, A i i = false) :
    {p : Equiv.Perm (Stub m) // ordinarySimple n m v p ∧ oadj v p = A} ≃
      {α : Stub m ≃ BE A // ∀ s, (α s).1.1 = v s} ×
      {γ : Stub m ≃ BE A // ∀ i c, γ (i, !c) = drev hs (γ (i, c))} where
  toFun q := (⟨q.1.symm.trans (Equiv.ofBijective _ (toDart_bij v q.2.1 q.2.2)), fun s => by
        simp [toDart]⟩,
      ⟨Equiv.ofBijective _ (toDart_bij v q.2.1 q.2.2), fun i c => by
        apply Subtype.ext; simp [toDart, drev]⟩)
  invFun ag := ⟨ag.2.1.trans ag.1.1.symm, opair_good v hirr ag.1.2 ag.2.2, opair_adj v ag.1.2 ag.2.2⟩
  left_inv q := by
    apply Subtype.ext
    refine Equiv.ext fun s => ?_
    dsimp only
    rw [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  right_inv ag := by
    obtain ⟨⟨α, hα⟩, ⟨γ, hγ⟩⟩ := ag
    have key : ∀ s, toDart v (γ.trans α.symm) (opair_adj v hα hγ) s = γ s := by
      intro s
      exact Subtype.ext (Prod.ext (opv v hα s) (opv' v hα hγ s.1 s.2))
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · ext1 s
      dsimp only
      rw [Equiv.trans_apply, Equiv.ofBijective_apply, key]
      simp
    · ext1 s
      exact key s

lemma ofib_card {d : Fin n → ℕ} (hd : ∀ i, #{s | v s = i} = d i)
    (A : Fin n → Fin n → Bool) (hA : OValid d A)
    [Fintype {p : Equiv.Perm (Stub m) // ordinarySimple n m v p ∧ oadj v p = A}] :
    Fintype.card {p : Equiv.Perm (Stub m) // ordinarySimple n m v p ∧ oadj v p = A} =
      (∏ i, (d i).factorial) * (m.factorial * 2 ^ m) := by
  obtain ⟨hirr, hs, hrow⟩ := hA
  rw [Fintype.card_congr (ordFiberEquiv v A hs hirr), Fintype.card_prod]
  congr 1
  · rw [card_fiberwise v (fun x : BE A => x.1.1)]
    · refine Finset.prod_congr rfl (fun a _ => ?_)
      rw [Fintype.card_subtype, hd]
    · intro a
      rw [card_BE_left, hrow, Fintype.card_subtype, hd]
  · have hDA : Fintype.card (BE A) = m * 2 := by
      rw [card_eq_sum_fibers (fun x : BE A => x.1.1)]
      rw [show m * 2 = Fintype.card (Stub m) by simp]
      rw [card_eq_sum_fibers v]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [card_BE_left, hrow, Fintype.card_subtype, hd]
    have hDE : Fintype.card (DE A) = m := by
      have := Fintype.card_congr (psi hs hirr)
      rw [Fintype.card_prod, Fintype.card_bool, hDA] at this
      omega
    classical
    rw [Fintype.card_congr (psiTransfer (X := Fin m) (drev hs) (psi hs hirr) (psi_flip hs hirr)),
      card_equivar (by rw [Fintype.card_fin, hDE]), Fintype.card_fin]

noncomputable def goodSigmaO {d : Fin n → ℕ} (hd : ∀ i, #{s | v s = i} = d i) :
    {p // ordinarySimple n m v p} ≃
      Σ A : {A // OValid d A}, {p // ordinarySimple n m v p ∧ oadj v p = A.1} where
  toFun p := ⟨⟨oadj v p.1, oadj_valid v hd p.2⟩, ⟨p.1, p.2, rfl⟩⟩
  invFun x := ⟨x.2.1, x.2.2.1⟩
  left_inv p := rfl
  right_inv := by
    rintro ⟨⟨A, hA⟩, ⟨p, hp, hpA⟩⟩
    obtain rfl : oadj v p = A := hpA
    rfl

theorem part1 (d : Fin n → ℕ) (hd : ∀ i, #{s | v s = i} = d i) :
    ordinaryGood n m v = ordinaryCount n d * (∏ i, (d i).factorial) * 2 ^ m * m.factorial := by
  classical
  have h1 : ordinaryGood n m v = Fintype.card {p // ordinarySimple n m v p} := by
    rw [ordinaryGood, ← Fintype.card_subtype]
  have h2 : ordinaryCount n d = Fintype.card {A // OValid d A} := by
    rw [ordinaryCount, ← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.refl _)
  rw [h1, h2, Fintype.card_congr (goodSigmaO v hd), Fintype.card_sigma,
    Finset.sum_congr rfl (fun A _ => ofib_card v hd A.1 A.2), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

end Ord

end OMA.Aux360848

theorem OMA.solution : type_of% @OMA.S_mo_360848.main :=
  ⟨fun _ _ d v hd => OMA.Aux360848.part1 v d hd,
    fun _ _ _ d e v w hd he => OMA.Aux360848.part2 v w d e hd he⟩

