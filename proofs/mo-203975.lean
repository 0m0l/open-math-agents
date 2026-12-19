import OMAStatements.S_mo_203975
import Mathlib

namespace OMA.H203975
open OMA.S_mo_203975

universe u

section Dec
variable {P : Type u} [PartialOrder P] (tL tR : P)

def IsObj (x : P) : Prop := x ≠ tL ∧ x ≠ tR ∧ ¬ ∃ y, y ≤ x ∧ y ≠ x

def Dec : Type u := {x : P // IsObj tL tR x}

def Rdec (x y : Dec tL tR) : Prop :=
  ∃ x1 x2 x3 : P, x.val ≤ x1 ∧ tL ≤ x1 ∧ ¬ tR ≤ x1 ∧ y.val ≤ x2 ∧ tR ≤ x2 ∧ ¬ tL ≤ x2 ∧
    x1 ≤ x3 ∧ x2 ≤ x3

end Dec

lemma objF_iff {P : Type u} [PartialOrder P] (σ : ℕ → P) (l r i : ℕ) :
    holds (· ≤ ·) σ (objF l r i) ↔ σ i ≠ σ l ∧ σ i ≠ σ r ∧ ¬ ∃ y, y ≤ σ i ∧ y ≠ σ i := by
  simp [objF, holds, push]

lemma edgeF_iff {P : Type u} [PartialOrder P] (σ : ℕ → P) (l r i j : ℕ) :
    holds (· ≤ ·) σ (edgeF l r i j) ↔ ∃ x1 x2 x3 : P, σ i ≤ x1 ∧ σ l ≤ x1 ∧ ¬ σ r ≤ x1 ∧
      σ j ≤ x2 ∧ σ r ≤ x2 ∧ ¬ σ l ≤ x2 ∧ x1 ≤ x3 ∧ x2 ≤ x3 := by
  simp [edgeF, holds, push]

lemma trans_iff {P : Type u} [PartialOrder P] (tL tR : P) (p : F) :
    ∀ (σ : ℕ → P) (l r : ℕ) (v : ℕ → ℕ) (ρ : ℕ → Dec tL tR), σ l = tL → σ r = tR →
      (∀ i, σ (v i) = (ρ i).val) →
      (holds (· ≤ ·) σ (translate l r v p) ↔ holds (Rdec tL tR) ρ p) := by
  induction p with
  | eq i j =>
    intro σ l r v ρ hl hr hv
    simp only [S_mo_203975.translate, holds, hv]
    exact Subtype.ext_iff.symm
  | atom i j =>
    intro σ l r v ρ hl hr hv
    simp only [S_mo_203975.translate, holds]
    rw [edgeF_iff, hv, hv, hl, hr]
    rfl
  | neg p ih =>
    intro σ l r v ρ hl hr hv
    simp only [S_mo_203975.translate, holds]
    rw [ih σ l r v ρ hl hr hv]
  | conj p q ihp ihq =>
    intro σ l r v ρ hl hr hv
    simp only [S_mo_203975.translate, holds]
    rw [ihp σ l r v ρ hl hr hv, ihq σ l r v ρ hl hr hv]
  | ex p ih =>
    intro σ l r v ρ hl hr hv
    simp only [S_mo_203975.translate, holds]
    have hv' : ∀ (z : P) (a : Dec tL tR), z = a.val →
        ∀ i, push z σ (push 0 (fun i => v i + 1) i) = (push a ρ i).val := by
      intro z a hza i
      cases i with
      | zero => exact hza
      | succ i => exact hv i
    constructor
    · rintro ⟨z, hobj, hp⟩
      rw [objF_iff] at hobj
      have hobj' : IsObj tL tR z := by
        obtain ⟨h1, h2, h3⟩ := hobj
        exact ⟨by simpa [push, hl] using h1, by simpa [push, hr] using h2, by simpa [push] using h3⟩
      refine ⟨⟨z, hobj'⟩, ?_⟩
      exact (ih (push z σ) (l + 1) (r + 1) _ (push ⟨z, hobj'⟩ ρ) hl hr (hv' z _ rfl)).1 hp
    · rintro ⟨a, hp⟩
      refine ⟨a.val, ?_, ?_⟩
      · rw [objF_iff]
        obtain ⟨h1, h2, h3⟩ := a.2
        exact ⟨by simpa [push, hl] using h1, by simpa [push, hr] using h2, by simpa [push] using h3⟩
      · exact (ih (push a.val σ) (l + 1) (r + 1) _ (push a ρ) hl hr (hv' a.val a rfl)).2 hp

lemma holds_iso {A B : Type*} (R : A → A → Prop) (R' : B → B → Prop) (f : A ≃ B)
    (hf : ∀ a b, R a b ↔ R' (f a) (f b)) (p : F) :
    ∀ s : ℕ → A, holds R s p ↔ holds R' (f ∘ s) p := by
  induction p with
  | eq i j => intro s; simp [holds]
  | atom i j => intro s; simp [holds, hf]
  | neg p ih => intro s; simp only [holds]; rw [ih]
  | conj p q ihp ihq => intro s; simp only [holds]; rw [ihp, ihq]
  | ex p ih =>
    intro s
    simp only [holds]
    have hpush : ∀ x, f ∘ push x s = push (f x) (f ∘ s) := by
      intro x; funext i; cases i <;> rfl
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨f x, by rw [← hpush]; exact (ih _).1 hx⟩
    · rintro ⟨y, hy⟩
      refine ⟨f.symm y, (ih _).2 ?_⟩
      rw [hpush, Equiv.apply_symm_apply]; exact hy

section Enc
variable {A : Type u} (R : A → A → Prop)

def Edge : Type u := {ab : A × A // R ab.1 ab.2}

inductive Elem : Type u
  | obj : A → Elem
  | tagL : Elem
  | tagR : Elem
  | pe : Edge R → Elem
  | qe : Edge R → Elem
  | te : Edge R → Elem

variable {R}

def Elem.le : Elem R → Elem R → Prop
  | .obj a, .obj b => a = b
  | .obj a, .pe e => e.1.1 = a
  | .obj a, .qe e => e.1.2 = a
  | .obj a, .te e => e.1.1 = a ∨ e.1.2 = a
  | .tagL, .tagL => True
  | .tagL, .pe _ => True
  | .tagL, .te _ => True
  | .tagR, .tagR => True
  | .tagR, .qe _ => True
  | .tagR, .te _ => True
  | .pe e, .pe e' => e = e'
  | .pe e, .te e' => e = e'
  | .qe e, .qe e' => e = e'
  | .qe e, .te e' => e = e'
  | .te e, .te e' => e = e'
  | _, _ => False

instance : PartialOrder (Elem R) where
  le := Elem.le
  le_refl x := by cases x <;> simp [Elem.le]
  le_trans x y z := by
    intro h1 h2
    cases x <;> cases y <;> cases z <;> simp_all [Elem.le]
  le_antisymm x y := by
    intro h1 h2
    cases x <;> cases y <;> simp_all [Elem.le]

lemma isObj_obj (a : A) : IsObj (Elem.tagL : Elem R) Elem.tagR (Elem.obj a) := by
  refine ⟨by simp, by simp, ?_⟩
  rintro ⟨y, hy, hne⟩
  cases y <;> simp_all [LE.le, Elem.le]

lemma isObj_iff (x : Elem R) : IsObj (Elem.tagL : Elem R) Elem.tagR x ↔ ∃ a, x = Elem.obj a := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := h
    cases x with
    | obj a => exact ⟨a, rfl⟩
    | tagL => exact absurd rfl h1
    | tagR => exact absurd rfl h2
    | pe e => exact absurd ⟨Elem.obj e.1.1, by show Elem.le _ _; simp [Elem.le], by simp⟩ h3
    | qe e => exact absurd ⟨Elem.obj e.1.2, by show Elem.le _ _; simp [Elem.le], by simp⟩ h3
    | te e => exact absurd ⟨Elem.obj e.1.1, by show Elem.le _ _; simp [Elem.le], by simp⟩ h3
  · rintro ⟨a, rfl⟩; exact isObj_obj a

def enc (a : A) : Dec (Elem.tagL : Elem R) Elem.tagR := ⟨Elem.obj a, isObj_obj a⟩

lemma enc_bij : Function.Bijective (enc (R := R)) := by
  constructor
  · intro a b h
    have := congrArg Subtype.val h
    simpa [enc] using this
  · intro x
    obtain ⟨a, ha⟩ := (isObj_iff x.val).1 x.2
    exact ⟨a, Subtype.ext ha.symm⟩

lemma rdec_iff (a b : A) : Rdec (Elem.tagL : Elem R) Elem.tagR (enc a) (enc b) ↔ R a b := by
  constructor
  · rintro ⟨x1, x2, x3, h1, h2, h3, h4, h5, h6, h7, h8⟩
    change Elem.le (Elem.obj a) x1 at h1
    change Elem.le Elem.tagL x1 at h2
    change ¬ Elem.le Elem.tagR x1 at h3
    change Elem.le (Elem.obj b) x2 at h4
    change Elem.le Elem.tagR x2 at h5
    change ¬ Elem.le Elem.tagL x2 at h6
    change Elem.le x1 x3 at h7
    change Elem.le x2 x3 at h8
    cases x1 with
    | pe e =>
      cases x2 with
      | qe e' =>
        cases x3 with
        | te e'' =>
          simp only [Elem.le] at h1 h4 h7 h8
          subst h8; subst h7
          have := e.2
          rw [h1, h4] at this
          exact this
        | _ => simp [Elem.le] at h7 h8
      | _ => simp [Elem.le] at h4 h5 h6
    | _ => simp [Elem.le] at h1 h2 h3
  · intro h
    exact ⟨Elem.pe ⟨(a, b), h⟩, Elem.qe ⟨(a, b), h⟩, Elem.te ⟨(a, b), h⟩,
      rfl, trivial, id, rfl, trivial, id, rfl, rfl⟩

end Enc

end OMA.H203975

open OMA.H203975 OMA.S_mo_203975 in
theorem OMA.solution : type_of% @OMA.S_mo_203975.main := by
  intro T p
  constructor
  · intro hL P _ s hobj hT
    have hobj' : ∀ i, IsObj (s 0) (s 1) (s (i + 2)) := fun i => (objF_iff s 0 1 (i + 2)).1 (hobj i)
    let ρ : ℕ → Dec (s 0) (s 1) := fun i => ⟨s (i + 2), hobj' i⟩
    have key := fun q => trans_iff (s 0) (s 1) q s 0 1 (· + 2) ρ rfl rfl (fun i => rfl)
    exact (key p).2 (hL (Dec (s 0) (s 1)) (Rdec (s 0) (s 1)) ρ (fun q hq => (key q).1 (hT q hq)))
  · intro hR A R s hT
    let σ : ℕ → Elem R := push Elem.tagL (push Elem.tagR (fun i => Elem.obj (s i)))
    have hobj : ∀ i, holds (· ≤ ·) σ (objF 0 1 (i + 2)) :=
      fun i => (objF_iff σ 0 1 (i + 2)).2 (isObj_obj (s i))
    let f := Equiv.ofBijective _ (enc_bij (R := R))
    have hiso := fun q => holds_iso R (Rdec (Elem.tagL : Elem R) Elem.tagR) f
      (fun a b => (rdec_iff a b).symm) q s
    have key := fun q => trans_iff (Elem.tagL : Elem R) Elem.tagR q σ 0 1 (· + 2) (f ∘ s) rfl rfl
      (fun i => rfl)
    exact (hiso p).2 ((key p).1 (hR (Elem R) σ hobj (fun q hq => (key q).2 ((hiso q).1 (hT q hq)))))
