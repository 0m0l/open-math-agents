import OMAStatements.S_mo_451884
import Mathlib

open OMA.S_mo_451884

def OMA.qmul (N : Type) [CommMonoid N] :
    Quot (diagRel N) → Quot (diagRel N) → Quot (diagRel N) :=
  Quot.map₂ (fun p q : N × N => p * q)
    (fun a b₁ b₂ h => by
      obtain ⟨n, rfl⟩ := h
      exact ⟨n, by ext <;> simp [mul_assoc]⟩)
    (fun a₁ a₂ b h => by
      obtain ⟨n, rfl⟩ := h
      exact ⟨n, by ext <;> simp [mul_right_comm]⟩)

def OMA.qinv (N : Type) [CommMonoid N] : Quot (diagRel N) → Quot (diagRel N) :=
  Quot.map Prod.swap (fun a b h => by
    obtain ⟨n, rfl⟩ := h
    exact ⟨n, rfl⟩)

def OMA.inst (N : Type) [CommMonoid N] : CommGroup (Quot (diagRel N)) where
  mul := OMA.qmul N
  one := Quot.mk _ 1
  inv := OMA.qinv N
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk _) (mul_assoc a b c)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (one_mul a)
  mul_one := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (mul_one a)
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (Quot.mk _) (mul_comm a b)
  inv_mul_cancel := by
    rintro ⟨a⟩
    exact Eq.symm (Quot.sound (r := diagRel N) (a := 1) (b := Prod.swap a * a)
      ⟨a.1 * a.2, by ext <;> simp [mul_comm]⟩)

theorem OMA.solution : type_of% @OMA.S_mo_451884.main := by
  intro N _
  refine ⟨OMA.inst N, ?_, ?_⟩
  · intro p q
    rfl
  · intro G _ f
    let _ := OMA.inst N
    refine ⟨{ toFun := Quot.lift (fun p : N × N => (f p.1)⁻¹ * f p.2) ?_,
              map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
    · intro a b h
      obtain ⟨n, rfl⟩ := h
      simp only [map_mul, mul_inv]
      rw [mul_mul_mul_comm, inv_mul_cancel, mul_one]
    · exact inv_mul_cancel (f 1)
    · rintro ⟨a⟩ ⟨b⟩
      show (f (a * b).1)⁻¹ * f (a * b).2 = ((f a.1)⁻¹ * f a.2) * ((f b.1)⁻¹ * f b.2)
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]
      exact mul_mul_mul_comm _ _ _ _
    · intro n
      show (f 1)⁻¹ * f n = f n
      simp
    · intro g' hg'
      refine MonoidHom.ext fun x => ?_
      rcases x with ⟨p⟩
      have key : Quot.mk (diagRel N) p =
          (Quot.mk (diagRel N) (1, p.1))⁻¹ * Quot.mk (diagRel N) (1, p.2) := by
        show Quot.mk (diagRel N) p = Quot.mk (diagRel N) (Prod.swap (1, p.1) * (1, p.2))
        congr 1
        ext <;> simp
      show g' (Quot.mk (diagRel N) p) = (f p.1)⁻¹ * f p.2
      rw [key, map_mul, map_inv, hg', hg']
