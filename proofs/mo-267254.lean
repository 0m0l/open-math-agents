import OMAStatements.S_mo_267254
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2C
open OMA.S_mo_267254

theorem part1 (n i m j : Nat) (h1 : i ≤ m) (h2 : m ≤ j) (k : Fin n) :
    addChar (intervalChar n i m) (intervalChar n m j) k = intervalChar n i j k := by
  unfold addChar intervalChar
  split_ifs <;> omega

theorem phi_sub {n : Nat} {A M : Type} [CommRing A] [CommRing M]
    {gA : GradedRing n A} {gM : GradedRing n M} (Φ : GradedHom gA gM) (a b : A) :
    Φ.toFun (a - b) = Φ.toFun a - Φ.toFun b := by
  have := Φ.map_add (a - b) b
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem part2 (n : Nat) (A M : Type) [CommRing A] [CommRing M]
      (gA : GradedRing n A) (gM : GradedRing n M) (Φ : GradedHom gA gM) (χ : Fin n → Nat) :
      PieceInjective Φ χ ↔ ∀ a : A, gA.grade χ a → Φ.toFun a = 0 → quiverIdeal Φ a := by
  constructor
  · intro h a ha h0
    have := h (Quotient.mk (idealSetoid Φ) a) (Quotient.mk (idealSetoid Φ) 0)
      ⟨a, ha, rfl⟩ ⟨0, gA.zero_mem χ, rfl⟩ (by
        show Φ.toFun a = Φ.toFun 0
        rw [h0, Φ.map_zero])
    have h2 := Quotient.exact this
    change quiverIdeal Φ (a - 0) at h2
    rwa [sub_zero] at h2
  · intro h q1 q2 ⟨a1, ha1, e1⟩ ⟨a2, ha2, e2⟩ heq
    subst e1 e2
    apply Quotient.sound
    change quiverIdeal Φ (a1 - a2)
    apply h
    · rw [sub_eq_add_neg]; exact gA.add_mem χ ha1 (gA.neg_mem χ ha2)
    · rw [phi_sub]
      change Φ.toFun a1 = Φ.toFun a2 at heq
      rw [heq, sub_self]

theorem part3 (n : Nat) (A M : Type) [CommRing A] [CommRing M]
      (gA : GradedRing n A) (gM : GradedRing n M) (Φ : GradedHom gA gM) :
      (∀ q1 q2 : QuiverQuot Φ, inducedMap Φ q1 = inducedMap Φ q2 → q1 = q2) ↔
        ∀ a : A, Φ.toFun a = 0 → quiverIdeal Φ a := by
  constructor
  · intro h a h0
    have := h (Quotient.mk (idealSetoid Φ) a) (Quotient.mk (idealSetoid Φ) 0) (by
        show Φ.toFun a = Φ.toFun 0
        rw [h0, Φ.map_zero])
    have h2 := Quotient.exact this
    change quiverIdeal Φ (a - 0) at h2
    rwa [sub_zero] at h2
  · intro h q1 q2 heq
    induction q1 using Quotient.inductionOn with
    | h a1 =>
    induction q2 using Quotient.inductionOn with
    | h a2 =>
    apply Quotient.sound
    change quiverIdeal Φ (a1 - a2)
    apply h
    rw [phi_sub]
    change Φ.toFun a1 = Φ.toFun a2 at heq
    rw [heq, sub_self]

theorem part4 (n : Nat) (A M : Type) [CommRing A] [CommRing M]
      (gA : GradedRing n A) (gM : GradedRing n M) (Φ : GradedHom gA gM)
      (i j : Nat) (hij : i < j) (hjn : j ≤ n) :
      PieceInjective Φ (intervalChar n i j) ∧
      ((∀ y : M, gM.grade (intervalChar n i j) y →
          ∃ a : A, gA.grade (intervalChar n i j) a ∧ Φ.toFun a = y) →
        ∀ y : M, gM.grade (intervalChar n i j) y →
          ∃ q : QuiverQuot Φ, quotGrade Φ (intervalChar n i j) q ∧
            inducedMap Φ q = y ∧
            ∀ q' : QuiverQuot Φ, quotGrade Φ (intervalChar n i j) q' →
              inducedMap Φ q' = y → q' = q) := by
  have hinj : PieceInjective Φ (intervalChar n i j) := by
    rw [part2]
    intro a ha h0
    exact IdealGen.gen ⟨h0, i, j, hij, hjn, ha⟩
  refine ⟨hinj, ?_⟩
  intro hs y hy
  obtain ⟨a, ha, rfl⟩ := hs y hy
  refine ⟨Quotient.mk (idealSetoid Φ) a, ⟨a, ha, rfl⟩, rfl, ?_⟩
  intro q' hq' he
  exact hinj q' _ hq' ⟨a, ha, rfl⟩ he

def gA1 : GradedRing 1 (ℤ × ℤ) where
  grade χ a := χ 0 = 1 → a.2 = 0
  zero_mem _ _ := rfl
  add_mem χ {a b} ha hb h := by simp [ha h, hb h]
  neg_mem χ {a} ha h := by simp [ha h]
  mul_mem χ1 χ2 {a b} ha hb h := by
    simp only [addChar] at h
    simp only [Prod.snd_mul]
    rcases Nat.lt_or_ge (χ1 0) 1 with h1 | h1
    · rw [hb (by omega), mul_zero]
    · rw [ha (by omega), zero_mul]

def gZ1 : GradedRing 1 ℤ where
  grade _ _ := True
  zero_mem _ := trivial
  add_mem _ _ _ _ _ := trivial
  neg_mem _ _ _ := trivial
  mul_mem _ _ _ _ _ _ := trivial

def Φ1 : GradedHom gA1 gZ1 where
  toFun a := a.1
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_grade _ _ _ := trivial

theorem ideal1 (x : ℤ × ℤ) (hx : quiverIdeal Φ1 x) : x = 0 := by
  induction hx with
  | zero => rfl
  | gen h =>
    obtain ⟨h0, i, j, hij, hj, hg⟩ := h
    rename_i y
    have h2 : y.2 = 0 := hg (by simp [intervalChar]; omega)
    ext
    · exact h0
    · exact h2
  | add _ _ ih1 ih2 => rw [ih1, ih2, add_zero]
  | mul r _ ih => rw [ih, mul_zero]

def Φ2 : GradedHom gZ1 gZ1 where
  toFun a := a
  map_zero := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_grade _ _ _ := trivial

theorem part5a : ∃ (A M : Type) (instA : CommRing A) (instM : CommRing M)
      (gA : @GradedRing 1 A instA) (gM : @GradedRing 1 M instM)
      (Φ : @GradedHom 1 A M instA instM gA gM),
      (∃ x : A, gA.grade (fun _ => 1) x ∧ Φ.toFun x ≠ 0) ∧
      @PieceInjective 1 A M instA instM gA gM Φ (fun _ => 1) ∧
      ¬ @PieceInjective 1 A M instA instM gA gM Φ (fun _ => 2) := by
  refine ⟨ℤ × ℤ, ℤ, inferInstance, inferInstance, gA1, gZ1, Φ1, ⟨(1, 0), fun _ => rfl, by
    simp [Φ1]⟩, ?_, ?_⟩
  · rw [part2]
    intro a ha h0
    have : a = 0 := by
      ext
      · exact h0
      · exact ha rfl
    subst this
    exact IdealGen.zero
  · rw [part2]
    intro h
    have := ideal1 _ (h (0, 1) (fun h => by simp at h) rfl)
    simp at this

theorem part5b : ∃ (A M : Type) (instA : CommRing A) (instM : CommRing M)
      (gA : @GradedRing 1 A instA) (gM : @GradedRing 1 M instM)
      (Φ : @GradedHom 1 A M instA instM gA gM),
      (∃ x : A, gA.grade (fun _ => 1) x ∧ Φ.toFun x ≠ 0) ∧
      (∃ y : A, gA.grade (fun _ => 2) y ∧ Φ.toFun y ≠ 0) ∧
      ∀ χ : Fin 1 → Nat, @PieceInjective 1 A M instA instM gA gM Φ χ := by
  refine ⟨ℤ, ℤ, inferInstance, inferInstance, gZ1, gZ1, Φ2, ⟨1, trivial, by simp [Φ2]⟩,
    ⟨1, trivial, by simp [Φ2]⟩, ?_⟩
  intro χ
  rw [part2]
  intro a _ h0
  change a = 0 at h0
  subst h0
  exact IdealGen.zero

end OMA.X210w2C

theorem OMA.solution : type_of% @OMA.S_mo_267254.main :=
  ⟨OMA.X210w2C.part1, OMA.X210w2C.part2, OMA.X210w2C.part3, OMA.X210w2C.part4,
    OMA.X210w2C.part5a, OMA.X210w2C.part5b⟩
