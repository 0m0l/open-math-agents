import OMAStatements.S_mo_477002
import Mathlib

open CategoryTheory
open OMA.S_mo_477002

theorem isCart_thin {X : Type} [Preorder X] (p : X ⥤ B) {x y : X} (u : x ⟶ y)
    (h : ∀ z, z ≤ y → p.obj z ≤ p.obj x → z ≤ x) : IsCart p u := by
  intro z v g _
  refine ⟨homOfLE (h z (leOfHom v) (leOfHom g)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun w _ => Subsingleton.elim _ _⟩

theorem not_isCart_thin {X : Type} [Preorder X] (p : X ⥤ B) {x y : X} (u : x ⟶ y) (z : X)
    (hz : z ≤ y) (hz2 : p.obj z ≤ p.obj x) (hn : ¬ z ≤ x) : ¬ IsCart p u := by
  intro hc
  obtain ⟨w, _, _⟩ := hc z (homOfLE hz) (homOfLE hz2) (Subsingleton.elim _ _)
  exact hn (leOfHom w)

def qFun : Fin 3 → Fin 2 := ![0, 0, 1]
theorem qFun_mono : Monotone qFun := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [qFun] <;> decide
def tFun : Fin 2 → Fin 3 := ![0, 2]
theorem tFun_mono : Monotone tFun := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [tFun] <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_477002.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ p hp
    have hl : ∀ y : C, ∃ (x : C) (u : x ⟶ y), p.obj x = 0 ∧ IsCart p u := by
      intro y
      obtain ⟨x, u, h, -, hc⟩ := hp y 0 (homOfLE (Fin.zero_le _))
      exact ⟨x, u, h, hc⟩
    choose X U hX hcart using hl
    have factor : ∀ (z y : C), p.obj z = 0 → (z ⟶ y) → Nonempty (z ⟶ X y) := by
      intro z y hz v
      obtain ⟨w, _, _⟩ := hcart y z v (eqToHom (hz.trans (hX y).symm)) (Subsingleton.elim _ _)
      exact ⟨w⟩
    constructor
    · intro F G hFG
      have hobj : ∀ y, F.obj y = G.obj y := by
        intro y
        have h1 : F.obj (X y) = F.obj y := Discrete.ext (Discrete.eq_of_hom (F.map (U y)))
        have h2 : G.obj (X y) = G.obj y := Discrete.ext (Discrete.eq_of_hom (G.map (U y)))
        have h3 : F.obj (X y) = G.obj (X y) :=
          congrArg (fun H : ZeroFiber p ⥤ D => H.obj ⟨X y, hX y⟩) hFG
        rw [← h1, ← h2, h3]
      exact CategoryTheory.Functor.ext hobj (fun _ _ _ => Subsingleton.elim _ _)
    · intro H
      have hH : ∀ (a b : ZeroFiber p), (a.obj ⟶ b.obj) → H.obj a = H.obj b :=
        fun a b f => Discrete.ext (Discrete.eq_of_hom (H.map (ObjectProperty.homMk f)))
      let Fo : C → D := fun y => H.obj ⟨X y, hX y⟩
      have hmap : ∀ {y y' : C}, (y ⟶ y') → Fo y = Fo y' := by
        intro y y' f
        obtain ⟨w⟩ := factor (X y) y' (hX y) (U y ≫ f)
        exact hH ⟨X y, hX y⟩ ⟨X y', hX y'⟩ w
      let F : C ⥤ D :=
        { obj := Fo
          map := fun f => eqToHom (hmap f)
          map_id := fun _ => Subsingleton.elim _ _
          map_comp := fun _ _ => Subsingleton.elim _ _ }
      refine ⟨F, ?_⟩
      exact CategoryTheory.Functor.ext (fun a => hH ⟨X a.obj, hX a.obj⟩ a (U a.obj))
        (fun _ _ _ => Subsingleton.elim _ _)
  · intro hb
    have hne : ∀ a : ZeroFiber ((Functor.const (Discrete Unit)).obj (1 : B)), False := by
      intro a
      have h := a.property
      change (1 : Fin 2) = 0 at h
      exact absurd h (by decide)
    have := hb.1 (a₁ := (Functor.const (Discrete Unit)).obj (⟨true⟩ : D))
      (a₂ := (Functor.const (Discrete Unit)).obj (⟨false⟩ : D))
      (CategoryTheory.Functor.ext (fun a => (hne a).elim) (fun a _ _ => (hne a).elim))
    have h2 := congrArg (fun F : Discrete Unit ⥤ D => (F.obj ⟨()⟩).as) this
    simp at h2
  · let q : Fin 3 ⥤ Fin 2 := qFun_mono.functor
    let T : Fin 2 ⥤ Fin 3 := tFun_mono.functor
    have fib_id : IsFib (𝟭 (Fin 2)) := by
      intro y b f
      exact ⟨b, f, rfl, by simp, isCart_thin _ f (fun z _ h2 => h2)⟩
    have fib_q : IsFib q := by
      intro y b f
      have hf := leOfHom f
      fin_cases y <;> fin_cases b
      · exact ⟨0, 𝟙 _, rfl, Subsingleton.elim _ _,
          isCart_thin _ _ (fun z hz _ => hz)⟩
      · exact absurd hf (by decide)
      · exact ⟨1, 𝟙 _, rfl, Subsingleton.elim _ _,
          isCart_thin _ _ (fun z hz _ => hz)⟩
      · exact absurd hf (by decide)
      · exact ⟨1, homOfLE (by decide), rfl, Subsingleton.elim _ _,
          isCart_thin _ _ (fun z _ h2 => by
            fin_cases z <;> simp_all [q, qFun, Monotone.functor] <;> decide)⟩
      · exact ⟨2, 𝟙 _, rfl, Subsingleton.elim _ _,
          isCart_thin _ _ (fun z hz _ => hz)⟩
    have hTq : T ⋙ q = 𝟭 (Fin 2) :=
      CategoryTheory.Functor.ext (fun x => by fin_cases x <;> rfl) (fun _ _ _ => Subsingleton.elim _ _)
    refine ⟨Fin 2, Fin 3, inferInstance, inferInstance, 𝟭 _, q, T, fib_id, fib_q, hTq, 0, 1,
      homOfLE (by decide), isCart_thin _ _ (fun z _ h2 => h2), ?_⟩
    exact not_isCart_thin q (T.map (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)) 1 (by decide)
      (by decide) (by decide)
