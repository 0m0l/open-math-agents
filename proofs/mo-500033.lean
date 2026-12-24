import OMAStatements.S_mo_500033
import Mathlib

-- Problem: mo-500033
-- Upstream: https://mathoverflow.net/questions/500033
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_500033
open OMA.S_mo_500033
variable (D : PreaddCat) (K : FinCoprod D) (P : FinProd D)

def total {A B : D.Obj} {n : Nat} (f : Fin n → D.Hom A B) (s : List (Fin n)) :=
  s.foldr (fun i a => D.add (f i) a) (D.zero A B)

lemma post {A B C : D.Obj} {n : Nat} (g : D.Hom B C) (f : Fin n → D.Hom A B)
    (s : List (Fin n)) :
    D.comp g (total D f s) = total D (fun i => D.comp g (f i)) s := by
  induction s with
  | nil => exact D.comp_zero g
  | cons i s ih => simp only [total, List.foldr_cons, D.comp_add] at ih ⊢; rw [ih]

lemma pre {A B C : D.Obj} {n : Nat} (g : D.Hom A B) (f : Fin n → D.Hom B C)
    (s : List (Fin n)) :
    D.comp (total D f s) g = total D (fun i => D.comp (f i) g) s := by
  induction s with
  | nil => exact D.zero_comp g
  | cons i s ih => simp only [total, List.foldr_cons, D.add_comp] at ih ⊢; rw [ih]

lemma single {A B : D.Obj} {n : Nat} (f : Fin n → D.Hom A B) (j : Fin n)
    (hz : ∀ i, i ≠ j → f i = D.zero A B) :
    total D f (List.finRange n) = f j := by
  suffices h : ∀ s : List (Fin n), s.Nodup →
      total D f s = if j ∈ s then f j else D.zero A B by
    simpa using h _ (List.nodup_finRange n)
  intro s hs
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hs
    change D.add (f i) (total D f s) = _
    rw [ih hd]
    by_cases e : i = j
    · subst i
      simp [hn, D.add_comm (f j), D.zero_add]
    · simp [hz i e, D.zero_add, Ne.symm e]

lemma entry (l : List D.Obj) (i j : Fin l.length) :
    D.comp (P.proj l j) (D.comp (normMap D K P l) (K.inj l i)) = kronHom D l i j := by
  rw [D.comp_assoc, normMap, P.proj_lift, K.desc_inj]

lemma iso (l : List D.Obj) :
    ∃ inv : D.Hom (P.prod l) (K.coprod l),
      D.comp (normMap D K P l) inv = D.id (P.prod l) ∧
      D.comp inv (normMap D K P l) = D.id (K.coprod l) := by
  refine ⟨total D (fun i => D.comp (K.inj l i) (P.proj l i)) (List.finRange l.length), ?_, ?_⟩
  · apply P.lift_uniq
    intro j
    rw [D.comp_id, post, post, single D _ j]
    · rw [D.comp_assoc (normMap _ _ _ _), D.comp_assoc, entry]
      simp [kronHom, D.id_comp]
    · intro i hi
      rw [D.comp_assoc (normMap _ _ _ _), D.comp_assoc, entry]
      simp [kronHom, hi, D.zero_comp]
  · apply K.desc_uniq
    intro j
    rw [D.id_comp, ← D.comp_assoc, pre, single D _ j]
    · rw [← D.comp_assoc, entry]
      simp [kronHom, D.comp_id]
    · intro i hi
      rw [← D.comp_assoc, entry]
      simp [kronHom, Ne.symm hi, D.comp_zero]

lemma natural (a b : List D.Obj) (h : a.length = b.length)
    (f : ∀ i : Fin a.length, D.Hom (a.get i) (b.get ⟨i.val, h ▸ i.isLt⟩)) :
    D.comp (prodMap D P a b h f) (normMap D K P a) =
      D.comp (normMap D K P b) (coprodMap D K a b h f) := by
  apply P.lift_uniq
  intro j
  apply K.desc_uniq
  intro i
  rw [D.comp_assoc, prodMap, P.proj_lift, ← D.comp_assoc, ← D.comp_assoc,
    ← D.comp_assoc, entry, ← D.comp_assoc, coprodMap, K.desc_inj,
    D.comp_assoc (normMap _ _ _ _), D.comp_assoc, entry]
  by_cases e : i.val = j.val
  · have e' : j = (⟨i.val, h ▸ i.isLt⟩ : Fin b.length) := Fin.ext e.symm
    subst j
    simp [kronHom, D.comp_id, D.id_comp]
  · have u : i ≠ (⟨j.val, h.symm ▸ j.isLt⟩ : Fin a.length) := fun q => e (congrArg Fin.val q)
    have v : (⟨i.val, h ▸ i.isLt⟩ : Fin b.length) ≠ j := fun q => e (congrArg Fin.val q)
    simp only [kronHom, dif_neg u, dif_neg v, D.comp_zero, D.zero_comp]

end OMA.Aux_mo_500033

open OMA.S_mo_500033 OMA.Aux_mo_500033

theorem OMA.solution : type_of% @OMA.S_mo_500033.main := by
  refine ⟨⟨?_, ?_, ?_⟩, iso, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro M m D K F G H c
    let l := dayFibObjs m D F G c
    exact ⟨fun u i => D.comp u (K.inj l i), K.desc l (H c),
      fun u => K.desc_uniq l _ _ u (K.desc_inj l _ _),
      fun f => funext (K.desc_inj l _ f)⟩
  · intro M m D P F G H c
    let l := dayFibObjs m D F G c
    exact ⟨fun u i => D.comp (P.proj l i) u, P.lift l (H c),
      fun u => P.lift_uniq l _ _ u (P.proj_lift l _ _),
      fun f => funext (P.proj_lift l _ f)⟩
  · intro D P
    exact ⟨⟨P.prod, P.proj, P.lift, P.proj_lift, P.lift_uniq⟩, rfl⟩
  · intro M m D K P F₁ F₂ G₁ G₂ α β c
    unfold dayRanMap dayLanMap normDay
    apply natural
  · intro D K P l
    unfold braidRanMap braidLanMap
    apply natural
  · intro M m D K P c
    exact iso _ K P _
  · intro D K P l
    unfold assocRanMap assocLanMap
    apply natural
  · refine ⟨⟨inferInstance, 0, Nat.add, Nat.add_assoc, Nat.add_comm, Nat.zero_add,
      natAddFib, ?_, ?_⟩, rfl, rfl, rfl⟩
    · intro n
      exact List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
    · intro n p
      obtain ⟨a, b⟩ := p
      simp only [natAddFib, List.mem_map, List.mem_range, Prod.mk.injEq]
      change _ ↔ a + b = n
      constructor
      · rintro ⟨k, hk, rfl, rfl⟩
        omega
      · intro h
        exact ⟨a, by omega, rfl, by omega⟩
