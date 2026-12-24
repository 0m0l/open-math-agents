import OMAStatements.S_mo_403170
import Mathlib

open OMA.S_mo_403170

namespace OMA.P_mo_403170

theorem trans {k A B C} (h : Reachable k A B) (g : Reachable k B C) : Reachable k A C := by
  induction h with
  | refl => exact g
  | step h _ ih => exact .step h (ih g)

theorem one {A B} (f : Term [] (.arr A B)) (h : f.size ≤ 18) : Reachable 18 A B :=
  .step ⟨f, h⟩ .refl

def Build (A : Ty) : Prop := ∀ X : Ty, Reachable 18 X (.prod X A)

theorem mp {A B} (f : Build (.arr A B)) (a : Build A) : Build B := by
  intro X
  refine trans (f X) (trans (a _) (one (.lam (.pair
    (.fst (.fst (.var .here)))
    (.app (.snd (.fst (.var .here))) (.snd (.var .here))))) ?_))
  norm_num [Term.size, Member.depth]

theorem bid (A : Ty) : Build (.arr A A) := by
  intro X
  exact one (.lam (.pair (.var .here) (.lam (.var .here)))) (by norm_num [Term.size, Member.depth])

theorem bf (A B : Ty) : Build (.arr (.prod A B) A) := by
  intro X
  exact one (.lam (.pair (.var .here) (.lam (.fst (.var .here))))) (by norm_num [Term.size, Member.depth])

theorem bs (A B : Ty) : Build (.arr (.prod A B) B) := by
  intro X
  exact one (.lam (.pair (.var .here) (.lam (.snd (.var .here))))) (by norm_num [Term.size, Member.depth])

theorem comp {A B C} (f : Build (.arr B C)) (g : Build (.arr A B)) :
    Build (.arr A C) := by
  have h : Build (.arr (.arr B C) (.arr (.arr A B) (.arr A C))) := by
    intro X
    exact one (.lam (.pair (.var .here) (.lam (.lam (.lam
      (.app (.var (.there (.there .here))) (.app (.var (.there .here)) (.var .here)))))))) (by norm_num [Term.size, Member.depth])
  exact mp (mp h f) g

theorem bscomb (A B C : Ty) :
    Build (.arr (.arr A (.arr B C)) (.arr (.arr A B) (.arr A C))) := by
  intro X
  exact one (.lam (.pair (.var .here) (.lam (.lam (.lam
    (.app (.app (.var (.there (.there .here))) (.var .here))
          (.app (.var (.there .here)) (.var .here)))))))) (by norm_num [Term.size, Member.depth])

theorem bpair (A B C : Ty) :
    Build (.arr (.arr A B) (.arr (.arr A C) (.arr A (.prod B C)))) := by
  intro X
  exact one (.lam (.pair (.var .here) (.lam (.lam (.lam
    (.pair (.app (.var (.there (.there .here))) (.var .here))
           (.app (.var (.there .here)) (.var .here)))))))) (by norm_num [Term.size, Member.depth])

theorem bcurry (E A B : Ty) :
    Build (.arr (.arr (.prod A E) B) (.arr E (.arr A B))) := by
  intro X
  exact one (.lam (.pair (.var .here) (.lam (.lam (.lam
    (.app (.var (.there (.there .here))) (.pair (.var .here) (.var (.there .here))))))))) (by norm_num [Term.size, Member.depth])

theorem bunit : Build .unit := by
  intro X
  exact one (.lam (.pair (.var .here) .tt)) (by norm_num [Term.size, Member.depth])

def env : List Ty → Ty
  | [] => .unit
  | A :: Γ => .prod A (env Γ)

theorem bvar {Γ A} (m : Member A Γ) : Build (.arr (env Γ) A) := by
  induction m with
  | here => exact bf _ _
  | there m ih => exact comp ih (bs _ _)

theorem bterm {Γ A} (t : Term Γ A) : Build (.arr (env Γ) A) := by
  induction t with
  | var m => exact bvar m
  | tt =>
    intro X
    exact one (.lam (.pair (.var .here) (.lam .tt))) (by norm_num [Term.size, Member.depth])
  | lam t ih => exact mp (bcurry _ _ _) ih
  | app f a hf ha => exact mp (mp (bscomb _ _ _) hf) ha
  | pair a b ha hb => exact mp (mp (bpair _ _ _) ha) hb
  | fst p hp => exact comp (bf _ _) hp
  | snd p hp => exact comp (bs _ _) hp

theorem widen {A B} (h : Reachable 18 A B) : Reachable 1000 A B := by
  induction h with
  | refl => exact .refl
  | step h _ ih =>
    obtain ⟨f, hf⟩ := h
    exact .step ⟨f, by omega⟩ ih

theorem pos {Γ A} (t : Term Γ A) : 0 < t.size := by
  cases t <;> simp [Term.size] <;> omega

theorem tiny {Γ A} (t : Term Γ A) (h : t.size ≤ 1) :
    A = .unit ∨ ∃ m : Member A Γ, m.depth = 0 := by
  cases t with
  | var m => exact Or.inr ⟨m, by simp [Term.size] at h; omega⟩
  | tt => exact Or.inl rfl
  | lam t => have := pos t; simp [Term.size] at h; omega
  | app f a => have := pos f; have := pos a; simp [Term.size] at h; omega
  | pair a b => have := pos a; have := pos b; simp [Term.size] at h; omega
  | fst p => have := pos p; simp [Term.size] at h; omega
  | snd p => have := pos p; simp [Term.size] at h; omega

theorem small {A B} (f : Term [] (.arr A B)) (h : f.size ≤ 2) :
    A = B ∨ B = .unit := by
  cases f with
  | var m => cases m
  | app f a => have := pos f; have := pos a; simp [Term.size] at h; omega
  | fst p =>
    cases p with
    | var m => cases m
    | pair a b => have := pos a; have := pos b; simp [Term.size] at h; omega
    | app f a => have := pos f; have := pos a; simp [Term.size] at h; omega
    | fst p => have := pos p; simp [Term.size] at h; omega
    | snd p => have := pos p; simp [Term.size] at h; omega
  | snd p =>
    cases p with
    | var m => cases m
    | pair a b => have := pos a; have := pos b; simp [Term.size] at h; omega
    | app f a => have := pos f; have := pos a; simp [Term.size] at h; omega
    | fst p => have := pos p; simp [Term.size] at h; omega
    | snd p => have := pos p; simp [Term.size] at h; omega
  | lam t =>
    have ht : t.size ≤ 1 := by simp [Term.size] at h; omega
    rcases tiny t ht with h | ⟨m, hm⟩
    · exact Or.inr h
    · cases m with
      | here => exact Or.inl rfl
      | there m => cases m

theorem stay {A B} (h : Reachable 2 A B) : A = .unit → B = .unit := by
  induction h with
  | refl => exact id
  | step h _ ih =>
    obtain ⟨f, hf⟩ := h
    rcases small f hf with e | e
    · exact fun ha => ih (e.symm.trans ha)
    · exact fun _ => ih e

def sem : Ty → Prop
  | .atom _ => False
  | .unit => True
  | .prod A B => sem A ∧ sem B
  | .arr A B => sem A → sem B

theorem sound {Γ A} (t : Term Γ A) : (∀ {B}, Member B Γ → sem B) → sem A := by
  induction t with
  | var m => exact fun h => h m
  | tt => exact fun _ => True.intro
  | lam t ih =>
    intro h a
    apply ih
    intro B m
    cases m with
    | here => exact a
    | there m => exact h m
  | app f a hf ha => exact fun h => hf h (ha h)
  | pair a b ha hb => exact fun h => ⟨ha h, hb h⟩
  | fst p hp => exact fun h => (hp h).1
  | snd p hp => exact fun h => (hp h).2

end OMA.P_mo_403170

open OMA.P_mo_403170

theorem OMA.solution : type_of% @OMA.S_mo_403170.main := by
  have all : ∀ A : Ty, Nonempty (Term [] A) → Reachable 18 .unit A := by
    intro A ⟨t⟩
    exact trans (mp (bterm t) bunit .unit) (one (.lam (.snd (.var .here))) (by norm_num [Term.size, Member.depth]))
  refine ⟨all, fun A h => widen (all A h), fun h => ?_, ?_, ?_⟩
  · exact Ty.noConfusion (stay h rfl)
  · exact ⟨.lam (.lam (.lam (.app (.app (.var (.there (.there .here))) (.var .here))
        (.app (.var (.there .here)) (.var .here)))))⟩
  · rintro ⟨t⟩
    exact sound t (fun m => nomatch m)
