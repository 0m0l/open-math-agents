import OMAStatements.S_srs_one_rule_wenzel
import Mathlib

namespace OMA_Helpers

abbrev W := List (Fin 2)
def L : W := [0,1,0,1,1,1,0,1,1,0,1]
def P : W := [0,1,1,0,1,1,1,0,1,0,1,1,1,0]
def S (s t : W) : Prop := ∃ u x : W, s = u ++ (L ++ x) ∧ t = u ++ (P ++ x)

inductive Tok | A | B | D | F | G
open Tok

def str : Tok → W
  | A => [0,1,0,1,1,1]
  | B => [0,1,1,0,1,1,1]
  | D => [0,0,1,1,1]
  | F => [0,1,0,1,1,1,0,1,1]
  | G => [0,0,1,1,1,0,1,1]

def flat : List Tok → W
  | [] => []
  | a :: w => str a ++ flat w

def act : Tok → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | A, (x, _, z) => (x + 4*z + 1, 4*z, z)
  | B, (x, y, z) => (x + 6, 4*z, y + 2)
  | F, (x, y, _) => (x + 2*y + 7, y, y + 2)
  | D, (x, _, _) | G, (x, _, _) => (x, 0, 0)

def wt : List Tok → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | a :: w => act a (wt w)

def Dec (w w' : List Tok) : Prop :=
  (wt w').1 < (wt w).1 ∧ (wt w').2.1 ≤ (wt w).2.1 ∧ (wt w').2.2 ≤ (wt w).2.2

theorem Dec.cons (a : Tok) {w w' : List Tok} (h : Dec w w') : Dec (a :: w) (a :: w') := by
  rcases hp : wt w with ⟨x, y, z⟩
  rcases hq : wt w' with ⟨i, j, k⟩
  cases a <;> simp only [Dec, wt, hp, hq, act] at h ⊢ <;> omega

inductive Out (w : List Tok) (v t : W) : Prop
  | tok (w' : List Tok) (h : Dec w w') (e : t = flat w' ++ 0 :: v)
  | inn (v1 : W) (h : S v v1) (e : t = flat w ++ 0 :: v1)
  | cross (w' : List Tok) (c : Fin 2) (y v1 : W) (h : v = c :: (y ++ v1))
      (e : t = flat w' ++ 0 :: v1)

theorem Out.cons (a : Tok) {w : List Tok} {v t : W} (h : Out w v t) :
    Out (a :: w) v (str a ++ t) := by
  cases h with
  | tok w' h e => exact .tok (a :: w') (h.cons a) (by simp [flat, e])
  | inn v1 h e => exact .inn v1 h (by simp [flat, e])
  | cross w' c y v1 h e => exact .cross (a :: w') c y v1 h (by simp [flat, e])

theorem peel (a : Tok) (q u x : W) (h : str a ++ 0 :: q = u ++ (L ++ x)) :
    (∃ u', u = str a ++ u') ∨ (u = [] ∧ (a = A ∨ a = F)) := by
  cases a <;> simp only [str] at h ⊢ <;>
  rcases u with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, u⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
  simp [L] at h ⊢ <;> grind

theorem flat_zero (w : List Tok) (v : W) : ∃ q, flat w ++ 0 :: v = 0 :: q := by
  cases w with
  | nil => exact ⟨v, rfl⟩
  | cons a w => cases a <;> exact ⟨_, rfl⟩

theorem inv (v : W) : ∀ (w : List Tok) (u x : W),
    flat w ++ 0 :: v = u ++ (L ++ x) → Out w v (u ++ (P ++ x)) := by
  intro w
  induction w with
  | nil =>
    intro u x h
    rcases u with _ | ⟨c, u⟩
    · simp [flat, L] at h
      exact .cross [B, A] 1 [0,1,1,1,0,1,1,0,1] x (by rw [h]; rfl) rfl
    · simp only [flat, List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact .inn _ ⟨u, x, h, rfl⟩ rfl
  | cons a w ih =>
    intro u x h
    obtain ⟨q, hq⟩ := flat_zero w v
    rw [flat, List.append_assoc] at h
    rcases peel a q u x (by rw [← hq]; exact h) with ⟨u', rfl⟩ | ⟨rfl, ha⟩
    · rw [List.append_assoc] at h ⊢
      exact (ih u' x (List.append_cancel_left h)).cons a
    · rcases ha with rfl | rfl
      · rcases w with _ | ⟨b, w⟩
        · simp [flat, str, L] at h
          exact .cross [B, A] 1 [1,0,1] x (by rw [h]; rfl) rfl
        · cases b <;> simp [flat, str, L] at h; subst x
          exact .tok (B :: F :: w) (by simp only [Dec, wt, act]; omega) rfl
      · rcases w with _ | ⟨b, w⟩
        · simp [flat, str, L] at h
          exact .cross [B, A] 1 [] x h rfl
        · cases b <;> simp [flat, str, L] at h <;> subst x
          · exact .tok (B :: A :: D :: w) (by simp only [Dec, wt, act]; omega) rfl
          · exact .tok (B :: A :: A :: w) (by simp only [Dec, wt, act]; omega) rfl
          · exact .tok (B :: A :: G :: w) (by simp only [Dec, wt, act]; omega) rfl

abbrev SN (s : W) : Prop := Acc (fun t s => S s t) s

theorem main_aux (v : W) (hv : SN v) :
    ∀ p v', v = p ++ v' → ∀ w, SN (flat w ++ 0 :: v') := by
  induction hv with
  | intro v _ ihv =>
    intro p v'
    induction hn : v'.length using Nat.strong_induction_on generalizing p v' with
    | _ n ihn =>
      intro hp w
      induction hm : (wt w).1 using Nat.strong_induction_on generalizing w with
      | _ m ihm =>
        refine Acc.intro _ ?_
        rintro t ⟨u, x, h, rfl⟩
        rcases inv v' w u x h with ⟨w', hd, e⟩ | ⟨v1, ⟨u1, x1, h1, h2⟩, e⟩ | ⟨w', c, y, v1, h1, e⟩
        · rw [e]; exact ihm _ (hm ▸ hd.1) w' rfl
        · rw [e]
          exact ihv (p ++ v1) ⟨p ++ u1, x1, by simp [hp, h1], by simp [h2]⟩ p v1 rfl w
        · rw [e]
          exact ihn v1.length (by rw [← hn, h1]; simp) (p ++ c :: y) v1 rfl
            (by simp [hp, h1]) w'

theorem all_sn : ∀ s : W, SN s
  | [] => Acc.intro _ (by rintro t ⟨u, x, h, _⟩; simp [L] at h)
  | c :: s => by
    have ih := all_sn s
    fin_cases c
    · exact main_aux s ih [] s rfl []
    · change SN (1 :: s)
      induction ih with
      | intro s _ ih =>
        refine Acc.intro _ ?_
        rintro t ⟨u, x, h, rfl⟩
        rcases u with _ | ⟨c, u⟩
        · simp [L] at h
        · simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          exact ih _ ⟨u, x, h, rfl⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_srs_one_rule_wenzel.main := by
  rintro ⟨f, hf⟩
  have hw : WellFounded (fun t s => OMA_Helpers.S s t) := ⟨OMA_Helpers.all_sn⟩
  obtain ⟨s, ⟨n, rfl⟩, h⟩ := hw.has_min (Set.range f) (Set.range_nonempty f)
  obtain ⟨u, v, l, r, hR, h1, h2⟩ := hf n
  simp only [OMA.S_srs_one_rule_wenzel.R, List.mem_singleton, Prod.mk.injEq] at hR
  obtain ⟨rfl, rfl⟩ := hR
  exact h _ (Set.mem_range_self (n+1)) ⟨u, v, by rw [h1, List.append_assoc, OMA_Helpers.L],
    by rw [h2, List.append_assoc, OMA_Helpers.P]⟩
