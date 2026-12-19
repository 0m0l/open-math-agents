import OMAStatements.S_oeis_a086522

/-!
Vim Wenders observed the missing mean 19 in OEIS A086522.
First Lean proof: PR #25653. We classify all the means through 19
using the residue modulo three preserved after the first edge.
-/

open OMA.S_oeis_a086522

noncomputable section

private abbrev t (n : ℕ) := (pre n).headD 0

private def allowed (l : List ℕ) (a b : ℕ) : Prop :=
  b.Prime ∧ b ∉ l ∧ ∃ r : ℕ, r.Prime ∧ b+a = 2*r

private lemma start : next [3] 3 = 7 ∧ next [7,3] 7 = 19 := by
  constructor <;> unfold next <;> apply IsLeast.csInf_eq
  all_goals
    constructor
    · first
      | exact ⟨by decide, by decide, 5, by decide, rfl⟩
      | exact ⟨by decide, by decide, 13, by decide, rfl⟩
    · rintro q ⟨hp, fresh, r, hr, eq⟩
      by_contra! h
      have small : r ≤ 13 := by omega
      interval_cases q <;> interval_cases r <;> norm_num at *

private lemma edge (n : ℕ) : t (n+1) = 0 ∨ allowed (pre n) (t n) (t (n+1)) := by
  rcases Nat.eq_zero_or_pos (t (n+1)) with h | h
  · exact Or.inl h
  · exact Or.inr (Nat.sInf_mem (Nat.nonempty_of_pos_sInf h))

private abbrev Good (a : ℕ) := a = 0 ∨ a.Prime ∧ a%3 = 1 ∧ a ≠ 7

private lemma past (n : ℕ) : [3,7,19] ⊆ pre (n+2) ∧ Good (t (n+2)) := by
  induction n with
  | zero => simp [pre,t,start.1,start.2,Good]; decide
  | succ n ih =>
    obtain ⟨inc, prev⟩ := ih
    refine ⟨fun _ hi => List.mem_cons_of_mem _ (inc hi), ?_⟩
    rcases edge (n+2) with z | ⟨hp,fresh,r,hr,eq⟩
    · exact Or.inl z
    generalize hq : t (n+2+1) = q at *
    generalize ht : t (n+2) = a at *
    have avoid (x) (hx : x ∈ [3,7,19]) : q ≠ x := fun e => fresh (e ▸ inc hx)
    refine Or.inr ⟨hp, ?_, avoid 7 (by decide)⟩
    have dvd (p d : ℕ) (h : p.Prime) : p%d = 0 → d=1 ∨ d=p :=
      fun e => (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero e)
    have := dvd q 3 hp
    have := dvd q 2 hp
    have := dvd r 3 hr
    have := hr.two_le
    have := hp.two_le
    have := avoid 3 (by decide)
    rcases prev with z | ⟨pa,mod,_⟩
    · omega
    · have := pa.two_le
      have : a ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pa)
      omega

/-- Exactly two primes through 19 are means of successive terms. -/
private theorem smallMeans {p : ℕ} (h : p ≤ 19) : IsTerm p ↔ p = 5 ∨ p = 13 := by
  have one : t 1 = 7 := start.1
  have two : t 2 = 19 := by simp [t,pre,start.1,start.2]
  constructor
  · rintro ⟨hp, _|k, hn, eq⟩
    · omega
    change t k + t (k+1) = 2*p at eq
    rcases k with _|_|k
    · change 3 + t 1 = _ at eq; omega
    · change t 1 + t 2 = _ at eq; omega
    change t (k+2) + t (k+3) = 2*p at eq
    have nq : t (k+3) ≠ 19 := by
      rcases edge (k+2) with z | ⟨_,fresh,_⟩
      · rw [show t (k+3) = 0 from z]; decide
      · exact fun e => fresh (e ▸ (past k).1 (by decide))
    have bound : ∀ a b : Fin 39, Good a → Good b → b.val ≠ 19 →
        ∀ p : Fin 20, p.val.Prime → a.val+b.val = 2*p.val → p.val=13 := by decide +kernel
    exact Or.inr (bound ⟨t (k+2),by omega⟩ ⟨t (k+3),by omega⟩ (past k).2 (past (k+1)).2 nq ⟨p,by omega⟩ hp eq)
  · rintro (rfl | rfl)
    · exact ⟨by decide,1,by decide,show 3+t 1=10 by omega⟩
    · exact ⟨by decide,2,by decide,show t 1+t 2=26 by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a086522.main := by
  have h : ¬ IsTerm 19 := fun e => by have := (smallMeans (by decide)).mp e; omega
  exact ⟨h,fun all => h (all 19 (by decide) (by decide))⟩
