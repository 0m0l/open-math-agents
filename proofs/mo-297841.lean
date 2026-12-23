import OMAStatements.S_mo_297841

open OMA.S_mo_297841

namespace TreeFlips

def act (f : ℕ → Bool) : List Bool → List Bool
  | [] => []
  | b :: u => (if f 0 then !b else b) :: act (fun n => f (n + 1)) u

theorem twice (f : ℕ → Bool) (u : List Bool) : act f (act f u) = u := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => cases h : f 0 <;> simp [act, h, ih]

theorem append (f : ℕ → Bool) (u v : List Bool) :
    act f (u ++ v) = act f u ++ act (fun n => f (n + u.length)) v := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => simp [act, ih, Nat.add_assoc]

theorem preserves (f : ℕ → Bool) {u v : List Bool} (h : u <+: v) :
    act f u <+: act f v := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨_, (append f u w).symm⟩

def aut (f : ℕ → Bool) : BinaryTreeAut :=
  ⟨⟨act f, act f, twice f, twice f⟩, by
    intro u v
    change u <+: v ↔ act f u <+: act f v
    refine ⟨preserves f, fun h => ?_⟩
    simpa only [twice] using preserves f h⟩

theorem recover (n : ℕ) (f g : ℕ → Bool) (h : ∀ u, act f u = act g u) :
    f n = g n := by
  induction n generalizing f g with
  | zero =>
    have e := h [false]
    cases hf : f 0 <;> cases hg : g 0 <;> simp_all [act]
  | succ n ih =>
    apply ih (fun i => f (i + 1)) (fun i => g (i + 1))
    intro u
    exact (List.cons.inj (h (false :: u))).2

theorem inj : Function.Injective aut := by
  intro f g h
  funext n
  exact recover n f g (fun u => congrArg (fun a : BinaryTreeAut => a.1 u) h)

end TreeFlips

theorem OMA.solution : type_of% @OMA.S_mo_297841.main := by
  refine ⟨?_, TreeFlips.aut, TreeFlips.inj, TreeFlips.twice⟩
  intro hc
  letI : Countable (ℕ → Bool) := TreeFlips.inj.countable
  obtain ⟨s, hs⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hs (fun i => !(s i i))
  have e := congrFun hk k
  change s k k = !(s k k) at e
  cases h : s k k <;> simp [h] at e
