import OMAStatements.S_mo_131399

-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Iterated Tangent Category Construction, Jonathan Beardsley, https://mathoverflow.net/questions/131399
-- Statement and first proof by @AndrewG179 (lefttosolve2/open-math-agents#170805).
-- Shortened by @science-prince. Also compared with @keeperxy (#249826),
-- @scsa007316 (#224542) and @meat-daemon-404 (#257143).
open OMA.S_mo_131399 LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_131399.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro E B _ _ _ _ p
    constructor
    · intro g
      have add : ∀ t : fibers p, g.add t = t.1.1 + t.1.2 - g.zero (p t.1.1) := by
        rintro ⟨⟨x, y⟩, h⟩
        have xy : p x = p y := sub_eq_zero.mp h
        -- The kernel displacement has zero base, so the two unit pairs sum to (x,y).
        let k := y - g.zero (p x)
        have hk : p k = 0 := by simp [k, g.over_zero, xy]
        have e := congrArg₂ (· + ·) (g.right_unit x) (g.left_unit k)
        rw [← map_add] at e
        change _ = x + y - g.zero (p x)
        rw [add_sub_assoc]
        refine (congrArg g.add ?_).trans e
        apply Subtype.ext
        change (x, y) = (x + g.zero (p k), g.zero (p x) + k)
        simp [hk, show g.zero (p x) + k = y by unfold k; abel]
      refine ⟨add, fun x => ?_⟩
      have h := add ⟨(x, g.neg x), sub_eq_zero.mpr (g.over_neg x).symm⟩
      rw [g.inverse] at h
      change g.zero (p x) = x + g.neg x - g.zero (p x) at h
      rw [eq_sub_iff_add_eq, add_comm x] at h
      exact eq_sub_iff_add_eq.mpr h.symm
    · intro s hs
      let a := (fst R E E + snd R E E - s ∘ₗ p ∘ₗ fst R E E) ∘ₗ (fibers p).subtype
      refine ⟨⟨{ zero := s, add := a, neg := s ∘ₗ p + s ∘ₗ p - LinearMap.id
                 over_zero := hs
                 over_add := ?_, over_neg := ?_, left_unit := ?_, right_unit := ?_
                 assoc := ?_, comm := ?_, inverse := ?_ }, rfl⟩, ?_⟩
      · intro t
        have h : p t.1.1 = p t.1.2 := sub_eq_zero.mp t.2
        simp [a, hs, h]
      · intro x; simp [hs]
      · intro x; simp [a, hs]
      · intro x; simp [a]
      · intro t v h
        have e : p t.1.1 = p t.1.2 := sub_eq_zero.mp t.2
        simp [a, hs, ← h, ← e]
        abel
      · intro t
        have h : p t.1.1 = p t.1.2 := sub_eq_zero.mp t.2
        simp [a, h, add_comm]
      · intro x; simp [a]
      · let F := p.prod ((LinearMap.id - s ∘ₗ p).codRestrict (ker p) (fun x => by simp [hs]))
        refine ⟨{ F with invFun := fun y => s y.1 + y.2.1
                         left_inv := ?_, right_inv := ?_ }, fun _ => rfl, ?_⟩
        · intro x; simp [F]
        · intro y
          have h : p y.2.1 = 0 := y.2.2
          ext <;> simp [F, hs, h]
        · intro b; ext <;> simp [F, hs]
  · intro K L B _ _ _ _ _ _
    refine ⟨{ toFun := fun f => ⟨LinearMap.id.prodMap f, fun _ => rfl, fun b => by simp⟩
              invFun := fun f => snd R B L ∘ₗ f.1 ∘ₗ inr R B K
              left_inv := fun _ => rfl
              right_inv := ?_ }, fun _ _ => rfl⟩
    intro f
    apply Subtype.ext
    apply LinearMap.prod_ext
    · apply LinearMap.ext; intro b
      change (b, (f.1 (0, 0)).2) = f.1 (b, 0)
      rw [f.2.2, f.2.2]
    · apply LinearMap.ext; intro k
      exact Prod.ext (f.2.1 (0, k)).symm rfl
  · intro E _ _ p s hs
    -- Consecutive evaluations give linear kernel coordinates before any recursion.
    let ev (n : ℕ) : compatible p →ₗ[R] E n := proj n ∘ₗ (compatible p).subtype
    let F : compatible p →ₗ[R] E 0 × (∀ n, ker (p n)) :=
      (ev 0).prod (LinearMap.pi fun n =>
        (ev (n+1) - s n ∘ₗ ev n).codRestrict (ker (p n)) fun x => by
          change p n (x.1 (n+1) - s n (x.1 n)) = 0
          rw [map_sub, x.2 n, hs, sub_self])
    let lift (y : E 0 × (∀ n, ker (p n))) : ∀ n, E n :=
      Nat.rec (motive := E) y.1 fun n x => s n x + (y.2 n).1
    let G (y : E 0 × (∀ n, ker (p n))) : compatible p :=
      ⟨lift y, fun n => by
        change p n (s n (lift y n) + (y.2 n).1) = _
        rw [map_add, hs, (y.2 n).2, add_zero]⟩
    refine ⟨{ F with invFun := G, left_inv := ?_, right_inv := ?_ }, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · intro x
      apply Subtype.ext
      funext n
      induction n with
      | zero => rfl
      | succ n ih =>
        change (G (F x)).1 n = x.1 n at ih
        change s n ((G (F x)).1 n) + (x.1 (n+1) - s n (x.1 n)) = x.1 (n+1)
        rw [ih]; abel
    · intro y
      refine Prod.ext rfl (funext fun n => Subtype.ext ?_)
      change s n (lift y n) + (y.2 n).1 - s n (lift y n) = (y.2 n).1
      abel
