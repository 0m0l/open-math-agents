import OMAStatements.S_mo_463542
import Mathlib

-- Problem: mo-463542
-- Upstream: https://mathoverflow.net/questions/463542
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_463542
namespace OMA.Aux_mo_463542
variable {k : Type} [Field k]
abbrev W (k : Type) := (Fin 3 → k) × (Fin 3 → k)

lemma lin (p : Fin 3) : IsCLinear k (@k3Proj k _ p) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> ext j <;> fin_cases p <;> fin_cases j <;>
    simp [k3Proj, mulI] <;> (first | rfl | exact Or.inl (by ring1) | ring1)

lemma comp (ht : (2 : k) ≠ 0) (p q : Fin 3) (z : W k) :
    k3Proj p (k3Proj q z) = if p = q then k3Proj p z else 0 := by
  fin_cases p <;> fin_cases q <;> norm_num <;> ext j <;> fin_cases j <;>
    simp [k3Proj, ht] <;> (first | rfl | ring1 | (field_simp; ring))

lemma dec (ht : (2 : k) ≠ 0) : IsHodgeDecomp k 2 (@k3Proj k _) := by
  refine ⟨lin, comp ht, ?_, ?_⟩
  · intro z
    ext j <;> fin_cases j <;> simp [hodgeSum, Fin.last, Fin.castSucc, k3Proj] <;>
      (first | rfl | ring1 | (field_simp; ring))
  · intro p z
    ext j <;> fin_cases p <;> fin_cases j <;> simp [Fin.rev, k3Proj, cConj] <;> (first | rfl | exact Or.inl (by ring1) | ring1)

lemma orth (p q : Fin 3) (z w : W k) (h : p.val + q.val ≠ 2) :
    k3Pair (k3Proj p z) (k3Proj q w) = 0 := by
  fin_cases p <;> fin_cases q <;> norm_num at h <;> ext <;> simp [k3Pair, k3Proj] <;> ring

lemma pair : IsHodgePairing k 2 (@k3Proj k _) (@k3Pair k _) := by
  refine ⟨?_, ?_, ?_, ?_, orth, ?_⟩
  · intros; ext <;> simp [k3Pair] <;> ring
  · intros; ext <;> simp [k3Pair] <;> ring
  · intros; constructor <;> ext <;> simp [k3Pair] <;> ring
  · intros; constructor <;> ext <;> simp [k3Pair, mulI] <;> ring
  · intro z h
    have a := h (fun i => if i = 0 then 1 else 0, 0)
    have b := h (fun i => if i = 1 then 1 else 0, 0)
    have c := h (fun i => if i = 2 then 1 else 0, 0)
    simp [k3Pair, Prod.ext_iff] at a b c
    ext j <;> fin_cases j <;> simp [a, b, c]

lemma extendSum {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (F : M → N) (ha : ∀ x y, F (x + y) = F x + F y)
    (m : ℕ) (f : Fin m → M) (hz : ∀ i, F (f i) = 0) : F (hodgeSum m f) = 0 := by
  induction m with
  | zero =>
    have e := ha 0 0
    rw [zero_add] at e
    exact (add_left_cancel ((add_zero (F 0)).trans e)).symm
  | succ m ih =>
    rw [hodgeSum, ha, ih _ (fun i => hz i.castSucc), hz, zero_add]

variable {V : Type} [AddCommGroup V] [Module k V] {n : ℕ}
    {π : Fin (n + 1) → V × V → V × V} {B : V × V → V × V → k × k}

lemma collapse (hd : IsHodgeDecomp k n π) (hb : IsHodgePairing k n π B)
    (v : V) (h0 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0)
    (h1 : ∀ w, B (v, 0) (π ⟨n - 1, by omega⟩ w) = 0) : HasConiveau π 2 v := by
  have low (p : Fin (n+1)) (hp : p.val < 2) : π p (v, 0) = 0 := by
    apply hb.2.2.2.2.2
    intro w
    rw [← hd.2.2.1 w]
    apply extendSum _ (hb.2.1 _)
    intro q
    by_cases e : p.val + q.val = n
    · have hq : B (v, 0) (π q w) = 0 := by
        by_cases ep : p.val = 0
        · rw [show q = Fin.last n from Fin.ext (by simp; omega)]
          exact h0 w
        · rw [show q = ⟨n - 1, by omega⟩ from Fin.ext (by simp; omega)]
          exact h1 w
      let F := fun x => B (π p x) (π q w) - B x (π q w)
      have hf : ∀ x y, F (x + y) = F x + F y := by
        intros
        unfold F
        rw [(hd.1 p).1, hb.1, hb.1]
        abel
      have hz : F (v, 0) = 0 := by
        rw [← hd.2.2.1 (v, 0)]
        apply extendSum _ hf
        intro r
        unfold F
        rw [hd.2.1]
        split
        · next h => subst r; exact sub_self _
        · next h =>
            have hr := hb.2.2.2.2.1 r q (v, 0) w (by
              intro he
              exact h (Fin.ext (by omega)))
            rw [hr, sub_zero]
            have a := hb.1 0 0 (π q w)
            rw [zero_add] at a
            exact (add_left_cancel ((add_zero _).trans a)).symm
      exact (sub_eq_zero.mp hz).trans hq
    · exact hb.2.2.2.2.1 p q _ _ e
  intro p h
  rcases h with h | h
  · exact low p h
  · have a := hd.2.2.2 (Fin.rev p) (v, 0)
    rw [low _ (by simp [Fin.rev]; omega), Fin.rev_rev] at a
    simp [cConj] at a
    exact a.symm

end OMA.Aux_mo_463542
open OMA.Aux_mo_463542

theorem OMA.solution : type_of% @OMA.S_mo_463542.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k V _ _ _ n _ π B hd hb v h0 h1
    have h := collapse hd hb v h0 h1
    exact ⟨h, fun _ p hp => h p (by omega), fun _ => h⟩
  · intro k V _ _ _ n hn π hd v h
    have a : (v, (0 : V)) = 0 := by
      rw [← hd.2.2.1 (v, 0)]
      exact extendSum id (fun _ _ => rfl) _ _ (fun i => h i (by omega))
    exact congrArg Prod.fst a
  · intro k V _ _ _ n _ π B hd hb v u f h0 hs ht
    have a : B (v, 0) u = 0 := by simpa using ht 0 0
    have b (x) : B (v, 0) (f x) = 0 := by
      simpa [hb.2.1, a] using ht x 1
    refine ⟨a, b, collapse hd hb v h0 ?_⟩
    intro w
    obtain ⟨x, hx⟩ := hs w
    rw [← hx]
    exact b x
  · intro k _ ht
    let h : Fin 3 → k := fun i => if i = 2 then 1 else 0
    refine ⟨dec ht, pair, h, ?_, ?_, ?_⟩
    · intro e
      have a := congrFun e 2
      simp [h] at a
    · intro p hp
      fin_cases p <;> norm_num at hp <;> ext j <;> fin_cases j <;> simp [k3Proj, h]
    · intro e
      have a := congrFun (congrArg Prod.fst (e 1 (by decide))) 2
      change (1 : k) = 0 at a
      exact one_ne_zero a
