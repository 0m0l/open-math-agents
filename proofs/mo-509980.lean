import OMAStatements.S_mo_509980
import Mathlib

-- Problem: mo-509980
-- Upstream: https://mathoverflow.net/questions/509980
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_509980 Submodule

namespace OMA.Aux_mo_509980

variable {R : Type} [AddCommGroup R] [Module ℂ R] {d : ℕ}
  {P : Product R} {A : ℕ → Submodule ℂ R} {g : Fin d → R}

lemma wm (h : Graded P A) (hg : ∀ x, g x ∈ A 1) (w : List (Fin d)) :
    word P g w ∈ A w.length := by
  induction w with
  | nil => exact h.1
  | cons x w ih =>
    rw [word, List.length_cons, Nat.add_comm]
    exact h.2.1 _ _ _ (hg x) _ ih

lemma wa (h : Graded P A) (hg : ∀ x, g x ∈ A 1) (a b : List (Fin d)) :
    word P g (a ++ b) = P.mul a.length b.length (word P g a) (word P g b) := by
  induction a with
  | nil => exact (h.2.2.1 _ _ (wm h hg b)).1.symm
  | cons x a ih =>
    rw [List.cons_append, word, ih, List.length_append, List.length_cons,
      Nat.add_comm a.length 1, word, h.2.2.2 _ _ _ _ (hg x) _ (wm h hg a) _ (wm h hg b)]

lemma smaller (h : Graded P A) (hg : ∀ x, g x ∈ A 1) {o : OrderData d}
    (q : Quadratic P g o) (n : ℕ) (w : List (Fin d)) (hw : w.length = n) :
    word P g w ∈ span ℂ (Set.range (evalNormal P g o n)) := by
  induction w using (measure o.rank).wf.induction with
  | h w ih =>
    by_cases hn : OMA.S_mo_509980.Normal o w
    · exact subset_span ⟨⟨w, hw, hn⟩, rfl⟩
    unfold OMA.S_mo_509980.Normal at hn
    push Not at hn
    obtain ⟨a,b,x,y,rfl,hxy⟩ := hn
    let F : R →ₗ[ℂ] R := ((P.mul (a.length + 2) b.length).flip (word P g b)).comp
      (P.mul a.length 2 (word P g a))
    have hf (v : List (Fin d)) (hv : v.length = 2) :
        word P g (a ++ v ++ b) = F (word P g v) := by
      rw [wa h hg, wa h hg a v, List.length_append, hv]
      rfl
    rw [hf [x,y] rfl]
    suffices span ℂ (word P g '' {v | v.length = 2 ∧ OMA.S_mo_509980.Normal o v ∧ o.rank v < o.rank [x,y]}) ≤
        (span ℂ (Set.range (evalNormal P g o n))).comap F from this (q x y hxy)
    apply span_le.mpr
    rintro _ ⟨v, ⟨hv, _, hr⟩, rfl⟩
    rw [SetLike.mem_coe, mem_comap, ← hf v hv]
    apply ih _ (o.compat a b v [x,y] hv hr)
    simpa only [List.length_append, hv, List.length_cons, List.length_nil] using hw

lemma incl (P : Product R) (g : Fin d → R) (o : OrderData d) (n : ℕ) :
    span ℂ (Set.range (evalNormal P g o n)) ≤ span ℂ (word P g '' {w | w.length = n}) := by
  apply span_mono
  rintro _ ⟨w,rfl⟩
  exact ⟨w.val,w.property.1,rfl⟩

lemma nf (o : OrderData d) (n : ℕ) : Finite (NormalWords o n) := by
  exact Finite.of_injective (β := List.Vector (Fin d) n) (fun w : NormalWords o n =>
    (⟨w.val,w.property.1⟩ : List.Vector (Fin d) n)) (by
    intro x y he
    exact Subtype.ext (congrArg List.Vector.toList he))

end OMA.Aux_mo_509980

open OMA.Aux_mo_509980

theorem OMA.solution : type_of% @OMA.S_mo_509980.main := by
  classical
  intro s φ R _ _ A he P h
  have dim (n : ℕ) : Module.finrank ℂ (A n) = hilbert s φ n := by
    rw [(he n).some.finrank_eq, Module.finrank_pi]
    simp [BasisIx, Fintype.card_sigma, hilbert]
  constructor
  · intro d g hg o
    have eq (q : Quadratic P g o) (n : ℕ) :
        span ℂ (Set.range (evalNormal P g o n)) = span ℂ (word P g '' {w | w.length = n}) := by
      refine le_antisymm (incl P g o n) (span_le.mpr ?_)
      rintro _ ⟨w,hw,rfl⟩
      exact smaller h hg q n w hw
    have li (n : ℕ) (hs : span ℂ (Set.range (evalNormal P g o n)) = A n) :
        LinearIndependent ℂ (evalNormal P g o n) ↔ Nat.card (NormalWords o n) = hilbert s φ n := by
      let := nf o n
      let := Fintype.ofFinite (NormalWords o n)
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hs, dim, Nat.card_eq_fintype_card]
    constructor
    · rintro ⟨q,b⟩
      exact ⟨q, fun n => (eq q n).symm.trans (b n).2, fun n => (li n (b n).2).mp (b n).1⟩
    · rintro ⟨q,gen,c⟩
      refine ⟨q, fun n => ?_⟩
      have hs := (eq q n).trans (gen n)
      exact ⟨(li n hs).mpr (c n),hs⟩
  · intro t ht pos
    have coc (i j k : ℕ) :
        coeff t i j * coeff t (i+j) k = coeff t j k * coeff t i (j+k) := by
      unfold coeff
      split_ifs <;> try omega
      all_goals simp
    have cm (i j : ℕ) : (cut P t).mul i j = coeff t i j • P.mul i j := by
      unfold cut coeff
      dsimp
      split <;> simp
    have low (i j : ℕ) (hij : i+j ≤ t) : (cut P t).mul i j = P.mul i j := by
      simp [cut,hij]
    refine ⟨fun i => by simp [coeff], coc, cm, ?_, rfl, low, ?_, ?_⟩
    · refine ⟨h.1, ?_, ?_, ?_⟩
      · intro i j x hx y hy
        rw [cm, LinearMap.smul_apply, LinearMap.smul_apply]
        exact (A _).smul_mem _ (h.2.1 i j x hx y hy)
      · intro i x hx
        simpa [cut] using h.2.2.1 i x hx
      · intro i j k x hx y hy z hz
        simp only [cm, LinearMap.smul_apply, map_smul, smul_smul,
          h.2.2.2 i j k x hx y hy z hz]
        rw [coc]
    · intro d g o
      have we (w : List (Fin d)) (hw : w.length ≤ 2) : word (cut P t) g w = word P g w := by
        induction w with
        | nil => rfl
        | cons x w ih =>
          rw [List.length_cons] at hw
          rw [word, word, low 1 w.length (by omega), ih (by omega)]
      unfold Quadratic
      have im (x y : Fin d) :
          word (cut P t) g '' {v | v.length = 2 ∧ OMA.S_mo_509980.Normal o v ∧ o.rank v < o.rank [x,y]} =
          word P g '' {v | v.length = 2 ∧ OMA.S_mo_509980.Normal o v ∧ o.rank v < o.rank [x,y]} :=
        Set.EqOn.image_eq (fun v hv => we v hv.1.le)
      have pair (x y : Fin d) := we [x,y] le_rfl
      simp only [im, pair]
    · intro d g
      have z : span ℂ (word (cut P t) g '' {w | w.length = t+1}) ≤ ⊥ := by
        apply span_le.mpr
        rintro _ ⟨w,hw,rfl⟩
        change w.length = t+1 at hw
        cases w with
        | nil => simp at hw
        | cons x w =>
          rw [List.length_cons] at hw
          have hn : ¬ (1 = 0 ∨ w.length = 0 ∨ 1+w.length ≤ t) := by omega
          rw [word, cm, coeff, if_neg hn, zero_smul]
          simp
      have ne : ¬ A (t+1) ≤ ⊥ := by
        intro hb
        rw [← dim, le_bot_iff.mp hb] at pos
        simp at pos
      exact ⟨fun gen => ne ((gen (t+1)).ge.trans z),
        fun o pb => ne ((pb.2 (t+1)).2.ge.trans ((incl _ _ _ _).trans z))⟩
