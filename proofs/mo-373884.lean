import OMAStatements.S_mo_373884
import Mathlib

-- Problem: mo-373884
-- Upstream: https://mathoverflow.net/questions/373884
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_373884

namespace OMA.Aux_mo_373884

variable {c : Nat} {f g : Fin c → Nat}

lemma monoPrefix (h : ∀ i, f i ≤ g i) :
    ∀ k (hk : k ≤ c), finSumPrefix f k hk ≤ finSumPrefix g k hk := by
  intro k hk
  induction k with
  | zero => simp [finSumPrefix]
  | succ k ih =>
    simp only [finSumPrefix]
    exact Nat.add_le_add (ih _) (h _)

lemma eqSum (h : ∀ i, f i ≤ g i) (he : finSum f = finSum g) : f = g := by
  have aux : ∀ k (hk : k ≤ c), finSumPrefix f k hk = finSumPrefix g k hk →
      ∀ i : Fin c, i.val < k → f i = g i := by
    intro k hk
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro e i hi
      simp only [finSumPrefix] at e
      have hm := monoPrefix h k (Nat.le_of_succ_le hk)
      have hl := h ⟨k, hk⟩
      by_cases ht : i.val = k
      · have : i = ⟨k, hk⟩ := Fin.ext ht
        rw [this]
        omega
      · exact ih (by omega) (by omega) i (by omega)
  exact funext fun i => aux c le_rfl he i i.isLt

lemma capped (f : Fin c → Nat) (N : Nat) (h : N ≤ finSum f) :
    ∃ b : Fin c → Nat, finSum b = N ∧ ∀ i, b i ≤ f i := by
  let b := fun i : Fin c => min (f i) (N - finSumPrefix f i.val i.isLt.le)
  refine ⟨b, ?_, fun i => min_le_left _ _⟩
  have aux : ∀ k (hk : k ≤ c), finSumPrefix b k hk = min N (finSumPrefix f k hk) := by
    intro k hk
    induction k with
    | zero => simp [finSumPrefix]
    | succ k ih =>
      rw [finSumPrefix, ih, finSumPrefix]
      dsimp [b]
      omega
  exact (aux c le_rfl).trans (min_eq_left h)

lemma zeroSum : finSum (fun _ : Fin c => 0) = 0 := by
  suffices ∀ k (hk : k ≤ c), finSumPrefix (fun _ : Fin c => 0) k hk = 0 from
    this c le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => rw [finSumPrefix, ih, Nat.add_zero]

lemma genSum (i : Fin c) : finSum (normalGen i) = 1 := by
  have aux : ∀ k (hk : k ≤ c), finSumPrefix (normalGen i) k hk =
      if i.val < k then 1 else 0 := by
    intro k hk
    induction k with
    | zero => simp [finSumPrefix]
    | succ k ih =>
      rw [finSumPrefix, ih]
      simp only [normalGen, Fin.ext_iff]
      split_ifs <;> omega
  simpa [i.isLt, finSum] using aux c le_rfl

end OMA.Aux_mo_373884

open OMA.Aux_mo_373884

theorem OMA.solution : type_of% @OMA.S_mo_373884.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c N e
    constructor
    · intro h
      by_contra! hn
      obtain ⟨b, hb, hl⟩ := capped (fun i => e.exp i - 1) N hn
      have ht : ∀ i, b i < e.exp i := by
        intro i
        have := hl i
        have := e.pos i
        omega
      simpa [monomialAct, ht] using h b hb
    · intro h b hb
      unfold monomialAct
      split
      · next ht =>
          have hm : finSum b ≤ excessDeg e := monoPrefix (f := b) (g := fun i => e.exp i - 1) (fun i => by
            have := ht i
            omega) c le_rfl
          omega
      · rfl
  · rintro c n ⟨⟨f, hf⟩, he⟩
    apply Subtype.ext
    change LocalBasis.mk (fun i => f i - 1 + 1) _ = LocalBasis.mk f hf
    congr 1
    exact funext fun i => Nat.sub_add_cancel (hf i)
  · intro c n a
    rfl
  · rintro c ⟨f, hf⟩ ⟨g, hg⟩
    have ef := eqSum (f := fun _ => 0) (g := f) (fun _ => Nat.zero_le _) (zeroSum.trans hf.symm)
    have eg := eqSum (f := fun _ => 0) (g := g) (fun _ => Nat.zero_le _) (zeroSum.trans hg.symm)
    congr 1
    exact ef.symm.trans eg
  · intro c a
    have hp : ∃ i, 0 < a.deg i := by
      by_contra! hn
      have he : a.deg = fun _ => 0 := funext fun i => Nat.eq_zero_of_le_zero (hn i)
      have := a.total
      rw [he, zeroSum] at this
      contradiction
    obtain ⟨i, hi⟩ := hp
    refine ⟨i, (eqSum ?_ ((genSum i).trans a.total.symm)).symm⟩
    intro j
    by_cases h : j = i
    · subst j
      simpa [normalGen] using (show 1 ≤ a.deg i from hi)
    · simp [normalGen, h]
  · intro c i j h
    by_contra hn
    simpa [normalGen, hn] using congrFun h i
  · intro c hc
    refine ⟨fun n => ⟨fun _ => n + 1, fun _ => by omega⟩, ?_⟩
    intro m n h
    exact Nat.succ.inj (congrArg (fun e : LocalBasis c => e.exp ⟨0, hc⟩) h)
