import OMAStatements.S_mo_385188
import Mathlib

-- Problem: mo-385188
-- Upstream: https://mathoverflow.net/questions/385188
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_385188
open OMA.S_mo_385188

variable {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}

lemma extVal {x y : EastonCond Q} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

def mix (k : I) (x y : EastonCond Q) : EastonCond Q where
  val i := if k ≤ i then y.val i else x.val i
  bounded := by
    obtain ⟨a, ha⟩ := x.bounded
    obtain ⟨b, hb⟩ := y.bounded
    refine ⟨max a b, fun i h => ?_⟩
    split at h
    · exact le_max_of_le_right (hb i h)
    · exact le_max_of_le_left (ha i h)
  easton := by
    intro m hm
    obtain ⟨a, h₁, ha⟩ := x.easton m hm
    obtain ⟨b, h₂, hb⟩ := y.easton m hm
    refine ⟨max a b, max_lt h₁ h₂, fun i hi h => ?_⟩
    split at h
    · exact le_max_of_le_right (hb i hi h)
    · exact le_max_of_le_left (ha i hi h)

abbrev Pair (Q : I → SplittingPoset) := EastonCond Q × EastonCond Q

def flipTail (k : I) (p : Pair Q) : Pair Q :=
  (mix k p.1 p.2, mix k p.2 p.1)

lemma twice (k : I) (p : Pair Q) : flipTail k (flipTail k p) = p := by
  apply Prod.ext <;> apply extVal <;> intro i <;>
    by_cases h : k ≤ i <;> simp [flipTail, mix, h]

lemma monoTail (k : I) {p q : Pair Q} (h : ProdCond.le p q) :
    ProdCond.le (flipTail k p) (flipTail k q) := by
  constructor <;> intro i <;> by_cases hi : k ≤ i <;>
    simp only [flipTail, mix, hi, if_true, if_false] <;> first | exact h.1 i | exact h.2 i

lemma fixed (p : Pair Q) : ∃ b : I, ∀ k > b, flipTail k p = p := by
  obtain ⟨a, ha⟩ := p.1.bounded
  obtain ⟨b, hb⟩ := p.2.bounded
  refine ⟨max a b, fun k hk => ?_⟩
  have eq (i : I) (hi : k ≤ i) : p.1.val i = p.2.val i := by
    have ht := hk.trans_le hi
    have e₁ : p.1.val i = (Q i).top := by
      by_contra h
      exact ht.not_ge (le_max_of_le_left (ha i h))
    have e₂ : p.2.val i = (Q i).top := by
      by_contra h
      exact ht.not_ge (le_max_of_le_right (hb i h))
    exact e₁.trans e₂.symm
  apply Prod.ext <;> apply extVal <;> intro i <;> simp only [flipTail, mix] <;> split
  · exact (eq i ‹_›).symm
  · rfl
  · exact eq i ‹_›
  · rfl

lemma fixedName (H : ∀ (ι : Type) (f : ι → I), ∃ b : I, ∀ x, f x < b)
    (a : ForcingName (Pair Q)) :
    ∃ b : I, ∀ k > b, ForcingName.map (flipTail k) a = a := by
  induction a with
  | mk ι sub cond ih =>
    choose f hf using ih
    choose g hg using fun x => fixed (cond x)
    obtain ⟨b, hb⟩ := H ι (fun x => max (f x) (g x))
    refine ⟨b, fun k hk => ?_⟩
    rw [ForcingName.map]
    congr 1
    · exact funext fun x => hf x k ((le_max_left _ _).trans_lt ((hb x).trans hk))
    · exact funext fun x => hg x k ((le_max_right _ _).trans_lt ((hb x).trans hk))

def replaceAt (x : EastonCond Q) (k : I) (v : (Q k).Carrier) : EastonCond Q where
  val := Function.update x.val k v
  bounded := by
    obtain ⟨b, hb⟩ := x.bounded
    refine ⟨max k b, fun i hi => ?_⟩
    by_cases e : i = k
    · exact e.le.trans (le_max_left _ _)
    · rw [Function.update_of_ne e] at hi
      exact le_max_of_le_right (hb i hi)
  easton := by
    intro m hm
    obtain ⟨b, hbm, hb⟩ := x.easton m hm
    by_cases h : k < m
    · refine ⟨max k b, max_lt h hbm, fun i hi hv => ?_⟩
      by_cases e : i = k
      · exact e.le.trans (le_max_left _ _)
      · rw [Function.update_of_ne e] at hv
        exact le_max_of_le_right (hb i hi hv)
    · refine ⟨b, hbm, fun i hi hv => ?_⟩
      rw [Function.update_of_ne (show i ≠ k from fun e => h (e ▸ hi))] at hv
      exact hb i hi hv

lemma refineAt (x : EastonCond Q) (k : I) (v : (Q k).Carrier)
    (h : (Q k).le v (x.val k)) : EastonCond.le (replaceAt x k v) x := by
  intro i
  by_cases e : i = k
  · subst i
    simpa [replaceAt] using h
  · simp only [replaceAt, Function.update_of_ne e]
    exact (Q i).le_refl _

end OMA.Aux_mo_385188

open OMA.S_mo_385188 OMA.Aux_mo_385188

theorem OMA.solution : type_of% @OMA.S_mo_385188.main := by
  intro I inst H Q p a
  obtain ⟨b, hb⟩ := fixed p
  obtain ⟨c, hc⟩ := fixedName H a
  obtain ⟨k, hk⟩ := H Unit (fun _ => max b c)
  have sw (q : Pair Q) :
      (flipTail k q).1.val k = q.2.val k ∧ (flipTail k q).2.val k = q.1.val k := by
    simp [flipTail, mix]
  refine ⟨flipTail k, k, twice k, ?_, hb k ((le_max_left _ _).trans_lt (hk ())),
    hc k ((le_max_right _ _).trans_lt (hk ())), sw, ?_⟩
  · intro q r
    exact ⟨monoTail k, fun h => by simpa only [twice] using monoTail k h⟩
  intro q
  by_cases h : ∃ u, (Q k).le u (q.1.val k) ∧ (Q k).le u (q.2.val k)
  · obtain ⟨u, hu, hv⟩ := h
    obtain ⟨y, z, hy, hz, hn⟩ := (Q k).splitting u
    let r : Pair Q := (replaceAt q.1 k y, replaceAt q.2 k z)
    refine ⟨r, ⟨refineAt _ _ _ ((Q k).le_trans _ _ _ hy hu),
      refineAt _ _ _ ((Q k).le_trans _ _ _ hz hv)⟩, ?_⟩
    rintro ⟨w, hw, hw'⟩
    have h₁ := hw k
    have h₂ := hw' k
    rw [(sw r).1] at h₂
    exact hn ⟨w.val k, by simpa [r, replaceAt] using h₁, by simpa [r, replaceAt] using h₂⟩
  · refine ⟨q, ⟨fun i => (Q i).le_refl _, fun i => (Q i).le_refl _⟩, ?_⟩
    rintro ⟨w, hw, hw'⟩
    exact h ⟨w.val k, hw k, by rw [← (sw q).1]; exact hw' k⟩
