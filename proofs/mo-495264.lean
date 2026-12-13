import OMAStatements.S_mo_495264
import Mathlib

open OMA.S_mo_495264

private lemma cyc_mul {A : Type} {mem : A → A → Prop} {a : A} {p q : ℕ}
    (hp : 1 ≤ p) (ha : Cyc mem a p) : Cyc mem a (p * q) := by
  rcases ha with ⟨x, hx0, hxp, hstep⟩
  refine ⟨fun i => x (i % p), ?_, ?_, ?_⟩
  · simp [hx0]
  · simp [Nat.mul_mod_right, hx0]
  · intro i _
    have hp0 : 0 < p := by omega
    have hlt : i % p < p := Nat.mod_lt i hp0
    have hmod : (i + 1) % p = if i % p + 1 < p then i % p + 1 else 0 := by
      have hdiv := Nat.div_add_mod i p
      split_ifs with h
      · have : i + 1 = p * (i / p) + (i % p + 1) := by omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      · have heq : i % p + 1 = p := by omega
        have : i + 1 = p * (i / p + 1) := by
          calc i + 1 = p * (i / p) + (i % p + 1) := by omega
            _ = p * (i / p) + p := by rw [heq]
            _ = p * (i / p + 1) := by ring
        rw [this, Nat.mul_mod_right]
    dsimp only
    rw [hmod]
    split_ifs with h
    · exact hstep (i % p) hlt
    · have heq : i % p + 1 = p := by omega
      have h1 := hstep (i % p) hlt
      rw [heq, hxp, ← hx0] at h1
      exact h1

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  constructor
  · intro hsch a b
    exact hsch (fun y c => mem y c)
      (fun c _ => ⟨fun _ => c, rfl, rfl, fun i hi => by omega⟩)
      a b (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · intro hnouniv hsch a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    have hn : 1 ≤ p * q := by nlinarith
    have ha' : Cyc mem a (p * q) := cyc_mul hp ha
    have hb' : Cyc mem b (p * q) := by
      rw [mul_comm]
      exact cyc_mul hq hb
    refine hsch (p * q) hn (fun y c => mem y c ∨ ¬ Cyc mem c (p * q)) ?_ a b ?_ ?_
    · intro c hc
      by_contra hnc
      rcases hnouniv c with ⟨y, hy⟩
      exact hy ((hc y).mpr (Or.inr hnc))
    · intro y
      exact ⟨Or.inl, fun h => h.elim id (fun hna => False.elim (hna ha'))⟩
    · intro y
      exact ⟨Or.inl, fun h => h.elim id (fun hnb => False.elim (hnb hb'))⟩
