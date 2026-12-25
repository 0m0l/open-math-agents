import OMAReductions.R_Erdos78_erdos_78_variants_cohen_R3

/-!
A two-source disperser suffices. Enumerate the two sources in increasing order.
Mask the lower triangle so that symmetrization preserves the bit on ordered pairs.
-/

namespace OMA.R_Erdos78_erdos_78_variants_cohen_R3_H2_R1

open Filter ComplexityTheory

/-- Polynomial time is preserved by guarding a query with a comparison. -/
def H1 : Prop :=
  ∀ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f →
    IsPolyTime (fun p : List Bool × ℕ × ℕ => if p.2.1 < p.2.2 then f p else false)

/-- An explicit one-bit disperser on two arbitrary flat sources.
The supports may overlap and no symmetry is required. -/
def H2 : Prop :=
  ∃ d : ℕ, ∃ f : List Bool × ℕ × ℕ → Bool, IsPolyTime f ∧
    ∀ᶠ n in atTop, ∀ x y : Fin (2 ^ (Nat.log 3 (Nat.log 3 n) ^ d)) → Fin n,
      StrictMono x → StrictMono y → ∀ b : Bool, ∃ i j,
        f (List.replicate n true, x i, y j) = b

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_cohen_R3.H2 := by
  rintro guardTime ⟨d, f, hf, hd⟩
  let g := fun p : List Bool × ℕ × ℕ => if p.2.1 < p.2.2 then f p else false
  refine ⟨d + 1, Nat.succ_pos _, g, guardTime f hf, ?_⟩
  filter_upwards [hd, eventually_ge_atTop (3 ^ 9 : ℕ)] with n hn hlarge
  let l := Nat.log 3 (Nat.log 3 n)
  have hl : 2 ≤ l := by
    have h9 : 9 ≤ Nat.log 3 n :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : n ≠ 0)).2 hlarge
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega : Nat.log 3 n ≠ 0)).2 h9
  let k := 2 ^ (l ^ d)
  have bound : k + k ≤ 2 ^ (l ^ (d + 1)) := by
    have hp : 0 < l ^ d := pow_pos (by omega) _
    have hm := Nat.mul_le_mul_left (l ^ d) hl
    rw [← mul_two, show k = 2 ^ (l ^ d) from rfl, ← pow_succ, pow_succ l]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have both (s : Finset (Fin n)) (hs : s.card = 2 ^ (l ^ (d + 1))) (b : Bool) :
      ∃ u ∈ s, ∃ v ∈ s, u < v ∧ f (List.replicate n true, u, v) = b := by
    have hsize : k + k ≤ s.card := hs.symm ▸ bound
    let e := s.orderEmbOfCardLe hsize
    let a : Fin k → Fin (k + k) := fun i => ⟨i.val, by omega⟩
    let c : Fin k → Fin (k + k) := fun i => ⟨k + i.val, by omega⟩
    have ha : StrictMono a := fun _ _ h => h
    have hc : StrictMono c := fun _ _ h => Nat.add_lt_add_left h _
    obtain ⟨i, j, hij⟩ := hn (e ∘ a) (e ∘ c) (e.strictMono.comp ha)
      (e.strictMono.comp hc) b
    refine ⟨e (a i), s.orderEmbOfCardLe_mem hsize _, e (c j),
      s.orderEmbOfCardLe_mem hsize _, e.strictMono ?_, hij⟩
    change i.val < k + j.val
    exact lt_of_lt_of_le i.isLt (Nat.le_add_right k j.val)
  have edge (u v : Fin n) (huv : u < v) :
      (Erdos78.explicitGraph g n).Adj u v ↔ f (List.replicate n true, u, v) = true := by
    change (u ≠ v ∧ (g (List.replicate n true, u, v) = true ∨
      g (List.replicate n true, v, u) = true)) ↔ _
    have h₁ : g (List.replicate n true, u, v) = f (List.replicate n true, u, v) :=
      if_pos (show u.val < v.val from huv)
    have h₂ : g (List.replicate n true, v, u) = false :=
      if_neg (show ¬ v.val < u.val from not_lt_of_ge huv.le)
    rw [h₁, h₂]
    exact ⟨fun h => h.2.resolve_right (by decide), fun h => ⟨huv.ne, Or.inl h⟩⟩
  constructor
  · intro s hs
    obtain ⟨u, hu, v, hv, huv, h⟩ := both s hs.card_eq false
    have ht := (edge u v huv).mp (hs.isClique hu hv huv.ne)
    simp [h] at ht
  · intro s hs
    obtain ⟨u, hu, v, hv, huv, h⟩ := both s hs.card_eq true
    exact (SimpleGraph.compl_adj _ _ _ |>.mp (hs.isClique hu hv huv.ne)).2
      ((edge u v huv).mpr h)

end OMA.R_Erdos78_erdos_78_variants_cohen_R3_H2_R1
