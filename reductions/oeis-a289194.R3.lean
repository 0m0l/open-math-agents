import OMAStatements.S_oeis_a289194

namespace OMA.R_oeis_a289194_R3

open OMA.S_oeis_a289194

private theorem appears_of_cofinally_admissible {a : ℕ → ℕ} (ha : IsSeq a) (m : ℕ) (hm : 0 < m)
    (partners : ∀ cutoff : ℕ, ∃ n ≥ cutoff, NoIsolatedOne (a n * m)) :
    ∃ n, a n = m := by
  classical
  by_contra never
  let first (v : ℕ) : ℕ := if h : ∃ i, a i = v then Nat.find h else 0
  let cutoff := (Finset.range m).sup first
  obtain ⟨n, hn, hgood⟩ := partners cutoff
  have hmem : m ∈ {v : ℕ | 0 < v ∧ (∀ k ≤ n, a k ≠ v) ∧ NoIsolatedOne (a n * v)} :=
    ⟨hm, fun k _ hk ↦ never ⟨k, hk⟩, hgood⟩
  have hlt : a (n + 1) < m := lt_of_le_of_ne ((ha.2 n).2 hmem) (fun h ↦ never ⟨n + 1, h⟩)
  have hfirst : first (a (n + 1)) ≤ cutoff := Finset.le_sup (Finset.mem_range.mpr hlt)
  have hseen : ∃ i, a i = a (n + 1) := ⟨n + 1, rfl⟩
  have hval : a (first (a (n + 1))) = a (n + 1) := by
    simp only [first, dif_pos hseen]
    exact Nat.find_spec hseen
  exact (ha.2 n).1.2.1 _ (hfirst.trans hn) hval

private theorem noIsolatedOne_shift (x offset : ℕ) (h : NoIsolatedOne x) :
    NoIsolatedOne (2 ^ offset * x) := by
  have bit (i : ℕ) : (2 ^ offset * x).testBit i = true ↔
      offset ≤ i ∧ x.testBit (i - offset) = true := by
    simp [Nat.testBit_two_pow_mul]
  intro i hi
  obtain ⟨hoffset, hbit⟩ := (bit i).mp hi
  rcases h _ hbit with hright | ⟨hpos, hleft⟩
  · left
    refine (bit _).mpr ⟨by omega, ?_⟩
    rwa [show i + 1 - offset = i - offset + 1 by omega]
  · right
    refine ⟨by omega, (bit _).mpr ⟨by omega, ?_⟩⟩
    rwa [show i - 1 - offset = (i - offset) - 1 by omega]

private theorem inherits_coverage {a : ℕ → ℕ} (ha : IsSeq a) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (compatible : NoIsolatedOne (u * v))
    (covered : ∀ j : ℕ, ∃ n : ℕ, a n = 2 ^ j * u) :
    ∀ k : ℕ, ∃ n : ℕ, a n = 2 ^ k * v := by
  intro k
  apply appears_of_cofinally_admissible ha _ (Nat.mul_pos (Nat.two_pow_pos _) hv)
  intro cutoff
  let bound := (Finset.range cutoff).sup a
  obtain ⟨n, hn⟩ := covered bound
  have hlate : cutoff ≤ n := by
    by_contra! nearly
    have hle : a n ≤ bound := Finset.le_sup (Finset.mem_range.mpr nearly)
    have hgt : bound < 2 ^ bound * u := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hu)
    exact (not_lt_of_ge (hn ▸ hle)) hgt
  refine ⟨n, hlate, ?_⟩
  rw [hn, show 2 ^ bound * u * (2 ^ k * v) = 2 ^ (bound + k) * (u * v) by rw [pow_add]; ac_rfl]
  exact noIsolatedOne_shift _ _ compatible

/-- For some odd part, all its power-of-two multiples occur. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsSeq a →
  ∃ u : ℕ, Odd u ∧ ∀ k : ℕ, ∃ n : ℕ, a n = 2 ^ k * u

/-- The graph on odd positive integers with admissible products as edges is connected. -/
def H2 : Prop := ∀ u v : ℕ, Odd u → Odd v →
  Relation.ReflTransGen (fun x y : ℕ => Odd x ∧ Odd y ∧ NoIsolatedOne (x * y)) u v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289194.main := by
  intro h1 h2 a ha
  obtain ⟨u, hu, covered⟩ := h1 a ha
  have allCovered (v : ℕ) (hv : Odd v) : ∀ j : ℕ, ∃ n : ℕ, a n = 2 ^ j * v := by
    have path := h2 u v hu hv
    clear hv
    induction path with
    | refl => exact covered
    | tail _ hedge ih =>
      exact inherits_coverage ha (Odd.pos hedge.1) (Odd.pos hedge.2.1) hedge.2.2 ih
  intro m hm
  obtain ⟨k, v, hv, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hm)
  exact allCovered v hv k

end OMA.R_oeis_a289194_R3
