import OMAReductions.R_oeis_a391205_R1
import Mathlib

/-! A carry test for decimal powers near 1 modulo a power of ten.
Credit: @retiredrats. The table tracks multiplication of the next digit by
each exponent. The weight inequalities bound the surviving words at every width. -/
namespace OMA.R_oeis_a391205_R1_H1_R2

private abbrev State := Fin 12
private def carries : Array (Array ℕ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2],
  #[0, 0, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5],
  #[0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7],
  #[0, 1, 1, 2, 3, 3, 4, 4, 5, 6, 6, 7, 7, 8],
  #[0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11],
  #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4],
  #[0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 9],
  #[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3],
  #[0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 9, 10, 11],
  #[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]]
private def moves : Array (Array ℕ) := #[#[0, 12, 1, 12, 2, 3, 4, 12, 5, 12],
  #[0, 12, 12, 6, 12, 12, 12, 12, 12, 12],
  #[0, 12, 12, 12, 12, 12, 12, 12, 12, 12],
  #[12, 12, 12, 12, 12, 12, 7, 12, 12, 12],
  #[12, 12, 12, 12, 12, 12, 7, 12, 12, 12],
  #[12, 12, 8, 12, 12, 12, 12, 12, 12, 12],
  #[0, 12, 12, 6, 12, 12, 12, 12, 9, 12],
  #[12, 10, 12, 12, 12, 12, 7, 12, 12, 12],
  #[0, 12, 12, 6, 12, 12, 12, 12, 12, 12],
  #[12, 12, 8, 12, 12, 12, 12, 12, 12, 12],
  #[0, 11, 12, 12, 12, 12, 12, 12, 12, 12],
  #[0, 12, 12, 12, 12, 3, 12, 12, 12, 12]]
private def carry (s : State) (k : Fin 14) : ℕ := (carries[s.val]!)[k.val]!
private def weight (s : State) : ℕ := (#[3, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2] : Array ℕ)[s.val]!
private def step (s : State) (x : Fin 10) : Option State :=
  let v := (moves[s.val]!)[x.val]!
  if h : v < 12 then some ⟨v,h⟩ else none

private theorem transitions : ∀ (s : State) (x : Fin 10),
    if step s x = none then ∃ k : Fin 14, ((k.val+1)*x.val + carry s k) % 10 = 7
    else ∀ k : Fin 14, ((k.val+1)*x.val + carry s k) / 10 = carry ((step s x).getD 0) k ∧
        ((k.val+1)*x.val + carry s k) % 10 ≠ 7 := by decide

private def layer (s : State) (rows : State → List ℕ) (xs : List (Fin 10)) : List ℕ :=
  xs.flatMap fun x => match step s x with
    | none => []
    | some t => (rows t).map fun v => x.val + 10*v

/-- All surviving low blocks, written as integers with implicit leading zeros. -/
private def blocks (s : State) : ℕ → List ℕ
  | 0 => [0]
  | d+1 => layer s (fun t => blocks t d) (List.finRange 10)

private def budget (s : State) (xs : List (Fin 10)) : ℕ :=
  (xs.map (fun x => (step s x).elim 0 weight)).sum

private theorem budget_cert : ∀ s : State, 1 ≤ weight s ∧
    budget s (List.finRange 10) ≤ 3 * weight s := by decide

private theorem layer_bound (rows : State → List ℕ) (m : ℕ)
    (h : ∀ t, (rows t).length ≤ weight t * m) (s : State) (xs : List (Fin 10)) :
    (layer s rows xs).length ≤ budget s xs * m := by
  induction xs with
  | nil => simp [layer, budget]
  | cons x xs ih =>
    cases he : step s x with
    | none => simpa [layer, budget, he] using ih
    | some t =>
      simpa [layer, budget, he, Nat.add_mul] using Nat.add_le_add (h t) ih

theorem block_count (s : State) (d : ℕ) : (blocks s d).length ≤ weight s * 3^d := by
  induction d generalizing s with
  | zero => simpa [blocks] using (budget_cert s).1
  | succ d ih =>
    calc
      _ ≤ budget s (List.finRange 10) * 3^d := layer_bound _ _ ih _ _
      _ ≤ (3 * weight s) * 3^d := Nat.mul_le_mul_right _ (budget_cert s).2
      _ = _ := by ring

private theorem peel (k c u : ℕ) :
    k*u + c = (k*(u%10)+c) + 10*(k*(u/10)) := by
  have h := Nat.mod_add_div u 10
  calc
    _ = k * (u%10 + 10*(u/10)) + c := by rw [h]
    _ = _ := by ring

private theorem cover (s : State) (d u : ℕ)
    (h : ∀ (k : Fin 14) (i : ℕ), i < d →
      ((k.val+1)*u + carry s k) / 10^i % 10 ≠ 7) :
    u % 10^d ∈ blocks s d := by
  induction d generalizing s u with
  | zero => simp [blocks, Nat.mod_one]
  | succ d ih =>
    let x : Fin 10 := ⟨u%10, Nat.mod_lt _ (by decide)⟩
    have hc := transitions s x
    cases he : step s x with
    | none =>
      simp only [he, if_true] at hc
      obtain ⟨k,hk⟩ := hc
      have hh := h k 0 (by omega)
      rw [peel (k.val+1) (carry s k) u] at hh
      simp [x] at hk
      simp [hk] at hh
    | some t =>
      simp only [he, reduceCtorEq, if_false, Option.getD_some] at hc
      have hnext (k : Fin 14) (i : ℕ) (hi : i < d) :
          ((k.val+1)*(u/10) + carry t k) / 10^i % 10 ≠ 7 := by
        have hh := h k (i+1) (by omega)
        rw [pow_succ', ← Nat.div_div_eq_div_mul, peel (k.val+1) (carry s k) u,
          Nat.add_mul_div_left _ _ (by decide : 0 < 10)] at hh
        simpa [x, ← (hc k).1, Nat.add_comm] using hh
      have hm := ih t (u/10) hnext
      rw [pow_succ', Nat.mod_mul]
      apply List.mem_flatMap.mpr
      refine ⟨x, by simp, ?_⟩
      simp only [he]
      exact List.mem_map.mpr ⟨_, hm, rfl⟩

private theorem expansion (b u k : ℕ) :
    ∃ z : ℕ, (1+b*u)^k = 1+b*(k*u+b*z) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨z + k*u^2 + b*z*u, by rw [pow_succ, h]; ring⟩

private theorem digit_mem (m i : ℕ) (h : m / 10^i % 10 = 7) :
    7 ∈ Nat.digits 10 m := by
  induction i generalizing m with
  | zero =>
    have hm : m ≠ 0 := by intro hz; simp [hz] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hm]
    rw [show m % 10 = 7 by simpa using h]
    exact List.mem_cons_self
  | succ i ih =>
    have hm : m ≠ 0 := by intro hz; simp [hz] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hm]
    exact List.mem_cons_of_mem _ (ih (m/10) (by simpa [Nat.div_div_eq_div_mul, pow_succ'] using h))

/-- If all exponents miss, the complete middle block has an accepted carry path. -/
theorem necessary (u d : ℕ) (hd : 0 < d)
    (miss : ∀ k : ℕ, k ≤ 14 → 7 ∉ Nat.digits 10 ((1+10^d*u)^k)) :
    u % 10^d ∈ blocks 0 d := by
  apply cover
  intro k i hi
  have hz : carry 0 k = 0 := by exact (by decide : ∀ j : Fin 14, carry 0 j = 0) k
  rw [hz, Nat.add_zero]
  intro bad
  let K := k.val+1
  obtain ⟨z,hz⟩ := expansion (10^d) u K
  have hB : 1 < (10:ℕ)^d := one_lt_pow₀ (by decide) (by omega)
  apply miss K (by dsimp [K]; omega)
  apply digit_mem _ (d+i)
  rw [show (10:ℕ)^(d+i) = 10^d * 10^i by rw [pow_add], ← Nat.div_div_eq_div_mul, hz, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hB, zero_add]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ d by omega)
  have heq : 10^d*z = 10^i * (10*(10^j*z)) := by rw [hj, pow_add, pow_succ]; ring
  rw [heq, Nat.add_mul_div_left _ _ (by positivity)]
  simpa [K] using bad

/-- At width d, at most 3 * 3^d residues of the coefficient remain. -/
theorem initial_bound (d : ℕ) : (blocks 0 d).length ≤ 3 * 3^d := block_count 0 d

theorem exceptional_residues (d : ℕ) (hd : 0 < d) :
    ∃ E : Finset ℕ, E.card ≤ 3 * 3^d ∧ ∀ u : ℕ, u % 10^d ∉ E →
      ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((1+10^d*u)^k) := by
  refine ⟨(blocks 0 d).toFinset, (List.toFinset_card_le _).trans (initial_bound d), ?_⟩
  intro u hout
  by_contra hn
  apply hout
  apply List.mem_toFinset.mpr
  apply necessary u d hd
  intro k hk hw
  exact hn ⟨k, hk, hw⟩

private def tested (m : ℕ) := ∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k / 10^i % 10 ≠ 7
private def hit (m : ℕ) := ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

/-- Odd bases away from the residue 1 modulo ten. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → m % 10 ≠ 0 → m % 2 = 1 →
  tested m → m % 10 ≠ 1 → hit m

/-- In the residue 1 modulo ten, only bases passing every applicable block test remain. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → m % 10 = 1 → tested m →
  (∀ u d : ℕ, 0 < d → m = 1+10^d*u → u % 10^d ∈ blocks 0 d) → hit m

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1.H1 := by
  intro hother hone m hm ht ho htested
  by_cases he : m%10 = 1
  · by_contra hn
    apply hn
    apply hone m hm he htested
    intro u d hd eq
    apply necessary u d hd
    intro k hk h
    exact hn ⟨k, hk, eq ▸ h⟩
  · exact hother m hm ht ho htested he

end OMA.R_oeis_a391205_R1_H1_R2
