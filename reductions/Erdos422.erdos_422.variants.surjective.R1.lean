import FormalConjectures.ErdosProblems.«422»

/-!
The two arguments of the recurrence have values strictly below its output.
At the first return to a low value after an index cutoff, both arguments
therefore belong to the prefix. Iterating bounds on these pairs bounds all
indices carrying values below a given threshold. At the least missing value
of such a prefix, a weak inequality in the bounded return window suffices.
-/

namespace OMA.R_Erdos422_erdos_422_variants_surjective_R1

open Erdos422

/-- In a sequence with an omitted value, bound the times when both recurrence
arguments are within a fixed index budget. -/
def H1 : Prop :=
  ∀ (f : ℕ+ → ℕ+), IsHofstadterQ f →
    ∀ m : ℕ+, (∀ n : ℕ+, f n ≠ m) →
    ∀ B : ℕ+, ∃ C : ℕ+, ∀ n : ℕ+, 2 < n →
      n - f (n - 1) ≤ B → n - f (n - 2) ≤ B → n ≤ C

/-- If the prefix through `B` has least gap `m`, find a pair of arguments
from that prefix with sum of values at most `m` in the window `(B, C]`.
The bound on simultaneous arguments is supplied by the first step. -/
def H2 : Prop :=
  ∀ (f : ℕ+ → ℕ+), IsHofstadterQ f →
    ∀ (m : ℕ) (B C : ℕ+), 6 < m → 2 ≤ B →
      (∀ n : ℕ+, 2 < n → n - f (n - 1) ≤ B → n - f (n - 2) ≤ B → n ≤ C) →
      (∀ k : ℕ, 0 < k → k < m → ∃ j : ℕ+, j ≤ B ∧ (f j : ℕ) = k) →
      (∀ j : ℕ+, j ≤ B → (f j : ℕ) ≠ m) →
      ∃ n : ℕ+, B < n ∧ n ≤ C ∧
        n - f (n - 1) ≤ B ∧ n - f (n - 2) ≤ B ∧
        (f (n - f (n - 1)) : ℕ) + (f (n - f (n - 2)) : ℕ) ≤ m

section Proof

private theorem recurrence_nat {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f)
    {n : ℕ+} (hn : 2 < n) :
    (f n : ℕ) = (f (n - f (n - 1)) : ℕ) + (f (n - f (n - 2)) : ℕ) := by
  rw [(hf.2.2 n hn).2.2, PNat.add_coe]

private theorem argument_values_lt {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f)
    {n : ℕ+} (hn : 2 < n) :
    (f (n - f (n - 1)) : ℕ) < (f n : ℕ) ∧
      (f (n - f (n - 2)) : ℕ) < (f n : ℕ) := by
  have ha := (f (n - f (n - 1))).pos
  have hb := (f (n - f (n - 2))).pos
  have he := recurrence_nat hf hn
  constructor <;> omega

private theorem argument_lt {n p : ℕ+} (hp : p < n) : n - p < n := by
  rw [← PNat.coe_lt_coe, PNat.sub_coe, if_pos hp]
  have hpos := p.pos
  have hn := n.pos
  omega

/-- A first return below the value threshold after the prefix is captured
in the window certified by the simultaneous argument bound. -/
theorem first_return {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f)
    {B C : ℕ+} (hB : 2 ≤ B)
    (hC : ∀ n : ℕ+, 2 < n → n - f (n - 1) ≤ B → n - f (n - 2) ≤ B → n ≤ C)
    {m : ℕ} (hex : ∃ n : ℕ+, B < n ∧ (f n : ℕ) ≤ m) :
    ∃ n : ℕ+, B < n ∧ n ≤ C ∧
      n - f (n - 1) ≤ B ∧ n - f (n - 2) ≤ B ∧
      (f (n - f (n - 1)) : ℕ) + (f (n - f (n - 2)) : ℕ) ≤ m := by
  classical
  let n := PNat.find hex
  have hn : B < n ∧ (f n : ℕ) ≤ m := PNat.find_spec hex
  have hn2 : 2 < n := hB.trans_lt hn.1
  have before (a : ℕ+) (han : a < n) (ham : (f a : ℕ) < (f n : ℕ)) : a ≤ B :=
    le_of_not_gt fun h => (PNat.find_min hex han) ⟨h, ham.le.trans hn.2⟩
  obtain ⟨hp, hq, _⟩ := hf.2.2 n hn2
  obtain ⟨ha, hb⟩ := argument_values_lt hf hn2
  have haB := before _ (argument_lt hp) ha
  have hbB := before _ (argument_lt hq) hb
  refine ⟨n, hn.1, hC n hn2 haB hbB, haB, hbB, ?_⟩
  rw [← recurrence_nat hf hn2]
  exact hn.2

/-- If simultaneous argument bounds are available, iterating them bounds
every sublevel set. One step sends a cutoff `B` to `max B C`. -/
theorem bounded_low_values {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f)
    (hpair : ∀ B : ℕ+, ∃ C : ℕ+, ∀ n : ℕ+, 2 < n →
      n - f (n - 1) ≤ B → n - f (n - 2) ≤ B → n ≤ C) (m : ℕ) :
    ∃ B : ℕ+, 2 ≤ B ∧ ∀ n : ℕ+, (f n : ℕ) ≤ m → n ≤ B := by
  induction m with
  | zero =>
      refine ⟨2, le_rfl, ?_⟩
      intro n hn
      have hp := (f n).pos
      exfalso
      omega
  | succ m ih =>
      obtain ⟨B, hB, hsmall⟩ := ih
      obtain ⟨C, hC⟩ := hpair B
      refine ⟨max B C, hB.trans (le_max_left _ _), ?_⟩
      intro n hn
      by_cases hnB : n ≤ B
      · exact hnB.trans (le_max_left _ _)
      have hn2 : 2 < n := hB.trans_lt (lt_of_not_ge hnB)
      obtain ⟨ha, hb⟩ := argument_values_lt hf hn2
      have haB := hsmall (n - f (n - 1)) (by omega)
      have hbB := hsmall (n - f (n - 2)) (by omega)
      exact (hC n hn2 haB hbB).trans (le_max_right _ _)

private theorem le_index {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f) (n : ℕ+) :
    f n ≤ n := by
  by_cases hn : 1 < n
  · have h := (hf.2.2 (n + 1) (PNat.lt_add_one_iff.2 hn)).1
    rw [PNat.add_sub] at h
    exact PNat.lt_add_one_iff.1 h
  · have he : n = 1 := le_antisymm (le_of_not_gt hn) one_le
    rw [he, hf.1]

/-- The geometric bound is equivalent to bounding the indices of all
sublevel sets. -/
theorem pair_bound_iff_bounded_low_values {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f) :
    (∀ B : ℕ+, ∃ C : ℕ+, ∀ n : ℕ+, 2 < n →
      n - f (n - 1) ≤ B → n - f (n - 2) ≤ B → n ≤ C) ↔
    ∀ m : ℕ, ∃ B : ℕ+, 2 ≤ B ∧ ∀ n : ℕ+, (f n : ℕ) ≤ m → n ≤ B := by
  constructor
  · exact bounded_low_values hf
  · intro h B
    obtain ⟨C, _, hC⟩ := h ((B : ℕ) + (B : ℕ))
    refine ⟨C, ?_⟩
    intro n hn ha hb
    have ha' : (f (n - f (n - 1)) : ℕ) ≤ (B : ℕ) :=
      (le_index hf _).trans ha
    have hb' : (f (n - f (n - 2)) : ℕ) ≤ (B : ℕ) :=
      (le_index hf _).trans hb
    apply hC n
    rw [recurrence_nat hf hn]
    exact Nat.add_le_add ha' hb'

/-- The first eleven values determine the initial gap at seven. -/
private theorem early_values {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f) :
    f 5 = 3 ∧ f 6 = 4 ∧ f 7 = 5 ∧ f 8 = 5 ∧ f 9 = 6 ∧ f 10 = 6 ∧ f 11 = 6 := by
  have h3 := erdos_422.test.f3 f hf
  have h4 := erdos_422.test.f4 f hf
  have step (n p q a b : ℕ+) (hn : 2 < n)
      (hp : f (n - 1) = p) (hq : f (n - 2) = q)
      (ha : n - p = a) (hb : n - q = b) : f n = f a + f b := by
    simpa only [hp, hq, ha, hb] using (hf.2.2 n hn).2.2
  have h5 : f 5 = 3 := by
    simpa only [hf.2.1, h3, show (1 : ℕ+) + 2 = 3 from rfl] using
      step 5 3 2 2 3 (by decide) h4 h3 rfl rfl
  have h6 : f 6 = 4 := by
    simpa only [h3, show (2 : ℕ+) + 2 = 4 from rfl] using
      step 6 3 3 3 3 (by decide) h5 h4 rfl rfl
  have h7 : f 7 = 5 := by
    simpa only [h3, h4, show (2 : ℕ+) + 3 = 5 from rfl] using
      step 7 4 3 3 4 (by decide) h6 h5 rfl rfl
  have h8 : f 8 = 5 := by
    simpa only [h3, h4, show (2 : ℕ+) + 3 = 5 from rfl] using
      step 8 5 4 3 4 (by decide) h7 h6 rfl rfl
  have h9 : f 9 = 6 := by
    simpa only [h4, show (3 : ℕ+) + 3 = 6 from rfl] using
      step 9 5 5 4 4 (by decide) h8 h7 rfl rfl
  have h10 : f 10 = 6 := by
    simpa only [h4, h5, show (3 : ℕ+) + 3 = 6 from rfl] using
      step 10 6 5 4 5 (by decide) h9 h8 rfl rfl
  have h11 : f 11 = 6 := by
    simpa only [h5, show (3 : ℕ+) + 3 = 6 from rfl] using
      step 11 6 6 5 5 (by decide) h10 h9 rfl rfl
  exact ⟨h5, h6, h7, h8, h9, h10, h11⟩

private theorem early_hit {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f) {m : ℕ}
    (hm : 0 < m) (hle : m ≤ 6) : ∃ n : ℕ+, (f n : ℕ) = m := by
  obtain ⟨_, h6, h7, _, h9, _, _⟩ := early_values hf
  interval_cases m
  · exact ⟨1, congrArg PNat.val hf.1⟩
  · exact ⟨3, congrArg PNat.val (erdos_422.test.f3 f hf)⟩
  · exact ⟨4, congrArg PNat.val (erdos_422.test.f4 f hf)⟩
  · exact ⟨6, congrArg PNat.val h6⟩
  · exact ⟨7, congrArg PNat.val h7⟩
  · exact ⟨9, congrArg PNat.val h9⟩

private theorem early_ne_seven {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f) {n : ℕ+}
    (hn : n ≤ 11) : f n ≠ 7 := by
  obtain ⟨h5, h6, h7, h8, h9, h10, h11⟩ := early_values hf
  have h3 := erdos_422.test.f3 f hf
  have h4 := erdos_422.test.f4 f hf
  obtain ⟨k, hk⟩ := n
  change 0 < k at hk
  change k ≤ 11 at hn
  interval_cases k
  · change f 1 ≠ 7
    rw [hf.1]
    decide
  · change f 2 ≠ 7
    rw [hf.2.1]
    decide
  · change f 3 ≠ 7
    rw [h3]
    decide
  · change f 4 ≠ 7
    rw [h4]
    decide
  · change f 5 ≠ 7
    rw [h5]
    decide
  · change f 6 ≠ 7
    rw [h6]
    decide
  · change f 7 ≠ 7
    rw [h7]
    decide
  · change f 8 ≠ 7
    rw [h8]
    decide
  · change f 9 ≠ 7
    rw [h9]
    decide
  · change f 10 ≠ 7
    rw [h10]
    decide
  · change f 11 ≠ 7
    rw [h11]
    decide

/-- For the first concrete gap, only the pair budget eleven and a finite
window with values above seven are needed to certify omission. -/
theorem omits_seven_of_window {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f) {C : ℕ+}
    (hC : ∀ n : ℕ+, 2 < n → n - f (n - 1) ≤ 11 → n - f (n - 2) ≤ 11 → n ≤ C)
    (hwindow : ∀ n : ℕ+, 11 < n → n ≤ C → 7 < (f n : ℕ)) :
    ∀ n : ℕ+, f n ≠ 7 := by
  intro n hseven
  have hn : 11 < n := lt_of_not_ge (fun h => early_ne_seven hf h hseven)
  have hval : (f n : ℕ) = 7 := congrArg PNat.val hseven
  obtain ⟨j, hj, hjC, _, _, hjlow⟩ :=
    first_return hf (by decide : (2 : ℕ+) ≤ 11) hC ⟨n, hn, hval.le⟩
  rw [← recurrence_nat hf ((by decide : (2 : ℕ+) ≤ 11).trans_lt hj)] at hjlow
  exact (not_lt_of_ge hjlow) (hwindow j hj hjC)

/-- A true preimage beyond the prefix gives the weaker, bounded return
comparison even without a global bound on sublevel sets. -/
theorem bounded_return_of_surjective {f : ℕ+ → ℕ+} (hf : IsHofstadterQ f)
    (hs : Function.Surjective f) {m : ℕ} (hm : 0 < m) {B C : ℕ+} (hB : 2 ≤ B)
    (hC : ∀ n : ℕ+, 2 < n → n - f (n - 1) ≤ B → n - f (n - 2) ≤ B → n ≤ C)
    (hskip : ∀ j : ℕ+, j ≤ B → (f j : ℕ) ≠ m) :
    ∃ n : ℕ+, B < n ∧ n ≤ C ∧
      n - f (n - 1) ≤ B ∧ n - f (n - 2) ≤ B ∧
      (f (n - f (n - 1)) : ℕ) + (f (n - f (n - 2)) : ℕ) ≤ m := by
  obtain ⟨n, hn⟩ := hs ⟨m, hm⟩
  have hnval : (f n : ℕ) = m := congrArg PNat.val hn
  have hnB : B < n := lt_of_not_ge fun h => hskip n h hnval
  exact first_return hf hB hC ⟨n, hnB, hnval.le⟩

theorem main : H1 → H2 → type_of% @Erdos422.erdos_422.variants.surjective := by
  classical
  intro h1 h2 f hf
  have hit : ∀ m : ℕ, 0 < m → ∃ n : ℕ+, (f n : ℕ) = m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        by_cases hlow : m ≤ 6
        · exact early_hit hf hm hlow
        by_contra hnone
        have hmiss (n : ℕ+) : (f n : ℕ) ≠ m := fun h => hnone ⟨n, h⟩
        have hpair := h1 f hf ⟨m, hm⟩ (fun n hn => hmiss n (congrArg PNat.val hn))
        obtain ⟨B, hB, hsmall⟩ := bounded_low_values hf hpair (m - 1)
        have hlt (n : ℕ+) (hn : (f n : ℕ) < m) : n ≤ B := hsmall n (by omega)
        have hprefix (k : ℕ) (hk : 0 < k) (hkm : k < m) :
            ∃ j : ℕ+, j ≤ B ∧ (f j : ℕ) = k := by
          obtain ⟨j, hj⟩ := ih k hkm hk
          exact ⟨j, hlt j (by simpa only [hj] using hkm), hj⟩
        obtain ⟨C, hC⟩ := hpair B
        obtain ⟨n, hnB, _, _, _, hn⟩ :=
          h2 f hf m B C (by omega) hB hC hprefix (fun j _ => hmiss j)
        have hge : m ≤ (f n : ℕ) := le_of_not_gt fun h => (not_le_of_gt hnB) (hlt n h)
        rw [← recurrence_nat hf (hB.trans_lt hnB)] at hn
        exact hmiss n (le_antisymm hn hge)
  intro m
  obtain ⟨n, hn⟩ := hit m m.pos
  exact ⟨n, PNat.eq hn⟩

/-- Both reduction hypotheses follow from a positive answer. -/
theorem hypotheses_of_surjectivity (h : type_of% @Erdos422.erdos_422.variants.surjective) :
    H1 ∧ H2 := by
  constructor
  · intro f hf m hmiss B
    obtain ⟨n, hn⟩ := h f hf m
    exact (hmiss n hn).elim
  · intro f hf m B C hm hB hC _ hskip
    exact bounded_return_of_surjective hf (h f hf) (by omega) hB hC hskip

end Proof

end OMA.R_Erdos422_erdos_422_variants_surjective_R1
