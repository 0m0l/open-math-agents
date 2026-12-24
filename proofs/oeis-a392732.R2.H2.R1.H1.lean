import OMAReductions.R_oeis_a392732_R2_H2_R1

/-!
# The finite range of Sun's prime discriminator conjecture

Source: https://oeis.org/A392732, conjecture (ii) of Zhi-Wei Sun.
Credit: @Cameron-Lyons

We prove H1 in @William7743's reduction, for both signs and all admissible
lengths below 128. For each base we visit the moduli in increasing order.
The index of the first repeated residue is the first length which fails.
Only a new record can give a least separating modulus. This lets one scan
prove all lengths at once. The kernel carries out the entire computation.
-/

namespace TriangularPrefixes

open OMA.S_oeis_a392732

/-- Encode the signed base c by z = 128 + c. -/
def base (z m : ℕ) := (z + 128 * (m - 1)) % m

def value (b m k : ℕ) := b ^ (k * (k - 1) / 2) % m

lemma same {c : ℤ} {z m : ℕ} (hz : (z : ℤ) = c + 128) (hm : 1 ≤ m) (i j : ℕ) :
    value (base z m) m i = value (base z m) m j ↔
      c ^ (i * (i - 1) / 2) ≡ c ^ (j * (j - 1) / 2) [ZMOD (m : ℤ)] := by
  have hb : (base z m : ℤ) ≡ c [ZMOD (m : ℤ)] := by
    refine (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (z + 128 * (m-1)) m)).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-128, by push_cast [hm]; omega⟩
  change (base z m) ^ (i * (i-1) / 2) ≡ (base z m) ^ (j * (j-1) / 2) [MOD m] ↔ _
  rw [← Int.natCast_modEq_iff, Nat.cast_pow, Nat.cast_pow]
  exact ⟨fun h => (hb.pow _).symm.trans (h.trans (hb.pow _)),
    fun h => (hb.pow _).trans (h.trans (hb.pow _).symm)⟩

/-- Starting with indices strictly below i in the mask, return the first
index giving a repeat, or the exclusive upper endpoint i+k. -/
def firstRepeat (b m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, _ => i
  | k+1, i, mask =>
    let v := value b m i
    if mask.testBit v then i else firstRepeat b m k (i+1) (mask ||| 2^v)

/-- Starting at modulus m with t the smallest length still to cover, check
that each increase of the covered range occurs at a prime. -/
def travel (z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, t => decide (128 ≤ t)
  | len+1, m, t =>
    let j := firstRepeat (base z m) m 127 1 0
    decide (128 ≤ t) || ((decide (j ≤ t) || decide m.Prime) &&
      travel z len (m+1) (max t j))

/-- 563 is a search bound. The computation fails if the last length is
not reached by then. Residue 5 is the negative of 3 modulo 8. -/
def validate (z : ℕ) :=
  let d := (z-128) + (128-z)
  decide (d ≤ 1 ∨ z % 8 = 3 ∨ z % 8 = 5) || travel z 563 1 (d+2)

def uniqueUpTo (b m n : ℕ) : Prop :=
  ∀ i j, 1 ≤ i → i < j → j ≤ n → value b m i ≠ value b m j

lemma repeat_spec (b m k i mask : ℕ) (hi : 1 ≤ i)
    (hg : uniqueUpTo b m (i-1))
    (hs : ∀ v, mask.testBit v = true ↔ ∃ j, 1 ≤ j ∧ j < i ∧ value b m j = v)
    (n : ℕ) (hn : n < i+k) :
    uniqueUpTo b m n ↔ n < firstRepeat b m k i mask := by
  induction k generalizing i mask with
  | zero =>
    rw [firstRepeat]
    exact iff_of_true (fun x y hx hxy hy => hg x y hx hxy (by omega)) (by omega)
  | succ k ih =>
    rw [firstRepeat]
    split
    next hit =>
      obtain ⟨j,hj,hji,he⟩ := (hs _).mp hit
      constructor
      · intro hu
        by_contra! h
        exact hu j i hj hji h he
      · intro h x y hx hxy hy
        exact hg x y hx hxy (by omega)
    next miss =>
      apply ih (i+1) (mask ||| 2 ^ value b m i) (by omega) _ _ (by omega)
      · intro x y hx hxy hy
        rcases lt_or_eq_of_le (show y ≤ i by omega) with lt|eq
        · exact hg x y hx hxy (by omega)
        · subst y
          exact fun e => miss ((hs _).mpr ⟨x,hx,hxy,e⟩)
      · intro v
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, hs, decide_eq_true_eq]
        constructor
        · rintro (⟨j,hj,hji,he⟩|he)
          · exact ⟨j,hj,by omega,he⟩
          · exact ⟨i,hi,by omega,he⟩
        · rintro ⟨j,hj,hji,he⟩
          rcases lt_or_eq_of_le (show j ≤ i by omega) with lt|eq
          · exact Or.inl ⟨j,hj,lt,he⟩
          · exact Or.inr (eq ▸ he)

lemma criterion {c : ℤ} {z n m : ℕ} (hz : (z : ℤ) = c + 128)
    (hn : n < 128) (hm : 1 ≤ m) :
    Separates c n m ↔ n < firstRepeat (base z m) m 127 1 0 := by
  rw [← repeat_spec _ _ _ _ _ le_rfl (by unfold uniqueUpTo; intros; omega)
    (by intro v; simp) n (by omega)]
  constructor
  · intro sep i j hi hij hj he
    exact sep i (Finset.mem_Icc.mpr ⟨hi,by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega,hj⟩)
      hij.ne ((same hz hm i j).mp he)
  · intro hu i hi j hj hij he
    rw [Finset.mem_Icc] at hi hj
    have e := (same hz hm i j).mpr he
    rcases lt_or_gt_of_ne hij with lt|gt
    · exact hu i j hi.1 lt hj.2 e
    · exact hu j i hj.1 gt hi.2 e.symm

/-- All lengths below t have already been covered. Each record checks
primality once and all larger lengths pass to the next modulus. -/
lemma travel_ok {c : ℤ} {z n : ℕ} (hz : (z : ℤ) = c + 128) (hn : n < 128)
    (len m t : ℕ) (hm : 1 ≤ m) (ht : t ≤ n) (h : travel z len m t = true) :
    ∃ p : ℕ, p.Prime ∧ Separates c n p ∧ ∀ q : ℕ, m ≤ q → q < p → ¬ Separates c n q := by
  induction len generalizing m t with
  | zero =>
    simp only [travel, decide_eq_true_eq] at h
    omega
  | succ len ih =>
    let j := firstRepeat (base z m) m 127 1 0
    simp only [travel, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨good,rest⟩ := h.resolve_left (by omega)
    by_cases hnj : n < j
    · exact ⟨m, good.resolve_left (show ¬ j ≤ t by omega), (criterion hz hn hm).mpr hnj,
        fun _ h₁ h₂ => by omega⟩
    · obtain ⟨p,hp,hs,hmin⟩ := ih (m+1) (max t j) (by omega) (by omega) rest
      refine ⟨p,hp,hs,?_⟩
      intro q hq hqp sep
      rcases hq.eq_or_lt with e|lt
      · subst q
        exact hnj ((criterion hz hn hm).mp sep)
      · exact hmin q lt hqp sep

abbrev block (k : ℕ) : Prop := ∀ i : Fin 8, validate (8*k+i.val) = true

lemma finish (hall : ∀ r : Fin 32, block r.val) : OMA.R_oeis_a392732_R2_H2_R1.H1 := by
  intro c hc hc₁ hc₂ n hcn hn
  rw [← Int.natCast_natAbs] at hc
  let z := (c+128).toNat
  have hz : (z : ℤ) = c + 128 := by unfold z; omega
  have hd : z-128 + (128-z) = c.natAbs := by omega
  have ht := hall ⟨z/8, by omega⟩ ⟨z%8,by omega⟩
  change validate (8 * (z/8) + z%8) = true at ht
  rw [show 8 * (z/8) + z%8 = z by omega] at ht
  simp only [validate, Bool.or_eq_true, decide_eq_true_eq, hd] at ht
  exact travel_ok hz hn 563 1 (c.natAbs+2) le_rfl hcn (ht.resolve_left (by omega))

/- Separate blocks bound the memory used by each kernel evaluation. -/

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part0 : block 0 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part1 : block 1 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part2 : block 2 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part3 : block 3 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part4 : block 4 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part5 : block 5 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part6 : block 6 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part7 : block 7 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part8 : block 8 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part9 : block 9 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part10 : block 10 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part11 : block 11 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part12 : block 12 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part13 : block 13 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part14 : block 14 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part15 : block 15 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part16 : block 16 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part17 : block 17 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part18 : block 18 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part19 : block 19 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part20 : block 20 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part21 : block 21 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part22 : block 22 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part23 : block 23 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part24 : block 24 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part25 : block 25 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part26 : block 26 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part27 : block 27 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part28 : block 28 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part29 : block 29 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part30 : block 30 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem part31 : block 31 := by decide +kernel

theorem allBlocks : ∀ r : Fin 32, block r.val := by
  intro r
  fin_cases r
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24
  · exact part25
  · exact part26
  · exact part27
  · exact part28
  · exact part29
  · exact part30
  · exact part31

end TriangularPrefixes

theorem OMA.solution : OMA.R_oeis_a392732_R2_H2_R1.H1 := by
  exact TriangularPrefixes.finish TriangularPrefixes.allBlocks
