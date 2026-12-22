import OMAStatements.S_oeis_a090738

namespace OMA.R_oeis_a090738_R1

open OMA.S_oeis_a090738 Classical

-- A lower bound on prime-power values of the quadratic on growing decimal blocks.
def H1 : Prop := ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
    let X : ℕ := 10 ^ (15 * m)
    10 ^ (14 * m) ≤ ((Finset.range X).filter fun n =>
      X ≤ 2 * n ∧ n + 1 < X ∧ n % 7 = 1 ∧
      ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ X ^ 2 * n ^ 2 + (n + 1) ^ 2 = p ^ e).card

-- In this residue class squares and cubes are absent, so proper prime powers are sparse.
def H2 : Prop := ∀ m : ℕ, 2 ≤ m →
    ((Finset.range (10 ^ (60 * m))).filter fun y =>
      y % 7 = 5 ∧ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ y = p ^ e).card < 10 ^ (14 * m)

lemma sample_mod_seven {m n : ℕ} (hn : n % 7 = 1) :
    ((10 ^ (15 * m)) ^ 2 * n ^ 2 + (n + 1) ^ 2) % 7 = 5 := by
  have hbase : (10 : ℕ) ^ 30 ≡ 1 [MOD 7] := by decide
  have hcoeff : ((10 : ℕ) ^ (15 * m)) ^ 2 ≡ 1 [MOD 7] := by
    rw [← pow_mul, show 15 * m * 2 = 30 * m by omega, pow_mul]
    simpa using hbase.pow m
  have hn' : n ≡ 1 [MOD 7] := hn
  have hnext : n + 1 ≡ 2 [MOD 7] := hn'.add (Nat.ModEq.refl 1)
  exact (hcoeff.mul (hn'.pow 2)).add (hnext.pow 2)

lemma sample_lt {m n : ℕ} (hm : n + 1 < 10 ^ (15 * m)) :
    ((10 ^ (15 * m)) ^ 2 * n ^ 2 + (n + 1) ^ 2) < 10 ^ (60 * m) := by
  let X : ℕ := 10 ^ (15 * m)
  change n + 1 < X at hm
  change X ^ 2 * n ^ 2 + (n + 1) ^ 2 < _
  have hn₂ : n ^ 2 < X ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hn₁ : (n + 1) ^ 2 < X ^ 2 := Nat.pow_lt_pow_left hm (by decide)
  calc
    X ^ 2 * n ^ 2 + (n + 1) ^ 2 < X ^ 2 * (n ^ 2 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ X ^ 2 * X ^ 2 := Nat.mul_le_mul_left _ hn₂
    _ = 10 ^ (60 * m) := by
      dsimp [X]
      rw [← pow_add, ← pow_mul]
      congr 1
      omega

lemma sample_strictMono (m : ℕ) :
    StrictMono (fun n : ℕ => (10 ^ (15 * m)) ^ 2 * n ^ 2 + (n + 1) ^ 2) := by
  intro a b hab
  apply Nat.add_lt_add_of_le_of_lt
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hab) _)
  · exact Nat.pow_lt_pow_left (by omega) (by decide)

lemma concat_on_block {m n : ℕ} (hlo : 10 ^ (15 * m) ≤ 2 * n)
    (hhi : n + 1 < 10 ^ (15 * m)) :
    concat10 (n ^ 2) ((n + 1) ^ 2) = (10 ^ (15 * m)) ^ 2 * n ^ 2 + (n + 1) ^ 2 := by
  let X : ℕ := 10 ^ (15 * m)
  change X ≤ 2 * n at hlo
  change n + 1 < X at hhi
  have hs : (10 : ℕ) ^ (30 * m) = X ^ 2 := by
    dsimp [X]
    rw [← pow_mul]
    congr 1
    omega
  have hlen : (Nat.digits 10 ((n + 1) ^ 2)).length = 30 * m := by
    apply le_antisymm
    · apply (Nat.digits_length_le_iff (by decide) _).2
      rw [hs]
      exact Nat.pow_lt_pow_left hhi (by decide)
    · by_contra! h
      have hu := Nat.lt_base_pow_length_digits (b := 10) (m := (n + 1) ^ 2) (by decide)
      have hv : 10 ^ ((Nat.digits 10 ((n + 1) ^ 2)).length + 1) ≤ (10 : ℕ) ^ (30 * m) :=
        Nat.pow_le_pow_right (by decide) h
      rw [pow_succ, hs] at hv
      have hx := Nat.pow_le_pow_left hlo 2
      nlinarith
  unfold concat10
  rw [hlen, hs, Nat.mul_comm (n ^ 2)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090738.main := by
  classical
  intro many sparse
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨m, hm, lower⟩ := many (2 * B + 2)
  let X : ℕ := 10 ^ (15 * m)
  let F := fun n : ℕ => X ^ 2 * n ^ 2 + (n + 1) ^ 2
  let A := (Finset.range X).filter fun n => X ≤ 2 * n ∧ n + 1 < X ∧ n % 7 = 1 ∧
    ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ F n = p ^ e
  change 10 ^ (14 * m) ≤ A.card at lower
  have upper := sparse m (by omega)
  by_contra! bounded
  apply (not_lt_of_ge lower) (lt_of_le_of_lt
    (Finset.card_le_card_of_injOn (s := A) F ?_ (sample_strictMono m).injective.injOn) upper)
  intro n hn
  obtain ⟨_, hlo, hhi, hmod, p, e, hp, he, heq⟩ := Finset.mem_filter.mp hn
  have hlarge : B < n := by
    have hg : 15 * m < X := Nat.lt_pow_self (by decide)
    omega
  have he₂ : 2 ≤ e := by
    by_contra! hlt
    have he₁ : e = 1 := by omega
    rw [he₁, pow_one] at heq
    have hprime : (concat10 (n ^ 2) ((n + 1) ^ 2)).Prime := by
      rw [concat_on_block hlo hhi]
      change (F n).Prime
      rwa [heq]
    exact (Nat.not_le_of_lt hlarge) (bounded n hprime)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (sample_lt hhi),
    sample_mod_seven hmod, p, e, hp, he₂, heq⟩

end OMA.R_oeis_a090738_R1
