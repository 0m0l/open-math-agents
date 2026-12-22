import OMAReductions.R_oeis_a066674_R1

/-!
# A kernel-checked finite part of the A066674 progression bound

Source: https://oeis.org/A066674
Credit: @kimihiro64; exact parent reduction by @KoaOkano.

For p = 3*k+1 and k < 1024, enter the first even multiplier m with m*p+1
prime and smaller than p^2. Entries at nonprime p are zero. Trial division
can generate the data; Lean independently checks primality, the strict bound
and the congruence, or the fact that p is not prime, on every row. This
certifies a finite part of the existing computational range, not a new record.
-/

namespace OMA.R_oeis_a066674_R1_H1_R1

private def Value (p m : ℕ) : Prop :=
  p.Prime → (m * p + 1).Prime ∧ (m * p + 1) % p = 1 ∧ m * p + 1 < p ^ 2

private def Checked (b : ℕ) (ms : List ℕ) : Prop :=
  ∀ i : Fin ms.length, Value (3 * (b + i.val) + 1) (ms.get i)

private lemma use_block (b k : ℕ) (ms : List ℕ) (h : Checked b ms)
    (hlo : b ≤ k) (hhi : k < b + ms.length) (hp : (3*k+1).Prime) :
    ∃ q : ℕ, q.Prime ∧ q % (3*k+1) = 1 ∧ q < (3*k+1)^2 := by
  let i : Fin ms.length := ⟨k-b, by omega⟩
  have hi : b + i.val = k := by
    change b + (k-b) = k
    omega
  have hv := h i
  unfold Value at hv
  rw [hi] at hv
  exact ⟨_, hv hp⟩

private def block0 : List ℕ :=
  [0, 0, 4, 0, 4, 0, 10, 0, 0, 0, 10, 0, 4, 0, 4, 0,
   0, 0, 0, 0, 6, 0, 4, 0, 4, 0, 4, 0, 0, 0, 0, 0,
   4, 0, 6, 0, 10, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0,
   0, 0, 6, 0, 10, 0, 4, 0, 0, 0, 0, 0, 6, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block0_checked : Checked 0 block0 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block0]

private def block1 : List ℕ :=
  [4, 0, 4, 0, 0, 0, 10, 0, 0, 0, 12, 0, 12, 0, 0, 0,
   6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4, 0, 6, 0,
   0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 0, 0, 0, 0, 6, 0,
   10, 0, 0, 0, 10, 0, 0, 0, 0, 0, 6, 0, 4, 0, 12, 0]

set_option maxHeartbeats 8000000 in
private theorem block1_checked : Checked 64 block1 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block1]

private def block2 : List ℕ :=
  [0, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 10, 0, 0, 0,
   4, 0, 10, 0, 0, 0, 0, 0, 30, 0, 12, 0, 0, 0, 0, 0,
   0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 10, 0,
   0, 0, 0, 0, 18, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0]

set_option maxHeartbeats 8000000 in
private theorem block2_checked : Checked 128 block2 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block2]

private def block3 : List ℕ :=
  [4, 0, 0, 0, 0, 0, 0, 0, 6, 0, 6, 0, 10, 0, 4, 0,
   0, 0, 10, 0, 0, 0, 12, 0, 0, 0, 0, 0, 6, 0, 0, 0,
   4, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 4, 0, 0, 0,
   0, 0, 4, 0, 10, 0, 4, 0, 0, 0, 6, 0, 16, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block3_checked : Checked 192 block3 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block3]

private def block4 : List ℕ :=
  [10, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 10, 0,
   0, 0, 10, 0, 10, 0, 0, 0, 0, 0, 0, 0, 4, 0, 22, 0,
   0, 0, 0, 0, 16, 0, 4, 0, 0, 0, 0, 0, 0, 0, 6, 0,
   0, 0, 4, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block4_checked : Checked 256 block4 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block4]

private def block5 : List ℕ :=
  [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 18, 0, 4, 0, 0, 0,
   10, 0, 0, 0, 10, 0, 0, 0, 4, 0, 4, 0, 0, 0, 12, 0,
   0, 0, 4, 0, 10, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0,
   0, 0, 0, 0, 6, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block5_checked : Checked 320 block5 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block5]

private def block6 : List ℕ :=
  [22, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   6, 0, 0, 0, 12, 0, 0, 0, 0, 0, 16, 0, 16, 0, 0, 0,
   10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 10, 0,
   4, 0, 16, 0, 0, 0, 0, 0, 6, 0, 4, 0, 0, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block6_checked : Checked 384 block6 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block6]

private def block7 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0,
   0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0,
   0, 0, 24, 0, 4, 0, 10, 0, 0, 0, 16, 0, 0, 0, 10, 0,
   10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0]

set_option maxHeartbeats 8000000 in
private theorem block7_checked : Checked 448 block7 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block7]

private def block8 : List ℕ :=
  [0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 0,
   0, 0, 0, 0, 4, 0, 0, 0, 10, 0, 0, 0, 18, 0, 18, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 4, 0, 10, 0, 0, 0,
   0, 0, 0, 0, 6, 0, 12, 0, 0, 0, 0, 0, 0, 0, 10, 0]

set_option maxHeartbeats 8000000 in
private theorem block8_checked : Checked 512 block8 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block8]

private def block9 : List ℕ :=
  [0, 0, 0, 0, 22, 0, 10, 0, 4, 0, 18, 0, 0, 0, 0, 0,
   4, 0, 12, 0, 10, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 0, 10, 0,
   6, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block9_checked : Checked 576 block9 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block9]

private def block10 : List ℕ :=
  [0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 4, 0, 6, 0, 10, 0, 0, 0, 12, 0,
   4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 16, 0, 22, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block10_checked : Checked 640 block10 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block10]

private def block11 : List ℕ :=
  [12, 0, 0, 0, 0, 0, 28, 0, 6, 0, 4, 0, 0, 0, 0, 0,
   6, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 6, 0,
   0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 10, 0, 0, 0, 10, 0,
   0, 0, 0, 0, 10, 0, 0, 0, 6, 0, 6, 0, 4, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block11_checked : Checked 704 block11 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block11]

private def block12 : List ℕ :=
  [0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 6, 0,
   0, 0, 0, 0, 0, 0, 22, 0, 18, 0, 4, 0, 12, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 10, 0, 16, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block12_checked : Checked 768 block12 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block12]

private def block13 : List ℕ :=
  [0, 0, 10, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 10, 0,
   0, 0, 6, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   6, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 4, 0, 0, 0, 10, 0, 0, 0, 10, 0, 4, 0, 4, 0]

set_option maxHeartbeats 8000000 in
private theorem block13_checked : Checked 832 block13 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block13]

private def block14 : List ℕ :=
  [10, 0, 0, 0, 0, 0, 16, 0, 4, 0, 10, 0, 0, 0, 22, 0,
   0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0,
   0, 0, 6, 0, 16, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   12, 0, 0, 0, 0, 0, 6, 0, 10, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 8000000 in
private theorem block14_checked : Checked 896 block14 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block14]

private def block15 : List ℕ :=
  [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 6, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 12, 0,
   0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 6, 0, 4, 0]

set_option maxHeartbeats 8000000 in
private theorem block15_checked : Checked 960 block15 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Value, block15]

/-- Every prime p congruent to one modulo three, below 3073, has a witness. -/
theorem prime_prefix (p : ℕ) (hp : p.Prime) (hm : p % 3 = 1) (hk : p < 3073) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 3*k+1 := ⟨p/3, by omega⟩
  have hk' : k < 1024 := by omega
  by_cases b0 : k < 64
  · exact use_block 0 k block0 block0_checked (by omega) (by change k < 64; exact b0) hp
  by_cases b1 : k < 128
  · exact use_block 64 k block1 block1_checked (by omega) (by change k < 128; exact b1) hp
  by_cases b2 : k < 192
  · exact use_block 128 k block2 block2_checked (by omega) (by change k < 192; exact b2) hp
  by_cases b3 : k < 256
  · exact use_block 192 k block3 block3_checked (by omega) (by change k < 256; exact b3) hp
  by_cases b4 : k < 320
  · exact use_block 256 k block4 block4_checked (by omega) (by change k < 320; exact b4) hp
  by_cases b5 : k < 384
  · exact use_block 320 k block5 block5_checked (by omega) (by change k < 384; exact b5) hp
  by_cases b6 : k < 448
  · exact use_block 384 k block6 block6_checked (by omega) (by change k < 448; exact b6) hp
  by_cases b7 : k < 512
  · exact use_block 448 k block7 block7_checked (by omega) (by change k < 512; exact b7) hp
  by_cases b8 : k < 576
  · exact use_block 512 k block8 block8_checked (by omega) (by change k < 576; exact b8) hp
  by_cases b9 : k < 640
  · exact use_block 576 k block9 block9_checked (by omega) (by change k < 640; exact b9) hp
  by_cases b10 : k < 704
  · exact use_block 640 k block10 block10_checked (by omega) (by change k < 704; exact b10) hp
  by_cases b11 : k < 768
  · exact use_block 704 k block11 block11_checked (by omega) (by change k < 768; exact b11) hp
  by_cases b12 : k < 832
  · exact use_block 768 k block12 block12_checked (by omega) (by change k < 832; exact b12) hp
  by_cases b13 : k < 896
  · exact use_block 832 k block13 block13_checked (by omega) (by change k < 896; exact b13) hp
  by_cases b14 : k < 960
  · exact use_block 896 k block14 block14_checked (by omega) (by change k < 960; exact b14) hp
  exact use_block 960 k block15 block15_checked (by omega) (by change k < 1024; exact hk') hp

/-- The unverified tail in the residue class one modulo twelve. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3073 ≤ p → p % 12 = 1 →
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

/-- The unverified tail in the residue class seven modulo twelve. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3073 ≤ p → p % 12 = 7 →
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a066674_R1.H1 := by
  intro h₁ h₂ p hp hm
  by_cases h : p < 3073
  · exact prime_prefix p hp hm h
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hodd
  rcases (show p % 12 = 1 ∨ p % 12 = 7 by omega) with hr | hr
  · exact h₁ p hp (by omega) hr
  · exact h₂ p hp (by omega) hr

end OMA.R_oeis_a066674_R1_H1_R1

