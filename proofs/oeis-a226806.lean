import OMAStatements.S_oeis_a226806

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Based on @rleshner's proof, https://github.com/lefttosolve2/open-math-agents/pull/40957

/-!
# A bound for Sun's divisibility antichains
Use the scaling construction of the preceding proof. The crucial
parameter is the price of adding c odd terms. Choose an integer q
satisfying 10^c ≤ q^3 and q*m ≤ n. This proves 10^|s| ≤ n^3
for every n ≥ 3 except 4. Hence the coefficient of log base 2
drops from 1 to 3 / log₂(10). The case n = 2 is separate.
-/

namespace SunAntichain

private abbrev Good (n : ℕ) (s : Finset ℕ) : Prop :=
  (∑ x ∈ s, x) = n ∧ (∀ x ∈ s, ∀ y ∈ s, x ∣ y → x = y) ∧ (3 ≤ n → 10^s.card ≤ n^3)

def Represented (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x ∈ s, ∃ a b : ℕ, x = 2^a + 4^b) ∧ Good n s

/-- Unique scale up to the endpoints. -/
private lemma scale (n : ℕ) (hn : 224 ≤ n) :
    ∃ k : ℕ, 4 ≤ k ∧ 14 * 2^k ≤ n ∧ n < 28 * 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 448
    · exact ⟨4, by decide, hn, h⟩
    obtain ⟨k, hk, hl, hu⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨k+1, by omega, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

/-- Write n as 4m and between zero and three terms 2^j u + 1, all greater than m. -/
private lemma choose {n u : ℕ} (hu : 16 ≤ u) (h4 : 4 ∣ u)
    (lo : 14*u ≤ n) (hi : n < 28*u) :
    ∃ (m : ℕ) (c : Finset ℕ) (q : ℕ), 5 ≤ m ∧ 10^c.card ≤ q^3 ∧ q*m ≤ n ∧
      (∀ j ∈ c, j ≤ 4 ∧ m ≤ 2^j*u) ∧ (∑ j ∈ c, (2^j*u+1)) + 4*m = n := by
  obtain ⟨t, ht⟩ := h4
  rcases (by omega : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3) with e|e|e|e
  · refine ⟨n/4, ∅, 1, ?_⟩
    norm_num; omega
  · refine ⟨(n-8*u)/4, {3}, 3, ?_⟩
    norm_num; omega
  · refine ⟨(n-12*u)/4, {2,3}, 5, ?_⟩
    norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
  · by_cases h : n < 15*u+4
    · refine ⟨(n-11*u)/4, {0,1,3}, 10, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    by_cases h' : n < 22*u+4
    · refine ⟨(n-14*u)/4, {1,2,3}, 10, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    by_cases h'' : n < 23*u+4
    · refine ⟨(n-19*u)/4, {0,1,4}, 10, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    · refine ⟨(n-22*u)/4, {1,2,4}, 10, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega

private lemma incomparable {x y : ℕ} (hx : x%16=1) (hy : y%16=1)
    (lt : y < 16*x) (div : x ∣ y) : x = y := by
  obtain ⟨q, rfl⟩ := div
  have hq : q < 16 := by
    by_contra! h
    have := Nat.mul_le_mul_left x h
    omega
  rw [Nat.mul_mod, hx, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hq] at hy
  rw [hy, mul_one]

/-- Multiplication by four preserves the summand shape. The new odd terms exceed
every unscaled summand, so none can divide a scaled summand. -/
private lemma grow (n : ℕ) (hn : 224 ≤ n)
    (ih : ∀ m < n, 5 ≤ m → Represented m) : Represented n := by
  obtain ⟨k, hk, lo, hi⟩ := scale n hn
  let u := 2^k
  have hu : 16 ≤ u := Nat.pow_le_pow_right (n:=2) (i:=4) (by decide) hk
  have hd : 16 ∣ u := Nat.pow_dvd_pow 2 hk
  obtain ⟨m, c, q, hm, cost, size, small, total⟩ := choose hu (dvd_trans (by decide : 4 ∣ 16) hd) lo hi
  obtain ⟨s, hs, sum, anti, bound⟩ := ih m (by omega) hm
  let f (i : ℕ) := 2^i * u + 1
  let g (j : ℕ) := 4*j
  have fi : Function.Injective f := by
    intro i j h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2)
      (Nat.mul_right_cancel (by omega : 0 < u) (Nat.add_right_cancel h))
  have gi : Function.Injective g := fun _ _ h => Nat.mul_left_cancel (by decide : 0 < 4) h
  have info {x} (hx : x ∈ c.image f) :
      x%16=1 ∧ m < x ∧ u < x ∧ x ≤ 16*u+1 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨le, lt⟩ := small i hi
    have := dvd_mul_of_dvd_right hd (2^i)
    have low := Nat.mul_le_mul_right u (Nat.one_le_pow i 2 (by decide))
    have high := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (n:=2) (by decide) le)
    dsimp [f]
    omega
  have apart (x) (hx : x ∈ c.image f) (y) (hy : y ∈ s.image g) : ¬ x ∣ y ∧ ¬ y ∣ x := by
    obtain ⟨mod, lim, _⟩ := info hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have odd : Odd x := Nat.odd_iff.mpr (by omega)
    have cop : x.Coprime 4 := (Nat.coprime_two_right.mpr odd).pow_right 2
    have hjm : j ≤ m := sum ▸ Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hj
    have hp : 0 < j := by obtain ⟨a,b,rfl⟩ := hs j hj; positivity
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := Nat.le_of_dvd hp (cop.dvd_of_dvd_mul_left h)
      omega
    · have := dvd_trans (dvd_mul_right 4 j) h
      omega
  have dis := Finset.disjoint_left.mpr fun x hx hy => (apart x hx x hy).1 (dvd_refl x)
  refine ⟨c.image f ∪ s.image g, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨i+k, 0, by simp [f,u,pow_add]⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a,b,rfl⟩ := hs j hj
      exact ⟨a+2,b+1,by dsimp [g]; rw [pow_add,pow_succ]; ring⟩
  · rw [Finset.sum_union dis, Finset.sum_image fi.injOn, Finset.sum_image gi.injOn]
    dsimp [g]
    rw [← Finset.mul_sum, sum]
    exact total
  · intro x hx y hy d
    rcases Finset.mem_union.mp hx with ax|bx <;> rcases Finset.mem_union.mp hy with ay|by'
    · obtain ⟨px, _, lx, _⟩ := info ax
      obtain ⟨py, _, _, uy⟩ := info ay
      exact incomparable px py (by omega) d
    · exact ((apart x ax y by').1 d).elim
    · exact ((apart y ay x bx).2 d).elim
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp bx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp by'
      exact congrArg g (anti i hi j hj (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) d))
  · rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ fi,
      Finset.card_image_of_injective _ gi, pow_add]
    intro _
    exact (Nat.mul_le_mul cost (bound (by omega))).trans
      ((mul_pow q m 3).symm.le.trans (Nat.pow_le_pow_left size _))

/- @rleshner's first 224 rows in the same order, packed in 20-bit blocks.
Read four five-bit digits 4a+b per row, low digit first. Pad shorter rows
by repeating the first digit. Taking the image discards these duplicates.
All shape, sum, divisibility, and size conditions are proved below. -/
private def base (n : ℕ) : Finset ℕ :=
  (Finset.range 4).image fun i =>
    let t := (0xfc188dbe0867e2c6ef4d770ee67e0c47b288ef3147cc847e08370e68c7f126f4431be6843f0d6b7a6f0ed47d88477287bfaf2f32547328633ecce7b926f24376c6423e8ce77939f87c6398c6378fffffe5988dd988676cc8f6b1e5608672cc476c88f651d664447a8847a48b5bb68729087250a53d494bd2e51286f28d476a88edd16728c472a847648ad7b54728847a08ad7958c7d186cd0a5394843d04f6296f0cd471c846dc873bae474c84760873b8e8c7b126e2431ba6423c88c77131b868439084370f7bde4718847128633ac4a7a946ca86338c423a807100297854238842368ef7bd0038086a90e739cdef7bbc18871eae43ec86ea4d61ecc65e0c466c8b59f645cc845e088e2518c6f126a4431ae6842f094b52cc8a845d8843e4831dc641ea846688632ec73b4e26644ad4f5422e894b3261dcc31b4684350bdef741dc843e084e2296b74d26624738ee6334c8c73161dac297458c711318e62134484310a52d4d6b5a265246b4ed421e84a729630ec29725423287bdef2132406080a52b4ce7390030039ce7c63184d6296d0cd45988449c873aae2d22545608632cc8c6b124a2444a08422c88c65131a868429084250b5ad645188451286b68d4a6a9448a86328c422a805100296854228842248ad6b500280441a8a529494a52245246b4cd421c84a62982080296254a609739ce2122442208631ac8c63100200318c684210031002958542188421286b5ad00180020806318c4a52900100294a5421080000021084000000000000000 >>> (20*n+5*i)) % 32
    2^(t/4) + 4^(t%4)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
private theorem checked : ∀ i : Fin 224, 1 < i.val → i.val ≠ 4 → Good i.val (base i.val) := by
  decide +kernel

/-- Each n also admits a choice with the number of terms bounded by 3 log base 10 of n for n ≥ 3. -/
theorem logarithmic (n : ℕ) (hn : 1 < n) (hne : n ≠ 4) : Represented n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 224
    · refine ⟨base n, ?_, checked ⟨n,h⟩ hn hne⟩
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨_,_,rfl⟩
    exact grow n (by omega) fun m hlt hm => ih m hlt (by omega) (by omega)

end SunAntichain

theorem OMA.solution : type_of% @OMA.S_oeis_a226806.main := by
  intro n hn hne
  obtain ⟨s, hs, ht, ha, _⟩ := SunAntichain.logarithmic n hn hne
  exact ⟨s, hs, ht, ha⟩
