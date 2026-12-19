import OMAStatements.S_oeis_a159629

-- An equivalence: both finite-word conditions below are also necessary.
-- The scaling and greedy lemmas are adapted from @anywheredoor.
-- uses note #863398
-- uses note #863399
-- uses note #863400

namespace OMA.R_oeis_a159629_R1

open OMA.S_oeis_a159629

/-- At every starting index the color word admits a finite embedding
    from the line 16n down to the line 4n. Here n = t+1 at the start. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ l > t, ∃ f : ℕ → ℕ, 16*(t+1) ≤ f t ∧ f l ≤ 4*(l+1) ∧
    ∀ j, t ≤ j → j < l → f j < f (j+1) ∧ c (f (j+1)) = c (j+2)

/-- From the line 4n a finite embedding can reach the base walk. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ l > t, ∃ f : ℕ → ℕ, 4*(t+1) ≤ f t ∧ f l ≤ seq 4 l ∧
    ∀ j, t ≤ j → j < l → f j < f (j+1) ∧ c (f (j+1)) = c (j+2)

section

private theorem represents_four (n : ℕ) : (∃ f : Fin 4 → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨a, b, d, e, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, d, e], ?_⟩
  simpa [Fin.sum_univ_succ, Nat.add_assoc] using h

private theorem represents_c (n : ℕ) : (∃ f : Fin (c n) → ℕ, ∑ i, (f i)^2 = n) := by
  exact @Nat.sInf_mem {k : ℕ | (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)} ⟨4, represents_four n⟩

private theorem c_le {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : c n ≤ k :=
  Nat.sInf_le h

private theorem c_le_four (n : ℕ) : c n ≤ 4 := c_le (represents_four n)

private theorem sq_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [show a = 2 * (a / 2) + a % 2 by omega]
  generalize a / 2 = b
  have hg : (2 * b + a % 2) ^ 2 = 4 * (b ^ 2 + b * (a % 2)) + (a % 2)^2 := by ring
  rw [hg]
  have hm : a % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 2 <;> omega

private theorem sum_sq_mod_four (k : ℕ) (f : Fin k → ℕ) :
    (∑ i, (f i) ^ 2) % 4 = (∑ i, f i % 2) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Nat.add_mod, Nat.add_mod (f 0 % 2)]
    rw [sq_mod_four, ih]
    have : f 0 % 2 < 4 := by omega
    rw [Nat.mod_eq_of_lt this]

private theorem represents_scale_up {n k : ℕ} (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n)) : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun i => 2 * f i, ?_⟩
  simp only [mul_pow]
  norm_num
  rw [← Finset.mul_sum, hf]

private theorem represents_scale_down {n k : ℕ} (hk : k < 4) (h : (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = (4*n))) :
    (∃ f : Fin k → ℕ, ∑ i, (f i)^2 = n) := by
  obtain ⟨f, hf⟩ := h
  have hle : (∑ i, f i % 2) ≤ k := by
    calc
      (∑ i, f i % 2) ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun _ _ => by omega
      _ = k := by simp
  have hz : (∑ i, f i % 2) % 4 = 0 := by
    rw [← sum_sq_mod_four, hf]
    omega
  have hzero : (∑ i, f i % 2) = 0 := by omega
  have heven (i : Fin k) : f i % 2 = 0 := by
    have hterm := Finset.single_le_sum (f := fun i => f i % 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  refine ⟨fun i => f i / 2, ?_⟩
  have hsum : (∑ i, (f i) ^ 2) = 4 * ∑ i, (f i / 2) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hdiv : f i = 2 * (f i / 2) := by have := heven i; omega
    nth_rw 1 [hdiv]
    ring
  rw [hsum] at hf
  change (∑ i, (f i / 2) ^ 2) = n
  omega

private theorem c_four_mul (n : ℕ) : c (4*n) = c n := by
  refine le_antisymm (c_le (represents_scale_up (represents_c n))) ?_

  by_cases h : c (4*n) < 4
  · exact c_le (represents_scale_down h (represents_c (4*n)))
  · exact (c_le_four n).trans (by omega)

private theorem c_four_pow_mul (j n : ℕ) : c (4^j*n) = c n := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, c_four_mul, ih]

private theorem c_class_unbounded {n : ℕ} (hn : 0 < n) (L : ℕ) :
    ∃ l : ℕ, L < l ∧ c l = c n := by
  refine ⟨4^(L+1)*n, ?_, c_four_pow_mul _ _⟩
  have hp : L+1 ≤ 4^(L+1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have hm : 4^(L+1) ≤ 4^(L+1)*n := Nat.le_mul_of_pos_right _ hn
  omega

private theorem seq_next_mem (s k : ℕ) :
    seq s k < seq s (k+1) ∧ c (seq s (k+1)) = c (k+2) := by
  rw [seq]
  exact @Nat.sInf_mem {l : ℕ | seq s k < l ∧ c l = c (k+2)}
    (c_class_unbounded (by omega) (seq s k))

private theorem seq_next_min {s k l : ℕ} (h : seq s k < l) (hc : c l = c (k+2)) :
    seq s (k+1) ≤ l := by
  rw [seq]
  exact @Nat.sInf_le {l : ℕ | seq s k < l ∧ c l = c (k+2)} l ⟨h, hc⟩

private theorem seq_strictMono (s : ℕ) : StrictMono (seq s) :=
  strictMono_nat_of_lt_succ fun k => (seq_next_mem s k).1

private theorem seq_seed_mono (k : ℕ) : Monotone fun s => seq s k := by
  induction k with
  | zero => intro a b hab; exact hab
  | succ k ih =>
    intro a b hab
    obtain ⟨hlt, hc⟩ := seq_next_mem b k
    exact seq_next_min ((ih hab).trans_lt hlt) hc

private theorem seq_eq_of_eq_later {a b k j : ℕ} (h : seq a k = seq b k) (hkj : k ≤ j) :
    seq a j = seq b j := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [seq, seq, ih]

/-- The greedy walk is dominated by every scaled embedding, since scaling
    the outputs by a power of four preserves every color. -/
private theorem follow {s t l : ℕ} (htl : t ≤ l) (f : ℕ → ℕ) (a : ℕ)
    (hstart : seq s t ≤ 4^a * f t)
    (hf : ∀ j, t ≤ j → j < l → f j < f (j+1) ∧ c (f (j+1)) = c (j+2)) :
    seq s l ≤ 4^a * f l := by
  have hh : ∀ i, t ≤ i → i ≤ l → seq s i ≤ 4^a * f i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact hstart
    | succ i hi ih =>
      intro hil
      obtain ⟨hinc, hc⟩ := hf i hi (by omega)
      apply seq_next_min
      · exact (ih (by omega)).trans_lt (Nat.mul_lt_mul_of_pos_left hinc (by positivity))
      · exact (c_four_pow_mul _ _).trans hc
  exact hh l htl le_rfl

/-- H1 permits descent one power of four at a time, even from an
    arbitrarily high initial scale. -/
private theorem descend (h : H1) (s a : ℕ) :
    ∀ t, seq s t ≤ 4^a * (4*(t+1)) → ∃ l, seq s l ≤ 4*(l+1) := by
  induction a with
  | zero => exact fun t ht => ⟨t, by simpa using ht⟩
  | succ a ih =>
    intro t ht
    obtain ⟨l, hl, f, h₀, h₁, hf⟩ := h t
    have hstart : seq s t ≤ 4^a * f t := calc
      seq s t ≤ 4^(a+1) * (4*(t+1)) := ht
      _ = 4^a * (16*(t+1)) := by rw [pow_succ]; ring
      _ ≤ 4^a * f t := Nat.mul_le_mul_left _ h₀
    exact ih l ((follow hl.le f a hstart hf).trans (Nat.mul_le_mul_left _ h₁))

private theorem base_upper (t : ℕ) : seq 4 t ≤ 4*(t+1) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact seq_next_min (by omega) (c_four_mul (t+2))

end

/-- A seed above the higher line at time t produces witnesses for
    both hypotheses as soon as it meets the base. -/
theorem necessary (h : type_of% @OMA.S_oeis_a159629.main) : H1 ∧ H2 := by
  have common : ∀ t : ℕ, ∃ l > t, ∃ f : ℕ → ℕ, 16*(t+1) ≤ f t ∧
      f l = seq 4 l ∧
      ∀ j, t ≤ j → j < l → f j < f (j+1) ∧ c (f (j+1)) = c (j+2) := by
    intro t
    let m := 16*(t+1)
    obtain ⟨N, hN⟩ := h m (by dsimp [m]; omega)
    refine ⟨N+t+1, by omega, seq (m^2), ?_, ?_, fun j _ _ => seq_next_mem _ j⟩
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans
        ((seq_strictMono (m^2)).monotone (Nat.zero_le t))
    · exact hN (N+t+1+1) (by omega)
  constructor
  · intro t
    obtain ⟨l, hl, f, h₀, h₁, hf⟩ := common t
    exact ⟨l, hl, f, h₀, h₁.le.trans (base_upper l), hf⟩
  · intro t
    obtain ⟨l, hl, f, h₀, h₁, hf⟩ := common t
    exact ⟨l, hl, f, by omega, h₁.le, hf⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159629.main := by
  intro h₁ h₂ m hm
  have hinit : seq (m^2) 0 ≤ 4^(m^2) * (4*(0+1)) := by
    have hp : m^2 < 4^(m^2) := Nat.lt_pow_self (by decide)
    change m^2 ≤ 4^(m^2) * 4
    omega
  obtain ⟨t, ht⟩ := descend h₁ (m^2) (m^2) 0 hinit
  obtain ⟨l, hl, f, h₀, h₁', hf⟩ := h₂ t
  have hs : seq (m^2) t ≤ 4^0 * f t := by simpa using ht.trans h₀
  have he : seq (m^2) l ≤ f l := by simpa using follow hl.le f 0 hs hf
  have hlow : seq 4 l ≤ seq (m^2) l :=
    seq_seed_mono l (show 4 ≤ m^2 by nlinarith)
  exact ⟨l, fun n hn => seq_eq_of_eq_later ((he.trans h₁').antisymm hlow) (by omega)⟩

end OMA.R_oeis_a159629_R1
