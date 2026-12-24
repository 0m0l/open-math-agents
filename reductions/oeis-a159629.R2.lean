import OMAStatements.S_oeis_a159629

-- Rightmost matches in the word A002828.
-- Scaling and greedy lemmas adapted from @anywheredoor.
-- uses note #863398
-- uses note #863399
-- uses note #863400

namespace OMA.R_oeis_a159629_R2

open OMA.S_oeis_a159629

/-- No infinite list of rightmost matches in the outer strip.
    With n = k+1, g k matches input n+1. -/
def H1 : Prop :=
  ¬ ∃ T : ℕ, ∃ g : ℕ → ℕ, ∀ k ≥ T,
    4*(k+1) < g k ∧ g k ≤ 16*(k+1) ∧
    c (g k) = c (k+2) ∧ g k < g (k+1) ∧
    ∀ x, g k < x → x < g (k+1) → c x ≠ c (k+2)

/-- No infinite list starting above 4 and entering the inner strip. -/
def H2 : Prop :=
  ¬ ∃ g : ℕ → ℕ, 4 < g 0 ∧ (∃ T, g T ≤ 4*(T+1)) ∧
    ∀ k, c (g k) = c (k+2) ∧ g k < g (k+1) ∧
    ∀ x, g k < x → x < g (k+1) → c x ≠ c (k+2)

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

private theorem base_upper (t : ℕ) : seq 4 t ≤ 4*(t+1) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact seq_next_min (by omega) (c_four_mul (t+2))

end

/-- A rightmost embedding is a threshold. A walk below it stays strictly
    below, and a walk at or above it stays at or above. -/
theorem separates {g : ℕ → ℕ} {T : ℕ} (hT : seq 4 T < g T)
    (hg : ∀ k ≥ T, c (g k) = c (k+2) ∧ g k < g (k+1) ∧
      ∀ x, g k < x → x < g (k+1) → c x ≠ c (k+2)) :
    ¬ (type_of% @OMA.S_oeis_a159629.main) := by
  intro h
  let m := g T + 3
  have hhigh : g T ≤ seq (m^2) T := calc
    g T ≤ m := by dsimp [m]; omega
    _ ≤ m^2 := Nat.le_self_pow (by decide) _
    _ ≤ seq (m^2) T := (seq_strictMono _).monotone (Nat.zero_le T)
  have sep : ∀ k ≥ T, seq 4 k < g k ∧ g k ≤ seq (m^2) k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hT, hhigh⟩
    | succ k hk ih =>
      obtain ⟨hc, hinc, hlast⟩ := hg k hk
      refine ⟨(seq_next_min ih.1 hc).trans_lt hinc, ?_⟩
      obtain ⟨hstep, hcolor⟩ := seq_next_mem (m^2) k
      by_contra! hsmall
      exact hlast _ (ih.2.trans_lt hstep) hsmall hcolor
  obtain ⟨N, hN⟩ := h m (by dsimp [m]; omega)
  obtain ⟨h₁, h₂⟩ := sep (N+T) (by omega)
  exact (ne_of_gt (h₁.trans_le h₂)) (hN (N+T+1) (by omega))

theorem necessary (h : type_of% @OMA.S_oeis_a159629.main) : H1 ∧ H2 := by
  constructor
  · rintro ⟨T, g, hg⟩
    exact separates ((base_upper T).trans_lt (hg T le_rfl).1)
      (fun k hk => (hg k hk).2.2) h
  · rintro ⟨g, h₀, _, hg⟩
    exact separates (T := 0) h₀ (fun k _ => hg k) h

/-- Crossing either scaled line from below is impossible. -/
theorem stays_below (g : ℕ → ℕ) (a T : ℕ)
    (hT : g T ≤ 4^a*(T+1))
    (hlast : ∀ k ≥ T, ∀ x, g k < x → x < g (k+1) → c x ≠ c (k+2)) :
    ∀ k ≥ T, g k ≤ 4^a*(k+1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hT
  | succ k hk ih =>
    by_contra! hbig
    have hh : 4^a*(k+1) < 4^a*(k+2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    exact hlast k hk _ (ih.trans_lt hh) hbig (c_four_pow_mul _ _)

/-- Take the pointwise maximum of all increasing embeddings eventually
    equal to the base. A never-meeting walk bounds each maximum. Pasting
    a scaled initial segment shows the maxima must enter the 16n strip. -/
theorem envelope {s : ℕ} (hne : ∀ k, seq 4 k < seq s k) :
    ∃ g : ℕ → ℕ, 4 < g 0 ∧ (∃ T, g T ≤ 16*(T+1)) ∧
      ∀ k, c (g k) = c (k+2) ∧ g k < g (k+1) ∧
      ∀ x, g k < x → x < g (k+1) → c x ≠ c (k+2) := by
  classical
  let P (f : ℕ → ℕ) : Prop :=
    (∀ k, f k < f (k+1) ∧ c (f (k+1)) = c (k+2)) ∧
    ∃ t, ∀ l ≥ t, f l = seq 4 l
  have base : P (seq 4) := ⟨seq_next_mem 4, 0, fun _ _ => rfl⟩
  have bound : ∀ f, P f → ∀ k, f k < seq s k := by
    rintro f ⟨hf, t, he⟩ k
    by_contra! hl
    have hle : ∀ l ≥ k, seq s l ≤ f l := by
      intro l hkl
      induction l, hkl using Nat.le_induction with
      | base => exact hl
      | succ l _ ih => exact seq_next_min (ih.trans_lt (hf l).1) (hf l).2
    have ht := hle (k+t) (by omega)
    rw [he _ (by omega)] at ht
    exact (not_le_of_gt (hne _)) ht
  let S (k : ℕ) : Set ℕ := {x | ∃ f, P f ∧ f (k+1) = x}
  have hb (k : ℕ) : BddAbove (S k) := by
    refine ⟨seq s (k+1), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact (bound f hf _).le
  let g (k : ℕ) := sSup (S k)
  have attain (k : ℕ) : ∃ f, P f ∧ f (k+1) = g k :=
    Nat.sSup_mem (s := S k) ⟨_, seq 4, base, rfl⟩ (hb k)
  have upper (f : ℕ → ℕ) (hf : P f) (k : ℕ) : f (k+1) ≤ g k :=
    le_csSup (hb k) ⟨f, hf, rfl⟩
  have h₀ : 4 < g 0 := ((seq_next_mem 4 0).1).trans_le (upper _ base 0)
  refine ⟨g, h₀, ?_, ?_⟩
  · by_contra! high
    obtain ⟨f, hf, hf₁⟩ := attain 0
    obtain ⟨t, ht⟩ := hf.2
    let T := t+1
    obtain ⟨e, he, heT⟩ := attain T
    let p (i : ℕ) := if i ≤ T then 4*f i else e i
    have hp : P p := by
      constructor
      · intro i
        rcases lt_trichotomy i T with hi | rfl | hi
        · simp only [p, if_pos (by omega : i ≤ T), if_pos (by omega : i+1 ≤ T)]
          exact ⟨Nat.mul_lt_mul_of_pos_left (hf.1 i).1 (by decide),
            (c_four_mul _).trans (hf.1 i).2⟩
        · simp only [p, if_pos le_rfl, if_neg (by omega : ¬ T+1 ≤ T)]
          refine ⟨?_, (he.1 T).2⟩
          rw [ht T (by dsimp [T]; omega), heT]
          have := base_upper T
          have := high T
          omega
        · simpa only [p, if_neg (by omega : ¬ i ≤ T), if_neg (by omega : ¬ i+1 ≤ T)]
            using he.1 i
      · obtain ⟨u, hu⟩ := he.2
        refine ⟨u+T+1, fun l hl => ?_⟩
        simpa only [p, if_neg (by omega : ¬ l ≤ T)] using hu l (by omega)
    have hh := upper p hp 0
    change p 1 ≤ g 0 at hh
    change f 1 = g 0 at hf₁
    simp only [p, if_pos (by dsimp [T]; omega : 1 ≤ T), hf₁] at hh
    omega
  · intro k
    obtain ⟨f, hf, hf₁⟩ := attain k
    refine ⟨hf₁ ▸ (hf.1 k).2, ?_, ?_⟩
    · rw [← hf₁]
      exact ((hf.1 (k+1)).1).trans_le (upper _ hf (k+1))
    · intro x hx hy hc
      obtain ⟨e, he, he₂⟩ := attain (k+1)
      let p (i : ℕ) := if i = k+1 then x else e i
      have hp : P p := by
        constructor
        · intro i
          by_cases h : i = k
          · subst i
            simp only [p, if_neg (by omega : k ≠ k+1), if_pos rfl]
            exact ⟨((he.1 k).1.trans_le (upper e he k)).trans hx, hc⟩
          by_cases h' : i = k+1
          · subst i
            simp only [p, if_neg (by omega : k+1+1 ≠ k+1), if_pos rfl]
            exact ⟨he₂.symm ▸ hy, (he.1 (k+1)).2⟩
          simpa only [p, if_neg h', if_neg (by omega : i+1 ≠ k+1)] using he.1 i
        · obtain ⟨u, hu⟩ := he.2
          refine ⟨u+k+2, fun l hl => ?_⟩
          simpa only [p, if_neg (by omega : l ≠ k+1)] using hu l (by omega)
      have hh := upper p hp k
      simp only [p, if_pos rfl] at hh
      exact (not_le_of_gt hx) hh

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159629.main := by
  intro h₁ h₂ m hm
  by_cases h : ∃ k, seq (m^2) k = seq 4 k
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, fun n hn => seq_eq_of_eq_later hk (by omega)⟩
  exfalso
  have hh (k : ℕ) : seq 4 k < seq (m^2) k := by
    have hle := seq_seed_mono k (show 4 ≤ m^2 by nlinarith)
    exact lt_of_le_of_ne hle (fun he => h ⟨k, he.symm⟩)
  obtain ⟨g, h₀, ⟨T, hT⟩, hg⟩ := envelope hh
  by_cases lo : ∃ t, g t ≤ 4*(t+1)
  · exact h₂ ⟨g, h₀, lo, hg⟩
  push Not at lo
  have hu := stays_below g 2 T hT (fun k _ => (hg k).2.2)
  exact h₁ ⟨T, g, fun k hk => ⟨lo k, hu k hk, hg k⟩⟩

end OMA.R_oeis_a159629_R2
