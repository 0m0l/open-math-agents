import OMAStatements.S_mo_515601

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_515601_R1

open OMA.S_mo_515601 (InG d)
open scoped BigOperators

/-- A fixed-width suffix can be handled when the remaining prefix has no sevens. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ f : ℕ → ℝ, InG f ∧
    ∀ n : ℕ, 7 ∉ Nat.digits 10 (n / 10^k) → f n = (d n : ℝ)

/-- For some positive suffix width, solve the case of a seven above that suffix,
including recognition of that case by a function in the class. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ g e : ℕ → ℝ, InG g ∧ InG e ∧
    (∀ n : ℕ, e n = if 7 ∈ Nat.digits 10 (n / 10^k) then 1 else 0) ∧
    (∀ n : ℕ, 7 ∈ Nat.digits 10 (n / 10^k) → g n = (d n : ℝ))

theorem inG_sub {f g : ℕ → ℝ} (hf : InG f) (hg : InG g) :
    InG (fun n => f n - g n) := by
  simpa only [sub_eq_add_neg] using InG.add hf (InG.neg hg)

private theorem inG_quotient (b : ℕ) (hb : 0 < b) :
    InG (fun n : ℕ => ((n / b : ℕ) : ℝ)) := by
  have h : InG (fun n : ℕ => (⌊(n : ℝ) / (b : ℝ)⌋ : ℝ)) := by
    simpa only [div_eq_mul_inv] using
      (InG.floor (InG.mul InG.id (InG.const ((b : ℝ)⁻¹))))
  convert h using 1
  funext n
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he : (b : ℝ) * (↑(n / b) : ℝ) + ↑(n % b) = n := by
    exact_mod_cast Nat.div_add_mod n b
  have hr : (↑(n % b) : ℝ) < b := by exact_mod_cast Nat.mod_lt n hb
  have hn : (0 : ℝ) ≤ (↑(n % b) : ℝ) := Nat.cast_nonneg _
  have hf : ⌊(n : ℝ) / (b : ℝ)⌋ = (↑(n / b) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · apply (le_div_iff₀ hb').2
      rw [mul_comm]
      linarith
    · apply (div_lt_iff₀ hb').2
      rw [add_mul, one_mul, mul_comm (↑(n / b) : ℝ)]
      linarith
  rw [hf, Int.cast_natCast]

private theorem inG_remainder (b : ℕ) (hb : 0 < b) :
    InG (fun n : ℕ => ((n % b : ℕ) : ℝ)) := by
  have h := inG_sub InG.id (InG.mul (InG.const (b : ℝ)) (inG_quotient b hb))
  convert h using 1
  funext n
  have he : (b : ℝ) * (↑(n / b) : ℝ) + ↑(n % b) = n := by
    exact_mod_cast Nat.div_add_mod n b
  linarith

/-- Floor of a positive reciprocal detects equality to a specified residue. -/
private theorem inG_residue_indicator (b : ℕ) (hb : 0 < b) (j : ℕ) :
    InG (fun n : ℕ => if n % b = j then (1 : ℝ) else 0) := by
  let u : ℕ → ℝ := fun n => (↑(n % b) : ℝ) - j
  have hu : InG u := inG_sub (inG_remainder b hb) (InG.const (j : ℝ))
  have hp (n : ℕ) : 0 < 1 + u n * u n := by nlinarith [sq_nonneg (u n)]
  have h := InG.floor (InG.inv (InG.add (InG.const 1) (InG.mul hu hu))
    (fun n => (hp n).ne'))
  convert h using 1
  funext n
  change (if n % b = j then (1 : ℝ) else 0) = (⌊1 / (1 + u n * u n)⌋ : ℝ)
  by_cases hn : n % b = j
  · simp [u, hn]
  · have hne : u n ≠ 0 := by
      intro hz
      apply hn
      have hc := sub_eq_zero.mp hz
      exact_mod_cast hc
    have hlt : 1 / (1 + u n * u n) < 1 := by
      apply (div_lt_iff₀ (hp n)).2
      nlinarith [sq_pos_of_ne_zero hne]
    have hf : ⌊1 / (1 + u n * u n)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg zero_le_one (hp n).le, hlt⟩
    rw [if_neg hn, hf, Int.cast_zero]

private theorem inG_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (ha : ∀ i ∈ s, InG (a i)) : InG (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InG.const 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      InG.add (ha i (Finset.mem_insert_self i s))
        (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

private theorem inG_lookup (b : ℕ) (hb : 0 < b) (a : ℕ → ℝ) :
    InG (fun n => a (n % b)) := by
  have h := inG_sum (Finset.range b)
    (fun j n => if n % b = j then a j else 0) (by
      intro j _
      simpa only [mul_ite, mul_one, mul_zero] using
        InG.mul (InG.const (a j)) (inG_residue_indicator b hb j))
  convert h using 1
  funext n
  symm
  rw [Finset.sum_eq_single (n % b)]
  · simp
  · intro j _ hj
    exact if_neg hj.symm
  · intro hr
    exact (hr (Finset.mem_range.mpr (Nat.mod_lt n hb))).elim

private theorem filter_padding (l : List ℕ) (j : ℕ) :
    ((l ++ List.replicate j 0).filter (fun x => x ≠ 7)) =
      l.filter (fun x => x ≠ 7) ++ List.replicate j 0 := by
  simp [List.filter_append]

/-- `Nat.digits` is little-endian: the padded suffix comes first. -/
private theorem suffix_formula (k n : ℕ) (h : 7 ∉ Nat.digits 10 (n / 10^k)) :
    d n = 10 ^ (((Nat.digitsAppend 10 k (n % 10^k)).filter
      (fun x => x ≠ 7)).length) * (n / 10^k) + d (n % 10^k) := by
  let q := n / 10^k
  let r := n % 10^k
  change 7 ∉ Nat.digits 10 q at h
  change d n = 10 ^ (((Nat.digitsAppend 10 k r).filter
    (fun x => x ≠ 7)).length) * q + d r
  have hn : 10^k * q + r = n := Nat.div_add_mod n (10^k)
  have hr : r < 10^k := Nat.mod_lt n (by positivity)
  by_cases hq : q = 0
  · simp only [hq, mul_zero, zero_add] at hn ⊢
    rw [hn]
  have hlen : (Nat.digits 10 r).length + (k - (Nat.digits 10 r).length) = k := by
    simpa only [Nat.digitsAppend, List.length_append, List.length_replicate] using
      Nat.length_digitsAppend (by decide : 1 < 10) k hr
  have hsplit : Nat.digits 10 n = Nat.digitsAppend 10 k r ++ Nat.digits 10 q := by
    have hh := Nat.digits_append_zeroes_append_digits (b := 10)
      (k := k - (Nat.digits 10 r).length) (n := r) (m := q)
      (by decide) (Nat.pos_of_ne_zero hq)
    have hh' : Nat.digits 10 (r + 10^k * q) =
        Nat.digitsAppend 10 k r ++ Nat.digits 10 q := by
      simpa [Nat.digitsAppend, List.append_assoc, hlen, Nat.add_comm, Nat.mul_comm] using hh.symm
    rwa [Nat.add_comm r, hn] at hh'
  have hfilter : (Nat.digits 10 q).filter (fun x => x ≠ 7) = Nat.digits 10 q := by
    apply List.filter_eq_self.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    rintro rfl
    exact h hx
  unfold d
  rw [hsplit, List.filter_append, hfilter, Nat.ofDigits_append, Nat.ofDigits_digits]
  have hp : Nat.ofDigits 10 ((Nat.digitsAppend 10 k r).filter (fun x => x ≠ 7)) =
      Nat.ofDigits 10 ((Nat.digits 10 r).filter (fun x => x ≠ 7)) := by
    unfold Nat.digitsAppend
    rw [filter_padding, Nat.ofDigits_append_replicate_zero]
  rw [hp, Nat.add_comm]

/-- The bounded-suffix special case, with two finite periodic lookups. -/
theorem boundedSuffix : H1 := by
  intro k
  let b : ℕ := 10^k
  have hb : 0 < b := by dsimp [b]; positivity
  let a : ℕ → ℝ := fun r => ((10 : ℕ) ^
    (((Nat.digitsAppend 10 k r).filter (fun x => x ≠ 7)).length) : ℕ)
  refine ⟨fun n => a (n % b) * (↑(n / b) : ℝ) + (d (n % b) : ℝ),
    InG.add (InG.mul (inG_lookup b hb a) (inG_quotient b hb))
      (inG_lookup b hb (fun r => (d r : ℝ))), ?_⟩
  intro n hn
  have he := suffix_formula k n hn
  dsimp [a, b]
  exact_mod_cast he.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_515601.main := by
  intro h1 h2
  obtain ⟨k, _, g, e, hg, he, heval, hgval⟩ := h2
  obtain ⟨f, hf, hfval⟩ := h1 k
  have h := InG.add (InG.mul (inG_sub (InG.const 1) he) hf) (InG.mul he hg)
  change InG (fun n => (d n : ℝ))
  convert h using 1
  funext n
  by_cases hn : 7 ∈ Nat.digits 10 (n / 10^k)
  · simp [heval n, hn, hgval n hn]
  · simp [heval n, hn, hfval n hn]

end OMA.R_mo_515601_R1
