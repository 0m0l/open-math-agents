import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1

/-!
Embedding an extremal progression-free subset of `[1, N]` into `ZMod p` for a prime
`p > 2N` (Bertrand). Residues of `[1, N]` are distinct, and a progression `a + i d` in `ZMod p`
whose terms are residues of `x_i ∈ [1, N]` has integer second differences
`x_{i+2} - 2 x_{i+1} + x_i` divisible by `p` and of absolute value `< 2N < p`, hence zero: the
`x_i` form an integer progression with nonzero difference, which (read in the right direction)
is forbidden in the extremal set. `contains_progression` is the lemma of the merged reduction
`Erdos142.erdos_142.variants.lower.R48.H1.R1`.
-/

namespace OMA.GK4E142B

theorem contains_progression {k b d : ℕ} {S : Finset ℕ} (hk : 3 ≤ k) (hd : 0 < d)
    (hmem : ∀ i < k, b + i * d ∈ S) : ¬ (S : Set ℕ).IsAPOfLengthFree k := by
  intro hfree
  let f : ℕ → ℕ := fun i ↦ b + i * d
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let P := (Finset.range k).image f
  have hcard : P.card = k := by
    simp [P, Finset.card_image_of_injective _ hf]
  have hsub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨b, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ ↦ (n : ℕ∞)) hcard
    · ext x
      simp [P, f]
  have hkle : (k : ℕ∞) ≤ 1 := hfree _ hsub hap
  have hkle' : k ≤ 1 := by exact_mod_cast hkle
  omega

theorem exists_extremal (k N : ℕ) :
    (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k N) ∨ Set.IsAPOfLengthFree.maxCard k N = 0 := by
  classical
  let s : Set ℕ := {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N),
    ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x}
  have hdef : Set.IsAPOfLengthFree.maxCard k N = sSup s := rfl
  rw [hdef]
  by_cases hne : s.Nonempty
  · left
    have hbdd : BddAbove s := by
      refine ⟨N, ?_⟩
      rintro _ ⟨S, hS, _, rfl⟩
      exact (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
    obtain ⟨S, hS, hf, hc⟩ := Nat.sSup_mem hne hbdd
    exact ⟨S, hS, hf, hc⟩
  · right
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

theorem embed {k N p : ℕ} [NeZero p] (hk : 3 ≤ k) (hp : 2 * N < p) :
    ∃ E : Finset (ZMod p), E.card = Erdos142.r k N ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  classical
  rcases exists_extremal k N with ⟨S, hS, hfree, hcard⟩ | h0
  swap
  · refine ⟨∅, by rw [Finset.card_empty]; exact h0.symm, ?_⟩
    rintro ⟨a, d, _, hall⟩
    exact Finset.notMem_empty _ (hall 0 (by omega))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy h
    have h' : (x : ZMod p) = (y : ZMod p) := h
    have hx' := (Finset.mem_Icc.mp (hS hx)).2
    have hy' := (Finset.mem_Icc.mp (hS hy)).2
    have hv := congrArg ZMod.val h'
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
    exact hcard
  rintro ⟨a, d, hd, hall⟩
  have hex : ∀ i, ∃ x : ℕ, i < k → x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hall i hi)
      exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose x hx using hex
  have hyb : ∀ i < k, (1 : ℤ) ≤ x i ∧ (x i : ℤ) ≤ N := by
    intro i hi
    have h := Finset.mem_Icc.mp (hS (hx i hi).1)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hpz : (2 * N : ℤ) < p := by exact_mod_cast hp
  have hsecond : ∀ i, i + 2 < k →
      (x (i + 1 + 1) : ℤ) - 2 * x (i + 1) + x i = 0 := by
    intro i hi
    have hz : (((x (i + 1 + 1) : ℤ) - 2 * x (i + 1) + x i : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [(hx (i + 1 + 1) (by omega)).2, (hx (i + 1) (by omega)).2, (hx i (by omega)).2]
      push_cast
      ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨c, hc⟩ := hz
    have b2 := hyb (i + 1 + 1) (by omega)
    have b1 := hyb (i + 1) (by omega)
    have b0 := hyb i (by omega)
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · have hm : (p : ℤ) * c ≤ (p : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith
    · rw [hc, hc0, mul_zero]
    · have hm : (p : ℤ) * 1 ≤ (p : ℤ) * c :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith
  have hpair : ∀ j, j + 1 < k → (x j : ℤ) = x 0 + (j : ℤ) * ((x 1 : ℤ) - x 0) ∧
      (x (j + 1) : ℤ) = x 0 + ((j : ℤ) + 1) * ((x 1 : ℤ) - x 0) := by
    intro j
    induction j with
    | zero => intro _; constructor <;> simp
    | succ j ih =>
      intro hj
      obtain ⟨e0, e1⟩ := ih (by omega)
      refine ⟨by push_cast; linear_combination e1, ?_⟩
      have h2 := hsecond j (by omega)
      push_cast
      linear_combination h2 + 2 * e1 - e0
  have hlin : ∀ i, i < k → (x i : ℤ) = x 0 + (i : ℤ) * ((x 1 : ℤ) - x 0) := by
    intro i hi
    rcases i with _ | j
    · simp
    · have := (hpair j (by omega)).2
      push_cast
      linear_combination this
  have hD : (x 1 : ℤ) ≠ x 0 := by
    intro h
    have e : x 1 = x 0 := by exact_mod_cast h
    have h1 := (hx 1 (by omega)).2
    have h0 := (hx 0 (by omega)).2
    rw [e, h0] at h1
    apply hd
    push_cast at h1
    simpa using h1.symm
  rcases lt_or_gt_of_ne hD with hlt | hgt
  · -- decreasing: read the progression backwards from `x (k - 1)`
    have hle : x 1 ≤ x 0 := by exact_mod_cast hlt.le
    refine contains_progression (k := k) (b := x (k - 1)) (d := x 0 - x 1) hk
      (by have : x 1 < x 0 := by exact_mod_cast hlt
          omega) ?_ hfree
    intro i hi
    have e : ((x (k - 1) + i * (x 0 - x 1) : ℕ) : ℤ) = x (k - 1 - i) := by
      have h1 := hlin (k - 1) (by omega)
      have h2 := hlin (k - 1 - i) (by omega)
      have hc : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by
        rw [Nat.cast_sub (by omega)]
      rw [hc] at h2
      push_cast [Nat.cast_sub hle]
      rw [h1, h2]
      ring
    have e' : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by exact_mod_cast e
    rw [e']
    exact (hx (k - 1 - i) (by omega)).1
  · have hle : x 0 ≤ x 1 := by exact_mod_cast hgt.le
    refine contains_progression (k := k) (b := x 0) (d := x 1 - x 0) hk
      (by have : x 0 < x 1 := by exact_mod_cast hgt
          omega) ?_ hfree
    intro i hi
    have e : ((x 0 + i * (x 1 - x 0) : ℕ) : ℤ) = x i := by
      push_cast [Nat.cast_sub hle]
      rw [hlin i hi]
    have e' : x 0 + i * (x 1 - x 0) = x i := by exact_mod_cast e
    rw [e']
    exact (hx i hi).1

end OMA.GK4E142B

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R3_H3_R1.H1 := by
  intro k m hk
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * 4 ^ (2 ^ m)) (by positivity)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨p, hp, hlt, by omega, OMA.GK4E142B.embed (by omega) hlt⟩
