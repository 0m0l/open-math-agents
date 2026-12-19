import OMAReductions.R_oeis_a128280_R1

/-!
# A128280: recovering even values from coverage of the odd values

For a cutoff L, inspect the first 2L + 1 terms, including a(0). The first
hypothesis asks for arbitrarily large cutoffs at which at most sqrt(L) of
the first L positive odd numbers are still missing. The second is a
sequence-independent estimate on the number of primes among their even
translates. The prime number theorem gives more than enough for this estimate.

If an even m is omitted, each occurrence of an eligible predecessor forces
a distinct successor below m. All such predecessors therefore occur in a
finite prefix. At a good cutoff, deleting this prefix and the missing odd
values cannot exhaust the available primes.

Credit: @IbanaMukyuu
-/

namespace OMA.R_oeis_a128280_R1_H1_R1

open OMA.S_oeis_a128280

def H1 : Prop :=
  ∀ B : ℕ, ∃ L ≥ B,
    ((Finset.range L).filter (fun j => 2 * j + 1 ∉ pre (2 * L))).card ≤ Nat.sqrt L

def H2 : Prop :=
  ∀ m : ℕ, Even m → ∀ T : ℕ, ∃ B : ℕ, ∀ L ≥ B,
    Nat.sqrt L + T < ((Finset.range L).filter (fun j => (2 * j + 1 + m).Prime)).card

lemma eventual_lower_bound (b : ℕ) : ∃ N, ∀ n ≥ N, b ≤ a n := by
  induction b with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j, a j = b
    · obtain ⟨j, hj⟩ := h
      refine ⟨max N (j + 1), ?_⟩
      intro n hn
      have lower := hN n (by omega)
      have ne : a n ≠ b := fun eq =>
        (by omega : n ≠ j) (OMA.R_oeis_a128280_R1.a_injective (eq.trans hj.symm))
      omega
    · refine ⟨N, ?_⟩
      intro n hn
      have lower := hN n hn
      have ne : a n ≠ b := fun eq => h ⟨n, eq⟩
      omega

lemma mem_prefix {x n : ℕ} (hx : x ∈ pre n) : ∃ i ≤ n, a i = x := by
  induction n with
  | zero =>
    have h : x = 0 := by simpa [pre] using hx
    exact ⟨0, le_rfl, OMA.R_oeis_a128280_R1.a_zero.trans h.symm⟩
  | succ n ih =>
    have step : pre (n + 1) = pre n ++ [a (n + 1)] := by
      rw [OMA.R_oeis_a128280_R1.a_succ_eq]
      rfl
    rw [step, List.mem_append, List.mem_singleton] at hx
    rcases hx with old | last
    · obtain ⟨i, hi, eq⟩ := ih old
      exact ⟨i, by omega, eq⟩
    · exact ⟨n + 1, le_rfl, last.symm⟩

lemma odd_index_of_even_value {m i : ℕ} (hm : 2 < m) (he : Even m) (eq : a i = m) :
    ∃ k : ℕ, a (2 * k + 1) = m := by
  have z := OMA.R_oeis_a128280_R1.a_zero
  by_cases hi : i % 2 = 1
  · exact ⟨i / 2, by rwa [show 2 * (i / 2) + 1 = i by omega]⟩
  · by_cases hzero : i = 0
    · subst i
      omega
    · let k := (i - 2) / 2
      have e : 2 * k + 2 = i := by dsimp [k]; omega
      obtain ⟨s, hs⟩ := (OMA.R_oeis_a128280_R1.a_parity_alt k).2
      rw [e, eq] at hs
      obtain ⟨t, ht⟩ := he
      omega

theorem main : H1 → H2 → OMA.R_oeis_a128280_R1.H1 := by
  intro coverage prime_count m hm he
  by_contra absent
  have missing : ∀ i, a i ≠ m := fun i eq => absent (odd_index_of_even_value hm he eq)
  obtain ⟨N, hN⟩ := eventual_lower_bound (m + 1)
  let T := ((Finset.range N).image a).sup id + 1
  obtain ⟨B, hB⟩ := prime_count m he T
  obtain ⟨L, hL, few⟩ := coverage B
  let candidates := (Finset.range L).filter (fun j => (2 * j + 1 + m).Prime)
  let gaps := (Finset.range L).filter (fun j => 2 * j + 1 ∉ pre (2 * L))
  have cover : candidates ⊆ Finset.range T ∪ gaps := by
    intro j hj
    obtain ⟨jl, hp⟩ := Finset.mem_filter.mp hj
    by_cases present : 2 * j + 1 ∈ pre (2 * L)
    · obtain ⟨i, _, eq⟩ := mem_prefix present
      have habs : m ∉ pre i := by
        intro h
        obtain ⟨u, _, hu⟩ := mem_prefix h
        exact missing u hu
      have upper : a (i + 1) ≤ m := by
        rw [OMA.R_oeis_a128280_R1.a_succ_eq]
        exact Nat.sInf_le ⟨habs, by simpa [eq] using hp⟩
      have early : i < N := by
        by_contra! late
        have lower := hN (i + 1) (by omega)
        omega
      have mem : a i ∈ (Finset.range N).image a :=
        Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr early, rfl⟩
      have bound : a i ≤ ((Finset.range N).image a).sup id := Finset.le_sup (f := id) mem
      apply Finset.mem_union_left
      apply Finset.mem_range.mpr
      dsimp [T]
      omega
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨jl, present⟩)
  have cap := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at cap
  have many : Nat.sqrt L + T < candidates.card := hB L hL
  have small : gaps.card ≤ Nat.sqrt L := few
  omega

end OMA.R_oeis_a128280_R1_H1_R1
