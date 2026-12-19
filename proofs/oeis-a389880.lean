import OMAStatements.S_oeis_a389880

/-!
A smaller counterexample to Zhi-Wei Sun’s conjecture, building on the
divisor-gap and matching argument of the first disproof in PR #103986.
At order 143 the possible partners of 57 selected odd numbers occupy just
56 columns, apart from the edge from 3 to 2. Thus both a permutation and
its inverse must use that directed edge, repeating the product 6.
-/

open OMA.S_oeis_a389880 Finset

private def low (m j : ℕ) := ∑ d ∈ range (j+1), if d ∣ m then d else 0

private lemma covered {m j : ℕ} (h : Practical m) (hj : j ≤ m) : j ≤ low m j := by
  have hm := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self m h.1.ne')
  obtain ⟨s, hs, he⟩ := h.2 j (hj.trans hm)
  have sub : s ⊆ range (j+1) := by
    intro d hd
    have := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    exact mem_range.mpr (by change d ≤ ∑ i ∈ s, i at this; omega)
  calc
    j = ∑ d ∈ s, (if d ∣ m then d else 0) := he.symm.trans
      (sum_congr rfl fun d hd => (if_pos (Nat.dvd_of_mem_divisors (hs hd))).symm)
    _ ≤ low m j := sum_le_sum_of_subset sub

private abbrev label (i : Fin 143) := i.val + 1

private def source (u : ℕ) : Bool :=
  u > 1 && u % 2 == 1 && (u % 3 != 0 || (u/3).gcd 30030 == 1)

private def target (v : ℕ) : Bool := v % 2 == 0 && (v/2).gcd 30030 != 1

private def gap (u v : ℕ) := if v % 2 = 1 then 2 else if 3 ∣ u then 13 else 4

set_option maxRecDepth 8192 in
private lemma certificate : ∀ i j : Fin 143,
    source (label i) → ¬target (label j) → ¬(i = 2 ∧ j = 1) →
    let m := label i * label j
    let g := gap (label i) (label j)
    g ≤ m ∧ low m g < g := by decide +kernel

private lemma forced (σ : Equiv.Perm (Fin 143))
    (hp : ∀ i, Practical (label i * label (σ i))) : σ 2 = 1 := by
  by_contra h
  let S := univ.filter fun i : Fin 143 => source (label i)
  let T := univ.filter fun i : Fin 143 => target (label i)
  have maps : ∀ i ∈ S, σ i ∈ T := by
    intro i hi
    simp only [S, T, mem_filter, mem_univ, true_and] at hi ⊢
    by_contra ht
    obtain ⟨hle, hlt⟩ := certificate i (σ i) hi ht (by rintro ⟨rfl, he⟩; exact h he)
    exact (Nat.not_lt_of_ge (covered (hp i) hle)) hlt
  have card := card_le_card_of_injOn σ maps σ.injective.injOn
  have hs : S.card = 57 := by decide +kernel
  have ht : T.card = 56 := by decide +kernel
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389880.main) := by
  intro h
  obtain ⟨σ, _, hp, distinct⟩ := h 143 (by decide) (by decide) (by decide) (by decide)
  have h3 := forced σ hp
  have hi := forced σ.symm (fun i => by simpa [Nat.mul_comm] using hp (σ.symm i))
  have h2 : σ 1 = 2 := by rw [← hi, σ.apply_symm_apply]
  have eq : (1 : Fin 143) = 2 := distinct (show label 1 * label (σ 1) = label 2 * label (σ 2) by rw [h2, h3]; decide)
  exact (by decide : (1 : Fin 143) ≠ 2) eq
