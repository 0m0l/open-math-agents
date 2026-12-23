import OMAStatements.S_oeis_a130012

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a130012_R1

/-- The finite range handled by exact minimum certificates. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n < 107 → OMA.S_oeis_a130012.a n ≤ OMA.S_oeis_a130012.a (n + 1)

/-- Construct an n-term cube sum whose base does not exceed the first integer
whose cube reaches the next cardinality lower bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 107 ≤ n →
    ∃ (k : ℕ) (S : Finset ℕ), 0 < k ∧ S.card = n ∧ 0 ∉ S ∧
      (∑ x ∈ S, x ^ 3) = k ^ 3 ∧ (k - 1) ^ 3 < ∑ i ∈ Finset.range (n + 1), (i + 1) ^ 3

section

private lemma least_distinct_cubes {n : ℕ} (S : Finset ℕ) (hcard : S.card = n)
    (hzero : 0 ∉ S) : (∑ i ∈ Finset.range n, (i + 1) ^ 3) ≤ ∑ x ∈ S, x ^ 3 := by
  let e := S.orderEmbOfFin hcard
  have hindex (j : ℕ) (hj : j < n) : j + 1 ≤ e ⟨j, hj⟩ := by
    induction j with
    | zero =>
      have hm : e ⟨0, hj⟩ ∈ S := S.orderEmbOfFin_mem hcard _
      by_contra! h
      have hzero' : e ⟨0, hj⟩ = 0 := by omega
      exact hzero (hzero' ▸ hm)
    | succ j ih =>
      have hprev : j < n := by omega
      have hi : (⟨j, hprev⟩ : Fin n) < ⟨j + 1, hj⟩ := by simp
      have hlt := e.strictMono hi
      have hbound := ih hprev
      omega
  calc
    (∑ i ∈ Finset.range n, (i + 1) ^ 3) =
        ∑ i : Fin n, (i.val + 1) ^ 3 := (Fin.sum_univ_eq_sum_range (fun i => (i + 1) ^ 3) _).symm
    _ ≤ ∑ i : Fin n, (e i) ^ 3 := by
      exact Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hindex i.val i.isLt) 3)
    _ = ∑ x ∈ S, x ^ 3 := by
      have hmap : Finset.univ.map e.toEmbedding = S := S.map_orderEmbOfFin_univ hcard
      rw [← hmap, Finset.sum_map]
      rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a130012.main := by
  intro hfinite hconstruction n hn
  by_cases hnsmall : n < 107
  · exact hfinite n (by omega) hnsmall
  · obtain ⟨k, S, hk, hS, hSzero, hsum, hsmall⟩ := hconstruction n (by omega)
    obtain ⟨l, T, hl, hT, hTzero, hTsum, _⟩ := hconstruction (n + 1) (by omega)
    have hkmin : OMA.S_oeis_a130012.a n ≤ k :=
      Nat.sInf_le ⟨hk, S, hS, hSzero, hsum⟩
    have hnonempty :
        {m : ℕ | 0 < m ∧ ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
          (∑ x ∈ U, x ^ 3) = m ^ 3}.Nonempty :=
      ⟨l, hl, T, hT, hTzero, hTsum⟩
    have hnext := Nat.sInf_mem hnonempty
    change 0 < OMA.S_oeis_a130012.a (n + 1) ∧
      ∃ U : Finset ℕ, U.card = n + 1 ∧ 0 ∉ U ∧
        (∑ x ∈ U, x ^ 3) = (OMA.S_oeis_a130012.a (n + 1)) ^ 3 at hnext
    obtain ⟨_, U, hU, hUzero, hUsum⟩ := hnext
    have hlower := least_distinct_cubes U hU hUzero
    rw [hUsum] at hlower
    refine hkmin.trans ?_
    by_contra! h
    have hpow : (OMA.S_oeis_a130012.a (n + 1)) ^ 3 ≤ (k - 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    exact (not_lt_of_ge hpow) (hsmall.trans_le hlower)

end

end OMA.R_oeis_a130012_R1
