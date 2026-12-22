import OMAReductions.R_Erdos322_erdos_322_R3

open Erdos322

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R3.H2 := by
  classical
  intro k m N hk
  set S : Finset (Fin (m + 1) → Fin k → Fin (2 * N + 1)) :=
    Finset.univ.filter (fun a => (∀ j i, 0 < (a j i : ℕ)) ∧
      (∑ i, (a 0 i : ℕ) ^ k) ∈ Finset.Ioc N (2 * N) ∧
      ∀ j, (∑ i, (a j i : ℕ) ^ k) = ∑ i, (a 0 i : ℕ) ^ k)
  have hpart : S.card = ∑ n ∈ Finset.Ioc N (2 * N),
      (S.filter (fun a => (∑ i, (a 0 i : ℕ) ^ k) = n)).card :=
    Finset.card_eq_sum_card_fiberwise (fun a ha => (Finset.mem_filter.mp ha).2.2.1)
  rw [hpart]
  refine Finset.sum_le_sum fun n _ => ?_
  set F := S.filter (fun a => (∑ i, (a 0 i : ℕ) ^ k) = n)
  set R : Finset (Fin k → Fin (n + 1)) :=
    Finset.univ.filter (fun b => (∀ i, 0 < (b i : ℕ)) ∧ ∑ i, (b i : ℕ) ^ k = n)
  have hRcard : R.card = representationCount k n := rfl
  have hle_n : ∀ a ∈ F, ∀ j i, (a j i : ℕ) < n + 1 := by
    intro a ha j i
    have haS := (Finset.mem_filter.mp ha).1
    have hsum0 : (∑ i', (a 0 i' : ℕ) ^ k) = n := (Finset.mem_filter.mp ha).2
    have hcond := (Finset.mem_filter.mp haS).2
    have hsumj : (∑ i', (a j i' : ℕ) ^ k) = n := (hcond.2.2 j).trans hsum0
    have hpow : (a j i : ℕ) ≤ (a j i : ℕ) ^ k := Nat.le_self_pow (by omega) _
    have hterm : (a j i : ℕ) ^ k ≤ ∑ i', (a j i' : ℕ) ^ k :=
      Finset.single_le_sum (f := fun i' => (a j i' : ℕ) ^ k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let toTuple : {a // a ∈ F} → (Fin (m + 1) → {b // b ∈ R}) :=
    fun ⟨a, ha⟩ j =>
      ⟨fun i => ⟨(a j i : ℕ), hle_n a ha j i⟩, by
        have haS := (Finset.mem_filter.mp ha).1
        have hsum0 : (∑ i', (a 0 i' : ℕ) ^ k) = n := (Finset.mem_filter.mp ha).2
        have hcond := (Finset.mem_filter.mp haS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i
          exact hcond.1 j i
        · exact (hcond.2.2 j).trans hsum0⟩
  have hinj : Function.Injective toTuple := by
    rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
    apply Subtype.ext
    funext j i
    have h1 := congrArg Fin.val (congrFun (congrArg Subtype.val (congrFun heq j)) i)
    exact Fin.ext (by simpa [toTuple] using h1)
  have hcard_le := Fintype.card_le_of_injective toTuple hinj
  simpa [Fintype.card_coe, hRcard] using hcard_le
