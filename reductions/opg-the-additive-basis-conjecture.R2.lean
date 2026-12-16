import OMAStatements.S_opg_the_additive_basis_conjecture

namespace OMA.R_opg_the_additive_basis_conjecture_R2

open scoped BigOperators

/-- Prime `p = 3` case in dimension `n ≥ 3`: there is a uniform constant `c` such that the
multiset union of any `c` bases of `(ZMod 3)^n` (`n ≥ 3`) is an additive basis. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ), 3 ≤ n →
    ∀ (b : Fin c → Module.Basis (Fin n) (ZMod 3) (Fin n → ZMod 3)) (v : Fin n → ZMod 3),
      ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v

/-- Odd primes `p ≥ 5` in dimension `n ≥ 3`: for every prime `p ≥ 5` there is a uniform constant
`c` such that the multiset union of any `c` bases of `(ZMod p)^n` (`n ≥ 3`) is an additive basis. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ c : ℕ, ∀ (n : ℕ), 3 ≤ n →
    ∀ (b : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p),
      ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v

section

private lemma additive_basis_mono {p n c₁ c₂ : ℕ} (hle : c₁ ≤ c₂)
    (h : ∀ (b : Fin c₁ → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p),
      ∃ S : Finset (Fin c₁ × Fin n), ∑ x ∈ S, b x.1 x.2 = v) :
    ∀ (b : Fin c₂ → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p),
      ∃ S : Finset (Fin c₂ × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  classical
  intro b v
  rcases h (fun i => b (Fin.castLE hle i)) v with ⟨S, hS⟩
  let emb : Fin c₁ × Fin n ↪ Fin c₂ × Fin n :=
    ⟨fun x => (Fin.castLE hle x.1, x.2), by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.castLE_injective hle heq.1) heq.2⟩
  refine ⟨S.map emb, ?_⟩
  rw [Finset.sum_map]
  exact hS

/-- Unconditional resolution of `p = 2` for all dimensions `n` with `c = 1`. -/
private lemma additive_basis_two :
    ∃ c : ℕ, ∀ (n : ℕ)
      (b : Fin c → Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2)) (v : Fin n → ZMod 2),
      ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  classical
  refine ⟨1, fun n b v => ?_⟩
  let S : Finset (Fin 1 × Fin n) :=
    Finset.univ.filter (fun x : Fin 1 × Fin n => (b 0).repr v x.2 = 1)
  refine ⟨S, ?_⟩
  have hsum_repr : ∑ j : Fin n, ((b 0).repr v j) • b 0 j = v := (b 0).sum_repr v
  let emb : Fin n ↪ Fin 1 × Fin n :=
    ⟨fun j => (0, j), fun _ _ h => (Prod.mk.inj h).2⟩
  have hS_eq : ∑ x ∈ S, b x.1 x.2 =
      ∑ j : Fin n, if (b 0).repr v j = 1 then b 0 j else 0 := by
    have h1 : S = (Finset.univ.filter (fun j : Fin n => (b 0).repr v j = 1)).map emb := by
      ext ⟨i, j⟩
      fin_cases i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨a, ha, heq⟩
        have haj : a = j := congrArg Prod.snd heq
        rwa [← haj]
    rw [h1, Finset.sum_map, Finset.sum_filter]
    rfl
  rw [hS_eq, ← hsum_repr]
  refine Finset.sum_congr rfl ?_
  intro j _
  have h01 : (b 0).repr v j = 0 ∨ (b 0).repr v j = 1 := by
    have hval : ((b 0).repr v j).val < 2 := ((b 0).repr v j).val_lt
    by_cases hv0 : ((b 0).repr v j).val = 0
    · left; exact (ZMod.val_eq_zero _).mp hv0
    · have hv1 : ((b 0).repr v j).val = 1 := by omega
      right
      simpa [hv1] using (ZMod.natCast_zmod_val ((b 0).repr v j)).symm
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Orbit-growth step: for any prime `p`, nonempty proper subset `A ⊂ (ZMod p)^n`, and basis `B`,
some basis vector `B j` translates an element of `A` outside `A`. -/
private lemma exists_escape_of_basis {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (hne : A.Nonempty) (hproper : A ≠ Finset.univ)
    (B : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) :
    ∃ j : Fin n, ∃ x ∈ A, x + B j ∉ A := by
  classical
  by_contra hall
  push Not at hall
  have hnsmul : ∀ (j : Fin n) (k : ℕ) (x : Fin n → ZMod p), x ∈ A → x + k • B j ∈ A := by
    intro j k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have h1 : x + k • B j ∈ A := ih x hx
      have h2 : (x + k • B j) + B j ∈ A := hall j _ h1
      rw [succ_nsmul, ← add_assoc]
      exact h2
  have hzsmul : ∀ (j : Fin n) (r : ZMod p) (x : Fin n → ZMod p), x ∈ A → x + r • B j ∈ A := by
    intro j r x hx
    have h1 := hnsmul j r.val x hx
    have hcast : (r.val : ZMod p) = r := ZMod.natCast_zmod_val r
    have hsmul : r.val • B j = r • B j := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), hcast]
    rwa [hsmul] at h1
  have hsum_add : ∀ (I : Finset (Fin n)) (f : Fin n → ZMod p) (x : Fin n → ZMod p),
      x ∈ A → x + ∑ j ∈ I, f j • B j ∈ A := by
    intro I
    induction I using Finset.induction_on with
    | empty => intro f x hx; simpa using hx
    | insert a s ha ih =>
      intro f x hx
      rw [Finset.sum_insert ha, ← add_assoc]
      exact ih f (x + f a • B a) (hzsmul a (f a) x hx)
  rcases hne with ⟨x₀, hx₀⟩
  apply hproper
  ext y
  simp only [Finset.mem_univ, iff_true]
  have hy := hsum_add Finset.univ (fun j => B.repr (y - x₀) j) x₀ hx₀
  rw [B.sum_repr (y - x₀), add_sub_cancel] at hy
  exact hy

/-- General finite-dimension additive basis theorem: for every prime `p` and dimension `n`,
any `p^n - 1` bases of `(ZMod p)^n` unconditionally form an additive basis. -/
private lemma additive_basis_of_pow_pred {p n : ℕ} (hp : p.Prime) :
    ∀ (b : Fin (p ^ n - 1) → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p))
      (v : Fin n → ZMod p),
      ∃ S : Finset (Fin (p ^ n - 1) × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  intro b v
  have hpos : 0 < p ^ n := Nat.pos_of_ne_zero (pow_ne_zero n hp.ne_zero)
  have hcard_univ : Fintype.card (Fin n → ZMod p) = p ^ n := by
    simp [ZMod.card]
  -- By induction on `k ≤ p^n - 1`, the set of subset sums of the first `k` bases has card ≥ k + 1.
  have hgrow : ∀ k : ℕ, k ≤ p ^ n - 1 →
      ∃ A : Finset (Fin n → ZMod p),
        k + 1 ≤ A.card ∧
        ∀ w ∈ A, ∃ S : Finset (Fin (p ^ n - 1) × Fin n),
          (∀ x ∈ S, x.1.1 < k) ∧ ∑ x ∈ S, b x.1 x.2 = w := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{0}, by simp, ?_⟩
      intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨A, hAcard, hArep⟩
      by_cases hfull : A = Finset.univ
      · refine ⟨A, ?_, ?_⟩
        · rw [hfull, Finset.card_univ, hcard_univ]; omega
        · intro w hw
          rcases hArep w hw with ⟨S, hSlt, hSsum⟩
          exact ⟨S, fun x hx => Nat.lt_succ_of_lt (hSlt x hx), hSsum⟩
      · have hne : A.Nonempty := Finset.card_pos.mp (by omega)
        let idx : Fin (p ^ n - 1) := ⟨k, by omega⟩
        rcases exists_escape_of_basis A hne hfull (b idx) with ⟨j, x, hxA, hnotA⟩
        refine ⟨insert (x + b idx j) A, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hnotA]
          omega
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwA
          · rcases hArep x hxA with ⟨S, hSlt, hSsum⟩
            have hnotS : (idx, j) ∉ S := by
              intro hmem
              have := hSlt (idx, j) hmem
              dsimp [idx] at this
              omega
            refine ⟨insert (idx, j) S, ?_, ?_⟩
            · intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hyS
              · dsimp [idx]; omega
              · exact Nat.lt_succ_of_lt (hSlt y hyS)
            · rw [Finset.sum_insert hnotS, hSsum, add_comm]
          · rcases hArep w hwA with ⟨S, hSlt, hSsum⟩
            exact ⟨S, fun y hy => Nat.lt_succ_of_lt (hSlt y hy), hSsum⟩
  rcases hgrow (p ^ n - 1) le_rfl with ⟨A, hAcard, hArep⟩
  have hAfull : A = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : A.card ≤ Fintype.card (Fin n → ZMod p) := Finset.card_le_univ A
    omega
  have hvA : v ∈ A := by rw [hAfull]; exact Finset.mem_univ v
  rcases hArep v hvA with ⟨S, _, hSsum⟩
  exact ⟨S, hSsum⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_additive_basis_conjecture.main := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    exact additive_basis_two
  · by_cases hp3 : p = 3
    · subst hp3
      rcases h1 with ⟨c₁, hc₁⟩
      refine ⟨max c₁ (3 ^ 2 - 1), fun n b v => ?_⟩
      by_cases hn : 3 ≤ n
      · exact additive_basis_mono (le_max_left c₁ _) (hc₁ n hn) b v
      · have hle : 3 ^ n - 1 ≤ max c₁ (3 ^ 2 - 1) := by
          have hpow : 3 ^ n ≤ 3 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
          exact le_trans (Nat.sub_le_sub_right hpow 1) (le_max_right _ _)
        exact additive_basis_mono hle (additive_basis_of_pow_pred hp) b v
    · have hp5 : 5 ≤ p := by
        have hge2 := hp.two_le
        have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      rcases h2 p hp hp5 with ⟨c₂, hc₂⟩
      refine ⟨max c₂ (p ^ 2 - 1), fun n b v => ?_⟩
      by_cases hn : 3 ≤ n
      · exact additive_basis_mono (le_max_left c₂ _) (hc₂ n hn) b v
      · have hle : p ^ n - 1 ≤ max c₂ (p ^ 2 - 1) := by
          have hpow : p ^ n ≤ p ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
          exact le_trans (Nat.sub_le_sub_right hpow 1) (le_max_right _ _)
        exact additive_basis_mono hle (additive_basis_of_pow_pred hp) b v

end OMA.R_opg_the_additive_basis_conjecture_R2
