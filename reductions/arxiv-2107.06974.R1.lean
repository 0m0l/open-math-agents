import OMAStatements.S_arxiv_2107_06974

/-!
Dudek, Grytczuk and Ruciński, arXiv:2107.06974, Conjecture 4.1.
Use finite counting for the upper bound. For the lower bound it suffices
to work at the integer scales n = C * m^(2*r-1), with target length m^r.
-/

namespace OMA.R_arxiv_2107_06974_R1

open OMA.S_arxiv_2107_06974 Filter Asymptotics

/-- Count ordered choices of row sets and independent row orders. -/
def H1 : Prop :=
  ∀ r n k : ℕ, 2 ≤ r → (∀ π : Equiv.Perm (Fin n), HasTuplet π r k) →
    k.factorial ^ (r-1) ≤ n.choose k ^ r

/-- The counting inequality gives an explicit upper bound. -/
def H2 : Prop :=
  ∀ r n k : ℕ, 2 ≤ r → k.factorial ^ (r-1) ≤ n.choose k ^ r →
    (k : ℝ) ≤ Real.exp 1 * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))

/-- Restrict to an initial segment and replace its values by their ranks. -/
def H3 : Prop :=
  ∀ r m n k : ℕ, m ≤ n → (∀ π : Equiv.Perm (Fin m), HasTuplet π r k) →
    ∀ π : Equiv.Perm (Fin n), HasTuplet π r k

/-- Remaining combinatorial construction at integer scales. -/
def H4 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    ∀ π : Equiv.Perm (Fin (C * m ^ (2*r-1))), HasTuplet π r (m ^ r)

private theorem bounded (r n : ℕ) :
    BddAbove {k : ℕ | k ≤ n ∧ ∀ π : Equiv.Perm (Fin n), HasTuplet π r k} :=
  ⟨n, fun _ h => h.1⟩

private theorem scale (C d n : ℕ) (hc : 0 < C) (hd : 0 < d) (hn : C ≤ n) :
    ∃ m : ℕ, 0 < m ∧ C * m ^ d ≤ n ∧ n ≤ C * (2*m)^d := by
  let S := {m : ℕ | C * m ^ d ≤ n}
  have one : 1 ∈ S := by simpa [S] using hn
  have b : BddAbove S := by
    refine ⟨n, fun m hm => ?_⟩
    exact (Nat.le_self_pow hd.ne' m).trans ((Nat.le_mul_of_pos_left _ hc).trans hm)
  let m := sSup S
  have h : 1 ≤ m := le_csSup b one
  refine ⟨m, h, Nat.sSup_mem ⟨1,one⟩ b, ?_⟩
  by_contra! hlt
  have bad : 2*m ≤ m := le_csSup b (show 2*m ∈ S from hlt.le)
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2107_06974.main := by
  intro count estimate liftRows construct r hr
  constructor
  · apply IsBigO.of_bound (Real.exp 1)
    filter_upwards with n
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have zero : ∀ π : Equiv.Perm (Fin n), HasTuplet π r 0 := by
      intro π
      exact ⟨fun _ i => i.elim0, fun _ i => i.elim0, fun u => u.2.elim0,
        fun _ _ i => i.elim0⟩
    have h := Nat.sSup_mem (s := {k : ℕ | k ≤ n ∧ ∀ π : Equiv.Perm (Fin n), HasTuplet π r k})
      ⟨0, Nat.zero_le n, zero⟩ (bounded r n)
    exact estimate _ _ _ hr (count _ _ _ hr h.2)
  · obtain ⟨C,hC,good⟩ := construct r hr
    let d := 2*r-1
    have hd : 0 < d := by unfold d; omega
    let a : ℝ := (r : ℝ) / d
    have ad : (d : ℝ) = 2 * (r : ℝ) - 1 := by
      unfold d
      rw [Nat.cast_sub (by omega : 1 ≤ 2*r)]
      push_cast
      <;> rfl
    apply IsBigO.of_bound (((C : ℝ) * 2^d)^a)
    filter_upwards [eventually_ge_atTop C] with n hn
    obtain ⟨m,hm,lo,hi⟩ := scale C d n hC hd hn
    have mk : m ^ r ≤ n :=
      (Nat.pow_le_pow_right hm (show r ≤ d by unfold d; omega)).trans
        ((Nat.le_mul_of_pos_left _ hC).trans lo)
    have g : m ^ r ≤ guaranteedLength r n :=
      le_csSup (bounded r n) ⟨mk, liftRows r _ n _ lo (good m hm)⟩
    rw [← ad, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have ha : (d : ℝ) * a = r := mul_div_cancel₀ _ (by positivity)
    have h : (n : ℝ) ≤ C * 2^d * (m : ℝ)^d := by
      rw [mul_assoc, ← mul_pow]
      exact_mod_cast hi
    calc
      (n : ℝ)^a ≤ ((C : ℝ) * 2^d * (m : ℝ)^d)^a :=
        Real.rpow_le_rpow (by positivity) h (by unfold a; positivity)
      _ = ((C : ℝ) * 2^d)^a * (m : ℝ)^r := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul (by positivity), ha, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast g) (by positivity)

end OMA.R_arxiv_2107_06974_R1
