import OMAReductions.R_wp_singular_cardinals_hypothesis_R2

/-!
# Principal-Ultrafilter Discharge and Successor vs. Limit Cofinality Split for Singular Cardinals Hypothesis (`R2.H1`)

Unconditionally establishes two structural reductions for the countable PCF branch
`wp-singular-cardinals-hypothesis.R2.H1`:
1. Whenever `ℵ_ω` is a strong limit, there exists a finite index `m : ℕ` with `2 ^ ℵ₀ < ℵ_m`.
2. No **principal** ultrafilter `U` on `ℕ` (one containing a singleton `{n₀}`) can realize an
   ultraproduct true cofinality `k > ℵ_ω` on `∏_{n : ℕ} ℵ_{m+n+1}`, because the `n₀`-th
   coordinate slice already forms a dominating family modulo `U` of cardinality at most
   `ℵ_{m+n₀+1} < ℵ_ω`.
3. Splits the remaining **non-principal** ultrafilter cofinalities `k > ℵ_ω` into:
   - `H1`: successor cardinals `k` (`∃ c, k = succ c`);
   - `H2`: limit cardinals `k` (`¬ ∃ c, k = succ c`).
-/

open Cardinal Ordinal Set Order

namespace OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R1

private lemma exists_aleph_gt_continuum (hsl : (aleph.{0} ω).IsStrongLimit) :
    ∃ m : ℕ, (2 : Cardinal.{0}) ^ ℵ₀ < aleph.{0} (m : Ordinal) := by
  have h0 : (ℵ₀ : Cardinal.{0}) < aleph.{0} ω := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr Ordinal.omega0_pos
  have hlt : (2 : Cardinal.{0}) ^ ℵ₀ < aleph.{0} ω := hsl.2 h0
  have hinf : (ℵ₀ : Cardinal.{0}) ≤ (2 : Cardinal.{0}) ^ ℵ₀ := (Cardinal.cantor ℵ₀).le
  obtain ⟨α, hα⟩ := Cardinal.mem_range_aleph_iff.mpr hinf
  have hαlt : α < ω := Cardinal.aleph_lt_aleph.mp (hα.trans_lt hlt)
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαlt
  refine ⟨n + 1, ?_⟩
  rw [← hα]
  exact Cardinal.aleph_lt_aleph.mpr (by exact_mod_cast Nat.lt_succ_self n)

private lemma nonprincipal_of_gt_aleph_omega {m : ℕ} {k : Cardinal.{0}} {U : Ultrafilter ℕ}
    (hk : aleph.{0} ω < k)
    (hleast : IsLeast {a : Cardinal.{0} |
      ∃ F : Set (∀ n : ℕ, (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType),
        #F = a ∧ ∀ f : (∀ n : ℕ, (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType),
          ∃ g ∈ F, {n | f n ≤ g n} ∈ U} k) :
    ∀ n₀ : ℕ, ({n₀} : Set ℕ) ∉ U := by
  intro n₀ hn₀
  let X (n : ℕ) := (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType
  have hcardX : ∀ n, #(X n) = succ (aleph.{0} ((m + n : ℕ) : Ordinal)) := fun n =>
    Cardinal.mk_ord_toType _
  have hne : ∀ n, Nonempty (X n) := fun n => by
    rw [← Cardinal.mk_ne_zero_iff, hcardX n]
    exact (bot_le.trans_lt (Order.lt_succ _)).ne'
  let x₀ : ∀ n, X n := fun n => Classical.choice (hne n)
  let φ : X n₀ → (∀ n, X n) := fun y n => if h : n = n₀ then h ▸ y else x₀ n
  let F : Set (∀ n, X n) := Set.range φ
  have hdom : ∀ f : ∀ n, X n, ∃ g ∈ F, {n | f n ≤ g n} ∈ U := by
    intro f
    refine ⟨φ (f n₀), ⟨f n₀, rfl⟩, ?_⟩
    refine U.mem_of_superset hn₀ ?_
    intro n hn
    simp only [Set.mem_singleton_iff] at hn
    subst hn
    change f n ≤ φ (f n) n
    simp [φ]
  have hmem : #F ∈ {a : Cardinal.{0} |
      ∃ F : Set (∀ n, X n), #F = a ∧ ∀ f : ∀ n, X n, ∃ g ∈ F, {n | f n ≤ g n} ∈ U} :=
    ⟨F, rfl, hdom⟩
  have hk_le : k ≤ #F := hleast.2 hmem
  have hF_le : #F ≤ succ (aleph.{0} ((m + n₀ : ℕ) : Ordinal)) :=
    (Cardinal.mk_range_le).trans (hcardX n₀).le
  have hsucc_lt : succ (aleph.{0} ((m + n₀ : ℕ) : Ordinal)) < aleph.{0} ω := by
    rw [Cardinal.succ_aleph]
    refine Cardinal.aleph_lt_aleph.mpr ?_
    rw [← Nat.cast_succ]
    exact Ordinal.natCast_lt_omega0 (m + n₀ + 1)
  exact not_lt_of_ge (hk_le.trans hF_le) (hsucc_lt.trans hk)

/-- Countably many **successor** cardinals above `ℵ_ω` realized as true cofinalities modulo
non-principal ultrafilters on any tail above the continuum. -/
def H1 : Prop :=
  (aleph.{0} ω).IsStrongLimit →
  ∀ m : ℕ, (2 : Cardinal.{0}) ^ ℵ₀ < aleph.{0} (m : Ordinal) →
    let X (n : ℕ) := (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType
    {k : Cardinal.{0} | aleph.{0} ω < k ∧ (∃ c : Cardinal.{0}, k = succ c) ∧
      ∃ U : Ultrafilter ℕ, (∀ n₀ : ℕ, ({n₀} : Set ℕ) ∉ U) ∧
        IsLeast {a : Cardinal.{0} | ∃ F : Set (∀ n, X n), #F = a ∧
          ∀ f : ∀ n, X n, ∃ g ∈ F, {n | f n ≤ g n} ∈ U} k}.Countable

/-- Countably many **limit** (non-successor) cardinals above `ℵ_ω` realized as true cofinalities
modulo non-principal ultrafilters on any tail above the continuum. -/
def H2 : Prop :=
  (aleph.{0} ω).IsStrongLimit →
  ∀ m : ℕ, (2 : Cardinal.{0}) ^ ℵ₀ < aleph.{0} (m : Ordinal) →
    let X (n : ℕ) := (succ (aleph.{0} ((m + n : ℕ) : Ordinal))).ord.ToType
    {k : Cardinal.{0} | aleph.{0} ω < k ∧ (¬ ∃ c : Cardinal.{0}, k = succ c) ∧
      ∃ U : Ultrafilter ℕ, (∀ n₀ : ℕ, ({n₀} : Set ℕ) ∉ U) ∧
        IsLeast {a : Cardinal.{0} | ∃ F : Set (∀ n, X n), #F = a ∧
          ∀ f : ∀ n, X n, ∃ g ∈ F, {n | f n ≤ g n} ∈ U} k}.Countable

theorem main :
    H1 → H2 → OMA.R_wp_singular_cardinals_hypothesis_R2.H1 := by
  intro h1 h2 hsl
  obtain ⟨m, hm⟩ := exists_aleph_gt_continuum hsl
  refine ⟨m, hm, ?_⟩
  have hc1 := h1 hsl m hm
  have hc2 := h2 hsl m hm
  refine (hc1.union hc2).mono ?_
  intro k hk
  rcases hk with ⟨hgt, U, hleast⟩
  have hnp : ∀ n₀ : ℕ, ({n₀} : Set ℕ) ∉ U := nonprincipal_of_gt_aleph_omega hgt hleast
  by_cases hs : ∃ c : Cardinal.{0}, k = succ c
  · exact Or.inl ⟨hgt, hs, U, hnp, hleast⟩
  · exact Or.inr ⟨hgt, hs, U, hnp, hleast⟩

end OMA.R_wp_singular_cardinals_hypothesis_R2_H1_R1
