import FormalConjectures.ErdosProblems.«30»

-- Reduction Erdos30.erdos_30.variants.O_one.R7 of Erdős Problem 30 — O one
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The proved case inside this file: Ruzsa's Sidon set modulo `p(p-1)` (lemma
`RuzsaGap.gap_lemma`, copied verbatim from the team's compiled `ruzsa_gap_disproof` file)
gives `h((p-1)p) ≥ p - 1` for every prime `p`. Together with the monotonicity of `h`, this
proves the lower bound `h(m²) ≥ m - O(1)` for every `m` that has a prime in `[m-d, m]`.

Remaining steps:
* `H1`: the lower bound `h(m²) ≥ m - K` only for the `m` with no prime in `[m-d, m]`,
  for some `d` and `K` of the prover's choice;
* `H2`: the upper bound `h(t²) ≤ t + k` only at perfect squares.
The theorem `main` interpolates between consecutive squares.
-/

namespace RuzsaGap

open Filter

lemma coprime_pred_self (p : ℕ) (hp : 1 ≤ p) : Nat.Coprime (p - 1) p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp

/-- Two Ruzsa points in a window of length `p(p-1)` that agree mod `p` are equal. -/
lemma eq_of_cast_eq {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g = p - 1)
    {x u L : ℕ} (hx : (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1)))
    (hu : (u : ZMod p) = (g : ZMod p) ^ (u % (p - 1))) (heq : (x : ZMod p) = u)
    (hxL : L ≤ x) (hxL' : x < L + (p - 1) * p) (huL : L ≤ u) (huL' : u < L + (p - 1) * p) :
    x = u := by
  have h1 : (g : ZMod p) ^ (x % (p - 1)) = (g : ZMod p) ^ (u % (p - 1)) := by
    rw [← hx, ← hu, heq]
  have h2 : g ^ (x % (p - 1)) = g ^ (u % (p - 1)) := Units.ext (by simpa using h1)
  have h3 := (pow_inj_mod).mp h2
  rw [hg, Nat.mod_mod, Nat.mod_mod] at h3
  have h4 : x % p = u % p := (ZMod.natCast_eq_natCast_iff' x u p).mp heq
  have h5 : x ≡ u [MOD (p - 1) * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (coprime_pred_self p hp.one_lt.le)).mp ⟨h3, h4⟩
  rcases le_total x u with hxu | hux
  · have hd := (Nat.modEq_iff_dvd' hxu).mp h5
    have : u - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd := (Nat.modEq_iff_dvd' hux).mp h5.symm
    have : x - u = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

/-- The Sidon property of Ruzsa points inside a window of length `p(p-1)`. -/
lemma sidon_core {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) (L : ℕ)
    {x y u w : ℕ}
    (hx : (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1)))
    (hy : (y : ZMod p) = (g : ZMod p) ^ (y % (p - 1)))
    (hu : (u : ZMod p) = (g : ZMod p) ^ (u % (p - 1)))
    (hw : (w : ZMod p) = (g : ZMod p) ^ (w % (p - 1)))
    (hxL : L ≤ x) (hxL' : x < L + (p - 1) * p) (_hyL : L ≤ y) (_hyL' : y < L + (p - 1) * p)
    (huL : L ≤ u) (huL' : u < L + (p - 1) * p) (hwL : L ≤ w) (hwL' : w < L + (p - 1) * p)
    (hsum : x + y = u + w) : x = u ∧ y = w ∨ x = w ∧ y = u := by
  have := Fact.mk hp
  have hmod : (x % (p - 1) + y % (p - 1)) % (p - 1) = (u % (p - 1) + w % (p - 1)) % (p - 1) := by
    rw [← Nat.add_mod, ← Nat.add_mod, hsum]
  have hprod : (x : ZMod p) * y = u * w := by
    rw [hx, hy, hu, hw, ← pow_add, ← pow_add]
    have : g ^ (x % (p - 1) + y % (p - 1)) = g ^ (u % (p - 1) + w % (p - 1)) := by
      rw [pow_inj_mod, hg, hmod]
    have := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) this
    simpa using this
  have hsumZ : (x : ZMod p) + y = u + w := by exact_mod_cast congrArg (fun n : ℕ => (n : ZMod p)) hsum
  have hzero : ((x : ZMod p) - u) * ((x : ZMod p) - w) = 0 := by
    have hY : (y : ZMod p) = u + w - x := by rw [← hsumZ]; ring
    rw [hY] at hprod
    linear_combination -hprod
  rcases mul_eq_zero.mp hzero with h | h
  · have hxu := eq_of_cast_eq hp g hg hx hu (sub_eq_zero.mp h) hxL hxL' huL huL'
    left; exact ⟨hxu, by omega⟩
  · have hxw := eq_of_cast_eq hp g hg hx hw (sub_eq_zero.mp h) hxL hxL' hwL hwL'
    right; exact ⟨hxw, by omega⟩

/-- A Sidon subset of `Finset.Icc 1 N` has at most `Erdos30.h N` elements. -/
lemma le_h_of_fits {N : ℕ} {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 N)
    (hsid : IsSidon (A : Set ℕ)) : A.card ≤ Erdos30.h N := by
  unfold Erdos30.h Finset.maxSidonSubsetCard
  refine Finset.le_sup (f := Finset.card) ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hsid⟩

/-- Every block `[a, a + (p-1)p)` contains a Ruzsa point with `x mod (p-1) = k`. -/
lemma exists_point {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (a k : ℕ) (hk : k < p - 1) :
    ∃ x, a ≤ x ∧ x < a + (p - 1) * p ∧ x % (p - 1) = k ∧
      (x : ZMod p) = (g : ZMod p) ^ k := by
  have hp1 := hp.one_lt
  obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder (coprime_pred_self p hp1.le) k
    ((g : ZMod p) ^ k).val
  set M := (p - 1) * p with hM
  have hMpos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have : NeZero M := ⟨hMpos.ne'⟩
  set x := a + ((n : ZMod M) - (a : ZMod M)).val with hxdef
  have hlt := ZMod.val_lt ((n : ZMod M) - (a : ZMod M))
  have hc : ((x : ℕ) : ZMod M) = n := by
    rw [hxdef, Nat.cast_add, ZMod.natCast_zmod_val]; ring
  have hc' := (ZMod.natCast_eq_natCast_iff' _ _ M).mp hc
  refine ⟨x, by omega, by omega, ?_, ?_⟩
  · have : x % (p - 1) = n % (p - 1) := by
      rw [← Nat.mod_mod_of_dvd x (Dvd.intro p rfl : (p - 1) ∣ M), hc',
        Nat.mod_mod_of_dvd _ (Dvd.intro p rfl : (p - 1) ∣ M)]
    rw [this, hn1, Nat.mod_eq_of_lt hk]
  · have : x % p = n % p := by
      rw [← Nat.mod_mod_of_dvd x (Dvd.intro_left (p - 1) rfl : p ∣ M), hc',
        Nat.mod_mod_of_dvd _ (Dvd.intro_left (p - 1) rfl : p ∣ M)]
    have h2 : n % p = ((g : ZMod p) ^ k).val % p := hn2
    rw [(ZMod.natCast_eq_natCast_iff' x n p).mpr this,
      (ZMod.natCast_eq_natCast_iff' n _ p).mpr h2]
    have : NeZero p := ⟨hp.ne_zero⟩
    exact ZMod.natCast_zmod_val _

/-- The combinatorial core: an empty window of length `c p` in one period gives a Sidon set
of size `p - 1` in `[1, (p-1)p - c p]`. -/
lemma gap_lemma {p : ℕ} (hp : p.Prime) (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) (c a : ℕ)
    (hgap : ∀ x ∈ Finset.Ico a (a + c * p), ∀ k < p - 1,
      ¬(x % (p - 1) = k ∧ (x : ZMod p) = (g : ZMod p) ^ k)) :
    c + 1 < p ∧ p - 1 ≤ Erdos30.h ((p - 1) * p - c * p) := by
  have hp1 := hp.one_lt
  set M := (p - 1) * p with hM
  -- the window is shorter than a period
  have hc : c < p - 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := exists_point hp g a 0 (by omega)
    have hMc : M ≤ c * p := Nat.mul_le_mul_right p hcon
    exact hgap x (Finset.mem_Ico.2 ⟨hx1, by omega⟩) 0 (by omega) ⟨hx3, hx4⟩
  refine ⟨by omega, ?_⟩
  have hcM : c * p ≤ M := Nat.mul_le_mul_right p hc.le
  set N := M - c * p with hN
  set T := a + c * p with hT
  let P : ℕ → Prop := fun x => (x : ZMod p) = (g : ZMod p) ^ (x % (p - 1))
  let A : Finset ℕ := (Finset.Icc 1 N).filter (fun y => P (y + T - 1))
  have hsub : A ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hsid : IsSidon (A : Set ℕ) := by
    intro y1 h1 y2 h2 y3 h3 y4 h4 hs
    simp only [A, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at h1 h2 h3 h4
    have := sidon_core hp g hg a (x := y1 + T - 1) (y := y3 + T - 1) (u := y2 + T - 1)
      (w := y4 + T - 1) h1.2 h3.2 h2.2 h4.2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  have hcard : p - 1 ≤ A.card := by
    have hsub2 : Finset.range (p - 1) ⊆ A.image (fun y => (y + T - 1) % (p - 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := exists_point hp g a k hk
      have hxT : T ≤ x := by
        by_contra hcon
        exact hgap x (Finset.mem_Ico.2 ⟨hx1, by omega⟩) k hk ⟨hx3, hx4⟩
      refine Finset.mem_image.2 ⟨x + 1 - T, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_Icc, P]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have : x + 1 - T + T - 1 = x := by omega
        rw [this, hx3, hx4]
      · have : x + 1 - T + T - 1 = x := by omega
        rw [this, hx3]
    have := Finset.card_le_card hsub2
    rw [Finset.card_range] at this
    exact this.trans Finset.card_image_le
  exact hcard.trans (le_h_of_fits hsub hsid)

end RuzsaGap

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R7

/-- `h` is monotone: a Sidon subset of `[1, N]` is a Sidon subset of `[1, N']` for `N ≤ N'`. -/
lemma h_mono {N N' : ℕ} (hNN : N ≤ N') : Erdos30.h N ≤ Erdos30.h N' := by
  show (Finset.maxSidonSubsetCard (Finset.Icc 1 N)) ≤ Erdos30.h N'
  unfold Finset.maxSidonSubsetCard
  refine Finset.sup_le fun A hA => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact RuzsaGap.le_h_of_fits (hA.1.trans (Finset.Icc_subset_Icc le_rfl hNN)) hA.2

/-- Ruzsa's construction (the gap-free case `c = 0` of `RuzsaGap.gap_lemma`):
`h((p-1)p) ≥ p - 1` for every prime `p`. -/
lemma ruzsa_lower {p : ℕ} (hp : p.Prime) : p - 1 ≤ Erdos30.h ((p - 1) * p) := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [hcard] at hg
  have := (RuzsaGap.gap_lemma hp g hg 0 0 (by simp)).2
  simpa using this

/-- The proved case: if some prime `q` lies in `[m - d, m]`, then `m ≤ h(m²) + d + 1`. -/
lemma lower_of_prime_near {m d q : ℕ} (hq : q.Prime) (hqm : q ≤ m) (hmq : m ≤ q + d) :
    m ≤ Erdos30.h (m ^ 2) + d + 1 := by
  have h1 := ruzsa_lower hq
  have h2 : (q - 1) * q ≤ m ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) hqm
  have h3 := h_mono h2
  omega

/-- Lower bound at squares, off the range covered by `lower_of_prime_near`: for some `d` and `K`,
every `m` with no prime in `[m - d, m]` satisfies `h(m²) ≥ m - K`. -/
def H1 : Prop :=
  ∃ d K : ℕ, ∀ m : ℕ, (∀ q : ℕ, q.Prime → q ≤ m → q + d < m) → m ≤ Erdos30.h (m ^ 2) + K

/-- Upper bound at perfect squares: a Sidon subset of `[1, t²]` has at most `t + k` elements. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ t : ℕ, Erdos30.h (t ^ 2) ≤ t + k

theorem main : H1 → H2 → type_of% @Erdos30.erdos_30.variants.O_one := by
  rintro ⟨d, K, hK⟩ ⟨k, hk⟩
  -- lower bound at every square
  have hlow : ∀ m : ℕ, m ≤ Erdos30.h (m ^ 2) + (K + d + 1) := by
    intro m
    by_cases hp : ∃ q, q.Prime ∧ q ≤ m ∧ m ≤ q + d
    · obtain ⟨q, hq, hqm, hmq⟩ := hp
      have := lower_of_prime_near hq hqm hmq
      omega
    · have : ∀ q : ℕ, q.Prime → q ≤ m → q + d < m := by
        intro q hq hqm
        by_contra hc
        exact hp ⟨q, hq, hqm, by omega⟩
      have := hK m this
      omega
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K + d + k + 2 : ℕ), Filter.Eventually.of_forall fun N => ?_⟩
  simp only [norm_one, mul_one, Real.norm_eq_abs]
  set m := Nat.sqrt N with hm
  have hm1 : m ^ 2 ≤ N := Nat.sqrt_le' N
  have hm2 : N ≤ (m + 1) ^ 2 := (Nat.lt_succ_sqrt' N).le
  have hlo : m ≤ Erdos30.h N + (K + d + 1) := (hlow m).trans (by have := h_mono hm1; omega)
  have hhi : Erdos30.h N ≤ m + 1 + k := (h_mono hm2).trans (hk (m + 1))
  have hlo' : (m : ℝ) ≤ (Erdos30.h N : ℝ) + (K + d + 1 : ℕ) := by exact_mod_cast hlo
  have hhi' : (Erdos30.h N : ℝ) ≤ (m : ℝ) + 1 + k := by exact_mod_cast hhi
  have hs1 : (m : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hm1
  have hs2 : Real.sqrt N ≤ (m : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast hm2
  push_cast at hlo' ⊢
  rw [abs_le]
  constructor <;> linarith

end OMA.R_Erdos30_erdos_30_variants_O_one_R7
