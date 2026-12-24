/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jarrettbranch (upstream commit 54dcb2c13c0a756c6402f80b1d8550e3f61f076d).
Proof from @apullin (PR #186015, commit 3d60d8cc6d4ac42015dbb6beda60bfb55f771421).
Source: https://github.com/apullin/open-math-agents/blob/3d60d8cc6d4ac42015dbb6beda60bfb55f771421/proofs/mo-515241.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_515241

-- Problem: mo-515241
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_515241
open scoped BigOperators Topology
open Finset Module Filter

namespace LatinRank515241

noncomputable def permOfSlice {n : ℕ} (f : Fin n → ℕ) (hb : ∀ i, 1 ≤ f i ∧ f i ≤ n)
    (hi : Function.Injective f) : Equiv.Perm (Fin n) := by
  let g : Fin n → Fin n := fun i => ⟨f i - 1, by have := hb i; omega⟩
  refine Equiv.ofBijective g (Finite.injective_iff_bijective.mp ?_)
  intro a b hab
  have hv := congrArg Fin.val hab
  change f a - 1 = f b - 1 at hv
  exact hi (by have := hb a; have := hb b; omega)

theorem permOfSlice_val_add_one {n : ℕ} (f : Fin n → ℕ)
    (hb : ∀ i, 1 ≤ f i ∧ f i ≤ n) (hi : Function.Injective f) (i : Fin n) :
    (permOfSlice f hb hi i).val + 1 = f i := by
  change f i - 1 + 1 = f i
  have := hb i
  omega

theorem slice_sum {n : ℕ} {M : Type*} [AddCommMonoid M] (w : ℕ → M) {f : Fin n → ℕ}
    (hb : ∀ i, 1 ≤ f i ∧ f i ≤ n) (hi : Function.Injective f) :
    (∑ i, w (f i)) = ∑ i : Fin n, w (i.val + 1) := by
  simpa only [permOfSlice_val_add_one] using
    Equiv.sum_comp (permOfSlice f hb hi) (fun i : Fin n => w (i.val + 1))

/-- If every distinct pair can be separated by a linear functional constant on a
    color class of the first point, the number of points is bounded by the number
    of labelled color classes raised to the affine dimension. -/
theorem card_le_pow_of_separation {ι Q Γ E : Type*} [Fintype Q] [Fintype Γ]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (x : ι → E) (color : Q → ι → Γ) (hB : 0 < Fintype.card (Q × Γ))
    (hsep : ∀ i j, i ≠ j → ∃ q : Q, ∃ f : E →ₗ[ℚ] ℚ,
      f (x i) ≠ f (x j) ∧ ∀ k, color q k = color q i → f (x k) = f (x i))
    (d : ℕ) (s : Finset ι) (a : E) (W : Submodule ℚ E)
    (hmem : ∀ i ∈ s, x i - a ∈ W) (hd : finrank ℚ W ≤ d) :
    s.card ≤ Fintype.card (Q × Γ) ^ d := by
  classical
  induction d generalizing s a W with
  | zero =>
    rw [pow_zero]
    have hW : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    by_contra hij
    obtain ⟨q, f, hne, _⟩ := hsep i j hij
    have ha (k) (hk : k ∈ s) : x k = a := by
      have h := hmem k hk
      rw [hW, Submodule.mem_bot] at h
      exact sub_eq_zero.mp h
    exact hne (congrArg f ((ha i hi).trans (ha j hj).symm))
  | succ d ih =>
    by_cases hs : s.card ≤ 1
    · exact hs.trans (Nat.one_le_pow _ _ hB)
    let fiber (z : Q × Γ) := s.filter fun i => color z.1 i = z.2
    let small (z : Q × Γ) :=
      if (fiber z).card ≤ Fintype.card (Q × Γ) ^ d then fiber z else ∅
    have cover : s ⊆ (univ : Finset (Q × Γ)).biUnion small := by
      intro i hi
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hs)
      have hj' : ∃ j ∈ s, i ≠ j := by
        by_cases hiu : i = u
        · exact ⟨v, hv, by simpa [hiu] using huv⟩
        · exact ⟨u, hu, hiu⟩
      obtain ⟨j, hj, hij⟩ := hj'
      obtain ⟨q, f, hne, hconst⟩ := hsep i j hij
      have hdiff (k) (hk : k ∈ s) : x k - x i ∈ W := by
        simpa only [sub_sub_sub_cancel_right] using W.sub_mem (hmem k hk) (hmem i hi)
      have hlt : W ⊓ LinearMap.ker f < W := by
        refine lt_of_le_of_ne inf_le_left (fun he => ?_)
        have hm : x j - x i ∈ W ⊓ LinearMap.ker f := he.symm ▸ hdiff j hj
        have ht := (Submodule.mem_inf.mp hm).2
        exact hne (sub_eq_zero.mp (by simpa only [LinearMap.mem_ker, map_sub] using ht)).symm
      have hdim : finrank ℚ ↥(W ⊓ LinearMap.ker f) ≤ d := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      let z : Q × Γ := (q, color q i)
      have hsmall : (fiber z).card ≤ Fintype.card (Q × Γ) ^ d := by
        apply ih (fiber z) (x i) (W ⊓ LinearMap.ker f) _ hdim
        intro k hk
        have hm := Finset.mem_filter.mp hk
        refine Submodule.mem_inf.mpr ⟨hdiff k hm.1, ?_⟩
        rw [LinearMap.mem_ker, map_sub, hconst k hm.2, sub_self]
      refine Finset.mem_biUnion.mpr ⟨z, mem_univ _, ?_⟩
      simp only [small, if_pos hsmall]
      exact Finset.mem_filter.mpr ⟨hi, rfl⟩
    calc
      s.card ≤ ((univ : Finset (Q × Γ)).biUnion small).card := card_le_card cover
      _ ≤ ∑ z : Q × Γ, (small z).card := card_biUnion_le
      _ ≤ ∑ _ : Q × Γ, Fintype.card (Q × Γ) ^ d := by
        apply sum_le_sum
        intro z _
        by_cases hz : (fiber z).card ≤ Fintype.card (Q × Γ) ^ d
        · simpa only [small, if_pos hz] using hz
        · simp only [small, if_neg hz, card_empty, Nat.zero_le]
      _ = _ := by simp [pow_succ']

def intRowCast (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun x j := (x j : ℚ)
  map_add' x y := by ext j; simp
  map_smul' a x := by ext j; simp [Algebra.smul_def]

theorem intRowCast_injective (n : ℕ) : Function.Injective (intRowCast n) := by
  intro x y h
  ext j
  have h' : (x j : ℚ) = (y j : ℚ) := congrFun h j
  exact_mod_cast h'

def rowQ {n : ℕ} (L : Fin n → Fin n → ℕ) (i : Fin n) : Fin n → ℚ :=
  fun j => (L i j : ℚ)

def rowSpaceQ {n : ℕ} (L : Fin n → Fin n → ℕ) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (Set.range (rowQ L))

theorem finrank_rowSpaceQ {n : ℕ} (L : Fin n → Fin n → ℕ) :
    finrank ℚ (rowSpaceQ L) = (Matrix.of fun i j => (L i j : ℚ)).rank := by
  rw [Matrix.rank_eq_finrank_span_row]
  rfl

def rowSpaceZ {n : ℕ} (L : Fin n → Fin n → ℕ) : Submodule ℤ (Fin n → ℤ) :=
  ((rowSpaceQ L).restrictScalars ℤ).comap (intRowCast n)

def rowZ {n : ℕ} (L : Fin n → Fin n → ℕ) (i : Fin n) : rowSpaceZ L :=
  ⟨fun j => (L i j : ℤ), by
    change intRowCast n (fun j => (L i j : ℤ)) ∈ rowSpaceQ L
    have h : intRowCast n (fun j => (L i j : ℤ)) = rowQ L i := by
      ext j
      change ((L i j : ℤ) : ℚ) = (L i j : ℚ)
      norm_cast
    exact h.symm ▸ Submodule.subset_span (Set.mem_range_self i)⟩

theorem intBasis_size_le {n r : ℕ} (L : Fin n → Fin n → ℕ)
    (b : Basis (Fin r) ℤ (rowSpaceZ L)) : r ≤ finrank ℚ (rowSpaceQ L) := by
  let f : rowSpaceZ L →ₗ[ℤ] rowSpaceQ L :=
    { toFun := fun x => ⟨intRowCast n x.val, x.property⟩
      map_add' := fun x y => Subtype.ext (map_add (intRowCast n) x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smul (intRowCast n) a x.val) }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact intRowCast_injective n (congrArg Subtype.val h)
  have hli : LinearIndependent ℤ (fun i => f (b i)) :=
    b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  have hliq : LinearIndependent ℚ (fun i => f (b i)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp hli
  simpa only [Fintype.card_fin] using hliq.fintype_card_le_finrank

/-- Reduce the integral basis coordinates modulo q to encode each row.
    Equal codes imply equal residues in every column. -/
theorem rows_have_mod_codes {n : ℕ} (L : Fin n → Fin n → ℕ) (m : ℕ) :
    ∃ r ≤ (Matrix.of fun i j => (L i j : ℚ)).rank,
      ∃ code : Fin m → Fin n → Fin r → Fin (m + 1),
        ∀ q i j, code q i = code q j → ∀ k,
          L i k % (q.val + 1) = L j k % (q.val + 1) := by
  obtain ⟨r, ⟨b⟩⟩ := (rowSpaceZ L).nonempty_basis_of_pid (Pi.basisFun ℤ (Fin n))
  let code (q : Fin m) (i : Fin n) (a : Fin r) : Fin (m + 1) :=
    ⟨((b.repr (rowZ L i) a : ℤ) : ZMod (q.val + 1)).val,
      (ZMod.val_lt _).trans (Nat.succ_lt_succ q.isLt)⟩
  refine ⟨r, (intBasis_size_le L b).trans_eq (finrank_rowSpaceQ L), code, ?_⟩
  intro q i j h k
  have he (u : Fin n) : (L u k : ℤ) = ∑ a, b.repr (rowZ L u) a * (b a).val k := by
    have hv := congrArg (fun z : rowSpaceZ L => z.val k) (b.sum_repr (rowZ L u))
    simpa only [rowZ, Subtype.coe_mk, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using hv.symm
  have hc (a : Fin r) :
      ((b.repr (rowZ L i) a : ℤ) : ZMod (q.val + 1)) = (b.repr (rowZ L j) a : ℤ) :=
    ZMod.val_injective (q.val + 1) (congrArg (fun g => (g a).val) h)
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have hcast (u : Fin n) : (L u k : ZMod (q.val + 1)) =
      ∑ a, (b.repr (rowZ L u) a : ZMod (q.val + 1)) * ((b a).val k : ZMod (q.val + 1)) := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod (q.val + 1))) (he u)
  rw [hcast i, hcast j]
  exact sum_congr rfl (fun a _ => by rw [hc a])

def weightedSum {n : ℕ} (w : Fin n → ℕ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun z := ∑ k, (w k : ℚ) * z k
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun k _ => by ring

/-- A nonzero difference of inner products survives modulo some q ≤ m.
    Weighting by the first row modulo q then separates the pair and is constant
    on its residue class, since each row permutes the same symbols. -/
theorem row_pair_separation {n m : ℕ} {L : Fin n → Fin n → ℕ} (hL : IsLatin L)
    (hm : n ^ 3 < Nat.lcmUpto m) (i j : Fin n) (hij : i ≠ j) :
    ∃ q : Fin m, ∃ f : (Fin n → ℚ) →ₗ[ℚ] ℚ,
      f (rowQ L i) ≠ f (rowQ L j) ∧
      ∀ u, (∀ k, L u k % (q.val + 1) = L i k % (q.val + 1)) →
        f (rowQ L u) = f (rowQ L i) := by
  let A : ℕ := ∑ k, L i k ^ 2
  let B : ℕ := ∑ k, L i k * L j k
  let D : ℕ := A - B
  have hsquares : (∑ k, rowQ L i k ^ 2) = ∑ k, rowQ L j k ^ 2 :=
    (slice_sum (fun a => (a : ℚ) ^ 2) (hL.1 i) (hL.2.1 i)).trans
      (slice_sum (fun a => (a : ℚ) ^ 2) (hL.1 j) (hL.2.1 j)).symm
  have hpos : 0 < ∑ k, (rowQ L i k - rowQ L j k) ^ 2 := by
    have hne (k : Fin n) : rowQ L i k ≠ rowQ L j k := by
      intro he
      change (L i k : ℚ) = (L j k : ℚ) at he
      have h' : L i k = L j k := by exact_mod_cast he
      exact hij (hL.2.2 k h')
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr (hne i))⟩
  have hA : (A : ℚ) = ∑ k, rowQ L i k ^ 2 := by simp [A, rowQ]
  have hB : (B : ℚ) = ∑ k, rowQ L i k * rowQ L j k := by simp [B, rowQ]
  have hcalc : (∑ k, (rowQ L i k - rowQ L j k) ^ 2) = 2 * ((A : ℚ) - (B : ℚ)) := by
    calc
      _ = ∑ k, (rowQ L i k ^ 2 + rowQ L j k ^ 2 - 2 * (rowQ L i k * rowQ L j k)) :=
        sum_congr rfl fun k _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← hsquares, ← hA, ← hB]; ring
  have hAB : B < A := by
    rw [hcalc] at hpos
    exact_mod_cast (show (B : ℚ) < A by linarith)
  have hD : 0 < D := Nat.sub_pos_of_lt hAB
  have hDn : D ≤ n ^ 3 := by
    refine (Nat.sub_le A B).trans ?_
    calc
      A ≤ ∑ _ : Fin n, n ^ 2 := sum_le_sum fun k _ => Nat.pow_le_pow_left (hL.1 i k).2 _
      _ = n ^ 3 := by simp [pow_succ, Nat.mul_comm]
  have hchoose : ∃ q : Fin m, ¬ (q.val + 1) ∣ D := by
    by_contra! h
    have hdvd : Nat.lcmUpto m ∣ D := by
      rw [Nat.lcmUpto, Finset.lcm_dvd_iff]
      intro a ha
      have ha' := Finset.mem_Icc.mp ha
      have h' := h (⟨a - 1, by omega⟩ : Fin m)
      simpa [Nat.sub_add_cancel ha'.1] using h'
    exact (not_le_of_gt hm) ((Nat.le_of_dvd hD hdvd).trans hDn)
  obtain ⟨q, hq⟩ := hchoose
  let w (k : Fin n) := L i k % (q.val + 1)
  refine ⟨q, weightedSum w, ?_, ?_⟩
  · intro he
    have hN : (∑ k, w k * L i k) = ∑ k, w k * L j k := by
      have he' : (∑ k, (w k : ℚ) * (L i k : ℚ)) = ∑ k, (w k : ℚ) * (L j k : ℚ) := he
      exact_mod_cast he'
    have hZ := congrArg (fun a : ℕ => (a : ZMod (q.val + 1))) hN
    push_cast at hZ
    simp only [w, ZMod.natCast_mod] at hZ
    have hZ' : (A : ZMod (q.val + 1)) = B := by simpa [A, B, pow_two] using hZ
    apply hq ((ZMod.natCast_eq_zero_iff D (q.val + 1)).mp ?_)
    change ((A - B : ℕ) : ZMod (q.val + 1)) = 0
    rw [Nat.cast_sub hAB.le, hZ', sub_self]
  · intro u hu
    change (∑ k, (w k : ℚ) * (L u k : ℚ)) = ∑ k, (w k : ℚ) * (L i k : ℚ)
    let g (s : ℕ) : ℚ := (s % (q.val + 1) : ℕ) * (s : ℚ)
    have heq : (∑ k, g (L u k)) = ∑ k, g (L i k) :=
      (slice_sum g (hL.1 u) (hL.2.1 u)).trans (slice_sum g (hL.1 i) (hL.2.1 i)).symm
    simpa only [g, hu, w] using heq

theorem latin_rank_card_bound {n m C : ℕ} {L : Fin n → Fin n → ℕ} (hL : IsLatin L)
    (hC : (Matrix.of fun i j => (L i j : ℚ)).rank ≤ C) (hm : 0 < m)
    (hbound : n ^ 3 < Nat.lcmUpto m) : n ≤ (m + 1) ^ ((C + 1) * C) := by
  obtain ⟨r, hr, code, hcode⟩ := rows_have_mod_codes L m
  have hcard : Fintype.card (Fin m × (Fin r → Fin (m + 1))) = m * (m + 1) ^ r := by simp
  have hB : 0 < Fintype.card (Fin m × (Fin r → Fin (m + 1))) := by rw [hcard]; positivity
  have hsep : ∀ i j : Fin n, i ≠ j → ∃ q : Fin m, ∃ f : (Fin n → ℚ) →ₗ[ℚ] ℚ,
      f (rowQ L i) ≠ f (rowQ L j) ∧ ∀ k, code q k = code q i → f (rowQ L k) = f (rowQ L i) := by
    intro i j hij
    obtain ⟨q, f, hne, hf⟩ := row_pair_separation hL hbound i j hij
    exact ⟨q, f, hne, fun k hk => hf k (hcode q k i hk)⟩
  have hd : finrank ℚ (rowSpaceQ L) ≤ C := (finrank_rowSpaceQ L).trans_le hC
  have hcount := card_le_pow_of_separation (rowQ L) code hB hsep
    C (univ : Finset (Fin n)) 0 (rowSpaceQ L) (by
      intro i _
      rw [sub_zero]
      exact Submodule.subset_span (Set.mem_range_self i)) hd
  have hmC : m * (m + 1) ^ r ≤ (m + 1) ^ (C + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) (hr.trans hC))
  calc
    n ≤ (m * (m + 1) ^ r) ^ C := by simpa only [card_univ, Fintype.card_fin, hcard] using hcount
    _ ≤ ((m + 1) ^ (C + 1)) ^ C := Nat.pow_le_pow_left hmC _
    _ = _ := (pow_mul ..).symm

theorem eventually_poly_lt_two_pow (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, (8 * (k + 1) + 1) ^ d < 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) (by norm_num)
  have h' : Tendsto (fun k : ℕ => (17 : ℝ) ^ d * ((k : ℝ) ^ d / (2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (17 : ℝ) ^ d)).mul h
  filter_upwards [h'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (1 : ℕ)]
    with k hk hk1
  have hh : ((17 : ℝ) * k) ^ d < (2 : ℝ) ^ k := by
    rw [← mul_div_assoc] at hk
    simpa only [mul_pow, one_mul] using (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)).mp hk
  exact (Nat.pow_le_pow_left (show 8 * (k + 1) + 1 ≤ 17 * k by omega) d).trans_lt (by exact_mod_cast hh)

theorem eventual_lcm_obstruction (C : ℕ) : ∃ N : ℕ, ∀ n > N, ∃ m : ℕ,
    0 < m ∧ n ^ 3 < Nat.lcmUpto m ∧ (m + 1) ^ ((C + 1) * C) < n := by
  let d := (C + 1) * C
  obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_poly_lt_two_pow (max 1 d))
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have hn' : n ≠ 0 := (Nat.zero_le _ |>.trans_lt hn).ne'
  let k := n.log2
  let m := 8 * (k + 1)
  have hkK : K ≤ k := (Nat.le_log2 hn').mpr hn.le
  have hp : (m + 1) ^ max 1 d < 2 ^ k := hK k hkK
  have hpow : 2 ^ k ≤ n := Nat.log2_self_le hn'
  have hm1 : m + 1 < 2 ^ k := by
    have h := Nat.pow_le_pow_right (show 0 < m + 1 by omega) (le_max_left 1 d)
    exact (by simpa only [pow_one] using h : m + 1 ≤ (m + 1) ^ max 1 d).trans_lt hp
  have hd : (m + 1) ^ d < n :=
    (Nat.pow_le_pow_right (by omega) (le_max_right 1 d)).trans_lt (hp.trans_le hpow)
  have hprod : (m + 1) * n ^ 3 < 2 ^ m := by
    calc
      _ < (2 ^ k) * (2 ^ (k + 1)) ^ 3 :=
        Nat.mul_lt_mul_of_lt_of_le hm1 (Nat.pow_le_pow_left (Nat.lt_log2_self (n := n)).le 3)
          (by positivity)
      _ = 2 ^ (k + (k + 1) * 3) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)
  have hlcm : n ^ 3 < Nat.lcmUpto m := by
    by_contra! h
    exact (not_le_of_gt hprod) ((Chebyshev.two_pow_le_mul_lcmUpto m).trans (Nat.mul_le_mul_left _ h))
  exact ⟨m, by dsimp [m]; omega, hlcm, hd⟩

end LatinRank515241

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515241.main) := by
  rintro ⟨C, h⟩
  obtain ⟨N, hN⟩ := LatinRank515241.eventual_lcm_obstruction C
  obtain ⟨n, hn, L, hL, hC⟩ := h N
  obtain ⟨m, hm, hlcm, hsmall⟩ := hN n hn
  exact (not_le_of_gt hsmall) (LatinRank515241.latin_rank_card_bound hL hC hm hlcm)
