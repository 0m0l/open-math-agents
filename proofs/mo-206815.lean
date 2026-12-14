import OMAStatements.S_mo_206815

/-!
# The Prime Shuffle Puzzle on loopless inputs
Source: https://mathoverflow.net/questions/206815
Credit: @mk1over137-source

Every large label goes on one chosen vertex. A single large-large edge
forces the product up to the threshold. If the chosen set is independent,
the total contribution stays strictly below it. Swapping 2 into the extra
position handles triples without repeating any entry within the tuple.

Related work: https://github.com/lefttosolve2/open-math-agents/pull/265805
uses a different construction from 3-SAT with repeated entries allowed.
-/

namespace OMA.S_mo_206815
open Finset

/-- Losing the width of the small band everywhere costs less than one bad edge. -/
theorem gap {n L U E : ℕ} (hl : 0 < L) (hlu : L ≤ U) (hu : 4096 ≤ U)
    (hn : 12 * n < U) (hw : U ^ n ≤ 2 * L ^ n) (he : E ≤ 6 * n * U ^ 2) :
    U ^ (E + 6*n*U) < L ^ E * U ^ (U ^ 2) := by
  have hE : U ^ E ≤ 2 ^ (6 * U ^ 2) * L ^ E := by
    have hE' : E ≤ n * (6 * U ^ 2) := by nlinarith
    let r := n * (6 * U ^ 2) - E
    have hr : E + r = n * (6 * U ^ 2) := Nat.add_sub_of_le hE'
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := r) hl)
    calc
      U^E * L^r ≤ U^E * U^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlu _)
      _ = (U^n)^(6 * U^2) := by rw [← pow_add, hr, pow_mul]
      _ ≤ (2 * L^n)^(6 * U^2) := Nat.pow_le_pow_left hw _
      _ = 2^(6 * U^2) * L^E * L^r := by
        rw [mul_pow, ← pow_mul, ← hr, pow_add, mul_assoc]
  have hbudget : 12 * n * U < U ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right hn (by omega)
  have hstrict : 2 ^ (6 * U ^ 2) * U ^ (6*n*U) < U ^ (U^2) := by
    apply (Nat.pow_lt_pow_iff_left (n := 2) (by decide)).mp
    calc
      (2^(6*U^2) * U^(6*n*U))^2 = (2^12)^(U^2) * U^(12*n*U) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring
      _ ≤ U^(U^2) * U^(12*n*U) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)
      _ < (U^(U^2))^2 := by
        rw [sq (U ^ (U ^ 2))]
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) hbudget)
          (Nat.pow_pos (by omega))
  rw [pow_add]
  calc
    U^E * U^(6*n*U) ≤ (2^(6 * U^2) * L^E) * U^(6*n*U) :=
      Nat.mul_le_mul_right _ hE
    _ = L^E * (2^(6*U^2) * U^(6*n*U)) := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos hl)

variable {V : Type} {edges : Finset (V × V)} {p : V → ℕ} {L U : ℕ}

/-- If no pair joins high labels, the cost of each pair above its
baseline U^(exponent) is at most U^(2U). -/
theorem good_bound (hu : 4096 ≤ U) (hp : ∀ v, InBands L U (p v))
    (hi : ∀ e ∈ edges, p e.1 ≤ U ∨ p e.2 ≤ U) :
    pairProduct edges p ≤ U ^ ((∑ e ∈ edges, p e.2) + edges.card * (2*U)) := by
  have h : ∀ e ∈ edges, p e.1 ^ p e.2 ≤ U ^ (p e.2 + 2*U) := by
    intro e he
    rcases hi e he with h | h
    · exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have hbase : p e.1 ≤ U^3 := by
        rcases (hp e.1).2 with h' | h'
        · exact h'.trans (by
            simpa using Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 1 ≤ 3))
        · exact h'.2.trans (by rw [pow_succ U 2, mul_comm (U^2)]; exact Nat.mul_le_mul_right _ (by omega))
      exact (Nat.pow_le_pow_left hbase _).trans (by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega))
  unfold pairProduct
  refine (Finset.prod_le_prod' h).trans ?_
  rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_const, smul_eq_mul]

/-- A single pair with two high labels multiplies the baseline by
at least U^(U²), even if all other bases are replaced by L. -/
theorem bad_bound (hlu : L ≤ U) (hu : 4096 ≤ U) (hp : ∀ v, InBands L U (p v))
    {e : V × V} (he : e ∈ edges) (h₁ : U < p e.1) (h₂ : U < p e.2) :
    L ^ (∑ f ∈ edges, p f.2) * U ^ (U^2) ≤ pairProduct edges p := by
  classical
  have hbase : L * U ≤ p e.1 := by
    exact (Nat.mul_le_mul_right U hlu).trans (by
      rw [← sq]; exact ((hp e.1).2.resolve_left (not_le.mpr h₁)).1)
  have hexp := ((hp e.2).2.resolve_left (not_le.mpr h₂)).1
  have hbad : L ^ p e.2 * U ^ (U^2) ≤ p e.1 ^ p e.2 := by
    calc
      _ ≤ L ^ p e.2 * U ^ p e.2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left hbase _
  unfold pairProduct
  rw [← prod_pow_eq_pow_sum, ← prod_erase_mul edges (fun f => L ^ p f.2) he,
      ← prod_erase_mul edges (fun f => p f.1 ^ p f.2) he, mul_assoc]
  exact Nat.mul_le_mul (Finset.prod_le_prod' fun f _ => Nat.pow_le_pow_left (hp f.1).1 _) hbad

variable [Fintype V] [DecidableEq V]

theorem total_exp (hc : Cubic edges) (q : V → ℕ) :
    ∑ e ∈ edges, q e.2 = 3 * ∑ v, q v := by
  rw [← sum_fiberwise edges Prod.snd (fun e => q e.2), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = ∑ _e ∈ edges.filter (fun e => e.2 = v), q v := by
      apply Finset.sum_congr rfl
      intro e he
      exact congrArg q (mem_filter.mp he).2
    _ = _ := by rw [sum_const, smul_eq_mul, hc v]

theorem edge_count (hc : Cubic edges) : edges.card = 3 * Fintype.card V := by
  simpa using total_exp hc (fun _ => 1)

omit [DecidableEq V] in
@[simp] theorem mem_high {x : V} : x ∈ high U p ↔ U < p x := by simp [high]

/-- For every labeling, passing the strict threshold is equivalent to
independence of the vertices receiving the high labels. -/
theorem labeling_iff (hc : Cubic edges) (hl : 4 ≤ L) (hlu : L ≤ U) (hu : 4096 ≤ U)
    (hn : 12 * Fintype.card V < U) (hw : U ^ Fintype.card V ≤ 2 * L ^ Fintype.card V)
    (hp : ∀ v, InBands L U (p v)) :
    pairProduct edges p < threshold L U p ↔ Independent edges (high U p) := by
  unfold threshold
  rw [← total_exp hc]
  constructor
  · intro h e he
    by_contra! hbad
    exact (not_le.mpr h) (bad_bound hlu hu hp he (mem_high.mp hbad.1) (mem_high.mp hbad.2))
  · intro hi
    have hsum : (∑ e ∈ edges, p e.2) ≤ 6 * Fintype.card V * U ^ 2 := by
      have hp' (e : V × V) (_ : e ∈ edges) : p e.2 ≤ 2 * U ^ 2 := by
        rcases (hp e.2).2 with h | h
        · nlinarith
        · exact h.2
      have h := edges.sum_le_card_nsmul (fun e => p e.2) (2*U^2) hp'
      rw [smul_eq_mul, edge_count hc] at h
      exact h.trans_eq (by ring)
    have hit : ∀ e ∈ edges, p e.1 ≤ U ∨ p e.2 ≤ U := by
      simpa only [Independent, mem_high, not_lt] using hi
    have hg := good_bound hu hp hit
    rw [edge_count hc, show 3 * Fintype.card V * (2 * U) = 6 * Fintype.card V * U by ring] at hg
    exact hg.trans_lt (gap (by omega) hlu hu hn hw hsum)

omit [DecidableEq V] in
/-- Moving labels by a permutation permutes the high vertices by the inverse. -/
theorem map_high (σ : Equiv.Perm V) :
    (high U (p ∘ σ)).map σ.toEmbedding = high U p := by
  ext v
  simp only [mem_map, mem_high, Equiv.coe_toEmbedding, Function.comp_apply]
  constructor
  · rintro ⟨u, h, rfl⟩
    exact h
  · intro h
    exact ⟨σ.symm v, by simpa, σ.apply_symm_apply v⟩

/-- A successful permutation is equivalent to an independent set of
the prescribed size. The threshold depends only on the starting list. -/
theorem pair_reduction (hc : Cubic edges) (hl : 4 ≤ L) (hlu : L ≤ U) (hu : 4096 ≤ U)
    (hn : 12 * Fintype.card V < U) (hw : U ^ Fintype.card V ≤ 2 * L ^ Fintype.card V)
    (hp : ∀ v, InBands L U (p v)) :
    (∃ σ : Equiv.Perm V, pairProduct edges (p ∘ σ) < threshold L U p) ↔
      ∃ S : Finset V, S.card = (high U p).card ∧ Independent edges S := by
  have criterion (σ : Equiv.Perm V) :
      pairProduct edges (p ∘ σ) < threshold L U p ↔ Independent edges (high U (p ∘ σ)) := by
    have h := labeling_iff hc hl hlu hu hn hw (p := p ∘ σ) (fun v => hp (σ v))
    simpa only [threshold, Function.comp_apply, Equiv.sum_comp] using h
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨high U (p ∘ σ), ?_, (criterion σ).mp hσ⟩
    exact (card_map (f := σ.toEmbedding)).symm.trans (congrArg Finset.card (map_high σ))
  · rintro ⟨S, hcard, hi⟩
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S (high U p) hcard
    have heq : high U (p ∘ σ) = S := Finset.map_injective σ.toEmbedding ((map_high σ).trans hσ.symm)
    exact ⟨σ, (criterion σ).mpr (by rwa [heq])⟩

end OMA.S_mo_206815

namespace OMA.S_mo_206815

theorem triple_withAux {V : Type} (edges : Finset (V × V)) (p : V → ℕ) :
    tripleProduct edges (withAux p) = pairProduct edges p ^ 2 := by
  simp only [tripleProduct, withAux, pow_mul, Finset.prod_pow, pairProduct]

private theorem aux_square_bound (u : ℕ) (hu : 4 ≤ u) : u ^ 2 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ 2 u]
    nlinarith

/-- If a vertex has 2 and the auxiliary vertex has u ≥ 4, moving 2 to the
auxiliary vertex and u to that vertex cannot increase the product. -/
theorem swap_aux {V : Type} (edges : Finset (V × V))
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (q : Option V → ℕ) (pos : ∀ v, 0 < q (some v))
    (x : V) (hx : q (some x) = 2) (hu : 4 ≤ q none)
    (p : V → ℕ) (px : p x = q none) (other : ∀ v, v ≠ x → p v = q (some v)) :
    tripleProduct edges (withAux p) ≤ tripleProduct edges q := by
  unfold tripleProduct
  apply Finset.prod_le_prod'
  rintro ⟨a, b⟩ he
  have hab : a ≠ b := loopless (a, b) he
  change p a ^ (p b * 2) ≤ q (some a) ^ (q (some b) * q none)
  by_cases ha : a = x
  · subst a
    rw [px, hx, other b (Ne.symm hab), Nat.mul_comm _ 2,
        Nat.mul_comm _ (q none), pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (aux_square_bound _ hu) _
  · rw [other a ha]
    by_cases hb : b = x
    · subst b
      rw [px, hx, Nat.mul_comm (q none) 2]
    · rw [other b hb]
      exact Nat.pow_le_pow_right (pos a) (Nat.mul_le_mul_left _ (by omega))

/-- Deleting the auxiliary vertex from an arbitrary permutation amounts
to placing 2 there, by at most one swap. -/
theorem normalize_triple {V : Type} (edges : Finset (V × V))
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (p : V → ℕ) (hp : ∀ v, 4 ≤ p v) (σ : Equiv.Perm (Option V)) :
    pairProduct edges (p ∘ σ.removeNone) ^ 2 ≤ tripleProduct edges (withAux p ∘ σ) := by
  rw [← triple_withAux]
  have keep (v : V) (h : σ (some v) ≠ none) :
      (p ∘ σ.removeNone) v = (withAux p ∘ σ) (some v) := by
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists.mp h
    exact congrArg (withAux p) (σ.removeNone_some ⟨w, hw.symm⟩)
  cases h : σ.symm none with
  | none =>
    have ha : σ none = none := (σ.symm_apply_eq.mp h).symm
    have heq : withAux (p ∘ σ.removeNone) = withAux p ∘ σ := by
      funext y
      cases y with
      | none => simp [ha, withAux]
      | some v => exact keep v (by rw [← ha]; exact σ.injective.ne (by simp))
    exact le_of_eq (congrArg (tripleProduct edges) heq)
  | some x =>
    have hx : σ (some x) = none := (σ.symm_apply_eq.mp h).symm
    apply swap_aux edges loopless (withAux p ∘ σ) _ x _ _
    · exact congrArg (withAux p) (σ.removeNone_none hx)
    · intro v hv
      exact keep v (by rw [← hx]; exact σ.injective.ne (by simpa))
    · intro v
      simp only [Function.comp_apply]
      cases σ (some v) with
      | none => simp [withAux]
      | some w => exact lt_of_lt_of_le (by decide : 0 < 4) (hp w)
    · simp [hx, withAux]
    · have hn : σ none ≠ none := by
        intro heq
        have hh := σ.injective (heq.trans hx.symm)
        cases hh
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists.mp hn
      simpa [← hw, withAux] using hp w

/-- The auxiliary extension is still a list of distinct primes, and no
loopless edge produces a triple with two equal entries. -/
theorem valid_triples {V : Type} (p : V → ℕ) (hinj : Function.Injective p)
    (hp : ∀ v, (p v).Prime ∧ 4 ≤ p v) :
    Function.Injective (withAux p) ∧ (∀ v, (withAux p v).Prime) ∧
    ∀ a b : V, a ≠ b → ∀ σ : Equiv.Perm (Option V),
      let q := withAux p ∘ σ
      q (some a) ≠ q (some b) ∧ q (some a) ≠ q none ∧ q (some b) ≠ q none := by
  have hi : Function.Injective (withAux p) := by
    intro a b h
    cases a <;> cases b
    · rfl
    · rename_i v
      change 2 = p v at h
      have := (hp v).2
      omega
    · rename_i v
      change p v = 2 at h
      have := (hp v).2
      omega
    · exact congrArg some (hinj h)
  refine ⟨hi, ?_, ?_⟩
  · rintro (_ | v)
    · exact Nat.prime_two
    · exact (hp v).1
  · intro a b hab σ q
    have h : Function.Injective q := hi.comp σ.injective
    exact ⟨h.ne (by simpa), h.ne (by simp), h.ne (by simp)⟩

/-- The pair instance has a successful permutation exactly when the
triple instance with threshold K² has a successful permutation. -/
theorem pair_iff_triple {V : Type} (edges : Finset (V × V))
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (p : V → ℕ) (hp : ∀ v, 4 ≤ p v) (K : ℕ) :
    (∃ σ : Equiv.Perm V, pairProduct edges (p ∘ σ) < K) ↔
    ∃ σ : Equiv.Perm (Option V), tripleProduct edges (withAux p ∘ σ) < K ^ 2 := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.optionCongr, ?_⟩
    have heq : withAux p ∘ σ.optionCongr = withAux (p ∘ σ) := by
      funext v
      cases v <;> rfl
    rw [heq, triple_withAux]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hσ
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.removeNone, ?_⟩
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (lt_of_le_of_lt (normalize_triple edges loopless p hp σ) hσ)

end OMA.S_mo_206815

/-
The estimate binom_bound below modifies the proof of
centralBinom_le_of_no_bertrand_prime in Mathlib.NumberTheory.Bertrand.
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Authors of the original proof: Patrick Stevens, Bolton Bailey
Released under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/


/-! Polynomial-size separated prime bands for the Prime Shuffle Puzzle.
The binomial estimate adapts Mathlib.NumberTheory.Bertrand, keeping the
prime factors in the final interval instead of assuming it is empty. -/

namespace OMA.S_mo_206815

open Nat Finset

def band (m : ℕ) : Finset ℕ :=
  {p ∈ range (2 * m + 1) | p.Prime ∧ m < p}

lemma band_mem {m p : ℕ} (hp : p ∈ band m) : p.Prime ∧ m < p ∧ p ≤ 2*m := by
  simp only [band, mem_filter, mem_range] at hp
  exact ⟨hp.2.1, hp.2.2, Nat.le_of_lt_succ hp.1⟩

private lemma binom_bound (m : ℕ) (hm : 2 < m) :
    m.centralBinom ≤ ((2*m)^((2*m).sqrt) * 4^(2*m/3)) * (2*m)^(band m).card := by
  have h2 : 1 ≤ 2*m := by omega
  let S := {p ∈ range (2*m/3+1) | Nat.Prime p}
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  have split : m.centralBinom = (∏ p ∈ S, f p) * ∏ p ∈ band m, f p := by
    have hd : Disjoint S (band m) := by
      refine disjoint_left.mpr fun p hp hb => ?_
      have h := mem_range.mp (mem_filter.mp hp).1
      have h' := (band_mem hb).2.1
      omega
    rw [← prod_union hd]
    refine (Eq.trans ?_ m.prod_pow_factorization_centralBinom).symm
    apply prod_subset
    · intro p hp
      rcases mem_union.mp hp with hs | hb
      · have h := mem_range.mp (mem_filter.mp hs).1
        exact mem_range.mpr (by omega)
      · exact (mem_filter.mp hb).1
    intro p hp hnot
    unfold f
    by_cases h : p.Prime
    · have hpm : p ≤ m := by
        by_contra! hpm
        exact hnot (mem_union_right _ (mem_filter.mpr ⟨hp,h,hpm⟩))
      have hp3 : 2*m < 3*p := by
        by_contra! h3
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hm hpm hp3, _root_.pow_zero]
    · rw [factorization_eq_zero_of_not_prime _ h, _root_.pow_zero]
  have bound (s : Finset ℕ) : ∏ p ∈ s, f p ≤ (2*m)^s.card := by
    refine (prod_le_prod' fun p _ => (?_ : f p ≤ 2*m)).trans ?_
    · exact pow_factorization_choose_le (show 0 < 2*m by omega)
    · rw [prod_const]
  rw [split, ← prod_filter_mul_prod_filter_not S (· ≤ (2*m).sqrt)]
  refine mul_le_mul' (mul_le_mul' ?_ ?_) (bound _)
  · refine (bound _).trans (pow_right_mono₀ h2 ?_)
    have ht : (Icc 1 (2*m).sqrt).card = (2*m).sqrt := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine (card_le_card fun p hp => ?_).trans ht.le
    obtain ⟨hs, h⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.one_lt.le, h⟩
  · refine le_trans ?_ (primorial_le_four_pow (2*m/3))
    refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hs, h⟩ := mem_filter.mp hp
      refine (pow_right_mono₀ (mem_filter.mp hs).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.mp h)
    refine prod_le_prod_of_subset_of_one_le' (filter_subset _ _) ?_
    exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le

private lemma band_count (t m : ℕ) (ht : 128 ≤ t) (hl : t^4 ≤ m) (hh : m ≤ 4*t^4) :
    t < (band m).card := by
  have h1 : 1 ≤ t := by omega
  have hm : 4 ≤ m := le_trans (by norm_num : 4 ≤ (128:ℕ)^4)
      ((Nat.pow_le_pow_left ht 4).trans hl)
  have hs : (2*m).sqrt ≤ 3*t^2 := by
    apply le_of_lt
    rw [Nat.sqrt_lt']
    nlinarith
  have hx : 2*m ≤ 4^(6*t) := by
    have ha : t ≤ 4^t := (Nat.lt_two_pow_self (n := t)).le.trans
        (Nat.pow_le_pow_left (by decide) t)
    calc
      _ ≤ 8*t^4 := by omega
      _ ≤ 4^2 * (4^t)^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left ha _)
      _ = 4^(2+t*4) := by rw [pow_add, pow_mul]
      _ ≤ 4^(6*t) := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! hc
  have ha : 6*t*(1 + (2*m).sqrt + (band m).card) + 2*m/3 ≤ m := by
    have hsq : t ≤ t^2 := by nlinarith
    have hh' : 6*t*(1 + (2*m).sqrt + (band m).card) ≤ 30*t^3 := by
      calc
        _ ≤ 6*t*(5*t^2) := by gcongr; omega
        _ = _ := by ring
    have hg : 90*t^3 ≤ m := by nlinarith [Nat.mul_le_mul_right (t^3) ht]
    omega
  apply (Nat.four_pow_lt_mul_centralBinom m hm).not_ge
  calc
    _ ≤ m * (((2*m)^((2*m).sqrt) * 4^(2*m/3)) * (2*m)^(band m).card) :=
       Nat.mul_le_mul_left _ (binom_bound m (by omega))
    _ ≤ (2*m)^(1 + (2*m).sqrt + (band m).card) * 4^(2*m/3) := by
      rw [pow_add, pow_add, pow_one]
      calc
        _ ≤ (2*m) * (((2*m)^((2*m).sqrt) * 4^(2*m/3)) * (2*m)^(band m).card) :=
           Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    _ ≤ (4^(6*t))^(1 + (2*m).sqrt + (band m).card) * 4^(2*m/3) :=
       Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
    _ ≤ 4^m := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) ha

private lemma close_powers (n L d : ℕ) (hL : 0 < L) (hd : 2*n*d ≤ L) :
    (L+d)^n ≤ 2*L^n := by
  have hp : (0:ℝ) < (L:ℝ)+d := by positivity
  have h : (2:ℝ)*n*d ≤ L := by exact_mod_cast hd
  have h1 : -(2:ℝ) ≤ -(d:ℝ) / ((L:ℝ)+d) := by
    rw [le_div_iff₀ hp]
    linarith
  have h2 := one_add_mul_le_pow h1 n
  rw [show (1:ℝ) + -(d:ℝ) / ((L:ℝ)+d) = L / ((L:ℝ)+d) by field_simp; ring, div_pow] at h2
  have h3 : (1:ℝ)/2 ≤ 1 + (n:ℝ) * (-(d:ℝ) / ((L:ℝ)+d)) := by
    field_simp
    linarith
  have h4 := (le_div_iff₀ (pow_pos hp n)).mp (h3.trans h2)
  have h5 : ((L:ℝ)+d)^n ≤ 2 * (L:ℝ)^n := by linarith
  exact_mod_cast h5

/-- Each prime band has at least n members, with upper endpoint polynomial in n. -/
theorem prime_bands (n : ℕ) (hn : 0 < n) :
    ∃ (L U : ℕ) (small large : Finset ℕ),
      4 ≤ L ∧ L ≤ U ∧ 12*n < U ∧ 4096 ≤ U ∧ U ≤ 2*(128*n^2)^4 ∧
      U^n ≤ 2*L^n ∧ n ≤ small.card ∧ n ≤ large.card ∧
      (∀ p ∈ small, Nat.Prime p ∧ L ≤ p ∧ p ≤ U) ∧
      (∀ p ∈ large, Nat.Prime p ∧ U^2 ≤ p ∧ p ≤ 2*U^2) := by
  let t := 128*n^2
  let m := t^4
  let d := 64*n*t^3
  have ht : 128 ≤ t := by unfold t; nlinarith
  have htn : 12*n < t := by unfold t; nlinarith
  have htm : t ≤ m := Nat.le_self_pow (by decide) t
  have hm : 4096 ≤ m := le_trans (by norm_num : 4096 ≤ (128:ℕ)^4) (Nat.pow_le_pow_left ht 4)
  have hd : 0 < d := by unfold d; positivity
  have he : 2*n*d = m := by unfold d m t; ring
  let f (p : ℕ) := (p-(m+1))/d
  have hf : ∀ p ∈ band m, f p ∈ range (2*n) := by
    intro p hp
    obtain ⟨_,hp1,hp2⟩ := band_mem hp
    unfold f
    rw [mem_range, Nat.div_lt_iff_lt_mul hd, he]
    omega
  have hcount : (range (2*n)).card*n < (band m).card := by
    rw [card_range]
    apply lt_of_le_of_lt _ (band_count t m ht le_rfl (by unfold m; omega))
    unfold t
    nlinarith
  obtain ⟨i, hi, hs⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hcount
  let L := m+i*d
  let U := L+d
  have hml : m ≤ L := Nat.le_add_right _ _
  have hlu : L ≤ U := Nat.le_add_right _ _
  have hmu : m ≤ U := hml.trans hlu
  have hu : U ≤ 2*m := by
    have hh := Nat.mul_le_mul_right d (show i+1 ≤ 2*n from mem_range.mp hi)
    rw [he, Nat.add_mul, one_mul] at hh
    unfold U L
    omega
  have hmany : t^2 < (band (U^2)).card := by
    apply band_count (t^2) (U^2) (by nlinarith)
    · rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hmu _
    · have h := Nat.pow_le_pow_left hu 2
      unfold m at h
      convert h using 1
      ring
  refine ⟨L, U, (band m).filter (fun p => f p = i), band (U^2), by omega, hlu,
    by omega, by omega, hu, close_powers n L d (by omega) (by omega), hs.le,
    by nlinarith, ?_, ?_⟩
  · intro p hp
    obtain ⟨hb,hi'⟩ := mem_filter.mp hp
    obtain ⟨hprime,hp1,hp2⟩ := band_mem hb
    have h1 := Nat.div_mul_le_self (p-(m+1)) d
    have h2 := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((p-(m+1))/d))
    change (p-(m+1))/d = i at hi'
    rw [hi'] at h1
    rw [hi', Nat.succ_mul] at h2
    unfold U L
    exact ⟨hprime, by omega, by omega⟩
  · intro p hp
    obtain ⟨hprime,hp1,hp2⟩ := band_mem hp
    exact ⟨hprime,hp1.le,hp2⟩

end OMA.S_mo_206815

namespace OMA.S_mo_206815
open Finset

/-- It is safe to clip each exponent to the bit length of the threshold.
This also bounds the bit length of an exact computation of the clipped product. -/
theorem clip_exponents {I : Type} (s : Finset I) (a b : I → ℕ) (K W : ℕ)
    (ha : ∀ i ∈ s, 2 ≤ a i ∧ a i ≤ 2^W) :
    let r := Nat.log 2 K + 1
    ((∏ i ∈ s, a i ^ b i) < K ↔ (∏ i ∈ s, a i ^ min (b i) r) < K) ∧
    (∏ i ∈ s, a i ^ min (b i) r) ≤ 2 ^ (W * r * s.card) := by
  intro r
  constructor
  · constructor
    · intro h
      exact lt_of_le_of_lt (prod_le_prod' fun i hi =>
        Nat.pow_le_pow_right (by have := (ha i hi).1; omega) (min_le_left _ _)) h
    · intro h
      have hb (i : I) (hi : i ∈ s) : b i ≤ r := by
        by_contra! hbig
        have hx : K < 2^r := Nat.lt_pow_succ_log_self (by decide) K
        have hy : 2^r ≤ a i ^ min (b i) r := by
          rw [min_eq_right hbig.le]
          exact Nat.pow_le_pow_left (ha i hi).1 _
        have hz : a i ^ min (b i) r ≤ ∏ j ∈ s, a j ^ min (b j) r :=
          single_le_prod' (f := fun j => a j ^ min (b j) r) (fun j hj =>
            Nat.pow_pos (by have := (ha j hj).1; omega)) hi
        exact (lt_irrefl _ ((hx.trans_le hy).trans (hz.trans_lt h)))
      have same : (∏ i ∈ s, a i ^ b i) = ∏ i ∈ s, a i ^ min (b i) r :=
        prod_congr rfl fun i hi => by rw [min_eq_left (hb i hi)]
      rwa [same]
  · calc
      _ ≤ ∏ _i ∈ s, (2^W)^r := by
        apply prod_le_prod'
        intro i hi
        exact (Nat.pow_le_pow_left (ha i hi).2 _).trans
          (Nat.pow_le_pow_right (by positivity) (min_le_right _ _))
      _ = _ := by rw [prod_const, pow_mul, pow_mul]

variable {V : Type} [Fintype V]

theorem choose_labels {L U k : ℕ} {small large : Finset ℕ}
    (hk : k ≤ Fintype.card V) (hlu : L ≤ U) (hu : 4096 ≤ U)
    (hs : Fintype.card V ≤ small.card) (ht : Fintype.card V ≤ large.card)
    (hs' : ∀ p ∈ small, Nat.Prime p ∧ L ≤ p ∧ p ≤ U)
    (ht' : ∀ p ∈ large, Nat.Prime p ∧ U^2 ≤ p ∧ p ≤ 2*U^2) :
    ∃ p : V → ℕ, Function.Injective p ∧ (∀ i, (p i).Prime ∧ InBands L U (p i)) ∧
      (high U p).card = k := by
  obtain ⟨s, hss, sc⟩ := exists_subset_card_eq ((Nat.sub_le (Fintype.card V) k).trans hs)
  obtain ⟨t, htt, tc⟩ := exists_subset_card_eq (hk.trans ht)
  have hu2 : U < U^2 := by nlinarith
  have hd : Disjoint s t := by
    refine disjoint_left.mpr fun a hsa hta => ?_
    exact (not_lt.mpr (hs' a (hss hsa)).2.2) (hu2.trans_le (ht' a (htt hta)).2.1)
  let f : V ≃ ↥(s ∪ t) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, card_union_of_disjoint hd, sc, tc, Nat.sub_add_cancel hk])
  let p : V → ℕ := fun v => (f v).1
  have hinj : Function.Injective p := fun _ _ h => f.injective (Subtype.ext h)
  refine ⟨p, hinj, ?_, ?_⟩
  · intro v
    rcases mem_union.mp (f v).2 with h | h
    · obtain ⟨hp, hl, hhi⟩ := hs' _ (hss h)
      exact ⟨hp, hl, Or.inl hhi⟩
    · obtain ⟨hp, hl, hhi⟩ := ht' _ (htt h)
      exact ⟨hp, hlu.trans (hu2.le.trans hl), Or.inr ⟨hl, hhi⟩⟩
  · refine Eq.trans ?_ tc
    apply card_bij (fun i _ => p i)
    · intro v hv
      rcases mem_union.mp (f v).2 with h | h
      · exact ((not_lt.mpr (hs' _ (hss h)).2.2) (show U < p v from mem_high.mp hv)).elim
      · exact h
    · exact fun _ _ _ _ h => hinj h
    · intro b hb
      obtain ⟨v, hv⟩ := f.surjective ⟨b, mem_union_right s hb⟩
      have heq : p v = b := congrArg Subtype.val hv
      exact ⟨v, mem_high.mpr (heq.symm ▸ hu2.trans_le (ht' b (htt hb)).2.1), heq⟩

/-- Explicit bounds for the integer labels and the binary threshold. -/
theorem sizes {L U : ℕ} {p : V → ℕ} (hlu : L ≤ U) (hu : 4096 ≤ U)
    (hp : ∀ i, InBands L U (p i)) :
    (∀ i, p i ≤ 2 * U^2) ∧
    threshold L U p ≤ 2 ^ (U * (6 * Fintype.card V * U^2 + U^2)) := by
  have h (i : V) : p i ≤ 2 * U^2 := by
    rcases (hp i).2 with h | h
    · nlinarith
    · exact h.2
  refine ⟨h, ?_⟩
  have hs := univ.sum_le_card_nsmul p (2*U^2) (fun i _ => h i)
  rw [card_univ, smul_eq_mul] at hs
  unfold threshold
  calc
    _ ≤ U^(3 * ∑ i, p i) * U^(U^2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlu _)
    _ ≤ U^(6 * Fintype.card V * U^2 + U^2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ ≤ _ := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

end OMA.S_mo_206815

open OMA.S_mo_206815

theorem OMA.solution : type_of% @OMA.S_mo_206815.main := by
  refine ⟨@clip_exponents, prime_bands, ?_, ?_⟩
  · intro A inst k L U small large hk hlu hu hs ht hs' ht'
    exact choose_labels hk hlu hu hs ht hs' ht'
  · intro A inst de L U p hl hlu hu hn hw hinj hp K
    have hp4 (v : A) := hl.trans (hp v).2.1
    obtain ⟨hmax, hbits⟩ := sizes hlu hu (fun i => (hp i).2)
    obtain ⟨hinj', hpr, hdist⟩ := valid_triples p hinj (fun i => ⟨(hp i).1, hp4 i⟩)
    have hpos : 0 < threshold L U p := by unfold threshold; positivity
    refine ⟨hmax, hpos, hbits, hinj', hpr, ?_⟩
    intro edges hc hloop yes
    have hpair := pair_reduction hc hl hlu hu hn hw (fun i => (hp i).2)
    exact ⟨hpair, (pair_iff_triple edges hloop p hp4 K).symm.trans hpair,
      fun e he => hdist e.1 e.2 (hloop e he)⟩
