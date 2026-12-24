import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1_H1_R2

/-! Distinct ratios of two disjoint products of small primes bound subgroup size. -/

-- Credit: @DTitovAI

open Finset
open scoped BigOperators

private def primeProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private lemma product_ratio_unique {a b c d : Finset ℕ}
    (ha : ∀ p ∈ a, p.Prime) (hb : ∀ p ∈ b, p.Prime)
    (hc : ∀ p ∈ c, p.Prime) (hd : ∀ p ∈ d, p.Prime)
    (hab : Disjoint a b) (hcd : Disjoint c d)
    (h : primeProduct a * primeProduct d = primeProduct c * primeProduct b) :
    a = c ∧ b = d := by
  have hpos (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : 0 < primeProduct s :=
    prod_pos fun p hp => (hs p hp).pos
  have hfac (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : (primeProduct s).primeFactors = s :=
    Nat.primeFactors_prod hs
  have hsets : a ∪ d = c ∪ b := by
    have hf := congrArg Nat.primeFactors h
    rwa [Nat.primeFactors_mul (hpos a ha).ne' (hpos d hd).ne',
      Nat.primeFactors_mul (hpos c hc).ne' (hpos b hb).ne',
      hfac a ha, hfac b hb, hfac c hc, hfac d hd] at hf
  have heq : a = c := by
    ext p
    constructor
    · intro hp
      have hp' : p ∈ c ∪ b := hsets ▸ mem_union_left _ hp
      exact (mem_union.mp hp').resolve_right (disjoint_left.mp hab hp)
    · intro hp
      have hp' : p ∈ a ∪ d := hsets.symm ▸ mem_union_left _ hp
      exact (mem_union.mp hp').resolve_right (disjoint_left.mp hcd hp)
  subst c
  have hproducts := Nat.eq_of_mul_eq_mul_left (hpos a ha) h
  have hother := congrArg Nat.primeFactors hproducts
  rw [hfac d hd, hfac b hb] at hother
  exact ⟨rfl, hother.symm⟩

theorem OMA.solution : OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R2.H1 := by
  classical
  intro q hq _ H _ hsmall
  letI : NeZero q := ⟨hq.ne_zero⟩
  letI : Fintype H := Fintype.ofFinite H
  obtain ⟨B, k, hBq, hpow, hBlog, hcount⟩ := hsmall
  let pool := (range (B + 1)).filter Nat.Prime
  have hpool (p : ℕ) (hp : p ∈ pool) : p.Prime ∧ p ≤ B := by
    obtain ⟨hr, hprime⟩ := mem_filter.mp hp
    exact ⟨hprime, Nat.le_of_lt_succ (mem_range.mp hr)⟩
  by_contra hnone
  have hall (u : (ZMod q)ˣ) (hu : ((u : ZMod q).val : ℝ) ≤ 21 / 5 * Real.log q ^ 2) :
      u ∈ H := by
    by_contra hnot
    exact hnone ⟨u, hnot, hu⟩
  have hcop (p : ℕ) (hp : p ∈ pool) : p.Coprime q := by
    apply Nat.Coprime.symm
    refine hq.coprime_iff_not_dvd.mpr fun hd => ?_
    exact (not_le_of_gt ((hpool p hp).2.trans_lt hBq)) (Nat.le_of_dvd (hpool p hp).1.pos hd)
  let u (p : ℕ) : (ZMod q)ˣ := if hp : p ∈ pool then ZMod.unitOfCoprime p (hcop p hp) else 1
  have hu (p : ℕ) (hp : p ∈ pool) : (u p : ZMod q) = p := by
    simp [u, hp, ZMod.coe_unitOfCoprime]
  have hu_mem (p : ℕ) (hp : p ∈ pool) : u p ∈ H := by
    apply hall
    rw [hu p hp, ZMod.val_natCast_of_lt ((hpool p hp).2.trans_lt hBq)]
    exact (show (p : ℝ) ≤ B by exact_mod_cast (hpool p hp).2).trans hBlog
  let U (s : Finset ℕ) : (ZMod q)ˣ := ∏ p ∈ s, u p
  have hU_mem (s : Finset ℕ) (hs : s ⊆ pool) : U s ∈ H :=
    H.prod_mem fun p hp => hu_mem p (hs hp)
  have hU (s : Finset ℕ) (hs : s ⊆ pool) : (U s : ZMod q) = primeProduct s := by
    change (Units.coeHom (ZMod q)) (∏ p ∈ s, u p) = _
    rw [map_prod, primeProduct, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => hu p (hs hp))
  have hbound (s : Finset ℕ) (hs : s ⊆ pool) : primeProduct s ≤ B ^ s.card := by
    calc
      primeProduct s ≤ ∏ _p ∈ s, B := prod_le_prod' fun p hp => (hpool p (hs hp)).2
      _ = _ := by simp
  let numerators := pool.powersetCard k
  let denominators (a : numerators) := (pool \ a.val).powersetCard k
  have hfirst (a : numerators) : a.val ⊆ pool ∧ a.val.card = k :=
    mem_powersetCard.mp a.prop
  have hsecond (a : numerators) (b : denominators a) :
      b.val ⊆ pool ∧ b.val.card = k ∧ Disjoint a.val b.val := by
    obtain ⟨hs, hk⟩ := mem_powersetCard.mp b.prop
    refine ⟨hs.trans sdiff_subset, hk, disjoint_left.mpr ?_⟩
    intro p hp hb
    exact (mem_sdiff.mp (hs hb)).2 hp
  let Pair := Σ a : numerators, denominators a
  let ratio (x : Pair) : H :=
    ⟨U x.1.val / U x.2.val, H.div_mem (hU_mem x.1.val (hfirst x.1).1)
      (hU_mem x.2.val (hsecond x.1 x.2).1)⟩
  have hcross_lt {s t : Finset ℕ} (hs : s ⊆ pool) (ht : t ⊆ pool)
      (hs' : s.card = k) (ht' : t.card = k) : primeProduct s * primeProduct t < q := by
    calc
      primeProduct s * primeProduct t ≤ B ^ k * B ^ k := by
        exact Nat.mul_le_mul (hs' ▸ hbound s hs) (ht' ▸ hbound t ht)
      _ = B ^ (k + k) := (pow_add _ _ _).symm
      _ < q := hpow
  have hinj : Function.Injective ratio := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨ha, hak⟩ := hfirst a
    obtain ⟨hc, hck⟩ := hfirst c
    obtain ⟨hb, hbk, hab⟩ := hsecond a b
    obtain ⟨hd, hdk, hcd⟩ := hsecond c d
    have hquot : U a.val / U b.val = U c.val / U d.val := congrArg Subtype.val h
    have hcast := congrArg (Units.coeHom (ZMod q)) (div_eq_div_iff_mul_eq_mul.mp hquot)
    have hmod : ((primeProduct a.val * primeProduct d.val : ℕ) : ZMod q) =
        ((primeProduct c.val * primeProduct b.val : ℕ) : ZMod q) := by
      simpa only [map_mul, Units.coeHom_apply, hU a.val ha, hU b.val hb, hU c.val hc,
        hU d.val hd, Nat.cast_mul] using hcast
    have heq : primeProduct a.val * primeProduct d.val = primeProduct c.val * primeProduct b.val := by
      have hrem := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hmod
      simpa only [Nat.mod_eq_of_lt (hcross_lt ha hd hak hdk),
        Nat.mod_eq_of_lt (hcross_lt hc hb hck hbk)] using hrem
    have hprimes (s : Finset ℕ) (hs : s ⊆ pool) : ∀ p ∈ s, p.Prime :=
      fun p hp => (hpool p (hs hp)).1
    obtain ⟨hleft, hright⟩ := product_ratio_unique (hprimes a.val ha) (hprimes b.val hb)
      (hprimes c.val hc) (hprimes d.val hd) hab hcd heq
    have hac : a = c := Subtype.ext hleft
    subst c
    have hbd : b = d := Subtype.ext hright
    subst d
    rfl
  have hdenom_card (a : numerators) :
      Fintype.card (denominators a) = (pool.card - k).choose k := by
    simp only [denominators, Fintype.card_coe, card_powersetCard,
      card_sdiff_of_subset (hfirst a).1, (hfirst a).2]
  have hpair_card : Fintype.card Pair = pool.card.choose k * (pool.card - k).choose k := by
    change Fintype.card (Σ a : numerators, denominators a) = _
    rw [Fintype.card_sigma]
    simp only [hdenom_card, sum_const, card_univ, Fintype.card_coe, numerators,
      card_powersetCard, nsmul_eq_mul, Nat.cast_id]
  have hle := Fintype.card_le_of_injective ratio hinj
  rw [hpair_card, ← Nat.card_eq_fintype_card] at hle
  exact (not_le_of_gt hcount) hle
