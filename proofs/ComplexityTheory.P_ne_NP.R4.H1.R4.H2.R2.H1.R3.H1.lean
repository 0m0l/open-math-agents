import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3

/-! Proof of `ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R3.H1`:
    Information-theoretic short-block statistical replacement via Cauchy–Schwarz in `ℚ`,
    exact collision probability over uniform weights `w : Fin m → ZMod (2^d)` using a
    self-inverse block-swap involution on `Z × (Fin m → ZMod (2^d))`, exact residue-class
    variance `g * ∑ count_j^2 = L^2 + r*(g - r)` for `g = gcd(δ.val, 2^d)`, and the
    exponential bound `(16*d)^(m+2) * n^(2*k+4) ≤ 2^d`. -/

namespace OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3_H1

open Finset
open scoped BigOperators

private lemma linear_le_two_pow (C : ℕ) : ∃ S : ℕ, ∀ s ≥ S, 1 ≤ s ∧ C * (2 * s + 2) ≤ 2 ^ (s - 1) := by
  let S := max 8 (4 * C + 4)
  refine ⟨S, fun s hs => ⟨by omega, ?_⟩⟩
  have hsq : ∀ t : ℕ, 4 ≤ t → t * t ≤ 2 ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht4 : t < 4
      · have : t = 3 := by omega
        subst this; decide
      · have hih := ih (by omega)
        rw [pow_succ]
        nlinarith
  have h1 : (s - 1) * (s - 1) ≤ 2 ^ (s - 1) := hsq (s - 1) (by omega)
  have h2 : C * (2 * s + 2) ≤ (s - 1) * (s - 1) := by
    have hC : 4 * C ≤ s - 1 := by omega
    have hs2 : 2 * s + 2 ≤ 4 * (s - 1) := by omega
    calc C * (2 * s + 2) ≤ C * (4 * (s - 1)) := Nat.mul_le_mul_left C hs2
      _ = (4 * C) * (s - 1) := by ring
      _ ≤ (s - 1) * (s - 1) := Nat.mul_le_mul_right (s - 1) hC
  exact h2.trans h1

private lemma param_bound (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 64 ≤ n ∧ 4 * (k + 7) * Nat.clog 2 n ≤ n.sqrt / 2 := by
  obtain ⟨S, hS⟩ := linear_le_two_pow (4 * (k + 7))
  let N := max 64 (2 ^ (2 * S + 2))
  refine ⟨N, fun n hn => ⟨by omega, ?_⟩⟩
  set t := Nat.clog 2 n
  have hn_pow : 2 ^ (2 * S + 2) ≤ n := (le_max_right 64 _).trans hn
  have ht_ge : 2 * S + 2 ≤ t := by
    have := Nat.clog_mono_right 2 hn_pow
    rwa [Nat.clog_pow 2 _ (by decide)] at this
  set s := (t - 1) / 2
  have hs_ge : S ≤ s := by dsimp only [s]; omega
  obtain ⟨hs1, hlin⟩ := hS s hs_ge
  have hpow_lt : 2 ^ (t - 1) < n :=
    Nat.pow_pred_clog_lt_self (by decide) (by omega : 1 < n)
  have h2s_le : (2 ^ s) * (2 ^ s) ≤ n := by
    have h1 : 2 ^ s * 2 ^ s = 2 ^ (2 * s) := by rw [← pow_add, two_mul]
    have h2 : 2 ^ (2 * s) ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [s]; omega)
    omega
  have hsqrt_ge : 2 ^ s ≤ n.sqrt := Nat.le_sqrt.mpr h2s_le
  have hhalf_ge : 2 ^ (s - 1) ≤ n.sqrt / 2 := by
    have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
    omega
  have ht_le : t ≤ 2 * s + 2 := by dsimp only [s]; omega
  calc 4 * (k + 7) * t
      ≤ 4 * (k + 7) * (2 * s + 2) := Nat.mul_le_mul_left _ ht_le
    _ ≤ 2 ^ (s - 1) := hlin
    _ ≤ n.sqrt / 2 := hhalf_ge

private lemma two_d_block_le (n : ℕ) (hn : 4 ≤ n) :
    2 * (n.sqrt / 2) + 2 * (n.sqrt / 2) * (n.sqrt / 2) ≤ n := by
  set r := n.sqrt
  set d := r / 2
  have hr2 : 2 ≤ r := Nat.le_sqrt.mpr hn
  have hsq : r * r ≤ n := Nat.sqrt_le n
  have h2d : 2 * d ≤ r := by dsimp only [d]; omega
  have hd1 : d + 1 ≤ r := by dsimp only [d]; omega
  have h1 : 2 * d * (d + 1) ≤ r * r := Nat.mul_le_mul h2d hd1
  nlinarith

private lemma bits_sum_lt (d : ℕ) (f : ℕ → Bool) :
    (∑ j ∈ range d, (f j).toNat * 2 ^ j) < 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    have hb : (f d).toNat ≤ 1 := by cases f d <;> decide
    have hmul : (f d).toNat * 2 ^ d ≤ 2 ^ d := by
      calc (f d).toNat * 2 ^ d ≤ 1 * 2 ^ d := Nat.mul_le_mul_right _ hb
        _ = 2 ^ d := one_mul _
    omega

private lemma bits_sum_inj (d : ℕ) (f g : ℕ → Bool)
    (heq : (∑ j ∈ range d, (f j).toNat * 2 ^ j) = ∑ j ∈ range d, (g j).toNat * 2 ^ j) :
    ∀ j < d, f j = g j := by
  induction d with
  | zero => intro j hj; omega
  | succ d ih =>
    rw [sum_range_succ, sum_range_succ] at heq
    have hf := bits_sum_lt d f
    have hg := bits_sum_lt d g
    have hfd : f d = g d := by
      cases h1 : f d <;> cases h2 : g d <;> simp [h1, h2] at heq ⊢ <;> omega
    have hrest : (∑ j ∈ range d, (f j).toNat * 2 ^ j) = ∑ j ∈ range d, (g j).toNat * 2 ^ j := by
      rw [hfd] at heq; omega
    intro j hj
    by_cases hjd : j = d
    · subst hjd; exact hfd
    · exact ih hrest j (by omega)

private lemma testBit_sum (d : ℕ) (x : ℕ) (hx : x < 2 ^ d) :
    (∑ j ∈ range d, (x.testBit j).toNat * 2 ^ j) = x := by
  induction d generalizing x with
  | zero => simp at hx ⊢; omega
  | succ d ih =>
    rw [sum_range_succ]
    have hdiv : x / 2 ^ d < 2 := by
      rw [pow_succ] at hx; exact Nat.div_lt_of_lt_mul hx
    have hmod_lt : x % 2 ^ d < 2 ^ d := Nat.mod_lt x (by positivity)
    have hbit_d : (x.testBit d).toNat = x / 2 ^ d := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h1 : x / 2 ^ d = 0 ∨ x / 2 ^ d = 1 :=
        (Nat.le_of_lt_succ hdiv).lt_or_eq.elim (fun h => Or.inl (Nat.lt_one_iff.mp h)) Or.inr
      rcases h1 with h | h <;> simp [h]
    have hlow : (∑ j ∈ range d, (x.testBit j).toNat * 2 ^ j) =
        ∑ j ∈ range d, ((x % 2 ^ d).testBit j).toNat * 2 ^ j := by
      refine sum_congr rfl fun j hj => ?_
      have hjd : j < d := mem_range.mp hj
      rw [Nat.testBit_mod_two_pow]
      simp [hjd]
    rw [hlow, ih (x % 2 ^ d) hmod_lt, hbit_d]
    have hdm := Nat.div_add_mod x (2 ^ d)
    linarith

private noncomputable def bitsEquivZMod (d : ℕ) : (Fin d → Bool) ≃ ZMod (2 ^ d) :=
  { toFun := fun t => ((∑ j ∈ range d, (if h : j < d then (t ⟨j, h⟩).toNat else 0) * 2 ^ j : ℕ) : ZMod (2 ^ d))
    invFun := fun x j => x.val.testBit j.val
    left_inv := fun t => by
      have hcongr : (∑ j ∈ range d, (if h : j < d then (t ⟨j, h⟩).toNat else 0) * 2 ^ j) =
          ∑ j ∈ range d, (if h : j < d then t ⟨j, h⟩ else false).toNat * 2 ^ j :=
        sum_congr rfl fun j hj => by have hjd : j < d := mem_range.mp hj; simp [hjd]
      have hlt : (∑ j ∈ range d, (if h : j < d then (t ⟨j, h⟩).toNat else 0) * 2 ^ j) < 2 ^ d := by
        rw [hcongr]; exact bits_sum_lt d _
      have hval : (((∑ j ∈ range d, (if h : j < d then (t ⟨j, h⟩).toNat else 0) * 2 ^ j : ℕ) : ZMod (2 ^ d))).val =
          ∑ j ∈ range d, (if h : j < d then (t ⟨j, h⟩).toNat else 0) * 2 ^ j :=
        ZMod.val_natCast_of_lt hlt
      have htb := testBit_sum d _ hlt
      have hinj := bits_sum_inj d
        (fun j => ((∑ j ∈ range d, (if h : j < d then (t ⟨j, h⟩).toNat else 0) * 2 ^ j).testBit j))
        (fun j => if h : j < d then t ⟨j, h⟩ else false)
        (by rw [htb, hcongr])
      funext j
      dsimp only
      rw [hval]
      have := hinj j.val j.isLt
      simpa [j.isLt] using this
    right_inv := fun x => by
      dsimp only
      have hcongr : (∑ j ∈ range d, (if h : j < d then (x.val.testBit j).toNat else 0) * 2 ^ j) =
          ∑ j ∈ range d, (x.val.testBit j).toNat * 2 ^ j :=
        sum_congr rfl fun j hj => by have hjd : j < d := mem_range.mp hj; simp [hjd]
      rw [hcongr, testBit_sum d x.val x.val_lt, ZMod.natCast_zmod_val] }

private lemma expect_prod_eq {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_div, div_div, mul_comm (Fintype.card α : ℚ)]

private lemma cauchy_schwarz_expect {α : Type*} [Fintype α] [Nonempty α] (A B : α → ℚ) :
    (𝔼 a : α, A a * B a) ^ 2 ≤ (𝔼 a : α, (A a) ^ 2) * (𝔼 a : α, (B a) ^ 2) := by
  simp only [expect_eq_sum_div_card, card_univ]
  have hc : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos (α := α)
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_mul_sq_le_sq_mul_sq univ A B

/- ### Exact collision count in `ZMod q` -/

private lemma card_mul_eq_zmod {q : ℕ} [NeZero q] (δ Δ : ZMod q) :
    let g := Nat.gcd δ.val q
    (univ.filter fun w : ZMod q => δ * w = Δ).card = if g ∣ Δ.val then g else 0 := by
  classical
  intro g
  have hqpos : 0 < q := NeZero.pos q
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right δ.val hqpos
  have hgdvd : g ∣ q := Nat.gcd_dvd_right δ.val q
  have hgδ : g ∣ δ.val := Nat.gcd_dvd_left δ.val q
  let q' := q / g
  have hq_eq : g * q' = q := Nat.mul_div_cancel' hgdvd
  have hq'pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hqpos hgdvd) hgpos
  let δ' := δ.val / g
  have hδ_eq : g * δ' = δ.val := Nat.mul_div_cancel' hgδ
  have hcop : Nat.Coprime δ' q' := Nat.coprime_div_gcd_div_gcd hgpos
  have hker : (univ.filter fun w : ZMod q => δ * w = 0).card = g := by
    have hiff : ∀ w : ZMod q, δ * w = 0 ↔ q' ∣ w.val := by
      intro w
      have h0 : δ * w = 0 ↔ q ∣ δ.val * w.val := by
        conv_lhs => rw [← ZMod.natCast_zmod_val δ, ← ZMod.natCast_zmod_val w, ← Nat.cast_mul]
        exact ZMod.natCast_eq_zero_iff (δ.val * w.val) q
      rw [h0]
      have hq_dvd : q ∣ δ.val * w.val ↔ g * q' ∣ g * (δ' * w.val) := by
        rw [hq_eq, ← mul_assoc, hδ_eq]
      rw [hq_dvd, Nat.mul_dvd_mul_iff_left hgpos]
      exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h δ'⟩
    conv_rhs => rw [← Fintype.card_fin g, ← card_univ]
    refine card_bij (fun (w : ZMod q) _ => (⟨w.val / q', by
        have hlt : w.val < g * q' := Nat.lt_of_lt_of_eq w.val_lt hq_eq.symm
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin g))
      (fun _ _ => mem_univ _) ?_ ?_
    · intro w1 hw1 w2 hw2 heq
      have h1 : q' ∣ w1.val := (hiff w1).mp (mem_filter.mp hw1).2
      have h2 : q' ∣ w2.val := (hiff w2).mp (mem_filter.mp hw2).2
      have hqeq : w1.val / q' = w2.val / q' := congrArg Fin.val heq
      have hval : w1.val = w2.val := by
        rw [← Nat.div_mul_cancel h1, ← Nat.div_mul_cancel h2, hqeq]
      exact (ZMod.val_injective q) hval
    · intro k _
      have hlt : k.val * q' < q := by
        rw [← hq_eq]; exact Nat.mul_lt_mul_of_pos_right k.isLt hq'pos
      refine ⟨((k.val * q' : ℕ) : ZMod q), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [hiff, ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_left q' k.val
      · ext; simp only [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq'pos]
  by_cases hdvd : g ∣ Δ.val
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨Δ', hΔ'⟩ := hdvd
    have : NeZero q' := ⟨by omega⟩
    let u : ZMod q' := (ZMod.unitOfCoprime δ' hcop)⁻¹ * (Δ' : ZMod q')
    let w0 : ZMod q := (u.val : ZMod q)
    have hsol : δ * w0 = Δ := by
      have h1 : (δ' : ZMod q') * u = (Δ' : ZMod q') := by
        dsimp only [u]
        rw [← mul_assoc]
        have hinv : (δ' : ZMod q') * ↑(ZMod.unitOfCoprime δ' hcop)⁻¹ = 1 := by
          have : (δ' : ZMod q') = ↑(ZMod.unitOfCoprime δ' hcop) := rfl
          rw [this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hinv, one_mul]
      have hz' : ((δ' * u.val : ℕ) : ZMod q') = (Δ' : ZMod q') := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h1
      have hcongr : δ' * u.val ≡ Δ' [MOD q'] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hz'
      have hcongr_g : g * (δ' * u.val) ≡ g * Δ' [MOD g * q'] := by
        rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hcongr]
      rw [← mul_assoc, hδ_eq, ← hΔ', hq_eq] at hcongr_g
      have hz : ((δ.val * u.val : ℕ) : ZMod q) = (Δ.val : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcongr_g
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
      exact hz
    rw [← hker]
    refine card_bij (fun w _ => w - w0) (fun w hw => ?_) (fun w1 _ w2 _ h => by linear_combination h) (fun v hv => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [mul_sub, hw, hsol, sub_self]
    · refine ⟨v + w0, ?_, by ring⟩
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [mul_add, hv, hsol, zero_add]
  · simp only [hdvd, ↓reduceIte]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w _ hsol
    apply hdvd
    have hcast : ((δ.val * w.val : ℕ) : ZMod q) = (Δ.val : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hsol
    have hmod : δ.val * w.val ≡ Δ.val [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hmod_g : δ.val * w.val ≡ Δ.val [MOD g] := hmod.of_dvd hgdvd
    have h0 : g ∣ δ.val * w.val := dvd_mul_of_dvd_left hgδ w.val
    exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hmod_g]; exact Nat.mod_eq_zero_of_dvd h0)

private lemma gcd_dvd_sub_iff {q g : ℕ} [NeZero q] (hgdvd : g ∣ q) (x y : ℕ) :
    g ∣ (((y : ZMod q) - (x : ZMod q)).val) ↔ x % g = y % g := by
  have h1 : (((y : ZMod q) - (x : ZMod q)).val : ZMod q) = (y : ZMod q) - (x : ZMod q) :=
    ZMod.natCast_zmod_val _
  have hcast := congrArg (ZMod.castHom hgdvd (ZMod g)) h1
  simp only [map_natCast, map_sub] at hcast
  constructor
  · intro h
    have hz : ((((y : ZMod q) - (x : ZMod q)).val : ℕ) : ZMod g) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [hz] at hcast
    have heq : (x : ZMod g) = (y : ZMod g) := by linear_combination hcast
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq
  · intro h
    have heq : (x : ZMod g) = (y : ZMod g) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    rw [heq, sub_self] at hcast
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/- ### Exact residue-class collision bound for `Fin L` mod `g` -/

private lemma mod_collision_sum_le (L g : ℕ) (hL : 0 < L) (hg : 0 < g) :
    ((g : ℚ) * ((univ.filter fun p : Fin L × Fin L => p.1.val % g = p.2.val % g).card : ℚ)) / (L : ℚ) ^ 2 ≤
      if g ≤ L then 1 + (g : ℚ) ^ 2 / (L : ℚ) ^ 2 else (g : ℚ) / (L : ℚ) := by
  have hLpos : (0 : ℚ) < L := by exact_mod_cast hL
  split_ifs with hgl
  · let cnt : Fin g → ℕ := fun j => (univ.filter fun x : Fin L => x.val % g = j.val).card
    have hpair : (univ.filter fun p : Fin L × Fin L => p.1.val % g = p.2.val % g).card =
        ∑ j : Fin g, cnt j * cnt j := by
      have h1 : (univ.filter fun p : Fin L × Fin L => p.1.val % g = p.2.val % g).card =
          ∑ j : Fin g, (univ.filter fun p : Fin L × Fin L => p.1.val % g = j.val ∧ p.2.val % g = j.val).card := by
        rw [← card_biUnion]
        · congr 1; ext ⟨x, y⟩
          simp only [mem_filter, mem_univ, true_and, mem_biUnion]
          constructor
          · intro h; exact ⟨⟨x.val % g, Nat.mod_lt _ hg⟩, rfl, h.symm⟩
          · rintro ⟨j, h1, h2⟩; exact h1.trans h2.symm
        · intro j1 _ j2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          have e1 := (mem_filter.mp h1).2.1
          have e2 := (mem_filter.mp h2).2.1
          exact hne (Fin.ext (e1.symm.trans e2))
      rw [h1]
      refine sum_congr rfl fun j _ => ?_
      have hprod : (univ.filter fun p : Fin L × Fin L => p.1.val % g = j.val ∧ p.2.val % g = j.val) =
          (univ.filter fun x : Fin L => x.val % g = j.val) ×ˢ (univ.filter fun y : Fin L => y.val % g = j.val) := by
        ext ⟨x, y⟩; simp
      rw [hprod, card_product]
    set t := L / g
    set r := L % g
    have hL_eq : g * t + r = L := Nat.div_add_mod L g
    have hr_lt : r < g := Nat.mod_lt L hg
    have hcnt : ∀ j : Fin g, cnt j = if j.val < r then t + 1 else t := by
      intro j
      dsimp only [cnt]
      split_ifs with hjr
      · conv_rhs => rw [← Fintype.card_fin (t + 1), ← card_univ]
        refine card_bij (fun x _ => (⟨x.val / g, by
            have hx : x.val < g * t + r := by rw [hL_eq]; exact x.isLt
            have hlt : x.val < g * (t + 1) := by nlinarith
            exact Nat.div_lt_of_lt_mul hlt⟩ : Fin (t + 1)))
          (fun _ _ => mem_univ _) ?_ ?_
        · intro x1 hx1 x2 hx2 hdiv
          have hm1 : x1.val % g = j.val := (mem_filter.mp hx1).2
          have hm2 : x2.val % g = j.val := (mem_filter.mp hx2).2
          have hd : x1.val / g = x2.val / g := congrArg Fin.val hdiv
          ext
          rw [← Nat.div_add_mod x1.val g, ← Nat.div_add_mod x2.val g, hd, hm1, hm2]
        · intro q _
          have hlt : q.val * g + j.val < L := by
            have hq : q.val ≤ t := by have := q.isLt; omega
            nlinarith
          refine ⟨⟨q.val * g + j.val, hlt⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          · ext; simp only [mul_comm q.val g, Nat.mul_add_div hg, Nat.div_eq_of_lt j.isLt, add_zero]
      · conv_rhs => rw [← Fintype.card_fin t, ← card_univ]
        refine card_bij (fun x hx => (⟨x.val / g, by
            have hxl : x.val < g * t + r := by rw [hL_eq]; exact x.isLt
            have hmod : x.val % g = j.val := (mem_filter.mp hx).2
            have hdm := Nat.div_add_mod x.val g
            have hge : r ≤ x.val % g := by omega
            have hmul : g * (x.val / g) < g * t := by omega
            exact lt_of_mul_lt_mul_left hmul (Nat.zero_le g)⟩ : Fin t))
          (fun _ _ => mem_univ _) ?_ ?_
        · intro x1 hx1 x2 hx2 hdiv
          have hm1 : x1.val % g = j.val := (mem_filter.mp hx1).2
          have hm2 : x2.val % g = j.val := (mem_filter.mp hx2).2
          have hd : x1.val / g = x2.val / g := congrArg Fin.val hdiv
          ext
          rw [← Nat.div_add_mod x1.val g, ← Nat.div_add_mod x2.val g, hd, hm1, hm2]
        · intro q _
          have hlt : q.val * g + j.val < L := by
            have hq : q.val + 1 ≤ t := q.isLt
            have hj : j.val < g := j.isLt
            nlinarith
          refine ⟨⟨q.val * g + j.val, hlt⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          · ext; simp only [mul_comm q.val g, Nat.mul_add_div hg, Nat.div_eq_of_lt j.isLt, add_zero]
    have hsum_exact : g * ∑ j : Fin g, cnt j * cnt j ≤ L * L + g * g := by
      have hsplit : ∑ j : Fin g, cnt j * cnt j = r * ((t + 1) * (t + 1)) + (g - r) * (t * t) := by
        have h1 : ∀ j : Fin g, cnt j * cnt j = if j.val < r then (t + 1) * (t + 1) else t * t := by
          intro j; rw [hcnt j]; split_ifs <;> rfl
        simp_rw [h1, sum_ite, sum_const, smul_eq_mul]
        have hc1 : (univ.filter fun j : Fin g => j.val < r).card = r := by
          conv_rhs => rw [← Fintype.card_fin r, ← card_univ]
          refine card_bij (fun j hj => (⟨j.val, (mem_filter.mp hj).2⟩ : Fin r))
            (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := r)) h))
            (fun y _ => ⟨⟨y.val, y.isLt.trans hr_lt⟩, by simp [y.isLt], rfl⟩)
        have hc2 : (univ.filter fun j : Fin g => ¬ j.val < r).card = g - r := by
          have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin g))) (p := fun j => j.val < r)
          rw [card_univ, Fintype.card_fin, hc1] at htot; omega
        rw [hc1, hc2]
      rw [hsplit]
      have hcalc : g * (r * ((t + 1) * (t + 1)) + (g - r) * (t * t)) = (g * t + r) * (g * t + r) + r * (g - r) := by
        zify [hr_lt.le]
        ring
      rw [hcalc, hL_eq]
      have hrg : r * (g - r) ≤ g * g := Nat.mul_le_mul hr_lt.le (Nat.sub_le g r)
      omega
    rw [hpair]
    have hrat : ((g : ℚ) * ((∑ j : Fin g, cnt j * cnt j : ℕ) : ℚ)) ≤ (L : ℚ) ^ 2 + (g : ℚ) ^ 2 := by
      have hcast : ((g * ∑ j : Fin g, cnt j * cnt j : ℕ) : ℚ) ≤ ((L * L + g * g : ℕ) : ℚ) := by
        exact_mod_cast hsum_exact
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hcast
      simpa only [sq] using hcast
    calc ((g : ℚ) * ((∑ j : Fin g, cnt j * cnt j : ℕ) : ℚ)) / (L : ℚ) ^ 2
        ≤ ((L : ℚ) ^ 2 + (g : ℚ) ^ 2) / (L : ℚ) ^ 2 := div_le_div_of_nonneg_right hrat (by positivity)
      _ = 1 + (g : ℚ) ^ 2 / (L : ℚ) ^ 2 := by field_simp
  · push Not at hgl
    have hdiag : (univ.filter fun p : Fin L × Fin L => p.1.val % g = p.2.val % g).card = L := by
      conv_rhs => rw [← Fintype.card_fin L, ← card_univ]
      refine card_bij (fun (p : Fin L × Fin L) _ => p.1) (fun _ _ => mem_univ _) ?_ ?_
      · intro p1 hp1 p2 hp2 h1
        have hm1 : p1.1.val % g = p1.2.val % g := (mem_filter.mp hp1).2
        have hm2 : p2.1.val % g = p2.2.val % g := (mem_filter.mp hp2).2
        rw [Nat.mod_eq_of_lt (p1.1.isLt.trans hgl), Nat.mod_eq_of_lt (p1.2.isLt.trans hgl)] at hm1
        rw [Nat.mod_eq_of_lt (p2.1.isLt.trans hgl), Nat.mod_eq_of_lt (p2.2.isLt.trans hgl)] at hm2
        exact Prod.ext h1 (Fin.ext (hm1.symm.trans ((congrArg Fin.val h1).trans hm2)))
      · intro x _
        exact ⟨(x, x), by simp, rfl⟩
    rw [hdiag]
    field_simp
    exact le_rfl

private lemma one_add_pow_sub_one_le (m : ℕ) (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ m - 1 ≤ (m : ℚ) * x * (2 : ℚ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : (1 + x) ^ m ≤ (2 : ℚ) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
    have h1 : (1 + x) ^ (m + 1) - 1 = ((1 + x) ^ m - 1) + x * (1 + x) ^ m := by rw [pow_succ]; ring
    rw [h1]
    have h2 : ((1 + x) ^ m - 1) + x * (1 + x) ^ m ≤ (m : ℚ) * x * (2 : ℚ) ^ m + x * (2 : ℚ) ^ m :=
      add_le_add ih (mul_le_mul_of_nonneg_left hpow hx0)
    have h3 : (m : ℚ) * x * (2 : ℚ) ^ m + x * (2 : ℚ) ^ m = ((m + 1 : ℕ) : ℚ) * x * (2 : ℚ) ^ m := by
      push_cast; ring
    have h4 : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ (m + 1) := by rw [pow_succ]; linarith [show (0 : ℚ) ≤ 2 ^ m by positivity]
    calc ((1 + x) ^ m - 1) + x * (1 + x) ^ m
        ≤ ((m + 1 : ℕ) : ℚ) * x * (2 : ℚ) ^ m := by linarith
      _ ≤ ((m + 1 : ℕ) : ℚ) * x * (2 : ℚ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)

private lemma card_gcd_two_pow (d e : ℕ) (he : e < d) :
    (univ.filter fun δ : ZMod (2 ^ d) => Nat.gcd δ.val (2 ^ d) = 2 ^ e).card = 2 ^ (d - 1 - e) := by
  have hd_eq : 2 ^ d = 2 ^ e * (2 * 2 ^ (d - 1 - e)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hlt_map : ∀ j : Fin (2 ^ (d - 1 - e)), 2 ^ e * (2 * j.val + 1) < 2 ^ d := by
    intro j
    rw [hd_eq]
    have : 2 * j.val + 1 < 2 * 2 ^ (d - 1 - e) := by have := j.isLt; omega
    exact Nat.mul_lt_mul_of_pos_left this (by positivity)
  conv_rhs => rw [← Fintype.card_fin (2 ^ (d - 1 - e)), ← card_univ]
  refine card_bij (fun (δ : ZMod (2 ^ d)) _ => (⟨(δ.val / 2 ^ e) / 2, by
      have hlt : δ.val < 2 ^ e * (2 * 2 ^ (d - 1 - e)) := Nat.lt_of_lt_of_eq δ.val_lt hd_eq
      have hdiv : δ.val / 2 ^ e < 2 * 2 ^ (d - 1 - e) := Nat.div_lt_of_lt_mul hlt
      omega⟩ : Fin (2 ^ (d - 1 - e))))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro δ1 h1 δ2 h2 heq
    have hg1 : Nat.gcd δ1.val (2 ^ d) = 2 ^ e := (mem_filter.mp h1).2
    have hg2 : Nat.gcd δ2.val (2 ^ d) = 2 ^ e := (mem_filter.mp h2).2
    have hd1 : 2 ^ e ∣ δ1.val := hg1 ▸ Nat.gcd_dvd_left _ _
    have hd2 : 2 ^ e ∣ δ2.val := hg2 ▸ Nat.gcd_dvd_left _ _
    have hodd : ∀ δ : ZMod (2 ^ d), Nat.gcd δ.val (2 ^ d) = 2 ^ e → (δ.val / 2 ^ e) % 2 = 1 := by
      intro δ hg
      have hdvd : 2 ^ e ∣ δ.val := hg ▸ Nat.gcd_dvd_left _ _
      by_contra h
      have h2dvd : 2 ∣ δ.val / 2 ^ e := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have h2e1 : 2 ^ (e + 1) ∣ δ.val := by
        obtain ⟨u, hu⟩ := h2dvd
        refine ⟨u, ?_⟩
        rw [pow_succ, mul_assoc, ← hu, Nat.mul_div_cancel' hdvd]
      have h2e1_d : 2 ^ (e + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 (by omega)
      have hdvd_g : 2 ^ (e + 1) ∣ 2 ^ e := hg ▸ Nat.dvd_gcd h2e1 h2e1_d
      have hle := Nat.le_of_dvd (by positivity) hdvd_g
      rw [pow_succ] at hle
      have hpos : 0 < 2 ^ e := by positivity
      omega
    have hodd1 := hodd δ1 hg1
    have hodd2 := hodd δ2 hg2
    have hqeq : (δ1.val / 2 ^ e) / 2 = (δ2.val / 2 ^ e) / 2 := congrArg Fin.val heq
    have hdiv_eq : δ1.val / 2 ^ e = δ2.val / 2 ^ e := by omega
    have hval : δ1.val = δ2.val := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hdiv_eq]
    exact ZMod.val_injective _ hval
  · intro j _
    refine ⟨((2 ^ e * (2 * j.val + 1) : ℕ) : ZMod (2 ^ d)), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, ZMod.val_natCast_of_lt (hlt_map j)]
      rw [hd_eq, Nat.gcd_mul_left]
      have hcop : Nat.Coprime (2 * j.val + 1) (2 * 2 ^ (d - 1 - e)) := by
        have h2 : Nat.Coprime (2 * j.val + 1) 2 := by
          rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr (by omega)
        have hpow : Nat.Coprime (2 * j.val + 1) (2 ^ (d - 1 - e)) := h2.pow_right _
        exact h2.mul_right hpow
      rw [hcop.gcd_eq_one, mul_one]
    · ext
      simp only [ZMod.val_natCast_of_lt (hlt_map j), Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ e)]
      omega

private lemma gcd_zmod_two_pow_mem (d : ℕ) (δ : ZMod (2 ^ d)) :
    ∃ e ≤ d, Nat.gcd δ.val (2 ^ d) = 2 ^ e := by
  have hdvd : Nat.gcd δ.val (2 ^ d) ∣ 2 ^ d := Nat.gcd_dvd_right _ _
  exact (Nat.dvd_prime_pow Nat.prime_two).mp hdvd

/- ### Modular Lemma 1: Cauchy–Schwarz LHL reduction -/

private lemma lhl_cauchy_schwarz {Z : Type} [Fintype Z] [Nonempty Z]
    (q L m : ℕ) [NeZero q] (hL : 0 < L)
    (w : Z → Fin m → ZMod q)
    (V : Z → (Fin m → ZMod q) → ℚ) (hV : ∀ z y, 0 ≤ V z y ∧ V z y ≤ 1) :
    ((𝔼 z : Z, 𝔼 t : ZMod q, 𝔼 f : Fin m → Fin L, V z (fun r => t * w z r + ((f r).val : ZMod q))) -
     (𝔼 z : Z, 𝔼 y : Fin m → ZMod q, V z y)) ^ 2 ≤
      (q : ℚ) ^ m * (𝔼 z : Z, 𝔼 δ : ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
        ∏ r : Fin m, (if δ * w z r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q) then (1 : ℚ) else 0)) - 1 := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hqpos : 0 < q := NeZero.pos q
  let X : Z → ZMod q → (Fin m → Fin L) → (Fin m → ZMod q) := fun z t f r =>
    t * w z r + ((f r).val : ZMod q)
  let p : Z → (Fin m → ZMod q) → ℚ := fun z y =>
    𝔼 t : ZMod q, 𝔼 f : Fin m → Fin L, if X z t f = y then (1 : ℚ) else 0
  have hcard_ym : (Fintype.card (Fin m → ZMod q) : ℚ) = (q : ℚ) ^ m := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hp_sum : ∀ z : Z, (∑ y : Fin m → ZMod q, p z y) = 1 := fun z => by
    dsimp only [p]
    rw [← expect_sum_comm]
    have hinner : ∀ t : ZMod q, (∑ y : Fin m → ZMod q, 𝔼 f : Fin m → Fin L, if X z t f = y then (1 : ℚ) else 0) = 1 := fun t => by
      rw [← expect_sum_comm]
      have h1 : ∀ f : Fin m → Fin L, (∑ y : Fin m → ZMod q, if X z t f = y then (1 : ℚ) else 0) = 1 := fun f => by
        simp
      simp_rw [h1, Fintype.expect_const]
    simp_rw [hinner, Fintype.expect_const]
  have hfresh_p : (𝔼 z : Z, 𝔼 t : ZMod q, 𝔼 f : Fin m → Fin L, V z (X z t f)) =
      𝔼 z : Z, 𝔼 y : Fin m → ZMod q, ((q : ℚ) ^ m * p z y) * V z y := by
    refine expect_congr rfl fun z _ => ?_
    symm
    rw [expect_eq_sum_div_card, card_univ, hcard_ym]
    have hqmp : (q : ℚ) ^ m ≠ 0 := by positivity
    have h1 : (∑ y : Fin m → ZMod q, ((q : ℚ) ^ m * p z y) * V z y) / (q : ℚ) ^ m =
        ∑ y : Fin m → ZMod q, p z y * V z y := by
      rw [sum_div]
      refine sum_congr rfl fun y _ => by field_simp
    rw [h1]
    dsimp only [p]
    simp_rw [expect_mul]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun t _ => ?_
    rw [← expect_sum_comm]
    refine expect_congr rfl fun f _ => ?_
    simp [X]
  have hdiff_eq : (𝔼 z : Z, 𝔼 t : ZMod q, 𝔼 f : Fin m → Fin L, V z (X z t f)) -
      (𝔼 z : Z, 𝔼 y : Fin m → ZMod q, V z y) =
      𝔼 pzy : Z × (Fin m → ZMod q), ((q : ℚ) ^ m * p pzy.1 pzy.2 - 1) * V pzy.1 pzy.2 := by
    rw [hfresh_p, expect_prod_eq, ← expect_sub_distrib]
    refine expect_congr rfl fun z _ => ?_
    rw [← expect_sub_distrib]
    refine expect_congr rfl fun y _ => by ring
  have hcs : ((𝔼 z : Z, 𝔼 t : ZMod q, 𝔼 f : Fin m → Fin L, V z (X z t f)) -
      (𝔼 z : Z, 𝔼 y : Fin m → ZMod q, V z y)) ^ 2 ≤
      𝔼 z : Z, ((q : ℚ) ^ m * (∑ y : Fin m → ZMod q, (p z y) ^ 2) - 1) := by
    rw [hdiff_eq]
    have h1 := cauchy_schwarz_expect
      (fun pzy : Z × (Fin m → ZMod q) => (q : ℚ) ^ m * p pzy.1 pzy.2 - 1)
      (fun pzy : Z × (Fin m → ZMod q) => V pzy.1 pzy.2)
    have hVsq : (𝔼 pzy : Z × (Fin m → ZMod q), (V pzy.1 pzy.2) ^ 2) ≤ 1 := by
      refine (expect_le_expect (g := fun _ => (1 : ℚ)) fun pzy _ => ?_).trans_eq (Fintype.expect_const _)
      have hb := hV pzy.1 pzy.2
      nlinarith
    have hnonneg : 0 ≤ 𝔼 pzy : Z × (Fin m → ZMod q), ((q : ℚ) ^ m * p pzy.1 pzy.2 - 1) ^ 2 :=
      expect_nonneg fun _ _ => sq_nonneg _
    have h2 : (𝔼 pzy : Z × (Fin m → ZMod q), ((q : ℚ) ^ m * p pzy.1 pzy.2 - 1) * V pzy.1 pzy.2) ^ 2 ≤
        𝔼 pzy : Z × (Fin m → ZMod q), ((q : ℚ) ^ m * p pzy.1 pzy.2 - 1) ^ 2 :=
      h1.trans ((mul_le_mul_of_nonneg_left hVsq hnonneg).trans_eq (mul_one _))
    refine h2.trans_eq ?_
    rw [expect_prod_eq]
    refine expect_congr rfl fun z _ => ?_
    have hexp : ∀ y : Fin m → ZMod q,
        ((q : ℚ) ^ m * p z y - 1) ^ 2 = ((q : ℚ) ^ m) ^ 2 * (p z y) ^ 2 - 2 * (q : ℚ) ^ m * p z y + 1 :=
      fun _ => by ring
    simp_rw [hexp]
    rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const]
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, hcard_ym]
    rw [← mul_sum, ← mul_sum, hp_sum z]
    have hqmp : (q : ℚ) ^ m ≠ 0 := by positivity
    field_simp
    ring
  have hcol_z : ∀ z : Z, (∑ y : Fin m → ZMod q, (p z y) ^ 2) =
      𝔼 δ : ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
        ∏ r : Fin m, (if δ * w z r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q) then (1 : ℚ) else 0) := by
    intro z
    have hsq_p : ∀ y : Fin m → ZMod q, (p z y) ^ 2 =
        𝔼 t1 : ZMod q, 𝔼 t2 : ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
          if X z t1 f1 = y ∧ X z t2 f2 = y then (1 : ℚ) else 0 := by
      intro y
      rw [sq]
      dsimp only [p]
      rw [expect_mul]
      refine expect_congr rfl fun t1 _ => ?_
      rw [mul_expect]
      refine expect_congr rfl fun t2 _ => ?_
      rw [expect_mul]
      refine expect_congr rfl fun f1 _ => ?_
      rw [mul_expect]
      refine expect_congr rfl fun f2 _ => ?_
      split_ifs <;> simp_all
    simp_rw [hsq_p]
    rw [← expect_sum_comm]
    have hswap1 : ∀ t1 : ZMod q,
        (∑ y : Fin m → ZMod q, 𝔼 t2 : ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
            if X z t1 f1 = y ∧ X z t2 f2 = y then (1 : ℚ) else 0) =
        𝔼 δ : ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
          ∏ r : Fin m, (if δ * w z r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q) then (1 : ℚ) else 0) := by
      intro t1
      rw [← expect_sum_comm]
      rw [← Fintype.expect_equiv (Equiv.subLeft t1) _ _ (fun _ => rfl)]
      refine expect_congr rfl fun δ _ => ?_
      rw [← expect_sum_comm]
      refine expect_congr rfl fun f1 _ => ?_
      rw [← expect_sum_comm]
      refine expect_congr rfl fun f2 _ => ?_
      have hsum_y : (∑ y : Fin m → ZMod q, if X z t1 f1 = y ∧ X z (t1 - δ) f2 = y then (1 : ℚ) else 0) =
          if X z t1 f1 = X z (t1 - δ) f2 then (1 : ℚ) else 0 := by
        have h1 : ∀ y, (if X z t1 f1 = y ∧ X z (t1 - δ) f2 = y then (1 : ℚ) else 0) =
            if y = X z t1 f1 then (if X z t1 f1 = X z (t1 - δ) f2 then (1 : ℚ) else 0) else 0 := by
          intro y; split_ifs <;> simp_all
        simp only [h1, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [Equiv.subLeft_apply, hsum_y]
      have hiff : X z t1 f1 = X z (t1 - δ) f2 ↔
          ∀ r : Fin m, δ * w z r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q) := by
        constructor
        · intro h r
          have hr := congrFun h r
          dsimp only [X] at hr
          linear_combination hr
        · intro h
          funext r
          have hr := h r
          dsimp only [X]
          linear_combination hr
      by_cases hcond : ∀ r : Fin m, δ * w z r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q)
      · rw [if_pos (hiff.mpr hcond)]
        symm
        exact prod_eq_one fun r _ => if_pos (hcond r)
      · rw [if_neg (mt hiff.mp hcond)]
        push Not at hcond
        obtain ⟨r0, hr0⟩ := hcond
        symm
        exact prod_eq_zero (mem_univ r0) (if_neg hr0)
    simp_rw [hswap1, Fintype.expect_const]
  refine hcs.trans_eq ?_
  rw [expect_sub_distrib, Fintype.expect_const, ← mul_expect]
  simp_rw [hcol_z]

/- ### Modular Lemma 2: Per-`δ` factored collision bound -/

private lemma uniform_collision_bound (d m : ℕ) (hd : 4 ≤ d) (hm : m ≤ d) :
    let q := 2 ^ d
    let L := q / (16 * d) + 1
    (q : ℚ) ^ m * (𝔼 δ : ZMod q, 𝔼 w : Fin m → ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
      ∏ r : Fin m, (if δ * w r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q) then (1 : ℚ) else 0)) - 1 ≤
      (16 * (d : ℚ)) ^ (m + 2) / (q : ℚ) := by
  classical
  intro q L
  have hqpos : 0 < q := by positivity
  have hLpos : 0 < L := Nat.succ_pos _
  have : Nonempty (Fin L) := ⟨⟨0, hLpos⟩⟩
  let cFac : ZMod q → ℚ := fun δ =>
    (q : ℚ) * (𝔼 w0 : ZMod q, 𝔼 x : Fin L, 𝔼 y : Fin L,
      if δ * w0 = ((y.val : ℕ) : ZMod q) - ((x.val : ℕ) : ZMod q) then (1 : ℚ) else 0)
  have hfactor : (q : ℚ) ^ m * (𝔼 δ : ZMod q, 𝔼 w : Fin m → ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
        ∏ r : Fin m, (if δ * w r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q) then (1 : ℚ) else 0)) =
      𝔼 δ : ZMod q, (cFac δ) ^ m := by
    rw [mul_expect]
    refine expect_congr rfl fun δ _ => ?_
    have hfac : (𝔼 w : Fin m → ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
          ∏ r : Fin m, (if δ * w r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q) then (1 : ℚ) else 0)) =
        (𝔼 w0 : ZMod q, 𝔼 x : Fin L, 𝔼 y : Fin L,
          if δ * w0 = ((y.val : ℕ) : ZMod q) - ((x.val : ℕ) : ZMod q) then (1 : ℚ) else 0) ^ m := by
      let eTrip : (Fin m → ZMod q × Fin L × Fin L) ≃ (Fin m → ZMod q) × (Fin m → Fin L) × (Fin m → Fin L) :=
        { toFun := fun g => (fun r => (g r).1, fun r => (g r).2.1, fun r => (g r).2.2)
          invFun := fun ⟨w, f1, f2⟩ r => (w r, f1 r, f2 r)
          left_inv := fun g => by funext r; rfl
          right_inv := fun ⟨w, f1, f2⟩ => rfl }
      have h1 : (𝔼 w : Fin m → ZMod q, 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
            ∏ r : Fin m, (if δ * w r = ((f2 r).val : ZMod q) - ((f1 r).val : ZMod q) then (1 : ℚ) else 0)) =
          𝔼 g : Fin m → ZMod q × Fin L × Fin L,
            ∏ r : Fin m, (if δ * (g r).1 = (((g r).2.2).val : ZMod q) - (((g r).2.1).val : ZMod q) then (1 : ℚ) else 0) := by
        symm
        refine (Fintype.expect_equiv eTrip _
          (fun p => ∏ r : Fin m, (if δ * p.1 r = ((p.2.2 r).val : ZMod q) - ((p.2.1 r).val : ZMod q) then (1 : ℚ) else 0))
          (fun _ => rfl)).trans ?_
        rw [expect_prod_eq]
        refine expect_congr rfl fun w _ => ?_
        rw [expect_prod_eq]
      have h2 : (𝔼 g : Fin m → ZMod q × Fin L × Fin L,
            ∏ r : Fin m, (if δ * (g r).1 = (((g r).2.2).val : ZMod q) - (((g r).2.1).val : ZMod q) then (1 : ℚ) else 0)) =
          (𝔼 p : ZMod q × Fin L × Fin L,
            if δ * p.1 = (p.2.2.val : ZMod q) - (p.2.1.val : ZMod q) then (1 : ℚ) else 0) ^ m := by
        rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
            Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_pow]
        congr 1
        rw [← Fintype.prod_sum (fun (_ : Fin m) (p : ZMod q × Fin L × Fin L) =>
          if δ * p.1 = (p.2.2.val : ZMod q) - (p.2.1.val : ZMod q) then (1 : ℚ) else 0)]
        rw [prod_const, card_univ, Fintype.card_fin]
      rw [h1, h2]
      congr 1
      rw [expect_prod_eq]
      refine expect_congr rfl fun w0 _ => ?_
      rw [expect_prod_eq]
    rw [hfac, ← mul_pow]
  rw [hfactor]
  have hcFac_bound : ∀ δ : ZMod q,
      let g := Nat.gcd δ.val q
      cFac δ ≤ if g ≤ L then 1 + (g : ℚ) ^ 2 / (L : ℚ) ^ 2 else (g : ℚ) / (L : ℚ) := by
    intro δ g
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right δ.val hqpos
    have hgdvd : g ∣ q := Nat.gcd_dvd_right δ.val q
    have hc_eq : cFac δ =
        ((g : ℚ) * ((univ.filter fun p : Fin L × Fin L => p.1.val % g = p.2.val % g).card : ℚ)) / (L : ℚ) ^ 2 := by
      dsimp only [cFac]
      rw [expect_comm]
      have hinner : ∀ x : Fin L,
          (𝔼 w0 : ZMod q, 𝔼 y : Fin L, if δ * w0 = ((y.val : ℕ) : ZMod q) - ((x.val : ℕ) : ZMod q) then (1 : ℚ) else 0) =
          𝔼 y : Fin L, (if x.val % g = y.val % g then (g : ℚ) else 0) / (q : ℚ) := fun x => by
        rw [expect_comm]
        refine expect_congr rfl fun y _ => ?_
        rw [expect_eq_sum_div_card, card_univ, ZMod.card]
        congr 1
        rw [sum_boole, card_mul_eq_zmod δ (((y.val : ℕ) : ZMod q) - ((x.val : ℕ) : ZMod q))]
        have hiff := gcd_dvd_sub_iff (q := q) hgdvd x.val y.val
        by_cases hm : x.val % g = y.val % g
        · rw [if_pos (hiff.mpr hm), if_pos hm]
        · rw [if_neg (mt hiff.mp hm), if_neg hm]; norm_num
      simp_rw [hinner]
      rw [← expect_prod_eq (f := fun p : Fin L × Fin L => (if p.1.val % g = p.2.val % g then (g : ℚ) else 0) / (q : ℚ))]
      rw [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq]
      rw [← sum_div]
      have hsum_g : (∑ p : Fin L × Fin L, if p.1.val % g = p.2.val % g then (g : ℚ) else 0) =
          (g : ℚ) * ((univ.filter fun p : Fin L × Fin L => p.1.val % g = p.2.val % g).card : ℚ) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_g]
      have hqne : (q : ℚ) ≠ 0 := by positivity
      field_simp
    rw [hc_eq]
    exact mod_collision_sum_le L g hLpos hgpos
  have hcFac_nonneg : ∀ δ : ZMod q, 0 ≤ cFac δ := fun δ => by
    dsimp only [cFac]
    exact mul_nonneg (by positivity) (expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hq_div_L : (q : ℚ) / (L : ℚ) ≤ 16 * (d : ℚ) := by
    have hLpos' : (0 : ℚ) < L := by exact_mod_cast hLpos
    rw [div_le_iff₀ hLpos']
    have hnat : q ≤ 16 * d * L := by
      dsimp only [L]
      have hdm := Nat.div_add_mod q (16 * d)
      have hmod := Nat.mod_lt q (by omega : 0 < 16 * d)
      nlinarith
    exact_mod_cast hnat
  have h16d_ge2 : (2 : ℚ) ≤ 16 * (d : ℚ) := by
    have : (4 : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have hL_lt_q : L < q := by
    dsimp only [L, q]
    have h2 : 2 ^ d / (16 * d) ≤ 2 ^ d / 2 := Nat.div_le_div_left (by omega) (by decide)
    have h3 : 16 ≤ 2 ^ d := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  let E : ℕ → Finset (ZMod q) := fun e => univ.filter fun δ : ZMod q => Nat.gcd δ.val q = 2 ^ e
  have hpart : (∑ δ : ZMod q, ((cFac δ) ^ m - 1)) =
      ((cFac 0) ^ m - 1) + ∑ e ∈ range d, ∑ δ ∈ E e, ((cFac δ) ^ m - 1) := by
    have h0 : E d = {0} := by
      ext δ
      simp only [E, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        have hdvd : q ∣ δ.val := by
          have h1 := Nat.gcd_dvd_left δ.val q
          rwa [h] at h1
        have hlt : δ.val < q := δ.val_lt
        have hz : δ.val = 0 := by
          rcases Nat.eq_zero_or_pos δ.val with h0 | hpos
          · exact h0
          · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
        exact ZMod.val_injective q (by simpa using hz)
      · intro h; subst h; simp [q]
    have hunion : (univ : Finset (ZMod q)) = (range (d + 1)).biUnion E := by
      ext δ
      simp only [mem_univ, true_iff, mem_biUnion, mem_range, E, mem_filter, true_and]
      obtain ⟨e, hed, heq⟩ := gcd_zmod_two_pow_mem d δ
      exact ⟨e, by omega, heq⟩
    have hdisj : Set.PairwiseDisjoint (range (d + 1) : Set ℕ) E := by
      intro e1 _ e2 _ hne
      change Disjoint (E e1) (E e2)
      rw [Finset.disjoint_left]
      intro δ h1 h2
      have eq1 := (mem_filter.mp h1).2
      have eq2 := (mem_filter.mp h2).2
      exact hne (Nat.pow_right_injective (by decide : 1 < 2) (eq1.symm.trans eq2))
    conv_lhs => rw [hunion]
    rw [sum_biUnion hdisj, sum_range_succ, h0, sum_singleton, add_comm]
  have hterm0 : (cFac 0) ^ m - 1 ≤ (16 * (d : ℚ)) ^ m := by
    have h0 := hcFac_bound 0
    dsimp only at h0
    have hgcd0 : Nat.gcd (0 : ZMod q).val q = q := by simp [q]
    rw [hgcd0, if_neg (by omega : ¬ q ≤ L)] at h0
    have h1 : cFac 0 ≤ 16 * (d : ℚ) := h0.trans hq_div_L
    have h2 : (cFac 0) ^ m ≤ (16 * (d : ℚ)) ^ m := pow_le_pow_left₀ (hcFac_nonneg 0) h1 m
    linarith
  have hterm_e : ∀ e ∈ range d,
      (∑ δ ∈ E e, ((cFac δ) ^ m - 1)) ≤
        if 2 ^ e ≤ L then ((q : ℚ) * (m : ℚ) * (2 : ℚ) ^ m / (2 * (L : ℚ) ^ 2)) * (2 : ℚ) ^ e
        else (q : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ)) := by
    intro e he
    have hed : e < d := mem_range.mp he
    have hcardE : (E e).card = 2 ^ (d - 1 - e) := card_gcd_two_pow d e hed
    have hcardE_q : ((E e).card : ℚ) = (q : ℚ) / (2 * (2 : ℚ) ^ e) := by
      rw [hcardE]
      have hnat : 2 ^ (d - 1 - e) * (2 * 2 ^ e) = q := by
        dsimp only [q]
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hrat : ((2 ^ (d - 1 - e) : ℕ) : ℚ) * (2 * (2 : ℚ) ^ e) = (q : ℚ) := by
        exact_mod_cast hnat
      have hne : (2 : ℚ) * (2 : ℚ) ^ e ≠ 0 := by positivity
      rw [eq_div_iff hne]; exact hrat
    split_ifs with hle
    · have hper : ∀ δ ∈ E e, (cFac δ) ^ m - 1 ≤ (m : ℚ) * ((2 : ℚ) ^ e / (L : ℚ)) ^ 2 * (2 : ℚ) ^ m := by
        intro δ hδ
        have hgcd : Nat.gcd δ.val q = 2 ^ e := (mem_filter.mp hδ).2
        have hb := hcFac_bound δ
        dsimp only at hb
        rw [hgcd, if_pos hle] at hb
        have hx0 : (0 : ℚ) ≤ ((2 : ℚ) ^ e / (L : ℚ)) ^ 2 := by positivity
        have hx1 : ((2 : ℚ) ^ e / (L : ℚ)) ^ 2 ≤ 1 := by
          have h1 : (2 : ℚ) ^ e / (L : ℚ) ≤ 1 := (div_le_one (by exact_mod_cast hLpos)).mpr (by exact_mod_cast hle)
          nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ e / (L : ℚ) by positivity]
        have hpow : (cFac δ) ^ m ≤ (1 + ((2 : ℚ) ^ e / (L : ℚ)) ^ 2) ^ m := by
          have hb' : cFac δ ≤ 1 + ((2 : ℚ) ^ e / (L : ℚ)) ^ 2 := by simpa [div_pow] using hb
          exact pow_le_pow_left₀ (hcFac_nonneg δ) hb' m
        linarith [one_add_pow_sub_one_le m (((2 : ℚ) ^ e / (L : ℚ)) ^ 2) hx0 hx1]
      calc ∑ δ ∈ E e, ((cFac δ) ^ m - 1)
          ≤ ∑ _δ ∈ E e, ((m : ℚ) * ((2 : ℚ) ^ e / (L : ℚ)) ^ 2 * (2 : ℚ) ^ m) := sum_le_sum hper
        _ = ((E e).card : ℚ) * ((m : ℚ) * ((2 : ℚ) ^ e / (L : ℚ)) ^ 2 * (2 : ℚ) ^ m) := by
            rw [sum_const, nsmul_eq_mul]
        _ = ((q : ℚ) * (m : ℚ) * (2 : ℚ) ^ m / (2 * (L : ℚ) ^ 2)) * (2 : ℚ) ^ e := by
            rw [hcardE_q]; field_simp
    · push Not at hle
      have hper : ∀ δ ∈ E e, (cFac δ) ^ m - 1 ≤ (16 * (d : ℚ)) ^ m := by
        intro δ hδ
        have hgcd : Nat.gcd δ.val q = 2 ^ e := (mem_filter.mp hδ).2
        have hb := hcFac_bound δ
        dsimp only at hb
        rw [hgcd, if_neg (by omega : ¬ 2 ^ e ≤ L)] at hb
        have h2e_le : ((2 ^ e : ℕ) : ℚ) ≤ (q : ℚ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hed.le
        have hle16 : cFac δ ≤ 16 * (d : ℚ) :=
          hb.trans ((div_le_div_of_nonneg_right h2e_le (by positivity)).trans hq_div_L)
        have hpow : (cFac δ) ^ m ≤ (16 * (d : ℚ)) ^ m := pow_le_pow_left₀ (hcFac_nonneg δ) hle16 m
        linarith
      calc ∑ δ ∈ E e, ((cFac δ) ^ m - 1)
          ≤ ∑ _δ ∈ E e, (16 * (d : ℚ)) ^ m := sum_le_sum hper
        _ = ((E e).card : ℚ) * (16 * (d : ℚ)) ^ m := by rw [sum_const, nsmul_eq_mul]
        _ = ((q : ℚ) / (2 * (2 : ℚ) ^ e)) * (16 * (d : ℚ)) ^ m := by rw [hcardE_q]
        _ ≤ ((q : ℚ) / (2 * (L : ℚ))) * (16 * (d : ℚ)) ^ m := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            have : (L : ℚ) ≤ (2 : ℚ) ^ e := by exact_mod_cast hle.le
            linarith
        _ = (q : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ)) := by ring
  have hsum_small : ∑ e ∈ (range d).filter (fun e => 2 ^ e ≤ L), (2 : ℚ) ^ e ≤ 2 * (L : ℚ) := by
    by_cases hemp : ((range d).filter (fun e => 2 ^ e ≤ L)).Nonempty
    · let emax := ((range d).filter (fun e => 2 ^ e ≤ L)).max' hemp
      have hmem : emax ∈ (range d).filter (fun e => 2 ^ e ≤ L) := max'_mem _ hemp
      have hemax_le : 2 ^ emax ≤ L := (mem_filter.mp hmem).2
      have hsub : (range d).filter (fun e => 2 ^ e ≤ L) ⊆ range (emax + 1) := by
        intro e he
        have hle := le_max' _ e he
        exact mem_range.mpr (by omega)
      have hgeom : (∑ e ∈ range (emax + 1), (2 : ℚ) ^ e) = (2 : ℚ) ^ (emax + 1) - 1 := by
        clear hmem hemax_le hsub
        induction emax with
        | zero => norm_num
        | succ k ih =>
          rw [sum_range_succ, ih, pow_succ, pow_succ]; ring
      calc ∑ e ∈ (range d).filter (fun e => 2 ^ e ≤ L), (2 : ℚ) ^ e
          ≤ ∑ e ∈ range (emax + 1), (2 : ℚ) ^ e := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (2 : ℚ) ^ (emax + 1) - 1 := hgeom
        _ ≤ 2 * (2 : ℚ) ^ emax := by rw [pow_succ]; linarith
        _ ≤ 2 * (L : ℚ) := by
            have : (2 : ℚ) ^ emax ≤ (L : ℚ) := by exact_mod_cast hemax_le
            linarith
    · rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty]; positivity
  have hsum_e_le : (∑ e ∈ range d, ∑ δ ∈ E e, ((cFac δ) ^ m - 1)) ≤
      (q : ℚ) * ((m : ℚ) * (2 : ℚ) ^ m / (L : ℚ)) + (q : ℚ) * ((d : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ))) := by
    have h1 := sum_le_sum hterm_e
    rw [sum_ite] at h1
    have hA : (∑ e ∈ (range d).filter (fun e => 2 ^ e ≤ L),
          ((q : ℚ) * (m : ℚ) * (2 : ℚ) ^ m / (2 * (L : ℚ) ^ 2)) * (2 : ℚ) ^ e) ≤
        (q : ℚ) * ((m : ℚ) * (2 : ℚ) ^ m / (L : ℚ)) := by
      rw [← mul_sum]
      calc ((q : ℚ) * (m : ℚ) * (2 : ℚ) ^ m / (2 * (L : ℚ) ^ 2)) *
            (∑ e ∈ (range d).filter (fun e => 2 ^ e ≤ L), (2 : ℚ) ^ e)
          ≤ ((q : ℚ) * (m : ℚ) * (2 : ℚ) ^ m / (2 * (L : ℚ) ^ 2)) * (2 * (L : ℚ)) :=
            mul_le_mul_of_nonneg_left hsum_small (by positivity)
        _ = (q : ℚ) * ((m : ℚ) * (2 : ℚ) ^ m / (L : ℚ)) := by
            have hLne : (L : ℚ) ≠ 0 := by exact_mod_cast hLpos.ne'
            field_simp
    have hB : (∑ _e ∈ (range d).filter (fun e => ¬ 2 ^ e ≤ L),
          (q : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ))) ≤
        (q : ℚ) * ((d : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ))) := by
      rw [sum_const, nsmul_eq_mul]
      have hcard : (((range d).filter (fun e => ¬ 2 ^ e ≤ L)).card : ℚ) ≤ (d : ℚ) := by
        exact_mod_cast (card_filter_le _ _).trans_eq (card_range d)
      calc (((range d).filter (fun e => ¬ 2 ^ e ≤ L)).card : ℚ) *
            ((q : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ)))
          ≤ (d : ℚ) * ((q : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (q : ℚ) * ((d : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ))) := by ring
    exact h1.trans (add_le_add hA hB)
  have hrew : (𝔼 δ : ZMod q, (cFac δ) ^ m) - 1 = (∑ δ : ZMod q, ((cFac δ) ^ m - 1)) / (q : ℚ) := by
    have hc1 : (1 : ℚ) = 𝔼 _δ : ZMod q, (1 : ℚ) := (Fintype.expect_const _).symm
    conv_lhs => rw [hc1, ← expect_sub_distrib, expect_eq_sum_div_card, card_univ, ZMod.card]
  rw [hrew, hpart]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm_le_d : (m : ℚ) ≤ (d : ℚ) := by exact_mod_cast hm
  have h2m_le : (2 : ℚ) ^ m ≤ (16 * (d : ℚ)) ^ m := pow_le_pow_left₀ (by norm_num) h16d_ge2 m
  have ht1 : (q : ℚ) * ((m : ℚ) * (2 : ℚ) ^ m / (L : ℚ)) ≤ 16 * (d : ℚ) ^ 2 * (16 * (d : ℚ)) ^ m := by
    calc (q : ℚ) * ((m : ℚ) * (2 : ℚ) ^ m / (L : ℚ))
        = ((q : ℚ) / (L : ℚ)) * (m : ℚ) * (2 : ℚ) ^ m := by ring
      _ ≤ (16 * (d : ℚ)) * (d : ℚ) * (16 * (d : ℚ)) ^ m := by
          have hA : ((q : ℚ) / (L : ℚ)) * (m : ℚ) ≤ (16 * (d : ℚ)) * (d : ℚ) :=
            mul_le_mul hq_div_L hm_le_d (by positivity) (by positivity)
          exact mul_le_mul hA h2m_le (by positivity) (by positivity)
      _ = 16 * (d : ℚ) ^ 2 * (16 * (d : ℚ)) ^ m := by ring
  have ht2 : (q : ℚ) * ((d : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ))) ≤ 8 * (d : ℚ) ^ 2 * (16 * (d : ℚ)) ^ m := by
    calc (q : ℚ) * ((d : ℚ) * (16 * (d : ℚ)) ^ m / (2 * (L : ℚ)))
        = ((q : ℚ) / (L : ℚ)) * ((d : ℚ) / 2) * (16 * (d : ℚ)) ^ m := by ring
      _ ≤ (16 * (d : ℚ)) * ((d : ℚ) / 2) * (16 * (d : ℚ)) ^ m := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq_div_L (by positivity)
      _ = 8 * (d : ℚ) ^ 2 * (16 * (d : ℚ)) ^ m := by ring
  have hd1 : (1 : ℚ) ≤ (d : ℚ) ^ 2 := by
    have : (4 : ℚ) ≤ d := by exact_mod_cast hd
    nlinarith
  calc ((cFac 0) ^ m - 1) + ∑ e ∈ range d, ∑ δ ∈ E e, ((cFac δ) ^ m - 1)
      ≤ (16 * (d : ℚ)) ^ m + (16 * (d : ℚ) ^ 2 * (16 * (d : ℚ)) ^ m + 8 * (d : ℚ) ^ 2 * (16 * (d : ℚ)) ^ m) :=
        add_le_add hterm0 (hsum_e_le.trans (add_le_add ht1 ht2))
    _ = (1 + 24 * (d : ℚ) ^ 2) * (16 * (d : ℚ)) ^ m := by ring
    _ ≤ (256 * (d : ℚ) ^ 2) * (16 * (d : ℚ)) ^ m := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    _ = (16 * (d : ℚ)) ^ (m + 2) := by rw [pow_add, pow_two]; ring

/- ### Modular Lemma 3: Uniformity of `m` disjoint `d`-bit weight blocks in `Z` -/

private lemma expect_wt_block_uniform (n c d a m : ℕ) (hd : 0 < d) (hfit : 2 * d + 2 * d * d ≤ n)
    (ham : a + m ≤ 2 * d)
    (G : (Fin m → ZMod (2 ^ d)) → ℚ) :
    let Z := (Fin n → Bool) × (Fin c → Bool)
    let wt := fun (z : Z) (i : Fin (2 * d)) =>
      let bits := (List.ofFn z.1).drop (2 * d)
      ((∑ j ∈ range d, (bits[i.val * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d))
    (𝔼 z : Z, G (fun r : Fin m => wt z ⟨a + r.val, by have := r.isLt; omega⟩)) =
    𝔼 w : Fin m → ZMod (2 ^ d), G w := by
  intro Z wt
  have hfit_r : ∀ (r : Fin m) (j : ℕ), j < d → 2 * d + (a + r.val) * d + j < n := by
    intro r j hj
    have hr : a + r.val + 1 ≤ 2 * d := by have := r.isLt; omega
    have hmul : (a + r.val + 1) * d ≤ 2 * d * d := Nat.mul_le_mul_right d hr
    nlinarith
  let extractBlk : Z → (Fin m → ZMod (2 ^ d)) := fun z r =>
    wt z ⟨a + r.val, by have := r.isLt; omega⟩
  let replaceBlk : Z → (Fin m → ZMod (2 ^ d)) → Z := fun z w =>
    ((fun idx : Fin n =>
        if h : 2 * d + a * d ≤ idx.val ∧ idx.val < 2 * d + (a + m) * d then
          let r : Fin m := ⟨(idx.val - (2 * d + a * d)) / d, by
            have hadd : (a + m) * d = a * d + m * d := add_mul a m d
            have hlt : idx.val - (2 * d + a * d) < d * m := by
              have hlt' : idx.val - (2 * d + a * d) < m * d := by omega
              rw [mul_comm m d] at hlt'
              exact hlt'
            exact Nat.div_lt_of_lt_mul hlt⟩
          let j : Fin d := ⟨(idx.val - (2 * d + a * d)) % d, Nat.mod_lt _ hd⟩
          (bitsEquivZMod d).symm (w r) j
        else z.1 idx), z.2)
  have hwt_eq_equiv : ∀ (z : Z) (r : Fin m),
      wt z ⟨a + r.val, by have := r.isLt; omega⟩ =
        bitsEquivZMod d (fun j : Fin d => z.1 ⟨2 * d + (a + r.val) * d + j.val, hfit_r r j.val j.isLt⟩) := by
    intro z r
    dsimp only [wt, bitsEquivZMod]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hjd : j < d := mem_range.mp hj
    have hidx : 2 * d + ((a + r.val) * d + j) < n := by have := hfit_r r j hjd; omega
    rw [List.getElem?_drop, List.getElem?_ofFn]
    simp only [hidx, ↓reduceDIte, hjd, Option.getD_some]
    have heq : (⟨2 * d + ((a + r.val) * d + j), hidx⟩ : Fin n) = ⟨2 * d + (a + r.val) * d + j, hfit_r r j hjd⟩ := by
      ext; dsimp only; omega
    rw [heq]
  have hrep_idem : ∀ (z : Z) (w1 w2 : Fin m → ZMod (2 ^ d)),
      replaceBlk (replaceBlk z w1) w2 = replaceBlk z w2 := by
    intro z w1 w2
    refine Prod.ext (funext fun idx => ?_) rfl
    dsimp only [replaceBlk]
    split_ifs <;> rfl
  have hext_rep : ∀ (z : Z) (w : Fin m → ZMod (2 ^ d)), extractBlk (replaceBlk z w) = w := by
    intro z w
    funext r
    dsimp only [extractBlk]
    rw [hwt_eq_equiv]
    have hfun : (fun j : Fin d => (replaceBlk z w).1 ⟨2 * d + (a + r.val) * d + j.val, hfit_r r j.val j.isLt⟩) =
        (bitsEquivZMod d).symm (w r) := by
      funext j
      dsimp only [replaceBlk]
      have hcond : 2 * d + a * d ≤ 2 * d + (a + r.val) * d + j.val ∧
          2 * d + (a + r.val) * d + j.val < 2 * d + (a + m) * d := by
        have hr : r.val + 1 ≤ m := r.isLt
        have hj : j.val < d := j.isLt
        constructor <;> nlinarith
      simp only [hcond, and_self, ↓reduceDIte]
      have hsub : 2 * d + (a + r.val) * d + j.val - (2 * d + a * d) = r.val * d + j.val := by
        have : (a + r.val) * d = a * d + r.val * d := add_mul a r.val d
        omega
      have hdiv : (2 * d + (a + r.val) * d + j.val - (2 * d + a * d)) / d = r.val := by
        rw [hsub, mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (2 * d + (a + r.val) * d + j.val - (2 * d + a * d)) % d = j.val := by
        rw [hsub, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hr_eq : ∀ hlt, (⟨(2 * d + (a + r.val) * d + j.val - (2 * d + a * d)) / d, hlt⟩ : Fin m) = r :=
        fun _ => Fin.ext hdiv
      have hj_eq : ∀ hlt, (⟨(2 * d + (a + r.val) * d + j.val - (2 * d + a * d)) % d, hlt⟩ : Fin d) = j :=
        fun _ => Fin.ext hmod
      rw [hr_eq, hj_eq]
    rw [hfun, Equiv.apply_symm_apply]
  have hrep_ext : ∀ z : Z, replaceBlk z (extractBlk z) = z := by
    intro z
    refine Prod.ext (funext fun idx => ?_) rfl
    dsimp only [replaceBlk]
    split_ifs with h
    · set off := idx.val - (2 * d + a * d)
      set r0 : Fin m := ⟨off / d, by
        have hadd : (a + m) * d = a * d + m * d := add_mul a m d
        have hlt : off < d * m := by
          have : off < m * d := by dsimp only [off]; omega
          rwa [mul_comm]
        exact Nat.div_lt_of_lt_mul hlt⟩
      set j0 : Fin d := ⟨off % d, Nat.mod_lt _ hd⟩
      dsimp only [extractBlk]
      rw [hwt_eq_equiv, Equiv.symm_apply_apply]
      have hidx_eq : 2 * d + (a + r0.val) * d + j0.val = idx.val := by
        have hdm := Nat.div_add_mod off d
        have hmul : (a + r0.val) * d = a * d + r0.val * d := add_mul a r0.val d
        have : r0.val * d + j0.val = off := by dsimp only [r0, j0]; linarith
        omega
      exact congrArg z.1 (Fin.ext hidx_eq)
    · rfl
  let sw : Z × (Fin m → ZMod (2 ^ d)) ≃ Z × (Fin m → ZMod (2 ^ d)) :=
    { toFun := fun ⟨z, w⟩ => (replaceBlk z w, extractBlk z)
      invFun := fun ⟨z, w⟩ => (replaceBlk z w, extractBlk z)
      left_inv := fun ⟨z, w⟩ => by dsimp only; exact Prod.ext (by rw [hrep_idem, hrep_ext]) (hext_rep z w)
      right_inv := fun ⟨z, w⟩ => by dsimp only; exact Prod.ext (by rw [hrep_idem, hrep_ext]) (hext_rep z w) }
  have h1 : (𝔼 z : Z, G (extractBlk z)) = 𝔼 p : Z × (Fin m → ZMod (2 ^ d)), G (extractBlk p.1) := by
    symm
    rw [expect_prod_eq]
    refine expect_congr rfl fun z _ => by dsimp only; exact Fintype.expect_const _
  rw [h1, ← Fintype.expect_equiv sw (fun p => G (extractBlk (sw p).1)) (fun p => G (extractBlk p.1)) (fun _ => rfl),
      expect_prod_eq]
  have h2 : ∀ (z : Z) (w : Fin m → ZMod (2 ^ d)), G (extractBlk (sw (z, w)).1) = G w := fun z w => by
    change G (extractBlk (replaceBlk z w)) = G w; rw [hext_rep]
  simp_rw [h2]
  exact Fintype.expect_const _

/- ### Main theorem for `R4.H1.R4.H2.R2.H1.R3.H1` -/

theorem main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3.H1 := by
  classical
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3.H1]
  intro k
  obtain ⟨N, hN⟩ := param_bound k
  refine ⟨N, fun n hn c => ?_⟩
  obtain ⟨hn64, hparam⟩ := hN n hn
  set d := n.sqrt / 2
  set L := 2 ^ d / (16 * d) + 1
  set B := d / ((k + 7) * Nat.clog 2 n) - 3
  have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hdiv_ge4 : 4 ≤ d / ((k + 7) * Nat.clog 2 n) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have hB_pos : 0 < B := by dsimp only [B]; omega
  refine ⟨hB_pos, ?_⟩
  intro a m ham hmB v hv
  have hd_ge : 4 ≤ d := by
    have : 8 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    dsimp only [d]; omega
  have h16d_le_n : 16 * d ≤ n := by
    have hr8 : 8 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    have hsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
    have h2d : 2 * d ≤ n.sqrt := by dsimp only [d]; omega
    nlinarith
  have hm_le_d : m ≤ d := by
    have : B ≤ d := by dsimp only [B]; exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
    omega
  have hfit : 2 * d + 2 * d * d ≤ n := two_d_block_le n (by omega)
  let Z := (Fin n → Bool) × (Fin c → Bool)
  let wt := fun (z : Z) (i : Fin (2 * d)) =>
    let bits := (List.ofFn z.1).drop (2 * d)
    ((∑ j ∈ range d, (bits[i.val * d + j]?.getD false).toNat * 2 ^ j : ℕ) : ZMod (2 ^ d))
  let fresh :=
    𝔼 z : Z, 𝔼 t : ZMod (2 ^ d), 𝔼 f : Fin m → Fin L, 𝔼 u : Fin (2 * d) → ZMod (2 ^ d),
      v z (fun i => if h : a ≤ i.val ∧ i.val < a + m then
        t * wt z i + ((f ⟨i.val - a, by omega⟩).val : ZMod (2 ^ d)) else u i)
  let unif := 𝔼 z : Z, 𝔼 u : Fin (2 * d) → ZMod (2 ^ d), v z u
  change fresh - unif ≤ 1 / (n : ℚ) ^ (k + 2)
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hneg : fresh - unif ≤ 0
  · exact hneg.trans (by positivity)
  push Not at hneg
  suffices hsq : (fresh - unif) ^ 2 ≤ (1 / (n : ℚ) ^ (k + 2)) ^ 2 by
    have h1 : |fresh - unif| ≤ |1 / (n : ℚ) ^ (k + 2)| := sq_le_sq.mp hsq
    rwa [abs_of_pos hneg, abs_of_pos (by positivity)] at h1
  let V : Z → (Fin m → ZMod (2 ^ d)) → ℚ := fun z y =>
    𝔼 u : Fin (2 * d) → ZMod (2 ^ d),
      v z (fun i => if h : a ≤ i.val ∧ i.val < a + m then y ⟨i.val - a, by omega⟩ else u i)
  have hV_bound : ∀ z y, 0 ≤ V z y ∧ V z y ≤ 1 := fun z y =>
    ⟨expect_nonneg fun u _ => (hv z _).1,
     (expect_le_expect (g := fun _ => (1 : ℚ)) fun u _ => (hv z _).2).trans_eq (Fintype.expect_const _)⟩
  have hfresh_V : fresh =
      𝔼 z : Z, 𝔼 t : ZMod (2 ^ d), 𝔼 f : Fin m → Fin L,
        V z (fun r : Fin m => t * wt z ⟨a + r.val, by have := r.isLt; omega⟩ + ((f r).val : ZMod (2 ^ d))) := by
    dsimp only [fresh, V]
    refine expect_congr rfl fun z _ => expect_congr rfl fun t _ =>
      expect_congr rfl fun f _ => expect_congr rfl fun u _ => ?_
    congr 1; funext i
    split_ifs with h
    · have hi_eq : (⟨a + (⟨i.val - a, by omega⟩ : Fin m).val, by omega⟩ : Fin (2 * d)) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hi_eq]
    · rfl
  have hunif_V : unif = 𝔼 z : Z, 𝔼 y : Fin m → ZMod (2 ^ d), V z y := by
    dsimp only [unif, V]
    refine expect_congr rfl fun z _ => ?_
    let sw : (Fin m → ZMod (2 ^ d)) × (Fin (2 * d) → ZMod (2 ^ d)) ≃
        (Fin m → ZMod (2 ^ d)) × (Fin (2 * d) → ZMod (2 ^ d)) :=
      { toFun := fun ⟨y, u⟩ =>
          (fun r : Fin m => u ⟨a + r.val, by have := r.isLt; omega⟩,
           fun i : Fin (2 * d) => if h : a ≤ i.val ∧ i.val < a + m then y ⟨i.val - a, by omega⟩ else u i)
        invFun := fun ⟨y, u⟩ =>
          (fun r : Fin m => u ⟨a + r.val, by have := r.isLt; omega⟩,
           fun i : Fin (2 * d) => if h : a ≤ i.val ∧ i.val < a + m then y ⟨i.val - a, by omega⟩ else u i)
        left_inv := fun ⟨y, u⟩ => by
          refine Prod.ext (funext fun r => ?_) (funext fun i => ?_)
          · dsimp only
            have h : a ≤ a + r.val ∧ a + r.val < a + m := ⟨by omega, by have := r.isLt; omega⟩
            simp only [h, and_self, ↓reduceDIte]
            exact congrArg y (Fin.ext (by dsimp only; omega))
          · dsimp only
            split_ifs with h
            · exact congrArg u (Fin.ext (by dsimp only; omega))
            · rfl
        right_inv := fun ⟨y, u⟩ => by
          refine Prod.ext (funext fun r => ?_) (funext fun i => ?_)
          · dsimp only
            have h : a ≤ a + r.val ∧ a + r.val < a + m := ⟨by omega, by have := r.isLt; omega⟩
            simp only [h, and_self, ↓reduceDIte]
            exact congrArg y (Fin.ext (by dsimp only; omega))
          · dsimp only
            split_ifs with h
            · exact congrArg u (Fin.ext (by dsimp only; omega))
            · rfl }
    have h1 : (𝔼 y : Fin m → ZMod (2 ^ d), 𝔼 u : Fin (2 * d) → ZMod (2 ^ d),
          v z (fun i => if h : a ≤ i.val ∧ i.val < a + m then y ⟨i.val - a, by omega⟩ else u i)) =
        𝔼 p : (Fin m → ZMod (2 ^ d)) × (Fin (2 * d) → ZMod (2 ^ d)), v z (sw p).2 :=
      (expect_prod_eq (fun p => v z (sw p).2)).symm
    rw [h1, Fintype.expect_equiv sw (fun p => v z (sw p).2) (fun p => v z p.2) (fun _ => rfl),
        expect_prod_eq]
    dsimp only
    rw [Fintype.expect_const]
  rw [hfresh_V, hunif_V]
  have h1 := lhl_cauchy_schwarz (2 ^ d) L m (Nat.succ_pos _)
    (fun z r => wt z ⟨a + r.val, by have := r.isLt; omega⟩) V hV_bound
  have h2 : (𝔼 z : Z, 𝔼 δ : ZMod (2 ^ d), 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
        ∏ r : Fin m, (if δ * wt z ⟨a + r.val, by have := r.isLt; omega⟩ =
            ((f2 r).val : ZMod (2 ^ d)) - ((f1 r).val : ZMod (2 ^ d)) then (1 : ℚ) else 0)) =
      𝔼 δ : ZMod (2 ^ d), 𝔼 w : Fin m → ZMod (2 ^ d), 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
        ∏ r : Fin m, (if δ * w r = ((f2 r).val : ZMod (2 ^ d)) - ((f1 r).val : ZMod (2 ^ d)) then (1 : ℚ) else 0) := by
    rw [expect_comm]
    refine expect_congr rfl fun δ _ => ?_
    exact expect_wt_block_uniform n c d a m (by omega) hfit ham
      (fun w => 𝔼 f1 : Fin m → Fin L, 𝔼 f2 : Fin m → Fin L,
        ∏ r : Fin m, (if δ * w r = ((f2 r).val : ZMod (2 ^ d)) - ((f1 r).val : ZMod (2 ^ d)) then (1 : ℚ) else 0))
  rw [h2] at h1
  have h3 := uniform_collision_bound d m hd_ge hm_le_d
  have hfinal_nat : (16 * d) ^ (m + 2) * n ^ (2 * k + 4) ≤ 2 ^ d := by
    have hm2 : m + 2 ≤ d / ((k + 7) * Nat.clog 2 n) := by omega
    have hmul1 : (m + 2) * ((k + 7) * Nat.clog 2 n) ≤ d :=
      (Nat.le_div_iff_mul_le (by positivity)).mp hm2
    have hmul2 : 2 * ((m + 2) * Nat.clog 2 n) ≤ d := by
      have : 2 ≤ k + 7 := by omega
      calc 2 * ((m + 2) * Nat.clog 2 n)
          = (m + 2) * (2 * Nat.clog 2 n) := by ring
        _ ≤ (m + 2) * ((k + 7) * Nat.clog 2 n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
        _ ≤ d := hmul1
    have hmul3 : 2 * ((2 * k + 4) * Nat.clog 2 n) ≤ d := by
      have : 2 * (2 * k + 4) ≤ 4 * (k + 7) := by omega
      calc 2 * ((2 * k + 4) * Nat.clog 2 n)
          = (2 * (2 * k + 4)) * Nat.clog 2 n := by ring
        _ ≤ (4 * (k + 7)) * Nat.clog 2 n := Nat.mul_le_mul_right _ this
        _ ≤ d := hparam
    have hexp_le : (m + 2 + (2 * k + 4)) * Nat.clog 2 n ≤ d := by
      have : 2 * ((m + 2 + (2 * k + 4)) * Nat.clog 2 n) ≤ 2 * d := by
        linarith [show 2 * ((m + 2 + (2 * k + 4)) * Nat.clog 2 n) =
          2 * ((m + 2) * Nat.clog 2 n) + 2 * ((2 * k + 4) * Nat.clog 2 n) by ring]
      omega
    have hn_le_clog : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have h16d_le_clog : 16 * d ≤ 2 ^ Nat.clog 2 n := h16d_le_n.trans hn_le_clog
    calc (16 * d) ^ (m + 2) * n ^ (2 * k + 4)
        ≤ (2 ^ Nat.clog 2 n) ^ (m + 2) * (2 ^ Nat.clog 2 n) ^ (2 * k + 4) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h16d_le_clog _) (Nat.pow_le_pow_left hn_le_clog _)
      _ = (2 ^ Nat.clog 2 n) ^ (m + 2 + (2 * k + 4)) := (pow_add _ _ _).symm
      _ = 2 ^ ((m + 2 + (2 * k + 4)) * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hexp_le
  have hfinal_rat : (16 * (d : ℚ)) ^ (m + 2) / ((2 ^ d : ℕ) : ℚ) ≤ (1 / (n : ℚ) ^ (k + 2)) ^ 2 := by
    rw [one_div_pow, ← pow_mul, show (k + 2) * 2 = 2 * k + 4 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hfinal_nat
  exact (h1.trans h3).trans hfinal_rat

end OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3.H1 :=
  OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R3_H1.main
