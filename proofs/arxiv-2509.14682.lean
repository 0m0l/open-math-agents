import OMAStatements.S_arxiv_2509_14682

/-!
# Disproof of the open question in Boltje, Bouc, and Yilmaz (arXiv:2509.14682)

Source: https://arxiv.org/abs/2509.14682
Credit: @Andyi955

We disprove the question of whether two group-block pairs `(G, b)` and `(H, c)` (with
arbitrary defect groups) that are functorially equivalent over an algebraically closed
field `F` of characteristic `0` must have isomorphic fusion systems.

Counterexample:
- `p = 3`, `k = AlgebraicClosure (ZMod 3)`, `F = AlgebraicClosure ℚ`.
- `D = (ZMod 3)^16` (elementary abelian `3`-group of order `3^16`).
- `C1 = e_8 ⊕ e_8` and `C2 = d_{16}^+`, the two inequivalent binary Type II self-dual
  `[16, 8, 4]` codes, embedded as diagonal `±1` subgroups `H1, H2 ≤ GL_16(3)` of order `256`.
- `G1 = D ⋊ H1`, `G2 = D ⋊ H2`, with principal blocks `b1 = 1`, `b2 = 1`.
-/

namespace Arxiv250914682Disproof

open OMA.S_arxiv_2509_14682

/-! ### Helper lemma for splitting filtered Finset cardinalities -/

lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

/-! ### Part 1: The binary codes `e_8 ⊕ e_8` and `d_{16}^+` -/

/-- Four weight-4 generators of the extended Hamming `[8, 4, 4]` code `e_8`. -/
def e8Gen : Fin 4 → Fin 8 → ZMod 2
  | 0, i => if i.val < 4 then 1 else 0
  | 1, i => if i.val ≥ 4 then 1 else 0
  | 2, i => if i.val = 0 ∨ i.val = 1 ∨ i.val = 4 ∨ i.val = 5 then 1 else 0
  | 3, i => if i.val % 2 = 0 then 1 else 0

/-- Encoding of `e_8` as an additive map `(Fin 4 → ZMod 2) →+ (Fin 8 → ZMod 2)`. -/
def e8Word (v : Fin 4 → ZMod 2) : Fin 8 → ZMod 2 :=
  fun i => ∑ j : Fin 4, v j * e8Gen j i

/-- Fast bitmask equivalence `Fin 16 ≃ (Fin 4 → ZMod 2)`. -/
def bits4Equiv : Fin 16 ≃ (Fin 4 → ZMod 2) where
  toFun n j := ((n.val / 2 ^ j.val) % 2 : ℕ)
  invFun v :=
    ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val, by
      have h0 : (v 0).val < 2 := (v 0).val_lt
      have h1 : (v 1).val < 2 := (v 1).val_lt
      have h2 : (v 2).val < 2 := (v 2).val_lt
      have h3 : (v 3).val < 2 := (v 3).val_lt
      omega⟩
  left_inv := by decide
  right_inv v := by
    ext j
    have h0 : (v 0).val < 2 := (v 0).val_lt
    have h1 : (v 1).val < 2 := (v 1).val_lt
    have h2 : (v 2).val < 2 := (v 2).val_lt
    have h3 : (v 3).val < 2 := (v 3).val_lt
    fin_cases j
    · dsimp only
      have h : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val) / 2 ^ 0 % 2 = (v 0).val := by omega
      rw [h, ZMod.natCast_zmod_val]; rfl
    · dsimp only
      have h : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val) / 2 ^ 1 % 2 = (v 1).val := by omega
      rw [h, ZMod.natCast_zmod_val]; rfl
    · dsimp only
      have h : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val) / 2 ^ 2 % 2 = (v 2).val := by omega
      rw [h, ZMod.natCast_zmod_val]; rfl
    · dsimp only
      have h : ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val) / 2 ^ 3 % 2 = (v 3).val := by omega
      rw [h, ZMod.natCast_zmod_val]; rfl

lemma e8Word_add (v w : Fin 4 → ZMod 2) : e8Word (v + w) = e8Word v + e8Word w := by
  ext i
  simp [e8Word, add_mul, Finset.sum_add_distrib]

lemma e8Word_zero : e8Word 0 = 0 := by
  ext i
  simp [e8Word]

lemma e8Word_injective : Function.Injective e8Word := by
  intro v w h
  have h16 : Function.Injective (fun n : Fin 16 => e8Word (bits4Equiv n)) := by decide
  have h' : bits4Equiv.symm v = bits4Equiv.symm w :=
    h16 (by simpa [bits4Equiv.apply_symm_apply] using h)
  exact bits4Equiv.symm.injective h'

/-- The index type for `H1 ≅ (ZMod 2)^8` parametrizing `e_8 ⊕ e_8`. -/
abbrev Code1Idx := (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)

/-- Encoding of `e_8 ⊕ e_8` in `Fin 16 → ZMod 2`. -/
def code1 (x : Code1Idx) : Fin 16 → ZMod 2 :=
  fun i =>
    if h : i.val < 8 then e8Word x.1 ⟨i.val, h⟩
    else e8Word x.2 ⟨i.val - 8, by omega⟩

lemma code1_add (x y : Code1Idx) : code1 (x + y) = code1 x + code1 y := by
  ext i
  simp only [code1, Pi.add_apply]
  split_ifs with h
  · exact congrFun (e8Word_add x.1 y.1) ⟨i.val, h⟩
  · exact congrFun (e8Word_add x.2 y.2) ⟨i.val - 8, by omega⟩

lemma code1_zero : code1 0 = 0 := by
  ext i
  simp [code1, e8Word_zero]

lemma code1_injective : Function.Injective code1 := by
  intro x y h
  have h1 : e8Word x.1 = e8Word y.1 := by
    ext j
    have := congrFun h ⟨j.val, by omega⟩
    simpa [code1, j.isLt] using this
  have h2 : e8Word x.2 = e8Word y.2 := by
    ext j
    have := congrFun h ⟨j.val + 8, by omega⟩
    have hn : ¬ (j.val + 8 < 8) := by omega
    simpa [code1, hn] using this
  exact Prod.ext (e8Word_injective h1) (e8Word_injective h2)

/-- The 7-dimensional even-weight code of length 8. -/
def even8 (a : Fin 7 → ZMod 2) : Fin 8 → ZMod 2 :=
  fun i =>
    if h : i.val < 7 then a ⟨i.val, h⟩
    else ∑ j : Fin 7, a j

lemma even8_add (a b : Fin 7 → ZMod 2) : even8 (a + b) = even8 a + even8 b := by
  ext i
  simp only [even8, Pi.add_apply]
  split_ifs with h
  · rfl
  · simp [Finset.sum_add_distrib]

lemma even8_zero : even8 0 = 0 := by
  ext i
  simp [even8]

lemma even8_injective : Function.Injective even8 := by
  intro a b h
  ext j
  have := congrFun h ⟨j.val, by omega⟩
  simpa [even8, j.isLt] using this

lemma even8_sum_zero (a : Fin 7 → ZMod 2) : ∑ i : Fin 8, even8 a i = 0 := by
  have hsplit : ∑ i : Fin 8, even8 a i =
      (∑ j : Fin 7, a j) + even8 a ⟨7, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    have h7 : ∀ j : Fin 7, even8 a j.castSucc = a j := fun j => by simp [even8, j.isLt]
    simp_rw [h7]
    rfl
  rw [hsplit]
  have h7 : even8 a ⟨7, by omega⟩ = ∑ j : Fin 7, a j := by simp [even8]
  rw [h7]
  exact CharTwo.add_self_eq_zero _

/-- The index type for `H2 ≅ (ZMod 2)^8` parametrizing `d_{16}^+`. -/
abbrev Code2Idx := (Fin 7 → ZMod 2) × ZMod 2

/-- Encoding of `d_{16}^+` in `Fin 16 → ZMod 2`.
On block `i ∈ Fin 8`, coordinates `(2i, 2i+1)` are `(even8 a i, even8 a i + t)`. -/
def code2 (x : Code2Idx) : Fin 16 → ZMod 2 :=
  fun i =>
    even8 x.1 ⟨i.val / 2, by omega⟩ + if i.val % 2 = 0 then 0 else x.2

lemma code2_add (x y : Code2Idx) : code2 (x + y) = code2 x + code2 y := by
  ext i
  simp only [code2, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  have h := congrFun (even8_add x.1 y.1) ⟨i.val / 2, by omega⟩
  simp only [Pi.add_apply] at h
  rw [h]
  split_ifs <;> ring

lemma code2_zero : code2 0 = 0 := by
  ext i
  simp [code2, even8_zero]

lemma code2_injective : Function.Injective code2 := by
  intro x y h
  have ha : even8 x.1 = even8 y.1 := by
    ext j
    have := congrFun h ⟨2 * j.val, by omega⟩
    have hm : (2 * j.val) % 2 = 0 := by omega
    have hd : (2 * j.val) / 2 = j.val := by omega
    simpa [code2, hm, hd] using this
  have ht : x.2 = y.2 := by
    have h0 := congrFun h ⟨0, by omega⟩
    have h1 := congrFun h ⟨1, by omega⟩
    simp only [code2] at h0 h1
    norm_num at h0 h1
    rw [h0] at h1
    exact add_left_cancel h1
  exact Prod.ext (even8_injective ha) ht

/-- Coordinate separation for `d_{16}^+`: any two distinct coordinates are separated by a
codeword of `d_{16}^+`. -/
lemma code2_separates (i j : Fin 16) (hij : i ≠ j) :
    ∃ x : Code2Idx, code2 x i ≠ code2 x j := by
  by_cases hblk : i.val / 2 = j.val / 2
  · refine ⟨(0, 1), ?_⟩
    have hmod : i.val % 2 ≠ j.val % 2 := by
      intro hm
      apply hij
      apply Fin.ext
      omega
    simp only [code2, even8_zero, Pi.zero_apply, zero_add]
    split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hmod
    · decide
    · decide
    · have hi1 : i.val % 2 = 1 := by omega
      have hj1 : j.val % 2 = 1 := by omega
      exact absurd (hi1.trans hj1.symm) hmod
  · have hk : ∃ k : Fin 8, k.val ≠ i.val / 2 ∧ k.val ≠ j.val / 2 := by
      by_cases h0 : (0 : ℕ) ≠ i.val / 2 ∧ (0 : ℕ) ≠ j.val / 2
      · exact ⟨⟨0, by omega⟩, h0⟩
      · by_cases h1 : (1 : ℕ) ≠ i.val / 2 ∧ (1 : ℕ) ≠ j.val / 2
        · exact ⟨⟨1, by omega⟩, h1⟩
        · exact ⟨⟨2, by omega⟩, by dsimp; omega⟩
    rcases hk with ⟨k, hki, hkj⟩
    let b : Fin 8 → ZMod 2 := fun m =>
      (if m.val = i.val / 2 then 1 else 0) + (if m.val = k.val then 1 else 0)
    let a : Fin 7 → ZMod 2 := fun m => b ⟨m.val, by omega⟩
    have hsum_b : ∑ m : Fin 8, b m = 0 := by
      simp only [b, Finset.sum_add_distrib]
      have hs1 : (∑ m : Fin 8, if m.val = i.val / 2 then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨i.val / 2, by omega⟩]
        · simp
        · intro m _ hm
          have : m.val ≠ i.val / 2 := fun h => hm (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : (∑ m : Fin 8, if m.val = k.val then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hm
          have : m.val ≠ k.val := fun h => hm (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2]
      decide
    have ha_eq : even8 a = b := by
      ext m
      by_cases hm : m.val < 7
      · simp [even8, a, hm]
      · have hmval : m.val = 7 := by have := m.isLt; omega
        have hm7 : m = ⟨7, by omega⟩ := Fin.ext hmval
        rw [hm7]
        have hsplit : ∑ n : Fin 8, b n = (∑ n : Fin 7, a n) + b ⟨7, by omega⟩ := by
          rw [Fin.sum_univ_castSucc]
          rfl
        have hsum0 : (∑ n : Fin 7, a n) + b ⟨7, by omega⟩ = 0 := hsplit.symm.trans hsum_b
        have h7 : even8 a ⟨7, by omega⟩ = ∑ n : Fin 7, a n := by simp [even8]
        rw [h7]
        have := congrArg (· + b ⟨7, by omega⟩) hsum0
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    refine ⟨(a, 0), ?_⟩
    simp only [code2, ite_self, add_zero, ha_eq, b]
    have h1 : (if True then (1 : ZMod 2) else 0) + (if i.val / 2 = k.val then 1 else 0) = 1 := by
      simp [Ne.symm hki]
    have h2 : (if j.val / 2 = i.val / 2 then (1 : ZMod 2) else 0) +
        (if j.val / 2 = k.val then 1 else 0) = 0 := by
      simp [Ne.symm hblk, Ne.symm hkj]
    rw [h1, h2]
    decide

/-- Hamming weight of a binary word of length 16. -/
def hwt (c : Fin 16 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin 16 => c i ≠ 0).card

/-- Every codeword in the coset `t = 1` of `d_{16}^+` has Hamming weight at least `8`. -/
lemma code2_coset_weight_ge_eight (a : Fin 7 → ZMod 2) :
    8 ≤ hwt (code2 (a, 1)) := by
  let pick : Fin 8 → Fin 16 := fun m =>
    if even8 a m ≠ 0 then ⟨2 * m.val, by omega⟩ else ⟨2 * m.val + 1, by omega⟩
  have hpick_inj : Function.Injective pick := by
    intro m₁ m₂ h
    have hv := congrArg Fin.val h
    simp only [pick] at hv
    split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
  have hpick_mem : ∀ m : Fin 8, pick m ∈ Finset.univ.filter (fun i : Fin 16 => code2 (a, 1) i ≠ 0) := by
    intro m
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [pick]
    split_ifs with h
    · have hm : (2 * m.val) % 2 = 0 := by omega
      have hd : (2 * m.val) / 2 = m.val := by omega
      simpa [code2, hm, hd] using h
    · push Not at h
      have hm : (2 * m.val + 1) % 2 ≠ 0 := by omega
      have hd : (2 * m.val + 1) / 2 = m.val := by omega
      simp only [code2, hm, ↓reduceIte]
      have hfin : (⟨(2 * m.val + 1) / 2, by omega⟩ : Fin 8) = m := Fin.ext hd
      rw [hfin, h, zero_add]
      decide
  calc 8 = (Finset.univ : Finset (Fin 8)).card := by simp
    _ = (Finset.univ.image pick).card := (Finset.card_image_of_injective _ hpick_inj).symm
    _ ≤ hwt (code2 (a, 1)) := by
      apply Finset.card_le_card
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩
      exact hpick_mem m

/-- Every weight-4 codeword of `d_{16}^+` lies in `d_{16}` (i.e. `x.2 = 0`). -/
lemma code2_wt4_snd_eq_zero (x : Code2Idx) (hw : hwt (code2 x) = 4) : x.2 = 0 := by
  rcases x with ⟨a, t⟩
  fin_cases t
  · rfl
  · have h8 := code2_coset_weight_ge_eight a
    change hwt (code2 (a, 1)) = 4 at hw
    omega

/-- The 8 standard basis vectors of `Code1Idx`. -/
def code1Basis (m : Fin 8) : Code1Idx :=
  if h : m.val < 4 then
    (fun j => if j = ⟨m.val, h⟩ then 1 else 0, 0)
  else
    (0, fun j => if j = ⟨m.val - 4, by omega⟩ then 1 else 0)

lemma code1Basis_weight_four (m : Fin 8) : hwt (code1 (code1Basis m)) = 4 := by
  fin_cases m <;> decide

lemma code1_span_basis (x : Code1Idx) :
    x = ∑ m : Fin 8, (if h : m.val < 4 then x.1 ⟨m.val, h⟩ else x.2 ⟨m.val - 4, by omega⟩) •
      code1Basis m := by
  rcases x with ⟨v, w⟩
  apply Prod.ext
  · ext j
    simp only [Finset.sum_apply, Prod.fst_sum, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      code1Basis]
    rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
    · simp [j.isLt]
    · intro m _ hm
      by_cases h1 : m.val < 4
      · have hne : j ≠ ⟨m.val, h1⟩ := fun heq => hm (Fin.ext (congrArg Fin.val heq).symm)
        simp [h1, hne]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext j
    simp only [Finset.sum_apply, Prod.snd_sum, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      code1Basis]
    rw [Finset.sum_eq_single ⟨j.val + 4, by omega⟩]
    · have hn : ¬ (j.val + 4 < 4) := by omega
      simp [hn]
    · intro m _ hm
      by_cases h1 : m.val < 4
      · simp [h1]
      · have hne : j ≠ ⟨m.val - 4, by omega⟩ := fun heq => by
          apply hm; apply Fin.ext
          have hv := congrArg Fin.val heq
          dsimp only at hv
          change m.val = j.val + 4
          omega
        simp [h1, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `e_8 ⊕ e_8` and `d_{16}^+` are NOT permutation-equivalent! -/
theorem codes_not_perm_equiv :
    ¬ ∃ (σ : Equiv.Perm (Fin 16)), ∀ x : Code1Idx, ∃ y : Code2Idx,
      (fun i => code1 x i) = (fun i => code2 y (σ i)) := by
  rintro ⟨σ, hσ⟩
  choose f hf using hσ
  have hf_add : ∀ x₁ x₂ : Code1Idx, f (x₁ + x₂) = f x₁ + f x₂ := by
    intro x₁ x₂
    apply code2_injective
    ext i
    have h1 := congrFun (hf (x₁ + x₂)) (σ.symm i)
    have h2 := congrFun (hf x₁) (σ.symm i)
    have h3 := congrFun (hf x₂) (σ.symm i)
    simp only [σ.apply_symm_apply] at h1 h2 h3
    rw [← h1, code1_add, Pi.add_apply, h2, h3, code2_add, Pi.add_apply]
  have hf_zero : f 0 = 0 := by
    apply code2_injective
    ext i
    have h1 := congrFun (hf 0) (σ.symm i)
    simp only [σ.apply_symm_apply] at h1
    rw [← h1, code1_zero, code2_zero]; rfl
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    apply code1_injective
    ext i
    rw [congrFun (hf x₁) i, congrFun (hf x₂) i, h]
  have hf_hwt : ∀ x : Code1Idx, hwt (code2 (f x)) = hwt (code1 x) := by
    intro x
    unfold hwt
    refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := congrFun (hf x) (σ.symm i)
      simp only [σ.apply_symm_apply] at h1
      rw [h1]
      exact hi.2
    · intro i₁ _ i₂ _ h
      exact σ.symm.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← congrFun (hf x) j]
      exact hj.2
  have hf_basis_snd : ∀ m : Fin 8, (f (code1Basis m)).2 = 0 := by
    intro m
    apply code2_wt4_snd_eq_zero
    rw [hf_hwt, code1Basis_weight_four]
  have hf_all_snd : ∀ x : Code1Idx, (f x).2 = 0 := by
    intro x
    have hsum : ∀ (s : Finset (Fin 8)) (c : Fin 8 → ZMod 2),
        (f (∑ m ∈ s, c m • code1Basis m)).2 = 0 := by
      intro s c
      induction s using Finset.cons_induction with
      | empty => simp [hf_zero]
      | cons a s has ih =>
        rw [Finset.sum_cons, hf_add, Prod.snd_add, ih, add_zero]
        rcases eq_or_ne (c a) 0 with hc0 | hc1
        · simp [hc0, hf_zero]
        · have hc : c a = 1 := by
            have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
            exact this (c a) hc1
          rw [hc, one_smul]
          exact hf_basis_snd a
    rw [code1_span_basis x]
    exact hsum _ _
  have hfst_inj : Function.Injective (fun x : Code1Idx => (f x).1) := by
    intro x₁ x₂ h
    apply hf_inj
    exact Prod.ext h ((hf_all_snd x₁).trans (hf_all_snd x₂).symm)
  have hcard := Fintype.card_le_of_injective _ hfst_inj
  have hc1 : Fintype.card Code1Idx = 256 := by
    simp [Code1Idx, Fintype.card_prod, ZMod.card]
  have hc2 : Fintype.card (Fin 7 → ZMod 2) = 128 := by
    simp [ZMod.card]
  omega

/-! ### Part 2: Equality of the genus-2 (biweight) enumerators of `e_8 ⊕ e_8` and `d_{16}^+` -/

/-- Joint coordinate profile `(w00, w01, w10, w11)` of two binary words of length `n`. -/
def jointProfile {n : ℕ} (c₁ c₂ : Fin n → ZMod 2) : ℕ × ℕ × ℕ × ℕ :=
  ((Finset.univ.filter fun i : Fin n => c₁ i = 0 ∧ c₂ i = 0).card,
   (Finset.univ.filter fun i : Fin n => c₁ i = 0 ∧ c₂ i = 1).card,
   (Finset.univ.filter fun i : Fin n => c₁ i = 1 ∧ c₂ i = 0).card,
   (Finset.univ.filter fun i : Fin n => c₁ i = 1 ∧ c₂ i = 1).card)

def addQuad (a b : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

/-- `jointProfile` of `code1` splits as the sum of two length-8 `e_8` profiles. -/
lemma jointProfile_code1 (x y : Code1Idx) :
    jointProfile (code1 x) (code1 y) =
      addQuad (jointProfile (e8Word x.1) (e8Word y.1))
              (jointProfile (e8Word x.2) (e8Word y.2)) := by
  have hpart : ∀ (a b : ZMod 2),
      (Finset.univ.filter fun i : Fin 16 => code1 x i = a ∧ code1 y i = b).card =
      (Finset.univ.filter fun j : Fin 8 => e8Word x.1 j = a ∧ e8Word y.1 j = b).card +
      (Finset.univ.filter fun j : Fin 8 => e8Word x.2 j = a ∧ e8Word y.2 j = b).card := by
    intro a b
    let S := Finset.univ.filter fun i : Fin 16 => code1 x i = a ∧ code1 y i = b
    have hS := (card_filter_split S (fun i : Fin 16 => i.val < 8)).symm
    rw [show (Finset.univ.filter fun i : Fin 16 => code1 x i = a ∧ code1 y i = b).card = S.card from rfl, hS]
    congr 1
    · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hS', hlt⟩
        rcases Finset.mem_filter.mp hS' with ⟨_, hx, hy⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [code1, hlt] using hx, by simpa [code1, hlt] using hy⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext (congrArg (Fin.val (n := 8)) h)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hx, hy⟩
        refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, j.isLt⟩
        · simpa [code1, j.isLt] using hx
        · simpa [code1, j.isLt] using hy
    · refine Finset.card_bij (fun i _ => ⟨i.val - 8, by have := i.isLt; omega⟩) ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hS', hge⟩
        rcases Finset.mem_filter.mp hS' with ⟨_, hx, hy⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa [code1, hge] using hx, by simpa [code1, hge] using hy⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hx, hy⟩
        refine ⟨⟨j.val + 8, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        rw [Finset.mem_filter]
        have hn : ¬ (j.val + 8 < 8) := by omega
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hn⟩
        · simpa [code1, hn] using hx
        · simpa [code1, hn] using hy
  simp only [jointProfile, addQuad, hpart]

/-- Closed-form biweight count for `e_8` via `Fin 16 × Fin 16`. -/
def bwE8Fast (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 16 × Fin 16)).filter
    fun p => jointProfile (e8Word (bits4Equiv p.1)) (e8Word (bits4Equiv p.2)) = q).card

/-- Biweight count for `e_8` on `(Fin 4 → ZMod 2)^2`. -/
def bwE8 (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))).filter
    fun p => jointProfile (e8Word p.1) (e8Word p.2) = q).card

lemma bwE8_eq_fast (q : ℕ × ℕ × ℕ × ℕ) : bwE8 q = bwE8Fast q := by
  unfold bwE8 bwE8Fast
  refine Finset.card_bij (fun p _ => (bits4Equiv.symm p.1, bits4Equiv.symm p.2)) ?_ ?_ ?_
  · intro p hp
    have hq := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simpa [bits4Equiv.apply_symm_apply] using hq⟩
  · intro p₁ _ p₂ _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (bits4Equiv.symm.injective h1) (bits4Equiv.symm.injective h2)
  · intro ab hab
    have hq := (Finset.mem_filter.mp hab).2
    refine ⟨(bits4Equiv ab.1, bits4Equiv ab.2), ?_,
      Prod.ext (bits4Equiv.symm_apply_apply _) (bits4Equiv.symm_apply_apply _)⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hq⟩

/-- The 11 nonzero biweight profiles of `e_8`. -/
def e8Supp : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (8, 0, 0, 0), (0, 8, 0, 0), (0, 0, 8, 0), (0, 0, 0, 8),
    (4, 4, 0, 0), (4, 0, 4, 0), (4, 0, 0, 4), (0, 4, 4, 0), (0, 4, 0, 4), (0, 0, 4, 4),
    (2, 2, 2, 2) }

lemma jointProfile_e8_mem_supp_fast :
    ∀ a b : Fin 16, jointProfile (e8Word (bits4Equiv a)) (e8Word (bits4Equiv b)) ∈ e8Supp := by
  decide

lemma jointProfile_e8_mem_supp (v w : Fin 4 → ZMod 2) :
    jointProfile (e8Word v) (e8Word w) ∈ e8Supp := by
  have h := jointProfile_e8_mem_supp_fast (bits4Equiv.symm v) (bits4Equiv.symm w)
  simpa [bits4Equiv.apply_symm_apply] using h

/-- Exact formula for the biweight enumerator of `e_8 ⊕ e_8` as the convolution of `bwE8`. -/
lemma bw_code1_eq_conv (q : ℕ × ℕ × ℕ × ℕ) :
    ((Finset.univ : Finset (Code1Idx × Code1Idx)).filter
      fun p => jointProfile (code1 p.1) (code1 p.2) = q).card =
    ∑ q₁ ∈ e8Supp, ∑ q₂ ∈ e8Supp,
      if addQuad q₁ q₂ = q then bwE8 q₁ * bwE8 q₂ else 0 := by
  -- Use Finset.card_eq_sum_ones and reindex via the equivalence
  -- (Code1Idx × Code1Idx) ≃ ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) × ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))!
  let e : (Code1Idx × Code1Idx) ≃
      (((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) × ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2))) :=
    { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      invFun := fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hreidx :
      ((Finset.univ : Finset (Code1Idx × Code1Idx)).filter
        fun p => jointProfile (code1 p.1) (code1 p.2) = q).card =
      ∑ a : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
        ∑ b : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
          if addQuad (jointProfile (e8Word a.1) (e8Word a.2))
                     (jointProfile (e8Word b.1) (e8Word b.2)) = q then 1 else 0 := by
    rw [Finset.card_filter]
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hjp := jointProfile_code1 (e.symm (a, b)).1 (e.symm (a, b)).2
    simp only [e, Equiv.coe_fn_symm_mk] at hjp ⊢
    simp only [hjp]
  rw [hreidx]
  have hinner : ∀ a : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
      (∑ b : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
        if addQuad (jointProfile (e8Word a.1) (e8Word a.2))
                   (jointProfile (e8Word b.1) (e8Word b.2)) = q then 1 else 0) =
      ∑ q₂ ∈ e8Supp,
        if addQuad (jointProfile (e8Word a.1) (e8Word a.2)) q₂ = q then bwE8 q₂ else 0 := by
    intro a
    have hfiber : ∀ b : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
        (if addQuad (jointProfile (e8Word a.1) (e8Word a.2))
                    (jointProfile (e8Word b.1) (e8Word b.2)) = q then (1 : ℕ) else 0) =
        ∑ q₂ ∈ e8Supp,
          if jointProfile (e8Word b.1) (e8Word b.2) = q₂ then
            (if addQuad (jointProfile (e8Word a.1) (e8Word a.2)) q₂ = q then 1 else 0)
          else 0 := by
      intro b
      rw [Finset.sum_eq_single (jointProfile (e8Word b.1) (e8Word b.2))]
      · simp
      · intro q₂ _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (jointProfile_e8_mem_supp b.1 b.2) hnot
    simp_rw [hfiber]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₂ _
    split_ifs with hq₂
    · rw [bwE8, Finset.card_filter]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have houter : ∀ q₂ ∈ e8Supp,
      (∑ a : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
        if addQuad (jointProfile (e8Word a.1) (e8Word a.2)) q₂ = q then bwE8 q₂ else 0) =
      ∑ q₁ ∈ e8Supp, if addQuad q₁ q₂ = q then bwE8 q₁ * bwE8 q₂ else 0 := by
    intro q₂ _
    have hfiber : ∀ a : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2),
        (if addQuad (jointProfile (e8Word a.1) (e8Word a.2)) q₂ = q then bwE8 q₂ else 0) =
        ∑ q₁ ∈ e8Supp,
          if jointProfile (e8Word a.1) (e8Word a.2) = q₁ then
            (if addQuad q₁ q₂ = q then bwE8 q₂ else 0)
          else 0 := by
      intro a
      rw [Finset.sum_eq_single (jointProfile (e8Word a.1) (e8Word a.2))]
      · simp
      · intro q₁ _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (jointProfile_e8_mem_supp a.1 a.2) hnot
    simp_rw [hfiber]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₁ _
    split_ifs with hq₁
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]; rfl
    · simp
  rw [Finset.sum_congr rfl houter]
  exact Finset.sum_comm

/-- Exact formula for the number of `(a, b) ∈ (Fin n → ZMod 2)^2` with given `jointProfile`. -/
def multinom4 (n a b c d : ℕ) : ℕ :=
  if a + b + c + d = n then
    Nat.factorial n / (Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial d)
  else 0

lemma card_pairs_jointProfile :
    ∀ (n a b c d : ℕ),
      ((Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))).filter
        fun p => jointProfile p.1 p.2 = (a, b, c, d)).card = multinom4 n a b c d := by
  intro n
  induction n with
  | zero =>
    intro a b c d
    have h0 : ∀ p : (Fin 0 → ZMod 2) × (Fin 0 → ZMod 2), jointProfile p.1 p.2 = (0, 0, 0, 0) := by
      intro p; simp [jointProfile]
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [h0, multinom4]
    · have hsum : a + b + c + d ≠ 0 := by omega
      have hempty : ((Finset.univ : Finset ((Fin 0 → ZMod 2) × (Fin 0 → ZMod 2))).filter
          fun p => jointProfile p.1 p.2 = (a, b, c, d)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hp
        rw [h0] at hp
        simp only [Prod.mk.injEq] at hp
        omega
      rw [hempty, Finset.card_empty]
      unfold multinom4
      rw [if_neg hsum]
  | succ n ih =>
    intro a b c d
    let S := (Finset.univ : Finset ((Fin (n + 1) → ZMod 2) × (Fin (n + 1) → ZMod 2))).filter
      fun p => jointProfile p.1 p.2 = (a, b, c, d)
    have hsplit_card : S.card =
        (S.filter fun p => p.1 (Fin.last n) = 0 ∧ p.2 (Fin.last n) = 0).card +
        (S.filter fun p => p.1 (Fin.last n) = 0 ∧ p.2 (Fin.last n) = 1).card +
        (S.filter fun p => p.1 (Fin.last n) = 1 ∧ p.2 (Fin.last n) = 0).card +
        (S.filter fun p => p.1 (Fin.last n) = 1 ∧ p.2 (Fin.last n) = 1).card := by
      have h1 := (card_filter_split S (fun p => p.1 (Fin.last n) = 0)).symm
      have h2 := (card_filter_split (S.filter fun p => p.1 (Fin.last n) = 0)
        (fun p => p.2 (Fin.last n) = 0)).symm
      have h3 := (card_filter_split (S.filter fun p => ¬ p.1 (Fin.last n) = 0)
        (fun p => p.2 (Fin.last n) = 0)).symm
      have hne01 : ∀ z : ZMod 2, ¬ (z = 0) ↔ z = 1 := by decide
      rw [h1, h2, h3]
      simp only [Finset.filter_filter, hne01]
      ring
    have hjp_snoc : ∀ (u v : Fin (n + 1) → ZMod 2),
        jointProfile u v =
          addQuad (jointProfile (u ∘ Fin.castSucc) (v ∘ Fin.castSucc))
            (if u (Fin.last n) = 0 ∧ v (Fin.last n) = 0 then 1 else 0,
             if u (Fin.last n) = 0 ∧ v (Fin.last n) = 1 then 1 else 0,
             if u (Fin.last n) = 1 ∧ v (Fin.last n) = 0 then 1 else 0,
             if u (Fin.last n) = 1 ∧ v (Fin.last n) = 1 then 1 else 0) := by
      intro u v
      have hf : ∀ (r s : ZMod 2),
          (Finset.univ.filter fun i : Fin (n + 1) => u i = r ∧ v i = s).card =
          (Finset.univ.filter fun i : Fin n => u i.castSucc = r ∧ v i.castSucc = s).card +
            if u (Fin.last n) = r ∧ v (Fin.last n) = s then 1 else 0 := by
        intro r s
        simp only [Finset.card_filter, Fin.sum_univ_castSucc]
      simp only [jointProfile, addQuad, Function.comp_apply, hf]
    have h01ne : (0 : ZMod 2) ≠ 1 := by decide
    have h10ne : (1 : ZMod 2) ≠ 0 := by decide
    have hbij : ∀ (r s : ZMod 2) (a' b' c' d' : ℕ),
        (r = 0 ∧ s = 0 ∧ a = a' + 1 ∧ b = b' ∧ c = c' ∧ d = d' ∨
         r = 0 ∧ s = 1 ∧ a = a' ∧ b = b' + 1 ∧ c = c' ∧ d = d' ∨
         r = 1 ∧ s = 0 ∧ a = a' ∧ b = b' ∧ c = c' + 1 ∧ d = d' ∨
         r = 1 ∧ s = 1 ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' + 1) →
        (S.filter fun p => p.1 (Fin.last n) = r ∧ p.2 (Fin.last n) = s).card =
          multinom4 n a' b' c' d' := by
      intro r s a' b' c' d' hcase
      rw [← ih a' b' c' d']
      refine Finset.card_bij (fun p _ => (p.1 ∘ Fin.castSucc, p.2 ∘ Fin.castSucc)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hS, hr, hs⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hjp⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hjp_snoc, hr, hs] at hjp
        rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        · simp only [addQuad, h01ne, h10ne, and_true, and_false, ↓reduceIte, add_zero,
            Prod.mk.injEq] at hjp
          exact Prod.ext (by dsimp only; omega)
            (Prod.ext (by dsimp only; omega)
              (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
      · intro p₁ hp₁ p₂ hp₂ h
        rcases Finset.mem_filter.mp hp₁ with ⟨_, hr1, hs1⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, hr2, hs2⟩
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        apply Prod.ext
        · ext i
          refine Fin.lastCases ?_ (fun j => congrFun h1 j) i
          rw [hr1, hr2]
        · ext i
          refine Fin.lastCases ?_ (fun j => congrFun h2 j) i
          rw [hs1, hs2]
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨_, hjpq⟩
        refine ⟨(Fin.snoc (α := fun _ => ZMod 2) q.1 r, Fin.snoc (α := fun _ => ZMod 2) q.2 s), ?_, ?_⟩
        · rw [Finset.mem_filter]
          have hlast1 : Fin.snoc (α := fun _ => ZMod 2) q.1 r (Fin.last n) = r := by simp
          have hlast2 : Fin.snoc (α := fun _ => ZMod 2) q.2 s (Fin.last n) = s := by simp
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlast1, hlast2⟩
          dsimp only
          rw [hjp_snoc, hlast1, hlast2]
          have hq1 : Fin.snoc (α := fun _ => ZMod 2) q.1 r ∘ Fin.castSucc = q.1 := by ext i; simp
          have hq2 : Fin.snoc (α := fun _ => ZMod 2) q.2 s ∘ Fin.castSucc = q.2 := by ext i; simp
          rw [hq1, hq2, hjpq]
          rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
          · simp [addQuad, h01ne, h10ne]
        · apply Prod.ext <;> ext i <;> simp
    have hzero : ∀ (r s : ZMod 2),
        (r = 0 ∧ s = 0 ∧ a = 0 ∨ r = 0 ∧ s = 1 ∧ b = 0 ∨
         r = 1 ∧ s = 0 ∧ c = 0 ∨ r = 1 ∧ s = 1 ∧ d = 0) →
        (S.filter fun p => p.1 (Fin.last n) = r ∧ p.2 (Fin.last n) = s).card = 0 := by
      intro r s hcase
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp ⟨hr, hs⟩
      have hjp := (Finset.mem_filter.mp hp).2
      rw [hjp_snoc, hr, hs] at hjp
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      · simp only [addQuad, h01ne, h10ne, and_true, and_false, ↓reduceIte, Prod.mk.injEq] at hjp
        omega
    have h_c00 : (S.filter fun p => p.1 (Fin.last n) = 0 ∧ p.2 (Fin.last n) = 0).card =
        if a = 0 then 0 else multinom4 n (a - 1) b c d := by
      split_ifs with ha
      · exact hzero 0 0 (Or.inl ⟨rfl, rfl, ha⟩)
      · exact hbij 0 0 (a - 1) b c d (Or.inl ⟨rfl, rfl, by omega, rfl, rfl, rfl⟩)
    have h_c01 : (S.filter fun p => p.1 (Fin.last n) = 0 ∧ p.2 (Fin.last n) = 1).card =
        if b = 0 then 0 else multinom4 n a (b - 1) c d := by
      split_ifs with hb
      · exact hzero 0 1 (Or.inr (Or.inl ⟨rfl, rfl, hb⟩))
      · exact hbij 0 1 a (b - 1) c d (Or.inr (Or.inl ⟨rfl, rfl, rfl, by omega, rfl, rfl⟩))
    have h_c10 : (S.filter fun p => p.1 (Fin.last n) = 1 ∧ p.2 (Fin.last n) = 0).card =
        if c = 0 then 0 else multinom4 n a b (c - 1) d := by
      split_ifs with hc
      · exact hzero 1 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc⟩)))
      · exact hbij 1 0 a b (c - 1) d (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, by omega, rfl⟩)))
    have h_c11 : (S.filter fun p => p.1 (Fin.last n) = 1 ∧ p.2 (Fin.last n) = 1).card =
        if d = 0 then 0 else multinom4 n a b c (d - 1) := by
      split_ifs with hd
      · exact hzero 1 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hd⟩)))
      · exact hbij 1 1 a b c (d - 1) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, by omega⟩)))
    rw [hsplit_card, h_c00, h_c01, h_c10, h_c11]
    by_cases hsum : a + b + c + d = n + 1
    · have hdiv : ∀ (x y z w m : ℕ), x + y + z + w = m →
          Nat.factorial x * Nat.factorial y * Nat.factorial z * Nat.factorial w ∣ Nat.factorial m := by
        intro x y z w m hxyzw
        have h1 : Nat.factorial x * Nat.factorial y ∣ Nat.factorial (x + y) :=
          Nat.factorial_mul_factorial_dvd_factorial_add x y
        have h2 : Nat.factorial (x + y) * Nat.factorial z ∣ Nat.factorial (x + y + z) :=
          Nat.factorial_mul_factorial_dvd_factorial_add (x + y) z
        have h3 : Nat.factorial (x + y + z) * Nat.factorial w ∣ Nat.factorial (x + y + z + w) :=
          Nat.factorial_mul_factorial_dvd_factorial_add (x + y + z) w
        rw [← hxyzw]
        exact dvd_trans (mul_dvd_mul_right (dvd_trans (mul_dvd_mul_right h1 _) h2) _) h3
      set D := Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial d with hD_def
      have hD_pos : 0 < D := by positivity
      apply Nat.eq_of_mul_eq_mul_right hD_pos
      have hR : multinom4 (n + 1) a b c d * D = Nat.factorial (n + 1) := by
        simp only [multinom4, hsum, ↓reduceIte]
        exact Nat.div_mul_cancel (hdiv a b c d (n + 1) hsum)
      rw [hR, Nat.factorial_succ]
      have hterm1 : (if a = 0 then 0 else multinom4 n (a - 1) b c d) * D = a * Nat.factorial n := by
        cases a with
        | zero => simp
        | succ a' =>
          have hsum' : a' + b + c + d = n := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            multinom4, hsum']
          have hfac : D = (a' + 1) * (Nat.factorial a' * Nat.factorial b * Nat.factorial c * Nat.factorial d) := by
            simp only [hD_def, Nat.factorial_succ]; ring
          rw [hfac, ← mul_assoc, mul_comm _ (a' + 1), mul_assoc,
            Nat.div_mul_cancel (hdiv a' b c d n hsum')]
      have hterm2 : (if b = 0 then 0 else multinom4 n a (b - 1) c d) * D = b * Nat.factorial n := by
        cases b with
        | zero => simp
        | succ b' =>
          have hsum' : a + b' + c + d = n := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            multinom4, hsum']
          have hfac : D = (b' + 1) * (Nat.factorial a * Nat.factorial b' * Nat.factorial c * Nat.factorial d) := by
            simp only [hD_def, Nat.factorial_succ]; ring
          rw [hfac, ← mul_assoc, mul_comm _ (b' + 1), mul_assoc,
            Nat.div_mul_cancel (hdiv a b' c d n hsum')]
      have hterm3 : (if c = 0 then 0 else multinom4 n a b (c - 1) d) * D = c * Nat.factorial n := by
        cases c with
        | zero => simp
        | succ c' =>
          have hsum' : a + b + c' + d = n := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            multinom4, hsum']
          have hfac : D = (c' + 1) * (Nat.factorial a * Nat.factorial b * Nat.factorial c' * Nat.factorial d) := by
            simp only [hD_def, Nat.factorial_succ]; ring
          rw [hfac, ← mul_assoc, mul_comm _ (c' + 1), mul_assoc,
            Nat.div_mul_cancel (hdiv a b c' d n hsum')]
      have hterm4 : (if d = 0 then 0 else multinom4 n a b c (d - 1)) * D = d * Nat.factorial n := by
        cases d with
        | zero => simp
        | succ d' =>
          have hsum' : a + b + c + d' = n := by omega
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            multinom4, hsum']
          have hfac : D = (d' + 1) * (Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial d') := by
            simp only [hD_def, Nat.factorial_succ]; ring
          rw [hfac, ← mul_assoc, mul_comm _ (d' + 1), mul_assoc,
            Nat.div_mul_cancel (hdiv a b c d' n hsum')]
      rw [add_mul, add_mul, add_mul, hterm1, hterm2, hterm3, hterm4]
      rw [← add_mul, ← add_mul, ← add_mul, hsum]
    · simp only [multinom4, hsum, ↓reduceIte]
      have h1 : (if a = 0 then 0 else if a - 1 + b + c + d = n then
          Nat.factorial n / (Nat.factorial (a - 1) * Nat.factorial b * Nat.factorial c * Nat.factorial d) else 0) = 0 := by
        split_ifs <;> [rfl; omega; rfl]
      have h2 : (if b = 0 then 0 else if a + (b - 1) + c + d = n then
          Nat.factorial n / (Nat.factorial a * Nat.factorial (b - 1) * Nat.factorial c * Nat.factorial d) else 0) = 0 := by
        split_ifs <;> [rfl; omega; rfl]
      have h3 : (if c = 0 then 0 else if a + b + (c - 1) + d = n then
          Nat.factorial n / (Nat.factorial a * Nat.factorial b * Nat.factorial (c - 1) * Nat.factorial d) else 0) = 0 := by
        split_ifs <;> [rfl; omega; rfl]
      have h4 : (if d = 0 then 0 else if a + b + c + (d - 1) = n then
          Nat.factorial n / (Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial (d - 1)) else 0) = 0 := by
        split_ifs <;> [rfl; omega; rfl]
      rw [h1, h2, h3, h4]

/-- Closed-form biweight count for `d_{16}^+`. -/
def bwD16Formula (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (if q.1 % 2 = 0 ∧ q.2.1 % 2 = 0 ∧ q.2.2.1 % 2 = 0 ∧ q.2.2.2 % 2 = 0 ∧
      (q.2.2.1 / 2 + q.2.2.2 / 2) % 2 = 0 ∧ (q.2.1 / 2 + q.2.2.2 / 2) % 2 = 0 then
    multinom4 8 (q.1 / 2) (q.2.1 / 2) (q.2.2.1 / 2) (q.2.2.2 / 2) else 0) +
  (if q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2 ∧ q.1 + q.2.2.1 = 8 ∧ q.2.2.1 % 2 = 0 then
    128 * Nat.choose 8 q.2.2.1 else 0) +
  (if q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2 ∧ q.1 + q.2.1 = 8 ∧ q.2.1 % 2 = 0 then
    128 * Nat.choose 8 q.2.1 else 0) +
  (if q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1 ∧ q.1 + q.2.1 = 8 ∧ q.2.1 % 2 = 0 then
    128 * Nat.choose 8 q.2.1 else 0)

/-- Number of `a : Fin 7 → ZMod 2` such that `even8 a` has Hamming weight `k`
(proved algebraically from `card_pairs_jointProfile` with `b = 0` — instant!). -/
lemma card_even8_weight (k : ℕ) :
    ((Finset.univ : Finset (Fin 7 → ZMod 2)).filter
      fun a => (Finset.univ.filter fun i : Fin 8 => even8 a i ≠ 0).card = k).card =
    if k % 2 = 0 then Nat.choose 8 k else 0 := by
  have hz01 : ∀ x : ZMod 2, (x ≠ 0) ↔ (x = 1) := by decide
  have hz2_ite : ∀ z : ZMod 2, z = if z = 1 then 1 else 0 := by decide
  have heven_wt : ∀ a : Fin 7 → ZMod 2,
      (Finset.univ.filter fun i : Fin 8 => even8 a i = 1).card % 2 = 0 := by
    intro a
    have hs : ((Finset.univ.filter fun i : Fin 8 => even8 a i = 1).card : ZMod 2) = 0 := by
      rw [← even8_sum_zero a]
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      apply Finset.sum_congr rfl; intro i _; exact (hz2_ite (even8 a i)).symm
    rw [ZMod.natCast_eq_zero_iff] at hs
    exact Nat.mod_eq_zero_of_dvd hs
  by_cases hcond : k % 2 = 0 ∧ k ≤ 8
  · rcases hcond with ⟨hk2, hk8⟩
    simp only [hk2, ↓reduceIte]
    have hch : Nat.choose 8 k = (Finset.powersetCard k (Finset.univ : Finset (Fin 8))).card := by
      rw [Finset.card_powersetCard]; simp
    rw [hch]
    refine Finset.card_bij
      (fun a _ => Finset.univ.filter fun i : Fin 8 => even8 a i = 1) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      simpa [hz01] using (Finset.mem_filter.mp ha).2
    · intro a₁ _ a₂ _ h
      apply even8_injective
      ext i
      have hi : (even8 a₁ i = 1) ↔ (even8 a₂ i = 1) := by
        have := Finset.ext_iff.mp h i
        simpa using this
      have h12 : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y := by decide
      exact h12 _ _ hi
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      let w : Fin 8 → ZMod 2 := fun i => if i ∈ s then 1 else 0
      let a : Fin 7 → ZMod 2 := fun j => w ⟨j.val, by omega⟩
      have hsum_w : ∑ i : Fin 8, w i = 0 := by
        have : ∑ i : Fin 8, w i = (s.card : ZMod 2) := by
          simp [w]
        rw [this, hs.2, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hk2
      have ha_eq : even8 a = w := by
        ext m
        by_cases hm : m.val < 7
        · simp [even8, a, hm]
        · have hmval : m.val = 7 := by have := m.isLt; omega
          have hm7 : m = ⟨7, by omega⟩ := Fin.ext hmval
          rw [hm7]
          have hsplit : ∑ i : Fin 8, w i = (∑ j : Fin 7, a j) + w ⟨7, by omega⟩ := by
            rw [Fin.sum_univ_castSucc]; rfl
          have h0 : (∑ j : Fin 7, a j) + w ⟨7, by omega⟩ = 0 := hsplit.symm.trans hsum_w
          have h7 : even8 a ⟨7, by omega⟩ = ∑ j : Fin 7, a j := by simp [even8]
          rw [h7]
          have := congrArg (· + w ⟨7, by omega⟩) h0
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      refine ⟨a, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [ha_eq, w, hz01]
        have hf : (Finset.univ.filter fun i : Fin 8 => (if i ∈ s then (1 : ZMod 2) else 0) = 1) = s := by
          ext i; by_cases hi : i ∈ s <;> simp [hi]
        rw [hf, hs.2]
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha_eq, w]
        by_cases hi : i ∈ s <;> simp [hi]
  · have hempty : ((Finset.univ : Finset (Fin 7 → ZMod 2)).filter
        fun a => (Finset.univ.filter fun i : Fin 8 => even8 a i ≠ 0).card = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ hk
      apply hcond
      refine ⟨?_, ?_⟩
      · rw [← hk]
        simpa [hz01] using heven_wt a
      · rw [← hk]
        calc _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_filter_le _ _
          _ = 8 := by simp
    rw [hempty, Finset.card_empty]
    split_ifs with hk2
    · have hkgt : 8 < k := by omega
      exact (Nat.choose_eq_zero_of_lt hkgt).symm
    · rfl

private lemma fin16_even_odd_card (P : Fin 16 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
    (Finset.univ.filter fun m : Fin 8 => P ⟨2 * m.val, by omega⟩).card +
    (Finset.univ.filter fun m : Fin 8 => P ⟨2 * m.val + 1, by omega⟩).card := by
  have h := (card_filter_split (Finset.univ.filter P) (fun i : Fin 16 => i.val % 2 = 0)).symm
  rw [h]
  have h1 : ((Finset.univ.filter P).filter fun i : Fin 16 => i.val % 2 = 0).card =
      (Finset.univ.filter fun m : Fin 8 => P ⟨2 * m.val, by omega⟩).card := by
    refine Finset.card_bij (fun i _ => ⟨i.val / 2, by omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hP, hm⟩
      have hP' := (Finset.mem_filter.mp hP).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (⟨2 * (i.val / 2), by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
      rwa [heq]
    · intro i₁ hi₁ i₂ hi₂ heq
      have hm1 := (Finset.mem_filter.mp hi₁).2
      have hm2 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro m hm
      have hP := (Finset.mem_filter.mp hm).2
      refine ⟨⟨2 * m.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hP⟩, by dsimp; omega⟩
  have h2 : ((Finset.univ.filter P).filter fun i : Fin 16 => ¬ (i.val % 2 = 0)).card =
      (Finset.univ.filter fun m : Fin 8 => P ⟨2 * m.val + 1, by omega⟩).card := by
    refine Finset.card_bij (fun i _ => ⟨i.val / 2, by omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hP, hm⟩
      have hP' := (Finset.mem_filter.mp hP).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
      rwa [heq]
    · intro i₁ hi₁ i₂ hi₂ heq
      have hm1 := (Finset.mem_filter.mp hi₁).2
      have hm2 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro m hm
      have hP := (Finset.mem_filter.mp hm).2
      refine ⟨⟨2 * m.val + 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hP⟩, by dsimp; omega⟩
  rw [h1, h2]

private lemma code2_even_bit (a : Fin 7 → ZMod 2) (t : ZMod 2) (m : Fin 8) :
    code2 (a, t) ⟨2 * m.val, by omega⟩ = even8 a m := by
  have hm : (2 * m.val) % 2 = 0 := by omega
  simp only [code2, hm, ↓reduceIte, add_zero]
  exact congrArg (even8 a) (Fin.ext (by dsimp; omega))

private lemma code2_odd_bit (a : Fin 7 → ZMod 2) (t : ZMod 2) (m : Fin 8) :
    code2 (a, t) ⟨2 * m.val + 1, by omega⟩ = even8 a m + t := by
  have hm : (2 * m.val + 1) % 2 ≠ 0 := by omega
  simp only [code2, hm, ↓reduceIte]
  exact congrArg (· + t) (congrArg (even8 a) (Fin.ext (by dsimp; omega)))

private lemma hjp00_code2 (a₁ a₂ : Fin 7 → ZMod 2) :
    jointProfile (code2 (a₁, 0)) (code2 (a₂, 0)) =
      (2 * (jointProfile (even8 a₁) (even8 a₂)).1,
       2 * (jointProfile (even8 a₁) (even8 a₂)).2.1,
       2 * (jointProfile (even8 a₁) (even8 a₂)).2.2.1,
       2 * (jointProfile (even8 a₁) (even8 a₂)).2.2.2) := by
  have hcomp : ∀ r s : ZMod 2,
      (Finset.univ.filter fun i : Fin 16 => code2 (a₁, 0) i = r ∧ code2 (a₂, 0) i = s).card =
      2 * (Finset.univ.filter fun m : Fin 8 => even8 a₁ m = r ∧ even8 a₂ m = s).card := by
    intro r s
    rw [fin16_even_odd_card]
    simp only [code2_even_bit, code2_odd_bit, add_zero]
    ring
  unfold jointProfile
  rw [hcomp 0 0, hcomp 0 1, hcomp 1 0, hcomp 1 1]

private lemma hjp01_code2 (a₁ a₂ : Fin 7 → ZMod 2) :
    jointProfile (code2 (a₁, 0)) (code2 (a₂, 1)) =
      (8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
       8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
       (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
       (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card) := by
  have hcomp : ∀ r s : ZMod 2,
      (Finset.univ.filter fun i : Fin 16 => code2 (a₁, 0) i = r ∧ code2 (a₂, 1) i = s).card =
      (Finset.univ.filter fun m : Fin 8 => even8 a₁ m = r).card := by
    intro r s
    rw [fin16_even_odd_card]
    simp only [code2_even_bit, code2_odd_bit, add_zero]
    have hflip : ∀ s' x : ZMod 2, (x + 1 = s') ↔ ¬ (x = s') := by decide
    simp only [hflip s]
    have := card_filter_split (Finset.univ.filter fun m : Fin 8 => even8 a₁ m = r)
      (fun m : Fin 8 => even8 a₂ m = s)
    simpa only [Finset.filter_filter] using this
  have hz01 : ∀ x : ZMod 2, (x = 1) ↔ (x ≠ 0) := by decide
  have hcomp0 : (Finset.univ.filter fun m : Fin 8 => even8 a₁ m = 0).card =
      8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card := by
    have h := card_filter_split (Finset.univ : Finset (Fin 8)) (fun m : Fin 8 => even8 a₁ m = 0)
    have h8 : (Finset.univ : Finset (Fin 8)).card = 8 := by simp
    have hne : (Finset.univ.filter fun m : Fin 8 => ¬ (even8 a₁ m = 0)) =
        Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0 := rfl
    rw [hne] at h
    omega
  unfold jointProfile
  rw [hcomp 0 0, hcomp 0 1, hcomp 1 0, hcomp 1 1]
  simp only [hz01, hcomp0]

private lemma hjp10_code2 (a₁ a₂ : Fin 7 → ZMod 2) :
    jointProfile (code2 (a₁, 1)) (code2 (a₂, 0)) =
      (8 - (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
       (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
       8 - (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
       (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card) := by
  have hswap : ∀ (u v : Fin 16 → ZMod 2),
      jointProfile u v =
      ((jointProfile v u).1, (jointProfile v u).2.2.1,
       (jointProfile v u).2.1, (jointProfile v u).2.2.2) := by
    intro u v
    unfold jointProfile
    have h00 : (Finset.univ.filter fun i : Fin 16 => u i = 0 ∧ v i = 0) =
        Finset.univ.filter fun i : Fin 16 => v i = 0 ∧ u i = 0 := by ext i; simp [and_comm]
    have h01 : (Finset.univ.filter fun i : Fin 16 => u i = 0 ∧ v i = 1) =
        Finset.univ.filter fun i : Fin 16 => v i = 1 ∧ u i = 0 := by ext i; simp [and_comm]
    have h10 : (Finset.univ.filter fun i : Fin 16 => u i = 1 ∧ v i = 0) =
        Finset.univ.filter fun i : Fin 16 => v i = 0 ∧ u i = 1 := by ext i; simp [and_comm]
    have h11 : (Finset.univ.filter fun i : Fin 16 => u i = 1 ∧ v i = 1) =
        Finset.univ.filter fun i : Fin 16 => v i = 1 ∧ u i = 1 := by ext i; simp [and_comm]
    rw [h00, h01, h10, h11]
  rw [hswap, hjp01_code2]

private lemma hjp11_code2 (a₁ a₂ : Fin 7 → ZMod 2) :
    jointProfile (code2 (a₁, 1)) (code2 (a₂, 1)) =
      (8 - (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card,
       (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card,
       (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card,
       8 - (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card) := by
  have hcomp : ∀ r s : ZMod 2,
      (Finset.univ.filter fun i : Fin 16 => code2 (a₁, 1) i = r ∧ code2 (a₂, 1) i = s).card =
      (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m = r + s).card := by
    intro r s
    rw [fin16_even_odd_card]
    simp only [code2_even_bit, code2_odd_bit]
    have h1 : ∀ r' s' x y : ZMod 2, (x = r' ∧ y = s') ↔ (x + y = r' + s' ∧ x = r') := by decide
    have h2 : ∀ r' s' x y : ZMod 2, (x + 1 = r' ∧ y + 1 = s') ↔ (x + y = r' + s' ∧ ¬ (x = r')) := by decide
    have ha : ∀ m : Fin 8, even8 (a₁ + a₂) m = even8 a₁ m + even8 a₂ m := fun m =>
      congrFun (even8_add a₁ a₂) m
    have hL1 : (Finset.univ.filter fun m : Fin 8 => even8 a₁ m = r ∧ even8 a₂ m = s) =
        (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m = r + s).filter
          (fun m : Fin 8 => even8 a₁ m = r) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha, h1 r s]
    have hL2 : (Finset.univ.filter fun m : Fin 8 => even8 a₁ m + 1 = r ∧ even8 a₂ m + 1 = s) =
        (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m = r + s).filter
          (fun m : Fin 8 => ¬ (even8 a₁ m = r)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha, h2 r s]
    rw [hL1, hL2]
    exact card_filter_split _ _
  have hz01 : ∀ x : ZMod 2, (x = 1) ↔ (x ≠ 0) := by decide
  have hcomp0 : (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m = 0).card =
      8 - (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card := by
    have h := card_filter_split (Finset.univ : Finset (Fin 8))
      (fun m : Fin 8 => even8 (a₁ + a₂) m = 0)
    have h8 : (Finset.univ : Finset (Fin 8)).card = 8 := by simp
    have hne : (Finset.univ.filter fun m : Fin 8 => ¬ (even8 (a₁ + a₂) m = 0)) =
        Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0 := rfl
    rw [hne] at h
    omega
  have h00 : (0 : ZMod 2) + 0 = 0 := by decide
  have h01 : (0 : ZMod 2) + 1 = 1 := by decide
  have h10 : (1 : ZMod 2) + 0 = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold jointProfile
  rw [hcomp 0 0, hcomp 0 1, hcomp 1 0, hcomp 1 1, h00, h01, h10, h11]
  simp only [hz01, hcomp0]

/-- Biweight count of `code2` equals `bwD16Formula`. -/
lemma bw_code2_eq_formula (q : ℕ × ℕ × ℕ × ℕ) :
    ((Finset.univ : Finset (Code2Idx × Code2Idx)).filter
      fun p => jointProfile (code2 p.1) (code2 p.2) = q).card = bwD16Formula q := by
  rcases q with ⟨qa, qb, qc, qd⟩
  have hsum_split :
      ((Finset.univ : Finset (Code2Idx × Code2Idx)).filter
        fun p => jointProfile (code2 p.1) (code2 p.2) = (qa, qb, qc, qd)).card =
      (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
        if jointProfile (code2 (a₁, 0)) (code2 (a₂, 0)) = (qa, qb, qc, qd) then 1 else 0) +
      (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
        if jointProfile (code2 (a₁, 0)) (code2 (a₂, 1)) = (qa, qb, qc, qd) then 1 else 0) +
      (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
        if jointProfile (code2 (a₁, 1)) (code2 (a₂, 0)) = (qa, qb, qc, qd) then 1 else 0) +
      (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
        if jointProfile (code2 (a₁, 1)) (code2 (a₂, 1)) = (qa, qb, qc, qd) then 1 else 0) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsum2 : ∀ f : ZMod 2 → ℕ, ∑ t : ZMod 2, f t = f 0 + f 1 := by
      intro f; exact Fin.sum_univ_two f
    simp_rw [hsum2, Finset.sum_add_distrib]
    ring
  rw [hsum_split]
  unfold bwD16Formula
  dsimp only
  have hc128 : (Finset.univ : Finset (Fin 7 → ZMod 2)).card = 128 := by
    simp [ZMod.card]
  have hz2_ite : ∀ z : ZMod 2, z = if z = 1 then 1 else 0 := by decide
  have heven_wt : ∀ a : Fin 7 → ZMod 2,
      (Finset.univ.filter fun i : Fin 8 => even8 a i = 1).card % 2 = 0 := by
    intro a
    have hs : ((Finset.univ.filter fun i : Fin 8 => even8 a i = 1).card : ZMod 2) = 0 := by
      rw [← even8_sum_zero a]
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      apply Finset.sum_congr rfl; intro i _; exact (hz2_ite (even8 a i)).symm
    rw [ZMod.natCast_eq_zero_iff] at hs
    exact Nat.mod_eq_zero_of_dvd hs
  have heven_of_sum : ∀ w : Fin 8 → ZMod 2,
      (Finset.univ.filter fun i : Fin 8 => w i = 1).card % 2 = 0 →
      ∃ a : Fin 7 → ZMod 2, even8 a = w := by
    intro w hw
    refine ⟨fun j => w ⟨j.val, by omega⟩, ?_⟩
    ext m
    by_cases hm : m.val < 7
    · simp [even8, hm]
    · have hmval : m.val = 7 := by have := m.isLt; omega
      have hm7 : m = ⟨7, by omega⟩ := Fin.ext hmval
      rw [hm7]
      have hsum_w : ∑ i : Fin 8, w i = 0 := by
        have hs : ∑ i : Fin 8, w i = ((Finset.univ.filter fun i : Fin 8 => w i = 1).card : ZMod 2) := by
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          apply Finset.sum_congr rfl; intro i _; exact hz2_ite (w i)
        rw [hs, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hw
      have hsplit : ∑ i : Fin 8, w i = (∑ j : Fin 7, w ⟨j.val, by omega⟩) + w ⟨7, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]; rfl
      have h0 : (∑ j : Fin 7, w ⟨j.val, by omega⟩) + w ⟨7, by omega⟩ = 0 := hsplit.symm.trans hsum_w
      have h7 : even8 (fun j : Fin 7 => w ⟨j.val, by omega⟩) ⟨7, by omega⟩ =
          ∑ j : Fin 7, w ⟨j.val, by omega⟩ := by simp [even8]
      rw [h7]
      have := congrArg (· + w ⟨7, by omega⟩) h0
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  -- Term (0, 0)
  have hterm00 :
      (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
        if jointProfile (code2 (a₁, 0)) (code2 (a₂, 0)) = (qa, qb, qc, qd) then 1 else 0) =
      if qa % 2 = 0 ∧ qb % 2 = 0 ∧ qc % 2 = 0 ∧ qd % 2 = 0 ∧
          (qc / 2 + qd / 2) % 2 = 0 ∧ (qb / 2 + qd / 2) % 2 = 0 then
        multinom4 8 (qa / 2) (qb / 2) (qc / 2) (qd / 2) else 0 := by
    simp_rw [hjp00_code2]
    by_cases hcond : qa % 2 = 0 ∧ qb % 2 = 0 ∧ qc % 2 = 0 ∧ qd % 2 = 0 ∧
        (qc / 2 + qd / 2) % 2 = 0 ∧ (qb / 2 + qd / 2) % 2 = 0
    · rcases hcond with ⟨ha2, hb2, hc2, hd2, hcd2, hbd2⟩
      rw [if_pos ⟨ha2, hb2, hc2, hd2, hcd2, hbd2⟩,
          ← card_pairs_jointProfile 8 (qa / 2) (qb / 2) (qc / 2) (qd / 2),
          Finset.card_filter]
      let f : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2) → (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2) :=
        fun p => (even8 p.1, even8 p.2)
      have hf_inj : Function.Injective f := fun p₁ p₂ h =>
        Prod.ext (even8_injective (congrArg Prod.fst h)) (even8_injective (congrArg Prod.snd h))
      have hLHS :
          (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
            if (2 * (jointProfile (even8 a₁) (even8 a₂)).1,
                2 * (jointProfile (even8 a₁) (even8 a₂)).2.1,
                2 * (jointProfile (even8 a₁) (even8 a₂)).2.2.1,
                2 * (jointProfile (even8 a₁) (even8 a₂)).2.2.2) = (qa, qb, qc, qd) then 1 else 0) =
          ∑ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
            if jointProfile (f p).1 (f p).2 = (qa / 2, qb / 2, qc / 2, qd / 2) then 1 else 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a₁ _
        apply Finset.sum_congr rfl; intro a₂ _
        have hiff : ((2 * (jointProfile (even8 a₁) (even8 a₂)).1,
                2 * (jointProfile (even8 a₁) (even8 a₂)).2.1,
                2 * (jointProfile (even8 a₁) (even8 a₂)).2.2.1,
                2 * (jointProfile (even8 a₁) (even8 a₂)).2.2.2) = (qa, qb, qc, qd)) ↔
            jointProfile (even8 a₁) (even8 a₂) = (qa / 2, qb / 2, qc / 2, qd / 2) := by
          rcases jointProfile (even8 a₁) (even8 a₂) with ⟨r1, r2, r3, r4⟩
          simp only [Prod.mk.injEq]
          omega
        simp only [f, hiff]
      rw [hLHS]
      let g : (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2) → ℕ :=
        fun uv => if jointProfile uv.1 uv.2 = (qa / 2, qb / 2, qc / 2, qd / 2) then 1 else 0
      change (∑ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2), g (f p)) =
        ∑ uv : (Fin 8 → ZMod 2) × (Fin 8 → ZMod 2), g uv
      have hsum_inj : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
          (φ : α → β) (_ : Function.Injective φ) (ψ : β → ℕ)
          (_ : ∀ b, (∀ a, φ a ≠ b) → ψ b = 0),
          (∑ a : α, ψ (φ a)) = ∑ b : β, ψ b := by
        intro α β _ _ _ φ hφ ψ hz
        rw [← Finset.sum_image (fun _ _ _ _ h => hφ h)]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro b _ hnot
        exact hz b fun a ha => hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
      apply hsum_inj f hf_inj g
      intro uv hnot
      change (if jointProfile uv.1 uv.2 = (qa / 2, qb / 2, qc / 2, qd / 2) then 1 else 0) = 0
      rw [if_neg]
      intro hjp
      have hu_wt : (Finset.univ.filter fun i : Fin 8 => uv.1 i = 1).card = qc / 2 + qd / 2 := by
        have h := (card_filter_split (Finset.univ.filter fun i : Fin 8 => uv.1 i = 1)
          (fun i : Fin 8 => uv.2 i = 0)).symm
        have hne01 : ∀ z : ZMod 2, ¬ (z = 0) ↔ z = 1 := by decide
        rw [h]; simp only [Finset.filter_filter, hne01]
        simp only [jointProfile, Prod.mk.injEq] at hjp
        rw [hjp.2.2.1, hjp.2.2.2]
      have hv_wt : (Finset.univ.filter fun i : Fin 8 => uv.2 i = 1).card = qb / 2 + qd / 2 := by
        have h := (card_filter_split (Finset.univ.filter fun i : Fin 8 => uv.2 i = 1)
          (fun i : Fin 8 => uv.1 i = 0)).symm
        have hne01 : ∀ z : ZMod 2, ¬ (z = 0) ↔ z = 1 := by decide
        rw [h]; simp only [Finset.filter_filter, hne01]
        simp only [jointProfile, Prod.mk.injEq] at hjp
        have hcomm1 : (Finset.univ.filter fun i : Fin 8 => uv.2 i = 1 ∧ uv.1 i = 0) =
            Finset.univ.filter fun i : Fin 8 => uv.1 i = 0 ∧ uv.2 i = 1 := by
          ext i; simp [and_comm]
        have hcomm2 : (Finset.univ.filter fun i : Fin 8 => uv.2 i = 1 ∧ uv.1 i = 1) =
            Finset.univ.filter fun i : Fin 8 => uv.1 i = 1 ∧ uv.2 i = 1 := by
          ext i; simp [and_comm]
        rw [hcomm1, hcomm2, hjp.2.1, hjp.2.2.2]
      obtain ⟨a₁, ha₁⟩ := heven_of_sum uv.1 (by rw [hu_wt]; exact hcd2)
      obtain ⟨a₂, ha₂⟩ := heven_of_sum uv.2 (by rw [hv_wt]; exact hbd2)
      exact hnot (a₁, a₂) (Prod.ext ha₁ ha₂)
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero; intro a₁ _
      apply Finset.sum_eq_zero; intro a₂ _
      rw [if_neg]
      intro hjp
      apply hcond
      simp only [Prod.mk.injEq] at hjp
      have h1 : (Finset.univ.filter fun i : Fin 8 => even8 a₁ i = 1).card =
          (jointProfile (even8 a₁) (even8 a₂)).2.2.1 +
          (jointProfile (even8 a₁) (even8 a₂)).2.2.2 := by
        have h := (card_filter_split (Finset.univ.filter fun i : Fin 8 => even8 a₁ i = 1)
          (fun i : Fin 8 => even8 a₂ i = 0)).symm
        have hne01 : ∀ z : ZMod 2, ¬ (z = 0) ↔ z = 1 := by decide
        rw [h]; simp only [Finset.filter_filter, hne01, jointProfile]
      have h2 : (Finset.univ.filter fun i : Fin 8 => even8 a₂ i = 1).card =
          (jointProfile (even8 a₁) (even8 a₂)).2.1 +
          (jointProfile (even8 a₁) (even8 a₂)).2.2.2 := by
        have h := (card_filter_split (Finset.univ.filter fun i : Fin 8 => even8 a₂ i = 1)
          (fun i : Fin 8 => even8 a₁ i = 0)).symm
        have hne01 : ∀ z : ZMod 2, ¬ (z = 0) ↔ z = 1 := by decide
        rw [h]; simp only [Finset.filter_filter, hne01, jointProfile]
        have hc1 : (Finset.univ.filter fun i : Fin 8 => even8 a₂ i = 1 ∧ even8 a₁ i = 0) =
            Finset.univ.filter fun i : Fin 8 => even8 a₁ i = 0 ∧ even8 a₂ i = 1 := by
          ext i; simp [and_comm]
        have hc2 : (Finset.univ.filter fun i : Fin 8 => even8 a₂ i = 1 ∧ even8 a₁ i = 1) =
            Finset.univ.filter fun i : Fin 8 => even8 a₁ i = 1 ∧ even8 a₂ i = 1 := by
          ext i; simp [and_comm]
        rw [hc1, hc2]
      have he1 := heven_wt a₁
      have he2 := heven_wt a₂
      rw [h1] at he1; rw [h2] at he2
      omega
  -- Term (0, 1)
  have hterm01 :
      (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
        if jointProfile (code2 (a₁, 0)) (code2 (a₂, 1)) = (qa, qb, qc, qd) then 1 else 0) =
      if qa = qb ∧ qc = qd ∧ qa + qc = 8 ∧ qc % 2 = 0 then 128 * Nat.choose 8 qc else 0 := by
    simp_rw [hjp01_code2, Finset.sum_const, smul_eq_mul, hc128]
    rw [← Finset.mul_sum]
    by_cases hcond : qa = qb ∧ qc = qd ∧ qa + qc = 8
    · have heq : (∑ a₁ : Fin 7 → ZMod 2,
          if (8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card) = (qa, qb, qc, qd) then 1 else 0) =
          ((Finset.univ : Finset (Fin 7 → ZMod 2)).filter
            fun a => (Finset.univ.filter fun m : Fin 8 => even8 a m ≠ 0).card = qc).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro a₁ _
        have hiff : ((8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card) = (qa, qb, qc, qd)) ↔
            (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card = qc := by
          simp only [Prod.mk.injEq]; omega
        simp only [hiff]
      rw [heq, card_even8_weight qc]
      split_ifs <;> [rfl; omega; omega; simp]
    · have h0 : (∑ a₁ : Fin 7 → ZMod 2,
          if (8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card) = (qa, qb, qc, qd) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro a₁ _
        rw [if_neg]; intro h; apply hcond
        simp only [Prod.mk.injEq] at h
        have hle : (Finset.univ.filter fun m : Fin 8 => even8 a₁ m ≠ 0).card ≤ 8 := by
          calc _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_filter_le _ _
            _ = 8 := by simp
        omega
      rw [h0, mul_zero]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hcond
      · rfl
  -- Term (1, 0)
  have hterm10 :
      (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
        if jointProfile (code2 (a₁, 1)) (code2 (a₂, 0)) = (qa, qb, qc, qd) then 1 else 0) =
      if qa = qc ∧ qb = qd ∧ qa + qb = 8 ∧ qb % 2 = 0 then 128 * Nat.choose 8 qb else 0 := by
    rw [Finset.sum_comm]
    simp_rw [hjp10_code2, Finset.sum_const, smul_eq_mul, hc128]
    rw [← Finset.mul_sum]
    by_cases hcond : qa = qc ∧ qb = qd ∧ qa + qb = 8
    · have heq : (∑ a₂ : Fin 7 → ZMod 2,
          if (8 - (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card) = (qa, qb, qc, qd) then 1 else 0) =
          ((Finset.univ : Finset (Fin 7 → ZMod 2)).filter
            fun a => (Finset.univ.filter fun m : Fin 8 => even8 a m ≠ 0).card = qb).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro a₂ _
        have hiff : ((8 - (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card) = (qa, qb, qc, qd)) ↔
            (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card = qb := by
          simp only [Prod.mk.injEq]; omega
        simp only [hiff]
      rw [heq, card_even8_weight qb]
      split_ifs <;> [rfl; omega; omega; simp]
    · have h0 : (∑ a₂ : Fin 7 → ZMod 2,
          if (8 - (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card) = (qa, qb, qc, qd) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro a₂ _
        rw [if_neg]; intro h; apply hcond
        simp only [Prod.mk.injEq] at h
        have hle : (Finset.univ.filter fun m : Fin 8 => even8 a₂ m ≠ 0).card ≤ 8 := by
          calc _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_filter_le _ _
            _ = 8 := by simp
        omega
      rw [h0, mul_zero]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hcond
      · rfl
  -- Term (1, 1)
  have hterm11 :
      (∑ a₁ : Fin 7 → ZMod 2, ∑ a₂ : Fin 7 → ZMod 2,
        if jointProfile (code2 (a₁, 1)) (code2 (a₂, 1)) = (qa, qb, qc, qd) then 1 else 0) =
      if qa = qd ∧ qb = qc ∧ qa + qb = 8 ∧ qb % 2 = 0 then 128 * Nat.choose 8 qb else 0 := by
    simp_rw [hjp11_code2]
    have hreidx : ∀ a₁ : Fin 7 → ZMod 2,
        (∑ a₂ : Fin 7 → ZMod 2,
          if (8 - (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 (a₁ + a₂) m ≠ 0).card) =
              (qa, qb, qc, qd) then 1 else 0) =
        ∑ b : Fin 7 → ZMod 2,
          if (8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card) =
              (qa, qb, qc, qd) then 1 else 0 := by
      intro a₁
      exact Equiv.sum_comp (Equiv.addLeft a₁)
        (fun b => if (8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card) =
              (qa, qb, qc, qd) then 1 else 0)
    simp_rw [hreidx, Finset.sum_const, smul_eq_mul, hc128]
    by_cases hcond : qa = qd ∧ qb = qc ∧ qa + qb = 8
    · have heq : (∑ b : Fin 7 → ZMod 2,
          if (8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card) = (qa, qb, qc, qd) then 1 else 0) =
          ((Finset.univ : Finset (Fin 7 → ZMod 2)).filter
            fun a => (Finset.univ.filter fun m : Fin 8 => even8 a m ≠ 0).card = qb).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro b _
        have hiff : ((8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card) = (qa, qb, qc, qd)) ↔
            (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card = qb := by
          simp only [Prod.mk.injEq]; omega
        simp only [hiff]
      rw [heq, card_even8_weight qb]
      split_ifs <;> [rfl; omega; omega; simp]
    · have h0 : (∑ b : Fin 7 → ZMod 2,
          if (8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card,
              8 - (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card) = (qa, qb, qc, qd) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        rw [if_neg]; intro h; apply hcond
        simp only [Prod.mk.injEq] at h
        have hle : (Finset.univ.filter fun m : Fin 8 => even8 b m ≠ 0).card ≤ 8 := by
          calc _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_filter_le _ _
            _ = 8 := by simp
        omega
      rw [h0, mul_zero]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hcond
      · rfl
  rw [hterm00, hterm01, hterm10, hterm11]

/-- Explicit values of `bwE8` on `e8Supp`. -/
def bwE8Val (q : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if q = (8, 0, 0, 0) ∨ q = (0, 8, 0, 0) ∨ q = (0, 0, 8, 0) ∨ q = (0, 0, 0, 8) then 1
  else if q = (4, 4, 0, 0) ∨ q = (4, 0, 4, 0) ∨ q = (4, 0, 0, 4) ∨
          q = (0, 4, 4, 0) ∨ q = (0, 4, 0, 4) ∨ q = (0, 0, 4, 4) then 14
  else if q = (2, 2, 2, 2) then 168
  else 0

set_option maxRecDepth 4000 in
lemma bwE8Fast_eq_val : ∀ q ∈ e8Supp, bwE8Fast q = bwE8Val q := by
  decide

lemma bwE8_eq_val (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ e8Supp) : bwE8 q = bwE8Val q := by
  rw [bwE8_eq_fast]
  exact bwE8Fast_eq_val q hq

/-- The genus-2 (biweight) enumerators of `e_8 ⊕ e_8` and `d_{16}^+` are IDENTICAL! -/
theorem biweight_eq (q : ℕ × ℕ × ℕ × ℕ) :
    ((Finset.univ : Finset (Code1Idx × Code1Idx)).filter
      fun p => jointProfile (code1 p.1) (code1 p.2) = q).card =
    ((Finset.univ : Finset (Code2Idx × Code2Idx)).filter
      fun p => jointProfile (code2 p.1) (code2 p.2) = q).card := by
  rw [bw_code1_eq_conv, bw_code2_eq_formula]
  have hconv :
      (∑ q₁ ∈ e8Supp, ∑ q₂ ∈ e8Supp, if addQuad q₁ q₂ = q then bwE8 q₁ * bwE8 q₂ else 0) =
      (∑ q₁ ∈ e8Supp, ∑ q₂ ∈ e8Supp, if addQuad q₁ q₂ = q then bwE8Val q₁ * bwE8Val q₂ else 0) := by
    apply Finset.sum_congr rfl
    intro q₁ hq₁
    apply Finset.sum_congr rfl
    intro q₂ hq₂
    rw [bwE8_eq_val q₁ hq₁, bwE8_eq_val q₂ hq₂]
  rw [hconv]
  rcases q with ⟨a, b, c, d⟩
  by_cases hsum : a + b + c + d = 16 ∧ a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0
  · rcases hsum with ⟨hsum, ha2, hb2, hc2, hd2⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
    have hle : a' + b' + c' + d' = 8 := by omega
    have hcheck : ∀ (x y z : Fin 9), x.val + y.val + z.val ≤ 8 →
        (∑ q₁ ∈ e8Supp, ∑ q₂ ∈ e8Supp,
          if addQuad q₁ q₂ = (2 * x.val, 2 * y.val, 2 * z.val, 2 * (8 - x.val - y.val - z.val)) then
            bwE8Val q₁ * bwE8Val q₂ else 0) =
        bwD16Formula (2 * x.val, 2 * y.val, 2 * z.val, 2 * (8 - x.val - y.val - z.val)) := by
      decide
    have hd' : d' = 8 - a' - b' - c' := by omega
    rw [hd']
    exact hcheck ⟨a', by omega⟩ ⟨b', by omega⟩ ⟨c', by omega⟩ (show a' + b' + c' ≤ 8 by omega)
  · have hL : (∑ q₁ ∈ e8Supp, ∑ q₂ ∈ e8Supp,
        if addQuad q₁ q₂ = (a, b, c, d) then bwE8Val q₁ * bwE8Val q₂ else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro q₁ hq₁
      apply Finset.sum_eq_zero
      intro q₂ hq₂
      split_ifs with hq
      · exfalso
        have hprop : ∀ r ∈ e8Supp, r.1 + r.2.1 + r.2.2.1 + r.2.2.2 = 8 ∧
            r.1 % 2 = 0 ∧ r.2.1 % 2 = 0 ∧ r.2.2.1 % 2 = 0 ∧ r.2.2.2 % 2 = 0 := by decide
        have hp1 := hprop q₁ hq₁
        have hp2 := hprop q₂ hq₂
        simp only [addQuad, Prod.mk.injEq] at hq
        apply hsum
        omega
      · rfl
    have hR : bwD16Formula (a, b, c, d) = 0 := by
      unfold bwD16Formula
      dsimp only
      have h1 : (if a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 ∧
            (c / 2 + d / 2) % 2 = 0 ∧ (b / 2 + d / 2) % 2 = 0 then
          multinom4 8 (a / 2) (b / 2) (c / 2) (d / 2) else 0) = 0 := by
        split_ifs with h
        · unfold multinom4
          split_ifs with hm
          · exfalso; apply hsum; omega
          · rfl
        · rfl
      have h2 : (if a = b ∧ c = d ∧ a + c = 8 ∧ c % 2 = 0 then 128 * Nat.choose 8 c else 0) = 0 := by
        split_ifs with h
        · exfalso; apply hsum; omega
        · rfl
      have h3 : (if a = c ∧ b = d ∧ a + b = 8 ∧ b % 2 = 0 then 128 * Nat.choose 8 b else 0) = 0 := by
        split_ifs with h
        · exfalso; apply hsum; omega
        · rfl
      have h4 : (if a = d ∧ b = c ∧ a + b = 8 ∧ b % 2 = 0 then 128 * Nat.choose 8 b else 0) = 0 := by
        split_ifs with h
        · exfalso; apply hsum; omega
        · rfl
      rw [h1, h2, h3, h4]
    rw [hL, hR]

/-! ### Part 3: Generic semidirect product `DVec ⋊ H`, nilpotent kernel, unique block `1`,
and maximal Brauer pair `(D, 1)` -/

/-- The elementary abelian 3-group `(ZMod 3)^16` in multiplicative notation. -/
abbrev DVec : Type := Multiplicative (Fin 16 → ZMod 3)

/-- Standard basis vector `e_i` of `DVec`. -/
def basisD (i : Fin 16) : DVec :=
  Multiplicative.ofAdd (Pi.single i (1 : ZMod 3))

lemma dVec_pow_three (x : DVec) : x ^ 3 = 1 := by
  change Multiplicative.ofAdd (3 • Multiplicative.toAdd x) = Multiplicative.ofAdd 0
  congr 1
  ext i
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [h3, zero_mul]

lemma isPGroup_dVec : IsPGroup 3 DVec :=
  fun x => ⟨1, by simpa using dVec_pow_three x⟩

/-- Sign map `ZMod 2 → ZMod 3` sending `0 ↦ 1` and `1 ↦ -1`. -/
def sign3 (b : ZMod 2) : ZMod 3 :=
  if b = 0 then 1 else -1

lemma sign3_zero : sign3 0 = 1 := rfl
lemma sign3_one : sign3 1 = -1 := by decide
lemma sign3_add (a b : ZMod 2) : sign3 (a + b) = sign3 a * sign3 b := by decide +revert
lemma sign3_mul_self (a : ZMod 2) : sign3 a * sign3 a = 1 := by decide +revert
lemma sign3_injective : Function.Injective sign3 := by decide

/-- Diagonal `±1` automorphism of `DVec` associated to a binary vector `w : Fin 16 → ZMod 2`. -/
def diagMulAut (w : Fin 16 → ZMod 2) : MulAut DVec where
  toFun x := Multiplicative.ofAdd (fun i => sign3 (w i) * Multiplicative.toAdd x i)
  invFun x := Multiplicative.ofAdd (fun i => sign3 (w i) * Multiplicative.toAdd x i)
  left_inv x := by
    change Multiplicative.ofAdd (fun i => sign3 (w i) * (sign3 (w i) * Multiplicative.toAdd x i)) = x
    have h : (fun i => sign3 (w i) * (sign3 (w i) * Multiplicative.toAdd x i)) =
        Multiplicative.toAdd x := by
      ext i; rw [← mul_assoc, sign3_mul_self, one_mul]
    rw [h]; rfl
  right_inv x := by
    change Multiplicative.ofAdd (fun i => sign3 (w i) * (sign3 (w i) * Multiplicative.toAdd x i)) = x
    have h : (fun i => sign3 (w i) * (sign3 (w i) * Multiplicative.toAdd x i)) =
        Multiplicative.toAdd x := by
      ext i; rw [← mul_assoc, sign3_mul_self, one_mul]
    rw [h]; rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (fun i => sign3 (w i) * (Multiplicative.toAdd x i + Multiplicative.toAdd y i)) =
      Multiplicative.ofAdd (fun i => sign3 (w i) * Multiplicative.toAdd x i + sign3 (w i) * Multiplicative.toAdd y i)
    congr 1; ext i; ring

/-- Group homomorphism `(ZMod 2)^16 →* MulAut DVec` via diagonal `±1` matrices. -/
def diagAction : Multiplicative (Fin 16 → ZMod 2) →* MulAut DVec where
  toFun w := diagMulAut (Multiplicative.toAdd w)
  map_one' := by
    ext x i
    change sign3 0 * Multiplicative.toAdd x i = Multiplicative.toAdd x i
    rw [sign3_zero, one_mul]
  map_mul' w₁ w₂ := by
    ext x i
    change sign3 (Multiplicative.toAdd w₁ i + Multiplicative.toAdd w₂ i) * Multiplicative.toAdd x i =
      sign3 (Multiplicative.toAdd w₁ i) * (sign3 (Multiplicative.toAdd w₂ i) * Multiplicative.toAdd x i)
    rw [sign3_add, mul_assoc]

lemma diagAction_injective : Function.Injective diagAction := by
  intro w₁ w₂ h
  apply Multiplicative.toAdd.injective
  ext i
  have hi := congrArg (fun f : MulAut DVec => Multiplicative.toAdd (f (basisD i)) i) h
  change sign3 (Multiplicative.toAdd w₁ i) * Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) i =
    sign3 (Multiplicative.toAdd w₂ i) * Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) i at hi
  simp only [Pi.single_eq_same, mul_one] at hi
  exact sign3_injective hi

/-- The semidirect product `DVec ⋊ H` for a binary linear code `code : H →* (ZMod 2)^16`. -/
abbrev SemiG (H : Type) [Group H] (code : H →* Multiplicative (Fin 16 → ZMod 2)) : Type :=
  SemidirectProduct DVec H (diagAction.comp code)

/-- Equivalence `SemiG H code ≃ DVec × H` for `Fintype` and cardinality computations. -/
def semiGEquiv (H : Type) [Group H] (code : H →* Multiplicative (Fin 16 → ZMod 2)) :
    SemiG H code ≃ DVec × H where
  toFun g := (g.left, g.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := SemidirectProduct.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl

instance instFintypeSemiG (H : Type) [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) : Fintype (SemiG H code) :=
  Fintype.ofEquiv (DVec × H) (semiGEquiv H code).symm

/-- The normal Sylow 3-subgroup `D = inl(DVec)` of `SemiG H code`. -/
def normalD (H : Type) [Group H] (code : H →* Multiplicative (Fin 16 → ZMod 2)) :
    Subgroup (SemiG H code) :=
  SemidirectProduct.inl.range

/-- Isomorphism `DVec ≃* normalD H code`. -/
def normalDEquiv (H : Type) [Group H] (code : H →* Multiplicative (Fin 16 → ZMod 2)) :
    DVec ≃* normalD H code where
  toFun x := ⟨SemidirectProduct.inl x, x, rfl⟩
  invFun y := y.1.left
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    rcases y.2 with ⟨x, hx⟩
    change SemidirectProduct.inl y.1.left = y.1
    rw [← hx]
    rfl
  map_mul' x y := Subtype.ext (map_mul SemidirectProduct.inl x y)

lemma isPGroup_normalD (H : Type) [Group H] (code : H →* Multiplicative (Fin 16 → ZMod 2)) :
    IsPGroup 3 (normalD H code) := by
  intro x
  refine ⟨1, ?_⟩
  apply Subtype.ext
  rcases x.2 with ⟨d, hd⟩
  simp only [pow_one, Subgroup.coe_pow, Subgroup.coe_one, ← hd, ← map_pow, dVec_pow_three, map_one]

lemma pSubgroup_le_normalD {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1)
    {P : Subgroup (SemiG H code)} (hP : IsPGroup 3 P) :
    P ≤ normalD H code := by
  intro g hg
  obtain ⟨m, hm⟩ := hP ⟨g, hg⟩
  have hpow : g ^ (3 ^ m) = 1 := by
    have := congrArg Subtype.val hm
    simpa using this
  have hright_pow : g.right ^ (3 ^ m) = 1 := by
    have := congrArg SemidirectProduct.rightHom hpow
    simpa [map_pow, map_one] using this
  have hodd_all : ∀ n : ℕ, (3 ^ n) % 2 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hodd := hodd_all m
  have hright1 : g.right = 1 := by
    have hsplit : 3 ^ m = 2 * (3 ^ m / 2) + 1 := by omega
    rw [hsplit, pow_add, pow_mul, pow_one, sq, hH2, one_pow, one_mul] at hright_pow
    exact hright_pow
  exact ⟨g.left, SemidirectProduct.ext rfl hright1.symm⟩

/-- For a subgroup `P ≤ SemiG H code`, the subgroup of `H` centralizing `P`. -/
def centralizerH {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) (P : Subgroup (SemiG H code)) :
    Subgroup H where
  carrier := { h | ∀ g ∈ P, diagAction (code h) g.left = g.left }
  one_mem' := fun g _ => by simp
  mul_mem' := fun {h₁ h₂} hh₁ hh₂ g hg => by
    rw [map_mul, map_mul, MulAut.mul_apply, hh₂ g hg, hh₁ g hg]
  inv_mem' := fun {h} hh g hg => by
    have := congrArg (diagAction (code h⁻¹)) (hh g hg)
    rw [← MulAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one] at this
    exact this.symm

lemma mem_centralizer_iff_right_mem {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    {P : Subgroup (SemiG H code)} (hP : P ≤ normalD H code) (x : SemiG H code) :
    x ∈ Subgroup.centralizer (P : Set (SemiG H code)) ↔ x.right ∈ centralizerH code P := by
  constructor
  · intro hx g hg
    obtain ⟨d, hd⟩ := hP hg
    have hcomm := hx g hg
    have hleft := congrArg SemidirectProduct.left hcomm
    simp only [SemidirectProduct.mul_left, MonoidHom.comp_apply] at hleft
    have hgr : g.right = 1 := by rw [← hd]; rfl
    rw [hgr, map_one, map_one, MulAut.one_apply] at hleft
    rw [mul_comm x.left (diagAction (code x.right) g.left)] at hleft
    exact (mul_right_cancel hleft).symm
  · intro hx g hg
    obtain ⟨d, hd⟩ := hP hg
    have hgr : g.right = 1 := by rw [← hd]; rfl
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, MonoidHom.comp_apply, hgr, map_one, MulAut.one_apply]
      rw [hx g hg, mul_comm]
    · simp only [SemidirectProduct.mul_right, hgr, one_mul, mul_one]

/-- Isomorphism `C_{SemiG H code}(P) ≃* SemiG (centralizerH code P) ...` for `P ≤ normalD`. -/
def centralizerEquivSemiG {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    {P : Subgroup (SemiG H code)} (hP : P ≤ normalD H code) :
    Subgroup.centralizer (P : Set (SemiG H code)) ≃*
      SemiG (centralizerH code P) (code.comp (centralizerH code P).subtype) where
  toFun x := ⟨x.1.left, ⟨x.1.right, (mem_centralizer_iff_right_mem code hP x.1).mp x.2⟩⟩
  invFun y := ⟨⟨y.left, y.right.1⟩, (mem_centralizer_iff_right_mem code hP ⟨y.left, y.right.1⟩).mpr y.right.2⟩
  left_inv x := by apply Subtype.ext; exact SemidirectProduct.ext rfl rfl
  right_inv y := SemidirectProduct.ext rfl (Subtype.ext rfl)
  map_mul' x y := SemidirectProduct.ext rfl (Subtype.ext rfl)

/-- Projection `k[DVec ⋊ H] →+* k[H]` induced by `SemidirectProduct.rightHom`. -/
noncomputable def projH (k : Type) [Field k] {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) :
    MonoidAlgebra k (SemiG H code) →+* MonoidAlgebra k H :=
  MonoidAlgebra.mapDomainRingHom k SemidirectProduct.rightHom

/-- Augmentation generators `δ_i = [inl(e_i)] - 1` of `ker(projH)`. -/
noncomputable def augDelta (k : Type) [Field k] {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) (i : Fin 16) :
    MonoidAlgebra k (SemiG H code) :=
  MonoidAlgebra.single (SemidirectProduct.inl (basisD i)) 1 - 1

lemma augDelta_comm {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) (i j : Fin 16) :
    augDelta k code i * augDelta k code j = augDelta k code j * augDelta k code i := by
  unfold augDelta
  have hcomm : (MonoidAlgebra.single (SemidirectProduct.inl (basisD i) : SemiG H code) (1 : k)) *
      (MonoidAlgebra.single (SemidirectProduct.inl (basisD j) : SemiG H code) (1 : k)) =
      (MonoidAlgebra.single (SemidirectProduct.inl (basisD j) : SemiG H code) (1 : k)) *
      (MonoidAlgebra.single (SemidirectProduct.inl (basisD i) : SemiG H code) (1 : k)) := by
    simp only [MonoidAlgebra.single_mul_single, one_mul, ← map_mul, mul_comm (basisD i)]
  simp only [sub_mul, mul_sub, one_mul, mul_one, hcomm]
  abel

lemma augDelta_cube {k H : Type} [Field k] [CharP k 3] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) (i : Fin 16) :
    augDelta k code i ^ 3 = 0 := by
  set x : MonoidAlgebra k (SemiG H code) :=
    MonoidAlgebra.single (SemidirectProduct.inl (basisD i)) 1
  have hx3 : x ^ 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one]
    simp only [x, MonoidAlgebra.single_mul_single, one_mul]
    rw [← map_mul, ← map_mul]
    have h3 : basisD i * basisD i * basisD i = 1 := by
      have := dVec_pow_three (basisD i)
      simpa [pow_succ, pow_one] using this
    rw [h3, map_one]
    rfl
  change (x - 1) ^ 3 = 0
  have h3zero : ∀ y : MonoidAlgebra k (SemiG H code), y + y + y = 0 := fun y => by
    have : y + y + y = ((3 : ℕ) : k) • y := by
      have h3 : ((3 : ℕ) : k) = 1 + 1 + 1 := by norm_num
      rw [h3, add_smul, add_smul, one_smul]
    rw [this, CharP.cast_eq_zero k 3, zero_smul]
  have hexp : (x - 1) ^ 3 = (x ^ 3 - 1) - (x ^ 2 + x ^ 2 + x ^ 2) + (x + x + x) := by
    noncomm_ring
  rw [hexp, hx3, sub_self, h3zero (x ^ 2), h3zero x, sub_zero, add_zero]

lemma mul_augDelta_slide {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) (i : Fin 16)
    (r : MonoidAlgebra k (SemiG H code)) :
    ∃ r' : MonoidAlgebra k (SemiG H code),
      r * augDelta k code i = augDelta k code i * r' := by
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    have hsplit : (MonoidAlgebra.single g (1 : k)) =
        MonoidAlgebra.single (SemidirectProduct.inl g.left) 1 *
        MonoidAlgebra.single (SemidirectProduct.inr g.right) 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
      congr 1
      apply SemidirectProduct.ext <;> simp
    have hinr : ∃ u : MonoidAlgebra k (SemiG H code),
        MonoidAlgebra.single (SemidirectProduct.inr g.right : SemiG H code) (1 : k) *
          augDelta k code i = augDelta k code i * u := by
      by_cases hw : Multiplicative.toAdd (code g.right) i = 0
      · refine ⟨MonoidAlgebra.single (SemidirectProduct.inr g.right) 1, ?_⟩
        have hconj : (SemidirectProduct.inr g.right : SemiG H code) *
            SemidirectProduct.inl (basisD i) =
            SemidirectProduct.inl (basisD i) * SemidirectProduct.inr g.right := by
          apply SemidirectProduct.ext
          · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
              SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
              one_mul, mul_one, MonoidHom.comp_apply, map_one]
            change Multiplicative.ofAdd (fun j => sign3 (Multiplicative.toAdd (code g.right) j) *
              Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) j) = basisD i
            congr 1; ext j
            by_cases hj : j = i
            · subst hj; simp [hw, sign3_zero]
            · simp [Pi.single_eq_of_ne hj]
          · simp
        unfold augDelta
        simp only [mul_sub, sub_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single, hconj]
      · have hw1 : Multiplicative.toAdd (code g.right) i = 1 := by
          have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
          exact this _ hw
        set x : MonoidAlgebra k (SemiG H code) :=
          MonoidAlgebra.single (SemidirectProduct.inl (basisD i)) 1
        refine ⟨(x + 1) * MonoidAlgebra.single (SemidirectProduct.inr g.right) 1, ?_⟩
        have hconj : (SemidirectProduct.inr g.right : SemiG H code) *
            SemidirectProduct.inl (basisD i) =
            SemidirectProduct.inl (basisD i * basisD i) * SemidirectProduct.inr g.right := by
          apply SemidirectProduct.ext
          · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
              SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
              one_mul, mul_one, MonoidHom.comp_apply, map_one]
            change Multiplicative.ofAdd (fun j => sign3 (Multiplicative.toAdd (code g.right) j) *
              Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) j) =
              Multiplicative.ofAdd (Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) +
                Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3))
            congr 1; ext j
            by_cases hj : j = i
            · subst hj
              simp only [hw1, sign3_one, Pi.single_eq_same, Pi.add_apply, mul_one]
              decide
            · simp [Pi.single_eq_of_ne hj]
          · simp
        have hxx : x * x = MonoidAlgebra.single (SemidirectProduct.inl (basisD i * basisD i)) 1 := by
          simp only [x, MonoidAlgebra.single_mul_single, one_mul, map_mul]
        have hdiff : (x - 1) * (x + 1) = x * x - 1 := by noncomm_ring
        change MonoidAlgebra.single (SemidirectProduct.inr g.right) 1 * (x - 1) =
          (x - 1) * ((x + 1) * MonoidAlgebra.single (SemidirectProduct.inr g.right) 1)
        rw [← mul_assoc, hdiff, hxx, mul_sub, sub_mul, mul_one, one_mul]
        simp only [x, MonoidAlgebra.single_mul_single, one_mul, hconj]
    rcases hinr with ⟨u, hu⟩
    have hinl_comm : MonoidAlgebra.single (SemidirectProduct.inl g.left : SemiG H code) (1 : k) *
        augDelta k code i = augDelta k code i *
        MonoidAlgebra.single (SemidirectProduct.inl g.left : SemiG H code) (1 : k) := by
      unfold augDelta
      have hc : (SemidirectProduct.inl g.left : SemiG H code) * SemidirectProduct.inl (basisD i) =
          SemidirectProduct.inl (basisD i) * SemidirectProduct.inl g.left := by
        rw [← map_mul, ← map_mul, mul_comm]
      simp only [mul_sub, sub_mul, mul_one, one_mul, MonoidAlgebra.single_mul_single, hc]
    refine ⟨MonoidAlgebra.single (SemidirectProduct.inl g.left) 1 * u, ?_⟩
    rw [MonoidAlgebra.of_apply, hsplit, mul_assoc, hu, ← mul_assoc, hinl_comm, mul_assoc]
  | add p q hp hq =>
    rcases hp with ⟨p', hp'⟩
    rcases hq with ⟨q', hq'⟩
    exact ⟨p' + q', by rw [add_mul, hp', hq', mul_add]⟩
  | smul c p hp =>
    rcases hp with ⟨p', hp'⟩
    exact ⟨c • p', by rw [smul_mul_assoc, hp', mul_smul_comm]⟩

lemma inl_sub_one_mem_augDelta_span {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) (d : DVec) :
    ∃ y : Fin 16 → MonoidAlgebra k (SemiG H code),
      MonoidAlgebra.single (SemidirectProduct.inl d : SemiG H code) (1 : k) - 1 =
        ∑ i : Fin 16, augDelta k code i * y i := by
  have hdecomp : d = ∏ i : Fin 16, basisD i ^ (Multiplicative.toAdd d i).val := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    ext j
    simp only [Finset.sum_apply, basisD, toAdd_pow, toAdd_ofAdd]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsingle_pow : ∀ (i : Fin 16) (n : ℕ),
      ∃ z : MonoidAlgebra k (SemiG H code),
        MonoidAlgebra.single (SemidirectProduct.inl (basisD i ^ n) : SemiG H code) (1 : k) - 1 =
          augDelta k code i * z := by
    intro i n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [pow_zero, map_one, mul_zero]
      exact sub_self 1
    | succ m ih =>
      rcases ih with ⟨z, hz⟩
      refine ⟨MonoidAlgebra.single (SemidirectProduct.inl (basisD i ^ m)) 1 + z, ?_⟩
      rw [pow_succ', map_mul]
      have hmul : MonoidAlgebra.single
          (SemidirectProduct.inl (basisD i) * SemidirectProduct.inl (basisD i ^ m) : SemiG H code) (1 : k) =
          MonoidAlgebra.single (SemidirectProduct.inl (basisD i)) 1 *
          MonoidAlgebra.single (SemidirectProduct.inl (basisD i ^ m)) 1 := by
        simp [MonoidAlgebra.single_mul_single]
      rw [hmul, mul_add, ← hz]
      unfold augDelta
      noncomm_ring
  have hfinset : ∀ s : Finset (Fin 16),
      ∃ y : Fin 16 → MonoidAlgebra k (SemiG H code),
        MonoidAlgebra.single (SemidirectProduct.inl (∏ i ∈ s, basisD i ^ (Multiplicative.toAdd d i).val) :
            SemiG H code) (1 : k) - 1 =
          ∑ i : Fin 16, augDelta k code i * y i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, ?_⟩
      simp only [Finset.prod_empty, map_one, mul_zero, Finset.sum_const_zero]
      exact sub_self 1
    | @insert a s' ha ih =>
      rcases ih with ⟨y, hy⟩
      rcases hsingle_pow a (Multiplicative.toAdd d a).val with ⟨z, hz⟩
      set prodRest : DVec := ∏ i ∈ s', basisD i ^ (Multiplicative.toAdd d i).val
      refine ⟨fun i => y i + if i = a then z * MonoidAlgebra.single (SemidirectProduct.inl prodRest) 1 else 0, ?_⟩
      rw [Finset.prod_insert ha, map_mul]
      have hmul : MonoidAlgebra.single
          (SemidirectProduct.inl (basisD a ^ (Multiplicative.toAdd d a).val) *
            SemidirectProduct.inl prodRest : SemiG H code) (1 : k) =
          MonoidAlgebra.single (SemidirectProduct.inl (basisD a ^ (Multiplicative.toAdd d a).val)) 1 *
          MonoidAlgebra.single (SemidirectProduct.inl prodRest) 1 := by
        simp [MonoidAlgebra.single_mul_single]
      rw [hmul]
      have hid : MonoidAlgebra.single (SemidirectProduct.inl (basisD a ^ (Multiplicative.toAdd d a).val) : SemiG H code) (1 : k) *
          MonoidAlgebra.single (SemidirectProduct.inl prodRest : SemiG H code) 1 - 1 =
          (MonoidAlgebra.single (SemidirectProduct.inl prodRest : SemiG H code) 1 - 1) +
          (MonoidAlgebra.single (SemidirectProduct.inl (basisD a ^ (Multiplicative.toAdd d a).val) : SemiG H code) 1 - 1) *
          MonoidAlgebra.single (SemidirectProduct.inl prodRest : SemiG H code) 1 := by
        noncomm_ring
      rw [hid, hy, hz, mul_assoc]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [hia]
      · intro h; exact absurd (Finset.mem_univ a) h
  rw [hdecomp]
  exact hfinset Finset.univ

lemma ker_projH_eq_sum_augDelta {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    {x : MonoidAlgebra k (SemiG H code)} (hx : projH k code x = 0) :
    ∃ y : Fin 16 → MonoidAlgebra k (SemiG H code),
      x = ∑ i : Fin 16, augDelta k code i * y i := by
  have hx_sub : x = x - MonoidAlgebra.mapDomainRingHom k SemidirectProduct.inr (projH k code x) := by
    rw [hx, map_zero, sub_zero]
  rw [hx_sub]
  clear hx hx_sub
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply]
    have hproj : MonoidAlgebra.mapDomainRingHom k
        (SemidirectProduct.inr (N := DVec) (G := H) (φ := diagAction.comp code))
        (projH k code (MonoidAlgebra.single g (1 : k))) =
        MonoidAlgebra.single (SemidirectProduct.inr g.right) 1 := by
      simp [projH, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    rw [hproj]
    have hsplit : (MonoidAlgebra.single g (1 : k)) =
        MonoidAlgebra.single (SemidirectProduct.inl g.left) 1 *
        MonoidAlgebra.single (SemidirectProduct.inr g.right) 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
      congr 1; apply SemidirectProduct.ext <;> simp
    rw [hsplit]
    have hfac : MonoidAlgebra.single (SemidirectProduct.inl g.left : SemiG H code) (1 : k) *
        MonoidAlgebra.single (SemidirectProduct.inr g.right) 1 -
        MonoidAlgebra.single (SemidirectProduct.inr g.right) 1 =
        (MonoidAlgebra.single (SemidirectProduct.inl g.left) 1 - 1) *
        MonoidAlgebra.single (SemidirectProduct.inr g.right) 1 := by
      noncomm_ring
    rw [hfac]
    rcases inl_sub_one_mem_augDelta_span (k := k) code g.left with ⟨y, hy⟩
    rw [hy, Finset.sum_mul]
    refine ⟨fun i => y i * MonoidAlgebra.single (SemidirectProduct.inr g.right) 1, ?_⟩
    simp_rw [mul_assoc]
  | add p q hp hq =>
    rcases hp with ⟨yp, hyp⟩
    rcases hq with ⟨yq, hyq⟩
    refine ⟨fun i => yp i + yq i, ?_⟩
    rw [map_add, map_add]
    have : p + q - (MonoidAlgebra.mapDomainRingHom k SemidirectProduct.inr (projH k code p) +
        MonoidAlgebra.mapDomainRingHom k SemidirectProduct.inr (projH k code q)) =
        (p - MonoidAlgebra.mapDomainRingHom k SemidirectProduct.inr (projH k code p)) +
        (q - MonoidAlgebra.mapDomainRingHom k SemidirectProduct.inr (projH k code q)) := by abel
    rw [this, hyp, hyq]
    simp_rw [mul_add, Finset.sum_add_distrib]
  | smul c p hp =>
    rcases hp with ⟨yp, hyp⟩
    refine ⟨fun i => c • yp i, ?_⟩
    have hsm : MonoidAlgebra.mapDomainRingHom k
        (SemidirectProduct.inr (N := DVec) (G := H) (φ := diagAction.comp code))
        (projH k code (c • p)) =
        c • MonoidAlgebra.mapDomainRingHom k
        (SemidirectProduct.inr (N := DVec) (G := H) (φ := diagAction.comp code))
        (projH k code p) := by
      apply MonoidAlgebra.ext
      change Finsupp.mapDomain SemidirectProduct.inr
          (Finsupp.mapDomain SemidirectProduct.rightHom (c • p.coeff)) =
        c • Finsupp.mapDomain SemidirectProduct.inr
          (Finsupp.mapDomain SemidirectProduct.rightHom p.coeff)
      rw [Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
    rw [hsm, ← smul_sub, hyp, Finset.smul_sum]
    simp_rw [mul_smul_comm]

/-- Ordered product of `(augDelta k code i) ^ (e i)` over a list `l : List (Fin 16)`. -/
noncomputable def listProdAugDelta (k : Type) [Field k] {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (l : List (Fin 16)) (e : Fin 16 → ℕ) : MonoidAlgebra k (SemiG H code) :=
  (l.map fun i => augDelta k code i ^ e i).prod

lemma listProdAugDelta_comm_single {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (l : List (Fin 16)) (e : Fin 16 → ℕ) (j : Fin 16) :
    listProdAugDelta k code l e * augDelta k code j =
    augDelta k code j * listProdAugDelta k code l e := by
  induction l with
  | nil => simp [listProdAugDelta]
  | cons a t ih =>
    simp only [listProdAugDelta, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_assoc, ih, ← mul_assoc]
    have hc : augDelta k code a ^ e a * augDelta k code j =
        augDelta k code j * augDelta k code a ^ e a :=
      Commute.pow_left (augDelta_comm code a j) (e a)
    rw [hc, mul_assoc]

lemma listProdAugDelta_mul_single {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (l : List (Fin 16)) (hl : l.Nodup) (e : Fin 16 → ℕ) (j : Fin 16) (hj : j ∈ l) :
    listProdAugDelta k code l e * augDelta k code j =
    listProdAugDelta k code l (fun i => e i + if i = j then 1 else 0) := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [listProdAugDelta, List.map_cons, List.prod_cons] at ih ⊢
    by_cases haj : a = j
    · subst haj
      have hmap : (t.map fun i => augDelta k code i ^ (e i + if i = a then 1 else 0)) =
          (t.map fun i => augDelta k code i ^ e i) := by
        apply List.map_congr_left
        intro i hi
        have hia : i ≠ a := fun h => hl.1 (h ▸ hi)
        simp [hia]
      have hcomm := listProdAugDelta_comm_single (k := k) code t e a
      dsimp only [listProdAugDelta] at hcomm
      rw [hmap, mul_assoc, hcomm, ← mul_assoc]
      simp [pow_succ]
    · have hjt : j ∈ t := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h.symm haj
        · exact h
      rw [mul_assoc, ih hl.2 hjt]
      simp [haj]

lemma listProdAugDelta_eq_zero_of_mem {k H : Type} [Field k] [CharP k 3] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (l : List (Fin 16)) (e : Fin 16 → ℕ) (j : Fin 16) (hj : j ∈ l) (h3 : 3 ≤ e j) :
    listProdAugDelta k code l e = 0 := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    simp only [listProdAugDelta, List.map_cons, List.prod_cons] at ih ⊢
    rcases List.mem_cons.mp hj with rfl | ht
    · obtain ⟨m, hm⟩ : ∃ m, e j = 3 + m := ⟨e j - 3, by omega⟩
      rw [hm, pow_add, augDelta_cube, zero_mul, zero_mul]
    · rw [ih ht, mul_zero]

lemma listProdAugDelta_single_one {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (l : List (Fin 16)) (hl : l.Nodup) (j : Fin 16) (hj : j ∈ l) :
    listProdAugDelta k code l (fun i => if i = j then 1 else 0) = augDelta k code j := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [listProdAugDelta, List.map_cons, List.prod_cons] at ih ⊢
    by_cases haj : a = j
    · subst haj
      have hrest : (t.map fun i => augDelta k code i ^ (if i = a then 1 else 0)).prod = 1 := by
        have h1 : (t.map fun i => augDelta k code i ^ (if i = a then 1 else 0)) =
            t.map (fun _ => (1 : MonoidAlgebra k (SemiG H code))) := by
          apply List.map_congr_left
          intro i hi
          have hia : i ≠ a := fun h => hl.1 (h ▸ hi)
          simp [hia]
        rw [h1]
        induction t with
        | nil => rfl
        | cons _ _ _ => simp
      rw [hrest, mul_one]
      simp
    · have hjt : j ∈ t := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd h.symm haj
        · exact h
      rw [ih hl.2 hjt]
      simp [haj]

/-- Submodule `augPow k code n` generated by `(∏_list (δ_i)^(e i)) * r` with `∑ e i ≥ n`. -/
noncomputable def augPow (k : Type) [Field k] {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) (n : ℕ) :
    Submodule k (MonoidAlgebra k (SemiG H code)) :=
  Submodule.span k
    { z | ∃ (e : Fin 16 → ℕ) (r : MonoidAlgebra k (SemiG H code)),
        n ≤ ∑ i : Fin 16, e i ∧
        z = listProdAugDelta k code (List.finRange 16) e * r }

lemma ker_projH_mem_augPow_one {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    {x : MonoidAlgebra k (SemiG H code)} (hx : projH k code x = 0) :
    x ∈ augPow k code 1 := by
  rcases ker_projH_eq_sum_augDelta code hx with ⟨y, rfl⟩
  apply Submodule.sum_mem
  intro i _
  apply Submodule.subset_span
  refine ⟨fun j => if j = i then 1 else 0, y i, ?_, ?_⟩
  · simp
  · rw [listProdAugDelta_single_one code (List.finRange 16) (List.nodup_finRange 16) i
      (List.mem_finRange i)]

lemma augPow_mul_ker_projH {k H : Type} [Field k] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) {n : ℕ}
    {z x : MonoidAlgebra k (SemiG H code)}
    (hz : z ∈ augPow k code n) (hx : projH k code x = 0) :
    z * x ∈ augPow k code (n + 1) := by
  rcases ker_projH_eq_sum_augDelta code hx with ⟨y, rfl⟩
  rw [Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  have hsingle : ∀ w ∈ augPow k code n, w * (augDelta k code j * y j) ∈ augPow k code (n + 1) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨e, r, he, rfl⟩
      rcases mul_augDelta_slide code j r with ⟨r', hr'⟩
      apply Submodule.subset_span
      let e' : Fin 16 → ℕ := fun i => e i + if i = j then 1 else 0
      refine ⟨e', r' * y j, ?_, ?_⟩
      · simp only [e', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        omega
      · calc listProdAugDelta k code (List.finRange 16) e * r * (augDelta k code j * y j)
            = listProdAugDelta k code (List.finRange 16) e * (r * augDelta k code j) * y j := by
                simp only [mul_assoc]
          _ = listProdAugDelta k code (List.finRange 16) e * (augDelta k code j * r') * y j := by
                rw [hr']
          _ = (listProdAugDelta k code (List.finRange 16) e * augDelta k code j) * (r' * y j) := by
                simp only [mul_assoc]
          _ = listProdAugDelta k code (List.finRange 16) e' * (r' * y j) := by
                rw [listProdAugDelta_mul_single code (List.finRange 16) (List.nodup_finRange 16)
                  e j (List.mem_finRange j)]
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  exact hsingle z hz

lemma augPow_33_eq_bot {k H : Type} [Field k] [CharP k 3] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) :
    augPow k code 33 = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨e, r, he, rfl⟩
    have hex : ∃ j : Fin 16, 3 ≤ e j := by
      by_contra h
      push Not at h
      have hle : ∑ i : Fin 16, e i ≤ ∑ _i : Fin 16, 2 :=
        Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (h i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    rcases hex with ⟨j, hj⟩
    rw [listProdAugDelta_eq_zero_of_mem code (List.finRange 16) e j (List.mem_finRange j) hj,
      zero_mul]
    exact Submodule.zero_mem ⊥
  | zero => exact Submodule.zero_mem ⊥
  | add a b _ _ ha hb => exact Submodule.add_mem ⊥ ha hb
  | smul c a _ ha => exact Submodule.smul_mem ⊥ c ha

lemma ker_projH_pow_33 {k H : Type} [Field k] [CharP k 3] [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    {x : MonoidAlgebra k (SemiG H code)} (hx : projH k code x = 0) :
    x ^ 33 = 0 := by
  have hmem : ∀ n : ℕ, 1 ≤ n → x ^ n ∈ augPow k code n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa using ker_projH_mem_augPow_one code hx
      | succ m' =>
        rw [pow_succ]
        exact augPow_mul_ker_projH code (ih (by omega)) hx
  have h33 : x ^ 33 ∈ augPow k code 33 := hmem 33 (by omega)
  rw [augPow_33_eq_bot] at h33
  exact h33

/-- For any central element `z` of `k[DVec ⋊ H]` (with injective `code`),
`projH z` is a scalar multiple of `1`. -/
lemma projH_central_eq_smul_one {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hcode : Function.Injective code)
    {z : MonoidAlgebra k (SemiG H code)}
    (hz : ∀ y : MonoidAlgebra k (SemiG H code), y * z = z * y) :
    projH k code z = ((projH k code z).coeff 1) • (1 : MonoidAlgebra k H) := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  by_cases ha : a = 1
  · subst ha
    simp [MonoidAlgebra.one_def]
  · have hRHS : (((projH k code z).coeff 1) • (1 : MonoidAlgebra k H)).coeff a = 0 := by
      simp [MonoidAlgebra.one_def, ha]
    rw [hRHS]
    have hne : code a ≠ 1 := fun h => ha (hcode (h.trans (map_one code).symm))
    have hex : ∃ i : Fin 16, Multiplicative.toAdd (code a) i ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply Multiplicative.toAdd.injective
      ext i
      exact h i
    rcases hex with ⟨i, hi⟩
    have hi1 : Multiplicative.toAdd (code a) i = 1 := by
      have : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
      exact this _ hi
    have hinv_coeff : ∀ d : DVec, z.coeff ⟨basisD i * d, a⟩ = z.coeff ⟨d, a⟩ := by
      have hstep2 : ∀ d : DVec, z.coeff ⟨basisD i * basisD i * d, a⟩ = z.coeff ⟨d, a⟩ := by
        intro d
        set g : SemiG H code := SemidirectProduct.inl (basisD i)
        have hzg := hz (MonoidAlgebra.single g (1 : k))
        have hconj : g * (⟨d, a⟩ : SemiG H code) = ⟨basisD i * basisD i * d, a⟩ * g := by
          apply SemidirectProduct.ext
          · simp only [g, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
              SemidirectProduct.right_inl, MonoidHom.comp_apply, map_one, MulAut.one_apply]
            apply Multiplicative.toAdd.injective
            ext j
            simp only [toAdd_mul, Pi.add_apply]
            change Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) j + Multiplicative.toAdd d j =
              (Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) j +
                Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) j + Multiplicative.toAdd d j) +
              sign3 (Multiplicative.toAdd (code a) j) * Pi.single (M := fun _ => ZMod 3) i (1 : ZMod 3) j
            by_cases hj : j = i
            · subst hj
              simp only [Pi.single_eq_same, hi1, sign3_one, mul_one]
              ring
            · simp [Pi.single_eq_of_ne hj]
          · simp [g]
        have hc1 : (MonoidAlgebra.single g (1 : k) * z).coeff (g * ⟨d, a⟩) = z.coeff ⟨d, a⟩ := by
          rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel_left]
        have hc2 : (z * MonoidAlgebra.single g (1 : k)).coeff (⟨basisD i * basisD i * d, a⟩ * g) =
            z.coeff ⟨basisD i * basisD i * d, a⟩ := by
          rw [MonoidAlgebra.coeff_mul_single_apply, mul_one, mul_inv_cancel_right]
        rw [← hc2, ← hconj, ← hzg, hc1]
      intro d
      have heq1 := hstep2 d
      have heq2 := hstep2 (basisD i * basisD i * d)
      have h4 : basisD i * basisD i * (basisD i * basisD i * d) = basisD i * d := by
        have h3 : basisD i * basisD i * basisD i = 1 := by
          have := dVec_pow_three (basisD i)
          simpa [pow_succ, pow_one] using this
        calc basisD i * basisD i * (basisD i * basisD i * d)
            = (basisD i * basisD i * basisD i) * (basisD i * d) := by group
          _ = basisD i * d := by rw [h3, one_mul]
      rw [h4] at heq2
      exact heq2.trans heq1
    -- Express `(projH k code z).coeff a` as `∑ d : DVec, z.coeff ⟨d, a⟩`
    have hcoeff_sum : (projH k code z).coeff a = ∑ d : DVec, z.coeff ⟨d, a⟩ := by
      change (Finsupp.mapDomain SemidirectProduct.rightHom z.coeff) a = _
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rw [← Equiv.sum_comp (semiGEquiv H code).symm, Fintype.sum_prod_type]
      simp only [semiGEquiv, Equiv.coe_fn_symm_mk]
      have hright : ∀ (d : DVec) (b : H),
          SemidirectProduct.rightHom (⟨d, b⟩ : SemiG H code) = b := fun _ _ => rfl
      simp_rw [hright]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; exact Finsupp.single_eq_of_ne hba.symm
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hcoeff_sum]
    -- Split `DVec` at coordinate `i`
    let eSplit : DVec ≃ ZMod 3 × ({ j : Fin 16 // j ≠ i } → ZMod 3) :=
      { toFun := fun d => (Multiplicative.toAdd d i, fun j => Multiplicative.toAdd d j.1)
        invFun := fun p => Multiplicative.ofAdd (fun j => if h : j = i then p.1 else p.2 ⟨j, h⟩)
        left_inv := fun d => by
          apply Multiplicative.toAdd.injective
          ext j; simp only [toAdd_ofAdd]
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun p => by
          ext
          · simp
          · rename_i x
            simp [x.2] }
    rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type_right]
    apply Finset.sum_eq_zero
    intro rest _
    have hstep : ∀ c : ZMod 3,
        eSplit.symm (c + 1, rest) = basisD i * eSplit.symm (c, rest) := by
      intro c
      apply Multiplicative.toAdd.injective
      ext j
      simp only [eSplit, Equiv.coe_fn_symm_mk, toAdd_mul, Pi.add_apply, basisD, toAdd_ofAdd]
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte, Pi.single_eq_same]
        ring
      · simp [hj]
    have hc1 : z.coeff ⟨eSplit.symm (1, rest), a⟩ = z.coeff ⟨eSplit.symm (0, rest), a⟩ := by
      have := hstep 0
      rw [zero_add] at this
      rw [this, hinv_coeff]
    have hc2 : z.coeff ⟨eSplit.symm (2, rest), a⟩ = z.coeff ⟨eSplit.symm (0, rest), a⟩ := by
      have := hstep 1
      have h11 : (1 : ZMod 3) + 1 = 2 := by decide
      rw [h11] at this
      rw [this, hinv_coeff, hc1]
    have hsum3 : (∑ c : ZMod 3, z.coeff ⟨eSplit.symm (c, rest), a⟩) =
        z.coeff ⟨eSplit.symm (0, rest), a⟩ +
        z.coeff ⟨eSplit.symm (1, rest), a⟩ +
        z.coeff ⟨eSplit.symm (2, rest), a⟩ := by
      have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, add_assoc]
    rw [hsum3, hc1, hc2]
    have h3 : ∀ v : k, v + v + v = 0 := fun v => by
      have : v + v + v = ((3 : ℕ) : k) * v := by push_cast; ring
      rw [this, CharP.cast_eq_zero k 3, zero_mul]
    exact h3 _

/-- Every central idempotent of `k[DVec ⋊ H]` (with injective `code`) is `0` or `1`. -/
lemma central_idempotent_eq_zero_or_one {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hcode : Function.Injective code)
    {e : MonoidAlgebra k (SemiG H code)} (he : IsCentralIdempotent e) :
    e = 0 ∨ e = 1 := by
  have hproj := projH_central_eq_smul_one code hcode he.2
  set c : k := (projH k code e).coeff 1
  have hcc : c * c = c := by
    have hm := congrArg (projH k code) he.1
    rw [map_mul, hproj] at hm
    have h1 : (c • (1 : MonoidAlgebra k H)) * (c • (1 : MonoidAlgebra k H)) =
        (c * c) • (1 : MonoidAlgebra k H) := by
      rw [smul_mul_smul_comm, mul_one]
    rw [h1] at hm
    have hcoeff := congrArg (fun f : MonoidAlgebra k H => f.coeff 1) hm
    simpa [MonoidAlgebra.one_def] using hcoeff
  have hc01 : c = 0 ∨ c = 1 := by
    have hfac : c * (c - 1) = 0 := by linear_combination hcc
    rcases mul_eq_zero.mp hfac with h | h
    · left; exact h
    · right; exact sub_eq_zero.mp h
  rcases hc01 with hc0 | hc1
  · left
    have h0 : projH k code e = 0 := by rw [hproj, hc0, zero_smul]
    have hpow : e ^ 33 = 0 := ker_projH_pow_33 code h0
    have hidem : ∀ n : ℕ, 1 ≤ n → e ^ n = e := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m' => rw [pow_succ, ih (by omega), he.1]
    rw [hidem 33 (by omega)] at hpow
    exact hpow
  · right
    have h0 : projH k code (1 - e) = 0 := by rw [map_sub, map_one, hproj, hc1, one_smul, sub_self]
    have hpow : (1 - e) ^ 33 = 0 := ker_projH_pow_33 code h0
    have hsq : (1 - e) * (1 - e) = 1 - e := by
      calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
        _ = 1 - e := by rw [he.1]; abel
    have hidem : ∀ n : ℕ, 1 ≤ n → (1 - e) ^ n = 1 - e := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m' => rw [pow_succ, ih (by omega), hsq]
    rw [hidem 33 (by omega)] at hpow
    exact (sub_eq_zero.mp hpow).symm

/-- `1` is a block idempotent of `k[DVec ⋊ H]`, and the unique one. -/
lemma isBlockIdempotent_one_semiG {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hcode : Function.Injective code) :
    IsBlockIdempotent (1 : MonoidAlgebra k (SemiG H code)) := by
  refine ⟨⟨mul_one 1, fun x => by simp⟩, one_ne_zero, ?_⟩
  intro e₁ e₂ he₁ he₂ _ hsum
  rcases central_idempotent_eq_zero_or_one code hcode he₁ with rfl | rfl
  · left; rfl
  · right
    have : 1 + e₂ = 1 + 0 := by simpa using hsum
    exact add_left_cancel this

/-- Transport `IsCentralIdempotent` along a ring equivalence. -/
lemma isCentralIdempotent_map_ringEquiv {k G₁ G₂ : Type} [Field k] [Group G₁] [Group G₂]
    (e : MonoidAlgebra k G₁ ≃+* MonoidAlgebra k G₂) {b : MonoidAlgebra k G₁} :
    IsCentralIdempotent (e b) ↔ IsCentralIdempotent b := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨e.injective (by rw [map_mul, h1]), fun x => e.injective (by rw [map_mul, map_mul, h2])⟩
  · intro ⟨h1, h2⟩
    refine ⟨by rw [← map_mul, h1], fun y => ?_⟩
    have := congrArg e (h2 (e.symm y))
    simpa [map_mul, e.apply_symm_apply] using this

/-- Transport `IsBlockIdempotent` along a ring equivalence. -/
lemma isBlockIdempotent_map_ringEquiv {k G₁ G₂ : Type} [Field k] [Group G₁] [Group G₂]
    (e : MonoidAlgebra k G₁ ≃+* MonoidAlgebra k G₂) {b : MonoidAlgebra k G₁} :
    IsBlockIdempotent (e b) ↔ IsBlockIdempotent b := by
  constructor
  · intro ⟨hc, hne, hprim⟩
    refine ⟨(isCentralIdempotent_map_ringEquiv e).mp hc, fun h0 => hne (by rw [h0, map_zero]), ?_⟩
    intro e₁ e₂ h1 h2 hmul hsum
    rcases hprim (e e₁) (e e₂)
        ((isCentralIdempotent_map_ringEquiv e).mpr h1)
        ((isCentralIdempotent_map_ringEquiv e).mpr h2)
        (by rw [← map_mul, hmul, map_zero])
        (by rw [← map_add, hsum]) with h | h
    · left; exact e.injective (by rw [h, map_zero])
    · right; exact e.injective (by rw [h, map_zero])
  · intro ⟨hc, hne, hprim⟩
    refine ⟨(isCentralIdempotent_map_ringEquiv e).mpr hc, fun h0 => hne (e.injective (by rw [h0, map_zero])), ?_⟩
    intro e₁ e₂ h1 h2 hmul hsum
    have h1' : IsCentralIdempotent (e.symm e₁) := by
      rw [← isCentralIdempotent_map_ringEquiv e, e.apply_symm_apply]; exact h1
    have h2' : IsCentralIdempotent (e.symm e₂) := by
      rw [← isCentralIdempotent_map_ringEquiv e, e.apply_symm_apply]; exact h2
    rcases hprim (e.symm e₁) (e.symm e₂) h1' h2'
        (by rw [← map_mul, hmul, map_zero])
        (by rw [← map_add, hsum, e.symm_apply_apply]) with h | h
    · left; exact e.symm.injective (by rw [h, map_zero])
    · right; exact e.symm.injective (by rw [h, map_zero])

/-- Ring equivalence `MonoidAlgebra k G₁ ≃+* MonoidAlgebra k G₂` from `G₁ ≃* G₂`. -/
noncomputable def monoidAlgebraRingEquiv {k G₁ G₂ : Type} [Field k] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : MonoidAlgebra k G₁ ≃+* MonoidAlgebra k G₂ where
  toFun := MonoidAlgebra.mapDomainRingHom k e.toMonoidHom
  invFun := MonoidAlgebra.mapDomainRingHom k e.symm.toMonoidHom
  left_inv a := by
    have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id _ := by ext x; simp
    change ((MonoidAlgebra.mapDomainRingHom k e.symm.toMonoidHom).comp
      (MonoidAlgebra.mapDomainRingHom k e.toMonoidHom)) a = a
    rw [← MonoidAlgebra.mapDomainRingHom_comp, h, MonoidAlgebra.mapDomainRingHom_id]; rfl
  right_inv a := by
    have h : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ := by ext x; simp
    change ((MonoidAlgebra.mapDomainRingHom k e.toMonoidHom).comp
      (MonoidAlgebra.mapDomainRingHom k e.symm.toMonoidHom)) a = a
    rw [← MonoidAlgebra.mapDomainRingHom_comp, h, MonoidAlgebra.mapDomainRingHom_id]; rfl
  map_mul' := (MonoidAlgebra.mapDomainRingHom k e.toMonoidHom).map_mul
  map_add' := (MonoidAlgebra.mapDomainRingHom k e.toMonoidHom).map_add

lemma brauerProj_one {k G : Type} [Field k] [Group G] (P : Subgroup G) :
    brauerProj P (1 : MonoidAlgebra k G) = 1 := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro x
  have hl : (brauerProj P (1 : MonoidAlgebra k G)).coeff x = (1 : MonoidAlgebra k G).coeff x.1 :=
    Finsupp.comapDomain_apply _ (1 : MonoidAlgebra k G).coeff _ x
  rw [hl]
  by_cases hx : x = 1
  · subst hx; simp [MonoidAlgebra.one_def]
  · have hval : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
    simp [MonoidAlgebra.one_def, hx, hval]

lemma eq_one_of_brauerProj_eq_one {k G : Type} [Field k] [Group G]
    (P : Subgroup G) {e : MonoidAlgebra k G}
    (hsupp : ∀ x ∈ e.coeff.support, x ∈ Subgroup.centralizer (P : Set G))
    (hbr : brauerProj P e = 1) : e = 1 := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro x
  by_cases hx : x ∈ Subgroup.centralizer (P : Set G)
  · have h := congrArg (fun f : MonoidAlgebra k (Subgroup.centralizer (P : Set G)) => f.coeff ⟨x, hx⟩) hbr
    have hl : (brauerProj P e).coeff ⟨x, hx⟩ = e.coeff x :=
      Finsupp.comapDomain_apply _ e.coeff _ (⟨x, hx⟩ : Subgroup.centralizer (P : Set G))
    rw [hl] at h
    rw [h]
    by_cases hx1 : x = 1
    · subst hx1
      have h1 : (⟨1, hx⟩ : Subgroup.centralizer (P : Set G)) = 1 := rfl
      rw [h1]
      simp [MonoidAlgebra.one_def]
    · have hsub : (⟨x, hx⟩ : Subgroup.centralizer (P : Set G)) ≠ 1 := fun hc =>
        hx1 (congrArg Subtype.val hc)
      simp [MonoidAlgebra.one_def, hx1, hsub]
  · have h0 : e.coeff x = 0 := by
      by_contra hne
      exact hx (hsupp x (Finsupp.mem_support_iff.mpr hne))
    have hx1 : x ≠ 1 := fun h1 => hx (h1 ▸ (Subgroup.centralizer (P : Set G)).one_mem)
    rw [h0]
    simp [MonoidAlgebra.one_def, hx1]

/-- For `SemiG H code`, every Brauer pair `(P, e)` has `P ≤ normalD` and `e = 1`. -/
lemma isBrauerPair_semiG_iff {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    (P : Subgroup (SemiG H code)) (e : MonoidAlgebra k (SemiG H code)) :
    IsBrauerPair 3 P e ↔ P ≤ normalD H code ∧ e = 1 := by
  let _ : Fintype (centralizerH code P) := Fintype.ofFinite _
  constructor
  · intro ⟨hP, hsupp, hblk⟩
    have hPle : P ≤ normalD H code := pSubgroup_le_normalD code hH2 hP
    refine ⟨hPle, ?_⟩
    let eqG := centralizerEquivSemiG code hPle
    let eqR := monoidAlgebraRingEquiv (k := k) eqG
    have hcode' : Function.Injective (code.comp (centralizerH code P).subtype) :=
      hcode.comp Subtype.val_injective
    have hblk' : IsBlockIdempotent (eqR (brauerProj P e)) :=
      (isBlockIdempotent_map_ringEquiv eqR).mpr hblk
    rcases central_idempotent_eq_zero_or_one _ hcode' hblk'.1 with h0 | h1
    · exact absurd h0 hblk'.2.1
    · have hbr1 : brauerProj P e = 1 := eqR.injective (by rw [h1, map_one])
      exact eq_one_of_brauerProj_eq_one P hsupp hbr1
  · rintro ⟨hPle, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      obtain ⟨m, hm⟩ := isPGroup_normalD H code ⟨x.1, hPle x.2⟩
      refine ⟨m, Subtype.ext ?_⟩
      have hm' := congrArg Subtype.val hm
      simpa using hm'
    · intro x hx
      have hx1 : x = 1 := by
        by_contra hne
        have : (1 : MonoidAlgebra k (SemiG H code)).coeff x = 0 := by
          simp [MonoidAlgebra.one_def, hne]
        exact (Finsupp.mem_support_iff.mp hx) this
      rw [hx1]
      exact (Subgroup.centralizer (P : Set (SemiG H code))).one_mem
    · rw [brauerProj_one]
      let eqG := centralizerEquivSemiG code hPle
      let eqR := monoidAlgebraRingEquiv (k := k) eqG
      have hcode' : Function.Injective (code.comp (centralizerH code P).subtype) :=
        hcode.comp Subtype.val_injective
      rw [← isBlockIdempotent_map_ringEquiv eqR, map_one]
      exact isBlockIdempotent_one_semiG _ hcode'

lemma conjAlg_one {k G : Type} [Field k] [Group G] (g : G) :
    conjAlg g (1 : MonoidAlgebra k G) = 1 :=
  map_one (MonoidAlgebra.mapDomainRingHom k (MulAut.conj g).toMonoidHom)

lemma brauerPairLe_one_of_le {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    {Q P : Subgroup (SemiG H code)} (hQP : Q ≤ P) (hPD : P ≤ normalD H code) :
    BrauerPairLe 3 k (SemiG H code) (Q, 1) (P, 1) := by
  apply Relation.ReflTransGen.single
  refine ⟨(isBrauerPair_semiG_iff code hH2 hcode Q 1).mpr ⟨hQP.trans hPD, rfl⟩,
    (isBrauerPair_semiG_iff code hH2 hcode P 1).mpr ⟨hPD, rfl⟩, hQP, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, conjAlg_one x⟩
    obtain ⟨dx, hdx⟩ := hPD hx
    ext y
    simp only [conjSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨dz, hdz⟩ := (hQP.trans hPD) hz
      have hcomm : x * z * x⁻¹ = z := by
        rw [← hdx, ← hdz, ← map_mul, mul_comm dx dz, map_mul, mul_inv_cancel_right]
      rwa [hcomm]
    · intro hy
      obtain ⟨dy, hdy⟩ := (hQP.trans hPD) hy
      refine ⟨y, hy, ?_⟩
      rw [← hdx, ← hdy, ← map_mul, mul_comm dx dy, map_mul, mul_inv_cancel_right]
  · simp [brauerProj_one]

lemma brauerPairLe_fst_le {p : ℕ} {k G : Type} [Field k] [Group G]
    {q r : Subgroup G × MonoidAlgebra k G} (h : BrauerPairLe p k G q r) :
    q.1 ≤ r.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.2.2.1

lemma brauerPairLe_snd_eq_one {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    {Q : Subgroup (SemiG H code)} {f : MonoidAlgebra k (SemiG H code)}
    (h : BrauerPairLe 3 k (SemiG H code) (Q, f) (normalD H code, 1)) :
    f = 1 := by
  have hgen : ∀ q r : Subgroup (SemiG H code) × MonoidAlgebra k (SemiG H code),
      BrauerPairLe 3 k (SemiG H code) q r → r.2 = 1 → q.2 = 1 := by
    intro q r hle hr
    induction hle using Relation.ReflTransGen.head_induction_on with
    | refl => exact hr
    | head hstep _ _ =>
      exact ((isBrauerPair_semiG_iff code hH2 hcode _ _).mp hstep.1).2
  exact hgen (Q, f) (normalD H code, 1) h rfl

/-- `(normalD H code, 1)` is a maximal `(SemiG H code, 1)`-Brauer pair. -/
lemma isMaximalBlockBrauerPair_normalD {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code) :
    IsMaximalBlockBrauerPair 3 (1 : MonoidAlgebra k (SemiG H code)) (normalD H code) 1 := by
  refine ⟨⟨(isBrauerPair_semiG_iff code hH2 hcode _ 1).mpr ⟨le_rfl, rfl⟩,
    brauerPairLe_one_of_le code hH2 hcode bot_le le_rfl⟩, ?_⟩
  intro P e ⟨hBP, _⟩ hle
  have h1 := (isBrauerPair_semiG_iff code hH2 hcode P e).mp hBP
  have h2 := brauerPairLe_fst_le hle
  exact ⟨le_antisymm h1.1 h2, h1.2⟩

/-- Every subpair block `subpairBlock 3 (normalD H code) 1 P` equals `1`. -/
lemma subpairBlock_normalD_eq_one {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    (P : Subgroup (normalD H code)) :
    subpairBlock 3 (k := k) (normalD H code) 1 P = 1 := by
  unfold subpairBlock
  have hex : ∃ e : MonoidAlgebra k (SemiG H code),
      BrauerPairLe 3 k (SemiG H code) (P.map (normalD H code).subtype, e) (normalD H code, 1) :=
    ⟨1, brauerPairLe_one_of_le code hH2 hcode (Subgroup.map_subtype_le P) le_rfl⟩
  rw [dif_pos hex]
  exact brauerPairLe_snd_eq_one code hH2 hcode (Classical.choose_spec hex)

/-! ### Part 4: Classification of PIMs of `k[DVec ⋊ A]` and triviality of `conjPIMClass` -/

/-- `ZMod 2`-vector space structure on `Additive A` for an elementary abelian 2-group `A`. -/
abbrev zmod2Module (A : Type) [CommGroup A] (hA2 : ∀ a : A, a * a = 1) :
    Module (ZMod 2) (Additive A) :=
  let sm : ZMod 2 → Additive A → Additive A := fun c x => if c = 0 then 0 else x
  let h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let h10 : (1 : ZMod 2) ≠ 0 := by decide
  let h11 : (1 : ZMod 2) + 1 = 0 := by decide
  { smul := sm
    one_smul := fun x => by
      change sm 1 x = x
      simp [sm, h10]
    mul_smul := fun c₁ c₂ x => by
      change sm (c₁ * c₂) x = sm c₁ (sm c₂ x)
      rcases h01 c₁ with rfl | rfl <;> rcases h01 c₂ with rfl | rfl <;>
        simp [sm, h10]
    smul_zero := fun c => by
      change sm c 0 = 0
      dsimp only [sm]; split_ifs <;> rfl
    smul_add := fun c x y => by
      change sm c (x + y) = sm c x + sm c y
      dsimp only [sm]; split_ifs <;> simp
    add_smul := fun c₁ c₂ x => by
      change sm (c₁ + c₂) x = sm c₁ x + sm c₂ x
      have hxx : x + x = 0 := hA2 (Additive.toMul x)
      rcases h01 c₁ with rfl | rfl <;> rcases h01 c₂ with rfl | rfl
      · simp [sm]
      · simp [sm, h10]
      · simp [sm, h10]
      · simp [sm, h10, h11, hxx]
    zero_smul := fun x => by
      change sm 0 x = 0
      simp [sm] }

/-- The sign unit `±1` in `Units k` from `ZMod 2`. -/
def signUnit (k : Type) [Field k] (z : ZMod 2) : Units k :=
  if z = 0 then 1 else ⟨-1, -1, by ring, by ring⟩

lemma signUnit_zero (k : Type) [Field k] : signUnit k 0 = 1 := rfl
lemma signUnit_one_val (k : Type) [Field k] : ((signUnit k 1 : Units k) : k) = -1 := by
  unfold signUnit
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

lemma signUnit_add (k : Type) [Field k] (a b : ZMod 2) :
    signUnit k (a + b) = signUnit k a * signUnit k b := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · simp [signUnit]
  · simp [signUnit, h10]
  · simp [signUnit, h10]
  · apply Units.ext
    simp [signUnit, h10, h11]

lemma two_ne_zero_char3 (k : Type) [Field k] [CharP k 3] : ((2 : ℕ) : k) ≠ 0 := by
  intro h
  have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp h
  omega

lemma neg_one_ne_one_char3 (k : Type) [Field k] [CharP k 3] : (-1 : k) ≠ 1 := by
  intro h
  apply two_ne_zero_char3 k
  have h2 : ((2 : ℕ) : k) = 1 + 1 := by norm_num
  rw [h2]
  linear_combination -h

lemma char_val_eq_one_or_neg_one {k A : Type} [Field k] [Group A]
    (hA2 : ∀ a : A, a * a = 1) (χ : A →* Units k) (a : A) :
    ((χ a : Units k) : k) = 1 ∨ ((χ a : Units k) : k) = -1 := by
  have hsq : ((χ a : Units k) : k) * ((χ a : Units k) : k) = 1 := by
    have hm : χ a * χ a = 1 := by rw [← map_mul, hA2, map_one]
    have := congrArg (fun u : Units k => (u : k)) hm
    simpa using this
  have hfac : (((χ a : Units k) : k) - 1) * (((χ a : Units k) : k) + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h

/-- For an elementary abelian 2-group `A` and field `k` of char 3:
`Fintype.card (A →* Units k) = Fintype.card A`, `Fintype.card A` is a power of `2`,
and characters separate points from `1`. -/
lemma elem_ab2_char_props {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1) :
    (∃ m : ℕ, Fintype.card A = 2 ^ m) ∧
    (∃ _ : (A →* Units k) ≃ A, True) ∧
    (∀ a : A, a ≠ 1 → ∃ χ : A →* Units k, ((χ a : Units k) : k) = -1) := by
  classical
  let _ : Module (ZMod 2) (Additive A) := zmod2Module A hA2
  let b := Module.Basis.ofVectorSpace (ZMod 2) (Additive A)
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive A)
  have _ : Finite ι := Finite.of_injective b b.injective
  let _ : Fintype ι := Fintype.ofFinite ι
  let eV : Additive A ≃ₗ[ZMod 2] (ι → ZMod 2) := b.equivFun
  have hcard : Fintype.card A = 2 ^ Fintype.card ι := by
    have h1 : Fintype.card A = Fintype.card (Additive A) := Fintype.card_congr Additive.ofMul
    rw [h1, Fintype.card_congr eV.toEquiv, Fintype.card_fun, ZMod.card]
  -- Equivalence `(A →* Units k) ≃ (ι → ZMod 2)`
  let eChar : (A →* Units k) ≃ (ι → ZMod 2) :=
    { toFun := fun χ i => if ((χ (Additive.toMul (b i)) : Units k) : k) = 1 then 0 else 1
      invFun := fun f =>
        { toFun := fun a => signUnit k (∑ i : ι, f i * eV (Additive.ofMul a) i)
          map_one' := by
            have h0 : eV (Additive.ofMul (1 : A)) = 0 := map_zero eV
            simp [signUnit_zero]
          map_mul' := fun x y => by
            have hadd : eV (Additive.ofMul (x * y)) =
                eV (Additive.ofMul x) + eV (Additive.ofMul y) := map_add eV _ _
            simp only [hadd, Pi.add_apply, mul_add, Finset.sum_add_distrib, signUnit_add] }
      left_inv := fun χ => by
        ext a
        have ha : Additive.ofMul a = ∑ i : ι, eV (Additive.ofMul a) i • b i :=
          (b.sum_repr (Additive.ofMul a)).symm
        have hmul_prod : a = ∏ i : ι, if eV (Additive.ofMul a) i = 0 then (1 : A) else Additive.toMul (b i) := by
          apply Additive.ofMul.injective
          rw [ofMul_prod]
          convert ha using 1
          apply Finset.sum_congr rfl
          intro i _
          by_cases h0 : eV (Additive.ofMul a) i = 0
          · simp [h0]
          · have h1 : eV (Additive.ofMul a) i = 1 := by
              have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
              exact this _ h0
            simp [h1]
        conv_rhs => rw [hmul_prod]
        rw [map_prod]
        have hprod : (∑ i : ι,
            (if ((χ (Additive.toMul (b i)) : Units k) : k) = 1 then (0 : ZMod 2) else 1) *
              eV (Additive.ofMul a) i) =
            ∑ i : ι,
              (if eV (Additive.ofMul a) i = 0 then (0 : ZMod 2)
               else if ((χ (Additive.toMul (b i)) : Units k) : k) = 1 then 0 else 1) := by
          apply Finset.sum_congr rfl; intro i _
          by_cases h0 : eV (Additive.ofMul a) i = 0
          · simp [h0]
          · have h1 : eV (Additive.ofMul a) i = 1 := by
              have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
              exact this _ h0
            simp [h1]
        have hsign_sum : ∀ (s : Finset ι) (g : ι → ZMod 2),
            signUnit k (∑ i ∈ s, g i) = ∏ i ∈ s, signUnit k (g i) := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp [signUnit_zero]
          | @insert x s' hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, signUnit_add, ih]
        apply congrArg (fun u : Units k => (u : k))
        change signUnit k (∑ i : ι,
          (if ((χ (Additive.toMul (b i)) : Units k) : k) = 1 then (0 : ZMod 2) else 1) *
            eV (Additive.ofMul a) i) = _
        rw [hprod, hsign_sum]
        apply Finset.prod_congr rfl
        intro i _
        apply Units.ext
        by_cases h0 : eV (Additive.ofMul a) i = 0
        · simp [h0, signUnit_zero]
        · simp only [h0, ↓reduceIte]
          rcases char_val_eq_one_or_neg_one hA2 χ (Additive.toMul (b i)) with h1 | hm1
          · simp [h1, signUnit_zero]
          · rw [hm1, if_neg (neg_one_ne_one_char3 k), signUnit_one_val]
      right_inv := fun f => by
        ext i
        have heb : eV (b i) = Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) := by
          ext j
          change (b.repr (b i)) j = Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) j
          rw [b.repr_self, Finsupp.single_apply, Pi.single_apply]
          split_ifs with h1 h2 <;> simp_all
        have hsum : (∑ j : ι, f j * eV (Additive.ofMul (Additive.toMul (b i))) j) = f i := by
          change (∑ j : ι, f j * eV (b i) j) = f i
          rw [heb]
          rw [Finset.sum_eq_single i]
          · simp [Pi.single_eq_same]
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        change (if ((signUnit k (∑ j : ι, f j * eV (Additive.ofMul (Additive.toMul (b i))) j) : Units k) : k) = 1
            then (0 : ZMod 2) else 1) = f i
        rw [hsum]
        by_cases hf : f i = 0
        · simp [hf, signUnit_zero]
        · have hf1 : f i = 1 := by
            have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
            exact this _ hf
          simp [hf1, signUnit_one_val, neg_one_ne_one_char3 k] }
  refine ⟨⟨Fintype.card ι, hcard⟩, ⟨eChar.trans (eV.toEquiv.symm.trans Additive.toMul), trivial⟩, ?_⟩
  intro a ha
  have hne0 : eV (Additive.ofMul a) ≠ 0 := by
    intro h0
    apply ha
    have : Additive.ofMul a = 0 := eV.injective (h0.trans (map_zero eV).symm)
    exact Additive.ofMul.injective this
  have hex : ∃ i : ι, eV (Additive.ofMul a) i ≠ 0 := by
    by_contra h; push Not at h; exact hne0 (funext h)
  rcases hex with ⟨i, hi⟩
  have hi1 : eV (Additive.ofMul a) i = 1 := by
    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact this _ hi
  refine ⟨eChar.symm (Pi.single i 1), ?_⟩
  change ((signUnit k (∑ j : ι, Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) j *
    eV (Additive.ofMul a) j) : Units k) : k) = -1
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_eq_same, hi1, signUnit_one_val]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma card_elem_ab2_ne_zero {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1) : (Fintype.card A : k) ≠ 0 := by
  obtain ⟨⟨m, hm⟩, _, _⟩ := elem_ab2_char_props (k := k) hA2
  rw [hm, Nat.cast_pow]
  exact pow_ne_zero m (two_ne_zero_char3 k)

/-- Character evaluation ring homomorphism `k[A] →+* k`. -/
noncomputable def evalChar {k A : Type} [Field k] [Group A] (χ : A →* Units k) :
    MonoidAlgebra k A →+* k :=
  (MonoidAlgebra.lift k k A ((Units.coeHom k).comp χ)).toRingHom

lemma evalChar_single {k A : Type} [Field k] [Group A] (χ : A →* Units k) (a : A) (c : k) :
    evalChar χ (MonoidAlgebra.single a c) = c * ((χ a : Units k) : k) := by
  unfold evalChar
  change (MonoidAlgebra.lift k k A ((Units.coeHom k).comp χ)) (MonoidAlgebra.single a c) = _
  rw [MonoidAlgebra.lift_single]
  simp

lemma evalChar_smul {k A : Type} [Field k] [Group A] (χ : A →* Units k) (c : k)
    (r : MonoidAlgebra k A) :
    evalChar χ (c • r) = c * evalChar χ r := by
  unfold evalChar
  exact map_smul (MonoidAlgebra.lift k k A ((Units.coeHom k).comp χ)) c r

/-- Primitive idempotent `eBar χ` of `k[A]` for an elementary abelian 2-group `A`. -/
noncomputable def eBar {k A : Type} [Field k] [Group A] [Fintype A] (χ : A →* Units k) :
    MonoidAlgebra k A :=
  ((Fintype.card A : k)⁻¹) • ∑ a : A, MonoidAlgebra.single a ((χ a : Units k) : k)

lemma single_mul_eBar {k A : Type} [Field k] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1) (χ : A →* Units k) (b : A) :
    MonoidAlgebra.single b (1 : k) * eBar χ = ((χ b : Units k) : k) • eBar χ := by
  unfold eBar
  rw [mul_smul_comm, smul_comm]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  have hreidx := Equiv.sum_comp (Equiv.mulLeft b)
    (fun c : A => MonoidAlgebra.single c (((χ b : Units k) : k) * ((χ c : Units k) : k)))
  have hterm : ∀ a : A,
      MonoidAlgebra.single (b * a) ((χ a : Units k) : k) =
      MonoidAlgebra.single (b * a) (((χ b : Units k) : k) * ((χ (b * a) : Units k) : k)) := by
    intro a
    congr 1
    rw [map_mul, Units.val_mul, ← mul_assoc]
    have hbb : ((χ b : Units k) : k) * ((χ b : Units k) : k) = 1 := by
      have : χ b * χ b = 1 := by rw [← map_mul, hA2, map_one]
      simpa using congrArg (fun u : Units k => (u : k)) this
    rw [hbb, one_mul]
  simp_rw [hterm]
  rw [show (∑ a : A, MonoidAlgebra.single (b * a) (((χ b : Units k) : k) * ((χ (b * a) : Units k) : k))) =
      ∑ c : A, MonoidAlgebra.single c (((χ b : Units k) : k) * ((χ c : Units k) : k)) from hreidx]
  apply Finset.sum_congr rfl
  intro c _
  rw [MonoidAlgebra.smul_single, smul_eq_mul]

lemma mul_eBar_eq_evalChar {k A : Type} [Field k] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1) (χ : A →* Units k) (r : MonoidAlgebra k A) :
    r * eBar χ = (evalChar χ r) • eBar χ := by
  induction r using MonoidAlgebra.induction_on with
  | of a =>
    rw [MonoidAlgebra.of_apply, single_mul_eBar hA2 χ a, evalChar_single, one_mul]
  | add p q hp hq =>
    rw [add_mul, hp, hq, map_add, add_smul]
  | smul c p hp =>
    rw [smul_mul_assoc, hp, evalChar_smul, mul_smul]

lemma evalChar_eBar_self {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1) (χ : A →* Units k) :
    evalChar χ (eBar χ) = 1 := by
  unfold eBar
  rw [evalChar_smul, map_sum]
  have hsq : ∀ a : A, evalChar χ (MonoidAlgebra.single a ((χ a : Units k) : k)) = 1 := by
    intro a
    rw [evalChar_single]
    have : χ a * χ a = 1 := by rw [← map_mul, hA2, map_one]
    simpa using congrArg (fun u : Units k => (u : k)) this
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (card_elem_ab2_ne_zero (k := k) hA2)

lemma evalChar_eBar_of_ne {k A : Type} [Field k] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1)
    {χ₁ χ₂ : A →* Units k} (hne : χ₁ ≠ χ₂) :
    evalChar χ₁ (eBar χ₂) = 0 := by
  unfold eBar
  rw [evalChar_smul, map_sum]
  simp_rw [evalChar_single]
  have hex : ∃ b : A, ((χ₁ b : Units k) : k) * ((χ₂ b : Units k) : k) ≠ 1 := by
    by_contra h
    push Not at h
    apply hne
    ext b
    have h1 := h b
    have h2 : ((χ₂ b : Units k) : k) * ((χ₂ b : Units k) : k) = 1 := by
      have : χ₂ b * χ₂ b = 1 := by rw [← map_mul, hA2, map_one]
      simpa using congrArg (fun u : Units k => (u : k)) this
    have hmul : (((χ₁ b : Units k) : k) - ((χ₂ b : Units k) : k)) * ((χ₂ b : Units k) : k) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hmul with hd | hz
    · exact sub_eq_zero.mp hd
    · exact absurd hz (χ₂ b).ne_zero
  rcases hex with ⟨b, hb⟩
  set S : k := ∑ a : A, ((χ₂ a : Units k) : k) * ((χ₁ a : Units k) : k)
  have hS : (((χ₁ b : Units k) : k) * ((χ₂ b : Units k) : k)) * S = S := by
    simp only [S, Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft b)]
    apply Finset.sum_congr rfl
    intro a _
    change (((χ₁ b : Units k) : k) * ((χ₂ b : Units k) : k)) *
        (((χ₂ a : Units k) : k) * ((χ₁ a : Units k) : k)) =
      ((χ₂ (b * a) : Units k) : k) * ((χ₁ (b * a) : Units k) : k)
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    ring
  have hS0 : S = 0 := by
    have hfac : (((χ₁ b : Units k) : k) * ((χ₂ b : Units k) : k) - 1) * S = 0 := by
      linear_combination hS
    rcases mul_eq_zero.mp hfac with hc | hs
    · exact absurd (sub_eq_zero.mp hc) hb
    · exact hs
  rw [hS0, mul_zero]

lemma eBar_mul_self {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1) (χ : A →* Units k) :
    eBar χ * eBar χ = eBar χ := by
  rw [mul_eBar_eq_evalChar hA2, evalChar_eBar_self hA2, one_smul]

lemma eBar_mul_of_ne {k A : Type} [Field k] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1) {χ₁ χ₂ : A →* Units k} (hne : χ₁ ≠ χ₂) :
    eBar χ₁ * eBar χ₂ = 0 := by
  rw [mul_eBar_eq_evalChar hA2, evalChar_eBar_of_ne hA2 (Ne.symm hne), zero_smul]

lemma eBar_ne_zero {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    (hA2 : ∀ a : A, a * a = 1) (χ : A →* Units k) : eBar χ ≠ 0 := by
  intro h0
  have h1 := evalChar_eBar_self hA2 χ
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

lemma sum_eBar_eq_one {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    [Fintype (A →* Units k)] (hA2 : ∀ a : A, a * a = 1) :
    ∑ χ : A →* Units k, eBar χ = 1 := by
  classical
  obtain ⟨_, ⟨eEquiv, _⟩, hsep⟩ := elem_ab2_char_props (k := k) hA2
  have hcard_eq : Fintype.card (A →* Units k) = Fintype.card A := Fintype.card_congr eEquiv
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  have hcoeff_sum : (∑ χ : A →* Units k, eBar χ).coeff a =
      ((Fintype.card A : k)⁻¹) * ∑ χ : A →* Units k, ((χ a : Units k) : k) := by
    have h1 : (∑ χ : A →* Units k, eBar χ) =
        ((Fintype.card A : k)⁻¹) • ∑ a' : A,
          MonoidAlgebra.single a' (∑ χ : A →* Units k, ((χ a' : Units k) : k)) := by
      unfold eBar
      rw [← Finset.smul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro a' _
      exact (map_sum (MonoidAlgebra.singleAddHom a') _ _).symm
    rw [h1]
    change ((Fintype.card A : k)⁻¹) *
        (∑ a' : A, MonoidAlgebra.single a' (∑ χ : A →* Units k, ((χ a' : Units k) : k))).coeff a = _
    congr 1
    have hcoeff : ∀ s : Finset A, ∀ f : A → MonoidAlgebra k A,
        (∑ x ∈ s, f x).coeff a = ∑ x ∈ s, (f x).coeff a := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s' hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg (_ + ·) ih
    rw [hcoeff, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hcoeff_sum]
  by_cases ha : a = 1
  · subst ha
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcard_eq, inv_mul_cancel₀ (card_elem_ab2_ne_zero (k := k) hA2), MonoidAlgebra.one_def]
    simp
  · obtain ⟨χ₀, hχ₀⟩ := hsep a ha
    set S : k := ∑ χ : A →* Units k, ((χ a : Units k) : k)
    have hmul : (-1 : k) * S = S := by
      simp only [S, Finset.mul_sum]
      let eMul : (A →* Units k) ≃ (A →* Units k) :=
        { toFun := fun χ => χ₀ * χ
          invFun := fun χ => χ₀⁻¹ * χ
          left_inv := fun χ => by ext x; simp
          right_inv := fun χ => by ext x; simp }
      have hreidx := Equiv.sum_comp eMul (fun χ : A →* Units k => ((χ a : Units k) : k))
      rw [← hreidx]
      apply Finset.sum_congr rfl
      intro χ _
      change (-1 : k) * ((χ a : Units k) : k) = (((χ₀ * χ) a : Units k) : k)
      rw [MonoidHom.mul_apply, Units.val_mul, hχ₀]
    have hS0 : S = 0 := by
      have h2S : ((2 : ℕ) : k) * S = 0 := by
        have h2 : ((2 : ℕ) : k) = 1 - (-1) := by norm_num
        rw [h2]; linear_combination -hmul
      exact (mul_eq_zero.mp h2S).resolve_left (two_ne_zero_char3 k)
    rw [hS0, mul_zero]
    simp [MonoidAlgebra.one_def, ha]

/-- Lifted primitive idempotent `eChar χ` in `k[DVec ⋊ A]`. -/
noncomputable def eChar {k A : Type} [Field k] [CommGroup A] [Fintype A]
    (code : A →* Multiplicative (Fin 16 → ZMod 2)) (χ : A →* Units k) :
    MonoidAlgebra k (SemiG A code) :=
  MonoidAlgebra.mapDomainRingHom k SemidirectProduct.inr (eBar χ)

lemma projH_eChar {k A : Type} [Field k] [CommGroup A] [Fintype A]
    (code : A →* Multiplicative (Fin 16 → ZMod 2)) (χ : A →* Units k) :
    projH k code (eChar code χ) = eBar χ := by
  unfold projH eChar
  rw [← RingHom.comp_apply, ← MonoidAlgebra.mapDomainRingHom_comp]
  have hcomp : (SemidirectProduct.rightHom (N := DVec) (G := A) (φ := diagAction.comp code)).comp
      SemidirectProduct.inr = MonoidHom.id A := by
    ext a; rfl
  rw [hcomp, MonoidAlgebra.mapDomainRingHom_id]
  rfl

lemma eChar_mul_self {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    (code : A →* Multiplicative (Fin 16 → ZMod 2))
    (hA2 : ∀ a : A, a * a = 1) (χ : A →* Units k) :
    eChar code χ * eChar code χ = eChar code χ := by
  unfold eChar
  rw [← map_mul, eBar_mul_self hA2]

lemma sum_eChar_eq_one {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    [Fintype (A →* Units k)] (code : A →* Multiplicative (Fin 16 → ZMod 2))
    (hA2 : ∀ a : A, a * a = 1) :
    ∑ χ : A →* Units k, eChar code χ = 1 := by
  unfold eChar
  rw [← map_sum, sum_eBar_eq_one hA2, map_one]

/-- Standard PIM `mChar code χ = R • eChar code χ` of `R = k[DVec ⋊ A]`. -/
noncomputable def mChar {k A : Type} [Field k] [CommGroup A] [Fintype A]
    (code : A →* Multiplicative (Fin 16 → ZMod 2)) (χ : A →* Units k) :
    Submodule (MonoidAlgebra k (SemiG A code)) (MonoidAlgebra k (SemiG A code)) :=
  Submodule.span (MonoidAlgebra k (SemiG A code)) {eChar code χ}

lemma isPIM_mChar {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    (code : A →* Multiplicative (Fin 16 → ZMod 2))
    (hA2 : ∀ a : A, a * a = 1) (χ : A →* Units k) :
    IsPIM (1 : MonoidAlgebra k (SemiG A code)) (mChar code χ) := by
  have he2 : eChar code χ * eChar code χ = eChar code χ := eChar_mul_self code hA2 χ
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Submodule.span (MonoidAlgebra k (SemiG A code)) {1 - eChar code χ}, ?_, ?_⟩
    · apply le_antisymm
      · exact le_trans le_top (fun x _ => Submodule.mem_span_singleton.mpr ⟨x, mul_one x⟩)
      · intro x _
        rw [Submodule.mem_sup]
        refine ⟨x * eChar code χ, Submodule.mem_span_singleton.mpr ⟨x, rfl⟩,
          x * (1 - eChar code χ), Submodule.mem_span_singleton.mpr ⟨x, rfl⟩, ?_⟩
        noncomm_ring
    · rw [eq_bot_iff]
      rintro x ⟨h1, h2⟩
      rcases Submodule.mem_span_singleton.mp h1 with ⟨r₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp h2 with ⟨r₂, hr₂⟩
      have hmul : (r₁ * eChar code χ) * eChar code χ = r₁ * eChar code χ := by
        rw [mul_assoc, he2]
      have hmul0 : (r₂ * (1 - eChar code χ)) * eChar code χ = 0 := by
        rw [mul_assoc, sub_mul, one_mul, he2, sub_self, mul_zero]
      have hxeq : r₁ • eChar code χ = r₂ * (1 - eChar code χ) := hr₂.symm
      have h0 : r₁ • eChar code χ = 0 := by
        calc r₁ • eChar code χ = (r₁ * eChar code χ) * eChar code χ := hmul.symm
          _ = (r₂ * (1 - eChar code χ)) * eChar code χ := by rw [← hxeq]; rfl
          _ = 0 := hmul0
      rw [h0]
      exact Submodule.zero_mem ⊥
  · intro hbot
    have hmem : eChar code χ ∈ mChar code χ := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot] at hmem
    have he0 : eChar code χ = 0 := hmem
    have hbar0 : eBar χ = 0 := by rw [← projH_eChar code χ, he0, map_zero]
    exact eBar_ne_zero hA2 χ hbar0
  · intro M₁ M₂ hsup hinf
    have he_mem : eChar code χ ∈ M₁ ⊔ M₂ := hsup.symm ▸ Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_sup.mp he_mem with ⟨f₁, hf₁, f₂, hf₂, hsum⟩
    have hf1_m : f₁ ∈ mChar code χ := hsup ▸ Submodule.mem_sup_left hf₁
    have hf2_m : f₂ ∈ mChar code χ := hsup ▸ Submodule.mem_sup_right hf₂
    rcases Submodule.mem_span_singleton.mp hf1_m with ⟨r₁, hr₁⟩
    rcases Submodule.mem_span_singleton.mp hf2_m with ⟨r₂, hr₂⟩
    have hf1e : f₁ * eChar code χ = f₁ := by
      rw [← hr₁]; change (r₁ * eChar code χ) * eChar code χ = r₁ * eChar code χ; rw [mul_assoc, he2]
    have hf2e : f₂ * eChar code χ = f₂ := by
      rw [← hr₂]; change (r₂ * eChar code χ) * eChar code χ = r₂ * eChar code χ; rw [mul_assoc, he2]
    have hf1_sq : f₁ * f₁ = f₁ := by
      have hdiff : f₁ - f₁ * f₁ = f₁ * f₂ := by
        calc f₁ - f₁ * f₁ = f₁ * eChar code χ - f₁ * f₁ := by rw [hf1e]
          _ = f₁ * (f₁ + f₂) - f₁ * f₁ := by rw [← hsum]
          _ = f₁ * f₂ := by noncomm_ring
      have hmem1 : f₁ - f₁ * f₁ ∈ M₁ := M₁.sub_mem hf₁ (M₁.smul_mem f₁ hf₁)
      have hmem2 : f₁ * f₂ ∈ M₂ := M₂.smul_mem f₁ hf₂
      have h0 : f₁ - f₁ * f₁ = 0 := by
        have : f₁ - f₁ * f₁ ∈ M₁ ⊓ M₂ := ⟨hmem1, hdiff.symm ▸ hmem2⟩
        rw [hinf] at this; exact this
      exact (sub_eq_zero.mp h0).symm
    have hf2_sq : f₂ * f₂ = f₂ := by
      have hdiff : f₂ - f₂ * f₂ = f₂ * f₁ := by
        calc f₂ - f₂ * f₂ = f₂ * eChar code χ - f₂ * f₂ := by rw [hf2e]
          _ = f₂ * (f₁ + f₂) - f₂ * f₂ := by rw [← hsum]
          _ = f₂ * f₁ := by noncomm_ring
      have hmem2 : f₂ - f₂ * f₂ ∈ M₂ := M₂.sub_mem hf₂ (M₂.smul_mem f₂ hf₂)
      have hmem1 : f₂ * f₁ ∈ M₁ := M₁.smul_mem f₂ hf₁
      have h0 : f₂ - f₂ * f₂ = 0 := by
        have : f₂ - f₂ * f₂ ∈ M₁ ⊓ M₂ := ⟨hdiff.symm ▸ hmem1, hmem2⟩
        rw [hinf] at this; exact this
      exact (sub_eq_zero.mp h0).symm
    let c₁ : k := evalChar χ (projH k code r₁)
    let c₂ : k := evalChar χ (projH k code r₂)
    have hp1 : projH k code f₁ = c₁ • eBar χ := by
      rw [← hr₁]; change projH k code (r₁ * eChar code χ) = c₁ • eBar χ
      rw [map_mul, projH_eChar, mul_eBar_eq_evalChar hA2]
    have hp2 : projH k code f₂ = c₂ • eBar χ := by
      rw [← hr₂]; change projH k code (r₂ * eChar code χ) = c₂ • eBar χ
      rw [map_mul, projH_eChar, mul_eBar_eq_evalChar hA2]
    have hc1_sq : c₁ * c₁ = c₁ := by
      have h := congrArg (fun x => evalChar χ (projH k code x)) hf1_sq
      rw [map_mul, map_mul, hp1, evalChar_smul, evalChar_eBar_self hA2, mul_one] at h
      exact h
    have hc_sum : c₁ + c₂ = 1 := by
      have h := congrArg (fun x => evalChar χ (projH k code x)) hsum
      rw [map_add, map_add, hp1, hp2, projH_eChar, evalChar_smul, evalChar_smul,
        evalChar_eBar_self hA2, mul_one, mul_one] at h
      exact h
    have hc01 : c₁ = 0 ∨ c₂ = 0 := by
      have hfac : c₁ * (c₁ - 1) = 0 := by linear_combination hc1_sq
      rcases mul_eq_zero.mp hfac with h0 | h1
      · left; exact h0
      · right; linear_combination hc_sum - sub_eq_zero.mp h1
    rcases hc01 with hc0 | hc0
    · left
      have hp0 : projH k code f₁ = 0 := by rw [hp1, hc0, zero_smul]
      have hf1_0 : f₁ = 0 := by
        have hpow := ker_projH_pow_33 code hp0
        have hidem : ∀ n : ℕ, 1 ≤ n → f₁ ^ n = f₁ := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            cases m with
            | zero => simp
            | succ m' => rw [pow_succ, ih (by omega), hf1_sq]
        rw [hidem 33 (by omega)] at hpow
        exact hpow
      rw [eq_bot_iff]
      intro m hm
      have hm_m : m ∈ mChar code χ := hsup ▸ Submodule.mem_sup_left hm
      rcases Submodule.mem_span_singleton.mp hm_m with ⟨r, hr⟩
      have hme : m * eChar code χ = m := by
        rw [← hr]; change (r * eChar code χ) * eChar code χ = r * eChar code χ; rw [mul_assoc, he2]
      have hm2 : m ∈ M₂ := by
        rw [← hme, ← hsum, hf1_0, zero_add]
        exact M₂.smul_mem m hf₂
      have hbot_m : m ∈ M₁ ⊓ M₂ := ⟨hm, hm2⟩
      rw [hinf] at hbot_m
      exact hbot_m
    · right
      have hp0 : projH k code f₂ = 0 := by rw [hp2, hc0, zero_smul]
      have hf2_0 : f₂ = 0 := by
        have hpow := ker_projH_pow_33 code hp0
        have hidem : ∀ n : ℕ, 1 ≤ n → f₂ ^ n = f₂ := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            cases m with
            | zero => simp
            | succ m' => rw [pow_succ, ih (by omega), hf2_sq]
        rw [hidem 33 (by omega)] at hpow
        exact hpow
      rw [eq_bot_iff]
      intro m hm
      have hm_m : m ∈ mChar code χ := hsup ▸ Submodule.mem_sup_right hm
      rcases Submodule.mem_span_singleton.mp hm_m with ⟨r, hr⟩
      have hme : m * eChar code χ = m := by
        rw [← hr]; change (r * eChar code χ) * eChar code χ = r * eChar code χ; rw [mul_assoc, he2]
      have hm1 : m ∈ M₁ := by
        rw [← hme, ← hsum, hf2_0, add_zero]
        exact M₁.smul_mem m hf₁
      have hbot_m : m ∈ M₁ ⊓ M₂ := ⟨hm1, hm⟩
      rw [hinf] at hbot_m
      exact hbot_m

lemma mChar_iso_iff {k A : Type} [Field k] [CharP k 3] [CommGroup A] [Fintype A]
    (code : A →* Multiplicative (Fin 16 → ZMod 2))
    (hA2 : ∀ a : A, a * a = 1) (χ₁ χ₂ : A →* Units k) :
    Nonempty (mChar code χ₁ ≃ₗ[MonoidAlgebra k (SemiG A code)] mChar code χ₂) ↔ χ₁ = χ₂ := by
  constructor
  · rintro ⟨φ⟩
    by_contra hne
    have he1_mem : eChar code χ₁ ∈ mChar code χ₁ := Submodule.subset_span (Set.mem_singleton _)
    have he2_mem : eChar code χ₂ ∈ mChar code χ₂ := Submodule.subset_span (Set.mem_singleton _)
    let x := (φ ⟨eChar code χ₁, he1_mem⟩).1
    let y := (φ.symm ⟨eChar code χ₂, he2_mem⟩).1
    have he1_sq : eChar code χ₁ * eChar code χ₁ = eChar code χ₁ := eChar_mul_self code hA2 χ₁
    have he2_sq : eChar code χ₂ * eChar code χ₂ = eChar code χ₂ := eChar_mul_self code hA2 χ₂
    have hx_left : eChar code χ₁ * x = x := by
      have h := congrArg Subtype.val (map_smul φ (eChar code χ₁) ⟨eChar code χ₁, he1_mem⟩)
      have h1 : eChar code χ₁ • (⟨eChar code χ₁, he1_mem⟩ : mChar code χ₁) = ⟨eChar code χ₁, he1_mem⟩ :=
        Subtype.ext he1_sq
      rw [h1] at h
      exact h.symm
    have hx_right : x * eChar code χ₂ = x := by
      rcases Submodule.mem_span_singleton.mp (φ ⟨eChar code χ₁, he1_mem⟩).2 with ⟨r, hr⟩
      change (φ ⟨eChar code χ₁, he1_mem⟩).1 * eChar code χ₂ = (φ ⟨eChar code χ₁, he1_mem⟩).1
      rw [← hr]; change (r * eChar code χ₂) * eChar code χ₂ = r * eChar code χ₂; rw [mul_assoc, he2_sq]
    have hy_right : y * eChar code χ₁ = y := by
      rcases Submodule.mem_span_singleton.mp (φ.symm ⟨eChar code χ₂, he2_mem⟩).2 with ⟨r, hr⟩
      change (φ.symm ⟨eChar code χ₂, he2_mem⟩).1 * eChar code χ₁ = (φ.symm ⟨eChar code χ₂, he2_mem⟩).1
      rw [← hr]; change (r * eChar code χ₁) * eChar code χ₁ = r * eChar code χ₁; rw [mul_assoc, he1_sq]
    have hyx : y * x = eChar code χ₂ := by
      have h1 : φ (y • ⟨eChar code χ₁, he1_mem⟩) = ⟨eChar code χ₂, he2_mem⟩ := by
        have hye : y • (⟨eChar code χ₁, he1_mem⟩ : mChar code χ₁) = φ.symm ⟨eChar code χ₂, he2_mem⟩ :=
          Subtype.ext hy_right
        rw [hye, φ.apply_symm_apply]
      rw [map_smul] at h1
      exact congrArg Subtype.val h1
    have hpx : projH k code x = 0 := by
      have h : projH k code x = projH k code (eChar code χ₁ * x * eChar code χ₂) := by
        rw [hx_left, hx_right]
      rw [h, map_mul, map_mul, projH_eChar, projH_eChar]
      rw [mul_comm (eBar χ₁) (projH k code x), mul_assoc, eBar_mul_of_ne hA2 hne, mul_zero]
    have hbar2 : eBar χ₂ = 0 := by
      rw [← projH_eChar code χ₂, ← hyx, map_mul, hpx, mul_zero]
    exact eBar_ne_zero hA2 χ₂ hbar2
  · rintro rfl
    exact ⟨LinearEquiv.refl _ _⟩

/-- Every direct summand of `R` is generated by an idempotent. -/
lemma exists_idempotent_of_isPIM {R : Type} [Ring R] {M : Submodule R R}
    (hM : IsPIM (1 : R) M) :
    ∃ f : R, f * f = f ∧ M = Submodule.span R {f} := by
  rcases hM.1 with ⟨N, hsup, hinf⟩
  have h1 : (1 : R) ∈ M ⊔ N := by
    rw [hsup]
    exact Submodule.subset_span (Set.mem_singleton (1 : R))
  rcases Submodule.mem_sup.mp h1 with ⟨f, hf, g, hg, hfg⟩
  have hmf : ∀ m ∈ M, m * f = m := by
    intro m hm
    have hdiff : m - m * f = m * g := by
      calc m - m * f = m * 1 - m * f := by rw [mul_one]
        _ = m * (f + g) - m * f := by rw [← hfg]
        _ = m * g := by noncomm_ring
    have hm1 : m - m * f ∈ M := M.sub_mem hm (M.smul_mem m hf)
    have hm2 : m * g ∈ N := N.smul_mem m hg
    have h0 : m - m * f = 0 := by
      have : m - m * f ∈ M ⊓ N := ⟨hm1, hdiff.symm ▸ hm2⟩
      rw [hinf] at this
      exact this
    exact (sub_eq_zero.mp h0).symm
  refine ⟨f, hmf f hf, ?_⟩
  apply le_antisymm
  · intro m hm
    rw [Submodule.mem_span_singleton]
    exact ⟨m, hmf m hm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hf

/-- Key lifting lemma: if `M = R • f` is a PIM of `k[DVec ⋊ A]` (with `f² = f`) and
`projH (f * eChar χ) ≠ 0`, then `M ≃ₗ[R] mChar code χ`. -/
lemma isPIM_iso_mChar_of_projH_mul_ne_zero {k A : Type} [Field k] [CharP k 3]
    [CommGroup A] [Fintype A]
    (code : A →* Multiplicative (Fin 16 → ZMod 2))
    (hA2 : ∀ a : A, a * a = 1)
    {M : Submodule (MonoidAlgebra k (SemiG A code)) (MonoidAlgebra k (SemiG A code))}
    (hM : IsPIM (1 : MonoidAlgebra k (SemiG A code)) M)
    {f : MonoidAlgebra k (SemiG A code)} (hf2 : f * f = f)
    (hMf : M = Submodule.span (MonoidAlgebra k (SemiG A code)) {f})
    (χ : A →* Units k)
    (hproj_ne : projH k code (f * eChar code χ) ≠ 0) :
    Nonempty (M ≃ₗ[MonoidAlgebra k (SemiG A code)] mChar code χ) := by
  let e : MonoidAlgebra k (SemiG A code) := eChar code χ
  have he2 : e * e = e := eChar_mul_self code hA2 χ
  let c : k := evalChar χ (projH k code f)
  have hfe_proj : projH k code (f * e) = c • eBar χ := by
    rw [map_mul, projH_eChar, mul_eBar_eq_evalChar hA2]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hproj_ne
    change projH k code (f * e) = 0
    rw [hfe_proj, hc0, zero_smul]
  let v : MonoidAlgebra k (SemiG A code) := c⁻¹ • (e * f * e)
  let n : MonoidAlgebra k (SemiG A code) := e - v
  have hpn : projH k code n = 0 := by
    have hsm : projH k code (c⁻¹ • (e * f * e)) = c⁻¹ • projH k code (e * f * e) := by
      apply MonoidAlgebra.ext
      exact Finsupp.mapDomain_smul c⁻¹ (e * f * e).coeff
    change projH k code (e - c⁻¹ • (e * f * e)) = 0
    rw [map_sub, hsm, projH_eChar, map_mul, map_mul, projH_eChar,
      mul_comm (eBar χ) (projH k code f), mul_assoc, eBar_mul_self hA2,
      mul_eBar_eq_evalChar hA2, smul_smul, inv_mul_cancel₀ hc_ne, one_smul, sub_self]
  have hn33 : n ^ 33 = 0 := ker_projH_pow_33 code hpn
  have hen : e * n = n := by
    change e * (e - c⁻¹ • (e * f * e)) = e - c⁻¹ • (e * f * e)
    rw [mul_sub, he2, mul_smul_comm, ← mul_assoc, ← mul_assoc, he2]
  have hne : n * e = n := by
    change (e - c⁻¹ • (e * f * e)) * e = e - c⁻¹ • (e * f * e)
    rw [sub_mul, he2, smul_mul_assoc, mul_assoc, he2]
  have hn_pow_e : ∀ m : ℕ, 1 ≤ m → n ^ m * e = n ^ m := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ, mul_assoc, hne]
  let w : MonoidAlgebra k (SemiG A code) := e + ∑ m ∈ Finset.range 32, n ^ (m + 1)
  have hwe : w * e = w := by
    change (e + ∑ m ∈ Finset.range 32, n ^ (m + 1)) * e = e + ∑ m ∈ Finset.range 32, n ^ (m + 1)
    rw [add_mul, he2, Finset.sum_mul]
    exact congrArg (e + ·) (Finset.sum_congr rfl fun m _ => hn_pow_e (m + 1) (by omega))
  have hvw : v * w = e := by
    have hv : v = e - n := by change v = e - (e - v); abel
    have hgeom : (e - n) * (e + ∑ m ∈ Finset.range 32, n ^ (m + 1)) = e - n ^ 33 := by
      have hgeom_gen : ∀ (e₀ n₀ : MonoidAlgebra k (SemiG A code)),
          e₀ * e₀ = e₀ → e₀ * n₀ = n₀ → n₀ * e₀ = n₀ →
          (e₀ - n₀) * (e₀ + ∑ m ∈ Finset.range 32, n₀ ^ (m + 1)) = e₀ - n₀ ^ 33 := by
        intro e₀ n₀ he₀ hen₀ hne₀
        have he_pow : ∀ m : ℕ, e₀ * n₀ ^ (m + 1) = n₀ ^ (m + 1) := fun m => by
          rw [pow_succ', ← mul_assoc, hen₀]
        rw [sub_mul, mul_add, mul_add, he₀, hne₀, Finset.mul_sum, Finset.mul_sum]
        have h1 : ∑ m ∈ Finset.range 32, e₀ * n₀ ^ (m + 1) = ∑ m ∈ Finset.range 32, n₀ ^ (m + 1) :=
          Finset.sum_congr rfl fun m _ => he_pow m
        have h2 : ∑ m ∈ Finset.range 32, n₀ * n₀ ^ (m + 1) = ∑ m ∈ Finset.range 32, n₀ ^ (m + 2) :=
          Finset.sum_congr rfl fun m _ => (pow_succ' n₀ (m + 1)).symm
        rw [h1, h2]
        have htele : ∀ N : ℕ,
            (e₀ + ∑ m ∈ Finset.range N, n₀ ^ (m + 1)) - (n₀ + ∑ m ∈ Finset.range N, n₀ ^ (m + 2)) =
              e₀ - n₀ ^ (N + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            calc (e₀ + (∑ x ∈ Finset.range m, n₀ ^ (x + 1) + n₀ ^ (m + 1))) -
                  (n₀ + (∑ x ∈ Finset.range m, n₀ ^ (x + 2) + n₀ ^ (m + 2)))
                = ((e₀ + ∑ x ∈ Finset.range m, n₀ ^ (x + 1)) -
                    (n₀ + ∑ x ∈ Finset.range m, n₀ ^ (x + 2))) + n₀ ^ (m + 1) - n₀ ^ (m + 2) := by abel
              _ = (e₀ - n₀ ^ (m + 1)) + n₀ ^ (m + 1) - n₀ ^ (m + 2) := by rw [ih]
              _ = e₀ - n₀ ^ (m + 2) := by abel
        exact htele 32
      exact hgeom_gen e n he2 hen hne
    change v * (e + ∑ m ∈ Finset.range 32, n ^ (m + 1)) = e
    rw [hv, hgeom, hn33, sub_zero]
  let a : MonoidAlgebra k (SemiG A code) := f * e * w
  let b : MonoidAlgebra k (SemiG A code) := c⁻¹ • (e * f)
  have hba : b * a = e := by
    calc b * a = (c⁻¹ • (e * f)) * (f * e * w) := rfl
      _ = (c⁻¹ • (e * (f * f) * e)) * w := by
            rw [smul_mul_assoc, smul_mul_assoc]; simp only [mul_assoc]
      _ = v * w := by rw [hf2]
      _ = e := hvw
  have hae : a * e = a := by change f * e * w * e = f * e * w; rw [mul_assoc, mul_assoc, hwe, ← mul_assoc]
  have hfa : f * a = a := by change f * (f * e * w) = f * e * w; rw [← mul_assoc, ← mul_assoc, hf2]
  have hbf : b * f = b := by change (c⁻¹ • (e * f)) * f = c⁻¹ • (e * f); rw [smul_mul_assoc, mul_assoc, hf2]
  let f' : MonoidAlgebra k (SemiG A code) := a * b
  have hf'_sq : f' * f' = f' := by
    calc f' * f' = a * (b * a) * b := by simp only [f', mul_assoc]
      _ = a * e * b := by rw [hba]
      _ = a * b := by rw [hae]
  have hff' : f * f' = f' := by change f * (a * b) = a * b; rw [← mul_assoc, hfa]
  have hf'f : f' * f = f' := by change (a * b) * f = a * b; rw [mul_assoc, hbf]
  have hf'_eq : f' = f := by
    let M₁ := Submodule.span (MonoidAlgebra k (SemiG A code)) {f'}
    let M₂ := Submodule.span (MonoidAlgebra k (SemiG A code)) {f - f'}
    have hsup : M₁ ⊔ M₂ = M := by
      rw [hMf]
      apply le_antisymm
      · rw [sup_le_iff]
        constructor
        · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
          exact ⟨f', hf'f⟩
        · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
          refine ⟨f - f', ?_⟩
          change (f - f') * f = f - f'
          rw [sub_mul, hf2, hf'f]
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_sup]
        exact ⟨f', Submodule.subset_span (Set.mem_singleton f'),
          f - f', Submodule.subset_span (Set.mem_singleton (f - f')), by abel⟩
    have hinf : M₁ ⊓ M₂ = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨h1, h2⟩
      rcases Submodule.mem_span_singleton.mp h1 with ⟨r₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp h2 with ⟨r₂, hr₂⟩
      have hm1 : (r₁ * f') * f' = r₁ * f' := by rw [mul_assoc, hf'_sq]
      have hm2 : (r₂ * (f - f')) * f' = 0 := by rw [mul_assoc, sub_mul, hff', hf'_sq, sub_self, mul_zero]
      have h0 : r₁ • f' = 0 := by
        calc r₁ • f' = (r₁ * f') * f' := hm1.symm
          _ = (r₂ * (f - f')) * f' := congrArg (· * f') hr₂.symm
          _ = 0 := hm2
      rw [h0]; exact Submodule.zero_mem ⊥
    have hM1_ne : M₁ ≠ ⊥ := by
      intro hbot
      have hf'0 : f' = 0 := by
        have : f' ∈ M₁ := Submodule.subset_span (Set.mem_singleton f')
        rw [hbot] at this; exact this
      have he0 : e = 0 := by
        calc e = e * e := he2.symm
          _ = (b * a) * (b * a) := by rw [hba]
          _ = b * f' * a := by simp only [f', mul_assoc]
          _ = 0 := by rw [hf'0, mul_zero, zero_mul]
      have hbar0 : eBar χ = 0 := by rw [← projH_eChar code χ, show eChar code χ = 0 from he0, map_zero]
      exact eBar_ne_zero hA2 χ hbar0
    have hM2_bot : M₂ = ⊥ := (hM.2.2 M₁ M₂ hsup hinf).resolve_left hM1_ne
    have hsub0 : f - f' = 0 := by
      have : f - f' ∈ M₂ := Submodule.subset_span (Set.mem_singleton (f - f'))
      rw [hM2_bot] at this; exact this
    exact (sub_eq_zero.mp hsub0).symm
  have hab : a * b = f := hf'_eq
  have hmf : ∀ z ∈ M, z * f = z := by
    intro z hz
    rw [hMf, Submodule.mem_span_singleton] at hz
    rcases hz with ⟨r, rfl⟩
    change (r * f) * f = r * f; rw [mul_assoc, hf2]
  have hme : ∀ z ∈ mChar code χ, z * e = z := by
    intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    change (r * e) * e = r * e; rw [mul_assoc, he2]
  refine ⟨{
    toFun := fun x => ⟨x.1 * a, by
      rw [mChar, Submodule.mem_span_singleton]
      exact ⟨x.1 * a, by change (x.1 * a) * e = x.1 * a; rw [mul_assoc, hae]⟩⟩
    invFun := fun y => ⟨y.1 * b, by
      rw [hMf, Submodule.mem_span_singleton]
      exact ⟨y.1 * b, by change (y.1 * b) * f = y.1 * b; rw [mul_assoc, hbf]⟩⟩
    left_inv := fun x => by
      apply Subtype.ext
      change x.1 * a * b = x.1
      rw [mul_assoc, hab]
      exact hmf x.1 x.2
    right_inv := fun y => by
      apply Subtype.ext
      change y.1 * b * a = y.1
      rw [mul_assoc, hba]
      exact hme y.1 y.2
    map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 a)
    map_smul' := fun r x => Subtype.ext (mul_assoc r x.1 a) }⟩

/-- Every PIM of `k[DVec ⋊ A]` is isomorphic to `mChar code χ` for some `χ : A →* Units k`. -/
lemma isPIM_exists_iso_mChar {k A : Type} [Field k] [CharP k 3]
    [CommGroup A] [Fintype A]
    (code : A →* Multiplicative (Fin 16 → ZMod 2))
    (hA2 : ∀ a : A, a * a = 1)
    {M : Submodule (MonoidAlgebra k (SemiG A code)) (MonoidAlgebra k (SemiG A code))}
    (hM : IsPIM (1 : MonoidAlgebra k (SemiG A code)) M) :
    ∃ χ : A →* Units k, Nonempty (M ≃ₗ[MonoidAlgebra k (SemiG A code)] mChar code χ) := by
  obtain ⟨_, ⟨eEquiv, _⟩, _⟩ := elem_ab2_char_props (k := k) hA2
  let _ : Fintype (A →* Units k) := Fintype.ofEquiv A eEquiv.symm
  obtain ⟨f, hf2, hMf⟩ := exists_idempotent_of_isPIM hM
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hM.2.1
    rw [hMf, hf0, Submodule.span_singleton_eq_bot]
  have hpf_ne : projH k code f ≠ 0 := by
    intro hp0
    apply hf_ne
    have hpow := ker_projH_pow_33 code hp0
    have hidem : ∀ n : ℕ, 1 ≤ n → f ^ n = f := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m' => rw [pow_succ, ih (by omega), hf2]
    rw [hidem 33 (by omega)] at hpow
    exact hpow
  have hex : ∃ χ : A →* Units k, projH k code (f * eChar code χ) ≠ 0 := by
    by_contra h
    push Not at h
    apply hpf_ne
    have hsum : f = ∑ χ : A →* Units k, f * eChar code χ := by
      rw [← Finset.mul_sum, sum_eChar_eq_one code hA2, mul_one]
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun χ _ => h χ
  rcases hex with ⟨χ, hχ⟩
  exact ⟨χ, isPIM_iso_mChar_of_projH_mul_ne_zero code hA2 hM hf2 hMf χ hχ⟩

/-- Image of a left ideal under a ring equivalence `σ : R₁ ≃+* R₂`. -/
def mapLeftIdealEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (σ : R₁ ≃+* R₂) (M : Submodule R₁ R₁) : Submodule R₂ R₂ where
  carrier := σ '' (M : Set R₁)
  add_mem' := fun {_ _} ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ =>
    ⟨a + b, M.add_mem ha hb, by rw [map_add, hx, hy]⟩
  zero_mem' := ⟨0, M.zero_mem, map_zero σ⟩
  smul_mem' := fun c {_} ⟨a, ha, hx⟩ =>
    ⟨σ.symm c * a, M.smul_mem (σ.symm c) ha,
      by rw [map_mul, σ.apply_symm_apply, hx, smul_eq_mul]⟩

lemma mapLeftIdealEquiv_symm_apply {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (σ : R₁ ≃+* R₂) (M : Submodule R₁ R₁) :
    mapLeftIdealEquiv σ.symm (mapLeftIdealEquiv σ M) = M := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hx; exact ⟨σ x, ⟨x, hx, rfl⟩, σ.symm_apply_apply x⟩

lemma mapLeftIdealEquiv_apply_symm {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (σ : R₁ ≃+* R₂) (M : Submodule R₂ R₂) :
    mapLeftIdealEquiv σ (mapLeftIdealEquiv σ.symm M) = M := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha
  · intro hx; exact ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩

lemma mapLeftIdealEquiv_eq_mapLeftIdeal {R : Type} [Ring R]
    (σ : R ≃+* R) (M : Submodule R R) :
    mapLeftIdealEquiv σ M = mapLeftIdeal σ M := rfl

/-- Transport `IsPIM` along a ring equivalence `σ : R₁ ≃+* R₂`. -/
lemma isPIM_mapLeftIdealEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (σ : R₁ ≃+* R₂) {M : Submodule R₁ R₁} (hM : IsPIM (1 : R₁) M) :
    IsPIM (1 : R₂) (mapLeftIdealEquiv σ M) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases hM.1 with ⟨N, hsup, hinf⟩
    refine ⟨mapLeftIdealEquiv σ N, ?_, ?_⟩
    · apply le_antisymm
      · exact le_trans le_top (fun x _ => Submodule.mem_span_singleton.mpr ⟨x, mul_one x⟩)
      · intro x _
        have hpre : σ.symm x ∈ M ⊔ N := by
          rw [hsup]; exact Submodule.mem_span_singleton.mpr ⟨σ.symm x, mul_one _⟩
        rcases Submodule.mem_sup.mp hpre with ⟨a, ha, b, hb, hab⟩
        rw [Submodule.mem_sup]
        exact ⟨σ a, ⟨a, ha, rfl⟩, σ b, ⟨b, hb, rfl⟩, by rw [← map_add, hab, σ.apply_symm_apply]⟩
    · rw [eq_bot_iff]
      rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have heq : a = b := σ.injective hab.symm
      subst heq
      have h0 : a = 0 := by
        have : a ∈ M ⊓ N := ⟨ha, hb⟩
        rw [hinf] at this; exact this
      simp [h0]
  · intro hbot
    apply hM.2.1
    rw [eq_bot_iff]
    intro a ha
    have : σ a ∈ mapLeftIdealEquiv σ M := ⟨a, ha, rfl⟩
    rw [hbot] at this
    exact σ.injective (by simpa using this)
  · intro M₁ M₂ hsup hinf
    have h1 : mapLeftIdealEquiv σ.symm M₁ ⊔ mapLeftIdealEquiv σ.symm M₂ = M := by
      apply le_antisymm
      · rw [sup_le_iff]
        constructor
        · rintro _ ⟨a, ha, rfl⟩
          have : a ∈ mapLeftIdealEquiv σ M := hsup ▸ Submodule.mem_sup_left ha
          rcases this with ⟨b, hb, rfl⟩
          simpa using hb
        · rintro _ ⟨a, ha, rfl⟩
          have : a ∈ mapLeftIdealEquiv σ M := hsup ▸ Submodule.mem_sup_right ha
          rcases this with ⟨b, hb, rfl⟩
          simpa using hb
      · intro a ha
        have : σ a ∈ M₁ ⊔ M₂ := hsup.symm ▸ ⟨a, ha, rfl⟩
        rcases Submodule.mem_sup.mp this with ⟨x, hx, y, hy, hxy⟩
        rw [Submodule.mem_sup]
        exact ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.symm y, ⟨y, hy, rfl⟩,
          by rw [← map_add, hxy, σ.symm_apply_apply]⟩
    have h2 : mapLeftIdealEquiv σ.symm M₁ ⊓ mapLeftIdealEquiv σ.symm M₂ = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have heq : a = b := σ.symm.injective hab.symm
      subst heq
      have : a ∈ M₁ ⊓ M₂ := ⟨ha, hb⟩
      rw [hinf] at this
      simp [show a = 0 from this]
    rcases hM.2.2 _ _ h1 h2 with hb | hb
    · left
      rw [eq_bot_iff]; intro a ha
      have : σ.symm a ∈ mapLeftIdealEquiv σ.symm M₁ := ⟨a, ha, rfl⟩
      rw [hb] at this
      exact σ.symm.injective (by simpa using this)
    · right
      rw [eq_bot_iff]; intro a ha
      have : σ.symm a ∈ mapLeftIdealEquiv σ.symm M₂ := ⟨a, ha, rfl⟩
      rw [hb] at this
      exact σ.symm.injective (by simpa using this)

/-- Transport a linear equivalence of left ideals along a ring equivalence `σ : R₁ ≃+* R₂`. -/
def linearEquiv_mapLeftIdealEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (σ : R₁ ≃+* R₂) {M₁ M₂ : Submodule R₁ R₁}
    (f : M₁ ≃ₗ[R₁] M₂) :
    mapLeftIdealEquiv σ M₁ ≃ₗ[R₂] mapLeftIdealEquiv σ M₂ where
  toFun x :=
    ⟨σ (f ⟨σ.symm x.1, by rcases x.2 with ⟨a, ha, hx⟩; rw [← hx, σ.symm_apply_apply]; exact ha⟩).1,
     ⟨(f _).1, (f _).2, rfl⟩⟩
  invFun y :=
    ⟨σ (f.symm ⟨σ.symm y.1, by rcases y.2 with ⟨a, ha, hy⟩; rw [← hy, σ.symm_apply_apply]; exact ha⟩).1,
     ⟨(f.symm _).1, (f.symm _).2, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    have h1 : (⟨σ.symm (σ (f ⟨σ.symm x.1, by
        rcases x.2 with ⟨a, ha, hx⟩; rw [← hx, σ.symm_apply_apply]; exact ha⟩).1), by
        rcases (⟨(f _).1, (f _).2, rfl⟩ : σ (f _).1 ∈ mapLeftIdealEquiv σ M₂) with ⟨a, ha, h⟩
        rw [← h, σ.symm_apply_apply]; exact ha⟩ : M₂) =
        f ⟨σ.symm x.1, by rcases x.2 with ⟨a, ha, hx⟩; rw [← hx, σ.symm_apply_apply]; exact ha⟩ :=
      Subtype.ext (σ.symm_apply_apply _)
    change σ (f.symm _).1 = x.1
    rw [h1, f.symm_apply_apply, σ.apply_symm_apply]
  right_inv y := by
    apply Subtype.ext
    have h1 : (⟨σ.symm (σ (f.symm ⟨σ.symm y.1, by
        rcases y.2 with ⟨a, ha, hy⟩; rw [← hy, σ.symm_apply_apply]; exact ha⟩).1), by
        rcases (⟨(f.symm _).1, (f.symm _).2, rfl⟩ : σ (f.symm _).1 ∈ mapLeftIdealEquiv σ M₁) with ⟨a, ha, h⟩
        rw [← h, σ.symm_apply_apply]; exact ha⟩ : M₁) =
        f.symm ⟨σ.symm y.1, by rcases y.2 with ⟨a, ha, hy⟩; rw [← hy, σ.symm_apply_apply]; exact ha⟩ :=
      Subtype.ext (σ.symm_apply_apply _)
    change σ (f _).1 = y.1
    rw [h1, f.apply_symm_apply, σ.apply_symm_apply]
  map_add' x y := by
    apply Subtype.ext
    have hx : σ.symm x.1 ∈ M₁ := by rcases x.2 with ⟨a, ha, h⟩; rw [← h, σ.symm_apply_apply]; exact ha
    have hy : σ.symm y.1 ∈ M₁ := by rcases y.2 with ⟨a, ha, h⟩; rw [← h, σ.symm_apply_apply]; exact ha
    have hxy : σ.symm (x + y).1 ∈ M₁ := by
      change σ.symm (x.1 + y.1) ∈ M₁; rw [map_add]; exact M₁.add_mem hx hy
    have hadd : (⟨σ.symm (x + y).1, hxy⟩ : M₁) = ⟨σ.symm x.1, hx⟩ + ⟨σ.symm y.1, hy⟩ :=
      Subtype.ext (map_add σ.symm x.1 y.1)
    change σ (f ⟨σ.symm (x + y).1, hxy⟩).1 = σ (f ⟨σ.symm x.1, hx⟩).1 + σ (f ⟨σ.symm y.1, hy⟩).1
    rw [hadd, map_add]
    exact map_add σ _ _
  map_smul' r x := by
    apply Subtype.ext
    have hx : σ.symm x.1 ∈ M₁ := by rcases x.2 with ⟨a, ha, h⟩; rw [← h, σ.symm_apply_apply]; exact ha
    have hrx : σ.symm (r • x).1 ∈ M₁ := by
      change σ.symm (r * x.1) ∈ M₁; rw [map_mul]; exact M₁.smul_mem (σ.symm r) hx
    have hsm : (⟨σ.symm (r • x).1, hrx⟩ : M₁) = (σ.symm r) • ⟨σ.symm x.1, hx⟩ :=
      Subtype.ext (map_mul σ.symm r x.1)
    change σ (f ⟨σ.symm (r • x).1, hrx⟩).1 = r * σ (f ⟨σ.symm x.1, hx⟩).1
    rw [hsm, map_smul]
    change σ (σ.symm r * (f ⟨σ.symm x.1, hx⟩).1) = r * σ (f ⟨σ.symm x.1, hx⟩).1
    rw [map_mul, σ.apply_symm_apply]

/-- For `G = SemiG H code` (with `H` elementary abelian 2-group) and any `P ≤ normalD H code`:
1. `PIMClass k G P_G (subpairBlock ...)` is in bijection with `centralizerH code P_G`.
2. `conjPIMClass g hg` is the identity on `PIMClass k G P_G (subpairBlock ...)`. -/
lemma pimClass_semiG_props {k H : Type} [Field k] [CharP k 3] [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    (P : Subgroup (normalD H code)) :
    let P_G := P.map (normalD H code).subtype
    let eP := subpairBlock 3 (k := k) (normalD H code) 1 P
    (Nonempty (PIMClass k (SemiG H code) P_G eP ≃ centralizerH code P_G)) ∧
    (∀ (g : SemiG H code)
      (hg : conjSubgroup g P_G = P_G ∧ conjAlg g eP = eP)
      (U : PIMClass k (SemiG H code) P_G eP),
      conjPIMClass g hg U = U) := by
  intro P_G eP
  have heP1 : eP = 1 := subpairBlock_normalD_eq_one code hH2 hcode P
  have hbr1 : brauerProj P_G eP = 1 := by rw [heP1, brauerProj_one]
  let A := centralizerH code P_G
  let _ : Fintype A := Fintype.ofFinite A
  have hA2 : ∀ a : A, a * a = 1 := fun a => Subtype.ext (hH2 a.1)
  let codeA : A →* Multiplicative (Fin 16 → ZMod 2) := code.comp A.subtype
  let eqG := centralizerEquivSemiG code (Subgroup.map_subtype_le P)
  let eqR : MonoidAlgebra k (Subgroup.centralizer (P_G : Set (SemiG H code))) ≃+*
      MonoidAlgebra k (SemiG A codeA) := monoidAlgebraRingEquiv (k := k) eqG
  -- Map `χ : A →* Units k` to `PIMClass k (SemiG H code) P_G eP`
  let mkPIM : (A →* Units k) → PIMClass k (SemiG H code) P_G eP := fun χ =>
    Quotient.mk _ ⟨mapLeftIdealEquiv eqR.symm (mChar codeA χ), by
      rw [hbr1]
      exact isPIM_mapLeftIdealEquiv eqR.symm (isPIM_mChar codeA hA2 χ)⟩
  have hmk_bij : Function.Bijective mkPIM := by
    constructor
    · intro χ₁ χ₂ h
      have hiso : Nonempty (mapLeftIdealEquiv eqR.symm (mChar codeA χ₁) ≃ₗ[
          MonoidAlgebra k (Subgroup.centralizer (P_G : Set (SemiG H code)))]
          mapLeftIdealEquiv eqR.symm (mChar codeA χ₂)) := Quotient.exact h
      rcases hiso with ⟨f⟩
      have f' := linearEquiv_mapLeftIdealEquiv eqR f
      rw [mapLeftIdealEquiv_apply_symm, mapLeftIdealEquiv_apply_symm] at f'
      exact (mChar_iso_iff codeA hA2 χ₁ χ₂).mp ⟨f'⟩
    · intro U
      refine Quotient.inductionOn U fun M => ?_
      have hM1 : IsPIM (1 : MonoidAlgebra k (Subgroup.centralizer (P_G : Set (SemiG H code)))) M.1 :=
        hbr1 ▸ M.2
      have hM_to : IsPIM (1 : MonoidAlgebra k (SemiG A codeA)) (mapLeftIdealEquiv eqR M.1) :=
        isPIM_mapLeftIdealEquiv eqR hM1
      obtain ⟨χ, ⟨f⟩⟩ := isPIM_exists_iso_mChar codeA hA2 hM_to
      refine ⟨χ, Quotient.sound ?_⟩
      have f' := linearEquiv_mapLeftIdealEquiv eqR.symm f.symm
      rw [mapLeftIdealEquiv_symm_apply] at f'
      exact ⟨f'⟩
  obtain ⟨_, ⟨eCharA, _⟩, _⟩ := elem_ab2_char_props (k := k) hA2
  constructor
  · exact ⟨(Equiv.ofBijective mkPIM hmk_bij).symm.trans eCharA⟩
  · intro g hg U
    obtain ⟨χ, rfl⟩ := hmk_bij.2 U
    let σ := conjCentralizerAlg (k := k) g hg.1
    change Quotient.mk _ ⟨mapLeftIdeal σ (mapLeftIdealEquiv eqR.symm (mChar codeA χ)), _⟩ = mkPIM χ
    apply Quotient.sound
    let τ : MonoidAlgebra k (SemiG A codeA) ≃+* MonoidAlgebra k (SemiG A codeA) :=
      eqR.symm.trans (σ.trans eqR)
    have hproj_τ : ∀ r : MonoidAlgebra k (SemiG A codeA), projH k codeA (τ r) = projH k codeA r := by
      intro r
      let eConj : Subgroup.centralizer (P_G : Set (SemiG H code)) →*
          Subgroup.centralizer (P_G : Set (SemiG H code)) :=
        { toFun := fun x =>
            ⟨g * x.1 * g⁻¹, by
              intro y hy
              have hy' : g⁻¹ * y * g ∈ P_G := by
                have : y ∈ conjSubgroup g P_G := hg.1.symm ▸ hy
                rcases this with ⟨z, hz, hzy⟩
                have hzy' : g * z * g⁻¹ = y := hzy
                rw [← hzy']; simpa [mul_assoc] using hz
              have hc := x.2 (g⁻¹ * y * g) hy'
              calc y * (g * x.1 * g⁻¹) = g * ((g⁻¹ * y * g) * x.1) * g⁻¹ := by group
                _ = g * (x.1 * (g⁻¹ * y * g)) * g⁻¹ := by rw [hc]
                _ = (g * x.1 * g⁻¹) * y := by group⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun x y => by apply Subtype.ext; dsimp; group }
      have hτ_eq : τ.toRingHom =
          MonoidAlgebra.mapDomainRingHom k ((eqG.toMonoidHom.comp eConj).comp eqG.symm.toMonoidHom) := by
        have h1 : τ.toRingHom =
            (MonoidAlgebra.mapDomainRingHom k eqG.toMonoidHom).comp
              ((MonoidAlgebra.mapDomainRingHom k eConj).comp
                (MonoidAlgebra.mapDomainRingHom k eqG.symm.toMonoidHom)) := rfl
        rw [h1, ← MonoidAlgebra.mapDomainRingHom_comp, ← MonoidAlgebra.mapDomainRingHom_comp]
        rfl
      unfold projH
      change ((MonoidAlgebra.mapDomainRingHom k SemidirectProduct.rightHom).comp τ.toRingHom) r = _
      rw [hτ_eq, ← MonoidAlgebra.mapDomainRingHom_comp]
      congr 1
      apply congrArg (MonoidAlgebra.mapDomainRingHom k)
      ext x
      change (g * (⟨x.left, x.right.1⟩ : SemiG H code) * g⁻¹).right = x.right.1
      simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      rw [mul_comm g.right x.right.1, mul_inv_cancel_right]
    have hmap_eq : mapLeftIdealEquiv eqR (mapLeftIdealEquiv σ (mapLeftIdealEquiv eqR.symm (mChar codeA χ))) =
        Submodule.span (MonoidAlgebra k (SemiG A codeA)) {τ (eChar codeA χ)} := by
      ext z
      constructor
      · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨τ r, ?_⟩
        change τ r * τ (eChar codeA χ) = eqR (σ (eqR.symm (r * eChar codeA χ)))
        rw [← map_mul]; rfl
      · intro hz
        rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
        refine ⟨σ (eqR.symm (τ.symm r * eChar codeA χ)),
          ⟨eqR.symm (τ.symm r * eChar codeA χ),
            ⟨τ.symm r * eChar codeA χ, Submodule.mem_span_singleton.mpr ⟨τ.symm r, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        change τ (τ.symm r * eChar codeA χ) = r * τ (eChar codeA χ)
        rw [map_mul, τ.apply_symm_apply]
    have hM_pim : IsPIM (1 : MonoidAlgebra k (SemiG A codeA))
        (mapLeftIdealEquiv eqR (mapLeftIdealEquiv σ (mapLeftIdealEquiv eqR.symm (mChar codeA χ)))) := by
      have hback : IsPIM (1 : MonoidAlgebra k (Subgroup.centralizer (P_G : Set (SemiG H code))))
          (mapLeftIdealEquiv eqR.symm (mChar codeA χ)) :=
        isPIM_mapLeftIdealEquiv eqR.symm (isPIM_mChar codeA hA2 χ)
      have h1 : IsPIM (1 : MonoidAlgebra k (Subgroup.centralizer (P_G : Set (SemiG H code))))
          (mapLeftIdealEquiv σ (mapLeftIdealEquiv eqR.symm (mChar codeA χ))) :=
        isPIM_mapLeftIdealEquiv σ hback
      exact isPIM_mapLeftIdealEquiv eqR h1
    have hτe_sq : τ (eChar codeA χ) * τ (eChar codeA χ) = τ (eChar codeA χ) := by
      rw [← map_mul, eChar_mul_self codeA hA2 χ]
    have hproj_ne : projH k codeA (τ (eChar codeA χ) * eChar codeA χ) ≠ 0 := by
      rw [map_mul, hproj_τ, projH_eChar, eBar_mul_self hA2]
      exact eBar_ne_zero hA2 χ
    obtain ⟨f⟩ := isPIM_iso_mChar_of_projH_mul_ne_zero codeA hA2 hM_pim hτe_sq hmap_eq χ hproj_ne
    have f' := linearEquiv_mapLeftIdealEquiv eqR.symm f
    rw [mapLeftIdealEquiv_symm_apply] at f'
    exact ⟨f'⟩

lemma pimFixedSet_semiG_eq_univ {k H : Type} [Field k] [CharP k 3] [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    (P : Subgroup (normalD H code)) {L : Type} [Group L] (u : MulAut L)
    (π : PSet 3 (k := k) (normalD H code) 1 P u) :
    PIMFixedSet 3 (k := k) (normalD H code) 1 P u π = Set.univ := by
  ext U
  simp only [PIMFixedSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro g hg _
  exact (pimClass_semiG_props code hH2 hcode P).2 g hg U

lemma pimStabAction_semiG_eq_self {k H : Type} [Field k] [CharP k 3] [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    (P : Subgroup (normalD H code))
    {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3)
    (π : PSet 3 (k := k) (normalD H code) 1 P u)
    (U : PIMClass k (SemiG H code) (P.map (normalD H code).subtype)
      (subpairBlock 3 (k := k) (normalD H code) 1 P))
    (φ : StabAut (normalD H code) 1 P hL u hu π) :
    pimStabAction (normalD H code) 1 P hL u hu π U φ = U := by
  unfold pimStabAction
  exact (pimClass_semiG_props code hH2 hcode P).2 _ _ U

/-! ### Part 5: Dimension of `BalancedTensorSub`, trace formula, orbit-stabilizer,
and functorial equivalence -/

/-- Coinvariant submodule `⟨v - ρ γ v⟩` of a representation `ρ : Γ →* (V →ₗ[F] V)`. -/
noncomputable def coinvSub (F : Type) [Field F] {Γ V : Type} [Group Γ]
    [AddCommGroup V] [Module F V] (ρ : Γ →* (V →ₗ[F] V)) : Submodule F V :=
  Submodule.span F { w : V | ∃ (v : V) (γ : Γ), w = v - ρ γ v }

/-- When `actX` is trivial (`actX x γ = x`) and `S` is finite,
`finrank (BalancedTensorSub F S actX V (fun γ v => ρ γ v)) = |S| * finrank (V ⧸ coinvSub)`. -/
lemma finrank_balancedTensorSub_trivial {F Γ X V : Type} [Field F] [Group Γ]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S : Set X) [Fintype S]
    (actX : X → Γ → X) (hactX : ∀ (x : X) (γ : Γ), actX x γ = x)
    (ρ : Γ →* (V →ₗ[F] V)) :
    Module.finrank F (BalancedTensorSub F S actX V (fun γ v => ρ γ v)) =
      Fintype.card S * Module.finrank F (V ⧸ coinvSub F ρ) := by
  classical
  let K : Submodule F (S →₀ V) :=
    Submodule.span F
      { z : S →₀ V |
        ∃ (x y : S) (v : V) (γ : Γ),
          actX x.1 γ = y.1 ∧
          z = Finsupp.single y v - Finsupp.single x (ρ γ v) }
  let qV : V →ₗ[F] (V ⧸ coinvSub F ρ) := Submodule.mkQ (coinvSub F ρ)
  let Φ : (S →₀ V) →ₗ[F] (S →₀ (V ⧸ coinvSub F ρ)) := Finsupp.mapRange.linearMap qV
  have hΦ_surj : Function.Surjective Φ := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero Φ⟩
    | add a b ha hb =>
      rcases ha with ⟨a', rfl⟩; rcases hb with ⟨b', rfl⟩
      exact ⟨a' + b', map_add Φ a' b'⟩
    | single x q =>
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (coinvSub F ρ) q
      refine ⟨Finsupp.single x v, ?_⟩
      change Finsupp.mapRange qV (map_zero qV) (Finsupp.single x v) = _
      exact Finsupp.mapRange_single
  have hsingle_mem : ∀ (x : S) (w : V), w ∈ coinvSub F ρ → Finsupp.single x w ∈ K := by
    intro x w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨v, γ, rfl⟩
      rw [Finsupp.single_sub]
      exact Submodule.subset_span ⟨x, x, v, γ, hactX x.1 γ, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [Finsupp.single_add]; exact K.add_mem ha hb
    | smul c a _ ha => rw [← Finsupp.smul_single]; exact K.smul_mem c ha
  have hker : LinearMap.ker Φ = K := by
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hf_eq : f = ∑ x ∈ f.support, Finsupp.single x (f x) := (Finsupp.sum_single f).symm
      rw [hf_eq]
      apply Submodule.sum_mem K
      intro x _
      apply hsingle_mem x (f x)
      have hx0 : qV (f x) = 0 := by
        have h := congrArg (fun g : S →₀ (V ⧸ coinvSub F ρ) => g x) hf
        simpa [Φ, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply] using h
      exact (Submodule.Quotient.mk_eq_zero (coinvSub F ρ)).mp hx0
    · rw [Submodule.span_le]
      rintro z ⟨x, y, v, γ, hxy, rfl⟩
      have hxy' : x = y := Subtype.ext ((hactX x.1 γ).symm.trans hxy)
      subst hxy'
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      change Finsupp.mapRange qV (map_zero qV) (Finsupp.single x v) -
        Finsupp.mapRange qV (map_zero qV) (Finsupp.single x (ρ γ v)) = 0
      rw [Finsupp.mapRange_single, Finsupp.mapRange_single, ← Finsupp.single_sub, ← map_sub]
      have hmem : v - ρ γ v ∈ coinvSub F ρ := Submodule.subset_span ⟨v, γ, rfl⟩
      change Finsupp.single x (Submodule.Quotient.mk (v - ρ γ v)) = 0
      rw [(Submodule.Quotient.mk_eq_zero (coinvSub F ρ)).mpr hmem, Finsupp.single_zero]
  let e1 : ((S →₀ V) ⧸ K) ≃ₗ[F] ((S →₀ V) ⧸ LinearMap.ker Φ) :=
    Submodule.quotEquivOfEq K (LinearMap.ker Φ) hker.symm
  let e2 : ((S →₀ V) ⧸ LinearMap.ker Φ) ≃ₗ[F] (S →₀ (V ⧸ coinvSub F ρ)) :=
    LinearMap.quotKerEquivOfSurjective Φ hΦ_surj
  let e3 : (S →₀ (V ⧸ coinvSub F ρ)) ≃ₗ[F] (S → (V ⧸ coinvSub F ρ)) :=
    Finsupp.linearEquivFunOnFinite F (V ⧸ coinvSub F ρ) S
  have hfin : Module.finrank F ((S →₀ V) ⧸ K) = Module.finrank F (S → (V ⧸ coinvSub F ρ)) :=
    LinearEquiv.finrank_eq (e1.trans (e2.trans e3))
  rw [hfin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Trace of an idempotent linear endomorphism equals the finrank of its range. -/
lemma trace_idempotent_eq_finrank_range {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (e : V →ₗ[F] V) (he : e.comp e = e) :
    LinearMap.trace F V e = (Module.finrank F (LinearMap.range e) : F) := by
  have he_app : ∀ v : V, e (e v) = e v := fun v => congrArg (fun f : V →ₗ[F] V => f v) he
  have hcompl : IsCompl (LinearMap.range e) (LinearMap.ker e) := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨⟨y, rfl⟩, hx⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, he_app] at hx
      exact hx
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨e x, ⟨x, rfl⟩, x - e x, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, he_app, sub_self]
  let b1 := Module.finBasis F (LinearMap.range e)
  let b2 := Module.finBasis F (LinearMap.ker e)
  let eqV : (LinearMap.range e × LinearMap.ker e) ≃ₗ[F] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range e) (LinearMap.ker e) hcompl
  let b := (b1.prod b2).map eqV
  rw [LinearMap.trace_eq_matrix_trace F b e]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_sum_type]
  have h1 : ∀ i : Fin (Module.finrank F (LinearMap.range e)),
      LinearMap.toMatrix b b e (Sum.inl i) (Sum.inl i) = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hbi : e (b (Sum.inl i)) = b (Sum.inl i) := by
      have hmem : b (Sum.inl i) ∈ LinearMap.range e := by
        simp [b, eqV]
      rcases hmem with ⟨y, hy⟩
      rw [← hy, he_app]
    rw [hbi, b.repr_self, Finsupp.single_eq_same]
  have h2 : ∀ j : Fin (Module.finrank F (LinearMap.ker e)),
      LinearMap.toMatrix b b e (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    rw [LinearMap.toMatrix_apply]
    have hbj : e (b (Sum.inr j)) = 0 := by
      have hmem : b (Sum.inr j) ∈ LinearMap.ker e := by
        simp [b, eqV]
      exact LinearMap.mem_ker.mp hmem
    rw [hbj, map_zero, Finsupp.zero_apply]
  have hsum1 : (∑ i : Fin (Module.finrank F (LinearMap.range e)),
      LinearMap.toMatrix b b e (Sum.inl i) (Sum.inl i)) =
      (Module.finrank F (LinearMap.range e) : F) := by
    simp_rw [h1]
    simp
  have hsum2 : (∑ j : Fin (Module.finrank F (LinearMap.ker e)),
      LinearMap.toMatrix b b e (Sum.inr j) (Sum.inr j)) = 0 := by
    simp_rw [h2]
    simp
  rw [hsum1, hsum2, add_zero]

/-- In characteristic 0, `(finrank (V ⧸ coinvSub F ρ) : F) = |Γ|⁻¹ * ∑ γ : Γ, trace (ρ γ)`. -/
lemma finrank_quot_coinvSub_eq_avg_trace {F Γ V : Type} [Field F] [CharZero F]
    [Group Γ] [Fintype Γ] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Γ →* (V →ₗ[F] V)) :
    (Module.finrank F (V ⧸ coinvSub F ρ) : F) =
      ((Fintype.card Γ : F)⁻¹) * ∑ γ : Γ, LinearMap.trace F V (ρ γ) := by
  have hcard_ne : (Fintype.card Γ : F) ≠ 0 := by
    have hpos : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨1⟩
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  let e : V →ₗ[F] V := ((Fintype.card Γ : F)⁻¹) • ∑ γ : Γ, ρ γ
  have hcomp_left : ∀ δ : Γ, (ρ δ).comp e = e := by
    intro δ
    ext v
    simp only [e, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    have hreidx := Equiv.sum_comp (Equiv.mulLeft δ) (fun γ : Γ => ρ γ v)
    rw [← hreidx]
    apply Finset.sum_congr rfl
    intro γ _
    change (ρ δ) (ρ γ v) = ρ (δ * γ) v
    rw [map_mul]; rfl
  have hcomp_right : ∀ δ : Γ, e.comp (ρ δ) = e := by
    intro δ
    ext v
    simp only [e, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    have hreidx := Equiv.sum_comp (Equiv.mulRight δ) (fun γ : Γ => ρ γ v)
    rw [← hreidx]
    apply Finset.sum_congr rfl
    intro γ _
    change (ρ γ) (ρ δ v) = ρ (γ * δ) v
    rw [map_mul]; rfl
  have he2 : e.comp e = e := by
    ext v
    change ((((Fintype.card Γ : F)⁻¹) • ∑ γ : Γ, ρ γ) (e v)) = e v
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ γ : Γ, (ρ γ) (e v) = e v := fun γ =>
      congrArg (fun f : V →ₗ[F] V => f v) (hcomp_left γ)
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F (Fintype.card Γ),
      smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hker : LinearMap.ker e = coinvSub F ρ := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have hdecomp : v = ((Fintype.card Γ : F)⁻¹) • ∑ γ : Γ, (v - ρ γ v) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul F (Fintype.card Γ), smul_sub, smul_smul,
          inv_mul_cancel₀ hcard_ne, one_smul]
        have hev : ((Fintype.card Γ : F)⁻¹) • ∑ γ : Γ, ρ γ v = 0 := by
          simpa [e, LinearMap.smul_apply, LinearMap.sum_apply] using hv
        rw [hev, sub_zero]
      rw [hdecomp]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro γ _
      exact Submodule.subset_span ⟨v, γ, rfl⟩
    · unfold coinvSub
      rw [Submodule.span_le]
      rintro w ⟨v, γ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      have h : e (ρ γ v) = e v := congrArg (fun f : V →ₗ[F] V => f v) (hcomp_right γ)
      rw [h, sub_self]
  have hfin : Module.finrank F (V ⧸ coinvSub F ρ) = Module.finrank F (LinearMap.range e) := by
    let eq1 : (V ⧸ coinvSub F ρ) ≃ₗ[F] (V ⧸ LinearMap.ker e) :=
      Submodule.quotEquivOfEq (coinvSub F ρ) (LinearMap.ker e) hker.symm
    let eq2 : (V ⧸ LinearMap.ker e) ≃ₗ[F] LinearMap.range e := e.quotKerEquivRange
    exact LinearEquiv.finrank_eq (eq1.trans eq2)
  rw [hfin, ← trace_idempotent_eq_finrank_range e he2]
  simp only [e, map_smul, map_sum, smul_eq_mul]

/-- The `F`-linear representation `AutPair L u →* (V →ₗ[F] V)` from a
`MonoidAlgebra F (OutPair L u)`-module `V`. -/
noncomputable def autPairRep {F L : Type} [Field F] [Group L] (u : MulAut L)
    (V : Type) [AddCommGroup V] [Module F V] [Module (MonoidAlgebra F (OutPair L u)) V]
    [IsScalarTower F (MonoidAlgebra F (OutPair L u)) V] :
    AutPair L u →* (V →ₗ[F] V) where
  toFun φ :=
    { toFun := fun v => (MonoidAlgebra.single (QuotientGroup.mk φ : OutPair L u) (1 : F)) • v
      map_add' := fun v w => smul_add _ v w
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        have h1 : c • v = (MonoidAlgebra.single (1 : OutPair L u) c) • v := by
          have : c • (1 : MonoidAlgebra F (OutPair L u)) = MonoidAlgebra.single 1 c := by
            rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [← this, smul_assoc, one_smul]
        rw [h1, smul_smul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        have h2 : c • (MonoidAlgebra.single (QuotientGroup.mk φ : OutPair L u) (1 : F) • v) =
            (MonoidAlgebra.single (1 : OutPair L u) c) •
              (MonoidAlgebra.single (QuotientGroup.mk φ : OutPair L u) (1 : F) • v) := by
          have : c • (1 : MonoidAlgebra F (OutPair L u)) = MonoidAlgebra.single 1 c := by
            rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [← this, smul_assoc, one_smul]
        rw [h2, smul_smul, MonoidAlgebra.single_mul_single, one_mul, mul_one] }
  map_one' := by
    ext v
    change (MonoidAlgebra.single (QuotientGroup.mk (1 : AutPair L u) : OutPair L u) (1 : F)) • v = v
    have h1 : (QuotientGroup.mk (1 : AutPair L u) : OutPair L u) = 1 := rfl
    rw [h1, ← MonoidAlgebra.one_def, one_smul]
  map_mul' φ ψ := by
    ext v
    change (MonoidAlgebra.single (QuotientGroup.mk (φ * ψ) : OutPair L u) (1 : F)) • v =
      (MonoidAlgebra.single (QuotientGroup.mk φ : OutPair L u) (1 : F)) •
        ((MonoidAlgebra.single (QuotientGroup.mk ψ : OutPair L u) (1 : F)) • v)
    rw [smul_smul, MonoidAlgebra.single_mul_single, mul_one]
    rfl

lemma trace_autPairRep_conj {F L : Type} [Field F] [Group L] (u : MulAut L)
    (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Module (MonoidAlgebra F (OutPair L u)) V]
    [IsScalarTower F (MonoidAlgebra F (OutPair L u)) V]
    (ψ φ : AutPair L u) :
    LinearMap.trace F V (autPairRep u V (ψ * φ * ψ⁻¹)) =
      LinearMap.trace F V (autPairRep u V φ) := by
  rw [map_mul (autPairRep u V), map_mul (autPairRep u V)]
  rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Number of triples `(ι, h₁, h₂)` where `ι : L ↪* DVec` and `h₁, h₂ ∈ H` satisfy
`h₁ ∘ ι = ι ∘ u` and `h₂ ∘ ι = ι ∘ (φ|_L)`. -/
noncomputable def countTriples {H : Type} [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3) (φ : AutPair L u) : ℕ :=
  letI := Classical.decEq H
  letI := Classical.decEq L
  letI : Finite (L →* DVec) :=
    Finite.of_injective (fun f : L →* DVec => (f : L → DVec)) (fun _ _ h => MonoidHom.ext (congrFun h))
  letI : Fintype { ι : L →* DVec // Function.Injective ι } := Fintype.ofFinite _
  letI := Classical.decPred (fun t : { ι : L →* DVec // Function.Injective ι } × H × H =>
    (∀ x : L, diagAction (code t.2.1) (t.1.1 x) = t.1.1 (u x)) ∧
    (∀ x : L, diagAction (code t.2.2) (t.1.1 x) = t.1.1 (restrictToL hL u hu φ x)))
  ((Finset.univ : Finset ({ ι : L →* DVec // Function.Injective ι } × H × H)).filter
    fun t =>
      (∀ x : L, diagAction (code t.2.1) (t.1.1 x) = t.1.1 (u x)) ∧
      (∀ x : L, diagAction (code t.2.2) (t.1.1 x) = t.1.1 (restrictToL hL u hu φ x))).card

/-- Helper: conjugation in `SemiG H code` on elements of `normalD H code` depends only on `g.right`. -/
lemma conj_inl_semiG {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (g : SemiG H code) (d : DVec) :
    g * SemidirectProduct.inl d * g⁻¹ =
      SemidirectProduct.inl (diagAction (code g.right) d) := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.inv_left, MonoidHom.comp_apply, mul_one]
    have h1 : diagAction (code g.right) ((diagAction (code g.right⁻¹)) g.left⁻¹) = g.left⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, MulAut.one_apply]
    rw [h1, mul_comm g.left (diagAction (code g.right) d), mul_assoc, mul_inv_cancel, mul_one]
  · simp

/-- `AutPair L u` is finite whenever `L` is finite. -/
lemma finite_autPair {L : Type} [Group L] [Fintype L] (u : MulAut L) : Finite (AutPair L u) := by
  have hfinD : Finite (DDeltaGroup L u) := by
    have hfinZ : Finite (Subgroup.zpowers u) := by
      have : Finite (MulAut L) :=
        Finite.of_injective (fun f : MulAut L => (f : L → L)) (fun _ _ h => MulEquiv.ext (congrFun h))
      exact Subtype.finite
    exact Finite.of_equiv (L × Subgroup.zpowers u)
      { toFun := fun p => ⟨p.1, p.2⟩
        invFun := fun g => (g.left, g.right)
        left_inv := fun _ => Prod.ext rfl rfl
        right_inv := fun _ => SemidirectProduct.ext rfl rfl }
  have hfinAut : Finite (MulAut (DDeltaGroup L u)) :=
    Finite.of_injective (fun f : MulAut (DDeltaGroup L u) => (f : DDeltaGroup L u → DDeltaGroup L u))
      (fun _ _ h => MulEquiv.ext (congrFun h))
  exact Subtype.finite

/-- Action of `H` on `normalD H code` via `diagAction.comp code`. -/
def actH_D {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) :
    H →* MulAut (normalD H code) where
  toFun h := (normalDEquiv H code).symm.trans ((diagAction (code h)).trans (normalDEquiv H code))
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    rcases x.2 with ⟨d, hd⟩
    have hl : (normalDEquiv H code).symm x = d := by change x.1.left = d; rw [← hd]; rfl
    change ((normalDEquiv H code) (diagAction (code 1) ((normalDEquiv H code).symm x)) : SemiG H code) = x.1
    rw [hl, map_one, map_one, MulAut.one_apply, ← hd]; rfl
  map_mul' h₁ h₂ := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    rcases x.2 with ⟨d, hd⟩
    have hl : (normalDEquiv H code).symm x = d := by change x.1.left = d; rw [← hd]; rfl
    change ((normalDEquiv H code) (diagAction (code (h₁ * h₂)) ((normalDEquiv H code).symm x)) : SemiG H code) =
      ((normalDEquiv H code) (diagAction (code h₁) ((normalDEquiv H code).symm
        ((normalDEquiv H code) (diagAction (code h₂) ((normalDEquiv H code).symm x))))) : SemiG H code)
    rw [hl, (normalDEquiv H code).symm_apply_apply, map_mul, map_mul, MulAut.mul_apply]

lemma actH_D_conj {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (h : H) (x : normalD H code) :
    ((actH_D code h x : normalD H code) : SemiG H code) =
      SemidirectProduct.inr h * (x : SemiG H code) * (SemidirectProduct.inr h)⁻¹ := by
  rcases x.2 with ⟨d, hd⟩
  have hx : (x : SemiG H code) = SemidirectProduct.inl d := hd.symm
  have hl : (normalDEquiv H code).symm x = d := by change x.1.left = d; rw [hx]; rfl
  rw [hx, conj_inl_semiG]
  change ((normalDEquiv H code) (diagAction (code h) ((normalDEquiv H code).symm x)) : SemiG H code) = _
  rw [hl]; rfl

lemma actG_eq_actH_D {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (g : SemiG H code) (x : normalD H code) :
    g * (x : SemiG H code) * g⁻¹ = ((actH_D code g.right x : normalD H code) : SemiG H code) := by
  rcases x.2 with ⟨d, hd⟩
  have hx : (x : SemiG H code) = SemidirectProduct.inl d := hd.symm
  have hl : (normalDEquiv H code).symm x = d := by change x.1.left = d; rw [hx]; rfl
  rw [hx, conj_inl_semiG]
  change SemidirectProduct.inl (diagAction (code g.right) d) =
    SemidirectProduct.inl (diagAction (code g.right) ((normalDEquiv H code).symm x))
  rw [hl]

/-- Normalizer of `P : Subgroup (normalD H code)` inside `H`. -/
def normH {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (P : Subgroup (normalD H code)) : Subgroup H where
  carrier := { h | P.map (actH_D code h).toMonoidHom = P }
  one_mem' := by
    change P.map (actH_D code 1).toMonoidHom = P
    rw [map_one]
    exact Subgroup.map_id P
  mul_mem' := fun {h₁ h₂} hh₁ hh₂ => by
    change P.map (actH_D code (h₁ * h₂)).toMonoidHom = P
    rw [map_mul]
    change P.map ((actH_D code h₁).toMonoidHom.comp (actH_D code h₂).toMonoidHom) = P
    rw [← Subgroup.map_map, hh₂, hh₁]
  inv_mem' := fun {h} hh => by
    change P.map (actH_D code h⁻¹).toMonoidHom = P
    have : h⁻¹ = h := inv_eq_of_mul_eq_one_right (hH2 h)
    rw [this]; exact hh

lemma conjSubgroup_iff_actH_D {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (g : SemiG H code) (P Q : Subgroup (normalD H code)) :
    conjSubgroup g (P.map (normalD H code).subtype) = Q.map (normalD H code).subtype ↔
      P.map (actH_D code g.right).toMonoidHom = Q := by
  constructor
  · intro h
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmem : ((actH_D code g.right x : normalD H code) : SemiG H code) ∈
          Q.map (normalD H code).subtype := by
        rw [← h, ← actG_eq_actH_D code g x]
        exact ⟨(x : SemiG H code), ⟨x, hx, rfl⟩, rfl⟩
      rcases hmem with ⟨z, hz, hzy⟩
      have hzeq : z = actH_D code g.right x := Subtype.ext hzy
      change actH_D code g.right x ∈ Q
      rwa [← hzeq]
    · intro hy
      have hmem : (y : SemiG H code) ∈ conjSubgroup g (P.map (normalD H code).subtype) :=
        h.symm ▸ ⟨y, hy, rfl⟩
      rcases hmem with ⟨_, ⟨x, hx, rfl⟩, hxy⟩
      have hxy' : ((actH_D code g.right x : normalD H code) : SemiG H code) = (y : SemiG H code) :=
        (actG_eq_actH_D code g x).symm.trans hxy
      exact ⟨x, hx, Subtype.ext hxy'⟩
  · intro h
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      change g * (x : SemiG H code) * g⁻¹ ∈ Q.map (normalD H code).subtype
      rw [actG_eq_actH_D code g x]
      refine ⟨actH_D code g.right x, ?_, rfl⟩
      rw [← h]; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ P.map (actH_D code g.right).toMonoidHom := h.symm ▸ hy
      rcases hy' with ⟨x, hx, rfl⟩
      refine ⟨(x : SemiG H code), ⟨x, hx, rfl⟩, ?_⟩
      change g * (x : SemiG H code) * g⁻¹ = ((actH_D code g.right x : normalD H code) : SemiG H code)
      exact actG_eq_actH_D code g x

lemma mem_centralizerH_iff_actH_D {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (P : Subgroup (normalD H code)) (h : H) :
    h ∈ centralizerH code (P.map (normalD H code).subtype) ↔ ∀ x ∈ P, actH_D code h x = x := by
  constructor
  · intro hh x hx
    apply Subtype.ext
    rw [actH_D_conj code h x]
    have hgx : (x : SemiG H code) ∈ P.map (normalD H code).subtype := ⟨x, hx, rfl⟩
    have hfix := hh (x : SemiG H code) hgx
    rcases x.2 with ⟨d, hd⟩
    have hx_eq : (x : SemiG H code) = SemidirectProduct.inl d := hd.symm
    rw [hx_eq, conj_inl_semiG]
    have hleft : (x : SemiG H code).left = d := by rw [hx_eq]; rfl
    rw [hleft] at hfix
    exact congrArg SemidirectProduct.inl hfix
  · intro hh g hg
    rcases hg with ⟨x, hx, rfl⟩
    have h1 := congrArg Subtype.val (hh x hx)
    rw [actH_D_conj code h x] at h1
    rcases x.2 with ⟨d, hd⟩
    have hx_eq : (x : SemiG H code) = SemidirectProduct.inl d := hd.symm
    rw [hx_eq, conj_inl_semiG] at h1
    have hleft : (x : SemiG H code).left = d := by rw [hx_eq]; rfl
    change diagAction (code h) (x : SemiG H code).left = (x : SemiG H code).left
    rw [hleft]
    exact SemidirectProduct.inl_injective h1

/-- Number of pairs `(h₁, h₂) ∈ H × H` implementing `u` and `restrictToL φ` via `π : L ≃* P`. -/
noncomputable def pairCountH {H : Type} [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3)
    (P : Subgroup (normalD H code)) (π : L ≃* P) (φ : AutPair L u) : ℕ :=
  letI := Classical.decPred (fun hh : H × H =>
    (∀ x : L, actH_D code hh.1 (π x).1 = (π (u x)).1) ∧
    (∀ x : L, actH_D code hh.2 (π x).1 = (π (restrictToL hL u hu φ x)).1))
  ((Finset.univ : Finset (H × H)).filter fun hh =>
    (∀ x : L, actH_D code hh.1 (π x).1 = (π (u x)).1) ∧
    (∀ x : L, actH_D code hh.2 (π x).1 = (π (restrictToL hL u hu φ x)).1)).card

lemma restrictToL_inl {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3) (φ : AutPair L u) (x : L) :
    φ.1 (SemidirectProduct.inl x) = SemidirectProduct.inl (restrictToL hL u hu φ x) := by
  apply SemidirectProduct.ext
  · rfl
  · obtain ⟨m, hm⟩ := hL x
    have hp1 : (φ.1 (SemidirectProduct.inl x)).right ^ (3 ^ m) = 1 := by
      have h1' : (SemidirectProduct.inl (G := Subgroup.zpowers u)
          (φ := (Subgroup.zpowers u).subtype) x) ^ (3 ^ m) = 1 := by
        rw [← map_pow, hm, map_one]
      simpa [map_pow, map_one] using
        congrArg (fun z => SemidirectProduct.rightHom (φ.1 z)) h1'
    have hp2 : (φ.1 (SemidirectProduct.inl x)).right ^ (orderOf u) = 1 := by
      apply Subtype.ext
      rcases (φ.1 (SemidirectProduct.inl x)).right.2 with ⟨m', hm'⟩
      simp only [Subgroup.coe_pow, Subgroup.coe_one, ← hm']
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hu.pow_right m)
        (orderOf_dvd_of_pow_eq_one hp2) (orderOf_dvd_of_pow_eq_one hp1))

lemma restrictToL_mul_apply {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3) (φ₁ φ₂ : AutPair L u) (x : L) :
    restrictToL hL u hu (φ₁ * φ₂) x = restrictToL hL u hu φ₁ (restrictToL hL u hu φ₂ x) := by
  change (φ₁.1 (φ₂.1 (SemidirectProduct.inl x))).left =
    (φ₁.1 (SemidirectProduct.inl (restrictToL hL u hu φ₂ x))).left
  rw [restrictToL_inl]

lemma restrictToL_inv_apply {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3) (φ : AutPair L u) (x : L) :
    restrictToL hL u hu φ⁻¹ (restrictToL hL u hu φ x) = x := by
  rw [← restrictToL_mul_apply, inv_mul_cancel]; rfl

lemma restrictToL_comm_u {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (hL_comm : ∀ a b : L, a * b = b * a)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3) (φ : AutPair L u) (x : L) :
    restrictToL hL u hu φ (u x) = u (restrictToL hL u hu φ x) := by
  rcases φ.2 with ⟨w, hw⟩
  have hconj_inl : ∀ z : L,
      SemidirectProduct.inl (u z) = pairGen u * SemidirectProduct.inl z * (pairGen u)⁻¹ := fun z => by
    apply SemidirectProduct.ext
    · simp [pairGen, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    · simp [pairGen]
  have hwr : ∀ z : L,
      (w * pairGen u * w⁻¹ * SemidirectProduct.inl z * (w * pairGen u * w⁻¹)⁻¹).left = u z := fun z => by
    have h1 : w * pairGen u * w⁻¹ =
        SemidirectProduct.inl (w.left * (u (w.left⁻¹))) * pairGen u := by
      apply SemidirectProduct.ext
      · simp only [pairGen, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
          SemidirectProduct.left_inr, SemidirectProduct.right_inr,
          SemidirectProduct.left_inl, SemidirectProduct.right_inl,
          SemidirectProduct.inv_left,
          mul_one, map_one, map_mul, MulAut.mul_apply]
        have hw_comm : w.right * ⟨u, Subgroup.mem_zpowers u⟩ =
            ⟨u, Subgroup.mem_zpowers u⟩ * w.right := by
          apply Subtype.ext
          rcases w.right.2 with ⟨m', hm'⟩
          change (w.right : MulAut L) * u = u * (w.right : MulAut L)
          rw [← hm', ← zpow_one_add, ← zpow_add_one, add_comm]
        have hright_eq : w.right * ⟨u, Subgroup.mem_zpowers u⟩ * w.right⁻¹ =
            ⟨u, Subgroup.mem_zpowers u⟩ := by
          rw [hw_comm, mul_inv_cancel_right]
        have hact : (Subgroup.zpowers u).subtype w.right
            ((Subgroup.zpowers u).subtype ⟨u, Subgroup.mem_zpowers u⟩
              ((Subgroup.zpowers u).subtype w.right⁻¹ w.left⁻¹)) = u (w.left⁻¹) := by
          rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul, hright_eq]; rfl
        rw [hact]
        simp
      · simp only [pairGen, SemidirectProduct.mul_right, SemidirectProduct.right_inr,
          SemidirectProduct.right_inl, SemidirectProduct.inv_right, one_mul]
        apply Subtype.ext
        rcases w.right.2 with ⟨m', hm'⟩
        change (w.right : MulAut L) * u * (w.right : MulAut L)⁻¹ = u
        rw [← hm']; group
    rw [h1]
    have h2 : ∀ d : L,
        (SemidirectProduct.inl d * pairGen u * SemidirectProduct.inl z *
          (SemidirectProduct.inl d * pairGen u)⁻¹).left = u z := fun d => by
      have hmul1 : SemidirectProduct.inl d * pairGen u * SemidirectProduct.inl z =
          SemidirectProduct.inl (d * u z) * pairGen u := by
        apply SemidirectProduct.ext
        · simp [pairGen, SemidirectProduct.mul_left]
        · simp [pairGen]
      rw [hmul1, mul_inv_rev, mul_assoc, ← mul_assoc (pairGen u), mul_inv_cancel,
        one_mul, ← map_inv, ← map_mul, SemidirectProduct.left_inl, hL_comm d (u z),
        mul_inv_cancel_right]
    exact h2 _
  have hstep := congrArg (fun q => (φ.1 q).left) (hconj_inl x)
  rw [map_mul, map_mul, map_inv, hw, restrictToL_inl hL u hu φ x] at hstep
  exact hstep.trans (hwr _)

lemma card_filter_actH_D_eq {H : Type} [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1)
    {L : Type} [Group L] (P : Subgroup (normalD H code))
    (π : L ≃* P) (α : L → L)
    [DecidablePred (fun h : H => ∀ x : L, actH_D code h (π x).1 = (π (α x)).1)]
    [Decidable (∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (α x)).1)]
    [Fintype (centralizerH code (P.map (normalD H code).subtype))] :
    ((Finset.univ : Finset H).filter fun h => ∀ x : L, actH_D code h (π x).1 = (π (α x)).1).card =
    if ∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (α x)).1 then
      Fintype.card (centralizerH code (P.map (normalD H code).subtype))
    else 0 := by
  by_cases hex : ∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (α x)).1
  · rw [if_pos hex]
    rcases hex with ⟨h₀, hh₀⟩
    let centH := centralizerH code (P.map (normalD H code).subtype)
    let emb : centH ↪ H := ⟨fun c => c.1 * h₀, fun c₁ c₂ h => Subtype.ext (mul_right_cancel h)⟩
    have hbij : ((Finset.univ : Finset H).filter fun h => ∀ x : L, actH_D code h (π x).1 = (π (α x)).1) =
        Finset.univ.map emb := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hh
        have hmem : h * h₀ ∈ centH := by
          rw [mem_centralizerH_iff_actH_D]
          intro y hy
          obtain ⟨x, hx⟩ := π.surjective ⟨y, hy⟩
          have hxy : (π x).1 = y := congrArg Subtype.val hx
          rw [← hxy, map_mul, MulAut.mul_apply, hh₀ x, ← hh x, ← MulAut.mul_apply,
            ← map_mul, hH2 h, map_one, MulAut.one_apply]
        refine ⟨⟨h * h₀, hmem⟩, ?_⟩
        change h * h₀ * h₀ = h
        rw [mul_assoc, hH2 h₀, mul_one]
      · rintro ⟨c, rfl⟩ x
        change actH_D code (c.1 * h₀) (π x).1 = (π (α x)).1
        rw [map_mul, MulAut.mul_apply, hh₀ x]
        exact (mem_centralizerH_iff_actH_D code P c.1).mp c.2 (π (α x)).1 (π (α x)).2
    rw [hbij, Finset.card_map, Finset.card_univ]
  · rw [if_neg hex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro h _ hh
    exact hex ⟨h, hh⟩

lemma stabAut_mem_iff_actH_D {k H : Type} [Field k] [CharP k 3]
    [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3)
    (P : Subgroup (normalD H code))
    (π : PSet 3 (k := k) (normalD H code) 1 P u) (φ : AutPair L u) :
    φ ∈ StabAut (k := k) (normalD H code) 1 P hL u hu π ↔
    ∃ h : H, ∀ x : L, actH_D code h (π.1 x).1 = (π.1 (restrictToL hL u hu φ x)).1 := by
  constructor
  · rintro ⟨g, _, _, hg⟩
    refine ⟨g.right, fun x => ?_⟩
    have h1 := hg x
    rw [actG_eq_actH_D code g (π.1 (restrictToL hL u hu φ x)).1] at h1
    have h2 : actH_D code g.right (π.1 (restrictToL hL u hu φ x)).1 = (π.1 x).1 := Subtype.ext h1
    have h3 := congrArg (actH_D code g.right) h2
    rw [← MulAut.mul_apply, ← map_mul, hH2 g.right, map_one, MulAut.one_apply] at h3
    exact h3.symm
  · rintro ⟨h, hh⟩
    refine ⟨SemidirectProduct.inr h, ?_, ?_, ?_⟩
    · rw [conjSubgroup_iff_actH_D]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, hx⟩ := π.1.surjective ⟨z, hz⟩
        have hxz : (π.1 x).1 = z := congrArg Subtype.val hx
        change actH_D code h z ∈ P
        rw [← hxz, hh x]
        exact (π.1 _).2
      · intro hy
        obtain ⟨x, hx⟩ := π.1.surjective ⟨y, hy⟩
        have hxy : (π.1 x).1 = y := congrArg Subtype.val hx
        refine ⟨(π.1 ((restrictToL hL u hu φ).symm x)).1, (π.1 _).2, ?_⟩
        change actH_D code h (π.1 ((restrictToL hL u hu φ).symm x)).1 = y
        rw [hh ((restrictToL hL u hu φ).symm x), (restrictToL hL u hu φ).apply_symm_apply, hxy]
    · rw [subpairBlock_normalD_eq_one code hH2 hcode P, conjAlg_one]
    · intro x
      rw [actG_eq_actH_D, SemidirectProduct.right_inr]
      apply congrArg Subtype.val
      have h3 := congrArg (actH_D code h) (hh x)
      rw [← MulAut.mul_apply, ← map_mul, hH2 h, map_one, MulAut.one_apply] at h3
      exact h3.symm

set_option maxHeartbeats 600000 in
/-- Orbit-stabilizer cardinality identity for `(N_G(P), Aut(L, u))` acting on `PSet 3 D 1 P u`. -/
lemma pSet_orbit_card_eq {k H : Type} [Field k] [CharP k 3]
    [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3)
    [Fintype (AutPair L u)]
    (P : Subgroup (normalD H code))
    [Fintype (normH code hH2 P)]
    [Fintype (centralizerH code (P.map (normalD H code).subtype))]
    [Fintype (PSet 3 (k := k) (normalD H code) 1 P u)]
    (r : Quotient (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu))
    [Fintype (StabAut (k := k) (normalD H code) 1 P hL u hu r.out)]
    [DecidablePred (fun π' : PSet 3 (k := k) (normalD H code) 1 P u =>
      Quotient.mk (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu) π' = r)] :
    ((Finset.univ : Finset (PSet 3 (k := k) (normalD H code) 1 P u)).filter fun π' =>
        Quotient.mk (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu) π' = r).card *
      (Fintype.card (centralizerH code (P.map (normalD H code).subtype)) *
        Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu r.out)) =
    Fintype.card (normH code hH2 P) * Fintype.card (AutPair L u) := by
  classical
  let π := r.out
  let centH := centralizerH code (P.map (normalD H code).subtype)
  let orbitFinset : Finset (PSet 3 (k := k) (normalD H code) 1 P u) :=
    Finset.univ.filter fun π' => Quotient.mk (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu) π' = r
  let conjP : normH code hH2 P →* MulAut P :=
    { toFun := fun h =>
        { toFun := fun x => ⟨actH_D code h.1 x.1,
            Eq.mp (congrArg (fun S : Subgroup (normalD H code) => actH_D code h.1 x.1 ∈ S) h.2)
              ⟨x.1, x.2, rfl⟩⟩
          invFun := fun x => ⟨actH_D code h.1 x.1,
            Eq.mp (congrArg (fun S : Subgroup (normalD H code) => actH_D code h.1 x.1 ∈ S) h.2)
              ⟨x.1, x.2, rfl⟩⟩
          left_inv := fun x => by
            apply Subtype.ext; dsimp only
            rw [← MulAut.mul_apply, ← map_mul, hH2 h.1, map_one, MulAut.one_apply]
          right_inv := fun x => by
            apply Subtype.ext; dsimp only
            rw [← MulAut.mul_apply, ← map_mul, hH2 h.1, map_one, MulAut.one_apply]
          map_mul' := fun x y => Subtype.ext (map_mul (actH_D code h.1) x.1 y.1) }
      map_one' := by
        apply MulEquiv.ext; intro x; apply Subtype.ext
        change actH_D code 1 x.1 = x.1
        rw [map_one, MulAut.one_apply]
      map_mul' := fun h₁ h₂ => by
        apply MulEquiv.ext; intro x; apply Subtype.ext
        change actH_D code (h₁.1 * h₂.1) x.1 = actH_D code h₁.1 (actH_D code h₂.1 x.1)
        rw [map_mul, MulAut.mul_apply] }
  have hL_comm : ∀ a b : L, a * b = b * a := fun a b => π.1.injective (by
    rw [map_mul, map_mul]; apply Subtype.ext; apply Subtype.ext
    rcases (π.1 a).1.2 with ⟨da, hda⟩; rcases (π.1 b).1.2 with ⟨db, hdb⟩
    change (π.1 a).1.1 * (π.1 b).1.1 = (π.1 b).1.1 * (π.1 a).1.1
    rw [← hda, ← hdb, ← map_mul, ← map_mul, mul_comm da db])
  let actMap : normH code hH2 P × AutPair L u → PSet 3 (k := k) (normalD H code) 1 P u := fun p =>
    ⟨(restrictToL hL u hu p.2).trans (π.1.trans (conjP p.1)), by
      rcases π.2 with ⟨g₀, hg₀1, _, hg₀⟩
      refine ⟨SemidirectProduct.inr g₀.right, ?_, ?_, ?_⟩
      · rw [conjSubgroup_iff_actH_D]
        exact (conjSubgroup_iff_actH_D code g₀ P P).mp hg₀1
      · rw [subpairBlock_normalD_eq_one code hH2 hcode P, conjAlg_one]
      · intro x
        change ((actH_D code p.1.1 (π.1 (restrictToL hL u hu p.2 (u x))).1 : normalD H code) : SemiG H code) = _
        rw [restrictToL_comm_u hL hL_comm u hu p.2 x, actG_eq_actH_D, SemidirectProduct.right_inr]
        change ((actH_D code p.1.1 (π.1 (u (restrictToL hL u hu p.2 x))).1 : normalD H code) : SemiG H code) =
          ((actH_D code g₀.right (actH_D code p.1.1 (π.1 (restrictToL hL u hu p.2 x)).1) :
            normalD H code) : SemiG H code)
        have hgx : ((π.1 (u (restrictToL hL u hu p.2 x)) : normalD H code) : SemiG H code) =
            ((actH_D code g₀.right (π.1 (restrictToL hL u hu p.2 x)).1 : normalD H code) : SemiG H code) := by
          rw [hg₀, actG_eq_actH_D]
        have hgx' : (π.1 (u (restrictToL hL u hu p.2 x))).1 =
            actH_D code g₀.right (π.1 (restrictToL hL u hu p.2 x)).1 := Subtype.ext hgx
        rw [hgx', ← MulAut.mul_apply, ← map_mul, mul_comm p.1.1 g₀.right, map_mul, MulAut.mul_apply]⟩
  have hsurj_orb : ∀ π' : PSet 3 (k := k) (normalD H code) 1 P u,
      π' ∈ orbitFinset ↔ ∃ p : normH code hH2 P × AutPair L u, actMap p = π' := by
    intro π'
    simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hq_iff : Quotient.mk (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu) π' = r ↔
        (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu).r π π' := by
      constructor
      · intro h; exact Quotient.exact ((Quotient.out_eq r).trans h.symm)
      · intro h; exact (Quotient.sound h).symm.trans (Quotient.out_eq r)
    rw [hq_iff]
    constructor
    · rintro ⟨g, φ, hg1, _, hπeq⟩
      have hgr : g.right ∈ normH code hH2 P := (conjSubgroup_iff_actH_D code g P P).mp hg1
      refine ⟨(⟨g.right, hgr⟩, φ), ?_⟩
      apply Subtype.ext; apply MulEquiv.ext; intro x
      apply Subtype.ext; apply Subtype.ext
      change ((actH_D code g.right (π.1 (restrictToL hL u hu φ x)).1 : normalD H code) : SemiG H code) =
        ((π'.1 x : normalD H code) : SemiG H code)
      rw [← actG_eq_actH_D code g]
      exact (hπeq x).symm
    · rintro ⟨⟨h, φ⟩, rfl⟩
      refine ⟨SemidirectProduct.inr h.1, φ, ?_, ?_, ?_⟩
      · rw [conjSubgroup_iff_actH_D]; exact h.2
      · rw [subpairBlock_normalD_eq_one code hH2 hcode P, conjAlg_one]
      · intro x
        rw [actG_eq_actH_D, SemidirectProduct.right_inr]
        rfl
  have hfiber_card : ∀ π' ∈ orbitFinset,
      ((Finset.univ : Finset (normH code hH2 P × AutPair L u)).filter fun p => actMap p = π').card =
        Fintype.card centH * Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) := by
    intro π' hπ'
    obtain ⟨⟨h₀, φ₀⟩, hact0⟩ := (hsurj_orb π').mp hπ'
    have hfib_iff : ∀ (p : normH code hH2 P × AutPair L u),
        actMap p = π' ↔
          p.2 * φ₀⁻¹ ∈ StabAut (k := k) (normalD H code) 1 P hL u hu π ∧
          ∀ x : L, actH_D code (p.1.1 * h₀.1) (π.1 (restrictToL hL u hu (p.2 * φ₀⁻¹) x)).1 = (π.1 x).1 := by
      intro ⟨h, φ⟩
      rw [← hact0]
      constructor
      · intro heq
        have hx : ∀ x : L, actH_D code h.1 (π.1 (restrictToL hL u hu φ x)).1 =
            actH_D code h₀.1 (π.1 (restrictToL hL u hu φ₀ x)).1 := fun x =>
          congrArg (fun q : PSet 3 (k := k) (normalD H code) 1 P u => (q.1 x).1) heq
        have hx' : ∀ x : L, actH_D code (h.1 * h₀.1) (π.1 (restrictToL hL u hu (φ * φ₀⁻¹) x)).1 = (π.1 x).1 := by
          intro x
          rw [map_mul, MulAut.mul_apply, restrictToL_mul_apply]
          have h1 := hx (restrictToL hL u hu φ₀⁻¹ x)
          have h2 := congrArg (actH_D code h₀.1) h1
          have h2_rhs : actH_D code h₀.1 (actH_D code h₀.1 (π.1 (restrictToL hL u hu φ₀ (restrictToL hL u hu φ₀⁻¹ x))).1) =
              (π.1 x).1 := by
            rw [← MulAut.mul_apply, ← map_mul, hH2 h₀.1, map_one, MulAut.one_apply,
              ← restrictToL_mul_apply, mul_inv_cancel]
            rfl
          have h2' : actH_D code h₀.1 (actH_D code h.1 (π.1 (restrictToL hL u hu φ (restrictToL hL u hu φ₀⁻¹ x))).1) =
              (π.1 x).1 := h2.trans h2_rhs
          rw [← MulAut.mul_apply, ← map_mul, mul_comm h.1 h₀.1, map_mul, MulAut.mul_apply]
          exact h2'
        refine ⟨⟨SemidirectProduct.inr (h.1 * h₀.1), ?_, ?_, ?_⟩, hx'⟩
        · rw [conjSubgroup_iff_actH_D]
          exact (normH code hH2 P).mul_mem h.2 h₀.2
        · rw [subpairBlock_normalD_eq_one code hH2 hcode P, conjAlg_one]
        · intro x
          rw [actG_eq_actH_D, SemidirectProduct.right_inr]
          exact congrArg Subtype.val (hx' x)
      · rintro ⟨_, hx'⟩
        apply Subtype.ext; apply MulEquiv.ext; intro x; apply Subtype.ext
        change actH_D code h.1 (π.1 (restrictToL hL u hu φ x)).1 =
          actH_D code h₀.1 (π.1 (restrictToL hL u hu φ₀ x)).1
        have h1 := hx' (restrictToL hL u hu φ₀ x)
        rw [restrictToL_mul_apply, restrictToL_inv_apply] at h1
        have h2 := congrArg (actH_D code h₀.1) h1
        rw [← MulAut.mul_apply, ← map_mul, mul_comm h.1 h₀.1, ← mul_assoc, hH2 h₀.1, one_mul] at h2
        exact h2
    have hex_h : ∀ ψ : StabAut (k := k) (normalD H code) 1 P hL u hu π,
        ∃ h : normH code hH2 P, ∀ x : L, actH_D code h.1 (π.1 (restrictToL hL u hu ψ.1 x)).1 = (π.1 x).1 := by
      intro ψ
      rcases ψ.2 with ⟨g, hg1, _, hg3⟩
      refine ⟨⟨g.right, (conjSubgroup_iff_actH_D code g P P).mp hg1⟩, fun x => ?_⟩
      apply Subtype.ext
      rw [← actG_eq_actH_D code g]
      exact hg3 x
    let chooseH : StabAut (k := k) (normalD H code) 1 P hL u hu π → normH code hH2 P :=
      fun ψ => Classical.choose (hex_h ψ)
    let hchooseH : ∀ ψ, ∀ x : L, actH_D code (chooseH ψ).1 (π.1 (restrictToL hL u hu ψ.1 x)).1 = (π.1 x).1 :=
      fun ψ => Classical.choose_spec (hex_h ψ)
    have hcent_le_norm : ∀ c : centH, c.1 ∈ normH code hH2 P := by
      intro c
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        change actH_D code c.1 z ∈ P
        rw [(mem_centralizerH_iff_actH_D code P c.1).mp c.2 z hz]; exact hz
      · intro hy
        exact ⟨y, hy, (mem_centralizerH_iff_actH_D code P c.1).mp c.2 y hy⟩
    let fibEmb : (centH × StabAut (k := k) (normalD H code) 1 P hL u hu π) ↪ (normH code hH2 P × AutPair L u) :=
      ⟨fun q =>
        (⟨q.1.1 * (chooseH q.2).1 * h₀.1,
          (normH code hH2 P).mul_mem ((normH code hH2 P).mul_mem (hcent_le_norm q.1) (chooseH q.2).2) h₀.2⟩,
         q.2.1 * φ₀), by
        rintro ⟨c₁, ψ₁⟩ ⟨c₂, ψ₂⟩ heq
        have h2 : ψ₁ = ψ₂ := Subtype.ext (mul_right_cancel (congrArg Prod.snd heq))
        subst h2
        have h1 : c₁.1 * (chooseH ψ₁).1 * h₀.1 = c₂.1 * (chooseH ψ₁).1 * h₀.1 :=
          congrArg (fun p : normH code hH2 P × AutPair L u => p.1.1) heq
        exact Prod.ext (Subtype.ext (mul_right_cancel (mul_right_cancel h1))) rfl⟩
    have hfib_eq : ((Finset.univ : Finset (normH code hH2 P × AutPair L u)).filter fun p => actMap p = π') =
        Finset.univ.map fibEmb := by
      ext ⟨h, φ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      rw [hfib_iff]
      constructor
      · rintro ⟨hmem, hx'⟩
        let ψ : StabAut (k := k) (normalD H code) 1 P hL u hu π := ⟨φ * φ₀⁻¹, hmem⟩
        have hc_mem : h.1 * h₀.1 * (chooseH ψ).1 ∈ centH := by
          rw [mem_centralizerH_iff_actH_D]
          intro y hy
          obtain ⟨x, hx⟩ := π.1.surjective ⟨y, hy⟩
          have hxy : (π.1 x).1 = y := congrArg Subtype.val hx
          rw [← hxy]
          have h1 := hx' ((restrictToL hL u hu ψ.1).symm x)
          have h2 := hchooseH ψ ((restrictToL hL u hu ψ.1).symm x)
          rw [(restrictToL hL u hu ψ.1).apply_symm_apply] at h1 h2
          rw [map_mul, MulAut.mul_apply, h2]
          have h3 := congrArg (actH_D code (h.1 * h₀.1)) h1
          have hsq : (h.1 * h₀.1) * (h.1 * h₀.1) = 1 := by
            rw [mul_assoc, ← mul_assoc h₀.1, mul_comm h₀.1 h.1, mul_assoc, hH2 h₀.1, mul_one, hH2 h.1]
          rw [← MulAut.mul_apply, ← map_mul, hsq, map_one, MulAut.one_apply] at h3
          exact h3.symm
        refine ⟨(⟨h.1 * h₀.1 * (chooseH ψ).1, hc_mem⟩, ψ), ?_⟩
        apply Prod.ext
        · apply Subtype.ext
          change h.1 * h₀.1 * (chooseH ψ).1 * (chooseH ψ).1 * h₀.1 = h.1
          rw [mul_assoc (h.1 * h₀.1), hH2 (chooseH ψ).1, mul_one, mul_assoc, hH2 h₀.1, mul_one]
        · change φ * φ₀⁻¹ * φ₀ = φ; group
      · rintro ⟨⟨c, ψ⟩, heq⟩
        have hφ : φ = ψ.1 * φ₀ := (congrArg Prod.snd heq).symm
        have hh : h.1 = c.1 * (chooseH ψ).1 * h₀.1 :=
          (congrArg (fun p : normH code hH2 P × AutPair L u => p.1.1) heq).symm
        subst hφ
        refine ⟨by simp [mul_assoc, ψ.2], fun x => ?_⟩
        have hpsi : ψ.1 * φ₀ * φ₀⁻¹ = ψ.1 := by group
        rw [hpsi, hh]
        have hmul : c.1 * (chooseH ψ).1 * h₀.1 * h₀.1 = c.1 * (chooseH ψ).1 := by
          rw [mul_assoc, hH2 h₀.1, mul_one]
        rw [hmul, map_mul, MulAut.mul_apply, hchooseH ψ x]
        exact (mem_centralizerH_iff_actH_D code P c.1).mp c.2 (π.1 x).1 (π.1 x).2
    rw [hfib_eq, Finset.card_map, Finset.card_univ, Fintype.card_prod]
  have hsum_fib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (normH code hH2 P × AutPair L u)))
    (t := orbitFinset) (f := actMap)
    (fun p _ => (hsurj_orb (actMap p)).mpr ⟨p, rfl⟩)
  rw [Finset.card_univ, Fintype.card_prod] at hsum_fib
  rw [Finset.sum_congr rfl (fun π' hπ' => hfiber_card π' hπ'),
    Finset.sum_const, smul_eq_mul] at hsum_fib
  convert hsum_fib.symm using 2

set_option maxHeartbeats 600000 in
/-- Step A: Inner sum over `(N_G(P), Aut(L, u))`-orbits on `PSet 3 D 1 P u`. -/
lemma inner_sum_pSet_orbit {k F H : Type} [Field k] [CharP k 3]
    [Field F] [CharZero F] [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    (L : Type) [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3)
    [Fintype (AutPair L u)]
    (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Module (MonoidAlgebra F (OutPair L u)) V]
    [IsScalarTower F (MonoidAlgebra F (OutPair L u)) V]
    (P : Subgroup (normalD H code))
    [Fintype (L ≃* P)]
    [Fintype (normH code hH2 P)]
    [Fintype (PSet 3 (k := k) (normalD H code) 1 P u)]
    [Fintype (Quotient (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu))] :
    (∑ r : Quotient (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu),
      (Module.finrank F
        (BalancedTensorSub F (PIMFixedSet 3 (k := k) (normalD H code) 1 P u r.out)
          (pimStabAction (normalD H code) 1 P hL u hu r.out)
          V (fun φ v => (MonoidAlgebra.single (QuotientGroup.mk φ.1 : OutPair L u) (1 : F)) • v)) : F)) =
    ((Fintype.card (normH code hH2 P) : F) * (Fintype.card (AutPair L u) : F))⁻¹ *
      ∑ π : L ≃* P, ∑ φ : AutPair L u,
        LinearMap.trace F V (autPairRep u V φ) * (pairCountH code hL u hu P π φ : F) := by
  classical
  let centH := centralizerH code (P.map (normalD H code).subtype)
  let _ : Fintype centH := Fintype.ofFinite _
  have hcardAut_ne : (Fintype.card (AutPair L u) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))
  have hcardN_ne : (Fintype.card (normH code hH2 P) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))
  have hterm_r : ∀ π : PSet 3 (k := k) (normalD H code) 1 P u,
      (Module.finrank F
        (BalancedTensorSub F (PIMFixedSet 3 (k := k) (normalD H code) 1 P u π)
          (pimStabAction (normalD H code) 1 P hL u hu π)
          V (fun φ v => (MonoidAlgebra.single (QuotientGroup.mk φ.1 : OutPair L u) (1 : F)) • v)) : F) =
      (Fintype.card centH : F) *
        ((Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F)⁻¹ *
          ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π, LinearMap.trace F V (autPairRep u V φ.1)) := by
    intro π
    obtain ⟨⟨ePIM⟩, _⟩ := pimClass_semiG_props (k := k) code hH2 hcode P
    have hUniv : PIMFixedSet 3 (k := k) (normalD H code) 1 P u π = Set.univ :=
      pimFixedSet_semiG_eq_univ code hH2 hcode P u π
    let _ : Fintype (PIMClass k (SemiG H code) (P.map (normalD H code).subtype)
        (subpairBlock 3 (k := k) (normalD H code) 1 P)) :=
      Fintype.ofEquiv centH ePIM.symm
    let _ : Fintype (PIMFixedSet 3 (k := k) (normalD H code) 1 P u π) := Fintype.ofFinite _
    let ρ_stab : StabAut (k := k) (normalD H code) 1 P hL u hu π →* (V →ₗ[F] V) :=
      (autPairRep u V).comp (StabAut (k := k) (normalD H code) 1 P hL u hu π).subtype
    have hfin := finrank_balancedTensorSub_trivial
      (S := PIMFixedSet 3 (k := k) (normalD H code) 1 P u π)
      (actX := pimStabAction (normalD H code) 1 P hL u hu π)
      (fun U φ => pimStabAction_semiG_eq_self code hH2 hcode P hL u hu π U φ)
      ρ_stab
    change (Module.finrank F
        (BalancedTensorSub F (PIMFixedSet 3 (k := k) (normalD H code) 1 P u π)
          (pimStabAction (normalD H code) 1 P hL u hu π)
          V (fun γ v => ρ_stab γ v)) : F) = _
    rw [hfin, Nat.cast_mul, finrank_quot_coinvSub_eq_avg_trace ρ_stab]
    congr 1
    have hcardS : Fintype.card (PIMFixedSet 3 (k := k) (normalD H code) 1 P u π) = Fintype.card centH := by
      have h1 : Fintype.card (PIMFixedSet 3 (k := k) (normalD H code) 1 P u π) =
          Fintype.card (PIMClass k (SemiG H code) (P.map (normalD H code).subtype)
            (subpairBlock 3 (k := k) (normalD H code) 1 P)) :=
        Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun U => ⟨U, hUniv.symm ▸ Set.mem_univ U⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, Fintype.card_congr ePIM]
    rw [hcardS]
  have hPSet_iff : ∀ π : L ≃* P,
      (∃ g : SemiG H code, conjSubgroup g (P.map (normalD H code).subtype) = P.map (normalD H code).subtype ∧
        conjAlg g (subpairBlock 3 (k := k) (normalD H code) 1 P) = subpairBlock 3 (k := k) (normalD H code) 1 P ∧
        ∀ x : L, ((π (u x) : normalD H code) : SemiG H code) = g * ((π x : normalD H code) : SemiG H code) * g⁻¹) ↔
      ∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (u x)).1 := by
    intro π
    constructor
    · rintro ⟨g, _, _, hg⟩
      refine ⟨g.right, fun x => ?_⟩
      apply Subtype.ext
      rw [← actG_eq_actH_D code g (π x).1]
      exact (hg x).symm
    · rintro ⟨h, hh⟩
      refine ⟨SemidirectProduct.inr h, ?_, ?_, ?_⟩
      · rw [conjSubgroup_iff_actH_D]
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨x, hx⟩ := π.surjective ⟨z, hz⟩
          have hxz : (π x).1 = z := congrArg Subtype.val hx
          change actH_D code h z ∈ P
          rw [← hxz, hh x]; exact (π (u x)).2
        · intro hy
          obtain ⟨x, hx⟩ := π.surjective ⟨y, hy⟩
          have hxy : (π x).1 = y := congrArg Subtype.val hx
          refine ⟨(π (u.symm x)).1, (π (u.symm x)).2, ?_⟩
          change actH_D code h (π (u.symm x)).1 = y
          rw [hh (u.symm x), u.apply_symm_apply, hxy]
      · rw [subpairBlock_normalD_eq_one code hH2 hcode P, conjAlg_one]
      · intro x
        rw [actG_eq_actH_D, SemidirectProduct.right_inr, hh x]
  have hprod_filter : ∀ (π : L ≃* P) (φ : AutPair L u),
      (pairCountH code hL u hu P π φ : F) =
      (((Finset.univ : Finset H).filter fun h => ∀ x : L, actH_D code h (π x).1 = (π (u x)).1).card : F) *
      (((Finset.univ : Finset H).filter fun h =>
        ∀ x : L, actH_D code h (π x).1 = (π (restrictToL hL u hu φ x)).1).card : F) := by
    intro π φ
    unfold pairCountH
    rw [← Nat.cast_mul, ← Finset.card_product]
    congr 2
    ext ⟨h₁, h₂⟩
    simp [Finset.mem_product]
  have hRHS_pset :
      (∑ π : L ≃* P, ∑ φ : AutPair L u,
        LinearMap.trace F V (autPairRep u V φ) * (pairCountH code hL u hu P π φ : F)) =
      (Fintype.card centH : F) ^ 2 *
        ∑ π : PSet 3 (k := k) (normalD H code) 1 P u,
          ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π,
            LinearMap.trace F V (autPairRep u V φ.1) := by
    simp_rw [hprod_filter, card_filter_actH_D_eq code hH2 P]
    have hsub : ∀ π : PSet 3 (k := k) (normalD H code) 1 P u,
        (∑ φ : AutPair L u,
          LinearMap.trace F V (autPairRep u V φ) *
            ((Fintype.card centH : F) *
              ((if ∃ h : H, ∀ x : L, actH_D code h (π.1 x).1 = (π.1 (restrictToL hL u hu φ x)).1
                then Fintype.card centH else 0 : ℕ) : F))) =
        (Fintype.card centH : F) ^ 2 *
          ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π,
            LinearMap.trace F V (autPairRep u V φ.1) := by
      intro π
      rw [Finset.mul_sum]
      have h1 : (∑ φ : AutPair L u,
          LinearMap.trace F V (autPairRep u V φ) *
            ((Fintype.card centH : F) *
              ((if ∃ h : H, ∀ x : L, actH_D code h (π.1 x).1 = (π.1 (restrictToL hL u hu φ x)).1
                then Fintype.card centH else 0 : ℕ) : F))) =
          ∑ φ ∈ (Finset.univ : Finset (AutPair L u)).filter (fun φ =>
              φ ∈ StabAut (k := k) (normalD H code) 1 P hL u hu π),
            (Fintype.card centH : F) ^ 2 * LinearMap.trace F V (autPairRep u V φ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro φ _
        by_cases hmem : φ ∈ StabAut (k := k) (normalD H code) 1 P hL u hu π
        · rw [if_pos hmem, if_pos ((stabAut_mem_iff_actH_D code hH2 hcode hL u hu P π φ).mp hmem)]
          ring
        · rw [if_neg hmem, if_neg (fun h => hmem ((stabAut_mem_iff_actH_D code hH2 hcode hL u hu P π φ).mpr h))]
          simp
      rw [h1]
      refine Finset.sum_bij (fun φ hφ => ⟨φ, (Finset.mem_filter.mp hφ).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun φ _ => ⟨φ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hLHS_filt : (∑ π : L ≃* P, ∑ φ : AutPair L u,
          LinearMap.trace F V (autPairRep u V φ) *
            (((if ∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (u x)).1
               then Fintype.card centH else 0 : ℕ) : F) *
             ((if ∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (restrictToL hL u hu φ x)).1
               then Fintype.card centH else 0 : ℕ) : F))) =
        ∑ π ∈ (Finset.univ : Finset (L ≃* P)).filter (fun π =>
            ∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (u x)).1),
          ∑ φ : AutPair L u,
            LinearMap.trace F V (autPairRep u V φ) *
              ((Fintype.card centH : F) *
               ((if ∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (restrictToL hL u hu φ x)).1
                 then Fintype.card centH else 0 : ℕ) : F)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro π _
      by_cases hex : ∃ h : H, ∀ x : L, actH_D code h (π x).1 = (π (u x)).1
      · simp [hex]
      · simp [hex]
    rw [hLHS_filt, Finset.mul_sum]
    refine Finset.sum_bij (fun π hπ => (⟨π, (hPSet_iff π).mpr (Finset.mem_filter.mp hπ).2⟩ :
        PSet 3 (k := k) (normalD H code) 1 P u))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun π _ => ⟨π.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPSet_iff π.1).mp π.2⟩, Subtype.ext rfl⟩)
      (fun π hπ => hsub ⟨π, (hPSet_iff π).mpr (Finset.mem_filter.mp hπ).2⟩)
  rw [hRHS_pset]
  have horbit_eq : ∀ r : Quotient (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu),
      let π := r.out
      let orbitFinset : Finset (PSet 3 (k := k) (normalD H code) 1 P u) :=
        Finset.univ.filter fun π' => Quotient.mk (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu) π' = r
      (Fintype.card centH : F) *
        ((Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F)⁻¹ *
          ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π, LinearMap.trace F V (autPairRep u V φ.1)) =
      ((Fintype.card (normH code hH2 P) : F) * (Fintype.card (AutPair L u) : F))⁻¹ *
        ((Fintype.card centH : F) ^ 2 *
          ∑ π' ∈ orbitFinset,
            ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π', LinearMap.trace F V (autPairRep u V φ.1)) := by
    intro r π orbitFinset
    have hconst_tr : ∀ π' ∈ orbitFinset,
        (∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π', LinearMap.trace F V (autPairRep u V φ.1)) =
          ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π, LinearMap.trace F V (autPairRep u V φ.1) := by
      intro π' hπ'
      have hrel : (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu).r π π' := by
        have hq : Quotient.mk (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu) π =
            Quotient.mk (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu) π' := by
          rw [Quotient.out_eq, (Finset.mem_filter.mp hπ').2]
        exact Quotient.exact hq
      rcases hrel with ⟨g, ψ, _, _, hπeq⟩
      have hconj_stab : ∀ φ : AutPair L u,
          φ ∈ StabAut (k := k) (normalD H code) 1 P hL u hu π' ↔
          ψ * φ * ψ⁻¹ ∈ StabAut (k := k) (normalD H code) 1 P hL u hu π := by
        intro φ
        rw [stabAut_mem_iff_actH_D code hH2 hcode hL u hu P π',
          stabAut_mem_iff_actH_D code hH2 hcode hL u hu P π]
        have hπeq' : ∀ x : L, (π'.1 x).1 = actH_D code g.right (π.1 (restrictToL hL u hu ψ x)).1 := fun x => by
          apply Subtype.ext
          rw [← actG_eq_actH_D code g]
          exact hπeq x
        constructor
        · rintro ⟨h, hh⟩
          refine ⟨h, fun x => ?_⟩
          have h1 := hh (restrictToL hL u hu ψ⁻¹ x)
          rw [hπeq', hπeq', ← restrictToL_mul_apply, mul_inv_cancel] at h1
          have h2 := congrArg (actH_D code g.right) h1
          have h2_lhs : actH_D code g.right (actH_D code h (actH_D code g.right (π.1 (restrictToL hL u hu 1 x)).1)) =
              actH_D code h (π.1 x).1 := by
            rw [← MulAut.mul_apply, ← map_mul, mul_comm g.right h, ← MulAut.mul_apply, ← map_mul,
              mul_assoc, hH2 g.right, mul_one]
            rfl
          have h2_rhs : actH_D code g.right (actH_D code g.right
              (π.1 (restrictToL hL u hu ψ (restrictToL hL u hu φ (restrictToL hL u hu ψ⁻¹ x)))).1) =
              (π.1 (restrictToL hL u hu (ψ * φ * ψ⁻¹) x)).1 := by
            rw [← MulAut.mul_apply, ← map_mul, hH2 g.right, map_one, MulAut.one_apply,
              restrictToL_mul_apply, restrictToL_mul_apply]
          exact h2_lhs.symm.trans (h2.trans h2_rhs)
        · rintro ⟨h, hh⟩
          refine ⟨h, fun x => ?_⟩
          rw [hπeq', hπeq', ← MulAut.mul_apply, ← map_mul, mul_comm h g.right, map_mul, MulAut.mul_apply]
          congr 1
          have h1 := hh (restrictToL hL u hu ψ x)
          rw [restrictToL_mul_apply, restrictToL_mul_apply, restrictToL_inv_apply] at h1
          exact h1
      let eStab : StabAut (k := k) (normalD H code) 1 P hL u hu π' ≃
          StabAut (k := k) (normalD H code) 1 P hL u hu π :=
        { toFun := fun φ => ⟨ψ * φ.1 * ψ⁻¹, (hconj_stab φ.1).mp φ.2⟩
          invFun := fun φ => ⟨ψ⁻¹ * φ.1 * ψ, (hconj_stab (ψ⁻¹ * φ.1 * ψ)).mpr (by group; exact φ.2)⟩
          left_inv := fun φ => by apply Subtype.ext; dsimp only; group
          right_inv := fun φ => by apply Subtype.ext; dsimp only; group }
      rw [← Equiv.sum_comp eStab.symm]
      apply Finset.sum_congr rfl
      intro φ _
      change LinearMap.trace F V (autPairRep u V (ψ⁻¹ * φ.1 * ψ)) = _
      have htr := trace_autPairRep_conj (F := F) u V ψ⁻¹ φ.1
      simpa [inv_inv] using htr
    have horbit_card := pSet_orbit_card_eq (k := k) code hH2 hcode hL u hu P r
    rw [Finset.sum_congr rfl (fun π' hπ' => hconst_tr π' hπ'), Finset.sum_const, nsmul_eq_mul]
    have horb_F : (orbitFinset.card : F) * ((Fintype.card centH : F) *
        (Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F)) =
        (Fintype.card (normH code hH2 P) : F) * (Fintype.card (AutPair L u) : F) := by
      exact_mod_cast horbit_card
    have hcardStab_ne : (Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))
    have hfactor : (Fintype.card centH : F) * (Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F)⁻¹ =
        ((Fintype.card (normH code hH2 P) : F) * (Fintype.card (AutPair L u) : F))⁻¹ *
          ((Fintype.card centH : F) ^ 2 * (orbitFinset.card : F)) := by
      symm
      rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hcardN_ne hcardAut_ne)]
      have hmul : (Fintype.card (normH code hH2 P) : F) * (Fintype.card (AutPair L u) : F) *
          ((Fintype.card centH : F) * (Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F)⁻¹) =
          ((orbitFinset.card : F) * ((Fintype.card centH : F) *
            (Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F))) *
          ((Fintype.card centH : F) * (Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F)⁻¹) := by
        rw [horb_F]
      rw [hmul]
      field_simp [hcardStab_ne]
    calc (Fintype.card centH : F) *
          ((Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F)⁻¹ *
            ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π, LinearMap.trace F V (autPairRep u V φ.1))
        = ((Fintype.card centH : F) * (Fintype.card (StabAut (k := k) (normalD H code) 1 P hL u hu π) : F)⁻¹) *
            ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π, LinearMap.trace F V (autPairRep u V φ.1) := by ring
      _ = ((Fintype.card (normH code hH2 P) : F) * (Fintype.card (AutPair L u) : F))⁻¹ *
            ((Fintype.card centH : F) ^ 2 *
              ((orbitFinset.card : F) *
                ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π, LinearMap.trace F V (autPairRep u V φ.1))) := by
          rw [hfactor]; ring
  simp_rw [hterm_r, horbit_eq]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  exact (Finset.sum_fiberwise Finset.univ
    (fun π : PSet 3 (k := k) (normalD H code) 1 P u =>
      Quotient.mk (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu) π)
    (fun π : PSet 3 (k := k) (normalD H code) 1 P u =>
      ∑ φ : StabAut (k := k) (normalD H code) 1 P hL u hu π, LinearMap.trace F V (autPairRep u V φ.1)))

set_option maxHeartbeats 600000 in
/-- Master trace-counting formula for `blockMultiplicity` on `SemiG H code`. -/
lemma blockMultiplicity_semiG_eq_trace_sum {k F H : Type} [Field k] [CharP k 3]
    [Field F] [CharZero F] [CommGroup H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    (L : Type) [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3)
    [Fintype (AutPair L u)]
    (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Module (MonoidAlgebra F (OutPair L u)) V]
    [IsScalarTower F (MonoidAlgebra F (OutPair L u)) V] :
    (blockMultiplicity 3 (k := k) (F := F) (normalD H code) 1 L hL u hu V : F) =
      ((Fintype.card H : F) * (Fintype.card (AutPair L u) : F))⁻¹ *
        ∑ φ : AutPair L u,
          LinearMap.trace F V (autPairRep u V φ) *
            (countTriples code hL u hu φ : F) := by
  classical
  have hcardH_ne : (Fintype.card H : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))
  have hcardAut_ne : (Fintype.card (AutPair L u) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))
  have hfinIso : ∀ P : Subgroup (normalD H code), Finite (L ≃* P) := fun P =>
    Finite.of_injective (fun f : L ≃* P => (f : L → P)) (fun _ _ h => MulEquiv.ext (congrFun h))
  let instIso : ∀ P : Subgroup (normalD H code), Fintype (L ≃* P) := fun P =>
    letI := hfinIso P; Fintype.ofFinite (L ≃* P)
  let instNorm : ∀ P : Subgroup (normalD H code), Fintype (normH code hH2 P) := fun P => Fintype.ofFinite _
  let F_sub : Subgroup (normalD H code) → F := fun P =>
    letI := instIso P
    ∑ π : L ≃* P, ∑ φ : AutPair L u,
      LinearMap.trace F V (autPairRep u V φ) * (pairCountH code hL u hu P π φ : F)
  unfold blockMultiplicity
  rw [Nat.cast_sum]
  let _ : Fintype (Subgroup (normalD H code)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (fusionClassSetoid 3 (k := k) (normalD H code) 1)) :=
    Quotient.fintype (fusionClassSetoid 3 (k := k) (normalD H code) 1)
  have hLHS_congr :
      (∑ q : Quotient (fusionClassSetoid 3 (k := k) (normalD H code) 1),
        let P := q.out
        letI : Finite (PSet 3 (k := k) (normalD H code) 1 P u) := by
          have : Finite (L ≃* P) := Finite.of_injective (fun f : L ≃* P => (f : L → P))
            (fun _ _ h => MulEquiv.ext (congrFun h))
          exact Subtype.finite
        letI : Fintype (PSet 3 (k := k) (normalD H code) 1 P u) := Fintype.ofFinite _
        letI := Classical.decRel (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu).r
        letI : Fintype (Quotient (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu)) :=
          Quotient.fintype (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu)
        ((∑ r : Quotient (pSetOrbitSetoid (k := k) (normalD H code) 1 P hL u hu),
          Module.finrank F
            (BalancedTensorSub F (PIMFixedSet 3 (k := k) (normalD H code) 1 P u r.out)
              (pimStabAction (normalD H code) 1 P hL u hu r.out)
              V (fun φ v => (MonoidAlgebra.single (QuotientGroup.mk φ.1 : OutPair L u) (1 : F)) • v)) : ℕ) : F)) =
      ∑ q : Quotient (fusionClassSetoid 3 (k := k) (normalD H code) 1),
        (@Fintype.card (normH code hH2 q.out) (instNorm q.out) * (Fintype.card (AutPair L u) : F))⁻¹ *
          F_sub q.out := by
    apply Finset.sum_congr rfl
    intro q _
    dsimp only
    rw [Nat.cast_sum]
    let _ := instIso q.out
    let _ := instNorm q.out
    let _ : Finite (PSet 3 (k := k) (normalD H code) 1 q.out u) := Subtype.finite
    let _ : Fintype (PSet 3 (k := k) (normalD H code) 1 q.out u) := Fintype.ofFinite _
    let _ : Fintype (Quotient (pSetOrbitSetoid (k := k) (normalD H code) 1 q.out hL u hu)) :=
      Quotient.fintype _
    convert inner_sum_pSet_orbit (k := k) (F := F) code hH2 hcode L hL u hu V q.out
  trans (∑ q : Quotient (fusionClassSetoid 3 (k := k) (normalD H code) 1),
      (@Fintype.card (normH code hH2 q.out) (instNorm q.out) * (Fintype.card (AutPair L u) : F))⁻¹ *
        F_sub q.out)
  · convert hLHS_congr
  have hfusion_iff : ∀ P Q : Subgroup (normalD H code),
      (fusionClassSetoid 3 (k := k) (normalD H code) 1).r P Q ↔ ∃ h : H, P.map (actH_D code h).toMonoidHom = Q := by
    intro P Q
    constructor
    · rintro ⟨g, hg1, _⟩
      exact ⟨g.right, (conjSubgroup_iff_actH_D code g P Q).mp hg1⟩
    · rintro ⟨h, hh⟩
      refine ⟨SemidirectProduct.inr h, (conjSubgroup_iff_actH_D code _ P Q).mpr hh, ?_⟩
      rw [subpairBlock_normalD_eq_one code hH2 hcode P,
        subpairBlock_normalD_eq_one code hH2 hcode Q, conjAlg_one]
  have hF_sub_const : ∀ P Q : Subgroup (normalD H code),
      (fusionClassSetoid 3 (k := k) (normalD H code) 1).r P Q → F_sub P = F_sub Q := by
    intro P Q hr
    obtain ⟨h, hh⟩ := (hfusion_iff P Q).mp hr
    let _ := instIso P
    let _ := instIso Q
    let ePQ : P ≃* Q :=
      { toFun := fun x => ⟨actH_D code h x.1, by
          have hx : actH_D code h x.1 ∈ P.map (actH_D code h).toMonoidHom := ⟨x.1, x.2, rfl⟩
          exact hh ▸ hx⟩
        invFun := fun y => ⟨actH_D code h y.1, by
          have hy : y.1 ∈ P.map (actH_D code h).toMonoidHom := hh.symm ▸ y.2
          rcases hy with ⟨x, hx, hxy⟩
          change actH_D code h y.1 ∈ P
          have hxy' : actH_D code h x = y.1 := hxy
          rw [← hxy', ← MulAut.mul_apply, ← map_mul, hH2 h, map_one, MulAut.one_apply]
          exact hx⟩
        left_inv := fun x => by
          apply Subtype.ext; dsimp only
          rw [← MulAut.mul_apply, ← map_mul, hH2 h, map_one, MulAut.one_apply]
        right_inv := fun y => by
          apply Subtype.ext; dsimp only
          rw [← MulAut.mul_apply, ← map_mul, hH2 h, map_one, MulAut.one_apply]
        map_mul' := fun x y => Subtype.ext (map_mul (actH_D code h) x.1 y.1) }
    let eIso : (L ≃* P) ≃ (L ≃* Q) :=
      { toFun := fun π => π.trans ePQ
        invFun := fun π => π.trans ePQ.symm
        left_inv := fun π => by apply MulEquiv.ext; intro x; simp [MulEquiv.trans_apply]
        right_inv := fun π => by apply MulEquiv.ext; intro x; simp [MulEquiv.trans_apply] }
    dsimp only [F_sub]
    rw [← Equiv.sum_comp eIso]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro φ _
    congr 2
    unfold pairCountH
    rw [Finset.card_filter, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro hh _
    have hcomm : ∀ (h' : H) (x y : L),
        actH_D code h' ((eIso π) x).1 = ((eIso π) y).1 ↔ actH_D code h' (π x).1 = (π y).1 := by
      intro h' x y
      change actH_D code h' (actH_D code h (π x).1) = actH_D code h (π y).1 ↔ _
      rw [← MulAut.mul_apply, ← map_mul, mul_comm h' h, map_mul, MulAut.mul_apply]
      exact (actH_D code h).injective.eq_iff
    by_cases hc : (∀ x : L, actH_D code hh.1 (π x).1 = (π (u x)).1) ∧
        (∀ x : L, actH_D code hh.2 (π x).1 = (π (restrictToL hL u hu φ x)).1)
    · rw [if_pos hc, if_pos ⟨fun x => (hcomm hh.1 x (u x)).mpr (hc.1 x),
        fun x => (hcomm hh.2 x (restrictToL hL u hu φ x)).mpr (hc.2 x)⟩]
    · rw [if_neg hc, if_neg (fun h' => hc ⟨fun x => (hcomm hh.1 x (u x)).mp (h'.1 x),
        fun x => (hcomm hh.2 x (restrictToL hL u hu φ x)).mp (h'.2 x)⟩)]
  have horb_sub_eq : ∀ q : Quotient (fusionClassSetoid 3 (k := k) (normalD H code) 1),
      let P := q.out
      let orbP : Finset (Subgroup (normalD H code)) :=
        Finset.univ.filter fun Q => Quotient.mk (fusionClassSetoid 3 (k := k) (normalD H code) 1) Q = q
      (@Fintype.card (normH code hH2 P) (instNorm P) * (Fintype.card (AutPair L u) : F))⁻¹ * F_sub P =
      ((Fintype.card H : F) * (Fintype.card (AutPair L u) : F))⁻¹ * ∑ Q ∈ orbP, F_sub Q := by
    intro q P orbP
    let _ := instNorm P
    have hcardN_ne : (Fintype.card (normH code hH2 P) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))
    have hconst : ∀ Q ∈ orbP, F_sub Q = F_sub P := fun Q hQ => by
      have hrel : (fusionClassSetoid 3 (k := k) (normalD H code) 1).r Q P :=
        Quotient.exact ((Finset.mem_filter.mp hQ).2.trans (Quotient.out_eq q).symm)
      exact hF_sub_const Q P hrel
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have horb_card : orbP.card * Fintype.card (normH code hH2 P) = Fintype.card H := by
      let fMap : H → Subgroup (normalD H code) := fun h => P.map (actH_D code h).toMonoidHom
      have hmem_orb : ∀ Q : Subgroup (normalD H code), Q ∈ orbP ↔ ∃ h : H, fMap h = Q := by
        intro Q
        simp only [orbP, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          exact (hfusion_iff P Q).mp (Quotient.exact ((Quotient.out_eq q).trans hq.symm))
        · rintro ⟨h, rfl⟩
          exact (Quotient.sound ((hfusion_iff P (fMap h)).mpr ⟨h, rfl⟩)).symm.trans (Quotient.out_eq q)
      have hfib : ∀ Q ∈ orbP, ((Finset.univ : Finset H).filter fun h => fMap h = Q).card =
          Fintype.card (normH code hH2 P) := by
        intro Q hQ
        obtain ⟨h₀, rfl⟩ := (hmem_orb Q).mp hQ
        let embN : normH code hH2 P ↪ H := ⟨fun c => h₀ * c.1, fun c₁ c₂ h => Subtype.ext (mul_left_cancel h)⟩
        have heq : ((Finset.univ : Finset H).filter fun h => fMap h = fMap h₀) =
            Finset.univ.map embN := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hh
            have hmem : h₀ * h ∈ normH code hH2 P := by
              change P.map (actH_D code (h₀ * h)).toMonoidHom = P
              rw [map_mul]
              change P.map ((actH_D code h₀).toMonoidHom.comp (actH_D code h).toMonoidHom) = P
              rw [← Subgroup.map_map]
              change (fMap h).map (actH_D code h₀).toMonoidHom = P
              rw [hh]
              change (P.map (actH_D code h₀).toMonoidHom).map (actH_D code h₀).toMonoidHom = P
              rw [Subgroup.map_map]
              have hcomp : (actH_D code h₀).toMonoidHom.comp (actH_D code h₀).toMonoidHom =
                  MonoidHom.id (normalD H code) := by
                apply MonoidHom.ext; intro x
                change actH_D code h₀ (actH_D code h₀ x) = x
                rw [← MulAut.mul_apply, ← map_mul, hH2 h₀, map_one, MulAut.one_apply]
              rw [hcomp, Subgroup.map_id]
            refine ⟨⟨h₀ * h, hmem⟩, ?_⟩
            change h₀ * (h₀ * h) = h
            rw [← mul_assoc, hH2 h₀, one_mul]
          · rintro ⟨c, rfl⟩
            change P.map (actH_D code (h₀ * c.1)).toMonoidHom = P.map (actH_D code h₀).toMonoidHom
            rw [map_mul]
            change P.map ((actH_D code h₀).toMonoidHom.comp (actH_D code c.1).toMonoidHom) = _
            rw [← Subgroup.map_map, c.2]
        rw [heq, Finset.card_map, Finset.card_univ]
      have hsum := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset H)) (t := orbP) (f := fMap)
        (fun h _ => (hmem_orb (fMap h)).mpr ⟨h, rfl⟩)
      rw [Finset.card_univ, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
      exact hsum.symm
    have horb_F : (orbP.card : F) * (Fintype.card (normH code hH2 P) : F) = (Fintype.card H : F) := by
      exact_mod_cast horb_card
    field_simp [hcardN_ne, hcardH_ne, hcardAut_ne]
    linear_combination -(F_sub P) * horb_F
  simp_rw [horb_sub_eq]
  rw [← Finset.mul_sum]
  congr 1
  have hfib_D : (∑ q : Quotient (fusionClassSetoid 3 (k := k) (normalD H code) 1),
      ∑ Q ∈ Finset.univ.filter (fun Q => Quotient.mk (fusionClassSetoid 3 (k := k) (normalD H code) 1) Q = q), F_sub Q) =
      ∑ P : Subgroup (normalD H code), F_sub P :=
    Finset.sum_fiberwise Finset.univ (fun P : Subgroup (normalD H code) =>
      Quotient.mk (fusionClassSetoid 3 (k := k) (normalD H code) 1) P) F_sub
  rw [hfib_D]
  let _ : Finite (L →* DVec) :=
    Finite.of_injective (fun f : L →* DVec => (f : L → DVec)) (fun _ _ h => MonoidHom.ext (congrFun h))
  let _ : Fintype { ι : L →* DVec // Function.Injective ι } := Fintype.ofFinite _
  let eInj : (Σ P : Subgroup (normalD H code), L ≃* P) ≃ { ι : L →* DVec // Function.Injective ι } :=
    { toFun := fun s =>
        ⟨((normalDEquiv H code).symm.toMonoidHom.comp s.1.subtype).comp s.2.toMonoidHom,
          (normalDEquiv H code).symm.injective.comp (Subtype.val_injective.comp s.2.injective)⟩
      invFun := fun ι =>
        let f : L →* normalD H code := (normalDEquiv H code).toMonoidHom.comp ι.1
        ⟨f.range, MulEquiv.ofBijective f.rangeRestrict
          ⟨fun a b h => ι.2 ((normalDEquiv H code).injective (congrArg Subtype.val h)),
           fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩⟩
      left_inv := fun ⟨P, π⟩ => by
        have hP : (((normalDEquiv H code).toMonoidHom.comp
            (((normalDEquiv H code).symm.toMonoidHom.comp P.subtype).comp π.toMonoidHom)).range) = P := by
          ext y
          simp only [MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.apply_symm_apply]
          constructor
          · rintro ⟨x, rfl⟩; exact (π x).2
          · intro hy; obtain ⟨x, hx⟩ := π.surjective ⟨y, hy⟩; exact ⟨x, congrArg Subtype.val hx⟩
        have hheq : ∀ (Q : Subgroup (normalD H code)) (hQ : Q = P) (π₁ : L ≃* Q) (π₂ : L ≃* P),
            (∀ x, (π₁ x : normalD H code) = (π₂ x : normalD H code)) → HEq π₁ π₂ := by
          intro Q hQ π₁ π₂ h; subst hQ; exact heq_of_eq (MulEquiv.ext fun x => Subtype.ext (h x))
        refine Sigma.ext hP (hheq _ hP _ _ fun x => ?_)
        change (normalDEquiv H code) ((normalDEquiv H code).symm (π x).1) = (π x).1
        exact (normalDEquiv H code).apply_symm_apply _
      right_inv := fun ι => by
        apply Subtype.ext; apply MonoidHom.ext; intro x
        change (normalDEquiv H code).symm ((normalDEquiv H code) (ι.1 x)) = ι.1 x
        exact (normalDEquiv H code).symm_apply_apply _ }
  let _ : ∀ P : Subgroup (normalD H code), Fintype (L ≃* P) := instIso
  have hsum_sigma : (∑ P : Subgroup (normalD H code), F_sub P) =
      ∑ φ : AutPair L u,
        LinearMap.trace F V (autPairRep u V φ) *
          ∑ s : (Σ P : Subgroup (normalD H code), L ≃* P),
            (pairCountH code hL u hu s.1 s.2 φ : F) := by
    let term : (Σ P : Subgroup (normalD H code), L ≃* P) → F := fun s =>
      ∑ φ : AutPair L u, LinearMap.trace F V (autPairRep u V φ) * (pairCountH code hL u hu s.1 s.2 φ : F)
    have h1 : (∑ P : Subgroup (normalD H code), F_sub P) =
        ∑ s : (Σ P : Subgroup (normalD H code), L ≃* P), term s :=
      (Fintype.sum_sigma term).symm
    rw [h1]
    dsimp only [term]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro φ _
    rw [← Finset.mul_sum]
  rw [hsum_sigma]
  apply Finset.sum_congr rfl
  intro φ _
  congr 1
  rw [← Equiv.sum_comp eInj.symm]
  unfold countTriples pairCountH
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ι _
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro hh _
  have hcond : ((∀ x : L, actH_D code hh.1 ((eInj.symm ι).2 x).1 = ((eInj.symm ι).2 (u x)).1) ∧
      (∀ x : L, actH_D code hh.2 ((eInj.symm ι).2 x).1 = ((eInj.symm ι).2 (restrictToL hL u hu φ x)).1)) ↔
      ((∀ x : L, diagAction (code hh.1) (ι.1 x) = ι.1 (u x)) ∧
       (∀ x : L, diagAction (code hh.2) (ι.1 x) = ι.1 (restrictToL hL u hu φ x))) := by
    have hstep : ∀ (h : H) (x y : L),
        actH_D code h ((eInj.symm ι).2 x).1 = ((eInj.symm ι).2 y).1 ↔
        diagAction (code h) (ι.1 x) = ι.1 y := by
      intro h x y
      change (normalDEquiv H code) (diagAction (code h) ((normalDEquiv H code).symm ((eInj.symm ι).2 x).1)) =
          ((eInj.symm ι).2 y).1 ↔ _
      have heval : ∀ z : L, ((eInj.symm ι).2 z).1 = normalDEquiv H code (ι.1 z) := fun _ => rfl
      rw [heval x, heval y, (normalDEquiv H code).symm_apply_apply]
      exact (normalDEquiv H code).injective.eq_iff
    simp only [hstep]
  by_cases hc : (∀ x : L, actH_D code hh.1 ((eInj.symm ι).2 x).1 = ((eInj.symm ι).2 (u x)).1) ∧
      (∀ x : L, actH_D code hh.2 ((eInj.symm ι).2 x).1 = ((eInj.symm ι).2 (restrictToL hL u hu φ x)).1)
  · rw [if_pos hc, if_pos (hcond.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (hcond.mpr h'))]

/-- Number of injective homomorphisms `ι : L →* DVec` intertwining `(u, φ|_L)` with
two binary vectors `(w₁, w₂)`. -/
noncomputable def injCount (w₁ w₂ : Fin 16 → ZMod 2)
    {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3) (φ : AutPair L u) : ℕ :=
  letI := Classical.decEq L
  letI : Finite (L →* DVec) :=
    Finite.of_injective (fun f : L →* DVec => (f : L → DVec)) (fun _ _ h => MonoidHom.ext (congrFun h))
  letI : Fintype { ι : L →* DVec // Function.Injective ι } := Fintype.ofFinite _
  letI := Classical.decPred (fun ι : { ι : L →* DVec // Function.Injective ι } =>
    (∀ x : L, diagMulAut w₁ (ι.1 x) = ι.1 (u x)) ∧
    (∀ x : L, diagMulAut w₂ (ι.1 x) = ι.1 (restrictToL hL u hu φ x)))
  ((Finset.univ : Finset { ι : L →* DVec // Function.Injective ι }).filter
    fun ι =>
      (∀ x : L, diagMulAut w₁ (ι.1 x) = ι.1 (u x)) ∧
      (∀ x : L, diagMulAut w₂ (ι.1 x) = ι.1 (restrictToL hL u hu φ x))).card

/-- If two pairs of binary vectors have the same `jointProfile`, there is a coordinate
permutation transforming one pair into the other. -/
lemma exists_perm_of_jointProfile_eq {w₁ w₂ w₁' w₂' : Fin 16 → ZMod 2}
    (h : jointProfile w₁ w₂ = jointProfile w₁' w₂') :
    ∃ σ : Equiv.Perm (Fin 16), (∀ i, w₁' (σ i) = w₁ i) ∧ (∀ i, w₂' (σ i) = w₂ i) := by
  simp only [jointProfile, Prod.mk.injEq] at h
  rcases h with ⟨h00, h01, h10, h11⟩
  let S : ZMod 2 → ZMod 2 → Finset (Fin 16) := fun a b =>
    Finset.univ.filter fun i : Fin 16 => w₁ i = a ∧ w₂ i = b
  let S' : ZMod 2 → ZMod 2 → Finset (Fin 16) := fun a b =>
    Finset.univ.filter fun i : Fin 16 => w₁' i = a ∧ w₂' i = b
  have hcard : ∀ a b : ZMod 2, (S a b).card = (S' a b).card := by
    intro a b
    have h01' : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01' a with rfl | rfl <;> rcases h01' b with rfl | rfl
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  let e : ∀ a b : ZMod 2, (S a b : Type) ≃ (S' a b : Type) := fun a b =>
    Fintype.equivOfCardEq (by simp [hcard a b])
  let σ_fun : Fin 16 → Fin 16 := fun i => (e (w₁ i) (w₂ i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, rfl⟩⟩).1
  let σ_inv : Fin 16 → Fin 16 := fun j => ((e (w₁' j) (w₂' j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl, rfl⟩⟩).1
  have hprop : ∀ i : Fin 16, w₁' (σ_fun i) = w₁ i ∧ w₂' (σ_fun i) = w₂ i := fun i =>
    (Finset.mem_filter.mp (e (w₁ i) (w₂ i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, rfl⟩⟩).2).2
  have hprop_inv : ∀ j : Fin 16, w₁ (σ_inv j) = w₁' j ∧ w₂ (σ_inv j) = w₂' j := fun j =>
    (Finset.mem_filter.mp ((e (w₁' j) (w₂' j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl, rfl⟩⟩).2).2
  refine ⟨{
    toFun := σ_fun
    invFun := σ_inv
    left_inv := fun i => by
      have hp := hprop i
      change ((e (w₁' (σ_fun i)) (w₂' (σ_fun i))).symm ⟨σ_fun i, _⟩).1 = i
      have heq : ∀ (a₁ b₁ a₂ b₂ : ZMod 2) (h1 : a₁ = a₂) (h2 : b₁ = b₂)
          (x : S' a₁ b₁) (y : S' a₂ b₂), x.1 = y.1 →
          ((e a₁ b₁).symm x).1 = ((e a₂ b₂).symm y).1 := by
        intro a₁ b₁ a₂ b₂ h1 h2 x y hxy
        subst h1; subst h2
        have : x = y := Subtype.ext hxy
        rw [this]
      rw [heq _ _ (w₁ i) (w₂ i) hp.1 hp.2 _ (e (w₁ i) (w₂ i) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, rfl⟩⟩) rfl]
      simp
    right_inv := fun j => by
      have hp := hprop_inv j
      change (e (w₁ (σ_inv j)) (w₂ (σ_inv j)) ⟨σ_inv j, _⟩).1 = j
      have heq : ∀ (a₁ b₁ a₂ b₂ : ZMod 2) (h1 : a₁ = a₂) (h2 : b₁ = b₂)
          (x : S a₁ b₁) (y : S a₂ b₂), x.1 = y.1 →
          (e a₁ b₁ x).1 = (e a₂ b₂ y).1 := by
        intro a₁ b₁ a₂ b₂ h1 h2 x y hxy
        subst h1; subst h2
        have : x = y := Subtype.ext hxy
        rw [this]
      rw [heq _ _ (w₁' j) (w₂' j) hp.1 hp.2 _ ((e (w₁' j) (w₂' j)).symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl, rfl⟩⟩) rfl]
      simp }, fun i => (hprop i).1, fun i => (hprop i).2⟩

/-- `injCount` depends only on `jointProfile w₁ w₂`. -/
lemma injCount_eq_of_jointProfile_eq {w₁ w₂ w₁' w₂' : Fin 16 → ZMod 2}
    (h : jointProfile w₁ w₂ = jointProfile w₁' w₂')
    {L : Type} [Group L] [Fintype L] (hL : IsPGroup 3 L)
    (u : MulAut L) (hu : Nat.Coprime (orderOf u) 3) (φ : AutPair L u) :
    injCount w₁ w₂ hL u hu φ = injCount w₁' w₂' hL u hu φ := by
  classical
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_of_jointProfile_eq h
  let permD : MulAut DVec :=
    { toFun := fun d => Multiplicative.ofAdd (fun j => Multiplicative.toAdd d (σ.symm j))
      invFun := fun d => Multiplicative.ofAdd (fun i => Multiplicative.toAdd d (σ i))
      left_inv := fun d => by apply Multiplicative.toAdd.injective; ext i; simp
      right_inv := fun d => by apply Multiplicative.toAdd.injective; ext j; simp
      map_mul' := fun x y => by apply Multiplicative.toAdd.injective; ext j; simp }
  have hconj : ∀ (w w' : Fin 16 → ZMod 2), (∀ i, w' (σ i) = w i) →
      ∀ d : DVec, permD (diagMulAut w d) = diagMulAut w' (permD d) := by
    intro w w' hw d
    apply Multiplicative.toAdd.injective
    ext j
    change sign3 (w (σ.symm j)) * Multiplicative.toAdd d (σ.symm j) =
      sign3 (w' j) * Multiplicative.toAdd d (σ.symm j)
    have : w' j = w (σ.symm j) := by simpa using hw (σ.symm j)
    rw [this]
  unfold injCount
  let _ : Finite (L →* DVec) :=
    Finite.of_injective (fun f : L →* DVec => (f : L → DVec)) (fun _ _ h => MonoidHom.ext (congrFun h))
  let _ : Fintype { ι : L →* DVec // Function.Injective ι } := Fintype.ofFinite _
  let eMap : { ι : L →* DVec // Function.Injective ι } ≃ { ι : L →* DVec // Function.Injective ι } :=
    { toFun := fun ι => ⟨permD.toMonoidHom.comp ι.1, permD.injective.comp ι.2⟩
      invFun := fun ι => ⟨permD.symm.toMonoidHom.comp ι.1, permD.symm.injective.comp ι.2⟩
      left_inv := fun ι => by apply Subtype.ext; ext x; simp
      right_inv := fun ι => by apply Subtype.ext; ext x; simp }
  rw [Finset.card_filter, Finset.card_filter]
  conv_rhs => rw [← Equiv.sum_comp eMap]
  apply Finset.sum_congr rfl
  intro ι _
  have hiff : ((∀ x : L, diagMulAut w₁ (ι.1 x) = ι.1 (u x)) ∧
      (∀ x : L, diagMulAut w₂ (ι.1 x) = ι.1 (restrictToL hL u hu φ x))) ↔
      ((∀ x : L, diagMulAut w₁' ((eMap ι).1 x) = (eMap ι).1 (u x)) ∧
       (∀ x : L, diagMulAut w₂' ((eMap ι).1 x) = (eMap ι).1 (restrictToL hL u hu φ x))) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun x => by change diagMulAut w₁' (permD (ι.1 x)) = permD (ι.1 (u x)); rw [← hconj w₁ w₁' hσ1, h1 x],
             fun x => by change diagMulAut w₂' (permD (ι.1 x)) = permD (ι.1 (restrictToL hL u hu φ x)); rw [← hconj w₂ w₂' hσ2, h2 x]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun x => permD.injective (by rw [hconj w₁ w₁' hσ1]; exact h1 x),
             fun x => permD.injective (by rw [hconj w₂ w₂' hσ2]; exact h2 x)⟩
  by_cases hcond : (∀ x : L, diagMulAut w₁ (ι.1 x) = ι.1 (u x)) ∧
      (∀ x : L, diagMulAut w₂ (ι.1 x) = ι.1 (restrictToL hL u hu φ x))
  · rw [if_pos hcond, if_pos (hiff.mp hcond)]
  · rw [if_neg hcond, if_neg (fun h' => hcond (hiff.mpr h'))]

/-- Two semidirect products `SemiG H₁ code₁` and `SemiG H₂ code₂` whose codes have identical
genus-2 (biweight) enumerators are functorially equivalent over `F`! -/
theorem functoriallyEquivalent_semiG {k F H₁ H₂ : Type}
    [Field k] [CharP k 3] [Field F] [CharZero F]
    [CommGroup H₁] [Fintype H₁] [CommGroup H₂] [Fintype H₂]
    (code₁ : H₁ →* Multiplicative (Fin 16 → ZMod 2))
    (code₂ : H₂ →* Multiplicative (Fin 16 → ZMod 2))
    (hH1_2 : ∀ h : H₁, h * h = 1) (hH2_2 : ∀ h : H₂, h * h = 1)
    (hcode₁ : Function.Injective code₁) (hcode₂ : Function.Injective code₂)
    (hcard : Fintype.card H₁ = Fintype.card H₂)
    (hbiwt : ∀ q : ℕ × ℕ × ℕ × ℕ,
      ((Finset.univ : Finset (H₁ × H₁)).filter fun p =>
        jointProfile (Multiplicative.toAdd (code₁ p.1)) (Multiplicative.toAdd (code₁ p.2)) = q).card =
      ((Finset.univ : Finset (H₂ × H₂)).filter fun p =>
        jointProfile (Multiplicative.toAdd (code₂ p.1)) (Multiplicative.toAdd (code₂ p.2)) = q).card) :
    FunctoriallyEquivalent 3 k F (SemiG H₁ code₁) (SemiG H₂ code₂)
      (normalD H₁ code₁) 1 (normalD H₂ code₂) 1 := by
  classical
  intro L _ _ hL u hu V _ _ _ _ _ _
  have _ : Finite (AutPair L u) := finite_autPair u
  let _ : Fintype (AutPair L u) := Fintype.ofFinite (AutPair L u)
  apply Nat.cast_injective (R := F)
  rw [blockMultiplicity_semiG_eq_trace_sum (k := k) (F := F) code₁ hH1_2 hcode₁ L hL u hu V,
    blockMultiplicity_semiG_eq_trace_sum (k := k) (F := F) code₂ hH2_2 hcode₂ L hL u hu V, hcard]
  congr 1
  apply Finset.sum_congr rfl
  intro φ _
  congr 2
  -- Show `countTriples code₁ hL u hu φ = countTriples code₂ hL u hu φ`
  have hcount_sum : ∀ {H : Type} [Group H] [Fintype H]
      (code : H →* Multiplicative (Fin 16 → ZMod 2)),
      countTriples code hL u hu φ =
        ∑ p : H × H, injCount (Multiplicative.toAdd (code p.1)) (Multiplicative.toAdd (code p.2)) hL u hu φ := by
    intro H _ _ code
    let _ : Finite (L →* DVec) :=
      Finite.of_injective (fun f : L →* DVec => (f : L → DVec)) (fun _ _ h => MonoidHom.ext (congrFun h))
    let _ : Fintype { ι : L →* DVec // Function.Injective ι } := Fintype.ofFinite _
    unfold countTriples injCount
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.card_filter]
    rfl
  rw [hcount_sum code₁, hcount_sum code₂]
  -- Group both sums by `q = jointProfile (code p.1) (code p.2)` over their combined image
  let f₁ : H₁ × H₁ → ℕ × ℕ × ℕ × ℕ := fun p =>
    jointProfile (Multiplicative.toAdd (code₁ p.1)) (Multiplicative.toAdd (code₁ p.2))
  let f₂ : H₂ × H₂ → ℕ × ℕ × ℕ × ℕ := fun p =>
    jointProfile (Multiplicative.toAdd (code₂ p.1)) (Multiplicative.toAdd (code₂ p.2))
  let Qset : Finset (ℕ × ℕ × ℕ × ℕ) := Finset.univ.image f₁ ∪ Finset.univ.image f₂
  rw [← Finset.sum_fiberwise_of_maps_to (g := f₁) (t := Qset)
        (fun p _ => Finset.mem_union_left _ (Finset.mem_image_of_mem f₁ (Finset.mem_univ p))),
    ← Finset.sum_fiberwise_of_maps_to (g := f₂) (t := Qset)
        (fun p _ => Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ (Finset.mem_univ p)))]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hne1 : ((Finset.univ : Finset (H₁ × H₁)).filter fun p => f₁ p = q).Nonempty
  · have hne2 : ((Finset.univ : Finset (H₂ × H₂)).filter fun p => f₂ p = q).Nonempty := by
      rw [← Finset.card_pos, ← hbiwt q, Finset.card_pos]
      exact hne1
    rcases hne1 with ⟨p₁, hp₁⟩
    rcases hne2 with ⟨p₂, hp₂⟩
    have hjp1 : f₁ p₁ = q := (Finset.mem_filter.mp hp₁).2
    have hval1 : ∀ p ∈ (Finset.univ : Finset (H₁ × H₁)).filter (fun p => f₁ p = q),
        injCount (Multiplicative.toAdd (code₁ p.1)) (Multiplicative.toAdd (code₁ p.2)) hL u hu φ =
        injCount (Multiplicative.toAdd (code₁ p₁.1)) (Multiplicative.toAdd (code₁ p₁.2)) hL u hu φ :=
      fun p hp => injCount_eq_of_jointProfile_eq ((Finset.mem_filter.mp hp).2.trans hjp1.symm) hL u hu φ
    have hval2 : ∀ p ∈ (Finset.univ : Finset (H₂ × H₂)).filter (fun p => f₂ p = q),
        injCount (Multiplicative.toAdd (code₂ p.1)) (Multiplicative.toAdd (code₂ p.2)) hL u hu φ =
        injCount (Multiplicative.toAdd (code₁ p₁.1)) (Multiplicative.toAdd (code₁ p₁.2)) hL u hu φ :=
      fun p hp => injCount_eq_of_jointProfile_eq ((Finset.mem_filter.mp hp).2.trans hjp1.symm) hL u hu φ
    rw [Finset.sum_congr rfl hval1, Finset.sum_congr rfl hval2,
      Finset.sum_const, Finset.sum_const, hbiwt q]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne1
    have hne2 : ((Finset.univ : Finset (H₂ × H₂)).filter fun p => f₂ p = q) = ∅ := by
      rw [← Finset.card_eq_zero, ← hbiwt q, hne1, Finset.card_empty]
    rw [hne1, hne2]
    simp

/-! ### Part 6: Concrete counterexample (`G1 = DVec ⋊ H1`, `G2 = DVec ⋊ H2`) and non-isomorphic fusion systems -/

/-- Multiplicative group `H1 ≅ (ZMod 2)^8` parametrizing `e_8 ⊕ e_8`. -/
abbrev H1 : Type := Multiplicative Code1Idx

/-- Multiplicative group `H2 ≅ (ZMod 2)^8` parametrizing `d_{16}^+`. -/
abbrev H2 : Type := Multiplicative Code2Idx

/-- Code embedding `H1 →* (ZMod 2)^16` for `e_8 ⊕ e_8`. -/
def code1Hom : H1 →* Multiplicative (Fin 16 → ZMod 2) where
  toFun x := Multiplicative.ofAdd (code1 (Multiplicative.toAdd x))
  map_one' := by
    change Multiplicative.ofAdd (code1 0) = Multiplicative.ofAdd 0
    rw [code1_zero]
  map_mul' x y := by
    change Multiplicative.ofAdd (code1 (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (code1 (Multiplicative.toAdd x) + code1 (Multiplicative.toAdd y))
    rw [code1_add]

/-- Code embedding `H2 →* (ZMod 2)^16` for `d_{16}^+`. -/
def code2Hom : H2 →* Multiplicative (Fin 16 → ZMod 2) where
  toFun x := Multiplicative.ofAdd (code2 (Multiplicative.toAdd x))
  map_one' := by
    change Multiplicative.ofAdd (code2 0) = Multiplicative.ofAdd 0
    rw [code2_zero]
  map_mul' x y := by
    change Multiplicative.ofAdd (code2 (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (code2 (Multiplicative.toAdd x) + code2 (Multiplicative.toAdd y))
    rw [code2_add]

lemma hH1_2 : ∀ h : H1, h * h = 1 := by
  intro h
  change Multiplicative.ofAdd (Multiplicative.toAdd h + Multiplicative.toAdd h) = Multiplicative.ofAdd 0
  congr 1
  apply Prod.ext <;> ext i <;> exact CharTwo.add_self_eq_zero _

lemma hH2_2 : ∀ h : H2, h * h = 1 := by
  intro h
  change Multiplicative.ofAdd (Multiplicative.toAdd h + Multiplicative.toAdd h) = Multiplicative.ofAdd 0
  congr 1
  apply Prod.ext
  · ext i; exact CharTwo.add_self_eq_zero _
  · exact CharTwo.add_self_eq_zero _

lemma code1Hom_injective : Function.Injective code1Hom :=
  fun _ _ h => Multiplicative.toAdd.injective (code1_injective (Multiplicative.ofAdd.injective h))

lemma code2Hom_injective : Function.Injective code2Hom :=
  fun _ _ h => Multiplicative.toAdd.injective (code2_injective (Multiplicative.ofAdd.injective h))

lemma card_H1_eq_card_H2 : Fintype.card H1 = Fintype.card H2 := by
  rw [Fintype.card_congr (Multiplicative.toAdd : H1 ≃ Code1Idx),
    Fintype.card_congr (Multiplicative.toAdd : H2 ≃ Code2Idx)]
  simp [Code1Idx, Code2Idx]

lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, (h a).mp ha.2⟩
  · intro _ _ _ _ heq
    exact e.injective heq
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (h (e.symm b)).mpr (by simpa using hb.2)⟩

lemma biweight_H1_H2 : ∀ q : ℕ × ℕ × ℕ × ℕ,
    ((Finset.univ : Finset (H1 × H1)).filter fun p =>
      jointProfile (Multiplicative.toAdd (code1Hom p.1)) (Multiplicative.toAdd (code1Hom p.2)) = q).card =
    ((Finset.univ : Finset (H2 × H2)).filter fun p =>
      jointProfile (Multiplicative.toAdd (code2Hom p.1)) (Multiplicative.toAdd (code2Hom p.2)) = q).card := by
  intro q
  have h1 := card_filter_equiv
    (Equiv.prodCongr (Multiplicative.toAdd : H1 ≃ Code1Idx) (Multiplicative.toAdd : H1 ≃ Code1Idx))
    (fun p : H1 × H1 => jointProfile (Multiplicative.toAdd (code1Hom p.1)) (Multiplicative.toAdd (code1Hom p.2)) = q)
    (fun p : Code1Idx × Code1Idx => jointProfile (code1 p.1) (code1 p.2) = q)
    (fun _ => Iff.rfl)
  have h2 := card_filter_equiv
    (Equiv.prodCongr (Multiplicative.toAdd : H2 ≃ Code2Idx) (Multiplicative.toAdd : H2 ≃ Code2Idx))
    (fun p : H2 × H2 => jointProfile (Multiplicative.toAdd (code2Hom p.1)) (Multiplicative.toAdd (code2Hom p.2)) = q)
    (fun p : Code2Idx × Code2Idx => jointProfile (code2 p.1) (code2 p.2) = q)
    (fun _ => Iff.rfl)
  rw [h1, h2]
  exact biweight_eq q

/-- Automorphism of `⊤ ≤ normalD H code` induced by conjugation by `h : H`. -/
def topActH {H : Type} [Group H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2)) (h : H) :
    (⊤ : Subgroup (normalD H code)) →* (⊤ : Subgroup (normalD H code)) where
  toFun x := ⟨actH_D code h x.1, trivial⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma isFusionHom_top_of_actH {k H : Type} [Field k] [CharP k 3] [Group H] [Fintype H]
    (code : H →* Multiplicative (Fin 16 → ZMod 2))
    (hH2 : ∀ h : H, h * h = 1) (hcode : Function.Injective code)
    {P : Subgroup (normalD H code)} (hP : P = ⊤) (h : H)
    (φ : P →* P) (hφ : ∀ x : P, (φ x).1 = actH_D code h x.1) :
    IsFusionHom 3 (k := k) (normalD H code) 1 φ := by
  refine ⟨SemidirectProduct.inr h, fun x => ?_, fun eP eQ heP heQ => ?_⟩
  · rw [actG_eq_actH_D, SemidirectProduct.right_inr, hφ x]
  · have h1 : eP = 1 := brauerPairLe_snd_eq_one code hH2 hcode heP
    have h2 : eQ = 1 := brauerPairLe_snd_eq_one code hH2 hcode heQ
    subst h1; subst h2
    rw [conjAlg_one]
    have hconj : conjSubgroup (SemidirectProduct.inr h) (P.map (normalD H code).subtype) =
        P.map (normalD H code).subtype := by
      rw [conjSubgroup_iff_actH_D, SemidirectProduct.right_inr, hP]
      ext y
      simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
      exact ⟨(actH_D code h).symm y, (actH_D code h).apply_symm_apply y⟩
    rw [hconj]
    exact Relation.ReflTransGen.refl

lemma mulAut_diagMulAut_basisD (β : MulAut DVec) (c : Fin 16 → ZMod 2) (j i : Fin 16) :
    Multiplicative.toAdd (β (diagMulAut c (basisD j))) i =
      sign3 (c j) * Multiplicative.toAdd (β (basisD j)) i := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (c j) with hc | hc
  · have hfix : diagMulAut c (basisD j) = basisD j := by
      apply Multiplicative.toAdd.injective; ext m
      change sign3 (c m) * Pi.single (M := fun _ => ZMod 3) j (1 : ZMod 3) m =
        Pi.single (M := fun _ => ZMod 3) j (1 : ZMod 3) m
      by_cases hm : m = j
      · subst hm; simp [hc, sign3_zero]
      · simp [hm]
    rw [hfix, hc, sign3_zero, one_mul]
  · have hinv : diagMulAut c (basisD j) = (basisD j)⁻¹ := by
      apply Multiplicative.toAdd.injective; ext m
      change sign3 (c m) * Pi.single (M := fun _ => ZMod 3) j (1 : ZMod 3) m =
        -(Pi.single (M := fun _ => ZMod 3) j (1 : ZMod 3) m)
      by_cases hm : m = j
      · subst hm; simp [hc, sign3_one]
      · simp [hm]
    rw [hinv, map_inv, hc, sign3_one, neg_one_mul]
    rfl

/-- The block fusion systems of `G1 = DVec ⋊ H1` and `G2 = DVec ⋊ H2` are NOT isomorphic. -/
theorem not_isomorphicFusionSystems_G1_G2 {k : Type} [Field k] [CharP k 3] :
    ¬ IsomorphicFusionSystems 3 (k := k) (normalD H1 code1Hom) 1 (normalD H2 code2Hom) 1 := by
  rintro ⟨α, hα⟩
  let β : MulAut DVec := (normalDEquiv H1 code1Hom).trans (α.trans (normalDEquiv H2 code2Hom).symm)
  have htop_map : (⊤ : Subgroup (normalD H1 code1Hom)).map α.toMonoidHom = ⊤ := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨α.symm y, α.apply_symm_apply y⟩
  have hfwd : ∀ x : Code1Idx, ∃ y : Code2Idx,
      ∀ v : DVec, β (diagMulAut (code1 x) v) = diagMulAut (code2 y) (β v) := by
    intro x
    let φ := topActH code1Hom (Multiplicative.ofAdd x)
    have h1 : IsFusionHom 3 (k := k) (normalD H1 code1Hom) 1 φ :=
      isFusionHom_top_of_actH code1Hom hH1_2 code1Hom_injective rfl _ φ (fun _ => rfl)
    obtain ⟨g, hg, _⟩ := (hα ⊤ ⊤ φ).mp h1
    refine ⟨Multiplicative.toAdd g.right, fun v => ?_⟩
    let d1 : normalD H1 code1Hom := normalDEquiv H1 code1Hom v
    let d2 : normalD H2 code2Hom := α d1
    have hd2_mem : d2 ∈ (⊤ : Subgroup (normalD H1 code1Hom)).map α.toMonoidHom := ⟨d1, trivial, rfl⟩
    have hgv := hg ⟨d2, hd2_mem⟩
    rw [actG_eq_actH_D] at hgv
    have hgv' : (transportSubgroupHom α φ ⟨d2, hd2_mem⟩).1 = actH_D code2Hom g.right d2 := Subtype.ext hgv
    have hlhs : (transportSubgroupHom α φ ⟨d2, hd2_mem⟩).1 =
        α (actH_D code1Hom (Multiplicative.ofAdd x) d1) := by
      change α (actH_D code1Hom (Multiplicative.ofAdd x) (α.symm d2)) = _
      simp [d2]
    rw [hlhs] at hgv'
    have hres := congrArg (normalDEquiv H2 code2Hom).symm hgv'
    change β (diagMulAut (code1 x) v) = diagMulAut (code2 (Multiplicative.toAdd g.right)) (β v)
    have hleft : (normalDEquiv H2 code2Hom).symm (α (actH_D code1Hom (Multiplicative.ofAdd x) d1)) =
        β (diagMulAut (code1 x) v) := by
      change (normalDEquiv H2 code2Hom).symm (α ((normalDEquiv H1 code1Hom)
        (diagAction (code1Hom (Multiplicative.ofAdd x)) ((normalDEquiv H1 code1Hom).symm d1)))) = _
      simp only [d1, MulEquiv.symm_apply_apply]
      rfl
    have hright : (normalDEquiv H2 code2Hom).symm (actH_D code2Hom g.right d2) =
        diagMulAut (code2 (Multiplicative.toAdd g.right)) (β v) := by
      change (normalDEquiv H2 code2Hom).symm ((normalDEquiv H2 code2Hom)
        (diagAction (code2Hom g.right) ((normalDEquiv H2 code2Hom).symm d2))) = _
      rw [MulEquiv.symm_apply_apply]
      rfl
    rw [← hleft, ← hright]
    exact hres
  have hbwd : ∀ y : Code2Idx, ∃ x : Code1Idx,
      ∀ v : DVec, diagMulAut (code2 y) (β v) = β (diagMulAut (code1 x) v) := by
    intro y
    let φ : (⊤ : Subgroup (normalD H1 code1Hom)) →* (⊤ : Subgroup (normalD H1 code1Hom)) :=
      { toFun := fun z => ⟨α.symm (actH_D code2Hom (Multiplicative.ofAdd y) (α z.1)), trivial⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun z₁ z₂ => Subtype.ext (by simp) }
    have h2 : IsFusionHom 3 (k := k) (normalD H2 code2Hom) 1 (transportSubgroupHom α φ) :=
      isFusionHom_top_of_actH code2Hom hH2_2 code2Hom_injective htop_map (Multiplicative.ofAdd y)
        (transportSubgroupHom α φ) (fun w => by
          change α (α.symm (actH_D code2Hom (Multiplicative.ofAdd y) (α (α.symm w.1)))) = _
          simp)
    obtain ⟨g, hg, _⟩ := (hα ⊤ ⊤ φ).mpr h2
    refine ⟨Multiplicative.toAdd g.right, fun v => ?_⟩
    let d1 : normalD H1 code1Hom := normalDEquiv H1 code1Hom v
    have hgv := hg ⟨d1, trivial⟩
    rw [actG_eq_actH_D] at hgv
    have hgv' : α.symm (actH_D code2Hom (Multiplicative.ofAdd y) (α d1)) = actH_D code1Hom g.right d1 :=
      Subtype.ext hgv
    have hgv'' := congrArg (fun d => (normalDEquiv H2 code2Hom).symm (α d)) hgv'
    simp only [MulEquiv.apply_symm_apply] at hgv''
    have hleft : (normalDEquiv H2 code2Hom).symm (actH_D code2Hom (Multiplicative.ofAdd y) (α d1)) =
        diagMulAut (code2 y) (β v) := by
      change (normalDEquiv H2 code2Hom).symm ((normalDEquiv H2 code2Hom)
        (diagAction (code2Hom (Multiplicative.ofAdd y)) ((normalDEquiv H2 code2Hom).symm (α d1)))) = _
      rw [MulEquiv.symm_apply_apply]
      rfl
    have hright : (normalDEquiv H2 code2Hom).symm (α (actH_D code1Hom g.right d1)) =
        β (diagMulAut (code1 (Multiplicative.toAdd g.right)) v) := by
      change (normalDEquiv H2 code2Hom).symm (α ((normalDEquiv H1 code1Hom)
        (diagAction (code1Hom g.right) ((normalDEquiv H1 code1Hom).symm d1)))) = _
      simp only [d1, MulEquiv.symm_apply_apply]
      rfl
    rw [← hleft, ← hright]
    exact hgv''
  -- Every `β (basisD j)` has support of size 1
  have hsupp : ∀ j : Fin 16, ∃! i : Fin 16, Multiplicative.toAdd (β (basisD j)) i ≠ 0 := by
    intro j
    have hex : ∃ i : Fin 16, Multiplicative.toAdd (β (basisD j)) i ≠ 0 := by
      by_contra hno
      push Not at hno
      have hβ1 : β (basisD j) = 1 := by
        apply Multiplicative.toAdd.injective; ext i; exact hno i
      have hb1 : basisD j = 1 := β.injective (hβ1.trans (map_one β).symm)
      have hj := congrArg (fun d : DVec => Multiplicative.toAdd d j) hb1
      change Pi.single (M := fun _ => ZMod 3) j (1 : ZMod 3) j = 0 at hj
      simp at hj
    rcases hex with ⟨i, hi⟩
    refine ⟨i, hi, fun i' hi' => ?_⟩
    by_contra hne
    obtain ⟨y, hy⟩ := code2_separates i' i hne
    obtain ⟨x, hx⟩ := hbwd y
    have hcoord : ∀ m : Fin 16,
        sign3 (code2 y m) * Multiplicative.toAdd (β (basisD j)) m =
        sign3 (code1 x j) * Multiplicative.toAdd (β (basisD j)) m := by
      intro m
      have hm := congrArg (fun d : DVec => Multiplicative.toAdd d m) (hx (basisD j))
      rw [mulAut_diagMulAut_basisD] at hm
      exact hm
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hs1 : sign3 (code2 y i) = sign3 (code1 x j) := mul_right_cancel₀ hi (hcoord i)
    have hs2 : sign3 (code2 y i') = sign3 (code1 x j) := mul_right_cancel₀ hi' (hcoord i')
    exact hy (sign3_injective (hs2.trans hs1.symm))
  let σFun : Fin 16 → Fin 16 := fun j => Classical.choose (hsupp j)
  have hσ_ne : ∀ j : Fin 16, Multiplicative.toAdd (β (basisD j)) (σFun j) ≠ 0 :=
    fun j => (Classical.choose_spec (hsupp j)).1
  have hσ_eq : ∀ (j i : Fin 16), Multiplicative.toAdd (β (basisD j)) i ≠ 0 → i = σFun j :=
    fun j i hi => (Classical.choose_spec (hsupp j)).2 i hi
  have hσ_inj : Function.Injective σFun := by
    intro j₁ j₂ hjeq
    let i := σFun j₁
    have hi1 : Multiplicative.toAdd (β (basisD j₁)) i ≠ 0 := hσ_ne j₁
    have hi2 : Multiplicative.toAdd (β (basisD j₂)) i ≠ 0 := by dsimp only [i]; rw [hjeq]; exact hσ_ne j₂
    have hzero1 : ∀ m : Fin 16, m ≠ i → Multiplicative.toAdd (β (basisD j₁)) m = 0 := by
      intro m hm; by_contra hne; exact hm (hσ_eq j₁ m hne)
    have hzero2 : ∀ m : Fin 16, m ≠ i → Multiplicative.toAdd (β (basisD j₂)) m = 0 := by
      intro m hm; by_contra hne; exact hm ((hσ_eq j₂ m hne).trans hjeq.symm)
    have hz3 : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a = b ∨ a = -b := by decide
    rcases hz3 _ _ hi1 hi2 with heq | hneg
    · have hβeq : β (basisD j₁) = β (basisD j₂) := by
        apply Multiplicative.toAdd.injective; ext m
        by_cases hm : m = i
        · subst hm; exact heq
        · rw [hzero1 m hm, hzero2 m hm]
      have hbeq : basisD j₁ = basisD j₂ := β.injective hβeq
      have hval := congrArg (fun d : DVec => Multiplicative.toAdd d j₁) hbeq
      change Pi.single (M := fun _ => ZMod 3) j₁ (1 : ZMod 3) j₁ =
        Pi.single (M := fun _ => ZMod 3) j₂ (1 : ZMod 3) j₁ at hval
      by_contra hne
      simp [Ne.symm hne] at hval
    · have hβeq : β (basisD j₁) = β ((basisD j₂)⁻¹) := by
        rw [map_inv]
        apply Multiplicative.toAdd.injective; ext m
        by_cases hm : m = i
        · subst hm; exact hneg
        · change Multiplicative.toAdd (β (basisD j₁)) m = -(Multiplicative.toAdd (β (basisD j₂)) m)
          rw [hzero1 m hm, hzero2 m hm, neg_zero]
      have hbeq : basisD j₁ = (basisD j₂)⁻¹ := β.injective hβeq
      have hval := congrArg (fun d : DVec => Multiplicative.toAdd d j₁) hbeq
      change Pi.single (M := fun _ => ZMod 3) j₁ (1 : ZMod 3) j₁ =
        -(Pi.single (M := fun _ => ZMod 3) j₂ (1 : ZMod 3) j₁) at hval
      by_cases hne : j₁ = j₂
      · exact hne
      · simp [Ne.symm hne] at hval
  let σ : Equiv.Perm (Fin 16) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
  apply codes_not_perm_equiv
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨y, hy⟩ := hfwd x
  refine ⟨y, funext fun j => ?_⟩
  have h1 := congrArg (fun d : DVec => Multiplicative.toAdd d (σ j)) (hy (basisD j))
  rw [mulAut_diagMulAut_basisD] at h1
  change sign3 (code1 x j) * Multiplicative.toAdd (β (basisD j)) (σFun j) =
    sign3 (code2 y (σFun j)) * Multiplicative.toAdd (β (basisD j)) (σFun j) at h1
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact sign3_injective (mul_right_cancel₀ (hσ_ne j) h1)

end Arxiv250914682Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_14682.main) := by
  intro hmain
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h1 := hmain 3 (AlgebraicClosure (ZMod 3)) (AlgebraicClosure ℚ)
    (Arxiv250914682Disproof.SemiG Arxiv250914682Disproof.H1 Arxiv250914682Disproof.code1Hom)
    (Arxiv250914682Disproof.SemiG Arxiv250914682Disproof.H2 Arxiv250914682Disproof.code2Hom)
    1 1
    (Arxiv250914682Disproof.normalD Arxiv250914682Disproof.H1 Arxiv250914682Disproof.code1Hom) 1
    (Arxiv250914682Disproof.normalD Arxiv250914682Disproof.H2 Arxiv250914682Disproof.code2Hom) 1
    (Arxiv250914682Disproof.isBlockIdempotent_one_semiG _ Arxiv250914682Disproof.code1Hom_injective)
    (Arxiv250914682Disproof.isBlockIdempotent_one_semiG _ Arxiv250914682Disproof.code2Hom_injective)
    (Arxiv250914682Disproof.isMaximalBlockBrauerPair_normalD _ Arxiv250914682Disproof.hH1_2
      Arxiv250914682Disproof.code1Hom_injective)
    (Arxiv250914682Disproof.isMaximalBlockBrauerPair_normalD _ Arxiv250914682Disproof.hH2_2
      Arxiv250914682Disproof.code2Hom_injective)
    (Arxiv250914682Disproof.functoriallyEquivalent_semiG _ _
      Arxiv250914682Disproof.hH1_2 Arxiv250914682Disproof.hH2_2
      Arxiv250914682Disproof.code1Hom_injective Arxiv250914682Disproof.code2Hom_injective
      Arxiv250914682Disproof.card_H1_eq_card_H2 Arxiv250914682Disproof.biweight_H1_H2)
  exact Arxiv250914682Disproof.not_isomorphicFusionSystems_G1_G2 h1
