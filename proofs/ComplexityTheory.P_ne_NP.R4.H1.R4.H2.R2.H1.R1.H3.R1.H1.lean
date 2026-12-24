import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1_H3_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R2.H1.R1.H3.R1.H1
-- Credit: @NotoriousPyro

open Finset
open scoped BigOperators

private lemma sum_range_pair_le (δ : ℕ) (hδ : 0 < δ) (E : ℕ) (f : ℕ → ℚ)
    (hf : ∀ e, f e ≤ 1)
    (hpair : ∀ e, e + δ < E → f e + f (e + δ) = 1) :
    ∑ e ∈ range E, f e ≤ (E : ℚ) / 2 + δ := by
  induction E using Nat.strong_induction_on generalizing f with
  | h E ih =>
    by_cases hsmall : E ≤ 2 * δ
    · calc
        ∑ e ∈ range E, f e ≤ ∑ e ∈ range E, (1 : ℚ) := by
          exact sum_le_sum fun e _ => hf e
        _ = (E : ℚ) := by simp
        _ ≤ (E : ℚ) / 2 + δ := by
          have hE : (E : ℚ) ≤ 2 * (δ : ℚ) := by exact_mod_cast hsmall
          linarith
    · have hlarge : 2 * δ < E := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 2 * δ ≤ E by omega)
      have hEm : E = m + 2 * δ := by omega
      have hrec := ih m (by omega) f hf (fun e he => hpair e (by omega))
      have hlast : ∑ x ∈ range (2 * δ), f (m + x) = (δ : ℚ) := by
        rw [show 2 * δ = δ + δ by omega, sum_range_add]
        have hsecond : ∑ x ∈ range δ, f (m + (δ + x)) =
            ∑ x ∈ range δ, (1 - f (m + x)) := by
          apply sum_congr rfl
          intro x hx
          have hxδ : x < δ := mem_range.mp hx
          have hidx : m + (δ + x) = (m + x) + δ := by omega
          rw [hidx]
          have hp := hpair (m + x) (by rw [hEm]; omega)
          linarith
        rw [hsecond]
        simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
        ring
      rw [hEm, sum_range_add, hlast]
      push_cast at hrec ⊢
      linarith

private lemma expect_pair_le {δ E : ℕ} (hδ : 0 < δ) (hE : 0 < E) (f : ℕ → ℚ)
    (hf : ∀ e, f e ≤ 1)
    (hpair : ∀ e, e + δ < E → f e + f (e + δ) = 1) :
    (𝔼 e : Fin E, f e.val) ≤ 1 / 2 + (δ : ℚ) / E := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  have hsum := sum_range_pair_le δ hδ E f hf hpair
  have hEQ : (0 : ℚ) < E := by exact_mod_cast hE
  calc
    (∑ e ∈ range E, f e) / (E : ℚ) ≤ ((E : ℚ) / 2 + δ) / (E : ℚ) := by
      exact (div_le_div_iff_of_pos_right hEQ).2 hsum
    _ = 1 / 2 + (δ : ℚ) / E := by
      field_simp

private lemma zmod_add_pow_testBit {d r : ℕ} (hr : r < d) (b : ZMod (2 ^ d)) :
    (b + (2 ^ r : ℕ)).val.testBit r = !(b.val.testBit r) ∧
      ∀ t, t < r → (b + (2 ^ r : ℕ)).val.testBit t = b.val.testBit t := by
  have hpowlt : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by omega) hr
  letI : NeZero (2 ^ d) := ⟨Nat.ne_of_gt (Nat.two_pow_pos d)⟩
  have hcast : ((2 ^ r : ℕ) : ZMod (2 ^ d)).val = 2 ^ r := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hpowlt]
  have hval : (b + (2 ^ r : ℕ)).val = (b.val + 2 ^ r) % 2 ^ d := by
    rw [ZMod.val_add, hcast]
  rw [hval]
  constructor
  · rw [Nat.testBit_mod_two_pow]
    simp only [hr, decide_true, Bool.true_and]
    rw [Nat.add_comm (b.val) (2 ^ r), Nat.testBit_two_pow_add_eq]
  · intro t ht
    rw [Nat.testBit_mod_two_pow]
    have htd : t < d := lt_trans ht hr
    simp only [htd, decide_true, Bool.true_and]
    rw [Nat.add_comm (b.val) (2 ^ r), Nat.testBit_two_pow_add_gt ht]

private lemma expect_pair_le_fin {δ E : ℕ} (hδ : 0 < δ) (hE : 0 < E) (f : Fin E → ℚ)
    (hf : ∀ e, f e ≤ 1)
    (hpair : ∀ e (h : e.val + δ < E), f e + f ⟨e.val + δ, h⟩ = 1) :
    (𝔼 e : Fin E, f e) ≤ 1 / 2 + (δ : ℚ) / E := by
  let g : ℕ → ℚ := fun e => if h : e < E then f ⟨e, h⟩ else 0
  have hg : ∀ e, g e ≤ 1 := by
    intro e
    by_cases h : e < E
    · simp only [g, dif_pos h]
      exact hf ⟨e, h⟩
    · simp [g, h]
  have hgp : ∀ e, e + δ < E → g e + g (e + δ) = 1 := by
    intro e he
    have heE : e < E := by omega
    simp only [g, dif_pos heE, dif_pos he]
    exact hpair ⟨e, heE⟩ he
  have h := expect_pair_le (δ := δ) (E := E) hδ hE g hg hgp
  calc
    (𝔼 e : Fin E, f e) = 𝔼 e : Fin E, g e.val := by
      apply expect_congr rfl
      intro e _
      simp [g, e.isLt]
    _ ≤ 1 / 2 + (δ : ℚ) / E := h

private lemma expect_prod_pair {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℚ) :
    (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  simp only [Finset.expect_univ, Fintype.card_prod, Fintype.sum_prod_type,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, Nat.cast_mul, mul_inv,
    Finset.mul_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  push_cast
  ring

private lemma expect_insertNth {n : ℕ} {α : Type*} [Fintype α]
    (l : Fin (n + 1)) (F : (Fin (n + 1) → α) → ℚ) :
    (𝔼 e : Fin (n + 1) → α, F e) =
      𝔼 v : Fin n → α, 𝔼 t : α, F (Fin.insertNth l t v) := by
  let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
    Fin.insertNthEquiv (fun _ => α) l
  calc
    (𝔼 u : Fin (n + 1) → α, F u) = 𝔼 p : α × (Fin n → α), F (e p) :=
      (Fintype.expect_equiv e (fun p => F (e p)) F (fun _ => rfl)).symm
    _ = 𝔼 t : α, 𝔼 v : Fin n → α, F (e (t, v)) := expect_prod_pair _
    _ = 𝔼 t : α, 𝔼 v : Fin n → α, F (Fin.insertNth l t v) := by
      refine expect_congr rfl (fun t _ => expect_congr rfl (fun v _ => ?_))
      change F (Fin.insertNth l t v) = F (Fin.insertNth l t v)
      rfl
    _ = 𝔼 v : Fin n → α, 𝔼 t : α, F (Fin.insertNth l t v) := by
      rw [Finset.expect_comm]

private lemma score_complement (win trial hidden : Bool) :
    (if (win == (trial == hidden)) then (1 : ℚ) else 0) +
      (if (win == (trial == !hidden)) then (1 : ℚ) else 0) = 1 := by
  cases win <;> cases trial <;> cases hidden <;> norm_num

private def packBits {m d : ℕ} (b : Fin m → ZMod (2 ^ d)) : List Bool :=
  (List.ofFn fun l => List.ofFn fun j : Fin d => (b l).val.testBit j.val).flatten

private lemma pack_index_lt {m d : ℕ} (l : Fin m) (j : Fin d) :
    l.val * d + j.val < m * d := by
  calc
    l.val * d + j.val < (l.val + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ m * d := Nat.mul_le_mul_right d (by omega)

private def packIndex {m d : ℕ} (l : Fin m) (j : Fin d) : Fin (m * d) :=
  ⟨l.val * d + j.val, pack_index_lt l j⟩

private lemma packIndex_eq {m d : ℕ} (l : Fin m) (j : Fin d) :
    packIndex l j = finProdFinEquiv (l, j) := by
  apply Fin.ext
  change l.val * d + j.val = j.val + d * l.val
  ac_rfl

private lemma packBits_eq_ofFn {m d : ℕ} (b : Fin m → ZMod (2 ^ d)) :
    packBits b = List.ofFn (fun p : Fin (m * d) =>
      let q := finProdFinEquiv.symm p
      (b q.1).val.testBit q.2.val) := by
  let f : Fin (m * d) → Bool := fun p =>
    let q := finProdFinEquiv.symm p
    (b q.1).val.testBit q.2.val
  change packBits b = List.ofFn f
  calc
    packBits b = List.flatten (List.ofFn fun l => List.ofFn fun j => f (packIndex l j)) := by
      rw [packBits]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext l
      apply congrArg List.ofFn
      funext j
      dsimp only [f]
      rw [packIndex_eq]
      simp
    _ = List.ofFn f := (List.ofFn_mul f).symm

private lemma packBits_getElem? {m d : ℕ} (b : Fin m → ZMod (2 ^ d))
    {i : ℕ} (hi : i < m * d) :
    (packBits b)[i]? = some (let q := finProdFinEquiv.symm (⟨i, hi⟩ : Fin (m * d));
      (b q.1).val.testBit q.2.val) := by
  rw [packBits_eq_ofFn, List.getElem?_ofFn]
  simp [hi]

private lemma pack_coords_eq {m d : ℕ} (p : Fin (m * d)) :
    p.val = (finProdFinEquiv.symm p).2.val + d * (finProdFinEquiv.symm p).1.val := by
  have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply p)
  change (finProdFinEquiv.symm p).2.val + d * (finProdFinEquiv.symm p).1.val = p.val at h
  exact h.symm

private lemma packBits_getElem_packIndex {m d : ℕ}
    (b : Fin m → ZMod (2 ^ d)) (l : Fin m) (j : Fin d) :
    (packBits b)[(packIndex l j).val]?.getD false = (b l).val.testBit j.val := by
  change (packBits b)[l.val * d + j.val]?.getD false = (b l).val.testBit j.val
  rw [packBits_getElem? b (pack_index_lt l j)]
  simp only [Option.getD_some]
  change (let q := finProdFinEquiv.symm (packIndex l j);
    (b q.1).val.testBit q.2.val) = (b l).val.testBit j.val
  rw [packIndex_eq]
  simp

private lemma packBits_shift_prefix {m d : ℕ}
    (b b' : Fin m → ZMod (2 ^ d)) (l : Fin m) (j : Fin d)
    {i : ℕ} (hi : i < m * d) (hij : i = l.val * d + j.val)
    (hcurrent : b' l = b l + (2 ^ j.val : ℕ))
    (hothers : ∀ q, q ≠ l → b' q = b q) :
    (packBits b').take i = (packBits b).take i := by
  apply List.ext_getElem?
  intro p
  rw [List.getElem?_take, List.getElem?_take]
  by_cases hp : p < i
  · simp only [hp, if_true]
    have hp' : p < m * d := lt_trans hp hi
    rw [packBits_getElem? b' hp', packBits_getElem? b hp']
    simp only [Option.some.injEq]
    let pfin : Fin (m * d) := ⟨p, hp'⟩
    let q := finProdFinEquiv.symm pfin
    change (b' q.1).val.testBit q.2.val = (b q.1).val.testBit q.2.val
    have hpq : p = q.2.val + d * q.1.val := pack_coords_eq pfin
    rcases lt_trichotomy q.1.val l.val with hql | hqle | hlq
    · have hqne : q.1 ≠ l := by
        intro h
        have hv : q.1.val = l.val := congrArg Fin.val h
        omega
      rw [hothers q.1 hqne]
    · have hq1 : q.1 = l := Fin.ext hqle
      have hjq : q.2.val < j.val := by
        rw [hq1] at hpq
        rw [hij] at hp
        rw [Nat.mul_comm d l.val] at hpq
        omega
      rw [hq1, hcurrent]
      exact (zmod_add_pow_testBit j.isLt (b l)).2 q.2.val hjq
    · have hmon : (l.val + 1) * d ≤ q.1.val * d :=
        Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmon
      rw [hij] at hp
      rw [Nat.mul_comm d q.1.val] at hpq
      have hj := j.isLt
      omega
  · simp [hp]

private lemma packBits_shift_getElem? {m d : ℕ}
    (b b' : Fin m → ZMod (2 ^ d)) (l : Fin m) (j : Fin d)
    {i : ℕ} (hij : i = l.val * d + j.val)
    (hcurrent : b' l = b l + (2 ^ j.val : ℕ)) :
    (packBits b')[i]?.getD false = !((packBits b)[i]?.getD false) := by
  rw [show i = (packIndex l j).val from hij]
  rw [packBits_getElem_packIndex b' l j, packBits_getElem_packIndex b l j, hcurrent]
  exact (zmod_add_pow_testBit j.isLt (b l)).1

private def noisy {m d E : ℕ} (s : ZMod (2 ^ d)) (wt : Fin m → ℕ)
    (e : Fin m → Fin E) : Fin m → ZMod (2 ^ d) :=
  fun l => s * (wt l : ZMod (2 ^ d)) + (e l).val

private def predScore {m d E : ℕ}
    (test : ℕ × List Bool × List Bool × List Bool → Bool) (n : ℕ)
    (x r trial : List Bool) (i : ℕ) (s : ZMod (2 ^ d)) (wt : Fin m → ℕ)
    (e : Fin m → Fin E) : ℚ :=
  let xs := packBits (noisy s wt e)
  let win := test (n, x, r, xs.take i ++ trial.drop i)
  if (win == (trial[i]?.getD false == xs[i]?.getD false)) then (1 : ℚ) else 0

private lemma noisy_insertNth_add {m d E δ : ℕ}
    (s : ZMod (2 ^ d)) (wt : Fin (m + 1) → ℕ) (l : Fin (m + 1))
    (v : Fin m → Fin E) (t : Fin E) (h : t.val + δ < E) :
    noisy s wt (Fin.insertNth l ⟨t.val + δ, h⟩ v) l =
      noisy s wt (Fin.insertNth l t v) l + (δ : ℕ) := by
  simp only [noisy, Fin.insertNth_apply_same]
  push_cast
  ring

private lemma noisy_insertNth_of_ne {m d E : ℕ}
    (s : ZMod (2 ^ d)) (wt : Fin (m + 1) → ℕ) (l : Fin (m + 1))
    (v : Fin m → Fin E) (q : Fin (m + 1)) (hq : q ≠ l) (t t' : Fin E) :
    noisy s wt (Fin.insertNth l t' v) q = noisy s wt (Fin.insertNth l t v) q := by
  rcases Fin.eq_self_or_eq_succAbove l q with h | ⟨k, rfl⟩
  · exact (hq h).elim
  · simp [noisy]

private lemma predScore_insertNth_pair {m d E δ : ℕ}
    (test : ℕ × List Bool × List Bool × List Bool → Bool) (n : ℕ)
    (x r trial : List Bool) {i : ℕ} (hi : i < (m + 1) * d)
    (l : Fin (m + 1)) (j : Fin d) (hij : i = l.val * d + j.val)
    (s : ZMod (2 ^ d)) (wt : Fin (m + 1) → ℕ) (v : Fin m → Fin E)
    (t : Fin E) (h : t.val + δ < E) (hδ : δ = 2 ^ j.val) :
    predScore test n x r trial i s wt (Fin.insertNth l t v) +
      predScore test n x r trial i s wt (Fin.insertNth l ⟨t.val + δ, h⟩ v) = 1 := by
  have hcurrent :
      noisy s wt (Fin.insertNth l ⟨t.val + δ, h⟩ v) l =
        noisy s wt (Fin.insertNth l t v) l + (2 ^ j.val : ℕ) := by
    rw [noisy_insertNth_add s wt l v t h, hδ]
  have hothers : ∀ q, q ≠ l →
      noisy s wt (Fin.insertNth l ⟨t.val + δ, h⟩ v) q =
        noisy s wt (Fin.insertNth l t v) q := by
    intro q hq
    exact noisy_insertNth_of_ne s wt l v q hq t ⟨t.val + δ, h⟩
  have hprefix := packBits_shift_prefix
    (noisy s wt (Fin.insertNth l t v))
    (noisy s wt (Fin.insertNth l ⟨t.val + δ, h⟩ v)) l j hi hij hcurrent hothers
  have hflip := packBits_shift_getElem?
    (noisy s wt (Fin.insertNth l t v))
    (noisy s wt (Fin.insertNth l ⟨t.val + δ, h⟩ v)) l j hij hcurrent
  simp only [predScore, hprefix, hflip]
  exact score_complement _ _ _

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1_H3_R1.H1 := by
  classical
  dsimp only [OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2_H1_R1_H3_R1.H1]
  intro test coins htimed k
  refine ⟨0, ?_⟩
  intro n hn
  change
    let d := n.sqrt / 2
    let E := 2 ^ d / (16 * d) + 1
    ∀ i < 2 * d * d, ∀ (l : Fin (2 * d)) (j : Fin d),
      i = l.val * d + j.val → 2 ^ j.val * n ^ k ≤ E →
      (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
        let x := List.ofFn z.1
        let a := x.drop (2 * d)
        let wt := fun i : Fin (2 * d) =>
          ∑ j ∈ range d, (a[i.val * d + j]?.getD false).toNat * 2 ^ j
        𝔼 s : ZMod (2 ^ d), 𝔼 e : (Fin (2 * d) → Fin E),
          let b := fun j => s * (wt j : ZMod (2 ^ d)) + (e j).val
          let xs := (List.ofFn fun l => List.ofFn fun j : Fin d =>
            (b l).val.testBit j.val).flatten
          𝔼 u : Fin (2 * d * d) → Bool,
            let trial := List.ofFn u
            let win := test (n, x, List.ofFn z.2, xs.take i ++ trial.drop i)
            if (win == (trial[i]?.getD false == xs[i]?.getD false)) then (1 : ℚ) else 0)
      ≤ 1 / 2 + 1 / (n : ℚ) ^ k
  intro d E i hi l j hij hcond
  generalize hlen : 2 * d = m at l hi hij ⊢
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by
    intro hm
    have := l.isLt
    omega)
  change (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
    let x := List.ofFn z.1
    let a := x.drop (m + 1)
    let wt := fun q : Fin (m + 1) =>
      ∑ r ∈ range d, (a[q.val * d + r]?.getD false).toNat * 2 ^ r
    𝔼 s : ZMod (2 ^ d), 𝔼 e : (Fin (m + 1) → Fin E),
      𝔼 u : Fin ((m + 1) * d) → Bool,
        predScore test n x (List.ofFn z.2) (List.ofFn u) i s wt e) ≤
    1 / 2 + 1 / (n : ℚ) ^ k
  let Z : Type := (Fin n → Bool) × (Fin (coins.eval n) → Bool)
  let Score : Z → ZMod (2 ^ d) → (Fin (m + 1) → Fin E) →
      (Fin ((m + 1) * d) → Bool) → ℚ := fun z s e u =>
    let x := List.ofFn z.1
    let a := x.drop (m + 1)
    let wt := fun q : Fin (m + 1) =>
      ∑ r ∈ range d, (a[q.val * d + r]?.getD false).toNat * 2 ^ r
    predScore test n x (List.ofFn z.2) (List.ofFn u) i s wt e
  change (𝔼 z : Z, 𝔼 s : ZMod (2 ^ d), 𝔼 e : (Fin (m + 1) → Fin E),
    𝔼 u : Fin ((m + 1) * d) → Bool, Score z s e u) ≤
    1 / 2 + 1 / (n : ℚ) ^ k
  have hE : 0 < E := by simp [E]
  have hd : 0 < d := by
    have := j.isLt
    omega
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    simp [d] at hd
  have hEQ : (0 : ℚ) < E := by exact_mod_cast hE
  letI : NeZero E := ⟨Nat.ne_of_gt hE⟩
  calc
    (𝔼 z : Z, 𝔼 s : ZMod (2 ^ d), 𝔼 e : (Fin (m + 1) → Fin E),
      𝔼 u : Fin ((m + 1) * d) → Bool, Score z s e u) =
        𝔼 z : Z, 𝔼 s : ZMod (2 ^ d), 𝔼 v : Fin m → Fin E, 𝔼 t : Fin E,
          𝔼 u : Fin ((m + 1) * d) → Bool, Score z s (Fin.insertNth l t v) u := by
      simp_rw [expect_insertNth l]
    _ = 𝔼 z : Z, 𝔼 s : ZMod (2 ^ d), 𝔼 v : Fin m → Fin E,
          𝔼 u : Fin ((m + 1) * d) → Bool, 𝔼 t : Fin E,
            Score z s (Fin.insertNth l t v) u := by
      apply expect_congr rfl
      intro z _
      apply expect_congr rfl
      intro s _
      apply expect_congr rfl
      intro v _
      rw [Finset.expect_comm]
    _ ≤ 𝔼 z : Z, 𝔼 s : ZMod (2 ^ d), 𝔼 v : Fin m → Fin E,
          𝔼 u : Fin ((m + 1) * d) → Bool,
            (1 / 2 + ((2 ^ j.val : ℕ) : ℚ) / (E : ℚ)) := by
      apply expect_le_expect
      intro z _
      apply expect_le_expect
      intro s _
      apply expect_le_expect
      intro v _
      apply expect_le_expect
      intro u _
      let f : Fin E → ℚ := fun t => Score z s (Fin.insertNth l t v) u
      change (𝔼 t : Fin E, f t) ≤ 1 / 2 + ((2 ^ j.val : ℕ) : ℚ) / (E : ℚ)
      apply expect_pair_le_fin (δ := 2 ^ j.val) (E := E) (by positivity) hE f
      · intro t
        dsimp only [f, Score, predScore]
        split <;> norm_num
      · intro t ht
        dsimp only [f, Score]
        exact predScore_insertNth_pair test n _ _ _ hi l j hij s _ v t ht rfl
    _ = 1 / 2 + ((2 ^ j.val : ℕ) : ℚ) / (E : ℚ) := by
      simp only [Fintype.expect_const]
    _ ≤ 1 / 2 + 1 / (n : ℚ) ^ k := by
      have hnk : (0 : ℚ) < (n : ℚ) ^ k := by positivity
      have hratio : ((2 ^ j.val : ℕ) : ℚ) / (E : ℚ) ≤ 1 / (n : ℚ) ^ k := by
        rw [div_le_div_iff₀ hEQ hnk]
        have hcondQ : ((2 ^ j.val : ℕ) : ℚ) * (n : ℚ) ^ k ≤ (E : ℚ) := by
          exact_mod_cast hcond
        simpa using hcondQ
      linarith
