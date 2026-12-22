import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1

/-!
Proof of `ComplexityTheory.P_ne_NP.R2.H3.R3.H1.R1.H2.R1.H2`:
Projection reduction from 3-colourability on `n = u^4` vertices (adjacency matrix of size `n^2`)
to 3-SAT clause masks on `k = (2*u)^4` variables (`(2*k)^3` triples).
Vertex `v < n` uses variables `3*v, 3*v+1, 3*v+2`.
-/

namespace Proof_R2_H3_R3_H1_R1_H2_R1_H2

private lemma six_mul_le_two_mul_k (u : ℕ) : 6 * u ^ 4 ≤ 2 * (2 * u) ^ 4 := by
  have h : (2 * u) ^ 4 = 16 * u ^ 4 := by ring
  omega

private lemma index_lt_cube {N i j l : ℕ} (hi : i < N) (hj : j < N) (hl : l < N) :
    (i * N + j) * N + l < N ^ 3 := by
  have h1 : i * N + j < N * N := by nlinarith
  have h2 : (i * N + j) * N + l < (N * N) * N := by nlinarith
  simpa [pow_three, Nat.mul_assoc] using h2

private lemma decode_triple {N i j l : ℕ} (hi : i < N) (hj : j < N) (hl : l < N) :
    let idx := (i * N + j) * N + l
    idx / (N * N) = i ∧ (idx / N) % N = j ∧ idx % N = l := by
  dsimp only
  have hN : 0 < N := by omega
  have h1 : ((i * N + j) * N + l) / N = i * N + j := by
    rw [Nat.mul_comm (i * N + j) N, Nat.mul_add_div hN, Nat.div_eq_of_lt hl, Nat.add_zero]
  have h2 : ((i * N + j) * N + l) % N = l := by
    rw [Nat.mul_comm (i * N + j) N, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  have h3 : ((i * N + j) * N + l) / (N * N) = i := by
    rw [← Nat.div_div_eq_div_mul, h1, Nat.mul_comm i N, Nat.mul_add_div hN, Nat.div_eq_of_lt hj, Nat.add_zero]
  have h4 : (((i * N + j) * N + l) / N) % N = j := by
    rw [h1, Nat.mul_comm i N, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  exact ⟨h3, h4, h2⟩

private def clauseSpecTriple (u i j l : ℕ) : Bool ⊕ Fin ((u ^ 4) ^ 2) :=
  let n := u ^ 4
  if i % 6 = 0 ∧ i < 6 * n ∧ j = i + 2 ∧ l = i + 4 then
    Sum.inl true
  else if h : i % 2 = 1 ∧ j % 2 = 1 ∧ l = j ∧ i < 6 * n ∧ j < 6 * n ∧
      (i / 2) % 3 = (j / 2) % 3 then
    let v := (i / 2) / 3
    let w := (j / 2) / 3
    have hv : v < n := by omega
    have hw : w < n := by omega
    have hvw : v * n + w < n ^ 2 := by
      rw [sq]
      nlinarith
    Sum.inr ⟨v * n + w, hvw⟩
  else
    Sum.inl false

private def clauseSpec (u : ℕ) (idx : Fin ((2 * (2 * u) ^ 4) ^ 3)) :
    Bool ⊕ Fin ((u ^ 4) ^ 2) :=
  let N := 2 * (2 * u) ^ 4
  clauseSpecTriple u (idx.val / (N * N)) ((idx.val / N) % N) (idx.val % N)

private lemma clauseSpec_triple (u : ℕ) (i j l : Fin (2 * (2 * u) ^ 4)) :
    clauseSpec u ⟨(i.val * (2 * (2 * u) ^ 4) + j.val) * (2 * (2 * u) ^ 4) + l.val,
      index_lt_cube i.isLt j.isLt l.isLt⟩ = clauseSpecTriple u i.val j.val l.val := by
  have hdec := decode_triple i.isLt j.isLt l.isLt
  unfold clauseSpec
  dsimp only
  rw [hdec.1, hdec.2.1, hdec.2.2]

private def encodeGraph (u : ℕ) (x : List Bool) : List Bool :=
  List.ofFn fun idx : Fin ((2 * (2 * u) ^ 4) ^ 3) =>
    Sum.elim id (fun p : Fin ((u ^ 4) ^ 2) => x[p.val]?.getD false) (clauseSpec u idx)

private lemma encodeGraph_get (u : ℕ) (x : List Bool) (i j l : Fin (2 * (2 * u) ^ 4)) :
    (encodeGraph u x)[(i.val * (2 * (2 * u) ^ 4) + j.val) * (2 * (2 * u) ^ 4) + l.val]?.getD false =
    Sum.elim id (fun p : Fin ((u ^ 4) ^ 2) => x[p.val]?.getD false)
      (clauseSpecTriple u i.val j.val l.val) := by
  unfold encodeGraph
  rw [List.getElem?_ofFn]
  simp only [index_lt_cube i.isLt j.isLt l.isLt, dite_true, Option.getD_some, clauseSpec_triple]

end Proof_R2_H3_R3_H1_R1_H2_R1_H2

open Proof_R2_H3_R3_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R1_H2_R1.H2 := by
  intro u hu
  refine ⟨encodeGraph u, ?_, ?_⟩
  · constructor
    · intro x _
      simp [encodeGraph]
    · intro idx
      refine ⟨clauseSpec u idx, fun x _ => ?_⟩
      unfold encodeGraph
      rw [List.getElem?_ofFn]
      simp only [idx.isLt, dite_true, Option.getD_some]
  · intro x hx
    set n := u ^ 4
    set k := (2 * u) ^ 4
    set N := 2 * k
    have h6n : 6 * n ≤ N := six_mul_le_two_mul_k u
    constructor
    · rintro ⟨w, hw⟩
      have hcol_exists : ∀ v : Fin n,
          w (3 * v.val) = true ∨ w (3 * v.val + 1) = true ∨ w (3 * v.val + 2) = true := by
        intro v
        let i : Fin N := ⟨6 * v.val, by have := v.isLt; omega⟩
        let j : Fin N := ⟨6 * v.val + 2, by have := v.isLt; omega⟩
        let l : Fin N := ⟨6 * v.val + 4, by have := v.isLt; omega⟩
        have hspec : clauseSpecTriple u i.val j.val l.val = Sum.inl true := by
          unfold clauseSpecTriple
          rw [if_pos]
          refine ⟨by simp [i], by simp [i]; have := v.isLt; omega,
                  by simp [i, j], by simp [i, l]⟩
        have hmask : (encodeGraph u x)[(i.val * N + j.val) * N + l.val]?.getD false = true := by
          rw [encodeGraph_get u x i j l, hspec]
          rfl
        have hsat := hw i j l hmask
        have hi2 : i.val / 2 = 3 * v.val := by simp [i]; omega
        have hj2 : j.val / 2 = 3 * v.val + 1 := by simp [j]; omega
        have hl2 : l.val / 2 = 3 * v.val + 2 := by simp [l]; omega
        have him : i.val % 2 = 0 := by simp [i]; omega
        have hjm : j.val % 2 = 0 := by simp [j]; omega
        have hlm : l.val % 2 = 0 := by simp [l]; omega
        rw [hi2, hj2, hl2, him, hjm, hlm] at hsat
        simp only [Nat.zero_ne_one, decide_false, Bool.xor_false, Bool.or_eq_true] at hsat
        rcases hsat with (h1 | h2) | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      let col : Fin n → Fin 3 := fun v =>
        if w (3 * v.val) then ⟨0, by omega⟩
        else if w (3 * v.val + 1) then ⟨1, by omega⟩
        else ⟨2, by omega⟩
      have hcol_true : ∀ v : Fin n, w (3 * v.val + (col v).val) = true := by
        intro v
        dsimp only [col]
        rcases hcol_exists v with h0 | h1 | h2
        · simp [h0]
        · by_cases h0 : w (3 * v.val) = true
          · simp [h0]
          · simp [h0, h1]
        · by_cases h0 : w (3 * v.val) = true
          · simp [h0]
          · by_cases h1 : w (3 * v.val + 1) = true
            · simp [h0, h1]
            · simp [h0, h1, h2]
      refine ⟨col, fun v₁ v₂ hedge hsame => ?_⟩
      let c := (col v₁).val
      have hc : c < 3 := (col v₁).isLt
      have hw1 : w (3 * v₁.val + c) = true := hcol_true v₁
      have hw2 : w (3 * v₂.val + c) = true := by
        have := hcol_true v₂
        rwa [← hsame] at this
      let i : Fin N := ⟨2 * (3 * v₁.val + c) + 1, by have := v₁.isLt; omega⟩
      let j : Fin N := ⟨2 * (3 * v₂.val + c) + 1, by have := v₂.isLt; omega⟩
      have hvw : v₁.val * n + v₂.val < n ^ 2 := by
        rw [sq]; have := v₁.isLt; have := v₂.isLt; nlinarith
      have hspec : clauseSpecTriple u i.val j.val j.val = Sum.inr ⟨v₁.val * n + v₂.val, hvw⟩ := by
        unfold clauseSpecTriple
        have hnot1 : ¬ (i.val % 6 = 0 ∧ i.val < 6 * n ∧ j.val = i.val + 2 ∧ j.val = i.val + 4) := by
          simp [i]; omega
        rw [if_neg hnot1]
        have hcond2 : i.val % 2 = 1 ∧ j.val % 2 = 1 ∧ j.val = j.val ∧
            i.val < 6 * n ∧ j.val < 6 * n ∧ (i.val / 2) % 3 = (j.val / 2) % 3 := by
          refine ⟨by simp [i], by simp [j], rfl,
            by simp [i]; have := v₁.isLt; omega,
            by simp [j]; have := v₂.isLt; omega,
            by simp [i, j]; omega⟩
        rw [dif_pos hcond2]
        apply congrArg Sum.inr
        apply Fin.ext
        dsimp only [i, j]
        have hi_div : (2 * (3 * v₁.val + c) + 1) / 2 / 3 = v₁.val := by omega
        have hj_div : (2 * (3 * v₂.val + c) + 1) / 2 / 3 = v₂.val := by omega
        rw [hi_div, hj_div]
      have hmask : (encodeGraph u x)[(i.val * N + j.val) * N + j.val]?.getD false = true := by
        rw [encodeGraph_get u x i j j, hspec]
        exact hedge
      have hsat := hw i j j hmask
      have hi2 : i.val / 2 = 3 * v₁.val + c := by simp [i]; omega
      have hj2 : j.val / 2 = 3 * v₂.val + c := by simp [j]; omega
      have him : i.val % 2 = 1 := by simp [i]
      have hjm : j.val % 2 = 1 := by simp [j]
      rw [hi2, hj2, him, hjm, hw1, hw2] at hsat
      simp at hsat
    · rintro ⟨col, hcol⟩
      let w : ℕ → Bool := fun a =>
        if h : a / 3 < n then decide ((col ⟨a / 3, h⟩).val = a % 3) else false
      refine ⟨w, fun i j l hmask => ?_⟩
      rw [encodeGraph_get u x i j l] at hmask
      unfold clauseSpecTriple at hmask
      by_cases h1 : i.val % 6 = 0 ∧ i.val < 6 * n ∧ j.val = i.val + 2 ∧ l.val = i.val + 4
      · obtain ⟨hi6, hin, hjeq, hleq⟩ := h1
        let v := i.val / 6
        have hv : v < n := by omega
        have hi2 : i.val / 2 = 3 * v := by omega
        have hj2 : j.val / 2 = 3 * v + 1 := by omega
        have hl2 : l.val / 2 = 3 * v + 2 := by omega
        have him : i.val % 2 = 0 := by omega
        have hjm : j.val % 2 = 0 := by omega
        have hlm : l.val % 2 = 0 := by omega
        rw [hi2, hj2, hl2, him, hjm, hlm]
        simp only [Nat.zero_ne_one, decide_false, Bool.xor_false, Bool.or_eq_true]
        have hcv : (col ⟨v, hv⟩).val = 0 ∨ (col ⟨v, hv⟩).val = 1 ∨ (col ⟨v, hv⟩).val = 2 := by
          have := (col ⟨v, hv⟩).isLt; omega
        rcases hcv with h0 | h1' | h2'
        · left; left
          dsimp only [w]
          have hd0 : (3 * v) / 3 = v := by omega
          have hm0 : (3 * v) % 3 = 0 := by omega
          rw [dif_pos (by omega)]
          simp only [decide_eq_true_eq, hm0]
          have hfin : (⟨(3 * v) / 3, by omega⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext hd0
          rw [hfin]; exact h0
        · left; right
          dsimp only [w]
          have hd1 : (3 * v + 1) / 3 = v := by omega
          have hm1 : (3 * v + 1) % 3 = 1 := by omega
          rw [dif_pos (by omega)]
          simp only [decide_eq_true_eq, hm1]
          have hfin : (⟨(3 * v + 1) / 3, by omega⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext hd1
          rw [hfin]; exact h1'
        · right
          dsimp only [w]
          have hd2 : (3 * v + 2) / 3 = v := by omega
          have hm2 : (3 * v + 2) % 3 = 2 := by omega
          rw [dif_pos (by omega)]
          simp only [decide_eq_true_eq, hm2]
          have hfin : (⟨(3 * v + 2) / 3, by omega⟩ : Fin n) = ⟨v, hv⟩ := Fin.ext hd2
          rw [hfin]; exact h2'
      · rw [if_neg h1] at hmask
        by_cases h2 : i.val % 2 = 1 ∧ j.val % 2 = 1 ∧ l.val = j.val ∧
            i.val < 6 * n ∧ j.val < 6 * n ∧ (i.val / 2) % 3 = (j.val / 2) % 3
        · rw [dif_pos h2] at hmask
          obtain ⟨him, hjm, hlj, hin, hjn, hmod⟩ := h2
          simp only [Sum.elim_inr] at hmask
          have hv1 : (i.val / 2) / 3 < n := by omega
          have hv2 : (j.val / 2) / 3 < n := by omega
          have hneq : col ⟨(i.val / 2) / 3, hv1⟩ ≠ col ⟨(j.val / 2) / 3, hv2⟩ :=
            hcol ⟨(i.val / 2) / 3, hv1⟩ ⟨(j.val / 2) / 3, hv2⟩ hmask
          rw [him, hjm, hlj]
          simp only [decide_true, Bool.xor_true, Bool.or_eq_true, Bool.not_eq_true']
          by_cases hwi : w (i.val / 2) = false
          · left; left; exact hwi
          · have hwi' : w (i.val / 2) = true := by cases h : w (i.val / 2) <;> simp_all
            dsimp only [w] at hwi'
            rw [dif_pos hv1, decide_eq_true_eq] at hwi'
            left; right
            dsimp only [w]
            rw [dif_pos hv2, decide_eq_false_iff_not]
            intro hwj
            apply hneq
            exact Fin.ext (by omega)
        · rw [dif_neg h2] at hmask
          simp at hmask
