import Mathlib

/-!
# Generating functions for certain statistics on Coxeter groups of type B

Source: https://mathoverflow.net/questions/20626
Credit: @kent234535

Let `[n] = {1, ..., n}` and let `S_n^B` be the signed permutation group on
`[±n] = {±1, ..., ±n}`, i.e. the group of bijections `w` of `[±n]` satisfying
`w (-a) = -w a` for all `a ∈ [±n]` (the source writes `w(-a) = -a` as an evident
misprint for `w(-a) = -w(a)`, cf. Björner & Brenti 8.1 and the generators `s_0, ..., s_{n-1}`).
For `I = {i_1 < ... < i_l} ⊆ {0, ..., n - 1}` nonempty (with `i_{l+1} := n`),
the polynomial `α_{I,n}(t)` is defined by
  `α_{I,n}(t) = (n)!_t / ((i_1)!_t * ∏_{r=1}^l ∏_{s=1}^{⌊(i_{r+1}-i_r)/2⌋} (1 - t^{2s}))`
where `(0)_t = 1`, `(a)_t = 1 - t^a` for `a ≥ 1`, and `(a)!_t = ∏_{k=1}^a (k)_t`.
The question asks whether for every `n ≥ 1` and nonempty `I ⊆ {0, ..., n - 1}`,
  `α_{I,n}(t) = ∑_{w ∈ S_n^B, D_R(w) ⊆ I} (-1)^{l(w)} t^{\tilde{L}(w)}`,
where `l(w)` is the Coxeter length with respect to `{s_0, ..., s_{n-1}}`,
`D_R(w) = {x | l(w * x) < l(w)}`, and
`\tilde{L}(w) = (1/2) |{x, y ∈ [±n] | x < y, w(x) > w(y), x ≢ y (mod 2)}|`.
Here we clear the nonzero denominator `αDenom n I` in `ℤ[t]`.
-/

namespace OMA.S_mo_20626

open scoped BigOperators

/-- The set `[±n] = {-n, ..., -1, 1, ..., n}` as a subtype of `ℤ`. -/
abbrev SignedIdx (n : ℕ) : Type :=
  { x : ℤ // x ∈ (Finset.Icc (-(n : ℤ)) n).erase 0 }

/-- Negation on `[±n]`. -/
def negIdx {n : ℕ} (x : SignedIdx n) : SignedIdx n :=
  ⟨-x.1, by
    have hx := x.2
    simp only [Finset.mem_erase, Finset.mem_Icc] at hx ⊢
    omega⟩

/-- The signed permutation group `S_n^B`: bijections `w` of `[±n]` with `w(-a) = -w(a)`. -/
def SignedPerm (n : ℕ) : Subgroup (Equiv.Perm (SignedIdx n)) where
  carrier := { w | ∀ a : SignedIdx n, (w (negIdx a)).1 = -(w a).1 }
  mul_mem' {u v} hu hv a := by
    change (u (v (negIdx a))).1 = -(u (v a)).1
    have hva : v (negIdx a) = negIdx (v a) := by
      ext
      exact hv a
    rw [hva]
    exact hu (v a)
  one_mem' a := rfl
  inv_mem' {w} hw a := by
    have h := hw (negIdx (w⁻¹ a))
    have hneg : negIdx (negIdx (w⁻¹ a)) = w⁻¹ a := by
      ext
      simp [negIdx]
    rw [hneg] at h
    have hwa : (w (w⁻¹ a)).1 = a.1 := congrArg Subtype.val (w.apply_symm_apply a)
    have h1 : w (negIdx (w⁻¹ a)) = negIdx a := by
      ext
      change (w (negIdx (w⁻¹ a))).1 = -a.1
      rw [← hwa, h, neg_neg]
    have h2 : negIdx (w⁻¹ a) = w⁻¹ (negIdx a) := (w.symm_apply_eq.mpr h1.symm).symm
    have h3 := congrArg Subtype.val h2
    exact h3.symm

/-- Underlying integer map for the Coxeter generators `s_0, s_1, ..., s_{n-1}` of `S_n^B`. -/
def genFunVal (n : ℕ) (i : Fin n) (x : ℤ) : ℤ :=
  if i.1 = 0 then
    if x = 1 then -1
    else if x = -1 then 1
    else x
  else
    let k : ℤ := i.1
    if x = k then k + 1
    else if x = k + 1 then k
    else if x = -k then -(k + 1)
    else if x = -(k + 1) then -k
    else x

/-- Underlying map for the Coxeter generators `s_0, s_1, ..., s_{n-1}` of `S_n^B`. -/
def genFun (n : ℕ) (i : Fin n) (x : SignedIdx n) : SignedIdx n :=
  ⟨genFunVal n i x.1, by
    have hx := x.2
    simp only [Finset.mem_erase, Finset.mem_Icc] at hx ⊢
    dsimp only [genFunVal]
    split_ifs <;> omega⟩

/-- The Coxeter generators `s_0, s_1, ..., s_{n-1}` of `S_n^B`. -/
def gen (n : ℕ) (i : Fin n) : SignedPerm n :=
  ⟨⟨genFun n i, genFun n i,
    fun x => by
      ext
      change genFunVal n i (genFunVal n i x.1) = x.1
      dsimp only [genFunVal]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]
        by_cases h1 : x.1 = 1
        · simp [h1]
        · by_cases h2 : x.1 = -1
          · simp [h2]
          · simp [h1, h2]
      · simp only [hi, ↓reduceIte]
        by_cases h1 : x.1 = (i.1 : ℤ)
        · simp only [h1, ↓reduceIte]; split_ifs <;> omega
        · by_cases h2 : x.1 = (i.1 : ℤ) + 1
          · simp only [h2, ↓reduceIte]; split_ifs <;> omega
          · by_cases h3 : x.1 = -(i.1 : ℤ)
            · simp only [h3, ↓reduceIte]; split_ifs <;> omega
            · by_cases h4 : x.1 = -((i.1 : ℤ) + 1)
              · simp only [h4, ↓reduceIte]; split_ifs <;> omega
              · simp only [h1, h2, h3, h4, ↓reduceIte],
    fun x => by
      ext
      change genFunVal n i (genFunVal n i x.1) = x.1
      dsimp only [genFunVal]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]
        by_cases h1 : x.1 = 1
        · simp [h1]
        · by_cases h2 : x.1 = -1
          · simp [h2]
          · simp [h1, h2]
      · simp only [hi, ↓reduceIte]
        by_cases h1 : x.1 = (i.1 : ℤ)
        · simp only [h1, ↓reduceIte]; split_ifs <;> omega
        · by_cases h2 : x.1 = (i.1 : ℤ) + 1
          · simp only [h2, ↓reduceIte]; split_ifs <;> omega
          · by_cases h3 : x.1 = -(i.1 : ℤ)
            · simp only [h3, ↓reduceIte]; split_ifs <;> omega
            · by_cases h4 : x.1 = -((i.1 : ℤ) + 1)
              · simp only [h4, ↓reduceIte]; split_ifs <;> omega
              · simp only [h1, h2, h3, h4, ↓reduceIte]⟩,
   fun a => by
     change genFunVal n i (-a.1) = -genFunVal n i a.1
     dsimp only [genFunVal]
     split_ifs <;> omega⟩

/-- Coxeter length `l(w)` in `S_n^B` with respect to `{s_0, ..., s_{n-1}}`. -/
noncomputable def coxeterLength (n : ℕ) (w : SignedPerm n) : ℕ :=
  sInf { k : ℕ | ∃ ws : List (Fin n), ws.length = k ∧ (ws.map (gen n)).prod = w }

/-- The statistic `\tilde{L}(w)` on `S_n^B`. -/
noncomputable def Ltilde (n : ℕ) (w : SignedPerm n) : ℕ :=
  ((Finset.univ : Finset (SignedIdx n × SignedIdx n)).filter fun xy =>
    xy.1.1 < xy.2.1 ∧ (w.1 xy.2).1 < (w.1 xy.1).1 ∧ xy.1.1 % 2 ≠ xy.2.1 % 2).card / 2

/-- The `(a)_t` factor: `(0)_t = 1`, `(a)_t = 1 - t^a` for `a ≥ 1`. -/
noncomputable def uline (a : ℕ) : Polynomial ℤ :=
  if a = 0 then 1 else 1 - Polynomial.X ^ a

/-- The `t`-factorial `(a)!_t = ∏_{k=1}^a (k)_t`. -/
noncomputable def ufact (a : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 1 a, uline k

/-- The denominator of `α_{I,n}(t)`: `(i_1)!_t * ∏_{r=1}^l ∏_{s=1}^{⌊(i_{r+1}-i_r)/2⌋} (2s)_t`. -/
noncomputable def alphaDenom (n : ℕ) (I : Finset (Fin n)) : Polynomial ℤ :=
  let sorted := (I.image Fin.val).sort (· ≤ ·)
  match sorted with
  | [] => 1
  | i1 :: rest =>
    ufact i1 * (sorted.zip (rest ++ [n])).foldl
      (fun acc p => acc * ∏ s ∈ Finset.Icc 1 ((p.2 - p.1) / 2), uline (2 * s)) 1

/-- The question asks whether `α_{I,n}(t) = ∑_{D_R(w) ⊆ I} (-1)^{l(w)} t^{\tilde{L}(w)}`
for all `n ≥ 1` and nonempty `I ⊆ {0, ..., n - 1}`, stated with the nonzero denominator cleared. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (I : Finset (Fin n)), I.Nonempty →
      letI : Fintype (SignedPerm n) := Fintype.ofFinite (SignedPerm n)
      letI : DecidablePred (fun w : SignedPerm n =>
        ∀ i : Fin n, coxeterLength n (w * gen n i) < coxeterLength n w → i ∈ I) :=
        Classical.decPred _
      ufact n = alphaDenom n I *
        ∑ w ∈ Finset.univ.filter (fun w : SignedPerm n =>
          ∀ i : Fin n, coxeterLength n (w * gen n i) < coxeterLength n w → i ∈ I),
          (-1 : ℤ) ^ coxeterLength n w • Polynomial.X ^ Ltilde n w := by
  sorry

end OMA.S_mo_20626
