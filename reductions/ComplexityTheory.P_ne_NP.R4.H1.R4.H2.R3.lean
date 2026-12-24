import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4

/-! A nonzero signed difference fixes each coefficient on its support once
the others are known. Separate small supports and large fibres of the
output difference under one coefficient replacement. Only the final case
requires a computational restriction on the finder. -/
-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3
open Turing Finset

private lemma partition {Z : Type} [Fintype Z] (n m k : ℕ) (hn : 3 ≤ n)
    (hit : Z → Prop) [DecidablePred hit] (dist : Z → ℕ) (stable : Z → Prop)
    (small : ∀ s : Finset Z, (∀ z ∈ s, hit z ∧ 6*dist z ≤ n.sqrt/2) →
      (s.card : ℚ) / (2:ℚ)^(n+m) < 1/(n:ℚ)^(k+1))
    (retained : ∀ s : Finset Z, (∀ z ∈ s, hit z ∧ stable z) →
      (s.card : ℚ) / (2:ℚ)^(n+m) < 1/(n:ℚ)^(k+1))
    (hard : ∀ s : Finset Z, (∀ z ∈ s, hit z ∧ n.sqrt/2 < 6*dist z ∧ ¬ stable z) →
      (s.card : ℚ) / (2:ℚ)^(n+m) < 1/(n:ℚ)^(k+1)) :
    ((univ.filter hit).card : ℚ) / (2:ℚ)^(n+m) < 1/(n:ℚ)^k := by
  classical
  let a := univ.filter fun z => hit z ∧ 6*dist z ≤ n.sqrt/2
  let b := univ.filter fun z => hit z ∧ stable z
  let c := univ.filter fun z => hit z ∧ n.sqrt/2 < 6*dist z ∧ ¬ stable z
  have sub : univ.filter hit ⊆ a ∪ b ∪ c := by
    intro z hz
    have hh := (mem_filter.mp hz).2
    simp only [a,b,c,mem_union,mem_filter,mem_univ,true_and,hh]
    by_cases hs : stable z
    · simp [hs]
    simp [hs,le_or_gt]
  have count : (univ.filter hit).card ≤ a.card+b.card+c.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le a b) le_rfl))
  have ha := small a (fun _ hz => (mem_filter.mp hz).2)
  have hb := retained b (fun _ hz => (mem_filter.mp hz).2)
  have hc := hard c (fun _ hz => (mem_filter.mp hz).2)
  have hn' : 3 ≤ (n:ℚ) := by exact_mod_cast hn
  calc
    _ ≤ ((a.card:ℚ)+b.card+c.card)/(2:ℚ)^(n+m) :=
      div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ < (1+1+1)/(n:ℚ)^(k+1) := by
      rw [add_div,add_div,add_div,add_div]
      exact add_lt_add (add_lt_add ha hb) hc
    _ ≤ _ := by
      rw [pow_succ]
      field_simp
      linarith

/-- Few differing coordinates, with no computational assumption. -/
def H1 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    ∀ out : (Fin n → Bool) × (Fin m → Bool) → List Bool,
    let d := n.sqrt / 2
    let Z := (Fin n → Bool) × (Fin m → Bool)
    let hit := fun z : Z =>
      let a := (List.ofFn z.1).drop (2*d)
      let u := (out z).take (2*d)
      let v := ((out z).drop n).take (2*d)
      (out z).length = 2*n ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d
    let dist := fun z : Z =>
      let u := (out z).take (2*d)
      let v := ((out z).drop n).take (2*d)
      (univ.filter fun i : Fin (2*d) => u[i.val]?.getD false ≠ v[i.val]?.getD false).card
    ∀ s : Finset Z, (∀ z ∈ s, hit z ∧ 6*dist z ≤ d) →
      (s.card : ℚ) / (2:ℚ)^(n+m) < 1/(n:ℚ)^k

/-- Many replacements of one active column preserve the signed difference. -/
def H2 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    ∀ out : (Fin n → Bool) × (Fin m → Bool) → List Bool,
    let d := n.sqrt / 2
    let Z := (Fin n → Bool) × (Fin m → Bool)
    let hit := fun z : Z =>
      let a := (List.ofFn z.1).drop (2*d)
      let u := (out z).take (2*d)
      let v := ((out z).drop n).take (2*d)
      (out z).length = 2*n ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d
    let sign := fun (z : Z) (i : Fin (2*d)) =>
      let u := ((out z).take (2*d))[i.val]?.getD false
      let v := (((out z).drop n).take (2*d))[i.val]?.getD false
      if u = v then none else some u
    let replace := fun (i : Fin (2*d)) (z : Z) (t : Fin d → Bool) =>
      ((fun j : Fin n => if h : 2*d+i.val*d ≤ j.val ∧ j.val < 2*d+i.val*d+d then
        t ⟨j.val-(2*d+i.val*d),by omega⟩ else z.1 j), z.2)
    let stable := fun z : Z =>
      ∃ i, sign z i ≠ none ∧ 2^(d/2) ≤ (univ.filter fun t => sign (replace i z t) = sign z).card
    ∀ s : Finset Z, (∀ z ∈ s, hit z ∧ stable z) →
      (s.card : ℚ) / (2:ℚ)^(n+m) < 1/(n:ℚ)^k

/-- Only dense differences with small fibres at every active column remain. -/
def H3 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (findPair : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id findPair) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    let m := coins.eval n
    let out := fun z : (Fin n → Bool) × (Fin m → Bool) => findPair (n,List.ofFn z.1,List.ofFn z.2)
    let d := n.sqrt / 2
    let Z := (Fin n → Bool) × (Fin m → Bool)
    let hit := fun z : Z =>
      let a := (List.ofFn z.1).drop (2*d)
      let u := (out z).take (2*d)
      let v := ((out z).drop n).take (2*d)
      (out z).length = 2*n ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d
    let dist := fun z : Z =>
      let u := (out z).take (2*d)
      let v := ((out z).drop n).take (2*d)
      (univ.filter fun i : Fin (2*d) => u[i.val]?.getD false ≠ v[i.val]?.getD false).card
    let sign := fun (z : Z) (i : Fin (2*d)) =>
      let u := ((out z).take (2*d))[i.val]?.getD false
      let v := (((out z).drop n).take (2*d))[i.val]?.getD false
      if u = v then none else some u
    let replace := fun (i : Fin (2*d)) (z : Z) (t : Fin d → Bool) =>
      ((fun j : Fin n => if h : 2*d+i.val*d ≤ j.val ∧ j.val < 2*d+i.val*d+d then
        t ⟨j.val-(2*d+i.val*d),by omega⟩ else z.1 j), z.2)
    let stable := fun z : Z =>
      ∃ i, sign z i ≠ none ∧ 2^(d/2) ≤ (univ.filter fun t => sign (replace i z t) = sign z).card
    ∀ s : Finset Z, (∀ z ∈ s, hit z ∧ d < 6*dist z ∧ ¬ stable z) →
      (s.card : ℚ) / (2:ℚ)^(n+m) < 1/(n:ℚ)^k

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4.H2 := by
  intro sparse stable hard findPair coins hp k
  obtain ⟨A,ha⟩ := sparse (k+1)
  obtain ⟨B,hb⟩ := stable (k+1)
  obtain ⟨C,hc⟩ := hard findPair coins hp (k+1)
  refine ⟨max 3 (max A (max B C)),?_⟩
  intro n hn
  let out := fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
    findPair (n,List.ofFn z.1,List.ofFn z.2)
  exact partition n (coins.eval n) k (by omega) _ _ _
    (ha n (by omega) _ out) (hb n (by omega) _ out) (hc n (by omega))

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3

