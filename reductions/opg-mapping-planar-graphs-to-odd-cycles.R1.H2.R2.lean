import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R1

-- Reduction opg-mapping-planar-graphs-to-odd-cycles.R1.H2.R2 of step opg-mapping-planar-graphs-to-odd-cycles.R1.H2
-- Credit: @kumagi

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2

open Finset SimpleGraph OMA.S_opg_mapping_planar_graphs_to_odd_cycles

/- Plane duality with oriented edge indices. Bridges can have l = r and parallel
dual edges have separate indices. P should record signed forest paths to roots,
C the expression of each fundamental cycle as a sum of oriented faces. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth → ¬ G.Colorable 2 →
    ∃ (n m : ℕ) (D : SimpleGraph (Fin n)) (s t : Fin m → V) (l r : Fin m → Fin n),
      IsPlanar D ∧ (∀ e, l e = r e ∨ D.Adj (l e) (r e)) ∧
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 * k ≤ ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) ∧
      (∀ u v, G.Adj u v → ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u)) ∧
      ∃ (P : V → Fin m → ℤ) (C : Fin m → Fin n → ℤ), ∀ i j,
        (if i = j then (1 : ℤ) else 0) =
          (P (s i) j - P (t i) j) + (C i (l j) - C i (r j))

/- A cut discrepancy problem on planar supports. Only the parity and sums of
the vertex charges are prescribed. No orientation or primal graph is given. -/
def H2 : Prop :=
  ∀ (k n m : ℕ), 2 ≤ k → ∀ (D : SimpleGraph (Fin n)) (l r : Fin m → Fin n),
    IsPlanar D → (∀ e, l e = r e ∨ D.Adj (l e) (r e)) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 * k ≤ ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) →
    let deg (v : Fin n) : ℕ := ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ)
    let cut (S : Finset (Fin n)) : ℕ := ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1
    6 ≤ (univ.filter fun v => Odd (deg v)).card →
    ∃ z : Fin n → ℤ, (∀ v, Even ((deg v : ℤ) + (↑(2 * k + 1 : ℕ) : ℤ) * z v)) ∧
      ∀ S : Finset (Fin n), |(↑(2 * k + 1 : ℕ) : ℤ) * ∑ v ∈ S, z v| ≤ (cut S : ℤ)

lemma handshaking {n m : ℕ} (l r : Fin m → Fin n)
    (deg : Fin n → ℕ) (cut : Finset (Fin n) → ℕ)
    (hd : ∀ v, deg v = ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ))
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) (S : Finset (Fin n)) :
    ∑ v ∈ S, deg v = 2 * (univ.filter fun e => l e ∈ S ∧ r e ∈ S).card + cut S := by
  simp_rw [hd]
  rw [sum_comm, card_filter, mul_sum, hc, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib, sum_ite_eq S (l e) (fun _ => (1 : ℕ)),
    sum_ite_eq S (r e) (fun _ => (1 : ℕ))]
  by_cases hl : l e ∈ S <;> by_cases hr : r e ∈ S <;> simp [hl, hr]

lemma cycleStep {k : ℕ} (x y : ZMod (k + 2)) (h : x - y = 1 ∨ y - x = 1) :
    (cycleGraph (k + 2)).Adj x y := by
  exact (cycleGraph_adj (n := k) (u := x) (v := y)).mpr h

/-- No discrepancy hypothesis is needed with at most two odd degrees. -/
lemma fewOdd {n m : ℕ} (l r : Fin m → Fin n)
    (deg : Fin n → ℕ) (cut : Finset (Fin n) → ℕ)
    (hd : ∀ v, deg v = ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ))
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1)
    {k : ℕ} (hk : 2 ≤ k)
    (hconn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 * k ≤ cut S)
    (hf : ¬ 4 ≤ (univ.filter fun v => Odd (deg v)).card) :
    ∃ z : Fin n → ℤ, (∀ v, Even ((deg v : ℤ) + (↑(2 * k + 1 : ℕ) : ℤ) * z v)) ∧
      ∀ S : Finset (Fin n), |(↑(2 * k + 1 : ℕ) : ℤ) * ∑ v ∈ S, z v| ≤ (cut S : ℤ) := by
  have he : Even (univ.filter fun v => Odd (deg v)).card := by
    rw [← even_sum_iff_even_card_odd, handshaking l r deg cut hd hc, hc]
    simp
  rw [Nat.even_iff] at he
  by_cases h0 : (univ.filter fun v => Odd (deg v)).card = 0
  · refine ⟨fun _ => 0, ?_, by simp⟩
    intro v
    have hv : ¬Odd (deg v) := fun ho =>
      (card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, ho⟩⟩).ne' h0
    simp only [← Nat.not_even_iff_odd, not_not] at hv
    simpa using hv
  have h2 : (univ.filter fun v => Odd (deg v)).card = 2 := by omega
  obtain ⟨a, b, hab, hp⟩ := card_eq_two.mp h2
  refine ⟨fun v => (if a = v then 1 else 0) - (if b = v then 1 else 0), ?_, ?_⟩
  · intro v
    have hv : Odd (deg v) ↔ a = v ∨ b = v := by
      have h := Finset.ext_iff.mp hp v
      simpa [eq_comm] using h
    rw [Nat.odd_iff] at hv
    rw [Int.even_iff]
    push_cast
    split_ifs <;> omega
  · intro S
    rw [sum_sub_distrib, sum_ite_eq S a (fun _ => (1 : ℤ)), sum_ite_eq S b (fun _ => (1 : ℤ))]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha, hb]
    · have h := hconn S ⟨a, ha⟩ (fun e => hb (e.symm ▸ mem_univ b))
      simp only [if_pos ha, if_neg hb, sub_zero, mul_one]
      exact abs_le.mpr (by omega)
    · have h := hconn S ⟨b, hb⟩ (fun e => ha (e.symm ▸ mem_univ a))
      simp only [if_neg ha, if_pos hb, zero_sub, mul_neg, mul_one, abs_neg]
      exact abs_le.mpr (by omega)
    · simp [ha, hb]


lemma submodularCut {n m : ℕ} (l r : Fin m → Fin n) (cut : Finset (Fin n) → ℕ)
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) (S T : Finset (Fin n)) :
    cut (S ∩ T) + cut (S ∪ T) ≤ cut S + cut T := by
  simp_rw [hc]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases a : l e ∈ S <;> by_cases b : r e ∈ S <;>
    by_cases c : l e ∈ T <;> by_cases d : r e ∈ T <;> simp [a, b, c, d]

lemma parityCut {n m : ℕ} (l r : Fin m → Fin n)
    (deg : Fin n → ℕ) (cut : Finset (Fin n) → ℕ)
    (hd : ∀ v, deg v = ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ))
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1) (S : Finset (Fin n)) :
    Even (cut S) ↔ Even (((univ.filter fun v => Odd (deg v)) ∩ S).card) := by
  have heq : (univ.filter fun v => Odd (deg v)) ∩ S = S.filter fun v => Odd (deg v) := by
    ext v
    simp [and_comm]
  rw [heq, ← even_sum_iff_even_card_odd, handshaking l r deg cut hd hc,
    Nat.even_iff, Nat.even_iff]
  omega

/-- A pairing succeeds if every cut separating its two pairs has two extra edges. -/
lemma pairCharge {n : ℕ} (deg : Fin n → ℕ) (cut : Finset (Fin n) → ℕ)
    {k : ℕ} (hk : 2 ≤ k) (hconn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 * k ≤ cut S)
    (symm : ∀ S, cut Sᶜ = cut S)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ho : (univ.filter fun v => Odd (deg v)) = {a, b, c, d})
    (good : ∀ S : Finset (Fin n), a ∈ S → b ∈ S → c ∉ S → d ∉ S → 4 * k + 2 ≤ cut S) :
    ∃ z : Fin n → ℤ, (∀ v, Even ((deg v : ℤ) + (↑(2 * k + 1 : ℕ) : ℤ) * z v)) ∧
      ∀ S : Finset (Fin n), |(↑(2 * k + 1 : ℕ) : ℤ) * ∑ v ∈ S, z v| ≤ (cut S : ℤ) := by
  refine ⟨fun v => ((if a = v then 1 else 0) + (if b = v then 1 else 0)) -
    ((if c = v then 1 else 0) + (if d = v then 1 else 0)), ?_, ?_⟩
  · intro v
    have hv : Odd (deg v) ↔ a = v ∨ b = v ∨ c = v ∨ d = v := by
      simpa [eq_comm] using Finset.ext_iff.mp ho v
    rw [Nat.odd_iff] at hv
    rw [Int.even_iff]
    push_cast
    by_cases ha : a = v
    · subst v
      simp [hab.symm, hac.symm, had.symm] at hv ⊢
      omega
    by_cases hb : b = v
    · subst v
      simp [hab, hbc.symm, hbd.symm] at hv ⊢
      omega
    by_cases hcv : c = v
    · subst v
      simp [hac, hbc, hcd.symm] at hv ⊢
      omega
    simp only [if_neg ha, if_neg hb, if_neg hcv]
    split <;> omega
  · intro S
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq S a (fun _ => (1 : ℤ)),
      sum_ite_eq S b (fun _ => (1 : ℤ)), sum_ite_eq S c (fun _ => (1 : ℤ)),
      sum_ite_eq S d (fun _ => (1 : ℤ))]
    by_cases h0 : S = ∅
    · simp [h0]
    by_cases hu : S = univ
    · simp [hu]
    have h := hconn S (nonempty_iff_ne_empty.mpr h0) hu
    have hpos := good S
    have hneg := good Sᶜ
    simp only [mem_compl, not_not, symm S] at hneg
    rw [abs_le]
    split_ifs <;> norm_num <;> try omega
    · have := hpos (by assumption) (by assumption) (by assumption) (by assumption)
      omega
    · have := hneg (by assumption) (by assumption) (by assumption) (by assumption)
      omega

/- Two crossing minimum cuts cannot split four odd vertices in two
different ways. Their intersection has odd boundary and is above minimum. -/
lemma fourOdd {n m : ℕ} (l r : Fin m → Fin n)
    (deg : Fin n → ℕ) (cut : Finset (Fin n) → ℕ)
    (hd : ∀ v, deg v = ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ))
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1)
    {k : ℕ} (hk : 2 ≤ k) (hconn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 4 * k ≤ cut S)
    (hf : (univ.filter fun v => Odd (deg v)).card = 4) :
    ∃ z : Fin n → ℤ, (∀ v, Even ((deg v : ℤ) + (↑(2 * k + 1 : ℕ) : ℤ) * z v)) ∧
      ∀ S : Finset (Fin n), |(↑(2 * k + 1 : ℕ) : ℤ) * ∑ v ∈ S, z v| ≤ (cut S : ℤ) := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,ho⟩ := card_eq_four.mp hf
  have symm (S : Finset (Fin n)) : cut Sᶜ = cut S := by
    rw [hc, hc]
    apply sum_congr rfl
    intro e _
    simp [not_iff_not]
  have parity (S : Finset (Fin n)) : Even (cut S) ↔ Even (({a,b,c,d} ∩ S : Finset (Fin n)).card) := by
    rw [parityCut l r deg cut hd hc, ho]
  by_cases good : ∀ S : Finset (Fin n), a ∈ S → b ∈ S → c ∉ S → d ∉ S → 4 * k + 2 ≤ cut S
  · exact pairCharge deg cut hk hconn symm hab hac had hbc hbd hcd ho good
  push Not at good
  obtain ⟨S, ha, hb, hcS, hdS, small⟩ := good
  have hS : Even (cut S) := by
    have h : ({a,b,c,d} ∩ S : Finset (Fin n)) = {a,b} := by
      ext v
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    rw [parity, h]
    simp [hab]
  refine pairCharge deg cut hk hconn symm hac hab had hbc.symm hcd hbd
    (by rw [ho, insert_comm b c]) ?_
  intro T ha' hcT hb' hdT
  have hT : Even (cut T) := by
    have h : ({a,b,c,d} ∩ T : Finset (Fin n)) = {a,c} := by
      ext v
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    rw [parity, h]
    simp [hac]
  have hI : ¬Even (cut (S ∩ T)) := by
    have h : ({a,b,c,d} ∩ (S ∩ T) : Finset (Fin n)) = {a} := by
      ext v
      simp only [mem_inter, mem_insert, mem_singleton]
      grind
    rw [parity, h]
    simp
  have hi := hconn (S ∩ T) ⟨a, mem_inter.mpr ⟨ha, ha'⟩⟩
    (fun e => hdS (mem_inter.mp (show d ∈ S ∩ T from e.symm ▸ mem_univ d)).1)
  have hu := hconn (S ∪ T) ⟨a, mem_union_left _ ha⟩
    (fun e => (mem_union.mp (show d ∈ S ∪ T from e.symm ▸ mem_univ d)).elim hdS hdT)
  have sub := submodularCut l r cut hc S T
  rw [Nat.even_iff] at hS hT hI
  omega

/-- Hakimi's matching argument, allowing parallel edges and loops. -/
lemma assignSlots {n m : ℕ} (l r : Fin m → Fin n) (d : Fin n → ℕ)
    (total : ∑ v, d v = m)
    (capacity : ∀ S : Finset (Fin n), (univ.filter fun e => l e ∈ S ∧ r e ∈ S).card ≤ ∑ v ∈ S, d v) :
    ∃ a : Fin m → Fin n, (∀ e, a e = l e ∨ a e = r e) ∧
      ∀ v, (∑ e, if a e = v then (1 : ℤ) else 0) = (d v : ℤ) := by
  let slots (e : Fin m) : Finset (Σ v, Fin (d v)) :=
    univ.filter fun a => a.1 = l e ∨ a.1 = r e
  have hall (T : Finset (Fin m)) : T.card ≤ (T.biUnion slots).card := by
    let S := T.image l ∪ T.image r
    let W := S.sigma fun v => (univ : Finset (Fin (d v)))
    have sub : W ⊆ T.biUnion slots := by
      intro a ha
      obtain h | h := mem_union.mp (mem_sigma.mp ha).1
      · obtain ⟨e, he, heq⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, Or.inl heq.symm⟩⟩
      · obtain ⟨e, he, heq⟩ := mem_image.mp h
        exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨mem_univ _, Or.inr heq.symm⟩⟩
    calc
      T.card ≤ (univ.filter fun e => l e ∈ S ∧ r e ∈ S).card := by
        apply card_le_card
        intro e he
        exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem l he),
          mem_union_right _ (mem_image_of_mem r he)⟩
      _ ≤ ∑ v ∈ S, d v := capacity S
      _ = W.card := by simp [W, card_sigma]
      _ ≤ _ := card_le_card sub
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Fintype.card_sigma, total]⟩)
  refine ⟨fun e => (g e).1, fun e => (mem_filter.mp (hf e)).2, ?_⟩
  intro v
  refine (g.sum_comp (fun i => if i.1 = v then (1 : ℤ) else 0)).trans ?_
  rw [Fintype.sum_sigma, sum_eq_single v]
  · simp
  · intro w _ hw
    simp [hw]
  · simp

/-- From feasible charges to an orientation with the required signed sums. -/
lemma orient {n m : ℕ} (l r : Fin m → Fin n)
    (deg : Fin n → ℕ) (cut : Finset (Fin n) → ℕ)
    (hd : ∀ v, deg v = ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ))
    (hc : ∀ S, cut S = ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1)
    (q : ℤ) (z : Fin n → ℤ) (hp : ∀ v, Even ((deg v : ℤ) + q * z v))
    (hb : ∀ S : Finset (Fin n), |q * ∑ v ∈ S, z v| ≤ (cut S : ℤ)) :
    ∃ y : Fin m → ℤ, (∀ e, y e = 1 ∨ y e = -1) ∧
      ∀ v, (∑ e, ((if l e = v then y e else 0) - (if r e = v then y e else 0))) = q * z v := by
  choose b bdef using hp
  have balance (S : Finset (Fin n)) :
      2 * (∑ v ∈ S, b v) = (↑(2 * (univ.filter fun e => l e ∈ S ∧ r e ∈ S).card + cut S : ℕ) : ℤ) +
        q * ∑ v ∈ S, z v := by
    rw [← handshaking l r deg cut hd hc, Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [bdef, two_mul]
  have lower (S : Finset (Fin n)) :
      (↑(univ.filter fun e => l e ∈ S ∧ r e ∈ S).card : ℤ) ≤ ∑ v ∈ S, b v := by
    have h := (abs_le.mp (hb S)).1
    have e := balance S
    omega
  let d (v : Fin n) := (b v).toNat
  have cast (v : Fin n) : (d v : ℤ) = b v := by
    have h := lower {v}
    rw [sum_singleton] at h
    exact Int.toNat_of_nonneg (by omega)
  have total : ∑ v, d v = m := by
    have h := abs_le.mp (hb univ)
    have e := balance univ
    simp [hc] at h e
    have eq : (∑ v, b v) = (m : ℤ) := by omega
    exact_mod_cast (show (↑(∑ v, d v) : ℤ) = (m : ℤ) by rw [Nat.cast_sum]; simp_rw [cast]; exact eq)
  have cap (S : Finset (Fin n)) : (univ.filter fun e => l e ∈ S ∧ r e ∈ S).card ≤ ∑ v ∈ S, d v := by
    have h := lower S
    simp_rw [← cast] at h
    exact_mod_cast h
  obtain ⟨a, ha, hdemand⟩ := assignSlots l r d total cap
  let y (e : Fin m) : ℤ := if a e = l e then 1 else -1
  refine ⟨y, fun e => by unfold y; split <;> simp, ?_⟩
  intro v
  have each (e : Fin m) :
      (if l e = v then y e else 0) - (if r e = v then y e else 0) =
      2 * (if a e = v then (1 : ℤ) else 0) -
        ↑((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ) := by
    by_cases h : a e = l e
    · simp only [y, if_pos h, h, Nat.cast_add]
      split_ifs <;> norm_num
    · have h' := (ha e).resolve_left h
      simp only [y, if_neg h, h', Nat.cast_add]
      split_ifs <;> norm_num
  simp_rw [each]
  rw [sum_sub_distrib, ← mul_sum, hdemand, cast, ← Nat.cast_sum, ← hd]
  have := bdef v
  omega

/-- Integrate a circulation modulo q using the integral path/face identity. -/
lemma integrate {n m : ℕ} {V : Type} (s t : Fin m → V) (l r : Fin m → Fin n)
    (P : V → Fin m → ℤ) (C : Fin m → Fin n → ℤ)
    (hpc : ∀ i j, (if i = j then (1 : ℤ) else 0) =
      (P (s i) j - P (t i) j) + (C i (l j) - C i (r j)))
    (q : ℤ) (z : Fin n → ℤ) (y : Fin m → ℤ)
    (hy : ∀ v, (∑ e, ((if l e = v then y e else 0) - (if r e = v then y e else 0))) = q * z v) :
    ∃ p : V → ℤ, ∀ i, y i = p (s i) - p (t i) + q * ∑ v, C i v * z v := by
  refine ⟨fun u => ∑ j, P u j * y j, ?_⟩
  intro i
  have face : ∑ j, (C i (l j) - C i (r j)) * y j = q * ∑ v, C i v * z v := by
    calc
      _ = ∑ v, C i v * (∑ e, ((if l e = v then y e else 0) - (if r e = v then y e else 0))) := by
        simp_rw [mul_sum]
        rw [sum_comm (s := (univ : Finset (Fin n)))]
        apply sum_congr rfl
        intro j _
        simp [mul_sub, sum_sub_distrib, mul_ite, sub_mul]
      _ = _ := by
        simp_rw [hy]
        rw [mul_sum]
        exact sum_congr rfl fun v _ => mul_left_comm _ _ _
  calc
    y i = ∑ j, (if i = j then (1 : ℤ) else 0) * y j := by simp [ite_mul]
    _ = _ := by
      simp_rw [hpc, add_mul]
      rw [sum_add_distrib, face]
      simp_rw [sub_mul, sum_sub_distrib]

lemma color {V : Type} (G : SimpleGraph V) {m : ℕ} (s t : Fin m → V)
    (cover : ∀ u v, G.Adj u v → ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u))
    (k : ℕ) (y : Fin m → ℤ) (p : V → ℤ) (w : Fin m → ℤ)
    (hs : ∀ e, y e = 1 ∨ y e = -1)
    (hp : ∀ i, y i = p (s i) - p (t i) + (↑(k + 2 : ℕ) : ℤ) * w i) :
    Nonempty (G →g cycleGraph (k + 2)) := by
  let c (v : V) : ZMod (k + 2) := p v
  have edge (i : Fin m) : (cycleGraph (k + 2)).Adj (c (s i)) (c (t i)) := by
    have h := congrArg (fun x : ℤ => (x : ZMod (k + 2))) (hp i)
    rw [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero] at h
    refine cycleStep (c (s i)) (c (t i)) ?_
    unfold c
    rcases hs i with h1 | h1
    · left
      rw [← h, h1, Int.cast_one]
    · right
      rw [← neg_sub, ← h, h1, Int.cast_neg, Int.cast_one, neg_neg]
  refine ⟨⟨fun v => c v, ?_⟩⟩
  intro u v huv
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := cover u v huv
  · exact edge e
  · exact (edge e).symm

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1.H2 := by
  intro geom discrepancy k hk V _ G hpl hg hn
  obtain ⟨n, m, D, s, t, l, r, hD, supp, conn, cover, P, C, hpc⟩ :=
    geom k hk V G hpl hg hn
  let deg (v : Fin n) : ℕ := ∑ e, ((if l e = v then 1 else 0) + (if r e = v then 1 else 0) : ℕ)
  let cut (S : Finset (Fin n)) : ℕ := ∑ e, if (l e ∈ S ↔ r e ∈ S) then (0 : ℕ) else 1
  have charge : ∃ z : Fin n → ℤ, (∀ v, Even ((deg v : ℤ) + (↑(2 * k + 1 : ℕ) : ℤ) * z v)) ∧
      ∀ S : Finset (Fin n), |(↑(2 * k + 1 : ℕ) : ℤ) * ∑ v ∈ S, z v| ≤ (cut S : ℤ) := by
    by_cases h : 4 ≤ (univ.filter fun v => Odd (deg v)).card
    · have he : Even (univ.filter fun v => Odd (deg v)).card := by
        rw [← even_sum_iff_even_card_odd, handshaking l r deg cut (fun _ => rfl) (fun _ => rfl)]
        simp [cut]
      rw [Nat.even_iff] at he
      by_cases h4 : (univ.filter fun v => Odd (deg v)).card = 4
      · exact fourOdd l r deg cut (fun _ => rfl) (fun _ => rfl) hk conn h4
      · exact discrepancy k n m hk D l r hD supp conn (show 6 ≤ (univ.filter fun v => Odd (deg v)).card by omega)
    · exact fewOdd l r deg cut (fun _ => rfl) (fun _ => rfl) hk conn h
  obtain ⟨z, hp, hb⟩ := charge
  obtain ⟨y, hs, hy⟩ := orient l r deg cut (fun _ => rfl) (fun _ => rfl) _ z hp hb
  obtain ⟨p, h⟩ := integrate s t l r P C hpc _ z y hy
  rcases k with _ | k
  · omega
  exact color G s t cover (2 * k + 1) y p (fun i => ∑ v, C i v * z v) hs h

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H2_R2
