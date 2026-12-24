import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1

/-! The isolated color contributes mass but has no incident edges. -/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  classical
  intro V _ G
  dsimp only
  intro hn hcap hcol hfail
  obtain ⟨col⟩ := hcol
  let Z : Set V := {v | G.neighborSet v = ∅}
  let n : ℚ := Fintype.card V
  let z : ℚ := Z.ncard
  have hnq : 0 < n := by
    dsimp [n]
    exact_mod_cast hn
  have hzq : 4 * z < n := by
    dsimp [z, n]
    exact_mod_cast hcap
  let c : V → Fin 4 := fun v => if v ∈ Z then 3 else (col v).castSucc
  let C : Fin 4 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  let a : Fin 4 → ℚ := fun i => (C i).card
  let E : Fin 4 → Fin 4 → ℚ := fun i j =>
    ∑ u ∈ C i, ∑ v ∈ C j, if G.Adj u v then 1 else 0
  have hfiber (f : V → ℚ) : ∑ u, f u = ∑ i : Fin 4, ∑ u ∈ C i, f u := by
    exact (Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) _).symm
  have hc (i : Fin 4) {u : V} (hu : u ∈ C i) : c u = i := (Finset.mem_filter.mp hu).2
  have hc3 (u : V) : c u = 3 ↔ u ∈ Z := by
    by_cases h : u ∈ Z
    · simp [c, h]
    · simp only [c, h, if_false, iff_false]
      exact ne_of_lt (show (col u).castSucc < (3 : Fin 4) from (col u).isLt)
  have ha3 : a 3 = z := by
    have heq : (C 3 : Set V) = Z := by
      ext u
      simp [C, hc3]
    have hcard := congrArg Set.ncard heq
    rw [Set.ncard_coe_finset] at hcard
    dsimp only [a, z]
    exact_mod_cast hcard
  have hmass (w : Fin 4 → ℚ) : (∑ u, w (c u)) = ∑ i, w i * a i := by
    rw [hfiber]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (fun u hu => congrArg w (hc i hu))]
    simp [a, mul_comm]
  have hsum : a 0 + a 1 + a 2 + z = n := by
    have h := hmass (fun _ => 1)
    simpa [Fin.sum_univ_four, ha3, n] using h.symm
  have hquad (w : Fin 4 → ℚ) :
      (∑ u : V, ∑ v : V, if G.Adj u v then w (c u) * w (c v) else 0) =
        ∑ i : Fin 4, ∑ j : Fin 4, w i * w j * E i j := by
    rw [hfiber]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hfiber (fun v => if G.Adj _ v then w (c _) * w (c v) else 0)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [hc i hu, hc j hv]
    split_ifs <;> simp
  have hzAdj {u v : V} (h : u ∈ Z) : ¬ G.Adj u v := by
    intro huv
    have hv : v ∈ G.neighborSet u := huv
    change G.neighborSet u = ∅ at h
    rw [h] at hv
    exact hv
  have hE3 (j : Fin 4) : E 3 j = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => ?_
    simp [hzAdj ((hc3 u).mp (hc 3 hu))]
  have hEs (i j : Fin 4) : E i j = E j i := by
    dsimp [E]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by rw [G.adj_comm]
  have hE3' (i : Fin 4) : E i 3 = 0 := (hEs i 3).trans (hE3 i)
  have hEd (i : Fin 4) : E i i = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    suffices ¬ G.Adj u v by simp [this]
    intro huv
    have huZ : u ∉ Z := fun h => hzAdj h huv
    have hvZ : v ∉ Z := fun h => hzAdj h huv.symm
    have heq := (hc i hu).trans (hc i hv).symm
    exact col.valid huv (Fin.castSucc_injective _ (by simpa only [c, huZ, hvZ, if_false] using heq))
  have hcut (w : Fin 4 → ℚ) (hb : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
      (hm : n / 2 ≤ ∑ i : Fin 4, w i * a i) :
      n ^ 2 < 25 * ∑ i : Fin 4, ∑ j : Fin 4, w i * w j * E i j := by
    by_contra! he
    obtain ⟨S, hS, hle⟩ := fractional_sparse_half_half G (fun v => w (c v))
      (fun v => hb (c v)) (by rw [hmass]; exact hm) (by rw [hquad]; exact he)
    exact (not_lt_of_ge hle) (hfail S hS)
  -- After taking the isolated vertices, fill the remaining mass from two colors.
  let t := n / 2 - z
  let x (i : Fin 4) := t - a i
  have hx (i : Fin 4) (hi : i ≠ 3) : 0 < x i := by
    by_contra! h
    let w (j : Fin 4) : ℚ := if j = i ∨ j = 3 then 1 else 0
    have hw (j : Fin 4) : w j = (if j = i then 1 else 0) + (if j = 3 then 1 else 0) := by
      by_cases hj : j = i
      · subst j; simp [w, hi]
      · simp [w, hj]
    have hm : (∑ j : Fin 4, w j * a j) = a i + z := by
      simp only [hw, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, ha3]
    have hq : (∑ j : Fin 4, ∑ k : Fin 4, w j * w k * E j k) = 0 := by
      simp only [hw, add_mul, mul_add, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        hE3, hE3', hEd, add_zero]
    have hgt := hcut w (fun j => by dsimp [w]; split_ifs <;> norm_num)
      (by rw [hm]; dsimp [x, t] at h; linarith)
    rw [hq] at hgt
    nlinarith
  have hx0 := hx 0 (by decide)
  have hx1 := hx 1 (by decide)
  have hx2 := hx 2 (by decide)
  have hz0 : 0 ≤ z := by positivity
  have hsplit : a 0 = x 1 + x 2 + z ∧ a 1 = x 0 + x 2 + z ∧ a 2 = x 0 + x 1 + z := by
    dsimp [x, t]
    constructor
    · linarith
    · constructor <;> linarith
  obtain ⟨ha0, ha1, ha2⟩ := hsplit
  have hbound (i j k : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j)
      (ha : a j = x i + x k + z) (hk : 0 < x k) :
      n ^ 2 * (a j / x i) < 50 * E i j := by
    have hxi := hx i hi
    have hjp : 0 < a j := by linarith
    let r := x i / a j
    have hr0 : 0 ≤ r := div_nonneg hxi.le hjp.le
    have hr1 : r ≤ 1 := (div_le_one hjp).mpr (by linarith)
    let w (l : Fin 4) : ℚ := (if l = i then 1 else 0) +
      (if l = j then r else 0) + (if l = 3 then 1 else 0)
    have hb (l : Fin 4) : 0 ≤ w l ∧ w l ≤ 1 := by
      by_cases hl : l = i
      · subst l; simp [w, hij, hi]
      by_cases hl' : l = j
      · subst l; simpa [w, hl, hj] using And.intro hr0 hr1
      · simp only [w, hl, hl', if_false, zero_add]; split_ifs <;> norm_num
    have hm : (∑ l : Fin 4, w l * a l) = a i + r * a j + z := by
      simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, ha3]
    have hq : (∑ l : Fin 4, ∑ m : Fin 4, w l * w m * E l m) = 2 * r * E i j := by
      simp only [w, add_mul, mul_add, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hE3, hE3', hEd,
        add_zero, zero_add, hEs j i]
      ring
    have hsumw : n / 2 ≤ ∑ l : Fin 4, w l * a l := by
      rw [hm, div_mul_cancel₀ _ hjp.ne']
      dsimp [x, t]
      linarith
    have hgt := hcut w hb hsumw
    rw [hq] at hgt
    have hdiv : n ^ 2 < 50 * E i j * x i / a j := by
      rw [mul_div_assoc]
      change n ^ 2 < 50 * E i j * r
      linarith only [hgt]
    rw [lt_div_iff₀ hjp] at hdiv
    rw [← mul_div_assoc, div_lt_iff₀ hxi]
    exact hdiv
  have hb01 := hbound 0 1 2 (by decide) (by decide) (by decide) ha1 hx2
  have hb10 := hbound 1 0 2 (by decide) (by decide) (by decide) ha0 hx2
  have hb02 := hbound 0 2 1 (by decide) (by decide) (by decide) ha2 hx1
  have hb20 := hbound 2 0 1 (by decide) (by decide) (by decide) (by linarith only [ha0]) hx1
  have hb12 := hbound 1 2 0 (by decide) (by decide) (by decide) (by linarith only [ha2]) hx0
  have hb21 := hbound 2 1 0 (by decide) (by decide) (by decide) (by linarith only [ha1]) hx0
  rw [hEs 1 0] at hb10
  rw [hEs 2 0] at hb20
  rw [hEs 2 1] at hb21
  let e : ℚ := G.edgeSet.ncard
  have htotal : E 0 1 + E 0 2 + E 1 2 = e := by
    have h := hquad (fun _ => 1)
    have hdeg : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) = 2 * e := by
      have hnat : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℕ) else 0) =
          2 * G.edgeSet.ncard := by
        rw [two_mul_edgeSet_ncard]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.card_filter, ncard_neighborSet_eq_card_filter]
      dsimp only [e]
      exact_mod_cast hnat
    simp only [one_mul] at h
    rw [hdeg] at h
    simp only [Fin.sum_univ_four, hE3, hE3', hEd, hEs 1 0, hEs 2 0, hEs 2 1] at h
    linarith only [h]
  -- Sum the six oriented bounds and pair the reciprocal ratios.
  let T := x 0 / x 1 + x 1 / x 0 + (x 0 / x 2 + x 2 / x 0) + (x 1 / x 2 + x 2 / x 1)
  let R := 1 / x 0 + 1 / x 1 + 1 / x 2
  have hrat :
      a 1 / x 0 + a 0 / x 1 + a 2 / x 0 + a 0 / x 2 + a 2 / x 1 + a 1 / x 2 =
        6 + T + 2 * z * R := by
    rw [ha0, ha1, ha2]
    dsimp only [T, R]
    field_simp [hx0.ne', hx1.ne', hx2.ne']
    ring
  have htotalBound : n ^ 2 * (6 + T + 2 * z * R) < 100 * e := by
    rw [← hrat, ← htotal]
    simp only [mul_add]
    linarith only [hb01, hb10, hb02, hb20, hb12, hb21]
  have hpair (u v : ℚ) (hu : 0 < u) (hv : 0 < v) : 2 ≤ u / v + v / u := by
    have heq : u / v + v / u - 2 = (u - v) ^ 2 / (u * v) := by
      field_simp [hu.ne', hv.ne']
      ring
    have hpos : 0 ≤ (u - v) ^ 2 / (u * v) := by positivity
    linarith only [heq, hpos]
  have hT : 6 ≤ T := by
    dsimp only [T]
    linarith only [hpair _ _ hx0 hx1, hpair _ _ hx0 hx2, hpair _ _ hx1 hx2]
  have hR : 18 ≤ (n - 4 * z) * R := by
    have hsumx : n - 4 * z = 2 * (x 0 + x 1 + x 2) := by
      dsimp [x, t]
      linarith only [hsum]
    have hid : (x 0 + x 1 + x 2) * R = 3 + T := by
      dsimp only [R, T]
      field_simp [hx0.ne', hx1.ne', hx2.ne']
      ring
    rw [hsumx, mul_assoc, hid]
    linarith only [hT]
  have hcoef : 12 * (n - z) ≤ (6 + T + 2 * z * R) * (n - 4 * z) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (sub_pos.mpr hzq).le,
      mul_nonneg hz0 (sub_nonneg.mpr hR)]
  have hlow := mul_le_mul_of_nonneg_left hcoef (sq_nonneg n)
  have hhigh := mul_lt_mul_of_pos_right htotalBound (sub_pos.mpr hzq)
  have hresult : 3 * n ^ 2 * (n - z) < 25 * e * (n - 4 * z) := by
    nlinarith only [hlow, hhigh]
  have hzle : Z.ncard ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using Z.ncard_le_card
  have hcN : 4 * Z.ncard ≤ Fintype.card V := hcap.le
  change 3 * Fintype.card V ^ 2 * (Fintype.card V - Z.ncard) <
    25 * G.edgeSet.ncard * (Fintype.card V - 4 * Z.ncard)
  have hcast :
      ((3 * Fintype.card V ^ 2 * (Fintype.card V - Z.ncard) : ℕ) : ℚ) <
      ((25 * G.edgeSet.ncard * (Fintype.card V - 4 * Z.ncard) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub hzle, Nat.cast_sub hcN]
    exact hresult
  exact_mod_cast hcast
