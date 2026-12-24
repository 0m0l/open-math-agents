import OMAReductions.R_mo_304251_R1_H2_R1_H2_R1

open OMA.S_mo_304251 OMA.R_mo_304251_R1

private def residual (k : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ) ^ (k + j) * (k.choose j : ℤ) ^ 3 *
      (∏ r ∈ Finset.range j, (x + (k : ℤ) + (r : ℤ) + 1)) *
      (∏ r ∈ Finset.range (k - j), (x - (k : ℤ) - (r : ℤ) - 1))

/-- Below the index, use the transfer congruence. Above it, test the residual directly. -/
private def moduli : List (ℕ × ℕ) :=
  [
    (9, 19), (15, 59), (21, 17), (25, 83), (27, 83), (33, 29), (35, 31),
    (39, 127), (45, 41), (49, 43), (51, 47), (55, 43), (57, 53), (63, 59),
    (65, 61), (69, 59), (75, 71), (77, 73), (81, 73), (85, 73), (87, 83),
    (91, 83), (93, 79), (95, 89), (99, 89), (105, 101), (111, 101), (115, 109),
    (117, 113), (119, 109), (121, 109), (123, 113), (125, 113), (129, 109), (133, 107),
    (135, 107), (141, 137), (143, 137), (145, 139), (147, 137), (153, 139), (155, 151),
    (159, 151), (161, 157), (165, 131), (169, 163), (171, 167), (175, 167), (177, 167),
    (183, 179), (185, 179), (187, 173), (189, 181), (195, 191), (201, 197), (203, 197),
    (205, 199), (207, 197), (209, 193), (213, 199), (215, 197), (217, 199), (219, 211),
    (221, 211), (225, 197), (231, 227), (235, 229), (237, 233), (243, 239), (245, 239),
    (247, 227), (249, 241)]

private def testIndex (k p : ℕ) : ℕ := if p ≤ k then k - p else k

private def evalCoeffs (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + x * evalCoeffs x as

private def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

private def timesLinear (c : ℤ) (as : List ℤ) : List ℤ :=
  addCoeffs (as.map (c * ·)) (0 :: as)

private theorem eval_add (x : ℤ) (as bs : List ℤ) :
    evalCoeffs x (addCoeffs as bs) = evalCoeffs x as + evalCoeffs x bs := by
  induction as generalizing bs with
  | nil => simp [addCoeffs, evalCoeffs]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs, evalCoeffs]
    | cons b bs =>
      simp only [addCoeffs, evalCoeffs, ih]
      ring

private theorem eval_scale (x c : ℤ) (as : List ℤ) :
    evalCoeffs x (as.map (c * ·)) = c * evalCoeffs x as := by
  induction as with
  | nil => simp [evalCoeffs]
  | cons a as ih => simp [evalCoeffs, ih]; ring

private theorem eval_linear (x c : ℤ) (as : List ℤ) :
    evalCoeffs x (timesLinear c as) = evalCoeffs x as * (x + c) := by
  simp [timesLinear, eval_add, eval_scale, evalCoeffs]
  ring

private theorem eval_factors (x : ℤ) (f : ℕ → ℤ) (rs : List ℕ) (as : List ℤ) :
    evalCoeffs x (rs.foldl (fun cs r => timesLinear (f r) cs) as) =
      evalCoeffs x as * ((rs.map fun r => x + f r).prod) := by
  induction rs generalizing as with
  | nil => simp
  | cons r rs ih => simp [ih, eval_linear, mul_assoc]

private theorem range_finset (n : ℕ) : (List.range n).toFinset = Finset.range n := by
  ext i
  simp

private theorem range_prod (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
  rw [← range_finset, List.prod_toFinset _ List.nodup_range]

private def termCoeffs (k j : ℕ) : List ℤ :=
  let c := (-1 : ℤ) ^ (k + j) * (k.choose j : ℤ) ^ 3
  let upper := (List.range j).foldl (fun cs (r : ℕ) => timesLinear ((k : ℤ) + (r : ℤ) + 1) cs) [c]
  (List.range (k - j)).foldl (fun cs (r : ℕ) => timesLinear (-((k : ℤ) + (r : ℤ) + 1)) cs) upper

private def residualCoeffs (k : ℕ) : List ℤ :=
  (List.range (k + 1)).foldl (fun cs j => addCoeffs cs (termCoeffs k j)) []

private theorem eval_term (k j : ℕ) (x : ℤ) :
    evalCoeffs x (termCoeffs k j) =
      (-1 : ℤ) ^ (k + j) * (k.choose j : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (x + (k : ℤ) + (r : ℤ) + 1)) *
        (∏ r ∈ Finset.range (k - j), (x - (k : ℤ) - (r : ℤ) - 1)) := by
  unfold termCoeffs
  simp only [eval_factors, evalCoeffs, mul_zero, add_zero, range_prod]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun r _ => by ring
  · exact Finset.prod_congr rfl fun r _ => by ring

private theorem eval_terms (k : ℕ) (x : ℤ) (js : List ℕ) (as : List ℤ) :
    evalCoeffs x (js.foldl (fun cs j => addCoeffs cs (termCoeffs k j)) as) =
      evalCoeffs x as + ((js.map fun j => evalCoeffs x (termCoeffs k j)).sum) := by
  induction js generalizing as with
  | nil => simp
  | cons j js ih => simp [ih, eval_add, add_assoc]

private theorem eval_residual (k : ℕ) (x : ℤ) : evalCoeffs x (residualCoeffs k) = residual k x := by
  simp only [residualCoeffs, eval_terms, evalCoeffs, zero_add]
  rw [← List.sum_toFinset _ List.nodup_range, range_finset]
  exact Finset.sum_congr rfl fun j _ => eval_term k j x

private def zeroFree (k p : ℕ) : Bool :=
  let cs := residualCoeffs k
  (List.range p).all fun x => evalCoeffs (x : ℤ) cs % (p : ℤ) != 0

private def rowValid (v : ℕ × ℕ) : Bool :=
  let (k, p) := v
  decide (p.Prime ∧ 7 ≤ p ∧ (p ≤ k → k < 2 * p)) && zeroFree (testIndex k p) p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem all_valid : moduli.all rowValid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem covered : ∀ i : Fin 252, 9 ≤ i.val → i.val % 2 = 1 → ¬ i.val.Prime →
    moduli.any (fun v => v.1 == i.val) = true := by decide +kernel

private theorem residual_modEq (k p : ℕ) {x y : ℤ} (h : x ≡ y [ZMOD p]) :
    residual k x ≡ residual k y [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff] at h ⊢
  unfold residual
  push_cast
  rw [h]

private theorem zeroFree_sound (k p : ℕ) (hp : 0 < p) (h : zeroFree k p = true) (x : ℤ) :
    ¬ (p : ℤ) ∣ residual k x := by
  intro hdiv
  let r := (x % (p : ℤ)).toNat
  have pos : 0 < (p : ℤ) := by exact_mod_cast hp
  have hr : (r : ℤ) = x % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have hrp : r < p := by
    have := Int.emod_lt_of_pos x pos
    omega
  have hm : x ≡ (r : ℤ) [ZMOD p] := by
    change x % (p : ℤ) = (r : ℤ) % (p : ℤ)
    rw [hr, Int.emod_emod]
  have hd : (p : ℤ) ∣ residual k (r : ℤ) := (residual_modEq k p hm).dvd_iff.mp hdiv
  have hrz : (evalCoeffs (r : ℤ) (residualCoeffs k) % (p : ℤ) != 0) = true :=
    List.all_eq_true.mp h r (List.mem_range.mpr hrp)
  rw [eval_residual] at hrz
  simp [Int.emod_eq_zero_of_dvd hd] at hrz

theorem OMA.solution : OMA.R_mo_304251_R1_H2_R1_H2_R1.H1 := by
  intro k m hk hbound hodd hn hkm residues hz
  let i : Fin 252 := ⟨k, by omega⟩
  have hh := covered i hk (Nat.odd_iff.mp hodd) hn
  obtain ⟨⟨j, p⟩, hrow, hindex⟩ := List.any_eq_true.mp hh
  have eq : j = k := by simpa [i] using hindex
  subst j
  have good := List.all_eq_true.mp all_valid (k, p) hrow
  simp only [rowValid, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨hp, hp7, hpbound⟩, hfree⟩ := good
  have noDiv := zeroFree_sound _ p hp.pos hfree ((m : ℤ) + 1)
  apply noDiv
  by_cases h : p ≤ k
  · simpa only [testIndex, if_pos h, residual] using residues p hp hp7 h (hpbound h)
  · have hzero : residual k ((m : ℤ) + 1) = 0 := residual_eq_zero_of_racahSum_eq_zero k m hkm hz
    simp [testIndex, h, hzero]
