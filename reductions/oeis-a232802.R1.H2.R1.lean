import OMAReductions.R_oeis_a232802_R1

/-!
Prime-modulus certificates rule out the factorial-square equation through
256 in the remaining range. In the larger-side case, write the odd
factorial part as `O` and the extracted factor as `B * k`. Then
`O = B*k^2-k` determines the residue of `k` modulo `B^3`.
-/

namespace OMA.R_oeis_a232802_R1_H2_R1

private def factorialResidue (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | n+1 => ((n+1)*factorialResidue p n) % p

private theorem factorialResidue_eq (p n : ℕ) : factorialResidue p n = n.factorial % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorialResidue, ih, Nat.factorial_succ,
      Nat.mul_mod (n+1) n.factorial p, Nat.mul_mod (n+1) (n.factorial % p) p, Nat.mod_mod]

private def squareResidue (p s : ℕ) : Bool :=
  (List.range p).any fun r => decide (r^2 % p = s)

private def modulusTable : Array (ℕ × ℕ) :=
  #[
    (67, 1), (71, 68), (71, 12), (79, 62), (73, 61), (83, 13), (79, 74), (83, 56),
    (79, 27), (79, 23), (83, 18), (97, 14), (89, 27), (83, 38), (83, 14), (83, 41),
    (83, 1), (89, 11), (89, 23), (97, 40), (103, 26), (101, 50), (101, 7), (101, 10),
    (101, 82), (101, 7), (97, 38), (97, 4), (97, 81), (101, 31), (103, 44), (107, 53),
    (101, 17), (101, 50), (101, 1), (139, 131), (113, 57), (107, 49), (109, 10), (107, 53),
    (107, 1), (109, 54), (109, 1), (127, 76), (113, 19), (137, 89), (131, 7), (127, 44),
    (127, 19), (139, 127), (151, 146), (131, 102), (131, 13), (137, 30), (149, 146), (127, 124),
    (131, 118), (131, 117), (137, 65), (139, 101), (131, 119), (137, 115), (131, 22), (131, 65),
    (131, 1), (137, 90), (149, 50), (157, 68), (137, 23), (139, 110), (151, 129), (139, 69),
    (139, 1), (151, 113), (173, 31), (151, 118), (163, 111), (151, 50), (151, 53), (149, 31),
    (151, 112), (149, 74), (149, 1), (157, 65), (163, 121), (173, 104), (193, 46), (163, 26),
    (163, 66), (157, 78), (157, 1), (173, 107), (163, 72), (163, 129), (163, 136), (163, 81),
    (163, 1), (167, 160), (173, 7), (173, 110), (181, 150), (179, 103), (173, 62), (181, 103),
    (173, 29), (173, 86), (173, 1), (193, 131), (179, 91), (193, 179), (181, 89), (179, 89),
    (179, 1), (181, 90), (181, 1), (193, 153), (191, 105), (191, 10), (191, 111), (191, 178),
    (193, 79), (199, 37), (191, 32), (197, 97), (197, 12), (211, 71), (197, 110), (223, 207),
    (199, 68), (197, 98), (197, 1), (227, 13), (211, 62), (211, 38), (239, 88), (211, 163),
    (223, 92), (211, 111), (211, 167), (211, 97), (227, 192), (211, 167), (211, 176), (211, 105),
    (211, 1), (223, 122), (229, 5), (227, 41), (223, 189), (223, 83), (223, 5), (223, 188),
    (227, 144), (227, 66), (223, 186), (233, 113), (229, 115), (227, 104), (227, 38), (227, 113),
    (227, 1), (229, 114), (229, 1), (233, 165), (233, 39), (251, 202), (239, 148), (241, 33),
    (241, 218), (239, 229), (239, 40), (241, 10), (241, 201), (251, 131), (251, 185), (257, 219),
    (269, 178), (271, 268), (257, 208), (269, 266), (251, 228), (251, 115), (251, 42), (251, 125),
    (251, 1), (257, 126), (269, 105), (257, 182), (271, 75), (263, 250), (271, 75), (271, 230)
  ]

private def checkedEntry (i : ℕ) (e : ℕ × ℕ) : Prop :=
  1 < e.1 ∧ factorialResidue e.1 (65+i) = e.2 ∧
    squareResidue e.1 ((e.2+1) % e.1) = false

private instance (i : ℕ) (e : ℕ × ℕ) : Decidable (checkedEntry i e) := by
  unfold checkedEntry
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem modular_certificates :
    ∀ i : Fin 192, checkedEntry i.val modulusTable[i.val]! := by
  decide +kernel

theorem no_square_between {n y : ℕ} (hlo : 65 ≤ n) (hhi : n ≤ 256) :
    n.factorial + 1 ≠ y^2 := by
  intro hy
  let e := modulusTable[n-65]!
  have hc : checkedEntry (n-65) e := modular_certificates ⟨n-65, by omega⟩
  have hp : 1 < e.1 := hc.1
  have hn : 65+(n-65) = n := by omega
  have hfac : n.factorial % e.1 = e.2 := by
    have hh := hc.2.1
    rwa [hn, factorialResidue_eq] at hh
  have hsum : (n.factorial+1)%e.1 = (e.2+1)%e.1 := by
    conv_lhs => rw [Nat.add_mod, hfac, Nat.mod_eq_of_lt hp]
  let r := y % e.1
  have hr : r < e.1 := Nat.mod_lt _ (by omega)
  have heq : r^2 % e.1 = (e.2+1)%e.1 := by
    change (y % e.1)^2 % e.1 = _
    rw [pow_two, ← Nat.mul_mod, ← pow_two, ← hy, hsum]
  have htrue : squareResidue e.1 ((e.2+1)%e.1) = true :=
    List.any_eq_true.mpr ⟨r, List.mem_range.mpr hr, decide_eq_true heq⟩
  rw [hc.2.2] at htrue
  exact Bool.noConfusion htrue

private theorem larger_side_square {n a : ℕ} (ha : 0 < a)
    (h : n.factorial = 4*(a-1)*a) : n.factorial+1 = (2*a-1)^2 := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [h, hu, Nat.succ_sub_one, show 2*u.succ-1 = 2*u+1 by omega, Nat.succ_eq_add_one]
  ring

private theorem cubic_residue {B k O : ℤ} (h : O = B*k^2-k) :
    B^3 ∣ k+O-B*O^2+2*B^2*O^3 := by
  have hadd : k+O = B*k^2 := by linarith
  refine ⟨k^2*(k^2-2*k*O+2*O^2), ?_⟩
  calc
    _ = B^2*(k+O)*(k^2-2*k*O+2*O^2) := by
      linear_combination (1+B*(k-O))*hadd
    _ = _ := by rw [hadd]; ring

private theorem odd_part_residue {n B k : ℕ} (hB : 0 < B) (hk : 0 < k)
    (h : n.factorial = 4*(B*k-1)*(B*k)) :
    let O := n.factorial / (4*B)
    (B : ℤ)^3 ∣ (k : ℤ) + (O : ℤ) - (B : ℤ)*(O : ℤ)^2 + 2*(B : ℤ)^2*(O : ℤ)^3 := by
  let O := n.factorial / (4*B)
  have hFactor : n.factorial = (4*B)*((B*k-1)*k) := by rw [h]; ring
  have hO : O = (B*k-1)*k := by
    dsimp [O]
    rw [hFactor, Nat.mul_div_cancel_left _ (by positivity)]
  have ha : 1 ≤ B*k := mul_pos hB hk
  have he : (O : ℤ) = ((B : ℤ)*(k : ℤ)-1)*(k : ℤ) := by
    rw [hO, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_mul, Nat.cast_one]
  exact cubic_residue (by linear_combination he)

/-- For small `k`, the cubic congruence specifies its exact representative. -/
def H1 : Prop := ∀ n k : ℕ, 256 < n → Odd k →
  let B := 2 ^ (n.factorial.factorization 2 - 2)
  let O := n.factorial / (4*B)
  k < B^3 →
  (k : ℤ) = (-(O : ℤ) + (B : ℤ)*(O : ℤ)^2 - 2*(B : ℤ)^2*(O : ℤ)^3) % (B : ℤ)^3 →
  n.factorial ≠ 4*(B*k-1)*(B*k)

/-- For large `k`, retain the cubic congruence. -/
def H2 : Prop := ∀ n k : ℕ, 256 < n → Odd k →
  let B := 2 ^ (n.factorial.factorization 2 - 2)
  let O := n.factorial / (4*B)
  B^3 ≤ k →
  (B : ℤ)^3 ∣ (k : ℤ) + (O : ℤ) - (B : ℤ)*(O : ℤ)^2 + 2*(B : ℤ)^2*(O : ℤ)^3 →
  n.factorial ≠ 4*(B*k-1)*(B*k)

theorem main : H1 → H2 → OMA.R_oeis_a232802_R1.H2 := by
  intro small large n k hn hOdd a hfact
  let B := 2 ^ (n.factorial.factorization 2 - 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hk : 0 < k := by obtain ⟨u, h⟩ := hOdd; omega
  change n.factorial = 4*(B*k-1)*(B*k) at hfact
  by_cases hn' : 256 < n
  · have hd := odd_part_residue hB hk hfact
    let O := n.factorial / (4*B)
    by_cases hlt : k < B^3
    · have hZ : (k : ℤ) < (B : ℤ)^3 := by exact_mod_cast hlt
      have hCong : (-(O : ℤ) + (B : ℤ)*(O : ℤ)^2 - 2*(B : ℤ)^2*(O : ℤ)^3) ≡
          (k : ℤ) [ZMOD (B : ℤ)^3] := by
        apply Int.modEq_iff_dvd.mpr
        convert hd using 1 <;> ring
      have hmod : (k : ℤ) % (B : ℤ)^3 = k := Int.emod_eq_of_lt (by positivity) hZ
      have he : (k : ℤ) =
          (-(O : ℤ) + (B : ℤ)*(O : ℤ)^2 - 2*(B : ℤ)^2*(O : ℤ)^3) % (B : ℤ)^3 :=
        hmod.symm.trans hCong.symm
      exact small n k hn' hOdd hlt he hfact
    · exact large n k hn' hOdd (Nat.le_of_not_gt hlt) hd hfact
  · exact no_square_between hn (by omega) (larger_side_square (mul_pos hB hk) hfact)

end OMA.R_oeis_a232802_R1_H2_R1
