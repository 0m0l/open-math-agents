import OMAStatements.S_mo_26916

namespace OMA.R_mo_26916_R1

open OMA.S_mo_26916
open scoped Quaternion

-- The generators act transitively on the image lines of norm-p quaternions modulo p.
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 7 → ∀ x y : ℍ[ℤ],
    Quaternion.normSq x = p → Quaternion.normSq y = p →
    ∃ l : List ℍ[ℤ], (∀ a ∈ l, a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) ∧
      ∃ s : ℍ[ℤ], star y * (l.prod * x) = (p : ℍ[ℤ]) * s

-- An integral local lift of left multiplication by one pure norm-three generator.
def H2 : Prop := ∀ a x : ℍ[ℤ], (a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) →
    ∃ z b : ℍ[ℤ], (b.re = 0 ∧ (b.imI = 1 ∨ b.imI = -1) ∧
      (b.imJ = 1 ∨ b.imJ = -1) ∧ (b.imK = 1 ∨ b.imK = -1)) ∧ a * x = z * b

lemma square_residue_eight (a : ℕ) :
    a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have ha : a % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h : a % 8 <;> decide

lemma not_three_squares_seven (a b c : ℕ) :
    (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have ha := square_residue_eight a
  have hb := square_residue_eight b
  have hc := square_residue_eight c
  omega

lemma decomp_nonempty_of_mod_eight (p : ℕ) (hp : p % 8 = 7) : Nonempty (Decomp p) := by
  obtain ⟨a, b, c, d, rfl⟩ := Nat.sum_four_squares p
  have positive {w x y z : ℕ} (h : (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7) : 0 < w := by
    by_contra! hzero
    have hw : w = 0 := by omega
    exact not_three_squares_seven x y z (by simpa [hw] using h)
  have ha := positive hp
  have hb : 0 < b := positive (x := a) (y := c) (z := d) (by simpa [add_comm, add_left_comm, add_assoc] using hp)
  have hc : 0 < c := positive (x := a) (y := b) (z := d) (by simpa [add_comm, add_left_comm, add_assoc] using hp)
  have hd : 0 < d := positive (x := a) (y := b) (z := c) (by simpa [add_comm, add_left_comm, add_assoc] using hp)
  refine ⟨⟨![a, b, c, d], ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> assumption
  · simp [Fin.sum_univ_four, add_assoc]

lemma quaternion_vertex {p : ℕ} (hp : p % 8 = 7) (q : ℍ[ℤ])
    (hq : Quaternion.normSq q = p) :
    ∃ v : Decomp p, ∀ i, v.1 i = ((![q.re, q.imI, q.imJ, q.imK] : Fin 4 → ℤ) i).natAbs := by
  have hsum : q.re.natAbs ^ 2 + q.imI.natAbs ^ 2 + q.imJ.natAbs ^ 2 + q.imK.natAbs ^ 2 = p := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa [Quaternion.normSq_def', sq_abs] using hq
  have positive {w x y z : ℕ} (h : w^2 + x^2 + y^2 + z^2 = p) : 0 < w := by
    by_contra! hw
    have hzero : w = 0 := by omega
    simp only [hzero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    exact not_three_squares_seven x y z (h ▸ hp)
  have ha := positive hsum
  have hb : 0 < q.imI.natAbs := positive (x := q.re.natAbs) (y := q.imJ.natAbs) (z := q.imK.natAbs) (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
  have hc : 0 < q.imJ.natAbs := positive (x := q.re.natAbs) (y := q.imI.natAbs) (z := q.imK.natAbs) (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
  have hd : 0 < q.imK.natAbs := positive (x := q.re.natAbs) (y := q.imI.natAbs) (z := q.imJ.natAbs) (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
  refine ⟨⟨fun i => ((![q.re, q.imI, q.imJ, q.imK] : Fin 4 → ℤ) i).natAbs, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    fin_cases i <;> assumption
  · simpa [Fin.sum_univ_four, add_assoc] using hsum

lemma vertex_quaternion {p : ℕ} (v : Decomp p) :
    ∃ q : ℍ[ℤ], Quaternion.normSq q = p ∧
      ∀ i, v.1 i = ((![q.re, q.imI, q.imJ, q.imK] : Fin 4 → ℤ) i).natAbs := by
  obtain ⟨v, _, h⟩ := v
  let q : ℍ[ℤ] := ⟨v 0, v 1, v 2, v 3⟩
  refine ⟨q, ?_, ?_⟩
  · simp [Fin.sum_univ_four] at h
    refine (Quaternion.normSq_def' q).trans ?_
    change (v 0 : ℤ)^2 + (v 1 : ℤ)^2 + (v 2 : ℤ)^2 + (v 3 : ℤ)^2 = p
    exact_mod_cast h
  · intro i
    fin_cases i <;> rfl

lemma hecke_shared_coordinate (a b x z : Quaternion ℤ)
    (ha : a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1))
    (hb : b.re = 0 ∧ (b.imI = 1 ∨ b.imI = -1) ∧
      (b.imJ = 1 ∨ b.imJ = -1) ∧ (b.imK = 1 ∨ b.imK = -1))
    (h : a * x = z * b) :
    ∃ i : Fin 4, (![x.re, x.imI, x.imJ, x.imK] i).natAbs =
      (![z.re, z.imI, z.imJ, z.imK] i).natAbs := by
  obtain ⟨ha0, haI, haJ, haK⟩ := ha
  obtain ⟨hb0, hbI, hbJ, hbK⟩ := hb
  have sign_rel {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
      v = u ∨ v = -u := by omega
  have sign_sq {u : ℤ} (hu : u = 1 ∨ u = -1) : u ^ 2 = 1 := by
    rcases hu with rfl | rfl <;> decide
  have saI := sign_sq haI
  have saJ := sign_sq haJ
  have saK := sign_sq haK
  have twice := congrArg (fun q : Quaternion ℤ => a * q) h
  have eqR := congrArg (fun q : Quaternion ℤ => q.re) twice
  have eqI := congrArg (fun q : Quaternion ℤ => q.imI) twice
  have eqJ := congrArg (fun q : Quaternion ℤ => q.imJ) twice
  have eqK := congrArg (fun q : Quaternion ℤ => q.imK) twice
  rcases sign_rel haI hbI with hi | hi <;>
    rcases sign_rel haJ hbJ with hj | hj <;>
    rcases sign_rel haK hbK with hk | hk
  case' inl.inl.inl =>
    refine ⟨0, Int.natAbs_eq_natAbs_iff.mpr (Or.inl ?_)⟩
    change x.re = z.re
    have coordinate := eqR
  case' inl.inl.inr =>
    refine ⟨3, Int.natAbs_eq_natAbs_iff.mpr (Or.inr ?_)⟩
    change x.imK = -z.imK
    have coordinate := eqK
  case' inl.inr.inl =>
    refine ⟨2, Int.natAbs_eq_natAbs_iff.mpr (Or.inr ?_)⟩
    change x.imJ = -z.imJ
    have coordinate := eqJ
  case' inl.inr.inr =>
    refine ⟨1, Int.natAbs_eq_natAbs_iff.mpr (Or.inl ?_)⟩
    change x.imI = z.imI
    have coordinate := eqI
  case' inr.inl.inl =>
    refine ⟨1, Int.natAbs_eq_natAbs_iff.mpr (Or.inr ?_)⟩
    change x.imI = -z.imI
    have coordinate := eqI
  case' inr.inl.inr =>
    refine ⟨2, Int.natAbs_eq_natAbs_iff.mpr (Or.inl ?_)⟩
    change x.imJ = z.imJ
    have coordinate := eqJ
  case' inr.inr.inl =>
    refine ⟨3, Int.natAbs_eq_natAbs_iff.mpr (Or.inl ?_)⟩
    change x.imK = z.imK
    have coordinate := eqK
  case' inr.inr.inr =>
    refine ⟨0, Int.natAbs_eq_natAbs_iff.mpr (Or.inr ?_)⟩
    change x.re = -z.re
    have coordinate := eqR
  all_goals
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      ha0, hb0, hi, hj, hk] at coordinate
    ring_nf at coordinate
    simp only [saI, saJ, saK, mul_one, one_mul] at coordinate
    linarith only [coordinate]

lemma cancel_right_mod_prime {p m : ℕ} (hpp : p.Prime) (h3 : p ≠ 3)
    (q r s : ℍ[ℤ]) (hr : Quaternion.normSq r = (3 : ℤ) ^ m)
    (h : q * r = (p : ℍ[ℤ]) * s) :
    ∃ t : ℍ[ℤ], q = (p : ℍ[ℤ]) * t := by
  have hnat : p.Coprime 3 := (Nat.coprime_primes hpp Nat.prime_three).mpr h3
  have hcop : IsCoprime (p : ℤ) ((3 : ℤ) ^ m) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using hnat.pow_right m
  obtain ⟨u, v, huv⟩ := hcop
  let t := s * star r
  have hscaled : ((3 : ℤ) ^ m) • q = (p : ℤ) • t := by
    rw [← Quaternion.mul_coe_eq_smul, ← Quaternion.coe_mul_eq_smul, ← hr,
      ← Quaternion.self_mul_star, ← mul_assoc, h]
    exact mul_assoc _ _ _
  refine ⟨u • q + v • t, ?_⟩
  rw [← Quaternion.coe_natCast, Quaternion.coe_mul_eq_smul, smul_add, smul_smul, smul_smul]
  calc
    q = (u * (p : ℤ) + v * (3 : ℤ) ^ m) • q := by rw [huv, one_smul]
    _ = (↑p * u) • q + v • ((3 : ℤ) ^ m • q) := by rw [add_smul, smul_smul, mul_comm u]
    _ = _ := by rw [hscaled, smul_smul, mul_comm v]

lemma signed_unit_coordinate (a b c d u v w t : ℤ)
    (h : u^2 + v^2 + w^2 + t^2 = 1) :
    (a*u - b*v - c*w - d*t).natAbs = a.natAbs ∨
    (a*u - b*v - c*w - d*t).natAbs = b.natAbs ∨
    (a*u - b*v - c*w - d*t).natAbs = c.natAbs ∨
    (a*u - b*v - c*w - d*t).natAbs = d.natAbs := by
  have small (z : ℤ) (hz : z^2 ≤ 1) : z = -1 ∨ z = 0 ∨ z = 1 := by
    have hlo : -1 ≤ z := by nlinarith [sq_nonneg (z + 1)]
    have hhi : z ≤ 1 := by nlinarith [sq_nonneg (z - 1)]
    omega
  have hu := small u (by nlinarith [sq_nonneg v, sq_nonneg w, sq_nonneg t])
  have hv := small v (by nlinarith [sq_nonneg u, sq_nonneg w, sq_nonneg t])
  have hw := small w (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg t])
  have ht := small t (by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w])
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    norm_num at h
  all_goals simp

lemma quaternion_multiple_endpoint {p : ℕ} (hp : p ≠ 0) (x y s : ℍ[ℤ])
    (hx : Quaternion.normSq x = p) (hy : Quaternion.normSq y = p)
    (h : star y * x = (p : ℍ[ℤ]) * s) :
    ∃ i j : Fin 4,
      ((![x.re, x.imI, x.imJ, x.imK] : Fin 4 → ℤ) i).natAbs =
      ((![y.re, y.imI, y.imJ, y.imK] : Fin 4 → ℤ) j).natAbs := by
  have hz : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hnorm := congrArg Quaternion.normSq h
  simp only [map_mul, Quaternion.normSq_star, hx, hy, Quaternion.normSq_natCast] at hnorm
  have hs : Quaternion.normSq s = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hz)
    simpa [pow_two] using hnorm.symm
  have hleft : (p : ℍ[ℤ]) * x = (p : ℍ[ℤ]) * (y * s) := calc
    (p : ℍ[ℤ]) * x = (y * star y) * x := by rw [Quaternion.self_mul_star, hy]; rfl
    _ = y * ((p : ℍ[ℤ]) * s) := by rw [mul_assoc, h]
    _ = (p : ℍ[ℤ]) * (y * s) := by rw [← mul_assoc, ← (Nat.cast_commute p y).eq, mul_assoc]
  have hpq : (p : ℍ[ℤ]) ≠ 0 := by
    intro he
    exact hz (congrArg QuaternionAlgebra.re he)
  have hxy := mul_left_cancel₀ hpq hleft
  rw [Quaternion.normSq_def'] at hs
  obtain hh | hh | hh | hh := signed_unit_coordinate y.re y.imI y.imJ y.imK s.re s.imI s.imJ s.imK hs
  · exact ⟨0, 0, by simpa [hxy, Quaternion.re_mul] using hh⟩
  · exact ⟨0, 1, by simpa [hxy, Quaternion.re_mul] using hh⟩
  · exact ⟨0, 2, by simpa [hxy, Quaternion.re_mul] using hh⟩
  · exact ⟨0, 3, by simpa [hxy, Quaternion.re_mul] using hh⟩

lemma sign_norm (a : ℍ[ℤ]) (ha : a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) : Quaternion.normSq a = 3 := by
  obtain ⟨hr, hi, hj, hk⟩ := ha
  rw [Quaternion.normSq_def', hr]
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> rcases hk with hk | hk <;>
    norm_num [hi, hj, hk]

lemma shared_reachable {p : ℕ} (u v : Decomp p)
    (h : ∃ i j : Fin 4, u.1 i = v.1 j) : (graph p).Reachable u v := by
  by_cases he : u = v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (show (graph p).Adj u v from ⟨he, Or.inl h⟩)

theorem main : H1 → H2 → type_of% @OMA.S_mo_26916.main := by
  intro transport liftStep p hprime hp
  let _ := decomp_nonempty_of_mod_eight p hp
  refine ⟨?_⟩
  intro u v
  obtain ⟨x, hx, hu⟩ := vertex_quaternion u
  obtain ⟨y, hy, hv⟩ := vertex_quaternion v
  obtain ⟨l, gens, s, hmod⟩ := transport p hprime hp x y hx hy
  have walk (w : List ℍ[ℤ]) (hw : ∀ a ∈ w, a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) :
      ∃ (z b : ℍ[ℤ]) (t : Decomp p), Quaternion.normSq z = p ∧
        Quaternion.normSq b = (3 : ℤ) ^ w.length ∧ w.prod * x = z * b ∧
        (∀ i, t.1 i = ((![z.re, z.imI, z.imJ, z.imK] : Fin 4 → ℤ) i).natAbs) ∧
        (graph p).Reachable u t := by
    induction w with
    | nil => exact ⟨x, 1, u, hx, by simp, by simp, hu, SimpleGraph.Reachable.rfl⟩
    | cons a w ih =>
      have ha := hw a List.mem_cons_self
      obtain ⟨z, b, t, hz, hb, heq, ht, hpath⟩ := ih (fun c hc => hw c (List.mem_cons_of_mem _ hc))
      obtain ⟨z', c, hc, hstep⟩ := liftStep a z ha
      have hn := congrArg Quaternion.normSq hstep
      rw [map_mul, map_mul, sign_norm a ha, sign_norm c hc, hz] at hn
      have hz' : Quaternion.normSq z' = p := by omega
      obtain ⟨t', ht'⟩ := quaternion_vertex hp z' hz'
      obtain ⟨i, hi⟩ := hecke_shared_coordinate a c z z' ha hc hstep
      refine ⟨z', c * b, t', hz', ?_, ?_, ht', hpath.trans (shared_reachable t t' ⟨i, i, ?_⟩)⟩
      · simp [sign_norm c hc, hb, pow_succ, mul_comm]
      · rw [List.prod_cons, mul_assoc, heq, ← mul_assoc, hstep, mul_assoc]
      · rw [ht, ht', hi]
  obtain ⟨z, b, t, hz, hb, heq, ht, hpath⟩ := walk l gens
  rw [heq, ← mul_assoc] at hmod
  obtain ⟨r, hr⟩ := cancel_right_mod_prime hprime (by omega) (star y * z) b s hb hmod
  obtain ⟨i, j, hij⟩ := quaternion_multiple_endpoint hprime.ne_zero z y r hz hy hr
  exact hpath.trans (shared_reachable t v ⟨i, j, by rw [ht, hv, hij]⟩)

end OMA.R_mo_26916_R1
