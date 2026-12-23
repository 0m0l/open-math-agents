import OMAStatements.S_mo_160858
import Mathlib

-- Credit: @nijv (first solve); this shorter version by @alan-phobos-claude.

open Polynomial

private lemma kerD {n p : ℕ} [NeZero n] (φ : ZMod n →+* ZMod p)
    {q : (ZMod n)[X]} (h : q.map φ = 0) : C (p : ZMod n) ∣ q := by
  rw [q.as_sum_support_C_mul_X_pow]
  apply Finset.dvd_sum
  intro i _
  have e : φ (q.coeff i) = 0 := by
    simpa [coeff_map] using congrArg (fun f : (ZMod p)[X] => f.coeff i) h
  obtain ⟨b, hb⟩ := ZMod.natCast_zmod_surjective (q.coeff i)
  rw [← hb, map_natCast] at e
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ p).mp e
  exact ⟨C (t : ZMod n) * X^i, by rw [← hb, ht, Nat.cast_mul, map_mul, mul_assoc]⟩

private lemma improve {R : Type*} [CommRing R] [Nontrivial R] (c : R) {r : ℕ}
    (z : C c ^ r = 0) {g : R[X]}
    (H : ∃ a m q : R[X], IsUnit a ∧ m.Monic ∧ a*g = m + C c*q) :
    ∃ a : R[X], IsUnit a ∧ (a*g).Monic := by
  have step (k : ℕ) : ∃ a m q : R[X], IsUnit a ∧ m.Monic ∧
      a*g = m + C c^(k+1)*q := by
    induction k with
    | zero => simpa using H
    | succ k ih =>
      obtain ⟨a,m,q,ha,hm,e⟩ := ih
      let s := q /ₘ m
      let t := q %ₘ m
      have D : t + m*s = q := modByMonic_add_div q m
      have ht : (C c^(k+1)*t).degree < m.degree := by
        rw [← C_pow, ← smul_eq_C_mul]
        exact (degree_smul_le _ _).trans_lt (degree_modByMonic_lt q hm)
      have hn : IsNilpotent (C c^(k+1)*s) :=
        ⟨r, by simp only [pow_succ, mul_pow, z, mul_zero, zero_mul]⟩
      -- Multiplication by this unit cancels the quotient part of the error.
      refine ⟨(1-C c^(k+1)*s)*a, m+C c^(k+1)*t, -(C c^k*s*q),
        hn.isUnit_one_sub.mul ha, hm.add_of_left ht, ?_⟩
      rw [mul_assoc, e]
      linear_combination -(C c^(k+1)) * D
  obtain ⟨a,m,q,ha,hm,e⟩ := step r
  exact ⟨a, ha, by rwa [e, pow_succ, z, zero_mul, zero_mul, add_zero]⟩

private lemma quad {R : Type*} [CommRing R] [Nontrivial R] {u v : R} {g h : R[X]}
    (hm : g.Monic) (hd : g.natDegree = 1) (e : X^4+C u*X^2+C v = g*h) :
    ∃ G H : R[X], G.Monic ∧ H.Monic ∧ G.natDegree = 2 ∧ H.natDegree = 2 ∧
      X^4+C u*X^2+C v = G*H := by
  let a := -(g.coeff 0)
  have eg : g = X - C a := by simpa [a,hd] using hm.as_sum
  have E := congrArg (eval a) e
  rw [eg] at E
  have he : a^4+u*a^2+v = 0 := by simpa [eval_add,eval_mul,eval_pow,eval_sub] using E
  refine ⟨X^2-C (a^2), X^2+C (a^2+u), monic_X_pow_sub_C _ (by decide),
    monic_X_pow_add_C _ (by decide), natDegree_X_pow_sub_C, natDegree_X_pow_add_C, ?_⟩
  have hv : C v = -C (a^4+u*a^2) := by
    rw [← map_neg]
    congr 1
    linear_combination he
  simp only [hv,map_add,map_mul,map_pow]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_160858.main := by
  intro p r hp hr u v hred
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p^r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let φ : ZMod (p^r) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) _
  have : Nontrivial (ZMod (p^r)) := φ.domain_nontrivial
  set f : (ZMod (p^r))[X] := X^4+C (u : ZMod (p^r))*X^2+C (v : ZMod (p^r))
  have hd : f.natDegree = 4 := by
    dsimp only [f]
    compute_degree! <;> norm_num [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
  have hf : f.Monic := by
    rw [Monic,leadingCoeff,hd]
    simp only [f,coeff_add,coeff_X_pow,coeff_C_mul,coeff_C]; simp
  have nu : ¬ IsUnit f := by
    intro h
    rw [hf.eq_one_of_isUnit h, natDegree_one] at hd
    omega
  rw [irreducible_iff] at hred
  push_neg at hred
  obtain ⟨g,h,e,ng,nh⟩ := hred nu
  change f = g*h at e
  have nz : g.map φ ≠ 0 := fun h0 => (hf.map φ).ne_zero (by simp [e,Polynomial.map_mul,h0])
  let c := (g.map φ).leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr nz
  obtain ⟨a,ha⟩ := ZMod.ringHom_surjective φ c⁻¹
  have ua : IsUnit a := by
    have h1 : IsUnit ((a.val : ℕ) : ZMod p) := by
      rw [← map_natCast φ, ZMod.natCast_zmod_val, ha]; exact (inv_ne_zero hc).isUnit
    rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.isUnit_iff_coprime _ _).2 (((ZMod.isUnit_iff_coprime _ _).1 h1).pow_right r)
  let b := C a * g
  have mb : (b.map φ).Monic := by
    rw [show b = C a*g from rfl, Polynomial.map_mul, map_C, ha]
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc)
  obtain ⟨m,hm,_,M⟩ := lifts_and_degree_eq_and_monic (f := φ) ((mem_lifts _).2 ⟨b,rfl⟩) mb
  obtain ⟨q,hq⟩ := kerD φ (q := b-m) (by rw [Polynomial.map_sub,hm,sub_self])
  have z : C (p : ZMod (p^r))^r = 0 := by
    rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]
  obtain ⟨_,⟨w,rfl⟩,hG⟩ := improve _ z (g := g)
    ⟨C a,m,q,ua.map C,M,by change b = _; linear_combination hq⟩
  let G := (w : (ZMod (p^r))[X]) * g
  let H := (↑w⁻¹ : (ZMod (p^r))[X]) * h
  have E : f = G*H := by
    rw [e]
    dsimp only [G,H]
    rw [mul_mul_mul_comm]
    simp
  have hH : H.Monic := hG.of_mul_monic_left (show (G*H).Monic by rwa [← E])
  have pos {a b : (ZMod (p^r))[X]} (m : (a*b).Monic) (n : ¬ IsUnit b) :
      (a*b).natDegree ≠ 0 := fun d => n (isUnit_iff_exists_inv'.2 ⟨a,m.natDegree_eq_zero.mp d⟩)
  have dg : G.natDegree ≠ 0 := pos hG ng
  have dh : H.natDegree ≠ 0 := pos hH nh
  have sum : f.natDegree = G.natDegree+H.natDegree := by rw [E,hG.natDegree_mul hH]
  by_cases x : G.natDegree = 1
  · exact quad hG x E
  by_cases y : H.natDegree = 1
  · exact quad hH y (E.trans (mul_comm G H))
  exact ⟨G,H,hG,hH,by omega,by omega,E⟩
