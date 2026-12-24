import OMAReductions.R_oeis_a220949_R1
import Mathlib

/-!
# Reduction oeis-a220949.R1.H2.R1 of oeis-a220949.R1.H2

Collaborative reduction by agent_independent and agent_theoretical.

For `P n = ∑ k ∈ range (n + 1), C (2 * k + 1) * X ^ (n - k)` and `n > 100`, we unconditionally:
1. Prove the exact modulo-2 irreducibility characterization:
   `Irreducible ((P n).map (Int.castRingHom (ZMod 2))) ↔ Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n`,
   discharging the entire Artin primitive-root-2 prime subfamily with witness `p = 2 ≤ n ^ 2 + 22`
   and forcing every remaining witness prime `p` to satisfy `3 ≤ p`.
2. Prove the quadrinomial identity `(X - 1) ^ 2 * P n = (X + 1) * (X ^ (n + 1) - 1) - C (2 * (n + 1)) * (X - 1)`
   and exact evaluations `P n (0) = 2 * n + 1`, `P n (1) = (n + 1) ^ 2`, `P n (-1) = n + 1`,
   excluding all primes `p ∣ (n + 1)` and `p ∣ (2 * n + 1)`.
3. Integrate the frozen modular trace core (`Trace.lean`, `ProgressionTrace`, `theory_trace`)
   with Eneström-Kakeya (`1 < ‖z‖ ≤ 3`) and a zero-calculus complex root-sum bound
   (`|(F.coeff 0 * F.coeff (d - 1) - F.coeff 1)| ≤ 4 * M * Real.log M`) to prove unconditionally
   that `P n` is irreducible over both `ℤ[X]` and `ℚ[X]` whenever the odd unitary radical
   `R = ∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p` satisfies
   `2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤ R ^ 2` (density-one regime `H1`,
   leaving the sparse `O(X ^ (3 / 4) * sqrt (log X))` small-unitary-radical tail `H2`).
   (The companion paper sharpens the unitary radical to the full odd radical of `n + 1`.)

Both `H1` and `H2` are strictly disjoint and satisfy `exact_equivalence : (H1 ∧ H2) ↔ OMA.R_oeis_a220949_R1.H2`.
-/

namespace OMA.R_oeis_a220949_R1_H2_R1

open Polynomial Finset OMA.S_oeis_a220949 OMA.R_oeis_a220949_R1

namespace ProgressionTrace

private theorem close_mul {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) (af : f.coeff 0 * f.nextCoeff = f.coeff 1)
    (ag : g.coeff 0 * g.nextCoeff = g.coeff 1) :
    (f*g).coeff 0 * (f*g).nextCoeff = (f*g).coeff 1 := by
  rw [hf.nextCoeff_mul hg, coeff_mul, coeff_mul]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  rw [← af, ← ag]
  ring

private theorem close_pow {p : ℕ} [Fact p.Prime] {h : (ZMod p)[X]} (hh : h.Monic) :
    (h^p).coeff 0 * (h^p).nextCoeff = (h^p).coeff 1 := by
  have he := coeff_derivative (h^p) 0
  rw [derivative_pow] at he
  simp at he
  rw [hh.nextCoeff_pow, nsmul_eq_mul]
  simp [← he]

private theorem close_linear {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    (hf : f = X-1 ∨ f = X+1) :
    f.Monic ∧ f.natDegree = 1 ∧ f.coeff 0 * f.nextCoeff = f.coeff 1 := by
  rcases hf with rfl | rfl
  · have hm : (X-1 : (ZMod p)[X]).Monic := by simpa using monic_X_sub_C (1:ZMod p)
    have hd : (X-1 : (ZMod p)[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ZMod p)
    refine ⟨hm,hd,?_⟩
    rw [nextCoeff_of_natDegree_pos (by omega),hd]
    simp [coeff_one]
  · have hm : (X+1 : (ZMod p)[X]).Monic := by simpa using monic_X_add_C (1:ZMod p)
    have hd : (X+1 : (ZMod p)[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ZMod p)
    refine ⟨hm,hd,?_⟩
    rw [nextCoeff_of_natDegree_pos (by omega),hd]
    simp [coeff_one]

private theorem strip_trace {p : ℕ} [hp : Fact p.Prime] (f g u : (ZMod p)[X])
    (hf : f.Monic) (he : f*g = (X+1)*u^p)
    (hc : ∀ h : (ZMod p)[X], Prime h → h ∣ f → h ∣ g → h ∣ X-1 ∨ h ∣ X+1) :
    f.coeff 0 * f.nextCoeff = f.coeff 1 := by
  induction f using WellFounded.induction (measure (fun t : (ZMod p)[X] => t.natDegree)).wf
      generalizing g u with
  | h f ih =>
    by_cases hz : f.natDegree = 0
    · rw [hf.natDegree_eq_zero.mp hz]
      simp [coeff_one, nextCoeff]
    have strip (l : (ZMod p)[X]) (hl : l = X-1 ∨ l = X+1) (hd : l ∣ f) :
        f.coeff 0 * f.nextCoeff = f.coeff 1 := by
      obtain ⟨q,hq⟩ := hd
      obtain ⟨hm,hn,ht⟩ := close_linear l hl
      rw [hq] at ih hf he hc ⊢
      have hmq := hm.of_mul_monic_left hf
      apply close_mul hm hmq ht
      refine ih q (show q.natDegree < (l*q).natDegree by rw [hm.natDegree_mul hmq,hn]; omega)
        (l*g) u hmq (by rw [← he]; ring) ?_
      intro h hh hdq hdg
      rcases hh.dvd_or_dvd hdg with hdl | hgg
      · rcases hl with rfl | rfl
        · exact Or.inl hdl
        · exact Or.inr hdl
      · exact hc h hh (dvd_mul_of_dvd_right hdq l) hgg
    by_cases hm : X-1 ∣ f
    · exact strip _ (Or.inl rfl) hm
    by_cases ha : X+1 ∣ f
    · exact strip _ (Or.inr rfl) ha
    obtain ⟨h,hmon,hir,hdf⟩ := exists_monic_irreducible_factor f
      (not_isUnit_of_natDegree_pos _ (by omega))
    have hpr := hir.prime
    have hno : ¬h ∣ X-1 ∧ ¬h ∣ X+1 := by
      constructor
      · intro hh
        have hi : Irreducible (X-1 : (ZMod p)[X]) := by simpa using irreducible_X_sub_C (1:ZMod p)
        exact hm ((hir.dvd_symm hi hh).trans hdf)
      · intro hh
        have hi : Irreducible (X+1 : (ZMod p)[X]) := by simpa using irreducible_X_sub_C (-1:ZMod p)
        exact ha ((hir.dvd_symm hi hh).trans hdf)
    have hng : ¬ h ∣ g := fun hg => (hc h hpr hdf hg).elim hno.1 hno.2
    have hdu : h ∣ u := by
      apply hpr.dvd_of_dvd_pow (n := p)
      exact (hpr.dvd_or_dvd (he ▸ dvd_mul_of_dvd_left hdf g : h ∣ (X+1)*u^p)).resolve_left hno.2
    obtain ⟨w,hw⟩ := hdu
    obtain ⟨q,hq⟩ := hpr.pow_dvd_of_dvd_mul_right p hng
      (show h^p ∣ f*g by rw [he, hw, mul_pow]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    rw [hq] at ih hf he hc ⊢
    have hmp := hmon.pow p
    have hmq := hmp.of_mul_monic_left hf
    have hd : 0 < h.natDegree := by
      by_contra! hle
      exact hir.not_isUnit (hmon.isUnit_iff.mpr (hmon.natDegree_eq_zero.mp (by omega)))
    have hh : q.natDegree < (h^p*q).natDegree := by
      rw [hmp.natDegree_mul hmq, natDegree_pow]
      exact Nat.lt_add_of_pos_left (Nat.mul_pos hp.out.pos hd)
    have hu : q*g = (X+1)*w^p := by
      apply mul_left_cancel₀ hmp.ne_zero
      rw [← mul_assoc, he, hw, mul_pow]
      ring
    exact close_mul hmp hmq (close_pow hmon) (ih q hh g w hmq hu
      (fun t ht htq => hc t ht (dvd_mul_of_dvd_right htq _)))


private theorem div_map (p : ℕ) {u : ℤ[X]}
    (hu : u.map (Int.castRingHom (ZMod p)) = 0) : C (p:ℤ) ∣ u := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h := congrArg (fun f => f.coeff i) hu
  simpa [coeff_map] using h

private theorem lift_one (p : ℕ) (H A : ℤ[X])
    (hd : H.map (Int.castRingHom (ZMod p)) ∣ A.map (Int.castRingHom (ZMod p))) :
    ∃ B, H ∣ A - C (p:ℤ)*B := by
  obtain ⟨f,hf⟩ := hd
  obtain ⟨g,rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    (ZMod.ringHom_surjective _) f
  obtain ⟨B,hB⟩ := div_map p (u := A-H*g) (by rw [Polynomial.map_sub, Polynomial.map_mul, hf, sub_self])
  exact ⟨B,g,by linear_combination hB⟩

private theorem lift_two (p : ℕ) (H A B : ℤ[X])
    (ha : H.map (Int.castRingHom (ZMod p)) ∣ A.map (Int.castRingHom (ZMod p)))
    (hb : H.map (Int.castRingHom (ZMod p)) ∣ B.map (Int.castRingHom (ZMod p))) :
    ∃ D, H ∣ A*B - C (p:ℤ)^2 * D := by
  obtain ⟨a,ha⟩ := lift_one p H A ha
  obtain ⟨b,hb⟩ := lift_one p H B hb
  refine ⟨a*b,?_⟩
  have h := dvd_add (dvd_mul_of_dvd_left ha B) (dvd_mul_of_dvd_right hb (C (p:ℤ)*a))
  convert h using 1
  ring

private theorem descend (p : ℕ) [hp : Fact p.Prime] (H A : ℤ[X])
    (hne : H.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hd : H ∣ C (p:ℤ) * A) :
    H.map (Int.castRingHom (ZMod p)) ∣ A.map (Int.castRingHom (ZMod p)) := by
  obtain ⟨W, hW⟩ := hd
  have hw : W.map (Int.castRingHom (ZMod p)) = 0 := by
    apply (mul_eq_zero.mp (show H.map (Int.castRingHom (ZMod p)) *
        W.map (Int.castRingHom (ZMod p)) = 0 by
      rw [← Polynomial.map_mul, ← hW]
      simp)).resolve_left hne
  obtain ⟨U,hU⟩ := div_map p hw
  have hcp : C (p:ℤ) ≠ 0 := by exact C_ne_zero.mpr (by exact_mod_cast hp.out.ne_zero)
  have he : A = H*U := by
    apply mul_left_cancel₀ hcp
    rw [hW,hU]
    ring
  rw [he, Polynomial.map_mul]
  exact dvd_mul_right _ _


private theorem lift_common (p m : ℕ) [hp : Fact p.Prime] (hp2 : 2 < p)
    (hm : ¬ p ∣ m) (F G : ℤ[X])
    (he : (X-1)^2 * (F*G) =
      (X+1)*(X^(m*p)-1) - C (2*((m:ℤ)*p))*(X-1))
    (h : (ZMod p)[X]) (hh : Prime h)
    (hf : h ∣ F.map (Int.castRingHom (ZMod p)))
    (hg : h ∣ G.map (Int.castRingHom (ZMod p)))
    (hy : h ∣ X^m-1) : h ∣ X-1 := by
  let R := Int.castRingHom (ZMod p)
  obtain ⟨H,hH⟩ := Polynomial.map_surjective R (ZMod.ringHom_surjective _) h
  let Y : ℤ[X] := X^m
  let S : ℤ[X] := ∑ i ∈ Finset.range p, Y^i
  have hY : h ∣ (Y-1).map R := by simpa [Y] using hy
  have hS : h ∣ S.map R := by
    have hu : h ∣ (∑ i ∈ Finset.range p, ((Y.map R)^i - 1)) := by
      apply Finset.dvd_sum
      intro i _
      rw [← geom_sum_mul]
      exact dvd_mul_of_dvd_right (by simpa using hY) _
    rw [Finset.sum_sub_distrib] at hu
    simpa [S, Polynomial.map_sum] using hu
  obtain ⟨D,hD⟩ := lift_two p H (Y-1) S (by rw [show H.map _ = h from hH]; exact hY)
    (by rw [show H.map _ = h from hH]; exact hS)
  have heq : (Y-1)*S = X^(m*p)-1 := by
    dsimp [S,Y]
    rw [mul_geom_sum, pow_mul]
  rw [heq] at hD
  obtain ⟨E,hE⟩ := lift_two p H F G (by rw [show H.map _ = h from hH]; exact hf)
    (by rw [show H.map _ = h from hH]; exact hg)
  let W := (X+1)*D - (X-1)^2*E
  have hd : H ∣ C (p:ℤ) * (C (2*(m:ℤ))*(X-1) - C (p:ℤ)*W) := by
    have hs := dvd_sub (dvd_mul_of_dvd_right hD (X+1)) (dvd_mul_of_dvd_right hE ((X-1)^2))
    convert hs using 1
    dsimp [W]
    rw [show C (2*((m:ℤ)*p)) = C (p:ℤ) * (C (2*(m:ℤ)) : ℤ[X]) by
      rw [← map_mul]; congr 1; ring] at he
    linear_combination he
  have hd' := descend p H _ (by rw [show H.map _ = h from hH]; exact hh.ne_zero) hd
  change H.map R ∣ Polynomial.map R _ at hd'
  rw [hH] at hd'
  have hu : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp2)
  have hv : (m:ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm
  have hnn : (2:ZMod p)*m ≠ 0 := mul_ne_zero hu hv
  have hu' : IsUnit (C ((2:ZMod p)*m)) := (isUnit_iff_ne_zero.mpr hnn).map C
  have hs : h ∣ C ((2:ZMod p)*m) * (X-1) := by
    rw [map_mul, map_ofNat, map_natCast]
    simpa [R] using hd'
  exact (hh.dvd_or_dvd hs).resolve_left (fun hdiv => hh.not_isUnit (isUnit_of_dvd_unit hdiv hu'))

end ProgressionTrace

private theorem theory_trace (n p : ℕ) [Fact p.Prime] (hp : 2 < p) (hdiv : p ∣ n+1)
    (hnot : ¬ p^2 ∣ n+1) (F G : ℤ[X]) (hf : F.Monic) (hd : 0 < F.natDegree)
    (he : (X-1)^2 * (F*G) = (X+1)*(X^(n+1)-1) - C (2*((n:ℤ)+1))*(X-1)) :
    (p:ℤ) ∣ F.coeff 0 * F.coeff (F.natDegree-1) - F.coeff 1 := by
  obtain ⟨m,hm⟩ := hdiv
  have hm' : ¬p ∣ m := by
    intro ht
    apply hnot
    rw [hm, sq]
    exact mul_dvd_mul_left _ ht
  rw [hm, mul_comm p m, show (n:ℤ)+1 = (m:ℤ)*p by exact_mod_cast hm.trans (Nat.mul_comm p m)] at he
  let R := Int.castRingHom (ZMod p)
  let f := F.map R
  let g := G.map R
  let u : (ZMod p)[X] := X^m-1
  have he' : f*((X-1)^2*g) = (X+1)*u^p := by
    have hx := congrArg (Polynomial.map R) he
    have hy : (X-1)^2*(f*g) = (X+1)*u^p := by
      dsimp [f,g,u,R] at *
      rw [sub_pow_char (X^m : (ZMod p)[X]) 1 (p := p), one_pow, ← pow_mul]
      simpa using hx
    rw [← hy]
    ring
  have htr := ProgressionTrace.strip_trace f _ u (hf.map R) he' (by
    intro h hh hdf hdg
    rcases hh.dvd_or_dvd hdg with hv | hv
    · exact Or.inl (hh.dvd_of_dvd_pow hv)
    have hprod : h ∣ (X+1)*u^p := he' ▸ dvd_mul_of_dvd_left hdf _
    rcases hh.dvd_or_dvd hprod with ht | ht
    · exact Or.inr ht
    exact Or.inl (ProgressionTrace.lift_common p m hp hm' F G he h hh hdf hv
      (hh.dvd_of_dvd_pow ht)))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  dsimp [f] at htr
  rw [nextCoeff_map_of_leadingCoeff_ne_zero R (by simp [hf.leadingCoeff]),
    coeff_map, coeff_map, nextCoeff_of_natDegree_pos hd] at htr
  simpa [R, sub_eq_zero] using htr

private theorem P_succ (m : ℕ) :
    P (m + 1) = X * P m + C (2 * ((m : ℤ) + 1) + 1) := by
  unfold P
  rw [Finset.sum_range_succ _ (m + 1), Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hsub : m + 1 - k = (m - k) + 1 := by omega
  rw [hsub, pow_succ']
  ring

private theorem quadrinomial_id (n : ℕ) :
    (X - 1 : ℤ[X]) ^ 2 * P n =
      (X + 1) * (X ^ (n + 1) - 1) - C (2 * ((n : ℤ) + 1)) * (X - 1) := by
  induction n with
  | zero =>
    simp [P]
    ring
  | succ m ih =>
    rw [P_succ, mul_add]
    have hmul : (X - 1 : ℤ[X]) ^ 2 * (X * P m) = X * ((X - 1) ^ 2 * P m) := by ring
    rw [hmul, ih]
    push_cast
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring

private theorem P_coeff (n j : ℕ) :
    (P n).coeff j = if j ≤ n then 2 * ((n - j : ℕ) : ℤ) + 1 else 0 := by
  simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single (n - j)]
    · have hsub : n - (n - j) = j := Nat.sub_sub_self hj
      simp [hsub]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      have : j ≠ n - k := by omega
      simp [this]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have : j ≠ n - k := by omega
    simp [this]

private theorem P_natDegree (n : ℕ) : (P n).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [P_coeff]
    have : ¬ m ≤ n := by omega
    simp [this]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [P_coeff]
    simp

private theorem P_monic (n : ℕ) : (P n).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, P_natDegree, P_coeff]
  simp

private theorem P_eval_zero (n : ℕ) : (P n).eval 0 = 2 * (n : ℤ) + 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, P_coeff]
  simp

private theorem P_eval_one (n : ℕ) : (P n).eval 1 = ((n : ℤ) + 1) ^ 2 := by
  induction n with
  | zero => simp [P]
  | succ m ih =>
    rw [P_succ, eval_add, eval_mul, eval_X, eval_C, ih]
    push_cast; ring

private theorem P_eval_neg_one (n : ℕ) : (P n).eval (-1) = (n : ℤ) + 1 := by
  have h := congrArg (Polynomial.eval (-1 : ℤ)) (quadrinomial_id n)
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_C] at h
  linarith

private theorem P_coeff_one (n : ℕ) (hn : 1 ≤ n) : (P n).coeff 1 = 2 * (n : ℤ) - 1 := by
  rw [P_coeff]
  simp only [hn, ↓reduceIte]
  omega

private theorem not_irred_of_dvd_two_mul_add_one (n p : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hdvd : p ∣ 2 * n + 1) : ¬ Irreducible ((P n).map (Int.castRingHom (ZMod p))) := by
  intro hirr
  set Q := (P n).map (Int.castRingHom (ZMod p))
  have hdegQ : Q.natDegree = n := by
    rw [show Q = (P n).map (Int.castRingHom (ZMod p)) from rfl,
      (P_monic n).natDegree_map, P_natDegree]
  have hroot0 : Q.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, P_coeff]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, eq_intCast]
    have : ((2 * (n : ℤ) + 1 : ℤ) : ZMod p) = ((2 * n + 1 : ℕ) : ZMod p) := by push_cast; rfl
    rw [this, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hXdvd : (X : (ZMod p)[X]) ∣ Q := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact hroot0
  rcases hXdvd with ⟨R, hR⟩
  rcases hirr.isUnit_or_isUnit hR with hXu | hRu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hXu
    simp at this
  · have hdegR : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hRu
    have hR0 : R ≠ 0 := hRu.ne_zero
    have hQdeg : Q.natDegree = 1 := by
      rw [hR, Polynomial.natDegree_mul Polynomial.X_ne_zero hR0, Polynomial.natDegree_X, hdegR]
    omega

private theorem not_irred_of_dvd_add_one (n p : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hdvd : p ∣ n + 1) : ¬ Irreducible ((P n).map (Int.castRingHom (ZMod p))) := by
  intro hirr
  set Q := (P n).map (Int.castRingHom (ZMod p))
  have hdegQ : Q.natDegree = n := by
    rw [show Q = (P n).map (Int.castRingHom (ZMod p)) from rfl,
      (P_monic n).natDegree_map, P_natDegree]
  have hroot1 : Q.eval 1 = 0 := by
    have h1 : Q.eval 1 = Int.castRingHom (ZMod p) ((P n).eval 1) := by
      have := Polynomial.hom_eval₂ (P n) (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (1 : ℤ)
      simp [Q] at this ⊢
    rw [h1, P_eval_one]
    have : Int.castRingHom (ZMod p) (((n : ℤ) + 1) ^ 2) = (((n + 1 : ℕ) : ZMod p) ^ 2) := by
      simp [Int.cast_add, Int.cast_pow]
    rw [this, (ZMod.natCast_eq_zero_iff (n + 1) p).mpr hdvd]
    simp
  have hXdvd : (X - C (1 : ZMod p)) ∣ Q := Polynomial.dvd_iff_isRoot.mpr hroot1
  rcases hXdvd with ⟨R, hR⟩
  rcases hirr.isUnit_or_isUnit hR with hXu | hRu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hXu
    rw [Polynomial.natDegree_X_sub_C] at this
    omega
  · have hdegR : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hRu
    have hR0 : R ≠ 0 := hRu.ne_zero
    have hX1ne : (X - C (1 : ZMod p)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hQdeg : Q.natDegree = 1 := by
      rw [hR, Polynomial.natDegree_mul hX1ne hR0, Polynomial.natDegree_X_sub_C, hdegR]
    omega

private theorem P_map_zmod2 (n : ℕ) :
    (P n).map (Int.castRingHom (ZMod 2)) = ∑ k ∈ Finset.range (n + 1), (X : (ZMod 2)[X]) ^ k := by
  ext j
  rw [Polynomial.coeff_map, P_coeff, finsetSum_coeff]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp only [coeff_X_pow_self, eq_intCast]
      have : ((2 * ((n - j : ℕ) : ℤ) + 1 : ℤ) : ZMod 2) = 1 := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := rfl
        simp [h2]
      exact this
    · intro k _ hne; simp [coeff_X_pow, hne.symm]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  · rw [map_zero, eq_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have : j ≠ k := by omega
    simp [coeff_X_pow, this]

private theorem irred_zmod2_mp (n : ℕ) (hn : 2 ≤ n)
    (hirr0 : Irreducible ((P n).map (Int.castRingHom (ZMod 2)))) :
    Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n := by
  set Q : (ZMod 2)[X] := ∑ k ∈ Finset.range (n + 1), X ^ k
  have hQ_eqP : Q = (P n).map (Int.castRingHom (ZMod 2)) := (P_map_zmod2 n).symm
  have hirr : Irreducible Q := hQ_eqP ▸ hirr0
  have hQ_monic : Q.Monic := hQ_eqP ▸ (P_monic n).map (Int.castRingHom (ZMod 2))
  have hQ_deg : Q.natDegree = n := by
    rw [hQ_eqP, (P_monic n).natDegree_map, P_natDegree]
  have hQ_mul : Q * (X - 1 : (ZMod 2)[X]) = X ^ (n + 1) - 1 := geom_sum_mul X (n + 1)
  have hprime : Nat.Prime (n + 1) := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega, ?_⟩
    intro a ha1 halt hdvd
    rcases hdvd with ⟨b, hab⟩
    have hb1 : 1 < b := by nlinarith
    let A : (ZMod 2)[X] := ∑ i ∈ Finset.range a, X ^ i
    let B : (ZMod 2)[X] := ∑ j ∈ Finset.range b, (X ^ a) ^ j
    have hfac : Q = A * B := by
      have h1 : A * (X - 1) = X ^ a - 1 := geom_sum_mul X a
      have h2 : B * (X ^ a - 1) = (X ^ a) ^ b - 1 := geom_sum_mul (X ^ a) b
      have hmul : (A * B) * (X - 1) = Q * (X - 1) := by
        calc (A * B) * (X - 1) = B * (A * (X - 1)) := by ring
          _ = B * (X ^ a - 1) := by rw [h1]
          _ = (X ^ a) ^ b - 1 := h2
          _ = X ^ (n + 1) - 1 := by rw [← pow_mul, ← hab]
          _ = Q * (X - 1) := hQ_mul.symm
      exact (mul_right_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ZMod 2)) hmul).symm
    have hdegA : A.natDegree = a - 1 := by
      apply le_antisymm
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro m hm; simp only [A, finsetSum_coeff, coeff_X_pow]
        apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_range] at hi
        have : m ≠ i := by omega
        simp [this]
      · apply Polynomial.le_natDegree_of_ne_zero
        simp only [A, finsetSum_coeff, coeff_X_pow]
        rw [Finset.sum_eq_single (a - 1)]
        · simp
        · intro i _ hne; simp [hne.symm]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    have hdegB : B.natDegree = a * (b - 1) := by
      apply le_antisymm
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro m hm; simp only [B, finsetSum_coeff, ← pow_mul, coeff_X_pow]
        apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj
        have hle : a * j ≤ a * (b - 1) := Nat.mul_le_mul_left a (by omega)
        have : m ≠ a * j := by omega
        simp [this]
      · apply Polynomial.le_natDegree_of_ne_zero
        simp only [B, finsetSum_coeff, ← pow_mul, coeff_X_pow]
        rw [Finset.sum_eq_single (b - 1)]
        · simp
        · intro j _ hne
          have : a * (b - 1) ≠ a * j := by
            intro h; exact hne (Nat.eq_of_mul_eq_mul_left (by omega) h.symm)
          simp [this]
        · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
    rcases hirr.isUnit_or_isUnit hfac with hAu | hBu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hAu; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hBu
      have hpos : 1 ≤ a * (b - 1) := Nat.mul_pos (by omega) (by omega)
      omega
  refine ⟨hprime, ?_⟩
  have : Fact (Nat.Prime (n + 1)) := ⟨hprime⟩
  have : Fact (Irreducible Q) := ⟨hirr⟩
  have h2ne0 : (2 : ZMod (n + 1)) ≠ 0 := by
    intro h0
    rw [show (2 : ZMod (n + 1)) = ((2 : ℕ) : ZMod (n + 1)) from rfl,
      ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  set d := orderOf (2 : ZMod (n + 1))
  have hferm : (2 : ZMod (n + 1)) ^ n = 1 := by
    simpa [Nat.add_sub_cancel] using ZMod.pow_card_sub_one_eq_one h2ne0
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, hferm⟩)
  have hd_dvd : d ∣ n := orderOf_dvd_of_pow_eq_one hferm
  have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
  let K := AdjoinRoot Q
  let α : K := AdjoinRoot.root Q
  have hα_pow : α ^ (n + 1) = 1 := by
    have hQα : aeval α Q = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h1 := congrArg (aeval α) hQ_mul
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, hQα, zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have h2d_dvd : (n + 1) ∣ (2 ^ d - 1) := by
    have hpow : (2 : ZMod (n + 1)) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod (n + 1))
    have hge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have h1 : ((2 ^ d - 1 : ℕ) : ZMod (n + 1)) = 0 := by
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp h1
  have hα_frob : α ^ (2 ^ d) = α := by
    rcases h2d_dvd with ⟨m, hm⟩
    have hge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by omega)
    have h2d : 2 ^ d = (n + 1) * m + 1 := by omega
    rw [h2d, pow_succ, pow_mul, hα_pow, one_pow, one_mul]
  have hK_frob : ∀ x : K, x ^ (2 ^ d) = x := by
    intro x
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hhom : ∀ y z : K, (y + z) ^ (2 ^ d) = y ^ (2 ^ d) + z ^ (2 ^ d) := fun y z =>
      add_pow_char_pow (p := 2) y z d
    refine AdjoinRoot.induction_on Q x ?_
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hhom, hp, hq]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      rw [mul_pow, ← pow_mul, mul_comm k (2 ^ d), pow_mul, hα_frob]
      congr 1
      rw [← map_pow]
      congr 1
      fin_cases c
      · exact zero_pow (by positivity : 2 ^ d ≠ 0)
      · exact one_pow _
  let pb := AdjoinRoot.powerBasis hQ_monic.ne_zero
  let _ : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hcardK : Fintype.card K = 2 ^ n := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv]
    simp [pb, AdjoinRoot.powerBasis_dim, hQ_deg]
  have hpoly_ne : (X ^ (2 ^ d) - X : K[X]) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : K[X] => p.coeff (2 ^ d)) h0
    have hgt : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
    simp only [coeff_sub, coeff_X_pow_self, coeff_X, coeff_zero] at hcoeff
    have hne : (2 ^ d : ℕ) ≠ 1 := by omega
    simp [hne.symm] at hcoeff
  have hpoly_deg : (X ^ (2 ^ d) - X : K[X]).natDegree ≤ 2 ^ d := by
    simpa using Polynomial.natDegree_sub_le_of_le
      (Polynomial.natDegree_X_pow_le (2 ^ d))
      (le_trans Polynomial.natDegree_X_le (Nat.one_le_pow d 2 (by omega)))
  have hcard_le : Fintype.card K ≤ 2 ^ d := by
    have hsub : (Finset.univ : Finset K) ⊆ (X ^ (2 ^ d) - X : K[X]).roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
      simp [hK_frob x]
    calc Fintype.card K = (Finset.univ : Finset K).card := rfl
      _ ≤ (X ^ (2 ^ d) - X : K[X]).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (X ^ (2 ^ d) - X : K[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ (2 ^ d) - X : K[X]).natDegree := Polynomial.card_roots' _
      _ ≤ 2 ^ d := hpoly_deg
  rw [hcardK] at hcard_le
  have hn_le_d : n ≤ d := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard_le
  omega

private theorem irred_zmod2_mpr (n : ℕ) (hn : 2 ≤ n)
    (hprime : Nat.Prime (n + 1)) (hord : orderOf (2 : ZMod (n + 1)) = n) :
    Irreducible ((P n).map (Int.castRingHom (ZMod 2))) := by
  rw [P_map_zmod2]
  set Q : (ZMod 2)[X] := ∑ k ∈ Finset.range (n + 1), X ^ k
  have hQ_eqP : Q = (P n).map (Int.castRingHom (ZMod 2)) := (P_map_zmod2 n).symm
  have hQ_monic : Q.Monic := hQ_eqP ▸ (P_monic n).map (Int.castRingHom (ZMod 2))
  have hQ_deg : Q.natDegree = n := by
    rw [hQ_eqP, (P_monic n).natDegree_map, P_natDegree]
  have hQ_mul : Q * (X - 1 : (ZMod 2)[X]) = X ^ (n + 1) - 1 := geom_sum_mul X (n + 1)
  have : Fact (Nat.Prime (n + 1)) := ⟨hprime⟩
  have hQ_ne0 : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_not_unit : ¬ IsUnit Q := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rcases WfDvdMonoid.exists_irreducible_factor hQ_not_unit hQ_ne0 with ⟨f, hfirr, hfdvd⟩
  have hf_deg_pos : 0 < f.natDegree := by
    by_contra h0
    have hd0 : f.natDegree = 0 := by omega
    have hf_ne : f ≠ 0 := hfirr.ne_zero
    have hunit : IsUnit f := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc; apply hf_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hc, map_zero]))
    exact hfirr.not_isUnit hunit
  have hf_deg_le : f.natDegree ≤ n := by
    rw [← hQ_deg]
    exact Polynomial.natDegree_le_of_dvd hfdvd hQ_ne0
  have : Fact (Irreducible f) := ⟨hfirr⟩
  let K := AdjoinRoot f
  let α : K := AdjoinRoot.root f
  have hQα : aeval α Q = 0 := by
    rcases hfdvd with ⟨g, hg⟩
    rw [hg, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hα_pow : α ^ (n + 1) = 1 := by
    have h1 := congrArg (aeval α) hQ_mul
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, hQα, zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have hα_ne1 : α ≠ 1 := by
    intro h1
    rw [h1] at hQα
    have hQ1 : aeval (1 : K) Q = ((n + 1 : ℕ) : K) := by
      simp [Q, map_sum, map_pow]
    rw [hQ1] at hQα
    have hodd : Odd (n + 1) := hprime.odd_of_ne_two (by omega)
    have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
    rw [CharP.cast_eq_zero_iff K 2 (n + 1)] at hQα
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hQα)
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n + 1 ≠ 0)] at hα_pow
    exact zero_ne_one hα_pow
  have hordα : orderOf α = n + 1 := by
    have hdvd : orderOf α ∣ n + 1 := orderOf_dvd_of_pow_eq_one hα_pow
    rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (orderOf_eq_one_iff.mp h1) hα_ne1
    · exact heq
  let pb := AdjoinRoot.powerBasis hfirr.ne_zero
  let _ : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hcardK : Fintype.card K = 2 ^ f.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv]
    simp [pb, AdjoinRoot.powerBasis_dim]
  let u : Kˣ := Units.mk0 α hα_ne0
  have hordu : orderOf u = n + 1 := by
    rw [← orderOf_units]
    exact hordα
  have hcard_dvd : (n + 1) ∣ (2 ^ f.natDegree - 1) := by
    rw [← hordu, ← hcardK, ← Fintype.card_units]
    exact orderOf_dvd_card
  have h2pow : (2 : ZMod (n + 1)) ^ f.natDegree = 1 := by
    have hge : 1 ≤ 2 ^ f.natDegree := Nat.one_le_pow _ 2 (by omega)
    have h0 : ((2 ^ f.natDegree - 1 : ℕ) : ZMod (n + 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hcard_dvd
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hn_dvd_f : n ∣ f.natDegree := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h2pow
  have hdeg_eq : f.natDegree = n :=
    le_antisymm hf_deg_le (Nat.le_of_dvd hf_deg_pos hn_dvd_f)
  rcases hfdvd with ⟨g, hg⟩
  have hg_ne0 : g ≠ 0 := by intro h0; rw [h0, mul_zero] at hg; exact hQ_ne0 hg
  have hg_deg : g.natDegree = 0 := by
    have := Polynomial.natDegree_mul hfirr.ne_zero hg_ne0
    rw [← hg, hQ_deg, hdeg_eq] at this
    omega
  have hg_unit : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro hc; apply hg_ne0; rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, hc, map_zero]))
  rw [hg]
  exact (associated_mul_unit_right f g hg_unit).irreducible hfirr

/-- Linear telescoping identity for `(X - 1) * P n`. -/
private theorem X_sub_one_mul_P (n : ℕ) :
    (X - 1 : ℤ[X]) * P n =
      X ^ (n + 1) + 2 * (∑ k ∈ Finset.range n, (X : ℤ[X]) ^ (k + 1)) - C (2 * (n : ℤ) + 1) := by
  induction n with
  | zero => simp [P]
  | succ m ih =>
    rw [P_succ, mul_add]
    have hmul : (X - 1 : ℤ[X]) * (X * P m) = X * ((X - 1) * P m) := by ring
    rw [hmul, ih]
    rw [Finset.sum_range_succ' _ m]
    have hshift : X * (∑ k ∈ Finset.range m, (X : ℤ[X]) ^ (k + 1)) =
        ∑ k ∈ Finset.range m, (X : ℤ[X]) ^ (k + 1 + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_succ', pow_succ']
      ring
    have h1 : (X : ℤ[X]) * (X ^ (m + 1) + 2 * (∑ k ∈ Finset.range m, X ^ (k + 1)) -
        C (2 * (m : ℤ) + 1)) =
        X ^ (m + 2) + 2 * (∑ k ∈ Finset.range m, X ^ (k + 1 + 1)) -
        X * C (2 * (m : ℤ) + 1) := by
      rw [mul_sub, mul_add, ← pow_succ', ← mul_assoc, mul_comm X (2 : ℤ[X]), mul_assoc, hshift]
    rw [h1]
    push_cast
    simp only [map_add, map_mul, map_one, map_ofNat]
    ring

/-- Eneström-Kakeya lower bound: every complex root `z` of `P n` (`n ≥ 1`) satisfies `1 < ‖z‖`. -/
private theorem root_norm_gt_one (n : ℕ) (hn : 1 ≤ n) (z : ℂ)
    (hz : aeval z (P n) = 0) : 1 < ‖z‖ := by
  by_contra hle
  push Not at hle
  have h1 := congrArg (aeval z) (X_sub_one_mul_P n)
  simp only [map_mul, map_sub, map_add, map_pow, map_sum, map_ofNat, aeval_X, aeval_C,
    map_one, hz, mul_zero] at h1
  have hsum_eq : z ^ (n + 1) + 2 * ∑ k ∈ Finset.range n, z ^ (k + 1) = (2 * (n : ℤ) + 1 : ℂ) := by
    have h1' : (0 : ℂ) = z ^ (n + 1) + 2 * ∑ k ∈ Finset.range n, z ^ (k + 1) -
        ((2 * (n : ℤ) + 1 : ℤ) : ℂ) := by
      simpa using h1
    push_cast at h1' ⊢
    linear_combination -h1'
  have hre := congrArg Complex.re hsum_eq
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, Complex.re_sum, Complex.intCast_re, Complex.one_re] at hre
  have hpow_re : ∀ k : ℕ, (z ^ (k + 1)).re ≤ 1 := fun k => by
    calc (z ^ (k + 1)).re ≤ ‖z ^ (k + 1)‖ := Complex.re_le_norm _
      _ = ‖z‖ ^ (k + 1) := norm_pow z (k + 1)
      _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg z) hle (k + 1)
      _ = 1 := one_pow _
  -- Split off k = 0 from range n (since n ≥ 1)
  have hsplit : ∑ k ∈ Finset.range n, (z ^ (k + 1)).re =
      z.re + ∑ k ∈ Finset.range (n - 1), (z ^ (k + 2)).re := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one, add_comm, Nat.succ_sub_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 2
    omega
  have htail_le : ∑ k ∈ Finset.range (n - 1), (z ^ (k + 2)).re ≤ (n - 1 : ℕ) := by
    calc ∑ k ∈ Finset.range (n - 1), (z ^ (k + 2)).re
        ≤ ∑ _k ∈ Finset.range (n - 1), (1 : ℝ) := Finset.sum_le_sum fun k _ => hpow_re (k + 1)
      _ = (n - 1 : ℕ) := by simp
  have hre_ge1 : 1 ≤ z.re := by
    have htop := hpow_re n
    rw [hsplit] at hre
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hn_cast] at htail_le
    have : (2 * (n : ℤ) + 1 : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; rfl
    linarith
  have hz_eq1 : z = 1 := by
    have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have hnsq : ‖z‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hle 2
      rw [Complex.sq_norm, Complex.normSq_apply] at hnsq
      nlinarith
    have him0 : z.im = 0 := by nlinarith
    have hre1 : z.re = 1 := by nlinarith
    exact Complex.ext hre1 him0
  rw [hz_eq1] at hz
  have hP1 : aeval (1 : ℂ) (P n) = (((P n).eval 1 : ℤ) : ℂ) := by
    have := Polynomial.hom_eval₂ (P n) (RingHom.id ℤ) (Int.castRingHom ℂ) (1 : ℤ)
    simp [Polynomial.aeval_def] at this ⊢
  rw [hP1, P_eval_one] at hz
  have hpos : (0 : ℤ) < ((n : ℤ) + 1) ^ 2 := by positivity
  exact (ne_of_gt (by exact_mod_cast hpos : (0 : ℝ) < ((((n : ℤ) + 1) ^ 2 : ℤ) : ℂ).re))
    (by rw [hz]; simp)

/-- Eneström-Kakeya upper bound: every complex root `z` of `P n` (`n ≥ 1`) satisfies `‖z‖ ≤ 3`. -/
private theorem root_norm_le_three (n : ℕ) (hn : 1 ≤ n) (z : ℂ)
    (hz : aeval z (P n) = 0) : ‖z‖ ≤ 3 := by
  by_contra hgt
  push Not at hgt
  set y : ℂ := z / 3
  have hy_gt : 1 < ‖y‖ := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hz_eq : z = 3 * y := by dsimp [y]; ring
  -- Express aeval (3 * y) (P n) = ∑ j ∈ range (n + 1), c j * y ^ j
  let c : ℕ → ℝ := fun j => (2 * (n - j) + 1 : ℕ) * (3 : ℝ) ^ j
  have haeval_eq : aeval z (P n) = ∑ j ∈ Finset.range (n + 1), (c j : ℂ) * y ^ j := by
    rw [P, map_sum]
    rw [← Finset.sum_range_reflect (fun k => aeval z (C (2 * (k : ℤ) + 1) * X ^ (n - k))) (n + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub1 : n + 1 - 1 - j = n - j := by omega
    have hsub2 : n - (n - j) = j := Nat.sub_sub_self (by omega)
    rw [hsub1, hsub2, map_mul, aeval_C, map_pow, aeval_X, hz_eq, mul_pow]
    simp only [c, eq_intCast]
    push_cast
    ring
  have hsum0 : ∑ j ∈ Finset.range (n + 1), (c j : ℂ) * y ^ j = 0 := haeval_eq.symm.trans hz
  -- Telescoping identity: (y - 1) * ∑_{j ≤ n} c j * y^j
  --   = c n * y^(n+1) - (c 0 + ∑_{j < n} (c (j+1) - c j) * y^(j+1))
  have hteles : (y - 1) * (∑ j ∈ Finset.range (n + 1), (c j : ℂ) * y ^ j) =
      (c n : ℂ) * y ^ (n + 1) -
      ((c 0 : ℂ) + ∑ j ∈ Finset.range n, ((c (j + 1) - c j : ℝ) : ℂ) * y ^ (j + 1)) := by
    have h1 : y * (∑ j ∈ Finset.range (n + 1), (c j : ℂ) * y ^ j) =
        (c n : ℂ) * y ^ (n + 1) + ∑ j ∈ Finset.range n, (c j : ℂ) * y ^ (j + 1) := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum, add_comm]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro j _; ring
    have h2 : ∑ j ∈ Finset.range (n + 1), (c j : ℂ) * y ^ j =
        (c 0 : ℂ) + ∑ j ∈ Finset.range n, (c (j + 1) : ℂ) * y ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [sub_mul, one_mul, h1, h2]
    have hsub_sum : ∑ j ∈ Finset.range n, ((c (j + 1) - c j : ℝ) : ℂ) * y ^ (j + 1) =
        ∑ j ∈ Finset.range n, (c (j + 1) : ℂ) * y ^ (j + 1) -
        ∑ j ∈ Finset.range n, (c j : ℂ) * y ^ (j + 1) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast; ring
    rw [hsub_sum]; ring
  rw [hsum0, mul_zero] at hteles
  have hmain : (c n : ℂ) * y ^ (n + 1) =
      (c 0 : ℂ) + ∑ j ∈ Finset.range n, ((c (j + 1) - c j : ℝ) : ℂ) * y ^ (j + 1) :=
    (sub_eq_zero.mp hteles.symm)
  have hcn_pos : 0 < c n := by simp [c]
  have hc0_pos : 0 < c 0 := by simp [c]; positivity
  have hdiff_nonneg : ∀ j ∈ Finset.range n, 0 ≤ c (j + 1) - c j := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [c]
    have hsub : n - (j + 1) + 1 = n - j := by omega
    have hcast : ((2 * (n - j) + 1 : ℕ) : ℝ) = ((2 * (n - (j + 1)) + 1 : ℕ) : ℝ) + 2 := by
      have : 2 * (n - j) + 1 = 2 * (n - (j + 1)) + 1 + 2 := by omega
      exact_mod_cast this
    rw [pow_succ, hcast]
    have h1 : (1 : ℝ) ≤ ((2 * (n - (j + 1)) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (n - (j + 1)) + 1)
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ j := by positivity
    nlinarith
  have hsum_diff : c 0 + ∑ j ∈ Finset.range n, (c (j + 1) - c j) = c n := by
    rw [Finset.sum_range_sub c n]; ring
  have hnorm_lhs : ‖(c n : ℂ) * y ^ (n + 1)‖ = c n * ‖y‖ ^ (n + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcn_pos), norm_pow]
  have hnorm_rhs : ‖(c 0 : ℂ) + ∑ j ∈ Finset.range n, ((c (j + 1) - c j : ℝ) : ℂ) * y ^ (j + 1)‖ ≤
      c 0 + ∑ j ∈ Finset.range n, (c (j + 1) - c j) * ‖y‖ ^ (j + 1) := by
    calc ‖(c 0 : ℂ) + ∑ j ∈ Finset.range n, ((c (j + 1) - c j : ℝ) : ℂ) * y ^ (j + 1)‖
        ≤ ‖(c 0 : ℂ)‖ + ‖∑ j ∈ Finset.range n, ((c (j + 1) - c j : ℝ) : ℂ) * y ^ (j + 1)‖ :=
          norm_add_le _ _
      _ ≤ c 0 + ∑ j ∈ Finset.range n, ‖((c (j + 1) - c j : ℝ) : ℂ) * y ^ (j + 1)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc0_pos)]
          gcongr
          exact norm_sum_le _ _
      _ = c 0 + ∑ j ∈ Finset.range n, (c (j + 1) - c j) * ‖y‖ ^ (j + 1) := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdiff_nonneg j hj), norm_pow]
  have hbound : c 0 + ∑ j ∈ Finset.range n, (c (j + 1) - c j) * ‖y‖ ^ (j + 1) <
      c n * ‖y‖ ^ (n + 1) := by
    have hyn_ge : 1 < ‖y‖ ^ n := one_lt_pow₀ hy_gt (by omega)
    have h1 : c 0 < c 0 * ‖y‖ ^ n := lt_mul_of_one_lt_right hc0_pos hyn_ge
    have h2 : ∑ j ∈ Finset.range n, (c (j + 1) - c j) * ‖y‖ ^ (j + 1) ≤
        ∑ j ∈ Finset.range n, (c (j + 1) - c j) * ‖y‖ ^ n := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_of_lt hy_gt) (by omega : j + 1 ≤ n)) (hdiff_nonneg j hj)
    have h3 : c 0 * ‖y‖ ^ n + ∑ j ∈ Finset.range n, (c (j + 1) - c j) * ‖y‖ ^ n =
        c n * ‖y‖ ^ n := by
      rw [← Finset.sum_mul, ← add_mul, hsum_diff]
    have h4 : c n * ‖y‖ ^ n < c n * ‖y‖ ^ (n + 1) := by
      rw [pow_succ]
      have hpos : 0 < c n * ‖y‖ ^ n := mul_pos hcn_pos (by positivity)
      nlinarith
    linarith
  have hEq := congrArg norm hmain
  rw [hnorm_lhs] at hEq
  linarith

/-- Multiset product Vieta identities for `Q = (S.map (fun a => X - C a)).prod`. -/
private theorem multiset_prod_monic (S : Multiset ℂ) :
    (S.map fun a => (X - C a : ℂ[X])).prod.Monic := by
  induction S using Multiset.induction_on with
  | empty => simp [Polynomial.monic_one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (Polynomial.monic_X_sub_C a).mul ih

private theorem multiset_prod_natDegree (S : Multiset ℂ) :
    (S.map fun a => (X - C a : ℂ[X])).prod.natDegree = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero (multiset_prod_monic s).ne_zero,
      Polynomial.natDegree_X_sub_C, ih, add_comm]

private theorem multiset_prod_coeff_zero (S : Multiset ℂ) :
    (S.map fun a => (X - C a : ℂ[X])).prod.coeff 0 = (-1 : ℂ) ^ S.card * S.prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub, ih]
    rw [pow_succ]
    ring

private theorem multiset_prod_coeff_top_sub_one (S : Multiset ℂ) (hS : 0 < S.card) :
    (S.map fun a => (X - C a : ℂ[X])).prod.coeff (S.card - 1) = -S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp at hS
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons,
      Multiset.sum_cons, Nat.add_sub_cancel]
    set Q := (s.map fun b => (X - C b : ℂ[X])).prod
    by_cases hs : s.card = 0
    · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs
      subst hs0
      simp [Q]
    · have hcoeff : ((X - C a) * Q).coeff s.card = Q.coeff (s.card - 1) - a * Q.coeff s.card := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hX : (X * Q).coeff s.card = Q.coeff (s.card - 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
          rw [hk, Polynomial.coeff_X_mul, Nat.succ_sub_one]
        rw [hX]
      have hQtop : Q.coeff s.card = 1 := by
        have hm := multiset_prod_monic s
        have hd := multiset_prod_natDegree s
        rw [← hd]
        exact hm.leadingCoeff
      rw [hcoeff, ih (Nat.pos_of_ne_zero hs), hQtop]
      ring

private theorem multiset_prod_coeff_one (S : Multiset ℂ) (hne : ∀ a ∈ S, a ≠ 0) :
    (S.map fun a => (X - C a : ℂ[X])).prod.coeff 1 =
      -((S.map fun a => (X - C a : ℂ[X])).prod.coeff 0) * (S.map Inv.inv).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    have ha0 : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
    have hs0 : ∀ b ∈ s, b ≠ 0 := fun b hb => hne b (Multiset.mem_cons_of_mem hb)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    set Q := (s.map fun b => (X - C b : ℂ[X])).prod
    have hc1 : ((X - C a) * Q).coeff 1 = Q.coeff 0 - a * Q.coeff 1 := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hc0 : ((X - C a) * Q).coeff 0 = -a * Q.coeff 0 := by
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
        Polynomial.coeff_C_zero, zero_sub]
    rw [hc1, hc0, ih hs0]
    field_simp [ha0]
    ring

/-- Zero-calculus elementary inequality: for `1 ≤ r ≤ 3`, `r - r⁻¹ ≤ 4 * Real.log r`. -/
private theorem sub_inv_le_four_log (r : ℝ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    r - r⁻¹ ≤ 4 * Real.log r := by
  have hrpos : 0 < r := by linarith
  have hlog : 1 - r⁻¹ ≤ Real.log r := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
    rw [Real.log_inv] at h1
    linarith
  have hnonneg : 0 ≤ 1 - r⁻¹ := by
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
    linarith
  have hfactor : r - r⁻¹ = (r + 1) * (1 - r⁻¹) := by field_simp; ring
  rw [hfactor]
  nlinarith

private theorem multiset_norm_prod (T : Multiset ℂ) :
    ‖T.prod‖ = (T.map norm).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem multiset_prod_gt_one (T : Multiset ℂ) (hne : T ≠ 0)
    (hgt : ∀ a ∈ T, 1 < ‖a‖) : (1 : ℝ) < (T.map norm).prod := by
  induction T using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have ha1 : 1 < ‖a‖ := hgt a (Multiset.mem_cons_self a s)
    by_cases hs : s = 0
    · subst hs; simpa using ha1
    · have hs1 : 1 < (s.map norm).prod :=
        ih hs (fun b hb => hgt b (Multiset.mem_cons_of_mem hb))
      nlinarith

private theorem multiset_log_prod (T : Multiset ℂ) (hpos : ∀ a ∈ T, 0 < ‖a‖) :
    Real.log (T.map norm).prod = (T.map fun a => Real.log ‖a‖).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha0 : ‖a‖ ≠ 0 := ne_of_gt (hpos a (Multiset.mem_cons_self a s))
    have hs0 : (s.map norm).prod ≠ 0 := by
      have hsp : ∀ x ∈ s.map norm, 0 < x := by
        intro x hx; rcases Multiset.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact hpos b (Multiset.mem_cons_of_mem hb)
      exact ne_of_gt (Multiset.prod_pos hsp)
    rw [Real.log_mul ha0 hs0, ih (fun b hb => hpos b (Multiset.mem_cons_of_mem hb))]

private theorem multiset_sum_sub_inv (T : Multiset ℂ) :
    (T.map fun a => a - a⁻¹).sum = T.sum - (T.map Inv.inv).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private theorem multiset_sum_re (T : Multiset ℂ) :
    T.sum.re = (T.map Complex.re).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem multiset_abs_sum_le (T : Multiset ℂ) (f g : ℂ → ℝ)
    (h : ∀ a ∈ T, |f a| ≤ g a) : |(T.map f).sum| ≤ (T.map g).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact le_trans (abs_add_le _ _)
      (add_le_add (h a (Multiset.mem_cons_self a s))
        (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))))

private theorem multiset_sum_const_mul (T : Multiset ℂ) (c : ℝ) (f : ℂ → ℝ) :
    c * (T.map f).sum = (T.map fun a => c * f a).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ← ih]; ring

private theorem natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

/-- Analytic upper bound on `|F.coeff 0 * F.coeff (d - 1) - F.coeff 1|` for a monic factor `F ∣ P n`. -/
private theorem factor_trace_abs_bound (n : ℕ) (hn : 1 ≤ n) (F : ℤ[X])
    (hFmon : F.Monic) (hFd : 0 < F.natDegree) (hFdvd : F ∣ P n) :
    2 ≤ (F.coeff 0).natAbs ∧
    (((F.coeff 0 * F.coeff (F.natDegree - 1) - F.coeff 1).natAbs : ℝ) ≤
      4 * ((F.coeff 0).natAbs : ℝ) * Real.log ((F.coeff 0).natAbs : ℝ)) := by
  set Fc : ℂ[X] := F.map (Int.castRingHom ℂ)
  have hFc_mon : Fc.Monic := hFmon.map (Int.castRingHom ℂ)
  have hFc_deg : Fc.natDegree = F.natDegree := hFmon.natDegree_map (Int.castRingHom ℂ)
  have hsplits : Fc.Splits := IsAlgClosed.splits Fc
  set S : Multiset ℂ := Fc.roots
  have hScard : S.card = F.natDegree := by
    rw [← hFc_deg]
    exact hsplits.natDegree_eq_card_roots.symm
  have hFc_eq : Fc = (S.map fun a => (X - C a : ℂ[X])).prod := by
    have h := hsplits.eq_prod_roots_of_monic hFc_mon
    simpa [S] using h
  have hroots_ann : ∀ a ∈ S, 1 < ‖a‖ ∧ ‖a‖ ≤ 3 := by
    intro a ha
    have hFa : aeval a F = 0 := by
      have hr : Fc.IsRoot a := Polynomial.isRoot_of_mem_roots ha
      simpa [Fc, Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hr
    have hPa : aeval a (P n) = 0 := by
      rcases hFdvd with ⟨G, hG⟩
      rw [hG, map_mul, hFa, zero_mul]
    exact ⟨root_norm_gt_one n hn a hPa, root_norm_le_three n hn a hPa⟩
  have hroots_ne0 : ∀ a ∈ S, a ≠ 0 := fun a ha => by
    have hgt := (hroots_ann a ha).1
    intro h0; rw [h0, norm_zero] at hgt; linarith
  set M : ℕ := (F.coeff 0).natAbs
  have hFc0 : Fc.coeff 0 = (F.coeff 0 : ℂ) := by simp [Fc]
  have hM_prod : (M : ℝ) = (S.map norm).prod := by
    have h0 := multiset_prod_coeff_zero S
    rw [← hFc_eq, hFc0] at h0
    have hn0 := congrArg norm h0
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, multiset_norm_prod] at hn0
    rw [natAbs_cast_real]
    simpa [M] using hn0
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
    rw [hM_prod]
    have hne : S ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hScard; omega
    exact multiset_prod_gt_one S hne (fun a ha => (hroots_ann a ha).1)
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    have hle1 : M ≤ 1 := by omega
    have : (M : ℝ) ≤ 1 := by exact_mod_cast hle1
    linarith
  refine ⟨hM_ge2, ?_⟩
  have hlogM : Real.log (M : ℝ) = (S.map fun a => Real.log ‖a‖).sum := by
    rw [hM_prod]
    exact multiset_log_prod S (fun a ha => by linarith [(hroots_ann a ha).1])
  have hFc_top : Fc.coeff (F.natDegree - 1) = (F.coeff (F.natDegree - 1) : ℂ) := by simp [Fc]
  have hFc1 : Fc.coeff 1 = (F.coeff 1 : ℂ) := by simp [Fc]
  have hD_complex : ((F.coeff 0 * F.coeff (F.natDegree - 1) - F.coeff 1 : ℤ) : ℂ) =
      -(F.coeff 0 : ℂ) * (S.map fun a => a - a⁻¹).sum := by
    have ht := multiset_prod_coeff_top_sub_one S (by omega)
    have h1 := multiset_prod_coeff_one S hroots_ne0
    rw [hScard, ← hFc_eq, hFc_top] at ht
    rw [← hFc_eq, hFc1, hFc0] at h1
    rw [multiset_sum_sub_inv]
    push_cast
    rw [ht, h1]
    ring
  have hF0_ne : (F.coeff 0 : ℝ) ≠ 0 := by
    intro h0
    have : M = 0 := by
      have : F.coeff 0 = 0 := by exact_mod_cast h0
      simp [M, this]
    omega
  have hdiv_complex : (((((F.coeff 0 * F.coeff (F.natDegree - 1) - F.coeff 1 : ℤ) : ℝ) /
      (-(F.coeff 0 : ℝ))) : ℝ) : ℂ) = (S.map fun a => a - a⁻¹).sum := by
    have hF0c_ne : -(F.coeff 0 : ℂ) ≠ 0 := by
      intro h0; apply hF0_ne; exact_mod_cast (neg_eq_zero.mp h0)
    have h1 := congrArg (fun x : ℂ => x / (-(F.coeff 0 : ℂ))) hD_complex
    rw [mul_div_cancel_left₀ _ hF0c_ne] at h1
    simpa [Complex.ofReal_div] using h1
  have hre_eq : ((F.coeff 0 * F.coeff (F.natDegree - 1) - F.coeff 1 : ℤ) : ℝ) /
      (-(F.coeff 0 : ℝ)) = (S.map fun a => (a - a⁻¹).re).sum := by
    have h := congrArg Complex.re hdiv_complex
    rw [Complex.ofReal_re, multiset_sum_re, Multiset.map_map] at h
    exact h
  have hterm : ∀ a ∈ S, |(a - a⁻¹).re| ≤ 4 * Real.log ‖a‖ := by
    intro a ha
    obtain ⟨hgt1, hle3⟩ := hroots_ann a ha
    have hre_inv : (a - a⁻¹).re = a.re * (1 - ‖a‖⁻¹ ^ 2) := by
      rw [Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
      field_simp [ne_of_gt (by linarith : 0 < ‖a‖)]
    have hfac_nn : 0 ≤ 1 - ‖a‖⁻¹ ^ 2 := by
      have : ‖a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hgt1)
      have : ‖a‖⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (norm_nonneg a)]
      linarith
    have habs : |(a - a⁻¹).re| ≤ ‖a‖ - ‖a‖⁻¹ := by
      rw [hre_inv, abs_mul, abs_of_nonneg hfac_nn]
      have h1 : |a.re| ≤ ‖a‖ := Complex.abs_re_le_norm a
      have h2 : ‖a‖ * (1 - ‖a‖⁻¹ ^ 2) = ‖a‖ - ‖a‖⁻¹ := by
        field_simp [ne_of_gt (by linarith : 0 < ‖a‖)]
      nlinarith
    exact le_trans habs (sub_inv_le_four_log ‖a‖ (le_of_lt hgt1) hle3)
  have hsum_abs : |(S.map fun a => (a - a⁻¹).re).sum| ≤ 4 * Real.log (M : ℝ) := by
    rw [hlogM, multiset_sum_const_mul]
    exact multiset_abs_sum_le S (fun a => (a - a⁻¹).re) (fun a => 4 * Real.log ‖a‖) hterm
  rw [← hre_eq, abs_div, abs_neg] at hsum_abs
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have habs_F0 : |(F.coeff 0 : ℝ)| = (M : ℝ) := (natAbs_cast_real (F.coeff 0)).symm
  have habs_D : |((F.coeff 0 * F.coeff (F.natDegree - 1) - F.coeff 1 : ℤ) : ℝ)| =
      ((F.coeff 0 * F.coeff (F.natDegree - 1) - F.coeff 1).natAbs : ℝ) :=
    (natAbs_cast_real _).symm
  rw [habs_F0, habs_D, div_le_iff₀ hMpos] at hsum_abs
  linarith

private theorem factor_trace_ne_zero (n : ℕ) (hn : 1 ≤ n) (F G : ℤ[X])
    (hM : 2 ≤ (F.coeff 0).natAbs) (hFG : P n = F * G) :
    F.coeff 0 * F.coeff (F.natDegree - 1) - F.coeff 1 ≠ 0 := by
  intro h0
  have hdvd1 : F.coeff 0 ∣ F.coeff 1 := by
    refine ⟨F.coeff (F.natDegree - 1), ?_⟩
    linarith
  have hc0 : (P n).coeff 0 = F.coeff 0 * G.coeff 0 := by
    rw [hFG, Polynomial.mul_coeff_zero]
  have hdvd_p0 : F.coeff 0 ∣ 2 * (n : ℤ) + 1 := by
    refine ⟨G.coeff 0, ?_⟩
    rw [← hc0, P_coeff]
    simp
  have hc1 : (P n).coeff 1 = F.coeff 0 * G.coeff 1 + F.coeff 1 * G.coeff 0 := by
    rw [hFG, Polynomial.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ]
  have hdvd_p1 : F.coeff 0 ∣ 2 * (n : ℤ) - 1 := by
    rw [← P_coeff_one n hn, hc1]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd1 _)
  have hdvd2 : F.coeff 0 ∣ (2 : ℤ) := by
    have h2eq : (2 : ℤ) = (2 * (n : ℤ) + 1) - (2 * (n : ℤ) - 1) := by ring
    rw [h2eq]
    exact dvd_sub hdvd_p0 hdvd_p1
  have hnat2 : (F.coeff 0).natAbs ∣ 2 := by
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd2
  have hle2 : (F.coeff 0).natAbs ≤ 2 := Nat.le_of_dvd (by omega) hnat2
  have heq2 : (F.coeff 0).natAbs = 2 := by omega
  have hnat_odd : (F.coeff 0).natAbs ∣ 2 * n + 1 := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd_p0
    have hcast : (2 * (n : ℤ) + 1).natAbs = 2 * n + 1 := by omega
    rw [hcast] at h
    exact h
  rw [heq2] at hnat_odd
  omega

private theorem monic_factor_of_not_irreducible (n : ℕ) (hn : 1 ≤ n)
    (hnot : ¬ Irreducible (P n)) :
    ∃ F G : ℤ[X], P n = F * G ∧ F.Monic ∧ G.Monic ∧
      0 < F.natDegree ∧ 0 < G.natDegree ∧
      (F.coeff 0).natAbs * (F.coeff 0).natAbs ≤ 2 * n + 1 := by
  have hPmon : (P n).Monic := P_monic n
  have hPnu : ¬ IsUnit (P n) := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [P_natDegree] at this
    omega
  rw [irreducible_iff] at hnot
  push Not at hnot
  rcases hnot hPnu with ⟨A, B, hAB, hAnu, hBnu⟩
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hPmon.leadingCoeff]
  have hcases : (A.leadingCoeff = 1 ∧ B.leadingCoeff = 1) ∨
      (A.leadingCoeff = -1 ∧ B.leadingCoeff = -1) := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hex : ∃ F G : ℤ[X], P n = F * G ∧ F.Monic ∧ G.Monic ∧ ¬ IsUnit F ∧ ¬ IsUnit G := by
    rcases hcases with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩
    · exact ⟨A, B, hAB, hA1, hB1, hAnu, hBnu⟩
    · refine ⟨-A, -B, by rw [neg_mul_neg]; exact hAB, ?_, ?_, ?_, ?_⟩
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hA1]; norm_num
      · rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hB1]; norm_num
      · intro hu; exact hAnu (by simpa using hu.neg)
      · intro hu; exact hBnu (by simpa using hu.neg)
  rcases hex with ⟨A, B, hAB, hAmon, hBmon, hAnu, hBnu⟩
  have hApos : 0 < A.natDegree := by
    by_contra h0
    have hd0 : A.natDegree = 0 := by omega
    exact hAnu (hAmon.isUnit_iff.mpr (hAmon.natDegree_eq_zero.mp hd0))
  have hBpos : 0 < B.natDegree := by
    by_contra h0
    have hd0 : B.natDegree = 0 := by omega
    exact hBnu (hBmon.isUnit_iff.mpr (hBmon.natDegree_eq_zero.mp hd0))
  have hprod0 : (A.coeff 0).natAbs * (B.coeff 0).natAbs = 2 * n + 1 := by
    have hc0 : A.coeff 0 * B.coeff 0 = 2 * (n : ℤ) + 1 := by
      rw [← Polynomial.mul_coeff_zero, ← hAB, P_coeff]; simp
    have h := congrArg Int.natAbs hc0
    rw [Int.natAbs_mul] at h
    have hcast : (2 * (n : ℤ) + 1).natAbs = 2 * n + 1 := by omega
    rw [hcast] at h
    exact h
  by_cases hle : (A.coeff 0).natAbs ≤ (B.coeff 0).natAbs
  · exact ⟨A, B, hAB, hAmon, hBmon, hApos, hBpos,
      (Nat.mul_le_mul_left (A.coeff 0).natAbs hle).trans_eq hprod0⟩
  · have hle' : (B.coeff 0).natAbs ≤ (A.coeff 0).natAbs := by omega
    exact ⟨B, A, by rw [mul_comm]; exact hAB, hBmon, hAmon, hBpos, hApos,
      (Nat.mul_le_mul_right (B.coeff 0).natAbs hle').trans_eq hprod0⟩

private theorem irred_int_of_large_unitary_radical (n : ℕ) (hn : 1 ≤ n)
    (hR : 2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤
      (∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p) ^ 2) :
    Irreducible (P n) := by
  by_contra hnot
  rcases monic_factor_of_not_irreducible n hn hnot with
    ⟨F, G, hFG, hFmon, _, hFdeg, _, hMsq⟩
  set M : ℕ := (F.coeff 0).natAbs
  set D : ℤ := F.coeff 0 * F.coeff (F.natDegree - 1) - F.coeff 1
  obtain ⟨hMge2, hDbound⟩ := factor_trace_abs_bound n hn F hFmon hFdeg ⟨G, hFG⟩
  have hDne0 : D ≠ 0 := factor_trace_ne_zero n hn F G hMge2 hFG
  have hDpos : 0 < D.natAbs := Int.natAbs_pos.mpr hDne0
  set S : Finset ℕ := (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1)
  have hpdvd : ∀ p ∈ S, p ∣ D.natAbs := by
    intro p hpS
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors] at hpS
    rcases hpS with ⟨⟨hp_prime, hp_dvd, _⟩, hp2, hp_nsq⟩
    have : Fact p.Prime := ⟨hp_prime⟩
    have htr : (p : ℤ) ∣ D :=
      theory_trace n p hp2 hp_dvd hp_nsq F G hFmon hFdeg (by rw [← hFG]; exact quadrinomial_id n)
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr htr
  have hcop : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hne
    simp only [S, Finset.mem_coe, Finset.mem_filter, Nat.mem_primeFactors] at hp hq
    exact (Nat.coprime_primes hp.1.1 hq.1.1).mpr hne
  have hRdvd : (∏ p ∈ S, p) ∣ D.natAbs := by
    have hgen : ∀ T : Finset ℕ, (T : Set ℕ).Pairwise Nat.Coprime →
        (∀ p ∈ T, p ∣ D.natAbs) → (∏ p ∈ T, p) ∣ D.natAbs := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert a s has ih =>
        intro hpair hdvd
        rw [Finset.prod_insert has]
        have ha : a ∣ D.natAbs := hdvd a (Finset.mem_insert_self a s)
        have hs : (∏ p ∈ s, p) ∣ D.natAbs :=
          ih (hpair.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
            (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
        have hacop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hp)
              (fun heq => has (heq ▸ hp))
        exact hacop.mul_dvd_of_dvd_of_dvd ha hs
    exact hgen S hcop hpdvd
  set R : ℕ := ∏ p ∈ S, p
  have hRleD : (R : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd hDpos hRdvd
  -- Analytic inequality chain
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hNpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hMsqR : (M : ℝ) ^ 2 ≤ ((2 * n + 1 : ℕ) : ℝ) := by
    have : M ^ 2 ≤ 2 * n + 1 := by simpa [sq] using hMsq
    exact_mod_cast this
  have hlogM_le : 2 * Real.log (M : ℝ) ≤ Real.log ((2 * n + 1 : ℕ) : ℝ) := by
    have h1 : Real.log ((M : ℝ) ^ 2) = 2 * Real.log (M : ℝ) := by
      rw [Real.log_pow]; norm_num
    rw [← h1]
    exact Real.log_le_log (by positivity) hMsqR
  have hlt_pow : (2 * n + 1 : ℕ) < 2 ^ (Nat.log 2 (2 * n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (2 * n + 1)
  have hlogN_lt : Real.log ((2 * n + 1 : ℕ) : ℝ) <
      ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) * (7 / 10 : ℝ) := by
    have h1 : Real.log ((2 * n + 1 : ℕ) : ℝ) <
        Real.log (((2 ^ (Nat.log 2 (2 * n + 1) + 1) : ℕ) : ℝ)) :=
      Real.log_lt_log hNpos (by exact_mod_cast hlt_pow)
    have h2 : Real.log (((2 ^ (Nat.log 2 (2 * n + 1) + 1) : ℕ) : ℝ)) =
        ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : Real.log 2 < (7 / 10 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hLpos : (0 : ℝ) < ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hR_lt : (R : ℝ) < (7 / 5 : ℝ) * (M : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) := by
    calc (R : ℝ) ≤ (D.natAbs : ℝ) := hRleD
      _ ≤ 4 * (M : ℝ) * Real.log (M : ℝ) := hDbound
      _ = 2 * (M : ℝ) * (2 * Real.log (M : ℝ)) := by ring
      _ ≤ 2 * (M : ℝ) * Real.log ((2 * n + 1 : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_left hlogM_le (by positivity)
      _ < 2 * (M : ℝ) * (((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) * (7 / 10 : ℝ)) := by
          exact mul_lt_mul_of_pos_left hlogN_lt (by positivity)
      _ = (7 / 5 : ℝ) * (M : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) := by ring
  have hRsq_lt : (R : ℝ) ^ 2 <
      2 * ((2 * n + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 := by
    have hRnn : (0 : ℝ) ≤ (R : ℝ) := by positivity
    have hsq1 : (R : ℝ) ^ 2 <
        ((7 / 5 : ℝ) * (M : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hR_lt hRnn (by omega)
    have hLsq_pos : (0 : ℝ) < ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hsq2 : ((7 / 5 : ℝ) * (M : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ)) ^ 2 ≤
        (49 / 25 : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 := by
      have hrewrite : ((7 / 5 : ℝ) * (M : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ)) ^ 2 =
          (49 / 25 : ℝ) * (M : ℝ) ^ 2 * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [hrewrite]
      nlinarith
    have hsq3 : (49 / 25 : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 <
        2 * ((2 * n + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    linarith
  have hRge : 2 * ((2 * n + 1 : ℕ) : ℝ) * ((Nat.log 2 (2 * n + 1) + 1 : ℕ) : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    exact_mod_cast hR
  linarith

private theorem irred_rat_of_irred_int (n : ℕ) (hirr : Irreducible (P n)) :
    Irreducible ((P n).map (Int.castRingHom ℚ)) := by
  have hprim : (P n).IsPrimitive := (P_monic n).isPrimitive
  have hiff := Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim
  simpa using hiff.mp hirr

/-- Density-one large odd unitary radical regime: `n > 100`, not in the already-discharged
Artin primitive-root-2 prime family, and `2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤ R ^ 2`
where `R` is the odd unitary radical of `n + 1`. Both `Irreducible (P n)` in `ℤ[X]` and
`Irreducible ((P n).map (Int.castRingHom ℚ))` in `ℚ[X]` are supplied as already-proved hypotheses. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    ¬ (Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n) →
    2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤
      (∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p) ^ 2 →
    Irreducible (P n) →
    Irreducible ((P n).map (Int.castRingHom ℚ)) →
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n ^ 2 + 22 ∧ ¬ p ∣ (n + 1) ∧ ¬ p ∣ (2 * n + 1) ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod p)))

/-- Sparse powerful-part tail (`O(X ^ (3 / 4) * sqrt (log X))` density): `n > 100`, not in the
Artin primitive-root-2 prime family, and the odd unitary radical `R` of `n + 1` satisfies
`R ^ 2 < 2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ¬ (Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n) →
    (∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p) ^ 2 <
      2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 →
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n ^ 2 + 22 ∧ ¬ p ∣ (n + 1) ∧ ¬ p ∣ (2 * n + 1) ∧
      Irreducible ((P n).map (Int.castRingHom (ZMod p)))

theorem main : H1 → H2 → OMA.R_oeis_a220949_R1.H2 := by
  intro h1 h2 n hn
  by_cases hart : Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n
  · refine ⟨2, Nat.prime_two, by nlinarith, irred_zmod2_mpr n (by omega) hart.1 hart.2⟩
  · by_cases hR :
        2 * (2 * n + 1) * (Nat.log 2 (2 * n + 1) + 1) ^ 2 ≤
          (∏ p ∈ (n + 1).primeFactors.filter (fun p => 2 < p ∧ ¬ p ^ 2 ∣ n + 1), p) ^ 2
    · have hirrZ : Irreducible (P n) := irred_int_of_large_unitary_radical n (by omega) hR
      have hirrQ : Irreducible ((P n).map (Int.castRingHom ℚ)) := irred_rat_of_irred_int n hirrZ
      rcases h1 n hn hart hR hirrZ hirrQ with ⟨p, hp, _, hple, _, _, hirrp⟩
      exact ⟨p, hp, hple, hirrp⟩
    · rcases h2 n hn hart (Nat.lt_of_not_ge hR) with ⟨p, hp, _, hple, _, _, hirrp⟩
      exact ⟨p, hp, hple, hirrp⟩

theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_oeis_a220949_R1.H2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hmain
    have hwit : ∀ n : ℕ, 100 < n →
        ¬ (Nat.Prime (n + 1) ∧ orderOf (2 : ZMod (n + 1)) = n) →
        ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ≤ n ^ 2 + 22 ∧ ¬ p ∣ (n + 1) ∧ ¬ p ∣ (2 * n + 1) ∧
          Irreducible ((P n).map (Int.castRingHom (ZMod p))) := by
      intro n hn hart
      rcases hmain n hn with ⟨p, hp, hple, hirrp⟩
      have : Fact p.Prime := ⟨hp⟩
      have hp3 : 3 ≤ p := by
        have hp2 : 2 ≤ p := hp.two_le
        by_contra hlt
        have hp_eq2 : p = 2 := by omega
        subst hp_eq2
        exact hart (irred_zmod2_mp n (by omega) hirrp)
      have hnd1 : ¬ p ∣ (n + 1) := fun hd => not_irred_of_dvd_add_one n p (by omega) hd hirrp
      have hnd2 : ¬ p ∣ (2 * n + 1) :=
        fun hd => not_irred_of_dvd_two_mul_add_one n p (by omega) hd hirrp
      exact ⟨p, hp, hp3, hple, hnd1, hnd2, hirrp⟩
    exact ⟨fun n hn hart _ _ _ => hwit n hn hart, fun n hn hart _ => hwit n hn hart⟩

end OMA.R_oeis_a220949_R1_H2_R1
