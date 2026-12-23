import OMAStatements.S_mo_282050
import Mathlib

namespace OMA.W263

def br {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

def B {R : Type*} [CommRing R] (p : Fin 7 → Fin 3 → R) (x y z : Fin 7) : R :=
  br (p x) (p y) (p z)

def tt : Fin 5 → Fin 7 := Fin.castLE (by norm_num)

def Fa {R : Type*} [CommRing R] (p : Fin 7 → Fin 3 → R) (u : Fin 5 → Fin 7) (a : Fin 5) : R :=
  B p (tt a) (tt (a.succAbove 0)) (tt (a.succAbove 2)) *
    B p (tt a) (tt (a.succAbove 1)) (tt (a.succAbove 3)) *
    B p (u a) (u (a.succAbove 0)) (u (a.succAbove 3)) *
    B p (u a) (u (a.succAbove 1)) (u (a.succAbove 2)) -
  B p (tt a) (tt (a.succAbove 0)) (tt (a.succAbove 3)) *
    B p (tt a) (tt (a.succAbove 1)) (tt (a.succAbove 2)) *
    B p (u a) (u (a.succAbove 0)) (u (a.succAbove 2)) *
    B p (u a) (u (a.succAbove 1)) (u (a.succAbove 3))

def GR {R : Type*} [CommRing R] (p : Fin 7 → Fin 3 → R) (u : Fin 5 → Fin 7) : R :=
  ∑ a : Fin 5, ((a : ℕ) + 1 : R) * Fa p u a

def L0 : List (List ℤ) :=
  [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1], [3, -2, 2], [1, -2, -1], [3, -1, -2]]

def P0 : Fin 7 → Fin 3 → ℤ := fun i k => (L0.getD i.val []).getD k.val 0

def tup (a b c d e : Fin 7) : Fin 5 → Fin 7 := fun x =>
  if x.val = 0 then a else if x.val = 1 then b else if x.val = 2 then c else if x.val = 3 then d
  else e

def okb : Bool :=
  (List.finRange 7).all fun a => (List.finRange 7).all fun b => (List.finRange 7).all fun c =>
  (List.finRange 7).all fun d => (List.finRange 7).all fun e =>
    (a == b || a == c || a == d || a == e || b == c || b == d || b == e || c == d || c == e ||
      d == e || (a.val == 0 && b.val == 1 && c.val == 2 && d.val == 3 && e.val == 4) ||
      GR P0 (tup a b c d e) != 0)

theorem okb_true : okb = true := by decide +kernel

end OMA.W263

namespace OMA.W263

theorem chk2 (u : Fin 5 → Fin 7) (h : Function.Injective u ∧ u ≠ tt) : GR P0 u ≠ 0 := by
  have hu : u = tup (u 0) (u 1) (u 2) (u 3) (u 4) := by
    funext x
    fin_cases x <;> rfl
  have hne : ∀ i j : Fin 5, i ≠ j → u i ≠ u j := fun i j hij => h.1.ne hij
  have htt : ¬ ((u 0).val = 0 ∧ (u 1).val = 1 ∧ (u 2).val = 2 ∧ (u 3).val = 3 ∧ (u 4).val = 4) := by
    rintro ⟨h0, h1, h2, h3, h4⟩
    apply h.2
    funext x
    fin_cases x
    exacts [Fin.ext h0, Fin.ext h1, Fin.ext h2, Fin.ext h3, Fin.ext h4]
  have := okb_true
  unfold okb at this
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at this
  have h5 := this (u 0) (u 1) (u 2) (u 3) (u 4)
  rw [← hu] at h5
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h5
  rcases h5 with ((((((((((h5 | h5) | h5) | h5) | h5) | h5) | h5) | h5) | h5) | h5) | h5) | h5
  · exact absurd h5 (hne 0 1 (by decide))
  · exact absurd h5 (hne 0 2 (by decide))
  · exact absurd h5 (hne 0 3 (by decide))
  · exact absurd h5 (hne 0 4 (by decide))
  · exact absurd h5 (hne 1 2 (by decide))
  · exact absurd h5 (hne 1 3 (by decide))
  · exact absurd h5 (hne 1 4 (by decide))
  · exact absurd h5 (hne 2 3 (by decide))
  · exact absurd h5 (hne 2 4 (by decide))
  · exact absurd h5 (hne 3 4 (by decide))
  · exact absurd ⟨h5.1.1.1.1, h5.1.1.1.2, h5.1.1.2, h5.1.2, h5.2⟩ htt
  · exact h5

end OMA.W263

namespace OMA.W263

theorem br_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u v w : Fin 3 → R) :
    f (br u v w) = br (fun k => f (u k)) (fun k => f (v k)) (fun k => f (w k)) := by
  simp [br, map_sub, map_mul, map_add]

theorem B_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : Fin 7 → Fin 3 → R)
    (x y z : Fin 7) : f (B p x y z) = B (fun i k => f (p i k)) x y z := by
  simp only [B, br_map]

theorem GR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : Fin 7 → Fin 3 → R)
    (u : Fin 5 → Fin 7) : f (GR p u) = GR (fun i k => f (p i k)) u := by
  simp only [GR, Fa, map_sum, map_mul, map_sub, B_map, map_add, map_natCast, map_one]

noncomputable def Xp : Fin 7 → Fin 3 → MvPolynomial (Fin 7 × Fin 3) ℂ :=
  fun i k => MvPolynomial.X (i, k)

open Classical in
noncomputable def Q : MvPolynomial (Fin 7 × Fin 3) ℂ :=
  (∏ u : Fin 5 → Fin 7, if Function.Injective u ∧ u ≠ tt then GR Xp u else 1) *
  (B Xp 0 1 2 * B Xp 0 1 3 * B Xp 0 2 3 * B Xp 1 2 3 * B Xp 0 1 4 * B Xp 0 1 5 * B Xp 0 1 6)

open Classical in
theorem evQ (p : Fin 7 → Fin 3 → ℂ) : MvPolynomial.eval (fun ij => p ij.1 ij.2) Q =
    (∏ u : Fin 5 → Fin 7, if Function.Injective u ∧ u ≠ tt then GR p u else 1) *
    (B p 0 1 2 * B p 0 1 3 * B p 0 2 3 * B p 1 2 3 * B p 0 1 4 * B p 0 1 5 * B p 0 1 6) := by
  have hX : (fun i k => MvPolynomial.eval (fun ij : Fin 7 × Fin 3 => p ij.1 ij.2) (Xp i k)) = p := by
    funext i k
    simp [Xp]
  have h1 : ∀ u, MvPolynomial.eval (fun ij : Fin 7 × Fin 3 => p ij.1 ij.2) (GR Xp u) = GR p u := by
    intro u
    rw [GR_map, hX]
  have h2 : ∀ x y z, MvPolynomial.eval (fun ij : Fin 7 × Fin 3 => p ij.1 ij.2) (B Xp x y z) =
      B p x y z := by
    intro x y z
    rw [B_map, hX]
  simp only [Q, map_mul, map_prod, apply_ite (MvPolynomial.eval _), map_one, h1, h2]

noncomputable def p0 : Fin 7 → Fin 3 → ℂ := fun i k => Int.castRingHom ℂ (P0 i k)

theorem brck : B P0 0 1 2 * B P0 0 1 3 * B P0 0 2 3 * B P0 1 2 3 * B P0 0 1 4 * B P0 0 1 5 *
    B P0 0 1 6 ≠ 0 := by
  unfold B br P0
  decide +kernel

theorem hw : MvPolynomial.eval (fun ij => p0 ij.1 ij.2) Q ≠ 0 := by
  classical
  rw [evQ]
  refine mul_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]
    intro u _
    split_ifs with h
    · unfold p0
      rw [← GR_map]
      have := chk2 u h
      simpa using this
    · exact one_ne_zero
  · have hb := (Int.cast_ne_zero (α := ℂ)).2 brck
    rw [← eq_intCast (Int.castRingHom ℂ)] at hb
    unfold p0
    simpa only [map_mul, B_map] using hb

theorem br_mulVec (M : Matrix (Fin 3) (Fin 3) ℂ) (u v w : Fin 3 → ℂ) :
    br (M.mulVec u) (M.mulVec v) (M.mulVec w) = M.det * br u v w := by
  simp [br, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three]
  ring

theorem br_smul (a b c : ℂ) (u v w : Fin 3 → ℂ) :
    br (a • u) (b • v) (c • w) = a * b * c * br u v w := by
  simp [br]
  ring

theorem expand (u v w x : Fin 3 → ℂ) :
    br u v w • x = br x v w • u + br u x w • v + br u v x • w := by
  funext k
  fin_cases k <;> simp [br] <;> ring

theorem cr (Tabd Tace Tabe Tacd Uabd Uace Uabe Uacd ca cb cc cd ce D : ℂ)
    (ha : ca ≠ 0) (hb : cb ≠ 0) (hc : cc ≠ 0) (hd : cd ≠ 0) (he : ce ≠ 0)
    (E1 : ca * cb * ce * Uabe = D * Tabe) (E2 : ca * cc * cd * Uacd = D * Tacd)
    (E3 : ca * cb * cd * Uabd = D * Tabd) (E4 : ca * cc * ce * Uace = D * Tace) :
    Tabd * Tace * Uabe * Uacd - Tabe * Tacd * Uabd * Uace = 0 := by
  have hK : ca * ca * cb * cc * cd * ce ≠ 0 := by simp [*]
  have : (Tabd * Tace * Uabe * Uacd - Tabe * Tacd * Uabd * Uace) * (ca * ca * cb * cc * cd * ce)
      = 0 := by
    linear_combination (Tabd * Tace * Uacd * (ca * cc * cd)) * E1 + (Tabd * Tace * D * Tabe) * E2
      - (Tabe * Tacd * Uace * (ca * cc * ce)) * E3 - (Tabe * Tacd * D * Tabd) * E4
  exact (mul_eq_zero.1 this).resolve_right hK

theorem br_ne (p : Fin 7 → Fin 3 → ℂ) (x y z : Fin 7) (h : B p x y z ≠ 0) :
    p x ≠ 0 ∧ p y ≠ 0 ∧ p z ≠ 0 := by
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩ <;> simp [B, br, h0]

end OMA.W263

open OMA.W263 in
theorem OMA.solution : type_of% @OMA.S_mo_282050.main := by
  classical
  refine ⟨Q, ?_, ⟨p0, hw⟩, ?_⟩
  · intro h
    apply hw
    rw [h, map_zero]
  · intro p hQ
    rw [evQ] at hQ
    obtain ⟨hprod, hbr⟩ := mul_ne_zero_iff.1 hQ
    obtain ⟨⟨⟨⟨⟨⟨h012, h013⟩, h023⟩, h123⟩, h014⟩, h015⟩, h016⟩ := by
      simpa only [mul_ne_zero_iff] using hbr
    obtain ⟨q0, q1, q2⟩ := br_ne p 0 1 2 h012
    obtain ⟨-, -, q3⟩ := br_ne p 0 1 3 h013
    obtain ⟨-, -, q4⟩ := br_ne p 0 1 4 h014
    obtain ⟨-, -, q5⟩ := br_ne p 0 1 5 h015
    obtain ⟨-, -, q6⟩ := br_ne p 0 1 6 h016
    have hp : ∀ i, p i ≠ 0 := by
      intro i
      fin_cases i
      exacts [q0, q1, q2, q3, q4, q5, q6]
    refine ⟨hp, ?_⟩
    rintro g ⟨σ, hσ⟩ x
    have hc : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ g (p i) = c • p (σ i) := by
      intro i
      have h := hσ i
      simp only [OMA.S_mo_282050.projectiveAction, Projectivization.map_mk] at h
      rw [Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨a, ha⟩ := h
      refine ⟨a, ?_, ha.symm⟩
      rintro rfl
      rw [zero_smul] at ha
      exact hp i (g.injective (by rw [map_zero]; exact ha.symm))
    choose c hc0 hcg using hc
    have hM : ∀ v, g v = (LinearMap.toMatrix' g.toLinearMap).mulVec v :=
      fun v => (LinearMap.toMatrix'_mulVec _ v).symm
    set M := LinearMap.toMatrix' g.toLinearMap
    have rel : ∀ i j k, (c i * c j * c k) * B p (σ i) (σ j) (σ k) = M.det * B p i j k := by
      intro i j k
      have := br_mulVec M (p i) (p j) (p k)
      rw [← hM, ← hM, ← hM, hcg, hcg, hcg, br_smul] at this
      exact this
    by_cases hfix : ∀ y : Fin 5, σ (tt y) = tt y
    · have e0 : σ 0 = 0 := hfix 0
      have e1 : σ 1 = 1 := hfix 1
      have e2 : σ 2 = 2 := hfix 2
      have e3 : σ 3 = 3 := hfix 3
      have r012 := rel 0 1 2
      have r013 := rel 0 1 3
      have r023 := rel 0 2 3
      have r123 := rel 1 2 3
      rw [e0, e1, e2] at r012
      rw [e0, e1, e3] at r013
      rw [e0, e2, e3] at r023
      rw [e1, e2, e3] at r123
      have s012 := mul_right_cancel₀ h012 r012
      have s013 := mul_right_cancel₀ h013 r013
      have s023 := mul_right_cancel₀ h023 r023
      have s123 := mul_right_cancel₀ h123 r123
      have c10 : c 1 = c 0 := by
        have : (c 1) * (c 2 * c 3) = c 0 * (c 2 * c 3) := by linear_combination s123 - s023
        exact mul_right_cancel₀ (mul_ne_zero (hc0 2) (hc0 3)) this
      have c20 : c 2 = c 0 := by
        have : (c 2) * (c 1 * c 3) = c 0 * (c 1 * c 3) := by linear_combination s123 - s013
        exact mul_right_cancel₀ (mul_ne_zero (hc0 1) (hc0 3)) this
      have g0 : g (p 0) = c 0 • p 0 := by rw [hcg, e0]
      have g1 : g (p 1) = c 0 • p 1 := by rw [hcg, e1, c10]
      have g2 : g (p 2) = c 0 • p 2 := by rw [hcg, e2, c20]
      have hgv : ∀ v, g v = c 0 • v := by
        intro v
        have h1 := expand (p 0) (p 1) (p 2) v
        have h2 : br (p 0) (p 1) (p 2) • g v = br (p 0) (p 1) (p 2) • (c 0 • v) := by
          rw [← map_smul, h1, map_add, map_add, map_smul, map_smul, map_smul, g0, g1, g2,
            smul_comm (br (p 0) (p 1) (p 2)) (c 0) v, h1, smul_add, smul_add,
            smul_comm (c 0) (br v (p 1) (p 2)), smul_comm (c 0) (br (p 0) v (p 2)),
            smul_comm (c 0) (br (p 0) (p 1) v)]
        exact smul_right_injective _ h012 h2
      induction x using Projectivization.ind with
      | h v hv =>
        simp only [OMA.S_mo_282050.projectiveAction, Projectivization.map_mk]
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨c 0, (hgv v).symm⟩
    · exfalso
      push Not at hfix
      obtain ⟨y0, hy0⟩ := hfix
      have hu : Function.Injective (fun y => σ (tt y)) ∧ (fun y => σ (tt y)) ≠ tt :=
        ⟨σ.injective.comp (Fin.castLE_injective _), fun h => hy0 (congrFun h y0)⟩
      have := Finset.prod_ne_zero_iff.1 hprod (fun y => σ (tt y)) (Finset.mem_univ _)
      rw [if_pos hu] at this
      apply this
      unfold GR
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [mul_eq_zero]
      right
      unfold Fa
      exact cr _ _ _ _ _ _ _ _ _ _ _ _ _ M.det (hc0 _) (hc0 _) (hc0 _) (hc0 _) (hc0 _)
        (rel _ _ _) (rel _ _ _) (rel _ _ _) (rel _ _ _)
