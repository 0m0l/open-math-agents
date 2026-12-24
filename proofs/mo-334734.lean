import OMAStatements.S_mo_334734
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2E
open OMA.S_mo_334734

def lift : P1 → ℚ × ℚ
  | P1.fin z => (z, 1)
  | P1.infty => (1, 0)

def det2 (u v : ℚ × ℚ) : ℚ := u.1 * v.2 - u.2 * v.1

def mv (M : GL2) (u : ℚ × ℚ) : ℚ × ℚ := (M.a * u.1 + M.b * u.2, M.c * u.1 + M.d * u.2)

theorem lift_eq_iff (p q : P1) : p = q ↔ det2 (lift p) (lift q) = 0 := by
  cases p <;> cases q <;> simp [lift, det2, sub_eq_zero]

theorem lift_ne (p q : P1) (h : p ≠ q) : det2 (lift p) (lift q) ≠ 0 :=
  fun h' => h ((lift_eq_iff p q).2 h')

theorem lift_act (M : GL2) (p : P1) : ∃ μ : ℚ, μ ≠ 0 ∧
    lift (pgl2Act M p) = (μ * (mv M (lift p)).1, μ * (mv M (lift p)).2) := by
  have hD := M.det_ne
  cases p with
  | fin z =>
    simp only [pgl2Act, lift, mv, mul_one]
    split_ifs with h
    · have hne : M.a * z + M.b ≠ 0 := by
        intro h'
        apply hD
        linear_combination M.a * h - M.c * h'
      refine ⟨(M.a * z + M.b)⁻¹, inv_ne_zero hne, ?_⟩
      rw [h]
      ext <;> simp [hne]
    · refine ⟨(M.c * z + M.d)⁻¹, inv_ne_zero h, ?_⟩
      ext <;> simp [h, div_eq_inv_mul]
  | infty =>
    simp only [pgl2Act, lift, mv, mul_one, mul_zero, add_zero]
    split_ifs with h
    · have hne : M.a ≠ 0 := by
        intro h'; apply hD; rw [h, h']; ring
      refine ⟨M.a⁻¹, inv_ne_zero hne, ?_⟩
      ext <;> simp [hne, h]
    · refine ⟨M.c⁻¹, inv_ne_zero h, ?_⟩
      ext <;> simp [h, div_eq_inv_mul]

theorem actEq (M : GL2) (p q : P1) :
    pgl2Act M p = q ↔ det2 (mv M (lift p)) (lift q) = 0 := by
  obtain ⟨μ, hμ, h⟩ := lift_act M p
  rw [lift_eq_iff, h]
  have : det2 (μ * (mv M (lift p)).1, μ * (mv M (lift p)).2) (lift q) =
      μ * det2 (mv M (lift p)) (lift q) := by unfold det2; ring
  rw [this, mul_eq_zero]
  simp [hμ]

theorem actEq2 (M N : GL2) (p q : P1) :
    pgl2Act M p = pgl2Act N q ↔ det2 (mv M (lift p)) (mv N (lift q)) = 0 := by
  obtain ⟨μ, hμ, h⟩ := lift_act M p
  obtain ⟨ν, hν, h'⟩ := lift_act N q
  rw [lift_eq_iff, h, h']
  have : det2 (μ * (mv M (lift p)).1, μ * (mv M (lift p)).2)
      (ν * (mv N (lift q)).1, ν * (mv N (lift q)).2) =
      (μ * ν) * det2 (mv M (lift p)) (mv N (lift q)) := by unfold det2; ring
  rw [this, mul_eq_zero]
  simp [hμ, hν]

theorem key (M N : GL2) (u1 u2 u3 : ℚ × ℚ) (h12 : det2 u1 u2 ≠ 0) (h13 : det2 u1 u3 ≠ 0)
    (h23 : det2 u2 u3 ≠ 0)
    (e1 : det2 (mv M u1) (mv N u1) = 0) (e2 : det2 (mv M u2) (mv N u2) = 0)
    (e3 : det2 (mv M u3) (mv N u3) = 0) : pgl2Eq M N := by
  obtain ⟨x1, y1⟩ := u1
  obtain ⟨x2, y2⟩ := u2
  obtain ⟨x3, y3⟩ := u3
  simp only [det2, mv] at h12 h13 h23 e1 e2 e3
  set A1 := M.a * N.c - M.c * N.a with hA1
  set A2 := M.a * N.d + M.b * N.c - M.c * N.b - M.d * N.a with hA2
  set A3 := M.b * N.d - M.d * N.b with hA3
  have q1 : A1 * x1 ^ 2 + A2 * (x1 * y1) + A3 * y1 ^ 2 = 0 := by
    rw [hA1, hA2, hA3]; linear_combination e1
  have q2 : A1 * x2 ^ 2 + A2 * (x2 * y2) + A3 * y2 ^ 2 = 0 := by
    rw [hA1, hA2, hA3]; linear_combination e2
  have q3 : A1 * x3 ^ 2 + A2 * (x3 * y3) + A3 * y3 ^ 2 = 0 := by
    rw [hA1, hA2, hA3]; linear_combination e3
  have hV : (x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · intro h; apply h12; linear_combination h
    · intro h; apply h13; linear_combination h
    · intro h; apply h23; linear_combination h
  have a1 : A1 = 0 := by
    have : A1 * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
      linear_combination (y2 * y3 * (x2 * y3 - x3 * y2)) * q1 +
        (-y1 * y3 * (x1 * y3 - x3 * y1)) * q2 + (y1 * y2 * (x1 * y2 - x2 * y1)) * q3
    exact (mul_eq_zero.mp this).resolve_right hV
  have a2 : A2 = 0 := by
    have : A2 * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
      linear_combination (-(x2 * y3 - x3 * y2) * (x2 * y3 + x3 * y2)) * q1 +
        ((x1 * y3 - x3 * y1) * (x1 * y3 + x3 * y1)) * q2 +
        (-(x1 * y2 - x2 * y1) * (x1 * y2 + x2 * y1)) * q3
    exact (mul_eq_zero.mp this).resolve_right hV
  have a3 : A3 = 0 := by
    have : A3 * ((x1 * y2 - x2 * y1) * (x1 * y3 - x3 * y1) * (x2 * y3 - x3 * y2)) = 0 := by
      linear_combination (x2 * x3 * (x2 * y3 - x3 * y2)) * q1 +
        (-x1 * x3 * (x1 * y3 - x3 * y1)) * q2 + (x1 * x2 * (x1 * y2 - x2 * y1)) * q3
    exact (mul_eq_zero.mp this).resolve_right hV
  have hDN := N.det_ne
  have hDM := M.det_ne
  set κ := N.d * M.a - N.b * M.c with hκ
  have f1 : (N.a * N.d - N.b * N.c) * M.a = κ * N.a := by
    rw [hκ]; linear_combination (-N.b) * a1
  have f2 : (N.a * N.d - N.b * N.c) * M.b = κ * N.b := by
    rw [hκ]; linear_combination N.a * a3 - N.b * a2
  have f3 : (N.a * N.d - N.b * N.c) * M.c = κ * N.c := by
    rw [hκ]; linear_combination (-N.d) * a1
  have f4 : (N.a * N.d - N.b * N.c) * M.d = κ * N.d := by
    rw [hκ]; linear_combination N.c * a3 - N.d * a2
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at f1 f2 f3 f4
    have ma := (mul_eq_zero.mp f1).resolve_left hDN
    have mb := (mul_eq_zero.mp f2).resolve_left hDN
    apply hDM; rw [ma, mb]; ring
  refine ⟨κ / (N.a * N.d - N.b * N.c), div_ne_zero hκ0 hDN, ?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination f1
  · field_simp; linear_combination f2
  · field_simp; linear_combination f3
  · field_simp; linear_combination f4

theorem mv_one (u : ℚ × ℚ) : mv gl2One u = u := by
  obtain ⟨x, y⟩ := u
  simp [mv, gl2One]

theorem act_one (p : P1) : pgl2Act gl2One p = p := by
  cases p <;> simp [pgl2Act, gl2One]

theorem eq_imp (M N : GL2) (h : pgl2Eq M N) (p : P1) : pgl2Act M p = pgl2Act N p := by
  obtain ⟨l, _, ha, hb, hc, hd⟩ := h
  rw [actEq2]
  simp only [det2, mv, ha, hb, hc, hd]
  ring

theorem act_mul (M N : GL2) (p : P1) :
    pgl2Act (gl2Mul M N) p = pgl2Act M (pgl2Act N p) := by
  obtain ⟨μ1, _, h1⟩ := lift_act (gl2Mul M N) p
  obtain ⟨μ2, _, h2⟩ := lift_act M (pgl2Act N p)
  obtain ⟨μ3, _, h3⟩ := lift_act N p
  rw [lift_eq_iff, h1, h2, h3]
  simp only [det2, mv, gl2Mul]
  ring

def u0 : ℚ × ℚ := (0, 1)
def u1 : ℚ × ℚ := (1, 1)
def ui : ℚ × ℚ := (1, 0)

theorem stab (M : GL2) :
    (pgl2Act M (P1.fin 0) = P1.fin 0 ∧
         pgl2Act M (P1.fin 1) = P1.fin 1 ∧
         pgl2Act M P1.infty = P1.infty) ↔ pgl2Eq M gl2One := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    rw [actEq] at h0 h1 h2
    apply key M gl2One (lift (P1.fin 0)) (lift (P1.fin 1)) (lift P1.infty)
    · simp [lift, det2]
    · simp [lift, det2]
    · simp [lift, det2]
    · rwa [mv_one]
    · rwa [mv_one]
    · rwa [mv_one]
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> rw [eq_imp M gl2One h, act_one]

theorem part1 :
    ((∀ M N : GL2, pgl2Eq M N ↔ (∀ p : P1, pgl2Act M p = pgl2Act N p)) ∧
      (∀ (M N : GL2) (p : P1), pgl2Act (gl2Mul M N) p = pgl2Act M (pgl2Act N p)) ∧
      (∀ p : P1, pgl2Act gl2One p = p) ∧
      (∀ M : GL2,
        (pgl2Act M (P1.fin 0) = P1.fin 0 ∧
         pgl2Act M (P1.fin 1) = P1.fin 1 ∧
         pgl2Act M P1.infty = P1.infty) ↔ pgl2Eq M gl2One)) := by
  refine ⟨?_, act_mul, act_one, stab⟩
  intro M N
  constructor
  · exact eq_imp M N
  · intro h
    have h0 := (actEq2 M N _ _).1 (h (P1.fin 0))
    have h1 := (actEq2 M N _ _).1 (h (P1.fin 1))
    have h2 := (actEq2 M N _ _).1 (h P1.infty)
    apply key M N _ _ _ ?_ ?_ ?_ h0 h1 h2 <;> simp [lift, det2]

def mkT (v1 v2 v3 : ℚ × ℚ) (h : det2 v2 v3 * det2 v2 v1 * det2 v1 v3 ≠ 0) : GL2 :=
  ⟨det2 v2 v3 * v1.2, -(det2 v2 v3 * v1.1), det2 v2 v1 * v3.2, -(det2 v2 v1 * v3.1), by
    intro h'; apply h; unfold det2 at h' ⊢; linear_combination h'⟩

theorem mkT_spec (p1 p2 p3 : P1) (h) :
    pgl2Act (mkT (lift p1) (lift p2) (lift p3) h) p1 = P1.fin 0 ∧
    pgl2Act (mkT (lift p1) (lift p2) (lift p3) h) p2 = P1.fin 1 ∧
    pgl2Act (mkT (lift p1) (lift p2) (lift p3) h) p3 = P1.infty := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [actEq] <;> simp only [mkT, mv, det2, lift] <;> ring

theorem mkT_ok (p1 p2 p3 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    det2 (lift p2) (lift p3) * det2 (lift p2) (lift p1) * det2 (lift p1) (lift p3) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (lift_ne _ _ h23) (lift_ne _ _ (Ne.symm h12))) (lift_ne _ _ h13)

theorem uniq (p1 p2 p3 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (M1 M2 : GL2) (e1 : pgl2Act M1 p1 = pgl2Act M2 p1)
    (e2 : pgl2Act M1 p2 = pgl2Act M2 p2) (e3 : pgl2Act M1 p3 = pgl2Act M2 p3) :
    pgl2Eq M1 M2 := by
  rw [actEq2] at e1 e2 e3
  exact key M1 M2 _ _ _ (lift_ne _ _ h12) (lift_ne _ _ h13) (lift_ne _ _ h23) e1 e2 e3

theorem part2 : (∀ p1 p2 p3 : P1, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      (∃ M : GL2,
        pgl2Act M p1 = P1.fin 0 ∧
        pgl2Act M p2 = P1.fin 1 ∧
        pgl2Act M p3 = P1.infty) ∧
      (∀ M1 M2 : GL2,
        pgl2Act M1 p1 = pgl2Act M2 p1 →
        pgl2Act M1 p2 = pgl2Act M2 p2 →
        pgl2Act M1 p3 = pgl2Act M2 p3 →
        pgl2Eq M1 M2)) := by
  intro p1 p2 p3 h12 h13 h23
  exact ⟨⟨_, mkT_spec p1 p2 p3 (mkT_ok p1 p2 p3 h12 h13 h23)⟩, uniq p1 p2 p3 h12 h13 h23⟩

theorem part3 : (∀ (I : Type) (n : Nat) (hn : n ≥ 3)
      (g : I → I → GL2)
      (s : Fin n → I → P1),
      (∀ (i j : Fin n) (α : I), i ≠ j → s i α ≠ s j α) →
      (∀ (i : Fin n) (α β : I), pgl2Act (g α β) (s i β) = s i α) →
      ∃ h : I → GL2,
        (∀ α β : I, pgl2Eq (gl2Mul (h α) (g α β)) (h β)) ∧
        (∀ α : I,
          pgl2Act (h α) (s ⟨0, by omega⟩ α) = P1.fin 0 ∧
          pgl2Act (h α) (s ⟨1, by omega⟩ α) = P1.fin 1 ∧
          pgl2Act (h α) (s ⟨2, by omega⟩ α) = P1.infty)) := by
  intro I n hn g s hdist hg
  have d01 : ∀ α, s ⟨0, by omega⟩ α ≠ s ⟨1, by omega⟩ α := fun α =>
    hdist _ _ α (by simp [Fin.ext_iff])
  have d02 : ∀ α, s ⟨0, by omega⟩ α ≠ s ⟨2, by omega⟩ α := fun α =>
    hdist _ _ α (by simp [Fin.ext_iff])
  have d12 : ∀ α, s ⟨1, by omega⟩ α ≠ s ⟨2, by omega⟩ α := fun α =>
    hdist _ _ α (by simp [Fin.ext_iff])
  refine ⟨fun α => mkT (lift (s ⟨0, by omega⟩ α)) (lift (s ⟨1, by omega⟩ α))
    (lift (s ⟨2, by omega⟩ α)) (mkT_ok _ _ _ (d01 α) (d02 α) (d12 α)), ?_, ?_⟩
  · intro α β
    have sα := mkT_spec _ _ _ (mkT_ok _ _ _ (d01 α) (d02 α) (d12 α))
    have sβ := mkT_spec _ _ _ (mkT_ok _ _ _ (d01 β) (d02 β) (d12 β))
    apply uniq _ _ _ (d01 β) (d02 β) (d12 β)
    · rw [act_mul, hg, sα.1, sβ.1]
    · rw [act_mul, hg, sα.2.1, sβ.2.1]
    · rw [act_mul, hg, sα.2.2, sβ.2.2]
  · intro α
    exact mkT_spec _ _ _ _

theorem cr_formula (p1 p2 p3 p4 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) :
    crossRatio p1 p2 p3 p4 = det2 (lift p4) (lift p1) * det2 (lift p2) (lift p3) /
      (det2 (lift p4) (lift p3) * det2 (lift p2) (lift p1)) := by
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
    simp only [ne_eq, not_true_eq_false, P1.fin.injEq, reduceCtorEq, not_false_eq_true] at * <;>
    simp only [crossRatio, lift, det2] <;> first | ring1 |
      (rw [div_eq_div_iff (by simp [sub_eq_zero]; grind) (by simp [sub_eq_zero]; grind)]; ring)

theorem act_inj (M : GL2) (p q : P1) (h : p ≠ q) : pgl2Act M p ≠ pgl2Act M q := by
  intro h'
  rw [actEq2] at h'
  apply lift_ne p q h
  have hD := M.det_ne
  have : det2 (mv M (lift p)) (mv M (lift q)) =
      (M.a * M.d - M.b * M.c) * det2 (lift p) (lift q) := by unfold det2 mv; ring
  rw [this] at h'
  exact (mul_eq_zero.mp h').resolve_left hD

theorem cr_inv (M : GL2) (p1 p2 p3 p4 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) :
    crossRatio (pgl2Act M p1) (pgl2Act M p2) (pgl2Act M p3) (pgl2Act M p4) =
      crossRatio p1 p2 p3 p4 := by
  rw [cr_formula _ _ _ _ (act_inj M _ _ h12) (act_inj M _ _ h13) (act_inj M _ _ h14)
    (act_inj M _ _ h23) (act_inj M _ _ h24) (act_inj M _ _ h34),
    cr_formula _ _ _ _ h12 h13 h14 h23 h24 h34]
  have n1 := lift_ne _ _ (act_inj M _ _ h34).symm
  have n2 := lift_ne _ _ (act_inj M _ _ h12).symm
  have n3 := lift_ne _ _ (Ne.symm h34)
  have n4 := lift_ne _ _ (Ne.symm h12)
  rw [div_eq_div_iff (mul_ne_zero n1 n2) (mul_ne_zero n3 n4)]
  obtain ⟨μ1, _, e1⟩ := lift_act M p1
  obtain ⟨μ2, _, e2⟩ := lift_act M p2
  obtain ⟨μ3, _, e3⟩ := lift_act M p3
  obtain ⟨μ4, _, e4⟩ := lift_act M p4
  rw [e1, e2, e3, e4]
  simp only [det2, mv]
  ring

theorem part4 : ((∀ (M : GL2) (p1 p2 p3 p4 : P1),
        p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
        crossRatio (pgl2Act M p1) (pgl2Act M p2) (pgl2Act M p3) (pgl2Act M p4) =
          crossRatio p1 p2 p3 p4) ∧
      crossRatio (P1.fin 0) (P1.fin 1) P1.infty (P1.fin 2) = 2 ∧
      crossRatio (P1.fin 0) (P1.fin 1) P1.infty (P1.fin 3) = 3 ∧
      ¬ (∃ M : GL2,
        pgl2Act M (P1.fin 0) = P1.fin 0 ∧
        pgl2Act M (P1.fin 1) = P1.fin 1 ∧
        pgl2Act M P1.infty = P1.infty ∧
        pgl2Act M (P1.fin 2) = P1.fin 3)) := by
  refine ⟨cr_inv, by norm_num [crossRatio], by norm_num [crossRatio], ?_⟩
  rintro ⟨M, h0, h1, h2, h3⟩
  have := (stab M).1 ⟨h0, h1, h2⟩
  rw [eq_imp M gl2One this, act_one] at h3
  simp at h3

def diag21 : GL2 := ⟨2, 0, 0, 1, by norm_num⟩

theorem part5 : ((∃ M : GL2,
        ¬ pgl2Eq M gl2One ∧
        pgl2Act M (P1.fin 0) = P1.fin 0 ∧
        pgl2Act M P1.infty = P1.infty) ∧
      (∀ x y z : Rat, x * x + y * y + z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0)) := by
  refine ⟨⟨diag21, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨l, _, ha, _, _, hd⟩
    simp [diag21, gl2One] at ha hd
    rw [← hd] at ha; norm_num at ha
  · simp [pgl2Act, diag21]
  · simp [pgl2Act, diag21]
  · intro x y z h
    have hx : x * x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hy : y * y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    have hz : z * z = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z]
    exact ⟨mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy, mul_self_eq_zero.mp hz⟩

end OMA.X210w2E

theorem OMA.solution : type_of% @OMA.S_mo_334734.main :=
  ⟨OMA.X210w2E.part1, OMA.X210w2E.part2, OMA.X210w2E.part3, OMA.X210w2E.part4,
    OMA.X210w2E.part5⟩
